module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Milzarek, Fabian Schaipp, Michael
   Ulbrich, "A Semismooth Newton Stochastic Proximal Point Algorithm with Variance Reduction",
   arXiv:2204.00406, https://arxiv.org/abs/2204.00406, DOI: https://doi.org/10.1137/22m1488181.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2204_00406.Defs

import PaperLib.Probability.StochasticApproximation.VarianceReduction
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Probability.Independence.CondExp

/-!
# Stochastic Subproblem Equivalence, Uniform Sampling, and Variance Bounds

Formalizes the Section 3.2 stochastic subproblem equivalence, admissibility of uniform with- and
without-replacement sampling, and Appendix A variance bounds (`lem:bound_zeta_i`,
`lem:variance_replacement`, `cor:c1`) for `arXiv:2204.00406` (`v1`).

## Main declarations

* `Papers.arxiv_2204_00406.snsppUpdate_subdifferential_exact_iff`,
  `Papers.arxiv_2204_00406.snsppUpdate_exact_iff`,
  `Papers.arxiv_2204_00406.snsppUpdate_exact_iff_of_strongConvex`
* `Papers.arxiv_2204_00406.uniformWithReplacementSampling`,
  `Papers.arxiv_2204_00406.uniformWithoutReplacementSampling`,
  `Papers.arxiv_2204_00406.isAdmissibleSampling_uniformWithReplacement`,
  `Papers.arxiv_2204_00406.isAdmissibleSampling_uniformWithoutReplacement`
* `Papers.arxiv_2204_00406.compGradDiff`,
  `Papers.arxiv_2204_00406.avg_norm_compGradDiff_sq_le_lipschitz`,
  `Papers.arxiv_2204_00406.avg_norm_compGradDiff_sq_le_convex`,
  `Papers.arxiv_2204_00406.condExp_norm_compGradDiff_sq_le_lipschitz`,
  `Papers.arxiv_2204_00406.condExp_norm_compGradDiff_sq_le_convex`
* `Papers.arxiv_2204_00406.vrGrad`, `Papers.arxiv_2204_00406.integral_vrGrad_eq`,
  `Papers.arxiv_2204_00406.integral_norm_vrGrad_sub_sq_withReplacement_le`,
  `Papers.arxiv_2204_00406.integral_norm_vrGrad_sub_sq_withoutReplacement_le`,
  `Papers.arxiv_2204_00406.condExp_norm_vrGrad_sub_sq_cor_c1_lipschitz`,
  `Papers.arxiv_2204_00406.condExp_norm_vrGrad_sub_sq_cor_c1_convex`

## Source correspondence

Read against `spp_article.tex` (`arXiv:2204.00406`v1):

* ,  (278--303):
  `mem_subdifferential_fenchelConjugate_hatFI_iff`, `snsppUpdate_subdifferential_exact_iff`,
  `gradient_fenchelConjugate_hatFI_eq_iff`, `snsppUpdate_exact_iff`,
  `snsppUpdate_exact_iff_of_strongConvex`.
* Line 324 (and lines 889--913): `uniformWithReplacementSampling`,
  `uniformWithoutReplacementSampling`, `isAdmissibleSampling_uniformWithReplacement`,
  `isAdmissibleSampling_uniformWithoutReplacement`.
*  (945--965): `compGradDiff`,
  `avg_norm_compGradDiff_sq_le_lipschitz`, `avg_norm_compGradDiff_sq_le_convex`,
  `condExp_norm_compGradDiff_sq_le_lipschitz`, `condExp_norm_compGradDiff_sq_le_convex`.
*  (967--996) and  (1000--1007): `vrGrad`,
  `integral_vrGrad_eq`, `integral_norm_vrGrad_sub_sq_withReplacement_eq`,
  `integral_norm_vrGrad_sub_sq_withReplacement_le`,
  `integral_norm_vrGrad_sub_sq_withoutReplacement_eq`,
  `integral_norm_vrGrad_sub_sq_withoutReplacement_le`, `condExp_vrGrad_ae_eq`,
  `condExp_norm_vrGrad_sub_sq_withReplacement_ae_le`,
  `condExp_norm_vrGrad_sub_sq_withoutReplacement_ae_le`,
  `condExp_norm_vrGrad_sub_sq_cor_c1_lipschitz`, `condExp_norm_vrGrad_sub_sq_cor_c1_convex`.

## Formalization Notes

* In `spp_article.tex:293-297`, conjugate subgradient reciprocity under `(A1)` alone gives
  `y = ∇ f̂_i(z) ↔ z ∈ ∂ f̂_i*(y)` (`snsppUpdate_subdifferential_exact_iff`). Replacing `∂ f̂_i*`
  by `∇ f̂_i*` requires `(A4)` (`ConjugateAssumptions`) on `ξ_j ∈ 𝒟_{κ j}`
  (`snsppUpdate_exact_iff`) or strong convexity (`snsppUpdate_exact_iff_of_strongConvex`).
* In `lem:variance_replacement` (ii) and `cor:c1`, `(N - b) / (N - 1)` requires `2 ≤ N`; the
  case `N = 1, b = 1` has zero variance
  (`integral_norm_vrGrad_sub_sq_withoutReplacement_eq_zero_of_one`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix InnerProductSpace RealInnerProductSpace Gradient

namespace Papers.arxiv_2204_00406

/-! ### Section 3.2: Exact Stochastic Subproblem Equivalence -/

section SubproblemEquivalence

private lemma inGamma0_hatFI {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (i : Fin N) :
    VariationalAnalysis.InGamma0 (fun w ↦ (hatFI P MA.gamma i w : EReal)) := by
  have hp := TauCeti.isProper_coe (hatFI P MA.gamma i)
  have hl : LowerSemicontinuous (fun w ↦ (hatFI P MA.gamma i w : EReal)) :=
    (EReal.continuous_coe_iff.mpr (hasLipschitzGrad_hatFI MA i).continuous).lowerSemicontinuous
  have hs : VariationalAnalysis.IsStronglyConvexWith 0
      (fun w ↦ (hatFI P MA.gamma i w : EReal)) :=
    VariationalAnalysis.isStronglyConvexWith_coe_iff.mpr
      (by simpa [strongConvexOn_zero] using convexOn_hatFI MA i)
  exact ⟨⟨hp.ne_bot, hp.exists_ne_top⟩, hl, hs.convex_epigraph le_rfl⟩

/-- Conjugate subdifferential reciprocity for `hatFI P MA.gamma i` under `(A1)` (Beck Thm 4.20):
`z ∈ ∂ f̂_i*(y) ↔ y = ∇ f_i(z) + γ_i z`. -/
theorem mem_subdifferential_fenchelConjugate_hatFI_iff {N n : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) (i : Fin N)
    (z y : EuclideanSpace ℝ (Fin (m i))) :
    z ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin (m i))))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m i))))
          (fun w ↦ (hatFI P MA.gamma i w : EReal))) y ↔
      y = P.gradF i z + MA.gamma i • z := by
  rw [TauCeti.mem_subdifferential_fenchelConjugate_coe_iff
    (g := fun w ↦ P.gradF i w + MA.gamma i • w)
    (convexOn_hatFI MA i) ((hasLipschitzGrad_hatFI MA i).hasFDerivAt z), eq_comm]

/-- Under `(A1)` and `(A4)`, conjugate gradient inversion on `𝒟_i = int(dom(f̂_i*))` gives
`(y ∈ 𝒟_i ∧ ∇ f̂_i*(y) = z) ↔ y = ∇ f_i(z) + γ_i z`. -/
theorem gradient_fenchelConjugate_hatFI_eq_iff {N n : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA)
    (i : Fin N) (z y : EuclideanSpace ℝ (Fin (m i))) :
    (y ∈ intDomConj P MA.gamma i ∧
        gradient (fun w ↦ (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m i))))
          (fun u ↦ (hatFI P MA.gamma i u : EReal)) w).toReal) y = z) ↔
      y = P.gradF i z + MA.gamma i • z := by
  set gStar := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m i))))
    (fun u ↦ (hatFI P MA.gamma i u : EReal))
  have hg := (inGamma0_hatFI MA i).fenchelConjugate
  have hes := CA.conj_essSmooth i
  have hmem : y ∈ intDomConj P MA.gamma i ↔
      y ∈ interior {w : EuclideanSpace ℝ (Fin (m i)) | gStar w ≠ ⊤} := by
    rw [intDomConj_def, effDomConj_def]
  rw [← mem_subdifferential_fenchelConjugate_hatFI_iff MA i z y]
  change (y ∈ intDomConj P MA.gamma i ∧ gradient (fun w ↦ (gStar w).toReal) y = z) ↔
    z ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin (m i)))) gStar y
  refine ⟨fun ⟨hy, hgz⟩ ↦ ?_, fun hz ↦ ?_⟩
  · rw [hmem] at hy
    rw [hes.subdifferential_eq_singleton_of_mem_interior hg hy, Set.mem_singleton_iff, hgz]
  · have hy : y ∈ interior {w : EuclideanSpace ℝ (Fin (m i)) | gStar w ≠ ⊤} := by
      by_contra hnot; rw [hes.subdifferential_eq_empty_of_notMem_interior hg hnot] at hz; exact hz
    rw [hes.subdifferential_eq_singleton_of_mem_interior hg hy, Set.mem_singleton_iff] at hz
    exact ⟨hmem.mpr hy, hz.symm⟩

/-- When `hatFI P MA.gamma i` is `μ`-strongly convex (`0 < μ`), conjugate gradient inversion
holds globally: `∇ f̂_i*(y) = z ↔ y = ∇ f_i(z) + γ_i z`. -/
theorem gradient_fenchelConjugate_hatFI_eq_iff_of_strongConvex {N n : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) (i : Fin N) {μ : ℝ} (hμ : 0 < μ)
    (hstr : StrongConvexOn Set.univ μ (hatFI P MA.gamma i))
    (z y : EuclideanSpace ℝ (Fin (m i))) :
    gradient (fun w ↦ (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m i))))
        (fun u ↦ (hatFI P MA.gamma i u : EReal)) w).toReal) y = z ↔
      y = P.gradF i z + MA.gamma i • z := by
  have hlsc : LowerSemicontinuous (fun u ↦ (hatFI P MA.gamma i u : EReal)) :=
    (EReal.continuous_coe_iff.mpr (hasLipschitzGrad_hatFI MA i).continuous).lowerSemicontinuous
  obtain ⟨_, hconv, hlsc_s, hfin, _, hlip_s, _⟩ := fenchelConjugate_prop_strongly_convex hμ
    (TauCeti.isProper_coe _) hlsc (TauCeti.isStrongConvexEReal_coe hstr)
  set gStar := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m i))))
    (fun u ↦ (hatFI P MA.gamma i u : EReal))
  have hdom : {w | gStar w ≠ ⊤} = Set.univ := Set.eq_univ_of_forall hfin
  have hprop_s : VariationalAnalysis.IsProperPotential gStar :=
    VariationalAnalysis.isProperPotential_iff.mpr
      ⟨TauCeti.fenchelConjugate_coe_ne_bot _, ⟨y, hfin y⟩⟩
  have hes : VariationalAnalysis.IsRockafellarEssentiallySmooth gStar := by
    refine ⟨by rw [hdom, interior_univ]; exact Set.univ_nonempty,
      fun w _ ↦ (hlip_s.hasFDerivAt w).differentiableAt, fun w hw ↦ ?_⟩
    rw [hdom, interior_univ, frontier_univ] at hw; exact hw.elim
  have hy_int : y ∈ interior {w | gStar w ≠ ⊤} := by
    rw [hdom, interior_univ]; exact Set.mem_univ y
  rw [← mem_subdifferential_fenchelConjugate_hatFI_iff MA i z y,
    hes.subdifferential_eq_singleton_of_mem_interior ⟨hprop_s, hlsc_s, hconv⟩ hy_int,
    Set.mem_singleton_iff, eq_comm]

private lemma snsppUpdate_eq_proximalMap_of_dual {N n b : ℕ} {m : Fin N → ℕ}
    (P : CompositeProblem N n m) (γ : Fin N → ℝ) (α : ℝ≥0) (κ : Fin b → Fin N)
    (x xTilde xNext : EuclideanSpace ℝ (Fin n))
    {ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hξ : ∀ j : Fin b, ξ j = P.gradF (κ j) ((P.A (κ j)).toEuclideanLin xNext) +
      γ (κ j) • (P.A (κ j)).toEuclideanLin xNext) :
    snsppUpdate P γ α κ x xTilde ξ = TauCeti.proximalMap P.phi α
      (x - (α : ℝ) • (sampledGradF P κ xNext + vrShift P κ xTilde) -
        (α : ℝ) • (sampledM P γ κ).toEuclideanLin (xNext - x)) := by
  have hM_lin : (sampledM P γ κ).toEuclideanLin xNext = ((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b,
      γ (κ j) • (P.A (κ j))ᵀ.toEuclideanLin ((P.A (κ j)).toEuclideanLin xNext) := by
    rw [sampledM_apply, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, LinearMap.smul_apply, Matrix.mul_toEuclideanLin_apply])
  have hAdj : batchAdjointCLM P κ ξ =
      sampledGradF P κ xNext + (sampledM P γ κ).toEuclideanLin xNext := by
    rw [batchAdjointCLM_apply, sampledGradF_apply, hM_lin]
    simp_rw [hξ, map_add, map_smul, Finset.sum_add_distrib, smul_add]
  rw [snsppUpdate_apply, hAdj, hatVShift_apply]; congr 1; rw [map_sub]; module

private lemma snsppUpdate_iff_of_dual_iff {N n b : ℕ} {m : Fin N → ℕ}
    (P : CompositeProblem N n m) (γ : Fin N → ℝ) (α : ℝ≥0) (κ : Fin b → Fin N)
    (x xTilde xNext : EuclideanSpace ℝ (Fin n))
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) (Q : Fin b → Prop)
    (hQ : ∀ j : Fin b, Q j ↔ ξ j = P.gradF (κ j) ((P.A (κ j)).toEuclideanLin xNext) +
      γ (κ j) • (P.A (κ j)).toEuclideanLin xNext) :
    (xNext = snsppUpdate P γ α κ x xTilde ξ ∧ ∀ j : Fin b, Q j) ↔
      (xNext = TauCeti.proximalMap P.phi α
          (x - (α : ℝ) • (sampledGradF P κ xNext + vrShift P κ xTilde) -
            (α : ℝ) • (sampledM P γ κ).toEuclideanLin (xNext - x)) ∧
        ∀ j : Fin b, ξ j = P.gradF (κ j) ((P.A (κ j)).toEuclideanLin xNext) +
          γ (κ j) • (P.A (κ j)).toEuclideanLin xNext) := by
  simp_rw [hQ]
  exact ⟨fun ⟨hx, hξ⟩ ↦ ⟨hx.trans (snsppUpdate_eq_proximalMap_of_dual _ _ _ _ _ _ _ hξ), hξ⟩,
    fun ⟨hx, hξ⟩ ↦ ⟨hx.trans (snsppUpdate_eq_proximalMap_of_dual _ _ _ _ _ _ _ hξ).symm, hξ⟩⟩

/-- Subdifferential equivalence (`eqn:nonlinear_system_stochastic` ↔ `eqn:update_x_stochastic`,
`spp_article.tex:278-303`) under `(A1)` alone. -/
theorem snsppUpdate_subdifferential_exact_iff {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) (α : ℝ≥0) (κ : Fin b → Fin N)
    (x xTilde xNext : EuclideanSpace ℝ (Fin n))
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
    (xNext = snsppUpdate P MA.gamma α κ x xTilde ξ ∧
        ∀ j : Fin b, (P.A (κ j)).toEuclideanLin xNext ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
            (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
              (fun w ↦ (hatFI P MA.gamma (κ j) w : EReal))) (ξ j)) ↔
      (xNext = TauCeti.proximalMap P.phi α
          (x - (α : ℝ) • (sampledGradF P κ xNext + vrShift P κ xTilde) -
            (α : ℝ) • (sampledM P MA.gamma κ).toEuclideanLin (xNext - x)) ∧
        ∀ j : Fin b, ξ j = P.gradF (κ j) ((P.A (κ j)).toEuclideanLin xNext) +
          MA.gamma (κ j) • (P.A (κ j)).toEuclideanLin xNext) :=
  snsppUpdate_iff_of_dual_iff P MA.gamma α κ x xTilde xNext ξ _
    fun j ↦ mem_subdifferential_fenchelConjugate_hatFI_iff MA (κ j) _ _

/-- Exact stochastic subproblem equivalence (`eqn:nonlinear_system_stochastic` ↔
`eqn:update_x_stochastic`, `spp_article.tex:278-303`) under `(A1)` and `(A4)`. -/
theorem snsppUpdate_exact_iff {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA) (α : ℝ≥0) (κ : Fin b → Fin N)
    (x xTilde xNext : EuclideanSpace ℝ (Fin n))
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
    (xNext = snsppUpdate P MA.gamma α κ x xTilde ξ ∧
        ∀ j : Fin b, ξ j ∈ intDomConj P MA.gamma (κ j) ∧
          gradient (fun w ↦ (TauCeti.fenchelConjugate
            (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
            (fun u ↦ (hatFI P MA.gamma (κ j) u : EReal)) w).toReal) (ξ j) =
            (P.A (κ j)).toEuclideanLin xNext) ↔
      (xNext = TauCeti.proximalMap P.phi α
          (x - (α : ℝ) • (sampledGradF P κ xNext + vrShift P κ xTilde) -
            (α : ℝ) • (sampledM P MA.gamma κ).toEuclideanLin (xNext - x)) ∧
        ∀ j : Fin b, ξ j = P.gradF (κ j) ((P.A (κ j)).toEuclideanLin xNext) +
          MA.gamma (κ j) • (P.A (κ j)).toEuclideanLin xNext) :=
  snsppUpdate_iff_of_dual_iff P MA.gamma α κ x xTilde xNext ξ _
    fun j ↦ gradient_fenchelConjugate_hatFI_eq_iff MA CA (κ j) _ _

/-- Exact stochastic subproblem equivalence without interior-domain restriction when each
`hatFI P MA.gamma (κ j)` is `μ`-strongly convex (`0 < μ`). -/
theorem snsppUpdate_exact_iff_of_strongConvex {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) (α : ℝ≥0) (κ : Fin b → Fin N)
    {μ : ℝ} (hμ : 0 < μ) (hstr : ∀ j : Fin b, StrongConvexOn Set.univ μ (hatFI P MA.gamma (κ j)))
    (x xTilde xNext : EuclideanSpace ℝ (Fin n))
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
    (xNext = snsppUpdate P MA.gamma α κ x xTilde ξ ∧
        ∀ j : Fin b, gradient (fun w ↦ (TauCeti.fenchelConjugate
            (innerₗ (EuclideanSpace ℝ (Fin (m (κ j)))))
            (fun u ↦ (hatFI P MA.gamma (κ j) u : EReal)) w).toReal) (ξ j) =
            (P.A (κ j)).toEuclideanLin xNext) ↔
      (xNext = TauCeti.proximalMap P.phi α
          (x - (α : ℝ) • (sampledGradF P κ xNext + vrShift P κ xTilde) -
            (α : ℝ) • (sampledM P MA.gamma κ).toEuclideanLin (xNext - x)) ∧
        ∀ j : Fin b, ξ j = P.gradF (κ j) ((P.A (κ j)).toEuclideanLin xNext) +
          MA.gamma (κ j) • (P.A (κ j)).toEuclideanLin xNext) :=
  snsppUpdate_iff_of_dual_iff P MA.gamma α κ x xTilde xNext ξ _
    fun j ↦ gradient_fenchelConjugate_hatFI_eq_iff_of_strongConvex MA (κ j) hμ (hstr j) _ _

end SubproblemEquivalence

/-! ### Uniform Sampling With and Without Replacement (`lem:uniform_sampling`) -/

section UniformSampling

/-- Uniform sampling of a `b`-tuple from `Fin N` with replacement. -/
def uniformWithReplacementSampling (b N : ℕ) : Measure (Fin b → Fin N) :=
  Measure.pi fun _ : Fin b ↦ uniformOn (Set.univ : Set (Fin N))

/-- Unfolded definition of `uniformWithReplacementSampling`. -/
theorem uniformWithReplacementSampling_def (b N : ℕ) :
    uniformWithReplacementSampling b N =
      Measure.pi fun _ : Fin b ↦ uniformOn (Set.univ : Set (Fin N)) := by rfl

/-- `uniformWithReplacementSampling b N` coincides with `uniformOn Set.univ`. -/
@[simp, grind =]
theorem uniformWithReplacementSampling_eq_uniformOn (b N : ℕ) :
    uniformWithReplacementSampling b N = uniformOn (Set.univ : Set (Fin b → Fin N)) := by
  rw [uniformWithReplacementSampling_def, ← uniformOn_pi, Set.pi_univ]

/-- `uniformWithReplacementSampling b N` is a probability measure whenever `0 < N`. -/
theorem isProbabilityMeasure_uniformWithReplacementSampling {b N : ℕ} (hN : 0 < N) :
    IsProbabilityMeasure (uniformWithReplacementSampling b N) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [uniformWithReplacementSampling_def]; infer_instance

/-- Uniform sampling of a `b`-tuple from `Fin N` without replacement (`uniformOn` over
injective maps `κ : Fin b → Fin N`). -/
def uniformWithoutReplacementSampling (b N : ℕ) : Measure (Fin b → Fin N) :=
  uniformOn {κ : Fin b → Fin N | Function.Injective κ}

/-- Unfolded definition of `uniformWithoutReplacementSampling`. -/
theorem uniformWithoutReplacementSampling_def (b N : ℕ) :
    uniformWithoutReplacementSampling b N =
      uniformOn {κ : Fin b → Fin N | Function.Injective κ} := by rfl

/-- `uniformWithoutReplacementSampling b N` is a probability measure whenever `b ≤ N`. -/
theorem isProbabilityMeasure_uniformWithoutReplacementSampling {b N : ℕ} (hbN : b ≤ N) :
    IsProbabilityMeasure (uniformWithoutReplacementSampling b N) := by
  rw [uniformWithoutReplacementSampling_def]
  exact isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨Fin.castLE hbN, Fin.castLE_injective hbN⟩

private lemma integral_uniformOn_finset {Ω E : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {S : Finset Ω} (hS : S.Nonempty) (g : Ω → E) :
    ∫ ω, g ω ∂(uniformOn (S : Set Ω)) = (#S : ℝ)⁻¹ • ∑ ω ∈ S, g ω := by
  classical
  cases nonempty_fintype Ω
  have : IsProbabilityMeasure (uniformOn (S : Set Ω)) :=
    isProbabilityMeasure_uniformOn S.finite_toSet hS
  rw [integral_fintype Integrable.of_finite]
  have hreal (ω : Ω) : (uniformOn (S : Set Ω)).real {ω} = if ω ∈ S then (#S : ℝ)⁻¹ else 0 := by
    rw [measureReal_def, ← Finset.coe_singleton, uniformOn_apply_finset]
    by_cases hω : ω ∈ S
    · rw [Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hω), Finset.card_singleton,
        Nat.cast_one, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, one_div]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hω h).symm
    · rw [Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_right.mpr hω),
        Finset.card_empty, Nat.cast_zero, ENNReal.zero_div, ENNReal.toReal_zero]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hω).symm
  simp_rw [hreal, ite_smul, zero_smul]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.smul_sum]

private lemma integral_pi_uniformOn_eval {b N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (hN : 0 < N) (j : Fin b) (g : Fin N → E) :
    ∫ κ, g (κ j) ∂(uniformWithReplacementSampling b N) =
      ((N : ℝ)⁻¹ : ℝ) • ∑ i : Fin N, g i := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hmp := measurePreserving_eval (fun _ : Fin b ↦ uniformOn (Set.univ : Set (Fin N))) j
  rw [uniformWithReplacementSampling_def]
  have hmap := hmp.map_eq
  calc ∫ κ, g (κ j) ∂(Measure.pi fun _ : Fin b ↦ uniformOn (Set.univ : Set (Fin N)))
      = ∫ y, g y ∂((Measure.pi fun _ : Fin b ↦ uniformOn (Set.univ : Set (Fin N))).map
          (Function.eval j)) :=
        (integral_map (measurable_pi_apply j).aemeasurable
          continuous_of_discreteTopology.stronglyMeasurable.aestronglyMeasurable).symm
    _ = ∫ y, g y ∂(uniformOn (Set.univ : Set (Fin N))) := by rw [hmap]
    _ = ((N : ℝ)⁻¹ : ℝ) • ∑ i : Fin N, g i := by
        simpa only [Finset.coe_univ, Finset.card_univ, Fintype.card_fin] using
          integral_uniformOn_finset (Ω := Fin N) (S := Finset.univ) Finset.univ_nonempty g

/-- Uniform sampling with replacement is an admissible sampling procedure (`0 < b`, `0 < N`). -/
theorem isAdmissibleSampling_uniformWithReplacement {b N : ℕ} (hb : 0 < b) (hN : 0 < N) :
    IsAdmissibleSampling (uniformWithReplacementSampling b N) := by
  have : IsProbabilityMeasure (uniformWithReplacementSampling b N) :=
    isProbabilityMeasure_uniformWithReplacementSampling hN
  rw [isAdmissibleSampling_iff]
  refine ⟨this, fun {ℓ} z ↦ ?_⟩
  rw [integral_smul, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  simp_rw [integral_pi_uniformOn_eval hN _ z, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hb.ne'), one_mul]

private noncomputable def injFiberEquiv {b N : ℕ} (B : Finset (Fin N)) (_hB : #B = b) :
    {κ : Fin b → Fin N // Function.Injective κ ∧ Finset.univ.image κ = B} ≃ (Fin b ≃ B) where
  toFun κ := Equiv.ofBijective
    (fun j ↦ ⟨κ.1 j, by
      have h := Finset.mem_image_of_mem κ.1 (Finset.mem_univ j)
      rwa [κ.2.2] at h⟩)
    ⟨fun _ _ h ↦ κ.2.1 (congrArg Subtype.val h), fun ⟨i, hi⟩ ↦ by
      have hmem : i ∈ Finset.univ.image κ.1 := by rwa [κ.2.2]
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem; exact ⟨j, rfl⟩⟩
  invFun e := ⟨fun j ↦ (e j : Fin N), Subtype.val_injective.comp e.injective, by
    ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2,
      fun hi ↦ ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩⟩⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

private lemma card_injFiber {b N : ℕ} (B : Finset (Fin N)) (hB : #B = b) :
    #{κ ∈ Finset.univ.filter (fun κ : Fin b → Fin N ↦ Function.Injective κ) |
      Finset.univ.image κ = B} = Nat.factorial b := by
  classical
  let e₀ : B ≃ Fin b := Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans hB)
  have h1 := Fintype.card_congr (injFiberEquiv B hB)
  have h2 : Fintype.card (Fin b ≃ B) = Nat.factorial b := by
    rw [Fintype.card_congr ⟨(·.trans e₀), (·.trans e₀.symm),
      fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩, Fintype.card_perm, Fintype.card_fin]
  have h3 : Fintype.card {κ : Fin b → Fin N // Function.Injective κ ∧ Finset.univ.image κ = B} =
      #{κ ∈ Finset.univ.filter (fun κ : Fin b → Fin N ↦ Function.Injective κ) |
        Finset.univ.image κ = B} := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun κ ↦ ⟨κ.1, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, κ.2.1⟩, κ.2.2⟩⟩,
      fun κ ↦ ⟨κ.1, let h := Finset.mem_filter.mp κ.2; ⟨(Finset.mem_filter.mp h.1).2, h.2⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  omega

private lemma integral_uniformWithoutReplacementSampling_eq_sum {b N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (hbN : b ≤ N)
    (g : (Fin b → Fin N) → E) :
    ∫ κ, g κ ∂(uniformWithoutReplacementSampling b N) =
      (#(Finset.univ.filter (fun κ : Fin b → Fin N ↦ Function.Injective κ)) : ℝ)⁻¹ •
        ∑ κ ∈ Finset.univ.filter (fun κ : Fin b → Fin N ↦ Function.Injective κ), g κ := by
  let injS : Finset (Fin b → Fin N) := Finset.univ.filter Function.Injective
  have hinj_coe : (injS : Set (Fin b → Fin N)) = {κ | Function.Injective κ} := by
    ext κ; simp [injS]
  have hinj_ne : injS.Nonempty :=
    ⟨Fin.castLE hbN, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castLE_injective hbN⟩⟩
  rw [uniformWithoutReplacementSampling_def, ← hinj_coe, integral_uniformOn_finset hinj_ne]

private lemma integral_uniformWithoutReplacementSampling_congr {b N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (hbN : b ≤ N)
    {g₁ g₂ : (Fin b → Fin N) → E} (h : ∀ κ : Fin b → Fin N, Function.Injective κ → g₁ κ = g₂ κ) :
    ∫ κ, g₁ κ ∂(uniformWithoutReplacementSampling b N) =
      ∫ κ, g₂ κ ∂(uniformWithoutReplacementSampling b N) := by
  rw [integral_uniformWithoutReplacementSampling_eq_sum hbN,
    integral_uniformWithoutReplacementSampling_eq_sum hbN]
  exact congrArg _ (Finset.sum_congr rfl fun κ hκ ↦ h κ (Finset.mem_filter.mp hκ).2)

private lemma integral_uniformWithoutReplacementSampling_comp_image {b N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (hbN : b ≤ N)
    (G : Finset (Fin N) → E) :
    ∫ κ, G (Finset.univ.image κ) ∂(uniformWithoutReplacementSampling b N) =
      (Nat.choose N b : ℝ)⁻¹ • ∑ B ∈ (Finset.univ : Finset (Fin N)).powersetCard b, G B := by
  classical
  let injS : Finset (Fin b → Fin N) := Finset.univ.filter Function.Injective
  rw [integral_uniformWithoutReplacementSampling_eq_sum hbN]
  have hmaps : (injS : Set (Fin b → Fin N)).MapsTo (fun κ ↦ Finset.univ.image κ)
      ((Finset.univ : Finset (Fin N)).powersetCard b) := fun κ hκ ↦ by
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hκ).2]; simp⟩
  have hfib : ∑ κ ∈ injS, G (Finset.univ.image κ) =
      ∑ B ∈ (Finset.univ : Finset (Fin N)).powersetCard b, (Nat.factorial b : ℝ) • G B := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun κ ↦ G (Finset.univ.image κ))]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    have hconst : ∑ κ ∈ injS with Finset.univ.image κ = B, G (Finset.univ.image κ) =
        ∑ _κ ∈ injS with Finset.univ.image _κ = B, G B :=
      Finset.sum_congr rfl fun κ hκ ↦ by rw [(Finset.mem_filter.mp hκ).2]
    rw [hconst, Finset.sum_const, card_injFiber B (Finset.mem_powersetCard.mp hB).2,
      ← Nat.cast_smul_eq_nsmul ℝ]
  have hcardN : #injS = Nat.choose N b * Nat.factorial b := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hterm : ∀ B ∈ (Finset.univ : Finset (Fin N)).powersetCard b,
        #{κ ∈ injS | Finset.univ.image κ = B} = Nat.factorial b :=
      fun B hB ↦ card_injFiber B (Finset.mem_powersetCard.mp hB).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hcard : (#injS : ℝ) = (Nat.choose N b : ℝ) * (Nat.factorial b : ℝ) := by
    exact_mod_cast hcardN
  have hfac_ne : (Nat.factorial b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos b).ne'
  change (#injS : ℝ)⁻¹ • ∑ κ ∈ injS, G (Finset.univ.image κ) = _
  rw [hfib, hcard, ← Finset.smul_sum, smul_smul, mul_inv, mul_assoc,
    inv_mul_cancel₀ hfac_ne, mul_one]

/-- Uniform sampling without replacement is an admissible sampling procedure (`0 < b`, `b ≤ N`).
-/
theorem isAdmissibleSampling_uniformWithoutReplacement {b N : ℕ} (hb : 0 < b) (hbN : b ≤ N) :
    IsAdmissibleSampling (uniformWithoutReplacementSampling b N) := by
  rw [isAdmissibleSampling_iff]
  refine ⟨isProbabilityMeasure_uniformWithoutReplacementSampling hbN, fun {ℓ} z ↦ ?_⟩
  have hcongr := integral_uniformWithoutReplacementSampling_congr hbN
    (g₁ := fun κ ↦ ((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b, z (κ j))
    (g₂ := fun κ ↦ miniBatchAvg z (Finset.univ.image κ)) fun κ hκ ↦ by
      rw [miniBatchAvg_def, Finset.card_image_of_injective _ hκ, Finset.card_univ,
        Fintype.card_fin, Finset.sum_image (fun _ _ _ _ h ↦ hκ h)]
  rw [hcongr, integral_uniformWithoutReplacementSampling_comp_image hbN (miniBatchAvg z)]
  have hpow := miniBatchAvg_powersetCard_eq (S := (Finset.univ : Finset (Fin N)))
    (b := b) hb (by simpa using hbN) z
  simp only [Finset.card_univ, Fintype.card_fin] at hpow
  rw [hpow, miniBatchAvg_def, Finset.card_univ, Fintype.card_fin]

end UniformSampling

/-! ### Lemma A.2 (`lem:bound_zeta_i`): Component Gradient Difference Bounds -/

section LemmaA2

/-- Component gradient difference `ζ_i(x, x̃) = A_i^⊤ (∇ f_i(A_i x) - ∇ f_i(A_i x̃))`
(`spp_article.tex:945`). -/
def compGradDiff {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (x xTilde : EuclideanSpace ℝ (Fin n)) (i : Fin N) : EuclideanSpace ℝ (Fin n) :=
  (P.A i)ᵀ.toEuclideanLin
    (P.gradF i ((P.A i).toEuclideanLin x) - P.gradF i ((P.A i).toEuclideanLin xTilde))

/-- Unfolded definition of `compGradDiff`. -/
theorem compGradDiff_def {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (x xTilde : EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    compGradDiff P x xTilde i = (P.A i)ᵀ.toEuclideanLin
      (P.gradF i ((P.A i).toEuclideanLin x) - P.gradF i ((P.A i).toEuclideanLin xTilde)) := by
  rfl

@[simp, grind =]
theorem compGradDiff_apply {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (x xTilde : EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    compGradDiff P x xTilde i = (P.A i)ᵀ.toEuclideanLin
      (P.gradF i ((P.A i).toEuclideanLin x) - P.gradF i ((P.A i).toEuclideanLin xTilde)) := by
  rfl

/-- Splitting `compGradDiff P x xTilde i` as the difference of component gradients. -/
theorem compGradDiff_eq_sub {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (x xTilde : EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    compGradDiff P x xTilde i =
      (P.A i)ᵀ.toEuclideanLin (P.gradF i ((P.A i).toEuclideanLin x)) -
        (P.A i)ᵀ.toEuclideanLin (P.gradF i ((P.A i).toEuclideanLin xTilde)) := by
  rw [compGradDiff_apply, map_sub]

/-- Average of `compGradDiff P x xTilde i` equals `gradFFull P x - gradFFull P xTilde`. -/
theorem avg_compGradDiff_eq_sub {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (x xTilde : EuclideanSpace ℝ (Fin n)) :
    ((N : ℝ)⁻¹ : ℝ) • ∑ i : Fin N, compGradDiff P x xTilde i =
      gradFFull P x - gradFFull P xTilde := by
  simp_rw [compGradDiff_eq_sub, Finset.sum_sub_distrib, smul_sub, gradFFull_apply]

/-- Mini-batch average of `compGradDiff P x xTilde (κ j)` equals
`sampledGradF P κ x - sampledGradF P κ xTilde`. -/
theorem sampled_compGradDiff_eq_sub {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (κ : Fin b → Fin N) (x xTilde : EuclideanSpace ℝ (Fin n)) :
    ((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b, compGradDiff P x xTilde (κ j) =
      sampledGradF P κ x - sampledGradF P κ xTilde := by
  simp_rw [compGradDiff_eq_sub, Finset.sum_sub_distrib, smul_sub, sampledGradF_apply]

/-- Pointwise Lipschitz bound `‖ζ_i(x, x̃)‖ ≤ lBar * ‖x - x̃‖`. -/
theorem norm_compGradDiff_le {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (i : Fin N) (x xTilde : EuclideanSpace ℝ (Fin n)) :
    ‖compGradDiff P x xTilde i‖ ≤ lBar P MA * ‖x - xTilde‖ := by
  rw [compGradDiff_eq_sub]
  exact (norm_comp_grad_sub_le MA i x xTilde).trans
    (mul_le_mul_of_nonneg_right (mul_norm_A_sq_le_lBar MA i) (norm_nonneg _))

/-- Pointwise squared Lipschitz bound `‖ζ_i(x, x̃)‖^2 ≤ lBar^2 * ‖x - x̃‖^2`. -/
theorem norm_compGradDiff_sq_le {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (i : Fin N) (x xTilde : EuclideanSpace ℝ (Fin n)) :
    ‖compGradDiff P x xTilde i‖ ^ 2 ≤ lBar P MA ^ 2 * ‖x - xTilde‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_compGradDiff_le MA i x xTilde) 2
  simpa only [mul_pow] using h

/-- Deterministic Lemma A.2(i): `(1 / N) ∑_i ‖ζ_i(x, x̃)‖^2 ≤ lBar^2 * ‖x - x̃‖^2`. -/
theorem avg_norm_compGradDiff_sq_le_lipschitz {N n : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P)
    (x xTilde : EuclideanSpace ℝ (Fin n)) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, ‖compGradDiff P x xTilde i‖ ^ 2 ≤
      lBar P MA ^ 2 * ‖x - xTilde‖ ^ 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr P.N_pos
  have hsum : ∑ i : Fin N, ‖compGradDiff P x xTilde i‖ ^ 2 ≤
      (N : ℝ) * (lBar P MA ^ 2 * ‖x - xTilde‖ ^ 2) := by
    calc ∑ i : Fin N, ‖compGradDiff P x xTilde i‖ ^ 2
        ≤ ∑ _i : Fin N, lBar P MA ^ 2 * ‖x - xTilde‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ norm_compGradDiff_sq_le MA i x xTilde
      _ = (N : ℝ) * (lBar P MA ^ 2 * ‖x - xTilde‖ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (N : ℝ)⁻¹ * ∑ i : Fin N, ‖compGradDiff P x xTilde i‖ ^ 2
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (lBar P MA ^ 2 * ‖x - xTilde‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN.le)
    _ = lBar P MA ^ 2 * ‖x - xTilde‖ ^ 2 := by field_simp [hN.ne']

private lemma norm_grad_sub_sq_le_two_mul_bregman {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ y, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hlip : ∀ y z, ‖g y - g z‖ ≤ L * ‖y - z‖)
    (hconv : ConvexOn ℝ Set.univ f) (x xStar : E) :
    ‖g x - g xStar‖ ^ 2 ≤ 2 * L * (f x - f xStar - ⟪g xStar, x - xStar⟫_ℝ) := by
  let h : E → ℝ := fun y ↦ f y - f xStar - ⟪g xStar, y - xStar⟫_ℝ
  let dh : E → E := fun y ↦ g y - g xStar
  have hlip' : TauCeti.HasLipschitzGrad L h dh := by
    refine ⟨hL, fun y ↦ ?_, fun y z ↦ ?_⟩
    · have hd2 : HasFDerivAt (fun w ↦ ⟪g xStar, w - xStar⟫_ℝ) (innerSL ℝ (g xStar)) y :=
        ((innerSL ℝ (g xStar)).hasFDerivAt.sub_const _).congr_of_eventuallyEq
          (.of_forall fun w ↦ inner_sub_right _ _ _)
      exact (((hf y).sub_const _).sub hd2).congr_fderiv (by rw [map_sub (innerSL ℝ)])
    · simpa [dh, sub_sub_sub_cancel_right] using hlip y z
  have hmin : IsMinOn h Set.univ xStar := isMinOn_univ_iff.2 fun y ↦ by
    have htan := hconv.add_inner_le_of_hasFDerivAt (g := g) (hf xStar) y
    dsimp only [h]
    simp only [sub_self, inner_zero_right]
    linarith
  simpa [h, dh, sub_self, inner_zero_right] using
    hlip'.norm_grad_sq_le_two_mul_sub_of_isMin hmin x

private lemma compGradDiff_sq_le_bregman {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (i : Fin N)
    (hconv : ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin n) ↦
      P.f i ((P.A i).toEuclideanLin y)))
    (x xStar : EuclideanSpace ℝ (Fin n)) :
    ‖compGradDiff P x xStar i‖ ^ 2 ≤ 2 * lBar P MA *
      (P.f i ((P.A i).toEuclideanLin x) - P.f i ((P.A i).toEuclideanLin xStar) -
        ⟪(P.A i)ᵀ.toEuclideanLin (P.gradF i ((P.A i).toEuclideanLin xStar)),
          x - xStar⟫_ℝ) := by
  rw [compGradDiff_eq_sub]
  exact norm_grad_sub_sq_le_two_mul_bregman (lBar_nonneg MA) (hasFDerivAt_comp_lin P i)
    (fun y z ↦ (norm_comp_grad_sub_le MA i y z).trans
      (mul_le_mul_of_nonneg_right (mul_norm_A_sq_le_lBar MA i) (norm_nonneg _)))
    hconv x xStar

/-- Xiao–Zhang (2014, Lemma 3.4) single-point bound: when all `f_i` are convex and `x*`
minimizes `ψ` on `dom(φ)`, `(1 / N) ∑_i ‖ζ_i(x, x*)‖^2 ≤ 2 * lBar * (ψ(x) - ψ(x*))` for every
`x ∈ dom(φ)`. -/
theorem avg_norm_compGradDiff_sq_le_two_mul_sub {N n : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P)
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ Set.univ (P.f i))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_dom : P.phi xStar ≠ ⊤)
    (hxStar_min : IsMinOn (psiObjReal P) {z | P.phi z ≠ ⊤} xStar)
    {x : EuclideanSpace ℝ (Fin n)} (hx_dom : P.phi x ≠ ⊤) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, ‖compGradDiff P x xStar i‖ ^ 2 ≤
      2 * lBar P MA * (psiObjReal P x - psiObjReal P xStar) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr P.N_pos
  have hcomp_conv (i : Fin N) :
      ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin n) ↦ P.f i ((P.A i).toEuclideanLin y)) :=
    (hf_conv i).comp_linearMap (P.A i).toEuclideanLin
  have hfFull_conv : ConvexOn ℝ Set.univ (fFull P) := by
    have aux : ∀ s : Finset (Fin N), ConvexOn ℝ Set.univ
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ s, P.f i ((P.A i).toEuclideanLin y)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using convexOn_const (0 : ℝ) convex_univ
      | insert i s hi ih =>
        exact ((hcomp_conv i).add ih).congr fun y _ ↦ by rw [Finset.sum_insert hi]; rfl
    exact ((aux Finset.univ).smul (inv_nonneg.mpr hN.le)).congr fun y _ ↦ by
      dsimp only; rw [fFull_apply, smul_eq_mul]
  have hmin_ereal : ∀ z : EuclideanSpace ℝ (Fin n),
      TauCeti.erealCompositeObj (fFull P) P.phi xStar ≤
        TauCeti.erealCompositeObj (fFull P) P.phi z := fun z ↦ by
    rcases eq_or_ne (P.phi z) ⊤ with hzt | hzt
    · rw [TauCeti.erealCompositeObj_eq_top_iff.mpr hzt]; exact le_top
    · rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (P.phi_proper.ne_bot xStar) hxStar_dom,
        TauCeti.erealCompositeObj_eq_coe_compositeObj (P.phi_proper.ne_bot z) hzt,
        EReal.coe_le_coe_iff, ← psiObjReal_def, ← psiObjReal_def]
      exact hxStar_min hzt
  have hneg_sub := (TauCeti.neg_mem_subdifferential_iff_forall_erealCompositeObj_le
    P.phi_proper P.phi_convex hfFull_conv (hasFDerivAt_fFull P) xStar).mpr hmin_ereal
  have hphi_sub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ _) hneg_sub hx_dom
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm] at hphi_sub
  have hsum_le : ∑ i : Fin N, ‖compGradDiff P x xStar i‖ ^ 2 ≤
      2 * lBar P MA * ((N : ℝ) * (fFull P x - fFull P xStar -
        ⟪gradFFull P xStar, x - xStar⟫_ℝ)) := by
    calc ∑ i : Fin N, ‖compGradDiff P x xStar i‖ ^ 2
        ≤ 2 * lBar P MA * ∑ i : Fin N,
            (P.f i ((P.A i).toEuclideanLin x) - P.f i ((P.A i).toEuclideanLin xStar) -
              ⟪(P.A i)ᵀ.toEuclideanLin (P.gradF i ((P.A i).toEuclideanLin xStar)),
                x - xStar⟫_ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ ↦ compGradDiff_sq_le_bregman MA i (hcomp_conv i) x xStar
      _ = 2 * lBar P MA * ((N : ℝ) * (fFull P x - fFull P xStar -
            ⟪gradFFull P xStar, x - xStar⟫_ℝ)) := by
          congr 1; simp only [Finset.sum_sub_distrib, ← sum_inner, fFull_apply, gradFFull_apply,
            real_inner_smul_left]; field_simp [hN.ne']
  calc (N : ℝ)⁻¹ * ∑ i : Fin N, ‖compGradDiff P x xStar i‖ ^ 2
      ≤ (N : ℝ)⁻¹ * (2 * lBar P MA * ((N : ℝ) * (fFull P x - fFull P xStar -
          ⟪gradFFull P xStar, x - xStar⟫_ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN.le)
    _ = 2 * lBar P MA * (fFull P x - fFull P xStar - ⟪gradFFull P xStar, x - xStar⟫_ℝ) := by
        field_simp [hN.ne']
    _ ≤ 2 * lBar P MA * (psiObjReal P x - psiObjReal P xStar) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg two_pos.le (lBar_nonneg MA))
        rw [psiObjReal_apply, psiObjReal_apply]; linarith

/-- Deterministic Lemma A.2(ii): when all `f_i` are convex and `x*` minimizes `ψ` on `dom(φ)`,
`(1 / N) ∑_i ‖ζ_i(x, x̃)‖^2 ≤ 4 * lBar * (ψ(x) - ψ(x*) + ψ(x̃) - ψ(x*))` for `x, x̃ ∈ dom(φ)`. -/
theorem avg_norm_compGradDiff_sq_le_convex {N n : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P)
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ Set.univ (P.f i))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_dom : P.phi xStar ≠ ⊤)
    (hxStar_min : IsMinOn (psiObjReal P) {z | P.phi z ≠ ⊤} xStar)
    {x xTilde : EuclideanSpace ℝ (Fin n)} (hx_dom : P.phi x ≠ ⊤)
    (hxTilde_dom : P.phi xTilde ≠ ⊤) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, ‖compGradDiff P x xTilde i‖ ^ 2 ≤
      4 * lBar P MA * (psiObjReal P x - psiObjReal P xStar +
        (psiObjReal P xTilde - psiObjReal P xStar)) := by
  have hpt (i : Fin N) : ‖compGradDiff P x xTilde i‖ ^ 2 ≤
      2 * ‖compGradDiff P x xStar i‖ ^ 2 + 2 * ‖compGradDiff P xTilde xStar i‖ ^ 2 := by
    have hsub : compGradDiff P x xTilde i =
        compGradDiff P x xStar i - compGradDiff P xTilde xStar i := by
      simp only [compGradDiff_eq_sub]; abel
    have h0 : 0 ≤ ‖compGradDiff P x xStar i + compGradDiff P xTilde xStar i‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real] at h0; rw [hsub, norm_sub_sq_real]; linarith
  have hsum : (N : ℝ)⁻¹ * ∑ i : Fin N, ‖compGradDiff P x xTilde i‖ ^ 2 ≤
      2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖compGradDiff P x xStar i‖ ^ 2) +
        2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖compGradDiff P xTilde xStar i‖ ^ 2) := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hpt i
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Nat.cast_nonneg N))
    linarith
  have hx1 := avg_norm_compGradDiff_sq_le_two_mul_sub MA hf_conv hxStar_dom hxStar_min hx_dom
  have hx2 := avg_norm_compGradDiff_sq_le_two_mul_sub MA hf_conv hxStar_dom hxStar_min hxTilde_dom
  linarith

private lemma continuous_compGrad {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (i : Fin N) :
    Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦
      (P.A i)ᵀ.toEuclideanLin (P.gradF i ((P.A i).toEuclideanLin z))) :=
  (P.A i)ᵀ.toEuclideanLin.toContinuousLinearMap.continuous.comp
    ((P.gradF_continuous i).comp ((P.A i).toEuclideanLin.toContinuousLinearMap.continuous))

private lemma stronglyMeasurable_prod_fin_of_continuous {E F ι : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F]
    [SecondCountableTopology F] [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (g : E → ι → F) (hg : ∀ i : ι, Continuous (fun x ↦ g x i)) :
    StronglyMeasurable (fun p : E × ι ↦ g p.1 p.2) := by
  classical
  cases nonempty_fintype ι
  have heq : (fun p : E × ι ↦ g p.1 p.2) = fun p ↦ ∑ i : ι, if p.2 = i then g p.1 i else 0 := by
    ext p; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    ((hg i).stronglyMeasurable.comp_measurable measurable_fst).ite
      (measurable_snd (measurableSet_singleton i)) stronglyMeasurable_const

private lemma stronglyMeasurable_norm_compGradDiff_sq_prod {N n : ℕ} {m : Fin N → ℕ}
    (P : CompositeProblem N n m) :
    StronglyMeasurable (fun p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × Fin N ↦
      ‖compGradDiff P p.1.1 p.1.2 p.2‖ ^ 2) :=
  stronglyMeasurable_prod_fin_of_continuous
    (fun (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (i : Fin N) ↦
      ‖compGradDiff P p.1 p.2 i‖ ^ 2) fun i ↦ by
    simp_rw [compGradDiff_eq_sub]
    exact (continuous_norm.comp (((continuous_compGrad P i).comp continuous_fst).sub
      ((continuous_compGrad P i).comp continuous_snd))).pow 2

/-- Integrability of `ω ↦ ‖compGradDiff P (X ω) (XTilde ω) (I ω)‖^2` from `MemLp X 2 μ` and
`MemLp XTilde 2 μ` under `(A1)`. -/
theorem integrable_norm_compGradDiff_sq_of_memLp {N n : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X XTilde : Ω → EuclideanSpace ℝ (Fin n)} {I : Ω → Fin N}
    (hX : MemLp X 2 μ) (hXTilde : MemLp XTilde 2 μ) (hI : Measurable I) :
    Integrable (fun ω ↦ ‖compGradDiff P (X ω) (XTilde ω) (I ω)‖ ^ 2) μ := by
  have haes :=
    (stronglyMeasurable_norm_compGradDiff_sq_prod P).aestronglyMeasurable.comp_aemeasurable
      ((hX.aestronglyMeasurable.aemeasurable.prodMk
        hXTilde.aestronglyMeasurable.aemeasurable).prodMk hI.aemeasurable)
  have hdom : Integrable (fun ω ↦ lBar P MA ^ 2 * ‖X ω - XTilde ω‖ ^ 2) μ :=
    ((hX.sub hXTilde).integrable_norm_pow (by norm_num)).const_mul (lBar P MA ^ 2)
  refine hdom.mono' haes (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_compGradDiff_sq_le MA (I ω) (X ω) (XTilde ω)

private lemma condExp_norm_compGradDiff_sq_ae_eq_avg {N n : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} {Ω : Type*} {ℱ mΩ : MeasurableSpace Ω} (hm : ℱ ≤ mΩ)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X XTilde : Ω → EuclideanSpace ℝ (Fin n)}
    {I : Ω → Fin N} (hX : Measurable[ℱ] X) (hXTilde : Measurable[ℱ] XTilde) (hI : Measurable I)
    (hindep : Indep ((inferInstance : MeasurableSpace (Fin N)).comap I) ℱ μ)
    (hmap : μ.map I = uniformOn (Set.univ : Set (Fin N)))
    (hint : Integrable (fun ω ↦ ‖compGradDiff P (X ω) (XTilde ω) (I ω)‖ ^ 2) μ) :
    μ[fun ω ↦ ‖compGradDiff P (X ω) (XTilde ω) (I ω)‖ ^ 2 | ℱ] =ᵐ[μ]
      fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖compGradDiff P (X ω) (XTilde ω) i‖ ^ 2 := by
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (m := ℱ) (mΩ := mΩ) hm (hX.prodMk hXTilde) hI hindep
    (stronglyMeasurable_norm_compGradDiff_sq_prod P) hint
  refine hcond.trans (Eventually.of_forall fun ω ↦ ?_)
  rw [hmap]
  simpa only [Finset.coe_univ, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
    integral_uniformOn_finset (Ω := Fin N) (S := Finset.univ)
      ⟨⟨0, P.N_pos⟩, Finset.mem_univ _⟩ (fun i ↦ ‖compGradDiff P (X ω) (XTilde ω) i‖ ^ 2)

/-- Lemma A.2(i) (`lem:bound_zeta_i`, `spp_article.tex:948`): conditional second-moment Lipschitz
bound `E[‖ζ_I‖^2 | ℱ] ≤ lBar^2 * ‖X - X̃‖^2` a.s. -/
theorem condExp_norm_compGradDiff_sq_le_lipschitz {N n : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) {Ω : Type*} {ℱ mΩ : MeasurableSpace Ω}
    (hm : ℱ ≤ mΩ) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X XTilde : Ω → EuclideanSpace ℝ (Fin n)} {I : Ω → Fin N}
    (hX : Measurable[ℱ] X) (hXTilde : Measurable[ℱ] XTilde) (hI : Measurable I)
    (hindep : Indep ((inferInstance : MeasurableSpace (Fin N)).comap I) ℱ μ)
    (hmap : μ.map I = uniformOn (Set.univ : Set (Fin N)))
    (hint : Integrable (fun ω ↦ ‖compGradDiff P (X ω) (XTilde ω) (I ω)‖ ^ 2) μ) :
    μ[fun ω ↦ ‖compGradDiff P (X ω) (XTilde ω) (I ω)‖ ^ 2 | ℱ] ≤ᵐ[μ]
      fun ω ↦ lBar P MA ^ 2 * ‖X ω - XTilde ω‖ ^ 2 := by
  filter_upwards [condExp_norm_compGradDiff_sq_ae_eq_avg hm hX hXTilde hI hindep hmap hint]
    with ω hω
  exact hω ▸ avg_norm_compGradDiff_sq_le_lipschitz MA (X ω) (XTilde ω)

/-- Lemma A.2(ii) (`lem:bound_zeta_i`, `spp_article.tex:952-955`): when every `f_i` is convex
and `x*` minimizes `ψ` on `dom(φ)`,
`E[‖ζ_I‖^2 | ℱ] ≤ 4 * lBar * (ψ(X) - ψ(x*) + ψ(X̃) - ψ(x*))` a.s. -/
theorem condExp_norm_compGradDiff_sq_le_convex {N n : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P)
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ Set.univ (P.f i))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_dom : P.phi xStar ≠ ⊤)
    (hxStar_min : IsMinOn (psiObjReal P) {z | P.phi z ≠ ⊤} xStar)
    {Ω : Type*} {ℱ mΩ : MeasurableSpace Ω} (hm : ℱ ≤ mΩ) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X XTilde : Ω → EuclideanSpace ℝ (Fin n)} {I : Ω → Fin N}
    (hX : Measurable[ℱ] X) (hXTilde : Measurable[ℱ] XTilde) (hI : Measurable I)
    (hindep : Indep ((inferInstance : MeasurableSpace (Fin N)).comap I) ℱ μ)
    (hmap : μ.map I = uniformOn (Set.univ : Set (Fin N)))
    (hint : Integrable (fun ω ↦ ‖compGradDiff P (X ω) (XTilde ω) (I ω)‖ ^ 2) μ)
    (hX_dom : ∀ᵐ ω ∂μ, P.phi (X ω) ≠ ⊤) (hXTilde_dom : ∀ᵐ ω ∂μ, P.phi (XTilde ω) ≠ ⊤) :
    μ[fun ω ↦ ‖compGradDiff P (X ω) (XTilde ω) (I ω)‖ ^ 2 | ℱ] ≤ᵐ[μ]
      fun ω ↦ 4 * lBar P MA * (psiObjReal P (X ω) - psiObjReal P xStar +
        (psiObjReal P (XTilde ω) - psiObjReal P xStar)) := by
  filter_upwards [condExp_norm_compGradDiff_sq_ae_eq_avg hm hX hXTilde hI hindep hmap hint,
    hX_dom, hXTilde_dom] with ω hω hx hxT
  exact hω ▸ avg_norm_compGradDiff_sq_le_convex MA hf_conv hxStar_dom hxStar_min hx hxT

end LemmaA2

/-! ### Lemma A.3 (`lem:variance_replacement`) & Corollary A.4 (`cor:c1`) -/

section LemmaA3AndCorA4

/-- Variance-reduced gradient estimator `u(κ, x, x̃) = ∇ f_S(x) - ∇ f_S(x̃) + ∇ f(x̃)`
(`lem:variance_replacement`, `spp_article.tex:969`). -/
def vrGrad {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (κ : Fin b → Fin N)
    (x xTilde : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  sampledGradF P κ x - sampledGradF P κ xTilde + gradFFull P xTilde

/-- Unfolded definition of `vrGrad`. -/
theorem vrGrad_def {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (κ : Fin b → Fin N)
    (x xTilde : EuclideanSpace ℝ (Fin n)) :
    vrGrad P κ x xTilde = sampledGradF P κ x - sampledGradF P κ xTilde + gradFFull P xTilde := by
  rfl

@[simp, grind =]
theorem vrGrad_apply {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (κ : Fin b → Fin N)
    (x xTilde : EuclideanSpace ℝ (Fin n)) :
    vrGrad P κ x xTilde = sampledGradF P κ x - sampledGradF P κ xTilde + gradFFull P xTilde := by
  rfl

private lemma vrGrad_sub_eq_avg_centered {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (hb : 0 < b) (κ : Fin b → Fin N) (x xTilde : EuclideanSpace ℝ (Fin n)) :
    vrGrad P κ x xTilde - gradFFull P x =
      ((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b,
        (compGradDiff P x xTilde (κ j) - (gradFFull P x - gradFFull P xTilde)) := by
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have h1 : ((b : ℝ)⁻¹ : ℝ) • ∑ _j : Fin b, (gradFFull P x - gradFFull P xTilde) =
      gradFFull P x - gradFFull P xTilde := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ hb', one_smul]
  rw [Finset.sum_sub_distrib, smul_sub, h1, sampled_compGradDiff_eq_sub, vrGrad_apply]; abel

/-- Unbiasedness of `vrGrad` under any admissible sampling measure (`lem:variance_replacement`).
-/
theorem integral_vrGrad_eq {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    {μ : Measure (Fin b → Fin N)} (hμ : IsAdmissibleSampling μ)
    (x xTilde : EuclideanSpace ℝ (Fin n)) :
    ∫ κ, vrGrad P κ x xTilde ∂μ = gradFFull P x := by
  have : IsProbabilityMeasure μ := (isAdmissibleSampling_iff.mp hμ).1
  have hint12 : Integrable (fun κ ↦ sampledGradF P κ x - sampledGradF P κ xTilde) μ :=
    Integrable.of_finite
  simp_rw [vrGrad_apply]
  rw [integral_add hint12 Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite, integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
    admissible_sampledGradF_expectation P hμ x, admissible_sampledGradF_expectation P hμ xTilde]
  abel

/-- Exact variance identity under uniform sampling with replacement (`0 < b`,
`eqn:bound_variance_zeta`, `spp_article.tex:992`). -/
theorem integral_norm_vrGrad_sub_sq_withReplacement_eq {N n b : ℕ} {m : Fin N → ℕ}
    (P : CompositeProblem N n m) (hb : 0 < b) (x xTilde : EuclideanSpace ℝ (Fin n)) :
    ∫ κ, ‖vrGrad P κ x xTilde - gradFFull P x‖ ^ 2 ∂(uniformWithReplacementSampling b N) =
      (b : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖compGradDiff P x xTilde i - (gradFFull P x - gradFFull P xTilde)‖ ^ 2) := by
  have : IsProbabilityMeasure (uniformWithReplacementSampling b N) :=
    isProbabilityMeasure_uniformWithReplacementSampling P.N_pos
  let u : Fin N → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ compGradDiff P x xTilde i - (gradFFull P x - gradFFull P xTilde)
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.N_pos.ne'
  have hrew (κ : Fin b → Fin N) :
      ‖vrGrad P κ x xTilde - gradFFull P x‖ ^ 2 =
        (b : ℝ)⁻¹ ^ 2 * ∑ j₁ : Fin b, ∑ j₂ : Fin b, ⟪u (κ j₁), u (κ j₂)⟫_ℝ := by
    rw [vrGrad_sub_eq_avg_centered P hb κ x xTilde, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg b)), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ inner_sum _ _ _)
  simp_rw [hrew, integral_const_mul]
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  have hinner_sum (j₁ : Fin b) :
      (∫ κ, ∑ j₂ : Fin b, ⟪u (κ j₁), u (κ j₂)⟫_ℝ ∂(uniformWithReplacementSampling b N)) =
        ∑ j₂ : Fin b, ∫ κ, ⟪u (κ j₁), u (κ j₂)⟫_ℝ ∂(uniformWithReplacementSampling b N) :=
    integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)
  simp_rw [hinner_sum]
  have hu_mean : ∑ i : Fin N, u i = 0 := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    have hsum : ∑ i : Fin N, compGradDiff P x xTilde i =
        (N : ℝ) • (gradFFull P x - gradFFull P xTilde) := by
      rw [← avg_compGradDiff_eq_sub P x xTilde, smul_smul, mul_inv_cancel₀ hN', one_smul]
    rw [hsum, smul_sub, sub_self]
  have hu_coord (j : Fin b) : ∫ κ, u (κ j) ∂(uniformWithReplacementSampling b N) = 0 := by
    rw [integral_pi_uniformOn_eval P.N_pos j u, hu_mean, smul_zero]
  have hoff (j₁ j₂ : Fin b) (hne : j₁ ≠ j₂) :
      ∫ κ, ⟪u (κ j₁), u (κ j₂)⟫_ℝ ∂(uniformWithReplacementSampling b N) = 0 := by
    have : Nonempty (Fin N) := ⟨⟨0, P.N_pos⟩⟩
    have : ∀ _ : Fin b, IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin N))) :=
      fun _ ↦ isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    have hind : (fun κ : Fin b → Fin N ↦ u (κ j₁)) ⟂ᵢ[uniformWithReplacementSampling b N]
        (fun κ : Fin b → Fin N ↦ u (κ j₂)) := by
      rw [uniformWithReplacementSampling_def]
      exact (iIndepFun_pi (X := fun _ ↦ u)
        (fun _ ↦ (measurable_of_finite _).aemeasurable)).indepFun hne
    have hbil := hind.integral_bilin Integrable.of_finite Integrable.of_finite (innerSL ℝ)
    change ∫ κ, ⟪u (κ j₁), u (κ j₂)⟫_ℝ ∂(uniformWithReplacementSampling b N) =
      ⟪∫ κ, u (κ j₁) ∂(uniformWithReplacementSampling b N),
        ∫ κ, u (κ j₂) ∂(uniformWithReplacementSampling b N)⟫_ℝ at hbil
    rw [hbil, hu_coord j₁, hu_coord j₂, inner_zero_left]
  have hdiag (j : Fin b) :
      ∫ κ, ⟪u (κ j), u (κ j)⟫_ℝ ∂(uniformWithReplacementSampling b N) =
        (N : ℝ)⁻¹ * ∑ i : Fin N, ‖u i‖ ^ 2 := by
    simp_rw [real_inner_self_eq_norm_sq]
    simpa only [smul_eq_mul] using
      integral_pi_uniformOn_eval P.N_pos j (fun i ↦ ‖u i‖ ^ 2)
  have hdouble :
      (∑ j₁ : Fin b, ∑ j₂ : Fin b,
        ∫ κ, ⟪u (κ j₁), u (κ j₂)⟫_ℝ ∂(uniformWithReplacementSampling b N)) =
      (b : ℝ) * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖u i‖ ^ 2) := by
    calc ∑ j₁ : Fin b, ∑ j₂ : Fin b,
          ∫ κ, ⟪u (κ j₁), u (κ j₂)⟫_ℝ ∂(uniformWithReplacementSampling b N)
        = ∑ j₁ : Fin b, ∫ κ, ⟪u (κ j₁), u (κ j₁)⟫_ℝ ∂(uniformWithReplacementSampling b N) :=
          Finset.sum_congr rfl fun j₁ _ ↦
            Finset.sum_eq_single j₁ (fun j₂ _ hne ↦ hoff j₁ j₂ hne.symm) (by simp)
      _ = ∑ _j₁ : Fin b, (N : ℝ)⁻¹ * ∑ i : Fin N, ‖u i‖ ^ 2 :=
          Finset.sum_congr rfl fun j₁ _ ↦ hdiag j₁
      _ = (b : ℝ) * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖u i‖ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hdouble]; dsimp only [u]; field_simp [hb']

/-- Lemma A.3(i) deterministic form (`lem:variance_replacement`, `spp_article.tex:971, 992`):
under uniform sampling with replacement (`0 < b`),
`E‖u - ∇ f(x)‖^2 ≤ (1 / b) * ((1 / N) ∑_i ‖ζ_i(x, x̃)‖^2)`. -/
theorem integral_norm_vrGrad_sub_sq_withReplacement_le {N n b : ℕ} {m : Fin N → ℕ}
    (P : CompositeProblem N n m) (hb : 0 < b) (x xTilde : EuclideanSpace ℝ (Fin n)) :
    ∫ κ, ‖vrGrad P κ x xTilde - gradFFull P x‖ ^ 2 ∂(uniformWithReplacementSampling b N) ≤
      (b : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖compGradDiff P x xTilde i‖ ^ 2) := by
  rw [integral_norm_vrGrad_sub_sq_withReplacement_eq P hb x xTilde]
  have hmean : gradFFull P x - gradFFull P xTilde =
      miniBatchAvg (compGradDiff P x xTilde) Finset.univ := by
    rw [miniBatchAvg_def, Finset.card_univ, Fintype.card_fin, avg_compGradDiff_eq_sub]
  have hle := sum_norm_sub_miniBatchAvg_sq_le (Finset.univ : Finset (Fin N))
    (compGradDiff P x xTilde)
  rw [← hmean] at hle; gcongr

private lemma fpc_factor_nonneg {N b : ℕ} (hb : 0 < b) (hbN : b ≤ N) (hN2 : 2 ≤ N) :
    0 ≤ (N - b : ℝ) / ((N - 1 : ℝ) * b) :=
  div_nonneg (sub_nonneg.mpr (by exact_mod_cast hbN))
    (mul_pos (sub_pos.mpr (by exact_mod_cast (lt_of_lt_of_le one_lt_two hN2)))
      (Nat.cast_pos.mpr hb)).le

/-- Exact variance identity under uniform sampling without replacement (`0 < b`, `b ≤ N`, `2 ≤ N`,
`lem:variance_replacement` (ii)). -/
theorem integral_norm_vrGrad_sub_sq_withoutReplacement_eq {N n b : ℕ} {m : Fin N → ℕ}
    (P : CompositeProblem N n m) (hb : 0 < b) (hbN : b ≤ N) (hN2 : 2 ≤ N)
    (x xTilde : EuclideanSpace ℝ (Fin n)) :
    ∫ κ, ‖vrGrad P κ x xTilde - gradFFull P x‖ ^ 2 ∂(uniformWithoutReplacementSampling b N) =
      ((N - b : ℝ) / ((N - 1 : ℝ) * b)) * ((N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖compGradDiff P x xTilde i - (gradFFull P x - gradFFull P xTilde)‖ ^ 2) := by
  have hmean : gradFFull P x - gradFFull P xTilde =
      miniBatchAvg (compGradDiff P x xTilde) Finset.univ := by
    rw [miniBatchAvg_def, Finset.card_univ, Fintype.card_fin, avg_compGradDiff_eq_sub]
  have hcongr := integral_uniformWithoutReplacementSampling_congr hbN
    (g₁ := fun κ ↦ ‖vrGrad P κ x xTilde - gradFFull P x‖ ^ 2)
    (g₂ := fun κ ↦ ‖miniBatchAvg (compGradDiff P x xTilde) (Finset.univ.image κ) -
      miniBatchAvg (compGradDiff P x xTilde) Finset.univ‖ ^ 2) fun κ hκ ↦ by
    have hs : sampledGradF P κ x - sampledGradF P κ xTilde =
        miniBatchAvg (compGradDiff P x xTilde) (Finset.univ.image κ) := by
      rw [← sampled_compGradDiff_eq_sub, miniBatchAvg_def,
        Finset.card_image_of_injective _ hκ, Finset.card_univ, Fintype.card_fin,
        Finset.sum_image (fun _ _ _ _ h ↦ hκ h)]
    rw [show vrGrad P κ x xTilde - gradFFull P x =
      (sampledGradF P κ x - sampledGradF P κ xTilde) -
        (gradFFull P x - gradFFull P xTilde) by rw [vrGrad_apply]; abel, hs, hmean]
  rw [hcongr, integral_uniformWithoutReplacementSampling_comp_image hbN
    (fun B ↦ ‖miniBatchAvg (compGradDiff P x xTilde) B -
      miniBatchAvg (compGradDiff P x xTilde) Finset.univ‖ ^ 2), smul_eq_mul]
  have hid := inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq
    (S := (Finset.univ : Finset (Fin N))) (b := b) hb (by simpa using hbN) (by simpa using hN2)
    (compGradDiff P x xTilde)
  simpa only [Finset.card_univ, Fintype.card_fin, hmean] using hid

/-- Boundary case `N = 1, b = 1` of uniform without-replacement sampling has zero variance. -/
theorem integral_norm_vrGrad_sub_sq_withoutReplacement_eq_zero_of_one {n : ℕ} {m : Fin 1 → ℕ}
    (P : CompositeProblem 1 n m) (x xTilde : EuclideanSpace ℝ (Fin n)) :
    ∫ κ, ‖vrGrad P κ x xTilde - gradFFull P x‖ ^ 2 ∂(uniformWithoutReplacementSampling 1 1) =
      0 := by
  have h1 : ∀ κ : Fin 1 → Fin 1, vrGrad P κ x xTilde - gradFFull P x = 0 := fun κ ↦ by
    have hκ : κ = id := funext fun j ↦ Subsingleton.elim (κ j) (id j)
    subst hκ; rw [vrGrad_apply, sampledGradF_apply, sampledGradF_apply, gradFFull_apply]; simp
  simp_rw [h1, norm_zero, zero_pow two_ne_zero, integral_zero]

/-- Lemma A.3(ii) deterministic form (`lem:variance_replacement`, `spp_article.tex:972`): under
uniform sampling without replacement (`0 < b`, `b ≤ N`, `2 ≤ N`),
`E‖u - ∇ f(x)‖^2 ≤ ((N - b) / ((N - 1) * b)) * ((1 / N) ∑_i ‖ζ_i(x, x̃)‖^2)`. -/
theorem integral_norm_vrGrad_sub_sq_withoutReplacement_le {N n b : ℕ} {m : Fin N → ℕ}
    (P : CompositeProblem N n m) (hb : 0 < b) (hbN : b ≤ N) (hN2 : 2 ≤ N)
    (x xTilde : EuclideanSpace ℝ (Fin n)) :
    ∫ κ, ‖vrGrad P κ x xTilde - gradFFull P x‖ ^ 2 ∂(uniformWithoutReplacementSampling b N) ≤
      ((N - b : ℝ) / ((N - 1 : ℝ) * b)) *
        ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖compGradDiff P x xTilde i‖ ^ 2) := by
  rw [integral_norm_vrGrad_sub_sq_withoutReplacement_eq P hb hbN hN2 x xTilde]
  have hmean : gradFFull P x - gradFFull P xTilde =
      miniBatchAvg (compGradDiff P x xTilde) Finset.univ := by
    rw [miniBatchAvg_def, Finset.card_univ, Fintype.card_fin, avg_compGradDiff_eq_sub]
  have hle := sum_norm_sub_miniBatchAvg_sq_le (Finset.univ : Finset (Fin N))
    (compGradDiff P x xTilde)
  rw [← hmean] at hle
  have hfac := fpc_factor_nonneg hb hbN hN2
  gcongr

private lemma continuous_vrGrad_pair {N n b : ℕ} {m : Fin N → ℕ}
    (P : CompositeProblem N n m) (κ : Fin b → Fin N) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      vrGrad P κ p.1 p.2) := by
  simp_rw [vrGrad_apply, sampledGradF_apply, gradFFull_apply]
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b,
        (P.A (κ j))ᵀ.toEuclideanLin (P.gradF (κ j) ((P.A (κ j)).toEuclideanLin p.1))) :=
    (continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_compGrad P (κ j)).comp continuous_fst).const_smul ((b : ℝ)⁻¹ : ℝ)
  have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b,
        (P.A (κ j))ᵀ.toEuclideanLin (P.gradF (κ j) ((P.A (κ j)).toEuclideanLin p.2))) :=
    (continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_compGrad P (κ j)).comp continuous_snd).const_smul ((b : ℝ)⁻¹ : ℝ)
  have h3 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ((N : ℝ)⁻¹ : ℝ) • ∑ i : Fin N,
        (P.A i)ᵀ.toEuclideanLin (P.gradF i ((P.A i).toEuclideanLin p.2))) :=
    (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_compGrad P i).comp continuous_snd).const_smul ((N : ℝ)⁻¹ : ℝ)
  exact (h1.sub h2).add h3

private lemma stronglyMeasurable_vrGrad_prod {N n b : ℕ} {m : Fin N → ℕ}
    (P : CompositeProblem N n m) :
    StronglyMeasurable (fun p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (Fin b → Fin N) ↦ vrGrad P p.2 p.1.1 p.1.2) :=
  stronglyMeasurable_prod_fin_of_continuous
    (fun (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (κ : Fin b → Fin N) ↦
      vrGrad P κ p.1 p.2) (continuous_vrGrad_pair P)

private lemma stronglyMeasurable_norm_vrGrad_sub_sq_prod {N n b : ℕ} {m : Fin N → ℕ}
    (P : CompositeProblem N n m) :
    StronglyMeasurable (fun p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (Fin b → Fin N) ↦ ‖vrGrad P p.2 p.1.1 p.1.2 - gradFFull P p.1.1‖ ^ 2) :=
  stronglyMeasurable_prod_fin_of_continuous
    (fun (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (κ : Fin b → Fin N) ↦
      ‖vrGrad P κ p.1 p.2 - gradFFull P p.1‖ ^ 2)
    fun κ ↦ by
      have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          gradFFull P p.1) := by
        simp_rw [gradFFull_apply]
        exact (continuous_finsetSum Finset.univ fun i _ ↦
          (continuous_compGrad P i).comp continuous_fst).const_smul ((N : ℝ)⁻¹ : ℝ)
      exact (continuous_norm.comp ((continuous_vrGrad_pair P κ).sub h2)).pow 2

private lemma norm_sampledGradF_sub_le {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (κ : Fin b → Fin N) (x xTilde : EuclideanSpace ℝ (Fin n)) :
    ‖sampledGradF P κ x - sampledGradF P κ xTilde‖ ≤ lBar P MA * ‖x - xTilde‖ := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp only [sampledGradF_apply, CharP.cast_eq_zero, inv_zero, univ_eq_empty, sum_empty,
      smul_zero, sub_self, norm_zero]
    exact mul_nonneg (lBar_nonneg MA) (norm_nonneg _)
  · exact (hasLipschitzGrad_sampledF MA hb κ).lipschitz x xTilde

/-- Integrability of `vrGrad P (S ω) (X ω) (XTilde ω)` from `MemLp X 2 μ` and
`MemLp XTilde 2 μ` under `(A1)`. -/
theorem integrable_vrGrad_of_memLp {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {X XTilde : Ω → EuclideanSpace ℝ (Fin n)} {S : Ω → (Fin b → Fin N)}
    (hX : MemLp X 2 μ) (hXTilde : MemLp XTilde 2 μ) (hS : Measurable S) :
    Integrable (fun ω ↦ vrGrad P (S ω) (X ω) (XTilde ω)) μ := by
  have haes := (stronglyMeasurable_vrGrad_prod P).aestronglyMeasurable.comp_aemeasurable
    ((hX.aestronglyMeasurable.aemeasurable.prodMk
      hXTilde.aestronglyMeasurable.aemeasurable).prodMk hS.aemeasurable)
  have hfull_lip := (hasLipschitzGrad_fFull MA).2
  have hdom : Integrable (fun ω ↦ lBar P MA * ‖X ω - XTilde ω‖ +
      (lBar P MA * ‖XTilde ω‖ + ‖gradFFull P 0‖)) μ :=
    (((hX.sub hXTilde).integrable one_le_two).norm.const_mul (lBar P MA)).add
      (((hXTilde.integrable one_le_two).norm.const_mul (lBar P MA)).add
        (integrable_const ‖gradFFull P 0‖))
  refine hdom.mono' haes (Eventually.of_forall fun ω ↦ ?_)
  have hf_bound : ‖gradFFull P (XTilde ω)‖ ≤ lBar P MA * ‖XTilde ω‖ + ‖gradFFull P 0‖ := by
    have h0 := hfull_lip.lipschitz (XTilde ω) 0; rw [sub_zero] at h0
    linarith [norm_sub_norm_le (gradFFull P (XTilde ω)) (gradFFull P 0)]
  rw [vrGrad_apply]
  exact (norm_add_le _ _).trans (add_le_add (norm_sampledGradF_sub_le MA (S ω) _ _) hf_bound)

/-- Integrability of `‖vrGrad P (S ω) (X ω) (XTilde ω) - gradFFull P (X ω)‖^2` from
`MemLp X 2 μ` and `MemLp XTilde 2 μ` under `(A1)`. -/
theorem integrable_norm_vrGrad_sub_sq_of_memLp {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X XTilde : Ω → EuclideanSpace ℝ (Fin n)} {S : Ω → (Fin b → Fin N)}
    (hX : MemLp X 2 μ) (hXTilde : MemLp XTilde 2 μ) (hS : Measurable S) :
    Integrable (fun ω ↦ ‖vrGrad P (S ω) (X ω) (XTilde ω) - gradFFull P (X ω)‖ ^ 2) μ := by
  have haes :=
    (stronglyMeasurable_norm_vrGrad_sub_sq_prod P).aestronglyMeasurable.comp_aemeasurable
      ((hX.aestronglyMeasurable.aemeasurable.prodMk
        hXTilde.aestronglyMeasurable.aemeasurable).prodMk hS.aemeasurable)
  have hfull_lip := (hasLipschitzGrad_fFull MA).2
  have hdom : Integrable (fun ω ↦ 4 * lBar P MA ^ 2 * ‖X ω - XTilde ω‖ ^ 2) μ :=
    ((hX.sub hXTilde).integrable_norm_pow (by norm_num)).const_mul (4 * lBar P MA ^ 2)
  refine hdom.mono' haes (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hnorm : ‖vrGrad P (S ω) (X ω) (XTilde ω) - gradFFull P (X ω)‖ ≤
      2 * lBar P MA * ‖X ω - XTilde ω‖ := by
    rw [vrGrad_apply, show sampledGradF P (S ω) (X ω) - sampledGradF P (S ω) (XTilde ω) +
        gradFFull P (XTilde ω) - gradFFull P (X ω) =
        (sampledGradF P (S ω) (X ω) - sampledGradF P (S ω) (XTilde ω)) -
          (gradFFull P (X ω) - gradFFull P (XTilde ω)) by abel]
    calc ‖(sampledGradF P (S ω) (X ω) - sampledGradF P (S ω) (XTilde ω)) -
            (gradFFull P (X ω) - gradFFull P (XTilde ω))‖
        ≤ ‖sampledGradF P (S ω) (X ω) - sampledGradF P (S ω) (XTilde ω)‖ +
            ‖gradFFull P (X ω) - gradFFull P (XTilde ω)‖ := norm_sub_le _ _
      _ ≤ lBar P MA * ‖X ω - XTilde ω‖ + lBar P MA * ‖X ω - XTilde ω‖ :=
          add_le_add (norm_sampledGradF_sub_le MA (S ω) _ _) (hfull_lip.lipschitz _ _)
      _ = 2 * lBar P MA * ‖X ω - XTilde ω‖ := by ring
  simpa only [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- Lemma A.3 conditional unbiasedness (`lem:variance_replacement`, `spp_article.tex:969`):
if `S` is independent of `ℱ` with admissible marginal `ν`, then `E[u(S, X, X̃) | ℱ] = ∇ f(X)` a.s.
-/
theorem condExp_vrGrad_ae_eq {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    {Ω : Type*} {ℱ mΩ : MeasurableSpace Ω} (hm : ℱ ≤ mΩ) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X XTilde : Ω → EuclideanSpace ℝ (Fin n)} {S : Ω → (Fin b → Fin N)}
    (hX : Measurable[ℱ] X) (hXTilde : Measurable[ℱ] XTilde) (hS : Measurable S)
    (hindep : Indep ((inferInstance : MeasurableSpace (Fin b → Fin N)).comap S) ℱ μ)
    {ν : Measure (Fin b → Fin N)} (hmap : μ.map S = ν) (hν : IsAdmissibleSampling ν)
    (hint : Integrable (fun ω ↦ vrGrad P (S ω) (X ω) (XTilde ω)) μ) :
    μ[fun ω ↦ vrGrad P (S ω) (X ω) (XTilde ω) | ℱ] =ᵐ[μ] fun ω ↦ gradFFull P (X ω) := by
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (m := ℱ) (mΩ := mΩ) hm (hX.prodMk hXTilde) hS hindep (stronglyMeasurable_vrGrad_prod P) hint
  refine hcond.trans (Eventually.of_forall fun ω ↦ ?_)
  rw [hmap]; exact integral_vrGrad_eq P hν (X ω) (XTilde ω)

/-- Lemma A.3(i) conditional form (`lem:variance_replacement`, `spp_article.tex:971`): for uniform
sampling with replacement (`0 < b`), `E[‖u - ∇ f(X)‖^2 | ℱ] ≤ (1/b) * ((1/N) ∑_i ‖ζ_i(X, X̃)‖^2)`
a.s. -/
theorem condExp_norm_vrGrad_sub_sq_withReplacement_ae_le {N n b : ℕ} {m : Fin N → ℕ}
    (P : CompositeProblem N n m) (hb : 0 < b) {Ω : Type*} {ℱ mΩ : MeasurableSpace Ω}
    (hm : ℱ ≤ mΩ) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X XTilde : Ω → EuclideanSpace ℝ (Fin n)} {S : Ω → (Fin b → Fin N)}
    (hX : Measurable[ℱ] X) (hXTilde : Measurable[ℱ] XTilde) (hS : Measurable S)
    (hindep : Indep ((inferInstance : MeasurableSpace (Fin b → Fin N)).comap S) ℱ μ)
    (hmap : μ.map S = uniformWithReplacementSampling b N)
    (hint : Integrable (fun ω ↦ ‖vrGrad P (S ω) (X ω) (XTilde ω) - gradFFull P (X ω)‖ ^ 2) μ) :
    μ[fun ω ↦ ‖vrGrad P (S ω) (X ω) (XTilde ω) - gradFFull P (X ω)‖ ^ 2 | ℱ] ≤ᵐ[μ]
      fun ω ↦ (b : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖compGradDiff P (X ω) (XTilde ω) i‖ ^ 2) := by
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (m := ℱ) (mΩ := mΩ) hm (hX.prodMk hXTilde) hS hindep
    (stronglyMeasurable_norm_vrGrad_sub_sq_prod P) hint
  filter_upwards [hcond] with ω hω
  rw [hω, hmap]
  exact integral_norm_vrGrad_sub_sq_withReplacement_le P hb (X ω) (XTilde ω)

/-- Lemma A.3(ii) conditional form (`lem:variance_replacement`, `spp_article.tex:972`): for
uniform sampling without replacement (`0 < b`, `b ≤ N`, `2 ≤ N`),
`E[‖u - ∇ f(X)‖^2 | ℱ] ≤ ((N - b) / ((N - 1) * b)) * ((1 / N) ∑_i ‖ζ_i(X, X̃)‖^2)` a.s. -/
theorem condExp_norm_vrGrad_sub_sq_withoutReplacement_ae_le {N n b : ℕ} {m : Fin N → ℕ}
    (P : CompositeProblem N n m) (hb : 0 < b) (hbN : b ≤ N) (hN2 : 2 ≤ N)
    {Ω : Type*} {ℱ mΩ : MeasurableSpace Ω} (hm : ℱ ≤ mΩ) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X XTilde : Ω → EuclideanSpace ℝ (Fin n)} {S : Ω → (Fin b → Fin N)}
    (hX : Measurable[ℱ] X) (hXTilde : Measurable[ℱ] XTilde) (hS : Measurable S)
    (hindep : Indep ((inferInstance : MeasurableSpace (Fin b → Fin N)).comap S) ℱ μ)
    (hmap : μ.map S = uniformWithoutReplacementSampling b N)
    (hint : Integrable (fun ω ↦ ‖vrGrad P (S ω) (X ω) (XTilde ω) - gradFFull P (X ω)‖ ^ 2) μ) :
    μ[fun ω ↦ ‖vrGrad P (S ω) (X ω) (XTilde ω) - gradFFull P (X ω)‖ ^ 2 | ℱ] ≤ᵐ[μ]
      fun ω ↦ ((N - b : ℝ) / ((N - 1 : ℝ) * b)) *
        ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖compGradDiff P (X ω) (XTilde ω) i‖ ^ 2) := by
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (m := ℱ) (mΩ := mΩ) hm (hX.prodMk hXTilde) hS hindep
    (stronglyMeasurable_norm_vrGrad_sub_sq_prod P) hint
  filter_upwards [hcond] with ω hω
  rw [hω, hmap]
  exact integral_norm_vrGrad_sub_sq_withoutReplacement_le P hb hbN hN2 (X ω) (XTilde ω)

/-- Corollary A.4(i) (`cor:c1`, `spp_article.tex:1002`): conditional Lipschitz variance bound
`E[‖u - ∇ f(X)‖^2 | ℱ] ≤ (lBar^2 * τ / b) * ‖X - X̃‖^2` a.s., for both with-replacement (`τ = 1`)
and without-replacement (`τ = (N - b) / (N - 1)`, `2 ≤ N`) uniform sampling. -/
theorem condExp_norm_vrGrad_sub_sq_cor_c1_lipschitz {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) (hb : 0 < b) {τ : ℝ}
    {Ω : Type*} {ℱ mΩ : MeasurableSpace Ω} (hm : ℱ ≤ mΩ) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X XTilde : Ω → EuclideanSpace ℝ (Fin n)} {S : Ω → (Fin b → Fin N)}
    (hX : Measurable[ℱ] X) (hXTilde : Measurable[ℱ] XTilde) (hS : Measurable S)
    (hindep : Indep ((inferInstance : MeasurableSpace (Fin b → Fin N)).comap S) ℱ μ)
    (hmode : (μ.map S = uniformWithReplacementSampling b N ∧ τ = 1) ∨
      (2 ≤ N ∧ b ≤ N ∧ μ.map S = uniformWithoutReplacementSampling b N ∧
        τ = (N - b : ℝ) / (N - 1 : ℝ)))
    (hint : Integrable (fun ω ↦ ‖vrGrad P (S ω) (X ω) (XTilde ω) - gradFFull P (X ω)‖ ^ 2) μ) :
    μ[fun ω ↦ ‖vrGrad P (S ω) (X ω) (XTilde ω) - gradFFull P (X ω)‖ ^ 2 | ℱ] ≤ᵐ[μ]
      fun ω ↦ (lBar P MA ^ 2 * τ / b) * ‖X ω - XTilde ω‖ ^ 2 := by
  rcases hmode with ⟨hmap, rfl⟩ | ⟨hN2, hbN, hmap, rfl⟩
  · filter_upwards [condExp_norm_vrGrad_sub_sq_withReplacement_ae_le P hb hm hX hXTilde hS hindep
      hmap hint] with ω hω
    have hmul := mul_le_mul_of_nonneg_left
      (avg_norm_compGradDiff_sq_le_lipschitz MA (X ω) (XTilde ω))
      (inv_nonneg.mpr (Nat.cast_nonneg b))
    refine hω.trans (hmul.trans_eq ?_); ring
  · filter_upwards [condExp_norm_vrGrad_sub_sq_withoutReplacement_ae_le P hb hbN hN2 hm hX hXTilde
      hS hindep hmap hint] with ω hω
    have hmul := mul_le_mul_of_nonneg_left
      (avg_norm_compGradDiff_sq_le_lipschitz MA (X ω) (XTilde ω)) (fpc_factor_nonneg hb hbN hN2)
    have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hN1 : (N : ℝ) - 1 ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (lt_of_lt_of_le one_lt_two hN2).ne')
    refine hω.trans (hmul.trans_eq ?_)
    field_simp [hb', hN1]

/-- Corollary A.4(ii) (`cor:c1`, `spp_article.tex:1003-1006`): when every `f_i` is convex and
`x*` minimizes `ψ` on `dom(φ)`, `E[‖u - ∇ f(X)‖^2 | ℱ] ≤ (4 * lBar * τ / b) * (ψ(X) - ψ(x*) +
ψ(X̃) - ψ(x*))` a.s., for both with- and without-replacement uniform sampling. -/
theorem condExp_norm_vrGrad_sub_sq_cor_c1_convex {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P)
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ Set.univ (P.f i))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_dom : P.phi xStar ≠ ⊤)
    (hxStar_min : IsMinOn (psiObjReal P) {z | P.phi z ≠ ⊤} xStar)
    (hb : 0 < b) {τ : ℝ} {Ω : Type*} {ℱ mΩ : MeasurableSpace Ω} (hm : ℱ ≤ mΩ)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X XTilde : Ω → EuclideanSpace ℝ (Fin n)}
    {S : Ω → (Fin b → Fin N)} (hX : Measurable[ℱ] X) (hXTilde : Measurable[ℱ] XTilde)
    (hS : Measurable S)
    (hindep : Indep ((inferInstance : MeasurableSpace (Fin b → Fin N)).comap S) ℱ μ)
    (hmode : (μ.map S = uniformWithReplacementSampling b N ∧ τ = 1) ∨
      (2 ≤ N ∧ b ≤ N ∧ μ.map S = uniformWithoutReplacementSampling b N ∧
        τ = (N - b : ℝ) / (N - 1 : ℝ)))
    (hint : Integrable (fun ω ↦ ‖vrGrad P (S ω) (X ω) (XTilde ω) - gradFFull P (X ω)‖ ^ 2) μ)
    (hX_dom : ∀ᵐ ω ∂μ, P.phi (X ω) ≠ ⊤) (hXTilde_dom : ∀ᵐ ω ∂μ, P.phi (XTilde ω) ≠ ⊤) :
    μ[fun ω ↦ ‖vrGrad P (S ω) (X ω) (XTilde ω) - gradFFull P (X ω)‖ ^ 2 | ℱ] ≤ᵐ[μ]
      fun ω ↦ (4 * lBar P MA * τ / b) *
        (psiObjReal P (X ω) - psiObjReal P xStar +
          (psiObjReal P (XTilde ω) - psiObjReal P xStar)) := by
  rcases hmode with ⟨hmap, rfl⟩ | ⟨hN2, hbN, hmap, rfl⟩
  · filter_upwards [condExp_norm_vrGrad_sub_sq_withReplacement_ae_le P hb hm hX hXTilde hS hindep
      hmap hint, hX_dom, hXTilde_dom] with ω hω hx hxT
    have hmul := mul_le_mul_of_nonneg_left
      (avg_norm_compGradDiff_sq_le_convex MA hf_conv hxStar_dom hxStar_min hx hxT)
      (inv_nonneg.mpr (Nat.cast_nonneg b))
    refine hω.trans (hmul.trans_eq ?_); ring
  · filter_upwards [condExp_norm_vrGrad_sub_sq_withoutReplacement_ae_le P hb hbN hN2 hm hX hXTilde
      hS hindep hmap hint, hX_dom, hXTilde_dom] with ω hω hx hxT
    have hmul := mul_le_mul_of_nonneg_left
      (avg_norm_compGradDiff_sq_le_convex MA hf_conv hxStar_dom hxStar_min hx hxT)
      (fpc_factor_nonneg hb hbN hN2)
    have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hN1 : (N : ℝ) - 1 ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (lt_of_lt_of_le one_lt_two hN2).ne')
    refine hω.trans (hmul.trans_eq ?_)
    field_simp [hb', hN1]

end LemmaA3AndCorA4

end Papers.arxiv_2204_00406
