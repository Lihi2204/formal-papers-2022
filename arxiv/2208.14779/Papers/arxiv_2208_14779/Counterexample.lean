module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Carrizo Vergara, "Necessary and
   sufficient conditions for a family of continuous functions to form a Karhunen-Lo\`eve basis",
   arXiv:2208.14779, https://arxiv.org/abs/2208.14779. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2208_14779.Defs

import PaperLib.Probability.BrownianMotion.KarhunenLoeveBridge
import PaperLib.Probability.Process.CovarianceKernelClosure
import TauCeti.Analysis.Fourier.SineSeries

/-!
# Clopen-Null Obstruction and Concrete Counterexample for Karhunen–Loève Sufficiency

This module formalizes the general clopen-null obstruction and the concrete counterexample
refuting the unamended sufficiency direction of the continuous Karhunen–Loève basis
characterization on compact subsets of Euclidean space (`arXiv:2208.14779v1`, Ricardo Carrizo
Vergara, *Necessary and sufficient conditions for a family of continuous functions to form a
Karhunen-Loève basis*, August 2022), proved in Lean under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **General Clopen-Null Obstruction**: If a compact domain `D ⊆ ℝ^d` contains a nonempty clopen
   subset `U ⊆ D` of induced Lebesgue measure zero, any `L²(D)`-orthonormal continuous family `f`
   and strictly positive sequence `lam` with equicontinuous diagonal partial sums can be perturbed
   on `U` to an `L²(D)`-orthonormal continuous family `f'` whose diagonal partial sums remain
   uniformly equicontinuous while the kernel partial sums diverge pointwise on `U` and admit no
   uniform continuous limit on `D × D`
   (`Papers.«arxiv-2208.14779».exists_orthonormal_equicontinuous_not_tendsto_of_clopen_null`).
2. **1D Euclidean Coordinate Bridges and Domains**: Homeomorphic and measure-preserving bridges
   between `EuclideanSpace ℝ (Fin 1)` and `ℝ`
   (`Papers.«arxiv-2208.14779».euclidFinOneHomeomorph`,
   `Papers.«arxiv-2208.14779».euclidFinOneMeasurableEquiv`,
   `Papers.«arxiv-2208.14779».measurePreserving_euclidFinOne`,
   `Papers.«arxiv-2208.14779».integral_subtype_coord_eq_interval`,
   `Papers.«arxiv-2208.14779».orthonormal_sin_interval`), together with the regular closed
   preconnected unit-interval domain `Papers.«arxiv-2208.14779».klUnitIntervalDomain` (`[0, 1]`)
   and the counterexample domain `Papers.«arxiv-2208.14779».klCounterexampleDomain` (`[0, 1] ∪ {2}`)
   whose induced Lebesgue measure fails `IsOpenPosMeasure`.
3. **Concrete Counterexample on `[0, 1] ∪ {2}`**: The explicit continuous orthonormal Hilbert basis
   `Papers.«arxiv-2208.14779».klCounterexampleBasis` with geometric eigenvalues
   `Papers.«arxiv-2208.14779».klCounterexampleEigenval` (`2⁻¹ ^ (n + 1)`) has uniformly
   equicontinuous diagonal partial sums on `[0, 1] ∪ {2}`, yet diverges to `+∞` at the isolated
   point `2`, refuting the unamended sufficiency claim
   (`Papers.«arxiv-2208.14779».refutation_unamended_klBasis_sufficiency`).
4. **Sharp `L²(D × D)` Limit Kernel and Mercer `IsOpenPosMeasure` Sharpness**: On `[0, 1] ∪ {2}`,
   the kernel partial sums of `klCounterexampleBasis` and `klCounterexampleEigenval` converge in
   `L²(D × D)` to the continuous covariance kernel
   `Papers.«arxiv-2208.14779».klCounterexampleLimitKernel` without converging pointwise at `(2, 2)`
   or uniformly on `D × D`
   (`exists_tendsto_toCompactProdL2_not_tendstoUniformly_klCounterexample`), and the rank-one kernel
   `(x, y) ↦ max 0 (x 0 - 1) * max 0 (y 0 - 1)` gives a continuous covariance kernel with value `1`
   at `(2, 2)` that vanishes in `L²(D × D)` and admits no Mercer expansion
   (`Papers.«arxiv-2208.14779».exists_continuous_covKernel_not_mercer_of_not_isOpenPosMeasure`).

## Main declarations

* `Papers.«arxiv-2208.14779».exists_orthonormal_equicontinuous_not_tendsto_of_clopen_null`.
* `Papers.«arxiv-2208.14779».euclidFinOneHomeomorph`,
  `Papers.«arxiv-2208.14779».euclidFinOneMeasurableEquiv`,
  `Papers.«arxiv-2208.14779».euclidFinOneMeasurableEquiv_apply`,
  `Papers.«arxiv-2208.14779».measurePreserving_euclidFinOne`,
  `Papers.«arxiv-2208.14779».dist_euclidFinOne`,
  `Papers.«arxiv-2208.14779».integral_subtype_coord_eq_interval`,
  `Papers.«arxiv-2208.14779».orthonormal_sin_interval`.
* `Papers.«arxiv-2208.14779».klUnitIntervalDomain`,
  `Papers.«arxiv-2208.14779».klUnitIntervalDomain_def`,
  `Papers.«arxiv-2208.14779».mem_klUnitIntervalDomain`,
  `Papers.«arxiv-2208.14779».isCompact_klUnitIntervalDomain`,
  `Papers.«arxiv-2208.14779».subset_closure_interior_klUnitIntervalDomain`,
  `Papers.«arxiv-2208.14779».isOpenPosMeasure_klUnitIntervalDomain`,
  `Papers.«arxiv-2208.14779».isPreconnected_klUnitIntervalDomain`.
* `Papers.«arxiv-2208.14779».klCounterexampleDomain`,
  `Papers.«arxiv-2208.14779».klCounterexampleDomain_def`,
  `Papers.«arxiv-2208.14779».mem_klCounterexampleDomain`,
  `Papers.«arxiv-2208.14779».isCompact_klCounterexampleDomain`,
  `Papers.«arxiv-2208.14779».not_isOpenPosMeasure_klCounterexampleDomain`.
* `Papers.«arxiv-2208.14779».klCounterexampleBasis`,
  `Papers.«arxiv-2208.14779».klCounterexampleBasis_def`,
  `Papers.«arxiv-2208.14779».klCounterexampleBasis_apply`,
  `Papers.«arxiv-2208.14779».orthonormal_klCounterexampleBasis`,
  `Papers.«arxiv-2208.14779».hilbertBasis_klCounterexampleBasis`,
  `Papers.«arxiv-2208.14779».klCounterexampleEigenval`,
  `Papers.«arxiv-2208.14779».klCounterexampleEigenval_def`,
  `Papers.«arxiv-2208.14779».klCounterexampleEigenval_apply`,
  `Papers.«arxiv-2208.14779».klCounterexampleEigenval_pos`,
  `Papers.«arxiv-2208.14779».summable_klCounterexampleEigenval`,
  `Papers.«arxiv-2208.14779».memℓp_one_klCounterexampleEigenval`,
  `Papers.«arxiv-2208.14779».uniformEquicontinuous_klCounterexampleDiag`,
  `Papers.«arxiv-2208.14779».equicontinuous_klCounterexampleDiag`,
  `Papers.«arxiv-2208.14779».not_exists_tendsto_klCounterexampleKernel_isolated`,
  `Papers.«arxiv-2208.14779».not_exists_tendstoUniformly_klCounterexampleKernel`,
  `Papers.«arxiv-2208.14779».refutation_unamended_klBasis_sufficiency`,
  `Papers.«arxiv-2208.14779».not_unamended_klBasis_theorem`,
  `Papers.«arxiv-2208.14779».not_unamended_complete_klBasis_theorem`.
* `Papers.«arxiv-2208.14779».klCounterexampleLimitKernel`,
  `Papers.«arxiv-2208.14779».klCounterexampleLimitKernel_def`,
  `Papers.«arxiv-2208.14779».klCounterexampleLimitKernel_apply`,
  `Papers.«arxiv-2208.14779».isCovarianceKernel_klCounterexampleLimitKernel`,
  `Papers.«arxiv-2208.14779».tendsto_toCompactProdL2_klCounterexample`,
  `Papers.«arxiv-2208.14779».exists_tendsto_toCompactProdL2_not_tendstoUniformly_klCounterexample`
  and `Papers.«arxiv-2208.14779».exists_continuous_covKernel_not_mercer_of_not_isOpenPosMeasure`.

## Source correspondence

* `CarrizoV_-_Necessary_and_sufficient_conditions_for_KL_basis.tex`
  (`arXiv:2208.14779v1`): `\label{Theo:KLbasisNecSuf}`, `\label{Eq:KExpansion}`,
  `\label{Eq:LimitExpansion}`, and `\label{Eq:DefVn}`.

## Formalization Notes

* **Theorem 0.1 (`\label{Theo:KLbasisNecSuf}`, `arXiv:2208.14779v1`)**: The unamended
  sufficiency direction stated for arbitrary compact sets `D ⊆ ℝ^d` omits the hypothesis that
  the induced Lebesgue subtype measure on `D` is open-positive (`Measure.IsOpenPosMeasure`, i.e.,
  that `D` has no nonempty clopen subset of Lebesgue measure zero), as witnessed generally by
  `Papers.«arxiv-2208.14779».exists_orthonormal_equicontinuous_not_tendsto_of_clopen_null`,
  concretely on `[0, 1] ∪ {2}` (with `D.Nonempty` and a complete `HilbertBasis` of `L²(D)`) by
  `Papers.«arxiv-2208.14779».refutation_unamended_klBasis_sufficiency`, and as literal negations
  by `Papers.«arxiv-2208.14779».not_unamended_klBasis_theorem` and
  `Papers.«arxiv-2208.14779».not_unamended_complete_klBasis_theorem`.
  Even when `klKernelPartialSum` converges in `L²(D × D)` to the continuous covariance kernel
  `Papers.«arxiv-2208.14779».klCounterexampleLimitKernel`, uniform and isolated-point convergence
  still fail (`exists_tendsto_toCompactProdL2_not_tendstoUniformly_klCounterexample`), and without
  `IsOpenPosMeasure`, Mercer's expansion (`\label{Eq:KExpansion}`) fails for continuous
  covariance kernels supported on measure-zero clopen components
  (`Papers.«arxiv-2208.14779».exists_continuous_covKernel_not_mercer_of_not_isOpenPosMeasure`).
-/

public section
noncomputable section

namespace Papers.arxiv_2208_14779

open Filter Finset Function MeasureTheory Topology
open scoped ENNReal NNReal InnerProductSpace Real

/-! ### 1. General clopen-null obstruction -/

section ClopenNullObstruction

/-- **Clopen-null obstruction to unamended Karhunen–Loève sufficiency**: if a compact Euclidean
domain `D ⊆ ℝ^d` contains a nonempty clopen subset `U ⊆ D` of induced Lebesgue measure zero,
then any `L²(D)`-orthonormal continuous family `f` and positive sequence `lam` with equicontinuous
diagonal partial sums can be modified on `U` to an `L²(D)`-orthonormal continuous family `f'`
whose diagonal partial sums remain uniformly equicontinuous, while the kernel partial sums diverge
pointwise on `U` and admit no uniform continuous limit on `D × D`. -/
theorem exists_orthonormal_equicontinuous_not_tendsto_of_clopen_null
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {U : Set D} (hU_clopen : IsClopen U) (hU_ne : U.Nonempty)
    (hU_zero : (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume) U = 0)
    (f : ℕ → C(D, ℝ)) (hf : Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f n)))
    {lam : ℕ → ℝ} (hlam_pos : ∀ n, 0 < lam n)
    (heq : Equicontinuous (fun n (x : D) ↦ klDiagPartialSum f lam n x)) :
    ∃ f' : ℕ → C(D, ℝ),
      Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f' n)) ∧
      UniformEquicontinuous (fun n (x : D) ↦ klDiagPartialSum f' lam n x) ∧
      Equicontinuous (fun n (x : D) ↦ klDiagPartialSum f' lam n x) ∧
      (∀ x ∈ U, ¬ ∃ L : ℝ,
        Tendsto (fun n ↦ klKernelPartialSum f' lam n (x, x)) atTop (𝓝 L)) ∧
      ¬ ∃ K : C(D × D, ℝ),
        TendstoUniformly (fun n p ↦ klKernelPartialSum f' lam n p) K atTop := by
  classical
  let μ := Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  have hf'_cont (n : ℕ) : Continuous (fun x : D ↦ if x ∈ U then √((lam n)⁻¹) else f n x) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ U
    · refine (continuousAt_const (y := √((lam n)⁻¹))).congr ?_
      filter_upwards [hU_clopen.isOpen.mem_nhds hx] with y hy
      exact (ite_eq_left hy).symm
    · refine (f n).continuous.continuousAt.congr ?_
      filter_upwards [hU_clopen.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact (ite_eq_right hy).symm
  let f' : ℕ → C(D, ℝ) := fun n ↦ ⟨fun x ↦ if x ∈ U then √((lam n)⁻¹) else f n x, hf'_cont n⟩
  have hf'_ae (n : ℕ) : (f' n : D → ℝ) =ᵐ[μ] (f n : D → ℝ) := by
    rw [EventuallyEq, ae_iff]
    exact measure_mono_null (fun x hx ↦ by_contra fun hnot ↦ hx (ite_eq_right hnot)) hU_zero
  have horth : Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f' n)) := by
    rw [orthonormal_toCompactDomainL2_iff hD]
    have horth_f := (orthonormal_toCompactDomainL2_iff hD).mp hf
    refine ⟨fun n ↦ ?_, fun n m hnm ↦ ?_⟩
    · rw [← horth_f.1 n]
      exact integral_congr_ae ((hf'_ae n).mono fun x hx ↦ by dsimp only; rw [hx])
    · rw [← horth_f.2 n m hnm]
      exact integral_congr_ae ((hf'_ae n).mp ((hf'_ae m).mono fun x hxm hxn ↦ by
        dsimp only; rw [hxn, hxm]))
  have hdiag_U (n : ℕ) {x : D} (hx : x ∈ U) : klDiagPartialSum f' lam n x = (n : ℝ) + 1 := by
    rw [klDiagPartialSum_apply]
    have hterm : ∀ j ∈ Finset.Iic n, lam j * (f' j x) ^ 2 = 1 := fun j _ ↦ by
      have hfj : f' j x = √((lam j)⁻¹) := ite_eq_left hx
      rw [hfj, Real.sq_sqrt (inv_nonneg.mpr (hlam_pos j).le), mul_inv_cancel₀ (hlam_pos j).ne']
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Iic, nsmul_eq_mul, mul_one]
    push_cast; ring
  have hdiag_compl (n : ℕ) {x : D} (hx : x ∉ U) :
      klDiagPartialSum f' lam n x = klDiagPartialSum f lam n x := by
    simp only [klDiagPartialSum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [show f' j x = f j x from ite_eq_right hx]
  have heq' : Equicontinuous (fun n (x : D) ↦ klDiagPartialSum f' lam n x) := by
    intro x₀ W hW
    by_cases hx₀ : x₀ ∈ U
    · filter_upwards [hU_clopen.isOpen.mem_nhds hx₀] with x hx n
      rw [hdiag_U n hx₀, hdiag_U n hx]; exact refl_mem_uniformity hW
    · filter_upwards [heq x₀ W hW, hU_clopen.isClosed.isOpen_compl.mem_nhds hx₀] with x hx hnx n
      rw [hdiag_compl n hx₀, hdiag_compl n hnx]; exact hx n
  have hunif_eq' := CompactSpace.uniformEquicontinuous_of_equicontinuous heq'
  have hdiv : ∀ x ∈ U, ¬ ∃ L : ℝ,
      Tendsto (fun n ↦ klKernelPartialSum f' lam n (x, x)) atTop (𝓝 L) := by
    intro x hx ⟨L, hL⟩
    have hval : (fun n : ℕ ↦ klKernelPartialSum f' lam n (x, x)) = fun n : ℕ ↦ (n : ℝ) + 1 :=
      funext fun n ↦ by rw [klKernelPartialSum_diag, hdiag_U n hx]
    rw [hval] at hL
    exact not_tendsto_nhds_of_tendsto_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) L hL
  have hno_unif : ¬ ∃ K : C(D × D, ℝ),
      TendstoUniformly (fun n p ↦ klKernelPartialSum f' lam n p) K atTop := by
    rintro ⟨K, hK⟩
    obtain ⟨x₀, hx₀⟩ := hU_ne
    exact hdiv x₀ hx₀ ⟨K (x₀, x₀), hK.tendsto_at (x₀, x₀)⟩
  exact ⟨f', horth, hunif_eq', heq', hdiv, hno_unif⟩

end ClopenNullObstruction

/-! ### 2. Euclidean 1D coordinate bridges and domain definitions -/

section CoordinateBridges

/-- Canonical homeomorphism between `EuclideanSpace ℝ (Fin 1)` and `ℝ` via the `0`-th coordinate. -/
def euclidFinOneHomeomorph : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  continuous_toFun := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
    (continuous_pi fun _ ↦ continuous_id)

/-- Canonical measurable equivalence between `EuclideanSpace ℝ (Fin 1)` and `ℝ` via the `0`-th
coordinate. -/
def euclidFinOneMeasurableEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

/-- Pointwise evaluation of `euclidFinOneMeasurableEquiv`. -/
@[simp, grind =]
theorem euclidFinOneMeasurableEquiv_apply (x : EuclideanSpace ℝ (Fin 1)) :
    euclidFinOneMeasurableEquiv x = x 0 := by rfl

/-- `euclidFinOneMeasurableEquiv` preserves Lebesgue volume. -/
theorem measurePreserving_euclidFinOne :
    MeasurePreserving euclidFinOneMeasurableEquiv volume volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (PiLp.volume_preserving_ofLp (Fin 1))

/-- Euclidean distance on `EuclideanSpace ℝ (Fin 1)` equals the absolute coordinate difference. -/
theorem dist_euclidFinOne (x y : EuclideanSpace ℝ (Fin 1)) :
    dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Real.dist_eq, sq_abs]
  exact Real.sqrt_sq_eq_abs (x 0 - y 0)

private lemma measure_map_coord_eq_restrict_Ioc {D : Set (EuclideanSpace ℝ (Fin 1))}
    (hD : IsCompact D) {S : Set ℝ} (hSm : MeasurableSet S)
    (hDS : D = euclidFinOneMeasurableEquiv ⁻¹' S)
    (hS : volume.restrict S = volume.restrict (Set.Ioc (0 : ℝ) 1)) :
    (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin 1)) volume).map
        (fun x : D ↦ x.1 0) =
      volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  have hcomp : (fun x : D ↦ x.1 0) = euclidFinOneMeasurableEquiv ∘ Subtype.val := rfl
  rw [hcomp, ← Measure.map_map euclidFinOneMeasurableEquiv.measurable measurable_subtype_coe,
    map_comap_subtype_coe hD.isClosed.measurableSet volume, hDS, ← hS]
  ext A hA
  rw [Measure.map_apply euclidFinOneMeasurableEquiv.measurable hA,
    Measure.restrict_apply (hA.preimage euclidFinOneMeasurableEquiv.measurable),
    ← Set.preimage_inter,
    measurePreserving_euclidFinOne.measure_preimage (hA.inter hSm).nullMeasurableSet,
    Measure.restrict_apply hA]

/-- Reduces Bochner integration of a coordinate function over a compact 1D Euclidean domain `D`
whose coordinate image has Lebesgue restriction equal to `Ioc 0 1` to the interval integral on
`(0, 1)`. -/
theorem integral_subtype_coord_eq_interval {D : Set (EuclideanSpace ℝ (Fin 1))}
    (hD : IsCompact D) {S : Set ℝ} (hDS : D = euclidFinOneMeasurableEquiv ⁻¹' S)
    (hS : volume.restrict S = volume.restrict (Set.Ioc (0 : ℝ) 1)) (g : ℝ → ℝ) :
    ∫ x : D, g (x.1 0)
        ∂(Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin 1)) volume) =
      ∫ t in (0 : ℝ)..1, g t := by
  have hrew : (fun x : D ↦ g (x.1 0)) = fun x : D ↦ g (euclidFinOneMeasurableEquiv x.1) := rfl
  rw [hrew, integral_comap_subtype_volume_eq_setIntegral hD
      (g' := fun x ↦ g (euclidFinOneMeasurableEquiv x)) (fun _ ↦ rfl), hDS,
    measurePreserving_euclidFinOne.setIntegral_preimage_emb
      euclidFinOneMeasurableEquiv.measurableEmbedding g S,
    hS, intervalIntegral.integral_of_le zero_le_one]

private lemma Icc_union_singleton_ae_eq_Ioc :
    volume.restrict (Set.Icc (0 : ℝ) 1 ∪ {2}) = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  refine Measure.restrict_congr_set (ae_eq_set.mpr ⟨?_, ?_⟩)
  · refine measure_mono_null (t := ({0, 2} : Set ℝ)) (fun t ht ↦ ?_)
      (Set.Finite.measure_zero (Set.toFinite ({0, 2} : Set ℝ)) volume)
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Icc, Set.mem_singleton_iff, Set.mem_Ioc,
      not_and, not_le, Set.mem_insert_iff] at ht ⊢
    rcases ht.1 with ⟨h0, h1⟩ | rfl
    · by_cases h0_eq : t = 0
      · exact Or.inl h0_eq
      · exfalso; exact not_le_of_gt (ht.2 (lt_of_le_of_ne h0 (Ne.symm h0_eq))) h1
    · exact Or.inr rfl
  · have hdiff : Set.Ioc (0 : ℝ) 1 \ (Set.Icc (0 : ℝ) 1 ∪ {2}) = ∅ := by
      ext t; simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_union, Set.mem_Icc,
        Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h0, h1⟩, hnot⟩; exact hnot (Or.inl ⟨h0.le, h1⟩)
    rw [hdiff, measure_empty]

/-- Orthonormality relation on `(0, 1)` for the Dirichlet sine basis
`t ↦ √2 * sin ((n + 1) * π * t)`. -/
theorem orthonormal_sin_interval (n m : ℕ) :
    ∫ t in (0 : ℝ)..1,
        (Real.sqrt 2 * Real.sin (((n : ℝ) + 1) * Real.pi * t)) *
          (Real.sqrt 2 * Real.sin (((m : ℝ) + 1) * Real.pi * t)) =
      if n = m then 1 else 0 := by
  have hmul : (fun t : ℝ ↦
      (Real.sqrt 2 * Real.sin (((n : ℝ) + 1) * Real.pi * t)) *
        (Real.sqrt 2 * Real.sin (((m : ℝ) + 1) * Real.pi * t))) =
      fun t : ℝ ↦
        2 * (Real.sin (((n : ℝ) + 1) * Real.pi * t / 1) *
          Real.sin (((m : ℝ) + 1) * Real.pi * t / 1)) := by
    ext t; rw [div_one, div_one]
    linear_combination (Real.sin (((n : ℝ) + 1) * Real.pi * t) *
      Real.sin (((m : ℝ) + 1) * Real.pi * t)) * Real.mul_self_sqrt zero_le_two
  rw [hmul, intervalIntegral.integral_const_mul]
  by_cases hnm : n = m
  · subst hnm; simp_rw [← sq, ProbabilityTheory.integral_sin_klMode_sq one_ne_zero n]; simp
  · rw [ite_eq_right hnm,
      ProbabilityTheory.integral_sin_klMode_mul_sin_klMode_of_ne one_ne_zero hnm, mul_zero]

end CoordinateBridges

section UnitAndCounterexampleDomains

/-- The unit interval `[0, 1]` embedded in `EuclideanSpace ℝ (Fin 1)`. -/
def klUnitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional expansion of `klUnitIntervalDomain`. -/
theorem klUnitIntervalDomain_def :
    klUnitIntervalDomain = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) 1} := by rfl

/-- Membership characterization for `klUnitIntervalDomain`. -/
@[simp, grind =]
theorem mem_klUnitIntervalDomain (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ klUnitIntervalDomain ↔ x 0 ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- `klUnitIntervalDomain` is compact in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isCompact_klUnitIntervalDomain : IsCompact klUnitIntervalDomain := by
  have hpre : klUnitIntervalDomain = euclidFinOneHomeomorph ⁻¹' Set.Icc (0 : ℝ) 1 := rfl
  rw [hpre]; exact euclidFinOneHomeomorph.isCompact_preimage.mpr isCompact_Icc

/-- `klUnitIntervalDomain` is regular closed in `EuclideanSpace ℝ (Fin 1)`. -/
theorem subset_closure_interior_klUnitIntervalDomain :
    klUnitIntervalDomain ⊆ closure (interior klUnitIntervalDomain) := by
  have hpre : klUnitIntervalDomain = euclidFinOneHomeomorph ⁻¹' Set.Icc (0 : ℝ) 1 := rfl
  rw [hpre, ← euclidFinOneHomeomorph.preimage_interior,
    ← euclidFinOneHomeomorph.preimage_closure, interior_Icc, closure_Ioo zero_ne_one]

/-- The induced Lebesgue subtype measure on `klUnitIntervalDomain` is open-positive. -/
theorem isOpenPosMeasure_klUnitIntervalDomain :
    (Measure.comap
      (Subtype.val : klUnitIntervalDomain → EuclideanSpace ℝ (Fin 1)) volume).IsOpenPosMeasure :=
  isOpenPosMeasure_comap_subtype_volume_of_subset_closure_interior
    isCompact_klUnitIntervalDomain subset_closure_interior_klUnitIntervalDomain

/-- `klUnitIntervalDomain` is preconnected in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isPreconnected_klUnitIntervalDomain : IsPreconnected klUnitIntervalDomain := by
  have himg : klUnitIntervalDomain = euclidFinOneHomeomorph.symm '' Set.Icc (0 : ℝ) 1 := by
    ext x
    simp only [mem_klUnitIntervalDomain, Set.mem_image]
    refine ⟨fun hx ↦ ⟨x 0, hx, ?_⟩, ?_⟩
    · ext i; fin_cases i; rfl
    · rintro ⟨t, ht, rfl⟩; exact ht
  rw [himg]
  exact isPreconnected_Icc.image _ euclidFinOneHomeomorph.symm.continuous.continuousOn

/-- The compact counterexample domain `[0, 1] ∪ {2}` embedded in `EuclideanSpace ℝ (Fin 1)`. -/
def klCounterexampleDomain : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∨ x 0 = 2}

/-- Definitional expansion of `klCounterexampleDomain`. -/
theorem klCounterexampleDomain_def :
    klCounterexampleDomain =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) 1 ∨ x 0 = 2} := by rfl

/-- Membership characterization for `klCounterexampleDomain`. -/
@[simp, grind =]
theorem mem_klCounterexampleDomain (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ klCounterexampleDomain ↔ x 0 ∈ Set.Icc (0 : ℝ) 1 ∨ x 0 = 2 := by rfl

/-- `klCounterexampleDomain` is compact in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isCompact_klCounterexampleDomain : IsCompact klCounterexampleDomain := by
  have hpre : klCounterexampleDomain = euclidFinOneHomeomorph ⁻¹' (Set.Icc (0 : ℝ) 1 ∪ {2}) := rfl
  rw [hpre]
  exact euclidFinOneHomeomorph.isCompact_preimage.mpr (isCompact_Icc.union isCompact_singleton)

/-- The induced Lebesgue subtype measure on `klCounterexampleDomain` is not open-positive
because the isolated singleton at coordinate `2` is nonempty, open, and measure zero. -/
theorem not_isOpenPosMeasure_klCounterexampleDomain :
    ¬ (Measure.comap
        (Subtype.val : klCounterexampleDomain → EuclideanSpace ℝ (Fin 1))
        volume).IsOpenPosMeasure := by
  intro hpos
  let U : Set klCounterexampleDomain := {x | x.1 0 = 2}
  have hU_open : IsOpen U := by
    have hpre : U = Subtype.val ⁻¹' (euclidFinOneHomeomorph ⁻¹' Set.Ioi (3 / 2 : ℝ)) := by
      ext x
      simp only [U, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi]
      change x.1 0 = 2 ↔ (3 / 2 : ℝ) < x.1 0
      rcases (mem_klCounterexampleDomain x.1).mp x.2 with ⟨_, h1⟩ | h2
      · exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      · rw [h2]; norm_num
    rw [hpre]
    exact (isOpen_Ioi.preimage euclidFinOneHomeomorph.continuous).preimage continuous_subtype_val
  have hU_ne : U.Nonempty :=
    ⟨⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ 2), (mem_klCounterexampleDomain _).mpr (Or.inr rfl)⟩, rfl⟩
  have hpos_U := hpos.open_pos U hU_open hU_ne
  rw [comap_subtype_volume_apply isCompact_klCounterexampleDomain] at hpos_U
  have himg_sub : (Subtype.val '' U : Set (EuclideanSpace ℝ (Fin 1))) ⊆
      {WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))} := by
    rintro y ⟨x, hx, rfl⟩; simp only [Set.mem_singleton_iff]; ext i; fin_cases i; exact hx
  exact hpos_U (measure_mono_null himg_sub (measure_singleton _))

end UnitAndCounterexampleDomains

/-! ### 3. Concrete counterexample on `[0, 1] ∪ {2}` -/

section CounterexampleBasisAndKernel

/-- Explicit continuous orthonormal basis on `klCounterexampleDomain = [0, 1] ∪ {2}`:
`x ↦ √2 * sin ((n + 1) * π * x 0) + (√2) ^ (n + 1) * max 0 (x 0 - 1)`. -/
def klCounterexampleBasis (n : ℕ) : C(klCounterexampleDomain, ℝ) :=
  ⟨fun x ↦
    Real.sqrt 2 * Real.sin (((n : ℝ) + 1) * Real.pi * x.1 0) +
      (Real.sqrt 2) ^ (n + 1) * max 0 (x.1 0 - 1),
    ((continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul (euclidFinOneHomeomorph.continuous.comp continuous_subtype_val)))).add
      (continuous_const.mul (continuous_const.max
        ((euclidFinOneHomeomorph.continuous.comp continuous_subtype_val).sub continuous_const))))⟩

/-- Definitional expansion of `klCounterexampleBasis`. -/
theorem klCounterexampleBasis_def (n : ℕ) :
    (klCounterexampleBasis n : klCounterexampleDomain → ℝ) =
      fun x ↦
        Real.sqrt 2 * Real.sin (((n : ℝ) + 1) * Real.pi * x.1 0) +
          (Real.sqrt 2) ^ (n + 1) * max 0 (x.1 0 - 1) := by rfl

/-- Pointwise evaluation of `klCounterexampleBasis n` at `x : klCounterexampleDomain`. -/
@[simp, grind =]
theorem klCounterexampleBasis_apply (n : ℕ) (x : klCounterexampleDomain) :
    klCounterexampleBasis n x =
      Real.sqrt 2 * Real.sin (((n : ℝ) + 1) * Real.pi * x.1 0) +
        (Real.sqrt 2) ^ (n + 1) * max 0 (x.1 0 - 1) := by rfl

private lemma klCounterexampleBasis_eq_on_Ioc (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    Real.sqrt 2 * Real.sin (((n : ℝ) + 1) * Real.pi * t) +
        (Real.sqrt 2) ^ (n + 1) * max 0 (t - 1) =
      Real.sqrt 2 * Real.sin (((n : ℝ) + 1) * Real.pi * t) := by
  rw [max_eq_left (sub_nonpos.mpr ht.2), mul_zero, add_zero]

/-- `klCounterexampleBasis` is an orthonormal sequence in `L²(klCounterexampleDomain)`. -/
theorem orthonormal_klCounterexampleBasis :
    Orthonormal ℝ (fun n ↦
      toCompactDomainL2 isCompact_klCounterexampleDomain (klCounterexampleBasis n)) := by
  rw [orthonormal_toCompactDomainL2_iff isCompact_klCounterexampleDomain]
  have hbridge (n m : ℕ) :
      ∫ x : klCounterexampleDomain, klCounterexampleBasis n x * klCounterexampleBasis m x
          ∂(Measure.comap
            (Subtype.val : klCounterexampleDomain → EuclideanSpace ℝ (Fin 1)) volume) =
        if n = m then 1 else 0 := by
    simp only [klCounterexampleBasis_apply]
    have hpre : klCounterexampleDomain =
        euclidFinOneMeasurableEquiv ⁻¹' (Set.Icc (0 : ℝ) 1 ∪ {2}) := by
      ext x; exact mem_klCounterexampleDomain x
    rw [integral_subtype_coord_eq_interval isCompact_klCounterexampleDomain
      hpre Icc_union_singleton_ae_eq_Ioc
      (fun t ↦
        (Real.sqrt 2 * Real.sin (((n : ℝ) + 1) * Real.pi * t) +
            (Real.sqrt 2) ^ (n + 1) * max 0 (t - 1)) *
          (Real.sqrt 2 * Real.sin (((m : ℝ) + 1) * Real.pi * t) +
            (Real.sqrt 2) ^ (m + 1) * max 0 (t - 1))),
      intervalIntegral.integral_of_le zero_le_one]
    have hcongr : ∫ t in Set.Ioc (0 : ℝ) 1,
        (Real.sqrt 2 * Real.sin (((n : ℝ) + 1) * Real.pi * t) +
            (Real.sqrt 2) ^ (n + 1) * max 0 (t - 1)) *
          (Real.sqrt 2 * Real.sin (((m : ℝ) + 1) * Real.pi * t) +
            (Real.sqrt 2) ^ (m + 1) * max 0 (t - 1)) =
        ∫ t in (0 : ℝ)..1,
          (Real.sqrt 2 * Real.sin (((n : ℝ) + 1) * Real.pi * t)) *
            (Real.sqrt 2 * Real.sin (((m : ℝ) + 1) * Real.pi * t)) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [klCounterexampleBasis_eq_on_Ioc n ht, klCounterexampleBasis_eq_on_Ioc m ht]
    rw [hcongr, orthonormal_sin_interval n m]
  exact ⟨fun n ↦ by simpa [sq] using hbridge n n,
    fun n m hnm ↦ by simpa [hnm] using hbridge n m⟩

/-- `klCounterexampleBasis` forms a complete orthonormal `HilbertBasis` of
`L²(klCounterexampleDomain)`. -/
theorem hilbertBasis_klCounterexampleBasis :
    ∃ b : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (Measure.comap
        (Subtype.val : klCounterexampleDomain → EuclideanSpace ℝ (Fin 1)) volume)),
      ∀ n, b n =
        toCompactDomainL2 isCompact_klCounterexampleDomain (klCounterexampleBasis n) := by
  let μ := Measure.comap
    (Subtype.val : klCounterexampleDomain → EuclideanSpace ℝ (Fin 1)) volume
  let v : ℕ → Lp ℝ 2 μ :=
    fun n ↦ toCompactDomainL2 isCompact_klCounterexampleDomain (klCounterexampleBasis n)
  have hbot : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro g hg
    let ψ : klCounterexampleDomain → ℝ := fun x ↦ x.1 0
    have hψ_emb : MeasurableEmbedding ψ :=
      euclidFinOneMeasurableEquiv.measurableEmbedding.comp
        (MeasurableEmbedding.subtype_coe isCompact_klCounterexampleDomain.isClosed.measurableSet)
    have hpre : klCounterexampleDomain =
        euclidFinOneMeasurableEquiv ⁻¹' (Set.Icc (0 : ℝ) 1 ∪ {2}) := by
      ext x; exact mem_klCounterexampleDomain x
    have hψ_mp : MeasurePreserving ψ μ (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      ⟨hψ_emb.measurable, measure_map_coord_eq_restrict_Ioc isCompact_klCounterexampleDomain
        (measurableSet_Icc.union (measurableSet_singleton 2)) hpre Icc_union_singleton_ae_eq_Ioc⟩
    let gtilde : ℝ → ℝ := Function.extend ψ (g : klCounterexampleDomain → ℝ) 0
    have hcomp : gtilde ∘ ψ = (g : klCounterexampleDomain → ℝ) :=
      funext fun x ↦ hψ_emb.injective.extend_apply _ _ x
    have hg_memLp : MemLp gtilde 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      rw [← hψ_mp.map_eq, hψ_emb.memLp_map_measure_iff, hcomp]; exact Lp.memLp g
    let _ : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      ⟨by rw [← hψ_mp.map_eq, Measure.map_apply hψ_emb.measurable MeasurableSet.univ]
          change μ Set.univ < ⊤
          exact (isFiniteMeasure_comap_subtype_volume
            isCompact_klCounterexampleDomain).measure_univ_lt_top⟩
    have hg_int : IntegrableOn gtilde (Set.Ioc (0 : ℝ) 1) volume :=
      hg_memLp.integrable one_le_two
    have hzero_on_Ioc : gtilde =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] 0 := by
      refine TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero hg_int fun k hk ↦ ?_
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hin := (Submodule.mem_orthogonal _ _).1 hg (v n) (Submodule.subset_span ⟨n, rfl⟩)
      rw [L2.inner_def] at hin
      have hint_g : ∫ x : klCounterexampleDomain, g x * klCounterexampleBasis n x ∂μ = 0 := by
        refine (integral_congr_ae ?_).trans hin
        filter_upwards [coeFn_toCompactDomainL2
          isCompact_klCounterexampleDomain (klCounterexampleBasis n)] with x hx
        change g x * klCounterexampleBasis n x = inner ℝ (v n x) (g x)
        rw [hx, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
      have hint_sin :
          ∫ t in (0 : ℝ)..1,
              gtilde t * Real.sin ((n.succ : ℝ) * Real.pi * (t - 0) / (1 - 0)) =
            (Real.sqrt 2)⁻¹ * ∫ x : klCounterexampleDomain, g x * klCounterexampleBasis n x ∂μ := by
        have hpull :
            ∫ t in (0 : ℝ)..1, gtilde t * (Real.sqrt 2 * Real.sin (((n : ℝ) + 1) * Real.pi * t) +
                (Real.sqrt 2) ^ (n + 1) * max 0 (t - 1)) =
              ∫ x : klCounterexampleDomain, g x * klCounterexampleBasis n x ∂μ := by
          rw [intervalIntegral.integral_of_le zero_le_one, ← hψ_mp.map_eq, hψ_emb.integral_map]
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          have hx : gtilde (ψ x) = g x := congrFun hcomp x
          dsimp only
          rw [hx, klCounterexampleBasis_apply]
        rw [← hpull, intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        rw [klCounterexampleBasis_eq_on_Ioc n ht,
          show (n.succ : ℝ) * Real.pi * (t - 0) / (1 - 0) = ((n : ℝ) + 1) * Real.pi * t by
            push_cast; ring]
        field_simp [(Real.sqrt_pos.mpr two_pos).ne']
      rw [hint_sin, hint_g, mul_zero]
    have hzero_ae : (g : klCounterexampleDomain → ℝ) =ᵐ[μ] 0 :=
      (hψ_mp.quasiMeasurePreserving.ae hzero_on_Ioc).mono fun x hx ↦ by
        rwa [← congrFun hcomp x]
    exact Lp.ext (hzero_ae.trans (Lp.coeFn_zero ℝ 2 μ).symm)
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot (𝕜 := ℝ) orthonormal_klCounterexampleBasis hbot,
    fun n ↦ by rw [HilbertBasis.coe_mkOfOrthogonalEqBot]⟩

/-- Geometric eigenvalue sequence `(2⁻¹ : ℝ) ^ (n + 1)` used in the counterexample and spike
witness. -/
def klCounterexampleEigenval (n : ℕ) : ℝ :=
  (2⁻¹ : ℝ) ^ (n + 1)

/-- Definitional expansion of `klCounterexampleEigenval`. -/
theorem klCounterexampleEigenval_def (n : ℕ) :
    klCounterexampleEigenval n = (2⁻¹ : ℝ) ^ (n + 1) := by rfl

/-- Pointwise evaluation of `klCounterexampleEigenval`. -/
@[simp, grind =]
theorem klCounterexampleEigenval_apply (n : ℕ) :
    klCounterexampleEigenval n = (2⁻¹ : ℝ) ^ (n + 1) := by rfl

/-- Every term of `klCounterexampleEigenval` is strictly positive. -/
theorem klCounterexampleEigenval_pos (n : ℕ) : 0 < klCounterexampleEigenval n := by
  rw [klCounterexampleEigenval_apply]; positivity

/-- `klCounterexampleEigenval` is summable. -/
theorem summable_klCounterexampleEigenval : Summable klCounterexampleEigenval :=
  ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (2⁻¹ : ℝ) < 1)).mul_left (2⁻¹ : ℝ)).congr
    fun n ↦ by rw [klCounterexampleEigenval_apply, pow_succ']

/-- `klCounterexampleEigenval` belongs to `ℓ¹(ℕ)`. -/
theorem memℓp_one_klCounterexampleEigenval : Memℓp klCounterexampleEigenval 1 :=
  (memℓp_one_iff_summable_of_nonneg fun n ↦ (klCounterexampleEigenval_pos n).le).mpr
    summable_klCounterexampleEigenval

private lemma klCounterexampleDiag_at_isolated (n : ℕ) {x : klCounterexampleDomain}
    (hx : x.1 0 = 2) :
    klDiagPartialSum klCounterexampleBasis klCounterexampleEigenval n x = (n : ℝ) + 1 := by
  rw [klDiagPartialSum_apply]
  have hterm : ∀ j ∈ Finset.Iic n,
      klCounterexampleEigenval j * (klCounterexampleBasis j x) ^ 2 = 1 := fun j _ ↦ by
    rw [klCounterexampleEigenval_apply, klCounterexampleBasis_apply, hx]
    have hsin : Real.sin (((j : ℝ) + 1) * Real.pi * 2) = 0 := by
      rw [show ((j : ℝ) + 1) * Real.pi * 2 = ((2 * (j + 1) : ℕ) : ℝ) * Real.pi by
        push_cast; ring]
      exact Real.sin_nat_mul_pi (2 * (j + 1))
    rw [hsin, mul_zero, zero_add, show max (0 : ℝ) (2 - 1) = 1 by norm_num, mul_one, ← pow_mul,
      mul_comm (j + 1) 2, pow_mul, Real.sq_sqrt zero_le_two, ← mul_pow]
    norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Iic, nsmul_eq_mul, mul_one]
  push_cast; ring

private lemma sum_Ioc_inv_two_pow_le_aux (N k : ℕ) :
    ∑ j ∈ Finset.Ioc N (N + k), (2⁻¹ : ℝ) ^ j + (2⁻¹ : ℝ) ^ (N + k) = (2⁻¹ : ℝ) ^ N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.sum_Ioc_succ_top (by omega)]
    have hp : (2⁻¹ : ℝ) ^ (N + k) = (2⁻¹ : ℝ) ^ (N + k + 1) + (2⁻¹ : ℝ) ^ (N + k + 1) := by
      rw [pow_succ']; ring
    linarith

private lemma sum_Ioc_inv_two_pow_le (N n : ℕ) :
    ∑ j ∈ Finset.Ioc N n, (2⁻¹ : ℝ) ^ j ≤ (2⁻¹ : ℝ) ^ N := by
  by_cases hNn : N ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNn
    linarith [sum_Ioc_inv_two_pow_le_aux N k, show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (N + k) by positivity]
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity

/-- The diagonal partial sums `klDiagPartialSum klCounterexampleBasis klCounterexampleEigenval`
are uniformly equicontinuous on `klCounterexampleDomain`. -/
theorem uniformEquicontinuous_klCounterexampleDiag :
    UniformEquicontinuous
      (fun n x ↦ klDiagPartialSum klCounterexampleBasis klCounterexampleEigenval n x) := by
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  obtain ⟨N, hN_pow⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (2⁻¹ : ℝ) < 1)
  have hfin_unif : UniformEquicontinuous
      (fun (k : Fin (N + 1)) (x : klCounterexampleDomain) ↦
        klDiagPartialSum klCounterexampleBasis klCounterexampleEigenval k x) := by
    let _ : CompactSpace klCounterexampleDomain :=
      isCompact_iff_compactSpace.mp isCompact_klCounterexampleDomain
    exact CompactSpace.uniformEquicontinuous_of_equicontinuous
      (equicontinuous_finite.mpr fun k ↦ (klDiagPartialSum _ _ k).continuous)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformEquicontinuous_iff.mp hfin_unif (ε / 2) (half_pos hε)
  refine ⟨min δ₀ (1 / 2), lt_min hδ₀_pos (by norm_num), fun x y hxy n ↦ ?_⟩
  have hxy₀ : dist x y < δ₀ := lt_of_lt_of_le hxy (min_le_left _ _)
  have hxy_half : |x.1 0 - y.1 0| < 1 / 2 := by
    rw [← dist_euclidFinOne x.1 y.1]; exact lt_of_lt_of_le hxy (min_le_right _ _)
  by_cases hn : n ≤ N
  · exact (hδ₀ x y hxy₀ ⟨n, Nat.lt_succ_of_le hn⟩).trans (half_lt_self hε)
  · push Not at hn
    rcases (mem_klCounterexampleDomain x.1).mp x.2 with hxIcc | hx2 <;>
      rcases (mem_klCounterexampleDomain y.1).mp y.2 with hyIcc | hy2
    · have htail (z : klCounterexampleDomain) (hz : z.1 0 ∈ Set.Icc (0 : ℝ) 1) :
          0 ≤ klDiagPartialSum klCounterexampleBasis klCounterexampleEigenval n z -
            klDiagPartialSum klCounterexampleBasis klCounterexampleEigenval N z ∧
          klDiagPartialSum klCounterexampleBasis klCounterexampleEigenval n z -
            klDiagPartialSum klCounterexampleBasis klCounterexampleEigenval N z ≤
            (2⁻¹ : ℝ) ^ N := by
        rw [klDiagPartialSum_sub_of_le _ _ hn.le z]
        refine ⟨Finset.sum_nonneg fun j _ ↦
            mul_nonneg (klCounterexampleEigenval_pos j).le (sq_nonneg _), ?_⟩
        calc ∑ j ∈ Finset.Ioc N n, klCounterexampleEigenval j * (klCounterexampleBasis j z) ^ 2
            = ∑ j ∈ Finset.Ioc N n,
                (2⁻¹ : ℝ) ^ j * (Real.sin (((j : ℝ) + 1) * Real.pi * z.1 0)) ^ 2 :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [klCounterexampleEigenval_apply, klCounterexampleBasis_apply,
                  max_eq_left (sub_nonpos.mpr hz.2), mul_zero, add_zero, mul_pow,
                  Real.sq_sqrt zero_le_two, pow_succ']; ring
          _ ≤ ∑ j ∈ Finset.Ioc N n, (2⁻¹ : ℝ) ^ j :=
              Finset.sum_le_sum fun j _ ↦
                mul_le_of_le_one_right (by positivity) (Real.sin_sq_le_one _)
          _ ≤ (2⁻¹ : ℝ) ^ N := sum_Ioc_inv_two_pow_le N n
      obtain ⟨hx0, hx_ub⟩ := htail x hxIcc
      obtain ⟨hy0, hy_ub⟩ := htail y hyIcc
      have hN_xy := hδ₀ x y hxy₀ ⟨N, Nat.lt_succ_self N⟩
      rw [Real.dist_eq] at hN_xy ⊢
      have htail_diff :
          |(klDiagPartialSum klCounterexampleBasis klCounterexampleEigenval n x -
              klDiagPartialSum klCounterexampleBasis klCounterexampleEigenval N x) -
            (klDiagPartialSum klCounterexampleBasis klCounterexampleEigenval n y -
              klDiagPartialSum klCounterexampleBasis klCounterexampleEigenval N y)| ≤
            (2⁻¹ : ℝ) ^ N := abs_le.mpr ⟨by linarith, by linarith⟩
      have hsplit :
          klDiagPartialSum klCounterexampleBasis klCounterexampleEigenval n x -
            klDiagPartialSum klCounterexampleBasis klCounterexampleEigenval n y =
          (klDiagPartialSum klCounterexampleBasis klCounterexampleEigenval N x -
            klDiagPartialSum klCounterexampleBasis klCounterexampleEigenval N y) +
          ((klDiagPartialSum klCounterexampleBasis klCounterexampleEigenval n x -
              klDiagPartialSum klCounterexampleBasis klCounterexampleEigenval N x) -
            (klDiagPartialSum klCounterexampleBasis klCounterexampleEigenval n y -
              klDiagPartialSum klCounterexampleBasis klCounterexampleEigenval N y)) := by ring
      rw [hsplit]
      exact (abs_add_le _ _).trans_lt (by linarith [hN_xy, htail_diff, hN_pow])
    · exfalso; rw [hy2, abs_sub_comm, abs_of_nonneg (by linarith [hxIcc.2])] at hxy_half
      linarith [hxIcc.2]
    · exfalso; rw [hx2, abs_of_nonneg (by linarith [hyIcc.2])] at hxy_half; linarith [hyIcc.2]
    · have hxy_eq : x = y := by ext i; fin_cases i; change x.1 0 = y.1 0; rw [hx2, hy2]
      rw [hxy_eq, dist_self]; exact hε

/-- The diagonal partial sums `klDiagPartialSum klCounterexampleBasis klCounterexampleEigenval`
are equicontinuous on `klCounterexampleDomain`. -/
theorem equicontinuous_klCounterexampleDiag :
    Equicontinuous
      (fun n x ↦ klDiagPartialSum klCounterexampleBasis klCounterexampleEigenval n x) :=
  uniformEquicontinuous_klCounterexampleDiag.equicontinuous

/-- At the isolated point `x ∈ klCounterexampleDomain` satisfying `x 0 = 2`, the truncated
diagonal kernel partial sums diverge and admit no finite limit as `n → ∞`. -/
theorem not_exists_tendsto_klCounterexampleKernel_isolated (x : klCounterexampleDomain)
    (hx : x.1 0 = 2) :
    ¬ ∃ L : ℝ,
      Tendsto (fun n ↦ klKernelPartialSum klCounterexampleBasis klCounterexampleEigenval n (x, x))
        atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hval :
      (fun n : ℕ ↦ klKernelPartialSum klCounterexampleBasis klCounterexampleEigenval n (x, x)) =
        fun n : ℕ ↦ (n : ℝ) + 1 :=
    funext fun n ↦ by rw [klKernelPartialSum_diag, klCounterexampleDiag_at_isolated n hx]
  rw [hval] at hL
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) L hL

/-- The kernel partial sums associated with `klCounterexampleBasis` and `klCounterexampleEigenval`
do not converge uniformly to any continuous kernel on `klCounterexampleDomain ×
klCounterexampleDomain`. -/
theorem not_exists_tendstoUniformly_klCounterexampleKernel :
    ¬ ∃ K : C(klCounterexampleDomain × klCounterexampleDomain, ℝ),
      TendstoUniformly
        (fun n p ↦ klKernelPartialSum klCounterexampleBasis klCounterexampleEigenval n p)
        K atTop := by
  rintro ⟨K, hK⟩
  let x₂ : klCounterexampleDomain :=
    ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ 2), (mem_klCounterexampleDomain _).mpr (Or.inr rfl)⟩
  exact not_exists_tendsto_klCounterexampleKernel_isolated x₂ rfl
    ⟨K (x₂, x₂), hK.tendsto_at (x₂, x₂)⟩

/-- **Refutation of unamended Karhunen–Loève basis sufficiency**: there exists a nonempty compact
domain `D ⊆ ℝ¹` (`0 < 1`), an `L²(D)`-orthonormal continuous sequence `f` that forms a complete
`HilbertBasis` of `L²(D)`, and a strictly positive `ℓ¹` sequence `lam` with uniformly
equicontinuous diagonal partial sums whose kernel partial sums fail both pointwise convergence to
any continuous kernel and uniform convergence on `D × D`. -/
theorem refutation_unamended_klBasis_sufficiency :
    ∃ (D : Set (EuclideanSpace ℝ (Fin 1))) (hD : IsCompact D) (f : ℕ → C(D, ℝ)) (lam : ℕ → ℝ),
      let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
      let μ := Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin 1)) volume
      let _ : IsFiniteMeasure μ := isFiniteMeasure_comap_subtype_volume hD
      0 < (1 : ℕ) ∧
      D.Nonempty ∧
      Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f n)) ∧
      (∃ b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ),
        ∀ n, b n = ContinuousMap.toLp (E := ℝ) 2 μ ℝ (f n)) ∧
      (∀ n, 0 < lam n) ∧
      Summable lam ∧
      Memℓp lam 1 ∧
      UniformEquicontinuous (fun n x ↦ klDiagPartialSum f lam n x) ∧
      Equicontinuous (fun n x ↦ klDiagPartialSum f lam n x) ∧
      (¬ ∃ K : C(D × D, ℝ),
        ∀ p : D × D, Tendsto (fun n ↦ klKernelPartialSum f lam n p) atTop (𝓝 (K p))) ∧
      (¬ ∃ K : C(D × D, ℝ),
        TendstoUniformly (fun n p ↦ klKernelPartialSum f lam n p) K atTop) := by
  have hD_ne : klCounterexampleDomain.Nonempty :=
    ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ 0),
      (mem_klCounterexampleDomain _).mpr (Or.inl ⟨le_rfl, zero_le_one⟩)⟩
  refine ⟨klCounterexampleDomain, isCompact_klCounterexampleDomain, klCounterexampleBasis,
    klCounterexampleEigenval, Nat.one_pos, hD_ne, orthonormal_klCounterexampleBasis,
    hilbertBasis_klCounterexampleBasis, klCounterexampleEigenval_pos,
    summable_klCounterexampleEigenval, memℓp_one_klCounterexampleEigenval,
    uniformEquicontinuous_klCounterexampleDiag, equicontinuous_klCounterexampleDiag, ?_,
    not_exists_tendstoUniformly_klCounterexampleKernel⟩
  rintro ⟨K, hK⟩
  let x₂ : klCounterexampleDomain :=
    ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ 2), (mem_klCounterexampleDomain _).mpr (Or.inr rfl)⟩
  exact not_exists_tendsto_klCounterexampleKernel_isolated x₂ rfl ⟨K (x₂, x₂), hK (x₂, x₂)⟩

/-- **Negation of the unamended Karhunen–Loève basis characterization**: it is false that for
every compact domain `D ⊆ ℝ^d`, every `L²(D)`-orthonormal continuous sequence `f`, and every
strictly positive `ℓ¹` sequence `lam`, uniform convergence of `klKernelPartialSum f lam n` to a
continuous covariance kernel is equivalent to equicontinuity of `klDiagPartialSum f lam n`. -/
theorem not_unamended_klBasis_theorem :
    ¬ (∀ {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
        {f : ℕ → C(D, ℝ)},
        let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
        let μ := Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume
        let _ : IsFiniteMeasure μ := isFiniteMeasure_comap_subtype_volume hD
        Orthonormal ℝ (fun n ↦ ContinuousMap.toLp (E := ℝ) 2 μ ℝ (f n)) →
        ∀ {lam : ℕ → ℝ}, (∀ n, 0 < lam n) → Memℓp lam 1 →
        ((∃ K : C(D × D, ℝ), ProbabilityTheory.IsCovarianceKernel (Function.curry K) ∧
          TendstoUniformly (fun n p ↦ klKernelPartialSum f lam n p) K atTop) ↔
        Equicontinuous (fun n x ↦ klDiagPartialSum f lam n x))) := by
  intro h
  obtain ⟨D, hD, f, lam, _, _, horth, _, hpos, _, hl1, _, heq, _, hn⟩ :=
    refutation_unamended_klBasis_sufficiency
  obtain ⟨K, _, hK⟩ := (h hD horth hpos hl1).mpr heq
  exact hn ⟨K, hK⟩

/-- **Negation of the unamended Karhunen–Loève basis characterization under dimension `1 ≤ d`,
nonemptiness `D.Nonempty`, and completeness (`HilbertBasis`)**: even when restricted to positive
Euclidean dimension `1 ≤ d`, nonempty compact domains `D ⊆ ℝ^d`, and continuous sequences `f`
forming a complete orthonormal `HilbertBasis` of `L²(D)`, equicontinuity of `klDiagPartialSum f
lam n` does not imply uniform convergence of `klKernelPartialSum f lam n` to a continuous
covariance kernel. -/
theorem not_unamended_complete_klBasis_theorem :
    ¬ (∀ {d : ℕ}, 1 ≤ d →
        ∀ {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D), D.Nonempty →
        ∀ {f : ℕ → C(D, ℝ)},
        let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
        let μ := Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume
        let _ : IsFiniteMeasure μ := isFiniteMeasure_comap_subtype_volume hD
        Orthonormal ℝ (fun n ↦ ContinuousMap.toLp (E := ℝ) 2 μ ℝ (f n)) →
        (∃ b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ),
          ∀ n, b n = ContinuousMap.toLp (E := ℝ) 2 μ ℝ (f n)) →
        ∀ {lam : ℕ → ℝ}, (∀ n, 0 < lam n) → Memℓp lam 1 →
        ((∃ K : C(D × D, ℝ), ProbabilityTheory.IsCovarianceKernel (Function.curry K) ∧
          TendstoUniformly (fun n p ↦ klKernelPartialSum f lam n p) K atTop) ↔
        Equicontinuous (fun n x ↦ klDiagPartialSum f lam n x))) := by
  intro h
  obtain ⟨D, hD, f, lam, hd, hD_ne, horth, hb, hpos, _, hl1, _, heq, _, hn⟩ :=
    refutation_unamended_klBasis_sufficiency
  obtain ⟨K, _, hK⟩ := (h (Nat.succ_le_of_lt hd) hD hD_ne horth hb hpos hl1).mpr heq
  exact hn ⟨K, hK⟩

end CounterexampleBasisAndKernel

/-! ### 4. Sharp `L²(D × D)` limit kernel and Mercer `IsOpenPosMeasure` sharpness -/

section SharpL2AndMercerObstruction

private lemma isClopen_klCounterexample_unitPart :
    IsClopen {x : klCounterexampleDomain | x.1 0 ≤ 1} := by
  have hopen_eq : {x : klCounterexampleDomain | x.1 0 ≤ 1} =
      Subtype.val ⁻¹' (euclidFinOneHomeomorph ⁻¹' Set.Iio (3 / 2 : ℝ)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]
    change x.1 0 ≤ 1 ↔ x.1 0 < 3 / 2
    rcases (mem_klCounterexampleDomain x.1).mp x.2 with ⟨_, h1⟩ | h2
    · exact ⟨fun h ↦ by linarith, fun _ ↦ h1⟩
    · rw [h2]; constructor <;> intro h <;> linarith
  have hclosed_eq : {x : klCounterexampleDomain | x.1 0 ≤ 1} =
      Subtype.val ⁻¹' (euclidFinOneHomeomorph ⁻¹' Set.Iic (1 : ℝ)) := rfl
  refine ⟨?_, ?_⟩
  · rw [hclosed_eq]
    exact (isClosed_Iic.preimage euclidFinOneHomeomorph.continuous).preimage
      continuous_subtype_val
  · rw [hopen_eq]
    exact (isOpen_Iio.preimage euclidFinOneHomeomorph.continuous).preimage
      continuous_subtype_val

private lemma isClopen_klCounterexample_unitSquare :
    IsClopen
      {p : klCounterexampleDomain × klCounterexampleDomain | p.1.1 0 ≤ 1 ∧ p.2.1 0 ≤ 1} := by
  have hprod :
      {p : klCounterexampleDomain × klCounterexampleDomain | p.1.1 0 ≤ 1 ∧ p.2.1 0 ≤ 1} =
        {x : klCounterexampleDomain | x.1 0 ≤ 1} ×ˢ
          {x : klCounterexampleDomain | x.1 0 ≤ 1} := rfl
  rw [hprod]
  exact isClopen_klCounterexample_unitPart.prod isClopen_klCounterexample_unitPart

private lemma klCounterexampleBasis_eq_sin_of_le_one (n : ℕ) {x : klCounterexampleDomain}
    (hx : x.1 0 ≤ 1) :
    klCounterexampleBasis n x = Real.sqrt 2 * Real.sin (((n : ℝ) + 1) * Real.pi * x.1 0) := by
  rw [klCounterexampleBasis_apply, max_eq_left (sub_nonpos.mpr hx), mul_zero, add_zero]

private lemma norm_klCounterexample_term_le (n : ℕ) {x y : klCounterexampleDomain}
    (hx : x.1 0 ≤ 1) (hy : y.1 0 ≤ 1) :
    ‖klCounterexampleEigenval n * (klCounterexampleBasis n x * klCounterexampleBasis n y)‖ ≤
      (2⁻¹ : ℝ) ^ n := by
  rw [klCounterexampleEigenval_apply, klCounterexampleBasis_eq_sin_of_le_one n hx,
    klCounterexampleBasis_eq_sin_of_le_one n hy]
  have hmul :
      (2⁻¹ : ℝ) ^ (n + 1) *
          (Real.sqrt 2 * Real.sin (((n : ℝ) + 1) * Real.pi * x.1 0) *
            (Real.sqrt 2 * Real.sin (((n : ℝ) + 1) * Real.pi * y.1 0))) =
        (2⁻¹ : ℝ) ^ n *
          (Real.sin (((n : ℝ) + 1) * Real.pi * x.1 0) *
            Real.sin (((n : ℝ) + 1) * Real.pi * y.1 0)) := by
    rw [pow_succ']
    calc (2⁻¹ : ℝ) * (2⁻¹ : ℝ) ^ n *
          (Real.sqrt 2 * Real.sin (((n : ℝ) + 1) * Real.pi * x.1 0) *
            (Real.sqrt 2 * Real.sin (((n : ℝ) + 1) * Real.pi * y.1 0)))
        = ((2⁻¹ : ℝ) * (Real.sqrt 2 * Real.sqrt 2)) * (2⁻¹ : ℝ) ^ n *
            (Real.sin (((n : ℝ) + 1) * Real.pi * x.1 0) *
              Real.sin (((n : ℝ) + 1) * Real.pi * y.1 0)) := by ring
      _ = ((2⁻¹ : ℝ) * 2) * (2⁻¹ : ℝ) ^ n *
            (Real.sin (((n : ℝ) + 1) * Real.pi * x.1 0) *
              Real.sin (((n : ℝ) + 1) * Real.pi * y.1 0)) := by
            rw [Real.mul_self_sqrt zero_le_two]
      _ = (2⁻¹ : ℝ) ^ n *
            (Real.sin (((n : ℝ) + 1) * Real.pi * x.1 0) *
              Real.sin (((n : ℝ) + 1) * Real.pi * y.1 0)) := by norm_num
  rw [hmul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_mul]
  have hsin :
      |Real.sin (((n : ℝ) + 1) * Real.pi * x.1 0)| *
        |Real.sin (((n : ℝ) + 1) * Real.pi * y.1 0)| ≤ 1 := by
    simpa using mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      (abs_nonneg _) zero_le_one
  simpa using mul_le_mul_of_nonneg_left hsin (by positivity : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ n)

private lemma continuous_klCounterexampleLimitTerm (n : ℕ) :
    Continuous (fun p : klCounterexampleDomain × klCounterexampleDomain ↦
      if p.1.1 0 ≤ 1 ∧ p.2.1 0 ≤ 1 then
        klCounterexampleEigenval n * (klCounterexampleBasis n p.1 * klCounterexampleBasis n p.2)
      else 0) := by
  have hcont_prod : Continuous (fun p : klCounterexampleDomain × klCounterexampleDomain ↦
      klCounterexampleEigenval n *
        (klCounterexampleBasis n p.1 * klCounterexampleBasis n p.2)) :=
    continuous_const.mul
      (((klCounterexampleBasis n).continuous.comp continuous_fst).mul
        ((klCounterexampleBasis n).continuous.comp continuous_snd))
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p.1.1 0 ≤ 1 ∧ p.2.1 0 ≤ 1
  · refine hcont_prod.continuousAt.congr ?_
    filter_upwards [isClopen_klCounterexample_unitSquare.isOpen.mem_nhds hp] with q hq
    exact (ite_eq_left_iff.mpr fun h ↦ (h hq).elim).symm
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards
      [isClopen_klCounterexample_unitSquare.isClosed.isOpen_compl.mem_nhds hp] with q hq
    exact (ite_eq_right_iff.mpr fun h ↦ (hq h).elim).symm

private lemma norm_klCounterexampleLimitTerm_le (n : ℕ)
    (p : klCounterexampleDomain × klCounterexampleDomain) :
    ‖if p.1.1 0 ≤ 1 ∧ p.2.1 0 ≤ 1 then
        klCounterexampleEigenval n * (klCounterexampleBasis n p.1 * klCounterexampleBasis n p.2)
      else 0‖ ≤ (2⁻¹ : ℝ) ^ n := by
  by_cases hp : p.1.1 0 ≤ 1 ∧ p.2.1 0 ≤ 1
  · simp only [hp, and_self, ↓reduceIte]
    exact norm_klCounterexample_term_le n hp.1 hp.2
  · simp only [hp, ↓reduceIte, norm_zero]
    positivity

/-- Continuous limit covariance kernel on `klCounterexampleDomain × klCounterexampleDomain`
matching `∑' n, klCounterexampleEigenval n * klCounterexampleBasis n x * klCounterexampleBasis n y`
on `[0, 1] × [0, 1]` and vanishing outside `[0, 1] × [0, 1]`. -/
def klCounterexampleLimitKernel :
    C(klCounterexampleDomain × klCounterexampleDomain, ℝ) where
  toFun p :=
    if p.1.1 0 ≤ 1 ∧ p.2.1 0 ≤ 1 then
      ∑' n : ℕ,
        klCounterexampleEigenval n * (klCounterexampleBasis n p.1 * klCounterexampleBasis n p.2)
    else 0
  continuous_toFun := by
    have hcont_tsum : Continuous (fun p : klCounterexampleDomain × klCounterexampleDomain ↦
        ∑' n : ℕ, if p.1.1 0 ≤ 1 ∧ p.2.1 0 ≤ 1 then
          klCounterexampleEigenval n * (klCounterexampleBasis n p.1 * klCounterexampleBasis n p.2)
        else 0) :=
      continuous_tsum continuous_klCounterexampleLimitTerm
        (summable_geometric_of_lt_one (by positivity) (by norm_num : (2⁻¹ : ℝ) < 1))
        norm_klCounterexampleLimitTerm_le
    have hfun_eq :
        (fun p : klCounterexampleDomain × klCounterexampleDomain ↦
          if p.1.1 0 ≤ 1 ∧ p.2.1 0 ≤ 1 then
            ∑' n : ℕ,
              klCounterexampleEigenval n *
                (klCounterexampleBasis n p.1 * klCounterexampleBasis n p.2)
          else 0) =
        fun p : klCounterexampleDomain × klCounterexampleDomain ↦
          ∑' n : ℕ, if p.1.1 0 ≤ 1 ∧ p.2.1 0 ≤ 1 then
            klCounterexampleEigenval n *
              (klCounterexampleBasis n p.1 * klCounterexampleBasis n p.2)
          else 0 := by
      ext p
      by_cases hp : p.1.1 0 ≤ 1 ∧ p.2.1 0 ≤ 1 <;> simp [hp]
    exact hfun_eq ▸ hcont_tsum

/-- Definitional expansion of `klCounterexampleLimitKernel`. -/
theorem klCounterexampleLimitKernel_def :
    (klCounterexampleLimitKernel : klCounterexampleDomain × klCounterexampleDomain → ℝ) =
      fun p ↦
        if p.1.1 0 ≤ 1 ∧ p.2.1 0 ≤ 1 then
          ∑' n : ℕ,
            klCounterexampleEigenval n *
              (klCounterexampleBasis n p.1 * klCounterexampleBasis n p.2)
        else 0 := by rfl

/-- Pointwise evaluation of `klCounterexampleLimitKernel`. -/
@[simp, grind =]
theorem klCounterexampleLimitKernel_apply
    (p : klCounterexampleDomain × klCounterexampleDomain) :
    klCounterexampleLimitKernel p =
      if p.1.1 0 ≤ 1 ∧ p.2.1 0 ≤ 1 then
        ∑' n : ℕ,
          klCounterexampleEigenval n *
            (klCounterexampleBasis n p.1 * klCounterexampleBasis n p.2)
      else 0 := by rfl

/-- `klCounterexampleLimitKernel` is a positive-semidefinite covariance kernel on
`klCounterexampleDomain`. -/
theorem isCovarianceKernel_klCounterexampleLimitKernel :
    ProbabilityTheory.IsCovarianceKernel (Function.curry klCounterexampleLimitKernel) := by
  let g : ℕ → klCounterexampleDomain → ℝ :=
    fun n x ↦ if x.1 0 ≤ 1 then klCounterexampleBasis n x else 0
  have heq : Function.curry klCounterexampleLimitKernel =
      fun x y ↦ ∑' n : ℕ, klCounterexampleEigenval n * (g n x * g n y) := by
    ext x y
    change klCounterexampleLimitKernel (x, y) = _
    rw [klCounterexampleLimitKernel_apply]
    by_cases hx : x.1 0 ≤ 1 <;> by_cases hy : y.1 0 ≤ 1 <;> simp [g, hx, hy]
  rw [heq]
  refine ProbabilityTheory.isCovarianceKernel_tsum_rankOne
    (fun n ↦ (klCounterexampleEigenval_pos n).le) fun x y ↦ ?_
  refine Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by positivity) (by norm_num : (2⁻¹ : ℝ) < 1)) fun n ↦ ?_
  by_cases hx : x.1 0 ≤ 1 <;> by_cases hy : y.1 0 ≤ 1
  · simp only [g, hx, hy, ↓reduceIte]
    exact norm_klCounterexample_term_le n hx hy
  all_goals
    simp only [g, hx, hy, ↓reduceIte, mul_zero, zero_mul, norm_zero]
    positivity

private lemma ae_le_one_klCounterexampleDomain :
    ∀ᵐ x : klCounterexampleDomain
      ∂(Measure.comap (Subtype.val : klCounterexampleDomain → EuclideanSpace ℝ (Fin 1)) volume),
      x.1 0 ≤ 1 := by
  rw [ae_iff, comap_subtype_volume_apply isCompact_klCounterexampleDomain]
  have himg_sub :
      (Subtype.val '' {x : klCounterexampleDomain | ¬ x.1 0 ≤ 1} :
        Set (EuclideanSpace ℝ (Fin 1))) ⊆
        {WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))} := by
    rintro y ⟨x, hx, rfl⟩
    have hx2 : x.1 0 = 2 := by
      rcases (mem_klCounterexampleDomain x.1).mp x.2 with ⟨_, h1⟩ | h2
      · exact False.elim (hx h1)
      · exact h2
    simp only [Set.mem_singleton_iff]
    ext i
    fin_cases i
    exact hx2
  exact measure_mono_null himg_sub (measure_singleton _)

private lemma ae_le_one_prod_klCounterexampleDomain :
    let μ := Measure.comap
      (Subtype.val : klCounterexampleDomain → EuclideanSpace ℝ (Fin 1)) volume
    ∀ᵐ p : klCounterexampleDomain × klCounterexampleDomain ∂(μ.prod μ),
      p.1.1 0 ≤ 1 ∧ p.2.1 0 ≤ 1 := by
  intro μ
  let _ : IsFiniteMeasure μ := isFiniteMeasure_comap_subtype_volume isCompact_klCounterexampleDomain
  let A : Set klCounterexampleDomain := {x | x.1 0 ≤ 1}
  have hAc : μ Aᶜ = 0 := ae_iff.mp ae_le_one_klCounterexampleDomain
  exact ae_iff.mpr (Measure.measure_prod_compl_eq_zero hAc hAc)

private lemma abs_klCounterexamplePartialSum_sub_limit_le (n : ℕ)
    {p : klCounterexampleDomain × klCounterexampleDomain} (hp1 : p.1.1 0 ≤ 1) (hp2 : p.2.1 0 ≤ 1) :
    |klKernelPartialSum klCounterexampleBasis klCounterexampleEigenval n p -
        klCounterexampleLimitKernel p| ≤ (2⁻¹ : ℝ) ^ n := by
  let f : ℕ → ℝ := fun j ↦
    klCounterexampleEigenval j * (klCounterexampleBasis j p.1 * klCounterexampleBasis j p.2)
  have hsumm : Summable f :=
    Summable.of_norm_bounded
      (summable_geometric_of_lt_one (by positivity) (by norm_num : (2⁻¹ : ℝ) < 1))
      fun j ↦ norm_klCounterexample_term_le j hp1 hp2
  have hsplit := hsumm.sum_add_tsum_nat_add (n + 1)
  have hpart : ∑ j ∈ Finset.range (n + 1), f j =
      klKernelPartialSum klCounterexampleBasis klCounterexampleEigenval n p := by
    rw [klKernelPartialSum_apply, Nat.range_succ_eq_Iic]
  have hlim : ∑' j, f j = klCounterexampleLimitKernel p := by
    rw [klCounterexampleLimitKernel_apply, ite_eq_left_iff.mpr fun h ↦ (h ⟨hp1, hp2⟩).elim]
  have htail_diff :
      klKernelPartialSum klCounterexampleBasis klCounterexampleEigenval n p -
          klCounterexampleLimitKernel p =
        -(∑' k : ℕ, f (k + (n + 1))) := by
    rw [← hpart, ← hlim, ← hsplit]; ring
  rw [htail_diff, abs_neg, ← Real.norm_eq_abs]
  have hsumm_shift : Summable (fun k : ℕ ↦ ‖f (k + (n + 1))‖) :=
    (summable_nat_add_iff (n + 1)).mpr hsumm.norm
  have htail_le :
      ‖∑' k : ℕ, f (k + (n + 1))‖ ≤ ∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + (n + 1)) := by
    refine (norm_tsum_le_tsum_norm hsumm_shift).trans ?_
    exact hsumm_shift.tsum_le_tsum (fun k ↦ norm_klCounterexample_term_le (k + (n + 1)) hp1 hp2)
      ((summable_nat_add_iff (n + 1)).mpr
        (summable_geometric_of_lt_one (by positivity) (by norm_num : (2⁻¹ : ℝ) < 1)))
  have hgeom : (∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + (n + 1))) = (2⁻¹ : ℝ) ^ n := by
    have hpow : (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + (n + 1))) =
        fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) * ((1 : ℝ) / 2) ^ k := by
      ext k; rw [add_comm k (n + 1), pow_add]; norm_num
    rw [hpow, tsum_mul_left, tsum_geometric_two, pow_succ']
    ring
  exact htail_le.trans_eq hgeom

/-- In `L²(klCounterexampleDomain × klCounterexampleDomain)`, the partial sums
`klKernelPartialSum klCounterexampleBasis klCounterexampleEigenval n` converge to
`klCounterexampleLimitKernel`. -/
theorem tendsto_toCompactProdL2_klCounterexample :
    Tendsto
      (fun n ↦ toCompactProdL2 isCompact_klCounterexampleDomain
        (klKernelPartialSum klCounterexampleBasis klCounterexampleEigenval n))
      atTop
      (𝓝 (toCompactProdL2 isCompact_klCounterexampleDomain klCounterexampleLimitKernel)) := by
  let _ : CompactSpace klCounterexampleDomain :=
    isCompact_iff_compactSpace.mp isCompact_klCounterexampleDomain
  let μ := Measure.comap
    (Subtype.val : klCounterexampleDomain → EuclideanSpace ℝ (Fin 1)) volume
  let _ : IsFiniteMeasure μ := isFiniteMeasure_comap_subtype_volume isCompact_klCounterexampleDomain
  have htend_sq :
      Tendsto
        (fun n ↦
          ‖toCompactProdL2 isCompact_klCounterexampleDomain
              (klKernelPartialSum klCounterexampleBasis klCounterexampleEigenval n) -
            toCompactProdL2 isCompact_klCounterexampleDomain klCounterexampleLimitKernel‖ ^ 2)
        atTop (𝓝 0) := by
    have hnorm_eq :
        (fun n ↦
          ‖toCompactProdL2 isCompact_klCounterexampleDomain
              (klKernelPartialSum klCounterexampleBasis klCounterexampleEigenval n) -
            toCompactProdL2 isCompact_klCounterexampleDomain klCounterexampleLimitKernel‖ ^ 2) =
          fun n ↦ ∫ p : klCounterexampleDomain × klCounterexampleDomain,
            (klKernelPartialSum klCounterexampleBasis klCounterexampleEigenval n p -
              klCounterexampleLimitKernel p) ^ 2 ∂(μ.prod μ) := by
      funext n
      rw [← map_sub, norm_sq_toCompactProdL2 isCompact_klCounterexampleDomain]
      rfl
    rw [hnorm_eq]
    have hupper : Tendsto (fun n : ℕ ↦ ((2⁻¹ : ℝ) ^ n) ^ 2 * (μ.prod μ).real Set.univ)
        atTop (𝓝 0) := by
      have hpow0 : Tendsto (fun n : ℕ ↦ ((2⁻¹ : ℝ) ^ n) ^ 2) atTop (𝓝 0) := by
        simpa only [zero_pow two_ne_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            (by norm_num : (2⁻¹ : ℝ) < 1)).pow 2
      simpa only [zero_mul] using hpow0.mul_const ((μ.prod μ).real Set.univ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun n ↦ ?_
    have hint_diff :
        Integrable (fun p : klCounterexampleDomain × klCounterexampleDomain ↦
          (klKernelPartialSum klCounterexampleBasis klCounterexampleEigenval n p -
            klCounterexampleLimitKernel p) ^ 2) (μ.prod μ) :=
      (((klKernelPartialSum klCounterexampleBasis klCounterexampleEigenval n).continuous.sub
        klCounterexampleLimitKernel.continuous).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hle_ae :
        (fun p : klCounterexampleDomain × klCounterexampleDomain ↦
          (klKernelPartialSum klCounterexampleBasis klCounterexampleEigenval n p -
            klCounterexampleLimitKernel p) ^ 2) ≤ᵐ[μ.prod μ]
          fun _ ↦ ((2⁻¹ : ℝ) ^ n) ^ 2 := by
      filter_upwards [ae_le_one_prod_klCounterexampleDomain] with p ⟨hp1, hp2⟩
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_klCounterexamplePartialSum_sub_limit_le n hp1 hp2) 2
    calc ∫ p : klCounterexampleDomain × klCounterexampleDomain,
          (klKernelPartialSum klCounterexampleBasis klCounterexampleEigenval n p -
            klCounterexampleLimitKernel p) ^ 2 ∂(μ.prod μ)
        ≤ ∫ _ : klCounterexampleDomain × klCounterexampleDomain,
            ((2⁻¹ : ℝ) ^ n) ^ 2 ∂(μ.prod μ) :=
          integral_mono_ae hint_diff (integrable_const _) hle_ae
      _ = ((2⁻¹ : ℝ) ^ n) ^ 2 * (μ.prod μ).real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
  rw [tendsto_iff_dist_tendsto_zero]
  have hdist_eq :
      (fun n ↦ dist
        (toCompactProdL2 isCompact_klCounterexampleDomain
          (klKernelPartialSum klCounterexampleBasis klCounterexampleEigenval n))
        (toCompactProdL2 isCompact_klCounterexampleDomain klCounterexampleLimitKernel)) =
      fun n ↦ Real.sqrt
        (‖toCompactProdL2 isCompact_klCounterexampleDomain
            (klKernelPartialSum klCounterexampleBasis klCounterexampleEigenval n) -
          toCompactProdL2 isCompact_klCounterexampleDomain klCounterexampleLimitKernel‖ ^ 2) := by
    funext n
    rw [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  rw [hdist_eq]
  simpa only [Real.sqrt_zero, Function.comp_def] using
    (Real.continuous_sqrt.tendsto 0).comp htend_sq

/-- **Sharpness of `IsOpenPosMeasure` for `L²(D × D)` convergence**: on
`klCounterexampleDomain = [0, 1] ∪ {2}`, `klCounterexampleBasis` and `klCounterexampleEigenval`
satisfy `L²(D)`-orthonormality, strict positivity, and summability, and `klKernelPartialSum`
converges in `L²(D × D)` to the continuous covariance kernel `klCounterexampleLimitKernel`, yet
diverges pointwise at the isolated point `2` and fails to converge uniformly on `D × D`. -/
theorem exists_tendsto_toCompactProdL2_not_tendstoUniformly_klCounterexample :
    ∃ K : C(klCounterexampleDomain × klCounterexampleDomain, ℝ),
      Orthonormal ℝ (fun n ↦
        toCompactDomainL2 isCompact_klCounterexampleDomain (klCounterexampleBasis n)) ∧
      (∀ n, 0 < klCounterexampleEigenval n) ∧
      Summable klCounterexampleEigenval ∧
      ProbabilityTheory.IsCovarianceKernel (Function.curry K) ∧
      Tendsto
        (fun n ↦ toCompactProdL2 isCompact_klCounterexampleDomain
          (klKernelPartialSum klCounterexampleBasis klCounterexampleEigenval n))
        atTop (𝓝 (toCompactProdL2 isCompact_klCounterexampleDomain K)) ∧
      (∀ x : klCounterexampleDomain, x.1 0 = 2 →
        ¬ ∃ L : ℝ,
          Tendsto
            (fun n ↦ klKernelPartialSum klCounterexampleBasis klCounterexampleEigenval n (x, x))
            atTop (𝓝 L)) ∧
      ¬ ∃ K' : C(klCounterexampleDomain × klCounterexampleDomain, ℝ),
        TendstoUniformly
          (fun n p ↦ klKernelPartialSum klCounterexampleBasis klCounterexampleEigenval n p)
          K' atTop :=
  ⟨klCounterexampleLimitKernel,
    orthonormal_klCounterexampleBasis,
    klCounterexampleEigenval_pos,
    summable_klCounterexampleEigenval,
    isCovarianceKernel_klCounterexampleLimitKernel,
    tendsto_toCompactProdL2_klCounterexample,
    not_exists_tendsto_klCounterexampleKernel_isolated,
    not_exists_tendstoUniformly_klCounterexampleKernel⟩

/-- **Failure of Mercer's expansion (`\label{Eq:KExpansion}`) without `IsOpenPosMeasure`**: on
`klCounterexampleDomain = [0, 1] ∪ {2}`, the continuous rank-one covariance kernel
`K₀ (x, y) = max 0 (x 0 - 1) * max 0 (y 0 - 1)` takes value `K₀ (x₂, x₂) = 1 ≠ 0` at the isolated
point `x₂` (`x₂ 0 = 2`), yet vanishes in `L²(D × D)` (`toCompactProdL2 ... K₀ = 0`) and has
vanishing diagonal integral `∫ x, K₀ (x, x) ∂μ = 0`. Consequently, `K₀` admits neither a
trace-summable pointwise Mercer expansion (`∑' k, lam k = ∫ x, K₀ (x, x) ∂μ`) nor a normalized
eigenfunction expansion converging uniformly on `D × D`. -/
theorem exists_continuous_covKernel_not_mercer_of_not_isOpenPosMeasure :
    let μ := Measure.comap
      (Subtype.val : klCounterexampleDomain → EuclideanSpace ℝ (Fin 1)) volume
    ¬ μ.IsOpenPosMeasure ∧
      ∃ K₀ : C(klCounterexampleDomain × klCounterexampleDomain, ℝ),
        ProbabilityTheory.IsCovarianceKernel (Function.curry K₀) ∧
        (∃ x₂ : klCounterexampleDomain, x₂.1 0 = 2 ∧ K₀ (x₂, x₂) = 1 ∧ K₀ (x₂, x₂) ≠ 0) ∧
        toCompactProdL2 isCompact_klCounterexampleDomain K₀ = 0 ∧
        ∫ x : klCounterexampleDomain, K₀ (x, x) ∂μ = 0 ∧
        (¬ ∃ (lam : ℕ → ℝ) (e : ℕ → C(klCounterexampleDomain, ℝ)),
          (∀ k, 0 ≤ lam k) ∧
          Summable lam ∧
          ∑' k, lam k = ∫ x : klCounterexampleDomain, K₀ (x, x) ∂μ ∧
          ∀ x y : klCounterexampleDomain,
            HasSum (fun k ↦ lam k * e k x * e k y) (K₀ (x, y))) ∧
        (¬ ∃ (lam : ℕ → ℝ) (e : ℕ → C(klCounterexampleDomain, ℝ)),
          (∀ k, 0 ≤ lam k) ∧
          (∀ k, 0 < lam k → ∫ x : klCounterexampleDomain, (e k x) ^ 2 ∂μ = 1) ∧
          (∀ k x, ∫ y : klCounterexampleDomain, K₀ (x, y) * e k y ∂μ = lam k * e k x) ∧
          TendstoUniformly (fun n p ↦ klKernelPartialSum e lam n p) K₀ atTop) := by
  intro μ
  let _ : CompactSpace klCounterexampleDomain :=
    isCompact_iff_compactSpace.mp isCompact_klCounterexampleDomain
  let _ : IsFiniteMeasure μ := isFiniteMeasure_comap_subtype_volume isCompact_klCounterexampleDomain
  let K₀ : C(klCounterexampleDomain × klCounterexampleDomain, ℝ) :=
    ⟨fun p ↦ max 0 (p.1.1 0 - 1) * max 0 (p.2.1 0 - 1),
      (continuous_const.max
        ((euclidFinOneHomeomorph.continuous.comp
          (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).mul
      (continuous_const.max
        ((euclidFinOneHomeomorph.continuous.comp
          (continuous_subtype_val.comp continuous_snd)).sub continuous_const))⟩
  have hK₀_cov : ProbabilityTheory.IsCovarianceKernel (Function.curry K₀) := by
    change ProbabilityTheory.IsCovarianceKernel
      (fun x y : klCounterexampleDomain ↦ max 0 (x.1 0 - 1) * max 0 (y.1 0 - 1))
    exact ProbabilityTheory.isCovarianceKernel_rankOne fun z : klCounterexampleDomain ↦
      max 0 (z.1 0 - 1)
  let x₂ : klCounterexampleDomain :=
    ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ)), (mem_klCounterexampleDomain _).mpr (Or.inr rfl)⟩
  have hx₂_coord : x₂.1 0 = 2 := rfl
  have hx₂_val : K₀ (x₂, x₂) = 1 := by
    change max (0 : ℝ) (x₂.1 0 - 1) * max (0 : ℝ) (x₂.1 0 - 1) = 1
    rw [hx₂_coord]
    norm_num
  have hx₂_ne : K₀ (x₂, x₂) ≠ 0 := by rw [hx₂_val]; exact one_ne_zero
  have hK₀_l2 : toCompactProdL2 isCompact_klCounterexampleDomain K₀ = 0 := by
    have hnorm_sq : ‖toCompactProdL2 isCompact_klCounterexampleDomain K₀‖ ^ 2 = 0 := by
      rw [norm_sq_toCompactProdL2 isCompact_klCounterexampleDomain K₀]
      have hzero_ae :
          (fun p : klCounterexampleDomain × klCounterexampleDomain ↦ (K₀ p) ^ 2) =ᵐ[μ.prod μ]
            fun _ ↦ (0 : ℝ) := by
        filter_upwards [ae_le_one_prod_klCounterexampleDomain] with p ⟨hp1, _⟩
        change (max (0 : ℝ) (p.1.1 0 - 1) * max (0 : ℝ) (p.2.1 0 - 1)) ^ 2 = 0
        rw [max_eq_left (sub_nonpos.mpr hp1), zero_mul, zero_pow two_ne_zero]
      rw [integral_congr_ae hzero_ae, integral_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
  have hK₀_diag_int : ∫ x : klCounterexampleDomain, K₀ (x, x) ∂μ = 0 := by
    have hzero_ae : (fun x : klCounterexampleDomain ↦ K₀ (x, x)) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_le_one_klCounterexampleDomain] with x hx
      change max (0 : ℝ) (x.1 0 - 1) * max (0 : ℝ) (x.1 0 - 1) = 0
      rw [max_eq_left (sub_nonpos.mpr hx), zero_mul]
    rw [integral_congr_ae hzero_ae, integral_zero]
  refine ⟨not_isOpenPosMeasure_klCounterexampleDomain, K₀, hK₀_cov,
    ⟨x₂, hx₂_coord, hx₂_val, hx₂_ne⟩, hK₀_l2, hK₀_diag_int, ?_, ?_⟩
  · rintro ⟨lam, e, hlam_nn, hlam_sum, htr, hhas⟩
    have hlam0 : ∀ k, lam k = 0 := fun k ↦
      le_antisymm ((hlam_sum.le_tsum k fun j _ ↦ hlam_nn j).trans_eq
        (htr.trans hK₀_diag_int)) (hlam_nn k)
    have hhas0 := hhas x₂ x₂
    simp_rw [hlam0, zero_mul] at hhas0
    exact hx₂_ne (hhas0.unique hasSum_zero)
  · rintro ⟨lam, e, hlam_nn, he_norm, heig, hunif⟩
    have hlam_zero : ∀ k, lam k = 0 := by
      intro k
      by_contra hne
      have hpos : 0 < lam k := lt_of_le_of_ne (hlam_nn k) (Ne.symm hne)
      have he_zero : ∀ x : klCounterexampleDomain, e k x = 0 := by
        intro x
        have hint0 : ∫ y : klCounterexampleDomain, K₀ (x, y) * e k y ∂μ = 0 := by
          have hae0 :
              (fun y : klCounterexampleDomain ↦ K₀ (x, y) * e k y) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
            filter_upwards [ae_le_one_klCounterexampleDomain] with y hy
            change max (0 : ℝ) (x.1 0 - 1) * max (0 : ℝ) (y.1 0 - 1) * e k y = 0
            rw [max_eq_left (sub_nonpos.mpr hy), mul_zero, zero_mul]
          rw [integral_congr_ae hae0, integral_zero]
        have hmul0 : lam k * e k x = 0 := (heig k x).symm.trans hint0
        exact (mul_eq_zero.mp hmul0).resolve_left hpos.ne'
      have hnorm1 := he_norm k hpos
      have hint_sq0 : ∫ x : klCounterexampleDomain, (e k x) ^ 2 ∂μ = 0 := by
        simp_rw [he_zero, zero_pow two_ne_zero, integral_zero]
      linarith
    have hps_zero : ∀ n : ℕ, klKernelPartialSum e lam n (x₂, x₂) = 0 := fun n ↦ by
      rw [klKernelPartialSum_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [hlam_zero k, zero_mul]
    have htend0 :
        Tendsto (fun n ↦ klKernelPartialSum e lam n (x₂, x₂)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [hps_zero] using tendsto_const_nhds
    have hlim := tendsto_nhds_unique (hunif.tendsto_at (x₂, x₂)) htend0
    exact hx₂_ne hlim

end SharpL2AndMercerObstruction

end Papers.arxiv_2208_14779

