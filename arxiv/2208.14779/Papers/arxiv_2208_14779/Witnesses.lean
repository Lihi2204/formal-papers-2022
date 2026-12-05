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

public import Papers.arxiv_2208_14779.Counterexample
public import Papers.arxiv_2208_14779.NecessityAndDini

import PaperLib.Probability.BrownianMotion.KarhunenLoeveBridge
import Mathlib.Analysis.PSeries
import Mathlib.Topology.UniformSpace.Dini
import TauCeti.Analysis.Fourier.SineSeries

/-!
# Positive and Negative Karhunen–Loève Basis Witnesses on `[0, 1]`

This module formalizes concrete positive and negative Karhunen–Loève basis witnesses on the
unit-interval domain `Papers.«arxiv-2208.14779».klUnitIntervalDomain` (`[0, 1] ⊆ ℝ¹`) from
`arXiv:2208.14779v1` (Ricardo Carrizo Vergara, *Necessary and sufficient conditions for a family
of continuous functions to form a Karhunen-Loève basis*, August 2022), proved in Lean under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Positive Brownian Bridge Witness on `[0, 1]`**:
   The Dirichlet sine basis `Papers.«arxiv-2208.14779».klSineBasis` with Brownian bridge
   eigenvalues `Papers.«arxiv-2208.14779».klBridgeEigenval` (`1 / ((n + 1) * π)^2`) forms a
   complete orthonormal `HilbertBasis` of `L²([0, 1])`
   (`Papers.«arxiv-2208.14779».hilbertBasis_klSineBasis`), is strictly positive, summable, in
   `ℓ¹(ℕ)`, and has equicontinuous diagonal partial sums; its kernel partial sums converge
   uniformly on `[0, 1] × [0, 1]` and in `L²([0, 1] × [0, 1])` to the continuous covariance
   kernel `Papers.«arxiv-2208.14779».brownianBridgeCovKernel`
   (`(x, y) ↦ min (x 0) (y 0) - x 0 * y 0`), yielding unconditional non-degenerate joint witnesses
   (`Papers.«arxiv-2208.14779».witness_repaired_klBasis_nonvacuous`,
   `Papers.«arxiv-2208.14779».witness_hilbertBasis_klBasis_nonvacuous`).
2. **Negative Disjoint Narrowing Sine-Arch Witness on `[0, 1]`**:
   The disjoint narrowing sine-arch orthonormal basis `Papers.«arxiv-2208.14779».klSpikeBasis`
   paired with the geometric sequence `Papers.«arxiv-2208.14779».klCounterexampleEigenval`
   (`2⁻¹ ^ (n + 1)`) violates diagonal equicontinuity at `0`
   (`Papers.«arxiv-2208.14779».not_equicontinuous_klSpikeBasis`) and hence admits no uniform
   continuous kernel limit on `[0, 1] × [0, 1]`
   (`Papers.«arxiv-2208.14779».not_exists_tendstoUniformly_klSpikeBasis`).

## Main declarations

* `Papers.«arxiv-2208.14779».klSineBasis`,
  `Papers.«arxiv-2208.14779».klSineBasis_def`,
  `Papers.«arxiv-2208.14779».klSineBasis_apply`,
  `Papers.«arxiv-2208.14779».orthonormal_klSineBasis`,
  `Papers.«arxiv-2208.14779».hilbertBasis_klSineBasis`,
  `Papers.«arxiv-2208.14779».klBridgeEigenval`,
  `Papers.«arxiv-2208.14779».klBridgeEigenval_def`,
  `Papers.«arxiv-2208.14779».klBridgeEigenval_apply`,
  `Papers.«arxiv-2208.14779».klBridgeEigenval_pos`,
  `Papers.«arxiv-2208.14779».summable_klBridgeEigenval`,
  `Papers.«arxiv-2208.14779».memℓp_one_klBridgeEigenval`,
  `Papers.«arxiv-2208.14779».brownianBridgeCovKernel`,
  `Papers.«arxiv-2208.14779».brownianBridgeCovKernel_def`,
  `Papers.«arxiv-2208.14779».brownianBridgeCovKernel_apply`,
  `Papers.«arxiv-2208.14779».tendstoUniformly_klSineBasis_brownianBridgeCovKernel`,
  `Papers.«arxiv-2208.14779».tendsto_toCompactProdL2_klSineBasis_brownianBridgeCovKernel`,
  `Papers.«arxiv-2208.14779».isCovarianceKernel_brownianBridgeCovKernel`,
  `Papers.«arxiv-2208.14779».equicontinuous_klSineBasis_klBridgeEigenval`,
  `Papers.«arxiv-2208.14779».witness_repaired_klBasis_nonvacuous`,
  `Papers.«arxiv-2208.14779».witness_hilbertBasis_klBasis_nonvacuous`.
* `Papers.«arxiv-2208.14779».klSpikeBasis`,
  `Papers.«arxiv-2208.14779».klSpikeBasis_def`,
  `Papers.«arxiv-2208.14779».klSpikeBasis_apply`,
  `Papers.«arxiv-2208.14779».orthonormal_klSpikeBasis`,
  `Papers.«arxiv-2208.14779».not_equicontinuous_klSpikeBasis`,
  `Papers.«arxiv-2208.14779».not_exists_tendstoUniformly_klSpikeBasis`.

## Source correspondence

* `CarrizoV_-_Necessary_and_sufficient_conditions_for_KL_basis.tex`
  (`arXiv:2208.14779v1`):
  * `\label{Theo:KLbasisNecSuf}`:
    `Papers.«arxiv-2208.14779».hilbertBasis_klSineBasis`,
    `Papers.«arxiv-2208.14779».witness_repaired_klBasis_nonvacuous`,
    `Papers.«arxiv-2208.14779».witness_hilbertBasis_klBasis_nonvacuous`,
    `Papers.«arxiv-2208.14779».not_equicontinuous_klSpikeBasis`,
    `Papers.«arxiv-2208.14779».not_exists_tendstoUniformly_klSpikeBasis`.
  * `\label{Eq:KExpansion}` and `\label{Eq:LimitExpansion}`:
    `Papers.«arxiv-2208.14779».tendstoUniformly_klSineBasis_brownianBridgeCovKernel`,
    `Papers.«arxiv-2208.14779».tendsto_toCompactProdL2_klSineBasis_brownianBridgeCovKernel`,
    `Papers.«arxiv-2208.14779».isCovarianceKernel_brownianBridgeCovKernel`.
  * `\label{Eq:DefVn}`:
    `Papers.«arxiv-2208.14779».equicontinuous_klSineBasis_klBridgeEigenval`,
    `Papers.«arxiv-2208.14779».not_equicontinuous_klSpikeBasis`.
-/

public section
noncomputable section

namespace Papers.arxiv_2208_14779

open Filter Finset Function MeasureTheory Topology
open scoped ENNReal NNReal InnerProductSpace Real

/-! ### 1. Positive Brownian bridge witness on `[0, 1]` -/

section UnitIntervalPositiveWitness

/-- Dirichlet sine basis `x ↦ √2 * sin ((n + 1) * π * x 0)` on `klUnitIntervalDomain`. -/
def klSineBasis (n : ℕ) : C(klUnitIntervalDomain, ℝ) :=
  ⟨fun x ↦ Real.sqrt 2 * Real.sin (((n : ℝ) + 1) * Real.pi * x.1 0),
    continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtype_val)))⟩

/-- Definitional expansion of `klSineBasis`. -/
theorem klSineBasis_def (n : ℕ) :
    (klSineBasis n : klUnitIntervalDomain → ℝ) =
      fun x ↦ Real.sqrt 2 * Real.sin (((n : ℝ) + 1) * Real.pi * x.1 0) := by rfl

/-- Pointwise evaluation of `klSineBasis n` at `x : klUnitIntervalDomain`. -/
@[simp, grind =]
theorem klSineBasis_apply (n : ℕ) (x : klUnitIntervalDomain) :
    klSineBasis n x = Real.sqrt 2 * Real.sin (((n : ℝ) + 1) * Real.pi * x.1 0) := by rfl

/-- `klSineBasis` is an orthonormal sequence in `L²(klUnitIntervalDomain)`. -/
theorem orthonormal_klSineBasis :
    Orthonormal ℝ (fun n ↦ toCompactDomainL2 isCompact_klUnitIntervalDomain (klSineBasis n)) := by
  rw [orthonormal_toCompactDomainL2_iff isCompact_klUnitIntervalDomain]
  have hpre : klUnitIntervalDomain = euclidFinOneMeasurableEquiv ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_preimage, euclidFinOneMeasurableEquiv_apply]
    exact mem_klUnitIntervalDomain x
  have hbridge (n m : ℕ) :
      ∫ x : klUnitIntervalDomain, klSineBasis n x * klSineBasis m x
          ∂(Measure.comap
            (Subtype.val : klUnitIntervalDomain → EuclideanSpace ℝ (Fin 1)) volume) =
        if n = m then 1 else 0 := by
    simp only [klSineBasis_apply]
    rw [integral_subtype_coord_eq_interval isCompact_klUnitIntervalDomain hpre
      (Measure.restrict_congr_set Ioc_ae_eq_Icc.symm)
      (fun t ↦
        (Real.sqrt 2 * Real.sin (((n : ℝ) + 1) * Real.pi * t)) *
          (Real.sqrt 2 * Real.sin (((m : ℝ) + 1) * Real.pi * t))),
      orthonormal_sin_interval n m]
  exact ⟨fun n ↦ by simpa [sq] using hbridge n n,
    fun n m hnm ↦ by simpa [hnm] using hbridge n m⟩

/-- `klSineBasis` forms a complete orthonormal `HilbertBasis` of `L²(klUnitIntervalDomain)`. -/
theorem hilbertBasis_klSineBasis :
    ∃ b : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (Measure.comap
        (Subtype.val : klUnitIntervalDomain → EuclideanSpace ℝ (Fin 1)) volume)),
      ∀ n, b n =
        toCompactDomainL2 isCompact_klUnitIntervalDomain (klSineBasis n) := by
  let μ := Measure.comap
    (Subtype.val : klUnitIntervalDomain → EuclideanSpace ℝ (Fin 1)) volume
  let v : ℕ → Lp ℝ 2 μ :=
    fun n ↦ toCompactDomainL2 isCompact_klUnitIntervalDomain (klSineBasis n)
  have hbot : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro g hg
    let ψ : klUnitIntervalDomain → ℝ := fun x ↦ x.1 0
    have hcomp : ψ = euclidFinOneMeasurableEquiv ∘ Subtype.val :=
      funext fun x ↦ (euclidFinOneMeasurableEquiv_apply x.1).symm
    have hψ_emb : MeasurableEmbedding ψ := by
      rw [hcomp]
      exact euclidFinOneMeasurableEquiv.measurableEmbedding.comp
        (MeasurableEmbedding.subtype_coe isCompact_klUnitIntervalDomain.isClosed.measurableSet)
    have hpre : klUnitIntervalDomain =
        euclidFinOneMeasurableEquiv ⁻¹' Set.Icc (0 : ℝ) 1 := by
      ext x
      simp only [Set.mem_preimage, euclidFinOneMeasurableEquiv_apply]
      exact mem_klUnitIntervalDomain x
    have hψ_map : μ.map ψ = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
      rw [hcomp, ← Measure.map_map euclidFinOneMeasurableEquiv.measurable measurable_subtype_coe,
        map_comap_subtype_coe isCompact_klUnitIntervalDomain.isClosed.measurableSet volume, hpre,
        ← Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      ext A hA
      rw [Measure.map_apply euclidFinOneMeasurableEquiv.measurable hA,
        Measure.restrict_apply (hA.preimage euclidFinOneMeasurableEquiv.measurable),
        ← Set.preimage_inter,
        measurePreserving_euclidFinOne.measure_preimage
          (hA.inter measurableSet_Icc).nullMeasurableSet,
        Measure.restrict_apply hA]
    have hψ_mp : MeasurePreserving ψ μ (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      ⟨hψ_emb.measurable, hψ_map⟩
    let gtilde : ℝ → ℝ := Function.extend ψ (g : klUnitIntervalDomain → ℝ) 0
    have hcomp : gtilde ∘ ψ = (g : klUnitIntervalDomain → ℝ) :=
      funext fun x ↦ hψ_emb.injective.extend_apply _ _ x
    have hg_memLp : MemLp gtilde 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      rw [← hψ_mp.map_eq, hψ_emb.memLp_map_measure_iff, hcomp]
      exact Lp.memLp g
    let _ : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      ⟨by rw [← hψ_mp.map_eq, Measure.map_apply hψ_emb.measurable MeasurableSet.univ]
          change μ Set.univ < ⊤
          exact (isFiniteMeasure_comap_subtype_volume
            isCompact_klUnitIntervalDomain).measure_univ_lt_top⟩
    have hg_int : IntegrableOn gtilde (Set.Ioc (0 : ℝ) 1) volume :=
      hg_memLp.integrable one_le_two
    have hzero_on_Ioc : gtilde =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] 0 := by
      refine TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero hg_int fun k hk ↦ ?_
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hin := (Submodule.mem_orthogonal _ _).1 hg (v n) (Submodule.subset_span ⟨n, rfl⟩)
      rw [L2.inner_def] at hin
      have hint_g : ∫ x : klUnitIntervalDomain, g x * klSineBasis n x ∂μ = 0 := by
        refine (integral_congr_ae ?_).trans hin
        filter_upwards [coeFn_toCompactDomainL2
          isCompact_klUnitIntervalDomain (klSineBasis n)] with x hx
        change g x * klSineBasis n x = inner ℝ (v n x) (g x)
        rw [hx, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
      have hint_sin :
          ∫ t in (0 : ℝ)..1,
              gtilde t * Real.sin ((n.succ : ℝ) * Real.pi * (t - 0) / (1 - 0)) =
            (Real.sqrt 2)⁻¹ * ∫ x : klUnitIntervalDomain, g x * klSineBasis n x ∂μ := by
        have hpull :
            ∫ t in (0 : ℝ)..1,
                gtilde t * (Real.sqrt 2 * Real.sin (((n : ℝ) + 1) * Real.pi * t)) =
              ∫ x : klUnitIntervalDomain, g x * klSineBasis n x ∂μ := by
          rw [intervalIntegral.integral_of_le zero_le_one, ← hψ_mp.map_eq, hψ_emb.integral_map]
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          have hx : gtilde (ψ x) = g x := congrFun hcomp x
          dsimp only
          rw [hx, klSineBasis_apply]
        rw [← hpull, intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
        rw [show (n.succ : ℝ) * Real.pi * (t - 0) / (1 - 0) = ((n : ℝ) + 1) * Real.pi * t by
          push_cast; ring]
        field_simp [(Real.sqrt_pos.mpr two_pos).ne']
      rw [hint_sin, hint_g, mul_zero]
    have hzero_ae : (g : klUnitIntervalDomain → ℝ) =ᵐ[μ] 0 :=
      (hψ_mp.quasiMeasurePreserving.ae hzero_on_Ioc).mono fun x hx ↦ by
        rwa [← congrFun hcomp x]
    exact Lp.ext (hzero_ae.trans (Lp.coeFn_zero ℝ 2 μ).symm)
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot (𝕜 := ℝ) orthonormal_klSineBasis hbot,
    fun n ↦ by rw [HilbertBasis.coe_mkOfOrthogonalEqBot]⟩

/-- Brownian bridge eigenvalues `1 / ((n + 1) * π) ^ 2`. -/
def klBridgeEigenval (n : ℕ) : ℝ :=
  1 / (((n : ℝ) + 1) * Real.pi) ^ 2

/-- Definitional expansion of `klBridgeEigenval`. -/
theorem klBridgeEigenval_def (n : ℕ) :
    klBridgeEigenval n = 1 / (((n : ℝ) + 1) * Real.pi) ^ 2 := by rfl

/-- Pointwise evaluation of `klBridgeEigenval`. -/
@[simp, grind =]
theorem klBridgeEigenval_apply (n : ℕ) :
    klBridgeEigenval n = 1 / (((n : ℝ) + 1) * Real.pi) ^ 2 := by rfl

/-- Every term of `klBridgeEigenval` is strictly positive. -/
theorem klBridgeEigenval_pos (n : ℕ) : 0 < klBridgeEigenval n := by
  rw [klBridgeEigenval_apply]; positivity

/-- `klBridgeEigenval` is summable. -/
theorem summable_klBridgeEigenval : Summable klBridgeEigenval := by
  have hp : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have hshift := ((summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hp).congr
    fun n ↦ by push_cast; rfl
  refine (hshift.mul_left (1 / Real.pi ^ 2)).congr fun n ↦ ?_
  rw [klBridgeEigenval_apply]; field_simp

/-- `klBridgeEigenval` belongs to `ℓ¹(ℕ)`. -/
theorem memℓp_one_klBridgeEigenval : Memℓp klBridgeEigenval 1 :=
  (memℓp_one_iff_summable_of_nonneg fun n ↦ (klBridgeEigenval_pos n).le).mpr
    summable_klBridgeEigenval

/-- Continuous Brownian bridge covariance kernel `(x, y) ↦ min (x 0) (y 0) - x 0 * y 0` on
`klUnitIntervalDomain × klUnitIntervalDomain`. -/
def brownianBridgeCovKernel : C(klUnitIntervalDomain × klUnitIntervalDomain, ℝ) :=
  ⟨fun p ↦ min (p.1.1 0) (p.2.1 0) - p.1.1 0 * p.2.1 0,
    (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        (continuous_subtype_val.comp continuous_fst)).min
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        (continuous_subtype_val.comp continuous_snd))).sub
      (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        (continuous_subtype_val.comp continuous_fst)).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
          (continuous_subtype_val.comp continuous_snd)))⟩

/-- Definitional expansion of `brownianBridgeCovKernel`. -/
theorem brownianBridgeCovKernel_def :
    (brownianBridgeCovKernel : klUnitIntervalDomain × klUnitIntervalDomain → ℝ) =
      fun p ↦ min (p.1.1 0) (p.2.1 0) - p.1.1 0 * p.2.1 0 := by rfl

/-- Pointwise evaluation of `brownianBridgeCovKernel`. -/
@[simp, grind =]
theorem brownianBridgeCovKernel_apply (p : klUnitIntervalDomain × klUnitIntervalDomain) :
    brownianBridgeCovKernel p = min (p.1.1 0) (p.2.1 0) - p.1.1 0 * p.2.1 0 := by rfl

private lemma klKernelPartialSum_klSineBasis_eq (n : ℕ)
    (p : klUnitIntervalDomain × klUnitIntervalDomain) :
    klKernelPartialSum klSineBasis klBridgeEigenval n p =
      ∑ j ∈ Finset.range (n + 1), ProbabilityTheory.klKernelTerm 1 (p.1.1 0) (p.2.1 0) j := by
  rw [klKernelPartialSum_apply, Nat.range_succ_eq_Iic]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [klBridgeEigenval_apply, klSineBasis_apply, klSineBasis_apply,
    ProbabilityTheory.klKernelTerm_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  simp only [div_one, mul_one]
  rw [show Real.sqrt 2 * Real.sin (((j : ℝ) + 1) * Real.pi * p.1.1 0) *
      (Real.sqrt 2 * Real.sin (((j : ℝ) + 1) * Real.pi * p.2.1 0)) =
      (Real.sqrt 2 * Real.sqrt 2) * (Real.sin (((j : ℝ) + 1) * Real.pi * p.1.1 0) *
        Real.sin (((j : ℝ) + 1) * Real.pi * p.2.1 0)) by ring,
    Real.mul_self_sqrt zero_le_two]
  field_simp [hpi, hj]

private lemma tendsto_klKernelPartialSum_klSineBasis
    (p : klUnitIntervalDomain × klUnitIntervalDomain) :
    Tendsto (fun n ↦ klKernelPartialSum klSineBasis klBridgeEigenval n p) atTop
      (𝓝 (brownianBridgeCovKernel p)) := by
  simp_rw [klKernelPartialSum_klSineBasis_eq]
  have hp1 := (mem_klUnitIntervalDomain p.1.1).mp p.1.2
  have hp2 := (mem_klUnitIntervalDomain p.2.1).mp p.2.2
  have hsum := ProbabilityTheory.hasSum_klKernelTerm (ΔT := 1) zero_lt_one hp1.1 hp1.2 hp2.1 hp2.2
  rw [div_one, ← brownianBridgeCovKernel_apply p] at hsum
  exact hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- The Karhunen–Loève partial sums of `klSineBasis` and `klBridgeEigenval` converge uniformly
on `klUnitIntervalDomain × klUnitIntervalDomain` to `brownianBridgeCovKernel`. -/
theorem tendstoUniformly_klSineBasis_brownianBridgeCovKernel :
    TendstoUniformly (fun n p ↦ klKernelPartialSum klSineBasis klBridgeEigenval n p)
      brownianBridgeCovKernel atTop := by
  let _ : CompactSpace klUnitIntervalDomain :=
    isCompact_iff_compactSpace.mp isCompact_klUnitIntervalDomain
  have hdiag_unif :
      TendstoUniformly (fun n (x : klUnitIntervalDomain) ↦
          klDiagPartialSum klSineBasis klBridgeEigenval n x)
        (fun x ↦ brownianBridgeCovKernel (x, x)) atTop :=
    Monotone.tendstoUniformly_of_forall_tendsto
      (fun n ↦ (klDiagPartialSum klSineBasis klBridgeEigenval n).continuous)
      (fun _ _ hmn x ↦
        klDiagPartialSum_mono klSineBasis (fun j ↦ (klBridgeEigenval_pos j).le) x hmn)
      (brownianBridgeCovKernel.continuous.comp (continuous_id.prodMk continuous_id))
      fun x ↦ by
        simpa only [klKernelPartialSum_diag] using tendsto_klKernelPartialSum_klSineBasis (x, x)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Metric.tendstoUniformly_iff.mp hdiag_unif (ε / 2) (half_pos hε))
  rw [eventually_atTop]
  refine ⟨N, fun n hn p ↦ ?_⟩
  have hcauchy (m : ℕ) (hnm : n ≤ m) :
      |klKernelPartialSum klSineBasis klBridgeEigenval m p -
          klKernelPartialSum klSineBasis klBridgeEigenval n p| ≤ ε / 2 := by
    rw [klKernelPartialSum_sub_of_le _ _ hnm p]
    have hrewrite :
        ∑ j ∈ Finset.Ioc n m, klBridgeEigenval j * (klSineBasis j p.1 * klSineBasis j p.2) =
          ∑ j ∈ Finset.Ioc n m,
            (Real.sqrt (klBridgeEigenval j) * klSineBasis j p.1) *
              (Real.sqrt (klBridgeEigenval j) * klSineBasis j p.2) :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hsq := Real.mul_self_sqrt (klBridgeEigenval_pos j).le
        calc klBridgeEigenval j * (klSineBasis j p.1 * klSineBasis j p.2)
            = (Real.sqrt (klBridgeEigenval j) * Real.sqrt (klBridgeEigenval j)) *
                (klSineBasis j p.1 * klSineBasis j p.2) := by rw [hsq]
          _ = _ := by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioc n m)
      (fun j ↦ Real.sqrt (klBridgeEigenval j) * klSineBasis j p.1)
      (fun j ↦ Real.sqrt (klBridgeEigenval j) * klSineBasis j p.2)
    have hdiag_bound (x : klUnitIntervalDomain) :
        ∑ j ∈ Finset.Ioc n m, (Real.sqrt (klBridgeEigenval j) * klSineBasis j x) ^ 2 ≤ ε / 2 := by
      have hsum_eq :
          ∑ j ∈ Finset.Ioc n m, (Real.sqrt (klBridgeEigenval j) * klSineBasis j x) ^ 2 =
            klDiagPartialSum klSineBasis klBridgeEigenval m x -
              klDiagPartialSum klSineBasis klBridgeEigenval n x := by
        rw [klDiagPartialSum_sub_of_le _ _ hnm x]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [mul_pow, Real.sq_sqrt (klBridgeEigenval_pos j).le]
      have htend_diag :
          Tendsto (fun k ↦ klDiagPartialSum klSineBasis klBridgeEigenval k x) atTop
            (𝓝 (brownianBridgeCovKernel (x, x))) := by
        simpa only [klKernelPartialSum_diag] using tendsto_klKernelPartialSum_klSineBasis (x, x)
      have hmono_lim := ge_of_tendsto htend_diag (eventually_atTop.mpr ⟨m, fun k hmk ↦
        klDiagPartialSum_mono klSineBasis (fun j ↦ (klBridgeEigenval_pos j).le) x hmk⟩)
      have hn_dist := hN n hn x
      rw [Real.dist_eq] at hn_dist
      linarith [le_abs_self (brownianBridgeCovKernel (x, x) -
        klDiagPartialSum klSineBasis klBridgeEigenval n x)]
    have hsq_le :
        (∑ j ∈ Finset.Ioc n m,
            klBridgeEigenval j * (klSineBasis j p.1 * klSineBasis j p.2)) ^ 2 ≤
          (ε / 2) ^ 2 := by
      rw [hrewrite]
      refine hcs.trans ?_
      rw [sq]
      exact mul_le_mul (hdiag_bound p.1) (hdiag_bound p.2)
        (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (half_pos hε).le
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (half_pos hε).le)
  have htend_abs :
      Tendsto (fun m ↦ |klKernelPartialSum klSineBasis klBridgeEigenval m p -
          klKernelPartialSum klSineBasis klBridgeEigenval n p|) atTop
        (𝓝 |brownianBridgeCovKernel p - klKernelPartialSum klSineBasis klBridgeEigenval n p|) :=
    ((tendsto_klKernelPartialSum_klSineBasis p).sub tendsto_const_nhds).abs
  rw [Real.dist_eq]
  exact (le_of_tendsto htend_abs (eventually_atTop.mpr ⟨n, hcauchy⟩)).trans_lt (half_lt_self hε)

/-- The Karhunen–Loève partial sums of `klSineBasis` and `klBridgeEigenval` converge in
`L²(klUnitIntervalDomain × klUnitIntervalDomain)` to `brownianBridgeCovKernel`. -/
theorem tendsto_toCompactProdL2_klSineBasis_brownianBridgeCovKernel :
    Tendsto
      (fun n ↦ toCompactProdL2 isCompact_klUnitIntervalDomain
        (klKernelPartialSum klSineBasis klBridgeEigenval n))
      atTop (𝓝 (toCompactProdL2 isCompact_klUnitIntervalDomain brownianBridgeCovKernel)) :=
  tendsto_toCompactProdL2_of_tendstoUniformly isCompact_klUnitIntervalDomain
    tendstoUniformly_klSineBasis_brownianBridgeCovKernel

/-- `brownianBridgeCovKernel` is a covariance kernel on `klUnitIntervalDomain`. -/
theorem isCovarianceKernel_brownianBridgeCovKernel :
    ProbabilityTheory.IsCovarianceKernel (Function.curry brownianBridgeCovKernel) :=
  isCovarianceKernel_of_tendstoUniformly_klKernelPartialSum
    (fun j ↦ (klBridgeEigenval_pos j).le) tendstoUniformly_klSineBasis_brownianBridgeCovKernel

/-- The diagonal partial sums `klDiagPartialSum klSineBasis klBridgeEigenval` are equicontinuous
on `klUnitIntervalDomain`. -/
theorem equicontinuous_klSineBasis_klBridgeEigenval :
    Equicontinuous (fun n x ↦ klDiagPartialSum klSineBasis klBridgeEigenval n x) :=
  (equicontinuous_klDiagPartialSum_of_tendstoUniformly isCompact_klUnitIntervalDomain
    tendstoUniformly_klSineBasis_brownianBridgeCovKernel).2

/-- Unconditional non-degenerate joint-hypothesis witness for the repaired continuous
Karhunen–Loève basis characterization on `klUnitIntervalDomain = [0, 1]`, instantiated by the
Dirichlet sine basis `klSineBasis`, Brownian bridge eigenvalues `klBridgeEigenval`, and nontrivial
continuous covariance kernel `brownianBridgeCovKernel` (with variance `1 / 4` at the midpoint
`1 / 2`). -/
theorem witness_repaired_klBasis_nonvacuous :
    0 < (1 : ℕ) ∧
    klUnitIntervalDomain.Nonempty ∧
    IsCompact klUnitIntervalDomain ∧
    (∀ U : Set klUnitIntervalDomain, IsClopen U → U.Nonempty →
      (Measure.comap (Subtype.val : klUnitIntervalDomain → EuclideanSpace ℝ (Fin 1)) volume)
        U ≠ 0) ∧
    (Measure.comap (Subtype.val : klUnitIntervalDomain → EuclideanSpace ℝ (Fin 1))
      volume).IsOpenPosMeasure ∧
    klUnitIntervalDomain ⊆ closure (interior klUnitIntervalDomain) ∧
    IsPreconnected klUnitIntervalDomain ∧
    Orthonormal ℝ (fun n ↦ toCompactDomainL2 isCompact_klUnitIntervalDomain (klSineBasis n)) ∧
    (∀ n, 0 < klBridgeEigenval n) ∧
    Summable klBridgeEigenval ∧
    Memℓp klBridgeEigenval 1 ∧
    Equicontinuous (fun n x ↦ klDiagPartialSum klSineBasis klBridgeEigenval n x) ∧
    ProbabilityTheory.IsCovarianceKernel (Function.curry brownianBridgeCovKernel) ∧
    TendstoUniformly (fun n p ↦ klKernelPartialSum klSineBasis klBridgeEigenval n p)
      brownianBridgeCovKernel atTop ∧
    ∃ x : klUnitIntervalDomain, brownianBridgeCovKernel (x, x) = 1 / 4 := by
  let _ := isOpenPosMeasure_klUnitIntervalDomain
  have hD_ne : klUnitIntervalDomain.Nonempty :=
    ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ 0), (mem_klUnitIntervalDomain _).mpr ⟨le_rfl, zero_le_one⟩⟩
  refine ⟨Nat.one_pos, hD_ne, isCompact_klUnitIntervalDomain,
    fun U hU hUne ↦ hU.isOpen.measure_ne_zero _ hUne,
    isOpenPosMeasure_klUnitIntervalDomain,
    subset_closure_interior_klUnitIntervalDomain, isPreconnected_klUnitIntervalDomain,
    orthonormal_klSineBasis, klBridgeEigenval_pos, summable_klBridgeEigenval,
    memℓp_one_klBridgeEigenval, equicontinuous_klSineBasis_klBridgeEigenval,
    isCovarianceKernel_brownianBridgeCovKernel,
    tendstoUniformly_klSineBasis_brownianBridgeCovKernel, ?_⟩
  refine ⟨⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ)),
    (mem_klUnitIntervalDomain _).mpr ⟨by norm_num, by norm_num⟩⟩, ?_⟩
  rw [brownianBridgeCovKernel_apply]
  change min (1 / 2 : ℝ) (1 / 2) - (1 / 2) * (1 / 2) = 1 / 4
  norm_num

/-- Companion unconditional non-degenerate joint-hypothesis witness for the continuous
Karhunen–Loève basis characterization on `klUnitIntervalDomain = [0, 1]`, witnessing
`witness_repaired_klBasis_nonvacuous` together with `HilbertBasis` completeness
(`hilbertBasis_klSineBasis`) and `L²(klUnitIntervalDomain × klUnitIntervalDomain)` kernel
convergence (`tendsto_toCompactProdL2_klSineBasis_brownianBridgeCovKernel`). -/
theorem witness_hilbertBasis_klBasis_nonvacuous :
    0 < (1 : ℕ) ∧
    klUnitIntervalDomain.Nonempty ∧
    IsCompact klUnitIntervalDomain ∧
    (∀ U : Set klUnitIntervalDomain, IsClopen U → U.Nonempty →
      (Measure.comap (Subtype.val : klUnitIntervalDomain → EuclideanSpace ℝ (Fin 1)) volume)
        U ≠ 0) ∧
    (Measure.comap (Subtype.val : klUnitIntervalDomain → EuclideanSpace ℝ (Fin 1))
      volume).IsOpenPosMeasure ∧
    klUnitIntervalDomain ⊆ closure (interior klUnitIntervalDomain) ∧
    IsPreconnected klUnitIntervalDomain ∧
    Orthonormal ℝ (fun n ↦ toCompactDomainL2 isCompact_klUnitIntervalDomain (klSineBasis n)) ∧
    (∃ b : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (Measure.comap
        (Subtype.val : klUnitIntervalDomain → EuclideanSpace ℝ (Fin 1)) volume)),
      ∀ n, b n =
        toCompactDomainL2 isCompact_klUnitIntervalDomain (klSineBasis n)) ∧
    (∀ n, 0 < klBridgeEigenval n) ∧
    Summable klBridgeEigenval ∧
    Memℓp klBridgeEigenval 1 ∧
    Equicontinuous (fun n x ↦ klDiagPartialSum klSineBasis klBridgeEigenval n x) ∧
    ProbabilityTheory.IsCovarianceKernel (Function.curry brownianBridgeCovKernel) ∧
    TendstoUniformly (fun n p ↦ klKernelPartialSum klSineBasis klBridgeEigenval n p)
      brownianBridgeCovKernel atTop ∧
    Tendsto
      (fun n ↦ toCompactProdL2 isCompact_klUnitIntervalDomain
        (klKernelPartialSum klSineBasis klBridgeEigenval n))
      atTop (𝓝 (toCompactProdL2 isCompact_klUnitIntervalDomain brownianBridgeCovKernel)) ∧
    ∃ x : klUnitIntervalDomain, brownianBridgeCovKernel (x, x) = 1 / 4 := by
  obtain ⟨hd, hne, hcomp, hclopen, hopen, hreg, hconn, horth, hpos, hsum, hl1, heq, hcov, hunif,
    hx⟩ := witness_repaired_klBasis_nonvacuous
  exact ⟨hd, hne, hcomp, hclopen, hopen, hreg, hconn, horth, hilbertBasis_klSineBasis, hpos, hsum,
    hl1, heq, hcov, hunif, tendsto_toCompactProdL2_klSineBasis_brownianBridgeCovKernel, hx⟩

end UnitIntervalPositiveWitness

/-! ### 2. Negative disjoint narrowing sine-arch witness on `[0, 1]` -/

section UnitIntervalNegativeWitness

/-- Disjoint narrowing sine-arch basis on `klUnitIntervalDomain` supported on
`[(2⁻¹) ^ (n + 2), (2⁻¹) ^ (n + 2) + (4⁻¹) ^ (n + 2)]`. -/
def klSpikeBasis (n : ℕ) : C(klUnitIntervalDomain, ℝ) :=
  ⟨fun x ↦
    Real.sqrt (2 / (4⁻¹ : ℝ) ^ (n + 2)) *
      Real.sin
        (Real.pi * max 0 (min ((4⁻¹ : ℝ) ^ (n + 2)) (x.1 0 - (2⁻¹ : ℝ) ^ (n + 2))) /
          (4⁻¹ : ℝ) ^ (n + 2)),
    continuous_const.mul (Real.continuous_sin.comp
      ((continuous_const.mul (continuous_const.max (continuous_const.min
        (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtype_val).sub
          continuous_const)))).div_const _))⟩

/-- Definitional expansion of `klSpikeBasis`. -/
theorem klSpikeBasis_def (n : ℕ) :
    (klSpikeBasis n : klUnitIntervalDomain → ℝ) =
      fun x ↦
        Real.sqrt (2 / (4⁻¹ : ℝ) ^ (n + 2)) *
          Real.sin
            (Real.pi * max 0 (min ((4⁻¹ : ℝ) ^ (n + 2)) (x.1 0 - (2⁻¹ : ℝ) ^ (n + 2))) /
              (4⁻¹ : ℝ) ^ (n + 2)) := by rfl

/-- Pointwise evaluation of `klSpikeBasis n` at `x : klUnitIntervalDomain`. -/
@[simp, grind =]
theorem klSpikeBasis_apply (n : ℕ) (x : klUnitIntervalDomain) :
    klSpikeBasis n x =
      Real.sqrt (2 / (4⁻¹ : ℝ) ^ (n + 2)) *
        Real.sin
          (Real.pi * max 0 (min ((4⁻¹ : ℝ) ^ (n + 2)) (x.1 0 - (2⁻¹ : ℝ) ^ (n + 2))) /
            (4⁻¹ : ℝ) ^ (n + 2)) := by rfl

private def spikeArchFun (n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (2 / (4⁻¹ : ℝ) ^ (n + 2)) *
    Real.sin
      (Real.pi * max 0 (min ((4⁻¹ : ℝ) ^ (n + 2)) (t - (2⁻¹ : ℝ) ^ (n + 2))) /
        (4⁻¹ : ℝ) ^ (n + 2))

private lemma spikeArchFun_eq_zero_of_le (n : ℕ) {t : ℝ} (ht : t ≤ (2⁻¹ : ℝ) ^ (n + 2)) :
    spikeArchFun n t = 0 := by
  dsimp only [spikeArchFun]
  rw [max_eq_left (min_le_of_right_le (sub_nonpos.mpr ht)), mul_zero, zero_div, Real.sin_zero,
    mul_zero]

private lemma spikeArchFun_eq_zero_of_ge (n : ℕ) {t : ℝ}
    (ht : (2⁻¹ : ℝ) ^ (n + 2) + (4⁻¹ : ℝ) ^ (n + 2) ≤ t) :
    spikeArchFun n t = 0 := by
  dsimp only [spikeArchFun]
  have hL_pos : (0 : ℝ) < (4⁻¹ : ℝ) ^ (n + 2) := by positivity
  rw [min_eq_left (by linarith), max_eq_right hL_pos.le, mul_div_cancel_right₀ _ hL_pos.ne',
    Real.sin_pi, mul_zero]

private lemma spikeArchFun_eq_on (n : ℕ) {t : ℝ} (ht1 : (2⁻¹ : ℝ) ^ (n + 2) ≤ t)
    (ht2 : t ≤ (2⁻¹ : ℝ) ^ (n + 2) + (4⁻¹ : ℝ) ^ (n + 2)) :
    spikeArchFun n t =
      Real.sqrt (2 / (4⁻¹ : ℝ) ^ (n + 2)) *
        Real.sin (Real.pi * (t - (2⁻¹ : ℝ) ^ (n + 2)) / (4⁻¹ : ℝ) ^ (n + 2)) := by
  dsimp only [spikeArchFun]
  rw [min_eq_right (by linarith), max_eq_right (sub_nonneg.mpr ht1)]

private lemma spikeArch_disjoint_lt {n m : ℕ} (hnm : n < m) :
    (2⁻¹ : ℝ) ^ (m + 2) + (4⁻¹ : ℝ) ^ (m + 2) < (2⁻¹ : ℝ) ^ (n + 2) := by
  have h4 : (4⁻¹ : ℝ) ^ (m + 2) = (2⁻¹ : ℝ) ^ (2 * (m + 2)) := by
    rw [show (4⁻¹ : ℝ) = (2⁻¹ : ℝ) ^ 2 by norm_num, ← pow_mul]
  have hlt1 : (4⁻¹ : ℝ) ^ (m + 2) < (2⁻¹ : ℝ) ^ (m + 2) := by
    rw [h4]; exact pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (by omega)
  have hle2 : (2⁻¹ : ℝ) ^ (m + 1) ≤ (2⁻¹ : ℝ) ^ (n + 2) :=
    (pow_le_pow_iff_right_of_lt_one₀ (by positivity) (by norm_num)).mpr (by omega)
  have h2mul : (2⁻¹ : ℝ) ^ (m + 2) + (2⁻¹ : ℝ) ^ (m + 2) = (2⁻¹ : ℝ) ^ (m + 1) := by
    rw [pow_succ']; ring
  linarith

private lemma spikeArch_subset_Icc (n : ℕ) :
    0 ≤ (2⁻¹ : ℝ) ^ (n + 2) ∧ (2⁻¹ : ℝ) ^ (n + 2) + (4⁻¹ : ℝ) ^ (n + 2) ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  have ha : (2⁻¹ : ℝ) ^ (n + 2) ≤ (2⁻¹ : ℝ) ^ 2 :=
    (pow_le_pow_iff_right_of_lt_one₀ (by positivity) (by norm_num)).mpr (by omega)
  have hL : (4⁻¹ : ℝ) ^ (n + 2) ≤ (4⁻¹ : ℝ) ^ 2 :=
    (pow_le_pow_iff_right_of_lt_one₀ (by positivity) (by norm_num)).mpr (by omega)
  linarith [show (2⁻¹ : ℝ) ^ 2 + (4⁻¹ : ℝ) ^ 2 ≤ 1 by norm_num]

/-- `klSpikeBasis` is an orthonormal sequence in `L²(klUnitIntervalDomain)`. -/
theorem orthonormal_klSpikeBasis :
    Orthonormal ℝ (fun n ↦ toCompactDomainL2 isCompact_klUnitIntervalDomain (klSpikeBasis n)) := by
  rw [orthonormal_toCompactDomainL2_iff isCompact_klUnitIntervalDomain]
  have hpre : klUnitIntervalDomain = euclidFinOneMeasurableEquiv ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_preimage, euclidFinOneMeasurableEquiv_apply]
    exact mem_klUnitIntervalDomain x
  have hrew (k : ℕ) (x : klUnitIntervalDomain) : klSpikeBasis k x = spikeArchFun k (x.1 0) := rfl
  refine ⟨fun n ↦ ?_, fun n m hnm ↦ ?_⟩
  · simp_rw [hrew]
    rw [integral_subtype_coord_eq_interval isCompact_klUnitIntervalDomain hpre
      (Measure.restrict_congr_set Ioc_ae_eq_Icc.symm) (fun t ↦ (spikeArchFun n t) ^ 2)]
    set a : ℝ := (2⁻¹ : ℝ) ^ (n + 2)
    set L : ℝ := (4⁻¹ : ℝ) ^ (n + 2)
    have ha0 : 0 ≤ a := (spikeArch_subset_Icc n).1
    have hL_pos : 0 < L := by positivity
    have hb1 : a + L ≤ 1 := (spikeArch_subset_Icc n).2
    have hcont : Continuous (fun t : ℝ ↦ (spikeArchFun n t) ^ 2) := by
      dsimp only [spikeArchFun]; fun_prop
    have hint0a : IntervalIntegrable (fun t : ℝ ↦ (spikeArchFun n t) ^ 2) volume 0 a :=
      hcont.intervalIntegrable _ _
    have hintab : IntervalIntegrable (fun t : ℝ ↦ (spikeArchFun n t) ^ 2) volume a (a + L) :=
      hcont.intervalIntegrable _ _
    have hintb1 : IntervalIntegrable (fun t : ℝ ↦ (spikeArchFun n t) ^ 2) volume (a + L) 1 :=
      hcont.intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint0a.trans hintab) hintb1,
      ← intervalIntegral.integral_add_adjacent_intervals hint0a hintab]
    have hleft : ∫ t in (0 : ℝ)..a, (spikeArchFun n t) ^ 2 = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
        intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le ha0] at ht; rw [spikeArchFun_eq_zero_of_le n ht.2, zero_pow two_ne_zero]
    have hright : ∫ t in (a + L)..1, (spikeArchFun n t) ^ 2 = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
        intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le hb1] at ht; rw [spikeArchFun_eq_zero_of_ge n ht.1, zero_pow two_ne_zero]
    have hmid : ∫ t in a..(a + L), (spikeArchFun n t) ^ 2 = 1 := by
      have hcongr : ∫ t in a..(a + L), (spikeArchFun n t) ^ 2 =
          ∫ t in a..(a + L), (2 / L) * Real.sin (Real.pi * (t - a) / L) ^ 2 :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le (by linarith : a ≤ a + L)] at ht
          rw [spikeArchFun_eq_on n ht.1 ht.2, mul_pow, Real.sq_sqrt (by positivity)]
      rw [hcongr, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right
          (fun u : ℝ ↦ Real.sin (Real.pi * u / L) ^ 2) a, sub_self, add_sub_cancel_left]
      rw [show (fun u : ℝ ↦ Real.sin (Real.pi * u / L) ^ 2) =
          fun u : ℝ ↦ Real.sin ((((0 : ℕ) : ℝ) + 1) * Real.pi * u / L) ^ 2 by ext u; simp,
        ProbabilityTheory.integral_sin_klMode_sq hL_pos.ne' 0]
      field_simp [hL_pos.ne']
    rw [hleft, hright, hmid, zero_add, add_zero]
  · simp_rw [hrew]
    rw [integral_subtype_coord_eq_interval isCompact_klUnitIntervalDomain hpre
      (Measure.restrict_congr_set Ioc_ae_eq_Icc.symm) (fun t ↦ spikeArchFun n t * spikeArchFun m t)]
    have hzero : ∀ t : ℝ, spikeArchFun n t * spikeArchFun m t = 0 := fun t ↦ by
      rcases Nat.lt_or_gt_of_ne hnm with hlt | hgt
      · by_cases ht : t ≤ (2⁻¹ : ℝ) ^ (n + 2)
        · rw [spikeArchFun_eq_zero_of_le n ht, zero_mul]
        · rw [spikeArchFun_eq_zero_of_ge m ((spikeArch_disjoint_lt hlt).trans (not_le.mp ht)).le,
            mul_zero]
      · by_cases ht : t ≤ (2⁻¹ : ℝ) ^ (m + 2)
        · rw [spikeArchFun_eq_zero_of_le m ht, mul_zero]
        · rw [spikeArchFun_eq_zero_of_ge n ((spikeArch_disjoint_lt hgt).trans (not_le.mp ht)).le,
            zero_mul]
    simp_rw [hzero, intervalIntegral.integral_zero]

/-- The diagonal partial sums `klDiagPartialSum klSpikeBasis klCounterexampleEigenval` are not
equicontinuous at `0` on `klUnitIntervalDomain`. -/
theorem not_equicontinuous_klSpikeBasis :
    ¬ Equicontinuous
        (fun n x ↦ klDiagPartialSum klSpikeBasis klCounterexampleEigenval n x) := by
  intro heq
  let x₀ : klUnitIntervalDomain :=
    ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ 0), (mem_klUnitIntervalDomain _).mpr ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.equicontinuousAt_iff.mp (heq x₀) 1 one_pos
  have htend0 : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨n, hn_ge⟩ := eventually_atTop.mp (htend0 (Iio_mem_nhds hδ_pos))
  have hn_lt : (2⁻¹ : ℝ) ^ (n + 1) < δ := hn_ge n le_rfl
  set a : ℝ := (2⁻¹ : ℝ) ^ (n + 2)
  set L : ℝ := (4⁻¹ : ℝ) ^ (n + 2)
  set m_n : ℝ := a + L / 2
  have hm_nonneg : 0 ≤ m_n := by positivity
  have hm_le_one : m_n ≤ 1 := by
    have hsub := (spikeArch_subset_Icc n).2
    have hL_nonneg : 0 ≤ (4⁻¹ : ℝ) ^ (n + 2) := by positivity
    dsimp only [m_n, a, L] at hsub ⊢; linarith
  let x_n : klUnitIntervalDomain :=
    ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ m_n), (mem_klUnitIntervalDomain _).mpr ⟨hm_nonneg, hm_le_one⟩⟩
  have hdist_lt : dist x_n x₀ < δ := by
    change dist x_n.1 x₀.1 < δ
    rw [dist_euclidFinOne]
    have hx₀_0 : x₀.1 0 = 0 := rfl
    have hxn_0 : x_n.1 0 = m_n := rfl
    rw [hx₀_0, hxn_0, sub_zero, abs_of_nonneg hm_nonneg]
    have hL_lt_a : L < a := by
      dsimp only [a, L]; rw [show (4⁻¹ : ℝ) = (2⁻¹ : ℝ) ^ 2 by norm_num, ← pow_mul]
      exact pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (by omega)
    have h2a : a + a = (2⁻¹ : ℝ) ^ (n + 1) := by dsimp only [a]; rw [pow_succ']; ring
    have hL_nonneg : 0 ≤ L := by positivity
    dsimp only [m_n]; linarith
  have hv_x₀ : klDiagPartialSum klSpikeBasis klCounterexampleEigenval n x₀ = 0 := by
    rw [klDiagPartialSum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [klSpikeBasis_apply]; change klCounterexampleEigenval j * (spikeArchFun j (x₀.1 0)) ^ 2 = 0
    have hx₀_0 : x₀.1 0 = 0 := rfl
    rw [hx₀_0, spikeArchFun_eq_zero_of_le j (by positivity), zero_pow two_ne_zero, mul_zero]
  have hv_xn : 16 ≤ klDiagPartialSum klSpikeBasis klCounterexampleEigenval n x_n := by
    rw [klDiagPartialSum_apply]
    have hterm_le := Finset.single_le_sum
      (f := fun j ↦ klCounterexampleEigenval j * (klSpikeBasis j x_n) ^ 2)
      (fun j _ ↦ mul_nonneg (klCounterexampleEigenval_pos j).le (sq_nonneg _))
      (Finset.mem_Iic.mpr (le_refl n))
    have hspike_val : klSpikeBasis n x_n = Real.sqrt (2 / L) := by
      rw [klSpikeBasis_apply]; change spikeArchFun n (x_n.1 0) = Real.sqrt (2 / L)
      have hxn_0 : x_n.1 0 = m_n := rfl
      have hL_nonneg : 0 ≤ (4⁻¹ : ℝ) ^ (n + 2) := by positivity
      rw [hxn_0, spikeArchFun_eq_on n (by dsimp only [m_n, a, L]; linarith)
        (by dsimp only [m_n, a, L]; linarith)]
      have hL_ne : L ≠ 0 := by positivity
      have harg : Real.pi * (m_n - a) / L = Real.pi / 2 := by
        dsimp only [m_n]; field_simp [hL_ne]; ring
      rw [harg, Real.sin_pi_div_two, mul_one]
    have hterm_val : klCounterexampleEigenval n * (klSpikeBasis n x_n) ^ 2 = 16 * (2 : ℝ) ^ n := by
      rw [hspike_val, Real.sq_sqrt (by positivity), klCounterexampleEigenval_apply]
      dsimp only [L]; simp_rw [inv_pow, div_inv_eq_mul]
      rw [show (4 : ℝ) ^ (n + 2) = (2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ (n + 2) by
        rw [← mul_pow]; norm_num]
      calc (2 ^ (n + 1))⁻¹ * (2 * ((2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ (n + 2)))
          = ((2 ^ (n + 1))⁻¹ * (2 : ℝ) ^ (n + 1)) * (2 * 2 * (2 : ℝ) ^ (n + 2)) := by
              rw [pow_succ' (2 : ℝ) (n + 1)]; ring
        _ = 1 * (2 * 2 * (2 : ℝ) ^ (n + 2)) := by rw [inv_mul_cancel₀ (by positivity)]
        _ = 16 * (2 : ℝ) ^ n := by rw [pow_add]; norm_num; ring
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    linarith
  have hdist_val := hδ x_n hdist_lt n
  rw [Real.dist_eq, hv_x₀, zero_sub, abs_neg, abs_of_nonneg (by linarith)] at hdist_val
  linarith

/-- The kernel partial sums associated with `klSpikeBasis` and `klCounterexampleEigenval` do not
converge uniformly to any continuous kernel on `klUnitIntervalDomain × klUnitIntervalDomain`. -/
theorem not_exists_tendstoUniformly_klSpikeBasis :
    ¬ ∃ K : C(klUnitIntervalDomain × klUnitIntervalDomain, ℝ),
      TendstoUniformly (fun n p ↦ klKernelPartialSum klSpikeBasis klCounterexampleEigenval n p)
        K atTop := by
  rintro ⟨K, hK⟩
  exact not_equicontinuous_klSpikeBasis
    (equicontinuous_klDiagPartialSum_of_tendstoUniformly isCompact_klUnitIntervalDomain hK).2

end UnitIntervalNegativeWitness

end Papers.arxiv_2208_14779
