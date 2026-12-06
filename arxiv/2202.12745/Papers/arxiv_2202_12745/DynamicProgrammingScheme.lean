module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingtang Ma, Zhengyang Lu, Zhenyu Cui,
   "Delta family approach for the stochastic control problems of utility maximization",
   arXiv:2202.12745 (v1), https://arxiv.org/abs/2202.12745. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.EuclideanTaylor
public import Papers.arxiv_2202_12745.DensityExpansion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.EuclideanDiffusionIto
import TauCeti.Analysis.Calculus.Gradient

/-!
# Delta Family Dynamic Programming Scheme

This module formalizes Section 2.2 of Ma, Lu, and Cui (`arXiv:2202.12745v1`), developing the
delta family backward dynamic programming algorithm for one-dimensional and multi-dimensional
stochastic optimal control problems.

## Main declarations

- `Papers.arxiv_2202_12745.projCoeff`, `Papers.arxiv_2202_12745.dynkin_expectation_expansion`,
  `Papers.arxiv_2202_12745.itoProcess_dynkin_formula`, and
  `Papers.arxiv_2202_12745.itoProcess_dynkin_expectation_expansion`: Basis projection coefficients
  and both the abstract Dynkin expectation expansion and its derivation directly from a
  1D continuous Brownian Itô process (`ProbabilityTheory.IsItoProcess`) via the $C^2$ Itô formula
  (`itoProcess_dynkin_formula`, with multi-dimensional Euclidean diffusion counterparts
  `multiItoProcess_dynkin_formula` and `multiItoProcess_dynkin_expectation_expansion`).
- `Papers.arxiv_2202_12745.firstOrder_timeStep_error_bound` and
  `Papers.arxiv_2202_12745.firstOrder_truncatedSeries_error_bound`: Local $O(h^2)$ time-stepping
  approximation error bounds replacing time-integrated generator expectations with endpoint
  generator evaluations.
- `Papers.arxiv_2202_12745.timeGridStep`, `Papers.arxiv_2202_12745.timeGridPoint`,
  `Papers.arxiv_2202_12745.oneDimGalerkinStep`,
  `Papers.arxiv_2202_12745.oneDimTerminalCoeffs`,
  `Papers.arxiv_2202_12745.oneDimBackwardCoeffs`, and
  `Papers.arxiv_2202_12745.oneDimApproxValue`: One-dimensional delta family backward recursion
  (Algorithm 1), together with $L^2(\mu)$-orthonormal coefficient recovery
  (`oneDimApproxValue_orthonormal_coeff`) and finite-rank Parseval identity
  (`oneDimApproxValue_l2_parseval`).
- `Papers.arxiv_2202_12745.MultiIndex`, `Papers.arxiv_2202_12745.multiDimGalerkinStep`,
  `Papers.arxiv_2202_12745.multiDimTerminalCoeffs`,
  `Papers.arxiv_2202_12745.multiDimBackwardCoeffs`, and
  `Papers.arxiv_2202_12745.multiDimApproxValue`: Multi-dimensional tensor-product delta family
  backward recursion (Algorithm 2), with product-measure orthonormal coefficient recovery
  (`multiDimApproxValue_orthonormal_coeff`) and Parseval identity
  (`multiDimApproxValue_l2_parseval`).

## Source correspondence

- `Cui-Ma-HJB-ver8.1.tex`, Section 2.2, Equations (2.6)–(2.25):
  Equations (2.7), (2.9), (2.10), (2.13), (2.15), Algorithm 1 (Equations (2.16)–(2.17)), and
  Algorithm 2 (Equations (2.24)–(2.25)).
-/

public section

namespace Papers.arxiv_2202_12745

open MeasureTheory
open scoped ENNReal InnerProductSpace

section DynkinExpectationExpansion

/-- Projection coefficient `∫ y, V y * g y ∂μ` of a value function `V` against a basis function
`g` with respect to the reference measure `μ`. -/
@[expose] noncomputable def projCoeff {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (V : E → ℝ) (g : E → ℝ) : ℝ :=
  ∫ y, V y * g y ∂μ

@[simp]
theorem projCoeff_apply {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (V : E → ℝ) (g : E → ℝ) :
    projCoeff μ V g = ∫ y, V y * g y ∂μ := rfl

/-- Dynkin generator expectation expansion: combining the delta family series expansion of
`𝔼[V(X_{t+h})]` with Dynkin's identity `𝔼_x[g_k(X_{t+h})] = g_k(x) + ∫_t^{t+h} 𝔼_x[L g_k(X_u)] du`
expresses the one-step conditional expectation in terms of basis projection coefficients and
time-integrated generator expectations. -/
theorem dynkin_expectation_expansion {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (ℙ : Measure Ω) [IsFiniteMeasure ℙ] (μ : Measure E)
    (X_next : Ω → E) [HasPDF X_next ℙ μ]
    {g : ι → E → ℝ} {b : HilbertBasis ι ℝ (Lp ℝ 2 μ)} (hb : IsL2Basis μ g b)
    {V : E → ℝ} (hV : MemLp V 2 μ)
    (hf : MemLp (fun y ↦ (pdf X_next ℙ μ y).toReal) 2 μ)
    (x : E) (t h : ℝ) (genExpectation : ι → ℝ → ℝ)
    (hdynkin : ∀ k : ι,
      ∫ ω, g k (X_next ω) ∂ℙ = g k x + ∫ u in t..(t + h), genExpectation k u) :
    ∫ ω, V (X_next ω) ∂ℙ =
      ∑' k, projCoeff μ V (g k) * (g k x + ∫ u in t..(t + h), genExpectation k u) := by
  rw [expectation_eq_tsum_basis ℙ μ X_next hb hV hf]
  congr 1
  ext k
  rw [projCoeff_apply, hdynkin k]

/-- Multi-dimensional Dynkin generator expectation expansion on a finite product space
`∀ i : Fin d, E i`, specialized to tensor-product basis functions `tensorBasisFun g`. -/
theorem multi_dynkin_expectation_expansion {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsFiniteMeasure ℙ] {d : ℕ} {E : Fin d → Type*} {ι : Fin d → Type*}
    [∀ i, MeasurableSpace (E i)] (μ : ∀ i : Fin d, Measure (E i))
    (X_next : Ω → (∀ i : Fin d, E i)) [HasPDF X_next ℙ (Measure.pi μ)]
    {g : ∀ i : Fin d, ι i → E i → ℝ}
    {b : HilbertBasis (∀ i : Fin d, ι i) ℝ (Lp ℝ 2 (Measure.pi μ))}
    (hb : IsL2Basis (Measure.pi μ) (tensorBasisFun g) b)
    {V : (∀ i : Fin d, E i) → ℝ} (hV : MemLp V 2 (Measure.pi μ))
    (hf : MemLp (fun y ↦ (pdf X_next ℙ (Measure.pi μ) y).toReal) 2 (Measure.pi μ))
    (x : ∀ i : Fin d, E i) (t h : ℝ) (genExpectation : (∀ i : Fin d, ι i) → ℝ → ℝ)
    (hdynkin : ∀ k : ∀ i : Fin d, ι i,
      ∫ ω, tensorBasisFun g k (X_next ω) ∂ℙ =
        tensorBasisFun g k x + ∫ u in t..(t + h), genExpectation k u) :
    ∫ ω, V (X_next ω) ∂ℙ =
      ∑' k : ∀ i : Fin d, ι i,
        projCoeff (Measure.pi μ) V (tensorBasisFun g k) *
          (tensorBasisFun g k x + ∫ u in t..(t + h), genExpectation k u) :=
  dynkin_expectation_expansion ℙ (Measure.pi μ) X_next hb hV hf x t h genExpectation hdynkin

open ProbabilityTheory TauCeti TauCeti.Probability
open scoped Gradient NNReal

private lemma map_coe_nnvolume_Ioc (u v : ℝ≥0) :
    (TauCeti.nnvolume.restrict (Set.Ioc u v)).map (fun s : ℝ≥0 ↦ (s : ℝ)) =
      volume.restrict (Set.Ioc (u : ℝ) v) := by
  have hpre : ((fun s : ℝ≥0 ↦ (s : ℝ)) ⁻¹' Set.Ioc (u : ℝ) v) = Set.Ioc u v := by
    ext s
    simp only [Set.mem_preimage, Set.mem_Ioc, NNReal.coe_lt_coe, NNReal.coe_le_coe]
  rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
    TauCeti.map_coe_nnvolume,
    Measure.restrict_restrict_of_subset fun _ (hx : _ ∈ Set.Ioc (u : ℝ) v) ↦
      le_trans u.coe_nonneg hx.1.le]

private lemma integral_nnvolume_Ioc_eq_intervalIntegral {t h : ℝ≥0} (f : ℝ≥0 → ℝ) :
    ∫ s in Set.Ioc t (t + h), f s ∂TauCeti.nnvolume =
      ∫ u in (t : ℝ)..((t : ℝ) + (h : ℝ)), f u.toNNReal := by
  have hmap := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := TauCeti.nnvolume.restrict (Set.Ioc t (t + h))) (g := fun x : ℝ ↦ f x.toNNReal)
  rw [map_coe_nnvolume_Ioc] at hmap
  have hcoe : ((t + h : ℝ≥0) : ℝ) = (t : ℝ) + (h : ℝ) := NNReal.coe_add t h
  have hle : (t : ℝ) ≤ (t : ℝ) + (h : ℝ) := le_add_of_nonneg_right h.coe_nonneg
  rw [intervalIntegral.integral_of_le hle, ← hcoe, hmap]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by simp [Real.toNNReal_coe])

/-- **One-dimensional Dynkin formula derived from a continuous Brownian Itô process**:
given `hX : IsItoProcess ℱ W P X μ σ` with `X t = x` `P`-almost surely, and any `C²` test function
`g : ℝ → ℝ` whose martingale integrand `g'(X) σ` is `BrownianIntegrable` and whose generator drift
`Lg(s, ω) = g'(X_s) μ_s + ½ g''(X_s) σ_s²` is product-integrable on `(t, t + h] × Ω`, Itô's
formula (`IsItoProcess.comp_contDiff`), martingale zero-expectation, and Fubini's theorem imply
`𝔼[g(X_{t+h})] = g(x) + ∫_t^{t+h} 𝔼[Lg(X_u)] du`. -/
theorem itoProcess_dynkin_formula {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X μ σ : ℝ≥0 → Ω → ℝ} (hX : IsItoProcess ℱ W P X μ σ)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (x : ℝ) (t h : ℝ≥0)
    (hXt : (fun ω ↦ X t ω) =ᵐ[P] fun _ ↦ x)
    (hdiff : BrownianIntegrable ℱ P (fun s ω ↦ deriv g (X s ω) * σ s ω))
    (hLg : Integrable (Function.uncurry fun s ω ↦
      deriv g (X s ω) * μ s ω + (1 / 2) * deriv (deriv g) (X s ω) * (σ s ω) ^ 2)
      ((TauCeti.nnvolume.restrict (Set.Ioc t (t + h))).prod P)) :
    ∫ ω, g (X (t + h) ω) ∂P =
      g x + ∫ u in (t : ℝ)..((t : ℝ) + (h : ℝ)),
        (∫ ω, deriv g (X u.toNNReal ω) * μ u.toNNReal ω +
          (1 / 2) * deriv (deriv g) (X u.toNNReal ω) * (σ u.toNNReal ω) ^ 2 ∂P) := by
  let Lg : ℝ≥0 → Ω → ℝ := fun s ω ↦
    deriv g (X s ω) * μ s ω + (1 / 2) * deriv (deriv g) (X s ω) * (σ s ω) ^ 2
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv g (X s ω) * σ s ω
  have hG := hX.comp_contDiff hg
  have hloc_eq := hX.isFilteredPreBrownian.localItoIntegral_eq_itoIntegral_indist
    hX.ae_continuous_W hdiff
  have hae : (fun ω ↦ g (X (t + h) ω)) =ᵐ[P] fun ω ↦
      g x + (∫ s in Set.Ioc t (t + h), Lg s ω ∂TauCeti.nnvolume) +
        (hX.isFilteredPreBrownian.itoIntegral H (t + h) ω -
          hX.isFilteredPreBrownian.itoIntegral H t ω) := by
    filter_upwards [hG.eq_indist, hG.ae_integrableOn_drift, hloc_eq, hXt] with ω hω hdω hlω hxt
    have h1 := hω (t + h)
    have h2 := hω t
    have hint_all : IntegrableOn (fun s ↦ Lg s ω) (Set.Ioc 0 (t + h)) TauCeti.nnvolume :=
      hdω (t + h)
    have hint1 : IntegrableOn (fun s ↦ Lg s ω) (Set.Ioc 0 t) TauCeti.nnvolume :=
      hint_all.mono_set (Set.Ioc_subset_Ioc_right le_self_add)
    have hint2 : IntegrableOn (fun s ↦ Lg s ω) (Set.Ioc t (t + h)) TauCeti.nnvolume :=
      hint_all.mono_set (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ t))
    have hsplit :
        ∫ s in Set.Ioc 0 (t + h), Lg s ω ∂TauCeti.nnvolume =
          (∫ s in Set.Ioc 0 t, Lg s ω ∂TauCeti.nnvolume) +
            ∫ s in Set.Ioc t (t + h), Lg s ω ∂TauCeti.nnvolume := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ t) le_self_add]
      exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1.2)
        measurableSet_Ioc hint1 hint2
    have hm1 := hlω (t + h)
    have hm2 := hlω t
    have hgx : g (X t ω) = g x := congrArg g hxt
    change g (X (t + h) ω) =
      g x + (∫ s in Set.Ioc t (t + h), Lg s ω ∂TauCeti.nnvolume) +
        (hX.isFilteredPreBrownian.itoIntegral H (t + h) ω -
          hX.isFilteredPreBrownian.itoIntegral H t ω)
    linarith [h1, h2, hsplit, hm1, hm2, hgx]
  have hint_const : Integrable (fun _ : Ω ↦ g x) P := integrable_const (g x)
  have hint_drift : Integrable (fun ω ↦ ∫ s in Set.Ioc t (t + h), Lg s ω ∂TauCeti.nnvolume) P :=
    hLg.integral_prod_right
  have hint_lhs : Integrable (fun ω ↦ g x + ∫ s in Set.Ioc t (t + h), Lg s ω ∂TauCeti.nnvolume) P :=
    hint_const.add hint_drift
  have hint_m1 : Integrable (hX.isFilteredPreBrownian.itoIntegral H (t + h)) P :=
    (hX.isFilteredPreBrownian.memLp_itoIntegral hX.ae_continuous_W hdiff (t + h)).integrable
      one_le_two
  have hint_m2 : Integrable (hX.isFilteredPreBrownian.itoIntegral H t) P :=
    (hX.isFilteredPreBrownian.memLp_itoIntegral hX.ae_continuous_W hdiff t).integrable one_le_two
  have hint_m : Integrable (fun ω ↦
      hX.isFilteredPreBrownian.itoIntegral H (t + h) ω -
        hX.isFilteredPreBrownian.itoIntegral H t ω) P :=
    hint_m1.sub hint_m2
  have hzero : (∫ ω, (hX.isFilteredPreBrownian.itoIntegral H (t + h) ω -
      hX.isFilteredPreBrownian.itoIntegral H t ω) ∂P) = 0 := by
    rw [integral_sub hint_m1 hint_m2,
      hX.isFilteredPreBrownian.integral_itoIntegral_eq_zero hX.ae_continuous_W hdiff (t + h),
      hX.isFilteredPreBrownian.integral_itoIntegral_eq_zero hX.ae_continuous_W hdiff t, sub_self]
  rw [integral_congr_ae hae,
    integral_add (f := fun ω ↦ g x + ∫ s in Set.Ioc t (t + h), Lg s ω ∂TauCeti.nnvolume)
      (g := fun ω ↦ hX.isFilteredPreBrownian.itoIntegral H (t + h) ω -
        hX.isFilteredPreBrownian.itoIntegral H t ω) hint_lhs hint_m,
    hzero, add_zero,
    integral_add (f := fun _ : Ω ↦ g x)
      (g := fun ω ↦ ∫ s in Set.Ioc t (t + h), Lg s ω ∂TauCeti.nnvolume) hint_const hint_drift,
    integral_const, smul_eq_mul]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
  have hfub :
      ∫ ω, (∫ s in Set.Ioc t (t + h), Lg s ω ∂TauCeti.nnvolume) ∂P =
        ∫ s in Set.Ioc t (t + h), (∫ ω, Lg s ω ∂P) ∂TauCeti.nnvolume :=
    (MeasureTheory.integral_integral_swap hLg).symm
  rw [hfub, integral_nnvolume_Ioc_eq_intervalIntegral]

/-- **One-dimensional Dynkin expectation expansion derived directly from an SDE**:
discharges the `hdynkin` hypothesis of `dynkin_expectation_expansion` via
`itoProcess_dynkin_formula` for any continuous Brownian Itô process `IsItoProcess` and `C²`
basis `{g k}`. -/
theorem itoProcess_dynkin_expectation_expansion {Ω ι : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (ν : Measure ℝ) {X μ σ : ℝ≥0 → Ω → ℝ} (hX : IsItoProcess ℱ W P X μ σ)
    {g : ι → ℝ → ℝ} (hg : ∀ k : ι, ContDiff ℝ 2 (g k))
    {b : HilbertBasis ι ℝ (Lp ℝ 2 ν)} (hb : IsL2Basis ν g b)
    (x : ℝ) (t h : ℝ≥0) [HasPDF (X (t + h)) P ν]
    {V : ℝ → ℝ} (hV : MemLp V 2 ν)
    (hf : MemLp (fun y ↦ (pdf (X (t + h)) P ν y).toReal) 2 ν)
    (hXt : (fun ω ↦ X t ω) =ᵐ[P] fun _ ↦ x)
    (hdiff : ∀ k : ι, BrownianIntegrable ℱ P (fun s ω ↦ deriv (g k) (X s ω) * σ s ω))
    (hLg : ∀ k : ι, Integrable (Function.uncurry fun s ω ↦
      deriv (g k) (X s ω) * μ s ω +
        (1 / 2) * deriv (deriv (g k)) (X s ω) * (σ s ω) ^ 2)
      ((TauCeti.nnvolume.restrict (Set.Ioc t (t + h))).prod P)) :
    ∫ ω, V (X (t + h) ω) ∂P =
      ∑' k, projCoeff ν V (g k) * (g k x + ∫ u in (t : ℝ)..((t : ℝ) + (h : ℝ)),
        (∫ ω, deriv (g k) (X u.toNNReal ω) * μ u.toNNReal ω +
          (1 / 2) * deriv (deriv (g k)) (X u.toNNReal ω) * (σ u.toNNReal ω) ^ 2 ∂P)) :=
  dynkin_expectation_expansion P ν (X (t + h)) hb hV hf x (t : ℝ) (h : ℝ)
    (fun k u ↦ ∫ ω, deriv (g k) (X u.toNNReal ω) * μ u.toNNReal ω +
      (1 / 2) * deriv (deriv (g k)) (X u.toNNReal ω) * (σ u.toNNReal ω) ^ 2 ∂P)
    fun k ↦ itoProcess_dynkin_formula hX (hg k) x t h hXt (hdiff k) (hLg k)

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    TauCeti.nnvolume.restrict (Set.Iic t) = TauCeti.nnvolume.restrict (Set.Ioc 0 t) := by
  rw [← Set.Icc_bot, ← MeasureTheory.restrict_Ioc_eq_restrict_Icc]; rfl

private lemma ae_integrableOn_euclidean_drift {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 2 F) (T : ℝ≥0)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {σ : Fin d → ℝ≥0 → Ω → ℝ}
    {b : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Set.Iic T) TauCeti.nnvolume) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ ⟪∇ F (X s ω), b s ω⟫_ℝ +
      (1 / 2) * ∑ i : Fin d, hessianMatrix F (X s ω) i i * (σ i s ω) ^ 2)
      (Set.Ioc 0 T) TauCeti.nnvolume := by
  have hgrad_cont : Continuous (∇ F) := ContDiff.continuous_gradient hF two_ne_zero
  filter_upwards [hX_cont, hb, ae_all_iff.mpr fun i ↦ (hσ i).ae_integrableOn_sq] with
    ω hcω hbω hσω
  have hIcc : ContinuousOn (fun s ↦ ∇ F (X s ω)) (Set.Icc 0 T) :=
    (hgrad_cont.comp hcω).continuousOn
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hIcc
  have hg₁_sm : AEStronglyMeasurable (fun s ↦ ∇ F (X s ω))
      (TauCeti.nnvolume.restrict (Set.Iic T)) :=
    (hIcc.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic
  have h1 : IntegrableOn (fun s ↦ ⟪∇ F (X s ω), b s ω⟫_ℝ) (Set.Iic T) TauCeti.nnvolume :=
    (hbω.norm.const_mul C₁).mono' (hg₁_sm.inner hbω.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hC₁ s ⟨zero_le, hs⟩) (norm_nonneg _)))
  have h1' : IntegrableOn (fun s ↦ ⟪∇ F (X s ω), b s ω⟫_ℝ) (Set.Ioc 0 T) TauCeti.nnvolume := by
    simpa [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc T] using h1
  have hcoord (i : Fin d) :
      IntegrableOn (fun s ↦ hessianMatrix F (X s ω) i i * (σ i s ω) ^ 2)
        (Set.Ioc 0 T) TauCeti.nnvolume := by
    have hhi : ContinuousOn (fun s ↦ hessianMatrix F (X s ω) i i) (Set.Icc 0 T) :=
      ((continuous_hessianMatrix_entry hF i i).comp hcω).continuousOn
    obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hhi
    have hh_sm : AEStronglyMeasurable (fun s ↦ hessianMatrix F (X s ω) i i)
        (TauCeti.nnvolume.restrict (Set.Ioc 0 T)) :=
      (hhi.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hσi : IntegrableOn (fun s ↦ (σ i s ω) ^ 2) (Set.Ioc 0 T) TauCeti.nnvolume := hσω i T
    exact (hσi.norm.const_mul C₂).mono' (hh_sm.mul hσi.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (sq_nonneg (σ i s ω)),
          abs_of_nonneg (sq_nonneg (σ i s ω))]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hC₂ s ⟨hs.1.le, hs.2⟩) (sq_nonneg _))
  have h2 : IntegrableOn
      (fun s ↦ (1 / 2) * ∑ i : Fin d, hessianMatrix F (X s ω) i i * (σ i s ω) ^ 2)
      (Set.Ioc 0 T) TauCeti.nnvolume := by
    simpa only [IntegrableOn] using
      (integrable_finsetSum Finset.univ fun i _ ↦ hcoord i).const_mul (1 / 2 : ℝ)
  exact h1'.add h2

/-- **Multi-dimensional Dynkin formula derived from a Euclidean Brownian diffusion SDE**:
given `X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)` solving
`X_t = X_0 + ∫_0^t b_s ds + ∑_i ∫_0^t σ_i(s) dB_i(s)` driven by mutually independent filtered
Brownian motions `IsFilteredIndepPreBrownian ℱ B P`, and any `C²(ℝᵈ)` test function `F` whose
stopped gradient-diffusion integrands `(Iic (t + h)).indicator (∇ F(X)ᵢ σᵢ)` are
`BrownianIntegrable` and whose generator drift
`LF(s, ω) = ⟪∇ F(X_s), b_s⟫ + ½ ∑_i (∇² F(X_s))_{ii} σ_{i,s}²` is product-integrable on
`(t, t + h] × Ω`, `ito_formula_contDiff_euclidean_predictable`, `indepMultiIto` zero expectation,
and Fubini's theorem yield `𝔼[F(X_{t+h})] = F(x) + ∫_t^{t+h} 𝔼[LF(X_u)] du`. -/
theorem multiItoProcess_dynkin_formula {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 2 F)
    (x : EuclideanSpace ℝ (Fin d)) (t h : ℝ≥0)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {σ : Fin d → ℝ≥0 → Ω → ℝ}
    {b : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Set.Iic (t + h)) TauCeti.nnvolume)
    (hX : ∀ i : Fin d, ∀ᵐ ω ∂P, ∀ s ≤ t + h,
      X s ω i = X 0 ω i + (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (σ i) s ω +
        ∫ u in Set.Iic s, b u ω i ∂TauCeti.nnvolume)
    (hXt : (fun ω ↦ X t ω) =ᵐ[P] fun _ ↦ x)
    (hdiff : ∀ i : Fin d, BrownianIntegrable ℱ P
      (fun s ω ↦ (Set.Iic (t + h)).indicator (fun _ ↦ ∇ F (X s ω) i * σ i s ω) s))
    (hLF : Integrable (Function.uncurry fun s ω ↦ ⟪∇ F (X s ω), b s ω⟫_ℝ +
      (1 / 2) * ∑ i : Fin d, hessianMatrix F (X s ω) i i * (σ i s ω) ^ 2)
      ((TauCeti.nnvolume.restrict (Set.Ioc t (t + h))).prod P)) :
    ∫ ω, F (X (t + h) ω) ∂P =
      F x + ∫ u in (t : ℝ)..((t : ℝ) + (h : ℝ)),
        (∫ ω, ⟪∇ F (X u.toNNReal ω), b u.toNNReal ω⟫_ℝ +
          (1 / 2) * ∑ i : Fin d, hessianMatrix F (X u.toNNReal ω) i i *
            (σ i u.toNNReal ω) ^ 2 ∂P) := by
  let LF : ℝ≥0 → Ω → ℝ := fun s ω ↦ ⟪∇ F (X s ω), b s ω⟫_ℝ +
    (1 / 2) * ∑ i : Fin d, hessianMatrix F (X s ω) i i * (σ i s ω) ^ 2
  let H : Fin d → ℝ≥0 → Ω → ℝ :=
    fun i s ω ↦ (Set.Iic (t + h)).indicator (fun _ ↦ ∇ F (X s ω) i * σ i s ω) s
  have hito := hB.ito_formula_contDiff_euclidean_predictable hcB hF (t + h)
    hX_pred hX_cont hσ hb hX
  have hloc_eq := hB.multiLocalItoIntegral_eq_indepMultiIto_indist hcB hdiff
  have hae_int := ae_integrableOn_euclidean_drift hF (t + h) hX_cont hσ hb
  have hae : (fun ω ↦ F (X (t + h) ω)) =ᵐ[P] fun ω ↦
      F x + (∫ s in Set.Ioc t (t + h), LF s ω ∂TauCeti.nnvolume) +
        (indepMultiIto hB H (t + h) ω - indepMultiIto hB H t ω) := by
    filter_upwards [hito, hae_int, hloc_eq, hXt] with ω hω hdω hlω hxt
    have h1 := hω (t + h) (le_refl (t + h))
    have h2 := hω t le_self_add
    have hint1 : IntegrableOn (fun s ↦ LF s ω) (Set.Ioc 0 t) TauCeti.nnvolume :=
      hdω.mono_set (Set.Ioc_subset_Ioc_right le_self_add)
    have hint2 : IntegrableOn (fun s ↦ LF s ω) (Set.Ioc t (t + h)) TauCeti.nnvolume :=
      hdω.mono_set (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ t))
    have hsplit :
        ∫ s in Set.Iic (t + h), LF s ω ∂TauCeti.nnvolume =
          (∫ s in Set.Iic t, LF s ω ∂TauCeti.nnvolume) +
            ∫ s in Set.Ioc t (t + h), LF s ω ∂TauCeti.nnvolume := by
      rw [nnvolume_restrict_Iic_eq_Ioc (t + h), nnvolume_restrict_Iic_eq_Ioc t,
        ← Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ t) le_self_add]
      exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1.2)
        measurableSet_Ioc hint1 hint2
    have hm1 := hlω (t + h)
    have hm2 := hlω t
    have hfx : F (X t ω) = F x := congrArg F hxt
    change F (X (t + h) ω) =
      F x + (∫ s in Set.Ioc t (t + h), LF s ω ∂TauCeti.nnvolume) +
        (indepMultiIto hB H (t + h) ω - indepMultiIto hB H t ω)
    linarith [h1, h2, hsplit, hm1, hm2, hfx]
  have hint_const : Integrable (fun _ : Ω ↦ F x) P := integrable_const (F x)
  have hint_drift : Integrable (fun ω ↦ ∫ s in Set.Ioc t (t + h), LF s ω ∂TauCeti.nnvolume) P :=
    hLF.integral_prod_right
  have hint_lhs : Integrable (fun ω ↦ F x + ∫ s in Set.Ioc t (t + h), LF s ω ∂TauCeti.nnvolume) P :=
    hint_const.add hint_drift
  have hint_m1 : Integrable (indepMultiIto hB H (t + h)) P :=
    (hB.memLp_indepMultiIto hcB hdiff (t + h)).integrable one_le_two
  have hint_m2 : Integrable (indepMultiIto hB H t) P :=
    (hB.memLp_indepMultiIto hcB hdiff t).integrable one_le_two
  have hint_m : Integrable (fun ω ↦ indepMultiIto hB H (t + h) ω - indepMultiIto hB H t ω) P :=
    hint_m1.sub hint_m2
  have hzero : (∫ ω, (indepMultiIto hB H (t + h) ω - indepMultiIto hB H t ω) ∂P) = 0 := by
    rw [integral_sub hint_m1 hint_m2,
      hB.integral_indepMultiIto_eq_zero hcB hdiff (t + h),
      hB.integral_indepMultiIto_eq_zero hcB hdiff t, sub_self]
  rw [integral_congr_ae hae,
    integral_add (f := fun ω ↦ F x + ∫ s in Set.Ioc t (t + h), LF s ω ∂TauCeti.nnvolume)
      (g := fun ω ↦ indepMultiIto hB H (t + h) ω - indepMultiIto hB H t ω) hint_lhs hint_m,
    hzero, add_zero,
    integral_add (f := fun _ : Ω ↦ F x)
      (g := fun ω ↦ ∫ s in Set.Ioc t (t + h), LF s ω ∂TauCeti.nnvolume) hint_const hint_drift,
    integral_const, smul_eq_mul]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
  have hfub :
      ∫ ω, (∫ s in Set.Ioc t (t + h), LF s ω ∂TauCeti.nnvolume) ∂P =
        ∫ s in Set.Ioc t (t + h), (∫ ω, LF s ω ∂P) ∂TauCeti.nnvolume :=
    (MeasureTheory.integral_integral_swap hLF).symm
  rw [hfub, integral_nnvolume_Ioc_eq_intervalIntegral]

private lemma contDiff_tensorBasisFun_euclidean {d : ℕ} {ι : Fin d → Type*}
    {g : ∀ i : Fin d, ι i → ℝ → ℝ} (hg : ∀ (i : Fin d) (m : ι i), ContDiff ℝ 2 (g i m))
    (k : ∀ i : Fin d, ι i) :
    ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin d) ↦ tensorBasisFun g k (fun i ↦ z i)) := by
  have hcoord : ∀ i : Fin d, ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin d) ↦ g i (k i) (z i)) :=
    fun i ↦ (hg i (k i)).comp
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap).contDiff)
  have hrewr :
      (fun z : EuclideanSpace ℝ (Fin d) ↦ tensorBasisFun g k (fun i ↦ z i)) =
        fun z ↦ ∏ i ∈ (Finset.univ : Finset (Fin d)), g i (k i) (z i) := by
    ext z
    simp [tensorBasisFun_apply]
  rw [hrewr]
  induction (Finset.univ : Finset (Fin d)) using Finset.induction with
  | empty => simpa using contDiff_const
  | @insert a s ha ih =>
      have hfn :
          (fun z : EuclideanSpace ℝ (Fin d) ↦ ∏ i ∈ insert a s, g i (k i) (z i)) =
            fun z ↦ g a (k a) (z a) * ∏ i ∈ s, g i (k i) (z i) := by
        ext z
        exact Finset.prod_insert ha
      rw [hfn]
      exact (hcoord a).mul ih

/-- **Multi-dimensional Dynkin expectation expansion derived directly from a Euclidean SDE**:
discharges the `hdynkin` hypothesis of `multi_dynkin_expectation_expansion` via
`multiItoProcess_dynkin_formula` for a `d`-dimensional Euclidean diffusion driven by independent
filtered Brownian motions and `C²` coordinate basis functions `{g i m}`. -/
theorem multiItoProcess_dynkin_expectation_expansion {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (ν : Fin d → Measure ℝ) {ι : Fin d → Type*}
    {g : ∀ i : Fin d, ι i → ℝ → ℝ} (hg : ∀ (i : Fin d) (m : ι i), ContDiff ℝ 2 (g i m))
    {bBasis : HilbertBasis (∀ i : Fin d, ι i) ℝ (Lp ℝ 2 (Measure.pi ν))}
    (hbBasis : IsL2Basis (Measure.pi ν) (tensorBasisFun g) bBasis)
    (x : EuclideanSpace ℝ (Fin d)) (t h : ℝ≥0)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {σ : Fin d → ℝ≥0 → Ω → ℝ}
    {b : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    [HasPDF (fun ω i ↦ X (t + h) ω i) P (Measure.pi ν)]
    {V : (Fin d → ℝ) → ℝ} (hV : MemLp V 2 (Measure.pi ν))
    (hf : MemLp (fun y ↦ (pdf (fun ω i ↦ X (t + h) ω i) P (Measure.pi ν) y).toReal) 2
      (Measure.pi ν))
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Set.Iic (t + h)) TauCeti.nnvolume)
    (hX : ∀ i : Fin d, ∀ᵐ ω ∂P, ∀ s ≤ t + h,
      X s ω i = X 0 ω i + (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (σ i) s ω +
        ∫ u in Set.Iic s, b u ω i ∂TauCeti.nnvolume)
    (hXt : (fun ω ↦ X t ω) =ᵐ[P] fun _ ↦ x)
    (hdiff : ∀ (k : ∀ i : Fin d, ι i) (i : Fin d), BrownianIntegrable ℱ P
      (fun s ω ↦ (Set.Iic (t + h)).indicator
        (fun _ ↦ ∇ (fun z : EuclideanSpace ℝ (Fin d) ↦
          tensorBasisFun g k (fun j ↦ z j)) (X s ω) i * σ i s ω) s))
    (hLF : ∀ k : ∀ i : Fin d, ι i,
      Integrable (Function.uncurry fun s ω ↦
        ⟪∇ (fun z : EuclideanSpace ℝ (Fin d) ↦
            tensorBasisFun g k (fun j ↦ z j)) (X s ω), b s ω⟫_ℝ +
          (1 / 2) * ∑ i : Fin d,
            hessianMatrix (fun z : EuclideanSpace ℝ (Fin d) ↦
              tensorBasisFun g k (fun j ↦ z j)) (X s ω) i i * (σ i s ω) ^ 2)
        ((TauCeti.nnvolume.restrict (Set.Ioc t (t + h))).prod P)) :
    ∫ ω, V (fun i ↦ X (t + h) ω i) ∂P =
      ∑' k : ∀ i : Fin d, ι i,
        projCoeff (Measure.pi ν) V (tensorBasisFun g k) *
          (tensorBasisFun g k (fun i ↦ x i) +
            ∫ u in (t : ℝ)..((t : ℝ) + (h : ℝ)),
              (∫ ω,
                ⟪∇ (fun z : EuclideanSpace ℝ (Fin d) ↦
                    tensorBasisFun g k (fun j ↦ z j)) (X u.toNNReal ω), b u.toNNReal ω⟫_ℝ +
                  (1 / 2) * ∑ i : Fin d,
                    hessianMatrix (fun z : EuclideanSpace ℝ (Fin d) ↦
                      tensorBasisFun g k (fun j ↦ z j)) (X u.toNNReal ω) i i *
                        (σ i u.toNNReal ω) ^ 2 ∂P)) :=
  multi_dynkin_expectation_expansion P ν (fun ω i ↦ X (t + h) ω i) hbBasis hV hf
    (fun i ↦ x i) (t : ℝ) (h : ℝ)
    (fun k u ↦ ∫ ω,
      ⟪∇ (fun z : EuclideanSpace ℝ (Fin d) ↦
          tensorBasisFun g k (fun j ↦ z j)) (X u.toNNReal ω), b u.toNNReal ω⟫_ℝ +
        (1 / 2) * ∑ i : Fin d,
          hessianMatrix (fun z : EuclideanSpace ℝ (Fin d) ↦
            tensorBasisFun g k (fun j ↦ z j)) (X u.toNNReal ω) i i *
              (σ i u.toNNReal ω) ^ 2 ∂P)
    fun k ↦ multiItoProcess_dynkin_formula hB hcB (contDiff_tensorBasisFun_euclidean hg k) x t h
      hX_pred hX_cont hσ hb hX hXt (hdiff k) (hLF k)

end DynkinExpectationExpansion

section TimeStepApproximation

/-- First-order time-stepping approximation error bound: if `0 ≤ h`, `genExpectation k` is
interval-integrable on `t..(t + h)`, and `‖genExpectation k u - genAtX k‖ ≤ C * h` on
`Set.uIoc t (t + h)`, then replacing the time integral by `h * genAtX k` incurs an error bounded
by `C * h ^ 2`. -/
theorem firstOrder_timeStep_error_bound {ι E : Type*} (g : ι → E → ℝ) (k : ι) (x : E)
    (t h C : ℝ) (hh : 0 ≤ h) (genExpectation : ι → ℝ → ℝ) (genAtX : ι → ℝ)
    (hint : IntervalIntegrable (genExpectation k) MeasureTheory.volume t (t + h))
    (hbound : ∀ u ∈ Set.uIoc t (t + h), ‖genExpectation k u - genAtX k‖ ≤ C * h) :
    ‖(g k x + ∫ u in t..(t + h), genExpectation k u) - (g k x + h * genAtX k)‖ ≤
      C * h ^ 2 := by
  have hdiff :
      (g k x + ∫ u in t..(t + h), genExpectation k u) - (g k x + h * genAtX k) =
        ∫ u in t..(t + h), (genExpectation k u - genAtX k) := by
    have hconst : ∫ _ in t..(t + h), genAtX k = h * genAtX k := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const, hconst]
    ring
  rw [hdiff]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have habs : |(t + h) - t| = h := by
    rw [add_sub_cancel_left, abs_of_nonneg hh]
  rw [habs] at hle
  calc
    ‖∫ u in t..(t + h), (genExpectation k u - genAtX k)‖ ≤ C * h * h := hle
    _ = C * h ^ 2 := by ring

/-- Truncated series first-order time-stepping error bound over any finite index set `S`: the
error from replacing `∫_t^{t+h} genExpectation k u du` by `h * genAtX k` in a finite linear
combination with coefficients `c k` is bounded by `(∑ k ∈ S, ‖c k‖) * (C * h ^ 2)`. -/
theorem firstOrder_truncatedSeries_error_bound {ι E : Type*} (S : Finset ι) (c : ι → ℝ)
    (g : ι → E → ℝ) (x : E) (t h C : ℝ) (hh : 0 ≤ h)
    (genExpectation : ι → ℝ → ℝ) (genAtX : ι → ℝ)
    (hint : ∀ k ∈ S, IntervalIntegrable (genExpectation k) MeasureTheory.volume t (t + h))
    (hbound : ∀ k ∈ S, ∀ u ∈ Set.uIoc t (t + h), ‖genExpectation k u - genAtX k‖ ≤ C * h) :
    ‖(∑ k ∈ S, c k * (g k x + ∫ u in t..(t + h), genExpectation k u)) -
        (∑ k ∈ S, c k * (g k x + h * genAtX k))‖ ≤
      (∑ k ∈ S, ‖c k‖) * (C * h ^ 2) := by
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ k ∈ S,
        (c k * (g k x + ∫ u in t..(t + h), genExpectation k u) -
          c k * (g k x + h * genAtX k))‖
      ≤ ∑ k ∈ S,
          ‖c k * (g k x + ∫ u in t..(t + h), genExpectation k u) -
            c k * (g k x + h * genAtX k)‖ := norm_sum_le S _
    _ = ∑ k ∈ S,
          ‖c k‖ * ‖(g k x + ∫ u in t..(t + h), genExpectation k u) - (g k x + h * genAtX k)‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_sub, norm_mul]
    _ ≤ ∑ k ∈ S, ‖c k‖ * (C * h ^ 2) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (firstOrder_timeStep_error_bound g k x t h C hh genExpectation genAtX
            (hint k hk) (hbound k hk))
          (norm_nonneg _)
    _ = (∑ k ∈ S, ‖c k‖) * (C * h ^ 2) := (Finset.sum_mul S _ _).symm

end TimeStepApproximation

section OneDimBackwardAlgorithm

/-- Uniform time grid step size `h = T / N` dividing `[0, T]` into `N` subintervals. -/
@[expose] noncomputable def timeGridStep (T : ℝ) (N : ℕ) : ℝ :=
  T / (N : ℝ)

@[simp]
theorem timeGridStep_apply (T : ℝ) (N : ℕ) : timeGridStep T N = T / (N : ℝ) := rfl

/-- Uniform time grid point `t_n = n * (T / N)` for step index `n`. -/
@[expose] noncomputable def timeGridPoint (T : ℝ) (N n : ℕ) : ℝ :=
  (n : ℝ) * timeGridStep T N

@[simp]
theorem timeGridPoint_apply (T : ℝ) (N n : ℕ) :
    timeGridPoint T N n = (n : ℝ) * timeGridStep T N := rfl

/-- The initial time grid point `t_0` equals `0`. -/
theorem timeGridPoint_zero (T : ℝ) (N : ℕ) : timeGridPoint T N 0 = 0 := by
  simp [timeGridPoint]

/-- Successive time grid points advance by `timeGridStep T N`. -/
theorem timeGridPoint_succ (T : ℝ) (N n : ℕ) :
    timeGridPoint T N (n + 1) = timeGridPoint T N n + timeGridStep T N := by
  simp only [timeGridPoint_apply, Nat.cast_add, Nat.cast_one]
  ring

/-- For nonzero step count `N`, the terminal time grid point `t_N` equals `T`. -/
theorem timeGridPoint_end (T : ℝ) {N : ℕ} (hN : N ≠ 0) :
    timeGridPoint T N N = T := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp [timeGridPoint_apply, timeGridStep_apply, mul_div_cancel₀ T hN']

/-- Single backward Euler–Galerkin coefficient update step in one dimension: given next-step
coefficients `vNext` and generator inner-product matrix `genInner j k`, computes
`vNext j + h * ∑ k, vNext k * genInner j k`. -/
@[expose] def oneDimGalerkinStep (h : ℝ) (M : ℕ)
    (genInner : Fin (M + 1) → Fin (M + 1) → ℝ)
    (vNext : Fin (M + 1) → ℝ) (j : Fin (M + 1)) : ℝ :=
  vNext j + h * ∑ k : Fin (M + 1), vNext k * genInner j k

@[simp]
theorem oneDimGalerkinStep_apply (h : ℝ) (M : ℕ)
    (genInner : Fin (M + 1) → Fin (M + 1) → ℝ)
    (vNext : Fin (M + 1) → ℝ) (j : Fin (M + 1)) :
    oneDimGalerkinStep h M genInner vNext j =
      vNext j + h * ∑ k : Fin (M + 1), vNext k * genInner j k := rfl

/-- Galerkin inner-product projection of the truncated first-order HJB operator
`x ↦ ∑ k, vNext k * (g k x + h * genG k x)` against `g j` recovers `oneDimGalerkinStep`. -/
theorem inner_galerkin_projection_eq_oneDimGalerkinStep (μ : Measure ℝ) (g : ℕ → ℝ → ℝ)
    (hmemG : ∀ j : ℕ, MemLp (g j) 2 μ)
    (hortho : ∀ j m : ℕ, ∫ x, g j x * g m x ∂μ = if j = m then 1 else 0)
    (genG : ℕ → ℝ → ℝ) (hmemL : ∀ k : ℕ, MemLp (genG k) 2 μ)
    (h : ℝ) (M : ℕ) (vNext : Fin (M + 1) → ℝ) (j : Fin (M + 1)) :
    ∫ x, (∑ k : Fin (M + 1), vNext k * (g k.val x + h * genG k.val x)) * g j.val x ∂μ =
      oneDimGalerkinStep h M (fun a b ↦ ∫ x, g a.val x * genG b.val x ∂μ) vNext j := by
  have hrewr :
      (fun x ↦ (∑ k : Fin (M + 1), vNext k * (g k.val x + h * genG k.val x)) * g j.val x) =
      fun x ↦ ∑ k : Fin (M + 1),
        (vNext k * (g k.val x * g j.val x) + (h * vNext k) * (g j.val x * genG k.val x)) := by
    ext x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hrewr, MeasureTheory.integral_finsetSum]
  · simp only [oneDimGalerkinStep_apply]
    have hsplit :
        ∑ k : Fin (M + 1),
          ∫ x, (vNext k * (g k.val x * g j.val x) + (h * vNext k) * (g j.val x * genG k.val x)) ∂μ =
        (∑ k : Fin (M + 1), vNext k * ∫ x, g k.val x * g j.val x ∂μ) +
          h * ∑ k : Fin (M + 1), vNext k * ∫ x, g j.val x * genG k.val x ∂μ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hint1 : Integrable (fun x ↦ vNext k * (g k.val x * g j.val x)) μ :=
        ((hmemG k.val).integrable_mul (hmemG j.val)).const_mul _
      have hint2 : Integrable (fun x ↦ (h * vNext k) * (g j.val x * genG k.val x)) μ :=
        ((hmemG j.val).integrable_mul (hmemL k.val)).const_mul _
      rw [MeasureTheory.integral_add hint1 hint2,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      ring
    rw [hsplit]
    simp_rw [hortho]
    simp [Fin.val_inj]
  · intro k _
    exact Integrable.add
      (((hmemG k.val).integrable_mul (hmemG j.val)).const_mul _)
      (((hmemG j.val).integrable_mul (hmemL k.val)).const_mul _)

/-- One-dimensional terminal basis expansion coefficients `V^N_j = ∫ U(x) g_j(x) dμ(x)`. -/
@[expose] noncomputable def oneDimTerminalCoeffs (μ : Measure ℝ) (U : ℝ → ℝ)
    (g : ℕ → ℝ → ℝ) (M : ℕ) (j : Fin (M + 1)) : ℝ :=
  ∫ x, U x * g j.val x ∂μ

@[simp]
theorem oneDimTerminalCoeffs_apply (μ : Measure ℝ) (U : ℝ → ℝ)
    (g : ℕ → ℝ → ℝ) (M : ℕ) (j : Fin (M + 1)) :
    oneDimTerminalCoeffs μ U g M j = ∫ x, U x * g j.val x ∂μ := rfl

private def oneDimBackwardAux (h : ℝ) (N M : ℕ)
    (genInner : ℕ → Fin (M + 1) → Fin (M + 1) → ℝ)
    (vTerm : Fin (M + 1) → ℝ) : ℕ → Fin (M + 1) → ℝ
  | 0 => vTerm
  | k + 1 => oneDimGalerkinStep h M (genInner (N - k)) (oneDimBackwardAux h N M genInner vTerm k)

/-- One-dimensional backward time-stepping recursion computing the basis coefficient vectors
`V^n` for `n = N, N - 1, ..., 0` from terminal data `vTerm`. -/
def oneDimBackwardCoeffs (h : ℝ) (N M : ℕ)
    (genInner : ℕ → Fin (M + 1) → Fin (M + 1) → ℝ)
    (vTerm : Fin (M + 1) → ℝ) (n : ℕ) : Fin (M + 1) → ℝ :=
  oneDimBackwardAux h N M genInner vTerm (N - n)

/-- At the terminal index `n = N`, `oneDimBackwardCoeffs` equals `vTerm`. -/
@[simp]
theorem oneDimBackwardCoeffs_at_terminal (h : ℝ) (N M : ℕ)
    (genInner : ℕ → Fin (M + 1) → Fin (M + 1) → ℝ)
    (vTerm : Fin (M + 1) → ℝ) :
    oneDimBackwardCoeffs h N M genInner vTerm N = vTerm := by
  simp [oneDimBackwardCoeffs, oneDimBackwardAux]

/-- For every `n < N`, `oneDimBackwardCoeffs` at step `n` satisfies the backward Galerkin update
from step `n + 1` using `genInner (n + 1)`. -/
theorem oneDimBackwardCoeffs_step (h : ℝ) (N M : ℕ)
    (genInner : ℕ → Fin (M + 1) → Fin (M + 1) → ℝ)
    (vTerm : Fin (M + 1) → ℝ) {n : ℕ} (hn : n < N) :
    oneDimBackwardCoeffs h N M genInner vTerm n =
      oneDimGalerkinStep h M (genInner (n + 1))
        (oneDimBackwardCoeffs h N M genInner vTerm (n + 1)) := by
  have hsub : N - n = (N - (n + 1)) + 1 := by omega
  have hidx : N - (N - (n + 1)) = n + 1 := by omega
  simp only [oneDimBackwardCoeffs, hsub, oneDimBackwardAux, hidx]

/-- Truncated one-dimensional value function approximation `∑_{j=0}^M coeffs_j g_j(x)`. -/
@[expose] def oneDimApproxValue (g : ℕ → ℝ → ℝ) (M : ℕ)
    (coeffs : Fin (M + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin (M + 1), coeffs j * g j.val x

@[simp]
theorem oneDimApproxValue_apply (g : ℕ → ℝ → ℝ) (M : ℕ)
    (coeffs : Fin (M + 1) → ℝ) (x : ℝ) :
    oneDimApproxValue g M coeffs x = ∑ j : Fin (M + 1), coeffs j * g j.val x := rfl

/-- Orthonormal coefficient recovery in one dimension: integrating `oneDimApproxValue g M coeffs`
against `g m` with respect to `μ` recovers `coeffs m` whenever `{g j}` is orthonormal in
`L^2(μ)`. -/
theorem oneDimApproxValue_orthonormal_coeff (μ : Measure ℝ) (g : ℕ → ℝ → ℝ)
    (hmem : ∀ j : ℕ, MemLp (g j) 2 μ)
    (hortho : ∀ j m : ℕ, ∫ x, g j x * g m x ∂μ = if j = m then 1 else 0)
    (M : ℕ) (coeffs : Fin (M + 1) → ℝ) (m : Fin (M + 1)) :
    ∫ x, oneDimApproxValue g M coeffs x * g m.val x ∂μ = coeffs m := by
  have hrewr :
      (fun x ↦ oneDimApproxValue g M coeffs x * g m.val x) =
      fun x ↦ ∑ j : Fin (M + 1), coeffs j * (g j.val x * g m.val x) := by
    ext x
    simp only [oneDimApproxValue_apply, Finset.sum_mul, mul_assoc]
  rw [hrewr, MeasureTheory.integral_finsetSum]
  · simp_rw [MeasureTheory.integral_const_mul, hortho]
    simp [Fin.val_inj]
  · intro j _
    exact ((hmem j.val).integrable_mul (hmem m.val)).const_mul (coeffs j)

/-- Finite-rank Parseval identity in `L^2(μ)` for `oneDimApproxValue`: the squared `L^2(μ)` norm
of `∑_{j=0}^M coeffs_j g_j` equals `∑_{j=0}^M (coeffs_j)^2`. -/
theorem oneDimApproxValue_l2_parseval (μ : Measure ℝ) (g : ℕ → ℝ → ℝ)
    (hmem : ∀ j : ℕ, MemLp (g j) 2 μ)
    (hortho : ∀ j m : ℕ, ∫ x, g j x * g m x ∂μ = if j = m then 1 else 0)
    (M : ℕ) (coeffs : Fin (M + 1) → ℝ) :
    ∫ x, oneDimApproxValue g M coeffs x * oneDimApproxValue g M coeffs x ∂μ =
      ∑ j : Fin (M + 1), coeffs j ^ 2 := by
  have hint_prod : ∀ j : Fin (M + 1),
      Integrable (fun x ↦ coeffs j * (g j.val x * oneDimApproxValue g M coeffs x)) μ := by
    intro j
    have hsum_int :
        Integrable
          (fun x ↦ coeffs j * ∑ k : Fin (M + 1), coeffs k * (g j.val x * g k.val x)) μ :=
      (integrable_finsetSum Finset.univ fun k _ ↦
        ((hmem j.val).integrable_mul (hmem k.val)).const_mul (coeffs k)).const_mul (coeffs j)
    convert hsum_int using 1
    ext x
    simp only [oneDimApproxValue_apply, Finset.mul_sum, mul_left_comm]
  have hrewr :
      (fun x ↦ oneDimApproxValue g M coeffs x * oneDimApproxValue g M coeffs x) =
      fun x ↦ ∑ j : Fin (M + 1), coeffs j * (g j.val x * oneDimApproxValue g M coeffs x) := by
    ext x
    calc oneDimApproxValue g M coeffs x * oneDimApproxValue g M coeffs x
        = (∑ j : Fin (M + 1), coeffs j * g j.val x) * oneDimApproxValue g M coeffs x := by
            rw [oneDimApproxValue_apply]
      _ = ∑ j : Fin (M + 1), coeffs j * (g j.val x * oneDimApproxValue g M coeffs x) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrewr, MeasureTheory.integral_finsetSum _ fun j _ ↦ hint_prod j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MeasureTheory.integral_const_mul]
  have hcomm :
      (∫ x, g j.val x * oneDimApproxValue g M coeffs x ∂μ) =
      ∫ x, oneDimApproxValue g M coeffs x * g j.val x ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  rw [hcomm, oneDimApproxValue_orthonormal_coeff μ g hmem hortho M coeffs j, sq]

end OneDimBackwardAlgorithm

section MultiDimBackwardAlgorithm

/-- Truncated multi-index type `∀ i : Fin d, Fin (M i + 1)` indexing tensor-product basis
elements up to degree `M i` in each coordinate `i`. -/
abbrev MultiIndex (d : ℕ) (M : Fin d → ℕ) := ∀ i : Fin d, Fin (M i + 1)

/-- Single backward Euler–Galerkin coefficient update step in `d` dimensions: given next-step
tensor coefficients `vNext` and generator inner-product kernel `genInner m k`, computes
`vNext m + h * ∑ k, vNext k * genInner m k`. -/
@[expose] def multiDimGalerkinStep (h : ℝ) {d : ℕ} (M : Fin d → ℕ)
    (genInner : MultiIndex d M → MultiIndex d M → ℝ)
    (vNext : MultiIndex d M → ℝ) (m : MultiIndex d M) : ℝ :=
  vNext m + h * ∑ k : MultiIndex d M, vNext k * genInner m k

@[simp]
theorem multiDimGalerkinStep_apply (h : ℝ) {d : ℕ} (M : Fin d → ℕ)
    (genInner : MultiIndex d M → MultiIndex d M → ℝ)
    (vNext : MultiIndex d M → ℝ) (m : MultiIndex d M) :
    multiDimGalerkinStep h M genInner vNext m =
      vNext m + h * ∑ k : MultiIndex d M, vNext k * genInner m k := rfl

/-- Multi-dimensional terminal basis expansion coefficients
`V^N_m = ∫ U(x) (∏_i g^{(i)}_{m_i}(x_i)) dμ(x)`. -/
@[expose] noncomputable def multiDimTerminalCoeffs {d : ℕ} (μ : Measure (Fin d → ℝ))
    (U : (Fin d → ℝ) → ℝ) (g : Fin d → ℕ → ℝ → ℝ) (M : Fin d → ℕ)
    (m : MultiIndex d M) : ℝ :=
  ∫ x, U x * tensorBasisFun g (fun i ↦ (m i).val) x ∂μ

@[simp]
theorem multiDimTerminalCoeffs_apply {d : ℕ} (μ : Measure (Fin d → ℝ))
    (U : (Fin d → ℝ) → ℝ) (g : Fin d → ℕ → ℝ → ℝ) (M : Fin d → ℕ)
    (m : MultiIndex d M) :
    multiDimTerminalCoeffs μ U g M m =
      ∫ x, U x * tensorBasisFun g (fun i ↦ (m i).val) x ∂μ := rfl

private def multiDimBackwardAux (h : ℝ) (N : ℕ) {d : ℕ} (M : Fin d → ℕ)
    (genInner : ℕ → MultiIndex d M → MultiIndex d M → ℝ)
    (vTerm : MultiIndex d M → ℝ) : ℕ → MultiIndex d M → ℝ
  | 0 => vTerm
  | k + 1 =>
      multiDimGalerkinStep h M (genInner (N - k)) (multiDimBackwardAux h N M genInner vTerm k)

/-- Multi-dimensional backward time-stepping recursion computing the tensor basis coefficient
arrays `V^n` for `n = N, N - 1, ..., 0` from terminal data `vTerm`. -/
def multiDimBackwardCoeffs (h : ℝ) (N : ℕ) {d : ℕ} (M : Fin d → ℕ)
    (genInner : ℕ → MultiIndex d M → MultiIndex d M → ℝ)
    (vTerm : MultiIndex d M → ℝ) (n : ℕ) : MultiIndex d M → ℝ :=
  multiDimBackwardAux h N M genInner vTerm (N - n)

/-- At the terminal index `n = N`, `multiDimBackwardCoeffs` equals `vTerm`. -/
@[simp]
theorem multiDimBackwardCoeffs_at_terminal (h : ℝ) (N : ℕ) {d : ℕ} (M : Fin d → ℕ)
    (genInner : ℕ → MultiIndex d M → MultiIndex d M → ℝ)
    (vTerm : MultiIndex d M → ℝ) :
    multiDimBackwardCoeffs h N M genInner vTerm N = vTerm := by
  simp [multiDimBackwardCoeffs, multiDimBackwardAux]

/-- For every `n < N`, `multiDimBackwardCoeffs` at step `n` satisfies the multi-dimensional
backward Galerkin update from step `n + 1` using `genInner (n + 1)`. -/
theorem multiDimBackwardCoeffs_step (h : ℝ) (N : ℕ) {d : ℕ} (M : Fin d → ℕ)
    (genInner : ℕ → MultiIndex d M → MultiIndex d M → ℝ)
    (vTerm : MultiIndex d M → ℝ) {n : ℕ} (hn : n < N) :
    multiDimBackwardCoeffs h N M genInner vTerm n =
      multiDimGalerkinStep h M (genInner (n + 1))
        (multiDimBackwardCoeffs h N M genInner vTerm (n + 1)) := by
  have hsub : N - n = (N - (n + 1)) + 1 := by omega
  have hidx : N - (N - (n + 1)) = n + 1 := by omega
  simp only [multiDimBackwardCoeffs, hsub, multiDimBackwardAux, hidx]

/-- Truncated multi-dimensional value function approximation
`∑_m coeffs_m (∏_i g^{(i)}_{m_i}(x_i))`. -/
@[expose] def multiDimApproxValue {d : ℕ} (g : Fin d → ℕ → ℝ → ℝ) (M : Fin d → ℕ)
    (coeffs : MultiIndex d M → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ m : MultiIndex d M, coeffs m * tensorBasisFun g (fun i ↦ (m i).val) x

@[simp]
theorem multiDimApproxValue_apply {d : ℕ} (g : Fin d → ℕ → ℝ → ℝ) (M : Fin d → ℕ)
    (coeffs : MultiIndex d M → ℝ) (x : Fin d → ℝ) :
    multiDimApproxValue g M coeffs x =
      ∑ m : MultiIndex d M, coeffs m * tensorBasisFun g (fun i ↦ (m i).val) x := rfl

private theorem integrable_pi_fin_prod :
    ∀ {d : ℕ} {E : Fin d → Type*} [∀ i, MeasurableSpace (E i)]
      (μ : ∀ i : Fin d, Measure (E i)) [∀ i, SigmaFinite (μ i)]
      (h : ∀ i : Fin d, E i → ℝ),
      (∀ i : Fin d, Integrable (h i) (μ i)) →
      Integrable (fun y : ∀ i : Fin d, E i ↦ ∏ i : Fin d, h i (y i)) (Measure.pi μ)
  | 0, _, _, μ, _, _, _ => by
      have : ∀ i : Fin 0, IsFiniteMeasure (μ i) := fun i ↦ Fin.elim0 i
      simp
  | d + 1, E, instM, μ, instSF, h, hh => by
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (α := E) μ 0
      let E' : Fin d → Type _ := fun j ↦ E (Fin.succAbove 0 j)
      let μ' : ∀ j : Fin d, Measure (E' j) := fun j ↦ μ (Fin.succAbove 0 j)
      let h' : ∀ j : Fin d, E' j → ℝ := fun j x ↦ h (Fin.succAbove 0 j) x
      have hprod : Integrable
          (fun p : E 0 × (∀ j : Fin d, E' j) ↦ h 0 p.1 * ∏ j : Fin d, h' j (p.2 j))
          ((μ 0).prod (Measure.pi μ')) :=
        (hh 0).mul_prod (integrable_pi_fin_prod μ' h' fun j ↦ hh (Fin.succAbove 0 j))
      rw [← hmp.symm.integrable_comp_emb
        (MeasurableEquiv.piFinSuccAbove E 0).symm.measurableEmbedding]
      convert hprod using 1
      ext p
      dsimp only [Function.comp_apply]
      rw [Fin.prod_univ_succAbove
        (fun i ↦ h i ((MeasurableEquiv.piFinSuccAbove E 0).symm p i)) 0]
      change h 0 (Fin.insertNth 0 p.1 p.2 0) *
          ∏ j : Fin d, h (Fin.succAbove 0 j) (Fin.insertNth 0 p.1 p.2 (Fin.succAbove 0 j)) =
        h 0 p.1 * ∏ j : Fin d, h' j (p.2 j)
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, h']

private theorem integrable_tensorBasisFun_mul {d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (g : Fin d → ℕ → ℝ → ℝ)
    (hmem : ∀ (i : Fin d) (k : ℕ), MemLp (g i k) 2 (μ i))
    (k m : Fin d → ℕ) :
    Integrable (fun x ↦ tensorBasisFun g k x * tensorBasisFun g m x) (Measure.pi μ) := by
  have hprod :
      (fun x : Fin d → ℝ ↦ tensorBasisFun g k x * tensorBasisFun g m x) =
      fun x ↦ ∏ i : Fin d, (g i (k i) (x i) * g i (m i) (x i)) := by
    ext x
    simp only [tensorBasisFun_apply, Finset.prod_mul_distrib]
  rw [hprod]
  exact integrable_pi_fin_prod μ (fun i y ↦ g i (k i) y * g i (m i) y) fun i ↦
    (hmem i (k i)).integrable_mul (hmem i (m i))

/-- Orthonormal coefficient recovery in `d` dimensions: integrating `multiDimApproxValue g M coeffs`
against the tensor basis function at multi-index `m` with respect to the product measure
`Measure.pi μ` recovers `coeffs m`. -/
theorem multiDimApproxValue_orthonormal_coeff {d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (g : Fin d → ℕ → ℝ → ℝ)
    (hmem : ∀ (i : Fin d) (k : ℕ), MemLp (g i k) 2 (μ i))
    (hortho : ∀ (i : Fin d) (a b : ℕ), ∫ x, g i a x * g i b x ∂μ i = if a = b then 1 else 0)
    (M : Fin d → ℕ) (coeffs : MultiIndex d M → ℝ) (m : MultiIndex d M) :
    ∫ x, multiDimApproxValue g M coeffs x *
      tensorBasisFun g (fun i ↦ (m i).val) x ∂Measure.pi μ = coeffs m := by
  have hrewr :
      (fun x ↦ multiDimApproxValue g M coeffs x * tensorBasisFun g (fun i ↦ (m i).val) x) =
      fun x ↦ ∑ k : MultiIndex d M,
        coeffs k * (tensorBasisFun g (fun i ↦ (k i).val) x *
          tensorBasisFun g (fun i ↦ (m i).val) x) := by
    ext x
    simp only [multiDimApproxValue_apply, Finset.sum_mul, mul_assoc]
  rw [hrewr, MeasureTheory.integral_finsetSum]
  · simp_rw [MeasureTheory.integral_const_mul, tensorBasisFun_orthonormal μ g hortho]
    have hiff : ∀ k : MultiIndex d M,
        ((fun i ↦ (k i).val) = (fun i ↦ (m i).val)) ↔ k = m := fun k ↦
      ⟨fun h ↦ funext fun i ↦ Fin.ext (congrFun h i), fun h ↦ h ▸ rfl⟩
    simp [hiff]
  · intro k _
    exact (integrable_tensorBasisFun_mul μ g hmem
      (fun i ↦ (k i).val) (fun i ↦ (m i).val)).const_mul (coeffs k)

/-- Finite-rank Parseval identity in `L^2(Measure.pi μ)` for `multiDimApproxValue`: the squared
`L^2` norm of `∑_m coeffs_m (∏_i g^{(i)}_{m_i})` equals `∑_m (coeffs_m)^2`. -/
theorem multiDimApproxValue_l2_parseval {d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (g : Fin d → ℕ → ℝ → ℝ)
    (hmem : ∀ (i : Fin d) (k : ℕ), MemLp (g i k) 2 (μ i))
    (hortho : ∀ (i : Fin d) (a b : ℕ), ∫ x, g i a x * g i b x ∂μ i = if a = b then 1 else 0)
    (M : Fin d → ℕ) (coeffs : MultiIndex d M → ℝ) :
    ∫ x, multiDimApproxValue g M coeffs x * multiDimApproxValue g M coeffs x ∂Measure.pi μ =
      ∑ m : MultiIndex d M, coeffs m ^ 2 := by
  have hint_prod : ∀ k : MultiIndex d M,
      Integrable (fun x ↦ coeffs k *
        (tensorBasisFun g (fun i ↦ (k i).val) x * multiDimApproxValue g M coeffs x))
        (Measure.pi μ) := by
    intro k
    have hsum_int :
        Integrable
          (fun x ↦ coeffs k * ∑ m : MultiIndex d M,
            coeffs m * (tensorBasisFun g (fun i ↦ (k i).val) x *
              tensorBasisFun g (fun i ↦ (m i).val) x))
          (Measure.pi μ) :=
      (integrable_finsetSum Finset.univ fun m _ ↦
        (integrable_tensorBasisFun_mul μ g hmem
          (fun i ↦ (k i).val) (fun i ↦ (m i).val)).const_mul (coeffs m)).const_mul (coeffs k)
    convert hsum_int using 1
    ext x
    simp only [multiDimApproxValue_apply, Finset.mul_sum, mul_left_comm]
  have hrewr :
      (fun x ↦ multiDimApproxValue g M coeffs x * multiDimApproxValue g M coeffs x) =
      fun x ↦ ∑ k : MultiIndex d M,
        coeffs k * (tensorBasisFun g (fun i ↦ (k i).val) x * multiDimApproxValue g M coeffs x) := by
    ext x
    calc multiDimApproxValue g M coeffs x * multiDimApproxValue g M coeffs x
        = (∑ k : MultiIndex d M, coeffs k * tensorBasisFun g (fun i ↦ (k i).val) x) *
            multiDimApproxValue g M coeffs x := by
            rw [multiDimApproxValue_apply]
      _ = ∑ k : MultiIndex d M,
            coeffs k *
              (tensorBasisFun g (fun i ↦ (k i).val) x * multiDimApproxValue g M coeffs x) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrewr, MeasureTheory.integral_finsetSum _ fun k _ ↦ hint_prod k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MeasureTheory.integral_const_mul]
  have hcomm :
      (∫ x, tensorBasisFun g (fun i ↦ (k i).val) x *
        multiDimApproxValue g M coeffs x ∂Measure.pi μ) =
      ∫ x, multiDimApproxValue g M coeffs x *
        tensorBasisFun g (fun i ↦ (k i).val) x ∂Measure.pi μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  rw [hcomm, multiDimApproxValue_orthonormal_coeff μ g hmem hortho M coeffs k, sq]

end MultiDimBackwardAlgorithm

end Papers.arxiv_2202_12745
