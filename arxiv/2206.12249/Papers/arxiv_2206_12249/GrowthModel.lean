module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Bernard, "Loskot-Rudnicki's
   inequality and General Relative Entropy inequality for Cauchy problems preserving
   positivity", arXiv:2206.12249 (v1), https://arxiv.org/abs/2206.12249. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2206_12249.CsiszarEntropy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Growth-Fragmentation Models and General Relative Entropy

This module formalizes the growth-fragmentation Cauchy problem, its formal dual equation,
weighted conservation law, and General Relative Entropy (GRE) monotonicity in Lean with standard
axioms for Étienne Bernard, *"Loskot-Rudnicki's inequality and General Relative Entropy
inequality for Cauchy problems preserving positivity"*, `arXiv:2206.12249v1`, Section 3.1
(`\label{growthmodel}`, lines 204–235):

1. **Weighted growth measure $L^1(\psi(x)\, dx)$ on $(0, \infty)$**:
   - `weightedGrowthMeasure`, `sigmaFinite_weightedGrowthMeasure`,
     `integral_weightedGrowthMeasure_eq`, `integrable_weightedGrowthMeasure_iff`,
     `memLp_one_weightedGrowthMeasure_iff`.
2. **Mass-conservative fragmentation operator and formal dual**:
   - `fragmentationOp`, `dualFragmentationOp`, `integral_fragmentationOp_eq_zero`,
     `integral_fragmentationOp_mul_eq`.
3. **Growth drift operator, integration-by-parts duality, and PDE conservation**:
   - `driftOp`, `dualDriftOp`, `integral_driftOp_mul_eq`,
     `hasDerivAt_integral_growth_mul`, `integral_mul_eq_of_growthPDE`.
4. **Weighted conservation and GRE monotonicity**:
   - `GrowthWeightedConservation`, `isStochasticOperator_of_growthWeightedConservation`,
     `GrowthWeightedConservation.integral_mul_eq`, `growthModel_relativeEntropy_le`,
     `growthModel_relativeEntropyReal_le`, `growthModel_relativeEntropyReal_eq_integral_mul_div`,
     `growthModel_integral_weighted_mul_div_le`, `growthModel_relativeEntropy_le_initial`,
     `growthModel_relativeEntropyReal_le_initial`, `IsGrowthEvolutionFamily`,
     `growthModel_relativeEntropy_antitoneOn`,
     `growthModel_relativeEntropy_stationary_antitoneOn`.
5. **Concrete non-vacuity witnesses on $(0, \infty)$**:
   - Uniform binary fragmentation kernel `uniformBinaryKernel` with stationary positive dual
     eigenfunction $\psi(t, x) = x$, linear growth drift $(v(x), w(x)) = (x, 1)$, and the exact
     scaling evolution family `growthScalingOp` solving $\partial_t n + \partial_x(x n) + n = 0$
     and preserving $\int_0^\infty n(x) x\, dx$.

## Main declarations

- Weighted measure & operators: `weightedGrowthMeasure`, `sigmaFinite_weightedGrowthMeasure`,
  `integral_weightedGrowthMeasure_eq`, `integrable_weightedGrowthMeasure_iff`,
  `memLp_one_weightedGrowthMeasure_iff`, `fragmentationOp`, `dualFragmentationOp`,
  `integral_fragmentationOp_eq_zero`, `integral_fragmentationOp_mul_eq`, `driftOp`,
  `dualDriftOp`, `integral_driftOp_mul_eq`, `hasDerivAt_integral_growth_mul`,
  `integral_mul_eq_of_growthPDE`.
- Conservation & GRE monotonicity: `GrowthWeightedConservation`,
  `isStochasticOperator_of_growthWeightedConservation`, `growthModel_relativeEntropy_le`,
  `growthModel_relativeEntropyReal_le`, `growthModel_relativeEntropyReal_eq_integral_mul_div`,
  `growthModel_integral_weighted_mul_div_le`, `growthModel_relativeEntropy_le_initial`,
  `growthModel_relativeEntropyReal_le_initial`, `IsGrowthEvolutionFamily`,
  `growthModel_relativeEntropy_antitoneOn`, `growthModel_relativeEntropy_stationary_antitoneOn`.
- Non-vacuity witnesses: `uniformBinaryKernel`, `dualFragmentationOp_uniformBinaryKernel_id`,
  `dualDriftOp_linear_id`, `growthScalingOp`, `growthScalingRaw_hasDerivAt_pde`,
  `growthModel_nonvacuity_witness`, `growthModel_pde_nonvacuity_witness`.

## Source correspondence

- `GREArXiv.tex`, Section 3.1 (`\label{growthmodel}`, lines
  204–235):
  - Growth-fragmentation PDE (`\label{growtheq}`, lines 207–222): `fragmentationOp`,
    `integral_fragmentationOp_eq_zero`, `driftOp`, `growthScalingRaw_hasDerivAt_pde`.
  - Formal dual equation (lines 223–226): `dualFragmentationOp`,
    `integral_fragmentationOp_mul_eq`, `dualDriftOp`, `integral_driftOp_mul_eq`.
  - Weighted space $L^1(\psi(t, x)\, dx)$ and weighted conservation (`\label{conservative}`,
    lines 227–232): `weightedGrowthMeasure`, `sigmaFinite_weightedGrowthMeasure`,
    `integral_weightedGrowthMeasure_eq`, `hasDerivAt_integral_growth_mul`,
    `integral_mul_eq_of_growthPDE`, `GrowthWeightedConservation`,
    `isStochasticOperator_of_growthWeightedConservation`.
  - Decreasing of General Relative Entropy (`eq. (1.3)` of Michel–Mischler–Perthame 2005, lines
    232–235): `growthModel_relativeEntropy_le`, `growthModel_relativeEntropyReal_le`,
    `growthModel_relativeEntropyReal_eq_integral_mul_div`,
    `growthModel_integral_weighted_mul_div_le`, `growthModel_relativeEntropy_le_initial`,
    `growthModel_relativeEntropyReal_le_initial`, `IsGrowthEvolutionFamily`,
    `growthModel_relativeEntropy_antitoneOn`, `growthModel_relativeEntropy_stationary_antitoneOn`.

## Source notes

- `GREArXiv.tex:225` prints the adjoint drift in the dual equation
  with the star omitted ($-\partial_t \psi + \mathcal{D}_0 \psi = \mathcal{F}^* \psi$), whereas
  the weighted conservation law eq. (2) requires the formal adjoint
  $\mathcal{D}_0^* \psi = -v(x)\partial_x \psi + w(t, x)\psi$ as in Michel–Mischler–Perthame
  (2005), formalized here as `dualDriftOp`.
-/

public noncomputable section

namespace Papers.arxiv_2206_12249

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### Weighted Growth Measure $L^1(\psi(x)\, dx)$ on $(0, \infty)$ -/

section WeightedMeasure

/-- Weighted Lebesgue measure $\psi(x)\, dx$ on $(0, \infty)$ associated to a dual weight
`ψ : ℝ → ℝ`. -/
@[expose] def weightedGrowthMeasure (ψ : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (ψ x))

/-- Defining identity for `weightedGrowthMeasure`. -/
theorem weightedGrowthMeasure_def (ψ : ℝ → ℝ) :
    weightedGrowthMeasure ψ =
      (volume.restrict (Set.Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (ψ x)) := rfl

/-- For every weight `ψ : ℝ → ℝ`, `weightedGrowthMeasure ψ` is $\sigma$-finite because
`ENNReal.ofReal (ψ x) ≠ ∞` everywhere on $\mathbb{R}$. -/
instance sigmaFinite_weightedGrowthMeasure (ψ : ℝ → ℝ) :
    SigmaFinite (weightedGrowthMeasure ψ) :=
  SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top

/-- Integration against `weightedGrowthMeasure ψ` equals weighted Lebesgue integration over
`(0, ∞)` whenever `ψ` is measurable and almost everywhere nonnegative on `(0, ∞)`. -/
theorem integral_weightedGrowthMeasure_eq {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ ψ x) (f : ℝ → ℝ) :
    ∫ x, f x ∂weightedGrowthMeasure ψ = ∫ x in Set.Ioi 0, f x * ψ x := by
  rw [weightedGrowthMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hψ_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hψ_nonneg] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]

/-- Integrability with respect to `weightedGrowthMeasure ψ` is equivalent to weighted
`IntegrableOn` over `(0, ∞)` when `ψ` is measurable and a.e. nonnegative on `(0, ∞)`. -/
theorem integrable_weightedGrowthMeasure_iff {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ ψ x) (f : ℝ → ℝ) :
    Integrable f (weightedGrowthMeasure ψ) ↔
      IntegrableOn (fun x ↦ f x * ψ x) (Set.Ioi 0) := by
  rw [weightedGrowthMeasure_def,
    integrable_withDensity_iff hψ_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr
    (hψ_nonneg.mono fun x hx ↦ congrArg (f x * ·) (ENNReal.toReal_ofReal hx))

/-- Membership in `Lp ℝ 1 (weightedGrowthMeasure ψ)` is equivalent to weighted `IntegrableOn`
over `(0, ∞)` when `ψ` is measurable and a.e. nonnegative on `(0, ∞)`. -/
theorem memLp_one_weightedGrowthMeasure_iff {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ ψ x) (f : ℝ → ℝ) :
    MemLp f 1 (weightedGrowthMeasure ψ) ↔
      IntegrableOn (fun x ↦ f x * ψ x) (Set.Ioi 0) := by
  rw [memLp_one_iff_integrable]
  exact integrable_weightedGrowthMeasure_iff hψ_meas hψ_nonneg f

end WeightedMeasure

/-! ### Mass-Conservative Fragmentation Operator and Formal Dual -/

section FragmentationOperator

/-- Fragmentation operator $(\mathcal{F} n)(x) = \int_0^\infty b(y, x) n(y)\, dy - n(x) B(x)$
on $(0, \infty)$ (eq., lines 217–218). -/
@[expose] def fragmentationOp (b : ℝ → ℝ → ℝ) (B : ℝ → ℝ) (n : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ y in Set.Ioi 0, b y x * n y) - n x * B x

/-- Defining identity for `fragmentationOp`. -/
theorem fragmentationOp_def (b : ℝ → ℝ → ℝ) (B : ℝ → ℝ) (n : ℝ → ℝ) (x : ℝ) :
    fragmentationOp b B n x = (∫ y in Set.Ioi 0, b y x * n y) - n x * B x := rfl

/-- Pointwise evaluation of `fragmentationOp`. -/
@[simp, grind =] theorem fragmentationOp_apply (b : ℝ → ℝ → ℝ) (B : ℝ → ℝ) (n : ℝ → ℝ) (x : ℝ) :
    fragmentationOp b B n x = (∫ y in Set.Ioi 0, b y x * n y) - n x * B x := rfl

/-- Formal dual fragmentation operator
$(\mathcal{F}^* \psi)(y) = \int_0^\infty b(y, x) \psi(x)\, dx - B(y) \psi(y)$ on $(0, \infty)$
(line 225). -/
@[expose] def dualFragmentationOp (b : ℝ → ℝ → ℝ) (B : ℝ → ℝ) (ψ : ℝ → ℝ) (y : ℝ) : ℝ :=
  (∫ x in Set.Ioi 0, b y x * ψ x) - B y * ψ y

/-- Defining identity for `dualFragmentationOp`. -/
theorem dualFragmentationOp_def (b : ℝ → ℝ → ℝ) (B : ℝ → ℝ) (ψ : ℝ → ℝ) (y : ℝ) :
    dualFragmentationOp b B ψ y = (∫ x in Set.Ioi 0, b y x * ψ x) - B y * ψ y := rfl

/-- Pointwise evaluation of `dualFragmentationOp`. -/
@[simp, grind =] theorem dualFragmentationOp_apply (b : ℝ → ℝ → ℝ) (B : ℝ → ℝ) (ψ : ℝ → ℝ)
    (y : ℝ) :
    dualFragmentationOp b B ψ y = (∫ x in Set.Ioi 0, b y x * ψ x) - B y * ψ y := rfl

/-- **Mass conservation for the fragmentation operator**: if $\int_0^\infty b(y, x)\, dx = B(y)$
for all $y > 0$, then under Fubini integrability on $(0, \infty)^2$,
$\int_0^\infty (\mathcal{F} n)(x)\, dx = 0$. -/
theorem integral_fragmentationOp_eq_zero {b : ℝ → ℝ → ℝ} {B n : ℝ → ℝ}
    (hb_cons : ∀ y ∈ Set.Ioi (0 : ℝ), ∫ x in Set.Ioi 0, b y x = B y)
    (hint_prod : Integrable (Function.uncurry fun x y ↦ b y x * n y)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))))
    (hint_gain : IntegrableOn (fun x ↦ ∫ y in Set.Ioi 0, b y x * n y) (Set.Ioi 0))
    (hint_loss : IntegrableOn (fun x ↦ n x * B x) (Set.Ioi 0)) :
    ∫ x in Set.Ioi 0, fragmentationOp b B n x = 0 := by
  have hsub : ∫ x in Set.Ioi 0, fragmentationOp b B n x =
      (∫ x in Set.Ioi 0, ∫ y in Set.Ioi 0, b y x * n y) -
        ∫ x in Set.Ioi 0, n x * B x :=
    integral_sub hint_gain hint_loss
  have hswap : (∫ x in Set.Ioi 0, ∫ y in Set.Ioi 0, b y x * n y) =
      ∫ y in Set.Ioi 0, n y * B y := by
    rw [MeasureTheory.integral_integral_swap hint_prod]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [integral_mul_const, hb_cons y hy, mul_comm]
  rw [hsub, hswap, sub_self]

/-- **$L^2((0, \infty))$ duality between `fragmentationOp` and `dualFragmentationOp`**:
$\int_0^\infty (\mathcal{F} n)(x) \psi(x)\, dx = \int_0^\infty n(y) (\mathcal{F}^* \psi)(y)\, dy$
under Fubini integrability on $(0, \infty)^2$. -/
theorem integral_fragmentationOp_mul_eq {b : ℝ → ℝ → ℝ} {B n ψ : ℝ → ℝ}
    (hint_prod : Integrable (Function.uncurry fun x y ↦ b y x * n y * ψ x)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))))
    (hint_gain : IntegrableOn (fun x ↦ (∫ y in Set.Ioi 0, b y x * n y) * ψ x) (Set.Ioi 0))
    (hint_loss : IntegrableOn (fun x ↦ (n x * B x) * ψ x) (Set.Ioi 0))
    (hint_dual_gain : IntegrableOn (fun y ↦ n y * ∫ x in Set.Ioi 0, b y x * ψ x) (Set.Ioi 0))
    (hint_dual_loss : IntegrableOn (fun y ↦ n y * (B y * ψ y)) (Set.Ioi 0)) :
    ∫ x in Set.Ioi 0, fragmentationOp b B n x * ψ x =
      ∫ y in Set.Ioi 0, n y * dualFragmentationOp b B ψ y := by
  have hlhs : ∫ x in Set.Ioi 0, fragmentationOp b B n x * ψ x =
      (∫ x in Set.Ioi 0, (∫ y in Set.Ioi 0, b y x * n y) * ψ x) -
        ∫ x in Set.Ioi 0, (n x * B x) * ψ x :=
    (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      simp [sub_mul]).trans (integral_sub hint_gain hint_loss)
  have hrhs : ∫ y in Set.Ioi 0, n y * dualFragmentationOp b B ψ y =
      (∫ y in Set.Ioi 0, n y * ∫ x in Set.Ioi 0, b y x * ψ x) -
        ∫ y in Set.Ioi 0, n y * (B y * ψ y) :=
    (setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
      simp [mul_sub]).trans (integral_sub hint_dual_gain hint_dual_loss)
  have hgain : (∫ x in Set.Ioi 0, (∫ y in Set.Ioi 0, b y x * n y) * ψ x) =
      ∫ y in Set.Ioi 0, n y * ∫ x in Set.Ioi 0, b y x * ψ x := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ (integral_mul_const _ _).symm),
      MeasureTheory.integral_integral_swap hint_prod]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    exact (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring).trans
      (integral_const_mul _ _)
  have hloss : (∫ x in Set.Ioi 0, (n x * B x) * ψ x) =
      ∫ y in Set.Ioi 0, n y * (B y * ψ y) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
  rw [hlhs, hrhs, hgain, hloss]

end FragmentationOperator

/-! ### Growth Drift Operator and Integration-by-Parts Duality -/

section DriftOperator

/-- Growth drift operator $(\mathcal{D}_0 n)(x) = \partial_x(v(x) n(x)) + w(x) n(x)$ on
$(0, \infty)$ (eq., line 221). -/
@[expose] def driftOp (v w n : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun y ↦ v y * n y) x + w x * n x

/-- Defining identity for `driftOp`. -/
theorem driftOp_def (v w n : ℝ → ℝ) (x : ℝ) :
    driftOp v w n x = deriv (fun y ↦ v y * n y) x + w x * n x := rfl

/-- Pointwise evaluation of `driftOp`. -/
@[simp, grind =] theorem driftOp_apply (v w n : ℝ → ℝ) (x : ℝ) :
    driftOp v w n x = deriv (fun y ↦ v y * n y) x + w x * n x := rfl

/-- Formal dual drift operator $(\mathcal{D}_0^* \psi)(x) = -v(x)\partial_x\psi(x) + w(x)\psi(x)$
on $(0, \infty)$ (line 225). -/
@[expose] def dualDriftOp (v w ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(v x * deriv ψ x) + w x * ψ x

/-- Defining identity for `dualDriftOp`. -/
theorem dualDriftOp_def (v w ψ : ℝ → ℝ) (x : ℝ) :
    dualDriftOp v w ψ x = -(v x * deriv ψ x) + w x * ψ x := rfl

/-- Pointwise evaluation of `dualDriftOp`. -/
@[simp, grind =] theorem dualDriftOp_apply (v w ψ : ℝ → ℝ) (x : ℝ) :
    dualDriftOp v w ψ x = -(v x * deriv ψ x) + w x * ψ x := rfl

/-- **Integration-by-parts duality between `driftOp` and `dualDriftOp` on $(0, \infty)$**:
under differentiability on `(0, ∞)` and vanishing boundary flux $(v n \psi)(0^+) = 0$ and
$\lim_{x \to +\infty} (v n \psi)(x) = 0$,
$\int_0^\infty (\mathcal{D}_0 n) \psi\, dx = \int_0^\infty n (\mathcal{D}_0^* \psi)\, dx$. -/
theorem integral_driftOp_mul_eq {v w n ψ dvn dψ : ℝ → ℝ}
    (hvn : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun y ↦ v y * n y) (dvn x) x)
    (hψ : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt ψ (dψ x) x)
    (hcont0 : ContinuousWithinAt (fun x ↦ (v x * n x) * ψ x) (Set.Ici 0) 0)
    (hzero0 : (v 0 * n 0) * ψ 0 = 0)
    (htendsto : Filter.Tendsto (fun x ↦ (v x * n x) * ψ x) Filter.atTop (nhds 0))
    (hint_prod : IntegrableOn (fun x ↦ dvn x * ψ x + (v x * n x) * dψ x) (Set.Ioi 0))
    (hint_dvn_ψ : IntegrableOn (fun x ↦ dvn x * ψ x) (Set.Ioi 0))
    (hint_vn_dψ : IntegrableOn (fun x ↦ (v x * n x) * dψ x) (Set.Ioi 0))
    (hint_wnψ : IntegrableOn (fun x ↦ (w x * n x) * ψ x) (Set.Ioi 0)) :
    ∫ x in Set.Ioi 0, driftOp v w n x * ψ x =
      ∫ x in Set.Ioi 0, n x * dualDriftOp v w ψ x := by
  have hibp : (∫ x in Set.Ioi 0, dvn x * ψ x) + (∫ x in Set.Ioi 0, (v x * n x) * dψ x) = 0 := by
    rw [← integral_add hint_dvn_ψ hint_vn_dψ,
      MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont0
        (fun x hx ↦ (hvn x hx).mul (hψ x hx)) hint_prod htendsto,
      hzero0, sub_self]
  have hdvn_eq : ∫ x in Set.Ioi 0, dvn x * ψ x = ∫ x in Set.Ioi 0, n x * -(v x * dψ x) := by
    rw [eq_neg_of_add_eq_zero_left hibp, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
  have h1 : ∫ x in Set.Ioi 0, driftOp v w n x * ψ x =
      (∫ x in Set.Ioi 0, dvn x * ψ x) + ∫ x in Set.Ioi 0, (w x * n x) * ψ x :=
    (setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [driftOp_apply, (hvn x hx).deriv, add_mul]).trans (integral_add hint_dvn_ψ hint_wnψ)
  have h2 : ∫ x in Set.Ioi 0, n x * dualDriftOp v w ψ x =
      (∫ x in Set.Ioi 0, n x * -(v x * dψ x)) + ∫ x in Set.Ioi 0, (w x * n x) * ψ x := by
    have hint1 : IntegrableOn (fun x ↦ n x * -(v x * dψ x)) (Set.Ioi 0) :=
      hint_vn_dψ.neg.congr_fun (fun x _ ↦ by rw [Pi.neg_apply]; ring) measurableSet_Ioi
    have hint2 : IntegrableOn (fun x ↦ n x * (w x * ψ x)) (Set.Ioi 0) :=
      hint_wnψ.congr_fun (fun x _ ↦ by ring) measurableSet_Ioi
    refine (setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [dualDriftOp_apply, (hψ x hx).deriv, mul_add]).trans ?_
    rw [integral_add hint1 hint2]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
  rw [h1, h2, hdvn_eq]

end DriftOperator

/-! ### Time-Derivative Vanishing and Weighted Conservation from PDE + Dual PDE -/

section GrowthPDEConservation

/-- **Instantaneous weighted conservation from the growth PDE and formal dual PDE**:
if `n` solves $\partial_t n + \mathcal{D}_0 n = \mathcal{F} n$ and $\psi$
solves $-\partial_t \psi + \mathcal{D}_0^* \psi = \mathcal{F}^* \psi$ on $(0, \infty)$ at time
`t`, under dominated differentiation under the integral sign and Fubini/integration-by-parts
duality, then $\frac{d}{ds}\big|_{s = t} \int_0^\infty n(s, x) \psi(s, x)\, dx = 0$. -/
theorem hasDerivAt_integral_growth_mul {b : ℝ → ℝ → ℝ → ℝ} {B : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {n ψ dt_n dt_ψ dvn dψ : ℝ → ℝ → ℝ} {t : ℝ}
    (hpde_n : ∀ᵐ x ∂volume.restrict (Set.Ioi 0),
      dt_n t x + driftOp v (w t) (n t) x = fragmentationOp (b t) (B t) (n t) x)
    (hpde_ψ : ∀ᵐ x ∂volume.restrict (Set.Ioi 0),
      -dt_ψ t x + dualDriftOp v (w t) (ψ t) x = dualFragmentationOp (b t) (B t) (ψ t) x)
    (hvn : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun y ↦ v y * n t y) (dvn t x) x)
    (hψ : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (ψ t) (dψ t x) x)
    (hcont0 : ContinuousWithinAt (fun x ↦ (v x * n t x) * ψ t x) (Set.Ici 0) 0)
    (hzero0 : (v 0 * n t 0) * ψ t 0 = 0)
    (htendsto : Filter.Tendsto (fun x ↦ (v x * n t x) * ψ t x) Filter.atTop (nhds 0))
    (hint_frag_prod : Integrable (Function.uncurry fun x y ↦ b t y x * n t y * ψ t x)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))))
    (hint_frag_gain : IntegrableOn (fun x ↦ (∫ y in Set.Ioi 0, b t y x * n t y) * ψ t x)
      (Set.Ioi 0))
    (hint_frag_loss : IntegrableOn (fun x ↦ (n t x * B t x) * ψ t x) (Set.Ioi 0))
    (hint_dual_gain : IntegrableOn (fun y ↦ n t y * ∫ x in Set.Ioi 0, b t y x * ψ t x)
      (Set.Ioi 0))
    (hint_dual_loss : IntegrableOn (fun y ↦ n t y * (B t y * ψ t y)) (Set.Ioi 0))
    (hint_dvn_ψ : IntegrableOn (fun x ↦ dvn t x * ψ t x) (Set.Ioi 0))
    (hint_vn_dψ : IntegrableOn (fun x ↦ (v x * n t x) * dψ t x) (Set.Ioi 0))
    (hint_wnψ : IntegrableOn (fun x ↦ (w t x * n t x) * ψ t x) (Set.Ioi 0))
    {s_nhds : Set ℝ} {bound : ℝ → ℝ}
    (hs_nhds : s_nhds ∈ 𝓝 t)
    (hF_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun x ↦ n s x * ψ s x) (volume.restrict (Set.Ioi 0)))
    (hF_int : IntegrableOn (fun x ↦ n t x * ψ t x) (Set.Ioi 0))
    (h_bound : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), ∀ s ∈ s_nhds,
      ‖dt_n s x * ψ s x + n s x * dt_ψ s x‖ ≤ bound x)
    (hbound_int : IntegrableOn bound (Set.Ioi 0))
    (h_diff_n : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), ∀ s ∈ s_nhds,
      HasDerivAt (fun r ↦ n r x) (dt_n s x) s)
    (h_diff_ψ : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), ∀ s ∈ s_nhds,
      HasDerivAt (fun r ↦ ψ r x) (dt_ψ s x) s) :
    HasDerivAt (fun s ↦ ∫ x in Set.Ioi 0, n s x * ψ s x) 0 t := by
  let g_frag_n : ℝ → ℝ := fun x ↦ fragmentationOp (b t) (B t) (n t) x * ψ t x
  let g_frag_ψ : ℝ → ℝ := fun x ↦ n t x * dualFragmentationOp (b t) (B t) (ψ t) x
  let g_drift_n : ℝ → ℝ := fun x ↦ driftOp v (w t) (n t) x * ψ t x
  let g_drift_ψ : ℝ → ℝ := fun x ↦ n t x * dualDriftOp v (w t) (ψ t) x
  have hint_g_frag_n : IntegrableOn g_frag_n (Set.Ioi 0) :=
    (hint_frag_gain.sub hint_frag_loss).congr_fun
      (fun x _ ↦ by dsimp only [g_frag_n, Pi.sub_apply]; rw [fragmentationOp_apply, sub_mul])
      measurableSet_Ioi
  have hint_g_frag_ψ : IntegrableOn g_frag_ψ (Set.Ioi 0) :=
    (hint_dual_gain.sub hint_dual_loss).congr_fun
      (fun x _ ↦ by dsimp only [g_frag_ψ, Pi.sub_apply]; rw [dualFragmentationOp_apply, mul_sub])
      measurableSet_Ioi
  have hint_g_drift_n : IntegrableOn g_drift_n (Set.Ioi 0) :=
    (hint_dvn_ψ.add hint_wnψ).congr_fun
      (fun x hx ↦ by
        dsimp only [g_drift_n, Pi.add_apply]; rw [driftOp_apply, (hvn x hx).deriv, add_mul])
      measurableSet_Ioi
  have hint_g_drift_ψ : IntegrableOn g_drift_ψ (Set.Ioi 0) :=
    (hint_vn_dψ.neg.add hint_wnψ).congr_fun
      (fun x hx ↦ by
        dsimp only [g_drift_ψ, Pi.add_apply, Pi.neg_apply]
        rw [dualDriftOp_apply, (hψ x hx).deriv, mul_add]; ring)
      measurableSet_Ioi
  have hint_rhs : IntegrableOn
      (fun x ↦ (g_frag_n x - g_frag_ψ x) - (g_drift_n x - g_drift_ψ x)) (Set.Ioi 0) :=
    (hint_g_frag_n.sub hint_g_frag_ψ).sub (hint_g_drift_n.sub hint_g_drift_ψ)
  have hae_rhs : (fun x ↦ dt_n t x * ψ t x + n t x * dt_ψ t x) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun x ↦ (g_frag_n x - g_frag_ψ x) - (g_drift_n x - g_drift_ψ x) := by
    filter_upwards [hpde_n, hpde_ψ] with x hxn hxψ
    have h1 : dt_n t x = fragmentationOp (b t) (B t) (n t) x - driftOp v (w t) (n t) x :=
      eq_sub_of_add_eq hxn
    have h2 : dt_ψ t x =
        dualDriftOp v (w t) (ψ t) x - dualFragmentationOp (b t) (B t) (ψ t) x := by linarith
    rw [h1, h2]; dsimp only [g_frag_n, g_frag_ψ, g_drift_n, g_drift_ψ]; ring
  have hint_lhs : IntegrableOn (fun x ↦ dt_n t x * ψ t x + n t x * dt_ψ t x) (Set.Ioi 0) :=
    hint_rhs.congr_fun_ae hae_rhs.symm
  have h_diff_prod : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), ∀ s ∈ s_nhds,
      HasDerivAt (fun r ↦ n r x * ψ r x) (dt_n s x * ψ s x + n s x * dt_ψ s x) s := by
    filter_upwards [h_diff_n, h_diff_ψ] with x hxn hxψ s hs
    exact (hxn s hs).mul (hxψ s hs)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs_nhds hF_meas hF_int hint_lhs.aestronglyMeasurable h_bound hbound_int h_diff_prod).2
  have hint_zero : ∫ x in Set.Ioi 0, (dt_n t x * ψ t x + n t x * dt_ψ t x) = 0 := by
    rw [integral_congr_ae hae_rhs,
      integral_sub (f := fun x ↦ g_frag_n x - g_frag_ψ x) (g := fun x ↦ g_drift_n x - g_drift_ψ x)
        (hint_g_frag_n.sub hint_g_frag_ψ) (hint_g_drift_n.sub hint_g_drift_ψ),
      integral_sub hint_g_frag_n hint_g_frag_ψ,
      integral_sub hint_g_drift_n hint_g_drift_ψ]
    have hfrag_eq : ∫ x in Set.Ioi 0, g_frag_n x = ∫ x in Set.Ioi 0, g_frag_ψ x :=
      integral_fragmentationOp_mul_eq
        hint_frag_prod hint_frag_gain hint_frag_loss hint_dual_gain hint_dual_loss
    have hdrift_eq : ∫ x in Set.Ioi 0, g_drift_n x = ∫ x in Set.Ioi 0, g_drift_ψ x :=
      integral_driftOp_mul_eq hvn hψ hcont0 hzero0 htendsto
        (hint_dvn_ψ.add hint_vn_dψ) hint_dvn_ψ hint_vn_dψ hint_wnψ
    rw [hfrag_eq, hdrift_eq]
    linarith
  rwa [hint_zero] at hderiv

/-- **Weighted conservation law (`\label{conservative}`, eq. (2), line 230) from the PDE and
formal dual PDE**: if `(n, ψ)` solves the primal and dual growth-fragmentation equations on
`[0, T]` (`0 ≤ T`), then $\int_0^\infty n(t, x) \psi(t, x)\, dx = \int_0^\infty n(0, x)
\psi(0, x)\, dx$ for all $t \in [0, T]$. -/
theorem integral_mul_eq_of_growthPDE {b : ℝ → ℝ → ℝ → ℝ} {B : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {n ψ dt_n dt_ψ dvn dψ : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hpde_n : ∀ t ∈ Set.Icc 0 T, ∀ᵐ x ∂volume.restrict (Set.Ioi 0),
      dt_n t x + driftOp v (w t) (n t) x = fragmentationOp (b t) (B t) (n t) x)
    (hpde_ψ : ∀ t ∈ Set.Icc 0 T, ∀ᵐ x ∂volume.restrict (Set.Ioi 0),
      -dt_ψ t x + dualDriftOp v (w t) (ψ t) x = dualFragmentationOp (b t) (B t) (ψ t) x)
    (hvn : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun y ↦ v y * n t y) (dvn t x) x)
    (hψ : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (ψ t) (dψ t x) x)
    (hcont0 : ∀ t ∈ Set.Icc 0 T,
      ContinuousWithinAt (fun x ↦ (v x * n t x) * ψ t x) (Set.Ici 0) 0)
    (hzero0 : ∀ t ∈ Set.Icc 0 T, (v 0 * n t 0) * ψ t 0 = 0)
    (htendsto : ∀ t ∈ Set.Icc 0 T,
      Filter.Tendsto (fun x ↦ (v x * n t x) * ψ t x) Filter.atTop (nhds 0))
    (hint_frag_prod : ∀ t ∈ Set.Icc 0 T,
      Integrable (Function.uncurry fun x y ↦ b t y x * n t y * ψ t x)
        ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))))
    (hint_frag_gain : ∀ t ∈ Set.Icc 0 T,
      IntegrableOn (fun x ↦ (∫ y in Set.Ioi 0, b t y x * n t y) * ψ t x) (Set.Ioi 0))
    (hint_frag_loss : ∀ t ∈ Set.Icc 0 T,
      IntegrableOn (fun x ↦ (n t x * B t x) * ψ t x) (Set.Ioi 0))
    (hint_dual_gain : ∀ t ∈ Set.Icc 0 T,
      IntegrableOn (fun y ↦ n t y * ∫ x in Set.Ioi 0, b t y x * ψ t x) (Set.Ioi 0))
    (hint_dual_loss : ∀ t ∈ Set.Icc 0 T,
      IntegrableOn (fun y ↦ n t y * (B t y * ψ t y)) (Set.Ioi 0))
    (hint_dvn_ψ : ∀ t ∈ Set.Icc 0 T, IntegrableOn (fun x ↦ dvn t x * ψ t x) (Set.Ioi 0))
    (hint_vn_dψ : ∀ t ∈ Set.Icc 0 T, IntegrableOn (fun x ↦ (v x * n t x) * dψ t x) (Set.Ioi 0))
    (hint_wnψ : ∀ t ∈ Set.Icc 0 T, IntegrableOn (fun x ↦ (w t x * n t x) * ψ t x) (Set.Ioi 0))
    {s_nhds : ℝ → Set ℝ} {bound : ℝ → ℝ → ℝ}
    (hs_nhds : ∀ t ∈ Set.Icc 0 T, s_nhds t ∈ 𝓝 t)
    (hF_meas : ∀ t ∈ Set.Icc 0 T, ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun x ↦ n s x * ψ s x) (volume.restrict (Set.Ioi 0)))
    (hF_int : ∀ t ∈ Set.Icc 0 T, IntegrableOn (fun x ↦ n t x * ψ t x) (Set.Ioi 0))
    (h_bound : ∀ t ∈ Set.Icc 0 T, ∀ᵐ x ∂volume.restrict (Set.Ioi 0), ∀ s ∈ s_nhds t,
      ‖dt_n s x * ψ s x + n s x * dt_ψ s x‖ ≤ bound t x)
    (hbound_int : ∀ t ∈ Set.Icc 0 T, IntegrableOn (bound t) (Set.Ioi 0))
    (h_diff_n : ∀ t ∈ Set.Icc 0 T, ∀ᵐ x ∂volume.restrict (Set.Ioi 0), ∀ s ∈ s_nhds t,
      HasDerivAt (fun r ↦ n r x) (dt_n s x) s)
    (h_diff_ψ : ∀ t ∈ Set.Icc 0 T, ∀ᵐ x ∂volume.restrict (Set.Ioi 0), ∀ s ∈ s_nhds t,
      HasDerivAt (fun r ↦ ψ r x) (dt_ψ s x) s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∫ x in Set.Ioi 0, n t x * ψ t x = ∫ x in Set.Ioi 0, n 0 x * ψ 0 x := by
  have hderiv : ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ ∫ x in Set.Ioi 0, n r x * ψ r x) 0 (Set.Icc 0 T) s :=
    fun s hs ↦ (hasDerivAt_integral_growth_mul
      (hpde_n s hs) (hpde_ψ s hs) (hvn s hs) (hψ s hs)
      (hcont0 s hs) (hzero0 s hs) (htendsto s hs)
      (hint_frag_prod s hs) (hint_frag_gain s hs) (hint_frag_loss s hs)
      (hint_dual_gain s hs) (hint_dual_loss s hs)
      (hint_dvn_ψ s hs) (hint_vn_dψ s hs) (hint_wnψ s hs)
      (hs_nhds s hs) (hF_meas s hs) (hF_int s hs)
      (h_bound s hs) (hbound_int s hs) (h_diff_n s hs) (h_diff_ψ s hs)).hasDerivWithinAt
  have hle := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    hderiv (fun _ _ ↦ by simp) (Set.left_mem_Icc.mpr hT) ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

end GrowthPDEConservation

/-! ### Weighted Conservation and GRE Monotonicity -/

section WeightedConservationAndGRE

/-- Weighted conservation law `\label{conservative}` (eq. (2), line 230) for a positivity-preserving
evolution operator
`T : Lp ℝ 1 (weightedGrowthMeasure ψ₀) →L[ℝ] Lp ℝ 1 (weightedGrowthMeasure ψ₁)`:
for every nonnegative `n₀` in $L^1(\psi_0(x)\, dx)$, the weighted mass is preserved,
$\int_0^\infty (T n_0)(x) \psi_1(x)\, dx = \int_0^\infty n_0(x) \psi_0(x)\, dx$. -/
@[expose] def GrowthWeightedConservation (ψ₀ ψ₁ : ℝ → ℝ)
    (T : Lp ℝ 1 (weightedGrowthMeasure ψ₀) →L[ℝ] Lp ℝ 1 (weightedGrowthMeasure ψ₁)) : Prop :=
  (∀ n₀ : Lp ℝ 1 (weightedGrowthMeasure ψ₀), 0 ≤ n₀ → 0 ≤ T n₀) ∧
    ∀ n₀ : Lp ℝ 1 (weightedGrowthMeasure ψ₀), 0 ≤ n₀ →
      ∫ x in Set.Ioi 0, T n₀ x * ψ₁ x = ∫ x in Set.Ioi 0, n₀ x * ψ₀ x

/-- Defining identity for `GrowthWeightedConservation`. -/
theorem growthWeightedConservation_def (ψ₀ ψ₁ : ℝ → ℝ)
    (T : Lp ℝ 1 (weightedGrowthMeasure ψ₀) →L[ℝ] Lp ℝ 1 (weightedGrowthMeasure ψ₁)) :
    GrowthWeightedConservation ψ₀ ψ₁ T =
      ((∀ n₀ : Lp ℝ 1 (weightedGrowthMeasure ψ₀), 0 ≤ n₀ → 0 ≤ T n₀) ∧
        ∀ n₀ : Lp ℝ 1 (weightedGrowthMeasure ψ₀), 0 ≤ n₀ →
          ∫ x in Set.Ioi 0, T n₀ x * ψ₁ x = ∫ x in Set.Ioi 0, n₀ x * ψ₀ x) := rfl

/-- Defining equivalence for `GrowthWeightedConservation`. -/
@[simp, grind =] theorem growthWeightedConservation_iff (ψ₀ ψ₁ : ℝ → ℝ)
    (T : Lp ℝ 1 (weightedGrowthMeasure ψ₀) →L[ℝ] Lp ℝ 1 (weightedGrowthMeasure ψ₁)) :
    GrowthWeightedConservation ψ₀ ψ₁ T ↔
      (∀ n₀ : Lp ℝ 1 (weightedGrowthMeasure ψ₀), 0 ≤ n₀ → 0 ≤ T n₀) ∧
        ∀ n₀ : Lp ℝ 1 (weightedGrowthMeasure ψ₀), 0 ≤ n₀ →
          ∫ x in Set.Ioi 0, T n₀ x * ψ₁ x = ∫ x in Set.Ioi 0, n₀ x * ψ₀ x := Iff.rfl

private lemma norm_eq_integral_mul_of_nonneg_weighted {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ ψ x)
    {u : Lp ℝ 1 (weightedGrowthMeasure ψ)} (hu : 0 ≤ u) :
    ‖u‖ = ∫ x in Set.Ioi 0, u x * ψ x := by
  rw [MeasureTheory.L1.norm_eq_integral_norm, ← integral_weightedGrowthMeasure_eq hψ_meas hψ_nonneg]
  refine integral_congr_ae ?_
  filter_upwards [(Lp.coeFn_le 0 u).mpr hu,
    Lp.coeFn_zero ℝ 1 (weightedGrowthMeasure ψ)] with x hx h0
  rw [h0, Pi.zero_apply] at hx
  exact Real.norm_of_nonneg hx

/-- **Stochasticity of the growth evolution operator** (line 232): any positivity-preserving
bounded linear operator `T` between weighted $L^1$ spaces satisfying `GrowthWeightedConservation`
is a stochastic operator (`IsStochasticOperator T`). -/
theorem isStochasticOperator_of_growthWeightedConservation {ψ₀ ψ₁ : ℝ → ℝ}
    (hψ₀_meas : Measurable ψ₀) (hψ₀_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ ψ₀ x)
    (hψ₁_meas : Measurable ψ₁) (hψ₁_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ ψ₁ x)
    {T : Lp ℝ 1 (weightedGrowthMeasure ψ₀) →L[ℝ] Lp ℝ 1 (weightedGrowthMeasure ψ₁)}
    (hT : GrowthWeightedConservation ψ₀ ψ₁ T) :
    IsStochasticOperator T := by
  refine ⟨hT.1, fun n₀ hn₀ ↦ ?_⟩
  rw [norm_eq_integral_mul_of_nonneg_weighted hψ₁_meas hψ₁_nonneg (hT.1 n₀ hn₀),
    norm_eq_integral_mul_of_nonneg_weighted hψ₀_meas hψ₀_nonneg hn₀]
  exact hT.2 n₀ hn₀

/-- Weighted conservation extends by Riesz decomposition from the positive cone to all initial
data `n₀ : Lp ℝ 1 (weightedGrowthMeasure ψ₀)`. -/
theorem GrowthWeightedConservation.integral_mul_eq {ψ₀ ψ₁ : ℝ → ℝ}
    (hψ₀_meas : Measurable ψ₀) (hψ₀_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ ψ₀ x)
    (hψ₁_meas : Measurable ψ₁) (hψ₁_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ ψ₁ x)
    {T : Lp ℝ 1 (weightedGrowthMeasure ψ₀) →L[ℝ] Lp ℝ 1 (weightedGrowthMeasure ψ₁)}
    (hT : GrowthWeightedConservation ψ₀ ψ₁ T) (n₀ : Lp ℝ 1 (weightedGrowthMeasure ψ₀)) :
    ∫ x in Set.Ioi 0, T n₀ x * ψ₁ x = ∫ x in Set.Ioi 0, n₀ x * ψ₀ x := by
  have hstoch := isStochasticOperator_of_growthWeightedConservation
    hψ₀_meas hψ₀_nonneg hψ₁_meas hψ₁_nonneg hT
  rw [← integral_weightedGrowthMeasure_eq hψ₁_meas hψ₁_nonneg,
    ← integral_weightedGrowthMeasure_eq hψ₀_meas hψ₀_nonneg]
  exact integral_apply_eq_integral_of_isStochasticOperator
    (weightedGrowthMeasure ψ₀) (weightedGrowthMeasure ψ₁) hstoch n₀

/-- **Decreasing of General Relative Entropy for growth models** (eq. (1.3) of
Michel–Mischler–Perthame 2005, lines 232–235): for any extended-real convex entropy generator
`H : ℝ → EReal` on `[0, ∞)` and any nonnegative `n₀, m₀ : Lp ℝ 1 (weightedGrowthMeasure ψ₀)`,
$H_{\psi_1}(T n_0 \mid T m_0) \le H_{\psi_0}(n_0 \mid m_0)$. -/
theorem growthModel_relativeEntropy_le {ψ₀ ψ₁ : ℝ → ℝ}
    (hψ₀_meas : Measurable ψ₀) (hψ₀_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ ψ₀ x)
    (hψ₁_meas : Measurable ψ₁) (hψ₁_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ ψ₁ x)
    {T : Lp ℝ 1 (weightedGrowthMeasure ψ₀) →L[ℝ] Lp ℝ 1 (weightedGrowthMeasure ψ₁)}
    (hT : GrowthWeightedConservation ψ₀ ψ₁ T)
    {H : ℝ → EReal} (hH : IsConvexERealOnIciZero H)
    {n₀ m₀ : Lp ℝ 1 (weightedGrowthMeasure ψ₀)} (hn₀ : 0 ≤ n₀) (hm₀ : 0 ≤ m₀) :
    relativeEntropy (weightedGrowthMeasure ψ₁) H hH (T n₀) (T m₀) ≤
      relativeEntropy (weightedGrowthMeasure ψ₀) H hH n₀ m₀ :=
  csiszar_relativeEntropy_le (weightedGrowthMeasure ψ₀) (weightedGrowthMeasure ψ₁)
    (isStochasticOperator_of_growthWeightedConservation hψ₀_meas hψ₀_nonneg hψ₁_meas hψ₁_nonneg hT)
    hH hn₀ hm₀

/-- **Decreasing of General Relative Entropy for real-valued convex `H : ℝ → ℝ`** on `[0, ∞)`. -/
theorem growthModel_relativeEntropyReal_le {ψ₀ ψ₁ : ℝ → ℝ}
    (hψ₀_meas : Measurable ψ₀) (hψ₀_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ ψ₀ x)
    (hψ₁_meas : Measurable ψ₁) (hψ₁_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ ψ₁ x)
    {T : Lp ℝ 1 (weightedGrowthMeasure ψ₀) →L[ℝ] Lp ℝ 1 (weightedGrowthMeasure ψ₁)}
    (hT : GrowthWeightedConservation ψ₀ ψ₁ T)
    {H : ℝ → ℝ} (hH : ConvexOn ℝ (Set.Ici 0) H)
    {n₀ m₀ : Lp ℝ 1 (weightedGrowthMeasure ψ₀)} (hn₀ : 0 ≤ n₀) (hm₀ : 0 ≤ m₀) :
    relativeEntropyReal (weightedGrowthMeasure ψ₁) H hH (T n₀) (T m₀) ≤
      relativeEntropyReal (weightedGrowthMeasure ψ₀) H hH n₀ m₀ :=
  csiszar_relativeEntropyReal_le (weightedGrowthMeasure ψ₀) (weightedGrowthMeasure ψ₁)
    (isStochasticOperator_of_growthWeightedConservation hψ₀_meas hψ₀_nonneg hψ₁_meas hψ₁_nonneg hT)
    hH hn₀ hm₀

/-- Explicit integral representation of `relativeEntropyReal` against `weightedGrowthMeasure ψ`
when `0 ≤ n`, `0 < m` almost everywhere, and `x ↦ ψ x * (m x * H (n x / m x))` is integrable on
`(0, ∞)`. -/
theorem growthModel_relativeEntropyReal_eq_integral_mul_div {ψ : ℝ → ℝ}
    (hψ_meas : Measurable ψ) (hψ_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ ψ x)
    {H : ℝ → ℝ} (hH : ConvexOn ℝ (Set.Ici 0) H)
    {n m : Lp ℝ 1 (weightedGrowthMeasure ψ)} (hn : 0 ≤ n)
    (hm : ∀ᵐ x ∂weightedGrowthMeasure ψ, 0 < m x)
    (hint : IntegrableOn (fun x ↦ ψ x * (m x * H (n x / m x))) (Set.Ioi 0)) :
    relativeEntropyReal (weightedGrowthMeasure ψ) H hH n m =
      ((∫ x in Set.Ioi 0, ψ x * (m x * H (n x / m x)) : ℝ) : EReal) := by
  have hint_w : Integrable (fun x ↦ m x * H (n x / m x)) (weightedGrowthMeasure ψ) :=
    (integrable_weightedGrowthMeasure_iff hψ_meas hψ_nonneg _).mpr
      (hint.congr_fun (fun x _ ↦ mul_comm _ _) measurableSet_Ioi)
  rw [relativeEntropyReal_eq_integral_mul_div (weightedGrowthMeasure ψ) hH hn hm hint_w,
    integral_weightedGrowthMeasure_eq hψ_meas hψ_nonneg]
  exact congrArg (fun r : ℝ ↦ (r : EReal))
    (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ mul_comm _ _)

/-- **Decreasing of General Relative Entropy in weighted Bochner-integral form** (`GREArXiv.tex`,
line 234): under `GrowthWeightedConservation ψ₀ ψ₁ T`, for `0 ≤ n₀`, `0 < m₀` a.e., `0 < T m₀`
a.e., and integrable entropy densities on `(0, ∞)`,
$\int_0^\infty \psi_1(x) (T m_0)(x) H\!\left(\frac{(T n_0)(x)}{(T m_0)(x)}\right)\, dx \le
\int_0^\infty \psi_0(x) m_0(x) H\!\left(\frac{n_0(x)}{m_0(x)}\right)\, dx$. -/
theorem growthModel_integral_weighted_mul_div_le {ψ₀ ψ₁ : ℝ → ℝ}
    (hψ₀_meas : Measurable ψ₀) (hψ₀_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ ψ₀ x)
    (hψ₁_meas : Measurable ψ₁) (hψ₁_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ ψ₁ x)
    {T : Lp ℝ 1 (weightedGrowthMeasure ψ₀) →L[ℝ] Lp ℝ 1 (weightedGrowthMeasure ψ₁)}
    (hT : GrowthWeightedConservation ψ₀ ψ₁ T)
    {H : ℝ → ℝ} (hH : ConvexOn ℝ (Set.Ici 0) H)
    {n₀ m₀ : Lp ℝ 1 (weightedGrowthMeasure ψ₀)} (hn₀ : 0 ≤ n₀)
    (hm₀ : ∀ᵐ x ∂weightedGrowthMeasure ψ₀, 0 < m₀ x)
    (hm₁ : ∀ᵐ x ∂weightedGrowthMeasure ψ₁, 0 < T m₀ x)
    (hint₀ : IntegrableOn (fun x ↦ ψ₀ x * (m₀ x * H (n₀ x / m₀ x))) (Set.Ioi 0))
    (hint₁ : IntegrableOn (fun x ↦ ψ₁ x * (T m₀ x * H (T n₀ x / T m₀ x))) (Set.Ioi 0)) :
    ∫ x in Set.Ioi 0, ψ₁ x * (T m₀ x * H (T n₀ x / T m₀ x)) ≤
      ∫ x in Set.Ioi 0, ψ₀ x * (m₀ x * H (n₀ x / m₀ x)) := by
  have hm₀_nonneg : 0 ≤ m₀ := by
    rw [← Lp.coeFn_le]
    filter_upwards [hm₀, Lp.coeFn_zero ℝ 1 (weightedGrowthMeasure ψ₀)] with x hx h0
    rw [h0, Pi.zero_apply]
    exact hx.le
  have hle := growthModel_relativeEntropyReal_le hψ₀_meas hψ₀_nonneg hψ₁_meas hψ₁_nonneg
    hT hH hn₀ hm₀_nonneg
  rw [growthModel_relativeEntropyReal_eq_integral_mul_div hψ₁_meas hψ₁_nonneg hH
      (hT.1 n₀ hn₀) hm₁ hint₁,
    growthModel_relativeEntropyReal_eq_integral_mul_div hψ₀_meas hψ₀_nonneg hH
      hn₀ hm₀ hint₀,
    EReal.coe_le_coe_iff] at hle
  exact hle

/-- **Decreasing of General Relative Entropy relative to initial data** (eq. (1.3) of
Michel–Mischler–Perthame 2005, lines 232–235): for a 1-parameter family of conservative growth
evolution operators `T t ht : Lp ℝ 1 (weightedGrowthMeasure (ψ 0)) →L[ℝ]
Lp ℝ 1 (weightedGrowthMeasure (ψ t))` (`t ≥ 0`), $H_{\psi(t)}(T_t n_0 \mid T_t m_0) \le
H_{\psi(0)}(n_0 \mid m_0)$. -/
theorem growthModel_relativeEntropy_le_initial {ψ : ℝ → ℝ → ℝ}
    (hψ_meas : ∀ t : ℝ, 0 ≤ t → Measurable (ψ t))
    (hψ_nonneg : ∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ ψ t x)
    {T : ∀ t : ℝ, 0 ≤ t →
      Lp ℝ 1 (weightedGrowthMeasure (ψ 0)) →L[ℝ] Lp ℝ 1 (weightedGrowthMeasure (ψ t))}
    (hT : ∀ t (ht : 0 ≤ t), GrowthWeightedConservation (ψ 0) (ψ t) (T t ht))
    {H : ℝ → EReal} (hH : IsConvexERealOnIciZero H)
    {n₀ m₀ : Lp ℝ 1 (weightedGrowthMeasure (ψ 0))} (hn₀ : 0 ≤ n₀) (hm₀ : 0 ≤ m₀)
    {t : ℝ} (ht : 0 ≤ t) :
    relativeEntropy (weightedGrowthMeasure (ψ t)) H hH (T t ht n₀) (T t ht m₀) ≤
      relativeEntropy (weightedGrowthMeasure (ψ 0)) H hH n₀ m₀ :=
  growthModel_relativeEntropy_le (hψ_meas 0 (le_refl 0)) (hψ_nonneg 0 (le_refl 0))
    (hψ_meas t ht) (hψ_nonneg t ht) (hT t ht) hH hn₀ hm₀

/-- **Decreasing of General Relative Entropy relative to initial data** for real-valued convex
`H : ℝ → ℝ` on `[0, ∞)` (eq. (1.3) of Michel–Mischler–Perthame 2005, lines 232–235). -/
theorem growthModel_relativeEntropyReal_le_initial {ψ : ℝ → ℝ → ℝ}
    (hψ_meas : ∀ t : ℝ, 0 ≤ t → Measurable (ψ t))
    (hψ_nonneg : ∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ ψ t x)
    {T : ∀ t : ℝ, 0 ≤ t →
      Lp ℝ 1 (weightedGrowthMeasure (ψ 0)) →L[ℝ] Lp ℝ 1 (weightedGrowthMeasure (ψ t))}
    (hT : ∀ t (ht : 0 ≤ t), GrowthWeightedConservation (ψ 0) (ψ t) (T t ht))
    {H : ℝ → ℝ} (hH : ConvexOn ℝ (Set.Ici 0) H)
    {n₀ m₀ : Lp ℝ 1 (weightedGrowthMeasure (ψ 0))} (hn₀ : 0 ≤ n₀) (hm₀ : 0 ≤ m₀)
    {t : ℝ} (ht : 0 ≤ t) :
    relativeEntropyReal (weightedGrowthMeasure (ψ t)) H hH (T t ht n₀) (T t ht m₀) ≤
      relativeEntropyReal (weightedGrowthMeasure (ψ 0)) H hH n₀ m₀ :=
  growthModel_relativeEntropyReal_le (hψ_meas 0 (le_refl 0)) (hψ_nonneg 0 (le_refl 0))
    (hψ_meas t ht) (hψ_nonneg t ht) (hT t ht) hH hn₀ hm₀

/-- Two-parameter conservative evolution family `T_{s, t}` for a time-dependent dual weight
`ψ : ℝ → ℝ → ℝ` on `[0, ∞)`, satisfying the Chapman–Kolmogorov cocycle law and weighted
conservation `GrowthWeightedConservation (ψ s) (ψ t) (T hs hst)` for all `0 ≤ s ≤ t`. -/
@[expose] def IsGrowthEvolutionFamily (ψ : ℝ → ℝ → ℝ)
    (T : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      Lp ℝ 1 (weightedGrowthMeasure (ψ s)) →L[ℝ] Lp ℝ 1 (weightedGrowthMeasure (ψ t))) : Prop :=
  (∀ {r s t : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hst : s ≤ t),
    T hr (hrs.trans hst) = (T (hr.trans hrs) hst).comp (T hr hrs)) ∧
    ∀ {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t),
      GrowthWeightedConservation (ψ s) (ψ t) (T hs hst)

/-- Defining identity for `IsGrowthEvolutionFamily`. -/
theorem isGrowthEvolutionFamily_def (ψ : ℝ → ℝ → ℝ)
    (T : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      Lp ℝ 1 (weightedGrowthMeasure (ψ s)) →L[ℝ] Lp ℝ 1 (weightedGrowthMeasure (ψ t))) :
    IsGrowthEvolutionFamily ψ T =
      ((∀ {r s t : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hst : s ≤ t),
        T hr (hrs.trans hst) = (T (hr.trans hrs) hst).comp (T hr hrs)) ∧
        ∀ {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t),
          GrowthWeightedConservation (ψ s) (ψ t) (T hs hst)) := rfl

/-- **Continuous-time monotonicity of General Relative Entropy along a growth evolution family**:
for any `0 ≤ s ≤ t` and any nonnegative initial densities `n₀, m₀`,
$H_{\psi(t)}(T_{0, t} n_0 \mid T_{0, t} m_0) \le H_{\psi(s)}(T_{0, s} n_0 \mid T_{0, s} m_0)$. -/
theorem growthModel_relativeEntropy_antitoneOn {ψ : ℝ → ℝ → ℝ}
    (hψ_meas : ∀ t : ℝ, 0 ≤ t → Measurable (ψ t))
    (hψ_nonneg : ∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ ψ t x)
    {T : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      Lp ℝ 1 (weightedGrowthMeasure (ψ s)) →L[ℝ] Lp ℝ 1 (weightedGrowthMeasure (ψ t))}
    (hT : IsGrowthEvolutionFamily ψ T)
    {H : ℝ → EReal} (hH : IsConvexERealOnIciZero H)
    {n₀ m₀ : Lp ℝ 1 (weightedGrowthMeasure (ψ 0))} (hn₀ : 0 ≤ n₀) (hm₀ : 0 ≤ m₀)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    relativeEntropy (weightedGrowthMeasure (ψ t)) H hH
        (T (le_refl 0) (hs.trans hst) n₀) (T (le_refl 0) (hs.trans hst) m₀) ≤
      relativeEntropy (weightedGrowthMeasure (ψ s)) H hH
        (T (le_refl 0) hs n₀) (T (le_refl 0) hs m₀) := by
  have ht : 0 ≤ t := hs.trans hst
  have hcocycle := hT.1 (le_refl 0) hs hst
  dsimp only at hcocycle
  have hcons0s := hT.2 (le_refl 0) hs
  have hconsst := hT.2 hs hst
  have hns : 0 ≤ T (le_refl 0) hs n₀ := hcons0s.1 n₀ hn₀
  have hms : 0 ≤ T (le_refl 0) hs m₀ := hcons0s.1 m₀ hm₀
  rw [hcocycle, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact growthModel_relativeEntropy_le
    (hψ_meas s hs) (hψ_nonneg s hs) (hψ_meas t ht) (hψ_nonneg t ht) hconsst hH hns hms

/-- **Continuous-time monotonicity of General Relative Entropy for a stationary dual weight
and conservative semigroup**: for `ψ : ℝ → ℝ` and a conservative semigroup `T : ℝ →
Lp ℝ 1 (weightedGrowthMeasure ψ) →L[ℝ] Lp ℝ 1 (weightedGrowthMeasure ψ)` on `[0, ∞)`, the map
`t ↦ relativeEntropy (weightedGrowthMeasure ψ) H hH (T t n₀) (T t m₀)` is antitone on
`Set.Ici 0`. -/
theorem growthModel_relativeEntropy_stationary_antitoneOn {ψ : ℝ → ℝ}
    (hψ_meas : Measurable ψ) (hψ_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ ψ x)
    {T : ℝ → Lp ℝ 1 (weightedGrowthMeasure ψ) →L[ℝ] Lp ℝ 1 (weightedGrowthMeasure ψ)}
    (hT_cons : ∀ t : ℝ, 0 ≤ t → GrowthWeightedConservation ψ ψ (T t))
    (hT_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → T (s + t) = (T t).comp (T s))
    {H : ℝ → EReal} (hH : IsConvexERealOnIciZero H)
    {n₀ m₀ : Lp ℝ 1 (weightedGrowthMeasure ψ)} (hn₀ : 0 ≤ n₀) (hm₀ : 0 ≤ m₀) :
    AntitoneOn
      (fun t : ℝ ↦ relativeEntropy (weightedGrowthMeasure ψ) H hH (T t n₀) (T t m₀))
      (Set.Ici 0) := by
  intro s hs t _ hst
  dsimp only
  have h_sub : 0 ≤ t - s := sub_nonneg.mpr hst
  have hsemi : T t = (T (t - s)).comp (T s) := by
    simpa [add_sub_cancel] using hT_add s (t - s) hs h_sub
  have hcons_s := hT_cons s hs
  have hns : 0 ≤ T s n₀ := hcons_s.1 n₀ hn₀
  have hms : 0 ≤ T s m₀ := hcons_s.1 m₀ hm₀
  rw [hsemi, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact growthModel_relativeEntropy_le hψ_meas hψ_nonneg hψ_meas hψ_nonneg
    (hT_cons (t - s) h_sub) hH hns hms

end WeightedConservationAndGRE

/-! ### Concrete Non-Vacuity Witness on $(0, \infty)$ -/

section NonVacuityWitness

/-- Uniform binary fragmentation kernel $b(y, x) = \frac{2}{y} \mathbf{1}_{(0, y)}(x)$ on
$(0, \infty) \times (0, \infty)$. -/
@[expose] def uniformBinaryKernel (y x : ℝ) : ℝ :=
  if x ∈ Set.Ioo 0 y then 2 / y else 0

/-- Total binary fragmentation rate $B(y) = 1$ (biomass-conservative convention). -/
@[expose] def uniformBinaryRate (_ : ℝ) : ℝ := 1

/-- For every parent size $y > 0$, the uniform binary fragmentation kernel satisfies
$\int_0^\infty b(y, x)\, dx = 2$. -/
theorem integral_uniformBinaryKernel_eq_two {y : ℝ} (hy : 0 < y) :
    ∫ x in Set.Ioi 0, uniformBinaryKernel y x = 2 := by
  have hcongr : ∫ x in Set.Ioi 0, uniformBinaryKernel y x =
      ∫ x in Set.Ioi 0, (Set.Ioo 0 y).indicator (fun _ ↦ 2 / y) x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp [uniformBinaryKernel, Set.indicator]
  rw [hcongr, MeasureTheory.integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset Set.Ioo_subset_Ioi_self,
    setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hy.le, smul_eq_mul]
  exact mul_div_cancel₀ 2 hy.ne'

/-- For every parent size $y > 0$, the linear weight $\psi(x) = x$ is an exact stationary dual
eigenfunction of uniform binary fragmentation: `dualFragmentationOp uniformBinaryKernel
uniformBinaryRate (fun x ↦ x) y = 0`. -/
theorem dualFragmentationOp_uniformBinaryKernel_id {y : ℝ} (hy : 0 < y) :
    dualFragmentationOp uniformBinaryKernel uniformBinaryRate (fun x ↦ x) y = 0 := by
  have hcongr : ∫ x in Set.Ioi 0, uniformBinaryKernel y x * x =
      ∫ x in Set.Ioi 0, (Set.Ioo 0 y).indicator (fun x ↦ (2 / y) * x) x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    by_cases hx : x ∈ Set.Ioo 0 y <;> simp [uniformBinaryKernel, hx]
  have hint_ioo : ∫ x in Set.Ioo 0 y, (2 / y) * x = y := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.le,
      intervalIntegral.integral_const_mul, integral_id]
    field_simp
    ring
  rw [dualFragmentationOp_apply, hcongr, MeasureTheory.integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset Set.Ioo_subset_Ioi_self, hint_ioo,
    uniformBinaryRate, one_mul, sub_self]

/-- For linear growth velocity $v(x) = x$ and linear rate $w(x) = 1$, $\psi(x) = x$ is an exact
stationary dual eigenfunction of the growth drift operator: `dualDriftOp (fun z ↦ z) (fun _ ↦ 1)
(fun z ↦ z) x = 0`. -/
theorem dualDriftOp_linear_id (x : ℝ) :
    dualDriftOp (fun z ↦ z) (fun _ ↦ 1) (fun z ↦ z) x = 0 := by
  have hid : (fun z : ℝ ↦ z) = id := rfl
  rw [dualDriftOp_apply, hid, (hasDerivAt_id x).deriv]
  ring

private lemma measurable_linearWeight : Measurable (fun z : ℝ ↦ z) := measurable_id

private lemma ae_linearWeight_pos :
    ∀ᵐ x ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 ≤ (fun z : ℝ ↦ z) x := by
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact Filter.Eventually.of_forall fun _ hx ↦ le_of_lt hx

private lemma ae_weightedLinear_iff {P : ℝ → Prop} :
    (∀ᵐ x ∂weightedGrowthMeasure (fun z ↦ z), P x) ↔
      ∀ᵐ x ∂volume.restrict (Set.Ioi 0), P x := by
  rw [weightedGrowthMeasure_def, ae_withDensity_iff measurable_linearWeight.ennreal_ofReal]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun _ hx _ ↦ hx⟩
  rw [ae_restrict_iff' measurableSet_Ioi] at h ⊢
  refine h.mono fun x hx hx0 ↦ hx hx0 ?_
  exact (ENNReal.ofReal_pos.mpr hx0).ne'

private lemma ae_weightedLinear_comp_mul_left {c : ℝ} (hc : 0 < c) {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂weightedGrowthMeasure (fun z ↦ z), P x) :
    ∀ᵐ x ∂weightedGrowthMeasure (fun z ↦ z), P (c * x) := by
  rw [ae_weightedLinear_iff, ae_restrict_iff' measurableSet_Ioi] at hP ⊢
  have hqmp := (Measure.quasiMeasurePreserving_smul (μ := volume) hc.ne').ae hP
  refine hqmp.mono fun x hx hx0 ↦ hx ?_
  exact mul_pos hc hx0

/-- Pointwise scaling action `(t, f, x) ↦ e^{-2t} f(e^{-t} x)` underlying `growthScalingOp`. -/
@[expose] def growthScalingRaw (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-2 * t) * f (Real.exp (-t) * x)

/-- **Pointwise PDE verification for `growthScalingRaw`**: whenever `n₀` is differentiable at
`e^{-t} x`, `s ↦ growthScalingRaw s n₀ x` solves the growth-drift PDE
$\partial_t n + \partial_x(x n) + n = 0$ (i.e., `\label{growtheq}` with $b = 0, B = 0,
v(x) = x, w(x) = 1$) at `t`. -/
theorem growthScalingRaw_hasDerivAt_pde {n₀ : ℝ → ℝ} {t x : ℝ}
    (hn₀ : DifferentiableAt ℝ n₀ (Real.exp (-t) * x)) :
    HasDerivAt (fun s ↦ growthScalingRaw s n₀ x)
      (fragmentationOp (fun _ _ ↦ 0) (fun _ ↦ 0) (growthScalingRaw t n₀) x -
        driftOp (fun z ↦ z) (fun _ ↦ 1) (growthScalingRaw t n₀) x) t := by
  have h_exp2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-2 * t)).comp t hlin
  have h_arg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) * x) (-Real.exp (-t) * x) t := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa only [Function.comp_def, mul_neg_one] using
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    simpa using hexp.mul_const x
  have h_comp : HasDerivAt (fun s : ℝ ↦ n₀ (Real.exp (-s) * x))
      (deriv n₀ (Real.exp (-t) * x) * (-Real.exp (-t) * x)) t :=
    hn₀.hasDerivAt.comp t h_arg
  have h_lhs : HasDerivAt (fun s ↦ growthScalingRaw s n₀ x)
      ((-2 * Real.exp (-2 * t)) * n₀ (Real.exp (-t) * x) +
        Real.exp (-2 * t) * (deriv n₀ (Real.exp (-t) * x) * (-Real.exp (-t) * x))) t :=
    h_exp2.mul h_comp
  have h_xarg : HasDerivAt (fun y : ℝ ↦ Real.exp (-t) * y) (Real.exp (-t)) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.exp (-t))
  have h_xcomp : HasDerivAt (fun y : ℝ ↦ n₀ (Real.exp (-t) * y))
      (deriv n₀ (Real.exp (-t) * x) * Real.exp (-t)) x :=
    hn₀.hasDerivAt.comp x h_xarg
  have h_xmul : HasDerivAt (fun y : ℝ ↦ y * growthScalingRaw t n₀ y)
      (1 * growthScalingRaw t n₀ x +
        x * (Real.exp (-2 * t) * (deriv n₀ (Real.exp (-t) * x) * Real.exp (-t)))) x :=
    (hasDerivAt_id x).mul (h_xcomp.const_mul (Real.exp (-2 * t)))
  have h_frag : fragmentationOp (fun _ _ ↦ 0) (fun _ ↦ 0) (growthScalingRaw t n₀) x = 0 := by
    simp [fragmentationOp_apply]
  have h_drift : driftOp (fun z ↦ z) (fun _ ↦ 1) (growthScalingRaw t n₀) x =
      2 * growthScalingRaw t n₀ x +
        x * Real.exp (-2 * t) * deriv n₀ (Real.exp (-t) * x) * Real.exp (-t) := by
    rw [driftOp_apply, h_xmul.deriv, one_mul]
    ring
  convert h_lhs using 1
  rw [h_frag, h_drift, growthScalingRaw]
  ring

private lemma scaling_mul_id_eq (t : ℝ) (f : ℝ → ℝ) :
    (fun x ↦ growthScalingRaw t f x * x) =
      fun x ↦ Real.exp (-t) * (fun u ↦ f u * u) (Real.exp (-t) * x) := by
  ext x
  dsimp only [growthScalingRaw]
  have hexp : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp]; ring

private lemma integrableOn_scaling_mul_id (t : ℝ) {f : ℝ → ℝ}
    (hf : IntegrableOn (fun x ↦ f x * x) (Set.Ioi 0)) :
    IntegrableOn (fun x ↦ growthScalingRaw t f x * x) (Set.Ioi 0) := by
  rw [scaling_mul_id_eq]
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff (fun u ↦ f u * u) 0 (Real.exp_pos (-t))).mpr
    (by simpa [mul_zero] using hf)
  exact hcomp.const_mul (Real.exp (-t))

private lemma integral_scaling_mul_id (t : ℝ) (f : ℝ → ℝ) :
    ∫ x in Set.Ioi 0, growthScalingRaw t f x * x = ∫ x in Set.Ioi 0, f x * x := by
  rw [scaling_mul_id_eq, integral_const_mul,
    MeasureTheory.integral_comp_mul_left_Ioi (fun u ↦ f u * u) 0 (Real.exp_pos (-t)),
    mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero (-t)), one_mul]

/-- `growthScalingRaw t g` belongs to `Lp ℝ 1 (weightedGrowthMeasure (fun x ↦ x))`. -/
theorem memLp_growthScalingRaw (t : ℝ)
    (g : Lp ℝ 1 (weightedGrowthMeasure (fun x ↦ x))) :
    MemLp (growthScalingRaw t g) 1 (weightedGrowthMeasure (fun x ↦ x)) := by
  rw [memLp_one_weightedGrowthMeasure_iff measurable_linearWeight ae_linearWeight_pos]
  have hg : IntegrableOn (fun x ↦ g x * x) (Set.Ioi 0) :=
    (memLp_one_weightedGrowthMeasure_iff measurable_linearWeight ae_linearWeight_pos g).mp
      (Lp.memLp g)
  exact integrableOn_scaling_mul_id t hg

private lemma norm_toLp_growthScalingRaw (t : ℝ)
    (g : Lp ℝ 1 (weightedGrowthMeasure (fun x ↦ x))) :
    ‖(memLp_growthScalingRaw t g).toLp (growthScalingRaw t g)‖ = ‖g‖ := by
  rw [MeasureTheory.L1.norm_eq_integral_norm, MeasureTheory.L1.norm_eq_integral_norm,
    integral_weightedGrowthMeasure_eq measurable_linearWeight ae_linearWeight_pos,
    integral_weightedGrowthMeasure_eq measurable_linearWeight ae_linearWeight_pos]
  have hae : (fun x ↦ ‖(memLp_growthScalingRaw t g).toLp (growthScalingRaw t g) x‖ * x) =ᵐ[
      volume.restrict (Set.Ioi 0)]
      fun x ↦ growthScalingRaw t (fun u ↦ ‖g u‖) x * x := by
    filter_upwards [ae_weightedLinear_iff.mp ((memLp_growthScalingRaw t g).coeFn_toLp)] with x hx
    rw [hx, growthScalingRaw, growthScalingRaw, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_pos (Real.exp_pos (-2 * t))]
  rw [integral_congr_ae hae, integral_scaling_mul_id]

/-- Exact scaling evolution operator $(T_t g)(x) = e^{-2t} g(e^{-t} x)$ on
`Lp ℝ 1 (weightedGrowthMeasure (fun x ↦ x))` solving the growth-drift PDE
$\partial_t n + \partial_x(x n) + n = 0$ on $(0, \infty)$. -/
@[expose] def growthScalingOp (t : ℝ) :
    Lp ℝ 1 (weightedGrowthMeasure (fun x ↦ x)) →L[ℝ]
      Lp ℝ 1 (weightedGrowthMeasure (fun x ↦ x)) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_growthScalingRaw t g).toLp (growthScalingRaw t g)
      map_add' := fun f g ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_growthScalingRaw t (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_growthScalingRaw t f).toLp (growthScalingRaw t f))
            ((memLp_growthScalingRaw t g).toLp (growthScalingRaw t g)),
          (memLp_growthScalingRaw t f).coeFn_toLp,
          (memLp_growthScalingRaw t g).coeFn_toLp,
          ae_weightedLinear_comp_mul_left (Real.exp_pos (-t)) (Lp.coeFn_add f g)] with
          x hfg hadd hf hg hfg_mul
        rw [hfg, hadd, Pi.add_apply, hf, hg, growthScalingRaw, growthScalingRaw,
          growthScalingRaw, hfg_mul, Pi.add_apply, mul_add]
      map_smul' := fun c g ↦ by
        refine Lp.ext ?_
        rw [RingHom.id_apply]
        filter_upwards [(memLp_growthScalingRaw t (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_growthScalingRaw t g).toLp (growthScalingRaw t g)),
          (memLp_growthScalingRaw t g).coeFn_toLp,
          ae_weightedLinear_comp_mul_left (Real.exp_pos (-t)) (Lp.coeFn_smul c g)] with
          x hcg hsm hg hcg_mul
        rw [hcg, hsm, Pi.smul_apply, hg, growthScalingRaw, growthScalingRaw,
          hcg_mul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    1
    fun g ↦ by
      rw [one_mul]
      exact (norm_toLp_growthScalingRaw t g).le

/-- Almost-everywhere formula for `growthScalingOp t g`. -/
theorem coeFn_growthScalingOp (t : ℝ) (g : Lp ℝ 1 (weightedGrowthMeasure (fun x ↦ x))) :
    growthScalingOp t g =ᵐ[weightedGrowthMeasure (fun x ↦ x)] growthScalingRaw t g :=
  (memLp_growthScalingRaw t g).coeFn_toLp

/-- `growthScalingOp t` preserves the positive cone of
`Lp ℝ 1 (weightedGrowthMeasure (fun x ↦ x))`. -/
theorem growthScalingOp_nonneg {t : ℝ} {g : Lp ℝ 1 (weightedGrowthMeasure (fun x ↦ x))}
    (hg : 0 ≤ g) : 0 ≤ growthScalingOp t g := by
  rw [← Lp.coeFn_le]
  have hge0 : ∀ᵐ x ∂weightedGrowthMeasure (fun z ↦ z), 0 ≤ g x := by
    filter_upwards [(Lp.coeFn_le 0 g).mpr hg,
      Lp.coeFn_zero ℝ 1 (weightedGrowthMeasure (fun z ↦ z))] with x hx h0
    rwa [h0, Pi.zero_apply] at hx
  filter_upwards [coeFn_growthScalingOp t g,
    ae_weightedLinear_comp_mul_left (Real.exp_pos (-t)) hge0,
    Lp.coeFn_zero ℝ 1 (weightedGrowthMeasure (fun z ↦ z))] with x hx hg_mul h0
  rw [h0, Pi.zero_apply, hx, growthScalingRaw]
  exact mul_nonneg (Real.exp_pos (-2 * t)).le hg_mul

/-- `growthScalingOp t` satisfies `GrowthWeightedConservation` with stationary linear weight
$\psi(x) = x$. -/
theorem growthScalingOp_weightedConservation (t : ℝ) :
    GrowthWeightedConservation (fun x ↦ x) (fun x ↦ x) (growthScalingOp t) := by
  refine ⟨fun _ hg ↦ growthScalingOp_nonneg hg, fun g _ ↦ ?_⟩
  have hae : (fun x ↦ growthScalingOp t g x * x) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun x ↦ growthScalingRaw t g x * x := by
    filter_upwards [ae_weightedLinear_iff.mp (coeFn_growthScalingOp t g)] with x hx
    rw [hx]
  rw [integral_congr_ae hae, integral_scaling_mul_id]

/-- Semigroup composition law `growthScalingOp (s + t) = (growthScalingOp t).comp
(growthScalingOp s)`. -/
theorem growthScalingOp_add (s t : ℝ) :
    growthScalingOp (s + t) = (growthScalingOp t).comp (growthScalingOp s) := by
  ext1 g
  rw [ContinuousLinearMap.comp_apply]
  refine Lp.ext ?_
  filter_upwards [coeFn_growthScalingOp (s + t) g,
    coeFn_growthScalingOp t (growthScalingOp s g),
    ae_weightedLinear_comp_mul_left (Real.exp_pos (-t)) (coeFn_growthScalingOp s g)] with
    x hst ht hs
  rw [hst, ht, growthScalingRaw, growthScalingRaw, hs, growthScalingRaw]
  have h1 : Real.exp (-2 * (s + t)) = Real.exp (-2 * t) * Real.exp (-2 * s) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(s + t)) * x = Real.exp (-s) * (Real.exp (-t) * x) := by
    rw [← mul_assoc, ← Real.exp_add]; ring_nf
  rw [h1, h2, mul_assoc]

/-- The two-parameter family $T_{s, t} = \mathrm{growthScalingOp}(t - s)$ is a conservative
growth evolution family for the stationary weight $\psi(t, x) = x$. -/
theorem growthScalingFamily_isGrowthEvolutionFamily :
    IsGrowthEvolutionFamily (fun _ x ↦ x)
      (fun {s t} _ _ ↦ growthScalingOp (t - s)) := by
  refine ⟨fun {r s t} _ _ _ ↦ ?_, fun {s t} _ _ ↦ growthScalingOp_weightedConservation (t - s)⟩
  dsimp only
  have hsub : t - r = (s - r) + (t - s) := by ring
  rw [hsub, growthScalingOp_add]

private lemma hasDerivAt_neg_add_one_mul_exp_neg (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -((y + 1) * Real.exp (-y))) (x * Real.exp (-x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y + 1) 1 x := (hasDerivAt_id x).add_const 1
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa only [Function.comp_def, mul_neg_one] using
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  convert (h1.mul h2).neg using 1
  ring

private lemma tendsto_neg_add_one_mul_exp_neg :
    Filter.Tendsto (fun y : ℝ ↦ -((y + 1) * Real.exp (-y))) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun y : ℝ ↦ y ^ 1 * Real.exp (-y) + y ^ 0 * Real.exp (-y))
      Filter.atTop (nhds (0 + 0)) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0)
  rw [add_zero] at h1
  have heq : (fun y : ℝ ↦ -((y + 1) * Real.exp (-y))) =
      fun y : ℝ ↦ -(y ^ 1 * Real.exp (-y) + y ^ 0 * Real.exp (-y)) := by
    ext y; simp [add_mul]
  rw [heq]
  simpa using h1.neg

private lemma integrableOn_mul_exp_neg_Ioi :
    IntegrableOn (fun x : ℝ ↦ x * Real.exp (-x)) (Set.Ioi 0) := by
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
    (fun x _ ↦ hasDerivAt_neg_add_one_mul_exp_neg x)
    (fun x hx ↦ mul_nonneg (le_of_lt hx) (Real.exp_pos (-x)).le)
    tendsto_neg_add_one_mul_exp_neg

private lemma integral_mul_exp_neg_Ioi :
    ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-x) = 1 := by
  have hcont : ContinuousWithinAt (fun y : ℝ ↦ -((y + 1) * Real.exp (-y))) (Set.Ici 0) 0 :=
    (((continuous_id.add continuous_const).mul
      (Real.continuous_exp.comp continuous_neg)).neg).continuousWithinAt
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont
    (fun x _ ↦ hasDerivAt_neg_add_one_mul_exp_neg x)
    integrableOn_mul_exp_neg_Ioi tendsto_neg_add_one_mul_exp_neg]
  norm_num

private lemma memLp_expDecay :
    MemLp (fun x : ℝ ↦ Real.exp (-x)) 1 (weightedGrowthMeasure (fun x ↦ x)) := by
  rw [memLp_one_weightedGrowthMeasure_iff measurable_linearWeight ae_linearWeight_pos]
  have heq : (fun x : ℝ ↦ Real.exp (-x) * x) = fun x : ℝ ↦ x * Real.exp (-x) := by
    ext x; ring
  rw [heq]
  exact integrableOn_mul_exp_neg_Ioi

/-- **Joint non-vacuity witness for Section 3.1**: on $(0, \infty)$ with stationary weight
$\psi(t, x) = x$, uniform binary fragmentation `uniformBinaryKernel` and linear drift
$(v(x), w(x)) = (x, 1)$ both annihilate $\psi(x) = x$ in the dual equation, while the scaling
evolution family $T_{s, t} = \mathrm{growthScalingOp}(t - s)$ satisfies
`IsGrowthEvolutionFamily` and decreases relative entropy on distinct positive densities
$n_0(x) = e^{-x}$ and $m_0(x) = 2 e^{-x}$. -/
theorem growthModel_nonvacuity_witness :
    ∃ (n₀ m₀ : Lp ℝ 1 (weightedGrowthMeasure (fun x ↦ x))),
      0 ≤ n₀ ∧ 0 ≤ m₀ ∧ ‖n₀‖ = 1 ∧ ‖m₀‖ = 2 ∧ n₀ ≠ m₀ ∧
      (∀ y : ℝ, 0 < y →
        dualFragmentationOp uniformBinaryKernel uniformBinaryRate (fun x ↦ x) y = 0) ∧
      (∀ x : ℝ, dualDriftOp (fun z ↦ z) (fun _ ↦ 1) (fun z ↦ z) x = 0) ∧
      IsGrowthEvolutionFamily (fun _ x ↦ x) (fun {s t} _ _ ↦ growthScalingOp (t - s)) ∧
      ∀ (H : ℝ → EReal) (hH : IsConvexERealOnIciZero H) {s t : ℝ} (_ : 0 ≤ s) (_ : s ≤ t),
        relativeEntropy (weightedGrowthMeasure (fun x ↦ x)) H hH
            (growthScalingOp (t - 0) n₀) (growthScalingOp (t - 0) m₀) ≤
          relativeEntropy (weightedGrowthMeasure (fun x ↦ x)) H hH
            (growthScalingOp (s - 0) n₀) (growthScalingOp (s - 0) m₀) := by
  let n₀ : Lp ℝ 1 (weightedGrowthMeasure (fun x ↦ x)) := memLp_expDecay.toLp _
  have hn₀_nonneg : 0 ≤ n₀ := by
    rw [← Lp.coeFn_le]
    filter_upwards [memLp_expDecay.coeFn_toLp,
      Lp.coeFn_zero ℝ 1 (weightedGrowthMeasure (fun x ↦ x))] with x hx h0
    rw [h0, Pi.zero_apply, hx]
    exact (Real.exp_pos (-x)).le
  have hn₀_norm : ‖n₀‖ = 1 := by
    rw [norm_eq_integral_mul_of_nonneg_weighted measurable_linearWeight
      ae_linearWeight_pos hn₀_nonneg]
    have hae : (fun x ↦ n₀ x * x) =ᵐ[volume.restrict (Set.Ioi 0)] fun x ↦ x * Real.exp (-x) := by
      filter_upwards [ae_weightedLinear_iff.mp memLp_expDecay.coeFn_toLp] with x hx
      rw [hx]; ring
    rw [integral_congr_ae hae, integral_mul_exp_neg_Ioi]
  have hm₀_norm : ‖(2 : ℝ) • n₀‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hn₀_norm, mul_one]
  have hne : n₀ ≠ (2 : ℝ) • n₀ := fun heq ↦ by
    have hnorm := congrArg norm heq
    rw [hn₀_norm, hm₀_norm] at hnorm
    norm_num at hnorm
  refine ⟨n₀, (2 : ℝ) • n₀, hn₀_nonneg, smul_nonneg (by norm_num) hn₀_nonneg,
    hn₀_norm, hm₀_norm, hne,
    fun _ hy ↦ dualFragmentationOp_uniformBinaryKernel_id hy,
    dualDriftOp_linear_id,
    growthScalingFamily_isGrowthEvolutionFamily,
    fun H hH s t hs hst ↦ ?_⟩
  exact growthModel_relativeEntropy_antitoneOn
    (fun _ _ ↦ measurable_linearWeight) (fun _ _ ↦ ae_linearWeight_pos)
    growthScalingFamily_isGrowthEvolutionFamily hH hn₀_nonneg
    (smul_nonneg (by norm_num) hn₀_nonneg) hs hst

/-- **Classical PDE solution non-vacuity witness for Section 3.1**: the explicit smooth density
$n(t, x) = e^{-2t} e^{-e^{-t} x}$ and dual weight $\psi(t, x) = x$ jointly solve the primal PDE
$\partial_t n + \mathcal{D}_0 n = \mathcal{F} n$, the formal dual PDE
$-\partial_t \psi + \mathcal{D}_0^* \psi = \mathcal{F}^* \psi$ with $(b, B, v, w) = (0, 0, x, 1)$,
and the weighted conservation law $\int_0^\infty n(t, x)\psi(t, x)\, dx = 1$ for all $t \in
\mathbb{R}$. -/
theorem growthModel_pde_nonvacuity_witness :
    ∃ (n ψ : ℝ → ℝ → ℝ),
      (∀ t x : ℝ, 0 < n t x) ∧
      (∀ t x : ℝ, 0 < x → 0 < ψ t x) ∧
      (∀ t x : ℝ, HasDerivAt (fun s ↦ n s x)
        (fragmentationOp (fun _ _ ↦ 0) (fun _ ↦ 0) (n t) x -
          driftOp (fun z ↦ z) (fun _ ↦ 1) (n t) x) t) ∧
      (∀ t x : ℝ, -(0 : ℝ) + dualDriftOp (fun z ↦ z) (fun _ ↦ 1) (ψ t) x =
        dualFragmentationOp (fun _ _ ↦ 0) (fun _ ↦ 0) (ψ t) x) ∧
      (∀ t : ℝ, ∫ x in Set.Ioi 0, n t x * ψ t x = 1) := by
  refine ⟨fun t x ↦ growthScalingRaw t (fun z ↦ Real.exp (-z)) x, fun _ x ↦ x,
    fun t x ↦ mul_pos (Real.exp_pos (-2 * t)) (Real.exp_pos (-(Real.exp (-t) * x))),
    fun _ _ hx ↦ hx,
    fun t x ↦ growthScalingRaw_hasDerivAt_pde
      ((Real.differentiable_exp.comp differentiable_neg) (Real.exp (-t) * x)),
    fun _ x ↦ by simp [dualFragmentationOp_apply],
    fun t ↦ ?_⟩
  have hcomm : (fun x : ℝ ↦ Real.exp (-x) * x) = fun x : ℝ ↦ x * Real.exp (-x) := by
    ext x; ring
  rw [integral_scaling_mul_id, hcomm, integral_mul_exp_neg_Ioi]

end NonVacuityWitness

end Papers.arxiv_2206_12249
end
