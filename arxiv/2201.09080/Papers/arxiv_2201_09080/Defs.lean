module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wolfhard Hansen, "Compactness of integral
operators and uniform integrability on measure spaces", arXiv:2201.09080 (v1),
https://arxiv.org/abs/2201.09080. Original paper copyright (c) 2022 Wolfhard Hansen, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.MeasureTheory.Function.BoundedBorelMap
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kernel Integrals, Weighted Integral Operators, and First Properties

Section 1 of Wolfhard Hansen, *Compactness of integral operators and uniform integrability on
measure spaces* (`arXiv:2201.09080v1`): given `(E, ℰ, μ)` and `G : E → E → ℝ≥0∞`, we formalize
kernel integrals `Gf`, the weighted operator `K_q : ℰ_b →L[ℝ] ℰ_b` on `BoundedBorelMap E ℝ` with
`‖K_q‖ = ‖Gq‖_∞`, integrable-majorant uniform integrability `IsUniformlyIntegrableSet`, the weight
classes `compactOperatorClass G μ` (`ℱ_co(G)`) and `uniformIntegrableClass G μ` (`ℱ_ui(G)`), and
their convex-cone, infinity-locus, hereditary, and uniform `G`-tail closure properties on arbitrary
measure spaces without global σ-finiteness hypotheses.

## Main declarations
- `Papers.arxiv_2201_09080.kernelIntegral`,
  `Papers.arxiv_2201_09080.IsBoundedKernelIntegral`,
  `Papers.arxiv_2201_09080.kernelIntegralSupNorm`: kernel integral `Gf`, boundedness of `Gq`,
  and `‖Gq‖_∞`.
- `Papers.arxiv_2201_09080.weightedKernelFun`, `Papers.arxiv_2201_09080.MapsToBoundedBorel`,
  `Papers.arxiv_2201_09080.mapsToBoundedBorel_of_sFinite`,
  `Papers.arxiv_2201_09080.weightedKernelCLM`, `Papers.arxiv_2201_09080.norm_weightedKernelCLM`:
  operator `K_q : ℰ_b →L[ℝ] ℰ_b` and `‖K_q‖ = ‖Gq‖_∞`.
- `Papers.arxiv_2201_09080.IsUniformlyIntegrableSet`,
  `Papers.arxiv_2201_09080.compactOperatorClass`,
  `Papers.arxiv_2201_09080.uniformIntegrableClass`,
  `Papers.arxiv_2201_09080.isBoundedKernelIntegral_of_mem_uniformIntegrableClass`,
  `Papers.arxiv_2201_09080.mapsToBoundedBorel_of_mem_uniformIntegrableClass`: uniform
  integrability and weight classes `ℱ_co(G)`, `ℱ_ui(G)`.
- `Papers.arxiv_2201_09080.uniformIntegrableCone`,
  `Papers.arxiv_2201_09080.compactOperatorCone`,
  `Papers.arxiv_2201_09080.kernelIntegral_indicator_top_of_mem_uniformIntegrableClass`,
  `Papers.arxiv_2201_09080.kernelIntegral_indicator_top_of_mem_compactOperatorClass`,
  `Papers.arxiv_2201_09080.mem_uniformIntegrableClass_of_le`,
  `Papers.arxiv_2201_09080.mem_compactOperatorClass_of_le`,
  `Papers.arxiv_2201_09080.mem_uniformIntegrableClass_of_forall_decomp`,
  `Papers.arxiv_2201_09080.mem_compactOperatorClass_of_forall_decomp`: closure properties of
  both classes.

## Source correspondence
Corresponds to `arXiv:2201.09080v1`, Section 1:
- Equation (1.1): `Papers.arxiv_2201_09080.kernelIntegral`,
  `Papers.arxiv_2201_09080.IsBoundedKernelIntegral`,
  `Papers.arxiv_2201_09080.kernelIntegralSupNorm`.
- Operator $K_q$ and $\|K_q\| = \|Gq\|_\infty$ (lines 376–378):
  `Papers.arxiv_2201_09080.weightedKernelFun`, `Papers.arxiv_2201_09080.MapsToBoundedBorel`,
  `Papers.arxiv_2201_09080.mapsToBoundedBorel_of_sFinite`,
  `Papers.arxiv_2201_09080.weightedKernelCLM`, `Papers.arxiv_2201_09080.norm_weightedKernelCLM`,
  `Papers.arxiv_2201_09080.ofReal_weightedKernelFun_eq_kernelIntegral`.
- Classes $\mathcal{F}_{co}(G)$, $\mathcal{F}_{ui}(G)$ and uniform integrability (lines 380–391):
  `Papers.arxiv_2201_09080.IsUniformlyIntegrableSet`,
  `Papers.arxiv_2201_09080.exists_strict_lt_of_isUniformlyIntegrableSet`,
  `Papers.arxiv_2201_09080.compactOperatorClass`,
  `Papers.arxiv_2201_09080.uniformIntegrableClass`,
  `Papers.arxiv_2201_09080.mem_uniformIntegrableClass_iff`,
  `Papers.arxiv_2201_09080.mem_compactOperatorClass_iff_of_sFinite`,
  `Papers.arxiv_2201_09080.mapsToBoundedBorel_of_mem_uniformIntegrableClass`.
- Lemma 1.1 (, lines 393–407):
  `Papers.arxiv_2201_09080.zero_mem_uniformIntegrableClass`,
  `Papers.arxiv_2201_09080.add_mem_uniformIntegrableClass`,
  `Papers.arxiv_2201_09080.smul_mem_uniformIntegrableClass`,
  `Papers.arxiv_2201_09080.uniformIntegrableCone`,
  `Papers.arxiv_2201_09080.zero_mem_compactOperatorClass`,
  `Papers.arxiv_2201_09080.add_mem_compactOperatorClass`,
  `Papers.arxiv_2201_09080.smul_mem_compactOperatorClass`,
  `Papers.arxiv_2201_09080.compactOperatorCone`,
  `Papers.arxiv_2201_09080.kernelIntegral_indicator_top_of_mem_uniformIntegrableClass`,
  `Papers.arxiv_2201_09080.kernelIntegral_indicator_top_of_mem_compactOperatorClass`,
  `Papers.arxiv_2201_09080.mem_uniformIntegrableClass_iff_indicator_lt_top`,
  `Papers.arxiv_2201_09080.mem_compactOperatorClass_iff_indicator_lt_top`,
  `Papers.arxiv_2201_09080.mem_uniformIntegrableClass_of_le`,
  `Papers.arxiv_2201_09080.mem_compactOperatorClass_of_le`,
  `Papers.arxiv_2201_09080.mem_uniformIntegrableClass_of_forall_decomp`,
  `Papers.arxiv_2201_09080.mem_compactOperatorClass_of_forall_decomp`.

## Formalization Notes
None.
-/

public section
noncomputable section
open Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2201_09080
section KernelIntegral
variable {E : Type*} [MeasurableSpace E]

/-- The nonnegative kernel integral `(Gf)(x) = ∫⁻ y, G x y * f y ∂μ`. -/
def kernelIntegral (G : E → E → ℝ≥0∞) (μ : Measure E) (f : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ∫⁻ y, G x y * f y ∂μ
theorem kernelIntegral_def (G : E → E → ℝ≥0∞) (μ : Measure E) (f : E → ℝ≥0∞) :
    kernelIntegral G μ f = fun x ↦ ∫⁻ y, G x y * f y ∂μ := by rfl
@[simp, grind =] theorem kernelIntegral_apply (G : E → E → ℝ≥0∞) (μ : Measure E) (f : E → ℝ≥0∞)
    (x : E) : kernelIntegral G μ f x = ∫⁻ y, G x y * f y ∂μ := by rfl
@[simp] theorem kernelIntegral_zero (G : E → E → ℝ≥0∞) (μ : Measure E) :
    kernelIntegral G μ 0 = 0 := funext fun _ ↦ by simp
private lemma kernelIntegral_add_of_measurable_mul {G : E → E → ℝ≥0∞} {μ : Measure E}
    {f : E → ℝ≥0∞} (hf : ∀ x, Measurable (fun y ↦ G x y * f y)) (g : E → ℝ≥0∞) :
    kernelIntegral G μ (f + g) = kernelIntegral G μ f + kernelIntegral G μ g := by
  ext x; simp only [kernelIntegral_apply, Pi.add_apply, mul_add]; exact lintegral_add_left (hf x) _
/-- Additivity of `kernelIntegral` when `G` is jointly measurable and `f` is measurable. -/
theorem kernelIntegral_add {G : E → E → ℝ≥0∞} {μ : Measure E}
    (hG : Measurable (Function.uncurry G)) {f g : E → ℝ≥0∞} (hf : Measurable f) :
    kernelIntegral G μ (f + g) = kernelIntegral G μ f + kernelIntegral G μ g :=
  kernelIntegral_add_of_measurable_mul (fun x ↦
    (hG.comp (measurable_prodMk_left (x := x))).mul hf) g
/-- Nonnegative scalar homogeneity of `kernelIntegral` with respect to `c : ℝ≥0`. -/
theorem kernelIntegral_smul (G : E → E → ℝ≥0∞) (μ : Measure E) (c : ℝ≥0) (f : E → ℝ≥0∞) :
    kernelIntegral G μ (c • f) = c • kernelIntegral G μ f := by
  ext x; simp only [kernelIntegral_apply, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul]
  simp_rw [mul_left_comm (G x _)]; exact lintegral_const_mul' _ _ ENNReal.coe_ne_top
/-- Monotonicity of `kernelIntegral` in the function argument. -/
theorem kernelIntegral_mono {G : E → E → ℝ≥0∞} {μ : Measure E} {f g : E → ℝ≥0∞} (hfg : f ≤ g) :
    kernelIntegral G μ f ≤ kernelIntegral G μ g :=
  fun x ↦ lintegral_mono fun y ↦ mul_le_mul' (le_refl (G x y)) (hfg y)
/-- Monotonicity of `kernelIntegral` in the kernel argument. -/
theorem kernelIntegral_mono_kernel {G₁ G₂ : E → E → ℝ≥0∞} (hG : G₁ ≤ G₂) (μ : Measure E)
    (f : E → ℝ≥0∞) : kernelIntegral G₁ μ f ≤ kernelIntegral G₂ μ f :=
  fun x ↦ lintegral_mono fun y ↦ mul_le_mul' (hG x y) (le_refl (f y))
/-- On an `SFinite` measure space, `kernelIntegral G μ f` is measurable whenever `G` is jointly
measurable and `f` is measurable. -/
theorem measurable_kernelIntegral {G : E → E → ℝ≥0∞} {μ : Measure E} [SFinite μ]
    (hG : Measurable (Function.uncurry G)) {f : E → ℝ≥0∞} (hf : Measurable f) :
    Measurable (kernelIntegral G μ f) := by
  refine Measurable.lintegral_prod_right ?_
  change Measurable fun p : E × E ↦ Function.uncurry G p * f p.2
  exact hG.mul (hf.comp measurable_snd)
/-- Uniform finiteness/boundedness of the kernel integral `Gq` on `E`. -/
def IsBoundedKernelIntegral (G : E → E → ℝ≥0∞) (μ : Measure E) (q : E → ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ x : E, kernelIntegral G μ q x ≤ C
theorem isBoundedKernelIntegral_def (G : E → E → ℝ≥0∞) (μ : Measure E) (q : E → ℝ≥0∞) :
    IsBoundedKernelIntegral G μ q = ∃ C : ℝ≥0, ∀ x : E, kernelIntegral G μ q x ≤ C := by rfl
@[simp, grind =] theorem isBoundedKernelIntegral_iff (G : E → E → ℝ≥0∞) (μ : Measure E)
    (q : E → ℝ≥0∞) :
    IsBoundedKernelIntegral G μ q ↔ ∃ C : ℝ≥0, ∀ x : E, kernelIntegral G μ q x ≤ C := by rfl
/-- `Gq` is uniformly bounded if and only if its supremum in `ℝ≥0∞` is strictly less than `⊤`. -/
theorem isBoundedKernelIntegral_iff_iSup_lt_top {G : E → E → ℝ≥0∞} {μ : Measure E} {q : E → ℝ≥0∞} :
    IsBoundedKernelIntegral G μ q ↔ (⨆ x : E, kernelIntegral G μ q x) < ⊤ := by
  refine ⟨fun ⟨C, hC⟩ ↦ (iSup_le hC).trans_lt ENNReal.coe_lt_top, fun h ↦ ?_⟩
  exact ⟨(⨆ x : E, kernelIntegral G μ q x).toNNReal, fun x ↦ by
    rw [ENNReal.coe_toNNReal h.ne]; exact le_iSup (kernelIntegral G μ q) x⟩
/-- Pointwise finiteness of `kernelIntegral G μ q x` under `IsBoundedKernelIntegral G μ q`. -/
theorem IsBoundedKernelIntegral.lt_top {G : E → E → ℝ≥0∞} {μ : Measure E} {q : E → ℝ≥0∞}
    (hq : IsBoundedKernelIntegral G μ q) (x : E) : kernelIntegral G μ q x < ⊤ :=
  (le_iSup (kernelIntegral G μ q) x).trans_lt (isBoundedKernelIntegral_iff_iSup_lt_top.mp hq)
/-- The real supremum norm `‖Gq‖_∞ = ⨆ x, (Gq(x)).toReal` of the kernel integral `Gq`. -/
def kernelIntegralSupNorm (G : E → E → ℝ≥0∞) (μ : Measure E) (q : E → ℝ≥0∞) : ℝ :=
  ⨆ x : E, (kernelIntegral G μ q x).toReal
theorem kernelIntegralSupNorm_def (G : E → E → ℝ≥0∞) (μ : Measure E) (q : E → ℝ≥0∞) :
    kernelIntegralSupNorm G μ q = ⨆ x : E, (kernelIntegral G μ q x).toReal := by rfl
/-- The supremum norm `kernelIntegralSupNorm G μ q` is always nonnegative. -/
theorem kernelIntegralSupNorm_nonneg (G : E → E → ℝ≥0∞) (μ : Measure E) (q : E → ℝ≥0∞) :
    0 ≤ kernelIntegralSupNorm G μ q := Real.iSup_nonneg fun _ ↦ ENNReal.toReal_nonneg
/-- On an empty space `E`, `kernelIntegralSupNorm G μ q` vanishes. -/
theorem kernelIntegralSupNorm_eq_zero_of_isEmpty [IsEmpty E] (G : E → E → ℝ≥0∞) (μ : Measure E)
    (q : E → ℝ≥0∞) : kernelIntegralSupNorm G μ q = 0 := Real.iSup_of_isEmpty _
/-- Under `IsBoundedKernelIntegral G μ q`, `(Gq(x)).toReal ≤ kernelIntegralSupNorm G μ q`. -/
theorem toReal_kernelIntegral_le_supNorm {G : E → E → ℝ≥0∞} {μ : Measure E} {q : E → ℝ≥0∞}
    (hq : IsBoundedKernelIntegral G μ q) (x : E) :
    (kernelIntegral G μ q x).toReal ≤ kernelIntegralSupNorm G μ q := by
  obtain ⟨C, hC⟩ := hq; rw [kernelIntegralSupNorm_def]
  exact le_ciSup (f := fun z ↦ (kernelIntegral G μ q z).toReal)
    ⟨(C : ℝ), Set.forall_mem_range.2 fun y ↦ ENNReal.toReal_mono ENNReal.coe_ne_top (hC y)⟩ x
/-- Under `IsBoundedKernelIntegral G μ q`, a nonnegative `C` bounds `kernelIntegralSupNorm G μ q`
if and only if it bounds `(Gq(x)).toReal` for every `x : E`. -/
theorem kernelIntegralSupNorm_le_iff {G : E → E → ℝ≥0∞} {μ : Measure E} {q : E → ℝ≥0∞}
    (hq : IsBoundedKernelIntegral G μ q) {C : ℝ} (hC : 0 ≤ C) :
    kernelIntegralSupNorm G μ q ≤ C ↔ ∀ x : E, (kernelIntegral G μ q x).toReal ≤ C :=
  ⟨fun h x ↦ (toReal_kernelIntegral_le_supNorm hq x).trans h, fun h ↦ Real.iSup_le h hC⟩
end KernelIntegral

section WeightedKernelOperator
variable {E : Type*} [MeasurableSpace E]

/-- Raw pointwise Bochner integral `(K_q f)(x) = ∫ y, f y * (G x y * q y).toReal ∂μ`. -/
def weightedKernelFun (G : E → E → ℝ≥0∞) (μ : Measure E) (q : E → ℝ≥0∞) (f : E → ℝ) (x : E) :
    ℝ := ∫ y, f y * (G x y * q y).toReal ∂μ
theorem weightedKernelFun_def (G : E → E → ℝ≥0∞) (μ : Measure E) (q : E → ℝ≥0∞) (f : E → ℝ) :
    weightedKernelFun G μ q f = fun x ↦ ∫ y, f y * (G x y * q y).toReal ∂μ := by rfl
@[simp, grind =] theorem weightedKernelFun_apply (G : E → E → ℝ≥0∞) (μ : Measure E) (q : E → ℝ≥0∞)
    (f : E → ℝ) (x : E) : weightedKernelFun G μ q f x = ∫ y, f y * (G x y * q y).toReal ∂μ := by rfl

/-- Domain condition ensuring that a measurable weight `q : E → ℝ≥0∞` has bounded `Gq` and induces
a continuous linear operator `K_q` on `BoundedBorelMap E ℝ` without assuming `[SFinite μ]`. -/
def MapsToBoundedBorel (G : E → E → ℝ≥0∞) (μ : Measure E) (q : E → ℝ≥0∞) : Prop :=
  Measurable q ∧ IsBoundedKernelIntegral G μ q ∧ (∀ x, Measurable (fun y ↦ G x y * q y)) ∧
    (∀ f : BoundedBorelMap E ℝ, Measurable (weightedKernelFun G μ q f))
theorem mapsToBoundedBorel_def (G : E → E → ℝ≥0∞) (μ : Measure E) (q : E → ℝ≥0∞) :
    MapsToBoundedBorel G μ q = (Measurable q ∧ IsBoundedKernelIntegral G μ q ∧
      (∀ x, Measurable (fun y ↦ G x y * q y)) ∧
      (∀ f : BoundedBorelMap E ℝ, Measurable (weightedKernelFun G μ q f))) := by rfl
@[simp, grind =] theorem mapsToBoundedBorel_iff (G : E → E → ℝ≥0∞) (μ : Measure E) (q : E → ℝ≥0∞) :
    MapsToBoundedBorel G μ q ↔ Measurable q ∧ IsBoundedKernelIntegral G μ q ∧
      (∀ x, Measurable (fun y ↦ G x y * q y)) ∧
      (∀ f : BoundedBorelMap E ℝ, Measurable (weightedKernelFun G μ q f)) := by rfl
/-- Measurability of `q` from `MapsToBoundedBorel G μ q`. -/
theorem MapsToBoundedBorel.measurable {G : E → E → ℝ≥0∞} {μ : Measure E} {q : E → ℝ≥0∞}
    (hq : MapsToBoundedBorel G μ q) : Measurable q := hq.1
/-- Uniform boundedness of `Gq` from `MapsToBoundedBorel G μ q`. -/
theorem MapsToBoundedBorel.isBoundedKernelIntegral {G : E → E → ℝ≥0∞} {μ : Measure E}
    {q : E → ℝ≥0∞} (hq : MapsToBoundedBorel G μ q) : IsBoundedKernelIntegral G μ q := hq.2.1
/-- Fiberwise measurability of `y ↦ G x y * q y` from `MapsToBoundedBorel G μ q`. -/
theorem MapsToBoundedBorel.measurable_mul {G : E → E → ℝ≥0∞} {μ : Measure E} {q : E → ℝ≥0∞}
    (hq : MapsToBoundedBorel G μ q) (x : E) : Measurable (fun y ↦ G x y * q y) := hq.2.2.1 x
/-- Measurability of `weightedKernelFun G μ q f` for every bounded Borel map `f`. -/
theorem MapsToBoundedBorel.measurable_weightedKernelFun {G : E → E → ℝ≥0∞} {μ : Measure E}
    {q : E → ℝ≥0∞} (hq : MapsToBoundedBorel G μ q) (f : BoundedBorelMap E ℝ) :
    Measurable (weightedKernelFun G μ q f) := hq.2.2.2 f
private lemma integrable_weightedKernel_of_lt_top {G : E → E → ℝ≥0∞} {μ : Measure E}
    {q : E → ℝ≥0∞} {x : E} (hm : Measurable (fun y ↦ G x y * q y))
    (hlt : kernelIntegral G μ q x < ⊤) (f : BoundedBorelMap E ℝ) :
    Integrable (fun y ↦ f y * (G x y * q y).toReal) μ := by
  refine ((integrable_toReal_of_lintegral_ne_top hm.aemeasurable hlt.ne).const_mul ‖f‖).mono'
    (f.measurable.mul hm.ennreal_toReal).aestronglyMeasurable (.of_forall fun y ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm y) ENNReal.toReal_nonneg
/-- Under `MapsToBoundedBorel G μ q`, `y ↦ (G x y * q y).toReal` is integrable for every `x`. -/
theorem MapsToBoundedBorel.integrable_toReal_mul {G : E → E → ℝ≥0∞} {μ : Measure E}
    {q : E → ℝ≥0∞} (hq : MapsToBoundedBorel G μ q) (x : E) :
    Integrable (fun y ↦ (G x y * q y).toReal) μ :=
  integrable_toReal_of_lintegral_ne_top (hq.measurable_mul x).aemeasurable
    (hq.isBoundedKernelIntegral.lt_top x).ne
/-- Under `MapsToBoundedBorel G μ q`, `∫ y, (G x y * q y).toReal ∂μ = (Gq(x)).toReal`. -/
theorem MapsToBoundedBorel.integral_toReal_mul {G : E → E → ℝ≥0∞} {μ : Measure E}
    {q : E → ℝ≥0∞} (hq : MapsToBoundedBorel G μ q) (x : E) :
    ∫ y, (G x y * q y).toReal ∂μ = (kernelIntegral G μ q x).toReal :=
  integral_toReal (hq.measurable_mul x).aemeasurable
    (ae_lt_top (hq.measurable_mul x) (hq.isBoundedKernelIntegral.lt_top x).ne)
/-- Under `MapsToBoundedBorel G μ q`, `y ↦ f y * (G x y * q y).toReal` is integrable. -/
theorem MapsToBoundedBorel.integrable_weightedKernel {G : E → E → ℝ≥0∞} {μ : Measure E}
    {q : E → ℝ≥0∞} (hq : MapsToBoundedBorel G μ q) (f : BoundedBorelMap E ℝ) (x : E) :
    Integrable (fun y ↦ f y * (G x y * q y).toReal) μ :=
  integrable_weightedKernel_of_lt_top (hq.measurable_mul x)
    (hq.isBoundedKernelIntegral.lt_top x) f
private lemma abs_weightedKernelFun_le_toReal_of_lt_top {G : E → E → ℝ≥0∞} {μ : Measure E}
    {q : E → ℝ≥0∞} {x : E} (hm : Measurable (fun y ↦ G x y * q y))
    (hlt : kernelIntegral G μ q x < ⊤) (f : BoundedBorelMap E ℝ) :
    |weightedKernelFun G μ q f x| ≤ ‖f‖ * (kernelIntegral G μ q x).toReal := by
  rw [← Real.norm_eq_abs, weightedKernelFun_apply]
  have hw := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hlt.ne
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (integrable_weightedKernel_of_lt_top hm hlt f).norm (hw.const_mul ‖f‖) fun y ↦ ?_).trans ?_)
  · rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm y) ENNReal.toReal_nonneg
  · rw [integral_const_mul, integral_toReal hm.aemeasurable (ae_lt_top hm hlt.ne),
      kernelIntegral_apply]
/-- Pointwise bound `|(K_q f)(x)| ≤ ‖f‖ * (Gq(x)).toReal` for `f : BoundedBorelMap E ℝ`. -/
theorem abs_weightedKernelFun_le_toReal {G : E → E → ℝ≥0∞} {μ : Measure E} {q : E → ℝ≥0∞}
    (hq : MapsToBoundedBorel G μ q) (f : BoundedBorelMap E ℝ) (x : E) :
    |weightedKernelFun G μ q f x| ≤ ‖f‖ * (kernelIntegral G μ q x).toReal :=
  abs_weightedKernelFun_le_toReal_of_lt_top (hq.measurable_mul x)
    (hq.isBoundedKernelIntegral.lt_top x) f
/-- Uniform bound `|(K_q f)(x)| ≤ ‖f‖ * ‖Gq‖_∞` for `f : BoundedBorelMap E ℝ`. -/
theorem abs_weightedKernelFun_le_supNorm {G : E → E → ℝ≥0∞} {μ : Measure E} {q : E → ℝ≥0∞}
    (hq : MapsToBoundedBorel G μ q) (f : BoundedBorelMap E ℝ) (x : E) :
    |weightedKernelFun G μ q f x| ≤ ‖f‖ * kernelIntegralSupNorm G μ q :=
  (abs_weightedKernelFun_le_toReal hq f x).trans <|
    mul_le_mul_of_nonneg_left (toReal_kernelIntegral_le_supNorm hq.isBoundedKernelIntegral x)
      (norm_nonneg f)
/-- Evaluating `weightedKernelFun` at the constant map `1` recovers `(Gq(x)).toReal`. -/
theorem weightedKernelFun_const_one {G : E → E → ℝ≥0∞} {μ : Measure E} {q : E → ℝ≥0∞}
    (hq : MapsToBoundedBorel G μ q) (x : E) :
    weightedKernelFun G μ q (BoundedBorelMap.const 1) x = (kernelIntegral G μ q x).toReal := by
  rw [weightedKernelFun_apply, ← hq.integral_toReal_mul x]
  simp only [BoundedBorelMap.const_apply, one_mul]
/-- For nonnegative `f : BoundedBorelMap E ℝ`, `ENNReal.ofReal ((K_q f)(x)) = G(fq)(x)`. -/
theorem ofReal_weightedKernelFun_eq_kernelIntegral {G : E → E → ℝ≥0∞} {μ : Measure E}
    {q : E → ℝ≥0∞} (hq : MapsToBoundedBorel G μ q) {f : BoundedBorelMap E ℝ}
    (hf : ∀ y, 0 ≤ f y) (x : E) :
    ENNReal.ofReal (weightedKernelFun G μ q f x) =
      kernelIntegral G μ (fun y ↦ ENNReal.ofReal (f y) * q y) x := by
  rw [weightedKernelFun_apply, kernelIntegral_apply,
    ofReal_integral_eq_lintegral_ofReal (hq.integrable_weightedKernel f x)
      (.of_forall fun y ↦ mul_nonneg (hf y) ENNReal.toReal_nonneg)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_lt_top (hq.measurable_mul x) (hq.isBoundedKernelIntegral.lt_top x).ne]
    with y hy
  rw [ENNReal.ofReal_mul (hf y), ENNReal.ofReal_toReal hy.ne, mul_left_comm]
/-- The zero weight always satisfies `MapsToBoundedBorel`. -/
theorem MapsToBoundedBorel.zero (G : E → E → ℝ≥0∞) (μ : Measure E) :
    MapsToBoundedBorel G μ 0 := by
  refine ⟨measurable_const, ⟨0, fun x ↦ by simp⟩, fun _ ↦ by simp [measurable_const], fun f ↦ ?_⟩
  rw [show weightedKernelFun G μ 0 f = 0 by ext x; simp [weightedKernelFun]]; exact measurable_const
private lemma weightedKernelFun_add_weight {G : E → E → ℝ≥0∞} {μ : Measure E}
    {q₁ q₂ : E → ℝ≥0∞} (hm₁ : ∀ x, Measurable (fun y ↦ G x y * q₁ y))
    (hb₁ : IsBoundedKernelIntegral G μ q₁) (hm₂ : ∀ x, Measurable (fun y ↦ G x y * q₂ y))
    (hb₂ : IsBoundedKernelIntegral G μ q₂) (f : BoundedBorelMap E ℝ) (x : E) :
    weightedKernelFun G μ (q₁ + q₂) f x =
      weightedKernelFun G μ q₁ f x + weightedKernelFun G μ q₂ f x := by
  rw [weightedKernelFun_apply, weightedKernelFun_apply, weightedKernelFun_apply,
    ← integral_add (integrable_weightedKernel_of_lt_top (hm₁ x) (hb₁.lt_top x) f)
      (integrable_weightedKernel_of_lt_top (hm₂ x) (hb₂.lt_top x) f)]
  refine integral_congr_ae ?_
  filter_upwards [ae_lt_top (hm₁ x) (hb₁.lt_top x).ne, ae_lt_top (hm₂ x) (hb₂.lt_top x).ne]
    with y hy₁ hy₂
  simp only [Pi.add_apply, mul_add, ENNReal.toReal_add hy₁.ne hy₂.ne]
/-- Closure of `MapsToBoundedBorel` under addition of weights. -/
theorem MapsToBoundedBorel.add {G : E → E → ℝ≥0∞} {μ : Measure E} {q₁ q₂ : E → ℝ≥0∞}
    (hq₁ : MapsToBoundedBorel G μ q₁) (hq₂ : MapsToBoundedBorel G μ q₂) :
    MapsToBoundedBorel G μ (q₁ + q₂) := by
  obtain ⟨C₁, hC₁⟩ := hq₁.isBoundedKernelIntegral; obtain ⟨C₂, hC₂⟩ := hq₂.isBoundedKernelIntegral
  refine ⟨hq₁.measurable.add hq₂.measurable, ⟨C₁ + C₂, fun x ↦ ?_⟩, fun x ↦ ?_, fun f ↦ ?_⟩
  · rw [kernelIntegral_add_of_measurable_mul hq₁.measurable_mul q₂, Pi.add_apply, ENNReal.coe_add]
    exact add_le_add (hC₁ x) (hC₂ x)
  · simp only [Pi.add_apply, mul_add]; exact (hq₁.measurable_mul x).add (hq₂.measurable_mul x)
  · rw [show weightedKernelFun G μ (q₁ + q₂) f =
      weightedKernelFun G μ q₁ f + weightedKernelFun G μ q₂ f from
      funext (weightedKernelFun_add_weight hq₁.measurable_mul hq₁.isBoundedKernelIntegral
        hq₂.measurable_mul hq₂.isBoundedKernelIntegral f)]
    exact (hq₁.measurable_weightedKernelFun f).add (hq₂.measurable_weightedKernelFun f)
private lemma weightedKernelFun_smul_weight {G : E → E → ℝ≥0∞} {μ : Measure E} (c : ℝ≥0)
    (q : E → ℝ≥0∞) (f : BoundedBorelMap E ℝ) (x : E) :
    weightedKernelFun G μ (c • q) f x = (c : ℝ) * weightedKernelFun G μ q f x := by
  simp only [weightedKernelFun_apply, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [show (fun y ↦ f y * (G x y * (↑c * q y)).toReal) =
    fun y ↦ (c : ℝ) * (f y * (G x y * q y).toReal) by
      ext y; rw [mul_left_comm (G x y), ENNReal.toReal_mul, ENNReal.coe_toReal, mul_left_comm]]
  exact integral_const_mul _ _
/-- Closure of `MapsToBoundedBorel` under nonnegative scalar multiplication `c : ℝ≥0`. -/
theorem MapsToBoundedBorel.smul {G : E → E → ℝ≥0∞} {μ : Measure E} (c : ℝ≥0) {q : E → ℝ≥0∞}
    (hq : MapsToBoundedBorel G μ q) : MapsToBoundedBorel G μ (c • q) := by
  obtain ⟨C, hC⟩ := hq.isBoundedKernelIntegral
  refine ⟨hq.measurable.const_smul c, ⟨c * C, fun x ↦ ?_⟩, fun x ↦ ?_, fun f ↦ ?_⟩
  · rw [kernelIntegral_smul, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul]
    exact mul_le_mul' le_rfl (hC x)
  · rw [show (fun y ↦ G x y * (c • q) y) = fun y ↦ (c : ℝ≥0∞) * (G x y * q y) by
      ext y; simp [ENNReal.smul_def, mul_left_comm]]
    exact (hq.measurable_mul x).const_mul _
  · rw [show weightedKernelFun G μ (c • q) f = (c : ℝ) • weightedKernelFun G μ q f from
      funext (weightedKernelFun_smul_weight c q f)]
    exact (hq.measurable_weightedKernelFun f).const_smul (c : ℝ)
/-- On an `SFinite` measure space, every measurable weight `q` with bounded `Gq` satisfies
`MapsToBoundedBorel G μ q` whenever `G` is jointly measurable. -/
theorem mapsToBoundedBorel_of_sFinite {G : E → E → ℝ≥0∞} {μ : Measure E} [SFinite μ]
    (hG : Measurable (Function.uncurry G)) {q : E → ℝ≥0∞} (hq : Measurable q)
    (hbdd : IsBoundedKernelIntegral G μ q) : MapsToBoundedBorel G μ q := by
  refine ⟨hq, hbdd, fun x ↦ (hG.comp (measurable_prodMk_left (x := x))).mul hq, fun f ↦ ?_⟩
  have hmeas : Measurable (Function.uncurry fun x y : E ↦ f y * (G x y * q y).toReal) := by
    change Measurable fun p : E × E ↦ f p.2 * (Function.uncurry G p * q p.2).toReal
    exact (f.measurable.comp measurable_snd).mul ((hG.mul (hq.comp measurable_snd)).ennreal_toReal)
  exact hmeas.stronglyMeasurable.integral_prod_right.measurable

private def weightedKernelMap {G : E → E → ℝ≥0∞} {μ : Measure E} {q : E → ℝ≥0∞}
    (hq : MapsToBoundedBorel G μ q) (f : BoundedBorelMap E ℝ) : BoundedBorelMap E ℝ :=
  BoundedBorelMap.ofFunction (weightedKernelFun G μ q f) (hq.measurable_weightedKernelFun f)
    ⟨kernelIntegralSupNorm G μ q * ‖f‖,
      mul_nonneg (kernelIntegralSupNorm_nonneg G μ q) (norm_nonneg f), fun x ↦ by
        rw [mul_comm, Real.norm_eq_abs]; exact abs_weightedKernelFun_le_supNorm hq f x⟩
private lemma weightedKernelMap_apply {G : E → E → ℝ≥0∞} {μ : Measure E} {q : E → ℝ≥0∞}
    (hq : MapsToBoundedBorel G μ q) (f : BoundedBorelMap E ℝ) (x : E) :
    weightedKernelMap hq f x = weightedKernelFun G μ q f x := BoundedBorelMap.ofFunction_apply ..
private def weightedKernelLM {G : E → E → ℝ≥0∞} {μ : Measure E} {q : E → ℝ≥0∞}
    (hq : MapsToBoundedBorel G μ q) : BoundedBorelMap E ℝ →ₗ[ℝ] BoundedBorelMap E ℝ where
  toFun := weightedKernelMap hq
  map_add' f g := by
    ext x; simp only [BoundedBorelMap.add_apply, weightedKernelMap_apply, weightedKernelFun_apply]
    rw [show (fun y ↦ (f y + g y) * (G x y * q y).toReal) =
      fun y ↦ f y * (G x y * q y).toReal + g y * (G x y * q y).toReal from
      funext fun y ↦ add_mul (f y) (g y) _]
    exact integral_add (hq.integrable_weightedKernel f x) (hq.integrable_weightedKernel g x)
  map_smul' c f := by
    ext x; simp only [RingHom.id_apply, BoundedBorelMap.smul_apply, smul_eq_mul,
      weightedKernelMap_apply, weightedKernelFun_apply]
    rw [show (fun y ↦ c * f y * (G x y * q y).toReal) =
      fun y ↦ c * (f y * (G x y * q y).toReal) from funext fun y ↦ mul_assoc c (f y) _]
    exact integral_const_mul c _

/-- The continuous `ℝ`-linear weighted integral operator `K_q : ℰ_b →L[ℝ] ℰ_b` on
`BoundedBorelMap E ℝ` associated with `hq : MapsToBoundedBorel G μ q`. -/
def weightedKernelCLM (G : E → E → ℝ≥0∞) (μ : Measure E) (q : E → ℝ≥0∞)
    (hq : MapsToBoundedBorel G μ q) : BoundedBorelMap E ℝ →L[ℝ] BoundedBorelMap E ℝ :=
  LinearMap.mkContinuous (weightedKernelLM hq) (kernelIntegralSupNorm G μ q) fun f ↦ by
    refine (BoundedBorelMap.norm_le
      (mul_nonneg (kernelIntegralSupNorm_nonneg G μ q) (norm_nonneg f))).2 fun x ↦ ?_
    change ‖weightedKernelMap hq f x‖ ≤ kernelIntegralSupNorm G μ q * ‖f‖
    rw [weightedKernelMap_apply, mul_comm, Real.norm_eq_abs]
    exact abs_weightedKernelFun_le_supNorm hq f x
@[simp, grind =] theorem weightedKernelCLM_apply (G : E → E → ℝ≥0∞) (μ : Measure E) (q : E → ℝ≥0∞)
    (hq : MapsToBoundedBorel G μ q) (f : BoundedBorelMap E ℝ) (x : E) :
    weightedKernelCLM G μ q hq f x = weightedKernelFun G μ q f x := weightedKernelMap_apply hq f x
/-- Exact operator-norm identity `‖K_q‖ = ‖Gq‖_∞` on `BoundedBorelMap E ℝ`. -/
theorem norm_weightedKernelCLM {G : E → E → ℝ≥0∞} {μ : Measure E} {q : E → ℝ≥0∞}
    (hq : MapsToBoundedBorel G μ q) :
    ‖weightedKernelCLM G μ q hq‖ = kernelIntegralSupNorm G μ q := by
  refine le_antisymm
    (LinearMap.mkContinuous_norm_le _ (kernelIntegralSupNorm_nonneg G μ q) _) ?_
  cases isEmpty_or_nonempty E with
  | inl hE => rw [kernelIntegralSupNorm_eq_zero_of_isEmpty G μ q]; exact norm_nonneg _
  | inr hE =>
    refine (kernelIntegralSupNorm_le_iff hq.isBoundedKernelIntegral (norm_nonneg _)).2 fun x ↦ ?_
    let oneMap : BoundedBorelMap E ℝ := BoundedBorelMap.const 1
    have hone : ‖oneMap‖ = 1 := by
      change ‖(BoundedBorelMap.const (1 : ℝ) : BoundedBorelMap E ℝ)‖ = 1
      rw [BoundedBorelMap.norm_const, norm_one]
    calc (kernelIntegral G μ q x).toReal
        = weightedKernelCLM G μ q hq oneMap x := by
            rw [weightedKernelCLM_apply, weightedKernelFun_const_one hq x]
      _ ≤ ‖weightedKernelCLM G μ q hq oneMap x‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ ‖weightedKernelCLM G μ q hq oneMap‖ := BoundedBorelMap.norm_coe_le_norm _ x
      _ ≤ ‖weightedKernelCLM G μ q hq‖ * ‖oneMap‖ :=
            ContinuousLinearMap.le_opNorm (weightedKernelCLM G μ q hq) oneMap
      _ = ‖weightedKernelCLM G μ q hq‖ := by rw [hone, mul_one]
@[simp] theorem weightedKernelCLM_zero (G : E → E → ℝ≥0∞) (μ : Measure E)
    (h0 : MapsToBoundedBorel G μ 0) : weightedKernelCLM G μ 0 h0 = 0 := by
  ext f x; simp [weightedKernelFun]
/-- Additivity of `K_q` with respect to the weight `q`. -/
theorem weightedKernelCLM_add {G : E → E → ℝ≥0∞} {μ : Measure E} {q₁ q₂ : E → ℝ≥0∞}
    (hq₁ : MapsToBoundedBorel G μ q₁) (hq₂ : MapsToBoundedBorel G μ q₂)
    (hq₁₂ : MapsToBoundedBorel G μ (q₁ + q₂)) :
    weightedKernelCLM G μ (q₁ + q₂) hq₁₂ =
      weightedKernelCLM G μ q₁ hq₁ + weightedKernelCLM G μ q₂ hq₂ := by
  ext f x; rw [FunLike.coe_add, Pi.add_apply, BoundedBorelMap.add_apply, weightedKernelCLM_apply,
    weightedKernelCLM_apply, weightedKernelCLM_apply]
  exact weightedKernelFun_add_weight hq₁.measurable_mul hq₁.isBoundedKernelIntegral
    hq₂.measurable_mul hq₂.isBoundedKernelIntegral f x
/-- Nonnegative scalar homogeneity of `K_q` with respect to `c : ℝ≥0`. -/
theorem weightedKernelCLM_smul {G : E → E → ℝ≥0∞} {μ : Measure E} (c : ℝ≥0) {q : E → ℝ≥0∞}
    (hq : MapsToBoundedBorel G μ q) (hcq : MapsToBoundedBorel G μ (c • q)) :
    weightedKernelCLM G μ (c • q) hcq = (c : ℝ) • weightedKernelCLM G μ q hq := by
  ext f x; rw [FunLike.coe_smul, Pi.smul_apply, BoundedBorelMap.smul_apply, smul_eq_mul,
    weightedKernelCLM_apply, weightedKernelCLM_apply]
  exact weightedKernelFun_smul_weight c q f x
end WeightedKernelOperator

section Classes
variable {E : Type*} [MeasurableSpace E]

/-- Uniform integrability of a family `F ⊆ ℰ⁺` on a general measure space via integrable majorant
cutoffs: every `f ∈ F` is measurable and for each `ε > 0` some integrable `g : E → ℝ≥0∞` satisfies
`∫⁻ y in {y | g y ≤ f y}, f y ∂μ ≤ ε` for all `f ∈ F`. -/
def IsUniformlyIntegrableSet (μ : Measure E) (F : Set (E → ℝ≥0∞)) : Prop :=
  (∀ f ∈ F, Measurable f) ∧ ∀ ε : ℝ≥0, 0 < ε → ∃ g : E → ℝ≥0∞, Measurable g ∧
    (∫⁻ y, g y ∂μ) < ⊤ ∧ ∀ f ∈ F, ∫⁻ y in {y | g y ≤ f y}, f y ∂μ ≤ ε
theorem isUniformlyIntegrableSet_def (μ : Measure E) (F : Set (E → ℝ≥0∞)) :
    IsUniformlyIntegrableSet μ F = ((∀ f ∈ F, Measurable f) ∧ ∀ ε : ℝ≥0, 0 < ε →
      ∃ g : E → ℝ≥0∞, Measurable g ∧ (∫⁻ y, g y ∂μ) < ⊤ ∧
        ∀ f ∈ F, ∫⁻ y in {y | g y ≤ f y}, f y ∂μ ≤ ε) := by rfl
@[simp, grind =] theorem isUniformlyIntegrableSet_iff (μ : Measure E) (F : Set (E → ℝ≥0∞)) :
    IsUniformlyIntegrableSet μ F ↔ (∀ f ∈ F, Measurable f) ∧ ∀ ε : ℝ≥0, 0 < ε →
      ∃ g : E → ℝ≥0∞, Measurable g ∧ (∫⁻ y, g y ∂μ) < ⊤ ∧
        ∀ f ∈ F, ∫⁻ y in {y | g y ≤ f y}, f y ∂μ ≤ ε := by rfl
/-- Strict-inequality form of `IsUniformlyIntegrableSet`: for every `ε > 0`, there exists an
integrable measurable `g` with `∫⁻ y in {y | g y < f y}, f y ∂μ < ε` for all `f ∈ F`. -/
theorem exists_strict_lt_of_isUniformlyIntegrableSet {μ : Measure E} {F : Set (E → ℝ≥0∞)}
    (hF : IsUniformlyIntegrableSet μ F) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ g : E → ℝ≥0∞, Measurable g ∧ (∫⁻ y, g y ∂μ) < ⊤ ∧
      ∀ f ∈ F, ∫⁻ y in {y | g y < f y}, f y ∂μ < ε := by
  obtain ⟨g, hg_meas, hg_int, hg_tail⟩ := hF.2 (ε / 2) (half_pos hε)
  refine ⟨g, hg_meas, hg_int, fun f hf ↦ ?_⟩
  calc ∫⁻ y in {y | g y < f y}, f y ∂μ
      ≤ ∫⁻ y in {y | g y ≤ f y}, f y ∂μ :=
        lintegral_mono_set fun y (hy : g y < f y) ↦ (hy.le : g y ≤ f y)
    _ ≤ ((ε / 2 : ℝ≥0) : ℝ≥0∞) := hg_tail f hf
    _ < (ε : ℝ≥0∞) := ENNReal.coe_lt_coe.2 (NNReal.half_lt_self hε.ne')

/-- The compact-operator weight class `ℱ_co(G)`. -/
def compactOperatorClass (G : E → E → ℝ≥0∞) (μ : Measure E) : Set (E → ℝ≥0∞) :=
  {q | ∃ hq : MapsToBoundedBorel G μ q, IsCompactOperator (weightedKernelCLM G μ q hq)}
theorem compactOperatorClass_def (G : E → E → ℝ≥0∞) (μ : Measure E) :
    compactOperatorClass G μ = {q | ∃ hq, IsCompactOperator (weightedKernelCLM G μ q hq)} := by rfl
@[simp, grind =] theorem mem_compactOperatorClass (G : E → E → ℝ≥0∞) (μ : Measure E)
    (q : E → ℝ≥0∞) : q ∈ compactOperatorClass G μ ↔
      ∃ hq : MapsToBoundedBorel G μ q, IsCompactOperator (weightedKernelCLM G μ q hq) := by rfl

/-- The uniformly integrable weight class `ℱ_ui(G)`. -/
def uniformIntegrableClass (G : E → E → ℝ≥0∞) (μ : Measure E) : Set (E → ℝ≥0∞) :=
  {q | Measurable q ∧ (∀ x, Measurable (fun y ↦ G x y * q y)) ∧
    IsUniformlyIntegrableSet μ (Set.range fun x : E ↦ fun y ↦ G x y * q y)}
theorem uniformIntegrableClass_def (G : E → E → ℝ≥0∞) (μ : Measure E) :
    uniformIntegrableClass G μ = {q | Measurable q ∧ (∀ x, Measurable (fun y ↦ G x y * q y)) ∧
      IsUniformlyIntegrableSet μ (Set.range fun x : E ↦ fun y ↦ G x y * q y)} := by rfl
@[simp, grind =] theorem mem_uniformIntegrableClass (G : E → E → ℝ≥0∞) (μ : Measure E)
    (q : E → ℝ≥0∞) : q ∈ uniformIntegrableClass G μ ↔ Measurable q ∧
      (∀ x, Measurable (fun y ↦ G x y * q y)) ∧
        IsUniformlyIntegrableSet μ (Set.range fun x : E ↦ fun y ↦ G x y * q y) := by rfl
/-- Characterization of `uniformIntegrableClass G μ` when `G` is jointly measurable. -/
theorem mem_uniformIntegrableClass_iff {G : E → E → ℝ≥0∞} {μ : Measure E}
    (hG : Measurable (Function.uncurry G)) {q : E → ℝ≥0∞} :
    q ∈ uniformIntegrableClass G μ ↔
      Measurable q ∧ IsUniformlyIntegrableSet μ (Set.range fun x : E ↦ fun y ↦ G x y * q y) :=
  ⟨fun hq ↦ ⟨hq.1, hq.2.2⟩, fun ⟨hq, hui⟩ ↦
    ⟨hq, fun x ↦ (hG.comp (measurable_prodMk_left (x := x))).mul hq, hui⟩⟩
/-- Characterization of `compactOperatorClass G μ` on an `SFinite` measure space. -/
theorem mem_compactOperatorClass_iff_of_sFinite {G : E → E → ℝ≥0∞} {μ : Measure E} [SFinite μ]
    (hG : Measurable (Function.uncurry G)) {q : E → ℝ≥0∞} :
    q ∈ compactOperatorClass G μ ↔
      ∃ (hq : Measurable q) (hbdd : IsBoundedKernelIntegral G μ q),
        IsCompactOperator (weightedKernelCLM G μ q (mapsToBoundedBorel_of_sFinite hG hq hbdd)) :=
  ⟨fun ⟨hm, hc⟩ ↦ ⟨hm.measurable, hm.isBoundedKernelIntegral, hc⟩,
    fun ⟨hq, hbdd, hc⟩ ↦ ⟨mapsToBoundedBorel_of_sFinite hG hq hbdd, hc⟩⟩
/-- Every `q ∈ uniformIntegrableClass G μ` has bounded kernel integral `Gq`. -/
theorem isBoundedKernelIntegral_of_mem_uniformIntegrableClass {G : E → E → ℝ≥0∞} {μ : Measure E}
    {q : E → ℝ≥0∞} (hq : q ∈ uniformIntegrableClass G μ) : IsBoundedKernelIntegral G μ q := by
  obtain ⟨g, hg_meas, hg_int, hg_tail⟩ := hq.2.2.2 1 zero_lt_one
  refine ⟨1 + (∫⁻ y, g y ∂μ).toNNReal, fun x ↦ ?_⟩
  let A : Set E := {y | g y ≤ G x y * q y}
  have hA : MeasurableSet A := measurableSet_le hg_meas (hq.2.1 x)
  have hpt : ∀ y, G x y * q y ≤ A.indicator (fun y ↦ G x y * q y) y + g y := fun y ↦ by
    by_cases hy : y ∈ A
    · simp [hy]
    · simp only [Set.indicator_of_notMem hy, zero_add]; exact le_of_not_ge hy
  calc kernelIntegral G μ q x
      ≤ ∫⁻ y, (A.indicator (fun y ↦ G x y * q y) y + g y) ∂μ := lintegral_mono hpt
    _ = (∫⁻ y in A, G x y * q y ∂μ) + ∫⁻ y, g y ∂μ := by
          rw [lintegral_add_left ((hq.2.1 x).indicator hA) g, lintegral_indicator hA]
    _ ≤ (1 : ℝ≥0∞) + ∫⁻ y, g y ∂μ := add_le_add_left (hg_tail _ ⟨x, rfl⟩) _
    _ = ↑(1 + (∫⁻ y, g y ∂μ).toNNReal) := by
          rw [ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_toNNReal hg_int.ne]
/-- When `G` is jointly measurable, every `q ∈ uniformIntegrableClass G μ` satisfies
`MapsToBoundedBorel G μ q` without any `SFinite` assumption on `μ`. -/
theorem mapsToBoundedBorel_of_mem_uniformIntegrableClass {G : E → E → ℝ≥0∞} {μ : Measure E}
    (hG : Measurable (Function.uncurry G)) {q : E → ℝ≥0∞}
    (hq : q ∈ uniformIntegrableClass G μ) : MapsToBoundedBorel G μ q := by
  have hbdd := isBoundedKernelIntegral_of_mem_uniformIntegrableClass hq
  refine ⟨hq.1, hbdd, hq.2.1, fun f ↦ ?_⟩
  let εn : ℕ → ℝ≥0 := fun n ↦ 1 / (n + 1)
  have hex : ∀ n : ℕ, ∃ g : E → ℝ≥0∞, Measurable g ∧ (∫⁻ y, g y ∂μ) < ⊤ ∧
      ∀ x : E, ∫⁻ y in {y | g y ≤ G x y * q y}, G x y * q y ∂μ ≤ (εn n : ℝ≥0∞) := fun n ↦ by
    obtain ⟨g, hg_m, hg_i, hg_t⟩ := hq.2.2.2 (εn n) (by positivity)
    exact ⟨g, hg_m, hg_i, fun x ↦ hg_t _ ⟨x, rfl⟩⟩
  choose g hg_meas hg_int hg_tail using hex
  let S : Set E := ⋃ n : ℕ, {y | 0 < g n y}
  have hS_meas : MeasurableSet S :=
    MeasurableSet.iUnion fun n ↦ measurableSet_lt measurable_const (hg_meas n)
  let B : ℕ × ℕ → Set E := fun p ↦ {y | ((p.2 + 1 : ℝ≥0∞)⁻¹) ≤ g p.1 y}
  have hSigma : SigmaFinite (μ.restrict S) := by
    refine Measure.sigmaFinite_of_countable
      ((Set.countable_singleton Sᶜ).union (Set.countable_range B)) ?_ ?_
    · rintro t (rfl | ⟨⟨n, k⟩, rfl⟩)
      · simp [Measure.restrict_apply hS_meas.compl]
      · have hmarkov : ((k + 1 : ℝ≥0∞)⁻¹) * μ (B (n, k)) ≤ ∫⁻ y, g n y ∂μ :=
          (setLIntegral_const (B (n, k)) _).symm.trans_le
            ((setLIntegral_mono (hg_meas n) fun _ hy ↦ hy).trans (setLIntegral_le_lintegral _ _))
        have hpos : (k + 1 : ℝ≥0∞) ≠ 0 := by positivity
        have hntop : (k + 1 : ℝ≥0∞) ≠ ⊤ := by finiteness
        have hμBk : μ (B (n, k)) < ⊤ := by
          rw [show μ (B (n, k)) = (k + 1 : ℝ≥0∞) * (((k + 1 : ℝ≥0∞)⁻¹) * μ (B (n, k))) by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hpos hntop, one_mul]]
          exact (mul_le_mul' le_rfl hmarkov).trans_lt (ENNReal.mul_lt_top hntop.lt_top (hg_int n))
        exact (Measure.restrict_apply_le S (B (n, k))).trans_lt hμBk
    · refine Set.eq_univ_of_forall fun y ↦ ?_
      by_cases hyS : y ∈ S
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hyS
        by_cases htop : g n y = ⊤
        · exact Set.mem_sUnion.mpr ⟨B (n, 0), Set.mem_union_right _ ⟨(n, 0), rfl⟩,
            by simp [B, htop]⟩
        · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hn.ne' htop)
          refine Set.mem_sUnion.mpr ⟨B (n, k), Set.mem_union_right _ ⟨(n, k), rfl⟩, ?_⟩
          change ((k + 1 : ℝ≥0∞)⁻¹) ≤ g n y
          rw [← ENNReal.ofReal_toReal htop, show ((k + 1 : ℝ≥0∞)⁻¹) =
            ENNReal.ofReal (1 / (k + 1 : ℝ)) by
              rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity),
                ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one, ENNReal.ofReal_natCast,
                ENNReal.ofReal_one]]
          exact ENNReal.ofReal_le_ofReal hk.le
      · exact Set.mem_sUnion.mpr ⟨Sᶜ, Set.mem_union_left _ rfl, hyS⟩
  have hbddS : IsBoundedKernelIntegral G (μ.restrict S) q :=
    let ⟨C, hC⟩ := hbdd; ⟨C, fun x ↦ (setLIntegral_le_lintegral S _).trans (hC x)⟩
  have hmapsS := mapsToBoundedBorel_of_sFinite hG hq.1 hbddS
  have heq : weightedKernelFun G μ q f = weightedKernelFun G (μ.restrict S) q f := by
    ext x
    have hcompl_zero : ∫⁻ y in Sᶜ, G x y * q y ∂μ = 0 := by
      have htend : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)) atTop (𝓝 0) :=
        ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      refine le_antisymm (ge_of_tendsto' htend fun n ↦ ?_) zero_le
      have hsub : Sᶜ ⊆ {y | g n y ≤ G x y * q y} := fun y hy ↦ by
        have hgn0 : g n y = 0 := nonpos_iff_eq_zero.mp
          (not_lt.mp fun hpos : 0 < g n y ↦ hy (Set.mem_iUnion.mpr ⟨n, hpos⟩))
        simp [hgn0]
      exact (lintegral_mono_set hsub).trans ((hg_tail n x).trans_eq (by simp [εn, one_div]))
    have hae_zero : ∀ᵐ y ∂(μ.restrict Sᶜ), f y * (G x y * q y).toReal = 0 := by
      filter_upwards [(lintegral_eq_zero_iff (hq.2.1 x)).mp hcompl_zero] with y hy; simp [hy]
    rw [weightedKernelFun_apply, weightedKernelFun_apply,
      ← integral_add_compl hS_meas
        (integrable_weightedKernel_of_lt_top (hq.2.1 x) (hbdd.lt_top x) f),
      integral_eq_zero_of_ae hae_zero, add_zero]
  rw [heq]; exact hmapsS.measurable_weightedKernelFun f
end Classes

section ClosureProperties
variable {E : Type*} [MeasurableSpace E]

/-- The zero weight belongs to `uniformIntegrableClass G μ`. -/
theorem zero_mem_uniformIntegrableClass (G : E → E → ℝ≥0∞) (μ : Measure E) :
    (0 : E → ℝ≥0∞) ∈ uniformIntegrableClass G μ := by
  refine ⟨measurable_const, fun _ ↦ by simp [measurable_const], ?_, fun ε _ ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩; simp [measurable_const]
  · refine ⟨0, measurable_const, by simp, ?_⟩; rintro _ ⟨x, rfl⟩; simp
/-- `uniformIntegrableClass G μ` is closed under addition. -/
theorem add_mem_uniformIntegrableClass {G : E → E → ℝ≥0∞} {μ : Measure E} {q₁ q₂ : E → ℝ≥0∞}
    (hq₁ : q₁ ∈ uniformIntegrableClass G μ) (hq₂ : q₂ ∈ uniformIntegrableClass G μ) :
    q₁ + q₂ ∈ uniformIntegrableClass G μ := by
  have hmul : ∀ x, Measurable (fun y ↦ G x y * (q₁ + q₂) y) := fun x ↦ by
    simp only [Pi.add_apply, mul_add]; exact (hq₁.2.1 x).add (hq₂.2.1 x)
  refine ⟨hq₁.1.add hq₂.1, hmul, by rintro _ ⟨x, rfl⟩; exact hmul x, fun ε hε ↦ ?_⟩
  obtain ⟨g₁, hg₁_m, hg₁_i, hg₁_t⟩ := hq₁.2.2.2 (ε / 4) (by positivity)
  obtain ⟨g₂, hg₂_m, hg₂_i, hg₂_t⟩ := hq₂.2.2.2 (ε / 4) (by positivity)
  refine ⟨fun y ↦ 2 * (g₁ y + g₂ y), (hg₁_m.add hg₂_m).const_mul 2, ?_, ?_⟩
  · rw [lintegral_const_mul' 2 _ (by finiteness), lintegral_add_left hg₁_m]
    exact ENNReal.mul_lt_top (by finiteness) (ENNReal.add_lt_top.2 ⟨hg₁_i, hg₂_i⟩)
  · rintro _ ⟨x, rfl⟩
    let f₁ : E → ℝ≥0∞ := fun y ↦ G x y * q₁ y; let f₂ : E → ℝ≥0∞ := fun y ↦ G x y * q₂ y
    let B : Set E := {y | 2 * (g₁ y + g₂ y) ≤ G x y * (q₁ + q₂) y}
    let A₁ : Set E := {y | g₁ y ≤ f₁ y}; let A₂ : Set E := {y | g₂ y ≤ f₂ y}
    have hB : MeasurableSet B := measurableSet_le ((hg₁_m.add hg₂_m).const_mul 2) (hmul x)
    have hA₁ : MeasurableSet A₁ := measurableSet_le hg₁_m (hq₁.2.1 x)
    have hA₂ : MeasurableSet A₂ := measurableSet_le hg₂_m (hq₂.2.1 x)
    have hpt : ∀ y, B.indicator (fun y ↦ G x y * (q₁ + q₂) y) y ≤
        2 * A₁.indicator f₁ y + 2 * A₂.indicator f₂ y := fun y ↦ by
      by_cases hyB : y ∈ B
      · have hyB' : 2 * (g₁ y + g₂ y) ≤ f₁ y + f₂ y := by simpa [B, f₁, f₂, mul_add] using hyB
        rw [Set.indicator_of_mem hyB]; simp only [Pi.add_apply, mul_add]
        rcases le_total (f₂ y) (f₁ y) with hle | hle
        · have h2 : 2 * (g₁ y + g₂ y) ≤ 2 * f₁ y :=
            hyB'.trans (by rw [two_mul]; exact add_le_add_right hle _)
          have hyA₁ : y ∈ A₁ := le_self_add.trans
            ((ENNReal.mul_le_mul_iff_right (by norm_num) (by finiteness)).mp h2)
          rw [Set.indicator_of_mem hyA₁]
          exact (show f₁ y + f₂ y ≤ 2 * f₁ y by rw [two_mul]; exact add_le_add_right hle _).trans
            le_self_add
        · have h2 : 2 * (g₁ y + g₂ y) ≤ 2 * f₂ y :=
            hyB'.trans (by rw [two_mul]; exact add_le_add_left hle _)
          have hyA₂ : y ∈ A₂ := le_add_self.trans
            ((ENNReal.mul_le_mul_iff_right (by norm_num) (by finiteness)).mp h2)
          rw [Set.indicator_of_mem hyA₂]
          exact (show f₁ y + f₂ y ≤ 2 * f₂ y by rw [two_mul]; exact add_le_add_left hle _).trans
            le_add_self
      · simp [hyB]
    calc ∫⁻ y in B, G x y * (q₁ + q₂) y ∂μ
        = ∫⁻ y, B.indicator (fun y ↦ G x y * (q₁ + q₂) y) y ∂μ :=
            (lintegral_indicator hB _).symm
      _ ≤ ∫⁻ y, (2 * A₁.indicator f₁ y + 2 * A₂.indicator f₂ y) ∂μ := lintegral_mono hpt
      _ = 2 * (∫⁻ y in A₁, f₁ y ∂μ) + 2 * (∫⁻ y in A₂, f₂ y ∂μ) := by
            rw [lintegral_add_left (((hq₁.2.1 x).indicator hA₁).const_mul 2),
              lintegral_const_mul' 2 _ (by finiteness), lintegral_const_mul' 2 _ (by finiteness),
              lintegral_indicator hA₁, lintegral_indicator hA₂]
      _ ≤ 2 * ((ε / 4 : ℝ≥0) : ℝ≥0∞) + 2 * ((ε / 4 : ℝ≥0) : ℝ≥0∞) := by
            gcongr; · exact hg₁_t _ ⟨x, rfl⟩
            · exact hg₂_t _ ⟨x, rfl⟩
      _ = (ε : ℝ≥0∞) := by norm_cast; ring_nf
/-- `uniformIntegrableClass G μ` is closed under nonnegative scalar multiplication `c : ℝ≥0`. -/
theorem smul_mem_uniformIntegrableClass {G : E → E → ℝ≥0∞} {μ : Measure E} (c : ℝ≥0)
    {q : E → ℝ≥0∞} (hq : q ∈ uniformIntegrableClass G μ) :
    c • q ∈ uniformIntegrableClass G μ := by
  by_cases hc : c = 0
  · subst hc; simpa using zero_mem_uniformIntegrableClass G μ
  have hmul : ∀ x, Measurable (fun y ↦ G x y * (c • q) y) := fun x ↦ by
    rw [show (fun y ↦ G x y * (c • q) y) = fun y ↦ (c : ℝ≥0∞) * (G x y * q y) by
      ext y; simp [ENNReal.smul_def, mul_left_comm]]
    exact (hq.2.1 x).const_mul _
  refine ⟨hq.1.const_smul c, hmul, by rintro _ ⟨x, rfl⟩; exact hmul x, fun ε hε ↦ ?_⟩
  obtain ⟨g, hg_m, hg_i, hg_t⟩ := hq.2.2.2 (ε / c) (div_pos hε (pos_iff_ne_zero.mpr hc))
  refine ⟨c • g, hg_m.const_smul c, ?_, ?_⟩
  · simp only [Pi.smul_apply, ENNReal.smul_def, smul_eq_mul]
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hg_i
  · rintro _ ⟨x, rfl⟩
    have hset : {y | (c • g) y ≤ G x y * (c • q) y} = {y | g y ≤ G x y * q y} := by
      ext y; simp only [Set.mem_ofPred_eq, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul]
      rw [mul_left_comm (G x y), ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.mpr hc)
        ENNReal.coe_ne_top]
    rw [hset]
    calc ∫⁻ y in {y | g y ≤ G x y * q y}, G x y * (c • q) y ∂μ
        = (c : ℝ≥0∞) * ∫⁻ y in {y | g y ≤ G x y * q y}, G x y * q y ∂μ := by
            simp only [Pi.smul_apply, ENNReal.smul_def, smul_eq_mul]
            simp_rw [mul_left_comm (G x _)]; exact lintegral_const_mul' _ _ ENNReal.coe_ne_top
      _ ≤ (c : ℝ≥0∞) * ((ε / c : ℝ≥0) : ℝ≥0∞) := mul_le_mul' le_rfl (hg_t _ ⟨x, rfl⟩)
      _ = (ε : ℝ≥0∞) := by rw [← ENNReal.coe_mul, mul_div_cancel₀ _ hc]
/-- `uniformIntegrableClass G μ` bundled as an `ℝ≥0`-convex cone in `E → ℝ≥0∞`. -/
def uniformIntegrableCone (G : E → E → ℝ≥0∞) (μ : Measure E) : ConvexCone ℝ≥0 (E → ℝ≥0∞) where
  carrier := uniformIntegrableClass G μ
  smul_mem' c _ _ hq := smul_mem_uniformIntegrableClass c hq
  add_mem' _ hq₁ _ hq₂ := add_mem_uniformIntegrableClass hq₁ hq₂
@[simp] theorem coe_uniformIntegrableCone (G : E → E → ℝ≥0∞) (μ : Measure E) :
    (uniformIntegrableCone G μ : Set (E → ℝ≥0∞)) = uniformIntegrableClass G μ := by rfl
@[simp] theorem mem_uniformIntegrableCone (G : E → E → ℝ≥0∞) (μ : Measure E) (q : E → ℝ≥0∞) :
    q ∈ uniformIntegrableCone G μ ↔ q ∈ uniformIntegrableClass G μ := by rfl

/-- The zero weight belongs to `compactOperatorClass G μ`. -/
theorem zero_mem_compactOperatorClass (G : E → E → ℝ≥0∞) (μ : Measure E) :
    (0 : E → ℝ≥0∞) ∈ compactOperatorClass G μ :=
  ⟨MapsToBoundedBorel.zero G μ, by rw [weightedKernelCLM_zero]; exact isCompactOperator_zero⟩
/-- `compactOperatorClass G μ` is closed under addition. -/
theorem add_mem_compactOperatorClass {G : E → E → ℝ≥0∞} {μ : Measure E} {q₁ q₂ : E → ℝ≥0∞}
    (hq₁ : q₁ ∈ compactOperatorClass G μ) (hq₂ : q₂ ∈ compactOperatorClass G μ) :
    q₁ + q₂ ∈ compactOperatorClass G μ :=
  let ⟨hm₁, hc₁⟩ := hq₁; let ⟨hm₂, hc₂⟩ := hq₂
  ⟨hm₁.add hm₂, by rw [weightedKernelCLM_add hm₁ hm₂ (hm₁.add hm₂)]; exact hc₁.add hc₂⟩
/-- `compactOperatorClass G μ` is closed under nonnegative scalar multiplication `c : ℝ≥0`. -/
theorem smul_mem_compactOperatorClass {G : E → E → ℝ≥0∞} {μ : Measure E} (c : ℝ≥0)
    {q : E → ℝ≥0∞} (hq : q ∈ compactOperatorClass G μ) : c • q ∈ compactOperatorClass G μ :=
  let ⟨hm, hc⟩ := hq
  ⟨hm.smul c, by rw [weightedKernelCLM_smul c hm (hm.smul c)]; exact hc.smul (c : ℝ)⟩
/-- `compactOperatorClass G μ` bundled as an `ℝ≥0`-convex cone in `E → ℝ≥0∞`. -/
def compactOperatorCone (G : E → E → ℝ≥0∞) (μ : Measure E) : ConvexCone ℝ≥0 (E → ℝ≥0∞) where
  carrier := compactOperatorClass G μ
  smul_mem' c _ _ hq := smul_mem_compactOperatorClass c hq
  add_mem' _ hq₁ _ hq₂ := add_mem_compactOperatorClass hq₁ hq₂
@[simp] theorem coe_compactOperatorCone (G : E → E → ℝ≥0∞) (μ : Measure E) :
    (compactOperatorCone G μ : Set (E → ℝ≥0∞)) = compactOperatorClass G μ := by rfl
@[simp] theorem mem_compactOperatorCone (G : E → E → ℝ≥0∞) (μ : Measure E) (q : E → ℝ≥0∞) :
    q ∈ compactOperatorCone G μ ↔ q ∈ compactOperatorClass G μ := by rfl
/-- Whenever `Gq` is bounded and `y ↦ G x y * q y` is measurable for every `x`, the infinity-locus
part `1_{q = ∞} q` satisfies `G(1_{q = ∞} q) = 0`. -/
theorem kernelIntegral_indicator_top_of_isBoundedKernelIntegral {G : E → E → ℝ≥0∞} {μ : Measure E}
    {q : E → ℝ≥0∞} (hm : ∀ x, Measurable (fun y ↦ G x y * q y))
    (hbdd : IsBoundedKernelIntegral G μ q) :
    kernelIntegral G μ (Set.indicator {y | q y = ⊤} q) = 0 := by
  ext x; simp only [kernelIntegral_apply, Pi.zero_apply]
  have hae : ∀ᵐ y ∂μ, G x y * Set.indicator {y | q y = ⊤} q y = 0 := by
    filter_upwards [ae_lt_top (hm x) (hbdd.lt_top x).ne] with y hy
    by_cases hqy : q y = ⊤
    · simp [show G x y = 0 by by_contra h0; rw [hqy, ENNReal.mul_top h0] at hy; exact hy.false]
    · simp [hqy]
  rw [lintegral_congr_ae hae, lintegral_zero]
/-- For every `q ∈ uniformIntegrableClass G μ`, `G(1_{q = ∞} q) = 0`. -/
theorem kernelIntegral_indicator_top_of_mem_uniformIntegrableClass {G : E → E → ℝ≥0∞}
    {μ : Measure E} {q : E → ℝ≥0∞} (hq : q ∈ uniformIntegrableClass G μ) :
    kernelIntegral G μ (Set.indicator {y | q y = ⊤} q) = 0 :=
  kernelIntegral_indicator_top_of_isBoundedKernelIntegral hq.2.1
    (isBoundedKernelIntegral_of_mem_uniformIntegrableClass hq)
/-- For every `q ∈ compactOperatorClass G μ`, `G(1_{q = ∞} q) = 0`. -/
theorem kernelIntegral_indicator_top_of_mem_compactOperatorClass {G : E → E → ℝ≥0∞} {μ : Measure E}
    {q : E → ℝ≥0∞} (hq : q ∈ compactOperatorClass G μ) :
    kernelIntegral G μ (Set.indicator {y | q y = ⊤} q) = 0 :=
  let ⟨hm, _⟩ := hq
  kernelIntegral_indicator_top_of_isBoundedKernelIntegral hm.measurable_mul
    hm.isBoundedKernelIntegral
/-- Measurable weights with `Gq = 0` belong to `uniformIntegrableClass G μ`. -/
theorem mem_uniformIntegrableClass_of_kernelIntegral_eq_zero {G : E → E → ℝ≥0∞} {μ : Measure E}
    (hG : Measurable (Function.uncurry G)) {q : E → ℝ≥0∞} (hq : Measurable q)
    (h0 : kernelIntegral G μ q = 0) : q ∈ uniformIntegrableClass G μ := by
  have hmul : ∀ x, Measurable (fun y ↦ G x y * q y) :=
    fun x ↦ (hG.comp (measurable_prodMk_left (x := x))).mul hq
  refine ⟨hq, hmul, by rintro _ ⟨x, rfl⟩; exact hmul x,
    fun ε _ ↦ ⟨0, measurable_const, by simp, ?_⟩⟩
  rintro _ ⟨x, rfl⟩; exact (setLIntegral_le_lintegral _ _).trans
    ((by rw [← kernelIntegral_apply, h0]; rfl : ∫⁻ y, G x y * q y ∂μ = 0).trans_le zero_le)
/-- Measurable weights with `Gq = 0` belong to `compactOperatorClass G μ`. -/
theorem mem_compactOperatorClass_of_kernelIntegral_eq_zero {G : E → E → ℝ≥0∞} {μ : Measure E}
    (hG : Measurable (Function.uncurry G)) {q : E → ℝ≥0∞} (hq : Measurable q)
    (h0 : kernelIntegral G μ q = 0) : q ∈ compactOperatorClass G μ := by
  have hmul : ∀ x, Measurable (fun y ↦ G x y * q y) :=
    fun x ↦ (hG.comp (measurable_prodMk_left (x := x))).mul hq
  have hfun0 : ∀ f : BoundedBorelMap E ℝ, weightedKernelFun G μ q f = 0 := fun f ↦ by
    ext x
    have hx0 : ∫⁻ y, G x y * q y ∂μ = 0 := by rw [← kernelIntegral_apply, h0, Pi.zero_apply]
    have hae : ∀ᵐ y ∂μ, f y * (G x y * q y).toReal = 0 := by
      filter_upwards [(lintegral_eq_zero_iff (hmul x)).mp hx0] with y hy; simp [hy]
    rw [weightedKernelFun_apply, integral_eq_zero_of_ae hae, Pi.zero_apply]
  have hmaps : MapsToBoundedBorel G μ q :=
    ⟨hq, ⟨0, fun x ↦ by rw [h0]; simp⟩, hmul, fun f ↦ by rw [hfun0 f]; exact measurable_const⟩
  refine ⟨hmaps, ?_⟩
  rw [show weightedKernelCLM G μ q hmaps = 0 by ext f x; rw [weightedKernelCLM_apply, hfun0 f]; rfl]
  exact isCompactOperator_zero
/-- Hereditary property of `uniformIntegrableClass G μ`: if `q ∈ ℱ_ui(G)` and `q' ≤ q` is
measurable, then `q' ∈ ℱ_ui(G)`. -/
theorem mem_uniformIntegrableClass_of_le {G : E → E → ℝ≥0∞} {μ : Measure E}
    (hG : Measurable (Function.uncurry G)) {q q' : E → ℝ≥0∞}
    (hq : q ∈ uniformIntegrableClass G μ) (hq' : Measurable q') (hle : q' ≤ q) :
    q' ∈ uniformIntegrableClass G μ := by
  have hmul' : ∀ x, Measurable (fun y ↦ G x y * q' y) :=
    fun x ↦ (hG.comp (measurable_prodMk_left (x := x))).mul hq'
  refine ⟨hq', hmul', by rintro _ ⟨x, rfl⟩; exact hmul' x, fun ε hε ↦ ?_⟩
  obtain ⟨g, hg_m, hg_i, hg_t⟩ := hq.2.2.2 ε hε; refine ⟨g, hg_m, hg_i, ?_⟩; rintro _ ⟨x, rfl⟩
  have hle_mul : ∀ y, G x y * q' y ≤ G x y * q y := fun y ↦ mul_le_mul' le_rfl (hle y)
  calc ∫⁻ y in {y | g y ≤ G x y * q' y}, G x y * q' y ∂μ
      ≤ ∫⁻ y in {y | g y ≤ G x y * q' y}, G x y * q y ∂μ :=
        setLIntegral_mono (hq.2.1 x) fun y _ ↦ hle_mul y
    _ ≤ ∫⁻ y in {y | g y ≤ G x y * q y}, G x y * q y ∂μ :=
        lintegral_mono_set fun y (hy : g y ≤ G x y * q' y) ↦ hy.trans (hle_mul y)
    _ ≤ ε := hg_t _ ⟨x, rfl⟩
private def mulBoundedBorelLM {h : E → ℝ} (hh_meas : Measurable h)
    (hh_nn : ∀ y, 0 ≤ h y) (hh_le : ∀ y, h y ≤ 1) :
    BoundedBorelMap E ℝ →ₗ[ℝ] BoundedBorelMap E ℝ where
  toFun f := BoundedBorelMap.ofFunction (fun y ↦ f y * h y) (f.measurable.mul hh_meas)
    ⟨‖f‖, norm_nonneg f, fun y ↦ by
      rw [norm_mul, Real.norm_of_nonneg (hh_nn y)]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hh_le y)).trans (f.norm_coe_le_norm y)⟩
  map_add' f g := by ext y; simp [add_mul]
  map_smul' c f := by ext y; simp [mul_assoc]
/-- Hereditary property of `compactOperatorClass G μ`: if `q ∈ ℱ_co(G)` and `q' ≤ q` is
measurable, then `q' ∈ ℱ_co(G)` without any `SFinite` assumption on `μ`. -/
theorem mem_compactOperatorClass_of_le {G : E → E → ℝ≥0∞} {μ : Measure E}
    (hG : Measurable (Function.uncurry G)) {q q' : E → ℝ≥0∞}
    (hq : q ∈ compactOperatorClass G μ) (hq' : Measurable q') (hle : q' ≤ q) :
    q' ∈ compactOperatorClass G μ := by
  obtain ⟨hq_maps, hq_comp⟩ := hq
  let S : Set E := {y | q y = 0} ∪ {y | q y = ⊤}
  have hS : MeasurableSet S := (hq_maps.measurable (measurableSet_singleton 0)).union
    (hq_maps.measurable (measurableSet_singleton ⊤))
  let h : E → ℝ := S.piecewise 0 (fun y ↦ (q' y / q y).toReal)
  have hh_meas : Measurable h :=
    Measurable.piecewise hS measurable_const (hq'.div hq_maps.measurable).ennreal_toReal
  have hh_nonneg : ∀ y, 0 ≤ h y := fun y ↦ by
    by_cases hy : y ∈ S
    · rw [show h y = 0 from Set.piecewise_eq_of_mem _ _ _ hy]
    · rw [show h y = (q' y / q y).toReal from Set.piecewise_eq_of_notMem _ _ _ hy]
      exact ENNReal.toReal_nonneg
  have hh_le_one : ∀ y, h y ≤ 1 := fun y ↦ by
    by_cases hy : y ∈ S
    · rw [show h y = 0 from Set.piecewise_eq_of_mem _ _ _ hy]; exact zero_le_one
    · rw [show h y = (q' y / q y).toReal from Set.piecewise_eq_of_notMem _ _ _ hy]
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top
        (ENNReal.div_le_of_le_mul (by simpa using hle y))
  let Mh : BoundedBorelMap E ℝ →L[ℝ] BoundedBorelMap E ℝ :=
    LinearMap.mkContinuous (mulBoundedBorelLM hh_meas hh_nonneg hh_le_one) 1 fun f ↦ by
      rw [one_mul]; refine (BoundedBorelMap.norm_le (norm_nonneg f)).2 fun y ↦ ?_
      change ‖(BoundedBorelMap.ofFunction _ _ _) y‖ ≤ ‖f‖
      rw [BoundedBorelMap.ofFunction_apply, norm_mul, Real.norm_of_nonneg (hh_nonneg y)]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hh_le_one y)).trans (f.norm_coe_le_norm y)
  have hfun_eq : ∀ (f : BoundedBorelMap E ℝ) (x : E),
      weightedKernelFun G μ q' f x = weightedKernelFun G μ q (Mh f) x := fun f x ↦ by
    rw [weightedKernelFun_apply, weightedKernelFun_apply]; refine integral_congr_ae ?_
    filter_upwards [ae_lt_top (hq_maps.measurable_mul x)
      (hq_maps.isBoundedKernelIntegral.lt_top x).ne] with y hy
    rw [show Mh f y = f y * h y from BoundedBorelMap.ofFunction_apply _ _ _ y]
    by_cases hqy0 : q y = 0
    · simp [hqy0, nonpos_iff_eq_zero.mp ((hle y).trans_eq hqy0)]
    · by_cases hqy_top : q y = ⊤
      · have hG0 : G x y = 0 := by
          by_contra hG0; rw [hqy_top, ENNReal.mul_top hG0] at hy; exact lt_irrefl ⊤ hy
        simp [hG0]
      · have hyS : y ∉ S := by simp [S, hqy0, hqy_top]
        rw [show h y = (q' y / q y).toReal from Set.piecewise_eq_of_notMem _ _ _ hyS,
          show G x y * q' y = (q' y / q y) * (G x y * q y) by
            rw [mul_left_comm, ENNReal.div_mul_cancel hqy0 hqy_top],
          ENNReal.toReal_mul, mul_assoc]
  have hbdd' : IsBoundedKernelIntegral G μ q' := let ⟨C, hC⟩ := hq_maps.isBoundedKernelIntegral
    ⟨C, fun x ↦ (kernelIntegral_mono hle x).trans (hC x)⟩
  have hmaps' : MapsToBoundedBorel G μ q' :=
    ⟨hq', hbdd', fun x ↦ (hG.comp (measurable_prodMk_left (x := x))).mul hq', fun f ↦ by
      rw [show weightedKernelFun G μ q' f = weightedKernelFun G μ q (Mh f) from
        funext (hfun_eq f)]; exact hq_maps.measurable_weightedKernelFun (Mh f)⟩
  refine ⟨hmaps', ?_⟩
  rw [show (weightedKernelCLM G μ q' hmaps' : BoundedBorelMap E ℝ → BoundedBorelMap E ℝ) =
    (weightedKernelCLM G μ q hq_maps) ∘ Mh by
      ext f x; rw [Function.comp_apply, weightedKernelCLM_apply, weightedKernelCLM_apply]
      exact hfun_eq f x]
  exact hq_comp.comp_clm Mh

omit [MeasurableSpace E] in
private lemma eq_indicator_lt_top_add_indicator_eq_top (q : E → ℝ≥0∞) :
    q = Set.indicator {y | q y < ⊤} q + Set.indicator {y | q y = ⊤} q := by
  ext y; by_cases hy : q y < ⊤
  · simp [hy, hy.ne]
  · simp [top_unique (not_lt.mp hy)]
/-- Characterization of `uniformIntegrableClass G μ` via `1_{q < ∞} q` and `G(1_{q = ∞} q) = 0`. -/
theorem mem_uniformIntegrableClass_iff_indicator_lt_top {G : E → E → ℝ≥0∞} {μ : Measure E}
    (hG : Measurable (Function.uncurry G)) {q : E → ℝ≥0∞} (hq : Measurable q) :
    q ∈ uniformIntegrableClass G μ ↔ Set.indicator {y | q y < ⊤} q ∈ uniformIntegrableClass G μ ∧
      kernelIntegral G μ (Set.indicator {y | q y = ⊤} q) = 0 := by
  refine ⟨fun h ↦ ⟨mem_uniformIntegrableClass_of_le hG h
    (hq.indicator (measurableSet_lt hq measurable_const)) (Set.indicator_le_self _ _),
    kernelIntegral_indicator_top_of_mem_uniformIntegrableClass h⟩, fun ⟨hfin, htop⟩ ↦ ?_⟩
  rw [eq_indicator_lt_top_add_indicator_eq_top q]
  exact add_mem_uniformIntegrableClass hfin (mem_uniformIntegrableClass_of_kernelIntegral_eq_zero
    hG (hq.indicator (hq (measurableSet_singleton ⊤))) htop)
/-- Characterization of `compactOperatorClass G μ` via `1_{q < ∞} q` and `G(1_{q = ∞} q) = 0`. -/
theorem mem_compactOperatorClass_iff_indicator_lt_top {G : E → E → ℝ≥0∞} {μ : Measure E}
    (hG : Measurable (Function.uncurry G)) {q : E → ℝ≥0∞} (hq : Measurable q) :
    q ∈ compactOperatorClass G μ ↔ Set.indicator {y | q y < ⊤} q ∈ compactOperatorClass G μ ∧
      kernelIntegral G μ (Set.indicator {y | q y = ⊤} q) = 0 := by
  refine ⟨fun h ↦ ⟨mem_compactOperatorClass_of_le hG h
    (hq.indicator (measurableSet_lt hq measurable_const)) (Set.indicator_le_self _ _),
    kernelIntegral_indicator_top_of_mem_compactOperatorClass h⟩, fun ⟨hfin, htop⟩ ↦ ?_⟩
  rw [eq_indicator_lt_top_add_indicator_eq_top q]
  exact add_mem_compactOperatorClass hfin (mem_compactOperatorClass_of_kernelIntegral_eq_zero
    hG (hq.indicator (hq (measurableSet_singleton ⊤))) htop)
/-- Under `G(1_{q = ∞} q) = 0`, `1_{q < ∞} q ∈ ℱ_ui(G) ↔ q ∈ ℱ_ui(G)`. -/
theorem mem_uniformIntegrableClass_indicator_lt_top_iff {G : E → E → ℝ≥0∞} {μ : Measure E}
    (hG : Measurable (Function.uncurry G)) {q : E → ℝ≥0∞} (hq : Measurable q)
    (htop : kernelIntegral G μ (Set.indicator {y | q y = ⊤} q) = 0) :
    Set.indicator {y | q y < ⊤} q ∈ uniformIntegrableClass G μ ↔
      q ∈ uniformIntegrableClass G μ := by
  rw [mem_uniformIntegrableClass_iff_indicator_lt_top hG hq, and_iff_left htop]
/-- Under `G(1_{q = ∞} q) = 0`, `1_{q < ∞} q ∈ ℱ_co(G) ↔ q ∈ ℱ_co(G)`. -/
theorem mem_compactOperatorClass_indicator_lt_top_iff {G : E → E → ℝ≥0∞} {μ : Measure E}
    (hG : Measurable (Function.uncurry G)) {q : E → ℝ≥0∞} (hq : Measurable q)
    (htop : kernelIntegral G μ (Set.indicator {y | q y = ⊤} q) = 0) :
    Set.indicator {y | q y < ⊤} q ∈ compactOperatorClass G μ ↔ q ∈ compactOperatorClass G μ := by
  rw [mem_compactOperatorClass_iff_indicator_lt_top hG hq, and_iff_left htop]
/-- Closure of `uniformIntegrableClass G μ` under uniform `G`-tail decompositions. -/
theorem mem_uniformIntegrableClass_of_forall_decomp {G : E → E → ℝ≥0∞} {μ : Measure E}
    (hG : Measurable (Function.uncurry G)) {q : E → ℝ≥0∞} (hq : Measurable q)
    (h : ∀ ε : ℝ≥0, 0 < ε → ∃ q' ∈ uniformIntegrableClass G μ,
      ∃ q'' : E → ℝ≥0∞, Measurable q'' ∧ q = q' + q'' ∧ ∀ x, kernelIntegral G μ q'' x ≤ ε) :
    q ∈ uniformIntegrableClass G μ := by
  have hmul : ∀ x, Measurable (fun y ↦ G x y * q y) :=
    fun x ↦ (hG.comp (measurable_prodMk_left (x := x))).mul hq
  refine ⟨hq, hmul, by rintro _ ⟨x, rfl⟩; exact hmul x, fun ε hε ↦ ?_⟩
  obtain ⟨q', hq', q'', _, rfl, hq''_le⟩ := h (ε / 4) (by positivity)
  obtain ⟨g, hg_m, hg_i, hg_t⟩ := hq'.2.2.2 (ε / 4) (by positivity)
  refine ⟨fun y ↦ 2 * g y, hg_m.const_mul 2, ?_, ?_⟩
  · rw [lintegral_const_mul' 2 _ (by finiteness)]; exact ENNReal.mul_lt_top (by finiteness) hg_i
  · rintro _ ⟨x, rfl⟩
    let f₁ : E → ℝ≥0∞ := fun y ↦ G x y * q' y; let f₂ : E → ℝ≥0∞ := fun y ↦ G x y * q'' y
    let B : Set E := {y | 2 * g y ≤ G x y * (q' + q'') y}; let A₁ : Set E := {y | g y ≤ f₁ y}
    have hB := measurableSet_le (hg_m.const_mul 2) (hmul x)
    have hA₁ := measurableSet_le hg_m (hq'.2.1 x)
    have hpt : ∀ y, B.indicator (fun y ↦ G x y * (q' + q'') y) y ≤
        2 * A₁.indicator f₁ y + 2 * f₂ y := fun y ↦ by
      by_cases hyB : y ∈ B
      · have hyB' : 2 * g y ≤ f₁ y + f₂ y := by simpa [B, f₁, f₂, mul_add] using hyB
        rw [Set.indicator_of_mem hyB]; simp only [Pi.add_apply, mul_add]
        rcases le_total (f₂ y) (f₁ y) with hle | hle
        · have h2 : 2 * g y ≤ 2 * f₁ y := hyB'.trans (by rw [two_mul]; exact add_le_add_right hle _)
          have hyA₁ : y ∈ A₁ :=
            (ENNReal.mul_le_mul_iff_right (by norm_num) (by finiteness)).mp h2
          rw [Set.indicator_of_mem hyA₁]
          exact (show f₁ y + f₂ y ≤ 2 * f₁ y by rw [two_mul]; exact add_le_add_right hle _).trans
            le_self_add
        · exact (show f₁ y + f₂ y ≤ 2 * f₂ y by rw [two_mul]; exact add_le_add_left hle _).trans
            le_add_self
      · simp [hyB]
    calc ∫⁻ y in B, G x y * (q' + q'') y ∂μ
        = ∫⁻ y, B.indicator (fun y ↦ G x y * (q' + q'') y) y ∂μ := (lintegral_indicator hB _).symm
      _ ≤ ∫⁻ y, (2 * A₁.indicator f₁ y + 2 * f₂ y) ∂μ := lintegral_mono hpt
      _ = 2 * (∫⁻ y in A₁, f₁ y ∂μ) + 2 * kernelIntegral G μ q'' x := by
            rw [lintegral_add_left (((hq'.2.1 x).indicator hA₁).const_mul 2),
              lintegral_const_mul' 2 _ (by finiteness), lintegral_const_mul' 2 _ (by finiteness),
              lintegral_indicator hA₁, kernelIntegral_apply]
      _ ≤ 2 * ((ε / 4 : ℝ≥0) : ℝ≥0∞) + 2 * ((ε / 4 : ℝ≥0) : ℝ≥0∞) := by
            gcongr; · exact hg_t _ ⟨x, rfl⟩
            · exact hq''_le x
      _ = (ε : ℝ≥0∞) := by norm_cast; ring_nf

/-- Closure of `compactOperatorClass G μ` under uniform `G`-tail decompositions `q = q' + q''`
with `Gq'' ≤ ε` (without any `SFinite` assumption on `μ`). -/
theorem mem_compactOperatorClass_of_forall_decomp {G : E → E → ℝ≥0∞} {μ : Measure E}
    (hG : Measurable (Function.uncurry G)) {q : E → ℝ≥0∞} (hq : Measurable q)
    (h : ∀ ε : ℝ≥0, 0 < ε → ∃ q' ∈ compactOperatorClass G μ,
      ∃ q'' : E → ℝ≥0∞, Measurable q'' ∧ q = q' + q'' ∧ ∀ x, kernelIntegral G μ q'' x ≤ ε) :
    q ∈ compactOperatorClass G μ := by
  have hmul : ∀ x, Measurable (fun y ↦ G x y * q y) :=
    fun x ↦ (hG.comp (measurable_prodMk_left (x := x))).mul hq
  have hbdd : IsBoundedKernelIntegral G μ q := by
    obtain ⟨q', ⟨hm', _⟩, q'', _, hdecomp, hq''_le⟩ := h 1 zero_lt_one
    obtain ⟨C', hC'⟩ := hm'.isBoundedKernelIntegral; refine ⟨C' + 1, fun x ↦ ?_⟩
    rw [hdecomp, kernelIntegral_add_of_measurable_mul hm'.measurable_mul q'', Pi.add_apply,
      ENNReal.coe_add, ENNReal.coe_one]; exact add_le_add (hC' x) (hq''_le x)
  let εn : ℕ → ℝ≥0 := fun n ↦ 1 / (n + 1)
  have hex : ∀ n : ℕ, ∃ q₁ : E → ℝ≥0∞, ∃ hm₁ : MapsToBoundedBorel G μ q₁,
      IsCompactOperator (weightedKernelCLM G μ q₁ hm₁) ∧ ∃ q₂ : E → ℝ≥0∞, Measurable q₂ ∧
        q = q₁ + q₂ ∧ ∀ x, kernelIntegral G μ q₂ x ≤ (εn n : ℝ≥0∞) := fun n ↦ by
    obtain ⟨q₁, ⟨hm₁, hc₁⟩, q₂, hq₂_m, hdec, hq₂_le⟩ := h (εn n) (by positivity)
    exact ⟨q₁, hm₁, hc₁, q₂, hq₂_m, hdec, hq₂_le⟩
  choose q₁ hm₁ hc₁ q₂ hq₂_m hdec hq₂_le using hex
  have hdiff : ∀ (f : BoundedBorelMap E ℝ) (n : ℕ) (x : E),
      |weightedKernelFun G μ q f x - weightedKernelFun G μ (q₁ n) f x| ≤
        (1 / (n + 1 : ℝ)) * ‖f‖ := fun f n x ↦ by
    have hm₂ : ∀ z, Measurable (fun y ↦ G z y * q₂ n y) :=
      fun z ↦ (hG.comp (measurable_prodMk_left (x := z))).mul (hq₂_m n)
    have hb₂ : IsBoundedKernelIntegral G μ (q₂ n) := ⟨εn n, hq₂_le n⟩
    have hadd : weightedKernelFun G μ q f x =
        weightedKernelFun G μ (q₁ n) f x + weightedKernelFun G μ (q₂ n) f x := by
      conv_lhs => rw [hdec n]
      exact weightedKernelFun_add_weight (hm₁ n).measurable_mul (hm₁ n).isBoundedKernelIntegral
        hm₂ hb₂ f x
    rw [hadd, add_sub_cancel_left]
    have hle := ENNReal.toReal_mono ENNReal.coe_ne_top (hq₂_le n x)
    rw [ENNReal.coe_toReal] at hle
    calc |weightedKernelFun G μ (q₂ n) f x|
        ≤ ‖f‖ * (kernelIntegral G μ (q₂ n) x).toReal :=
            abs_weightedKernelFun_le_toReal_of_lt_top (hm₂ x) (hb₂.lt_top x) f
      _ ≤ ‖f‖ * (1 / (n + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hle.trans_eq (by push_cast [εn]; rfl)) (norm_nonneg f)
      _ = (1 / (n + 1 : ℝ)) * ‖f‖ := mul_comm _ _
  have hmaps : MapsToBoundedBorel G μ q := by
    refine ⟨hq, hbdd, hmul, fun f ↦ ?_⟩
    refine measurable_of_tendsto_metrizable (fun n ↦ (hm₁ n).measurable_weightedKernelFun f)
      (tendsto_pi_nhds.2 fun x ↦ ?_)
    rw [Metric.tendsto_nhds]; intro ε hε
    have htend : Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ)) * ‖f‖) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ‖f‖
    filter_upwards [(Metric.tendsto_nhds.mp htend) ε hε] with n hn
    rw [Real.dist_eq, abs_sub_comm]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
    exact (hdiff f n x).trans_lt hn
  refine ⟨hmaps, ?_⟩
  refine isCompactOperator_of_tendsto (l := atTop)
    (F := fun n : ℕ ↦ weightedKernelCLM G μ (q₁ n) (hm₁ n)) ?_ (.of_forall hc₁)
  rw [Metric.tendsto_nhds]; intro ε hε
  have htend : Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ))) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [(Metric.tendsto_nhds.mp htend) ε hε] with n hn
  rw [dist_eq_norm, norm_sub_rev]
  have hop : ‖weightedKernelCLM G μ q hmaps - weightedKernelCLM G μ (q₁ n) (hm₁ n)‖ ≤
      1 / (n + 1 : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    refine (BoundedBorelMap.norm_le (by positivity)).2 fun x ↦ ?_
    rw [FunLike.coe_sub, Pi.sub_apply, BoundedBorelMap.sub_apply,
      weightedKernelCLM_apply, weightedKernelCLM_apply, Real.norm_eq_abs]
    exact hdiff f n x
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn; exact hop.trans_lt hn

end ClosureProperties
end Papers.arxiv_2201_09080
