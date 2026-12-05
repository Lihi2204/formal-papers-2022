module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin G. Gal and Constantin P. Niculescu,
   "Korovkin type theorems for weakly nonlinear and monotone operators", arXiv:2206.14102 (v1),
   https://arxiv.org/abs/2206.14102. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.BoxIntegral.LebesgueCriterion
public import PaperLib.Analysis.Normed.BanachLattice.SublinearOperator
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Preliminaries on Function Sublattices, Euclidean Test Functions, and Sublinear Operators

Foundational carriers and Section 2 preliminaries for Sorin G. Gal and Constantin P. Niculescu,
*Korovkin type theorems for weakly nonlinear and monotone operators* (`arXiv:2206.14102v1`),
connecting Banach-lattice sublinear operator theory
(`PaperLib.Analysis.Normed.BanachLattice.SublinearOperator`) and Lebesgue's multidimensional
Riemann integrability criterion (`PaperLib.Analysis.BoxIntegral.LebesgueCriterion`) with the
function sublattices and Euclidean Korovkin test functions used across Sections 2–7.

## Main declarations

- `VectorSublattice`: bundled `ℝ`-vector sublattice (`ℝ`-submodule closed under `⊔` and `⊓`) of an
  ambient real vector lattice, equipped with induced `Lattice`, `IsOrderedAddMonoid`, and
  `PosSMulMono` instances.
- `Function.IsBoundedAEContinuous`, `boundedAEContinuousSublattice`: the vector sublattice
  `𝒜𝒞_b(X)` of bounded `μ`-almost everywhere continuous real-valued functions on `(X, μ)`.
- `BoxIntegral.extendIccZero`, `BoxIntegral.riemannSublattice`,
  `BoxIntegral.mem_riemannSublattice_iff_isBoundedAEContinuous`,
  `BoxIntegral.extendEuclidBoxZero`, `BoxIntegral.euclidBoxSet`,
  `BoxIntegral.euclidRiemannSublattice`,
  `BoxIntegral.mem_euclidRiemannSublattice_iff_isBoundedAEContinuous`: the vector sublattice
  `ℛ(K)` of real-valued Riemann integrable functions on compact `N`-dimensional intervals in both
  `Fin N → ℝ` and `EuclideanSpace ℝ (Fin N)`, identified via Lebesgue's criterion with `𝒜𝒞_b(K)`.
- `Metric.distFrom`, `Metric.lipschitzWith_distFrom`: the `1`-Lipschitz metric distance test
  family `d_x(y) = dist x y`.
- `EuclideanSpace.coordProj`, `EuclideanSpace.sumSqNorm`, `EuclideanSpace.MemKorovkinTestSet`,
  `EuclideanSpace.MemPosConeKorovkinTestSet`,
  `EuclideanSpace.norm_sub_sq_eq_test_combination`,
  `EuclideanSpace.norm_sub_sq_eq_posCone_test_combination`: the `(2N + 2)`-element Euclidean
  Korovkin test family `{1, ±pr_1, …, ±pr_N, ∑_{k=1}^N pr_k^2}` and its `(N + 2)`-element
  positive-cone reduction `{1, -pr_1, …, -pr_N, ∑_{k=1}^N pr_k^2}` on subsets
  `X ⊆ EuclideanSpace ℝ (Fin N)`, together with the quadratic decompositions driving Sections 3–4.
- `conditionalAvgMaxOp`, `isWeaklyNonlinear_conditionalAvgMaxOp`,
  `monotone_conditionalAvgMaxOp`, `conditionalAvgMaxOp_one`: the unital weakly nonlinear monotone
  conditional-average supremum operator from Section 2.

## Source correspondence

- `main.tex` (`arXiv:2206.14102v1`), Section 2 (lines 126–409):
  function spaces `ℱ_b(X)`, `C(X)`, `C_b(X)`, `𝒰C_b(X)`, `C_c(X)`, `ℳ(X)`, `𝒜𝒞_b(X)`, `L^p(μ)`,
  distance family `d_x`, conditions `(SL)`, `(TR)`, `(M)`, `(CA)`, conditional-average maximal
  operator `S`, Lemma 1 (`\label{lemcont}`, via `IsSublinearOperator.norm_sub_le_two_mul_opNorm`),
  Theorem 1 of Section 2 (`\label{thmKrein}`, via
  `IsSublinearOperator.norm_sub_le_opNorm_mul_of_monotone` and
  `IsSublinearOperator.continuous_of_monotone`), and Remark 1 (`\label{rem-orderLip}`, via
  `IsSublinearOperator.abs_sub_le_of_monotone`).

## Formalization Notes

None in Section 2.
-/

@[expose] public section

namespace Papers.arxiv_2206_14102

open Filter MeasureTheory Set Topology BanachLattice BoxIntegral
open scoped BoundedContinuousFunction ENNReal NNReal

/-! ### 1. Bundled Vector Sublattices -/

/-- A bundled `ℝ`-vector sublattice of an ambient real vector lattice `V`: an `ℝ`-submodule closed
under binary lattice joins `⊔` and meets `⊓`. -/
structure VectorSublattice (V : Type*) [AddCommGroup V] [Module ℝ V] [Lattice V] extends
    Submodule ℝ V where
  /-- Closure under binary lattice join `⊔`. -/
  sup_mem' : ∀ ⦃f g : V⦄, f ∈ carrier → g ∈ carrier → f ⊔ g ∈ carrier
  /-- Closure under binary lattice meet `⊓`. -/
  inf_mem' : ∀ ⦃f g : V⦄, f ∈ carrier → g ∈ carrier → f ⊓ g ∈ carrier

namespace VectorSublattice

section Basic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Lattice V]

/-- `SetLike` coercion of a `VectorSublattice V` to `Set V`. -/
instance instSetLike : SetLike (VectorSublattice V) V where
  coe E := E.carrier
  coe_injective E₁ E₂ h := by
    cases E₁; cases E₂; congr; exact SetLike.coe_injective h

/-- Two vector sublattices are equal iff they contain the same elements. -/
@[ext]
theorem ext {E₁ E₂ : VectorSublattice V} (h : ∀ f : V, f ∈ E₁ ↔ f ∈ E₂) : E₁ = E₂ :=
  SetLike.ext h

/-- Membership in `E.toSubmodule` agrees with membership in `E`. -/
@[simp, grind =]
theorem mem_toSubmodule {E : VectorSublattice V} {f : V} : f ∈ E.toSubmodule ↔ f ∈ E := Iff.rfl

/-- Additive subgroup membership class on `VectorSublattice V`. -/
instance instAddSubgroupClass : AddSubgroupClass (VectorSublattice V) V where
  add_mem {E _ _} hf hg := E.add_mem' hf hg
  zero_mem E := E.zero_mem'
  neg_mem {E _} hf := E.toSubmodule.neg_mem hf

/-- Real scalar multiplication membership class on `VectorSublattice V`. -/
instance instSMulMemClass : SMulMemClass (VectorSublattice V) ℝ V where
  smul_mem := by intro E c _ hf; exact E.smul_mem' c hf

/-- A vector sublattice is closed under binary joins `⊔`. -/
theorem sup_mem (E : VectorSublattice V) {f g : V} (hf : f ∈ E) (hg : g ∈ E) : f ⊔ g ∈ E :=
  E.sup_mem' hf hg

/-- A vector sublattice is closed under binary meets `⊓`. -/
theorem inf_mem (E : VectorSublattice V) {f g : V} (hf : f ∈ E) (hg : g ∈ E) : f ⊓ g ∈ E :=
  E.inf_mem' hf hg

/-- A vector sublattice is closed under lattice absolute value `|f| = f ⊔ (-f)`. -/
theorem abs_mem (E : VectorSublattice V) {f : V} (hf : f ∈ E) : |f| ∈ E :=
  E.sup_mem hf (neg_mem hf)

/-- Induced `AddCommGroup` structure on the subtype `E`. -/
instance instAddCommGroupCoe (E : VectorSublattice V) : AddCommGroup E :=
  E.toSubmodule.addCommGroup

/-- Induced real `Module` structure on the subtype `E`. -/
instance instModuleCoe (E : VectorSublattice V) : Module ℝ E :=
  E.toSubmodule.module

/-- Induced `Max` operation on the subtype `E`. -/
instance instMaxCoe (E : VectorSublattice V) : Max E :=
  ⟨fun f g ↦ ⟨f.1 ⊔ g.1, E.sup_mem' f.2 g.2⟩⟩

/-- Induced `Min` operation on the subtype `E`. -/
instance instMinCoe (E : VectorSublattice V) : Min E :=
  ⟨fun f g ↦ ⟨f.1 ⊓ g.1, E.inf_mem' f.2 g.2⟩⟩

@[simp, norm_cast]
lemma coe_sup (E : VectorSublattice V) (f g : E) :
    ((f ⊔ g : E) : V) = (f : V) ⊔ (g : V) := rfl

@[simp, norm_cast]
lemma coe_inf (E : VectorSublattice V) (f g : E) :
    ((f ⊓ g : E) : V) = (f : V) ⊓ (g : V) := rfl

/-- Induced `Lattice` structure on the subtype `E`. -/
instance instLatticeCoe (E : VectorSublattice V) : Lattice E :=
  Subtype.coe_injective.lattice Subtype.val .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, norm_cast]
lemma coe_abs (E : VectorSublattice V) (f : E) :
    ((|f| : E) : V) = |(f : V)| := rfl

/-- Induced `IsOrderedAddMonoid` structure on the subtype `E`. -/
instance instIsOrderedAddMonoidCoe [IsOrderedAddMonoid V] (E : VectorSublattice V) :
    IsOrderedAddMonoid E :=
  Function.Injective.isOrderedAddMonoid Subtype.val (fun _ _ ↦ rfl) .rfl

/-- Induced `PosSMulMono` structure on the subtype `E`. -/
instance instPosSMulMonoCoe [PosSMulMono ℝ V] (E : VectorSublattice V) :
    PosSMulMono ℝ E :=
  PosSMulMono.lift Subtype.val .rfl (fun _ _ ↦ rfl)

/-- The improper vector sublattice `⊤` consisting of all elements of `V`. -/
instance instTop : Top (VectorSublattice V) where
  top :=
    { toSubmodule := ⊤
      sup_mem' := fun _ _ _ _ ↦ trivial
      inf_mem' := fun _ _ _ _ ↦ trivial }

/-- Every element of `V` belongs to `(⊤ : VectorSublattice V)`. -/
@[simp]
theorem mem_top (f : V) : f ∈ (⊤ : VectorSublattice V) := trivial

end Basic

end VectorSublattice

/-! ### 2. Distance Family `d_x`, `𝒜𝒞_b(X)`, and `ℛ(K)` -/

/-- The distance function `d_x : X → ℝ` defined by `d_x(y) = dist x y`. -/
def Metric.distFrom {X : Type*} [PseudoMetricSpace X] (x : X) (y : X) : ℝ := dist x y

/-- Definitional unfolding of `Metric.distFrom`. -/
theorem Metric.distFrom_def {X : Type*} [PseudoMetricSpace X] (x y : X) :
    Metric.distFrom x y = dist x y := rfl

/-- Pointwise evaluation of `Metric.distFrom`. -/
@[simp, grind =]
theorem Metric.distFrom_apply {X : Type*} [PseudoMetricSpace X] (x y : X) :
    Metric.distFrom x y = dist x y := rfl

/-- Each distance function `d_x` is `1`-Lipschitz continuous on `X`. -/
theorem Metric.lipschitzWith_distFrom {X : Type*} [PseudoMetricSpace X] (x : X) :
    LipschitzWith 1 (Metric.distFrom x) := by
  refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Metric.distFrom_apply, Metric.distFrom_apply,
    dist_comm x y, dist_comm x z]
  exact abs_dist_sub_le y z x

/-- A function `f : X → ℝ` is *bounded and `μ`-almost everywhere continuous* (`f ∈ 𝒜𝒞_b(X)`) if
it is uniformly bounded in absolute value on `X` and `ContinuousAt f x` holds for `μ`-a.e. `x`. -/
def Function.IsBoundedAEContinuous {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) : Prop :=
  (∃ M : ℝ, ∀ x : X, |f x| ≤ M) ∧ ∀ᵐ x ∂μ, ContinuousAt f x

/-- Definitional unfolding of `Function.IsBoundedAEContinuous`. -/
theorem Function.isBoundedAEContinuous_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) :
    Function.IsBoundedAEContinuous μ f ↔
      (∃ M : ℝ, ∀ x : X, |f x| ≤ M) ∧ ∀ᵐ x ∂μ, ContinuousAt f x := Iff.rfl

/-- Logical characterization of `Function.IsBoundedAEContinuous`. -/
@[simp, grind =]
theorem Function.isBoundedAEContinuous_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} :
    Function.IsBoundedAEContinuous μ f ↔
      (∃ M : ℝ, ∀ x : X, |f x| ≤ M) ∧ ∀ᵐ x ∂μ, ContinuousAt f x := Iff.rfl

/-- The vector sublattice `𝒜𝒞_b(X)` of bounded `μ`-almost everywhere continuous functions
`X → ℝ`. -/
def boundedAEContinuousSublattice (X : Type*) [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) : VectorSublattice (X → ℝ) where
  carrier := {f : X → ℝ | Function.IsBoundedAEContinuous μ f}
  zero_mem' := ⟨⟨0, fun _ ↦ by simp⟩, Eventually.of_forall fun _ ↦ continuousAt_const⟩
  add_mem' := by
    rintro f g ⟨⟨Mf, hMf⟩, hcf⟩ ⟨⟨Mg, hMg⟩, hcg⟩
    refine ⟨⟨Mf + Mg, fun x ↦ (abs_add_le _ _).trans (add_le_add (hMf x) (hMg x))⟩, ?_⟩
    filter_upwards [hcf, hcg] with x hxf hxg using hxf.add hxg
  smul_mem' := by
    rintro c f ⟨⟨Mf, hMf⟩, hcf⟩
    refine ⟨⟨|c| * Mf, fun x ↦ ?_⟩, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hMf x) (abs_nonneg c)
    · filter_upwards [hcf] with x hxf using continuousAt_const.smul hxf
  sup_mem' := by
    rintro f g ⟨⟨Mf, hMf⟩, hcf⟩ ⟨⟨Mg, hMg⟩, hcg⟩
    refine ⟨⟨max Mf Mg, fun x ↦ ?_⟩, ?_⟩
    · rw [Pi.sup_apply]
      rcases le_total (f x) (g x) with hfg | hfg
      · rw [sup_eq_right.mpr hfg]; exact (hMg x).trans (le_max_right _ _)
      · rw [sup_eq_left.mpr hfg]; exact (hMf x).trans (le_max_left _ _)
    · filter_upwards [hcf, hcg] with x hxf hxg using hxf.max hxg
  inf_mem' := by
    rintro f g ⟨⟨Mf, hMf⟩, hcf⟩ ⟨⟨Mg, hMg⟩, hcg⟩
    refine ⟨⟨max Mf Mg, fun x ↦ ?_⟩, ?_⟩
    · rw [Pi.inf_apply]
      rcases le_total (f x) (g x) with hfg | hfg
      · rw [inf_eq_left.mpr hfg]; exact (hMf x).trans (le_max_left _ _)
      · rw [inf_eq_right.mpr hfg]; exact (hMg x).trans (le_max_right _ _)
    · filter_upwards [hcf, hcg] with x hxf hxg using hxf.min hxg

/-- Membership in `boundedAEContinuousSublattice X μ` is `Function.IsBoundedAEContinuous μ`. -/
@[simp, grind =]
theorem mem_boundedAEContinuousSublattice_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} :
    f ∈ boundedAEContinuousSublattice X μ ↔ Function.IsBoundedAEContinuous μ f := Iff.rfl

/-- Every bounded continuous function `(f : X →ᵇ ℝ)` belongs to `𝒜𝒞_b(X)`. -/
theorem BoundedContinuousFunction.isBoundedAEContinuous {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) (f : X →ᵇ ℝ) :
    Function.IsBoundedAEContinuous μ f :=
  ⟨⟨‖f‖, fun x ↦ f.norm_coe_le_norm x⟩, Eventually.of_forall fun _ ↦ f.continuous.continuousAt⟩

/-- Extending a subtype function `f : Box.Icc I → ℝ` by `0` outside `Box.Icc I`. -/
noncomputable def BoxIntegral.extendIccZero {ι : Type*} (I : Box ι) (f : Box.Icc I → ℝ) :
    (ι → ℝ) → ℝ := by
  classical
  exact fun x ↦ if hx : x ∈ Box.Icc I then f ⟨x, hx⟩ else 0

/-- Definitional unfolding of `BoxIntegral.extendIccZero`. -/
theorem BoxIntegral.extendIccZero_def {ι : Type*} (I : Box ι) (f : Box.Icc I → ℝ) (x : ι → ℝ) :
    BoxIntegral.extendIccZero I f x =
      @dite ℝ (x ∈ Box.Icc I) (Classical.propDecidable _) (fun hx ↦ f ⟨x, hx⟩) (fun _ ↦ 0) := rfl

/-- On `Box.Icc I`, `extendIccZero I f` evaluates to `f`. -/
@[simp, grind =]
theorem BoxIntegral.extendIccZero_coe {ι : Type*} (I : Box ι) (f : Box.Icc I → ℝ) (x : Box.Icc I) :
    BoxIntegral.extendIccZero I f x.1 = f x := by
  classical
  simp [BoxIntegral.extendIccZero, x.2]

private lemma integrable_riemann_congr_Icc {ι : Type*} [Fintype ι] {I : Box ι}
    {f g : (ι → ℝ) → ℝ} (h : EqOn f g (Box.Icc I)) :
    Integrable I IntegrationParams.Riemann f volume.toBoxAdditive.toSMul ↔
      Integrable I IntegrationParams.Riemann g volume.toBoxAdditive.toSMul := by
  simp only [integrable_riemann_iff_bounded_and_ae_continuousWithinAt]
  refine and_congr ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun x hx ↦ h hx ▸ hC x hx⟩,
      fun ⟨C, hC⟩ ↦ ⟨C, fun x hx ↦ (h hx).symm ▸ hC x hx⟩⟩ ?_
  refine eventually_congr ((ae_restrict_iff' I.isCompact_Icc.measurableSet).mpr <|
    Eventually.of_forall fun x hx ↦ ?_)
  exact ⟨fun hc ↦ hc.congr h.symm (h hx).symm, fun hc ↦ hc.congr h (h hx)⟩

/-- The vector sublattice `ℛ(K)` of real-valued Riemann integrable functions on `Box.Icc I`. -/
noncomputable def BoxIntegral.riemannSublattice {ι : Type*} [Fintype ι] (I : Box ι) :
    VectorSublattice (Box.Icc I → ℝ) where
  carrier := {f : Box.Icc I → ℝ |
    Integrable I IntegrationParams.Riemann (BoxIntegral.extendIccZero I f)
      volume.toBoxAdditive.toSMul}
  zero_mem' := by
    change Integrable _ _ _ _
    have h0 : EqOn (BoxIntegral.extendIccZero I 0) (fun _ ↦ (0 : ℝ)) (Box.Icc I) := fun x hx ↦ by
      classical
      simp [BoxIntegral.extendIccZero, hx]
    rw [integrable_riemann_congr_Icc h0]
    exact integrable_riemann_const I 0
  add_mem' := by
    intro f g hf hg
    change Integrable _ _ _ _
    have hadd : EqOn (BoxIntegral.extendIccZero I (f + g))
        (BoxIntegral.extendIccZero I f + BoxIntegral.extendIccZero I g)
        (Box.Icc I) := fun x hx ↦ by
      classical
      simp [BoxIntegral.extendIccZero, hx]
    rw [integrable_riemann_congr_Icc hadd]
    exact hf.add hg
  smul_mem' := by
    intro c f hf
    change Integrable _ _ _ _
    have hsmul : EqOn (BoxIntegral.extendIccZero I (c • f)) (c • BoxIntegral.extendIccZero I f)
        (Box.Icc I) :=
      fun x hx ↦ by
        classical
        simp [BoxIntegral.extendIccZero, hx]
    rw [integrable_riemann_congr_Icc hsmul]
    exact hf.smul c
  sup_mem' := by
    intro f g hf hg
    change Integrable _ _ _ _
    have hsup : EqOn (BoxIntegral.extendIccZero I (f ⊔ g))
        (BoxIntegral.extendIccZero I f ⊔ BoxIntegral.extendIccZero I g)
        (Box.Icc I) := fun x hx ↦ by
      classical
      simp [BoxIntegral.extendIccZero, hx]
    rw [integrable_riemann_congr_Icc hsup]
    exact hf.sup_riemann hg
  inf_mem' := by
    intro f g hf hg
    change Integrable _ _ _ _
    have hinf : EqOn (BoxIntegral.extendIccZero I (f ⊓ g))
        (BoxIntegral.extendIccZero I f ⊓ BoxIntegral.extendIccZero I g)
        (Box.Icc I) := fun x hx ↦ by
      classical
      simp [BoxIntegral.extendIccZero, hx]
    rw [integrable_riemann_congr_Icc hinf]
    exact hf.inf_riemann hg

/-- Membership in `BoxIntegral.riemannSublattice I` is Riemann integrability of `extendIccZero`. -/
@[simp, grind =]
theorem BoxIntegral.mem_riemannSublattice_iff {ι : Type*} [Fintype ι] {I : Box ι}
    {f : Box.Icc I → ℝ} :
    f ∈ BoxIntegral.riemannSublattice I ↔
      Integrable I IntegrationParams.Riemann (BoxIntegral.extendIccZero I f)
        volume.toBoxAdditive.toSMul :=
  Iff.rfl

/-- **Lebesgue characterization of `ℛ(K) = 𝒜𝒞_b(K)`**: a function `f : Box.Icc I → ℝ` belongs to
`riemannSublattice I` if and only if `f` is bounded and almost everywhere continuous on the
subtype `Box.Icc I` equipped with restricted Lebesgue measure `volume.comap Subtype.val`. -/
theorem BoxIntegral.mem_riemannSublattice_iff_isBoundedAEContinuous {ι : Type*} [Fintype ι]
    {I : Box ι} {f : Box.Icc I → ℝ} :
    f ∈ BoxIntegral.riemannSublattice I ↔
      Function.IsBoundedAEContinuous (volume.comap (Subtype.val : Box.Icc I → (ι → ℝ))) f := by
  rw [BoxIntegral.mem_riemannSublattice_iff,
    integrable_riemann_iff_bounded_and_ae_continuousWithinAt,
    Function.isBoundedAEContinuous_iff]
  have hmeas : MeasurableSet (Box.Icc I) := I.isCompact_Icc.measurableSet
  have hcont_iff : ∀ x : Box.Icc I,
      ContinuousWithinAt (BoxIntegral.extendIccZero I f) (Box.Icc I) x.1 ↔
        ContinuousAt f x := fun x ↦ by
    rw [continuousWithinAt_iff_continuousAt_domRestrict (h := x.2)]
    exact ⟨fun hc ↦ hc.congr (Eventually.of_forall fun y ↦ BoxIntegral.extendIccZero_coe I f y),
      fun hc ↦ hc.congr (Eventually.of_forall fun y ↦ (BoxIntegral.extendIccZero_coe I f y).symm)⟩
  refine and_congr ?_ ?_
  · exact ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun x ↦ BoxIntegral.extendIccZero_coe I f x ▸ hC x.1 x.2⟩,
      fun ⟨C, hC⟩ ↦ ⟨C, fun x hx ↦ by
        simpa [BoxIntegral.extendIccZero_coe I f ⟨x, hx⟩] using hC ⟨x, hx⟩⟩⟩
  · rw [ae_restrict_iff_subtype hmeas]
    exact eventually_congr (Eventually.of_forall hcont_iff)

/-- The compact `N`-dimensional interval `∏_{k=1}^N [l_k, u_k]` inside `EuclideanSpace ℝ (Fin N)`
associated with a box `I : Box (Fin N)`. -/
def BoxIntegral.euclidBoxSet {N : ℕ} (I : Box (Fin N)) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x : EuclideanSpace ℝ (Fin N) | x.ofLp ∈ Box.Icc I}

/-- Definitional membership characterization for `BoxIntegral.euclidBoxSet`. -/
@[simp, grind =]
theorem BoxIntegral.mem_euclidBoxSet_iff {N : ℕ} {I : Box (Fin N)}
    {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ BoxIntegral.euclidBoxSet I ↔ x.ofLp ∈ Box.Icc I := Iff.rfl

/-- `euclidBoxSet I` is compact in `EuclideanSpace ℝ (Fin N)`. -/
theorem BoxIntegral.isCompact_euclidBoxSet {N : ℕ} (I : Box (Fin N)) :
    IsCompact (BoxIntegral.euclidBoxSet I) := by
  have heq : BoxIntegral.euclidBoxSet I = (WithLp.toLp 2) '' Box.Icc I := by
    ext x
    exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hy⟩
  rw [heq]
  exact I.isCompact_Icc.image (PiLp.continuous_toLp 2 _)

/-- Zero-extension of `f : euclidBoxSet I → ℝ` to `(Fin N → ℝ) → ℝ` for box Riemann integration. -/
noncomputable def BoxIntegral.extendEuclidBoxZero {N : ℕ} (I : Box (Fin N))
    (f : BoxIntegral.euclidBoxSet I → ℝ) : (Fin N → ℝ) → ℝ :=
  BoxIntegral.extendIccZero I (fun y ↦ f ⟨WithLp.toLp 2 y.1, y.2⟩)

/-- Definitional unfolding of `BoxIntegral.extendEuclidBoxZero`. -/
theorem BoxIntegral.extendEuclidBoxZero_def {N : ℕ} (I : Box (Fin N))
    (f : BoxIntegral.euclidBoxSet I → ℝ) :
    BoxIntegral.extendEuclidBoxZero I f =
      BoxIntegral.extendIccZero I (fun y ↦ f ⟨WithLp.toLp 2 y.1, y.2⟩) := rfl

/-- The vector sublattice `ℛ(K)` of Riemann integrable functions on the compact `N`-dimensional
interval `euclidBoxSet I ⊆ EuclideanSpace ℝ (Fin N)`. -/
noncomputable def BoxIntegral.euclidRiemannSublattice {N : ℕ} (I : Box (Fin N)) :
    VectorSublattice (BoxIntegral.euclidBoxSet I → ℝ) where
  carrier := {f : BoxIntegral.euclidBoxSet I → ℝ |
    (fun y : Box.Icc I ↦ f ⟨WithLp.toLp 2 y.1, y.2⟩) ∈ BoxIntegral.riemannSublattice I}
  zero_mem' := (BoxIntegral.riemannSublattice I).zero_mem
  add_mem' {_ _} hf hg := (BoxIntegral.riemannSublattice I).add_mem hf hg
  smul_mem' c {_} hf := (BoxIntegral.riemannSublattice I).smul_mem c hf
  sup_mem' {_ _} hf hg := (BoxIntegral.riemannSublattice I).sup_mem hf hg
  inf_mem' {_ _} hf hg := (BoxIntegral.riemannSublattice I).inf_mem hf hg

/-- Membership in `euclidRiemannSublattice I` is Riemann integrability on `I`. -/
@[simp, grind =]
theorem BoxIntegral.mem_euclidRiemannSublattice_iff {N : ℕ} {I : Box (Fin N)}
    {f : BoxIntegral.euclidBoxSet I → ℝ} :
    f ∈ BoxIntegral.euclidRiemannSublattice I ↔
      Integrable I IntegrationParams.Riemann (BoxIntegral.extendEuclidBoxZero I f)
        volume.toBoxAdditive.toSMul := Iff.rfl

/-- **Lebesgue characterization of `ℛ(K) = 𝒜𝒞_b(K)` on `EuclideanSpace ℝ (Fin N)`**: `f` belongs to
`euclidRiemannSublattice I` if and only if `f` is bounded and almost everywhere continuous with
respect to Lebesgue measure restricted to `euclidBoxSet I`. -/
theorem BoxIntegral.mem_euclidRiemannSublattice_iff_isBoundedAEContinuous {N : ℕ} {I : Box (Fin N)}
    {f : BoxIntegral.euclidBoxSet I → ℝ} :
    f ∈ BoxIntegral.euclidRiemannSublattice I ↔
      Function.IsBoundedAEContinuous
        (volume.comap (Subtype.val : BoxIntegral.euclidBoxSet I → EuclideanSpace ℝ (Fin N))) f := by
  change (fun y : Box.Icc I ↦ f ⟨WithLp.toLp 2 y.1, y.2⟩) ∈ BoxIntegral.riemannSublattice I ↔ _
  rw [BoxIntegral.mem_riemannSublattice_iff_isBoundedAEContinuous,
    Function.isBoundedAEContinuous_iff, Function.isBoundedAEContinuous_iff]
  let homeo : Box.Icc I ≃ₜ BoxIntegral.euclidBoxSet I :=
    { toFun := fun y ↦ ⟨WithLp.toLp 2 y.1, y.2⟩
      invFun := fun x ↦ ⟨x.1.ofLp, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := ((PiLp.continuous_toLp 2 _).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val).subtype_mk _ }
  refine and_congr ?_ ?_
  · exact ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun x ↦ hC (homeo.symm x)⟩,
      fun ⟨C, hC⟩ ↦ ⟨C, fun y ↦ hC (homeo y)⟩⟩
  · have hpres : MeasurePreserving (WithLp.toLp 2 : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N))
        volume volume :=
      PiLp.volume_preserving_toLp (Fin N)
    have hmeasI : MeasurableSet (Box.Icc I) := I.isCompact_Icc.measurableSet
    have hmeasE : MeasurableSet (BoxIntegral.euclidBoxSet I) :=
      (BoxIntegral.isCompact_euclidBoxSet I).isClosed.measurableSet
    have hmap_sub : Measure.map homeo
        (volume.comap (Subtype.val : Box.Icc I → (Fin N → ℝ))) =
        volume.comap (Subtype.val : BoxIntegral.euclidBoxSet I → EuclideanSpace ℝ (Fin N)) := by
      ext s hs
      rw [Measure.map_apply homeo.continuous.measurable hs,
        comap_subtype_coe_apply hmeasI _ _, comap_subtype_coe_apply hmeasE _ _]
      have himg : (Subtype.val '' (homeo ⁻¹' s) : Set (Fin N → ℝ)) =
          (WithLp.toLp 2) ⁻¹' (Subtype.val '' s) := by
        ext z; simp [homeo]
      rw [himg, hpres.measure_preimage
        ((MeasurableEmbedding.subtype_coe hmeasE).measurableSet_image.mpr hs).nullMeasurableSet]
    rw [← hmap_sub, homeo.measurableEmbedding.ae_map_iff]
    refine eventually_congr (Eventually.of_forall fun y ↦ ?_)
    exact ⟨fun hc ↦ by
        have hcomp : f = (fun z : Box.Icc I ↦ f (homeo z)) ∘ homeo.symm := rfl
        rw [hcomp]
        exact hc.comp homeo.symm.continuous.continuousAt,
      fun hc ↦ hc.comp homeo.continuous.continuousAt⟩

/-! ### 3. Euclidean Korovkin Test Functions and Quadratic Decompositions -/

namespace EuclideanSpace

/-- The `k`-th coordinate projection `pr_k : X → ℝ` on a subset `X ⊆ EuclideanSpace ℝ (Fin N)`. -/
def coordProj {N : ℕ} (X : Set (EuclideanSpace ℝ (Fin N))) (k : Fin N) (x : X) : ℝ :=
  x.1.ofLp k

/-- Definitional unfolding of `EuclideanSpace.coordProj`. -/
@[simp, grind =]
theorem coordProj_apply {N : ℕ} (X : Set (EuclideanSpace ℝ (Fin N))) (k : Fin N) (x : X) :
    coordProj X k x = x.1.ofLp k := rfl

/-- Continuity of `coordProj X k` on `X`. -/
theorem continuous_coordProj {N : ℕ} (X : Set (EuclideanSpace ℝ (Fin N))) (k : Fin N) :
    Continuous (coordProj X k) :=
  (continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)

/-- The sum-of-squares function `∑_{k=1}^N pr_k^2(x) = ‖x‖^2` on `X ⊆ EuclideanSpace ℝ (Fin N)`. -/
def sumSqNorm {N : ℕ} (X : Set (EuclideanSpace ℝ (Fin N))) (x : X) : ℝ :=
  ∑ k : Fin N, (x.1.ofLp k) ^ 2

/-- Definitional unfolding of `EuclideanSpace.sumSqNorm`. -/
@[simp, grind =]
theorem sumSqNorm_apply {N : ℕ} (X : Set (EuclideanSpace ℝ (Fin N))) (x : X) :
    sumSqNorm X x = ∑ k : Fin N, (x.1.ofLp k) ^ 2 := rfl

/-- `sumSqNorm X x` equals the squared Euclidean norm `‖(x : EuclideanSpace ℝ (Fin N))‖ ^ 2`. -/
theorem sumSqNorm_eq_norm_sq {N : ℕ} (X : Set (EuclideanSpace ℝ (Fin N))) (x : X) :
    sumSqNorm X x = ‖x.1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun k _ ↦ (Real.norm_eq_abs _ ▸ sq_abs _).symm

/-- Continuity of `sumSqNorm X` on `X`. -/
theorem continuous_sumSqNorm {N : ℕ} (X : Set (EuclideanSpace ℝ (Fin N))) :
    Continuous (sumSqNorm X) := by
  unfold sumSqNorm
  fun_prop

/-- Membership in the `(2N + 2)`-element Euclidean Korovkin test family
`{1, ±pr_1, …, ±pr_N, ∑_{k=1}^N pr_k^2}` on `X ⊆ EuclideanSpace ℝ (Fin N)`. -/
def MemKorovkinTestSet {N : ℕ} (X : Set (EuclideanSpace ℝ (Fin N))) (h : X → ℝ) : Prop :=
  h = 1 ∨ (∃ k : Fin N, h = coordProj X k) ∨ (∃ k : Fin N, h = -coordProj X k) ∨
    h = sumSqNorm X

/-- Definitional characterization of `EuclideanSpace.MemKorovkinTestSet`. -/
@[simp, grind =]
theorem memKorovkinTestSet_iff {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))} {h : X → ℝ} :
    MemKorovkinTestSet X h ↔
      h = 1 ∨ (∃ k : Fin N, h = coordProj X k) ∨ (∃ k : Fin N, h = -coordProj X k) ∨
        h = sumSqNorm X := Iff.rfl

/-- Membership in the `(N + 2)`-element positive-cone Korovkin test family
`{1, -pr_1, …, -pr_N, ∑_{k=1}^N pr_k^2}` on `X ⊆ EuclideanSpace ℝ (Fin N)`. -/
def MemPosConeKorovkinTestSet {N : ℕ} (X : Set (EuclideanSpace ℝ (Fin N))) (h : X → ℝ) : Prop :=
  h = 1 ∨ (∃ k : Fin N, h = -coordProj X k) ∨ h = sumSqNorm X

/-- Definitional characterization of `EuclideanSpace.MemPosConeKorovkinTestSet`. -/
@[simp, grind =]
theorem memPosConeKorovkinTestSet_iff {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))} {h : X → ℝ} :
    MemPosConeKorovkinTestSet X h ↔
      h = 1 ∨ (∃ k : Fin N, h = -coordProj X k) ∨ h = sumSqNorm X := Iff.rfl

/-- Nonnegative-coefficient decomposition of `‖x - ω‖ ^ 2` into the `(2N + 2)` Korovkin test
functions whenever `M ≥ pr_k(ω)` for all `k` (in particular, `M = max(pr_1(ω), …, pr_N(ω), 0)`). -/
theorem norm_sub_sq_eq_test_combination {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))}
    (x ω : X) (M : ℝ) :
    ‖x.1 - ω.1‖ ^ 2 =
      sumSqNorm X x + 2 * ∑ k : Fin N, (M - coordProj X k ω) * coordProj X k x +
        2 * M * ∑ k : Fin N, (-coordProj X k x) + ‖ω.1‖ ^ 2 * (1 : X → ℝ) x := by
  rw [EuclideanSpace.norm_sq_eq, sumSqNorm_apply, EuclideanSpace.norm_sq_eq, Finset.mul_sum,
    Finset.mul_sum]
  simp only [Pi.one_apply, mul_one, coordProj_apply, WithLp.ofLp_sub, Pi.sub_apply,
    Real.norm_eq_abs, sq_abs]
  have hlin : ∀ k : Fin N, (x.1.ofLp k - ω.1.ofLp k) ^ 2 =
      (x.1.ofLp k) ^ 2 + 2 * ((M - ω.1.ofLp k) * x.1.ofLp k) + 2 * M * (-x.1.ofLp k) +
        (ω.1.ofLp k) ^ 2 := fun _ ↦ by ring
  simp_rw [hlin, Finset.sum_add_distrib]

/-- Positive-cone nonnegative-coefficient decomposition of `‖x - ω‖ ^ 2` into the `(N + 2)` test
functions `1`, `-pr_k`, and `∑ pr_k^2`. -/
theorem norm_sub_sq_eq_posCone_test_combination {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))}
    (x ω : X) :
    ‖x.1 - ω.1‖ ^ 2 =
      sumSqNorm X x + 2 * ∑ k : Fin N, coordProj X k ω * (-coordProj X k x) +
        ‖ω.1‖ ^ 2 * (1 : X → ℝ) x := by
  rw [EuclideanSpace.norm_sq_eq, sumSqNorm_apply, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  simp only [Pi.one_apply, mul_one, coordProj_apply, WithLp.ofLp_sub, Pi.sub_apply,
    Real.norm_eq_abs, sq_abs]
  have hlin : ∀ k : Fin N, (x.1.ofLp k - ω.1.ofLp k) ^ 2 =
      (x.1.ofLp k) ^ 2 + 2 * (ω.1.ofLp k * (-x.1.ofLp k)) + (ω.1.ofLp k) ^ 2 := fun _ ↦ by ring
  simp_rw [hlin, Finset.sum_add_distrib]

end EuclideanSpace

/-! ### 4. Conditional-Average Maximal Operator Example from Section 2 -/

/-- The conditional-average supremum operator
`(S f)(t) = sup { (μ.real A)⁻¹ * ∫_A f dμ | A measurable, 0 < μ.real A ≤ t }`
on bounded continuous functions `α →ᵇ ℝ`, illustrating the unital weakly nonlinear monotone
operators of Section 2. -/
noncomputable def conditionalAvgMaxOp {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ : Measure α) (f : α →ᵇ ℝ) (t : ℝ) : ℝ :=
  sSup ((fun A : Set α ↦ (μ.real A)⁻¹ * ∫ s in A, f s ∂μ) ''
    {A : Set α | MeasurableSet A ∧ 0 < μ.real A ∧ μ.real A ≤ t})

/-- Definitional unfolding of `conditionalAvgMaxOp`. -/
theorem conditionalAvgMaxOp_def {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ : Measure α) (f : α →ᵇ ℝ) (t : ℝ) :
    conditionalAvgMaxOp μ f t =
      sSup ((fun A : Set α ↦ (μ.real A)⁻¹ * ∫ s in A, f s ∂μ) ''
        {A : Set α | MeasurableSet A ∧ 0 < μ.real A ∧ μ.real A ≤ t}) := rfl

section ConditionalAvgMaxOpProps

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]

private lemma bddAbove_conditionalAvgSet (f : α →ᵇ ℝ) (t : ℝ) :
    BddAbove ((fun A : Set α ↦ (μ.real A)⁻¹ * ∫ s in A, f s ∂μ) ''
      {A : Set α | MeasurableSet A ∧ 0 < μ.real A ∧ μ.real A ≤ t}) := by
  refine ⟨‖f‖, ?_⟩
  rintro _ ⟨A, ⟨_, hApos, _⟩, rfl⟩
  rw [inv_mul_le_iff₀ hApos]
  calc
    ∫ s in A, f s ∂μ ≤ ‖∫ s in A, f s ∂μ‖ := Real.le_norm_self _
    _ ≤ ‖f‖ * μ.real A := norm_setIntegral_le_of_norm_le_const (measure_lt_top μ A)
        fun s _ ↦ f.norm_coe_le_norm s
    _ = μ.real A * ‖f‖ := mul_comm _ _

/-- When `{A | MeasurableSet A ∧ 0 < μ.real A ≤ t}` is nonempty at `t`, `conditionalAvgMaxOp μ`
is unital (`S(1)(t) = 1`) at `t`. -/
theorem conditionalAvgMaxOp_one {t : ℝ}
    (hne : ∃ A : Set α, MeasurableSet A ∧ 0 < μ.real A ∧ μ.real A ≤ t) :
    conditionalAvgMaxOp μ 1 t = 1 := by
  rw [conditionalAvgMaxOp_def]
  obtain ⟨A₀, hA₀⟩ := hne
  have hone : ∀ A : Set α, 0 < μ.real A →
      (μ.real A)⁻¹ * (∫ s in A, (1 : α →ᵇ ℝ) s ∂μ) = 1 := fun A hApos ↦ by
    change (μ.real A)⁻¹ * (∫ _ in A, (1 : ℝ) ∂μ) = 1
    rw [setIntegral_const, smul_eq_mul, mul_one, inv_mul_cancel₀ hApos.ne']
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, A₀, hA₀, rfl⟩ ?_
    rintro _ ⟨A, ⟨_, hApos, _⟩, rfl⟩
    exact (hone A hApos).le
  · refine le_csSup (bddAbove_conditionalAvgSet μ 1 t) ⟨A₀, hA₀, hone A₀ hA₀.2.1⟩

/-- When `{A | MeasurableSet A ∧ 0 < μ.real A ≤ τ b}` is nonempty for every `b : β`, the operator
`f ↦ (b : β) ↦ conditionalAvgMaxOp μ f (τ b)` is weakly nonlinear and monotone. -/
theorem isWeaklyNonlinear_conditionalAvgMaxOp [OpensMeasurableSpace α] {β : Type*} (τ : β → ℝ)
    (hne : ∀ b : β, ∃ A : Set α, MeasurableSet A ∧ 0 < μ.real A ∧ μ.real A ≤ τ b) :
    IsWeaklyNonlinear (1 : α →ᵇ ℝ) (fun (f : α →ᵇ ℝ) (b : β) ↦ conditionalAvgMaxOp μ f (τ b)) ∧
      Monotone (fun (f : α →ᵇ ℝ) (b : β) ↦ conditionalAvgMaxOp μ f (τ b)) := by
  have hint : ∀ (f : α →ᵇ ℝ) (A : Set α), IntegrableOn f A μ := fun f A ↦
    (f.integrable μ).integrableOn
  refine ⟨⟨⟨fun f g b ↦ ?_, fun c hc f ↦ funext fun b ↦ ?_⟩,
      fun f c hc ↦ funext fun b ↦ ?_⟩, fun f g hfg b ↦ ?_⟩
  · obtain ⟨A₀, hA₀⟩ := hne b
    change conditionalAvgMaxOp μ (f + g) (τ b) ≤
      conditionalAvgMaxOp μ f (τ b) + conditionalAvgMaxOp μ g (τ b)
    rw [conditionalAvgMaxOp_def, conditionalAvgMaxOp_def, conditionalAvgMaxOp_def]
    refine csSup_le ⟨_, A₀, hA₀, rfl⟩ ?_
    rintro _ ⟨A, hA, rfl⟩; dsimp only
    have hsum : (μ.real A)⁻¹ * ∫ s in A, (f + g) s ∂μ =
        (μ.real A)⁻¹ * (∫ s in A, f s ∂μ) + (μ.real A)⁻¹ * ∫ s in A, g s ∂μ := by
      rw [show (fun s ↦ (f + g : α →ᵇ ℝ) s) = fun s ↦ f s + g s from rfl,
        integral_add (hint f A) (hint g A), mul_add]
    rw [hsum]
    exact add_le_add (le_csSup (bddAbove_conditionalAvgSet μ f (τ b)) ⟨A, hA, rfl⟩)
      (le_csSup (bddAbove_conditionalAvgSet μ g (τ b)) ⟨A, hA, rfl⟩)
  · rcases eq_or_lt_of_le hc with rfl | _
    · obtain ⟨A₀, hA₀⟩ := hne b
      simp only [zero_smul, Pi.zero_apply, conditionalAvgMaxOp_def]
      refine le_antisymm (csSup_le ⟨_, A₀, hA₀, rfl⟩ ?_)
        (le_csSup (bddAbove_conditionalAvgSet μ 0 _) ⟨A₀, hA₀, by simp⟩)
      rintro _ ⟨A, _, rfl⟩; simp
    · change conditionalAvgMaxOp μ (c • f) (τ b) = c • conditionalAvgMaxOp μ f (τ b)
      rw [conditionalAvgMaxOp_def, conditionalAvgMaxOp_def, ← Real.sSup_smul_of_nonneg hc]
      congr 1; ext y; simp only [mem_image, Set.mem_smul_set, smul_eq_mul]
      refine ⟨fun ⟨A, hA, hy⟩ ↦ ⟨(μ.real A)⁻¹ * ∫ s in A, f s ∂μ, ⟨A, hA, rfl⟩, ?_⟩,
        fun ⟨_, ⟨A, hA, rfl⟩, hy⟩ ↦ ⟨A, hA, ?_⟩⟩
      · rw [← hy, show (fun s ↦ (c • f : α →ᵇ ℝ) s) = fun s ↦ c * f s from rfl,
          integral_const_mul]; ring
      · rw [← hy, show (fun s ↦ (c • f : α →ᵇ ℝ) s) = fun s ↦ c * f s from rfl,
          integral_const_mul]; ring
  · obtain ⟨A₀, hA₀⟩ := hne b
    change conditionalAvgMaxOp μ (f + c • 1) (τ b) =
      conditionalAvgMaxOp μ f (τ b) + c * conditionalAvgMaxOp μ 1 (τ b)
    rw [conditionalAvgMaxOp_one μ (hne b), mul_one,
      conditionalAvgMaxOp_def, conditionalAvgMaxOp_def]
    have hshift : ∀ A : Set α, MeasurableSet A → 0 < μ.real A →
        (μ.real A)⁻¹ * (∫ s in A, (f + c • 1 : α →ᵇ ℝ) s ∂μ) =
          (μ.real A)⁻¹ * (∫ s in A, f s ∂μ) + c := fun A _ hApos ↦ by
      have heq : (fun s ↦ (f + c • (1 : α →ᵇ ℝ)) s) = fun s ↦ f s + c := by ext s; simp
      rw [heq, integral_add (hint f A) (integrableOn_const (measure_ne_top μ A)),
        setIntegral_const, smul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hApos.ne', one_mul]
    refine le_antisymm (csSup_le ⟨_, A₀, hA₀, rfl⟩ ?_) ?_
    · rintro _ ⟨A, hA, rfl⟩; dsimp only
      rw [hshift A hA.1 hA.2.1]
      linarith [le_csSup (bddAbove_conditionalAvgSet μ f (τ b)) ⟨A, hA, rfl⟩]
    · suffices sSup ((fun A ↦ (μ.real A)⁻¹ * ∫ s in A, f s ∂μ) ''
          {A | MeasurableSet A ∧ 0 < μ.real A ∧ μ.real A ≤ τ b}) ≤
          sSup ((fun A ↦ (μ.real A)⁻¹ * ∫ s in A, (f + c • 1) s ∂μ) ''
            {A | MeasurableSet A ∧ 0 < μ.real A ∧ μ.real A ≤ τ b}) - c by linarith
      refine csSup_le ⟨_, A₀, hA₀, rfl⟩ ?_
      rintro _ ⟨A, hA, rfl⟩; dsimp only
      linarith [hshift A hA.1 hA.2.1,
        le_csSup (bddAbove_conditionalAvgSet μ (f + c • 1) (τ b)) ⟨A, hA, rfl⟩]
  · obtain ⟨A₀, hA₀⟩ := hne b
    change conditionalAvgMaxOp μ f (τ b) ≤ conditionalAvgMaxOp μ g (τ b)
    rw [conditionalAvgMaxOp_def, conditionalAvgMaxOp_def]
    refine csSup_le ⟨_, A₀, hA₀, rfl⟩ ?_
    rintro _ ⟨A, hA, rfl⟩; dsimp only
    refine (le_csSup (bddAbove_conditionalAvgSet μ g (τ b)) ⟨A, hA, rfl⟩).trans' ?_
    exact mul_le_mul_of_nonneg_left
      (integral_mono (hint f A) (hint g A) hfg) (inv_nonneg.mpr hA.2.1.le)

/-- Monotonicity projection of `conditionalAvgMaxOp`. -/
theorem monotone_conditionalAvgMaxOp [OpensMeasurableSpace α] {β : Type*} (τ : β → ℝ)
    (hne : ∀ b : β, ∃ A : Set α, MeasurableSet A ∧ 0 < μ.real A ∧ μ.real A ≤ τ b) :
    Monotone (fun (f : α →ᵇ ℝ) (b : β) ↦ conditionalAvgMaxOp μ f (τ b)) :=
  (isWeaklyNonlinear_conditionalAvgMaxOp μ τ hne).2

end ConditionalAvgMaxOpProps

/-! ### 5. Unit Boxes and Euclidean Unit-Interval Equivalence -/

/-- The `N`-dimensional unit cube `[0, 1]^N` as a `Box (Fin N)`. -/
def BoxIntegral.unitBox (N : ℕ) : Box (Fin N) where
  lower := 0
  upper := 1
  lower_lt_upper _ := zero_lt_one

/-- Characterization of `Box.Icc (unitBox N)`. -/
@[simp, grind =]
theorem BoxIntegral.mem_Icc_unitBox {N : ℕ} {x : Fin N → ℝ} :
    x ∈ Box.Icc (BoxIntegral.unitBox N) ↔ ∀ i : Fin N, x i ∈ Set.Icc (0 : ℝ) 1 := by
  simp [Box.Icc_def, BoxIntegral.unitBox, Pi.le_def, forall_and]

/-- Canonical homeomorphism between `euclidBoxSet (unitBox 1)` and `unitInterval`. -/
noncomputable def euclid1EquivUnitInterval :
    BoxIntegral.euclidBoxSet (BoxIntegral.unitBox 1) ≃ₜ unitInterval where
  toFun x := ⟨x.1.ofLp 0,
    (BoxIntegral.mem_Icc_unitBox.mp (BoxIntegral.mem_euclidBoxSet_iff.mp x.2)) 0⟩
  invFun t := ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (t : ℝ)), by
    rw [BoxIntegral.mem_euclidBoxSet_iff, BoxIntegral.mem_Icc_unitBox]; exact fun _ ↦ t.2⟩
  left_inv x := Subtype.ext (WithLp.ofLp_injective 2 (funext fun i ↦ by rw [Fin.eq_zero i]))
  right_inv _ := Subtype.ext rfl
  continuous_toFun := ((continuous_apply 0).comp
    ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ ↦ continuous_subtype_val)).subtype_mk fun t ↦ by
      rw [BoxIntegral.mem_euclidBoxSet_iff, BoxIntegral.mem_Icc_unitBox]; exact fun _ ↦ t.2

@[simp]
lemma euclid1EquivUnitInterval_apply (x : BoxIntegral.euclidBoxSet (BoxIntegral.unitBox 1)) :
    (euclid1EquivUnitInterval x : ℝ) = x.1.ofLp 0 := rfl

end arxiv_2206_14102

end Papers

end
