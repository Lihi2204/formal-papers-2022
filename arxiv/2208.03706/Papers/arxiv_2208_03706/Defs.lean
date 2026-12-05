module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanlong Bao, Fangqin Ye, "A Carleson type
   measure and a family of M\"obius invariant function spaces", arXiv:2208.03706v1,
   https://arxiv.org/abs/2208.03706. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.BMOA
public import PaperLib.Analysis.Complex.DiskSpace.Bloch
public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Defs
public import PaperLib.Analysis.InnerFunctionRegularity.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification

/-!
# Core Definitions and Conformal APIs for $s$-Carleson Measures and $F(p, p-2, s)$ Spaces

Foundational definitions, conformal change-of-variables formulas, and operator APIs in Lean with
standard axioms for Guanlong Bao and Fangqin Ye, *"A Carleson type measure and a family of Möbius
invariant function spaces"* (`arXiv:2208.03706v1`).

## Main declarations
- **Automorphisms**: `IsDiskAutomorphism`, `DiskAut`, `diskAutHomeomorph`, `deriv_mobiusInvolution`,
  `norm_deriv_mobiusInvolution`, `one_sub_norm_mobiusInvolution_sq`.
- **Function spaces**: `MemDiskHolomorphic`, `MemDiskHInfty`, `MemBlochSpace`, `MemDiskGrowthSpace`,
  `MemBlochTypeThree`, `fSpaceEnergy`, `fSpaceSeminorm`, `MemFSpace`, `fSpaceEnergy_comp_aut`,
  `fSpaceSeminorm_comp_sub_apply_zero`, `nSpaceEnergy`, `MemNSpace`.
- **Carleson & Blaschke**: `unitCircleArc`, `carlesonBox`, `IsSCarlesonMeasure`, `sCarlesonSup`,
  `seqCarlesonMeasureSq`, `seqCarlesonMeasureRadial`, `nSpaceMeasure`,
  `pseudoHyperbolicExpr_eq_norm_mobiusInvolution`, `pseudoHyperbolicDisk`, `IsSeparatedSeq`,
  `IsInterpolatingFor`, `IsInterpolatingBlaschkeProduct`, `IsCarlesonNewmanBlaschkeProduct`.
- **Operators & ODEs**: `diskPrim`, `volterraJ`, `volterraI`, `multOp`, `IsBoundedHInftyToFSpace`,
  `modifiedCesaroOp`, `cesaroOp`, `IsSecondOrderODESolution`, `HasZeroSequenceOnDisk`,
  `multiplierSpace`.

## Source correspondence
`main.tex`, Sections 1–4 (lines 83–679).
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2208_03706

/-! ### 1. Unit Disc, Möbius Involutions $\sigma_a$, and $\mathrm{Aut}(\mathbb{D})$ -/

section DiskAutomorphisms

private lemma diskArea_ae_mem_ball : ∀ᵐ z ∂Complex.diskArea, z ∈ ball (0 : ℂ) 1 := by
  rw [ae_iff, Complex.diskArea_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_ball,
    show {z : ℂ | z ∉ ball (0 : ℂ) 1} ∩ ball (0 : ℂ) 1 = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.1 h.2, measure_empty, mul_zero]
private lemma one_sub_norm_sq_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 :=
  TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)
private lemma measurable_mobiusInvolution (a : ℂ) : Measurable (Complex.mobiusInvolution a) := by
  rw [funext (Complex.mobiusInvolution_def a)]; fun_prop
private lemma norm_one_sub_star_mul_bounds {b w : ℂ} {r : ℝ} (hb : ‖b‖ ≤ 1) (hw : ‖w‖ ≤ r) : 1 - r
    ≤ ‖1 - star b * w‖ ∧ ‖1 - star b * w‖ ≤ 1 + r := by
  have h1 := norm_sub_norm_le (1 : ℂ) (star b * w); have h2 := norm_sub_le (1 : ℂ) (star b * w)
  rw [norm_one, norm_mul, norm_star] at h1 h2
  exact ⟨by nlinarith [norm_nonneg b, norm_nonneg w], by nlinarith [norm_nonneg b, norm_nonneg w]⟩
/-- Complex derivative of $\sigma_a(z) = \frac{a - z}{1 - \bar{a} z}$ when $1 - \bar{a} z \ne 0$.
-/
theorem deriv_mobiusInvolution {a z : ℂ} (hden : 1 - star a * z ≠ 0) : deriv
    (Complex.mobiusInvolution a) z = -(1 - (‖a‖ : ℂ) ^ 2) / (1 - star a * z) ^ 2 :=
  (Complex.hasDerivAt_mobiusInvolution hden).deriv
/-- Derivative norm formula $\|\sigma_a'(z)\| = \frac{1 - \|a\|^2}{\|1 - \bar{a} z\|^2}$ on
$\mathbb{D}$. -/
theorem norm_deriv_mobiusInvolution {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv (Complex.mobiusInvolution a) z‖ = (1 - ‖a‖ ^ 2) / ‖1 - star a * z‖ ^ 2 := by
  rw [deriv_mobiusInvolution
      (Complex.one_sub_star_mul_ne_zero (mem_ball_zero_iff.mp ha) (mem_ball_zero_iff.mp hz).le),
    norm_div, norm_neg, norm_pow,
    show (1 : ℂ) - (‖a‖ : ℂ) ^ 2 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_of_nonneg (one_sub_norm_sq_pos ha).le]
/-- Poincaré–Möbius defect identity $1 - \|\sigma_a(z)\|^2 = \frac{(1 - \|a\|^2)(1 - \|z\|^2)}{\|1
- \bar{a} z\|^2}$ on $\mathbb{D}$. -/
theorem one_sub_norm_mobiusInvolution_sq {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ)
    1) : 1 - ‖Complex.mobiusInvolution a z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - star a * z‖
    ^ 2 := by
  have hden := Complex.one_sub_star_mul_ne_zero (mem_ball_zero_iff.mp ha)
    (mem_ball_zero_iff.mp hz).le
  rw [Complex.mobiusInvolution_def, norm_div, div_pow,
    one_sub_div (pow_ne_zero 2 (norm_ne_zero_iff.mpr hden)),
    Complex.norm_sq_one_sub_star_mul_sub_norm_sq_sub]
/-- Equivariance $\sigma_{u a}(u w) = u \sigma_a(w)$ for unimodular $u \in \mathbb{C}$. -/
theorem mobiusInvolution_mul_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (a w : ℂ) :
    Complex.mobiusInvolution (u * a) (u * w) = u * Complex.mobiusInvolution a w := by
  have huu : star u * u = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', hu, Complex.ofReal_one, one_pow]
  have hden : 1 - star (u * a) * (u * w) = 1 - star a * w := by
    calc 1 - star (u * a) * (u * w) = 1 - star a * ((star u * u) * w) := by
          simp [star_mul, mul_assoc, mul_comm, mul_left_comm]
      _ = 1 - star a * w := by rw [huu, one_mul]
  rw [Complex.mobiusInvolution_def, Complex.mobiusInvolution_def, hden, ← mul_sub, mul_div_assoc]
/-- Holomorphic automorphism predicate $\varphi \in \mathrm{Aut}(\mathbb{D})$ on `ball 0 1`. -/
def IsDiskAutomorphism (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧ Set.BijOn φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
theorem isDiskAutomorphism_def (φ : ℂ → ℂ) : IsDiskAutomorphism φ = (DifferentiableOn ℂ φ (ball (0
    : ℂ) 1) ∧ Set.BijOn φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) := rfl
@[simp, grind =] theorem isDiskAutomorphism_iff {φ : ℂ → ℂ} : IsDiskAutomorphism φ ↔
    DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧ Set.BijOn φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  Iff.rfl
theorem IsDiskAutomorphism.differentiableOn {φ : ℂ → ℂ} (hφ : IsDiskAutomorphism φ) :
    DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := hφ.1
theorem IsDiskAutomorphism.bijOn {φ : ℂ → ℂ} (hφ : IsDiskAutomorphism φ) : Set.BijOn φ (ball (0 :
    ℂ) 1) (ball (0 : ℂ) 1) := hφ.2
theorem IsDiskAutomorphism.mapsTo {φ : ℂ → ℂ} (hφ : IsDiskAutomorphism φ) : Set.MapsTo φ (ball (0 :
    ℂ) 1) (ball (0 : ℂ) 1) := hφ.2.mapsTo
theorem IsDiskAutomorphism.injOn {φ : ℂ → ℂ} (hφ : IsDiskAutomorphism φ) : Set.InjOn φ (ball (0 :
    ℂ) 1) := hφ.2.injOn
theorem IsDiskAutomorphism.surjOn {φ : ℂ → ℂ} (hφ : IsDiskAutomorphism φ) : Set.SurjOn φ (ball (0 :
    ℂ) 1) (ball (0 : ℂ) 1) := hφ.2.surjOn
theorem IsDiskAutomorphism.congr {φ ψ : ℂ → ℂ} (hφ : IsDiskAutomorphism φ) (heq : Set.EqOn φ ψ
    (ball (0 : ℂ) 1)) : IsDiskAutomorphism ψ :=
  ⟨hφ.1.congr (fun _ hz ↦ (heq hz).symm), hφ.2.congr heq⟩
theorem isDiskAutomorphism_id : IsDiskAutomorphism id :=
  ⟨differentiableOn_id, bijOn_id (ball (0 : ℂ) 1)⟩
/-- For every $a \in \mathbb{D}$, the Möbius involution $\sigma_a$ is a disc automorphism. -/
theorem isDiskAutomorphism_mobiusInvolution {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) : IsDiskAutomorphism
    (Complex.mobiusInvolution a) := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hinv : Set.InvOn (Complex.mobiusInvolution a) (Complex.mobiusInvolution a)
      (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    ⟨fun _ hz ↦ Complex.mobiusInvolution_involutive ha1 (mem_ball_zero_iff.mp hz).le,
      fun _ hz ↦ Complex.mobiusInvolution_involutive ha1 (mem_ball_zero_iff.mp hz).le⟩
  exact ⟨Complex.differentiableOn_mobiusInvolution ha1,
    hinv.bijOn (Complex.mapsTo_mobiusInvolution_ball ha) (Complex.mapsTo_mobiusInvolution_ball ha)⟩
theorem IsDiskAutomorphism.const_mul {u : ℂ} (hu : ‖u‖ = 1) {φ : ℂ → ℂ} (hφ : IsDiskAutomorphism φ)
    : IsDiskAutomorphism (fun z ↦ u * φ z) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
  refine ⟨hφ.1.const_mul u, Set.BijOn.comp ⟨fun w hw ↦ ?_, (mul_right_injective₀ hu0).injOn,
    fun w hw ↦ ⟨u⁻¹ * w, ?_, mul_inv_cancel_left₀ hu0 w⟩⟩ hφ.2⟩
  · rw [mem_ball_zero_iff, norm_mul, hu, one_mul]; exact mem_ball_zero_iff.mp hw
  · rw [mem_ball_zero_iff, norm_mul, norm_inv, hu, inv_one, one_mul]; exact mem_ball_zero_iff.mp hw
theorem IsDiskAutomorphism.comp {ψ φ : ℂ → ℂ} (hψ : IsDiskAutomorphism ψ) (hφ : IsDiskAutomorphism
    φ) : IsDiskAutomorphism (ψ ∘ φ) :=
  ⟨hψ.1.comp hφ.1 hφ.mapsTo, hψ.2.comp hφ.2⟩
theorem IsDiskAutomorphism.invFunOn {φ : ℂ → ℂ} (hφ : IsDiskAutomorphism φ) : IsDiskAutomorphism
    (Function.invFunOn φ (ball (0 : ℂ) 1)) := by
  have hdiff := _root_.DifferentiableOn.invFunOn hφ.1 isOpen_ball hφ.injOn
  rw [hφ.bijOn.image_eq] at hdiff
  have hinv : Set.InvOn (Function.invFunOn φ (ball (0 : ℂ) 1)) φ
      (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    ⟨hφ.injOn.leftInvOn_invFunOn, fun _ hw ↦ Function.invFunOn_eq (hφ.surjOn hw)⟩
  exact ⟨hdiff, hφ.bijOn.symm hinv.symm⟩
/-- Möbius classification of $\mathrm{Aut}(\mathbb{D})$: $\varphi \in \mathrm{Aut}(\mathbb{D})$ iff
$\varphi(z) = e^{i\theta} \sigma_a(z)$ on $\mathbb{D}$ for some $\theta \in \mathbb{R}$ and $a \in
\mathbb{D}$. -/
theorem isDiskAutomorphism_iff_exists_mobiusInvolution {φ : ℂ → ℂ} : IsDiskAutomorphism φ ↔ ∃ θ :
    ℝ, ∃ a ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1, φ z = Complex.exp (θ * Complex.I) *
    Complex.mobiusInvolution a z := by
  constructor
  · intro hφ
    let g := Function.invFunOn φ (ball (0 : ℂ) 1); have hg : IsDiskAutomorphism g := hφ.invFunOn
    obtain ⟨u, a, _, hform⟩ := TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
      hφ.1 hg.1 hφ.mapsTo hg.mapsTo hφ.injOn.leftInvOn_invFunOn
      (fun _ hw ↦ Function.invFunOn_eq (hφ.surjOn hw))
    let v : Circle := -u; let θ : ℝ := Complex.arg (v : ℂ)
    have hexp : Complex.exp (θ * Complex.I) = -(u : ℂ) := by
      simpa [θ, v, Circle.coe_exp] using congrArg Subtype.val (Circle.exp_arg v)
    refine ⟨θ, (a : ℂ), mem_ball_zero_iff.mpr a.norm_lt_one, fun z hz ↦ ?_⟩
    have hz' := hform (Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz))
    rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply, Complex.UnitDisc.coe_mk] at hz'
    rw [hz', hexp, Complex.mobiusInvolution_def, Complex.star_def, div_eq_mul_inv, div_eq_mul_inv]
    ring
  · rintro ⟨θ, a, ha, heq⟩
    exact ((isDiskAutomorphism_mobiusInvolution ha).const_mul
      (Complex.norm_exp_ofReal_mul_I θ)).congr (fun z hz ↦ (heq z hz).symm)
/-- Infinitesimal Schwarz–Pick identity $\|\varphi'(z)\| (1 - \|z\|^2) = 1 - \|\varphi(z)\|^2$. -/
theorem norm_deriv_aut_mul_one_sub_sq {φ : ℂ → ℂ} (hφ : IsDiskAutomorphism φ) {z : ℂ} (hz : z ∈
    ball (0 : ℂ) 1) : ‖deriv φ z‖ * (1 - ‖z‖ ^ 2) = 1 - ‖φ z‖ ^ 2 := by
  obtain ⟨θ, a, ha, heq⟩ := isDiskAutomorphism_iff_exists_mobiusInvolution.mp hφ
  have hderiv : deriv φ z =
      deriv (fun w ↦ Complex.exp (θ * Complex.I) * Complex.mobiusInvolution a w) z :=
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) heq)
  have hdiff_mob := (Complex.differentiableOn_mobiusInvolution
    (mem_ball_zero_iff.mp ha)).differentiableAt (isOpen_ball.mem_nhds hz)
  rw [hderiv, deriv_const_mul _ hdiff_mob, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    heq z hz, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_deriv_mobiusInvolution ha hz, one_sub_norm_mobiusInvolution_sq ha hz, div_mul_eq_mul_div]
/-- Bundled holomorphic automorphism group $\mathrm{Aut}(\mathbb{D})$ of the open unit disc,
normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
structure DiskAut where
  /-- Underlying map `ℂ → ℂ`, normalized to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Holomorphic automorphism property on `Metric.ball (0 : ℂ) 1`. -/
  isDiskAutomorphism' : IsDiskAutomorphism toFun
  /-- Canonical zero normalization outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ z, z ∉ ball (0 : ℂ) 1 → toFun z = 0

namespace DiskAut

instance instFunLike : FunLike DiskAut ℂ ℂ where
  coe := toFun
  coe_injective φ ψ h := by cases φ; cases ψ; cases h; rfl
@[simp, grind =] theorem coe_mk (φ : ℂ → ℂ) (hφ : IsDiskAutomorphism φ) (hz : ∀ z, z ∉ ball (0 : ℂ)
    1 → φ z = 0) : ((⟨φ, hφ, hz⟩ : DiskAut) : ℂ → ℂ) = φ := rfl
@[ext] theorem ext {φ ψ : DiskAut} (h : ∀ z : ℂ, φ z = ψ z) : φ = ψ := DFunLike.ext φ ψ h
theorem isDiskAutomorphism (φ : DiskAut) : IsDiskAutomorphism φ := φ.isDiskAutomorphism'
@[simp, grind =] theorem apply_eq_zero_of_notMem (φ : DiskAut) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    φ z = 0 := φ.eq_zero_of_notMem' z hz
theorem apply_mem_ball (φ : DiskAut) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : φ z ∈ ball (0 : ℂ) 1 :=
    φ.isDiskAutomorphism.mapsTo hz
theorem ext_ball {φ ψ : DiskAut} (h : ∀ z ∈ ball (0 : ℂ) 1, φ z = ψ z) : φ = ψ := by
  ext z; by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [φ.apply_eq_zero_of_notMem hz, ψ.apply_eq_zero_of_notMem hz]
/-- Normalize an arbitrary `IsDiskAutomorphism` to `0` outside `ball 0 1`. -/
def ofIsDiskAutomorphism (φ : ℂ → ℂ) (hφ : IsDiskAutomorphism φ) : DiskAut :=
  { toFun := fun z ↦ by classical exact if z ∈ ball (0 : ℂ) 1 then φ z else 0
    isDiskAutomorphism' := by refine hφ.congr fun _ hz ↦ ?_; classical simp [hz]
    eq_zero_of_notMem' := by intro _ hz; classical simp [hz] }
@[simp, grind =] theorem ofIsDiskAutomorphism_apply_of_mem {φ : ℂ → ℂ} (hφ : IsDiskAutomorphism φ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ofIsDiskAutomorphism φ hφ z = φ z := by
  classical change (if z ∈ ball (0 : ℂ) 1 then φ z else 0) = φ z; simp [hz]
instance instOne : One DiskAut where one := ofIsDiskAutomorphism id isDiskAutomorphism_id
instance instMul : Mul DiskAut where
  mul φ ψ := ofIsDiskAutomorphism (φ ∘ ψ) (φ.isDiskAutomorphism.comp ψ.isDiskAutomorphism)
instance instInv : Inv DiskAut where
  inv φ := ofIsDiskAutomorphism (Function.invFunOn φ (ball (0 : ℂ) 1)) φ.isDiskAutomorphism.invFunOn
@[simp, grind =] theorem one_apply_of_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : (1 : DiskAut) z = z
    :=
  ofIsDiskAutomorphism_apply_of_mem isDiskAutomorphism_id hz
@[simp, grind =] theorem mul_apply_of_mem (φ ψ : DiskAut) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : (φ *
    ψ) z = φ (ψ z) :=
  ofIsDiskAutomorphism_apply_of_mem (φ.isDiskAutomorphism.comp ψ.isDiskAutomorphism) hz
@[simp, grind =] theorem inv_apply_of_mem (φ : DiskAut) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : (φ⁻¹ :
    DiskAut) z = Function.invFunOn φ (ball (0 : ℂ) 1) z :=
  ofIsDiskAutomorphism_apply_of_mem φ.isDiskAutomorphism.invFunOn hz
instance instGroup : Group DiskAut where
  mul_assoc φ ψ χ := ext_ball fun z hz ↦ by
    rw [mul_apply_of_mem _ _ hz, mul_apply_of_mem _ _ (χ.apply_mem_ball hz),
      mul_apply_of_mem _ _ hz, mul_apply_of_mem _ _ hz]
  one_mul φ := ext_ball fun z hz ↦ by
    rw [mul_apply_of_mem _ _ hz, one_apply_of_mem (φ.apply_mem_ball hz)]
  mul_one φ := ext_ball fun z hz ↦ by rw [mul_apply_of_mem _ _ hz, one_apply_of_mem hz]
  inv_mul_cancel φ := ext_ball fun z hz ↦ by
    rw [mul_apply_of_mem _ _ hz, inv_apply_of_mem _ (φ.apply_mem_ball hz), one_apply_of_mem hz]
    exact φ.isDiskAutomorphism.injOn.leftInvOn_invFunOn hz
/-- Canonical subspace topology on `DiskAut` induced from pointwise convergence on `ℂ → ℂ`. -/
instance instTopologicalSpace : TopologicalSpace DiskAut :=
  TopologicalSpace.induced (fun φ : DiskAut ↦ (φ : ℂ → ℂ)) inferInstance
theorem continuous_eval (z : ℂ) : Continuous (fun φ : DiskAut ↦ φ z) :=
  (continuous_apply z).comp continuous_induced_dom
/-- Standard disc automorphism `z ↦ u * σ_a(z)` bundled in `DiskAut` for `(a, u) ∈ 𝔻 × 𝕋`. -/
def ofCenterCircle (p : ball (0 : ℂ) 1 × Circle) : DiskAut :=
  ofIsDiskAutomorphism (fun z ↦ (p.2 : ℂ) * Complex.mobiusInvolution p.1.1 z)
    ((isDiskAutomorphism_mobiusInvolution p.1.2).const_mul (Circle.norm_coe p.2))
@[simp, grind =] theorem ofCenterCircle_apply_of_mem (p : ball (0 : ℂ) 1 × Circle) {z : ℂ} (hz : z
    ∈ ball (0 : ℂ) 1) : ofCenterCircle p z = (p.2 : ℂ) * Complex.mobiusInvolution p.1.1 z :=
  ofIsDiskAutomorphism_apply_of_mem _ hz
private lemma half_mem_ball : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]; norm_num
/-- Rotation factor $u = 2 \sigma_{\varphi(0)}(\varphi(1/2))$ of $\varphi = u \sigma_a$. -/
def recoverCircleVal (φ : DiskAut) : ℂ :=
  2 * Complex.mobiusInvolution (φ 0) (φ ((1 / 2 : ℝ) : ℂ))
theorem recoverCircleVal_ofCenterCircle (p : ball (0 : ℂ) 1 × Circle) : recoverCircleVal
    (ofCenterCircle p) = (p.2 : ℂ) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  unfold recoverCircleVal
  rw [ofCenterCircle_apply_of_mem p h0, ofCenterCircle_apply_of_mem p half_mem_ball,
    Complex.mobiusInvolution_zero_right, mobiusInvolution_mul_of_norm_eq_one (Circle.norm_coe p.2),
    Complex.mobiusInvolution_involutive (mem_ball_zero_iff.mp p.1.2)
      (mem_ball_zero_iff.mp half_mem_ball).le]; push_cast; ring
theorem norm_recoverCircleVal (φ : DiskAut) : ‖recoverCircleVal φ‖ = 1 := by
  obtain ⟨θ, a, ha, heq⟩ := isDiskAutomorphism_iff_exists_mobiusInvolution.mp φ.isDiskAutomorphism
  have hφ : φ = ofCenterCircle (⟨a, ha⟩, Circle.exp θ) := ext_ball fun z hz ↦ by
    rw [heq z hz, ofCenterCircle_apply_of_mem _ hz, Circle.coe_exp]
  rw [hφ, recoverCircleVal_ofCenterCircle, Circle.norm_coe]
/-- Continuous recovery of `u ∈ Circle` from `φ ∈ DiskAut` satisfying `φ = u * σ_a`. -/
def recoverCircle (φ : DiskAut) : Circle :=
  ⟨recoverCircleVal φ, by exact mem_sphere_zero_iff_norm.mpr (norm_recoverCircleVal φ)⟩
/-- Continuous recovery of `a ∈ ball 0 1` from `φ ∈ DiskAut` satisfying `φ = u * σ_a`. -/
def recoverCenter (φ : DiskAut) : ball (0 : ℂ) 1 :=
  ⟨star (recoverCircleVal φ) * φ 0, by
    rw [mem_ball_zero_iff, norm_mul, norm_star, norm_recoverCircleVal φ, one_mul]
    exact mem_ball_zero_iff.mp (φ.apply_mem_ball (mem_ball_self zero_lt_one))⟩
/-- Parameter pair `(a, u) ∈ 𝔻 × 𝕋` of `φ ∈ DiskAut`. -/
def toCenterCircle (φ : DiskAut) : ball (0 : ℂ) 1 × Circle := (recoverCenter φ, recoverCircle φ)
theorem toCenterCircle_ofCenterCircle (p : ball (0 : ℂ) 1 × Circle) : toCenterCircle
    (ofCenterCircle p) = p := by
  have hstar : star (p.2 : ℂ) * (p.2 : ℂ) = 1 := by
    rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe, Complex.ofReal_one, one_pow]
  apply Prod.ext
  · apply Subtype.ext
    change star (recoverCircleVal (ofCenterCircle p)) * ofCenterCircle p 0 = p.1.1
    rw [recoverCircleVal_ofCenterCircle, ofCenterCircle_apply_of_mem p (mem_ball_self zero_lt_one),
      Complex.mobiusInvolution_zero_right, ← mul_assoc, hstar, one_mul]
  · apply Subtype.ext; exact recoverCircleVal_ofCenterCircle p

end DiskAut

/-- Homeomorphism $\mathrm{Aut}(\mathbb{D}) \simeq_{\mathrm{top}} \mathbb{D} \times
\partial\mathbb{D}$ between `DiskAut` and `ball 0 1 × Circle`. -/
def diskAutHomeomorph : DiskAut ≃ₜ ball (0 : ℂ) 1 × Circle where
  toFun := DiskAut.toCenterCircle
  invFun := DiskAut.ofCenterCircle
  left_inv φ := by
    obtain ⟨θ, a, ha, heq⟩ :=
      isDiskAutomorphism_iff_exists_mobiusInvolution.mp φ.isDiskAutomorphism
    have hφ : φ = DiskAut.ofCenterCircle (⟨a, ha⟩, Circle.exp θ) := DiskAut.ext_ball fun z hz ↦ by
      rw [heq z hz, DiskAut.ofCenterCircle_apply_of_mem _ hz, Circle.coe_exp]
    rw [hφ, DiskAut.toCenterCircle_ofCenterCircle]
  right_inv := DiskAut.toCenterCircle_ofCenterCircle
  continuous_toFun := by
    have hc0 : Continuous (fun φ : DiskAut ↦ φ 0) := DiskAut.continuous_eval 0
    have hc1 : Continuous (fun φ : DiskAut ↦ φ ((1 / 2 : ℝ) : ℂ)) :=
      DiskAut.continuous_eval ((1 / 2 : ℝ) : ℂ)
    have hrec : Continuous DiskAut.recoverCircleVal := by
      unfold DiskAut.recoverCircleVal; simp only [Complex.mobiusInvolution_def]
      refine continuous_const.mul ((hc0.sub hc1).div
        (continuous_const.sub ((continuous_star.comp hc0).mul hc1)) fun φ ↦ ?_)
      exact Complex.one_sub_star_mul_ne_zero
        (mem_ball_zero_iff.mp (φ.apply_mem_ball (mem_ball_self zero_lt_one)))
        (mem_ball_zero_iff.mp (φ.apply_mem_ball DiskAut.half_mem_ball)).le
    exact (((continuous_star.comp hrec).mul hc0).subtype_mk _).prodMk (hrec.subtype_mk _)
  continuous_invFun := by
    rw [continuous_induced_rng, continuous_pi_iff]; intro z
    change Continuous (fun p : ball (0 : ℂ) 1 × Circle ↦ DiskAut.ofCenterCircle p z)
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · rw [show (fun p : ball (0 : ℂ) 1 × Circle ↦ DiskAut.ofCenterCircle p z) =
          fun p ↦ (p.2 : ℂ) * ((p.1.1 - z) / (1 - star p.1.1 * z)) from
        funext fun p ↦ DiskAut.ofCenterCircle_apply_of_mem p hz]
      have ha : Continuous (fun p : ball (0 : ℂ) 1 × Circle ↦ p.1.1) :=
        continuous_subtype_val.comp continuous_fst
      have hu : Continuous (fun p : ball (0 : ℂ) 1 × Circle ↦ (p.2 : ℂ)) :=
        continuous_subtype_val.comp continuous_snd
      refine hu.mul ((ha.sub continuous_const).div
        (continuous_const.sub ((continuous_star.comp ha).mul continuous_const)) fun p ↦ ?_)
      exact Complex.one_sub_star_mul_ne_zero (mem_ball_zero_iff.mp p.1.2)
        (mem_ball_zero_iff.mp hz).le
    · rw [show (fun p : ball (0 : ℂ) 1 × Circle ↦ DiskAut.ofCenterCircle p z) = fun _ ↦ 0 from
        funext fun p ↦ (DiskAut.ofCenterCircle p).apply_eq_zero_of_notMem hz]
      exact continuous_const
theorem nonempty_diskAut_homeomorph : Nonempty (DiskAut ≃ₜ ball (0 : ℂ) 1 × Circle) :=
  ⟨diskAutHomeomorph⟩

end DiskAutomorphisms

/-! ### 2. Analytic Function Spaces on $\mathbb{D}$ -/

section FunctionSpaces

/-- Membership predicate for $H(\mathbb{D})$, functions holomorphic on $\mathbb{D}$. -/
def MemDiskHolomorphic (f : ℂ → ℂ) : Prop := DifferentiableOn ℂ f (ball (0 : ℂ) 1)
theorem memDiskHolomorphic_def (f : ℂ → ℂ) : MemDiskHolomorphic f = DifferentiableOn ℂ f (ball (0 :
    ℂ) 1) := rfl
@[simp, grind =] theorem memDiskHolomorphic_iff {f : ℂ → ℂ} : MemDiskHolomorphic f ↔
    DifferentiableOn ℂ f (ball (0 : ℂ) 1) := Iff.rfl
/-- Extended supremum norm $\|f\|_\infty = \sup_{z \in \mathbb{D}} \|f(z)\|_e$ in `ℝ≥0∞`. -/
def diskHInftyENorm (f : ℂ → ℂ) : ℝ≥0∞ := ⨆ z ∈ ball (0 : ℂ) 1, ‖f z‖ₑ
theorem diskHInftyENorm_def (f : ℂ → ℂ) : diskHInftyENorm f = ⨆ z ∈ ball (0 : ℂ) 1, ‖f z‖ₑ := rfl
/-- Real supremum norm $\|f\|_\infty = \sup_{z \in \mathbb{D}} \|f(z)\|$ on $\mathbb{D}$. -/
def diskHInftyNorm (f : ℂ → ℂ) : ℝ := (diskHInftyENorm f).toReal
theorem diskHInftyNorm_def (f : ℂ → ℂ) : diskHInftyNorm f = (diskHInftyENorm f).toReal := rfl
theorem diskHInftyNorm_nonneg (f : ℂ → ℂ) : 0 ≤ diskHInftyNorm f := ENNReal.toReal_nonneg
/-- Membership predicate for $H^\infty(\mathbb{D})$, bounded holomorphic functions on $\mathbb{D}$.
-/
def MemDiskHInfty (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ diskHInftyENorm f < ⊤
theorem memDiskHInfty_def (f : ℂ → ℂ) : MemDiskHInfty f = (DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
    diskHInftyENorm f < ⊤) := rfl
@[simp, grind =] theorem memDiskHInfty_iff {f : ℂ → ℂ} : MemDiskHInfty f ↔ DifferentiableOn ℂ f
    (ball (0 : ℂ) 1) ∧ diskHInftyENorm f < ⊤ := Iff.rfl
theorem MemDiskHInfty.norm_le {f : ℂ → ℂ} (hf : MemDiskHInfty f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    : ‖f z‖ ≤ diskHInftyNorm f := by
  have hle : ENNReal.ofReal ‖f z‖ ≤ diskHInftyENorm f :=
    ofReal_norm (f z) ▸ le_biSup (fun w ↦ ‖f w‖ₑ) hz
  rw [diskHInftyNorm_def]
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_mono hf.2.ne hle
theorem diskHInftyNorm_le_of_forall {f : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ z ∈ ball (0 : ℂ) 1, ‖f
    z‖ ≤ M) : diskHInftyNorm f ≤ M :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (iSup₂_le fun z hz ↦ ofReal_norm (f z) ▸ ENNReal.ofReal_le_ofReal (h z hz))).trans_eq
    (ENNReal.toReal_ofReal hM)
theorem memDiskHInfty_iff_exists_bound {f : ℂ → ℂ} : MemDiskHInfty f ↔ DifferentiableOn ℂ f (ball
    (0 : ℂ) 1) ∧ ∃ M ≥ 0, ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M := by
  refine ⟨fun hf ↦ ⟨hf.1, diskHInftyNorm f, diskHInftyNorm_nonneg f, fun _ hz ↦ hf.norm_le hz⟩, ?_⟩
  rintro ⟨hf, M, _, hM⟩
  exact ⟨hf, (iSup₂_le fun z hz ↦ ofReal_norm (f z) ▸ ENNReal.ofReal_le_ofReal (hM z hz)).trans_lt
    ENNReal.ofReal_lt_top⟩
theorem memDiskHInfty_bcfZeroExtend (F : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) : MemDiskHInfty
    (Complex.bcfZeroExtend F.1) ∧ diskHInftyNorm (Complex.bcfZeroExtend F.1) = ‖F‖ := by
  have hmem : MemDiskHInfty (Complex.bcfZeroExtend F.1) := memDiskHInfty_iff_exists_bound.mpr
    ⟨F.2, ‖F‖, norm_nonneg F, fun z _ ↦ Complex.norm_bcfZeroExtend_le_norm F z⟩
  refine ⟨hmem, le_antisymm (diskHInftyNorm_le_of_forall (norm_nonneg F)
    fun z _ ↦ Complex.norm_bcfZeroExtend_le_norm F z) ?_⟩
  exact (BoundedContinuousFunction.norm_le (diskHInftyNorm_nonneg _)).mpr fun z ↦
    Complex.bcfZeroExtend_of_mem F.1 z.2 ▸ hmem.norm_le z.2
/-- Lift a `MemDiskHInfty` function to `Complex.HInftyBanachAlg (ball 0 1)`. -/
def MemDiskHInfty.toHInftyBanachAlg {f : ℂ → ℂ} (hf : MemDiskHInfty f) : Complex.HInftyBanachAlg
    (ball (0 : ℂ) 1) :=
  Complex.toHInftyBanachAlg (Complex.isBoundedHolomorphicOn_iff.mpr
    (memDiskHInfty_iff_exists_bound.mp hf))
@[simp, grind =] theorem MemDiskHInfty.coe_toHInftyBanachAlg_apply {f : ℂ → ℂ} (hf : MemDiskHInfty
    f) (z : ball (0 : ℂ) 1) : (hf.toHInftyBanachAlg).1 z = f z.1 := rfl
/-- Isometric norm preservation for `MemDiskHInfty.toHInftyBanachAlg`. -/
theorem MemDiskHInfty.norm_toHInftyBanachAlg {f : ℂ → ℂ} (hf : MemDiskHInfty f) :
    ‖hf.toHInftyBanachAlg‖ = diskHInftyNorm f :=
  le_antisymm
    ((BoundedContinuousFunction.norm_le (diskHInftyNorm_nonneg f)).mpr fun z ↦ hf.norm_le z.2)
    (diskHInftyNorm_le_of_forall (norm_nonneg _) fun z hz ↦
      BoundedContinuousFunction.norm_coe_le_norm hf.toHInftyBanachAlg.1 ⟨z, hz⟩)
/-- Membership predicate for the Bloch space $\mathcal{B}$ on $\mathbb{D}$. -/
def MemBlochSpace (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ Complex.SatisfiesBlochBound f
theorem memBlochSpace_def (f : ℂ → ℂ) : MemBlochSpace f = (DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
    Complex.SatisfiesBlochBound f) := rfl
@[simp, grind =] theorem memBlochSpace_iff {f : ℂ → ℂ} : MemBlochSpace f ↔ DifferentiableOn ℂ f
    (ball (0 : ℂ) 1) ∧ Complex.SatisfiesBlochBound f :=
  Iff.rfl
/-- The Bloch seminorm $\sup_{z \in \mathbb{D}} (1 - \|z\|^2) \|f'(z)\|$. -/
def blochSeminorm (f : ℂ → ℂ) : ℝ :=
  (⨆ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖deriv f z‖)).toReal
theorem blochSeminorm_def (f : ℂ → ℂ) : blochSeminorm f = (⨆ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal ((1
    - ‖z‖ ^ 2) * ‖deriv f z‖)).toReal := rfl
theorem MemDiskHInfty.memBlochSpace {f : ℂ → ℂ} (hf : MemDiskHInfty f) : MemBlochSpace f := by
  let B := Complex.DiskBlochSpace.ofHInfty hf.toHInftyBanachAlg
  refine ⟨hf.1, B.satisfiesBlochBound.congr fun z hz ↦ ?_⟩
  rw [Complex.DiskBlochSpace.ofHInfty_apply_of_mem _ hz, hf.coe_toHInftyBanachAlg_apply]
/-- Extended weighted norm $\|g\|_{H^\infty_\alpha}$ in `ℝ≥0∞`. -/
def diskGrowthENorm (α : ℝ) (g : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α * ‖g z‖)
theorem diskGrowthENorm_def (α : ℝ) (g : ℂ → ℂ) : diskGrowthENorm α g = ⨆ z ∈ ball (0 : ℂ) 1,
    ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α * ‖g z‖) := rfl
/-- Real weighted norm $\|g\|_{H^\infty_\alpha}$ of the growth space $H^\infty_\alpha$. -/
def diskGrowthNorm (α : ℝ) (g : ℂ → ℂ) : ℝ := (diskGrowthENorm α g).toReal
theorem diskGrowthNorm_def (α : ℝ) (g : ℂ → ℂ) : diskGrowthNorm α g = (diskGrowthENorm α g).toReal
    := rfl
/-- Membership predicate for the growth space $H^\infty_\alpha$ ($\alpha \ge 0$) on $\mathbb{D}$.
-/
def MemDiskGrowthSpace (α : ℝ) (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ diskGrowthENorm α g < ⊤
theorem memDiskGrowthSpace_def (α : ℝ) (g : ℂ → ℂ) : MemDiskGrowthSpace α g = (DifferentiableOn ℂ g
    (ball (0 : ℂ) 1) ∧ diskGrowthENorm α g < ⊤) := rfl
@[simp, grind =] theorem memDiskGrowthSpace_iff {α : ℝ} {g : ℂ → ℂ} : MemDiskGrowthSpace α g ↔
    DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ diskGrowthENorm α g < ⊤ :=
  Iff.rfl
theorem MemDiskGrowthSpace.weighted_norm_le {α : ℝ} {g : ℂ → ℂ} (hg : MemDiskGrowthSpace α g) {z :
    ℂ} (hz : z ∈ ball (0 : ℂ) 1) : (1 - ‖z‖ ^ 2) ^ α * ‖g z‖ ≤ diskGrowthNorm α g := by
  have hnn : 0 ≤ (1 - ‖z‖ ^ 2) ^ α * ‖g z‖ :=
    mul_nonneg (Real.rpow_nonneg (one_sub_norm_sq_pos hz).le α) (norm_nonneg _)
  have hle : ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α * ‖g z‖) ≤ diskGrowthENorm α g :=
    le_biSup (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α * ‖g w‖)) hz
  rw [diskGrowthNorm_def]
  simpa only [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono hg.2.ne hle
/-- Membership predicate for the Bloch-type space $\mathcal{B}^3$ on $\mathbb{D}$. -/
def MemBlochTypeThree (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
    (⨆ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 3 * ‖deriv f z‖)) < ⊤
theorem memBlochTypeThree_def (f : ℂ → ℂ) : MemBlochTypeThree f = (DifferentiableOn ℂ f (ball (0 :
    ℂ) 1) ∧ (⨆ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 3 * ‖deriv f z‖)) < ⊤) := rfl
@[simp, grind =] theorem memBlochTypeThree_iff {f : ℂ → ℂ} : MemBlochTypeThree f ↔ DifferentiableOn
    ℂ f (ball (0 : ℂ) 1) ∧ (⨆ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 3 * ‖deriv f z‖))
    < ⊤ := Iff.rfl
/-- Möbius-invariant $p$-th power energy functional $\|f\|_{F(p, p-2, s)}^p$ valued in `ℝ≥0∞`. -/
def fSpaceEnergy (p s : ℝ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ a ∈ ball (0 : ℂ) 1, ∫⁻ z, ENNReal.ofReal
    (‖deriv f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) *
      (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s) ∂Complex.diskArea
theorem fSpaceEnergy_def (p s : ℝ) (f : ℂ → ℂ) : fSpaceEnergy p s f = ⨆ a ∈ ball (0 : ℂ) 1, ∫⁻ z,
    ENNReal.ofReal (‖deriv f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) * (1 - ‖Complex.mobiusInvolution a z‖
    ^ 2) ^ s) ∂Complex.diskArea := rfl
/-- Real seminorm $\|f\|_{F(p, p-2, s)} = (\mathrm{fSpaceEnergy}\, p\, s\, f)^{1/p}$. -/
def fSpaceSeminorm (p s : ℝ) (f : ℂ → ℂ) : ℝ := (fSpaceEnergy p s f).toReal ^ (1 / p)
theorem fSpaceSeminorm_def (p s : ℝ) (f : ℂ → ℂ) : fSpaceSeminorm p s f = (fSpaceEnergy p s
    f).toReal ^ (1 / p) := rfl
theorem fSpaceSeminorm_nonneg (p s : ℝ) (f : ℂ → ℂ) : 0 ≤ fSpaceSeminorm p s f :=
  Real.rpow_nonneg ENNReal.toReal_nonneg _
/-- Membership predicate for the Möbius-invariant space $F(p, p-2, s)$ on $\mathbb{D}$. -/
def MemFSpace (p s : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ fSpaceEnergy p s f < ⊤
theorem memFSpace_def (p s : ℝ) (f : ℂ → ℂ) : MemFSpace p s f = (DifferentiableOn ℂ f (ball (0 : ℂ)
    1) ∧ fSpaceEnergy p s f < ⊤) := rfl
@[simp, grind =] theorem memFSpace_iff {p s : ℝ} {f : ℂ → ℂ} : MemFSpace p s f ↔ DifferentiableOn ℂ
    f (ball (0 : ℂ) 1) ∧ fSpaceEnergy p s f < ⊤ := Iff.rfl
theorem fSpaceEnergy_congr_ball {p s : ℝ} {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (ball (0 : ℂ) 1)) :
    fSpaceEnergy p s f₁ = fSpaceEnergy p s f₂ := by
  rw [fSpaceEnergy_def, fSpaceEnergy_def]
  refine iSup_congr fun a ↦ iSup_congr fun _ ↦ lintegral_congr_ae ?_
  filter_upwards [diskArea_ae_mem_ball] with z hz
  rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) heq)]
theorem fSpaceSeminorm_congr_ball {p s : ℝ} {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (ball (0 : ℂ) 1))
    : fSpaceSeminorm p s f₁ = fSpaceSeminorm p s f₂ := by
  rw [fSpaceSeminorm_def, fSpaceSeminorm_def, fSpaceEnergy_congr_ball heq]
theorem MemFSpace.congr_ball {p s : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : MemFSpace p s f₁) (heq : Set.EqOn f₁
    f₂ (ball (0 : ℂ) 1)) : MemFSpace p s f₂ :=
  ⟨hf.1.congr (fun _ hz ↦ (heq hz).symm), fSpaceEnergy_congr_ball heq ▸ hf.2⟩
@[simp] theorem fSpaceEnergy_sub_const (p s : ℝ) (f : ℂ → ℂ) (c : ℂ) : fSpaceEnergy p s (fun z ↦ f
    z - c) = fSpaceEnergy p s f := by
  simp [fSpaceEnergy_def, deriv_sub_const]
@[simp] theorem fSpaceEnergy_add_const (p s : ℝ) (f : ℂ → ℂ) (c : ℂ) : fSpaceEnergy p s (fun z ↦ f
    z + c) = fSpaceEnergy p s f := by
  simp [fSpaceEnergy_def, deriv_add_const]
@[simp] theorem fSpaceEnergy_const {p : ℝ} (hp : 0 < p) (s : ℝ) (c : ℂ) : fSpaceEnergy p s (fun _ ↦
    c) = 0 := by rw [fSpaceEnergy_def]; simp [Real.zero_rpow hp.ne']
@[simp] theorem fSpaceSeminorm_const {p : ℝ} (hp : 0 < p) (s : ℝ) (c : ℂ) : fSpaceSeminorm p s (fun
    _ ↦ c) = 0 := by
  rw [fSpaceSeminorm_def, fSpaceEnergy_const hp, ENNReal.toReal_zero,
    Real.zero_rpow (one_div_ne_zero hp.ne')]
theorem memFSpace_const {p : ℝ} (hp : 0 < p) (s : ℝ) (c : ℂ) : MemFSpace p s (fun _ ↦ c) :=
  ⟨differentiableOn_const c, by rw [fSpaceEnergy_const hp]; exact ENNReal.zero_lt_top⟩
theorem fSpaceEnergy_const_mul {p : ℝ} (hp : 0 < p) (s : ℝ) (c : ℂ) (f : ℂ → ℂ) : fSpaceEnergy p s
    (fun z ↦ c * f z) = ENNReal.ofReal (‖c‖ ^ p) * fSpaceEnergy p s f := by
  by_cases hc : c = 0
  · subst hc; simp [fSpaceEnergy_const hp, Real.zero_rpow hp.ne']
  · rw [fSpaceEnergy_def, fSpaceEnergy_def, ENNReal.mul_iSup]; refine iSup_congr fun a ↦ ?_
    rw [ENNReal.mul_iSup]; refine iSup_congr fun _ ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; refine lintegral_congr_ae ?_
    filter_upwards [diskArea_ae_mem_ball] with z _
    rw [deriv_const_mul_field, norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg c) p)]; congr 1; ring
theorem MemFSpace.const_mul {p s : ℝ} (hp : 0 < p) (c : ℂ) {f : ℂ → ℂ} (hf : MemFSpace p s f) :
    MemFSpace p s (fun z ↦ c * f z) :=
  ⟨hf.1.const_mul c, (fSpaceEnergy_const_mul hp s c f) ▸
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2⟩
/-- Quasi-subadditivity of `fSpaceEnergy` for $p > 0$. -/
theorem fSpaceEnergy_add_le {p s : ℝ} (hp : 0 < p) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball
    (0 : ℂ) 1)) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) : fSpaceEnergy p s (fun z ↦ f z + g z)
    ≤ ENNReal.ofReal (2 ^ p) * (fSpaceEnergy p s f + fSpaceEnergy p s g) := by
  let E (h : ℂ → ℂ) (a z : ℂ) : ℝ≥0∞ := ENNReal.ofReal
    (‖deriv h z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) * (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s)
  have hm_fun (h : ℂ → ℂ) (a : ℂ) : Measurable (E h a) :=
    ((((measurable_deriv h).norm.pow_const p).mul
      ((measurable_const.sub (measurable_norm.pow_const 2)).pow_const (p - 2))).mul
      ((measurable_const.sub ((measurable_mobiusInvolution a).norm.pow_const 2)).pow_const
        s)).ennreal_ofReal
  rw [fSpaceEnergy_def]; refine iSup₂_le fun a ha ↦ ?_
  have hle_a : (∫⁻ z, E (fun w ↦ f w + g w) a z ∂Complex.diskArea) ≤
      ENNReal.ofReal (2 ^ p) *
        ((∫⁻ z, E f a z ∂Complex.diskArea) + (∫⁻ z, E g a z ∂Complex.diskArea)) := by
    rw [mul_add, ← lintegral_const_mul _ (hm_fun f a), ← lintegral_const_mul _ (hm_fun g a),
      ← lintegral_add_left ((hm_fun f a).const_mul _)]
    refine lintegral_mono_ae ?_; filter_upwards [diskArea_ae_mem_ball] with z hz
    have hder : deriv (fun w ↦ f w + g w) z = deriv f z + deriv g z :=
      deriv_fun_add (hf.differentiableAt (isOpen_ball.mem_nhds hz))
        (hg.differentiableAt (isOpen_ball.mem_nhds hz))
    set x : ℝ := ‖deriv f z‖; set y : ℝ := ‖deriv g z‖
    have htri : ‖deriv f z + deriv g z‖ ^ p ≤ 2 ^ p * (x ^ p + y ^ p) := by
      have h1 : ‖deriv f z + deriv g z‖ ≤ 2 * max x y :=
        (norm_add_le _ _).trans (by linarith [le_max_left x y, le_max_right x y])
      have h2 : (max x y) ^ p ≤ x ^ p + y ^ p := by
        rcases max_cases x y with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> rw [hmax]
        · linarith [Real.rpow_nonneg (norm_nonneg (deriv g z)) p]
        · linarith [Real.rpow_nonneg (norm_nonneg (deriv f z)) p]
      exact (Real.rpow_le_rpow (norm_nonneg _) h1 hp.le).trans
        ((Real.mul_rpow zero_le_two (le_trans (norm_nonneg _) (le_max_left x y))).trans_le
          (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg zero_le_two p)))
    set w : ℝ := (1 - ‖z‖ ^ 2) ^ (p - 2) * (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s
    have hw_nn : 0 ≤ w := mul_nonneg (Real.rpow_nonneg (one_sub_norm_sq_pos hz).le _)
      (Real.rpow_nonneg (one_sub_norm_sq_pos (Complex.mapsTo_mobiusInvolution_ball ha hz)).le _)
    dsimp only [E]
    rw [mul_assoc (‖deriv (fun u ↦ f u + g u) z‖ ^ p), mul_assoc (x ^ p), mul_assoc (y ^ p),
      ← mul_add, hder, ← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hw_nn)
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hw_nn),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two p)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right htri hw_nn).trans_eq (by ring))
  exact hle_a.trans (mul_le_mul_right (add_le_add
    (le_biSup (fun b ↦ ∫⁻ z, E f b z ∂Complex.diskArea) ha)
    (le_biSup (fun b ↦ ∫⁻ z, E g b z ∂Complex.diskArea) ha)) _)
theorem MemFSpace.add {p s : ℝ} (hp : 0 < p) {f g : ℂ → ℂ} (hf : MemFSpace p s f) (hg : MemFSpace p
    s g) : MemFSpace p s (fun z ↦ f z + g z) :=
  ⟨hf.1.add hg.1, (fSpaceEnergy_add_le hp hf.1 hg.1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩))⟩
theorem MemFSpace.sub {p s : ℝ} (hp : 0 < p) {f g : ℂ → ℂ} (hf : MemFSpace p s f) (hg : MemFSpace p
    s g) : MemFSpace p s (fun z ↦ f z - g z) := by
  simpa [sub_eq_add_neg] using hf.add hp (hg.const_mul hp (-1))
/-- Exact Möbius invariance of `fSpaceEnergy` under $\varphi \in \mathrm{Aut}(\mathbb{D})$. -/
theorem fSpaceEnergy_comp_aut {p s : ℝ} {f φ : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hφ : IsDiskAutomorphism φ) : fSpaceEnergy p s (f ∘ φ) = fSpaceEnergy p s f := by
  let g := Function.invFunOn φ (ball (0 : ℂ) 1); have hg : IsDiskAutomorphism g := hφ.invFunOn
  have hgf : LeftInvOn g φ (ball (0 : ℂ) 1) := hφ.injOn.leftInvOn_invFunOn
  have hfg : RightInvOn g φ (ball (0 : ℂ) 1) := fun _ hw ↦ Function.invFunOn_eq (hφ.surjOn hw)
  let E (h : ℂ → ℂ) (a z : ℂ) : ℝ≥0∞ := ENNReal.ofReal
    (‖deriv h z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) * (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s)
  have hterm (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) :
      (∫⁻ z, E (f ∘ φ) a z ∂Complex.diskArea) = ∫⁻ w, E f (φ a) w ∂Complex.diskArea := by
    rw [Complex.diskArea_def, lintegral_smul_measure, lintegral_smul_measure]; congr 1
    have hcov := TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul
      (fun z hz ↦ hφ.1.differentiableAt (isOpen_ball.mem_nhds hz)) measurableSet_ball hφ.injOn
      (E f (φ a))
    rw [hφ.bijOn.image_eq] at hcov; rw [hcov]
    refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
    have hsp := norm_deriv_aut_mul_one_sub_sq hφ hz
    have hd_pos : 0 < ‖deriv φ z‖ := pos_of_mul_pos_left
      (hsp.symm ▸ one_sub_norm_sq_pos (hφ.mapsTo hz)) (one_sub_norm_sq_pos hz).le
    have hchain : deriv (f ∘ φ) z = deriv f (φ z) * deriv φ z :=
      deriv_comp z (hf.differentiableAt (isOpen_ball.mem_nhds (hφ.mapsTo hz)))
        (hφ.1.differentiableAt (isOpen_ball.mem_nhds hz))
    have h1mz : 1 - ‖z‖ ^ 2 = (1 - ‖φ z‖ ^ 2) * (‖deriv φ z‖)⁻¹ := by
      rw [← hsp, mul_right_comm, mul_inv_cancel₀ hd_pos.ne', one_mul]
    have hiso : ‖Complex.mobiusInvolution (φ a) (φ z)‖ = ‖Complex.mobiusInvolution a z‖ := by
      have h1 := TauCeti.pseudoHyperbolicExpr_map_eq hφ.1 hφ.mapsTo hg.1 hg.mapsTo hgf hz ha
      simpa only [TauCeti.pseudoHyperbolicExpr_def, Complex.mobiusInvolution_def,
        Complex.star_def, norm_div, norm_sub_rev] using h1
    have hrpow : ‖deriv φ z‖ ^ 2 * ‖deriv f (φ z)‖ ^ p * (1 - ‖φ z‖ ^ 2) ^ (p - 2) =
        ‖deriv (f ∘ φ) z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) := by
      rw [hchain, norm_mul, Real.mul_rpow (norm_nonneg _) hd_pos.le, h1mz,
        Real.mul_rpow (one_sub_norm_sq_pos (hφ.mapsTo hz)).le (inv_nonneg.mpr hd_pos.le),
        Real.inv_rpow hd_pos.le, ← Real.rpow_neg hd_pos.le]
      have hexp : ‖deriv φ z‖ ^ p * ‖deriv φ z‖ ^ (-(p - 2)) = ‖deriv φ z‖ ^ (2 : ℝ) := by
        rw [← Real.rpow_add hd_pos]; congr 1; ring
      rw [← Real.rpow_natCast ‖deriv φ z‖ 2, Nat.cast_ofNat, ← hexp]; ring
    dsimp only [E]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg ‖deriv φ z‖), hiso, ← mul_assoc, ← mul_assoc, hrpow]
  rw [fSpaceEnergy_def, fSpaceEnergy_def]
  refine le_antisymm (iSup₂_le fun a ha ↦ ?_) (iSup₂_le fun b hb ↦ ?_)
  · rw [hterm a ha]; exact le_biSup (fun w ↦ ∫⁻ z, E f w z ∂Complex.diskArea) (hφ.mapsTo ha)
  · have hgb : g b ∈ ball (0 : ℂ) 1 := hg.mapsTo hb
    have hterm_gb := hterm (g b) hgb; rw [hfg hb] at hterm_gb; rw [← hterm_gb]
    exact le_biSup (fun a ↦ ∫⁻ z, E (f ∘ φ) a z ∂Complex.diskArea) hgb
/-- Möbius invariance of the $F(p, p-2, s)$ seminorm. -/
theorem fSpaceSeminorm_comp_sub_apply_zero {p s : ℝ} {f φ : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball
    (0 : ℂ) 1)) (hφ : IsDiskAutomorphism φ) : fSpaceSeminorm p s (fun z ↦ f (φ z) - f (φ 0)) =
    fSpaceSeminorm p s f := by
  rw [fSpaceSeminorm_def, fSpaceEnergy_sub_const,
    show (fun z ↦ f (φ z)) = f ∘ φ from rfl, fSpaceEnergy_comp_aut hf hφ, fSpaceSeminorm_def]
theorem MemFSpace.comp_aut {p s : ℝ} {f φ : ℂ → ℂ} (hf : MemFSpace p s f) (hφ : IsDiskAutomorphism
    φ) : MemFSpace p s (f ∘ φ) :=
  ⟨hf.1.comp hφ.1 hφ.mapsTo, (fSpaceEnergy_comp_aut hf.1 hφ).trans_lt hf.2⟩
/-- Energy functional of the space $N_{p, s}$ on $\mathbb{D}$, valued in `ℝ≥0∞`. -/
def nSpaceEnergy (p s : ℝ) (A : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ w ∈ ball (0 : ℂ) 1, ∫⁻ z, ENNReal.ofReal
    (‖A z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (2 * p - 2) *
      (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s) ∂Complex.diskArea
theorem nSpaceEnergy_def (p s : ℝ) (A : ℂ → ℂ) : nSpaceEnergy p s A = ⨆ w ∈ ball (0 : ℂ) 1, ∫⁻ z,
    ENNReal.ofReal (‖A z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (2 * p - 2) * (1 - ‖Complex.mobiusInvolution w z‖ ^
    2) ^ s) ∂Complex.diskArea := rfl
/-- Membership predicate for the space $N_{p, s}$ on $\mathbb{D}$. -/
def MemNSpace (p s : ℝ) (A : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ A (ball (0 : ℂ) 1) ∧ nSpaceEnergy p s A < ⊤
theorem memNSpace_def (p s : ℝ) (A : ℂ → ℂ) : MemNSpace p s A = (DifferentiableOn ℂ A (ball (0 : ℂ)
    1) ∧ nSpaceEnergy p s A < ⊤) := rfl
@[simp, grind =] theorem memNSpace_iff {p s : ℝ} {A : ℂ → ℂ} : MemNSpace p s A ↔ DifferentiableOn ℂ
    A (ball (0 : ℂ) 1) ∧ nSpaceEnergy p s A < ⊤ := Iff.rfl

end FunctionSpaces

/-! ### 3. Carleson Boxes, $s$-Carleson Measures, Pseudo-Hyperbolic Disks, and Blaschke Products -/

section CarlesonAndBlaschke

/-- Closed arc $I(\theta_0, \ell) = \{e^{i\theta} : \theta \in [\theta_0 - \ell/2, \theta_0 +
\ell/2]\}$ of $\partial\mathbb{D}$. -/
def unitCircleArc (θ₀ ℓ : ℝ) : Set ℂ :=
  (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) '' Set.Icc (θ₀ - ℓ / 2) (θ₀ + ℓ / 2)
theorem unitCircleArc_def (θ₀ ℓ : ℝ) : unitCircleArc θ₀ ℓ = (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) *
    Complex.I)) '' Set.Icc (θ₀ - ℓ / 2) (θ₀ + ℓ / 2) := rfl
@[simp, grind =] theorem mem_unitCircleArc_iff {θ₀ ℓ : ℝ} {ζ : ℂ} : ζ ∈ unitCircleArc θ₀ ℓ ↔ ∃ θ ∈
    Set.Icc (θ₀ - ℓ / 2) (θ₀ + ℓ / 2), Complex.exp ((θ : ℂ) * Complex.I) = ζ := Iff.rfl
/-- Carleson box $S(I) = \{r \zeta \in \mathbb{D} : 1 - \frac{\ell}{2\pi} < r < 1,\, \zeta \in
I(\theta_0, \ell)\}$. -/
def carlesonBox (θ₀ ℓ : ℝ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 |
    ∃ r : ℝ, 1 - ℓ / (2 * Real.pi) < r ∧ r < 1 ∧ ∃ ζ ∈ unitCircleArc θ₀ ℓ, z = (r : ℂ) * ζ}
theorem carlesonBox_def (θ₀ ℓ : ℝ) : carlesonBox θ₀ ℓ = {z ∈ ball (0 : ℂ) 1 | ∃ r : ℝ, 1 - ℓ / (2 *
    Real.pi) < r ∧ r < 1 ∧ ∃ ζ ∈ unitCircleArc θ₀ ℓ, z = (r : ℂ) * ζ} :=
  rfl
@[simp, grind =] theorem mem_carlesonBox_iff {θ₀ ℓ : ℝ} {z : ℂ} : z ∈ carlesonBox θ₀ ℓ ↔ z ∈ ball
    (0 : ℂ) 1 ∧ ∃ r : ℝ, 1 - ℓ / (2 * Real.pi) < r ∧ r < 1 ∧ ∃ ζ ∈ unitCircleArc θ₀ ℓ, z = (r : ℂ)
    * ζ :=
  Iff.rfl
theorem carlesonBox_subset_ball (θ₀ ℓ : ℝ) : carlesonBox θ₀ ℓ ⊆ ball (0 : ℂ) 1 := fun _ hz ↦ hz.1
/-- Nonnegative Borel **$s$-Carleson measure** predicate on $\mathbb{D}$. -/
def IsSCarlesonMeasure (s : ℝ) (μ : Measure ℂ) : Prop :=
  μ (ball (0 : ℂ) 1) < ⊤ ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ θ₀ : ℝ, ∀ ℓ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
      μ (carlesonBox θ₀ ℓ) ≤ ENNReal.ofReal (C * ℓ ^ s)
theorem isSCarlesonMeasure_def (s : ℝ) (μ : Measure ℂ) : IsSCarlesonMeasure s μ = (μ (ball (0 : ℂ)
    1) < ⊤ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ θ₀ : ℝ, ∀ ℓ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), μ (carlesonBox θ₀ ℓ) ≤
    ENNReal.ofReal (C * ℓ ^ s)) := rfl
@[simp, grind =] theorem isSCarlesonMeasure_iff {s : ℝ} {μ : Measure ℂ} : IsSCarlesonMeasure s μ ↔
    μ (ball (0 : ℂ) 1) < ⊤ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ θ₀ : ℝ, ∀ ℓ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), μ
    (carlesonBox θ₀ ℓ) ≤ ENNReal.ofReal (C * ℓ ^ s) := Iff.rfl
theorem IsSCarlesonMeasure.mono {s : ℝ} {μ ν : Measure ℂ} (hν : IsSCarlesonMeasure s ν) (hle : μ ≤
    ν) : IsSCarlesonMeasure s μ := by
  rcases hν with ⟨hfin, C, hC, hbox⟩
  exact ⟨(hle _).trans_lt hfin, C, hC, fun θ₀ ℓ hℓ ↦ (hle _).trans (hbox θ₀ ℓ hℓ)⟩
theorem IsSCarlesonMeasure.smul_ofReal {s : ℝ} {c : ℝ} (hc : 0 ≤ c) {μ : Measure ℂ} (hμ :
    IsSCarlesonMeasure s μ) : IsSCarlesonMeasure s (ENNReal.ofReal c • μ) := by
  rcases hμ with ⟨hfin, C, hC, hbox⟩
  refine ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin, c * C, mul_nonneg hc hC, fun θ₀ ℓ hℓ ↦ ?_⟩
  simp only [smul_apply, smul_eq_mul]
  exact (mul_le_mul_right (hbox θ₀ ℓ hℓ) _).trans_eq (by rw [← ENNReal.ofReal_mul hc, mul_assoc])
/-- Möbius Poisson-type $s$-Carleson supremum on $\mathbb{D}$. -/
def sCarlesonSup (s : ℝ) (μ : Measure ℂ) : ℝ≥0∞ :=
  ⨆ a ∈ ball (0 : ℂ) 1,
    ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - star a * z‖ ^ 2) ^ s) ∂μ
theorem sCarlesonSup_def (s : ℝ) (μ : Measure ℂ) : sCarlesonSup s μ = ⨆ a ∈ ball (0 : ℂ) 1, ∫⁻ z in
    ball (0 : ℂ) 1, ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - star a * z‖ ^ 2) ^ s) ∂μ := rfl
/-- Discrete measure $\sum_n (1 - \|z_n\|^2)^s \delta_{z_n}$ associated with $(z_n)$. -/
def seqCarlesonMeasureSq {ι : Type*} (s : ℝ) (z : ι → ℂ) : Measure ℂ :=
  Measure.sum (fun n : ι ↦ ENNReal.ofReal ((1 - ‖z n‖ ^ 2) ^ s) • Measure.dirac (z n))
theorem seqCarlesonMeasureSq_def {ι : Type*} (s : ℝ) (z : ι → ℂ) : seqCarlesonMeasureSq s z =
    Measure.sum (fun n : ι ↦ ENNReal.ofReal ((1 - ‖z n‖ ^ 2) ^ s) • Measure.dirac (z n)) := rfl
/-- Discrete measure $\sum_n (1 - \|z_n\|)^s \delta_{z_n}$ associated with $(z_n)$. -/
def seqCarlesonMeasureRadial {ι : Type*} (s : ℝ) (z : ι → ℂ) : Measure ℂ :=
  Measure.sum (fun n : ι ↦ ENNReal.ofReal ((1 - ‖z n‖) ^ s) • Measure.dirac (z n))
theorem seqCarlesonMeasureRadial_def {ι : Type*} (s : ℝ) (z : ι → ℂ) : seqCarlesonMeasureRadial s z
    = Measure.sum (fun n : ι ↦ ENNReal.ofReal ((1 - ‖z n‖) ^ s) • Measure.dirac (z n)) := rfl
/-- Equivalence of the $s$-Carleson property for $\sum_n (1 - \|z_n\|^2)^s \delta_{z_n}$ and
$\sum_n (1 - \|z_n\|)^s \delta_{z_n}$ when $s \ge 0$ and $z_n \in \mathbb{D}$. -/
theorem isSCarlesonMeasure_seqCarlesonMeasureSq_iff_radial {ι : Type*} {s : ℝ} (hs : 0 ≤ s) {z : ι
    → ℂ} (hz : ∀ n, z n ∈ ball (0 : ℂ) 1) : IsSCarlesonMeasure s (seqCarlesonMeasureSq s z) ↔
    IsSCarlesonMeasure s (seqCarlesonMeasureRadial s z) := by
  have hle1 : seqCarlesonMeasureRadial s z ≤ seqCarlesonMeasureSq s z := by
    refine Measure.le_iff.mpr fun E hE ↦ ?_
    rw [seqCarlesonMeasureRadial_def, seqCarlesonMeasureSq_def, Measure.sum_apply _ hE,
      Measure.sum_apply _ hE]
    refine tsum_le_tsum fun n ↦ ?_
    simp only [smul_apply, smul_eq_mul]; have hzn : ‖z n‖ < 1 := mem_ball_zero_iff.mp (hz n)
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (by linarith) (by nlinarith [norm_nonneg (z n)]) hs)) _
  have hle2 : seqCarlesonMeasureSq s z ≤ ENNReal.ofReal (2 ^ s) • seqCarlesonMeasureRadial s z := by
    refine Measure.le_iff.mpr fun E hE ↦ ?_
    rw [seqCarlesonMeasureSq_def, smul_apply, smul_eq_mul, seqCarlesonMeasureRadial_def,
      Measure.sum_apply _ hE, Measure.sum_apply _ hE]
    simp_rw [smul_apply, smul_eq_mul, ← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun n ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two s)]
    have hzn : ‖z n‖ < 1 := mem_ball_zero_iff.mp (hz n)
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [← Real.mul_rpow zero_le_two (by linarith)]
    exact Real.rpow_le_rpow (one_sub_norm_sq_pos (hz n)).le (by nlinarith [norm_nonneg (z n)]) hs
  exact ⟨fun h ↦ h.mono hle1, fun h ↦ (h.smul_ofReal (Real.rpow_nonneg zero_le_two s)).mono hle2⟩
/-- Evaluation of `sCarlesonSup` on `seqCarlesonMeasureSq`. -/
theorem sCarlesonSup_seqCarlesonMeasureSq {ι : Type*} (s : ℝ) {z : ι → ℂ} (hz : ∀ n, z n ∈ ball (0
    : ℂ) 1) : sCarlesonSup s (seqCarlesonMeasureSq s z) = ⨆ a ∈ ball (0 : ℂ) 1, ∑' n : ι,
    ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (z n)‖ ^ 2) ^ s) := by
  have hrest : (seqCarlesonMeasureSq s z).restrict (ball (0 : ℂ) 1) =
      Measure.sum (fun n : ι ↦
        (ENNReal.ofReal ((1 - ‖z n‖ ^ 2) ^ s) • Measure.dirac (z n)).restrict (ball (0 : ℂ) 1)) :=
    Measure.ext fun E hE ↦ by
      rw [Measure.restrict_apply hE, seqCarlesonMeasureSq_def,
        Measure.sum_apply _ (hE.inter measurableSet_ball), Measure.sum_apply _ hE]
      exact tsum_congr fun _ ↦ (Measure.restrict_apply hE).symm
  rw [sCarlesonSup_def]; refine iSup_congr fun a ↦ iSup_congr fun ha ↦ ?_
  have hf_meas : Measurable
      (fun w : ℂ ↦ ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - star a * w‖ ^ 2) ^ s)) := by fun_prop
  change (∫⁻ w, _ ∂(seqCarlesonMeasureSq s z).restrict (ball (0 : ℂ) 1)) = _
  rw [hrest, lintegral_sum_measure]; refine tsum_congr fun n ↦ ?_
  classical
  rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    setLIntegral_dirac' hf_meas measurableSet_ball, ite_eq_left_iff.mpr fun h ↦ absurd (hz n) h,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (one_sub_norm_sq_pos (hz n)).le s),
    ← Real.mul_rpow (one_sub_norm_sq_pos (hz n)).le
      (div_nonneg (one_sub_norm_sq_pos ha).le (sq_nonneg _)),
    one_sub_norm_mobiusInvolution_sq ha (hz n)]; congr 2; ring
/-- Weighted area measure $\|A(z)\|^p (1 - \|z\|^2)^{2p - 2 + s}\,dm(z)$ for $N_{p, s}$. -/
def nSpaceMeasure (p s : ℝ) (A : ℂ → ℂ) : Measure ℂ :=
  Complex.diskArea.withDensity
    (fun z ↦ ENNReal.ofReal (‖A z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (2 * p - 2 + s)))
theorem nSpaceMeasure_def (p s : ℝ) (A : ℂ → ℂ) : nSpaceMeasure p s A =
    Complex.diskArea.withDensity (fun z ↦ ENNReal.ofReal (‖A z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (2 * p - 2 +
    s))) := rfl
/-- Exact equality `sCarlesonSup s (nSpaceMeasure p s A) = nSpaceEnergy p s A` for $A \in
H(\mathbb{D})$. -/
theorem sCarlesonSup_nSpaceMeasure_eq_nSpaceEnergy {p s : ℝ} {A : ℂ → ℂ} (hA : DifferentiableOn ℂ A
    (ball (0 : ℂ) 1)) : sCarlesonSup s (nSpaceMeasure p s A) = nSpaceEnergy p s A := by
  have hw_meas : AEMeasurable
      (fun z : ℂ ↦ ENNReal.ofReal (‖A z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (2 * p - 2 + s)))
      Complex.diskArea := by
    have hA_ae : AEMeasurable A Complex.diskArea :=
      (hA.continuousOn.aemeasurable measurableSet_ball).smul_measure _
    exact ((hA_ae.norm.pow_const p).mul
      ((measurable_const.sub (measurable_norm.pow_const 2)).pow_const
        (2 * p - 2 + s)).aemeasurable).ennreal_ofReal
  have hrest : (nSpaceMeasure p s A).restrict (ball (0 : ℂ) 1) = nSpaceMeasure p s A :=
    Measure.ext fun E hE ↦ by
      rw [Measure.restrict_apply hE, nSpaceMeasure_def,
        withDensity_apply _ (hE.inter measurableSet_ball), withDensity_apply _ hE]; congr 1
      rw [Complex.diskArea_def, Measure.restrict_smul, Measure.restrict_smul,
        Measure.restrict_restrict hE, Measure.restrict_restrict (hE.inter measurableSet_ball),
        Set.inter_assoc, Set.inter_self]
  rw [sCarlesonSup_def, nSpaceEnergy_def]; refine iSup_congr fun w ↦ iSup_congr fun hw ↦ ?_
  have hf_meas : Measurable
      (fun z : ℂ ↦ ENNReal.ofReal (((1 - ‖w‖ ^ 2) / ‖1 - star w * z‖ ^ 2) ^ s)) := by fun_prop
  change (∫⁻ z, _ ∂(nSpaceMeasure p s A).restrict (ball (0 : ℂ) 1)) = _
  rw [hrest, nSpaceMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀ hw_meas hf_meas.aemeasurable]
  refine lintegral_congr_ae ?_; filter_upwards [diskArea_ae_mem_ball] with z hz
  have hz_pos := one_sub_norm_sq_pos hz; have hw_pos := one_sub_norm_sq_pos hw
  dsimp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
    (Real.rpow_nonneg hz_pos.le _))]; congr 1
  rw [Real.rpow_add hz_pos (2 * p - 2) s, mul_assoc, mul_assoc,
    ← Real.mul_rpow hz_pos.le (div_nonneg hw_pos.le (sq_nonneg _)),
    show (1 - ‖z‖ ^ 2) * ((1 - ‖w‖ ^ 2) / ‖1 - star w * z‖ ^ 2) =
      (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - star w * z‖ ^ 2 by ring,
    ← one_sub_norm_mobiusInvolution_sq hw hz, ← mul_assoc]
/-- Identity $\rho(a, z) = \|\sigma_a(z)\|$ relating `TauCeti.pseudoHyperbolicExpr` to
`Complex.mobiusInvolution`. -/
theorem pseudoHyperbolicExpr_eq_norm_mobiusInvolution (a z : ℂ) :
    TauCeti.pseudoHyperbolicExpr a z = ‖Complex.mobiusInvolution a z‖ := by
  rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, Complex.mobiusInvolution_def, norm_div]
  congr 1
  calc ‖1 - (starRingEnd ℂ) z * a‖ = ‖star (1 - star z * a)‖ := (norm_star _).symm
    _ = ‖1 - star a * z‖ := by simp [mul_comm]
/-- Automorphism invariance $\rho(\varphi(a), \varphi(z)) = \rho(a, z)$ on $\mathbb{D}$. -/
theorem pseudoHyperbolicExpr_aut_eq {φ : ℂ → ℂ} (hφ : IsDiskAutomorphism φ) {a z : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    TauCeti.pseudoHyperbolicExpr (φ a) (φ z) = TauCeti.pseudoHyperbolicExpr a z :=
  TauCeti.pseudoHyperbolicExpr_map_eq hφ.1 hφ.mapsTo hφ.invFunOn.1 hφ.invFunOn.mapsTo
    hφ.injOn.leftInvOn_invFunOn ha hz
/-- Pseudo-hyperbolic disk $\Delta(a, r) = \{z \in \mathbb{D} : \rho(a, z) < r\}$. -/
def pseudoHyperbolicDisk (a : ℂ) (r : ℝ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr a z < r}
theorem pseudoHyperbolicDisk_def (a : ℂ) (r : ℝ) : pseudoHyperbolicDisk a r =
    {z ∈ ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr a z < r} := rfl
@[simp, grind =] theorem mem_pseudoHyperbolicDisk_iff {a z : ℂ} {r : ℝ} : z ∈ pseudoHyperbolicDisk
    a r ↔ z ∈ ball (0 : ℂ) 1 ∧ TauCeti.pseudoHyperbolicExpr a z < r := Iff.rfl
theorem pseudoHyperbolicDisk_subset_ball (a : ℂ) (r : ℝ) : pseudoHyperbolicDisk a r ⊆ ball (0 : ℂ)
    1 := fun _ hz ↦ hz.1
theorem center_mem_pseudoHyperbolicDisk {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {r : ℝ} (hr : 0 < r) : a
    ∈ pseudoHyperbolicDisk a r := ⟨ha, by simp [TauCeti.pseudoHyperbolicExpr_self, hr]⟩
theorem disjoint_pseudoHyperbolicDisk_of_two_mul_le {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈
    ball (0 : ℂ) 1) {r : ℝ} (hle : 2 * r ≤ TauCeti.pseudoHyperbolicExpr a b) : Disjoint
    (pseudoHyperbolicDisk a r) (pseudoHyperbolicDisk b r) := by
  rw [Set.disjoint_left]; intro z hza hzb
  have htri := TauCeti.pseudoHyperbolicExpr_triangle
    (mem_ball_zero_iff.mp ha) (mem_ball_zero_iff.mp hb) (mem_ball_zero_iff.mp hza.1)
  rw [TauCeti.pseudoHyperbolicExpr_comm z b] at htri; linarith [hza.2, hzb.2]
theorem image_mobiusInvolution_ball_eq_pseudoHyperbolicDisk {b : ℂ} (hb : b ∈ ball (0 : ℂ) 1) {r :
    ℝ} (hr1 : r ≤ 1) : Complex.mobiusInvolution b '' ball (0 : ℂ) r = pseudoHyperbolicDisk b r :=
    by
  have hb1 : ‖b‖ < 1 := mem_ball_zero_iff.mp hb
  ext z; constructor
  · rintro ⟨w, hw, rfl⟩; have hw1 : w ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1 hw
    refine ⟨Complex.mapsTo_mobiusInvolution_ball hb hw1, ?_⟩
    rw [pseudoHyperbolicExpr_eq_norm_mobiusInvolution,
      Complex.mobiusInvolution_involutive hb1 (mem_ball_zero_iff.mp hw1).le]
    exact mem_ball_zero_iff.mp hw
  · rintro ⟨hz_ball, hzr⟩
    rw [pseudoHyperbolicExpr_eq_norm_mobiusInvolution] at hzr
    exact ⟨Complex.mobiusInvolution b z, mem_ball_zero_iff.mpr hzr,
      Complex.mobiusInvolution_involutive hb1 (mem_ball_zero_iff.mp hz_ball).le⟩
/-- Comparability of `1 - ‖z‖^2` with `1 - ‖b‖^2` and `‖1 - star b * z‖` on $\Delta(b, r)$. -/
theorem pseudoHyperbolicDisk_radial_bounds {b z : ℂ} {r : ℝ} (hb : b ∈ ball (0 : ℂ) 1) (hr1 : r <
    1) (hz : z ∈ pseudoHyperbolicDisk b r) : ((1 - r) / (1 + r)) * (1 - ‖b‖ ^ 2) ≤ 1 - ‖z‖ ^ 2 ∧ 1
    - ‖z‖ ^ 2 ≤ ((1 + r) / (1 - r)) * (1 - ‖b‖ ^ 2) ∧ (1 - r) * ‖1 - star b * z‖ ≤ 1 - ‖z‖ ^ 2 ∧ 1
    - ‖z‖ ^ 2 ≤ (1 + r) * ‖1 - star b * z‖ := by
  have hb1 : ‖b‖ < 1 := mem_ball_zero_iff.mp hb; have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
  set w : ℂ := Complex.mobiusInvolution b z
  have hw_lt : ‖w‖ < r := pseudoHyperbolicExpr_eq_norm_mobiusInvolution b z ▸ hz.2
  have hr0 : 0 ≤ r := (norm_nonneg w).trans hw_lt.le
  have hw1 : ‖w‖ < 1 := hw_lt.trans hr1
  have hz_eq : z = Complex.mobiusInvolution b w :=
    (Complex.mobiusInvolution_involutive hb1 hz1.le).symm
  have hden_w_ne : 1 - star b * w ≠ 0 := Complex.one_sub_star_mul_ne_zero hb1 hw1.le
  have hden_w_pos : 0 < ‖1 - star b * w‖ := norm_pos_iff.mpr hden_w_ne
  obtain ⟨hden_w_ge', hden_w_le'⟩ := norm_one_sub_star_mul_bounds hb1.le (le_refl ‖w‖)
  have h1mz : 1 - ‖z‖ ^ 2 = (1 - ‖b‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - star b * w‖ ^ 2 := by
    rw [hz_eq, one_sub_norm_mobiusInvolution_sq hb (mem_ball_zero_iff.mpr hw1)]
  have h1mbz : ‖1 - star b * z‖ = (1 - ‖b‖ ^ 2) / ‖1 - star b * w‖ := by
    have hbb : star b * b = (‖b‖ : ℂ) ^ 2 := by rw [Complex.star_def, Complex.conj_mul']
    have halg : 1 - star b * z = ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) / (1 - star b * w) := by
      rw [hz_eq, Complex.mobiusInvolution_def, mul_div_assoc', sub_div' hden_w_ne]; congr 1
      push_cast; linear_combination -hbb
    rw [halg, norm_div, Complex.norm_of_nonneg (one_sub_norm_sq_pos hb).le]
  have hb_pos : 0 < 1 - ‖b‖ ^ 2 := one_sub_norm_sq_pos hb
  have hc3 : (1 - r) * ‖1 - star b * z‖ ≤ 1 - ‖z‖ ^ 2 := by
    rw [h1mz, h1mbz, mul_div_assoc', div_le_div_iff₀ hden_w_pos (pow_pos hden_w_pos 2)]
    have hq : (1 - r) * ‖1 - star b * w‖ ≤ 1 - ‖w‖ ^ 2 :=
      (mul_le_mul (show 1 - r ≤ 1 - ‖w‖ by linarith) hden_w_le' hden_w_pos.le
        (show (0 : ℝ) ≤ 1 - ‖w‖ by linarith)).trans_eq (by ring)
    exact (by ring : (1 - r) * (1 - ‖b‖ ^ 2) * ‖1 - star b * w‖ ^ 2 =
      (1 - ‖b‖ ^ 2) * ‖1 - star b * w‖ * ((1 - r) * ‖1 - star b * w‖)).trans_le
      ((mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq (by ring))
  have hc4 : 1 - ‖z‖ ^ 2 ≤ (1 + r) * ‖1 - star b * z‖ := by
    rw [h1mz, h1mbz, mul_div_assoc', div_le_div_iff₀ (pow_pos hden_w_pos 2) hden_w_pos]
    have hq : 1 - ‖w‖ ^ 2 ≤ (1 + r) * ‖1 - star b * w‖ :=
      (by ring : 1 - ‖w‖ ^ 2 = (1 + ‖w‖) * (1 - ‖w‖)).trans_le
        (mul_le_mul (by linarith) hden_w_ge' (by linarith) (by linarith))
    exact (by ring : (1 - ‖b‖ ^ 2) * (1 - ‖w‖ ^ 2) * ‖1 - star b * w‖ =
      (1 - ‖b‖ ^ 2) * ‖1 - star b * w‖ * (1 - ‖w‖ ^ 2)).trans_le
      ((mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq (by ring))
  refine ⟨?_, ?_, hc3, hc4⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    calc (1 - r) * (1 - ‖b‖ ^ 2) = (1 - r) * (‖1 - star b * z‖ * ‖1 - star b * w‖) := by
          rw [h1mbz, div_mul_cancel₀ _ hden_w_pos.ne']
      _ = ((1 - r) * ‖1 - star b * z‖) * ‖1 - star b * w‖ := by ring
      _ ≤ (1 - ‖z‖ ^ 2) * (1 + r) :=
          mul_le_mul hc3 (by linarith) hden_w_pos.le (one_sub_norm_sq_pos hz.1).le
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    calc (1 - ‖z‖ ^ 2) * (1 - r) ≤ ((1 + r) * ‖1 - star b * z‖) * ‖1 - star b * w‖ :=
          mul_le_mul hc4 (by linarith) (by linarith) (by positivity)
      _ = (1 + r) * (1 - ‖b‖ ^ 2) := by rw [mul_assoc, h1mbz, div_mul_cancel₀ _ hden_w_pos.ne']
/-- Comparability of `‖1 - star a * z‖` and `1 - ‖σ_a(z)‖^2` on $\Delta(b, r)$. -/
theorem pseudoHyperbolicDisk_kernel_bounds {a b z : ℂ} {r : ℝ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈
    ball (0 : ℂ) 1) (hr1 : r < 1) (hz : z ∈ pseudoHyperbolicDisk b r) : ((1 - r) / (1 + r)) * ‖1 -
    star a * b‖ ≤ ‖1 - star a * z‖ ∧ ‖1 - star a * z‖ ≤ ((1 + r) / (1 - r)) * ‖1 - star a * b‖ ∧
    ((1 - r) / (1 + r)) ^ 3 * (1 - ‖Complex.mobiusInvolution a b‖ ^ 2) ≤ 1 -
    ‖Complex.mobiusInvolution a z‖ ^ 2 ∧ 1 - ‖Complex.mobiusInvolution a z‖ ^ 2 ≤ ((1 + r) / (1 -
    r)) ^ 3 * (1 - ‖Complex.mobiusInvolution a b‖ ^ 2) := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hr0 : 0 ≤ r := (TauCeti.pseudoHyperbolicExpr_nonneg b z).trans hz.2.le
  have hup : ∀ {p q : ℂ}, p ∈ ball (0 : ℂ) 1 → q ∈ pseudoHyperbolicDisk p r →
      ‖1 - star a * q‖ ≤ ((1 + r) / (1 - r)) * ‖1 - star a * p‖ := fun {p q} hp hq ↦ by
    have hp1 : ‖p‖ < 1 := mem_ball_zero_iff.mp hp; have hq1 : ‖q‖ < 1 := mem_ball_zero_iff.mp hq.1
    set w : ℂ := Complex.mobiusInvolution p q
    have hw_lt : ‖w‖ < r := pseudoHyperbolicExpr_eq_norm_mobiusInvolution p q ▸ hq.2
    have hw1 : ‖w‖ < 1 := hw_lt.trans hr1
    have hq_eq : q = Complex.mobiusInvolution p w :=
      (Complex.mobiusInvolution_involutive hp1 hq1.le).symm
    have hden_pw : 1 - star p * w ≠ 0 := Complex.one_sub_star_mul_ne_zero hp1 hw1.le
    have hden_ap : 1 - star a * p ≠ 0 := Complex.one_sub_star_mul_ne_zero ha1 hp1.le
    have halg : (1 - star a * q) * (1 - star p * w) =
        (1 - star a * p) * (1 - w * star (Complex.mobiusInvolution p a)) := by
      rw [hq_eq, Complex.mobiusInvolution_def, Complex.mobiusInvolution_def]
      simp only [star_div₀, star_sub, star_one, star_mul, star_star]
      rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hden_pw, mul_sub (1 - star a * p), mul_one,
        mul_comm w, ← mul_assoc, mul_div_cancel₀ _ hden_ap]; ring
    have hnorm_eq := congrArg norm halg; simp only [norm_mul] at hnorm_eq
    have hm_lt : ‖Complex.mobiusInvolution p a‖ < 1 := Complex.norm_mobiusInvolution_lt_one hp1 ha1
    obtain ⟨hpw_ge, _⟩ := norm_one_sub_star_mul_bounds hp1.le hw_lt.le
    obtain ⟨_, hwm_le⟩ := norm_one_sub_star_mul_bounds (b := Complex.mobiusInvolution p a)
      (w := w) (r := r) hm_lt.le hw_lt.le
    rw [mul_comm] at hwm_le
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    calc ‖1 - star a * q‖ * (1 - r) ≤ ‖1 - star a * q‖ * ‖1 - star p * w‖ :=
          mul_le_mul_of_nonneg_left hpw_ge (norm_nonneg _)
      _ = ‖1 - star a * p‖ * ‖1 - w * star (Complex.mobiusInvolution p a)‖ := hnorm_eq
      _ ≤ (1 + r) * ‖1 - star a * p‖ := by nlinarith [norm_nonneg (1 - star a * p)]
  have hmob_up : ∀ {p q : ℂ}, p ∈ ball (0 : ℂ) 1 → q ∈ pseudoHyperbolicDisk p r →
      1 - ‖Complex.mobiusInvolution a q‖ ^ 2 ≤
        ((1 + r) / (1 - r)) ^ 3 * (1 - ‖Complex.mobiusInvolution a p‖ ^ 2) := fun {p q} hp hq ↦ by
    have hk_pq := hup hq.1 ⟨hp, by rw [TauCeti.pseudoHyperbolicExpr_comm]; exact hq.2⟩
    rw [div_mul_eq_mul_div] at hk_pq
    have hk1' : ((1 - r) / (1 + r)) * ‖1 - star a * p‖ ≤ ‖1 - star a * q‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      linarith [(le_div_iff₀ (show (0 : ℝ) < 1 - r by linarith)).mp hk_pq]
    have hap_pos : 0 < ‖1 - star a * p‖ :=
      norm_pos_iff.mpr (Complex.one_sub_star_mul_ne_zero ha1 (mem_ball_zero_iff.mp hp).le)
    have haq_pos : 0 < ‖1 - star a * q‖ :=
      norm_pos_iff.mpr (Complex.one_sub_star_mul_ne_zero ha1 (mem_ball_zero_iff.mp hq.1).le)
    have hsq : ((1 - r) / (1 + r)) ^ 2 * ‖1 - star a * p‖ ^ 2 ≤ ‖1 - star a * q‖ ^ 2 := by
      have h := mul_self_le_mul_self
        (mul_nonneg (div_nonneg (by linarith) (by linarith)) hap_pos.le) hk1'
      linarith [show (((1 - r) / (1 + r)) * ‖1 - star a * p‖) *
        (((1 - r) / (1 + r)) * ‖1 - star a * p‖) =
        ((1 - r) / (1 + r)) ^ 2 * ‖1 - star a * p‖ ^ 2 by ring, sq ‖1 - star a * q‖]
    obtain ⟨_, hr_hi, _, _⟩ := pseudoHyperbolicDisk_radial_bounds hp hr1 hq
    rw [one_sub_norm_mobiusInvolution_sq ha hq.1, one_sub_norm_mobiusInvolution_sq ha hp,
      mul_div_assoc', div_le_iff₀ (pow_pos haq_pos 2), div_mul_eq_mul_div]
    calc (1 - ‖a‖ ^ 2) * (1 - ‖q‖ ^ 2)
        ≤ (1 - ‖a‖ ^ 2) * (((1 + r) / (1 - r)) * (1 - ‖p‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hr_hi (one_sub_norm_sq_pos ha).le
      _ = ((1 + r) / (1 - r)) ^ 3 * ((1 - ‖a‖ ^ 2) * (1 - ‖p‖ ^ 2)) *
            (((1 - r) / (1 + r)) ^ 2 * ‖1 - star a * p‖ ^ 2) / ‖1 - star a * p‖ ^ 2 := by
          field_simp [hap_pos.ne', show 1 - r ≠ 0 by linarith, show 1 + r ≠ 0 by linarith]
      _ ≤ ((1 + r) / (1 - r)) ^ 3 * ((1 - ‖a‖ ^ 2) * (1 - ‖p‖ ^ 2)) * ‖1 - star a * q‖ ^ 2 /
            ‖1 - star a * p‖ ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq
            (mul_nonneg (pow_nonneg (div_nonneg (by linarith) (by linarith)) 3)
              (mul_nonneg (one_sub_norm_sq_pos ha).le (one_sub_norm_sq_pos hp).le))) (sq_nonneg _)
  have hbz : b ∈ pseudoHyperbolicDisk z r :=
    ⟨hb, by rw [TauCeti.pseudoHyperbolicExpr_comm]; exact hz.2⟩
  have hk_zb := hup hz.1 hbz; have hm_zb := hmob_up hz.1 hbz
  rw [div_mul_eq_mul_div] at hk_zb; rw [div_pow, div_mul_eq_mul_div] at hm_zb
  refine ⟨?_, hup hb hz, ?_, hmob_up hb hz⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    linarith [(le_div_iff₀ (show (0 : ℝ) < 1 - r by linarith)).mp hk_zb]
  · rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos (by linarith) 3)]
    linarith [(le_div_iff₀ (pow_pos (show (0 : ℝ) < 1 - r by linarith) 3)).mp hm_zb]
/-- Two-sided comparability of `diskArea (Δ(b, r))` with $r^2 (1 - \|b\|^2)^2$. -/
theorem diskArea_pseudoHyperbolicDisk_bounds {b : ℂ} {r : ℝ} (hb : b ∈ ball (0 : ℂ) 1) (hr0 : 0 ≤
    r) (hr1 : r < 1) : ENNReal.ofReal (r ^ 2 * (1 - ‖b‖ ^ 2) ^ 2 / (1 + r) ^ 4) ≤ Complex.diskArea
    (pseudoHyperbolicDisk b r) ∧ Complex.diskArea (pseudoHyperbolicDisk b r) ≤ ENNReal.ofReal (r ^
    2 * (1 - ‖b‖ ^ 2) ^ 2 / (1 - r) ^ 4) := by
  have hb1 : ‖b‖ < 1 := mem_ball_zero_iff.mp hb
  have hinj : InjOn (Complex.mobiusInvolution b) (ball (0 : ℂ) r) :=
    (isDiskAutomorphism_mobiusInvolution hb).injOn.mono (ball_subset_ball hr1.le)
  have hdiff : ∀ w ∈ ball (0 : ℂ) r, DifferentiableAt ℂ (Complex.mobiusInvolution b) w :=
    fun w hw ↦ (Complex.differentiableOn_mobiusInvolution hb1).differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball hr1.le hw))
  have harea : Complex.diskArea (pseudoHyperbolicDisk b r) =
      ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ w in ball (0 : ℂ) r, ‖deriv (Complex.mobiusInvolution b) w‖ₑ ^ 2 := by
    rw [Complex.diskArea_def, smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_ball,
      Set.inter_eq_left.mpr (pseudoHyperbolicDisk_subset_ball b r),
      ← image_mobiusInvolution_ball_eq_pseudoHyperbolicDisk hb hr1.le,
      TauCeti.volume_image_eq_lintegral_enorm_deriv_sq hdiff
        measurableSet_ball.nullMeasurableSet hinj]
  have hvol_ball : volume (ball (0 : ℂ) r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
    rw [Complex.volume_ball, ← ENNReal.ofReal_pow hr0 2, ← ENNReal.ofReal_coe_nnreal,
      NNReal.coe_real_pi, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]
  have hjac : ∀ w ∈ ball (0 : ℂ) r,
      ENNReal.ofReal ((1 - ‖b‖ ^ 2) ^ 2 / (1 + r) ^ 4) ≤
        ‖deriv (Complex.mobiusInvolution b) w‖ₑ ^ 2 ∧
      ‖deriv (Complex.mobiusInvolution b) w‖ₑ ^ 2 ≤
        ENNReal.ofReal ((1 - ‖b‖ ^ 2) ^ 2 / (1 - r) ^ 4) := fun w hw ↦ by
    have hw1 : w ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1.le hw
    have hden_pos : 0 < ‖1 - star b * w‖ :=
      norm_pos_iff.mpr (Complex.one_sub_star_mul_ne_zero hb1 (mem_ball_zero_iff.mp hw1).le)
    obtain ⟨hden_ge, hden_le⟩ := norm_one_sub_star_mul_bounds hb1.le (mem_ball_zero_iff.mp hw).le
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_deriv_mobiusInvolution hb hw1,
      div_pow, ← pow_mul, show 2 * 2 = 4 by rfl]
    exact ⟨ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (sq_nonneg _)
      (pow_pos hden_pos 4) (pow_le_pow_left₀ hden_pos.le hden_le 4)),
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (sq_nonneg _)
        (pow_pos (by linarith) 4) (pow_le_pow_left₀ (by linarith) hden_ge 4))⟩
  have hpi : ∀ c : ℝ, 0 ≤ c →
      ENNReal.ofReal Real.pi⁻¹ * (ENNReal.ofReal c * volume (ball (0 : ℂ) r)) =
        ENNReal.ofReal (r ^ 2 * c) := fun c hc ↦ by
    rw [hvol_ball, ← mul_assoc, mul_comm (ENNReal.ofReal Real.pi⁻¹), ← ENNReal.ofReal_mul hc,
      ← ENNReal.ofReal_mul (mul_nonneg hc (inv_nonneg.mpr Real.pi_pos.le))]
    exact congrArg ENNReal.ofReal (by field_simp [Real.pi_pos.ne'])
  rw [harea]; refine ⟨?_, ?_⟩
  · rw [mul_div_assoc, ← hpi _ (div_nonneg (sq_nonneg _) (by positivity))]
    exact mul_le_mul_right (setLIntegral_const (ball (0 : ℂ) r) _ ▸
      setLIntegral_mono' measurableSet_ball fun w hw ↦ (hjac w hw).1) _
  · rw [mul_div_assoc, ← hpi _ (div_nonneg (sq_nonneg _) (by positivity))]
    exact mul_le_mul_right (setLIntegral_const (ball (0 : ℂ) r) _ ▸
      setLIntegral_mono' measurableSet_ball fun w hw ↦ (hjac w hw).2) _
/-- A sequence $(z_n)$ in $\mathbb{D}$ is **separated** if $\inf_{m \ne n} \rho(z_m, z_n) > 0$. -/
def IsSeparatedSeq {ι : Type*} (z : ι → ℂ) : Prop :=
  (∀ n, z n ∈ ball (0 : ℂ) 1) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ m n, m ≠ n → δ ≤ TauCeti.pseudoHyperbolicExpr (z m) (z n)
theorem isSeparatedSeq_def {ι : Type*} (z : ι → ℂ) : IsSeparatedSeq z = ((∀ n, z n ∈ ball (0 : ℂ)
    1) ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ m n, m ≠ n → δ ≤ TauCeti.pseudoHyperbolicExpr (z m) (z n)) := rfl
@[simp, grind =] theorem isSeparatedSeq_iff {ι : Type*} {z : ι → ℂ} : IsSeparatedSeq z ↔ (∀ n, z n
    ∈ ball (0 : ℂ) 1) ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ m n, m ≠ n →
      δ ≤ TauCeti.pseudoHyperbolicExpr (z m) (z n) :=
    Iff.rfl
theorem isSeparatedSeq_of_isUniformlySeparatedSeq {ι : Type*} {z : ι → ℂ} (hz :
    Complex.IsUniformlySeparatedSeq z) : IsSeparatedSeq z := by
  rcases hz with ⟨hball, δ, hδ, hprod⟩; refine ⟨hball, δ, hδ, fun m n hmn ↦ ?_⟩
  obtain ⟨hm, hle⟩ := hprod n
  have hfac_le : (∏' j : {j : ι // j ≠ n}, TauCeti.pseudoHyperbolicExpr (z j.1) (z n)) ≤
      TauCeti.pseudoHyperbolicExpr (z m) (z n) := by
    refine le_of_tendsto hm.hasProd ?_
    filter_upwards [Filter.eventually_ge_atTop ({⟨m, hmn⟩} : Finset {j : ι // j ≠ n})] with s hs
    exact (Finset.prod_le_prod_of_subset_of_le_one₀ hs
      (fun _ _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
      (fun j _ _ ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hball j.1) (hball n)).le))
      |>.trans_eq (Finset.prod_singleton _ _)
  exact hle.trans hfac_le
/-- Interpolating sequence predicate for a function class $X$ on $\mathbb{D}$. -/
def IsInterpolatingFor (X : Set (ℂ → ℂ)) {ι : Type*} (z : ι → ℂ) : Prop :=
  (∀ n, z n ∈ ball (0 : ℂ) 1) ∧
    ∀ ζ : ι → ℂ, (∃ M ≥ 0, ∀ n, ‖ζ n‖ ≤ M) → ∃ f ∈ X, ∀ n, f (z n) = ζ n
theorem isInterpolatingFor_def (X : Set (ℂ → ℂ)) {ι : Type*} (z : ι → ℂ) : IsInterpolatingFor X z =
    ((∀ n, z n ∈ ball (0 : ℂ) 1) ∧ ∀ ζ : ι → ℂ, (∃ M ≥ 0, ∀ n, ‖ζ n‖ ≤ M) → ∃ f ∈ X, ∀ n, f (z n) =
    ζ n) := rfl
@[simp, grind =] theorem isInterpolatingFor_iff {X : Set (ℂ → ℂ)} {ι : Type*} {z : ι → ℂ} :
    IsInterpolatingFor X z ↔ (∀ n, z n ∈ ball (0 : ℂ) 1) ∧ ∀ ζ : ι → ℂ, (∃ M ≥ 0, ∀ n, ‖ζ n‖ ≤ M) →
    ∃ f ∈ X, ∀ n, f (z n) = ζ n := Iff.rfl
private lemma normalizedBlaschkeFactor_eq_diskBlaschkeFactor (a z : ℂ) :
    Complex.normalizedBlaschkeFactor a z = Complex.diskBlaschkeFactor a z := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [Complex.normalizedBlaschkeFactor_def, Complex.diskBlaschkeFactor_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h ha, ite_eq_right_iff.mpr fun h ↦ absurd h ha,
      Complex.star_def]; congr 1
    have hna : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
    rw [div_eq_div_iff hna ha, Complex.conj_mul', sq]
private lemma isDiskInnerFunction_of_isInnerElement {B : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : Complex.IsInnerElement B) {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_eq : ∀ z : ball (0 : ℂ) 1, f z.1 = B.1 z) : Complex.IsDiskInnerFunction f := by
  refine ⟨hf_diff, fun z hz ↦ ?_, ?_⟩
  · rw [hf_eq ⟨z, hz⟩]; exact (BoundedContinuousFunction.norm_coe_le_norm B.1 ⟨z, hz⟩).trans hB.1
  · let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have hmp : MeasurePreserving ((↑) : ℝ → UnitAddCircle)
        (volume.restrict (Set.Ioc 0 (0 + (1 : ℝ)))) (volume : Measure UnitAddCircle) :=
      AddCircle.measurePreserving_mk (1 : ℝ) 0
    have hqmp1 : MeasureTheory.QuasiMeasurePreserving ((↑) : ℝ → UnitAddCircle)
        (volume.restrict (Set.Ioc 0 1)) (volume : Measure UnitAddCircle) := by
      simpa only [zero_add] using hmp.quasiMeasurePreserving
    let scale : ℝ → ℝ := fun θ ↦ (2 * Real.pi)⁻¹ * θ
    have hscale : Measurable scale := measurable_const.mul measurable_id
    have hqmp2 : MeasureTheory.QuasiMeasurePreserving scale
        (volume.restrict (Set.Ioc 0 (2 * Real.pi))) (volume.restrict (Set.Ioc 0 1)) := by
      refine ⟨hscale.aemeasurable, Measure.AbsolutelyContinuous.mk fun E hE h0 ↦ ?_⟩
      rw [Measure.map_apply hscale hE, Measure.restrict_apply (hE.preimage hscale)]
      rw [Measure.restrict_apply hE] at h0
      have hpre : scale ⁻¹' E ∩ Set.Ioc 0 (2 * Real.pi) = scale ⁻¹' (E ∩ Set.Ioc 0 1) := by
        ext θ; simp only [scale, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
        exact ⟨fun ⟨h1, h0θ, h2π⟩ ↦ ⟨h1, mul_pos (inv_pos.mpr Real.two_pi_pos) h0θ,
          (inv_mul_le_iff₀ Real.two_pi_pos).mpr (by linarith)⟩,
          fun ⟨h1, h0θ, hle1⟩ ↦ ⟨h1, pos_of_mul_pos_right h0θ (inv_nonneg.mpr Real.two_pi_pos.le),
            by linarith [(inv_mul_le_iff₀ Real.two_pi_pos).mp hle1]⟩⟩
      rw [hpre]; dsimp only [scale]
      rw [Real.volume_preimage_mul_left (inv_ne_zero Real.two_pi_pos.ne'), h0, mul_zero]
    refine (hqmp1.comp hqmp2).ae hB.ae_tendsto_norm_radial_one |>.mono fun θ hθ ↦ hθ.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hcircle : (AddCircle.toCircle ((scale θ : ℝ) : UnitAddCircle) : ℂ) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
      congr 2; dsimp [scale]; field_simp [Real.two_pi_pos.ne']
    have hmem : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr.2
    dsimp only [Function.comp_apply] at hθ ⊢
    rw [hcircle, Complex.bcfZeroExtend_of_mem B.1 hmem, ← hf_eq ⟨_, hmem⟩]
theorem countable_of_isBlaschkeSeq {ι : Type*} {z : ι → ℂ} (hz : Complex.IsBlaschkeSeq z) :
    Countable ι := by
  have hsupp : Function.support (fun k : ι ↦ 1 - ‖z k‖) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun k ↦ sub_ne_zero.mpr (mem_ball_zero_iff.mp (hz.1 k)).ne'
  exact Set.countable_univ_iff.mp (hsupp ▸ hz.2.countable_support)
/-- Bridge from `Complex.blaschkeSeqMap` to `Complex.IsDiskBlaschkeProductWithZeros`. -/
theorem isDiskBlaschkeProductWithZeros_blaschkeSeqMap {ι : Type*} (u : Circle) {z : ι → ℂ} (hz :
    Complex.IsBlaschkeSeq z) : Complex.IsDiskBlaschkeProductWithZeros (Complex.blaschkeSeqMap u z)
    z := by
  have _ : Countable ι := countable_of_isBlaschkeSeq hz
  have hinner : Complex.IsInnerElement (Complex.blaschkeSeqHInfty u hz) :=
    (Complex.isBlaschkeElement_blaschkeSeqHInfty u hz).isInnerElement
  have hbd := Complex.isBoundedHolomorphicOn_blaschkeSeqMap u hz
  refine ⟨hz, isDiskInnerFunction_of_isInnerElement hinner hbd.differentiableOn
    (fun w ↦ (Complex.coe_blaschkeSeqHInfty_apply u hz w).symm),
    (u : ℂ), Circle.norm_coe u, fun w hw ↦ ?_⟩
  simp_rw [← normalizedBlaschkeFactor_eq_diskBlaschkeFactor]
  rw [Complex.blaschkeSeqMap_def, inv_mul_cancel_left₀ (Circle.coe_ne_zero u)]
  exact (Complex.multipliable_normalizedBlaschkeFactor hz hw).hasProd
theorem isDiskBlaschkeProductWithZeros_iff_exists_blaschkeSeqMap {B : ℂ → ℂ} {ι : Type*} {z : ι →
    ℂ} : Complex.IsDiskBlaschkeProductWithZeros B z ↔ DifferentiableOn ℂ B (ball (0 : ℂ) 1) ∧
    Complex.IsBlaschkeSeq z ∧ ∃ u : Circle, ∀ w ∈ ball (0 : ℂ) 1, B w = Complex.blaschkeSeqMap u z
    w := by
  constructor
  · rintro ⟨hz_cond, hB_in, c, hc, hprod⟩
    let u : Circle := ⟨c, mem_sphere_zero_iff_norm.mpr hc⟩
    refine ⟨hB_in.1, hz_cond, u, fun w hw ↦ ?_⟩
    have hp := hprod w hw; simp_rw [← normalizedBlaschkeFactor_eq_diskBlaschkeFactor] at hp
    have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (hc.symm ▸ one_ne_zero)
    rw [Complex.blaschkeSeqMap_def, show (u : ℂ) = c from rfl, hp.tprod_eq,
      mul_inv_cancel_left₀ hc0]
  · rintro ⟨hB_diff, hz, u, heq⟩
    rcases isDiskBlaschkeProductWithZeros_blaschkeSeqMap u hz with
      ⟨hz_cond, hmap_in, c, hc, hprod⟩
    refine ⟨hz_cond, ⟨hB_diff, fun w hw ↦ heq w hw ▸ hmap_in.norm_le_one hw,
      hmap_in.ae_tendsto_norm_one.mono fun θ hθ ↦ hθ.congr' ?_⟩, c, hc,
      fun w hw ↦ heq w hw ▸ hprod w hw⟩
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hmem : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr.2
    rw [heq _ hmem]
/-- Predicate stating that $B$ is an **interpolating Blaschke product with zero sequence** $z$. -/
def IsInterpolatingBlaschkeProductWithZeros (B : ℂ → ℂ) {ι : Type*} (z : ι → ℂ) : Prop :=
  Complex.IsDiskBlaschkeProductWithZeros B z ∧ Complex.IsUniformlySeparatedSeq z
theorem isInterpolatingBlaschkeProductWithZeros_def (B : ℂ → ℂ) {ι : Type*} (z : ι → ℂ) :
    IsInterpolatingBlaschkeProductWithZeros B z = (Complex.IsDiskBlaschkeProductWithZeros B z ∧
    Complex.IsUniformlySeparatedSeq z) := rfl
@[simp, grind =] theorem isInterpolatingBlaschkeProductWithZeros_iff {B : ℂ → ℂ} {ι : Type*} {z : ι
    → ℂ} : IsInterpolatingBlaschkeProductWithZeros B z ↔ Complex.IsDiskBlaschkeProductWithZeros B z
    ∧ Complex.IsUniformlySeparatedSeq z := Iff.rfl
/-- Predicate stating that $B : \mathbb{C} \to \mathbb{C}$ is an **interpolating Blaschke
product**. -/
def IsInterpolatingBlaschkeProduct (B : ℂ → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (z : ι → ℂ), IsInterpolatingBlaschkeProductWithZeros B z
theorem isInterpolatingBlaschkeProduct_def (B : ℂ → ℂ) : IsInterpolatingBlaschkeProduct B = (∃ (ι :
    Type) (_ : Countable ι) (z : ι → ℂ), IsInterpolatingBlaschkeProductWithZeros B z) := rfl
@[simp, grind =] theorem isInterpolatingBlaschkeProduct_iff {B : ℂ → ℂ} :
    IsInterpolatingBlaschkeProduct B ↔ ∃ (ι : Type) (_ : Countable ι) (z : ι → ℂ),
    IsInterpolatingBlaschkeProductWithZeros B z :=
  Iff.rfl
/-- Predicate stating that $B$ is a **Carleson–Newman Blaschke product** on $\mathbb{D}$. -/
def IsCarlesonNewmanBlaschkeProduct (B : ℂ → ℂ) : Prop :=
  ∃ (k : ℕ) (B_i : Fin k → ℂ → ℂ),
    (∀ i, IsInterpolatingBlaschkeProduct (B_i i)) ∧ ∀ z ∈ ball (0 : ℂ) 1, B z = ∏ i, B_i i z
theorem isCarlesonNewmanBlaschkeProduct_def (B : ℂ → ℂ) : IsCarlesonNewmanBlaschkeProduct B = (∃ (k
    : ℕ) (B_i : Fin k → ℂ → ℂ), (∀ i, IsInterpolatingBlaschkeProduct (B_i i)) ∧ ∀ z ∈ ball (0 : ℂ)
    1, B z = ∏ i, B_i i z) :=
  rfl
@[simp, grind =] theorem isCarlesonNewmanBlaschkeProduct_iff {B : ℂ → ℂ} :
    IsCarlesonNewmanBlaschkeProduct B ↔ ∃ (k : ℕ) (B_i : Fin k → ℂ → ℂ), (∀ i,
    IsInterpolatingBlaschkeProduct (B_i i)) ∧ ∀ z ∈ ball (0 : ℂ) 1, B z = ∏ i, B_i i z :=
  Iff.rfl
theorem IsInterpolatingBlaschkeProduct.isDiskInnerFunction {B : ℂ → ℂ} (hB :
    IsInterpolatingBlaschkeProduct B) : Complex.IsDiskInnerFunction B := by
  obtain ⟨_, _, _, hBz, _⟩ := hB; exact hBz.isDiskInnerFunction
theorem IsInterpolatingBlaschkeProduct.isCarlesonNewmanBlaschkeProduct {B : ℂ → ℂ} (hB :
    IsInterpolatingBlaschkeProduct B) : IsCarlesonNewmanBlaschkeProduct B :=
  ⟨1, fun _ ↦ B, fun _ ↦ hB, fun _ _ ↦ by simp⟩

end CarlesonAndBlaschke

/-! ### 4. Volterra, Multiplier, Cesàro Operators, and Second-Order ODEs -/

section OperatorsAndODEs

/-- Radial path-integral primitive $\int_0^z h(w)\,dw = \int_0^1 z\,h(t z)\,dt$ on $\mathbb{D}$. -/
def diskPrim (h : ℂ → ℂ) (z : ℂ) : ℂ := ∫ t in (0 : ℝ)..1, z * h ((t : ℂ) * z)
theorem diskPrim_def (h : ℂ → ℂ) (z : ℂ) : diskPrim h z = ∫ t in (0 : ℝ)..1, z * h ((t : ℂ) * z) :=
    rfl
@[simp, grind =] theorem diskPrim_zero (h : ℂ → ℂ) : diskPrim h 0 = 0 := by simp [diskPrim_def]
/-- Complex differentiability and exact derivative `(diskPrim h)'(z) = h(z)` on $\mathbb{D}$. -/
theorem hasDerivAt_diskPrim {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) {z : ℂ} (hz :
    z ∈ ball (0 : ℂ) 1) : HasDerivAt (diskPrim h) (h z) z := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz; set r : ℝ := (‖z‖ + 1) / 2
  have hzr : ‖z‖ < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hs_nhds : ball (0 : ℂ) r ∈ 𝓝 z := isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hzr)
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let F (w : ℂ) (t : ℝ) : ℂ := w * h ((t : ℂ) * w)
  let F' (w : ℂ) (t : ℝ) : ℂ := h ((t : ℂ) * w) + w * (deriv h ((t : ℂ) * w) * (t : ℂ))
  have hprod_ball (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) r) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (t : ℂ) * w ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt
      ((mem_closedBall_zero_iff.mp hw).trans_lt hr1)
  have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) := hh.analyticOnNhd isOpen_ball
  have hF'_cont : ContinuousOn (fun p : ℂ × ℝ ↦ F' p.1 p.2)
      (closedBall (0 : ℂ) r ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hm : Continuous (fun p : ℂ × ℝ ↦ (p.2 : ℂ) * p.1) :=
      (Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst
    have hmaps : MapsTo (fun p : ℂ × ℝ ↦ (p.2 : ℂ) * p.1)
        (closedBall (0 : ℂ) r ×ˢ Set.Icc (0 : ℝ) 1) (ball (0 : ℂ) 1) := fun p hp ↦
      hprod_ball p.1 hp.1 p.2 hp.2
    exact (hh.continuousOn.comp hm.continuousOn hmaps).add (continuous_fst.continuousOn.mul
      ((hh_an.deriv.continuousOn.comp hm.continuousOn hmaps).mul
        (Complex.continuous_ofReal.comp continuous_snd).continuousOn))
  obtain ⟨B, hB⟩ :=
    ((isCompact_closedBall (0 : ℂ) r).prod isCompact_Icc).exists_bound_of_continuousOn hF'_cont
  have hF_cont_w (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) : ContinuousOn (F w) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (hh.continuousOn.comp
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
      fun t ht ↦ hprod_ball w (ball_subset_closedBall hw) t ht)
  have hF'_cont_z : ContinuousOn (F' z) (Set.Icc (0 : ℝ) 1) :=
    hF'_cont.comp (Continuous.prodMk_right z).continuousOn
      fun t ht ↦ ⟨mem_closedBall_zero_iff.mpr hzr.le, ht⟩
  have hpar := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    (bound := fun _ ↦ B) hs_nhds
    (Filter.eventually_of_mem hs_nhds fun w hw ↦
      ((hF_cont_w w hw).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (((hF_cont_w z (mem_ball_zero_iff.mpr hzr)).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    ((hF'_cont_z.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht w hw ↦
      hB (w, t) ⟨ball_subset_closedBall hw, Ioc_subset_Icc_self ht⟩) (integrable_const B)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht w hw ↦ by
      have htw := hprod_ball w (ball_subset_closedBall hw) t (Ioc_subset_Icc_self ht)
      have hd1 : HasDerivAt (fun u : ℂ ↦ h ((t : ℂ) * u)) (deriv h ((t : ℂ) * w) * (t : ℂ)) w := by
        change HasDerivAt (h ∘ fun u : ℂ ↦ (t : ℂ) * u) _ w
        exact ((hh.differentiableAt (isOpen_ball.mem_nhds htw)).hasDerivAt.comp w
          ((hasDerivAt_id w).const_mul (t : ℂ))).congr_deriv (by ring)
      exact ((hasDerivAt_id w).fun_mul hd1).congr_deriv (by dsimp [F']; ring))).2
  have heq_fun : (fun w ↦ ∫ t, F w t ∂μ) = diskPrim h := funext fun w ↦ by
    rw [diskPrim_def, intervalIntegral.integral_of_le zero_le_one]
  have hftc : (∫ t, F' z t ∂μ) = h z := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ (t : ℂ) * h ((t : ℂ) * z))
        (fun t ht ↦ by
          rw [uIcc_of_le zero_le_one] at ht
          have htz := hprod_ball z (mem_closedBall_zero_iff.mpr hzr.le) t ht
          have hd_h : HasDerivAt (fun s : ℂ ↦ h (s * z)) (deriv h ((t : ℂ) * z) * z) (t : ℂ) := by
            change HasDerivAt (h ∘ fun s : ℂ ↦ s * z) _ (t : ℂ)
            exact (hh.differentiableAt (isOpen_ball.mem_nhds htz)).hasDerivAt.comp (t : ℂ)
              (((hasDerivAt_id (t : ℂ)).mul_const z).congr_deriv (one_mul z))
          exact (((hasDerivAt_id (t : ℂ)).fun_mul hd_h).congr_deriv
            (by dsimp [F']; ring)).comp_ofReal)
        (hF'_cont_z.intervalIntegrable_of_Icc zero_le_one)]; simp
  rwa [heq_fun, hftc] at hpar
theorem differentiableOn_diskPrim {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (diskPrim h) (ball (0 : ℂ) 1) :=
  fun _ hz ↦ (hasDerivAt_diskPrim hh hz).differentiableAt.differentiableWithinAt
theorem deriv_diskPrim {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈
    ball (0 : ℂ) 1) : deriv (diskPrim h) z = h z :=
  (hasDerivAt_diskPrim hh hz).deriv
/-- Volterra-type integral operator $J_g f(z) = \int_0^z f(w) g'(w)\,dw$. -/
def volterraJ (g f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, z * (f ((t : ℂ) * z) * deriv g ((t : ℂ) * z))
theorem volterraJ_def (g f : ℂ → ℂ) (z : ℂ) : volterraJ g f z = ∫ t in (0 : ℝ)..1, z * (f ((t : ℂ)
    * z) * deriv g ((t : ℂ) * z)) := rfl
@[simp, grind =] theorem volterraJ_zero (g f : ℂ → ℂ) : volterraJ g f 0 = 0 := by simp [volterraJ]
/-- Companion Volterra-type integral operator $I_g f(z) = \int_0^z f'(w) g(w)\,dw$. -/
def volterraI (g f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, z * (deriv f ((t : ℂ) * z) * g ((t : ℂ) * z))
theorem volterraI_def (g f : ℂ → ℂ) (z : ℂ) : volterraI g f z = ∫ t in (0 : ℝ)..1, z * (deriv f ((t
    : ℂ) * z) * g ((t : ℂ) * z)) := rfl
@[simp, grind =] theorem volterraI_zero (g f : ℂ → ℂ) : volterraI g f 0 = 0 := by simp [volterraI]
/-- Pointwise multiplication operator $M_g f(z) = g(z) f(z)$. -/
def multOp (g f : ℂ → ℂ) (z : ℂ) : ℂ := g z * f z
theorem multOp_def (g f : ℂ → ℂ) (z : ℂ) : multOp g f z = g z * f z := rfl
@[simp, grind =] theorem multOp_apply (g f : ℂ → ℂ) (z : ℂ) : multOp g f z = g z * f z := rfl
theorem differentiableOn_volterraJ {g f : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hf :
    DifferentiableOn ℂ f (ball (0 : ℂ) 1)) : DifferentiableOn ℂ (volterraJ g f) (ball (0 : ℂ) 1) :=
  differentiableOn_diskPrim (hf.mul (hg.analyticOnNhd isOpen_ball).deriv.differentiableOn)
theorem deriv_volterraJ {g f : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hf :
    DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : deriv (volterraJ g
    f) z = f z * deriv g z :=
  deriv_diskPrim (hf.mul (hg.analyticOnNhd isOpen_ball).deriv.differentiableOn) hz
theorem differentiableOn_volterraI {g f : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hf :
    DifferentiableOn ℂ f (ball (0 : ℂ) 1)) : DifferentiableOn ℂ (volterraI g f) (ball (0 : ℂ) 1) :=
  differentiableOn_diskPrim ((hf.analyticOnNhd isOpen_ball).deriv.differentiableOn.mul hg)
theorem deriv_volterraI {g f : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hf :
    DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : deriv (volterraI g
    f) z = deriv f z * g z :=
  deriv_diskPrim ((hf.analyticOnNhd isOpen_ball).deriv.differentiableOn.mul hg) hz
/-- Integration-by-parts identity $M_g f(z) = f(0) g(0) + J_g f(z) + I_g f(z)$ on $\mathbb{D}$. -/
theorem multOp_eq_add_volterra {g f : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hf :
    DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : multOp g f z = f 0 *
    g 0 + volterraJ g f z + volterraI g f z := by
  let D (w : ℂ) : ℂ := multOp g f w - (f 0 * g 0 + volterraJ g f w + volterraI g f w)
  have hD_diff : DifferentiableOn ℂ D (ball (0 : ℂ) 1) := (hg.mul hf).sub
    (((differentiableOn_const _).add (differentiableOn_volterraJ hg hf)).add
      (differentiableOn_volterraI hg hf))
  have hD_deriv (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : deriv D w = 0 := by
    have hdJ :=
      hasDerivAt_diskPrim (hf.mul (hg.analyticOnNhd isOpen_ball).deriv.differentiableOn) hw
    have hdI :=
      hasDerivAt_diskPrim ((hf.analyticOnNhd isOpen_ball).deriv.differentiableOn.mul hg) hw
    exact ((((hg.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.fun_mul
      (hf.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt).sub
      (((hasDerivAt_const w (f 0 * g 0)).add hdJ).add hdI)).deriv).trans
      (by simp only [Pi.mul_apply]; ring)
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    hD_diff hD_deriv hz (mem_ball_self zero_lt_one)
  exact sub_eq_zero.mp (hconst.trans (by simp [D, mul_comm]))
theorem volterraJ_const_one {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {z : ℂ} (hz :
    z ∈ ball (0 : ℂ) 1) : volterraJ g (fun _ ↦ 1) z = g z - g 0 := by
  have h := multOp_eq_add_volterra hg (differentiableOn_const 1) hz
  rw [multOp_def, mul_one, one_mul, show volterraI g (fun _ ↦ 1) z = 0 by simp [volterraI],
    add_zero] at h; linear_combination -h
/-- Boundedness of a linear operator $T$ from $H^\infty(\mathbb{D})$ into $F(p, p-2, s)$. -/
def IsBoundedHInftyToFSpace (p s : ℝ) (T : (ℂ → ℂ) → (ℂ → ℂ)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ → ℂ, MemDiskHInfty f →
    MemFSpace p s (T f) ∧ ‖T f 0‖ + fSpaceSeminorm p s (T f) ≤ C * diskHInftyNorm f
theorem isBoundedHInftyToFSpace_def (p s : ℝ) (T : (ℂ → ℂ) → (ℂ → ℂ)) : IsBoundedHInftyToFSpace p s
    T = (∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ → ℂ, MemDiskHInfty f → MemFSpace p s (T f) ∧ ‖T f 0‖ +
    fSpaceSeminorm p s (T f) ≤ C * diskHInftyNorm f) := rfl
@[simp, grind =] theorem isBoundedHInftyToFSpace_iff {p s : ℝ} {T : (ℂ → ℂ) → (ℂ → ℂ)} :
    IsBoundedHInftyToFSpace p s T ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ → ℂ, MemDiskHInfty f → MemFSpace p s
    (T f) ∧ ‖T f 0‖ + fSpaceSeminorm p s (T f) ≤ C * diskHInftyNorm f := Iff.rfl
/-- Modified Cesàro operator $\widetilde{\mathcal{C}} f(z) = \int_0^z \frac{f(w)}{1 - w}\,dw$. -/
def modifiedCesaroOp (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, z * (f ((t : ℂ) * z) / (1 - (t : ℂ) * z))
theorem modifiedCesaroOp_def (f : ℂ → ℂ) (z : ℂ) : modifiedCesaroOp f z = ∫ t in (0 : ℝ)..1, z * (f
    ((t : ℂ) * z) / (1 - (t : ℂ) * z)) := rfl
@[simp, grind =] theorem modifiedCesaroOp_zero (f : ℂ → ℂ) : modifiedCesaroOp f 0 = 0 := by
  simp [modifiedCesaroOp]
/-- Cesàro operator $\mathcal{C} f(z) = \int_0^1 \frac{f(t z)}{1 - t z}\,dt$. -/
def cesaroOp (f : ℂ → ℂ) (z : ℂ) : ℂ := ∫ t in (0 : ℝ)..1, f ((t : ℂ) * z) / (1 - (t : ℂ) * z)
theorem cesaroOp_def (f : ℂ → ℂ) (z : ℂ) : cesaroOp f z = ∫ t in (0 : ℝ)..1, f ((t : ℂ) * z) / (1 -
    (t : ℂ) * z) := rfl
theorem mul_cesaroOp_eq_modifiedCesaroOp (f : ℂ → ℂ) (z : ℂ) : z * cesaroOp f z = modifiedCesaroOp
    f z := (intervalIntegral.integral_const_mul z _).symm
@[simp, grind =] theorem cesaroOp_zero (f : ℂ → ℂ) : cesaroOp f 0 = f 0 := by simp [cesaroOp_def]
private lemma differentiableOn_div_one_sub {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    : DifferentiableOn ℂ (fun w ↦ f w / (1 - w)) (ball (0 : ℂ) 1) :=
  hf.div ((differentiableOn_const 1).sub differentiableOn_id) fun z hz h0 ↦ by
    have hz1 := mem_ball_zero_iff.mp hz; have hz_eq : z = 1 := (sub_eq_zero.mp h0).symm
    rw [hz_eq, norm_one] at hz1; exact lt_irrefl 1 hz1
theorem differentiableOn_modifiedCesaroOp {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    : DifferentiableOn ℂ (modifiedCesaroOp f) (ball (0 : ℂ) 1) :=
  differentiableOn_diskPrim (differentiableOn_div_one_sub hf)
theorem deriv_modifiedCesaroOp {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {z : ℂ} (hz
    : z ∈ ball (0 : ℂ) 1) : deriv (modifiedCesaroOp f) z = f z / (1 - z) :=
  deriv_diskPrim (differentiableOn_div_one_sub hf) hz
/-- Holomorphicity of the Cesàro operator $\mathcal{C} f$ on $\mathbb{D}$. -/
theorem differentiableOn_cesaroOp {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (cesaroOp f) (ball (0 : ℂ) 1) := by
  have hd : DifferentiableOn ℂ (dslope (modifiedCesaroOp f) 0) (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr
      (differentiableOn_modifiedCesaroOp hf)
  refine hd.congr fun z _ ↦ ?_
  by_cases hz0 : z = 0
  · subst hz0
    rw [dslope_same, deriv_modifiedCesaroOp hf (mem_ball_self zero_lt_one), sub_zero, div_one,
      cesaroOp_zero]
  · rw [dslope_of_ne _ hz0, slope, vsub_eq_sub, sub_zero, modifiedCesaroOp_zero, sub_zero,
      ← mul_cesaroOp_eq_modifiedCesaroOp, smul_eq_mul, inv_mul_cancel_left₀ hz0]
/-- Identification $\widetilde{\mathcal{C}} f(z) = J_g f(z)$ on $\mathbb{D}$ for
$g(z) = -\log(1 - z)$. -/
theorem modifiedCesaroOp_eq_volterraJ_negLog (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    modifiedCesaroOp f z = volterraJ (fun w ↦ -Complex.log (1 - w)) f z := by
  rw [modifiedCesaroOp_def, volterraJ_def]; refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hmem : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)
  have hslit : 1 - (t : ℂ) * z ∈ slitPlane := Or.inl (by
    simp only [sub_re, one_re]
    linarith [mem_ball_zero_iff.mp hmem, Complex.re_le_norm ((t : ℂ) * z)])
  have hder : deriv (fun w : ℂ ↦ -Complex.log (1 - w)) ((t : ℂ) * z) = (1 - (t : ℂ) * z)⁻¹ := by
    simpa [Function.comp_def] using ((Complex.hasDerivAt_log hslit).comp ((t : ℂ) * z)
      ((hasDerivAt_id ((t : ℂ) * z)).const_sub 1)).fun_neg.deriv
  rw [hder, div_eq_mul_inv]
/-- Predicate stating that $f$ is a holomorphic solution of $f'' + A f = 0$ on $\mathbb{D}$. -/
def IsSecondOrderODESolution (A f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ DifferentiableOn ℂ (deriv f) (ball (0 : ℂ) 1) ∧
    ∀ z ∈ ball (0 : ℂ) 1, deriv (deriv f) z + A z * f z = 0
theorem isSecondOrderODESolution_def (A f : ℂ → ℂ) : IsSecondOrderODESolution A f =
    (DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ DifferentiableOn ℂ (deriv f) (ball (0 : ℂ) 1) ∧ ∀ z ∈
    ball (0 : ℂ) 1, deriv (deriv f) z + A z * f z = 0) := rfl
@[simp, grind =] theorem isSecondOrderODESolution_iff {A f : ℂ → ℂ} : IsSecondOrderODESolution A f
    ↔ DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ DifferentiableOn ℂ (deriv f) (ball (0 : ℂ) 1) ∧ ∀ z ∈
    ball (0 : ℂ) 1, deriv (deriv f) z + A z * f z = 0 := Iff.rfl
theorem isSecondOrderODESolution_iff_of_differentiableOn {A f : ℂ → ℂ} : IsSecondOrderODESolution A
    f ↔ DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, deriv (deriv f) z + A z * f z
    = 0 := ⟨fun h ↦ ⟨h.1, h.2.2⟩,
  fun ⟨hf, heq⟩ ↦ ⟨hf, (hf.analyticOnNhd isOpen_ball).deriv.differentiableOn, heq⟩⟩
/-- Simple zero sequence predicate for a non-zero holomorphic function $f$ on $\mathbb{D}$. -/
def HasZeroSequenceOnDisk (f : ℂ → ℂ) {ι : Type*} (z : ι → ℂ) : Prop :=
  (∀ n, z n ∈ ball (0 : ℂ) 1) ∧ Function.Injective z ∧ (∃ w ∈ ball (0 : ℂ) 1, f w ≠ 0) ∧
    (∀ w ∈ ball (0 : ℂ) 1, f w = 0 ↔ ∃ n, w = z n) ∧ (∀ n, deriv f (z n) ≠ 0)
theorem hasZeroSequenceOnDisk_def (f : ℂ → ℂ) {ι : Type*} (z : ι → ℂ) : HasZeroSequenceOnDisk f z =
    ((∀ n, z n ∈ ball (0 : ℂ) 1) ∧ Function.Injective z ∧ (∃ w ∈ ball (0 : ℂ) 1, f w ≠ 0) ∧ (∀ w ∈
    ball (0 : ℂ) 1, f w = 0 ↔ ∃ n, w = z n) ∧ (∀ n, deriv f (z n) ≠ 0)) := rfl
@[simp, grind =] theorem hasZeroSequenceOnDisk_iff {f : ℂ → ℂ} {ι : Type*} {z : ι → ℂ} :
    HasZeroSequenceOnDisk f z ↔ (∀ n, z n ∈ ball (0 : ℂ) 1) ∧ Function.Injective z ∧ (∃ w ∈ ball (0
    : ℂ) 1, f w ≠ 0) ∧ (∀ w ∈ ball (0 : ℂ) 1, f w = 0 ↔ ∃ n, w = z n) ∧ (∀ n, deriv f (z n) ≠ 0) :=
    Iff.rfl
/-- Multiplier space $M(X) = \{f \in X : \forall g \in X,\, f g \in X\}$ of a class $X$. -/
def multiplierSpace (X : Set (ℂ → ℂ)) : Set (ℂ → ℂ) := {f ∈ X | ∀ g ∈ X, (fun z ↦ f z * g z) ∈ X}
theorem multiplierSpace_def (X : Set (ℂ → ℂ)) : multiplierSpace X = {f ∈ X | ∀ g ∈ X, (fun z ↦ f z
    * g z) ∈ X} := rfl
@[simp, grind =] theorem mem_multiplierSpace_iff {X : Set (ℂ → ℂ)} {f : ℂ → ℂ} : f ∈
    multiplierSpace X ↔ f ∈ X ∧ ∀ g ∈ X, (fun z ↦ f z * g z) ∈ X := Iff.rfl

end OperatorsAndODEs

end Papers.arxiv_2208_03706
