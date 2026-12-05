module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Patel, Deep Ray, Michael R. A.
   Abdelmalik, Thomas J. R. Hughes, Assad A. Oberai, "Variationally Mimetic Operator Networks",
   arXiv:2209.12871, https://arxiv.org/abs/2209.12871. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Variational Discretization of Elliptic PDEs

Formalization of Section 2 of Patel, Ray, Abdelmalik, Hughes, and Oberai,
*Variationally Mimetic Operator Networks* (`arXiv:2209.12871`): weak elliptic variational problems
on `EuclideanSpace ℝ (Fin d)`, `L²` inner products and norms, `L^∞`-to-pointwise continuity
bridges, Galerkin stiffness and mass matrices, `L²` data projectors, and the discrete Galerkin
solution operator.

## Main declarations

* `l2Inner`, `bdryInner`, `l2DomainNorm`, `l2BdryNorm`, `integrableOn_mul_of_memLp_two`,
  `memLp_two_of_continuousOn_compact`, and `memLp_top_of_continuousOn_compact`.
* `IsRelOpenPosMeasure`, `abs_le_of_eLpNorm_top_le_open`, `abs_le_of_eLpNorm_top_le_closure`, and
  `abs_le_of_eLpNorm_top_le_bdry`.
* `MemH1ZeroDirichlet`, `h1ZeroDirichletSubmodule`, and `IsWeakEllipticSolution`.
* `basisComb`, `discreteSpace`, `stiffnessMatrix`, `massMatrix`, `bdryMassMatrix`,
  `posDef_massMatrix`, `isUnit_massMatrix`, `IsInvertibleStiffness`,
  `stiffnessMatrix_mulVec_eq_iff_discreteSpace`, `discreteBulkCoeff`, `discreteBdryCoeff`,
  `discreteSolCoeffs`, `discreteSolFromCoeffs`, and `galerkinDiscreteSol`.
* `l2LoadVec`, `l2ProjCoeffs`, `l2ProjFun`, `bdrySubMassMatrix`, `posDef_bdrySubMassMatrix`,
  `isUnit_bdrySubMassMatrix`, `bdryProjCoeffs`, `bdryProjFun`, and `galerkinDataProjector`.

## Source correspondence

* Section 2 (Eqs. (2.1)–(2.3)):
  `MemH1ZeroDirichlet`, `h1ZeroDirichletSubmodule`, `IsWeakEllipticSolution`.
* Section 2.1 (Eqs. (2.4)–(2.9), Assumption 2.1, Remark 2.1): `basisComb`, `discreteSpace`,
  `stiffnessMatrix`, `massMatrix`, `bdryMassMatrix`, `posDef_massMatrix`, `isUnit_massMatrix`,
  `stiffnessMatrix_mulVec_eq_iff_discreteSpace`, `IsInvertibleStiffness`, `discreteBulkCoeff`,
  `discreteBdryCoeff`, `discreteSolCoeffs`, `discreteSolFromCoeffs`, `l2LoadVec`, `l2ProjCoeffs`,
  `l2ProjFun`, `bdrySubMassMatrix`, `posDef_bdrySubMassMatrix`, `isUnit_bdrySubMassMatrix`,
  `bdryProjCoeffs`, `bdryProjFun`, `galerkinDataProjector`, `galerkinDiscreteSol`.
-/

public section
noncomputable section
namespace Papers.arxiv_2209_12871

open MeasureTheory TopologicalSpace Matrix
open scoped BigOperators ENNReal Topology

local notation "Euc " n:max => EuclideanSpace ℝ (Fin n)

/-! ### Bulk and boundary `L²` inner products and norms -/

section InnerAndNorm
variable {d : ℕ} (Ω Γη : Set (Euc d)) (μη : Measure (Euc d)) (c : ℝ) (f g v w : Euc d → ℝ)

/-- Boundary `L²(Γ_η, μ_η)` inner product `∫ x in Γ_η, v x * w x ∂μ_η`. -/
def bdryInner (v w : Euc d → ℝ) : ℝ := ∫ x in Γη, v x * w x ∂μη
theorem bdryInner_def : bdryInner Γη μη v w = ∫ x in Γη, v x * w x ∂μη := by rfl
@[simp, grind =] theorem bdryInner_zero_left : bdryInner Γη μη 0 w = 0 := by simp [bdryInner]
@[simp, grind =] theorem bdryInner_zero_right : bdryInner Γη μη v 0 = 0 := by simp [bdryInner]
/-- Symmetry of the boundary inner product `bdryInner`. -/
theorem bdryInner_comm : bdryInner Γη μη v w = bdryInner Γη μη w v := by
  simp_rw [bdryInner, mul_comm]
/-- Left scalar homogeneity of `bdryInner`. -/
theorem bdryInner_smul_left : bdryInner Γη μη (c • v) w = c * bdryInner Γη μη v w := by
  simp_rw [bdryInner, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
/-- Right scalar homogeneity of `bdryInner`. -/
theorem bdryInner_smul_right : bdryInner Γη μη v (c • w) = c * bdryInner Γη μη v w := by
  rw [bdryInner_comm, bdryInner_smul_left, bdryInner_comm]

/-- Bulk `L²(Ω)` inner product `∫ x in Ω, v x * w x` with respect to Lebesgue measure. -/
def l2Inner (v w : Euc d → ℝ) : ℝ := ∫ x in Ω, v x * w x
theorem l2Inner_def : l2Inner Ω v w = ∫ x in Ω, v x * w x := by rfl
@[simp, grind =] theorem l2Inner_zero_left : l2Inner Ω 0 w = 0 := bdryInner_zero_left Ω volume w
@[simp, grind =] theorem l2Inner_zero_right : l2Inner Ω v 0 = 0 := bdryInner_zero_right Ω volume v
/-- Symmetry of the bulk `L²(Ω)` inner product `l2Inner`. -/
theorem l2Inner_comm : l2Inner Ω v w = l2Inner Ω w v := bdryInner_comm Ω volume v w
/-- Left scalar homogeneity of `l2Inner`. -/
theorem l2Inner_smul_left : l2Inner Ω (c • v) w = c * l2Inner Ω v w :=
  bdryInner_smul_left Ω volume c v w
/-- Right scalar homogeneity of `l2Inner`. -/
theorem l2Inner_smul_right : l2Inner Ω v (c • w) = c * l2Inner Ω v w :=
  bdryInner_smul_right Ω volume c v w

/-- Real-valued boundary `L²(Γ_η, μ_η)` norm `(eLpNorm g 2 (μ_η.restrict Γ_η)).toReal`. -/
def l2BdryNorm (g : Euc d → ℝ) : ℝ := (eLpNorm g 2 (μη.restrict Γη)).toReal
theorem l2BdryNorm_def : l2BdryNorm Γη μη g = (eLpNorm g 2 (μη.restrict Γη)).toReal := by rfl
@[simp, grind =] theorem l2BdryNorm_zero : l2BdryNorm Γη μη 0 = 0 := by simp [l2BdryNorm]
@[simp] theorem l2BdryNorm_neg : l2BdryNorm Γη μη (-g) = l2BdryNorm Γη μη g := by simp [l2BdryNorm]
/-- Nonnegativity of `l2BdryNorm`. -/
theorem l2BdryNorm_nonneg : 0 ≤ l2BdryNorm Γη μη g := ENNReal.toReal_nonneg
/-- Symmetry of `l2BdryNorm` in differences. -/
theorem l2BdryNorm_sub_comm : l2BdryNorm Γη μη (f - g) = l2BdryNorm Γη μη (g - f) := by
  rw [l2BdryNorm, l2BdryNorm, eLpNorm_sub_comm]
/-- Scalar homogeneity of `l2BdryNorm`. -/
theorem l2BdryNorm_smul : l2BdryNorm Γη μη (c • g) = |c| * l2BdryNorm Γη μη g := by
  rw [l2BdryNorm, l2BdryNorm, toReal_eLpNorm, toReal_eLpNorm, lpNorm_const_smul,
    coe_nnNorm, Real.norm_eq_abs]

/-- Real-valued bulk `L²(Ω)` norm `(eLpNorm g 2 (volume.restrict Ω)).toReal`. -/
def l2DomainNorm (g : Euc d → ℝ) : ℝ := (eLpNorm g 2 (volume.restrict Ω)).toReal
theorem l2DomainNorm_def : l2DomainNorm Ω g = (eLpNorm g 2 (volume.restrict Ω)).toReal := by rfl
@[simp, grind =] theorem l2DomainNorm_zero : l2DomainNorm Ω 0 = 0 := l2BdryNorm_zero Ω volume
@[simp] theorem l2DomainNorm_neg : l2DomainNorm Ω (-g) = l2DomainNorm Ω g :=
  l2BdryNorm_neg Ω volume g
/-- Nonnegativity of `l2DomainNorm`. -/
theorem l2DomainNorm_nonneg : 0 ≤ l2DomainNorm Ω g := l2BdryNorm_nonneg Ω volume g
/-- Symmetry of `l2DomainNorm` in differences. -/
theorem l2DomainNorm_sub_comm : l2DomainNorm Ω (f - g) = l2DomainNorm Ω (g - f) :=
  l2BdryNorm_sub_comm Ω volume f g
/-- Scalar homogeneity of `l2DomainNorm`. -/
theorem l2DomainNorm_smul : l2DomainNorm Ω (c • g) = |c| * l2DomainNorm Ω g :=
  l2BdryNorm_smul Ω volume c g
end InnerAndNorm

section InnerAndNormMemLp
variable {d : ℕ} {Ω Γη : Set (Euc d)} {μη : Measure (Euc d)}
  {f g h v w v₁ v₂ w₁ w₂ η θ : Euc d → ℝ} {C : ℝ} {x : Euc d}

/-- Left additivity of `bdryInner` under `IntegrableOn` hypotheses. -/
theorem bdryInner_add_left (hv₁ : IntegrableOn (fun x ↦ v₁ x * w x) Γη μη)
    (hv₂ : IntegrableOn (fun x ↦ v₂ x * w x) Γη μη) :
    bdryInner Γη μη (v₁ + v₂) w = bdryInner Γη μη v₁ w + bdryInner Γη μη v₂ w := by
  simp_rw [bdryInner, Pi.add_apply, add_mul]; exact integral_add hv₁ hv₂
/-- Right additivity of `bdryInner` under `IntegrableOn` hypotheses. -/
theorem bdryInner_add_right (hw₁ : IntegrableOn (fun x ↦ v x * w₁ x) Γη μη)
    (hw₂ : IntegrableOn (fun x ↦ v x * w₂ x) Γη μη) :
    bdryInner Γη μη v (w₁ + w₂) = bdryInner Γη μη v w₁ + bdryInner Γη μη v w₂ := by
  simp_rw [bdryInner, Pi.add_apply, mul_add]; exact integral_add hw₁ hw₂
/-- Left additivity of `l2Inner` under `IntegrableOn` hypotheses. -/
theorem l2Inner_add_left (hv₁ : IntegrableOn (fun x ↦ v₁ x * w x) Ω volume)
    (hv₂ : IntegrableOn (fun x ↦ v₂ x * w x) Ω volume) :
    l2Inner Ω (v₁ + v₂) w = l2Inner Ω v₁ w + l2Inner Ω v₂ w := bdryInner_add_left hv₁ hv₂
/-- Right additivity of `l2Inner` under `IntegrableOn` hypotheses. -/
theorem l2Inner_add_right (hw₁ : IntegrableOn (fun x ↦ v x * w₁ x) Ω volume)
    (hw₂ : IntegrableOn (fun x ↦ v x * w₂ x) Ω volume) :
    l2Inner Ω v (w₁ + w₂) = l2Inner Ω v w₁ + l2Inner Ω v w₂ := bdryInner_add_right hw₁ hw₂
/-- Product of two `L²` functions on a restricted measure space is integrable on the set. -/
theorem integrableOn_mul_of_memLp_two (hv : MemLp v 2 (μη.restrict Γη))
    (hw : MemLp w 2 (μη.restrict Γη)) : IntegrableOn (fun x ↦ v x * w x) Γη μη :=
  hv.integrable_mul hw

/-- Triangle inequality for `l2BdryNorm` on `L²` functions. -/
theorem l2BdryNorm_add_le (hf : MemLp f 2 (μη.restrict Γη)) (hg : MemLp g 2 (μη.restrict Γη)) :
    l2BdryNorm Γη μη (f + g) ≤ l2BdryNorm Γη μη f + l2BdryNorm Γη μη g := by
  rw [l2BdryNorm, l2BdryNorm, l2BdryNorm, ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (by norm_num))
/-- Intermediate-point triangle inequality for `l2BdryNorm` from `L²` differences. -/
theorem l2BdryNorm_sub_le (hfg : MemLp (f - g) 2 (μη.restrict Γη))
    (hgh : MemLp (g - h) 2 (μη.restrict Γη)) :
    l2BdryNorm Γη μη (f - h) ≤ l2BdryNorm Γη μη (f - g) + l2BdryNorm Γη μη (g - h) := by
  rw [(sub_add_sub_cancel f g h).symm]; exact l2BdryNorm_add_le hfg hgh
/-- Intermediate-point triangle inequality for `l2BdryNorm` from `L²` functions. -/
theorem l2BdryNorm_sub_le_of_memLp (hf : MemLp f 2 (μη.restrict Γη))
    (hg : MemLp g 2 (μη.restrict Γη)) (hh : MemLp h 2 (μη.restrict Γη)) :
    l2BdryNorm Γη μη (f - h) ≤ l2BdryNorm Γη μη (f - g) + l2BdryNorm Γη μη (g - h) :=
  l2BdryNorm_sub_le (hf.sub hg) (hg.sub hh)
/-- For `g ∈ L²(Γ_η, μ_η)`, the squared `L²` norm equals `∫ x in Γ_η, (g x) ^ 2 ∂μ_η`. -/
theorem sq_l2BdryNorm_eq_integral (hg : MemLp g 2 (μη.restrict Γη)) :
    (l2BdryNorm Γη μη g) ^ 2 = ∫ x in Γη, (g x) ^ 2 ∂μη := by
  rw [l2BdryNorm, ← Lp.norm_toLp g hg, MemLp.norm_toLp_sq hg]; simp_rw [Real.norm_eq_abs, sq_abs]
/-- For `g ∈ L²(Γ_η, μ_η)`, `l2BdryNorm` equals `Real.sqrt (∫ x in Γ_η, (g x) ^ 2 ∂μ_η)`. -/
theorem l2BdryNorm_eq_sqrt_integral (hg : MemLp g 2 (μη.restrict Γη)) :
    l2BdryNorm Γη μη g = Real.sqrt (∫ x in Γη, (g x) ^ 2 ∂μη) := by
  rw [← sq_l2BdryNorm_eq_integral hg, Real.sqrt_sq (l2BdryNorm_nonneg Γη μη g)]

/-- Triangle inequality for `l2DomainNorm` on `L²(Ω)` functions. -/
theorem l2DomainNorm_add_le (hf : MemLp f 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω)) :
    l2DomainNorm Ω (f + g) ≤ l2DomainNorm Ω f + l2DomainNorm Ω g := l2BdryNorm_add_le hf hg
/-- Intermediate-point triangle inequality for `l2DomainNorm` from `L²(Ω)` differences. -/
theorem l2DomainNorm_sub_le (hfg : MemLp (f - g) 2 (volume.restrict Ω))
    (hgh : MemLp (g - h) 2 (volume.restrict Ω)) :
    l2DomainNorm Ω (f - h) ≤ l2DomainNorm Ω (f - g) + l2DomainNorm Ω (g - h) :=
  l2BdryNorm_sub_le hfg hgh
/-- Intermediate-point triangle inequality for `l2DomainNorm` from `L²(Ω)` functions. -/
theorem l2DomainNorm_sub_le_of_memLp (hf : MemLp f 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω)) (hh : MemLp h 2 (volume.restrict Ω)) :
    l2DomainNorm Ω (f - h) ≤ l2DomainNorm Ω (f - g) + l2DomainNorm Ω (g - h) :=
  l2BdryNorm_sub_le_of_memLp hf hg hh
/-- For `g ∈ L²(Ω)`, the squared `L²(Ω)` norm equals `∫ x in Ω, (g x) ^ 2`. -/
theorem sq_l2DomainNorm_eq_integral (hg : MemLp g 2 (volume.restrict Ω)) :
    (l2DomainNorm Ω g) ^ 2 = ∫ x in Ω, (g x) ^ 2 := sq_l2BdryNorm_eq_integral hg
/-- For `g ∈ L²(Ω)`, `l2DomainNorm` equals `Real.sqrt (∫ x in Ω, (g x) ^ 2)`. -/
theorem l2DomainNorm_eq_sqrt_integral (hg : MemLp g 2 (volume.restrict Ω)) :
    l2DomainNorm Ω g = Real.sqrt (∫ x in Ω, (g x) ^ 2) := l2BdryNorm_eq_sqrt_integral hg

private theorem memLp_of_continuousOn_compact (p : ℝ≥0∞) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_meas : MeasurableSet Ω) (hg : ContinuousOn g (closure Ω)) :
    MemLp g p (volume.restrict Ω) := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  obtain ⟨B, hB⟩ := (hΩ_bdd.isCompact_closure.image_of_continuousOn hg).isBounded.exists_norm_le
  refine MemLp.of_bound ((hg.mono subset_closure).aestronglyMeasurable hΩ_meas) B ?_
  filter_upwards [ae_restrict_mem hΩ_meas] with y hy; exact hB (g y) ⟨y, subset_closure hy, rfl⟩
/-- On a bounded measurable domain `Ω`, any function continuous on `closure Ω` lies in `L²(Ω)`. -/
theorem memLp_two_of_continuousOn_compact (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_meas : MeasurableSet Ω) (hg : ContinuousOn g (closure Ω)) : MemLp g 2 (volume.restrict Ω) :=
  memLp_of_continuousOn_compact 2 hΩ_bdd hΩ_meas hg
/-- On a bounded measurable domain `Ω`, any function continuous on `closure Ω` lies in `L^∞(Ω)`. -/
theorem memLp_top_of_continuousOn_compact (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_meas : MeasurableSet Ω) (hg : ContinuousOn g (closure Ω)) : MemLp g ⊤ (volume.restrict Ω) :=
  memLp_of_continuousOn_compact ⊤ hΩ_bdd hΩ_meas hg

/-! ### Relative open positive measure and `L^∞`-to-pointwise bridges -/

/-- A subset `Γ` carries positive measure on every nonempty relatively open subset `U ∩ Γ`. -/
def IsRelOpenPosMeasure (Γ : Set (Euc d)) (μ : Measure (Euc d)) : Prop :=
  ∀ U : Set (Euc d), IsOpen U → (U ∩ Γ).Nonempty → μ (U ∩ Γ) ≠ 0
theorem isRelOpenPosMeasure_def (Γ : Set (Euc d)) (μ : Measure (Euc d)) : IsRelOpenPosMeasure Γ μ =
    (∀ U : Set (Euc d), IsOpen U → (U ∩ Γ).Nonempty → μ (U ∩ Γ) ≠ 0) := by rfl
@[simp, grind =] theorem isRelOpenPosMeasure_iff (Γ : Set (Euc d)) (μ : Measure (Euc d)) :
    IsRelOpenPosMeasure Γ μ ↔ ∀ U : Set (Euc d), IsOpen U → (U ∩ Γ).Nonempty → μ (U ∩ Γ) ≠ 0 := by
  rfl
/-- Every open subset of `ℝ^d` satisfies `IsRelOpenPosMeasure` with respect to Lebesgue measure. -/
theorem isRelOpenPosMeasure_of_isOpen (hΩ : IsOpen Ω) : IsRelOpenPosMeasure Ω volume := by
  intro U hU hne; change volume (U ∩ Ω) ≠ 0; exact (hU.inter hΩ).measure_ne_zero volume hne
/-- A singleton `{x₀}` with Dirac measure `Measure.dirac x₀` satisfies `IsRelOpenPosMeasure`. -/
theorem isRelOpenPosMeasure_singleton_dirac (x₀ : Euc d) :
    IsRelOpenPosMeasure {x₀} (Measure.dirac x₀) := by
  intro U _ ⟨y, hyU, hyx⟩; rw [Set.mem_singleton_iff] at hyx; subst hyx
  have hmem : y ∈ U ∩ {y} := ⟨hyU, rfl⟩; rw [Measure.dirac_apply_of_mem hmem]; exact one_ne_zero

/-- Pointwise bound on `Γ_η` from an `L^∞(Γ_η, μ_η)` bound for continuous `η`. -/
theorem abs_le_of_eLpNorm_top_le_bdry (hpos : IsRelOpenPosMeasure Γη μη) (hΓ : MeasurableSet Γη)
    (hη : ContinuousOn η Γη) (hC : 0 ≤ C)
    (hbound : eLpNorm η ⊤ (μη.restrict Γη) ≤ ENNReal.ofReal C) (hx : x ∈ Γη) : |η x| ≤ C := by
  by_contra! hlt
  have hae : ∀ᵐ y ∂μη.restrict Γη, |η y| ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (f := η) (μ := μη.restrict Γη)] with y hy
    have hy' : ENNReal.ofReal |η y| ≤ ENNReal.ofReal C := by
      simpa [Real.eNorm_eq_ofReal_abs] using hy.trans (eLpNormEssSup_le_eLpNorm_top.trans hbound)
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp hy'
  obtain ⟨U, hU_open, hxU, hU_sub⟩ :=
    mem_nhdsWithin.mp (((hη x hx).abs) (isOpen_Ioi.mem_nhds hlt))
  have hnull : (μη.restrict Γη) (U ∩ Γη) = 0 :=
    measure_mono_null (fun y hy ↦ not_le_of_gt (hU_sub hy)) (ae_iff.mp hae)
  rw [Measure.restrict_apply' hΓ, Set.inter_assoc, Set.inter_self] at hnull
  exact hpos U hU_open ⟨x, hxU, hx⟩ hnull
/-- Pointwise bound on an open set `Ω` from an `L^∞(Ω)` bound for a continuous function. -/
theorem abs_le_of_eLpNorm_top_le_open (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω) (hC : 0 ≤ C)
    (hbound : eLpNorm f ⊤ (volume.restrict Ω) ≤ ENNReal.ofReal C) (hx : x ∈ Ω) : |f x| ≤ C :=
  abs_le_of_eLpNorm_top_le_bdry (isRelOpenPosMeasure_of_isOpen hΩ) hΩ.measurableSet hf hC hbound hx
/-- Pointwise bound on `closure Ω` from an `L^∞(Ω)` bound for `θ` continuous on `closure Ω`. -/
theorem abs_le_of_eLpNorm_top_le_closure (hΩ : IsOpen Ω) (hθ : ContinuousOn θ (closure Ω))
    (hC : 0 ≤ C) (hbound : eLpNorm θ ⊤ (volume.restrict Ω) ≤ ENNReal.ofReal C)
    (hx : x ∈ closure Ω) : |θ x| ≤ C := by
  have hne : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact le_of_tendsto (((hθ x hx).mono subset_closure).abs) <|
    eventually_nhdsWithin_of_forall fun y hy ↦
      abs_le_of_eLpNorm_top_le_open hΩ (hθ.mono subset_closure) hC hbound hy
end InnerAndNormMemLp

/-! ### Sobolev space `H¹_g(Ω)` and weak elliptic variational formulation -/

section WeakFormulation
variable {d : ℕ} (Ω : Opens (Euc d)) (Γg Γη : Set (Euc d)) (μη : Measure (Euc d))
  (a : (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ) → ℝ) (f θ η u : Euc d → ℝ)

/-- Membership in the continuous homogeneous-Dirichlet Sobolev space `H¹_g(Ω)`. -/
def MemH1ZeroDirichlet (u : Euc d → ℝ) : Prop :=
  (∃ U : TauCeti.W1p (mu := volume) Ω 2,
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euc d)), TauCeti.W1p.valueL U x = u x) ∧
  ContinuousOn u (closure (Ω : Set (Euc d))) ∧ ∀ x ∈ Γg, u x = 0
theorem memH1ZeroDirichlet_def : MemH1ZeroDirichlet Ω Γg u =
    ((∃ U : TauCeti.W1p (mu := volume) Ω 2,
        ∀ᵐ x ∂volume.restrict (Ω : Set (Euc d)), TauCeti.W1p.valueL U x = u x) ∧
      ContinuousOn u (closure (Ω : Set (Euc d))) ∧ ∀ x ∈ Γg, u x = 0) := by rfl
@[simp, grind =] theorem memH1ZeroDirichlet_iff : MemH1ZeroDirichlet Ω Γg u ↔
    (∃ U : TauCeti.W1p (mu := volume) Ω 2,
      ∀ᵐ x ∂volume.restrict (Ω : Set (Euc d)), TauCeti.W1p.valueL U x = u x) ∧
    ContinuousOn u (closure (Ω : Set (Euc d))) ∧ ∀ x ∈ Γg, u x = 0 := by rfl
/-- Every function in `MemH1ZeroDirichlet Ω Γg` belongs to `L²(Ω)`. -/
theorem MemH1ZeroDirichlet.memLp_two {Ω : Opens (Euc d)} {Γg : Set (Euc d)} {u : Euc d → ℝ}
    (hu : MemH1ZeroDirichlet Ω Γg u) : MemLp u 2 (volume.restrict (Ω : Set (Euc d))) := by
  obtain ⟨⟨U, hU⟩, -, -⟩ := hu; exact (Lp.memLp (TauCeti.W1p.valueL U)).ae_eq hU

/-- The linear subspace `H¹_g(Ω)` of functions satisfying `MemH1ZeroDirichlet Ω Γg`. -/
def h1ZeroDirichletSubmodule : Submodule ℝ (Euc d → ℝ) where
  carrier := {u | MemH1ZeroDirichlet Ω Γg u}
  zero_mem' := ⟨⟨0, by rw [map_zero]; exact Lp.coeFn_zero ℝ 2 _⟩, continuousOn_const, fun _ _ ↦ rfl⟩
  add_mem' {u v} hu hv := by
    obtain ⟨⟨U, hU⟩, hu_c, hu_g⟩ := hu; obtain ⟨⟨V, hV⟩, hv_c, hv_g⟩ := hv
    refine ⟨⟨U + V, ?_⟩, hu_c.add hv_c, fun x hx ↦ by simp [hu_g x hx, hv_g x hx]⟩
    filter_upwards [Lp.coeFn_add (TauCeti.W1p.valueL U) (TauCeti.W1p.valueL V), hU, hV] with
      x hadd hxU hxV
    rw [map_add, hadd, Pi.add_apply, Pi.add_apply, hxU, hxV]
  smul_mem' c {u} hu := by
    obtain ⟨⟨U, hU⟩, hu_c, hu_g⟩ := hu
    refine ⟨⟨c • U, ?_⟩, continuousOn_const.smul hu_c, fun x hx ↦ by simp [hu_g x hx]⟩
    filter_upwards [Lp.coeFn_smul c (TauCeti.W1p.valueL U), hU] with x hsmul hxU
    rw [map_smul, hsmul, Pi.smul_apply, Pi.smul_apply, hxU]
@[simp, grind =] theorem mem_h1ZeroDirichletSubmodule_iff :
    u ∈ h1ZeroDirichletSubmodule Ω Γg ↔ MemH1ZeroDirichlet Ω Γg u := by rfl

/-- Weak elliptic solution predicate: `u ∈ H¹_g(Ω)` satisfies the weak identity on `H¹_g(Ω)`. -/
def IsWeakEllipticSolution (f θ η u : Euc d → ℝ) : Prop :=
  MemH1ZeroDirichlet Ω Γg u ∧ ∀ w, MemH1ZeroDirichlet Ω Γg w →
    a θ w u = l2Inner (Ω : Set (Euc d)) w f + bdryInner Γη μη w η
theorem isWeakEllipticSolution_def : IsWeakEllipticSolution Ω Γg Γη μη a f θ η u =
    (MemH1ZeroDirichlet Ω Γg u ∧ ∀ w, MemH1ZeroDirichlet Ω Γg w →
      a θ w u = l2Inner (Ω : Set (Euc d)) w f + bdryInner Γη μη w η) := by rfl
@[simp, grind =] theorem isWeakEllipticSolution_iff : IsWeakEllipticSolution Ω Γg Γη μη a f θ η u ↔
    MemH1ZeroDirichlet Ω Γg u ∧ ∀ w, MemH1ZeroDirichlet Ω Γg w →
      a θ w u = l2Inner (Ω : Set (Euc d)) w f + bdryInner Γη μη w η := by rfl
end WeakFormulation

/-! ### Finite-dimensional variational discretization and Galerkin projectors -/

section DiscretizationDefs
variable {d q q' : ℕ} (Ω Γη : Set (Euc d)) (μη : Measure (Euc d))
  (a : (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ) → ℝ) (Φ : Fin q → Euc d → ℝ) (R : Fin q' ↪ Fin q)
  (F N U V : Fin q → ℝ) (f θ η g θh : Euc d → ℝ) (x : Euc d) (i j : Fin q) (c : ℝ)

/-- Linear combination `x ↦ ∑ i, V i * Φ i x` of a finite basis `Φ`. -/
def basisComb (V : Fin q → ℝ) (x : Euc d) : ℝ := ∑ i, V i * Φ i x
theorem basisComb_def : basisComb Φ V = fun x ↦ ∑ i, V i * Φ i x := by rfl
@[simp, grind =] theorem basisComb_apply : basisComb Φ V x = ∑ i, V i * Φ i x := by rfl
private theorem basisComb_eq_sum_smul : basisComb Φ V = ∑ i, V i • Φ i := by ext x; simp [basisComb]
@[simp, grind =] theorem basisComb_zero : basisComb Φ 0 = 0 := by ext x; simp [basisComb]
/-- Additivity of `basisComb` in the coefficient vector. -/
theorem basisComb_add : basisComb Φ (U + V) = basisComb Φ U + basisComb Φ V := by
  ext x; simp [basisComb, add_mul, Finset.sum_add_distrib]
/-- Subtraction rule for `basisComb` in the coefficient vector. -/
theorem basisComb_sub : basisComb Φ (U - V) = basisComb Φ U - basisComb Φ V := by
  ext x; simp [basisComb, sub_mul, Finset.sum_sub_distrib]
/-- Scalar homogeneity of `basisComb` in the coefficient vector. -/
theorem basisComb_smul : basisComb Φ (c • V) = c • basisComb Φ V := by
  ext x; simp [basisComb, mul_assoc, Finset.mul_sum]

/-- Finite-dimensional trial/test space `V^h = span_ℝ {Φ_1, ..., Φ_q}`. -/
def discreteSpace : Submodule ℝ (Euc d → ℝ) := Submodule.span ℝ (Set.range Φ)
theorem discreteSpace_def : discreteSpace Φ = Submodule.span ℝ (Set.range Φ) := by rfl
/-- Each basis function `Φ i` belongs to `discreteSpace Φ`. -/
theorem basis_mem_discreteSpace : Φ i ∈ discreteSpace Φ := Submodule.subset_span ⟨i, rfl⟩
/-- Every linear combination `basisComb Φ V` belongs to `discreteSpace Φ`. -/
theorem basisComb_mem_discreteSpace : basisComb Φ V ∈ discreteSpace Φ := by
  rw [basisComb_eq_sum_smul]
  exact sum_mem fun i _ ↦ Submodule.smul_mem _ (V i) (basis_mem_discreteSpace Φ i)
/-- Characterization of `discreteSpace Φ` as the set of basis combinations `basisComb Φ V`. -/
theorem mem_discreteSpace_iff_exists_basisComb (v : Euc d → ℝ) :
    v ∈ discreteSpace Φ ↔ ∃ V : Fin q → ℝ, basisComb Φ V = v := by
  rw [discreteSpace, Submodule.mem_span_range_iff_exists_fun]; simp_rw [basisComb_eq_sum_smul]

/-- Stiffness matrix `K_{ij}(θ^h) = a(Φ_i, Φ_j; θ^h)`. -/
def stiffnessMatrix (θh : Euc d → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j ↦ a θh (Φ i) (Φ j)
theorem stiffnessMatrix_def :
    stiffnessMatrix a Φ θh = Matrix.of fun i j ↦ a θh (Φ i) (Φ j) := by rfl
@[simp, grind =] theorem stiffnessMatrix_apply : stiffnessMatrix a Φ θh i j = a θh (Φ i) (Φ j) := by
  rfl

/-- Boundary mass matrix `M̃_{ij} = (Φ_i, Φ_j)_{Γ_η}`. -/
def bdryMassMatrix : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun i j ↦ bdryInner Γη μη (Φ i) (Φ j)
theorem bdryMassMatrix_def :
    bdryMassMatrix Γη μη Φ = Matrix.of fun i j ↦ bdryInner Γη μη (Φ i) (Φ j) := by rfl
@[simp, grind =] theorem bdryMassMatrix_apply :
    bdryMassMatrix Γη μη Φ i j = bdryInner Γη μη (Φ i) (Φ j) := by rfl
/-- Symmetry of `bdryMassMatrix`. -/
theorem isSymm_bdryMassMatrix : (bdryMassMatrix Γη μη Φ).IsSymm := by ext i j; simp [bdryInner_comm]

/-- Bulk mass matrix `M_{ij} = (Φ_i, Φ_j)_{L²(Ω)}`. -/
def massMatrix : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun i j ↦ l2Inner Ω (Φ i) (Φ j)
theorem massMatrix_def : massMatrix Ω Φ = Matrix.of fun i j ↦ l2Inner Ω (Φ i) (Φ j) := by rfl
@[simp, grind =] theorem massMatrix_apply : massMatrix Ω Φ i j = l2Inner Ω (Φ i) (Φ j) := by rfl
/-- Symmetry of `massMatrix`. -/
theorem isSymm_massMatrix : (massMatrix Ω Φ).IsSymm := isSymm_bdryMassMatrix Ω volume Φ

/-- Invertibility condition on `stiffnessMatrix a Φ θh` across all `θ^h ∈ 𝒯^h`. -/
def IsInvertibleStiffness (𝒯h : Set (Euc d → ℝ)) : Prop :=
  ∀ θh ∈ 𝒯h, IsUnit (stiffnessMatrix a Φ θh)
theorem isInvertibleStiffness_def (𝒯h : Set (Euc d → ℝ)) :
    IsInvertibleStiffness a Φ 𝒯h = ∀ θh ∈ 𝒯h, IsUnit (stiffnessMatrix a Φ θh) := by rfl
@[simp, grind =] theorem isInvertibleStiffness_iff (𝒯h : Set (Euc d → ℝ)) :
    IsInvertibleStiffness a Φ 𝒯h ↔ ∀ θh ∈ 𝒯h, IsUnit (stiffnessMatrix a Φ θh) := by rfl

/-- Discrete bulk coefficient map `B(f^h, θ^h) = K(θ^h)⁻¹ M F`. -/
def discreteBulkCoeff (F : Fin q → ℝ) (θh : Euc d → ℝ) : Fin q → ℝ :=
  (stiffnessMatrix a Φ θh)⁻¹ *ᵥ (massMatrix Ω Φ *ᵥ F)
theorem discreteBulkCoeff_def :
    discreteBulkCoeff Ω a Φ F θh = (stiffnessMatrix a Φ θh)⁻¹ *ᵥ (massMatrix Ω Φ *ᵥ F) := by rfl
@[simp, grind =] theorem discreteBulkCoeff_zero : discreteBulkCoeff Ω a Φ 0 θh = 0 := by
  simp [discreteBulkCoeff]
/-- Matrix-product form `(K(θ^h)⁻¹ * M) *ᵥ F` of `discreteBulkCoeff`. -/
theorem discreteBulkCoeff_eq_mul_mulVec :
    discreteBulkCoeff Ω a Φ F θh = ((stiffnessMatrix a Φ θh)⁻¹ * massMatrix Ω Φ) *ᵥ F := by
  rw [discreteBulkCoeff, Matrix.mulVec_mulVec]

/-- Discrete boundary coefficient map `B̃(η^h, θ^h) = K(θ^h)⁻¹ M̃ N`. -/
def discreteBdryCoeff (N : Fin q → ℝ) (θh : Euc d → ℝ) : Fin q → ℝ :=
  (stiffnessMatrix a Φ θh)⁻¹ *ᵥ (bdryMassMatrix Γη μη Φ *ᵥ N)
theorem discreteBdryCoeff_def : discreteBdryCoeff Γη μη a Φ N θh =
    (stiffnessMatrix a Φ θh)⁻¹ *ᵥ (bdryMassMatrix Γη μη Φ *ᵥ N) := by rfl
@[simp, grind =] theorem discreteBdryCoeff_zero : discreteBdryCoeff Γη μη a Φ 0 θh = 0 := by
  simp [discreteBdryCoeff]
/-- Matrix-product form `(K(θ^h)⁻¹ * M̃) *ᵥ N` of `discreteBdryCoeff`. -/
theorem discreteBdryCoeff_eq_mul_mulVec : discreteBdryCoeff Γη μη a Φ N θh =
    ((stiffnessMatrix a Φ θh)⁻¹ * bdryMassMatrix Γη μη Φ) *ᵥ N := by
  rw [discreteBdryCoeff, Matrix.mulVec_mulVec]

/-- Total discrete solution coefficient vector `U = B(f^h, θ^h) + B̃(η^h, θ^h)`. -/
def discreteSolCoeffs (F : Fin q → ℝ) (θh : Euc d → ℝ) (N : Fin q → ℝ) : Fin q → ℝ :=
  discreteBulkCoeff Ω a Φ F θh + discreteBdryCoeff Γη μη a Φ N θh
theorem discreteSolCoeffs_def : discreteSolCoeffs Ω Γη μη a Φ F θh N =
    discreteBulkCoeff Ω a Φ F θh + discreteBdryCoeff Γη μη a Φ N θh := by rfl
@[simp, grind =] theorem discreteSolCoeffs_zero_bdry :
    discreteSolCoeffs Ω Γη μη a Φ F θh 0 = discreteBulkCoeff Ω a Φ F θh := by
  simp [discreteSolCoeffs]

/-- Discrete Galerkin solution function `u^h = (B(f^h, θ^h) + B̃(η^h, θ^h))ᵀ Φ`. -/
def discreteSolFromCoeffs (F : Fin q → ℝ) (θh : Euc d → ℝ) (N : Fin q → ℝ) : Euc d → ℝ :=
  basisComb Φ (discreteSolCoeffs Ω Γη μη a Φ F θh N)
theorem discreteSolFromCoeffs_def : discreteSolFromCoeffs Ω Γη μη a Φ F θh N =
    basisComb Φ (discreteSolCoeffs Ω Γη μη a Φ F θh N) := by rfl
@[simp, grind =] theorem discreteSolFromCoeffs_apply : discreteSolFromCoeffs Ω Γη μη a Φ F θh N x =
    basisComb Φ (discreteSolCoeffs Ω Γη μη a Φ F θh N) x := by rfl
/-- Every discrete Galerkin solution belongs to `discreteSpace Φ`. -/
theorem discreteSolFromCoeffs_mem_discreteSpace :
    discreteSolFromCoeffs Ω Γη μη a Φ F θh N ∈ discreteSpace Φ := basisComb_mem_discreteSpace Φ _

/-- Bulk `L²(Ω)` load vector `F̄_i = (g, Φ_i)_{L²(Ω)}`. -/
def l2LoadVec (g : Euc d → ℝ) : Fin q → ℝ := fun i ↦ l2Inner Ω g (Φ i)
theorem l2LoadVec_def : l2LoadVec Ω Φ g = fun i ↦ l2Inner Ω g (Φ i) := by rfl
@[simp, grind =] theorem l2LoadVec_apply : l2LoadVec Ω Φ g i = l2Inner Ω g (Φ i) := by rfl

/-- Galerkin `L²(Ω)` projection coefficient vector `F = M⁻¹ F̄`. -/
def l2ProjCoeffs (g : Euc d → ℝ) : Fin q → ℝ := (massMatrix Ω Φ)⁻¹ *ᵥ l2LoadVec Ω Φ g
theorem l2ProjCoeffs_def : l2ProjCoeffs Ω Φ g = (massMatrix Ω Φ)⁻¹ *ᵥ l2LoadVec Ω Φ g := by rfl
@[simp, grind =] theorem l2ProjCoeffs_zero : l2ProjCoeffs Ω Φ 0 = 0 := by
  have hz : l2LoadVec Ω Φ 0 = 0 := by ext k; simp [l2LoadVec]
  simp [l2ProjCoeffs, hz]

/-- Galerkin `L²(Ω)` projected function `g^h = Fᵀ Φ`. -/
def l2ProjFun (g : Euc d → ℝ) : Euc d → ℝ := basisComb Φ (l2ProjCoeffs Ω Φ g)
theorem l2ProjFun_def : l2ProjFun Ω Φ g = basisComb Φ (l2ProjCoeffs Ω Φ g) := by rfl
@[simp, grind =] theorem l2ProjFun_apply :
    l2ProjFun Ω Φ g x = basisComb Φ (l2ProjCoeffs Ω Φ g) x := by rfl
@[simp, grind =] theorem l2ProjFun_zero : l2ProjFun Ω Φ 0 = 0 := by simp [l2ProjFun]
/-- Scalar homogeneity of `l2ProjFun`. -/
theorem l2ProjFun_smul : l2ProjFun Ω Φ (c • g) = c • l2ProjFun Ω Φ g := by
  have hload : l2LoadVec Ω Φ (c • g) = c • l2LoadVec Ω Φ g := by
    ext k; simp [l2LoadVec, l2Inner_smul_left]
  rw [l2ProjFun, l2ProjCoeffs, hload, mulVec_smul, basisComb_smul]; rfl

/-- Active `q' × q'` boundary mass submatrix `M̊_{ij} = (Φ_{R(i)}, Φ_{R(j)})_{Γ_η}`. -/
def bdrySubMassMatrix : Matrix (Fin q') (Fin q') ℝ :=
  Matrix.of fun i j ↦ bdryInner Γη μη (Φ (R i)) (Φ (R j))
theorem bdrySubMassMatrix_def :
    bdrySubMassMatrix Γη μη Φ R = Matrix.of fun i j ↦ bdryInner Γη μη (Φ (R i)) (Φ (R j)) := by rfl
@[simp, grind =] theorem bdrySubMassMatrix_apply (i' j' : Fin q') :
    bdrySubMassMatrix Γη μη Φ R i' j' = bdryInner Γη μη (Φ (R i')) (Φ (R j')) := by rfl
/-- Symmetry of `bdrySubMassMatrix`. -/
theorem isSymm_bdrySubMassMatrix : (bdrySubMassMatrix Γη μη Φ R).IsSymm :=
  isSymm_bdryMassMatrix Γη μη (fun j ↦ Φ (R j))

/-- Zero-padded boundary projection coefficients `N ∈ ℝ^q` extending `M̊⁻¹ N̄` along `R`. -/
def bdryProjCoeffs (η : Euc d → ℝ) : Fin q → ℝ :=
  Function.extend R ((bdrySubMassMatrix Γη μη Φ R)⁻¹ *ᵥ fun j ↦ bdryInner Γη μη η (Φ (R j))) 0
theorem bdryProjCoeffs_def : bdryProjCoeffs Γη μη Φ R η = Function.extend R
    ((bdrySubMassMatrix Γη μη Φ R)⁻¹ *ᵥ fun j ↦ bdryInner Γη μη η (Φ (R j))) 0 := by rfl
@[simp, grind =] theorem bdryProjCoeffs_apply_active (j' : Fin q') :
    bdryProjCoeffs Γη μη Φ R η (R j') =
      ((bdrySubMassMatrix Γη μη Φ R)⁻¹ *ᵥ fun l ↦ bdryInner Γη μη η (Φ (R l))) j' :=
  R.injective.extend_apply _ _ j'
/-- Inactive entries of `bdryProjCoeffs` vanish outside `Set.range R`. -/
theorem bdryProjCoeffs_apply_inactive {i : Fin q} (hi : ¬ ∃ j, R j = i) :
    bdryProjCoeffs Γη μη Φ R η i = 0 := Function.extend_apply' _ _ _ hi

private theorem extend_zero_smul (v : Fin q' → ℝ) :
    Function.extend R (c • v) 0 = c • Function.extend R v 0 := by
  classical ext k; by_cases hk : ∃ j, R j = k
  · obtain ⟨j, rfl⟩ := hk; simp [R.injective.extend_apply]
  · simp [Function.extend_apply' _ _ _ hk]
private theorem extend_zero_add (v₁ v₂ : Fin q' → ℝ) :
    Function.extend R (v₁ + v₂) 0 = Function.extend R v₁ 0 + Function.extend R v₂ 0 := by
  classical ext k; by_cases hk : ∃ j, R j = k
  · obtain ⟨j, rfl⟩ := hk; simp [R.injective.extend_apply]
  · simp [Function.extend_apply' _ _ _ hk]

/-- Expanding a zero-extended active coefficient vector along `Φ` equals expanding along `Φ ∘ R`. -/
theorem basisComb_extend_zero (N₀ : Fin q' → ℝ) :
    basisComb Φ (Function.extend R N₀ 0) = basisComb (fun j ↦ Φ (R j)) N₀ := by
  ext y; simp only [basisComb_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map R)), Finset.sum_map]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [R.injective.extend_apply]
  · intro k _ hk; have hnot : ¬ ∃ j, R j = k := by simpa [Finset.mem_map] using hk
    simp [Function.extend_apply' _ _ _ hnot]
@[simp, grind =] theorem bdryProjCoeffs_zero : bdryProjCoeffs Γη μη Φ R 0 = 0 := by
  have hext := extend_zero_smul R 0 (0 : Fin q' → ℝ)
  simp only [bdryProjCoeffs, bdryInner_zero_left]
  change Function.extend R ((bdrySubMassMatrix Γη μη Φ R)⁻¹ *ᵥ 0) 0 = 0
  rw [mulVec_zero]; simpa only [zero_smul] using hext

/-- Galerkin boundary projected function `η^h = Nᵀ Φ`. -/
def bdryProjFun (η : Euc d → ℝ) : Euc d → ℝ := basisComb Φ (bdryProjCoeffs Γη μη Φ R η)
theorem bdryProjFun_def :
    bdryProjFun Γη μη Φ R η = basisComb Φ (bdryProjCoeffs Γη μη Φ R η) := by rfl
@[simp, grind =] theorem bdryProjFun_apply :
    bdryProjFun Γη μη Φ R η x = basisComb Φ (bdryProjCoeffs Γη μη Φ R η) x := by rfl
@[simp, grind =] theorem bdryProjFun_zero : bdryProjFun Γη μη Φ R 0 = 0 := by simp [bdryProjFun]
/-- Scalar homogeneity of `bdryProjFun`. -/
theorem bdryProjFun_smul : bdryProjFun Γη μη Φ R (c • η) = c • bdryProjFun Γη μη Φ R η := by
  have hload : (fun j ↦ bdryInner Γη μη (c • η) (Φ (R j))) =
      c • fun j ↦ bdryInner Γη μη η (Φ (R j)) := by ext j; simp [bdryInner_smul_left]
  rw [bdryProjFun, bdryProjCoeffs, hload, mulVec_smul, extend_zero_smul, basisComb_smul]; rfl

/-- Galerkin PDE data projector `𝒫(f, θ, η) = (f^h, θ^h, η^h)`. -/
def galerkinDataProjector (f θ η : Euc d → ℝ) : (Euc d → ℝ) × (Euc d → ℝ) × (Euc d → ℝ) :=
  (l2ProjFun Ω Φ f, l2ProjFun Ω Φ θ, bdryProjFun Γη μη Φ R η)
theorem galerkinDataProjector_def : galerkinDataProjector Ω Γη μη Φ R f θ η =
    (l2ProjFun Ω Φ f, l2ProjFun Ω Φ θ, bdryProjFun Γη μη Φ R η) := by rfl
@[simp, grind =] theorem galerkinDataProjector_fst :
    (galerkinDataProjector Ω Γη μη Φ R f θ η).1 = l2ProjFun Ω Φ f := by rfl
@[simp, grind =] theorem galerkinDataProjector_snd_fst :
    (galerkinDataProjector Ω Γη μη Φ R f θ η).2.1 = l2ProjFun Ω Φ θ := by rfl
@[simp, grind =] theorem galerkinDataProjector_snd_snd :
    (galerkinDataProjector Ω Γη μη Φ R f θ η).2.2 = bdryProjFun Γη μη Φ R η := by rfl
@[simp, grind =] theorem galerkinDataProjector_zero :
    galerkinDataProjector Ω Γη μη Φ R 0 0 0 = 0 := by simp [galerkinDataProjector]
/-- Componentwise scalar homogeneity of `galerkinDataProjector`. -/
theorem galerkinDataProjector_smul : galerkinDataProjector Ω Γη μη Φ R (c • f) (c • θ) (c • η) =
    c • galerkinDataProjector Ω Γη μη Φ R f θ η := by
  simp [galerkinDataProjector, l2ProjFun_smul, bdryProjFun_smul]
end DiscretizationDefs

section DiscretizationTheorems
variable {d q q' : ℕ} {Ω Γη : Set (Euc d)} {μη : Measure (Euc d)}
  {a : (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ) → ℝ}
  {Φ : Fin q → Euc d → ℝ} {R : Fin q' ↪ Fin q}

/-- Continuity of `basisComb Φ V` on `S` when every basis function `Φ i` is continuous on `S`. -/
theorem continuousOn_basisComb {S : Set (Euc d)} (hΦ : ∀ i, ContinuousOn (Φ i) S)
    (V : Fin q → ℝ) : ContinuousOn (basisComb Φ V) S := by
  rw [basisComb_eq_sum_smul]
  exact Finset.sum_induction _ (fun f ↦ ContinuousOn f S) (fun _ _ ha hb ↦ ha.add hb)
    continuousOn_const (fun i _ ↦ continuousOn_const.smul (hΦ i))
/-- Membership of `basisComb Φ V` in `Lᵖ(μ)` when every basis function `Φ i` belongs to `Lᵖ(μ)`. -/
theorem memLp_basisComb {p : ℝ≥0∞} {μ : Measure (Euc d)} (hΦ : ∀ i, MemLp (Φ i) p μ)
    (V : Fin q → ℝ) : MemLp (basisComb Φ V) p μ := by
  rw [basisComb_eq_sum_smul]
  exact Finset.sum_induction _ (fun f ↦ MemLp f p μ) (fun _ _ ha hb ↦ ha.add hb)
    MemLp.zero (fun i _ ↦ (hΦ i).const_smul (V i))

private theorem map_basisComb_on_span (B : (Euc d → ℝ) → ℝ)
    (hadd : ∀ v₁ ∈ discreteSpace Φ, ∀ v₂ ∈ discreteSpace Φ, B (v₁ + v₂) = B v₁ + B v₂)
    (hsmul : ∀ (c : ℝ), ∀ v ∈ discreteSpace Φ, B (c • v) = c * B v) (W : Fin q → ℝ) :
    B (basisComb Φ W) = ∑ i, W i * B (Φ i) := by
  classical rw [basisComb_eq_sum_smul]
  suffices ∀ s : Finset (Fin q), (∑ i ∈ s, W i • Φ i) ∈ discreteSpace Φ ∧
      B (∑ i ∈ s, W i • Φ i) = ∑ i ∈ s, W i * B (Φ i) from (this Finset.univ).2
  intro s; induction s using Finset.induction with
  | empty => exact ⟨zero_mem _, by simpa using hsmul 0 0 (zero_mem _)⟩
  | insert i s hi ih =>
    have hi_mem : W i • Φ i ∈ discreteSpace Φ :=
      Submodule.smul_mem _ (W i) (basis_mem_discreteSpace Φ i)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨add_mem hi_mem ih.1, by
      rw [hadd _ hi_mem _ ih.1, hsmul (W i) (Φ i) (basis_mem_discreteSpace Φ i), ih.2]⟩

private theorem bdryInner_basisComb_left {g : Euc d → ℝ}
    (hΦ : ∀ i, MemLp (Φ i) 2 (μη.restrict Γη)) (hg : MemLp g 2 (μη.restrict Γη)) (W : Fin q → ℝ) :
    bdryInner Γη μη (basisComb Φ W) g = ∑ i, W i * bdryInner Γη μη (Φ i) g := by
  refine map_basisComb_on_span (fun v ↦ bdryInner Γη μη v g) (fun v₁ hv₁ v₂ hv₂ ↦ ?_)
    (fun c v _ ↦ bdryInner_smul_left Γη μη c v g) W
  obtain ⟨V₁, rfl⟩ := (mem_discreteSpace_iff_exists_basisComb Φ v₁).mp hv₁
  obtain ⟨V₂, rfl⟩ := (mem_discreteSpace_iff_exists_basisComb Φ v₂).mp hv₂
  exact bdryInner_add_left ((memLp_basisComb hΦ V₁).integrable_mul hg)
    ((memLp_basisComb hΦ V₂).integrable_mul hg)
private theorem bdryInner_basisComb_right {w : Euc d → ℝ}
    (hΦ : ∀ j, MemLp (Φ j) 2 (μη.restrict Γη)) (hw : MemLp w 2 (μη.restrict Γη)) (N : Fin q → ℝ) :
    bdryInner Γη μη w (basisComb Φ N) = ∑ j, bdryInner Γη μη w (Φ j) * N j := by
  rw [bdryInner_comm, bdryInner_basisComb_left hΦ hw N]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [bdryInner_comm, mul_comm]
private theorem l2Inner_basisComb_left {g : Euc d → ℝ}
    (hΦ : ∀ i, MemLp (Φ i) 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω))
    (W : Fin q → ℝ) : l2Inner Ω (basisComb Φ W) g = ∑ i, W i * l2Inner Ω (Φ i) g :=
  bdryInner_basisComb_left hΦ hg W
private theorem l2Inner_basisComb_right {w : Euc d → ℝ}
    (hΦ : ∀ j, MemLp (Φ j) 2 (volume.restrict Ω)) (hw : MemLp w 2 (volume.restrict Ω))
    (F : Fin q → ℝ) : l2Inner Ω w (basisComb Φ F) = ∑ j, l2Inner Ω w (Φ j) * F j :=
  bdryInner_basisComb_right hΦ hw F

private theorem dotProduct_bdryMassMatrix_mulVec_eq_integral_sq
    (hΦ : ∀ i, MemLp (Φ i) 2 (μη.restrict Γη)) (c : Fin q → ℝ) :
    dotProduct c (bdryMassMatrix Γη μη Φ *ᵥ c) = ∫ x in Γη, (basisComb Φ c x) ^ 2 ∂μη := by
  have hrow (i : Fin q) : (bdryMassMatrix Γη μη Φ *ᵥ c) i = bdryInner Γη μη (Φ i) (basisComb Φ c) :=
    by rw [mulVec, dotProduct, bdryInner_basisComb_right hΦ (hΦ i) c]; rfl
  simp_rw [dotProduct, hrow, ← bdryInner_basisComb_left hΦ (memLp_basisComb hΦ c) c, bdryInner, sq]
/-- Quadratic form identity `c ⬝ᵥ (massMatrix Ω Φ *ᵥ c) = ∫ x in Ω, (basisComb Φ c x) ^ 2`. -/
theorem dotProduct_massMatrix_mulVec_eq_integral_sq (hΦ : ∀ i, MemLp (Φ i) 2 (volume.restrict Ω))
    (c : Fin q → ℝ) : dotProduct c (massMatrix Ω Φ *ᵥ c) = ∫ x in Ω, (basisComb Φ c x) ^ 2 :=
  dotProduct_bdryMassMatrix_mulVec_eq_integral_sq hΦ c

private theorem posDef_bdryMassMatrix_of_relOpenPosMeasure
    {S : Set (Euc d)} {μ : Measure (Euc d)} {Ψ : Fin q → Euc d → ℝ}
    (hpos : IsRelOpenPosMeasure S μ) (hS : MeasurableSet S) (hΨ_cont : ∀ i, ContinuousOn (Ψ i) S)
    (hΨ_lp : ∀ i, MemLp (Ψ i) 2 (μ.restrict S))
    (hli : LinearIndependent ℝ (fun i (x : S) ↦ Ψ i x)) : (bdryMassMatrix S μ Ψ).PosDef := by
  have hHerm : (bdryMassMatrix S μ Ψ).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact (isSymm_bdryMassMatrix S μ Ψ).eq
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun c hc ↦ ?_
  simp only [star_trivial]; rw [dotProduct_bdryMassMatrix_mulVec_eq_integral_sq hΨ_lp c]
  have hcomb_ne : (∑ i, c i • fun (x : S) ↦ Ψ i x) ≠ 0 := fun hzero ↦
    hc (funext (Fintype.linearIndependent_iff.mp hli c hzero))
  obtain ⟨⟨x₀, hx₀⟩, hx₀_ne⟩ := Function.ne_iff.mp hcomb_ne
  have hx₀_comb : basisComb Ψ c x₀ ≠ 0 := by simpa [basisComb] using hx₀_ne
  let g : Euc d → ℝ := fun x ↦ (basisComb Ψ c x) ^ 2
  have hg_int : Integrable g (μ.restrict S) := (memLp_basisComb hΨ_lp c).integrable_sq
  have hg_cont : ContinuousOn g S := (continuousOn_basisComb hΨ_cont c).pow 2
  rw [integral_pos_iff_support_of_nonneg (fun x ↦ sq_nonneg (basisComb Ψ c x)) hg_int,
    Measure.restrict_apply' hS, pos_iff_ne_zero]
  obtain ⟨U, hU_open, hx₀U, hU_sub⟩ :=
    mem_nhdsWithin.mp ((hg_cont x₀ hx₀) (isOpen_compl_singleton.mem_nhds (pow_ne_zero 2 hx₀_comb)))
  have hle : μ (U ∩ S) ≤ μ (Function.support g ∩ S) := measure_mono fun y hy ↦ ⟨hU_sub hy, hy.2⟩
  exact fun hzero ↦ hpos U hU_open ⟨x₀, hx₀U, hx₀⟩ (nonpos_iff_eq_zero.mp (hle.trans_eq hzero))

/-- Positive-definiteness of the Galerkin mass matrix `massMatrix Ω Φ` on an open domain `Ω`. -/
theorem posDef_massMatrix (hΩ : IsOpen Ω) (hΦ_cont : ∀ i, ContinuousOn (Φ i) Ω)
    (hΦ_lp : ∀ i, MemLp (Φ i) 2 (volume.restrict Ω))
    (hli : LinearIndependent ℝ (fun i (x : Ω) ↦ Φ i x)) : (massMatrix Ω Φ).PosDef :=
  posDef_bdryMassMatrix_of_relOpenPosMeasure (isRelOpenPosMeasure_of_isOpen hΩ) hΩ.measurableSet
    hΦ_cont hΦ_lp hli
/-- Invertibility of the Galerkin mass matrix `massMatrix Ω Φ` on an open domain `Ω`. -/
theorem isUnit_massMatrix (hΩ : IsOpen Ω) (hΦ_cont : ∀ i, ContinuousOn (Φ i) Ω)
    (hΦ_lp : ∀ i, MemLp (Φ i) 2 (volume.restrict Ω))
    (hli : LinearIndependent ℝ (fun i (x : Ω) ↦ Φ i x)) : IsUnit (massMatrix Ω Φ) :=
  (posDef_massMatrix hΩ hΦ_cont hΦ_lp hli).isUnit

/-- Equivalence between `K(θ^h) U = M F + M̃ N` and discrete weak form on `discreteSpace Φ`. -/
theorem stiffnessMatrix_mulVec_eq_iff_discreteSpace {θh : Euc d → ℝ}
    (ha_add_left : ∀ w₁ ∈ discreteSpace Φ, ∀ w₂ ∈ discreteSpace Φ, ∀ u ∈ discreteSpace Φ,
      a θh (w₁ + w₂) u = a θh w₁ u + a θh w₂ u)
    (ha_smul_left : ∀ (c : ℝ), ∀ w ∈ discreteSpace Φ, ∀ u ∈ discreteSpace Φ,
      a θh (c • w) u = c * a θh w u)
    (ha_add_right : ∀ w ∈ discreteSpace Φ, ∀ u₁ ∈ discreteSpace Φ, ∀ u₂ ∈ discreteSpace Φ,
      a θh w (u₁ + u₂) = a θh w u₁ + a θh w u₂)
    (ha_smul_right : ∀ (c : ℝ), ∀ w ∈ discreteSpace Φ, ∀ u ∈ discreteSpace Φ,
      a θh w (c • u) = c * a θh w u)
    (hΦ_dom : ∀ i, MemLp (Φ i) 2 (volume.restrict Ω))
    (hΦ_bdry : ∀ i, MemLp (Φ i) 2 (μη.restrict Γη)) (U F N : Fin q → ℝ) :
    stiffnessMatrix a Φ θh *ᵥ U = massMatrix Ω Φ *ᵥ F + bdryMassMatrix Γη μη Φ *ᵥ N ↔
      ∀ w ∈ discreteSpace Φ, a θh w (basisComb Φ U) =
        l2Inner Ω w (basisComb Φ F) + bdryInner Γη μη w (basisComb Φ N) := by
  have hrow_K (i : Fin q) : (stiffnessMatrix a Φ θh *ᵥ U) i = a θh (Φ i) (basisComb Φ U) := by
    have hi := basis_mem_discreteSpace Φ i
    rw [map_basisComb_on_span (fun u ↦ a θh (Φ i) u) (ha_add_right (Φ i) hi)
      (fun c ↦ ha_smul_right c (Φ i) hi) U]; simp [mulVec, dotProduct, mul_comm]
  have hrow_M (i : Fin q) : (massMatrix Ω Φ *ᵥ F) i = l2Inner Ω (Φ i) (basisComb Φ F) := by
    rw [l2Inner_basisComb_right hΦ_dom (hΦ_dom i) F]; rfl
  have hrow_Mt (i : Fin q) : (bdryMassMatrix Γη μη Φ *ᵥ N) i =
      bdryInner Γη μη (Φ i) (basisComb Φ N) := by
    rw [bdryInner_basisComb_right hΦ_bdry (hΦ_bdry i) N]; rfl
  constructor
  · intro hmat w hw; obtain ⟨W, rfl⟩ := (mem_discreteSpace_iff_exists_basisComb Φ w).mp hw
    have hU := basisComb_mem_discreteSpace Φ U
    rw [map_basisComb_on_span (fun v ↦ a θh v (basisComb Φ U))
          (fun w₁ hw₁ w₂ hw₂ ↦ ha_add_left w₁ hw₁ w₂ hw₂ _ hU)
          (fun c v hv ↦ ha_smul_left c v hv _ hU) W,
      l2Inner_basisComb_left hΦ_dom (memLp_basisComb hΦ_dom F) W,
      bdryInner_basisComb_left hΦ_bdry (memLp_basisComb hΦ_bdry N) W, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := congr_fun hmat i
    simp only [Pi.add_apply, hrow_K, hrow_M, hrow_Mt] at hi; rw [hi, mul_add]
  · intro hw; ext i; simp only [Pi.add_apply, hrow_K, hrow_M, hrow_Mt]
    exact hw (Φ i) (basis_mem_discreteSpace Φ i)

/-- For invertible `stiffnessMatrix a Φ θh`, `discreteSolCoeffs` solves `K(θ^h) U = M F + M̃ N`. -/
theorem stiffnessMatrix_mulVec_discreteSolCoeffs {θh : Euc d → ℝ}
    (hK : IsUnit (stiffnessMatrix a Φ θh)) (F N : Fin q → ℝ) :
    stiffnessMatrix a Φ θh *ᵥ discreteSolCoeffs Ω Γη μη a Φ F θh N =
      massMatrix Ω Φ *ᵥ F + bdryMassMatrix Γη μη Φ *ᵥ N := by
  have hdet : IsUnit (stiffnessMatrix a Φ θh).det := (Matrix.isUnit_iff_isUnit_det _).mp hK
  rw [discreteSolCoeffs, discreteBulkCoeff, discreteBdryCoeff, mulVec_add,
    mulVec_mulVec (massMatrix Ω Φ *ᵥ F), mulVec_mulVec (bdryMassMatrix Γη μη Φ *ᵥ N),
    Matrix.mul_nonsing_inv _ hdet, one_mulVec, one_mulVec]
/-- For invertible `stiffnessMatrix`, `discreteSolCoeffs` uniquely solves `K U = M F + M̃ N`. -/
theorem stiffnessMatrix_mulVec_eq_iff_eq_discreteSolCoeffs {θh : Euc d → ℝ}
    (hK : IsUnit (stiffnessMatrix a Φ θh)) (U F N : Fin q → ℝ) :
    stiffnessMatrix a Φ θh *ᵥ U = massMatrix Ω Φ *ᵥ F + bdryMassMatrix Γη μη Φ *ᵥ N ↔
      U = discreteSolCoeffs Ω Γη μη a Φ F θh N := by
  have hdet : IsUnit (stiffnessMatrix a Φ θh).det := (Matrix.isUnit_iff_isUnit_det _).mp hK
  refine ⟨fun hU ↦ ?_, fun h ↦ h ▸ stiffnessMatrix_mulVec_discreteSolCoeffs hK F N⟩
  simpa only [mulVec_mulVec U, Matrix.nonsing_inv_mul _ hdet, one_mulVec, mulVec_add,
    discreteSolCoeffs, discreteBulkCoeff, discreteBdryCoeff] using
    congrArg ((stiffnessMatrix a Φ θh)⁻¹ *ᵥ ·) hU
/-- Membership of `discreteSolFromCoeffs` in `L²(Ω)` when all basis functions belong to `L²(Ω)`. -/
theorem memLp_discreteSolFromCoeffs (Γη : Set (Euc d)) (μη : Measure (Euc d))
    (a : (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ) → ℝ)
    (hΦ : ∀ i, MemLp (Φ i) 2 (volume.restrict Ω)) (F : Fin q → ℝ) (θh : Euc d → ℝ)
    (N : Fin q → ℝ) : MemLp (discreteSolFromCoeffs Ω Γη μη a Φ F θh N) 2 (volume.restrict Ω) :=
  memLp_basisComb hΦ _

/-- Evaluating `l2LoadVec` on `basisComb Φ F` yields `massMatrix Ω Φ *ᵥ F`. -/
theorem l2LoadVec_basisComb (hΦ : ∀ i, MemLp (Φ i) 2 (volume.restrict Ω)) (F : Fin q → ℝ) :
    l2LoadVec Ω Φ (basisComb Φ F) = massMatrix Ω Φ *ᵥ F := by
  ext i; rw [l2LoadVec_apply, l2Inner_comm, l2Inner_basisComb_right hΦ (hΦ i) F]; rfl
/-- Exact coordinate recovery `l2ProjCoeffs Ω Φ (basisComb Φ F) = F` when `massMatrix` is a unit. -/
theorem l2ProjCoeffs_basisComb (hM : IsUnit (massMatrix Ω Φ))
    (hΦ : ∀ i, MemLp (Φ i) 2 (volume.restrict Ω)) (F : Fin q → ℝ) :
    l2ProjCoeffs Ω Φ (basisComb Φ F) = F := by
  have hdet : IsUnit (massMatrix Ω Φ).det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  rw [l2ProjCoeffs, l2LoadVec_basisComb hΦ F, mulVec_mulVec F, Matrix.nonsing_inv_mul _ hdet,
    one_mulVec]
/-- Additivity of `l2ProjFun` on `L²(Ω)` inputs. -/
theorem l2ProjFun_add {g₁ g₂ : Euc d → ℝ} (hΦ : ∀ i, MemLp (Φ i) 2 (volume.restrict Ω))
    (hg₁ : MemLp g₁ 2 (volume.restrict Ω)) (hg₂ : MemLp g₂ 2 (volume.restrict Ω)) :
    l2ProjFun Ω Φ (g₁ + g₂) = l2ProjFun Ω Φ g₁ + l2ProjFun Ω Φ g₂ := by
  have hload : l2LoadVec Ω Φ (g₁ + g₂) = l2LoadVec Ω Φ g₁ + l2LoadVec Ω Φ g₂ := by
    ext i; exact l2Inner_add_left (hg₁.integrable_mul (hΦ i)) (hg₂.integrable_mul (hΦ i))
  rw [l2ProjFun, l2ProjCoeffs, hload, mulVec_add, basisComb_add]; rfl
/-- Exact recovery `l2ProjFun Ω Φ (basisComb Φ F) = basisComb Φ F` when `massMatrix` is a unit. -/
theorem l2ProjFun_basisComb (hM : IsUnit (massMatrix Ω Φ))
    (hΦ : ∀ i, MemLp (Φ i) 2 (volume.restrict Ω)) (F : Fin q → ℝ) :
    l2ProjFun Ω Φ (basisComb Φ F) = basisComb Φ F := by
  rw [l2ProjFun, l2ProjCoeffs_basisComb hM hΦ F]
/-- `l2ProjFun Ω Φ` is the identity on `discreteSpace Φ` when `massMatrix Ω Φ` is invertible. -/
theorem l2ProjFun_eq_self_of_mem_discreteSpace {g : Euc d → ℝ} (hM : IsUnit (massMatrix Ω Φ))
    (hΦ : ∀ i, MemLp (Φ i) 2 (volume.restrict Ω)) (hg : g ∈ discreteSpace Φ) :
    l2ProjFun Ω Φ g = g := by
  obtain ⟨F, rfl⟩ := (mem_discreteSpace_iff_exists_basisComb Φ g).mp hg
  exact l2ProjFun_basisComb hM hΦ F

/-- Positive-definiteness of the active boundary mass submatrix `bdrySubMassMatrix`. -/
theorem posDef_bdrySubMassMatrix (hpos : IsRelOpenPosMeasure Γη μη) (hΓ : MeasurableSet Γη)
    (hΦ_cont : ∀ j, ContinuousOn (Φ (R j)) Γη) (hΦ_lp : ∀ j, MemLp (Φ (R j)) 2 (μη.restrict Γη))
    (hli : LinearIndependent ℝ (fun j (x : Γη) ↦ Φ (R j) x)) :
    (bdrySubMassMatrix Γη μη Φ R).PosDef :=
  posDef_bdryMassMatrix_of_relOpenPosMeasure hpos hΓ hΦ_cont hΦ_lp hli
/-- Invertibility of the active boundary mass submatrix `bdrySubMassMatrix`. -/
theorem isUnit_bdrySubMassMatrix (hpos : IsRelOpenPosMeasure Γη μη) (hΓ : MeasurableSet Γη)
    (hΦ_cont : ∀ j, ContinuousOn (Φ (R j)) Γη) (hΦ_lp : ∀ j, MemLp (Φ (R j)) 2 (μη.restrict Γη))
    (hli : LinearIndependent ℝ (fun j (x : Γη) ↦ Φ (R j) x)) :
    IsUnit (bdrySubMassMatrix Γη μη Φ R) :=
  (posDef_bdrySubMassMatrix hpos hΓ hΦ_cont hΦ_lp hli).isUnit
/-- Exact recovery of padded boundary coordinates on the active boundary span. -/
theorem bdryProjCoeffs_basisComb_extend (hM : IsUnit (bdrySubMassMatrix Γη μη Φ R))
    (hΦ : ∀ j, MemLp (Φ (R j)) 2 (μη.restrict Γη)) (N₀ : Fin q' → ℝ) :
    bdryProjCoeffs Γη μη Φ R (basisComb Φ (Function.extend R N₀ 0)) = Function.extend R N₀ 0 := by
  have hdet : IsUnit (bdrySubMassMatrix Γη μη Φ R).det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hload : (fun j ↦ bdryInner Γη μη (basisComb (fun l ↦ Φ (R l)) N₀) (Φ (R j))) =
      bdrySubMassMatrix Γη μη Φ R *ᵥ N₀ := by
    ext j; rw [bdryInner_comm, bdryInner_basisComb_right hΦ (hΦ j) N₀]; rfl
  rw [basisComb_extend_zero, bdryProjCoeffs, hload, mulVec_mulVec N₀, Matrix.nonsing_inv_mul _ hdet,
    one_mulVec]
/-- Additivity of `bdryProjFun` on `L²(Γ_η, μ_η)` boundary data. -/
theorem bdryProjFun_add {η₁ η₂ : Euc d → ℝ} (hΦ : ∀ j, MemLp (Φ (R j)) 2 (μη.restrict Γη))
    (hη₁ : MemLp η₁ 2 (μη.restrict Γη)) (hη₂ : MemLp η₂ 2 (μη.restrict Γη)) :
    bdryProjFun Γη μη Φ R (η₁ + η₂) = bdryProjFun Γη μη Φ R η₁ + bdryProjFun Γη μη Φ R η₂ := by
  have hload : (fun j ↦ bdryInner Γη μη (η₁ + η₂) (Φ (R j))) =
      (fun j ↦ bdryInner Γη μη η₁ (Φ (R j))) + fun j ↦ bdryInner Γη μη η₂ (Φ (R j)) := by
    ext j; exact bdryInner_add_left (hη₁.integrable_mul (hΦ j)) (hη₂.integrable_mul (hΦ j))
  rw [bdryProjFun, bdryProjCoeffs, hload, mulVec_add, extend_zero_add, basisComb_add]; rfl
/-- Exact recovery of `bdryProjFun` on the active boundary basis span. -/
theorem bdryProjFun_basisComb_active (hM : IsUnit (bdrySubMassMatrix Γη μη Φ R))
    (hΦ : ∀ j, MemLp (Φ (R j)) 2 (μη.restrict Γη)) (N₀ : Fin q' → ℝ) :
    bdryProjFun Γη μη Φ R (basisComb (fun j ↦ Φ (R j)) N₀) = basisComb (fun j ↦ Φ (R j)) N₀ := by
  rw [← basisComb_extend_zero Φ R N₀, bdryProjFun, bdryProjCoeffs_basisComb_extend hM hΦ N₀]
/-- Componentwise additivity of `galerkinDataProjector` on `L²` PDE data triples. -/
theorem galerkinDataProjector_add {f₁ f₂ θ₁ θ₂ η₁ η₂ : Euc d → ℝ}
    (hΦ_dom : ∀ i, MemLp (Φ i) 2 (volume.restrict Ω))
    (hΦ_bdry : ∀ j, MemLp (Φ (R j)) 2 (μη.restrict Γη))
    (hf₁ : MemLp f₁ 2 (volume.restrict Ω)) (hf₂ : MemLp f₂ 2 (volume.restrict Ω))
    (hθ₁ : MemLp θ₁ 2 (volume.restrict Ω)) (hθ₂ : MemLp θ₂ 2 (volume.restrict Ω))
    (hη₁ : MemLp η₁ 2 (μη.restrict Γη)) (hη₂ : MemLp η₂ 2 (μη.restrict Γη)) :
    galerkinDataProjector Ω Γη μη Φ R (f₁ + f₂) (θ₁ + θ₂) (η₁ + η₂) =
      galerkinDataProjector Ω Γη μη Φ R f₁ θ₁ η₁ +
        galerkinDataProjector Ω Γη μη Φ R f₂ θ₂ η₂ := by
  simp [galerkinDataProjector, l2ProjFun_add hΦ_dom hf₁ hf₂,
    l2ProjFun_add hΦ_dom hθ₁ hθ₂, bdryProjFun_add hΦ_bdry hη₁ hη₂]
end DiscretizationTheorems

section GalerkinDiscreteSol
variable {d q q' : ℕ} (Ω Γη : Set (Euc d)) (μη : Measure (Euc d))
  (a : (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ) → ℝ) (Φ : Fin q → Euc d → ℝ) (R : Fin q' ↪ Fin q)
  (f θ η : Euc d → ℝ) (x : Euc d)

/-- Composed discrete Galerkin solution operator `(𝒮^h ∘ 𝒫)(f, θ, η)` using the `L²` data
projector coefficients `l2ProjCoeffs`, `l2ProjFun`, and `bdryProjCoeffs`. -/
def galerkinDiscreteSol (f θ η : Euc d → ℝ) : Euc d → ℝ :=
  discreteSolFromCoeffs Ω Γη μη a Φ (l2ProjCoeffs Ω Φ f) (l2ProjFun Ω Φ θ)
    (bdryProjCoeffs Γη μη Φ R η)
theorem galerkinDiscreteSol_def : galerkinDiscreteSol Ω Γη μη a Φ R f θ η =
    discreteSolFromCoeffs Ω Γη μη a Φ (l2ProjCoeffs Ω Φ f) (l2ProjFun Ω Φ θ)
      (bdryProjCoeffs Γη μη Φ R η) := by rfl
@[simp, grind =] theorem galerkinDiscreteSol_apply :
    galerkinDiscreteSol Ω Γη μη a Φ R f θ η x =
      discreteSolFromCoeffs Ω Γη μη a Φ (l2ProjCoeffs Ω Φ f) (l2ProjFun Ω Φ θ)
        (bdryProjCoeffs Γη μη Φ R η) x := by rfl
/-- Every output of `galerkinDiscreteSol` belongs to `discreteSpace Φ`. -/
theorem galerkinDiscreteSol_mem_discreteSpace :
    galerkinDiscreteSol Ω Γη μη a Φ R f θ η ∈ discreteSpace Φ :=
  discreteSolFromCoeffs_mem_discreteSpace Ω Γη μη a Φ _ _ _
/-- Membership of `galerkinDiscreteSol` in `L²(Ω)` when all basis functions lie in `L²(Ω)`. -/
theorem memLp_galerkinDiscreteSol (hΦ : ∀ i, MemLp (Φ i) 2 (volume.restrict Ω)) :
    MemLp (galerkinDiscreteSol Ω Γη μη a Φ R f θ η) 2 (volume.restrict Ω) :=
  memLp_discreteSolFromCoeffs Γη μη a hΦ _ _ _
/-- On basis-expanded forcing `f = basisComb Φ F` and `θh ∈ discreteSpace Φ` with invertible
`massMatrix Ω Φ`, `galerkinDiscreteSol` reduces directly to `discreteSolFromCoeffs` on `F`, `θh`. -/
theorem galerkinDiscreteSol_basisComb {Ω Γη : Set (Euc d)} {μη : Measure (Euc d)}
    {a : (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ) → ℝ} {Φ : Fin q → Euc d → ℝ} {R : Fin q' ↪ Fin q}
    (hM : IsUnit (massMatrix Ω Φ)) (hΦ : ∀ i, MemLp (Φ i) 2 (volume.restrict Ω))
    (F : Fin q → ℝ) {θh : Euc d → ℝ} (hθ : θh ∈ discreteSpace Φ) (η : Euc d → ℝ) :
    galerkinDiscreteSol Ω Γη μη a Φ R (basisComb Φ F) θh η =
      discreteSolFromCoeffs Ω Γη μη a Φ F θh (bdryProjCoeffs Γη μη Φ R η) := by
  rw [galerkinDiscreteSol, l2ProjCoeffs_basisComb hM hΦ F,
    l2ProjFun_eq_self_of_mem_discreteSpace hM hΦ hθ]
/-- Odd-part identity in the forcing coordinate: subtracting `galerkinDiscreteSol` at `±f` cancels
the boundary contribution and isolates twice the zero-boundary discrete solution. -/
theorem galerkinDiscreteSol_sub_neg_f {Ω Γη : Set (Euc d)} {μη : Measure (Euc d)}
    {a : (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ) → ℝ} {Φ : Fin q → Euc d → ℝ} {R : Fin q' ↪ Fin q}
    (f θ η : Euc d → ℝ) :
    galerkinDiscreteSol Ω Γη μη a Φ R f θ η - galerkinDiscreteSol Ω Γη μη a Φ R (-f) θ η =
      (2 : ℝ) • discreteSolFromCoeffs Ω Γη μη a Φ (l2ProjCoeffs Ω Φ f) (l2ProjFun Ω Φ θ) 0 := by
  have hload : l2LoadVec Ω Φ (-f) = -l2LoadVec Ω Φ f := by
    ext i
    simpa only [l2LoadVec_apply, Pi.neg_apply, neg_one_smul, neg_one_mul] using
      l2Inner_smul_left Ω (-1) f (Φ i)
  have hproj : l2ProjCoeffs Ω Φ (-f) = -l2ProjCoeffs Ω Φ f := by
    rw [l2ProjCoeffs, l2ProjCoeffs, hload, Matrix.mulVec_neg]
  have hbulk : discreteBulkCoeff Ω a Φ (-l2ProjCoeffs Ω Φ f) (l2ProjFun Ω Φ θ) =
      -discreteBulkCoeff Ω a Φ (l2ProjCoeffs Ω Φ f) (l2ProjFun Ω Φ θ) := by
    simp [discreteBulkCoeff, Matrix.mulVec_neg]
  ext y
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, galerkinDiscreteSol_apply,
    discreteSolFromCoeffs_apply, discreteSolCoeffs_def, discreteBdryCoeff_zero,
    hproj, hbulk, basisComb_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring
end GalerkinDiscreteSol

end Papers.arxiv_2209_12871
end
