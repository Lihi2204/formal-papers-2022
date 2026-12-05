module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tirthankar Bhattacharyya, Sushil Singla,
   "Sequences of operator algebras converging to odd spheres in the quantum Gromov-Hausdorff
   distance", arXiv:2211.04321, https://arxiv.org/abs/2211.04321. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2211_04321.BergmanMeasure

import PaperLib.Analysis.SeveralComplexVariables.HolomorphicAlgebra
import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Generalized Bergman Hilbert Spaces, Monomial Bases, and Reproducing Kernels

Constructs the generalized Bergman Hilbert space $\mathcal{H}_\alpha \subseteq L^2(dV_\alpha)$
on the open unit ball $B^{2d} \subset \mathbb{C}^d$ (`EuclideanSpace ℂ (Fin d)`), proves compact
point-evaluation bounds, norm closedness, completeness, and continuous point evaluation, shows that
the normalized monomials $(e_{k, \alpha})_{k : \mathrm{Fin}\,d \to \mathbb{N}}$ form a Hilbert basis
of $\mathcal{H}_\alpha$, and derives the reproducing kernel
$K_\alpha(z, w) = (1 - \langle w, z \rangle_{\mathbb{C}})^{-(\alpha + 1)}$.

## Main declarations

* `Papers.«arxiv-2211.04321».weightedBergmanSpace`, `weightedBergmanSpaceMk`, `bergmanRep`:
  generalized Bergman submodule, constructor, and canonical holomorphic representative.
* `Papers.«arxiv-2211.04321».exists_norm_bergmanRep_le_of_isCompact`,
  `isClosed_weightedBergmanSpace`, `completeSpace_weightedBergmanSpace`, `weightedBergmanEvalCLM`.
* `Papers.«arxiv-2211.04321».bergmanMonomial`, `orthonormal_bergmanMonomial`, `bergmanHilbertBasis`.
* `Papers.«arxiv-2211.04321».weightedBergmanKernel`, `hasSum_bergmanMonomial_conj_mul`,
  `weightedBergmanKernelVec`, `inner_weightedBergmanKernelVec`, `norm_weightedBergmanKernelVec`.

## Source correspondence

Formalizes `arXiv:2211.04321v2` (`main.tex`): `\label{section2}`
(`main.tex:113`) and `\label{remarks}` (`main.tex:178`, Remark 4.3).

## Formalization notes

None. All declarations in this module depend only on standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2211_04321

open Complex Filter Finset Function MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Nat Topology

/-! ### Generalized Bergman Submodule and Holomorphic Representatives -/

/-- The generalized Bergman space $\mathcal{H}_\alpha \subseteq L^2(B^{2d}, dV_\alpha)$ of
$L^2(dV_\alpha)$ classes admitting a `ℂ`-differentiable representative on `unitBall d`. -/
def weightedBergmanSpace (d : ℕ) (α : ℝ) :
    Submodule ℂ (Lp ℂ 2 (weightedBergmanMeasure d α)) where
  carrier := {u | ∃ f : EuclideanSpace ℂ (Fin d) → ℂ,
    DifferentiableOn ℂ f (unitBall d) ∧ u =ᵐ[weightedBergmanMeasure d α] f}
  zero_mem' := ⟨0, differentiableOn_const 0,
    by simpa using Lp.coeFn_zero ℂ 2 (weightedBergmanMeasure d α)⟩
  add_mem' := fun {u v} ⟨f, hf, hu⟩ ⟨g, hg, hv⟩ ↦
    ⟨f + g, hf.add hg, (Lp.coeFn_add u v).trans (hu.add hv)⟩
  smul_mem' := fun c {u} ⟨f, hf, hu⟩ ↦
    ⟨c • f, hf.const_smul c, (Lp.coeFn_smul c u).trans (hu.const_smul c)⟩
theorem weightedBergmanSpace_def (d : ℕ) (α : ℝ) :
    (weightedBergmanSpace d α : Set (Lp ℂ 2 (weightedBergmanMeasure d α))) =
      {u : Lp ℂ 2 (weightedBergmanMeasure d α) | ∃ f : EuclideanSpace ℂ (Fin d) → ℂ,
        DifferentiableOn ℂ f (unitBall d) ∧ u =ᵐ[weightedBergmanMeasure d α] f} := by rfl
@[simp, grind =] theorem mem_weightedBergmanSpace_iff {d : ℕ} {α : ℝ}
    {u : Lp ℂ 2 (weightedBergmanMeasure d α)} :
    u ∈ weightedBergmanSpace d α ↔ ∃ f : EuclideanSpace ℂ (Fin d) → ℂ,
      DifferentiableOn ℂ f (unitBall d) ∧ u =ᵐ[weightedBergmanMeasure d α] f := by rfl

/-- Construct an element of `weightedBergmanSpace d α` from a holomorphic $L^2(dV_\alpha)$
function on `unitBall d`. -/
def weightedBergmanSpaceMk {d : ℕ} {α : ℝ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (hf : DifferentiableOn ℂ f (unitBall d)) (hm : MemLp f 2 (weightedBergmanMeasure d α)) :
    weightedBergmanSpace d α := ⟨hm.toLp f, ⟨f, hf, hm.coeFn_toLp⟩⟩
theorem weightedBergmanSpaceMk_def {d : ℕ} {α : ℝ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (hf : DifferentiableOn ℂ f (unitBall d)) (hm : MemLp f 2 (weightedBergmanMeasure d α)) :
    (weightedBergmanSpaceMk f hf hm : Lp ℂ 2 (weightedBergmanMeasure d α)) = hm.toLp f := by rfl
theorem coeFn_weightedBergmanSpaceMk {d : ℕ} {α : ℝ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (hf : DifferentiableOn ℂ f (unitBall d)) (hm : MemLp f 2 (weightedBergmanMeasure d α)) :
    ((weightedBergmanSpaceMk f hf hm : weightedBergmanSpace d α) :
      Lp ℂ 2 (weightedBergmanMeasure d α)) =ᵐ[weightedBergmanMeasure d α] f := hm.coeFn_toLp
theorem norm_weightedBergmanSpaceMk {d : ℕ} {α : ℝ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (hf : DifferentiableOn ℂ f (unitBall d)) (hm : MemLp f 2 (weightedBergmanMeasure d α)) :
    ‖weightedBergmanSpaceMk f hf hm‖ = (eLpNorm f 2 (weightedBergmanMeasure d α)).toReal :=
  Lp.norm_toLp f hm

/-- Canonical holomorphic representative of `u : weightedBergmanSpace d α`, equal to a chosen
holomorphic representative on `unitBall d` and `0` outside `unitBall d`. -/
def bergmanRep {d : ℕ} {α : ℝ} (u : weightedBergmanSpace d α) (z : EuclideanSpace ℂ (Fin d)) : ℂ :=
  @ite _ (z ∈ unitBall d) (Classical.propDecidable _)
    ((mem_weightedBergmanSpace_iff.mp u.property).choose z) 0
theorem bergmanRep_def {d : ℕ} {α : ℝ} (u : weightedBergmanSpace d α)
    (z : EuclideanSpace ℂ (Fin d)) :
    bergmanRep u z = @ite _ (z ∈ unitBall d) (Classical.propDecidable _)
      ((mem_weightedBergmanSpace_iff.mp u.property).choose z) 0 := by rfl
@[simp, grind =] theorem bergmanRep_of_notMem {d : ℕ} {α : ℝ} (u : weightedBergmanSpace d α)
    {z : EuclideanSpace ℂ (Fin d)} (hz : z ∉ unitBall d) : bergmanRep u z = 0 := by
  rw [bergmanRep_def]; split_ifs; rfl
/-- `bergmanRep u` is complex-differentiable on `unitBall d`. -/
theorem differentiableOn_bergmanRep {d : ℕ} {α : ℝ} (u : weightedBergmanSpace d α) :
    DifferentiableOn ℂ (bergmanRep u) (unitBall d) := by
  refine (mem_weightedBergmanSpace_iff.mp u.property).choose_spec.1.congr fun z hz ↦ ?_
  rw [bergmanRep_def]; split_ifs; rfl
/-- `bergmanRep u` is continuous on `unitBall d`. -/
theorem continuousOn_bergmanRep {d : ℕ} {α : ℝ} (u : weightedBergmanSpace d α) :
    ContinuousOn (bergmanRep u) (unitBall d) := (differentiableOn_bergmanRep u).continuousOn
/-- `bergmanRep u` represents `u` almost everywhere wrt `weightedBergmanMeasure d α`. -/
theorem coeFn_ae_eq_bergmanRep {d : ℕ} {α : ℝ} (u : weightedBergmanSpace d α) :
    (u : Lp ℂ 2 (weightedBergmanMeasure d α)) =ᵐ[weightedBergmanMeasure d α] bergmanRep u := by
  filter_upwards [(mem_weightedBergmanSpace_iff.mp u.property).choose_spec.2,
    ae_mem_unitBall_weightedBergmanMeasure d α] with z hu hz
  rw [hu, bergmanRep_def]; split_ifs; rfl
/-- `bergmanRep u` belongs to $L^2(\mathrm{weightedBergmanMeasure}\,d\,\alpha)$. -/
theorem memLp_bergmanRep {d : ℕ} {α : ℝ} (u : weightedBergmanSpace d α) :
    MemLp (bergmanRep u) 2 (weightedBergmanMeasure d α) :=
  (Lp.memLp (u : Lp ℂ 2 (weightedBergmanMeasure d α))).ae_eq (coeFn_ae_eq_bergmanRep u)
/-- Bochner-integral formula for the Hilbert inner product on `weightedBergmanSpace d α`. -/
theorem inner_weightedBergmanSpace_eq_integral {d : ℕ} {α : ℝ} (u v : weightedBergmanSpace d α) :
    ⟪u, v⟫_ℂ =
      ∫ z, starRingEnd ℂ (bergmanRep u z) * bergmanRep v z ∂weightedBergmanMeasure d α := by
  rw [Submodule.coe_inner, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_ae_eq_bergmanRep u, coeFn_ae_eq_bergmanRep v] with z hu hv
  rw [hu, hv, RCLike.inner_apply, mul_comm]
/-- Elements of `weightedBergmanSpace d α` are determined by `bergmanRep` on `unitBall d`. -/
@[ext] theorem weightedBergmanSpace_ext {d : ℕ} {α : ℝ} {u v : weightedBergmanSpace d α}
    (h : ∀ z ∈ unitBall d, bergmanRep u z = bergmanRep v z) : u = v := by
  apply Subtype.ext; apply Lp.ext
  filter_upwards [coeFn_ae_eq_bergmanRep u, coeFn_ae_eq_bergmanRep v,
    ae_mem_unitBall_weightedBergmanMeasure d α] with z hu hv hz
    using hu.trans ((h z hz).trans hv.symm)

/-! ### Uniqueness and Linearity of Holomorphic Representatives -/

/-- `weightedBergmanMeasure d α` is absolutely continuous wrt `volume.restrict (unitBall d)`. -/
theorem weightedBergmanMeasure_absolutelyContinuous (d : ℕ) (α : ℝ) :
    weightedBergmanMeasure d α ≪ volume.restrict (unitBall d) := by
  rw [weightedBergmanMeasure_def]; exact withDensity_absolutelyContinuous _ _
/-- For $\alpha > d - 1$, `volume.restrict (unitBall d)` is absolutely continuous wrt
`weightedBergmanMeasure d α`. -/
theorem volume_restrict_unitBall_absolutelyContinuous {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α) :
    volume.restrict (unitBall d) ≪ weightedBergmanMeasure d α := by
  rw [weightedBergmanMeasure_def, funext (bergmanDensity_eq_ofReal_bergmanRealWeight d α)]
  exact MeasureTheory.absolutelyContinuous_withDensity_ofReal
    (measurable_bergmanRealWeight d α).aemeasurable
    (ae_restrict_of_forall_mem (measurableSet_unitBall d) fun _ hz ↦
      bergmanRealWeight_pos_of_mem_unitBall hdα hz)
/-- Continuous functions on `unitBall d` agreeing `dV_α`-a.e. ($\alpha > d - 1$) coincide on
`unitBall d`. -/
theorem eqOn_unitBall_of_ae_eq_continuousOn {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α)
    {f g : EuclideanSpace ℂ (Fin d) → ℂ} (hf : ContinuousOn f (unitBall d))
    (hg : ContinuousOn g (unitBall d)) (hfg : f =ᵐ[weightedBergmanMeasure d α] g) :
    EqOn f g (unitBall d) := by
  have : FiniteDimensional ℝ (EuclideanSpace ℂ (Fin d)) :=
    Module.Finite.trans ℂ (EuclideanSpace ℂ (Fin d))
  exact Measure.eqOn_open_of_ae_eq
    ((volume_restrict_unitBall_absolutelyContinuous hdα).ae_eq hfg) (isOpen_unitBall d) hf hg
/-- Holomorphic functions on `unitBall d` agreeing `dV_α`-a.e. ($\alpha > d - 1$) coincide on
`unitBall d`. -/
theorem eqOn_unitBall_of_ae_eq {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α)
    {f g : EuclideanSpace ℂ (Fin d) → ℂ} (hf : DifferentiableOn ℂ f (unitBall d))
    (hg : DifferentiableOn ℂ g (unitBall d)) (hfg : f =ᵐ[weightedBergmanMeasure d α] g) :
    EqOn f g (unitBall d) :=
  eqOn_unitBall_of_ae_eq_continuousOn hdα hf.continuousOn hg.continuousOn hfg
/-- Any holomorphic function representing `u` a.e. coincides with `bergmanRep u` on `unitBall d`. -/
theorem eqOn_bergmanRep {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α)
    {u : weightedBergmanSpace d α} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall d))
    (hu : (u : Lp ℂ 2 (weightedBergmanMeasure d α)) =ᵐ[weightedBergmanMeasure d α] f) :
    EqOn (bergmanRep u) f (unitBall d) :=
  eqOn_unitBall_of_ae_eq hdα (differentiableOn_bergmanRep u) hf
    ((coeFn_ae_eq_bergmanRep u).symm.trans hu)
@[simp, grind =] theorem bergmanRep_mk {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α)
    (f : EuclideanSpace ℂ (Fin d) → ℂ) (hf : DifferentiableOn ℂ f (unitBall d))
    (hm : MemLp f 2 (weightedBergmanMeasure d α)) {z : EuclideanSpace ℂ (Fin d)}
    (hz : z ∈ unitBall d) : bergmanRep (weightedBergmanSpaceMk f hf hm) z = f z :=
  eqOn_bergmanRep hdα hf (coeFn_weightedBergmanSpaceMk f hf hm) hz
@[simp] theorem bergmanRep_zero {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α)
    (z : EuclideanSpace ℂ (Fin d)) : bergmanRep (0 : weightedBergmanSpace d α) z = 0 := by
  by_cases hz : z ∈ unitBall d
  · exact eqOn_bergmanRep hdα (differentiableOn_const 0)
      (Lp.coeFn_zero ℂ 2 (weightedBergmanMeasure d α)) hz
  · exact bergmanRep_of_notMem 0 hz
@[simp] theorem bergmanRep_add {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α)
    (u v : weightedBergmanSpace d α) (z : EuclideanSpace ℂ (Fin d)) :
    bergmanRep (u + v) z = bergmanRep u z + bergmanRep v z := by
  by_cases hz : z ∈ unitBall d
  · exact eqOn_bergmanRep hdα ((differentiableOn_bergmanRep u).add (differentiableOn_bergmanRep v))
      ((Lp.coeFn_add u.1 v.1).trans ((coeFn_ae_eq_bergmanRep u).add (coeFn_ae_eq_bergmanRep v))) hz
  · simp [hz]
@[simp] theorem bergmanRep_smul {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α) (c : ℂ)
    (u : weightedBergmanSpace d α) (z : EuclideanSpace ℂ (Fin d)) :
    bergmanRep (c • u) z = c * bergmanRep u z := by
  by_cases hz : z ∈ unitBall d
  · exact eqOn_bergmanRep hdα ((differentiableOn_bergmanRep u).const_smul c)
      ((Lp.coeFn_smul c u.1).trans ((coeFn_ae_eq_bergmanRep u).const_smul c)) hz
  · simp [hz]
@[simp] theorem bergmanRep_neg {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α)
    (u : weightedBergmanSpace d α) (z : EuclideanSpace ℂ (Fin d)) :
    bergmanRep (-u) z = -bergmanRep u z := by
  by_cases hz : z ∈ unitBall d
  · exact eqOn_bergmanRep hdα (differentiableOn_bergmanRep u).neg
      ((Lp.coeFn_neg u.1).trans (coeFn_ae_eq_bergmanRep u).neg) hz
  · simp [hz]
@[simp] theorem bergmanRep_sub {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α)
    (u v : weightedBergmanSpace d α) (z : EuclideanSpace ℂ (Fin d)) :
    bergmanRep (u - v) z = bergmanRep u z - bergmanRep v z := by
  by_cases hz : z ∈ unitBall d
  · exact eqOn_bergmanRep hdα ((differentiableOn_bergmanRep u).sub (differentiableOn_bergmanRep v))
      ((Lp.coeFn_sub u.1 v.1).trans ((coeFn_ae_eq_bergmanRep u).sub (coeFn_ae_eq_bergmanRep v))) hz
  · simp [hz]
theorem bergmanRep_sum {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α) {ι : Type*} (s : Finset ι)
    (u : ι → weightedBergmanSpace d α) (z : EuclideanSpace ℂ (Fin d)) :
    bergmanRep (∑ i ∈ s, u i) z = ∑ i ∈ s, bergmanRep (u i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bergmanRep_zero hdα]
  | insert i s hi ih => simp [Finset.sum_insert hi, bergmanRep_add hdα, ih]

/-! ### Subball $L^2$ Bounds, Compact Pointwise Evaluation, and Completeness -/

private lemma eLpNorm_ball_le_of_sub_one_lt {d : ℕ} {α r : ℝ} (hdα : (d : ℝ) - 1 < α)
    (hr0 : 0 ≤ r) (hr1 : r < 1) {g : EuclideanSpace ℂ (Fin d) → ℂ}
    (hg : MemLp g 2 (weightedBergmanMeasure d α)) :
    eLpNorm g 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) r)) ≤
      ENNReal.ofReal (Real.sqrt ((bergmanConst d α * min 1 ((1 - r ^ 2) ^ (α - (d : ℝ))))⁻¹)) *
        eLpNorm g 2 (weightedBergmanMeasure d α) := by
  have hg_ball : MemLp g 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) r)) :=
    (memLp_volume_of_memLp_weightedBergmanMeasure_closedBall hdα hr1 hg).mono_measure
      (Measure.restrict_mono_set volume Metric.ball_subset_closedBall)
  set c : ℝ := bergmanConst d α * min 1 ((1 - r ^ 2) ^ (α - (d : ℝ)))
  have hc_pos : 0 < c := mul_pos (bergmanConst_pos_of_sub_one_lt hdα)
    (lt_min zero_lt_one (Real.rpow_pos_of_pos (by nlinarith) _))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hg_ball.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hg.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div]
  have hsub : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) r ⊆ unitBall d := fun z hz ↦
    mem_unitBall_iff.mpr ((mem_ball_zero_iff.mp hz).trans hr1)
  have hlint : (∫⁻ z in Metric.ball (0 : EuclideanSpace ℂ (Fin d)) r, ‖g z‖ₑ ^ (2 : ℝ) ∂volume) ≤
      ENNReal.ofReal c⁻¹ * ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) ∂weightedBergmanMeasure d α := by
    have hg_vol :=
      hg.aestronglyMeasurable.mono_ac (volume_restrict_unitBall_absolutelyContinuous hdα)
    rw [weightedBergmanMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
      (measurable_bergmanDensity d α).aemeasurable (hg_vol.eNorm.pow_const (2 : ℝ))]
    calc (∫⁻ z in Metric.ball (0 : EuclideanSpace ℂ (Fin d)) r, ‖g z‖ₑ ^ (2 : ℝ) ∂volume)
        ≤ ∫⁻ z in Metric.ball (0 : EuclideanSpace ℂ (Fin d)) r,
            ENNReal.ofReal c⁻¹ * (bergmanDensity d α z * ‖g z‖ₑ ^ (2 : ℝ)) ∂volume := by
          refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
          have hge :=
            bergmanRealWeight_ge_on_closedBall hdα hr0 hr1 (Metric.ball_subset_closedBall hz)
          have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal c⁻¹ * bergmanDensity d α z := by
            rw [bergmanDensity_eq_ofReal_bergmanRealWeight,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le), ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal
              ((one_le_div hc_pos).mpr hge |>.trans_eq (inv_mul_eq_div _ _).symm)
          calc ‖g z‖ₑ ^ (2 : ℝ) = 1 * ‖g z‖ₑ ^ (2 : ℝ) := (one_mul _).symm
            _ ≤ (ENNReal.ofReal c⁻¹ * bergmanDensity d α z) * ‖g z‖ₑ ^ (2 : ℝ) := by gcongr
            _ = ENNReal.ofReal c⁻¹ * (bergmanDensity d α z * ‖g z‖ₑ ^ (2 : ℝ)) := mul_assoc _ _ _
      _ = ENNReal.ofReal c⁻¹ * ∫⁻ z in Metric.ball (0 : EuclideanSpace ℂ (Fin d)) r,
            bergmanDensity d α z * ‖g z‖ₑ ^ (2 : ℝ) ∂volume :=
          lintegral_const_mul'' _ ((measurable_bergmanDensity d α).aemeasurable.restrict.mul
            (hg_ball.aestronglyMeasurable.eNorm.pow_const (2 : ℝ)))
      _ ≤ ENNReal.ofReal c⁻¹ *
            ∫⁻ z in unitBall d, bergmanDensity d α z * ‖g z‖ₑ ^ (2 : ℝ) ∂volume := by gcongr
  have hpow := (ENNReal.rpow_le_rpow hlint (by norm_num : (0 : ℝ) ≤ 2⁻¹)).trans_eq
    (ENNReal.mul_rpow_of_nonneg _ _ (by norm_num))
  rwa [show (ENNReal.ofReal c⁻¹) ^ (2⁻¹ : ℝ) = ENNReal.ofReal (Real.sqrt c⁻¹) by
    rw [Real.sqrt_eq_rpow, one_div,
      ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hc_pos.le) (by norm_num)]] at hpow
private def circleRotEquiv (d : ℕ) (θ : ℝ) :
    EuclideanSpace ℂ (Fin d) ≃L[ℂ] EuclideanSpace ℂ (Fin d) :=
  ContinuousLinearEquiv.equivOfInverse
    (Complex.exp ((θ : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d)))
    (Complex.exp (-(θ : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d)))
    (fun x ↦ by simp [smul_smul, ← Complex.exp_add])
    (fun x ↦ by simp [smul_smul, ← Complex.exp_add])
private lemma circleRotEquiv_apply (d : ℕ) (θ : ℝ) (x : EuclideanSpace ℂ (Fin d)) :
    circleRotEquiv d θ x = Complex.exp ((θ : ℂ) * Complex.I) • x := by rfl
private lemma measurePreserving_circleRotEquiv_ball (d : ℕ) (r θ : ℝ) :
    MeasurePreserving (circleRotEquiv d θ)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) r))
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) r)) := by
  have : FiniteDimensional ℝ (EuclideanSpace ℂ (Fin d)) :=
    Module.Finite.trans ℂ (EuclideanSpace ℂ (Fin d))
  let Lc : EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d) :=
    Complex.exp ((θ : ℂ) * Complex.I) • LinearMap.id
  have hdet : LinearMap.det (Lc.restrictScalars ℝ) = 1 := by
    rw [LinearMap.det_restrictScalars_eq_normSq, Complex.normSq_eq_norm_sq]
    simp [Lc, LinearMap.det_smul, Complex.norm_exp_ofReal_mul_I]
  have hm := (circleRotEquiv d θ).continuous.measurable
  have hmp : MeasurePreserving (circleRotEquiv d θ)
      (volume : Measure (EuclideanSpace ℂ (Fin d))) volume := ⟨hm, by
    change Measure.map (Lc.restrictScalars ℝ) volume = volume
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume
      (by rw [hdet]; exact one_ne_zero), hdet]; simp⟩
  have hpre : circleRotEquiv d θ ⁻¹' Metric.ball (0 : EuclideanSpace ℂ (Fin d)) r =
      Metric.ball (0 : EuclideanSpace ℂ (Fin d)) r := by
    ext x; simp [circleRotEquiv_apply, norm_smul, Complex.norm_exp_ofReal_mul_I]
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs, ← hpre,
    ← preimage_inter, hmp.measure_preimage (hs.inter measurableSet_ball).nullMeasurableSet, hpre]
private lemma integral_ball_eq_measureReal_smul {d : ℕ} {U : Set (EuclideanSpace ℂ (Fin d))}
    {f : EuclideanSpace ℂ (Fin d) → ℂ} (hf : DifferentiableOn ℂ f U)
    {z : EuclideanSpace ℂ (Fin d)} {r : ℝ} (hball : Metric.closedBall z r ⊆ U) :
    ∫ w in Metric.ball z r, f w ∂volume = volume.real (Metric.ball z r) • f z := by
  have : FiniteDimensional ℝ (EuclideanSpace ℂ (Fin d)) :=
    Module.Finite.trans ℂ (EuclideanSpace ℂ (Fin d))
  have : ProperSpace (EuclideanSpace ℂ (Fin d)) :=
    FiniteDimensional.proper ℂ (EuclideanSpace ℂ (Fin d))
  let g : EuclideanSpace ℂ (Fin d) → ℂ := fun w ↦ f (w + z)
  have hg_cb : DifferentiableOn ℂ g (Metric.closedBall (0 : EuclideanSpace ℂ (Fin d)) r) :=
    hf.comp (differentiable_id.add_const z).differentiableOn fun w hw ↦
      hball (by simpa [mem_closedBall, dist_eq_norm] using hw)
  let B0 := Metric.ball (0 : EuclideanSpace ℂ (Fin d)) r
  have hg_int : IntegrableOn g B0 volume :=
    (hg_cb.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin d)) r)).mono_set
      Metric.ball_subset_closedBall
  have : IsFiniteMeasure (volume.restrict B0) := ⟨by simp [B0, measure_ball_lt_top]⟩
  let ν : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let F : ℝ × EuclideanSpace ℂ (Fin d) → ℂ := fun p ↦ g (circleRotEquiv d p.1 p.2)
  have hrot : Continuous (fun p : ℝ × EuclideanSpace ℂ (Fin d) ↦ circleRotEquiv d p.1 p.2) :=
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).smul continuous_snd
  have hbal : ∀ w ∈ B0, ∀ c : ℂ, ‖c‖ ≤ 1 → c • w ∈ B0 := fun w hw c hc ↦ by
    rw [mem_ball_zero_iff] at hw ⊢
    exact (norm_smul c w).trans_le (mul_le_mul_of_nonneg_right hc (norm_nonneg w)) |>.trans_lt
      (by linarith)
  have hF_meas : AEStronglyMeasurable F (ν.prod (volume.restrict B0)) := by
    rw [Measure.prod_restrict]
    exact ((hg_cb.mono Metric.ball_subset_closedBall).continuousOn.comp
      (s := Ioc 0 (2 * Real.pi) ×ˢ B0) hrot.continuousOn
      fun p hp ↦ hbal p.2 hp.2 _ (Complex.norm_exp_ofReal_mul_I p.1).le).aestronglyMeasurable
      (measurableSet_Ioc.prod measurableSet_ball)
  have hmp (θ : ℝ) := measurePreserving_circleRotEquiv_ball d r θ
  have hnorm (θ : ℝ) : ∫ w, ‖F (θ, w)‖ ∂volume.restrict B0 = ∫ w in B0, ‖g w‖ ∂volume :=
    (hmp θ).integral_comp (circleRotEquiv d θ).toHomeomorph.measurableEmbedding (fun w ↦ ‖g w‖)
  have hF_int : Integrable F (ν.prod (volume.restrict B0)) := by
    rw [integrable_prod_iff hF_meas]; refine ⟨Eventually.of_forall fun θ ↦
      ((hmp θ).integrable_comp_emb
        (circleRotEquiv d θ).toHomeomorph.measurableEmbedding).mpr hg_int, ?_⟩
    simp_rw [hnorm]; exact integrable_const _
  have hfθ (θ : ℝ) : ∫ w, F (θ, w) ∂volume.restrict B0 = ∫ w in B0, g w ∂volume :=
    (hmp θ).integral_comp (circleRotEquiv d θ).toHomeomorph.measurableEmbedding g
  have hlhs : ∫ θ, (∫ w, F (θ, w) ∂volume.restrict B0) ∂ν =
      (2 * Real.pi) • ∫ w in B0, g w ∂volume := by
    simp_rw [hfθ]; rw [integral_const]; simp [ν, Real.volume_real_Ioc_of_le Real.two_pi_pos.le]
  have hslice {w : EuclideanSpace ℂ (Fin d)} (hw : w ∈ B0) :
      (2 * Real.pi)⁻¹ • ∫ θ, F (θ, w) ∂ν = g 0 := by
    let h : ℂ → ℂ := fun ζ ↦ f (ζ • w + z)
    have hh_diff : DifferentiableOn ℂ h (closure (Metric.ball (0 : ℂ) |1|)) :=
      hf.comp ((differentiable_id.smul_const w).add_const z).differentiableOn fun ξ hξ ↦ by
        have hξ1 : ‖ξ‖ ≤ 1 :=
          by simpa using mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hξ)
        refine hball ?_; rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right, norm_smul]
        exact (mul_le_mul_of_nonneg_right hξ1 (norm_nonneg w)).trans
          (by linarith [mem_ball_zero_iff.mp hw])
    have havg := hh_diff.diffContOnCl.circleAverage
    rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le] at havg
    simpa [ν, F, g, h, circleMap, circleRotEquiv_apply] using havg
  rw [TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add,
    Measure.addHaar_real_ball_center volume z r, show f z = g 0 by simp [g]]
  calc ∫ w in B0, g w ∂volume
      = (2 * Real.pi)⁻¹ • ((2 * Real.pi) • ∫ w in B0, g w ∂volume) := by
          rw [smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
    _ = (2 * Real.pi)⁻¹ • ∫ w, (∫ θ, F (θ, w) ∂ν) ∂volume.restrict B0 := by
          rw [← hlhs, ← integral_prod F hF_int, integral_prod_symm F hF_int]
    _ = volume.real B0 • g 0 := by
          have hae : (fun w ↦ (2 * Real.pi)⁻¹ • ∫ θ, F (θ, w) ∂ν)
              =ᵐ[volume.restrict B0] fun _ ↦ g 0 := by
            filter_upwards [ae_restrict_mem measurableSet_ball] with w hw using hslice hw
          rw [← integral_smul, integral_congr_ae hae, setIntegral_const]
private lemma norm_le_subball_eLpNorm {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) R))
    (hfm : MemLp f 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) R)))
    {z : EuclideanSpace ℂ (Fin d)} {δ : ℝ} (hδ : 0 < δ)
    (hcb : Metric.closedBall z δ ⊆ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) R) :
    ‖f z‖ ≤ ((volume.real (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) δ))⁻¹ *
        ((volume (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) δ)) ^ (1 / 2 : ℝ)).toReal) *
        (eLpNorm f 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) R))).toReal := by
  have : FiniteDimensional ℝ (EuclideanSpace ℂ (Fin d)) :=
    Module.Finite.trans ℂ (EuclideanSpace ℂ (Fin d))
  have : ProperSpace (EuclideanSpace ℂ (Fin d)) :=
    FiniteDimensional.proper ℂ (EuclideanSpace ℂ (Fin d))
  have hpos : 0 < volume.real (Metric.ball z δ) := Metric.measureReal_ball_pos volume z hδ
  have hl1 : ‖f z‖ ≤ (volume.real (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) δ))⁻¹ *
      ∫ w in Metric.ball z δ, ‖f w‖ ∂volume := by
    rw [← Measure.addHaar_real_ball_center volume z δ]
    calc ‖f z‖ = (volume.real (Metric.ball z δ))⁻¹ * ‖∫ w in Metric.ball z δ, f w ∂volume‖ := by
          rw [integral_ball_eq_measureReal_smul hf hcb, norm_smul, Real.norm_eq_abs,
            abs_of_pos hpos, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      _ ≤ (volume.real (Metric.ball z δ))⁻¹ * ∫ w in Metric.ball z δ, ‖f w‖ ∂volume :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hpos.le)
  have hle : volume.restrict (Metric.ball z δ) ≤
      volume.restrict (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) R) :=
    Measure.restrict_mono_set volume (Metric.ball_subset_closedBall.trans hcb)
  have hfm_δ : AEStronglyMeasurable f (volume.restrict (Metric.ball z δ)) :=
    hfm.aestronglyMeasurable.mono_measure hle
  have hbound := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two hfm_δ
  rw [show ((volume.restrict (Metric.ball z δ)) univ) ^
      (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) =
      volume (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) δ) ^ (1 / 2 : ℝ) by
    simp [Measure.addHaar_ball_center]; norm_num] at hbound
  have hone := ENNReal.toReal_mono (ENNReal.mul_ne_top hfm.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne))
    (hbound.trans (mul_le_mul (eLpNorm_mono_measure f hle) le_rfl (by positivity) (by positivity)))
  rw [ENNReal.toReal_mul] at hone; refine hl1.trans ?_
  rw [(integral_norm_eq_lintegral_eNorm hfm_δ).trans
    (congrArg ENNReal.toReal (eLpNorm_one_eq_lintegral_eNorm hfm_δ).symm), mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [mul_comm] using hone) (by positivity)

/-- Uniform compact evaluation bound on `weightedBergmanSpace d α` for $\alpha > d - 1$. -/
theorem exists_norm_bergmanRep_le_of_isCompact {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α)
    {K : Set (EuclideanSpace ℂ (Fin d))} (hK : IsCompact K) (hKU : K ⊆ unitBall d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : weightedBergmanSpace d α, ∀ z ∈ K, ‖bergmanRep u z‖ ≤ C * ‖u‖ := by
  have : ProperSpace (EuclideanSpace ℂ (Fin d)) :=
    FiniteDimensional.proper ℂ (EuclideanSpace ℂ (Fin d))
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, le_rfl, fun _ _ hz ↦ False.elim hz⟩
  obtain ⟨z₀, hz₀K, hz₀max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  have hz₀_lt : ‖z₀‖ < 1 := mem_unitBall_iff.mp (hKU hz₀K)
  let R : ℝ := (‖z₀‖ + 1) / 2
  have hR0 : 0 ≤ R := by dsimp only [R]; linarith [norm_nonneg z₀]
  have hR1 : R < 1 := by dsimp only [R]; linarith
  have hKR : K ⊆ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) R := fun z hz ↦ by
    rw [mem_ball_zero_iff]; have hle : ‖z‖ ≤ ‖z₀‖ := hz₀max hz; dsimp only [R]; linarith
  obtain ⟨δ, hδ, hδR⟩ := hK.exists_cthickening_subset_open isOpen_ball hKR
  set C₁ : ℝ := (volume.real (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) δ))⁻¹ *
    ((volume (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) δ)) ^ (1 / 2 : ℝ)).toReal
  set C₂ : ℝ := Real.sqrt ((bergmanConst d α * min 1 ((1 - R ^ 2) ^ (α - (d : ℝ))))⁻¹)
  refine ⟨C₁ * C₂, by positivity, fun u z hz ↦ ?_⟩
  have hsubR : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) R ⊆ unitBall d := fun w hw ↦
    mem_unitBall_iff.mpr ((mem_ball_zero_iff.mp hw).trans hR1)
  have hm_u := memLp_bergmanRep u
  have hm_R : MemLp (bergmanRep u) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) R)) :=
    (memLp_volume_of_memLp_weightedBergmanMeasure_closedBall hdα hR1 hm_u).mono_measure
      (Measure.restrict_mono_set volume Metric.ball_subset_closedBall)
  have hb1 := norm_le_subball_eLpNorm ((differentiableOn_bergmanRep u).mono hsubR) hm_R hδ
    ((closedBall_subset_cthickening hz δ).trans hδR)
  have htoR := (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm_u.eLpNorm_ne_top)
    (eLpNorm_ball_le_of_sub_one_lt hdα hR0 hR1 hm_u)).trans_eq (by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
        ← eLpNorm_congr_ae (coeFn_ae_eq_bergmanRep u), ← Lp.norm_def])
  exact hb1.trans ((mul_le_mul_of_nonneg_left htoR (by positivity)).trans_eq
    (mul_assoc C₁ C₂ ‖u‖).symm)
/-- Pointwise evaluation bound at $z \in B^{2d}$ for $\alpha > d - 1$. -/
theorem exists_norm_bergmanRep_le {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α)
    {z : EuclideanSpace ℂ (Fin d)} (hz : z ∈ unitBall d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : weightedBergmanSpace d α, ‖bergmanRep u z‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_norm_bergmanRep_le_of_isCompact hdα isCompact_singleton (singleton_subset_iff.mpr hz)
  exact ⟨C, hC0, fun u ↦ hC u z (mem_singleton z)⟩
private lemma uniformCauchySeqOn_of_cauchySeq_weighted {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α)
    {v : ℕ → weightedBergmanSpace d α} (hc : CauchySeq v) {K : Set (EuclideanSpace ℂ (Fin d))}
    (hK : IsCompact K) (hKU : K ⊆ unitBall d) :
    UniformCauchySeqOn (fun n ↦ bergmanRep (v n)) atTop K := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_bergmanRep_le_of_isCompact hdα hK hKU
  refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc (ε / (C + 1)) (div_pos hε (by linarith))
  refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
  have hsub := hC (v m - v n) z hz
  rw [bergmanRep_sub hdα, ← dist_eq_norm] at hsub
  calc dist (bergmanRep (v m) z) (bergmanRep (v n) z) ≤ C * ‖v m - v n‖ := hsub
    _ ≤ (C + 1) * dist (v m) (v n) := by
          rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)
/-- For $\alpha > d - 1$, `weightedBergmanSpace d α` is norm-closed in $L^2(dV_\alpha)$. -/
theorem isClosed_weightedBergmanSpace {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α) :
    IsClosed (weightedBergmanSpace d α : Set (Lp ℂ 2 (weightedBergmanMeasure d α))) := by
  have : ProperSpace (EuclideanSpace ℂ (Fin d)) :=
    FiniteDimensional.proper ℂ (EuclideanSpace ℂ (Fin d))
  refine IsSeqClosed.isClosed fun v u hv hlim ↦ ?_
  let w : ℕ → weightedBergmanSpace d α := fun n ↦ ⟨v n, hv n⟩
  have hwc : CauchySeq w :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
  let g : EuclideanSpace ℂ (Fin d) → ℂ := fun z ↦ limUnder atTop (fun n ↦ bergmanRep (w n) z)
  have hpoint : ∀ z ∈ unitBall d, Tendsto (fun n ↦ bergmanRep (w n) z) atTop (𝓝 (g z)) :=
    fun z hz ↦ ((uniformCauchySeqOn_of_cauchySeq_weighted hdα hwc isCompact_singleton
      (singleton_subset_iff.mpr hz)).cauchySeq (mem_singleton z)).tendsto_limUnder
  have hg_diff : DifferentiableOn ℂ g (unitBall d) := fun z hz ↦ by
    obtain ⟨r, hr, hcb⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp ((isOpen_unitBall d).mem_nhds hz)
    have hunif : TendstoUniformlyOn (fun n ↦ bergmanRep (w n)) g atTop (Metric.ball z r) :=
      ((uniformCauchySeqOn_of_cauchySeq_weighted hdα hwc (isCompact_closedBall z r)
        hcb).tendstoUniformlyOn_of_tendsto fun y hy ↦ hpoint y (hcb hy)).mono
        Metric.ball_subset_closedBall
    have hd_ball := hunif.differentiableOn (Eventually.of_forall fun n ↦
      (differentiableOn_bergmanRep (w n)).mono (Metric.ball_subset_closedBall.trans hcb))
      isOpen_ball
    exact (hd_ball.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableWithinAt
  obtain ⟨ns, hns, hns_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  rw [SetLike.mem_coe, mem_weightedBergmanSpace_iff]; refine ⟨g, hg_diff, ?_⟩
  filter_upwards [hns_lim, ae_all_iff.mpr fun n ↦ coeFn_ae_eq_bergmanRep (w n),
    ae_mem_unitBall_weightedBergmanMeasure d α] with z hz hzu hzU
  exact tendsto_nhds_unique hz
    (((hpoint z hzU).comp hns.tendsto_atTop).congr fun n ↦ (hzu (ns n)).symm)
/-- For $\alpha > d - 1$, `weightedBergmanSpace d α` is a complete Hilbert space. -/
theorem completeSpace_weightedBergmanSpace {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α) :
    CompleteSpace (weightedBergmanSpace d α) :=
  (isClosed_weightedBergmanSpace hdα).completeSpace_coe

/-- Continuous `ℂ`-linear point-evaluation functional on `weightedBergmanSpace d α`
($\alpha > d - 1$), sending `u` to `bergmanRep u z` (and `0` outside `unitBall d`). -/
def weightedBergmanEvalCLM {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α)
    (z : EuclideanSpace ℂ (Fin d)) : weightedBergmanSpace d α →L[ℂ] ℂ :=
  @dite _ (z ∈ unitBall d) (Classical.propDecidable _)
    (fun hz ↦ LinearMap.mkContinuous
      { toFun := fun u ↦ bergmanRep u z
        map_add' := fun u v ↦ bergmanRep_add hdα u v z
        map_smul' := fun c u ↦ by simpa using bergmanRep_smul hdα c u z }
      (exists_norm_bergmanRep_le hdα hz).choose (exists_norm_bergmanRep_le hdα hz).choose_spec.2)
    (fun _ ↦ 0)
theorem weightedBergmanEvalCLM_def {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α)
    (z : EuclideanSpace ℂ (Fin d)) (u : weightedBergmanSpace d α) :
    weightedBergmanEvalCLM hdα z u = bergmanRep u z := by
  dsimp [weightedBergmanEvalCLM]; split_ifs with hz
  · rfl
  · exact (bergmanRep_of_notMem u hz).symm
@[simp, grind =] theorem weightedBergmanEvalCLM_apply {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α)
    (z : EuclideanSpace ℂ (Fin d)) (u : weightedBergmanSpace d α) :
    weightedBergmanEvalCLM hdα z u = bergmanRep u z := weightedBergmanEvalCLM_def hdα z u
theorem weightedBergmanEvalCLM_apply_of_notMem {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α)
    {z : EuclideanSpace ℂ (Fin d)} (hz : z ∉ unitBall d) (u : weightedBergmanSpace d α) :
    weightedBergmanEvalCLM hdα z u = 0 := by
  rw [weightedBergmanEvalCLM_apply, bergmanRep_of_notMem u hz]

/-! ### Normalized Monomial Orthonormal Basis and Hilbert Basis -/

/-- Every coordinate monomial $z^k$ is complex-differentiable on `EuclideanSpace ℂ (Fin d)`. -/
theorem differentiable_monomial (d : ℕ) (k : Fin d → ℕ) : Differentiable ℂ (monomial d k) := by
  let e := (PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin d ↦ ℂ).toContinuousLinearMap
  have hcoord (i : Fin d) : Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin d) ↦ z i) :=
    ((ContinuousLinearMap.proj (R := ℂ) (ι := Fin d) i).comp e).differentiable
  rw [monomial_def]
  refine Finset.induction_on (Finset.univ : Finset (Fin d)) (by simp) fun i s hi ih ↦ ?_
  rw [show (fun z : EuclideanSpace ℂ (Fin d) ↦ ∏ x ∈ insert i s, z x ^ k x) =
      (fun z ↦ z i ^ k i) * fun z ↦ ∏ x ∈ s, z x ^ k x by ext z; simp [Finset.prod_insert hi]]
  exact ((hcoord i).pow (k i)).mul ih
/-- Every coordinate monomial $z^k$ is complex-differentiable on `unitBall d`. -/
theorem differentiableOn_monomial (d : ℕ) (k : Fin d → ℕ) :
    DifferentiableOn ℂ (monomial d k) (unitBall d) :=
  (differentiable_monomial d k).differentiableOn

/-- The normalized coordinate monomial
$e_{k, \alpha}(z) = (\mathrm{monomialNorm}\,d\,\alpha\,k)^{-1} z^k$ in
`weightedBergmanSpace d α` ($d \ge 1$, $\alpha > d - 1$). -/
def bergmanMonomial {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) - 1 < α) (k : Fin d → ℕ) :
    weightedBergmanSpace d α :=
  (((monomialNorm d α k)⁻¹ : ℝ) : ℂ) •
    weightedBergmanSpaceMk (monomial d k) (differentiableOn_monomial d k)
      (memLp_monomial_weightedBergmanMeasure hd hdα k)
theorem bergmanMonomial_def {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) - 1 < α) (k : Fin d → ℕ) :
    bergmanMonomial hd hdα k = (((monomialNorm d α k)⁻¹ : ℝ) : ℂ) •
      weightedBergmanSpaceMk (monomial d k) (differentiableOn_monomial d k)
        (memLp_monomial_weightedBergmanMeasure hd hdα k) := by rfl
@[simp, grind =] theorem bergmanRep_bergmanMonomial {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) - 1 < α) (k : Fin d → ℕ) {z : EuclideanSpace ℂ (Fin d)} (hz : z ∈ unitBall d) :
    bergmanRep (bergmanMonomial hd hdα k) z =
      (((monomialNorm d α k)⁻¹ : ℝ) : ℂ) * monomial d k z := by
  rw [bergmanMonomial_def, bergmanRep_smul hdα, bergmanRep_mk hdα _ _ _ hz]
/-- Explicit Gamma-function formula for `bergmanRep (bergmanMonomial hd hdα k) z` on
`unitBall d`. -/
theorem bergmanRep_bergmanMonomial_eq_sqrt {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) - 1 < α)
    (k : Fin d → ℕ) {z : EuclideanSpace ℂ (Fin d)} (hz : z ∈ unitBall d) :
    bergmanRep (bergmanMonomial hd hdα k) z =
      (Real.sqrt (Real.Gamma (((∑ i : Fin d, k i : ℕ) : ℝ) + α + 1) /
        ((∏ i : Fin d, ((k i)! : ℝ)) * Real.Gamma (α + 1))) : ℂ) * monomial d k z := by
  rw [bergmanRep_bergmanMonomial hd hdα k hz, monomialNorm_def, ← Real.sqrt_inv,
    monomialNormSq_def, inv_div]
/-- At integer parameter $\alpha = n \ge d$, `bergmanRep (bergmanMonomial ...)` equals
$\sqrt{\frac{(|k| + n)!}{(\prod_i k_i!)\,n!}} z^k$, matching $e_{k, n}$ in `main.tex:113`. -/
theorem bergmanRep_bergmanMonomial_nat {d n : ℕ} (hd : 0 < d) (hdn : d ≤ n) (k : Fin d → ℕ)
    {z : EuclideanSpace ℂ (Fin d)} (hz : z ∈ unitBall d) :
    bergmanRep (bergmanMonomial hd
        (by linarith [(Nat.cast_le (α := ℝ)).mpr hdn] : (d : ℝ) - 1 < (n : ℝ)) k) z =
      (Real.sqrt ((((∑ i : Fin d, k i) + n)! : ℝ) /
        ((∏ i : Fin d, ((k i)! : ℝ)) * (n ! : ℝ))) : ℂ) * monomial d k z := by
  rw [bergmanRep_bergmanMonomial hd _ k hz, monomialNorm_def, ← Real.sqrt_inv,
    monomialNormSq_nat, inv_div]
/-- The family `bergmanMonomial hd hdα` is orthonormal in `weightedBergmanSpace d α`. -/
theorem orthonormal_bergmanMonomial {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) - 1 < α) :
    Orthonormal ℂ (bergmanMonomial hd hdα) := by
  rw [orthonormal_iff_ite]; intro k l
  rw [bergmanMonomial_def, bergmanMonomial_def, Submodule.coe_inner, Submodule.coe_smul,
    Submodule.coe_smul, weightedBergmanSpaceMk_def, weightedBergmanSpaceMk_def,
    inner_smul_left, inner_smul_right, inner_toLp_monomial_weightedBergmanMeasure hd hdα k l]
  split_ifs with hkl
  · subst hkl; simp only [Complex.conj_ofReal]; norm_cast
    calc (monomialNorm d α k)⁻¹ * ((monomialNorm d α k)⁻¹ * monomialNormSq d α k)
        = (monomialNorm d α k ^ 2)⁻¹ * monomialNormSq d α k := by ring
      _ = 1 := by rw [monomialNorm_sq hdα k, inv_mul_cancel₀ (monomialNormSq_pos hdα k).ne']
  · simp

private lemma finrank_real_euclideanSpace_complex (d : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin d)) = 2 * d := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin d)),
    Complex.finrank_real_complex, finrank_euclideanSpace_fin]
/-- Radial contraction $L^2(dV_\alpha)$ bound: for $\alpha \ge d$ and $0 < r \le 1$, radial
dilation by $r$ has $L^2(dV_\alpha)$ seminorm multiplier bounded by $(r^d)^{-1}$. -/
theorem eLpNorm_comp_smul_weightedBergmanMeasure_le {d : ℕ} {α : ℝ} (hdα : (d : ℝ) ≤ α)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {h : EuclideanSpace ℂ (Fin d) → ℂ}
    (hh : AEStronglyMeasurable h (weightedBergmanMeasure d α))
    (hhr : AEStronglyMeasurable (fun z ↦ h ((r : ℂ) • z)) (weightedBergmanMeasure d α)) :
    eLpNorm (fun z ↦ h ((r : ℂ) • z)) 2 (weightedBergmanMeasure d α) ≤
      ENNReal.ofReal ((r ^ d)⁻¹) * eLpNorm h 2 (weightedBergmanMeasure d α) := by
  have : FiniteDimensional ℝ (EuclideanSpace ℂ (Fin d)) :=
    Module.Finite.trans ℂ (EuclideanSpace ℂ (Fin d))
  have hdα' : (d : ℝ) - 1 < α := by linarith
  have hsmul (z : EuclideanSpace ℂ (Fin d)) : (r : ℂ) • z = r • z := Complex.coe_smul r z
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hhr,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hh,
    ENNReal.toReal_ofNat, one_div]
  have hh_vol := hh.mono_ac (volume_restrict_unitBall_absolutelyContinuous hdα')
  have hhr_vol := hhr.mono_ac (volume_restrict_unitBall_absolutelyContinuous hdα')
  have hlint : ∫⁻ z, ‖h ((r : ℂ) • z)‖ₑ ^ (2 : ℝ) ∂weightedBergmanMeasure d α ≤
      ENNReal.ofReal ((r ^ (2 * d))⁻¹) *
        ∫⁻ w, ‖h w‖ₑ ^ (2 : ℝ) ∂weightedBergmanMeasure d α := by
    rw [weightedBergmanMeasure_def,
      lintegral_withDensity_eq_lintegral_mul₀ (measurable_bergmanDensity d α).aemeasurable
        (hhr_vol.eNorm.pow_const (2 : ℝ)),
      lintegral_withDensity_eq_lintegral_mul₀ (measurable_bergmanDensity d α).aemeasurable
        (hh_vol.eNorm.pow_const (2 : ℝ)),
      ← lintegral_indicator (measurableSet_unitBall d),
      ← lintegral_indicator (measurableSet_unitBall d)]
    have hpt : ∫⁻ z, (unitBall d).indicator
          (fun z ↦ bergmanDensity d α z * ‖h ((r : ℂ) • z)‖ₑ ^ (2 : ℝ)) z ∂volume ≤
        ∫⁻ z, (unitBall d).indicator
          (fun w ↦ bergmanDensity d α w * ‖h w‖ₑ ^ (2 : ℝ)) (r • z) ∂volume := by
      refine lintegral_mono fun z ↦ ?_
      by_cases hz : z ∈ unitBall d
      · have hrz : r • z ∈ unitBall d := by
          rw [mem_unitBall_iff] at hz ⊢; rw [norm_smul, Real.norm_of_nonneg hr0.le]
          exact (mul_le_of_le_one_left (norm_nonneg z) hr1).trans_lt hz
        rw [indicator_of_mem hz, indicator_of_mem hrz, hsmul]; gcongr
        rw [bergmanDensity_apply, bergmanDensity_apply]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (bergmanConst_nonneg hdα))
        have hz1 : ‖z‖ < 1 := mem_unitBall_iff.mp hz
        have hrz_le : ‖r • z‖ ≤ ‖z‖ := by
          rw [norm_smul, Real.norm_of_nonneg hr0.le]
          exact mul_le_of_le_one_left (norm_nonneg z) hr1
        exact Real.rpow_le_rpow (by nlinarith [norm_nonneg z])
          (by nlinarith [norm_nonneg (r • z)]) (sub_nonneg.mpr hdα)
      · rw [indicator_of_notMem hz]; exact zero_le
    refine hpt.trans_eq ?_
    let e := (Homeomorph.smul (isUnit_iff_ne_zero.mpr hr0.ne').unit
      (α := EuclideanSpace ℂ (Fin d))).toMeasurableEquiv
    have hmap : Measure.map e volume = ENNReal.ofReal ((r ^ (2 * d))⁻¹) •
        (volume : Measure (EuclideanSpace ℂ (Fin d))) := by
      change Measure.map (fun z : EuclideanSpace ℂ (Fin d) ↦ r • z) volume = _
      rw [Measure.map_addHaar_smul volume hr0.ne', finrank_real_euclideanSpace_complex d,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr0.le _))]
    calc ∫⁻ z, (unitBall d).indicator
            (fun w ↦ bergmanDensity d α w * ‖h w‖ₑ ^ (2 : ℝ)) (r • z) ∂volume
        = ∫⁻ z, (unitBall d).indicator
            (fun w ↦ bergmanDensity d α w * ‖h w‖ₑ ^ (2 : ℝ)) (e z) ∂volume := rfl
      _ = ENNReal.ofReal ((r ^ (2 * d))⁻¹) * ∫⁻ w, (unitBall d).indicator
            (bergmanDensity d α * fun x ↦ ‖h x‖ₑ ^ (2 : ℝ)) w ∂volume := by
          rw [← lintegral_map_equiv (μ := volume) _ e, hmap, lintegral_smul_measure, smul_eq_mul]
          rfl
  have hpow := (ENNReal.rpow_le_rpow hlint (by norm_num : (0 : ℝ) ≤ 2⁻¹)).trans_eq
    (ENNReal.mul_rpow_of_nonneg _ _ (by norm_num))
  have hrpow : (ENNReal.ofReal ((r ^ (2 * d))⁻¹)) ^ (2⁻¹ : ℝ) = ENNReal.ofReal ((r ^ d)⁻¹) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (pow_nonneg hr0.le _)) (by norm_num)]; congr 1
    rw [pow_mul', ← inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (inv_nonneg.mpr (pow_nonneg hr0.le _))]; norm_num
  rwa [hrpow] at hpow

/-- The span of `bergmanMonomial hd _` is dense in `weightedBergmanSpace d α` for $d \ge 1$ and
$\alpha \ge d$. -/
theorem topologicalClosure_span_bergmanMonomial {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    (Submodule.span ℂ
      (Set.range (bergmanMonomial hd (by linarith : (d : ℝ) - 1 < α)))).topologicalClosure = ⊤ := by
  have hdα' : (d : ℝ) - 1 < α := by linarith
  have : ProperSpace (EuclideanSpace ℂ (Fin d)) :=
    FiniteDimensional.proper ℂ (EuclideanSpace ℂ (Fin d))
  have : IsProbabilityMeasure (weightedBergmanMeasure d α) :=
    isProbabilityMeasure_weightedBergmanMeasure hd hdα
  rw [eq_top_iff]; intro u _
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]; intro ε hε
  let f := bergmanRep u
  have hf_hol : DifferentiableOn ℂ f (unitBall d) := differentiableOn_bergmanRep u
  have hf_mem : MemLp f 2 (weightedBergmanMeasure d α) := memLp_bergmanRep u
  obtain ⟨ψ, hψ_supp, hψ_close, hψ_cont, _⟩ :=
    hf_mem.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top
      (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < ε / 12)).ne'
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (hψ_supp.uniformContinuous_of_continuous hψ_cont) (ε / 6) (by positivity)
  have hlim_r : Tendsto (fun r : ℝ ↦ (r ^ d)⁻¹) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    simpa only [one_pow, inv_one] using
      (((continuous_pow d).tendsto (1 : ℝ)).inv₀ (by simp)).mono_left nhdsWithin_le_nhds
  have hev_r : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r ∈ Ioo (max (0 : ℝ) (1 - δ)) 1 :=
    Ioo_mem_nhdsLT (max_lt zero_lt_one (sub_lt_self 1 hδ_pos))
  obtain ⟨r, ⟨hr_lo, hr_hi⟩, hr_inv⟩ :=
    (hev_r.and (hlim_r.eventually (gt_mem_nhds one_lt_two))).exists
  have hr_pos : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr_lo
  have h1r_lt : 1 - r < δ := sub_lt_comm.mp ((le_max_right (0 : ℝ) (1 - δ)).trans_lt hr_lo)
  have hfr_hol_cb : DifferentiableOn ℂ (fun z : EuclideanSpace ℂ (Fin d) ↦ f ((r : ℂ) • z))
      (closedUnitBall d) :=
    hf_hol.comp (differentiableOn_id.const_smul (r : ℂ)) fun z hz ↦ by
      rw [mem_unitBall_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact (mul_le_of_le_one_right hr_pos.le (mem_closedUnitBall_iff.mp hz)).trans_lt hr_hi
  have hterm2 : eLpNorm (fun z ↦ ψ z - ψ ((r : ℂ) • z)) 2 (weightedBergmanMeasure d α) ≤
      ENNReal.ofReal (ε / 6) := by
    have hm2 : AEStronglyMeasurable (fun z ↦ ψ z - ψ ((r : ℂ) • z)) (weightedBergmanMeasure d α) :=
      (hψ_cont.sub (hψ_cont.comp
        ((continuous_const (y := (r : ℂ))).smul continuous_id))).aestronglyMeasurable
    have hpt : ∀ᵐ z ∂weightedBergmanMeasure d α, ‖ψ z - ψ ((r : ℂ) • z)‖ ≤ ε / 6 := by
      filter_upwards [ae_mem_unitBall_weightedBergmanMeasure d α] with z hz
      rw [← dist_eq_norm, dist_comm]; refine (hδ ?_).le
      have hsub_z : (r : ℂ) • z - z = (((r - 1 : ℝ) : ℂ)) • z := by
        calc (r : ℂ) • z - z = (r : ℂ) • z - (1 : ℂ) • z := by rw [one_smul]
          _ = (((r - 1 : ℝ) : ℂ)) • z := by rw [← sub_smul]; push_cast; rfl
      rw [dist_eq_norm, hsub_z, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (sub_neg.mpr hr_hi), neg_sub]
      exact (mul_le_of_le_one_right (sub_nonneg.mpr hr_hi.le)
        (mem_unitBall_iff.mp hz).le).trans_lt h1r_lt
    simpa [weightedBergmanMeasure_univ hd hdα] using
      eLpNorm_le_of_ae_bound (p := 2) (μ := weightedBergmanMeasure d α) hm2 hpt
  have hfr_meas : AEStronglyMeasurable (fun z ↦ f ((r : ℂ) • z)) (weightedBergmanMeasure d α) :=
    ((hfr_hol_cb.mono (unitBall_subset_closedUnitBall d)).continuousOn.aestronglyMeasurable
      (measurableSet_unitBall d)).mono_ac (weightedBergmanMeasure_absolutelyContinuous d α)
  have hterm3 : eLpNorm (fun z ↦ -((f - ψ) ((r : ℂ) • z))) 2 (weightedBergmanMeasure d α) ≤
      ENNReal.ofReal (ε / 6) := by
    change eLpNorm (-(fun z ↦ (f - ψ) ((r : ℂ) • z))) 2 (weightedBergmanMeasure d α) ≤ _
    rw [eLpNorm_neg]
    refine ((eLpNorm_comp_smul_weightedBergmanMeasure_le hdα hr_pos hr_hi.le
      (hf_mem.aestronglyMeasurable.sub hψ_cont.aestronglyMeasurable)
      (hfr_meas.sub (hψ_cont.comp ((continuous_const (y := (r : ℂ))).smul
        continuous_id)).aestronglyMeasurable)).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hr_inv.le) hψ_close)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  have hrad_close : eLpNorm (fun z ↦ f z - f ((r : ℂ) • z)) 2 (weightedBergmanMeasure d α) ≤
      ENNReal.ofReal (5 * ε / 12) := by
    let a : EuclideanSpace ℂ (Fin d) → ℂ := f - ψ
    let b : EuclideanSpace ℂ (Fin d) → ℂ := fun z ↦ ψ z - ψ ((r : ℂ) • z)
    let c : EuclideanSpace ℂ (Fin d) → ℂ := fun z ↦ -((f - ψ) ((r : ℂ) • z))
    rw [show (fun z ↦ f z - f ((r : ℂ) • z)) = (a + b) + c by ext z; simp [a, b, c, Pi.sub_apply]]
    exact ((eLpNorm_add_le (f := a + b) (g := c) (p := 2) one_le_two).trans
      (add_le_add (eLpNorm_add_le (f := a) (g := b) (p := 2) one_le_two) le_rfl)).trans
      ((add_le_add (add_le_add hψ_close hterm2) hterm3).trans_eq (by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring))
  let eL2 : EuclideanSpace ℂ (Fin d) ≃L[ℂ] (Fin d → ℂ) :=
    PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin d ↦ ℂ
  let G : Set (Fin d → ℂ) := Complex.euclideanBall (0 : Fin d → ℂ) 1
  have hG_sub : closure G ⊆ eL2.symm ⁻¹' closedUnitBall d :=
    closure_minimal (fun w hw ↦ by
      rw [Set.mem_preimage, mem_closedUnitBall_iff]
      have hw' : ∑ i : Fin d, ‖w i‖ ^ 2 < 1 := by simpa [G, Complex.mem_euclideanBall_iff] using hw
      have hsq : ‖eL2.symm w‖ ^ 2 < 1 := by rw [EuclideanSpace.norm_sq_eq]; exact hw'
      nlinarith [norm_nonneg (eL2.symm w)])
      ((isClosed_closedUnitBall d).preimage eL2.symm.continuous)
  let gr : (Fin d → ℂ) → ℂ := fun w ↦ f ((r : ℂ) • eL2.symm w)
  have hgr_diff_cl : DifferentiableOn ℂ gr (closure G) :=
    hfr_hol_cb.comp eL2.symm.differentiable.differentiableOn hG_sub
  obtain ⟨M, hM⟩ := (isCompact_of_isClosed_isBounded isClosed_closure
    (Complex.isBounded_euclideanBall (0 : Fin d → ℂ) 1).closure).exists_bound_of_continuousOn
    hgr_diff_cl.continuousOn
  let Gr : Complex.DomainAlg G :=
    Complex.DomainAlg.of G hgr_diff_cl.continuousOn (hgr_diff_cl.mono subset_closure) hM
  obtain ⟨p, hp⟩ := Metric.denseRange_iff.mp
    (Complex.denseRange_mvPolynomial_domainAlg_euclideanBall d) Gr (ε / 2) (half_pos hε)
  let vp : weightedBergmanSpace d α := ∑ m ∈ p.support,
    (p.coeff m * (monomialNorm d α (fun i ↦ m i) : ℂ)) • bergmanMonomial hd hdα' (fun i ↦ m i)
  have hvp_mem : vp ∈ Submodule.span ℂ (Set.range (bergmanMonomial hd hdα')) :=
    Submodule.sum_mem _ fun m _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun i ↦ m i, rfl⟩)
  have hvp_eval : ∀ z ∈ unitBall d, bergmanRep vp z = MvPolynomial.eval (fun i ↦ z i) p := by
    intro z hz; rw [bergmanRep_sum hdα', MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [bergmanRep_smul hdα', bergmanRep_bergmanMonomial hd hdα' _ hz, monomial_apply]
    have hprod : (∏ i ∈ m.support, z i ^ m i) = ∏ i : Fin d, z i ^ m i :=
      Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
    have hnorm_ne : (monomialNorm d α (fun i ↦ m i) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (monomialNorm_pos hdα' _).ne'
    rw [hprod]; push_cast
    calc p.coeff m * (monomialNorm d α (fun i ↦ m i) : ℂ) *
          ((monomialNorm d α (fun i ↦ m i) : ℂ)⁻¹ * ∏ i : Fin d, z i ^ m i)
        = p.coeff m * ((monomialNorm d α (fun i ↦ m i) : ℂ) *
            (monomialNorm d α (fun i ↦ m i) : ℂ)⁻¹) * ∏ i : Fin d, z i ^ m i := by ring
      _ = p.coeff m * ∏ i : Fin d, z i ^ m i := by rw [mul_inv_cancel₀ hnorm_ne, mul_one]
  have hpoly_close : eLpNorm (fun z ↦ f ((r : ℂ) • z) - bergmanRep vp z) 2
      (weightedBergmanMeasure d α) ≤ ENNReal.ofReal (ε / 2) := by
    have hm_sub : AEStronglyMeasurable (fun z ↦ f ((r : ℂ) • z) - bergmanRep vp z)
        (weightedBergmanMeasure d α) := hfr_meas.sub (memLp_bergmanRep vp).aestronglyMeasurable
    have hpt : ∀ᵐ z ∂weightedBergmanMeasure d α, ‖f ((r : ℂ) • z) - bergmanRep vp z‖ ≤ ε / 2 := by
      filter_upwards [ae_mem_unitBall_weightedBergmanMeasure d α] with z hz
      have hwG : eL2 z ∈ closure G := subset_closure (by
        rw [Complex.mem_euclideanBall_iff]
        have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [mem_unitBall_iff.mp hz, norm_nonneg z]
        simpa [eL2, EuclideanSpace.norm_sq_eq] using hsq)
      let zG : closure G := ⟨eL2 z, hwG⟩
      let hGb := Complex.isBounded_euclideanBall (0 : Fin d → ℂ) 1
      let P := MvPolynomial.aeval (R := ℂ) (Complex.DomainAlg.coord hGb) p
      let ev : Complex.DomainAlg G →ₐ[ℂ] ℂ :=
        { toFun := fun q ↦ q.1 zG, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
          map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
          commutes' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one] }
      have haeval : P.1 zG = MvPolynomial.eval (eL2 z) p := by
        change ev (MvPolynomial.aeval (R := ℂ) (Complex.DomainAlg.coord hGb) p) = _
        rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]; rfl
      have hdiff_eq : f ((r : ℂ) • z) - bergmanRep vp z = (Gr - P).1 zG := by
        rw [Subalgebra.coe_sub, FunLike.coe_sub, Pi.sub_apply, Complex.DomainAlg.of_apply,
          haeval, hvp_eval z hz]
        dsimp only [gr, zG]; rw [eL2.symm_apply_apply]; rfl
      rw [hdiff_eq]
      have hle2 : ‖Gr - P‖ ≤ ε / 2 := by rw [← dist_eq_norm]; exact hp.le
      exact (BoundedContinuousFunction.norm_coe_le_norm (Gr - P).1 zG).trans hle2
    simpa [weightedBergmanMeasure_univ hd hdα] using
      eLpNorm_le_of_ae_bound (p := 2) (μ := weightedBergmanMeasure d α) hm_sub hpt
  refine ⟨vp, hvp_mem, ?_⟩
  have hae_tot : ((u.1 - vp.1 : Lp ℂ 2 (weightedBergmanMeasure d α)) :
      EuclideanSpace ℂ (Fin d) → ℂ) =ᵐ[weightedBergmanMeasure d α]
      (fun z ↦ f z - f ((r : ℂ) • z)) + fun z ↦ f ((r : ℂ) • z) - bergmanRep vp z := by
    filter_upwards [Lp.coeFn_sub u.1 vp.1, coeFn_ae_eq_bergmanRep u,
      coeFn_ae_eq_bergmanRep vp] with z hsub hu hvp
    rw [hsub, Pi.sub_apply, Pi.add_apply, hu, hvp]; ring
  have htot : eLpNorm ((fun z ↦ f z - f ((r : ℂ) • z)) +
      fun z ↦ f ((r : ℂ) • z) - bergmanRep vp z) 2 (weightedBergmanMeasure d α) ≤
      ENNReal.ofReal (11 * ε / 12) :=
    ((eLpNorm_add_le
      (f := fun z ↦ f z - f ((r : ℂ) • z)) (g := fun z ↦ f ((r : ℂ) • z) - bergmanRep vp z)
      (p := 2) (μ := weightedBergmanMeasure d α) one_le_two).trans
      (add_le_add hrad_close hpoly_close)).trans_eq (by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring)
  change dist u.1 vp.1 < ε; rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hae_tot]
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top htot).trans_eq
    (ENNReal.toReal_ofReal (by positivity))).trans_lt (by linarith)

/-- Orthonormal Hilbert basis `(e_{k, α})_{k : Fin d → ℕ}` of `weightedBergmanSpace d α` for
$d \ge 1$ and $\alpha \ge d$. -/
def bergmanHilbertBasis {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    HilbertBasis (Fin d → ℕ) ℂ (weightedBergmanSpace d α) :=
  have : CompleteSpace (weightedBergmanSpace d α) :=
    completeSpace_weightedBergmanSpace (by linarith)
  HilbertBasis.mk (orthonormal_bergmanMonomial hd (by linarith))
    (topologicalClosure_span_bergmanMonomial hd hdα).ge
theorem bergmanHilbertBasis_def {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    (bergmanHilbertBasis hd hdα : (Fin d → ℕ) → weightedBergmanSpace d α) =
      bergmanMonomial hd (by linarith) := by
  have : CompleteSpace (weightedBergmanSpace d α) :=
    completeSpace_weightedBergmanSpace (by linarith)
  exact HilbertBasis.coe_mk (orthonormal_bergmanMonomial hd (by linarith))
    (topologicalClosure_span_bergmanMonomial hd hdα).ge
@[simp, grind =] theorem bergmanHilbertBasis_apply {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) (k : Fin d → ℕ) :
    bergmanHilbertBasis hd hdα k = bergmanMonomial hd (by linarith) k :=
  congrFun (bergmanHilbertBasis_def hd hdα) k
/-- `weightedBergmanSpace d α` is infinite-dimensional over `ℂ` for $d \ge 1$, $\alpha > d - 1$. -/
theorem not_finiteDimensional_weightedBergmanSpace {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) - 1 < α) : ¬ FiniteDimensional ℂ (weightedBergmanSpace d α) := by
  intro hfin; let ι : ℕ → Fin d → ℕ := fun m i ↦ if i = ⟨0, hd⟩ then m else 0
  have hinj : Function.Injective ι := fun m₁ m₂ hm ↦ by simpa [ι] using congrFun hm ⟨0, hd⟩
  have hli : LinearIndependent ℂ (bergmanMonomial hd hdα ∘ ι) :=
    (orthonormal_bergmanMonomial hd hdα).linearIndependent.comp ι hinj
  have : Finite ℕ := Module.Finite.finite_basis (Module.Basis.span hli)
  exact not_finite ℕ
/-- `weightedBergmanSpace d α` is separable for $d \ge 1$, $\alpha \ge d$. -/
theorem separableSpace_weightedBergmanSpace {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    SeparableSpace (weightedBergmanSpace d α) := by
  have : CompleteSpace (weightedBergmanSpace d α) :=
    completeSpace_weightedBergmanSpace (by linarith)
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  have : SeparableSpace (lp (fun _ : Fin d → ℕ ↦ ℂ) 2) := lp.separableSpace ENNReal.ofNat_ne_top
  let b := bergmanHilbertBasis hd hdα
  exact b.repr.symm.surjective.denseRange.separableSpace b.repr.symm.continuous

/-! ### Reproducing Kernel and Reproducing Identity -/

/-- The weighted Bergman reproducing kernel
$K_\alpha(z, w) = (1 - \langle w, z \rangle_{\mathbb{C}})^{-(\alpha + 1)}$. -/
def weightedBergmanKernel (d : ℕ) (α : ℝ) (z w : EuclideanSpace ℂ (Fin d)) : ℂ :=
  (1 - ⟪w, z⟫_ℂ) ^ (-(α + 1 : ℂ))
theorem weightedBergmanKernel_def (d : ℕ) (α : ℝ) :
    weightedBergmanKernel d α = fun z w ↦ (1 - ⟪w, z⟫_ℂ) ^ (-(α + 1 : ℂ)) := by rfl
@[simp, grind =] theorem weightedBergmanKernel_apply (d : ℕ) (α : ℝ)
    (z w : EuclideanSpace ℂ (Fin d)) :
    weightedBergmanKernel d α z w = (1 - ⟪w, z⟫_ℂ) ^ (-(α + 1 : ℂ)) := by rfl
/-- For $z \in \overline{B}^{2d}$ and $w \in B^{2d}$, $1 - \langle w, z \rangle_{\mathbb{C}}$
lies in `Complex.slitPlane`. -/
theorem one_sub_inner_mem_slitPlane_of_closedUnitBall {d : ℕ} {z w : EuclideanSpace ℂ (Fin d)}
    (hz : z ∈ closedUnitBall d) (hw : w ∈ unitBall d) : 1 - ⟪w, z⟫_ℂ ∈ Complex.slitPlane := by
  refine Complex.ball_one_subset_slitPlane ?_
  rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
  exact (norm_inner_le_norm w z).trans_lt (by
    nlinarith [norm_nonneg w, norm_nonneg z, mem_closedUnitBall_iff.mp hz, mem_unitBall_iff.mp hw])
/-- For $z, w \in B^{2d}$, $1 - \langle w, z \rangle_{\mathbb{C}}$ lies in `Complex.slitPlane`. -/
theorem one_sub_inner_mem_slitPlane {d : ℕ} {z w : EuclideanSpace ℂ (Fin d)}
    (hz : z ∈ unitBall d) (hw : w ∈ unitBall d) : 1 - ⟪w, z⟫_ℂ ∈ Complex.slitPlane :=
  one_sub_inner_mem_slitPlane_of_closedUnitBall (unitBall_subset_closedUnitBall d hz) hw
/-- For $z, w \in B^{2d}$, $1 - \langle w, z \rangle_{\mathbb{C}} \ne 0$. -/
theorem one_sub_inner_ne_zero {d : ℕ} {z w : EuclideanSpace ℂ (Fin d)}
    (hz : z ∈ unitBall d) (hw : w ∈ unitBall d) : (1 - ⟪w, z⟫_ℂ : ℂ) ≠ 0 :=
  Complex.slitPlane_ne_zero (one_sub_inner_mem_slitPlane hz hw)
/-- At integer parameter $\alpha = n$, `weightedBergmanKernel d n z w` equals
$1 / (1 - \langle w, z \rangle_{\mathbb{C}})^{n + 1}$, matching $K_n(z, w)$ in `main.tex:113`. -/
theorem weightedBergmanKernel_nat (d n : ℕ) (z w : EuclideanSpace ℂ (Fin d)) :
    weightedBergmanKernel d (n : ℝ) z w = 1 / (1 - ⟪w, z⟫_ℂ) ^ (n + 1) := by
  rw [weightedBergmanKernel_apply,
    show -((n : ℝ) + 1 : ℂ) = -(((n + 1 : ℕ) : ℂ)) by push_cast; ring,
    Complex.cpow_neg, Complex.cpow_natCast, one_div]
theorem weightedBergmanKernel_nat_eq_inv_pow (d n : ℕ) (z w : EuclideanSpace ℂ (Fin d)) :
    weightedBergmanKernel d (n : ℝ) z w = (1 - ⟪w, z⟫_ℂ)⁻¹ ^ (n + 1) := by
  rw [weightedBergmanKernel_nat, one_div, inv_pow]

private lemma multinomial_inv_monomialNormSq {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α)
    {k : Fin d → ℕ} {m : ℕ} (hk : k ∈ Finset.piAntidiag Finset.univ m) :
    (monomialNormSq d α k)⁻¹ =
      (Real.Gamma ((α + 1) + (m : ℝ)) / (Real.Gamma (α + 1) * (m ! : ℝ))) *
        (Nat.multinomial Finset.univ k : ℝ) := by
  have hk_sum : ∑ i : Fin d, k i = m := (Finset.mem_piAntidiag.mp hk).1
  have hmult : ((∏ i : Fin d, ((k i)! : ℝ)) : ℝ) * (Nat.multinomial Finset.univ k : ℝ) =
      (m ! : ℝ) := by
    exact_mod_cast (Nat.multinomial_spec Finset.univ k).trans (congrArg Nat.factorial hk_sum)
  have hprod_ne : (∏ i : Fin d, ((k i)! : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (k i))).ne'
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hmn_ne : (Nat.multinomial Finset.univ k : ℝ) ≠ 0 := fun h0 ↦
    hm_ne (by rw [← hmult, h0, mul_zero])
  have hg_ne : Real.Gamma (α + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) d])).ne'
  rw [monomialNormSq_def, inv_div, hk_sum,
    show (m : ℝ) + α + 1 = (α + 1) + (m : ℝ) by ring, ← hmult]
  field_simp [hprod_ne, hg_ne, hmn_ne]
private lemma sum_piAntidiag_monomial_conj_mul {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α)
    (z w : EuclideanSpace ℂ (Fin d)) (m : ℕ) :
    (∑ k ∈ Finset.piAntidiag Finset.univ m,
        ((monomialNormSq d α k)⁻¹ : ℂ) * (starRingEnd ℂ (monomial d k w) * monomial d k z)) =
      ((Real.Gamma ((α + 1) + (m : ℝ)) / (Real.Gamma (α + 1) * (m ! : ℝ)) : ℝ) : ℂ) *
        ⟪w, z⟫_ℂ ^ m := by
  have hinner : ⟪w, z⟫_ℂ = ∑ i : Fin d, starRingEnd ℂ (w i) * z i := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, mul_comm]
  rw [hinner, Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hmon : starRingEnd ℂ (monomial d k w) * monomial d k z =
      ∏ i : Fin d, (starRingEnd ℂ (w i) * z i) ^ k i := by
    rw [monomial_apply, monomial_apply, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, mul_pow]
  rw [← Complex.ofReal_inv, multinomial_inv_monomialNormSq hdα hk, hmon]; push_cast; ring
private lemma sum_piAntidiag_norm_monomial {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α)
    (z w : EuclideanSpace ℂ (Fin d)) (m : ℕ) :
    (∑ k ∈ Finset.piAntidiag Finset.univ m,
        (monomialNormSq d α k)⁻¹ * ‖starRingEnd ℂ (monomial d k w) * monomial d k z‖) =
      (Real.Gamma ((α + 1) + (m : ℝ)) / (Real.Gamma (α + 1) * (m ! : ℝ))) *
        (∑ i : Fin d, ‖w i‖ * ‖z i‖) ^ m := by
  rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hnorm : ‖starRingEnd ℂ (monomial d k w) * monomial d k z‖ =
      ∏ i : Fin d, (‖w i‖ * ‖z i‖) ^ k i := by
    rw [norm_mul, RCLike.norm_conj, norm_monomial, norm_monomial, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (mul_pow _ _ _).symm
  rw [multinomial_inv_monomialNormSq hdα hk, hnorm]; ring

/-- Orthonormal monomial expansion of the reproducing kernel for $d \ge 1$, $\alpha > d - 1$,
and $z, w \in B^{2d}$. -/
theorem hasSum_bergmanMonomial_conj_mul {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) - 1 < α)
    {z w : EuclideanSpace ℂ (Fin d)} (hz : z ∈ unitBall d) (hw : w ∈ unitBall d) :
    HasSum (fun k : Fin d → ℕ ↦
        starRingEnd ℂ (bergmanRep (bergmanMonomial hd hdα k) w) *
          bergmanRep (bergmanMonomial hd hdα k) z)
      (weightedBergmanKernel d α z w) := by
  let term : (Fin d → ℕ) → ℂ := fun k ↦
    ((monomialNormSq d α k)⁻¹ : ℂ) * (starRingEnd ℂ (monomial d k w) * monomial d k z)
  have hterm_eq : (fun k : Fin d → ℕ ↦
      starRingEnd ℂ (bergmanRep (bergmanMonomial hd hdα k) w) *
        bergmanRep (bergmanMonomial hd hdα k) z) = term := by
    ext k
    rw [bergmanRep_bergmanMonomial hd hdα k hw, bergmanRep_bergmanMonomial hd hdα k hz,
      map_mul, Complex.conj_ofReal]
    have hsq : (((monomialNorm d α k)⁻¹ : ℝ) : ℂ) * (((monomialNorm d α k)⁻¹ : ℝ) : ℂ) =
        ((monomialNormSq d α k)⁻¹ : ℂ) := by
      norm_cast; rw [← sq, inv_pow, monomialNorm_sq hdα k]
    dsimp only [term]
    calc (((monomialNorm d α k)⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (monomial d k w) *
          ((((monomialNorm d α k)⁻¹ : ℝ) : ℂ) * monomial d k z)
        = ((((monomialNorm d α k)⁻¹ : ℝ) : ℂ) * (((monomialNorm d α k)⁻¹ : ℝ) : ℂ)) *
            (starRingEnd ℂ (monomial d k w) * monomial d k z) := by ring
      _ = ((monomialNormSq d α k)⁻¹ : ℂ) * (starRingEnd ℂ (monomial d k w) * monomial d k z) := by
          rw [hsq]
  rw [hterm_eq]
  let e : (Σ m : ℕ, ↥(Finset.piAntidiag (Finset.univ : Finset (Fin d)) m)) ≃ (Fin d → ℕ) :=
    (Equiv.sigmaCongrRight fun m : ℕ ↦
      Equiv.subtypeEquivRight fun k : Fin d → ℕ ↦ by simp [Finset.mem_piAntidiag]).trans
      (Equiv.sigmaFiberEquiv fun k : Fin d → ℕ ↦ ∑ i : Fin d, k i)
  have ha_pos : 0 < α + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  let t : ℝ := ∑ i : Fin d, ‖w i‖ * ‖z i‖
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have ht1 : t < 1 := by
    have hcs : t ^ 2 ≤ ‖w‖ ^ 2 * ‖z‖ ^ 2 := by
      simpa only [t, EuclideanSpace.norm_sq_eq] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin d ↦ ‖w i‖) (fun i : Fin d ↦ ‖z i‖)
    have hw2 : ‖w‖ ^ 2 < 1 := by nlinarith [mem_unitBall_iff.mp hw, norm_nonneg w]
    have hz2 : ‖z‖ ^ 2 < 1 := by nlinarith [mem_unitBall_iff.mp hz, norm_nonneg z]
    have hprod : ‖w‖ ^ 2 * ‖z‖ ^ 2 < 1 := by nlinarith [sq_nonneg ‖w‖, sq_nonneg ‖z‖]
    nlinarith
  have hsummable_norm :
      Summable (fun p : Σ m : ℕ, ↥(Finset.piAntidiag (Finset.univ : Finset (Fin d)) m) ↦
        ‖term (e p)‖) := by
    rw [summable_sigma_of_nonneg fun _ ↦ norm_nonneg _]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    have htsum_eq : (fun m : ℕ ↦
          ∑' y : ↥(Finset.piAntidiag (Finset.univ : Finset (Fin d)) m), ‖term (e ⟨m, y⟩)‖) =
        fun m : ℕ ↦ (Real.Gamma ((α + 1) + (m : ℝ)) / (Real.Gamma (α + 1) * (m ! : ℝ))) *
          t ^ m := by
      ext m
      rw [tsum_fintype, ← sum_piAntidiag_norm_monomial hdα z w m,
        ← Finset.sum_coe_sort (Finset.piAntidiag (Finset.univ : Finset (Fin d)) m)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change ‖term x.1‖ = _; dsimp only [term]
      rw [← Complex.ofReal_inv, norm_mul,
        Complex.norm_of_nonneg (inv_nonneg.mpr (monomialNormSq_pos hdα x.1).le)]
    rw [htsum_eq]; exact (Real.hasSum_negBinom ha_pos ht0 ht1).summable
  rw [← e.hasSum_iff, weightedBergmanKernel_apply]
  have hneg := Complex.hasSum_negBinom ha_pos (z := ⟪w, z⟫_ℂ)
    ((norm_inner_le_norm w z).trans_lt
      (by nlinarith [norm_nonneg w, norm_nonneg z, mem_unitBall_iff.mp hw, mem_unitBall_iff.mp hz]))
  rw [show ((α + 1 : ℝ) : ℂ) = (α + 1 : ℂ) by push_cast; rfl] at hneg
  refine HasSum.sigma_of_hasSum hneg (fun m ↦ ?_) (Summable.of_norm hsummable_norm)
  rw [← sum_piAntidiag_monomial_conj_mul hdα z w m,
    ← Finset.sum_coe_sort (Finset.piAntidiag (Finset.univ : Finset (Fin d)) m) term]
  exact hasSum_fintype _

/-- For $w \in B^{2d}$, `z ↦ weightedBergmanKernel d α z w` is complex-differentiable on
`closedUnitBall d`. -/
theorem differentiableOn_weightedBergmanKernel_left_closedUnitBall {d : ℕ} (α : ℝ)
    {w : EuclideanSpace ℂ (Fin d)} (hw : w ∈ unitBall d) :
    DifferentiableOn ℂ (fun z ↦ weightedBergmanKernel d α z w) (closedUnitBall d) := fun z hz ↦
  (((differentiable_const 1).sub (innerSL ℂ w).differentiable).differentiableOn z hz).cpow_const
    (one_sub_inner_mem_slitPlane_of_closedUnitBall hz hw)
theorem differentiableOn_weightedBergmanKernel_left {d : ℕ} (α : ℝ)
    {w : EuclideanSpace ℂ (Fin d)} (hw : w ∈ unitBall d) :
    DifferentiableOn ℂ (fun z ↦ weightedBergmanKernel d α z w) (unitBall d) :=
  (differentiableOn_weightedBergmanKernel_left_closedUnitBall α hw).mono
    (unitBall_subset_closedUnitBall d)
theorem memLp_weightedBergmanKernel_left {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) - 1 < α)
    {w : EuclideanSpace ℂ (Fin d)} (hw : w ∈ unitBall d) :
    MemLp (fun z ↦ weightedBergmanKernel d α z w) 2 (weightedBergmanMeasure d α) := by
  have : IsProbabilityMeasure (weightedBergmanMeasure d α) :=
    isProbabilityMeasure_weightedBergmanMeasure_of_sub_one_lt hd hdα
  have hcont := (differentiableOn_weightedBergmanKernel_left_closedUnitBall α hw).continuousOn
  obtain ⟨C, hC⟩ := (isCompact_closedUnitBall d).exists_bound_of_continuousOn hcont
  refine MemLp.of_bound (((hcont.mono (unitBall_subset_closedUnitBall d)).aestronglyMeasurable
    (measurableSet_unitBall d)).mono_ac (weightedBergmanMeasure_absolutelyContinuous d α)) C ?_
  filter_upwards [ae_mem_unitBall_weightedBergmanMeasure d α] with z hz
    using hC z (unitBall_subset_closedUnitBall d hz)

/-- The reproducing kernel vector $k_w \in \mathcal{H}_\alpha$ ($d \ge 1$, $\alpha \ge d$,
$w \in B^{2d}$) with holomorphic representative `z ↦ weightedBergmanKernel d α z w`. -/
def weightedBergmanKernelVec {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    {w : EuclideanSpace ℂ (Fin d)} (hw : w ∈ unitBall d) : weightedBergmanSpace d α :=
  weightedBergmanSpaceMk (fun z ↦ weightedBergmanKernel d α z w)
    (differentiableOn_weightedBergmanKernel_left α hw)
    (memLp_weightedBergmanKernel_left hd (by linarith) hw)
theorem weightedBergmanKernelVec_def {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    {w : EuclideanSpace ℂ (Fin d)} (hw : w ∈ unitBall d) :
    weightedBergmanKernelVec hd hdα hw =
      weightedBergmanSpaceMk (fun z ↦ weightedBergmanKernel d α z w)
        (differentiableOn_weightedBergmanKernel_left α hw)
        (memLp_weightedBergmanKernel_left hd (by linarith) hw) := by rfl
@[simp, grind =] theorem bergmanRep_weightedBergmanKernelVec {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) {w z : EuclideanSpace ℂ (Fin d)} (hw : w ∈ unitBall d)
    (hz : z ∈ unitBall d) :
    bergmanRep (weightedBergmanKernelVec hd hdα hw) z = weightedBergmanKernel d α z w := by
  rw [weightedBergmanKernelVec_def, bergmanRep_mk (by linarith) _ _ _ hz]

/-- Reproducing property of `weightedBergmanKernelVec` in inner-product form:
$\langle k_w, u \rangle_{\mathcal{H}_\alpha} = (\mathrm{bergmanRep}\,u)(w)$. -/
theorem inner_weightedBergmanKernelVec {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    {w : EuclideanSpace ℂ (Fin d)} (hw : w ∈ unitBall d) (u : weightedBergmanSpace d α) :
    ⟪weightedBergmanKernelVec hd hdα hw, u⟫_ℂ = bergmanRep u w := by
  have : CompleteSpace (weightedBergmanSpace d α) :=
    completeSpace_weightedBergmanSpace (by linarith)
  have hdα' : (d : ℝ) - 1 < α := by linarith
  let b := bergmanHilbertBasis hd hdα
  let rwVec : EuclideanSpace ℂ (Fin d) → weightedBergmanSpace d α := fun y ↦
    (InnerProductSpace.toDual ℂ (weightedBergmanSpace d α)).symm (weightedBergmanEvalCLM hdα' y)
  have hrw_inner (y : EuclideanSpace ℂ (Fin d)) (v : weightedBergmanSpace d α) :
      ⟪rwVec y, v⟫_ℂ = bergmanRep v y := by
    dsimp only [rwVec]; rw [InnerProductSpace.toDual_symm_apply, weightedBergmanEvalCLM_apply]
  have heq : weightedBergmanKernelVec hd hdα hw = rwVec w := by
    ext z hz; rw [bergmanRep_weightedBergmanKernelVec hd hdα hw hz]
    have h1 := b.hasSum_inner_mul_inner (rwVec z) (rwVec w)
    rw [hrw_inner z (rwVec w)] at h1
    have hterm : (fun k : Fin d → ℕ ↦ ⟪rwVec z, b k⟫_ℂ * ⟪b k, rwVec w⟫_ℂ) = fun k ↦
        starRingEnd ℂ (bergmanRep (bergmanMonomial hd hdα' k) w) *
          bergmanRep (bergmanMonomial hd hdα' k) z := by
      ext k
      rw [show b k = bergmanMonomial hd hdα' k from bergmanHilbertBasis_apply hd hdα k,
        hrw_inner z, ← inner_conj_symm (bergmanMonomial hd hdα' k) (rwVec w), hrw_inner w, mul_comm]
    rw [hterm] at h1; exact (hasSum_bergmanMonomial_conj_mul hd hdα' hz hw).unique h1
  rw [heq, hrw_inner w u]
@[simp, grind =] theorem coe_inner_weightedBergmanKernelVec {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) {w : EuclideanSpace ℂ (Fin d)} (hw : w ∈ unitBall d)
    (u : weightedBergmanSpace d α) :
    ⟪(weightedBergmanKernelVec hd hdα hw : Lp ℂ 2 (weightedBergmanMeasure d α)),
      (u : Lp ℂ 2 (weightedBergmanMeasure d α))⟫_ℂ = bergmanRep u w := by
  rw [← Submodule.coe_inner, inner_weightedBergmanKernelVec hd hdα hw u]
/-- Integral form of the reproducing property on `weightedBergmanSpace d α`. -/
theorem integral_weightedBergmanKernel_mul_bergmanRep {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) {w : EuclideanSpace ℂ (Fin d)} (hw : w ∈ unitBall d)
    (u : weightedBergmanSpace d α) :
    ∫ z, starRingEnd ℂ (weightedBergmanKernel d α z w) * bergmanRep u z
        ∂weightedBergmanMeasure d α = bergmanRep u w := by
  rw [← inner_weightedBergmanKernelVec hd hdα hw u, inner_weightedBergmanSpace_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_unitBall_weightedBergmanMeasure d α] with z hz
  rw [bergmanRep_weightedBergmanKernelVec hd hdα hw hz]
/-- Exact Hilbert norm of the reproducing kernel vector $k_w \in \mathcal{H}_\alpha$:
$\lVert k_w \rVert = (1 - \lVert w \rVert^2)^{-(\alpha + 1) / 2}$. -/
theorem norm_weightedBergmanKernelVec {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    {w : EuclideanSpace ℂ (Fin d)} (hw : w ∈ unitBall d) :
    ‖weightedBergmanKernelVec hd hdα hw‖ = (1 - ‖w‖ ^ 2) ^ (-(α + 1) / 2) := by
  set kw := weightedBergmanKernelVec hd hdα hw
  have hw1 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [mem_unitBall_iff.mp hw, norm_nonneg w]
  have hinner : ⟪kw, kw⟫_ℂ = (((1 - ‖w‖ ^ 2) ^ (-(α + 1)) : ℝ) : ℂ) := by
    rw [inner_weightedBergmanKernelVec hd hdα hw kw,
      bergmanRep_weightedBergmanKernelVec hd hdα hw hw, weightedBergmanKernel_apply,
      show ⟪w, w⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) by simp [inner_self_eq_norm_sq_to_K],
      show (1 : ℂ) - ((‖w‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      show -(α + 1 : ℂ) = ((-(α + 1) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hw1.le]
  have hsq : ‖kw‖ ^ 2 = (1 - ‖w‖ ^ 2) ^ (-(α + 1)) :=
    Complex.ofReal_injective ((by simp [inner_self_eq_norm_sq_to_K] :
      ⟪kw, kw⟫_ℂ = ((‖kw‖ ^ 2 : ℝ) : ℂ)).symm.trans hinner)
  have hrpow : ((1 - ‖w‖ ^ 2) ^ (-(α + 1) / 2)) ^ 2 = (1 - ‖w‖ ^ 2) ^ (-(α + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw1.le]; congr 1; ring
  exact (sq_eq_sq₀ (norm_nonneg kw) (Real.rpow_nonneg hw1.le _)).mp (hsq.trans hrpow.symm)

end Papers.arxiv_2211_04321
