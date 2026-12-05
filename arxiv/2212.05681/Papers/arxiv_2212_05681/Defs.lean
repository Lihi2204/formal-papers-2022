module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei A. Belyaev, Andrei A. Shkalikov,
   "Multipliers in the scale of periodic Bessel potential spaces with smoothness indices of
   different signs", arXiv:2212.05681, https://arxiv.org/abs/2212.05681. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
public import TauCeti.Analysis.Fourier.Torus.Smooth

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Circle.AddCircle
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Torus Function Spaces, Periodic Distributions, and Fourier Series

Formalizes Sections 2 and 3 of `arXiv:2212.05681` on `𝕋ⁿ = (S¹)ⁿ`: torus covering and Lebesgue
measure `torusMeasure` on `[-π, π]ⁿ`, Fréchet test space `SmoothTorus` (`𝓓(𝕋ⁿ)`), weak-* periodic
distributions `PeriodicDist` (`𝓓'(𝕋ⁿ)`), orthonormal trigonometric basis `fourierBasisFn` /
`fourierHilbertBasis`, Fourier coefficients `fourierCoeff` / `distFourierCoeff`, and Propositions
`periodic_function_Fourier_coefficients`, `periodic_distribution_Fourier_coefficients` (with
repaired `(1 + |k|)^m` polynomial growth weight), and all Section 3 remarks.
-/

public section
noncomputable section
open MeasureTheory Complex Filter Topology Set
open scoped Real ENNReal NNReal ComplexConjugate
namespace Papers.arxiv_2212_05681
variable {n : ℕ}

/-! ### Section 1: The `n`-dimensional torus, covering map, and `UnitAddTorus` bridge -/

/-- The `n`-dimensional torus `𝕋ⁿ = (S¹)ⁿ`, modeled as `Fin n → Circle`. -/
abbrev Torus (n : ℕ) : Type := Fin n → Circle
/-- The closed fundamental cube `[-π, π]ⁿ` in `EuclideanSpace ℝ (Fin n)`. -/
def piCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ Set.Icc (-Real.pi) Real.pi}
/-- The half-open fundamental cube `(-π, π]ⁿ` in `EuclideanSpace ℝ (Fin n)`. -/
def piCubeIoc (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Set.Ioc (-Real.pi) Real.pi}
theorem piCube_def (n : ℕ) :
    piCube n = {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (-Real.pi) Real.pi} := (rfl)
theorem piCubeIoc_def (n : ℕ) :
    piCubeIoc n = {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Ioc (-Real.pi) Real.pi} := (rfl)
@[simp] theorem mem_piCube {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ piCube n ↔ ∀ i, x i ∈ Set.Icc (-Real.pi) Real.pi := by rfl
@[simp] theorem mem_piCubeIoc {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ piCubeIoc n ↔ ∀ i, x i ∈ Set.Ioc (-Real.pi) Real.pi := by rfl
/-- The closed fundamental cube `piCube n` is measurable. -/
theorem measurableSet_piCube (n : ℕ) : MeasurableSet (piCube n) := by
  convert (MeasurableSet.univ_pi fun _ : Fin n ↦ measurableSet_Icc (a := -Real.pi) (b := Real.pi)
    ).preimage (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable
  ext x; simp [Pi.le_def, forall_and]
/-- The half-open fundamental cube `piCubeIoc n` is measurable. -/
theorem measurableSet_piCubeIoc (n : ℕ) : MeasurableSet (piCubeIoc n) := by
  convert (MeasurableSet.univ_pi fun _ : Fin n ↦ measurableSet_Ioc (a := -Real.pi) (b := Real.pi)
    ).preimage (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable
  ext x; simp
/-- The half-open and closed fundamental cubes agree almost everywhere for Lebesgue measure. -/
theorem piCubeIoc_ae_eq_piCube (n : ℕ) :
    (piCubeIoc n : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume] piCube n := by
  let A := Set.univ.pi fun _ : Fin n ↦ Set.Ioc (-Real.pi) Real.pi
  let B := Set.univ.pi fun _ : Fin n ↦ Set.Icc (-Real.pi) Real.pi
  have hres : (volume : Measure (Fin n → ℝ)).restrict A = volume.restrict B := by
    rw [volume_pi, Measure.restrict_pi_pi, Measure.restrict_pi_pi]
    congr 1; funext _; exact Measure.restrict_congr_set Ioc_ae_eq_Icc
  have hm : MeasurableSet (B \ A) := (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).diff
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)
  have hpi : A =ᵐ[volume] B := ae_eq_set.2
    ⟨by rw [Set.sdiff_eq_empty.2 (Set.pi_mono fun _ _ ↦ Set.Ioc_subset_Icc_self)]; simp,
     by rw [← Set.inter_eq_left.2 Set.sdiff_subset, ← Measure.restrict_apply hm, ← hres,
       Measure.restrict_apply hm]; simp⟩
  have hpre := (PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving.preimage_ae_eq hpi
  rwa [show WithLp.ofLp ⁻¹' A = piCubeIoc n by ext x; simp [A],
    show WithLp.ofLp ⁻¹' B = piCube n by ext x; simp [B, Pi.le_def, forall_and]] at hpre
/-- Restricting Lebesgue measure to `piCubeIoc n` equals restricting it to `piCube n`. -/
theorem volume_restrict_piCubeIoc_eq (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (piCubeIoc n) =
      volume.restrict (piCube n) := Measure.restrict_congr_set (piCubeIoc_ae_eq_piCube n)
/-- The exponential covering map `Π : ℝⁿ → 𝕋ⁿ`, `(x₁, …, xₙ) ↦ (e^{i x₁}, …, e^{i xₙ})`. -/
def torusCover (x : EuclideanSpace ℝ (Fin n)) : Torus n := fun i ↦ Circle.exp (x i)
theorem torusCover_def (x : EuclideanSpace ℝ (Fin n)) :
    torusCover x = fun i ↦ Circle.exp (x i) := (rfl)
@[simp] theorem torusCover_apply (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    torusCover x i = Circle.exp (x i) := (rfl)
/-- The covering map `torusCover` is continuous. -/
theorem continuous_torusCover (n : ℕ) : Continuous (torusCover (n := n)) :=
  continuous_pi fun i ↦ Circle.exp.continuous.comp (PiLp.continuous_apply 2 _ i)
/-- The covering map `torusCover` is surjective. -/
theorem surjective_torusCover (n : ℕ) : Function.Surjective (torusCover (n := n)) := fun z ↦ by
  choose θ hθ using fun i ↦ Circle.exp_surjective (z i); exact ⟨WithLp.toLp 2 θ, funext hθ⟩
/-- Pulling back a function on `𝕋ⁿ` along `Π`: `f_π(x) = f(Π(x))`. -/
def liftToRn {α : Type*} (f : Torus n → α) (x : EuclideanSpace ℝ (Fin n)) : α := f (torusCover x)
theorem liftToRn_def {α : Type*} (f : Torus n → α) (x : EuclideanSpace ℝ (Fin n)) :
    liftToRn f x = f (torusCover x) := (rfl)
@[simp] theorem liftToRn_apply {α : Type*} (f : Torus n → α) (x : EuclideanSpace ℝ (Fin n)) :
    liftToRn f x = f (torusCover x) := (rfl)
/-- The lift `liftToRn f` is `2π`-periodic in every integer lattice direction. -/
theorem liftToRn_periodic {α : Type*} (f : Torus n → α) (k : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    liftToRn f (x + WithLp.toLp 2 fun i ↦ (k i : ℝ) * (2 * Real.pi)) = liftToRn f x := by
  simp only [liftToRn_apply]; congr 1; ext1 i
  simp only [torusCover_apply, PiLp.add_apply]; rw [Circle.exp_add]
  have h1 : Circle.exp ((k i : ℝ) * (2 * Real.pi)) = 1 := by
    ext1; simpa [mul_comm, mul_left_comm, mul_assoc] using Complex.exp_int_mul_two_pi_mul_I (k i)
  rw [h1, mul_one]
/-- The canonical homeomorphism `𝕋ⁿ ≃ₜ UnitAddTorus (Fin n)` identifying `zⱼ = e^{2π i tⱼ}`. -/
def torusEquivUnitAddTorus (n : ℕ) : Torus n ≃ₜ UnitAddTorus (Fin n) :=
  Homeomorph.piCongrRight fun _ : Fin n ↦
    (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
@[simp] theorem torusEquivUnitAddTorus_apply (n : ℕ) (z : Torus n) (i : Fin n) :
    torusEquivUnitAddTorus n z i =
      (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm (z i) := (rfl)
@[simp] theorem torusEquivUnitAddTorus_symm_apply (n : ℕ) (t : UnitAddTorus (Fin n)) (i : Fin n) :
    (torusEquivUnitAddTorus n).symm t i = AddCircle.toCircle (t i) := by
  simp [torusEquivUnitAddTorus, AddCircle.homeomorphCircle_apply]
/-- On `Π(x)`, `torusEquivUnitAddTorus` divides each coordinate by `2π`. -/
@[simp] theorem torusEquivUnitAddTorus_torusCover (x : EuclideanSpace ℝ (Fin n)) :
    torusEquivUnitAddTorus n (torusCover x) =
      fun i ↦ ((x i / (2 * Real.pi) : ℝ) : UnitAddCircle) := by
  ext i; rw [torusEquivUnitAddTorus_apply, torusCover_apply]
  have : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  conv_lhs => rw [show x i = 2 * Real.pi / 1 * (x i / (2 * Real.pi)) by field_simp]
  exact AddCircle.homeomorphCircle_symm_exp one_ne_zero (x i / (2 * Real.pi))
/-- The inverse `torusEquivUnitAddTorus.symm` sends `y mod ℤⁿ` to `Π(2π y)`. -/
theorem torusEquivUnitAddTorus_symm_coe (y : Fin n → ℝ) :
    (torusEquivUnitAddTorus n).symm (fun i ↦ (y i : UnitAddCircle)) =
      torusCover (WithLp.toLp 2 fun i ↦ 2 * Real.pi * y i) := by
  ext1 i; simp [AddCircle.toCircle_apply_mk]
/-- Haar measure on `𝕋ⁿ` of total mass `(2π)ⁿ`, pushed forward from `UnitAddTorus`. -/
def torusMeasure (n : ℕ) : Measure (Torus n) := Measure.map (torusEquivUnitAddTorus n).symm
  ((ENNReal.ofReal ((2 * Real.pi) ^ n)) • (volume : Measure (UnitAddTorus (Fin n))))
theorem torusMeasure_def (n : ℕ) : torusMeasure n = Measure.map (torusEquivUnitAddTorus n).symm
    ((ENNReal.ofReal ((2 * Real.pi) ^ n)) • (volume : Measure (UnitAddTorus (Fin n)))) := (rfl)
/-- The total mass of `torusMeasure n` is `(2π)ⁿ`. -/
@[simp] theorem torusMeasure_univ (n : ℕ) :
    torusMeasure n Set.univ = ENNReal.ofReal ((2 * Real.pi) ^ n) := by
  rw [torusMeasure_def, Measure.map_apply (torusEquivUnitAddTorus n).symm.continuous.measurable
    MeasurableSet.univ, Set.preimage_univ, smul_apply, smul_eq_mul]
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin n))) := by
    rw [volume_pi]; infer_instance
  rw [measure_univ, mul_one]
instance instIsFiniteMeasureTorusMeasure (n : ℕ) : IsFiniteMeasure (torusMeasure n) where
  measure_univ_lt_top := by rw [torusMeasure_univ]; exact ENNReal.ofReal_lt_top
/-- Pushing `(2π)ⁿ • volume` along `(torusEquivUnitAddTorus n).symm` preserves `torusMeasure n`. -/
theorem measurePreserving_torusEquiv_symm (n : ℕ) :
    MeasurePreserving (torusEquivUnitAddTorus n).symm
      ((ENNReal.ofReal ((2 * Real.pi) ^ n)) • (volume : Measure (UnitAddTorus (Fin n))))
      (torusMeasure n) := ⟨(torusEquivUnitAddTorus n).symm.continuous.measurable, (rfl)⟩
/-- Pulling `torusMeasure n` back along `torusEquivUnitAddTorus n` recovers `(2π)ⁿ • volume`. -/
theorem measurePreserving_torusEquiv (n : ℕ) :
    MeasurePreserving (torusEquivUnitAddTorus n) (torusMeasure n)
      ((ENNReal.ofReal ((2 * Real.pi) ^ n)) • (volume : Measure (UnitAddTorus (Fin n)))) := by
  refine ⟨(torusEquivUnitAddTorus n).continuous.measurable, ?_⟩
  rw [torusMeasure_def, Measure.map_map (torusEquivUnitAddTorus n).continuous.measurable
    (torusEquivUnitAddTorus n).symm.continuous.measurable]; simp
/-- Integration against `torusMeasure n` equals `(2π)ⁿ` times integration on `UnitAddTorus`. -/
theorem integral_torusMeasure_eq_unitAddTorus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus n → E) :
    ∫ z, f z ∂(torusMeasure n) =
      (2 * Real.pi) ^ n • ∫ t : UnitAddTorus (Fin n), f ((torusEquivUnitAddTorus n).symm t) := by
  rw [torusMeasure_def, (torusEquivUnitAddTorus n).symm.measurableEmbedding.integral_map,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
private def measurableEquivPiCubeIoc (n : ℕ) :
    Torus n ≃ᵐ {x : EuclideanSpace ℝ (Fin n) // x ∈ piCubeIoc n} :=
  ((torusEquivUnitAddTorus n).toMeasurableEquiv.trans
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n ↦ (-1 / 2 : ℝ)))).trans
    { toFun := fun u ↦ ⟨WithLp.toLp 2 fun i ↦ 2 * Real.pi * u.1 i, fun i ↦ by
        obtain ⟨h1, h2⟩ := u.2 i; have := Real.pi_pos; constructor <;> dsimp only <;> nlinarith⟩
      invFun := fun x ↦ ⟨fun i ↦ x.1 i / (2 * Real.pi), fun i ↦ by
        obtain ⟨h1, h2⟩ := x.2 i; have hpi : 0 < 2 * Real.pi := by positivity
        exact ⟨(lt_div_iff₀ hpi).2 (by linarith), (div_le_iff₀ hpi).2 (by linarith)⟩⟩
      left_inv := fun u ↦ Subtype.ext <| funext fun i ↦
        mul_div_cancel_left₀ (u.1 i) (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      right_inv := fun x ↦ Subtype.ext <| PiLp.ext fun i ↦
        mul_div_cancel₀ (x.1 i) (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      measurable_toFun := Measurable.subtype_mk <|
        (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
          (Measurable.of_eval fun i ↦ measurable_const.mul
            ((measurable_pi_apply i).comp measurable_subtype_coe))
      measurable_invFun := Measurable.subtype_mk <| Measurable.of_eval fun i ↦
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp
          measurable_subtype_coe).div_const (2 * Real.pi) }
private theorem measurableEquivPiCubeIoc_symm_apply
    (x : {x : EuclideanSpace ℝ (Fin n) // x ∈ piCubeIoc n}) :
    (measurableEquivPiCubeIoc n).symm x = torusCover x.1 := by
  ext1 i; simp only [measurableEquivPiCubeIoc, MeasurableEquiv.trans_symm,
    MeasurableEquiv.trans_apply, UnitAddTorus.coe_symm_measurableEquivPiIoc_apply,
    Homeomorph.toMeasurableEquiv_symm_coe, torusEquivUnitAddTorus_symm_apply,
    AddCircle.toCircle_apply_mk, torusCover_apply]
  change Circle.exp (2 * Real.pi / 1 * (x.1 i / (2 * Real.pi))) = Circle.exp (x.1 i)
  congr 1; have : (2 * Real.pi : ℝ) ≠ 0 := (by positivity); field_simp
private theorem measurePreserving_measurableEquivPiCubeIoc_symm (n : ℕ) :
    MeasurePreserving (measurableEquivPiCubeIoc n).symm
      (Measure.comap Subtype.val (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (torusMeasure n) := by
  refine ⟨(measurableEquivPiCubeIoc n).symm.measurable, ?_⟩
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  let S : EuclideanSpace ℝ (Fin n) → Fin n → ℝ := fun x i ↦ x i / (2 * Real.pi)
  let Q₁ : Set (Fin n → ℝ) := {u | ∀ i, u i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)}
  let pr : (Fin n → ℝ) → UnitAddTorus (Fin n) := fun u i ↦ (u i : UnitAddCircle)
  have hS : Measurable S := Measurable.of_eval fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.div_const (2 * Real.pi)
  have hpr : Measurable pr :=
    Measurable.of_eval fun i ↦ AddCircle.measurable_mk'.comp (measurable_pi_apply i)
  have hQ₁ : MeasurableSet Q₁ := by
    convert MeasurableSet.univ_pi fun _ : Fin n ↦ measurableSet_Ioc (a := (-1 / 2 : ℝ))
      (b := -1 / 2 + 1); ext u; simp [Q₁]
  have hcomp : ((measurableEquivPiCubeIoc n).symm : _ → Torus n) =
      (torusEquivUnitAddTorus n).symm ∘ pr ∘ S ∘ Subtype.val := by
    funext x; rw [measurableEquivPiCubeIoc_symm_apply]; ext1 i
    simp only [Function.comp_apply, pr, S, torusEquivUnitAddTorus_symm_apply,
      AddCircle.toCircle_apply_mk, torusCover_apply]; congr 1; field_simp
  rw [hcomp, ← Measure.map_map (torusEquivUnitAddTorus n).symm.continuous.measurable
      (hpr.comp (hS.comp measurable_subtype_coe)), torusMeasure_def]; congr 1
  rw [← Measure.map_map hpr (hS.comp measurable_subtype_coe),
    ← Measure.map_map hS measurable_subtype_coe, map_comap_subtype_coe (measurableSet_piCubeIoc n)]
  have hS_pre : S ⁻¹' Q₁ = piCubeIoc n := by
    ext x; simp only [Set.mem_preimage, Q₁, Set.mem_ofPred_eq, S, mem_piCubeIoc, Set.mem_Ioc]
    exact forall_congr' fun i ↦
      ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith [(lt_div_iff₀ hpi).1 h1], by linarith [(div_le_iff₀ hpi).1 h2]⟩,
       fun ⟨h1, h2⟩ ↦ ⟨(lt_div_iff₀ hpi).2 (by linarith), (div_le_iff₀ hpi).2 (by linarith)⟩⟩
  have hS_vol : Measure.map S (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      (ENNReal.ofReal ((2 * Real.pi) ^ n)) • (volume : Measure (Fin n → ℝ)) := by
    rw [show S = (fun y : Fin n → ℝ ↦ (2 * Real.pi)⁻¹ • y) ∘ (@WithLp.ofLp 2 (Fin n → ℝ)) from
        funext fun x ↦ funext fun i ↦ by simp [S, div_eq_inv_mul],
      ← Measure.map_map (continuous_const_smul _).measurable (PiLp.continuous_ofLp 2 _).measurable,
      (PiLp.volume_preserving_ofLp (Fin n)).map_eq,
      Measure.map_addHaar_smul volume (inv_ne_zero hpi.ne')]
    congr 2; simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, inv_pow, inv_inv,
      abs_of_pos (pow_pos hpi n)]
  rw [← hS_pre, ← Measure.restrict_map hS hQ₁, hS_vol, Measure.restrict_smul,
    Measure.map_smul _ hpr.aemeasurable]; congr 1
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, ← map_comap_subtype_coe hQ₁,
    Measure.map_map hpr measurable_subtype_coe]
  exact (UnitAddTorus.measurePreserving_equivPiIoc (fun _ : Fin n ↦ (-1 / 2 : ℝ))).symm.map_eq
/-- Integration against `torusMeasure n` equals the Lebesgue integral over `[-π, π]ⁿ`. -/
theorem integral_torusMeasure_eq_setIntegral_piCube {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Torus n → E) :
    ∫ z, f z ∂(torusMeasure n) = ∫ x in piCube n, liftToRn f x := by
  rw [← volume_restrict_piCubeIoc_eq, ← (measurePreserving_measurableEquivPiCubeIoc_symm n).map_eq,
    integral_map_equiv (measurableEquivPiCubeIoc n).symm f,
    ← integral_subtype_comap (measurableSet_piCubeIoc n)]
  congr 1; funext x; exact congrArg f (measurableEquivPiCubeIoc_symm_apply x)
/-- The `eLpNorm` for `torusMeasure n` matches `eLpNorm` of `liftToRn f` on `[-π, π]ⁿ`. -/
theorem eLpNorm_torusMeasure_eq_set_piCube {E : Type*} [NormedAddCommGroup E] (f : Torus n → E)
    (p : ℝ≥0∞) :
    eLpNorm f p (torusMeasure n) = eLpNorm (liftToRn f) p (volume.restrict (piCube n)) := by
  rw [← volume_restrict_piCubeIoc_eq, ← (measurePreserving_measurableEquivPiCubeIoc_symm n).map_eq,
    (measurableEquivPiCubeIoc n).symm.measurableEmbedding.eLpNorm_map_measure,
    ← map_comap_subtype_coe (measurableSet_piCubeIoc n),
    (MeasurableEmbedding.subtype_coe (measurableSet_piCubeIoc n)).eLpNorm_map_measure]
  congr 1; funext x; exact congrArg f (measurableEquivPiCubeIoc_symm_apply x)
/-- `MemLp` with respect to `torusMeasure n` is equivalent to `MemLp` on `UnitAddTorus (Fin n)`. -/
theorem memLp_torusMeasure_iff_unitAddTorus {E : Type*} [NormedAddCommGroup E] {f : Torus n → E}
    {p : ℝ≥0∞} :
    MemLp f p (torusMeasure n) ↔
      MemLp (f ∘ (torusEquivUnitAddTorus n).symm) p (volume : Measure (UnitAddTorus (Fin n))) := by
  rw [torusMeasure_def, (torusEquivUnitAddTorus n).symm.measurableEmbedding.memLp_map_measure_iff]
  have hc0 : ENNReal.ofReal ((2 * Real.pi) ^ n) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul_measure ENNReal.ofReal_ne_top⟩
  have h1 := h.smul_measure (c := (ENNReal.ofReal ((2 * Real.pi) ^ n))⁻¹) (ENNReal.inv_ne_top.2 hc0)
  rwa [smul_smul, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_smul] at h1
/-- Integrability for `torusMeasure n` is equivalent to integrability on `UnitAddTorus (Fin n)`. -/
theorem integrable_torusMeasure_iff_unitAddTorus {E : Type*} [NormedAddCommGroup E]
    {f : Torus n → E} :
    Integrable f (torusMeasure n) ↔
      Integrable (f ∘ (torusEquivUnitAddTorus n).symm)
        (volume : Measure (UnitAddTorus (Fin n))) := by
  rw [← memLp_one_iff_integrable, ← memLp_one_iff_integrable]
  exact memLp_torusMeasure_iff_unitAddTorus
/-- `MemLp` for `torusMeasure n` is equivalent to `MemLp` of `liftToRn f` on `[-π, π]ⁿ`. -/
theorem memLp_torusMeasure_iff_set_piCube {E : Type*} [NormedAddCommGroup E] {f : Torus n → E}
    {p : ℝ≥0∞} :
    MemLp f p (torusMeasure n) ↔ MemLp (liftToRn f) p (volume.restrict (piCube n)) := by
  rw [← volume_restrict_piCubeIoc_eq, ← (measurePreserving_measurableEquivPiCubeIoc_symm n).map_eq,
    (measurableEquivPiCubeIoc n).symm.memLp_map_measure_iff,
    ← map_comap_subtype_coe (measurableSet_piCubeIoc n),
    (MeasurableEmbedding.subtype_coe (measurableSet_piCubeIoc n)).memLp_map_measure_iff,
    show f ∘ ⇑(measurableEquivPiCubeIoc n).symm = liftToRn f ∘ Subtype.val from
      funext fun x ↦ congrArg f (measurableEquivPiCubeIoc_symm_apply x)]

/-! ### Section 2: Smooth test functions `𝓓(𝕋ⁿ)` with Fréchet topology -/

/-- The space `𝓓(𝕋ⁿ)` of infinitely differentiable complex-valued functions on `𝕋ⁿ`. -/
structure SmoothTorus (n : ℕ) where
  /-- The underlying function on `𝕋ⁿ`. -/
  toFun : Torus n → ℂ
  /-- Smoothness of the `2π`-periodic lift `f_π : ℝⁿ → ℂ`. -/
  smooth' : ContDiff ℝ (⊤ : ℕ∞) (liftToRn toFun)
instance instFunLikeSmoothTorus (n : ℕ) : FunLike (SmoothTorus n) (Torus n) ℂ where
  coe f := f.toFun; coe_injective f g h := by cases f; cases g; congr
@[ext] theorem SmoothTorus.ext {f g : SmoothTorus n} (h : ∀ z, f z = g z) : f = g :=
  DFunLike.ext f g h
/-- The lift of a smooth function on `𝕋ⁿ` is `C^∞` on `ℝⁿ`. -/
theorem SmoothTorus.smooth (f : SmoothTorus n) : ContDiff ℝ (⊤ : ℕ∞) (liftToRn f) := f.smooth'
private def scaleToRn (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearEquiv.smulOfNeZero ℝ (Fin n → ℝ) (2 * Real.pi)
    (by positivity)).toContinuousLinearEquiv.trans
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv
private theorem opNorm_scaleToRn_symm_le_one (n : ℕ) :
    ‖((scaleToRn n).symm : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]; intro i
  change |(2 * Real.pi)⁻¹ * x i| ≤ ‖x‖
  rw [abs_mul, abs_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < 2 * Real.pi))]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi]))).trans
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x i)
private theorem opNorm_scaleToRn_le (n : ℕ) :
    ‖(scaleToRn n : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤ 2 * Real.pi * Real.sqrt n := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  rw [ContinuousLinearEquiv.coe_coe, EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt ?_).trans (Real.sqrt_sq (by positivity)).le
  calc ∑ i : Fin n, ‖scaleToRn n y i‖ ^ 2
      = ∑ i : Fin n, (2 * Real.pi) ^ 2 * ‖y i‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
        change ‖2 * Real.pi * y i‖ ^ 2 = _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity), mul_pow, Real.norm_eq_abs]
    _ ≤ ∑ _i : Fin n, (2 * Real.pi) ^ 2 * ‖y‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by gcongr; exact norm_le_pi_norm y i
    _ = (2 * Real.pi * Real.sqrt n * ‖y‖) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
private theorem unitLift_eq_liftToRn_comp_scale (f : Torus n → ℂ) :
    (fun y : Fin n → ℝ ↦ (f ∘ (torusEquivUnitAddTorus n).symm) fun i ↦ (y i : UnitAddCircle)) =
      liftToRn f ∘ scaleToRn n := funext fun y ↦ by
  simp only [Function.comp_apply, liftToRn_apply, torusEquivUnitAddTorus_symm_coe]; congr 1
private theorem liftToRn_eq_unitLift_comp_scale_symm (f : Torus n → ℂ) :
    liftToRn f =
      (fun y : Fin n → ℝ ↦ (f ∘ (torusEquivUnitAddTorus n).symm) fun i ↦ (y i : UnitAddCircle)) ∘
        (scaleToRn n).symm := by rw [unitLift_eq_liftToRn_comp_scale]; funext x; simp
/-- A smooth function on `𝕋ⁿ` is continuous. -/
theorem SmoothTorus.continuous (f : SmoothTorus n) : Continuous f := by
  have hg : f ∘ (torusEquivUnitAddTorus n).symm ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) := by
    rw [TauCeti.UnitAddTorus.mem_smoothFunctions, unitLift_eq_liftToRn_comp_scale]
    exact f.smooth.comp (scaleToRn n).contDiff
  rw [show (f : Torus n → ℂ) = (f ∘ (torusEquivUnitAddTorus n).symm) ∘ torusEquivUnitAddTorus n from
    funext fun _ ↦ by simp]
  exact (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hg).comp
    (torusEquivUnitAddTorus n).continuous
instance instContinuousMapClassSmoothTorus (n : ℕ) :
    ContinuousMapClass (SmoothTorus n) (Torus n) ℂ where map_continuous := SmoothTorus.continuous
/-- Transfer `ContDiff` along pointwise equality of the periodic lift `liftToRn f`. -/
theorem contDiff_liftToRn_of_eq {f : Torus n → ℂ} {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (h : ∀ x, liftToRn f x = g x) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (liftToRn f) := by rw [funext h]; exact hg
instance instZeroSmoothTorus (n : ℕ) : Zero (SmoothTorus n) :=
  ⟨⟨0, contDiff_liftToRn_of_eq (fun _ ↦ by simp) (contDiff_const (c := (0 : ℂ)))⟩⟩
instance instOneSmoothTorus (n : ℕ) : One (SmoothTorus n) :=
  ⟨⟨1, contDiff_liftToRn_of_eq (fun _ ↦ by simp) (contDiff_const (c := (1 : ℂ)))⟩⟩
instance instAddSmoothTorus (n : ℕ) : Add (SmoothTorus n) :=
  ⟨fun f g ↦ ⟨f + g, contDiff_liftToRn_of_eq (fun _ ↦ by simp) (f.smooth.add g.smooth)⟩⟩
instance instNegSmoothTorus (n : ℕ) : Neg (SmoothTorus n) :=
  ⟨fun f ↦ ⟨-f, contDiff_liftToRn_of_eq (fun _ ↦ by simp) f.smooth.neg⟩⟩
instance instSubSmoothTorus (n : ℕ) : Sub (SmoothTorus n) :=
  ⟨fun f g ↦ ⟨f - g, contDiff_liftToRn_of_eq (fun _ ↦ by simp) (f.smooth.sub g.smooth)⟩⟩
instance instMulSmoothTorus (n : ℕ) : Mul (SmoothTorus n) :=
  ⟨fun f g ↦ ⟨f * g, contDiff_liftToRn_of_eq (fun _ ↦ by simp) (f.smooth.mul g.smooth)⟩⟩
instance instStarSmoothTorus (n : ℕ) : Star (SmoothTorus n) :=
  ⟨fun f ↦ ⟨fun z ↦ conj (f z),
    contDiff_liftToRn_of_eq (fun _ ↦ by simp) (Complex.conjCLE.contDiff.comp f.smooth)⟩⟩
instance instSMulComplexSmoothTorus (n : ℕ) : SMul ℂ (SmoothTorus n) :=
  ⟨fun c f ↦ ⟨c • (f : Torus n → ℂ),
    contDiff_liftToRn_of_eq (fun _ ↦ by simp) (f.smooth.const_smul c)⟩⟩
instance instSMulRealSmoothTorus (n : ℕ) : SMul ℝ (SmoothTorus n) :=
  ⟨fun r f ↦ ⟨r • (f : Torus n → ℂ),
    contDiff_liftToRn_of_eq (fun _ ↦ by simp) (f.smooth.const_smul r)⟩⟩
@[simp] theorem SmoothTorus.coe_zero (z : Torus n) : ((0 : SmoothTorus n) : _ → _) z = 0 := (rfl)
@[simp] theorem SmoothTorus.coe_one (z : Torus n) : ((1 : SmoothTorus n) : _ → _) z = 1 := (rfl)
@[simp] theorem SmoothTorus.coe_add (f g : SmoothTorus n) (z) : (f + g) z = f z + g z := (rfl)
@[simp] theorem SmoothTorus.coe_neg (f : SmoothTorus n) (z) : (-f) z = -f z := (rfl)
@[simp] theorem SmoothTorus.coe_sub (f g : SmoothTorus n) (z) : (f - g) z = f z - g z := (rfl)
@[simp] theorem SmoothTorus.coe_mul (f g : SmoothTorus n) (z) : (f * g) z = f z * g z := (rfl)
@[simp] theorem SmoothTorus.coe_star (f : SmoothTorus n) (z) : (star f) z = conj (f z) := (rfl)
@[simp] theorem SmoothTorus.coe_smul (c : ℂ) (f : SmoothTorus n) (z) : (c • f) z = c * f z := (rfl)
@[simp] theorem SmoothTorus.coe_smul_real (r : ℝ) (f : SmoothTorus n) (z) :
    (r • f) z = r • f z := (rfl)
instance instCommRingSmoothTorus (n : ℕ) : CommRing (SmoothTorus n) where
  add_assoc _ _ _ := SmoothTorus.ext fun _ ↦ add_assoc _ _ _
  zero_add _ := SmoothTorus.ext fun _ ↦ zero_add _; add_zero _ := SmoothTorus.ext fun _ ↦ add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := SmoothTorus.ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := SmoothTorus.ext fun _ ↦ sub_eq_add_neg _ _
  add_comm _ _ := SmoothTorus.ext fun _ ↦ add_comm _ _
  mul_assoc _ _ _ := SmoothTorus.ext fun _ ↦ mul_assoc _ _ _
  one_mul _ := SmoothTorus.ext fun _ ↦ one_mul _; mul_one _ := SmoothTorus.ext fun _ ↦ mul_one _
  left_distrib _ _ _ := SmoothTorus.ext fun _ ↦ mul_add _ _ _
  right_distrib _ _ _ := SmoothTorus.ext fun _ ↦ add_mul _ _ _
  zero_mul _ := SmoothTorus.ext fun _ ↦ zero_mul _; mul_zero _ := SmoothTorus.ext fun _ ↦ mul_zero _
  mul_comm _ _ := SmoothTorus.ext fun _ ↦ mul_comm _ _
instance instStarRingSmoothTorus (n : ℕ) : StarRing (SmoothTorus n) where
  star_involutive _ := SmoothTorus.ext fun _ ↦ star_involutive _
  star_mul _ _ := SmoothTorus.ext fun _ ↦ by simp [mul_comm]
  star_add _ _ := SmoothTorus.ext fun _ ↦ map_add (starRingEnd ℂ) _ _
instance instModuleComplexSmoothTorus (n : ℕ) : Module ℂ (SmoothTorus n) :=
  DFunLike.coe_injective.module ℂ
    ⟨⟨DFunLike.coe, funext SmoothTorus.coe_zero⟩, fun _ _ ↦ funext (SmoothTorus.coe_add _ _)⟩
    (fun _ _ ↦ rfl)
instance instModuleRealSmoothTorus (n : ℕ) : Module ℝ (SmoothTorus n) :=
  DFunLike.coe_injective.module ℝ
    ⟨⟨DFunLike.coe, funext SmoothTorus.coe_zero⟩, fun _ _ ↦ funext (SmoothTorus.coe_add _ _)⟩
    (fun _ _ ↦ rfl)
instance instIsScalarTowerRealComplexSmoothTorus (n : ℕ) :
    IsScalarTower ℝ ℂ (SmoothTorus n) where
  smul_assoc _ _ _ := SmoothTorus.ext fun _ ↦ by simp [Complex.real_smul, mul_assoc]
@[simp] theorem SmoothTorus.coe_sum {ι : Type*} (s : Finset ι) (f : ι → SmoothTorus n)
    (z : Torus n) : (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]
/-- View a smooth function on `𝕋ⁿ` as a continuous map `C(𝕋ⁿ, ℂ)`. -/
def SmoothTorus.toContinuousMap (f : SmoothTorus n) : C(Torus n, ℂ) := ⟨f, f.continuous⟩
@[simp] theorem SmoothTorus.toContinuousMap_apply (f : SmoothTorus n) (z : Torus n) :
    f.toContinuousMap z = f z := (rfl)
/-- Every smooth function on `𝕋ⁿ` is in `L^p(𝕋ⁿ)` for every `p`. -/
theorem SmoothTorus.memLp (f : SmoothTorus n) (p : ℝ≥0∞) : MemLp f p (torusMeasure n) :=
  f.continuous.memLp_of_hasCompactSupport (.of_compactSpace _) (μ := torusMeasure n)
/-- Every smooth function on `𝕋ⁿ` is integrable for `torusMeasure n`. -/
theorem SmoothTorus.integrable (f : SmoothTorus n) : Integrable f (torusMeasure n) :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
/-- Embed a smooth function on `𝕋ⁿ` into `Lp ℂ p (torusMeasure n)`. -/
def SmoothTorus.toLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : SmoothTorus n) : Lp ℂ p (torusMeasure n) :=
  ContinuousMap.toLp (E := ℂ) p (torusMeasure n) ℂ f.toContinuousMap
/-- The `Lp` representative of a smooth function agrees with it almost everywhere. -/
theorem SmoothTorus.coeFn_toLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : SmoothTorus n) :
    (f.toLp p : Torus n → ℂ) =ᵐ[torusMeasure n] f :=
  ContinuousMap.coeFn_toLp (torusMeasure n) f.toContinuousMap
@[simp] theorem SmoothTorus.toLp_add (p : ℝ≥0∞) [Fact (1 ≤ p)] (f g : SmoothTorus n) :
    (f + g).toLp p = f.toLp p + g.toLp p :=
  map_add (ContinuousMap.toLp (E := ℂ) p (torusMeasure n) ℂ) f.toContinuousMap g.toContinuousMap
@[simp] theorem SmoothTorus.toLp_smul (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℂ) (f : SmoothTorus n) :
    (c • f).toLp p = c • f.toLp p :=
  map_smul (ContinuousMap.toLp (E := ℂ) p (torusMeasure n) ℂ) c f.toContinuousMap
/-- Complex-linear equivalence `SmoothTorus n ≃ₗ[ℂ] TauCeti.UnitAddTorus.smoothFunctions`. -/
def equivUnitAddTorusSmooth (n : ℕ) :
    SmoothTorus n ≃ₗ[ℂ] TauCeti.UnitAddTorus.smoothFunctions (Fin n) where
  toFun f := ⟨f ∘ (torusEquivUnitAddTorus n).symm, by
    rw [TauCeti.UnitAddTorus.mem_smoothFunctions, unitLift_eq_liftToRn_comp_scale]
    exact f.smooth.comp (scaleToRn n).contDiff⟩
  invFun g := ⟨g.1 ∘ torusEquivUnitAddTorus n, by
    rw [show liftToRn (g.1 ∘ torusEquivUnitAddTorus n) =
        (fun y : Fin n → ℝ ↦ g.1 fun i ↦ (y i : UnitAddCircle)) ∘ (scaleToRn n).symm from by
      rw [liftToRn_eq_unitLift_comp_scale_symm]; funext x; simp]
    exact (TauCeti.UnitAddTorus.mem_smoothFunctions.1 g.2).comp (scaleToRn n).symm.contDiff⟩
  map_add' _ _ := Subtype.ext rfl; map_smul' _ _ := Subtype.ext rfl
  left_inv f := SmoothTorus.ext fun z ↦ congrArg f ((torusEquivUnitAddTorus n).symm_apply_apply z)
  right_inv g := Subtype.ext <| funext fun t ↦ by
    change g.1 (torusEquivUnitAddTorus n ((torusEquivUnitAddTorus n).symm t)) = g.1 t; simp
@[simp] theorem equivUnitAddTorusSmooth_apply (f : SmoothTorus n) (t : UnitAddTorus (Fin n)) :
    (equivUnitAddTorusSmooth n f : UnitAddTorus (Fin n) → ℂ) t =
      f ((torusEquivUnitAddTorus n).symm t) := (rfl)
@[simp] theorem equivUnitAddTorusSmooth_symm_apply
    (g : TauCeti.UnitAddTorus.smoothFunctions (Fin n)) (z : Torus n) :
    (equivUnitAddTorusSmooth n).symm g z =
      (g : UnitAddTorus (Fin n) → ℂ) (torusEquivUnitAddTorus n z) := (rfl)
private theorem norm_iteratedFDeriv_liftToRn_le_of_derivBound {m : ℕ} {M : ℝ} {f : SmoothTorus n}
    (h : TauCeti.UnitAddTorus.DerivBound m M
      (equivUnitAddTorusSmooth n f : UnitAddTorus (Fin n) → ℂ))
    {j : ℕ} (hj : j ≤ m) (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ j (liftToRn f) x‖ ≤ M := by
  let g := equivUnitAddTorusSmooth n f
  have hg : ContDiff ℝ (j : ℕ∞) fun y : Fin n → ℝ ↦ (g : UnitAddTorus (Fin n) → ℂ) fun i ↦ y i :=
    (TauCeti.UnitAddTorus.mem_smoothFunctions.1 g.2).of_le (mod_cast le_top)
  rw [show liftToRn f = (fun y : Fin n → ℝ ↦ (g : UnitAddTorus (Fin n) → ℂ) fun i ↦ y i) ∘
      ((scaleToRn n).symm : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)) from
      liftToRn_eq_unitLift_comp_scale_symm f,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ hg x le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (opNorm_scaleToRn_symm_le_one n))).trans
    ((TauCeti.UnitAddTorus.derivBound_iff.1 h) j hj ((scaleToRn n).symm x))
private theorem bddAbove_norm_iteratedFDeriv_liftToRn (f : SmoothTorus n) (j : ℕ) :
    BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖iteratedFDeriv ℝ j (liftToRn f) x‖) := by
  obtain ⟨M, hM⟩ := TauCeti.UnitAddTorus.exists_derivBound (equivUnitAddTorusSmooth n f).2 j
  exact ⟨M, by rintro _ ⟨x, rfl⟩; exact norm_iteratedFDeriv_liftToRn_le_of_derivBound hM le_rfl x⟩
private theorem norm_iteratedFDeriv_le_iSup_aux {m : ℕ} (f : SmoothTorus n) (j : Fin (m + 1))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ j (liftToRn f) x‖ ≤
      ⨆ k : Fin (m + 1), ⨆ y : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ k (liftToRn f) y‖ :=
  (le_ciSup (bddAbove_norm_iteratedFDeriv_liftToRn f j) x).trans
    (le_ciSup (f := fun k : Fin (m + 1) ↦
      ⨆ y : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ k (liftToRn f) y‖)
      (Set.finite_range _).bddAbove j)
/-- The `m`-th Fréchet seminorm on `𝓓(𝕋ⁿ)`: `‖f‖_m = sup_{j ≤ m} sup_{x ∈ ℝⁿ} ‖D^j f_π(x)‖`. -/
def torusSeminorm (n : ℕ) (m : ℕ) : Seminorm ℂ (SmoothTorus n) :=
  Seminorm.of (fun f : SmoothTorus n ↦
      ⨆ j : Fin (m + 1), ⨆ x : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ j (liftToRn f) x‖)
    (fun f g ↦ ciSup_le fun j ↦ ciSup_le fun x ↦ by
      rw [show liftToRn (f + g : SmoothTorus n) = liftToRn f + liftToRn g from
          funext fun _ ↦ by simp,
        iteratedFDeriv_add_apply ((f.smooth.of_le (mod_cast le_top)).contDiffAt)
          ((g.smooth.of_le (mod_cast le_top)).contDiffAt)]
      exact (norm_add_le _ _).trans (add_le_add (norm_iteratedFDeriv_le_iSup_aux f j x)
        (norm_iteratedFDeriv_le_iSup_aux g j x)))
    (fun c f ↦ by
      rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]; congr 1; funext j
      rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]; congr 1; funext x
      rw [show liftToRn (c • f : SmoothTorus n) = c • liftToRn f from funext fun _ ↦ by simp,
        iteratedFDeriv_const_smul_apply ((f.smooth.of_le (mod_cast le_top)).contDiffAt), norm_smul])
theorem torusSeminorm_def (n : ℕ) (m : ℕ) (f : SmoothTorus n) :
    torusSeminorm n m f = ⨆ j : Fin (m + 1), ⨆ x : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ j (liftToRn f) x‖ := (rfl)
/-- Every derivative of order `j ≤ m` of `liftToRn f` is bounded by `torusSeminorm n m f`. -/
theorem norm_iteratedFDeriv_le_torusSeminorm {j m : ℕ} (hj : j ≤ m) (f : SmoothTorus n)
    (x : EuclideanSpace ℝ (Fin n)) : ‖iteratedFDeriv ℝ j (liftToRn f) x‖ ≤ torusSeminorm n m f :=
  norm_iteratedFDeriv_le_iSup_aux f ⟨j, Nat.lt_succ_of_le hj⟩ x
/-- Characterization of upper bounds on `torusSeminorm n m f`. -/
theorem torusSeminorm_le_iff {m : ℕ} {f : SmoothTorus n} {M : ℝ} :
    torusSeminorm n m f ≤ M ↔
      ∀ j ≤ m, ∀ x : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ j (liftToRn f) x‖ ≤ M :=
  ⟨fun h _ hj x ↦ (norm_iteratedFDeriv_le_torusSeminorm hj f x).trans h,
   fun h ↦ ciSup_le fun j ↦ ciSup_le fun x ↦ h j.1 (Nat.lt_succ_iff.1 j.2) x⟩
/-- Pointwise values of `f : SmoothTorus n` are bounded by `torusSeminorm n 0 f`. -/
theorem norm_apply_le_torusSeminorm_zero (f : SmoothTorus n) (z : Torus n) :
    ‖f z‖ ≤ torusSeminorm n 0 f := by
  obtain ⟨x, rfl⟩ := surjective_torusCover n z
  simpa [norm_iteratedFDeriv_zero] using norm_iteratedFDeriv_le_torusSeminorm (le_refl 0) f x
/-- Monotonicity of `torusSeminorm n m` in the derivative order `m`. -/
theorem torusSeminorm_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (f : SmoothTorus n) :
    torusSeminorm n m₁ f ≤ torusSeminorm n m₂ f :=
  torusSeminorm_le_iff.2 fun _ hj x ↦ norm_iteratedFDeriv_le_torusSeminorm (hj.trans h) f x
/-- Complex conjugation preserves every seminorm `torusSeminorm n m`. -/
@[simp] theorem torusSeminorm_star (m : ℕ) (f : SmoothTorus n) :
    torusSeminorm n m (star f) = torusSeminorm n m f := by
  simp only [torusSeminorm_def]; congr 1; funext j; congr 1; funext x
  rw [show liftToRn (star f : SmoothTorus n) = Complex.conjLIE ∘ liftToRn f from
    funext fun _ ↦ by simp]
  exact Complex.conjLIE.norm_iteratedFDeriv_comp_left (liftToRn f) x j
/-- Leibniz bound for the seminorm of a pointwise product in `SmoothTorus n`. -/
theorem torusSeminorm_mul_le (m : ℕ) (f g : SmoothTorus n) :
    torusSeminorm n m (f * g) ≤ (2 : ℝ) ^ m * torusSeminorm n m f * torusSeminorm n m g := by
  refine torusSeminorm_le_iff.2 fun j hj x ↦ ?_
  let a := torusSeminorm n m f; let b := torusSeminorm n m g
  rw [show liftToRn (f * g : SmoothTorus n) = fun y ↦ liftToRn f y * liftToRn g y from
    funext fun _ ↦ by simp]
  refine (norm_iteratedFDeriv_mul_le f.smooth g.smooth x (mod_cast le_top)).trans ?_
  calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (liftToRn f) x‖ *
          ‖iteratedFDeriv ℝ (j - i) (liftToRn g) x‖
      ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * a * b := Finset.sum_le_sum fun i hi ↦ by
          have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          have := norm_iteratedFDeriv_le_torusSeminorm (hij.trans hj) f x
          have := norm_iteratedFDeriv_le_torusSeminorm ((Nat.sub_le j i).trans hj) g x; gcongr
    _ = (2 : ℝ) ^ j * a * b := by
        simp only [← Finset.sum_mul]
        rw [show (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j by
          exact_mod_cast Nat.sum_range_choose j]
    _ ≤ (2 : ℝ) ^ m * a * b := by
        have : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ one_le_two hj; gcongr
/-- A `DerivBound m M` on `UnitAddTorus (Fin n)` bounds `torusSeminorm n m f` by `M`. -/
theorem torusSeminorm_le_of_derivBound {m : ℕ} {M : ℝ} {f : SmoothTorus n}
    (h : TauCeti.UnitAddTorus.DerivBound m M
      (equivUnitAddTorusSmooth n f : UnitAddTorus (Fin n) → ℂ)) : torusSeminorm n m f ≤ M :=
  torusSeminorm_le_iff.2 fun _ hj x ↦ norm_iteratedFDeriv_liftToRn_le_of_derivBound h hj x
/-- Conversely, `torusSeminorm n m f` yields a `DerivBound` on `UnitAddTorus (Fin n)`. -/
theorem derivBound_of_torusSeminorm (m : ℕ) (f : SmoothTorus n) :
    TauCeti.UnitAddTorus.DerivBound m
      ((max 1 (2 * Real.pi * Real.sqrt n)) ^ m * torusSeminorm n m f)
      (equivUnitAddTorusSmooth n f : UnitAddTorus (Fin n) → ℂ) := by
  rw [TauCeti.UnitAddTorus.derivBound_iff]; intro j hj y
  let S : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) := scaleToRn n
  rw [show (fun z : Fin n → ℝ ↦ (equivUnitAddTorusSmooth n f : UnitAddTorus (Fin n) → ℂ)
        fun i ↦ (z i : UnitAddCircle)) = liftToRn f ∘ S from unitLift_eq_liftToRn_comp_scale f,
    S.iteratedFDeriv_comp_right (f.smooth.of_le (mod_cast le_top)) y le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hpow : ‖S‖ ^ j ≤ (max 1 (2 * Real.pi * Real.sqrt n)) ^ m :=
    (pow_le_pow_left₀ (norm_nonneg _) ((opNorm_scaleToRn_le n).trans (le_max_right _ _)) j).trans
      (pow_le_pow_right₀ (le_max_left _ _) hj)
  have hf := norm_iteratedFDeriv_le_torusSeminorm hj f (S y); gcongr
/-- Every coordinate partial derivative of order `k ≤ m` is bounded by `torusSeminorm n m f`. -/
theorem norm_iteratedFDeriv_basis_le_torusSeminorm {k m : ℕ} (hk : k ≤ m) (f : SmoothTorus n)
    (x : EuclideanSpace ℝ (Fin n)) (v : Fin k → Fin n) :
    ‖iteratedFDeriv ℝ k (liftToRn f) x (fun r ↦ EuclideanSpace.single (v r) (1 : ℝ))‖ ≤
      torusSeminorm n m f := by
  refine ((iteratedFDeriv ℝ k (liftToRn f) x).le_opNorm _).trans ?_
  simp only [PiLp.norm_single, Real.norm_eq_abs, abs_one, Finset.prod_const_one, mul_one]
  exact norm_iteratedFDeriv_le_torusSeminorm hk f x
/-- Uniform bounds on all coordinate partial derivatives of order `≤ m` control
`torusSeminorm n m f` up to `(max 1 n)^m`. -/
theorem torusSeminorm_le_of_basis_bound {m : ℕ} {M : ℝ} (hM : 0 ≤ M) (f : SmoothTorus n)
    (h : ∀ k ≤ m, ∀ (x : EuclideanSpace ℝ (Fin n)) (v : Fin k → Fin n),
      ‖iteratedFDeriv ℝ k (liftToRn f) x (fun r ↦ EuclideanSpace.single (v r) (1 : ℝ))‖ ≤ M) :
    torusSeminorm n m f ≤ (max 1 (n : ℝ)) ^ m * M := by
  refine torusSeminorm_le_iff.2 fun k hk x ↦ ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) hM) fun w ↦ ?_
  let A := iteratedFDeriv ℝ k (liftToRn f) x
  let e : (Fin k → Fin n) → Fin k → EuclideanSpace ℝ (Fin n) :=
    fun v r ↦ EuclideanSpace.single (v r) (1 : ℝ)
  have hAw : A w = ∑ v : Fin k → Fin n, (∏ r : Fin k, w r (v r)) • A (e v) := by
    conv_lhs => rw [show w = fun r ↦ ∑ i : Fin n, w r i • EuclideanSpace.single i (1 : ℝ) from
      funext fun r ↦ by ext j; simp [Pi.single_apply]]
    rw [ContinuousMultilinearMap.map_sum_finset]
    exact Finset.sum_congr rfl fun _ _ ↦ ContinuousMultilinearMap.map_smul_univ _ _ _
  rw [show iteratedFDeriv ℝ k (liftToRn f) x w = A w from rfl, hAw]
  calc ‖∑ v : Fin k → Fin n, (∏ r : Fin k, w r (v r)) • A (e v)‖
      ≤ ∑ v : Fin k → Fin n, ‖(∏ r : Fin k, w r (v r)) • A (e v)‖ := norm_sum_le _ _
    _ ≤ ∑ _v : Fin k → Fin n, (∏ r : Fin k, ‖w r‖) * M := Finset.sum_le_sum fun v _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod]
        refine mul_le_mul ?_ (h k hk x v) (norm_nonneg _)
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        gcongr with r _; rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (w r) (v r)
    _ = ((n : ℝ) ^ k * M) * ∏ r : Fin k, ‖w r‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]; ring
    _ ≤ ((max 1 (n : ℝ)) ^ m * M) * ∏ r : Fin k, ‖w r‖ := by
        have : (n : ℝ) ^ k ≤ (max 1 (n : ℝ)) ^ m :=
          (pow_le_pow_left₀ (Nat.cast_nonneg n) (le_max_right _ _) k).trans
            (pow_le_pow_right₀ (le_max_left _ _) hk); gcongr
/-- The countable family of Fréchet seminorms `{‖·‖_m}_{m ∈ ℕ}` on `SmoothTorus n`. -/
def torusSeminormFamily (n : ℕ) : SeminormFamily ℂ (SmoothTorus n) ℕ := torusSeminorm n
@[simp] theorem torusSeminormFamily_apply (n : ℕ) (m : ℕ) :
    torusSeminormFamily n m = torusSeminorm n m := (rfl)
/-- The Fréchet / polynormed topology on `SmoothTorus n` generated by `torusSeminormFamily n`. -/
instance instTopologicalSpaceSmoothTorus (n : ℕ) : TopologicalSpace (SmoothTorus n) :=
  (torusSeminormFamily n).moduleFilterBasis.topology'
/-- The topology on `SmoothTorus n` is generated by `torusSeminormFamily n`. -/
theorem withSeminorms_torusSeminormFamily (n : ℕ) : WithSeminorms (torusSeminormFamily n) := ⟨rfl⟩
instance instIsTopologicalAddGroupSmoothTorus (n : ℕ) : IsTopologicalAddGroup (SmoothTorus n) :=
  (withSeminorms_torusSeminormFamily n).isTopologicalAddGroup
instance instContinuousSMulComplexSmoothTorus (n : ℕ) : ContinuousSMul ℂ (SmoothTorus n) :=
  (withSeminorms_torusSeminormFamily n).continuousSMul
instance instContinuousSMulRealSmoothTorus (n : ℕ) : ContinuousSMul ℝ (SmoothTorus n) where
  continuous_smul := by
    rw [show (fun p : ℝ × SmoothTorus n ↦ p.1 • p.2) = fun p ↦ (p.1 : ℂ) • p.2 from
      funext fun _ ↦ SmoothTorus.ext fun _ ↦ by simp [Complex.real_smul]]
    exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd
instance instLocallyConvexSpaceSmoothTorus (n : ℕ) : LocallyConvexSpace ℝ (SmoothTorus n) :=
  (withSeminorms_torusSeminormFamily n).toLocallyConvexSpace
instance instT1SpaceSmoothTorus (n : ℕ) : T1Space (SmoothTorus n) :=
  (withSeminorms_torusSeminormFamily n).T1_of_separating fun f hf ↦
    ⟨0, fun h0 ↦ hf (SmoothTorus.ext fun z ↦
      norm_le_zero_iff.1 <| (norm_apply_le_torusSeminorm_zero f z).trans_eq h0)⟩
instance instT2SpaceSmoothTorus (n : ℕ) : T2Space (SmoothTorus n) := inferInstance
instance instFirstCountableTopologySmoothTorus (n : ℕ) : FirstCountableTopology (SmoothTorus n) :=
  (withSeminorms_torusSeminormFamily n).firstCountableTopology

/-- Pointwise multiplication by a fixed `f : SmoothTorus n` as a continuous linear endomorphism. -/
def mulSmoothCLM (f : SmoothTorus n) : SmoothTorus n →L[ℂ] SmoothTorus n :=
  let L : SmoothTorus n →ₗ[ℂ] SmoothTorus n :=
    { toFun := fun g ↦ f * g, map_add' := mul_add f
      map_smul' := fun _ _ ↦ SmoothTorus.ext fun _ ↦ by simp [mul_left_comm] }
  { toLinearMap := L
    cont := WithSeminorms.continuous_of_isBounded (withSeminorms_torusSeminormFamily n)
      (withSeminorms_torusSeminormFamily n) L <| Seminorm.IsBounded.of_real fun m ↦
      ⟨{m}, (2 : ℝ) ^ m * torusSeminorm n m f, fun g ↦ by
        simpa [L, Finset.sup_singleton] using torusSeminorm_mul_le m f g⟩ }
@[simp] theorem mulSmoothCLM_apply (f g : SmoothTorus n) : mulSmoothCLM f g = f * g := (rfl)
/-- Pointwise complex conjugation on `SmoothTorus n` as a continuous `ℝ`-linear endomorphism. -/
def starSmoothTorus (n : ℕ) : SmoothTorus n →L[ℝ] SmoothTorus n :=
  let L : SmoothTorus n →ₗ[ℝ] SmoothTorus n :=
    { toFun := star, map_add' := star_add
      map_smul' := fun _ _ ↦ SmoothTorus.ext fun _ ↦ by simp [Complex.real_smul] }
  { toLinearMap := L
    cont := by
      have hpℝ : WithSeminorms (fun m : ℕ ↦ (torusSeminorm n m).restrictScalars ℝ) := by
        rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
        exact (torusSeminormFamily n).withSeminorms_iff_nhds_eq_iInf.1
          (withSeminorms_torusSeminormFamily n)
      exact WithSeminorms.continuous_of_isBounded hpℝ hpℝ L <|
        Seminorm.IsBounded.of_real fun m ↦ ⟨{m}, 1, fun f ↦ by simp [L, Finset.sup_singleton]⟩ }
@[simp] theorem starSmoothTorus_apply (f : SmoothTorus n) : starSmoothTorus n f = star f := (rfl)
/-- A complex-linear functional on `SmoothTorus n` is continuous iff bounded by a single
`torusSeminorm n m`. -/
theorem continuousLinearMap_iff_exists_bound (u : SmoothTorus n →ₗ[ℂ] ℂ) :
    Continuous u ↔ ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : SmoothTorus n,
      ‖u f‖ ≤ C * torusSeminorm n m f := by
  refine ⟨fun hu ↦ ?_, fun ⟨m, C, hC, hbound⟩ ↦
    WithSeminorms.continuous_normedSpace_rng ℂ (withSeminorms_torusSeminormFamily n) u
      ⟨{m}, ⟨C, hC⟩, fun f ↦ by
        change ‖u f‖ ≤ C * (({m} : Finset ℕ).sup (torusSeminormFamily n)) f
        simpa [Finset.sup_singleton] using hbound f⟩⟩
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous (withSeminorms_torusSeminormFamily n)
    ((normSeminorm ℂ ℂ).comp u) (continuous_norm.comp hu)
  have hsup : s.sup (torusSeminormFamily n) ≤ torusSeminorm n (s.sup id) :=
    Finset.sup_le fun j hj g ↦ torusSeminorm_mono (Finset.le_sup (f := id) hj) g
  exact ⟨s.sup id, C, C.2, fun f ↦ (hC f).trans (mul_le_mul_of_nonneg_left (hsup f) C.2)⟩
/-- Equivalent continuity characterization in terms of `TauCeti.UnitAddTorus.DerivBound`. -/
theorem continuousLinearMap_iff_exists_derivBound (u : SmoothTorus n →ₗ[ℂ] ℂ) :
    Continuous u ↔ ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : SmoothTorus n) (M : ℝ),
      TauCeti.UnitAddTorus.DerivBound m M
        (equivUnitAddTorusSmooth n f : UnitAddTorus (Fin n) → ℂ) → ‖u f‖ ≤ C * M := by
  rw [continuousLinearMap_iff_exists_bound]
  exact ⟨fun ⟨m, C, hC, h⟩ ↦ ⟨m, C, hC, fun f M hM ↦
      (h f).trans (by gcongr; exact torusSeminorm_le_of_derivBound hM)⟩,
    fun ⟨m, C, hC, h⟩ ↦ ⟨m, C * (max 1 (2 * Real.pi * Real.sqrt n)) ^ m, by positivity,
      fun f ↦ by linarith [h f _ (derivBound_of_torusSeminorm m f)]⟩⟩

/-! ### Section 3: Periodic distributions `𝓓'(𝕋ⁿ)` with weak-* topology -/

/-- The space `𝓓'(𝕋ⁿ)` of periodic distributions with the weak-* topology. -/
abbrev PeriodicDist (n : ℕ) : Type := SmoothTorus n →Lₚₜ[ℂ] ℂ
/-- Convergence in `PeriodicDist n` is pointwise convergence on `SmoothTorus n`. -/
theorem tendsto_periodicDist_iff {ι : Type*} {l : Filter ι} {u : ι → PeriodicDist n}
    {u₀ : PeriodicDist n} :
    Tendsto u l (𝓝 u₀) ↔ ∀ f : SmoothTorus n, Tendsto (fun i ↦ u i f) l (𝓝 (u₀ f)) :=
  PointwiseConvergenceCLM.tendsto_iff_forall_tendsto
/-- Construct a `PeriodicDist n` from a continuous `ℂ`-linear functional on `SmoothTorus n`. -/
def mkPeriodicDist (u : SmoothTorus n →ₗ[ℂ] ℂ) (hu : Continuous u) : PeriodicDist n :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) (SmoothTorus n) ℂ ⟨u, hu⟩
@[simp] theorem mkPeriodicDist_apply (u : SmoothTorus n →ₗ[ℂ] ℂ) (hu : Continuous u)
    (φ : SmoothTorus n) : mkPeriodicDist u hu φ = u φ := (rfl)
/-- Multiplication of a periodic distribution `u ∈ 𝓓'(𝕋ⁿ)` by `f ∈ 𝓓(𝕋ⁿ)`: `(f · u)(φ) = u(f φ)`. -/
def smulSmooth (f : SmoothTorus n) (u : PeriodicDist n) : PeriodicDist n :=
  PointwiseConvergenceCLM.precomp ℂ (mulSmoothCLM f) u
@[simp] theorem smulSmooth_apply (f : SmoothTorus n) (u : PeriodicDist n) (φ : SmoothTorus n) :
    smulSmooth f u φ = u (f * φ) := (rfl)
@[simp] theorem smulSmooth_one (u : PeriodicDist n) : smulSmooth 1 u = u := by ext φ; simp
@[simp] theorem smulSmooth_zero_left (u : PeriodicDist n) : smulSmooth 0 u = 0 := by ext φ; simp
@[simp] theorem smulSmooth_zero_right (f : SmoothTorus n) : smulSmooth f 0 = 0 := by ext φ; simp
theorem smulSmooth_smulSmooth (f g : SmoothTorus n) (u : PeriodicDist n) :
    smulSmooth f (smulSmooth g u) = smulSmooth (f * g) u := by ext φ; simp [mul_comm, mul_left_comm]
theorem smulSmooth_comm_apply (f g : SmoothTorus n) (u : PeriodicDist n) :
    smulSmooth f u g = smulSmooth g u f := by simp [mul_comm]
theorem smulSmooth_add_right (f : SmoothTorus n) (u v : PeriodicDist n) :
    smulSmooth f (u + v) = smulSmooth f u + smulSmooth f v := by ext φ; simp
theorem smulSmooth_smul_right (f : SmoothTorus n) (c : ℂ) (u : PeriodicDist n) :
    smulSmooth f (c • u) = c • smulSmooth f u := by ext φ; simp
theorem smulSmooth_add_left (f g : SmoothTorus n) (u : PeriodicDist n) :
    smulSmooth (f + g) u = smulSmooth f u + smulSmooth g u := by ext φ; simp [add_mul]
theorem smulSmooth_smul_left (c : ℂ) (f : SmoothTorus n) (u : PeriodicDist n) :
    smulSmooth (c • f) u = c • smulSmooth f u := by
  ext φ; rw [smulSmooth_apply, smul_apply, smulSmooth_apply,
    show (c • f) * φ = c • (f * φ) from SmoothTorus.ext fun _ ↦ by simp [mul_assoc], map_smul]
/-- Multiplication by a fixed `f : SmoothTorus n` is continuous on `PeriodicDist n`. -/
theorem continuous_smulSmooth_right (f : SmoothTorus n) :
    Continuous (smulSmooth f : PeriodicDist n → PeriodicDist n) :=
  (PointwiseConvergenceCLM.precomp ℂ (mulSmoothCLM f)).continuous
/-- For fixed `u`, `f ↦ smulSmooth f u` is continuous from `SmoothTorus n` to `PeriodicDist n`. -/
theorem continuous_smulSmooth_left (u : PeriodicDist n) :
    Continuous (fun f : SmoothTorus n ↦ smulSmooth f u) :=
  PointwiseConvergenceCLM.continuous_of_continuous_eval fun φ ↦ by
    rw [show (fun f : SmoothTorus n ↦ smulSmooth f u φ) = fun f ↦ u (mulSmoothCLM φ f) from
      funext fun _ ↦ by simp [mul_comm]]
    exact u.continuous.comp (mulSmoothCLM φ).continuous
private theorem ae_eq_torusMeasure_of_unitAddTorus {f g : Torus n → ℂ}
    (h : f ∘ (torusEquivUnitAddTorus n).symm =ᵐ[volume] g ∘ (torusEquivUnitAddTorus n).symm) :
    f =ᵐ[torusMeasure n] g := by
  have hc0 : ENNReal.ofReal ((2 * Real.pi) ^ n) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hsmul : f ∘ (torusEquivUnitAddTorus n).symm =ᵐ[
      (ENNReal.ofReal ((2 * Real.pi) ^ n)) • (volume : Measure (UnitAddTorus (Fin n)))]
      g ∘ (torusEquivUnitAddTorus n).symm := by
    simpa [Filter.EventuallyEq, ae_iff, smul_apply, hc0] using h
  filter_upwards [(measurePreserving_torusEquiv n).quasiMeasurePreserving.ae_eq_comp hsmul] with z
  simp [Function.comp_def]
private theorem integrable_unitAddTorus_ae_eq_zero_of_mFourierCoeff_eq_zero
    {g : UnitAddTorus (Fin n) → ℂ} (hg : Integrable g (volume : Measure (UnitAddTorus (Fin n))))
    (h : ∀ k : Fin n → ℤ, UnitAddTorus.mFourierCoeff g k = 0) : g =ᵐ[volume] 0 := by
  have hint (φ : C(UnitAddTorus (Fin n), ℂ)) : Integrable (fun t ↦ φ t • g t) volume :=
    hg.bdd_smul ‖φ‖ φ.continuous.aestronglyMeasurable (ae_of_all _ φ.norm_coe_le_norm)
  let L : C(UnitAddTorus (Fin n), ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ ∫ t, φ t • g t
      map_add' := fun φ ψ ↦ by
        simp only [ContinuousMap.add_apply, add_smul]; exact integral_add (hint φ) (hint ψ)
      map_smul' := fun c φ ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [show (fun t ↦ (c * φ t) * g t) = fun t ↦ c * (φ t * g t) from funext fun _ ↦ by ring,
          integral_const_mul] }
  let Lc := L.mkContinuous (∫ t, ‖g t‖) fun φ ↦
    (norm_integral_le_of_norm_le (hg.norm.const_mul ‖φ‖) (ae_of_all _ fun t ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm t) (norm_nonneg _))
    ).trans_eq (by rw [integral_const_mul, mul_comm])
  have htop := Submodule.topologicalClosure_minimal _
    (Submodule.span_le.2 <| Set.range_subset_iff.2 fun k ↦ LinearMap.mem_ker.2 <| by
      change ∫ t, UnitAddTorus.mFourier k t • g t = 0
      rw [← neg_neg k, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]; exact h (-k))
    Lc.isClosed_ker
  rw [UnitAddTorus.span_mFourier_closure_eq_top, top_le_iff] at htop
  refine hg.ae_eq_zero_of_forall_integral_smul_eq_zero fun φ ↦ ?_
  let φC : C(UnitAddTorus (Fin n), ℂ) :=
    ⟨fun t ↦ (φ t : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩
  simpa [φC, Complex.coe_smul] using
    (LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top : φC ∈ _) : ∫ t, φC t • g t = 0)
private theorem integrable_mul_smoothTorus {f : Torus n → ℂ} (hf : Integrable f (torusMeasure n))
    (φ : SmoothTorus n) : Integrable (fun z ↦ f z * φ z) (torusMeasure n) :=
  (hf.bdd_smul (torusSeminorm n 0 φ) φ.continuous.aestronglyMeasurable
    (ae_of_all _ (norm_apply_le_torusSeminorm_zero φ))).congr (ae_of_all _ fun z ↦ mul_comm (φ z) _)
/-- The regular distribution associated to an `L^p(𝕋ⁿ)` function (`1 ≤ p`). -/
def regularDistOfLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp ℂ p (torusMeasure n)) : PeriodicDist n :=
  have hf1 : Integrable (f : Torus n → ℂ) (torusMeasure n) := (Lp.memLp f).integrable Fact.out
  let L : SmoothTorus n →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ ∫ z, (f : Torus n → ℂ) z * φ z ∂(torusMeasure n)
      map_add' := fun φ ψ ↦ by
        simp only [SmoothTorus.coe_add, mul_add]
        exact integral_add (integrable_mul_smoothTorus hf1 φ) (integrable_mul_smoothTorus hf1 ψ)
      map_smul' := fun c φ ↦ by
        simp only [SmoothTorus.coe_smul, RingHom.id_apply, smul_eq_mul]
        rw [show (fun z ↦ (f : Torus n → ℂ) z * (c * φ z)) =
          fun z ↦ c * ((f : Torus n → ℂ) z * φ z) from funext fun _ ↦ by ring, integral_const_mul] }
  mkPeriodicDist L <| (continuousLinearMap_iff_exists_bound L).2
    ⟨0, ∫ z, ‖(f : Torus n → ℂ) z‖ ∂(torusMeasure n), integral_nonneg fun _ ↦ norm_nonneg _,
      fun φ ↦ (norm_integral_le_of_norm_le (hf1.norm.mul_const (torusSeminorm n 0 φ))
        (ae_of_all _ fun z ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_apply_le_torusSeminorm_zero φ z) (norm_nonneg _))
        ).trans_eq (integral_mul_const _ _)⟩
@[simp] theorem regularDistOfLp_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp ℂ p (torusMeasure n))
    (φ : SmoothTorus n) :
    regularDistOfLp f φ = ∫ z, (f : Torus n → ℂ) z * φ z ∂(torusMeasure n) := (rfl)
@[simp] theorem regularDistOfLp_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    regularDistOfLp (0 : Lp ℂ p (torusMeasure n)) = 0 := by
  ext φ; rw [regularDistOfLp_apply, zero_apply, integral_congr_ae (by
    filter_upwards [Lp.coeFn_zero ℂ p (torusMeasure n)] with z hz
    rw [hz, Pi.zero_apply, zero_mul]), integral_zero]
@[simp] theorem regularDistOfLp_add {p : ℝ≥0∞} [Fact (1 ≤ p)] (f g : Lp ℂ p (torusMeasure n)) :
    regularDistOfLp (f + g) = regularDistOfLp f + regularDistOfLp g := by
  ext φ; simp only [regularDistOfLp_apply, add_apply]
  rw [integral_congr_ae (by
      filter_upwards [Lp.coeFn_add f g] with z hz; rw [hz, Pi.add_apply, add_mul]),
    integral_add (integrable_mul_smoothTorus ((Lp.memLp f).integrable Fact.out) φ)
      (integrable_mul_smoothTorus ((Lp.memLp g).integrable Fact.out) φ)]
@[simp] theorem regularDistOfLp_smul {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℂ)
    (f : Lp ℂ p (torusMeasure n)) : regularDistOfLp (c • f) = c • regularDistOfLp f := by
  ext φ; simp only [regularDistOfLp_apply, smul_apply, smul_eq_mul]
  rw [integral_congr_ae (by
      filter_upwards [Lp.coeFn_smul c f] with z hz; rw [hz, Pi.smul_apply, smul_eq_mul, mul_assoc]),
    integral_const_mul]
/-- The regular distribution associated to a smooth function `f ∈ 𝓓(𝕋ⁿ)`. -/
def regularDistOfSmooth (f : SmoothTorus n) : PeriodicDist n := regularDistOfLp (f.toLp 1)
@[simp] theorem regularDistOfSmooth_apply (f φ : SmoothTorus n) :
    regularDistOfSmooth f φ = ∫ z, f z * φ z ∂(torusMeasure n) := by
  rw [regularDistOfSmooth, regularDistOfLp_apply]
  exact integral_congr_ae ((f.coeFn_toLp 1).mono fun z h ↦ congrArg (· * φ z) h)
/-- `regularDistOfSmooth f` agrees with `regularDistOfLp (f.toLp p)` for any `1 ≤ p`. -/
theorem regularDistOfSmooth_eq_regularDistOfLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : SmoothTorus n) :
    regularDistOfSmooth f = regularDistOfLp (f.toLp p) := by
  ext φ; rw [regularDistOfSmooth_apply, regularDistOfLp_apply]
  exact integral_congr_ae ((f.coeFn_toLp p).mono fun z h ↦ congrArg (· * φ z) h.symm)
@[simp] theorem regularDistOfSmooth_zero : regularDistOfSmooth (0 : SmoothTorus n) = 0 := by
  ext φ; simp
@[simp] theorem regularDistOfSmooth_add (f g : SmoothTorus n) :
    regularDistOfSmooth (f + g) = regularDistOfSmooth f + regularDistOfSmooth g := by
  rw [regularDistOfSmooth, SmoothTorus.toLp_add, regularDistOfLp_add]; rfl
@[simp] theorem regularDistOfSmooth_smul (c : ℂ) (f : SmoothTorus n) :
    regularDistOfSmooth (c • f) = c • regularDistOfSmooth f := by
  rw [regularDistOfSmooth, SmoothTorus.toLp_smul, regularDistOfLp_smul]; rfl
/-- The linear map `f ↦ regularDistOfSmooth f` from `𝓓(𝕋ⁿ)` into `𝓓'(𝕋ⁿ)`. -/
def regularDistOfSmoothLM (n : ℕ) : SmoothTorus n →ₗ[ℂ] PeriodicDist n :=
  ⟨⟨regularDistOfSmooth, regularDistOfSmooth_add⟩, regularDistOfSmooth_smul⟩
@[simp] theorem regularDistOfSmoothLM_apply (f : SmoothTorus n) :
    regularDistOfSmoothLM n f = regularDistOfSmooth f := (rfl)
/-- The submodule `𝐃(𝕋ⁿ)` of regular distributions generated by smooth functions `𝓓(𝕋ⁿ)`. -/
def smoothRegularDistSubmodule (n : ℕ) : Submodule ℂ (PeriodicDist n) :=
  LinearMap.range (regularDistOfSmoothLM n)
@[simp] theorem mem_smoothRegularDistSubmodule {u : PeriodicDist n} :
    u ∈ smoothRegularDistSubmodule n ↔ ∃ f : SmoothTorus n, regularDistOfSmooth f = u := .rfl

/-! ### Section 4: Orthonormal trigonometric basis and Fourier coefficients -/

/-- Squared Euclidean norm `|k|² = ∑ i, k_i²` of a frequency `k : Fin n → ℤ`. -/
def freqNormSq (k : Fin n → ℤ) : ℝ := ∑ i : Fin n, (k i : ℝ) ^ 2
/-- Euclidean norm `|k| = √(∑ i, k_i²)` of a frequency `k : Fin n → ℤ`. -/
def freqNorm (k : Fin n → ℤ) : ℝ := Real.sqrt (freqNormSq k)
theorem freqNormSq_def (k : Fin n → ℤ) : freqNormSq k = ∑ i : Fin n, (k i : ℝ) ^ 2 := (rfl)
theorem freqNorm_def (k : Fin n → ℤ) : freqNorm k = Real.sqrt (freqNormSq k) := (rfl)
theorem freqNormSq_nonneg (k : Fin n → ℤ) : 0 ≤ freqNormSq k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
theorem freqNorm_nonneg (k : Fin n → ℤ) : 0 ≤ freqNorm k := Real.sqrt_nonneg _
@[simp] theorem freqNorm_sq (k : Fin n → ℤ) : freqNorm k ^ 2 = freqNormSq k :=
  Real.sq_sqrt (freqNormSq_nonneg k)
@[simp] theorem freqNormSq_zero (n : ℕ) : freqNormSq (0 : Fin n → ℤ) = 0 := by simp [freqNormSq_def]
@[simp] theorem freqNorm_zero (n : ℕ) : freqNorm (0 : Fin n → ℤ) = 0 := by simp [freqNorm_def]
@[simp] theorem freqNormSq_neg (k : Fin n → ℤ) : freqNormSq (-k) = freqNormSq k := by
  simp [freqNormSq_def]
@[simp] theorem freqNorm_neg (k : Fin n → ℤ) : freqNorm (-k) = freqNorm k := by simp [freqNorm_def]
/-- The Pi sup-norm `‖k‖` is bounded above by the Euclidean frequency norm `freqNorm k`. -/
theorem norm_le_freqNorm (k : Fin n → ℤ) : ‖k‖ ≤ freqNorm k := by
  rw [pi_norm_le_iff_of_nonneg (freqNorm_nonneg k)]; intro i
  rw [Int.norm_eq_abs, ← Real.sqrt_sq_eq_abs, freqNorm_def, freqNormSq_def]
  exact Real.sqrt_le_sqrt <|
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (k j : ℝ)) (Finset.mem_univ i)
/-- The Euclidean frequency norm is bounded above by `√n * ‖k‖`. -/
theorem freqNorm_le_sqrt_mul_norm (k : Fin n → ℤ) : freqNorm k ≤ Real.sqrt n * ‖k‖ := by
  rw [freqNorm_def, ← Real.sqrt_sq (norm_nonneg k), ← Real.sqrt_mul (Nat.cast_nonneg n)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin n, (k i : ℝ) ^ 2 ≤ ∑ _i : Fin n, ‖k‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs, ← Int.norm_eq_abs]; gcongr; exact norm_le_pi_norm k i
    _ = (n : ℝ) * ‖k‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
private theorem one_add_freqNorm_le (k : Fin n → ℤ) :
    1 + freqNorm k ≤ (1 + Real.sqrt n) * (1 + ‖k‖) := by
  have := freqNorm_le_sqrt_mul_norm k; have := norm_nonneg k
  have : (0 : ℝ) ≤ Real.sqrt n := Real.sqrt_nonneg _; nlinarith

/-- The `2π`-periodic trigonometric basis lift `g_k(x) = (2π)^{-n/2} e^{i ⟨k, x⟩}`. -/
def fourierBasisLift (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) * Complex.exp (Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ))
theorem fourierBasisLift_def (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    fourierBasisLift k x = ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) *
      Complex.exp (Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ)) := (rfl)
@[simp] theorem conj_fourierBasisLift (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    conj (fourierBasisLift k x) = fourierBasisLift (-k) x := by
  simp only [fourierBasisLift_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_I, map_sum, map_intCast, Pi.neg_apply, Int.cast_neg, neg_mul,
    Finset.sum_neg_distrib, mul_neg]
private def freqPhaseCLM (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ :=
  ∑ i : Fin n, (Complex.I * (k i : ℂ)) •
    (Complex.ofRealCLM.comp (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
private theorem freqPhaseCLM_apply (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    freqPhaseCLM k x = Complex.I * ∑ i : Fin n, (k i : ℂ) * (x i : ℂ) := by
  simp [freqPhaseCLM, Finset.mul_sum, mul_assoc]
private theorem opNorm_freqPhaseCLM_le (k : Fin n → ℤ) : ‖freqPhaseCLM k‖ ≤ freqNorm k := by
  refine ContinuousLinearMap.opNorm_le_bound _ (freqNorm_nonneg k) fun x ↦ ?_
  rw [freqPhaseCLM_apply, norm_mul, Complex.norm_I, one_mul]
  let kv : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (k i : ℝ)
  have hkv : ‖kv‖ = freqNorm k := by
    rw [EuclideanSpace.norm_eq, freqNorm_def, freqNormSq_def]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [kv, Real.norm_eq_abs]
  rw [show (∑ i : Fin n, (k i : ℂ) * (x i : ℂ)) = ((∑ i : Fin n, (k i : ℝ) * x i : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_real,
    show ∑ i : Fin n, (k i : ℝ) * x i = inner ℝ kv x by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, kv, mul_comm],
    Real.norm_eq_abs, ← hkv]
  exact abs_real_inner_le_norm kv x

/-- The `k`-th orthonormal trigonometric basis function `f_k(z) = (2π)^{-n/2} ∏ z_m^{k_m}` in
`𝓓(𝕋ⁿ)`. -/
def fourierBasisFn (k : Fin n → ℤ) : SmoothTorus n where
  toFun z := ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) * ∏ i : Fin n, (z i : ℂ) ^ (k i)
  smooth' := contDiff_liftToRn_of_eq (fun x ↦ by
      simp only [liftToRn_apply, torusCover_apply, Circle.coe_exp, ← Complex.exp_int_mul,
        ← Complex.exp_sum]
      congr 2; rw [freqPhaseCLM_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (contDiff_const.mul (Complex.contDiff_exp.comp (freqPhaseCLM k).contDiff))
theorem fourierBasisFn_apply (k : Fin n → ℤ) (z : Torus n) :
    fourierBasisFn k z = ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) * ∏ i : Fin n, (z i : ℂ) ^ (k i) :=
  (rfl)
/-- The lift of `fourierBasisFn k` to `ℝⁿ` is `fourierBasisLift k`. -/
theorem liftToRn_fourierBasisFn (k : Fin n → ℤ) :
    liftToRn (fourierBasisFn k) = fourierBasisLift k := funext fun x ↦ by
  simp only [liftToRn_apply, fourierBasisFn_apply, torusCover_apply, fourierBasisLift_def,
    Circle.coe_exp, ← Complex.exp_int_mul, ← Complex.exp_sum]
  congr 2; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp] theorem star_fourierBasisFn (k : Fin n → ℤ) :
    star (fourierBasisFn k) = fourierBasisFn (-k) := SmoothTorus.ext fun z ↦ by
  obtain ⟨x, rfl⟩ := surjective_torusCover n z
  rw [SmoothTorus.coe_star, ← liftToRn_apply (fourierBasisFn k),
    ← liftToRn_apply (fourierBasisFn (-k)), liftToRn_fourierBasisFn, liftToRn_fourierBasisFn,
    conj_fourierBasisLift]
/-- Bridge between `fourierBasisFn k` on `𝕋ⁿ` and `UnitAddTorus.mFourier k`. -/
theorem fourierBasisFn_bridge (k : Fin n → ℤ) (t : UnitAddTorus (Fin n)) :
    (fourierBasisFn k : Torus n → ℂ) ((torusEquivUnitAddTorus n).symm t) =
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) * UnitAddTorus.mFourier k t := by
  simp only [fourierBasisFn_apply, torusEquivUnitAddTorus_symm_apply, UnitAddTorus.mFourier,
    ContinuousMap.coe_mk, fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow]
/-- `equivUnitAddTorusSmooth` sends `fourierBasisFn k` to `(2π)^{-n/2} • mFourierSmooth k`. -/
theorem equivUnitAddTorusSmooth_fourierBasisFn (k : Fin n → ℤ) :
    equivUnitAddTorusSmooth n (fourierBasisFn k) =
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) • TauCeti.UnitAddTorus.mFourierSmooth k := by
  ext t; rw [equivUnitAddTorusSmooth_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
    TauCeti.UnitAddTorus.coe_mFourierSmooth, smul_eq_mul]; exact fourierBasisFn_bridge k t
/-- Polynomial seminorm growth bound for the trigonometric basis functions `fourierBasisFn k`. -/
theorem torusSeminorm_fourierBasisFn_le (m : ℕ) (k : Fin n → ℤ) :
    torusSeminorm n m (fourierBasisFn k) ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) * (1 + freqNorm k) ^ m :=
  torusSeminorm_le_iff.2 fun j hj x ↦ by
    let c : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2)
    have hc : 0 ≤ c := Real.rpow_nonneg (by positivity) _
    rw [show liftToRn (fourierBasisFn k) = (c : ℂ) • (cexp ∘ freqPhaseCLM k) from funext fun y ↦ by
        rw [liftToRn_fourierBasisFn, fourierBasisLift_def, Pi.smul_apply, Function.comp_apply,
          freqPhaseCLM_apply, smul_eq_mul],
      iteratedFDeriv_const_smul_apply
        ((Complex.contDiff_exp.comp (freqPhaseCLM k).contDiff).of_le (mod_cast le_top)).contDiffAt,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg hc,
      (freqPhaseCLM k).iteratedFDeriv_comp_right (Complex.contDiff_exp (n := j)) x le_rfl]
    refine mul_le_mul_of_nonneg_left
      ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_) hc
    have h1 : ‖cexp (freqPhaseCLM k x)‖ = 1 := by
      rw [freqPhaseCLM_apply, Complex.norm_exp,
        show (Complex.I * ∑ i : Fin n, (k i : ℂ) * (x i : ℂ)).re = 0 by
          rw [show (∑ i : Fin n, (k i : ℂ) * (x i : ℂ)) =
              ((∑ i : Fin n, (k i : ℝ) * x i : ℝ) : ℂ) by push_cast; rfl,
            mul_comm, Complex.mul_I_re, Complex.ofReal_im, neg_zero]]; simp
    rw [TauCeti.norm_iteratedFDeriv_real_cexp, h1, one_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact (pow_le_pow_left₀ (norm_nonneg _)
      ((opNorm_freqPhaseCLM_le k).trans (le_add_of_nonneg_left zero_le_one)) j).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (freqNorm_nonneg k)) hj)
private theorem two_pi_rpow_mul_self (n : ℕ) :
    (2 * Real.pi) ^ n * ((2 * Real.pi) ^ (-(n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2)) = 1 := by
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [← Real.rpow_add hpos, ← Real.rpow_natCast, ← Real.rpow_add hpos]; ring_nf; simp
private theorem two_pi_rpow_cancel (n : ℕ) :
    (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) =
      1 := by
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [← Complex.ofReal_mul, ← Real.rpow_add hpos]; ring_nf; simp
/-- Orthonormality of `fourierBasisFn` in `L²(𝕋ⁿ, torusMeasure n)`. -/
theorem orthonormal_fourierBasisFn (k l : Fin n → ℤ) :
    ∫ z, fourierBasisFn k z * conj (fourierBasisFn l z) ∂(torusMeasure n) =
      if k = l then 1 else 0 := by
  rw [integral_torusMeasure_eq_unitAddTorus,
    show (fun t : UnitAddTorus (Fin n) ↦
        fourierBasisFn k ((torusEquivUnitAddTorus n).symm t) *
          conj (fourierBasisFn l ((torusEquivUnitAddTorus n).symm t))) =
      fun t ↦ (((2 * Real.pi) ^ (-(n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        (UnitAddTorus.mFourier (-l) t • UnitAddTorus.mFourier k t) from funext fun t ↦ by
      rw [fourierBasisFn_bridge, fourierBasisFn_bridge, map_mul, Complex.conj_ofReal,
        ← UnitAddTorus.mFourier_neg]; simp only [Complex.ofReal_mul, smul_eq_mul]; ring,
    integral_const_mul, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, two_pi_rpow_mul_self, Complex.ofReal_one, one_mul]
  classical simp [Pi.single_apply, eq_comm]
/-- Distributional pairing of trigonometric basis elements: `𝐟_l(f_k) = δ_{l, -k}`. -/
theorem regularDistOfSmooth_fourierBasisFn (l k : Fin n → ℤ) :
    regularDistOfSmooth (fourierBasisFn l) (fourierBasisFn k) = if l = -k then 1 else 0 := by
  rw [regularDistOfSmooth_apply,
    show (fun z : Torus n ↦ fourierBasisFn l z * fourierBasisFn k z) =
      fun z ↦ fourierBasisFn l z * conj (fourierBasisFn (-k) z) from
      funext fun z ↦ by rw [← SmoothTorus.coe_star, star_fourierBasisFn, neg_neg],
    orthonormal_fourierBasisFn]
/-- The `k`-th Fourier coefficient `C_k(f) = ∫_{[-π,π]ⁿ} f_π(x) conj(g_k(x)) dx`. -/
def fourierCoeff (f : Torus n → ℂ) (k : Fin n → ℤ) : ℂ :=
  ∫ x in piCube n, liftToRn f x * conj (fourierBasisLift k x)
theorem fourierCoeff_def (f : Torus n → ℂ) (k : Fin n → ℤ) :
    fourierCoeff f k = ∫ x in piCube n, liftToRn f x * conj (fourierBasisLift k x) := (rfl)
/-- Express `fourierCoeff f k` as an integral over `𝕋ⁿ` against `torusMeasure n`. -/
theorem fourierCoeff_eq_integral_torusMeasure (f : Torus n → ℂ) (k : Fin n → ℤ) :
    fourierCoeff f k = ∫ z, f z * conj (fourierBasisFn k z) ∂(torusMeasure n) := by
  rw [integral_torusMeasure_eq_setIntegral_piCube, fourierCoeff_def]
  congr 1; funext x; simp only [liftToRn_apply, ← liftToRn_fourierBasisFn]
/-- Bridge between `fourierCoeff f k` and `UnitAddTorus.mFourierCoeff`. -/
theorem fourierCoeff_eq_unitAddTorus (f : Torus n → ℂ) (k : Fin n → ℤ) :
    fourierCoeff f k = ((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) *
      UnitAddTorus.mFourierCoeff (f ∘ (torusEquivUnitAddTorus n).symm) k := by
  rw [fourierCoeff_eq_integral_torusMeasure, integral_torusMeasure_eq_unitAddTorus,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    show (fun t : UnitAddTorus (Fin n) ↦ f ((torusEquivUnitAddTorus n).symm t) *
          conj (fourierBasisFn k ((torusEquivUnitAddTorus n).symm t))) =
      fun t ↦ (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        (UnitAddTorus.mFourier (-k) t • (f ∘ (torusEquivUnitAddTorus n).symm) t) from
      funext fun t ↦ by
        rw [fourierBasisFn_bridge, map_mul, Complex.conj_ofReal, ← UnitAddTorus.mFourier_neg]
        simp only [Function.comp_apply, smul_eq_mul]; ring,
    integral_const_mul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2; have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_add hpos]; congr 1; ring
/-- Complex conjugation reflects Fourier indices: `conj (C_k(f)) = C_{-k}(conj f)`. -/
theorem conj_fourierCoeff (f : Torus n → ℂ) (k : Fin n → ℤ) :
    conj (fourierCoeff f k) = fourierCoeff (fun z ↦ conj (f z)) (-k) := by
  rw [fourierCoeff_def, fourierCoeff_def, ← integral_conj]
  congr 1; funext x; simp [map_mul, conj_fourierBasisLift]
/-- Almost-everywhere equal functions on `𝕋ⁿ` have identical Fourier coefficients. -/
theorem fourierCoeff_congr_ae {f g : Torus n → ℂ} (h : f =ᵐ[torusMeasure n] g) (k : Fin n → ℤ) :
    fourierCoeff f k = fourierCoeff g k := by
  rw [fourierCoeff_eq_integral_torusMeasure, fourierCoeff_eq_integral_torusMeasure]
  exact integral_congr_ae (by filter_upwards [h] with z hz; rw [hz])
@[simp] theorem fourierCoeff_fourierBasisFn (l k : Fin n → ℤ) :
    fourierCoeff (fourierBasisFn l) k = if l = k then 1 else 0 := by
  rw [fourierCoeff_eq_integral_torusMeasure, orthonormal_fourierBasisFn]
/-- Integrable functions on `𝕋ⁿ` with the same Fourier coefficients agree almost everywhere. -/
theorem ae_eq_of_forall_fourierCoeff_eq {f g : Torus n → ℂ} (hf : Integrable f (torusMeasure n))
    (hg : Integrable g (torusMeasure n))
    (h : ∀ k : Fin n → ℤ, fourierCoeff f k = fourierCoeff g k) : f =ᵐ[torusMeasure n] g := by
  let fU := f ∘ (torusEquivUnitAddTorus n).symm; let gU := g ∘ (torusEquivUnitAddTorus n).symm
  have hfU := integrable_torusMeasure_iff_unitAddTorus.1 hf
  have hgU := integrable_torusMeasure_iff_unitAddTorus.1 hg
  have hcoeff (k : Fin n → ℤ) : UnitAddTorus.mFourierCoeff (fU - gU) k = 0 := by
    have hmk := mul_left_cancel₀ (Complex.ofReal_ne_zero.2
      (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _).ne')
      (by simpa [fourierCoeff_eq_unitAddTorus] using h k)
    have hint (u : UnitAddTorus (Fin n) → ℂ) (hu : Integrable u volume) :
        Integrable (fun t ↦ UnitAddTorus.mFourier (-k) t • u t) volume :=
      hu.bdd_smul 1 (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable
        (ae_of_all _ fun t ↦
          ((UnitAddTorus.mFourier (-k)).norm_coe_le_norm t).trans_eq UnitAddTorus.mFourier_norm)
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      show (fun t ↦ UnitAddTorus.mFourier (-k) t • (fU - gU) t) =
        fun t ↦ UnitAddTorus.mFourier (-k) t • fU t - UnitAddTorus.mFourier (-k) t • gU t from
        funext fun t ↦ smul_sub _ _ _, integral_sub (hint _ hfU) (hint _ hgU),
      ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, hmk, sub_self]
  refine ae_eq_torusMeasure_of_unitAddTorus ?_
  filter_upwards [integrable_unitAddTorus_ae_eq_zero_of_mFourierCoeff_eq_zero (hfU.sub hgU) hcoeff]
    with t ht; exact sub_eq_zero.1 ht
/-- The orthonormal trigonometric Hilbert basis `{[f_k]}` of `Lp ℂ 2 (torusMeasure n)`. -/
def fourierHilbertBasis (n : ℕ) : HilbertBasis (Fin n → ℤ) ℂ (Lp ℂ 2 (torusMeasure n)) :=
  HilbertBasis.mkOfOrthogonalEqBot (v := fun k : Fin n → ℤ ↦ (fourierBasisFn k).toLp 2)
    (by
      rw [orthonormal_iff_ite]; intro k l; rw [L2.inner_def, integral_congr_ae (by
          filter_upwards [(fourierBasisFn k).coeFn_toLp 2, (fourierBasisFn l).coeFn_toLp 2] with
            z hk hl; rw [hk, hl, RCLike.inner_apply]), orthonormal_fourierBasisFn]
      by_cases hkl : k = l <;> simp [hkl, eq_comm])
    (by
      rw [Submodule.eq_bot_iff]; intro f hf
      have hcoeff (k : Fin n → ℤ) : fourierCoeff (f : Torus n → ℂ) k = 0 := by
        have h0 : inner ℂ ((fourierBasisFn k).toLp 2) f = 0 :=
          (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨k, rfl⟩)
        rw [L2.inner_def] at h0; rw [fourierCoeff_eq_integral_torusMeasure, ← h0]
        exact integral_congr_ae (by
          filter_upwards [(fourierBasisFn k).coeFn_toLp 2] with z hz; rw [hz, RCLike.inner_apply])
      exact Lp.ext ((ae_eq_of_forall_fourierCoeff_eq ((Lp.memLp f).integrable one_le_two)
        (integrable_zero _ _ _) fun k ↦ by
          rw [hcoeff k, fourierCoeff_eq_integral_torusMeasure]; simp).trans
        (Lp.coeFn_zero ℂ 2 (torusMeasure n)).symm))
@[simp] theorem coe_fourierHilbertBasis (n : ℕ) (k : Fin n → ℤ) :
    fourierHilbertBasis n k = (fourierBasisFn k).toLp 2 := by
  change (HilbertBasis.mkOfOrthogonalEqBot _ _ : _ → _) k = _
  simp [HilbertBasis.coe_mkOfOrthogonalEqBot]
/-- The `k`-th coordinate of `f ∈ L²(𝕋ⁿ)` in `fourierHilbertBasis n` is `fourierCoeff f k`. -/
@[simp] theorem fourierHilbertBasis_repr (f : Lp ℂ 2 (torusMeasure n)) (k : Fin n → ℤ) :
    (fourierHilbertBasis n).repr f k = fourierCoeff f k := by
  rw [HilbertBasis.repr_apply_apply, coe_fourierHilbertBasis, L2.inner_def,
    fourierCoeff_eq_integral_torusMeasure]
  exact integral_congr_ae (by
    filter_upwards [(fourierBasisFn k).coeFn_toLp 2] with z hz; rw [hz, RCLike.inner_apply])
/-- The `k`-th distributional Fourier coefficient `c_k(u) = u(f_{-k})` of `u ∈ 𝓓'(𝕋ⁿ)`. -/
def distFourierCoeff (u : PeriodicDist n) (k : Fin n → ℤ) : ℂ := u (fourierBasisFn (-k))
theorem distFourierCoeff_def (u : PeriodicDist n) (k : Fin n → ℤ) :
    distFourierCoeff u k = u (fourierBasisFn (-k)) := (rfl)
@[simp] theorem distFourierCoeff_zero (k : Fin n → ℤ) :
    distFourierCoeff (0 : PeriodicDist n) k = 0 := by simp [distFourierCoeff_def]
@[simp] theorem distFourierCoeff_add (u v : PeriodicDist n) (k) :
    distFourierCoeff (u + v) k = distFourierCoeff u k + distFourierCoeff v k := by
  simp [distFourierCoeff_def]
@[simp] theorem distFourierCoeff_sub (u v : PeriodicDist n) (k) :
    distFourierCoeff (u - v) k = distFourierCoeff u k - distFourierCoeff v k := by
  simp [distFourierCoeff_def]
@[simp] theorem distFourierCoeff_neg (u : PeriodicDist n) (k : Fin n → ℤ) :
    distFourierCoeff (-u) k = -distFourierCoeff u k := by simp [distFourierCoeff_def]
@[simp] theorem distFourierCoeff_smul (c : ℂ) (u : PeriodicDist n) (k : Fin n → ℤ) :
    distFourierCoeff (c • u) k = c * distFourierCoeff u k := by simp [distFourierCoeff_def]
/-- Remark `relation_between_Fourier_coefficients` for `L^p` functions: `c_k(𝐟) = C_k(f)`. -/
@[simp] theorem distFourierCoeff_regularDistOfLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (torusMeasure n)) (k : Fin n → ℤ) :
    distFourierCoeff (regularDistOfLp f) k = fourierCoeff f k := by
  rw [distFourierCoeff_def, regularDistOfLp_apply, fourierCoeff_eq_integral_torusMeasure]
  congr 1; funext z; rw [← SmoothTorus.coe_star, star_fourierBasisFn]
/-- Remark `relation_between_Fourier_coefficients` for smooth functions: `c_k(𝐟) = C_k(f)`. -/
@[simp] theorem distFourierCoeff_regularDistOfSmooth (f : SmoothTorus n) (k : Fin n → ℤ) :
    distFourierCoeff (regularDistOfSmooth f) k = fourierCoeff f k := by
  rw [regularDistOfSmooth, distFourierCoeff_regularDistOfLp]
  exact fourierCoeff_congr_ae (f.coeFn_toLp 1) k
/-- The embedding `regularDistOfLp : Lp ℂ p (torusMeasure n) → PeriodicDist n` is injective. -/
theorem regularDistOfLp_injective {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Function.Injective (regularDistOfLp (n := n) (p := p)) := fun f g hfg ↦
  Lp.ext <| ae_eq_of_forall_fourierCoeff_eq ((Lp.memLp f).integrable Fact.out)
    ((Lp.memLp g).integrable Fact.out) fun k ↦ by
      rw [← distFourierCoeff_regularDistOfLp, ← distFourierCoeff_regularDistOfLp, hfg]
/-- The regular distribution embedding `regularDistOfSmooth` is injective. -/
theorem regularDistOfSmooth_injective : Function.Injective (regularDistOfSmooth (n := n)) := by
  intro f g hfg; let e := torusEquivUnitAddTorus n
  have hae : (f : Torus n → ℂ) =ᵐ[torusMeasure n] (g : Torus n → ℂ) := (f.coeFn_toLp 1).symm.trans
    ((Lp.ext_iff.1 (regularDistOfLp_injective hfg)).trans (g.coeFn_toLp 1))
  have hc0 : ENNReal.ofReal ((2 * Real.pi) ^ n) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have haeU : f ∘ e.symm =ᵐ[volume] g ∘ e.symm := by
    simpa [Filter.EventuallyEq, ae_iff, smul_apply, hc0] using
      (measurePreserving_torusEquiv_symm n).quasiMeasurePreserving.ae_eq_comp hae
  have heqU := Measure.eq_of_ae_eq haeU (f.continuous.comp e.symm.continuous)
    (g.continuous.comp e.symm.continuous)
  exact SmoothTorus.ext fun z ↦ by simpa using congrFun heqU (e z)

/-! ### Section 5: Classical periodic Fourier convergence results (Section 3) -/

/-- A sequence `c : (Fin n → ℤ) → ℂ` has at most polynomial growth:
`∃ m K, 0 < K ∧ ∀ k, ‖c k‖ ≤ K * (1 + |k|)^m` (repaired weight for `k = 0`). -/
def HasPolyGrowth (c : (Fin n → ℤ) → ℂ) : Prop :=
  ∃ m : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ k : Fin n → ℤ, ‖c k‖ ≤ K * (1 + freqNorm k) ^ m
@[simp] theorem hasPolyGrowth_iff {c : (Fin n → ℤ) → ℂ} :
    HasPolyGrowth c ↔
      ∃ m : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ k : Fin n → ℤ, ‖c k‖ ≤ K * (1 + freqNorm k) ^ m := by rfl
/-- A sequence `c` is rapidly decreasing: `∀ N, ∃ K > 0, ∀ k, ‖c k‖ ≤ K / (1 + |k|^N)`. -/
def HasRapidDecay (c : (Fin n → ℤ) → ℂ) : Prop :=
  ∀ N : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ k : Fin n → ℤ, ‖c k‖ ≤ K / (1 + freqNorm k ^ N)
@[simp] theorem hasRapidDecay_iff {c : (Fin n → ℤ) → ℂ} :
    HasRapidDecay c ↔
      ∀ N : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ k : Fin n → ℤ, ‖c k‖ ≤ K / (1 + freqNorm k ^ N) := by rfl
/-- The finite Euclidean frequency ball `{k ∈ ℤⁿ | |k| ≤ m}` for spherical partial sums. -/
def freqBall (n : ℕ) (m : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(m : ℤ)) (m : ℤ)).filter
    fun k ↦ ∑ i : Fin n, (k i) ^ 2 ≤ (m : ℤ) ^ 2
@[simp] theorem mem_freqBall {m : ℕ} {k : Fin n → ℤ} : k ∈ freqBall n m ↔ freqNorm k ≤ m := by
  have hsq : (∑ i : Fin n, (k i) ^ 2 ≤ (m : ℤ) ^ 2) ↔ freqNorm k ≤ (m : ℝ) := by
    rw [freqNorm_def, Real.sqrt_le_iff]
    exact ⟨fun h ↦ ⟨Nat.cast_nonneg m, by rw [freqNormSq_def]; exact_mod_cast h⟩,
      fun ⟨_, h⟩ ↦ by rw [freqNormSq_def] at h; exact_mod_cast h⟩
  simp only [freqBall, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, hsq,
    and_iff_right_iff_imp]
  intro hk i
  have h2 := abs_le.1 <| Int.norm_eq_abs _ ▸
    (norm_le_pi_norm k i).trans ((norm_le_freqNorm k).trans hk)
  exact ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
/-- The spherical frequency balls `freqBall n m` are cofinal in `Finset (Fin n → ℤ)`. -/
theorem tendsto_freqBall_atTop (n : ℕ) : Tendsto (freqBall n) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro s
  refine ⟨s.sup fun k ↦ ⌈freqNorm k⌉₊, fun m hm k hk ↦ mem_freqBall.2 <| (Nat.le_ceil _).trans ?_⟩
  exact_mod_cast (Finset.le_sup (f := fun k ↦ ⌈freqNorm k⌉₊) hk).trans hm
private theorem summable_inv_one_add_norm_pow (n : ℕ) :
    Summable fun k : Fin n → ℤ ↦ ((1 + ‖k‖) ^ (n + 1))⁻¹ := by
  simpa [Fintype.card_fin] using TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin n)
/-- **Proposition `periodic_function_Fourier_coefficients`**: the Fourier series of any
`f ∈ 𝓓(𝕋ⁿ)` converges unconditionally to `f` in the Fréchet topology of `𝓓(𝕋ⁿ)`. -/
theorem hasSum_fourierSeries_smoothTorus (f : SmoothTorus n) :
    HasSum (fun k : Fin n → ℤ ↦ fourierCoeff f k • fourierBasisFn k) f := by
  rw [HasSum, SummationFilter.unconditional_filter,
    (withSeminorms_torusSeminormFamily n).tendsto_nhds]
  intro m ε hε; let g := equivUnitAddTorusSmooth n f
  filter_upwards [TauCeti.UnitAddTorus.eventually_derivBound_sub_sum g.2 m (half_pos hε)] with s hs
  rw [torusSeminormFamily_apply, ← map_neg_eq_map, neg_sub]
  have heq : (equivUnitAddTorusSmooth n
      (f - ∑ k ∈ s, fourierCoeff f k • fourierBasisFn k) : UnitAddTorus (Fin n) → ℂ) =
      (g : UnitAddTorus (Fin n) → ℂ) -
        ∑ k ∈ s, UnitAddTorus.mFourierCoeff (g : UnitAddTorus (Fin n) → ℂ) k •
          ⇑(UnitAddTorus.mFourier k) := by
    ext t
    simp only [map_sub, map_sum, map_smul, equivUnitAddTorusSmooth_fourierBasisFn,
      Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      TauCeti.UnitAddTorus.coe_mFourierSmooth, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fourierCoeff_eq_unitAddTorus, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    set a := (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ)
    set b := (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ)
    set c := UnitAddTorus.mFourierCoeff (g : UnitAddTorus (Fin n) → ℂ) k
    change a * c * (b * UnitAddTorus.mFourier k t) = c * UnitAddTorus.mFourier k t
    rw [show a * c * (b * UnitAddTorus.mFourier k t) = (a * b) * (c * UnitAddTorus.mFourier k t)
      by ring, two_pi_rpow_cancel, one_mul]
  exact (torusSeminorm_le_of_derivBound (heq.symm ▸ hs)).trans_lt (half_lt_self hε)
/-- **Proposition `periodic_distribution_Fourier_coefficients` (growth bound)**:
the distributional Fourier coefficients of any `u ∈ 𝓓'(𝕋ⁿ)` have at most polynomial growth. -/
theorem hasPolyGrowth_distFourierCoeff (u : PeriodicDist n) :
    HasPolyGrowth (distFourierCoeff u) := by
  obtain ⟨m, C, hC, hbound⟩ := (continuousLinearMap_iff_exists_bound u.toLinearMap).1 u.continuous
  refine ⟨m, C * (2 * Real.pi) ^ (-(n : ℝ) / 2) + 1,
    add_pos_of_nonneg_of_pos (mul_nonneg hC (Real.rpow_nonneg (by positivity) _)) one_pos,
    fun k ↦ ?_⟩
  have h2 := torusSeminorm_fourierBasisFn_le m (-k); rw [freqNorm_neg] at h2
  have h3 : (0 : ℝ) ≤ (1 + freqNorm k) ^ m := pow_nonneg (by linarith [freqNorm_nonneg k]) m
  exact ((hbound _).trans (mul_le_mul_of_nonneg_left h2 hC)).trans (by nlinarith)
private theorem regularDistOfSmooth_fourierBasisFn_apply (k : Fin n → ℤ) (φ : SmoothTorus n) :
    regularDistOfSmooth (fourierBasisFn k) φ = fourierCoeff φ (-k) := by
  rw [regularDistOfSmooth_apply, fourierCoeff_eq_integral_torusMeasure]
  congr 1; funext z; rw [← SmoothTorus.coe_star, star_fourierBasisFn, neg_neg, mul_comm]
/-- **Proposition `periodic_distribution_Fourier_coefficients` (series expansion)**:
for every `u ∈ 𝓓'(𝕋ⁿ)`, `∑ k, c_k(u) • 𝐟_k` converges unconditionally to `u` in `𝓓'(𝕋ⁿ)`. -/
theorem hasSum_fourierSeries_periodicDist (u : PeriodicDist n) :
    HasSum (fun k : Fin n → ℤ ↦
      distFourierCoeff u k • regularDistOfSmooth (fourierBasisFn k)) u := by
  rw [HasSum, SummationFilter.unconditional_filter, tendsto_periodicDist_iff]; intro φ
  rw [show (fun s : Finset (Fin n → ℤ) ↦
        (∑ k ∈ s, distFourierCoeff u k • regularDistOfSmooth (fourierBasisFn k)) φ) =
      fun s ↦ ∑ k ∈ s, fourierCoeff φ (-k) * u (fourierBasisFn (-k)) from funext fun s ↦ by
    simp only [sum_apply, smul_apply, smul_eq_mul, regularDistOfSmooth_fourierBasisFn_apply,
      distFourierCoeff_def, mul_comm]]
  exact (Equiv.neg (Fin n → ℤ)).hasSum_iff.2 <|
    ((hasSum_fourierSeries_smoothTorus φ).map u.toLinearMap.toAddMonoidHom u.continuous
      ).congr_fun fun k ↦ by
        change _ = u (fourierCoeff φ k • fourierBasisFn k); rw [map_smul, smul_eq_mul]
/-- Spherical partial-sum convergence in `𝓓'(𝕋ⁿ)`: `∑_{|k| ≤ m} c_k(u) • 𝐟_k → u`. -/
theorem tendsto_spherical_fourierSeries_periodicDist (u : PeriodicDist n) :
    Tendsto (fun m : ℕ ↦
        ∑ k ∈ freqBall n m, distFourierCoeff u k • regularDistOfSmooth (fourierBasisFn k))
      atTop (𝓝 u) := (hasSum_fourierSeries_periodicDist u).comp (tendsto_freqBall_atTop n)
/-- **Remark `D'_Schauder_basis`**: a periodic distribution is determined by its Fourier coeffs. -/
theorem periodicDist_ext_of_distFourierCoeff_eq {u v : PeriodicDist n}
    (h : ∀ k : Fin n → ℤ, distFourierCoeff u k = distFourierCoeff v k) : u = v :=
  (hasSum_fourierSeries_periodicDist u).unique <| by
    simpa only [h] using hasSum_fourierSeries_periodicDist v
/-- **Proposition `periodic_distribution_Fourier_coefficients` (converse)**: every sequence `d` of
at most polynomial growth is the Fourier coefficient sequence of a unique `u₀ ∈ 𝓓'(𝕋ⁿ)`. -/
theorem exists_periodicDist_of_hasPolyGrowth {d : (Fin n → ℤ) → ℂ} (hd : HasPolyGrowth d) :
    ∃! u₀ : PeriodicDist n,
      HasSum (fun k : Fin n → ℤ ↦ d k • regularDistOfSmooth (fourierBasisFn k)) u₀ ∧
        ∀ k : Fin n → ℤ, distFourierCoeff u₀ k = d k := by
  obtain ⟨m, K, hK, hbd⟩ := hd
  let p : ℝ := (2 * Real.pi) ^ ((n : ℝ) / 2); let q : ℝ := K * (1 + Real.sqrt n) ^ m * p
  let C₁ : ℝ := (max 1 (2 * Real.pi * Real.sqrt n)) ^ (m + n + 1)
  let C₂ : ℝ := q * (2 : ℝ) ^ (m + n + 2) * C₁
  have hp : 0 ≤ p := Real.rpow_nonneg (by positivity) _; have hC₂ : 0 ≤ C₂ := by positivity
  have hterm_le (φ : SmoothTorus n) (k : Fin n → ℤ) :
      ‖d k * fourierCoeff φ (-k)‖ ≤
        (C₂ * torusSeminorm n (m + n + 1) φ) * ((1 + ‖k‖) ^ (n + 1))⁻¹ := by
    let g := equivUnitAddTorusSmooth n φ
    let a : ℝ := ‖UnitAddTorus.mFourierCoeff (g : UnitAddTorus (Fin n) → ℂ) (-k)‖
    have hdec := TauCeti.UnitAddTorus.one_add_norm_pow_mul_norm_mFourierCoeff_le_mul_inv (N := m)
      ((TauCeti.UnitAddTorus.mem_smoothFunctions.1 g.2).of_le (mod_cast le_top))
      (by simpa [Fintype.card_fin] using derivBound_of_torusSeminorm (m + n + 1) φ) (-k)
    simp only [Fintype.card_fin, norm_neg] at hdec
    have hdk : ‖d k‖ ≤ K * (1 + Real.sqrt n) ^ m * (1 + ‖k‖) ^ m := (hbd k).trans <| by
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [freqNorm_nonneg k]) (one_add_freqNorm_le k) m) hK.le
    rw [norm_mul, fourierCoeff_eq_unitAddTorus, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp]
    change ‖d k‖ * (p * a) ≤ _
    calc ‖d k‖ * (p * a) ≤ (K * (1 + Real.sqrt n) ^ m * (1 + ‖k‖) ^ m) * (p * a) := by gcongr
      _ = q * ((1 + ‖k‖) ^ m * a) := by simp only [q]; ring
      _ ≤ q * (2 ^ (m + n + 2) * (C₁ * torusSeminorm n (m + n + 1) φ) * ((1 + ‖k‖) ^ (n + 1))⁻¹) :=
            by gcongr
      _ = (C₂ * torusSeminorm n (m + n + 1) φ) * ((1 + ‖k‖) ^ (n + 1))⁻¹ := by simp only [C₂]; ring
  have hsumm (φ : SmoothTorus n) : Summable fun k : Fin n → ℤ ↦ d k * fourierCoeff φ (-k) :=
    Summable.of_norm_bounded
      ((summable_inv_one_add_norm_pow n).mul_left (C₂ * torusSeminorm n (m + n + 1) φ)) (hterm_le φ)
  let L : SmoothTorus n →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ ∑' k : Fin n → ℤ, d k * fourierCoeff φ (-k)
      map_add' := fun φ ψ ↦ by
        simp_rw [← distFourierCoeff_regularDistOfSmooth, regularDistOfSmooth_add,
          distFourierCoeff_add, distFourierCoeff_regularDistOfSmooth, mul_add]
        exact (hsumm φ).tsum_add (hsumm ψ)
      map_smul' := fun c φ ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [show (fun k ↦ d k * fourierCoeff (c • φ) (-k)) =
          fun k ↦ c * (d k * fourierCoeff φ (-k)) from funext fun k ↦ by
            simp only [← distFourierCoeff_regularDistOfSmooth, regularDistOfSmooth_smul,
              distFourierCoeff_smul]; ring, tsum_mul_left] }
  let u₀ : PeriodicDist n := mkPeriodicDist L <| (continuousLinearMap_iff_exists_bound L).2
    ⟨m + n + 1, C₂ * ∑' k : Fin n → ℤ, ((1 + ‖k‖) ^ (n + 1))⁻¹,
      mul_nonneg hC₂ (tsum_nonneg fun _ ↦ by positivity), fun φ ↦
        (norm_tsum_le_tsum_norm (hsumm φ).norm).trans <| ((hsumm φ).norm.tsum_le_tsum (hterm_le φ)
          ((summable_inv_one_add_norm_pow n).mul_left (C₂ * torusSeminorm n (m + n + 1) φ))
          ).trans_eq (by rw [tsum_mul_left]; ring)⟩
  have hu₀_coeff (k : Fin n → ℤ) : distFourierCoeff u₀ k = d k := by
    change ∑' l : Fin n → ℤ, d l * fourierCoeff (fourierBasisFn (-k)) (-l) = d k
    rw [tsum_eq_single k fun l hl ↦ by
      rw [fourierCoeff_fourierBasisFn]; simp [neg_inj, Ne.symm hl]]; simp
  refine ⟨u₀, ⟨?_, hu₀_coeff⟩, fun u₁ ⟨_, h₁⟩ ↦
    periodicDist_ext_of_distFourierCoeff_eq fun k ↦ (h₁ k).trans (hu₀_coeff k).symm⟩
  rw [HasSum, SummationFilter.unconditional_filter, tendsto_periodicDist_iff]; intro φ
  rw [show (fun s : Finset (Fin n → ℤ) ↦
        (∑ k ∈ s, d k • regularDistOfSmooth (fourierBasisFn k)) φ) =
      fun s ↦ ∑ k ∈ s, d k * fourierCoeff φ (-k) from funext fun s ↦ by
    simp only [sum_apply, smul_apply, smul_eq_mul, regularDistOfSmooth_fourierBasisFn_apply]]
  exact (hsumm φ).hasSum
/-- **Remark `Fourier_coefficients_fast_convergence` (part b, forward)**:
the Fourier coefficients of a smooth function `f ∈ 𝓓(𝕋ⁿ)` are rapidly decreasing. -/
theorem hasRapidDecay_fourierCoeff_of_smooth (f : SmoothTorus n) :
    HasRapidDecay (fourierCoeff f) := by
  intro N; let g := equivUnitAddTorusSmooth n f
  obtain ⟨M, hM⟩ := TauCeti.UnitAddTorus.exists_derivBound g.2 N; have hM0 : 0 ≤ M := hM.nonneg
  let p : ℝ := (2 * Real.pi) ^ ((n : ℝ) / 2); have hp : 0 ≤ p := Real.rpow_nonneg (by positivity) _
  let q : ℝ := p * (1 + Real.sqrt n) ^ N * 2; let A : ℝ := q * (2 : ℝ) ^ (N + 1) * M + 1
  refine ⟨A, by positivity, fun k ↦ ?_⟩
  rw [le_div_iff₀ (add_pos_of_pos_of_nonneg one_pos (pow_nonneg (freqNorm_nonneg k) N))]
  let a : ℝ := ‖UnitAddTorus.mFourierCoeff (g : UnitAddTorus (Fin n) → ℂ) k‖
  have hdec := TauCeti.UnitAddTorus.one_add_norm_pow_mul_norm_mFourierCoeff_le
    ((TauCeti.UnitAddTorus.mem_smoothFunctions.1 g.2).of_le (mod_cast le_top)) hM k
  have hfn := freqNorm_nonneg k
  have hfreq : 1 + freqNorm k ^ N ≤ 2 * (1 + Real.sqrt n) ^ N * (1 + ‖k‖) ^ N :=
    (show 1 + freqNorm k ^ N ≤ 2 * (1 + freqNorm k) ^ N by
      linarith [one_le_pow₀ (n := N) (by linarith : (1 : ℝ) ≤ 1 + freqNorm k),
        pow_le_pow_left₀ hfn (by linarith : freqNorm k ≤ 1 + freqNorm k) N]).trans <|
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (one_add_freqNorm_le k) N)
        zero_le_two).trans_eq (by rw [mul_pow]; ring)
  rw [fourierCoeff_eq_unitAddTorus, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp]
  change p * a * (1 + freqNorm k ^ N) ≤ A
  calc p * a * (1 + freqNorm k ^ N) ≤ p * a * (2 * (1 + Real.sqrt n) ^ N * (1 + ‖k‖) ^ N) := by
        gcongr
    _ = q * ((1 + ‖k‖) ^ N * a) := by simp only [q]; ring
    _ ≤ q * (2 ^ (N + 1) * M) := by gcongr
    _ ≤ A := by simp only [A]; linarith
/-- **Remark `Fourier_coefficients_inverse_fast_convergence` (part 2)**: every rapidly decreasing
sequence `c` is the Fourier coefficient sequence of an `f ∈ 𝓓(𝕋ⁿ)` with `∑ c_k • f_k = f`. -/
theorem exists_smoothTorus_of_hasRapidDecay {c : (Fin n → ℤ) → ℂ} (hc : HasRapidDecay c) :
    ∃ f : SmoothTorus n,
      HasSum (fun k : Fin n → ℤ ↦ c k • fourierBasisFn k) f ∧
        ∀ k : Fin n → ℤ, fourierCoeff f k = c k := by
  let r : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2); have hr : 0 ≤ r := Real.rpow_nonneg (by positivity) _
  let d : (Fin n → ℤ) → ℂ := fun k ↦ (r : ℂ) * c k
  have hbd : ∀ N : ℕ, ∃ C : ℝ, ∀ k : Fin n → ℤ, ‖k‖ ^ N * ‖d k‖ ≤ C := fun N ↦ by
    obtain ⟨K, _, hKc⟩ := hc N; refine ⟨r * K, fun k ↦ ?_⟩
    have hpos : (0 : ℝ) < 1 + freqNorm k ^ N :=
      add_pos_of_pos_of_nonneg one_pos (pow_nonneg (freqNorm_nonneg k) N)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
    exact (mul_le_mul ((pow_le_pow_left₀ (norm_nonneg k) (norm_le_freqNorm k) N).trans
        (le_add_of_nonneg_left zero_le_one)) (mul_le_mul_of_nonneg_left (hKc k) hr)
      (mul_nonneg hr (norm_nonneg _)) hpos.le).trans_eq (by field_simp)
  let g : TauCeti.UnitAddTorus.smoothFunctions (Fin n) :=
    ⟨_, TauCeti.UnitAddTorus.tsum_smul_mFourier_mem_smoothFunctions_of_bounded hbd⟩
  let f : SmoothTorus n := (equivUnitAddTorusSmooth n).symm g
  have hsum_d : Summable fun k : Fin n → ℤ ↦ ‖d k‖ := by
    obtain ⟨C₀, hC₀⟩ := hbd 0; obtain ⟨C₁, hC₁⟩ := hbd (n + 1)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_inv_one_add_norm_pow n).mul_left (2 ^ (n + 1) * (max C₀ 0 + max C₁ 0)))
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hpow : (1 + ‖k‖) ^ (n + 1) ≤ 2 ^ (n + 1) * (1 + ‖k‖ ^ (n + 1)) :=
      (add_pow_le zero_le_one (norm_nonneg k) (n + 1)).trans <| by
        rw [one_pow]; gcongr; exacts [one_le_two, Nat.sub_le _ _]
    have h0 : ‖d k‖ ≤ max C₀ 0 := (by simpa using hC₀ k : ‖d k‖ ≤ C₀).trans (le_max_left _ _)
    have h1 : ‖k‖ ^ (n + 1) * ‖d k‖ ≤ max C₁ 0 := (hC₁ k).trans (le_max_left _ _)
    calc ‖d k‖ * (1 + ‖k‖) ^ (n + 1) ≤ ‖d k‖ * (2 ^ (n + 1) * (1 + ‖k‖ ^ (n + 1))) := by gcongr
      _ = 2 ^ (n + 1) * (‖d k‖ + ‖k‖ ^ (n + 1) * ‖d k‖) := by ring
      _ ≤ 2 ^ (n + 1) * (max C₀ 0 + max C₁ 0) := by gcongr
  have hcoeff (k : Fin n → ℤ) : fourierCoeff f k = c k := by
    rw [fourierCoeff_eq_unitAddTorus,
      show f ∘ (torusEquivUnitAddTorus n).symm = (g : UnitAddTorus (Fin n) → ℂ) from
        funext fun t ↦ by simp [f],
      TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier hsum_d k]
    simp only [d, r, ← mul_assoc, two_pi_rpow_cancel, one_mul]
  exact ⟨f, by simpa only [hcoeff] using hasSum_fourierSeries_smoothTorus f, hcoeff⟩
/-- `L²(𝕋ⁿ)` Fourier series convergence: every `f ∈ L²(𝕋ⁿ)` is the `L²`-sum of `C_k(f) • f_k`. -/
theorem hasSum_fourierSeries_L2 (f : Lp ℂ 2 (torusMeasure n)) :
    HasSum (fun k : Fin n → ℤ ↦ fourierCoeff f k • (fourierBasisFn k).toLp 2) f := by
  simpa only [coe_fourierHilbertBasis, fourierHilbertBasis_repr] using
    (fourierHilbertBasis n).hasSum_repr f
/-- **Parseval's identity** for `L²(𝕋ⁿ)`: `∑ k, ‖C_k(f)‖² = ∫ ‖f‖² ∂(torusMeasure n)`. -/
theorem hasSum_norm_sq_fourierCoeff_eq_integral {f : Torus n → ℂ}
    (hf : MemLp f 2 (torusMeasure n)) :
    HasSum (fun k : Fin n → ℤ ↦ ‖fourierCoeff f k‖ ^ 2) (∫ z, ‖f z‖ ^ 2 ∂(torusMeasure n)) := by
  let fLp : Lp ℂ 2 (torusMeasure n) := hf.toLp f
  have hterm (k : Fin n → ℤ) :
      RCLike.re (inner ℂ fLp (fourierHilbertBasis n k) * inner ℂ (fourierHilbertBasis n k) fLp) =
        ‖fourierCoeff f k‖ ^ 2 := by
    have hc : inner ℂ (fourierHilbertBasis n k) fLp = fourierCoeff f k := by
      rw [← HilbertBasis.repr_apply_apply, fourierHilbertBasis_repr,
        fourierCoeff_congr_ae hf.coeFn_toLp]
    rw [← inner_conj_symm, hc, Complex.conj_mul', ← Complex.ofReal_pow]; exact Complex.ofReal_re _
  have hrhs : RCLike.re (inner ℂ fLp fLp) = ∫ z, ‖f z‖ ^ 2 ∂(torusMeasure n) := by
    rw [L2.inner_def, ← integral_re (L2.integrable_inner fLp fLp)]
    refine integral_congr_ae (hf.coeFn_toLp.mono fun z hz ↦ ?_)
    dsimp only [fLp]; rw [hz, RCLike.inner_apply, Complex.mul_conj', ← Complex.ofReal_pow]
    exact Complex.ofReal_re _
  simpa only [hterm, hrhs] using
    RCLike.hasSum_re ℂ ((fourierHilbertBasis n).hasSum_inner_mul_inner fLp fLp)
/-- **Remark `Fourier_coefficients_inverse_fast_convergence` (part 1)**: every square-summable
sequence `c` is the Fourier coefficient sequence of an `f ∈ L²(𝕋ⁿ)` with `∑ c_k • f_k = f`. -/
theorem exists_memLp_two_of_summable_norm_sq {c : (Fin n → ℤ) → ℂ}
    (hc : Summable fun k : Fin n → ℤ ↦ ‖c k‖ ^ 2) :
    ∃ f : Lp ℂ 2 (torusMeasure n),
      HasSum (fun k : Fin n → ℤ ↦ c k • (fourierBasisFn k).toLp 2) f ∧
        ∀ k : Fin n → ℤ, fourierCoeff f k = c k := by
  have hc_mem : Memℓp c 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hc
  let f : Lp ℂ 2 (torusMeasure n) := (fourierHilbertBasis n).repr.symm ⟨c, hc_mem⟩
  have hcoeff (k : Fin n → ℤ) : fourierCoeff f k = c k := by
    rw [← fourierHilbertBasis_repr]; simp [f]
  exact ⟨f, by simpa only [hcoeff] using hasSum_fourierSeries_L2 f, hcoeff⟩
/-- **Remark `Fourier_coefficients_fast_convergence` (part a)**: an integrable function on `𝕋ⁿ`
belongs to `L²(𝕋ⁿ)` iff its Fourier coefficients are square-summable. -/
theorem memLp_two_iff_summable_norm_sq_fourierCoeff {f : Torus n → ℂ}
    (hf : Integrable f (torusMeasure n)) :
    MemLp f 2 (torusMeasure n) ↔ Summable fun k : Fin n → ℤ ↦ ‖fourierCoeff f k‖ ^ 2 := by
  refine ⟨fun hf2 ↦ (hasSum_norm_sq_fourierCoeff_eq_integral hf2).summable, fun hsum ↦ ?_⟩
  obtain ⟨g, _, hg⟩ := exists_memLp_two_of_summable_norm_sq hsum
  exact (Lp.memLp g).ae_eq (ae_eq_of_forall_fourierCoeff_eq hf ((Lp.memLp g).integrable one_le_two)
    fun k ↦ (hg k).symm).symm
/-- **Remark `Fourier_coefficients_fast_convergence` (part b, a.e.)**: an integrable function on
`𝕋ⁿ` agrees a.e. with a smooth function iff its Fourier coefficients are rapidly decreasing. -/
theorem ae_eq_smoothTorus_iff_hasRapidDecay {f : Torus n → ℂ}
    (hf : Integrable f (torusMeasure n)) :
    (∃ g : SmoothTorus n, f =ᵐ[torusMeasure n] g) ↔ HasRapidDecay (fourierCoeff f) := by
  refine ⟨fun ⟨g, hfg⟩ ↦ ?_, fun hdec ↦ ?_⟩
  · rw [show fourierCoeff f = fourierCoeff g from funext (fourierCoeff_congr_ae hfg)]
    exact hasRapidDecay_fourierCoeff_of_smooth g
  · obtain ⟨g, _, hg⟩ := exists_smoothTorus_of_hasRapidDecay hdec
    exact ⟨g, ae_eq_of_forall_fourierCoeff_eq hf g.integrable fun k ↦ (hg k).symm⟩

end Papers.arxiv_2212_05681
