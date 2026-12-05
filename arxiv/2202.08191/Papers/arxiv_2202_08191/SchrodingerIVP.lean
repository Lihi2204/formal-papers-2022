module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Rahm, "Sampling The Lowest Eigenfunction
   to Recover the Potential in a One-Dimensional Schrödinger Equation", arXiv:2202.08191 (v1,
   2022-02-16), https://arxiv.org/abs/2202.08191. Original paper copyright (c) 2022 Rob Rahm,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (CC BY 4.0 Section 5, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.ODE.CrumDarboux
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D Schrödinger Dirichlet BVP and Fundamental IVP Solutions

Formalization of the one-dimensional Schrödinger boundary-value problem
`-y'' + q y = λ y` on `[0, 1]` with Dirichlet boundary conditions `y(0) = y(1) = 0`, its
Carathéodory $L^2([0, 1])$ well-posedness via the 2D first-order system, the fundamental initial
value solutions `y₁(·, λ, q)` and `y₂(·, λ, q)`, Wronskian conservation, uniform Grönwall
$L^\infty$ bounds, constant-potential shift equivariance, and closed forms at `q = 0`.

## Main declarations

* Unit interval $L^2$ carrier (`unitIntervalMeasure`, `L2Unit`,
  `isFiniteMeasure_unitIntervalMeasure`, `integrableOn_l2Unit`, `intervalIntegrable_of_l2Unit`,
  `l2Unit_l1_norm_le`, `constL2Unit`, `toL2Unit`, `continuousOnToL2Unit`).
* Carathéodory and classical Schrödinger ODE predicates (`IsSchrodingerSolOn`,
  `IsSchrodingerIVPSolOn`, `IsSchrodingerDirichletEigenpair`, regularity and `C²` bridge to
  `ODE.schrodingerOp`).
* Carathéodory fundamental solutions (`schrodingerField`,
  `isCaratheodoryLipschitzOn_schrodingerField`, `schrodingerSol`, `schrodingerSolDeriv`,
  `schrodingerY1`, `schrodingerY2`, `schrodingerY1Deriv`, `schrodingerY2Deriv`, uniqueness,
  linearity, a.e. potential congruence, and Dirichlet eigenvalue characterization).
* Structural properties (`wronskian_schrodingerY1_schrodingerY2`, uniform Grönwall bounds,
  constant-shift equivariance, `freeKernelSin`, and `q = 0` closed forms for `0 < λ` and `λ = 0`).

## Source correspondence

* `paper.tex` (`arXiv:2202.08191v1`, 2022-02-16):
  * Section 1 (, `lines 173–225`): Dirichlet BVP `-y'' + q y = λ y`,
    `y(0) = y(1) = 0`, and fundamental IVP solutions `y₁(x, λ, q)` and `y₂(x, λ, q)`.
  * Section 3.1 (, `lines 356–409`): potential-to-solution map `q ↦ y₂(·, λ, q)`
    on `L²([0, 1])` and the free-potential kernel `s_λ(x) = sin(√λ x) / √λ`.
  * Section 4 (, `lines 963–964`): constant-potential shift reduction
    `λ ↦ λ - c` under `q ↦ q + c`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2202_08191

/-! ### 1. Unit Interval Measure and $L^2([0, 1])$ Space -/

section L2UnitSpace

/-- Lebesgue measure restricted to the unit interval `[0, 1]`. -/
noncomputable def unitIntervalMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `unitIntervalMeasure`. -/
theorem unitIntervalMeasure_def : unitIntervalMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := rfl

/-- `unitIntervalMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUnitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure where
  measure_univ := by simp [unitIntervalMeasure, Real.volume_Icc]

/-- The restricted Lebesgue measure on `[0, 1]` is finite. -/
theorem isFiniteMeasure_unitIntervalMeasure : IsFiniteMeasure unitIntervalMeasure := inferInstance

/-- Square-integrable `𝕜`-valued functions on `[0, 1]`. -/
noncomputable abbrev L2Unit (𝕜 : Type*) [RCLike 𝕜] := MeasureTheory.Lp 𝕜 2 unitIntervalMeasure

section BasicL2

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Every element of `L2Unit 𝕜` is Lebesgue integrable on `[0, 1]`. -/
theorem integrableOn_l2Unit (q : L2Unit 𝕜) : IntegrableOn (⇑q) (Set.Icc (0 : ℝ) 1) :=
  memLp_one_iff_integrable.mp ((Lp.memLp q).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))

/-- Every element of `L2Unit 𝕜` is interval integrable on `0..1`. -/
theorem intervalIntegrable_of_l2Unit (q : L2Unit 𝕜) : IntervalIntegrable (⇑q) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr (integrableOn_l2Unit q)

/-- Every element of `L2Unit 𝕜` is interval integrable on `a..b` for `a, b ∈ [0, 1]`. -/
theorem intervalIntegrable_l2Unit_of_mem (q : L2Unit 𝕜) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (⇑q) volume a b :=
  intervalIntegrable_iff.mpr
    ((integrableOn_l2Unit q).mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)))

/-- Constant potential `c : 𝕜` embedded in `L2Unit 𝕜`. -/
noncomputable def constL2Unit (c : 𝕜) : L2Unit 𝕜 := MeasureTheory.Lp.const 2 unitIntervalMeasure c

/-- Definitional formula for `constL2Unit`. -/
theorem constL2Unit_def (c : 𝕜) :
    constL2Unit c = MeasureTheory.Lp.const 2 unitIntervalMeasure c := rfl

/-- Almost-everywhere evaluation of `constL2Unit c` on `[0, 1]`. -/
theorem constL2Unit_ae_eq (c : 𝕜) :
    (⇑(constL2Unit c) : ℝ → 𝕜) =ᵐ[unitIntervalMeasure] fun _ ↦ c :=
  MeasureTheory.Lp.coeFn_const 2 unitIntervalMeasure c

@[simp, grind =]
theorem norm_constL2Unit (c : 𝕜) : ‖constL2Unit c‖ = ‖c‖ := by
  rw [constL2Unit_def, MeasureTheory.Lp.norm_const' 2 unitIntervalMeasure c
    (by norm_num) (by norm_num)]
  simp

@[simp, grind =]
theorem constL2Unit_zero : constL2Unit (0 : 𝕜) = 0 := by
  ext1; exact (constL2Unit_ae_eq (0 : 𝕜)).trans (MeasureTheory.Lp.coeFn_zero 𝕜 2 _).symm

/-- Additivity of `constL2Unit`. -/
theorem constL2Unit_add (c₁ c₂ : 𝕜) :
    constL2Unit (c₁ + c₂) = constL2Unit c₁ + constL2Unit c₂ := by
  simp only [constL2Unit_def, map_add]

/-- Scalar homogeneity of `constL2Unit`. -/
theorem constL2Unit_smul (a c : 𝕜) : constL2Unit (a • c) = a • constL2Unit c := by
  ext1
  filter_upwards [constL2Unit_ae_eq (a • c), MeasureTheory.Lp.coeFn_smul a (constL2Unit c),
    constL2Unit_ae_eq c] with t h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3]

/-- Cauchy-Schwarz `L¹ ≤ L²` norm bound on `[0, 1]`: `∫ t in 0..1, ‖q t‖ ≤ ‖q‖`. -/
theorem l2Unit_l1_norm_le (q : L2Unit 𝕜) : ∫ t in (0 : ℝ)..1, ‖q t‖ ≤ ‖q‖ := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  let u : L2Unit ℝ := constL2Unit (1 : ℝ)
  let v : L2Unit ℝ := (Lp.memLp q).norm.toLp (fun t ↦ ‖q t‖)
  have huv : ∫ t, ‖q t‖ ∂unitIntervalMeasure = ⟪u, v⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [constL2Unit_ae_eq (1 : ℝ), (Lp.memLp q).norm.coeFn_toLp] with t htu htv
    rw [Real.inner_apply, htu, htv, one_mul]
  have hcs : ⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm u v)
  have hv : ‖v‖ = ‖q‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.memLp q).norm.coeFn_toLp,
      eLpNorm_norm (⇑q) (Lp.aestronglyMeasurable q)]
  change ∫ t, ‖q t‖ ∂unitIntervalMeasure ≤ ‖q‖
  rw [huv]; exact hcs.trans_eq (by simp [u, hv])

/-- The `Set.IccExtend` of any `f : C([0, 1], 𝕜)` belongs to `MemLp · 2 unitIntervalMeasure`. -/
theorem memLp_iccExtend (f : C(Set.Icc (0 : ℝ) 1, 𝕜)) :
    MemLp (Set.IccExtend (zero_le_one' ℝ) f) 2 unitIntervalMeasure := by
  refine MemLp.of_bound f.continuous.Icc_extend'.aestronglyMeasurable ‖f‖ ?_
  filter_upwards with t; rw [Set.IccExtend_apply]; exact f.norm_coe_le_norm _

/-- Continuous linear embedding of `C([0, 1], 𝕜)` into `L2Unit 𝕜`. -/
noncomputable def toL2Unit : C(Set.Icc (0 : ℝ) 1, 𝕜) →L[𝕜] L2Unit 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_iccExtend f).toLp (Set.IccExtend (zero_le_one' ℝ) f)
      map_add' := fun f g ↦ by
        ext1
        filter_upwards [(memLp_iccExtend (f + g)).coeFn_toLp,
          MeasureTheory.Lp.coeFn_add ((memLp_iccExtend f).toLp _) ((memLp_iccExtend g).toLp _),
          (memLp_iccExtend f).coeFn_toLp, (memLp_iccExtend g).coeFn_toLp] with t hfg hadd hf hg
        simp only [hfg, hadd, Pi.add_apply, hf, hg, Set.IccExtend_apply, ContinuousMap.add_apply]
      map_smul' := fun c f ↦ by
        ext1
        filter_upwards [(memLp_iccExtend (c • f)).coeFn_toLp,
          MeasureTheory.Lp.coeFn_smul c ((memLp_iccExtend f).toLp _),
          (memLp_iccExtend f).coeFn_toLp] with t hcf hsmul hf
        simp only [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf, Set.IccExtend_apply,
          ContinuousMap.smul_apply] }
    1 (fun f ↦ by
      have h_univ : measureUnivNNReal unitIntervalMeasure = 1 := by
        rw [← ENNReal.coe_inj, coe_measureUnivNNReal]; simp
      have h1 : ‖(memLp_iccExtend f).toLp (Set.IccExtend (zero_le_one' ℝ) f)‖ ≤
          measureUnivNNReal unitIntervalMeasure ^ (2 : ℝ≥0∞).toReal⁻¹ * ‖f‖ := by
        refine MeasureTheory.Lp.norm_le_of_ae_bound (norm_nonneg f) ?_
        filter_upwards [(memLp_iccExtend f).coeFn_toLp] with t ht
        rw [ht, Set.IccExtend_apply]; exact f.norm_coe_le_norm _
      simpa [h_univ] using h1)

/-- Almost-everywhere representation of `toL2Unit f` as `Set.IccExtend zero_le_one f`. -/
theorem toL2Unit_ae_eq (f : C(Set.Icc (0 : ℝ) 1, 𝕜)) :
    (⇑(toL2Unit f) : ℝ → 𝕜) =ᵐ[unitIntervalMeasure] Set.IccExtend (zero_le_one' ℝ) f :=
  (memLp_iccExtend f).coeFn_toLp

/-- `‖toL2Unit f‖ ≤ ‖f‖` for every `f : C([0, 1], 𝕜)`. -/
theorem norm_toL2Unit_le (f : C(Set.Icc (0 : ℝ) 1, 𝕜)) : ‖toL2Unit f‖ ≤ ‖f‖ :=
  calc ‖toL2Unit f‖ ≤ ‖(toL2Unit : C(Set.Icc (0 : ℝ) 1, 𝕜) →L[𝕜] L2Unit 𝕜)‖ * ‖f‖ :=
        (toL2Unit (𝕜 := 𝕜)).le_opNorm f
    _ ≤ 1 * ‖f‖ :=
        mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg f)
    _ = ‖f‖ := one_mul _

/-- `toL2Unit` embeds `C([0, 1], 𝕜)` injectively into `L2Unit 𝕜`. -/
theorem injective_toL2Unit : Function.Injective (toL2Unit (𝕜 := 𝕜)) := by
  intro f g hfg
  have hae : Set.IccExtend (zero_le_one' ℝ) f =ᵐ[unitIntervalMeasure]
      Set.IccExtend (zero_le_one' ℝ) g :=
    (toL2Unit_ae_eq f).symm.trans (hfg ▸ toL2Unit_ae_eq g)
  have hIoo : Set.EqOn (Set.IccExtend (zero_le_one' ℝ) f)
      (Set.IccExtend (zero_le_one' ℝ) g) (Set.Ioo 0 1) := fun t ht ↦ by
    by_contra hne
    let U : Set ℝ := Set.Ioo 0 1 ∩
      {s | Set.IccExtend (zero_le_one' ℝ) f s ≠ Set.IccExtend (zero_le_one' ℝ) g s}
    have hU_open : IsOpen U :=
      isOpen_Ioo.inter (isOpen_ne_fun f.continuous.Icc_extend' g.continuous.Icc_extend')
    have hU_zero : volume U = 0 := by
      have hmeas : unitIntervalMeasure U = 0 := measure_mono_null (fun _ hs ↦ hs.2) hae
      rwa [unitIntervalMeasure_def, Measure.restrict_apply hU_open.measurableSet,
        Set.inter_eq_left.mpr (Set.inter_subset_left.trans Set.Ioo_subset_Icc_self)] at hmeas
    exact (hU_open.measure_pos volume ⟨t, ht, hne⟩).ne' hU_zero
  have hIcc : Set.EqOn (Set.IccExtend (zero_le_one' ℝ) f)
      (Set.IccExtend (zero_le_one' ℝ) g) (Set.Icc 0 1) := by
    simpa only [closure_Ioo zero_ne_one] using
      hIoo.closure f.continuous.Icc_extend' g.continuous.Icc_extend'
  ext ⟨t, ht⟩; simpa only [Set.IccExtend_of_mem (zero_le_one' ℝ) _ ht] using hIcc ht

@[simp, grind =]
theorem toL2Unit_eq_iff {f g : C(Set.Icc (0 : ℝ) 1, 𝕜)} :
    toL2Unit f = toL2Unit g ↔ f = g := injective_toL2Unit.eq_iff

@[simp, grind =]
theorem toL2Unit_const (c : 𝕜) :
    toL2Unit (ContinuousMap.const (Set.Icc (0 : ℝ) 1) c) = constL2Unit c := by
  ext1
  filter_upwards [toL2Unit_ae_eq (ContinuousMap.const (Set.Icc (0 : ℝ) 1) c),
    constL2Unit_ae_eq c] with t h1 h2
  rw [h1, h2]; simp [Set.IccExtend_apply]

/-- Embeds a function `q : ℝ → 𝕜` that is continuous on `[0, 1]` into `L2Unit 𝕜`. -/
noncomputable def continuousOnToL2Unit {q : ℝ → 𝕜} (hq : ContinuousOn q (Set.Icc (0 : ℝ) 1)) :
    L2Unit 𝕜 :=
  toL2Unit ⟨_, continuousOn_iff_continuous_domRestrict.mp hq⟩

/-- Almost-everywhere agreement of `continuousOnToL2Unit hq` with `q` on `[0, 1]`. -/
theorem continuousOnToL2Unit_ae_eq {q : ℝ → 𝕜} (hq : ContinuousOn q (Set.Icc (0 : ℝ) 1)) :
    (⇑(continuousOnToL2Unit hq) : ℝ → 𝕜) =ᵐ[unitIntervalMeasure] q := by
  dsimp only [continuousOnToL2Unit]
  filter_upwards [toL2Unit_ae_eq ⟨_, continuousOn_iff_continuous_domRestrict.mp hq⟩,
    ae_restrict_mem measurableSet_Icc] with t ht hmem
  rw [ht, Set.IccExtend_of_mem (zero_le_one' ℝ) _ hmem]; rfl

/-- Two functions continuous on `[0, 1]` define the same `L2Unit` element iff they agree on
`[0, 1]`. -/
theorem continuousOnToL2Unit_eq_iff {q₁ q₂ : ℝ → 𝕜}
    (hq₁ : ContinuousOn q₁ (Set.Icc (0 : ℝ) 1)) (hq₂ : ContinuousOn q₂ (Set.Icc (0 : ℝ) 1)) :
    continuousOnToL2Unit hq₁ = continuousOnToL2Unit hq₂ ↔ Set.EqOn q₁ q₂ (Set.Icc 0 1) := by
  rw [continuousOnToL2Unit, continuousOnToL2Unit, toL2Unit_eq_iff, ContinuousMap.ext_iff]
  exact ⟨fun h t ht ↦ h ⟨t, ht⟩, fun h ⟨t, ht⟩ ↦ h ht⟩

end BasicL2

end L2UnitSpace

/-! ### 2. Schrödinger ODE Predicates and Regularity -/

section SchrodingerPredicates

/-- Carathéodory solution predicate for `-y'' + q y = λ y` on `[0, 1]`. -/
def IsSchrodingerSolOn (𝕜 : Type*) [RCLike 𝕜] (q : ℝ → 𝕜) (lam : 𝕜) (y : ℝ → 𝕜) : Prop :=
  ∃ y' : ℝ → 𝕜, ContinuousOn y (Set.Icc 0 1) ∧ ContinuousOn y' (Set.Icc 0 1) ∧
    IntegrableOn (fun s ↦ (q s - lam) * y s) (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, y t = y 0 + ∫ s in (0 : ℝ)..t, y' s) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, y' t = y' 0 + ∫ s in (0 : ℝ)..t, (q s - lam) * y s)

/-- Definitional unfolding of `IsSchrodingerSolOn`. -/
theorem isSchrodingerSolOn_def (𝕜 : Type*) [RCLike 𝕜] (q : ℝ → 𝕜) (lam : 𝕜) (y : ℝ → 𝕜) :
    IsSchrodingerSolOn 𝕜 q lam y =
      (∃ y' : ℝ → 𝕜, ContinuousOn y (Set.Icc 0 1) ∧ ContinuousOn y' (Set.Icc 0 1) ∧
        IntegrableOn (fun s ↦ (q s - lam) * y s) (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, y t = y 0 + ∫ s in (0 : ℝ)..t, y' s) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, y' t = y' 0 + ∫ s in (0 : ℝ)..t, (q s - lam) * y s)) := rfl

@[simp, grind =]
theorem isSchrodingerSolOn_iff (𝕜 : Type*) [RCLike 𝕜] (q : ℝ → 𝕜) (lam : 𝕜) (y : ℝ → 𝕜) :
    IsSchrodingerSolOn 𝕜 q lam y ↔
      ∃ y' : ℝ → 𝕜, ContinuousOn y (Set.Icc 0 1) ∧ ContinuousOn y' (Set.Icc 0 1) ∧
        IntegrableOn (fun s ↦ (q s - lam) * y s) (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, y t = y 0 + ∫ s in (0 : ℝ)..t, y' s) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, y' t = y' 0 + ∫ s in (0 : ℝ)..t, (q s - lam) * y s) := Iff.rfl

/-- Carathéodory IVP solution predicate for `-y'' + q y = λ y` on `[0, 1]` with `y(0) = y₀`
and `y'(0) = y₁`. -/
def IsSchrodingerIVPSolOn {𝕜 : Type*} [RCLike 𝕜] (q : ℝ → 𝕜) (lam y₀ y₁ : 𝕜)
    (y : ℝ → 𝕜) : Prop :=
  ∃ y' : ℝ → 𝕜, ContinuousOn y (Set.Icc 0 1) ∧ ContinuousOn y' (Set.Icc 0 1) ∧
    IntegrableOn (fun s ↦ (q s - lam) * y s) (Set.Icc 0 1) ∧ y 0 = y₀ ∧ y' 0 = y₁ ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, y t = y₀ + ∫ s in (0 : ℝ)..t, y' s) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, y' t = y₁ + ∫ s in (0 : ℝ)..t, (q s - lam) * y s)

/-- Definitional unfolding of `IsSchrodingerIVPSolOn`. -/
theorem isSchrodingerIVPSolOn_def {𝕜 : Type*} [RCLike 𝕜] (q : ℝ → 𝕜) (lam y₀ y₁ : 𝕜)
    (y : ℝ → 𝕜) :
    IsSchrodingerIVPSolOn q lam y₀ y₁ y =
      (∃ y' : ℝ → 𝕜, ContinuousOn y (Set.Icc 0 1) ∧ ContinuousOn y' (Set.Icc 0 1) ∧
        IntegrableOn (fun s ↦ (q s - lam) * y s) (Set.Icc 0 1) ∧ y 0 = y₀ ∧ y' 0 = y₁ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, y t = y₀ + ∫ s in (0 : ℝ)..t, y' s) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, y' t = y₁ + ∫ s in (0 : ℝ)..t, (q s - lam) * y s)) := rfl

/-- Equivalence characterizing `IsSchrodingerIVPSolOn`. -/
@[grind =]
theorem isSchrodingerIVPSolOn_iff {𝕜 : Type*} [RCLike 𝕜] (q : ℝ → 𝕜) (lam y₀ y₁ : 𝕜)
    (y : ℝ → 𝕜) :
    IsSchrodingerIVPSolOn q lam y₀ y₁ y ↔
      ∃ y' : ℝ → 𝕜, ContinuousOn y (Set.Icc 0 1) ∧ ContinuousOn y' (Set.Icc 0 1) ∧
        IntegrableOn (fun s ↦ (q s - lam) * y s) (Set.Icc 0 1) ∧ y 0 = y₀ ∧ y' 0 = y₁ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, y t = y₀ + ∫ s in (0 : ℝ)..t, y' s) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, y' t = y₁ + ∫ s in (0 : ℝ)..t, (q s - lam) * y s) := Iff.rfl

/-- A Dirichlet eigenpair `(lam, y)` for `-y'' + q y = lam y` on `[0, 1]` with `y(0) = y(1) = 0`
and `y` not identically zero on `[0, 1]`. -/
def IsSchrodingerDirichletEigenpair {𝕜 : Type*} [RCLike 𝕜] (q : ℝ → 𝕜) (lam : 𝕜)
    (y : ℝ → 𝕜) : Prop :=
  IsSchrodingerSolOn 𝕜 q lam y ∧ y 0 = 0 ∧ y 1 = 0 ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1, y t ≠ 0

/-- Definitional unfolding of `IsSchrodingerDirichletEigenpair`. -/
theorem isSchrodingerDirichletEigenpair_def {𝕜 : Type*} [RCLike 𝕜] (q : ℝ → 𝕜) (lam : 𝕜)
    (y : ℝ → 𝕜) :
    IsSchrodingerDirichletEigenpair q lam y =
      (IsSchrodingerSolOn 𝕜 q lam y ∧ y 0 = 0 ∧ y 1 = 0 ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1, y t ≠ 0) :=
  rfl

@[simp, grind =]
theorem isSchrodingerDirichletEigenpair_iff {𝕜 : Type*} [RCLike 𝕜] (q : ℝ → 𝕜) (lam : 𝕜)
    (y : ℝ → 𝕜) :
    IsSchrodingerDirichletEigenpair q lam y ↔
      IsSchrodingerSolOn 𝕜 q lam y ∧ y 0 = 0 ∧ y 1 = 0 ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1, y t ≠ 0 :=
  Iff.rfl

section PredicateLemmas

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma hasDerivWithinAt_of_eq_add_integral_continuousOn {f g : ℝ → 𝕜}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (heq : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = f 0 + ∫ s in (0 : ℝ)..t, g s) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (g t) (Set.Icc 0 1) t := by
  intro t ht
  have hi : IntervalIntegrable g volume 0 t :=
    (hg.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hfact : Fact (t ∈ Set.Icc (0 : ℝ) 1) := ⟨ht⟩
  have hd : HasDerivWithinAt (fun u ↦ f 0 + ∫ s in (0 : ℝ)..u, g s) (g t) (Set.Icc 0 1) t :=
    (intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Icc 0 1) (t := Set.Icc 0 1) hi
      (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)).const_add (f 0)
  exact hd.congr heq (heq t ht)

/-- Every `IsSchrodingerIVPSolOn` solution satisfies `IsSchrodingerSolOn`. -/
theorem IsSchrodingerIVPSolOn.isSchrodingerSolOn {q : ℝ → 𝕜} {lam y₀ y₁ : 𝕜} {y : ℝ → 𝕜}
    (h : IsSchrodingerIVPSolOn q lam y₀ y₁ y) : IsSchrodingerSolOn 𝕜 q lam y := by
  rcases h with ⟨y', hy, hy', hint, hy0, hy'0, heqy, heqy'⟩
  exact ⟨y', hy, hy', hint, fun t ht ↦ by rw [hy0]; exact heqy t ht,
    fun t ht ↦ by rw [hy'0]; exact heqy' t ht⟩

/-- Characterization of `IsSchrodingerSolOn` in terms of `IsSchrodingerIVPSolOn`. -/
theorem isSchrodingerSolOn_iff_exists_isSchrodingerIVPSolOn {q : ℝ → 𝕜} {lam : 𝕜} {y : ℝ → 𝕜} :
    IsSchrodingerSolOn 𝕜 q lam y ↔ ∃ y₁, IsSchrodingerIVPSolOn q lam (y 0) y₁ y :=
  ⟨fun ⟨y', hy, hy', hint, heqy, heqy'⟩ ↦ ⟨y' 0, y', hy, hy', hint, rfl, rfl, heqy, heqy'⟩,
   fun ⟨_, h⟩ ↦ h.isSchrodingerSolOn⟩

/-- Congruence of `IsSchrodingerIVPSolOn` under `unitIntervalMeasure`-a.e. equal potentials. -/
theorem isSchrodingerIVPSolOn_congr_ae {p₁ p₂ : ℝ → 𝕜}
    (hp : p₁ =ᵐ[unitIntervalMeasure] p₂) {lam y₀ y₁ : 𝕜} {y : ℝ → 𝕜} :
    IsSchrodingerIVPSolOn p₁ lam y₀ y₁ y ↔ IsSchrodingerIVPSolOn p₂ lam y₀ y₁ y := by
  have hmul : (fun s ↦ (p₁ s - lam) * y s) =ᵐ[unitIntervalMeasure]
      fun s ↦ (p₂ s - lam) * y s := hp.mono fun s hs ↦ by simp [hs]
  have hint_iff : IntegrableOn (fun s ↦ (p₁ s - lam) * y s) (Set.Icc 0 1) ↔
      IntegrableOn (fun s ↦ (p₂ s - lam) * y s) (Set.Icc 0 1) :=
    integrableOn_congr_fun_ae hmul
  have heq_int : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫ s in (0 : ℝ)..t, (p₁ s - lam) * y s = ∫ s in (0 : ℝ)..t, (p₂ s - lam) * y s := by
    intro t ht
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    change ∀ᵐ s ∂volume.restrict (Set.Icc 0 1), (p₁ s - lam) * y s = (p₂ s - lam) * y s at hmul
    rw [ae_restrict_iff' measurableSet_Icc] at hmul
    exact hmul.mono fun s hs hst ↦ hs ⟨hst.1.le, hst.2.trans ht.2⟩
  constructor <;> rintro ⟨y', hy, hy', hint, hy0, hy'0, heqy, heqy'⟩
  · exact ⟨y', hy, hy', hint_iff.mp hint, hy0, hy'0, heqy,
      fun t ht ↦ by rw [← heq_int t ht]; exact heqy' t ht⟩
  · exact ⟨y', hy, hy', hint_iff.mpr hint, hy0, hy'0, heqy,
      fun t ht ↦ by rw [heq_int t ht]; exact heqy' t ht⟩

/-- Congruence of `IsSchrodingerSolOn` under `unitIntervalMeasure`-a.e. equal potentials. -/
theorem isSchrodingerSolOn_congr_ae {p₁ p₂ : ℝ → 𝕜}
    (hp : p₁ =ᵐ[unitIntervalMeasure] p₂) {lam : 𝕜} {y : ℝ → 𝕜} :
    IsSchrodingerSolOn 𝕜 p₁ lam y ↔ IsSchrodingerSolOn 𝕜 p₂ lam y := by
  simp_rw [isSchrodingerSolOn_iff_exists_isSchrodingerIVPSolOn, isSchrodingerIVPSolOn_congr_ae hp]

/-- Congruence of `IsSchrodingerDirichletEigenpair` under `unitIntervalMeasure`-a.e. equal
potentials. -/
theorem isSchrodingerDirichletEigenpair_congr_ae {p₁ p₂ : ℝ → 𝕜}
    (hp : p₁ =ᵐ[unitIntervalMeasure] p₂) {lam : 𝕜} {y : ℝ → 𝕜} :
    IsSchrodingerDirichletEigenpair p₁ lam y ↔ IsSchrodingerDirichletEigenpair p₂ lam y := by
  simp only [isSchrodingerDirichletEigenpair_iff, isSchrodingerSolOn_congr_ae hp]

/-- Derivative, absolute continuity, and a.e. ODE properties of a Carathéodory solution
on `[0, 1]`. -/
theorem IsSchrodingerSolOn.exists_calculus_properties {q : ℝ → 𝕜} {lam : 𝕜} {y : ℝ → 𝕜}
    (h : IsSchrodingerSolOn 𝕜 q lam y) :
    ∃ y' : ℝ → 𝕜,
      ContinuousOn y (Set.Icc 0 1) ∧ ContinuousOn y' (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt y (y' t) (Set.Icc 0 1) t) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt y (y' t) t) ∧
      AbsolutelyContinuousOnInterval y 0 1 ∧ AbsolutelyContinuousOnInterval y' 0 1 ∧
      (∀ᵐ t ∂unitIntervalMeasure, HasDerivAt y' ((q t - lam) * y t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, y' t = derivWithin y (Set.Icc 0 1) t) := by
  rcases h with ⟨y', hy, hy', hint, heqy, heqy'⟩
  have hd_within := hasDerivWithinAt_of_eq_add_integral_continuousOn hy' heqy
  have hd_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt y (y' t) t := fun t ht ↦
    (hd_within t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hy_ac := ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    zero_le_one hy'.integrableOn_Icc).mpr heqy).1
  have hy'_ac_ae :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      zero_le_one hint).mpr heqy'
  have hdw : ∀ t ∈ Set.Icc (0 : ℝ) 1, y' t = derivWithin y (Set.Icc 0 1) t := fun t ht ↦
    ((hd_within t ht).derivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht)).symm
  exact ⟨y', hy, hy', hd_within, hd_Ioo, hy_ac, hy'_ac_ae.1, hy'_ac_ae.2, hdw⟩

/-- Within-`[0, 1]` differentiability of `y` with derivative `derivWithin y (Icc 0 1)`. -/
theorem IsSchrodingerSolOn.hasDerivWithinAt {q : ℝ → 𝕜} {lam : 𝕜} {y : ℝ → 𝕜}
    (h : IsSchrodingerSolOn 𝕜 q lam y) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt y (derivWithin y (Set.Icc 0 1) t) (Set.Icc 0 1) t := by
  rcases h.exists_calculus_properties with ⟨_, _, _, hd, _, _, _, _, heq⟩
  exact fun t ht ↦ heq t ht ▸ hd t ht

/-- Interior differentiability of `y` on `(0, 1)`. -/
theorem IsSchrodingerSolOn.hasDerivAt_Ioo {q : ℝ → 𝕜} {lam : 𝕜} {y : ℝ → 𝕜}
    (h : IsSchrodingerSolOn 𝕜 q lam y) :
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt y (deriv y t) t := by
  rcases h.exists_calculus_properties with ⟨_, _, _, _, hd, _, _, _, _⟩
  exact fun t ht ↦ (hd t ht).deriv.symm ▸ hd t ht

/-- Absolute continuity of `y` on `[0, 1]`. -/
theorem IsSchrodingerSolOn.absolutelyContinuousOnInterval {q : ℝ → 𝕜} {lam : 𝕜} {y : ℝ → 𝕜}
    (h : IsSchrodingerSolOn 𝕜 q lam y) : AbsolutelyContinuousOnInterval y 0 1 :=
  h.exists_calculus_properties.choose_spec.2.2.2.2.1

/-- Absolute continuity of `derivWithin y (Icc 0 1)` on `[0, 1]`. -/
theorem IsSchrodingerSolOn.absolutelyContinuousOnInterval_derivWithin {q : ℝ → 𝕜} {lam : 𝕜}
    {y : ℝ → 𝕜} (h : IsSchrodingerSolOn 𝕜 q lam y) :
    AbsolutelyContinuousOnInterval (derivWithin y (Set.Icc 0 1)) 0 1 := by
  rcases h.exists_calculus_properties with ⟨_, _, _, _, _, _, hy'_ac, _, heq⟩
  exact hy'_ac.congr fun t ht ↦ heq t (uIcc_of_le (zero_le_one' ℝ) ▸ ht)

/-- Almost-everywhere differential equation `y'' = (q - λ) y` on `[0, 1]`. -/
theorem IsSchrodingerSolOn.ae_hasDerivAt_derivWithin {q : ℝ → 𝕜} {lam : 𝕜} {y : ℝ → 𝕜}
    (h : IsSchrodingerSolOn 𝕜 q lam y) :
    ∀ᵐ t ∂unitIntervalMeasure,
      HasDerivAt (derivWithin y (Set.Icc 0 1)) ((q t - lam) * y t) t := by
  rcases h.exists_calculus_properties with ⟨_, _, _, _, _, _, _, hae, heq⟩
  have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  have h1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff]
  rw [unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc] at hae ⊢
  filter_upwards [hae, h0, h1] with t htd ht0 ht1 ht
  refine (htd ht).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (ht.1.lt_of_ne' ht0) (ht.2.lt_of_ne ht1)] with s hs
  exact (heq s (Set.Ioo_subset_Icc_self hs)).symm

/-- When `q` is continuous on `[0, 1]`, any Carathéodory solution `y` has `HasDerivWithinAt` for
its derivative at every `t ∈ [0, 1]`, `HasDerivAt` on `(0, 1)`, and `ContDiffOn ℝ 2 y [0, 1]`. -/
theorem IsSchrodingerSolOn.classical_regularity_of_continuousOn {q : ℝ → 𝕜} {lam : 𝕜}
    {y : ℝ → 𝕜} (h : IsSchrodingerSolOn 𝕜 q lam y) (hq : ContinuousOn q (Set.Icc 0 1)) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (derivWithin y (Set.Icc 0 1)) ((q t - lam) * y t) (Set.Icc 0 1) t) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (deriv y) ((q t - lam) * y t) t) ∧
    ContDiffOn ℝ 2 y (Set.Icc 0 1) := by
  rcases h with ⟨y', hy, hy', _, heqy, heqy'⟩
  have hrhs : ContinuousOn (fun s ↦ (q s - lam) * y s) (Set.Icc 0 1) :=
    (hq.sub continuousOn_const).mul hy
  have hy_w := hasDerivWithinAt_of_eq_add_integral_continuousOn hy' heqy
  have hy'_w := hasDerivWithinAt_of_eq_add_integral_continuousOn hrhs heqy'
  have hdw : ∀ t ∈ Set.Icc (0 : ℝ) 1, y' t = derivWithin y (Set.Icc 0 1) t := fun t ht ↦
    ((hy_w t ht).derivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht)).symm
  have hd_within : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (derivWithin y (Set.Icc 0 1)) ((q t - lam) * y t) (Set.Icc 0 1) t :=
    fun t ht ↦ (hy'_w t ht).congr (fun s hs ↦ (hdw s hs).symm) (hdw t ht).symm
  have hd_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (deriv y) ((q t - lam) * y t) t := fun t ht ↦
    ((hy'_w t (Set.Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds ht.1 ht.2)
        fun s hs ↦ ((hy_w s (Set.Ioo_subset_Icc_self hs)).hasDerivAt
          (Icc_mem_nhds hs.1 hs.2)).deriv)
  have hcd1 : ContDiffOn ℝ 1 (derivWithin y (Set.Icc 0 1)) (Set.Icc 0 1) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
    exact ⟨fun t ht ↦ (hd_within t ht).differentiableWithinAt,
      hrhs.congr fun t ht ↦ (hd_within t ht).derivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht)⟩
  have hcd2 : ContDiffOn ℝ 2 y (Set.Icc 0 1) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
    exact ⟨fun t ht ↦ (hy_w t ht).differentiableWithinAt, fun h ↦ by simp at h, hcd1⟩
  exact ⟨hd_within, hd_Ioo, hcd2⟩

/-- For a continuous real potential `q` on `[0, 1]`, any Carathéodory solution `y` solves the
classical Schrödinger differential equation `ODE.schrodingerOp q y t = λ * y t` on `(0, 1)`. -/
theorem IsSchrodingerSolOn.schrodingerOp_eq_mul_of_continuousOn {q : ℝ → ℝ} {lam : ℝ}
    {y : ℝ → ℝ} (h : IsSchrodingerSolOn ℝ q lam y) (hq : ContinuousOn q (Set.Icc 0 1))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ODE.schrodingerOp q y t = lam * y t := by
  have hd2 := (h.classical_regularity_of_continuousOn hq).2.1 t ht
  rw [ODE.schrodingerOp_apply, hd2.deriv]; ring

end PredicateLemmas

end SchrodingerPredicates

/-! ### 3. Carathéodory Linear System and Fundamental Solutions -/

section CaratheodorySystem

section FieldAndLipschitz

variable {𝕜 : Type*} [RCLike 𝕜]

/-- First-order 2D state vector field `(u, v) ↦ (v, (q t - λ) u)` for `-u'' + q u = λ u`. -/
def schrodingerField (q : ℝ → 𝕜) (lam : 𝕜) (t : ℝ) (z : 𝕜 × 𝕜) : 𝕜 × 𝕜 :=
  (z.2, (q t - lam) * z.1)

/-- Definitional formula for `schrodingerField`. -/
theorem schrodingerField_def (q : ℝ → 𝕜) (lam : 𝕜) (t : ℝ) (z : 𝕜 × 𝕜) :
    schrodingerField q lam t z = (z.2, (q t - lam) * z.1) := rfl

@[simp, grind =]
theorem schrodingerField_apply (q : ℝ → 𝕜) (lam : 𝕜) (t : ℝ) (u v : 𝕜) :
    schrodingerField q lam t (u, v) = (v, (q t - lam) * u) := rfl

private lemma norm_schrodingerField_le (q : ℝ → 𝕜) (lam : 𝕜) (t : ℝ) (z : 𝕜 × 𝕜) :
    ‖schrodingerField q lam t z‖ ≤ (1 + ‖q t - lam‖) * ‖z‖ := by
  rw [schrodingerField_def, Prod.norm_def, Prod.norm_def, norm_mul]
  have hnn : 0 ≤ max ‖z.1‖ ‖z.2‖ := le_max_of_le_left (norm_nonneg z.1)
  refine max_le ?_ ?_
  · exact (le_max_right _ _).trans
      (le_mul_of_one_le_left hnn (by linarith [norm_nonneg (q t - lam)]))
  · exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hnn)

/-- Any potential `q ∈ L¹([0, 1], 𝕜)` induces an $L^1$-Carathéodory-Lipschitz vector field on
`[0, 1]` with Lipschitz weight `t ↦ 1 + ‖q t - lam‖`. -/
theorem isCaratheodoryLipschitzOn_schrodingerField_of_integrableOn {q : ℝ → 𝕜}
    (hq : IntegrableOn q (Set.Icc 0 1)) (lam : 𝕜) :
    ODE.IsCaratheodoryLipschitzOn (schrodingerField q lam) 0 1 (fun t ↦ 1 + ‖q t - lam‖) := by
  rw [ODE.isCaratheodoryLipschitzOn_iff]
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 1) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hql : IntegrableOn (fun t ↦ ‖q t - lam‖) (Set.Icc 0 1) :=
    (hq.sub (integrableOn_const (hs := measure_Icc_lt_top.ne))).norm
  refine ⟨zero_le_one, h1.add hql, Eventually.of_forall fun _ ↦ by positivity, fun z ↦ ?_,
    ?_, Eventually.of_forall fun t x y ↦ ?_⟩
  · exact aestronglyMeasurable_const.prodMk
      ((hq.aestronglyMeasurable.sub aestronglyMeasurable_const).mul_const z.1)
  · simp [schrodingerField]
  · rw [show schrodingerField q lam t x - schrodingerField q lam t y =
        schrodingerField q lam t (x - y) by ext <;> simp [schrodingerField_def, mul_sub]]
    exact norm_schrodingerField_le q lam t (x - y)

/-- Every `q : L2Unit 𝕜` induces an $L^1$-Carathéodory-Lipschitz vector field
`schrodingerField (⇑q) lam` on `[0, 1]` with weight `t ↦ 1 + ‖q t - lam‖`. -/
theorem isCaratheodoryLipschitzOn_schrodingerField (q : L2Unit 𝕜) (lam : 𝕜) :
    ODE.IsCaratheodoryLipschitzOn (schrodingerField (⇑q) lam) 0 1 (fun t ↦ 1 + ‖q t - lam‖) :=
  isCaratheodoryLipschitzOn_schrodingerField_of_integrableOn (integrableOn_l2Unit q) lam

end FieldAndLipschitz

section FundamentalSols

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Unique Carathéodory solution `y` of `-y'' + q y = λ y` on `[0, 1]` with `y(0) = y₀`,
`y'(0) = y₁`. -/
noncomputable def schrodingerSol (q : L2Unit 𝕜) (lam y₀ y₁ : 𝕜) (t : ℝ) : 𝕜 :=
  ((isCaratheodoryLipschitzOn_schrodingerField q lam).forwardSol (y₀, y₁) t).1

/-- Derivative component `y'` of the Carathéodory solution of `-y'' + q y = λ y` on `[0, 1]` with
`y(0) = y₀`, `y'(0) = y₁`. -/
noncomputable def schrodingerSolDeriv (q : L2Unit 𝕜) (lam y₀ y₁ : 𝕜) (t : ℝ) : 𝕜 :=
  ((isCaratheodoryLipschitzOn_schrodingerField q lam).forwardSol (y₀, y₁) t).2

/-- Definitional formula for `schrodingerSol`. -/
theorem schrodingerSol_def (q : L2Unit 𝕜) (lam y₀ y₁ : 𝕜) (t : ℝ) :
    schrodingerSol q lam y₀ y₁ t =
      ((isCaratheodoryLipschitzOn_schrodingerField q lam).forwardSol (y₀, y₁) t).1 := rfl

/-- Definitional formula for `schrodingerSolDeriv`. -/
theorem schrodingerSolDeriv_def (q : L2Unit 𝕜) (lam y₀ y₁ : 𝕜) (t : ℝ) :
    schrodingerSolDeriv q lam y₀ y₁ t =
      ((isCaratheodoryLipschitzOn_schrodingerField q lam).forwardSol (y₀, y₁) t).2 := rfl

/-- Fundamental solution `y₁(·, λ, q)` solving `-y'' + q y = λ y` with `y₁(0) = 1`, `y₁'(0) = 0`. -/
noncomputable def schrodingerY1 (q : L2Unit 𝕜) (lam : 𝕜) : ℝ → 𝕜 := schrodingerSol q lam 1 0

/-- Derivative `y₁'(·, λ, q)` of `schrodingerY1 q lam`. -/
noncomputable def schrodingerY1Deriv (q : L2Unit 𝕜) (lam : 𝕜) : ℝ → 𝕜 :=
  schrodingerSolDeriv q lam 1 0

/-- Fundamental solution `y₂(·, λ, q)` solving `-y'' + q y = λ y` with `y₂(0) = 0`, `y₂'(0) = 1`. -/
noncomputable def schrodingerY2 (q : L2Unit 𝕜) (lam : 𝕜) : ℝ → 𝕜 := schrodingerSol q lam 0 1

/-- Derivative `y₂'(·, λ, q)` of `schrodingerY2 q lam`. -/
noncomputable def schrodingerY2Deriv (q : L2Unit 𝕜) (lam : 𝕜) : ℝ → 𝕜 :=
  schrodingerSolDeriv q lam 0 1

/-- Definitional formula for `schrodingerY1`. -/
theorem schrodingerY1_def (q : L2Unit 𝕜) (lam : 𝕜) :
    schrodingerY1 q lam = schrodingerSol q lam 1 0 := rfl

/-- Definitional formula for `schrodingerY1Deriv`. -/
theorem schrodingerY1Deriv_def (q : L2Unit 𝕜) (lam : 𝕜) :
    schrodingerY1Deriv q lam = schrodingerSolDeriv q lam 1 0 := rfl

/-- Definitional formula for `schrodingerY2`. -/
theorem schrodingerY2_def (q : L2Unit 𝕜) (lam : 𝕜) :
    schrodingerY2 q lam = schrodingerSol q lam 0 1 := rfl

/-- Definitional formula for `schrodingerY2Deriv`. -/
theorem schrodingerY2Deriv_def (q : L2Unit 𝕜) (lam : 𝕜) :
    schrodingerY2Deriv q lam = schrodingerSolDeriv q lam 0 1 := rfl

@[simp, grind =]
theorem schrodingerSol_zero (q : L2Unit 𝕜) (lam y₀ y₁ : 𝕜) :
    schrodingerSol q lam y₀ y₁ 0 = y₀ := by simp [schrodingerSol_def]

@[simp, grind =]
theorem schrodingerSolDeriv_zero (q : L2Unit 𝕜) (lam y₀ y₁ : 𝕜) :
    schrodingerSolDeriv q lam y₀ y₁ 0 = y₁ := by simp [schrodingerSolDeriv_def]

@[simp, grind =]
theorem schrodingerY1_zero (q : L2Unit 𝕜) (lam : 𝕜) : schrodingerY1 q lam 0 = 1 :=
  schrodingerSol_zero q lam 1 0

@[simp, grind =]
theorem schrodingerY1Deriv_zero (q : L2Unit 𝕜) (lam : 𝕜) : schrodingerY1Deriv q lam 0 = 0 :=
  schrodingerSolDeriv_zero q lam 1 0

@[simp, grind =]
theorem schrodingerY2_zero (q : L2Unit 𝕜) (lam : 𝕜) : schrodingerY2 q lam 0 = 0 :=
  schrodingerSol_zero q lam 0 1

@[simp, grind =]
theorem schrodingerY2Deriv_zero (q : L2Unit 𝕜) (lam : 𝕜) : schrodingerY2Deriv q lam 0 = 1 :=
  schrodingerSolDeriv_zero q lam 0 1

/-- Continuity of `schrodingerSol` on `[0, 1]`. -/
theorem continuousOn_schrodingerSol (q : L2Unit 𝕜) (lam y₀ y₁ : 𝕜) :
    ContinuousOn (schrodingerSol q lam y₀ y₁) (Set.Icc 0 1) :=
  continuous_fst.comp_continuousOn
    ((isCaratheodoryLipschitzOn_schrodingerField q lam).continuousOn_forwardSol (y₀, y₁))

/-- Continuity of `schrodingerSolDeriv` on `[0, 1]`. -/
theorem continuousOn_schrodingerSolDeriv (q : L2Unit 𝕜) (lam y₀ y₁ : 𝕜) :
    ContinuousOn (schrodingerSolDeriv q lam y₀ y₁) (Set.Icc 0 1) :=
  continuous_snd.comp_continuousOn
    ((isCaratheodoryLipschitzOn_schrodingerField q lam).continuousOn_forwardSol (y₀, y₁))

/-- Absolute continuity of `schrodingerSol` on `[0, 1]`. -/
theorem absolutelyContinuousOnInterval_schrodingerSol (q : L2Unit 𝕜) (lam y₀ y₁ : 𝕜) :
    AbsolutelyContinuousOnInterval (schrodingerSol q lam y₀ y₁) 0 1 :=
  (ContinuousLinearMap.fst ℝ 𝕜 𝕜).lipschitzWith.comp_absolutelyContinuousOnInterval
    ((isCaratheodoryLipschitzOn_schrodingerField q lam).absolutelyContinuousOnInterval_forwardSol
      (y₀, y₁))

/-- Absolute continuity of `schrodingerSolDeriv` on `[0, 1]`. -/
theorem absolutelyContinuousOnInterval_schrodingerSolDeriv (q : L2Unit 𝕜) (lam y₀ y₁ : 𝕜) :
    AbsolutelyContinuousOnInterval (schrodingerSolDeriv q lam y₀ y₁) 0 1 :=
  (ContinuousLinearMap.snd ℝ 𝕜 𝕜).lipschitzWith.comp_absolutelyContinuousOnInterval
    ((isCaratheodoryLipschitzOn_schrodingerField q lam).absolutelyContinuousOnInterval_forwardSol
      (y₀, y₁))

private lemma intervalIntegrable_schrodingerField_forwardSol (q : L2Unit 𝕜) (lam y₀ y₁ : 𝕜)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s ↦ schrodingerField (⇑q) lam s
      ((isCaratheodoryLipschitzOn_schrodingerField q lam).forwardSol (y₀, y₁) s)) volume 0 t := by
  have hf := isCaratheodoryLipschitzOn_schrodingerField q lam
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    ((hf.integrableOn_comp (hf.continuousOn_forwardSol (y₀, y₁))).mono_set
      (Set.Icc_subset_Icc_right ht.2))

/-- First integral equation satisfied by `schrodingerSol` on `[0, 1]`. -/
theorem schrodingerSol_eq_add_intervalIntegral (q : L2Unit 𝕜) (lam y₀ y₁ : 𝕜) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      schrodingerSol q lam y₀ y₁ t = y₀ + ∫ s in (0 : ℝ)..t, schrodingerSolDeriv q lam y₀ y₁ s := by
  intro t ht
  have hf := isCaratheodoryLipschitzOn_schrodingerField q lam
  have heq := congrArg Prod.fst (hf.forwardSol_eq_add_intervalIntegral (y₀, y₁) t ht)
  have hfst : (∫ s in (0 : ℝ)..t, schrodingerField (⇑q) lam s (hf.forwardSol (y₀, y₁) s)).1 =
      ∫ s in (0 : ℝ)..t, schrodingerSolDeriv q lam y₀ y₁ s := by
    simpa only [ContinuousLinearMap.coe_fst', schrodingerField_def, schrodingerSolDeriv_def] using
      ((ContinuousLinearMap.fst ℝ 𝕜 𝕜).intervalIntegral_comp_comm
        (intervalIntegrable_schrodingerField_forwardSol q lam y₀ y₁ ht)).symm
  simpa only [schrodingerSol_def, Prod.fst_add, hfst] using heq

/-- Second integral equation satisfied by `schrodingerSolDeriv` on `[0, 1]`. -/
theorem schrodingerSolDeriv_eq_add_intervalIntegral (q : L2Unit 𝕜) (lam y₀ y₁ : 𝕜) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      schrodingerSolDeriv q lam y₀ y₁ t =
        y₁ + ∫ s in (0 : ℝ)..t, (q s - lam) * schrodingerSol q lam y₀ y₁ s := by
  intro t ht
  have hf := isCaratheodoryLipschitzOn_schrodingerField q lam
  have heq := congrArg Prod.snd (hf.forwardSol_eq_add_intervalIntegral (y₀, y₁) t ht)
  have hsnd : (∫ s in (0 : ℝ)..t, schrodingerField (⇑q) lam s (hf.forwardSol (y₀, y₁) s)).2 =
      ∫ s in (0 : ℝ)..t, (q s - lam) * schrodingerSol q lam y₀ y₁ s := by
    simpa only [ContinuousLinearMap.coe_snd', schrodingerField_def, schrodingerSol_def] using
      ((ContinuousLinearMap.snd ℝ 𝕜 𝕜).intervalIntegral_comp_comm
        (intervalIntegrable_schrodingerField_forwardSol q lam y₀ y₁ ht)).symm
  simpa only [schrodingerSolDeriv_def, Prod.snd_add, hsnd] using heq

private lemma integrableOn_potential_sub_mul {q : L2Unit 𝕜} {lam : 𝕜} {y : ℝ → 𝕜}
    (hy : ContinuousOn y (Set.Icc 0 1)) :
    IntegrableOn (fun s ↦ (q s - lam) * y s) (Set.Icc 0 1) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  have hql : IntegrableOn (fun s ↦ q s - lam) (Set.Icc 0 1) :=
    (integrableOn_l2Unit q).sub (integrableOn_const (hs := measure_Icc_lt_top.ne))
  refine (hql.norm.mul_const (max M 0)).mono'
    (hql.aestronglyMeasurable.mul (hy.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

/-- `schrodingerSol q lam y₀ y₁` satisfies `IsSchrodingerIVPSolOn (⇑q) lam y₀ y₁`. -/
theorem isSchrodingerIVPSolOn_schrodingerSol (q : L2Unit 𝕜) (lam y₀ y₁ : 𝕜) :
    IsSchrodingerIVPSolOn (⇑q) lam y₀ y₁ (schrodingerSol q lam y₀ y₁) :=
  ⟨schrodingerSolDeriv q lam y₀ y₁, continuousOn_schrodingerSol q lam y₀ y₁,
    continuousOn_schrodingerSolDeriv q lam y₀ y₁,
    integrableOn_potential_sub_mul (continuousOn_schrodingerSol q lam y₀ y₁),
    schrodingerSol_zero q lam y₀ y₁, schrodingerSolDeriv_zero q lam y₀ y₁,
    schrodingerSol_eq_add_intervalIntegral q lam y₀ y₁,
    schrodingerSolDeriv_eq_add_intervalIntegral q lam y₀ y₁⟩

/-- `schrodingerSol q lam y₀ y₁` satisfies `IsSchrodingerSolOn 𝕜 (⇑q) lam`. -/
theorem isSchrodingerSolOn_schrodingerSol (q : L2Unit 𝕜) (lam y₀ y₁ : 𝕜) :
    IsSchrodingerSolOn 𝕜 (⇑q) lam (schrodingerSol q lam y₀ y₁) :=
  (isSchrodingerIVPSolOn_schrodingerSol q lam y₀ y₁).isSchrodingerSolOn

/-- `schrodingerY1 q lam` satisfies `IsSchrodingerIVPSolOn (⇑q) lam 1 0`. -/
theorem isSchrodingerIVPSolOn_schrodingerY1 (q : L2Unit 𝕜) (lam : 𝕜) :
    IsSchrodingerIVPSolOn (⇑q) lam 1 0 (schrodingerY1 q lam) :=
  isSchrodingerIVPSolOn_schrodingerSol q lam 1 0

/-- `schrodingerY1 q lam` satisfies `IsSchrodingerSolOn 𝕜 (⇑q) lam`. -/
theorem isSchrodingerSolOn_schrodingerY1 (q : L2Unit 𝕜) (lam : 𝕜) :
    IsSchrodingerSolOn 𝕜 (⇑q) lam (schrodingerY1 q lam) :=
  isSchrodingerSolOn_schrodingerSol q lam 1 0

/-- `schrodingerY2 q lam` satisfies `IsSchrodingerIVPSolOn (⇑q) lam 0 1`. -/
theorem isSchrodingerIVPSolOn_schrodingerY2 (q : L2Unit 𝕜) (lam : 𝕜) :
    IsSchrodingerIVPSolOn (⇑q) lam 0 1 (schrodingerY2 q lam) :=
  isSchrodingerIVPSolOn_schrodingerSol q lam 0 1

/-- `schrodingerY2 q lam` satisfies `IsSchrodingerSolOn 𝕜 (⇑q) lam`. -/
theorem isSchrodingerSolOn_schrodingerY2 (q : L2Unit 𝕜) (lam : 𝕜) :
    IsSchrodingerSolOn 𝕜 (⇑q) lam (schrodingerY2 q lam) :=
  isSchrodingerSolOn_schrodingerSol q lam 0 1

/-- Pointwise `[0, 1]` derivative of `schrodingerSol` equals `schrodingerSolDeriv`. -/
theorem hasDerivWithinAt_schrodingerSol (q : L2Unit 𝕜) (lam y₀ y₁ : 𝕜) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (schrodingerSol q lam y₀ y₁) (schrodingerSolDeriv q lam y₀ y₁ t)
        (Set.Icc 0 1) t :=
  hasDerivWithinAt_of_eq_add_integral_continuousOn (continuousOn_schrodingerSolDeriv q lam y₀ y₁)
    (fun t ht ↦ by
      rw [schrodingerSol_zero]
      exact schrodingerSol_eq_add_intervalIntegral q lam y₀ y₁ t ht)

/-- `derivWithin (schrodingerSol q lam y₀ y₁) (Icc 0 1) t = schrodingerSolDeriv q lam y₀ y₁ t`
for all `t ∈ [0, 1]`. -/
theorem derivWithin_schrodingerSol (q : L2Unit 𝕜) (lam y₀ y₁ : 𝕜)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin (schrodingerSol q lam y₀ y₁) (Set.Icc 0 1) t = schrodingerSolDeriv q lam y₀ y₁ t :=
  (hasDerivWithinAt_schrodingerSol q lam y₀ y₁ t ht).derivWithin
    ((uniqueDiffOn_Icc zero_lt_one) t ht)

private lemma ae_hasDerivAt_schrodingerSol (q : L2Unit 𝕜) (lam y₀ y₁ : 𝕜) :
    ∀ᵐ t ∂unitIntervalMeasure,
      HasDerivAt (schrodingerSol q lam y₀ y₁) (schrodingerSolDeriv q lam y₀ y₁ t) t :=
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := schrodingerSol q lam y₀ y₁) zero_le_one
    (continuousOn_schrodingerSolDeriv q lam y₀ y₁).integrableOn_Icc).mpr fun t ht ↦ by
      rw [schrodingerSol_zero]; exact schrodingerSol_eq_add_intervalIntegral q lam y₀ y₁ t ht).2

/-- Almost-everywhere derivative of `schrodingerSolDeriv` on `[0, 1]`. -/
theorem ae_hasDerivAt_schrodingerSolDeriv (q : L2Unit 𝕜) (lam y₀ y₁ : 𝕜) :
    ∀ᵐ t ∂unitIntervalMeasure,
      HasDerivAt (schrodingerSolDeriv q lam y₀ y₁)
        ((q t - lam) * schrodingerSol q lam y₀ y₁ t) t :=
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := schrodingerSolDeriv q lam y₀ y₁) zero_le_one
    (integrableOn_potential_sub_mul (continuousOn_schrodingerSol q lam y₀ y₁))).mpr
      fun t ht ↦ by
        rw [schrodingerSolDeriv_zero]
        exact schrodingerSolDeriv_eq_add_intervalIntegral q lam y₀ y₁ t ht).2

/-- **Uniqueness on `[0, 1]`**: any `IsSchrodingerIVPSolOn (⇑q) lam y₀ y₁ y` agrees on `[0, 1]`
with `schrodingerSol q lam y₀ y₁`. -/
theorem eqOn_schrodingerSol_of_isSchrodingerIVPSolOn {q : L2Unit 𝕜} {lam y₀ y₁ : 𝕜}
    {y : ℝ → 𝕜} (hy : IsSchrodingerIVPSolOn (⇑q) lam y₀ y₁ y) :
    Set.EqOn y (schrodingerSol q lam y₀ y₁) (Set.Icc 0 1) := by
  rcases hy with ⟨y', hy_cont, hy'_cont, hint, _, _, heqy, heqy'⟩
  have hf := isCaratheodoryLipschitzOn_schrodingerField q lam
  have hz_int : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable (fun s ↦ schrodingerField (⇑q) lam s (y s, y' s)) volume 0 t := by
    intro t ht
    have h1 : IntervalIntegrable y' volume 0 t :=
      (hy'_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have h2 : IntervalIntegrable (fun s ↦ (q s - lam) * y s) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hint.mono_set (Set.Icc_subset_Icc_right ht.2))
    exact ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
  have hz_sol : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (y t, y' t) = (y₀, y₁) + ∫ s in (0 : ℝ)..t, schrodingerField (⇑q) lam s (y s, y' s) := by
    intro t ht
    have hfst : (∫ s in (0 : ℝ)..t, schrodingerField (⇑q) lam s (y s, y' s)).1 =
        ∫ s in (0 : ℝ)..t, y' s := by
      simpa only [ContinuousLinearMap.coe_fst', schrodingerField_apply] using
        ((ContinuousLinearMap.fst ℝ 𝕜 𝕜).intervalIntegral_comp_comm (hz_int t ht)).symm
    have hsnd : (∫ s in (0 : ℝ)..t, schrodingerField (⇑q) lam s (y s, y' s)).2 =
        ∫ s in (0 : ℝ)..t, (q s - lam) * y s := by
      simpa only [ContinuousLinearMap.coe_snd', schrodingerField_apply] using
        ((ContinuousLinearMap.snd ℝ 𝕜 𝕜).intervalIntegral_comp_comm (hz_int t ht)).symm
    ext
    · rw [Prod.fst_add, hfst]; exact heqy t ht
    · rw [Prod.snd_add, hsnd]; exact heqy' t ht
  exact fun t ht ↦ congrArg Prod.fst
    (hf.eqOn_forwardSol_of_eq_add_intervalIntegral (hy_cont.prodMk hy'_cont) hz_sol ht)

/-- **Uniqueness on `[0, 1]`** for `IsSchrodingerSolOn`: `y` agrees on `[0, 1]` with
`schrodingerSol q lam (y 0) (derivWithin y (Icc 0 1) 0)`. -/
theorem eqOn_schrodingerSol_of_isSchrodingerSolOn {q : L2Unit 𝕜} {lam : 𝕜} {y : ℝ → 𝕜}
    (hy : IsSchrodingerSolOn 𝕜 (⇑q) lam y) :
    Set.EqOn y (schrodingerSol q lam (y 0) (derivWithin y (Set.Icc 0 1) 0)) (Set.Icc 0 1) := by
  obtain ⟨y', hy_cont, hy'_cont, hint, heqy, heqy'⟩ := hy
  have hdw0 : y' 0 = derivWithin y (Set.Icc 0 1) 0 :=
    ((hasDerivWithinAt_of_eq_add_integral_continuousOn hy'_cont heqy 0
      (left_mem_Icc.mpr zero_le_one)).derivWithin
      ((uniqueDiffOn_Icc zero_lt_one) 0 (left_mem_Icc.mpr zero_le_one))).symm
  exact eqOn_schrodingerSol_of_isSchrodingerIVPSolOn
    ⟨y', hy_cont, hy'_cont, hint, rfl, hdw0, heqy, fun t ht ↦ by rw [← hdw0]; exact heqy' t ht⟩

private lemma schrodingerSolDeriv_eq_of_eqOn {q : L2Unit 𝕜} {lam y₀ y₁ : 𝕜}
    {g g' : ℝ → 𝕜} (heq : Set.EqOn (schrodingerSol q lam y₀ y₁) g (Set.Icc 0 1))
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (g' x) (Set.Icc 0 1) x)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    schrodingerSolDeriv q lam y₀ y₁ x = g' x := by
  rw [← derivWithin_schrodingerSol q lam y₀ y₁ hx, derivWithin_congr heq (heq hx)]
  exact (hd x hx).derivWithin ((uniqueDiffOn_Icc zero_lt_one) x hx)

/-- **Linearity (superposition)**: on `[0, 1]`,
`schrodingerSol q lam y₀ y₁ x = y₀ * schrodingerY1 q lam x + y₁ * schrodingerY2 q lam x`. -/
theorem schrodingerSol_eq_add (q : L2Unit 𝕜) (lam y₀ y₁ : 𝕜)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    schrodingerSol q lam y₀ y₁ x =
      y₀ * schrodingerY1 q lam x + y₁ * schrodingerY2 q lam x := by
  let u : ℝ → 𝕜 := fun t ↦ y₀ * schrodingerY1 q lam t + y₁ * schrodingerY2 q lam t
  let u' : ℝ → 𝕜 := fun t ↦ y₀ * schrodingerY1Deriv q lam t + y₁ * schrodingerY2Deriv q lam t
  have hu_cont : ContinuousOn u (Set.Icc 0 1) :=
    (continuousOn_const.mul (continuousOn_schrodingerSol q lam 1 0)).add
      (continuousOn_const.mul (continuousOn_schrodingerSol q lam 0 1))
  have hu'_cont : ContinuousOn u' (Set.Icc 0 1) :=
    (continuousOn_const.mul (continuousOn_schrodingerSolDeriv q lam 1 0)).add
      (continuousOn_const.mul (continuousOn_schrodingerSolDeriv q lam 0 1))
  have hu_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, u t = y₀ + ∫ s in (0 : ℝ)..t, u' s := fun t ht ↦ by
    have hi1 : IntervalIntegrable (schrodingerY1Deriv q lam) volume 0 t :=
      ((continuousOn_schrodingerSolDeriv q lam 1 0).mono
        (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hi2 : IntervalIntegrable (schrodingerY2Deriv q lam) volume 0 t :=
      ((continuousOn_schrodingerSolDeriv q lam 0 1).mono
        (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have h1 := schrodingerSol_eq_add_intervalIntegral q lam 1 0 t ht
    have h2 := schrodingerSol_eq_add_intervalIntegral q lam 0 1 t ht
    change schrodingerY1 q lam t = 1 + ∫ s in (0 : ℝ)..t, schrodingerY1Deriv q lam s at h1
    change schrodingerY2 q lam t = 0 + ∫ s in (0 : ℝ)..t, schrodingerY2Deriv q lam s at h2
    dsimp only [u, u']
    rw [intervalIntegral.integral_add (hi1.const_mul y₀) (hi2.const_mul y₁),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h1, h2]
    ring
  have hu'_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, u' t = y₁ + ∫ s in (0 : ℝ)..t, (q s - lam) * u s :=
    fun t ht ↦ by
      have hi1 : IntervalIntegrable (fun s ↦ (q s - lam) * schrodingerY1 q lam s) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((integrableOn_potential_sub_mul (continuousOn_schrodingerSol q lam 1 0)).mono_set
            (Set.Icc_subset_Icc_right ht.2))
      have hi2 : IntervalIntegrable (fun s ↦ (q s - lam) * schrodingerY2 q lam s) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((integrableOn_potential_sub_mul (continuousOn_schrodingerSol q lam 0 1)).mono_set
            (Set.Icc_subset_Icc_right ht.2))
      have h1 := schrodingerSolDeriv_eq_add_intervalIntegral q lam 1 0 t ht
      have h2 := schrodingerSolDeriv_eq_add_intervalIntegral q lam 0 1 t ht
      change schrodingerY1Deriv q lam t =
        0 + ∫ s in (0 : ℝ)..t, (q s - lam) * schrodingerY1 q lam s at h1
      change schrodingerY2Deriv q lam t =
        1 + ∫ s in (0 : ℝ)..t, (q s - lam) * schrodingerY2 q lam s at h2
      have hfun : (fun s ↦ (q s - lam) * u s) = fun s ↦
          y₀ * ((q s - lam) * schrodingerY1 q lam s) +
            y₁ * ((q s - lam) * schrodingerY2 q lam s) := by ext s; dsimp only [u]; ring
      dsimp only [u']
      rw [hfun, intervalIntegral.integral_add (hi1.const_mul y₀) (hi2.const_mul y₁),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h1, h2]
      ring
  exact (eqOn_schrodingerSol_of_isSchrodingerIVPSolOn
    ⟨u', hu_cont, hu'_cont, integrableOn_potential_sub_mul hu_cont,
      by simp [u], by simp [u'], hu_eq, hu'_eq⟩ hx).symm

/-- **Linearity for derivatives**: on `[0, 1]`,
`schrodingerSolDeriv q lam y₀ y₁ x =
y₀ * schrodingerY1Deriv q lam x + y₁ * schrodingerY2Deriv q lam x`. -/
theorem schrodingerSolDeriv_eq_add (q : L2Unit 𝕜) (lam y₀ y₁ : 𝕜)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    schrodingerSolDeriv q lam y₀ y₁ x =
      y₀ * schrodingerY1Deriv q lam x + y₁ * schrodingerY2Deriv q lam x :=
  schrodingerSolDeriv_eq_of_eqOn (fun _ ht ↦ schrodingerSol_eq_add q lam y₀ y₁ ht)
    (fun t ht ↦ ((hasDerivWithinAt_schrodingerSol q lam 1 0 t ht).const_mul y₀).add
      ((hasDerivWithinAt_schrodingerSol q lam 0 1 t ht).const_mul y₁)) hx

/-- Congruence of `schrodingerSol` under `unitIntervalMeasure`-a.e. equal potentials. -/
theorem schrodingerSol_congr_ae {q₁ q₂ : L2Unit 𝕜}
    (hq : (⇑q₁ : ℝ → 𝕜) =ᵐ[unitIntervalMeasure] ⇑q₂) (lam y₀ y₁ : 𝕜) :
    schrodingerSol q₁ lam y₀ y₁ = schrodingerSol q₂ lam y₀ y₁ := by
  have h : q₁ = q₂ := Lp.ext hq; subst h; rfl

/-- Congruence of `schrodingerSolDeriv` under `unitIntervalMeasure`-a.e. equal potentials. -/
theorem schrodingerSolDeriv_congr_ae {q₁ q₂ : L2Unit 𝕜}
    (hq : (⇑q₁ : ℝ → 𝕜) =ᵐ[unitIntervalMeasure] ⇑q₂) (lam y₀ y₁ : 𝕜) :
    schrodingerSolDeriv q₁ lam y₀ y₁ = schrodingerSolDeriv q₂ lam y₀ y₁ := by
  have h : q₁ = q₂ := Lp.ext hq; subst h; rfl

/-- Congruence of `schrodingerY1` under `unitIntervalMeasure`-a.e. equal potentials. -/
theorem schrodingerY1_congr_ae {q₁ q₂ : L2Unit 𝕜}
    (hq : (⇑q₁ : ℝ → 𝕜) =ᵐ[unitIntervalMeasure] ⇑q₂) (lam : 𝕜) :
    schrodingerY1 q₁ lam = schrodingerY1 q₂ lam := schrodingerSol_congr_ae hq lam 1 0

/-- Congruence of `schrodingerY2` under `unitIntervalMeasure`-a.e. equal potentials. -/
theorem schrodingerY2_congr_ae {q₁ q₂ : L2Unit 𝕜}
    (hq : (⇑q₁ : ℝ → 𝕜) =ᵐ[unitIntervalMeasure] ⇑q₂) (lam : 𝕜) :
    schrodingerY2 q₁ lam = schrodingerY2 q₂ lam := schrodingerSol_congr_ae hq lam 0 1

/-- Congruence of `schrodingerY1Deriv` under `unitIntervalMeasure`-a.e. equal potentials. -/
theorem schrodingerY1Deriv_congr_ae {q₁ q₂ : L2Unit 𝕜}
    (hq : (⇑q₁ : ℝ → 𝕜) =ᵐ[unitIntervalMeasure] ⇑q₂) (lam : 𝕜) :
    schrodingerY1Deriv q₁ lam = schrodingerY1Deriv q₂ lam := schrodingerSolDeriv_congr_ae hq lam 1 0

/-- Congruence of `schrodingerY2Deriv` under `unitIntervalMeasure`-a.e. equal potentials. -/
theorem schrodingerY2Deriv_congr_ae {q₁ q₂ : L2Unit 𝕜}
    (hq : (⇑q₁ : ℝ → 𝕜) =ᵐ[unitIntervalMeasure] ⇑q₂) (lam : 𝕜) :
    schrodingerY2Deriv q₁ lam = schrodingerY2Deriv q₂ lam := schrodingerSolDeriv_congr_ae hq lam 0 1

/-- `schrodingerY2 q lam` cannot vanish identically on `[0, 1]` since `y₂'(0) = 1`. -/
theorem schrodingerY2_not_eqOn_zero (q : L2Unit 𝕜) (lam : 𝕜) :
    ¬ Set.EqOn (schrodingerY2 q lam) 0 (Set.Icc 0 1) := by
  intro hz
  have hd : derivWithin (schrodingerY2 q lam) (Set.Icc 0 1) 0 = 0 := by
    rw [derivWithin_congr hz (hz (left_mem_Icc.mpr zero_le_one))]; simp
  rw [schrodingerY2_def, derivWithin_schrodingerSol q lam 0 1 (left_mem_Icc.mpr zero_le_one),
    schrodingerSolDeriv_zero] at hd
  exact one_ne_zero hd

/-- Every Dirichlet eigenfunction of `q` at `lam` is a nonzero scalar multiple of `schrodingerY2`
on `[0, 1]`. -/
theorem exists_ne_zero_mul_schrodingerY2_of_isSchrodingerDirichletEigenpair {q : L2Unit 𝕜}
    {lam : 𝕜} {y : ℝ → 𝕜} (hy : IsSchrodingerDirichletEigenpair (⇑q) lam y) :
    ∃ c : 𝕜, c ≠ 0 ∧ Set.EqOn y (fun t ↦ c * schrodingerY2 q lam t) (Set.Icc 0 1) := by
  rcases hy with ⟨hsol, hy0, _, t₀, ht₀, hyt₀⟩
  let c : 𝕜 := derivWithin y (Set.Icc 0 1) 0
  have heq : Set.EqOn y (fun t ↦ c * schrodingerY2 q lam t) (Set.Icc 0 1) := fun t ht ↦ by
    have h1 := eqOn_schrodingerSol_of_isSchrodingerSolOn hsol ht
    rwa [hy0, schrodingerSol_eq_add q lam 0 c ht, zero_mul, zero_add] at h1
  refine ⟨c, fun hc ↦ hyt₀ ?_, heq⟩
  simpa [hc] using heq ht₀

/-- `schrodingerY2 q lam` is a Dirichlet eigenfunction iff `schrodingerY2 q lam 1 = 0`. -/
theorem isSchrodingerDirichletEigenpair_schrodingerY2_iff (q : L2Unit 𝕜) (lam : 𝕜) :
    IsSchrodingerDirichletEigenpair (⇑q) lam (schrodingerY2 q lam) ↔
      schrodingerY2 q lam 1 = 0 := by
  refine ⟨fun h ↦ h.2.2.1, fun h1 ↦ ⟨isSchrodingerSolOn_schrodingerY2 q lam,
    schrodingerY2_zero q lam, h1, ?_⟩⟩
  by_contra hnone; push Not at hnone; exact schrodingerY2_not_eqOn_zero q lam hnone

/-- **Dirichlet eigenvalue characterization**: `lam` is a Dirichlet eigenvalue of
`-y'' + q y = lam y` on `[0, 1]` iff `schrodingerY2 q lam 1 = 0`. -/
theorem exists_isSchrodingerDirichletEigenpair_iff (q : L2Unit 𝕜) (lam : 𝕜) :
    (∃ y : ℝ → 𝕜, IsSchrodingerDirichletEigenpair (⇑q) lam y) ↔
      schrodingerY2 q lam 1 = 0 := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨c, hc, heq⟩ := exists_ne_zero_mul_schrodingerY2_of_isSchrodingerDirichletEigenpair hy
    have hy1 := hy.2.2.1
    rw [heq (right_mem_Icc.mpr zero_le_one)] at hy1
    exact (mul_eq_zero.mp hy1).resolve_left hc
  · intro h1
    exact ⟨schrodingerY2 q lam, (isSchrodingerDirichletEigenpair_schrodingerY2_iff q lam).mpr h1⟩

end FundamentalSols

end CaratheodorySystem

/-! ### 4. Wronskian, Grönwall Bounds, Shift Equivariance, and `q = 0` Closed Forms -/

section StructuralProperties

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Wronskian conservation**: for any two Carathéodory solutions with initial conditions
`(y₀, y₁)` and `(z₀, z₁)`, their Wronskian is constant and equal to `y₀ * z₁ - y₁ * z₀` on
`[0, 1]`. -/
theorem wronskian_schrodingerSol (q : L2Unit 𝕜) (lam y₀ y₁ z₀ z₁ : 𝕜)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    schrodingerSol q lam y₀ y₁ x * schrodingerSolDeriv q lam z₀ z₁ x -
      schrodingerSolDeriv q lam y₀ y₁ x * schrodingerSol q lam z₀ z₁ x =
      y₀ * z₁ - y₁ * z₀ := by
  let W : ℝ → 𝕜 := fun t ↦
    schrodingerSol q lam y₀ y₁ t * schrodingerSolDeriv q lam z₀ z₁ t -
      schrodingerSolDeriv q lam y₀ y₁ t * schrodingerSol q lam z₀ z₁ t
  have hW_ac : AbsolutelyContinuousOnInterval W 0 1 :=
    ((absolutelyContinuousOnInterval_schrodingerSol q lam y₀ y₁).smul
      (absolutelyContinuousOnInterval_schrodingerSolDeriv q lam z₀ z₁)).sub
      ((absolutelyContinuousOnInterval_schrodingerSolDeriv q lam y₀ y₁).smul
        (absolutelyContinuousOnInterval_schrodingerSol q lam z₀ z₁))
  have hW_ae : ∀ᵐ t ∂volume.restrict (Set.Icc 0 1), HasDerivAt W 0 t := by
    filter_upwards [ae_hasDerivAt_schrodingerSol q lam y₀ y₁,
      ae_hasDerivAt_schrodingerSol q lam z₀ z₁,
      ae_hasDerivAt_schrodingerSolDeriv q lam y₀ y₁,
      ae_hasDerivAt_schrodingerSolDeriv q lam z₀ z₁] with t hdu hdv hdu' hdv'
    exact ((hdu.mul hdv').sub (hdu'.mul hdv)).congr_deriv (by ring)
  have heq := ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := W) zero_le_one integrableOn_zero).mp ⟨hW_ac, hW_ae⟩) x hx
  simpa only [W, schrodingerSol_zero, schrodingerSolDeriv_zero,
    intervalIntegral.integral_zero, add_zero] using heq

/-- **Wronskian = 1**: `y₁(x) y₂'(x) - y₁'(x) y₂(x) = 1` for all `x ∈ [0, 1]`. -/
theorem wronskian_schrodingerY1_schrodingerY2 (q : L2Unit 𝕜) (lam : 𝕜)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    schrodingerY1 q lam x * schrodingerY2Deriv q lam x -
      schrodingerY1Deriv q lam x * schrodingerY2 q lam x = 1 := by
  simpa only [schrodingerY1_def, schrodingerY1Deriv_def, schrodingerY2_def, schrodingerY2Deriv_def,
    mul_one, zero_mul, sub_zero] using wronskian_schrodingerSol q lam 1 0 0 1 hx

private lemma integrableOn_weight_schrodinger (q : L2Unit 𝕜) (lam : 𝕜) :
    IntegrableOn (fun s ↦ 1 + ‖q s - lam‖) (Set.Icc 0 1) :=
  (isCaratheodoryLipschitzOn_schrodingerField q lam).integrableOn_bound

private lemma integral_weight_schrodinger_le (q : L2Unit 𝕜) (lam : 𝕜)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..x, (1 + ‖q s - lam‖) ≤ 1 + ‖q‖ + ‖lam‖ := by
  have hk_iv : IntervalIntegrable (fun s ↦ 1 + ‖q s - lam‖) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (integrableOn_weight_schrodinger q lam)
  have h1 := intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
    (Eventually.of_forall fun _ ↦ by positivity) hk_iv
  have hi_1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have hi_q : IntervalIntegrable (fun s ↦ ‖q s‖) volume 0 1 := (intervalIntegrable_of_l2Unit q).norm
  have hi_lam : IntervalIntegrable (fun _ : ℝ ↦ ‖lam‖) volume 0 1 := intervalIntegrable_const
  have hi_ql : IntervalIntegrable (fun s ↦ ‖q s - lam‖) volume 0 1 :=
    ((intervalIntegrable_of_l2Unit q).sub intervalIntegrable_const).norm
  have h2 : ∫ s in (0 : ℝ)..1, (1 + ‖q s - lam‖) ≤
      ∫ s in (0 : ℝ)..1, (1 + (‖q s‖ + ‖lam‖)) :=
    intervalIntegral.integral_mono_ae zero_le_one (hi_1.add hi_ql) (hi_1.add (hi_q.add hi_lam))
      (Eventually.of_forall fun s ↦ by dsimp only; gcongr; exact norm_sub_le _ _)
  have h3 : ∫ s in (0 : ℝ)..1, (1 + (‖q s‖ + ‖lam‖)) =
      1 + (∫ s in (0 : ℝ)..1, ‖q s‖) + ‖lam‖ := by
    rw [intervalIntegral.integral_add hi_1 (hi_q.add hi_lam),
      intervalIntegral.integral_add hi_q hi_lam, intervalIntegral.integral_const,
      intervalIntegral.integral_const]
    simp; ring
  exact h1.trans (h2.trans (h3.le.trans (by linarith [l2Unit_l1_norm_le q])))

/-- **Grönwall exponential bound** for the joint state `(y, y')` on `[0, 1]` in terms of
`∫ s in 0..x, (1 + ‖q s - lam‖)`. -/
theorem max_norm_schrodingerSol_le_exp_integral (q : L2Unit 𝕜) (lam y₀ y₁ : 𝕜)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    max ‖schrodingerSol q lam y₀ y₁ x‖ ‖schrodingerSolDeriv q lam y₀ y₁ x‖ ≤
      max ‖y₀‖ ‖y₁‖ * Real.exp (∫ s in (0 : ℝ)..x, (1 + ‖q s - lam‖)) := by
  have hf := isCaratheodoryLipschitzOn_schrodingerField q lam
  let z := hf.forwardSol (y₀, y₁)
  let u : ℝ → ℝ := fun t ↦ ‖z t‖
  let k : ℝ → ℝ := fun t ↦ 1 + ‖q t - lam‖
  have hu_cont : ContinuousOn u (Set.Icc 0 1) := (hf.continuousOn_forwardSol (y₀, y₁)).norm
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, u t ≤ max ‖y₀‖ ‖y₁‖ + ∫ s in (0 : ℝ)..t, k s * u s := by
    intro t ht
    have hi_f := intervalIntegrable_schrodingerField_forwardSol q lam y₀ y₁ ht
    have hi_ku : IntervalIntegrable (fun s ↦ k s * u s) volume 0 t := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
      refine (((integrableOn_weight_schrodinger q lam).mono_set
        (Set.Icc_subset_Icc_right ht.2)).mul_const (max M 0)).mono'
        (((integrableOn_weight_schrodinger q lam).mono_set
          (Set.Icc_subset_Icc_right ht.2)).aestronglyMeasurable.mul
          ((hu_cont.mono (Set.Icc_subset_Icc_right ht.2)).aestronglyMeasurable
            measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hus : u s ≤ M := by
        simpa only [u, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (z s))] using
          hM s (Set.Icc_subset_Icc_right ht.2 hs)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hus.trans (le_max_left M 0)) (by positivity)
    calc u t = ‖(y₀, y₁) + ∫ s in (0 : ℝ)..t, schrodingerField (⇑q) lam s (z s)‖ := by
          rw [← hf.forwardSol_eq_add_intervalIntegral (y₀, y₁) t ht]
      _ ≤ ‖(y₀, y₁)‖ + ‖∫ s in (0 : ℝ)..t, schrodingerField (⇑q) lam s (z s)‖ := norm_add_le _ _
      _ ≤ ‖(y₀, y₁)‖ + ∫ s in (0 : ℝ)..t, ‖schrodingerField (⇑q) lam s (z s)‖ := by
          gcongr; exact intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ max ‖y₀‖ ‖y₁‖ + ∫ s in (0 : ℝ)..t, k s * u s := by
          rw [Prod.norm_def]; gcongr
          exact intervalIntegral.integral_mono_ae ht.1 hi_f.norm hi_ku
            (Eventually.of_forall fun s ↦ norm_schrodingerField_le (⇑q) lam s (z s))
  have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont
    (integrableOn_weight_schrodinger q lam) (Eventually.of_forall fun _ ↦ by positivity) hle x hx
  simpa only [u, z, Prod.norm_def, schrodingerSol_def, schrodingerSolDeriv_def] using hgr

/-- Uniform Grönwall $L^\infty$ bound for `schrodingerSol` on `[0, 1]`. -/
theorem norm_schrodingerSol_le (q : L2Unit 𝕜) (lam y₀ y₁ : 𝕜)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖schrodingerSol q lam y₀ y₁ x‖ ≤ max ‖y₀‖ ‖y₁‖ * Real.exp (1 + ‖q‖ + ‖lam‖) :=
  (le_max_left _ _).trans ((max_norm_schrodingerSol_le_exp_integral q lam y₀ y₁ hx).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (integral_weight_schrodinger_le q lam hx))
      (le_max_of_le_left (norm_nonneg _))))

/-- Uniform Grönwall $L^\infty$ bound for `schrodingerSolDeriv` on `[0, 1]`. -/
theorem norm_schrodingerSolDeriv_le (q : L2Unit 𝕜) (lam y₀ y₁ : 𝕜)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖schrodingerSolDeriv q lam y₀ y₁ x‖ ≤ max ‖y₀‖ ‖y₁‖ * Real.exp (1 + ‖q‖ + ‖lam‖) :=
  (le_max_right _ _).trans ((max_norm_schrodingerSol_le_exp_integral q lam y₀ y₁ hx).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (integral_weight_schrodinger_le q lam hx))
      (le_max_of_le_left (norm_nonneg _))))

/-- Uniform Grönwall $L^\infty$ bound for `schrodingerY1` on `[0, 1]`. -/
theorem norm_schrodingerY1_le (q : L2Unit 𝕜) (lam : 𝕜) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖schrodingerY1 q lam x‖ ≤ Real.exp (1 + ‖q‖ + ‖lam‖) := by
  simpa [schrodingerY1_def] using norm_schrodingerSol_le q lam 1 0 hx

/-- Uniform Grönwall $L^\infty$ bound for `schrodingerY1Deriv` on `[0, 1]`. -/
theorem norm_schrodingerY1Deriv_le (q : L2Unit 𝕜) (lam : 𝕜)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖schrodingerY1Deriv q lam x‖ ≤ Real.exp (1 + ‖q‖ + ‖lam‖) := by
  simpa [schrodingerY1Deriv_def] using norm_schrodingerSolDeriv_le q lam 1 0 hx

/-- Uniform Grönwall $L^\infty$ bound for `schrodingerY2` on `[0, 1]`. -/
theorem norm_schrodingerY2_le (q : L2Unit 𝕜) (lam : 𝕜) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖schrodingerY2 q lam x‖ ≤ Real.exp (1 + ‖q‖ + ‖lam‖) := by
  simpa [schrodingerY2_def] using norm_schrodingerSol_le q lam 0 1 hx

/-- Uniform Grönwall $L^\infty$ bound for `schrodingerY2Deriv` on `[0, 1]`. -/
theorem norm_schrodingerY2Deriv_le (q : L2Unit 𝕜) (lam : 𝕜)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖schrodingerY2Deriv q lam x‖ ≤ Real.exp (1 + ‖q‖ + ‖lam‖) := by
  simpa [schrodingerY2Deriv_def] using norm_schrodingerSolDeriv_le q lam 0 1 hx

/-- **Constant-shift equivariance**: adding a constant potential `c` shifts `λ` to `λ - c`. -/
theorem schrodingerSol_add_constL2Unit (q : L2Unit 𝕜) (c lam y₀ y₁ : 𝕜)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    schrodingerSol (q + constL2Unit c) lam y₀ y₁ x = schrodingerSol q (lam - c) y₀ y₁ x := by
  have hae : (⇑(q + constL2Unit c) : ℝ → 𝕜) =ᵐ[unitIntervalMeasure] fun t ↦ q t + c := by
    filter_upwards [MeasureTheory.Lp.coeFn_add q (constL2Unit c), constL2Unit_ae_eq c] with t h1 h2
    rw [h1, Pi.add_apply, h2]
  rcases isSchrodingerIVPSolOn_schrodingerSol q (lam - c) y₀ y₁ with
    ⟨y', hy, hy', hint, hy0, hy'0, heqy, heqy'⟩
  have hshift : ∀ t : ℝ, (q t + c - lam) = q t - (lam - c) := fun t ↦ by ring
  have hsol : IsSchrodingerIVPSolOn (fun t ↦ q t + c) lam y₀ y₁
      (schrodingerSol q (lam - c) y₀ y₁) :=
    ⟨y', hy, hy', by simpa only [hshift] using hint, hy0, hy'0, heqy,
      fun t ht ↦ by simpa only [hshift] using heqy' t ht⟩
  exact (eqOn_schrodingerSol_of_isSchrodingerIVPSolOn
    ((isSchrodingerIVPSolOn_congr_ae hae).mpr hsol) hx).symm

/-- Constant-shift equivariance for `schrodingerSolDeriv` on `[0, 1]`. -/
theorem schrodingerSolDeriv_add_constL2Unit (q : L2Unit 𝕜) (c lam y₀ y₁ : 𝕜)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    schrodingerSolDeriv (q + constL2Unit c) lam y₀ y₁ x =
      schrodingerSolDeriv q (lam - c) y₀ y₁ x := by
  have heq : Set.EqOn (schrodingerSol (q + constL2Unit c) lam y₀ y₁)
      (schrodingerSol q (lam - c) y₀ y₁) (Set.Icc 0 1) :=
    fun t ht ↦ schrodingerSol_add_constL2Unit q c lam y₀ y₁ ht
  rw [← derivWithin_schrodingerSol (q + constL2Unit c) lam y₀ y₁ hx,
    ← derivWithin_schrodingerSol q (lam - c) y₀ y₁ hx]
  exact derivWithin_congr heq (heq hx)

/-- Constant-shift equivariance for `schrodingerY1` on `[0, 1]`. -/
theorem schrodingerY1_add_constL2Unit (q : L2Unit 𝕜) (c lam : 𝕜)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    schrodingerY1 (q + constL2Unit c) lam x = schrodingerY1 q (lam - c) x :=
  schrodingerSol_add_constL2Unit q c lam 1 0 hx

/-- Constant-shift equivariance for `schrodingerY2` on `[0, 1]`. -/
theorem schrodingerY2_add_constL2Unit (q : L2Unit 𝕜) (c lam : 𝕜)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    schrodingerY2 (q + constL2Unit c) lam x = schrodingerY2 q (lam - c) x :=
  schrodingerSol_add_constL2Unit q c lam 0 1 hx

/-- Constant-shift equivariance for `schrodingerY1Deriv` on `[0, 1]`. -/
theorem schrodingerY1Deriv_add_constL2Unit (q : L2Unit 𝕜) (c lam : 𝕜)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    schrodingerY1Deriv (q + constL2Unit c) lam x = schrodingerY1Deriv q (lam - c) x :=
  schrodingerSolDeriv_add_constL2Unit q c lam 1 0 hx

/-- Constant-shift equivariance for `schrodingerY2Deriv` on `[0, 1]`. -/
theorem schrodingerY2Deriv_add_constL2Unit (q : L2Unit 𝕜) (c lam : 𝕜)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    schrodingerY2Deriv (q + constL2Unit c) lam x = schrodingerY2Deriv q (lam - c) x :=
  schrodingerSolDeriv_add_constL2Unit q c lam 0 1 hx

end StructuralProperties

section FreePotential

/-- Free-potential fundamental Dirichlet solution kernel
`s_λ(x) = sin(√λ x) / √λ` (meaningful for `0 < λ`). -/
noncomputable def freeKernelSin (lam x : ℝ) : ℝ := Real.sin (Real.sqrt lam * x) / Real.sqrt lam

/-- Definitional formula for `freeKernelSin`. -/
theorem freeKernelSin_def (lam x : ℝ) :
    freeKernelSin lam x = Real.sin (Real.sqrt lam * x) / Real.sqrt lam := rfl

@[simp, grind =]
theorem freeKernelSin_apply (lam x : ℝ) :
    freeKernelSin lam x = Real.sin (Real.sqrt lam * x) / Real.sqrt lam := rfl

private lemma isSchrodingerIVPSolOn_zero_potential_of_hasDerivAt {lam y₀ y₁ : ℝ}
    {y y' : ℝ → ℝ} (hy0 : y 0 = y₀) (hy'0 : y' 0 = y₁)
    (h1 : ∀ t, HasDerivAt y (y' t) t) (h2 : ∀ t, HasDerivAt y' ((0 - lam) * y t) t) :
    IsSchrodingerIVPSolOn (⇑(0 : L2Unit ℝ)) lam y₀ y₁ y := by
  have hy_c : Continuous y := continuous_iff_continuousAt.mpr fun t ↦ (h1 t).continuousAt
  have hy'_c : Continuous y' := continuous_iff_continuousAt.mpr fun t ↦ (h2 t).continuousAt
  have heq1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, y t = y₀ + ∫ s in (0 : ℝ)..t, y' s := fun t _ ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ h1 s)
      (hy'_c.intervalIntegrable (μ := volume) 0 t)
    linarith
  have heq2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, y' t = y₁ + ∫ s in (0 : ℝ)..t, (0 - lam) * y s :=
    fun t _ ↦ by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ h2 s)
        ((continuous_const.mul hy_c).intervalIntegrable (μ := volume) 0 t)
      linarith
  have hzero : IsSchrodingerIVPSolOn (fun _ : ℝ ↦ (0 : ℝ)) lam y₀ y₁ y :=
    ⟨y', hy_c.continuousOn, hy'_c.continuousOn,
      (continuous_const.mul hy_c).continuousOn.integrableOn_Icc, hy0, hy'0, heq1, heq2⟩
  exact (isSchrodingerIVPSolOn_congr_ae
    (MeasureTheory.Lp.coeFn_zero ℝ 2 unitIntervalMeasure)).mpr hzero

/-- Closed form of `schrodingerY1` for `q = 0` and `0 < lam` on `[0, 1]`. -/
theorem schrodingerY1_zero_of_pos {lam : ℝ} (hlam : 0 < lam)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    schrodingerY1 (0 : L2Unit ℝ) lam x = Real.cos (Real.sqrt lam * x) := by
  let w := Real.sqrt lam
  have hsq : w ^ 2 = lam := Real.sq_sqrt hlam.le
  have hivp : IsSchrodingerIVPSolOn (⇑(0 : L2Unit ℝ)) lam 1 0 (fun t ↦ Real.cos (w * t)) := by
    refine isSchrodingerIVPSolOn_zero_potential_of_hasDerivAt (y' := fun t ↦ -w * Real.sin (w * t))
      (by simp) (by simp) (fun t ↦ ?_) (fun t ↦ ?_)
    · exact (((hasDerivAt_id t).const_mul w).cos).congr_deriv (by simp; ring)
    · refine ((((hasDerivAt_id t).const_mul w).sin).const_mul (-w)).congr_deriv ?_
      simp only [id_eq, mul_one, zero_sub]
      rw [show -w * (Real.cos (w * t) * w) = -(w ^ 2) * Real.cos (w * t) by ring, hsq]
  exact (eqOn_schrodingerSol_of_isSchrodingerIVPSolOn hivp hx).symm

/-- Closed form of `schrodingerY1Deriv` for `q = 0` and `0 < lam` on `[0, 1]`. -/
theorem schrodingerY1Deriv_zero_of_pos {lam : ℝ} (hlam : 0 < lam)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    schrodingerY1Deriv (0 : L2Unit ℝ) lam x = -Real.sqrt lam * Real.sin (Real.sqrt lam * x) :=
  schrodingerSolDeriv_eq_of_eqOn
    (g' := fun t ↦ -Real.sqrt lam * Real.sin (Real.sqrt lam * t))
    (fun _ ht ↦ schrodingerY1_zero_of_pos hlam ht)
    (fun t _ ↦ ((((hasDerivAt_id t).const_mul (Real.sqrt lam)).cos).congr_deriv
      (by simp; ring)).hasDerivWithinAt) hx

/-- Closed form of `schrodingerY2` for `q = 0` and `0 < lam` on `[0, 1]`. -/
theorem schrodingerY2_zero_of_pos {lam : ℝ} (hlam : 0 < lam)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    schrodingerY2 (0 : L2Unit ℝ) lam x = freeKernelSin lam x := by
  let w := Real.sqrt lam
  have hw : w ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have hsq : w ^ 2 = lam := Real.sq_sqrt hlam.le
  have hivp : IsSchrodingerIVPSolOn (⇑(0 : L2Unit ℝ)) lam 0 1 (freeKernelSin lam) := by
    refine isSchrodingerIVPSolOn_zero_potential_of_hasDerivAt (y' := fun t ↦ Real.cos (w * t))
      (by simp) (by simp [w]) (fun t ↦ ?_) (fun t ↦ ?_)
    · exact ((((hasDerivAt_id t).const_mul w).sin).div_const w).congr_deriv
        (by simp; field_simp [hw])
    · refine (((hasDerivAt_id t).const_mul w).cos).congr_deriv ?_
      simp only [id_eq, mul_one, zero_sub, freeKernelSin_def, w]
      field_simp [hw]; rw [hsq]; ring
  exact (eqOn_schrodingerSol_of_isSchrodingerIVPSolOn hivp hx).symm

/-- Closed form of `schrodingerY2Deriv` for `q = 0` and `0 < lam` on `[0, 1]`. -/
theorem schrodingerY2Deriv_zero_of_pos {lam : ℝ} (hlam : 0 < lam)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    schrodingerY2Deriv (0 : L2Unit ℝ) lam x = Real.cos (Real.sqrt lam * x) := by
  have hw : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  exact schrodingerSolDeriv_eq_of_eqOn (g' := fun t ↦ Real.cos (Real.sqrt lam * t))
    (fun _ ht ↦ schrodingerY2_zero_of_pos hlam ht)
    (fun t _ ↦ (((((hasDerivAt_id t).const_mul (Real.sqrt lam)).sin).div_const
      (Real.sqrt lam)).congr_deriv (by simp; field_simp [hw])).hasDerivWithinAt) hx

/-- Closed form of `schrodingerY1` for `q = 0` and `lam = 0` on `[0, 1]`. -/
theorem schrodingerY1_zero_zero {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    schrodingerY1 (0 : L2Unit ℝ) 0 x = 1 :=
  (eqOn_schrodingerSol_of_isSchrodingerIVPSolOn
    (isSchrodingerIVPSolOn_zero_potential_of_hasDerivAt (y' := fun _ ↦ 0) rfl rfl
      (fun t ↦ hasDerivAt_const t (1 : ℝ))
      (fun t ↦ by simpa using hasDerivAt_const t (0 : ℝ))) hx).symm

/-- Closed form of `schrodingerY1Deriv` for `q = 0` and `lam = 0` on `[0, 1]`. -/
theorem schrodingerY1Deriv_zero_zero {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    schrodingerY1Deriv (0 : L2Unit ℝ) 0 x = 0 :=
  schrodingerSolDeriv_eq_of_eqOn (g' := fun _ ↦ 0) (fun _ ht ↦ schrodingerY1_zero_zero ht)
    (fun t _ ↦ (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt) hx

/-- Closed form of `schrodingerY2` for `q = 0` and `lam = 0` on `[0, 1]`. -/
theorem schrodingerY2_zero_zero {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    schrodingerY2 (0 : L2Unit ℝ) 0 x = x :=
  (eqOn_schrodingerSol_of_isSchrodingerIVPSolOn
    (isSchrodingerIVPSolOn_zero_potential_of_hasDerivAt (y' := fun _ ↦ 1) rfl rfl
      (fun t ↦ hasDerivAt_id t) (fun t ↦ by simpa using hasDerivAt_const t (1 : ℝ))) hx).symm

/-- Closed form of `schrodingerY2Deriv` for `q = 0` and `lam = 0` on `[0, 1]`. -/
theorem schrodingerY2Deriv_zero_zero {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    schrodingerY2Deriv (0 : L2Unit ℝ) 0 x = 1 :=
  schrodingerSolDeriv_eq_of_eqOn (g' := fun _ ↦ 1) (fun _ ht ↦ schrodingerY2_zero_zero ht)
    (fun t _ ↦ (hasDerivAt_id t).hasDerivWithinAt) hx

/-- Closed form of `schrodingerY2` for a constant potential `constL2Unit c` when `c < lam`. -/
theorem schrodingerY2_constL2Unit_of_lt {c lam : ℝ} (hcl : c < lam)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    schrodingerY2 (constL2Unit c) lam x = freeKernelSin (lam - c) x := by
  have h := schrodingerY2_add_constL2Unit (0 : L2Unit ℝ) c lam hx
  rw [zero_add] at h
  exact h.trans (schrodingerY2_zero_of_pos (sub_pos.mpr hcl) hx)

/-- The lowest Dirichlet eigenvalue `π^2` of the free Laplacian (`q = 0`) vanishes for `y₂` at
`x = 1` and yields a genuine Dirichlet eigenpair. -/
theorem isSchrodingerDirichletEigenpair_zero_pi_sq :
    IsSchrodingerDirichletEigenpair (⇑(0 : L2Unit ℝ)) (Real.pi ^ 2)
      (schrodingerY2 (0 : L2Unit ℝ) (Real.pi ^ 2)) := by
  rw [isSchrodingerDirichletEigenpair_schrodingerY2_iff,
    schrodingerY2_zero_of_pos (sq_pos_of_pos Real.pi_pos) (right_mem_Icc.mpr zero_le_one),
    freeKernelSin_def, Real.sqrt_sq Real.pi_pos.le, mul_one, Real.sin_pi, zero_div]

end FreePotential

end Papers.arxiv_2202_08191
