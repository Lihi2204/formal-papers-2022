module

/- Source paper attribution (adapted work):
   Adapted from: Valeria Giunta, Thomas Hillen, Mark A. Lewis, and Jonathan R. Potts,
   "Detecting minimum energy states and multi-stability in nonlocal advection-diffusion
   models for interacting species", arXiv:2206.07398 (v1),
   https://arxiv.org/abs/2206.07398. Copyright (c) 2022 Valeria Giunta, Thomas Hillen,
   Mark A. Lewis, and Jonathan R. Potts; licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Pi

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Periodic Torus Calculus, Vector Norms, and Spatial Convolution

Torus domain, vector $L^p$ norms, periodic differential calculus, integration by parts,
and symmetric-kernel spatial convolution infrastructure for `arXiv:2206.07398v1`.

## Main declarations

- **Domain, measures, and vector $L^p$ norms**:
  `PeriodicTorus`, `setMeasure`, `setMeasure_eq_setIntegral_one`, `torusVolume`,
  `volume_univ_periodicTorus`, `setMeasure_univ_periodicTorus`, `torusVolume_pos`,
  `vecLpSumNorm`, `vecLInfNorm`.
- **Periodic boundary conditions, torus calculus, and integration by parts**:
  `torusMk`, `torusMk_update_add_period`, `torusCoordLine`, `torusPartialDeriv`,
  `torusGrad`, `torusDiv`, `torusLaplacian`, `IsTorusC1`, `IsTorusC2`,
  `integral_torusPartialDeriv_eq_zero`, `integral_torusDiv_eq_zero`,
  `integral_torusDiv_smul_torusGrad_mul`.
- **Torus convolution, symmetric kernel self-adjointness, and concrete kernels**:
  `torusConv`, `IsAdmissibleKernel`, `integral_mul_torusConv_eq_of_even`,
  `isTorusC1_torusConv`, `isTorusC2_torusConv`, `torusPartialDeriv_torusConv`,
  `topHatKernel`, `isAdmissibleKernel_topHatKernel`, `cosineKernel`,
  `isAdmissibleKernel_cosineKernel`.

## Source correspondence

- `ems_giuntaetal.tex` (`arXiv:2206.07398v1`),
  Section 1.1 (lines 200–231: set measure on line 204, periodic boundary conditions on line 222,
  vector $L^p$ norms), Section 3 (periodic integration by parts on line 393 and periodic FTC on
  line 407), and Section 4 (1D periodized top-hat kernel on line 489).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_07398

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators Real

/-! ### 1. Periodic Torus Domain, Set Measure, and Vector $L^p$ Norms -/

section DomainAndNorms

/-- The periodic $n$-dimensional torus domain
$\mathbb{T} = \prod_{j=1}^n (\mathbb{R} / L_j \mathbb{Z})$ with side lengths `L : Fin n → ℝ`. -/
abbrev PeriodicTorus {n : ℕ} (L : Fin n → ℝ) : Type :=
  ∀ j : Fin n, AddCircle (L j)

/-- The Lebesgue/volume measure of a set `S` as a real number, matching `|S| = ∫_S 1 dx`
(Section 1.1, `ems_giuntaetal.tex` line 204). -/
def setMeasure {α : Type*} [MeasureSpace α] (S : Set α) : ℝ :=
  volume.real S

/-- Definitional formula for `setMeasure`. -/
theorem setMeasure_def {α : Type*} [MeasureSpace α] (S : Set α) :
    setMeasure S = volume.real S := by rfl

/-- `setMeasure S` equals the set integral of the constant function `1` over `S`
(Section 1.1, `ems_giuntaetal.tex` line 204). -/
theorem setMeasure_eq_setIntegral_one {α : Type*} [MeasureSpace α] (S : Set α) :
    setMeasure S = ∫ _x in S, (1 : ℝ) := by
  rw [setMeasure_def, setIntegral_const, smul_eq_mul, mul_one]

/-- Total volume $|\mathbb{T}| = \prod_{j=1}^n L_j$ of the periodic torus `PeriodicTorus L`. -/
def torusVolume {n : ℕ} (L : Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, L j

/-- Definitional formula for `torusVolume`. -/
theorem torusVolume_def {n : ℕ} (L : Fin n → ℝ) :
    torusVolume L = ∏ j : Fin n, L j := by rfl

/-- Total volume `volume Set.univ` of `PeriodicTorus L` in `ℝ≥0∞`. -/
theorem volume_univ_periodicTorus {n : ℕ} (L : Fin n → ℝ) [∀ j, Fact (0 < L j)] :
    volume (Set.univ : Set (PeriodicTorus L)) = ENNReal.ofReal (torusVolume L) := by
  rw [torusVolume_def, volume_pi, Measure.pi_univ]
  simp_rw [AddCircle.measure_univ]
  rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (Fact.out : 0 < L j).le]

/-- Positivity of `torusVolume L` when all side lengths satisfy `0 < L j`. -/
theorem torusVolume_pos {n : ℕ} (L : Fin n → ℝ) [∀ j, Fact (0 < L j)] :
    0 < torusVolume L :=
  Finset.prod_pos fun _ _ ↦ Fact.out

/-- Real measure of the full torus `PeriodicTorus L` (`setMeasure Set.univ = torusVolume L`). -/
theorem setMeasure_univ_periodicTorus {n : ℕ} (L : Fin n → ℝ) [∀ j, Fact (0 < L j)] :
    setMeasure (Set.univ : Set (PeriodicTorus L)) = torusVolume L := by
  rw [setMeasure_def, Measure.real_def, volume_univ_periodicTorus,
    ENNReal.toReal_ofReal (torusVolume_pos L).le]

/-- Vector $L^p$ norm on `(L^p(Ω))^M` for `1 ≤ p < ∞`, defined as
`‖g‖_{(L^p)^M} = ∑_{i=1}^M ‖g_i‖_{L^p}`. -/
def vecLpSumNorm (p : ℝ≥0∞) {α : Type*} [MeasureSpace α] {M : ℕ} (g : Fin M → α → ℝ) : ℝ :=
  ∑ i : Fin M, (MeasureTheory.eLpNorm (g i) p volume).toReal

/-- Definitional formula for `vecLpSumNorm`. -/
theorem vecLpSumNorm_def (p : ℝ≥0∞) {α : Type*} [MeasureSpace α] {M : ℕ}
    (g : Fin M → α → ℝ) :
    vecLpSumNorm p g = ∑ i : Fin M, (MeasureTheory.eLpNorm (g i) p volume).toReal := by rfl

/-- Vector $L^\infty$ norm on `(L^\infty(Ω))^M`, defined as
`‖g‖_{(L^\infty)^M} = max_{i=1,\dots,M} ‖g_i‖_{L^\infty}`. -/
def vecLInfNorm {α : Type*} [MeasureSpace α] {M : ℕ} (g : Fin M → α → ℝ) : ℝ :=
  ((Finset.sup (Finset.univ : Finset (Fin M))
    (fun i ↦ (MeasureTheory.eLpNorm (g i) ∞ volume).toNNReal) : ℝ≥0) : ℝ)

/-- Definitional formula for `vecLInfNorm`. -/
theorem vecLInfNorm_def {α : Type*} [MeasureSpace α] {M : ℕ} (g : Fin M → α → ℝ) :
    vecLInfNorm g = ((Finset.sup (Finset.univ : Finset (Fin M))
      (fun i ↦ (MeasureTheory.eLpNorm (g i) ∞ volume).toNNReal) : ℝ≥0) : ℝ) := by rfl

theorem vecLpSumNorm_nonneg (p : ℝ≥0∞) {α : Type*} [MeasureSpace α] {M : ℕ}
    (g : Fin M → α → ℝ) : 0 ≤ vecLpSumNorm p g := by
  rw [vecLpSumNorm_def]
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

@[simp, grind =]
theorem vecLpSumNorm_zero (p : ℝ≥0∞) {α : Type*} [MeasureSpace α] {M : ℕ} :
    vecLpSumNorm p (0 : Fin M → α → ℝ) = 0 := by
  simp [vecLpSumNorm_def]

theorem vecLpSumNorm_smul (p : ℝ≥0∞) {α : Type*} [MeasureSpace α] {M : ℕ}
    (c : ℝ) (g : Fin M → α → ℝ) :
    vecLpSumNorm p (c • g) = |c| * vecLpSumNorm p g := by
  simp_rw [vecLpSumNorm_def, Pi.smul_apply]
  have hterm : ∀ i : Fin M, (eLpNorm (c • g i) p volume).toReal =
      |c| * (eLpNorm (g i) p volume).toReal := fun i ↦ by
    rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg c)]
  simp_rw [hterm, ← Finset.mul_sum]

theorem vecLpSumNorm_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) {α : Type*} [MeasureSpace α] {M : ℕ}
    {f g : Fin M → α → ℝ} (hf : ∀ i, MemLp (f i) p volume) (hg : ∀ i, MemLp (g i) p volume) :
    vecLpSumNorm p (f + g) ≤ vecLpSumNorm p f + vecLpSumNorm p g := by
  simp_rw [vecLpSumNorm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Pi.add_apply, ← ENNReal.toReal_add (hf i).eLpNorm_ne_top (hg i).eLpNorm_ne_top]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨(hf i).eLpNorm_ne_top, (hg i).eLpNorm_ne_top⟩)
    (eLpNorm_add_le hp)

theorem component_eLpNorm_toReal_le_vecLpSumNorm (p : ℝ≥0∞) {α : Type*} [MeasureSpace α]
    {M : ℕ} (g : Fin M → α → ℝ) (i : Fin M) :
    (eLpNorm (g i) p volume).toReal ≤ vecLpSumNorm p g := by
  rw [vecLpSumNorm_def]
  exact Finset.single_le_sum (f := fun j ↦ (eLpNorm (g j) p volume).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ i)

theorem vecLInfNorm_nonneg {α : Type*} [MeasureSpace α] {M : ℕ} (g : Fin M → α → ℝ) :
    0 ≤ vecLInfNorm g := by
  rw [vecLInfNorm_def]
  exact NNReal.coe_nonneg _

@[simp, grind =]
theorem vecLInfNorm_zero {α : Type*} [MeasureSpace α] {M : ℕ} :
    vecLInfNorm (0 : Fin M → α → ℝ) = 0 := by
  simp [vecLInfNorm_def]

theorem vecLInfNorm_smul {α : Type*} [MeasureSpace α] {M : ℕ}
    (c : ℝ) (g : Fin M → α → ℝ) :
    vecLInfNorm (c • g) = |c| * vecLInfNorm g := by
  simp_rw [vecLInfNorm_def, Pi.smul_apply]
  have hterm : ∀ i : Fin M, (eLpNorm (c • g i) ∞ volume).toNNReal =
      Real.toNNReal |c| * (eLpNorm (g i) ∞ volume).toNNReal := fun i ↦ by
    rw [eLpNorm_const_smul, ENNReal.toNNReal_mul, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_eq_coe_nnreal (abs_nonneg c), ENNReal.toNNReal_coe]
    congr 1
    ext
    simp
  have hsup : (Finset.sup (Finset.univ : Finset (Fin M)) fun i : Fin M ↦
      (eLpNorm (c • g i) ∞ volume).toNNReal) =
      Real.toNNReal |c| * (Finset.sup (Finset.univ : Finset (Fin M)) fun i : Fin M ↦
        (eLpNorm (g i) ∞ volume).toNNReal) := by
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
    · rw [hterm]
      exact mul_le_mul_right (Finset.le_sup (f := fun j : Fin M ↦
        (eLpNorm (g j) ∞ volume).toNNReal) (Finset.mem_univ i)) _
    · by_cases hc : Real.toNNReal |c| = 0
      · simp [hc]
      · rw [← le_div_iff₀' (pos_iff_ne_zero.mpr hc)]
        refine Finset.sup_le fun i _ ↦ ?_
        rw [le_div_iff₀' (pos_iff_ne_zero.mpr hc), ← hterm i]
        exact Finset.le_sup (f := fun j : Fin M ↦
          (eLpNorm (c • g j) ∞ volume).toNNReal) (Finset.mem_univ i)
  rw [hsup, NNReal.coe_mul, Real.coe_toNNReal _ (abs_nonneg c)]

theorem component_eLpNorm_toReal_le_vecLInfNorm {α : Type*} [MeasureSpace α] {M : ℕ}
    (g : Fin M → α → ℝ) (i : Fin M) :
    (eLpNorm (g i) ∞ volume).toReal ≤ vecLInfNorm g := by
  rw [vecLInfNorm_def]
  have hle : (eLpNorm (g i) ∞ volume).toNNReal ≤
      Finset.sup (Finset.univ : Finset (Fin M))
        (fun j : Fin M ↦ (eLpNorm (g j) ∞ volume).toNNReal) :=
    Finset.le_sup (f := fun j : Fin M ↦ (eLpNorm (g j) ∞ volume).toNNReal) (Finset.mem_univ i)
  exact NNReal.coe_le_coe.mpr hle

theorem vecLInfNorm_le_iff {α : Type*} [MeasureSpace α] {M : ℕ}
    {g : Fin M → α → ℝ} (hg : ∀ i, MemLp (g i) ∞ volume) {C : ℝ} (hC : 0 ≤ C) :
    vecLInfNorm g ≤ C ↔ ∀ i : Fin M, eLpNorm (g i) ∞ volume ≤ ENNReal.ofReal C := by
  constructor
  · intro h i
    exact (ENNReal.le_ofReal_iff_toReal_le (hg i).eLpNorm_ne_top hC).mpr
      ((component_eLpNorm_toReal_le_vecLInfNorm g i).trans h)
  · intro h
    rw [vecLInfNorm_def, ← Real.coe_toNNReal C hC, NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal C hC]
    exact (ENNReal.le_ofReal_iff_toReal_le (hg i).eLpNorm_ne_top hC).mp (h i)

theorem vecLInfNorm_add_le {α : Type*} [MeasureSpace α] {M : ℕ}
    {f g : Fin M → α → ℝ} (hf : ∀ i, MemLp (f i) ∞ volume) (hg : ∀ i, MemLp (g i) ∞ volume) :
    vecLInfNorm (f + g) ≤ vecLInfNorm f + vecLInfNorm g := by
  have hfg : ∀ i, MemLp ((f + g) i) ∞ volume := fun i ↦ (hf i).add (hg i)
  have hnonneg : 0 ≤ vecLInfNorm f + vecLInfNorm g :=
    add_nonneg (vecLInfNorm_nonneg f) (vecLInfNorm_nonneg g)
  rw [vecLInfNorm_le_iff hfg hnonneg]
  intro i
  refine (ENNReal.le_ofReal_iff_toReal_le (hfg i).eLpNorm_ne_top hnonneg).mpr ?_
  calc (eLpNorm ((f + g) i) ∞ volume).toReal
      ≤ (eLpNorm (f i) ∞ volume).toReal + (eLpNorm (g i) ∞ volume).toReal := by
        rw [Pi.add_apply, ← ENNReal.toReal_add (hf i).eLpNorm_ne_top (hg i).eLpNorm_ne_top]
        exact ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨(hf i).eLpNorm_ne_top, (hg i).eLpNorm_ne_top⟩)
          (eLpNorm_add_le le_top)
    _ ≤ vecLInfNorm f + vecLInfNorm g :=
        add_le_add (component_eLpNorm_toReal_le_vecLInfNorm f i)
          (component_eLpNorm_toReal_le_vecLInfNorm g i)

end DomainAndNorms

/-! ### 2. Periodic Torus Differential Calculus and Integration by Parts -/

section TorusCalculus

/-- Quotient covering map from `ℝⁿ` to `PeriodicTorus L`. -/
def torusMk {n : ℕ} (L : Fin n → ℝ) (x : Fin n → ℝ) : PeriodicTorus L :=
  fun j ↦ (x j : AddCircle (L j))

/-- Definitional formula for `torusMk`. -/
theorem torusMk_def {n : ℕ} (L : Fin n → ℝ) (x : Fin n → ℝ) :
    torusMk L x = fun j ↦ (x j : AddCircle (L j)) := by rfl

@[simp, grind =]
theorem torusMk_apply {n : ℕ} (L : Fin n → ℝ) (x : Fin n → ℝ) (j : Fin n) :
    torusMk L x j = (x j : AddCircle (L j)) := by rfl

/-- Periodicity of `torusMk L` under shifting coordinate `j` by `L j`
(Section 1.1, `ems_giuntaetal.tex` line 222). -/
@[simp, grind =]
theorem torusMk_update_add_period {n : ℕ} (L : Fin n → ℝ) (x : Fin n → ℝ) (j : Fin n) :
    torusMk L (Function.update x j (x j + L j)) = torusMk L x := by
  ext k
  by_cases hk : k = j
  · subst hk
    simp [torusMk_apply]
  · simp [torusMk_apply, hk]

/-- Coordinate line passing through `x : PeriodicTorus L` in direction `h : Fin n`
parametrized by `s : ℝ`. -/
def torusCoordLine {n : ℕ} {L : Fin n → ℝ} (x : PeriodicTorus L) (h : Fin n) (s : ℝ) :
    PeriodicTorus L :=
  Function.update x h (x h + (s : AddCircle (L h)))

/-- Definitional formula for `torusCoordLine`. -/
theorem torusCoordLine_def {n : ℕ} {L : Fin n → ℝ} (x : PeriodicTorus L) (h : Fin n) (s : ℝ) :
    torusCoordLine x h s = Function.update x h (x h + (s : AddCircle (L h))) := by rfl

@[simp, grind =]
theorem torusCoordLine_zero {n : ℕ} {L : Fin n → ℝ} (x : PeriodicTorus L) (h : Fin n) :
    torusCoordLine x h 0 = x := by
  ext j
  by_cases hj : j = h
  · subst hj; simp [torusCoordLine_def]
  · simp [torusCoordLine_def, hj]

@[simp, grind =]
theorem torusCoordLine_add {n : ℕ} {L : Fin n → ℝ} (x : PeriodicTorus L) (h : Fin n)
    (s t : ℝ) :
    torusCoordLine (torusCoordLine x h s) h t = torusCoordLine x h (s + t) := by
  ext j
  by_cases hj : j = h
  · subst hj
    simp [torusCoordLine_def, add_assoc]
  · simp [torusCoordLine_def, hj]

@[simp, grind =]
theorem torusCoordLine_period {n : ℕ} {L : Fin n → ℝ} (x : PeriodicTorus L) (h : Fin n)
    (s : ℝ) :
    torusCoordLine x h (s + L h) = torusCoordLine x h s := by
  ext j
  by_cases hj : j = h
  · subst hj
    simp [torusCoordLine_def]
  · simp [torusCoordLine_def, hj]

@[fun_prop]
theorem continuous_torusCoordLine {n : ℕ} {L : Fin n → ℝ} (x : PeriodicTorus L) (h : Fin n) :
    Continuous (torusCoordLine x h) := by
  rw [continuous_pi_iff]
  intro j
  by_cases hj : j = h
  · subst hj
    have hfun : (fun s : ℝ ↦ torusCoordLine x j s j) =
        fun s : ℝ ↦ x j + (s : AddCircle (L j)) := by
      ext s; simp [torusCoordLine_def]
    rw [hfun]
    exact continuous_const.add (AddCircle.continuous_mk' (L j))
  · simpa [torusCoordLine_def, hj] using continuous_const

/-- Intrinsic partial derivative $\partial_{x_h} f(x)$ on `PeriodicTorus L`. -/
def torusPartialDeriv {n : ℕ} {L : Fin n → ℝ} (h : Fin n) (f : PeriodicTorus L → ℝ)
    (x : PeriodicTorus L) : ℝ :=
  deriv (fun s : ℝ ↦ f (torusCoordLine x h s)) 0

/-- Definitional formula for `torusPartialDeriv`. -/
theorem torusPartialDeriv_def {n : ℕ} {L : Fin n → ℝ} (h : Fin n) (f : PeriodicTorus L → ℝ)
    (x : PeriodicTorus L) :
    torusPartialDeriv h f x = deriv (fun s : ℝ ↦ f (torusCoordLine x h s)) 0 := by rfl

theorem hasDerivAt_torusCoordLine {n : ℕ} {L : Fin n → ℝ} {h : Fin n}
    {f : PeriodicTorus L → ℝ} {x : PeriodicTorus L} {s₀ : ℝ}
    (hf : DifferentiableAt ℝ (fun s : ℝ ↦ f (torusCoordLine x h s)) s₀) :
    HasDerivAt (fun s : ℝ ↦ f (torusCoordLine x h s))
      (torusPartialDeriv h f (torusCoordLine x h s₀)) s₀ := by
  have hshift : (fun s : ℝ ↦ f (torusCoordLine (torusCoordLine x h s₀) h s)) =
      fun s : ℝ ↦ f (torusCoordLine x h (s₀ + s)) := by
    ext s
    rw [torusCoordLine_add]
  have hder : torusPartialDeriv h f (torusCoordLine x h s₀) =
      deriv (fun t : ℝ ↦ f (torusCoordLine x h t)) s₀ := by
    rw [torusPartialDeriv_def, hshift]
    have h1 : HasDerivAt (fun s : ℝ ↦ s₀ + s) 1 0 :=
      HasDerivAt.const_add s₀ (hasDerivAt_id 0)
    have hcomp : HasDerivAt (fun s : ℝ ↦ f (torusCoordLine x h (s₀ + s)))
        (deriv (fun t : ℝ ↦ f (torusCoordLine x h t)) s₀) 0 := by
      have hsub : HasDerivAt (fun t : ℝ ↦ f (torusCoordLine x h t))
          (deriv (fun t : ℝ ↦ f (torusCoordLine x h t)) s₀) (s₀ + 0) := by
        rw [add_zero]; exact hf.hasDerivAt
      simpa [Function.comp_def, mul_one] using hsub.comp 0 h1
    exact hcomp.deriv
  rw [hder]
  exact hf.hasDerivAt

theorem torusPartialDeriv_const {n : ℕ} {L : Fin n → ℝ} (h : Fin n) (c : ℝ)
    (x : PeriodicTorus L) :
    torusPartialDeriv h (fun _ ↦ c) x = 0 := by
  rw [torusPartialDeriv_def, deriv_const]

theorem torusPartialDeriv_add {n : ℕ} {L : Fin n → ℝ} {h : Fin n}
    {f g : PeriodicTorus L → ℝ} {x : PeriodicTorus L}
    (hf : DifferentiableAt ℝ (fun s : ℝ ↦ f (torusCoordLine x h s)) 0)
    (hg : DifferentiableAt ℝ (fun s : ℝ ↦ g (torusCoordLine x h s)) 0) :
    torusPartialDeriv h (fun y ↦ f y + g y) x =
      torusPartialDeriv h f x + torusPartialDeriv h g x :=
  (hf.hasDerivAt.add hg.hasDerivAt).deriv

theorem torusPartialDeriv_sub {n : ℕ} {L : Fin n → ℝ} {h : Fin n}
    {f g : PeriodicTorus L → ℝ} {x : PeriodicTorus L}
    (hf : DifferentiableAt ℝ (fun s : ℝ ↦ f (torusCoordLine x h s)) 0)
    (hg : DifferentiableAt ℝ (fun s : ℝ ↦ g (torusCoordLine x h s)) 0) :
    torusPartialDeriv h (fun y ↦ f y - g y) x =
      torusPartialDeriv h f x - torusPartialDeriv h g x :=
  (hf.hasDerivAt.sub hg.hasDerivAt).deriv

theorem torusPartialDeriv_smul {n : ℕ} {L : Fin n → ℝ} {h : Fin n} (c : ℝ)
    {f : PeriodicTorus L → ℝ} {x : PeriodicTorus L} :
    torusPartialDeriv h (fun y ↦ c * f y) x = c * torusPartialDeriv h f x := by
  simp [torusPartialDeriv_def]

theorem torusPartialDeriv_mul {n : ℕ} {L : Fin n → ℝ} {h : Fin n}
    {f g : PeriodicTorus L → ℝ} {x : PeriodicTorus L}
    (hf : DifferentiableAt ℝ (fun s : ℝ ↦ f (torusCoordLine x h s)) 0)
    (hg : DifferentiableAt ℝ (fun s : ℝ ↦ g (torusCoordLine x h s)) 0) :
    torusPartialDeriv h (fun y ↦ f y * g y) x =
      torusPartialDeriv h f x * g x + f x * torusPartialDeriv h g x := by
  have hd : HasDerivAt (fun s : ℝ ↦ f (torusCoordLine x h s) * g (torusCoordLine x h s))
      (torusPartialDeriv h f x * g x + f x * torusPartialDeriv h g x) 0 := by
    convert hf.hasDerivAt.mul hg.hasDerivAt using 1
    simp [torusPartialDeriv_def, torusCoordLine_zero]
  rw [torusPartialDeriv_def, hd.deriv]

theorem torusPartialDeriv_log {n : ℕ} {L : Fin n → ℝ} {h : Fin n}
    {u : PeriodicTorus L → ℝ} {x : PeriodicTorus L} (hu_ne : u x ≠ 0)
    (hu_diff : DifferentiableAt ℝ (fun s : ℝ ↦ u (torusCoordLine x h s)) 0) :
    torusPartialDeriv h (fun y ↦ Real.log (u y)) x = torusPartialDeriv h u x / u x := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.log (u (torusCoordLine x h s)))
      (torusPartialDeriv h u x / u x) 0 := by
    have hu0 : u (torusCoordLine x h 0) ≠ 0 := by simpa using hu_ne
    simpa [torusPartialDeriv_def, torusCoordLine_zero] using hu_diff.hasDerivAt.log hu0
  rw [torusPartialDeriv_def, hd.deriv]

theorem torusPartialDeriv_exp {n : ℕ} {L : Fin n → ℝ} {h : Fin n}
    {u : PeriodicTorus L → ℝ} {x : PeriodicTorus L}
    (hu_diff : DifferentiableAt ℝ (fun s : ℝ ↦ u (torusCoordLine x h s)) 0) :
    torusPartialDeriv h (fun y ↦ Real.exp (u y)) x =
      Real.exp (u x) * torusPartialDeriv h u x := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (u (torusCoordLine x h s)))
      (Real.exp (u x) * torusPartialDeriv h u x) 0 := by
    simpa [torusPartialDeriv_def, torusCoordLine_zero] using hu_diff.hasDerivAt.exp
  rw [torusPartialDeriv_def, hd.deriv]

/-- Intrinsic gradient vector $\nabla f(x)$ on `PeriodicTorus L` valued in
`EuclideanSpace ℝ (Fin n)`. -/
def torusGrad {n : ℕ} {L : Fin n → ℝ} (f : PeriodicTorus L → ℝ) (x : PeriodicTorus L) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun h : Fin n ↦ torusPartialDeriv h f x)

/-- Definitional formula for `torusGrad`. -/
theorem torusGrad_def {n : ℕ} {L : Fin n → ℝ} (f : PeriodicTorus L → ℝ) (x : PeriodicTorus L) :
    torusGrad f x = WithLp.toLp 2 (fun h : Fin n ↦ torusPartialDeriv h f x) := by rfl

@[simp, grind =]
theorem torusGrad_apply {n : ℕ} {L : Fin n → ℝ} (f : PeriodicTorus L → ℝ) (x : PeriodicTorus L)
    (h : Fin n) :
    torusGrad f x h = torusPartialDeriv h f x := by rfl

/-- Intrinsic divergence $\nabla \cdot F(x) = \sum_{h=1}^n \partial_{x_h} F_h(x)$ on
`PeriodicTorus L`. -/
def torusDiv {n : ℕ} {L : Fin n → ℝ} (F : PeriodicTorus L → EuclideanSpace ℝ (Fin n))
    (x : PeriodicTorus L) : ℝ :=
  ∑ h : Fin n, torusPartialDeriv h (fun y ↦ F y h) x

/-- Definitional formula for `torusDiv`. -/
theorem torusDiv_def {n : ℕ} {L : Fin n → ℝ} (F : PeriodicTorus L → EuclideanSpace ℝ (Fin n))
    (x : PeriodicTorus L) :
    torusDiv F x = ∑ h : Fin n, torusPartialDeriv h (fun y ↦ F y h) x := by rfl

/-- Intrinsic Laplacian $\Delta u(x) = \sum_{h=1}^n \partial_{x_h}^2 u(x)$ on `PeriodicTorus L`. -/
def torusLaplacian {n : ℕ} {L : Fin n → ℝ} (u : PeriodicTorus L → ℝ) (x : PeriodicTorus L) : ℝ :=
  ∑ h : Fin n, torusPartialDeriv h (torusPartialDeriv h u) x

/-- Definitional formula for `torusLaplacian`. -/
theorem torusLaplacian_def {n : ℕ} {L : Fin n → ℝ} (u : PeriodicTorus L → ℝ)
    (x : PeriodicTorus L) :
    torusLaplacian u x = ∑ h : Fin n, torusPartialDeriv h (torusPartialDeriv h u) x := by rfl

@[simp, grind =]
theorem torusDiv_torusGrad {n : ℕ} {L : Fin n → ℝ} (u : PeriodicTorus L → ℝ) :
    torusDiv (torusGrad u) = torusLaplacian u := by
  ext x
  simp [torusDiv_def, torusLaplacian_def, torusGrad_apply]

/-- Continuous directional differentiability along every coordinate line ($C^1$ regularity on
`PeriodicTorus L`). -/
class IsTorusC1 {n : ℕ} {L : Fin n → ℝ} (f : PeriodicTorus L → ℝ) : Prop where
  continuous : Continuous f
  differentiable_coord : ∀ x h s, DifferentiableAt ℝ (fun r : ℝ ↦ f (torusCoordLine x h r)) s
  continuous_partial : ∀ h, Continuous (torusPartialDeriv h f)

/-- Twice continuous directional differentiability along coordinate lines ($C^2$ regularity on
`PeriodicTorus L`). -/
class IsTorusC2 {n : ℕ} {L : Fin n → ℝ} (f : PeriodicTorus L → ℝ) : Prop extends IsTorusC1 f where
  isTorusC1_partial : ∀ h, IsTorusC1 (torusPartialDeriv h f)

/-- Pointwise congruence preserves `IsTorusC1`. -/
theorem IsTorusC1.congr_eq {n : ℕ} {L : Fin n → ℝ} {f g : PeriodicTorus L → ℝ}
    (hf : IsTorusC1 f) (hfg : ∀ x, f x = g x) : IsTorusC1 g := by
  have heq : f = g := funext hfg
  subst heq
  exact hf

theorem isTorusC1_const {n : ℕ} {L : Fin n → ℝ} (c : ℝ) :
    IsTorusC1 (fun _ : PeriodicTorus L ↦ c) where
  continuous := continuous_const
  differentiable_coord := fun _ _ _ ↦ differentiableAt_const c
  continuous_partial := fun h ↦ by
    simpa [funext (torusPartialDeriv_const (L := L) h c)] using continuous_const

theorem isTorusC2_const {n : ℕ} {L : Fin n → ℝ} (c : ℝ) :
    IsTorusC2 (fun _ : PeriodicTorus L ↦ c) where
  toIsTorusC1 := isTorusC1_const c
  isTorusC1_partial := fun h ↦ by
    have heq : torusPartialDeriv h (fun _ : PeriodicTorus L ↦ c) = fun _ ↦ 0 :=
      funext (torusPartialDeriv_const h c)
    rw [heq]
    exact isTorusC1_const 0

theorem isTorusC1_add {n : ℕ} {L : Fin n → ℝ} {f g : PeriodicTorus L → ℝ}
    (hf : IsTorusC1 f) (hg : IsTorusC1 g) :
    IsTorusC1 (fun x ↦ f x + g x) where
  continuous := hf.continuous.add hg.continuous
  differentiable_coord := fun x h s ↦
    (hf.differentiable_coord x h s).add (hg.differentiable_coord x h s)
  continuous_partial := fun h ↦ by
    have heq : torusPartialDeriv h (fun x ↦ f x + g x) =
        fun x ↦ torusPartialDeriv h f x + torusPartialDeriv h g x :=
      funext fun x ↦ torusPartialDeriv_add
        (hf.differentiable_coord x h 0) (hg.differentiable_coord x h 0)
    rw [heq]
    exact (hf.continuous_partial h).add (hg.continuous_partial h)

theorem isTorusC2_add {n : ℕ} {L : Fin n → ℝ} {f g : PeriodicTorus L → ℝ}
    (hf : IsTorusC2 f) (hg : IsTorusC2 g) :
    IsTorusC2 (fun x ↦ f x + g x) where
  toIsTorusC1 := isTorusC1_add hf.toIsTorusC1 hg.toIsTorusC1
  isTorusC1_partial := fun h ↦ by
    have heq : torusPartialDeriv h (fun x ↦ f x + g x) =
        fun x ↦ torusPartialDeriv h f x + torusPartialDeriv h g x :=
      funext fun x ↦ torusPartialDeriv_add
        (hf.differentiable_coord x h 0) (hg.differentiable_coord x h 0)
    rw [heq]
    exact isTorusC1_add (hf.isTorusC1_partial h) (hg.isTorusC1_partial h)

theorem isTorusC1_smul {n : ℕ} {L : Fin n → ℝ} (c : ℝ) {f : PeriodicTorus L → ℝ}
    (hf : IsTorusC1 f) :
    IsTorusC1 (fun x ↦ c * f x) where
  continuous := continuous_const.mul hf.continuous
  differentiable_coord := fun x h s ↦ (hf.differentiable_coord x h s).const_mul c
  continuous_partial := fun h ↦ by
    have heq : torusPartialDeriv h (fun x ↦ c * f x) =
        fun x ↦ c * torusPartialDeriv h f x :=
      funext fun _ ↦ torusPartialDeriv_smul c
    rw [heq]
    exact continuous_const.mul (hf.continuous_partial h)

theorem isTorusC2_smul {n : ℕ} {L : Fin n → ℝ} (c : ℝ) {f : PeriodicTorus L → ℝ}
    (hf : IsTorusC2 f) :
    IsTorusC2 (fun x ↦ c * f x) where
  toIsTorusC1 := isTorusC1_smul c hf.toIsTorusC1
  isTorusC1_partial := fun h ↦ by
    have heq : torusPartialDeriv h (fun x ↦ c * f x) =
        fun x ↦ c * torusPartialDeriv h f x :=
      funext fun _ ↦ torusPartialDeriv_smul c
    rw [heq]
    exact isTorusC1_smul c (hf.isTorusC1_partial h)

theorem isTorusC1_mul {n : ℕ} {L : Fin n → ℝ} {f g : PeriodicTorus L → ℝ}
    (hf : IsTorusC1 f) (hg : IsTorusC1 g) :
    IsTorusC1 (fun x ↦ f x * g x) where
  continuous := hf.continuous.mul hg.continuous
  differentiable_coord := fun x h s ↦
    (hf.differentiable_coord x h s).mul (hg.differentiable_coord x h s)
  continuous_partial := fun h ↦ by
    have heq : torusPartialDeriv h (fun x ↦ f x * g x) =
        fun x ↦ torusPartialDeriv h f x * g x + f x * torusPartialDeriv h g x :=
      funext fun x ↦ torusPartialDeriv_mul
        (hf.differentiable_coord x h 0) (hg.differentiable_coord x h 0)
    rw [heq]
    exact ((hf.continuous_partial h).mul hg.continuous).add
      (hf.continuous.mul (hg.continuous_partial h))

theorem isTorusC2_mul {n : ℕ} {L : Fin n → ℝ} {f g : PeriodicTorus L → ℝ}
    (hf : IsTorusC2 f) (hg : IsTorusC2 g) :
    IsTorusC2 (fun x ↦ f x * g x) where
  toIsTorusC1 := isTorusC1_mul hf.toIsTorusC1 hg.toIsTorusC1
  isTorusC1_partial := fun h ↦ by
    have heq : torusPartialDeriv h (fun x ↦ f x * g x) =
        fun x ↦ torusPartialDeriv h f x * g x + f x * torusPartialDeriv h g x :=
      funext fun x ↦ torusPartialDeriv_mul
        (hf.differentiable_coord x h 0) (hg.differentiable_coord x h 0)
    rw [heq]
    exact isTorusC1_add (isTorusC1_mul (hf.isTorusC1_partial h) hg.toIsTorusC1)
      (isTorusC1_mul hf.toIsTorusC1 (hg.isTorusC1_partial h))

theorem isTorusC1_finsetSum {n : ℕ} {L : Fin n → ℝ} {ι : Type*} (s : Finset ι)
    {f : ι → PeriodicTorus L → ℝ} (hf : ∀ i ∈ s, IsTorusC1 (f i)) :
    IsTorusC1 (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTorusC1_const (L := L) 0
  | @insert a s ha ih =>
    have hf_insert : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      rw [Finset.sum_insert ha]
    rw [hf_insert]
    exact isTorusC1_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem isTorusC2_finsetSum {n : ℕ} {L : Fin n → ℝ} {ι : Type*} (s : Finset ι)
    {f : ι → PeriodicTorus L → ℝ} (hf : ∀ i ∈ s, IsTorusC2 (f i)) :
    IsTorusC2 (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTorusC2_const (L := L) 0
  | @insert a s ha ih =>
    have hf_insert : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      rw [Finset.sum_insert ha]
    rw [hf_insert]
    exact isTorusC2_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem isTorusC1_div {n : ℕ} {L : Fin n → ℝ} {f g : PeriodicTorus L → ℝ}
    (hf : IsTorusC1 f) (hg : IsTorusC1 g) (hg_ne : ∀ x, g x ≠ 0) :
    IsTorusC1 (fun x ↦ f x / g x) where
  continuous := hf.continuous.div hg.continuous hg_ne
  differentiable_coord := fun x h s ↦
    (hf.differentiable_coord x h s).div (hg.differentiable_coord x h s)
      (hg_ne (torusCoordLine x h s))
  continuous_partial := fun h ↦ by
    have heq : torusPartialDeriv h (fun x ↦ f x / g x) =
        fun x ↦ (torusPartialDeriv h f x * g x - f x * torusPartialDeriv h g x) / (g x) ^ 2 := by
      ext x
      have hd : HasDerivAt (fun s : ℝ ↦ f (torusCoordLine x h s) / g (torusCoordLine x h s))
          ((torusPartialDeriv h f x * g x - f x * torusPartialDeriv h g x) / (g x) ^ 2) 0 := by
        convert (hf.differentiable_coord x h 0).hasDerivAt.div
          (hg.differentiable_coord x h 0).hasDerivAt (by simpa using hg_ne x) using 1
        simp [torusPartialDeriv_def, torusCoordLine_zero]
      rw [torusPartialDeriv_def, hd.deriv]
    rw [heq]
    refine (((hf.continuous_partial h).mul hg.continuous).sub
      (hf.continuous.mul (hg.continuous_partial h))).div
      (hg.continuous.pow 2) (fun x ↦ pow_ne_zero 2 (hg_ne x))

theorem isTorusC1_log {n : ℕ} {L : Fin n → ℝ} {u : PeriodicTorus L → ℝ}
    (hu : IsTorusC1 u) (hu_pos : ∀ x, 0 < u x) :
    IsTorusC1 (fun x ↦ Real.log (u x)) where
  continuous := hu.continuous.log (fun x ↦ (hu_pos x).ne')
  differentiable_coord := fun x h s ↦
    (hu.differentiable_coord x h s).log (hu_pos (torusCoordLine x h s)).ne'
  continuous_partial := fun h ↦ by
    have heq : torusPartialDeriv h (fun x ↦ Real.log (u x)) =
        fun x ↦ torusPartialDeriv h u x / u x :=
      funext fun x ↦ torusPartialDeriv_log (hu_pos x).ne' (hu.differentiable_coord x h 0)
    rw [heq]
    exact (hu.continuous_partial h).div hu.continuous (fun x ↦ (hu_pos x).ne')

theorem isTorusC2_log {n : ℕ} {L : Fin n → ℝ} {u : PeriodicTorus L → ℝ}
    (hu : IsTorusC2 u) (hu_pos : ∀ x, 0 < u x) :
    IsTorusC2 (fun x ↦ Real.log (u x)) where
  toIsTorusC1 := isTorusC1_log hu.toIsTorusC1 hu_pos
  isTorusC1_partial := fun h ↦ by
    have heq : torusPartialDeriv h (fun x ↦ Real.log (u x)) =
        fun x ↦ torusPartialDeriv h u x / u x :=
      funext fun x ↦ torusPartialDeriv_log (hu_pos x).ne' (hu.differentiable_coord x h 0)
    rw [heq]
    exact isTorusC1_div (hu.isTorusC1_partial h) hu.toIsTorusC1 (fun x ↦ (hu_pos x).ne')

theorem isTorusC1_exp {n : ℕ} {L : Fin n → ℝ} {u : PeriodicTorus L → ℝ} (hu : IsTorusC1 u) :
    IsTorusC1 (fun x ↦ Real.exp (u x)) where
  continuous := Real.continuous_exp.comp hu.continuous
  differentiable_coord := fun x h s ↦ (hu.differentiable_coord x h s).exp
  continuous_partial := fun h ↦ by
    have heq : torusPartialDeriv h (fun x ↦ Real.exp (u x)) =
        fun x ↦ Real.exp (u x) * torusPartialDeriv h u x :=
      funext fun x ↦ torusPartialDeriv_exp (hu.differentiable_coord x h 0)
    rw [heq]
    exact (Real.continuous_exp.comp hu.continuous).mul (hu.continuous_partial h)

theorem hasDerivAt_fourier_coe {T : ℝ} (k : ℤ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (fourier (T := T) k (r : AddCircle T) : ℂ))
      ((2 * π * Complex.I * k / T) *
        (fourier (T := T) k (s : AddCircle T) : ℂ)) s := by
  have heq : (fun r : ℝ ↦ (fourier (T := T) k (r : AddCircle T) : ℂ)) =
      fun r : ℝ ↦ Complex.exp ((2 * π * Complex.I * k / T) * (r : ℂ)) := by
    ext r
    rw [fourier_coe_apply]
    congr 1
    ring
  rw [heq]
  have harg : HasDerivAt (fun r : ℝ ↦ (2 * π * Complex.I * k / T) * (r : ℂ))
      (2 * π * Complex.I * k / T) s := by
    simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul
      (2 * π * Complex.I * k / T)
  have hcexp := harg.cexp
  refine hcexp.congr_deriv ?_
  rw [fourier_coe_apply]
  have hexp : Complex.exp ((2 * π * Complex.I * k / T) * (s : ℂ)) =
      Complex.exp (2 * π * Complex.I * k * s / T) := by
    congr 1; ring
  rw [hexp, mul_comm]

/-- Directional derivative of a product of `AddCircle` Fourier characters along
coordinate line `h`. -/
theorem hasDerivAt_fourier_prod_coord {n : ℕ} {L : Fin n → ℝ}
    (q : Fin n → ℤ) (x : PeriodicTorus L) (h : Fin n) (s : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦
        ∏ j : Fin n, (fourier (T := L j) (q j) (torusCoordLine x h r j) : ℂ))
      ((2 * π * Complex.I * (q h : ℂ) / (L h : ℂ)) *
        ∏ j : Fin n, (fourier (T := L j) (q j) (torusCoordLine x h s j) : ℂ)) s := by
  let F : PeriodicTorus L → ℂ := fun y ↦ ∏ j : Fin n, (fourier (T := L j) (q j) (y j) : ℂ)
  have hfactor : ∀ r : ℝ, F (torusCoordLine x h r) =
      (∏ j ∈ Finset.univ.erase h, (fourier (T := L j) (q j) (x j) : ℂ)) *
        (fourier (T := L h) (q h) (x h + (r : AddCircle (L h))) : ℂ) := by
    intro r
    dsimp [F]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjh : j ≠ h := (Finset.mem_erase.mp hj).1
      simp [torusCoordLine_def, hjh]
    · simp [torusCoordLine_def]
  obtain ⟨r₀, hr₀⟩ := QuotientAddGroup.mk_surjective (x h)
  have hshift : (fun r : ℝ ↦
      (fourier (T := L h) (q h) (x h + (r : AddCircle (L h))) : ℂ)) =
      fun r : ℝ ↦ (fourier (T := L h) (q h) ((r₀ + r : ℝ) : AddCircle (L h)) : ℂ) := by
    ext r; rw [← hr₀, AddCircle.coe_add]
  have hadd : HasDerivAt (fun r : ℝ ↦ r₀ + r) 1 s :=
    HasDerivAt.const_add r₀ (hasDerivAt_id s)
  have hd_circle : HasDerivAt (fun r : ℝ ↦
      (fourier (T := L h) (q h) (x h + (r : AddCircle (L h))) : ℂ))
      ((2 * π * Complex.I * (q h : ℂ) / (L h : ℂ)) *
        (fourier (T := L h) (q h) (x h + (s : AddCircle (L h))) : ℂ)) s := by
    rw [hshift]
    have hcexp : (fun r : ℝ ↦
        (fourier (T := L h) (q h) ((r₀ + r : ℝ) : AddCircle (L h)) : ℂ)) =
        fun r : ℝ ↦ Complex.exp ((2 * π * Complex.I * (q h : ℂ) / (L h : ℂ)) * (r₀ + r)) := by
      ext r
      rw [fourier_coe_apply, Complex.ofReal_add]
      congr 1; ring
    rw [hcexp]
    have harg : HasDerivAt
        (fun r : ℝ ↦ (2 * π * Complex.I * (q h : ℂ) / (L h : ℂ)) * (r₀ + r))
        (2 * π * Complex.I * (q h : ℂ) / (L h : ℂ)) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ ((r₀ + r : ℝ) : ℂ)) (1 : ℂ) s := by
        simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hadd
      have h2 : HasDerivAt (fun r : ℝ ↦ (r₀ : ℂ) + (r : ℂ)) (1 : ℂ) s := by
        simpa [Complex.ofReal_add] using h1
      simpa [mul_one] using h2.const_mul (2 * π * Complex.I * (q h : ℂ) / (L h : ℂ))
    have hd := harg.cexp
    refine hd.congr_deriv ?_
    rw [← hr₀, ← AddCircle.coe_add, fourier_coe_apply, Complex.ofReal_add]
    have hexp : Complex.exp ((2 * π * Complex.I * (q h : ℂ) / (L h : ℂ)) * (r₀ + s)) =
        Complex.exp (2 * π * Complex.I * (q h : ℂ) * ((r₀ : ℂ) + (s : ℂ)) / (L h : ℂ)) := by
      congr 1; ring
    rw [hexp, mul_comm]
  refine (hd_circle.const_mul _).congr_of_eventuallyEq (Eventually.of_forall hfactor)
    |>.congr_deriv ?_
  have hs_eq : (∏ j : Fin n, (fourier (T := L j) (q j) (torusCoordLine x h s j) : ℂ)) =
      (∏ j ∈ Finset.univ.erase h, (fourier (T := L j) (q j) (x j) : ℂ)) *
        (fourier (T := L h) (q h) (x h + (s : AddCircle (L h))) : ℂ) := hfactor s
  rw [hs_eq]
  ring

private lemma isTorusC1_fourier_re {n : ℕ} {L : Fin n → ℝ}
    (q : Fin n → ℤ) :
    IsTorusC1 (fun x : PeriodicTorus L ↦
      (∏ j : Fin n, (fourier (T := L j) (q j) (x j) : ℂ)).re) := by
  let F : PeriodicTorus L → ℂ := fun x ↦ ∏ j : Fin n, (fourier (T := L j) (q j) (x j) : ℂ)
  have hF_cont : Continuous F :=
    continuous_finsetProd Finset.univ fun j _ ↦
      (fourier (T := L j) (q j)).continuous.comp (continuous_apply j)
  have hcoord : ∀ (x : PeriodicTorus L) (h : Fin n) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ (F (torusCoordLine x h r)).re)
        (((2 * π * Complex.I * (q h : ℂ) / (L h : ℂ)) * F (torusCoordLine x h s)).re) s :=
    fun x h s ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_fourier_prod_coord q x h s)
  refine ⟨Complex.continuous_re.comp hF_cont, fun x h s ↦ (hcoord x h s).differentiableAt,
    fun h ↦ ?_⟩
  have hpart : torusPartialDeriv h (fun x ↦ (F x).re) =
      fun x ↦ (((2 * π * Complex.I * (q h : ℂ) / (L h : ℂ)) * F x).re) := by
    ext x
    rw [torusPartialDeriv_def, (hcoord x h 0).deriv, torusCoordLine_zero]
  rw [hpart]
  exact Complex.continuous_re.comp (continuous_const.mul hF_cont)

/-- Smooth trigonometric cosine modes on `PeriodicTorus L` are $C^2$. -/
theorem isTorusC2_fourier_re {n : ℕ} {L : Fin n → ℝ} (q : Fin n → ℤ) :
    IsTorusC2 (fun x : PeriodicTorus L ↦
      (∏ j : Fin n, (fourier (T := L j) (q j) (x j) : ℂ)).re) := by
  let F : PeriodicTorus L → ℂ := fun x ↦ ∏ j : Fin n, (fourier (T := L j) (q j) (x j) : ℂ)
  have hc1 := isTorusC1_fourier_re (L := L) q
  refine ⟨fun h ↦ ?_⟩
  have hF_cont : Continuous F :=
    continuous_finsetProd Finset.univ fun j _ ↦
      (fourier (T := L j) (q j)).continuous.comp (continuous_apply j)
  have hc1_im : IsTorusC1 (fun x : PeriodicTorus L ↦ (F x).im) := by
    have hcoord_im : ∀ (x : PeriodicTorus L) (k : Fin n) (s : ℝ),
        HasDerivAt (fun r : ℝ ↦ (F (torusCoordLine x k r)).im)
          (((2 * π * Complex.I * (q k : ℂ) / (L k : ℂ)) * F (torusCoordLine x k s)).im) s :=
      fun x k s ↦
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_fourier_prod_coord q x k s)
    refine IsTorusC1.mk (Complex.continuous_im.comp hF_cont)
      (fun x k s ↦ (hcoord_im x k s).differentiableAt) fun k ↦ ?_
    have hpart : torusPartialDeriv k (fun x ↦ (F x).im) =
        fun x ↦ (((2 * π * Complex.I * (q k : ℂ) / (L k : ℂ)) * F x).im) := by
      ext x
      rw [torusPartialDeriv_def, (hcoord_im x k 0).deriv, torusCoordLine_zero]
    rw [hpart]
    exact Complex.continuous_im.comp (continuous_const.mul hF_cont)
  have hpart : torusPartialDeriv h (fun x ↦ (F x).re) =
      fun x ↦ -(2 * π * (q h : ℝ) / L h) * (F x).im := by
    ext x
    have hd_re := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_fourier_prod_coord q x h 0)).deriv
    rw [torusPartialDeriv_def]
    change deriv (Complex.reCLM ∘
      fun r : ℝ ↦ ∏ j : Fin n, (fourier (T := L j) (q j) (torusCoordLine x h r j) : ℂ)) 0 = _
    rw [hd_re]
    simp only [Complex.reCLM_apply, torusCoordLine_zero]
    have hc : (2 * π * Complex.I * (q h : ℂ) / (L h : ℂ)) =
        ((2 * π * (q h : ℝ) / L h : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    change ((2 * π * Complex.I * (q h : ℂ) / (L h : ℂ)) * F x).re = _
    rw [hc, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_mul_re]
    ring
  exact (isTorusC1_smul (-(2 * π * (q h : ℝ) / L h)) hc1_im).congr_eq
    (fun x ↦ (congrFun hpart x).symm)

/-- **Periodic Fundamental Theorem of Calculus on `PeriodicTorus L`**: for any $C^1$
periodic function `f : PeriodicTorus L → ℝ`, the integral of every partial derivative vanishes
(Section 3, `ems_giuntaetal.tex` line 407). -/
theorem integral_torusPartialDeriv_eq_zero {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {h : Fin n} {f : PeriodicTorus L → ℝ} (hf : IsTorusC1 f) :
    ∫ x : PeriodicTorus L, torusPartialDeriv h f x = 0 := by
  have hf_int : Integrable (torusPartialDeriv h f) volume :=
    (hf.continuous_partial h).integrable_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel h.pos).symm⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun j : Fin (m + 1) ↦ AddCircle (L j)) h
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun j : Fin (m + 1) ↦ AddCircle (L j)) h
  rw [← hmp.symm.integral_comp']
  have hpi : Integrable (fun z : AddCircle (L h) × (∀ j : Fin m, AddCircle (L (h.succAbove j))) ↦
      torusPartialDeriv h f (e.symm z)) (volume.prod volume) :=
    (hmp.symm.integrable_comp hf_int.aestronglyMeasurable).mpr hf_int
  change ∫ z : AddCircle (L h) × (∀ j : Fin m, AddCircle (L (h.succAbove j))),
      torusPartialDeriv h f (e.symm z) ∂(volume.prod volume) = 0
  rw [integral_prod_symm _ hpi]
  have hzero_slice : ∀ y : (∀ j : Fin m, AddCircle (L (h.succAbove j))),
      (∫ t : AddCircle (L h), torusPartialDeriv h f (e.symm (t, y))) = 0 := by
    intro y
    let x₀ : PeriodicTorus L := e.symm (0, y)
    have hslice_eq : ∀ t : AddCircle (L h), e.symm (t, y) = Function.update x₀ h t := by
      intro t
      ext j
      by_cases hj : j = h
      · subst hj; simp [e]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [e, x₀]
    simp_rw [hslice_eq]
    rw [← AddCircle.intervalIntegral_preimage (L h) 0]
    have hcoord_eq : ∀ s : ℝ,
        Function.update x₀ h (s : AddCircle (L h)) = torusCoordLine x₀ h s := by
      intro s
      ext j
      by_cases hj : j = h
      · subst hj
        have hx₀ : x₀ j = 0 := by simp [x₀, e]
        simp [torusCoordLine_def, hx₀]
      · simp [torusCoordLine_def, hj]
    simp_rw [hcoord_eq]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) (0 + L h),
        HasDerivAt (fun r : ℝ ↦ f (torusCoordLine x₀ h r))
          (torusPartialDeriv h f (torusCoordLine x₀ h s)) s := fun s _ ↦
      hasDerivAt_torusCoordLine (hf.differentiable_coord x₀ h s)
    have hint_line : IntervalIntegrable
        (fun s : ℝ ↦ torusPartialDeriv h f (torusCoordLine x₀ h s)) volume 0 (0 + L h) :=
      ((hf.continuous_partial h).comp
        (continuous_torusCoordLine x₀ h)).intervalIntegrable 0 _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_line]
    simp only [zero_add, torusCoordLine_zero]
    rw [← zero_add (L h), torusCoordLine_period]
    simp
  simp_rw [hzero_slice]
  simp

/-- The integral of the divergence of any $C^1$ vector field on `PeriodicTorus L` is zero. -/
theorem integral_torusDiv_eq_zero {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {F : PeriodicTorus L → EuclideanSpace ℝ (Fin n)}
    (hF : ∀ h, IsTorusC1 (fun x ↦ F x h)) :
    ∫ x : PeriodicTorus L, torusDiv F x = 0 := by
  simp_rw [torusDiv_def]
  rw [integral_finsetSum _ fun h _ ↦
    ((hF h).continuous_partial h).integrable_of_hasCompactSupport (.of_compactSpace _)]
  exact Finset.sum_eq_zero fun h _ ↦ integral_torusPartialDeriv_eq_zero (hF h)

/-- **Periodic integration by parts** (Section 3, `ems_giuntaetal.tex` line 393):
$\int_{\mathbb{T}} \nabla \cdot (u \nabla f)\,f\,dx = -\int_{\mathbb{T}} u|\nabla f|^2\,dx$. -/
theorem integral_torusDiv_smul_torusGrad_mul {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {u f : PeriodicTorus L → ℝ} (hu : IsTorusC1 u) (hf : IsTorusC2 f) :
    ∫ x : PeriodicTorus L, torusDiv (fun y ↦ u y • torusGrad f y) x * f x =
      -∫ x : PeriodicTorus L, u x * ‖torusGrad f x‖ ^ 2 := by
  let w : PeriodicTorus L → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ (u y * f y) • torusGrad f y
  have hw_c1 : ∀ h, IsTorusC1 (fun x ↦ w x h) := fun h ↦ by
    have heq : (fun x ↦ w x h) = fun x ↦ (u x * f x) * torusPartialDeriv h f x := by
      ext x; simp [w, torusGrad_apply, smul_eq_mul]
    rw [heq]
    exact isTorusC1_mul (isTorusC1_mul hu hf.toIsTorusC1) (hf.isTorusC1_partial h)
  have hid : ∀ x : PeriodicTorus L,
      torusDiv (fun y ↦ u y • torusGrad f y) x * f x =
        torusDiv w x - u x * ‖torusGrad f x‖ ^ 2 := by
    intro x
    rw [torusDiv_def, torusDiv_def, Finset.sum_mul, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    let g₁ : PeriodicTorus L → ℝ := fun y ↦ u y * torusPartialDeriv h f y
    have hd_u : DifferentiableAt ℝ (fun s : ℝ ↦ g₁ (torusCoordLine x h s)) 0 :=
      (hu.differentiable_coord x h 0).mul
        ((hf.isTorusC1_partial h).differentiable_coord x h 0)
    have hd_w : torusPartialDeriv h (fun y ↦ w y h) x =
        torusPartialDeriv h (fun y ↦ g₁ y * f y) x := by
      congr 1; ext y; simp [w, g₁, torusGrad_apply]; ring
    have hd_prod := torusPartialDeriv_mul hd_u (hf.differentiable_coord x h 0)
    have heq1 : (fun y ↦ (u y • torusGrad f y) h) = g₁ := by
      ext y; simp [g₁, torusGrad_apply]
    rw [hd_w, hd_prod, heq1]
    simp [g₁, torusGrad_apply]
    ring
  have h1 : Integrable (torusDiv w) volume := by
    rw [show torusDiv w = fun x ↦ ∑ h : Fin n, torusPartialDeriv h (fun y ↦ w y h) x from
      funext (torusDiv_def w)]
    exact integrable_finsetSum _ fun h _ ↦
      ((hw_c1 h).continuous_partial h).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h2 : Integrable (fun x : PeriodicTorus L ↦ u x * ‖torusGrad f x‖ ^ 2) volume := by
    have hcont : Continuous (fun x : PeriodicTorus L ↦ u x * ‖torusGrad f x‖ ^ 2) := by
      have heq : (fun x : PeriodicTorus L ↦ u x * ‖torusGrad f x‖ ^ 2) =
          fun x ↦ u x * ∑ h : Fin n, (torusPartialDeriv h f x) ^ 2 := by
        ext x; rw [EuclideanSpace.real_norm_sq_eq]; simp [torusGrad_apply]
      rw [heq]
      exact hu.continuous.mul (continuous_finsetSum Finset.univ fun h _ ↦
        (hf.continuous_partial h).pow 2)
    exact hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [hid]
  rw [integral_sub h1 h2, integral_torusDiv_eq_zero hw_c1, zero_sub]

end TorusCalculus

/-! ### 3. Torus Convolution, Kernel Assumptions, and Concrete Kernels -/

section TorusConvolution

/-- Spatial convolution `(K * u)(x) = ∫_𝕋 K(y) u(x - y) dy` on `PeriodicTorus L`. -/
def torusConv {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (K u : PeriodicTorus L → ℝ) : PeriodicTorus L → ℝ :=
  MeasureTheory.convolution K u (ContinuousLinearMap.mul ℝ ℝ) volume

/-- Definitional formula for `torusConv`. -/
theorem torusConv_def {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (K u : PeriodicTorus L → ℝ) :
    torusConv K u = MeasureTheory.convolution K u (ContinuousLinearMap.mul ℝ ℝ) volume := by rfl

/-- Pointwise evaluation formula for `torusConv`. -/
@[simp, grind =]
theorem torusConv_apply {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (K u : PeriodicTorus L → ℝ) (x : PeriodicTorus L) :
    torusConv K u x = ∫ y : PeriodicTorus L, K y * u (x - y) := by rfl

/-- Admissibility conditions on a spatial averaging kernel $K : \mathbb{T} \to \mathbb{R}$:
integrability, reflection symmetry $K(-x) = K(x)$, nonnegativity $K(x) \ge 0$, and unit
normalization $\int_{\mathbb{T}} K = 1$ (Section 1, lines 183 and Section 1.1). -/
def IsAdmissibleKernel {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (K : PeriodicTorus L → ℝ) : Prop :=
  MeasureTheory.Integrable K volume ∧ (∀ x, K (-x) = K x) ∧ (∀ x, 0 ≤ K x) ∧ ∫ x, K x = 1

/-- Definitional formula for `IsAdmissibleKernel`. -/
theorem isAdmissibleKernel_def {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (K : PeriodicTorus L → ℝ) :
    IsAdmissibleKernel K =
      (MeasureTheory.Integrable K volume ∧ (∀ x, K (-x) = K x) ∧
        (∀ x, 0 ≤ K x) ∧ ∫ x, K x = 1) := by rfl

@[simp, grind =]
theorem isAdmissibleKernel_iff {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (K : PeriodicTorus L → ℝ) :
    IsAdmissibleKernel K ↔
      MeasureTheory.Integrable K volume ∧ (∀ x, K (-x) = K x) ∧
        (∀ x, 0 ≤ K x) ∧ ∫ x, K x = 1 := Iff.rfl

/-- Volume measure on `PeriodicTorus L` is reflection-invariant (`IsNegInvariant`). -/
scoped instance instIsNegInvariantVolumePeriodicTorus {n : ℕ} {L : Fin n → ℝ}
    [∀ j, Fact (0 < L j)] :
    (volume : Measure (PeriodicTorus L)).IsNegInvariant :=
  Measure.isNegInvariant_of_isAddHaarMeasure_of_isFiniteMeasure _

theorem torusConv_eq_swap {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (K u : PeriodicTorus L → ℝ) (x : PeriodicTorus L) :
    torusConv K u x = ∫ y : PeriodicTorus L, K (x - y) * u y := by
  rw [torusConv_def, MeasureTheory.convolution_eq_swap]
  rfl

private lemma convolutionExistsAt_of_integrable_continuous {n : ℕ} {L : Fin n → ℝ}
    [∀ j, Fact (0 < L j)] {K u : PeriodicTorus L → ℝ}
    (hK : Integrable K volume) (hu : Continuous u) (x : PeriodicTorus L) :
    ConvolutionExistsAt K u x (ContinuousLinearMap.mul ℝ ℝ) volume := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  have hm : AEStronglyMeasurable (fun y : PeriodicTorus L ↦ K y * u (x - y)) volume :=
    hK.aestronglyMeasurable.mul
      (hu.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving)
  refine (hK.norm.mul_const M).mono' hm (Eventually.of_forall fun y ↦ ?_)
  change ‖K y * u (x - y)‖ ≤ ‖K y‖ * M
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hM (x - y) (Set.mem_univ _)) (abs_nonneg _)

theorem torusConv_add_right {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {K : PeriodicTorus L → ℝ} (hK : Integrable K volume)
    {u v : PeriodicTorus L → ℝ} (hu : Continuous u) (hv : Continuous v) :
    torusConv K (fun x ↦ u x + v x) = fun x ↦ torusConv K u x + torusConv K v x := by
  ext x
  exact (convolutionExistsAt_of_integrable_continuous hK hu x).distrib_add
    (convolutionExistsAt_of_integrable_continuous hK hv x)

theorem torusConv_smul_right {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (K u : PeriodicTorus L → ℝ) (c : ℝ) :
    torusConv K (fun x ↦ c * u x) = fun x ↦ c * torusConv K u x := by
  ext x
  simp_rw [torusConv_apply, ← mul_assoc, mul_comm (K _) c, mul_assoc, integral_const_mul]

/-- Self-adjointness of symmetric-kernel convolution (line 382):
$\int_{\mathbb{T}} g (K \ast h)\,dx = \int_{\mathbb{T}} h (K \ast g)\,dx$ when $K(-x) = K(x)$. -/
theorem integral_mul_torusConv_eq_of_even {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {K : PeriodicTorus L → ℝ} (hK : Integrable K volume) (hKeven : ∀ x, K (-x) = K x)
    {g h : PeriodicTorus L → ℝ} (hg : Continuous g) (hh : Continuous h) :
    ∫ x : PeriodicTorus L, g x * torusConv K h x =
      ∫ x : PeriodicTorus L, h x * torusConv K g x := by
  obtain ⟨Mg, hMg⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨Mh, hMh⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
  have hMg_nn : 0 ≤ Mg := (norm_nonneg (g 0)).trans (hMg 0 (Set.mem_univ _))
  have hMh_nn : 0 ≤ Mh := (norm_nonneg (h 0)).trans (hMh 0 (Set.mem_univ _))
  have hprod : Integrable (fun p : PeriodicTorus L × PeriodicTorus L ↦
      g p.1 * (K p.2 * h (p.1 - p.2))) (volume.prod volume) := by
    have hm : AEStronglyMeasurable
        (fun p : PeriodicTorus L × PeriodicTorus L ↦ g p.1 * (K p.2 * h (p.1 - p.2)))
        (volume.prod volume) := by
      refine (hg.comp continuous_fst).aestronglyMeasurable.mul ?_
      refine hK.aestronglyMeasurable.comp_snd.mul ?_
      exact hh.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    have hbound : Integrable (fun p : PeriodicTorus L × PeriodicTorus L ↦
        (Mg * Mh) * ‖K p.2‖) (volume.prod volume) :=
      ((integrable_const (Mg * Mh)).mul_prod hK.norm).congr (Eventually.of_forall fun p ↦ by ring)
    refine hbound.mono' hm (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hg1 : |g p.1| ≤ Mg := hMg p.1 (Set.mem_univ _)
    have hh1 : |h (p.1 - p.2)| ≤ Mh := hMh (p.1 - p.2) (Set.mem_univ _)
    calc |g p.1| * (|K p.2| * |h (p.1 - p.2)|)
        ≤ Mg * (|K p.2| * Mh) :=
          mul_le_mul hg1 (mul_le_mul_of_nonneg_left hh1 (abs_nonneg _))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hMg_nn
      _ = (Mg * Mh) * ‖K p.2‖ := by rw [Real.norm_eq_abs]; ring
  have hprod_swap : Integrable (fun p : PeriodicTorus L × PeriodicTorus L ↦
      h p.1 * (K p.2 * g (p.1 - p.2))) (volume.prod volume) := by
    have hm : AEStronglyMeasurable
        (fun p : PeriodicTorus L × PeriodicTorus L ↦ h p.1 * (K p.2 * g (p.1 - p.2)))
        (volume.prod volume) := by
      refine (hh.comp continuous_fst).aestronglyMeasurable.mul ?_
      refine hK.aestronglyMeasurable.comp_snd.mul ?_
      exact hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    have hbound : Integrable (fun p : PeriodicTorus L × PeriodicTorus L ↦
        (Mh * Mg) * ‖K p.2‖) (volume.prod volume) :=
      ((integrable_const (Mh * Mg)).mul_prod hK.norm).congr (Eventually.of_forall fun p ↦ by ring)
    refine hbound.mono' hm (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hh1 : |h p.1| ≤ Mh := hMh p.1 (Set.mem_univ _)
    have hg1 : |g (p.1 - p.2)| ≤ Mg := hMg (p.1 - p.2) (Set.mem_univ _)
    calc |h p.1| * (|K p.2| * |g (p.1 - p.2)|)
        ≤ Mh * (|K p.2| * Mg) :=
          mul_le_mul hh1 (mul_le_mul_of_nonneg_left hg1 (abs_nonneg _))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hMh_nn
      _ = (Mh * Mg) * ‖K p.2‖ := by rw [Real.norm_eq_abs]; ring
  have h1 : ∫ x : PeriodicTorus L, g x * torusConv K h x =
      ∫ y : PeriodicTorus L, ∫ x : PeriodicTorus L, g x * (K y * h (x - y)) := by
    calc ∫ x : PeriodicTorus L, g x * torusConv K h x
        = ∫ x : PeriodicTorus L, ∫ y : PeriodicTorus L, g x * (K y * h (x - y)) := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          change g x * torusConv K h x = _
          rw [torusConv_apply, ← integral_const_mul]
      _ = ∫ p : PeriodicTorus L × PeriodicTorus L, g p.1 * (K p.2 * h (p.1 - p.2)) :=
          (integral_prod _ hprod).symm
      _ = ∫ y : PeriodicTorus L, ∫ x : PeriodicTorus L, g x * (K y * h (x - y)) :=
          integral_prod_symm _ hprod
  have h2 : ∫ z : PeriodicTorus L, h z * torusConv K g z =
      ∫ y : PeriodicTorus L, ∫ z : PeriodicTorus L, h z * (K y * g (z - y)) := by
    calc ∫ z : PeriodicTorus L, h z * torusConv K g z
        = ∫ z : PeriodicTorus L, ∫ y : PeriodicTorus L, h z * (K y * g (z - y)) := by
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          change h z * torusConv K g z = _
          rw [torusConv_apply, ← integral_const_mul]
      _ = ∫ p : PeriodicTorus L × PeriodicTorus L, h p.1 * (K p.2 * g (p.1 - p.2)) :=
          (integral_prod _ hprod_swap).symm
      _ = ∫ y : PeriodicTorus L, ∫ z : PeriodicTorus L, h z * (K y * g (z - y)) :=
          integral_prod_symm _ hprod_swap
  rw [h1, h2, ← integral_neg_eq_self (fun y : PeriodicTorus L ↦
    ∫ z : PeriodicTorus L, h z * (K y * g (z - y))) volume]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← integral_add_right_eq_self (fun z : PeriodicTorus L ↦ g z * (K y * h (z - y))) y]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [add_sub_cancel_right, hKeven, sub_neg_eq_add]
  ring

private lemma hasDerivAt_torusConv_coord {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {K u : PeriodicTorus L → ℝ} (hK : Integrable K volume) (hu : IsTorusC1 u)
    (x : PeriodicTorus L) (h : Fin n) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ torusConv K u (torusCoordLine x h s))
      (torusConv K (torusPartialDeriv h u) (torusCoordLine x h s₀)) s₀ := by
  obtain ⟨M, hM⟩ :=
    isCompact_univ.exists_bound_of_continuousOn (hu.continuous_partial h).continuousOn
  let F : ℝ → PeriodicTorus L → ℝ := fun s y ↦ K y * u (torusCoordLine x h s - y)
  let F' : ℝ → PeriodicTorus L → ℝ :=
    fun s y ↦ K y * torusPartialDeriv h u (torusCoordLine x h s - y)
  have hsub_line : ∀ (s : ℝ) (y : PeriodicTorus L),
      torusCoordLine x h s - y = torusCoordLine (x - y) h s := fun s y ↦ by
    ext j
    by_cases hj : j = h
    · subst hj; simp [torusCoordLine_def]; abel
    · simp [torusCoordLine_def, hj]
  have hF_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) volume := fun s ↦
    hK.aestronglyMeasurable.mul
      (hu.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hF_int : Integrable (F s₀) volume := by
    obtain ⟨Mu, hMu⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuous.continuousOn
    refine (hK.norm.mul_const Mu).mono' (hF_meas s₀) (Eventually.of_forall fun y ↦ ?_)
    change ‖K y * u (torusCoordLine x h s₀ - y)‖ ≤ ‖K y‖ * Mu
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hMu _ (Set.mem_univ _)) (abs_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' s₀) volume :=
    hK.aestronglyMeasurable.mul
      ((hu.continuous_partial h).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have h_bound : ∀ᵐ y : PeriodicTorus L ∂volume,
      ∀ s ∈ (Set.univ : Set ℝ), ‖F' s y‖ ≤ ‖K y‖ * M :=
    Eventually.of_forall fun y s _ ↦ by
      dsimp [F']
      change ‖K y * torusPartialDeriv h u (torusCoordLine x h s - y)‖ ≤ ‖K y‖ * M
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM _ (Set.mem_univ _)) (abs_nonneg _)
  have h_diff : ∀ᵐ y : PeriodicTorus L ∂volume, ∀ s ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun r ↦ F r y) (F' s y) s :=
    Eventually.of_forall fun y s _ ↦ by
      dsimp [F, F']
      simp_rw [hsub_line]
      exact (hasDerivAt_torusCoordLine (hu.differentiable_coord (x - y) h s)).const_mul (K y)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Filter.univ_mem)
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound (hK.norm.mul_const M) h_diff
  simpa [F, F', torusConv_apply] using hres.2

/-- Convolution with an integrable kernel preserves $C^1$ regularity and commutes with
`torusPartialDeriv`. -/
theorem isTorusC1_torusConv {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {K u : PeriodicTorus L → ℝ} (hK : Integrable K volume) (hu : IsTorusC1 u) :
    IsTorusC1 (torusConv K u) := by
  have hcont : ∀ (v : PeriodicTorus L → ℝ), Continuous v → Continuous (torusConv K v) := by
    intro v hv
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
    refine continuous_of_dominated (bound := fun y ↦ ‖K y‖ * M)
      (fun x ↦ hK.aestronglyMeasurable.mul
        (hv.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving))
      (fun x ↦ Eventually.of_forall fun y ↦ by
        change ‖K y * v (x - y)‖ ≤ ‖K y‖ * M
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hM _ (Set.mem_univ _)) (abs_nonneg _))
      (hK.norm.mul_const M)
      (Eventually.of_forall fun y ↦
        continuous_const.mul (hv.comp (continuous_id.sub continuous_const)))
  refine ⟨hcont u hu.continuous,
    fun x h s ↦ (hasDerivAt_torusConv_coord hK hu x h s).differentiableAt, fun h ↦ ?_⟩
  have hpart : torusPartialDeriv h (torusConv K u) = torusConv K (torusPartialDeriv h u) := by
    ext x
    rw [torusPartialDeriv_def, (hasDerivAt_torusConv_coord hK hu x h 0).deriv, torusCoordLine_zero]
  rw [hpart]
  exact hcont _ (hu.continuous_partial h)

@[simp, grind =]
theorem torusPartialDeriv_torusConv {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {K u : PeriodicTorus L → ℝ} (hK : Integrable K volume) (hu : IsTorusC1 u)
    (h : Fin n) (x : PeriodicTorus L) :
    torusPartialDeriv h (torusConv K u) x = torusConv K (torusPartialDeriv h u) x := by
  rw [torusPartialDeriv_def, (hasDerivAt_torusConv_coord hK hu x h 0).deriv, torusCoordLine_zero]

/-- Convolution with an integrable kernel preserves $C^2$ regularity. -/
theorem isTorusC2_torusConv {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {K u : PeriodicTorus L → ℝ} (hK : Integrable K volume) (hu : IsTorusC2 u) :
    IsTorusC2 (torusConv K u) where
  toIsTorusC1 := isTorusC1_torusConv hK hu.toIsTorusC1
  isTorusC1_partial h :=
    (isTorusC1_torusConv hK (hu.isTorusC1_partial h)).congr_eq
      (fun x ↦ (torusPartialDeriv_torusConv hK hu.toIsTorusC1 h x).symm)

/-- Positivity of every entry in the 1D side-length vector `![L]` when `0 < L`. -/
scoped instance instFactPosVecSingleton {L : ℝ} [hL : Fact (0 < L)] :
    ∀ j : Fin 1, Fact (0 < ![L] j) := fun j ↦ by
  fin_cases j; exact hL

/-- The 1D periodized top-hat kernel $K_\alpha$ on `PeriodicTorus ![L]`
(Section 4, `ems_giuntaetal.tex` line 489). -/
def topHatKernel {L : ℝ} (α : ℝ) : PeriodicTorus ![L] → ℝ :=
  fun x ↦ if ‖x 0‖ ≤ α then (2 * α)⁻¹ else 0

/-- Definitional formula for `topHatKernel`. -/
theorem topHatKernel_def {L : ℝ} (α : ℝ) :
    topHatKernel (L := L) α = fun x ↦ if ‖x 0‖ ≤ α then (2 * α)⁻¹ else 0 := by rfl

/-- The 1D periodized top-hat kernel `topHatKernel α` satisfies `IsAdmissibleKernel` whenever
`0 < α` and `2 * α < L`. -/
theorem isAdmissibleKernel_topHatKernel {L : ℝ} [hL : Fact (0 < L)] {α : ℝ}
    (hα_pos : 0 < α) (hα_half : 2 * α < L) :
    IsAdmissibleKernel (topHatKernel (L := L) α) := by
  let e : PeriodicTorus ![L] ≃ᵐ AddCircle L :=
    MeasurableEquiv.piUnique (fun j : Fin 1 ↦ AddCircle (![L] j))
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piUnique (fun j : Fin 1 ↦ AddCircle (![L] j))
  have hmeas_set : MeasurableSet {x : AddCircle L | ‖x‖ ≤ α} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hK_meas : Measurable (topHatKernel (L := L) α) :=
    Measurable.ite (hmeas_set.preimage (measurable_pi_apply 0)) measurable_const measurable_const
  have hK_int : Integrable (topHatKernel (L := L) α) volume := by
    refine Integrable.of_bound hK_meas.aestronglyMeasurable ((2 * α)⁻¹)
      (Eventually.of_forall fun x ↦ ?_)
    dsimp [topHatKernel]
    split_ifs
    · rw [abs_of_nonneg (inv_nonneg.mpr (by linarith))]
    · rw [abs_zero]; exact inv_nonneg.mpr (by linarith)
  have hK_even : ∀ x : PeriodicTorus ![L],
      topHatKernel (L := L) α (-x) = topHatKernel (L := L) α x := fun x ↦ by
    change (if ‖(-x) 0‖ ≤ α then (2 * α)⁻¹ else (0 : ℝ)) =
      if ‖x 0‖ ≤ α then (2 * α)⁻¹ else 0
    rw [Pi.neg_apply, norm_neg]
  have hK_nonneg : ∀ x : PeriodicTorus ![L], 0 ≤ topHatKernel (L := L) α x := fun x ↦ by
    dsimp [topHatKernel]
    split_ifs <;> positivity
  have hK_int_eq : ∫ x : PeriodicTorus ![L], topHatKernel (L := L) α x = 1 := by
    let g : AddCircle L → ℝ := fun t ↦ if ‖t‖ ≤ α then (2 * α)⁻¹ else 0
    have he_eq : (fun x : PeriodicTorus ![L] ↦ topHatKernel (L := L) α x) = fun x ↦ g (e x) := rfl
    rw [he_eq]
    change ∫ x : PeriodicTorus ![L], g (e x) ∂volume = 1
    rw [hmp.integral_comp' g, ← AddCircle.intervalIntegral_preimage L (-L / 2)]
    have hpre : ∀ s ∈ Set.uIcc (-L / 2) (-L / 2 + L),
        g (s : AddCircle L) = Set.indicator (Set.Icc (-α) α) (fun _ ↦ (2 * α)⁻¹) s := by
      intro s hs
      rw [Set.uIcc_of_le (by linarith [hL.out])] at hs
      have hnorm : ‖(s : AddCircle L)‖ = |s| := by
        refine (AddCircle.norm_coe_eq_abs_iff (p := L) hL.out.ne').mpr ?_
        rw [abs_le, abs_of_pos hL.out]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      dsimp [g]
      rw [hnorm, Set.indicator_apply]
      by_cases hsα : s ∈ Set.Icc (-α) α
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (abs_le.mpr hsα) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hsα h)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (abs_le.mp h) hsα),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hsα)]
    rw [intervalIntegral.integral_congr hpre,
      intervalIntegral.integral_of_le (by linarith [hL.out])]
    have hsub : Set.Icc (-α) α ⊆ Set.Ioc (-L / 2) (-L / 2 + L) := fun s hs ↦ by
      rw [Set.mem_Icc] at hs
      rw [Set.mem_Ioc]
      constructor <;> linarith
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc, Set.indicator_indicator,
      Set.inter_eq_right.mpr hsub, MeasureTheory.integral_indicator measurableSet_Icc,
      setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
    field_simp [hα_pos.ne']
    ring
  exact ⟨hK_int, hK_even, hK_nonneg, hK_int_eq⟩

/-- Smooth positive cosine-modulated kernel $K(x) = \frac{1 + \frac{1}{2}\cos(2\pi x / L)}{L}$
on the 1D torus `PeriodicTorus ![L]`. -/
def cosineKernel (L : ℝ) : PeriodicTorus ![L] → ℝ :=
  fun x ↦ (1 + (1 / 2 : ℝ) * (fourier (T := L) 1 (x 0) : ℂ).re) / L

/-- Definitional formula for `cosineKernel`. -/
theorem cosineKernel_def (L : ℝ) :
    cosineKernel L = fun x ↦ (1 + (1 / 2 : ℝ) * (fourier (T := L) 1 (x 0) : ℂ).re) / L := by rfl

/-- `cosineKernel L` satisfies `IsAdmissibleKernel` for any `0 < L`. -/
theorem isAdmissibleKernel_cosineKernel {L : ℝ} [hL : Fact (0 < L)] :
    IsAdmissibleKernel (cosineKernel L) := by
  let e : PeriodicTorus ![L] ≃ᵐ AddCircle L :=
    MeasurableEquiv.piUnique (fun j : Fin 1 ↦ AddCircle (![L] j))
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piUnique (fun j : Fin 1 ↦ AddCircle (![L] j))
  have hcont : Continuous (cosineKernel L) := by
    refine Continuous.div_const (continuous_const.add (continuous_const.mul ?_)) L
    exact Complex.continuous_re.comp
      ((fourier (T := L) 1).continuous.comp (continuous_apply 0))
  have hint : Integrable (cosineKernel L) volume :=
    hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have heven : ∀ x : PeriodicTorus ![L], cosineKernel L (-x) = cosineKernel L x := fun x ↦ by
    simp only [cosineKernel_def, Pi.neg_apply]
    congr 2
    let t : AddCircle L := x 0
    have h1 : fourier (T := L) 1 (-t) = starRingEnd ℂ (fourier (T := L) 1 t) := by
      have h0 : fourier (T := L) 1 (-t) = fourier (T := L) (-1) t := by
        simp [fourier_apply, smul_neg, neg_smul]
      rw [h0, fourier_neg]
    have hre := congrArg Complex.re h1
    rw [Complex.conj_re] at hre
    exact congrArg (fun r : ℝ ↦ (1 / 2 : ℝ) * r) hre
  have hnonneg : ∀ x : PeriodicTorus ![L], 0 ≤ cosineKernel L x := fun x ↦ by
    dsimp [cosineKernel]
    refine div_nonneg ?_ hL.out.le
    let t : AddCircle L := x 0
    have habs : |(fourier (T := L) 1 t).re| ≤ ‖fourier (T := L) 1 t‖ :=
      Complex.abs_re_le_norm _
    have hnorm : ‖fourier (T := L) 1 t‖ = 1 := by
      rw [fourier_apply]
      exact Circle.norm_coe _
    rw [hnorm] at habs
    linarith [(abs_le.mp habs).1]
  have hint_one : ∫ x : PeriodicTorus ![L], cosineKernel L x = 1 := by
    let g : AddCircle L → ℝ := fun t ↦ (1 + (1 / 2 : ℝ) * (fourier (T := L) 1 t : ℂ).re) / L
    have he_eq : (fun x : PeriodicTorus ![L] ↦ cosineKernel L x) = fun x ↦ g (e x) := rfl
    rw [he_eq]
    change ∫ x : PeriodicTorus ![L], g (e x) ∂volume = 1
    rw [hmp.integral_comp' g]
    have hfour_int : ∫ t : AddCircle L, (fourier (T := L) 1 t : ℂ).re = 0 := by
      have hC : ∫ t : AddCircle L, (fourier (T := L) 1 t : ℂ) = 0 := by
        have hcoeff :
            ∫ t : AddCircle L, (fourier (T := L) 1 t : ℂ) ∂AddCircle.haarAddCircle = 0 := by
          have h1 : fourierCoeff (fun _ : AddCircle L ↦ (1 : ℂ)) (-1) = 0 := by
            rw [fourierCoeff_const]; simp
          simpa [fourierCoeff, smul_eq_mul] using h1
        rw [AddCircle.integral_haarAddCircle] at hcoeff
        exact smul_eq_zero.mp hcoeff |>.resolve_left (inv_ne_zero hL.out.ne')
      have hcomm := Complex.reCLM.integral_comp_comm
        (μ := (volume : Measure (AddCircle L)))
        ((fourier (T := L) 1).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      calc ∫ t : AddCircle L, (fourier (T := L) 1 t : ℂ).re
          = ∫ t : AddCircle L, Complex.reCLM (fourier (T := L) 1 t : ℂ) := rfl
        _ = Complex.reCLM (∫ t : AddCircle L, (fourier (T := L) 1 t : ℂ)) := hcomm
        _ = 0 := by rw [hC, map_zero]
    have h1 : Integrable (fun _ : AddCircle L ↦ (1 : ℝ)) volume := integrable_const 1
    have h2 : Integrable (fun t : AddCircle L ↦ (1 / 2 : ℝ) * (fourier (T := L) 1 t : ℂ).re)
        volume :=
      (Complex.continuous_re.comp
        (fourier (T := L) 1).continuous |>.const_mul _).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hsplit : ∫ t : AddCircle L, g t =
        ((∫ _ : AddCircle L, (1 : ℝ)) +
          (1 / 2 : ℝ) * ∫ t : AddCircle L, (fourier (T := L) 1 t : ℂ).re) / L := by
      simp_rw [g, div_eq_mul_inv, integral_mul_const]
      have h2' : Integrable (fun t : AddCircle L ↦ (1 * 2⁻¹ : ℝ) * (fourier (T := L) 1 t : ℂ).re)
          volume := by simpa [one_div] using h2
      rw [integral_add h1 h2', integral_const_mul]
    rw [hsplit, hfour_int, mul_zero, add_zero, integral_const, Measure.real_def,
      AddCircle.measure_univ, ENNReal.toReal_ofReal hL.out.le, smul_eq_mul, mul_one,
      div_self hL.out.ne']
  exact ⟨hint, heven, hnonneg, hint_one⟩

end TorusConvolution

end Papers.arxiv_2206_07398
