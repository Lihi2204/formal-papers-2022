module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Pal, Swarup Poria, "Effect of
   Non-local Grazing on Dry-land Vegetation Dynamics", arXiv:2206.06691 (v1),
   https://arxiv.org/abs/2206.06691. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Non-local Grazing Klausmeier Vegetation Model

Formalizes the dimensional and dimensionless reaction-diffusion-integro-differential dry-land
vegetation models with spatially non-local herbivore grazing from Section II.A of Pal and Poria
(`arXiv:2206.06691v1`).

## Main declarations

- `GrazingType`: local (Type I), sustained Holling type II (Type II), and natural Holling type III
  (Type III) functional grazing responses.
- `DimensionalParams` and `DimensionlessParams`: parameter structures and the non-dimensionalization
  rescaling `nondimParams`.
- `grazingResponse` and `grazingResponseDeriv`: dimensionless grazing response $G(\tilde{n})$ and
  its derivative $G'(\tilde{n})$.
- `nonlocalWeightedDensity` and `IsNormalizedKernel`: spatial convolution weighted vegetation
  density $\tilde{n}(x) = \int \rho(|x - x'|) n(x')\,dx'$ with normalized symmetric kernel $\rho$.
- `IsDimensionalSolution` and `IsDimensionlessSolution`: coupled PDE systems and their exact
  non-dimensionalization correspondence `isDimensionlessSolution_of_isDimensionalSolution`.
- `IsHomogeneousSteadyState`: homogeneous steady-state equations for bare and vegetated states.

## Source correspondence

- `Vegetation_PRE_Revision.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_06691

open MeasureTheory

/-- The three herbivore grazing functional response types considered in the non-local
Klausmeier model: local constant grazing (Type I), sustained Holling type II grazing (Type II),
and natural Holling type III grazing (Type III). -/
inductive GrazingType : Type
  | localGrazing
  | sustainedGrazing
  | naturalGrazing
  deriving DecidableEq, Repr

/-- Dimensional parameters of the one-dimensional non-local Klausmeier plant-water model. -/
@[ext]
structure DimensionalParams : Type where
  /-- Uniform precipitation rate $A$. -/
  precip : ℝ
  /-- Water evaporation loss rate $L$. -/
  evap : ℝ
  /-- Root water uptake coefficient $R$. -/
  uptake : ℝ
  /-- Biomass yield per unit water consumed $J$. -/
  yield : ℝ
  /-- Surface water diffusion coefficient $E$. -/
  waterDiff : ℝ
  /-- Vegetation dispersal diffusion coefficient $D$. -/
  vegDiff : ℝ
  /-- Intrinsic plant senescence mortality rate $M$. -/
  mortality : ℝ
  /-- Local grazing rate $\tilde{M}_{loc}$ (Type I). -/
  mLoc : ℝ
  /-- Sustained grazing rate $\tilde{M}_{sus}$ (Type II). -/
  mSus : ℝ
  /-- Sustained grazing half-saturation constant $\tilde{K}_{sus}$ (Type II). -/
  kSus : ℝ
  /-- Natural grazing rate $\tilde{M}_{nat}$ (Type III). -/
  mNat : ℝ
  /-- Natural grazing half-saturation constant $\tilde{K}_{nat}$ (Type III). -/
  kNat : ℝ

/-- Positivity of the dimensional physical parameters required for non-dimensionalization. -/
def DimensionalParams.IsPos (q : DimensionalParams) : Prop :=
  0 < q.precip ∧ 0 < q.evap ∧ 0 < q.uptake ∧ 0 < q.yield ∧
    0 < q.waterDiff ∧ 0 < q.vegDiff ∧ 0 < q.mortality ∧
    0 < q.mLoc ∧ 0 < q.mSus ∧ 0 < q.kSus ∧ 0 < q.mNat ∧ 0 < q.kNat

/-- Unfolding characterization of `DimensionalParams.IsPos`. -/
theorem DimensionalParams.isPos_iff (q : DimensionalParams) :
    q.IsPos ↔ 0 < q.precip ∧ 0 < q.evap ∧ 0 < q.uptake ∧ 0 < q.yield ∧
      0 < q.waterDiff ∧ 0 < q.vegDiff ∧ 0 < q.mortality ∧
      0 < q.mLoc ∧ 0 < q.mSus ∧ 0 < q.kSus ∧ 0 < q.mNat ∧ 0 < q.kNat := by
  unfold DimensionalParams.IsPos; rfl

/-- Dimensionless parameters of the rescaled non-local Klausmeier model. -/
@[ext]
structure DimensionlessParams : Type where
  /-- Ratio of water to vegetation diffusion $e = E / D$. -/
  e : ℝ
  /-- Dimensionless precipitation $a = (A J / L) \sqrt{R / L}$. -/
  a : ℝ
  /-- Dimensionless intrinsic plant mortality $m_0 = M / L$. -/
  m0 : ℝ
  /-- Dimensionless local grazing rate $m_{loc} = \tilde{M}_{loc} / L$. -/
  mLoc : ℝ
  /-- Dimensionless sustained grazing rate $m_{sus} = (\tilde{M}_{sus} / L) \sqrt{R / L}$. -/
  mSus : ℝ
  /-- Dimensionless sustained grazing half-persistence $K_{sus} = \sqrt{R / L}\,\tilde{K}_{sus}$. -/
  kSus : ℝ
  /-- Dimensionless natural grazing rate $m_{nat} = (\tilde{M}_{nat} / L) \sqrt{R / L}$. -/
  mNat : ℝ
  /-- Dimensionless natural grazing half-persistence $K_{nat} = \sqrt{R / L}\,\tilde{K}_{nat}$. -/
  kNat : ℝ

/-- Strict positivity of all dimensionless model parameters. -/
def DimensionlessParams.IsPos (p : DimensionlessParams) : Prop :=
  0 < p.e ∧ 0 < p.a ∧ 0 < p.m0 ∧ 0 < p.mLoc ∧
    0 < p.mSus ∧ 0 < p.kSus ∧ 0 < p.mNat ∧ 0 < p.kNat

/-- Unfolding characterization of `DimensionlessParams.IsPos`. -/
theorem DimensionlessParams.isPos_iff (p : DimensionlessParams) :
    p.IsPos ↔ 0 < p.e ∧ 0 < p.a ∧ 0 < p.m0 ∧ 0 < p.mLoc ∧
      0 < p.mSus ∧ 0 < p.kSus ∧ 0 < p.mNat ∧ 0 < p.kNat := by
  unfold DimensionlessParams.IsPos; rfl

/-- Non-dimensionalization map sending dimensional parameters to dimensionless parameters. -/
noncomputable def nondimParams (q : DimensionalParams) : DimensionlessParams where
  e := q.waterDiff / q.vegDiff
  a := q.precip * q.yield / q.evap * Real.sqrt (q.uptake / q.evap)
  m0 := q.mortality / q.evap
  mLoc := q.mLoc / q.evap
  mSus := q.mSus / q.evap * Real.sqrt (q.uptake / q.evap)
  kSus := Real.sqrt (q.uptake / q.evap) * q.kSus
  mNat := q.mNat / q.evap * Real.sqrt (q.uptake / q.evap)
  kNat := Real.sqrt (q.uptake / q.evap) * q.kNat

/-- Positive dimensional parameters map to positive dimensionless parameters. -/
theorem DimensionalParams.IsPos.nondim {q : DimensionalParams} (hq : q.IsPos) :
    (nondimParams q).IsPos := by
  rw [DimensionlessParams.isPos_iff]
  rw [DimensionalParams.isPos_iff] at hq
  rcases hq with ⟨hA, hL, hR, hJ, hE, hD, hM, hLoc, hSus, hKSus, hNat, hKNat⟩
  have hRL : 0 < Real.sqrt (q.uptake / q.evap) := Real.sqrt_pos.mpr (div_pos hR hL)
  refine ⟨div_pos hE hD, mul_pos (div_pos (mul_pos hA hJ) hL) hRL, div_pos hM hL,
    div_pos hLoc hL, mul_pos (div_pos hSus hL) hRL, mul_pos hRL hKSus,
    mul_pos (div_pos hNat hL) hRL, mul_pos hRL hKNat⟩

/-- Dimensional grazing response function $\tilde{G}(\tilde{N})$ for Types I, II, and III. -/
noncomputable def dimGrazingResponse (q : DimensionalParams) (g : GrazingType) (nBar : ℝ) : ℝ :=
  match g with
  | .localGrazing => q.mLoc
  | .sustainedGrazing => q.mSus / (q.kSus + nBar)
  | .naturalGrazing => q.mNat * nBar / (q.kNat ^ 2 + nBar ^ 2)

/-- Dimensionless grazing response function $G(\tilde{n})$ for Types I, II, and III. -/
noncomputable def grazingResponse (p : DimensionlessParams) (g : GrazingType) (nBar : ℝ) : ℝ :=
  match g with
  | .localGrazing => p.mLoc
  | .sustainedGrazing => p.mSus / (p.kSus + nBar)
  | .naturalGrazing => p.mNat * nBar / (p.kNat ^ 2 + nBar ^ 2)

@[simp]
theorem grazingResponse_local (p : DimensionlessParams) (nBar : ℝ) :
    grazingResponse p .localGrazing nBar = p.mLoc := by
  unfold grazingResponse; rfl

@[simp]
theorem grazingResponse_sustained (p : DimensionlessParams) (nBar : ℝ) :
    grazingResponse p .sustainedGrazing nBar = p.mSus / (p.kSus + nBar) := by
  unfold grazingResponse; rfl

@[simp]
theorem grazingResponse_natural (p : DimensionlessParams) (nBar : ℝ) :
    grazingResponse p .naturalGrazing nBar = p.mNat * nBar / (p.kNat ^ 2 + nBar ^ 2) := by
  unfold grazingResponse; rfl

/-- Evaluation of the grazing response at zero vegetation density $G(0)$. -/
noncomputable def grazingResponseAtZero (p : DimensionlessParams) (g : GrazingType) : ℝ :=
  match g with
  | .localGrazing => p.mLoc
  | .sustainedGrazing => p.mSus / p.kSus
  | .naturalGrazing => 0

@[simp]
theorem grazingResponseAtZero_local (p : DimensionlessParams) :
    grazingResponseAtZero p .localGrazing = p.mLoc := by
  unfold grazingResponseAtZero; rfl

@[simp]
theorem grazingResponseAtZero_sustained (p : DimensionlessParams) :
    grazingResponseAtZero p .sustainedGrazing = p.mSus / p.kSus := by
  unfold grazingResponseAtZero; rfl

@[simp]
theorem grazingResponseAtZero_natural (p : DimensionlessParams) :
    grazingResponseAtZero p .naturalGrazing = 0 := by
  unfold grazingResponseAtZero; rfl

@[simp]
theorem grazingResponse_zero (p : DimensionlessParams) (g : GrazingType) :
    grazingResponse p g 0 = grazingResponseAtZero p g := by
  cases g <;> simp

/-- Non-negativity of $G(\tilde{n})$ for $\tilde{n} \ge 0$ under positive parameters. -/
theorem grazingResponse_nonneg {p : DimensionlessParams} (hp : p.IsPos)
    (g : GrazingType) {nBar : ℝ} (hn : 0 ≤ nBar) :
    0 ≤ grazingResponse p g nBar := by
  rw [DimensionlessParams.isPos_iff] at hp
  rcases hp with ⟨_, _, _, hmLoc, hmSus, hkSus, hmNat, _⟩
  cases g with
  | localGrazing => simp only [grazingResponse_local]; exact le_of_lt hmLoc
  | sustainedGrazing =>
    simp only [grazingResponse_sustained]
    exact div_nonneg (le_of_lt hmSus) (by linarith)
  | naturalGrazing =>
    simp only [grazingResponse_natural]
    exact div_nonneg (mul_nonneg (le_of_lt hmNat) hn) (by positivity)

/-- Derivative $G'(\tilde{n}) = dG / d\tilde{n}$ of the dimensionless grazing response. -/
noncomputable def grazingResponseDeriv (p : DimensionlessParams) (g : GrazingType) (nBar : ℝ) : ℝ :=
  match g with
  | .localGrazing => 0
  | .sustainedGrazing => -p.mSus / (p.kSus + nBar) ^ 2
  | .naturalGrazing => p.mNat * (p.kNat ^ 2 - nBar ^ 2) / (p.kNat ^ 2 + nBar ^ 2) ^ 2

@[simp]
theorem grazingResponseDeriv_local (p : DimensionlessParams) (nBar : ℝ) :
    grazingResponseDeriv p .localGrazing nBar = 0 := by
  unfold grazingResponseDeriv; rfl

@[simp]
theorem grazingResponseDeriv_sustained (p : DimensionlessParams) (nBar : ℝ) :
    grazingResponseDeriv p .sustainedGrazing nBar = -p.mSus / (p.kSus + nBar) ^ 2 := by
  unfold grazingResponseDeriv; rfl

@[simp]
theorem grazingResponseDeriv_natural (p : DimensionlessParams) (nBar : ℝ) :
    grazingResponseDeriv p .naturalGrazing nBar =
      p.mNat * (p.kNat ^ 2 - nBar ^ 2) / (p.kNat ^ 2 + nBar ^ 2) ^ 2 := by
  unfold grazingResponseDeriv; rfl

/-- Differentiability and exact derivative formula for $G(\tilde{n})$ on $\tilde{n} \ge 0$. -/
theorem hasDerivAt_grazingResponse {p : DimensionlessParams} (hp : p.IsPos)
    (g : GrazingType) {nBar : ℝ} (hn : 0 ≤ nBar) :
    HasDerivAt (grazingResponse p g) (grazingResponseDeriv p g nBar) nBar := by
  rw [DimensionlessParams.isPos_iff] at hp
  rcases hp with ⟨_, _, _, _, hmSus, hkSus, hmNat, _⟩
  cases g with
  | localGrazing =>
    have hfn : grazingResponse p .localGrazing = fun _ ↦ p.mLoc := by ext x; simp
    rw [hfn, grazingResponseDeriv_local]
    exact hasDerivAt_const nBar p.mLoc
  | sustainedGrazing =>
    have hfn : grazingResponse p .sustainedGrazing = fun x ↦ p.mSus * (p.kSus + x)⁻¹ := by
      ext x; simp [div_eq_mul_inv]
    rw [hfn]
    have hden : p.kSus + nBar ≠ 0 := by linarith
    have hd : HasDerivAt (fun x ↦ p.kSus + x) 1 nBar := (hasDerivAt_id nBar).const_add p.kSus
    have hinv := (hd.inv hden).const_mul p.mSus
    convert hinv using 1
    simp [grazingResponseDeriv_sustained]
    ring
  | naturalGrazing =>
    have hfn : grazingResponse p .naturalGrazing =
        fun x ↦ (p.mNat * x) / (p.kNat ^ 2 + x ^ 2) := by
      ext x; simp
    rw [hfn]
    have hden : p.kNat ^ 2 + nBar ^ 2 ≠ 0 := by positivity
    have hnum : HasDerivAt (fun x ↦ p.mNat * x) (p.mNat * 1) nBar :=
      (hasDerivAt_id nBar).const_mul p.mNat
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * nBar ^ (2 - 1)) nBar := hasDerivAt_pow 2 nBar
    have hdenD : HasDerivAt (fun x ↦ p.kNat ^ 2 + x ^ 2) (2 * nBar ^ (2 - 1)) nBar :=
      hsq.const_add (p.kNat ^ 2)
    have hdiv := hnum.div hdenD hden
    convert hdiv using 1
    simp [grazingResponseDeriv_natural]
    ring

/-- For Type II grazing, $G'(\tilde{n}) \le 0$ for all $\tilde{n} \ge 0$. -/
theorem grazingResponseDeriv_sustained_nonpos {p : DimensionlessParams} (hp : p.IsPos)
    (nBar : ℝ) : grazingResponseDeriv p .sustainedGrazing nBar ≤ 0 := by
  rw [DimensionlessParams.isPos_iff] at hp
  have hm : 0 ≤ p.mSus := le_of_lt hp.2.2.2.2.1
  have hden : 0 ≤ (p.kSus + nBar) ^ 2 := sq_nonneg _
  rw [grazingResponseDeriv_sustained, div_nonpos_iff]
  exact Or.inr ⟨by linarith, hden⟩

/-- Spatially weighted non-local vegetation density
$\tilde{n}(x) = \int \rho(|x - x'|) n(x') \, dx'$. -/
noncomputable def nonlocalWeightedDensity (ρ : ℝ → ℝ) (n : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ x' : ℝ, ρ |x - x'| * n x'

/-- Definitional equation for `nonlocalWeightedDensity`. -/
theorem nonlocalWeightedDensity_def (ρ : ℝ → ℝ) (n : ℝ → ℝ) (x : ℝ) :
    nonlocalWeightedDensity ρ n x = ∫ x' : ℝ, ρ |x - x'| * n x' := by
  unfold nonlocalWeightedDensity; rfl

/-- A spatial averaging kernel $\rho$ is normalized and non-negative if $\rho(|y|) \ge 0$ for all
$y \in \mathbb{R}$ and $\int_{\mathbb{R}} \rho(|y|) \, dy = 1$. -/
def IsNormalizedKernel (ρ : ℝ → ℝ) : Prop :=
  (∀ y : ℝ, 0 ≤ ρ |y|) ∧ Integrable (fun y : ℝ ↦ ρ |y|) ∧ (∫ y : ℝ, ρ |y|) = 1

/-- Unfolding equivalence for `IsNormalizedKernel`. -/
theorem isNormalizedKernel_iff (ρ : ℝ → ℝ) :
    IsNormalizedKernel ρ ↔
      (∀ y : ℝ, 0 ≤ ρ |y|) ∧ Integrable (fun y : ℝ ↦ ρ |y|) ∧ (∫ y : ℝ, ρ |y|) = 1 := by
  unfold IsNormalizedKernel; rfl

/-- Translation invariance of $\int_{\mathbb{R}} \rho(|x - x'|) \, dx' = 1$. -/
theorem IsNormalizedKernel.integral_sub {ρ : ℝ → ℝ} (hρ : IsNormalizedKernel ρ) (x : ℝ) :
    (∫ x' : ℝ, ρ |x - x'|) = 1 := by
  rw [isNormalizedKernel_iff] at hρ
  have h1 : (fun x' : ℝ ↦ ρ |x - x'|) = (fun y : ℝ ↦ ρ |y - x|) := by
    ext x'; rw [abs_sub_comm]
  rw [h1, integral_sub_right_eq_self (fun y : ℝ ↦ ρ |y|) x, hρ.2.2]

/-- On a spatially homogeneous vegetation profile $n(x') = n_*$, the weighted non-local density
equals $n_*$. -/
theorem nonlocalWeightedDensity_const {ρ : ℝ → ℝ} (hρ : IsNormalizedKernel ρ) (nStar x : ℝ) :
    nonlocalWeightedDensity ρ (fun _ ↦ nStar) x = nStar := by
  rw [nonlocalWeightedDensity_def, integral_mul_const, hρ.integral_sub x, one_mul]

/-- Linear expansion of $\tilde{n}(x)$ under a small perturbation
$n(x') = n_{eq} + \varepsilon_2 \psi(x')$. -/
theorem nonlocalWeightedDensity_perturb {ρ ψ : ℝ → ℝ} (hρ : IsNormalizedKernel ρ)
    (nEq eps2 x : ℝ) (hψ : Integrable (fun x' : ℝ ↦ ρ |x - x'| * ψ x')) :
    nonlocalWeightedDensity ρ (fun x' ↦ nEq + eps2 * ψ x') x =
      nEq + eps2 * ∫ x' : ℝ, ρ |x - x'| * ψ x' := by
  have hρ' := hρ
  rw [isNormalizedKernel_iff] at hρ'
  have hint1 : Integrable (fun x' : ℝ ↦ ρ |x - x'| * nEq) := by
    have hshift : Integrable (fun x' : ℝ ↦ ρ |x - x'|) := by
      have heq : (fun x' : ℝ ↦ ρ |x - x'|) = (fun y : ℝ ↦ ρ |y - x|) := by
        ext x'; rw [abs_sub_comm]
      rw [heq]
      exact hρ'.2.1.comp_sub_right x
    exact hshift.mul_const nEq
  have hint2 : Integrable (fun x' : ℝ ↦ ρ |x - x'| * (eps2 * ψ x')) := by
    have heq : (fun x' : ℝ ↦ ρ |x - x'| * (eps2 * ψ x')) =
        (fun x' : ℝ ↦ eps2 * (ρ |x - x'| * ψ x')) := by
      ext x'; ring
    rw [heq]
    exact hψ.const_mul eps2
  rw [nonlocalWeightedDensity_def]
  have hsplit : (fun x' : ℝ ↦ ρ |x - x'| * (nEq + eps2 * ψ x')) =
      (fun x' : ℝ ↦ ρ |x - x'| * nEq + ρ |x - x'| * (eps2 * ψ x')) := by
    ext x'; ring
  rw [hsplit, integral_add hint1 hint2, integral_mul_const, hρ.integral_sub x, one_mul]
  have hpull : (∫ x' : ℝ, ρ |x - x'| * (eps2 * ψ x')) =
      eps2 * ∫ x' : ℝ, ρ |x - x'| * ψ x' := by
    have heq : (fun x' : ℝ ↦ ρ |x - x'| * (eps2 * ψ x')) =
        (fun x' : ℝ ↦ eps2 * (ρ |x - x'| * ψ x')) := by
      ext x'; ring
    rw [heq, integral_const_mul]
  rw [hpull]

/-- Non-dimensionalization scaling relation between dimensional grazing and dimensionless grazing
when $\tilde{N} = \sqrt{L / R} \, \tilde{n}$. -/
theorem dimGrazingResponse_eq_evap_mul {q : DimensionalParams} (hq : q.IsPos)
    (g : GrazingType) (nBar : ℝ) :
    dimGrazingResponse q g (Real.sqrt (q.evap / q.uptake) * nBar) =
      q.evap * grazingResponse (nondimParams q) g nBar := by
  rw [DimensionalParams.isPos_iff] at hq
  rcases hq with ⟨_, hL, hR, _, _, _, _, _, _, _, _, _⟩
  have hs_pos : 0 < Real.sqrt (q.evap / q.uptake) := Real.sqrt_pos.mpr (div_pos hL hR)
  have hs_mul : Real.sqrt (q.uptake / q.evap) * Real.sqrt (q.evap / q.uptake) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg (le_of_lt hR) (le_of_lt hL)),
      div_mul_div_cancel₀ (ne_of_gt hL), div_self (ne_of_gt hR), Real.sqrt_one]
  have hs_mul' : Real.sqrt (q.evap / q.uptake) * Real.sqrt (q.uptake / q.evap) = 1 := by
    rw [mul_comm, hs_mul]
  have hs_sq : Real.sqrt (q.evap / q.uptake) ^ 2 = q.evap / q.uptake :=
    Real.sq_sqrt (div_nonneg (le_of_lt hL) (le_of_lt hR))
  have hs_inv_sq : Real.sqrt (q.uptake / q.evap) ^ 2 = q.uptake / q.evap :=
    Real.sq_sqrt (div_nonneg (le_of_lt hR) (le_of_lt hL))
  cases g with
  | localGrazing =>
    unfold dimGrazingResponse
    simp [nondimParams, mul_div_cancel₀ _ (ne_of_gt hL)]
  | sustainedGrazing =>
    unfold dimGrazingResponse
    simp only [grazingResponse_sustained, nondimParams]
    have hden :
        q.kSus + Real.sqrt (q.evap / q.uptake) * nBar =
          Real.sqrt (q.evap / q.uptake) *
            (Real.sqrt (q.uptake / q.evap) * q.kSus + nBar) := by
      calc
        q.kSus + Real.sqrt (q.evap / q.uptake) * nBar
            = 1 * q.kSus + Real.sqrt (q.evap / q.uptake) * nBar := by ring
        _ = (Real.sqrt (q.evap / q.uptake) * Real.sqrt (q.uptake / q.evap)) * q.kSus +
              Real.sqrt (q.evap / q.uptake) * nBar := by rw [hs_mul']
        _ = Real.sqrt (q.evap / q.uptake) *
              (Real.sqrt (q.uptake / q.evap) * q.kSus + nBar) := by ring
    rw [hden]
    by_cases hne : Real.sqrt (q.uptake / q.evap) * q.kSus + nBar = 0
    · simp [hne]
    · calc
        q.mSus / (Real.sqrt (q.evap / q.uptake) * (Real.sqrt (q.uptake / q.evap) * q.kSus + nBar))
            = (q.mSus * (Real.sqrt (q.evap / q.uptake) * Real.sqrt (q.uptake / q.evap))) /
                (Real.sqrt (q.evap / q.uptake) *
                  (Real.sqrt (q.uptake / q.evap) * q.kSus + nBar)) := by
              rw [hs_mul', mul_one]
        _ = q.evap * (q.mSus / q.evap * Real.sqrt (q.uptake / q.evap) /
              (Real.sqrt (q.uptake / q.evap) * q.kSus + nBar)) := by
            field_simp [ne_of_gt hL, ne_of_gt hs_pos, hne]
  | naturalGrazing =>
    unfold dimGrazingResponse
    simp only [grazingResponse_natural, nondimParams]
    have hden :
        q.kNat ^ 2 + (Real.sqrt (q.evap / q.uptake) * nBar) ^ 2 =
          (q.evap / q.uptake) *
            ((Real.sqrt (q.uptake / q.evap) * q.kNat) ^ 2 + nBar ^ 2) := by
      calc
        q.kNat ^ 2 + (Real.sqrt (q.evap / q.uptake) * nBar) ^ 2
            = q.kNat ^ 2 + Real.sqrt (q.evap / q.uptake) ^ 2 * nBar ^ 2 := by ring
        _ = q.kNat ^ 2 + (q.evap / q.uptake) * nBar ^ 2 := by rw [hs_sq]
        _ = (q.evap / q.uptake) * ((q.uptake / q.evap) * q.kNat ^ 2 + nBar ^ 2) := by
            field_simp [ne_of_gt hL, ne_of_gt hR]
        _ = (q.evap / q.uptake) *
              ((Real.sqrt (q.uptake / q.evap) * q.kNat) ^ 2 + nBar ^ 2) := by
            rw [mul_pow, hs_inv_sq]
    rw [hden]
    have hscale : Real.sqrt (q.evap / q.uptake) * q.uptake =
        Real.sqrt (q.uptake / q.evap) * q.evap := by
      calc
        Real.sqrt (q.evap / q.uptake) * q.uptake
            = Real.sqrt (q.evap / q.uptake) *
                (Real.sqrt (q.uptake / q.evap) * Real.sqrt (q.uptake / q.evap) * q.evap) := by
              have h1 : Real.sqrt (q.uptake / q.evap) * Real.sqrt (q.uptake / q.evap) =
                  q.uptake / q.evap := by rw [← sq, hs_inv_sq]
              rw [h1]; field_simp [ne_of_gt hL]
        _ = (Real.sqrt (q.evap / q.uptake) * Real.sqrt (q.uptake / q.evap)) *
              Real.sqrt (q.uptake / q.evap) * q.evap := by ring
        _ = 1 * Real.sqrt (q.uptake / q.evap) * q.evap := by rw [hs_mul']
        _ = Real.sqrt (q.uptake / q.evap) * q.evap := by ring
    calc
      q.mNat * (Real.sqrt (q.evap / q.uptake) * nBar) /
          (q.evap / q.uptake * ((Real.sqrt (q.uptake / q.evap) * q.kNat) ^ 2 + nBar ^ 2))
        = (q.mNat * (Real.sqrt (q.evap / q.uptake) * q.uptake) * nBar) /
            (q.evap * ((Real.sqrt (q.uptake / q.evap) * q.kNat) ^ 2 + nBar ^ 2)) := by
          field_simp [ne_of_gt hL, ne_of_gt hR]
      _ = (q.mNat * (Real.sqrt (q.uptake / q.evap) * q.evap) * nBar) /
            (q.evap * ((Real.sqrt (q.uptake / q.evap) * q.kNat) ^ 2 + nBar ^ 2)) := by
          rw [hscale]
      _ = q.evap * (q.mNat / q.evap * Real.sqrt (q.uptake / q.evap) * nBar /
            ((Real.sqrt (q.uptake / q.evap) * q.kNat) ^ 2 + nBar ^ 2)) := by
          field_simp [ne_of_gt hL]

/-- Classical $C^{1,2}$ solution predicate for the dimensional non-local Klausmeier PDE system
on $(X, T) \in \mathbb{R} \times \mathbb{R}$:
$$\partial_T W = A - L W - R W N^2 + E \, \partial_{XX} W, \qquad
\partial_T N = R J W N^2 - (M + \tilde{G}(\tilde{N})) N + D \, \partial_{XX} N.$$ -/
def IsDimensionalSolution (q : DimensionalParams) (g : GrazingType)
    (ρDim : ℝ → ℝ) (W N : ℝ → ℝ → ℝ) : Prop :=
  ∀ X T : ℝ,
    HasDerivAt (fun S ↦ W X S)
      (q.precip - q.evap * W X T - q.uptake * W X T * (N X T) ^ 2 +
        q.waterDiff * deriv (deriv (fun Y ↦ W Y T)) X) T ∧
    HasDerivAt (fun S ↦ N X S)
      (q.uptake * q.yield * W X T * (N X T) ^ 2 -
        (q.mortality + dimGrazingResponse q g (nonlocalWeightedDensity ρDim (fun Y ↦ N Y T) X)) *
          N X T +
        q.vegDiff * deriv (deriv (fun Y ↦ N Y T)) X) T

/-- Classical $C^{1,2}$ solution predicate for the dimensionless non-local Klausmeier PDE system
on $(x, t) \in \mathbb{R} \times \mathbb{R}$:
$$\partial_t w = a - w - w n^2 + e \, \partial_{xx} w, \qquad
\partial_t n = w n^2 - (m_0 + G(\tilde{n})) n + \partial_{xx} n.$$ -/
def IsDimensionlessSolution (p : DimensionlessParams) (g : GrazingType)
    (ρ : ℝ → ℝ) (w n : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    HasDerivAt (fun s ↦ w x s)
      (p.a - w x t - w x t * (n x t) ^ 2 + p.e * deriv (deriv (fun y ↦ w y t)) x) t ∧
    HasDerivAt (fun s ↦ n x s)
      (w x t * (n x t) ^ 2 -
        (p.m0 + grazingResponse p g (nonlocalWeightedDensity ρ (fun y ↦ n y t) x)) * n x t +
        deriv (deriv (fun y ↦ n y t)) x) t

/-- Unfolding equivalence for `IsDimensionlessSolution`. -/
theorem isDimensionlessSolution_iff (p : DimensionlessParams) (g : GrazingType)
    (ρ : ℝ → ℝ) (w n : ℝ → ℝ → ℝ) :
    IsDimensionlessSolution p g ρ w n ↔
      ∀ x t : ℝ,
        HasDerivAt (fun s ↦ w x s)
          (p.a - w x t - w x t * (n x t) ^ 2 + p.e * deriv (deriv (fun y ↦ w y t)) x) t ∧
        HasDerivAt (fun s ↦ n x s)
          (w x t * (n x t) ^ 2 -
            (p.m0 + grazingResponse p g (nonlocalWeightedDensity ρ (fun y ↦ n y t) x)) * n x t +
            deriv (deriv (fun y ↦ n y t)) x) t := by
  unfold IsDimensionlessSolution; rfl

private lemma second_deriv_rescale {f : ℝ → ℝ} {c α : ℝ}
    (hf1 : Differentiable ℝ f) (hf2 : Differentiable ℝ (deriv f)) (x : ℝ) :
    deriv (deriv (fun y ↦ α * f (c * y))) x = α * c ^ 2 * deriv (deriv f) (c * x) := by
  have h1 : deriv (fun y ↦ α * f (c * y)) = fun y ↦ α * c * deriv f (c * y) := by
    ext y
    have hd : HasDerivAt (fun z ↦ α * f (c * z)) (α * (deriv f (c * y) * c)) y := by
      have hc1 : HasDerivAt (fun z ↦ c * z) (c * 1) y := (hasDerivAt_id y).const_mul c
      have hc2 : HasDerivAt (fun z ↦ f (c * z)) (deriv f (c * y) * (c * 1)) y :=
        (hf1.differentiableAt.hasDerivAt).comp y hc1
      simpa [mul_one] using hc2.const_mul α
    rw [hd.deriv]
    ring
  rw [h1]
  have hd2 : HasDerivAt (fun y ↦ α * c * deriv f (c * y))
      (α * c * (deriv (deriv f) (c * x) * c)) x := by
    have hc1 : HasDerivAt (fun z ↦ c * z) (c * 1) x := (hasDerivAt_id x).const_mul c
    have hc2 : HasDerivAt (fun z ↦ deriv f (c * z)) (deriv (deriv f) (c * x) * (c * 1)) x :=
      (hf2.differentiableAt.hasDerivAt).comp x hc1
    simpa [mul_one] using hc2.const_mul (α * c)
  rw [hd2.deriv]
  ring

/-- Exact PDE non-dimensionalization theorem: under the scaling
$w(x, t) = J \sqrt{R/L}\, W(\sqrt{D/L}\,x, t/L)$, $n(x, t) = \sqrt{R/L}\, N(\sqrt{D/L}\,x, t/L)$,
and $\rho(|y|) = \sqrt{D/L}\,\tilde{\rho}(\sqrt{D/L}|y|)$, any spatially $C^2$ solution $(W, N)$
of the dimensional non-local Klausmeier PDE solves the dimensionless PDE with `nondimParams q`. -/
theorem isDimensionlessSolution_of_isDimensionalSolution {q : DimensionalParams} (hq : q.IsPos)
    {g : GrazingType} {ρDim : ℝ → ℝ} {W N : ℝ → ℝ → ℝ}
    (hW1 : ∀ T, Differentiable ℝ (fun X ↦ W X T))
    (hW2 : ∀ T, Differentiable ℝ (deriv (fun X ↦ W X T)))
    (hN1 : ∀ T, Differentiable ℝ (fun X ↦ N X T))
    (hN2 : ∀ T, Differentiable ℝ (deriv (fun X ↦ N X T)))
    (hsol : IsDimensionalSolution q g ρDim W N) :
    IsDimensionlessSolution (nondimParams q) g
      (fun y ↦ Real.sqrt (q.vegDiff / q.evap) * ρDim (Real.sqrt (q.vegDiff / q.evap) * y))
      (fun x t ↦ q.yield * Real.sqrt (q.uptake / q.evap) *
        W (Real.sqrt (q.vegDiff / q.evap) * x) (t / q.evap))
      (fun x t ↦ Real.sqrt (q.uptake / q.evap) *
        N (Real.sqrt (q.vegDiff / q.evap) * x) (t / q.evap)) := by
  have hqPos : q.IsPos := hq
  rw [DimensionalParams.isPos_iff] at hq
  rcases hq with ⟨_, hL, hR, hJ, _, hD, _, _, _, _, _, _⟩
  set cX := Real.sqrt (q.vegDiff / q.evap)
  set cU := Real.sqrt (q.uptake / q.evap)
  set cUInv := Real.sqrt (q.evap / q.uptake)
  have hcX_pos : 0 < cX := Real.sqrt_pos.mpr (div_pos hD hL)
  have hcX_sq : cX ^ 2 = q.vegDiff / q.evap := Real.sq_sqrt (div_nonneg (le_of_lt hD) (le_of_lt hL))
  have hcU_sq : cU ^ 2 = q.uptake / q.evap := Real.sq_sqrt (div_nonneg (le_of_lt hR) (le_of_lt hL))
  have hcU_prod : cU * cUInv = 1 := by
    rw [← Real.sqrt_mul (div_nonneg (le_of_lt hR) (le_of_lt hL)),
      div_mul_div_cancel₀ (ne_of_gt hL), div_self (ne_of_gt hR), Real.sqrt_one]
  rw [isDimensionlessSolution_iff]
  intro x t
  obtain ⟨hWt, hNt⟩ := hsol (cX * x) (t / q.evap)
  refine ⟨?_, ?_⟩
  · have ht_lin : HasDerivAt (fun s : ℝ ↦ s / q.evap) (1 / q.evap) t := by
      simpa using (hasDerivAt_id t).div_const q.evap
    have hw_dt := (hWt.comp t ht_lin).const_mul (q.yield * cU)
    have hw_xx := second_deriv_rescale (hW1 (t / q.evap)) (hW2 (t / q.evap)) x
      (c := cX) (α := q.yield * cU)
    have hfn : (fun s ↦ q.yield * cU * W (cX * x) (s / q.evap)) =
        (fun y ↦ q.yield * cU * ((fun S ↦ W (cX * x) S) ∘ fun s ↦ s / q.evap) y) := rfl
    rw [hfn]
    convert hw_dt using 1
    rw [hw_xx, hcX_sq]
    have hsq : (cU * N (cX * x) (t / q.evap)) ^ 2 = cU ^ 2 * N (cX * x) (t / q.evap) ^ 2 := by
      ring
    rw [hsq, hcU_sq]
    simp only [nondimParams]
    field_simp [ne_of_gt hL, ne_of_gt hD, ne_of_gt hJ, ne_of_gt hR]
    ring
  · have ht_lin : HasDerivAt (fun s : ℝ ↦ s / q.evap) (1 / q.evap) t := by
      simpa using (hasDerivAt_id t).div_const q.evap
    have hn_dt := (hNt.comp t ht_lin).const_mul cU
    have hn_xx := second_deriv_rescale (hN1 (t / q.evap)) (hN2 (t / q.evap)) x
      (c := cX) (α := cU)
    have hnonloc :
        nonlocalWeightedDensity ρDim (fun Y ↦ N Y (t / q.evap)) (cX * x) =
          cUInv * nonlocalWeightedDensity (fun y ↦ cX * ρDim (cX * y))
            (fun y ↦ cU * N (cX * y) (t / q.evap)) x := by
      rw [nonlocalWeightedDensity_def, nonlocalWeightedDensity_def]
      have hcov :
          (∫ x' : ℝ, (cX * ρDim (cX * |x - x'|)) * (cU * N (cX * x') (t / q.evap))) =
            cU * ∫ X' : ℝ, ρDim |cX * x - X'| * N X' (t / q.evap) := by
        have h1 :
            (fun x' : ℝ ↦ (cX * ρDim (cX * |x - x'|)) * (cU * N (cX * x') (t / q.evap))) =
              (fun x' : ℝ ↦ (cU * cX) * (ρDim |cX * x - cX * x'| * N (cX * x') (t / q.evap))) := by
          ext x'
          have habs : cX * |x - x'| = |cX * x - cX * x'| := by
            rw [← mul_sub, abs_mul, abs_of_pos hcX_pos]
          rw [habs]; ring
        rw [h1, integral_const_mul]
        have hsubst := Measure.integral_comp_mul_left
          (fun X' : ℝ ↦ ρDim |cX * x - X'| * N X' (t / q.evap)) cX
        rw [hsubst, abs_inv, abs_of_pos hcX_pos, smul_eq_mul]
        field_simp [ne_of_gt hcX_pos]
      rw [hcov]
      calc
        ∫ X' : ℝ, ρDim |cX * x - X'| * N X' (t / q.evap)
            = 1 * ∫ X' : ℝ, ρDim |cX * x - X'| * N X' (t / q.evap) := (one_mul _).symm
        _ = (cUInv * cU) * ∫ X' : ℝ, ρDim |cX * x - X'| * N X' (t / q.evap) := by
            rw [mul_comm cUInv, hcU_prod]
        _ = cUInv * (cU * ∫ X' : ℝ, ρDim |cX * x - X'| * N X' (t / q.evap)) := by ring
    have hfn : (fun s ↦ cU * N (cX * x) (s / q.evap)) =
        (fun y ↦ cU * ((fun S ↦ N (cX * x) S) ∘ fun s ↦ s / q.evap) y) := rfl
    rw [hfn]
    convert hn_dt using 1
    rw [hn_xx, hcX_sq]
    have hsq : (cU * N (cX * x) (t / q.evap)) ^ 2 = cU ^ 2 * N (cX * x) (t / q.evap) ^ 2 := by
      ring
    rw [hsq, hcU_sq, hnonloc, dimGrazingResponse_eq_evap_mul hqPos]
    simp only [nondimParams]
    field_simp [ne_of_gt hL, ne_of_gt hD, ne_of_gt hJ, ne_of_gt hR]

/-- Homogeneous steady-state (HSS) algebraic equations for $(w, n)$:
$$a - w - w n^2 = 0, \qquad n (w n - m_0 - G(n)) = 0.$$ -/
def IsHomogeneousSteadyState (p : DimensionlessParams) (g : GrazingType) (w n : ℝ) : Prop :=
  p.a - w - w * n ^ 2 = 0 ∧ n * (w * n - p.m0 - grazingResponse p g n) = 0

/-- Unfolding equivalence for `IsHomogeneousSteadyState`. -/
theorem isHomogeneousSteadyState_iff (p : DimensionlessParams) (g : GrazingType) (w n : ℝ) :
    IsHomogeneousSteadyState p g w n ↔
      p.a - w - w * n ^ 2 = 0 ∧ n * (w * n - p.m0 - grazingResponse p g n) = 0 := by
  unfold IsHomogeneousSteadyState; rfl

/-- A spatially and temporally constant state $(w, n)$ solves the dimensionless PDE system for any
normalized kernel $\rho$ if and only if it is a homogeneous steady state. -/
theorem isDimensionlessSolution_const_iff {p : DimensionlessParams} {g : GrazingType}
    {ρ : ℝ → ℝ} (hρ : IsNormalizedKernel ρ) (w n : ℝ) :
    IsDimensionlessSolution p g ρ (fun _ _ ↦ w) (fun _ _ ↦ n) ↔
      IsHomogeneousSteadyState p g w n := by
  rw [isDimensionlessSolution_iff, isHomogeneousSteadyState_iff]
  constructor
  · intro hsol
    obtain ⟨hw, hn⟩ := hsol 0 0
    have hw0 : p.a - w - w * n ^ 2 + p.e * deriv (deriv (fun _ : ℝ ↦ w)) 0 = 0 :=
      hw.unique (hasDerivAt_const (0 : ℝ) w)
    have hn0 : w * n ^ 2 -
        (p.m0 + grazingResponse p g (nonlocalWeightedDensity ρ (fun _ ↦ n) 0)) * n +
        deriv (deriv (fun _ : ℝ ↦ n)) 0 = 0 :=
      hn.unique (hasDerivAt_const (0 : ℝ) n)
    simp only [deriv_const', mul_zero, add_zero] at hw0 hn0
    rw [nonlocalWeightedDensity_const hρ] at hn0
    refine ⟨hw0, ?_⟩
    linarith
  · rintro ⟨hw, hn⟩ x t
    have hdw : deriv (deriv (fun _ : ℝ ↦ w)) x = 0 := by simp [deriv_const']
    have hdn : deriv (deriv (fun _ : ℝ ↦ n)) x = 0 := by simp [deriv_const']
    refine ⟨?_, ?_⟩
    · have hval : p.a - w - w * n ^ 2 + p.e * deriv (deriv (fun _ : ℝ ↦ w)) x = 0 := by
        rw [hdw]; linarith
      rw [hval]
      exact hasDerivAt_const t w
    · have hval : w * n ^ 2 -
          (p.m0 + grazingResponse p g (nonlocalWeightedDensity ρ (fun _ ↦ n) x)) * n +
          deriv (deriv (fun _ : ℝ ↦ n)) x = 0 := by
        rw [hdn, nonlocalWeightedDensity_const hρ]
        linarith
      rw [hval]
      exact hasDerivAt_const t n

end Papers.arxiv_2206_06691
