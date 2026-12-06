module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Ju, Xiao Li, Zhonghua Qiao,
   "Stabilized Exponential-SAV Schemes Preserving Energy Dissipation Law and Maximum Bound
   Principle for The Allen–Cahn Type Equations", arXiv:2203.06829 (arXiv:2203.06829v2),
   https://arxiv.org/abs/2203.06829, DOI: https://doi.org/10.1007/s10915-022-01921-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous Allen–Cahn Equation, Energy Dissipation Law, and Maximum Bound Principle

Continuous mathematical foundation for the two-dimensional periodic Allen–Cahn reaction-diffusion
equation studied in Ju–Li–Qiao (`arXiv:2203.06829v2`): 2D periodic functions and differential
operators on $\Omega = (0, L)^2$ with periodic Green's first identity; classical solutions, exact
energy dissipation, and the parabolic maximum bound principle (both globally and on convex open
domains covering singular potentials); compact-interval $C^1$ norms, potential lower bound $C_*$,
and stabilized reaction bounds; and explicit Fourier-mode / double-well non-vacuity and sharpness
witnesses.

## Main declarations

- Periodic calculus & Green's identity: `IsPeriodic2D`,
  `partialX`, `partialY`, `partialXX`,
  `partialYY`, `continuousGrad`,
  `continuousLaplacian`, `boxIntegral`,
  `continuousL2NormSq`, `continuousL2Norm`,
  `boxIntegral_grad_mul_eq_neg_laplacian`.
- Continuous Allen–Cahn PDE, energy dissipation & MBP:
  `allenCahnPotentialEnergy`, `allenCahnEnergy`,
  `allenCahnSplitEnergy`, `savContinuousEnergy`,
  `IsClassicalAllenCahnSolution`,
  `hasDerivAt_allenCahnEnergy_on_open`,
  `hasDerivAt_allenCahnEnergy`,
  `deriv_allenCahnEnergy_le_zero`,
  `allenCahnEnergy_antitone_on_open`,
  `allenCahnEnergy_antitone`,
  `SatisfiesMBPCondition`,
  `continuous_allenCahn_mbp_on_interval`,
  `continuous_allenCahn_mbp`.
- Compact-interval norms, potential lower bound & nonlinear stabilization:
  `supNormIcc`, `derivSupNorm`, `c1NormIcc`,
  `potentialLowerBound`,
  `allenCahnPotentialEnergy_ge_neg_potentialLowerBound`,
  `abs_reaction_add_smul_le`,
  `abs_inv_dt_add_weight_reaction_le`.
- Non-vacuity & sharpness witnesses: `decayingMode2D`,
  `isClassicalAllenCahnSolution_decayingMode2D`,
  `decayingMode2D_energy_and_mbp`,
  `derivSupNorm_doubleWell_one`,
  `doubleWell_reaction_add_two_mul_abs_le`,
  `not_doubleWell_reaction_add_one_mul_abs_le`.

## Source correspondence

- `sESAV_MBP_rev1.tex`:
  Eq. (1.1) (`IsClassicalAllenCahnSolution`),
  Eq. (1.2) (`allenCahnPotentialEnergy`, `allenCahnEnergy`, `hasDerivAt_allenCahnEnergy_on_open`,
  `hasDerivAt_allenCahnEnergy`, `allenCahnEnergy_antitone_on_open`, `allenCahnEnergy_antitone`),
  Eq. (1.3) (`SatisfiesMBPCondition`), Eq. (1.4) (`continuous_allenCahn_mbp_on_interval`,
  `continuous_allenCahn_mbp`), Lemma 2 (`supNormIcc`, `derivSupNorm`, `c1NormIcc`,
  `abs_reaction_add_smul_le`, `abs_inv_dt_add_weight_reaction_le`),
  Eq. (2.4) (`allenCahnSplitEnergy`), and Section 3 lines 566–575 (`potentialLowerBound`,
  `allenCahnPotentialEnergy_ge_neg_potentialLowerBound`, `savContinuousEnergy`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_06829

open MeasureTheory Set Filter
open scoped Topology Interval

/-! ### 1. Two-Dimensional Periodic Functions and Differential Operators -/

section PeriodicCalculus

/-- A scalar function $\varphi : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is $L$-periodic in
both spatial coordinates if $\varphi(x + L, y) = \varphi(x, y)$ and
$\varphi(x, y + L) = \varphi(x, y)$ for all $x, y \in \mathbb{R}$. -/
@[expose]
def IsPeriodic2D (L : ℝ) (φ : ℝ × ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, φ (x + L, y) = φ (x, y) ∧ φ (x, y + L) = φ (x, y)

/-- Definitional characterization of `IsPeriodic2D`. -/
theorem isPeriodic2D_def (L : ℝ) (φ : ℝ × ℝ → ℝ) :
    IsPeriodic2D L φ ↔ ∀ x y : ℝ, φ (x + L, y) = φ (x, y) ∧ φ (x, y + L) = φ (x, y) :=
  Iff.rfl

/-- First-coordinate periodicity identity for an `IsPeriodic2D` function. -/
theorem IsPeriodic2D.add_left {L : ℝ} {φ : ℝ × ℝ → ℝ} (hφ : IsPeriodic2D L φ) (x y : ℝ) :
    φ (x + L, y) = φ (x, y) := (hφ x y).1

/-- Second-coordinate periodicity identity for an `IsPeriodic2D` function. -/
theorem IsPeriodic2D.add_right {L : ℝ} {φ : ℝ × ℝ → ℝ} (hφ : IsPeriodic2D L φ) (x y : ℝ) :
    φ (x, y + L) = φ (x, y) := (hφ x y).2

/-- The zero function on $\mathbb{R} \times \mathbb{R}$ is $L$-periodic for every $L$. -/
@[simp] theorem IsPeriodic2D.zero (L : ℝ) : IsPeriodic2D L 0 := fun _ _ ↦ ⟨rfl, rfl⟩

/-- Any constant function on $\mathbb{R} \times \mathbb{R}$ is $L$-periodic for every $L$. -/
@[simp] theorem IsPeriodic2D.const (L c : ℝ) : IsPeriodic2D L (fun _ ↦ c) := fun _ _ ↦ ⟨rfl, rfl⟩

/-- Pointwise addition preserves `IsPeriodic2D`. -/
theorem IsPeriodic2D.add {L : ℝ} {φ ψ : ℝ × ℝ → ℝ}
    (hφ : IsPeriodic2D L φ) (hψ : IsPeriodic2D L ψ) : IsPeriodic2D L (φ + ψ) :=
  fun x y ↦ ⟨congrArg₂ (· + ·) (hφ x y).1 (hψ x y).1, congrArg₂ (· + ·) (hφ x y).2 (hψ x y).2⟩

/-- Pointwise subtraction preserves `IsPeriodic2D`. -/
theorem IsPeriodic2D.sub {L : ℝ} {φ ψ : ℝ × ℝ → ℝ}
    (hφ : IsPeriodic2D L φ) (hψ : IsPeriodic2D L ψ) : IsPeriodic2D L (φ - ψ) :=
  fun x y ↦ ⟨congrArg₂ (· - ·) (hφ x y).1 (hψ x y).1, congrArg₂ (· - ·) (hφ x y).2 (hψ x y).2⟩

/-- Pointwise negation preserves `IsPeriodic2D`. -/
theorem IsPeriodic2D.neg {L : ℝ} {φ : ℝ × ℝ → ℝ} (hφ : IsPeriodic2D L φ) : IsPeriodic2D L (-φ) :=
  fun x y ↦ ⟨congrArg Neg.neg (hφ x y).1, congrArg Neg.neg (hφ x y).2⟩

/-- Scalar multiplication preserves `IsPeriodic2D`. -/
theorem IsPeriodic2D.smul {L : ℝ} {φ : ℝ × ℝ → ℝ} (c : ℝ) (hφ : IsPeriodic2D L φ) :
    IsPeriodic2D L (c • φ) :=
  fun x y ↦ ⟨congrArg (c * ·) (hφ x y).1, congrArg (c * ·) (hφ x y).2⟩

/-- Pointwise multiplication preserves `IsPeriodic2D`. -/
theorem IsPeriodic2D.mul {L : ℝ} {φ ψ : ℝ × ℝ → ℝ}
    (hφ : IsPeriodic2D L φ) (hψ : IsPeriodic2D L ψ) : IsPeriodic2D L (φ * ψ) :=
  fun x y ↦ ⟨congrArg₂ (· * ·) (hφ x y).1 (hψ x y).1, congrArg₂ (· * ·) (hφ x y).2 (hψ x y).2⟩

/-- Post-composition with any scalar map $g : \mathbb{R} \to \mathbb{R}$ preserves
`IsPeriodic2D`. -/
theorem IsPeriodic2D.comp {L : ℝ} {φ : ℝ × ℝ → ℝ} (g : ℝ → ℝ) (hφ : IsPeriodic2D L φ) :
    IsPeriodic2D L (fun p ↦ g (φ p)) :=
  fun x y ↦ ⟨congrArg g (hφ x y).1, congrArg g (hφ x y).2⟩

/-- Integer-lattice shift invariance $\varphi(x + m L, y + n L) = \varphi(x, y)$ for any
`IsPeriodic2D L φ` and $m, n \in \mathbb{Z}$. -/
theorem IsPeriodic2D.add_int_mul {L : ℝ} {φ : ℝ × ℝ → ℝ}
    (hφ : IsPeriodic2D L φ) (x y : ℝ) (m n : ℤ) :
    φ (x + m * L, y + n * L) = φ (x, y) := by
  have hx : Function.Periodic (fun z ↦ φ (z, y + n * L)) L := fun z ↦ (hφ z (y + n * L)).1
  have hy : Function.Periodic (fun w ↦ φ (x, w)) L := fun w ↦ (hφ x w).2
  exact (hx.int_mul m x).trans (hy.int_mul n y)

/-- Fundamental-domain reduction: if $0 < L$ and $\varphi$ is $L$-periodic in both coordinates,
every value $\varphi(p)$ is attained at some point $q \in [0, L] \times [0, L]$. -/
theorem IsPeriodic2D.exists_mem_Icc {L : ℝ} {φ : ℝ × ℝ → ℝ}
    (hφ : IsPeriodic2D L φ) (hL : 0 < L) (p : ℝ × ℝ) :
    ∃ q ∈ Set.Icc 0 L ×ˢ Set.Icc 0 L, φ q = φ p := by
  let m : ℤ := ⌊p.1 / L⌋
  let n : ℤ := ⌊p.2 / L⌋
  refine ⟨(p.1 - m * L, p.2 - n * L), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · linarith [(le_div_iff₀ hL).mp (Int.floor_le (p.1 / L))]
  · linarith [(div_lt_iff₀ hL).mp (Int.lt_floor_add_one (p.1 / L))]
  · linarith [(le_div_iff₀ hL).mp (Int.floor_le (p.2 / L))]
  · linarith [(div_lt_iff₀ hL).mp (Int.lt_floor_add_one (p.2 / L))]
  · simpa only [sub_add_cancel] using (hφ.add_int_mul (p.1 - m * L) (p.2 - n * L) m n).symm

/-- First-coordinate partial derivative $\partial_x \varphi(p)$ via the 1D slice derivative. -/
@[expose]
noncomputable def partialX (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ φ (x, p.2)) p.1

/-- Definitional unfolding of `partialX`. -/
theorem partialX_def (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX φ p = deriv (fun x ↦ φ (x, p.2)) p.1 := rfl

/-- Second-coordinate partial derivative $\partial_y \varphi(p)$ via the 1D slice derivative. -/
@[expose]
noncomputable def partialY (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y ↦ φ (p.1, y)) p.2

/-- Definitional unfolding of `partialY`. -/
theorem partialY_def (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialY φ p = deriv (fun y ↦ φ (p.1, y)) p.2 := rfl

/-- Second-order first-coordinate partial derivative $\partial_{xx} \varphi(p)$. -/
@[expose]
noncomputable def partialXX (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ partialX φ (x, p.2)) p.1

/-- Definitional unfolding of `partialXX`. -/
theorem partialXX_def (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialXX φ p = deriv (fun x ↦ partialX φ (x, p.2)) p.1 := rfl

/-- Second-order second-coordinate partial derivative $\partial_{yy} \varphi(p)$. -/
@[expose]
noncomputable def partialYY (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y ↦ partialY φ (p.1, y)) p.2

/-- Definitional unfolding of `partialYY`. -/
theorem partialYY_def (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialYY φ p = deriv (fun y ↦ partialY φ (p.1, y)) p.2 := rfl

/-- Continuous spatial gradient $\nabla \varphi(p) = (\partial_x \varphi(p),
\partial_y \varphi(p))$. -/
@[expose]
noncomputable def continuousGrad (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (partialX φ p, partialY φ p)

/-- Definitional unfolding of `continuousGrad`. -/
theorem continuousGrad_def (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    continuousGrad φ p = (partialX φ p, partialY φ p) := rfl
@[simp, grind =] theorem continuousGrad_fst (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (continuousGrad φ p).1 = partialX φ p := rfl
@[simp, grind =] theorem continuousGrad_snd (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (continuousGrad φ p).2 = partialY φ p := rfl

/-- Continuous two-dimensional Laplacian
$\Delta \varphi(p) = \partial_{xx} \varphi(p) + \partial_{yy} \varphi(p)$. -/
@[expose]
noncomputable def continuousLaplacian (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialXX φ p + partialYY φ p

/-- Definitional unfolding of `continuousLaplacian`. -/
theorem continuousLaplacian_def (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    continuousLaplacian φ p = partialXX φ p + partialYY φ p := rfl
@[simp] theorem partialX_const (c : ℝ) (p : ℝ × ℝ) : partialX (fun _ ↦ c) p = 0 := by
  simp [partialX]
@[simp] theorem partialY_const (c : ℝ) (p : ℝ × ℝ) : partialY (fun _ ↦ c) p = 0 := by
  simp [partialY]
@[simp] theorem partialXX_const (c : ℝ) (p : ℝ × ℝ) : partialXX (fun _ ↦ c) p = 0 := by
  simp [partialXX]
@[simp] theorem partialYY_const (c : ℝ) (p : ℝ × ℝ) : partialYY (fun _ ↦ c) p = 0 := by
  simp [partialYY]
@[simp] theorem continuousLaplacian_const (c : ℝ) (p : ℝ × ℝ) :
    continuousLaplacian (fun _ ↦ c) p = 0 := by simp [continuousLaplacian]
@[simp, grind =] theorem partialX_zero (p : ℝ × ℝ) : partialX (0 : ℝ × ℝ → ℝ) p = 0 :=
  partialX_const 0 p
@[simp, grind =] theorem partialY_zero (p : ℝ × ℝ) : partialY (0 : ℝ × ℝ → ℝ) p = 0 :=
  partialY_const 0 p
@[simp, grind =] theorem continuousLaplacian_zero (p : ℝ × ℝ) :
    continuousLaplacian (0 : ℝ × ℝ → ℝ) p = 0 := continuousLaplacian_const 0 p
@[simp, grind =] theorem partialX_neg (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX (-φ) p = -partialX φ p := by
  change deriv (-(fun x ↦ φ (x, p.2))) p.1 = -deriv (fun x ↦ φ (x, p.2)) p.1; exact deriv.neg
@[simp, grind =] theorem partialY_neg (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialY (-φ) p = -partialY φ p := by
  change deriv (-(fun y ↦ φ (p.1, y))) p.2 = -deriv (fun y ↦ φ (p.1, y)) p.2; exact deriv.neg
@[simp, grind =] theorem partialXX_neg (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialXX (-φ) p = -partialXX φ p := by simp only [partialXX, partialX_neg]; exact deriv.neg
@[simp, grind =] theorem partialYY_neg (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialYY (-φ) p = -partialYY φ p := by simp only [partialYY, partialY_neg]; exact deriv.neg
@[simp, grind =] theorem continuousLaplacian_neg (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    continuousLaplacian (-φ) p = -continuousLaplacian φ p := by
  simp only [continuousLaplacian, partialXX_neg, partialYY_neg]; ring

/-- `partialX` preserves `IsPeriodic2D`. -/
theorem IsPeriodic2D.partialX {L : ℝ} {φ : ℝ × ℝ → ℝ} (hφ : IsPeriodic2D L φ) :
    IsPeriodic2D L (partialX φ) := by
  intro x y; constructor
  · simp only [Papers.arxiv_2203_06829.partialX, ← deriv_comp_add_const (fun z ↦ φ (z, y)) L x]
    exact congrArg (deriv · x) (funext fun z ↦ (hφ z y).1)
  · simp only [Papers.arxiv_2203_06829.partialX]
    exact congrArg (deriv · x) (funext fun z ↦ (hφ z y).2)

/-- `partialY` preserves `IsPeriodic2D`. -/
theorem IsPeriodic2D.partialY {L : ℝ} {φ : ℝ × ℝ → ℝ} (hφ : IsPeriodic2D L φ) :
    IsPeriodic2D L (partialY φ) := by
  intro x y; constructor
  · simp only [Papers.arxiv_2203_06829.partialY]
    exact congrArg (deriv · y) (funext fun z ↦ (hφ x z).1)
  · simp only [Papers.arxiv_2203_06829.partialY, ← deriv_comp_add_const (fun z ↦ φ (x, z)) L y]
    exact congrArg (deriv · y) (funext fun z ↦ (hφ x z).2)

/-- `partialXX` preserves `IsPeriodic2D`. -/
theorem IsPeriodic2D.partialXX {L : ℝ} {φ : ℝ × ℝ → ℝ} (hφ : IsPeriodic2D L φ) :
    IsPeriodic2D L (partialXX φ) := hφ.partialX.partialX

/-- `partialYY` preserves `IsPeriodic2D`. -/
theorem IsPeriodic2D.partialYY {L : ℝ} {φ : ℝ × ℝ → ℝ} (hφ : IsPeriodic2D L φ) :
    IsPeriodic2D L (partialYY φ) := hφ.partialY.partialY

/-- `continuousLaplacian` preserves `IsPeriodic2D`. -/
theorem IsPeriodic2D.continuousLaplacian {L : ℝ} {φ : ℝ × ℝ → ℝ} (hφ : IsPeriodic2D L φ) :
    IsPeriodic2D L (continuousLaplacian φ) := hφ.partialXX.add hφ.partialYY
private lemma hasDerivAt_slice_fst {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hφ : DifferentiableAt ℝ φ p) :
    HasDerivAt (fun x ↦ φ (x, p.2)) (fderiv ℝ φ p (1, 0)) p.1 :=
  (hφ.hasFDerivAt : HasFDerivAt φ _ (p.1, p.2)).comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
private lemma hasDerivAt_slice_snd {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hφ : DifferentiableAt ℝ φ p) :
    HasDerivAt (fun y ↦ φ (p.1, y)) (fderiv ℝ φ p (0, 1)) p.2 :=
  (hφ.hasFDerivAt : HasFDerivAt φ _ (p.1, p.2)).comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
private lemma hasDerivAt_partialX {φ : ℝ × ℝ → ℝ} (hφ : Differentiable ℝ φ) (p : ℝ × ℝ) :
    HasDerivAt (fun x ↦ φ (x, p.2)) (partialX φ p) p.1 := by
  rw [partialX_def, (hasDerivAt_slice_fst (hφ p)).deriv]; exact hasDerivAt_slice_fst (hφ p)
private lemma hasDerivAt_partialY {φ : ℝ × ℝ → ℝ} (hφ : Differentiable ℝ φ) (p : ℝ × ℝ) :
    HasDerivAt (fun y ↦ φ (p.1, y)) (partialY φ p) p.2 := by
  rw [partialY_def, (hasDerivAt_slice_snd (hφ p)).deriv]; exact hasDerivAt_slice_snd (hφ p)

/-- If $\varphi \in C^{n+1}(\mathbb{R}^2)$, then $\partial_x \varphi \in C^n(\mathbb{R}^2)$. -/
theorem contDiff_partialX_of_succ {n : ℕ} {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ((n + 1 : ℕ)) φ) : ContDiff ℝ (n : ℕ) (partialX φ) := by
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have heq : partialX φ = fun p ↦ (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)))
      (fderiv ℝ φ p) := funext fun p ↦ (hasDerivAt_slice_fst (hdiff p)).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
    (hφ.fderiv_right (m := (n : ℕ)) le_rfl)

/-- If $\varphi \in C^{n+1}(\mathbb{R}^2)$, then $\partial_y \varphi \in C^n(\mathbb{R}^2)$. -/
theorem contDiff_partialY_of_succ {n : ℕ} {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ((n + 1 : ℕ)) φ) : ContDiff ℝ (n : ℕ) (partialY φ) := by
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have heq : partialY φ = fun p ↦ (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ)))
      (fderiv ℝ φ p) := funext fun p ↦ (hasDerivAt_slice_snd (hdiff p)).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
    (hφ.fderiv_right (m := (n : ℕ)) le_rfl)

/-- If $\varphi \in C^1(\mathbb{R}^2)$, then $\partial_x \varphi$ is continuous. -/
theorem Continuous.partialX_of_contDiff {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (partialX φ) :=
  contDiff_zero.mp (contDiff_partialX_of_succ (n := 0) (by simpa using hφ))

/-- If $\varphi \in C^1(\mathbb{R}^2)$, then $\partial_y \varphi$ is continuous. -/
theorem Continuous.partialY_of_contDiff {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (partialY φ) :=
  contDiff_zero.mp (contDiff_partialY_of_succ (n := 0) (by simpa using hφ))

/-- If $\varphi \in C^2(\mathbb{R}^2)$, then $\partial_{xx} \varphi$ is continuous. -/
theorem Continuous.partialXX_of_contDiff {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (partialXX φ) :=
  Continuous.partialX_of_contDiff
    (by simpa using contDiff_partialX_of_succ (n := 1) (by simpa using hφ))

/-- If $\varphi \in C^2(\mathbb{R}^2)$, then $\partial_{yy} \varphi$ is continuous. -/
theorem Continuous.partialYY_of_contDiff {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (partialYY φ) :=
  Continuous.partialY_of_contDiff
    (by simpa using contDiff_partialY_of_succ (n := 1) (by simpa using hφ))

/-- If $\varphi \in C^2(\mathbb{R}^2)$, then $\Delta \varphi$ is continuous. -/
theorem Continuous.continuousLaplacian_of_contDiff {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (continuousLaplacian φ) :=
  (Continuous.partialXX_of_contDiff hφ).add (Continuous.partialYY_of_contDiff hφ)

/-- Iterated box integral $\int_0^L \int_0^L \varphi(x, y)\, \mathrm{d}y\, \mathrm{d}x$ over
$\Omega = (0, L)^2$. -/
@[expose]
noncomputable def boxIntegral (L : ℝ) (φ : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, φ (x, y)

/-- Definitional unfolding of `boxIntegral`. -/
theorem boxIntegral_def (L : ℝ) (φ : ℝ × ℝ → ℝ) :
    boxIntegral L φ = ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, φ (x, y) := rfl

/-- Continuous squared $L^2(\Omega)$ norm $\int_0^L \int_0^L \varphi(x, y)^2\, \mathrm{d}y\,
\mathrm{d}x$. -/
@[expose]
noncomputable def continuousL2NormSq (L : ℝ) (φ : ℝ × ℝ → ℝ) : ℝ :=
  boxIntegral L (fun p ↦ (φ p) ^ 2)

/-- Definitional unfolding of `continuousL2NormSq`. -/
theorem continuousL2NormSq_def (L : ℝ) (φ : ℝ × ℝ → ℝ) :
    continuousL2NormSq L φ = boxIntegral L (fun p ↦ (φ p) ^ 2) := rfl

/-- Continuous $L^2(\Omega)$ norm $\sqrt{\|\varphi\|_{L^2(\Omega)}^2}$. -/
@[expose]
noncomputable def continuousL2Norm (L : ℝ) (φ : ℝ × ℝ → ℝ) : ℝ :=
  Real.sqrt (continuousL2NormSq L φ)

/-- Definitional unfolding of `continuousL2Norm`. -/
theorem continuousL2Norm_def (L : ℝ) (φ : ℝ × ℝ → ℝ) :
    continuousL2Norm L φ = Real.sqrt (continuousL2NormSq L φ) := rfl

/-- The box integral of a constant $c$ over $(0, L)^2$ equals $L^2 c$. -/
@[simp] theorem boxIntegral_const (L c : ℝ) :
    boxIntegral L (fun _ ↦ c) = L ^ 2 * c := by
  simp only [boxIntegral, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
@[simp, grind =] theorem boxIntegral_zero (L : ℝ) : boxIntegral L 0 = 0 := by
  change boxIntegral L (fun _ ↦ 0) = 0; simp
@[simp, grind =] theorem continuousL2NormSq_zero (L : ℝ) : continuousL2NormSq L 0 = 0 := by
  simp [continuousL2NormSq]
@[simp, grind =] theorem continuousL2Norm_zero (L : ℝ) : continuousL2Norm L 0 = 0 := by
  simp [continuousL2Norm]

/-- Nonnegativity of `continuousL2NormSq` for $0 \le L$. -/
theorem continuousL2NormSq_nonneg {L : ℝ} (hL : 0 ≤ L) (φ : ℝ × ℝ → ℝ) :
    0 ≤ continuousL2NormSq L φ := by
  rw [continuousL2NormSq_def, boxIntegral_def]
  exact intervalIntegral.integral_nonneg hL fun x _ ↦
    intervalIntegral.integral_nonneg hL fun y _ ↦ sq_nonneg (φ (x, y))

/-- Nonnegativity of `continuousL2Norm`. -/
theorem continuousL2Norm_nonneg (L : ℝ) (φ : ℝ × ℝ → ℝ) : 0 ≤ continuousL2Norm L φ :=
  Real.sqrt_nonneg _

/-- Linearity of `boxIntegral` under scalar multiplication. -/
theorem boxIntegral_const_mul (L c : ℝ) (φ : ℝ × ℝ → ℝ) :
    boxIntegral L (fun p ↦ c * φ p) = c * boxIntegral L φ := by
  simp only [boxIntegral, intervalIntegral.integral_const_mul]

/-- Negation of `boxIntegral`. -/
@[simp, grind =] theorem boxIntegral_neg (L : ℝ) (φ : ℝ × ℝ → ℝ) :
    boxIntegral L (-φ) = -boxIntegral L φ := by
  change (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, -φ (x, y)) = _
  simp only [intervalIntegral.integral_neg]; rfl

/-- Linearity of `boxIntegral` under addition for continuous integrands. -/
theorem boxIntegral_add (L : ℝ) {φ ψ : ℝ × ℝ → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) :
    boxIntegral L (fun p ↦ φ p + ψ p) = boxIntegral L φ + boxIntegral L ψ := by
  simp only [boxIntegral]
  have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..L, (φ (x, y) + ψ (x, y))) =
      (∫ y in (0 : ℝ)..L, φ (x, y)) + ∫ y in (0 : ℝ)..L, ψ (x, y) := fun x ↦
    intervalIntegral.integral_add
      ((hφ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 L)
      ((hψ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 L)
  simp_rw [hinner]
  have hφ_int : Continuous fun x ↦ ∫ y in (0 : ℝ)..L, φ (x, y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ φ (x, y)) hφ 0 L
  have hψ_int : Continuous fun x ↦ ∫ y in (0 : ℝ)..L, ψ (x, y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ ψ (x, y)) hψ 0 L
  exact intervalIntegral.integral_add (hφ_int.intervalIntegrable 0 L)
    (hψ_int.intervalIntegrable 0 L)

/-- Monotonicity of `boxIntegral` for continuous integrands when $0 \le L$. -/
theorem boxIntegral_mono {L : ℝ} (hL : 0 ≤ L) {φ ψ : ℝ × ℝ → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (hle : ∀ p ∈ Set.Icc 0 L ×ˢ Set.Icc 0 L, φ p ≤ ψ p) :
    boxIntegral L φ ≤ boxIntegral L ψ := by
  simp only [boxIntegral]
  have hφ_int : Continuous fun x ↦ ∫ y in (0 : ℝ)..L, φ (x, y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ φ (x, y)) hφ 0 L
  have hψ_int : Continuous fun x ↦ ∫ y in (0 : ℝ)..L, ψ (x, y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ ψ (x, y)) hψ 0 L
  refine intervalIntegral.integral_mono_on hL (hφ_int.intervalIntegrable 0 L)
    (hψ_int.intervalIntegrable 0 L) fun x hx ↦ ?_
  exact intervalIntegral.integral_mono_on hL
    ((hφ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 L)
    ((hψ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 L)
    fun y hy ↦ hle (x, y) ⟨hx, hy⟩

/-- Fubini swap of coordinates in `boxIntegral` for continuous integrands. -/
theorem boxIntegral_swap (L : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) :
    (∫ y in (0 : ℝ)..L, ∫ x in (0 : ℝ)..L, φ (x, y)) = boxIntegral L φ := by
  rw [boxIntegral_def]
  symm
  exact intervalIntegral_intervalIntegral_swap (F := fun x y ↦ φ (x, y))
    ((hφ.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))

/-- **Two-dimensional periodic Green's first identity**: for $u \in C^2(\mathbb{R}^2)$,
$v \in C^1(\mathbb{R}^2)$, and $L$-periodic $u, v$,
$$\int_\Omega \nabla u \cdot \nabla v\, \mathrm{d}\mathbf{x}
  = - \int_\Omega (\Delta u) v\, \mathrm{d}\mathbf{x}.$$ -/
theorem boxIntegral_grad_mul_eq_neg_laplacian {L : ℝ} {u v : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v)
    (hu_per : IsPeriodic2D L u) (hv_per : IsPeriodic2D L v) :
    boxIntegral L (fun p ↦ partialX u p * partialX v p + partialY u p * partialY v p) =
      -boxIntegral L (fun p ↦ continuousLaplacian u p * v p) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_cast)
  have hux_diff : Differentiable ℝ (partialX u) :=
    (contDiff_partialX_of_succ (n := 1) (by simpa using hu)).differentiable (by simp)
  have huy_diff : Differentiable ℝ (partialY u) :=
    (contDiff_partialY_of_succ (n := 1) (by simpa using hu)).differentiable (by simp)
  have hv_diff : Differentiable ℝ v := hv.differentiable (by simp)
  have hux_cont : Continuous (partialX u) := Continuous.partialX_of_contDiff hu1
  have huy_cont : Continuous (partialY u) := Continuous.partialY_of_contDiff hu1
  have hvx_cont : Continuous (partialX v) := Continuous.partialX_of_contDiff hv
  have hvy_cont : Continuous (partialY v) := Continuous.partialY_of_contDiff hv
  have huxx_cont : Continuous (partialXX u) := Continuous.partialXX_of_contDiff hu
  have huyy_cont : Continuous (partialYY u) := Continuous.partialYY_of_contDiff hu
  have hv_cont : Continuous v := hv.continuous
  have hux_per : IsPeriodic2D L (partialX u) := hu_per.partialX
  have huy_per : IsPeriodic2D L (partialY u) := hu_per.partialY
  rw [boxIntegral_add L (φ := fun p ↦ partialX u p * partialX v p)
    (ψ := fun p ↦ partialY u p * partialY v p)
    (hux_cont.mul hvx_cont) (huy_cont.mul hvy_cont)]
  have hx_ibp : ∀ y : ℝ,
      (∫ x in (0 : ℝ)..L, partialX u (x, y) * partialX v (x, y)) =
        -(∫ x in (0 : ℝ)..L, partialXX u (x, y) * v (x, y)) := by
    intro y
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := L)
      (u := fun x ↦ partialX u (x, y)) (u' := fun x ↦ partialXX u (x, y))
      (v := fun x ↦ v (x, y)) (v' := fun x ↦ partialX v (x, y))
      (fun x _ ↦ hasDerivAt_partialX hux_diff (x, y))
      (fun x _ ↦ hasDerivAt_partialX hv_diff (x, y))
      ((huxx_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 L)
      ((hvx_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 L)
    have h1 : partialX u (L, y) = partialX u (0, y) := by simpa using (hux_per 0 y).1
    have h2 : v (L, y) = v (0, y) := by simpa using (hv_per 0 y).1
    have hbdry : partialX u (L, y) * v (L, y) = partialX u (0, y) * v (0, y) := by rw [h1, h2]
    linarith
  have hy_ibp : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..L, partialY u (x, y) * partialY v (x, y)) =
        -(∫ y in (0 : ℝ)..L, partialYY u (x, y) * v (x, y)) := by
    intro x
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := L)
      (u := fun y ↦ partialY u (x, y)) (u' := fun y ↦ partialYY u (x, y))
      (v := fun y ↦ v (x, y)) (v' := fun y ↦ partialY v (x, y))
      (fun y _ ↦ hasDerivAt_partialY huy_diff (x, y))
      (fun y _ ↦ hasDerivAt_partialY hv_diff (x, y))
      ((huyy_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 L)
      ((hvy_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 L)
    have h1 : partialY u (x, L) = partialY u (x, 0) := by simpa using (huy_per x 0).2
    have h2 : v (x, L) = v (x, 0) := by simpa using (hv_per x 0).2
    have hbdry : partialY u (x, L) * v (x, L) = partialY u (x, 0) * v (x, 0) := by rw [h1, h2]
    linarith
  have hx_term : boxIntegral L (fun p ↦ partialX u p * partialX v p) =
      -boxIntegral L (fun p ↦ partialXX u p * v p) := by
    rw [← boxIntegral_swap L (φ := fun p ↦ partialX u p * partialX v p) (hux_cont.mul hvx_cont)]
    simp_rw [hx_ibp, intervalIntegral.integral_neg]
    rw [boxIntegral_swap L (φ := fun p ↦ partialXX u p * v p) (huxx_cont.mul hv_cont)]
  have hy_term : boxIntegral L (fun p ↦ partialY u p * partialY v p) =
      -boxIntegral L (fun p ↦ partialYY u p * v p) := by
    simp only [boxIntegral]; simp_rw [hy_ibp, intervalIntegral.integral_neg]
  have hrhs : boxIntegral L (fun p ↦ continuousLaplacian u p * v p) =
      boxIntegral L (fun p ↦ partialXX u p * v p) +
        boxIntegral L (fun p ↦ partialYY u p * v p) := by
    have hdist : (fun p ↦ continuousLaplacian u p * v p) =
        (fun p ↦ partialXX u p * v p + partialYY u p * v p) :=
      funext fun p ↦ by simp only [continuousLaplacian]; ring
    rw [hdist, boxIntegral_add L (φ := fun p ↦ partialXX u p * v p)
      (ψ := fun p ↦ partialYY u p * v p) (huxx_cont.mul hv_cont) (huyy_cont.mul hv_cont)]
  rw [hx_term, hy_term, hrhs]; ring

end PeriodicCalculus

/-! ### 2. Continuous Allen–Cahn Equation, Energy Dissipation, and Parabolic MBP -/

section ContinuousAllenCahn

/-- Nonlinear potential energy functional $E_1(\varphi) = \int_\Omega F(\varphi(\mathbf{x}))\,
\mathrm{d}\mathbf{x}$ on $\Omega = (0, L)^2$. -/
@[expose]
noncomputable def allenCahnPotentialEnergy (L : ℝ) (F : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) : ℝ :=
  boxIntegral L (fun p ↦ F (φ p))

/-- Definitional unfolding of `allenCahnPotentialEnergy`. -/
theorem allenCahnPotentialEnergy_def (L : ℝ) (F : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) :
    allenCahnPotentialEnergy L F φ = boxIntegral L (fun p ↦ F (φ p)) := rfl

/-- Total Ginzburg–Landau / Allen–Cahn free-energy functional
$$E(\varphi) = \frac{\varepsilon^2}{2} \int_\Omega |\nabla \varphi|^2\, \mathrm{d}\mathbf{x}
  + \int_\Omega F(\varphi)\, \mathrm{d}\mathbf{x}.$$ -/
@[expose]
noncomputable def allenCahnEnergy (L ε : ℝ) (F : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) : ℝ :=
  (ε ^ 2 / 2) * boxIntegral L (fun p ↦ (partialX φ p) ^ 2 + (partialY φ p) ^ 2) +
    allenCahnPotentialEnergy L F φ

/-- Definitional unfolding of `allenCahnEnergy`. -/
theorem allenCahnEnergy_def (L ε : ℝ) (F : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) :
    allenCahnEnergy L ε F φ =
      (ε ^ 2 / 2) * boxIntegral L (fun p ↦ (partialX φ p) ^ 2 + (partialY φ p) ^ 2) +
        allenCahnPotentialEnergy L F φ := rfl

/-- Stabilized split potential energy
$E_2(\varphi) = \int_\Omega \left(F(\varphi) - \frac{\kappa}{2} \varphi^2\right)
\mathrm{d}\mathbf{x}$ used in classic SAV and ESAV reformulations. -/
@[expose]
noncomputable def allenCahnSplitEnergy (L κ : ℝ) (F : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) : ℝ :=
  boxIntegral L (fun p ↦ F (φ p) - (κ / 2) * (φ p) ^ 2)

/-- Definitional unfolding of `allenCahnSplitEnergy`. -/
theorem allenCahnSplitEnergy_def (L κ : ℝ) (F : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) :
    allenCahnSplitEnergy L κ F φ =
      boxIntegral L (fun p ↦ F (φ p) - (κ / 2) * (φ p) ^ 2) := rfl

/-- Continuous auxiliary-variable modified energy
$\widehat{E}(\varphi, s) = \frac{\varepsilon^2}{2} \|\nabla \varphi\|_{L^2(\Omega)}^2 + s$,
which coincides with `allenCahnEnergy` when $s = E_1(\varphi)$. -/
@[expose]
noncomputable def savContinuousEnergy (L ε : ℝ) (φ : ℝ × ℝ → ℝ) (s : ℝ) : ℝ :=
  (ε ^ 2 / 2) * boxIntegral L (fun p ↦ (partialX φ p) ^ 2 + (partialY φ p) ^ 2) + s

/-- Definitional unfolding of `savContinuousEnergy`. -/
theorem savContinuousEnergy_def (L ε : ℝ) (φ : ℝ × ℝ → ℝ) (s : ℝ) :
    savContinuousEnergy L ε φ s =
      (ε ^ 2 / 2) * boxIntegral L (fun p ↦ (partialX φ p) ^ 2 + (partialY φ p) ^ 2) + s := rfl

/-- Consistency identity $\widehat{E}(\varphi, E_1(\varphi)) = E(\varphi)$. -/
@[simp, grind =] theorem savContinuousEnergy_potentialEnergy
    (L ε : ℝ) (F : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) :
    savContinuousEnergy L ε φ (allenCahnPotentialEnergy L F φ) = allenCahnEnergy L ε F φ := rfl

/-- Classical $L$-periodic solution $u : \mathbb{R} \to \mathbb{R} \times \mathbb{R} \to
\mathbb{R}$ of the two-dimensional Allen–Cahn equation
$u_t = \varepsilon^2 \Delta u + f(u)$ on $(0, T] \times \Omega$ with initial datum `uInit`. -/
structure IsClassicalAllenCahnSolution (L T ε : ℝ) (f : ℝ → ℝ)
    (uInit : ℝ × ℝ → ℝ) (u : ℝ → ℝ × ℝ → ℝ) : Prop where
  /-- Joint $C^2$ regularity in time and space. -/
  contDiff : ContDiff ℝ 2 (Function.uncurry u)
  /-- Spatial $L$-periodicity at every time $t \in [0, T]$. -/
  periodic : ∀ t ∈ Set.Icc 0 T, IsPeriodic2D L (u t)
  /-- Initial condition $u(0, p) = u_{\mathrm{init}}(p)$ on $\mathbb{R}^2$. -/
  init : ∀ p : ℝ × ℝ, u 0 p = uInit p
  /-- Pointwise Allen–Cahn PDE on $(0, T] \times \mathbb{R}^2$. -/
  pde : ∀ t ∈ Set.Ioc 0 T, ∀ p : ℝ × ℝ,
    deriv (fun s ↦ u s p) t = ε ^ 2 * continuousLaplacian (u t) p + f (u t p)
private lemma continuousOn_inner_uIcc {L : ℝ} {H : ℝ × ℝ → ℝ}
    (hH : ContinuousOn H ([[0, L]] ×ˢ [[0, L]])) :
    ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..L, H (x, y)) [[0, L]] := by
  have hcomp : IsCompact ([[0, L]] ×ˢ [[0, L]]) := isCompact_uIcc.prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hH
  intro x hx
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ C)
    (eventually_nhdsWithin_of_forall fun x' hx' ↦ ?_)
    (eventually_nhdsWithin_of_forall fun x' hx' ↦ Eventually.of_forall fun y hy ↦
      hC (x', y) ⟨hx', uIoc_subset_uIcc hy⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun y hy ↦ ?_)
  · have hsc : ContinuousOn (fun y ↦ H (x', y)) [[0, L]] :=
      hH.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hx', hy⟩
    exact (hsc.aestronglyMeasurable measurableSet_uIcc).mono_set uIoc_subset_uIcc
  · have hyc : y ∈ [[0, L]] := uIoc_subset_uIcc hy
    exact (hH.comp (continuousOn_id.prodMk continuousOn_const) fun x' hx' ↦ ⟨hx', hyc⟩) x hx
private lemma hasDerivAt_boxIntegral_of_open {L : ℝ} {W : Set ℝ} {G G' : ℝ → ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hW_open : IsOpen W) (ht₀ : t₀ ∈ W)
    (hG_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ G q.1 q.2) (W ×ˢ ([[0, L]] ×ˢ [[0, L]])))
    (hG'_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ G' q.1 q.2) (W ×ˢ ([[0, L]] ×ˢ [[0, L]])))
    (hG_deriv : ∀ s ∈ W, ∀ p ∈ [[0, L]] ×ˢ [[0, L]], HasDerivAt (fun τ ↦ G τ p) (G' s p) s) :
    HasDerivAt (fun s ↦ boxIntegral L (G s)) (boxIntegral L (G' t₀)) t₀ := by
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hW_open t₀ ht₀
  let r := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  let K_t := Metric.closedBall t₀ r
  have hKt_sub : K_t ⊆ W :=
    (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hball_sub
  have hK_comp : IsCompact (K_t ×ˢ ([[0, L]] ×ˢ [[0, L]])) :=
    (isCompact_closedBall t₀ r).prod (isCompact_uIcc.prod isCompact_uIcc)
  obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn
    (hG'_cont.mono (Set.prod_mono hKt_sub Subset.rfl))
  have h_inner_deriv : ∀ s ∈ Metric.ball t₀ r, ∀ x ∈ [[0, L]],
      HasDerivAt (fun τ ↦ ∫ y in (0 : ℝ)..L, G τ (x, y))
        (∫ y in (0 : ℝ)..L, G' s (x, y)) s := by
    intro s hs x hx
    have hs_nhds : K_t ∈ 𝓝 s :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hs) Metric.ball_subset_closedBall
    have h_sc : ∀ τ ∈ K_t, ContinuousOn (fun y ↦ G τ (x, y)) [[0, L]] := fun τ hτ ↦
      hG_cont.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
        fun y hy ↦ ⟨hKt_sub hτ, hx, hy⟩
    have h_sc' : ContinuousOn (fun y ↦ G' s (x, y)) [[0, L]] :=
      hG'_cont.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
        fun y hy ↦ ⟨hKt_sub (Metric.ball_subset_closedBall hs), hx, hy⟩
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ B)
      hs_nhds
      (by filter_upwards [hs_nhds] with τ hτ
          exact ((h_sc τ hτ).aestronglyMeasurable measurableSet_uIcc).mono_set uIoc_subset_uIcc)
      ((h_sc s (Metric.ball_subset_closedBall hs)).intervalIntegrable)
      ((h_sc'.aestronglyMeasurable measurableSet_uIcc).mono_set uIoc_subset_uIcc)
      (Eventually.of_forall fun y hy τ hτ ↦ hB (τ, (x, y)) ⟨hτ, hx, uIoc_subset_uIcc hy⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun y hy τ hτ ↦
        hG_deriv τ (hKt_sub hτ) (x, y) ⟨hx, uIoc_subset_uIcc hy⟩)).2
  have h_ic : ∀ τ ∈ Metric.ball t₀ r,
      ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..L, G τ (x, y)) [[0, L]] := fun τ hτ ↦
    continuousOn_inner_uIcc (hG_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun p hp ↦ ⟨hKt_sub (Metric.ball_subset_closedBall hτ), hp⟩)
  have h_ic' : ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..L, G' t₀ (x, y)) [[0, L]] :=
    continuousOn_inner_uIcc (hG'_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun p hp ↦ ⟨ht₀, hp⟩)
  have hball_nhds : Metric.ball t₀ r ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ hr_pos
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ ↦ B * |L - 0|) hball_nhds
    (by filter_upwards [hball_nhds] with τ hτ
        exact ((h_ic τ hτ).aestronglyMeasurable measurableSet_uIcc).mono_set uIoc_subset_uIcc)
    ((h_ic t₀ (Metric.mem_ball_self hr_pos)).intervalIntegrable)
    ((h_ic'.aestronglyMeasurable measurableSet_uIcc).mono_set uIoc_subset_uIcc)
    (Eventually.of_forall fun x hx s hs ↦
      intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦
        hB (s, (x, y)) ⟨Metric.ball_subset_closedBall hs, uIoc_subset_uIcc hx,
          uIoc_subset_uIcc hy⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun x hx s hs ↦ h_inner_deriv s hs x (uIoc_subset_uIcc hx))).2
private lemma spaceTime_partials_of_contDiff {u : ℝ → ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    (∀ t : ℝ, ContDiff ℝ 2 (u t)) ∧
    (∀ t : ℝ, ContDiff ℝ 1 (fun p ↦ deriv (fun s ↦ u s p) t)) ∧
    Continuous (fun q : ℝ × (ℝ × ℝ) ↦ deriv (fun s ↦ u s q.2) q.1) ∧
    Continuous (fun q : ℝ × (ℝ × ℝ) ↦ partialX (u q.1) q.2) ∧
    Continuous (fun q : ℝ × (ℝ × ℝ) ↦ partialY (u q.1) q.2) ∧
    Continuous (fun q : ℝ × (ℝ × ℝ) ↦ partialX (fun p ↦ deriv (fun s ↦ u s p) q.1) q.2) ∧
    Continuous (fun q : ℝ × (ℝ × ℝ) ↦ partialY (fun p ↦ deriv (fun s ↦ u s p) q.1) q.2) ∧
    (∀ s : ℝ, ∀ p : ℝ × ℝ, HasDerivAt (fun τ ↦ u τ p) (deriv (fun τ ↦ u τ p) s) s) ∧
    (∀ s : ℝ, ∀ p : ℝ × ℝ, HasDerivAt (fun τ ↦ partialX (u τ) p)
      (partialX (fun q ↦ deriv (fun τ ↦ u τ q) s) p) s) ∧
    (∀ s : ℝ, ∀ p : ℝ × ℝ, HasDerivAt (fun τ ↦ partialY (u τ) p)
      (partialY (fun q ↦ deriv (fun τ ↦ u τ q) s) p) s) := by
  let U := Function.uncurry u
  let et : ℝ × (ℝ × ℝ) := (1, (0, 0))
  let ex : ℝ × (ℝ × ℝ) := (0, (1, 0))
  let ey : ℝ × (ℝ × ℝ) := (0, (0, 1))
  have hU_diff : Differentiable ℝ U := hu.differentiable (by simp)
  have hdU_cd1 : ContDiff ℝ 1 (fderiv ℝ U) := hu.fderiv_right (m := 1) le_rfl
  have hdU_diff : Differentiable ℝ (fderiv ℝ U) := hdU_cd1.differentiable (by simp)
  have hd2U_cont : Continuous (fderiv ℝ (fderiv ℝ U)) :=
    contDiff_zero.mp (hdU_cd1.fderiv_right (m := 0) le_rfl)
  have ht_path : ∀ s (p : ℝ × ℝ), HasDerivAt (fun τ : ℝ ↦ (τ, p)) et s := fun s p ↦
    (hasDerivAt_id s).prodMk (hasDerivAt_const s p)
  have hx_path : ∀ s (p : ℝ × ℝ), HasDerivAt (fun x : ℝ ↦ (s, (x, p.2))) ex p.1 := fun s p ↦
    (hasDerivAt_const p.1 s).prodMk ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hy_path : ∀ s (p : ℝ × ℝ), HasDerivAt (fun y : ℝ ↦ (s, (p.1, y))) ey p.2 := fun s p ↦
    (hasDerivAt_const p.2 s).prodMk ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  have hut_deriv : ∀ s p, HasDerivAt (fun τ ↦ u τ p) (fderiv ℝ U (s, p) et) s := fun s p ↦ by
    have h1 : HasFDerivAt U (fderiv ℝ U (s, p)) (s, p) := (hU_diff (s, p)).hasFDerivAt
    exact h1.comp_hasDerivAt s (ht_path s p)
  have hut_eq : ∀ s p, deriv (fun τ ↦ u τ p) s = fderiv ℝ U (s, p) et :=
    fun s p ↦ (hut_deriv s p).deriv
  have hux_eq : ∀ s p, partialX (u s) p = fderiv ℝ U (s, p) ex := fun s p ↦ by
    have h1 : HasFDerivAt U (fderiv ℝ U (s, p)) (s, (p.1, p.2)) := (hU_diff (s, p)).hasFDerivAt
    exact (h1.comp_hasDerivAt p.1 (hx_path s p)).deriv
  have huy_eq : ∀ s p, partialY (u s) p = fderiv ℝ U (s, p) ey := fun s p ↦ by
    have h1 : HasFDerivAt U (fderiv ℝ U (s, p)) (s, (p.1, p.2)) := (hU_diff (s, p)).hasFDerivAt
    exact (h1.comp_hasDerivAt p.2 (hy_path s p)).deriv
  have hutx_eq : ∀ s p, partialX (fun q ↦ deriv (fun τ ↦ u τ q) s) p =
      fderiv ℝ (fderiv ℝ U) (s, p) ex et := fun s p ↦ by
    rw [partialX_def, show (fun x ↦ deriv (fun τ ↦ u τ (x, p.2)) s) =
      fun x ↦ (ContinuousLinearMap.apply ℝ ℝ et) (fderiv ℝ U (s, (x, p.2))) from
      funext fun x ↦ hut_eq s (x, p.2)]
    have h1 : HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) (s, p)) (s, (p.1, p.2)) :=
      (hdU_diff (s, p)).hasFDerivAt
    exact (((ContinuousLinearMap.apply ℝ ℝ et).hasFDerivAt.comp _ h1).comp_hasDerivAt p.1
      (hx_path s p)).deriv
  have huty_eq : ∀ s p, partialY (fun q ↦ deriv (fun τ ↦ u τ q) s) p =
      fderiv ℝ (fderiv ℝ U) (s, p) ey et := fun s p ↦ by
    rw [partialY_def, show (fun y ↦ deriv (fun τ ↦ u τ (p.1, y)) s) =
      fun y ↦ (ContinuousLinearMap.apply ℝ ℝ et) (fderiv ℝ U (s, (p.1, y))) from
      funext fun y ↦ hut_eq s (p.1, y)]
    have h1 : HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) (s, p)) (s, (p.1, p.2)) :=
      (hdU_diff (s, p)).hasFDerivAt
    exact (((ContinuousLinearMap.apply ℝ ℝ et).hasFDerivAt.comp _ h1).comp_hasDerivAt p.2
      (hy_path s p)).deriv
  refine ⟨fun t ↦ hu.comp (contDiff_const.prodMk contDiff_id), ?_, ?_, ?_, ?_, ?_, ?_,
    fun s p ↦ (hut_eq s p).symm ▸ hut_deriv s p, ?_, ?_⟩
  · intro t
    rw [show (fun p ↦ deriv (fun s ↦ u s p) t) =
      fun p ↦ (ContinuousLinearMap.apply ℝ ℝ et) (fderiv ℝ U (t, p)) from funext (hut_eq t)]
    exact ((ContinuousLinearMap.apply ℝ ℝ et).contDiff.comp hdU_cd1).comp
      (contDiff_const.prodMk contDiff_id)
  · rw [show (fun q : ℝ × (ℝ × ℝ) ↦ deriv (fun s ↦ u s q.2) q.1) =
      fun q ↦ (ContinuousLinearMap.apply ℝ ℝ et) (fderiv ℝ U q) from
      funext fun ⟨s, p⟩ ↦ hut_eq s p]
    exact (ContinuousLinearMap.apply ℝ ℝ et).continuous.comp hdU_cd1.continuous
  · rw [show (fun q : ℝ × (ℝ × ℝ) ↦ partialX (u q.1) q.2) =
      fun q ↦ (ContinuousLinearMap.apply ℝ ℝ ex) (fderiv ℝ U q) from
      funext fun ⟨s, p⟩ ↦ hux_eq s p]
    exact (ContinuousLinearMap.apply ℝ ℝ ex).continuous.comp hdU_cd1.continuous
  · rw [show (fun q : ℝ × (ℝ × ℝ) ↦ partialY (u q.1) q.2) =
      fun q ↦ (ContinuousLinearMap.apply ℝ ℝ ey) (fderiv ℝ U q) from
      funext fun ⟨s, p⟩ ↦ huy_eq s p]
    exact (ContinuousLinearMap.apply ℝ ℝ ey).continuous.comp hdU_cd1.continuous
  · rw [show (fun q : ℝ × (ℝ × ℝ) ↦ partialX (fun p ↦ deriv (fun s ↦ u s p) q.1) q.2) =
      fun q ↦ (ContinuousLinearMap.apply ℝ ℝ et)
        ((ContinuousLinearMap.apply ℝ (ℝ × (ℝ × ℝ) →L[ℝ] ℝ) ex) (fderiv ℝ (fderiv ℝ U) q)) from
      funext fun ⟨s, p⟩ ↦ hutx_eq s p]
    exact (ContinuousLinearMap.apply ℝ ℝ et).continuous.comp
      ((ContinuousLinearMap.apply ℝ _ ex).continuous.comp hd2U_cont)
  · rw [show (fun q : ℝ × (ℝ × ℝ) ↦ partialY (fun p ↦ deriv (fun s ↦ u s p) q.1) q.2) =
      fun q ↦ (ContinuousLinearMap.apply ℝ ℝ et)
        ((ContinuousLinearMap.apply ℝ (ℝ × (ℝ × ℝ) →L[ℝ] ℝ) ey) (fderiv ℝ (fderiv ℝ U) q)) from
      funext fun ⟨s, p⟩ ↦ huty_eq s p]
    exact (ContinuousLinearMap.apply ℝ ℝ et).continuous.comp
      ((ContinuousLinearMap.apply ℝ _ ey).continuous.comp hd2U_cont)
  · intro s p
    rw [show (fun τ ↦ partialX (u τ) p) =
      fun τ ↦ (ContinuousLinearMap.apply ℝ ℝ ex) (fderiv ℝ U (τ, p)) from
      funext fun τ ↦ hux_eq τ p,
      hutx_eq s p, ← (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq et ex]
    have h1 : HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) (s, p)) (s, p) :=
      (hdU_diff (s, p)).hasFDerivAt
    exact ((ContinuousLinearMap.apply ℝ ℝ ex).hasFDerivAt.comp _ h1).comp_hasDerivAt s
      (ht_path s p)
  · intro s p
    rw [show (fun τ ↦ partialY (u τ) p) =
      fun τ ↦ (ContinuousLinearMap.apply ℝ ℝ ey) (fderiv ℝ U (τ, p)) from
      funext fun τ ↦ huy_eq τ p,
      huty_eq s p, ← (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq et ey]
    have h1 : HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) (s, p)) (s, p) :=
      (hdU_diff (s, p)).hasFDerivAt
    exact ((ContinuousLinearMap.apply ℝ ℝ ey).hasFDerivAt.comp _ h1).comp_hasDerivAt s
      (ht_path s p)
private lemma hasDerivAt_allenCahnEnergy_raw_on_open
    {L T ε : ℝ} {U : Set ℝ} {F f : ℝ → ℝ} {uInit : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) (hFf : ∀ ξ ∈ U, HasDerivAt F (-f ξ) ξ)
    (hu : IsClassicalAllenCahnSolution L T ε f uInit u)
    (hu_mem : ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, u t p ∈ U)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) :
    HasDerivAt (fun s ↦ allenCahnEnergy L ε F (u s))
      ((ε ^ 2 / 2) * boxIntegral L
          (fun p ↦ 2 * partialX (u t₀) p * partialX (fun q ↦ deriv (fun s ↦ u s q) t₀) p +
            2 * partialY (u t₀) p * partialY (fun q ↦ deriv (fun s ↦ u s q) t₀) p) +
        boxIntegral L (fun p ↦ -f (u t₀ p) * deriv (fun s ↦ u s p) t₀)) t₀ := by
  obtain ⟨_, _, hut_cont, hux_cont, huy_cont, hutx_cont, huty_cont,
    hut_deriv, hux_deriv, huy_deriv⟩ := spaceTime_partials_of_contDiff hu.contDiff
  have hpre_open : IsOpen {q : ℝ × (ℝ × ℝ) | u q.1 q.2 ∈ U} :=
    hU.preimage hu.contDiff.continuous
  have hsub_tube : ({t₀} : Set ℝ) ×ˢ ([[0, L]] ×ˢ [[0, L]]) ⊆
      {q : ℝ × (ℝ × ℝ) | u q.1 q.2 ∈ U} := by
    rintro ⟨s, p⟩ ⟨hs, _⟩
    obtain rfl : s = t₀ := mem_singleton_iff.mp hs
    exact hu_mem s ht₀ p
  obtain ⟨W, Wp, hW_open, _, ht₀W_sub, hKWp, hWWp⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_uIcc.prod isCompact_uIcc)
      hpre_open hsub_tube
  have ht₀W : t₀ ∈ W := ht₀W_sub (mem_singleton t₀)
  have hu_in_U : ∀ s ∈ W, ∀ p ∈ [[0, L]] ×ˢ [[0, L]], u s p ∈ U :=
    fun s hs p hp ↦ @hWWp (s, p) ⟨hs, hKWp hp⟩
  have hnegf_cont : ContinuousOn (fun ξ ↦ -f ξ) U :=
    (hF.continuousOn_deriv_of_isOpen hU le_rfl).congr fun ξ hξ ↦ (hFf ξ hξ).deriv.symm
  have hd_dir : HasDerivAt
      (fun s ↦ boxIntegral L (fun p ↦ (partialX (u s) p) ^ 2 + (partialY (u s) p) ^ 2))
      (boxIntegral L (fun p ↦
        2 * partialX (u t₀) p * partialX (fun q ↦ deriv (fun s ↦ u s q) t₀) p +
          2 * partialY (u t₀) p * partialY (fun q ↦ deriv (fun s ↦ u s q) t₀) p)) t₀ := by
    refine hasDerivAt_boxIntegral_of_open
      (G := fun s p ↦ (partialX (u s) p) ^ 2 + (partialY (u s) p) ^ 2)
      (G' := fun s p ↦ 2 * partialX (u s) p * partialX (fun q ↦ deriv (fun τ ↦ u τ q) s) p +
        2 * partialY (u s) p * partialY (fun q ↦ deriv (fun τ ↦ u τ q) s) p)
      isOpen_univ (mem_univ t₀)
      ((hux_cont.pow 2).add (huy_cont.pow 2)).continuousOn
      (((continuous_const.mul hux_cont).mul hutx_cont).add
        ((continuous_const.mul huy_cont).mul huty_cont)).continuousOn
      fun s _ p _ ↦ ?_
    have hdx : HasDerivAt (fun τ ↦ (partialX (u τ) p) ^ 2)
        (2 * partialX (u s) p * partialX (fun q ↦ deriv (fun τ ↦ u τ q) s) p) s :=
      ((hux_deriv s p).pow 2).congr_deriv (by dsimp; ring)
    have hdy : HasDerivAt (fun τ ↦ (partialY (u τ) p) ^ 2)
        (2 * partialY (u s) p * partialY (fun q ↦ deriv (fun τ ↦ u τ q) s) p) s :=
      ((huy_deriv s p).pow 2).congr_deriv (by dsimp; ring)
    exact hdx.add hdy
  have hd_pot : HasDerivAt (fun s ↦ allenCahnPotentialEnergy L F (u s))
      (boxIntegral L (fun p ↦ -f (u t₀ p) * deriv (fun s ↦ u s p) t₀)) t₀ := by
    refine hasDerivAt_boxIntegral_of_open
      (G := fun s p ↦ F (u s p))
      (G' := fun s p ↦ -f (u s p) * deriv (fun τ ↦ u τ p) s)
      hW_open ht₀W
      (hF.continuousOn.comp hu.contDiff.continuous.continuousOn
        fun q (hq : q ∈ W ×ˢ ([[0, L]] ×ˢ [[0, L]])) ↦ hu_in_U q.1 hq.1 q.2 hq.2)
      ((hnegf_cont.comp hu.contDiff.continuous.continuousOn
        fun q (hq : q ∈ W ×ˢ ([[0, L]] ×ˢ [[0, L]])) ↦ hu_in_U q.1 hq.1 q.2 hq.2).mul
          hut_cont.continuousOn)
      fun s hs p hp ↦ (hFf (u s p) (hu_in_U s hs p hp)).comp s (hut_deriv s p)
  exact (hd_dir.const_mul (ε ^ 2 / 2)).add hd_pot

/-- **Continuous energy dissipation law (open-domain version)**: if $F \in C^1(U)$ on an open set
$U \subseteq \mathbb{R}$ satisfies $F'(\xi) = -f(\xi)$ on $U$ and $u$ is a classical $L$-periodic
Allen–Cahn solution taking values in $U$ on $[0, T]$, then for every $t \in (0, T)$,
$$\frac{\mathrm{d}}{\mathrm{d}t} E(u(t)) = - \|u_t(t)\|_{L^2(\Omega)}^2.$$ -/
theorem hasDerivAt_allenCahnEnergy_on_open
    {L T ε : ℝ} {U : Set ℝ} {F f : ℝ → ℝ} {uInit : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) (hFf : ∀ ξ ∈ U, HasDerivAt F (-f ξ) ξ)
    (hu : IsClassicalAllenCahnSolution L T ε f uInit u)
    (hu_mem : ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, u t p ∈ U)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun s ↦ allenCahnEnergy L ε F (u s))
      (-continuousL2NormSq L (fun p ↦ deriv (fun s ↦ u s p) t)) t := by
  let ut : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ u s p) t
  have hraw := hasDerivAt_allenCahnEnergy_raw_on_open hU hF hFf hu hu_mem (Ioo_subset_Icc_self ht)
  obtain ⟨hu_c2, hut_c1, _, _, _, _, _, _, _, _⟩ := spaceTime_partials_of_contDiff hu.contDiff
  have hut_per : IsPeriodic2D L ut := by
    intro x y
    have hnhds : Set.Ioo 0 T ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
    refine ⟨Filter.EventuallyEq.deriv_eq ?_, Filter.EventuallyEq.deriv_eq ?_⟩
    · filter_upwards [hnhds] with s hs using (hu.periodic s (Ioo_subset_Icc_self hs) x y).1
    · filter_upwards [hnhds] with s hs using (hu.periodic s (Ioo_subset_Icc_self hs) x y).2
  have hval : (ε ^ 2 / 2) * boxIntegral L
        (fun p ↦ 2 * partialX (u t) p * partialX ut p +
          2 * partialY (u t) p * partialY ut p) +
      boxIntegral L (fun p ↦ -f (u t p) * ut p) =
      -continuousL2NormSq L ut := by
    have hfactor : (fun p ↦ 2 * partialX (u t) p * partialX ut p +
          2 * partialY (u t) p * partialY ut p) =
        fun p ↦ 2 * (partialX (u t) p * partialX ut p + partialY (u t) p * partialY ut p) :=
      funext fun _ ↦ by ring
    rw [hfactor, boxIntegral_const_mul,
      boxIntegral_grad_mul_eq_neg_laplacian (hu_c2 t) (hut_c1 t)
        (hu.periodic t (Ioo_subset_Icc_self ht)) hut_per]
    have hscale : (ε ^ 2 / 2) *
        (2 * -boxIntegral L (fun p ↦ continuousLaplacian (u t) p * ut p)) =
        (-ε ^ 2) * boxIntegral L (fun p ↦ continuousLaplacian (u t) p * ut p) := by ring
    rw [hscale, ← boxIntegral_const_mul]
    have hlap_cont : Continuous (fun p ↦ (-ε ^ 2) * (continuousLaplacian (u t) p * ut p)) :=
      continuous_const.mul ((Continuous.continuousLaplacian_of_contDiff (hu_c2 t)).mul
        (hut_c1 t).continuous)
    have hf_cont : Continuous (fun p ↦ -f (u t p) * ut p) := by
      have hnegf_cont : ContinuousOn (fun ξ ↦ -f ξ) U :=
        (hF.continuousOn_deriv_of_isOpen hU le_rfl).congr fun ξ hξ ↦ (hFf ξ hξ).deriv.symm
      exact (hnegf_cont.comp_continuous (hu_c2 t).continuous
        (hu_mem t (Ioo_subset_Icc_self ht))).mul (hut_c1 t).continuous
    rw [← boxIntegral_add L
      (φ := fun p ↦ (-ε ^ 2) * (continuousLaplacian (u t) p * ut p))
      (ψ := fun p ↦ -f (u t p) * ut p) hlap_cont hf_cont]
    have hpde_eq : (fun p ↦ (-ε ^ 2) * (continuousLaplacian (u t) p * ut p) +
          -f (u t p) * ut p) = fun p ↦ -(ut p ^ 2) := by
      ext p
      dsimp only [ut]
      rw [hu.pde t (Ioo_subset_Ioc_self ht) p]
      ring
    rw [hpde_eq]
    exact boxIntegral_neg L (fun p ↦ ut p ^ 2)
  exact hval ▸ hraw

/-- **Continuous energy dissipation law**: if $F \in C^1(\mathbb{R})$ satisfies $F' = -f$ and $u$
is a classical $L$-periodic Allen–Cahn solution on $[0, T]$, then for every $t \in (0, T)$,
$$\frac{\mathrm{d}}{\mathrm{d}t} E(u(t)) = - \|u_t(t)\|_{L^2(\Omega)}^2.$$ -/
theorem hasDerivAt_allenCahnEnergy
    {L T ε : ℝ} {F f : ℝ → ℝ} {uInit : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hFf : ∀ ξ : ℝ, HasDerivAt F (-f ξ) ξ)
    (hu : IsClassicalAllenCahnSolution L T ε f uInit u)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun s ↦ allenCahnEnergy L ε F (u s))
      (-continuousL2NormSq L (fun p ↦ deriv (fun s ↦ u s p) t)) t :=
  hasDerivAt_allenCahnEnergy_on_open isOpen_univ hF.contDiffOn (fun ξ _ ↦ hFf ξ) hu
    (fun _ _ _ ↦ trivial) ht

/-- Nonpositivity of the time derivative of the continuous Allen–Cahn energy:
$\frac{\mathrm{d}}{\mathrm{d}t} E(u(t)) \le 0$ on $(0, T)$ when $0 \le L$. -/
theorem deriv_allenCahnEnergy_le_zero
    {L T ε : ℝ} {F f : ℝ → ℝ} {uInit : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 ≤ L) (hF : ContDiff ℝ 1 F) (hFf : ∀ ξ : ℝ, HasDerivAt F (-f ξ) ξ)
    (hu : IsClassicalAllenCahnSolution L T ε f uInit u)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    deriv (fun s ↦ allenCahnEnergy L ε F (u s)) t ≤ 0 := by
  rw [(hasDerivAt_allenCahnEnergy hF hFf hu ht).deriv]
  exact neg_nonpos.mpr (continuousL2NormSq_nonneg hL _)

/-- **Open-domain continuous energy monotonicity**: along a classical $L$-periodic Allen–Cahn
solution valued in an open set $U$ where $F \in C^1(U)$ satisfies $F' = -f$, the energy
$t \mapsto E(u(t))$ is antitone on $[0, T]$. -/
theorem allenCahnEnergy_antitone_on_open
    {L T ε : ℝ} {U : Set ℝ} {F f : ℝ → ℝ} {uInit : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 ≤ L) (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hFf : ∀ ξ ∈ U, HasDerivAt F (-f ξ) ξ)
    (hu : IsClassicalAllenCahnSolution L T ε f uInit u)
    (hu_mem : ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, u t p ∈ U)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) (hle : t₁ ≤ t₂) :
    allenCahnEnergy L ε F (u t₂) ≤ allenCahnEnergy L ε F (u t₁) := by
  have hcont : ContinuousOn (fun s ↦ allenCahnEnergy L ε F (u s)) (Set.Icc 0 T) :=
    fun s hs ↦ (hasDerivAt_allenCahnEnergy_raw_on_open hU hF hFf hu hu_mem
      hs).continuousAt.continuousWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont ?_ ?_ ht₁ ht₂ hle
  · intro s hs; rw [interior_Icc] at hs
    exact (hasDerivAt_allenCahnEnergy_on_open hU hF hFf hu hu_mem
      hs).differentiableAt.differentiableWithinAt
  · intro s hs; rw [interior_Icc] at hs
    rw [(hasDerivAt_allenCahnEnergy_on_open hU hF hFf hu hu_mem hs).deriv]
    exact neg_nonpos.mpr (continuousL2NormSq_nonneg hL _)

/-- **Continuous energy dissipation monotonicity**: along any classical $L$-periodic Allen–Cahn
solution with $0 \le L$ and $F \in C^1(\mathbb{R})$ satisfying $F' = -f$,
$E(u(t_2)) \le E(u(t_1))$ for all $0 \le t_1 \le t_2 \le T$. -/
theorem allenCahnEnergy_antitone
    {L T ε : ℝ} {F f : ℝ → ℝ} {uInit : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 ≤ L) (hF : ContDiff ℝ 1 F) (hFf : ∀ ξ : ℝ, HasDerivAt F (-f ξ) ξ)
    (hu : IsClassicalAllenCahnSolution L T ε f uInit u)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) (hle : t₁ ≤ t₂) :
    allenCahnEnergy L ε F (u t₂) ≤ allenCahnEnergy L ε F (u t₁) :=
  allenCahnEnergy_antitone_on_open hL isOpen_univ hF.contDiffOn (fun ξ _ ↦ hFf ξ) hu
    (fun _ _ _ ↦ trivial) ht₁ ht₂ hle

/-- Reaction sign hypothesis $f(\beta) \le 0 \le f(-\beta)$ governing the continuous and discrete
maximum bound principle. -/
@[expose]
def SatisfiesMBPCondition (β : ℝ) (f : ℝ → ℝ) : Prop :=
  f β ≤ 0 ∧ 0 ≤ f (-β)

/-- Definitional unfolding of `SatisfiesMBPCondition`. -/
theorem satisfiesMBPCondition_def (β : ℝ) (f : ℝ → ℝ) :
    SatisfiesMBPCondition β f ↔ f β ≤ 0 ∧ 0 ≤ f (-β) := Iff.rfl
private lemma second_deriv_nonpos_of_forall_le {g : ℝ → ℝ} {x₀ : ℝ}
    (hg : ContDiff ℝ 2 g) (hmax : ∀ x : ℝ, g x ≤ g x₀) :
    deriv (deriv g) x₀ ≤ 0 := by
  by_contra hpos; push Not at hpos
  have hloc : IsLocalMax g x₀ := Filter.Eventually.of_forall hmax
  have hg'0 : deriv g x₀ = 0 := hloc.deriv_eq_zero
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ⁻¹ • (deriv g (x₀ + δ) - deriv g x₀) :=
    (hg.differentiable_deriv_two x₀).hasDerivAt.tendsto_slope_zero_right.eventually
      (lt_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  have hδ_pos : 0 < r / 2 := half_pos hr_pos
  obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope g (show x₀ < x₀ + r / 2 by linarith)
    hg.continuous.continuousOn (hg.differentiable (by simp)).differentiableOn
  have hc_pos : 0 < deriv g c := by
    have hd_lt : dist (c - x₀) 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith [hc.1])]; linarith [hc.2]
    have hstep := hr hd_lt (by simp; linarith [hc.1])
    simp only [hg'0, sub_zero, smul_eq_mul] at hstep
    rw [show x₀ + (c - x₀) = c by ring] at hstep
    exact pos_of_mul_pos_right hstep (inv_nonneg.mpr (by linarith [hc.1]))
  have hc_nonpos : deriv g c ≤ 0 := by
    rw [hce, add_sub_cancel_left]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax (x₀ + r / 2))) hδ_pos.le
  linarith
private lemma deriv_nonneg_of_max_on_Icc_right {w : ℝ → ℝ} {tStar : ℝ}
    (htStar : 0 < tStar) (hw : DifferentiableAt ℝ w tStar)
    (hmax : ∀ s ∈ Set.Icc 0 tStar, w s ≤ w tStar) :
    0 ≤ deriv w tStar := by
  refine ge_of_tendsto hw.hasDerivAt.tendsto_slope_zero_left ?_
  rw [eventually_nhdsWithin_iff]
  refine Metric.eventually_nhds_iff.mpr ⟨tStar, htStar, fun h hh_dist hh_neg ↦ ?_⟩
  have hh_lt : h < 0 := hh_neg
  rw [Real.dist_eq, sub_zero, abs_of_neg hh_lt] at hh_dist
  simp only [smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hh_lt.le)
    (sub_nonpos.mpr (hmax (tStar + h) ⟨by linarith, by linarith⟩))
private lemma continuous_allenCahn_upper_bound_on_interval
    {L T ε β : ℝ} {U : Set ℝ} {f : ℝ → ℝ} {uInit : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hU_conv : Convex ℝ U) (hU_open : IsOpen U) (hβU : β ∈ U)
    (hf : ContDiffOn ℝ 1 f U) (hfβ : f β ≤ 0)
    (hu : IsClassicalAllenCahnSolution L T ε f uInit u)
    (hu_mem : ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, u t p ∈ U)
    (hInit : ∀ p : ℝ × ℝ, uInit p ≤ β) :
    ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, u t p ≤ β := by
  intro t₀ ht₀ p₀
  by_contra hgt; push Not at hgt
  obtain ⟨q₀, hq₀, hq₀_eq⟩ := (hu.periodic t₀ ht₀).exists_mem_Icc hL p₀
  have hq₀_gt : β < u t₀ q₀ := by rwa [hq₀_eq]
  let Q : Set (ℝ × (ℝ × ℝ)) := Set.Icc 0 T ×ˢ (Set.Icc 0 L ×ˢ Set.Icc 0 L)
  have hQ_comp : IsCompact Q := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hQ_ne : Q.Nonempty := ⟨(t₀, q₀), ht₀, hq₀⟩
  obtain ⟨⟨tm, qm⟩, hqm_mem, hqm_max⟩ :=
    hQ_comp.exists_isMaxOn hQ_ne hu.contDiff.continuous.continuousOn
  let M := u tm qm
  have hqm_le : ∀ r ∈ Q, u r.1 r.2 ≤ M := fun r hr ↦ hqm_max hr
  have hβM : β < M := hq₀_gt.trans_le (hqm_le (t₀, q₀) ⟨ht₀, hq₀⟩)
  have hIcc_sub_U : Set.Icc β M ⊆ U := by
    rw [← segment_eq_Icc hβM.le]
    exact hU_conv.segment_subset hβU (hu_mem tm hqm_mem.1 qm)
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hf.continuousOn_deriv_of_isOpen hU_open le_rfl).mono hIcc_sub_U)
  let K := max 0 K₀
  have hf_upper : ∀ ξ ∈ Set.Icc β M, f ξ ≤ K * (ξ - β) := by
    intro ξ hξ
    have hmvt : ‖f ξ - f β‖ ≤ K * ‖ξ - β‖ :=
      (convex_Icc β M).norm_image_sub_le_of_norm_deriv_le
        (fun z hz ↦ (hf.contDiffAt (hU_open.mem_nhds (hIcc_sub_U hz))).differentiableAt (by simp))
        (fun z hz ↦ (hK₀ z hz).trans (le_max_right 0 K₀))
        ⟨le_rfl, hβM.le⟩ hξ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hξ.1)] at hmvt
    linarith [(le_abs_self (f ξ - f β)).trans hmvt]
  let v : ℝ → ℝ × ℝ → ℝ := fun t p ↦ Real.exp (-(K + 1) * t) * (u t p - β)
  have hv_cont : Continuous (Function.uncurry v) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      (hu.contDiff.continuous.sub continuous_const)
  obtain ⟨⟨tStar, pStar⟩, hpStar_mem, hpStar_max⟩ :=
    hQ_comp.exists_isMaxOn hQ_ne hv_cont.continuousOn
  have hv_le_star : ∀ r ∈ Q, v r.1 r.2 ≤ v tStar pStar := fun r hr ↦ hpStar_max hr
  have hv_pos : 0 < v tStar pStar :=
    (mul_pos (Real.exp_pos _) (sub_pos.mpr hq₀_gt)).trans_le (hv_le_star (t₀, q₀) ⟨ht₀, hq₀⟩)
  have hexp_pos : 0 < Real.exp (-(K + 1) * tStar) := Real.exp_pos _
  have hu_gt : β < u tStar pStar := by
    linarith [pos_of_mul_pos_right hv_pos hexp_pos.le]
  have hu_le_M : u tStar pStar ≤ M := hqm_le (tStar, pStar) hpStar_mem
  have htStar_pos : 0 < tStar := by
    rcases eq_or_lt_of_le hpStar_mem.1.1 with rfl | hpos
    · linarith [hu.init pStar, hInit pStar]
    · exact hpos
  have hpStar_global : ∀ p : ℝ × ℝ, u tStar p ≤ u tStar pStar := by
    intro p
    obtain ⟨q, hq, hq_eq⟩ := (hu.periodic tStar hpStar_mem.1).exists_mem_Icc hL p
    rw [← hq_eq]
    linarith [le_of_mul_le_mul_left (hv_le_star (tStar, q) ⟨hpStar_mem.1, hq⟩) hexp_pos]
  have hu_tStar_c2 : ContDiff ℝ 2 (u tStar) :=
    hu.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hxx_le : partialXX (u tStar) pStar ≤ 0 :=
    second_deriv_nonpos_of_forall_le (hu_tStar_c2.comp (contDiff_id.prodMk contDiff_const))
      fun x ↦ hpStar_global (x, pStar.2)
  have hyy_le : partialYY (u tStar) pStar ≤ 0 :=
    second_deriv_nonpos_of_forall_le (hu_tStar_c2.comp (contDiff_const.prodMk contDiff_id))
      fun y ↦ hpStar_global (pStar.1, y)
  have hlap_le : continuousLaplacian (u tStar) pStar ≤ 0 := by
    rw [continuousLaplacian_def]; linarith
  have hu_slice_deriv : HasDerivAt (fun s ↦ u s pStar)
      (deriv (fun s ↦ u s pStar) tStar) tStar :=
    (spaceTime_partials_of_contDiff hu.contDiff).2.2.2.2.2.2.2.1 tStar pStar
  have hexp_deriv : HasDerivAt (fun s ↦ Real.exp (-(K + 1) * s))
      (-(K + 1) * Real.exp (-(K + 1) * tStar)) tStar :=
    (((hasDerivAt_id tStar).const_mul (-(K + 1))).exp).congr_deriv (by dsimp; ring)
  have hv_deriv : HasDerivAt (fun s ↦ v s pStar)
      ((-(K + 1) * Real.exp (-(K + 1) * tStar)) * (u tStar pStar - β) +
        Real.exp (-(K + 1) * tStar) * deriv (fun s ↦ u s pStar) tStar) tStar :=
    hexp_deriv.mul (hu_slice_deriv.sub_const β)
  have hdv_nonneg : 0 ≤ deriv (fun s ↦ v s pStar) tStar :=
    deriv_nonneg_of_max_on_Icc_right htStar_pos hv_deriv.differentiableAt fun s hs ↦
      hv_le_star (s, pStar) ⟨⟨hs.1, hs.2.trans hpStar_mem.1.2⟩, hpStar_mem.2⟩
  have hdu_le : deriv (fun s ↦ u s pStar) tStar ≤ K * (u tStar pStar - β) := by
    linarith [hu.pde tStar ⟨htStar_pos, hpStar_mem.1.2⟩ pStar,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) hlap_le,
      hf_upper (u tStar pStar) ⟨hu_gt.le, hu_le_M⟩]
  have hmul_le := mul_le_mul_of_nonneg_left hdu_le hexp_pos.le
  rw [hv_deriv.deriv] at hdv_nonneg
  have hident : (-(K + 1) * Real.exp (-(K + 1) * tStar)) * (u tStar pStar - β) +
      Real.exp (-(K + 1) * tStar) * (K * (u tStar pStar - β)) = -v tStar pStar := by
    dsimp only [v]; ring
  linarith

/-- **Continuous parabolic maximum bound principle (convex open-domain version)**: if $0 < L$,
$U \subseteq \mathbb{R}$ is convex and open with $[-\beta, \beta] \subseteq U$, $f \in C^1(U)$
satisfies $f(\beta) \le 0 \le f(-\beta)$, and $u$ is a classical $L$-periodic Allen–Cahn solution
valued in $U$ on $[0, T]$ with $|u_{\mathrm{init}}(p)| \le \beta$ everywhere, then
$|u(t, p)| \le \beta$ for all $t \in [0, T]$ and $p \in \mathbb{R}^2$. -/
theorem continuous_allenCahn_mbp_on_interval
    {L T ε β : ℝ} {U : Set ℝ} {f : ℝ → ℝ} {uInit : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hU_conv : Convex ℝ U) (hU_open : IsOpen U) (hU_sub : Set.Icc (-β) β ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) (hmbp : SatisfiesMBPCondition β f)
    (hu : IsClassicalAllenCahnSolution L T ε f uInit u)
    (hu_mem : ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, u t p ∈ U)
    (hInit : ∀ p : ℝ × ℝ, |uInit p| ≤ β) :
    ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, |u t p| ≤ β := by
  have hβ_nonneg : 0 ≤ β := (abs_nonneg (uInit (0, 0))).trans (hInit (0, 0))
  have hβU : β ∈ U := hU_sub ⟨by linarith, le_rfl⟩
  have hnβU : -β ∈ U := hU_sub ⟨le_rfl, by linarith⟩
  have hupper := continuous_allenCahn_upper_bound_on_interval hL hU_conv hU_open hβU hf hmbp.1 hu
    hu_mem (fun p ↦ (abs_le.mp (hInit p)).2)
  let f_neg : ℝ → ℝ := fun ξ ↦ -f (-ξ)
  let u_neg : ℝ → ℝ × ℝ → ℝ := fun t p ↦ -u t p
  have hun_sol : IsClassicalAllenCahnSolution L T ε f_neg (-uInit) u_neg := by
    refine ⟨hu.contDiff.neg, fun t ht ↦ (hu.periodic t ht).neg,
      fun p ↦ congrArg Neg.neg (hu.init p), fun t ht p ↦ ?_⟩
    change deriv (-(fun s ↦ u s p)) t =
      ε ^ 2 * continuousLaplacian (-(u t)) p + -f (-(-u t p))
    rw [deriv.neg, hu.pde t ht p, continuousLaplacian_neg, neg_neg]; ring
  have hlower := continuous_allenCahn_upper_bound_on_interval (β := β) (f := f_neg)
    hL hU_conv.neg hU_open.neg
    (Set.mem_neg.mpr hnβU)
    ((hf.comp contDiff_neg.contDiffOn fun _ hξ ↦ Set.mem_neg.mp hξ).neg)
    (show f_neg β ≤ 0 from neg_nonpos.mpr hmbp.2) hun_sol
    (fun t ht p ↦ Set.neg_mem_neg.mpr (hu_mem t ht p))
    (fun p ↦ neg_le.mp (abs_le.mp (hInit p)).1)
  exact fun t ht p ↦ abs_le.mpr ⟨neg_le.mp (hlower t ht p), hupper t ht p⟩

/-- **Continuous parabolic maximum bound principle**: for $0 < L$, $f \in C^1(\mathbb{R})$
satisfying $f(\beta) \le 0 \le f(-\beta)$, and any classical $L$-periodic Allen–Cahn solution $u$
on $[0, T]$, if $|u_{\mathrm{init}}(p)| \le \beta$ for all $p \in \mathbb{R}^2$, then
$|u(t, p)| \le \beta$ for all $t \in [0, T]$ and $p \in \mathbb{R}^2$. -/
theorem continuous_allenCahn_mbp
    {L T ε β : ℝ} {f : ℝ → ℝ} {uInit : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hf : ContDiff ℝ 1 f) (hmbp : SatisfiesMBPCondition β f)
    (hu : IsClassicalAllenCahnSolution L T ε f uInit u)
    (hInit : ∀ p : ℝ × ℝ, |uInit p| ≤ β) :
    ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, |u t p| ≤ β :=
  continuous_allenCahn_mbp_on_interval hL convex_univ isOpen_univ (subset_univ _)
    hf.contDiffOn hmbp hu (fun _ _ _ ↦ trivial) hInit

end ContinuousAllenCahn

/-! ### 3. Compact-Interval $C^1$ Norms, Potential Lower Bound $C_*$, and Stabilized Bounds -/

section NonlinearBounds

/-- Uniform supremum norm $\|f\|_{C[-\beta, \beta]} = \sup_{x \in [-\beta, \beta]} |f(x)|$. -/
@[expose]
noncomputable def supNormIcc (β : ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |f x|) '' Set.Icc (-β) β)

/-- Definitional unfolding of `supNormIcc`. -/
theorem supNormIcc_def (β : ℝ) (f : ℝ → ℝ) :
    supNormIcc β f = sSup ((fun x ↦ |f x|) '' Set.Icc (-β) β) := rfl

/-- Uniform derivative supremum norm $\|f'\|_{C[-\beta, \beta]} =
\sup_{x \in [-\beta, \beta]} |f'(x)|$. -/
@[expose]
noncomputable def derivSupNorm (β : ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |deriv f x|) '' Set.Icc (-β) β)

/-- Definitional unfolding of `derivSupNorm`. -/
theorem derivSupNorm_def (β : ℝ) (f : ℝ → ℝ) :
    derivSupNorm β f = sSup ((fun x ↦ |deriv f x|) '' Set.Icc (-β) β) := rfl

/-- Compact-interval $C^1[-\beta, \beta]$ norm $\|f\|_{C[-\beta, \beta]} +
\|f'\|_{C[-\beta, \beta]}$. -/
@[expose]
noncomputable def c1NormIcc (β : ℝ) (f : ℝ → ℝ) : ℝ :=
  supNormIcc β f + derivSupNorm β f

/-- Definitional unfolding of `c1NormIcc`. -/
theorem c1NormIcc_def (β : ℝ) (f : ℝ → ℝ) :
    c1NormIcc β f = supNormIcc β f + derivSupNorm β f := rfl

/-- Nonnegative potential lower-bound constant
$C_* = L^2 \max\!\left(0, \sup_{x \in [-\beta, \beta]} (-F(x))\right) \ge 0$ such that
$E_1(\varphi) \ge -C_*$ whenever $|\varphi| \le \beta$. -/
@[expose]
noncomputable def potentialLowerBound (L β : ℝ) (F : ℝ → ℝ) : ℝ :=
  L ^ 2 * max 0 (sSup ((fun x ↦ -F x) '' Set.Icc (-β) β))

/-- Definitional unfolding of `potentialLowerBound`. -/
theorem potentialLowerBound_def (L β : ℝ) (F : ℝ → ℝ) :
    potentialLowerBound L β F = L ^ 2 * max 0 (sSup ((fun x ↦ -F x) '' Set.Icc (-β) β)) := rfl

/-- `supNormIcc β f` is nonnegative. -/
theorem supNormIcc_nonneg (β : ℝ) (f : ℝ → ℝ) : 0 ≤ supNormIcc β f := by
  rw [supNormIcc_def]
  exact Real.sSup_nonneg fun _ ⟨x, _, hx⟩ ↦ hx ▸ abs_nonneg (f x)

/-- `derivSupNorm β f` is nonnegative. -/
theorem derivSupNorm_nonneg (β : ℝ) (f : ℝ → ℝ) : 0 ≤ derivSupNorm β f := by
  rw [derivSupNorm_def]
  exact Real.sSup_nonneg fun _ ⟨x, _, hx⟩ ↦ hx ▸ abs_nonneg (deriv f x)

/-- `c1NormIcc β f` is nonnegative. -/
theorem c1NormIcc_nonneg (β : ℝ) (f : ℝ → ℝ) : 0 ≤ c1NormIcc β f :=
  add_nonneg (supNormIcc_nonneg β f) (derivSupNorm_nonneg β f)

/-- `potentialLowerBound L β F` is nonnegative. -/
theorem potentialLowerBound_nonneg (L β : ℝ) (F : ℝ → ℝ) :
    0 ≤ potentialLowerBound L β F :=
  mul_nonneg (sq_nonneg L) (le_max_left 0 _)

/-- Pointwise bound $|f(\xi)| \le \|f\|_{C[-\beta, \beta]}$ for $f$ continuous on $[-\beta, \beta]$
and $\xi \in [-\beta, \beta]$. -/
theorem abs_le_supNormIcc {β ξ : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-β) β)) (hξ : ξ ∈ Set.Icc (-β) β) :
    |f ξ| ≤ supNormIcc β f := by
  rw [supNormIcc_def]
  exact le_csSup (isCompact_Icc.bddAbove_image (continuous_abs.comp_continuousOn hf))
    (mem_image_of_mem _ hξ)

/-- Pointwise derivative bound $|f'(\xi)| \le \|f'\|_{C[-\beta, \beta]}$ when $f$ is $C^1$ at every
point of $[-\beta, \beta]$ and $\xi \in [-\beta, \beta]$. -/
theorem abs_deriv_le_derivSupNorm {β ξ : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x) (hξ : ξ ∈ Set.Icc (-β) β) :
    |deriv f ξ| ≤ derivSupNorm β f := by
  rw [derivSupNorm_def]
  have hdf_cont : ContinuousOn (deriv f) (Set.Icc (-β) β) := fun x hx ↦
    ((hf x hx).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  exact le_csSup (isCompact_Icc.bddAbove_image (continuous_abs.comp_continuousOn hdf_cont))
    (mem_image_of_mem _ hξ)

/-- Mean-value Lipschitz bound $|f(x) - f(y)| \le \|f'\|_{C[-\beta, \beta]} |x - y|$ on
$[-\beta, \beta]$. -/
theorem abs_sub_le_derivSupNorm_mul {β x y : ℝ} {f : ℝ → ℝ}
    (hf : ∀ z ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f z)
    (hx : x ∈ Set.Icc (-β) β) (hy : y ∈ Set.Icc (-β) β) :
    |f x - f y| ≤ derivSupNorm β f * |x - y| := by
  simpa only [Real.norm_eq_abs] using (convex_Icc (-β) β).norm_image_sub_le_of_norm_deriv_le
    (fun z hz ↦ (hf z hz).differentiableAt (by simp))
    (fun z hz ↦ by simpa [Real.norm_eq_abs] using abs_deriv_le_derivSupNorm hf hz) hy hx

/-- Potential energy lower bound $E_1(\varphi) \ge -C_*$ for continuous $\varphi$ bounded pointwise
by $\beta$ when $0 \le L$ and $F$ is continuous on $[-\beta, \beta]$. -/
theorem allenCahnPotentialEnergy_ge_neg_potentialLowerBound {L β : ℝ} {F : ℝ → ℝ}
    {φ : ℝ × ℝ → ℝ} (hL : 0 ≤ L) (hF : ContinuousOn F (Set.Icc (-β) β))
    (hφ_cont : Continuous φ) (hφ_bound : ∀ p : ℝ × ℝ, |φ p| ≤ β) :
    -potentialLowerBound L β F ≤ allenCahnPotentialEnergy L F φ := by
  let M := max 0 (sSup ((fun x ↦ -F x) '' Set.Icc (-β) β))
  have hbdd : BddAbove ((fun x ↦ -F x) '' Set.Icc (-β) β) :=
    isCompact_Icc.bddAbove_image (continuous_neg.comp_continuousOn hF)
  have hpt : ∀ p : ℝ × ℝ, -M ≤ F (φ p) := fun p ↦ by
    linarith [(le_csSup hbdd (mem_image_of_mem _ (abs_le.mp (hφ_bound p)))).trans
      (le_max_right 0 _)]
  have hmono := boxIntegral_mono hL (continuous_const : Continuous fun _ : ℝ × ℝ ↦ -M)
    (hF.comp_continuous hφ_cont fun p ↦ abs_le.mp (hφ_bound p)) (fun p _ ↦ hpt p)
  rw [boxIntegral_const] at hmono
  calc -potentialLowerBound L β F
    _ = L ^ 2 * (-M) := by rw [potentialLowerBound_def]; ring
    _ ≤ allenCahnPotentialEnergy L F φ := hmono

/-- **Stabilized nonlinear reaction bound**: if $f$ satisfies the MBP sign condition
$f(\beta) \le 0 \le f(-\beta)$, is $C^1$ at every point of $[-\beta, \beta]$, and
$\|f'\|_{C[-\beta, \beta]} \le \kappa$, then $|f(\xi) + \kappa \xi| \le \kappa \beta$ for all
$\xi \in [-\beta, \beta]$. -/
theorem abs_reaction_add_smul_le {β κ ξ : ℝ} {f : ℝ → ℝ}
    (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x)
    (hκ : derivSupNorm β f ≤ κ) (hξ : ξ ∈ Set.Icc (-β) β) :
    |f ξ + κ * ξ| ≤ κ * β := by
  have hmono : ∀ {x y : ℝ}, x ∈ Set.Icc (-β) β → y ∈ Set.Icc (-β) β → x ≤ y →
      f x + κ * x ≤ f y + κ * y := by
    intro x y hx hy hxy
    have hsub := abs_sub_le_derivSupNorm_mul hf_reg hy hx
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hsub
    linarith [neg_le_of_abs_le hsub, mul_le_mul_of_nonneg_right hκ (sub_nonneg.mpr hxy)]
  exact abs_le.mpr
    ⟨by linarith [hmono ⟨le_rfl, by linarith [hξ.1, hξ.2]⟩ hξ hξ.1, hmbp.2],
     by linarith [hmono hξ ⟨by linarith [hξ.1, hξ.2], le_rfl⟩ hξ.2, hmbp.1]⟩

/-- **Weighted step-bound for stabilized ESAV**: if $f$ satisfies $f(\beta) \le 0 \le f(-\beta)$
and is $C^1$ at every point of $[-\beta, \beta]$, $0 < \tau$, $0 < g$, and
$(\tau g)^{-1} + \kappa \ge \|f'\|_{C[-\beta, \beta]}$, then
$|\tau^{-1} \xi + g (f(\xi) + \kappa \xi)| \le (\tau^{-1} + \kappa g) \beta$ for all
$\xi \in [-\beta, \beta]$. -/
theorem abs_inv_dt_add_weight_reaction_le {β τ g κ ξ : ℝ} {f : ℝ → ℝ}
    (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x)
    (hτ : 0 < τ) (hg : 0 < g)
    (hstab : (τ * g)⁻¹ + κ ≥ derivSupNorm β f)
    (hξ : ξ ∈ Set.Icc (-β) β) :
    |τ⁻¹ * ξ + g * (f ξ + κ * ξ)| ≤ (τ⁻¹ + κ * g) * β := by
  have hmul := mul_le_mul_of_nonneg_left (abs_reaction_add_smul_le hmbp hf_reg hstab.ge hξ) hg.le
  have hg_ne : g ≠ 0 := hg.ne'
  have hτ_ne : τ ≠ 0 := hτ.ne'
  have hlhs : g * |f ξ + ((τ * g)⁻¹ + κ) * ξ| = |τ⁻¹ * ξ + g * (f ξ + κ * ξ)| := by
    calc g * |f ξ + ((τ * g)⁻¹ + κ) * ξ|
      _ = |g| * |f ξ + ((τ * g)⁻¹ + κ) * ξ| := by rw [abs_of_pos hg]
      _ = |g * (f ξ + ((τ * g)⁻¹ + κ) * ξ)| := (abs_mul _ _).symm
      _ = |τ⁻¹ * ξ + g * (f ξ + κ * ξ)| := by congr 1; field_simp [hg_ne, hτ_ne]; ring
  have hrhs : g * (((τ * g)⁻¹ + κ) * β) = (τ⁻¹ + κ * g) * β := by
    field_simp [hg_ne, hτ_ne]
  rwa [hlhs, hrhs] at hmul

end NonlinearBounds

/-! ### 4. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Spatially non-constant decaying 2D periodic mode
$$u(t, x, y) = \frac{1}{2} \exp\!\left(-\frac{8 \pi^2 \varepsilon^2 t}{L^2}\right)
  \cos\!\left(\frac{2 \pi x}{L}\right) \cos\!\left(\frac{2 \pi y}{L}\right)$$
solving the linear limit ($f \equiv 0$, $F \equiv 0$) of the Allen–Cahn PDE on $\Omega = (0, L)^2$.
-/
@[expose]
noncomputable def decayingMode2D (L ε : ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2) * Real.exp (-8 * Real.pi ^ 2 * ε ^ 2 * t / L ^ 2) *
    Real.cos (2 * Real.pi * p.1 / L) * Real.cos (2 * Real.pi * p.2 / L)

/-- Definitional unfolding of `decayingMode2D`. -/
theorem decayingMode2D_def (L ε t : ℝ) (p : ℝ × ℝ) :
    decayingMode2D L ε t p =
      (1 / 2) * Real.exp (-8 * Real.pi ^ 2 * ε ^ 2 * t / L ^ 2) *
        Real.cos (2 * Real.pi * p.1 / L) * Real.cos (2 * Real.pi * p.2 / L) := rfl
private lemma hasDerivAt_cos_scaled (k x : ℝ) :
    HasDerivAt (fun z ↦ Real.cos (k * z)) (-k * Real.sin (k * x)) x :=
  (((hasDerivAt_id x).const_mul k).cos).congr_deriv (by dsimp; ring)
private lemma hasDerivAt_sin_scaled (k x : ℝ) :
    HasDerivAt (fun z ↦ Real.sin (k * z)) (k * Real.cos (k * x)) x :=
  (((hasDerivAt_id x).const_mul k).sin).congr_deriv (by dsimp; ring)

/-- `decayingMode2D L ε` is a genuine classical $L$-periodic Allen–Cahn solution for any $0 < L$,
$T \in \mathbb{R}$, and $\varepsilon \in \mathbb{R}$ with $f \equiv 0$. -/
theorem isClassicalAllenCahnSolution_decayingMode2D {L : ℝ} (hL : 0 < L) (T ε : ℝ) :
    IsClassicalAllenCahnSolution L T ε (fun _ ↦ 0) (decayingMode2D L ε 0)
      (decayingMode2D L ε) := by
  have hL_ne : L ≠ 0 := hL.ne'
  let k := 2 * Real.pi / L
  have hk_arg : ∀ z : ℝ, 2 * Real.pi * z / L = k * z := fun z ↦ by dsimp only [k]; ring
  refine ⟨?_, ?_, fun _ ↦ rfl, ?_⟩
  · have heq : Function.uncurry (decayingMode2D L ε) = fun q : ℝ × (ℝ × ℝ) ↦
        (1 / 2) * Real.exp ((-8 * Real.pi ^ 2 * ε ^ 2 / L ^ 2) * q.1) *
          Real.cos (k * q.2.1) * Real.cos (k * q.2.2) := by
      ext ⟨t, x, y⟩; simp only [Function.uncurry_apply_pair, decayingMode2D, hk_arg]; ring_nf
    rw [heq]; fun_prop
  · intro t _ x y
    simp only [decayingMode2D]
    have hx_per : 2 * Real.pi * (x + L) / L = 2 * Real.pi * x / L + 2 * Real.pi := by
      field_simp [hL_ne]
    have hy_per : 2 * Real.pi * (y + L) / L = 2 * Real.pi * y / L + 2 * Real.pi := by
      field_simp [hL_ne]
    exact ⟨by rw [hx_per, Real.cos_add_two_pi], by rw [hy_per, Real.cos_add_two_pi]⟩
  · intro t _ p
    have hpx : ∀ q : ℝ × ℝ, partialX (decayingMode2D L ε t) q =
        (1 / 2) * Real.exp (-8 * Real.pi ^ 2 * ε ^ 2 * t / L ^ 2) *
          Real.cos (k * q.2) * (-k * Real.sin (k * q.1)) := fun q ↦ by
      rw [partialX_def, show (fun x ↦ decayingMode2D L ε t (x, q.2)) = fun x ↦
        ((1 / 2) * Real.exp (-8 * Real.pi ^ 2 * ε ^ 2 * t / L ^ 2) * Real.cos (k * q.2)) *
          Real.cos (k * x) from funext fun x ↦ by simp only [decayingMode2D, hk_arg]; ring]
      exact ((hasDerivAt_cos_scaled k q.1).const_mul _).deriv
    have hpxx : partialXX (decayingMode2D L ε t) p = -k ^ 2 * decayingMode2D L ε t p := by
      rw [partialXX_def, show (fun x ↦ partialX (decayingMode2D L ε t) (x, p.2)) = fun x ↦
        (-(1 / 2) * Real.exp (-8 * Real.pi ^ 2 * ε ^ 2 * t / L ^ 2) * Real.cos (k * p.2) * k) *
          Real.sin (k * x) from funext fun x ↦ by rw [hpx (x, p.2)]; ring,
        ((hasDerivAt_sin_scaled k p.1).const_mul _).deriv]
      simp only [decayingMode2D, hk_arg]; ring
    have hpy : ∀ q : ℝ × ℝ, partialY (decayingMode2D L ε t) q =
        (1 / 2) * Real.exp (-8 * Real.pi ^ 2 * ε ^ 2 * t / L ^ 2) *
          Real.cos (k * q.1) * (-k * Real.sin (k * q.2)) := fun q ↦ by
      rw [partialY_def, show (fun y ↦ decayingMode2D L ε t (q.1, y)) = fun y ↦
        ((1 / 2) * Real.exp (-8 * Real.pi ^ 2 * ε ^ 2 * t / L ^ 2) * Real.cos (k * q.1)) *
          Real.cos (k * y) from funext fun y ↦ by simp only [decayingMode2D, hk_arg] ]
      exact ((hasDerivAt_cos_scaled k q.2).const_mul _).deriv
    have hpyy : partialYY (decayingMode2D L ε t) p = -k ^ 2 * decayingMode2D L ε t p := by
      rw [partialYY_def, show (fun y ↦ partialY (decayingMode2D L ε t) (p.1, y)) = fun y ↦
        (-(1 / 2) * Real.exp (-8 * Real.pi ^ 2 * ε ^ 2 * t / L ^ 2) * Real.cos (k * p.1) * k) *
          Real.sin (k * y) from funext fun y ↦ by rw [hpy (p.1, y)]; ring,
        ((hasDerivAt_sin_scaled k p.2).const_mul _).deriv]
      simp only [decayingMode2D, hk_arg]; ring
    have hdt : deriv (fun s ↦ decayingMode2D L ε s p) t =
        (-8 * Real.pi ^ 2 * ε ^ 2 / L ^ 2) * decayingMode2D L ε t p := by
      let c := (1 / 2) * Real.cos (2 * Real.pi * p.1 / L) * Real.cos (2 * Real.pi * p.2 / L)
      let α := -8 * Real.pi ^ 2 * ε ^ 2 / L ^ 2
      have hfn : (fun s ↦ decayingMode2D L ε s p) = fun s ↦ c * Real.exp (α * s) :=
        funext fun s ↦ by dsimp only [decayingMode2D, c, α]; ring_nf
      have hd : HasDerivAt (fun s ↦ c * Real.exp (α * s)) (c * (Real.exp (α * t) * α)) t :=
        (((hasDerivAt_id t).const_mul α).exp.const_mul c).congr_deriv (by dsimp; ring)
      rw [hfn, hd.deriv]; dsimp only [decayingMode2D, c, α]; ring_nf
    rw [hdt, continuousLaplacian_def, hpxx, hpyy]
    dsimp only [k]; field_simp [hL_ne]; ring

/-- Joint non-vacuity witness on `decayingMode2D`: the solution is spatially non-constant at
$t = 0$, satisfies energy dissipation $E(u(T)) \le E(u(0))$, and satisfies the MBP bound
$|u(t, p)| \le 1$ on $[0, T] \times \mathbb{R}^2$. -/
theorem decayingMode2D_energy_and_mbp {L T ε : ℝ} (hL : 0 < L) (hT : 0 ≤ T) :
    decayingMode2D L ε 0 (0, 0) ≠ decayingMode2D L ε 0 (L / 2, 0) ∧
    allenCahnEnergy L ε (fun _ ↦ 0) (decayingMode2D L ε T) ≤
      allenCahnEnergy L ε (fun _ ↦ 0) (decayingMode2D L ε 0) ∧
    ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, |decayingMode2D L ε t p| ≤ 1 := by
  have hsol := isClassicalAllenCahnSolution_decayingMode2D hL T ε
  refine ⟨?_, ?_, ?_⟩
  · have hL_ne : L ≠ 0 := hL.ne'
    have h00 : decayingMode2D L ε 0 (0, 0) = 1 / 2 := by simp [decayingMode2D]
    have half_arg : 2 * Real.pi * (L / 2) / L = Real.pi := by field_simp [hL_ne]
    have hL2 : decayingMode2D L ε 0 (L / 2, 0) = -1 / 2 := by
      simp only [decayingMode2D, mul_zero, zero_div, Real.exp_zero, Real.cos_zero, half_arg,
        Real.cos_pi]; ring
    linarith
  · exact allenCahnEnergy_antitone hL.le contDiff_const
      (fun _ ↦ (hasDerivAt_const _ (0 : ℝ)).congr_deriv (by ring)) hsol
      ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  · refine continuous_allenCahn_mbp hL contDiff_const ⟨le_rfl, le_rfl⟩ hsol fun p ↦ ?_
    simp only [decayingMode2D, mul_zero, zero_div, Real.exp_zero, mul_one]
    calc |(1 / 2) * Real.cos (2 * Real.pi * p.1 / L) * Real.cos (2 * Real.pi * p.2 / L)|
      _ = (1 / 2) * |Real.cos (2 * Real.pi * p.1 / L)| * |Real.cos (2 * Real.pi * p.2 / L)| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ (1 / 2) * 1 * 1 := by
          gcongr <;> exact Real.abs_cos_le_one _
      _ ≤ 1 := by norm_num

/-- Exact computation $\|f'\|_{C[-1, 1]} = 2$ for the cubic double-well reaction
$f(u) = u - u^3$. -/
theorem derivSupNorm_doubleWell_one :
    derivSupNorm 1 (fun u : ℝ ↦ u - u ^ 3) = 2 := by
  have hderiv : ∀ u : ℝ, deriv (fun z : ℝ ↦ z - z ^ 3) u = 1 - 3 * u ^ 2 := fun u ↦
    (((hasDerivAt_id u).sub (hasDerivAt_pow 3 u)).congr_deriv (by ring)).deriv
  have hreg : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ContDiffAt ℝ 1 (fun z : ℝ ↦ z - z ^ 3) u :=
    fun u _ ↦ (contDiff_id.sub (contDiff_id.pow 3)).contDiffAt
  apply le_antisymm
  · rw [derivSupNorm_def]
    refine csSup_le ⟨|(deriv (fun z : ℝ ↦ z - z ^ 3) 0)|,
      ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    dsimp only
    rw [hderiv u]
    exact abs_le.mpr ⟨by nlinarith [hu.1, hu.2], by nlinarith [sq_nonneg u]⟩
  · have hle := abs_deriv_le_derivSupNorm hreg (ξ := 1) ⟨by norm_num, by norm_num⟩
    rw [hderiv 1] at hle; norm_num at hle; exact hle

/-- Non-vacuity witness for `abs_reaction_add_smul_le` on the cubic double-well reaction
$f(u) = u - u^3$ with $\beta = 1$ and sharp threshold $\kappa = 2 = \|f'\|_{C[-1, 1]}$. -/
theorem doubleWell_reaction_add_two_mul_abs_le :
    ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, |(ξ - ξ ^ 3) + 2 * ξ| ≤ 2 := by
  intro ξ hξ
  have hmbp : SatisfiesMBPCondition 1 (fun u : ℝ ↦ u - u ^ 3) := by
    rw [satisfiesMBPCondition_def]; norm_num
  have hreg : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ContDiffAt ℝ 1 (fun z : ℝ ↦ z - z ^ 3) u :=
    fun u _ ↦ (contDiff_id.sub (contDiff_id.pow 3)).contDiffAt
  have h := abs_reaction_add_smul_le hmbp hreg derivSupNorm_doubleWell_one.le hξ
  simpa only [mul_one] using h

/-- **Hypothesis-sharpness counterexample** for `abs_reaction_add_smul_le`: for the cubic
double-well reaction $f(u) = u - u^3$ and $\beta = 1$, taking $\kappa = 1 < 2 =
\|f'\|_{C[-1, 1]}$ violates $|f(\xi) + \kappa \xi| \le \kappa \beta$ at $\xi = 3 / 4 \in [-1, 1]$.
-/
theorem not_doubleWell_reaction_add_one_mul_abs_le :
    ¬ ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, |(ξ - ξ ^ 3) + 1 * ξ| ≤ 1 * 1 := by
  intro hall
  have h := hall (3 / 4) ⟨by norm_num, by norm_num⟩
  norm_num at h

end Witnesses

end Papers.arxiv_2203_06829
