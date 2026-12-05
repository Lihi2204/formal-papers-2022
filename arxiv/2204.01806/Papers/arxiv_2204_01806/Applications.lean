/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Boris S. Mordukhovich, Dat
   Ba Tran, "Inexact reduced gradient methods in nonconvex optimization", arXiv:2204.01806,
   https://arxiv.org/abs/2204.01806. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2204_01806.Defs
public import Papers.arxiv_2204_01806.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.PSeries

/-!
# Applications and Benchmark Objectives for IRG Methods (`arXiv:2204.01806v1`)

This module formalizes the mathematical foundations of the Section 6 applications and smooth
global-optimization benchmark functions from:

- Pham Duy Khanh, Boris S. Mordukhovich, Dat Ba Tran,
  *Inexact reduced gradient methods in nonconvex optimization*, `arXiv:2204.01806v1` (2022).

## Main declarations

### Section 6.1: Least Absolute Deviations (LAD) and Moreau Envelope
- `ladObj`, `continuous_ladObj`, `convexOn_ladObj` — the LAD objective `g(x) = ‖A x - b‖₁`
  (`\eqref{LAD}`), its continuity, and its global convexity.
- `ladMoreauEnv`, `ladProx` — unit-parameter Moreau envelope `e_g` and proximal mapping `Prox_g`
  (`\eqref{Moreau}`, `\eqref{phi lambda}`).
- `hasGradientAt_ladMoreauEnv`, `gradient_ladMoreauEnv`, `lipschitzWith_gradient_ladMoreauEnv`,
  `contDiff_ladMoreauEnv`, `descentCondition_one_ladMoreauEnv` — `C¹`-smoothness, gradient formula
  `∇ e_g(x) = x - Prox_g(x)` (`\eqref{gradientMoreau}`), `1`-Lipschitz gradient, and `1`-descent.
- `isStationaryPoint_ladMoreauEnv_iff_isMinOn` — exact equivalence between stationary points of
  `e_g` and global minimizers of `g`.
- `norm_sub_ladProx_le_of_moreau_gap` — strong-convexity inexact proximal error bound linking
  suboptimality `\eqref{def omega}` to `\eqref{ineq IRG}` and `\eqref{ineq lambda eps}`.
- `summable_ippm_delta_of_gt_two` — summability of the IPPM tolerance sequence
  `δ_k = √(2 (k + 1)^{-p})` for all `p > 2` (covering `p = 4` and `p = 2.1`).

### Section 6.2: Dixon & Price and Rosenbrock 1 Benchmark Functions
- `dixonPriceObj`, `dixonCoord`, `dixonMinPos`, `dixonMinAlt` — Dixon & Price objective and its
  closed-form recursive global minimizers, with nonnegativity, `C¹`-smoothness, distinctness, and
  exact zero-locus / global-minimizer characterizations for `n ≥ 2` and `n = 1`.
- `rosenbrockObj`, `rosenbrockMin` — Rosenbrock 1 objective and its unique global minimizer
  `(1, ..., 1)` for `n ≥ 2`, with nonnegativity, `C¹`-smoothness, and exact zero-locus /
  global-minimizer characterizations.

## Source correspondence

Compiled `main.tex` (`arXiv:2204.01806v1`), Section 6:
Subsection 6.1 (lines 1250–1292: `\eqref{LAD}`, `\eqref{Moreau}`, `\eqref{phi lambda}`,
`\eqref{gradientMoreau}`, `\eqref{ineq IRG}`, `\eqref{ineq lambda eps}`, `\eqref{def omega}`) and
Subsection 6.2 (lines 1363–1381: Dixon & Price and Rosenbrock 1 benchmark functions).

## Formalization Notes

None for the results formalized in this file.
-/

public section

open Filter Set
open scoped BigOperators Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2204_01806

/-! ### Section 6.1: Least Absolute Deviations (LAD) and Moreau Envelope -/

section LADMoreauEnvelope

/-- Objective function `g(x) = ‖A x - b‖₁` of the Least Absolute Deviations (`LAD`) curve-fitting
problem (`\eqref{LAD}`, `main.tex:1253–1256`). -/
def ladObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin m, |∑ j : Fin n, A i j * x j - b i|

/-- Definitional equality unfolding `ladObj`. -/
theorem ladObj_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ladObj A b = fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin m, |∑ j : Fin n, A i j * x j - b i| := by
  rfl

/-- Evaluation formula for `ladObj`. -/
@[simp]
theorem ladObj_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ladObj A b x = ∑ i : Fin m, |∑ j : Fin n, A i j * x j - b i| := by
  rfl

/-- The LAD objective `ladObj A b` is everywhere nonnegative. -/
theorem ladObj_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ladObj A b x := by
  rw [ladObj_apply]
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The LAD objective `g(x) = ‖A x - b‖₁` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_ladObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Continuous (ladObj A b) := by
  rw [ladObj_def]
  have hcoord : ∀ j : Fin n, Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) := fun j ↦
    PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j
  have hsum : ∀ i : Fin m,
      Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, A i j * x j) := by
    intro i
    have hind : ∀ s : Finset (Fin n),
        Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j ∈ s, A i j * x j) := by
      intro s
      refine Finset.induction_on s ?_ fun j t hj ih ↦ ?_
      · simpa using continuous_const
      · simp_rw [Finset.sum_insert hj]
        exact (continuous_const.mul (hcoord j)).add ih
    exact hind Finset.univ
  have hterm : ∀ i : Fin m,
      Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ |∑ j : Fin n, A i j * x j - b i|) :=
    fun i ↦ ((hsum i).sub continuous_const).abs
  have hind : ∀ s : Finset (Fin m),
      Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        ∑ i ∈ s, |∑ j : Fin n, A i j * x j - b i|) := by
    intro s
    refine Finset.induction_on s ?_ fun i t hi ih ↦ ?_
    · simpa using continuous_const
    · simp_rw [Finset.sum_insert hi]
      exact (hterm i).add ih
  exact hind Finset.univ

/-- The LAD objective `g(x) = ‖A x - b‖₁` is convex on `EuclideanSpace ℝ (Fin n)`
(`main.tex:1257, 1267`). -/
theorem convexOn_ladObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ConvexOn ℝ Set.univ (ladObj A b) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  simp only [ladObj_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcomb : ∑ j : Fin n, A i j * (s • x + t • y) j - b i =
      s * (∑ j : Fin n, A i j * x j - b i) + t * (∑ j : Fin n, A i j * y j - b i) := by
    have hsum : ∑ j : Fin n, A i j * (s • x + t • y) j =
        s * (∑ j : Fin n, A i j * x j) + t * (∑ j : Fin n, A i j * y j) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum]
    have hb : b i = s * b i + t * b i := by rw [← add_mul, hst, one_mul]
    linarith
  rw [hcomb]
  calc |s * (∑ j : Fin n, A i j * x j - b i) + t * (∑ j : Fin n, A i j * y j - b i)|
      ≤ |s * (∑ j : Fin n, A i j * x j - b i)| + |t * (∑ j : Fin n, A i j * y j - b i)| :=
        abs_add_le _ _
    _ = s * |∑ j : Fin n, A i j * x j - b i| + t * |∑ j : Fin n, A i j * y j - b i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]

private lemma isProper_ladObj_ereal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    TauCeti.IsProper (fun y : EuclideanSpace ℝ (Fin n) ↦ (ladObj A b y : EReal)) :=
  TauCeti.isProper_coe (ladObj A b)

private lemma convex_epigraph_ladObj_ereal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | (ladObj A b p.1 : EReal) ≤ p.2} := by
  intro p hp q hq s t hs ht hst
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hp hq ⊢
  have hconv := (convexOn_ladObj A b).2 (Set.mem_univ p.1) (Set.mem_univ q.1) hs ht hst
  simp only [smul_eq_mul] at hconv
  change ladObj A b (s • p.1 + t • q.1) ≤ s * p.2 + t * q.2
  nlinarith

private lemma lowerSemicontinuous_ladObj_ereal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    LowerSemicontinuous (fun y : EuclideanSpace ℝ (Fin n) ↦ (ladObj A b y : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_ladObj A b)).lowerSemicontinuous

/-- Unit-parameter Moreau envelope `e_g` of the LAD objective (`\eqref{Moreau}`,
`\eqref{phi lambda}`, `main.tex:1260–1266`). -/
noncomputable def ladMoreauEnv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TauCeti.moreauEnvelope ((↑) ∘ ladObj A b) 1 x

/-- Definitional equality unfolding `ladMoreauEnv`. -/
theorem ladMoreauEnv_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ladMoreauEnv A b = TauCeti.moreauEnvelope (fun y ↦ (ladObj A b y : EReal)) 1 := by
  rfl

/-- Evaluation formula for `ladMoreauEnv`. -/
@[simp]
theorem ladMoreauEnv_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ladMoreauEnv A b x = TauCeti.moreauEnvelope ((↑) ∘ ladObj A b) 1 x := by
  rfl

/-- Unit-parameter proximal mapping `Prox_g` of the LAD objective (`\eqref{Moreau}`,
`\eqref{phi lambda}`, `main.tex:1260–1266`). -/
noncomputable def ladProx {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  TauCeti.proximalMap ((↑) ∘ ladObj A b) 1 x

/-- Definitional equality unfolding `ladProx`. -/
theorem ladProx_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ladProx A b = TauCeti.proximalMap (fun y ↦ (ladObj A b y : EReal)) 1 := by
  rfl

/-- Evaluation formula for `ladProx`. -/
@[simp]
theorem ladProx_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ladProx A b x = TauCeti.proximalMap ((↑) ∘ ladObj A b) 1 x := by
  rfl

/-- Fréchet gradient of `ladMoreauEnv A b` at `x` (`\eqref{gradientMoreau}`,
`main.tex:1267–1270`). -/
theorem hasGradientAt_ladMoreauEnv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (ladMoreauEnv A b) (x - ladProx A b x) x := by
  have h := TauCeti.hasGradientAt_moreauEnvelope
    (isProper_ladObj_ereal A b) (convex_epigraph_ladObj_ereal A b)
    (lowerSemicontinuous_ladObj_ereal A b) zero_lt_one x
  rw [ladMoreauEnv_def, ladProx_def]
  simpa only [NNReal.coe_one, inv_one, one_smul] using h

/-- Closed-form gradient formula `∇ e_g(x) = x - Prox_g(x)` (`\eqref{gradientMoreau}`,
`main.tex:1268–1270`). -/
theorem gradient_ladMoreauEnv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (ladMoreauEnv A b) x = x - ladProx A b x :=
  (hasGradientAt_ladMoreauEnv A b x).gradient

/-- Global differentiability of `ladMoreauEnv A b`. -/
theorem differentiable_ladMoreauEnv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Differentiable ℝ (ladMoreauEnv A b) :=
  fun x ↦ (hasGradientAt_ladMoreauEnv A b x).differentiableAt

/-- The gradient `∇ (ladMoreauEnv A b)` is globally `1`-Lipschitz (`main.tex:1267`). -/
theorem lipschitzWith_gradient_ladMoreauEnv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    LipschitzWith 1 (∇ (ladMoreauEnv A b)) := by
  have h := TauCeti.lipschitzWith_gradient_moreauEnvelope
    (isProper_ladObj_ereal A b) (convex_epigraph_ladObj_ereal A b)
    (lowerSemicontinuous_ladObj_ereal A b) zero_lt_one
  rw [ladMoreauEnv_def]
  simpa only [inv_one] using h

/-- The Moreau envelope `ladMoreauEnv A b` is globally `C¹`-smooth (`main.tex:1267`). -/
theorem contDiff_ladMoreauEnv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ContDiff ℝ 1 (ladMoreauEnv A b) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨differentiable_ladMoreauEnv A b, ?_⟩
  have hfderiv : fderiv ℝ (ladMoreauEnv A b) =
      fun x ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ (ladMoreauEnv A b) x) := by
    ext x v
    have hf : HasFDerivAt (ladMoreauEnv A b)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ (ladMoreauEnv A b) x)) x :=
      hasGradientAt_iff_hasFDerivAt.mp (differentiable_ladMoreauEnv A b x).hasGradientAt
    rw [hf.fderiv]
  rw [hfderiv]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp
    (lipschitzWith_gradient_ladMoreauEnv A b).continuous

/-- The Moreau envelope `ladMoreauEnv A b` satisfies the `1`-descent condition (`main.tex:1267`,
`1273`). -/
theorem descentCondition_one_ladMoreauEnv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    DescentCondition 1 (ladMoreauEnv A b) := by
  refine descentCondition_of_lipschitz_gradient zero_lt_one
    (differentiable_ladMoreauEnv A b) (fun x y ↦ ?_)
  have h := (lipschitzWith_gradient_ladMoreauEnv A b).dist_le_mul x y
  simpa [dist_eq_norm] using h

/-- Exact equivalence between stationary points of `ladMoreauEnv A b` and global minimizers of
`ladObj A b` (`main.tex:1271`). -/
theorem isStationaryPoint_ladMoreauEnv_iff_isMinOn {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsStationaryPoint (ladMoreauEnv A b) x ↔ IsMinOn (ladObj A b) Set.univ x := by
  rw [isStationaryPoint_iff, gradient_ladMoreauEnv, sub_eq_zero, eq_comm, ladProx_def,
    TauCeti.proximalMap_eq_self_iff_isMinOn (isProper_ladObj_ereal A b)
      (convex_epigraph_ladObj_ereal A b) (lowerSemicontinuous_ladObj_ereal A b) zero_lt_one x]
  constructor
  · intro h y hy
    exact EReal.coe_le_coe_iff.1 (h hy)
  · intro h y hy
    exact EReal.coe_le_coe_iff.2 (h hy)

/-- Strong-convexity inexact proximal error bound (`\eqref{def omega}` implies `\eqref{ineq IRG}`
and `\eqref{ineq lambda eps}`, `main.tex:1281–1285`): if `φ_x(p) ≤ e_g(x) + ε² / 2` with `0 ≤ ε`,
then `‖p - Prox_g(x)‖ ≤ ε` and `‖(x - p) - ∇ e_g(x)‖ ≤ ε`. -/
theorem norm_sub_ladProx_le_of_moreau_gap {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x p : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : ladObj A b p + (1 / 2 : ℝ) * ‖p - x‖ ^ 2 ≤ ladMoreauEnv A b x + ε ^ 2 / 2) :
    ‖p - ladProx A b x‖ ≤ ε ∧ ‖(x - p) - ∇ (ladMoreauEnv A b) x‖ ≤ ε := by
  have hsc := TauCeti.moreauEnvelope_add_div_le_toReal_add_div
    (isProper_ladObj_ereal A b) (convex_epigraph_ladObj_ereal A b)
    (lowerSemicontinuous_ladObj_ereal A b) zero_lt_one x (z := p) (EReal.coe_ne_top _)
  simp only [EReal.toReal_coe, NNReal.coe_one, mul_one] at hsc
  have hsc' : ladMoreauEnv A b x + ‖p - ladProx A b x‖ ^ 2 / 2 ≤
      ladObj A b p + (1 / 2 : ℝ) * ‖p - x‖ ^ 2 := by
    rw [ladMoreauEnv_def, ladProx_def, norm_sub_rev p x]
    linarith
  have hsq : ‖p - ladProx A b x‖ ^ 2 ≤ ε ^ 2 := by linarith
  have hprox : ‖p - ladProx A b x‖ ≤ ε := by nlinarith [norm_nonneg (p - ladProx A b x)]
  refine ⟨hprox, ?_⟩
  rw [gradient_ladMoreauEnv]
  have heq : (x - p) - (x - ladProx A b x) = -(p - ladProx A b x) := by abel
  rw [heq, norm_neg]
  exact hprox

/-- IPPM tolerance summability (`main.tex:1291`): for any exponent `p > 2` (covering `p = 4` and
`p = 2.1`), setting `ω_k = (k + 1)^{-p}` and `δ_k = √(2 ω_k)` ensures `∑ δ_k < ∞` as required by
`\eqref{ineq lambda eps}`. -/
theorem summable_ippm_delta_of_gt_two {p : ℝ} (hp : 2 < p) :
    Summable (fun k : ℕ ↦ Real.sqrt (2 * ((k : ℝ) + 1) ^ (-p))) := by
  have hbase : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (p / 2))⁻¹) :=
    Real.summable_nat_rpow_inv.2 (by linarith)
  have hshift : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (p / 2))⁻¹) :=
    (summable_nat_add_iff 1).2 hbase
  have hmul : Summable (fun k : ℕ ↦ Real.sqrt 2 * (((k + 1 : ℕ) : ℝ) ^ (p / 2))⁻¹) :=
    hshift.mul_left (Real.sqrt 2)
  refine hmul.congr fun k ↦ ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Nat.cast_add, Nat.cast_one, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_eq_rpow (((k : ℝ) + 1) ^ (-p)), ← Real.rpow_mul hk_pos.le,
    ← Real.rpow_neg hk_pos.le]
  congr 2
  ring

end LADMoreauEnvelope

/-! ### Section 6.2: Dixon & Price and Rosenbrock 1 Benchmark Functions -/

section DixonPrice

/-- The Dixon & Price smooth benchmark function (`main.tex:1366`) on `EuclideanSpace ℝ (Fin n)`
(`n > 0`): `(x 0 - 1)^2 + ∑_{i=0}^{n-2} (i + 2) * (2 * x (i + 1)^2 - x i)^2`. -/
def dixonPriceObj {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (x ⟨0, hn⟩ - 1) ^ 2 +
    ∑ i : Fin (n - 1),
      ((i.val : ℝ) + 2) * (2 * (x ⟨i.val + 1, by omega⟩) ^ 2 - x ⟨i.val, by omega⟩) ^ 2

/-- Definitional equality unfolding `dixonPriceObj`. -/
theorem dixonPriceObj_def {n : ℕ} (hn : 0 < n) :
    dixonPriceObj hn = fun x : EuclideanSpace ℝ (Fin n) ↦
      (x ⟨0, hn⟩ - 1) ^ 2 +
        ∑ i : Fin (n - 1),
          ((i.val : ℝ) + 2) * (2 * (x ⟨i.val + 1, by omega⟩) ^ 2 - x ⟨i.val, by omega⟩) ^ 2 := by
  rfl

/-- Evaluation formula for `dixonPriceObj`. -/
@[simp]
theorem dixonPriceObj_apply {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    dixonPriceObj hn x =
      (x ⟨0, hn⟩ - 1) ^ 2 +
        ∑ i : Fin (n - 1),
          ((i.val : ℝ) + 2) * (2 * (x ⟨i.val + 1, by omega⟩) ^ 2 - x ⟨i.val, by omega⟩) ^ 2 := by
  rfl

/-- Positive recursive coordinate sequence of the Dixon & Price global minimizer
(`main.tex:1369–1372`): `dixonCoord 0 = 1` and `dixonCoord (k + 1) = √(dixonCoord k / 2)`. -/
noncomputable def dixonCoord : ℕ → ℝ
  | 0 => 1
  | k + 1 => Real.sqrt (dixonCoord k / 2)

/-- Base value `dixonCoord 0 = 1`. -/
@[simp]
theorem dixonCoord_zero : dixonCoord 0 = 1 := by
  rfl

/-- Recursive step `dixonCoord (k + 1) = √(dixonCoord k / 2)`. -/
@[simp]
theorem dixonCoord_succ (k : ℕ) : dixonCoord (k + 1) = Real.sqrt (dixonCoord k / 2) := by
  rfl

/-- Every coordinate `dixonCoord k` is strictly positive. -/
theorem dixonCoord_pos (k : ℕ) : 0 < dixonCoord k := by
  induction k with
  | zero => norm_num
  | succ k ih => exact Real.sqrt_pos.2 (half_pos ih)

private lemma two_mul_dixonCoord_succ_sq (k : ℕ) :
    2 * (dixonCoord (k + 1)) ^ 2 = dixonCoord k := by
  rw [dixonCoord_succ, Real.sq_sqrt (half_pos (dixonCoord_pos k)).le]
  ring

/-- Positive global minimizer `x*` of the Dixon & Price function (`main.tex:1369–1372`). -/
noncomputable def dixonMinPos {n : ℕ} (hn : 0 < n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ if i = ⟨0, hn⟩ then 1 else dixonCoord i.val)

/-- Definitional equality unfolding `dixonMinPos`. -/
theorem dixonMinPos_def {n : ℕ} (hn : 0 < n) :
    dixonMinPos hn =
      WithLp.toLp 2 (fun i : Fin n ↦ if i = ⟨0, hn⟩ then 1 else dixonCoord i.val) := by
  rfl

/-- Coordinate formula for `dixonMinPos`. -/
@[simp]
theorem dixonMinPos_apply {n : ℕ} (hn : 0 < n) (i : Fin n) :
    dixonMinPos hn i = dixonCoord i.val := by
  change (if i = ⟨0, hn⟩ then 1 else dixonCoord i.val) = dixonCoord i.val
  split_ifs with h
  · subst h; rfl
  · rfl

/-- Second global minimizer `y*` of the Dixon & Price function (`main.tex:1374`), agreeing with
`dixonMinPos` on coordinates `0, ..., n - 2` and negating the last coordinate `n - 1`. -/
noncomputable def dixonMinAlt {n : ℕ} (hn : 0 < n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦
    if i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ then -dixonCoord i.val else dixonCoord i.val)

/-- Definitional equality unfolding `dixonMinAlt`. -/
theorem dixonMinAlt_def {n : ℕ} (hn : 0 < n) :
    dixonMinAlt hn =
      WithLp.toLp 2 (fun i : Fin n ↦
        if i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ then
          -dixonCoord i.val
        else dixonCoord i.val) := by
  rfl

/-- Coordinate formula for `dixonMinAlt`. -/
@[simp]
theorem dixonMinAlt_apply {n : ℕ} (hn : 0 < n) (i : Fin n) :
    dixonMinAlt hn i =
      if i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ then -dixonCoord i.val else dixonCoord i.val := by
  rfl

/-- The Dixon & Price objective is everywhere nonnegative (`main.tex:1367`). -/
theorem dixonPriceObj_nonneg {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ dixonPriceObj hn x := by
  rw [dixonPriceObj_apply]
  refine add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact mul_nonneg (by positivity) (sq_nonneg _)

/-- The Dixon & Price objective is globally `C¹`-smooth (`main.tex:1362, 1366`). -/
theorem contDiff_dixonPriceObj {n : ℕ} (hn : 0 < n) :
    ContDiff ℝ 1 (dixonPriceObj hn) := by
  have hcoord : ∀ j : Fin n, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  rw [dixonPriceObj_def]
  refine (((hcoord ⟨0, hn⟩).sub contDiff_const).pow 2).add ?_
  refine ContDiff.sum fun i _ ↦ ?_
  exact contDiff_const.mul
    (((contDiff_const.mul ((hcoord ⟨i.val + 1, by omega⟩).pow 2)).sub
      (hcoord ⟨i.val, by omega⟩)).pow 2)

/-- The positive recursive point `dixonMinPos hn` achieves global minimum `0`
(`main.tex:1367–1373`). -/
theorem dixonPriceObj_dixonMinPos {n : ℕ} (hn : 0 < n) :
    dixonPriceObj hn (dixonMinPos hn) = 0 := by
  rw [dixonPriceObj_apply]
  have h0 : (dixonMinPos hn ⟨0, hn⟩ - 1) ^ 2 = 0 := by simp
  have hsum : ∑ i : Fin (n - 1),
      ((i.val : ℝ) + 2) *
        (2 * (dixonMinPos hn ⟨i.val + 1, by omega⟩) ^ 2 -
          dixonMinPos hn ⟨i.val, by omega⟩) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [dixonMinPos_apply, two_mul_dixonCoord_succ_sq, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
  rw [h0, hsum, add_zero]

/-- For `n ≥ 2`, the sign-flipped partner `dixonMinAlt hn` also achieves global minimum `0`
(`main.tex:1367, 1374`). -/
theorem dixonPriceObj_dixonMinAlt {n : ℕ} (hn : 0 < n) (hn2 : 2 ≤ n) :
    dixonPriceObj hn (dixonMinAlt hn) = 0 := by
  rw [dixonPriceObj_apply]
  have h0ne : (⟨0, hn⟩ : Fin n) ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
    intro h
    have := congrArg Fin.val h
    dsimp at this
    omega
  have h0 : (dixonMinAlt hn ⟨0, hn⟩ - 1) ^ 2 = 0 := by
    simp [h0ne]
  have hsum : ∑ i : Fin (n - 1),
      ((i.val : ℝ) + 2) *
        (2 * (dixonMinAlt hn ⟨i.val + 1, by omega⟩) ^ 2 -
          dixonMinAlt hn ⟨i.val, by omega⟩) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hine : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
      intro h
      have := congrArg Fin.val h
      dsimp at this
      omega
    have hsq : (dixonMinAlt hn ⟨i.val + 1, by omega⟩) ^ 2 = (dixonCoord (i.val + 1)) ^ 2 := by
      rw [dixonMinAlt_apply]
      split_ifs <;> simp
    rw [hsq, dixonMinAlt_apply, ite_eq_right hine, two_mul_dixonCoord_succ_sq, sub_self,
      zero_pow (by norm_num), mul_zero]
  rw [h0, hsum, add_zero]

/-- The two Dixon & Price solutions `dixonMinAlt hn` and `dixonMinPos hn` are distinct
(`main.tex:1367, 1374`). -/
theorem dixonMinAlt_ne_dixonMinPos {n : ℕ} (hn : 0 < n) :
    dixonMinAlt hn ≠ dixonMinPos hn := by
  intro heq
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hlast := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v last) heq
  simp only [dixonMinAlt_apply, dixonMinPos_apply, last, ↓reduceIte] at hlast
  linarith [dixonCoord_pos (n - 1)]

/-- Exact characterization of all global minimizers of the Dixon & Price function for `n ≥ 2`
(`main.tex:1367–1374`): `dixonPriceObj hn x = 0` iff `x = dixonMinPos hn` or `x = dixonMinAlt hn`.
-/
theorem dixonPriceObj_eq_zero_iff {n : ℕ} (hn : 0 < n) (hn2 : 2 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    dixonPriceObj hn x = 0 ↔ x = dixonMinPos hn ∨ x = dixonMinAlt hn := by
  constructor
  · intro hzero
    rw [dixonPriceObj_apply] at hzero
    have hsum_nonneg : 0 ≤ ∑ i : Fin (n - 1),
        ((i.val : ℝ) + 2) * (2 * (x ⟨i.val + 1, by omega⟩) ^ 2 - x ⟨i.val, by omega⟩) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
    have h0sq : (x ⟨0, hn⟩ - 1) ^ 2 = 0 := by linarith [sq_nonneg (x ⟨0, hn⟩ - 1)]
    have hsum_zero : ∑ i : Fin (n - 1),
        ((i.val : ℝ) + 2) * (2 * (x ⟨i.val + 1, by omega⟩) ^ 2 - x ⟨i.val, by omega⟩) ^ 2 = 0 := by
      linarith [sq_nonneg (x ⟨0, hn⟩ - 1)]
    have hx0 : x ⟨0, hn⟩ = 1 := sub_eq_zero.1 (sq_eq_zero_iff.1 h0sq)
    have hrec : ∀ (k : ℕ) (hk : k < n - 1),
        2 * (x ⟨k + 1, by omega⟩) ^ 2 = x ⟨k, by omega⟩ := by
      intro k hk
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (by positivity : (0 : ℝ) ≤ (i.val : ℝ) + 2) (sq_nonneg _)).1
        hsum_zero ⟨k, hk⟩ (Finset.mem_univ _)
      have hpos : ((k : ℝ) + 2) ≠ 0 := by positivity
      have hsq0 : (2 * (x ⟨k + 1, by omega⟩) ^ 2 - x ⟨k, by omega⟩) ^ 2 = 0 :=
        (mul_eq_zero.1 hterm).resolve_left hpos
      exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
    have hinit : ∀ (k : ℕ) (hk : k < n - 1), x ⟨k, by omega⟩ = dixonCoord k := by
      intro k
      induction k with
      | zero =>
        intro _
        simpa [dixonCoord_zero] using hx0
      | succ k ih =>
        intro hk
        have hprev : x ⟨k, by omega⟩ = dixonCoord k := ih (by omega)
        have hsq : (x ⟨k + 1, by omega⟩) ^ 2 = dixonCoord k / 2 := by
          have h1 := hrec k (by omega)
          rw [hprev] at h1
          linarith
        have hnonneg : 0 ≤ x ⟨k + 1, by omega⟩ := by
          rw [← hrec (k + 1) hk]
          positivity
        rw [dixonCoord_succ, ← hsq, Real.sqrt_sq hnonneg]
    have hlast_sq : (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ^ 2 = (dixonCoord (n - 1)) ^ 2 := by
      have h1 := hrec (n - 2) (by omega)
      have hprev := hinit (n - 2) (by omega)
      have hidx : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
        ext; dsimp; omega
      have hsucc : dixonCoord (n - 1) = dixonCoord ((n - 2) + 1) := by
        congr 1; omega
      rw [hidx, hprev] at h1
      rw [hsucc]
      linarith [two_mul_dixonCoord_succ_sq (n - 2)]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hlast_sq with hpos | hneg
    · left
      refine PiLp.ext fun i ↦ ?_
      rw [dixonMinPos_apply]
      by_cases hi : i.val < n - 1
      · exact hinit i.val hi
      · have hival : i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
          ext; dsimp; omega
        subst hival
        exact hpos
    · right
      refine PiLp.ext fun i ↦ ?_
      rw [dixonMinAlt_apply]
      split_ifs with hi
      · subst hi
        exact hneg
      · have hlt : i.val < n - 1 := by
          have hne : i.val ≠ n - 1 := fun h ↦ hi (Fin.ext h)
          omega
        exact hinit i.val hlt
  · rintro (rfl | rfl)
    · exact dixonPriceObj_dixonMinPos hn
    · exact dixonPriceObj_dixonMinAlt hn hn2

/-- Global minimizer characterization of the Dixon & Price function for `n ≥ 2`
(`main.tex:1367–1374`). -/
theorem isMinOn_dixonPriceObj_iff {n : ℕ} (hn : 0 < n) (hn2 : 2 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (dixonPriceObj hn) Set.univ x ↔ x = dixonMinPos hn ∨ x = dixonMinAlt hn := by
  rw [← dixonPriceObj_eq_zero_iff hn hn2]
  constructor
  · intro hmin
    have hle : dixonPriceObj hn x ≤ dixonPriceObj hn (dixonMinPos hn) := hmin (Set.mem_univ _)
    rw [dixonPriceObj_dixonMinPos hn] at hle
    exact le_antisymm hle (dixonPriceObj_nonneg hn x)
  · intro hzero y _
    rw [hzero]
    exact dixonPriceObj_nonneg hn y

/-- Exact characterization of the unique global minimizer of the Dixon & Price function for
`n = 1`: `dixonPriceObj Nat.zero_lt_one x = 0` iff `x = dixonMinPos Nat.zero_lt_one`. -/
theorem dixonPriceObj_eq_zero_iff_one (x : EuclideanSpace ℝ (Fin 1)) :
    dixonPriceObj Nat.zero_lt_one x = 0 ↔ x = dixonMinPos Nat.zero_lt_one := by
  constructor
  · intro hzero
    rw [dixonPriceObj_apply] at hzero
    have hsum0 : ∑ i : Fin (1 - 1), ((i.val : ℝ) + 2) *
        (2 * (x ⟨i.val + 1, by omega⟩) ^ 2 - x ⟨i.val, by omega⟩) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (by simp)
    rw [hsum0, add_zero] at hzero
    have hx0 : x ⟨0, Nat.zero_lt_one⟩ = 1 := sub_eq_zero.1 (sq_eq_zero_iff.1 hzero)
    refine PiLp.ext fun i ↦ ?_
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero i
    subst hi
    simpa [dixonMinPos_apply] using hx0
  · rintro rfl
    exact dixonPriceObj_dixonMinPos Nat.zero_lt_one

end DixonPrice

section Rosenbrock

/-- The Rosenbrock 1 smooth benchmark function (`main.tex:1378`) on `EuclideanSpace ℝ (Fin n)`:
`∑_{i=0}^{n-2} (100 * (x (i + 1) - (x i)^2)^2 + (x i - 1)^2)`. -/
def rosenbrockObj {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin (n - 1),
    (100 * (x ⟨i.val + 1, by omega⟩ - (x ⟨i.val, by omega⟩) ^ 2) ^ 2 +
      (x ⟨i.val, by omega⟩ - 1) ^ 2)

/-- Definitional equality unfolding `rosenbrockObj`. -/
theorem rosenbrockObj_def (n : ℕ) :
    rosenbrockObj (n := n) = fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin (n - 1),
        (100 * (x ⟨i.val + 1, by omega⟩ - (x ⟨i.val, by omega⟩) ^ 2) ^ 2 +
          (x ⟨i.val, by omega⟩ - 1) ^ 2) := by
  rfl

/-- Evaluation formula for `rosenbrockObj`. -/
@[simp]
theorem rosenbrockObj_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    rosenbrockObj x =
      ∑ i : Fin (n - 1),
        (100 * (x ⟨i.val + 1, by omega⟩ - (x ⟨i.val, by omega⟩) ^ 2) ^ 2 +
          (x ⟨i.val, by omega⟩ - 1) ^ 2) := by
  rfl

/-- All-ones global minimizer `(1, ..., 1)` of the Rosenbrock 1 function (`main.tex:1380`). -/
def rosenbrockMin (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))

/-- Definitional equality unfolding `rosenbrockMin`. -/
theorem rosenbrockMin_def (n : ℕ) :
    rosenbrockMin n = WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := by
  rfl

/-- Coordinate formula for `rosenbrockMin`. -/
@[simp]
theorem rosenbrockMin_apply (n : ℕ) (i : Fin n) :
    rosenbrockMin n i = 1 := by
  rfl

/-- The Rosenbrock 1 objective is everywhere nonnegative (`main.tex:1380`). -/
theorem rosenbrockObj_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ rosenbrockObj x := by
  rw [rosenbrockObj_apply]
  exact Finset.sum_nonneg fun _ _ ↦ add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (sq_nonneg _)

/-- The Rosenbrock 1 objective is globally `C¹`-smooth (`main.tex:1362, 1378`). -/
theorem contDiff_rosenbrockObj {n : ℕ} :
    ContDiff ℝ 1 (rosenbrockObj (n := n)) := by
  have hcoord : ∀ j : Fin n, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  rw [rosenbrockObj_def]
  refine ContDiff.sum fun i _ ↦ ?_
  have h1 : ContDiff ℝ 1
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        100 * (x ⟨i.val + 1, by omega⟩ - (x ⟨i.val, by omega⟩) ^ 2) ^ 2) :=
    contDiff_const.mul
      (((hcoord ⟨i.val + 1, by omega⟩).sub ((hcoord ⟨i.val, by omega⟩).pow 2)).pow 2)
  have h2 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ (x ⟨i.val, by omega⟩ - 1) ^ 2) :=
    ((hcoord ⟨i.val, by omega⟩).sub contDiff_const).pow 2
  exact h1.add h2

/-- The all-ones vector `rosenbrockMin n` achieves global minimum `0` (`main.tex:1380`). -/
theorem rosenbrockObj_rosenbrockMin (n : ℕ) :
    rosenbrockObj (rosenbrockMin n) = 0 := by
  rw [rosenbrockObj_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp

/-- Exact characterization of the unique global minimizer `(1, ..., 1)` of the Rosenbrock 1 function
for `n ≥ 2` (`main.tex:1380`). -/
theorem rosenbrockObj_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    rosenbrockObj x = 0 ↔ x = rosenbrockMin n := by
  constructor
  · intro hzero
    rw [rosenbrockObj_apply] at hzero
    have hterm : ∀ i : Fin (n - 1),
        100 * (x ⟨i.val + 1, by omega⟩ - (x ⟨i.val, by omega⟩) ^ 2) ^ 2 +
          (x ⟨i.val, by omega⟩ - 1) ^ 2 = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)).1
        hzero i (Finset.mem_univ _)
    have hpair : ∀ (k : ℕ) (hk : k < n - 1),
        x ⟨k, by omega⟩ = 1 ∧ x ⟨k + 1, by omega⟩ = 1 := by
      intro k hk
      have h := hterm ⟨k, hk⟩
      have h1 : (x ⟨k, by omega⟩ - 1) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x ⟨k + 1, by omega⟩ - (x ⟨k, by omega⟩) ^ 2),
          sq_nonneg (x ⟨k, by omega⟩ - 1)]
      have h2 : (x ⟨k + 1, by omega⟩ - (x ⟨k, by omega⟩) ^ 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x ⟨k + 1, by omega⟩ - (x ⟨k, by omega⟩) ^ 2),
          sq_nonneg (x ⟨k, by omega⟩ - 1)]
      have hxk : x ⟨k, by omega⟩ = 1 := sub_eq_zero.1 (sq_eq_zero_iff.1 h1)
      have hxk1 : x ⟨k + 1, by omega⟩ = (x ⟨k, by omega⟩) ^ 2 :=
        sub_eq_zero.1 (sq_eq_zero_iff.1 h2)
      exact ⟨hxk, by rw [hxk1, hxk, one_pow]⟩
    refine PiLp.ext fun i ↦ ?_
    rw [rosenbrockMin_apply]
    by_cases hi : i.val < n - 1
    · exact (hpair i.val hi).1
    · have hprev := (hpair (n - 2) (by omega)).2
      have hidx : (⟨n - 2 + 1, by omega⟩ : Fin n) = i := by
        ext; dsimp; omega
      rwa [hidx] at hprev
  · rintro rfl
    exact rosenbrockObj_rosenbrockMin n

/-- Global minimizer characterization of the Rosenbrock 1 function for `n ≥ 2`
(`main.tex:1380`). -/
theorem isMinOn_rosenbrockObj_iff {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (rosenbrockObj (n := n)) Set.univ x ↔ x = rosenbrockMin n := by
  rw [← rosenbrockObj_eq_zero_iff hn]
  constructor
  · intro hmin
    have hle : rosenbrockObj x ≤ rosenbrockObj (rosenbrockMin n) := hmin (Set.mem_univ _)
    rw [rosenbrockObj_rosenbrockMin n] at hle
    exact le_antisymm hle (rosenbrockObj_nonneg x)
  · intro hzero y _
    rw [hzero]
    exact rosenbrockObj_nonneg y

end Rosenbrock

end Papers.arxiv_2204_01806
