module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marat S. Mukhametzhanov, "High Precision
   Differentiation Techniques for Data-Driven Solution of Nonlinear PDEs by Physics-Informed
   Neural Networks", arXiv:2210.00518 (2022-10-02), https://arxiv.org/abs/2210.00518v1. Original
   paper copyright (c) 2022 Marat S. Mukhametzhanov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement
   by the original author is implied. See README.md. -/

public import Papers.arxiv_2210_00518.Algorithm
public import Papers.arxiv_2210_00518.AlgorithmRemarks
public import PaperLib.NumericalAnalysis.Approximation.GridError
public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Benchmarks: Shifted NRMSE and Heat, Diffusion, and Wave Propagation Equations

Formalizes Section 4 of Marat S. Mukhametzhanov, *High Precision Differentiation Techniques for
Data-Driven Solution of Nonlinear PDEs by Physics-Informed Neural Networks* (`arXiv:2210.00518v1`,
lines 191–361):
1. **Shifted NRMSE** (Eq. (14), line 198): `paperNRMSE`, nonnegativity, strictly positive
   denominator, definiteness, RMSE bridge, $L^\infty$ bound, and constant-profile witness.
2. **Heat equation** (Eq. (15), lines 203–253): `heatRHS`, `heatIC`, `heatExact`,
   smoothness, scalar & system PDE satisfaction, Dirichlet BCs, time derivatives, Algorithm 1
   recovery, and quantitative Taylor/NRMSE bounds for $\alpha = 0.4, L = 1, n = 1, t \in [0, 0.1]$.
3. **Forced diffusion equation** (Eq. (20), lines 284–312): `diffusionRHS`,
   `diffusionIC`, `diffusionExact`, smoothness, scalar & system PDE satisfaction, Dirichlet BCs at
   $x = \pm 1$, time derivatives, Algorithm 1 derivative/coefficient recovery, and Taylor bounds.
4. **Wave propagation equation** (Eq. (25), lines 313–360) **& lines 322–329
   discrepancy**: `waveExact`, `waveCosFactor`, `waveSecondOrderRHS`, `waveFirstOrderRHS`,
   `waveIC₀`, `waveIC₁`, smoothness, second-order & first-order PDE satisfaction via
   `secondOrderPDESystemEquiv`, mod-4 derivatives, odd-order vanishing at $t = 0$, Algorithm 1
   recovery (general and $A = C = 1$), Taylor bounds, and right Dirichlet BC characterization.

## Main declarations

- `Papers.arxiv_2210_00518.paperNRMSE`, `Papers.arxiv_2210_00518.paperNRMSE_def`,
  `Papers.arxiv_2210_00518.paperNRMSE_denominator_pos`,
  `Papers.arxiv_2210_00518.paperNRMSE_nonneg`, `Papers.arxiv_2210_00518.paperNRMSE_self`,
  `Papers.arxiv_2210_00518.paperNRMSE_eq_zero_iff`,
  `Papers.arxiv_2210_00518.paperNRMSE_eq_rootMeanSquareError_div`,
  `Papers.arxiv_2210_00518.paperNRMSE_le_of_forall_abs_sub_le`,
  `Papers.arxiv_2210_00518.paperNRMSE_const_pos_witness`
- `Papers.arxiv_2210_00518.heatRHS`, `Papers.arxiv_2210_00518.heatRHS_def`,
  `Papers.arxiv_2210_00518.heatIC`, `Papers.arxiv_2210_00518.heatIC_def`,
  `Papers.arxiv_2210_00518.heatExact`, `Papers.arxiv_2210_00518.heatExact_def`,
  `Papers.arxiv_2210_00518.heatExact_at_zero`, `Papers.arxiv_2210_00518.contDiff_heatExact`,
  `Papers.arxiv_2210_00518.heatExact_solves_pde`,
  `Papers.arxiv_2210_00518.heatExact_dirichlet_bc`,
  `Papers.arxiv_2210_00518.heatExact_iteratedDeriv_time`,
  `Papers.arxiv_2210_00518.heatExact_paperAlg_recovers`,
  `Papers.arxiv_2210_00518.heatExact_benchmark_params_err_bound`,
  `Papers.arxiv_2210_00518.heatExact_benchmark_ten_err_witness`
- `Papers.arxiv_2210_00518.diffusionRHS`, `Papers.arxiv_2210_00518.diffusionRHS_def`,
  `Papers.arxiv_2210_00518.diffusionIC`, `Papers.arxiv_2210_00518.diffusionIC_def`,
  `Papers.arxiv_2210_00518.diffusionExact`, `Papers.arxiv_2210_00518.diffusionExact_def`,
  `Papers.arxiv_2210_00518.diffusionExact_at_zero`,
  `Papers.arxiv_2210_00518.contDiff_diffusionExact`,
  `Papers.arxiv_2210_00518.diffusionExact_solves_pde`,
  `Papers.arxiv_2210_00518.diffusionExact_dirichlet_bc`,
  `Papers.arxiv_2210_00518.diffusionExact_iteratedDeriv_time`,
  `Papers.arxiv_2210_00518.diffusionExact_paperAlg_recovers`,
  `Papers.arxiv_2210_00518.diffusionExact_taylor_error_bound`,
  `Papers.arxiv_2210_00518.diffusionExact_benchmark_ten_err_witness`
- `Papers.arxiv_2210_00518.waveExact`, `Papers.arxiv_2210_00518.waveExact_def`,
  `Papers.arxiv_2210_00518.waveCosFactor`, `Papers.arxiv_2210_00518.waveCosFactor_def`,
  `Papers.arxiv_2210_00518.waveCosFactor_zero`,
  `Papers.arxiv_2210_00518.waveCosFactor_odd_at_zero`,
  `Papers.arxiv_2210_00518.waveCosFactor_even_at_zero`,
  `Papers.arxiv_2210_00518.abs_waveCosFactor_le_one`,
  `Papers.arxiv_2210_00518.waveSecondOrderRHS`,
  `Papers.arxiv_2210_00518.waveSecondOrderRHS_def`,
  `Papers.arxiv_2210_00518.waveFirstOrderRHS`,
  `Papers.arxiv_2210_00518.waveFirstOrderRHS_def`,
  `Papers.arxiv_2210_00518.waveFirstOrderRHS_apply_zero`,
  `Papers.arxiv_2210_00518.waveFirstOrderRHS_apply_one`,
  `Papers.arxiv_2210_00518.waveIC₀`, `Papers.arxiv_2210_00518.waveIC₀_def`,
  `Papers.arxiv_2210_00518.waveIC₁`, `Papers.arxiv_2210_00518.waveIC₁_def`,
  `Papers.arxiv_2210_00518.contDiff_waveExact`,
  `Papers.arxiv_2210_00518.waveExact_solves_secondOrder`,
  `Papers.arxiv_2210_00518.waveExact_solves_firstOrder`,
  `Papers.arxiv_2210_00518.waveExact_iteratedDeriv_time`,
  `Papers.arxiv_2210_00518.waveExact_odd_iteratedDeriv_zero`,
  `Papers.arxiv_2210_00518.waveExact_paperAlg_recovers`,
  `Papers.arxiv_2210_00518.waveExact_unit_paperAlg_recovers`,
  `Papers.arxiv_2210_00518.waveExact_unit_taylor_error_bound`,
  `Papers.arxiv_2210_00518.waveExact_bc_left`,
  `Papers.arxiv_2210_00518.waveExact_bc_right_counterexample`,
  `Papers.arxiv_2210_00518.waveExact_bc_right_of_nat`,
  `Papers.arxiv_2210_00518.waveExact_bc_right_iff`

## Source correspondence

`pde_diff.tex` (`arXiv:2210.00518v1`, Section 4, lines 191–361):
- Eq. (14) (198): `paperNRMSE` and NRMSE properties.
- Section 4.1, Eq. (15) (203–253): `heatRHS`, `heatIC`, `heatExact`,
  `heatExact_solves_pde`, `heatExact_dirichlet_bc`, `heatExact_iteratedDeriv_time`,
  `heatExact_paperAlg_recovers`, `heatExact_benchmark_params_err_bound`.
- Section 4.2, Eq. (20) (284–312): `diffusionRHS`, `diffusionIC`, `diffusionExact`,
  `diffusionExact_solves_pde`, `diffusionExact_dirichlet_bc`, `diffusionExact_iteratedDeriv_time`,
  `diffusionExact_paperAlg_recovers`, `diffusionExact_taylor_error_bound`.
- Section 4.3, Eq. (25) (313–360): `waveExact`, `waveCosFactor`, `waveSecondOrderRHS`,
  `waveFirstOrderRHS`, `waveIC₀`, `waveIC₁`, `waveExact_solves_secondOrder`,
  `waveExact_solves_firstOrder`, `waveExact_iteratedDeriv_time`, `waveExact_odd_iteratedDeriv_zero`,
  `waveExact_paperAlg_recovers`, `waveExact_unit_paperAlg_recovers`,
  `waveExact_unit_taylor_error_bound`.

## Formalization notes

- **Lines 322–329 (Wave equation right Dirichlet boundary condition)**: Under $A > 0$ in Eq. (26),
  $U(0, x) = \sin(\pi x) + \sin(A\pi x)$ and $U(t, x) = \sin(\pi x)\cos(C\pi t) +
  \sin(A\pi x)\cos(AC\pi t)$ (Eq. (28)) satisfy $U(t, 0) = 0$ (`waveExact_bc_left`), but
  $U(0, 1) = \sin(A\pi) \ne 0$ whenever $A \notin \mathbb{N}$ (`waveExact_bc_right_iff`),
  violating $U(t, 1) = 0$ (Eq. (27)). In particular, `waveExact_bc_right_counterexample` proves for
  $A = 1/2 > 0$ and any $C > 0$ that `waveExact C (1 / 2) (0, 1) = 1 ≠ 0`, whereas
  `waveExact_bc_right_of_nat` restores $U(t, 1) = 0$ for all $t$ when $A \in \mathbb{N}$.
-/

public section

namespace Papers.arxiv_2210_00518

open PaperLib Set
open scoped ContDiff Nat

/-! ### Shared Calculus Helpers -/

private lemma iteratedDeriv_exp_const_mul (c : ℝ) (i : ℕ) :
    iteratedDeriv i (fun t : ℝ ↦ Real.exp (c * t)) = fun t ↦ c ^ i * Real.exp (c * t) := by
  induction i with
  | zero => ext t; simp
  | succ i ih =>
    ext t; rw [iteratedDeriv_succ, ih]
    simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using
      ((((hasDerivAt_id' t).const_mul c).exp).const_mul (c ^ i)).deriv

private lemma partial_exp_mul_sin (c κ : ℝ) (p : ℝ × ℝ) :
    let U : ℝ × ℝ → ℝ := fun q ↦ Real.exp (c * q.1) * Real.sin (κ * q.2)
    partialFst U p = c * U p ∧ partialSnd (partialSnd U) p = -(κ ^ 2) * U p := by
  intro U; refine ⟨?_, ?_⟩
  · rw [partialFst_def, (((hasDerivAt_id' p.1).const_mul c).exp.mul_const
      (Real.sin (κ * p.2))).deriv]
    dsimp only [U]; ring
  · have h1 : (fun ξ : ℝ ↦ partialSnd U (p.1, ξ)) =
        fun ξ ↦ Real.exp (c * p.1) * (κ * Real.cos (κ * ξ)) := funext fun ξ ↦ by
      rw [partialSnd_def, (((hasDerivAt_id' ξ).const_mul κ).sin.const_mul
        (Real.exp (c * p.1))).deriv]
      ring
    rw [partialSnd_def, h1, ((((hasDerivAt_id' p.2).const_mul κ).cos.const_mul κ).const_mul
      (Real.exp (c * p.1))).deriv]
    dsimp only [U]; ring

private lemma iteratedDeriv_exp_mul_sin (c κ : ℝ) (i : ℕ) (t x : ℝ) :
    iteratedDeriv i (fun s ↦ Real.exp (c * s) * Real.sin (κ * x)) t =
      c ^ i * (Real.exp (c * t) * Real.sin (κ * x)) := by
  rw [show (fun s ↦ Real.exp (c * s) * Real.sin (κ * x)) =
      fun s ↦ Real.sin (κ * x) * Real.exp (c * s) from funext fun s ↦ mul_comm _ _,
    iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
  ring

private lemma partialFst_const_fin1 {U : ℝ × ℝ → ℝ} (hU : ContDiff ℝ 1 U) (p : ℝ × ℝ)
    (j : Fin 1) : partialFst (fun q (_ : Fin 1) ↦ U q) p j = partialFst U p :=
  TaylorJet.partialFst_pi_apply isOpen_univ (contDiffOn_pi.mpr fun (_ : Fin 1) ↦ hU.contDiffOn)
    (mem_univ p) j

private lemma partialSnd_const_fin1 {U : ℝ × ℝ → ℝ} (hU : ContDiff ℝ 1 U) (p : ℝ × ℝ)
    (j : Fin 1) : partialSnd (fun q (_ : Fin 1) ↦ U q) p j = partialSnd U p :=
  TaylorJet.partialSnd_pi_apply isOpen_univ (contDiffOn_pi.mpr fun (_ : Fin 1) ↦ hU.contDiffOn)
    (mem_univ p) j

private lemma isFirstOrder_of_fin1_scalar {f : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ} {U : ℝ × ℝ → ℝ}
    (hU : ContDiff ℝ 2 U)
    (h : IsScalarFirstOrderPDESolutionOn (fun _ _ uxx t x ↦ f uxx t x) g 0 univ univ U) :
    IsFirstOrderPDESolutionOn
      (fun (_ _ : Fin 1 → ℝ) (uxx : Fin 1 → ℝ) (t x : ℝ) (j : Fin 1) ↦ f (uxx j) t x)
      (fun x _ ↦ g x) 0 univ univ (fun p _ ↦ U p) := by
  rw [isFirstOrderPDESolutionOn_def]; rw [isScalarFirstOrderPDESolutionOn_iff] at h
  have hU1 : ContDiff ℝ 1 U := hU.of_le one_le_two
  have hU_snd1 : ContDiff ℝ 1 (partialSnd U) := contDiffOn_univ.mp
    (((by norm_num : (1 : WithTop ℕ∞) + 1 = 2) ▸ hU.contDiffOn).partialSnd isOpen_univ)
  refine ⟨fun x hx ↦ funext fun _ ↦ h.1 x hx, fun p hp ↦ funext fun j ↦ ?_⟩
  rw [partialFst_const_fin1 hU1 p j]
  have hsnd : partialSnd (fun q (_ : Fin 1) ↦ U q) = fun q (_ : Fin 1) ↦ partialSnd U q :=
    funext fun q ↦ funext fun i ↦ partialSnd_const_fin1 hU1 q i
  rw [hsnd, partialSnd_const_fin1 hU_snd1 p j]; exact h.2 p hp

private lemma one_le_sqrt_card_mul_gridRange_add_one {ι : Type*} [Fintype ι] [Nonempty ι]
    (yTrue : ι → ℝ) :
    1 ≤ Real.sqrt (Fintype.card ι : ℝ) * (NumericalAnalysis.gridRange yTrue + 1) := by
  have hcard : (1 : ℝ) ≤ Real.sqrt (Fintype.card ι : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr Fintype.card_pos)
  nlinarith [NumericalAnalysis.gridRange_nonneg yTrue]

/-! ### 1. Shifted Grid-Size-Normalized NRMSE (Eq. (14)) -/

section PaperNRMSE

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Shifted grid-size-normalized root mean square error from Eq. (14) of `arXiv:2210.00518v1`:
`‖yTrue - yApprox‖₂ / (|ι| * (gridRange yTrue + 1))`. -/
@[expose] noncomputable def paperNRMSE (yTrue yApprox : ι → ℝ) : ℝ :=
  NumericalAnalysis.l2GridNorm (yTrue - yApprox) /
    ((Fintype.card ι : ℝ) * (NumericalAnalysis.gridRange yTrue + 1))

/-- Definitional expansion of `Papers.arxiv_2210_00518.paperNRMSE`. -/
theorem paperNRMSE_def (yTrue yApprox : ι → ℝ) :
    paperNRMSE yTrue yApprox = NumericalAnalysis.l2GridNorm (yTrue - yApprox) /
      ((Fintype.card ι : ℝ) * (NumericalAnalysis.gridRange yTrue + 1)) := rfl

/-- The denominator `|ι| * (gridRange yTrue + 1)` of `paperNRMSE` is always strictly positive. -/
theorem paperNRMSE_denominator_pos (yTrue : ι → ℝ) :
    0 < (Fintype.card ι : ℝ) * (NumericalAnalysis.gridRange yTrue + 1) :=
  mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
    (by linarith [NumericalAnalysis.gridRange_nonneg yTrue])

/-- `paperNRMSE` is always nonnegative. -/
theorem paperNRMSE_nonneg (yTrue yApprox : ι → ℝ) : 0 ≤ paperNRMSE yTrue yApprox :=
  div_nonneg (NumericalAnalysis.l2GridNorm_nonneg _) (paperNRMSE_denominator_pos yTrue).le

@[simp, grind =]
theorem paperNRMSE_self (yTrue : ι → ℝ) : paperNRMSE yTrue yTrue = 0 := by
  rw [paperNRMSE_def, sub_self, NumericalAnalysis.l2GridNorm_zero, zero_div]

/-- Definiteness: `paperNRMSE yTrue yApprox = 0` if and only if `yTrue = yApprox`. -/
theorem paperNRMSE_eq_zero_iff (yTrue yApprox : ι → ℝ) :
    paperNRMSE yTrue yApprox = 0 ↔ yTrue = yApprox := by
  rw [paperNRMSE_def, div_eq_zero_iff, or_iff_left (paperNRMSE_denominator_pos yTrue).ne',
    NumericalAnalysis.l2GridNorm_eq_zero_iff, sub_eq_zero]

/-- Exact bridge between `paperNRMSE` and `NumericalAnalysis.rootMeanSquareError`:
`paperNRMSE yTrue yApprox = rootMeanSquareError yApprox yTrue / (√|ι| * (gridRange yTrue + 1))`. -/
theorem paperNRMSE_eq_rootMeanSquareError_div (yTrue yApprox : ι → ℝ) :
    paperNRMSE yTrue yApprox = NumericalAnalysis.rootMeanSquareError yApprox yTrue /
      (Real.sqrt (Fintype.card ι : ℝ) * (NumericalAnalysis.gridRange yTrue + 1)) := by
  rw [paperNRMSE_def, NumericalAnalysis.rootMeanSquareError_eq_l2GridNorm_div_sqrt_card,
    div_div, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- Uniform ($L^\infty$) upper bound for `paperNRMSE`: if `|yTrue i - yApprox i| ≤ M` at every
grid node, then `paperNRMSE yTrue yApprox ≤ M / (√|ι| * (gridRange yTrue + 1))`. -/
theorem paperNRMSE_le_of_forall_abs_sub_le {yTrue yApprox : ι → ℝ} {M : ℝ}
    (h : ∀ i, |yTrue i - yApprox i| ≤ M) :
    paperNRMSE yTrue yApprox ≤
      M / (Real.sqrt (Fintype.card ι : ℝ) * (NumericalAnalysis.gridRange yTrue + 1)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hM : 0 ≤ M := (abs_nonneg _).trans (h i₀)
  have hrmse : NumericalAnalysis.rootMeanSquareError yApprox yTrue ≤ M :=
    NumericalAnalysis.rootMeanSquareError_le_of_forall_abs_sub_le hM fun i ↦ by
      simpa only [abs_sub_comm] using h i
  rw [paperNRMSE_eq_rootMeanSquareError_div]
  exact div_le_div_of_nonneg_right hrmse
    (mul_nonneg (Real.sqrt_nonneg _) (by linarith [NumericalAnalysis.gridRange_nonneg yTrue]))

omit [Fintype ι] [Nonempty ι] in
/-- Non-vacuity witness on `Fin 2`: on a constant zero reference profile and a nonzero
approximation, `paperNRMSE = 1 / 2 > 0`, while unshifted `normalizedRootMeanSquareError` is `0`. -/
theorem paperNRMSE_const_pos_witness :
    let yTrue : Fin 2 → ℝ := fun _ ↦ 0
    let yApprox : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    paperNRMSE yTrue yApprox = 1 / 2 ∧ 0 < paperNRMSE yTrue yApprox ∧
      NumericalAnalysis.normalizedRootMeanSquareError yApprox yTrue = 0 := by
  intro yTrue yApprox
  have hl2 : NumericalAnalysis.l2GridNorm (yTrue - yApprox) = 1 := by
    rw [NumericalAnalysis.l2GridNorm_def, Fin.sum_univ_two]; norm_num [yTrue, yApprox]
  have hval : paperNRMSE yTrue yApprox = 1 / 2 := by
    rw [paperNRMSE_def, hl2, NumericalAnalysis.gridRange_const]; norm_num
  exact ⟨hval, by rw [hval]; norm_num,
    NumericalAnalysis.normalizedRootMeanSquareError_eq_zero_of_gridRange_eq_zero
      (NumericalAnalysis.gridRange_const 0)⟩

end PaperNRMSE

/-! ### 2. Heat Equation -/

section HeatEquation

/-- Right-hand side `F(u, u_x, u_{xx}, t, x) = α · u_{xx}` of the heat equation. -/
@[expose] def heatRHS (α : ℝ) : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ → ℝ → Fin 1 → ℝ :=
  fun _ _ uxx _ _ j ↦ α * uxx j

/-- Definitional characterization of `Papers.arxiv_2210_00518.heatRHS`. -/
theorem heatRHS_def (α : ℝ) (u ux uxx : Fin 1 → ℝ) (t x : ℝ) (j : Fin 1) :
    heatRHS α u ux uxx t x j = α * uxx j := rfl

/-- Initial condition `U(0, x) = sin (n π x / L)` for the heat equation. -/
@[expose]
noncomputable def heatIC (L : ℝ) (n : ℕ) (x : ℝ) : ℝ := Real.sin ((n : ℝ) * Real.pi * x / L)

/-- Definitional characterization of `Papers.arxiv_2210_00518.heatIC`. -/
theorem heatIC_def (L : ℝ) (n : ℕ) (x : ℝ) :
    heatIC L n x = Real.sin ((n : ℝ) * Real.pi * x / L) := rfl

/-- Exact solution `U(t, x) = exp (-n² π² α t / L²) · sin (n π x / L)` of `Eq. (15)`. -/
@[expose] noncomputable def heatExact (α L : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(n : ℝ) ^ 2 * Real.pi ^ 2 * α * p.1 / L ^ 2) *
    Real.sin ((n : ℝ) * Real.pi * p.2 / L)

/-- Definitional characterization of `Papers.arxiv_2210_00518.heatExact`. -/
theorem heatExact_def (α L : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    heatExact α L n p = Real.exp (-(n : ℝ) ^ 2 * Real.pi ^ 2 * α * p.1 / L ^ 2) *
      Real.sin ((n : ℝ) * Real.pi * p.2 / L) := rfl

@[simp, grind =]
theorem heatExact_at_zero (α L : ℝ) (n : ℕ) (x : ℝ) :
    heatExact α L n (0, x) = heatIC L n x := by rw [heatExact_def, heatIC_def]; simp

/-- Smoothness (`C^k` for every `k : WithTop ℕ∞`) of `heatExact`. -/
theorem contDiff_heatExact (k : WithTop ℕ∞) (α L : ℝ) (n : ℕ) : ContDiff ℝ k (heatExact α L n) :=
  ((Real.contDiff_exp.comp ((contDiff_const.mul contDiff_fst).div_const _)).mul
    (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_snd).div_const _)))

/-- For `L ≠ 0`, `heatExact α L n` solves `U_t = α U_{xx}` on `univ` as both a scalar PDE and a
`Fin 1`-system for `heatRHS α`. -/
theorem heatExact_solves_pde (α : ℝ) {L : ℝ} (hL : L ≠ 0) (n : ℕ) :
    IsScalarFirstOrderPDESolutionOn (fun _ _ uxx _ _ ↦ α * uxx) (heatIC L n) 0 univ univ
        (heatExact α L n) ∧
      IsFirstOrderPDESolutionOn (heatRHS α) (fun x _ ↦ heatIC L n x) 0 univ univ
        (fun p _ ↦ heatExact α L n p) := by
  have hUeq : heatExact α L n =
      fun q : ℝ × ℝ ↦ Real.exp ((-(n : ℝ) ^ 2 * Real.pi ^ 2 * α / L ^ 2) * q.1) *
        Real.sin (((n : ℝ) * Real.pi / L) * q.2) := by ext q; rw [heatExact_def]; ring_nf
  have hscalar : IsScalarFirstOrderPDESolutionOn (fun _ _ uxx _ _ ↦ α * uxx) (heatIC L n) 0
      univ univ (heatExact α L n) := by
    rw [isScalarFirstOrderPDESolutionOn_iff]
    refine ⟨fun x _ ↦ heatExact_at_zero α L n x, fun p _ ↦ ?_⟩
    obtain ⟨ht, hxx⟩ := partial_exp_mul_sin (-(n : ℝ) ^ 2 * Real.pi ^ 2 * α / L ^ 2)
      ((n : ℝ) * Real.pi / L) p
    rw [← hUeq] at ht hxx; rw [ht, hxx]; field_simp [hL]
  exact ⟨hscalar, isFirstOrder_of_fin1_scalar (contDiff_heatExact 2 α L n) hscalar⟩

/-- Dirichlet boundary conditions `U(t, 0) = 0` and (for `L ≠ 0`) `U(t, L) = 0` for `heatExact`. -/
theorem heatExact_dirichlet_bc (α L : ℝ) (n : ℕ) (t : ℝ) :
    heatExact α L n (t, 0) = 0 ∧ (L ≠ 0 → heatExact α L n (t, L) = 0) := by
  refine ⟨by rw [heatExact_def]; simp, fun hL ↦ ?_⟩
  rw [heatExact_def, mul_div_cancel_right₀ _ hL, Real.sin_nat_mul_pi, mul_zero]

/-- Exact $i$-th time derivative of `heatExact` (Eq. (19)):
`∂_t^i U(t, x) = (-n² π² α / L²)^i · U(t, x)`. -/
theorem heatExact_iteratedDeriv_time (α L : ℝ) (n i : ℕ) (t x : ℝ) :
    iteratedDeriv i (fun s ↦ heatExact α L n (s, x)) t =
      (-(n : ℝ) ^ 2 * Real.pi ^ 2 * α / L ^ 2) ^ i * heatExact α L n (t, x) := by
  have hslice : (fun s ↦ heatExact α L n (s, x)) =
      fun s ↦ Real.exp ((-(n : ℝ) ^ 2 * Real.pi ^ 2 * α / L ^ 2) * s) *
        Real.sin (((n : ℝ) * Real.pi / L) * x) := by ext s; rw [heatExact_def]; ring_nf
  rw [hslice, iteratedDeriv_exp_mul_sin, heatExact_def]; ring_nf

private lemma contDiffAt_heatRHS (α : ℝ) (K : ℕ)
    (pt : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ × ℝ) :
    ContDiffAt ℝ K (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ × ℝ ↦
      heatRHS α q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) pt :=
  (contDiff_pi.mpr fun j ↦ by dsimp only [heatRHS]; fun_prop).contDiffAt

/-- For `L ≠ 0`, `paperAlgDeriv (heatRHS α)` and `paperAlgJet (heatRHS α)` recover the exact
time derivatives and Taylor coefficients of `heatExact` at `t = 0` for all `i ≤ K`. -/
theorem heatExact_paperAlg_recovers (α : ℝ) {L : ℝ} (hL : L ≠ 0) (n K : ℕ) (x : ℝ) :
    (∀ {i : ℕ}, i ≤ K →
      paperAlgDeriv (heatRHS α) (fun ξ _ ↦ heatIC L n ξ) K i x 0 =
        (-(n : ℝ) ^ 2 * Real.pi ^ 2 * α / L ^ 2) ^ i * heatIC L n x) ∧
    (∀ {i : ℕ}, i ≤ K →
      TruncatedPolynomial.coeff i (paperAlgJet (heatRHS α) (fun ξ _ ↦ heatIC L n ξ) K K x 0) =
        (-(n : ℝ) ^ 2 * Real.pi ^ 2 * α / L ^ 2) ^ i * heatIC L n x / (i ! : ℝ)) ∧
    paperAlgJet (heatRHS α) (fun ξ _ ↦ heatIC L n ξ) K K x 0 =
      TaylorJet.taylorJet K (fun t ↦ heatExact α L n (t, x)) 0 := by
  have hsol := (heatExact_solves_pde α hL n).2
  have hY : ContDiffOn ℝ (K + 2 : ℕ) (fun p (_ : Fin 1) ↦ heatExact α L n p) univ :=
    contDiffOn_pi.mpr fun (_ : Fin 1) ↦ (contDiff_heatExact _ α L n).contDiffOn
  have hF := contDiffAt_heatRHS α K ((fun p _ ↦ heatExact α L n p) (0, x),
    partialSnd (fun p _ ↦ heatExact α L n p) (0, x),
    partialSnd (partialSnd (fun p _ ↦ heatExact α L n p)) (0, x), 0, x)
  have hjet := paperAlg_recovers_taylorJet isOpen_univ (mem_univ (0, x))
    (fun _ _ ↦ mem_univ _) hsol hY hF 0
  refine ⟨fun {i} hi ↦ ?_, fun {i} hi ↦ ?_, hjet⟩
  · rw [paperAlg_recovers_timeDerivs isOpen_univ (mem_univ (0, x)) (fun _ _ ↦ mem_univ _)
      hsol hY hF hi 0, heatExact_iteratedDeriv_time, heatExact_at_zero]
  · rw [hjet, TaylorJet.coeff_taylorJet_of_le hi, heatExact_iteratedDeriv_time, heatExact_at_zero]

/-- Quantitative pointwise and `paperNRMSE` error bounds for the heat benchmark parameters
`α = 0.4, L = 1, n = 1` over `t ∈ [0, 0.1]`. -/
theorem heatExact_benchmark_params_err_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : ℕ) (X : ι → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 0.1) :
    (∀ x, |heatExact 0.4 1 1 (t, x) -
        paperAlgTaylorEval (heatRHS 0.4) (fun ξ _ ↦ heatIC 1 1 ξ) K x 0 t| ≤
      (0.4 * Real.pi ^ 2 * t) ^ (K + 1) / ((K + 1)! : ℝ)) ∧
    paperNRMSE (fun i ↦ heatExact 0.4 1 1 (t, X i))
        (fun i ↦ paperAlgTaylorEval (heatRHS 0.4) (fun ξ _ ↦ heatIC 1 1 ξ) K (X i) 0 t) ≤
      ((0.4 * Real.pi ^ 2 * 0.1) ^ (K + 1) / ((K + 1)! : ℝ)) /
        (Real.sqrt (Fintype.card ι : ℝ) *
          (NumericalAnalysis.gridRange (fun i ↦ heatExact 0.4 1 1 (t, X i)) + 1)) := by
  let YHeat : ℝ × ℝ → Fin 1 → ℝ := fun p _ ↦ heatExact 0.4 1 1 p
  have hsol : IsFirstOrderPDESolutionOn (heatRHS 0.4) (fun ξ _ ↦ heatIC 1 1 ξ) 0 univ univ YHeat :=
    (heatExact_solves_pde 0.4 one_ne_zero 1).2
  have hY : ContDiffOn ℝ (K + 2 : ℕ) YHeat univ :=
    contDiffOn_pi.mpr fun (_ : Fin 1) ↦ (contDiff_heatExact _ 0.4 1 1).contDiffOn
  have hc_pos : 0 < 0.4 * Real.pi ^ 2 := mul_pos (by norm_num) (pow_pos Real.pi_pos 2)
  have hpt : ∀ x, |heatExact 0.4 1 1 (t, x) -
      paperAlgTaylorEval (heatRHS 0.4) (fun ξ _ ↦ heatIC 1 1 ξ) K x 0 t| ≤
      (0.4 * Real.pi ^ 2 * t) ^ (K + 1) / ((K + 1)! : ℝ) := by
    intro x
    have hF := contDiffAt_heatRHS 0.4 K (YHeat (0, x), partialSnd YHeat (0, x),
      partialSnd (partialSnd YHeat) (0, x), 0, x)
    have hM : ∀ τ ∈ uIoo 0 t,
        |iteratedDeriv (K + 1) (fun s ↦ YHeat (s, x) 0) τ| ≤ (0.4 * Real.pi ^ 2) ^ (K + 1) := by
      intro τ hτ; rw [uIoo_of_le ht.1] at hτ
      dsimp only [YHeat]; rw [heatExact_iteratedDeriv_time, heatExact_def]
      simp only [Nat.cast_one, one_pow, one_mul, div_one, neg_mul]
      rw [abs_mul, abs_mul, abs_pow, abs_neg,
        abs_of_pos (mul_pos (pow_pos Real.pi_pos 2) (by norm_num)), abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-(Real.pi ^ 2 * 0.4 * τ)) ≤ 1 := Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (mul_nonneg (sq_nonneg _) (by norm_num)) hτ.1.le))
      calc (Real.pi ^ 2 * 0.4) ^ (K + 1) *
            (Real.exp (-(Real.pi ^ 2 * 0.4 * τ)) * |Real.sin (Real.pi * x)|)
          ≤ (Real.pi ^ 2 * 0.4) ^ (K + 1) * (1 * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hexp (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one) (by positivity)
        _ = (0.4 * Real.pi ^ 2) ^ (K + 1) := by ring
    have hb := abs_sub_paperAlgTaylorEval_le (j := (0 : Fin 1)) isOpen_univ
      (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) hsol hY hF hM
    simpa [YHeat, abs_of_nonneg ht.1, mul_pow] using hb
  refine ⟨hpt, paperNRMSE_le_of_forall_abs_sub_le fun i ↦ (hpt (X i)).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hc_pos.le ht.1)
      (mul_le_mul_of_nonneg_left ht.2 hc_pos.le) (K + 1)) (Nat.cast_nonneg _))⟩

/-- Concrete `K = 10` benchmark witness at `t = 0.1`: `paperNRMSE ≤ 2e-12` (consistent with the
reported Table 2 value `6.63e-13`). -/
theorem heatExact_benchmark_ten_err_witness {ι : Type*} [Fintype ι] [Nonempty ι] (X : ι → ℝ) :
    paperNRMSE (fun i ↦ heatExact 0.4 1 1 (0.1, X i))
      (fun i ↦ paperAlgTaylorEval (heatRHS 0.4) (fun ξ _ ↦ heatIC 1 1 ξ) 10 (X i) 0 0.1) ≤
      2e-12 := by
  have hb := (heatExact_benchmark_params_err_bound 10 X (t := 0.1) ⟨by norm_num, le_rfl⟩).2
  have hpi : 0.4 * Real.pi ^ 2 * 0.1 < 0.4 * (3.15 : ℝ) ^ 2 * 0.1 := by
    have h1 := Real.pi_pos; have h2 := Real.pi_lt_d2; nlinarith
  have hpow : (0.4 * Real.pi ^ 2 * 0.1) ^ 11 / ((11 : ℕ)! : ℝ) ≤ 2e-12 := by
    have h1 : (0.4 * Real.pi ^ 2 * 0.1) ^ 11 ≤ (0.4 * (3.15 : ℝ) ^ 2 * 0.1) ^ 11 :=
      pow_le_pow_left₀ (by positivity) hpi.le 11
    have h2 : (0.4 * (3.15 : ℝ) ^ 2 * 0.1) ^ 11 / ((11 : ℕ)! : ℝ) ≤ 2e-12 := by
      norm_num [Nat.factorial]
    exact (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)).trans h2
  exact hb.trans ((div_le_self (by positivity)
    (one_le_sqrt_card_mul_gridRange_add_one _)).trans hpow)

end HeatEquation

/-! ### 3. Forced Diffusion Equation -/

section DiffusionEquation

/-- Right-hand side `F(u, u_x, u_{xx}, t, x) = u_{xx} - exp (-t) · (sin (π x) - π² sin (π x))` of
the forced diffusion equation. -/
@[expose] noncomputable def diffusionRHS :
    (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ → ℝ → Fin 1 → ℝ :=
  fun _ _ uxx t x j ↦
    uxx j - Real.exp (-t) * (Real.sin (Real.pi * x) - Real.pi ^ 2 * Real.sin (Real.pi * x))

/-- Definitional characterization of `Papers.arxiv_2210_00518.diffusionRHS`. -/
theorem diffusionRHS_def (u ux uxx : Fin 1 → ℝ) (t x : ℝ) (j : Fin 1) :
    diffusionRHS u ux uxx t x j =
      uxx j - Real.exp (-t) * (Real.sin (Real.pi * x) - Real.pi ^ 2 * Real.sin (Real.pi * x)) :=
  rfl

/-- Initial condition `U(0, x) = sin (π x)` for the forced diffusion equation. -/
@[expose] noncomputable def diffusionIC (x : ℝ) : ℝ := Real.sin (Real.pi * x)

/-- Definitional characterization of `Papers.arxiv_2210_00518.diffusionIC`. -/
theorem diffusionIC_def (x : ℝ) : diffusionIC x = Real.sin (Real.pi * x) := rfl

/-- Exact solution `U(t, x) = exp (-t) · sin (π x)` of `Eq. (20)`. -/
@[expose]
noncomputable def diffusionExact (p : ℝ × ℝ) : ℝ := Real.exp (-p.1) * Real.sin (Real.pi * p.2)

/-- Definitional characterization of `Papers.arxiv_2210_00518.diffusionExact`. -/
theorem diffusionExact_def (p : ℝ × ℝ) :
    diffusionExact p = Real.exp (-p.1) * Real.sin (Real.pi * p.2) := rfl

@[simp, grind =]
theorem diffusionExact_at_zero (x : ℝ) : diffusionExact (0, x) = diffusionIC x := by
  rw [diffusionExact_def, diffusionIC_def]; simp

/-- Smoothness (`C^k` for every `k : WithTop ℕ∞`) of `diffusionExact`. -/
theorem contDiff_diffusionExact (k : WithTop ℕ∞) : ContDiff ℝ k diffusionExact :=
  (Real.contDiff_exp.comp contDiff_fst.neg).mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))

/-- `diffusionExact` solves the forced diffusion equation on `univ` both
as a scalar PDE and as a `Fin 1`-system for `diffusionRHS`. -/
theorem diffusionExact_solves_pde :
    IsScalarFirstOrderPDESolutionOn
        (fun _ _ uxx t x ↦
          uxx - Real.exp (-t) * (Real.sin (Real.pi * x) - Real.pi ^ 2 * Real.sin (Real.pi * x)))
        diffusionIC 0 univ univ diffusionExact ∧
      IsFirstOrderPDESolutionOn diffusionRHS (fun x _ ↦ diffusionIC x) 0 univ univ
        (fun p _ ↦ diffusionExact p) := by
  have hUeq : diffusionExact =
      fun q : ℝ × ℝ ↦ Real.exp ((-1 : ℝ) * q.1) * Real.sin (Real.pi * q.2) := by
    ext q; rw [diffusionExact_def, neg_one_mul]
  have hscalar : IsScalarFirstOrderPDESolutionOn
      (fun _ _ uxx t x ↦
        uxx - Real.exp (-t) * (Real.sin (Real.pi * x) - Real.pi ^ 2 * Real.sin (Real.pi * x)))
      diffusionIC 0 univ univ diffusionExact := by
    rw [isScalarFirstOrderPDESolutionOn_iff]
    refine ⟨fun x _ ↦ diffusionExact_at_zero x, fun p _ ↦ ?_⟩
    obtain ⟨ht, hxx⟩ := partial_exp_mul_sin (-1) Real.pi p
    rw [← hUeq] at ht hxx; rw [ht, hxx, diffusionExact_def]; ring
  exact ⟨hscalar, isFirstOrder_of_fin1_scalar (contDiff_diffusionExact 2) hscalar⟩

/-- Dirichlet boundary conditions `U(t, -1) = 0` and `U(t, 1) = 0` for `diffusionExact`. -/
theorem diffusionExact_dirichlet_bc (t : ℝ) :
    diffusionExact (t, -1) = 0 ∧ diffusionExact (t, 1) = 0 := by
  rw [diffusionExact_def, diffusionExact_def]; simp [mul_neg, mul_one]

/-- Exact $i$-th time derivative of `diffusionExact` (Eq. (24)):
`∂_t^i U(t, x) = (-1)^i · U(t, x)`. -/
theorem diffusionExact_iteratedDeriv_time (i : ℕ) (t x : ℝ) :
    iteratedDeriv i (fun s ↦ diffusionExact (s, x)) t = (-1 : ℝ) ^ i * diffusionExact (t, x) := by
  have hslice : (fun s ↦ diffusionExact (s, x)) =
      fun s ↦ Real.exp ((-1 : ℝ) * s) * Real.sin (Real.pi * x) := by
    ext s; rw [diffusionExact_def, neg_one_mul]
  rw [hslice, iteratedDeriv_exp_mul_sin, diffusionExact_def, neg_one_mul]

private lemma contDiffAt_diffusionRHS (K : ℕ)
    (pt : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ × ℝ) :
    ContDiffAt ℝ K (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ × ℝ ↦
      diffusionRHS q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) pt := by
  refine (contDiff_pi.mpr fun j ↦ ?_).contDiffAt; dsimp only [diffusionRHS]
  exact ((contDiff_apply ℝ (fun _ ↦ ℝ) j).comp (contDiff_fst.comp (contDiff_snd.comp
    contDiff_snd))).sub ((Real.contDiff_exp.comp (contDiff_fst.comp (contDiff_snd.comp
      (contDiff_snd.comp contDiff_snd))).neg).mul
      ((Real.contDiff_sin.comp (contDiff_const.mul (contDiff_snd.comp (contDiff_snd.comp
        (contDiff_snd.comp contDiff_snd))))).sub
        (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_snd.comp
          (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))))))

/-- `paperAlgDeriv diffusionRHS` and `paperAlgJet diffusionRHS` recover the exact time derivatives
`(-1)^i · sin (π x)` and Taylor coefficients `(-1)^i / i! · sin (π x)` at `t = 0` for all
`i ≤ K`. -/
theorem diffusionExact_paperAlg_recovers (K : ℕ) (x : ℝ) :
    (∀ {i : ℕ}, i ≤ K →
      paperAlgDeriv diffusionRHS (fun ξ _ ↦ diffusionIC ξ) K i x 0 =
        (-1 : ℝ) ^ i * Real.sin (Real.pi * x)) ∧
    (∀ {i : ℕ}, i ≤ K →
      TruncatedPolynomial.coeff i (paperAlgJet diffusionRHS (fun ξ _ ↦ diffusionIC ξ) K K x 0) =
        (-1 : ℝ) ^ i / (i ! : ℝ) * Real.sin (Real.pi * x)) ∧
    paperAlgJet diffusionRHS (fun ξ _ ↦ diffusionIC ξ) K K x 0 =
      TaylorJet.taylorJet K (fun t ↦ diffusionExact (t, x)) 0 := by
  have hsol := diffusionExact_solves_pde.2
  have hY : ContDiffOn ℝ (K + 2 : ℕ) (fun p (_ : Fin 1) ↦ diffusionExact p) univ :=
    contDiffOn_pi.mpr fun (_ : Fin 1) ↦ (contDiff_diffusionExact _).contDiffOn
  have hF := contDiffAt_diffusionRHS K ((fun p _ ↦ diffusionExact p) (0, x),
    partialSnd (fun p _ ↦ diffusionExact p) (0, x),
    partialSnd (partialSnd (fun p _ ↦ diffusionExact p)) (0, x), 0, x)
  have hjet := paperAlg_recovers_taylorJet isOpen_univ (mem_univ (0, x))
    (fun _ _ ↦ mem_univ _) hsol hY hF 0
  refine ⟨fun {i} hi ↦ ?_, fun {i} hi ↦ ?_, hjet⟩
  · rw [paperAlg_recovers_timeDerivs isOpen_univ (mem_univ (0, x)) (fun _ _ ↦ mem_univ _)
      hsol hY hF hi 0, diffusionExact_iteratedDeriv_time, diffusionExact_at_zero, diffusionIC_def]
  · rw [hjet, TaylorJet.coeff_taylorJet_of_le hi, diffusionExact_iteratedDeriv_time,
      diffusionExact_at_zero, diffusionIC_def]; ring

/-- Quantitative pointwise and `paperNRMSE` Taylor error bounds for the forced diffusion equation at
any `t ≥ 0`. -/
theorem diffusionExact_taylor_error_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : ℕ) (X : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∀ x, |diffusionExact (t, x) -
        paperAlgTaylorEval diffusionRHS (fun ξ _ ↦ diffusionIC ξ) K x 0 t| ≤
      t ^ (K + 1) / ((K + 1)! : ℝ)) ∧
    paperNRMSE (fun i ↦ diffusionExact (t, X i))
        (fun i ↦ paperAlgTaylorEval diffusionRHS (fun ξ _ ↦ diffusionIC ξ) K (X i) 0 t) ≤
      (t ^ (K + 1) / ((K + 1)! : ℝ)) /
        (Real.sqrt (Fintype.card ι : ℝ) *
          (NumericalAnalysis.gridRange (fun i ↦ diffusionExact (t, X i)) + 1)) := by
  let YDiff : ℝ × ℝ → Fin 1 → ℝ := fun p _ ↦ diffusionExact p
  have hsol : IsFirstOrderPDESolutionOn diffusionRHS (fun ξ _ ↦ diffusionIC ξ) 0 univ univ YDiff :=
    diffusionExact_solves_pde.2
  have hY : ContDiffOn ℝ (K + 2 : ℕ) YDiff univ :=
    contDiffOn_pi.mpr fun (_ : Fin 1) ↦ (contDiff_diffusionExact _).contDiffOn
  have hpt : ∀ x, |diffusionExact (t, x) -
      paperAlgTaylorEval diffusionRHS (fun ξ _ ↦ diffusionIC ξ) K x 0 t| ≤
      t ^ (K + 1) / ((K + 1)! : ℝ) := by
    intro x
    have hF := contDiffAt_diffusionRHS K (YDiff (0, x), partialSnd YDiff (0, x),
      partialSnd (partialSnd YDiff) (0, x), 0, x)
    have hM : ∀ τ ∈ uIoo 0 t,
        |iteratedDeriv (K + 1) (fun s ↦ YDiff (s, x) 0) τ| ≤ 1 := by
      intro τ hτ; rw [uIoo_of_le ht] at hτ
      dsimp only [YDiff]; rw [diffusionExact_iteratedDeriv_time, diffusionExact_def, abs_mul,
        abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_of_pos (Real.exp_pos (-τ))]
      simpa only [mul_one] using mul_le_mul (Real.exp_le_one_iff.mpr (by linarith [hτ.1]))
        (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
    simpa [YDiff, abs_of_nonneg ht] using abs_sub_paperAlgTaylorEval_le (j := (0 : Fin 1))
      isOpen_univ (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) hsol hY hF hM
  exact ⟨hpt, paperNRMSE_le_of_forall_abs_sub_le fun i ↦ hpt (X i)⟩

/-- Concrete `K = 10` diffusion witness at `t = 0.1`: `paperNRMSE ≤ 1e-18` (negligible compared
to `float64` roundoff in Table 2). -/
theorem diffusionExact_benchmark_ten_err_witness {ι : Type*} [Fintype ι] [Nonempty ι] (X : ι → ℝ) :
    paperNRMSE (fun i ↦ diffusionExact (0.1, X i))
      (fun i ↦ paperAlgTaylorEval diffusionRHS (fun ξ _ ↦ diffusionIC ξ) 10 (X i) 0 0.1) ≤
      1e-18 := by
  have hb := (diffusionExact_taylor_error_bound 10 X (t := 0.1) (by norm_num)).2
  have hnum : (0.1 : ℝ) ^ 11 / ((11 : ℕ)! : ℝ) ≤ 1e-18 := by norm_num [Nat.factorial]
  exact hb.trans ((div_le_self (by positivity)
    (one_le_sqrt_card_mul_gridRange_add_one _)).trans hnum)

end DiffusionEquation

/-! ### 4. Wave Propagation Equation and lines 322–329 discrepancy -/

section WaveEquation

/-- Exact solution `U(t, x) = sin (π x) · cos (C π t) + sin (A π x) · cos (A C π t)` of
`Eq. (25)`. -/
@[expose] noncomputable def waveExact (C A : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sin (Real.pi * p.2) * Real.cos (C * Real.pi * p.1) +
    Real.sin (A * Real.pi * p.2) * Real.cos (A * C * Real.pi * p.1)

/-- Definitional characterization of `Papers.arxiv_2210_00518.waveExact`. -/
theorem waveExact_def (C A : ℝ) (p : ℝ × ℝ) :
    waveExact C A p = Real.sin (Real.pi * p.2) * Real.cos (C * Real.pi * p.1) +
      Real.sin (A * Real.pi * p.2) * Real.cos (A * C * Real.pi * p.1) := rfl

/-- Mod-4 periodic factor `f₁(t)` / `f₂(t)` from lines 340–347 of `arXiv:2210.00518v1`. -/
@[expose] noncomputable def waveCosFactor (i : ℕ) (w t : ℝ) : ℝ :=
  match i % 4 with
  | 0 => Real.cos (w * t)
  | 1 => -Real.sin (w * t)
  | 2 => -Real.cos (w * t)
  | _ => Real.sin (w * t)

/-- Definitional characterization of `Papers.arxiv_2210_00518.waveCosFactor`. -/
theorem waveCosFactor_def (i : ℕ) (w t : ℝ) :
    waveCosFactor i w t = match i % 4 with
      | 0 => Real.cos (w * t)
      | 1 => -Real.sin (w * t)
      | 2 => -Real.cos (w * t)
      | _ => Real.sin (w * t) := rfl

@[simp, grind =]
theorem waveCosFactor_zero (w t : ℝ) : waveCosFactor 0 w t = Real.cos (w * t) := rfl

@[simp, grind =]
theorem waveCosFactor_odd_at_zero {i : ℕ} (hi : Odd i) (w : ℝ) : waveCosFactor i w 0 = 0 := by
  obtain ⟨k, rfl⟩ := hi; rw [waveCosFactor_def]
  have hmod : (2 * k + 1) % 4 = 1 ∨ (2 * k + 1) % 4 = 3 := by omega
  rcases hmod with h | h <;> simp [h]

@[simp, grind =]
theorem waveCosFactor_even_at_zero (k : ℕ) (w : ℝ) : waveCosFactor (2 * k) w 0 = (-1 : ℝ) ^ k := by
  rw [waveCosFactor_def]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hmod : (2 * (m + m)) % 4 = 0 := by omega
    have hpow : (-1 : ℝ) ^ (m + m) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [hmod, hpow]; simp
  · have hmod : (2 * (2 * m + 1)) % 4 = 2 := by omega
    have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [hmod, hpow]; simp

/-- Uniform bound `|waveCosFactor i w t| ≤ 1`. -/
theorem abs_waveCosFactor_le_one (i : ℕ) (w t : ℝ) : |waveCosFactor i w t| ≤ 1 := by
  rw [waveCosFactor_def]
  have hmod : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;> simp [h, Real.abs_cos_le_one, Real.abs_sin_le_one]

/-- Second-order wave PDE right-hand side `G(u, u_t, u_x, u_{tx}, u_{xx}, t, x) = C² · u_{xx}`. -/
@[expose] def waveSecondOrderRHS (C : ℝ) :
    (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ → ℝ → Fin 1 → ℝ :=
  fun _ _ _ _ uxx _ _ j ↦ C ^ 2 * uxx j

/-- Definitional characterization of `Papers.arxiv_2210_00518.waveSecondOrderRHS`. -/
theorem waveSecondOrderRHS_def (C : ℝ) (u ut ux utx uxx : Fin 1 → ℝ) (t x : ℝ) (j : Fin 1) :
    waveSecondOrderRHS C u ut ux utx uxx t x j = C ^ 2 * uxx j := rfl

/-- First-order 2-component system RHS for `(U, V)` corresponding to `U_t = V, V_t = C² · U_{xx}`
(Eq. (31)). -/
@[expose] def waveFirstOrderRHS (C : ℝ) :
    (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ → Fin 2 → ℝ :=
  TaylorJet.secondOrderToFirstOrderRHS (waveSecondOrderRHS C)

/-- Definitional characterization of `Papers.arxiv_2210_00518.waveFirstOrderRHS`. -/
theorem waveFirstOrderRHS_def (C : ℝ) :
    waveFirstOrderRHS C = TaylorJet.secondOrderToFirstOrderRHS (waveSecondOrderRHS C) := rfl

@[simp, grind =]
theorem waveFirstOrderRHS_apply_zero (C : ℝ) (y yx yxx : Fin 2 → ℝ) (t x : ℝ) :
    waveFirstOrderRHS C y yx yxx t x 0 = y 1 := rfl

@[simp, grind =]
theorem waveFirstOrderRHS_apply_one (C : ℝ) (y yx yxx : Fin 2 → ℝ) (t x : ℝ) :
    waveFirstOrderRHS C y yx yxx t x 1 = C ^ 2 * yxx 0 := rfl

/-- Initial position `U(0, x) = sin (π x) + sin (A π x)` for the wave equation. -/
@[expose]
noncomputable def waveIC₀ (A x : ℝ) : ℝ := Real.sin (Real.pi * x) + Real.sin (A * Real.pi * x)

/-- Definitional characterization of `Papers.arxiv_2210_00518.waveIC₀`. -/
theorem waveIC₀_def (A x : ℝ) :
    waveIC₀ A x = Real.sin (Real.pi * x) + Real.sin (A * Real.pi * x) := rfl

/-- Initial velocity `U_t(0, x) = 0` for the wave equation. -/
@[expose] def waveIC₁ (_ : ℝ) : ℝ := 0

/-- Definitional characterization of `Papers.arxiv_2210_00518.waveIC₁`. -/
theorem waveIC₁_def (x : ℝ) : waveIC₁ x = 0 := rfl

/-- Smoothness (`C^k` for every `k : WithTop ℕ∞`) of `waveExact`. -/
theorem contDiff_waveExact (k : WithTop ℕ∞) (C A : ℝ) : ContDiff ℝ k (waveExact C A) :=
  ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)).mul
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst))).add
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)).mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)))

private lemma partialFst_waveExact (C A : ℝ) (p : ℝ × ℝ) :
    partialFst (waveExact C A) p =
      -(C * Real.pi) * Real.sin (Real.pi * p.2) * Real.sin (C * Real.pi * p.1) -
        (A * C * Real.pi) * Real.sin (A * Real.pi * p.2) * Real.sin (A * C * Real.pi * p.1) := by
  rw [partialFst_def]
  have hd1 := (((hasDerivAt_id' p.1).const_mul (C * Real.pi)).cos).const_mul
    (Real.sin (Real.pi * p.2))
  have hd2 := (((hasDerivAt_id' p.1).const_mul (A * C * Real.pi)).cos).const_mul
    (Real.sin (A * Real.pi * p.2))
  simpa [waveExact_def, sub_eq_add_neg, mul_assoc, mul_comm, mul_left_comm, mul_neg] using
    (hd1.fun_add hd2).deriv

private lemma partialSnd_waveExact (C A : ℝ) (p : ℝ × ℝ) :
    partialSnd (waveExact C A) p =
      Real.pi * Real.cos (Real.pi * p.2) * Real.cos (C * Real.pi * p.1) +
        A * Real.pi * Real.cos (A * Real.pi * p.2) * Real.cos (A * C * Real.pi * p.1) := by
  rw [partialSnd_def]
  have hd1 := (((hasDerivAt_id' p.2).const_mul Real.pi).sin).mul_const
    (Real.cos (C * Real.pi * p.1))
  have hd2 := (((hasDerivAt_id' p.2).const_mul (A * Real.pi)).sin).mul_const
    (Real.cos (A * C * Real.pi * p.1))
  simpa [waveExact_def, mul_assoc, mul_comm, mul_left_comm] using (hd1.fun_add hd2).deriv

/-- `waveExact C A` solves the second-order wave equation `U_{tt} = C² U_{xx}` on `univ` with
initial position `waveIC₀ A` and initial velocity `waveIC₁`. -/
theorem waveExact_solves_secondOrder (C A : ℝ) :
    IsSecondOrderPDESolutionOn (waveSecondOrderRHS C) (fun x _ ↦ waveIC₀ A x)
      (fun x _ ↦ waveIC₁ x) 0 univ univ (fun p _ ↦ waveExact C A p) := by
  have hW_cd := contDiff_waveExact 3 C A
  have hW1 : ContDiff ℝ 1 (waveExact C A) := hW_cd.of_le (by norm_num)
  have hU_cd : ContDiffOn ℝ 3 (fun p (_ : Fin 1) ↦ waveExact C A p) univ :=
    contDiffOn_pi.mpr fun (_ : Fin 1) ↦ hW_cd.contDiffOn
  rw [isSecondOrderPDESolutionOn_def]
  refine ⟨fun x _ ↦ by ext _; rw [waveExact_def, waveIC₀_def]; simp, fun x _ ↦ by
      ext j; rw [partialFst_const_fin1 hW1 (0, x) j, partialFst_waveExact, waveIC₁_def]; simp,
    fun p _ ↦ ?_⟩
  ext j
  rw [waveSecondOrderRHS_def,
    TaylorJet.partialFst_pi_apply isOpen_univ ((hU_cd.of_le (by norm_num)).partialFst isOpen_univ)
      (mem_univ p) j,
    TaylorJet.partialSnd_pi_apply isOpen_univ ((hU_cd.of_le (by norm_num)).partialSnd isOpen_univ)
      (mem_univ p) j,
    partialFst_congrOn isOpen_univ (mem_univ p) (fun q _ ↦ partialFst_const_fin1 hW1 q j),
    partialSnd_congrOn isOpen_univ (mem_univ p) (fun q _ ↦ partialSnd_const_fin1 hW1 q j),
    partialFst_def, show (fun s ↦ partialFst (waveExact C A) (s, p.2)) = _ from
      funext fun s ↦ partialFst_waveExact C A (s, p.2),
    partialSnd_def, show (fun ξ ↦ partialSnd (waveExact C A) (p.1, ξ)) = _ from
      funext fun ξ ↦ partialSnd_waveExact C A (p.1, ξ)]
  have htt1 := (((hasDerivAt_id' p.1).const_mul (C * Real.pi)).sin).const_mul
    (-(C * Real.pi) * Real.sin (Real.pi * p.2))
  have htt2 := (((hasDerivAt_id' p.1).const_mul (A * C * Real.pi)).sin).const_mul
    ((A * C * Real.pi) * Real.sin (A * Real.pi * p.2))
  have hxx1 := ((((hasDerivAt_id' p.2).const_mul Real.pi).cos).const_mul Real.pi).mul_const
    (Real.cos (C * Real.pi * p.1))
  have hxx2 := ((((hasDerivAt_id' p.2).const_mul (A * Real.pi)).cos).const_mul
    (A * Real.pi)).mul_const (Real.cos (A * C * Real.pi * p.1))
  rw [(htt1.fun_sub htt2).deriv, (hxx1.fun_add hxx2).deriv]; ring

/-- Equivalent first-order 2-component PDE solution `(U, U_t)` for `waveFirstOrderRHS C`,
derived via `secondOrderPDESystemEquiv`. -/
theorem waveExact_solves_firstOrder (C A : ℝ) :
    IsFirstOrderPDESolutionOn (waveFirstOrderRHS C)
      (fun x ↦ TaylorJet.joinPair (fun (_ : Fin 1) ↦ waveIC₀ A x) (fun _ ↦ waveIC₁ x)) 0 univ univ
      (fun q ↦ TaylorJet.joinPair (fun (_ : Fin 1) ↦ waveExact C A q)
        (partialFst (fun p (_ : Fin 1) ↦ waveExact C A p) q)) := by
  have hU_cd : ContDiffOn ℝ 3 (fun p (_ : Fin 1) ↦ waveExact C A p) univ :=
    contDiffOn_pi.mpr fun (_ : Fin 1) ↦ (contDiff_waveExact 3 C A).contDiffOn
  rw [waveFirstOrderRHS_def]
  exact (secondOrderPDESystemEquiv isOpen_univ (waveSecondOrderRHS C)
    (fun x _ ↦ waveIC₀ A x) (fun x _ ↦ waveIC₁ x) 0 univ hU_cd).mp
    (waveExact_solves_secondOrder C A)

private lemma hasDerivAt_waveCosFactor (i : ℕ) (w t : ℝ) :
    HasDerivAt (fun s ↦ waveCosFactor i w s) (w * waveCosFactor (i + 1) w t) t := by
  have hmod : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · have hfn : (fun s ↦ waveCosFactor i w s) = fun s ↦ Real.cos (w * s) :=
      funext fun s ↦ by simp only [waveCosFactor_def, h]
    have h1 : (i + 1) % 4 = 1 := by omega
    rw [hfn, waveCosFactor_def]; simp only [h1]
    simpa [mul_comm, mul_neg] using ((hasDerivAt_id' t).const_mul w).cos
  · have hfn : (fun s ↦ waveCosFactor i w s) = fun s ↦ -Real.sin (w * s) :=
      funext fun s ↦ by simp only [waveCosFactor_def, h]
    have h2 : (i + 1) % 4 = 2 := by omega
    rw [hfn, waveCosFactor_def]; simp only [h2]
    simpa [mul_comm, mul_neg] using ((hasDerivAt_id' t).const_mul w).sin.fun_neg
  · have hfn : (fun s ↦ waveCosFactor i w s) = fun s ↦ -Real.cos (w * s) :=
      funext fun s ↦ by simp only [waveCosFactor_def, h]
    have h3 : (i + 1) % 4 = 3 := by omega
    rw [hfn, waveCosFactor_def]; simp only [h3]
    simpa [mul_comm, neg_neg] using ((hasDerivAt_id' t).const_mul w).cos.fun_neg
  · have hfn : (fun s ↦ waveCosFactor i w s) = fun s ↦ Real.sin (w * s) :=
      funext fun s ↦ by simp only [waveCosFactor_def, h]
    have h0 : (i + 1) % 4 = 0 := by omega
    rw [hfn, waveCosFactor_def]; simp only [h0]
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul w).sin

private lemma iteratedDeriv_cos_const_mul (w : ℝ) (i : ℕ) :
    iteratedDeriv i (fun s ↦ Real.cos (w * s)) = fun t ↦ w ^ i * waveCosFactor i w t := by
  induction i with
  | zero => ext t; simp
  | succ i ih =>
    ext t; rw [iteratedDeriv_succ, ih]
    simpa [pow_succ, mul_assoc] using ((hasDerivAt_waveCosFactor i w t).const_mul (w ^ i)).deriv

/-- Exact $i$-th time derivative of `waveExact` (Eqs. (29)–(30)):
`∂_t^i U(t, x) = (C π)^i sin(π x) f₁(t) + (A C π)^i sin(A π x) f₂(t)`. -/
theorem waveExact_iteratedDeriv_time (C A : ℝ) (i : ℕ) (t x : ℝ) :
    iteratedDeriv i (fun s ↦ waveExact C A (s, x)) t =
      (C * Real.pi) ^ i * Real.sin (Real.pi * x) * waveCosFactor i (C * Real.pi) t +
        (A * C * Real.pi) ^ i * Real.sin (A * Real.pi * x) *
          waveCosFactor i (A * C * Real.pi) t := by
  have h1 : ContDiffAt ℝ i (fun s ↦ Real.sin (Real.pi * x) * Real.cos (C * Real.pi * s)) t :=
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).contDiffAt
  have h2 : ContDiffAt ℝ i (fun s ↦ Real.sin (A * Real.pi * x) * Real.cos (A * C * Real.pi * s))
      t := (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).contDiffAt
  have hsplit : (fun s ↦ waveExact C A (s, x)) =
      fun s ↦ Real.sin (Real.pi * x) * Real.cos (C * Real.pi * s) +
        Real.sin (A * Real.pi * x) * Real.cos (A * C * Real.pi * s) := by ext s; rw [waveExact_def]
  rw [hsplit, iteratedDeriv_fun_add h1 h2, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_cos_const_mul, iteratedDeriv_cos_const_mul]
  ring

/-- All odd-order time derivatives of `waveExact` vanish at `t = 0`. -/
theorem waveExact_odd_iteratedDeriv_zero (C A : ℝ) {i : ℕ} (hi : Odd i) (x : ℝ) :
    iteratedDeriv i (fun s ↦ waveExact C A (s, x)) 0 = 0 := by
  rw [waveExact_iteratedDeriv_time, waveCosFactor_odd_at_zero hi, waveCosFactor_odd_at_zero hi]
  simp

private lemma contDiffAt_waveFirstOrderRHS (C : ℝ) (K : ℕ)
    (pt : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ × ℝ) :
    ContDiffAt ℝ K (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ × ℝ ↦
      waveFirstOrderRHS C q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) pt := by
  refine (contDiff_pi.mpr fun idx ↦ ?_).contDiffAt; fin_cases idx
  · change ContDiff ℝ K (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ × ℝ ↦
        waveFirstOrderRHS C q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 0)
    simp only [waveFirstOrderRHS_apply_zero]
    exact (contDiff_apply ℝ (fun _ ↦ ℝ) 1).comp contDiff_fst
  · change ContDiff ℝ K (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ × ℝ ↦
        waveFirstOrderRHS C q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 1)
    simp only [waveFirstOrderRHS_apply_one]
    exact contDiff_const.mul ((contDiff_apply ℝ (fun _ ↦ ℝ) 0).comp (contDiff_fst.comp
      (contDiff_snd.comp contDiff_snd)))

private lemma contDiffOn_waveFirstOrderSol (C A : ℝ) (K : ℕ) :
    ContDiffOn ℝ (K + 2 : ℕ) (fun q ↦ TaylorJet.joinPair (fun (_ : Fin 1) ↦ waveExact C A q)
      (partialFst (fun p (_ : Fin 1) ↦ waveExact C A p) q)) univ := by
  have hW_cd : ContDiffOn ℝ (K + 3 : ℕ) (fun p (_ : Fin 1) ↦ waveExact C A p) univ :=
    contDiffOn_pi.mpr fun (_ : Fin 1) ↦ (contDiff_waveExact _ C A).contDiffOn
  have hUt_cd : ContDiffOn ℝ (K + 2 : ℕ) (partialFst (fun p (_ : Fin 1) ↦ waveExact C A p))
      univ := ((by push_cast; ring : ((K + 2 : ℕ) : WithTop ℕ∞) + 1 =
      ((K + 3 : ℕ) : WithTop ℕ∞)) ▸ hW_cd).partialFst isOpen_univ
  refine contDiffOn_pi.mpr fun idx ↦ ?_; fin_cases idx
  · have heq : (fun q ↦ TaylorJet.joinPair (fun (_ : Fin 1) ↦ waveExact C A q)
        (partialFst (fun p (_ : Fin 1) ↦ waveExact C A p) q) 0) = waveExact C A := funext fun q ↦
      congrFun (TaylorJet.splitPairFst_joinPair _ _) 0
    change ContDiffOn ℝ (K + 2 : ℕ) (fun q ↦ TaylorJet.joinPair (fun (_ : Fin 1) ↦
        waveExact C A q) (partialFst (fun p (_ : Fin 1) ↦ waveExact C A p) q) 0) univ
    rw [heq]; exact (contDiff_waveExact _ C A).contDiffOn
  · have heq : (fun q ↦ TaylorJet.joinPair (fun (_ : Fin 1) ↦ waveExact C A q)
        (partialFst (fun p (_ : Fin 1) ↦ waveExact C A p) q) 1) =
        fun q ↦ partialFst (fun p (_ : Fin 1) ↦ waveExact C A p) q 0 := funext fun q ↦
      congrFun (TaylorJet.splitPairSnd_joinPair _ _) 0
    change ContDiffOn ℝ (K + 2 : ℕ) (fun q ↦ TaylorJet.joinPair (fun (_ : Fin 1) ↦
        waveExact C A q) (partialFst (fun p (_ : Fin 1) ↦ waveExact C A p) q) 1) univ
    rw [heq]; exact (contDiffOn_pi.mp hUt_cd) 0

/-- `paperAlgDeriv (waveFirstOrderRHS C)` and `paperAlgJet (waveFirstOrderRHS C)` recover the
exact time derivatives (vanishing at odd orders) and Taylor jet of `waveExact C A` at `t = 0` for
all `i ≤ K`. -/
theorem waveExact_paperAlg_recovers (C A : ℝ) (K : ℕ) (x : ℝ) :
    let gWave := fun ξ ↦ TaylorJet.joinPair (fun (_ : Fin 1) ↦ waveIC₀ A ξ) (fun _ ↦ waveIC₁ ξ)
    (∀ {i : ℕ}, i ≤ K →
      paperAlgDeriv (waveFirstOrderRHS C) gWave K i x 0 =
        (C * Real.pi) ^ i * Real.sin (Real.pi * x) * waveCosFactor i (C * Real.pi) 0 +
          (A * C * Real.pi) ^ i * Real.sin (A * Real.pi * x) *
            waveCosFactor i (A * C * Real.pi) 0) ∧
    (∀ {i : ℕ}, i ≤ K → Odd i → paperAlgDeriv (waveFirstOrderRHS C) gWave K i x 0 = 0) ∧
    paperAlgJet (waveFirstOrderRHS C) gWave K K x 0 =
      TaylorJet.taylorJet K (fun t ↦ waveExact C A (t, x)) 0 := by
  intro gWave
  let YWave := fun q ↦ TaylorJet.joinPair (fun (_ : Fin 1) ↦ waveExact C A q)
    (partialFst (fun p (_ : Fin 1) ↦ waveExact C A p) q)
  have hsol := waveExact_solves_firstOrder C A
  have hY := contDiffOn_waveFirstOrderSol C A K
  have hF := contDiffAt_waveFirstOrderRHS C K
    (YWave (0, x), partialSnd YWave (0, x), partialSnd (partialSnd YWave) (0, x), 0, x)
  have hcomp0 : (fun t ↦ YWave (t, x) 0) = fun t ↦ waveExact C A (t, x) := funext fun t ↦
    congrFun (TaylorJet.splitPairFst_joinPair _ _) 0
  refine ⟨fun {i} hi ↦ ?_, fun {i} hi hodd ↦ ?_, ?_⟩
  · rw [paperAlg_recovers_timeDerivs isOpen_univ (mem_univ (0, x)) (fun _ _ ↦ mem_univ _)
      hsol hY hF hi 0, hcomp0, waveExact_iteratedDeriv_time]
  · rw [paperAlg_recovers_timeDerivs isOpen_univ (mem_univ (0, x)) (fun _ _ ↦ mem_univ _)
      hsol hY hF hi 0, hcomp0, waveExact_odd_iteratedDeriv_zero C A hodd x]
  · rw [paperAlg_recovers_taylorJet isOpen_univ (mem_univ (0, x)) (fun _ _ ↦ mem_univ _)
      hsol hY hF 0, hcomp0]

/-- Unit-parameter specialization (`A = 1, C = 1`) of `waveExact_paperAlg_recovers`:
`∂_t^i U(0, x) = 2 π^i sin(π x) waveCosFactor i π 0`, vanishing for all odd `i ≤ K`. -/
theorem waveExact_unit_paperAlg_recovers (K : ℕ) (x : ℝ) :
    let gWave := fun ξ ↦ TaylorJet.joinPair (fun (_ : Fin 1) ↦ waveIC₀ 1 ξ) (fun _ ↦ waveIC₁ ξ)
    (∀ {i : ℕ}, i ≤ K →
      paperAlgDeriv (waveFirstOrderRHS 1) gWave K i x 0 =
        2 * Real.pi ^ i * Real.sin (Real.pi * x) * waveCosFactor i Real.pi 0) ∧
    (∀ {i : ℕ}, i ≤ K → Odd i → paperAlgDeriv (waveFirstOrderRHS 1) gWave K i x 0 = 0) := by
  intro gWave; obtain ⟨hgen, hodd, _⟩ := waveExact_paperAlg_recovers 1 1 K x
  refine ⟨fun {i} hi ↦ ?_, hodd⟩; rw [hgen hi]; simp only [one_mul]; ring

/-- Quantitative pointwise and `paperNRMSE` Taylor error bounds for the unit-parameter wave
benchmark (`A = 1, C = 1`) over any `t ∈ ℝ`. -/
theorem waveExact_unit_taylor_error_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : ℕ) (X : ι → ℝ) (t : ℝ) :
    let gWave := fun ξ ↦ TaylorJet.joinPair (fun (_ : Fin 1) ↦ waveIC₀ 1 ξ) (fun _ ↦ waveIC₁ ξ)
    (∀ x, |waveExact 1 1 (t, x) - paperAlgTaylorEval (waveFirstOrderRHS 1) gWave K x 0 t| ≤
      2 * Real.pi ^ (K + 1) * |t| ^ (K + 1) / ((K + 1)! : ℝ)) ∧
    paperNRMSE (fun i ↦ waveExact 1 1 (t, X i))
        (fun i ↦ paperAlgTaylorEval (waveFirstOrderRHS 1) gWave K (X i) 0 t) ≤
      (2 * Real.pi ^ (K + 1) * |t| ^ (K + 1) / ((K + 1)! : ℝ)) /
        (Real.sqrt (Fintype.card ι : ℝ) *
          (NumericalAnalysis.gridRange (fun i ↦ waveExact 1 1 (t, X i)) + 1)) := by
  intro gWave
  let YWave := fun q ↦ TaylorJet.joinPair (fun (_ : Fin 1) ↦ waveExact 1 1 q)
    (partialFst (fun p (_ : Fin 1) ↦ waveExact 1 1 p) q)
  have hsol : IsFirstOrderPDESolutionOn (waveFirstOrderRHS 1) gWave 0 univ univ YWave :=
    waveExact_solves_firstOrder 1 1
  have hY : ContDiffOn ℝ (K + 2 : ℕ) YWave univ := contDiffOn_waveFirstOrderSol 1 1 K
  have hpt : ∀ x, |waveExact 1 1 (t, x) -
      paperAlgTaylorEval (waveFirstOrderRHS 1) gWave K x 0 t| ≤
      2 * Real.pi ^ (K + 1) * |t| ^ (K + 1) / ((K + 1)! : ℝ) := by
    intro x
    have hF := contDiffAt_waveFirstOrderRHS 1 K
      (YWave (0, x), partialSnd YWave (0, x), partialSnd (partialSnd YWave) (0, x), 0, x)
    have hcomp0 : ∀ τ, YWave (τ, x) 0 = waveExact 1 1 (τ, x) := fun τ ↦
      congrFun (TaylorJet.splitPairFst_joinPair _ _) 0
    have hM : ∀ τ ∈ uIoo 0 t,
        |iteratedDeriv (K + 1) (fun s ↦ YWave (s, x) 0) τ| ≤ 2 * Real.pi ^ (K + 1) := by
      intro τ _; rw [funext hcomp0, waveExact_iteratedDeriv_time]; simp only [one_mul]
      calc |Real.pi ^ (K + 1) * Real.sin (Real.pi * x) * waveCosFactor (K + 1) Real.pi τ +
            Real.pi ^ (K + 1) * Real.sin (Real.pi * x) * waveCosFactor (K + 1) Real.pi τ|
          = 2 * Real.pi ^ (K + 1) * |Real.sin (Real.pi * x)| *
              |waveCosFactor (K + 1) Real.pi τ| := by
            rw [← two_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
              abs_of_pos (pow_pos Real.pi_pos _)]
            ring
        _ ≤ 2 * Real.pi ^ (K + 1) * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity))
              (abs_waveCosFactor_le_one _ _ _) (abs_nonneg _) (by positivity)
        _ = 2 * Real.pi ^ (K + 1) := by ring
    have hb := abs_sub_paperAlgTaylorEval_le (j := (0 : Fin 2)) isOpen_univ
      (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) hsol hY hF hM
    rwa [hcomp0 t] at hb
  exact ⟨hpt, paperNRMSE_le_of_forall_abs_sub_le fun i ↦ hpt (X i)⟩

/-- Left Dirichlet boundary condition `waveExact C A (t, 0) = 0` holds for all `C, A, t`. -/
theorem waveExact_bc_left (C A t : ℝ) : waveExact C A (t, 0) = 0 := by rw [waveExact_def]; simp

/-- lines 322–329 discrepancy counterexample (lines 322–329): for `A = 1 / 2 > 0` and any `C > 0`,
`waveExact C (1 / 2) (0, 1) = 1 ≠ 0`, violating the right Dirichlet condition `U(t, 1) = 0`. -/
theorem waveExact_bc_right_counterexample {C : ℝ} (hC : 0 < C) :
    0 < C ∧ (0 : ℝ) < 1 / 2 ∧ waveExact C (1 / 2) (0, 1) = 1 ∧
      waveExact C (1 / 2) (0, 1) ≠ 0 := by
  have hval : waveExact C (1 / 2) (0, 1) = 1 := by
    rw [waveExact_def]; simp only [mul_one, Real.sin_pi, mul_zero, Real.cos_zero, zero_add]
    rw [show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two]
  exact ⟨hC, by norm_num, hval, by rw [hval]; norm_num⟩

/-- lines 322–329 discrepancy repair: restricting `A` to natural numbers `k : ℕ` guarantees
`waveExact C k (t, 1) = 0` for all `t`. -/
theorem waveExact_bc_right_of_nat (C : ℝ) (k : ℕ) (t : ℝ) : waveExact C (k : ℝ) (t, 1) = 0 := by
  rw [waveExact_def]; simp [Real.sin_nat_mul_pi]

/-- Exact characterization of the right Dirichlet boundary condition for `waveExact`:
`waveExact C A (t, 1) = 0` for all `t ≥ 0` if and only if `A` is an integer. -/
theorem waveExact_bc_right_iff (C A : ℝ) :
    (∀ t : ℝ, 0 ≤ t → waveExact C A (t, 1) = 0) ↔ ∃ k : ℤ, A = (k : ℝ) := by
  constructor
  · intro h; have h0 := h 0 le_rfl; rw [waveExact_def] at h0
    simp only [mul_one, mul_zero, Real.sin_pi, Real.cos_zero, zero_add,
      Real.sin_eq_zero_iff] at h0
    obtain ⟨k, hk⟩ := h0; exact ⟨k, mul_right_cancel₀ Real.pi_ne_zero hk.symm⟩
  · rintro ⟨k, rfl⟩ t _; rw [waveExact_def]; simp [Real.sin_int_mul_pi]

end WaveEquation

end Papers.arxiv_2210_00518
