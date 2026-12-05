module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sachin Shivakumar, Amritam Das, and Matthew M. Peet, "Representation of linear PDEs with spatial
integral terms as Partial Integral Equations", arXiv:2212.08119 (v1),
https://arxiv.org/abs/2212.08119. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_08119.TransportCounterexample
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Formalization Note 3 Counterexamples: Non-Coercivity of $\mathcal{T}$ and a.e. Differentiability

This module formalizes three of the stability counterexamples supporting Note 3 in
`Papers/arxiv_2212_08119/README.md` (`## Formalization Notes`) for Theorem 6 and Definitions 3,
4, 6, and 7:

1. **Compactness / non-coercivity of $\mathcal{T}$ on $L_2[0, 1]$**: for $n = (0, 1, 0)$ and
   $x(0) = 0$ (`dirichletLeftBoundaryParams`), the sequence $f_k(s) = s^k \in L_2[0, 1]$ satisfies
   $\|f_k\|_{L_2}^2 = \frac{1}{2k+1}$ and $\|\mathcal{T} f_k\|_{L_2}^2 = \frac{1}{(k+1)^2(2k+3)}$,
   proving `dirichletLeft_piTOp_not_bounded_below`.
2. **Jump trajectory under literal a.e. differentiability**: on `scalarOdeBoundaryParams` /
   `scalarOdeDynamicsParams` ($\dot{x} = -x$), the discontinuous trajectory
   $x(t) = \mathbf{1}_{t \ge 1} e^{-t} u_0$ solves the PDE (`SatisfiesPDE`) and PIE (`SatisfiesPIE`)
   from $x(0) = 0$, falsifying literal `IsExpStablePDE` and `IsExpStablePIE` despite unconditional
   classical stability (`scalarOde_lpi_stability`).
3. **Cantor singular function**: the continuous Cantor staircase function `cantorFun` satisfies
   `HasDerivAt cantorFun 0 t` almost everywhere on $\mathbb{R}$ and $[0, \infty)$, yet fails to be
   antitone ($c(0) = 0 < 1 = c(1)$), showing why almost-everywhere Lyapunov derivative bounds do
   not imply $V(t) \le V(0)$.

## Main declarations

- `sPowL2`, `dirichletLeft_piTOp_not_bounded_below`: $L_2$ non-coercivity of $\mathcal{T}$ for
  $n = (0, 1, 0)$.
- `jumpConstState`, `jumpState`, `jumpState_satisfiesPDE`, `jumpState_not_expStablePDE`,
  `jumpState_satisfiesPIE`, `jumpState_not_expStablePIE`: discontinuous jump counterexamples.
- `cantorFun`, `cantorFun_continuous`, `cantorFun_zero`, `cantorFun_one`,
  `cantorFun_hasDerivAt_zero_ae`, `cantorFun_hasDerivAt_zero_ae_Ici`,
  `cantorFun_not_antitoneOn`: Cantor singular function counterexample.

## Source correspondence

- `integral_representation_acc2023.tex` (`arXiv:2212.08119v1`):
  - Section III.A (`\label{def:piesolution}`, Definition 3), Section IV (`\label{defn:PDE}`,
    Definition 4), Section VI (`\label{sec:stab_pde}`, Definitions 6 & 7;
    `\label{thm:LPI_stability}`, Theorem 6).

## Formalization notes

Supports Note 3 in `Papers/arxiv_2212_08119/README.md` (`## Formalization Notes`) (see
`GrowthCounterexample.lean` for the Sobolev $H$-norm growth counterexample under the full LPI
hypotheses).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_08119

open scoped ENNReal
open MeasureTheory

/-! ### Non-coercivity of $\mathcal{T}$ on $L_2[0, 1]$ for $n = (0, 1, 0)$ -/

/-- Monomial test function $f_k(s) = s^k$ in $L_2^1[0, 1]$. -/
def sPowL2 (k : ℕ) : IntervalL2 0 1 1 :=
  IntervalL2.ofContinuousOn (fun s ↦ EuclideanSpace.single 0 (s ^ k))
    (by
      have hfn : (fun s : ℝ ↦ EuclideanSpace.single (0 : Fin 1) (s ^ k)) =
          fun s ↦ (euclidSingleCLM (0 : Fin 1)) (s ^ k) := by
        funext s; simp [euclidSingleCLM_apply]
      rw [hfn]
      exact ((euclidSingleCLM (0 : Fin 1)).continuous.comp (continuous_pow k)).continuousOn)

private lemma coeFn_sPowL2 (k : ℕ) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      sPowL2 k s 0 = s ^ k := by
  filter_upwards [IntervalL2.coeFn_ofContinuousOn
    (fun s : ℝ ↦ EuclideanSpace.single (0 : Fin 1) (s ^ k)) _] with s hs
  dsimp only [sPowL2]
  rw [hs]
  simp

private lemma sPowL2_norm_sq (k : ℕ) :
    ‖sPowL2 k‖ ^ 2 = 1 / (2 * (k : ℝ) + 1) := by
  rw [IntervalL2.norm_sq_eq_intervalIntegral zero_le_one (sPowL2 k)]
  have hcongr : ∫ s in (0 : ℝ)..1, ‖sPowL2 k s‖ ^ 2 = ∫ s in (0 : ℝ)..1, s ^ (2 * k) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_sPowL2 k] with s hs
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    change ‖sPowL2 k s 0‖ ^ 2 = _
    rw [hs, Real.norm_eq_abs, sq_abs, ← pow_mul, mul_comm k 2]
  rw [hcongr, integral_pow]
  push_cast
  ring

private lemma proj31_010_eq (v : IntervalL2 0 1 1) :
    IntervalL2.proj31 (m₀ := 0) (m₁ := 1) (m₂ := 0) v = v := by
  apply Lp.ext_iff.mpr
  filter_upwards [IntervalL2.coeFn_proj31 (m₀ := 0) (m₁ := 1) (m₂ := 0) v] with s hs
  rw [hs]
  ext i; fin_cases i
  change euclidProj31 (m₀ := 0) (m₁ := 1) (m₂ := 0) (v s) 0 = (v s) 0
  rw [euclidProj31_apply]
  rfl

private lemma dirichletLeft_piTOp_apply (xf : IntervalL2 0 1 1) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      piTOp 0 1 dirichletLeftBoundaryParams xf s 0 = ∫ θ in (0 : ℝ)..s, xf θ 0 := by
  let y := piState 0 1 zero_lt_one dirichletLeftBoundaryParams xf
  have hy_dom : inPDEDomain dirichletLeftBoundaryParams y :=
    piState_mem_pdeDomain 0 1 zero_lt_one isAdmissibleBC_dirichletLeft xf
  have hy_l : IntervalH1.evalLeft y.x1 = 0 := by
    ext i; fin_cases i
    exact dirichletLeft_evalLeft_eq_zero_of_inPDEDomain hy_dom
  have hy_val : IntervalH1.value y.x1 = piTOp 0 1 dirichletLeftBoundaryParams xf := by
    have hto : SobolevState.toL2 y = piTOp 0 1 dirichletLeftBoundaryParams xf :=
      toL2_piState 0 1 zero_lt_one dirichletLeftBoundaryParams xf
    have hp := congrArg (IntervalL2.proj31 (m₀ := 0) (m₁ := 1) (m₂ := 0)) hto
    rw [SobolevState.toL2_def, map_add, map_add, IntervalL2.proj31_incl30,
      IntervalL2.proj31_incl31, IntervalL2.proj31_incl32, zero_add, add_zero,
      proj31_010_eq] at hp
    exact hp
  have hy_deriv : IntervalH1.deriv y.x1 = xf := by
    dsimp only [y]
    rw [piState_def]
    dsimp only
    rw [IntervalH1.deriv_ofPrimitive, proj31_010_eq]
  filter_upwards [IntervalH1.value_ae_eq_taylor zero_le_one y.x1,
    ae_restrict_mem measurableSet_Ioo] with s hs hmem
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hs
  rw [hy_val, hy_l, hy_deriv] at h0
  change piTOp 0 1 dirichletLeftBoundaryParams xf s 0 =
    (0 + ∫ θ in (0 : ℝ)..s, xf θ) 0 at h0
  simp only [zero_add] at h0
  have hint : IntervalIntegrable xf volume 0 s :=
    (IntervalL2.intervalIntegrable zero_le_one xf).mono_set
      (by rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hmem.1.le]
          exact Set.Icc_subset_Icc le_rfl hmem.2.le)
  have hcomm := ((euclidCoordCLM 0).intervalIntegral_comp_comm hint).symm
  simp_rw [euclidCoordCLM_apply] at hcomm
  rw [h0, hcomm]

private lemma dirichletLeft_piTOp_sPowL2_norm_sq (k : ℕ) :
    ‖piTOp 0 1 dirichletLeftBoundaryParams (sPowL2 k)‖ ^ 2 =
      1 / (((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 3)) := by
  rw [IntervalL2.norm_sq_eq_intervalIntegral zero_le_one]
  have hcongr : ∫ s in (0 : ℝ)..1, ‖piTOp 0 1 dirichletLeftBoundaryParams (sPowL2 k) s‖ ^ 2 =
      ∫ s in (0 : ℝ)..1, (1 / (((k : ℝ) + 1) ^ 2)) * s ^ (2 * k + 2) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [dirichletLeft_piTOp_apply (sPowL2 k),
      ae_restrict_mem measurableSet_Ioo] with s hs hmem
    have hint_s : ∫ θ in (0 : ℝ)..s, sPowL2 k θ 0 = s ^ (k + 1) / ((k : ℝ) + 1) := by
      have hsub : Set.Ioo 0 s ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo le_rfl hmem.2.le
      rw [intervalIntegral.integral_of_le hmem.1.le, integral_Ioc_eq_integral_Ioo]
      have hc : ∫ θ in Set.Ioo 0 s, sPowL2 k θ 0 = ∫ θ in Set.Ioo 0 s, θ ^ k :=
        integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub (coeFn_sPowL2 k))
      rw [hc, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hmem.1.le,
        integral_pow]
      push_cast
      ring
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    change ‖piTOp 0 1 dirichletLeftBoundaryParams (sPowL2 k) s 0‖ ^ 2 = _
    rw [hs, hint_s, Real.norm_eq_abs, sq_abs, div_pow, ← pow_mul]
    have hpow : (k + 1) * 2 = 2 * k + 2 := by ring
    rw [hpow]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  field_simp
  ring

/-- Counterexample showing that for $n = (0, 1, 0)$ and $x(0) = 0$ (`dirichletLeftBoundaryParams`),
the state-reconstruction operator $\mathcal{T}$ is not bounded below on $L_2[0, 1]$, via the
monomial sequence $f_k(s) = s^k$. -/
theorem dirichletLeft_piTOp_not_bounded_below :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ xf : IntervalL2 0 1 1, c * ‖xf‖ ≤ ‖piTOp 0 1 dirichletLeftBoundaryParams xf‖ := by
  rintro ⟨c, hc, hbound⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / c)
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 : 1 < c * (k : ℝ) := by
    have hlt : 1 / c < (k : ℝ) := hk
    have hm := (div_lt_iff₀ hc).mp hlt
    linarith
  have h2 : 1 < c * ((k : ℝ) + 1) := by nlinarith
  have hle := hbound (sPowL2 k)
  have hsq : (c * ‖sPowL2 k‖) ^ 2 ≤ ‖piTOp 0 1 dirichletLeftBoundaryParams (sPowL2 k)‖ ^ 2 :=
    (sq_le_sq₀ (mul_nonneg hc.le (norm_nonneg _)) (norm_nonneg _)).mpr hle
  rw [mul_pow, sPowL2_norm_sq, dirichletLeft_piTOp_sPowL2_norm_sq] at hsq
  have hk21 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hk23 : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
  have h3 : 1 / ((2 * (k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2) <
      c ^ 2 * (1 / (2 * (k : ℝ) + 1)) := by
    have hc2 : 1 < c ^ 2 * ((k : ℝ) + 1) ^ 2 := by nlinarith
    have hinv : 1 / ((k : ℝ) + 1) ^ 2 < c ^ 2 :=
      (div_lt_iff₀ (sq_pos_of_pos hk_pos)).mpr (by linarith)
    calc
      1 / ((2 * (k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2)
          = (1 / ((k : ℝ) + 1) ^ 2) * (1 / (2 * (k : ℝ) + 1)) := by
            rw [one_div_mul_one_div, mul_comm]
      _ < c ^ 2 * (1 / (2 * (k : ℝ) + 1)) :=
          mul_lt_mul_of_pos_right hinv (one_div_pos.mpr hk21)
  have h4 : 1 / (((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 3)) <
      1 / ((2 * (k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2) := by
    refine one_div_lt_one_div_of_lt (mul_pos hk21 (sq_pos_of_pos hk_pos)) ?_
    nlinarith [sq_pos_of_pos hk_pos]
  linarith

/-! ### Discontinuous jump trajectories under a.e. differentiability -/

/-- Nonzero constant state $u_0(s) \equiv 1$ in $W^{(1, 0, 0)}[0, 1]$ with $\|u_0\|_H = 1$. -/
def jumpConstState : SobolevState 0 1 1 0 0 where
  x0 := IntervalL2.ofContinuousOn (fun _ ↦ EuclideanSpace.single 0 1) continuousOn_const
  x1 := 0
  x2 := 0

private lemma jumpConstState_x0_norm : ‖jumpConstState.x0‖ = 1 := by
  have hn_x0 : ‖jumpConstState.x0‖ ^ 2 = 1 := by
    rw [IntervalL2.norm_sq_eq_intervalIntegral zero_le_one]
    have hcongr : ∫ s in (0 : ℝ)..1, ‖jumpConstState.x0 s‖ ^ 2 =
        ∫ _s in (0 : ℝ)..1, (1 : ℝ) := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [IntervalL2.coeFn_ofContinuousOn
        (fun _ : ℝ ↦ EuclideanSpace.single (0 : Fin 1) 1) continuousOn_const] with s hs
      dsimp only [jumpConstState]
      rw [hs]
      simp
    rw [hcongr, intervalIntegral.integral_const]
    norm_num
  nlinarith [norm_nonneg jumpConstState.x0]

private lemma jumpConstState_norm : ‖SobolevState.toL2 jumpConstState‖ = 1 := by
  have hx1 : jumpConstState.x1 = 0 := rfl
  have hx2 : jumpConstState.x2 = 0 := rfl
  have hto : SobolevState.toL2 jumpConstState =
      IntervalL2.incl30 (m₁ := 0) (m₂ := 0) jumpConstState.x0 := by
    rw [SobolevState.toL2_def, hx1, hx2, IntervalH1.value_zero, IntervalH2.value_zero,
      map_zero, map_zero]
    simp only [add_zero]
  have hn_incl : ‖IntervalL2.incl30 (m₁ := 0) (m₂ := 0) jumpConstState.x0‖ =
      ‖jumpConstState.x0‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), IntervalL2.norm_sq_split3]
    rw [IntervalL2.proj30_incl30 (m₁ := 0) (m₂ := 0),
      IntervalL2.proj31_incl30 (m₁ := 0) (m₂ := 0),
      IntervalL2.proj32_incl30 (m₁ := 0) (m₂ := 0)]
    simp
  rw [hto, hn_incl, jumpConstState_x0_norm]

private lemma jumpConstState_normH : SobolevState.normH jumpConstState = 1 := by
  have hx1 : jumpConstState.x1 = 0 := rfl
  have hx2 : jumpConstState.x2 = 0 := rfl
  rw [SobolevState.normH_def, hx1, hx2, IntervalH1.value_zero, IntervalH1.deriv_zero,
    IntervalH2.value_zero, IntervalH2.deriv_zero, IntervalH2.deriv2_zero]
  simp [jumpConstState_x0_norm]

/-- Discontinuous jump trajectory $\mathbf{x}(t) = \mathbf{1}_{t \ge 1} e^{-t} u_0$ starting at
$\mathbf{x}(0) = 0$ for the scalar ODE $\dot{x} = -x$. -/
def jumpState (t : ℝ) : SobolevState 0 1 1 0 0 :=
  if 1 ≤ t then Real.exp (-t) • jumpConstState else 0

/-- Almost-everywhere $L_2$-derivative $\dot{\mathbf{x}}(t) = -\mathbf{1}_{t \ge 1} e^{-t} u_0$ of
`jumpState`. -/
def jumpStateDeriv (t : ℝ) : IntervalL2 0 1 (nxDim 1 0 0) :=
  if 1 ≤ t then (-Real.exp (-t)) • SobolevState.toL2 jumpConstState else 0

private lemma inPDEDomain_scalarOde (y : SobolevState 0 1 1 0 0) :
    inPDEDomain scalarOdeBoundaryParams y := by
  rw [inPDEDomain_iff]
  ext i
  exact Fin.elim0 i

private lemma toL2_smul_ode (c : ℝ) (y : SobolevState 0 1 1 0 0) :
    SobolevState.toL2 (c • y) = c • SobolevState.toL2 y := by
  have hx1 : (c • y).x1 = 0 := by ext i; exact Fin.elim0 i
  have hx2 : (c • y).x2 = 0 := by ext i; exact Fin.elim0 i
  have hy1 : y.x1 = 0 := by ext i; exact Fin.elim0 i
  have hy2 : y.x2 = 0 := by ext i; exact Fin.elim0 i
  rw [SobolevState.toL2_def, SobolevState.toL2_def, hx1, hx2, hy1, hy2, IntervalH1.value_zero,
    IntervalH2.value_zero, map_zero, map_zero]
  simp only [add_zero, SobolevState.smul_x0, map_smul]

private lemma pdeRHS_scalarOde (y : SobolevState 0 1 1 0 0) :
    pdeRHS scalarOdeDynamicsParams y = -(SobolevState.toL2 y) := by
  rw [pdeRHS_def, scalarOdeDynamicsParams_A0, scalarOdeDynamicsParams_A1,
    scalarOdeDynamicsParams_A2, threePIOp_zero_kernels, IntervalLinfty.mulCLM_const]
  apply Lp.ext_iff.mpr
  let M := matrixToEuclideanCLM
    (block1x2 (-(1 : Matrix (Fin 1) (Fin (nxDim 1 0 0)) ℝ))
      (0 : Matrix (Fin 1) (Fin (nsDim 0 0)) ℝ))
  let d0 : IntervalL2 0 1 (nsDim 0 0) :=
    IntervalL2.incl30 (IntervalH1.deriv y.x1) +
      IntervalL2.incl31 (IntervalH2.deriv y.x2) +
      IntervalL2.incl32 (IntervalH2.deriv2 y.x2)
  filter_upwards [M.coeFn_compLpL (SobolevState.allDerivs y), Lp.coeFn_neg (SobolevState.toL2 y),
    IntervalL2.coeFn_inclLeft (SobolevState.toL2 y), IntervalL2.coeFn_inclRight d0,
    Lp.coeFn_add (IntervalL2.inclLeft (SobolevState.toL2 y)) _] with s hM hneg hil hir hadd
  have hall : SobolevState.allDerivs y s =
      euclidInclLeft (SobolevState.toL2 y s) + euclidInclRight (d0 s) := by
    rw [SobolevState.allDerivs_def, hadd, Pi.add_apply, hil, hir]
  have hd0 : d0 s = 0 := by ext i; exact Fin.elim0 i
  rw [hM, hneg, Pi.neg_apply, hall, hd0, map_zero, ← map_zero (euclidInclRight (m₁ := nxDim 1 0 0)),
    show M = matrixToEuclideanCLM (block1x2 (-(1 : Matrix (Fin 1) (Fin (nxDim 1 0 0)) ℝ))
      (0 : Matrix (Fin 1) (Fin (nsDim 0 0)) ℝ)) from rfl,
    matrixToEuclideanCLM_block1x2_apply, matrixToEuclideanCLM_zero_apply, add_zero]
  ext i; fin_cases i
  simp

/-- The jump trajectory `jumpState` satisfies the unregularized PDE solution predicate
`IsPDESolution` on the unconditionally exponentially stable scalar ODE $\dot{x} = -x$. -/
theorem jumpState_isPDESolution :
    IsPDESolution scalarOdeBoundaryParams scalarOdeDynamicsParams 0 jumpState jumpStateDeriv where
  in_domain := fun t _ ↦ inPDEDomain_scalarOde (jumpState t)
  ic := by simp [jumpState]
  ae_diff := by
    rw [ae_iff]
    have hsub : {t : ℝ | ¬ HasDerivAt (fun τ ↦ SobolevState.toL2 (jumpState τ))
        (jumpStateDeriv t) t} ∩ Set.Ici (0 : ℝ) ⊆ ({1} : Set ℝ) := by
      intro t ⟨hnot, _⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hd : HasDerivAt (fun τ ↦ SobolevState.toL2 (jumpState τ)) (jumpStateDeriv t) t := by
          have hzero : jumpStateDeriv t = 0 := by
            simp [jumpStateDeriv, hlt.not_ge]
          rw [hzero]
          refine (hasDerivAt_const t (0 : IntervalL2 0 1 1)).congr_of_eventuallyEq ?_
          filter_upwards [eventually_lt_nhds hlt] with τ hτ
          simp [jumpState, hτ.not_ge, SobolevState.toL2_def, IntervalH1.value_zero,
            IntervalH2.value_zero]
        exact hnot hd
      · have hd : HasDerivAt (fun τ ↦ SobolevState.toL2 (jumpState τ)) (jumpStateDeriv t) t := by
          have hval : jumpStateDeriv t = (-Real.exp (-t)) • SobolevState.toL2 jumpConstState := by
            simp [jumpStateDeriv, hgt.le]
          rw [hval]
          have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
            simpa only [mul_neg, mul_one] using (hasDerivAt_neg t).exp
          have hsm := hexp.smul_const (SobolevState.toL2 jumpConstState)
          refine hsm.congr_of_eventuallyEq ?_
          filter_upwards [eventually_gt_nhds hgt] with τ hτ
          simp [jumpState, hτ.le]
        exact hnot hd
    rw [Measure.restrict_apply' measurableSet_Ici]
    exact measure_mono_null hsub Real.volume_singleton
  ae_eq := by
    refine ae_of_all _ fun t ↦ ?_
    rw [pdeRHS_scalarOde]
    by_cases ht : 1 ≤ t
    · simp only [jumpStateDeriv, jumpState, ht, ↓reduceIte, toL2_smul_ode, neg_smul]
    · simp [jumpStateDeriv, jumpState, ht, SobolevState.toL2_def, IntervalH1.value_zero,
        IntervalH2.value_zero]

/-- Existence form showing `jumpState` satisfies `SatisfiesPDE` on the scalar ODE. -/
theorem jumpState_satisfiesPDE :
    SatisfiesPDE scalarOdeBoundaryParams scalarOdeDynamicsParams 0 jumpState :=
  (satisfiesPDE_iff ..).mpr ⟨jumpStateDeriv, jumpState_isPDESolution⟩

/-- The jump trajectory `jumpState` falsifies literal `IsExpStablePDE` on the scalar ODE
$\dot{x} = -x$, even though `scalarOde_lpi_stability` holds classically. -/
theorem jumpState_not_expStablePDE :
    ¬ IsExpStablePDE scalarOdeBoundaryParams scalarOdeDynamicsParams := by
  intro hpde
  rw [isExpStablePDE_iff] at hpde
  rcases hpde with ⟨M, α, _hM, _hα, hstab⟩
  have hle := hstab 0 jumpState (inPDEDomain_scalarOde 0) jumpState_satisfiesPDE 1 zero_le_one
  have h0 : SobolevState.normH (0 : SobolevState 0 1 1 0 0) = 0 := by
    simp [SobolevState.normH_def, IntervalH1.value_zero, IntervalH1.deriv_zero,
      IntervalH2.value_zero, IntervalH2.deriv_zero, IntervalH2.deriv2_zero]
  have h1 : SobolevState.normH (jumpState 1) = Real.exp (-1) := by
    have hsm : ∀ (c : ℝ) (y : SobolevState 0 1 1 0 0),
        SobolevState.normH (c • y) = |c| * SobolevState.normH y := by
      intro c y
      have hy1 : y.x1 = 0 := by ext i; exact Fin.elim0 i
      have hy2 : y.x2 = 0 := by ext i; exact Fin.elim0 i
      have hcy1 : (c • y).x1 = 0 := by ext i; exact Fin.elim0 i
      have hcy2 : (c • y).x2 = 0 := by ext i; exact Fin.elim0 i
      simp [SobolevState.normH_def, hy1, hy2, hcy1, hcy2, IntervalH1.value_zero,
        IntervalH1.deriv_zero, IntervalH2.value_zero, IntervalH2.deriv_zero,
        IntervalH2.deriv2_zero, SobolevState.smul_x0, norm_smul, Real.norm_eq_abs]
    simp only [jumpState, le_refl, ↓reduceIte, hsm, abs_of_pos (Real.exp_pos (-1 : ℝ)),
      jumpConstState_normH, mul_one]
  rw [h0, h1, mul_zero, zero_mul] at hle
  exact (Real.exp_pos (-1 : ℝ)).not_ge hle

/-- Moreover, $\mathcal{D}(\text{jumpState})$ solves the corresponding scalar PIE from zero
initial condition (`SatisfiesPIE`). -/
theorem jumpState_satisfiesPIE :
    SatisfiesPIE (piTOp 0 1 scalarOdeBoundaryParams)
      (piAOp 0 1 scalarOdeBoundaryParams scalarOdeDynamicsParams)
      0 (fun t ↦ SobolevState.diffOp (jumpState t)) := by
  let dxt : ℝ → SobolevState 0 1 1 0 0 := fun t ↦ ⟨IntervalL2.proj30 (jumpStateDeriv t), 0, 0⟩
  have hdxt : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      inPDEDomain scalarOdeBoundaryParams (dxt t) ∧
        SobolevState.toL2 (dxt t) = jumpStateDeriv t := by
    refine ae_of_all _ fun t ↦ ⟨inPDEDomain_scalarOde _, ?_⟩
    rw [SobolevState.toL2_def, IntervalH1.value_zero, IntervalH2.value_zero, map_zero, map_zero]
    simp only [add_zero]
    apply Lp.ext_iff.mpr
    filter_upwards [IntervalL2.coeFn_incl30 (m₁ := 0) (m₂ := 0)
        (IntervalL2.proj30 (jumpStateDeriv t)),
      IntervalL2.coeFn_proj30 (m₀ := 1) (m₁ := 0) (m₂ := 0) (jumpStateDeriv t)] with s h1 h2
    rw [h1, h2]
    ext i; fin_cases i
    change (euclidIncl30 (m₀ := 1) (m₁ := 0) (m₂ := 0)
      (euclidProj30 (jumpStateDeriv t s))).ofLp 0 = (jumpStateDeriv t s).ofLp 0
    rw [euclidIncl30_zero_apply]
    change (euclidProj30 (m₀ := 1) (m₁ := 0) (m₂ := 0) (jumpStateDeriv t s)) 0 =
      (jumpStateDeriv t s) 0
    rw [euclidProj30_apply]
    rfl
  have hsol := pdeSolution_to_pieSolution 0 1 zero_lt_one isAdmissibleBC_scalarOde
    scalarOdeDynamicsParams jumpState_isPDESolution dxt hdxt
  simpa [SobolevState.diffOp_def, IntervalH1.deriv_zero, IntervalH2.deriv2_zero] using
    (satisfiesPIE_iff ..).mpr ⟨_, hsol⟩

/-- Consequently, `jumpState` also falsifies literal `IsExpStablePIE` under almost-everywhere
differentiability. -/
theorem jumpState_not_expStablePIE :
    ¬ IsExpStablePIE (piTOp 0 1 scalarOdeBoundaryParams)
      (piAOp 0 1 scalarOdeBoundaryParams scalarOdeDynamicsParams) :=
  (expStablePDE_iff_expStablePIE_ode 0 1 zero_lt_one isAdmissibleBC_scalarOde
    scalarOdeDynamicsParams).not.mp jumpState_not_expStablePDE

/-! ### Cantor singular function counterexample to a.e. Lyapunov monotonicity -/

private def cantorBase (x : ℝ) : ℝ := max 0 (min 1 x)

private def cantorStep (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2) * f (3 * x) + (1 / 2) * f (3 * x - 2)

private def cantorIter : ℕ → ℝ → ℝ
  | 0 => cantorBase
  | n + 1 => cantorStep (cantorIter n)

private lemma cantorIter_le_zero : ∀ (n : ℕ) {x : ℝ}, x ≤ 0 → cantorIter n x = 0
  | 0, x, hx => by
    simp only [cantorIter, cantorBase]
    have hmin : min 1 x = x := min_eq_right (by linarith)
    rw [hmin, max_eq_left hx]
  | n + 1, x, hx => by
    simp only [cantorIter, cantorStep]
    rw [cantorIter_le_zero n (by linarith), cantorIter_le_zero n (by linarith)]
    norm_num

private lemma cantorIter_ge_one : ∀ (n : ℕ) {x : ℝ}, 1 ≤ x → cantorIter n x = 1
  | 0, x, hx => by
    simp only [cantorIter, cantorBase, min_eq_left hx]
    norm_num
  | n + 1, x, hx => by
    simp only [cantorIter, cantorStep]
    rw [cantorIter_ge_one n (by linarith), cantorIter_ge_one n (by linarith)]
    norm_num

private lemma cantorIter_bounds : ∀ (n : ℕ) (x : ℝ), 0 ≤ cantorIter n x ∧ cantorIter n x ≤ 1
  | 0, _ => by
    refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  | n + 1, x => by
    have h1 := cantorIter_bounds n (3 * x)
    have h2 := cantorIter_bounds n (3 * x - 2)
    simp only [cantorIter, cantorStep]
    exact ⟨by linarith, by linarith⟩

private lemma cantorIter_continuous : ∀ n : ℕ, Continuous (cantorIter n)
  | 0 => by unfold cantorIter cantorBase; fun_prop
  | n + 1 => by
    unfold cantorIter cantorStep
    have ih := cantorIter_continuous n
    exact (continuous_const.mul (ih.comp (continuous_const.mul continuous_id'))).add
      (continuous_const.mul (ih.comp ((continuous_const.mul continuous_id').sub continuous_const)))

private lemma cantorIter_diff_le :
    ∀ (n : ℕ) (x : ℝ), |cantorIter (n + 1) x - cantorIter n x| ≤ (1 / 2 : ℝ) ^ n
  | 0, x => by
    have h0 := cantorIter_bounds 0 x
    have h1 := cantorIter_bounds 1 x
    rw [pow_zero, abs_le]
    exact ⟨by linarith, by linarith⟩
  | n + 1, x => by
    change |(1 / 2) * cantorIter (n + 1) (3 * x) + (1 / 2) * cantorIter (n + 1) (3 * x - 2) -
        ((1 / 2) * cantorIter n (3 * x) + (1 / 2) * cantorIter n (3 * x - 2))| ≤
      (1 / 2 : ℝ) ^ (n + 1)
    by_cases hx : x ≤ 1 / 3
    · have hzero1 : cantorIter (n + 1) (3 * x - 2) = 0 := cantorIter_le_zero (n + 1) (by linarith)
      have hzero0 : cantorIter n (3 * x - 2) = 0 := cantorIter_le_zero n (by linarith)
      have heq : (1 / 2) * cantorIter (n + 1) (3 * x) + (1 / 2) * cantorIter (n + 1) (3 * x - 2) -
          ((1 / 2) * cantorIter n (3 * x) + (1 / 2) * cantorIter n (3 * x - 2)) =
          (1 / 2) * (cantorIter (n + 1) (3 * x) - cantorIter n (3 * x)) := by
        rw [hzero1, hzero0]; ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), pow_succ']
      exact mul_le_mul_of_nonneg_left (cantorIter_diff_le n (3 * x)) (by norm_num)
    · have hone1 : cantorIter (n + 1) (3 * x) = 1 := cantorIter_ge_one (n + 1) (by linarith)
      have hone0 : cantorIter n (3 * x) = 1 := cantorIter_ge_one n (by linarith)
      have heq : (1 / 2) * cantorIter (n + 1) (3 * x) + (1 / 2) * cantorIter (n + 1) (3 * x - 2) -
          ((1 / 2) * cantorIter n (3 * x) + (1 / 2) * cantorIter n (3 * x - 2)) =
          (1 / 2) * (cantorIter (n + 1) (3 * x - 2) - cantorIter n (3 * x - 2)) := by
        rw [hone1, hone0]; ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), pow_succ']
      exact mul_le_mul_of_nonneg_left (cantorIter_diff_le n (3 * x - 2)) (by norm_num)

private lemma cantorIter_sub_add_le (n k : ℕ) (x : ℝ) :
    |cantorIter (n + k) x - cantorIter n x| ≤ 2 * (1 / 2 : ℝ) ^ n - 2 * (1 / 2 : ℝ) ^ (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have htri : |cantorIter (n + (k + 1)) x - cantorIter n x| ≤
        |cantorIter (n + k + 1) x - cantorIter (n + k) x| +
          |cantorIter (n + k) x - cantorIter n x| := by
      simpa [Nat.add_assoc] using
        abs_sub_le (cantorIter (n + k + 1) x) (cantorIter (n + k) x) (cantorIter n x)
    have hstep := cantorIter_diff_le (n + k) x
    have hpow : (1 / 2 : ℝ) ^ (n + (k + 1)) = (1 / 2) * (1 / 2 : ℝ) ^ (n + k) := by
      rw [← Nat.add_assoc, pow_succ']
    linarith

/-- The Cantor singular function $c : \mathbb{R} \to \mathbb{R}$, extended constantly by $0$ on
$(-\infty, 0]$ and $1$ on $[1, \infty)$. -/
def cantorFun (x : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (fun n ↦ cantorIter n x)

private lemma cantorFun_tendsto (x : ℝ) :
    Filter.Tendsto (fun n ↦ cantorIter n x) Filter.atTop (nhds (cantorFun x)) := by
  have hcauchy : CauchySeq (fun n ↦ cantorIter n x) := by
    refine cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) fun n ↦ ?_
    simpa [Real.dist_eq, abs_sub_comm, one_mul] using cantorIter_diff_le n x
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcauchy)

private lemma cantorFun_sub_iter_le (n : ℕ) (x : ℝ) :
    |cantorFun x - cantorIter n x| ≤ 2 * (1 / 2 : ℝ) ^ n := by
  have hlim : Filter.Tendsto (fun k ↦ |cantorIter (n + k) x - cantorIter n x|)
      Filter.atTop (nhds |cantorFun x - cantorIter n x|) := by
    simpa only [Function.comp_def, add_comm n] using
      ((cantorFun_tendsto x).comp (Filter.tendsto_add_atTop_nat n)).sub_const _ |>.abs
  refine le_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ ?_)
  have h1 := cantorIter_sub_add_le n k x
  have h2 : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (n + k) := by positivity
  linarith

/-- Continuity of `cantorFun` on $\mathbb{R}$. -/
theorem cantorFun_continuous : Continuous cantorFun := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by linarith : (0 : ℝ) < ε / 6)
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuous_iff.mp (cantorIter_continuous N) x (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have he1 := cantorFun_sub_iter_le N y
  have he2 := cantorFun_sub_iter_le N x
  have he3 := hcont y hy
  rw [Real.dist_eq] at he3 ⊢
  have htri1 := abs_sub_le (cantorFun y) (cantorIter N y) (cantorFun x)
  have htri2 := abs_sub_le (cantorIter N y) (cantorIter N x) (cantorFun x)
  rw [abs_sub_comm (cantorIter N x) (cantorFun x)] at htri2
  linarith

/-- Value of `cantorFun` on $(-\infty, 0]$. -/
theorem cantorFun_eq_zero_of_le {x : ℝ} (hx : x ≤ 0) : cantorFun x = 0 := by
  have heq : (fun n ↦ cantorIter n x) = fun _ ↦ 0 := funext fun n ↦ cantorIter_le_zero n hx
  have ht := cantorFun_tendsto x
  rw [heq] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- Value of `cantorFun` on $[1, \infty)$. -/
theorem cantorFun_eq_one_of_ge {x : ℝ} (hx : 1 ≤ x) : cantorFun x = 1 := by
  have heq : (fun n ↦ cantorIter n x) = fun _ ↦ 1 := funext fun n ↦ cantorIter_ge_one n hx
  have ht := cantorFun_tendsto x
  rw [heq] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- Boundary value `cantorFun 0 = 0`. -/
theorem cantorFun_zero : cantorFun 0 = 0 :=
  cantorFun_eq_zero_of_le le_rfl

/-- Boundary value `cantorFun 1 = 1`. -/
theorem cantorFun_one : cantorFun 1 = 1 :=
  cantorFun_eq_one_of_ge le_rfl

private lemma cantorFun_step (x : ℝ) :
    cantorFun x = (1 / 2) * cantorFun (3 * x) + (1 / 2) * cantorFun (3 * x - 2) := by
  have h1 := (cantorFun_tendsto x).comp (Filter.tendsto_add_atTop_nat 1)
  have h2 : Filter.Tendsto (fun n ↦ (1 / 2) * cantorIter n (3 * x) +
      (1 / 2) * cantorIter n (3 * x - 2)) Filter.atTop
      (nhds ((1 / 2) * cantorFun (3 * x) + (1 / 2) * cantorFun (3 * x - 2))) :=
    ((cantorFun_tendsto (3 * x)).const_mul _).add ((cantorFun_tendsto (3 * x - 2)).const_mul _)
  exact tendsto_nhds_unique h1 h2

/-- Almost-everywhere zero derivative of the continuous Cantor singular function `cantorFun`
on $\mathbb{R}$. -/
theorem cantorFun_hasDerivAt_zero_ae :
    ∀ᵐ t ∂volume, HasDerivAt cantorFun 0 t := by
  let D : Set ℝ := {t : ℝ | HasDerivAt cantorFun 0 t}
  let S : Set ℝ := Dᶜ ∩ Set.Ioo (0 : ℝ) 1
  have hS_sub : S ⊆ ((3 * ·) ⁻¹' S) ∪ ((fun x ↦ 3 * x - 2) ⁻¹' S) ∪ ({1 / 3, 2 / 3} : Set ℝ) := by
    intro x ⟨hxD, hxI⟩
    by_cases h13 : x = 1 / 3
    · exact Or.inr (Or.inl h13)
    by_cases h23 : x = 2 / 3
    · exact Or.inr (Or.inr h23)
    rcases lt_or_gt_of_ne h13 with hx_lt13 | hx_gt13
    · refine Or.inl (Or.inl ⟨fun hd3 ↦ hxD ?_, ⟨by linarith [hxI.1], by linarith⟩⟩)
      have hc : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * cantorFun (3 * y)) ((1 / 2) * (0 * 3)) x := by
        have hcomp : HasDerivAt (fun y ↦ cantorFun (3 * y)) (0 * 3) x :=
          hd3.comp x (by simpa using (hasDerivAt_id x).const_mul (3 : ℝ))
        exact hcomp.const_mul (1 / 2)
      have heq_on : (fun y ↦ (1 / 2 : ℝ) * cantorFun (3 * y)) =ᶠ[nhds x] cantorFun := by
        filter_upwards [IsOpen.mem_nhds isOpen_Iio hx_lt13] with y hy
        have hzero : cantorFun (3 * y - 2) = 0 :=
          cantorFun_eq_zero_of_le (by linarith [Set.mem_Iio.mp hy])
        rw [cantorFun_step y, hzero]
        ring
      have hc0 : HasDerivAt cantorFun 0 x := by
        simpa only [zero_mul, mul_zero] using hc.congr_of_eventuallyEq heq_on.symm
      exact hc0
    rcases lt_or_gt_of_ne h23 with hx_lt23 | hx_gt23
    · exfalso
      apply hxD
      refine (hasDerivAt_const x (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo ⟨hx_gt13, hx_lt23⟩] with y hy
      rw [cantorFun_step y, cantorFun_eq_one_of_ge (by linarith [hy.1]),
        cantorFun_eq_zero_of_le (by linarith [hy.2])]
      norm_num
    · refine Or.inl (Or.inr ⟨fun hd3 ↦ hxD ?_, ⟨by linarith, by linarith [hxI.2]⟩⟩)
      have hc : HasDerivAt (fun y ↦ 1 / 2 + (1 / 2 : ℝ) * cantorFun (3 * y - 2)) 0 x := by
        have hlin : HasDerivAt (fun y : ℝ ↦ 3 * y - 2) 3 x := by
          simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul (3 : ℝ)).sub_const 2
        have hcomp : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * cantorFun (3 * y - 2))
            ((1 / 2) * (0 * 3)) x :=
          (hd3.comp x hlin).const_mul (1 / 2)
        simpa only [zero_mul, mul_zero] using hcomp.const_add (1 / 2)
      have heq_on :
          (fun y ↦ 1 / 2 + (1 / 2 : ℝ) * cantorFun (3 * y - 2)) =ᶠ[nhds x] cantorFun := by
        filter_upwards [IsOpen.mem_nhds isOpen_Ioi hx_gt23] with y hy
        have hone : cantorFun (3 * y) = 1 :=
          cantorFun_eq_one_of_ge (by linarith [Set.mem_Ioi.mp hy])
        rw [cantorFun_step y, hone]
        ring
      exact hc.congr_of_eventuallyEq heq_on.symm
  have hm1 : volume ((3 * ·) ⁻¹' S) = ENNReal.ofReal (1 / 3) * volume S := by
    rw [Real.volume_preimage_mul_left (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  have hm2 : volume ((fun x : ℝ ↦ 3 * x - 2) ⁻¹' S) = ENNReal.ofReal (1 / 3) * volume S := by
    have hpre : (fun x : ℝ ↦ 3 * x - 2) ⁻¹' S = (3 * ·) ⁻¹' ((· + (-2 : ℝ)) ⁻¹' S) := by
      ext x; simp [sub_eq_add_neg]
    rw [hpre, Real.volume_preimage_mul_left (by norm_num : (3 : ℝ) ≠ 0),
      measure_preimage_add_right volume (-2 : ℝ) S]
    norm_num
  have hm_null : volume ({1 / 3, 2 / 3} : Set ℝ) = 0 := by
    rw [Set.insert_eq]
    exact measure_union_null Real.volume_singleton Real.volume_singleton
  have hle_sum :
      volume S ≤ ENNReal.ofReal (1 / 3) * volume S + ENNReal.ofReal (1 / 3) * volume S := by
    calc
      volume S ≤ volume (((3 * ·) ⁻¹' S) ∪ ((fun x ↦ 3 * x - 2) ⁻¹' S) ∪
          ({1 / 3, 2 / 3} : Set ℝ)) :=
        measure_mono hS_sub
      _ ≤ volume (((3 * ·) ⁻¹' S) ∪ ((fun x ↦ 3 * x - 2) ⁻¹' S)) +
          volume ({1 / 3, 2 / 3} : Set ℝ) := measure_union_le _ _
      _ ≤ volume ((3 * ·) ⁻¹' S) + volume ((fun x ↦ 3 * x - 2) ⁻¹' S) := by
          rw [hm_null, add_zero]
          exact measure_union_le _ _
      _ = ENNReal.ofReal (1 / 3) * volume S + ENNReal.ofReal (1 / 3) * volume S := by
          rw [hm1, hm2]
  have hm_lt_top : volume S ≠ ⊤ := by
    have hle1 : volume S ≤ volume (Set.Ioo (0 : ℝ) 1) := measure_mono Set.inter_subset_right
    have h1 : volume (Set.Ioo (0 : ℝ) 1) = 1 := by simp
    rw [h1] at hle1
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
  have hS_zero : volume S = 0 := by
    have hle_r : (volume S).toReal ≤ (1 / 3) * (volume S).toReal + (1 / 3) * (volume S).toReal := by
      have htr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm_lt_top,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm_lt_top⟩) hle_sum
      rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm_lt_top)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm_lt_top),
        ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)] at htr
    have hr_nonneg : 0 ≤ (volume S).toReal := ENNReal.toReal_nonneg
    have hr_zero : (volume S).toReal = 0 := by linarith
    exact (ENNReal.toReal_eq_zero_iff (volume S)).mp hr_zero |>.resolve_right hm_lt_top
  rw [ae_iff]
  have hcompl_sub : {t : ℝ | ¬ HasDerivAt cantorFun 0 t} ⊆ S ∪ ({0, 1} : Set ℝ) := by
    intro t ht
    by_cases h0 : t = 0
    · exact Or.inr (Or.inl h0)
    by_cases h1 : t = 1
    · exact Or.inr (Or.inr h1)
    rcases lt_or_gt_of_ne h0 with ht0 | ht0
    · exfalso; apply ht
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [IsOpen.mem_nhds isOpen_Iio ht0] with y hy
      exact cantorFun_eq_zero_of_le (Set.mem_Iio.mp hy).le
    rcases lt_or_gt_of_ne h1 with ht1 | ht1
    · exact Or.inl ⟨ht, ht0, ht1⟩
    · exfalso; apply ht
      refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [IsOpen.mem_nhds isOpen_Ioi ht1] with y hy
      exact cantorFun_eq_one_of_ge (Set.mem_Ioi.mp hy).le
  have hnull01 : volume ({0, 1} : Set ℝ) = 0 := by
    rw [Set.insert_eq]
    exact measure_union_null Real.volume_singleton Real.volume_singleton
  exact measure_mono_null hcompl_sub (measure_union_null hS_zero hnull01)

/-- Almost-everywhere zero derivative of `cantorFun` on $[0, \infty)$. -/
theorem cantorFun_hasDerivAt_zero_ae_Ici :
    ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)), HasDerivAt cantorFun 0 t :=
  ae_restrict_of_ae cantorFun_hasDerivAt_zero_ae

/-- Even though `cantorFun` is continuous and satisfies `HasDerivAt cantorFun 0 t` almost
everywhere on $[0, \infty)$, it is **not** antitone on $[0, \infty)$ ($c(0) = 0 < 1 = c(1)$). -/
theorem cantorFun_not_antitoneOn :
    ¬ AntitoneOn cantorFun (Set.Ici (0 : ℝ)) := by
  intro hanti
  have hle := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
  rw [cantorFun_zero, cantorFun_one] at hle
  norm_num at hle

end Papers.arxiv_2212_08119
