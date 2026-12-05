module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleš Wodecki, Pavel Strachota, Tomáš
   Oberhuber, Kateřina Škardová, Monika Balázsová, "Numerical Optimization of the Dirichlet
   Boundary Condition in the Phase Field Model with an Application to Pure Substance
   Solidification", arXiv:2208.13910, https://arxiv.org/abs/2208.13910, DOI:
   https://doi.org/10.1016/j.camwa.2023.06.007. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Basic
public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Taylor
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Difference Discretization and Discrete Adjoint Symmetry

Formalization of the explicit Euler and two-dimensional centered finite-difference operators,
truncation-error consistency bounds, discrete Green identities, and one-sided boundary normal-flux
reductions from Section 4.2 of Wodecki et al. (`PF-Adjoint1.tex`, `arXiv:2208.13910v1`) under
standard Lean axioms:

- Uniform mesh steps `gridTimeStep` and `gridSpaceStep`, explicit forward Euler time-difference
  quotient `fdTimeDeriv`, and 2D centered difference Laplacian `fdLaplacian2D`, bridged to
  `NumericalAnalysis.gridEvenDiffX`, `NumericalAnalysis.gridEvenDiffY`,
  `NumericalAnalysis.gridAxisEvenDiff`, and `NumericalAnalysis.truncatedArsinhLaplacian1D`.
- Quantitative Lagrange remainder bounds and `O(Δt)` / `O(h₁² + h₂²)` consistency for
  `fdTimeDeriv` and `fdLaplacian2D`.
- Discrete Green's first and second identities (`sum_fdLaplacian2D_mul_eq_dirichlet`,
  `sum_fdLaplacian2D_mul_eq`) under homogeneous Dirichlet boundary conditions, and reduction of
  the discrete outward normal fluxes `boundaryNormalFluxBottom`, `boundaryNormalFluxTop`,
  `boundaryNormalFluxLeft`, `boundaryNormalFluxRight` to interior values of the time-reversed
  adjoint variable.

## Main declarations

* `Papers.arxiv_2208_13910.gridTimeStep`, `Papers.arxiv_2208_13910.gridSpaceStep`: uniform
  temporal and spatial mesh step sizes.
* `Papers.arxiv_2208_13910.fdTimeDeriv`: explicit forward Euler time-difference operator.
* `Papers.arxiv_2208_13910.fdLaplacian2D`: two-dimensional five-point centered finite-difference
  Laplacian.
* `Papers.arxiv_2208_13910.fdTimeDeriv_sub_deriv_abs_le`,
  `Papers.arxiv_2208_13910.fdTimeDeriv_sub_deriv_isBigO`,
  `Papers.arxiv_2208_13910.fdTimeDeriv_sampled_sub_deriv_isBigO`: forward Euler truncation bound
  and `O(Δt)` consistency.
* `Papers.arxiv_2208_13910.fdLaplacian2D_axis_isBigO`,
  `Papers.arxiv_2208_13910.fdLaplacian2D_joint_isBigO`,
  `Papers.arxiv_2208_13910.secondDiff_sub_deriv2_abs_le`,
  `Papers.arxiv_2208_13910.fdLaplacian2D_truncation_bound`: axiswise and joint `O(h₁² + h₂²)`
  consistency and Lagrange remainder bounds for `fdLaplacian2D`.
* `Papers.arxiv_2208_13910.sum_fdLaplacian2D_mul_eq_dirichlet`,
  `Papers.arxiv_2208_13910.sum_fdLaplacian2D_mul_eq`: discrete Green's first and second
  identities on rectangular grids.
* `Papers.arxiv_2208_13910.boundaryNormalFluxBottom`,
  `Papers.arxiv_2208_13910.boundaryNormalFluxTop`,
  `Papers.arxiv_2208_13910.boundaryNormalFluxLeft`,
  `Papers.arxiv_2208_13910.boundaryNormalFluxRight`,
  `Papers.arxiv_2208_13910.boundaryNormalFlux_eq_interior_of_dirichlet_timeRev`: discrete
  boundary normal fluxes and interior adjoint reduction.

## Source correspondence

* : `Papers.arxiv_2208_13910.gridTimeStep`,
  `Papers.arxiv_2208_13910.fdTimeDeriv`,
  `Papers.arxiv_2208_13910.fdTimeDeriv_sub_deriv_abs_le`,
  `Papers.arxiv_2208_13910.fdTimeDeriv_sub_deriv_isBigO`,
  `Papers.arxiv_2208_13910.fdTimeDeriv_sampled_sub_deriv_isBigO`.
* : `Papers.arxiv_2208_13910.gridSpaceStep`,
  `Papers.arxiv_2208_13910.fdLaplacian2D`,
  `Papers.arxiv_2208_13910.fdLaplacian2D_eq_gridEvenDiff`,
  `Papers.arxiv_2208_13910.fdLaplacian2D_eq_gridAxisEvenDiff`,
  `Papers.arxiv_2208_13910.fdLaplacian2D_eq_truncatedArsinh`,
  `Papers.arxiv_2208_13910.fdLaplacian2D_axis_isBigO`,
  `Papers.arxiv_2208_13910.fdLaplacian2D_joint_isBigO`,
  `Papers.arxiv_2208_13910.secondDiff_sub_deriv2_abs_le`,
  `Papers.arxiv_2208_13910.fdLaplacian2D_truncation_bound`,
  `Papers.arxiv_2208_13910.sum_fdLaplacian2D_mul_eq_dirichlet`,
  `Papers.arxiv_2208_13910.sum_fdLaplacian2D_mul_eq`.
* , ,
  :
  `Papers.arxiv_2208_13910.boundaryNormalFluxBottom`,
  `Papers.arxiv_2208_13910.boundaryNormalFluxTop`,
  `Papers.arxiv_2208_13910.boundaryNormalFluxLeft`,
  `Papers.arxiv_2208_13910.boundaryNormalFluxRight`,
  `Papers.arxiv_2208_13910.boundaryNormalFlux_eq_interior_of_dirichlet_timeRev`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_13910

open Filter Set
open scoped Asymptotics Topology

section MeshAndOperators

/-- Uniform time step `Δt = T / (N_t - 1)` for `N_t` time layers on `[0, T]`. -/
def gridTimeStep (T : ℝ) (N_t : ℕ) : ℝ := T / ((N_t : ℝ) - 1)

/-- Function-level definition of `gridTimeStep`. -/
lemma gridTimeStep_def (T : ℝ) : gridTimeStep T = fun N_t : ℕ ↦ T / ((N_t : ℝ) - 1) := by rfl

/-- Pointwise evaluation of `gridTimeStep`. -/
@[simp, grind =] lemma gridTimeStep_apply (T : ℝ) (N_t : ℕ) :
    gridTimeStep T N_t = T / ((N_t : ℝ) - 1) := by rfl

/-- Uniform spatial grid spacing `Δx = L / (N - 1)` for `N` grid points on `[0, L]`. -/
def gridSpaceStep (L : ℝ) (N : ℕ) : ℝ := L / ((N : ℝ) - 1)

/-- Function-level definition of `gridSpaceStep`. -/
lemma gridSpaceStep_def (L : ℝ) : gridSpaceStep L = fun N : ℕ ↦ L / ((N : ℝ) - 1) := by rfl

/-- Pointwise evaluation of `gridSpaceStep`. -/
@[simp, grind =] lemma gridSpaceStep_apply (L : ℝ) (N : ℕ) :
    gridSpaceStep L N = L / ((N : ℝ) - 1) := by rfl

/-- Positivity of `gridTimeStep T N_t` for `0 < T` and `2 ≤ N_t`. -/
lemma gridTimeStep_pos {T : ℝ} {N_t : ℕ} (hT : 0 < T) (hN : 2 ≤ N_t) : 0 < gridTimeStep T N_t :=
  div_pos hT (sub_pos.mpr (by exact_mod_cast (by omega : 1 < N_t)))

/-- Nonzeroness of `gridTimeStep T N_t` for `0 < T` and `2 ≤ N_t`. -/
lemma gridTimeStep_ne_zero {T : ℝ} {N_t : ℕ} (hT : 0 < T) (hN : 2 ≤ N_t) :
    gridTimeStep T N_t ≠ 0 := (gridTimeStep_pos hT hN).ne'

/-- Positivity of `gridSpaceStep L N` for `0 < L` and `2 ≤ N`. -/
lemma gridSpaceStep_pos {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 2 ≤ N) : 0 < gridSpaceStep L N :=
  gridTimeStep_pos hL hN

/-- Nonzeroness of `gridSpaceStep L N` for `0 < L` and `2 ≤ N`. -/
lemma gridSpaceStep_ne_zero {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 2 ≤ N) :
    gridSpaceStep L N ≠ 0 := gridTimeStep_ne_zero hL hN

/-- Multiplying `gridTimeStep T N_t` by `N_t - 1` recovers `T` when `2 ≤ N_t`. -/
lemma mul_gridTimeStep_pred {T : ℝ} {N_t : ℕ} (hN : 2 ≤ N_t) :
    ((N_t : ℝ) - 1) * gridTimeStep T N_t = T := by
  rw [gridTimeStep_apply,
    mul_div_cancel₀ _ (sub_ne_zero.mpr (by exact_mod_cast (by omega : N_t ≠ 1)))]

/-- Multiplying `gridSpaceStep L N` by `N - 1` recovers `L` when `2 ≤ N`. -/
lemma mul_gridSpaceStep_pred {L : ℝ} {N : ℕ} (hN : 2 ≤ N) :
    ((N : ℝ) - 1) * gridSpaceStep L N = L := mul_gridTimeStep_pred hN

/-- `gridTimeStep T N_t` tends to `0` as `N_t → ∞`. -/
theorem tendsto_gridTimeStep (T : ℝ) : Tendsto (gridTimeStep T) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- `gridSpaceStep L N` tends to `0` as `N → ∞`. -/
theorem tendsto_gridSpaceStep (L : ℝ) : Tendsto (gridSpaceStep L) atTop (𝓝 0) :=
  tendsto_gridTimeStep L

/-- Explicit forward Euler time-difference quotient `(f_h (k + 1) i j - f_h k i j) / Δt`. -/
def fdTimeDeriv (Δt : ℝ) (f_h : ℤ → ℤ → ℤ → ℝ) (k i j : ℤ) : ℝ :=
  (f_h (k + 1) i j - f_h k i j) / Δt

/-- Function-level definition of `fdTimeDeriv`. -/
lemma fdTimeDeriv_def (Δt : ℝ) :
    fdTimeDeriv Δt = fun f_h k i j ↦ (f_h (k + 1) i j - f_h k i j) / Δt := by rfl

/-- Pointwise evaluation of `fdTimeDeriv`. -/
@[simp, grind =] lemma fdTimeDeriv_apply (Δt : ℝ) (f_h : ℤ → ℤ → ℤ → ℝ) (k i j : ℤ) :
    fdTimeDeriv Δt f_h k i j = (f_h (k + 1) i j - f_h k i j) / Δt := by rfl

/-- Second-order centered finite-difference Laplacian in 2D with mesh steps `Δx₁, Δx₂`. -/
def fdLaplacian2D (Δx₁ Δx₂ : ℝ) (f_h : ℤ → ℤ → ℤ → ℝ) (k i j : ℤ) : ℝ :=
  (f_h k (i + 1) j - 2 * f_h k i j + f_h k (i - 1) j) / Δx₁ ^ 2 +
    (f_h k i (j + 1) - 2 * f_h k i j + f_h k i (j - 1)) / Δx₂ ^ 2

/-- Function-level definition of `fdLaplacian2D`. -/
lemma fdLaplacian2D_def (Δx₁ Δx₂ : ℝ) : fdLaplacian2D Δx₁ Δx₂ = fun f_h k i j ↦
    (f_h k (i + 1) j - 2 * f_h k i j + f_h k (i - 1) j) / Δx₁ ^ 2 +
      (f_h k i (j + 1) - 2 * f_h k i j + f_h k i (j - 1)) / Δx₂ ^ 2 := by rfl

/-- Pointwise evaluation of `fdLaplacian2D`. -/
@[simp, grind =] lemma fdLaplacian2D_apply (Δx₁ Δx₂ : ℝ) (f_h : ℤ → ℤ → ℤ → ℝ) (k i j : ℤ) :
    fdLaplacian2D Δx₁ Δx₂ f_h k i j =
      (f_h k (i + 1) j - 2 * f_h k i j + f_h k (i - 1) j) / Δx₁ ^ 2 +
        (f_h k i (j + 1) - 2 * f_h k i j + f_h k i (j - 1)) / Δx₂ ^ 2 := by rfl

/-- `fdLaplacian2D` expressed via `NumericalAnalysis.gridEvenDiffX` and `gridEvenDiffY`. -/
theorem fdLaplacian2D_eq_gridEvenDiff (Δx₁ Δx₂ : ℝ) (f_h : ℤ → ℤ → ℤ → ℝ) (k i j : ℤ) :
    fdLaplacian2D Δx₁ Δx₂ f_h k i j =
      NumericalAnalysis.gridEvenDiffX 1 (fun p ↦ f_h k p.1 p.2) (i, j) / Δx₁ ^ 2 +
        NumericalAnalysis.gridEvenDiffY 1 (fun p ↦ f_h k p.1 p.2) (i, j) / Δx₂ ^ 2 := by
  simp only [fdLaplacian2D_apply, NumericalAnalysis.gridEvenDiffX_one,
    NumericalAnalysis.gridEvenDiffY_one]

/-- Isotropic (`Δx₁ = Δx₂ = h`) bridge to `NumericalAnalysis.gridAxisEvenDiff`. -/
theorem fdLaplacian2D_eq_gridAxisEvenDiff (h : ℝ) (f_h : ℤ → ℤ → ℤ → ℝ) (k i j : ℤ) :
    fdLaplacian2D h h f_h k i j =
      NumericalAnalysis.gridAxisEvenDiff 1 (fun p ↦ f_h k p.1 p.2) (i, j) / h ^ 2 := by
  simp only [fdLaplacian2D_apply, NumericalAnalysis.gridAxisEvenDiff_one]; ring

/-- Sampled smooth-function bridge from `fdLaplacian2D` to
`NumericalAnalysis.truncatedArsinhLaplacian1D 1`. -/
theorem fdLaplacian2D_eq_truncatedArsinh {Δx₁ Δx₂ : ℝ} (h₁ : Δx₁ ≠ 0) (h₂ : Δx₂ ≠ 0)
    (Δt : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (k i j : ℤ) :
    fdLaplacian2D Δx₁ Δx₂ (fun k' i' j' ↦ f (k' * Δt) (i' * Δx₁) (j' * Δx₂)) k i j =
      NumericalAnalysis.truncatedArsinhLaplacian1D 1 Δx₁
          (fun s ↦ f (k * Δt) s (j * Δx₂)) (i * Δx₁) +
        NumericalAnalysis.truncatedArsinhLaplacian1D 1 Δx₂
          (fun s ↦ f (k * Δt) (i * Δx₁) s) (j * Δx₂) := by
  simp only [fdLaplacian2D_apply, NumericalAnalysis.truncatedArsinhLaplacian1D_def,
    Finset.Icc_self, Finset.sum_singleton, NumericalAnalysis.arsinhHalfSqCoeff_one, one_mul,
    NumericalAnalysis.evenCenteredDiff_one, nsmul_eq_mul, Nat.cast_ofNat, Int.cast_add,
    Int.cast_sub, Int.cast_one, add_mul, sub_mul, zpow_neg, zpow_ofNat]
  field_simp [h₁, h₂]

end MeshAndOperators

section ConsistencyAndSymmetry

/-- Sharp quantitative bound `|(g(t + dt) - g t) / dt - g'(t)| ≤ (M / 2) * |dt|`. -/
theorem fdTimeDeriv_sub_deriv_abs_le {g : ℝ → ℝ} {t dt M : ℝ} (hdt : dt ≠ 0)
    (hg : ContDiff ℝ 2 g) (hM : ∀ y ∈ uIcc t (t + dt), |iteratedDeriv 2 g y| ≤ M) :
    |(g (t + dt) - g t) / dt - deriv g t| ≤ (M / 2) * |dt| := by
  have hx : t ≠ t + dt := fun h ↦ hdt (by linarith)
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x := t + dt)
    (x₀ := t) (n := 1) hx hg.contDiffOn
  have htay : taylorWithinEval g 1 (uIcc t (t + dt)) t (t + dt) = g t + deriv g t * dt := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one,
      iteratedDerivWithin_eq_iteratedDeriv (n := 1) (uniqueDiffOn_uIcc hx)
        (hg.contDiffAt.of_le (by norm_num)) left_mem_uIcc, iteratedDeriv_one]
    simp [Nat.factorial, iteratedDerivWithin_zero]; ring
  rw [htay] at hrem
  have hdiff : (g (t + dt) - g t) / dt - deriv g t = iteratedDeriv 2 g ξ * dt / 2 := by
    have hrem' : g (t + dt) - (g t + deriv g t * dt) = iteratedDeriv 2 g ξ * dt ^ 2 / 2 := by
      simpa [Nat.factorial] using hrem
    field_simp [hdt]; linarith
  rw [hdiff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [abs_nonneg dt, hM ξ (Ioo_subset_Icc_self hξ)]

/-- First-order `O(Δt)` consistency of the forward Euler difference quotient for `C²` maps. -/
theorem fdTimeDeriv_sub_deriv_isBigO {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (t : ℝ) :
    (fun dt ↦ (g (t + dt) - g t) / dt - deriv g t) =O[𝓝[≠] 0] (fun dt ↦ dt) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hg.continuous_iteratedDeriv (m := 2) le_rfl).continuousOn (s := Icc (t - 1) (t + 1)))
  refine Asymptotics.isBigO_iff.mpr ⟨M / 2, ?_⟩
  filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)))] with dt hdt
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  refine fdTimeDeriv_sub_deriv_abs_le hdt.1 hg fun y hy ↦ ?_
  rw [← Real.norm_eq_abs]
  exact hM y (uIcc_subset_Icc (by constructor <;> linarith)
    (by constructor <;> linarith [hdt.2.1, hdt.2.2]) hy)

/-- Sampled `fdTimeDeriv` consistency along the time fiber at `(x₁, x₂)`. -/
theorem fdTimeDeriv_sampled_sub_deriv_isBigO {f : ℝ → ℝ → ℝ → ℝ} {t x₁ x₂ : ℝ}
    (hf : ContDiff ℝ 2 (fun s ↦ f s x₁ x₂)) :
    (fun dt ↦ fdTimeDeriv dt (fun k _ _ ↦ f (t + k * dt) x₁ x₂) 0 0 0 -
        deriv (fun s ↦ f s x₁ x₂) t) =O[𝓝[≠] 0] (fun dt ↦ dt) :=
  (fdTimeDeriv_sub_deriv_isBigO hf t).congr_left fun dt ↦ by simp [fdTimeDeriv_apply]

/-- Axiswise `O(h₁²)` and `O(h₂²)` consistency of the 2D central Laplacian via
`NumericalAnalysis.truncatedArsinhLaplacian1D_sub_deriv2_isBigO`. -/
theorem fdLaplacian2D_axis_isBigO {f : ℝ → ℝ → ℝ} {x₁ x₂ : ℝ}
    (hx₁ : ContDiff ℝ 4 (fun s ↦ f s x₂)) (hx₂ : ContDiff ℝ 4 (fun s ↦ f x₁ s)) :
    ((fun h₁ : ℝ ↦ (f (x₁ + h₁) x₂ - 2 * f x₁ x₂ + f (x₁ - h₁) x₂) / h₁ ^ 2 -
        iteratedDeriv 2 (fun s ↦ f s x₂) x₁) =O[𝓝[≠] 0] (fun h₁ ↦ h₁ ^ 2)) ∧
      ((fun h₂ : ℝ ↦ (f x₁ (x₂ + h₂) - 2 * f x₁ x₂ + f x₁ (x₂ - h₂)) / h₂ ^ 2 -
        iteratedDeriv 2 (fun s ↦ f x₁ s) x₂) =O[𝓝[≠] 0] (fun h₂ ↦ h₂ ^ 2)) := by
  refine ⟨(NumericalAnalysis.truncatedArsinhLaplacian1D_sub_deriv2_isBigO le_rfl hx₁ x₁).congr'
      ?_ (Filter.Eventually.of_forall fun _ ↦ rfl),
    (NumericalAnalysis.truncatedArsinhLaplacian1D_sub_deriv2_isBigO le_rfl hx₂ x₂).congr'
      ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)⟩ <;>
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [NumericalAnalysis.truncatedArsinhLaplacian1D_def, Finset.Icc_self,
      Finset.sum_singleton, NumericalAnalysis.arsinhHalfSqCoeff_one, one_mul,
      NumericalAnalysis.evenCenteredDiff_one, nsmul_eq_mul, Nat.cast_ofNat, zpow_neg, zpow_ofNat]
    field_simp [hh]

/-- Joint `O(h₁² + h₂²)` consistency of `fdLaplacian2D` along `(h₁, h₂) → (0, 0)`. -/
theorem fdLaplacian2D_joint_isBigO {f : ℝ → ℝ → ℝ} {x₁ x₂ : ℝ}
    (hx₁ : ContDiff ℝ 4 (fun s ↦ f s x₂)) (hx₂ : ContDiff ℝ 4 (fun s ↦ f x₁ s)) :
    (fun p : ℝ × ℝ ↦
        fdLaplacian2D p.1 p.2 (fun _ i j ↦ f (x₁ + i * p.1) (x₂ + j * p.2)) 0 0 0 -
          (iteratedDeriv 2 (fun s ↦ f s x₂) x₁ + iteratedDeriv 2 (fun s ↦ f x₁ s) x₂))
      =O[(𝓝[≠] 0) ×ˢ (𝓝[≠] 0)] (fun p ↦ p.1 ^ 2 + p.2 ^ 2) := by
  obtain ⟨ho₁, ho₂⟩ := fdLaplacian2D_axis_isBigO hx₁ hx₂
  have lift : ∀ {g : ℝ → ℝ} {proj : ℝ × ℝ → ℝ},
      (g =O[𝓝[≠] 0] (· ^ 2)) → Tendsto proj ((𝓝[≠] 0) ×ˢ (𝓝[≠] 0)) (𝓝[≠] 0) →
      (∀ p : ℝ × ℝ, (proj p) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2) →
      (fun p ↦ g (proj p)) =O[(𝓝[≠] 0) ×ˢ (𝓝[≠] 0)] (fun p ↦ p.1 ^ 2 + p.2 ^ 2) :=
    fun {g proj} hg hp hle ↦ (hg.comp_tendsto hp).trans <| Asymptotics.isBigO_of_le _ fun p ↦ by
      dsimp only [Function.comp_apply]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (proj p)),
        abs_of_nonneg (add_nonneg (sq_nonneg p.1) (sq_nonneg p.2))]
      exact hle p
  refine ((lift ho₁ tendsto_fst fun p ↦ by linarith [sq_nonneg p.2]).add
    (lift ho₂ tendsto_snd fun p ↦ by linarith [sq_nonneg p.1])).congr_left fun p ↦ ?_
  simp only [fdLaplacian2D_apply, show (0 : ℤ) + 1 = 1 by rfl, show (0 : ℤ) - 1 = -1 by rfl,
    Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, add_zero, one_mul, neg_one_mul]
  rw [← sub_eq_add_neg, ← sub_eq_add_neg]; ring

private lemma uIcc_add_or_sub_subset {x h y : ℝ}
    (hy : y ∈ uIcc x (x + h) ∨ y ∈ uIcc x (x - h)) : y ∈ Icc (x - |h|) (x + |h|) := by
  have hx : x ∈ Icc (x - |h|) (x + |h|) :=
    ⟨by linarith [abs_nonneg h], by linarith [abs_nonneg h]⟩
  rcases hy with h1 | h2
  · exact uIcc_subset_Icc hx ⟨by linarith [neg_abs_le h], by linarith [le_abs_self h]⟩ h1
  · exact uIcc_subset_Icc hx ⟨by linarith [le_abs_self h], by linarith [neg_abs_le h]⟩ h2

/-- Sharp 1D central second-difference error bound
`|(g(x + h) - 2 g(x) + g(x - h)) / h² - g''(x)| ≤ (M / 12) * h²`. -/
theorem secondDiff_sub_deriv2_abs_le {g : ℝ → ℝ} {x h M : ℝ} (hh : h ≠ 0)
    (hg : ContDiff ℝ 4 g) (hM : ∀ y ∈ Icc (x - |h|) (x + |h|), |iteratedDeriv 4 g y| ≤ M) :
    |(g (x + h) - 2 * g x + g (x - h)) / h ^ 2 - iteratedDeriv 2 g x| ≤ (M / 12) * h ^ 2 := by
  have hxp : x ≠ x + h := fun heq ↦ hh (by linarith)
  have hxm : x ≠ x - h := fun heq ↦ hh (by linarith)
  obtain ⟨ξp, hξp, hrem_p⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x := x + h)
    (x₀ := x) (n := 3) hxp hg.contDiffOn
  obtain ⟨ξm, hξm, hrem_m⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x := x - h)
    (x₀ := x) (n := 3) hxm hg.contDiffOn
  have htay : ∀ (s : Set ℝ) (hs : UniqueDiffOn ℝ s) (hx_s : x ∈ s) (y : ℝ),
      taylorWithinEval g 3 s x y = g x + iteratedDeriv 1 g x * (y - x) +
        (2 : ℝ)⁻¹ * iteratedDeriv 2 g x * (y - x) ^ 2 +
        (6 : ℝ)⁻¹ * iteratedDeriv 3 g x * (y - x) ^ 3 := fun s hs hx_s y ↦ by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have hd : ∀ k ≤ 3, iteratedDerivWithin k g s x = iteratedDeriv k g x := fun k hk ↦
      iteratedDerivWithin_eq_iteratedDeriv hs
        (hg.contDiffAt.of_le (by exact_mod_cast (by omega : k ≤ 4))) hx_s
    simp only [Nat.factorial, iteratedDerivWithin_zero, hd 1 (by omega), hd 2 (by omega),
      hd 3 (by omega), pow_zero, pow_one, smul_eq_mul]; norm_num; ring
  rw [htay _ (uniqueDiffOn_uIcc hxp) left_mem_uIcc (x + h), add_sub_cancel_left] at hrem_p
  rw [htay _ (uniqueDiffOn_uIcc hxm) left_mem_uIcc (x - h), show x - h - x = -h by ring] at hrem_m
  have hp : g (x + h) - (g x + iteratedDeriv 1 g x * h + (2 : ℝ)⁻¹ * iteratedDeriv 2 g x * h ^ 2 +
      (6 : ℝ)⁻¹ * iteratedDeriv 3 g x * h ^ 3) = iteratedDeriv 4 g ξp * h ^ 4 / 24 := by
    simpa [Nat.factorial] using hrem_p
  have hm : g (x - h) - (g x + iteratedDeriv 1 g x * (-h) +
      (2 : ℝ)⁻¹ * iteratedDeriv 2 g x * (-h) ^ 2 + (6 : ℝ)⁻¹ * iteratedDeriv 3 g x * (-h) ^ 3) =
      iteratedDeriv 4 g ξm * h ^ 4 / 24 := by
    simpa [Nat.factorial, show (-h) ^ 4 = h ^ 4 by ring] using hrem_m
  have hdiv : (g (x + h) - 2 * g x + g (x - h)) / h ^ 2 - iteratedDeriv 2 g x =
      (iteratedDeriv 4 g ξp + iteratedDeriv 4 g ξm) * h ^ 2 / 24 := by field_simp [hh]; linarith
  have hsum_abs : |iteratedDeriv 4 g ξp + iteratedDeriv 4 g ξm| ≤ 2 * M := (abs_add_le _ _).trans
    (by linarith [hM ξp (uIcc_add_or_sub_subset (Or.inl (Ioo_subset_Icc_self hξp))),
      hM ξm (uIcc_add_or_sub_subset (Or.inr (Ioo_subset_Icc_self hξm)))])
  rw [hdiv, abs_div, abs_mul, abs_of_nonneg (sq_nonneg h), abs_of_pos (by norm_num : (0 : ℝ) < 24)]
  nlinarith [sq_nonneg h]

/-- Explicit combined 2D spatial truncation bound `≤ (M₁ / 12) * h₁² + (M₂ / 12) * h₂²`. -/
theorem fdLaplacian2D_truncation_bound {f : ℝ → ℝ → ℝ} {x₁ x₂ h₁ h₂ M₁ M₂ : ℝ}
    (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (hx₁ : ContDiff ℝ 4 (fun s ↦ f s x₂)) (hx₂ : ContDiff ℝ 4 (fun s ↦ f x₁ s))
    (hM₁ : ∀ y ∈ Icc (x₁ - |h₁|) (x₁ + |h₁|), |iteratedDeriv 4 (fun s ↦ f s x₂) y| ≤ M₁)
    (hM₂ : ∀ y ∈ Icc (x₂ - |h₂|) (x₂ + |h₂|), |iteratedDeriv 4 (fun s ↦ f x₁ s) y| ≤ M₂) :
    |fdLaplacian2D h₁ h₂ (fun _ i j ↦ f (x₁ + i * h₁) (x₂ + j * h₂)) 0 0 0 -
        (iteratedDeriv 2 (fun s ↦ f s x₂) x₁ + iteratedDeriv 2 (fun s ↦ f x₁ s) x₂)| ≤
      (M₁ / 12) * h₁ ^ 2 + (M₂ / 12) * h₂ ^ 2 := by
  have heq : fdLaplacian2D h₁ h₂ (fun _ i j ↦ f (x₁ + i * h₁) (x₂ + j * h₂)) 0 0 0 -
      (iteratedDeriv 2 (fun s ↦ f s x₂) x₁ + iteratedDeriv 2 (fun s ↦ f x₁ s) x₂) =
      ((f (x₁ + h₁) x₂ - 2 * f x₁ x₂ + f (x₁ - h₁) x₂) / h₁ ^ 2 -
        iteratedDeriv 2 (fun s ↦ f s x₂) x₁) +
      ((f x₁ (x₂ + h₂) - 2 * f x₁ x₂ + f x₁ (x₂ - h₂)) / h₂ ^ 2 -
        iteratedDeriv 2 (fun s ↦ f x₁ s) x₂) := by
    simp only [fdLaplacian2D_apply, show (0 : ℤ) + 1 = 1 by rfl, show (0 : ℤ) - 1 = -1 by rfl,
      Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, add_zero, one_mul, neg_one_mul]
    rw [← sub_eq_add_neg, ← sub_eq_add_neg]; ring
  rw [heq]; exact (abs_add_le _ _).trans (add_le_add
    (secondDiff_sub_deriv2_abs_le hh₁ hx₁ hM₁) (secondDiff_sub_deriv2_abs_le hh₂ hx₂ hM₂))

private lemma sum_centeredDiff1D_mul {N : ℕ} (hN : 1 ≤ N) (a b : ℤ → ℝ)
    (hb0 : b 0 = 0) (hbN : b N = 0) :
    ∑ i ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), (a (i + 1) - 2 * a i + a (i - 1)) * b i =
      -∑ i ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1), (a (i + 1) - a i) * (b (i + 1) - b i) := by
  have hs1 : ∑ i ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), (a (i + 1) - 2 * a i + a (i - 1)) * b i =
      (∑ i ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), (a (i + 1) - a i) * b i) -
        ∑ i ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), (a i - a (i - 1)) * b i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs2 : ∑ i ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), (a i - a (i - 1)) * b i =
      ∑ i ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 2), (a (i + 1) - a i) * b (i + 1) :=
    Finset.sum_nbij (· - 1) (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
      (fun _ _ _ _ hab ↦ sub_left_inj.mp hab)
      (fun i hi ↦ ⟨i + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr
        (by simp only [Finset.mem_coe, Finset.mem_Icc] at hi; omega)), by simp⟩) fun _ _ ↦ by simp
  have hext1 : ∑ i ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1), (a (i + 1) - a i) * b i =
      ∑ i ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), (a (i + 1) - a i) * b i := by
    rw [show Finset.Icc (0 : ℤ) ((N : ℤ) - 1) = insert 0 (Finset.Icc (1 : ℤ) ((N : ℤ) - 1)) by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), hb0, mul_zero, zero_add]
  have hext2 : ∑ i ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1), (a (i + 1) - a i) * b (i + 1) =
      ∑ i ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 2), (a (i + 1) - a i) * b (i + 1) := by
    rw [show Finset.Icc (0 : ℤ) ((N : ℤ) - 1) =
        insert ((N : ℤ) - 1) (Finset.Icc (0 : ℤ) ((N : ℤ) - 2)) by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), sub_add_cancel, hbN, mul_zero,
      zero_add]
  rw [hs1, hs2, ← hext1, ← hext2, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Discrete Green's first identity for `fdLaplacian2D` on `(0..N₁) × (0..N₂)` with homogeneous
Dirichlet boundary values on `v`. -/
theorem sum_fdLaplacian2D_mul_eq_dirichlet {N₁ N₂ : ℕ} (h₁ : 1 ≤ N₁) (h₂ : 1 ≤ N₂)
    (Δx₁ Δx₂ : ℝ) (u v : ℤ → ℤ → ℤ → ℝ) (k : ℤ)
    (hv_x : ∀ j, v k 0 j = 0 ∧ v k N₁ j = 0) (hv_y : ∀ i, v k i 0 = 0 ∧ v k i N₂ = 0) :
    ∑ i ∈ Finset.Icc (1 : ℤ) ((N₁ : ℤ) - 1), ∑ j ∈ Finset.Icc (1 : ℤ) ((N₂ : ℤ) - 1),
        fdLaplacian2D Δx₁ Δx₂ u k i j * v k i j =
      -((∑ i ∈ Finset.Icc (0 : ℤ) ((N₁ : ℤ) - 1), ∑ j ∈ Finset.Icc (1 : ℤ) ((N₂ : ℤ) - 1),
          (u k (i + 1) j - u k i j) * (v k (i + 1) j - v k i j) / Δx₁ ^ 2) +
        (∑ i ∈ Finset.Icc (1 : ℤ) ((N₁ : ℤ) - 1), ∑ j ∈ Finset.Icc (0 : ℤ) ((N₂ : ℤ) - 1),
          (u k i (j + 1) - u k i j) * (v k i (j + 1) - v k i j) / Δx₂ ^ 2)) := by
  have hsplit : ∑ i ∈ Finset.Icc (1 : ℤ) ((N₁ : ℤ) - 1), ∑ j ∈ Finset.Icc (1 : ℤ) ((N₂ : ℤ) - 1),
        fdLaplacian2D Δx₁ Δx₂ u k i j * v k i j =
      (∑ j ∈ Finset.Icc (1 : ℤ) ((N₂ : ℤ) - 1), ∑ i ∈ Finset.Icc (1 : ℤ) ((N₁ : ℤ) - 1),
        (u k (i + 1) j - 2 * u k i j + u k (i - 1) j) * v k i j / Δx₁ ^ 2) +
      (∑ i ∈ Finset.Icc (1 : ℤ) ((N₁ : ℤ) - 1), ∑ j ∈ Finset.Icc (1 : ℤ) ((N₂ : ℤ) - 1),
        (u k i (j + 1) - 2 * u k i j + u k i (j - 1)) * v k i j / Δx₂ ^ 2) := by
    simp only [fdLaplacian2D_apply, add_mul, Finset.sum_add_distrib]; congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hx_term : ∑ j ∈ Finset.Icc (1 : ℤ) ((N₂ : ℤ) - 1), ∑ i ∈ Finset.Icc (1 : ℤ) ((N₁ : ℤ) - 1),
        (u k (i + 1) j - 2 * u k i j + u k (i - 1) j) * v k i j / Δx₁ ^ 2 =
      -∑ i ∈ Finset.Icc (0 : ℤ) ((N₁ : ℤ) - 1), ∑ j ∈ Finset.Icc (1 : ℤ) ((N₂ : ℤ) - 1),
        (u k (i + 1) j - u k i j) * (v k (i + 1) j - v k i j) / Δx₁ ^ 2 := by
    rw [Finset.sum_comm (s := Finset.Icc (0 : ℤ) ((N₁ : ℤ) - 1)), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_div, ← Finset.sum_div, ← neg_div]
    exact congrArg (· / Δx₁ ^ 2)
      (sum_centeredDiff1D_mul h₁ (fun i ↦ u k i j) (fun i ↦ v k i j) (hv_x j).1 (hv_x j).2)
  have hy_term : ∑ i ∈ Finset.Icc (1 : ℤ) ((N₁ : ℤ) - 1), ∑ j ∈ Finset.Icc (1 : ℤ) ((N₂ : ℤ) - 1),
        (u k i (j + 1) - 2 * u k i j + u k i (j - 1)) * v k i j / Δx₂ ^ 2 =
      -∑ i ∈ Finset.Icc (1 : ℤ) ((N₁ : ℤ) - 1), ∑ j ∈ Finset.Icc (0 : ℤ) ((N₂ : ℤ) - 1),
        (u k i (j + 1) - u k i j) * (v k i (j + 1) - v k i j) / Δx₂ ^ 2 := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_div, ← Finset.sum_div, ← neg_div]
    exact congrArg (· / Δx₂ ^ 2)
      (sum_centeredDiff1D_mul h₂ (fun j ↦ u k i j) (fun j ↦ v k i j) (hv_y i).1 (hv_y i).2)
  rw [hsplit, hx_term, hy_term]; ring

/-- Discrete Green's second identity (symmetry of `fdLaplacian2D`) on `(0..N₁) × (0..N₂)`. -/
theorem sum_fdLaplacian2D_mul_eq {N₁ N₂ : ℕ} (h₁ : 1 ≤ N₁) (h₂ : 1 ≤ N₂)
    (Δx₁ Δx₂ : ℝ) (u v : ℤ → ℤ → ℤ → ℝ) (k : ℤ)
    (hu_x : ∀ j, u k 0 j = 0 ∧ u k N₁ j = 0) (hu_y : ∀ i, u k i 0 = 0 ∧ u k i N₂ = 0)
    (hv_x : ∀ j, v k 0 j = 0 ∧ v k N₁ j = 0) (hv_y : ∀ i, v k i 0 = 0 ∧ v k i N₂ = 0) :
    ∑ i ∈ Finset.Icc (1 : ℤ) ((N₁ : ℤ) - 1), ∑ j ∈ Finset.Icc (1 : ℤ) ((N₂ : ℤ) - 1),
        fdLaplacian2D Δx₁ Δx₂ u k i j * v k i j =
      ∑ i ∈ Finset.Icc (1 : ℤ) ((N₁ : ℤ) - 1), ∑ j ∈ Finset.Icc (1 : ℤ) ((N₂ : ℤ) - 1),
        u k i j * fdLaplacian2D Δx₁ Δx₂ v k i j := by
  have hL := sum_fdLaplacian2D_mul_eq_dirichlet h₁ h₂ Δx₁ Δx₂ u v k hv_x hv_y
  have hR := sum_fdLaplacian2D_mul_eq_dirichlet h₁ h₂ Δx₁ Δx₂ v u k hu_x hu_y
  have hsymm :
      (∑ i ∈ Finset.Icc (0 : ℤ) ((N₁ : ℤ) - 1), ∑ j ∈ Finset.Icc (1 : ℤ) ((N₂ : ℤ) - 1),
          (u k (i + 1) j - u k i j) * (v k (i + 1) j - v k i j) / Δx₁ ^ 2) +
        (∑ i ∈ Finset.Icc (1 : ℤ) ((N₁ : ℤ) - 1), ∑ j ∈ Finset.Icc (0 : ℤ) ((N₂ : ℤ) - 1),
          (u k i (j + 1) - u k i j) * (v k i (j + 1) - v k i j) / Δx₂ ^ 2) =
      (∑ i ∈ Finset.Icc (0 : ℤ) ((N₁ : ℤ) - 1), ∑ j ∈ Finset.Icc (1 : ℤ) ((N₂ : ℤ) - 1),
          (v k (i + 1) j - v k i j) * (u k (i + 1) j - u k i j) / Δx₁ ^ 2) +
        (∑ i ∈ Finset.Icc (1 : ℤ) ((N₁ : ℤ) - 1), ∑ j ∈ Finset.Icc (0 : ℤ) ((N₂ : ℤ) - 1),
          (v k i (j + 1) - v k i j) * (u k i (j + 1) - u k i j) / Δx₂ ^ 2) := by
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hL, hsymm, ← hR]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- One-sided approximation to `p₃ = -∇p₁ · n` on the bottom edge (`j = 0`). -/
def boundaryNormalFluxBottom (Δx₂ : ℝ) (p₁_h : ℤ → ℤ → ℤ → ℝ) (k i : ℤ) : ℝ :=
  (p₁_h k i 1 - p₁_h k i 0) / Δx₂

/-- Function-level definition of `boundaryNormalFluxBottom`. -/
lemma boundaryNormalFluxBottom_def (Δx₂ : ℝ) :
    boundaryNormalFluxBottom Δx₂ = fun p₁_h k i ↦ (p₁_h k i 1 - p₁_h k i 0) / Δx₂ := by rfl

/-- Pointwise evaluation of `boundaryNormalFluxBottom`. -/
@[simp, grind =] lemma boundaryNormalFluxBottom_apply (Δx₂ : ℝ) (p₁_h : ℤ → ℤ → ℤ → ℝ) (k i : ℤ) :
    boundaryNormalFluxBottom Δx₂ p₁_h k i = (p₁_h k i 1 - p₁_h k i 0) / Δx₂ := by rfl

/-- One-sided approximation to `p₃ = -∇p₁ · n` on the top edge (`j = N₂ - 1`). -/
def boundaryNormalFluxTop (Δx₂ : ℝ) (N₂ : ℕ) (p₁_h : ℤ → ℤ → ℤ → ℝ) (k i : ℤ) : ℝ :=
  (p₁_h k i ((N₂ : ℤ) - 2) - p₁_h k i ((N₂ : ℤ) - 1)) / Δx₂

/-- Function-level definition of `boundaryNormalFluxTop`. -/
lemma boundaryNormalFluxTop_def (Δx₂ : ℝ) (N₂ : ℕ) :
    boundaryNormalFluxTop Δx₂ N₂ = fun p₁_h k i ↦
      (p₁_h k i ((N₂ : ℤ) - 2) - p₁_h k i ((N₂ : ℤ) - 1)) / Δx₂ := by rfl

/-- Pointwise evaluation of `boundaryNormalFluxTop`. -/
@[simp, grind =] lemma boundaryNormalFluxTop_apply (Δx₂ : ℝ) (N₂ : ℕ) (p₁_h : ℤ → ℤ → ℤ → ℝ)
    (k i : ℤ) : boundaryNormalFluxTop Δx₂ N₂ p₁_h k i =
      (p₁_h k i ((N₂ : ℤ) - 2) - p₁_h k i ((N₂ : ℤ) - 1)) / Δx₂ := by rfl

/-- One-sided approximation to `p₃ = -∇p₁ · n` on the left edge (`i = 0`). -/
def boundaryNormalFluxLeft (Δx₁ : ℝ) (p₁_h : ℤ → ℤ → ℤ → ℝ) (k j : ℤ) : ℝ :=
  (p₁_h k 1 j - p₁_h k 0 j) / Δx₁

/-- Function-level definition of `boundaryNormalFluxLeft`. -/
lemma boundaryNormalFluxLeft_def (Δx₁ : ℝ) :
    boundaryNormalFluxLeft Δx₁ = fun p₁_h k j ↦ (p₁_h k 1 j - p₁_h k 0 j) / Δx₁ := by rfl

/-- Pointwise evaluation of `boundaryNormalFluxLeft`. -/
@[simp, grind =] lemma boundaryNormalFluxLeft_apply (Δx₁ : ℝ) (p₁_h : ℤ → ℤ → ℤ → ℝ) (k j : ℤ) :
    boundaryNormalFluxLeft Δx₁ p₁_h k j = (p₁_h k 1 j - p₁_h k 0 j) / Δx₁ := by rfl

/-- One-sided approximation to `p₃ = -∇p₁ · n` on the right edge (`i = N₁ - 1`). -/
def boundaryNormalFluxRight (Δx₁ : ℝ) (N₁ : ℕ) (p₁_h : ℤ → ℤ → ℤ → ℝ) (k j : ℤ) : ℝ :=
  (p₁_h k ((N₁ : ℤ) - 2) j - p₁_h k ((N₁ : ℤ) - 1) j) / Δx₁

/-- Function-level definition of `boundaryNormalFluxRight`. -/
lemma boundaryNormalFluxRight_def (Δx₁ : ℝ) (N₁ : ℕ) :
    boundaryNormalFluxRight Δx₁ N₁ = fun p₁_h k j ↦
      (p₁_h k ((N₁ : ℤ) - 2) j - p₁_h k ((N₁ : ℤ) - 1) j) / Δx₁ := by rfl

/-- Pointwise evaluation of `boundaryNormalFluxRight`. -/
@[simp, grind =] lemma boundaryNormalFluxRight_apply (Δx₁ : ℝ) (N₁ : ℕ) (p₁_h : ℤ → ℤ → ℤ → ℝ)
    (k j : ℤ) : boundaryNormalFluxRight Δx₁ N₁ p₁_h k j =
      (p₁_h k ((N₁ : ℤ) - 2) j - p₁_h k ((N₁ : ℤ) - 1) j) / Δx₁ := by rfl

/-- Under homogeneous Dirichlet boundary conditions on `∂Ω` and time reversal
`p₁_h k = p_h (N_t - 1 - k)`, all four discrete normal fluxes reduce to interior values of
`p_h`. -/
theorem boundaryNormalFlux_eq_interior_of_dirichlet_timeRev
    (Δx₁ Δx₂ : ℝ) (N_t N₁ N₂ : ℕ) {p₁_h p_h : ℤ → ℤ → ℤ → ℝ}
    (htrev : ∀ k i j, p₁_h k i j = p_h ((N_t : ℤ) - 1 - k) i j)
    (hbc_bot : ∀ k i, p₁_h k i 0 = 0) (hbc_top : ∀ k i, p₁_h k i ((N₂ : ℤ) - 1) = 0)
    (hbc_left : ∀ k j, p₁_h k 0 j = 0) (hbc_right : ∀ k j, p₁_h k ((N₁ : ℤ) - 1) j = 0)
    (k i j : ℤ) :
    boundaryNormalFluxBottom Δx₂ p₁_h k i = p_h ((N_t : ℤ) - 1 - k) i 1 / Δx₂ ∧
      boundaryNormalFluxTop Δx₂ N₂ p₁_h k i =
        p_h ((N_t : ℤ) - 1 - k) i ((N₂ : ℤ) - 2) / Δx₂ ∧
      boundaryNormalFluxLeft Δx₁ p₁_h k j = p_h ((N_t : ℤ) - 1 - k) 1 j / Δx₁ ∧
      boundaryNormalFluxRight Δx₁ N₁ p₁_h k j =
        p_h ((N_t : ℤ) - 1 - k) ((N₁ : ℤ) - 2) j / Δx₁ := by
  simp only [boundaryNormalFluxBottom_apply, boundaryNormalFluxTop_apply,
    boundaryNormalFluxLeft_apply, boundaryNormalFluxRight_apply, hbc_bot, hbc_top, hbc_left,
    hbc_right, sub_zero, htrev, and_self]

end ConsistencyAndSymmetry

end Papers.arxiv_2208_13910
