module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Carles Tardío Pi, Jorge A. Castillo Medina, and
Pablo Padilla Longoria, "Synchronization Fronts in a Spatially Extended System of Hybrid
Rayleigh-van der Pol Oscillators", arXiv:2208.09119 (v1), https://arxiv.org/abs/2208.09119.
Original paper copyright (c) 2022 Carles Tardío Pi, Jorge A. Castillo Medina, and Pablo Padilla
Longoria, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2208_09119.Defs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LHopital

/-!
# Finite-Difference Discretization, Consistency Limits, and Boundary-Value Recurrences

This module formalizes Section 3 and the Supplementary Numerical Methods Code of Carles Tardío Pi,
Jorge A. Castillo Medina, and Pablo Padilla Longoria, *Synchronization Fronts in a Spatially
Extended System of Hybrid Rayleigh-van der Pol Oscillators* (`arXiv:2208.09119v1`):

1. **Spatio-temporal mesh and discrete difference operators** (`main.tex`, lines 310–356):
   uniform coordinates `gridCoord` (with `gridCoord_zero`, `gridCoord_strictMono`,
   `gridCoord_endpoint`), `fdTimeSecond`, `fdTimeForward`, `fdTimeBackward`, `fdTimeCentral`,
   `fdSpaceSecond`, and the misprinted line-349 operator `literalLine349TimeForward`
   (`erratum6_counterexample_line349`).
2. **Differential consistency limits**: convergence of first-order differences to `deriv`
   (`tendsto_fdTimeForward_deriv`, `tendsto_fdTimeBackward_deriv`, `tendsto_fdTimeCentral_deriv`)
   and second-order differences to second partial derivatives (`tendsto_fdTimeSecond_deriv2`,
   `tendsto_fdSpaceSecond_deriv2`).
3. **Implicit vs. explicit schemes and Supplementary Info coefficients** (`main.tex`, lines
   358–414, 517–524): `IsImplicitFDSol` (`isImplicitFDSol_iff_cubic_poly`), `grandeExpression`
   (`erratum6_counterexample_grande`, `grandeExpression_not_reflect`), `IsBackwardFDSol`,
   `fdCoeffA`–`fdCoeffH`, `explicitFDStep` (`explicitFDStep_iff_isBackwardFDSol`,
   `explicitFDStep_zero`, `explicitFDStep_reflect`), and Supplementary Info coefficients
   `codeCoeffA`–`codeCoeffH` (`fdCoeffA_eq_code`, `fdCoeffG_eq_code`, `fdCoeffH_eq_code`,
   `erratum6_counterexample_codeCoeffB`, `erratum6_counterexample_codeCoeffC_to_F`).
4. **Initial-velocity elimination and boundary conditions** (`main.tex`, lines 375–443, 555–625):
   `fdTimeCentral_zero_iff`, `fdTimeCentral_eq_iff`, `fdFirstStepCentered`,
   `IsDirichletGridBC`, `IsNeumannGhostBC`, `IsPeriodicGridBC`, `dirichletFDStep`
   (`isDirichletGridBC_of_dirichletFDStep`), Neumann/periodic invariants, and non-vacuity
   witnesses (`exists_isDirichletGridBC_nonconst`, `exists_isNeumannGhostBC_backwardFDSol`,
   `exists_isPeriodicGridBC_backwardFDSol`).
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2208_09119

/-! ### 1. Uniform spatio-temporal mesh and finite-difference operators -/

/-- Uniform mesh coordinate $k \cdot h$ ($x_i = i \Delta x$ or $t_n = n \Delta t$). -/
def gridCoord (h : ℝ) (k : ℕ) : ℝ := (k : ℝ) * h
/-- Definitional unfolding of `gridCoord`. -/
theorem gridCoord_def (h : ℝ) (k : ℕ) : gridCoord h k = (k : ℝ) * h := by rfl

/-- The initial mesh node $k = 0$ lies at coordinate $0$. -/
@[simp, grind =]
theorem gridCoord_zero (h : ℝ) : gridCoord h 0 = 0 := by
  simp [gridCoord_def]

/-- For positive mesh spacing $h > 0$, `gridCoord h` is strictly monotone
($0 = x_0 < x_1 < \cdots$). -/
theorem gridCoord_strictMono {h : ℝ} (hh : 0 < h) : StrictMono (gridCoord h) := by
  intro k₁ k₂ hk
  rw [gridCoord_def, gridCoord_def]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.2 hk) hh

/-- Strict monotonicity of `gridCoord h` in explicit implication form
($k_1 < k_2 \implies k_1 h < k_2 h$). -/
theorem gridCoord_lt_of_lt {h : ℝ} (hh : 0 < h) {k₁ k₂ : ℕ} (hk : k₁ < k₂) :
    gridCoord h k₁ < gridCoord h k₂ :=
  gridCoord_strictMono hh hk

/-- For $N \neq 0$ and mesh spacing $L / N$, the $N$-th grid coordinate equals $L$. -/
theorem gridCoord_endpoint (L : ℝ) {N : ℕ} (hN : N ≠ 0) :
    gridCoord (L / (N : ℝ)) N = L := by
  rw [gridCoord_def, mul_div_cancel₀ L (Nat.cast_ne_zero.2 hN)]

/-- Second temporal central difference
$[D_t D_t u]_i^n = (u_i^{n+1} - 2 u_i^n + u_i^{n-1}) / \Delta t^2$. -/
noncomputable def fdTimeSecond (dt : ℝ) (u : ℤ → ℤ → ℝ) (i n : ℤ) : ℝ :=
  (u i (n + 1) - 2 * u i n + u i (n - 1)) / dt ^ 2
/-- Definitional unfolding of `fdTimeSecond`. -/
theorem fdTimeSecond_def (dt : ℝ) (u : ℤ → ℤ → ℝ) (i n : ℤ) :
    fdTimeSecond dt u i n = (u i (n + 1) - 2 * u i n + u i (n - 1)) / dt ^ 2 := by rfl

/-- `fdTimeSecond` vanishes on constant grid functions. -/
@[simp]
theorem fdTimeSecond_const (dt c : ℝ) (i n : ℤ) :
    fdTimeSecond dt (fun _ _ ↦ c) i n = 0 := by
  simp only [fdTimeSecond_def]; ring

/-- First temporal forward difference $[D_t u]_i^n = (u_i^{n+1} - u_i^n) / \Delta t$. -/
noncomputable def fdTimeForward (dt : ℝ) (u : ℤ → ℤ → ℝ) (i n : ℤ) : ℝ :=
  (u i (n + 1) - u i n) / dt
/-- Definitional unfolding of `fdTimeForward`. -/
theorem fdTimeForward_def (dt : ℝ) (u : ℤ → ℤ → ℝ) (i n : ℤ) :
    fdTimeForward dt u i n = (u i (n + 1) - u i n) / dt := by rfl

/-- `fdTimeForward` vanishes on constant grid functions. -/
@[simp]
theorem fdTimeForward_const (dt c : ℝ) (i n : ℤ) :
    fdTimeForward dt (fun _ _ ↦ c) i n = 0 := by
  simp [fdTimeForward_def]

/-- Misprinted forward time difference from Section 3 (line 349 of `main.tex`), dividing by
$\Delta t^2$. -/
noncomputable def literalLine349TimeForward (dt : ℝ) (u : ℤ → ℤ → ℝ) (i n : ℤ) : ℝ :=
  (u i (n + 1) - u i n) / dt ^ 2
/-- Definitional unfolding of `literalLine349TimeForward`. -/
theorem literalLine349TimeForward_def (dt : ℝ) (u : ℤ → ℤ → ℝ) (i n : ℤ) :
    literalLine349TimeForward dt u i n = (u i (n + 1) - u i n) / dt ^ 2 := by rfl

/-- Counterexample showing `literalLine349TimeForward` disagrees with `fdTimeForward` for
$\Delta t > 0$. -/
theorem erratum6_counterexample_line349 :
    ∃ (dt : ℝ) (u : ℤ → ℤ → ℝ) (i n : ℤ),
      0 < dt ∧ literalLine349TimeForward dt u i n ≠ fdTimeForward dt u i n := by
  refine ⟨2, fun _ n ↦ (n : ℝ), 0, 0, by norm_num, ?_⟩
  simp [literalLine349TimeForward_def, fdTimeForward_def]; norm_num

/-- First temporal backward difference $[D_t^- u]_i^n = (u_i^n - u_i^{n-1}) / \Delta t$. -/
noncomputable def fdTimeBackward (dt : ℝ) (u : ℤ → ℤ → ℝ) (i n : ℤ) : ℝ :=
  (u i n - u i (n - 1)) / dt
/-- Definitional unfolding of `fdTimeBackward`. -/
theorem fdTimeBackward_def (dt : ℝ) (u : ℤ → ℤ → ℝ) (i n : ℤ) :
    fdTimeBackward dt u i n = (u i n - u i (n - 1)) / dt := by rfl

/-- `fdTimeBackward` vanishes on constant grid functions. -/
@[simp]
theorem fdTimeBackward_const (dt c : ℝ) (i n : ℤ) :
    fdTimeBackward dt (fun _ _ ↦ c) i n = 0 := by
  simp [fdTimeBackward_def]

/-- First temporal central difference $[D_{2t} u]_i^n = (u_i^{n+1} - u_i^{n-1}) / (2 \Delta t)$. -/
noncomputable def fdTimeCentral (dt : ℝ) (u : ℤ → ℤ → ℝ) (i n : ℤ) : ℝ :=
  (u i (n + 1) - u i (n - 1)) / (2 * dt)
/-- Definitional unfolding of `fdTimeCentral`. -/
theorem fdTimeCentral_def (dt : ℝ) (u : ℤ → ℤ → ℝ) (i n : ℤ) :
    fdTimeCentral dt u i n = (u i (n + 1) - u i (n - 1)) / (2 * dt) := by rfl

/-- `fdTimeCentral` vanishes on constant grid functions. -/
@[simp]
theorem fdTimeCentral_const (dt c : ℝ) (i n : ℤ) :
    fdTimeCentral dt (fun _ _ ↦ c) i n = 0 := by
  simp [fdTimeCentral_def]

/-- Second spatial central difference
$[D_x D_x u]_i^n = (u_{i+1}^n - 2 u_i^n + u_{i-1}^n) / \Delta x^2$. -/
noncomputable def fdSpaceSecond (dx : ℝ) (u : ℤ → ℤ → ℝ) (i n : ℤ) : ℝ :=
  (u (i + 1) n - 2 * u i n + u (i - 1) n) / dx ^ 2
/-- Definitional unfolding of `fdSpaceSecond`. -/
theorem fdSpaceSecond_def (dx : ℝ) (u : ℤ → ℤ → ℝ) (i n : ℤ) :
    fdSpaceSecond dx u i n = (u (i + 1) n - 2 * u i n + u (i - 1) n) / dx ^ 2 := by rfl

/-- `fdSpaceSecond` vanishes on constant grid functions. -/
@[simp]
theorem fdSpaceSecond_const (dx c : ℝ) (i n : ℤ) :
    fdSpaceSecond dx (fun _ _ ↦ c) i n = 0 := by
  simp only [fdSpaceSecond_def]; ring

/-! ### 2. Differential consistency limits as mesh spacings tend to zero -/

/-- Forward time difference consistency: $(f(t + h) - f(t)) / h \to f'(t)$ as $h \to 0$
($h \neq 0$). -/
theorem tendsto_fdTimeForward_deriv {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    Tendsto (fun h : ℝ ↦ (f (t + h) - f t) / h) (nhdsWithin 0 {0}ᶜ) (nhds (deriv f t)) :=
  (hasDerivAt_iff_tendsto_slope_zero.1 hf.hasDerivAt).congr fun h ↦ by
    rw [smul_eq_mul, div_eq_inv_mul]

/-- Backward time difference consistency: $(f(t) - f(t - h)) / h \to f'(t)$ as $h \to 0$
($h \neq 0$). -/
theorem tendsto_fdTimeBackward_deriv {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    Tendsto (fun h : ℝ ↦ (f t - f (t - h)) / h) (nhdsWithin 0 {0}ᶜ) (nhds (deriv f t)) := by
  have hneg : Tendsto (fun h : ℝ ↦ -h) (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using continuous_neg.tendsto (0 : ℝ)),
      eventually_mem_nhdsWithin.mono fun h hh ↦ neg_ne_zero.2 hh⟩
  refine ((hasDerivAt_iff_tendsto_slope_zero.1 hf.hasDerivAt).comp hneg).congr'
    (eventually_mem_nhdsWithin.mono fun h (hh : h ≠ 0) ↦ ?_)
  simp only [Function.comp_def, smul_eq_mul, ← sub_eq_add_neg]
  field_simp [hh]; ring

/-- Central time difference consistency: $(f(t + h) - f(t - h)) / (2 h) \to f'(t)$ as $h \to 0$
($h \neq 0$). -/
theorem tendsto_fdTimeCentral_deriv {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    Tendsto (fun h : ℝ ↦ (f (t + h) - f (t - h)) / (2 * h))
      (nhdsWithin 0 {0}ᶜ) (nhds (deriv f t)) := by
  have havg := ((tendsto_fdTimeForward_deriv hf).add (tendsto_fdTimeBackward_deriv hf)).div_const 2
  rw [add_self_div_two] at havg
  refine havg.congr' (eventually_mem_nhdsWithin.mono fun h (hh : h ≠ 0) ↦ ?_)
  field_simp [hh]; ring

private theorem tendsto_secondDiff_deriv2 {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 2 u x) :
    Tendsto (fun h : ℝ ↦ (u (x + h) - 2 * u x + u (x - h)) / h ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (deriv (deriv u) x)) := by
  obtain ⟨s, hs_nhds, hs_cd⟩ := hu.contDiffOn (m := 2) (by norm_num) (by simp)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hs_nhds
  have hu_diff : ∀ y ∈ Metric.ball x δ, DifferentiableAt ℝ u y := fun y hy ↦
    ((hs_cd.differentiableOn (by norm_num)).mono hball).differentiableAt
      (IsOpen.mem_nhds Metric.isOpen_ball hy)
  have hdu0 : DifferentiableAt ℝ (deriv u) x := by
    have hfd : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ u y 1) x :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffAt (x := x)
        (hu.fderiv_right (m := 1) (by norm_num))
    exact (by simpa [fderiv_apply_one_eq_deriv] using hfd :
      ContDiffAt ℝ 1 (deriv u) x).differentiableAt (by norm_num)
  have hff' : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      HasDerivAt (fun t ↦ u (x + t) - 2 * u x + u (x - t))
        (deriv u (x + t) - deriv u (x - t)) t := by
    refine eventually_nhdsWithin_of_eventually_nhds
      (Metric.eventually_nhds_iff.2 ⟨δ, hδ_pos, fun t ht ↦ ?_⟩)
    rw [Real.dist_eq, sub_zero, abs_lt] at ht
    have hd1 := (hu_diff (x + t)
      (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
        abs_lt]; exact ht)).hasDerivAt.comp
      t ((hasDerivAt_id t).const_add x)
    have hd2 := (hu_diff (x - t)
      (by rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_lt]
          exact ht)).hasDerivAt.comp t ((hasDerivAt_id t).const_sub x)
    exact ((hd1.sub (hasDerivAt_const t (2 * u x))).add hd2).congr_deriv (by ring)
  have hgg' : ∀ᶠ t in 𝓝[≠] (0 : ℝ), HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * t) t :=
    Eventually.of_forall fun t ↦ by
      have hm : HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t :=
        (hasDerivAt_id' t).mul (hasDerivAt_id' t)
      have hfn : (fun s : ℝ ↦ s * s) = (fun s : ℝ ↦ s ^ 2) := funext fun s ↦ (sq s).symm
      rw [hfn] at hm
      exact hm.congr_deriv (by ring)
  have hcont : ContinuousAt (fun t ↦ u (x + t) - 2 * u x + u (x - t)) 0 := by
    have hc := (hu_diff x (Metric.mem_ball_self hδ_pos)).continuousAt
    exact ((hc.comp_of_eq (continuous_const.add continuous_id).continuousAt (add_zero x)).sub
      continuousAt_const).add
      (hc.comp_of_eq (continuous_const.sub continuous_id).continuousAt (sub_zero x))
  have hle : (𝓝[≠] (0 : ℝ)) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hf0 : Tendsto (fun t ↦ u (x + t) - 2 * u x + u (x - t)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa [show u x - 2 * u x + u x = 0 by ring] using hcont.tendsto.mono_left hle
  have hg0 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left hle
  exact HasDerivAt.lhopital_zero_nhdsNE hff' hgg'
    (eventually_mem_nhdsWithin.mono fun t ht ↦ mul_ne_zero two_ne_zero ht)
    hf0 hg0 (tendsto_fdTimeCentral_deriv hdu0)

/-- Second temporal difference consistency for `fdTimeSecond` on a sampled $C^2$ field at
$(0, 0)$. -/
theorem tendsto_fdTimeSecond_deriv2 {u : ℝ → ℝ → ℝ} {x t : ℝ} (hu : ContDiffAt ℝ 2 (u x) t)
    (dx : ℝ) :
    Tendsto (fun dt : ℝ ↦
        fdTimeSecond dt (fun i n ↦ u (x + (i : ℝ) * dx) (t + (n : ℝ) * dt)) 0 0)
      (nhdsWithin 0 {0}ᶜ) (nhds (deriv (deriv (u x)) t)) := by
  refine (tendsto_secondDiff_deriv2 hu).congr fun dt ↦ ?_
  simp only [fdTimeSecond_def, Int.cast_zero, zero_mul, add_zero, zero_add, Int.cast_one, one_mul,
    zero_sub, Int.cast_neg, neg_one_mul, ← sub_eq_add_neg]

/-- Second spatial difference consistency for `fdSpaceSecond` on a sampled $C^2$ field at
$(0, 0)$. -/
theorem tendsto_fdSpaceSecond_deriv2 {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 2 (fun y ↦ u y t) x) (dt : ℝ) :
    Tendsto (fun dx : ℝ ↦
        fdSpaceSecond dx (fun i n ↦ u (x + (i : ℝ) * dx) (t + (n : ℝ) * dt)) 0 0)
      (nhdsWithin 0 {0}ᶜ) (nhds (deriv (deriv (fun y ↦ u y t)) x)) := by
  refine (tendsto_secondDiff_deriv2 hu).congr fun dx ↦ ?_
  simp only [fdSpaceSecond_def, Int.cast_zero, zero_mul, add_zero, zero_add, Int.cast_one, one_mul,
    zero_sub, Int.cast_neg, neg_one_mul, ← sub_eq_add_neg]

/-! ### 3. Implicit forward-difference vs. explicit backward-difference discrete schemes -/

/-- Pointwise forward-difference finite-difference equation at node `(i, n)`. -/
def IsImplicitFDSol (ω₀ dt dx μ : ℝ) (u : ℤ → ℤ → ℝ) (i n : ℤ) : Prop :=
  fdTimeSecond dt u i n =
    (-ω₀ ^ 2 + 2 * μ) * u i n +
      (1 - ((u i n) ^ 2 + (1 / ω₀ ^ 2) * (fdTimeForward dt u i n) ^ 2)) *
        fdTimeForward dt u i n +
      μ * fdSpaceSecond dx u i n

/-- Definitional unfolding of `IsImplicitFDSol`. -/
theorem isImplicitFDSol_def (ω₀ dt dx μ : ℝ) (u : ℤ → ℤ → ℝ) (i n : ℤ) :
    IsImplicitFDSol ω₀ dt dx μ u i n =
      (fdTimeSecond dt u i n =
        (-ω₀ ^ 2 + 2 * μ) * u i n +
          (1 - ((u i n) ^ 2 + (1 / ω₀ ^ 2) * (fdTimeForward dt u i n) ^ 2)) *
            fdTimeForward dt u i n +
          μ * fdSpaceSecond dx u i n) := by rfl

/-- Clearing denominators ($\omega_0 \neq 0$, $\Delta t \neq 0$, $\Delta x \neq 0$) shows that
`IsImplicitFDSol` is equivalent to a cubic polynomial equation in $u_i^{n+1}$, because the cubic
velocity damping term $([D_t u]_i^n)^3 = ((u_i^{n+1} - u_i^n) / \Delta t)^3$ depends cubically on
the unknown future value $u_i^{n+1}$. -/
theorem isImplicitFDSol_iff_cubic_poly {ω₀ dt dx : ℝ} (hω : ω₀ ≠ 0) (hdt : dt ≠ 0)
    (hdx : dx ≠ 0) (μ : ℝ) (u : ℤ → ℤ → ℝ) (i n : ℤ) :
    IsImplicitFDSol ω₀ dt dx μ u i n ↔
      u i (n + 1) - 2 * u i n + u i (n - 1) =
        dt ^ 2 * (-ω₀ ^ 2 + 2 * μ) * u i n +
          dt * (1 - (u i n) ^ 2) * (u i (n + 1) - u i n) -
          (1 / (ω₀ ^ 2 * dt)) * (u i (n + 1) - u i n) ^ 3 +
          (μ * dt ^ 2 / dx ^ 2) * (u (i + 1) n - 2 * u i n + u (i - 1) n) := by
  have hω2 : ω₀ ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have hdt2 : dt ^ 2 ≠ 0 := pow_ne_zero 2 hdt
  have hdx2 : dx ^ 2 ≠ 0 := pow_ne_zero 2 hdx
  rw [isImplicitFDSol_def, fdTimeSecond_def, fdTimeForward_def, fdSpaceSecond_def, div_eq_iff hdt2]
  have h1 : dt ^ 2 * (-ω₀ ^ 2 + 2 * μ) * u i n +
        dt * (1 - (u i n) ^ 2) * (u i (n + 1) - u i n) -
        (1 / (ω₀ ^ 2 * dt)) * (u i (n + 1) - u i n) ^ 3 +
        (μ * dt ^ 2 / dx ^ 2) * (u (i + 1) n - 2 * u i n + u (i - 1) n) =
      ((-ω₀ ^ 2 + 2 * μ) * u i n +
        (1 - ((u i n) ^ 2 + (1 / ω₀ ^ 2) * ((u i (n + 1) - u i n) / dt) ^ 2)) *
          ((u i (n + 1) - u i n) / dt) +
        μ * ((u (i + 1) n - 2 * u i n + u (i - 1) n) / dx ^ 2)) * dt ^ 2 := by
    field_simp [hω2, hdt, hdx2]
    ring
  rw [h1]

/-- The truncated ten-term expression printed in Section 3 of `arXiv:2208.09119v1`, which
retains the implicit $(u_i^{n+1})^2 u_i^n$ term and carries a minus sign
on $u_{i-1}^n$. -/
noncomputable def grandeExpression (ω₀ dt dx μ : ℝ) (u : ℤ → ℤ → ℝ) (i n : ℤ) : ℝ :=
  (dt ^ 2 * (-ω₀ ^ 2 + 2 * μ) + dt - dt ^ 2 * μ / dx ^ 2) * u i n -
    dt * (u i n) ^ 2 -
    (1 / (ω₀ ^ 2 * dt)) * (u i n) ^ 3 -
    dt * u i n -
    dt * (u i n * u i (n - 1)) -
    (1 / (ω₀ ^ 2 * dt)) * (u i (n - 1)) ^ 3 -
    (3 / (ω₀ ^ 2 * dt)) * (u i (n - 1) * (u i n) ^ 3) -
    (3 / (ω₀ ^ 2 * dt)) * ((u i (n + 1)) ^ 2 * u i n) +
    (μ * dt ^ 2 / dx ^ 2) * u (i + 1) n -
    (μ * dt ^ 2 / dx ^ 2) * u (i - 1) n

/-- Definitional unfolding of `grandeExpression`. -/
theorem grandeExpression_def (ω₀ dt dx μ : ℝ) (u : ℤ → ℤ → ℝ) (i n : ℤ) :
    grandeExpression ω₀ dt dx μ u i n =
      (dt ^ 2 * (-ω₀ ^ 2 + 2 * μ) + dt - dt ^ 2 * μ / dx ^ 2) * u i n -
        dt * (u i n) ^ 2 -
        (1 / (ω₀ ^ 2 * dt)) * (u i n) ^ 3 -
        dt * u i n -
        dt * (u i n * u i (n - 1)) -
        (1 / (ω₀ ^ 2 * dt)) * (u i (n - 1)) ^ 3 -
        (3 / (ω₀ ^ 2 * dt)) * (u i (n - 1) * (u i n) ^ 3) -
        (3 / (ω₀ ^ 2 * dt)) * ((u i (n + 1)) ^ 2 * u i n) +
        (μ * dt ^ 2 / dx ^ 2) * u (i + 1) n -
        (μ * dt ^ 2 / dx ^ 2) * u (i - 1) n := by
  rfl

/-- Because of the opposite signs on $u_{i+1}^n$ and $u_{i-1}^n$, `grandeExpression` fails spatial
reflection symmetry $i \mapsto -i$ on a symmetric grid profile whenever $\mu \neq 0$,
$\Delta t \neq 0$, and $\Delta x \neq 0$. -/
theorem grandeExpression_not_reflect {μ dt dx : ℝ} (hμ : μ ≠ 0) (hdt : dt ≠ 0) (hdx : dx ≠ 0)
    (ω₀ : ℝ) :
    let u : ℤ → ℤ → ℝ := fun j _ ↦ if j = 0 then 1 else 0
    grandeExpression ω₀ dt dx μ u (-1) 0 ≠ grandeExpression ω₀ dt dx μ u 1 0 := by
  intro u
  simp only [grandeExpression_def, u, show (-1 : ℤ) + 1 = 0 by ring,
    show (-1 : ℤ) - 1 = -2 by ring, show (1 : ℤ) + 1 = 2 by ring, show (1 : ℤ) - 1 = 0 by ring]
  norm_num
  intro heq
  have h2 : 2 * (μ * dt ^ 2 / dx ^ 2) = 0 := by linarith
  have hquot : μ * dt ^ 2 / dx ^ 2 = 0 := (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have hnum : μ * dt ^ 2 = 0 := (div_eq_zero_iff.1 hquot).resolve_right (pow_ne_zero 2 hdx)
  rcases mul_eq_zero.1 hnum with hμ0 | hdt0
  · exact hμ hμ0
  · exact hdt ((pow_eq_zero_iff two_ne_zero).1 hdt0)

/-- Pointwise backward-difference finite-difference equation at node `(i, n)` obtained by
discretizing the first time derivative $u_t$ via `fdTimeBackward`. -/
def IsBackwardFDSol (ω₀ dt dx μ : ℝ) (u : ℤ → ℤ → ℝ) (i n : ℤ) : Prop :=
  fdTimeSecond dt u i n =
    (-ω₀ ^ 2 + 2 * μ) * u i n +
      (1 - ((u i n) ^ 2 + (1 / ω₀ ^ 2) * (fdTimeBackward dt u i n) ^ 2)) *
        fdTimeBackward dt u i n +
      μ * fdSpaceSecond dx u i n

/-- Definitional unfolding of `IsBackwardFDSol`. -/
theorem isBackwardFDSol_def (ω₀ dt dx μ : ℝ) (u : ℤ → ℤ → ℝ) (i n : ℤ) :
    IsBackwardFDSol ω₀ dt dx μ u i n =
      (fdTimeSecond dt u i n =
        (-ω₀ ^ 2 + 2 * μ) * u i n +
          (1 - ((u i n) ^ 2 + (1 / ω₀ ^ 2) * (fdTimeBackward dt u i n) ^ 2)) *
            fdTimeBackward dt u i n +
          μ * fdSpaceSecond dx u i n) := by
  rfl

/-- Explicit recurrence coefficient $A$ multiplying $u_i^n$. -/
noncomputable def fdCoeffA (ω₀ dt dx μ : ℝ) : ℝ :=
  -(ω₀ ^ 2) * dt ^ 2 + dt + 2 + 2 * dt ^ 2 * μ - 2 * μ * dt ^ 2 / dx ^ 2

/-- Definitional unfolding of `fdCoeffA`. -/
theorem fdCoeffA_def (ω₀ dt dx μ : ℝ) :
    fdCoeffA ω₀ dt dx μ =
      -(ω₀ ^ 2) * dt ^ 2 + dt + 2 + 2 * dt ^ 2 * μ - 2 * μ * dt ^ 2 / dx ^ 2 := by
  rfl

/-- Explicit recurrence coefficient $B = -1 - \Delta t$ multiplying $u_i^{n-1}$. -/
def fdCoeffB (dt : ℝ) : ℝ := -1 - dt
/-- Definitional unfolding of `fdCoeffB`. -/
theorem fdCoeffB_def (dt : ℝ) : fdCoeffB dt = -1 - dt := by rfl

/-- Explicit recurrence coefficient $C$ multiplying $(u_i^n)^3$. -/
noncomputable def fdCoeffC (ω₀ dt : ℝ) : ℝ := -dt - 1 / (ω₀ ^ 2 * dt)
/-- Definitional unfolding of `fdCoeffC`. -/
theorem fdCoeffC_def (ω₀ dt : ℝ) : fdCoeffC ω₀ dt = -dt - 1 / (ω₀ ^ 2 * dt) := by rfl

/-- Explicit recurrence coefficient $D$ multiplying $(u_i^n)^2 u_i^{n-1}$. -/
noncomputable def fdCoeffD (ω₀ dt : ℝ) : ℝ := dt + 3 / (ω₀ ^ 2 * dt)
/-- Definitional unfolding of `fdCoeffD`. -/
theorem fdCoeffD_def (ω₀ dt : ℝ) : fdCoeffD ω₀ dt = dt + 3 / (ω₀ ^ 2 * dt) := by rfl

/-- Explicit recurrence coefficient $E$ multiplying $u_i^n (u_i^{n-1})^2$. -/
noncomputable def fdCoeffE (ω₀ dt : ℝ) : ℝ := -3 / (ω₀ ^ 2 * dt)
/-- Definitional unfolding of `fdCoeffE`. -/
theorem fdCoeffE_def (ω₀ dt : ℝ) : fdCoeffE ω₀ dt = -3 / (ω₀ ^ 2 * dt) := by rfl

/-- Explicit recurrence coefficient $F$ multiplying $(u_i^{n-1})^3$. -/
noncomputable def fdCoeffF (ω₀ dt : ℝ) : ℝ := 1 / (ω₀ ^ 2 * dt)
/-- Definitional unfolding of `fdCoeffF`. -/
theorem fdCoeffF_def (ω₀ dt : ℝ) : fdCoeffF ω₀ dt = 1 / (ω₀ ^ 2 * dt) := by rfl

/-- Explicit recurrence coefficient $G = \mu \Delta t^2 / \Delta x^2$ multiplying $u_{i+1}^n$. -/
noncomputable def fdCoeffG (dt dx μ : ℝ) : ℝ := μ * dt ^ 2 / dx ^ 2
/-- Definitional unfolding of `fdCoeffG`. -/
theorem fdCoeffG_def (dt dx μ : ℝ) : fdCoeffG dt dx μ = μ * dt ^ 2 / dx ^ 2 := by rfl

/-- Explicit recurrence coefficient $H = \mu \Delta t^2 / \Delta x^2$ multiplying $u_{i-1}^n$. -/
noncomputable def fdCoeffH (dt dx μ : ℝ) : ℝ := μ * dt ^ 2 / dx ^ 2
/-- Definitional unfolding of `fdCoeffH`. -/
theorem fdCoeffH_def (dt dx μ : ℝ) : fdCoeffH dt dx μ = μ * dt ^ 2 / dx ^ 2 := by rfl

/-- Explicit two-step update formula computing $u_i^{n+1}$ from time levels $n$ and $n - 1$. -/
noncomputable def explicitFDStep (ω₀ dt dx μ : ℝ) (u : ℤ → ℤ → ℝ) (i n : ℤ) : ℝ :=
  fdCoeffA ω₀ dt dx μ * u i n +
    fdCoeffB dt * u i (n - 1) +
    fdCoeffC ω₀ dt * (u i n) ^ 3 +
    fdCoeffD ω₀ dt * ((u i n) ^ 2 * u i (n - 1)) +
    fdCoeffE ω₀ dt * (u i n * (u i (n - 1)) ^ 2) +
    fdCoeffF ω₀ dt * (u i (n - 1)) ^ 3 +
    fdCoeffG dt dx μ * u (i + 1) n +
    fdCoeffH dt dx μ * u (i - 1) n

/-- Definitional unfolding of `explicitFDStep`. -/
theorem explicitFDStep_def (ω₀ dt dx μ : ℝ) (u : ℤ → ℤ → ℝ) (i n : ℤ) :
    explicitFDStep ω₀ dt dx μ u i n =
      fdCoeffA ω₀ dt dx μ * u i n +
        fdCoeffB dt * u i (n - 1) +
        fdCoeffC ω₀ dt * (u i n) ^ 3 +
        fdCoeffD ω₀ dt * ((u i n) ^ 2 * u i (n - 1)) +
        fdCoeffE ω₀ dt * (u i n * (u i (n - 1)) ^ 2) +
        fdCoeffF ω₀ dt * (u i (n - 1)) ^ 3 +
        fdCoeffG dt dx μ * u (i + 1) n +
        fdCoeffH dt dx μ * u (i - 1) n := by
  rfl

/-- Counterexample showing that at positive parameters $(\omega_0, \Delta t, \Delta x, \mu) =
(1, 1, 1, 1)$, `grandeExpression` differs from `explicitFDStep`. -/
theorem erratum6_counterexample_grande :
    ∃ (u : ℤ → ℤ → ℝ) (i n : ℤ),
      grandeExpression 1 1 1 1 u i n ≠ explicitFDStep 1 1 1 1 u i n := by
  refine ⟨fun _ _ ↦ 1, 0, 0, ?_⟩
  simp only [grandeExpression_def, explicitFDStep_def, fdCoeffA_def, fdCoeffB_def, fdCoeffC_def,
    fdCoeffD_def, fdCoeffE_def, fdCoeffF_def, fdCoeffG_def, fdCoeffH_def]
  norm_num

/-- For $\omega_0 \neq 0$, $\Delta t \neq 0$, and $\Delta x \neq 0$, the explicit update
$u_i^{n+1} = \mathrm{explicitFDStep}(\omega_0, \Delta t, \Delta x, \mu, u, i, n)$ is equivalent to
the backward-difference discrete PDE `IsBackwardFDSol`. -/
theorem explicitFDStep_iff_isBackwardFDSol {ω₀ dt dx : ℝ} (hω : ω₀ ≠ 0) (hdt : dt ≠ 0)
    (hdx : dx ≠ 0) (μ : ℝ) (u : ℤ → ℤ → ℝ) (i n : ℤ) :
    u i (n + 1) = explicitFDStep ω₀ dt dx μ u i n ↔ IsBackwardFDSol ω₀ dt dx μ u i n := by
  have hω2 : ω₀ ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have hdt2 : dt ^ 2 ≠ 0 := pow_ne_zero 2 hdt
  have hdx2 : dx ^ 2 ≠ 0 := pow_ne_zero 2 hdx
  rw [explicitFDStep_def, isBackwardFDSol_def, fdTimeSecond_def, fdTimeBackward_def,
    fdSpaceSecond_def, fdCoeffA_def, fdCoeffB_def, fdCoeffC_def, fdCoeffD_def, fdCoeffE_def,
    fdCoeffF_def, fdCoeffG_def, fdCoeffH_def, div_eq_iff hdt2]
  have h1 : ((-ω₀ ^ 2 + 2 * μ) * u i n +
        (1 - ((u i n) ^ 2 + (1 / ω₀ ^ 2) * ((u i n - u i (n - 1)) / dt) ^ 2)) *
          ((u i n - u i (n - 1)) / dt) +
        μ * ((u (i + 1) n - 2 * u i n + u (i - 1) n) / dx ^ 2)) * dt ^ 2 =
      ((-(ω₀ ^ 2) * dt ^ 2 + dt + 2 + 2 * dt ^ 2 * μ - 2 * μ * dt ^ 2 / dx ^ 2) * u i n +
        (-1 - dt) * u i (n - 1) +
        (-dt - 1 / (ω₀ ^ 2 * dt)) * (u i n) ^ 3 +
        (dt + 3 / (ω₀ ^ 2 * dt)) * ((u i n) ^ 2 * u i (n - 1)) +
        (-3 / (ω₀ ^ 2 * dt)) * (u i n * (u i (n - 1)) ^ 2) +
        (1 / (ω₀ ^ 2 * dt)) * (u i (n - 1)) ^ 3 +
        (μ * dt ^ 2 / dx ^ 2) * u (i + 1) n +
        (μ * dt ^ 2 / dx ^ 2) * u (i - 1) n) - 2 * u i n + u i (n - 1) := by
    field_simp [hω2, hdt, hdx2]
    ring
  rw [h1]
  constructor <;> intro h <;> linarith

/-- Supplementary Info Python solver coefficient `A` (line 517 of `main.tex`). -/
noncomputable def codeCoeffA (ω₀ dt dx μ : ℝ) : ℝ :=
  -(ω₀ ^ 2) * dt ^ 2 + dt + 2 + 2 * dt ^ 2 * μ - 2 * μ * dt ^ 2 / dx ^ 2

/-- Definitional unfolding of `codeCoeffA`. -/
theorem codeCoeffA_def (ω₀ dt dx μ : ℝ) :
    codeCoeffA ω₀ dt dx μ =
      -(ω₀ ^ 2) * dt ^ 2 + dt + 2 + 2 * dt ^ 2 * μ - 2 * μ * dt ^ 2 / dx ^ 2 := by
  rfl

/-- Supplementary Info Python solver coefficient `B` (line 518 of `main.tex`). -/
def codeCoeffB (dt : ℝ) : ℝ := 2 - dt
/-- Definitional unfolding of `codeCoeffB`. -/
theorem codeCoeffB_def (dt : ℝ) : codeCoeffB dt = 2 - dt := by rfl

/-- Supplementary Info Python solver coefficient `C` (line 519 of `main.tex`). -/
noncomputable def codeCoeffC (ω₀ dt : ℝ) : ℝ := dt * (1 / ω₀ ^ 2 - 1)
/-- Definitional unfolding of `codeCoeffC`. -/
theorem codeCoeffC_def (ω₀ dt : ℝ) : codeCoeffC ω₀ dt = dt * (1 / ω₀ ^ 2 - 1) := by rfl

/-- Supplementary Info Python solver coefficient `D` (line 520 of `main.tex`). -/
noncomputable def codeCoeffD (ω₀ dt : ℝ) : ℝ := -dt * (1 - 3 / ω₀ ^ 2)
/-- Definitional unfolding of `codeCoeffD`. -/
theorem codeCoeffD_def (ω₀ dt : ℝ) : codeCoeffD ω₀ dt = -dt * (1 - 3 / ω₀ ^ 2) := by rfl

/-- Supplementary Info Python solver coefficient `E` (line 521 of `main.tex`). -/
noncomputable def codeCoeffE (ω₀ dt : ℝ) : ℝ := 3 * dt / ω₀ ^ 2
/-- Definitional unfolding of `codeCoeffE`. -/
theorem codeCoeffE_def (ω₀ dt : ℝ) : codeCoeffE ω₀ dt = 3 * dt / ω₀ ^ 2 := by rfl

/-- Supplementary Info Python solver coefficient `F` (line 522 of `main.tex`). -/
noncomputable def codeCoeffF (ω₀ dt : ℝ) : ℝ := -dt / ω₀ ^ 2
/-- Definitional unfolding of `codeCoeffF`. -/
theorem codeCoeffF_def (ω₀ dt : ℝ) : codeCoeffF ω₀ dt = -dt / ω₀ ^ 2 := by rfl

/-- Supplementary Info Python solver coefficient `G` (line 523 of `main.tex`). -/
noncomputable def codeCoeffG (dt dx μ : ℝ) : ℝ := μ * dt ^ 2 / dx ^ 2
/-- Definitional unfolding of `codeCoeffG`. -/
theorem codeCoeffG_def (dt dx μ : ℝ) : codeCoeffG dt dx μ = μ * dt ^ 2 / dx ^ 2 := by rfl

/-- Supplementary Info Python solver coefficient `H` (line 524 of `main.tex`). -/
noncomputable def codeCoeffH (dt dx μ : ℝ) : ℝ := μ * dt ^ 2 / dx ^ 2
/-- Definitional unfolding of `codeCoeffH`. -/
theorem codeCoeffH_def (dt dx μ : ℝ) : codeCoeffH dt dx μ = μ * dt ^ 2 / dx ^ 2 := by rfl

/-- Exact agreement of `fdCoeffA` with `codeCoeffA` in the Supplementary Info solver. -/
theorem fdCoeffA_eq_code (ω₀ dt dx μ : ℝ) :
    fdCoeffA ω₀ dt dx μ = codeCoeffA ω₀ dt dx μ := by
  rfl

/-- Exact agreement of `fdCoeffG` with `codeCoeffG` in the Supplementary Info solver. -/
theorem fdCoeffG_eq_code (dt dx μ : ℝ) : fdCoeffG dt dx μ = codeCoeffG dt dx μ := by rfl

/-- Exact agreement of `fdCoeffH` with `codeCoeffH` in the Supplementary Info solver. -/
theorem fdCoeffH_eq_code (dt dx μ : ℝ) : fdCoeffH dt dx μ = codeCoeffH dt dx μ := by rfl

/-- For every $\Delta t \in \mathbb{R}$, the Supplementary Info coefficient `codeCoeffB` ($2 -
\Delta t$) disagrees with `fdCoeffB` ($-1 - \Delta t$). -/
theorem erratum6_counterexample_codeCoeffB (dt : ℝ) :
    codeCoeffB dt ≠ fdCoeffB dt := by
  rw [codeCoeffB_def, fdCoeffB_def]
  intro h
  linarith

/-- There exist positive parameters $(\omega_0, \Delta t) = (1, 1)$ at which all four nonlinear
Supplementary Info coefficients `codeCoeffC`–`codeCoeffF` differ from `fdCoeffC`–`fdCoeffF`. -/
theorem erratum6_counterexample_codeCoeffC_to_F :
    ∃ ω₀ dt : ℝ, 0 < ω₀ ∧ 0 < dt ∧
      codeCoeffC ω₀ dt ≠ fdCoeffC ω₀ dt ∧
      codeCoeffD ω₀ dt ≠ fdCoeffD ω₀ dt ∧
      codeCoeffE ω₀ dt ≠ fdCoeffE ω₀ dt ∧
      codeCoeffF ω₀ dt ≠ fdCoeffF ω₀ dt := by
  refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
  simp only [codeCoeffC_def, fdCoeffC_def, codeCoeffD_def, fdCoeffD_def,
    codeCoeffE_def, fdCoeffE_def, codeCoeffF_def, fdCoeffF_def]
  norm_num

/-- The identically zero grid state is a fixed point of `explicitFDStep`. -/
@[simp]
theorem explicitFDStep_zero (ω₀ dt dx μ : ℝ) (i n : ℤ) :
    explicitFDStep ω₀ dt dx μ (fun _ _ ↦ 0) i n = 0 := by
  simp [explicitFDStep_def]

/-- Spatial reflection invariance of `explicitFDStep`: if $u(-j, m) = u(j, m)$ for all $j$ and
$m \in \{n, n - 1\}$, then $\mathrm{explicitFDStep}$ produces identical values at $-i$ and $i$. -/
theorem explicitFDStep_reflect (ω₀ dt dx μ : ℝ) {u : ℤ → ℤ → ℝ} {n : ℤ}
    (hsym_n : ∀ j : ℤ, u (-j) n = u j n) (hsym_nm1 : ∀ j : ℤ, u (-j) (n - 1) = u j (n - 1))
    (i : ℤ) :
    explicitFDStep ω₀ dt dx μ u (-i) n = explicitFDStep ω₀ dt dx μ u i n := by
  have hip1 : -i + 1 = -(i - 1) := by ring
  have him1 : -i - 1 = -(i + 1) := by ring
  simp only [explicitFDStep_def, hip1, him1, hsym_n, hsym_nm1, fdCoeffG_def, fdCoeffH_def]
  ring

/-! ### 4. Initial velocity ghost-step elimination and boundary conditions -/

/-- For $\Delta t \neq 0$, $[D_{2t} u]_i^0 = 0 \iff u_i^{-1} = u_i^1$. -/
theorem fdTimeCentral_zero_iff {dt : ℝ} (hdt : dt ≠ 0) (u : ℤ → ℤ → ℝ) (i : ℤ) :
    fdTimeCentral dt u i 0 = 0 ↔ u i (-1) = u i 1 := by
  have h2dt : 2 * dt ≠ 0 := mul_ne_zero two_ne_zero hdt
  simp only [fdTimeCentral_def, zero_add, zero_sub]
  rw [div_eq_zero_iff]
  simp only [h2dt, or_false, sub_eq_zero, eq_comm]

/-- For $\Delta t \neq 0$, $[D_{2t} u]_i^0 = v_0 \iff u_i^{-1} = u_i^1 - 2 \Delta t\,v_0$. -/
theorem fdTimeCentral_eq_iff {dt : ℝ} (hdt : dt ≠ 0) (u : ℤ → ℤ → ℝ) (i : ℤ) (v₀ : ℝ) :
    fdTimeCentral dt u i 0 = v₀ ↔ u i (-1) = u i 1 - 2 * dt * v₀ := by
  have h2dt : 2 * dt ≠ 0 := mul_ne_zero two_ne_zero hdt
  simp only [fdTimeCentral_def, zero_add, zero_sub]
  rw [div_eq_iff h2dt]
  constructor <;> intro h <;> linarith

/-- Explicit centered first-step update $u_i^1$ when $[D_{2t} u]_i^0 = 0$ ($u_i^{-1} = u_i^1$). -/
noncomputable def fdFirstStepCentered (ω₀ dt dx μ : ℝ) (u : ℤ → ℤ → ℝ) (i : ℤ) : ℝ :=
  u i 0 + (dt ^ 2 / 2) * ((-ω₀ ^ 2 + 2 * μ) * u i 0 + μ * fdSpaceSecond dx u i 0)

/-- Definitional unfolding of `fdFirstStepCentered`. -/
theorem fdFirstStepCentered_def (ω₀ dt dx μ : ℝ) (u : ℤ → ℤ → ℝ) (i : ℤ) :
    fdFirstStepCentered ω₀ dt dx μ u i =
      u i 0 + (dt ^ 2 / 2) * ((-ω₀ ^ 2 + 2 * μ) * u i 0 + μ * fdSpaceSecond dx u i 0) := by rfl

/-- For $\Delta t \neq 0$ and $u_i^{-1} = u_i^1$, the centered-damping step-$0$ PDE holds iff
$u_i^1 = \mathrm{fdFirstStepCentered}$. -/
theorem fdFirstStepCentered_eq_of_ghost_symm {ω₀ dt dx : ℝ} (hdt : dt ≠ 0) (μ : ℝ)
    {u : ℤ → ℤ → ℝ} {i : ℤ} (hghost : u i (-1) = u i 1) :
    u i 1 = fdFirstStepCentered ω₀ dt dx μ u i ↔
      fdTimeSecond dt u i 0 =
        (-ω₀ ^ 2 + 2 * μ) * u i 0 +
          (1 - ((u i 0) ^ 2 + (1 / ω₀ ^ 2) * (fdTimeCentral dt u i 0) ^ 2)) *
            fdTimeCentral dt u i 0 +
          μ * fdSpaceSecond dx u i 0 := by
  have hdt2 : dt ^ 2 ≠ 0 := pow_ne_zero 2 hdt
  have hcent : fdTimeCentral dt u i 0 = 0 := (fdTimeCentral_zero_iff hdt u i).2 hghost
  rw [hcent, fdFirstStepCentered_def, fdTimeSecond_def]
  simp only [zero_add, zero_sub, hghost, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero]
  rw [div_eq_iff hdt2]
  constructor <;> intro h <;> linarith

/-- Homogeneous Dirichlet boundary condition $u_0^n = u_{N_x}^n = 0$. -/
def IsDirichletGridBC (Nx : ℕ) (u : ℤ → ℤ → ℝ) : Prop :=
  ∀ n : ℤ, u 0 n = 0 ∧ u (Nx : ℤ) n = 0
/-- Definitional unfolding of `IsDirichletGridBC`. -/
theorem isDirichletGridBC_def (Nx : ℕ) (u : ℤ → ℤ → ℝ) :
    IsDirichletGridBC Nx u = (∀ n : ℤ, u 0 n = 0 ∧ u (Nx : ℤ) n = 0) := by rfl
/-- Characterization of `IsDirichletGridBC` via endpoint vanishing. -/
@[simp]
theorem isDirichletGridBC_iff (Nx : ℕ) (u : ℤ → ℤ → ℝ) :
    IsDirichletGridBC Nx u ↔ ∀ n : ℤ, u 0 n = 0 ∧ u (Nx : ℤ) n = 0 := by rfl

/-- Homogeneous Neumann ghost-point reflection boundary condition $u_{-1}^n = u_1^n$ and
$u_{N_x + 1}^n = u_{N_x - 1}^n$. -/
def IsNeumannGhostBC (Nx : ℕ) (u : ℤ → ℤ → ℝ) : Prop :=
  ∀ n : ℤ, u (-1) n = u 1 n ∧ u ((Nx : ℤ) + 1) n = u ((Nx : ℤ) - 1) n
/-- Definitional unfolding of `IsNeumannGhostBC`. -/
theorem isNeumannGhostBC_def (Nx : ℕ) (u : ℤ → ℤ → ℝ) :
    IsNeumannGhostBC Nx u =
      (∀ n : ℤ, u (-1) n = u 1 n ∧ u ((Nx : ℤ) + 1) n = u ((Nx : ℤ) - 1) n) := by rfl
/-- Characterization of `IsNeumannGhostBC` via ghost-point reflection identities. -/
@[simp]
theorem isNeumannGhostBC_iff (Nx : ℕ) (u : ℤ → ℤ → ℝ) :
    IsNeumannGhostBC Nx u ↔
      ∀ n : ℤ, u (-1) n = u 1 n ∧ u ((Nx : ℤ) + 1) n = u ((Nx : ℤ) - 1) n := by rfl

/-- Spatial periodicity condition $u_{i + N_x}^n = u_i^n$. -/
def IsPeriodicGridBC (Nx : ℕ) (u : ℤ → ℤ → ℝ) : Prop :=
  ∀ i n : ℤ, u (i + (Nx : ℤ)) n = u i n
/-- Definitional unfolding of `IsPeriodicGridBC`. -/
theorem isPeriodicGridBC_def (Nx : ℕ) (u : ℤ → ℤ → ℝ) :
    IsPeriodicGridBC Nx u = (∀ i n : ℤ, u (i + (Nx : ℤ)) n = u i n) := by rfl
/-- Characterization of `IsPeriodicGridBC` as spatial $N_x$-periodicity. -/
@[simp]
theorem isPeriodicGridBC_iff (Nx : ℕ) (u : ℤ → ℤ → ℝ) :
    IsPeriodicGridBC Nx u ↔ ∀ i n : ℤ, u (i + (Nx : ℤ)) n = u i n := by rfl

/-- Explicit backward-difference update with homogeneous Dirichlet clamping at $i = 0, N_x$. -/
noncomputable def dirichletFDStep (Nx : ℕ) (ω₀ dt dx μ : ℝ) (u : ℤ → ℤ → ℝ) (i n : ℤ) : ℝ :=
  if i = 0 ∨ i = (Nx : ℤ) then 0 else explicitFDStep ω₀ dt dx μ u i n
/-- Definitional unfolding of `dirichletFDStep`. -/
theorem dirichletFDStep_def (Nx : ℕ) (ω₀ dt dx μ : ℝ) (u : ℤ → ℤ → ℝ) (i n : ℤ) :
    dirichletFDStep Nx ω₀ dt dx μ u i n =
      if i = 0 ∨ i = (Nx : ℤ) then 0 else explicitFDStep ω₀ dt dx μ u i n := by rfl

/-- At $i = 0$, `dirichletFDStep` evaluates to $0$. -/
@[simp]
theorem dirichletFDStep_boundary_left (Nx : ℕ) (ω₀ dt dx μ : ℝ) (u : ℤ → ℤ → ℝ) (n : ℤ) :
    dirichletFDStep Nx ω₀ dt dx μ u 0 n = 0 := by simp [dirichletFDStep_def]

/-- At $i = N_x$, `dirichletFDStep` evaluates to $0$. -/
@[simp]
theorem dirichletFDStep_boundary_right (Nx : ℕ) (ω₀ dt dx μ : ℝ) (u : ℤ → ℤ → ℝ) (n : ℤ) :
    dirichletFDStep Nx ω₀ dt dx μ u (Nx : ℤ) n = 0 := by simp [dirichletFDStep_def]

/-- At any interior node $0 < i < N_x$, `dirichletFDStep` coincides with `explicitFDStep`. -/
theorem dirichletFDStep_interior {Nx : ℕ} (ω₀ dt dx μ : ℝ) (u : ℤ → ℤ → ℝ) {i : ℤ}
    (hi0 : 0 < i) (hiN : i < (Nx : ℤ)) (n : ℤ) :
    dirichletFDStep Nx ω₀ dt dx μ u i n = explicitFDStep ω₀ dt dx μ u i n := by
  rw [dirichletFDStep_def]
  exact ite_eq_right_iff.2 fun h ↦ absurd h (by omega)

/-- Evolution via `dirichletFDStep` enforces `IsDirichletGridBC` and interior `IsBackwardFDSol`. -/
theorem isDirichletGridBC_of_dirichletFDStep {Nx : ℕ} {ω₀ dt dx : ℝ}
    (hω : ω₀ ≠ 0) (hdt : dt ≠ 0) (hdx : dx ≠ 0) (μ : ℝ) {u : ℤ → ℤ → ℝ}
    (hstep : ∀ n i : ℤ, u i (n + 1) = dirichletFDStep Nx ω₀ dt dx μ u i n) :
    IsDirichletGridBC Nx u ∧
      ∀ n : ℤ, ∀ i : ℤ, 0 < i → i < (Nx : ℤ) → IsBackwardFDSol ω₀ dt dx μ u i n := by
  refine ⟨fun n ↦ ?_, fun n i hi0 hiN ↦ ?_⟩
  · rw [← sub_add_cancel n 1, hstep (n - 1) 0, hstep (n - 1) (Nx : ℤ)]
    exact ⟨dirichletFDStep_boundary_left Nx ω₀ dt dx μ u (n - 1),
      dirichletFDStep_boundary_right Nx ω₀ dt dx μ u (n - 1)⟩
  · have hupd : u i (n + 1) = explicitFDStep ω₀ dt dx μ u i n := by
      rw [hstep n i, dirichletFDStep_interior ω₀ dt dx μ u hi0 hiN n]
    exact (explicitFDStep_iff_isBackwardFDSol hω hdt hdx μ u i n).1 hupd

private theorem neumannGhost_neighbor_eq {Nx : ℕ} (hNx : 1 ≤ Nx) {u : ℤ → ℤ → ℝ}
    (hbc : IsNeumannGhostBC Nx u) {n : ℤ} {c : ℝ}
    (hconst : ∀ i : ℤ, 0 ≤ i → i ≤ (Nx : ℤ) → u i n = c)
    {i : ℤ} (hi0 : 0 ≤ i) (hiN : i ≤ (Nx : ℤ)) :
    u (i + 1) n = c ∧ u (i - 1) n = c := by
  have hNx_pos : (1 : ℤ) ≤ (Nx : ℤ) := Nat.one_le_cast.2 hNx
  refine ⟨?_, ?_⟩
  · by_cases htop : i = (Nx : ℤ)
    · subst htop; rw [(hbc n).2]; exact hconst ((Nx : ℤ) - 1) (by omega) (by omega)
    · exact hconst (i + 1) (by omega) (by omega)
  · by_cases hbot : i = 0
    · subst hbot; rw [show (0 : ℤ) - 1 = -1 by ring, (hbc n).1]
      exact hconst 1 (by omega) (by omega)
    · exact hconst (i - 1) (by omega) (by omega)

/-- Under `IsNeumannGhostBC` ($N_x \ge 1$), `fdSpaceSecond` vanishes on spatially constant
layers. -/
theorem fdSpaceSecond_eq_zero_of_isNeumannGhostBC_const {Nx : ℕ} (hNx : 1 ≤ Nx)
    {u : ℤ → ℤ → ℝ} (hbc : IsNeumannGhostBC Nx u) {n : ℤ} {c : ℝ}
    (hconst : ∀ i : ℤ, 0 ≤ i → i ≤ (Nx : ℤ) → u i n = c)
    {i : ℤ} (hi0 : 0 ≤ i) (hiN : i ≤ (Nx : ℤ)) (dx : ℝ) :
    fdSpaceSecond dx u i n = 0 := by
  obtain ⟨hip1, him1⟩ := neumannGhost_neighbor_eq hNx hbc hconst hi0 hiN
  rw [fdSpaceSecond_def, hconst i hi0 hiN, hip1, him1]; ring

/-- Under `IsNeumannGhostBC` ($N_x \ge 1$), `explicitFDStep` preserves spatial uniformity. -/
theorem explicitFDStep_const_of_isNeumannGhostBC {Nx : ℕ} (hNx : 1 ≤ Nx)
    {u : ℤ → ℤ → ℝ} (hbc : IsNeumannGhostBC Nx u) {n : ℤ} {c c_prev : ℝ}
    (hconst_n : ∀ i : ℤ, 0 ≤ i → i ≤ (Nx : ℤ) → u i n = c)
    (hconst_nm1 : ∀ i : ℤ, 0 ≤ i → i ≤ (Nx : ℤ) → u i (n - 1) = c_prev)
    {i : ℤ} (hi0 : 0 ≤ i) (hiN : i ≤ (Nx : ℤ)) (ω₀ dt dx μ : ℝ) :
    explicitFDStep ω₀ dt dx μ u i n =
      (fdCoeffA ω₀ dt dx μ + fdCoeffG dt dx μ + fdCoeffH dt dx μ) * c +
        fdCoeffB dt * c_prev +
        fdCoeffC ω₀ dt * c ^ 3 +
        fdCoeffD ω₀ dt * (c ^ 2 * c_prev) +
        fdCoeffE ω₀ dt * (c * c_prev ^ 2) +
        fdCoeffF ω₀ dt * c_prev ^ 3 := by
  obtain ⟨hip1, him1⟩ := neumannGhost_neighbor_eq hNx hbc hconst_n hi0 hiN
  rw [explicitFDStep_def, hconst_n i hi0 hiN, hconst_nm1 i hi0 hiN, hip1, him1]; ring

/-- Spatial periodicity preservation for `explicitFDStep`. -/
theorem explicitFDStep_periodic (Nx : ℕ) (ω₀ dt dx μ : ℝ) {u : ℤ → ℤ → ℝ} {n : ℤ}
    (hper_n : ∀ i : ℤ, u (i + (Nx : ℤ)) n = u i n)
    (hper_nm1 : ∀ i : ℤ, u (i + (Nx : ℤ)) (n - 1) = u i (n - 1)) (i : ℤ) :
    explicitFDStep ω₀ dt dx μ u (i + (Nx : ℤ)) n = explicitFDStep ω₀ dt dx μ u i n := by
  have hip1 : i + (Nx : ℤ) + 1 = (i + 1) + (Nx : ℤ) := by ring
  have him1 : i + (Nx : ℤ) - 1 = (i - 1) + (Nx : ℤ) := by ring
  rw [explicitFDStep_def, explicitFDStep_def, hip1, him1, hper_n, hper_nm1, hper_n, hper_n]

/-- Non-vacuity witness for homogeneous Dirichlet boundary conditions on a nontrivial,
spatially nonconstant profile evolving via `dirichletFDStep` and solving `IsBackwardFDSol`. -/
theorem exists_isDirichletGridBC_nonconst :
    ∃ (Nx : ℕ) (ω₀ dt dx μ : ℝ) (u : ℤ → ℤ → ℝ),
      0 < ω₀ ∧ 0 < dt ∧ 0 < dx ∧ 0 < μ ∧
      IsDirichletGridBC Nx u ∧
      (∃ i : ℤ, 0 < i ∧ i < (Nx : ℤ) ∧ u i 0 ≠ 0) ∧
      (∀ n i : ℤ, u i (n + 1) = dirichletFDStep Nx ω₀ dt dx μ u i n) ∧
      (∀ n : ℤ, ∀ i : ℤ, 0 < i → i < (Nx : ℤ) → IsBackwardFDSol ω₀ dt dx μ u i n) := by
  let u : ℤ → ℤ → ℝ := fun i _ ↦ if i = 1 then 1 else 0
  have hstep : ∀ n i : ℤ, u i (n + 1) = dirichletFDStep 2 3 1 2 6 u i n := by
    intro n i
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [u, dirichletFDStep_def]
    · rcases eq_or_ne i 2 with rfl | hi2
      · simp [u, dirichletFDStep_def]
      · rw [dirichletFDStep_def, ite_eq_right_iff.2 fun h ↦ absurd h (by omega),
          explicitFDStep_def, fdCoeffA_def, fdCoeffB_def, fdCoeffC_def, fdCoeffD_def,
          fdCoeffE_def, fdCoeffF_def, fdCoeffG_def, fdCoeffH_def]
        rcases eq_or_ne i 1 with rfl | hi1
        · simp [u]; norm_num
        · have him1 : i - 1 ≠ 1 := by omega
          have hip1 : i + 1 ≠ 1 := by omega
          simp [u, hi1, him1, hip1]
  have hmain := isDirichletGridBC_of_dirichletFDStep
    (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0) 6 hstep
  exact ⟨2, 3, 1, 2, 6, u, by norm_num, by norm_num, by norm_num, by norm_num,
    hmain.1, ⟨1, by decide, by decide, by simp [u]⟩, hstep, hmain.2⟩

private theorem alternating_isBackwardFDSol (i n : ℤ) :
    IsBackwardFDSol 1 1 2 1 (fun j _ ↦ (-1 : ℝ) ^ j) i n := by
  have hne : (-1 : ℝ) ≠ 0 := by norm_num
  have hip1 : (-1 : ℝ) ^ (i + 1) = -((-1 : ℝ) ^ i) := by rw [zpow_add₀ hne]; norm_num
  have him1 : (-1 : ℝ) ^ (i - 1) = -((-1 : ℝ) ^ i) := by
    rw [sub_eq_add_neg, zpow_add₀ hne]; norm_num
  rw [isBackwardFDSol_def, fdTimeSecond_def, fdTimeBackward_def, fdSpaceSecond_def, hip1, him1]
  ring

/-- Non-vacuity witness for homogeneous Neumann ghost-point boundary conditions on a nontrivial,
spatially nonconstant profile solving `IsBackwardFDSol` at every grid node $(i, n)$. -/
theorem exists_isNeumannGhostBC_backwardFDSol :
    ∃ (Nx : ℕ) (ω₀ dt dx μ : ℝ) (u : ℤ → ℤ → ℝ),
      1 ≤ Nx ∧ 0 < ω₀ ∧ 0 < dt ∧ 0 < dx ∧ 0 < μ ∧
      IsNeumannGhostBC Nx u ∧ u 0 0 ≠ 0 ∧ u 0 0 ≠ u 1 0 ∧
      (∀ n i : ℤ, IsBackwardFDSol ω₀ dt dx μ u i n) := by
  let u : ℤ → ℤ → ℝ := fun i _ ↦ (-1 : ℝ) ^ i
  refine ⟨2, 1, 1, 2, 1, u, by decide, by norm_num, by norm_num, by norm_num, by norm_num,
    fun n ↦ by dsimp only [u]; norm_num, by simp [u], by simp [u]; norm_num,
    fun n i ↦ alternating_isBackwardFDSol i n⟩

/-- Non-vacuity witness for $N_x$-periodic grid boundary conditions on a nontrivial, spatially
nonconstant profile solving `IsBackwardFDSol` at every grid node $(i, n)$. -/
theorem exists_isPeriodicGridBC_backwardFDSol :
    ∃ (Nx : ℕ) (ω₀ dt dx μ : ℝ) (u : ℤ → ℤ → ℝ),
      1 ≤ Nx ∧ 0 < ω₀ ∧ 0 < dt ∧ 0 < dx ∧ 0 < μ ∧
      IsPeriodicGridBC Nx u ∧ u 0 0 ≠ 0 ∧ u 0 0 ≠ u 1 0 ∧
      (∀ n i : ℤ, IsBackwardFDSol ω₀ dt dx μ u i n) := by
  let u : ℤ → ℤ → ℝ := fun i _ ↦ (-1 : ℝ) ^ i
  refine ⟨2, 1, 1, 2, 1, u, by decide, by norm_num, by norm_num, by norm_num, by norm_num,
    fun i n ↦ ?_, by simp [u], by simp [u]; norm_num, fun n i ↦ alternating_isBackwardFDSol i n⟩
  dsimp only [u]
  rw [show ((2 : ℕ) : ℤ) = 2 from rfl, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]; norm_num

end Papers.arxiv_2208_09119
