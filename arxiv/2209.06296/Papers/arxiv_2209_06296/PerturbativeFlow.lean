module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Antonio García, R. Abraham
   Sánchez-Isidro, "$\sqrt{T\bar{T}}$-deformed oscillator inspired by ModMax", arXiv:2209.06296
   (v1), https://arxiv.org/abs/2209.06296. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06296.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Order Perturbative $\sqrt{T\overline{T}}$ Flows and All-Orders Convergence

This module formalizes the order-by-order recursive $\sqrt{T\overline{T}}$ deformations of the
two-dimensional harmonic oscillator in both the Lagrangian and Hamiltonian formalisms, explicit
low-order truncations ($k = 0, 1, 2, 3$), scaling-ratio invariance at finite order, and
convergence as $k \to \infty$ to the closed-form hyperbolic ModMax-type Lagrangian, Noether
charges, and Hamiltonian (`arXiv:2209.06296v1`, Sections 2.1 and 2.2) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_06296.evenHyperbolicTrunc`, `oddHyperbolicTrunc`: partial sums of the
  Taylor series of $\cosh\gamma$ and $\sinh\gamma$ up to total degree $k$.
* `Papers.arxiv_2209_06296.lagrangianOrder`, `energyOrder`, `angMomOrder`: finite-order
  deformed Lagrangian $L_k$, energy $E_k$, and angular momentum $J_k$.
* `Papers.arxiv_2209_06296.hasDerivAt_lagrangianOrder_succ`,
  `lagrangianOrder_succ_eq_add_intervalIntegral`, `tendsto_lagrangianOrder`, `tendsto_energyOrder`,
  `tendsto_angMomOrder`, `hasSum_deformedLagrangian`, `hasSum_deformedEnergy`,
  `hasSum_deformedAngMom`, `hasSum_lagrangianFlowOp`: recursive differential and integral flows
  $\partial_\gamma L_{k+1} = \sqrt{E_k^2 - J_k^2}$, infinite-series expansions, and convergence to
  $(L, E, J)$.
* `Papers.arxiv_2209_06296.hamiltonianOrder`, `dualityOrder`, `rotOrder`: finite-order deformed
  Hamiltonian $H_k$ and charges $s_k, j_k$.
* `Papers.arxiv_2209_06296.hasDerivAt_hamiltonianOrder_succ`,
  `hamiltonianOrder_succ_eq_sub_intervalIntegral`, `dualityOrder_div_rotOrder`,
  `tendsto_hamiltonianOrder`, `tendsto_dualityOrder`, `tendsto_rotOrder`,
  `hasSum_deformedHamiltonian`, `hasSum_hamiltonianFlowOp`, `perturbativeFlow_nonvacuity`:
  recursive differential and integral flows $\partial_\gamma H_{k+1} = -\sqrt{s_k^2 - j_k^2}$, ratio
  invariance $s_k / j_k = s_0 / j_0$, infinite-series expansions, convergence to $(H, s_\gamma,
  j_\gamma)$, and joint intended-domain non-vacuity.

## Source correspondence

* Section 2.1 (`2209.06296v1.tex:116-188`): perturbative Lagrangian flow $L_{n+1} = L_0 +
  \int d\gamma\, O_n^\gamma$, explicit $L_1, E_1, J_1, L_2, E_2, J_2, L_3$, and infinite-series
  resummation.
* Section 2.2 (`2209.06296v1.tex:229-306`): perturbative Hamiltonian flow $H_{n+1} = s_0 -
  \int d\gamma\, O_n^\gamma$, explicit $H_1, s_1, j_1, H_2, s_2, j_2, H_3$, ratio invariance,
  and infinite-series resummation.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_06296

/-! ### Truncated hyperbolic series -/

/-- Even hyperbolic partial sum $\sum_{n=0}^{\lfloor k/2 \rfloor} \frac{\gamma^{2n}}{(2n)!}$. -/
noncomputable def evenHyperbolicTrunc (k : ℕ) (γ : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (k / 2 + 1), γ ^ (2 * n) / ((2 * n).factorial : ℝ)

theorem evenHyperbolicTrunc_def :
    evenHyperbolicTrunc = fun k γ ↦
      ∑ n ∈ Finset.range (k / 2 + 1), γ ^ (2 * n) / ((2 * n).factorial : ℝ) :=
  (rfl)

@[simp]
theorem evenHyperbolicTrunc_apply (k : ℕ) (γ : ℝ) :
    evenHyperbolicTrunc k γ =
      ∑ n ∈ Finset.range (k / 2 + 1), γ ^ (2 * n) / ((2 * n).factorial : ℝ) :=
  (rfl)

/-- Odd hyperbolic partial sum
$\sum_{n=0}^{\lfloor (k+1)/2 \rfloor - 1} \frac{\gamma^{2n+1}}{(2n+1)!}$. -/
noncomputable def oddHyperbolicTrunc (k : ℕ) (γ : ℝ) : ℝ :=
  ∑ n ∈ Finset.range ((k + 1) / 2), γ ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)

theorem oddHyperbolicTrunc_def :
    oddHyperbolicTrunc = fun k γ ↦
      ∑ n ∈ Finset.range ((k + 1) / 2), γ ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) :=
  (rfl)

@[simp]
theorem oddHyperbolicTrunc_apply (k : ℕ) (γ : ℝ) :
    oddHyperbolicTrunc k γ =
      ∑ n ∈ Finset.range ((k + 1) / 2), γ ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) :=
  (rfl)

theorem evenHyperbolicTrunc_zero_arg (k : ℕ) : evenHyperbolicTrunc k 0 = 1 := by
  rw [evenHyperbolicTrunc_apply, Finset.sum_eq_single 0]
  · simp
  · intro n _ hn
    have h2 : 2 * n ≠ 0 := by omega
    simp [zero_pow h2]
  · simp

theorem oddHyperbolicTrunc_zero_arg (k : ℕ) : oddHyperbolicTrunc k 0 = 0 := by
  rw [oddHyperbolicTrunc_apply]
  exact Finset.sum_eq_zero fun n _ ↦ by simp

private theorem hasDerivAt_evenHyperbolicTrunc_succ (k : ℕ) (γ : ℝ) :
    HasDerivAt (evenHyperbolicTrunc (k + 1)) (oddHyperbolicTrunc k γ) γ := by
  simp only [evenHyperbolicTrunc_def, oddHyperbolicTrunc_def]
  have hsum : HasDerivAt
      (fun g : ℝ ↦ ∑ n ∈ Finset.range ((k + 1) / 2 + 1), g ^ (2 * n) / ((2 * n).factorial : ℝ))
      (∑ n ∈ Finset.range ((k + 1) / 2 + 1),
        ((2 * n : ℕ) : ℝ) * γ ^ (2 * n - 1) / ((2 * n).factorial : ℝ)) γ := by
    refine HasDerivAt.fun_sum fun n _ ↦ ?_
    exact (hasDerivAt_pow (2 * n) γ).div_const ((2 * n).factorial : ℝ)
  refine hsum.congr_deriv ?_
  rw [Finset.sum_range_succ']
  simp only [mul_zero, Nat.cast_zero, zero_mul, zero_div, add_zero]
  have hdiv : ∀ n : ℕ,
      ((2 * (n + 1) : ℕ) : ℝ) * γ ^ (2 * (n + 1) - 1) / ((2 * (n + 1)).factorial : ℝ) =
      γ ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
    intro n
    have hpow : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    have hfac : ((2 * (n + 1)).factorial : ℝ) =
        ((2 * (n + 1) : ℕ) : ℝ) * ((2 * n + 1).factorial : ℝ) := by
      have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [h2, Nat.factorial_succ, Nat.cast_mul]
    have hne : ((2 * (n + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hpow, hfac]
    field_simp [hne]
  exact Finset.sum_congr rfl fun n _ ↦ hdiv n

private theorem hasDerivAt_oddHyperbolicTrunc_succ (k : ℕ) (γ : ℝ) :
    HasDerivAt (oddHyperbolicTrunc (k + 1)) (evenHyperbolicTrunc k γ) γ := by
  simp only [evenHyperbolicTrunc_def, oddHyperbolicTrunc_def]
  have hsum : HasDerivAt
      (fun g : ℝ ↦ ∑ n ∈ Finset.range ((k + 2) / 2),
        g ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ))
      (∑ n ∈ Finset.range ((k + 2) / 2),
        ((2 * n + 1 : ℕ) : ℝ) * γ ^ (2 * n) / ((2 * n + 1).factorial : ℝ)) γ := by
    refine HasDerivAt.fun_sum fun n _ ↦ ?_
    simpa [Nat.add_sub_cancel] using
      (hasDerivAt_pow (2 * n + 1) γ).div_const ((2 * n + 1).factorial : ℝ)
  have hidx : (k + 1 + 1) / 2 = k / 2 + 1 := by omega
  have hidx' : (k + 2) / 2 = k / 2 + 1 := by omega
  rw [hidx]
  rw [hidx'] at hsum
  refine hsum.congr_deriv ?_
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hfac : ((2 * n + 1).factorial : ℝ) =
      ((2 * n + 1 : ℕ) : ℝ) * ((2 * n).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hne : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hfac]
  field_simp [hne]

private theorem tendsto_evenHyperbolicTrunc (γ : ℝ) :
    Filter.Tendsto (fun k ↦ evenHyperbolicTrunc k γ) Filter.atTop (nhds (Real.cosh γ)) := by
  have ht : Filter.Tendsto
      (fun N ↦ ∑ n ∈ Finset.range N, γ ^ (2 * n) / ((2 * n).factorial : ℝ))
      Filter.atTop (nhds (Real.cosh γ)) :=
    (Real.hasSum_cosh γ).tendsto_sum_nat
  exact ht.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun k hk ↦ by omega⟩)

private theorem tendsto_oddHyperbolicTrunc (γ : ℝ) :
    Filter.Tendsto (fun k ↦ oddHyperbolicTrunc k γ) Filter.atTop (nhds (Real.sinh γ)) := by
  have ht : Filter.Tendsto
      (fun N ↦ ∑ n ∈ Finset.range N, γ ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ))
      Filter.atTop (nhds (Real.sinh γ)) :=
    (Real.hasSum_sinh γ).tendsto_sum_nat
  exact ht.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun k hk ↦ by omega⟩)

/-! ### Lagrangian perturbative expansion and convergence -/

/-- The $k$-th order deformed Lagrangian $L_k(\gamma, q, v)$. -/
noncomputable def lagrangianOrder (k : ℕ) (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  evenHyperbolicTrunc k γ * lagrangian0 q v +
    oddHyperbolicTrunc k γ * Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)

theorem lagrangianOrder_def :
    lagrangianOrder = fun k γ q v ↦ evenHyperbolicTrunc k γ * lagrangian0 q v +
      oddHyperbolicTrunc k γ * Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) :=
  (rfl)

@[simp]
theorem lagrangianOrder_apply (k : ℕ) (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    lagrangianOrder k γ q v = evenHyperbolicTrunc k γ * lagrangian0 q v +
      oddHyperbolicTrunc k γ * Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) :=
  (rfl)

/-- Zeroth-order deformed Lagrangian $L_0(\gamma, q, v) = L_0(q, v)$. -/
theorem lagrangianOrder_zero (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    lagrangianOrder 0 γ q v = lagrangian0 q v := by
  simp [lagrangianOrder_apply]

/-- Initial condition $L_k(0, q, v) = L_0(q, v)$ for every perturbative order $k$. -/
theorem lagrangianOrder_eval_zero (k : ℕ) (q v : EuclideanSpace ℝ (Fin 2)) :
    lagrangianOrder k 0 q v = lagrangian0 q v := by
  rw [lagrangianOrder_apply, evenHyperbolicTrunc_zero_arg, oddHyperbolicTrunc_zero_arg]
  ring

/-- First-order deformed Lagrangian $L_1 = L_0 + \gamma \sqrt{E_0^2 - J_0^2}$. -/
theorem lagrangianOrder_one (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    lagrangianOrder 1 γ q v =
      lagrangian0 q v + γ * Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) := by
  simp [lagrangianOrder_apply]

/-- Second-order deformed Lagrangian
$L_2 = L_0 + \gamma \sqrt{E_0^2 - J_0^2} + \frac{1}{2}\gamma^2 L_0$. -/
theorem lagrangianOrder_two (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    lagrangianOrder 2 γ q v =
      lagrangian0 q v + γ * Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) +
        (1 / 2 : ℝ) * γ ^ 2 * lagrangian0 q v := by
  simp [lagrangianOrder_apply, Finset.sum_range_succ]
  ring

/-- Third-order deformed Lagrangian
$L_3 = L_0 + \gamma \sqrt{E_0^2 - J_0^2} + \frac{1}{2}\gamma^2 L_0 +
\frac{1}{6}\gamma^3 \sqrt{E_0^2 - J_0^2}$. -/
theorem lagrangianOrder_three (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    lagrangianOrder 3 γ q v =
      lagrangian0 q v + γ * Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) +
        (1 / 2 : ℝ) * γ ^ 2 * lagrangian0 q v +
        (1 / 6 : ℝ) * γ ^ 3 * Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) := by
  simp [lagrangianOrder_apply, Finset.sum_range_succ]
  ring

/-- The $k$-th order deformed Noether energy $E_k(\gamma, q, v)$. -/
noncomputable def energyOrder (k : ℕ) (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  energy0 q v * (evenHyperbolicTrunc k γ +
    oddHyperbolicTrunc k γ * lagrangian0 q v / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2))

theorem energyOrder_def :
    energyOrder = fun k γ q v ↦ energy0 q v *
      (evenHyperbolicTrunc k γ +
        oddHyperbolicTrunc k γ * lagrangian0 q v /
          Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)) :=
  (rfl)

@[simp]
theorem energyOrder_apply (k : ℕ) (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    energyOrder k γ q v = energy0 q v *
      (evenHyperbolicTrunc k γ +
        oddHyperbolicTrunc k γ * lagrangian0 q v /
          Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)) :=
  (rfl)

/-- The $k$-th order deformed Noether angular momentum $J_k(\gamma, q, v)$. -/
noncomputable def angMomOrder (k : ℕ) (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  angMom0 q v * (evenHyperbolicTrunc k γ +
    oddHyperbolicTrunc k γ * lagrangian0 q v / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2))

theorem angMomOrder_def :
    angMomOrder = fun k γ q v ↦ angMom0 q v *
      (evenHyperbolicTrunc k γ +
        oddHyperbolicTrunc k γ * lagrangian0 q v /
          Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)) :=
  (rfl)

@[simp]
theorem angMomOrder_apply (k : ℕ) (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    angMomOrder k γ q v = angMom0 q v *
      (evenHyperbolicTrunc k γ +
        oddHyperbolicTrunc k γ * lagrangian0 q v /
          Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)) :=
  (rfl)

/-- Zeroth-order deformed Noether energy $E_0(\gamma, q, v) = E_0(q, v)$. -/
theorem energyOrder_zero (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    energyOrder 0 γ q v = energy0 q v := by
  simp [energyOrder_apply]

/-- First-order deformed Noether energy
$E_1 = E_0 \left(1 + \frac{L_0 \gamma}{\sqrt{E_0^2 - J_0^2}}\right)$. -/
theorem energyOrder_one (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    energyOrder 1 γ q v = energy0 q v *
      (1 + lagrangian0 q v * γ / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)) := by
  simp only [energyOrder_apply, evenHyperbolicTrunc_apply, oddHyperbolicTrunc_apply]
  congr 1
  simp
  ring

/-- Second-order deformed Noether energy
$E_2 = E_0 \left(1 + \frac{L_0 \gamma}{\sqrt{E_0^2 - J_0^2}} + \frac{1}{2}\gamma^2\right)$. -/
theorem energyOrder_two (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    energyOrder 2 γ q v = energy0 q v *
      (1 + lagrangian0 q v * γ / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) +
        (1 / 2 : ℝ) * γ ^ 2) := by
  simp only [energyOrder_apply, evenHyperbolicTrunc_apply, oddHyperbolicTrunc_apply]
  congr 1
  simp [Finset.sum_range_succ]
  ring

/-- Zeroth-order deformed angular momentum $J_0(\gamma, q, v) = J_0(q, v)$. -/
theorem angMomOrder_zero (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    angMomOrder 0 γ q v = angMom0 q v := by
  simp [angMomOrder_apply]

/-- First-order deformed angular momentum
$J_1 = J_0 \left(1 + \frac{L_0 \gamma}{\sqrt{E_0^2 - J_0^2}}\right)$. -/
theorem angMomOrder_one (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    angMomOrder 1 γ q v = angMom0 q v *
      (1 + lagrangian0 q v * γ / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)) := by
  simp only [angMomOrder_apply, evenHyperbolicTrunc_apply, oddHyperbolicTrunc_apply]
  congr 1
  simp
  ring

/-- Second-order deformed angular momentum
$J_2 = J_0 \left(1 + \frac{L_0 \gamma}{\sqrt{E_0^2 - J_0^2}} + \frac{1}{2}\gamma^2\right)$. -/
theorem angMomOrder_two (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    angMomOrder 2 γ q v = angMom0 q v *
      (1 + lagrangian0 q v * γ / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) +
        (1 / 2 : ℝ) * γ ^ 2) := by
  simp only [angMomOrder_apply, evenHyperbolicTrunc_apply, oddHyperbolicTrunc_apply]
  congr 1
  simp [Finset.sum_range_succ]
  ring

private theorem sqrt_order_scale (s j f : ℝ) (hpos : 0 < s ^ 2 - j ^ 2) (hf : 0 ≤ f) :
    Real.sqrt ((s * f) ^ 2 - (j * f) ^ 2) = f * Real.sqrt (s ^ 2 - j ^ 2) := by
  set Δ := Real.sqrt (s ^ 2 - j ^ 2)
  have hΔ_sq : Δ ^ 2 = s ^ 2 - j ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  have hsq : (s * f) ^ 2 - (j * f) ^ 2 = (f * Δ) ^ 2 := by
    linear_combination f ^ 2 * hΔ_sq.symm
  rw [hsq, Real.sqrt_sq (mul_nonneg hf (Real.sqrt_nonneg _))]

/-- First-order $\sqrt{T\overline{T}}$ operator
$O_1^\gamma = \sqrt{E_1^2 - J_1^2} = \sqrt{E_0^2 - J_0^2} + \gamma L_0$. -/
theorem sqrt_energyOrder_one_sq_sub_angMomOrder_one_sq (γ : ℝ) {q v : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2)
    (hnonneg : 0 ≤ 1 + lagrangian0 q v * γ / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)) :
    Real.sqrt (energyOrder 1 γ q v ^ 2 - angMomOrder 1 γ q v ^ 2) =
      Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) + γ * lagrangian0 q v := by
  set Δ := Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)
  have hΔ_ne : Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  rw [energyOrder_one, angMomOrder_one, sqrt_order_scale _ _ _ hpos hnonneg]
  field_simp [hΔ_ne]
  ring

/-- Second-order $\sqrt{T\overline{T}}$ operator
$O_2^\gamma = \sqrt{E_2^2 - J_2^2} =
\sqrt{E_0^2 - J_0^2} + \gamma L_0 + \frac{1}{2}\gamma^2\sqrt{E_0^2 - J_0^2}$. -/
theorem sqrt_energyOrder_two_sq_sub_angMomOrder_two_sq (γ : ℝ) {q v : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2)
    (hnonneg : 0 ≤ 1 + lagrangian0 q v * γ / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) +
      (1 / 2 : ℝ) * γ ^ 2) :
    Real.sqrt (energyOrder 2 γ q v ^ 2 - angMomOrder 2 γ q v ^ 2) =
      Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) + γ * lagrangian0 q v +
        (1 / 2 : ℝ) * γ ^ 2 * Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) := by
  set Δ := Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)
  have hΔ_ne : Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  rw [energyOrder_two, angMomOrder_two, sqrt_order_scale _ _ _ hpos hnonneg]
  field_simp [hΔ_ne]
  ring

/-- Perturbative recursive flow equation
$\frac{\partial L_{k+1}}{\partial \gamma} = \sqrt{E_k^2 - J_k^2}$ when the order-$k$ scale factor
is nonnegative. -/
theorem hasDerivAt_lagrangianOrder_succ (k : ℕ) (γ : ℝ) {q v : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2)
    (hnonneg : 0 ≤ evenHyperbolicTrunc k γ +
      oddHyperbolicTrunc k γ * lagrangian0 q v / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)) :
    HasDerivAt (fun g ↦ lagrangianOrder (k + 1) g q v)
      (Real.sqrt (energyOrder k γ q v ^ 2 - angMomOrder k γ q v ^ 2)) γ := by
  set Δ := Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr hpos
  have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos
  have hΔ_sq : Δ ^ 2 = energy0 q v ^ 2 - angMom0 q v ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  set f := evenHyperbolicTrunc k γ + oddHyperbolicTrunc k γ * lagrangian0 q v / Δ
  have hsqrt : Real.sqrt (energyOrder k γ q v ^ 2 - angMomOrder k γ q v ^ 2) =
      oddHyperbolicTrunc k γ * lagrangian0 q v + evenHyperbolicTrunc k γ * Δ := by
    have hsq : energyOrder k γ q v ^ 2 - angMomOrder k γ q v ^ 2 = (Δ * f) ^ 2 := by
      rw [energyOrder_apply, angMomOrder_apply]
      change (energy0 q v * f) ^ 2 - (angMom0 q v * f) ^ 2 = (Δ * f) ^ 2
      have hsub : (energy0 q v * f) ^ 2 - (angMom0 q v * f) ^ 2 = Δ ^ 2 * f ^ 2 := by
        rw [hΔ_sq]
        ring
      rw [hsub]
      ring
    rw [hsq, Real.sqrt_sq (mul_nonneg (le_of_lt hΔ_pos) hnonneg)]
    dsimp only [f]
    field_simp [hΔ_ne]
    ring
  rw [hsqrt]
  simp only [lagrangianOrder_def]
  exact ((hasDerivAt_evenHyperbolicTrunc_succ k γ).mul_const (lagrangian0 q v)).add
    ((hasDerivAt_oddHyperbolicTrunc_succ k γ).mul_const Δ)

/-- Convergence of the perturbative Lagrangian expansion $L_k(\gamma, q, v) \to L(\gamma, q, v)$
as $k \to \infty$. -/
theorem tendsto_lagrangianOrder (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    Filter.Tendsto (fun k ↦ lagrangianOrder k γ q v) Filter.atTop
      (nhds (deformedLagrangian γ q v)) := by
  simp only [lagrangianOrder_apply, deformedLagrangian_apply]
  have hlim : lagrangian0 q v * Real.cosh γ +
      Real.sinh γ * Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) =
      Real.cosh γ * lagrangian0 q v +
      Real.sinh γ * Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) := by
    ring
  rw [hlim]
  exact ((tendsto_evenHyperbolicTrunc γ).mul_const (lagrangian0 q v)).add
    ((tendsto_oddHyperbolicTrunc γ).mul_const (Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)))

/-- Convergence of the perturbative Noether energy $E_k(\gamma, q, v) \to E(\gamma, q, v)$ as
$k \to \infty$. -/
theorem tendsto_energyOrder (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    Filter.Tendsto (fun k ↦ energyOrder k γ q v) Filter.atTop
      (nhds (deformedEnergy γ q v)) := by
  simp only [energyOrder_apply, deformedEnergy_apply]
  set c := lagrangian0 q v / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)
  have hrew : ∀ k, oddHyperbolicTrunc k γ * lagrangian0 q v /
      Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) = oddHyperbolicTrunc k γ * c := fun k ↦
    mul_div_assoc _ _ _
  simp_rw [hrew]
  have hlim : energy0 q v * (Real.cosh γ +
      lagrangian0 q v * Real.sinh γ / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)) =
      energy0 q v * (Real.cosh γ + Real.sinh γ * c) := by
    dsimp only [c]
    ring
  rw [hlim]
  exact ((tendsto_evenHyperbolicTrunc γ).add
    ((tendsto_oddHyperbolicTrunc γ).mul_const c)).const_mul (energy0 q v)

/-- Convergence of the perturbative Noether angular momentum $J_k(\gamma, q, v) \to
J(\gamma, q, v)$ as $k \to \infty$. -/
theorem tendsto_angMomOrder (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    Filter.Tendsto (fun k ↦ angMomOrder k γ q v) Filter.atTop
      (nhds (deformedAngMom γ q v)) := by
  simp only [angMomOrder_apply, deformedAngMom_apply]
  set c := lagrangian0 q v / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)
  have hrew : ∀ k, oddHyperbolicTrunc k γ * lagrangian0 q v /
      Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) = oddHyperbolicTrunc k γ * c := fun k ↦
    mul_div_assoc _ _ _
  simp_rw [hrew]
  have hlim : angMom0 q v * (Real.cosh γ +
      lagrangian0 q v * Real.sinh γ / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)) =
      angMom0 q v * (Real.cosh γ + Real.sinh γ * c) := by
    dsimp only [c]
    ring
  rw [hlim]
  exact ((tendsto_evenHyperbolicTrunc γ).add
    ((tendsto_oddHyperbolicTrunc γ).mul_const c)).const_mul (angMom0 q v)

/-- Infinite-series representation of `deformedLagrangian` (`2209.06296v1.tex:165`). -/
theorem hasSum_deformedLagrangian (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    HasSum (fun n : ℕ ↦
        (γ ^ (2 * n) / ((2 * n).factorial : ℝ)) * lagrangian0 q v +
          (γ ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) *
            Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2))
      (deformedLagrangian γ q v) := by
  have hlim : deformedLagrangian γ q v =
      Real.cosh γ * lagrangian0 q v +
        Real.sinh γ * Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) := by
    rw [deformedLagrangian_apply]; ring
  rw [hlim]
  exact ((Real.hasSum_cosh γ).mul_right (lagrangian0 q v)).add
    ((Real.hasSum_sinh γ).mul_right (Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)))

/-- Infinite-series representation of `deformedEnergy` (`2209.06296v1.tex:170`). -/
theorem hasSum_deformedEnergy (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    HasSum (fun n : ℕ ↦ energy0 q v * (γ ^ (2 * n) / ((2 * n).factorial : ℝ) +
        (γ ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) *
          (lagrangian0 q v / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2))))
      (deformedEnergy γ q v) := by
  have hlim : deformedEnergy γ q v = energy0 q v * (Real.cosh γ +
      Real.sinh γ * (lagrangian0 q v / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2))) := by
    rw [deformedEnergy_apply]; ring
  rw [hlim]
  exact ((Real.hasSum_cosh γ).add ((Real.hasSum_sinh γ).mul_right
    (lagrangian0 q v / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)))).mul_left (energy0 q v)

/-- Infinite-series representation of `deformedAngMom` (`2209.06296v1.tex:174`). -/
theorem hasSum_deformedAngMom (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    HasSum (fun n : ℕ ↦ angMom0 q v * (γ ^ (2 * n) / ((2 * n).factorial : ℝ) +
        (γ ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) *
          (lagrangian0 q v / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2))))
      (deformedAngMom γ q v) := by
  have hlim : deformedAngMom γ q v = angMom0 q v * (Real.cosh γ +
      Real.sinh γ * (lagrangian0 q v / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2))) := by
    rw [deformedAngMom_apply]; ring
  rw [hlim]
  exact ((Real.hasSum_cosh γ).add ((Real.hasSum_sinh γ).mul_right
    (lagrangian0 q v / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)))).mul_left (angMom0 q v)

/-- Infinite-series representation of `lagrangianFlowOp` (`2209.06296v1.tex:181`). -/
theorem hasSum_lagrangianFlowOp (γ : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    HasSum (fun n : ℕ ↦
        (γ ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) * lagrangian0 q v +
          (γ ^ (2 * n) / ((2 * n).factorial : ℝ)) *
            Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2))
      (lagrangianFlowOp γ q v) := by
  have hlim : lagrangianFlowOp γ q v =
      Real.sinh γ * lagrangian0 q v +
        Real.cosh γ * Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) := by
    rw [lagrangianFlowOp_apply]; ring
  rw [hlim]
  exact ((Real.hasSum_sinh γ).mul_right (lagrangian0 q v)).add
    ((Real.hasSum_cosh γ).mul_right (Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)))

/-! ### Hamiltonian perturbative expansion and convergence -/

/-- The $k$-th order deformed Hamiltonian $H_k(\gamma, q, p)$. -/
noncomputable def hamiltonianOrder (k : ℕ) (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  evenHyperbolicTrunc k γ * dualityCharge q p -
    oddHyperbolicTrunc k γ * Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)

theorem hamiltonianOrder_def :
    hamiltonianOrder = fun k γ q p ↦ evenHyperbolicTrunc k γ * dualityCharge q p -
      oddHyperbolicTrunc k γ * Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) :=
  (rfl)

@[simp]
theorem hamiltonianOrder_apply (k : ℕ) (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    hamiltonianOrder k γ q p = evenHyperbolicTrunc k γ * dualityCharge q p -
      oddHyperbolicTrunc k γ * Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) :=
  (rfl)

/-- Zeroth-order deformed Hamiltonian $H_0(\gamma, q, p) = s_0(q, p)$. -/
theorem hamiltonianOrder_zero (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    hamiltonianOrder 0 γ q p = dualityCharge q p := by
  simp [hamiltonianOrder_apply]

/-- Initial condition $H_k(0, q, p) = s_0(q, p)$ for every perturbative order $k$. -/
theorem hamiltonianOrder_eval_zero (k : ℕ) (q p : EuclideanSpace ℝ (Fin 2)) :
    hamiltonianOrder k 0 q p = dualityCharge q p := by
  rw [hamiltonianOrder_apply, evenHyperbolicTrunc_zero_arg, oddHyperbolicTrunc_zero_arg]
  ring

/-- First-order deformed Hamiltonian $H_1 = s_0 - \gamma \sqrt{s_0^2 - j_0^2}$. -/
theorem hamiltonianOrder_one (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    hamiltonianOrder 1 γ q p =
      dualityCharge q p - γ * Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) := by
  simp [hamiltonianOrder_apply]

/-- Second-order deformed Hamiltonian
$H_2 = s_0 - \gamma \sqrt{s_0^2 - j_0^2} + \frac{1}{2}\gamma^2 s_0$. -/
theorem hamiltonianOrder_two (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    hamiltonianOrder 2 γ q p =
      dualityCharge q p - γ * Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) +
        (1 / 2 : ℝ) * γ ^ 2 * dualityCharge q p := by
  simp [hamiltonianOrder_apply, Finset.sum_range_succ]
  ring

/-- Third-order deformed Hamiltonian
$H_3 = s_0 - \gamma \sqrt{s_0^2 - j_0^2} + \frac{1}{2}\gamma^2 s_0 -
\frac{1}{6}\gamma^3 \sqrt{s_0^2 - j_0^2}$. -/
theorem hamiltonianOrder_three (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    hamiltonianOrder 3 γ q p =
      dualityCharge q p - γ * Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) +
        (1 / 2 : ℝ) * γ ^ 2 * dualityCharge q p -
        (1 / 6 : ℝ) * γ ^ 3 * Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) := by
  simp [hamiltonianOrder_apply, Finset.sum_range_succ]
  ring

/-- The $k$-th order deformed phase-space duality charge $s_k(\gamma, q, p)$. -/
noncomputable def dualityOrder (k : ℕ) (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dualityCharge q p * (evenHyperbolicTrunc k γ -
    oddHyperbolicTrunc k γ * dualityCharge q p /
      Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2))

theorem dualityOrder_def :
    dualityOrder = fun k γ q p ↦ dualityCharge q p * (evenHyperbolicTrunc k γ -
      oddHyperbolicTrunc k γ * dualityCharge q p /
        Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)) :=
  (rfl)

@[simp]
theorem dualityOrder_apply (k : ℕ) (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    dualityOrder k γ q p = dualityCharge q p * (evenHyperbolicTrunc k γ -
      oddHyperbolicTrunc k γ * dualityCharge q p /
        Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)) :=
  (rfl)

/-- The $k$-th order deformed phase-space angular momentum $j_k(\gamma, q, p)$. -/
noncomputable def rotOrder (k : ℕ) (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  rotCharge q p * (evenHyperbolicTrunc k γ -
    oddHyperbolicTrunc k γ * dualityCharge q p /
      Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2))

theorem rotOrder_def :
    rotOrder = fun k γ q p ↦ rotCharge q p * (evenHyperbolicTrunc k γ -
      oddHyperbolicTrunc k γ * dualityCharge q p /
        Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)) :=
  (rfl)

@[simp]
theorem rotOrder_apply (k : ℕ) (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    rotOrder k γ q p = rotCharge q p * (evenHyperbolicTrunc k γ -
      oddHyperbolicTrunc k γ * dualityCharge q p /
        Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)) :=
  (rfl)

/-- Zeroth-order deformed duality charge $s_0(\gamma, q, p) = s_0(q, p)$. -/
theorem dualityOrder_zero (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    dualityOrder 0 γ q p = dualityCharge q p := by
  simp [dualityOrder_apply]

/-- First-order deformed duality charge
$s_1 = s_0 \left(1 - \frac{s_0 \gamma}{\sqrt{s_0^2 - j_0^2}}\right)$. -/
theorem dualityOrder_one (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    dualityOrder 1 γ q p = dualityCharge q p *
      (1 - dualityCharge q p * γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)) := by
  simp only [dualityOrder_apply, evenHyperbolicTrunc_apply, oddHyperbolicTrunc_apply]
  congr 1
  simp
  ring

/-- Second-order deformed duality charge
$s_2 = s_0 \left(1 - \frac{s_0 \gamma}{\sqrt{s_0^2 - j_0^2}} + \frac{1}{2}\gamma^2\right)$. -/
theorem dualityOrder_two (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    dualityOrder 2 γ q p = dualityCharge q p *
      (1 - dualityCharge q p * γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) +
        (1 / 2 : ℝ) * γ ^ 2) := by
  simp only [dualityOrder_apply, evenHyperbolicTrunc_apply, oddHyperbolicTrunc_apply]
  congr 1
  simp [Finset.sum_range_succ]
  ring

/-- Zeroth-order deformed rotational charge $j_0(\gamma, q, p) = j_0(q, p)$. -/
theorem rotOrder_zero (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    rotOrder 0 γ q p = rotCharge q p := by
  simp [rotOrder_apply]

/-- First-order deformed rotational charge
$j_1 = j_0 \left(1 - \frac{s_0 \gamma}{\sqrt{s_0^2 - j_0^2}}\right)$. -/
theorem rotOrder_one (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    rotOrder 1 γ q p = rotCharge q p *
      (1 - dualityCharge q p * γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)) := by
  simp only [rotOrder_apply, evenHyperbolicTrunc_apply, oddHyperbolicTrunc_apply]
  congr 1
  simp
  ring

/-- Second-order deformed rotational charge
$j_2 = j_0 \left(1 - \frac{s_0 \gamma}{\sqrt{s_0^2 - j_0^2}} + \frac{1}{2}\gamma^2\right)$. -/
theorem rotOrder_two (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    rotOrder 2 γ q p = rotCharge q p *
      (1 - dualityCharge q p * γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) +
        (1 / 2 : ℝ) * γ ^ 2) := by
  simp only [rotOrder_apply, evenHyperbolicTrunc_apply, oddHyperbolicTrunc_apply]
  congr 1
  simp [Finset.sum_range_succ]
  ring

/-- First-order Hamiltonian $\sqrt{T\overline{T}}$ operator
$O_1^\gamma = \sqrt{s_1^2 - j_1^2} = \sqrt{s_0^2 - j_0^2} - \gamma s_0$. -/
theorem sqrt_dualityOrder_one_sq_sub_rotOrder_one_sq (γ : ℝ) {q p : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2)
    (hnonneg : 0 ≤ 1 - dualityCharge q p * γ /
      Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)) :
    Real.sqrt (dualityOrder 1 γ q p ^ 2 - rotOrder 1 γ q p ^ 2) =
      Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) - γ * dualityCharge q p := by
  set Δ := Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)
  have hΔ_ne : Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  rw [dualityOrder_one, rotOrder_one, sqrt_order_scale _ _ _ hpos hnonneg]
  field_simp [hΔ_ne]
  ring

/-- Second-order Hamiltonian $\sqrt{T\overline{T}}$ operator
$O_2^\gamma = \sqrt{s_2^2 - j_2^2} =
\sqrt{s_0^2 - j_0^2} - \gamma s_0 + \frac{1}{2}\gamma^2\sqrt{s_0^2 - j_0^2}$. -/
theorem sqrt_dualityOrder_two_sq_sub_rotOrder_two_sq (γ : ℝ) {q p : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2)
    (hnonneg : 0 ≤ 1 - dualityCharge q p * γ /
      Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) + (1 / 2 : ℝ) * γ ^ 2) :
    Real.sqrt (dualityOrder 2 γ q p ^ 2 - rotOrder 2 γ q p ^ 2) =
      Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) - γ * dualityCharge q p +
        (1 / 2 : ℝ) * γ ^ 2 * Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) := by
  set Δ := Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)
  have hΔ_ne : Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  rw [dualityOrder_two, rotOrder_two, sqrt_order_scale _ _ _ hpos hnonneg]
  field_simp [hΔ_ne]
  ring

/-- Scaling ratio invariance $\frac{s_k}{j_k} = \frac{s_0}{j_0}$ on
$s_0^2 - j_0^2 > 0$ and $j_0 \ne 0$. -/
theorem dualityOrder_div_rotOrder (k : ℕ) (γ : ℝ) {q p : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) (hj : rotCharge q p ≠ 0)
    (hscale : evenHyperbolicTrunc k γ - oddHyperbolicTrunc k γ * dualityCharge q p /
      Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ≠ 0) :
    dualityOrder k γ q p / rotOrder k γ q p = dualityCharge q p / rotCharge q p := by
  rw [dualityOrder_apply, rotOrder_apply]
  set Δ := Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)
  have hΔ : Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hnum : evenHyperbolicTrunc k γ * Δ - dualityCharge q p * oddHyperbolicTrunc k γ ≠ 0 := by
    intro h0
    apply hscale
    rw [sub_eq_zero, eq_div_iff hΔ]
    linarith
  field_simp [hj, hΔ, hnum]

/-- Perturbative Hamiltonian recursive flow equation
$\frac{\partial H_{k+1}}{\partial \gamma} = -\sqrt{s_k^2 - j_k^2}$ when the order-$k$ scale
factor is nonnegative. -/
theorem hasDerivAt_hamiltonianOrder_succ (k : ℕ) (γ : ℝ) {q p : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2)
    (hnonneg : 0 ≤ evenHyperbolicTrunc k γ - oddHyperbolicTrunc k γ * dualityCharge q p /
      Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)) :
    HasDerivAt (fun g ↦ hamiltonianOrder (k + 1) g q p)
      (-Real.sqrt (dualityOrder k γ q p ^ 2 - rotOrder k γ q p ^ 2)) γ := by
  set Δ := Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr hpos
  have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos
  have hΔ_sq : Δ ^ 2 = dualityCharge q p ^ 2 - rotCharge q p ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  set f := evenHyperbolicTrunc k γ - oddHyperbolicTrunc k γ * dualityCharge q p / Δ
  have hsqrt : Real.sqrt (dualityOrder k γ q p ^ 2 - rotOrder k γ q p ^ 2) =
      evenHyperbolicTrunc k γ * Δ - oddHyperbolicTrunc k γ * dualityCharge q p := by
    have hsq : dualityOrder k γ q p ^ 2 - rotOrder k γ q p ^ 2 = (Δ * f) ^ 2 := by
      rw [dualityOrder_apply, rotOrder_apply]
      change (dualityCharge q p * f) ^ 2 - (rotCharge q p * f) ^ 2 = (Δ * f) ^ 2
      have hsub : (dualityCharge q p * f) ^ 2 - (rotCharge q p * f) ^ 2 = Δ ^ 2 * f ^ 2 := by
        rw [hΔ_sq]
        ring
      rw [hsub]
      ring
    rw [hsq, Real.sqrt_sq (mul_nonneg (le_of_lt hΔ_pos) hnonneg)]
    dsimp only [f]
    field_simp [hΔ_ne]
  rw [hsqrt]
  simp only [hamiltonianOrder_def]
  refine ((hasDerivAt_evenHyperbolicTrunc_succ k γ).mul_const (dualityCharge q p)).sub
    ((hasDerivAt_oddHyperbolicTrunc_succ k γ).mul_const Δ) |>.congr_deriv ?_
  ring

/-- Convergence of the perturbative Hamiltonian expansion $H_k(\gamma, q, p) \to H(\gamma, q, p)$
as $k \to \infty$. -/
theorem tendsto_hamiltonianOrder (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    Filter.Tendsto (fun k ↦ hamiltonianOrder k γ q p) Filter.atTop
      (nhds (deformedHamiltonian γ q p)) := by
  simp only [hamiltonianOrder_apply, deformedHamiltonian_apply]
  have hlim : dualityCharge q p * Real.cosh γ -
      Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) * Real.sinh γ =
      Real.cosh γ * dualityCharge q p -
      Real.sinh γ * Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) := by
    ring
  rw [hlim]
  exact ((tendsto_evenHyperbolicTrunc γ).mul_const (dualityCharge q p)).sub
    ((tendsto_oddHyperbolicTrunc γ).mul_const
      (Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)))

/-- Convergence of the perturbative duality charge $s_k(\gamma, q, p) \to s_\gamma(q, p)$ as
$k \to \infty$. -/
theorem tendsto_dualityOrder (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    Filter.Tendsto (fun k ↦ dualityOrder k γ q p) Filter.atTop
      (nhds (deformedDualityCharge γ q p)) := by
  simp only [dualityOrder_apply, deformedDualityCharge_apply]
  set c := dualityCharge q p / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)
  have hrew : ∀ k, oddHyperbolicTrunc k γ * dualityCharge q p /
      Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) = oddHyperbolicTrunc k γ * c :=
    fun k ↦ mul_div_assoc _ _ _
  simp_rw [hrew]
  have hlim : dualityCharge q p * (Real.cosh γ -
      dualityCharge q p * Real.sinh γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)) =
      dualityCharge q p * (Real.cosh γ - Real.sinh γ * c) := by
    dsimp only [c]
    ring
  rw [hlim]
  exact ((tendsto_evenHyperbolicTrunc γ).sub
    ((tendsto_oddHyperbolicTrunc γ).mul_const c)).const_mul (dualityCharge q p)

/-- Convergence of the perturbative rotational charge $j_k(\gamma, q, p) \to j_\gamma(q, p)$ as
$k \to \infty$. -/
theorem tendsto_rotOrder (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    Filter.Tendsto (fun k ↦ rotOrder k γ q p) Filter.atTop
      (nhds (deformedRotCharge γ q p)) := by
  simp only [rotOrder_apply, deformedRotCharge_apply]
  set c := dualityCharge q p / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)
  have hrew : ∀ k, oddHyperbolicTrunc k γ * dualityCharge q p /
      Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) = oddHyperbolicTrunc k γ * c :=
    fun k ↦ mul_div_assoc _ _ _
  simp_rw [hrew]
  have hlim : rotCharge q p * (Real.cosh γ -
      dualityCharge q p * Real.sinh γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)) =
      rotCharge q p * (Real.cosh γ - Real.sinh γ * c) := by
    dsimp only [c]
    ring
  rw [hlim]
  exact ((tendsto_evenHyperbolicTrunc γ).sub
    ((tendsto_oddHyperbolicTrunc γ).mul_const c)).const_mul (rotCharge q p)

/-- Infinite-series representation of `deformedHamiltonian` (`2209.06296v1.tex:294`). -/
theorem hasSum_deformedHamiltonian (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    HasSum (fun n : ℕ ↦
        (γ ^ (2 * n) / ((2 * n).factorial : ℝ)) * dualityCharge q p -
          (γ ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) *
            Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2))
      (deformedHamiltonian γ q p) := by
  have hlim : deformedHamiltonian γ q p =
      Real.cosh γ * dualityCharge q p -
        Real.sinh γ * Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) := by
    rw [deformedHamiltonian_apply]; ring
  rw [hlim]
  exact ((Real.hasSum_cosh γ).mul_right (dualityCharge q p)).sub
    ((Real.hasSum_sinh γ).mul_right (Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)))

/-- Infinite-series representation of `hamiltonianFlowOp` (`2209.06296v1.tex:320`). -/
theorem hasSum_hamiltonianFlowOp (γ : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    HasSum (fun n : ℕ ↦
        (γ ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) * (-dualityCharge q p) +
          (γ ^ (2 * n) / ((2 * n).factorial : ℝ)) *
            Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2))
      (hamiltonianFlowOp γ q p) := by
  have hlim : hamiltonianFlowOp γ q p =
      Real.sinh γ * (-dualityCharge q p) +
        Real.cosh γ * Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) := by
    rw [hamiltonianFlowOp_apply]; ring
  rw [hlim]
  exact ((Real.hasSum_sinh γ).mul_right (-dualityCharge q p)).add
    ((Real.hasSum_cosh γ).mul_right (Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)))

private theorem continuous_evenHyperbolicTrunc (k : ℕ) :
    Continuous (evenHyperbolicTrunc k) := by
  simp only [evenHyperbolicTrunc_def]
  fun_prop

private theorem continuous_oddHyperbolicTrunc (k : ℕ) :
    Continuous (oddHyperbolicTrunc k) := by
  simp only [oddHyperbolicTrunc_def]
  fun_prop

/-- Integral perturbative Lagrangian flow equation
$L_{k+1}(\gamma, q, v) = L_0(q, v) + \int_0^\gamma \sqrt{E_k(g, q, v)^2 - J_k(g, q, v)^2}\, dg$
(`2209.06296v1.tex:124`). -/
theorem lagrangianOrder_succ_eq_add_intervalIntegral (k : ℕ) (γ : ℝ)
    {q v : EuclideanSpace ℝ (Fin 2)} (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2)
    (hnonneg : ∀ g ∈ Set.uIcc 0 γ, 0 ≤ evenHyperbolicTrunc k g +
      oddHyperbolicTrunc k g * lagrangian0 q v / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)) :
    lagrangianOrder (k + 1) γ q v = lagrangian0 q v +
      ∫ g in (0 : ℝ)..γ, Real.sqrt (energyOrder k g q v ^ 2 - angMomOrder k g q v ^ 2) := by
  have hcont_e : Continuous (fun g ↦ energyOrder k g q v) := by
    simp only [energyOrder_def]
    exact continuous_const.mul ((continuous_evenHyperbolicTrunc k).add
      (((continuous_oddHyperbolicTrunc k).mul continuous_const).div_const _))
  have hcont_j : Continuous (fun g ↦ angMomOrder k g q v) := by
    simp only [angMomOrder_def]
    exact continuous_const.mul ((continuous_evenHyperbolicTrunc k).add
      (((continuous_oddHyperbolicTrunc k).mul continuous_const).div_const _))
  have hint : IntervalIntegrable
      (fun g ↦ Real.sqrt (energyOrder k g q v ^ 2 - angMomOrder k g q v ^ 2))
      MeasureTheory.volume 0 γ :=
    (((hcont_e.pow 2).sub (hcont_j.pow 2)).sqrt).intervalIntegrable 0 γ
  have hderiv : ∀ g ∈ Set.uIcc 0 γ,
      HasDerivAt (fun x ↦ lagrangianOrder (k + 1) x q v)
        (Real.sqrt (energyOrder k g q v ^ 2 - angMomOrder k g q v ^ 2)) g :=
    fun g hg ↦ hasDerivAt_lagrangianOrder_succ k g hpos (hnonneg g hg)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [lagrangianOrder_eval_zero] at hFTC
  linarith

/-- Integral perturbative Hamiltonian flow equation
$H_{k+1}(\gamma, q, p) = s_0(q, p) - \int_0^\gamma \sqrt{s_k(g, q, p)^2 - j_k(g, q, p)^2}\, dg$
(`2209.06296v1.tex:235`). -/
theorem hamiltonianOrder_succ_eq_sub_intervalIntegral (k : ℕ) (γ : ℝ)
    {q p : EuclideanSpace ℝ (Fin 2)} (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2)
    (hnonneg : ∀ g ∈ Set.uIcc 0 γ, 0 ≤ evenHyperbolicTrunc k g -
      oddHyperbolicTrunc k g * dualityCharge q p /
        Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)) :
    hamiltonianOrder (k + 1) γ q p = dualityCharge q p -
      ∫ g in (0 : ℝ)..γ, Real.sqrt (dualityOrder k g q p ^ 2 - rotOrder k g q p ^ 2) := by
  have hcont_s : Continuous (fun g ↦ dualityOrder k g q p) := by
    simp only [dualityOrder_def]
    exact continuous_const.mul ((continuous_evenHyperbolicTrunc k).sub
      (((continuous_oddHyperbolicTrunc k).mul continuous_const).div_const _))
  have hcont_j : Continuous (fun g ↦ rotOrder k g q p) := by
    simp only [rotOrder_def]
    exact continuous_const.mul ((continuous_evenHyperbolicTrunc k).sub
      (((continuous_oddHyperbolicTrunc k).mul continuous_const).div_const _))
  have hint : IntervalIntegrable
      (fun g ↦ Real.sqrt (dualityOrder k g q p ^ 2 - rotOrder k g q p ^ 2))
      MeasureTheory.volume 0 γ :=
    (((hcont_s.pow 2).sub (hcont_j.pow 2)).sqrt).intervalIntegrable 0 γ
  have hderiv : ∀ g ∈ Set.uIcc 0 γ,
      HasDerivAt (fun x ↦ -hamiltonianOrder (k + 1) x q p)
        (Real.sqrt (dualityOrder k g q p ^ 2 - rotOrder k g q p ^ 2)) g :=
    fun g hg ↦ (hasDerivAt_hamiltonianOrder_succ k g hpos (hnonneg g hg)).neg.congr_deriv
      (neg_neg _)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hamiltonianOrder_eval_zero] at hFTC
  linarith

/-- Non-vacuity witness for the perturbative integral flow hypotheses at $k = 1$,
$\gamma = \frac{1}{4}$, $q_0 = (1, 0)$, and $v_0 = p_0 = (0, \frac{1}{2})$. -/
theorem perturbativeFlow_nonvacuity :
    ∃ q₀ v₀ : EuclideanSpace ℝ (Fin 2),
      0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2 ∧
      0 < dualityCharge q₀ v₀ ^ 2 - rotCharge q₀ v₀ ^ 2 ∧
      (∀ g ∈ Set.uIcc (0 : ℝ) (1 / 4),
        0 < evenHyperbolicTrunc 1 g + oddHyperbolicTrunc 1 g * lagrangian0 q₀ v₀ /
          Real.sqrt (energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2)) ∧
      (∀ g ∈ Set.uIcc (0 : ℝ) (1 / 4),
        0 < evenHyperbolicTrunc 1 g - oddHyperbolicTrunc 1 g * dualityCharge q₀ v₀ /
          Real.sqrt (dualityCharge q₀ v₀ ^ 2 - rotCharge q₀ v₀ ^ 2)) ∧
      lagrangianOrder 2 (1 / 4) q₀ v₀ = lagrangian0 q₀ v₀ +
        ∫ g in (0 : ℝ)..(1 / 4),
          Real.sqrt (energyOrder 1 g q₀ v₀ ^ 2 - angMomOrder 1 g q₀ v₀ ^ 2) ∧
      hamiltonianOrder 2 (1 / 4) q₀ v₀ = dualityCharge q₀ v₀ -
        ∫ g in (0 : ℝ)..(1 / 4),
          Real.sqrt (dualityOrder 1 g q₀ v₀ ^ 2 - rotOrder 1 g q₀ v₀ ^ 2) := by
  let q₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1 / 2]
  have hq_norm : ‖q₀‖ ^ 2 = 1 := by
    rw [norm_sq_eq_two]
    simp [q₀]
  have hv_norm : ‖v₀‖ ^ 2 = 1 / 4 := by
    rw [norm_sq_eq_two]
    simp [v₀]; norm_num
  have hL0 : lagrangian0 q₀ v₀ = -3 / 8 := by
    rw [lagrangian0_apply, hq_norm, hv_norm]
    norm_num
  have hE0 : energy0 q₀ v₀ = 5 / 8 := by
    rw [energy0_apply, hq_norm, hv_norm]
    norm_num
  have hs0 : dualityCharge q₀ v₀ = 5 / 8 := by
    rw [dualityCharge_apply, hq_norm, hv_norm]
    norm_num
  have hJ0 : angMom0 q₀ v₀ = -1 / 2 := by
    rw [angMom0_apply, inner_rot90_eq_two]
    simp [q₀, v₀]; norm_num
  have hj0 : rotCharge q₀ v₀ = -1 / 2 := by
    rw [rotCharge_apply, inner_rot90_eq_two]
    simp [q₀, v₀]; norm_num
  have hpos_L : 0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2 := by
    rw [hE0, hJ0]
    norm_num
  have hpos_H : 0 < dualityCharge q₀ v₀ ^ 2 - rotCharge q₀ v₀ ^ 2 := by
    rw [hs0, hj0]
    norm_num
  have hsqrt_L : Real.sqrt (energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2) = 3 / 8 := by
    rw [show energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2 = (3 / 8) ^ 2 by rw [hE0, hJ0]; norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsqrt_H : Real.sqrt (dualityCharge q₀ v₀ ^ 2 - rotCharge q₀ v₀ ^ 2) = 3 / 8 := by
    rw [show dualityCharge q₀ v₀ ^ 2 - rotCharge q₀ v₀ ^ 2 = (3 / 8) ^ 2 by rw [hs0, hj0]; norm_num,
      Real.sqrt_sq (by norm_num)]
  have heven : ∀ g : ℝ, evenHyperbolicTrunc 1 g = 1 := fun g ↦ by
    simp [evenHyperbolicTrunc_apply]
  have hodd : ∀ g : ℝ, oddHyperbolicTrunc 1 g = g := fun g ↦ by
    simp [oddHyperbolicTrunc_apply]
  have hscale_L : ∀ g ∈ Set.uIcc (0 : ℝ) (1 / 4),
      0 < evenHyperbolicTrunc 1 g + oddHyperbolicTrunc 1 g * lagrangian0 q₀ v₀ /
        Real.sqrt (energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2) := by
    intro g hg
    rw [Set.uIcc_of_le (by norm_num)] at hg
    rw [heven, hodd, hL0, hsqrt_L]
    linarith [hg.1, hg.2]
  have hscale_H : ∀ g ∈ Set.uIcc (0 : ℝ) (1 / 4),
      0 < evenHyperbolicTrunc 1 g - oddHyperbolicTrunc 1 g * dualityCharge q₀ v₀ /
        Real.sqrt (dualityCharge q₀ v₀ ^ 2 - rotCharge q₀ v₀ ^ 2) := by
    intro g hg
    rw [Set.uIcc_of_le (by norm_num)] at hg
    rw [heven, hodd, hsqrt_H, hs0]
    linarith [hg.1, hg.2]
  refine ⟨q₀, v₀, hpos_L, hpos_H, hscale_L, hscale_H, ?_, ?_⟩
  · exact lagrangianOrder_succ_eq_add_intervalIntegral 1 (1 / 4) hpos_L
      (fun g hg ↦ le_of_lt (hscale_L g hg))
  · exact hamiltonianOrder_succ_eq_sub_intervalIntegral 1 (1 / 4) hpos_H
      (fun g hg ↦ le_of_lt (hscale_H g hg))

end Papers.arxiv_2209_06296
