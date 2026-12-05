module

/- Source paper attribution (adapted work):
   Adapted from: Alexander Fradkov, "Dynamics and Stability under Iterated Sanctions and
   Counter-sanctions", arXiv:2207.07855 (2022-07-16), https://arxiv.org/abs/2207.07855.
   Copyright (c) 2022 Alexander Fradkov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Osipov–Lanchester Continuous and Discrete Combat Models

Formalization of the continuous-time Osipov–Lanchester linear differential system and its forward
Euler discrete-time counterpart from Section 2 (`\section{Deterministic model of the repeated
sanctions dynamics}`, lines 72–95) of Alexander Fradkov, *Dynamics and Stability under Iterated
Sanctions and Counter-sanctions* (`main.tex`, `arXiv:2207.07855`).

## Main declarations

- `Papers.arxiv_2207_07855.IsOsipovLanchesterODE`,
  `Papers.arxiv_2207_07855.isOsipovLanchesterODE_def`,
  `Papers.arxiv_2207_07855.isOsipovLanchesterODE_iff`: predicate for solutions $(R, G)$ to the
  continuous-time Osipov–Lanchester system $\dot R = -\alpha G$, $\dot G = -\beta R$.
- `Papers.arxiv_2207_07855.osipovLanchesterODE_squareLaw`: Lanchester's square law
  $\beta R(t)^2 - \alpha G(t)^2 = \beta R(0)^2 - \alpha G(0)^2$.
- `Papers.arxiv_2207_07855.osipovLanchesterODE_secondOrder`: second-order uncoupled equations
  for $-\alpha G$ and $-\beta R$ along any continuous-time solution.
- `Papers.arxiv_2207_07855.osipovLanchesterODER`,
  `Papers.arxiv_2207_07855.osipovLanchesterODEG`,
  `Papers.arxiv_2207_07855.osipovLanchesterODER_def`,
  `Papers.arxiv_2207_07855.osipovLanchesterODEG_def`,
  `Papers.arxiv_2207_07855.osipovLanchesterODER_zero`,
  `Papers.arxiv_2207_07855.osipovLanchesterODEG_zero`,
  `Papers.arxiv_2207_07855.isOsipovLanchesterODE_sol`,
  `Papers.arxiv_2207_07855.eq_osipovLanchesterODE_sol`: explicit hyperbolic solution formulas
  for $\alpha, \beta > 0$, existence, and global uniqueness from initial data.
- `Papers.arxiv_2207_07855.IsOsipovLanchesterDiscrete`,
  `Papers.arxiv_2207_07855.isOsipovLanchesterDiscrete_def`,
  `Papers.arxiv_2207_07855.isOsipovLanchesterDiscrete_iff`: predicate for forward Euler
  trajectories $R_{n+1} = R_n - \alpha \Delta t G_n$, $G_{n+1} = G_n - \beta \Delta t R_n$.
- `Papers.arxiv_2207_07855.osipovLanchesterDiscreteR`,
  `Papers.arxiv_2207_07855.osipovLanchesterDiscreteG`,
  `Papers.arxiv_2207_07855.osipovLanchesterDiscreteR_def`,
  `Papers.arxiv_2207_07855.osipovLanchesterDiscreteG_def`,
  `Papers.arxiv_2207_07855.osipovLanchesterDiscreteR_zero`,
  `Papers.arxiv_2207_07855.osipovLanchesterDiscreteG_zero`,
  `Papers.arxiv_2207_07855.osipovLanchesterDiscreteR_succ`,
  `Papers.arxiv_2207_07855.osipovLanchesterDiscreteG_succ`,
  `Papers.arxiv_2207_07855.isOsipovLanchesterDiscrete_sol`,
  `Papers.arxiv_2207_07855.eq_osipovLanchesterDiscrete_sol`: constructive recursive discrete
  trajectories, step lemmas, existence, and uniqueness.
- `Papers.arxiv_2207_07855.eulerQuotient_iff_isOsipovLanchesterDiscrete`: equivalence with the
  forward Euler difference-quotient formulation when $\Delta t \neq 0$.
- `Papers.arxiv_2207_07855.osipovLanchesterDiscrete_twoStep_R`,
  `Papers.arxiv_2207_07855.osipovLanchesterDiscrete_twoStep_G`: second-order two-step linear
  recurrences for $R$ and $G$.

## Source correspondence

From Section 2 (`\section{Deterministic model of the repeated sanctions dynamics}`,
`main.tex`, lines 72–95):

- Continuous-time Osipov–Lanchester ODE system, Eq. (1) (lines 74–80):
  `Papers.arxiv_2207_07855.IsOsipovLanchesterODE`,
  `Papers.arxiv_2207_07855.isOsipovLanchesterODE_iff`,
  `Papers.arxiv_2207_07855.osipovLanchesterODE_squareLaw`,
  `Papers.arxiv_2207_07855.osipovLanchesterODE_secondOrder`,
  `Papers.arxiv_2207_07855.osipovLanchesterODER`,
  `Papers.arxiv_2207_07855.osipovLanchesterODEG`,
  `Papers.arxiv_2207_07855.isOsipovLanchesterODE_sol`,
  `Papers.arxiv_2207_07855.eq_osipovLanchesterODE_sol`.
- Forward Euler discrete-time Osipov–Lanchester system, Eq. (2) (lines 85–91):
  `Papers.arxiv_2207_07855.IsOsipovLanchesterDiscrete`,
  `Papers.arxiv_2207_07855.isOsipovLanchesterDiscrete_iff`,
  `Papers.arxiv_2207_07855.osipovLanchesterDiscreteR`,
  `Papers.arxiv_2207_07855.osipovLanchesterDiscreteG`,
  `Papers.arxiv_2207_07855.isOsipovLanchesterDiscrete_sol`,
  `Papers.arxiv_2207_07855.eq_osipovLanchesterDiscrete_sol`,
  `Papers.arxiv_2207_07855.eulerQuotient_iff_isOsipovLanchesterDiscrete`,
  `Papers.arxiv_2207_07855.osipovLanchesterDiscrete_twoStep_R`,
  `Papers.arxiv_2207_07855.osipovLanchesterDiscrete_twoStep_G`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_07855

/-! ### Continuous-time Osipov–Lanchester ODE model -/

/-- A pair of real-valued functions `(R, G)` satisfies the continuous-time Osipov–Lanchester ODE
system with firing intensities `α` and `β` if at every time `t : ℝ`, `R` has derivative `-α * G t`
and `G` has derivative `-β * R t`. -/
def IsOsipovLanchesterODE (α β : ℝ) (R G : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt R (-α * G t) t ∧ HasDerivAt G (-β * R t) t

/-- Definitional expansion of `Papers.arxiv_2207_07855.IsOsipovLanchesterODE`. -/
theorem isOsipovLanchesterODE_def (α β : ℝ) (R G : ℝ → ℝ) :
    IsOsipovLanchesterODE α β R G =
      ∀ t : ℝ, HasDerivAt R (-α * G t) t ∧ HasDerivAt G (-β * R t) t := by rfl

/-- Characterization of `Papers.arxiv_2207_07855.IsOsipovLanchesterODE`. -/
@[simp, grind =]
theorem isOsipovLanchesterODE_iff {α β : ℝ} {R G : ℝ → ℝ} :
    IsOsipovLanchesterODE α β R G ↔
      ∀ t : ℝ, HasDerivAt R (-α * G t) t ∧ HasDerivAt G (-β * R t) t := by rfl

/-- Lanchester's square law: along any continuous-time Osipov–Lanchester trajectory `(R, G)`,
the quadratic form `β * R t ^ 2 - α * G t ^ 2` is conserved in time. -/
theorem osipovLanchesterODE_squareLaw {α β : ℝ} {R G : ℝ → ℝ}
    (h : IsOsipovLanchesterODE α β R G) (t : ℝ) :
    β * R t ^ 2 - α * G t ^ 2 = β * R 0 ^ 2 - α * G 0 ^ 2 := by
  have hV : ∀ s : ℝ, HasDerivAt (fun u ↦ β * R u ^ 2 - α * G u ^ 2) 0 s := by
    intro s
    obtain ⟨hR, hG⟩ := h s
    have hR2 : HasDerivAt (fun u ↦ β * R u ^ 2) (β * (2 * R s ^ (2 - 1) * (-α * G s))) s :=
      (hR.pow 2).const_mul β
    have hG2 : HasDerivAt (fun u ↦ α * G u ^ 2) (α * (2 * G s ^ (2 - 1) * (-β * R s))) s :=
      (hG.pow 2).const_mul α
    convert hR2.sub hG2 using 1
    ring
  exact is_const_of_deriv_eq_zero (fun s ↦ (hV s).differentiableAt) (fun s ↦ (hV s).deriv) t 0

/-- Second-order uncoupled differential relations along any continuous-time Osipov–Lanchester
solution `(R, G)`. -/
theorem osipovLanchesterODE_secondOrder {α β : ℝ} {R G : ℝ → ℝ}
    (h : IsOsipovLanchesterODE α β R G) :
    ∀ t : ℝ, HasDerivAt (fun s ↦ -α * G s) (α * β * R t) t ∧
      HasDerivAt (fun s ↦ -β * R s) (α * β * G t) t := by
  intro t
  obtain ⟨hR, hG⟩ := h t
  constructor
  · convert hG.const_mul (-α) using 1
    ring
  · convert hR.const_mul (-β) using 1
    ring

/-- Explicit first component `R(t)` of the continuous-time Osipov–Lanchester hyperbolic trajectory
with parameters `α, β` and initial values `(R₀, G₀)` (solving `IsOsipovLanchesterODE` when `α > 0`
and `β > 0`). -/
noncomputable def osipovLanchesterODER (α β R₀ G₀ t : ℝ) : ℝ :=
  R₀ * Real.cosh (Real.sqrt (α * β) * t) -
    (α / Real.sqrt (α * β)) * G₀ * Real.sinh (Real.sqrt (α * β) * t)

/-- Explicit second component `G(t)` of the continuous-time Osipov–Lanchester hyperbolic trajectory
with parameters `α, β` and initial values `(R₀, G₀)` (solving `IsOsipovLanchesterODE` when `α > 0`
and `β > 0`). -/
noncomputable def osipovLanchesterODEG (α β R₀ G₀ t : ℝ) : ℝ :=
  G₀ * Real.cosh (Real.sqrt (α * β) * t) -
    (β / Real.sqrt (α * β)) * R₀ * Real.sinh (Real.sqrt (α * β) * t)

/-- Definitional expansion of `Papers.arxiv_2207_07855.osipovLanchesterODER`. -/
theorem osipovLanchesterODER_def (α β R₀ G₀ t : ℝ) :
    osipovLanchesterODER α β R₀ G₀ t =
      R₀ * Real.cosh (Real.sqrt (α * β) * t) -
        (α / Real.sqrt (α * β)) * G₀ * Real.sinh (Real.sqrt (α * β) * t) := by rfl

/-- Definitional expansion of `Papers.arxiv_2207_07855.osipovLanchesterODEG`. -/
theorem osipovLanchesterODEG_def (α β R₀ G₀ t : ℝ) :
    osipovLanchesterODEG α β R₀ G₀ t =
      G₀ * Real.cosh (Real.sqrt (α * β) * t) -
        (β / Real.sqrt (α * β)) * R₀ * Real.sinh (Real.sqrt (α * β) * t) := by rfl

/-- Initial value of `Papers.arxiv_2207_07855.osipovLanchesterODER` at `t = 0`. -/
@[simp, grind =]
theorem osipovLanchesterODER_zero (α β R₀ G₀ : ℝ) :
    osipovLanchesterODER α β R₀ G₀ 0 = R₀ := by
  simp [osipovLanchesterODER_def]

/-- Initial value of `Papers.arxiv_2207_07855.osipovLanchesterODEG` at `t = 0`. -/
@[simp, grind =]
theorem osipovLanchesterODEG_zero (α β R₀ G₀ : ℝ) :
    osipovLanchesterODEG α β R₀ G₀ 0 = G₀ := by
  simp [osipovLanchesterODEG_def]

/-- For positive firing intensities `α > 0` and `β > 0`, the explicit hyperbolic functions
`osipovLanchesterODER` and `osipovLanchesterODEG` solve the continuous-time Osipov–Lanchester
ODE system for arbitrary initial data `(R₀, G₀)`. -/
theorem isOsipovLanchesterODE_sol {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (R₀ G₀ : ℝ) :
    IsOsipovLanchesterODE α β
      (osipovLanchesterODER α β R₀ G₀) (osipovLanchesterODEG α β R₀ G₀) := by
  intro t
  have hαβ : 0 ≤ α * β := (mul_pos hα hβ).le
  have hω_pos : 0 < Real.sqrt (α * β) := Real.sqrt_pos.mpr (mul_pos hα hβ)
  have hω_ne : Real.sqrt (α * β) ≠ 0 := hω_pos.ne'
  have hω_sq : Real.sqrt (α * β) * Real.sqrt (α * β) = α * β := Real.mul_self_sqrt hαβ
  have hlin : HasDerivAt (fun s ↦ Real.sqrt (α * β) * s) (Real.sqrt (α * β)) t :=
    hasDerivAt_const_mul (Real.sqrt (α * β))
  have hcosh : HasDerivAt (fun s ↦ Real.cosh (Real.sqrt (α * β) * s))
      (Real.sinh (Real.sqrt (α * β) * t) * Real.sqrt (α * β)) t :=
    (Real.hasDerivAt_cosh (Real.sqrt (α * β) * t)).comp t hlin
  have hsinh : HasDerivAt (fun s ↦ Real.sinh (Real.sqrt (α * β) * s))
      (Real.cosh (Real.sqrt (α * β) * t) * Real.sqrt (α * β)) t :=
    (Real.hasDerivAt_sinh (Real.sqrt (α * β) * t)).comp t hlin
  constructor
  · have hdR : HasDerivAt (osipovLanchesterODER α β R₀ G₀)
        (R₀ * (Real.sinh (Real.sqrt (α * β) * t) * Real.sqrt (α * β)) -
          (α / Real.sqrt (α * β)) * G₀ *
            (Real.cosh (Real.sqrt (α * β) * t) * Real.sqrt (α * β))) t :=
      (hcosh.const_mul R₀).sub (hsinh.const_mul ((α / Real.sqrt (α * β)) * G₀))
    convert hdR using 1
    simp only [osipovLanchesterODEG_def]
    revert hω_ne hω_sq
    generalize Real.sqrt (α * β) = ω
    intro hω_ne hω_sq
    field_simp [hω_ne]
    linear_combination -R₀ * Real.sinh (ω * t) * hω_sq
  · have hdG : HasDerivAt (osipovLanchesterODEG α β R₀ G₀)
        (G₀ * (Real.sinh (Real.sqrt (α * β) * t) * Real.sqrt (α * β)) -
          (β / Real.sqrt (α * β)) * R₀ *
            (Real.cosh (Real.sqrt (α * β) * t) * Real.sqrt (α * β))) t :=
      (hcosh.const_mul G₀).sub (hsinh.const_mul ((β / Real.sqrt (α * β)) * R₀))
    convert hdG using 1
    simp only [osipovLanchesterODER_def]
    revert hω_ne hω_sq
    generalize Real.sqrt (α * β) = ω
    intro hω_ne hω_sq
    field_simp [hω_ne]
    linear_combination -G₀ * Real.sinh (ω * t) * hω_sq

private theorem eq_zero_of_isOsipovLanchesterODE_of_zero {α β : ℝ} {r g : ℝ → ℝ}
    (h : IsOsipovLanchesterODE α β r g) (hα : 0 < α) (hβ : 0 < β)
    (hr0 : r 0 = 0) (hg0 : g 0 = 0) (t : ℝ) : r t = 0 ∧ g t = 0 := by
  set ω : ℝ := Real.sqrt (α * β)
  have hαβ : 0 ≤ α * β := (mul_pos hα hβ).le
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (mul_pos hα hβ)
  have hω_sq : ω * ω = α * β := Real.mul_self_sqrt hαβ
  have hPlusDeriv : ∀ s : ℝ,
      HasDerivAt (fun u ↦ Real.exp (-ω * u) * (ω * r u - α * g u)) 0 s := by
    intro s
    obtain ⟨hr, hg⟩ := h s
    have hexp : HasDerivAt (fun u ↦ Real.exp (-ω * u)) (Real.exp (-ω * s) * (-ω)) s :=
      (Real.hasDerivAt_exp (-ω * s)).comp s (hasDerivAt_const_mul (-ω))
    have hcomb : HasDerivAt (fun u ↦ ω * r u - α * g u)
        (ω * (-α * g s) - α * (-β * r s)) s :=
      (hr.const_mul ω).sub (hg.const_mul α)
    convert hexp.mul hcomb using 1
    linear_combination Real.exp (-ω * s) * r s * hω_sq
  have hMinusDeriv : ∀ s : ℝ,
      HasDerivAt (fun u ↦ Real.exp (ω * u) * (ω * r u + α * g u)) 0 s := by
    intro s
    obtain ⟨hr, hg⟩ := h s
    have hexp : HasDerivAt (fun u ↦ Real.exp (ω * u)) (Real.exp (ω * s) * ω) s :=
      (Real.hasDerivAt_exp (ω * s)).comp s (hasDerivAt_const_mul ω)
    have hcomb : HasDerivAt (fun u ↦ ω * r u + α * g u)
        (ω * (-α * g s) + α * (-β * r s)) s :=
      (hr.const_mul ω).add (hg.const_mul α)
    convert hexp.mul hcomb using 1
    linear_combination -Real.exp (ω * s) * r s * hω_sq
  have hPlusConst := is_const_of_deriv_eq_zero
    (fun s ↦ (hPlusDeriv s).differentiableAt) (fun s ↦ (hPlusDeriv s).deriv) t 0
  have hMinusConst := is_const_of_deriv_eq_zero
    (fun s ↦ (hMinusDeriv s).differentiableAt) (fun s ↦ (hMinusDeriv s).deriv) t 0
  have hPlusZero : Real.exp (-ω * t) * (ω * r t - α * g t) = 0 := by
    simpa [hr0, hg0] using hPlusConst
  have hMinusZero : Real.exp (ω * t) * (ω * r t + α * g t) = 0 := by
    simpa [hr0, hg0] using hMinusConst
  have hPlus : ω * r t - α * g t = 0 :=
    (mul_eq_zero.mp hPlusZero).resolve_left (Real.exp_ne_zero _)
  have hMinus : ω * r t + α * g t = 0 :=
    (mul_eq_zero.mp hMinusZero).resolve_left (Real.exp_ne_zero _)
  have hr : r t = 0 := by
    have h2 : 2 * ω * r t = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left (by positivity)
  have hg : g t = 0 := by
    have h2 : 2 * α * g t = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left (by positivity)
  exact ⟨hr, hg⟩

/-- Uniqueness of solutions to the continuous-time Osipov–Lanchester ODE system for positive
firing intensities `α > 0` and `β > 0`: every solution agrees everywhere with the explicit
hyperbolic formula determined by its initial state `(R 0, G 0)`. -/
theorem eq_osipovLanchesterODE_sol {α β : ℝ} {R G : ℝ → ℝ}
    (h : IsOsipovLanchesterODE α β R G) (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    R t = osipovLanchesterODER α β (R 0) (G 0) t ∧
      G t = osipovLanchesterODEG α β (R 0) (G 0) t := by
  have hsol : IsOsipovLanchesterODE α β
      (osipovLanchesterODER α β (R 0) (G 0)) (osipovLanchesterODEG α β (R 0) (G 0)) :=
    isOsipovLanchesterODE_sol hα hβ (R 0) (G 0)
  have hdiff : IsOsipovLanchesterODE α β
      (fun s ↦ R s - osipovLanchesterODER α β (R 0) (G 0) s)
      (fun s ↦ G s - osipovLanchesterODEG α β (R 0) (G 0) s) := by
    intro s
    obtain ⟨hR1, hG1⟩ := h s
    obtain ⟨hR2, hG2⟩ := hsol s
    constructor
    · convert hR1.sub hR2 using 1
      ring
    · convert hG1.sub hG2 using 1
      ring
  have hzero := eq_zero_of_isOsipovLanchesterODE_of_zero hdiff hα hβ
    (by simp) (by simp) t
  exact ⟨sub_eq_zero.mp hzero.1, sub_eq_zero.mp hzero.2⟩

/-! ### Forward Euler discrete-time Osipov–Lanchester model -/

/-- A pair of real sequences `(R, G)` satisfies the forward Euler discrete-time Osipov–Lanchester
system with firing intensities `α, β` and sampling interval `Δt` if for every `n : ℕ`,
`R (n + 1) = R n - α * Δt * G n` and `G (n + 1) = G n - β * Δt * R n`. -/
def IsOsipovLanchesterDiscrete (α β Δt : ℝ) (R G : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, R (n + 1) = R n - α * Δt * G n ∧ G (n + 1) = G n - β * Δt * R n

/-- Definitional expansion of `Papers.arxiv_2207_07855.IsOsipovLanchesterDiscrete`. -/
theorem isOsipovLanchesterDiscrete_def (α β Δt : ℝ) (R G : ℕ → ℝ) :
    IsOsipovLanchesterDiscrete α β Δt R G =
      ∀ n : ℕ, R (n + 1) = R n - α * Δt * G n ∧ G (n + 1) = G n - β * Δt * R n := by rfl

/-- Characterization of `Papers.arxiv_2207_07855.IsOsipovLanchesterDiscrete`. -/
@[simp, grind =]
theorem isOsipovLanchesterDiscrete_iff {α β Δt : ℝ} {R G : ℕ → ℝ} :
    IsOsipovLanchesterDiscrete α β Δt R G ↔
      ∀ n : ℕ, R (n + 1) = R n - α * Δt * G n ∧ G (n + 1) = G n - β * Δt * R n := by rfl

/-- Constructive first component `R_n` of the forward Euler discrete-time Osipov–Lanchester
trajectory starting from `(R₀, G₀)`. -/
def osipovLanchesterDiscreteR (α β Δt R₀ G₀ : ℝ) (n : ℕ) : ℝ :=
  (Nat.rec (motive := fun _ ↦ ℝ × ℝ) (R₀, G₀)
    (fun _ p ↦ (p.1 - α * Δt * p.2, p.2 - β * Δt * p.1)) n).1

/-- Constructive second component `G_n` of the forward Euler discrete-time Osipov–Lanchester
trajectory starting from `(R₀, G₀)`. -/
def osipovLanchesterDiscreteG (α β Δt R₀ G₀ : ℝ) (n : ℕ) : ℝ :=
  (Nat.rec (motive := fun _ ↦ ℝ × ℝ) (R₀, G₀)
    (fun _ p ↦ (p.1 - α * Δt * p.2, p.2 - β * Δt * p.1)) n).2

/-- Definitional expansion of `Papers.arxiv_2207_07855.osipovLanchesterDiscreteR`. -/
theorem osipovLanchesterDiscreteR_def (α β Δt R₀ G₀ : ℝ) (n : ℕ) :
    osipovLanchesterDiscreteR α β Δt R₀ G₀ n =
      (Nat.rec (motive := fun _ ↦ ℝ × ℝ) (R₀, G₀)
        (fun _ p ↦ (p.1 - α * Δt * p.2, p.2 - β * Δt * p.1)) n).1 := by rfl

/-- Definitional expansion of `Papers.arxiv_2207_07855.osipovLanchesterDiscreteG`. -/
theorem osipovLanchesterDiscreteG_def (α β Δt R₀ G₀ : ℝ) (n : ℕ) :
    osipovLanchesterDiscreteG α β Δt R₀ G₀ n =
      (Nat.rec (motive := fun _ ↦ ℝ × ℝ) (R₀, G₀)
        (fun _ p ↦ (p.1 - α * Δt * p.2, p.2 - β * Δt * p.1)) n).2 := by rfl

/-- Initial value of `Papers.arxiv_2207_07855.osipovLanchesterDiscreteR` at `n = 0`. -/
@[simp, grind =]
theorem osipovLanchesterDiscreteR_zero (α β Δt R₀ G₀ : ℝ) :
    osipovLanchesterDiscreteR α β Δt R₀ G₀ 0 = R₀ := by rfl

/-- Initial value of `Papers.arxiv_2207_07855.osipovLanchesterDiscreteG` at `n = 0`. -/
@[simp, grind =]
theorem osipovLanchesterDiscreteG_zero (α β Δt R₀ G₀ : ℝ) :
    osipovLanchesterDiscreteG α β Δt R₀ G₀ 0 = G₀ := by rfl

/-- One-step recurrence for `Papers.arxiv_2207_07855.osipovLanchesterDiscreteR`. -/
@[simp, grind =]
theorem osipovLanchesterDiscreteR_succ (α β Δt R₀ G₀ : ℝ) (n : ℕ) :
    osipovLanchesterDiscreteR α β Δt R₀ G₀ (n + 1) =
      osipovLanchesterDiscreteR α β Δt R₀ G₀ n -
        α * Δt * osipovLanchesterDiscreteG α β Δt R₀ G₀ n := by rfl

/-- One-step recurrence for `Papers.arxiv_2207_07855.osipovLanchesterDiscreteG`. -/
@[simp, grind =]
theorem osipovLanchesterDiscreteG_succ (α β Δt R₀ G₀ : ℝ) (n : ℕ) :
    osipovLanchesterDiscreteG α β Δt R₀ G₀ (n + 1) =
      osipovLanchesterDiscreteG α β Δt R₀ G₀ n -
        β * Δt * osipovLanchesterDiscreteR α β Δt R₀ G₀ n := by rfl

/-- The constructive recursive sequences `osipovLanchesterDiscreteR` and
`osipovLanchesterDiscreteG` satisfy `Papers.arxiv_2207_07855.IsOsipovLanchesterDiscrete`. -/
theorem isOsipovLanchesterDiscrete_sol (α β Δt R₀ G₀ : ℝ) :
    IsOsipovLanchesterDiscrete α β Δt
      (osipovLanchesterDiscreteR α β Δt R₀ G₀)
      (osipovLanchesterDiscreteG α β Δt R₀ G₀) :=
  fun _ ↦ ⟨rfl, rfl⟩

/-- Uniqueness of discrete Osipov–Lanchester trajectories: any solution `(R, G)` equals the
constructive recursive sequences started from `(R 0, G 0)`. -/
theorem eq_osipovLanchesterDiscrete_sol {α β Δt : ℝ} {R G : ℕ → ℝ}
    (h : IsOsipovLanchesterDiscrete α β Δt R G) (n : ℕ) :
    R n = osipovLanchesterDiscreteR α β Δt (R 0) (G 0) n ∧
      G n = osipovLanchesterDiscreteG α β Δt (R 0) (G 0) n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hRk, hGk⟩ := h k
    simp only [osipovLanchesterDiscreteR_succ, osipovLanchesterDiscreteG_succ, hRk, hGk, ih.1, ih.2,
      and_self]

/-- For nonzero sampling interval `Δt ≠ 0`, the forward Euler difference-quotient system is
equivalent to `Papers.arxiv_2207_07855.IsOsipovLanchesterDiscrete`. -/
theorem eulerQuotient_iff_isOsipovLanchesterDiscrete {α β Δt : ℝ} {R G : ℕ → ℝ}
    (hΔt : Δt ≠ 0) :
    (∀ n : ℕ, (R (n + 1) - R n) / Δt = -α * G n ∧
        (G (n + 1) - G n) / Δt = -β * R n) ↔
      IsOsipovLanchesterDiscrete α β Δt R G := by
  rw [isOsipovLanchesterDiscrete_iff]
  refine forall_congr' fun n ↦ ?_
  constructor
  · rintro ⟨hR, hG⟩
    have hR' : R (n + 1) - R n = (-α * G n) * Δt := (div_eq_iff hΔt).mp hR
    have hG' : G (n + 1) - G n = (-β * R n) * Δt := (div_eq_iff hΔt).mp hG
    constructor <;> linarith
  · rintro ⟨hR, hG⟩
    constructor <;> rw [div_eq_iff hΔt] <;> linarith

/-- Two-step uncoupled recurrence for the first component `R` of a discrete Osipov–Lanchester
trajectory. -/
theorem osipovLanchesterDiscrete_twoStep_R {α β Δt : ℝ} {R G : ℕ → ℝ}
    (h : IsOsipovLanchesterDiscrete α β Δt R G) (n : ℕ) :
    R (n + 2) = 2 * R (n + 1) - (1 - α * β * Δt ^ 2) * R n := by
  obtain ⟨hR0, hG0⟩ := h n
  obtain ⟨hR1, _⟩ := h (n + 1)
  linear_combination hR1 - hR0 - α * Δt * hG0

/-- Two-step uncoupled recurrence for the second component `G` of a discrete Osipov–Lanchester
trajectory. -/
theorem osipovLanchesterDiscrete_twoStep_G {α β Δt : ℝ} {R G : ℕ → ℝ}
    (h : IsOsipovLanchesterDiscrete α β Δt R G) (n : ℕ) :
    G (n + 2) = 2 * G (n + 1) - (1 - α * β * Δt ^ 2) * G n := by
  obtain ⟨hR0, hG0⟩ := h n
  obtain ⟨_, hG1⟩ := h (n + 1)
  linear_combination hG1 - hG0 - β * Δt * hR0

end Papers.arxiv_2207_07855

end
