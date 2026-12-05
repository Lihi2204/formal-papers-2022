module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yukihiko Nakata, "Period two solution for a class of distributed delay differential equations",
arXiv:2207.13615v3 (2025-02-26), https://arxiv.org/abs/2207.13615v3. Original paper copyright
(c) 2022
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2207_13615.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General Separable Nonlinearity Definitions (`f`, `g`) for Distributed DDEs

Definitions and basic projection APIs for the general `(f, g)` distributed delay differential
equation `x'(t) = -g(∫_{0}^{1} f(x(t - s)) ds)`, the separable planar
Hamiltonian system `x'(t) = -g(y(t))`, `y'(t) = 2 * f(x(t))`, its shifted
constant-sum variant `y'(t) = f(x(t)) - f(c - x(t))`, and Special Symmetric
Periodic Solutions (`IsDDESSPS`) introduced in `arXiv:2207.13615v3`.

## Main declarations

* `Papers.arxiv_2207_13615.IsDDESol`: general `(f, g)` distributed DDE solution.
* `Papers.arxiv_2207_13615.IsSepHamSol`: general `(f, g)` Hamiltonian ODE solution.
* `Papers.arxiv_2207_13615.IsGenSepHamSol`: shifted `(f, g, c)` Hamiltonian ODE solution.
* `Papers.arxiv_2207_13615.IsDDESSPS`: general `(f, g)` Special Symmetric Periodic Solution.
* Non-trivial witnesses: `Papers.arxiv_2207_13615.isDDESol_cos_pi_witness`,
  `Papers.arxiv_2207_13615.isDDESSPS_cos_pi_witness`,
  `Papers.arxiv_2207_13615.isSepHamSol_linear_witness`,
  `Papers.arxiv_2207_13615.isGenSepHamSol_linear_witness`.
-/

public section

namespace Papers.arxiv_2207_13615

/-! ### 1. General `(f, g)` Distributed DDE Solutions -/

/-- A global solution `x : ℝ → ℝ` on `D ⊆ ℝ` to the distributed delay differential equation
`x'(t) = -g(∫_{0}^{1} f(x(t - s)) ds)`. -/
@[expose] def IsDDESol (f g : ℝ → ℝ) (D : Set ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, x t ∈ D ∧ HasDerivAt x (-g (∫ s in (0 : ℝ)..1, f (x (t - s)))) t

/-- Explicit defining formula for `Papers.arxiv_2207_13615.IsDDESol`. -/
theorem isDDESol_def (f g : ℝ → ℝ) (D : Set ℝ) (x : ℝ → ℝ) :
    IsDDESol f g D x =
      (∀ t : ℝ, x t ∈ D ∧ HasDerivAt x (-g (∫ s in (0 : ℝ)..1, f (x (t - s)))) t) :=
  rfl

/-- Characterization of `Papers.arxiv_2207_13615.IsDDESol`. -/
@[simp, grind =]
theorem isDDESol_iff (f g : ℝ → ℝ) (D : Set ℝ) (x : ℝ → ℝ) :
    IsDDESol f g D x ↔
      ∀ t : ℝ, x t ∈ D ∧ HasDerivAt x (-g (∫ s in (0 : ℝ)..1, f (x (t - s)))) t :=
  Iff.rfl

/-- For `g = id`, `Papers.arxiv_2207_13615.IsDDESol` reduces to
`Papers.arxiv_2207_13615.IsSol`. -/
theorem isDDESol_id_iff (f : ℝ → ℝ) (D : Set ℝ) (x : ℝ → ℝ) :
    IsDDESol f id D x ↔ IsSol f D x :=
  Iff.rfl

/-- Domain membership at time `t` for a general distributed DDE solution. -/
theorem IsDDESol.mem_domain {f g : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsDDESol f g D x) (t : ℝ) : x t ∈ D :=
  (hx t).1

/-- Pointwise derivative relation at time `t` for a general distributed DDE solution. -/
theorem IsDDESol.hasDerivAt {f g : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsDDESol f g D x) (t : ℝ) :
    HasDerivAt x (-g (∫ s in (0 : ℝ)..1, f (x (t - s)))) t :=
  (hx t).2

/-- Pointwise `deriv` equation at time `t` for a general distributed DDE solution. -/
theorem IsDDESol.deriv_eq {f g : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsDDESol f g D x) (t : ℝ) :
    deriv x t = -g (∫ s in (0 : ℝ)..1, f (x (t - s))) :=
  (hx.hasDerivAt t).deriv

/-- Global differentiability of a general distributed DDE solution. -/
theorem IsDDESol.differentiable {f g : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsDDESol f g D x) : Differentiable ℝ x :=
  fun t ↦ (hx.hasDerivAt t).differentiableAt

/-- Global continuity of a general distributed DDE solution. -/
theorem IsDDESol.continuous {f g : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsDDESol f g D x) : Continuous x :=
  hx.differentiable.continuous

/-- Time-translation invariance of `Papers.arxiv_2207_13615.IsDDESol`. -/
theorem IsDDESol.shift {f g : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsDDESol f g D x) (τ : ℝ) : IsDDESol f g D (fun t ↦ x (t + τ)) := by
  intro t
  refine ⟨hx.mem_domain (t + τ), ?_⟩
  simpa only [Function.comp_def, mul_one, add_sub_right_comm] using
    (hx.hasDerivAt (t + τ)).comp t ((hasDerivAt_id' t).add_const τ)

/-- Pointwise function congruence for `Papers.arxiv_2207_13615.IsDDESol`. -/
theorem IsDDESol.congr_fun {f g : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (hx : IsDDESol f g D x) (hxy : ∀ t : ℝ, x t = y t) : IsDDESol f g D y := by
  have h : x = y := funext hxy
  subst h
  exact hx

/-- Congruence of `Papers.arxiv_2207_13615.IsDDESol` under replacing `f` by an agreeing
nonlinearity on `D`. -/
theorem IsDDESol.congr_rhs {f f' g : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsDDESol f g D x) (hff' : Set.EqOn f f' D) : IsDDESol f' g D x := by
  intro t
  refine ⟨hx.mem_domain t, ?_⟩
  have hInt : (∫ s in (0 : ℝ)..1, f (x (t - s))) = ∫ s in (0 : ℝ)..1, f' (x (t - s)) :=
    intervalIntegral.integral_congr fun s _ ↦ hff' (hx.mem_domain (t - s))
  simpa only [hInt] using hx.hasDerivAt t

/-! ### 2. Separable Planar Hamiltonian ODE Systems -/

/-- A global solution `(x, y)` with `x t ∈ D` to the separable planar Hamiltonian ODE system
`x'(t) = -g(y(t))`, `y'(t) = 2 * f(x(t))`. -/
@[expose] def IsSepHamSol (f g : ℝ → ℝ) (D : Set ℝ) (x y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, x t ∈ D ∧ HasDerivAt x (-g (y t)) t ∧ HasDerivAt y (2 * f (x t)) t

/-- Explicit defining formula for `Papers.arxiv_2207_13615.IsSepHamSol`. -/
theorem isSepHamSol_def (f g : ℝ → ℝ) (D : Set ℝ) (x y : ℝ → ℝ) :
    IsSepHamSol f g D x y =
      (∀ t : ℝ, x t ∈ D ∧ HasDerivAt x (-g (y t)) t ∧ HasDerivAt y (2 * f (x t)) t) :=
  rfl

/-- Characterization of `Papers.arxiv_2207_13615.IsSepHamSol`. -/
@[simp, grind =]
theorem isSepHamSol_iff (f g : ℝ → ℝ) (D : Set ℝ) (x y : ℝ → ℝ) :
    IsSepHamSol f g D x y ↔
      ∀ t : ℝ, x t ∈ D ∧ HasDerivAt x (-g (y t)) t ∧ HasDerivAt y (2 * f (x t)) t :=
  Iff.rfl

/-- For `g = id`, `Papers.arxiv_2207_13615.IsSepHamSol` reduces to
`Papers.arxiv_2207_13615.IsHamSol`. -/
theorem isSepHamSol_id_iff (f : ℝ → ℝ) (D : Set ℝ) (x y : ℝ → ℝ) :
    IsSepHamSol f id D x y ↔ IsHamSol f D x y :=
  Iff.rfl

/-- Domain membership `x t ∈ D` for `Papers.arxiv_2207_13615.IsSepHamSol`. -/
theorem IsSepHamSol.mem_domain {f g : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (h : IsSepHamSol f g D x y) (t : ℝ) : x t ∈ D :=
  (h t).1

/-- Derivative `x'(t) = -g(y(t))` for `Papers.arxiv_2207_13615.IsSepHamSol`. -/
theorem IsSepHamSol.hasDerivAt_fst {f g : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (h : IsSepHamSol f g D x y) (t : ℝ) : HasDerivAt x (-g (y t)) t :=
  (h t).2.1

/-- Derivative `y'(t) = 2 * f(x(t))` for `Papers.arxiv_2207_13615.IsSepHamSol`. -/
theorem IsSepHamSol.hasDerivAt_snd {f g : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (h : IsSepHamSol f g D x y) (t : ℝ) : HasDerivAt y (2 * f (x t)) t :=
  (h t).2.2

/-- Differentiability of `x` in `Papers.arxiv_2207_13615.IsSepHamSol`. -/
theorem IsSepHamSol.differentiable_fst {f g : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (h : IsSepHamSol f g D x y) : Differentiable ℝ x :=
  fun t ↦ (h.hasDerivAt_fst t).differentiableAt

/-- Differentiability of `y` in `Papers.arxiv_2207_13615.IsSepHamSol`. -/
theorem IsSepHamSol.differentiable_snd {f g : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (h : IsSepHamSol f g D x y) : Differentiable ℝ y :=
  fun t ↦ (h.hasDerivAt_snd t).differentiableAt

/-- Continuity of `x` in `Papers.arxiv_2207_13615.IsSepHamSol`. -/
theorem IsSepHamSol.continuous_fst {f g : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (h : IsSepHamSol f g D x y) : Continuous x :=
  h.differentiable_fst.continuous

/-- Continuity of `y` in `Papers.arxiv_2207_13615.IsSepHamSol`. -/
theorem IsSepHamSol.continuous_snd {f g : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (h : IsSepHamSol f g D x y) : Continuous y :=
  h.differentiable_snd.continuous

/-- Time-translation invariance of `Papers.arxiv_2207_13615.IsSepHamSol`. -/
theorem IsSepHamSol.shift {f g : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (h : IsSepHamSol f g D x y) (τ : ℝ) :
    IsSepHamSol f g D (fun t ↦ x (t + τ)) (fun t ↦ y (t + τ)) :=
  fun t ↦ ⟨h.mem_domain (t + τ),
    by simpa only [Function.comp_def, mul_one] using
      (h.hasDerivAt_fst (t + τ)).comp t ((hasDerivAt_id' t).add_const τ),
    by simpa only [Function.comp_def, mul_one] using
      (h.hasDerivAt_snd (t + τ)).comp t ((hasDerivAt_id' t).add_const τ)⟩

/-! ### 3. General Shifted `(f, g, c)` Hamiltonian ODE Systems -/

/-- A global solution `(x, y)` to `x'(t) = -g(y(t))`, `y'(t) = f(x(t)) - f(c - x(t))` with
`x(t), c - x(t) ∈ D`. -/
@[expose] def IsGenSepHamSol (f g : ℝ → ℝ) (D : Set ℝ) (c : ℝ) (x y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, x t ∈ D ∧ c - x t ∈ D ∧ HasDerivAt x (-g (y t)) t ∧
    HasDerivAt y (f (x t) - f (c - x t)) t

/-- Explicit defining formula for `Papers.arxiv_2207_13615.IsGenSepHamSol`. -/
theorem isGenSepHamSol_def (f g : ℝ → ℝ) (D : Set ℝ) (c : ℝ) (x y : ℝ → ℝ) :
    IsGenSepHamSol f g D c x y =
      (∀ t : ℝ, x t ∈ D ∧ c - x t ∈ D ∧ HasDerivAt x (-g (y t)) t ∧
        HasDerivAt y (f (x t) - f (c - x t)) t) :=
  rfl

/-- Characterization of `Papers.arxiv_2207_13615.IsGenSepHamSol`. -/
@[simp, grind =]
theorem isGenSepHamSol_iff (f g : ℝ → ℝ) (D : Set ℝ) (c : ℝ) (x y : ℝ → ℝ) :
    IsGenSepHamSol f g D c x y ↔
      ∀ t : ℝ, x t ∈ D ∧ c - x t ∈ D ∧ HasDerivAt x (-g (y t)) t ∧
        HasDerivAt y (f (x t) - f (c - x t)) t :=
  Iff.rfl

/-- For `g = id`, `Papers.arxiv_2207_13615.IsGenSepHamSol` reduces to
`Papers.arxiv_2207_13615.IsGeneralHamSol`. -/
theorem isGenSepHamSol_id_iff (f : ℝ → ℝ) (D : Set ℝ) (c : ℝ) (x y : ℝ → ℝ) :
    IsGenSepHamSol f id D c x y ↔ IsGeneralHamSol f D c x y :=
  Iff.rfl

/-- Domain membership `x t ∈ D` for `Papers.arxiv_2207_13615.IsGenSepHamSol`. -/
theorem IsGenSepHamSol.mem_domain {f g : ℝ → ℝ} {D : Set ℝ} {c : ℝ} {x y : ℝ → ℝ}
    (h : IsGenSepHamSol f g D c x y) (t : ℝ) : x t ∈ D :=
  (h t).1

/-- Reflected domain membership `c - x t ∈ D` for
`Papers.arxiv_2207_13615.IsGenSepHamSol`. -/
theorem IsGenSepHamSol.sub_mem_domain {f g : ℝ → ℝ} {D : Set ℝ} {c : ℝ} {x y : ℝ → ℝ}
    (h : IsGenSepHamSol f g D c x y) (t : ℝ) : c - x t ∈ D :=
  (h t).2.1

/-- Derivative `x'(t) = -g(y(t))` for `Papers.arxiv_2207_13615.IsGenSepHamSol`. -/
theorem IsGenSepHamSol.hasDerivAt_fst {f g : ℝ → ℝ} {D : Set ℝ} {c : ℝ} {x y : ℝ → ℝ}
    (h : IsGenSepHamSol f g D c x y) (t : ℝ) : HasDerivAt x (-g (y t)) t :=
  (h t).2.2.1

/-- Derivative `y'(t) = f(x(t)) - f(c - x(t))` for `Papers.arxiv_2207_13615.IsGenSepHamSol`. -/
theorem IsGenSepHamSol.hasDerivAt_snd {f g : ℝ → ℝ} {D : Set ℝ} {c : ℝ} {x y : ℝ → ℝ}
    (h : IsGenSepHamSol f g D c x y) (t : ℝ) : HasDerivAt y (f (x t) - f (c - x t)) t :=
  (h t).2.2.2

/-- Differentiability of `x` in `Papers.arxiv_2207_13615.IsGenSepHamSol`. -/
theorem IsGenSepHamSol.differentiable_fst {f g : ℝ → ℝ} {D : Set ℝ} {c : ℝ} {x y : ℝ → ℝ}
    (h : IsGenSepHamSol f g D c x y) : Differentiable ℝ x :=
  fun t ↦ (h.hasDerivAt_fst t).differentiableAt

/-- Differentiability of `y` in `Papers.arxiv_2207_13615.IsGenSepHamSol`. -/
theorem IsGenSepHamSol.differentiable_snd {f g : ℝ → ℝ} {D : Set ℝ} {c : ℝ} {x y : ℝ → ℝ}
    (h : IsGenSepHamSol f g D c x y) : Differentiable ℝ y :=
  fun t ↦ (h.hasDerivAt_snd t).differentiableAt

/-- Continuity of `x` in `Papers.arxiv_2207_13615.IsGenSepHamSol`. -/
theorem IsGenSepHamSol.continuous_fst {f g : ℝ → ℝ} {D : Set ℝ} {c : ℝ} {x y : ℝ → ℝ}
    (h : IsGenSepHamSol f g D c x y) : Continuous x :=
  h.differentiable_fst.continuous

/-- Continuity of `y` in `Papers.arxiv_2207_13615.IsGenSepHamSol`. -/
theorem IsGenSepHamSol.continuous_snd {f g : ℝ → ℝ} {D : Set ℝ} {c : ℝ} {x y : ℝ → ℝ}
    (h : IsGenSepHamSol f g D c x y) : Continuous y :=
  h.differentiable_snd.continuous

/-- Time-translation invariance of `Papers.arxiv_2207_13615.IsGenSepHamSol`. -/
theorem IsGenSepHamSol.shift {f g : ℝ → ℝ} {D : Set ℝ} {c : ℝ} {x y : ℝ → ℝ}
    (h : IsGenSepHamSol f g D c x y) (τ : ℝ) :
    IsGenSepHamSol f g D c (fun t ↦ x (t + τ)) (fun t ↦ y (t + τ)) :=
  fun t ↦ ⟨h.mem_domain (t + τ), h.sub_mem_domain (t + τ),
    by simpa only [Function.comp_def, mul_one] using
      (h.hasDerivAt_fst (t + τ)).comp t ((hasDerivAt_id' t).add_const τ),
    by simpa only [Function.comp_def, mul_one] using
      (h.hasDerivAt_snd (t + τ)).comp t ((hasDerivAt_id' t).add_const τ)⟩

/-! ### 4. General `(f, g)` Special Symmetric Periodic Solutions -/

/-- A Special Symmetric Periodic Solution (SSPS) of the general distributed DDE
`x'(t) = -g(∫_{0}^{1} f(x(t - s)) ds)` on `D`: a global solution with minimal positive period `2`
satisfying `x(t) + x(t - 1) = 0` for all `t ∈ ℝ`. -/
@[expose] def IsDDESSPS (f g : ℝ → ℝ) (D : Set ℝ) (x : ℝ → ℝ) : Prop :=
  IsDDESol f g D x ∧ IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} 2 ∧
    ∀ t : ℝ, x t + x (t - 1) = 0

/-- Explicit defining formula for `Papers.arxiv_2207_13615.IsDDESSPS`. -/
theorem isDDESSPS_def (f g : ℝ → ℝ) (D : Set ℝ) (x : ℝ → ℝ) :
    IsDDESSPS f g D x =
      (IsDDESol f g D x ∧ IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} 2 ∧
        ∀ t : ℝ, x t + x (t - 1) = 0) :=
  rfl

/-- Characterization of `Papers.arxiv_2207_13615.IsDDESSPS`. -/
@[simp, grind =]
theorem isDDESSPS_iff (f g : ℝ → ℝ) (D : Set ℝ) (x : ℝ → ℝ) :
    IsDDESSPS f g D x ↔
      IsDDESol f g D x ∧ IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} 2 ∧
        ∀ t : ℝ, x t + x (t - 1) = 0 :=
  Iff.rfl

/-- For `g = id`, `Papers.arxiv_2207_13615.IsDDESSPS` reduces to
`Papers.arxiv_2207_13615.IsSSPS`. -/
theorem isDDESSPS_id_iff (f : ℝ → ℝ) (D : Set ℝ) (x : ℝ → ℝ) :
    IsDDESSPS f id D x ↔ IsSSPS f D x :=
  Iff.rfl

/-- Extracting `Papers.arxiv_2207_13615.IsDDESol` from `Papers.arxiv_2207_13615.IsDDESSPS`. -/
theorem IsDDESSPS.isDDESol {f g : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ} (hx : IsDDESSPS f g D x) :
    IsDDESol f g D x :=
  hx.1

/-- Minimal positive period `2` of `Papers.arxiv_2207_13615.IsDDESSPS`. -/
theorem IsDDESSPS.isLeast_periodic {f g : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsDDESSPS f g D x) : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} 2 :=
  hx.2.1

/-- `2`-periodicity of `Papers.arxiv_2207_13615.IsDDESSPS`. -/
theorem IsDDESSPS.periodic_two {f g : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsDDESSPS f g D x) : Function.Periodic x 2 :=
  hx.isLeast_periodic.1.2

/-- `1`-antiperiodicity of `Papers.arxiv_2207_13615.IsDDESSPS`. -/
theorem IsDDESSPS.antiperiod_one {f g : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsDDESSPS f g D x) : Function.Antiperiodic x 1 :=
  antiperiodic_one_of_add_shift_eq_zero hx.2.2

/-- Half-period antisymmetry `x(t) + x(t - 1) = 0` of `Papers.arxiv_2207_13615.IsDDESSPS`. -/
theorem IsDDESSPS.add_sub_one_eq_zero {f g : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsDDESSPS f g D x) (t : ℝ) : x t + x (t - 1) = 0 :=
  hx.2.2 t

/-- Half-period reflection `x(t - 1) = -x(t)` of `Papers.arxiv_2207_13615.IsDDESSPS`. -/
theorem IsDDESSPS.sub_one_eq_neg {f g : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsDDESSPS f g D x) (t : ℝ) : x (t - 1) = -x t := by
  linarith [hx.add_sub_one_eq_zero t]

/-- Domain membership `x t ∈ D` for `Papers.arxiv_2207_13615.IsDDESSPS`. -/
theorem IsDDESSPS.mem_domain {f g : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsDDESSPS f g D x) (t : ℝ) : x t ∈ D :=
  hx.isDDESol.mem_domain t

/-- Global continuity of `Papers.arxiv_2207_13615.IsDDESSPS`. -/
theorem IsDDESSPS.continuous {f g : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsDDESSPS f g D x) : Continuous x :=
  hx.isDDESol.continuous

/-- Time-translation invariance of `Papers.arxiv_2207_13615.IsDDESSPS`. -/
theorem IsDDESSPS.shift {f g : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsDDESSPS f g D x) (τ : ℝ) : IsDDESSPS f g D (fun t ↦ x (t + τ)) := by
  refine ⟨hx.isDDESol.shift τ, isLeast_periodic_shift hx.isLeast_periodic τ, fun t ↦ ?_⟩
  simpa only [add_sub_right_comm] using hx.add_sub_one_eq_zero (t + τ)

/-- The constant zero function is never an `IsDDESSPS`. -/
theorem not_isDDESSPS_zero (f g : ℝ → ℝ) (D : Set ℝ) : ¬ IsDDESSPS f g D (fun _ ↦ 0) :=
  fun h ↦ not_isLeast_periodic_const 0 2 zero_lt_two h.isLeast_periodic

/-- The constant zero function solves `IsDDESol` whenever `0 ∈ D`, `f 0 = 0`, and `g 0 = 0`. -/
theorem isDDESol_zero_of_map_zero {f g : ℝ → ℝ} {D : Set ℝ}
    (hD : (0 : ℝ) ∈ D) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    IsDDESol f g D (fun _ : ℝ ↦ (0 : ℝ)) := by
  intro t
  refine ⟨hD, ?_⟩
  have hInt : (-g (∫ _s in (0 : ℝ)..1, f 0)) = 0 := by
    simp only [hf0, intervalIntegral.integral_zero, hg0, neg_zero]
  simpa only [hInt] using hasDerivAt_const t (0 : ℝ)

/-! ### 5. Non-Trivial Harmonic Witnesses -/

/-- Explicit non-trivial linear distributed DDE witness: `x(t) = cos(π t)` solves `IsDDESol` for
`f(u) = (π² / 2) u` and `g = id` on `ℝ`. -/
theorem isDDESol_cos_pi_witness :
    IsDDESol (fun u ↦ (Real.pi ^ 2 / 2) * u) id Set.univ (fun t ↦ Real.cos (Real.pi * t)) := by
  intro t
  refine ⟨Set.mem_univ _, ?_⟩
  have hderiv : HasDerivAt (fun t ↦ Real.cos (Real.pi * t))
      (-Real.pi * Real.sin (Real.pi * t)) t := by
    have hlin : HasDerivAt (fun u : ℝ ↦ Real.pi * u) Real.pi t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul Real.pi
    simpa only [Function.comp_def] using
      ((Real.hasDerivAt_cos (Real.pi * t)).comp t hlin).congr_deriv (by ring)
  have hInt : (∫ s in (0 : ℝ)..1, (Real.pi ^ 2 / 2) * Real.cos (Real.pi * (t - s))) =
      Real.pi * Real.sin (Real.pi * t) := by
    have hcont : Continuous (fun s : ℝ ↦ Real.cos (Real.pi * (t - s))) :=
      Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have hint : IntervalIntegrable (fun s : ℝ ↦ Real.cos (Real.pi * (t - s)))
        MeasureTheory.volume 0 1 :=
      hcont.intervalIntegrable 0 1
    have hanti : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ -(1 / Real.pi) * Real.sin (Real.pi * (t - u)))
          (Real.cos (Real.pi * (t - s))) s := by
      intro s _
      have hlin : HasDerivAt (fun u : ℝ ↦ Real.pi * (t - u)) (-Real.pi) s :=
        (((hasDerivAt_id' s).const_sub t).const_mul Real.pi).congr_deriv (by ring)
      have hsin :=
        ((Real.hasDerivAt_sin (Real.pi * (t - s))).comp s hlin).const_mul (-(1 / Real.pi))
      simpa only [Function.comp_def] using
        hsin.congr_deriv (by field_simp [Real.pi_ne_zero])
    have hbase := intervalIntegral.integral_eq_sub_of_hasDerivAt hanti hint
    have hsub1 : Real.pi * (t - 1) = Real.pi * t - Real.pi := by ring
    rw [intervalIntegral.integral_const_mul, hbase, sub_zero, hsub1, Real.sin_sub_pi]
    field_simp [Real.pi_ne_zero]
    ring
  refine hderiv.congr_deriv ?_
  rw [id_eq, hInt]
  ring

/-- Explicit non-trivial SSPS witness: `x(t) = cos(π t)` is an `IsDDESSPS` for
`f(u) = (π² / 2) u` and `g = id` on `ℝ`. -/
theorem isDDESSPS_cos_pi_witness :
    IsDDESSPS (fun u ↦ (Real.pi ^ 2 / 2) * u) id Set.univ (fun t ↦ Real.cos (Real.pi * t)) := by
  refine ⟨isDDESol_cos_pi_witness, ⟨⟨zero_lt_two, fun t ↦ ?_⟩, fun p ⟨hp, hper⟩ ↦ ?_⟩, fun t ↦ ?_⟩
  · dsimp only
    have harg : Real.pi * (t + 2) = Real.pi * t + 2 * Real.pi := by ring
    rw [harg, Real.cos_add_two_pi]
  · have hcos1 : Real.cos (Real.pi * p) = 1 := by
      simpa only [zero_add, mul_zero, Real.cos_zero] using hper 0
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hcos1
    have hp_eq : p = 2 * (k : ℝ) := by
      have hk' : Real.pi * p = Real.pi * (2 * (k : ℝ)) := by linarith
      exact mul_left_cancel₀ Real.pi_ne_zero hk'
    have hk_pos : (0 : ℤ) < k := Int.cast_pos.mp (show (0 : ℝ) < k by linarith)
    have hk_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ k)
    linarith
  · dsimp only
    have harg : Real.pi * (t - 1) = Real.pi * t - Real.pi := by ring
    rw [harg, Real.cos_sub_pi]
    ring

/-- Explicit non-trivial witness for `Papers.arxiv_2207_13615.IsSepHamSol`:
`(cos(√2 t), √2 sin(√2 t))` solves the linear separable Hamiltonian system (`f = id`, `g = id`). -/
theorem isSepHamSol_linear_witness :
    IsSepHamSol id id Set.univ (fun t ↦ Real.cos (Real.sqrt 2 * t))
      (fun t ↦ Real.sqrt 2 * Real.sin (Real.sqrt 2 * t)) :=
  (isSepHamSol_id_iff id Set.univ _ _).mpr isHamSol_linear_witness

/-- Explicit non-trivial witness for `Papers.arxiv_2207_13615.IsGenSepHamSol` with nonzero shift
`c = 2`: `(1 + cos(√2 t), √2 sin(√2 t))` solves `x' = -y`, `y' = x - (2 - x)`. -/
theorem isGenSepHamSol_linear_witness :
    IsGenSepHamSol id id Set.univ 2 (fun t ↦ 1 + Real.cos (Real.sqrt 2 * t))
      (fun t ↦ Real.sqrt 2 * Real.sin (Real.sqrt 2 * t)) := by
  intro t
  refine ⟨Set.mem_univ _, Set.mem_univ _, ?_, ?_⟩
  · have hlin : HasDerivAt (fun u : ℝ ↦ Real.sqrt 2 * u) (Real.sqrt 2) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (Real.sqrt 2)
    have hcos := ((Real.hasDerivAt_cos (Real.sqrt 2 * t)).comp t hlin).const_add 1
    simpa only [Function.comp_def, id_eq] using hcos.congr_deriv (by ring)
  · have hlin : HasDerivAt (fun u : ℝ ↦ Real.sqrt 2 * u) (Real.sqrt 2) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (Real.sqrt 2)
    have hsin := ((Real.hasDerivAt_sin (Real.sqrt 2 * t)).comp t hlin).const_mul (Real.sqrt 2)
    have hsq : Real.sqrt 2 * (Real.cos (Real.sqrt 2 * t) * Real.sqrt 2) =
        id (1 + Real.cos (Real.sqrt 2 * t)) - id (2 - (1 + Real.cos (Real.sqrt 2 * t))) := by
      have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      simp only [id_eq]
      calc
        Real.sqrt 2 * (Real.cos (Real.sqrt 2 * t) * Real.sqrt 2)
            = (Real.sqrt 2 * Real.sqrt 2) * Real.cos (Real.sqrt 2 * t) := by ring
        _ = 2 * Real.cos (Real.sqrt 2 * t) := by rw [hs]
        _ = 1 + Real.cos (Real.sqrt 2 * t) - (2 - (1 + Real.cos (Real.sqrt 2 * t))) := by ring
    simpa only [Function.comp_def, hsq] using hsin

end Papers.arxiv_2207_13615

end
