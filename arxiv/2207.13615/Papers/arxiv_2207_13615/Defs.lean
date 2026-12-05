module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yukihiko Nakata, "Period two solution for a class of distributed delay differential equations",
arXiv:2207.13615v3 (2025-02-26), https://arxiv.org/abs/2207.13615v3. Original paper copyright
(c) 2022
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Core Definitions for Distributed Delay Differential Equations and Period-2 Solutions

Foundational definitions, projection APIs, minimal-period lemmas, regularity lemmas, and
non-vacuity / negative witnesses for the distributed delay differential equation (DDE)
`x'(t) = -∫_{0}^{1} f(x(t - s)) ds`, its parametric rescaling, the equivalent delay-averaged
formulation, the associated Hamiltonian ODE systems, Special Symmetric Periodic Solutions (SSPS),
and the odd sign condition `(H)`.

## Main declarations

* Distributed DDE solutions: `Papers.arxiv_2207_13615.IsSol`,
  `Papers.arxiv_2207_13615.isSol_def`, `Papers.arxiv_2207_13615.isSol_iff`,
  `Papers.arxiv_2207_13615.IsSol.mem_domain`, `Papers.arxiv_2207_13615.IsSol.hasDerivAt`,
  `Papers.arxiv_2207_13615.IsSol.deriv_eq`, `Papers.arxiv_2207_13615.IsSol.differentiable`,
  `Papers.arxiv_2207_13615.IsSol.continuous`, `Papers.arxiv_2207_13615.IsSol.shift`,
  `Papers.arxiv_2207_13615.IsSol.congr_fun`, `Papers.arxiv_2207_13615.IsSol.congr_rhs`.
* Parametric distributed DDE solutions: `Papers.arxiv_2207_13615.IsParamSol`,
  `Papers.arxiv_2207_13615.isParamSol_def`, `Papers.arxiv_2207_13615.isParamSol_iff`,
  `Papers.arxiv_2207_13615.isParamSol_one_iff`,
  `Papers.arxiv_2207_13615.IsParamSol.mem_domain`,
  `Papers.arxiv_2207_13615.IsParamSol.hasDerivAt`,
  `Papers.arxiv_2207_13615.IsParamSol.differentiable`,
  `Papers.arxiv_2207_13615.IsParamSol.continuous`, `Papers.arxiv_2207_13615.IsParamSol.shift`.
* Delay-averaged ODE formulations: `Papers.arxiv_2207_13615.IsDelayAvgSol`,
  `Papers.arxiv_2207_13615.isDelayAvgSol_def`, `Papers.arxiv_2207_13615.isDelayAvgSol_iff`,
  `Papers.arxiv_2207_13615.IsDelayAvgSol.mem_domain`,
  `Papers.arxiv_2207_13615.IsDelayAvgSol.hasDerivAt`,
  `Papers.arxiv_2207_13615.IsDelayAvgSol.differentiable`,
  `Papers.arxiv_2207_13615.IsDelayAvgSol.continuous`,
  `Papers.arxiv_2207_13615.IsDelayAvgSol.shift`, `Papers.arxiv_2207_13615.IsDelayAvgSol.on`,
  `Papers.arxiv_2207_13615.IsDelayAvgSolOn`, `Papers.arxiv_2207_13615.isDelayAvgSolOn_def`,
  `Papers.arxiv_2207_13615.isDelayAvgSolOn_iff`,
  `Papers.arxiv_2207_13615.IsDelayAvgSolOn.mem_domain`,
  `Papers.arxiv_2207_13615.IsDelayAvgSolOn.hasDerivAt`,
  `Papers.arxiv_2207_13615.IsDelayAvgSolOn.mono`,
  `Papers.arxiv_2207_13615.IsDelayAvgSolOn.continuousOn`.
* Planar Hamiltonian ODE systems: `Papers.arxiv_2207_13615.IsHamSol`,
  `Papers.arxiv_2207_13615.isHamSol_def`, `Papers.arxiv_2207_13615.isHamSol_iff`,
  `Papers.arxiv_2207_13615.IsHamSol.mem_domain`,
  `Papers.arxiv_2207_13615.IsHamSol.hasDerivAt_fst`,
  `Papers.arxiv_2207_13615.IsHamSol.hasDerivAt_snd`,
  `Papers.arxiv_2207_13615.IsHamSol.differentiable_fst`,
  `Papers.arxiv_2207_13615.IsHamSol.differentiable_snd`,
  `Papers.arxiv_2207_13615.IsHamSol.continuous_fst`,
  `Papers.arxiv_2207_13615.IsHamSol.continuous_snd`,
  `Papers.arxiv_2207_13615.IsHamSol.shift`, `Papers.arxiv_2207_13615.IsGeneralHamSol`,
  `Papers.arxiv_2207_13615.isGeneralHamSol_def`,
  `Papers.arxiv_2207_13615.isGeneralHamSol_iff`,
  `Papers.arxiv_2207_13615.IsGeneralHamSol.mem_domain`,
  `Papers.arxiv_2207_13615.IsGeneralHamSol.sub_mem_domain`,
  `Papers.arxiv_2207_13615.IsGeneralHamSol.hasDerivAt_fst`,
  `Papers.arxiv_2207_13615.IsGeneralHamSol.hasDerivAt_snd`,
  `Papers.arxiv_2207_13615.IsGeneralHamSol.differentiable_fst`,
  `Papers.arxiv_2207_13615.IsGeneralHamSol.differentiable_snd`,
  `Papers.arxiv_2207_13615.IsGeneralHamSol.continuous_fst`,
  `Papers.arxiv_2207_13615.IsGeneralHamSol.continuous_snd`,
  `Papers.arxiv_2207_13615.IsGeneralHamSol.shift`.
* Minimal-period helpers: `Papers.arxiv_2207_13615.isLeast_periodic_pos`,
  `Papers.arxiv_2207_13615.isLeast_periodic_periodic`,
  `Papers.arxiv_2207_13615.isLeast_periodic_le`,
  `Papers.arxiv_2207_13615.periodic_shift_iff`,
  `Papers.arxiv_2207_13615.isLeast_periodic_shift_iff`,
  `Papers.arxiv_2207_13615.isLeast_periodic_shift`,
  `Papers.arxiv_2207_13615.periodic_comp_mul_iff`,
  `Papers.arxiv_2207_13615.isLeast_periodic_comp_mul_iff`,
  `Papers.arxiv_2207_13615.isLeast_periodic_comp_mul`,
  `Papers.arxiv_2207_13615.isLeast_periodic_pair_iff_fst_of_hasDerivAt`,
  `Papers.arxiv_2207_13615.isLeast_periodic_pair_iff_fst_of_isHamSol`,
  `Papers.arxiv_2207_13615.isLeast_periodic_pair_iff_fst_of_isSol`,
  `Papers.arxiv_2207_13615.isLeast_periodic_pair_iff_fst_of_neg_deriv`,
  `Papers.arxiv_2207_13615.periodic_iff_forall_sub_eq`,
  `Papers.arxiv_2207_13615.periodic_two_of_add_shift_eq_const`,
  `Papers.arxiv_2207_13615.antiperiodic_one_of_add_shift_eq_zero`,
  `Papers.arxiv_2207_13615.not_isLeast_periodic_const`.
* Special Symmetric Periodic Solutions (SSPS) and odd sign condition `(H)`:
  `Papers.arxiv_2207_13615.IsSSPS`, `Papers.arxiv_2207_13615.isSSPS_def`,
  `Papers.arxiv_2207_13615.isSSPS_iff`, `Papers.arxiv_2207_13615.isSSPS_iff_sub_two`,
  `Papers.arxiv_2207_13615.IsSSPS.isSol`,
  `Papers.arxiv_2207_13615.IsSSPS.isLeast_periodic`,
  `Papers.arxiv_2207_13615.IsSSPS.periodic_two`,
  `Papers.arxiv_2207_13615.IsSSPS.antiperiod_one`,
  `Papers.arxiv_2207_13615.IsSSPS.add_sub_one_eq_zero`,
  `Papers.arxiv_2207_13615.IsSSPS.sub_one_eq_neg`, `Papers.arxiv_2207_13615.IsSSPS.sub_two_eq`,
  `Papers.arxiv_2207_13615.IsSSPS.mem_domain`, `Papers.arxiv_2207_13615.IsSSPS.continuous`,
  `Papers.arxiv_2207_13615.IsSSPS.shift`, `Papers.arxiv_2207_13615.OddSignCond`,
  `Papers.arxiv_2207_13615.oddSignCond_def`, `Papers.arxiv_2207_13615.oddSignCond_iff`,
  `Papers.arxiv_2207_13615.OddSignCond.isOpen`, `Papers.arxiv_2207_13615.OddSignCond.convex`,
  `Papers.arxiv_2207_13615.OddSignCond.zero_mem`, `Papers.arxiv_2207_13615.OddSignCond.neg_mem`,
  `Papers.arxiv_2207_13615.OddSignCond.odd`, `Papers.arxiv_2207_13615.OddSignCond.map_zero`,
  `Papers.arxiv_2207_13615.OddSignCond.mul_pos`,
  `Papers.arxiv_2207_13615.OddSignCond.pos_of_pos`,
  `Papers.arxiv_2207_13615.OddSignCond.neg_of_neg`,
  `Papers.arxiv_2207_13615.OddSignCond.eq_zero_iff`,
  `Papers.arxiv_2207_13615.isGeneralHamSol_zero_iff_isHamSol`.
* Regularity and witnesses: `Papers.arxiv_2207_13615.locallyLipschitzOn_of_lipschitzOnWith`,
  `Papers.arxiv_2207_13615.locallyLipschitzOn_sin_mul`,
  `Papers.arxiv_2207_13615.locallyLipschitzOn_exp_sub_one_mul`,
  `Papers.arxiv_2207_13615.oddSignCond_id`,
  `Papers.arxiv_2207_13615.oddSignCond_sin_mul_Ioo`,
  `Papers.arxiv_2207_13615.not_isSSPS_zero`,
  `Papers.arxiv_2207_13615.isSol_zero_of_map_zero`,
  `Papers.arxiv_2207_13615.isSol_zero_of_oddSignCond`,
  `Papers.arxiv_2207_13615.not_isSol_const_nonzero_of_oddSignCond`,
  `Papers.arxiv_2207_13615.isHamSol_linear_witness`.

## Source correspondence

* `main.tex` (`arXiv:2207.13615v3`, 2025-02-26):
  - Eq. `\label{eq:DDDE}`: `Papers.arxiv_2207_13615.IsSol`.
  - Eq. `\label{eq:Hameq}`:
    `Papers.arxiv_2207_13615.IsHamSol`.
  - Eq. `\label{eq:HP}` / `\label{eq:Ham2}`: `Papers.arxiv_2207_13615.IsGeneralHamSol`.
  - Eq. `\label{eq:req}`: `Papers.arxiv_2207_13615.IsParamSol`.
  - Condition `(H)` / `(f1-3)`, `(g1-3)` (Sections 2–3): `Papers.arxiv_2207_13615.OddSignCond`.
  - Definition 6 / SSPS: `Papers.arxiv_2207_13615.IsSSPS`.
  - Section 5 (`f(x) = r \sin x`, `f(x) = r (e^x - 1)`):
    `Papers.arxiv_2207_13615.locallyLipschitzOn_sin_mul`,
    `Papers.arxiv_2207_13615.locallyLipschitzOn_exp_sub_one_mul`,
    `Papers.arxiv_2207_13615.oddSignCond_sin_mul_Ioo`.
  - Appendix B: `Papers.arxiv_2207_13615.IsDelayAvgSol`,
    `Papers.arxiv_2207_13615.IsDelayAvgSolOn`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_13615

/-! ### 1. Distributed DDE Solutions -/

/-- A global solution `x : ℝ → ℝ` on `D ⊆ ℝ` to the distributed delay differential equation
`x'(t) = -∫_{0}^{1} f(x(t - s)) ds`. -/
def IsSol (f : ℝ → ℝ) (D : Set ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, x t ∈ D ∧ HasDerivAt x (-∫ s in (0 : ℝ)..1, f (x (t - s))) t

/-- Explicit defining formula for `Papers.arxiv_2207_13615.IsSol`. -/
theorem isSol_def (f : ℝ → ℝ) (D : Set ℝ) (x : ℝ → ℝ) :
    IsSol f D x =
      (∀ t : ℝ, x t ∈ D ∧ HasDerivAt x (-∫ s in (0 : ℝ)..1, f (x (t - s))) t) :=
  rfl

/-- Characterization of `Papers.arxiv_2207_13615.IsSol`. -/
@[simp, grind =]
theorem isSol_iff (f : ℝ → ℝ) (D : Set ℝ) (x : ℝ → ℝ) :
    IsSol f D x ↔
      ∀ t : ℝ, x t ∈ D ∧ HasDerivAt x (-∫ s in (0 : ℝ)..1, f (x (t - s))) t :=
  Iff.rfl

/-- Domain membership at time `t` for a distributed DDE solution. -/
theorem IsSol.mem_domain {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsSol f D x) (t : ℝ) : x t ∈ D :=
  (hx t).1

/-- Pointwise derivative relation at time `t` for a distributed DDE solution. -/
theorem IsSol.hasDerivAt {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsSol f D x) (t : ℝ) :
    HasDerivAt x (-∫ s in (0 : ℝ)..1, f (x (t - s))) t :=
  (hx t).2

/-- Pointwise `deriv` equation at time `t` for a distributed DDE solution. -/
theorem IsSol.deriv_eq {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsSol f D x) (t : ℝ) :
    deriv x t = -∫ s in (0 : ℝ)..1, f (x (t - s)) :=
  (hx.hasDerivAt t).deriv

/-- Global differentiability of a distributed DDE solution. -/
theorem IsSol.differentiable {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsSol f D x) : Differentiable ℝ x :=
  fun t ↦ (hx.hasDerivAt t).differentiableAt

/-- Global continuity of a distributed DDE solution. -/
theorem IsSol.continuous {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsSol f D x) : Continuous x :=
  hx.differentiable.continuous

/-- Time-translation invariance of `Papers.arxiv_2207_13615.IsSol`. -/
theorem IsSol.shift {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsSol f D x) (τ : ℝ) : IsSol f D (fun t ↦ x (t + τ)) := by
  intro t
  refine ⟨hx.mem_domain (t + τ), ?_⟩
  simpa only [add_sub_right_comm] using (hx.hasDerivAt (t + τ)).comp_add_const t τ

/-- Pointwise function congruence for `Papers.arxiv_2207_13615.IsSol`. -/
theorem IsSol.congr_fun {f : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (hx : IsSol f D x) (hxy : ∀ t : ℝ, x t = y t) : IsSol f D y := by
  have h : x = y := funext hxy
  subst h
  exact hx

/-- Congruence of `Papers.arxiv_2207_13615.IsSol` under replacing `f` by an agreeing nonlinearity
on `D`. -/
theorem IsSol.congr_rhs {f g : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsSol f D x) (hfg : Set.EqOn f g D) : IsSol g D x := by
  intro t
  refine ⟨hx.mem_domain t, ?_⟩
  have hInt : (∫ s in (0 : ℝ)..1, f (x (t - s))) = ∫ s in (0 : ℝ)..1, g (x (t - s)) :=
    intervalIntegral.integral_congr fun s _ ↦ hfg (hx.mem_domain (t - s))
  simpa only [hInt] using hx.hasDerivAt t

/-! ### 2. Parametric Distributed DDE Solutions -/

/-- A global solution `x : ℝ → ℝ` on `D ⊆ ℝ` to the parametric distributed DDE
`x'(t) = -r * ∫_{0}^{1} f(x(t - s)) ds`. -/
def IsParamSol (r : ℝ) (f : ℝ → ℝ) (D : Set ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, x t ∈ D ∧ HasDerivAt x (-r * ∫ s in (0 : ℝ)..1, f (x (t - s))) t

/-- Explicit defining formula for `Papers.arxiv_2207_13615.IsParamSol`. -/
theorem isParamSol_def (r : ℝ) (f : ℝ → ℝ) (D : Set ℝ) (x : ℝ → ℝ) :
    IsParamSol r f D x =
      (∀ t : ℝ, x t ∈ D ∧ HasDerivAt x (-r * ∫ s in (0 : ℝ)..1, f (x (t - s))) t) :=
  rfl

/-- Characterization of `Papers.arxiv_2207_13615.IsParamSol`. -/
@[simp, grind =]
theorem isParamSol_iff (r : ℝ) (f : ℝ → ℝ) (D : Set ℝ) (x : ℝ → ℝ) :
    IsParamSol r f D x ↔
      ∀ t : ℝ, x t ∈ D ∧ HasDerivAt x (-r * ∫ s in (0 : ℝ)..1, f (x (t - s))) t :=
  Iff.rfl

/-- At parameter `r = 1`, `Papers.arxiv_2207_13615.IsParamSol` coincides with
`Papers.arxiv_2207_13615.IsSol`. -/
theorem isParamSol_one_iff (f : ℝ → ℝ) (D : Set ℝ) (x : ℝ → ℝ) :
    IsParamSol 1 f D x ↔ IsSol f D x := by
  simp only [isParamSol_iff, isSol_iff, neg_one_mul]

/-- Domain membership at time `t` for a parametric distributed DDE solution. -/
theorem IsParamSol.mem_domain {r : ℝ} {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsParamSol r f D x) (t : ℝ) : x t ∈ D :=
  (hx t).1

/-- Pointwise derivative relation at time `t` for a parametric distributed DDE solution. -/
theorem IsParamSol.hasDerivAt {r : ℝ} {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsParamSol r f D x) (t : ℝ) :
    HasDerivAt x (-r * ∫ s in (0 : ℝ)..1, f (x (t - s))) t :=
  (hx t).2

/-- Global differentiability of a parametric distributed DDE solution. -/
theorem IsParamSol.differentiable {r : ℝ} {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsParamSol r f D x) : Differentiable ℝ x :=
  fun t ↦ (hx.hasDerivAt t).differentiableAt

/-- Global continuity of a parametric distributed DDE solution. -/
theorem IsParamSol.continuous {r : ℝ} {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsParamSol r f D x) : Continuous x :=
  hx.differentiable.continuous

/-- Time-translation invariance of `Papers.arxiv_2207_13615.IsParamSol`. -/
theorem IsParamSol.shift {r : ℝ} {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsParamSol r f D x) (τ : ℝ) : IsParamSol r f D (fun t ↦ x (t + τ)) := by
  intro t
  refine ⟨hx.mem_domain (t + τ), ?_⟩
  simpa only [add_sub_right_comm] using (hx.hasDerivAt (t + τ)).comp_add_const t τ

/-! ### 3. Delay-Averaged Formulations -/

/-- A global solution `v : ℝ → ℝ` to the delay-averaged equation
`v'(t) = -f(∫_{0}^{1} v(t - s) ds)` with averages lying in `D`. -/
def IsDelayAvgSol (f : ℝ → ℝ) (D : Set ℝ) (v : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, (∫ s in (0 : ℝ)..1, v (t - s)) ∈ D ∧
    HasDerivAt v (-f (∫ s in (0 : ℝ)..1, v (t - s))) t

/-- Explicit defining formula for `Papers.arxiv_2207_13615.IsDelayAvgSol`. -/
theorem isDelayAvgSol_def (f : ℝ → ℝ) (D : Set ℝ) (v : ℝ → ℝ) :
    IsDelayAvgSol f D v =
      (∀ t : ℝ, (∫ s in (0 : ℝ)..1, v (t - s)) ∈ D ∧
        HasDerivAt v (-f (∫ s in (0 : ℝ)..1, v (t - s))) t) :=
  rfl

/-- Characterization of `Papers.arxiv_2207_13615.IsDelayAvgSol`. -/
@[simp, grind =]
theorem isDelayAvgSol_iff (f : ℝ → ℝ) (D : Set ℝ) (v : ℝ → ℝ) :
    IsDelayAvgSol f D v ↔
      ∀ t : ℝ, (∫ s in (0 : ℝ)..1, v (t - s)) ∈ D ∧
        HasDerivAt v (-f (∫ s in (0 : ℝ)..1, v (t - s))) t :=
  Iff.rfl

/-- Domain membership of the unit delay average at time `t` for
`Papers.arxiv_2207_13615.IsDelayAvgSol`. -/
theorem IsDelayAvgSol.mem_domain {f : ℝ → ℝ} {D : Set ℝ} {v : ℝ → ℝ}
    (hv : IsDelayAvgSol f D v) (t : ℝ) : (∫ s in (0 : ℝ)..1, v (t - s)) ∈ D :=
  (hv t).1

/-- Pointwise derivative relation at time `t` for `Papers.arxiv_2207_13615.IsDelayAvgSol`. -/
theorem IsDelayAvgSol.hasDerivAt {f : ℝ → ℝ} {D : Set ℝ} {v : ℝ → ℝ}
    (hv : IsDelayAvgSol f D v) (t : ℝ) :
    HasDerivAt v (-f (∫ s in (0 : ℝ)..1, v (t - s))) t :=
  (hv t).2

/-- Global differentiability of a solution to `Papers.arxiv_2207_13615.IsDelayAvgSol`. -/
theorem IsDelayAvgSol.differentiable {f : ℝ → ℝ} {D : Set ℝ} {v : ℝ → ℝ}
    (hv : IsDelayAvgSol f D v) : Differentiable ℝ v :=
  fun t ↦ (hv.hasDerivAt t).differentiableAt

/-- Global continuity of a solution to `Papers.arxiv_2207_13615.IsDelayAvgSol`. -/
theorem IsDelayAvgSol.continuous {f : ℝ → ℝ} {D : Set ℝ} {v : ℝ → ℝ}
    (hv : IsDelayAvgSol f D v) : Continuous v :=
  hv.differentiable.continuous

/-- Time-translation invariance of `Papers.arxiv_2207_13615.IsDelayAvgSol`. -/
theorem IsDelayAvgSol.shift {f : ℝ → ℝ} {D : Set ℝ} {v : ℝ → ℝ}
    (hv : IsDelayAvgSol f D v) (τ : ℝ) : IsDelayAvgSol f D (fun t ↦ v (t + τ)) := by
  intro t
  refine ⟨?_, ?_⟩
  · simpa only [add_sub_right_comm] using hv.mem_domain (t + τ)
  · simpa only [add_sub_right_comm] using (hv.hasDerivAt (t + τ)).comp_add_const t τ

/-- A solution `v : ℝ → ℝ` to the delay-averaged equation `v'(t) = -f(∫_{0}^{1} v(t - s) ds)`
for all `t ≥ a`, with averages lying in `D`. -/
def IsDelayAvgSolOn (f : ℝ → ℝ) (D : Set ℝ) (a : ℝ) (v : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, a ≤ t → (∫ s in (0 : ℝ)..1, v (t - s)) ∈ D ∧
    HasDerivAt v (-f (∫ s in (0 : ℝ)..1, v (t - s))) t

/-- Explicit defining formula for `Papers.arxiv_2207_13615.IsDelayAvgSolOn`. -/
theorem isDelayAvgSolOn_def (f : ℝ → ℝ) (D : Set ℝ) (a : ℝ) (v : ℝ → ℝ) :
    IsDelayAvgSolOn f D a v =
      (∀ t : ℝ, a ≤ t → (∫ s in (0 : ℝ)..1, v (t - s)) ∈ D ∧
        HasDerivAt v (-f (∫ s in (0 : ℝ)..1, v (t - s))) t) :=
  rfl

/-- Characterization of `Papers.arxiv_2207_13615.IsDelayAvgSolOn`. -/
@[simp, grind =]
theorem isDelayAvgSolOn_iff (f : ℝ → ℝ) (D : Set ℝ) (a : ℝ) (v : ℝ → ℝ) :
    IsDelayAvgSolOn f D a v ↔
      ∀ t : ℝ, a ≤ t → (∫ s in (0 : ℝ)..1, v (t - s)) ∈ D ∧
        HasDerivAt v (-f (∫ s in (0 : ℝ)..1, v (t - s))) t :=
  Iff.rfl

/-- Restriction of a global `Papers.arxiv_2207_13615.IsDelayAvgSol` to `[a, ∞)`. -/
theorem IsDelayAvgSol.on {f : ℝ → ℝ} {D : Set ℝ} {v : ℝ → ℝ}
    (hv : IsDelayAvgSol f D v) (a : ℝ) : IsDelayAvgSolOn f D a v :=
  fun t _ ↦ hv t

/-- Domain membership of the unit delay average for `t ≥ a`. -/
theorem IsDelayAvgSolOn.mem_domain {f : ℝ → ℝ} {D : Set ℝ} {a : ℝ} {v : ℝ → ℝ}
    (hv : IsDelayAvgSolOn f D a v) {t : ℝ} (ht : a ≤ t) :
    (∫ s in (0 : ℝ)..1, v (t - s)) ∈ D :=
  (hv t ht).1

/-- Pointwise derivative relation for `t ≥ a` in `Papers.arxiv_2207_13615.IsDelayAvgSolOn`. -/
theorem IsDelayAvgSolOn.hasDerivAt {f : ℝ → ℝ} {D : Set ℝ} {a : ℝ} {v : ℝ → ℝ}
    (hv : IsDelayAvgSolOn f D a v) {t : ℝ} (ht : a ≤ t) :
    HasDerivAt v (-f (∫ s in (0 : ℝ)..1, v (t - s))) t :=
  (hv t ht).2

/-- Monotonicity of `Papers.arxiv_2207_13615.IsDelayAvgSolOn` with respect to the starting
time `a`. -/
theorem IsDelayAvgSolOn.mono {f : ℝ → ℝ} {D : Set ℝ} {a b : ℝ} {v : ℝ → ℝ}
    (hv : IsDelayAvgSolOn f D a v) (hab : a ≤ b) : IsDelayAvgSolOn f D b v :=
  fun t ht ↦ hv t (hab.trans ht)

/-- Continuity on `[a, ∞)` of a solution to `Papers.arxiv_2207_13615.IsDelayAvgSolOn`. -/
theorem IsDelayAvgSolOn.continuousOn {f : ℝ → ℝ} {D : Set ℝ} {a : ℝ} {v : ℝ → ℝ}
    (hv : IsDelayAvgSolOn f D a v) : ContinuousOn v (Set.Ici a) :=
  fun _ ht ↦ (hv.hasDerivAt ht).continuousAt.continuousWithinAt

/-! ### 4. Planar Hamiltonian ODE Systems -/

/-- A global solution `(x, y)` on `D × ℝ` to the planar Hamiltonian ODE system
`x'(t) = -y(t)`, `y'(t) = 2 * f(x(t))`. -/
def IsHamSol (f : ℝ → ℝ) (D : Set ℝ) (x y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, x t ∈ D ∧ HasDerivAt x (-y t) t ∧ HasDerivAt y (2 * f (x t)) t

/-- Explicit defining formula for `Papers.arxiv_2207_13615.IsHamSol`. -/
theorem isHamSol_def (f : ℝ → ℝ) (D : Set ℝ) (x y : ℝ → ℝ) :
    IsHamSol f D x y =
      (∀ t : ℝ, x t ∈ D ∧ HasDerivAt x (-y t) t ∧ HasDerivAt y (2 * f (x t)) t) :=
  rfl

/-- Characterization of `Papers.arxiv_2207_13615.IsHamSol`. -/
@[simp, grind =]
theorem isHamSol_iff (f : ℝ → ℝ) (D : Set ℝ) (x y : ℝ → ℝ) :
    IsHamSol f D x y ↔
      ∀ t : ℝ, x t ∈ D ∧ HasDerivAt x (-y t) t ∧ HasDerivAt y (2 * f (x t)) t :=
  Iff.rfl

/-- Domain membership `x t ∈ D` for a Hamiltonian system solution. -/
theorem IsHamSol.mem_domain {f : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (h : IsHamSol f D x y) (t : ℝ) : x t ∈ D :=
  (h t).1

/-- Derivative of the first component `x'(t) = -y(t)` for `Papers.arxiv_2207_13615.IsHamSol`. -/
theorem IsHamSol.hasDerivAt_fst {f : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (h : IsHamSol f D x y) (t : ℝ) : HasDerivAt x (-y t) t :=
  (h t).2.1

/-- Derivative of the second component `y'(t) = 2 * f(x(t))` for
`Papers.arxiv_2207_13615.IsHamSol`. -/
theorem IsHamSol.hasDerivAt_snd {f : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (h : IsHamSol f D x y) (t : ℝ) : HasDerivAt y (2 * f (x t)) t :=
  (h t).2.2

/-- Differentiability of the first component of a `Papers.arxiv_2207_13615.IsHamSol`. -/
theorem IsHamSol.differentiable_fst {f : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (h : IsHamSol f D x y) : Differentiable ℝ x :=
  fun t ↦ (h.hasDerivAt_fst t).differentiableAt

/-- Differentiability of the second component of a `Papers.arxiv_2207_13615.IsHamSol`. -/
theorem IsHamSol.differentiable_snd {f : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (h : IsHamSol f D x y) : Differentiable ℝ y :=
  fun t ↦ (h.hasDerivAt_snd t).differentiableAt

/-- Continuity of the first component of a `Papers.arxiv_2207_13615.IsHamSol`. -/
theorem IsHamSol.continuous_fst {f : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (h : IsHamSol f D x y) : Continuous x :=
  h.differentiable_fst.continuous

/-- Continuity of the second component of a `Papers.arxiv_2207_13615.IsHamSol`. -/
theorem IsHamSol.continuous_snd {f : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (h : IsHamSol f D x y) : Continuous y :=
  h.differentiable_snd.continuous

/-- Time-translation invariance of `Papers.arxiv_2207_13615.IsHamSol`. -/
theorem IsHamSol.shift {f : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (h : IsHamSol f D x y) (τ : ℝ) :
    IsHamSol f D (fun t ↦ x (t + τ)) (fun t ↦ y (t + τ)) :=
  fun t ↦ ⟨h.mem_domain (t + τ), (h.hasDerivAt_fst (t + τ)).comp_add_const t τ,
    (h.hasDerivAt_snd (t + τ)).comp_add_const t τ⟩

/-! ### 5. General Hamiltonian ODE Systems with Constant Sum Parameter -/

/-- A global solution `(x, y)` to the shifted planar Hamiltonian ODE system
`x'(t) = -y(t)`, `y'(t) = f(x(t)) - f(c - x(t))` with `x(t), c - x(t) ∈ D`. -/
def IsGeneralHamSol (f : ℝ → ℝ) (D : Set ℝ) (c : ℝ) (x y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, x t ∈ D ∧ c - x t ∈ D ∧ HasDerivAt x (-y t) t ∧
    HasDerivAt y (f (x t) - f (c - x t)) t

/-- Explicit defining formula for `Papers.arxiv_2207_13615.IsGeneralHamSol`. -/
theorem isGeneralHamSol_def (f : ℝ → ℝ) (D : Set ℝ) (c : ℝ) (x y : ℝ → ℝ) :
    IsGeneralHamSol f D c x y =
      (∀ t : ℝ, x t ∈ D ∧ c - x t ∈ D ∧ HasDerivAt x (-y t) t ∧
        HasDerivAt y (f (x t) - f (c - x t)) t) :=
  rfl

/-- Characterization of `Papers.arxiv_2207_13615.IsGeneralHamSol`. -/
@[simp, grind =]
theorem isGeneralHamSol_iff (f : ℝ → ℝ) (D : Set ℝ) (c : ℝ) (x y : ℝ → ℝ) :
    IsGeneralHamSol f D c x y ↔
      ∀ t : ℝ, x t ∈ D ∧ c - x t ∈ D ∧ HasDerivAt x (-y t) t ∧
        HasDerivAt y (f (x t) - f (c - x t)) t :=
  Iff.rfl

/-- Domain membership `x t ∈ D` for a `Papers.arxiv_2207_13615.IsGeneralHamSol`. -/
theorem IsGeneralHamSol.mem_domain {f : ℝ → ℝ} {D : Set ℝ} {c : ℝ} {x y : ℝ → ℝ}
    (h : IsGeneralHamSol f D c x y) (t : ℝ) : x t ∈ D :=
  (h t).1

/-- Reflected domain membership `c - x t ∈ D` for a `Papers.arxiv_2207_13615.IsGeneralHamSol`. -/
theorem IsGeneralHamSol.sub_mem_domain {f : ℝ → ℝ} {D : Set ℝ} {c : ℝ} {x y : ℝ → ℝ}
    (h : IsGeneralHamSol f D c x y) (t : ℝ) : c - x t ∈ D :=
  (h t).2.1

/-- Derivative of the first component `x'(t) = -y(t)` for
`Papers.arxiv_2207_13615.IsGeneralHamSol`. -/
theorem IsGeneralHamSol.hasDerivAt_fst {f : ℝ → ℝ} {D : Set ℝ} {c : ℝ} {x y : ℝ → ℝ}
    (h : IsGeneralHamSol f D c x y) (t : ℝ) : HasDerivAt x (-y t) t :=
  (h t).2.2.1

/-- Derivative of the second component `y'(t) = f(x(t)) - f(c - x(t))` for
`Papers.arxiv_2207_13615.IsGeneralHamSol`. -/
theorem IsGeneralHamSol.hasDerivAt_snd {f : ℝ → ℝ} {D : Set ℝ} {c : ℝ} {x y : ℝ → ℝ}
    (h : IsGeneralHamSol f D c x y) (t : ℝ) : HasDerivAt y (f (x t) - f (c - x t)) t :=
  (h t).2.2.2

/-- Differentiability of the first component of a `Papers.arxiv_2207_13615.IsGeneralHamSol`. -/
theorem IsGeneralHamSol.differentiable_fst {f : ℝ → ℝ} {D : Set ℝ} {c : ℝ} {x y : ℝ → ℝ}
    (h : IsGeneralHamSol f D c x y) : Differentiable ℝ x :=
  fun t ↦ (h.hasDerivAt_fst t).differentiableAt

/-- Differentiability of the second component of a `Papers.arxiv_2207_13615.IsGeneralHamSol`. -/
theorem IsGeneralHamSol.differentiable_snd {f : ℝ → ℝ} {D : Set ℝ} {c : ℝ} {x y : ℝ → ℝ}
    (h : IsGeneralHamSol f D c x y) : Differentiable ℝ y :=
  fun t ↦ (h.hasDerivAt_snd t).differentiableAt

/-- Continuity of the first component of a `Papers.arxiv_2207_13615.IsGeneralHamSol`. -/
theorem IsGeneralHamSol.continuous_fst {f : ℝ → ℝ} {D : Set ℝ} {c : ℝ} {x y : ℝ → ℝ}
    (h : IsGeneralHamSol f D c x y) : Continuous x :=
  h.differentiable_fst.continuous

/-- Continuity of the second component of a `Papers.arxiv_2207_13615.IsGeneralHamSol`. -/
theorem IsGeneralHamSol.continuous_snd {f : ℝ → ℝ} {D : Set ℝ} {c : ℝ} {x y : ℝ → ℝ}
    (h : IsGeneralHamSol f D c x y) : Continuous y :=
  h.differentiable_snd.continuous

/-- Time-translation invariance of `Papers.arxiv_2207_13615.IsGeneralHamSol`. -/
theorem IsGeneralHamSol.shift {f : ℝ → ℝ} {D : Set ℝ} {c : ℝ} {x y : ℝ → ℝ}
    (h : IsGeneralHamSol f D c x y) (τ : ℝ) :
    IsGeneralHamSol f D c (fun t ↦ x (t + τ)) (fun t ↦ y (t + τ)) :=
  fun t ↦ ⟨h.mem_domain (t + τ), h.sub_mem_domain (t + τ),
    (h.hasDerivAt_fst (t + τ)).comp_add_const t τ,
    (h.hasDerivAt_snd (t + τ)).comp_add_const t τ⟩

/-! ### 6. Minimal-Period Helper Lemmas -/

/-- A minimal positive period `T` is strictly positive. -/
theorem isLeast_periodic_pos {α : Type*} {x : ℝ → α} {T : ℝ}
    (h : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} T) : 0 < T :=
  h.1.1

/-- A minimal positive period `T` is indeed a period of `x`. -/
theorem isLeast_periodic_periodic {α : Type*} {x : ℝ → α} {T : ℝ}
    (h : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} T) : Function.Periodic x T :=
  h.1.2

/-- Any positive period `p` of `x` is at least the minimal positive period `T`. -/
theorem isLeast_periodic_le {α : Type*} {x : ℝ → α} {T p : ℝ}
    (h : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} T)
    (hp : 0 < p) (hper : Function.Periodic x p) : T ≤ p :=
  h.2 ⟨hp, hper⟩

/-- Time translation preserves every period `p` of `x : ℝ → α`. -/
theorem periodic_shift_iff {α : Type*} (x : ℝ → α) (τ p : ℝ) :
    Function.Periodic (fun t ↦ x (t + τ)) p ↔ Function.Periodic x p := by
  constructor
  · intro h t
    simpa only [add_right_comm, sub_add_cancel] using h (t - τ)
  · intro h
    exact h.add_const τ

/-- Time translation preserves the minimal positive period `T` of `x : ℝ → α`. -/
theorem isLeast_periodic_shift_iff {α : Type*} (x : ℝ → α) (τ T : ℝ) :
    IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦ x (t + τ)) p} T ↔
      IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} T := by
  simp only [periodic_shift_iff]

/-- If `x` has minimal positive period `T`, then so does `fun t ↦ x (t + τ)`. -/
theorem isLeast_periodic_shift {α : Type*} {x : ℝ → α} {T : ℝ}
    (h : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} T) (τ : ℝ) :
    IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦ x (t + τ)) p} T :=
  (isLeast_periodic_shift_iff x τ T).mpr h

/-- Scaling the argument by `a ≠ 0` rescales periods by `a`. -/
theorem periodic_comp_mul_iff {α : Type*} (x : ℝ → α) {a : ℝ} (ha : a ≠ 0) (p : ℝ) :
    Function.Periodic (fun t ↦ x (a * t)) p ↔ Function.Periodic x (a * p) := by
  constructor
  · intro h t
    simpa only [mul_add, mul_div_cancel₀ _ ha] using h (t / a)
  · intro h t
    simpa only [mul_add] using h (a * t)

/-- For `a > 0`, `fun t ↦ x (a * t)` has minimal positive period `T / a` iff `x` has minimal
positive period `T`. -/
theorem isLeast_periodic_comp_mul_iff {α : Type*} (x : ℝ → α) {a : ℝ} (ha : 0 < a) (T : ℝ) :
    IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦ x (a * t)) p} (T / a) ↔
      IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} T := by
  constructor
  · rintro ⟨⟨hTa, hper⟩, hmin⟩
    have hT : 0 < T := (div_pos_iff_of_pos_right ha).mp hTa
    have hperT : Function.Periodic x T := by
      have h' := (periodic_comp_mul_iff x ha.ne' (T / a)).mp hper
      rwa [mul_div_cancel₀ _ ha.ne'] at h'
    refine ⟨⟨hT, hperT⟩, fun p ⟨hp, hpx⟩ ↦ ?_⟩
    have hpa : 0 < p / a := div_pos hp ha
    have hpy : Function.Periodic (fun t ↦ x (a * t)) (p / a) := by
      refine (periodic_comp_mul_iff x ha.ne' (p / a)).mpr ?_
      rwa [mul_div_cancel₀ _ ha.ne']
    have hle : T / a ≤ p / a := hmin ⟨hpa, hpy⟩
    exact (div_le_div_iff_of_pos_right ha).mp hle
  · rintro ⟨⟨hT, hper⟩, hmin⟩
    refine ⟨⟨div_pos hT ha, ?_⟩, fun p ⟨hp, hpy⟩ ↦ ?_⟩
    · refine (periodic_comp_mul_iff x ha.ne' (T / a)).mpr ?_
      rwa [mul_div_cancel₀ _ ha.ne']
    · have hpx : Function.Periodic x (a * p) := (periodic_comp_mul_iff x ha.ne' p).mp hpy
      have hle : T ≤ a * p := hmin ⟨mul_pos ha hp, hpx⟩
      exact (div_le_iff₀ ha).mpr (by linarith)

/-- For `a > 0`, if `x` has minimal positive period `T`, then `fun t ↦ x (a * t)` has minimal
positive period `T / a`. -/
theorem isLeast_periodic_comp_mul {α : Type*} {x : ℝ → α} {T : ℝ}
    (h : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} T) {a : ℝ} (ha : 0 < a) :
    IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦ x (a * t)) p} (T / a) :=
  (isLeast_periodic_comp_mul_iff x ha T).mpr h

/-- If `x'(t) = -y(t)` everywhere, then `(x, y)` and `x` have the same minimal positive period. -/
theorem isLeast_periodic_pair_iff_fst_of_hasDerivAt {x y : ℝ → ℝ}
    (hxy : ∀ t : ℝ, HasDerivAt x (-y t) t) (T : ℝ) :
    IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦ (x t, y t)) p} T ↔
      IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} T := by
  have hper : ∀ p : ℝ, Function.Periodic (fun t ↦ (x t, y t)) p ↔ Function.Periodic x p := by
    intro p
    constructor
    · intro h t
      exact congrArg Prod.fst (h t)
    · intro h t
      have hfun : (fun u ↦ x (u + p)) = x := funext h
      have hd1 : HasDerivAt x (-y (t + p)) t := by
        simpa only [hfun] using (hxy (t + p)).comp_add_const t p
      have hneg : -y (t + p) = -y t := hd1.unique (hxy t)
      exact Prod.ext (h t) (neg_inj.mp hneg)
  simp only [hper]

/-- For a Hamiltonian ODE solution `(x, y)` of `Papers.arxiv_2207_13615.IsHamSol`, `(x, y)` has
minimal positive period `T` iff `x` has minimal positive period `T`. -/
theorem isLeast_periodic_pair_iff_fst_of_isHamSol {f : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (h : IsHamSol f D x y) (T : ℝ) :
    IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦ (x t, y t)) p} T ↔
      IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} T :=
  isLeast_periodic_pair_iff_fst_of_hasDerivAt h.hasDerivAt_fst T

/-- For a distributed DDE solution `x` of `Papers.arxiv_2207_13615.IsSol`, the pair
`(x t, ∫ s in 0..1, f (x (t - s)))` has minimal positive period `T` iff `x` has minimal
positive period `T`. -/
theorem isLeast_periodic_pair_iff_fst_of_isSol {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsSol f D x) (T : ℝ) :
    IsLeast {p : ℝ | 0 < p ∧
      Function.Periodic (fun t ↦ (x t, ∫ s in (0 : ℝ)..1, f (x (t - s)))) p} T ↔
      IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} T :=
  isLeast_periodic_pair_iff_fst_of_hasDerivAt hx.hasDerivAt T

/-- For any function `x : ℝ → ℝ`, `(x t, -deriv x t)` has minimal positive period `T` iff `x` has
minimal positive period `T`. -/
theorem isLeast_periodic_pair_iff_fst_of_neg_deriv (x : ℝ → ℝ) (T : ℝ) :
    IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦ (x t, -deriv x t)) p} T ↔
      IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} T := by
  have hper : ∀ p : ℝ, Function.Periodic (fun t ↦ (x t, -deriv x t)) p ↔
      Function.Periodic x p := by
    intro p
    constructor
    · intro h t
      exact congrArg Prod.fst (h t)
    · intro h t
      have hfun : (fun u ↦ x (u + p)) = x := funext h
      have hd : deriv x (t + p) = deriv x t := by
        rw [← deriv_comp_add_const x p t, hfun]
      exact Prod.ext (h t) (by dsimp only; rw [hd])
  simp only [hper]

/-- Characterization of `Function.Periodic x p` in terms of backward shifts `x t = x (t - p)`. -/
theorem periodic_iff_forall_sub_eq {α : Type*} (x : ℝ → α) (p : ℝ) :
    Function.Periodic x p ↔ ∀ t : ℝ, x t = x (t - p) := by
  constructor
  · intro h t
    exact (h.sub_eq t).symm
  · intro h t
    simpa only [add_sub_cancel_right] using h (t + p)

/-- If `x(t) + x(t - 1) = c` for all `t : ℝ`, then `x` is `2`-periodic. -/
theorem periodic_two_of_add_shift_eq_const {x : ℝ → ℝ} {c : ℝ}
    (h : ∀ t : ℝ, x t + x (t - 1) = c) : Function.Periodic x 2 := by
  intro t
  have h1 := h (t + 1)
  have h2 := h (t + 2)
  have h1' : x (t + 1) + x t = c := by simpa only [add_sub_cancel_right] using h1
  have h2' : x (t + 2) + x (t + 1) = c := by
    have : t + 2 - 1 = t + 1 := by ring
    simpa only [this] using h2
  linarith

/-- If `x(t) + x(t - 1) = 0` for all `t : ℝ`, then `x` is `1`-antiperiodic. -/
theorem antiperiodic_one_of_add_shift_eq_zero {x : ℝ → ℝ}
    (h : ∀ t : ℝ, x t + x (t - 1) = 0) : Function.Antiperiodic x 1 := by
  intro t
  have ht : x (t + 1) + x t = 0 := by simpa only [add_sub_cancel_right] using h (t + 1)
  linarith

/-- A constant function has no minimal positive period `T > 0`. -/
theorem not_isLeast_periodic_const (c T : ℝ) (hT : 0 < T) :
    ¬ IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun _ : ℝ ↦ c) p} T := by
  intro h
  have hhalf : T ≤ T / 2 := h.2 ⟨half_pos hT, fun _ ↦ rfl⟩
  linarith

/-! ### 7. Special Symmetric Periodic Solutions (SSPS) -/

/-- A Special Symmetric Periodic Solution (SSPS) of the distributed DDE
`x'(t) = -∫_{0}^{1} f(x(t - s)) ds` on `D`: a global solution with minimal positive period `2`
satisfying the symmetry `x(t) + x(t - 1) = 0` for all `t ∈ ℝ`. -/
def IsSSPS (f : ℝ → ℝ) (D : Set ℝ) (x : ℝ → ℝ) : Prop :=
  IsSol f D x ∧ IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} 2 ∧
    ∀ t : ℝ, x t + x (t - 1) = 0

/-- Explicit defining formula for `Papers.arxiv_2207_13615.IsSSPS`. -/
theorem isSSPS_def (f : ℝ → ℝ) (D : Set ℝ) (x : ℝ → ℝ) :
    IsSSPS f D x =
      (IsSol f D x ∧ IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} 2 ∧
        ∀ t : ℝ, x t + x (t - 1) = 0) :=
  rfl

/-- Characterization of `Papers.arxiv_2207_13615.IsSSPS`. -/
@[simp, grind =]
theorem isSSPS_iff (f : ℝ → ℝ) (D : Set ℝ) (x : ℝ → ℝ) :
    IsSSPS f D x ↔
      IsSol f D x ∧ IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} 2 ∧
        ∀ t : ℝ, x t + x (t - 1) = 0 :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2207_13615.IsSSPS` writing `2`-periodicity explicitly as
`∀ t, x t = x (t - 2)`. -/
theorem isSSPS_iff_sub_two (f : ℝ → ℝ) (D : Set ℝ) (x : ℝ → ℝ) :
    IsSSPS f D x ↔
      IsSol f D x ∧ (∀ t : ℝ, x t = x (t - 2)) ∧
        (∀ p : ℝ, 0 < p → Function.Periodic x p → 2 ≤ p) ∧
        ∀ t : ℝ, x t + x (t - 1) = 0 := by
  constructor
  · rintro ⟨hx, ⟨⟨_, hper⟩, hmin⟩, hsym⟩
    exact ⟨hx, (periodic_iff_forall_sub_eq x 2).mp hper, fun p hp hpx ↦ hmin ⟨hp, hpx⟩, hsym⟩
  · rintro ⟨hx, hsub, hmin, hsym⟩
    refine ⟨hx, ⟨⟨zero_lt_two, (periodic_iff_forall_sub_eq x 2).mpr hsub⟩, ?_⟩, hsym⟩
    rintro p ⟨hp, hpx⟩
    exact hmin p hp hpx

/-- Extracting the underlying `Papers.arxiv_2207_13615.IsSol` from an SSPS. -/
theorem IsSSPS.isSol {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ} (hx : IsSSPS f D x) :
    IsSol f D x :=
  hx.1

/-- Minimal positive period `2` of an SSPS. -/
theorem IsSSPS.isLeast_periodic {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ} (hx : IsSSPS f D x) :
    IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} 2 :=
  hx.2.1

/-- `2`-periodicity of an SSPS. -/
theorem IsSSPS.periodic_two {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ} (hx : IsSSPS f D x) :
    Function.Periodic x 2 :=
  hx.isLeast_periodic.1.2

/-- `1`-antiperiodicity of an SSPS. -/
theorem IsSSPS.antiperiod_one {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ} (hx : IsSSPS f D x) :
    Function.Antiperiodic x 1 :=
  antiperiodic_one_of_add_shift_eq_zero hx.2.2

/-- Half-period antisymmetry `x(t) + x(t - 1) = 0` of an SSPS. -/
theorem IsSSPS.add_sub_one_eq_zero {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ} (hx : IsSSPS f D x)
    (t : ℝ) : x t + x (t - 1) = 0 :=
  hx.2.2 t

/-- Half-period reflection `x(t - 1) = -x(t)` of an SSPS. -/
theorem IsSSPS.sub_one_eq_neg {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ} (hx : IsSSPS f D x)
    (t : ℝ) : x (t - 1) = -x t := by
  linarith [hx.add_sub_one_eq_zero t]

/-- Backward `2`-periodicity `x(t) = x(t - 2)` of an SSPS. -/
theorem IsSSPS.sub_two_eq {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ} (hx : IsSSPS f D x)
    (t : ℝ) : x t = x (t - 2) :=
  (periodic_iff_forall_sub_eq x 2).mp hx.periodic_two t

/-- Domain membership `x t ∈ D` for an SSPS. -/
theorem IsSSPS.mem_domain {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ} (hx : IsSSPS f D x)
    (t : ℝ) : x t ∈ D :=
  hx.isSol.mem_domain t

/-- Global continuity of an SSPS. -/
theorem IsSSPS.continuous {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ} (hx : IsSSPS f D x) :
    Continuous x :=
  hx.isSol.continuous

/-- Time-translation invariance of `Papers.arxiv_2207_13615.IsSSPS`. -/
theorem IsSSPS.shift {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ} (hx : IsSSPS f D x) (τ : ℝ) :
    IsSSPS f D (fun t ↦ x (t + τ)) := by
  refine ⟨hx.isSol.shift τ, isLeast_periodic_shift hx.isLeast_periodic τ, fun t ↦ ?_⟩
  simpa only [add_sub_right_comm] using hx.add_sub_one_eq_zero (t + τ)

/-! ### 8. Odd Sign Condition `(H)` -/

/-- Condition `(H)` for a nonlinearity `f : ℝ → ℝ` on a domain `D ⊆ ℝ`: `D` is an open symmetric
interval around `0`, `f` is odd on `D`, and `x * f(x) > 0` for all nonzero `x ∈ D`. -/
def OddSignCond (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  IsOpen D ∧ Convex ℝ D ∧ 0 ∈ D ∧ (∀ x ∈ D, -x ∈ D) ∧ (∀ x ∈ D, f (-x) = -f x) ∧
    ∀ x ∈ D, x ≠ 0 → 0 < x * f x

/-- Explicit defining formula for `Papers.arxiv_2207_13615.OddSignCond`. -/
theorem oddSignCond_def (f : ℝ → ℝ) (D : Set ℝ) :
    OddSignCond f D =
      (IsOpen D ∧ Convex ℝ D ∧ 0 ∈ D ∧ (∀ x ∈ D, -x ∈ D) ∧ (∀ x ∈ D, f (-x) = -f x) ∧
        ∀ x ∈ D, x ≠ 0 → 0 < x * f x) :=
  rfl

/-- Characterization of `Papers.arxiv_2207_13615.OddSignCond`. -/
@[simp, grind =]
theorem oddSignCond_iff (f : ℝ → ℝ) (D : Set ℝ) :
    OddSignCond f D ↔
      IsOpen D ∧ Convex ℝ D ∧ 0 ∈ D ∧ (∀ x ∈ D, -x ∈ D) ∧ (∀ x ∈ D, f (-x) = -f x) ∧
        ∀ x ∈ D, x ≠ 0 → 0 < x * f x :=
  Iff.rfl

/-- Openness of the domain `D` under `Papers.arxiv_2207_13615.OddSignCond`. -/
theorem OddSignCond.isOpen {f : ℝ → ℝ} {D : Set ℝ} (h : OddSignCond f D) : IsOpen D :=
  h.1

/-- Convexity of the domain `D` under `Papers.arxiv_2207_13615.OddSignCond`. -/
theorem OddSignCond.convex {f : ℝ → ℝ} {D : Set ℝ} (h : OddSignCond f D) : Convex ℝ D :=
  h.2.1

/-- Membership `0 ∈ D` under `Papers.arxiv_2207_13615.OddSignCond`. -/
theorem OddSignCond.zero_mem {f : ℝ → ℝ} {D : Set ℝ} (h : OddSignCond f D) : (0 : ℝ) ∈ D :=
  h.2.2.1

/-- Domain symmetry `x ∈ D → -x ∈ D` under `Papers.arxiv_2207_13615.OddSignCond`. -/
theorem OddSignCond.neg_mem {f : ℝ → ℝ} {D : Set ℝ} (h : OddSignCond f D)
    {x : ℝ} (hx : x ∈ D) : -x ∈ D :=
  h.2.2.2.1 x hx

/-- Oddness `f(-x) = -f(x)` on `D` under `Papers.arxiv_2207_13615.OddSignCond`. -/
theorem OddSignCond.odd {f : ℝ → ℝ} {D : Set ℝ} (h : OddSignCond f D)
    {x : ℝ} (hx : x ∈ D) : f (-x) = -f x :=
  h.2.2.2.2.1 x hx

/-- Vanishing at zero `f 0 = 0` under `Papers.arxiv_2207_13615.OddSignCond`. -/
theorem OddSignCond.map_zero {f : ℝ → ℝ} {D : Set ℝ} (h : OddSignCond f D) : f 0 = 0 := by
  have h0 : f (-0) = -f 0 := h.odd h.zero_mem
  rw [neg_zero] at h0
  linarith

/-- Strict sign product `0 < x * f x` for nonzero `x ∈ D` under
`Papers.arxiv_2207_13615.OddSignCond`. -/
theorem OddSignCond.mul_pos {f : ℝ → ℝ} {D : Set ℝ} (h : OddSignCond f D)
    {x : ℝ} (hx : x ∈ D) (hx0 : x ≠ 0) : 0 < x * f x :=
  h.2.2.2.2.2 x hx hx0

/-- Strict positivity `0 < f x` for positive `x ∈ D` under
`Papers.arxiv_2207_13615.OddSignCond`. -/
theorem OddSignCond.pos_of_pos {f : ℝ → ℝ} {D : Set ℝ} (h : OddSignCond f D)
    {x : ℝ} (hx : x ∈ D) (hx0 : 0 < x) : 0 < f x :=
  pos_of_mul_pos_right (h.mul_pos hx hx0.ne') hx0.le

/-- Strict negativity `f x < 0` for negative `x ∈ D` under
`Papers.arxiv_2207_13615.OddSignCond`. -/
theorem OddSignCond.neg_of_neg {f : ℝ → ℝ} {D : Set ℝ} (h : OddSignCond f D)
    {x : ℝ} (hx : x ∈ D) (hx0 : x < 0) : f x < 0 :=
  neg_of_mul_pos_right (h.mul_pos hx hx0.ne) hx0.le

/-- On `D`, `f x = 0` iff `x = 0` under `Papers.arxiv_2207_13615.OddSignCond`. -/
theorem OddSignCond.eq_zero_iff {f : ℝ → ℝ} {D : Set ℝ} (h : OddSignCond f D)
    {x : ℝ} (hx : x ∈ D) : f x = 0 ↔ x = 0 := by
  constructor
  · intro hfx
    by_contra hx0
    have hmul := h.mul_pos hx hx0
    rw [hfx, mul_zero] at hmul
    exact lt_irrefl 0 hmul
  · rintro rfl
    exact h.map_zero

/-- Under `Papers.arxiv_2207_13615.OddSignCond`, `Papers.arxiv_2207_13615.IsGeneralHamSol` at
`c = 0` coincides with `Papers.arxiv_2207_13615.IsHamSol`. -/
theorem isGeneralHamSol_zero_iff_isHamSol {f : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (hf : OddSignCond f D) : IsGeneralHamSol f D 0 x y ↔ IsHamSol f D x y := by
  constructor
  · intro h t
    refine ⟨h.mem_domain t, h.hasDerivAt_fst t, ?_⟩
    have hodd : f (x t) - f (0 - x t) = 2 * f (x t) := by
      rw [zero_sub, hf.odd (h.mem_domain t)]
      ring
    simpa only [hodd] using h.hasDerivAt_snd t
  · intro h t
    have hneg : 0 - x t ∈ D := by
      rw [zero_sub]
      exact hf.neg_mem (h.mem_domain t)
    have hodd : f (x t) - f (0 - x t) = 2 * f (x t) := by
      rw [zero_sub, hf.odd (h.mem_domain t)]
      ring
    refine ⟨h.mem_domain t, hneg, h.hasDerivAt_fst t, ?_⟩
    simpa only [← hodd] using h.hasDerivAt_snd t

/-! ### 9. Regularity, Non-Vacuity, and Negative Witnesses -/

section

open scoped NNReal

/-- A function that is Lipschitz on `s` is locally Lipschitz on `s`. -/
theorem locallyLipschitzOn_of_lipschitzOnWith {α β : Type*}
    [PseudoEMetricSpace α] [PseudoEMetricSpace β] {K : ℝ≥0} {f : α → β} {s : Set α}
    (hf : LipschitzOnWith K f s) : LocallyLipschitzOn s f :=
  fun _ _ ↦ ⟨K, s, self_mem_nhdsWithin, hf⟩

/-- The scaled sine nonlinearity `x ↦ r * Real.sin x` is locally Lipschitz on any `D ⊆ ℝ`. -/
theorem locallyLipschitzOn_sin_mul (r : ℝ) (D : Set ℝ) :
    LocallyLipschitzOn D (fun x ↦ r * Real.sin x) := by
  have hL : LipschitzWith (Real.toNNReal |r|) (fun x : ℝ ↦ r * Real.sin x) := by
    refine LipschitzWith.of_dist_le' fun x y ↦ ?_
    calc
      dist (r * Real.sin x) (r * Real.sin y) = |r| * dist (Real.sin x) (Real.sin y) := by
        rw [Real.dist_eq, ← mul_sub, abs_mul, Real.dist_eq]
      _ ≤ |r| * dist x y := by
        gcongr
        simpa only [NNReal.coe_one, one_mul] using Real.lipschitzWith_sin.dist_le_mul x y
  exact locallyLipschitzOn_of_lipschitzOnWith hL.lipschitzOnWith

/-- The shifted exponential nonlinearity `x ↦ r * (Real.exp x - 1)` is locally Lipschitz on any
`D ⊆ ℝ`. -/
theorem locallyLipschitzOn_exp_sub_one_mul (r : ℝ) (D : Set ℝ) :
    LocallyLipschitzOn D (fun x ↦ r * (Real.exp x - 1)) := by
  have hloc : LocallyLipschitz (fun x : ℝ ↦ r * (Real.exp x - 1)) := by
    intro x₀
    let K : ℝ≥0 := ‖r‖₊ * ⟨Real.exp (x₀ + 1), (Real.exp_pos _).le⟩
    refine ⟨K, Metric.ball x₀ 1, Metric.ball_mem_nhds x₀ zero_lt_one, ?_⟩
    refine (convex_ball x₀ 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun y _ ↦ (((Real.hasDerivAt_exp y).sub_const 1).const_mul r).hasDerivWithinAt)
      (fun y hy ↦ ?_)
    have hy_lt : y < x₀ + 1 := by
      have hd : |y - x₀| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hy
      linarith [(abs_lt.mp hd).2]
    rw [← NNReal.coe_le_coe]
    change ‖r * Real.exp y‖ ≤ ‖r‖ * Real.exp (x₀ + 1)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos y).le]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy_lt.le) (norm_nonneg r)
  exact hloc.locallyLipschitzOn

/-- Non-vacuity witness for `Papers.arxiv_2207_13615.OddSignCond`: the identity function on
`ℝ`. -/
theorem oddSignCond_id : OddSignCond id Set.univ :=
  ⟨isOpen_univ, convex_univ, Set.mem_univ 0, fun _ _ ↦ Set.mem_univ _, fun _ _ ↦ rfl,
    fun _ _ hx0 ↦ mul_self_pos.mpr hx0⟩

/-- Non-vacuity witness for `Papers.arxiv_2207_13615.OddSignCond`: `x ↦ r * Real.sin x` on
`(-π, π)` for `r > 0`. -/
theorem oddSignCond_sin_mul_Ioo {r : ℝ} (hr : 0 < r) :
    OddSignCond (fun x ↦ r * Real.sin x) (Set.Ioo (-Real.pi) Real.pi) := by
  refine ⟨isOpen_Ioo, convex_Ioo _ _, ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩, ?_, ?_, ?_⟩
  · rintro x ⟨h1, h2⟩
    exact ⟨neg_lt_neg h2, neg_lt.mp h1⟩
  · intro x _
    dsimp only
    rw [Real.sin_neg, mul_neg]
  · rintro x ⟨h1, h2⟩ hx0
    rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
    · have hneg_pos : 0 < -x := neg_pos.mpr hx_neg
      have hneg_lt : -x < Real.pi := neg_lt.mp h1
      have hsin_neg : Real.sin x < 0 := by
        have hsin_pos : 0 < Real.sin (-x) := Real.sin_pos_of_pos_of_lt_pi hneg_pos hneg_lt
        rw [Real.sin_neg] at hsin_pos
        linarith
      exact mul_pos_of_neg_of_neg hx_neg (mul_neg_of_pos_of_neg hr hsin_neg)
    · have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx_pos h2
      exact mul_pos hx_pos (mul_pos hr hsin_pos)

/-- Negative witness: the constant zero function is never an SSPS (it has no minimal positive
period). -/
theorem not_isSSPS_zero (f : ℝ → ℝ) (D : Set ℝ) : ¬ IsSSPS f D (fun _ ↦ 0) :=
  fun h ↦ not_isLeast_periodic_const 0 2 zero_lt_two h.isLeast_periodic

/-- Positive witness: the constant zero function solves `Papers.arxiv_2207_13615.IsSol` whenever
`0 ∈ D` and `f 0 = 0`. -/
theorem isSol_zero_of_map_zero {f : ℝ → ℝ} {D : Set ℝ} (hD : (0 : ℝ) ∈ D) (hf0 : f 0 = 0) :
    IsSol f D (fun _ : ℝ ↦ (0 : ℝ)) := by
  intro t
  refine ⟨hD, ?_⟩
  have hInt : (-∫ _s in (0 : ℝ)..1, f 0) = 0 := by
    simp only [hf0, intervalIntegral.integral_zero, neg_zero]
  simpa only [hInt] using hasDerivAt_const t (0 : ℝ)

/-- Positive witness: the constant zero function solves `Papers.arxiv_2207_13615.IsSol` under
`Papers.arxiv_2207_13615.OddSignCond`. -/
theorem isSol_zero_of_oddSignCond {f : ℝ → ℝ} {D : Set ℝ} (hf : OddSignCond f D) :
    IsSol f D (fun _ : ℝ ↦ (0 : ℝ)) :=
  isSol_zero_of_map_zero hf.zero_mem hf.map_zero

/-- Negative witness: under `Papers.arxiv_2207_13615.OddSignCond`, no nonzero constant function
solves `Papers.arxiv_2207_13615.IsSol`. -/
theorem not_isSol_const_nonzero_of_oddSignCond {f : ℝ → ℝ} {D : Set ℝ}
    (hf : OddSignCond f D) {c : ℝ} (hc : c ≠ 0) : ¬ IsSol f D (fun _ : ℝ ↦ c) := by
  intro hsol
  have hd0 : HasDerivAt (fun _ : ℝ ↦ c) (-∫ _s in (0 : ℝ)..1, f c) 0 := hsol.hasDerivAt 0
  have hconst : HasDerivAt (fun _ : ℝ ↦ c) 0 0 := hasDerivAt_const 0 c
  have hzero : (-∫ _s in (0 : ℝ)..1, f c) = 0 := hd0.unique hconst
  have hInt : (∫ _s in (0 : ℝ)..1, f c) = f c := by
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  rw [hInt, neg_eq_zero] at hzero
  exact hc ((hf.eq_zero_iff (hsol.mem_domain 0)).mp hzero)

/-- Non-vacuity witness for `Papers.arxiv_2207_13615.IsHamSol`: the harmonic oscillator trajectory
`(cos(√2 t), √2 sin(√2 t))` solves the linear Hamiltonian system for `f = id` on `ℝ`. -/
theorem isHamSol_linear_witness :
    IsHamSol id Set.univ (fun t ↦ Real.cos (Real.sqrt 2 * t))
      (fun t ↦ Real.sqrt 2 * Real.sin (Real.sqrt 2 * t)) := by
  intro t
  refine ⟨Set.mem_univ _, ?_, ?_⟩
  · have hlin : HasDerivAt (fun u : ℝ ↦ Real.sqrt 2 * u) (Real.sqrt 2) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (Real.sqrt 2)
    have hcos : HasDerivAt (fun u : ℝ ↦ Real.cos (Real.sqrt 2 * u))
        (-Real.sin (Real.sqrt 2 * t) * Real.sqrt 2) t :=
      (Real.hasDerivAt_cos (Real.sqrt 2 * t)).comp t hlin
    convert hcos using 1
    ring
  · have hlin : HasDerivAt (fun u : ℝ ↦ Real.sqrt 2 * u) (Real.sqrt 2) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (Real.sqrt 2)
    have hsin : HasDerivAt (fun u : ℝ ↦ Real.sqrt 2 * Real.sin (Real.sqrt 2 * u))
        (Real.sqrt 2 * (Real.cos (Real.sqrt 2 * t) * Real.sqrt 2)) t :=
      ((Real.hasDerivAt_sin (Real.sqrt 2 * t)).comp t hlin).const_mul (Real.sqrt 2)
    have hsq : Real.sqrt 2 * (Real.cos (Real.sqrt 2 * t) * Real.sqrt 2) =
        2 * id (Real.cos (Real.sqrt 2 * t)) := by
      calc
        Real.sqrt 2 * (Real.cos (Real.sqrt 2 * t) * Real.sqrt 2)
            = (Real.sqrt 2 * Real.sqrt 2) * Real.cos (Real.sqrt 2 * t) := by ring
        _ = 2 * id (Real.cos (Real.sqrt 2 * t)) := by
          rw [Real.mul_self_sqrt (by norm_num), id]
    simpa only [hsq] using hsin

end

end Papers.arxiv_2207_13615

end
