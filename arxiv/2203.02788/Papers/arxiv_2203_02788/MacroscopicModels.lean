module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iasson Karafyllis, Dionysis Theodosis,
   Markos Papageorgiou, "Constructing Artificial Traffic Fluids by Designing Cruise
   Controllers", arXiv:2203.02788 (v1), https://arxiv.org/abs/2203.02788. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2203_02788.Model

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Macroscopic Traffic Fluid Models and Microscopic-to-Macroscopic Dictionary (`arXiv:2203.02788`)

Formalizes the macroscopic compressible-fluid-like PDE models corresponding to the Pseudo-
Relativistic Cruise Controller (PRCC) and Newtonian Cruise Controller (NCC), the continuum of
stationary and traveling-wave low-density equilibria, the microscopic-to-macroscopic parameter and
function dictionary under Assumption H, and the existence of admissible artificial traffic fluids
with non-monotone dynamic viscosity and pressure under standard Lean axioms.

## Main declarations

In `namespace Papers.arxiv_2203_02788`:
* `IsAdmissibleTrafficFluid`, `limsup_ereal_eq_top_iff`, `IsAdmissibleTrafficFluid.limsup_P_eq_top`:
  admissible dynamic viscosity $\mu$ and pressure $P$ on $(0, \rho_{\max})$ with low-density
  cutoff $(0, \bar{\rho}]$ and blow-up $\limsup_{\rho \to \rho_{\max}^-} P(\rho) = +\infty$.
* `macroQ`, `macroQ_pos`, `SatisfiesContinuityPDE`, `SatisfiesMacroPRCC`, `macroForceTerm`,
  `macroRelaxGain`, `SatisfiesMacroNCC`: inertial weight $q(v)$ and macroscopic PDE systems for
  PRCC and NCC.
* `traveling_equilibrium_macroPRCC`, `traveling_equilibrium_macroNCC`,
  `stationary_equilibrium_macroPRCC`, `stationary_equilibrium_macroNCC`: infinite families of
  low-density equilibria for both macroscopic systems.
* `SatisfiesAssumptionHKernels`, `inducedViscosity`, `inducedPressure`,
  `inducedViscosity_admissible`, `inducedPressure_limsup_atTop`,
  `isAdmissibleTrafficFluid_induced`: microscopic-to-macroscopic dictionary and admissibility.
* `artificialFluidKernel`, `artificialFluidPotential`, `artificialFluid_nonmonotone`: explicit
  admissible microscopic potential and viscosity kernel inducing non-monotone macroscopic viscosity
  and pressure.

## Source correspondence

From `2-D_ACC_SCL.tex` (`arXiv:2203.02788v1`, 2022):
* Section 4 (`\eqref{GrindEQ__4_1_}`–`\eqref{GrindEQ__4_6_}`, Remarks (i)–(iv)):
  `IsAdmissibleTrafficFluid`, `macroQ`, `SatisfiesContinuityPDE`, `SatisfiesMacroPRCC`,
  `macroForceTerm`, `macroRelaxGain`, `SatisfiesMacroNCC`, `stationary_equilibrium_macroPRCC`,
  `stationary_equilibrium_macroNCC`.
* Assumption H, Table 1, and Appendix `\eqref{A.22}`: `SatisfiesAssumptionHKernels`,
  `inducedViscosity`, `inducedPressure`, `inducedViscosity_admissible`,
  `inducedPressure_limsup_atTop`, `isAdmissibleTrafficFluid_induced`,
  `artificialFluid_nonmonotone`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_02788

open Filter Set Topology

/-! ### 1. Macroscopic Fluid Admissibility and PDE Operators -/

section MacroscopicFluid

/-- Admissibility conditions on macroscopic maximum density `ρMax`, interaction density `ρBar`,
dynamic viscosity `μ`, and pressure `P` on `(0, ρMax)`. -/
def IsAdmissibleTrafficFluid (ρMax ρBar : ℝ) (μ P : ℝ → ℝ) : Prop :=
  0 < ρMax ∧ 0 < ρBar ∧ ρBar < ρMax ∧
  ContDiffOn ℝ 2 μ (Ioo 0 ρMax) ∧ ContDiffOn ℝ 2 P (Ioo 0 ρMax) ∧
  (∀ ρ ∈ Ioo 0 ρMax, 0 ≤ μ ρ ∧ 0 ≤ P ρ) ∧
  (∀ M : ℝ, ∃ᶠ ρ in 𝓝[<] ρMax, M ≤ P ρ) ∧
  (∀ ρ ∈ Ioc 0 ρBar, μ ρ = 0 ∧ P ρ = 0)

@[simp, grind =] theorem isAdmissibleTrafficFluid_iff (ρMax ρBar : ℝ) (μ P : ℝ → ℝ) :
    IsAdmissibleTrafficFluid ρMax ρBar μ P ↔
      0 < ρMax ∧ 0 < ρBar ∧ ρBar < ρMax ∧
      ContDiffOn ℝ 2 μ (Ioo 0 ρMax) ∧ ContDiffOn ℝ 2 P (Ioo 0 ρMax) ∧
      (∀ ρ ∈ Ioo 0 ρMax, 0 ≤ μ ρ ∧ 0 ≤ P ρ) ∧
      (∀ M : ℝ, ∃ᶠ ρ in 𝓝[<] ρMax, M ≤ P ρ) ∧
      (∀ ρ ∈ Ioc 0 ρBar, μ ρ = 0 ∧ P ρ = 0) := by rfl

/-- Real-valued characterization of `limsup (fun x ↦ (P x : EReal)) l = ⊤` free of extended-real
arithmetic hazards. -/
theorem limsup_ereal_eq_top_iff {α : Type*} {l : Filter α} {P : α → ℝ} :
    Filter.limsup (fun x ↦ (P x : EReal)) l = ⊤ ↔ ∀ M : ℝ, ∃ᶠ x in l, M ≤ P x := by
  rw [Filter.limsup_eq]; constructor
  · intro htop M; by_contra hfreq; rw [Filter.not_frequently] at hfreq
    have hle : sInf {a : EReal | ∀ᶠ x in l, (P x : EReal) ≤ a} ≤ (M : EReal) :=
      sInf_le (hfreq.mono fun x hx ↦ EReal.coe_le_coe_iff.mpr (lt_of_not_ge hx).le)
    rw [htop, top_le_iff] at hle; exact EReal.coe_ne_top M hle
  · intro hfreq; rw [eq_top_iff]; refine le_sInf fun a ha ↦ ?_
    induction a using EReal.rec with
    | bot =>
      have hfalse : ∀ᶠ _ in l, False :=
        ha.mono fun x hx ↦ (not_le_of_gt (EReal.bot_lt_coe (P x))) hx
      exact False.elim (((hfreq 0).and_eventually hfalse).exists.choose_spec.2)
    | coe M =>
      have hle : ∀ᶠ x in l, P x ≤ M := ha.mono fun x hx ↦ EReal.coe_le_coe_iff.mp hx
      obtain ⟨x, hx1, hx2⟩ := ((hfreq (M + 1)).and_eventually hle).exists; linarith
    | top => exact le_rfl

private lemma deriv_eq_zero_on_Ioc {ρMax ρBar ρ : ℝ} {φ : ℝ → ℝ} (hlt : ρBar < ρMax)
    (hreg : ContDiffOn ℝ 2 φ (Ioo 0 ρMax)) (hzero : ∀ y ∈ Ioc 0 ρBar, φ y = 0)
    (hρ : ρ ∈ Ioc 0 ρBar) : deriv φ ρ = 0 := by
  have hdiff : DifferentiableAt ℝ φ ρ :=
    (hreg.contDiffAt (isOpen_Ioo.mem_nhds ⟨hρ.1, hρ.2.trans_lt hlt⟩)).differentiableAt (by norm_num)
  have hu := uniqueDiffOn_Ioc 0 ρBar ρ hρ
  exact ((hdiff.hasDerivAt.hasDerivWithinAt (s := Ioc 0 ρBar)).derivWithin hu).symm.trans
    (((hasDerivWithinAt_const ρ (Ioc 0 ρBar) (0 : ℝ)).congr
      (fun y hy ↦ hzero y hy) (hzero ρ hρ)).derivWithin hu)

namespace IsAdmissibleTrafficFluid
variable {ρMax ρBar : ℝ} {μ P : ℝ → ℝ}
lemma ρMax_pos (h : IsAdmissibleTrafficFluid ρMax ρBar μ P) : 0 < ρMax := h.1
lemma ρBar_pos (h : IsAdmissibleTrafficFluid ρMax ρBar μ P) : 0 < ρBar := h.2.1
lemma ρBar_lt_ρMax (h : IsAdmissibleTrafficFluid ρMax ρBar μ P) : ρBar < ρMax := h.2.2.1
lemma contDiffOn_μ (h : IsAdmissibleTrafficFluid ρMax ρBar μ P) :
    ContDiffOn ℝ 2 μ (Ioo 0 ρMax) := h.2.2.2.1
lemma contDiffOn_P (h : IsAdmissibleTrafficFluid ρMax ρBar μ P) :
    ContDiffOn ℝ 2 P (Ioo 0 ρMax) := h.2.2.2.2.1
lemma μ_nonneg (h : IsAdmissibleTrafficFluid ρMax ρBar μ P) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 ρMax) :
    0 ≤ μ ρ := (h.2.2.2.2.2.1 ρ hρ).1
lemma P_nonneg (h : IsAdmissibleTrafficFluid ρMax ρBar μ P) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 ρMax) :
    0 ≤ P ρ := (h.2.2.2.2.2.1 ρ hρ).2
lemma frequently_le_P (h : IsAdmissibleTrafficFluid ρMax ρBar μ P) (M : ℝ) :
    ∃ᶠ ρ in 𝓝[<] ρMax, M ≤ P ρ := h.2.2.2.2.2.2.1 M
lemma μ_eq_zero_of_mem_Ioc (h : IsAdmissibleTrafficFluid ρMax ρBar μ P) {ρ : ℝ}
    (hρ : ρ ∈ Ioc 0 ρBar) : μ ρ = 0 := (h.2.2.2.2.2.2.2 ρ hρ).1
lemma P_eq_zero_of_mem_Ioc (h : IsAdmissibleTrafficFluid ρMax ρBar μ P) {ρ : ℝ}
    (hρ : ρ ∈ Ioc 0 ρBar) : P ρ = 0 := (h.2.2.2.2.2.2.2 ρ hρ).2

/-- Equivalence with the `EReal` upper-limit blow-up formulation `limsup_{ρ → ρMax⁻} P(ρ) = ⊤`. -/
theorem limsup_P_eq_top (h : IsAdmissibleTrafficFluid ρMax ρBar μ P) :
    Filter.limsup (fun ρ ↦ (P ρ : EReal)) (𝓝[<] ρMax) = ⊤ :=
  limsup_ereal_eq_top_iff.mpr h.frequently_le_P

/-- First derivative of `μ` vanishes on `(0, ρBar]`, including at the cutoff boundary `ρBar`. -/
theorem deriv_μ_eq_zero_of_mem_Ioc (h : IsAdmissibleTrafficFluid ρMax ρBar μ P) {ρ : ℝ}
    (hρ : ρ ∈ Ioc 0 ρBar) : deriv μ ρ = 0 :=
  deriv_eq_zero_on_Ioc h.ρBar_lt_ρMax h.contDiffOn_μ (fun _ hy ↦ h.μ_eq_zero_of_mem_Ioc hy) hρ

/-- First derivative of `P` vanishes on `(0, ρBar]`, including at the cutoff boundary `ρBar`. -/
theorem deriv_P_eq_zero_of_mem_Ioc (h : IsAdmissibleTrafficFluid ρMax ρBar μ P) {ρ : ℝ}
    (hρ : ρ ∈ Ioc 0 ρBar) : deriv P ρ = 0 :=
  deriv_eq_zero_on_Ioc h.ρBar_lt_ρMax h.contDiffOn_P (fun _ hy ↦ h.P_eq_zero_of_mem_Ioc hy) hρ
end IsAdmissibleTrafficFluid

/-- Pseudo-relativistic macroscopic inertial weight
`q(v) = (vMax * v - 2 * vStar * v + vStar * vMax) / (2 * (vMax - v)^2 * v^2)`. -/
def macroQ (vMax vStar v : ℝ) : ℝ :=
  (vMax * v - 2 * vStar * v + vStar * vMax) / (2 * (vMax - v) ^ 2 * v ^ 2)

lemma macroQ_def (vMax vStar v : ℝ) :
    macroQ vMax vStar v =
      (vMax * v - 2 * vStar * v + vStar * vMax) / (2 * (vMax - v) ^ 2 * v ^ 2) := by rfl

/-- Strict positivity of `macroQ vMax vStar v` on `(0, vMax)` when `0 < vStar < vMax`. -/
theorem macroQ_pos {vMax vStar v : ℝ} (hvStar : 0 < vStar) (hvMax : vStar < vMax)
    (hv : v ∈ Ioo 0 vMax) : 0 < macroQ vMax vStar v := by
  rw [macroQ_def]
  have hnum : 0 < vMax * v - 2 * vStar * v + vStar * vMax := by
    rw [show vMax * v - 2 * vStar * v + vStar * vMax =
      (vMax - vStar) * v + vStar * (vMax - v) by ring]
    exact add_pos (mul_pos (sub_pos.mpr hvMax) hv.1) (mul_pos hvStar (sub_pos.mpr hv.2))
  exact div_pos hnum
    (mul_pos (mul_pos zero_lt_two (sq_pos_of_pos (sub_pos.mpr hv.2))) (sq_pos_of_pos hv.1))

/-- Smoothness (`ContDiffOn ℝ (⊤ : ℕ∞)`) of `macroQ vMax vStar` on `(0, vMax)`. -/
theorem contDiffOn_macroQ (vMax vStar : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (macroQ vMax vStar) (Ioo 0 vMax) := by
  rw [show macroQ vMax vStar = fun v ↦ _ from funext (macroQ_def vMax vStar)]
  refine ContDiffOn.div
    (((contDiffOn_const.mul contDiffOn_id).sub (contDiffOn_const.mul contDiffOn_id)).add
      contDiffOn_const)
    ((contDiffOn_const.mul ((contDiffOn_const.sub contDiffOn_id).pow 2)).mul (contDiffOn_id.pow 2))
    fun v hv ↦ ne_of_gt (mul_pos (mul_pos zero_lt_two (sq_pos_of_pos (sub_pos.mpr hv.2)))
      (sq_pos_of_pos hv.1))

/-- Macroscopic conservation-of-mass continuity equation `∂_t ρ + ∂_x (ρ v) = 0` on `x ∈ I t` for
`t > 0`. -/
def SatisfiesContinuityPDE (ρ v : ℝ → ℝ → ℝ) (I : ℝ → Set ℝ) : Prop :=
  ∀ t > 0, ∀ x ∈ I t, deriv (fun τ ↦ ρ τ x) t + deriv (fun ξ ↦ ρ t ξ * v t ξ) x = 0

@[simp, grind =] theorem satisfiesContinuityPDE_iff (ρ v : ℝ → ℝ → ℝ) (I : ℝ → Set ℝ) :
    SatisfiesContinuityPDE ρ v I ↔
      ∀ t > 0, ∀ x ∈ I t, deriv (fun τ ↦ ρ τ x) t + deriv (fun ξ ↦ ρ t ξ * v t ξ) x = 0 := by rfl

/-- Macroscopic PDE system corresponding to the Pseudo-Relativistic Cruise Controller (PRCC) on
spatial intervals `I t` for `t > 0`. -/
def SatisfiesMacroPRCC (ρMax vMax vStar : ℝ) (μ P f g : ℝ → ℝ) (ρ v : ℝ → ℝ → ℝ)
    (I : ℝ → Set ℝ) : Prop :=
  (∀ t > 0, ∀ x ∈ I t, ρ t x ∈ Ioo 0 ρMax ∧ v t x ∈ Ioo 0 vMax) ∧
  SatisfiesContinuityPDE ρ v I ∧
  (∀ t > 0, ∀ x ∈ I t,
    macroQ vMax vStar (v t x) * deriv (fun τ ↦ v τ x) t +
      macroQ vMax vStar (v t x) * v t x * deriv (fun ξ ↦ v t ξ) x +
      (deriv P (ρ t x) / ρ t x) * deriv (fun ξ ↦ ρ t ξ) x =
    (1 / ρ t x) * deriv (fun ξ ↦ deriv (v t) ξ * deriv g (v t ξ) * μ (ρ t ξ)) x -
      f (v t x - vStar))

@[simp, grind =] theorem satisfiesMacroPRCC_iff (ρMax vMax vStar : ℝ) (μ P f g : ℝ → ℝ)
    (ρ v : ℝ → ℝ → ℝ) (I : ℝ → Set ℝ) :
    SatisfiesMacroPRCC ρMax vMax vStar μ P f g ρ v I ↔
      (∀ t > 0, ∀ x ∈ I t, ρ t x ∈ Ioo 0 ρMax ∧ v t x ∈ Ioo 0 vMax) ∧
      SatisfiesContinuityPDE ρ v I ∧
      (∀ t > 0, ∀ x ∈ I t,
        macroQ vMax vStar (v t x) * deriv (fun τ ↦ v τ x) t +
          macroQ vMax vStar (v t x) * v t x * deriv (fun ξ ↦ v t ξ) x +
          (deriv P (ρ t x) / ρ t x) * deriv (fun ξ ↦ ρ t ξ) x =
        (1 / ρ t x) * deriv (fun ξ ↦ deriv (v t) ξ * deriv g (v t ξ) * μ (ρ t ξ)) x -
          f (v t x - vStar)) := by rfl

/-- Net pressure-plus-viscosity force term `G` in the NCC macroscopic momentum equation. -/
def macroForceTerm (μ P g : ℝ → ℝ) (ρ v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  -(deriv P (ρ t x) / ρ t x) * deriv (fun ξ ↦ ρ t ξ) x +
    (1 / ρ t x) * deriv (fun ξ ↦ deriv (v t) ξ * deriv g (v t ξ) * μ (ρ t ξ)) x

lemma macroForceTerm_def (μ P g : ℝ → ℝ) (ρ v : ℝ → ℝ → ℝ) (t x : ℝ) :
    macroForceTerm μ P g ρ v t x =
      -(deriv P (ρ t x) / ρ t x) * deriv (fun ξ ↦ ρ t ξ) x +
        (1 / ρ t x) * deriv (fun ξ ↦ deriv (v t) ξ * deriv g (v t ξ) * μ (ρ t ξ)) x := by rfl

/-- Nonlinear state-dependent relaxation gain `h(s) = vMax * r(s) / (vStar * (vMax - vStar)) -
s / vStar` in the NCC macroscopic momentum equation. -/
def macroRelaxGain (vMax vStar : ℝ) (r : ℝ → ℝ) (s : ℝ) : ℝ :=
  (vMax * r s) / (vStar * (vMax - vStar)) - s / vStar

lemma macroRelaxGain_def (vMax vStar : ℝ) (r : ℝ → ℝ) (s : ℝ) :
    macroRelaxGain vMax vStar r s =
      (vMax * r s) / (vStar * (vMax - vStar)) - s / vStar := by rfl

/-- Macroscopic PDE system corresponding to the Newtonian Cruise Controller (NCC) on spatial
intervals `I t` for `t > 0`. -/
def SatisfiesMacroNCC (ρMax vMax vStar γ : ℝ) (μ P r g : ℝ → ℝ) (ρ v : ℝ → ℝ → ℝ)
    (I : ℝ → Set ℝ) : Prop :=
  (∀ t > 0, ∀ x ∈ I t, ρ t x ∈ Ioo 0 ρMax ∧ v t x ∈ Ioo 0 vMax) ∧
  SatisfiesContinuityPDE ρ v I ∧
  (∀ t > 0, ∀ x ∈ I t,
    deriv (fun τ ↦ v τ x) t + v t x * deriv (fun ξ ↦ v t ξ) x +
      (deriv P (ρ t x) / ρ t x) * deriv (fun ξ ↦ ρ t ξ) x =
    (1 / ρ t x) * deriv (fun ξ ↦ deriv (v t) ξ * deriv g (v t ξ) * μ (ρ t ξ)) x -
      (γ + macroRelaxGain vMax vStar r (macroForceTerm μ P g ρ v t x)) * (v t x - vStar))

@[simp, grind =] theorem satisfiesMacroNCC_iff (ρMax vMax vStar γ : ℝ) (μ P r g : ℝ → ℝ)
    (ρ v : ℝ → ℝ → ℝ) (I : ℝ → Set ℝ) :
    SatisfiesMacroNCC ρMax vMax vStar γ μ P r g ρ v I ↔
      (∀ t > 0, ∀ x ∈ I t, ρ t x ∈ Ioo 0 ρMax ∧ v t x ∈ Ioo 0 vMax) ∧
      SatisfiesContinuityPDE ρ v I ∧
      (∀ t > 0, ∀ x ∈ I t,
        deriv (fun τ ↦ v τ x) t + v t x * deriv (fun ξ ↦ v t ξ) x +
          (deriv P (ρ t x) / ρ t x) * deriv (fun ξ ↦ ρ t ξ) x =
        (1 / ρ t x) * deriv (fun ξ ↦ deriv (v t) ξ * deriv g (v t ξ) * μ (ρ t ξ)) x -
          (γ + macroRelaxGain vMax vStar r (macroForceTerm μ P g ρ v t x)) *
            (v t x - vStar)) := by rfl

/-- Equivalent convective form `∂_t v + v ∂_x v = G - (γ + h(G)) (v - vStar)` of the NCC momentum
equation in terms of `macroForceTerm`. -/
theorem satisfiesMacroNCC_momentum_iff_macroForceTerm (vMax vStar γ : ℝ) (μ P r g : ℝ → ℝ)
    (ρ v : ℝ → ℝ → ℝ) (t x : ℝ) :
    (deriv (fun τ ↦ v τ x) t + v t x * deriv (fun ξ ↦ v t ξ) x +
        (deriv P (ρ t x) / ρ t x) * deriv (fun ξ ↦ ρ t ξ) x =
      (1 / ρ t x) * deriv (fun ξ ↦ deriv (v t) ξ * deriv g (v t ξ) * μ (ρ t ξ)) x -
        (γ + macroRelaxGain vMax vStar r (macroForceTerm μ P g ρ v t x)) * (v t x - vStar)) ↔
      (deriv (fun τ ↦ v τ x) t + v t x * deriv (fun ξ ↦ v t ξ) x =
        macroForceTerm μ P g ρ v t x -
          (γ + macroRelaxGain vMax vStar r (macroForceTerm μ P g ρ v t x)) * (v t x - vStar)) := by
  rw [macroForceTerm_def]; constructor <;> intro h <;> linarith

end MacroscopicFluid

/-! ### 2. Infinite Families of Free-Flow Equilibria (Remark (ii)) -/

section Equilibria

private lemma traveling_continuity {vStar : ℝ} {ρ₀ : ℝ → ℝ} (hρ₀_diff : Differentiable ℝ ρ₀) :
    SatisfiesContinuityPDE (fun t x ↦ ρ₀ (x - vStar * t)) (fun _ _ ↦ vStar) (fun _ ↦ univ) := by
  intro t _ x _
  have hin_t : HasDerivAt (fun τ ↦ x - vStar * τ) (-vStar) t :=
    ((hasDerivAt_const t x).sub ((hasDerivAt_id' t).const_mul vStar)).congr_deriv (by ring)
  have ht : HasDerivAt (fun τ ↦ ρ₀ (x - vStar * τ)) (deriv ρ₀ (x - vStar * t) * (-vStar)) t :=
    (hρ₀_diff (x - vStar * t)).hasDerivAt.comp t hin_t
  have hin_x : HasDerivAt (fun ξ ↦ ξ - vStar * t) 1 x := (hasDerivAt_id' x).sub_const (vStar * t)
  have hx : HasDerivAt (fun ξ ↦ ρ₀ (ξ - vStar * t) * vStar)
      (deriv ρ₀ (x - vStar * t) * 1 * vStar) x :=
    ((hρ₀_diff (x - vStar * t)).hasDerivAt.comp x hin_x).mul_const vStar
  rw [ht.deriv, hx.deriv]; ring

/-- Any differentiable low-density profile `ρ₀ : ℝ → ℝ` valued in `(0, ρBar]` advected at the
desired speed `vStar` (`ρ t x = ρ₀ (x - vStar * t)`, `v t x = vStar`) is an exact global solution
of the PRCC macroscopic PDE system on `ℝ`. -/
theorem traveling_equilibrium_macroPRCC {ρMax ρBar vMax vStar : ℝ} {μ P f g ρ₀ : ℝ → ℝ}
    (hFluid : IsAdmissibleTrafficFluid ρMax ρBar μ P) (hvStar : 0 < vStar) (hvMax : vStar < vMax)
    (hf0 : f 0 = 0) (hρ₀_diff : Differentiable ℝ ρ₀) (hρ₀_range : ∀ x, ρ₀ x ∈ Ioc 0 ρBar) :
    SatisfiesMacroPRCC ρMax vMax vStar μ P f g
      (fun t x ↦ ρ₀ (x - vStar * t)) (fun _ _ ↦ vStar) (fun _ ↦ univ) := by
  refine ⟨fun t _ x _ ↦ ⟨⟨(hρ₀_range _).1, (hρ₀_range _).2.trans_lt hFluid.ρBar_lt_ρMax⟩,
    ⟨hvStar, hvMax⟩⟩, traveling_continuity hρ₀_diff, fun t _ x _ ↦ ?_⟩
  have hP' : deriv P (ρ₀ (x - vStar * t)) = 0 :=
    hFluid.deriv_P_eq_zero_of_mem_Ioc (hρ₀_range (x - vStar * t))
  simp [hP', hf0]

/-- Any differentiable low-density profile `ρ₀ : ℝ → ℝ` valued in `(0, ρBar]` advected at the
desired speed `vStar` (`ρ t x = ρ₀ (x - vStar * t)`, `v t x = vStar`) is an exact global solution
of the NCC macroscopic PDE system on `ℝ`. -/
theorem traveling_equilibrium_macroNCC {ρMax ρBar vMax vStar γ : ℝ} {μ P r g ρ₀ : ℝ → ℝ}
    (hFluid : IsAdmissibleTrafficFluid ρMax ρBar μ P) (hvStar : 0 < vStar) (hvMax : vStar < vMax)
    (hρ₀_diff : Differentiable ℝ ρ₀) (hρ₀_range : ∀ x, ρ₀ x ∈ Ioc 0 ρBar) :
    SatisfiesMacroNCC ρMax vMax vStar γ μ P r g
      (fun t x ↦ ρ₀ (x - vStar * t)) (fun _ _ ↦ vStar) (fun _ ↦ univ) := by
  refine ⟨fun t _ x _ ↦ ⟨⟨(hρ₀_range _).1, (hρ₀_range _).2.trans_lt hFluid.ρBar_lt_ρMax⟩,
    ⟨hvStar, hvMax⟩⟩, traveling_continuity hρ₀_diff, fun t _ x _ ↦ ?_⟩
  have hP' : deriv P (ρ₀ (x - vStar * t)) = 0 :=
    hFluid.deriv_P_eq_zero_of_mem_Ioc (hρ₀_range (x - vStar * t))
  simp [hP']

/-- Every uniform density `ρ₀ ∈ (0, ρBar]` and constant speed `vStar` form a global stationary
equilibrium of the PRCC macroscopic PDE system on `ℝ`. -/
theorem stationary_equilibrium_macroPRCC {ρMax ρBar vMax vStar ρ₀ : ℝ} {μ P f g : ℝ → ℝ}
    (hFluid : IsAdmissibleTrafficFluid ρMax ρBar μ P) (hvStar : 0 < vStar) (hvMax : vStar < vMax)
    (hf0 : f 0 = 0) (hρ₀ : ρ₀ ∈ Ioc 0 ρBar) :
    SatisfiesMacroPRCC ρMax vMax vStar μ P f g
      (fun _ _ ↦ ρ₀) (fun _ _ ↦ vStar) (fun _ ↦ univ) :=
  traveling_equilibrium_macroPRCC hFluid hvStar hvMax hf0 (differentiable_const ρ₀) fun _ ↦ hρ₀

/-- Every uniform density `ρ₀ ∈ (0, ρBar]` and constant speed `vStar` form a global stationary
equilibrium of the NCC macroscopic PDE system on `ℝ`. -/
theorem stationary_equilibrium_macroNCC {ρMax ρBar vMax vStar γ ρ₀ : ℝ} {μ P r g : ℝ → ℝ}
    (hFluid : IsAdmissibleTrafficFluid ρMax ρBar μ P) (hvStar : 0 < vStar) (hvMax : vStar < vMax)
    (hρ₀ : ρ₀ ∈ Ioc 0 ρBar) :
    SatisfiesMacroNCC ρMax vMax vStar γ μ P r g
      (fun _ _ ↦ ρ₀) (fun _ _ ↦ vStar) (fun _ ↦ univ) :=
  traveling_equilibrium_macroNCC hFluid hvStar hvMax (differentiable_const ρ₀) fun _ ↦ hρ₀

end Equilibria

/-! ### 3. Microscopic-to-Macroscopic Dictionary (Assumption H, Table 1, and `(A.22)`) -/

section MicroMacroDictionary

/-- Microscopic scaling potential `Φ` and viscosity kernel `K` conditions from Assumption H(ii)–
(iii): `0 < L < lam < 2 * L`, `Φ ∈ C^2((L, ∞))` nonnegative, blowing up at `L⁺`, vanishing on
`[lam, ∞)`, and `K ∈ C^1((L, ∞))` nonnegative, vanishing on `[lam, ∞)`. -/
def SatisfiesAssumptionHKernels (L lam : ℝ) (Φ K : ℝ → ℝ) : Prop :=
  0 < L ∧ L < lam ∧ lam < 2 * L ∧
  ContDiffOn ℝ 2 Φ (Ioi L) ∧ (∀ d > L, 0 ≤ Φ d) ∧
  Tendsto Φ (𝓝[>] L) atTop ∧ (∀ d ≥ lam, Φ d = 0) ∧
  ContDiffOn ℝ 1 K (Ioi L) ∧ (∀ d > L, 0 ≤ K d) ∧ (∀ d ≥ lam, K d = 0)

@[simp, grind =] theorem satisfiesAssumptionHKernels_iff (L lam : ℝ) (Φ K : ℝ → ℝ) :
    SatisfiesAssumptionHKernels L lam Φ K ↔
      0 < L ∧ L < lam ∧ lam < 2 * L ∧
      ContDiffOn ℝ 2 Φ (Ioi L) ∧ (∀ d > L, 0 ≤ Φ d) ∧
      Tendsto Φ (𝓝[>] L) atTop ∧ (∀ d ≥ lam, Φ d = 0) ∧
      ContDiffOn ℝ 1 K (Ioi L) ∧ (∀ d > L, 0 ≤ K d) ∧ (∀ d ≥ lam, K d = 0) := by rfl

/-- Dynamic viscosity `μ(ρ) = (m^2 / ρ) * K(m / ρ)` induced by total vehicle mass `m` and
microscopic viscosity kernel `K` (Table 1 and `(A.22)`). -/
def inducedViscosity (m : ℝ) (K : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  (m ^ 2 / ρ) * K (m / ρ)

lemma inducedViscosity_def (m : ℝ) (K : ℝ → ℝ) (ρ : ℝ) :
    inducedViscosity m K ρ = (m ^ 2 / ρ) * K (m / ρ) := by rfl

/-- Macroscopic pressure `P(ρ) = z - m * Φ'(m / ρ)` induced by total vehicle mass `m`, integration
constant `z`, and microscopic repulsive potential `Φ` (Table 1 and `(A.22)`). -/
def inducedPressure (m z : ℝ) (Φ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  z - m * deriv Φ (m / ρ)

lemma inducedPressure_def (m z : ℝ) (Φ : ℝ → ℝ) (ρ : ℝ) :
    inducedPressure m z Φ ρ = z - m * deriv Φ (m / ρ) := by rfl

private lemma lt_div_of_mem_Ioo_div {m L ρ : ℝ} (hL : 0 < L) (hρ : ρ ∈ Ioo 0 (m / L)) :
    L < m / ρ := by
  rw [lt_div_iff₀ hρ.1]; have := (lt_div_iff₀ hL).mp hρ.2; linarith

private lemma le_div_of_mem_Ioc_div {m lam ρ : ℝ} (hlam : 0 < lam) (hρ : ρ ∈ Ioc 0 (m / lam)) :
    lam ≤ m / ρ := by
  rw [le_div_iff₀ hρ.1]; have := (le_div_iff₀ hlam).mp hρ.2; linarith

private lemma deriv_eq_zero_of_ge_cutoff {lam : ℝ} {Φ : ℝ → ℝ} (hΦ_cut : ∀ d ≥ lam, Φ d = 0)
    {d : ℝ} (hd : lam ≤ d) : deriv Φ d = 0 :=
  ((hasDerivWithinAt_const d (Ici d) (0 : ℝ)).congr
    (fun y (hy : d ≤ y) ↦ hΦ_cut y (hd.trans hy))
    (hΦ_cut d hd)).deriv_eq_zero (uniqueDiffWithinAt_Ici d)

/-- Admissibility properties of `inducedViscosity m K` on `(0, m / L)` with interaction density
`m / lam`. -/
theorem inducedViscosity_admissible {m L lam : ℝ} {K : ℝ → ℝ} (hm : 0 < m) (hL : 0 < L)
    (hLlam : L < lam) (hK_reg : ContDiffOn ℝ 2 K (Ioi L)) (hK_nonneg : ∀ d > L, 0 ≤ K d)
    (hK_cut : ∀ d ≥ lam, K d = 0) :
    0 < m / lam ∧ m / lam < m / L ∧ ContDiffOn ℝ 2 (inducedViscosity m K) (Ioo 0 (m / L)) ∧
      (∀ ρ ∈ Ioo 0 (m / L), 0 ≤ inducedViscosity m K ρ) ∧
      (∀ ρ ∈ Ioc 0 (m / lam), inducedViscosity m K ρ = 0) := by
  have hlam : 0 < lam := hL.trans hLlam
  refine ⟨div_pos hm hlam, div_lt_div_of_pos_left hm hL hLlam, ?_,
    fun ρ hρ ↦ mul_nonneg (div_nonneg (sq_nonneg m) hρ.1.le)
      (hK_nonneg (m / ρ) (lt_div_of_mem_Ioo_div hL hρ)),
    fun ρ hρ ↦ by rw [inducedViscosity_def, hK_cut _ (le_div_of_mem_Ioc_div hlam hρ), mul_zero]⟩
  rw [show inducedViscosity m K = fun ρ ↦ (m ^ 2 / ρ) * K (m / ρ) from
    funext (inducedViscosity_def m K)]
  have hinv : ContDiffOn ℝ 2 (fun ρ ↦ m / ρ) (Ioo 0 (m / L)) :=
    contDiffOn_const.div contDiffOn_id fun _ hρ ↦ hρ.1.ne'
  have hcoeff : ContDiffOn ℝ 2 (fun ρ ↦ m ^ 2 / ρ) (Ioo 0 (m / L)) :=
    contDiffOn_const.div contDiffOn_id fun _ hρ ↦ hρ.1.ne'
  exact hcoeff.mul (hK_reg.comp hinv fun _ hρ ↦ lt_div_of_mem_Ioo_div hL hρ)

/-- `C^2` regularity of `inducedPressure m z Φ` on `(0, m / L)` when `Φ ∈ C^3((L, ∞))`. -/
theorem inducedPressure_contDiffOn {m z L : ℝ} {Φ : ℝ → ℝ} (hL : 0 < L)
    (hΦ_reg : ContDiffOn ℝ 3 Φ (Ioi L)) :
    ContDiffOn ℝ 2 (inducedPressure m z Φ) (Ioo 0 (m / L)) := by
  rw [show inducedPressure m z Φ = fun ρ ↦ z - m * deriv Φ (m / ρ) from
    funext (inducedPressure_def m z Φ)]
  have hinv : ContDiffOn ℝ 2 (fun ρ ↦ m / ρ) (Ioo 0 (m / L)) :=
    contDiffOn_const.div contDiffOn_id fun _ hρ ↦ hρ.1.ne'
  exact contDiffOn_const.sub (contDiffOn_const.mul
    ((hΦ_reg.deriv_of_isOpen isOpen_Ioi (by norm_num)).comp hinv
      fun _ hρ ↦ lt_div_of_mem_Ioo_div hL hρ))

/-- On `(0, m / lam]`, `inducedPressure m z Φ` equals the constant `z`. -/
theorem inducedPressure_eq_z_of_mem_Ioc {m z lam : ℝ} {Φ : ℝ → ℝ} (hlam : 0 < lam)
    (hΦ_cut : ∀ d ≥ lam, Φ d = 0) {ρ : ℝ} (hρ : ρ ∈ Ioc 0 (m / lam)) :
    inducedPressure m z Φ ρ = z := by
  rw [inducedPressure_def, deriv_eq_zero_of_ge_cutoff hΦ_cut (le_div_of_mem_Ioc_div hlam hρ),
    mul_zero, sub_zero]

/-- `inducedPressure m z Φ` vanishes on `(0, m / lam]` if and only if `z = 0`. -/
theorem inducedPressure_eq_zero_on_Ioc_iff {m z lam : ℝ} {Φ : ℝ → ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (hΦ_cut : ∀ d ≥ lam, Φ d = 0) :
    (∀ ρ ∈ Ioc 0 (m / lam), inducedPressure m z Φ ρ = 0) ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun hz ρ hρ ↦ by rw [inducedPressure_eq_z_of_mem_Ioc hlam hΦ_cut hρ, hz]⟩
  have hmem : m / lam ∈ Ioc 0 (m / lam) := ⟨div_pos hm hlam, le_rfl⟩
  exact (inducedPressure_eq_z_of_mem_Ioc hlam hΦ_cut hmem).symm.trans (h (m / lam) hmem)

/-- Nonnegativity of `inducedPressure m 0 Φ` on `(0, m / L)` when `Φ` is non-increasing on
`(L, ∞)`. -/
theorem inducedPressure_nonneg {m L : ℝ} {Φ : ℝ → ℝ} (hm : 0 < m) (hL : 0 < L)
    (hΦ_mono : ∀ d > L, deriv Φ d ≤ 0) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 (m / L)) :
    0 ≤ inducedPressure m 0 Φ ρ := by
  rw [inducedPressure_def]
  have := hΦ_mono (m / ρ) (lt_div_of_mem_Ioo_div hL hρ); nlinarith

/-- Upper-limit blow-up `∀ M, ∃ᶠ ρ in 𝓝[<] (m / L), M ≤ inducedPressure m z Φ ρ` derived via the
Mean Value Theorem from `Tendsto Φ (𝓝[>] L) atTop`. -/
theorem inducedPressure_limsup_atTop {m z L : ℝ} {Φ : ℝ → ℝ} (hm : 0 < m) (hL : 0 < L)
    (hΦ_diff : DifferentiableOn ℝ Φ (Ioi L)) (hΦ_top : Tendsto Φ (𝓝[>] L) atTop) (M : ℝ) :
    ∃ᶠ ρ in 𝓝[<] (m / L), M ≤ inducedPressure m z Φ ρ := by
  by_contra hnot; rw [Filter.not_frequently] at hnot
  rcases Metric.mem_nhdsWithin_iff.mp hnot with ⟨ε, hε, hball⟩
  let ρ₁ : ℝ := max (m / (2 * L)) (m / L - ε / 2)
  have hρ₁_pos : 0 < ρ₁ := lt_max_of_lt_left (div_pos hm (by linarith))
  have hρ₁_lt : ρ₁ < m / L := max_lt (div_lt_div_of_pos_left hm hL (by linarith)) (by linarith)
  let d₁ : ℝ := m / ρ₁
  have hd₁ : L < d₁ := lt_div_of_mem_Ioo_div hL ⟨hρ₁_pos, hρ₁_lt⟩
  let C : ℝ := (z - M) / m
  have hderiv_gt : ∀ d ∈ Ioo L d₁, C < deriv Φ d := fun d hd ↦ by
    let ρ : ℝ := m / d
    have hρ_lt : ρ < m / L := div_lt_div_of_pos_left hm hL hd.1
    have hρ_gt : ρ₁ < ρ := by
      simpa [ρ, d₁, div_div_cancel₀ hm.ne'] using div_lt_div_of_pos_left hm (hL.trans hd.1) hd.2
    have hmem : ρ ∈ Metric.ball (m / L) ε ∩ Iio (m / L) := ⟨Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hρ_lt)]
      have : m / L - ε / 2 ≤ ρ₁ := le_max_right _ _; linarith), hρ_lt⟩
    have hltM : inducedPressure m z Φ ρ < M := lt_of_not_ge (hball hmem)
    rw [inducedPressure_def, show m / ρ = d from div_div_cancel₀ hm.ne'] at hltM
    rw [show C = (z - M) / m from rfl, div_lt_iff₀ hm]; linarith
  let B : ℝ := Φ d₁ + |C| * (d₁ - L)
  rcases Metric.mem_nhdsWithin_iff.mp (hΦ_top.eventually (tendsto_atTop.mp tendsto_id (B + 1)))
    with ⟨δ, hδ, hδ_ball⟩
  let d₀ : ℝ := (L + min d₁ (L + δ / 2)) / 2
  have hmin_gt : L < min d₁ (L + δ / 2) := lt_min hd₁ (by linarith)
  have hd₀_gt : L < d₀ := by dsimp [d₀]; linarith
  have hd₀_lt_d₁ : d₀ < d₁ := by
    have : min d₁ (L + δ / 2) ≤ d₁ := min_le_left _ _; dsimp [d₀]; linarith
  have hΦ_ge : B + 1 ≤ Φ d₀ := hδ_ball ⟨Metric.mem_ball.mpr (by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hd₀_gt)]
    have : min d₁ (L + δ / 2) ≤ L + δ / 2 := min_le_right _ _; dsimp [d₀]; linarith), hd₀_gt⟩
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope Φ (deriv Φ) hd₀_lt_d₁
    (hΦ_diff.continuousOn.mono fun _ hx ↦ hd₀_gt.trans_le hx.1)
    (fun _ hx ↦ (hΦ_diff.differentiableAt (isOpen_Ioi.mem_nhds (hd₀_gt.trans hx.1))).hasDerivAt)
  have hc_gt : C < deriv Φ c := hderiv_gt c ⟨hd₀_gt.trans hc.1, hc.2⟩
  rw [hc_eq, lt_div_iff₀ (sub_pos.mpr hd₀_lt_d₁)] at hc_gt
  have := mul_le_mul_of_nonneg_right (neg_abs_le C) (sub_pos.mpr hd₀_lt_d₁).le
  have := mul_le_mul_of_nonneg_left (by linarith : d₁ - d₀ ≤ d₁ - L) (abs_nonneg C)
  dsimp [B] at hΦ_ge; linarith

/-- Full `IsAdmissibleTrafficFluid` verification for `(inducedViscosity m K, inducedPressure m 0 Φ)`
on `(0, m / L)` with interaction density `m / lam`. -/
theorem isAdmissibleTrafficFluid_induced {m L lam : ℝ} {Φ K : ℝ → ℝ} (hm : 0 < m) (hL : 0 < L)
    (hLlam : L < lam) (hΦ_reg : ContDiffOn ℝ 3 Φ (Ioi L)) (hΦ_top : Tendsto Φ (𝓝[>] L) atTop)
    (hΦ_cut : ∀ d ≥ lam, Φ d = 0) (hΦ_mono : ∀ d > L, deriv Φ d ≤ 0)
    (hK_reg : ContDiffOn ℝ 2 K (Ioi L)) (hK_nonneg : ∀ d > L, 0 ≤ K d)
    (hK_cut : ∀ d ≥ lam, K d = 0) :
    IsAdmissibleTrafficFluid (m / L) (m / lam) (inducedViscosity m K) (inducedPressure m 0 Φ) := by
  have hv := inducedViscosity_admissible hm hL hLlam hK_reg hK_nonneg hK_cut
  exact ⟨div_pos hm hL, hv.1, hv.2.1, hv.2.2.1, inducedPressure_contDiffOn hL hΦ_reg,
    fun ρ hρ ↦ ⟨hv.2.2.2.1 ρ hρ, inducedPressure_nonneg hm hL hΦ_mono hρ⟩,
    inducedPressure_limsup_atTop hm hL (hΦ_reg.differentiableOn (by norm_num)) hΦ_top,
    fun ρ hρ ↦ ⟨hv.2.2.2.2 ρ hρ,
      (inducedPressure_eq_zero_on_Ioc_iff hm (hL.trans hLlam) hΦ_cut).mpr rfl ρ hρ⟩⟩

end MicroMacroDictionary

/-! ### 4. Artificial Traffic Fluids with Non-Monotone Viscosity and Pressure -/

section ArtificialFluid

private def posPow (k : ℕ) (u : ℝ) : ℝ :=
  if 0 ≤ u then u ^ k else 0

private lemma posPow_nonneg (k : ℕ) (u : ℝ) : 0 ≤ posPow k u := by
  unfold posPow; split_ifs with h; exacts [pow_nonneg h k, le_rfl]

private lemma posPow_eq_zero_of_nonpos {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : u ≤ 0) :
    posPow k u = 0 := by
  unfold posPow; split_ifs with h
  · rw [le_antisymm hu h]; exact zero_pow (Nat.one_le_iff_ne_zero.mp hk)
  · rfl

private lemma hasDerivAt_posPow_succ {k : ℕ} (hk : 1 ≤ k) (u : ℝ) :
    HasDerivAt (posPow (k + 1)) ((k + 1 : ℝ) * posPow k u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [posPow_eq_zero_of_nonpos hk hu.le, mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hu) fun _ hx ↦
        posPow_eq_zero_of_nonpos (by omega) hx.le)
  · rw [posPow_eq_zero_of_nonpos hk le_rfl, mul_zero, ← hasDerivWithinAt_univ,
      ← Iic_union_Ici (a := (0 : ℝ))]
    refine HasDerivWithinAt.union
      ((hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr
        (fun _ hx ↦ posPow_eq_zero_of_nonpos (by omega) hx)
        (posPow_eq_zero_of_nonpos (by omega) le_rfl)) ?_
    have hp : HasDerivWithinAt (fun x : ℝ ↦ x ^ (k + 1)) ((k + 1 : ℝ) * (0 : ℝ) ^ k) (Ici 0) 0 := by
      simpa using (hasDerivAt_pow (k + 1) (0 : ℝ)).hasDerivWithinAt
    rw [zero_pow (Nat.one_le_iff_ne_zero.mp hk), mul_zero] at hp
    exact hp.congr (fun x (hx : 0 ≤ x) ↦ by simp [posPow, hx]) (by simp [posPow])
  · have hp : HasDerivAt (fun x : ℝ ↦ x ^ (k + 1)) ((k + 1 : ℝ) * u ^ k) u := by
      simpa using hasDerivAt_pow (k + 1) u
    rw [show posPow k u = u ^ k by simp [posPow, hu.le]]
    exact hp.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hu) fun _ (hx : 0 < _) ↦ by
        simp [posPow, hx.le])

private lemma contDiff_posPow : ∀ m : ℕ, ContDiff ℝ m (posPow (m + 1))
  | 0 => by
    rw [Nat.cast_zero, contDiff_zero]
    have heq : posPow 1 = fun u : ℝ ↦ max u 0 := by
      ext u; unfold posPow
      split_ifs with h
      · rw [pow_one, max_eq_left h]
      · rw [max_eq_right (le_of_not_ge h)]
    rw [heq]; exact continuous_id.max continuous_const
  | m + 1 => by
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun u ↦ (hasDerivAt_posPow_succ (by omega) u).differentiableAt, fun h ↦ by simp at h,
      ?_⟩
    have hder : deriv (posPow (m + 2)) = fun u ↦ ((m + 2 : ℕ) : ℝ) * posPow (m + 1) u := by
      ext u; exact_mod_cast (hasDerivAt_posPow_succ (by omega) u).deriv
    rw [hder]; exact contDiff_const.mul (contDiff_posPow m)

/-- Explicit `C^3` admissible microscopic viscosity kernel `K(d) = max(lam - d, 0)^4 * (d - c)^2`
with `c = (L + lam) / 2` that induces a non-monotone macroscopic dynamic viscosity. -/
def artificialFluidKernel (L lam d : ℝ) : ℝ :=
  posPow 4 (lam - d) * (d - (L + lam) / 2) ^ 2

lemma artificialFluidKernel_def (L lam d : ℝ) :
    artificialFluidKernel L lam d =
      (if 0 ≤ lam - d then (lam - d) ^ 4 else 0) * (d - (L + lam) / 2) ^ 2 := by rfl

/-- Explicit `C^3` admissible microscopic repulsive potential `Φ(d)` on `(L, ∞)` whose derivative is
nonpositive everywhere yet vanishes at `c = (L + lam) / 2`, inducing a non-monotone macroscopic
pressure. -/
def artificialFluidPotential (L lam d : ℝ) : ℝ :=
  let c := (L + lam) / 2
  posPow 4 (c - d) / (d - L) +
    posPow 4 (lam - d) *
      ((lam - d) ^ 2 / 6 - 2 * (lam - c) * (lam - d) / 5 + (lam - c) ^ 2 / 4)

lemma artificialFluidPotential_def (L lam d : ℝ) :
    artificialFluidPotential L lam d =
      let c := (L + lam) / 2
      (if 0 ≤ c - d then (c - d) ^ 4 else 0) / (d - L) +
        (if 0 ≤ lam - d then (lam - d) ^ 4 else 0) *
          ((lam - d) ^ 2 / 6 - 2 * (lam - c) * (lam - d) / 5 + (lam - c) ^ 2 / 4) := by rfl

private lemma quad_factor_nonneg (u δ : ℝ) :
    0 ≤ u ^ 2 / 6 - 2 * δ * u / 5 + δ ^ 2 / 4 := by
  have hid : u ^ 2 / 6 - 2 * δ * u / 5 + δ ^ 2 / 4 =
      (1 / 6) * (u - 6 * δ / 5) ^ 2 + (1 / 100) * δ ^ 2 := by ring
  rw [hid]; positivity

private lemma hasDerivAt_posPow4_sub (a d : ℝ) :
    HasDerivAt (fun x ↦ posPow 4 (a - x)) (-(4 * posPow 3 (a - d))) d := by
  have hin : HasDerivAt (fun x ↦ a - x) (-1) d :=
    ((hasDerivAt_const d a).sub (hasDerivAt_id' d)).congr_deriv (by ring)
  exact ((hasDerivAt_posPow_succ (k := 3) (by omega) (a - d)).comp d hin).congr_deriv (by ring)

private lemma deriv_artificialFluidPotential {L lam d : ℝ} (hd : L < d) :
    deriv (artificialFluidPotential L lam) d =
      (-(posPow 3 ((L + lam) / 2 - d) * (4 * (d - L) + ((L + lam) / 2 - d)))) / (d - L) ^ 2 -
        posPow 3 (lam - d) * ((L + lam) / 2 - d) ^ 2 := by
  set c : ℝ := (L + lam) / 2
  have hd_sub : d - L ≠ 0 := (sub_pos.mpr hd).ne'
  have hdiv : HasDerivAt (fun x ↦ posPow 4 (c - x) / (x - L))
      ((-(posPow 3 (c - d) * (4 * (d - L) + (c - d)))) / (d - L) ^ 2) d :=
    ((hasDerivAt_posPow4_sub c d).div ((hasDerivAt_id' d).sub_const L) hd_sub).congr_deriv
      (by unfold posPow; split_ifs <;> ring)
  set δ : ℝ := lam - c
  let q : ℝ → ℝ := fun x ↦ (lam - x) ^ 2 / 6 - 2 * δ * (lam - x) / 5 + δ ^ 2 / 4
  have hin : HasDerivAt (fun x ↦ lam - x) (-1) d :=
    ((hasDerivAt_const d lam).sub (hasDerivAt_id' d)).congr_deriv (by ring)
  have hq : HasDerivAt q (-(lam - d) / 3 + 2 * δ / 5) d := by
    have h1 : HasDerivAt (fun x ↦ (lam - x) ^ 2 / 6) (((2 : ℕ) * (lam - d) ^ 1 * (-1)) / 6) d :=
      (hin.pow 2).div_const 6
    have h2 : HasDerivAt (fun x ↦ 2 * δ * (lam - x) / 5) ((2 * δ * (-1)) / 5) d :=
      (hin.const_mul (2 * δ)).div_const 5
    exact ((h1.sub h2).add_const (δ ^ 2 / 4)).congr_deriv (by push_cast; ring)
  have hmul : HasDerivAt (fun x ↦ posPow 4 (lam - x) * q x)
      (-(posPow 3 (lam - d) * (c - d) ^ 2)) d :=
    ((hasDerivAt_posPow4_sub lam d).mul hq).congr_deriv
      (by dsimp [q, δ]; unfold posPow; split_ifs <;> ring)
  have htot : HasDerivAt (artificialFluidPotential L lam)
      ((-(posPow 3 (c - d) * (4 * (d - L) + (c - d)))) / (d - L) ^ 2 -
        posPow 3 (lam - d) * (c - d) ^ 2) d :=
    (hdiv.add hmul).congr_deriv (by ring)
  exact htot.deriv

/-- Regularity, positivity, cutoff, blow-up, and nonpositive-slope properties of
`artificialFluidPotential` and `artificialFluidKernel` whenever `L < lam`. -/
theorem artificialFluid_microscopic_admissible {L lam : ℝ} (hLlam : L < lam) :
    ContDiffOn ℝ 3 (artificialFluidPotential L lam) (Ioi L) ∧
    (∀ d > L, 0 ≤ artificialFluidPotential L lam d) ∧
    Tendsto (artificialFluidPotential L lam) (𝓝[>] L) atTop ∧
    (∀ d ≥ lam, artificialFluidPotential L lam d = 0) ∧
    (∀ d > L, deriv (artificialFluidPotential L lam) d ≤ 0) ∧
    ContDiffOn ℝ 2 (artificialFluidKernel L lam) (Ioi L) ∧
    (∀ d > L, 0 ≤ artificialFluidKernel L lam d) ∧
    (∀ d ≥ lam, artificialFluidKernel L lam d = 0) := by
  let c : ℝ := (L + lam) / 2
  have hcL : L < c := by dsimp [c]; linarith
  have hp4 : ContDiff ℝ 3 (posPow 4) := contDiff_posPow 3
  have hlin : ∀ a : ℝ, ContDiff ℝ 3 (fun d : ℝ ↦ a - d) := fun _ ↦ by fun_prop
  have hq_smooth : ContDiff ℝ 3 (fun d : ℝ ↦
      (lam - d) ^ 2 / 6 - 2 * (lam - c) * (lam - d) / 5 + (lam - c) ^ 2 / 4) := by fun_prop
  have hK_smooth : ContDiff ℝ 3 (artificialFluidKernel L lam) :=
    (hp4.comp (hlin lam)).mul (by fun_prop : ContDiff ℝ 3 (fun d : ℝ ↦ (d - c) ^ 2))
  refine ⟨?_, ?_, ?_, ?_, ?_, (hK_smooth.of_le (by norm_num)).contDiffOn,
    fun _ _ ↦ mul_nonneg (posPow_nonneg 4 _) (sq_nonneg _), fun d hd ↦ ?_⟩
  · refine ContDiffOn.add
      (((hp4.comp (hlin c)).contDiffOn).div
        (by fun_prop : ContDiffOn ℝ 3 (fun d : ℝ ↦ d - L) (Ioi L))
        fun d (hd : L < d) ↦ (sub_pos.mpr hd).ne')
      (((hp4.comp (hlin lam)).mul hq_smooth).contDiffOn)
  · intro d hd
    exact add_nonneg (div_nonneg (posPow_nonneg 4 _) (sub_pos.mpr hd).le)
      (mul_nonneg (posPow_nonneg 4 _) (quad_factor_nonneg _ _))
  · rw [tendsto_atTop]; intro M
    let δ₀ : ℝ := (c - L) / 2
    have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; linarith
    let δ : ℝ := if M ≤ 0 then δ₀ else min δ₀ (δ₀ ^ 4 / M)
    have hδ_pos : 0 < δ := by
      dsimp [δ]; split_ifs with hM
      exacts [hδ₀, lt_min hδ₀ (div_pos (pow_pos hδ₀ 4) (lt_of_not_ge hM))]
    refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ_pos, fun d hd ↦ ?_⟩
    have hd_gt : L < d := hd.2
    have hd_lt_δ : d - L < δ := by
      have := Metric.mem_ball.mp hd.1
      rwa [Real.dist_eq, abs_of_pos (sub_pos.mpr hd_gt)] at this
    have hδ_le : δ ≤ δ₀ := by dsimp [δ]; split_ifs with hM; exacts [le_rfl, min_le_left _ _]
    have hc_sub : δ₀ ≤ c - d := by dsimp [δ₀] at *; linarith
    have hterm1 : δ₀ ^ 4 / (d - L) ≤ artificialFluidPotential L lam d := by
      have hpow : δ₀ ^ 4 ≤ posPow 4 (c - d) := by
        unfold posPow; rw [ite_eq_left_iff.mpr fun h ↦ absurd (hδ₀.le.trans hc_sub) h]
        exact pow_le_pow_left₀ hδ₀.le hc_sub 4
      exact (div_le_div_of_nonneg_right hpow (sub_pos.mpr hd_gt).le).trans
        (le_add_of_nonneg_right (mul_nonneg (posPow_nonneg 4 _) (quad_factor_nonneg _ _)))
    by_cases hM : M ≤ 0
    · exact hM.trans ((div_nonneg (pow_nonneg hδ₀.le 4) (sub_pos.mpr hd_gt).le).trans hterm1)
    · have hM_pos : 0 < M := lt_of_not_ge hM
      have hδ_bound : d - L < δ₀ ^ 4 / M := hd_lt_δ.trans_le (by
        dsimp [δ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hM]; exact min_le_right _ _)
      have hM_le : M ≤ δ₀ ^ 4 / (d - L) := by
        rw [le_div_iff₀ (sub_pos.mpr hd_gt)]; have := (lt_div_iff₀ hM_pos).mp hδ_bound; linarith
      exact hM_le.trans hterm1
  · intro d hd
    change posPow 4 (c - d) / (d - L) + posPow 4 (lam - d) * _ = 0
    rw [posPow_eq_zero_of_nonpos (by omega) (by dsimp [c]; linarith),
      posPow_eq_zero_of_nonpos (by omega) (by linarith)]; ring
  · intro d hd; rw [deriv_artificialFluidPotential hd]
    change (-(posPow 3 (c - d) * (4 * (d - L) + (c - d)))) / (d - L) ^ 2 -
      posPow 3 (lam - d) * (c - d) ^ 2 ≤ 0
    have h1 : 0 ≤ posPow 3 (c - d) * (4 * (d - L) + (c - d)) := by
      unfold posPow; split_ifs with hc_nonneg
      · exact mul_nonneg (pow_nonneg hc_nonneg 3) (by linarith)
      · simp
    have := mul_nonneg (posPow_nonneg 3 (lam - d)) (sq_nonneg (c - d))
    have := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h1) (sq_nonneg (d - L))
    linarith
  · rw [artificialFluidKernel, posPow_eq_zero_of_nonpos (by omega) (by linarith), zero_mul]

/-- When `0 < L < lam < 2 * L`, `(artificialFluidPotential L lam, artificialFluidKernel L lam)`
satisfies all microscopic scaling conditions of `SatisfiesAssumptionHKernels`. -/
theorem satisfiesAssumptionHKernels_artificialFluid {L lam : ℝ} (hL : 0 < L) (hLlam : L < lam)
    (hlam2L : lam < 2 * L) :
    SatisfiesAssumptionHKernels L lam (artificialFluidPotential L lam)
      (artificialFluidKernel L lam) := by
  have hadm := artificialFluid_microscopic_admissible hLlam
  exact ⟨hL, hLlam, hlam2L, hadm.1.of_le (by norm_num), hadm.2.1, hadm.2.2.1, hadm.2.2.2.1,
    hadm.2.2.2.2.2.1.of_le (by norm_num), hadm.2.2.2.2.2.2.1, hadm.2.2.2.2.2.2.2⟩

/-- Existence of engineered artificial traffic fluids: for any `m > 0` and `0 < L < lam`,
`artificialFluidKernel L lam` and `artificialFluidPotential L lam` induce a genuine
`IsAdmissibleTrafficFluid (m / L) (m / lam)` whose dynamic viscosity `μ` and pressure `P` are
neither monotone non-decreasing nor monotone non-increasing on `(0, m / L)`. -/
theorem artificialFluid_nonmonotone {m L lam : ℝ} (hm : 0 < m) (hL : 0 < L) (hLlam : L < lam) :
    let μ := inducedViscosity m (artificialFluidKernel L lam)
    let P := inducedPressure m 0 (artificialFluidPotential L lam)
    IsAdmissibleTrafficFluid (m / L) (m / lam) μ P ∧
      ¬ MonotoneOn μ (Ioo 0 (m / L)) ∧ ¬ AntitoneOn μ (Ioo 0 (m / L)) ∧
      ¬ MonotoneOn P (Ioo 0 (m / L)) ∧ ¬ AntitoneOn P (Ioo 0 (m / L)) := by
  intro μ P
  have hadm := artificialFluid_microscopic_admissible hLlam
  have hFluid : IsAdmissibleTrafficFluid (m / L) (m / lam) μ P :=
    isAdmissibleTrafficFluid_induced hm hL hLlam hadm.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
      hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2
  set c : ℝ := (L + lam) / 2; set d₁ : ℝ := (c + lam) / 2
  have hc_gt : L < c := by dsimp [c]; linarith
  have hc_lt : c < lam := by dsimp [c]; linarith
  have hd₁_gt : c < d₁ := by dsimp [d₁]; linarith
  have hd₁_lt : d₁ < lam := by dsimp [d₁]; linarith
  have hc_pos : 0 < c := hL.trans hc_gt
  have hd₁_pos : 0 < d₁ := hc_pos.trans hd₁_gt
  have hlam_pos : 0 < lam := hc_pos.trans hc_lt
  let ρ₀ : ℝ := m / lam; let ρ₁ : ℝ := m / d₁; let ρ₂ : ℝ := m / c
  have hρ₀_lt_ρ₁ : ρ₀ < ρ₁ := div_lt_div_of_pos_left hm hd₁_pos hd₁_lt
  have hρ₁_lt_ρ₂ : ρ₁ < ρ₂ := div_lt_div_of_pos_left hm hc_pos hd₁_gt
  have hρ₀_mem : ρ₀ ∈ Ioo 0 (m / L) := ⟨div_pos hm hlam_pos, div_lt_div_of_pos_left hm hL hLlam⟩
  have hρ₁_mem : ρ₁ ∈ Ioo 0 (m / L) :=
    ⟨div_pos hm hd₁_pos, div_lt_div_of_pos_left hm hL (hc_gt.trans hd₁_gt)⟩
  have hρ₂_mem : ρ₂ ∈ Ioo 0 (m / L) := ⟨div_pos hm hc_pos, div_lt_div_of_pos_left hm hL hc_gt⟩
  have hμ₀ : μ ρ₀ = 0 := hFluid.μ_eq_zero_of_mem_Ioc ⟨div_pos hm hlam_pos, le_rfl⟩
  have hP₀ : P ρ₀ = 0 := hFluid.P_eq_zero_of_mem_Ioc ⟨div_pos hm hlam_pos, le_rfl⟩
  have hμ₂ : μ ρ₂ = 0 := by
    dsimp [μ, ρ₂]; rw [inducedViscosity_def, div_div_cancel₀ hm.ne', artificialFluidKernel]
    change (m ^ 2 / (m / c)) * (posPow 4 (lam - c) * (c - c) ^ 2) = 0; ring
  have hP₂ : P ρ₂ = 0 := by
    dsimp [P, ρ₂]; rw [inducedPressure_def, div_div_cancel₀ hm.ne',
      deriv_artificialFluidPotential hc_gt, sub_self, posPow_eq_zero_of_nonpos (by omega) le_rfl]
    ring
  have hμ₁ : 0 < μ ρ₁ := by
    dsimp [μ, ρ₁]; rw [inducedViscosity_def, div_div_cancel₀ hm.ne', artificialFluidKernel]
    have hp : posPow 4 (lam - d₁) = (lam - d₁) ^ 4 := by
      unfold posPow; exact ite_eq_left_iff.mpr fun h ↦ absurd (sub_pos.mpr hd₁_lt).le h
    change 0 < (m ^ 2 / (m / d₁)) * (posPow 4 (lam - d₁) * (d₁ - c) ^ 2); rw [hp]
    exact mul_pos (div_pos (sq_pos_of_pos hm) (div_pos hm hd₁_pos))
      (mul_pos (pow_pos (sub_pos.mpr hd₁_lt) 4) (sq_pos_of_pos (sub_pos.mpr hd₁_gt)))
  have hP₁ : 0 < P ρ₁ := by
    dsimp [P, ρ₁]; rw [inducedPressure_def, div_div_cancel₀ hm.ne',
      deriv_artificialFluidPotential (hc_gt.trans hd₁_gt),
      posPow_eq_zero_of_nonpos (by omega) (by linarith : c - d₁ ≤ 0)]
    have hp : posPow 3 (lam - d₁) = (lam - d₁) ^ 3 := by
      unfold posPow; exact ite_eq_left_iff.mpr fun h ↦ absurd (sub_pos.mpr hd₁_lt).le h
    rw [hp, show 0 - m * (-(0 * (4 * (d₁ - L) + (c - d₁))) / (d₁ - L) ^ 2 -
        (lam - d₁) ^ 3 * (c - d₁) ^ 2) = m * ((lam - d₁) ^ 3 * (c - d₁) ^ 2) by ring]
    exact mul_pos hm (mul_pos (pow_pos (sub_pos.mpr hd₁_lt) 3)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hd₁_gt.ne)))
  exact ⟨hFluid,
    fun hmono ↦ by have := hmono hρ₁_mem hρ₂_mem hρ₁_lt_ρ₂.le; linarith,
    fun hanti ↦ by have := hanti hρ₀_mem hρ₁_mem hρ₀_lt_ρ₁.le; linarith,
    fun hmono ↦ by have := hmono hρ₁_mem hρ₂_mem hρ₁_lt_ρ₂.le; linarith,
    fun hanti ↦ by have := hanti hρ₀_mem hρ₁_mem hρ₀_lt_ρ₁.le; linarith⟩

end ArtificialFluid

end Papers.arxiv_2203_02788
