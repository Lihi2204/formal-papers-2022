module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Anil Alan,
   Adam K. Kiss, Aaron D. Ames, and Gábor Orosz, "Input-to-State Safety with Input Delay in
   Longitudinal Vehicle Control", arXiv:2205.14567 (v1), https://arxiv.org/abs/2205.14567.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.NagumoViability
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Preliminaries for Input-to-State Safety with Input Delay

Foundational definitions and calculus lemmas for `arXiv:2205.14567v1` (*Input-to-State Safety with
Input Delay in Longitudinal Vehicle Control*):

1. **Extended class-$\mathcal{K}_\infty$ comparison functions (`IsExtendedClassKInf`)**:
   continuous strictly increasing functions $\alpha : \mathbb{R} \to \mathbb{R}$ with
   $\alpha(0) = 0$ and $\lim_{r \to \pm\infty} \alpha(r) = \pm\infty$, their global order
   isomorphism `IsExtendedClassKInf.orderIso` and inverse `IsExtendedClassKInf.invFun` via the
   intermediate value theorem, derivative nonnegativity, and separation from $\mathcal{K}_\infty$.
2. **State/input Euclidean spaces, safe sets, and Lie derivatives**:
   `State`, `Input`, `safeSet`, `lieDerivF`, `lieDerivG`, `lieDerivGTranspose`, `barrierDeriv`,
   `supBarrierDeriv` (in `EReal` to avoid `Real.sSup` unbounded-range defaults), and Cauchy–Schwarz
   / Riesz duality identities.
3. **Carathéodory trajectories, chain rules, and scalar comparison**:
   `IsCaratheodorySol` (integral equation on `[0, ∞)`), classical and AC constructors, time-shift
   invariance, the `C^1`-along-AC chain rule `IsCaratheodorySol.comp_integral_eq_sub`,
   last-exit-time nonnegativity `nonneg_of_last_exit_integral_nonneg`, and global Lipschitz
   radial-cutoff helpers for Nagumo viability.

## Main declarations

- `Papers.arxiv_2205_14567.IsExtendedClassKInf`,
  `Papers.arxiv_2205_14567.IsExtendedClassKInf.invFun`,
  `Papers.arxiv_2205_14567.IsExtendedClassKInf.isExtendedClassKInf_invFun`,
  `Papers.arxiv_2205_14567.isExtendedClassKInf_smul_id`,
  `Papers.arxiv_2205_14567.not_isExtendedClassKInf_exp_sub_one`.
- `Papers.arxiv_2205_14567.State`, `Papers.arxiv_2205_14567.Input`,
  `Papers.arxiv_2205_14567.safeSet`, `Papers.arxiv_2205_14567.lieDerivF`,
  `Papers.arxiv_2205_14567.lieDerivG`, `Papers.arxiv_2205_14567.lieDerivGTranspose`,
  `Papers.arxiv_2205_14567.barrierDeriv`, `Papers.arxiv_2205_14567.supBarrierDeriv`,
  `Papers.arxiv_2205_14567.coe_lt_supBarrierDeriv_iff`.
- `Papers.arxiv_2205_14567.IsCaratheodorySol`,
  `Papers.arxiv_2205_14567.IsCaratheodorySol.of_hasDerivWithinAt`,
  `Papers.arxiv_2205_14567.IsCaratheodorySol.comp_integral_eq_sub`,
  `Papers.arxiv_2205_14567.nonneg_of_last_exit_integral_nonneg`,
  `Papers.arxiv_2205_14567.exists_lipschitzWith_radialCutoffField`.

## Source correspondence

- `tds2022.tex`, Section 3.1:
  Eq. `(6)`, Eq. `(7)`, and Footnote 1 (`\Keinf`).

## Formalization Notes

None.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2205_14567

/-! ## 1. Extended Class-$\mathcal{K}_\infty$ Comparison Functions -/

section ExtendedClassKInf

/-- Extended class-$\mathcal{K}_\infty$ ($\mathcal{K}_{\infty}^{\rm e}$): continuous, vanishing at
`0`, strictly increasing on `ℝ`, and diverging to `±∞` at `±∞`. -/
def IsExtendedClassKInf (α : ℝ → ℝ) : Prop :=
  Continuous α ∧ α 0 = 0 ∧ StrictMono α ∧
    Tendsto α atTop atTop ∧ Tendsto α atBot atBot

/-- Definitional unfolding of `IsExtendedClassKInf`. -/
theorem isExtendedClassKInf_def (α : ℝ → ℝ) :
    IsExtendedClassKInf α = (Continuous α ∧ α 0 = 0 ∧ StrictMono α ∧
      Tendsto α atTop atTop ∧ Tendsto α atBot atBot) := by rfl

@[simp, grind =]
theorem isExtendedClassKInf_iff {α : ℝ → ℝ} :
    IsExtendedClassKInf α ↔ Continuous α ∧ α 0 = 0 ∧ StrictMono α ∧
      Tendsto α atTop atTop ∧ Tendsto α atBot atBot := by rfl

namespace IsExtendedClassKInf

variable {α : ℝ → ℝ}

theorem continuous (hα : IsExtendedClassKInf α) : Continuous α := hα.1
theorem map_zero (hα : IsExtendedClassKInf α) : α 0 = 0 := hα.2.1
theorem strictMono (hα : IsExtendedClassKInf α) : StrictMono α := hα.2.2.1
theorem tendsto_atTop (hα : IsExtendedClassKInf α) : Tendsto α atTop atTop := hα.2.2.2.1
theorem tendsto_atBot (hα : IsExtendedClassKInf α) : Tendsto α atBot atBot := hα.2.2.2.2

/-- Every extended class-$\mathcal{K}_\infty$ function restricts to an `ODE.IsClassKInf`
function. -/
theorem isClassKInf (hα : IsExtendedClassKInf α) : ODE.IsClassKInf α :=
  ⟨⟨hα.continuous.continuousOn, hα.map_zero, hα.strictMono.strictMonoOn _⟩, hα.tendsto_atTop⟩

theorem le_iff (hα : IsExtendedClassKInf α) {r₁ r₂ : ℝ} : α r₁ ≤ α r₂ ↔ r₁ ≤ r₂ :=
  hα.strictMono.le_iff_le

theorem lt_iff (hα : IsExtendedClassKInf α) {r₁ r₂ : ℝ} : α r₁ < α r₂ ↔ r₁ < r₂ :=
  hα.strictMono.lt_iff_lt

theorem nonneg_iff (hα : IsExtendedClassKInf α) {r : ℝ} : 0 ≤ α r ↔ 0 ≤ r := by
  simpa only [hα.map_zero] using hα.le_iff (r₁ := 0) (r₂ := r)

theorem pos_iff (hα : IsExtendedClassKInf α) {r : ℝ} : 0 < α r ↔ 0 < r := by
  simpa only [hα.map_zero] using hα.lt_iff (r₁ := 0) (r₂ := r)

theorem nonpos_iff (hα : IsExtendedClassKInf α) {r : ℝ} : α r ≤ 0 ↔ r ≤ 0 := by
  simpa only [hα.map_zero] using hα.le_iff (r₁ := r) (r₂ := 0)

theorem neg_iff (hα : IsExtendedClassKInf α) {r : ℝ} : α r < 0 ↔ r < 0 := by
  simpa only [hα.map_zero] using hα.lt_iff (r₁ := r) (r₂ := 0)

/-- Every extended class-$\mathcal{K}_\infty$ function is surjective onto `ℝ` by the intermediate
value theorem. -/
theorem surjective (hα : IsExtendedClassKInf α) : Surjective α := by
  intro y
  obtain ⟨b, hb⟩ := (hα.tendsto_atTop.eventually_ge_atTop y).exists
  obtain ⟨a, ha⟩ := (hα.tendsto_atBot.eventually_le_atBot y).exists
  let m : ℝ := min a b
  let M : ℝ := max a b
  have hmM : m ≤ M := le_trans (min_le_left a b) (le_max_left a b)
  have hma : α m ≤ y := (hα.strictMono.monotone (min_le_left a b)).trans ha
  have hbM : y ≤ α M := hb.trans (hα.strictMono.monotone (le_max_right a b))
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hmM hα.continuous.continuousOn ⟨hma, hbM⟩
  exact ⟨x, hx⟩

/-- Order isomorphism `ℝ ≃o ℝ` associated with an extended class-$\mathcal{K}_\infty$ function. -/
noncomputable def orderIso (hα : IsExtendedClassKInf α) : ℝ ≃o ℝ :=
  hα.strictMono.orderIsoOfSurjective α hα.surjective

/-- Global inverse $\alpha^{-1} : \mathbb{R} \to \mathbb{R}$ of an extended
class-$\mathcal{K}_\infty$ function. -/
noncomputable def invFun (hα : IsExtendedClassKInf α) : ℝ → ℝ :=
  hα.orderIso.symm

theorem invFun_def (hα : IsExtendedClassKInf α) :
    hα.invFun = hα.orderIso.symm := by rfl

theorem apply_invFun (hα : IsExtendedClassKInf α) (y : ℝ) : α (hα.invFun y) = y :=
  hα.orderIso.apply_symm_apply y

theorem invFun_apply (hα : IsExtendedClassKInf α) (x : ℝ) : hα.invFun (α x) = x :=
  hα.orderIso.symm_apply_apply x

@[simp]
theorem invFun_zero (hα : IsExtendedClassKInf α) : hα.invFun 0 = 0 := by
  simpa only [hα.map_zero] using hα.invFun_apply 0

theorem strictMono_invFun (hα : IsExtendedClassKInf α) : StrictMono hα.invFun :=
  hα.orderIso.symm.strictMono

theorem continuous_invFun (hα : IsExtendedClassKInf α) : Continuous hα.invFun :=
  hα.orderIso.symm.continuous

/-- The inverse $\alpha^{-1}$ of an extended class-$\mathcal{K}_\infty$ function belongs to
$\mathcal{K}_{\infty}^{\rm e}$. -/
theorem isExtendedClassKInf_invFun (hα : IsExtendedClassKInf α) :
    IsExtendedClassKInf hα.invFun :=
  ⟨hα.continuous_invFun, hα.invFun_zero, hα.strictMono_invFun,
    hα.orderIso.symm.tendsto_atTop, hα.orderIso.symm.tendsto_atBot⟩

/-- Where $\alpha^{-1}$ is differentiable, its derivative is nonnegative. -/
theorem deriv_invFun_nonneg (hα : IsExtendedClassKInf α) {y d : ℝ}
    (hd : HasDerivAt hα.invFun d y) : 0 ≤ d := by
  rw [← hd.deriv]
  exact hα.strictMono_invFun.monotone.deriv_nonneg

end IsExtendedClassKInf

/-- Positive linear gains `r ↦ c * r` (`0 < c`) belong to $\mathcal{K}_{\infty}^{\rm e}$. -/
theorem isExtendedClassKInf_smul_id {c : ℝ} (hc : 0 < c) :
    IsExtendedClassKInf (fun r : ℝ ↦ c * r) :=
  ⟨continuous_const.mul continuous_id, mul_zero c,
    fun _ _ h ↦ mul_lt_mul_of_pos_left h hc,
    Tendsto.const_mul_atTop hc tendsto_id,
    Tendsto.const_mul_atBot hc tendsto_id⟩

/-- Negative witness separating $\mathcal{K}_\infty$ from $\mathcal{K}_{\infty}^{\rm e}$:
`r ↦ Real.exp r - 1` belongs to `ODE.IsClassKInf` yet fails `IsExtendedClassKInf`. -/
theorem not_isExtendedClassKInf_exp_sub_one :
    ODE.IsClassKInf (fun r : ℝ ↦ Real.exp r - 1) ∧
      ¬ IsExtendedClassKInf (fun r : ℝ ↦ Real.exp r - 1) := by
  refine ⟨⟨⟨(Real.continuous_exp.sub continuous_const).continuousOn, by simp,
    fun _ _ _ _ h ↦ sub_lt_sub_right (Real.exp_lt_exp.mpr h) 1⟩,
    tendsto_atTop_add_const_right atTop (-1) Real.tendsto_exp_atTop⟩, fun h ↦ ?_⟩
  have hlim : Tendsto (fun r : ℝ ↦ Real.exp r - 1) atBot (𝓝 (-1)) := by
    simpa only [zero_sub] using Real.tendsto_exp_atBot.sub_const 1
  exact not_tendsto_nhds_of_tendsto_atBot h.tendsto_atBot (-1) hlim

end ExtendedClassKInf

/-! ## 2. State/Input Spaces, Safe Sets, and Lie Derivatives -/

section LieDerivatives

/-- Euclidean state space $\mathbb{R}^n$. -/
abbrev State (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Euclidean control input space $\mathbb{R}^m$. -/
abbrev Input (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- Safe set $S = \{x \mid h(x) \ge 0\}$ induced by a scalar barrier function `h`. -/
def safeSet {E : Type*} (h : E → ℝ) : Set E := {x | 0 ≤ h x}

/-- Definitional unfolding of `safeSet`. -/
theorem safeSet_def {E : Type*} (h : E → ℝ) : safeSet h = {x | 0 ≤ h x} := by rfl

@[simp, grind =]
theorem mem_safeSet_iff {E : Type*} {h : E → ℝ} {x : E} : x ∈ safeSet h ↔ 0 ≤ h x := by rfl

/-- For continuous `h`, `safeSet h` is closed. -/
theorem isClosed_safeSet {E : Type*} [TopologicalSpace E] {h : E → ℝ} (hh : Continuous h) :
    IsClosed (safeSet h) :=
  isClosed_Ici.preimage hh

/-- Lie derivative $L_f h(t, x) = \nabla h(x) f(t, x)$ along the drift field `f`. -/
noncomputable def lieDerivF {n : ℕ} (h : State n → ℝ) (f : ℝ → State n → State n)
    (t : ℝ) (x : State n) : ℝ :=
  fderiv ℝ h x (f t x)

/-- Lie derivative $L_g h(t, x) = \nabla h(x) g(t, x)$ along the input operator `g`. -/
noncomputable def lieDerivG {n m : ℕ} (h : State n → ℝ)
    (g : ℝ → State n → (Input m →L[ℝ] State n)) (t : ℝ) (x : State n) : Input m →L[ℝ] ℝ :=
  (fderiv ℝ h x).comp (g t x)

/-- Riesz dual transpose $L_g h^\top(t, x) \in \mathbb{R}^m$ of the covector $L_g h(t, x)$. -/
noncomputable def lieDerivGTranspose {n m : ℕ} (h : State n → ℝ)
    (g : ℝ → State n → (Input m →L[ℝ] State n)) (t : ℝ) (x : State n) : Input m :=
  (InnerProductSpace.toDual ℝ (Input m)).symm (lieDerivG h g t x)

/-- Time derivative of `h` along the control-affine dynamics:
$\dot{h}(t, x, u) = L_f h(t, x) + L_g h(t, x) u$. -/
noncomputable def barrierDeriv {n m : ℕ} (h : State n → ℝ)
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (t : ℝ) (x : State n) (u : Input m) : ℝ :=
  lieDerivF h f t x + lieDerivG h g t x u

/-- Extended-real supremum $\sup_{u \in \mathbb{R}^m} \dot{h}(t, x, u)$ in `EReal`, avoiding
`Real.sSup` unbounded-range defaults when $L_g h(t, x) \neq 0$. -/
noncomputable def supBarrierDeriv {n m : ℕ} (h : State n → ℝ)
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (t : ℝ) (x : State n) : EReal :=
  ⨆ u : Input m, (barrierDeriv h f g t x u : EReal)

theorem lieDerivF_def {n : ℕ} (h : State n → ℝ) (f : ℝ → State n → State n)
    (t : ℝ) (x : State n) : lieDerivF h f t x = fderiv ℝ h x (f t x) := by rfl

theorem lieDerivG_def {n m : ℕ} (h : State n → ℝ)
    (g : ℝ → State n → (Input m →L[ℝ] State n)) (t : ℝ) (x : State n) :
    lieDerivG h g t x = (fderiv ℝ h x).comp (g t x) := by rfl

theorem lieDerivGTranspose_def {n m : ℕ} (h : State n → ℝ)
    (g : ℝ → State n → (Input m →L[ℝ] State n)) (t : ℝ) (x : State n) :
    lieDerivGTranspose h g t x =
      (InnerProductSpace.toDual ℝ (Input m)).symm (lieDerivG h g t x) := by rfl

theorem barrierDeriv_def {n m : ℕ} (h : State n → ℝ)
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (t : ℝ) (x : State n) (u : Input m) :
    barrierDeriv h f g t x u = lieDerivF h f t x + lieDerivG h g t x u := by rfl

theorem supBarrierDeriv_def {n m : ℕ} (h : State n → ℝ)
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (t : ℝ) (x : State n) :
    supBarrierDeriv h f g t x = ⨆ u : Input m, (barrierDeriv h f g t x u : EReal) := by rfl

@[simp, grind =]
theorem lieDerivG_apply {n m : ℕ} (h : State n → ℝ)
    (g : ℝ → State n → (Input m →L[ℝ] State n)) (t : ℝ) (x : State n) (u : Input m) :
    lieDerivG h g t x u = fderiv ℝ h x (g t x u) := by rfl

@[simp, grind =]
theorem barrierDeriv_apply {n m : ℕ} (h : State n → ℝ)
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (t : ℝ) (x : State n) (u : Input m) :
    barrierDeriv h f g t x u = lieDerivF h f t x + lieDerivG h g t x u := by rfl

theorem barrierDeriv_eq_fderiv {n m : ℕ} (h : State n → ℝ)
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (t : ℝ) (x : State n) (u : Input m) :
    barrierDeriv h f g t x u = fderiv ℝ h x (f t x + g t x u) := by
  rw [barrierDeriv_apply, lieDerivF_def, lieDerivG_apply, map_add]

theorem barrierDeriv_add_right {n m : ℕ} (h : State n → ℝ)
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (t : ℝ) (x : State n) (u d : Input m) :
    barrierDeriv h f g t x (u + d) = barrierDeriv h f g t x u + lieDerivG h g t x d := by
  simp only [barrierDeriv_apply, map_add]; ring

theorem lieDerivG_eq_inner {n m : ℕ} (h : State n → ℝ)
    (g : ℝ → State n → (Input m →L[ℝ] State n)) (t : ℝ) (x : State n) (u : Input m) :
    lieDerivG h g t x u = @inner ℝ _ _ (lieDerivGTranspose h g t x) u := by
  rw [lieDerivGTranspose_def, InnerProductSpace.toDual_symm_apply]

@[simp, grind =]
theorem norm_lieDerivGTranspose {n m : ℕ} (h : State n → ℝ)
    (g : ℝ → State n → (Input m →L[ℝ] State n)) (t : ℝ) (x : State n) :
    ‖lieDerivGTranspose h g t x‖ = ‖lieDerivG h g t x‖ := by
  rw [lieDerivGTranspose_def, LinearIsometryEquiv.norm_map]

@[grind =]
theorem lieDerivG_lieDerivGTranspose {n m : ℕ} (h : State n → ℝ)
    (g : ℝ → State n → (Input m →L[ℝ] State n)) (t : ℝ) (x : State n) :
    lieDerivG h g t x (lieDerivGTranspose h g t x) = ‖lieDerivG h g t x‖ ^ 2 := by
  rw [lieDerivG_eq_inner, real_inner_self_eq_norm_sq, norm_lieDerivGTranspose]

theorem abs_lieDerivG_le_norm_mul {n m : ℕ} (h : State n → ℝ)
    (g : ℝ → State n → (Input m →L[ℝ] State n)) (t : ℝ) (x : State n) (d : Input m) :
    |lieDerivG h g t x d| ≤ ‖lieDerivG h g t x‖ * ‖d‖ :=
  (lieDerivG h g t x).le_opNorm d

@[simp, grind =]
theorem coe_lt_supBarrierDeriv_iff {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {t : ℝ} {x : State n} {c : ℝ} :
    ((c : ℝ) : EReal) < supBarrierDeriv h f g t x ↔ ∃ u, c < barrierDeriv h f g t x u := by
  simp only [supBarrierDeriv_def, lt_iSup_iff, EReal.coe_lt_coe_iff]

/-- When `0 < sup_u \dot{h}(t, x, u)`, `fderiv ℝ h x` has a strictly positive direction. -/
theorem exists_dir_pos_of_zero_lt_supBarrierDeriv {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {t : ℝ} {x : State n}
    (hsup : ((0 : ℝ) : EReal) < supBarrierDeriv h f g t x) :
    ∃ w : State n, 0 < fderiv ℝ h x w := by
  obtain ⟨u, hu⟩ := coe_lt_supBarrierDeriv_iff.mp hsup
  exact ⟨f t x + g t x u, by rw [← barrierDeriv_eq_fderiv]; exact hu⟩

/-- Algebraic characterization of `c < sup_u \dot{h}(t, x, u)`: either `L_g h(t, x) ≠ 0` (so
the supremum is `+∞`) or `c < L_f h(t, x)`. -/
theorem coe_lt_supBarrierDeriv_iff_ne_zero_or {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {t : ℝ} {x : State n} {c : ℝ} :
    ((c : ℝ) : EReal) < supBarrierDeriv h f g t x ↔
      lieDerivG h g t x ≠ 0 ∨ c < lieDerivF h f t x := by
  rw [coe_lt_supBarrierDeriv_iff]
  constructor
  · rintro ⟨u, hu⟩
    by_cases hg : lieDerivG h g t x = 0
    · exact Or.inr (by simpa [barrierDeriv_apply, hg] using hu)
    · exact Or.inl hg
  · rintro (hg | hf)
    · obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hg
      change lieDerivG h g t x v ≠ 0 at hv
      refine ⟨((c + 1 - lieDerivF h f t x) / lieDerivG h g t x v) • v, ?_⟩
      rw [barrierDeriv_apply, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
      linarith
    · exact ⟨0, by simpa [barrierDeriv_apply] using hf⟩

end LieDerivatives

/-! ## 3. Carathéodory Trajectories, Chain Rule, and Comparison Helpers -/

section CaratheodoryHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global Carathéodory integral solution predicate on `[0, ∞)` for `rhs : ℝ → E → E`:
`x` is continuous on `Set.Ici 0` and satisfies `x t = x 0 + ∫ s in 0..t, rhs s (x s)` for all
`t ≥ 0`. -/
def IsCaratheodorySol (rhs : ℝ → E → E) (x : ℝ → E) : Prop :=
  ContinuousOn x (Ici 0) ∧ ∀ t, 0 ≤ t → x t = x 0 + ∫ s in (0 : ℝ)..t, rhs s (x s)

/-- Definitional unfolding of `IsCaratheodorySol`. -/
theorem isCaratheodorySol_def (rhs : ℝ → E → E) (x : ℝ → E) :
    IsCaratheodorySol rhs x =
      (ContinuousOn x (Ici 0) ∧ ∀ t, 0 ≤ t → x t = x 0 + ∫ s in (0 : ℝ)..t, rhs s (x s)) := by
  rfl

@[simp, grind =]
theorem isCaratheodorySol_iff {rhs : ℝ → E → E} {x : ℝ → E} :
    IsCaratheodorySol rhs x ↔
      ContinuousOn x (Ici 0) ∧ ∀ t, 0 ≤ t → x t = x 0 + ∫ s in (0 : ℝ)..t, rhs s (x s) := by
  rfl

theorem IsCaratheodorySol.continuousOn {rhs : ℝ → E → E} {x : ℝ → E}
    (hx : IsCaratheodorySol rhs x) : ContinuousOn x (Ici 0) := hx.1

theorem IsCaratheodorySol.continuousOn_Icc {rhs : ℝ → E → E} {x : ℝ → E}
    (hx : IsCaratheodorySol rhs x) (T : ℝ) : ContinuousOn x (Icc 0 T) :=
  hx.1.mono Icc_subset_Ici_self

theorem IsCaratheodorySol.eq_add_intervalIntegral {rhs : ℝ → E → E} {x : ℝ → E}
    (hx : IsCaratheodorySol rhs x) {t : ℝ} (ht : 0 ≤ t) :
    x t = x 0 + ∫ s in (0 : ℝ)..t, rhs s (x s) := hx.2 t ht

/-- Increment formula `x b = x a + ∫ s in a..b, rhs s (x s)` for a Carathéodory solution on
`0 ≤ a ≤ b`. -/
theorem IsCaratheodorySol.eq_add_intervalIntegral_sub {rhs : ℝ → E → E}
    {x : ℝ → E} (hx : IsCaratheodorySol rhs x) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hint : IntegrableOn (fun s ↦ rhs s (x s)) (Icc 0 b)) :
    x b = x a + ∫ s in a..b, rhs s (x s) := by
  have hb : 0 ≤ b := ha.trans hab
  have hi0a : IntervalIntegrable (fun s ↦ rhs s (x s)) volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
      (hint.mono_set (Icc_subset_Icc_right hab))
  have hiab : IntervalIntegrable (fun s ↦ rhs s (x s)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hint.mono_set (Icc_subset_Icc_left ha))
  rw [hx.eq_add_intervalIntegral hb, hx.eq_add_intervalIntegral ha,
    ← intervalIntegral.integral_add_adjacent_intervals hi0a hiab, add_assoc]

/-- Every classical `ODE.IsGlobalODESolutionIci` with continuous composition `t ↦ rhs t (x t)`
satisfies `IsCaratheodorySol`. -/
theorem IsCaratheodorySol.of_hasDerivWithinAt [CompleteSpace E] {rhs : ℝ → E → E} {x : ℝ → E}
    (hx : ODE.IsGlobalODESolutionIci rhs (x 0) x)
    (hcont : ContinuousOn (fun t ↦ rhs t (x t)) (Ici 0)) :
    IsCaratheodorySol rhs x :=
  ⟨hx.continuousOn, fun _ ht ↦ hx.eq_add_intervalIntegral hcont ht⟩

/-- Time-shifting a Carathéodory solution by `τ ≥ 0` yields a Carathéodory solution of the
time-shifted vector field. -/
theorem IsCaratheodorySol.shift {rhs : ℝ → E → E} {x : ℝ → E}
    (hx : IsCaratheodorySol rhs x) {τ : ℝ} (hτ : 0 ≤ τ)
    (hint : ∀ T ≥ 0, IntegrableOn (fun s ↦ rhs s (x s)) (Icc 0 T)) :
    IsCaratheodorySol (fun t z ↦ rhs (t + τ) z) (fun t ↦ x (t + τ)) := by
  refine ⟨hx.continuousOn.comp (continuous_id.add continuous_const).continuousOn
    (fun t ht ↦ add_nonneg ht hτ), fun t ht ↦ ?_⟩
  have hinc := hx.eq_add_intervalIntegral_sub hτ (le_add_of_nonneg_left ht)
    (hint (t + τ) (add_nonneg ht hτ))
  have hcomp : (∫ s in τ..(t + τ), rhs s (x s)) = ∫ r in (0 : ℝ)..t, rhs (r + τ) (x (r + τ)) := by
    simpa only [zero_add] using
      (intervalIntegral.integral_comp_add_right (fun s ↦ rhs s (x s)) τ (a := 0) (b := t)).symm
  dsimp only
  rw [zero_add, ← hcomp]
  exact hinc

/-- **Carathéodory chain rule**: for a `C^1` scalar observable `V : E → ℝ` and a Carathéodory
solution `x`, `V (x b) - V (x a) = ∫ s in a..b, fderiv ℝ V (x s) (rhs s (x s))` on `0 ≤ a ≤ b`. -/
theorem IsCaratheodorySol.comp_integral_eq_sub [CompleteSpace E] {rhs : ℝ → E → E} {x : ℝ → E}
    (hx : IsCaratheodorySol rhs x) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hint : IntegrableOn (fun s ↦ rhs s (x s)) (Icc 0 b))
    {V : E → ℝ} (hV : ContDiff ℝ 1 V) :
    V (x b) - V (x a) = ∫ s in a..b, fderiv ℝ V (x s) (rhs s (x s)) := by
  have hb : 0 ≤ b := ha.trans hab
  obtain ⟨hx_ac, hx_deriv⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hb hint).mpr
      (fun t ht ↦ hx.eq_add_intervalIntegral ht.1)
  have hx_ac_ab : AbsolutelyContinuousOnInterval x a b :=
    hx_ac.mono (by rw [uIcc_of_le hab, uIcc_of_le hb]; exact Icc_subset_Icc_left ha)
  have hx_deriv_ab : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt x (rhs t (x t)) t := by
    rw [uIoc_of_le hab]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hx_deriv] with t ht htab
    exact ht ⟨ha.trans htab.1.le, htab.2⟩
  exact (hx_ac_ab.integral_fderiv_apply_eq_sub hx_deriv_ab hV).symm

/-- **Last-exit-time scalar comparison principle**: if `φ : ℝ → ℝ` is continuous on `[0, T]`
with `0 ≤ φ 0`, `φ b - φ a = ∫ s in a..b, φ' s` for all `0 ≤ a ≤ b ≤ T`, and `0 ≤ φ' s` whenever
`φ s < 0` on `[0, T]`, then `0 ≤ φ t` for all `t ∈ Icc 0 T`. -/
theorem nonneg_of_last_exit_integral_nonneg {φ φ' : ℝ → ℝ} {T : ℝ}
    (hφ_cont : ContinuousOn φ (Icc 0 T)) (hφ0 : 0 ≤ φ 0)
    (hftc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → φ b - φ a = ∫ s in a..b, φ' s)
    (hnonneg : ∀ s ∈ Icc 0 T, φ s < 0 → 0 ≤ φ' s) :
    ∀ t ∈ Icc 0 T, 0 ≤ φ t := by
  intro t ht
  by_contra hneg
  have ht_lt : φ t < 0 := not_le.mp hneg
  let A : Set ℝ := {s ∈ Icc 0 t | 0 ≤ φ s}
  have hA_ne : A.Nonempty := ⟨0, ⟨le_rfl, ht.1⟩, hφ0⟩
  have hA_bdd : BddAbove A := ⟨t, fun _ hs ↦ hs.1.2⟩
  have hA_closed : IsClosed A :=
    (hφ_cont.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  let tstar : ℝ := sSup A
  have htstar_mem : tstar ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have htstar_lt : tstar < t :=
    lt_of_le_of_ne htstar_mem.1.2 (fun heq ↦ by linarith [heq ▸ htstar_mem.2])
  have hlt_after : ∀ s ∈ Ioc tstar t, φ s < 0 := fun s hs ↦ by
    by_contra hnot
    exact not_le_of_gt hs.1 (le_csSup hA_bdd ⟨⟨htstar_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hnot⟩)
  have hφ_tstar_le : φ tstar ≤ 0 := by
    have hcont_at : ContinuousWithinAt φ (Ioc tstar t) tstar :=
      (hφ_cont tstar ⟨htstar_mem.1.1, htstar_mem.1.2.trans ht.2⟩).mono
        (fun s hs ↦ ⟨htstar_mem.1.1.trans hs.1.le, hs.2.trans ht.2⟩)
    have hne : (𝓝[Ioc tstar t] tstar).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT htstar_lt]; infer_instance
    exact le_of_tendsto hcont_at (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt_after s hs).le)
  have hφ_tstar_eq : φ tstar = 0 := le_antisymm hφ_tstar_le htstar_mem.2
  have hint_nn : 0 ≤ ∫ s in tstar..t, φ' s := by
    rw [intervalIntegral.integral_of_le htstar_lt.le]
    refine MeasureTheory.integral_nonneg_of_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_)
    exact hnonneg s ⟨htstar_mem.1.1.trans hs.1.le, hs.2.trans ht.2⟩ (hlt_after s hs)
  have hsub_eq := hftc tstar t htstar_mem.1.1 htstar_lt.le ht.2
  linarith

/-- Radial cutoff multiplier `max 0 (min 1 (R + 1 - ‖p‖)) • G p`: agrees with `G p` on
`closedBall 0 R`, vanishes outside `closedBall 0 (R + 1)`, and is globally Lipschitz whenever `G`
is locally Lipschitz. -/
noncomputable def radialCutoffField (R : ℝ) (G : E → E) (p : E) : E :=
  max (0 : ℝ) (min 1 (R + 1 - ‖p‖)) • G p

theorem radialCutoffField_def (R : ℝ) (G : E → E) (p : E) :
    radialCutoffField R G p = max (0 : ℝ) (min 1 (R + 1 - ‖p‖)) • G p := by rfl

theorem radialCutoffField_eq_of_norm_le {R : ℝ} (G : E → E) {p : E} (hp : ‖p‖ ≤ R) :
    radialCutoffField R G p = G p := by
  have h1 : (1 : ℝ) ≤ R + 1 - ‖p‖ := by linarith
  rw [radialCutoffField, min_eq_left h1, max_eq_right zero_le_one, one_smul]

theorem radialCutoffField_eq_zero_of_le_norm {R : ℝ} (G : E → E) {p : E} (hp : R + 1 ≤ ‖p‖) :
    radialCutoffField R G p = 0 := by
  have h0 : R + 1 - ‖p‖ ≤ 0 := by linarith
  rw [radialCutoffField, min_eq_right (h0.trans zero_le_one), max_eq_left h0, zero_smul]

private lemma cutoffScalar_nonneg (R r : ℝ) : 0 ≤ max (0 : ℝ) (min 1 (R + 1 - r)) :=
  le_max_left _ _

private lemma cutoffScalar_le_one (R r : ℝ) : max (0 : ℝ) (min 1 (R + 1 - r)) ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma abs_min_one_sub_le (x y : ℝ) : |min (1 : ℝ) x - min 1 y| ≤ |x - y| := by
  have h1 : x - y ≤ |x - y| := le_abs_self (x - y)
  have h2 : -(x - y) ≤ |x - y| := neg_le_abs (x - y)
  rw [abs_sub_le_iff]
  constructor <;> cases le_total (1 : ℝ) x <;> cases le_total (1 : ℝ) y <;> simp_all <;> linarith

private lemma abs_max_zero_sub_le (x y : ℝ) : |max (0 : ℝ) x - max 0 y| ≤ |x - y| := by
  have h1 : x - y ≤ |x - y| := le_abs_self (x - y)
  have h2 : -(x - y) ≤ |x - y| := neg_le_abs (x - y)
  rw [abs_sub_le_iff]
  constructor <;> cases le_total (0 : ℝ) x <;> cases le_total (0 : ℝ) y <;> simp_all <;> linarith

private lemma abs_cutoffScalar_sub_le (R r₁ r₂ : ℝ) :
    |max (0 : ℝ) (min 1 (R + 1 - r₁)) - max (0 : ℝ) (min 1 (R + 1 - r₂))| ≤ |r₁ - r₂| := by
  calc |max (0 : ℝ) (min 1 (R + 1 - r₁)) - max (0 : ℝ) (min 1 (R + 1 - r₂))|
    _ ≤ |min (1 : ℝ) (R + 1 - r₁) - min 1 (R + 1 - r₂)| := abs_max_zero_sub_le _ _
    _ ≤ |(R + 1 - r₁) - (R + 1 - r₂)| := abs_min_one_sub_le _ _
    _ = |r₁ - r₂| := by rw [show (R + 1 - r₁) - (R + 1 - r₂) = -(r₁ - r₂) by ring, abs_neg]

private lemma radialCutoffField_norm_sub_le
    (R M : ℝ) (hM_nn : 0 ≤ M) (L : ℝ≥0) {G : E → E}
    (hL : ∀ a ∈ closedBall (0 : E) (R + 2), ∀ b ∈ closedBall (0 : E) (R + 2),
      ‖G a - G b‖ ≤ (L : ℝ) * ‖a - b‖)
    (hB : ∀ a ∈ closedBall (0 : E) (R + 2), ‖G a‖ ≤ M) :
    ∀ p q : E, ‖radialCutoffField R G p - radialCutoffField R G q‖ ≤
      ((M + (L : ℝ)).toNNReal : ℝ) * ‖p - q‖ := by
  have hK_eq : ((M + (L : ℝ)).toNNReal : ℝ) = M + (L : ℝ) :=
    Real.coe_toNNReal _ (add_nonneg hM_nn L.coe_nonneg)
  rw [hK_eq]
  have hasym : ∀ a b : E, ‖a‖ ≤ R + 1 → ‖radialCutoffField R G a - radialCutoffField R G b‖ ≤
      (M + (L : ℝ)) * ‖a - b‖ := fun a b ha ↦ by
    have ha2 : a ∈ closedBall (0 : E) (R + 2) := by
      rw [mem_closedBall_zero_iff]; linarith
    have hGa : ‖G a‖ ≤ M := hB a ha2
    by_cases hb : ‖b‖ ≤ R + 2
    · have hb2 : b ∈ closedBall (0 : E) (R + 2) := by rwa [mem_closedBall_zero_iff]
      let c₁ : ℝ := max 0 (min 1 (R + 1 - ‖a‖))
      let c₂ : ℝ := max 0 (min 1 (R + 1 - ‖b‖))
      have hsplit : radialCutoffField R G a - radialCutoffField R G b =
          (c₁ - c₂) • G a + c₂ • (G a - G b) := by
        change c₁ • G a - c₂ • G b = _; rw [sub_smul, smul_sub]; abel
      have hc_diff : |c₁ - c₂| ≤ ‖a - b‖ :=
        (abs_cutoffScalar_sub_le R ‖a‖ ‖b‖).trans (abs_norm_sub_norm_le a b)
      have hterm1 : ‖(c₁ - c₂) • G a‖ ≤ M * ‖a - b‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |c₁ - c₂| * ‖G a‖
          _ ≤ ‖a - b‖ * M := mul_le_mul hc_diff hGa (norm_nonneg _) (norm_nonneg _)
          _ = M * ‖a - b‖ := mul_comm _ _
      have hterm2 : ‖c₂ • (G a - G b)‖ ≤ (L : ℝ) * ‖a - b‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cutoffScalar_nonneg R ‖b‖)]
        exact mul_le_mul (cutoffScalar_le_one R ‖b‖) (hL a ha2 b hb2)
          (norm_nonneg _) zero_le_one |>.trans_eq (one_mul _)
      calc ‖radialCutoffField R G a - radialCutoffField R G b‖
        _ ≤ ‖(c₁ - c₂) • G a‖ + ‖c₂ • (G a - G b)‖ := hsplit ▸ norm_add_le _ _
        _ ≤ M * ‖a - b‖ + (L : ℝ) * ‖a - b‖ := add_le_add hterm1 hterm2
        _ = (M + (L : ℝ)) * ‖a - b‖ := by ring
    · have hb1 : R + 1 ≤ ‖b‖ := by linarith
      have hdist1 : 1 ≤ ‖a - b‖ := by
        have hsub := norm_sub_norm_le b a
        rw [norm_sub_rev] at hsub
        linarith
      rw [radialCutoffField_eq_zero_of_le_norm G hb1, sub_zero, radialCutoffField, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (cutoffScalar_nonneg R ‖a‖)]
      calc max 0 (min 1 (R + 1 - ‖a‖)) * ‖G a‖
        _ ≤ 1 * M := mul_le_mul (cutoffScalar_le_one R ‖a‖) hGa (norm_nonneg _) zero_le_one
        _ = M * 1 := by ring
        _ ≤ M * ‖a - b‖ := mul_le_mul_of_nonneg_left hdist1 hM_nn
        _ ≤ (M + (L : ℝ)) * ‖a - b‖ :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right L.coe_nonneg) (norm_nonneg _)
  intro p q
  by_cases hp : ‖p‖ ≤ R + 1
  · exact hasym p q hp
  · by_cases hq : ‖q‖ ≤ R + 1
    · rw [norm_sub_rev (radialCutoffField R G p), norm_sub_rev p]
      exact hasym q p hq
    · rw [radialCutoffField_eq_zero_of_le_norm G (by linarith),
        radialCutoffField_eq_zero_of_le_norm G (by linarith), sub_self, norm_zero]
      exact mul_nonneg (add_nonneg hM_nn L.coe_nonneg) (norm_nonneg _)

/-- Any locally Lipschitz field `G : E → E` becomes globally Lipschitz after multiplication by the
radial cutoff `max 0 (min 1 (R + 1 - ‖p‖))`. -/
theorem exists_lipschitzWith_radialCutoffField [ProperSpace E] (R : ℝ) {G : E → E}
    (hG : LocallyLipschitz G) :
    ∃ K : ℝ≥0, LipschitzWith K (radialCutoffField R G) := by
  obtain ⟨L, hL⟩ := hG.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : E) (R + 2))
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : E) (R + 2)).exists_bound_of_continuousOn
    hG.continuous.continuousOn
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  refine ⟨(M + (L : ℝ)).toNNReal, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact radialCutoffField_norm_sub_le R M hM_nn L
    (fun a ha b hb ↦ by simpa only [dist_eq_norm] using hL.dist_le_mul a ha b hb)
    (fun a ha ↦ (hM₀ a ha).trans (le_max_left _ _)) p q

end CaratheodoryHelpers

end Papers.arxiv_2205_14567
