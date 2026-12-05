module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Bot, Mikhail A. Karapetyants, "A
   fast continuous time approach with time scaling for nonsmooth convex optimization",
   arXiv:2203.00711, https://arxiv.org/abs/2203.00711. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HilbertAsymptotics
public import PaperLib.Optimization.VariationalAnalysis.MoreauParameter

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Preliminaries for Time-Scaled Inertial Moreau-Envelope Dynamics

Definitions, Moreau–Yosida variational identities, weak sequential minimizer-limit helpers,
and finite-dimensionality-free Hilbert-space Bochner absolute continuity calculus for
`arXiv:2203.00711` (Boț–Karapetyants, "A fast continuous time approach with time scaling
for nonsmooth convex optimization", staged source dated 2022-03-01).

## Main declarations

- **Paper definitions and basic bounds**: `Papers.arxiv_2203_00711.optimalValue`,
  `Papers.arxiv_2203_00711.optimalValue_def`, `Papers.arxiv_2203_00711.argminSet`,
  `Papers.arxiv_2203_00711.argminSet_def`,
  `Papers.arxiv_2203_00711.mem_argminSet_iff`, `Papers.arxiv_2203_00711.moreauEnv`,
  `Papers.arxiv_2203_00711.moreauEnv_def`,
  `Papers.arxiv_2203_00711.gradMoreau`, `Papers.arxiv_2203_00711.gradMoreau_def`,
  `Papers.arxiv_2203_00711.gradient_moreauEnv`, `Papers.arxiv_2203_00711.prox`,
  `Papers.arxiv_2203_00711.prox_def`,
  `Papers.arxiv_2203_00711.apply_ne_top_of_mem_argminSet`,
  `Papers.arxiv_2203_00711.apply_ne_bot`,
  `Papers.arxiv_2203_00711.iInf_eq_apply_of_mem_argminSet`,
  `Papers.arxiv_2203_00711.iInf_ne_bot_of_mem_argminSet`,
  `Papers.arxiv_2203_00711.optimalValue_eq_toReal_of_mem_argminSet`,
  `Papers.arxiv_2203_00711.coe_optimalValue_eq_of_mem_argminSet`,
  `Papers.arxiv_2203_00711.optimalValue_le_apply`,
  `Papers.arxiv_2203_00711.optimalValue_le_moreauEnv`,
  `Papers.arxiv_2203_00711.moreauEnv_sub_optimalValue_nonneg`,
  `Papers.arxiv_2203_00711.apply_prox_ne_top`, `Papers.arxiv_2203_00711.apply_prox_ne_bot`,
  `Papers.arxiv_2203_00711.apply_prox_sub_optimalValue_nonneg`,
  `Papers.arxiv_2203_00711.coe_moreauEnv_eq`.
- **Moreau–Yosida and convex variational identities**:
`Papers.arxiv_2203_00711.norm_prox_sub_prox_le`,
  `Papers.arxiv_2203_00711.gradMoreau_eq_inv_smul_sub_prox`,
  `Papers.arxiv_2203_00711.norm_gradMoreau_eq_inv_mul_norm_sub_prox`,
  `Papers.arxiv_2203_00711.continuousOn_prox_param`,
  `Papers.arxiv_2203_00711.gradMoreau_eq_zero_of_mem_argminSet`,
  `Papers.arxiv_2203_00711.norm_gradMoreau_le_inv_mul_norm_sub`,
  `Papers.arxiv_2203_00711.norm_gradMoreau_sub_le`,
  `Papers.arxiv_2203_00711.lipschitzWith_gradMoreau`,
  `Papers.arxiv_2203_00711.norm_gradMoreau_sub_gradMoreau_le`,
  `Papers.arxiv_2203_00711.inner_sub_gradMoreau_nonneg`,
  `Papers.arxiv_2203_00711.norm_gradMoreau_le_of_le`,
  `Papers.arxiv_2203_00711.norm_gradMoreau_le_add_inv_mul_norm`,
  `Papers.arxiv_2203_00711.continuousOn_gradMoreau_prod`,
  `Papers.arxiv_2203_00711.hasDerivAt_moreauEnv_param`,
  `Papers.arxiv_2203_00711.hasDerivAt_moreauEnv_comp`,
  `Papers.arxiv_2203_00711.hasDerivWithinAt_moreauEnv_comp`,
  `Papers.arxiv_2203_00711.moreauEnv_sub_apply_add_le_inner_gradMoreau`,
  `Papers.arxiv_2203_00711.moreauEnv_sub_optimalValue_le_inner_gradMoreau`,
  `Papers.arxiv_2203_00711.moreauEnv_sub_optimalValue_eq`.
- **Weak sequential lower semicontinuity minimizer limit**:
  `Papers.arxiv_2203_00711.mem_argminSet_of_tendsto_toWeakSpace_of_tendsto_toReal`.
- **Infinite-dimensional Hilbert-space Bochner AC and calculus helpers**:
  `Papers.arxiv_2203_00711.ae_hasDerivAt_of_eq_add_intervalIntegral`,
  `Papers.arxiv_2203_00711.absolutelyContinuousOnInterval_of_eq_add_intervalIntegral`,
  `Papers.arxiv_2203_00711.eq_add_intervalIntegral_of_hasDerivWithinAt_Icc`,
  `Papers.arxiv_2203_00711.bochner_smul_integral_eq_sub`,
  `Papers.arxiv_2203_00711.bochner_smul_ac_and_ae_hasDerivAt`,
  `Papers.arxiv_2203_00711.ac_inner_and_ae_hasDerivAt`,
  `Papers.arxiv_2203_00711.ac_norm_sq_and_ae_hasDerivAt`,
  `Papers.arxiv_2203_00711.lipschitzOnWith_Icc_of_hasDerivWithinAt`,
  `Papers.arxiv_2203_00711.gradMoreau_comp_ac_and_ae_hasDerivAt`,
  `Papers.arxiv_2203_00711.gradMoreau_comp_ac_and_ae_hasDerivAt_of_hasDerivWithinAt`,
  `Papers.arxiv_2203_00711.gradMoreau_comp_ac_and_ae_hasDerivAt_of_eq_add_intervalIntegral`,
  `Papers.arxiv_2203_00711.moreauEnv_comp_ac_and_ae_hasDerivAt`.

## Source correspondence

Anchored to `timescalingnonsmooth20220227.tex`:
- Section 1: `moreauEnv`, `gradMoreau`, `prox`,
  `optimalValue`, `argminSet`, `gradMoreau_eq_inv_smul_sub_prox`, `norm_prox_sub_prox_le`,
  `hasDerivAt_moreauEnv_param`.
- Section 2: `hasDerivAt_moreauEnv_comp`,
  `hasDerivWithinAt_moreauEnv_comp`, `moreauEnv_sub_optimalValue_le_inner_gradMoreau`,
  `moreauEnv_sub_optimalValue_eq`, and Bochner AC calculus helpers.
- Section 3: `mem_argminSet_of_tendsto_toWeakSpace_of_tendsto_toReal`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2203_00711

/-! ### 1. Paper Definitions and Basic Bounds -/

section PaperDefinitions

/-- Optimal objective value $\Phi^* = \mathrm{re}(\inf_{y \in H} \Phi(y))$ of an extended-real
functional $\Phi : H \to \overline{\mathbb{R}}$. -/
noncomputable def optimalValue {H : Type*} (Φ : H → EReal) : ℝ :=
  (⨅ y : H, Φ y).toReal

/-- Definitional unfolding of `Papers.arxiv_2203_00711.optimalValue`. -/
theorem optimalValue_def {H : Type*} (Φ : H → EReal) :
    optimalValue Φ = (⨅ y : H, Φ y).toReal := rfl

/-- Set of global minimizers $\arg\min_{z \in H} \Phi(z)$ of $\Phi : H \to \overline{\mathbb{R}}$.
-/
def argminSet {H : Type*} (Φ : H → EReal) : Set H :=
  {z : H | IsMinOn Φ Set.univ z}

/-- Definitional unfolding of `Papers.arxiv_2203_00711.argminSet`. -/
theorem argminSet_def {H : Type*} (Φ : H → EReal) :
    argminSet Φ = {z : H | IsMinOn Φ Set.univ z} := rfl

/-- Membership characterization of `Papers.arxiv_2203_00711.argminSet`. -/
@[simp, grind =]
theorem mem_argminSet_iff {H : Type*} {Φ : H → EReal} {z : H} :
    z ∈ argminSet Φ ↔ IsMinOn Φ Set.univ z := Iff.rfl

/-- Real-valued Moreau envelope $\Phi_r(x) = \mathrm{re}(e_{r^+} \Phi(x))$ of $\Phi$ with
parameter $r \in \mathbb{R}$. -/
noncomputable def moreauEnv {H : Type*} [PseudoEMetricSpace H]
    (Φ : H → EReal) (r : ℝ) (x : H) : ℝ :=
  (TauCeti.moreauYosida Φ r.toNNReal x).toReal

/-- Definitional unfolding of `Papers.arxiv_2203_00711.moreauEnv`. -/
theorem moreauEnv_def {H : Type*} [PseudoEMetricSpace H] (Φ : H → EReal) (r : ℝ) (x : H) :
    moreauEnv Φ r x = (TauCeti.moreauYosida Φ r.toNNReal x).toReal := rfl

/-- Gradient $\nabla \Phi_r(x)$ of the real-valued Moreau envelope of $\Phi$ with parameter
$r \in \mathbb{R}$. -/
noncomputable def gradMoreau {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → EReal) (r : ℝ) (x : H) : H :=
  gradient (fun z ↦ (TauCeti.moreauYosida Φ r.toNNReal z).toReal) x

/-- Definitional unfolding of `Papers.arxiv_2203_00711.gradMoreau`. -/
theorem gradMoreau_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → EReal) (r : ℝ) (x : H) :
    gradMoreau Φ r x = gradient (fun z ↦ (TauCeti.moreauYosida Φ r.toNNReal z).toReal) x := rfl

/-- The Fréchet gradient of `moreauEnv Φ r` at `x` equals `gradMoreau Φ r x`. -/
theorem gradient_moreauEnv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → EReal) (r : ℝ) (x : H) :
    gradient (moreauEnv Φ r) x = gradMoreau Φ r x := by
  have hfn : moreauEnv Φ r = fun z ↦ (TauCeti.moreauYosida Φ r.toNNReal z).toReal :=
    funext (moreauEnv_def Φ r)
  rw [hfn, gradMoreau_def]

/-- Proximal operator $\mathrm{prox}_{r \Phi}(x)$ of $\Phi$ with parameter $r \in \mathbb{R}$. -/
noncomputable def prox {H : Type*} [PseudoEMetricSpace H]
    (Φ : H → EReal) (r : ℝ) (x : H) : H :=
  VariationalAnalysis.proximalOp Φ r.toNNReal x

/-- Definitional unfolding of `Papers.arxiv_2203_00711.prox`. -/
theorem prox_def {H : Type*} [PseudoEMetricSpace H] (Φ : H → EReal) (r : ℝ) (x : H) :
    prox Φ r x = VariationalAnalysis.proximalOp Φ r.toNNReal x := rfl

/-- Any global minimizer of a proper functional has value strictly below $+\infty$. -/
theorem apply_ne_top_of_mem_argminSet {H : Type*} {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ) {z : H} (hz : z ∈ argminSet Φ) :
    Φ z ≠ ⊤ := by
  obtain ⟨z₀, hz₀⟩ := hΦ.exists_ne_top
  exact ne_top_of_le_ne_top hz₀ (isMinOn_univ_iff.1 (mem_argminSet_iff.1 hz) z₀)

/-- A proper functional never takes the value $-\infty$. -/
theorem apply_ne_bot {H : Type*} {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ) (z : H) : Φ z ≠ ⊥ :=
  hΦ.ne_bot z

/-- If $z \in \arg\min_H \Phi$, then the global infimum of $\Phi$ equals $\Phi(z)$. -/
theorem iInf_eq_apply_of_mem_argminSet {H : Type*} {Φ : H → EReal} {z : H}
    (hz : z ∈ argminSet Φ) : (⨅ y : H, Φ y) = Φ z :=
  le_antisymm (iInf_le Φ z) (le_iInf fun y ↦ isMinOn_univ_iff.1 (mem_argminSet_iff.1 hz) y)

/-- If $\Phi$ is proper and attains a global minimizer $z$, its global infimum is not $-\infty$. -/
theorem iInf_ne_bot_of_mem_argminSet {H : Type*} {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ) {z : H} (hz : z ∈ argminSet Φ) :
    (⨅ y : H, Φ y) ≠ ⊥ := by
  rw [iInf_eq_apply_of_mem_argminSet hz]
  exact hΦ.ne_bot z

/-- At any global minimizer $z \in \arg\min_H \Phi$, `optimalValue Φ = (Φ z).toReal`. -/
theorem optimalValue_eq_toReal_of_mem_argminSet {H : Type*} {Φ : H → EReal} {z : H}
    (hz : z ∈ argminSet Φ) : optimalValue Φ = (Φ z).toReal := by
  rw [optimalValue_def, iInf_eq_apply_of_mem_argminSet hz]

/-- When $\Phi$ is proper and $z \in \arg\min_H \Phi$, the coercion of `optimalValue Φ` to
`EReal` equals $\Phi(z)$. -/
theorem coe_optimalValue_eq_of_mem_argminSet {H : Type*} {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ) {z : H} (hz : z ∈ argminSet Φ) :
    (optimalValue Φ : EReal) = Φ z := by
  rw [optimalValue_eq_toReal_of_mem_argminSet hz]
  exact EReal.coe_toReal (apply_ne_top_of_mem_argminSet hΦ hz) (hΦ.ne_bot z)

/-- For a proper functional $\Phi$ with nonempty minimizer set, `optimalValue Φ ≤ (Φ y).toReal`
whenever $\Phi(y) \neq +\infty$. -/
theorem optimalValue_le_apply {H : Type*} {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ) (hmin : (argminSet Φ).Nonempty)
    {y : H} (hy : Φ y ≠ ⊤) : optimalValue Φ ≤ (Φ y).toReal := by
  obtain ⟨z, hz⟩ := hmin
  rw [optimalValue_eq_toReal_of_mem_argminSet hz]
  exact EReal.toReal_le_toReal (isMinOn_univ_iff.1 (mem_argminSet_iff.1 hz) y) (hΦ.ne_bot z) hy

/-- On a pseudometric space, if $\Phi$ is proper with a global minimizer and $r > 0$, then
$\Phi^* \le \Phi_r(x)$ for every $x \in H$. -/
theorem optimalValue_le_moreauEnv {H : Type*} [PseudoMetricSpace H] {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ) (hmin : (argminSet Φ).Nonempty)
    {r : ℝ} (hr : 0 < r) (x : H) : optimalValue Φ ≤ moreauEnv Φ r x := by
  obtain ⟨z, hz⟩ := hmin
  have hle : (⨅ y : H, Φ y) ≤ TauCeti.moreauYosida Φ r.toNNReal x := by
    rw [← VariationalAnalysis.iInf_moreauYosida Φ r.toNNReal]
    exact iInf_le _ x
  rw [optimalValue_def, moreauEnv_def]
  exact EReal.toReal_le_toReal hle (iInf_ne_bot_of_mem_argminSet hΦ hz)
    (VariationalAnalysis.moreauYosida_ne_top hΦ (Real.toNNReal_pos.2 hr) x)

/-- Nonnegativity of the Moreau envelope surplus $\Phi_r(x) - \Phi^* \ge 0$ for $r > 0$. -/
theorem moreauEnv_sub_optimalValue_nonneg {H : Type*} [PseudoMetricSpace H] {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ) (hmin : (argminSet Φ).Nonempty)
    {r : ℝ} (hr : 0 < r) (x : H) : 0 ≤ moreauEnv Φ r x - optimalValue Φ :=
  sub_nonneg.2 (optimalValue_le_moreauEnv hΦ hmin hr x)

/-- For proper, convex, lower semicontinuous $\Phi$ on a Hilbert space and $r > 0$,
$\Phi(\mathrm{prox}_{r \Phi}(x)) \neq +\infty$. -/
theorem apply_prox_ne_top {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    {r : ℝ} (hr : 0 < r) (x : H) : Φ (prox Φ r x) ≠ ⊤ := by
  rw [prox_def]
  exact VariationalAnalysis.apply_proximalOp_ne_top hΦ hconv hlsc (Real.toNNReal_pos.2 hr) x

/-- For proper $\Phi$, $\Phi(\mathrm{prox}_{r \Phi}(x)) \neq -\infty$. -/
theorem apply_prox_ne_bot {H : Type*} [PseudoEMetricSpace H] {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ) (r : ℝ) (x : H) :
    Φ (prox Φ r x) ≠ ⊥ := by
  rw [prox_def]
  exact VariationalAnalysis.apply_proximalOp_ne_bot hΦ r.toNNReal x

/-- Nonnegativity of the proximal surplus $\mathrm{re}(\Phi(\mathrm{prox}_{r \Phi}(x))) - \Phi^*
\ge 0$ for $r > 0$. -/
theorem apply_prox_sub_optimalValue_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    (hmin : (argminSet Φ).Nonempty) {r : ℝ} (hr : 0 < r) (x : H) :
    0 ≤ (Φ (prox Φ r x)).toReal - optimalValue Φ :=
  sub_nonneg.2 (optimalValue_le_apply hΦ hmin (apply_prox_ne_top hΦ hconv hlsc hr x))

/-- Exact coercion identity `(moreauEnv Φ r x : EReal) = TauCeti.moreauYosida Φ r.toNNReal x`
for proper, convex, lower semicontinuous $\Phi$ and $r > 0$. -/
theorem coe_moreauEnv_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    {r : ℝ} (hr : 0 < r) (x : H) :
    (moreauEnv Φ r x : EReal) = TauCeti.moreauYosida Φ r.toNNReal x := by
  have hτ : 0 < r.toNNReal := Real.toNNReal_pos.2 hr
  rw [moreauEnv_def]
  exact EReal.coe_toReal (VariationalAnalysis.moreauYosida_ne_top hΦ hτ x)
    (VariationalAnalysis.moreauYosida_ne_bot hΦ hconv hlsc hτ x)

end PaperDefinitions

/-! ### 2. Moreau–Yosida and Convex Variational Identities -/

section MoreauVariationalIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Φ : H → EReal}
  (hΦ : VariationalAnalysis.IsProperPotential Φ)
  (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
include hΦ hconv hlsc

/-- Step-size proximal Lipschitz inequality: for $r_1, r_2 > 0$,
$\|\mathrm{prox}_{r_1 \Phi}(x) - \mathrm{prox}_{r_2 \Phi}(x)\| \le
|r_1 - r_2| \|\nabla \Phi_{r_1}(x)\|$. -/
theorem norm_prox_sub_prox_le
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (x : H) :
    ‖prox Φ r₁ x - prox Φ r₂ x‖ ≤ |r₁ - r₂| * ‖gradMoreau Φ r₁ x‖ := by
  rw [prox_def, prox_def, gradMoreau_def]
  exact VariationalAnalysis.norm_proximalOp_toNNReal_sub_le hΦ hconv hlsc hr₁ hr₂ x

/-- Gradient-resolvent identity $\nabla \Phi_r(x) = r^{-1} (x - \mathrm{prox}_{r \Phi}(x))$ for
$r > 0$. -/
theorem gradMoreau_eq_inv_smul_sub_prox {r : ℝ} (hr : 0 < r) (x : H) :
    gradMoreau Φ r x = r⁻¹ • (x - prox Φ r x) := by
  rw [gradMoreau_def, prox_def]
  simpa only [Real.coe_toNNReal _ hr.le] using
    VariationalAnalysis.gradient_toReal_moreauYosida hΦ hconv hlsc (Real.toNNReal_pos.2 hr) x

/-- Gradient-resolvent norm identity $\|\nabla \Phi_r(x)\| = r^{-1} \|x - \mathrm{prox}_{r
\Phi}(x)\|$ for $r > 0$. -/
theorem norm_gradMoreau_eq_inv_mul_norm_sub_prox {r : ℝ} (hr : 0 < r) (x : H) :
    ‖gradMoreau Φ r x‖ = r⁻¹ * ‖x - prox Φ r x‖ := by
  rw [gradMoreau_eq_inv_smul_sub_prox hΦ hconv hlsc hr x, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hr.le)]

/-- Parameter continuity of $r \mapsto \mathrm{prox}_{r \Phi}(x)$ on $(0, +\infty)$. -/
theorem continuousOn_prox_param (x : H) :
    ContinuousOn (fun r : ℝ ↦ prox Φ r x) (Set.Ioi 0) := by
  simpa only [prox_def] using VariationalAnalysis.continuousOn_proximalOp_param hΦ hconv hlsc x

/-- Vanishing of $\nabla \Phi_r$ at any global minimizer $z \in \arg\min_H \Phi$ for $r > 0$. -/
theorem gradMoreau_eq_zero_of_mem_argminSet {r : ℝ} {z : H} (hr : 0 < r) (hz : z ∈ argminSet Φ) :
    gradMoreau Φ r z = 0 := by
  rw [gradMoreau_def]
  exact VariationalAnalysis.gradient_toReal_moreauYosida_eq_zero_of_isMinOn hΦ hconv hlsc hr
    (mem_argminSet_iff.1 hz)

/-- Minimizer distance bound $\|\nabla \Phi_r(x)\| \le r^{-1} \|x - z\|$ for any
$z \in \arg\min_H \Phi$ and $r > 0$. -/
theorem norm_gradMoreau_le_inv_mul_norm_sub
    {r : ℝ} {z : H} (hr : 0 < r) (hz : z ∈ argminSet Φ) (x : H) :
    ‖gradMoreau Φ r x‖ ≤ r⁻¹ * ‖x - z‖ := by
  rw [gradMoreau_def]
  exact VariationalAnalysis.norm_gradient_toReal_moreauYosida_le_inv_mul_norm_sub hΦ hconv hlsc hr
    (mem_argminSet_iff.1 hz) x

/-- Envelope-gradient parameter variation estimate: for $r_1, r_2 > 0$,
$\|\nabla \Phi_{r_1}(x) - \nabla \Phi_{r_2}(x)\| \le
\frac{2}{r_2} |r_1 - r_2| \|\nabla \Phi_{r_1}(x)\|$. -/
theorem norm_gradMoreau_sub_le {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (x : H) :
    ‖gradMoreau Φ r₁ x - gradMoreau Φ r₂ x‖ ≤
      (2 / r₂) * |r₁ - r₂| * ‖gradMoreau Φ r₁ x‖ := by
  rw [gradMoreau_def, gradMoreau_def]
  exact VariationalAnalysis.norm_gradient_toReal_moreauYosida_toNNReal_sub_le hΦ hconv hlsc
    hr₁ hr₂ x

/-- Spatial $r^{-1}$-Lipschitz continuity of $\nabla \Phi_r$ for $r > 0$. -/
theorem lipschitzWith_gradMoreau {r : ℝ} (hr : 0 < r) :
    LipschitzWith r⁻¹.toNNReal (gradMoreau Φ r) := by
  have hlip := VariationalAnalysis.lipschitzWith_gradient_toReal_moreauYosida hΦ hconv hlsc
    (Real.toNNReal_pos.2 hr)
  have hcoe : (r.toNNReal)⁻¹ = r⁻¹.toNNReal := by
    ext
    rw [NNReal.coe_inv, Real.coe_toNNReal _ hr.le, Real.coe_toNNReal _ (inv_nonneg.2 hr.le)]
  have hfn : gradMoreau Φ r =
      gradient (fun z ↦ (TauCeti.moreauYosida Φ r.toNNReal z).toReal) :=
    funext (gradMoreau_def Φ r)
  rwa [hcoe, ← hfn] at hlip

/-- Norm Lipschitz bound $\|\nabla \Phi_r(x) - \nabla \Phi_r(y)\| \le r^{-1} \|x - y\|$ for
$r > 0$. -/
theorem norm_gradMoreau_sub_gradMoreau_le {r : ℝ} (hr : 0 < r) (x y : H) :
    ‖gradMoreau Φ r x - gradMoreau Φ r y‖ ≤ r⁻¹ * ‖x - y‖ := by
  have hlip := (lipschitzWith_gradMoreau hΦ hconv hlsc hr).dist_le_mul x y
  rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.2 hr.le)] at hlip

/-- Convex gradient monotonicity: $0 \le \langle \nabla \Phi_r(x) - \nabla \Phi_r(y), x - y \rangle$
for $r > 0$. -/
theorem inner_sub_gradMoreau_nonneg {r : ℝ} (hr : 0 < r) (x y : H) :
    0 ≤ ⟪gradMoreau Φ r x - gradMoreau Φ r y, x - y⟫_ℝ := by
  have hτ : 0 < r.toNNReal := Real.toNNReal_pos.2 hr
  have hmono := (VariationalAnalysis.isCocoercive_gradient_toReal_moreauYosida hΦ hconv hlsc
    hτ).isMonotoneOperator (NNReal.coe_nonneg r.toNNReal) x y
  simpa only [gradMoreau_def] using hmono

/-- Monotonicity of the Moreau envelope gradient norm in the step size: for $0 < r_0 \le r$,
$\|\nabla \Phi_r(x)\| \le \|\nabla \Phi_{r_0}(x)\|$. -/
theorem norm_gradMoreau_le_of_le {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ ≤ r) (x : H) :
    ‖gradMoreau Φ r x‖ ≤ ‖gradMoreau Φ r₀ x‖ := by
  rw [gradMoreau_def, gradMoreau_def]
  exact VariationalAnalysis.norm_gradient_toReal_moreauYosida_toNNReal_le_of_le hΦ hconv hlsc hr₀
    hr x

/-- Uniform linear spatial growth of the Moreau envelope gradient for $0 < r_0 \le r$:
$\|\nabla \Phi_r(x)\| \le \|\nabla \Phi_{r_0}(0)\| + r_0^{-1} \|x\|$. -/
theorem norm_gradMoreau_le_add_inv_mul_norm {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ ≤ r) (x : H) :
    ‖gradMoreau Φ r x‖ ≤ ‖gradMoreau Φ r₀ 0‖ + r₀⁻¹ * ‖x‖ := by
  rw [gradMoreau_def, gradMoreau_def]
  exact VariationalAnalysis.norm_gradient_toReal_moreauYosida_toNNReal_le_add_inv_mul_norm hΦ hconv
    hlsc hr₀ hr x

/-- Joint continuity of $(r, x) \mapsto \nabla \Phi_r(x)$ on $(0, +\infty) \times H$. -/
theorem continuousOn_gradMoreau_prod :
    ContinuousOn (fun p : ℝ × H ↦ gradMoreau Φ p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  simpa only [gradMoreau_def] using
    VariationalAnalysis.continuousOn_gradient_toReal_moreauYosida_prod hΦ hconv hlsc

/-- Parameter derivative of the Moreau envelope: for $r > 0$,
$\frac{\mathrm{d}}{\mathrm{d}s}\bigl|_{s=r} \Phi_s(x) = -\frac{1}{2} \|\nabla \Phi_r(x)\|^2$. -/
theorem hasDerivAt_moreauEnv_param {r : ℝ} (hr : 0 < r) (x : H) :
    HasDerivAt (fun s : ℝ ↦ moreauEnv Φ s x) (-(1 / 2 : ℝ) * ‖gradMoreau Φ r x‖ ^ 2) r := by
  simpa only [moreauEnv_def, gradMoreau_def] using
    VariationalAnalysis.hasDerivAt_toReal_moreauYosida_param hΦ hconv hlsc hr x

/-- Chain rule for $s \mapsto \Phi_{\lambda(s)}(x(s))$ at a point $t$ with $\lambda(t) > 0$. -/
theorem hasDerivAt_moreauEnv_comp
    {lam : ℝ → ℝ} {x : ℝ → H} {t lam' : ℝ} {x' : H} (hlam_pos : 0 < lam t)
    (hlam : HasDerivAt lam lam' t) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ moreauEnv Φ (lam s) (x s))
      (⟪gradMoreau Φ (lam t) (x t), x'⟫_ℝ -
        (1 / 2 : ℝ) * ‖gradMoreau Φ (lam t) (x t)‖ ^ 2 * lam') t := by
  simpa only [moreauEnv_def, gradMoreau_def] using
    VariationalAnalysis.hasDerivAt_toReal_moreauYosida_comp hΦ hconv hlsc hlam_pos hlam hx

/-- Within-set chain rule for $s \mapsto \Phi_{\lambda(s)}(x(s))$ at $t$ with $\lambda(t) > 0$. -/
theorem hasDerivWithinAt_moreauEnv_comp
    {lam : ℝ → ℝ} {x : ℝ → H} {S : Set ℝ} {t lam' : ℝ} {x' : H} (hlam_pos : 0 < lam t)
    (hlam : HasDerivWithinAt lam lam' S t) (hx : HasDerivWithinAt x x' S t) :
    HasDerivWithinAt (fun s ↦ moreauEnv Φ (lam s) (x s))
      (⟪gradMoreau Φ (lam t) (x t), x'⟫_ℝ -
        (1 / 2 : ℝ) * ‖gradMoreau Φ (lam t) (x t)‖ ^ 2 * lam') S t := by
  simpa only [moreauEnv_def, gradMoreau_def] using
    VariationalAnalysis.hasDerivWithinAt_toReal_moreauYosida_comp hΦ hconv hlsc hlam_pos hlam hx

/-- Sharpened convex subgradient inequality for the Moreau envelope: for $r > 0$ and
$\Phi(y) \neq +\infty$,
$\Phi_r(x) - \mathrm{re}(\Phi(y)) + \frac{r}{2} \|\nabla \Phi_r(x)\|^2 \le
\langle \nabla \Phi_r(x), x - y \rangle$. -/
theorem moreauEnv_sub_apply_add_le_inner_gradMoreau
    {r : ℝ} {x y : H} (hr : 0 < r) (hy : Φ y ≠ ⊤) :
    moreauEnv Φ r x - (Φ y).toReal + (r / 2) * ‖gradMoreau Φ r x‖ ^ 2 ≤
      ⟪gradMoreau Φ r x, x - y⟫_ℝ := by
  rw [moreauEnv_def, gradMoreau_def]
  exact VariationalAnalysis.toReal_moreauYosida_sub_add_le_inner_gradient hΦ hconv hlsc hr hy

/-- Convex subgradient inequality against a global minimizer $z \in \arg\min_H \Phi$:
for $r > 0$, $\Phi_r(x) - \Phi^* \le \langle \nabla \Phi_r(x), x - z \rangle$. -/
theorem moreauEnv_sub_optimalValue_le_inner_gradMoreau
    {r : ℝ} {z : H} (hr : 0 < r) (hz : z ∈ argminSet Φ) (x : H) :
    moreauEnv Φ r x - optimalValue Φ ≤ ⟪gradMoreau Φ r x, x - z⟫_ℝ := by
  rw [moreauEnv_def, gradMoreau_def, optimalValue_eq_toReal_of_mem_argminSet hz]
  exact VariationalAnalysis.toReal_moreauYosida_sub_le_inner_gradient hΦ hconv hlsc hr
    (apply_ne_top_of_mem_argminSet hΦ hz)

/-- Surplus decomposition above the optimal value: for $r > 0$ and
$(\arg\min_H \Phi).\mathrm{Nonempty}$,
$\Phi_r(x) - \Phi^* = \bigl(\mathrm{re}(\Phi(\mathrm{prox}_{r\Phi}(x))) - \Phi^*\bigr) +
\frac{\|\mathrm{prox}_{r\Phi}(x) - x\|^2}{2r}$. -/
theorem moreauEnv_sub_optimalValue_eq
    (hmin : (argminSet Φ).Nonempty) {r : ℝ} (hr : 0 < r) (x : H) :
    moreauEnv Φ r x - optimalValue Φ =
      ((Φ (prox Φ r x)).toReal - optimalValue Φ) + ‖prox Φ r x - x‖ ^ 2 / (2 * r) := by
  obtain ⟨z, hz⟩ := hmin
  rw [moreauEnv_def, prox_def, optimalValue_eq_toReal_of_mem_argminSet hz]
  exact VariationalAnalysis.toReal_moreauYosida_sub_min_eq hΦ hconv hlsc hr
    (mem_argminSet_iff.1 hz) x

end MoreauVariationalIdentities

/-! ### 3. Weak Sequential Lower Semicontinuity and Minimizer Limit -/

section WeakSequentialMinimizer

/-- If $\Phi : H \to \overline{\mathbb{R}}$ is proper, norm lower semicontinuous, and has convex
real epigraph with $(\arg\min_H \Phi).\mathrm{Nonempty}$, and a sequence $u_k$ satisfies
$\Phi(u_k) \neq +\infty$, $u_k \rightharpoonup z$ weakly in $H$, and
$\mathrm{re}(\Phi(u_k)) \to \Phi^*$, then $z \in \arg\min_H \Phi$. -/
theorem mem_argminSet_of_tendsto_toWeakSpace_of_tendsto_toReal
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    (hmin : (argminSet Φ).Nonempty) {u : ℕ → H} {z : H}
    (hu_top : ∀ k, Φ (u k) ≠ ⊤)
    (hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H z)))
    (hu_val : Tendsto (fun k ↦ (Φ (u k)).toReal) atTop (𝓝 (optimalValue Φ))) :
    z ∈ argminSet Φ := by
  have hwlsc : TauCeti.IsWeakSeqLowerSemicontinuous Φ :=
    hlsc.isWeakSeqLowerSemicontinuous_of_convex_epigraph hconv
  have hle_liminf : Φ z ≤ Filter.liminf (fun k ↦ Φ (u k)) atTop :=
    TauCeti.isWeakSeqLowerSemicontinuous_iff.1 hwlsc hu_weak
  have hlim_ereal : Tendsto (fun k ↦ Φ (u k)) atTop (𝓝 (optimalValue Φ : EReal)) := by
    have hcoe : Tendsto (fun k ↦ ((Φ (u k)).toReal : EReal)) atTop (𝓝 (optimalValue Φ : EReal)) :=
      (continuous_coe_real_ereal.tendsto (optimalValue Φ)).comp hu_val
    refine hcoe.congr fun k ↦ EReal.coe_toReal (hu_top k) (hΦ.ne_bot (u k))
  rw [hlim_ereal.liminf_eq] at hle_liminf
  obtain ⟨w, hw⟩ := hmin
  rw [coe_optimalValue_eq_of_mem_argminSet hΦ hw] at hle_liminf
  rw [mem_argminSet_iff, isMinOn_univ_iff]
  intro y
  exact hle_liminf.trans (isMinOn_univ_iff.1 (mem_argminSet_iff.1 hw) y)

end WeakSequentialMinimizer

/-! ### 4. Infinite-Dimensional Hilbert-Space Bochner AC and Calculus Helpers -/

section BochnerACHelpers

/-- An indefinite Bochner interval integral representation on `[a, b]` (`a ≤ b`) is
differentiable almost everywhere on `[a, b]` with derivative equal to the integrand. -/
theorem ae_hasDerivAt_of_eq_add_intervalIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {γ v : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hv : IntervalIntegrable v volume a b)
    (hrep : ∀ t ∈ Set.Icc a b, γ t = γ a + ∫ s in a..t, v s) :
    ∀ᵐ t ∂volume.restrict (Set.Icc a b), HasDerivAt γ (v t) t := by
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
  have hae_a : ∀ᵐ t : ℝ, t ≠ a := by simp [MeasureTheory.ae_iff, MeasureTheory.measure_singleton]
  have hae_b : ∀ᵐ t : ℝ, t ≠ b := by simp [MeasureTheory.ae_iff, MeasureTheory.measure_singleton]
  filter_upwards [hv.ae_hasDerivAt_integral, hae_a, hae_b] with t ht hta htb htmem
  have hmem_u : t ∈ Set.uIcc a b := by rwa [Set.uIcc_of_le hab]
  have hderiv : HasDerivAt (fun x ↦ γ a + ∫ s in a..x, v s) (v t) t := by
    convert (hasDerivAt_const t (γ a)).add (ht hmem_u a Set.left_mem_uIcc) using 1
    simp
  have hIoo : Set.Ioo a b ∈ 𝓝 t :=
    Ioo_mem_nhds (htmem.1.lt_of_ne' hta) (htmem.2.lt_of_ne htb)
  exact hderiv.congr_of_eventuallyEq
    (Filter.mem_of_superset hIoo fun x hx ↦ hrep x (Set.Ioo_subset_Icc_self hx))

/-- Any curve admitting an indefinite Bochner interval integral representation on `[a, b]`
(`a ≤ b`) is absolutely continuous on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_of_eq_add_intervalIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ v : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hv : IntervalIntegrable v volume a b)
    (hrep : ∀ t ∈ Set.Icc a b, γ t = γ a + ∫ s in a..t, v s) :
    AbsolutelyContinuousOnInterval γ a b := by
  have hac : AbsolutelyContinuousOnInterval (fun t ↦ γ a + ∫ s in a..t, v s) a b :=
    (LipschitzWith.const (γ a)).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (hv.absolutelyContinuousOnInterval_intervalIntegral' Set.left_mem_uIcc)
  exact hac.congr fun t ht ↦ (hrep t (by rwa [Set.uIcc_of_le hab] at ht)).symm

/-- Fundamental theorem of calculus on `[a, b]` (`a ≤ b`) for a Banach-space curve having a
within-`[a, b]` derivative with interval-integrable velocity. -/
theorem eq_add_intervalIntegral_of_hasDerivWithinAt_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {γ γ' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt γ (γ' t) (Set.Icc a b) t)
    (hint : IntervalIntegrable γ' volume a b) :
    ∀ t ∈ Set.Icc a b, γ t = γ a + ∫ s in a..t, γ' s := by
  intro t ht
  have hcont : ContinuousOn γ (Set.Icc a b) := fun s hs ↦ (hderiv s hs).continuousWithinAt
  have hsub_uIcc : Set.uIcc a t ⊆ Set.uIcc a b :=
    Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rwa [Set.uIcc_of_le hab])
  have hftc : ∫ s in a..t, γ' s = γ t - γ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hcont.mono (Set.Icc_subset_Icc_right ht.2))
      (fun s hs ↦ (hderiv s ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
      (hint.mono_set hsub_uIcc)
  rw [hftc, add_sub_cancel]

/-- Bochner scalar-vector product rule in integral form on `[a, b]` (`a ≤ b`) for an arbitrary
complete real normed space `E`, proved via `StrongDual ℝ E` and `SeparatingDual`. -/
theorem bochner_smul_integral_eq_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : ℝ → ℝ} {g g' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hφ : AbsolutelyContinuousOnInterval φ a b) (hg' : IntervalIntegrable g' volume a b)
    (hg_rep : ∀ t ∈ Set.Icc a b, g t = g a + ∫ s in a..t, g' s) :
    IntervalIntegrable (fun s ↦ deriv φ s • g s + φ s • g' s) volume a b ∧
      ∀ t ∈ Set.Icc a b,
        φ t • g t = φ a • g a + ∫ s in a..t, (deriv φ s • g s + φ s • g' s) := by
  have hg_ac : AbsolutelyContinuousOnInterval g a b :=
    absolutelyContinuousOnInterval_of_eq_add_intervalIntegral hab hg' hg_rep
  have hg_deriv : ∀ᵐ s ∂volume.restrict (Set.Icc a b), HasDerivAt g (g' s) s :=
    ae_hasDerivAt_of_eq_add_intervalIntegral hab hg' hg_rep
  have hint : IntervalIntegrable (fun s ↦ deriv φ s • g s + φ s • g' s) volume a b :=
    (hφ.intervalIntegrable_deriv.smul_continuousOn hg_ac.continuousOn).add
      (hg'.continuousOn_smul hφ.continuousOn)
  refine ⟨hint, fun t ht ↦ ?_⟩
  rw [← sub_eq_iff_eq_add']
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ : StrongDual ℝ E ↦ ?_
  have hsub_uIcc : Set.uIcc a t ⊆ Set.uIcc a b :=
    Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rwa [Set.uIcc_of_le hab])
  have hint_t : IntervalIntegrable (fun s ↦ deriv φ s • g s + φ s • g' s) volume a t :=
    hint.mono_set hsub_uIcc
  rw [← ℓ.intervalIntegral_comp_comm hint_t]
  let ψ : ℝ → ℝ := fun s ↦ ℓ (g s)
  have hψ_ac : AbsolutelyContinuousOnInterval ψ a t :=
    ℓ.lipschitzWith.comp_absolutelyContinuousOnInterval (hg_ac.mono hsub_uIcc)
  have hφ_t : AbsolutelyContinuousOnInterval φ a t := hφ.mono hsub_uIcc
  have hprod := hφ_t.integral_deriv_mul_eq_sub hψ_ac
  have hae_uIoc : ∀ᵐ s, s ∈ Set.uIoc a t → deriv ψ s = ℓ (g' s) := by
    have hsub_Icc : Set.uIoc a t ⊆ Set.Icc a b :=
      Set.uIoc_subset_uIcc.trans (by rwa [Set.uIcc_of_le hab] at hsub_uIcc)
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc] at hg_deriv
    filter_upwards [hg_deriv] with s hs hmem
    have hdg : HasDerivAt g (g' s) s := hs (hsub_Icc hmem)
    exact (ℓ.hasFDerivAt.comp_hasDerivAt s hdg).deriv
  have hcongr : (∫ s in a..t, ℓ (deriv φ s • g s + φ s • g' s)) =
      ∫ s in a..t, (deriv φ s * ψ s + φ s * deriv ψ s) := by
    refine intervalIntegral.integral_congr_ae (hae_uIoc.mono fun s hs hmem ↦ ?_)
    simp only [map_add, map_smul, smul_eq_mul, ψ, hs hmem]
  rw [hcongr, hprod, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Absolute continuity and a.e. product-rule derivative for `t ↦ φ t • g t` on `[a, b]`
(`a ≤ b`) in an arbitrary real Banach space `E`. -/
theorem bochner_smul_ac_and_ae_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : ℝ → ℝ} {g g' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hφ : AbsolutelyContinuousOnInterval φ a b) (hg' : IntervalIntegrable g' volume a b)
    (hg_rep : ∀ t ∈ Set.Icc a b, g t = g a + ∫ s in a..t, g' s) :
    AbsolutelyContinuousOnInterval (fun t ↦ φ t • g t) a b ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc a b),
        HasDerivAt (fun s ↦ φ s • g s) (deriv φ t • g t + φ t • g' t) t := by
  obtain ⟨hint, hrep⟩ := bochner_smul_integral_eq_sub hab hφ hg' hg_rep
  exact ⟨absolutelyContinuousOnInterval_of_eq_add_intervalIntegral hab hint hrep,
    ae_hasDerivAt_of_eq_add_intervalIntegral hab hint hrep⟩

private lemma norm_sub_le_integral_norm_of_eq_add_intervalIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y y' : ℝ → E} {a b s t : ℝ} (hab : a ≤ b)
    (hy' : IntervalIntegrable y' volume a b)
    (hy_rep : ∀ u ∈ Set.Icc a b, y u = y a + ∫ r in a..u, y' r)
    (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hst : s ≤ t) :
    ‖y s - y t‖ ≤ ∫ u in s..t, ‖y' u‖ := by
  have h_as : IntervalIntegrable y' volume a s :=
    hy'.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rwa [Set.uIcc_of_le hab]))
  have h_at : IntervalIntegrable y' volume a t :=
    hy'.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rwa [Set.uIcc_of_le hab]))
  have hdiff : y t - y s = ∫ u in s..t, y' u := by
    rw [hy_rep t ht, hy_rep s hs, add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left h_at h_as
  rw [norm_sub_rev, hdiff]
  exact intervalIntegral.norm_integral_le_integral_norm hst

private lemma abs_sub_le_integral_norm_deriv
    {lam : ℝ → ℝ} {a b s t : ℝ} (hab : a ≤ b)
    (hlam : AbsolutelyContinuousOnInterval lam a b)
    (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hst : s ≤ t) :
    |lam s - lam t| ≤ ∫ u in s..t, ‖deriv lam u‖ := by
  have hsub_uIcc : Set.uIcc s t ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le hst, Set.uIcc_of_le hab]
    exact Set.Icc_subset_Icc hs.1 ht.2
  have hdiff : lam t - lam s = ∫ u in s..t, deriv lam u :=
    ((hlam.mono hsub_uIcc).integral_deriv_eq_sub).symm
  rw [abs_sub_comm, hdiff, ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_integral_norm hst

private lemma ac_of_weighted_integral_norm_bound
    {F E₁ E₂ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {γ : ℝ → F} {f₁ : ℝ → E₁} {f₂ : ℝ → E₂} {c₁ c₂ a b : ℝ} (hab : a ≤ b)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hf₁ : IntervalIntegrable f₁ volume a b) (hf₂ : IntervalIntegrable f₂ volume a b)
    (hbound : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≤ t →
      ‖γ s - γ t‖ ≤ c₁ * (∫ u in s..t, ‖f₁ u‖) + c₂ * (∫ u in s..t, ‖f₂ u‖)) :
    AbsolutelyContinuousOnInterval γ a b ∧
      ∃ v : ℝ → F, IntervalIntegrable v volume a b ∧
        (∀ t ∈ Set.Icc a b, γ t = γ a + ∫ s in a..t, v s) ∧
        ∀ᵐ t ∂volume.restrict (Set.Icc a b), HasDerivAt γ (v t) t := by
  let fμ : ℝ → ℝ := fun u ↦ c₁ * ‖f₁ u‖ + c₂ * ‖f₂ u‖
  have hfμ_int : IntervalIntegrable fμ volume a b :=
    (hf₁.norm.const_mul c₁).add (hf₂.norm.const_mul c₂)
  let μ : ℝ → ℝ := fun t ↦ ∫ u in a..t, fμ u
  have hμ_ac : AbsolutelyContinuousOnInterval μ a b :=
    hfμ_int.absolutelyContinuousOnInterval_intervalIntegral' Set.left_mem_uIcc
  have hμ_mono : MonotoneOn μ (Set.Icc a b) :=
    TauCeti.intervalIntegral.monotoneOn_primitive_of_nonneg
      (Eventually.of_forall fun _ ↦ by dsimp only [fμ]; positivity) hfμ_int
  refine ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_norm_sub_le
    hab zero_le_one le_rfl hμ_ac hμ_mono fun s hs t ht ↦ ?_
  wlog hst : s ≤ t generalizing s t
  · rw [norm_sub_rev, abs_sub_comm (μ s), abs_sub_comm s t]
    exact this t ht s hs (le_of_not_ge hst)
  have h_as : IntervalIntegrable fμ volume a s :=
    hfμ_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rwa [Set.uIcc_of_le hab]))
  have h_at : IntervalIntegrable fμ volume a t :=
    hfμ_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rwa [Set.uIcc_of_le hab]))
  have hsub_uIcc : Set.uIcc s t ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le hst, Set.uIcc_of_le hab]
    exact Set.Icc_subset_Icc hs.1 ht.2
  have hμ_diff : μ t - μ s = c₁ * (∫ u in s..t, ‖f₁ u‖) + c₂ * (∫ u in s..t, ‖f₂ u‖) := by
    dsimp only [μ]
    rw [intervalIntegral.integral_interval_sub_left h_at h_as]
    dsimp only [fμ]
    rw [intervalIntegral.integral_add ((hf₁.norm.mono_set hsub_uIcc).const_mul c₁)
        ((hf₂.norm.mono_set hsub_uIcc).const_mul c₂),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [one_mul, zero_mul, add_zero, abs_sub_comm (μ s) (μ t),
    abs_of_nonneg (sub_nonneg.2 (hμ_mono hs ht hst)), hμ_diff]
  exact hbound s hs t ht hst

private lemma exists_gradMoreau_bounds_on_Icc
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    {lam : ℝ → ℝ} {x : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hlam_ac : AbsolutelyContinuousOnInterval lam a b)
    (hlam_pos : ∀ t ∈ Set.Icc a b, 0 < lam t)
    (hx_cont : ContinuousOn x (Set.Icc a b)) :
    ∃ lam0 lam1 R M : ℝ, 0 < lam0 ∧ 0 ≤ R ∧ 0 ≤ M ∧
      (∀ t ∈ Set.Icc a b, lam t ∈ Set.Icc lam0 lam1) ∧
      (∀ t ∈ Set.Icc a b, ‖x t‖ ≤ R) ∧
      (∀ {r : ℝ} {z : H}, lam0 ≤ r → ‖z‖ ≤ R → ‖gradMoreau Φ r z‖ ≤ M) := by
  have hlam_cont : ContinuousOn lam (Set.Icc a b) := by
    simpa only [Set.uIcc_of_le hab] using hlam_ac.continuousOn
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨a, Set.left_mem_Icc.2 hab⟩ hlam_cont
  obtain ⟨t₁, _, ht₁_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, Set.left_mem_Icc.2 hab⟩ hlam_cont
  obtain ⟨R_raw, hR_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  set lam0 : ℝ := lam t₀
  set R : ℝ := max R_raw 0
  set M : ℝ := ‖gradMoreau Φ lam0 0‖ + lam0⁻¹ * R
  have hlam0_pos : 0 < lam0 := hlam_pos t₀ ht₀_mem
  have hR_nn : 0 ≤ R := le_max_right _ _
  refine ⟨lam0, lam t₁, R, M, hlam0_pos, hR_nn, by positivity,
    fun t ht ↦ ⟨ht₀_min ht, ht₁_max ht⟩,
    fun t ht ↦ (hR_raw t ht).trans (le_max_left _ _), fun {r z} hr hz ↦ ?_⟩
  have h1 := norm_gradMoreau_le_add_inv_mul_norm hΦ hconv hlsc hlam0_pos hr z
  have h2 : lam0⁻¹ * ‖z‖ ≤ lam0⁻¹ * R :=
    mul_le_mul_of_nonneg_left hz (inv_nonneg.2 hlam0_pos.le)
  linarith

/-- Absolute continuity and a.e. inner-product derivative for `t ↦ ⟪y₁ t, y₂ t⟫_ℝ` on `[a, b]`
(`a ≤ b`) in an arbitrary complete real inner product space `H`. -/
theorem ac_inner_and_ae_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {y₁ y₁' y₂ y₂' : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hy₁' : IntervalIntegrable y₁' volume a b)
    (hy₁_rep : ∀ t ∈ Set.Icc a b, y₁ t = y₁ a + ∫ s in a..t, y₁' s)
    (hy₂' : IntervalIntegrable y₂' volume a b)
    (hy₂_rep : ∀ t ∈ Set.Icc a b, y₂ t = y₂ a + ∫ s in a..t, y₂' s) :
    AbsolutelyContinuousOnInterval (fun t ↦ ⟪y₁ t, y₂ t⟫_ℝ) a b ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc a b),
        HasDerivAt (fun s ↦ ⟪y₁ s, y₂ s⟫_ℝ) (⟪y₁' t, y₂ t⟫_ℝ + ⟪y₁ t, y₂' t⟫_ℝ) t := by
  have hy₁_ac := absolutelyContinuousOnInterval_of_eq_add_intervalIntegral hab hy₁' hy₁_rep
  have hy₂_ac := absolutelyContinuousOnInterval_of_eq_add_intervalIntegral hab hy₂' hy₂_rep
  obtain ⟨M₁_raw, hM₁_raw⟩ := hy₁_ac.exists_bound
  obtain ⟨M₂_raw, hM₂_raw⟩ := hy₂_ac.exists_bound
  set M₁ : ℝ := max M₁_raw 0
  set M₂ : ℝ := max M₂_raw 0
  have hM₁ : ∀ t ∈ Set.Icc a b, ‖y₁ t‖ ≤ M₁ := fun t ht ↦
    (hM₁_raw t (by rwa [Set.uIcc_of_le hab])).trans (le_max_left _ _)
  have hM₂ : ∀ t ∈ Set.Icc a b, ‖y₂ t‖ ≤ M₂ := fun t ht ↦
    (hM₂_raw t (by rwa [Set.uIcc_of_le hab])).trans (le_max_left _ _)
  have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
  have hM₂_nn : 0 ≤ M₂ := le_max_right _ _
  have hac := (ac_of_weighted_integral_norm_bound hab hM₂_nn hM₁_nn hy₁' hy₂'
    fun s hs t ht hst ↦ by
      have hsplit : ⟪y₁ s, y₂ s⟫_ℝ - ⟪y₁ t, y₂ t⟫_ℝ =
          ⟪y₁ s - y₁ t, y₂ t⟫_ℝ + ⟪y₁ s, y₂ s - y₂ t⟫_ℝ := by
        rw [inner_sub_left, inner_sub_right]
        ring
      have hnorm₁ := norm_sub_le_integral_norm_of_eq_add_intervalIntegral hab hy₁' hy₁_rep hs ht hst
      have hnorm₂ := norm_sub_le_integral_norm_of_eq_add_intervalIntegral hab hy₂' hy₂_rep hs ht hst
      have hint_nn₁ : 0 ≤ ∫ u in s..t, ‖y₁' u‖ :=
        intervalIntegral.integral_nonneg hst fun _ _ ↦ norm_nonneg _
      rw [hsplit, Real.norm_eq_abs]
      calc
        |⟪y₁ s - y₁ t, y₂ t⟫_ℝ + ⟪y₁ s, y₂ s - y₂ t⟫_ℝ|
            ≤ |⟪y₁ s - y₁ t, y₂ t⟫_ℝ| + |⟪y₁ s, y₂ s - y₂ t⟫_ℝ| := abs_add_le _ _
        _ ≤ ‖y₁ s - y₁ t‖ * ‖y₂ t‖ + ‖y₁ s‖ * ‖y₂ s - y₂ t‖ :=
            add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
        _ ≤ (∫ u in s..t, ‖y₁' u‖) * M₂ + M₁ * (∫ u in s..t, ‖y₂' u‖) :=
            add_le_add (mul_le_mul hnorm₁ (hM₂ t ht) (norm_nonneg _) hint_nn₁)
              (mul_le_mul (hM₁ s hs) hnorm₂ (norm_nonneg _) hM₁_nn)
        _ = M₂ * (∫ u in s..t, ‖y₁' u‖) + M₁ * (∫ u in s..t, ‖y₂' u‖) := by ring).1
  refine ⟨hac, ?_⟩
  have hy₁_d := ae_hasDerivAt_of_eq_add_intervalIntegral hab hy₁' hy₁_rep
  have hy₂_d := ae_hasDerivAt_of_eq_add_intervalIntegral hab hy₂' hy₂_rep
  filter_upwards [hy₁_d, hy₂_d] with t ht₁ ht₂
  simpa only [add_comm] using ht₁.inner ℝ ht₂

/-- Absolute continuity and a.e. derivative of `t ↦ ‖y t‖ ^ 2` on `[a, b]` (`a ≤ b`) for a
Hilbert-space curve admitting a Bochner integral representation. -/
theorem ac_norm_sq_and_ae_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {y y' : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hy' : IntervalIntegrable y' volume a b)
    (hy_rep : ∀ t ∈ Set.Icc a b, y t = y a + ∫ s in a..t, y' s) :
    AbsolutelyContinuousOnInterval (fun t ↦ ‖y t‖ ^ 2) a b ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc a b),
        HasDerivAt (fun s ↦ ‖y s‖ ^ 2) (2 * ⟪y t, y' t⟫_ℝ) t := by
  obtain ⟨hac, hae⟩ := ac_inner_and_ae_hasDerivAt hab hy' hy_rep hy' hy_rep
  simp_rw [real_inner_self_eq_norm_sq] at hac hae
  refine ⟨hac, hae.mono fun t ht ↦ ?_⟩
  refine ht.congr_deriv ?_
  rw [real_inner_comm (y' t) (y t), two_mul]

/-- A curve on `[a, b]` (`a ≤ b`) with within-`[a, b]` derivative bounded by `K : ℝ≥0` is
`K`-Lipschitz on `[a, b]`. -/
theorem lipschitzOnWith_Icc_of_hasDerivWithinAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x x' : ℝ → E} {K : ℝ≥0} {a b : ℝ}
    (hx_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt x (x' t) (Set.Icc a b) t)
    (hx'_bound : ∀ t ∈ Set.Icc a b, ‖x' t‖ ≤ K) :
    LipschitzOnWith K x (Set.Icc a b) :=
  (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hx_deriv
    fun t ht ↦ by simpa only [← coe_nnNorm, NNReal.coe_le_coe] using hx'_bound t ht

/-- For an AC positive schedule `lam` and a Lipschitz curve `x` on `[a, b]` (`a ≤ b`),
`t ↦ gradMoreau Φ (lam t) (x t)` is absolutely continuous on `[a, b]` with an
interval-integrable Bochner velocity `g'` and `HasDerivAt` a.e. on `[a, b]`. -/
theorem gradMoreau_comp_ac_and_ae_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    {lam : ℝ → ℝ} {x : ℝ → H} {K : ℝ≥0} {a b : ℝ} (hab : a ≤ b)
    (hlam_ac : AbsolutelyContinuousOnInterval lam a b)
    (hlam_pos : ∀ t ∈ Set.Icc a b, 0 < lam t)
    (hx_lip : LipschitzOnWith K x (Set.Icc a b)) :
    AbsolutelyContinuousOnInterval (fun t ↦ gradMoreau Φ (lam t) (x t)) a b ∧
      ∃ g' : ℝ → H, IntervalIntegrable g' volume a b ∧
        (∀ t ∈ Set.Icc a b,
          gradMoreau Φ (lam t) (x t) = gradMoreau Φ (lam a) (x a) + ∫ s in a..t, g' s) ∧
        ∀ᵐ t ∂volume.restrict (Set.Icc a b),
          HasDerivAt (fun s ↦ gradMoreau Φ (lam s) (x s)) (g' t) t := by
  obtain ⟨lam0, _, R, M, hlam0_pos, _, hM_nn, hlam_mem, hR, hG_bound⟩ :=
    exists_gradMoreau_bounds_on_Icc hΦ hconv hlsc hab hlam_ac hlam_pos hx_lip.continuousOn
  set C₁ : ℝ := (2 / lam0) * M
  set C₂ : ℝ := lam0⁻¹ * K
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_norm_sub_abs_sub
    hab hC₁ hC₂ hlam_ac fun s hs t ht ↦ ?_
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (gradMoreau Φ (lam s) (x s)) (gradMoreau Φ (lam s) (x t)) (gradMoreau Φ (lam t) (x t))
  have hspatial : ‖gradMoreau Φ (lam s) (x s) - gradMoreau Φ (lam s) (x t)‖ ≤ C₂ * |s - t| := by
    have h1 := norm_gradMoreau_sub_gradMoreau_le hΦ hconv hlsc (hlam_pos s hs) (x s) (x t)
    have h2 : (lam s)⁻¹ ≤ lam0⁻¹ := inv_anti₀ hlam0_pos (hlam_mem s hs).1
    have h3 : ‖x s - x t‖ ≤ (K : ℝ) * |s - t| := by
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hx_lip.dist_le_mul s hs t ht
    calc
      ‖gradMoreau Φ (lam s) (x s) - gradMoreau Φ (lam s) (x t)‖
          ≤ (lam s)⁻¹ * ‖x s - x t‖ := h1
      _ ≤ lam0⁻¹ * ((K : ℝ) * |s - t|) :=
          mul_le_mul h2 h3 (norm_nonneg _) (inv_nonneg.2 hlam0_pos.le)
      _ = C₂ * |s - t| := by ring
  have hparam :
      ‖gradMoreau Φ (lam s) (x t) - gradMoreau Φ (lam t) (x t)‖ ≤ C₁ * |lam s - lam t| := by
    have h1 := norm_gradMoreau_sub_le hΦ hconv hlsc (hlam_pos s hs) (hlam_pos t ht) (x t)
    have h2 : 2 / lam t ≤ 2 / lam0 :=
      div_le_div_of_nonneg_left zero_le_two hlam0_pos (hlam_mem t ht).1
    have h3 : ‖gradMoreau Φ (lam s) (x t)‖ ≤ M := hG_bound (hlam_mem s hs).1 (hR t ht)
    calc
      ‖gradMoreau Φ (lam s) (x t) - gradMoreau Φ (lam t) (x t)‖
          ≤ (2 / lam t) * |lam s - lam t| * ‖gradMoreau Φ (lam s) (x t)‖ := h1
      _ ≤ (2 / lam0) * |lam s - lam t| * M := by gcongr
      _ = C₁ * |lam s - lam t| := by ring
  linarith

/-- Specialization of `Papers.arxiv_2203_00711.gradMoreau_comp_ac_and_ae_hasDerivAt` when `x` has
a
continuous within-`[a, b]` derivative on `[a, b]` (`a ≤ b`). -/
theorem gradMoreau_comp_ac_and_ae_hasDerivAt_of_hasDerivWithinAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    {lam : ℝ → ℝ} {x x' : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hlam_ac : AbsolutelyContinuousOnInterval lam a b)
    (hlam_pos : ∀ t ∈ Set.Icc a b, 0 < lam t)
    (hx_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt x (x' t) (Set.Icc a b) t)
    (hx'_cont : ContinuousOn x' (Set.Icc a b)) :
    AbsolutelyContinuousOnInterval (fun t ↦ gradMoreau Φ (lam t) (x t)) a b ∧
      ∃ g' : ℝ → H, IntervalIntegrable g' volume a b ∧
        (∀ t ∈ Set.Icc a b,
          gradMoreau Φ (lam t) (x t) = gradMoreau Φ (lam a) (x a) + ∫ s in a..t, g' s) ∧
        ∀ᵐ t ∂volume.restrict (Set.Icc a b),
          HasDerivAt (fun s ↦ gradMoreau Φ (lam s) (x s)) (g' t) t := by
  obtain ⟨K_raw, hK_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hx'_cont
  have hx_lip := lipschitzOnWith_Icc_of_hasDerivWithinAt hx_deriv
    (K := K_raw.toNNReal) fun t ht ↦ (hK_raw t ht).trans (Real.le_coe_toNNReal K_raw)
  exact gradMoreau_comp_ac_and_ae_hasDerivAt hΦ hconv hlsc hab hlam_ac hlam_pos hx_lip

/-- Bochner-integral variant of `Papers.arxiv_2203_00711.gradMoreau_comp_ac_and_ae_hasDerivAt` for
an
arbitrary curve `x` admitting `x t = x a + ∫ s in a..t, x' s` on `[a, b]` (`a ≤ b`). -/
theorem gradMoreau_comp_ac_and_ae_hasDerivAt_of_eq_add_intervalIntegral
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    {lam : ℝ → ℝ} {x x' : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hlam_ac : AbsolutelyContinuousOnInterval lam a b)
    (hlam_pos : ∀ t ∈ Set.Icc a b, 0 < lam t)
    (hx' : IntervalIntegrable x' volume a b)
    (hx_rep : ∀ t ∈ Set.Icc a b, x t = x a + ∫ s in a..t, x' s) :
    AbsolutelyContinuousOnInterval (fun t ↦ gradMoreau Φ (lam t) (x t)) a b ∧
      ∃ g' : ℝ → H, IntervalIntegrable g' volume a b ∧
        (∀ t ∈ Set.Icc a b,
          gradMoreau Φ (lam t) (x t) = gradMoreau Φ (lam a) (x a) + ∫ s in a..t, g' s) ∧
        ∀ᵐ t ∂volume.restrict (Set.Icc a b),
          HasDerivAt (fun s ↦ gradMoreau Φ (lam s) (x s)) (g' t) t := by
  have hx_cont : ContinuousOn x (Set.Icc a b) := by
    simpa only [Set.uIcc_of_le hab] using
      (absolutelyContinuousOnInterval_of_eq_add_intervalIntegral hab hx' hx_rep).continuousOn
  obtain ⟨lam0, _, R, M, hlam0_pos, _, hM_nn, hlam_mem, hR, hG_bound⟩ :=
    exists_gradMoreau_bounds_on_Icc hΦ hconv hlsc hab hlam_ac hlam_pos hx_cont
  set C₁ : ℝ := (2 / lam0) * M
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ac_of_weighted_integral_norm_bound hab (inv_nonneg.2 hlam0_pos.le) hC₁
    hx' hlam_ac.intervalIntegrable_deriv fun s hs t ht hst ↦ ?_
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (gradMoreau Φ (lam s) (x s)) (gradMoreau Φ (lam s) (x t)) (gradMoreau Φ (lam t) (x t))
  have hnorm_x := norm_sub_le_integral_norm_of_eq_add_intervalIntegral hab hx' hx_rep hs ht hst
  have hnorm_lam := abs_sub_le_integral_norm_deriv hab hlam_ac hs ht hst
  have hspatial : ‖gradMoreau Φ (lam s) (x s) - gradMoreau Φ (lam s) (x t)‖ ≤
      lam0⁻¹ * ∫ u in s..t, ‖x' u‖ := by
    have h1 := norm_gradMoreau_sub_gradMoreau_le hΦ hconv hlsc (hlam_pos s hs) (x s) (x t)
    have h2 : (lam s)⁻¹ ≤ lam0⁻¹ := inv_anti₀ hlam0_pos (hlam_mem s hs).1
    exact h1.trans (mul_le_mul h2 hnorm_x (norm_nonneg _) (inv_nonneg.2 hlam0_pos.le))
  have hparam : ‖gradMoreau Φ (lam s) (x t) - gradMoreau Φ (lam t) (x t)‖ ≤
      C₁ * ∫ u in s..t, ‖deriv lam u‖ := by
    have h1 := norm_gradMoreau_sub_le hΦ hconv hlsc (hlam_pos s hs) (hlam_pos t ht) (x t)
    have h2 : 2 / lam t ≤ 2 / lam0 :=
      div_le_div_of_nonneg_left zero_le_two hlam0_pos (hlam_mem t ht).1
    have h3 : ‖gradMoreau Φ (lam s) (x t)‖ ≤ M := hG_bound (hlam_mem s hs).1 (hR t ht)
    have hlam_nn : 0 ≤ ∫ u in s..t, ‖deriv lam u‖ :=
      intervalIntegral.integral_nonneg hst fun _ _ ↦ norm_nonneg _
    calc
      ‖gradMoreau Φ (lam s) (x t) - gradMoreau Φ (lam t) (x t)‖
          ≤ (2 / lam t) * |lam s - lam t| * ‖gradMoreau Φ (lam s) (x t)‖ := h1
      _ ≤ (2 / lam0) * (∫ u in s..t, ‖deriv lam u‖) * M := by gcongr
      _ = C₁ * ∫ u in s..t, ‖deriv lam u‖ := by ring
  linarith

/-- For an AC positive schedule `lam` and a curve `x` admitting a Bochner integral representation
`x t = x a + ∫ s in a..t, x' s` on `[a, b]` (`a ≤ b`), `t ↦ moreauEnv Φ (lam t) (x t)` is
absolutely continuous on `[a, b]` and has derivative
`⟪gradMoreau Φ (lam t) (x t), x' t⟫_ℝ - (1 / 2) * ‖gradMoreau Φ (lam t) (x t)‖ ^ 2 * deriv lam t`
a.e. on `[a, b]`. -/
theorem moreauEnv_comp_ac_and_ae_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    {lam : ℝ → ℝ} {x x' : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hlam_ac : AbsolutelyContinuousOnInterval lam a b)
    (hlam_pos : ∀ t ∈ Set.Icc a b, 0 < lam t)
    (hx' : IntervalIntegrable x' volume a b)
    (hx_rep : ∀ t ∈ Set.Icc a b, x t = x a + ∫ s in a..t, x' s) :
    AbsolutelyContinuousOnInterval (fun t ↦ moreauEnv Φ (lam t) (x t)) a b ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc a b),
        HasDerivAt (fun s ↦ moreauEnv Φ (lam s) (x s))
          (⟪gradMoreau Φ (lam t) (x t), x' t⟫_ℝ -
            (1 / 2 : ℝ) * ‖gradMoreau Φ (lam t) (x t)‖ ^ 2 * deriv lam t) t := by
  have hx_cont : ContinuousOn x (Set.Icc a b) := by
    simpa only [Set.uIcc_of_le hab] using
      (absolutelyContinuousOnInterval_of_eq_add_intervalIntegral hab hx' hx_rep).continuousOn
  obtain ⟨lam0, lam1, R, M, hlam0_pos, _, hM_nn, hlam_mem, hR, hG_bound⟩ :=
    exists_gradMoreau_bounds_on_Icc hΦ hconv hlsc hab hlam_ac hlam_pos hx_cont
  have hM2_nn : 0 ≤ (1 / 2 : ℝ) * M ^ 2 := by positivity
  have hac := (ac_of_weighted_integral_norm_bound hab hM_nn hM2_nn
    hx' hlam_ac.intervalIntegrable_deriv fun s hs t ht hst ↦ by
      have hspatial :
          ‖moreauEnv Φ (lam s) (x s) - moreauEnv Φ (lam s) (x t)‖ ≤ M * ‖x s - x t‖ := by
        have hτs : 0 < (lam s).toNNReal := Real.toNNReal_pos.2 (hlam_pos s hs)
        have hderiv : ∀ z ∈ Metric.closedBall (0 : H) R,
            HasFDerivWithinAt (fun w ↦ moreauEnv Φ (lam s) w)
              (InnerProductSpace.toDual ℝ H (gradMoreau Φ (lam s) z))
              (Metric.closedBall (0 : H) R) z := fun z _ ↦ by
          have hg := VariationalAnalysis.hasGradientAt_toReal_moreauYosida hΦ hconv hlsc hτs z
          have hfg := hg.hasFDerivAt
          rw [← hg.gradient, ← gradMoreau_def] at hfg
          simpa only [moreauEnv_def] using hfg.hasFDerivWithinAt
        exact (convex_closedBall (0 : H) R).norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv
          (fun z hz ↦ by
            rw [LinearIsometryEquiv.norm_map]
            exact hG_bound (hlam_mem s hs).1
              (by simpa [Metric.mem_closedBall, dist_zero_right] using hz))
          (Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hR t ht))
          (Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hR s hs))
      have hparam : ‖moreauEnv Φ (lam s) (x t) - moreauEnv Φ (lam t) (x t)‖ ≤
          ((1 / 2 : ℝ) * M ^ 2) * |lam s - lam t| := by
        have hderiv : ∀ r ∈ Set.Icc lam0 lam1,
            HasDerivWithinAt (fun u : ℝ ↦ moreauEnv Φ u (x t))
              (-(1 / 2 : ℝ) * ‖gradMoreau Φ r (x t)‖ ^ 2) (Set.Icc lam0 lam1) r := fun r hr ↦
          (hasDerivAt_moreauEnv_param hΦ hconv hlsc (hlam0_pos.trans_le hr.1)
            (x t)).hasDerivWithinAt
        have hmvt := (convex_Icc lam0 lam1).norm_image_sub_le_of_norm_hasDerivWithin_le
          (C := (1 / 2 : ℝ) * M ^ 2) hderiv
          (fun r hr ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity),
              abs_of_nonneg (sq_nonneg _)]
            have hsq : ‖gradMoreau Φ r (x t)‖ ^ 2 ≤ M ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hG_bound hr.1 (hR t ht)) 2
            exact mul_le_mul_of_nonneg_left hsq (by positivity))
          (hlam_mem t ht) (hlam_mem s hs)
        simpa only [Real.norm_eq_abs] using hmvt
      have hnorm_x := norm_sub_le_integral_norm_of_eq_add_intervalIntegral hab hx' hx_rep hs ht hst
      have hnorm_lam := abs_sub_le_integral_norm_deriv hab hlam_ac hs ht hst
      calc
        ‖moreauEnv Φ (lam s) (x s) - moreauEnv Φ (lam t) (x t)‖
            ≤ ‖moreauEnv Φ (lam s) (x s) - moreauEnv Φ (lam s) (x t)‖ +
                ‖moreauEnv Φ (lam s) (x t) - moreauEnv Φ (lam t) (x t)‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ M * ‖x s - x t‖ + ((1 / 2 : ℝ) * M ^ 2) * |lam s - lam t| :=
            add_le_add hspatial hparam
        _ ≤ M * (∫ u in s..t, ‖x' u‖) + ((1 / 2 : ℝ) * M ^ 2) * (∫ u in s..t, ‖deriv lam u‖) :=
            add_le_add (mul_le_mul_of_nonneg_left hnorm_x hM_nn)
              (mul_le_mul_of_nonneg_left hnorm_lam (by positivity))).1
  refine ⟨hac, ?_⟩
  have hlam_diff : ∀ᵐ t ∂volume.restrict (Set.Icc a b), DifferentiableAt ℝ lam t := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hlam_ac.ae_differentiableAt] with t ht htmem
    exact ht (by rwa [Set.uIcc_of_le hab])
  have hx_d := ae_hasDerivAt_of_eq_add_intervalIntegral hab hx' hx_rep
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc, hlam_diff, hx_d] with
    t ht hlam_d hx_dt
  exact hasDerivAt_moreauEnv_comp hΦ hconv hlsc (hlam_pos t ht) hlam_d.hasDerivAt hx_dt

end BochnerACHelpers

end Papers.arxiv_2203_00711

end
