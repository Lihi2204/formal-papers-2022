module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge González-Camus, "Well-posedness for
   Cauchy fractional problems involving discrete convolution operators", arXiv:2207.14110,
   https://arxiv.org/abs/2207.14110. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14110.DiscreteConvolution
public import Papers.arxiv_2207_14110.WrightIntegrals
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Fractional Resolvent Kernels, Shifted Nonlinearity, and Scalar Resolvents

Section 3 preliminaries of Jorge González-Camus (`arXiv:2207.14110`), in Lean with standard Lean
axioms: the order interval $\mathcal{L}_\gamma$ (`LSet`), shifted nonlinearity
$F(x, s) = \rho s + f(x, s)$ (`shiftedNonlin`, `lemmaF`, `shiftedNonlin_sub_le_mvt`), subordinated
discrete convolution kernels `resolventKernel` ($S_\beta$) and `integralResolventKernel` ($P_\beta$)
for $0 < \beta \le 1$, their Mittag–Leffler expansions, reparameterizations, operator-norm bounds,
continuity, and scalar $-\rho I$ resolvents `scalarResolvent` ($S_\beta^\rho$) and
`scalarIntegralResolvent` ($P_\beta^\rho$) satisfying
$\rho \int_0^t P_\beta^\rho(t - s)\,\mathrm{d}s = 1 - S_\beta^\rho(t)$.

## Main declarations

* `LSet`, `shiftedNonlin`, `lemmaF`, `shiftedNonlin_le_const`, `shiftedNonlin_sub_le_mvt`,
  `abs_shiftedNonlin_sub_le_mvt`.
* `resolventKernel`, `integralResolventKernel`, `hasSum_resolventKernel`,
  `hasSum_integralResolventKernel`, `resolventKernel_eq_integral_reparam`,
  `integralResolventKernel_eq_integral_reparam`, `norm_resolventKernel_le`,
  `norm_integralResolventKernel_le`, `continuousOn_resolventKernel`,
  `continuousOn_integralResolventKernel`, `intervalIntegrable_integralResolventKernel`.
* `scalarResolvent`, `scalarIntegralResolvent`, `resolventKernel_neg_smul_one`,
  `integralResolventKernel_neg_smul_one`, `scalarResolvent_nonneg`,
  `scalarIntegralResolvent_nonneg`, `scalarResolvent_le_one`,
  `rho_mul_integral_scalarIntegralResolvent`.

## Source correspondence

* Section 3 (`main.tex`, lines 391–432, 517–526):
  `\mathcal{L}_\gamma`, `\eqref{Definition F}`, Lemma `\ref{lemmaF}`, `\eqref{Resolvent}`–
  `\eqref{IntegralResolvent}`, `\eqref{Resolventchange}`–`\eqref{IntegralResolventchange}`, and
  `\eqref{relationresolventeintresolvente}`.

## Formalization notes

* Equations `\eqref{Resolvent}`, `\eqref{IntegralResolvent}`, `\eqref{Resolventchange}`, and
  `\eqref{IntegralResolventchange}` print upper limit $t$ instead of $\infty$ and omit
  $t^{\beta - 1}$ in `\eqref{IntegralResolvent}`; `resolventKernel` and `integralResolventKernel`
  use the half-line integral with $t^{\beta - 1}$, matching the Mittag–Leffler series and the
  reparameterizations `resolventKernel_eq_integral_reparam` and
  `integralResolventKernel_eq_integral_reparam`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval Real

namespace Papers.arxiv_2207_14110

/-! ### 1. Invariant Interval $\mathcal{L}_\gamma$ and Shifted Nonlinearity (`lemmaF`) -/

/-- The order interval $\mathcal{L}_\gamma := \{u \in \ell^\infty(\mathbb{Z}) : 0 \le u(n) \le
\gamma \ \forall n \in \mathbb{Z}\}$. -/
def LSet (γ : ℝ) : Set (lpSeq ∞) := {u : lpSeq ∞ | ∀ n : ℤ, 0 ≤ u n ∧ u n ≤ γ}

/-- Membership characterization for `LSet γ`. -/
@[simp, grind =] theorem mem_LSet_iff (γ : ℝ) (u : lpSeq ∞) :
    u ∈ LSet γ ↔ ∀ n : ℤ, 0 ≤ u n ∧ u n ≤ γ := Iff.rfl

/-- If `LSet γ` is inhabited, then `0 ≤ γ`. -/
theorem nonneg_of_mem_LSet {γ : ℝ} {u : lpSeq ∞} (hu : u ∈ LSet γ) : 0 ≤ γ :=
  (hu 0).1.trans (hu 0).2

/-- Every element of `LSet γ` has $\ell^\infty$ norm at most `γ`. -/
theorem norm_le_of_mem_LSet {γ : ℝ} {u : lpSeq ∞} (hu : u ∈ LSet γ) : ‖u‖ ≤ γ :=
  lp.norm_le_of_forall_le (nonneg_of_mem_LSet hu) fun n ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hu n).1]; exact (hu n).2

/-- The zero sequence lies in `LSet γ` whenever `0 ≤ γ`. -/
theorem zero_mem_LSet {γ : ℝ} (hγ : 0 ≤ γ) : (0 : lpSeq ∞) ∈ LSet γ := fun _ ↦ ⟨le_rfl, hγ⟩

/-- Every constant sequence `c • lpConstOne` with `0 ≤ c ≤ γ` lies in `LSet γ`. -/
theorem const_mem_LSet {γ c : ℝ} (hc0 : 0 ≤ c) (hcγ : c ≤ γ) : c • lpConstOne ∈ LSet γ :=
  fun n ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lpConstOne_apply, mul_one]; exact ⟨hc0, hcγ⟩

/-- The shifted nonlinearity $F(x, s) := \rho s + f(x, s)$. -/
def shiftedNonlin (ρ : ℝ) (f : ℝ → ℝ → ℝ) (x s : ℝ) : ℝ := ρ * s + f x s

/-- Definitional unfolding of `shiftedNonlin`. -/
lemma shiftedNonlin_def (ρ : ℝ) (f : ℝ → ℝ → ℝ) (x s : ℝ) :
    shiftedNonlin ρ f x s = ρ * s + f x s := by rfl

/-- Zero preservation of `shiftedNonlin` at `s = 0` when `f x 0 = 0`. -/
@[simp] theorem shiftedNonlin_zero (ρ : ℝ) {f : ℝ → ℝ → ℝ} {x : ℝ} (hfZero : f x 0 = 0) :
    shiftedNonlin ρ f x 0 = 0 := by rw [shiftedNonlin_def, mul_zero, zero_add, hfZero]

/-- Shifting by `-ρ` cancels a shift by `ρ`. -/
@[simp] theorem shiftedNonlin_neg_shift (ρ : ℝ) (f : ℝ → ℝ → ℝ) (x s : ℝ) :
    shiftedNonlin (-ρ) (shiftedNonlin ρ f) x s = f x s := by
  rw [shiftedNonlin_def, shiftedNonlin_def]; ring

/-- On `[0, γ]`, the within-interval derivative of a $C^1$ concave function is antitone. -/
theorem derivWithin_f_antitoneOn {γ : ℝ} {g : ℝ → ℝ} (hgC1 : ContDiffOn ℝ 1 g (Set.Icc 0 γ))
    (hgConc : ConcaveOn ℝ (Set.Icc 0 γ) g) :
    AntitoneOn (derivWithin g (Set.Icc 0 γ)) (Set.Icc 0 γ) :=
  hgConc.antitoneOn_derivWithin (hgC1.differentiableOn one_ne_zero)

private lemma continuousOn_shiftedNonlin {γ ρ : ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ}
    (hfC1 : ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ)) :
    ContinuousOn (shiftedNonlin ρ f x) (Set.Icc 0 γ) :=
  ((continuousOn_const.mul continuousOn_id).add hfC1.continuousOn).congr fun s _ ↦
    (shiftedNonlin_def ρ f x s).symm

private lemma deriv_shiftedNonlin_of_mem_Ioo {γ ρ : ℝ} {f : ℝ → ℝ → ℝ} {x s : ℝ}
    (hfC1 : ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ)) (hs : s ∈ Set.Ioo 0 γ) :
    HasDerivAt (shiftedNonlin ρ f x) (ρ + derivWithin (f x) (Set.Icc 0 γ) s) s ∧
      deriv (shiftedNonlin ρ f x) s = ρ + derivWithin (f x) (Set.Icc 0 γ) s := by
  have hmem : Set.Icc 0 γ ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have hlin : HasDerivAt (fun t : ℝ ↦ ρ * t) ρ s := by simpa using (hasDerivAt_id' s).const_mul ρ
  have hd : HasDerivAt (shiftedNonlin ρ f x) (ρ + derivWithin (f x) (Set.Icc 0 γ) s) s := by
    rw [derivWithin_of_mem_nhds hmem]
    exact (hlin.fun_add ((hfC1.differentiableOn one_ne_zero).differentiableAt
      hmem).hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ shiftedNonlin_def ρ f x t)
  exact ⟨hd, hd.deriv⟩

/-- Monotonicity of $s \mapsto F(x, s)$ on $[0, \gamma]$ under concavity and $\rho +
\partial_s f(x, \gamma) \ge 0$. -/
theorem shiftedNonlin_monoOn {γ ρ : ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ} (hγ : 0 < γ)
    (hfC1 : ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ)) (hfConc : ConcaveOn ℝ (Set.Icc 0 γ) (f x))
    (hρ : 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) :
    MonotoneOn (shiftedNonlin ρ f x) (Set.Icc 0 γ) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 γ) (continuousOn_shiftedNonlin hfC1)
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      exact (deriv_shiftedNonlin_of_mem_Ioo hfC1 hs).1.differentiableAt.differentiableWithinAt)
    fun s hs ↦ ?_
  rw [interior_Icc] at hs; rw [(deriv_shiftedNonlin_of_mem_Ioo hfC1 hs).2]
  linarith [derivWithin_f_antitoneOn hfC1 hfConc (Ioo_subset_Icc_self hs) ⟨hγ.le, le_rfl⟩ hs.2.le]

/-- Nonnegativity of $F(x, s)$ on $[0, \gamma]$ when $f(x, 0) = 0$. -/
theorem shiftedNonlin_nonneg {γ ρ : ℝ} {f : ℝ → ℝ → ℝ} {x s : ℝ} (hγ : 0 < γ)
    (hfC1 : ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ)) (hfConc : ConcaveOn ℝ (Set.Icc 0 γ) (f x))
    (hfZero : f x 0 = 0) (hρ : 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ)
    (hs : s ∈ Set.Icc 0 γ) : 0 ≤ shiftedNonlin ρ f x s := by
  simpa only [shiftedNonlin_zero ρ hfZero] using
    shiftedNonlin_monoOn hγ hfC1 hfConc hρ ⟨le_rfl, hγ.le⟩ hs hs.1

/-- Monotonicity and nonnegativity of $F(x, s) = \rho s + f(x, s)$ on $\mathbb{R} \times
[0, \gamma]$. -/
theorem lemmaF {γ ρ : ℝ} {f : ℝ → ℝ → ℝ} (hγ : 0 < γ)
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) :
    (∀ x : ℝ, MonotoneOn (shiftedNonlin ρ f x) (Set.Icc 0 γ)) ∧
      (∀ x s : ℝ, s ∈ Set.Icc 0 γ → 0 ≤ shiftedNonlin ρ f x s) :=
  ⟨fun x ↦ shiftedNonlin_monoOn hγ (hfC1 x) (hfConc x) (hρ x),
    fun x _ hs ↦ shiftedNonlin_nonneg hγ (hfC1 x) (hfConc x) (hfZero x) (hρ x) hs⟩

/-- Upper bound $F(x, s) \le \rho \gamma$ on $[0, \gamma]$ when $f(x, \gamma) \le 0$. -/
theorem shiftedNonlin_le_const {γ ρ : ℝ} {f : ℝ → ℝ → ℝ} {x s : ℝ} (hγ : 0 < γ)
    (hfC1 : ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ)) (hfConc : ConcaveOn ℝ (Set.Icc 0 γ) (f x))
    (hρ : 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : f x γ ≤ 0)
    (hs : s ∈ Set.Icc 0 γ) : shiftedNonlin ρ f x s ≤ ρ * γ := by
  have hle := shiftedNonlin_monoOn hγ hfC1 hfConc hρ hs ⟨hγ.le, le_rfl⟩ hs.2
  rw [shiftedNonlin_def ρ f x γ] at hle; linarith

/-- One-sided mean-value Lipschitz bound for $F(x, \cdot)$ on $[0, \gamma]$. -/
theorem shiftedNonlin_sub_le_mvt {γ ρ : ℝ} {f : ℝ → ℝ → ℝ} {x a b : ℝ} (hγ : 0 < γ)
    (hfC1 : ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ)) (hfConc : ConcaveOn ℝ (Set.Icc 0 γ) (f x))
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hbγ : b ≤ γ) :
    shiftedNonlin ρ f x b - shiftedNonlin ρ f x a ≤
      (ρ + derivWithin (f x) (Set.Icc 0 γ) 0) * (b - a) :=
  (convex_Icc 0 γ).image_sub_le_mul_sub_of_deriv_le (continuousOn_shiftedNonlin hfC1)
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      exact (deriv_shiftedNonlin_of_mem_Ioo hfC1 hs).1.differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs; rw [(deriv_shiftedNonlin_of_mem_Ioo hfC1 hs).2]
      linarith [derivWithin_f_antitoneOn hfC1 hfConc ⟨le_rfl, hγ.le⟩
        (Ioo_subset_Icc_self hs) hs.1.le])
    a ⟨ha0, hab.trans hbγ⟩ b ⟨ha0.trans hab, hbγ⟩ hab

/-- Absolute Lipschitz bound for $F(x, \cdot)$ on $[0, \gamma]$. -/
theorem abs_shiftedNonlin_sub_le_mvt {γ ρ : ℝ} {f : ℝ → ℝ → ℝ} {x a b : ℝ} (hγ : 0 < γ)
    (hfC1 : ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ)) (hfConc : ConcaveOn ℝ (Set.Icc 0 γ) (f x))
    (hρ : 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ)
    (ha : a ∈ Set.Icc 0 γ) (hb : b ∈ Set.Icc 0 γ) :
    |shiftedNonlin ρ f x a - shiftedNonlin ρ f x b| ≤
      (ρ + derivWithin (f x) (Set.Icc 0 γ) 0) * |a - b| := by
  have hmono := shiftedNonlin_monoOn hγ hfC1 hfConc hρ
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (hmono ha hb hab)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact shiftedNonlin_sub_le_mvt hγ hfC1 hfConc ha.1 hab hb.2
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono hb ha hba)), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact shiftedNonlin_sub_le_mvt hγ hfC1 hfConc hb.1 hba ha.2

/-! ### 2. Resolvent and Integral Resolvent Kernels ($S_\beta$, $P_\beta$) -/

/-- The discrete convolution resolvent kernel $S_\beta(t) \in \ell^1(\mathbb{Z})$ for
$0 < \beta \le 1$. -/
def resolventKernel (b : ConvL1) (β t : ℝ) : ConvL1 := if β = 1 then NormedSpace.exp (t • b)
  else ∫ τ in Set.Ioi 0, mainardiWrightReal β τ • NormedSpace.exp ((τ * t ^ β) • b)

/-- Definitional unfolding of `resolventKernel`. -/
lemma resolventKernel_def (b : ConvL1) (β t : ℝ) : resolventKernel b β t =
    if β = 1 then NormedSpace.exp (t • b)
    else ∫ τ in Set.Ioi 0, mainardiWrightReal β τ • NormedSpace.exp ((τ * t ^ β) • b) := by rfl

/-- At $\beta = 1$, `resolventKernel b 1 t = NormedSpace.exp (t • b)`. -/
@[simp] theorem resolventKernel_one (b : ConvL1) (t : ℝ) :
    resolventKernel b 1 t = NormedSpace.exp (t • b) := by rw [resolventKernel_def, ite_eq_left rfl]

/-- For $\beta \ne 1$, `resolventKernel` is the Mainardi–Wright subordination Bochner integral. -/
theorem resolventKernel_of_ne_one (b : ConvL1) {β : ℝ} (hβ : β ≠ 1) (t : ℝ) :
    resolventKernel b β t =
      ∫ τ in Set.Ioi 0, mainardiWrightReal β τ • NormedSpace.exp ((τ * t ^ β) • b) := by
  rw [resolventKernel_def, ite_eq_right hβ]

/-- At $t = 0$, `resolventKernel b β 0 = 1` for $0 < \beta \le 1$. -/
@[simp] theorem resolventKernel_zero (b : ConvL1) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    resolventKernel b β 0 = 1 := by
  rcases hβ1.eq_or_lt with rfl | hlt
  · simp
  · rw [resolventKernel_of_ne_one b hlt.ne, Real.zero_rpow hβ0.ne']
    simp only [mul_zero, zero_smul, NormedSpace.exp_zero, integral_smul_const,
      integral_mainardiWrightReal_Ioi hβ0 hlt, one_smul]

/-- The discrete convolution integral resolvent kernel $P_\beta(t) \in \ell^1(\mathbb{Z})$ for
$0 < \beta \le 1$. -/
def integralResolventKernel (b : ConvL1) (β t : ℝ) : ConvL1 :=
  if β = 1 then NormedSpace.exp (t • b) else if t ≤ 0 then 0 else t ^ (β - 1) •
    ∫ τ in Set.Ioi 0, (β * τ * mainardiWrightReal β τ) • NormedSpace.exp ((τ * t ^ β) • b)

/-- Definitional unfolding of `integralResolventKernel`. -/
lemma integralResolventKernel_def (b : ConvL1) (β t : ℝ) : integralResolventKernel b β t =
    if β = 1 then NormedSpace.exp (t • b) else if t ≤ 0 then 0 else t ^ (β - 1) •
      ∫ τ in Set.Ioi 0, (β * τ * mainardiWrightReal β τ) • NormedSpace.exp ((τ * t ^ β) • b) :=
  by rfl

/-- At $\beta = 1$, `integralResolventKernel b 1 t = NormedSpace.exp (t • b)`. -/
@[simp] theorem integralResolventKernel_one (b : ConvL1) (t : ℝ) :
    integralResolventKernel b 1 t = NormedSpace.exp (t • b) := by
  rw [integralResolventKernel_def, ite_eq_left rfl]

/-- For $\beta \ne 1$ and $t > 0$, `integralResolventKernel` equals the $t^{\beta - 1}$-scaled
Mainardi–Wright integral. -/
theorem integralResolventKernel_of_ne_one_of_pos (b : ConvL1) {β t : ℝ} (hβ : β ≠ 1) (ht : 0 < t) :
    integralResolventKernel b β t = t ^ (β - 1) •
      ∫ τ in Set.Ioi 0, (β * τ * mainardiWrightReal β τ) • NormedSpace.exp ((τ * t ^ β) • b) := by
  rw [integralResolventKernel_def, ite_eq_right hβ, ite_eq_right (not_le.mpr ht)]

/-- For $\beta \ne 1$ and $t \le 0$, `integralResolventKernel b β t = 0`. -/
theorem integralResolventKernel_of_ne_one_of_nonpos (b : ConvL1) {β t : ℝ} (hβ : β ≠ 1)
    (ht : t ≤ 0) : integralResolventKernel b β t = 0 := by
  rw [integralResolventKernel_def, ite_eq_right hβ, ite_eq_left ht]

/-- Mittag–Leffler operator series expansion of `resolventKernel b β t` for $0 < \beta \le 1$. -/
theorem hasSum_resolventKernel (b : ConvL1) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (t : ℝ) :
    HasSum (fun k : ℕ ↦ ((Real.Gamma (β * (k : ℝ) + 1))⁻¹ * (t ^ β) ^ k) • b ^ k)
      (resolventKernel b β t) := by
  rcases hβ1.eq_or_lt with rfl | hlt
  · rw [resolventKernel_one]
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • b)).congr_fun fun k ↦ by
      rw [one_mul, Real.Gamma_nat_eq_factorial, Real.rpow_one, smul_pow, smul_smul]
  · rw [resolventKernel_of_ne_one b hlt.ne, (by
      refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
      rw [smul_smul] :
      (∫ τ in Set.Ioi 0, mainardiWrightReal β τ • NormedSpace.exp ((τ * t ^ β) • b)) =
        ∫ τ in Set.Ioi 0, mainardiWrightReal β τ • NormedSpace.exp (τ • t ^ β • b))]
    exact (integral_mainardiWrightReal_smul_exp_Ioi_eq_tsum hβ0 hlt (t ^ β • b)).congr_fun
      fun k ↦ by rw [smul_pow, smul_smul]

/-- Mittag–Leffler operator series expansion of `integralResolventKernel b β t` for
$0 < \beta \le 1$ and $t > 0$. -/
theorem hasSum_integralResolventKernel (b : ConvL1) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (ht : 0 < t) :
    HasSum (fun k : ℕ ↦ (t ^ (β - 1) * (Real.Gamma (β * (k : ℝ) + β))⁻¹ * (t ^ β) ^ k) • b ^ k)
      (integralResolventKernel b β t) := by
  rcases hβ1.eq_or_lt with rfl | hlt
  · rw [integralResolventKernel_one]
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • b)).congr_fun fun k ↦ by
      rw [sub_self, Real.rpow_zero, one_mul, one_mul, Real.rpow_one,
        show (k : ℝ) + 1 = ((k : ℕ) : ℝ) + 1 by rfl, Real.Gamma_nat_eq_factorial, smul_pow,
        smul_smul]
  · rw [integralResolventKernel_of_ne_one_of_pos b hlt.ne ht, (by
      refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
      rw [smul_smul] :
      (∫ τ in Set.Ioi 0, (β * τ * mainardiWrightReal β τ) • NormedSpace.exp ((τ * t ^ β) • b)) =
        ∫ τ in Set.Ioi 0, (β * τ * mainardiWrightReal β τ) • NormedSpace.exp (τ • t ^ β • b))]
    exact ((integral_mul_mainardiWrightReal_smul_exp_Ioi_eq_tsum hβ0 hlt
      (t ^ β • b)).const_smul (t ^ (β - 1))).congr_fun fun k ↦ by
        rw [smul_pow, smul_smul, smul_smul, mul_assoc]

/-- Reparameterized integral representation of `resolventKernel` for $\beta < 1$ and $t > 0$. -/
theorem resolventKernel_eq_integral_reparam (b : ConvL1) {β t : ℝ} (hβ1 : β < 1) (ht : 0 < t) :
    resolventKernel b β t = ∫ τ in Set.Ioi 0,
      (t ^ (-β) * mainardiWrightReal β (τ * t ^ (-β))) • NormedSpace.exp (τ • b) := by
  rw [resolventKernel_of_ne_one b hβ1.ne]
  have hcomp := congrArg (fun x ↦ (t ^ β) • x) (integral_comp_mul_left_Ioi (fun u : ℝ ↦
    (t ^ (-β) * mainardiWrightReal β (u * t ^ (-β))) • NormedSpace.exp (u • b))
    0 (Real.rpow_pos_of_pos ht β))
  rw [mul_zero, smul_smul, mul_inv_cancel₀ (Real.rpow_pos_of_pos ht β).ne', one_smul] at hcomp
  rw [← hcomp, ← integral_smul]; refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  have hpow : t ^ β * t ^ (-β) = 1 := by rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  rw [smul_smul, ← mul_assoc, hpow, one_mul,
    show t ^ β * s * t ^ (-β) = s * (t ^ β * t ^ (-β)) by ring, hpow, mul_one, mul_comm (t ^ β) s]

/-- Reparameterized integral representation of `integralResolventKernel` for $\beta < 1$ and
$t > 0$. -/
theorem integralResolventKernel_eq_integral_reparam (b : ConvL1) {β t : ℝ} (hβ1 : β < 1)
    (ht : 0 < t) :
    integralResolventKernel b β t = ∫ τ in Set.Ioi 0,
      (β * τ / t ^ (1 + β) * mainardiWrightReal β (τ * t ^ (-β))) • NormedSpace.exp (τ • b) := by
  rw [integralResolventKernel_of_ne_one_of_pos b hβ1.ne ht, ← integral_smul]
  have hcomp := congrArg (fun x ↦ (t ^ β) • x) (integral_comp_mul_left_Ioi (fun u : ℝ ↦
      (β * u / t ^ (1 + β) * mainardiWrightReal β (u * t ^ (-β))) • NormedSpace.exp (u • b))
    0 (Real.rpow_pos_of_pos ht β))
  rw [mul_zero, smul_smul, mul_inv_cancel₀ (Real.rpow_pos_of_pos ht β).ne', one_smul] at hcomp
  rw [← hcomp, ← integral_smul]; refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  have hpow1 : t ^ β * t ^ (-β) = 1 := by rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  have hpow2 : t ^ β * (t ^ β / t ^ (1 + β)) = t ^ (β - 1) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg ht.le, ← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1; ring
  rw [smul_smul, smul_smul]; congr 1
  · calc t ^ (β - 1) * (β * s * mainardiWrightReal β s) = β * s * (t ^ β * (t ^ β / t ^ (1 + β)))
            * mainardiWrightReal β (s * (t ^ β * t ^ (-β))) := by rw [hpow1, hpow2, mul_one]; ring
      _ = t ^ β * (β * (t ^ β * s) / t ^ (1 + β) *
            mainardiWrightReal β (t ^ β * s * t ^ (-β))) := by
          rw [show s * (t ^ β * t ^ (-β)) = t ^ β * s * t ^ (-β) by ring]; ring
  · rw [mul_comm s (t ^ β)]

/-- Submultiplicative power bound `‖b ^ k‖ ≤ ‖b‖ ^ k` in `ConvL1` (including `k = 0`). -/
theorem norm_convL1_pow_le (b : ConvL1) (k : ℕ) : ‖b ^ k‖ ≤ ‖b‖ ^ k := by
  cases k with | zero => simp [norm_one] | succ m => exact norm_pow_le' b m.succ_pos

/-- Summability of the scalar Mittag–Leffler majorant series for `b : ConvL1`. -/
theorem summable_norm_ml_conv (b : ConvL1) {β : ℝ} (hβ : 0 < β) (γ R : ℝ) :
    Summable fun k : ℕ ↦ (Real.Gamma (β * (k : ℝ) + γ))⁻¹ * (R ^ β) ^ k * ‖b‖ ^ k :=
  ((Real.hasSum_mittagLeffler hβ γ (‖b‖ * R ^ β)).summable).congr fun k ↦ by
    rw [mul_pow, div_eq_inv_mul]; ring

/-- Monotonicity of $u \mapsto E_{\beta, \gamma}(\|a\| u^\beta)$ for $0 \le u \le v$. -/
theorem mittagLeffler_rpow_le {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (a : ConvL1)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.mittagLeffler β γ (‖a‖ * u ^ β) ≤ Real.mittagLeffler β γ (‖a‖ * v ^ β) := by
  rw [← (Real.hasSum_mittagLeffler hβ γ (‖a‖ * u ^ β)).tsum_eq,
    ← (Real.hasSum_mittagLeffler hβ γ (‖a‖ * v ^ β)).tsum_eq]
  refine (Real.hasSum_mittagLeffler hβ γ (‖a‖ * u ^ β)).summable.tsum_le_tsum (fun k ↦ ?_)
    (Real.hasSum_mittagLeffler hβ γ (‖a‖ * v ^ β)).summable
  have hG : 0 ≤ Real.Gamma (β * (k : ℝ) + γ) := (Real.Gamma_pos_of_pos (by positivity)).le
  have hle := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu huv hβ.le) (norm_nonneg a)
  have hx0 := mul_nonneg (norm_nonneg a) (Real.rpow_nonneg hu β)
  gcongr

/-- Scalar-power norm bound `‖c • b ^ k‖ ≤ c * ‖b‖ ^ k` when `0 ≤ c`. -/
theorem norm_smul_pow_le {c : ℝ} (hc : 0 ≤ c) (b : ConvL1) (k : ℕ) :
    ‖c • b ^ k‖ ≤ c * ‖b‖ ^ k := by
  rw [norm_smul, Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (norm_convL1_pow_le b k) hc

private lemma norm_tsum_ml_le (b : ConvL1) {β γ t C : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (ht : 0 ≤ t)
    (hC : 0 ≤ C) {x : ConvL1}
    (hx : HasSum (fun k : ℕ ↦ (C * (Real.Gamma (β * (k : ℝ) + γ))⁻¹ * (t ^ β) ^ k) • b ^ k) x) :
    ‖x‖ ≤ C * Real.mittagLeffler β γ (‖b‖ * t ^ β) := by
  have hml : HasSum (fun k : ℕ ↦ C * (Real.Gamma (β * (k : ℝ) + γ))⁻¹ * (t ^ β) ^ k * ‖b‖ ^ k)
      (C * Real.mittagLeffler β γ (‖b‖ * t ^ β)) :=
    ((Real.hasSum_mittagLeffler hβ γ (‖b‖ * t ^ β)).mul_left C).congr_fun fun k ↦ by
      rw [mul_pow, div_eq_inv_mul]; ring
  have hbd : ∀ k : ℕ, ‖(C * (Real.Gamma (β * (k : ℝ) + γ))⁻¹ * (t ^ β) ^ k) • b ^ k‖ ≤
      C * (Real.Gamma (β * (k : ℝ) + γ))⁻¹ * (t ^ β) ^ k * ‖b‖ ^ k := fun k ↦ norm_smul_pow_le
    (mul_nonneg (mul_nonneg hC (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by positivity)).le))
      (pow_nonneg (Real.rpow_nonneg ht β) k)) b k
  have hsn := hml.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
  rw [← hx.tsum_eq, ← hml.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hbd hml.summable)

/-- Operator-norm Mittag–Leffler bound for `resolventKernel b β t`. -/
theorem norm_resolventKernel_le (b : ConvL1) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ht : 0 ≤ t) :
    ‖resolventKernel b β t‖ ≤ Real.mittagLeffler β 1 (‖b‖ * t ^ β) := by
  simpa only [one_mul] using norm_tsum_ml_le b hβ0 zero_lt_one ht zero_le_one
    ((hasSum_resolventKernel b hβ0 hβ1 t).congr_fun fun k ↦ by rw [one_mul])

/-- Operator-norm Mittag–Leffler bound for `integralResolventKernel b β t`. -/
theorem norm_integralResolventKernel_le (b : ConvL1) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (ht : 0 ≤ t) :
    ‖integralResolventKernel b β t‖ ≤ t ^ (β - 1) * Real.mittagLeffler β β (‖b‖ * t ^ β) := by
  rcases ht.eq_or_lt with rfl | hpos
  · rcases hβ1.eq_or_lt with rfl | hlt
    · simp [norm_one]
    · rw [integralResolventKernel_of_ne_one_of_nonpos b hlt.ne le_rfl, norm_zero,
        Real.zero_rpow (by linarith : β - 1 ≠ 0), zero_mul]
  · exact norm_tsum_ml_le b hβ0 hβ0 hpos.le (Real.rpow_nonneg hpos.le _)
      (hasSum_integralResolventKernel b hβ0 hβ1 hpos)

private lemma continuousOn_mittagLeffler_series_convL1 (b : ConvL1) {β γ : ℝ} (hβ : 0 < β)
    (hγ : 0 < γ) (R : ℝ) : ContinuousOn (fun t : ℝ ↦
      ∑' k : ℕ, ((Real.Gamma (β * (k : ℝ) + γ))⁻¹ * (t ^ β) ^ k) • b ^ k) (Set.Icc 0 R) := by
  refine continuousOn_tsum (u := fun k : ℕ ↦
      (Real.Gamma (β * (k : ℝ) + γ))⁻¹ * (R ^ β) ^ k * ‖b‖ ^ k)
    (fun k ↦ (((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hβ.le).pow k).const_mul _).smul
      continuousOn_const) (summable_norm_ml_conv b hβ γ R) fun k t ht ↦ ?_
  refine (norm_smul_pow_le (mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by positivity)).le)
    (pow_nonneg (Real.rpow_nonneg ht.1 β) k)) b k).trans ?_
  have hrp := Real.rpow_le_rpow ht.1 ht.2 hβ.le; gcongr; exact Real.rpow_nonneg ht.1 β

private lemma continuous_exp_smul_convL1 (b : ConvL1) :
    Continuous (fun t : ℝ ↦ NormedSpace.exp (t • b)) := (continuous_iff_continuousAt.mpr fun x ↦
  (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt).comp (continuous_id.smul continuous_const)

/-- Continuity of `resolventKernel b β` on $[0, \infty)$ for $0 < \beta \le 1$. -/
theorem continuousOn_resolventKernel (b : ConvL1) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ContinuousOn (resolventKernel b β) (Set.Ici 0) := by
  rcases hβ1.eq_or_lt with rfl | hlt
  · exact (continuous_exp_smul_convL1 b).continuousOn.congr fun t _ ↦ resolventKernel_one b t
  · intro t₀ ht₀
    have hcw := ((continuousOn_mittagLeffler_series_convL1 b hβ0 zero_lt_one (t₀ + 1)).congr
      (fun t _ ↦ (hasSum_resolventKernel b hβ0 hβ1 t).tsum_eq.symm)).continuousWithinAt
      ⟨ht₀, by linarith⟩
    exact hcw.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Set.Iio (t₀ + 1), isOpen_Iio, lt_add_one t₀, fun t ht ↦ ⟨ht.2, ht.1.le⟩⟩)

/-- Continuity of `integralResolventKernel b β` on $(0, \infty)$ for $0 < \beta \le 1$. -/
theorem continuousOn_integralResolventKernel (b : ConvL1) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ContinuousOn (integralResolventKernel b β) (Set.Ioi 0) := by
  rcases hβ1.eq_or_lt with rfl | hlt
  · exact (continuous_exp_smul_convL1 b).continuousOn.congr fun t _ ↦
      integralResolventKernel_one b t
  · intro t₀ (ht₀ : 0 < t₀)
    have hcont_pow : ContinuousOn (fun t : ℝ ↦ t ^ (β - 1)) (Set.Ioo 0 (t₀ + 1)) :=
      continuousOn_id.rpow_const fun _ ht ↦ Or.inl ht.1.ne'
    have hcont_prod := hcont_pow.smul
      ((continuousOn_mittagLeffler_series_convL1 b hβ0 hβ0 (t₀ + 1)).mono Ioo_subset_Icc_self)
    have heq : Set.EqOn (fun t : ℝ ↦ t ^ (β - 1) • ∑' k : ℕ,
        ((Real.Gamma (β * (k : ℝ) + β))⁻¹ * (t ^ β) ^ k) • b ^ k)
        (integralResolventKernel b β) (Set.Ioo 0 (t₀ + 1)) := fun t ht ↦ by
      have hss : Summable fun k : ℕ ↦ ((Real.Gamma (β * (k : ℝ) + β))⁻¹ * (t ^ β) ^ k) • b ^ k :=
        ((summable_norm_ml_conv b hβ0 β t).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦
          norm_smul_pow_le (mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by positivity)).le)
            (pow_nonneg (Real.rpow_nonneg ht.1.le β) k)) b k).of_norm
      exact ((hss.hasSum.const_smul (t ^ (β - 1))).congr_fun fun k ↦ by
        rw [smul_smul, ← mul_assoc]).unique (hasSum_integralResolventKernel b hβ0 hβ1 ht.1)
    exact ((hcont_prod.congr (fun t ht ↦ (heq ht).symm)).continuousAt
      (Ioo_mem_nhds ht₀ (lt_add_one t₀))).continuousWithinAt

/-- Interval integrability of `integralResolventKernel b β` on $[0, t]$ for $0 < \beta \le 1$ and
$t \ge 0$. -/
theorem intervalIntegrable_integralResolventKernel (b : ConvL1) {β t : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (ht : 0 ≤ t) :
    IntervalIntegrable (integralResolventKernel b β) volume 0 t := by
  rcases ht.eq_or_lt with rfl | hpos
  · exact IntervalIntegrable.refl
  · have hmeas : AEStronglyMeasurable (integralResolventKernel b β)
        (volume.restrict (Set.Ioc 0 t)) :=
      ((continuousOn_integralResolventKernel b hβ0 hβ1).mono
        Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
    have hdom := (intervalIntegral.intervalIntegrable_rpow' (r := β - 1) (by linarith)
      (a := 0) (b := t)).const_mul (Real.mittagLeffler β β (‖b‖ * t ^ β))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpos.le] at hdom ⊢
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    refine (norm_integralResolventKernel_le b hβ0 hβ1 hs.1.le).trans ?_; rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (mittagLeffler_rpow_le hβ0 hβ0 b hs.1.le hs.2)
      (Real.rpow_nonneg hs.1.le _)

/-! ### 3. Scalar $-\rho I$ Resolvents and Differentiation Identity -/

/-- The scalar resolvent $S_\beta^\rho(t) := E_{\beta, 1}(-\rho t^\beta)$. -/
def scalarResolvent (β ρ t : ℝ) : ℝ := Real.mittagLeffler β 1 (-ρ * t ^ β)

/-- Definitional unfolding of `scalarResolvent`. -/
lemma scalarResolvent_def (β ρ t : ℝ) :
    scalarResolvent β ρ t = Real.mittagLeffler β 1 (-ρ * t ^ β) := by rfl

/-- At $t = 0$, $S_\beta^\rho(0) = 1$ for $\beta > 0$. -/
@[simp] theorem scalarResolvent_zero {β : ℝ} (hβ : 0 < β) (ρ : ℝ) :
    scalarResolvent β ρ 0 = 1 := by
  rw [scalarResolvent_def, Real.zero_rpow hβ.ne', mul_zero, Real.mittagLeffler_zero,
    Real.Gamma_one, inv_one]

/-- At $\beta = 1$, $S_1^\rho(t) = e^{-\rho t}$. -/
@[simp] theorem scalarResolvent_one (ρ t : ℝ) :
    scalarResolvent 1 ρ t = Real.exp (-ρ * t) := by
  rw [scalarResolvent_def, Real.rpow_one, Real.mittagLeffler_one_one]

/-- The scalar integral resolvent $P_\beta^\rho(t) := t^{\beta - 1} E_{\beta, \beta}(-\rho
t^\beta)$. -/
def scalarIntegralResolvent (β ρ t : ℝ) : ℝ :=
  t ^ (β - 1) * Real.mittagLeffler β β (-ρ * t ^ β)

/-- Definitional unfolding of `scalarIntegralResolvent`. -/
lemma scalarIntegralResolvent_def (β ρ t : ℝ) :
    scalarIntegralResolvent β ρ t = t ^ (β - 1) * Real.mittagLeffler β β (-ρ * t ^ β) := by rfl

/-- At $\beta = 1$, $P_1^\rho(t) = e^{-\rho t}$. -/
@[simp] theorem scalarIntegralResolvent_one (ρ t : ℝ) :
    scalarIntegralResolvent 1 ρ t = Real.exp (-ρ * t) := by
  rw [scalarIntegralResolvent_def, sub_self, Real.rpow_zero, one_mul, Real.rpow_one,
    Real.mittagLeffler_one_one]

/-- Exact evaluation `resolventKernel (-ρ • 1) β t = scalarResolvent β ρ t • 1`. -/
theorem resolventKernel_neg_smul_one (ρ : ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (t : ℝ) :
    resolventKernel (-ρ • (1 : ConvL1)) β t = scalarResolvent β ρ t • (1 : ConvL1) := by
  rcases hβ1.eq_or_lt with rfl | hlt
  · rw [resolventKernel_one, scalarResolvent_one, smul_smul, mul_comm t (-ρ),
      NormedSpace.exp_real_smul_one]
  · rw [resolventKernel_of_ne_one (-ρ • 1) hlt.ne, scalarResolvent_def,
      show (fun τ : ℝ ↦ mainardiWrightReal β τ •
          NormedSpace.exp ((τ * t ^ β) • (-ρ • (1 : ConvL1)))) = fun τ : ℝ ↦
        (mainardiWrightReal β τ * Real.exp ((-ρ * t ^ β) * τ)) • (1 : ConvL1) from funext fun τ ↦ by
        rw [smul_smul, show τ * t ^ β * -ρ = (-ρ * t ^ β) * τ by ring,
          NormedSpace.exp_real_smul_one, smul_smul],
      integral_smul_const, integral_mainardiWrightReal_mul_exp_Ioi hβ0 hlt (-ρ * t ^ β)]

/-- Exact evaluation `integralResolventKernel (-ρ • 1) β t = scalarIntegralResolvent β ρ t • 1`. -/
theorem integralResolventKernel_neg_smul_one (ρ : ℝ) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (ht : 0 ≤ t) :
    integralResolventKernel (-ρ • (1 : ConvL1)) β t =
      scalarIntegralResolvent β ρ t • (1 : ConvL1) := by
  rcases hβ1.eq_or_lt with rfl | hlt
  · rw [integralResolventKernel_one, scalarIntegralResolvent_one, smul_smul, mul_comm t (-ρ),
      NormedSpace.exp_real_smul_one]
  · rcases ht.eq_or_lt with rfl | hpos
    · rw [integralResolventKernel_of_ne_one_of_nonpos (-ρ • 1) hlt.ne le_rfl,
        scalarIntegralResolvent_def, Real.zero_rpow (by linarith : β - 1 ≠ 0), zero_mul, zero_smul]
    · rw [integralResolventKernel_of_ne_one_of_pos (-ρ • 1) hlt.ne hpos,
        scalarIntegralResolvent_def, show (fun τ : ℝ ↦ (β * τ * mainardiWrightReal β τ) •
            NormedSpace.exp ((τ * t ^ β) • (-ρ • (1 : ConvL1)))) = fun τ : ℝ ↦
          ((β * τ * mainardiWrightReal β τ) * Real.exp ((-ρ * t ^ β) * τ)) • (1 : ConvL1) from
          funext fun τ ↦ by rw [smul_smul, show τ * t ^ β * -ρ = (-ρ * t ^ β) * τ by ring,
            NormedSpace.exp_real_smul_one, smul_smul],
        integral_smul_const, smul_smul,
        integral_mul_mainardiWrightReal_mul_exp_Ioi hβ0 hlt (-ρ * t ^ β)]

/-- Nonnegativity of $S_\beta^\rho(t)$ for $0 < \beta \le 1$. -/
theorem scalarResolvent_nonneg {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ρ t : ℝ) :
    0 ≤ scalarResolvent β ρ t := by
  rcases hβ1.eq_or_lt with rfl | hlt
  · rw [scalarResolvent_one]; exact (Real.exp_pos _).le
  · rw [scalarResolvent_def, ← integral_mainardiWrightReal_mul_exp_Ioi hβ0 hlt (-ρ * t ^ β)]
    exact setIntegral_nonneg measurableSet_Ioi fun τ hτ ↦
      mul_nonneg (mainardiWrightReal_nonneg hβ0 hlt hτ.le) (Real.exp_pos _).le

/-- Nonnegativity of $P_\beta^\rho(t)$ for $0 < \beta \le 1$ and $t \ge 0$. -/
theorem scalarIntegralResolvent_nonneg {β ρ t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ht : 0 ≤ t) :
    0 ≤ scalarIntegralResolvent β ρ t := by
  rcases hβ1.eq_or_lt with rfl | hlt
  · rw [scalarIntegralResolvent_one]; exact (Real.exp_pos _).le
  · rw [scalarIntegralResolvent_def, ← integral_mul_mainardiWrightReal_mul_exp_Ioi hβ0 hlt]
    exact mul_nonneg (Real.rpow_nonneg ht _) (setIntegral_nonneg measurableSet_Ioi fun τ hτ ↦
      mul_nonneg (mul_nonneg (mul_nonneg hβ0.le hτ.le) (mainardiWrightReal_nonneg hβ0 hlt hτ.le))
        (Real.exp_pos _).le)

/-- Upper bound $S_\beta^\rho(t) \le 1$ for $0 < \beta \le 1$, $\rho \ge 0$, and $t \ge 0$. -/
theorem scalarResolvent_le_one {β ρ t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hρ : 0 ≤ ρ) (ht : 0 ≤ t) :
    scalarResolvent β ρ t ≤ 1 := by
  rcases hβ1.eq_or_lt with rfl | hlt
  · rw [scalarResolvent_one]; exact Real.exp_le_one_iff.mpr (by nlinarith)
  · rw [scalarResolvent_def, ← integral_mainardiWrightReal_mul_exp_Ioi hβ0 hlt (-ρ * t ^ β),
      ← integral_mainardiWrightReal_Ioi hβ0 hlt]
    exact setIntegral_mono_on
      ((integrableOn_exp_mul_mainardiWrightReal_Ioi (R := -ρ * t ^ β) hβ0 hlt).congr_fun
        (fun τ _ ↦ mul_comm _ _) measurableSet_Ioi)
      (integrableOn_mainardiWrightReal_Ioi hβ0 hlt) measurableSet_Ioi fun τ hτ ↦
      mul_le_of_le_one_right (mainardiWrightReal_nonneg hβ0 hlt hτ.le) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ)
          (Real.rpow_nonneg ht β)) hτ.le))

/-- Continuity of $t \mapsto S_\beta^\rho(t)$ on $[0, \infty)$ for $\beta > 0$. -/
theorem continuousOn_scalarResolvent {β : ℝ} (hβ0 : 0 < β) (ρ : ℝ) :
    ContinuousOn (scalarResolvent β ρ) (Set.Ici 0) :=
  ((Real.contDiff_mittagLeffler hβ0 1).continuous.comp_continuousOn
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hβ0.le))).congr
    fun t _ ↦ (scalarResolvent_def β ρ t).symm

/-- Interval integrability of $P_\beta^\rho$ on $[0, t]$ for $\beta > 0$ and $t \ge 0$. -/
theorem intervalIntegrable_scalarIntegralResolvent {β : ℝ} (hβ0 : 0 < β) (ρ : ℝ) {t : ℝ}
    (ht : 0 ≤ t) : IntervalIntegrable (scalarIntegralResolvent β ρ) volume 0 t :=
  ((intervalIntegral.intervalIntegrable_rpow' (r := β - 1) (by linarith)).mul_continuousOn (by
    rw [uIcc_of_le ht]
    exact (Real.contDiff_mittagLeffler hβ0 β).continuous.comp_continuousOn (continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hβ0.le)) : ContinuousOn (fun s : ℝ ↦
      Real.mittagLeffler β β (-ρ * s ^ β)) (uIcc 0 t))).congr
    (fun s _ ↦ (scalarIntegralResolvent_def β ρ s).symm)

/-- Differentiation formula $\frac{\mathrm{d}}{\mathrm{d}t} S_\beta^\rho(t) =
-\rho P_\beta^\rho(t)$ for $\beta > 0$ and $t > 0$. -/
theorem hasDerivAt_scalarResolvent {β : ℝ} (hβ0 : 0 < β) (ρ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (scalarResolvent β ρ) (-ρ * scalarIntegralResolvent β ρ t) t := by
  have hd := Real.hasDerivAt_mittagLefflerOne_mul_rpow hβ0 (-ρ) ht
  rw [show (fun s : ℝ ↦ Real.mittagLefflerOne β (-ρ * s ^ β)) = scalarResolvent β ρ from by
    ext s; rw [Real.mittagLefflerOne_def, scalarResolvent_def], mul_assoc] at hd
  simpa only [scalarIntegralResolvent_def] using hd

/-- Fundamental integral identity $\rho \int_0^t P_\beta^\rho(t - s)\,\mathrm{d}s =
1 - S_\beta^\rho(t)$ for $\beta > 0$ and $t \ge 0$. -/
theorem rho_mul_integral_scalarIntegralResolvent {β : ℝ} (hβ0 : 0 < β) (ρ : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    ρ * ∫ s in (0 : ℝ)..t, scalarIntegralResolvent β ρ (t - s) = 1 - scalarResolvent β ρ t := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp [scalarResolvent_zero hβ0 ρ]
  · rw [intervalIntegral.integral_comp_sub_left (f := scalarIntegralResolvent β ρ)
        (a := (0 : ℝ)) (b := t) t, sub_self, sub_zero]
    have hint := intervalIntegrable_scalarIntegralResolvent hβ0 ρ hpos.le
    have hcw := (((uIcc_of_le hpos.le ▸ intervalIntegral.continuousOn_primitive_interval' hint
      left_mem_uIcc).continuousWithinAt ⟨le_rfl, hpos.le⟩).mono
      (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := t))).tendsto
    rw [nhdsWithin_Ioo_eq_nhdsGT hpos] at hcw
    have hsub_lim : Tendsto (fun ε : ℝ ↦
          (∫ s in (0 : ℝ)..t, scalarIntegralResolvent β ρ s) -
            ∫ s in (0 : ℝ)..ε, scalarIntegralResolvent β ρ s)
        (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..t, scalarIntegralResolvent β ρ s)) := by
      simpa only [intervalIntegral.integral_same, sub_zero] using tendsto_const_nhds.sub hcw
    have hlim_int : Tendsto (fun ε : ℝ ↦ ∫ s in ε..t, scalarIntegralResolvent β ρ s)
        (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..t, scalarIntegralResolvent β ρ s)) :=
      hsub_lim.congr' (Eventually.mono (Ioo_mem_nhdsGT hpos) fun ε hε ↦ by
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hint.mono_set (by rw [uIcc_of_le hε.1.le, uIcc_of_le hpos.le]
                             exact Icc_subset_Icc_right hε.2.le))
          (hint.mono_set (by rw [uIcc_of_le hε.2.le, uIcc_of_le hpos.le]
                             exact Icc_subset_Icc_left hε.1.le))])
    have hlim_sr : Tendsto (scalarResolvent β ρ) (𝓝[>] 0) (𝓝 1) := by
      simpa only [scalarResolvent_zero hβ0 ρ] using
        ((continuousOn_scalarResolvent hβ0 ρ).continuousWithinAt le_rfl).tendsto.mono_left
          (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    linarith [tendsto_nhds_unique ((tendsto_const_nhds.mul hlim_int).congr'
      (Eventually.mono (Ioo_mem_nhdsGT hpos) fun ε hε ↦ by
        simpa only [intervalIntegral.integral_const_mul] using
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ by
            rw [uIcc_of_le hε.2.le] at hs
            exact hasDerivAt_scalarResolvent hβ0 ρ (lt_of_lt_of_le hε.1 hs.1))
          ((hint.mono_set (by rw [uIcc_of_le hε.2.le, uIcc_of_le hpos.le]
                              exact Icc_subset_Icc_left hε.1.le)).const_mul (-ρ))))
      (tendsto_const_nhds.sub hlim_sr)]

end Papers.arxiv_2207_14110
