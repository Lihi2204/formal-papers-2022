module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael V. Klibanov, Jingzhi Li, Loc H.
   Nguyen, Zhipeng Yang, "Convexification Numerical Method for a Coefficient Inverse Problem for
   the Radiative Transport Equation", arXiv:2206.11675v1, https://arxiv.org/abs/2206.11675.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2206_11675.Geometry

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stationary Radiative Transport Forward Problem `(2.7)`--`(2.14)` and Integral Equivalence

This module formalizes the forward problem for the stationary radiative transport equation (RTE)
on $\overline{D^{n+1}} \times [-d, d]$, the attenuation coefficient $a = \mu_a + \mu_s$, the
optical depth $p(\mathbf{x}, \alpha)$ and integrating factor $c(\mathbf{x}, \alpha) = e^p$, the
ballistic radiance $u_0(\mathbf{x}, \alpha)$ and its positive constant $m_0 > 0$, and the exact
equivalence between the forward PDE problem `(2.7)`, `(2.14)` and the integral equation `(2.25)`.

## Main declarations

* `rteAttenuation`, `rteRayPoint`, `rteOpticalDepth`, `rteIntegratingFactor`,
  `rteBallisticRadiance`, `rteBallisticConstant`, `rteMinBallisticRadiance`: attenuation, ray
  parameterization, optical depth, integrating factor, ballistic radiance, and universal constant
  $m_0 > 0$.
* `contDiffOn_rteOpticalDepth`, `contDiffOn_rteIntegratingFactor`,
  `contDiffOn_rteBallisticRadiance`, `directionalDeriv_rteOpticalDepth`,
  `directionalDeriv_rteIntegratingFactor`: $C^2$ regularity away from $\mathbf{x} =
  \mathbf{x}_\alpha$ and directional derivative identities `(2.191)` and `(2.21)`.
* `IsForwardRTESolution`, `rteIntegralRHS`, `forwardRTESolution_eq_rteIntegralRHS`,
  `isForwardRTESolution_of_eq_rteIntegralRHS`: forward RTE predicate `(2.7)`--`(2.14)` and its
  equivalence with the integral equation `(2.25)`.

## Source correspondence

* `arXiv:2206.11675v1`, Section 2, `(2.7)`--`(2.14)`, `(2.17)`, `(2.19)`--`(2.28)`,
  `(2.189)`--`(2.191)`: all declarations above.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_11675

open Filter MeasureTheory Metric Set intervalIntegral
open scoped Topology Interval RealInnerProductSpace

/-! ### Section 1: Attenuation, Optical Depth, Integrating Factor, and Ballistic Radiance -/

/-- Total attenuation (emission) coefficient $a(\mathbf{x}) = \mu_a(\mathbf{x}) +
\mu_s(\mathbf{x})$ from `(2.10)`. -/
def rteAttenuation {n : ℕ} (μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  μa x + μs x

/-- Definitional equality for `rteAttenuation`. -/
theorem rteAttenuation_def {n : ℕ} (μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    rteAttenuation μa μs = fun x ↦ μa x + μs x := by rfl

/-- Pointwise evaluation for `rteAttenuation`. -/
@[simp, grind =]
theorem rteAttenuation_apply {n : ℕ} (μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : rteAttenuation μa μs x = μa x + μs x := by rfl

/-- Nonnegativity of `rteAttenuation` when $\mu_a, \mu_s \ge 0$. -/
theorem rteAttenuation_nonneg {n : ℕ} {μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμa : ∀ x, 0 ≤ μa x) (hμs : ∀ x, 0 ≤ μs x) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    0 ≤ rteAttenuation μa μs x := add_nonneg (hμa x) (hμs x)

/-- Vanishing of `rteAttenuation` outside $\Omega$ when $\mu_a, \mu_s$ vanish outside $\Omega$. -/
theorem rteAttenuation_eq_zero_of_notMem {n : ℕ} {A a b : ℝ}
    {μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμa0 : ∀ x ∉ rtePrism n A a b, μa x = 0)
    (hμs0 : ∀ x ∉ rtePrism n A a b, μs x = 0)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∉ rtePrism n A a b) :
    rteAttenuation μa μs x = 0 := by simp [hμa0 x hx, hμs0 x hx]

/-- Vanishing of `rteAttenuation` on $\mathbb{R}^{n+1} \setminus \mathrm{int}(\Omega)$ at points
with vertical coordinate $y \le a$ when $a \ge 0$ or arbitrary $a$, using only $y \le a$. -/
private lemma notMem_rtePrism_of_last_le {n : ℕ} {A a b : ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hy : x (Fin.last n) ≤ a) :
    x ∉ rtePrism n A a b := fun hx ↦ not_le.mpr (mem_rtePrism.mp hx).2.1 hy

/-- Ray-segment parameterization $\mathbf{z}(t) = \mathbf{x}_\alpha + t(\mathbf{x} -
\mathbf{x}_\alpha)$ from $\mathbf{x}_\alpha$ to $\mathbf{x}$ for $t \in \mathbb{R}$. -/
def rteRayPoint (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (α t : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  rteSourcePoint n α + t • (x - rteSourcePoint n α)

/-- Definitional formula for `rteRayPoint`. -/
theorem rteRayPoint_def (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (α t : ℝ) :
    rteRayPoint n x α t = rteSourcePoint n α + t • (x - rteSourcePoint n α) := by rfl

@[simp, grind =] theorem rteRayPoint_zero (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (α : ℝ) :
    rteRayPoint n x α 0 = rteSourcePoint n α := by simp [rteRayPoint]

@[simp, grind =] theorem rteRayPoint_one (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (α : ℝ) :
    rteRayPoint n x α 1 = x := by simp [rteRayPoint]

/-- Last coordinate of `rteRayPoint n x α t` equals $t \cdot x_{n+1}$ for $n \ge 1$. -/
theorem rteRayPoint_last {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin (n + 1))) (α t : ℝ) :
    rteRayPoint n x α t (Fin.last n) = t * x (Fin.last n) := by
  have hlast : (x - rteSourcePoint n α) (Fin.last n) = x (Fin.last n) := by
    rw [PiLp.sub_apply, rteSourcePoint_last_eq_zero hn α, sub_zero]
  rw [rteRayPoint_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    rteSourcePoint_last_eq_zero hn α, zero_add, hlast]

/-- Optical depth $p(\mathbf{x}, \alpha) = \|\mathbf{x} - \mathbf{x}_\alpha\| \int_0^1
a(\mathbf{x}_\alpha + t(\mathbf{x} - \mathbf{x}_\alpha))\,dt$ from `(2.189)`--`(2.190)`. -/
def rteOpticalDepth {n : ℕ} (aCoeff : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (α : ℝ) : ℝ :=
  ‖x - rteSourcePoint n α‖ * ∫ t in (0 : ℝ)..1, aCoeff (rteRayPoint n x α t)

/-- Definitional formula for `rteOpticalDepth`. -/
theorem rteOpticalDepth_def {n : ℕ} (aCoeff : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (α : ℝ) :
    rteOpticalDepth aCoeff x α =
      ‖x - rteSourcePoint n α‖ * ∫ t in (0 : ℝ)..1, aCoeff (rteRayPoint n x α t) := by rfl

/-- Integrating factor $c(\mathbf{x}, \alpha) = \exp(p(\mathbf{x}, \alpha))$ from `(2.20)`. -/
def rteIntegratingFactor {n : ℕ} (aCoeff : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (α : ℝ) : ℝ :=
  Real.exp (rteOpticalDepth aCoeff x α)

/-- Definitional formula for `rteIntegratingFactor`. -/
theorem rteIntegratingFactor_def {n : ℕ} (aCoeff : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (α : ℝ) :
    rteIntegratingFactor aCoeff x α = Real.exp (rteOpticalDepth aCoeff x α) := by rfl

theorem rteIntegratingFactor_pos {n : ℕ} (aCoeff : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (α : ℝ) :
    0 < rteIntegratingFactor aCoeff x α := Real.exp_pos _

/-- Ballistic radiance $u_0(\mathbf{x}, \alpha) = \int_{L(\mathbf{x}, \mathbf{x}_\alpha)}
f_\varepsilon(\mathbf{z}(s) - \mathbf{x}_\alpha)\,ds = \|\mathbf{x} - \mathbf{x}_\alpha\|
\int_0^1 f_\varepsilon(t(\mathbf{x} - \mathbf{x}_\alpha))\,dt$ from `(2.27)`. -/
def rteBallisticRadiance (n : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) (α : ℝ) : ℝ :=
  ‖x - rteSourcePoint n α‖ *
    ∫ t in (0 : ℝ)..1, rteSourceMollifier n ε (t • (x - rteSourcePoint n α))

/-- Definitional formula for `rteBallisticRadiance`. -/
theorem rteBallisticRadiance_def (n : ℕ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (α : ℝ) :
    rteBallisticRadiance n ε x α = ‖x - rteSourcePoint n α‖ *
      ∫ t in (0 : ℝ)..1, rteSourceMollifier n ε (t • (x - rteSourcePoint n α)) := by rfl

@[simp, grind =]
theorem rteBallisticRadiance_self (n : ℕ) (ε α : ℝ) :
    rteBallisticRadiance n ε (rteSourcePoint n α) α = 0 := by simp [rteBallisticRadiance]

/-- Universal radial ballistic integral constant
$m_0 = \int_0^\varepsilon f_\varepsilon(s e_0)\,ds$ representing the exact line integral of the
unit-mass source mollifier along any ray of length at least $\varepsilon$. -/
def rteBallisticConstant (n : ℕ) (ε : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..ε, rteSourceMollifier n ε (s • EuclideanSpace.single 0 (1 : ℝ))

/-- Definitional formula for `rteBallisticConstant`. -/
theorem rteBallisticConstant_def (n : ℕ) (ε : ℝ) :
    rteBallisticConstant n ε =
      ∫ s in (0 : ℝ)..ε, rteSourceMollifier n ε (s • EuclideanSpace.single 0 (1 : ℝ)) := by rfl

/-- Minimum of the ballistic radiance $u_0(\mathbf{x}, \alpha)$ over $\overline{\partial_1 \Omega}
\times [-d, d]$ (matching `(2.17)`, with closure ensuring the infimum is attained on the compact
bottom face). -/
def rteMinBallisticRadiance (n : ℕ) (A a d ε : ℝ) : ℝ :=
  sInf ((fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ rteBallisticRadiance n ε p.1 p.2) ''
    (rteClosedBottomBoundary n A a ×ˢ Set.Icc (-d) d))

/-- Definitional formula for `rteMinBallisticRadiance`. -/
theorem rteMinBallisticRadiance_def (n : ℕ) (A a d ε : ℝ) :
    rteMinBallisticRadiance n A a d ε =
      sInf ((fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ rteBallisticRadiance n ε p.1 p.2) ''
        (rteClosedBottomBoundary n A a ×ˢ Set.Icc (-d) d)) := by rfl

theorem rteOpticalDepth_nonneg {n : ℕ} {aCoeff : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (ha : ∀ x, 0 ≤ aCoeff x) (x : EuclideanSpace ℝ (Fin (n + 1))) (α : ℝ) :
    0 ≤ rteOpticalDepth aCoeff x α :=
  mul_nonneg (norm_nonneg _)
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ ha _)

theorem one_le_rteIntegratingFactor {n : ℕ} {aCoeff : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (ha : ∀ x, 0 ≤ aCoeff x) (x : EuclideanSpace ℝ (Fin (n + 1))) (α : ℝ) :
    1 ≤ rteIntegratingFactor aCoeff x α :=
  Real.one_le_exp (rteOpticalDepth_nonneg ha x α)

/-- When $y \le a$, the entire open segment from $\mathbf{x}_\alpha$ to $\mathbf{x}$ lies in
$\{y \le a\} \subset \mathbb{R}^{n+1} \setminus \Omega$, so $p(\mathbf{x}, \alpha) = 0$ and
$c(\mathbf{x}, \alpha) = 1$. -/
theorem rteOpticalDepth_eq_zero_of_last_le {n : ℕ} {A a b : ℝ} (hn : 1 ≤ n)
    {aCoeff : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (ha0 : ∀ z ∉ rtePrism n A a b, aCoeff z = 0)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx0 : 0 ≤ x (Fin.last n))
    (hxa : x (Fin.last n) ≤ a) (α : ℝ) :
    rteOpticalDepth aCoeff x α = 0 := by
  have ha_pos : 0 ≤ a := hx0.trans hxa
  have hint : ∫ t in (0 : ℝ)..1, aCoeff (rteRayPoint n x α t) = 0 := by
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le zero_le_one] at ht
    refine ha0 _ (notMem_rtePrism_of_last_le ?_)
    rw [rteRayPoint_last hn x α t]
    nlinarith [ht.1, ht.2, hx0, hxa, ha_pos]
  simp [rteOpticalDepth_def, hint]

/-- Under $0 \le y \le a$, the integrating factor satisfies $c(\mathbf{x}, \alpha) = 1$. -/
theorem rteIntegratingFactor_eq_one_of_last_le {n : ℕ} {A a b : ℝ} (hn : 1 ≤ n)
    {aCoeff : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (ha0 : ∀ z ∉ rtePrism n A a b, aCoeff z = 0)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx0 : 0 ≤ x (Fin.last n))
    (hxa : x (Fin.last n) ≤ a) (α : ℝ) :
    rteIntegratingFactor aCoeff x α = 1 := by
  rw [rteIntegratingFactor_def, rteOpticalDepth_eq_zero_of_last_le hn ha0 hx0 hxa α,
    Real.exp_zero]

/-- On the support of $f_\varepsilon(\mathbf{x} - \mathbf{x}_\alpha)$ (where
$\|\mathbf{x} - \mathbf{x}_\alpha\| < \varepsilon \le a$), $c(\mathbf{x}, \alpha) = 1$
(`(2.24)`). -/
theorem rteIntegratingFactor_mul_mollifier {n : ℕ} {A a b ε : ℝ}
    (hn : 1 ≤ n) (hε : 0 < ε) (hεa : ε ≤ a)
    {aCoeff : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (ha0 : ∀ z ∉ rtePrism n A a b, aCoeff z = 0)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx0 : 0 ≤ x (Fin.last n)) (α : ℝ) :
    rteIntegratingFactor aCoeff x α * rteSourceMollifier n ε (x - rteSourcePoint n α) =
      rteSourceMollifier n ε (x - rteSourcePoint n α) := by
  by_cases hlt : ‖x - rteSourcePoint n α‖ < ε
  · have hxa : x (Fin.last n) ≤ a :=
      ((last_le_norm_sub_rteSourcePoint hn hx0).trans hlt.le).trans hεa
    rw [rteIntegratingFactor_eq_one_of_last_le hn ha0 hx0 hxa α, one_mul]
  · rw [rteSourceMollifier_eq_zero_of_le hε (not_lt.mp hlt), mul_zero]

/-- Radial rescaling identity for the line integral of `rteSourceMollifier n ε` along any vector
`v` with `‖v‖ ≥ ε`. -/
private lemma ball_ray_integral_eq_const {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : ε ≤ ‖v‖) :
    ‖v‖ * ∫ t in (0 : ℝ)..1, rteSourceMollifier n ε (t • v) = rteBallisticConstant n ε := by
  have hv_pos : 0 < ‖v‖ := hε.trans_le hv
  let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hcongr : (∫ t in (0 : ℝ)..1, rteSourceMollifier n ε (t • v)) =
      ∫ t in (0 : ℝ)..1, rteSourceMollifier n ε ((t * ‖v‖) • e₀) := by
    refine intervalIntegral.integral_congr fun t _ ↦ rteSourceMollifier_eq_of_norm_eq ε ?_
    rw [norm_smul, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos hv_pos]
  rw [hcongr]
  have hrescale := intervalIntegral.mul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
    (f := fun s ↦ rteSourceMollifier n ε (s • e₀)) ‖v‖
  rw [zero_mul, one_mul] at hrescale
  rw [hrescale]
  have hcont : Continuous (fun s : ℝ ↦ rteSourceMollifier n ε (s • e₀)) :=
    (contDiff_rteSourceMollifier hε).continuous.comp (continuous_id.smul continuous_const)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 ε) (hcont.intervalIntegrable ε ‖v‖)
  have htail : ∫ s in ε..‖v‖, rteSourceMollifier n ε (s • e₀) = 0 := by
    refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hv] at hs
    refine rteSourceMollifier_eq_zero_of_le hε ?_
    rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg (hε.le.trans hs.1)]
    exact hs.1
  rw [← hsplit, htail, add_zero, rteBallisticConstant_def]

/-- Strict positivity of `rteBallisticConstant n ε` for every $\varepsilon > 0$. -/
theorem rteBallisticConstant_pos {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    0 < rteBallisticConstant n ε := by
  let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  let g : ℝ → ℝ := fun s ↦ rteSourceMollifier n ε (s • e₀)
  have hg_cont : Continuous g :=
    (contDiff_rteSourceMollifier hε).continuous.comp (continuous_id.smul continuous_const)
  have hg_nonneg : ∀ s ∈ Set.Ioc 0 ε, 0 ≤ g s := fun s _ ↦ rteSourceMollifier_nonneg ε _
  have hg_pos : 0 < g 0 := by
    rw [show g 0 = rteSourceMollifier n ε 0 by simp [g], rteSourceMollifier_pos_iff hε]
    simpa using hε
  obtain ⟨s₀, hs₀_mem, hs₀_pos⟩ : ∃ s₀ ∈ Set.Icc 0 ε, 0 < g s₀ := by
    have hnhds : ∀ᶠ s in 𝓝 0, 0 < g s := hg_cont.continuousAt.eventually (Ioi_mem_nhds hg_pos)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨min (δ / 2) (ε / 2), ⟨(lt_min (half_pos hδ_pos) (half_pos hε)).le,
      ((min_le_right _ _).trans_lt (half_lt_self hε)).le⟩, hδ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_pos (lt_min (half_pos hδ_pos) (half_pos hε))]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  rw [rteBallisticConstant_def]
  exact intervalIntegral.integral_pos hε hg_cont.continuousOn hg_nonneg ⟨s₀, hs₀_mem, hs₀_pos⟩

/-- Whenever $\varepsilon \le \|\mathbf{x} - \mathbf{x}_\alpha\|$, the ballistic radiance equals the
universal positive constant `rteBallisticConstant n ε`. -/
theorem rteBallisticRadiance_eq_constant {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin (n + 1))} {α : ℝ} (hx : ε ≤ ‖x - rteSourcePoint n α‖) :
    rteBallisticRadiance n ε x α = rteBallisticConstant n ε :=
  ball_ray_integral_eq_const hε hx

/-- For $n \ge 1$ and $0 < \varepsilon \le a \le y$, $u_0(\mathbf{x}, \alpha) = m_0 > 0$. -/
theorem rteBallisticRadiance_eq_constant_of_last_ge {n : ℕ} {a ε : ℝ}
    (hn : 1 ≤ n) (hε : 0 < ε) (hεa : ε ≤ a)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : a ≤ x (Fin.last n)) (α : ℝ) :
    rteBallisticRadiance n ε x α = rteBallisticConstant n ε :=
  rteBallisticRadiance_eq_constant hε
    ((hεa.trans hx).trans (last_le_norm_sub_rteSourcePoint hn ((hε.le.trans hεa).trans hx)))

/-- The minimum ballistic radiance $m$ in `(2.17)` equals `rteBallisticConstant n ε` and is
strictly positive whenever $n \ge 1$, $A \ge 0$, $d \ge 0$, and $0 < \varepsilon \le a$. -/
theorem rteMinBallisticRadiance_eq_constant {n : ℕ} {A a d ε : ℝ}
    (hn : 1 ≤ n) (hA : 0 ≤ A) (hd : 0 ≤ d) (hε : 0 < ε) (hεa : ε ≤ a) :
    rteMinBallisticRadiance n A a d ε = rteBallisticConstant n ε := by
  have hne : (rteClosedBottomBoundary n A a ×ˢ Set.Icc (-d) d).Nonempty :=
    (rteClosedBottomBoundary_nonempty hA).prod ⟨0, neg_nonpos.mpr hd, hd⟩
  have heq :
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ rteBallisticRadiance n ε p.1 p.2) ''
        (rteClosedBottomBoundary n A a ×ˢ Set.Icc (-d) d) = {rteBallisticConstant n ε} := by
    ext r
    simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨x, α⟩, ⟨hx, _⟩, rfl⟩
      exact rteBallisticRadiance_eq_constant_of_last_ge hn hε hεa
        (mem_rteClosedBottomBoundary.mp hx).2.ge α
    · rintro rfl
      rcases hne with ⟨⟨x, α⟩, hx, hα⟩
      exact ⟨(x, α), ⟨hx, hα⟩, rteBallisticRadiance_eq_constant_of_last_ge hn hε hεa
        (mem_rteClosedBottomBoundary.mp hx).2.ge α⟩
  rw [rteMinBallisticRadiance_def, heq, csInf_singleton]

/-- Strict positivity of `rteMinBallisticRadiance n A a d ε` (`(2.17)`). -/
theorem rteMinBallisticRadiance_pos {n : ℕ} {A a d ε : ℝ}
    (hn : 1 ≤ n) (hA : 0 ≤ A) (hd : 0 ≤ d) (hε : 0 < ε) (hεa : ε ≤ a) :
    0 < rteMinBallisticRadiance n A a d ε := by
  rw [rteMinBallisticRadiance_eq_constant hn hA hd hε hεa]
  exact rteBallisticConstant_pos hε

/-- Strict positivity of `rteBallisticRadiance n ε x α` whenever $\mathbf{x} \neq
\mathbf{x}_\alpha$ and $\varepsilon > 0$. -/
theorem rteBallisticRadiance_pos_of_ne {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin (n + 1))} {α : ℝ} (hx : x ≠ rteSourcePoint n α) :
    0 < rteBallisticRadiance n ε x α := by
  have hnorm : 0 < ‖x - rteSourcePoint n α‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  rw [rteBallisticRadiance_def]
  refine mul_pos hnorm ?_
  have hcont : Continuous (fun t : ℝ ↦ rteSourceMollifier n ε (t • (x - rteSourcePoint n α))) :=
    (contDiff_rteSourceMollifier hε).continuous.comp (continuous_id.smul continuous_const)
  have h0 : 0 < rteSourceMollifier n ε ((0 : ℝ) • (x - rteSourcePoint n α)) := by
    simpa [rteSourceMollifier_pos_iff hε] using hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
    (hcont.continuousAt.eventually (Ioi_mem_nhds h0))
  have ht_mem : min (δ / 2) (1 / 2) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(lt_min (half_pos hδ_pos) one_half_pos).le, ((min_le_right _ _).trans_lt one_half_lt_one).le⟩
  refine intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
    (fun t _ ↦ rteSourceMollifier_nonneg ε _) ⟨min (δ / 2) (1 / 2), ht_mem, hδ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero,
    abs_of_pos (lt_min (half_pos hδ_pos) one_half_pos)]
  exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)

/-! ### Section 2: Joint Smoothness and Directional Derivatives of `p`, `c`, and Ray Integrals -/

private def rteSourcePointCLM' (n : ℕ) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := rteSourcePoint n
      map_add' := fun a b ↦ by ext k; simp [rteSourcePoint_apply]; split_ifs <;> ring
      map_smul' := fun c a ↦ by ext k; simp [rteSourcePoint_apply] }

private lemma coe_rteSourcePointCLM' (n : ℕ) : ⇑(rteSourcePointCLM' n) = rteSourcePoint n := rfl

private lemma isOpen_rayDiffSet (n : ℕ) :
    IsOpen {q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ | q.1 ≠ rteSourcePoint n q.2} := by
  have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
      q.1 - rteSourcePoint n q.2) :=
    continuous_fst.sub ((coe_rteSourcePointCLM' n ▸ (rteSourcePointCLM' n).continuous).comp
      continuous_snd)
  have hpre : (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ q.1 - rteSourcePoint n q.2) ⁻¹'
      {y : EuclideanSpace ℝ (Fin (n + 1)) | y ≠ 0} =
      {q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ | q.1 ≠ rteSourcePoint n q.2} := by
    ext q; simp [sub_ne_zero]
  rw [← hpre]
  exact isOpen_ne.preimage hcont

private lemma contDiffAt_norm_sub_rteSourcePoint {n : ℕ}
    {q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ} (hq : q.1 ≠ rteSourcePoint n q.2) :
    ContDiffAt ℝ (2 : ℕ∞) (fun r : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
      ‖r.1 - rteSourcePoint n r.2‖) q := by
  have hsrc : ContDiff ℝ (2 : ℕ∞) (fun r : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
      rteSourcePoint n r.2) :=
    coe_rteSourcePointCLM' n ▸ (rteSourcePointCLM' n).contDiff.comp contDiff_snd
  have hsub : ContDiff ℝ (2 : ℕ∞) (fun r : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
      r.1 - rteSourcePoint n r.2) :=
    contDiff_fst.sub hsrc
  exact hsub.contDiffAt.norm ℝ (sub_ne_zero.mpr hq)

private lemma contDiffOn_rayIntegral {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
    (hφ : ContDiff ℝ (2 : ℕ∞) (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ φ p.1 p.2)) :
    ContDiffOn ℝ (2 : ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
        ‖q.1 - rteSourcePoint n q.2‖ * ∫ t in (0 : ℝ)..1, φ (rteRayPoint n q.1 q.2 t) q.2)
      {q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ | q.1 ≠ rteSourcePoint n q.2} := by
  have hsrc : ContDiff ℝ (2 : ℕ∞) (fun r : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
      rteSourcePoint n r.2) :=
    coe_rteSourcePointCLM' n ▸ (rteSourcePointCLM' n).contDiff.comp contDiff_snd
  have hray_cd : ContDiff ℝ (2 : ℕ∞)
      (fun p : (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) × ℝ ↦
        (rteRayPoint n p.1.1 p.1.2 p.2, p.1.2)) := by
    have h1 : ContDiff ℝ (2 : ℕ∞)
        (fun p : (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) × ℝ ↦
          rteSourcePoint n p.1.2 + p.2 • (p.1.1 - rteSourcePoint n p.1.2)) :=
      (hsrc.comp contDiff_fst).add (contDiff_snd.smul
        ((contDiff_fst.comp contDiff_fst).sub (hsrc.comp contDiff_fst)))
    exact h1.prodMk (contDiff_snd.comp contDiff_fst)
  have hcomp : ContDiff ℝ (2 : ℕ∞)
      (fun p : (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) × ℝ ↦
        φ (rteRayPoint n p.1.1 p.1.2 p.2) p.1.2) :=
    hφ.comp hray_cd
  have hint_cd : ContDiff ℝ (2 : ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
        ∫ t in (0 : ℝ)..1, φ (rteRayPoint n q.1 q.2 t) q.2) :=
    ContDiff.parametric_intervalIntegral hcomp
  intro q hq
  exact ((contDiffAt_norm_sub_rteSourcePoint hq).mul (hint_cd.contDiffAt (x := q))).contDiffWithinAt

/-- Joint $C^1$ (in fact $C^2$) regularity of `rteOpticalDepth` away from
$\mathbf{x} = \mathbf{x}_\alpha$. -/
theorem contDiffOn_rteOpticalDepth {n : ℕ} {aCoeff : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (ha : ContDiff ℝ (2 : ℕ∞) aCoeff) :
    ContDiffOn ℝ (2 : ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ rteOpticalDepth aCoeff q.1 q.2)
      {q | q.1 ≠ rteSourcePoint n q.2} := by
  have hφ : ContDiff ℝ (2 : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ aCoeff p.1) :=
    ha.comp contDiff_fst
  simpa only [rteOpticalDepth_def] using contDiffOn_rayIntegral (fun z _ ↦ aCoeff z) hφ

/-- Joint $C^1$ (in fact $C^2$) regularity of `rteIntegratingFactor` away from
$\mathbf{x} = \mathbf{x}_\alpha$. -/
theorem contDiffOn_rteIntegratingFactor {n : ℕ}
    {aCoeff : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (ha : ContDiff ℝ (2 : ℕ∞) aCoeff) :
    ContDiffOn ℝ (2 : ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ rteIntegratingFactor aCoeff q.1 q.2)
      {q | q.1 ≠ rteSourcePoint n q.2} :=
  (contDiffOn_rteOpticalDepth ha).exp

/-- Joint $C^2$ regularity of `rteBallisticRadiance` away from $\mathbf{x} = \mathbf{x}_\alpha$. -/
theorem contDiffOn_rteBallisticRadiance {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ (2 : ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ rteBallisticRadiance n ε q.1 q.2)
      {q | q.1 ≠ rteSourcePoint n q.2} := by
  have hmoll : ContDiff ℝ (2 : ℕ∞) (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
      rteSourceMollifier n ε (p.1 - rteSourcePoint n p.2)) := by
    have hsrc : ContDiff ℝ (2 : ℕ∞) (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
        rteSourcePoint n p.2) :=
      coe_rteSourcePointCLM' n ▸ (rteSourcePointCLM' n).contDiff.comp contDiff_snd
    exact ((contDiff_rteSourceMollifier hε).of_le (by simp)).comp (contDiff_fst.sub hsrc)
  have hres := contDiffOn_rayIntegral (fun z β ↦ rteSourceMollifier n ε (z - rteSourcePoint n β))
    hmoll
  simpa only [rteBallisticRadiance_def, rteRayPoint_def, add_sub_cancel_left] using hres

/-- Fundamental ray-differentiation identity: for any continuous $g$ along the ray from
$\mathbf{x}_\alpha$ to $\mathbf{x}$ ($\mathbf{x} \neq \mathbf{x}_\alpha$), the map
$s \mapsto s \int_0^1 g(\mathbf{x}_\alpha + t s \nu(\mathbf{x}, \alpha))\,dt$ satisfies
$D_\nu (I)(\mathbf{x}, \alpha) = g(\mathbf{x})$. -/
private lemma hasDerivAt_ray_integral_along_ray {n : ℕ}
    (x : EuclideanSpace ℝ (Fin (n + 1))) (α : ℝ) (hx : x ≠ rteSourcePoint n α)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg : Continuous g) :
    HasDerivAt
      (fun s : ℝ ↦
        ‖(rteSourcePoint n α + s • rteRayDir n x α) - rteSourcePoint n α‖ *
          ∫ t in (0 : ℝ)..1,
            g (rteRayPoint n (rteSourcePoint n α + s • rteRayDir n x α) α t))
      (g x) ‖x - rteSourcePoint n α‖ := by
  let L := ‖x - rteSourcePoint n α‖
  let ν := rteRayDir n x α
  have hL_pos : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hν_norm : ‖ν‖ = 1 := norm_rteRayDir_eq_one hx
  have hray_end : rteSourcePoint n α + L • ν = x := by
    simp [L, ν, rteRayDir_def, smul_smul, mul_inv_cancel₀ hL_pos.ne']
  let h : ℝ → ℝ := fun τ ↦ g (rteSourcePoint n α + τ • ν)
  have hh_cont : Continuous h :=
    hg.comp (continuous_const.add (continuous_id.smul continuous_const))
  have heq : ∀ᶠ s in 𝓝 L,
      ‖(rteSourcePoint n α + s • ν) - rteSourcePoint n α‖ *
          ∫ t in (0 : ℝ)..1, g (rteRayPoint n (rteSourcePoint n α + s • ν) α t) =
        ∫ τ in (0 : ℝ)..s, h τ := by
    filter_upwards [Ioi_mem_nhds hL_pos] with s hs
    have hs_pos : 0 < s := hs
    rw [add_sub_cancel_left, norm_smul, hν_norm, mul_one, Real.norm_eq_abs, abs_of_pos hs_pos]
    have hcongr : (∫ t in (0 : ℝ)..1, g (rteRayPoint n (rteSourcePoint n α + s • ν) α t)) =
        ∫ t in (0 : ℝ)..1, h (t * s) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp [h, rteRayPoint_def, smul_smul]
    rw [hcongr]
    have hres := intervalIntegral.mul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
      (f := h) s
    rw [zero_mul, one_mul] at hres
    exact hres
  have hftc : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, h τ) (h L) L :=
    intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 L)
      (hh_cont.stronglyMeasurableAtFilter _ _) hh_cont.continuousAt
  have hval : h L = g x := by simp [h, hray_end]
  rw [hval] at hftc
  exact hftc.congr_of_eventuallyEq heq

/-- Directional derivative identity `(2.191)`: $D_\nu p(\mathbf{x}, \alpha) = a(\mathbf{x})$
whenever $\mathbf{x} \neq \mathbf{x}_\alpha$ and $a \in C^2(\mathbb{R}^{n+1})$. -/
theorem directionalDeriv_rteOpticalDepth {n : ℕ}
    {aCoeff : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (ha : ContDiff ℝ (2 : ℕ∞) aCoeff)
    {x : EuclideanSpace ℝ (Fin (n + 1))} {α : ℝ} (hx : x ≠ rteSourcePoint n α) :
    fderiv ℝ (fun z ↦ rteOpticalDepth aCoeff z α) x (rteRayDir n x α) = aCoeff x := by
  let L := ‖x - rteSourcePoint n α‖
  let ν := rteRayDir n x α
  have hL_pos : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hcd := (contDiffOn_rteOpticalDepth ha (x, α) hx).contDiffAt
    ((isOpen_rayDiffSet n).mem_nhds hx)
  have hdiff_pair : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ rteOpticalDepth aCoeff q.1 q.2) (x, α) :=
    hcd.differentiableAt (by simp)
  have hslice : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ (z, α)) x :=
    differentiableAt_id.prodMk (differentiableAt_const α)
  have hdiff_x : DifferentiableAt ℝ (fun z ↦ rteOpticalDepth aCoeff z α) x :=
    DifferentiableAt.comp (f := fun z ↦ (z, α)) x hdiff_pair hslice
  have hline : HasDerivAt (fun s : ℝ ↦ rteSourcePoint n α + s • ν) ν L := by
    have h2 : HasDerivAt (fun s : ℝ ↦ s • ν) ν L := by
      simpa using (hasDerivAt_id L).smul_const ν
    exact h2.const_add (rteSourcePoint n α)
  have hcomp : HasDerivAt (fun s : ℝ ↦ rteOpticalDepth aCoeff (rteSourcePoint n α + s • ν) α)
      (fderiv ℝ (fun z ↦ rteOpticalDepth aCoeff z α) x ν) L := by
    have hray_end : rteSourcePoint n α + L • ν = x := by
      simp [L, ν, rteRayDir_def, smul_smul, mul_inv_cancel₀ hL_pos.ne']
    have hdiff_at : DifferentiableAt ℝ (fun z ↦ rteOpticalDepth aCoeff z α)
        (rteSourcePoint n α + L • ν) := hray_end.symm ▸ hdiff_x
    have hc := hdiff_at.hasFDerivAt.comp_hasDerivAt L hline
    rwa [hray_end] at hc
  have hray := hasDerivAt_ray_integral_along_ray x α hx ha.continuous
  exact hcomp.unique hray

/-- Directional derivative identity `(2.21)`:
$D_\nu c(\mathbf{x}, \alpha) = a(\mathbf{x}) c(\mathbf{x}, \alpha)$. -/
theorem directionalDeriv_rteIntegratingFactor {n : ℕ}
    {aCoeff : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (ha : ContDiff ℝ (2 : ℕ∞) aCoeff)
    {x : EuclideanSpace ℝ (Fin (n + 1))} {α : ℝ} (hx : x ≠ rteSourcePoint n α) :
    fderiv ℝ (fun z ↦ rteIntegratingFactor aCoeff z α) x (rteRayDir n x α) =
      aCoeff x * rteIntegratingFactor aCoeff x α := by
  have hcd := (contDiffOn_rteOpticalDepth ha (x, α) hx).contDiffAt
    ((isOpen_rayDiffSet n).mem_nhds hx)
  have hdiff_pair : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ rteOpticalDepth aCoeff q.1 q.2) (x, α) :=
    hcd.differentiableAt (by simp)
  have hslice : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ (z, α)) x :=
    differentiableAt_id.prodMk (differentiableAt_const α)
  have hdiff_x : DifferentiableAt ℝ (fun z ↦ rteOpticalDepth aCoeff z α) x :=
    DifferentiableAt.comp (f := fun z ↦ (z, α)) x hdiff_pair hslice
  have hexp := (Real.hasDerivAt_exp (rteOpticalDepth aCoeff x α)).comp_hasFDerivAt x
    hdiff_x.hasFDerivAt
  have heq : (fun z ↦ rteIntegratingFactor aCoeff z α) =
      Real.exp ∘ fun z ↦ rteOpticalDepth aCoeff z α := by
    ext z; rfl
  rw [heq, hexp.fderiv, smul_apply, smul_eq_mul,
    directionalDeriv_rteOpticalDepth ha hx, rteIntegratingFactor_def, mul_comm]

/-! ### Section 3: Forward RTE Problem `(2.7)`--`(2.14)` and Integral Equivalence `(2.25)` -/

/-- Forward problem `(2.7)`--`(2.14)` for the stationary RTE on $\overline{D^{n+1}} \times
[-d, d]$: $u$ is jointly continuous on $\overline{D^{n+1}} \times [-d, d]$, jointly $C^1$ away
from $\{\mathbf{x} = \mathbf{x}_\alpha\}$ (with spatial derivative
`fderivWithin ℝ (fun z ↦ u z α) (rteSlab n b) x`), satisfies `(2.14)`
$u(\mathbf{x}_\alpha, \alpha) = 0$, and satisfies the RTE `(2.7)` on
$(\overline{D^{n+1}} \times [-d, d]) \setminus \{\mathbf{x} = \mathbf{x}_\alpha\}$. -/
def IsForwardRTESolution (n : ℕ) (b d ε : ℝ)
    (μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ) : Prop :=
  ContinuousOn (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ u q.1 q.2)
    (rteSlab n b ×ˢ Set.Icc (-d) d) ∧
  ContDiffOn ℝ (1 : ℕ∞) (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ u q.1 q.2)
    {q ∈ rteSlab n b ×ˢ Set.Icc (-d) d | q.1 ≠ rteSourcePoint n q.2} ∧
  (∀ α ∈ Set.Icc (-d) d, u (rteSourcePoint n α) α = 0) ∧
  (∀ x ∈ rteSlab n b, ∀ α ∈ Set.Icc (-d) d, x ≠ rteSourcePoint n α →
    fderivWithin ℝ (fun z ↦ u z α) (rteSlab n b) x (rteRayDir n x α) +
        rteAttenuation μa μs x * u x α =
      (μs x * ∫ β in (-d)..d, K x α β * u x β) +
        rteSourceMollifier n ε (x - rteSourcePoint n α))

/-- Definitional characterization of `IsForwardRTESolution`. -/
theorem isForwardRTESolution_iff (n : ℕ) (b d ε : ℝ)
    (μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ) :
    IsForwardRTESolution n b d ε μa μs K u ↔
      ContinuousOn (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ u q.1 q.2)
        (rteSlab n b ×ˢ Set.Icc (-d) d) ∧
      ContDiffOn ℝ (1 : ℕ∞) (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ u q.1 q.2)
        {q ∈ rteSlab n b ×ˢ Set.Icc (-d) d | q.1 ≠ rteSourcePoint n q.2} ∧
      (∀ α ∈ Set.Icc (-d) d, u (rteSourcePoint n α) α = 0) ∧
      (∀ x ∈ rteSlab n b, ∀ α ∈ Set.Icc (-d) d, x ≠ rteSourcePoint n α →
        fderivWithin ℝ (fun z ↦ u z α) (rteSlab n b) x (rteRayDir n x α) +
            rteAttenuation μa μs x * u x α =
          (μs x * ∫ β in (-d)..d, K x α β * u x β) +
            rteSourceMollifier n ε (x - rteSourcePoint n α)) :=
  Iff.rfl

/-- Right-hand side of the integral equation `(2.25)`:
$u(\mathbf{x}, \alpha) = \frac{1}{c(\mathbf{x}, \alpha)} \int_{L(\mathbf{x}, \mathbf{x}_\alpha)}
c(\mathbf{z}, \alpha) \mu_s(\mathbf{z}) \int_{-d}^d K(\mathbf{z}, \alpha, \beta)
u(\mathbf{z}, \beta)\,d\beta\,ds + \frac{1}{c(\mathbf{x}, \alpha)} u_0(\mathbf{x}, \alpha)$. -/
def rteIntegralRHS (n : ℕ) (d ε : ℝ)
    (μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (α : ℝ) : ℝ :=
  (rteIntegratingFactor (rteAttenuation μa μs) x α)⁻¹ *
    ((‖x - rteSourcePoint n α‖ *
      ∫ t in (0 : ℝ)..1,
        rteIntegratingFactor (rteAttenuation μa μs) (rteRayPoint n x α t) α *
          μs (rteRayPoint n x α t) *
          ∫ β in (-d)..d, K (rteRayPoint n x α t) α β * u (rteRayPoint n x α t) β) +
      rteBallisticRadiance n ε x α)

/-- Definitional formula for `rteIntegralRHS`. -/
theorem rteIntegralRHS_def (n : ℕ) (d ε : ℝ)
    (μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (α : ℝ) :
    rteIntegralRHS n d ε μa μs K u x α =
      (rteIntegratingFactor (rteAttenuation μa μs) x α)⁻¹ *
        ((‖x - rteSourcePoint n α‖ *
          ∫ t in (0 : ℝ)..1,
            rteIntegratingFactor (rteAttenuation μa μs) (rteRayPoint n x α t) α *
              μs (rteRayPoint n x α t) *
              ∫ β in (-d)..d, K (rteRayPoint n x α t) α β * u (rteRayPoint n x α t) β) +
          rteBallisticRadiance n ε x α) := by rfl

private lemma continuous_rteOpticalDepth {n : ℕ}
    {aCoeff : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (ha : Continuous aCoeff) (α : ℝ) :
    Continuous (fun z ↦ rteOpticalDepth aCoeff z α) := by
  have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖z - rteSourcePoint n α‖) :=
    (continuous_id.sub continuous_const).norm
  have h2 : Continuous (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ∫ t in (0 : ℝ)..1, aCoeff (rteRayPoint n z α t)) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    exact ha.comp (continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const)))
  exact h1.mul h2

private lemma continuousOn_ray_scattering {n : ℕ} {A a b d L : ℝ}
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμs_cont : Continuous μs)
    (hμs0 : ∀ z ∉ rtePrism n A a b, μs z = 0)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)))
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ u q.1 q.2)
      (rteSlab n b ×ˢ Set.Icc (-d) d))
    {α : ℝ} (hα : α ∈ Set.Icc (-d) d) {γ : ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    (hγ_cont : Continuous γ) (hγ_mem : ∀ s ∈ Set.Icc 0 L, γ s ∈ rteSlab n b) :
    ContinuousOn (fun s ↦ μs (γ s) * ∫ β in (-d)..d, K (γ s) α β * u (γ s) β)
      (Set.Icc 0 L) := by
  classical
  have hd : -d ≤ d := hα.1.trans hα.2
  let S₁ := Set.Icc 0 L ∩ γ ⁻¹' rteClosedPrism n A a b
  let S₂ := Set.Icc 0 L ∩ γ ⁻¹' (rtePrism n A a b)ᶜ
  have hS1 : IsClosed S₁ := isClosed_Icc.inter ((isClosed_rteClosedPrism n A a b).preimage hγ_cont)
  have hS2 : IsClosed S₂ :=
    isClosed_Icc.inter ((isOpen_rtePrism n A a b).isClosed_compl.preimage hγ_cont)
  have hUnion : Set.Icc 0 L = S₁ ∪ S₂ := by
    ext s; simp only [S₁, S₂, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff]
    exact ⟨fun hs ↦ if h : γ s ∈ rtePrism n A a b
      then Or.inl ⟨hs, rtePrism_subset_rteClosedPrism n A a b h⟩ else Or.inr ⟨hs, h⟩,
      fun h ↦ h.elim And.left And.left⟩
  have h1 : ContinuousOn (fun s ↦ μs (γ s) * ∫ β in (-d)..d, K (γ s) α β * u (γ s) β) S₁ := by
    let proj : ℝ → Set.Icc (-d) d := Set.projIcc (-d) d hd
    have hs1 : Continuous (fun p : S₁ × ℝ ↦ γ (p.1 : ℝ)) :=
      hγ_cont.comp (continuous_subtype_val.comp continuous_fst)
    have hp2 : Continuous (fun p : S₁ × ℝ ↦ (proj p.2 : ℝ)) :=
      continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)
    have hF : Continuous (Function.uncurry fun (s : S₁) (β : ℝ) ↦
        K (γ s.1) α (proj β : ℝ) * u (γ s.1) (proj β : ℝ)) :=
      (hK_cont.comp_continuous (hs1.prodMk (continuous_const.prodMk hp2))
        fun p ↦ ⟨p.1.2.2, ⟨hα, (proj p.2).2⟩⟩).mul
        (hu_cont.comp_continuous (hs1.prodMk hp2)
          fun p ↦ ⟨hγ_mem p.1.1 p.1.2.1, (proj p.2).2⟩)
    have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hF (-d) d
    have hcongr : ContinuousOn (fun s ↦ ∫ β in (-d)..d, K (γ s) α β * u (γ s) β) S₁ :=
      continuousOn_iff_continuous_domRestrict.mpr <| hint.congr fun s ↦
        intervalIntegral.integral_congr fun β hβ ↦ by
          rw [Set.uIcc_of_le hd] at hβ; simp [proj, Set.projIcc_of_mem hd hβ]
    exact (hμs_cont.comp hγ_cont).continuousOn.mul hcongr
  have h2 : ContinuousOn (fun s ↦ μs (γ s) * ∫ β in (-d)..d, K (γ s) α β * u (γ s) β) S₂ :=
    (continuousOn_const (c := (0 : ℝ))).congr fun s hs ↦ by simp [hμs0 (γ s) hs.2]
  exact hUnion ▸ h1.union_of_isClosed h2 hS1 hS2

private lemma hasDerivWithinAt_ray_slice {n : ℕ} {b d L s : ℝ}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    (hu_cd : ContDiffOn ℝ (1 : ℕ∞) (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ u q.1 q.2)
      {q ∈ rteSlab n b ×ˢ Set.Icc (-d) d | q.1 ≠ rteSourcePoint n q.2})
    {α : ℝ} (hα : α ∈ Set.Icc (-d) d)
    {γ : ℝ → EuclideanSpace ℝ (Fin (n + 1))} {ν : EuclideanSpace ℝ (Fin (n + 1))}
    (hγ_s : γ s ∈ rteSlab n b) (hs_ne : γ s ≠ rteSourcePoint n α)
    (hγ_deriv : HasDerivWithinAt γ ν (Set.Icc 0 L) s)
    (hγ_maps : Set.MapsTo γ (Set.Icc 0 L) (rteSlab n b)) :
    HasDerivWithinAt (fun τ ↦ u (γ τ) α)
      (fderivWithin ℝ (fun z ↦ u z α) (rteSlab n b) (γ s) ν) (Set.Icc 0 L) s := by
  let inl := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ
  have h1 : (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ (z, α)) = fun z ↦ inl z + (0, α) := by
    ext <;> simp [inl]
  have h_slice : HasFDerivWithinAt (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ (z, α))
      inl (rteSlab n b) (γ s) := h1 ▸ (inl.hasFDerivAt.add_const (0, α)).hasFDerivWithinAt
  have h_u_diff := (hu_cd.differentiableOn one_ne_zero) (γ s, α) ⟨⟨hγ_s, hα⟩, hs_ne⟩
  have hmaps : Set.MapsTo (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ (z, α))
      (rteSlab n b ∩ {z | z ≠ rteSourcePoint n α})
      {q ∈ rteSlab n b ×ˢ Set.Icc (-d) d | q.1 ≠ rteSourcePoint n q.2} :=
    fun z hz ↦ ⟨⟨hz.1, hα⟩, hz.2⟩
  have h_u_slab_ne : DifferentiableWithinAt ℝ (fun z ↦ u z α)
      (rteSlab n b ∩ {z | z ≠ rteSourcePoint n α}) (γ s) := by
    change DifferentiableWithinAt ℝ
      ((fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ u q.1 q.2) ∘ fun z ↦ (z, α))
      (rteSlab n b ∩ {z | z ≠ rteSourcePoint n α}) (γ s)
    exact (h_u_diff.hasFDerivWithinAt.comp (γ s)
      (h_slice.mono Set.inter_subset_left) hmaps).differentiableWithinAt
  have h_u_slab : HasFDerivWithinAt (fun z ↦ u z α)
      (fderivWithin ℝ (fun z ↦ u z α) (rteSlab n b) (γ s)) (rteSlab n b) (γ s) :=
    (h_u_slab_ne.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hs_ne)))).hasFDerivWithinAt
  exact h_u_slab.comp_hasDerivWithinAt s hγ_deriv hγ_maps

private lemma ray_integral_rescale {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) (α : ℝ)
    (hx : x ≠ rteSourcePoint n α) (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    ∫ s in (0 : ℝ)..‖x - rteSourcePoint n α‖, φ (rteSourcePoint n α + s • rteRayDir n x α) =
      ‖x - rteSourcePoint n α‖ * ∫ t in (0 : ℝ)..1, φ (rteRayPoint n x α t) := by
  let L := ‖x - rteSourcePoint n α‖
  have hL_pos : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  let g : ℝ → ℝ := fun s ↦ φ (rteRayPoint n x α (s / L))
  have hcongr : (∫ s in (0 : ℝ)..L, φ (rteSourcePoint n α + s • rteRayDir n x α)) =
      ∫ s in (0 : ℝ)..L, g s :=
    intervalIntegral.integral_congr fun s _ ↦ by
      simp [g, rteRayPoint_def, rteRayDir_def, L, smul_smul, div_eq_mul_inv]
  have hsc := intervalIntegral.mul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1) (f := g) L
  rw [zero_mul, one_mul] at hsc
  refine hcongr.trans (hsc.symm.trans
    (congrArg (L * ·) (intervalIntegral.integral_congr fun t _ ↦ ?_)))
  dsimp [g]; rw [mul_div_cancel_right₀ t hL_pos.ne']

/-- When $u$ solves `(2.7)` with initial condition `(2.14)`, `(2.24)` and the fundamental theorem
of calculus along the ray segment $L(\mathbf{x}, \mathbf{x}_\alpha)$ imply the integral
equation `(2.25)`: `u x α = rteIntegralRHS n d ε μa μs K u x α`. -/
theorem forwardRTESolution_eq_rteIntegralRHS {n : ℕ} {A a b d ε : ℝ}
    (hn : 1 ≤ n) (hb : 0 ≤ b) (hε : 0 < ε) (hεa : ε ≤ a)
    {μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμa_cd : ContDiff ℝ (2 : ℕ∞) μa) (hμs_cd : ContDiff ℝ (2 : ℕ∞) μs)
    (hμa0 : ∀ z ∉ rtePrism n A a b, μa z = 0) (hμs0 : ∀ z ∉ rtePrism n A a b, μs z = 0)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)))
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    (hu : IsForwardRTESolution n b d ε μa μs K u)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ rteSlab n b)
    {α : ℝ} (hα : α ∈ Set.Icc (-d) d) :
    u x α = rteIntegralRHS n d ε μa μs K u x α := by
  have ha_cd : ContDiff ℝ (2 : ℕ∞) (rteAttenuation μa μs) := hμa_cd.add hμs_cd
  have ha0 : ∀ z ∉ rtePrism n A a b, rteAttenuation μa μs z = 0 :=
    fun z hz ↦ rteAttenuation_eq_zero_of_notMem hμa0 hμs0 hz
  by_cases hsrc : x = rteSourcePoint n α
  · subst hsrc; simp [rteIntegralRHS_def, hu.2.2.1 α hα]
  let L := ‖x - rteSourcePoint n α‖
  let ν := rteRayDir n x α
  have hL_pos : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hsrc)
  have hν_norm : ‖ν‖ = 1 := norm_rteRayDir_eq_one hsrc
  let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun s ↦ rteSourcePoint n α + s • ν
  have hγ_end : γ L = x := by
    simp [γ, L, ν, rteRayDir_def, smul_smul, mul_inv_cancel₀ hL_pos.ne']
  have hγ_ray : ∀ s : ℝ, γ s = rteRayPoint n x α (s / L) := fun s ↦ by
    simp [γ, rteRayPoint_def, ν, rteRayDir_def, L, smul_smul, div_eq_mul_inv]
  have hγ_mem : ∀ s ∈ Set.Icc 0 L, γ s ∈ rteSlab n b := fun s hs ↦ by
    rw [mem_rteSlab, hγ_ray s, rteRayPoint_last hn x α (s / L)]
    have hsL : s / L ∈ Set.Icc 0 1 := ⟨div_nonneg hs.1 hL_pos.le, (div_le_one hL_pos).mpr hs.2⟩
    have hx_mem := mem_rteSlab.mp hx
    constructor <;> nlinarith [hsL.1, hsL.2, hx_mem.1, hx_mem.2, hb]
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  let aCoeff := rteAttenuation μa μs
  let c := rteIntegratingFactor aCoeff
  let G : ℝ → ℝ := fun s ↦ c (γ s) α * u (γ s) α
  have hc_cont : Continuous (fun s ↦ c (γ s) α) :=
    (Real.continuous_exp.comp (continuous_rteOpticalDepth ha_cd.continuous α)).comp hγ_cont
  have hG_cont : ContinuousOn G (Set.Icc 0 L) :=
    hc_cont.continuousOn.mul (hu.1.comp (hγ_cont.continuousOn.prodMk continuousOn_const)
      fun s hs ↦ ⟨hγ_mem s hs, hα⟩)
  let scat : ℝ → ℝ := fun s ↦ μs (γ s) * ∫ β in (-d)..d, K (γ s) α β * u (γ s) β
  let R : ℝ → ℝ := fun s ↦ c (γ s) α * scat s + rteSourceMollifier n ε (γ s - rteSourcePoint n α)
  have hG_deriv : ∀ s ∈ Set.Ioo 0 L, HasDerivAt G (R s) s := fun s hs ↦ by
    have hs_mem : γ s ∈ rteSlab n b := hγ_mem s ⟨hs.1.le, hs.2.le⟩
    have hs_ne : γ s ≠ rteSourcePoint n α := fun heq ↦ by
      have hnorm : ‖γ s - rteSourcePoint n α‖ = s := by
        rw [show γ s - rteSourcePoint n α = s • ν by simp [γ], norm_smul, hν_norm, mul_one,
          Real.norm_eq_abs, abs_of_pos hs.1]
      rw [heq, sub_self, norm_zero] at hnorm; exact hs.1.ne hnorm
    have hγ_deriv : HasDerivAt γ ν s :=
      (((hasDerivAt_id s).smul_const ν).congr_deriv (one_smul _ _)).const_add (rteSourcePoint n α)
    have hu_deriv := (hasDerivWithinAt_ray_slice hu.2.1 hα hs_mem hs_ne
      hγ_deriv.hasDerivWithinAt hγ_mem).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hc_cd := (contDiffOn_rteIntegratingFactor ha_cd (γ s, α) hs_ne).contDiffAt
      ((isOpen_rayDiffSet n).mem_nhds hs_ne)
    have hc_diff : DifferentiableAt ℝ (fun z ↦ c z α) (γ s) :=
      (hc_cd.differentiableAt (by simp)).comp (f := fun z ↦ (z, α)) (γ s)
        (differentiableAt_id.prodMk (differentiableAt_const α))
    have hray_dir_γ : rteRayDir n (γ s) α = ν := by
      rw [rteRayDir_def, show γ s - rteSourcePoint n α = s • ν by simp [γ], norm_smul, hν_norm,
        mul_one, Real.norm_eq_abs, abs_of_pos hs.1, smul_smul, inv_mul_cancel₀ hs.1.ne', one_smul]
    have hc_deriv : HasDerivAt (fun τ ↦ c (γ τ) α) (aCoeff (γ s) * c (γ s) α) s := by
      have hc1 := hc_diff.hasFDerivAt.comp_hasDerivAt s hγ_deriv
      have hc_val : (fderiv ℝ (fun z ↦ c z α) (γ s)) ν = aCoeff (γ s) * c (γ s) α := by
        simpa only [← hray_dir_γ] using directionalDeriv_rteIntegratingFactor ha_cd hs_ne
      simpa only [Function.comp_def, hc_val] using hc1
    have hrte := hu.2.2.2 (γ s) hs_mem α hα hs_ne
    have hmoll := rteIntegratingFactor_mul_mollifier hn hε hεa ha0 (mem_rteSlab.mp hs_mem).1 α
    have hderiv_eq : (aCoeff (γ s) * c (γ s) α) * u (γ s) α +
        c (γ s) α * fderivWithin ℝ (fun z ↦ u z α) (rteSlab n b) (γ s) ν = R s := by
      dsimp only [R, scat]; rw [← hray_dir_γ]
      calc (aCoeff (γ s) * c (γ s) α) * u (γ s) α +
            c (γ s) α * fderivWithin ℝ (fun z ↦ u z α) (rteSlab n b) (γ s) (rteRayDir n (γ s) α)
          = c (γ s) α * (fderivWithin ℝ (fun z ↦ u z α) (rteSlab n b) (γ s) (rteRayDir n (γ s) α) +
              aCoeff (γ s) * u (γ s) α) := by ring
        _ = c (γ s) α * ((μs (γ s) * ∫ β in (-d)..d, K (γ s) α β * u (γ s) β) +
              rteSourceMollifier n ε (γ s - rteSourcePoint n α)) := by rw [hrte]
        _ = c (γ s) α * (μs (γ s) * ∫ β in (-d)..d, K (γ s) α β * u (γ s) β) +
              rteSourceMollifier n ε (γ s - rteSourcePoint n α) := by rw [mul_add, hmoll]
    exact hderiv_eq ▸ hc_deriv.mul hu_deriv
  have hscat_cont := continuousOn_ray_scattering hμs_cd.continuous hμs0 hK_cont hu.1 hα
    hγ_cont hγ_mem
  have hmoll_cont : Continuous (fun s ↦ rteSourceMollifier n ε (γ s - rteSourcePoint n α)) :=
    (contDiff_rteSourceMollifier hε).continuous.comp (hγ_cont.sub continuous_const)
  have hR_int : IntervalIntegrable R volume 0 L :=
    ((hc_cont.continuousOn.mul hscat_cont).add hmoll_cont.continuousOn).intervalIntegrable_of_Icc
      hL_pos.le
  have hleft : Tendsto G (𝓝[Set.Ioi 0] 0) (𝓝 (G 0)) :=
    (hG_cont 0 ⟨le_rfl, hL_pos.le⟩).mono_left <| nhdsWithin_le_of_mem <| by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hL_pos)] with
        τ h0 hL using ⟨h0.le, hL.le⟩
  have hright : Tendsto G (𝓝[Set.Iio L] L) (𝓝 (G L)) :=
    (hG_cont L ⟨hL_pos.le, le_rfl⟩).mono_left <| nhdsWithin_le_of_mem <| by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hL_pos), self_mem_nhdsWithin] with
        τ h0 hL using ⟨h0.le, hL.le⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hL_pos hG_deriv hR_int
    hleft hright
  have hsplit := intervalIntegral.integral_add (μ := volume)
    ((hc_cont.continuousOn.mul hscat_cont).intervalIntegrable_of_Icc hL_pos.le)
    (hmoll_cont.continuousOn.intervalIntegrable_of_Icc hL_pos.le)
  have hres1 := ray_integral_rescale x α hsrc
    fun z ↦ c z α * μs z * ∫ β in (-d)..d, K z α β * u z β
  have hres2 := ray_integral_rescale x α hsrc
    fun z ↦ rteSourceMollifier n ε (z - rteSourcePoint n α)
  simp only [rteRayPoint_def, add_sub_cancel_left] at hres2
  rw [show G 0 = 0 by simp [G, γ, hu.2.2.1 α hα],
    show G L = c x α * u x α by simp [G, hγ_end], sub_zero] at hftc
  have hR_eq : R = fun s ↦ c (γ s) α * scat s +
      rteSourceMollifier n ε (γ s - rteSourcePoint n α) := rfl
  have hres2' : (∫ s in (0 : ℝ)..L, rteSourceMollifier n ε (γ s - rteSourcePoint n α)) =
      rteBallisticRadiance n ε x α := by
    rw [rteBallisticRadiance_def]
    simpa only [γ, add_sub_cancel_left] using hres2
  rw [rteIntegralRHS_def,
    show u x α = (c x α)⁻¹ * (c x α * u x α) by
      rw [← mul_assoc, inv_mul_cancel₀ (rteIntegratingFactor_pos aCoeff x α).ne', one_mul],
    ← hftc, hR_eq]
  change (c x α)⁻¹ * (∫ s in (0 : ℝ)..L,
      ((fun s ↦ c (γ s) α) * scat) s + rteSourceMollifier n ε (γ s - rteSourcePoint n α)) = _
  rw [hsplit, hres2']
  have hres1' : (∫ s in (0 : ℝ)..L, ((fun s ↦ c (γ s) α) * scat) s) =
      L * ∫ t in (0 : ℝ)..1, c (rteRayPoint n x α t) α * μs (rteRayPoint n x α t) *
        ∫ β in (-d)..d, K (rteRayPoint n x α t) α β * u (rteRayPoint n x α t) β := by
    simpa only [scat, γ, ν, Pi.mul_apply, mul_assoc] using hres1
  rw [hres1']

/-- Converse of `forwardRTESolution_eq_rteIntegralRHS`: if $u$ is continuous on
$\overline{D^{n+1}} \times [-d, d]$, $C^1$ away from $\{\mathbf{x} = \mathbf{x}_\alpha\}$, and
satisfies the integral equation `(2.25)`, then $u$ solves the forward RTE `(2.7)` and `(2.14)`. -/
theorem isForwardRTESolution_of_eq_rteIntegralRHS {n : ℕ} {A a b d ε : ℝ}
    (hn : 1 ≤ n) (hb : 0 ≤ b) (hε : 0 < ε) (hεa : ε ≤ a)
    {μa μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμa_cd : ContDiff ℝ (2 : ℕ∞) μa) (hμs_cd : ContDiff ℝ (2 : ℕ∞) μs)
    (hμa0 : ∀ z ∉ rtePrism n A a b, μa z = 0) (hμs0 : ∀ z ∉ rtePrism n A a b, μs z = 0)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)))
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ u q.1 q.2)
      (rteSlab n b ×ˢ Set.Icc (-d) d))
    (hu_cd : ContDiffOn ℝ (1 : ℕ∞) (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ u q.1 q.2)
      {q ∈ rteSlab n b ×ˢ Set.Icc (-d) d | q.1 ≠ rteSourcePoint n q.2})
    (hu_eq : ∀ x ∈ rteSlab n b, ∀ α ∈ Set.Icc (-d) d,
      u x α = rteIntegralRHS n d ε μa μs K u x α) :
    IsForwardRTESolution n b d ε μa μs K u := by
  refine ⟨hu_cont, hu_cd, fun α hα ↦ ?_, fun x hx α hα hne ↦ ?_⟩
  · have hmem : rteSourcePoint n α ∈ rteSlab n b := by
      rw [mem_rteSlab, rteSourcePoint_last_eq_zero hn α]; exact ⟨le_rfl, hb⟩
    simpa [rteIntegralRHS_def] using hu_eq (rteSourcePoint n α) hmem α hα
  · have ha_cd : ContDiff ℝ (2 : ℕ∞) (rteAttenuation μa μs) := hμa_cd.add hμs_cd
    have ha0 : ∀ z ∉ rtePrism n A a b, rteAttenuation μa μs z = 0 :=
      fun z hz ↦ rteAttenuation_eq_zero_of_notMem hμa0 hμs0 hz
    let L := ‖x - rteSourcePoint n α‖
    let ν := rteRayDir n x α
    let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun s ↦ rteSourcePoint n α + s • ν
    have hL_pos : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hν_norm : ‖ν‖ = 1 := norm_rteRayDir_eq_one hne
    have hγ_end : γ L = x := by
      simp [γ, L, ν, rteRayDir_def, smul_smul, mul_inv_cancel₀ hL_pos.ne']
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hγ_mem : ∀ s ∈ Set.Icc 0 L, γ s ∈ rteSlab n b := fun s hs ↦ by
      rw [mem_rteSlab, show γ s = rteRayPoint n x α (s / L) by
          simp [γ, rteRayPoint_def, ν, rteRayDir_def, L, smul_smul, div_eq_mul_inv],
        rteRayPoint_last hn x α (s / L)]
      have hsL : s / L ∈ Set.Icc 0 1 := ⟨div_nonneg hs.1 hL_pos.le, (div_le_one hL_pos).mpr hs.2⟩
      have hx_mem := mem_rteSlab.mp hx
      constructor <;> nlinarith [hsL.1, hsL.2, hx_mem.1, hx_mem.2, hb]
    let aCoeff := rteAttenuation μa μs
    let c := rteIntegratingFactor aCoeff
    let scat : ℝ → ℝ := fun s ↦ μs (γ s) * ∫ β in (-d)..d, K (γ s) α β * u (γ s) β
    have hscat_cont := continuousOn_ray_scattering hμs_cd.continuous hμs0 hK_cont hu_cont hα
      hγ_cont hγ_mem
    have hc_cont : Continuous (fun s ↦ c (γ s) α) :=
      (Real.continuous_exp.comp (continuous_rteOpticalDepth ha_cd.continuous α)).comp hγ_cont
    let R : ℝ → ℝ := fun s ↦ c (γ s) α * scat s + rteSourceMollifier n ε (γ s - rteSourcePoint n α)
    have hR_cont : ContinuousOn R (Set.Icc 0 L) :=
      (hc_cont.continuousOn.mul hscat_cont).add
        ((contDiff_rteSourceMollifier hε).continuous.comp
          (hγ_cont.sub continuous_const)).continuousOn
    have hcu_eq : ∀ s ∈ Set.Icc 0 L, c (γ s) α * u (γ s) α = ∫ τ in (0 : ℝ)..s, R τ := fun s hs ↦ by
      rw [hu_eq (γ s) (hγ_mem s hs) α hα, rteIntegralRHS_def,
        mul_inv_cancel_left₀ (rteIntegratingFactor_pos aCoeff (γ s) α).ne']
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simp [γ, rteBallisticRadiance_self]
      have hs_ne : γ s ≠ rteSourcePoint n α := fun heq ↦ by
        have hsub : γ s - rteSourcePoint n α = s • ν := by simp [γ]
        have hzero : γ s - rteSourcePoint n α = 0 := sub_eq_zero.mpr heq
        have := congrArg norm (hsub.symm.trans hzero)
        simp [norm_smul, hν_norm, hs_pos.ne'] at this
      have hdir : rteRayDir n (γ s) α = ν := by
        rw [rteRayDir_def, show γ s - rteSourcePoint n α = s • ν by simp [γ], norm_smul, hν_norm,
          mul_one, Real.norm_eq_abs, abs_of_pos hs_pos, smul_smul, inv_mul_cancel₀ hs_pos.ne',
          one_smul]
      have hns : ‖γ s - rteSourcePoint n α‖ = s := by
        rw [show γ s - rteSourcePoint n α = s • ν by simp [γ], norm_smul, hν_norm, mul_one,
          Real.norm_eq_abs, abs_of_pos hs_pos]
      have h1 := ray_integral_rescale (γ s) α hs_ne
        fun z ↦ c z α * μs z * ∫ β in (-d)..d, K z α β * u z β
      have h2 := ray_integral_rescale (γ s) α hs_ne
        fun z ↦ rteSourceMollifier n ε (z - rteSourcePoint n α)
      simp only [hdir, hns, rteRayPoint_def, add_sub_cancel_left] at h1 h2
      have hI1 : IntervalIntegrable (fun τ ↦ c (γ τ) α * scat τ) volume 0 s :=
        ((hc_cont.continuousOn.mul hscat_cont).mono
          (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs_pos.le
      have hI2 : IntervalIntegrable
          (fun τ ↦ rteSourceMollifier n ε (γ τ - rteSourcePoint n α)) volume 0 s :=
        ((contDiff_rteSourceMollifier hε).continuous.comp
          (hγ_cont.sub continuous_const)).intervalIntegrable 0 s
      have h1' : s * ∫ t in (0 : ℝ)..1,
          c (rteRayPoint n (γ s) α t) α * μs (rteRayPoint n (γ s) α t) *
            ∫ β in (-d)..d, K (rteRayPoint n (γ s) α t) α β * u (rteRayPoint n (γ s) α t) β =
          ∫ τ in (0 : ℝ)..s, c (γ τ) α * scat τ := by
        have h1s : s * ∫ t in (0 : ℝ)..1,
            c (rteSourcePoint n α + t • (γ s - rteSourcePoint n α)) α *
              μs (rteSourcePoint n α + t • (γ s - rteSourcePoint n α)) *
              ∫ β in (-d)..d, K (rteSourcePoint n α + t • (γ s - rteSourcePoint n α)) α β *
                u (rteSourcePoint n α + t • (γ s - rteSourcePoint n α)) β =
            ∫ τ in (0 : ℝ)..s, c (γ τ) α * scat τ := by
          simpa only [scat, γ, mul_assoc] using h1.symm
        simpa only [rteRayPoint_def] using h1s
      have h2' : rteBallisticRadiance n ε (γ s) α =
          ∫ τ in (0 : ℝ)..s, rteSourceMollifier n ε (γ τ - rteSourcePoint n α) := by
        rw [rteBallisticRadiance_def, hns]; simpa [γ] using h2.symm
      rw [hns, h1', h2', ← intervalIntegral.integral_add hI1 hI2]
    have hftc : HasDerivWithinAt (fun s ↦ ∫ τ in (0 : ℝ)..s, R τ) (R L) (Set.Icc 0 L) L := by
      have hle : 𝓝[Set.Iic L] L ≤ 𝓝[Set.Icc 0 L] L := nhdsWithin_le_of_mem <|
        inter_mem (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hL_pos)) self_mem_nhdsWithin
      rcases hR_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc L with ⟨s, hs, hms⟩
      exact (intervalIntegral.integral_hasDerivWithinAt_right
        (hR_cont.intervalIntegrable_of_Icc hL_pos.le) ⟨s, hle hs, hms⟩
        ((hR_cont L ⟨hL_pos.le, le_rfl⟩).mono_left hle)).mono Set.Icc_subset_Iic_self
    have hcu_dwithin := hftc.congr hcu_eq (hcu_eq L ⟨hL_pos.le, le_rfl⟩)
    have hγ_deriv : HasDerivAt γ ν L :=
      (((hasDerivAt_id L).smul_const ν).congr_deriv (one_smul _ _)).const_add (rteSourcePoint n α)
    have hu_dwithin : HasDerivWithinAt (fun s ↦ u (γ s) α)
        (fderivWithin ℝ (fun z ↦ u z α) (rteSlab n b) x ν) (Set.Icc 0 L) L := by
      simpa only [hγ_end] using hasDerivWithinAt_ray_slice hu_cd hα
        (hγ_end.symm ▸ hx) (hγ_end.symm ▸ hne) hγ_deriv.hasDerivWithinAt hγ_mem
    have hc_cd := (contDiffOn_rteIntegratingFactor ha_cd (x, α) hne).contDiffAt
      ((isOpen_rayDiffSet n).mem_nhds hne)
    have hc_diff : DifferentiableAt ℝ (fun z ↦ c z α) (γ L) := by
      rw [hγ_end]
      exact (hc_cd.differentiableAt (by simp)).comp (f := fun z ↦ (z, α)) x
        (differentiableAt_id.prodMk (differentiableAt_const α))
    have hc_deriv : HasDerivWithinAt (fun s ↦ c (γ s) α) (aCoeff x * c x α) (Set.Icc 0 L) L := by
      have hc1 := hc_diff.hasFDerivAt.comp_hasDerivAt L hγ_deriv
      rw [hγ_end, Function.comp_def, directionalDeriv_rteIntegratingFactor ha_cd hne] at hc1
      exact hc1.hasDerivWithinAt
    have hprod := (hc_deriv.mul hu_dwithin).congr (fun _ _ ↦ rfl) rfl
    rw [hγ_end] at hprod
    have heq_deriv : (aCoeff x * c x α) * u x α +
        c x α * fderivWithin ℝ (fun z ↦ u z α) (rteSlab n b) x ν = R L := by
      simpa using congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1)
        ((uniqueDiffOn_Icc hL_pos L ⟨hL_pos.le, le_rfl⟩).eq hprod hcu_dwithin)
    have hmoll := rteIntegratingFactor_mul_mollifier hn hε hεa ha0 (mem_rteSlab.mp hx).1 α
    exact mul_left_cancel₀ (rteIntegratingFactor_pos aCoeff x α).ne' <| by
      calc c x α * (fderivWithin ℝ (fun z ↦ u z α) (rteSlab n b) x ν + aCoeff x * u x α)
          = (aCoeff x * c x α) * u x α +
              c x α * fderivWithin ℝ (fun z ↦ u z α) (rteSlab n b) x ν := by ring
        _ = R L := heq_deriv
        _ = c x α * (μs x * ∫ β in (-d)..d, K x α β * u x β) +
              rteSourceMollifier n ε (x - rteSourcePoint n α) := by simp [R, scat, hγ_end]
        _ = c x α * (μs x * ∫ β in (-d)..d, K x α β * u x β) +
              c x α * rteSourceMollifier n ε (x - rteSourcePoint n α) := by rw [hmoll]
        _ = c x α * ((μs x * ∫ β in (-d)..d, K x α β * u x β) +
              rteSourceMollifier n ε (x - rteSourcePoint n α)) := by ring

end Papers.arxiv_2206_11675
