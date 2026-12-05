module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai Ivan, "Dynamics analysis of the
   fractional-order Lagrange system", arXiv:2211.11459, https://arxiv.org/abs/2211.11459.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.CaputoContinuation
public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
public import Papers.arxiv_2211_11459.Defs

import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.Compact

/-!
# Existence, Uniqueness, Volterra Equivalence, and Equilibrium Classification

Formalizes the analytical foundations of the fractional-order Lagrange system from Sections 2, 3,
and 4 of Mihai Ivan, *Dynamics analysis of the fractional-order Lagrange system*, `arXiv:2211.11459`
(2022):

- Coordinatewise Caputo fractional differential equation formulation `(2.1)` / `(2.2)` / `(4.5)`,
  canonical Caputo and Volterra solution predicates `ODE.IsCaputoSolutionOn` and
  `ODE.IsVolterraCaputoSolutionOn`, and the order-$1$ recovery limit
  $\lim_{q \to 1^-} D_0^q x(t) = x'(t)$.
- Exact equivalences between the Caputo initial value problem `(4.1)` / `(4.5)` and the Volterra
  fractional integral equation `(4.2)` / `(4.7)` on $[0, \tau]$ and $[0, \infty)$ without extraneous
  $C^1$ regularity hypotheses at $t = 0$.
- Algebraic bilinear splitting, sharp quadratic Lipschitz estimates, and `LocallyLipschitzOn univ`
  for `lagrangeField`, `controlledLagrangeField c₁ c₂`, and
  `shiftedControlledLagrangeField c₁ c₂ xe`.
- **Proposition 2.1**: local existence and uniqueness of both Volterra and genuine Caputo IVP
  solutions (`ODE.IsCaputoSolutionOn`) on $[0, \tau]$ for the uncontrolled, controlled, and
  shifted-controlled fractional-order Lagrange systems.
- **Proposition 2.2** and Section 3 equilibrium analysis: complete classification of the
  uncontrolled equilibrium states of `(2.1)` as $E_1 \cup E_2 \cup E_3$, together with explicit
  evaluations showing that nonzero points on $E_1, E_2, E_3$ fail to be equilibria of `(3.3)`.

## Main declarations

- `Papers.arxiv_2211_11459.IsCaputoLagrangeSol`,
  `Papers.arxiv_2211_11459.IsVolterraLagrangeSol`,
  `Papers.arxiv_2211_11459.isCaputoLagrangeSol_iff_isVolterraLagrangeSol`: $C^1$ Caputo–Volterra
  equivalence on $[0, \tau]$.
- `Papers.arxiv_2211_11459.isCaputoSolutionOn_Icc_iff_volterra_shifted`,
  `Papers.arxiv_2211_11459.isCaputoSolutionOn_Icc_iff_volterra_controlled`,
  `Papers.arxiv_2211_11459.isCaputoSolutionOn_Ici_iff_volterra_shifted`,
  `Papers.arxiv_2211_11459.isCaputoSolutionOn_Ici_iff_volterra_controlled`: canonical
  Caputo–Volterra equivalences on $[0, \tau]$ and $[0, \infty)$ without $C^1$ assumptions at
  $t = 0$.
- `Papers.arxiv_2211_11459.tendsto_caputoDeriv_nhdsLT_one_lagrange`: order-$1$ recovery
  $\lim_{q \to 1^-} D_0^q x(t) = x'(t)$ for $C^1$ curves at $t > 0$.
- `Papers.arxiv_2211_11459.lagrangeField_sub_decomp`,
  `Papers.arxiv_2211_11459.norm_lagrangeField_sub_le`,
  `Papers.arxiv_2211_11459.norm_controlledLagrangeField_sub_le`,
  `Papers.arxiv_2211_11459.norm_shiftedControlledLagrangeField_sub_le`,
  `Papers.arxiv_2211_11459.locallyLipschitzOn_shiftedControlledLagrangeField`,
  `Papers.arxiv_2211_11459.locallyLipschitzOn_controlledLagrangeField`,
  `Papers.arxiv_2211_11459.locallyLipschitzOn_lagrangeField`: bilinear splitting, sharp quadratic
  Lipschitz bounds, and local Lipschitz continuity on $\mathbb{R}^3$.
- `Papers.arxiv_2211_11459.existsUnique_controlled_lagrange_volterra`,
  `Papers.arxiv_2211_11459.existsUnique_lagrange_volterra`,
  `Papers.arxiv_2211_11459.existsUnique_shifted_controlled_lagrange_caputo`,
  `Papers.arxiv_2211_11459.existsUnique_controlled_lagrange_caputo`,
  `Papers.arxiv_2211_11459.existsUnique_lagrange_caputo`: Proposition 2.1 (local existence and
  uniqueness of Volterra and Caputo IVP solutions on $[0, \tau]$).
- `Papers.arxiv_2211_11459.lagrangeField_eq_zero_iff`: Proposition 2.2 ($f(x) = 0 \iff
  x \in E_1 \cup E_2 \cup E_3$).
- `Papers.arxiv_2211_11459.controlledLagrangeField_eqPt0`,
  `Papers.arxiv_2211_11459.controlledLagrangeField_eqPt1`,
  `Papers.arxiv_2211_11459.controlledLagrangeField_eqPt2`,
  `Papers.arxiv_2211_11459.controlledLagrangeField_eqPt3`,
  `Papers.arxiv_2211_11459.controlledLagrangeField_eqPt1_ne_zero`,
  `Papers.arxiv_2211_11459.controlledLagrangeField_eqPt2_ne_zero`,
  `Papers.arxiv_2211_11459.controlledLagrangeField_eqPt3_ne_zero`: equilibrium evaluation and
  non-vanishing along $E_1, E_2, E_3$ for `(3.3)`.

## Source correspondence

* `MI-stability_fractional-order-Lagrange_system-2022.tex`:
  - Section 2 (`q = 1` limit, Equations `(2.1)`–`(2.2)`): `tendsto_caputoDeriv_nhdsLT_one_lagrange`,
    `IsCaputoLagrangeSol`, `IsVolterraLagrangeSol`.
  - Section 3 (Equation `(3.3)` equilibria): `controlledLagrangeField_eqPt0`,
    `controlledLagrangeField_eqPt1`, `controlledLagrangeField_eqPt2`,
    `controlledLagrangeField_eqPt3`, `controlledLagrangeField_eqPt1_ne_zero`,
    `controlledLagrangeField_eqPt2_ne_zero`, `controlledLagrangeField_eqPt3_ne_zero`.
  - Section 4 (Equations `(4.1)`–`(4.3)`, `(4.5)`–`(4.7)`):
    `isCaputoLagrangeSol_iff_isVolterraLagrangeSol`,
    `isCaputoSolutionOn_Icc_iff_volterra_shifted`,
    `isCaputoSolutionOn_Icc_iff_volterra_controlled`,
    `isCaputoSolutionOn_Ici_iff_volterra_shifted`,
    `isCaputoSolutionOn_Ici_iff_volterra_controlled`.
  - Proposition 2.1: `lagrangeField_sub_decomp`, `norm_lagrangeField_sub_le`,
    `norm_controlledLagrangeField_sub_le`, `norm_shiftedControlledLagrangeField_sub_le`,
    `locallyLipschitzOn_shiftedControlledLagrangeField`,
    `locallyLipschitzOn_controlledLagrangeField`, `locallyLipschitzOn_lagrangeField`,
    `existsUnique_controlled_lagrange_volterra`, `existsUnique_lagrange_volterra`,
    `existsUnique_shifted_controlled_lagrange_caputo`,
    `existsUnique_controlled_lagrange_caputo`, `existsUnique_lagrange_caputo`.
  - Proposition 2.2: `lagrangeField_eq_zero_iff`.

## Formalization notes

See `Papers/arxiv_2211_11459/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for documentation of source discrepancies and refuted claims, including intermediate inequality
`(b)` in Proposition 2.1 (`erratum_prop2_1_intermediate_bound_counterexample`) and the
non-invariance of $E_1, E_2, E_3$ under `(3.3)` (`controlledLagrangeField_eqPt1_ne_zero`,
`controlledLagrangeField_eqPt2_ne_zero`, `controlledLagrangeField_eqPt3_ne_zero`).
-/

public section

namespace Papers.arxiv_2211_11459

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff NNReal

/-! ### Caputo IVP, Order-1 Limit, and Volterra Equivalence -/

/-- A trajectory $x : \mathbb{R} \to \mathbb{R}^3$ solves the Caputo fractional-order Lagrange
initial value problem `(2.1)` / `(2.2)` / `(4.5)` on $[0, \tau]$ with order $q$ and controls
$(c_1, c_2)$ if $x(0) = x_0$ and $D_0^q x(t) = F_{c_1, c_2}(x(t))$ for all $t \in (0, \tau)$. -/
@[expose] def IsCaputoLagrangeSol (c₁ c₂ q τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  x 0 = x₀ ∧ ∀ t ∈ Ioo (0 : ℝ) τ, caputoDeriv q 0 x t = controlledLagrangeField c₁ c₂ (x t)

/-- A trajectory $x : \mathbb{R} \to \mathbb{R}^3$ solves the Volterra fractional integral
equation `(4.2)` / `(4.7)` associated to `(4.5)` on $[0, \tau]$ if
$x(t) = x_0 + I_{0^+}^q (F_{c_1, c_2} \circ x)(t)$ for all $t \in [0, \tau]$. -/
@[expose] def IsVolterraLagrangeSol (c₁ c₂ q τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) τ,
    x t = x₀ + riemannLiouvilleIntegral q 0 (fun s ↦ controlledLagrangeField c₁ c₂ (x s)) t

/-- Continuity of `lagrangeField` on $\mathbb{R}^3$. -/
theorem continuous_lagrangeField : Continuous lagrangeField := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  have h2 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  have heq : lagrangeField = fun x ↦
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x 1 * x 2, x 0 * x 2, x 0 * x 1] := rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact h1.mul h2
  · exact h0.mul h2
  · exact h0.mul h1

/-- Continuity of `controlledLagrangeField c₁ c₂` on $\mathbb{R}^3$. -/
theorem continuous_controlledLagrangeField (c₁ c₂ : ℝ) :
    Continuous (controlledLagrangeField c₁ c₂) := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  have h2 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  have heq : controlledLagrangeField c₁ c₂ = fun x ↦
      (EuclideanSpace.equiv (Fin 3) ℝ).symm
        ![x 1 * x 2 + c₁ * x 0, x 0 * x 2 + c₂ * x 1, x 0 * x 1 + c₂ * x 2] := rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (h1.mul h2).add (continuous_const.mul h0)
  · exact (h0.mul h2).add (continuous_const.mul h1)
  · exact (h0.mul h1).add (continuous_const.mul h2)

/-- Order-$1$ recovery (Section 2): for a $C^1$ trajectory $x : \mathbb{R} \to \mathbb{R}^3$ and
$t > 0$, the Caputo fractional derivative $D_0^q x(t)$ converges to the classical derivative
$x'(t)$ as $q \to 1^-$. -/
theorem tendsto_caputoDeriv_nhdsLT_one_lagrange {t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : ContDiff ℝ 1 x) (ht : 0 < t) :
    Tendsto (fun q ↦ caputoDeriv q 0 x t) (𝓝[<] 1) (𝓝 (deriv x t)) :=
  tendsto_caputoDeriv_nhdsLT_one ht (hx.continuous_deriv (by norm_num)).continuousOn

/-- Equivalence between the Caputo initial value problem `(4.1)` / `(4.5)` and the Volterra
fractional integral equation `(4.2)` / `(4.7)` for $C^1$ curves on $[0, \tau]$ with $q \in (0, 1)$
and $\tau > 0$. -/
theorem isCaputoLagrangeSol_iff_isVolterraLagrangeSol {c₁ c₂ q τ : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hτ : 0 < τ) (x₀ : EuclideanSpace ℝ (Fin 3))
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : ContDiffOn ℝ 1 x (Icc 0 τ)) :
    IsCaputoLagrangeSol c₁ c₂ q τ x₀ x ↔ IsVolterraLagrangeSol c₁ c₂ q τ x₀ x := by
  constructor
  · rintro ⟨hx0, hcap⟩ t ht
    have hftc := riemannLiouvilleIntegral_caputoDeriv hq0 hq1 hx ht
    have hcongr : riemannLiouvilleIntegral q 0 (caputoDeriv q 0 x) t =
        riemannLiouvilleIntegral q 0 (fun s ↦ controlledLagrangeField c₁ c₂ (x s)) t :=
      riemannLiouvilleIntegral_congr fun s hs ↦ hcap s ⟨hs.1, hs.2.trans_le ht.2⟩
    rw [hcongr, hx0] at hftc
    exact eq_add_of_sub_eq' hftc.symm
  · intro hvolt
    have hx0 : x 0 = x₀ := by
      have h0 := hvolt 0 ⟨le_rfl, hτ.le⟩
      simpa using h0
    refine ⟨hx0, fun t ht ↦ ?_⟩
    set g : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ controlledLagrangeField c₁ c₂ (x s)
    have hg_cont : ContinuousOn g (Icc 0 τ) :=
      (continuous_controlledLagrangeField c₁ c₂).comp_continuousOn hx.continuousOn
    have hrl_eq : riemannLiouvilleDeriv q 0 x t =
        riemannLiouvilleDeriv q 0 (fun u ↦ x₀ + riemannLiouvilleIntegral q 0 g u) t := by
      rw [riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def]
      have hev : riemannLiouvilleIntegral (1 - q) 0 x =ᶠ[𝓝 t]
          riemannLiouvilleIntegral (1 - q) 0 (fun u ↦ x₀ + riemannLiouvilleIntegral q 0 g u) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
        exact riemannLiouvilleIntegral_congr fun s hs ↦
          hvolt s ⟨hs.1.le, hs.2.le.trans hu.2.le⟩
      exact hev.deriv_eq
    have hconst_c1 : ContDiffOn ℝ 1 (fun _ : ℝ ↦ x₀) (Icc 0 τ) := contDiffOn_const
    have hrl_const : riemannLiouvilleDeriv q 0 (fun _ : ℝ ↦ x₀) t =
        ((t - 0) ^ (-q) / Real.Gamma (1 - q)) • x₀ := by
      rw [riemannLiouvilleDeriv_eq_caputoDeriv_add hq1 hconst_c1 ht,
        caputoDeriv_const, zero_add]
    have hrl_rhs : riemannLiouvilleDeriv q 0 (fun u ↦ x₀ + riemannLiouvilleIntegral q 0 g u) t =
        g t + ((t - 0) ^ (-q) / Real.Gamma (1 - q)) • x₀ := by
      rw [riemannLiouvilleDeriv_def]
      have hev : riemannLiouvilleIntegral (1 - q) 0
          (fun u ↦ x₀ + riemannLiouvilleIntegral q 0 g u) =ᶠ[𝓝 t]
          fun u ↦ riemannLiouvilleIntegral (1 - q) 0 (fun _ ↦ x₀) u +
            riemannLiouvilleIntegral (1 - q) 0 (riemannLiouvilleIntegral q 0 g) u := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
        have hi1 : RiemannLiouvilleIntegrable (1 - q) 0 (fun _ : ℝ ↦ x₀) u :=
          ContinuousOn.riemannLiouvilleIntegrable (by linarith) continuousOn_const
        have hi2 : RiemannLiouvilleIntegrable (1 - q) 0 (riemannLiouvilleIntegral q 0 g) u :=
          ContinuousOn.riemannLiouvilleIntegrable (by linarith)
            ((continuousOn_riemannLiouvilleIntegral hq0 hτ.le hg_cont).mono
              (Icc_subset_Icc_right hu.2.le))
        exact riemannLiouvilleIntegral_add hi1 hi2
      have hd1 : HasDerivAt (riemannLiouvilleIntegral (1 - q) 0 (fun _ : ℝ ↦ x₀))
          (riemannLiouvilleDeriv q 0 (fun _ : ℝ ↦ x₀) t) t := by
        have hd_const : HasDerivAt (fun u : ℝ ↦ ((u - 0) ^ (1 - q) / Real.Gamma (2 - q)) • x₀)
            (((t - 0) ^ (-q) / Real.Gamma (1 - q)) • x₀) t := by
          have ht0 : 0 < t - 0 := sub_pos.mpr ht.1
          have h1q : (1 : ℝ) - q ≠ 0 := by linarith
          have hG : 0 < Real.Gamma (1 - q) := Real.Gamma_pos_of_pos (by linarith)
          have hpow : HasDerivAt (fun u : ℝ ↦ (u - 0) ^ (1 - q)) (1 * (t - 0) ^ (-q) * (1 - q)) t :=
            (((hasDerivAt_id' t).sub_const 0).rpow_const (p := 1 - q) (Or.inl ht0.ne')).congr_deriv
              (by rw [show 1 - q - 1 = -q by ring]; ring)
          have hdiv : HasDerivAt (fun u : ℝ ↦ (u - 0) ^ (1 - q) / Real.Gamma (2 - q))
              ((t - 0) ^ (-q) / Real.Gamma (1 - q)) t := by
            refine (hpow.div_const (Real.Gamma (2 - q))).congr_deriv ?_
            rw [show (2 : ℝ) - q = (1 - q) + 1 by ring, Real.Gamma_add_one h1q]
            field_simp [h1q, hG.ne']
          exact hdiv.smul_const x₀
        rw [hrl_const]
        refine hd_const.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
        rw [riemannLiouvilleIntegral_const (by linarith) hu.1.le x₀,
          show (1 : ℝ) - q + 1 = 2 - q by ring]
      have hd2 : HasDerivAt
          (riemannLiouvilleIntegral (1 - q) 0 (riemannLiouvilleIntegral q 0 g)) (g t) t := by
        have habel := riemannLiouvilleDeriv_riemannLiouvilleIntegral hq0 hq1 hg_cont ht
        rw [riemannLiouvilleDeriv_def] at habel
        have hev2 : riemannLiouvilleIntegral (1 - q) 0 (riemannLiouvilleIntegral q 0 g) =ᶠ[𝓝 t]
            fun u ↦ ∫ s in Ioo 0 u, g s := by
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
          rw [riemannLiouvilleIntegral_riemannLiouvilleIntegral (by linarith) hq0 hg_cont
            (Ioo_subset_Icc_self hu), sub_add_cancel, riemannLiouvilleIntegral_one]
        have hd_int : HasDerivAt (fun u ↦ ∫ s in Ioo 0 u, g s) (g t) t := by
          let clamp : ℝ → ℝ := fun u ↦ max 0 (min τ u)
          have hmem : ∀ u, clamp u ∈ Icc 0 τ := fun u ↦
            ⟨le_max_left _ _, max_le hτ.le (min_le_left _ _)⟩
          let gext : ℝ → EuclideanSpace ℝ (Fin 3) := fun u ↦ g (clamp u)
          have hgext_cont : Continuous gext :=
            hg_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem
          have hgext_eq : EqOn gext g (Icc 0 τ) := fun u hu ↦ by
            simp [gext, clamp, min_eq_right hu.2, max_eq_right hu.1]
          have hd_ext : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, gext s) (gext t) t :=
            intervalIntegral.integral_hasDerivAt_right (hgext_cont.intervalIntegrable 0 t)
              hgext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hgext_cont.continuousAt
          rw [hgext_eq (Ioo_subset_Icc_self ht)] at hd_ext
          refine hd_ext.congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
          rw [intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo]
          exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
            (hgext_eq ⟨hs.1.le, hs.2.le.trans hu.2.le⟩).symm
        exact hd_int.congr_of_eventuallyEq hev2
      rw [add_comm, ← hrl_const]
      exact ((hd1.add hd2).congr_of_eventuallyEq hev).deriv
    have hrl_lhs := riemannLiouvilleDeriv_eq_caputoDeriv_add hq1 hx ht
    rw [hx0] at hrl_lhs
    rw [hrl_lhs, hrl_rhs] at hrl_eq
    exact add_right_cancel hrl_eq

/-! ### Bilinear Splitting and Lipschitz Estimates (Proposition 2.1) -/

/-- Algebraic bilinear splitting used in Proposition 2.1:
$f(x) - f(y) = ((x^1 - y^1) A x + y^1 A (x - y)) + ((x^3 - y^3) B x + y^3 B (x - y))$. -/
theorem lagrangeField_sub_decomp (x y : EuclideanSpace ℝ (Fin 3)) :
    lagrangeField x - lagrangeField y =
      ((x 0 - y 0) • Matrix.toEuclideanLin lagrangeMatA x +
        (y 0) • Matrix.toEuclideanLin lagrangeMatA (x - y)) +
      ((x 2 - y 2) • Matrix.toEuclideanLin lagrangeMatB x +
        (y 2) • Matrix.toEuclideanLin lagrangeMatB (x - y)) := by
  rw [lagrangeField_eq_matrix_form x, lagrangeField_eq_matrix_form y]
  apply euclidean3_ext
  · simp [lagrangeMatA_def, lagrangeMatB_def, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    ring
  · simp [lagrangeMatA_def, lagrangeMatB_def, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    ring
  · simp [lagrangeMatA_def, lagrangeMatB_def, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    ring

/-- Sharp quadratic Lipschitz bound for the uncontrolled Lagrange vector field:
$\|f(x) - f(y)\| \le (\|x\| + \|y\|) \|x - y\|$ for all $x, y \in \mathbb{R}^3$. -/
theorem norm_lagrangeField_sub_le (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖lagrangeField x - lagrangeField y‖ ≤ (‖x‖ + ‖y‖) * ‖x - y‖ := by
  let u : EuclideanSpace ℝ (Fin 3) :=
    vec3 (x 1 * (x 2 - y 2)) (x 0 * (x 2 - y 2)) (x 0 * (x 1 - y 1))
  let v : EuclideanSpace ℝ (Fin 3) :=
    vec3 (y 2 * (x 1 - y 1)) (y 2 * (x 0 - y 0)) (y 1 * (x 0 - y 0))
  have hsplit : lagrangeField x - lagrangeField y = u + v := by
    apply euclidean3_ext
    · simp [u, v]; ring
    · simp [u, v]; ring
    · simp [u, v]; ring
  have hu_sq : ‖u‖ ^ 2 ≤ (‖x‖ * ‖x - y‖) ^ 2 := by
    rw [mul_pow, norm_sq_euclidean3 u, norm_sq_euclidean3 x, norm_sq_euclidean3 (x - y)]
    simp only [u, vec3_zero, vec3_one, vec3_two, WithLp.ofLp_sub, Pi.sub_apply]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
      sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]
  have hv_sq : ‖v‖ ^ 2 ≤ (‖y‖ * ‖x - y‖) ^ 2 := by
    rw [mul_pow, norm_sq_euclidean3 v, norm_sq_euclidean3 y, norm_sq_euclidean3 (x - y)]
    simp only [v, vec3_zero, vec3_one, vec3_two, WithLp.ofLp_sub, Pi.sub_apply]
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2),
      sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]
  have hu : ‖u‖ ≤ ‖x‖ * ‖x - y‖ :=
    le_of_sq_le_sq hu_sq (by positivity)
  have hv : ‖v‖ ≤ ‖y‖ * ‖x - y‖ :=
    le_of_sq_le_sq hv_sq (by positivity)
  calc ‖lagrangeField x - lagrangeField y‖
      = ‖u + v‖ := by rw [hsplit]
    _ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
    _ ≤ ‖x‖ * ‖x - y‖ + ‖y‖ * ‖x - y‖ := add_le_add hu hv
    _ = (‖x‖ + ‖y‖) * ‖x - y‖ := by ring

/-- Compiling counterexample for intermediate step `(b)` in the proof of Proposition 2.1
(`MI-stability_fractional-order-Lagrange_system-2022.tex`, line 135): with $x = (0, 3, 0)^T$ and
$y = (1, 3, 0)^T$, the first bilinear term $g = x^1 A x - y^1 A y = (0, 0, -3)^T$ has norm
$\|g\| = 3 > 2 = (1 + |y^1|) \|x - y\|$ because the factor $\|x\|$ was omitted in `(b)`. -/
theorem erratum_prop2_1_intermediate_bound_counterexample :
    ∃ x y : EuclideanSpace ℝ (Fin 3),
      (1 + |y 0|) * ‖x - y‖ <
        ‖(x 0) • Matrix.toEuclideanLin lagrangeMatA x -
          (y 0) • Matrix.toEuclideanLin lagrangeMatA y‖ := by
  refine ⟨vec3 0 3 0, vec3 1 3 0, ?_⟩
  have hdiff_norm : ‖vec3 0 3 0 - vec3 1 3 0‖ = 1 := by
    have hsq : ‖vec3 0 3 0 - vec3 1 3 0‖ ^ 2 = 1 ^ 2 := by
      rw [norm_sq_euclidean3]
      simp
    exact sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp hsq
  have hg_eq : (vec3 0 3 0 0) • Matrix.toEuclideanLin lagrangeMatA (vec3 0 3 0) -
      (vec3 1 3 0 0) • Matrix.toEuclideanLin lagrangeMatA (vec3 1 3 0) = vec3 0 0 (-3) := by
    apply euclidean3_ext
    · simp [lagrangeMatA_def, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    · simp [lagrangeMatA_def, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    · simp [lagrangeMatA_def, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  have hg_norm : ‖vec3 0 0 (-3)‖ = 3 := by
    have hsq : ‖vec3 0 0 (-3)‖ ^ 2 = 3 ^ 2 := by
      rw [norm_sq_euclidean3]
      simp
    exact sq_eq_sq₀ (norm_nonneg _) (by norm_num) |>.mp hsq
  rw [hg_eq, hg_norm, hdiff_norm]
  simp
  norm_num

/-- Quadratic Lipschitz bound for the feedback-controlled Lagrange vector field:
$\|F_{c_1, c_2}(x) - F_{c_1, c_2}(y)\| \le (\|x\| + \|y\| + \max(|c_1|, |c_2|)) \|x - y\|$. -/
theorem norm_controlledLagrangeField_sub_le (c₁ c₂ : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖controlledLagrangeField c₁ c₂ x - controlledLagrangeField c₁ c₂ y‖ ≤
      (‖x‖ + ‖y‖ + max |c₁| |c₂|) * ‖x - y‖ := by
  let w : EuclideanSpace ℝ (Fin 3) :=
    vec3 (c₁ * (x 0 - y 0)) (c₂ * (x 1 - y 1)) (c₂ * (x 2 - y 2))
  have hsplit : controlledLagrangeField c₁ c₂ x - controlledLagrangeField c₁ c₂ y =
      (lagrangeField x - lagrangeField y) + w := by
    apply euclidean3_ext
    · simp [w]; ring
    · simp [w]; ring
    · simp [w]; ring
  have hw_sq : ‖w‖ ^ 2 ≤ (max |c₁| |c₂| * ‖x - y‖) ^ 2 := by
    rw [mul_pow, norm_sq_euclidean3 w, norm_sq_euclidean3 (x - y)]
    simp only [w, vec3_zero, vec3_one, vec3_two, WithLp.ofLp_sub, Pi.sub_apply]
    have hc1 : c₁ ^ 2 ≤ (max |c₁| |c₂|) ^ 2 := by
      have h1 : |c₁| ≤ max |c₁| |c₂| := le_max_left _ _
      nlinarith [abs_nonneg c₁, sq_abs c₁]
    have hc2 : c₂ ^ 2 ≤ (max |c₁| |c₂|) ^ 2 := by
      have h2 : |c₂| ≤ max |c₁| |c₂| := le_max_right _ _
      nlinarith [abs_nonneg c₂, sq_abs c₂]
    calc (c₁ * (x 0 - y 0)) ^ 2 + (c₂ * (x 1 - y 1)) ^ 2 + (c₂ * (x 2 - y 2)) ^ 2
        = c₁ ^ 2 * (x 0 - y 0) ^ 2 + c₂ ^ 2 * (x 1 - y 1) ^ 2 + c₂ ^ 2 * (x 2 - y 2) ^ 2 := by
          ring
      _ ≤ (max |c₁| |c₂|) ^ 2 * (x 0 - y 0) ^ 2 + (max |c₁| |c₂|) ^ 2 * (x 1 - y 1) ^ 2 +
            (max |c₁| |c₂|) ^ 2 * (x 2 - y 2) ^ 2 := by
          gcongr
      _ = (max |c₁| |c₂|) ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2) := by
          ring
  have hw : ‖w‖ ≤ max |c₁| |c₂| * ‖x - y‖ :=
    le_of_sq_le_sq hw_sq (by positivity)
  calc ‖controlledLagrangeField c₁ c₂ x - controlledLagrangeField c₁ c₂ y‖
      = ‖(lagrangeField x - lagrangeField y) + w‖ := by rw [hsplit]
    _ ≤ ‖lagrangeField x - lagrangeField y‖ + ‖w‖ := norm_add_le _ _
    _ ≤ (‖x‖ + ‖y‖) * ‖x - y‖ + max |c₁| |c₂| * ‖x - y‖ :=
        add_le_add (norm_lagrangeField_sub_le x y) hw
    _ = (‖x‖ + ‖y‖ + max |c₁| |c₂|) * ‖x - y‖ := by ring

/-- Quadratic Lipschitz bound for the shifted feedback-controlled Lagrange vector field:
$\|F^{\mathrm{shift}}_{c_1, c_2, x_e}(x) - F^{\mathrm{shift}}_{c_1, c_2, x_e}(y)\| \le
(\|x\| + \|y\| + \max(|c_1|, |c_2|)) \|x - y\|$. -/
theorem norm_shiftedControlledLagrangeField_sub_le (c₁ c₂ : ℝ)
    (xe x y : EuclideanSpace ℝ (Fin 3)) :
    ‖shiftedControlledLagrangeField c₁ c₂ xe x - shiftedControlledLagrangeField c₁ c₂ xe y‖ ≤
      (‖x‖ + ‖y‖ + max |c₁| |c₂|) * ‖x - y‖ := by
  have heq : shiftedControlledLagrangeField c₁ c₂ xe x - shiftedControlledLagrangeField c₁ c₂ xe y =
      controlledLagrangeField c₁ c₂ x - controlledLagrangeField c₁ c₂ y := by
    apply euclidean3_ext <;> simp <;> ring
  rw [heq]
  exact norm_controlledLagrangeField_sub_le c₁ c₂ x y

private lemma lipschitzOnWith_closedBall_shiftedControlledLagrangeField (c₁ c₂ : ℝ)
    (xe z : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) :
    LipschitzOnWith (Real.toNNReal (2 * (‖z‖ + r) + max |c₁| |c₂|))
      (shiftedControlledLagrangeField c₁ c₂ xe) (Metric.closedBall z r) := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro u hu v hv
  have hu_norm : ‖u‖ ≤ ‖z‖ + r := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    have htri : ‖u‖ ≤ ‖z‖ + ‖u - z‖ := norm_le_insert' u z
    linarith
  have hv_norm : ‖v‖ ≤ ‖z‖ + r := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hv
    have htri : ‖v‖ ≤ ‖z‖ + ‖v - z‖ := norm_le_insert' v z
    linarith
  have hnonneg : 0 ≤ 2 * (‖z‖ + r) + max |c₁| |c₂| := by positivity
  rw [Real.coe_toNNReal _ hnonneg]
  calc ‖shiftedControlledLagrangeField c₁ c₂ xe u - shiftedControlledLagrangeField c₁ c₂ xe v‖
      ≤ (‖u‖ + ‖v‖ + max |c₁| |c₂|) * ‖u - v‖ :=
        norm_shiftedControlledLagrangeField_sub_le c₁ c₂ xe u v
    _ ≤ (2 * (‖z‖ + r) + max |c₁| |c₂|) * ‖u - v‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- Local Lipschitz continuity of `shiftedControlledLagrangeField c₁ c₂ xe` on $\mathbb{R}^3$. -/
theorem locallyLipschitzOn_shiftedControlledLagrangeField (c₁ c₂ : ℝ)
    (xe : EuclideanSpace ℝ (Fin 3)) :
    LocallyLipschitzOn univ (shiftedControlledLagrangeField c₁ c₂ xe) := by
  intro z _
  refine ⟨Real.toNNReal (2 * (‖z‖ + 1) + max |c₁| |c₂|), Metric.closedBall z 1, ?_, ?_⟩
  · rw [nhdsWithin_univ]
    exact Metric.closedBall_mem_nhds z zero_lt_one
  · exact lipschitzOnWith_closedBall_shiftedControlledLagrangeField c₁ c₂ xe z zero_le_one

/-- Local Lipschitz continuity of `controlledLagrangeField c₁ c₂` on $\mathbb{R}^3$. -/
theorem locallyLipschitzOn_controlledLagrangeField (c₁ c₂ : ℝ) :
    LocallyLipschitzOn univ (controlledLagrangeField c₁ c₂) := by
  simpa only [shiftedControlledLagrangeField_eqPt0] using
    locallyLipschitzOn_shiftedControlledLagrangeField c₁ c₂ eqPt0

/-- Local Lipschitz continuity of `lagrangeField` on $\mathbb{R}^3$. -/
theorem locallyLipschitzOn_lagrangeField :
    LocallyLipschitzOn univ lagrangeField := by
  simpa only [controlledLagrangeField_zero_gains] using
    locallyLipschitzOn_controlledLagrangeField 0 0

/-! ### Canonical Caputo–Volterra Equivalences (`ODE.IsCaputoSolutionOn`) -/

/-- Equivalence between canonical Caputo solutions (`ODE.IsCaputoSolutionOn`) and Volterra
solutions (`ODE.IsVolterraCaputoSolutionOn`) on $[0, \tau]$ ($0 < q < 1$, $0 \le \tau$) for the
shifted feedback-controlled Lagrange system without any extraneous $C^1$ regularity assumption. -/
theorem isCaputoSolutionOn_Icc_iff_volterra_shifted {c₁ c₂ q τ : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hτ : 0 ≤ τ) (xe x₀ : EuclideanSpace ℝ (Fin 3))
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} :
    ODE.IsCaputoSolutionOn q 0 (Icc 0 τ) univ (shiftedControlledLagrangeField c₁ c₂ xe) x₀ x ↔
      ODE.IsVolterraCaputoSolutionOn q 0 (Icc 0 τ) univ
        (shiftedControlledLagrangeField c₁ c₂ xe) x₀ x :=
  ODE.isCaputoSolutionOn_Icc_iff_isVolterraCaputoSolutionOn hq0 hq1 hτ
    (locallyLipschitzOn_shiftedControlledLagrangeField c₁ c₂ xe)

/-- Equivalence between canonical Caputo solutions and Volterra solutions on $[0, \tau]$
($0 < q < 1$, $0 \le \tau$) for the feedback-controlled Lagrange system `(3.3)`. -/
theorem isCaputoSolutionOn_Icc_iff_volterra_controlled {c₁ c₂ q τ : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hτ : 0 ≤ τ) (x₀ : EuclideanSpace ℝ (Fin 3))
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} :
    ODE.IsCaputoSolutionOn q 0 (Icc 0 τ) univ (controlledLagrangeField c₁ c₂) x₀ x ↔
      ODE.IsVolterraCaputoSolutionOn q 0 (Icc 0 τ) univ (controlledLagrangeField c₁ c₂) x₀ x :=
  ODE.isCaputoSolutionOn_Icc_iff_isVolterraCaputoSolutionOn hq0 hq1 hτ
    (locallyLipschitzOn_controlledLagrangeField c₁ c₂)

/-- Equivalence between global canonical Caputo solutions and Volterra solutions on $[0, \infty)$
($0 < q < 1$) for the shifted feedback-controlled Lagrange system. -/
theorem isCaputoSolutionOn_Ici_iff_volterra_shifted {c₁ c₂ q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (xe x₀ : EuclideanSpace ℝ (Fin 3))
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} :
    ODE.IsCaputoSolutionOn q 0 (Ici 0) univ (shiftedControlledLagrangeField c₁ c₂ xe) x₀ x ↔
      ODE.IsVolterraCaputoSolutionOn q 0 (Ici 0) univ
        (shiftedControlledLagrangeField c₁ c₂ xe) x₀ x :=
  ODE.isCaputoSolutionOn_Ici_iff_isVolterraCaputoSolutionOn hq0 hq1
    (locallyLipschitzOn_shiftedControlledLagrangeField c₁ c₂ xe)

/-- Equivalence between global canonical Caputo solutions and Volterra solutions on $[0, \infty)$
($0 < q < 1$) for the feedback-controlled Lagrange system `(3.3)`. -/
theorem isCaputoSolutionOn_Ici_iff_volterra_controlled {c₁ c₂ q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (x₀ : EuclideanSpace ℝ (Fin 3))
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} :
    ODE.IsCaputoSolutionOn q 0 (Ici 0) univ (controlledLagrangeField c₁ c₂) x₀ x ↔
      ODE.IsVolterraCaputoSolutionOn q 0 (Ici 0) univ (controlledLagrangeField c₁ c₂) x₀ x :=
  ODE.isCaputoSolutionOn_Ici_iff_isVolterraCaputoSolutionOn hq0 hq1
    (locallyLipschitzOn_controlledLagrangeField c₁ c₂)

/-! ### Local Existence and Uniqueness via Banach Fixed Point (Proposition 2.1) -/

private noncomputable def extendIcc {τ : ℝ} (hτ : 0 ≤ τ)
    (u : C(Icc (0 : ℝ) τ, EuclideanSpace ℝ (Fin 3))) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  u ⟨max 0 (min τ t), ⟨le_max_left _ _, max_le hτ (min_le_left _ _)⟩⟩

private lemma extendIcc_apply {τ : ℝ} (hτ : 0 ≤ τ)
    (u : C(Icc (0 : ℝ) τ, EuclideanSpace ℝ (Fin 3))) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) :
    extendIcc hτ u t = u ⟨t, ht⟩ := by
  simp [extendIcc, min_eq_right ht.2, max_eq_right ht.1]

private lemma continuous_extendIcc {τ : ℝ} (hτ : 0 ≤ τ)
    (u : C(Icc (0 : ℝ) τ, EuclideanSpace ℝ (Fin 3))) : Continuous (extendIcc hτ u) := by
  refine u.continuous.comp (Continuous.subtype_mk ?_ _)
  exact continuous_const.max (continuous_const.min continuous_id)

private noncomputable def lagrangeVolterraMap (c₁ c₂ q τ : ℝ) (hq : 0 < q) (hτ : 0 ≤ τ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (u : C(Icc (0 : ℝ) τ, EuclideanSpace ℝ (Fin 3))) :
    C(Icc (0 : ℝ) τ, EuclideanSpace ℝ (Fin 3)) where
  toFun t :=
    x₀ + riemannLiouvilleIntegral q 0
      (fun s ↦ controlledLagrangeField c₁ c₂ (extendIcc hτ u s)) t.1
  continuous_toFun := by
    have hcont : ContinuousOn
        (fun s ↦ controlledLagrangeField c₁ c₂ (extendIcc hτ u s)) (Icc 0 τ) :=
      ((continuous_controlledLagrangeField c₁ c₂).comp (continuous_extendIcc hτ u)).continuousOn
    exact continuous_const.add
      (continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_riemannLiouvilleIntegral hq hτ hcont))

/-- **Proposition 2.1 (controlled form)**: for any $c_1, c_2 \in \mathbb{R}$, $q \in (0, 1)$, and
initial value $x_0 \in \mathbb{R}^3$, there exists $\tau > 0$ such that the fractional-order
Lagrange Volterra initial value problem `(4.5)` / `(4.7)` admits a unique continuous solution on
$[0, \tau]$. -/
theorem existsUnique_controlled_lagrange_volterra (c₁ c₂ q : ℝ) (hq0 : 0 < q)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ τ > 0,
      (∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
        ContinuousOn x (Icc 0 τ) ∧ IsVolterraLagrangeSol c₁ c₂ q τ x₀ x) ∧
      (∀ x y : ℝ → EuclideanSpace ℝ (Fin 3),
        ContinuousOn x (Icc 0 τ) → IsVolterraLagrangeSol c₁ c₂ q τ x₀ x →
        ContinuousOn y (Icc 0 τ) → IsVolterraLagrangeSol c₁ c₂ q τ x₀ y →
        ∀ t ∈ Icc (0 : ℝ) τ, x t = y t) := by
  let R : ℝ := ‖x₀‖ + 1
  let L : ℝ := 2 * R + max |c₁| |c₂| + 1
  let M : ℝ := L * 1 + ‖controlledLagrangeField c₁ c₂ x₀‖ + 1
  have hR : 0 < R := by positivity
  have hL : 0 < L := by positivity
  have hM : 0 < M := by positivity
  have hG1 : 0 < Real.Gamma (q + 1) := Real.Gamma_pos_of_pos (by linarith)
  let c : ℝ := min (Real.Gamma (q + 1) / M) (Real.Gamma (q + 1) / (2 * L))
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  let τ : ℝ := c ^ (1 / q)
  have hτ : 0 < τ := Real.rpow_pos_of_pos hc _
  have hτq : τ ^ q = c := by
    dsimp only [τ]
    rw [one_div, Real.rpow_inv_rpow hc.le hq0.ne']
  have hM_bound : M * τ ^ q / Real.Gamma (q + 1) ≤ 1 := by
    rw [hτq]
    have hc1 : c ≤ Real.Gamma (q + 1) / M := min_le_left _ _
    rw [div_le_one hG1]
    exact (le_div_iff₀' hM).mp hc1
  have hL_bound : L * τ ^ q / Real.Gamma (q + 1) ≤ 1 / 2 := by
    rw [hτq]
    have hc2 : c ≤ Real.Gamma (q + 1) / (2 * L) := min_le_right _ _
    rw [div_le_div_iff₀ hG1 two_pos]
    have h2 : 2 * L * c ≤ Real.Gamma (q + 1) := (le_div_iff₀' (by positivity)).mp hc2
    linarith
  let I := Icc (0 : ℝ) τ
  let S : Set (C(I, EuclideanSpace ℝ (Fin 3))) :=
    {u | ∀ t : I, dist (u t) x₀ ≤ 1}
  have hS_closed : IsClosed S := by
    have heq : S = ⋂ t : I, (fun u : C(I, EuclideanSpace ℝ (Fin 3)) ↦ u t) ⁻¹'
        Metric.closedBall x₀ 1 := by
      ext u; simp [S, Metric.mem_closedBall]
    rw [heq]
    exact isClosed_iInter fun t ↦ Metric.isClosed_closedBall.preimage (continuous_eval_const t)
  have : CompleteSpace S := hS_closed.completeSpace_coe
  have hmaps : MapsTo (lagrangeVolterraMap c₁ c₂ q τ hq0 hτ.le x₀) S S := by
    intro u hu t
    rw [lagrangeVolterraMap, ContinuousMap.coe_mk, dist_self_add_left]
    refine (norm_riemannLiouvilleIntegral_le hq0 t.2.1 (M := M) fun s hs ↦ ?_).trans ?_
    · have hsI : s ∈ I := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
      rw [extendIcc_apply hτ.le u hsI]
      have hdist : ‖u ⟨s, hsI⟩ - x₀‖ ≤ 1 := by
        simpa [dist_eq_norm] using hu ⟨s, hsI⟩
      have hnorm_u : ‖u ⟨s, hsI⟩‖ ≤ R := by
        have htri : ‖u ⟨s, hsI⟩‖ ≤ ‖x₀‖ + ‖u ⟨s, hsI⟩ - x₀‖ := norm_le_insert' _ _
        linarith
      have hlip := norm_controlledLagrangeField_sub_le c₁ c₂ (u ⟨s, hsI⟩) x₀
      have htri2 : ‖controlledLagrangeField c₁ c₂ (u ⟨s, hsI⟩)‖ ≤
          ‖controlledLagrangeField c₁ c₂ x₀‖ +
            ‖controlledLagrangeField c₁ c₂ (u ⟨s, hsI⟩) - controlledLagrangeField c₁ c₂ x₀‖ :=
        norm_le_insert' _ _
      have hcoeff : ‖u ⟨s, hsI⟩‖ + ‖x₀‖ + max |c₁| |c₂| ≤ L := by dsimp [L, R]; linarith
      have hprod : (‖u ⟨s, hsI⟩‖ + ‖x₀‖ + max |c₁| |c₂|) * ‖u ⟨s, hsI⟩ - x₀‖ ≤ L * 1 :=
        mul_le_mul hcoeff hdist (norm_nonneg _) (by positivity)
      dsimp [M]; linarith
    · rw [sub_zero]
      have hpow : t.1 ^ q ≤ τ ^ q := Real.rpow_le_rpow t.2.1 t.2.2 hq0.le
      calc M * t.1 ^ q / Real.Gamma (q + 1)
          ≤ M * τ ^ q / Real.Gamma (q + 1) := by gcongr
        _ ≤ 1 := hM_bound
  let T : S → S := hmaps.restrict _ _ _
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, fun u v ↦ ?_⟩
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Subtype.dist_eq, dist_eq_norm, ContinuousMap.norm_le _ (by positivity)]
    intro t
    have hdiff : (T u).1 t - (T v).1 t =
        riemannLiouvilleIntegral q 0
          (fun s ↦ controlledLagrangeField c₁ c₂ (extendIcc hτ.le u.1 s) -
            controlledLagrangeField c₁ c₂ (extendIcc hτ.le v.1 s)) t.1 := by
      have hi1 : RiemannLiouvilleIntegrable q 0
          (fun s ↦ controlledLagrangeField c₁ c₂ (extendIcc hτ.le u.1 s)) t.1 :=
        ContinuousOn.riemannLiouvilleIntegrable hq0
          ((continuous_controlledLagrangeField c₁ c₂).comp
            (continuous_extendIcc hτ.le u.1)).continuousOn
      have hi2 : RiemannLiouvilleIntegrable q 0
          (fun s ↦ controlledLagrangeField c₁ c₂ (extendIcc hτ.le v.1 s)) t.1 :=
        ContinuousOn.riemannLiouvilleIntegrable hq0
          ((continuous_controlledLagrangeField c₁ c₂).comp
            (continuous_extendIcc hτ.le v.1)).continuousOn
      simp only [T, MapsTo.val_restrict_apply, lagrangeVolterraMap, ContinuousMap.coe_mk,
        add_sub_add_left_eq_sub]
      exact (riemannLiouvilleIntegral_sub hi1 hi2).symm
    rw [ContinuousMap.sub_apply, hdiff]
    refine (norm_riemannLiouvilleIntegral_le hq0 t.2.1
      (M := L * ‖u.1 - v.1‖) fun s hs ↦ ?_).trans ?_
    · have hsI : s ∈ I := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
      rw [extendIcc_apply hτ.le u.1 hsI, extendIcc_apply hτ.le v.1 hsI]
      have hdu : ‖u.1 ⟨s, hsI⟩‖ ≤ R := by
        have h1 : ‖u.1 ⟨s, hsI⟩ - x₀‖ ≤ 1 := by simpa [dist_eq_norm] using u.2 ⟨s, hsI⟩
        have htri : ‖u.1 ⟨s, hsI⟩‖ ≤ ‖x₀‖ + ‖u.1 ⟨s, hsI⟩ - x₀‖ := norm_le_insert' _ _
        linarith
      have hdv : ‖v.1 ⟨s, hsI⟩‖ ≤ R := by
        have h1 : ‖v.1 ⟨s, hsI⟩ - x₀‖ ≤ 1 := by simpa [dist_eq_norm] using v.2 ⟨s, hsI⟩
        have htri : ‖v.1 ⟨s, hsI⟩‖ ≤ ‖x₀‖ + ‖v.1 ⟨s, hsI⟩ - x₀‖ := norm_le_insert' _ _
        linarith
      have hlip := norm_controlledLagrangeField_sub_le c₁ c₂ (u.1 ⟨s, hsI⟩) (v.1 ⟨s, hsI⟩)
      have hcoeff : ‖u.1 ⟨s, hsI⟩‖ + ‖v.1 ⟨s, hsI⟩‖ + max |c₁| |c₂| ≤ L := by dsimp [L, R]; linarith
      have hnorm_pt : ‖u.1 ⟨s, hsI⟩ - v.1 ⟨s, hsI⟩‖ ≤ ‖u.1 - v.1‖ :=
        ContinuousMap.norm_coe_le_norm (u.1 - v.1) ⟨s, hsI⟩
      calc ‖controlledLagrangeField c₁ c₂ (u.1 ⟨s, hsI⟩) -
              controlledLagrangeField c₁ c₂ (v.1 ⟨s, hsI⟩)‖
          ≤ (‖u.1 ⟨s, hsI⟩‖ + ‖v.1 ⟨s, hsI⟩‖ + max |c₁| |c₂|) *
              ‖u.1 ⟨s, hsI⟩ - v.1 ⟨s, hsI⟩‖ := hlip
        _ ≤ L * ‖u.1 - v.1‖ :=
            mul_le_mul hcoeff hnorm_pt (norm_nonneg _) (by positivity)
    · rw [sub_zero]
      have hpow : t.1 ^ q ≤ τ ^ q := Real.rpow_le_rpow t.2.1 t.2.2 hq0.le
      calc (L * ‖u.1 - v.1‖) * t.1 ^ q / Real.Gamma (q + 1)
          = (L * t.1 ^ q / Real.Gamma (q + 1)) * ‖u.1 - v.1‖ := by ring
        _ ≤ (L * τ ^ q / Real.Gamma (q + 1)) * ‖u.1 - v.1‖ := by gcongr
        _ ≤ (1 / 2) * ‖u.1 - v.1‖ := by gcongr
        _ = ((1 / 2 : ℝ≥0) : ℝ) * dist u v := by simp [Subtype.dist_eq, dist_eq_norm]
  let u₀ : S := ⟨ContinuousMap.const I x₀, fun _ ↦ by simp⟩
  obtain ⟨ustar, hfix, -, -⟩ := hcontr.exists_fixedPoint u₀ (edist_ne_top _ _)
  refine ⟨τ, hτ,
    ⟨extendIcc hτ.le ustar.1, (continuous_extendIcc hτ.le ustar.1).continuousOn, ?_⟩, ?_⟩
  · intro t ht
    have hval := congrArg (fun w : S ↦ w.1 ⟨t, ht⟩) hfix
    simp only [T, MapsTo.val_restrict_apply, lagrangeVolterraMap, ContinuousMap.coe_mk] at hval
    rw [extendIcc_apply hτ.le ustar.1 ht, ← hval]
  · intro x y hx_cont hx_sol hy_cont hy_sol
    let A : Set ℝ := {t ∈ Icc (0 : ℝ) τ | ∀ s ∈ Icc (0 : ℝ) t, x s = y s}
    have h0_mem_A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hτ.le⟩, fun s hs ↦ by
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      rw [hs0, hx_sol 0 ⟨le_rfl, hτ.le⟩, hy_sol 0 ⟨le_rfl, hτ.le⟩]
      simp⟩
    have hA_ne : A.Nonempty := ⟨0, h0_mem_A⟩
    have hA_bdd : BddAbove A := ⟨τ, fun t ht ↦ ht.1.2⟩
    let tstar : ℝ := sSup A
    have htstar_mem : tstar ∈ Icc (0 : ℝ) τ :=
      ⟨le_csSup hA_bdd h0_mem_A, csSup_le hA_ne fun t ht ↦ ht.1.2⟩
    have htstar_eq : ∀ s ∈ Icc (0 : ℝ) tstar, x s = y s := by
      intro s hs
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · obtain ⟨t', ht'A, hst'⟩ := (lt_csSup_iff hA_bdd hA_ne).mp hlt
        exact ht'A.2 s ⟨hs.1, hst'.le⟩
      · rcases eq_or_lt_of_le htstar_mem.1 with h0 | hpos
        · rw [← h0, hx_sol 0 ⟨le_rfl, hτ.le⟩, hy_sol 0 ⟨le_rfl, hτ.le⟩]; simp
        · refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_))
          rw [zero_add]
          have hcw := Metric.continuousWithinAt_iff.mp
            ((hx_cont.sub hy_cont).continuousWithinAt htstar_mem) ε hε
          obtain ⟨δ, hδ_pos, hδ⟩ := hcw
          let s₀ : ℝ := max 0 (tstar - δ / 2)
          have hs₀_lt : s₀ < tstar := max_lt hpos (by linarith)
          have hs₀_mem : s₀ ∈ Icc (0 : ℝ) τ := ⟨le_max_left _ _, hs₀_lt.le.trans htstar_mem.2⟩
          have hs₀_dist : dist s₀ tstar < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs₀_lt), neg_sub]
            have hle : tstar - δ / 2 ≤ s₀ := le_max_right _ _
            linarith
          obtain ⟨t', ht'A, hst'⟩ := (lt_csSup_iff hA_bdd hA_ne).mp hs₀_lt
          have hxy_s₀ : x s₀ = y s₀ := ht'A.2 s₀ ⟨le_max_left _ _, hst'.le⟩
          have hbound := hδ hs₀_mem hs₀_dist
          simpa [dist_eq_norm, hxy_s₀, norm_sub_rev] using hbound.le
    by_contra hnot
    push Not at hnot
    obtain ⟨t₁, ht₁, hne₁⟩ := hnot
    have htstar_lt : tstar < τ := by
      by_contra hge
      have heq_τ : tstar = τ := le_antisymm htstar_mem.2 (not_lt.mp hge)
      exact hne₁ (htstar_eq t₁ ⟨ht₁.1, heq_τ ▸ ht₁.2⟩)
    obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
    obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
    let Lloc : ℝ := max Mx 0 + max My 0 + max |c₁| |c₂| + 1
    have hLloc : 0 < Lloc := by positivity
    let η : ℝ := min (τ - tstar) ((Real.Gamma (q + 1) / (2 * Lloc)) ^ (1 / q))
    have hη : 0 < η := lt_min (sub_pos.mpr htstar_lt)
      (Real.rpow_pos_of_pos (by positivity) _)
    have hη_le : η ≤ τ - tstar := min_le_left _ _
    have hηq : Lloc * η ^ q / Real.Gamma (q + 1) ≤ 1 / 2 := by
      have h1 : η ≤ (Real.Gamma (q + 1) / (2 * Lloc)) ^ (1 / q) := min_le_right _ _
      have h2 : η ^ q ≤ Real.Gamma (q + 1) / (2 * Lloc) := by
        calc η ^ q ≤ ((Real.Gamma (q + 1) / (2 * Lloc)) ^ (1 / q)) ^ q :=
              Real.rpow_le_rpow hη.le h1 hq0.le
          _ = Real.Gamma (q + 1) / (2 * Lloc) := by
              rw [one_div, Real.rpow_inv_rpow (by positivity) hq0.ne']
      rw [div_le_div_iff₀ hG1 two_pos]
      have h3 : 2 * Lloc * η ^ q ≤ Real.Gamma (q + 1) := (le_div_iff₀' (by positivity)).mp h2
      linarith
    let J := Icc tstar (tstar + η)
    have hJ_sub : J ⊆ Icc 0 τ := fun s hs ↦
      ⟨htstar_mem.1.trans hs.1, by linarith [hs.2]⟩
    let d : C(J, EuclideanSpace ℝ (Fin 3)) :=
      ⟨fun s ↦ x s.1 - y s.1,
        (hx_cont.sub hy_cont).comp_continuous continuous_subtype_val fun s ↦ hJ_sub s.2⟩
    have hd_norm : ‖d‖ ≤ (1 / 2) * ‖d‖ := by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro s
      have hsI : s.1 ∈ Icc 0 τ := hJ_sub s.2
      rw [ContinuousMap.coe_mk, hx_sol s.1 hsI, hy_sol s.1 hsI, add_sub_add_left_eq_sub]
      have hi1 : RiemannLiouvilleIntegrable q 0 (fun r ↦ controlledLagrangeField c₁ c₂ (x r)) s.1 :=
        ContinuousOn.riemannLiouvilleIntegrable hq0
          ((continuous_controlledLagrangeField c₁ c₂).comp_continuousOn
            (hx_cont.mono (Icc_subset_Icc_right hsI.2)))
      have hi2 : RiemannLiouvilleIntegrable q 0 (fun r ↦ controlledLagrangeField c₁ c₂ (y r)) s.1 :=
        ContinuousOn.riemannLiouvilleIntegrable hq0
          ((continuous_controlledLagrangeField c₁ c₂).comp_continuousOn
            (hy_cont.mono (Icc_subset_Icc_right hsI.2)))
      rw [← riemannLiouvilleIntegral_sub hi1 hi2]
      have hsub_eq : ((fun r ↦ controlledLagrangeField c₁ c₂ (x r)) -
          fun r ↦ controlledLagrangeField c₁ c₂ (y r)) =
          fun r ↦ controlledLagrangeField c₁ c₂ (x r) - controlledLagrangeField c₁ c₂ (y r) := rfl
      rw [hsub_eq]
      have htail : riemannLiouvilleIntegral q 0
          (fun r ↦ controlledLagrangeField c₁ c₂ (x r) - controlledLagrangeField c₁ c₂ (y r)) s.1 =
          riemannLiouvilleIntegral q tstar
            (fun r ↦ controlledLagrangeField c₁ c₂ (x r) - controlledLagrangeField c₁ c₂ (y r))
            s.1 := by
        rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
        have hsub_oo : Ioo tstar s.1 ⊆ Ioo 0 s.1 := Ioo_subset_Ioo_left htstar_mem.1
        have hind_eq : EqOn
            ((Ioo tstar s.1).indicator fun r ↦
              ((s.1 - r) ^ (q - 1) / Real.Gamma q) •
                (controlledLagrangeField c₁ c₂ (x r) - controlledLagrangeField c₁ c₂ (y r)))
            (fun r ↦
              ((s.1 - r) ^ (q - 1) / Real.Gamma q) •
                (controlledLagrangeField c₁ c₂ (x r) - controlledLagrangeField c₁ c₂ (y r)))
            (Ioo 0 s.1) := by
          intro r hr
          by_cases hrt : tstar < r
          · have hmem : r ∈ Ioo tstar s.1 := ⟨hrt, hr.2⟩
            simp [indicator_of_mem hmem]
          · have hr_le : r ≤ tstar := not_lt.mp hrt
            have hxy : x r = y r := htstar_eq r ⟨hr.1.le, hr_le⟩
            have hnot_mem : r ∉ Ioo tstar s.1 := fun h ↦ hrt h.1
            simp [indicator_of_notMem hnot_mem, hxy]
        rw [← setIntegral_congr_fun measurableSet_Ioo hind_eq,
          setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub_oo]
      rw [htail]
      refine (norm_riemannLiouvilleIntegral_le hq0 s.2.1 (M := Lloc * ‖d‖) fun r hr ↦ ?_).trans ?_
      · have hrJ : r ∈ J := ⟨hr.1.le, hr.2.le.trans s.2.2⟩
        have hrI : r ∈ Icc 0 τ := hJ_sub hrJ
        have hlip := norm_controlledLagrangeField_sub_le c₁ c₂ (x r) (y r)
        have hcoeff : ‖x r‖ + ‖y r‖ + max |c₁| |c₂| ≤ Lloc := by
          have hxr : ‖x r‖ ≤ max Mx 0 := (hMx r hrI).trans (le_max_left _ _)
          have hyr : ‖y r‖ ≤ max My 0 := (hMy r hrI).trans (le_max_left _ _)
          dsimp [Lloc]; linarith
        have hnd : ‖x r - y r‖ ≤ ‖d‖ := ContinuousMap.norm_coe_le_norm d ⟨r, hrJ⟩
        calc ‖controlledLagrangeField c₁ c₂ (x r) - controlledLagrangeField c₁ c₂ (y r)‖
            ≤ (‖x r‖ + ‖y r‖ + max |c₁| |c₂|) * ‖x r - y r‖ := hlip
          _ ≤ Lloc * ‖d‖ := mul_le_mul hcoeff hnd (norm_nonneg _) (by positivity)
      · have hsub_le : s.1 - tstar ≤ η := by linarith [s.2.2]
        have hpow : (s.1 - tstar) ^ q ≤ η ^ q :=
          Real.rpow_le_rpow (sub_nonneg.mpr s.2.1) hsub_le hq0.le
        calc (Lloc * ‖d‖) * (s.1 - tstar) ^ q / Real.Gamma (q + 1)
            = (Lloc * (s.1 - tstar) ^ q / Real.Gamma (q + 1)) * ‖d‖ := by ring
          _ ≤ (Lloc * η ^ q / Real.Gamma (q + 1)) * ‖d‖ := by gcongr
          _ ≤ (1 / 2) * ‖d‖ := by gcongr
    have hd0 : d = 0 := norm_le_zero_iff.mp (by linarith [norm_nonneg d])
    have hext_A : tstar + η ∈ A := by
      refine ⟨hJ_sub ⟨by linarith, le_rfl⟩, fun s hs ↦ ?_⟩
      rcases le_or_gt s tstar with hle | hgt
      · exact htstar_eq s ⟨hs.1, hle⟩
      · have hsJ : s ∈ J := ⟨hgt.le, hs.2⟩
        have hds := congrArg (fun w : C(J, EuclideanSpace ℝ (Fin 3)) ↦ w ⟨s, hsJ⟩) hd0
        exact sub_eq_zero.mp hds
    have hle_sup := le_csSup hA_bdd hext_A
    linarith

/-- **Proposition 2.1 (uncontrolled system `(2.1)` / `(2.2)`)**: for any $q > 0$ and initial state
$x_0 \in \mathbb{R}^3$, there exists $\tau > 0$ such that the fractional-order Lagrange initial
value problem has a unique continuous solution on $[0, \tau]$. -/
theorem existsUnique_lagrange_volterra (q : ℝ) (hq0 : 0 < q) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ τ > 0,
      (∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
        ContinuousOn x (Icc 0 τ) ∧ IsVolterraLagrangeSol 0 0 q τ x₀ x) ∧
      (∀ x y : ℝ → EuclideanSpace ℝ (Fin 3),
        ContinuousOn x (Icc 0 τ) → IsVolterraLagrangeSol 0 0 q τ x₀ x →
        ContinuousOn y (Icc 0 τ) → IsVolterraLagrangeSol 0 0 q τ x₀ y →
        ∀ t ∈ Icc (0 : ℝ) τ, x t = y t) :=
  existsUnique_controlled_lagrange_volterra 0 0 q hq0 x₀

/-- **Proposition 2.1 (Caputo IVP, shifted controlled form)**: for any $c_1, c_2 \in \mathbb{R}$,
$q \in (0, 1)$, and states $x_e, x_0 \in \mathbb{R}^3$, there exists $\tau > 0$ such that the
Caputo initial value problem $D_0^q x(t) = F^{\mathrm{shift}}_{c_1, c_2, x_e}(x(t))$, $x(0) = x_0$
admits a unique solution (`ODE.IsCaputoSolutionOn`) on $[0, \tau]$. -/
theorem existsUnique_shifted_controlled_lagrange_caputo (c₁ c₂ q : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (xe x₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ τ > 0,
      (∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
        ODE.IsCaputoSolutionOn q 0 (Icc 0 τ) univ
          (shiftedControlledLagrangeField c₁ c₂ xe) x₀ x) ∧
      (∀ x y : ℝ → EuclideanSpace ℝ (Fin 3),
        ODE.IsCaputoSolutionOn q 0 (Icc 0 τ) univ
          (shiftedControlledLagrangeField c₁ c₂ xe) x₀ x →
        ODE.IsCaputoSolutionOn q 0 (Icc 0 τ) univ
          (shiftedControlledLagrangeField c₁ c₂ xe) x₀ y →
        EqOn x y (Icc 0 τ)) := by
  let L : ℝ := 2 * (‖x₀‖ + 1) + max |c₁| |c₂| + 1
  let M : ℝ := L * 1 + ‖shiftedControlledLagrangeField c₁ c₂ xe x₀‖ + 1
  have hL : 0 < L := by positivity
  have hM : 0 < M := by positivity
  have hG1 : 0 < Real.Gamma (q + 1) := Real.Gamma_pos_of_pos (by linarith)
  let c : ℝ := min (Real.Gamma (q + 1) / M) (Real.Gamma (q + 1) / (2 * L))
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  let τ : ℝ := c ^ (1 / q)
  have hτ : 0 < τ := Real.rpow_pos_of_pos hc _
  have hτq : τ ^ q = c := by
    dsimp only [τ]
    rw [one_div, Real.rpow_inv_rpow hc.le hq0.ne']
  have h_rad : M * (τ - 0) ^ q / Real.Gamma (q + 1) ≤ 1 := by
    rw [sub_zero, hτq]
    have hc1 : c ≤ Real.Gamma (q + 1) / M := min_le_left _ _
    rw [div_le_one hG1]
    exact (le_div_iff₀' hM).mp hc1
  have h_contr : L * (τ - 0) ^ q / Real.Gamma (q + 1) < 1 := by
    rw [sub_zero, hτq]
    have hc2 : c ≤ Real.Gamma (q + 1) / (2 * L) := min_le_right _ _
    have h2 : 2 * L * c ≤ Real.Gamma (q + 1) := (le_div_iff₀' (by positivity)).mp hc2
    rw [div_lt_one hG1]
    linarith
  have hf_lip : LipschitzOnWith (Real.toNNReal L)
      (shiftedControlledLagrangeField c₁ c₂ xe) (Metric.closedBall x₀ 1) := by
    refine (lipschitzOnWith_closedBall_shiftedControlledLagrangeField
      c₁ c₂ xe x₀ zero_le_one).weaken ?_
    exact Real.toNNReal_mono (by dsimp [L]; linarith)
  have hf_bound : ∀ z ∈ Metric.closedBall x₀ 1,
      ‖shiftedControlledLagrangeField c₁ c₂ xe z‖ ≤ M := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have htri : ‖shiftedControlledLagrangeField c₁ c₂ xe z‖ ≤
        ‖shiftedControlledLagrangeField c₁ c₂ xe x₀‖ +
          ‖shiftedControlledLagrangeField c₁ c₂ xe z -
            shiftedControlledLagrangeField c₁ c₂ xe x₀‖ :=
      norm_le_insert' _ _
    have hlip := hf_lip.norm_sub_le hz (Metric.mem_closedBall_self zero_le_one)
    rw [Real.coe_toNNReal _ hL.le] at hlip
    have hmul : L * ‖z - x₀‖ ≤ L * 1 := mul_le_mul_of_nonneg_left hz hL.le
    dsimp [M]
    linarith
  refine ⟨τ, hτ,
    ODE.exists_localCaputoSolution_Icc hq0 hq1 hτ zero_le_one hL.le hM.le (subset_univ _)
      (locallyLipschitzOn_shiftedControlledLagrangeField c₁ c₂ xe) hf_lip hf_bound h_rad h_contr,
    fun x y hx hy ↦ hx.eqOn hq0 hq1
      (locallyLipschitzOn_shiftedControlledLagrangeField c₁ c₂ xe) hy
      (left_mem_Icc.mpr hτ.le) Icc_subset_Ici_self⟩

/-- **Proposition 2.1 (Caputo IVP, controlled system `(4.5)`)**: for any $c_1, c_2 \in \mathbb{R}$,
$q \in (0, 1)$, and initial state $x_0 \in \mathbb{R}^3$, there exists $\tau > 0$ such that the
Caputo initial value problem $D_0^q x(t) = F_{c_1, c_2}(x(t))$, $x(0) = x_0$ admits a unique
solution (`ODE.IsCaputoSolutionOn`) on $[0, \tau]$. -/
theorem existsUnique_controlled_lagrange_caputo (c₁ c₂ q : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ τ > 0,
      (∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
        ODE.IsCaputoSolutionOn q 0 (Icc 0 τ) univ (controlledLagrangeField c₁ c₂) x₀ x) ∧
      (∀ x y : ℝ → EuclideanSpace ℝ (Fin 3),
        ODE.IsCaputoSolutionOn q 0 (Icc 0 τ) univ (controlledLagrangeField c₁ c₂) x₀ x →
        ODE.IsCaputoSolutionOn q 0 (Icc 0 τ) univ (controlledLagrangeField c₁ c₂) x₀ y →
        EqOn x y (Icc 0 τ)) := by
  simpa only [shiftedControlledLagrangeField_eqPt0] using
    existsUnique_shifted_controlled_lagrange_caputo c₁ c₂ q hq0 hq1 eqPt0 x₀

/-- **Proposition 2.1 (Caputo IVP, uncontrolled system `(2.1)` / `(2.2)`)**: for any $q \in (0, 1)$
and initial state $x_0 \in \mathbb{R}^3$, there exists $\tau > 0$ such that the Caputo initial value
problem $D_0^q x(t) = f(x(t))$, $x(0) = x_0$ admits a unique solution (`ODE.IsCaputoSolutionOn`) on
$[0, \tau]$. -/
theorem existsUnique_lagrange_caputo (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ τ > 0,
      (∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
        ODE.IsCaputoSolutionOn q 0 (Icc 0 τ) univ lagrangeField x₀ x) ∧
      (∀ x y : ℝ → EuclideanSpace ℝ (Fin 3),
        ODE.IsCaputoSolutionOn q 0 (Icc 0 τ) univ lagrangeField x₀ x →
        ODE.IsCaputoSolutionOn q 0 (Icc 0 τ) univ lagrangeField x₀ y →
        EqOn x y (Icc 0 τ)) := by
  simpa only [controlledLagrangeField_zero_gains] using
    existsUnique_controlled_lagrange_caputo 0 0 q hq0 hq1 x₀

/-! ### Equilibrium State Classification (Proposition 2.2) -/

/-- **Proposition 2.2**: the equilibrium states of the fractional-order Lagrange system `(2.1)`
are precisely the union $E_1 \cup E_2 \cup E_3$ of the three coordinate axes in $\mathbb{R}^3$. -/
theorem lagrangeField_eq_zero_iff (x : EuclideanSpace ℝ (Fin 3)) :
    lagrangeField x = 0 ↔ x ∈ equilibriumSet := by
  constructor
  · intro h
    have h0 : x 1 * x 2 = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    have h1 : x 0 * x 2 = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    have h2 : x 0 * x 1 = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    rcases mul_eq_zero.mp h0 with hx1 | hx2
    · rcases mul_eq_zero.mp h1 with hx0 | hx2'
      · right
        refine ⟨x 2, euclidean3_ext ?_ ?_ rfl⟩ <;> simp [hx0, hx1]
      · left; left
        refine ⟨x 0, euclidean3_ext rfl ?_ ?_⟩ <;> simp [hx1, hx2']
    · rcases mul_eq_zero.mp h2 with hx0 | hx1'
      · left; right
        refine ⟨x 1, euclidean3_ext ?_ rfl ?_⟩ <;> simp [hx0, hx2]
      · left; left
        refine ⟨x 0, euclidean3_ext rfl ?_ ?_⟩ <;> simp [hx1', hx2]
  · rintro ((⟨m, rfl⟩ | ⟨m, rfl⟩) | ⟨m, rfl⟩) <;>
      apply euclidean3_ext <;> simp

/-! ### Equilibrium Evaluation and Non-Invariance for System `(3.3)` -/

/-- Evaluation of `controlledLagrangeField c₁ c₂` at the origin $e_0 = (0, 0, 0)^T$:
$F_{c_1, c_2}(e_0) = 0$. -/
theorem controlledLagrangeField_eqPt0 (c₁ c₂ : ℝ) :
    controlledLagrangeField c₁ c₂ eqPt0 = 0 := by
  apply euclidean3_ext <;> simp

/-- Evaluation of `controlledLagrangeField c₁ c₂` along $E_1$:
$F_{c_1, c_2}((m, 0, 0)^T) = (c_1 m, 0, 0)^T$. -/
theorem controlledLagrangeField_eqPt1 (c₁ c₂ m : ℝ) :
    controlledLagrangeField c₁ c₂ (eqPt1 m) = vec3 (c₁ * m) 0 0 := by
  apply euclidean3_ext <;> simp

/-- Evaluation of `controlledLagrangeField c₁ c₂` along $E_2$:
$F_{c_1, c_2}((0, m, 0)^T) = (0, c_2 m, 0)^T$. -/
theorem controlledLagrangeField_eqPt2 (c₁ c₂ m : ℝ) :
    controlledLagrangeField c₁ c₂ (eqPt2 m) = vec3 0 (c₂ * m) 0 := by
  apply euclidean3_ext <;> simp

/-- Evaluation of `controlledLagrangeField c₁ c₂` along $E_3$:
$F_{c_1, c_2}((0, 0, m)^T) = (0, 0, c_2 m)^T$. -/
theorem controlledLagrangeField_eqPt3 (c₁ c₂ m : ℝ) :
    controlledLagrangeField c₁ c₂ (eqPt3 m) = vec3 0 0 (c₂ * m) := by
  apply euclidean3_ext <;> simp

/-- When $c_1 \ne 0$ and $m \ne 0$, $e_1^m = (m, 0, 0)^T$ is not an equilibrium of `(3.3)`. -/
theorem controlledLagrangeField_eqPt1_ne_zero {c₁ c₂ m : ℝ} (hc₁ : c₁ ≠ 0) (hm : m ≠ 0) :
    controlledLagrangeField c₁ c₂ (eqPt1 m) ≠ 0 := by
  intro h
  have h0 : controlledLagrangeField c₁ c₂ (eqPt1 m) 0 = 0 := by simp [h]
  rw [controlledLagrangeField_eqPt1, vec3_zero] at h0
  exact mul_ne_zero hc₁ hm h0

/-- When $c_2 \ne 0$ and $m \ne 0$, $e_2^m = (0, m, 0)^T$ is not an equilibrium of `(3.3)`. -/
theorem controlledLagrangeField_eqPt2_ne_zero {c₁ c₂ m : ℝ} (hc₂ : c₂ ≠ 0) (hm : m ≠ 0) :
    controlledLagrangeField c₁ c₂ (eqPt2 m) ≠ 0 := by
  intro h
  have h1 : controlledLagrangeField c₁ c₂ (eqPt2 m) 1 = 0 := by simp [h]
  rw [controlledLagrangeField_eqPt2, vec3_one] at h1
  exact mul_ne_zero hc₂ hm h1

/-- When $c_2 \ne 0$ and $m \ne 0$, $e_3^m = (0, 0, m)^T$ is not an equilibrium of `(3.3)`. -/
theorem controlledLagrangeField_eqPt3_ne_zero {c₁ c₂ m : ℝ} (hc₂ : c₂ ≠ 0) (hm : m ≠ 0) :
    controlledLagrangeField c₁ c₂ (eqPt3 m) ≠ 0 := by
  intro h
  have h2 : controlledLagrangeField c₁ c₂ (eqPt3 m) 2 = 0 := by simp [h]
  rw [controlledLagrangeField_eqPt3, vec3_two] at h2
  exact mul_ne_zero hc₂ hm h2

end Papers.arxiv_2211_11459
