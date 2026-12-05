module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Stability analysis of
   mean field type control system with major agent", arXiv:2212.05736,
   https://arxiv.org/abs/2212.05736. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Stability analysis of mean
field type control system with major agent", arXiv:2212.05736 (v1),
https://arxiv.org/abs/2212.05736. Original paper copyright (c) 2022 Yurii Averboukh, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md.
-/

public import Papers.arxiv_2212_05736.Trajectories

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Integral.Measurable

/-!
# Discrepancy Functionals and Trajectory Regularity Bounds

This module defines the auxiliary discrepancy functionals `(28)`–`(33)` from Subsection 6.1 of
Yurii Averboukh, *"Stability analysis of mean field type control system with major agent"*
(`arXiv:2212.05736v1`), together with a priori minor-trajectory bounds and joint continuity /
measurability lemmas used in Lemma 6.1 and Theorem 4.3:

1. **Auxiliary discrepancy functionals `(28)`–`(33)`**:
   `psiMajor` ($\psi$), `tildeA` ($\tilde{a}$), `phiMinor` ($\varphi$), `hatA` ($\hat{a}$),
   `etaMajor` ($\eta$), `barA` ($\bar{a}$), and the unaveraged $(x_0, \xi)$-dependent
   major-control discrepancy `barAMinor`.
2. **A priori minor-trajectory bound and joint continuity**:
   Gronwall bound `norm_isMinorTraj_le` and joint continuity `continuous_etaMajor` of `etaMajor`
   via dominated convergence.
3. **Time-continuity and measurability of discrepancy suprema**:
   `subTimeInterval`, `continuous_norm_setIntegral_sub`, `eLpNorm_const_mul_enorm`,
   `aestronglyMeasurable_sup_hatA`, and `aestronglyMeasurable_sup_barAMinor`.

## Main declarations

* `psiMajor`, `tildeA`, `phiMinor`, `hatA`, `etaMajor`, `barA`, `barAMinor`: auxiliary
  discrepancy functionals `(28)`–`(33)` and unaveraged minor-agent major-control discrepancy.
* `barAMinor_eq_barA_of_indep_x`: coincidence of `barAMinor` and `barA` when $f_{II}$ is
  independent of $x$.
* `norm_isMinorTraj_le`, `continuous_etaMajor`: Gronwall trajectory bound and joint continuity of
  `etaMajor`.
* `subTimeInterval`, `continuous_norm_setIntegral_sub`, `eLpNorm_const_mul_enorm`,
  `aestronglyMeasurable_sup_hatA`, `aestronglyMeasurable_sup_barAMinor`: analytic helpers for
  discrepancy suprema.

## Source correspondence

Source file: `averboukh-stability_DI_ab.tex` (`arXiv:2212.05736v1`).

* Subsection 6.1:
  Equations `(28)`–`(33)` (`\label{key_estimate:intro:tilde_a}`–`\label{key_estimate:intro:bar_a}`):
  `tildeA`, `psiMajor`, `phiMinor`, `hatA`, `etaMajor`, `barA`.
-/

public section

noncomputable section

open Filter Set MeasureTheory TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_05736

section DiscrepancyFunctionals

/-- Auxiliary major-agent vector field $\psi(t, v) = g(t, y(t), m(t), v)$ `(29)`. -/
def psiMajor {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {V : Type*}
    [TopologicalSpace V]
    (g : MajorDynamics T p d d' V) (m : C(TimeInterval T, WassSpace p d))
    (y : CurveSpace T d') (t : TimeInterval T) (v : V) : StateSpace d' :=
  g.g t (y t) (m t) v

theorem psiMajor_def {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {V : Type*}
    [TopologicalSpace V]
    (g : MajorDynamics T p d d' V) (m : C(TimeInterval T, WassSpace p d))
    (y : CurveSpace T d') :
    psiMajor g m y = fun t v ↦ g.g t (y t) (m t) v := by
  unfold psiMajor; rfl

@[simp, grind =]
theorem psiMajor_apply {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {V : Type*}
    [TopologicalSpace V]
    (g : MajorDynamics T p d d' V) (m : C(TimeInterval T, WassSpace p d))
    (y : CurveSpace T d') (t : TimeInterval T) (v : V) :
    psiMajor g m y t v = g.g t (y t) (m t) v := by
  unfold psiMajor; rfl

/-- Joint continuity of `psiMajor g m y` on `TimeInterval T × V`. -/
theorem continuous_psiMajor {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {V : Type*}
    [TopologicalSpace V]
    (g : MajorDynamics T p d d' V) (m : C(TimeInterval T, WassSpace p d))
    (y : CurveSpace T d') :
    Continuous (fun q : TimeInterval T × V ↦ psiMajor g m y q.1 q.2) := by
  simp_rw [psiMajor_apply]
  exact g.continuous_g.comp (continuous_fst.prodMk
    ((y.continuous.comp continuous_fst).prodMk
      ((m.continuous.comp continuous_fst).prodMk continuous_snd)))

/-- Major-control discrepancy vector
$\tilde{a}(t) = \int_{[0,t]\times V} \psi(\tau, v) \, \zeta(d(\tau, v)) -
\int_{[0,t]\times V} \psi(\tau, v) \, \zeta'(d(\tau, v))$ `(28)`. -/
def tildeA {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {V : Type*}
    [TopologicalSpace V] [MeasurableSpace V]
    (g : MajorDynamics T p d d' V) (m : C(TimeInterval T, WassSpace p d))
    (y : CurveSpace T d') (ζ ζ' : RelaxedControl T V) (t : TimeInterval T) : StateSpace d' :=
  (∫ q : TimeInterval T × V in {q | q.1.1 ≤ t.1},
      psiMajor g m y q.1 q.2 ∂((ζ : FiniteMeasure (TimeInterval T × V)) : Measure _)) -
    (∫ q : TimeInterval T × V in {q | q.1.1 ≤ t.1},
      psiMajor g m y q.1 q.2 ∂((ζ' : FiniteMeasure (TimeInterval T × V)) : Measure _))

theorem tildeA_def {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {V : Type*}
    [TopologicalSpace V] [MeasurableSpace V]
    (g : MajorDynamics T p d d' V) (m : C(TimeInterval T, WassSpace p d))
    (y : CurveSpace T d') (ζ ζ' : RelaxedControl T V) :
    tildeA g m y ζ ζ' = fun t : TimeInterval T ↦
      (∫ q : TimeInterval T × V in {q | q.1.1 ≤ t.1},
          psiMajor g m y q.1 q.2 ∂((ζ : FiniteMeasure (TimeInterval T × V)) : Measure _)) -
        (∫ q : TimeInterval T × V in {q | q.1.1 ≤ t.1},
          psiMajor g m y q.1 q.2 ∂((ζ' : FiniteMeasure (TimeInterval T × V)) : Measure _)) := by
  unfold tildeA; rfl

@[simp, grind =]
theorem tildeA_apply {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {V : Type*}
    [TopologicalSpace V] [MeasurableSpace V]
    (g : MajorDynamics T p d d' V) (m : C(TimeInterval T, WassSpace p d))
    (y : CurveSpace T d') (ζ ζ' : RelaxedControl T V) (t : TimeInterval T) :
    tildeA g m y ζ ζ' t =
      (∫ q : TimeInterval T × V in {q | q.1.1 ≤ t.1},
          psiMajor g m y q.1 q.2 ∂((ζ : FiniteMeasure (TimeInterval T × V)) : Measure _)) -
        (∫ q : TimeInterval T × V in {q | q.1.1 ≤ t.1},
          psiMajor g m y q.1 q.2 ∂((ζ' : FiniteMeasure (TimeInterval T × V)) : Measure _)) := by
  unfold tildeA; rfl

/-- Auxiliary minor-agent integrand
$\varphi(t, x_0, \xi, u) = f_I(t, x(t, x_0, \xi), m(t), y(t), u)$ `(30)`. -/
def phiMinor {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] [MeasurableSpace U]
    (f : MinorDynamics T p d d' U V) (m : C(TimeInterval T, WassSpace p d))
    (y : CurveSpace T d') (x : StateSpace d → RelaxedControl T U → CurveSpace T d)
    (t : TimeInterval T) (x₀ : StateSpace d) (ξ : RelaxedControl T U) (u : U) : StateSpace d :=
  f.fI t (x x₀ ξ t) (m t) (y t) u

theorem phiMinor_def {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] [MeasurableSpace U]
    (f : MinorDynamics T p d d' U V) (m : C(TimeInterval T, WassSpace p d))
    (y : CurveSpace T d') (x : StateSpace d → RelaxedControl T U → CurveSpace T d) :
    phiMinor f m y x = fun t x₀ ξ u ↦ f.fI t (x x₀ ξ t) (m t) (y t) u := by
  unfold phiMinor; rfl

@[simp, grind =]
theorem phiMinor_apply {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] [MeasurableSpace U]
    (f : MinorDynamics T p d d' U V) (m : C(TimeInterval T, WassSpace p d))
    (y : CurveSpace T d') (x : StateSpace d → RelaxedControl T U → CurveSpace T d)
    (t : TimeInterval T) (x₀ : StateSpace d) (ξ : RelaxedControl T U) (u : U) :
    phiMinor f m y x t x₀ ξ u = f.fI t (x x₀ ξ t) (m t) (y t) u := by
  unfold phiMinor; rfl

/-- Minor-control discrepancy functional
$\hat{a}(t, x_0, \xi, x_0', \xi') = \|\int_{[0,t]\times U} \varphi(\tau, x_0, \xi, u) \,
\xi(d(\tau, u)) - \int_{[0,t]\times U} \varphi(\tau, x_0, \xi, u) \, \xi'(d(\tau, u))\|$ `(31)`. -/
def hatA {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] [MeasurableSpace U]
    (f : MinorDynamics T p d d' U V) (m : C(TimeInterval T, WassSpace p d))
    (y : CurveSpace T d') (x : StateSpace d → RelaxedControl T U → CurveSpace T d)
    (t : TimeInterval T) (x₀ : StateSpace d) (ξ : RelaxedControl T U)
    (_x₀' : StateSpace d) (ξ' : RelaxedControl T U) : ℝ :=
  ‖(∫ q : TimeInterval T × U in {q | q.1.1 ≤ t.1},
      phiMinor f m y x q.1 x₀ ξ q.2 ∂((ξ : FiniteMeasure (TimeInterval T × U)) : Measure _)) -
    (∫ q : TimeInterval T × U in {q | q.1.1 ≤ t.1},
      phiMinor f m y x q.1 x₀ ξ q.2 ∂((ξ' : FiniteMeasure (TimeInterval T × U)) : Measure _))‖

theorem hatA_def {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] [MeasurableSpace U]
    (f : MinorDynamics T p d d' U V) (m : C(TimeInterval T, WassSpace p d))
    (y : CurveSpace T d') (x : StateSpace d → RelaxedControl T U → CurveSpace T d) :
    hatA f m y x = fun (t : TimeInterval T) (x₀ : StateSpace d) (ξ : RelaxedControl T U)
        (_x₀' : StateSpace d) (ξ' : RelaxedControl T U) ↦
      ‖(∫ q : TimeInterval T × U in {q | q.1.1 ≤ t.1},
          phiMinor f m y x q.1 x₀ ξ q.2 ∂((ξ : FiniteMeasure (TimeInterval T × U)) : Measure _)) -
        (∫ q : TimeInterval T × U in {q | q.1.1 ≤ t.1},
          phiMinor f m y x q.1 x₀ ξ q.2
            ∂((ξ' : FiniteMeasure (TimeInterval T × U)) : Measure _))‖ := by
  unfold hatA; rfl

@[simp, grind =]
theorem hatA_apply {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] [MeasurableSpace U]
    (f : MinorDynamics T p d d' U V) (m : C(TimeInterval T, WassSpace p d))
    (y : CurveSpace T d') (x : StateSpace d → RelaxedControl T U → CurveSpace T d)
    (t : TimeInterval T) (x₀ : StateSpace d) (ξ : RelaxedControl T U)
    (x₀' : StateSpace d) (ξ' : RelaxedControl T U) :
    hatA f m y x t x₀ ξ x₀' ξ' =
      ‖(∫ q : TimeInterval T × U in {q | q.1.1 ≤ t.1},
          phiMinor f m y x q.1 x₀ ξ q.2 ∂((ξ : FiniteMeasure (TimeInterval T × U)) : Measure _)) -
        (∫ q : TimeInterval T × U in {q | q.1.1 ≤ t.1},
          phiMinor f m y x q.1 x₀ ξ q.2
            ∂((ξ' : FiniteMeasure (TimeInterval T × U)) : Measure _))‖ := by
  unfold hatA; rfl

/-- Averaged minor-drift major-control integrand
$\eta(t, v) = \int_{\mathbb{R}^d \times \mathcal{U}} f_{II}(t, x(t, x_0, \xi), m(t), y(t), v) \,
\alpha(d(x_0, \xi))$ `(32)`. -/
def etaMajor {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
    [TopologicalSpace U] [MeasurableSpace U] [TopologicalSpace V]
    (f : MinorDynamics T p d d' U V) (m : C(TimeInterval T, WassSpace p d))
    (y : CurveSpace T d') (x : StateSpace d → RelaxedControl T U → CurveSpace T d)
    {m₀ : WassSpace p d} (α : MinorControlDist T p d U m₀)
    (t : TimeInterval T) (v : V) : StateSpace d :=
  ∫ z : StateSpace d × RelaxedControl T U,
    f.fII t (x z.1 z.2 t) (m t) (y t) v
    ∂((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _)

theorem etaMajor_def {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
    [TopologicalSpace U] [MeasurableSpace U] [TopologicalSpace V]
    (f : MinorDynamics T p d d' U V) (m : C(TimeInterval T, WassSpace p d))
    (y : CurveSpace T d') (x : StateSpace d → RelaxedControl T U → CurveSpace T d)
    {m₀ : WassSpace p d} (α : MinorControlDist T p d U m₀) :
    etaMajor f m y x α = fun t v ↦
      ∫ z : StateSpace d × RelaxedControl T U,
        f.fII t (x z.1 z.2 t) (m t) (y t) v
        ∂((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _) := by
  unfold etaMajor; rfl

@[simp, grind =]
theorem etaMajor_apply {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
    [TopologicalSpace U] [MeasurableSpace U]
    [TopologicalSpace V]
    (f : MinorDynamics T p d d' U V) (m : C(TimeInterval T, WassSpace p d))
    (y : CurveSpace T d') (x : StateSpace d → RelaxedControl T U → CurveSpace T d)
    {m₀ : WassSpace p d} (α : MinorControlDist T p d U m₀)
    (t : TimeInterval T) (v : V) :
    etaMajor f m y x α t v =
      ∫ z : StateSpace d × RelaxedControl T U,
        f.fII t (x z.1 z.2 t) (m t) (y t) v
        ∂((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _) := by
  unfold etaMajor; rfl

/-- Averaged major-control discrepancy for the minor-agent drift
$\bar{a}(t) = \|\int_{[0,t]\times V} \eta(\tau, v) \, \zeta(d(\tau, v)) -
\int_{[0,t]\times V} \eta(\tau, v) \, \zeta'(d(\tau, v))\|$ `(33)`. -/
def barA {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
    [TopologicalSpace U] [MeasurableSpace U]
    [TopologicalSpace V] [MeasurableSpace V]
    (f : MinorDynamics T p d d' U V) (m : C(TimeInterval T, WassSpace p d))
    (y : CurveSpace T d') (x : StateSpace d → RelaxedControl T U → CurveSpace T d)
    {m₀ : WassSpace p d} (α : MinorControlDist T p d U m₀)
    (ζ ζ' : RelaxedControl T V) (t : TimeInterval T) : ℝ :=
  ‖(∫ q : TimeInterval T × V in {q | q.1.1 ≤ t.1},
      etaMajor f m y x α q.1 q.2 ∂((ζ : FiniteMeasure (TimeInterval T × V)) : Measure _)) -
    (∫ q : TimeInterval T × V in {q | q.1.1 ≤ t.1},
      etaMajor f m y x α q.1 q.2 ∂((ζ' : FiniteMeasure (TimeInterval T × V)) : Measure _))‖

theorem barA_def {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
    [TopologicalSpace U] [MeasurableSpace U]
    [TopologicalSpace V] [MeasurableSpace V]
    (f : MinorDynamics T p d d' U V) (m : C(TimeInterval T, WassSpace p d))
    (y : CurveSpace T d') (x : StateSpace d → RelaxedControl T U → CurveSpace T d)
    {m₀ : WassSpace p d} (α : MinorControlDist T p d U m₀)
    (ζ ζ' : RelaxedControl T V) :
    barA f m y x α ζ ζ' = fun t : TimeInterval T ↦
      ‖(∫ q : TimeInterval T × V in {q | q.1.1 ≤ t.1},
          etaMajor f m y x α q.1 q.2 ∂((ζ : FiniteMeasure (TimeInterval T × V)) : Measure _)) -
        (∫ q : TimeInterval T × V in {q | q.1.1 ≤ t.1},
          etaMajor f m y x α q.1 q.2
            ∂((ζ' : FiniteMeasure (TimeInterval T × V)) : Measure _))‖ := by
  unfold barA; rfl

@[simp, grind =]
theorem barA_apply {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
    [TopologicalSpace U] [MeasurableSpace U]
    [TopologicalSpace V] [MeasurableSpace V]
    (f : MinorDynamics T p d d' U V) (m : C(TimeInterval T, WassSpace p d))
    (y : CurveSpace T d') (x : StateSpace d → RelaxedControl T U → CurveSpace T d)
    {m₀ : WassSpace p d} (α : MinorControlDist T p d U m₀)
    (ζ ζ' : RelaxedControl T V) (t : TimeInterval T) :
    barA f m y x α ζ ζ' t =
      ‖(∫ q : TimeInterval T × V in {q | q.1.1 ≤ t.1},
          etaMajor f m y x α q.1 q.2 ∂((ζ : FiniteMeasure (TimeInterval T × V)) : Measure _)) -
        (∫ q : TimeInterval T × V in {q | q.1.1 ≤ t.1},
          etaMajor f m y x α q.1 q.2
            ∂((ζ' : FiniteMeasure (TimeInterval T × V)) : Measure _))‖ := by
  unfold barA; rfl

/-- Unaveraged $(x_0, \xi)$-dependent major-control discrepancy for the minor-agent drift,
repairing `(33)` when $f_{II}$ depends on the minor state $x$. -/
def barAMinor {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] [MeasurableSpace U] [MeasurableSpace V]
    (f : MinorDynamics T p d d' U V) (m : C(TimeInterval T, WassSpace p d))
    (y : CurveSpace T d') (x : StateSpace d → RelaxedControl T U → CurveSpace T d)
    (ζ ζ' : RelaxedControl T V)
    (t : TimeInterval T) (x₀ : StateSpace d) (ξ : RelaxedControl T U) : ℝ :=
  ‖(∫ q : TimeInterval T × V in {q | q.1.1 ≤ t.1},
      f.fII q.1 (x x₀ ξ q.1) (m q.1) (y q.1) q.2
        ∂((ζ : FiniteMeasure (TimeInterval T × V)) : Measure _)) -
    (∫ q : TimeInterval T × V in {q | q.1.1 ≤ t.1},
      f.fII q.1 (x x₀ ξ q.1) (m q.1) (y q.1) q.2
        ∂((ζ' : FiniteMeasure (TimeInterval T × V)) : Measure _))‖

theorem barAMinor_def {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] [MeasurableSpace U] [MeasurableSpace V]
    (f : MinorDynamics T p d d' U V) (m : C(TimeInterval T, WassSpace p d))
    (y : CurveSpace T d') (x : StateSpace d → RelaxedControl T U → CurveSpace T d)
    (ζ ζ' : RelaxedControl T V) :
    barAMinor f m y x ζ ζ' = fun t x₀ ξ ↦
      ‖(∫ q : TimeInterval T × V in {q | q.1.1 ≤ t.1},
          f.fII q.1 (x x₀ ξ q.1) (m q.1) (y q.1) q.2
            ∂((ζ : FiniteMeasure (TimeInterval T × V)) : Measure _)) -
        (∫ q : TimeInterval T × V in {q | q.1.1 ≤ t.1},
          f.fII q.1 (x x₀ ξ q.1) (m q.1) (y q.1) q.2
            ∂((ζ' : FiniteMeasure (TimeInterval T × V)) : Measure _))‖ := by
  unfold barAMinor; rfl

@[simp, grind =]
theorem barAMinor_apply {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] [MeasurableSpace U] [MeasurableSpace V]
    (f : MinorDynamics T p d d' U V) (m : C(TimeInterval T, WassSpace p d))
    (y : CurveSpace T d') (x : StateSpace d → RelaxedControl T U → CurveSpace T d)
    (ζ ζ' : RelaxedControl T V)
    (t : TimeInterval T) (x₀ : StateSpace d) (ξ : RelaxedControl T U) :
    barAMinor f m y x ζ ζ' t x₀ ξ =
      ‖(∫ q : TimeInterval T × V in {q | q.1.1 ≤ t.1},
          f.fII q.1 (x x₀ ξ q.1) (m q.1) (y q.1) q.2
            ∂((ζ : FiniteMeasure (TimeInterval T × V)) : Measure _)) -
        (∫ q : TimeInterval T × V in {q | q.1.1 ≤ t.1},
          f.fII q.1 (x x₀ ξ q.1) (m q.1) (y q.1) q.2
            ∂((ζ' : FiniteMeasure (TimeInterval T × V)) : Measure _))‖ := by
  unfold barAMinor; rfl

/-- When `f.fII` does not depend on the minor-agent state `x`, `barAMinor` coincides with `barA`. -/
theorem barAMinor_eq_barA_of_indep_x {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
    [TopologicalSpace U] [MeasurableSpace U]
    [TopologicalSpace V] [MeasurableSpace V]
    {f : MinorDynamics T p d d' U V}
    (hindep : ∀ t x₁ x₂ m y v, f.fII t x₁ m y v = f.fII t x₂ m y v)
    (m : C(TimeInterval T, WassSpace p d)) (y : CurveSpace T d')
    (x : StateSpace d → RelaxedControl T U → CurveSpace T d)
    {m₀ : WassSpace p d} (α : MinorControlDist T p d U m₀)
    (ζ ζ' : RelaxedControl T V) (t : TimeInterval T) (x₀ : StateSpace d)
    (ξ : RelaxedControl T U) :
    barAMinor f m y x ζ ζ' t x₀ ξ = barA f m y x α ζ ζ' t := by
  have heta : ∀ r : TimeInterval T, ∀ v : V,
      etaMajor f m y x α r v = f.fII r (x x₀ ξ r) (m r) (y r) v := by
    intro r v
    rw [etaMajor_apply]
    have hcongr : ∀ z : StateSpace d × RelaxedControl T U,
        f.fII r (x z.1 z.2 r) (m r) (y r) v = f.fII r (x x₀ ξ r) (m r) (y r) v :=
      fun z ↦ hindep r (x z.1 z.2 r) (x x₀ ξ r) (m r) (y r) v
    simp_rw [hcongr, integral_const]
    have hprob : ((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) :
        Measure (StateSpace d × RelaxedControl T U)).real Set.univ = 1 :=
      probReal_univ
    rw [hprob, one_smul]
  simp only [barAMinor_apply, barA_apply, heta]

end DiscrepancyFunctionals

section MinorTrajBounds

/-- Gronwall bound for any minor-agent trajectory `IsMinorTraj f m y x₀ ξ ζ x` when `(m, y)` lies
within radius `c` on `[0, T]`. -/
theorem norm_isMinorTraj_le {T A c : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (hT : 0 < T) (hA : 0 ≤ A) (hc : 0 ≤ c)
    {f : MinorDynamics T p d d' U V} (hf : IsSLLL0 A f)
    {m : C(TimeInterval T, WassSpace p d)} {y : CurveSpace T d'}
    (hmc : ∀ r : TimeInterval T, momentNorm p (m r) ≤ c)
    (hyc : ∀ r : TimeInterval T, ‖y r‖ ≤ c)
    {x₀ : StateSpace d} {ξ : RelaxedControl T U} {ζ : RelaxedControl T V}
    {x : CurveSpace T d} (hx : IsMinorTraj f m y x₀ ξ ζ x) (t : TimeInterval T) :
    ‖x t‖ ≤ (‖x₀‖ + A * (1 + 2 * c) * T) * Real.exp (A * T) := by
  let u : ℝ → ℝ := fun τ ↦ ‖x (clampTime hT.le τ)‖
  have hu_cont : Continuous u :=
    (continuous_norm.comp x.continuous).comp (continuous_clampTime hT.le)
  have hu_gron : ∀ r ∈ Set.Icc (0 : ℝ) T,
      u r ≤ (‖x₀‖ + A * (1 + 2 * c) * T) + A * ∫ τ in (0 : ℝ)..r, u τ := by
    intro r hr
    let r' : TimeInterval T := ⟨r, hr⟩
    have hur : u r = ‖x r'‖ := by simp only [u, r', clampTime_of_mem hT.le hr]
    rw [hur, hx r', add_assoc]
    have hstep := hf.norm_fI_add_norm_fII_setIntegral_le hT m y x ξ ζ r'
    have h1 : ‖x₀ + ((∫ w : TimeInterval T × U in {w | w.1.1 ≤ r'.1},
          f.fI w.1 (x w.1) (m w.1) (y w.1) w.2
            ∂((ξ : FiniteMeasure (TimeInterval T × U)) : Measure _)) +
        (∫ w : TimeInterval T × V in {w | w.1.1 ≤ r'.1},
          f.fII w.1 (x w.1) (m w.1) (y w.1) w.2
            ∂((ζ : FiniteMeasure (TimeInterval T × V)) : Measure _)))‖ ≤
        ‖x₀‖ + ∫ τ in (0 : ℝ)..r,
          A * (1 + u τ + momentNorm p (m (clampTime hT.le τ)) + ‖y (clampTime hT.le τ)‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans hstep))
    have hcont_m : Continuous (fun τ : ℝ ↦ momentNorm p (m (clampTime hT.le τ))) := by
      simp_rw [momentNorm_eq_dist_dirac]
      exact (continuous_const.dist m.continuous).comp (continuous_clampTime hT.le)
    have hcont_y : Continuous (fun τ : ℝ ↦ ‖y (clampTime hT.le τ)‖) :=
      (continuous_norm.comp y.continuous).comp (continuous_clampTime hT.le)
    have hcont_lhs : Continuous (fun τ : ℝ ↦
        A * (1 + u τ + momentNorm p (m (clampTime hT.le τ)) + ‖y (clampTime hT.le τ)‖)) :=
      continuous_const.mul (((continuous_const.add hu_cont).add hcont_m).add hcont_y)
    have hcont_rhs : Continuous (fun τ : ℝ ↦ A * (1 + 2 * c) + A * u τ) :=
      continuous_const.add (continuous_const.mul hu_cont)
    have hint_mono : (∫ τ in (0 : ℝ)..r,
          A * (1 + u τ + momentNorm p (m (clampTime hT.le τ)) + ‖y (clampTime hT.le τ)‖)) ≤
        ∫ τ in (0 : ℝ)..r, (A * (1 + 2 * c) + A * u τ) := by
      refine intervalIntegral.integral_mono_on hr.1 (hcont_lhs.intervalIntegrable _ _)
        (hcont_rhs.intervalIntegrable _ _) fun τ _ ↦ ?_
      have hm_le := hmc (clampTime hT.le τ)
      have hy_le := hyc (clampTime hT.le τ)
      have hinner : 1 + u τ + momentNorm p (m (clampTime hT.le τ)) + ‖y (clampTime hT.le τ)‖ ≤
          (1 + 2 * c) + u τ := by linarith
      calc A * (1 + u τ + momentNorm p (m (clampTime hT.le τ)) + ‖y (clampTime hT.le τ)‖)
          ≤ A * ((1 + 2 * c) + u τ) := mul_le_mul_of_nonneg_left hinner hA
        _ = A * (1 + 2 * c) + A * u τ := by ring
    have hint_eval : (∫ τ in (0 : ℝ)..r, (A * (1 + 2 * c) + A * u τ)) =
        A * (1 + 2 * c) * r + A * ∫ τ in (0 : ℝ)..r, u τ := by
      rw [intervalIntegral.integral_add (f := fun _ : ℝ ↦ A * (1 + 2 * c))
          (g := fun τ : ℝ ↦ A * u τ) (intervalIntegrable_const (c := A * (1 + 2 * c)))
          ((continuous_const.mul hu_cont).intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        intervalIntegral.integral_const_mul]
      ring
    have hr_le : A * (1 + 2 * c) * r ≤ A * (1 + 2 * c) * T :=
      mul_le_mul_of_nonneg_left hr.2 (by positivity)
    linarith
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral
    hu_cont.continuousOn hA hu_gron t.1 t.2
  have hut : u t.1 = ‖x t‖ := by simp only [u, clampTime_of_mem hT.le t.2]
  rw [hut, sub_zero] at hgron
  refine hgron.trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 hA)) ?_
  have : 0 ≤ ‖x₀‖ := norm_nonneg x₀
  positivity

/-- Joint continuity of `etaMajor f m y T₀ α` on `TimeInterval T × V` when `T₀` is a measurable
family of minor trajectories and `1 ≤ p`. -/
theorem continuous_etaMajor {T A : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {d d' : ℕ} {U V : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    [FirstCountableTopology V]
    (hT : 0 < T) (hA : 0 ≤ A)
    {f : MinorDynamics T p d d' U V} (hf : IsSLLL0 A f)
    {m₀ : WassSpace p d} {α : MinorControlDist T p d U m₀} {ζ : RelaxedControl T V}
    {m : C(TimeInterval T, WassSpace p d)} {y : CurveSpace T d'}
    {T₀ : StateSpace d × RelaxedControl T U → CurveSpace T d}
    (hT₀_meas : Measurable T₀)
    (hT₀_traj : ∀ q : StateSpace d × RelaxedControl T U, IsMinorTraj f m y q.1 q.2 ζ (T₀ q)) :
    Continuous (fun q : TimeInterval T × V ↦ etaMajor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) α q.1 q.2) := by
  let αM : Measure (StateSpace d × RelaxedControl T U) :=
    ((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _)
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure αM
  have : Nonempty U := nonempty_of_relaxedControl hT z₀.2
  have hcont_m : Continuous (fun r : TimeInterval T ↦ momentNorm p (m r)) := by
    simp_rw [momentNorm_eq_dist_dirac]
    exact continuous_const.dist m.continuous
  have hcont_y : Continuous (fun r : TimeInterval T ↦ ‖y r‖) := continuous_norm.comp y.continuous
  obtain ⟨cm, -, hcm⟩ := isCompact_univ.exists_isMaxOn (⟨⟨0, ⟨le_rfl, hT.le⟩⟩, Set.mem_univ _⟩)
    hcont_m.continuousOn
  obtain ⟨cy, -, hcy⟩ := isCompact_univ.exists_isMaxOn (⟨⟨0, ⟨le_rfl, hT.le⟩⟩, Set.mem_univ _⟩)
    hcont_y.continuousOn
  let c : ℝ := max (momentNorm p (m cm)) ‖y cy‖
  have hc_nn : 0 ≤ c := le_trans (momentNorm_nonneg p _) (le_max_left _ _)
  have hmc : ∀ r : TimeInterval T, momentNorm p (m r) ≤ c := fun r ↦
    (isMaxOn_iff.mp hcm r (Set.mem_univ r)).trans (le_max_left _ _)
  have hyc : ∀ r : TimeInterval T, ‖y r‖ ≤ c := fun r ↦
    (isMaxOn_iff.mp hcy r (Set.mem_univ r)).trans (le_max_right _ _)
  let K : ℝ := (1 + A * (1 + 2 * c) * T) * Real.exp (A * T)
  let bound : StateSpace d × RelaxedControl T U → ℝ := fun z ↦ A * (1 + K * (1 + ‖z.1‖) + 2 * c)
  have hfst_map : αM.map Prod.fst = ((m₀ : ProbabilityMeasure (StateSpace d)) : Measure _) :=
    congrArg ProbabilityMeasure.toMeasure α.fst_eq
  have hbound_int : Integrable bound αM := by
    have hnorm_int : Integrable (fun z : StateSpace d × RelaxedControl T U ↦ ‖z.1‖) αM := by
      refine (integrable_map_measure continuous_norm.aestronglyMeasurable
        measurable_fst.aemeasurable).mp ?_
      rw [hfst_map]
      refine ⟨continuous_norm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, ← eLpNorm_one_eq_lintegral_eNorm]
      · calc eLpNorm (fun x : StateSpace d ↦ ‖x‖) 1
              ((m₀ : ProbabilityMeasure (StateSpace d)) : Measure _)
            ≤ eLpNorm (fun x : StateSpace d ↦ ‖x‖) p
                ((m₀ : ProbabilityMeasure (StateSpace d)) : Measure _) :=
              eLpNorm_le_eLpNorm_of_exponent_le Fact.out
          _ = eLpNorm (fun x : StateSpace d ↦ ‖x‖ₑ) p
                ((m₀ : ProbabilityMeasure (StateSpace d)) : Measure _) := by
              rw [eLpNorm_norm, ← eLpNorm_eNorm]
              all_goals exact continuous_id.aestronglyMeasurable
          _ < ∞ := by
              rw [eLpNorm_norm_eq_ofReal_momentNorm m₀]
              exact ENNReal.ofReal_lt_top
      · exact continuous_norm.aestronglyMeasurable
    exact ((integrable_const (1 : ℝ)).add ((integrable_const (1 : ℝ)).add hnorm_int |>.const_mul K)
      |>.add (integrable_const (2 * c))).const_mul A
  simp_rw [etaMajor_apply]
  refine continuous_of_dominated
    (F := fun (q : TimeInterval T × V) (z : StateSpace d × RelaxedControl T U) ↦
      f.fII q.1 (T₀ z q.1) (m q.1) (y q.1) q.2)
    (bound := bound) ?_ ?_ hbound_int ?_
  · intro q
    have heval : Measurable (fun z : StateSpace d × RelaxedControl T U ↦ T₀ z q.1) :=
      (continuous_evalAt q.1).measurable.comp hT₀_meas
    exact (f.continuous_fII.comp (continuous_const.prodMk (continuous_id.prodMk
      (continuous_const.prodMk (continuous_const.prodMk continuous_const))))).measurable.comp
      heval |>.aestronglyMeasurable
  · intro q
    refine ae_of_all _ fun z ↦ ?_
    have hsub := hf.1 q.1 (T₀ z q.1) (m q.1) (y q.1) (Classical.arbitrary U) q.2
    have hnn1 : 0 ≤ ‖f.fI q.1 (T₀ z q.1) (m q.1) (y q.1) (Classical.arbitrary U)‖ := norm_nonneg _
    have hx_le := norm_isMinorTraj_le hT hA hc_nn hf hmc hyc (hT₀_traj z) q.1
    have hxK : ‖T₀ z q.1‖ ≤ K * (1 + ‖z.1‖) := by
      have h1 : ‖z.1‖ + A * (1 + 2 * c) * T ≤ (1 + A * (1 + 2 * c) * T) * (1 + ‖z.1‖) := by
        have hnz : 0 ≤ ‖z.1‖ := norm_nonneg z.1
        have hAT : 0 ≤ A * (1 + 2 * c) * T := by positivity
        calc ‖z.1‖ + A * (1 + 2 * c) * T
            ≤ 1 + ‖z.1‖ + A * (1 + 2 * c) * T + A * (1 + 2 * c) * T * ‖z.1‖ := by
              linarith [mul_nonneg hAT hnz]
          _ = (1 + A * (1 + 2 * c) * T) * (1 + ‖z.1‖) := by ring
      calc ‖T₀ z q.1‖
          ≤ (‖z.1‖ + A * (1 + 2 * c) * T) * Real.exp (A * T) := hx_le
        _ ≤ ((1 + A * (1 + 2 * c) * T) * (1 + ‖z.1‖)) * Real.exp (A * T) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
        _ = K * (1 + ‖z.1‖) := by dsimp only [K]; ring
    have hm_le := hmc q.1
    have hy_le := hyc q.1
    have harg : 1 + ‖T₀ z q.1‖ + momentNorm p (m q.1) + ‖y q.1‖ ≤
        1 + K * (1 + ‖z.1‖) + 2 * c := by linarith
    calc ‖f.fII q.1 (T₀ z q.1) (m q.1) (y q.1) q.2‖
        ≤ ‖f.fI q.1 (T₀ z q.1) (m q.1) (y q.1) (Classical.arbitrary U)‖ +
            ‖f.fII q.1 (T₀ z q.1) (m q.1) (y q.1) q.2‖ := le_add_of_nonneg_left hnn1
      _ ≤ A * (1 + ‖T₀ z q.1‖ + momentNorm p (m q.1) + ‖y q.1‖) := hsub
      _ ≤ A * (1 + K * (1 + ‖z.1‖) + 2 * c) := mul_le_mul_of_nonneg_left harg hA
  · refine ae_of_all _ fun z ↦ ?_
    exact f.continuous_fII.comp (continuous_fst.prodMk
      (((T₀ z).continuous.comp continuous_fst).prodMk ((m.continuous.comp continuous_fst).prodMk
        ((y.continuous.comp continuous_fst).prodMk continuous_snd))))

end MinorTrajBounds

section DiscrepancySuprema

/-- Closed subinterval $\{s \in [0, T] : s \le t\}$. -/
abbrev subTimeInterval (T : ℝ) (t : TimeInterval T) :=
  {s : TimeInterval T // s.1 ≤ t.1}

instance instNonemptySubTimeInterval {T : ℝ} (t : TimeInterval T) :
    Nonempty (subTimeInterval T t) :=
  ⟨⟨t, le_rfl⟩⟩

instance instCompactSpaceSubTimeInterval {T : ℝ} (t : TimeInterval T) :
    CompactSpace (subTimeInterval T t) :=
  isCompact_iff_compactSpace.mp
    (isClosed_le continuous_subtype_val continuous_const).isCompact

/-- Continuity in time `s` of `‖∫_{q.1 ≤ s} φ q dξ - ∫_{q.1 ≤ s} φ q dξ'‖`. -/
theorem continuous_norm_setIntegral_sub {T : ℝ} {W : Type*}
    [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hT : 0 < T) (ξ ξ' : RelaxedControl T W) {φ : TimeInterval T × W → E} (hφ : Continuous φ) :
    Continuous (fun s : TimeInterval T ↦
      ‖(∫ q : TimeInterval T × W in {q | q.1.1 ≤ s.1}, φ q
          ∂((ξ : FiniteMeasure (TimeInterval T × W)) : Measure _)) -
        (∫ q : TimeInterval T × W in {q | q.1.1 ≤ s.1}, φ q
          ∂((ξ' : FiniteMeasure (TimeInterval T × W)) : Measure _))‖) := by
  have : Nonempty W := nonempty_of_relaxedControl hT ξ
  obtain ⟨q₀, -, hq₀⟩ := isCompact_univ.exists_isMaxOn
    (⟨⟨⟨0, ⟨le_rfl, hT.le⟩⟩, Classical.arbitrary W⟩, Set.mem_univ _⟩)
    (continuous_norm.comp hφ).continuousOn
  let C : ℝ := ‖φ q₀‖
  have hC : 0 ≤ C := norm_nonneg _
  have hbound : ∀ q : TimeInterval T × W, ‖φ q‖ ≤ C := fun q ↦ isMaxOn_iff.mp hq₀ q (Set.mem_univ q)
  refine Metric.continuous_iff.mpr fun s₀ ε hε ↦ ?_
  refine ⟨ε / (2 * (C + 1)), by positivity, fun s hs ↦ ?_⟩
  rw [Real.dist_eq]
  have htri : |‖(∫ q in {q | q.1.1 ≤ s.1}, φ q
          ∂((ξ : FiniteMeasure (TimeInterval T × W)) : Measure _)) -
        (∫ q in {q | q.1.1 ≤ s.1}, φ q
          ∂((ξ' : FiniteMeasure (TimeInterval T × W)) : Measure _))‖ -
      ‖(∫ q in {q | q.1.1 ≤ s₀.1}, φ q
          ∂((ξ : FiniteMeasure (TimeInterval T × W)) : Measure _)) -
        (∫ q in {q | q.1.1 ≤ s₀.1}, φ q
          ∂((ξ' : FiniteMeasure (TimeInterval T × W)) : Measure _))‖| ≤
      ‖(∫ q in {q | q.1.1 ≤ s.1}, φ q
          ∂((ξ : FiniteMeasure (TimeInterval T × W)) : Measure _)) -
        (∫ q in {q | q.1.1 ≤ s₀.1}, φ q
          ∂((ξ : FiniteMeasure (TimeInterval T × W)) : Measure _))‖ +
      ‖(∫ q in {q | q.1.1 ≤ s.1}, φ q
          ∂((ξ' : FiniteMeasure (TimeInterval T × W)) : Measure _)) -
        (∫ q in {q | q.1.1 ≤ s₀.1}, φ q
          ∂((ξ' : FiniteMeasure (TimeInterval T × W)) : Measure _))‖ := by
    calc |‖_‖ - ‖_‖|
        ≤ ‖((∫ q in {q | q.1.1 ≤ s.1}, φ q
              ∂((ξ : FiniteMeasure (TimeInterval T × W)) : Measure _)) -
            (∫ q in {q | q.1.1 ≤ s.1}, φ q
              ∂((ξ' : FiniteMeasure (TimeInterval T × W)) : Measure _))) -
          ((∫ q in {q | q.1.1 ≤ s₀.1}, φ q
              ∂((ξ : FiniteMeasure (TimeInterval T × W)) : Measure _)) -
            (∫ q in {q | q.1.1 ≤ s₀.1}, φ q
              ∂((ξ' : FiniteMeasure (TimeInterval T × W)) : Measure _)))‖ :=
          abs_norm_sub_norm_le _ _
      _ = ‖((∫ q in {q | q.1.1 ≤ s.1}, φ q
              ∂((ξ : FiniteMeasure (TimeInterval T × W)) : Measure _)) -
            (∫ q in {q | q.1.1 ≤ s₀.1}, φ q
              ∂((ξ : FiniteMeasure (TimeInterval T × W)) : Measure _))) -
          ((∫ q in {q | q.1.1 ≤ s.1}, φ q
              ∂((ξ' : FiniteMeasure (TimeInterval T × W)) : Measure _)) -
            (∫ q in {q | q.1.1 ≤ s₀.1}, φ q
              ∂((ξ' : FiniteMeasure (TimeInterval T × W)) : Measure _)))‖ := by
          congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  have h1 := norm_setIntegral_relaxedControl_sub_le hT.le ξ hφ hC hbound s₀ s
  have h2 := norm_setIntegral_relaxedControl_sub_le hT.le ξ' hφ hC hbound s₀ s
  have hdist : |s.1 - s₀.1| < ε / (2 * (C + 1)) := hs
  calc _
      ≤ C * |s.1 - s₀.1| + C * |s.1 - s₀.1| := htri.trans (add_le_add h1 h2)
    _ = 2 * C * |s.1 - s₀.1| := by ring
    _ ≤ 2 * (C + 1) * |s.1 - s₀.1| := by nlinarith [abs_nonneg (s.1 - s₀.1)]
    _ < 2 * (C + 1) * (ε / (2 * (C + 1))) := mul_lt_mul_of_pos_left hdist (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Scaling of `eLpNorm` by a nonnegative constant `ENNReal.ofReal C`. -/
theorem eLpNorm_const_mul_enorm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {C : ℝ} (_hC : 0 ≤ C)
    {f : Ω → ℝ≥0∞} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun z ↦ ENNReal.ofReal C * f z) p μ = ENNReal.ofReal C * eLpNorm f p μ := by
  have hp_nn : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  have hmul_ae : AEStronglyMeasurable (fun z ↦ ENNReal.ofReal C * f z) μ :=
    ((measurable_const.mul measurable_id).comp_aemeasurable
      hf.aemeasurable).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmul_ae,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf]
  simp only [eNorm_eq_self]
  have hcongr : (∫⁻ z, (ENNReal.ofReal C * f z) ^ p.toReal ∂μ) =
      ∫⁻ z, ENNReal.ofReal C ^ p.toReal * f z ^ p.toReal ∂μ :=
    lintegral_congr fun z ↦ ENNReal.mul_rpow_of_nonneg _ _ hp_nn
  rw [hcongr, lintegral_const_mul'' _ (hf.aemeasurable.pow_const p.toReal),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel (ENNReal.toReal_pos hp0 hp).ne', ENNReal.rpow_one]

/-- Strong measurability of `z ↦ ENNReal.ofReal (⨆ s : subTimeInterval T t, F z s.1)` when `F` is
continuous in `s` and `AEStronglyMeasurable` in `z`. -/
theorem aestronglyMeasurable_iSup_subTime {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    {T : ℝ} (t : TimeInterval T) {F : Ω → TimeInterval T → ℝ}
    (hcont : ∀ z : Ω, Continuous (F z))
    (hmeas : ∀ s : TimeInterval T, AEStronglyMeasurable (fun z ↦ F z s) π) :
    AEStronglyMeasurable (fun z ↦ ENNReal.ofReal (⨆ s : subTimeInterval T t, F z s.1)) π := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (subTimeInterval T t)
  have hcount : Countable D := hD_count.to_subtype
  have hne : Nonempty D := let ⟨d, hd⟩ := hD_dense.nonempty; ⟨⟨d, hd⟩⟩
  have hsup_eq : ∀ z : Ω,
      (⨆ s : subTimeInterval T t, F z s.1) = ⨆ s : D, F z s.1.1 := by
    intro z
    have hc : Continuous (fun s : subTimeInterval T t ↦ F z s.1) :=
      (hcont z).comp continuous_subtype_val
    have hbdd : BddAbove (Set.range fun s : D ↦ F z s.1.1) :=
      (isCompact_range hc).bddAbove.mono
        (Set.range_comp_subset_range Subtype.val fun s : subTimeInterval T t ↦ F z s.1)
    refine le_antisymm (ciSup_le fun s ↦ le_of_forall_pos_lt_add fun ε hε ↦ ?_)
      (ciSup_le fun d ↦ le_ciSup (isCompact_range hc).bddAbove d.1)
    obtain ⟨d, hdD, hdBall⟩ := hD_dense.inter_nhds_nonempty
      (hc.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (F z s.1) hε))
    have hdist : |F z d.1 - F z s.1| < ε := by simpa [Real.dist_eq] using hdBall
    have hsup_ge : F z d.1 ≤ ⨆ u : D, F z u.1.1 := le_ciSup hbdd ⟨d, hdD⟩
    linarith [(abs_lt.mp hdist).1]
  simp_rw [hsup_eq]
  have hae : AEMeasurable (fun z : Ω ↦ ⨆ s : D, F z s.1.1) π :=
    AEMeasurable.iSup fun s ↦ (hmeas s.1.1).aemeasurable
  exact (ENNReal.measurable_ofReal.comp_aemeasurable hae).aestronglyMeasurable

private theorem aestronglyMeasurable_setIntegral_relaxedControl {Ω W E : Type*}
    [MeasurableSpace Ω] [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {T : ℝ} {π : Measure Ω} (s : TimeInterval T)
    {Φ : Ω → TimeInterval T × W → E} (hΦ : Measurable (Function.uncurry Φ))
    {proj : Ω → RelaxedControl T W} (hproj : Measurable proj) :
    AEStronglyMeasurable (fun z : Ω ↦
      ∫ q : TimeInterval T × W in {q | q.1.1 ≤ s.1}, Φ z q
        ∂((proj z : FiniteMeasure (TimeInterval T × W)) : Measure _)) π := by
  have hS : MeasurableSet {q : TimeInterval T × W | q.1.1 ≤ s.1} :=
    (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const).measurableSet
  simp_rw [← integral_indicator hS]
  have hjoint : Measurable (Function.uncurry fun (z : Ω) (q : TimeInterval T × W) ↦
      Set.indicator {q : TimeInterval T × W | q.1.1 ≤ s.1} (Φ z) q) :=
    hΦ.indicator (measurable_snd hS)
  have hfm : Measurable (fun ξ : RelaxedControl T W ↦ (ξ : FiniteMeasure (TimeInterval T × W))) :=
    measurable_subtype_coe
  have hm : Measurable (fun μ : FiniteMeasure (TimeInterval T × W) ↦
      (μ : Measure (TimeInterval T × W))) := measurable_subtype_coe
  exact hjoint.stronglyMeasurable.aestronglyMeasurable_integral_measure
    (hm.comp (hfm.comp hproj)) (ae_of_all _ fun z ↦ measure_ne_top _ _)

/-- Strong measurability of the time-supremum of `hatA` over any measurable space `Ω`. -/
theorem aestronglyMeasurable_sup_hatA_on {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace V]
    (hT : 0 < T) (f : MinorDynamics T p d d' U V) (m : C(TimeInterval T, WassSpace p d))
    (y : CurveSpace T d') {T₀ : StateSpace d × RelaxedControl T U → CurveSpace T d}
    (hT₀_meas : Measurable T₀)
    {x₀_of : Ω → StateSpace d} (hx₀ : Measurable x₀_of)
    {ξ_of ξ'_of : Ω → RelaxedControl T U} (hξ : Measurable ξ_of) (hξ' : Measurable ξ'_of)
    (t : TimeInterval T) :
    AEStronglyMeasurable (fun z : Ω ↦ ENNReal.ofReal (⨆ s : subTimeInterval T t,
      hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 (x₀_of z) (ξ_of z) (x₀_of z) (ξ'_of z))) π := by
  have hf_red_cont : Continuous (fun q : TimeInterval T × StateSpace d × U ↦
      f.fI q.1 q.2.1 (m q.1) (y q.1) q.2.2) :=
    f.continuous_fI.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((m.continuous.comp continuous_fst).prodMk
        ((y.continuous.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))))
  have hjoint : Measurable (Function.uncurry fun (z : Ω) (q : TimeInterval T × U) ↦
      phiMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) q.1 (x₀_of z) (ξ_of z) q.2) := by
    have hev : Measurable (fun a : Ω × (TimeInterval T × U) ↦ T₀ (x₀_of a.1, ξ_of a.1) a.2.1) :=
      (continuous_eval (X := TimeInterval T) (Y := StateSpace d)).measurable.comp
        ((hT₀_meas.comp ((hx₀.comp measurable_fst).prodMk (hξ.comp measurable_fst))).prodMk
          (measurable_fst.comp measurable_snd))
    exact hf_red_cont.measurable.comp ((measurable_fst.comp measurable_snd).prodMk
      (hev.prodMk (measurable_snd.comp measurable_snd)))
  refine aestronglyMeasurable_iSup_subTime t
    (F := fun z s ↦ hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s (x₀_of z) (ξ_of z) (x₀_of z) (ξ'_of z))
    (fun z ↦ ?_) (fun s ↦ ?_)
  · simp_rw [hatA_apply]
    refine continuous_norm_setIntegral_sub hT (ξ_of z) (ξ'_of z) ?_
    simp_rw [phiMinor_apply]
    exact hf_red_cont.comp (continuous_fst.prodMk
      (((T₀ (x₀_of z, ξ_of z)).continuous.comp continuous_fst).prodMk continuous_snd))
  · simp_rw [hatA_apply]
    exact ((aestronglyMeasurable_setIntegral_relaxedControl s hjoint hξ).sub
      (aestronglyMeasurable_setIntegral_relaxedControl s hjoint hξ')).norm

/-- Strong measurability of the time-supremum of `barAMinor` over any measurable space `Ω`. -/
theorem aestronglyMeasurable_sup_barAMinor_on {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
    [MetricSpace U] [MeasurableSpace U]
    [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (hT : 0 < T) (f : MinorDynamics T p d d' U V) (m : C(TimeInterval T, WassSpace p d))
    (y : CurveSpace T d') {T₀ : StateSpace d × RelaxedControl T U → CurveSpace T d}
    (hT₀_meas : Measurable T₀)
    {x₀_of : Ω → StateSpace d} (hx₀ : Measurable x₀_of)
    {ξ_of : Ω → RelaxedControl T U} (hξ : Measurable ξ_of)
    (ζ ζ' : RelaxedControl T V) (t : TimeInterval T) :
    AEStronglyMeasurable (fun z : Ω ↦ ENNReal.ofReal (⨆ s : subTimeInterval T t,
      barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ ζ' s.1 (x₀_of z) (ξ_of z))) π := by
  have hf_red_cont : Continuous (fun q : TimeInterval T × StateSpace d × V ↦
      f.fII q.1 q.2.1 (m q.1) (y q.1) q.2.2) :=
    f.continuous_fII.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((m.continuous.comp continuous_fst).prodMk
        ((y.continuous.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))))
  have hjoint : Measurable (Function.uncurry fun (z : Ω) (q : TimeInterval T × V) ↦
      f.fII q.1 (T₀ (x₀_of z, ξ_of z) q.1) (m q.1) (y q.1) q.2) := by
    have hev : Measurable (fun a : Ω × (TimeInterval T × V) ↦ T₀ (x₀_of a.1, ξ_of a.1) a.2.1) :=
      (continuous_eval (X := TimeInterval T) (Y := StateSpace d)).measurable.comp
        ((hT₀_meas.comp ((hx₀.comp measurable_fst).prodMk (hξ.comp measurable_fst))).prodMk
          (measurable_fst.comp measurable_snd))
    exact hf_red_cont.measurable.comp ((measurable_fst.comp measurable_snd).prodMk
      (hev.prodMk (measurable_snd.comp measurable_snd)))
  refine aestronglyMeasurable_iSup_subTime t
    (F := fun z s ↦ barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ ζ' s (x₀_of z) (ξ_of z))
    (fun z ↦ ?_) (fun s ↦ ?_)
  · simp_rw [barAMinor_apply]
    refine continuous_norm_setIntegral_sub hT ζ ζ' ?_
    exact hf_red_cont.comp (continuous_fst.prodMk
      (((T₀ (x₀_of z, ξ_of z)).continuous.comp continuous_fst).prodMk continuous_snd))
  · simp_rw [barAMinor_apply]
    exact ((aestronglyMeasurable_setIntegral_relaxedControl s hjoint measurable_const).sub
      (aestronglyMeasurable_setIntegral_relaxedControl s hjoint measurable_const)).norm

end DiscrepancySuprema

end Papers.arxiv_2212_05736
