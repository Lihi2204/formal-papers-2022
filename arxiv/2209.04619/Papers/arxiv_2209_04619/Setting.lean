module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Calamai, Gennaro Infante, "On
   fourth order retarded equations with functional boundary conditions: a unified approach",
   arXiv:2209.04619, https://arxiv.org/abs/2209.04619, DOI:
   https://doi.org/10.3934/dcdss.2023006. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.BirkhoffKellogg
public import PaperLib.Analysis.FunctionalSpaces.ContDiffInterval
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Functional Setting, Carathéodory Nonlinearities, and Affine Delay Cones

This module formalizes the functional-analytic setting of A. Calamai and G. Infante,
*On fourth order retarded equations with functional boundary conditions: a unified approach*
(`arXiv:2209.04619`), on the Banach spaces $C^2([-r, 1], \mathbb{R})$ (`ContDiffIcc 2 (-r) 1 ℝ`)
and $C^2([-r, 0], \mathbb{R})$ (`ContDiffIcc 2 (-r) 0 ℝ`) together with the canonical Lebesgue
probability measure on $[0, 1]$ (`Set.Icc (0 : ℝ) 1`).

## Main declarations

* `retardedSegment`, `norm_retardedSegment_le`, `continuous_retardedSegment`:
  history-segment operator $u_t(\theta) = u(t + \theta)$ mapping $u \in C^2([-r, 1], \mathbb{R})$
  and $t \in [0, 1]$ to $u_t \in C^2([-r, 0], \mathbb{R})$, with derivative evaluation, norm
  contraction, continuity in $t$, and linearity in $u$.
* `IsAdmissibleInitialDatum`, `isAdmissibleInitialDatum_zero`: admissibility predicate
  $\psi \ge 0$ on $[-r, 0]$ with $\psi'(0) \ge 0$ and $\psi''(0) \ge 0$ for initial histories
  $\psi \in C^2([-r, 0], \mathbb{R})$.
* `IsCaratheodoryNonlinearity`, `IsCaratheodoryNonlinearity.exists_ae_const_bound`,
  `IsCaratheodoryNonlinearity.aestronglyMeasurable_comp`,
  `IsCaratheodoryNonlinearity.integrable_comp`,
  `IsCaratheodoryNonlinearity.tendsto_integral_abs_sub_of_tendsto`,
  `isCaratheodoryNonlinearity_of_continuous`: nonnegative $L^\infty$-bounded Carathéodory
  nonlinearities $F : [0, 1] \times C^2([-r, 0], \mathbb{R}) \to [0, \infty)$ and Nemytskii
  measurability, Bochner integrability, and $L^1$ continuity along retarded segments.
* `delayZeroCone`, `isProperConvexCone_delayZeroCone`, `cubicConeWitness`,
  `exists_ne_zero_mem_delayZeroCone`, `norm_restrict_zero_one_eq_of_mem_delayZeroCone`:
  the proper closed convex cone $K_0 \subseteq C^2([-r, 1], \mathbb{R})$ of nonnegative functions
  vanishing to second order on $[-r, 0]$, the nontrivial cubic witness $w(t) = \max(t, 0)^3$, and
  equality of the $[0, 1]$-restricted and full $[-r, 1]$ $C^2$ norms on $K_0$.
* `delayZeroConeBall`, `delayAffineConeBall`,
  `delayZeroConeBall_eq_ball_inter`, `delayAffineConeBall_eq_ball_inter_coneTranslate`,
  `relClosure_delayAffineConeBall_eq`, `relClosure_delayAffineConeBall_eq_restrict`,
  `relFrontier_delayAffineConeBall_eq`, `relFrontier_delayAffineConeBall_eq_restrict`,
  `nonempty_relFrontier_delayAffineConeBall`,
  `norm_retardedSegment_le_of_mem_relClosure`: open cone balls $K_{0, \rho}$ and affine cone
  balls $K_{\Psi, \rho} = \Psi + K_{0, \rho}$, their ambient ball intersections, relative closures,
  relative boundaries, nonemptiness, and uniform retarded-segment norm bounds.

## Source correspondence

Corresponds to `main.tex`:
* **Section 2, problem setting** (lines 113–159, , ,
  ):
  * History-segment operator $u_t(\theta) = u(t + \theta)$ (lines 119–124) — `retardedSegment`,
    `retardedSegment_def`, `retardedSegment_apply`, `retardedSegment_derivMap_apply`,
    `norm_retardedSegment_le`, `continuous_retardedSegment`,
    `norm_retardedSegment_sub_le`.
  * Initial datum conditions on $\psi \in C^2([-r, 0], \mathbb{R})$ (lines 141–144) —
    `IsAdmissibleInitialDatum`, `isAdmissibleInitialDatum_def`,
    `isAdmissibleInitialDatum_iff`, `IsAdmissibleInitialDatum.nonneg`,
    `IsAdmissibleInitialDatum.deriv_one_zero_nonneg`,
    `IsAdmissibleInitialDatum.deriv_two_zero_nonneg`, `isAdmissibleInitialDatum_zero`.
  * Carathéodory conditions on $F : [0, 1] \times C^2([-r, 0], \mathbb{R}) \to [0, \infty)$
    (lines 146–158) — `IsCaratheodoryNonlinearity`, `isCaratheodoryNonlinearity_def`,
    `isCaratheodoryNonlinearity_iff`, `IsCaratheodoryNonlinearity.exists_ae_const_bound`,
    `IsCaratheodoryNonlinearity.aestronglyMeasurable_comp`,
    `IsCaratheodoryNonlinearity.integrable_comp`,
    `IsCaratheodoryNonlinearity.tendsto_integral_abs_sub_of_tendsto`,
    `isCaratheodoryNonlinearity_of_continuous`.
* **Section 2.1, Birkhoff–Kellogg theorem in affine cones** (lines 160–189,
  ): realized directly by `coneTranslate`, `relClosure`, `relFrontier`, and
  `exists_pos_eigenvalue_birkhoffKellogg_coneTranslate` from
  `PaperLib.Analysis.FixedPoint.BirkhoffKellogg`.
* **Section 3, delay cone and affine cone balls** (lines 292–310):
  * Cone $K_0$ and cubic witness $w$ (lines 292–303) — `delayZeroCone`,
    `mem_delayZeroCone_iff_restrict_eq_zero`, `isProperConvexCone_delayZeroCone`,
    `cubicConeWitness`, `cubicConeWitness_mem_delayZeroCone`,
    `cubicConeWitness_ne_zero`, `exists_ne_zero_mem_delayZeroCone`,
    `norm_restrict_zero_one_eq_of_mem_delayZeroCone`.
  * Affine translate $K_\Psi$ and open cone balls $K_{0, \rho}, K_{\Psi, \rho}$ (lines 304–310) —
    `delayZeroConeBall`, `delayAffineConeBall`, `delayZeroConeBall_eq_ball_inter`,
    `delayAffineConeBall_eq_ball_inter_coneTranslate`,
    `relClosure_delayAffineConeBall_eq`, `relClosure_delayAffineConeBall_eq_restrict`,
    `relFrontier_delayAffineConeBall_eq`, `relFrontier_delayAffineConeBall_eq_restrict`,
    `nonempty_relFrontier_delayAffineConeBall`,
    `norm_retardedSegment_le_of_mem_relClosure`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2209_04619

/-! ### History-segment operator on $C^2([-r, 1], \mathbb{R})$ -/

section RetardedSegment

/-- The history-segment operator sending $u \in C^2([-r, 1], \mathbb{R})$ and $t \in [0, 1]$ to
$u_t \in C^2([-r, 0], \mathbb{R})$ given by $u_t(\theta) = u(t + \theta)$ for $r > 0$. -/
noncomputable def retardedSegment {r : ℝ} (hr : 0 < r) (u : ContDiffIcc 2 (-r) 1 ℝ)
    (t : Set.Icc (0 : ℝ) 1) : ContDiffIcc 2 (-r) 0 ℝ :=
  ContDiffIcc.translateSegment hr
    (ContDiffIcc.restrictCLM (by linarith : -r ≤ (0 : ℝ) - r) le_rfl u) t

/-- Definitional unfolding of `retardedSegment` in terms of `ContDiffIcc.translateSegment` and
`ContDiffIcc.restrictCLM`. -/
theorem retardedSegment_def {r : ℝ} (hr : 0 < r) (u : ContDiffIcc 2 (-r) 1 ℝ)
    (t : Set.Icc (0 : ℝ) 1) :
    retardedSegment hr u t =
      ContDiffIcc.translateSegment hr
        (ContDiffIcc.restrictCLM (by linarith : -r ≤ (0 : ℝ) - r) le_rfl u) t := by
  rfl

@[simp, grind =]
theorem retardedSegment_apply {r : ℝ} (hr : 0 < r) (u : ContDiffIcc 2 (-r) 1 ℝ)
    (t : Set.Icc (0 : ℝ) 1) (θ : Set.Icc (-r) 0) :
    retardedSegment hr u t θ =
      u ⟨t.1 + θ.1, ⟨by linarith [t.2.1, θ.2.1], by linarith [t.2.2, θ.2.2]⟩⟩ := by
  rw [retardedSegment_def, ContDiffIcc.translateSegment_apply, ContDiffIcc.restrictCLM_apply]

/-- Iterated within-interval derivatives of `retardedSegment hr u t` on $[-r, 0]$ coincide with
shifted evaluations of `u.derivMap m` on $[-r, 1]$ for all $m \in \{0, 1, 2\}$. -/
theorem retardedSegment_derivMap_apply {r : ℝ} (hr : 0 < r) (u : ContDiffIcc 2 (-r) 1 ℝ)
    (t : Set.Icc (0 : ℝ) 1) (m : Fin 3) (θ : Set.Icc (-r) 0) :
    (retardedSegment hr u t).derivMap m θ =
      u.derivMap m ⟨t.1 + θ.1, ⟨by linarith [t.2.1, θ.2.1], by linarith [t.2.2, θ.2.2]⟩⟩ := by
  rw [retardedSegment_def, ContDiffIcc.translateSegment_derivMap_apply,
    ContDiffIcc.restrictCLM_derivMap_apply_of_lt _ _ (by linarith [hr])]

/-- Taking the history segment at any $t \in [0, 1]$ is norm-nonincreasing from
$C^2([-r, 1], \mathbb{R})$ to $C^2([-r, 0], \mathbb{R})$. -/
theorem norm_retardedSegment_le {r : ℝ} (hr : 0 < r) (u : ContDiffIcc 2 (-r) 1 ℝ)
    (t : Set.Icc (0 : ℝ) 1) :
    ‖retardedSegment hr u t‖ ≤ ‖u‖ :=
  (ContDiffIcc.norm_translateSegment_le hr _ t).trans
    (ContDiffIcc.norm_restrictCLM_apply_le _ _ u)

/-- For fixed $u \in C^2([-r, 1], \mathbb{R})$ and $r > 0$, the map $t \mapsto u_t$ is continuous
from $[0, 1]$ into $C^2([-r, 0], \mathbb{R})$. -/
theorem continuous_retardedSegment {r : ℝ} (hr : 0 < r) (u : ContDiffIcc 2 (-r) 1 ℝ) :
    Continuous (retardedSegment hr u) :=
  ContDiffIcc.continuous_translateSegment hr _

@[simp, grind =]
theorem retardedSegment_zero {r : ℝ} (hr : 0 < r) (t : Set.Icc (0 : ℝ) 1) :
    retardedSegment hr 0 t = 0 := by
  ext θ
  simp

@[simp, grind =]
theorem retardedSegment_add {r : ℝ} (hr : 0 < r) (u v : ContDiffIcc 2 (-r) 1 ℝ)
    (t : Set.Icc (0 : ℝ) 1) :
    retardedSegment hr (u + v) t = retardedSegment hr u t + retardedSegment hr v t := by
  ext θ
  simp

@[simp, grind =]
theorem retardedSegment_neg {r : ℝ} (hr : 0 < r) (u : ContDiffIcc 2 (-r) 1 ℝ)
    (t : Set.Icc (0 : ℝ) 1) :
    retardedSegment hr (-u) t = -retardedSegment hr u t := by
  ext θ
  simp

@[simp, grind =]
theorem retardedSegment_sub {r : ℝ} (hr : 0 < r) (u v : ContDiffIcc 2 (-r) 1 ℝ)
    (t : Set.Icc (0 : ℝ) 1) :
    retardedSegment hr (u - v) t = retardedSegment hr u t - retardedSegment hr v t := by
  ext θ
  simp

@[simp, grind =]
theorem retardedSegment_smul {r : ℝ} (hr : 0 < r) (c : ℝ) (u : ContDiffIcc 2 (-r) 1 ℝ)
    (t : Set.Icc (0 : ℝ) 1) :
    retardedSegment hr (c • u) t = c • retardedSegment hr u t := by
  ext θ
  simp

/-- Distance bound `‖u_t - v_t‖ ≤ ‖u - v‖` between history segments at $t \in [0, 1]$. -/
theorem norm_retardedSegment_sub_le {r : ℝ} (hr : 0 < r) (u v : ContDiffIcc 2 (-r) 1 ℝ)
    (t : Set.Icc (0 : ℝ) 1) :
    ‖retardedSegment hr u t - retardedSegment hr v t‖ ≤ ‖u - v‖ := by
  rw [← retardedSegment_sub]
  exact norm_retardedSegment_le hr (u - v) t

end RetardedSegment

/-! ### Admissible initial history data -/

section AdmissibleInitialDatum

/-- An initial history $\psi \in C^2([-r, 0], \mathbb{R})$ ($r > 0$) is admissible if
$\psi(\theta) \ge 0$ for all $\theta \in [-r, 0]$ and $\psi'(0) \ge 0$, $\psi''(0) \ge 0$. -/
def IsAdmissibleInitialDatum {r : ℝ} (hr : 0 < r) (ψ : ContDiffIcc 2 (-r) 0 ℝ) : Prop :=
  (∀ θ : Set.Icc (-r) 0, 0 ≤ ψ θ) ∧
    0 ≤ ψ.derivMap 1 ⟨0, ⟨by linarith, le_rfl⟩⟩ ∧
    0 ≤ ψ.derivMap 2 ⟨0, ⟨by linarith, le_rfl⟩⟩

/-- Definitional unfolding of `IsAdmissibleInitialDatum`. -/
theorem isAdmissibleInitialDatum_def {r : ℝ} (hr : 0 < r) (ψ : ContDiffIcc 2 (-r) 0 ℝ) :
    IsAdmissibleInitialDatum hr ψ =
      ((∀ θ : Set.Icc (-r) 0, 0 ≤ ψ θ) ∧
        0 ≤ ψ.derivMap 1 ⟨0, ⟨by linarith, le_rfl⟩⟩ ∧
        0 ≤ ψ.derivMap 2 ⟨0, ⟨by linarith, le_rfl⟩⟩) := by
  rfl

@[simp, grind =]
theorem isAdmissibleInitialDatum_iff {r : ℝ} {hr : 0 < r} {ψ : ContDiffIcc 2 (-r) 0 ℝ} :
    IsAdmissibleInitialDatum hr ψ ↔
      (∀ θ : Set.Icc (-r) 0, 0 ≤ ψ θ) ∧
        0 ≤ ψ.derivMap 1 ⟨0, ⟨by linarith, le_rfl⟩⟩ ∧
        0 ≤ ψ.derivMap 2 ⟨0, ⟨by linarith, le_rfl⟩⟩ := by
  rfl

/-- Pointwise nonnegativity $\psi(\theta) \ge 0$ on $[-r, 0]$ for an admissible initial datum. -/
theorem IsAdmissibleInitialDatum.nonneg {r : ℝ} {hr : 0 < r} {ψ : ContDiffIcc 2 (-r) 0 ℝ}
    (hψ : IsAdmissibleInitialDatum hr ψ) (θ : Set.Icc (-r) 0) :
    0 ≤ ψ θ :=
  hψ.1 θ

/-- Nonnegativity $\psi'(0) \ge 0$ of the first derivative at $0$ for an admissible initial
datum. -/
theorem IsAdmissibleInitialDatum.deriv_one_zero_nonneg {r : ℝ} {hr : 0 < r}
    {ψ : ContDiffIcc 2 (-r) 0 ℝ} (hψ : IsAdmissibleInitialDatum hr ψ) :
    0 ≤ ψ.derivMap 1 ⟨0, ⟨by linarith, le_rfl⟩⟩ :=
  hψ.2.1

/-- Nonnegativity $\psi''(0) \ge 0$ of the second derivative at $0$ for an admissible initial
datum. -/
theorem IsAdmissibleInitialDatum.deriv_two_zero_nonneg {r : ℝ} {hr : 0 < r}
    {ψ : ContDiffIcc 2 (-r) 0 ℝ} (hψ : IsAdmissibleInitialDatum hr ψ) :
    0 ≤ ψ.derivMap 2 ⟨0, ⟨by linarith, le_rfl⟩⟩ :=
  hψ.2.2

/-- The identically zero history $0 \in C^2([-r, 0], \mathbb{R})$ is an admissible initial datum. -/
theorem isAdmissibleInitialDatum_zero {r : ℝ} (hr : 0 < r) :
    IsAdmissibleInitialDatum hr 0 := by
  simp

end AdmissibleInitialDatum

/-! ### Nonnegative $L^\infty$-Carathéodory nonlinearities -/

section CaratheodoryNonlinearity

/-- Nonnegative $L^\infty$-Carathéodory conditions on an operator
$F : [0, 1] \times C^2([-r, 0], \mathbb{R}) \to \mathbb{R}$: $F$ is nonnegative everywhere,
measurable in $t \in [0, 1]$ for each fixed $\phi$, continuous in $\phi$ for almost every
$t \in [0, 1]$, and dominated on every norm ball $\|\phi\| \le R$ ($R > 0$) by an
$L^\infty([0, 1])$ function $\varphi_R$. -/
def IsCaratheodoryNonlinearity (r : ℝ)
    (F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ) : Prop :=
  (∀ (t : Set.Icc (0 : ℝ) 1) (ϕ : ContDiffIcc 2 (-r) 0 ℝ), 0 ≤ F t ϕ) ∧
    (∀ ϕ : ContDiffIcc 2 (-r) 0 ℝ, Measurable (fun t : Set.Icc (0 : ℝ) 1 ↦ F t ϕ)) ∧
    (∀ᵐ t : Set.Icc (0 : ℝ) 1, Continuous (fun ϕ : ContDiffIcc 2 (-r) 0 ℝ ↦ F t ϕ)) ∧
    (∀ R : ℝ, 0 < R → ∃ φ : Set.Icc (0 : ℝ) 1 → ℝ,
      MeasureTheory.MemLp φ ⊤
        (MeasureTheory.volume : MeasureTheory.Measure (Set.Icc (0 : ℝ) 1)) ∧
        ∀ᵐ t : Set.Icc (0 : ℝ) 1, ∀ ϕ : ContDiffIcc 2 (-r) 0 ℝ, ‖ϕ‖ ≤ R → F t ϕ ≤ φ t)

/-- Definitional unfolding of `IsCaratheodoryNonlinearity`. -/
theorem isCaratheodoryNonlinearity_def (r : ℝ)
    (F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ) :
    IsCaratheodoryNonlinearity r F =
      ((∀ (t : Set.Icc (0 : ℝ) 1) (ϕ : ContDiffIcc 2 (-r) 0 ℝ), 0 ≤ F t ϕ) ∧
        (∀ ϕ : ContDiffIcc 2 (-r) 0 ℝ, Measurable (fun t : Set.Icc (0 : ℝ) 1 ↦ F t ϕ)) ∧
        (∀ᵐ t : Set.Icc (0 : ℝ) 1, Continuous (fun ϕ : ContDiffIcc 2 (-r) 0 ℝ ↦ F t ϕ)) ∧
        (∀ R : ℝ, 0 < R → ∃ φ : Set.Icc (0 : ℝ) 1 → ℝ,
          MeasureTheory.MemLp φ ⊤
            (MeasureTheory.volume : MeasureTheory.Measure (Set.Icc (0 : ℝ) 1)) ∧
            ∀ᵐ t : Set.Icc (0 : ℝ) 1, ∀ ϕ : ContDiffIcc 2 (-r) 0 ℝ, ‖ϕ‖ ≤ R → F t ϕ ≤ φ t)) := by
  rfl

@[simp, grind =]
theorem isCaratheodoryNonlinearity_iff {r : ℝ}
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ} :
    IsCaratheodoryNonlinearity r F ↔
      (∀ (t : Set.Icc (0 : ℝ) 1) (ϕ : ContDiffIcc 2 (-r) 0 ℝ), 0 ≤ F t ϕ) ∧
        (∀ ϕ : ContDiffIcc 2 (-r) 0 ℝ, Measurable (fun t : Set.Icc (0 : ℝ) 1 ↦ F t ϕ)) ∧
        (∀ᵐ t : Set.Icc (0 : ℝ) 1, Continuous (fun ϕ : ContDiffIcc 2 (-r) 0 ℝ ↦ F t ϕ)) ∧
        (∀ R : ℝ, 0 < R → ∃ φ : Set.Icc (0 : ℝ) 1 → ℝ,
          MeasureTheory.MemLp φ ⊤
            (MeasureTheory.volume : MeasureTheory.Measure (Set.Icc (0 : ℝ) 1)) ∧
            ∀ᵐ t : Set.Icc (0 : ℝ) 1, ∀ ϕ : ContDiffIcc 2 (-r) 0 ℝ, ‖ϕ‖ ≤ R → F t ϕ ≤ φ t) := by
  rfl

/-- Pointwise nonnegativity $F(t, \phi) \ge 0$ of a Carathéodory nonlinearity. -/
theorem IsCaratheodoryNonlinearity.nonneg {r : ℝ}
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) (t : Set.Icc (0 : ℝ) 1)
    (ϕ : ContDiffIcc 2 (-r) 0 ℝ) :
    0 ≤ F t ϕ :=
  hF.1 t ϕ

/-- Measurability of $t \mapsto F(t, \phi)$ on $[0, 1]$ for each $\phi \in C^2([-r, 0],
\mathbb{R})$. -/
theorem IsCaratheodoryNonlinearity.measurable {r : ℝ}
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) (ϕ : ContDiffIcc 2 (-r) 0 ℝ) :
    Measurable (fun t : Set.Icc (0 : ℝ) 1 ↦ F t ϕ) :=
  hF.2.1 ϕ

/-- Almost-everywhere continuity of $\phi \mapsto F(t, \phi)$ on $C^2([-r, 0], \mathbb{R})$. -/
theorem IsCaratheodoryNonlinearity.ae_continuous {r : ℝ}
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) :
    ∀ᵐ t : Set.Icc (0 : ℝ) 1, Continuous (fun ϕ : ContDiffIcc 2 (-r) 0 ℝ ↦ F t ϕ) :=
  hF.2.2.1

/-- Existence of an $L^\infty([0, 1])$ majorant $\varphi_R$ on $\|\phi\| \le R$ for $R > 0$. -/
theorem IsCaratheodoryNonlinearity.exists_memLp_top_bound {r : ℝ}
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) {R : ℝ} (hR : 0 < R) :
    ∃ φ : Set.Icc (0 : ℝ) 1 → ℝ,
      MeasureTheory.MemLp φ ⊤
        (MeasureTheory.volume : MeasureTheory.Measure (Set.Icc (0 : ℝ) 1)) ∧
        ∀ᵐ t : Set.Icc (0 : ℝ) 1, ∀ ϕ : ContDiffIcc 2 (-r) 0 ℝ, ‖ϕ‖ ≤ R → F t ϕ ≤ φ t :=
  hF.2.2.2 R hR

/-- Every $L^\infty$-Carathéodory nonlinearity admits a nonnegative constant almost-everywhere
upper bound $M \ge 0$ uniformly on $\|\phi\| \le R$ for each $R > 0$. -/
theorem IsCaratheodoryNonlinearity.exists_ae_const_bound {r : ℝ}
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) {R : ℝ} (hR : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ᵐ t : Set.Icc (0 : ℝ) 1, ∀ ϕ : ContDiffIcc 2 (-r) 0 ℝ, ‖ϕ‖ ≤ R → F t ϕ ≤ M := by
  obtain ⟨φ, hφ_lp, hφ_le⟩ := hF.exists_memLp_top_bound hR
  refine ⟨MeasureTheory.lpNorm φ ⊤ MeasureTheory.volume, MeasureTheory.lpNorm_nonneg, ?_⟩
  filter_upwards [hφ_le, MeasureTheory.ae_le_lpNorm_exponent_top hφ_lp] with t ht hφt ϕ hϕ
  exact (ht ϕ hϕ).trans ((le_abs_self (φ t)).trans (by simpa [Real.norm_eq_abs] using hφt))

/-- For any Carathéodory nonlinearity $F$, $r > 0$, and $u \in C^2([-r, 1], \mathbb{R})$, the
retarded Nemytskii composition $s \mapsto F(s, u_s)$ is almost-everywhere strongly measurable on
$[0, 1]$. -/
theorem IsCaratheodoryNonlinearity.aestronglyMeasurable_comp {r : ℝ}
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) (hr : 0 < r) (u : ContDiffIcc 2 (-r) 1 ℝ) :
    MeasureTheory.AEStronglyMeasurable
      (fun s : Set.Icc (0 : ℝ) 1 ↦ F s (retardedSegment hr u s)) MeasureTheory.volume := by
  let g (n i : ℕ) : Set.Icc (0 : ℝ) 1 :=
    Set.projIcc 0 1 zero_le_one ((i : ℝ) / ((n : ℝ) + 1))
  let idx (n : ℕ) (s : Set.Icc (0 : ℝ) 1) : ℕ := min n ⌊((n : ℝ) + 1) * s.1⌋₊
  let p (n : ℕ) (s : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 := g n (idx n s)
  have hp_dist (n : ℕ) (s : Set.Icc (0 : ℝ) 1) : dist (p n s) s ≤ 1 / ((n : ℝ) + 1) := by
    set v : ℝ := ((n : ℝ) + 1) * s.1
    have hv0 : 0 ≤ v := mul_nonneg (by positivity) s.2.1
    have hv1 : v ≤ (n : ℝ) + 1 := by nlinarith [s.2.2]
    have hbnd : (idx n s : ℝ) ≤ v ∧ v - (idx n s : ℝ) ≤ 1 := by
      by_cases hfl : ⌊v⌋₊ ≤ n
      · rw [show idx n s = ⌊v⌋₊ from min_eq_right hfl]
        exact ⟨Nat.floor_le hv0, by linarith [Nat.lt_floor_add_one v]⟩
      · have hfl' : n + 1 ≤ ⌊v⌋₊ := Nat.succ_le_of_lt (not_le.mp hfl)
        rw [show idx n s = n from min_eq_left (Nat.le_of_succ_le hfl')]
        have h1 : (n : ℝ) + 1 ≤ v := by
          have hcast : ((n + 1 : ℕ) : ℝ) ≤ (⌊v⌋₊ : ℝ) := by exact_mod_cast hfl'
          push_cast at hcast
          exact hcast.trans (Nat.floor_le hv0)
        exact ⟨by linarith, by linarith⟩
    have hmem : (idx n s : ℝ) / ((n : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).mpr
        (by exact_mod_cast (min_le_left n _).trans (Nat.le_succ n))⟩
    have hp_val : (p n s).1 = (idx n s : ℝ) / ((n : ℝ) + 1) := by
      simp [p, g, Set.projIcc_of_mem zero_le_one hmem]
    have hdiff : s.1 - (p n s).1 = (v - (idx n s : ℝ)) / ((n : ℝ) + 1) := by
      have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
      rw [hp_val]
      dsimp only [v]
      field_simp [hpos]
    have hnn : 0 ≤ s.1 - (p n s).1 := by
      rw [hdiff]
      exact div_nonneg (sub_nonneg.mpr hbnd.1) (by positivity)
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg hnn, hdiff]
    exact div_le_div_of_nonneg_right hbnd.2 (by positivity)
  have hmeas_step (n : ℕ) : MeasureTheory.AEStronglyMeasurable
      (fun s : Set.Icc (0 : ℝ) 1 ↦ F s (retardedSegment hr u (p n s))) MeasureTheory.volume := by
    have hidx_m : Measurable (idx n) :=
      measurable_const.min (Nat.measurable_floor.comp
        (measurable_const.mul measurable_subtype_coe))
    have hsum : (fun s : Set.Icc (0 : ℝ) 1 ↦ F s (retardedSegment hr u (p n s))) =
        fun s ↦ ∑ i ∈ Finset.range (n + 1),
          {τ | idx n τ = i}.indicator (fun τ ↦ F τ (retardedSegment hr u (g n i))) s := by
      ext s
      refine Eq.symm ((Finset.sum_eq_single (idx n s)
        (fun i _ hi ↦ by simp [Set.indicator_of_notMem, Ne.symm hi])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _)))
          hnot)).trans (by simp [p]))
    rw [hsum]
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (hF.measurable (retardedSegment hr u (g n i))).aestronglyMeasurable.indicator
        (hidx_m (measurableSet_singleton i))
  have htend_ae : ∀ᵐ s : Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ F s (retardedSegment hr u (p n s))) atTop
        (𝓝 (F s (retardedSegment hr u s))) := by
    filter_upwards [hF.ae_continuous] with s hs_cont
    have hp_tend : Tendsto (fun n ↦ p n s) atTop (𝓝 s) :=
      tendsto_iff_dist_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ dist_nonneg) (hp_dist · s)
          tendsto_one_div_add_atTop_nhds_zero_nat
    exact (hs_cont.tendsto _).comp
      (((continuous_retardedSegment hr u).tendsto s).comp hp_tend)
  exact aestronglyMeasurable_of_tendsto_ae atTop hmeas_step htend_ae

/-- For any Carathéodory nonlinearity $F$, $r > 0$, and $u \in C^2([-r, 1], \mathbb{R})$, the
retarded Nemytskii composition $s \mapsto F(s, u_s)$ is Bochner integrable on $[0, 1]$. -/
theorem IsCaratheodoryNonlinearity.integrable_comp {r : ℝ}
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) (hr : 0 < r) (u : ContDiffIcc 2 (-r) 1 ℝ) :
    MeasureTheory.Integrable
      (fun s : Set.Icc (0 : ℝ) 1 ↦ F s (retardedSegment hr u s)) MeasureTheory.volume := by
  have hR : 0 < ‖u‖ + 1 := by positivity
  obtain ⟨M, _, hM⟩ := hF.exists_ae_const_bound hR
  refine (integrable_const M).mono' (hF.aestronglyMeasurable_comp hr u) ?_
  filter_upwards [hM] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (hF.nonneg s _)]
  exact hs (retardedSegment hr u s) ((norm_retardedSegment_le hr u s).trans (by linarith))

/-- Dominated $L^1([0, 1])$ convergence of the retarded Nemytskii composition: if $u_n \to u$ in
$C^2([-r, 1], \mathbb{R})$, then $\int_0^1 |F(s, (u_n)_s) - F(s, u_s)| \, ds \to 0$. -/
theorem IsCaratheodoryNonlinearity.tendsto_integral_abs_sub_of_tendsto {r : ℝ}
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) (hr : 0 < r)
    {u : ContDiffIcc 2 (-r) 1 ℝ} {uSeq : ℕ → ContDiffIcc 2 (-r) 1 ℝ}
    (huSeq : Filter.Tendsto uSeq Filter.atTop (nhds u)) :
    Filter.Tendsto
      (fun n ↦ ∫ s : Set.Icc (0 : ℝ) 1,
        |F s (retardedSegment hr (uSeq n) s) - F s (retardedSegment hr u s)|)
      Filter.atTop (nhds 0) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_iff_norm_sub_tendsto_zero.mp huSeq).eventually (gt_mem_nhds zero_lt_one))
  let R : ℝ := (∑ k ∈ Finset.range N, ‖uSeq k‖) + ‖u‖ + 1
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, ‖uSeq k‖ :=
    Finset.sum_nonneg fun k _ ↦ norm_nonneg (uSeq k)
  have hR_pos : 0 < R := by positivity
  have hu_le : ‖u‖ ≤ R := by dsimp only [R]; linarith
  have huSeq_le (n : ℕ) : ‖uSeq n‖ ≤ R := by
    by_cases hn : n < N
    · have hkn : ‖uSeq n‖ ≤ ∑ k ∈ Finset.range N, ‖uSeq k‖ :=
        Finset.single_le_sum (fun k _ ↦ norm_nonneg (uSeq k)) (Finset.mem_range.mpr hn)
      dsimp only [R]
      linarith [norm_nonneg u]
    · have hdist : ‖uSeq n - u‖ < 1 := hN n (not_lt.mp hn)
      have htri : ‖uSeq n‖ ≤ ‖uSeq n - u‖ + ‖u‖ := norm_le_norm_sub_add (uSeq n) u
      dsimp only [R]
      linarith
  obtain ⟨M, _, hM⟩ := hF.exists_ae_const_bound hR_pos
  have hmeas (n : ℕ) : MeasureTheory.AEStronglyMeasurable
      (fun s : Set.Icc (0 : ℝ) 1 ↦
        |F s (retardedSegment hr (uSeq n) s) - F s (retardedSegment hr u s)|)
      MeasureTheory.volume :=
    ((hF.aestronglyMeasurable_comp hr (uSeq n)).sub
      (hF.aestronglyMeasurable_comp hr u)).norm
  have hbound (n : ℕ) : ∀ᵐ s : Set.Icc (0 : ℝ) 1,
      ‖|F s (retardedSegment hr (uSeq n) s) - F s (retardedSegment hr u s)|‖ ≤ 2 * M := by
    filter_upwards [hM] with s hs
    have h1 : F s (retardedSegment hr (uSeq n) s) ≤ M :=
      hs _ ((norm_retardedSegment_le hr (uSeq n) s).trans (huSeq_le n))
    have h2 : F s (retardedSegment hr u s) ≤ M :=
      hs _ ((norm_retardedSegment_le hr u s).trans hu_le)
    have h01 := hF.nonneg s (retardedSegment hr (uSeq n) s)
    have h02 := hF.nonneg s (retardedSegment hr u s)
    rw [Real.norm_eq_abs, abs_abs]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hlim : ∀ᵐ s : Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ |F s (retardedSegment hr (uSeq n) s) - F s (retardedSegment hr u s)|)
        atTop (𝓝 0) := by
    filter_upwards [hF.ae_continuous] with s hs_cont
    have hseg_lim : Tendsto (fun n ↦ retardedSegment hr (uSeq n) s) atTop
        (𝓝 (retardedSegment hr u s)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ norm_retardedSegment_sub_le hr (uSeq n) u s)
          (tendsto_iff_norm_sub_tendsto_zero.mp huSeq)
    have hF_lim := ((hs_cont.tendsto _).comp hseg_lim).sub_const
      (F s (retardedSegment hr u s))
    rw [sub_self] at hF_lim
    simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp hF_lim
  simpa only [integral_zero] using
    MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M)
      hmeas (integrable_const (2 * M)) hbound hlim

/-- Any jointly continuous nonnegative operator $F : [0, 1] \times C^2([-r, 0], \mathbb{R}) \to
\mathbb{R}$ that is bounded on every norm ball $\|\phi\| \le R$ ($R > 0$) satisfies
`IsCaratheodoryNonlinearity`. -/
theorem isCaratheodoryNonlinearity_of_continuous {r : ℝ}
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hnonneg : ∀ (t : Set.Icc (0 : ℝ) 1) (ϕ : ContDiffIcc 2 (-r) 0 ℝ), 0 ≤ F t ϕ)
    (hcont : Continuous (Function.uncurry F))
    (hbdd : ∀ R : ℝ, 0 < R → ∃ M : ℝ,
      ∀ (t : Set.Icc (0 : ℝ) 1) (ϕ : ContDiffIcc 2 (-r) 0 ℝ), ‖ϕ‖ ≤ R → F t ϕ ≤ M) :
    IsCaratheodoryNonlinearity r F := by
  refine ⟨hnonneg, fun ϕ ↦ ?_, Eventually.of_forall fun t ↦ ?_, fun R hR ↦ ?_⟩
  · exact (hcont.comp (continuous_id.prodMk continuous_const)).measurable
  · exact hcont.comp (continuous_const.prodMk continuous_id)
  · obtain ⟨M, hM⟩ := hbdd R hR
    exact ⟨fun _ ↦ M, MeasureTheory.memLp_const M, Eventually.of_forall fun t ϕ hϕ ↦ hM t ϕ hϕ⟩

end CaratheodoryNonlinearity

/-! ### Delay zero cone $K_0$, cubic witness, and affine cone balls $K_{0, \rho}, K_{\Psi, \rho}$ -/

section DelayConesAndAffineBalls

/-- The cone $K_0 \subseteq C^2([-r, 1], \mathbb{R})$ of nonnegative $C^2$ functions vanishing
together with their first and second within-interval derivatives on $[-r, 0]$. -/
def delayZeroCone (r : ℝ) : Set (ContDiffIcc 2 (-r) 1 ℝ) :=
  {u | (∀ x : Set.Icc (-r) 1, 0 ≤ u x) ∧
    ∀ x : Set.Icc (-r) 1, x.1 ≤ 0 → u x = 0 ∧ u.derivMap 1 x = 0 ∧ u.derivMap 2 x = 0}

/-- Definitional unfolding of `delayZeroCone`. -/
theorem delayZeroCone_def (r : ℝ) :
    delayZeroCone r =
      {u | (∀ x : Set.Icc (-r) 1, 0 ≤ u x) ∧
        ∀ x : Set.Icc (-r) 1, x.1 ≤ 0 →
          u x = 0 ∧ u.derivMap 1 x = 0 ∧ u.derivMap 2 x = 0} := by
  rfl

@[simp, grind =]
theorem mem_delayZeroCone_iff {r : ℝ} {u : ContDiffIcc 2 (-r) 1 ℝ} :
    u ∈ delayZeroCone r ↔
      (∀ x : Set.Icc (-r) 1, 0 ≤ u x) ∧
        ∀ x : Set.Icc (-r) 1, x.1 ≤ 0 →
          u x = 0 ∧ u.derivMap 1 x = 0 ∧ u.derivMap 2 x = 0 := by
  rfl

/-- For $r > 0$, an element $u \in C^2([-r, 1], \mathbb{R})$ belongs to `delayZeroCone r` if and
only if $u \ge 0$ on $[-r, 1]$ and the restriction of $u$ to $[-r, 0]$ vanishes identically. -/
theorem mem_delayZeroCone_iff_restrict_eq_zero {r : ℝ} (hr : 0 < r)
    {u : ContDiffIcc 2 (-r) 1 ℝ} :
    u ∈ delayZeroCone r ↔
      (∀ x : Set.Icc (-r) 1, 0 ≤ u x) ∧ ContDiffIcc.restrictCLM le_rfl zero_le_one u = 0 := by
  rw [mem_delayZeroCone_iff]
  refine and_congr_right fun _ ↦ ⟨fun h0 ↦ ?_, fun hrest x hx ↦ ?_⟩
  · ext y
    rw [ContDiffIcc.restrictCLM_apply, ContDiffIcc.zero_apply]
    exact (h0 ⟨y.1, ⟨y.2.1, y.2.2.trans zero_le_one⟩⟩ y.2.2).1
  · let y : Set.Icc (-r) 0 := ⟨x.1, ⟨x.2.1, hx⟩⟩
    have hj (j : Fin 3) : u.derivMap j x = 0 := by
      have heq := ContDiffIcc.restrictCLM_derivMap_apply_of_lt le_rfl zero_le_one
        (by linarith [hr] : -r < 0) u j y
      rw [hrest, ContDiffIcc.derivMap_zero, ContinuousMap.zero_apply] at heq
      exact heq.symm
    exact ⟨by simpa using hj 0, hj 1, hj 2⟩

/-- The cone $K_0$ (`delayZeroCone r`) is a proper closed convex cone in
$C^2([-r, 1], \mathbb{R})$. -/
theorem isProperConvexCone_delayZeroCone (r : ℝ) : IsProperConvexCone (delayZeroCone r) := by
  rw [isProperConvexCone_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hclosed_nonneg :
        IsClosed {u : ContDiffIcc 2 (-r) 1 ℝ | ∀ x : Set.Icc (-r) 1, 0 ≤ u x} := by
      have heq : {u : ContDiffIcc 2 (-r) 1 ℝ | ∀ x : Set.Icc (-r) 1, 0 ≤ u x} =
          ⋂ x : Set.Icc (-r) 1, {u : ContDiffIcc 2 (-r) 1 ℝ | 0 ≤ u.derivMap 0 x} := by
        ext u
        simp
      rw [heq]
      exact isClosed_iInter fun x ↦ isClosed_le continuous_const
        ((continuous_eval_const x).comp (ContDiffIcc.derivMapCLM 0).continuous)
    have hclosed_vanish (j : Fin 3) :
        IsClosed {u : ContDiffIcc 2 (-r) 1 ℝ |
          ∀ x : Set.Icc (-r) 1, x.1 ≤ 0 → u.derivMap j x = 0} := by
      have heq : {u : ContDiffIcc 2 (-r) 1 ℝ |
          ∀ x : Set.Icc (-r) 1, x.1 ≤ 0 → u.derivMap j x = 0} =
          ⋂ (x : Set.Icc (-r) 1) (_ : x.1 ≤ 0),
            {u : ContDiffIcc 2 (-r) 1 ℝ | u.derivMap j x = 0} := by
        ext u
        simp
      rw [heq]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
        isClosed_eq ((continuous_eval_const x).comp (ContDiffIcc.derivMapCLM j).continuous)
          continuous_const
    have hcone_eq : delayZeroCone r =
        {u | ∀ x : Set.Icc (-r) 1, 0 ≤ u x} ∩
          ({u | ∀ x : Set.Icc (-r) 1, x.1 ≤ 0 → u.derivMap 0 x = 0} ∩
            ({u | ∀ x : Set.Icc (-r) 1, x.1 ≤ 0 → u.derivMap 1 x = 0} ∩
              {u | ∀ x : Set.Icc (-r) 1, x.1 ≤ 0 → u.derivMap 2 x = 0})) := by
      ext u
      simp only [mem_delayZeroCone_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
        ContDiffIcc.derivMap_zero_apply]
      exact ⟨fun ⟨h0, hall⟩ ↦ ⟨h0, fun x hx ↦ (hall x hx).1, fun x hx ↦ (hall x hx).2.1,
          fun x hx ↦ (hall x hx).2.2⟩,
        fun ⟨h0, h1, h2, h3⟩ ↦ ⟨h0, fun x hx ↦ ⟨h1 x hx, h2 x hx, h3 x hx⟩⟩⟩
    rw [hcone_eq]
    exact hclosed_nonneg.inter
      ((hclosed_vanish 0).inter ((hclosed_vanish 1).inter (hclosed_vanish 2)))
  · intro u hu v hv a b ha hb _
    rw [mem_delayZeroCone_iff] at hu hv ⊢
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [ContDiffIcc.add_apply, ContDiffIcc.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hu.1 x)) (mul_nonneg hb (hv.1 x))
    · obtain ⟨hu0, hu1, hu2⟩ := hu.2 x hx
      obtain ⟨hv0, hv1, hv2⟩ := hv.2 x hx
      refine ⟨?_, ?_, ?_⟩
      · simp [hu0, hv0]
      · simp [hu1, hv1]
      · simp [hu2, hv2]
  · simp
  · intro c hc u hu
    rw [mem_delayZeroCone_iff] at hu ⊢
    refine ⟨fun x ↦ mul_nonneg hc (hu.1 x), fun x hx ↦ ?_⟩
    obtain ⟨hu0, hu1, hu2⟩ := hu.2 x hx
    exact ⟨by simp [hu0], by simp [hu1], by simp [hu2]⟩
  · intro u hu hnu
    ext x
    have h1 : 0 ≤ u x := hu.1 x
    have h2 : 0 ≤ -u x := by simpa using hnu.1 x
    rw [ContDiffIcc.zero_apply]
    linarith

private def cubicRightJet : ℕ → ℝ → ℝ
  | 0, t => t ^ 3
  | 1, t => 3 * t ^ 2
  | 2, t => 6 * t
  | _ + 3, _ => 0

private noncomputable def cubicRightPiece : ContDiffIcc 2 0 1 ℝ :=
  ContDiffIcc.ofJet (J := cubicRightJet) zero_lt_one
    (by
      rintro (_ | _ | _ | m) hm
      · exact (continuous_pow 3).continuousOn
      · exact (continuous_const.mul (continuous_pow 2)).continuousOn
      · exact (continuous_const.mul continuous_id).continuousOn
      · omega)
    (by
      rintro (_ | _ | m) hm t _
      · convert hasDerivAt_pow 3 t using 1
        · rfl
        · norm_num [cubicRightJet]
      · convert HasDerivAt.const_mul (3 : ℝ) (hasDerivAt_pow 2 t) using 1
        · rfl
        · dsimp [cubicRightJet]
          norm_num
          ring
      · omega)

private lemma cubicRightPiece_match {r : ℝ} (hr : 0 < r) :
    ∀ j : Fin 3,
      (0 : ContDiffIcc 2 (-r) 0 ℝ).derivMap j ⟨0, ⟨by linarith, le_rfl⟩⟩ =
        cubicRightPiece.derivMap j ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by
  intro j
  rw [ContDiffIcc.derivMap_zero, ContinuousMap.zero_apply, cubicRightPiece,
    ContDiffIcc.ofJet_derivMap_apply]
  fin_cases j <;> simp [cubicRightJet]

/-- The cubic cone witness $w \in C^2([-r, 1], \mathbb{R})$ ($r > 0$) defined by $w(t) = 0$ on
$[-r, 0]$ and $w(t) = t^3$ on $[0, 1]$ via `ContDiffIcc.glue`. -/
noncomputable def cubicConeWitness {r : ℝ} (hr : 0 < r) : ContDiffIcc 2 (-r) 1 ℝ :=
  ContDiffIcc.glue (by linarith [hr] : -r < 0) zero_lt_one 0 cubicRightPiece
    (cubicRightPiece_match hr)

/-- On $[-r, 0]$, `cubicConeWitness` evaluates to $0$. -/
theorem cubicConeWitness_apply_of_nonpos {r : ℝ} (hr : 0 < r) (x : Set.Icc (-r) 1)
    (hx : x.1 ≤ 0) :
    cubicConeWitness hr x = 0 := by
  rw [cubicConeWitness, ContDiffIcc.glue_apply_left _ _ _ _ _ x hx, ContDiffIcc.zero_apply]

/-- On $[0, 1]$, `cubicConeWitness` evaluates to $t^3$. -/
theorem cubicConeWitness_apply_of_nonneg {r : ℝ} (hr : 0 < r) (x : Set.Icc (-r) 1)
    (hx : 0 ≤ x.1) :
    cubicConeWitness hr x = x.1 ^ 3 := by
  rw [cubicConeWitness, ContDiffIcc.glue_apply_right _ _ _ _ _ x hx, cubicRightPiece,
    ContDiffIcc.ofJet_apply, cubicRightJet]

/-- Function-level characterization of `cubicConeWitness` on $[-r, 1]$. -/
theorem cubicConeWitness_def {r : ℝ} (hr : 0 < r) :
    ⇑(cubicConeWitness hr) =
      fun x : Set.Icc (-r) 1 ↦ if x.1 ≤ 0 then 0 else x.1 ^ 3 := by
  ext x
  by_cases hx : x.1 ≤ 0
  · simp only [hx, ↓reduceIte, cubicConeWitness_apply_of_nonpos hr x hx]
  · simp only [hx, ↓reduceIte, cubicConeWitness_apply_of_nonneg hr x (le_of_not_ge hx)]

/-- The cubic function $w$ (`cubicConeWitness hr`) belongs to `delayZeroCone r`. -/
theorem cubicConeWitness_mem_delayZeroCone {r : ℝ} (hr : 0 < r) :
    cubicConeWitness hr ∈ delayZeroCone r := by
  rw [mem_delayZeroCone_iff]
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases hx : x.1 ≤ 0
    · rw [cubicConeWitness_apply_of_nonpos hr x hx]
    · rw [cubicConeWitness_apply_of_nonneg hr x (le_of_not_ge hx)]
      exact pow_nonneg (le_of_not_ge hx) 3
  · have hj (j : Fin 3) : (cubicConeWitness hr).derivMap j x = 0 := by
      rw [cubicConeWitness, ContDiffIcc.glue_derivMap_apply_left _ _ _ _ _ j x hx,
        ContDiffIcc.derivMap_zero, ContinuousMap.zero_apply]
    exact ⟨cubicConeWitness_apply_of_nonpos hr x hx, hj 1, hj 2⟩

/-- For $r > 0$, `cubicConeWitness hr` is nonzero in $C^2([-r, 1], \mathbb{R})$. -/
theorem cubicConeWitness_ne_zero {r : ℝ} (hr : 0 < r) :
    cubicConeWitness hr ≠ 0 := by
  intro h0
  have heval := congr_arg (fun u : ContDiffIcc 2 (-r) 1 ℝ ↦ u ⟨1, ⟨by linarith [hr], le_rfl⟩⟩) h0
  rw [cubicConeWitness_apply_of_nonneg hr _ zero_le_one, ContDiffIcc.zero_apply] at heval
  norm_num at heval

/-- For $r > 0$, the cone `delayZeroCone r` contains a nonzero element. -/
theorem exists_ne_zero_mem_delayZeroCone {r : ℝ} (hr : 0 < r) :
    ∃ w ∈ delayZeroCone r, w ≠ 0 :=
  ⟨cubicConeWitness hr, cubicConeWitness_mem_delayZeroCone hr, cubicConeWitness_ne_zero hr⟩

/-- On `delayZeroCone r` ($r > 0$), the $C^2([0, 1], \mathbb{R})$ norm of the restriction to
$[0, 1]$ coincides with the ambient $C^2([-r, 1], \mathbb{R})$ norm. -/
theorem norm_restrict_zero_one_eq_of_mem_delayZeroCone {r : ℝ} (hr : 0 < r)
    {u : ContDiffIcc 2 (-r) 1 ℝ} (hu : u ∈ delayZeroCone r) :
    ‖ContDiffIcc.restrictCLM (by linarith : -r ≤ 0) le_rfl u‖ = ‖u‖ := by
  let v := ContDiffIcc.restrictCLM (by linarith : -r ≤ 0) le_rfl u
  refine le_antisymm (ContDiffIcc.norm_restrictCLM_apply_le _ _ u) ?_
  rw [ContDiffIcc.norm_eq_pi_norm, pi_norm_le_iff_of_nonneg (norm_nonneg v)]
  intro j
  rw [ContinuousMap.norm_le _ (norm_nonneg v)]
  intro x
  by_cases hx : x.1 ≤ 0
  · obtain ⟨hu0, hu1, hu2⟩ := hu.2 x hx
    have hj0 : u.derivMap j x = 0 := by
      fin_cases j
      · simpa using hu0
      · exact hu1
      · exact hu2
    rw [hj0, norm_zero]
    exact norm_nonneg v
  · let y : Set.Icc (0 : ℝ) 1 := ⟨x.1, ⟨le_of_not_ge hx, x.2.2⟩⟩
    have heq : v.derivMap j y = u.derivMap j x :=
      ContDiffIcc.restrictCLM_derivMap_apply_of_lt (by linarith : -r ≤ 0) le_rfl zero_lt_one u j y
    rw [← heq]
    exact v.norm_derivMap_apply_le j y

/-- The open truncated cone ball
$K_{0, \rho} = \{u \in K_0 \mid \|u\|_{[0, 1], 2} < \rho\} \subseteq C^2([-r, 1], \mathbb{R})$
for $r > 0$. -/
def delayZeroConeBall {r : ℝ} (hr : 0 < r) (ρ : ℝ) : Set (ContDiffIcc 2 (-r) 1 ℝ) :=
  {u ∈ delayZeroCone r | ‖ContDiffIcc.restrictCLM (by linarith : -r ≤ 0) le_rfl u‖ < ρ}

/-- Definitional unfolding of `delayZeroConeBall`. -/
theorem delayZeroConeBall_def {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    delayZeroConeBall hr ρ =
      {u ∈ delayZeroCone r | ‖ContDiffIcc.restrictCLM (by linarith : -r ≤ 0) le_rfl u‖ < ρ} := by
  rfl

@[simp, grind =]
theorem mem_delayZeroConeBall_iff {r : ℝ} {hr : 0 < r} {ρ : ℝ}
    {u : ContDiffIcc 2 (-r) 1 ℝ} :
    u ∈ delayZeroConeBall hr ρ ↔
      u ∈ delayZeroCone r ∧
        ‖ContDiffIcc.restrictCLM (by linarith : -r ≤ 0) le_rfl u‖ < ρ := by
  rfl

/-- Because $\|u\|_{[0, 1], 2} = \|u\|_{[-r, 1], 2}$ on $K_0$, the set `delayZeroConeBall hr ρ`
coincides with the intersection `Metric.ball 0 ρ ∩ delayZeroCone r`. -/
theorem delayZeroConeBall_eq_ball_inter {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    delayZeroConeBall hr ρ = Metric.ball 0 ρ ∩ delayZeroCone r := by
  ext u
  rw [mem_delayZeroConeBall_iff, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
  exact ⟨fun ⟨huK, hlt⟩ ↦ ⟨by rwa [← norm_restrict_zero_one_eq_of_mem_delayZeroCone hr huK], huK⟩,
    fun ⟨hlt, huK⟩ ↦ ⟨huK, by rwa [norm_restrict_zero_one_eq_of_mem_delayZeroCone hr huK]⟩⟩

/-- The affine cone ball $K_{\Psi, \rho} = \Psi + K_{0, \rho} \subseteq C^2([-r, 1], \mathbb{R})$
centered at $\Psi \in C^2([-r, 1], \mathbb{R})$ for $r > 0$. -/
noncomputable def delayAffineConeBall {r : ℝ} (hr : 0 < r) (Ψ : ContDiffIcc 2 (-r) 1 ℝ)
    (ρ : ℝ) : Set (ContDiffIcc 2 (-r) 1 ℝ) :=
  (Ψ + ·) '' delayZeroConeBall hr ρ

/-- Definitional unfolding of `delayAffineConeBall`. -/
theorem delayAffineConeBall_def {r : ℝ} (hr : 0 < r) (Ψ : ContDiffIcc 2 (-r) 1 ℝ) (ρ : ℝ) :
    delayAffineConeBall hr Ψ ρ = (Ψ + ·) '' delayZeroConeBall hr ρ := by
  rfl

@[simp, grind =]
theorem mem_delayAffineConeBall_iff {r : ℝ} {hr : 0 < r} {Ψ : ContDiffIcc 2 (-r) 1 ℝ}
    {ρ : ℝ} {u : ContDiffIcc 2 (-r) 1 ℝ} :
    u ∈ delayAffineConeBall hr Ψ ρ ↔ u - Ψ ∈ delayZeroConeBall hr ρ := by
  rw [delayAffineConeBall_def, Set.mem_image]
  exact ⟨by rintro ⟨v, hv, rfl⟩; rwa [add_sub_cancel_left],
    fun hu ↦ ⟨u - Ψ, hu, add_sub_cancel Ψ u⟩⟩

/-- Ambient open-ball representation
$K_{\Psi, \rho} = B(\Psi, \rho) \cap K_\Psi$ in $C^2([-r, 1], \mathbb{R})$. -/
theorem delayAffineConeBall_eq_ball_inter_coneTranslate {r : ℝ} (hr : 0 < r)
    (Ψ : ContDiffIcc 2 (-r) 1 ℝ) (ρ : ℝ) :
    delayAffineConeBall hr Ψ ρ = Metric.ball Ψ ρ ∩ coneTranslate Ψ (delayZeroCone r) := by
  ext u
  rw [mem_delayAffineConeBall_iff, Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm,
    mem_coneTranslate_iff, delayZeroConeBall_eq_ball_inter hr ρ, Set.mem_inter_iff,
    Metric.mem_ball, dist_zero_right]

/-- For $r > 0$ and $\rho > 0$, the vertex $\Psi$ belongs to `delayAffineConeBall hr Ψ ρ`. -/
theorem self_mem_delayAffineConeBall {r : ℝ} (hr : 0 < r) (Ψ : ContDiffIcc 2 (-r) 1 ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Ψ ∈ delayAffineConeBall hr Ψ ρ := by
  simp [hρ]

/-- Relative closure of $K_{\Psi, \rho}$ inside the affine cone $K_\Psi$ for $r > 0$ and
$\rho > 0$ in terms of the ambient $C^2([-r, 1], \mathbb{R})$ norm. -/
theorem relClosure_delayAffineConeBall_eq {r : ℝ} (hr : 0 < r)
    (Ψ : ContDiffIcc 2 (-r) 1 ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    relClosure (coneTranslate Ψ (delayZeroCone r)) (delayAffineConeBall hr Ψ ρ) =
      {u ∈ coneTranslate Ψ (delayZeroCone r) | ‖u - Ψ‖ ≤ ρ} := by
  rw [delayAffineConeBall_eq_ball_inter_coneTranslate]
  exact relClosure_ball_inter_coneTranslate_eq (isProperConvexCone_delayZeroCone r) Ψ hρ

/-- Relative closure of $K_{\Psi, \rho}$ inside $K_\Psi$ for $r > 0$ and $\rho > 0$ in terms of
the $[0, 1]$-restricted $C^2$ norm $\|u - \Psi\|_{[0, 1], 2} \le \rho$. -/
theorem relClosure_delayAffineConeBall_eq_restrict {r : ℝ} (hr : 0 < r)
    (Ψ : ContDiffIcc 2 (-r) 1 ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    relClosure (coneTranslate Ψ (delayZeroCone r)) (delayAffineConeBall hr Ψ ρ) =
      {u ∈ coneTranslate Ψ (delayZeroCone r) |
        ‖ContDiffIcc.restrictCLM (by linarith : -r ≤ 0) le_rfl (u - Ψ)‖ ≤ ρ} := by
  rw [relClosure_delayAffineConeBall_eq hr Ψ hρ]
  ext u
  simp only [Set.mem_ofPred_eq, mem_coneTranslate_iff]
  exact and_congr_right fun hu ↦ by rw [norm_restrict_zero_one_eq_of_mem_delayZeroCone hr hu]

/-- For $r > 0$ and $\rho > 0$, the relative closure of $K_{\Psi, \rho}$ in $K_\Psi$ is a proper
subset of $K_\Psi$. -/
theorem relClosure_delayAffineConeBall_ne_coneTranslate {r : ℝ} (hr : 0 < r)
    (Ψ : ContDiffIcc 2 (-r) 1 ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    relClosure (coneTranslate Ψ (delayZeroCone r)) (delayAffineConeBall hr Ψ ρ) ≠
      coneTranslate Ψ (delayZeroCone r) := by
  rw [relClosure_delayAffineConeBall_eq hr Ψ hρ]
  obtain ⟨w, hwK, hw_ne⟩ := exists_ne_zero_mem_delayZeroCone hr
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let z : ContDiffIcc 2 (-r) 1 ℝ := Ψ + ((ρ + 1) / ‖w‖) • w
  have hzK : z ∈ coneTranslate Ψ (delayZeroCone r) :=
    add_mem_coneTranslate_iff.mpr
      ((isProperConvexCone_delayZeroCone r).smul_mem (div_nonneg (by positivity) hw_pos.le) hwK)
  intro hEq
  have hz_le : ‖z - Ψ‖ ≤ ρ := (Set.ext_iff.mp hEq z |>.mpr hzK).2
  have hz_norm : ‖z - Ψ‖ = ρ + 1 := by
    dsimp only [z]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg (by positivity) hw_pos.le),
      div_mul_cancel₀ _ hw_pos.ne']
  linarith

/-- Relative boundary $\partial K_{\Psi, \rho}$ inside the affine cone $K_\Psi$ for $r > 0$ and
$\rho > 0$ in terms of the ambient $C^2([-r, 1], \mathbb{R})$ norm. -/
theorem relFrontier_delayAffineConeBall_eq {r : ℝ} (hr : 0 < r)
    (Ψ : ContDiffIcc 2 (-r) 1 ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    relFrontier (coneTranslate Ψ (delayZeroCone r)) (delayAffineConeBall hr Ψ ρ) =
      {u ∈ coneTranslate Ψ (delayZeroCone r) | ‖u - Ψ‖ = ρ} := by
  rw [delayAffineConeBall_eq_ball_inter_coneTranslate]
  exact relFrontier_ball_inter_coneTranslate_eq (isProperConvexCone_delayZeroCone r) Ψ hρ

/-- Relative boundary $\partial K_{\Psi, \rho}$ inside $K_\Psi$ for $r > 0$ and $\rho > 0$ in
terms of the $[0, 1]$-restricted $C^2$ norm $\|u - \Psi\|_{[0, 1], 2} = \rho$. -/
theorem relFrontier_delayAffineConeBall_eq_restrict {r : ℝ} (hr : 0 < r)
    (Ψ : ContDiffIcc 2 (-r) 1 ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    relFrontier (coneTranslate Ψ (delayZeroCone r)) (delayAffineConeBall hr Ψ ρ) =
      {u ∈ coneTranslate Ψ (delayZeroCone r) |
        ‖ContDiffIcc.restrictCLM (by linarith : -r ≤ 0) le_rfl (u - Ψ)‖ = ρ} := by
  rw [relFrontier_delayAffineConeBall_eq hr Ψ hρ]
  ext u
  simp only [Set.mem_ofPred_eq, mem_coneTranslate_iff]
  exact and_congr_right fun hu ↦ by rw [norm_restrict_zero_one_eq_of_mem_delayZeroCone hr hu]

/-- For $r > 0$ and $\rho > 0$, the relative boundary $\partial K_{\Psi, \rho}$ inside $K_\Psi$ is
nonempty. -/
theorem nonempty_relFrontier_delayAffineConeBall {r : ℝ} (hr : 0 < r)
    (Ψ : ContDiffIcc 2 (-r) 1 ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (relFrontier (coneTranslate Ψ (delayZeroCone r)) (delayAffineConeBall hr Ψ ρ)).Nonempty := by
  rw [relFrontier_delayAffineConeBall_eq hr Ψ hρ]
  obtain ⟨w, hwK, hw_ne⟩ := exists_ne_zero_mem_delayZeroCone hr
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  refine ⟨Ψ + (ρ / ‖w‖) • w, ?_, ?_⟩
  · exact add_mem_coneTranslate_iff.mpr
      ((isProperConvexCone_delayZeroCone r).smul_mem (div_nonneg hρ.le hw_pos.le) hwK)
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hρ.le hw_pos.le),
      div_mul_cancel₀ _ hw_pos.ne']

/-- Every element $u$ in the relative closure $\overline{K}_{\Psi, \rho}$ satisfies the uniform
history-segment bound $\|u_t\|_{[-r, 0], 2} \le \rho + \|\Psi\|_{[-r, 1], 2}$ for all
$t \in [0, 1]$. -/
theorem norm_retardedSegment_le_of_mem_relClosure {r : ℝ} {hr : 0 < r}
    {Ψ : ContDiffIcc 2 (-r) 1 ℝ} {ρ : ℝ} {u : ContDiffIcc 2 (-r) 1 ℝ}
    (hu : u ∈ relClosure (coneTranslate Ψ (delayZeroCone r)) (delayAffineConeBall hr Ψ ρ))
    (t : Set.Icc (0 : ℝ) 1) :
    ‖retardedSegment hr u t‖ ≤ ρ + ‖Ψ‖ := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · have hemp : delayAffineConeBall hr Ψ ρ = ∅ := by
      rw [delayAffineConeBall_eq_ball_inter_coneTranslate, Metric.ball_eq_empty.mpr hρ,
        Set.empty_inter]
    rw [hemp, relClosure_def, Set.preimage_empty, closure_empty, Set.image_empty] at hu
    exact False.elim hu
  · rw [relClosure_delayAffineConeBall_eq hr Ψ hρ] at hu
    calc ‖retardedSegment hr u t‖ ≤ ‖u‖ := norm_retardedSegment_le hr u t
      _ ≤ ‖u - Ψ‖ + ‖Ψ‖ := norm_le_norm_sub_add u Ψ
      _ ≤ ρ + ‖Ψ‖ := add_le_add_left hu.2 ‖Ψ‖

end DelayConesAndAffineBalls

end Papers.arxiv_2209_04619
