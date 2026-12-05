/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Usman A.
   Khan, Alireza Aghasi, Themistoklis Charalambous, "Distributed Constraint-Coupled Optimization
   over Lossy Networks", arXiv:2208.14116, https://arxiv.org/abs/2208.14116. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Mohammadreza Doostmohammadian, Usman A. Khan, Alireza Aghasi,
  and Themistoklis Charalambous
Title: Distributed Constraint-Coupled Optimization over Lossy Networks
Source: arXiv:2208.14116 (v1), https://arxiv.org/abs/2208.14116
Copyright: Copyright (c) 2022 The Author(s).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode).
The source work is provided without warranties (see Section 5 of the CC BY 4.0 license).
Modifications: Adapted (AI-generated Lean 4 formalization) from arXiv:2208.14116 (v1).
Notice of non-endorsement: Neither the authors nor the licensor endorse this formalization.
-/

public import PaperLib.Combinatorics.SpectralGraph.WeightedRayleigh
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Problem Formulation, Assumptions, and Gradient-Tracking Dynamics

This module formalizes the sum-preserving resource allocation problem $\mathcal{P}_1$ (`eq_dra`),
the local objective assumptions (`ass_lips_strict`, literal vs. repaired), the distributed
nonlinear gradient-tracking dynamics (`eq_sol` / Algorithm 1), uniform $B$-connectivity spectral
bounds (`ass_con`), sector-bounded node and link nonlinearities (`ass_gx` / `eq_boundkK`, literal
vs. repaired), KKT optimality and uniqueness, sublevel compactness, and all-time feasibility from
`arXiv:2208.14116v1` (Sections 2.2 and 3):

1. **Problem $\mathcal{P}_1$ (`eq_dra`)**: `totalObjective`, `IsFeasibleAllocation`, and
   `IsOptimalAllocation`.
2. **Local objective assumptions & convex analysis (`ass_lips_strict`)**:
   `LiteralLocalObjectiveAss`, `RepairedLocalObjectiveAss`, `StronglyConvexObjectiveAss`,
   the sharp global Descent Lemma (`descent_lemma_of_lipschitz_deriv` via Cauchy's mean value
   theorem against $t \mapsto t^2$), KKT optimality (`kkt_iff_optimal`), uniqueness
   (`optimal_unique_of_strictConvex`), strong-convexity coercivity
   (`stronglyConvexObjectiveAss_to_repaired`), and sublevel ball containment
   (`sublevel_ball_of_unique_optimal`).
3. **Gradient-tracking dynamics (`eq_sol`), uniform connectivity (`ass_con`), and nonlinearities
   (`ass_gx`)**: `allocStep`, `allocSeq`, `UniformSpectralBounds`,
   `exists_uniformSpectralBounds_of_finite_range`, `LiteralNonlinearityAss`, `NodeNonlinearityAss`,
   `LinkNonlinearityAss`, `RepairedNonlinearityAss`, Dirichlet pairing identity
   (`sum_mul_pair_odd_eq`), and `all_time_feasibility`.
-/

@[expose] public section

namespace Papers.arxiv_2208_14116

private lemma continuous_sum_fun {V : Type*} (s : Finset V) (g : V → (V → ℝ) → ℝ)
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-! ### 1. Problem Formulation, Local Objectives, Descent Lemma, and KKT -/

section ProblemAndConvexity

/-- Global resource-allocation objective $F(\mathbf{x}) = \sum_{i \in V} f_i(x_i)$ (`Eq. eq_dra`).
-/
def totalObjective {V : Type*} [Fintype V] (f : V → ℝ → ℝ) (x : V → ℝ) : ℝ :=
  ∑ i : V, f i (x i)

@[simp]
theorem totalObjective_apply {V : Type*} [Fintype V] (f : V → ℝ → ℝ) (x : V → ℝ) :
    totalObjective f x = ∑ i : V, f i (x i) :=
  rfl

/-- Sum-preserving feasibility constraint $\sum_{i \in V} x_i = b$ (`Eq. eq_dra`). -/
def IsFeasibleAllocation {V : Type*} [Fintype V] (b : ℝ) (x : V → ℝ) : Prop :=
  ∑ i : V, x i = b

@[simp]
theorem isFeasibleAllocation_iff {V : Type*} [Fintype V] (b : ℝ) (x : V → ℝ) :
    IsFeasibleAllocation b x ↔ ∑ i : V, x i = b :=
  Iff.rfl

/-- Global optimality of `x_star` for Problem $\mathcal{P}_1$ (`Eq. eq_dra`): `x_star` is feasible
and minimizes `totalObjective f` over all feasible allocations. -/
def IsOptimalAllocation {V : Type*} [Fintype V] (f : V → ℝ → ℝ) (b : ℝ)
    (x_star : V → ℝ) : Prop :=
  IsFeasibleAllocation b x_star ∧
    ∀ x : V → ℝ, IsFeasibleAllocation b x → totalObjective f x_star ≤ totalObjective f x

/-- Literal statement of Assumption 1 (`ass_lips_strict`) in `arXiv:2208.14116v1`:
each $f_i : \mathbb{R} \to \mathbb{R}$ is strictly convex and differentiable with locally Lipschitz
derivative satisfying $f_i'(y) - f_i'(x) < 2 u (y - x)$ for $x < y$. As shown in
`Quantization.lean`, this literal condition does not guarantee global existence of an optimizer
$\mathbf{x}^*$. -/
def LiteralLocalObjectiveAss {V : Type*} (f f' : V → ℝ → ℝ) (u : ℝ) : Prop :=
  0 < u ∧
    ∀ i : V, StrictConvexOn ℝ Set.univ (f i) ∧
      (∀ x : ℝ, HasDerivAt (f i) (f' i x) x) ∧
      (∀ x : ℝ, ∃ L r : ℝ, 0 < r ∧
        ∀ y z : ℝ, |y - x| < r → |z - x| < r → |f' i y - f' i z| ≤ L * |y - z|) ∧
      (∀ x y : ℝ, x < y → f' i y - f' i x < 2 * u * (y - x))

/-- Repaired Assumption 1 (`ass_lips_strict`): each $f_i : \mathbb{R} \to \mathbb{R}$ is strictly
convex and differentiable with **globally** $2 u$-Lipschitz derivative
$|f_i'(x) - f_i'(y)| \le 2 u |x - y|$ (needed for the global quadratic upper bound `eq_taylor_2`)
and Problem $\mathcal{P}_1$ admits a global feasible optimizer $\mathbf{x}^*$. -/
def RepairedLocalObjectiveAss {V : Type*} [Fintype V] (f f' : V → ℝ → ℝ) (b u : ℝ) : Prop :=
  0 < u ∧
    (∀ i : V, StrictConvexOn ℝ Set.univ (f i)) ∧
    (∀ i : V, ∀ x : ℝ, HasDerivAt (f i) (f' i x) x) ∧
    (∀ i : V, ∀ x y : ℝ, |f' i x - f' i y| ≤ 2 * u * |x - y|) ∧
    (∃ x_star : V → ℝ, IsOptimalAllocation f b x_star)

/-- Strongly convex variant of Assumption 1 ($2 v \le \partial^2 f_i(x_i) \le 2 u$ with
$0 < v \le u$), matching the strong-convexity invocation in the proof of Theorem 1
(`drop_comm.tex` line 245); implies `RepairedLocalObjectiveAss` via
`stronglyConvexObjectiveAss_to_repaired`. -/
def StronglyConvexObjectiveAss {V : Type*} (f f' : V → ℝ → ℝ) (v u : ℝ) : Prop :=
  0 < v ∧ v ≤ u ∧
    (∀ i : V, ∀ x : ℝ, HasDerivAt (f i) (f' i x) x) ∧
    (∀ i : V, ∀ x y : ℝ, x ≤ y → 2 * v * (y - x) ≤ f' i y - f' i x) ∧
    (∀ i : V, ∀ x y : ℝ, |f' i x - f' i y| ≤ 2 * u * |x - y|)

private lemma hasDerivAt_affine_sub {g g' : ℝ → ℝ}
    (hg : ∀ z : ℝ, HasDerivAt g (g' z) z) (x y t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ g (x + s * (y - x)) - g x - s * g' x * (y - x))
      ((g' (x + t * (y - x)) - g' x) * (y - x)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ x + s * (y - x)) (y - x) t := by
    simpa using (hasDerivAt_id t |>.mul_const (y - x)).const_add x
  have h2 : HasDerivAt (fun s : ℝ ↦ g (x + s * (y - x))) (g' (x + t * (y - x)) * (y - x)) t :=
    (hg (x + t * (y - x))).comp_of_eq t h1 rfl
  have h3 := (h2.sub_const (g x)).sub (((hasDerivAt_id t).mul_const (g' x)).mul_const (y - x))
  exact h3.congr_deriv (by ring)

/-- **Sharp Descent Lemma**: if $g : \mathbb{R} \to \mathbb{R}$ has derivative $g'$ everywhere and
$|g'(x) - g'(y)| \le L |x - y|$, then for all $x, y \in \mathbb{R}$,
$g(y) \le g(x) + g'(x)(y - x) + \frac{L}{2} (y - x)^2$. Proved via Cauchy's mean value theorem
comparing $t \mapsto g(x + t(y - x)) - g(x) - t g'(x)(y - x)$ with $t \mapsto t^2$ on $[0, 1]$. -/
theorem descent_lemma_of_lipschitz_deriv {g g' : ℝ → ℝ}
    (hg : ∀ x : ℝ, HasDerivAt g (g' x) x) {L : ℝ}
    (hlip : ∀ x y : ℝ, |g' x - g' y| ≤ L * |x - y|) (x y : ℝ) :
    g y ≤ g x + g' x * (y - x) + (L / 2) * (y - x) ^ 2 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · let φ : ℝ → ℝ := fun t ↦ g (x + t * (y - x)) - g x - t * g' x * (y - x)
    let ψ : ℝ → ℝ := fun t ↦ t ^ 2
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ ((g' (x + t * (y - x)) - g' x) * (y - x)) t :=
      hasDerivAt_affine_sub hg x y
    have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hφ_deriv t).continuousAt).continuousOn
    have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (2 * t) t := fun t ↦ by
      simpa [ψ] using hasDerivAt_pow 2 t
    have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hψ_deriv t).continuousAt).continuousOn
    obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ
      (fun t ↦ (g' (x + t * (y - x)) - g' x) * (y - x)) (by norm_num : (0 : ℝ) < 1)
      hφ_cont (fun t _ ↦ hφ_deriv t) ψ (fun t ↦ 2 * t) hψ_cont (fun t _ ↦ hψ_deriv t)
    have hc0 : 0 < c := hc.1
    have hc2 : 2 * c ≠ 0 := by linarith
    have hφ1 : φ 1 = g y - g x - g' x * (y - x) := by simp [φ]
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hψ1 : ψ 1 = 1 := by norm_num [ψ]
    have hψ0 : ψ 0 = 0 := by norm_num [ψ]
    rw [hψ1, hψ0, sub_zero, one_mul, hφ1, hφ0, sub_zero] at hratio
    have hdiff_eq : g y - g x - g' x * (y - x) =
        ((g' (x + c * (y - x)) - g' x) * (y - x)) / (2 * c) :=
      (eq_div_iff hc2).mpr hratio.symm
    have hbound : (g' (x + c * (y - x)) - g' x) * (y - x) ≤ c * L * (y - x) ^ 2 := by
      calc (g' (x + c * (y - x)) - g' x) * (y - x)
            ≤ |(g' (x + c * (y - x)) - g' x) * (y - x)| := le_abs_self _
        _ = |g' (x + c * (y - x)) - g' x| * |y - x| := abs_mul _ _
        _ ≤ (L * |(x + c * (y - x)) - x|) * |y - x| :=
              mul_le_mul_of_nonneg_right (hlip _ _) (abs_nonneg _)
        _ = L * (c * |y - x|) * |y - x| := by
              rw [add_sub_cancel_left, abs_mul, abs_of_pos hc0]
        _ = c * L * (|y - x| * |y - x|) := by ring
        _ = c * L * (y - x) ^ 2 := by rw [← sq, sq_abs]
    have hdiv : ((g' (x + c * (y - x)) - g' x) * (y - x)) / (2 * c) ≤ (L / 2) * (y - x) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      calc (g' (x + c * (y - x)) - g' x) * (y - x)
            ≤ c * L * (y - x) ^ 2 := hbound
        _ = (L / 2) * (y - x) ^ 2 * (2 * c) := by ring
    linarith

/-- Strong-convexity quadratic lower bound: if $2 v (b - a) \le g'(b) - g'(a)$ for $a \le b$, then
$g(x) + g'(x)(y - x) + v (y - x)^2 \le g(y)$ for all $x, y \in \mathbb{R}$. -/
theorem strong_convex_lower_of_deriv {g g' : ℝ → ℝ}
    (hg : ∀ x : ℝ, HasDerivAt g (g' x) x) {v : ℝ}
    (hmono : ∀ a b : ℝ, a ≤ b → 2 * v * (b - a) ≤ g' b - g' a) (x y : ℝ) :
    g x + g' x * (y - x) + v * (y - x) ^ 2 ≤ g y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · let φ : ℝ → ℝ := fun t ↦ g (x + t * (y - x)) - g x - t * g' x * (y - x)
    let ψ : ℝ → ℝ := fun t ↦ t ^ 2
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ ((g' (x + t * (y - x)) - g' x) * (y - x)) t :=
      hasDerivAt_affine_sub hg x y
    have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hφ_deriv t).continuousAt).continuousOn
    have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (2 * t) t := fun t ↦ by
      simpa [ψ] using hasDerivAt_pow 2 t
    have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hψ_deriv t).continuousAt).continuousOn
    obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ
      (fun t ↦ (g' (x + t * (y - x)) - g' x) * (y - x)) (by norm_num : (0 : ℝ) < 1)
      hφ_cont (fun t _ ↦ hφ_deriv t) ψ (fun t ↦ 2 * t) hψ_cont (fun t _ ↦ hψ_deriv t)
    have hc0 : 0 < c := hc.1
    have hc2 : 2 * c ≠ 0 := by linarith
    have hφ1 : φ 1 = g y - g x - g' x * (y - x) := by simp [φ]
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hψ1 : ψ 1 = 1 := by norm_num [ψ]
    have hψ0 : ψ 0 = 0 := by norm_num [ψ]
    rw [hψ1, hψ0, sub_zero, one_mul, hφ1, hφ0, sub_zero] at hratio
    have hdiff_eq : g y - g x - g' x * (y - x) =
        ((g' (x + c * (y - x)) - g' x) * (y - x)) / (2 * c) :=
      (eq_div_iff hc2).mpr hratio.symm
    have hlow : 2 * v * c * (y - x) ^ 2 ≤ (g' (x + c * (y - x)) - g' x) * (y - x) := by
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · have hle : x ≤ x + c * (y - x) := by nlinarith
        have hm := hmono x (x + c * (y - x)) hle
        rw [add_sub_cancel_left] at hm
        have hmul := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hlt.le)
        nlinarith
      · have hle : x + c * (y - x) ≤ x := by nlinarith
        have hm := hmono (x + c * (y - x)) x hle
        have hmul := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hgt.le)
        nlinarith
    have hdiv : v * (y - x) ^ 2 ≤ ((g' (x + c * (y - x)) - g' x) * (y - x)) / (2 * c) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith

private lemma convex_tangent_le {g g' : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ g)
    (hg : ∀ x : ℝ, HasDerivAt g (g' x) x) (x y : ℝ) :
    g x + g' x * (y - x) ≤ g y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hlim : Filter.Tendsto (fun t : ℝ ↦ (g (x + t * (y - x)) - g x) / t)
        (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (g' x * (y - x))) := by
      have h1 : HasDerivAt (fun s : ℝ ↦ x + s * (y - x)) (y - x) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ) |>.mul_const (y - x)).const_add x
      have h2 : HasDerivAt (fun s : ℝ ↦ g (x + s * (y - x))) (g' (x + 0 * (y - x)) * (y - x)) 0 :=
        (hg (x + 0 * (y - x))).comp_of_eq (0 : ℝ) h1 rfl
      have h2' : HasDerivAt (fun s : ℝ ↦ g (x + s * (y - x))) (g' x * (y - x)) 0 :=
        h2.congr_deriv (by simp)
      have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp h2').mono_left
        (nhdsWithin_mono 0 fun t (ht : t ∈ Set.Ioo (0 : ℝ) 1) ↦ ht.1.ne')
      simpa [smul_eq_mul, div_eq_inv_mul] using hslope
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioo 0 1),
        (g (x + t * (y - x)) - g x) / t ≤ g y - g x := by
      refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
      rcases Set.mem_Ioo.mp ht with ⟨ht0, ht1⟩
      have hcomb : (1 - t) * x + t * y = x + t * (y - x) := by ring
      have hineq := hconv.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.mpr ht1.le) ht0.le
        (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hineq
      rw [hcomb] at hineq
      rw [div_le_iff₀ ht0]
      linarith
    have hne : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)) :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; simp)
    have hle := le_of_tendsto hlim hev
    linarith

/-- Strict-convexity tangent lower bound: for $x \ne y$, $g(x) + g'(x)(y - x) < g(y)$. -/
theorem strictConvex_tangent_lt {g g' : ℝ → ℝ} (hconv : StrictConvexOn ℝ Set.univ g)
    (hg : ∀ x : ℝ, HasDerivAt g (g' x) x) {x y : ℝ} (hxy : x ≠ y) :
    g x + g' x * (y - x) < g y := by
  let m : ℝ := (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y
  have hle : g x + g' x * (m - x) ≤ g m := convex_tangent_le hconv.convexOn hg x m
  have hlt : g m < (1 / 2 : ℝ) * g x + (1 / 2 : ℝ) * g y := by
    simpa [m, smul_eq_mul] using
      hconv.2 (Set.mem_univ x) (Set.mem_univ y) hxy (by norm_num) (by norm_num) (by norm_num)
  have hm_eq : m - x = (1 / 2 : ℝ) * (y - x) := by dsimp [m]; ring
  rw [hm_eq] at hle
  linarith

/-- **KKT optimality characterization for Problem $\mathcal{P}_1$ (`eq_dra`)**:
under strict convexity and differentiability of each $f_i$, a feasible allocation $\mathbf{x}^*$
is globally optimal iff all partial derivatives $f_i'(x_i^*)$ are equal
($\exists \varphi^* \in \mathbb{R}, \forall i, f_i'(x_i^*) = \varphi^*$). -/
theorem kkt_iff_optimal {V : Type*} [Fintype V] {f f' : V → ℝ → ℝ} {b : ℝ}
    (hconv : ∀ i : V, StrictConvexOn ℝ Set.univ (f i))
    (hderiv : ∀ i : V, ∀ x : ℝ, HasDerivAt (f i) (f' i x) x)
    {x_star : V → ℝ} (hfeas : IsFeasibleAllocation b x_star) :
    IsOptimalAllocation f b x_star ↔ ∃ φ_star : ℝ, ∀ i : V, f' i (x_star i) = φ_star := by
  classical
  refine ⟨fun hopt ↦ ?_, fun ⟨φ_star, hφ⟩ ↦ ⟨hfeas, fun x hx ↦ ?_⟩⟩
  · rcases isEmpty_or_nonempty V with hE | hN
    · exact ⟨0, fun i ↦ hE.elim i⟩
    · obtain ⟨i₀⟩ := hN
      refine ⟨f' i₀ (x_star i₀), fun i ↦ ?_⟩
      by_cases hi : i = i₀
      · subst hi; rfl
      · let γ : ℝ → V → ℝ := fun t j ↦
          if j = i then x_star i + t else if j = i₀ then x_star i₀ - t else x_star j
        have hγ_feas : ∀ t : ℝ, IsFeasibleAllocation b (γ t) := by
          intro t
          rw [isFeasibleAllocation_iff,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ i₀⟩)]
          have hrest : ∑ j ∈ (Finset.univ.erase i).erase i₀, γ t j =
              ∑ j ∈ (Finset.univ.erase i).erase i₀, x_star j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj0 : j ≠ i₀ := (Finset.mem_erase.mp hj).1
            have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [γ, hji, hj0]
          have hfeas_sum : ∑ j : V, x_star j = b := hfeas
          have hsum_star :
              x_star i + (x_star i₀ + ∑ j ∈ (Finset.univ.erase i).erase i₀, x_star j) = b := by
            rw [Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ i₀⟩),
              Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            exact hfeas_sum
          simp [γ, Ne.symm hi, hrest]
          linarith
        let ψ : ℝ → ℝ := fun t ↦ totalObjective f (γ t)
        have hψ_min : IsLocalMin ψ 0 := by
          refine Filter.Eventually.of_forall fun t ↦ ?_
          have h0 : γ 0 = x_star := by
            ext j
            by_cases h1 : j = i
            · subst h1; simp [γ]
            · by_cases h2 : j = i₀
              · subst h2; simp [γ, h1]
              · simp [γ, h1, h2]
          simpa [ψ, h0] using hopt.2 (γ t) (hγ_feas t)
        have hψ_deriv : HasDerivAt ψ (f' i (x_star i) - f' i₀ (x_star i₀)) 0 := by
          have hsum_d :
              HasDerivAt (fun t ↦ ∑ j ∈ Finset.univ, f j (γ t j))
                (∑ j ∈ Finset.univ,
                  if j = i then f' i (x_star i) else if j = i₀ then -f' i₀ (x_star i₀) else 0)
                0 := by
            refine HasDerivAt.fun_sum fun j _ ↦ ?_
            dsimp [γ]
            by_cases h1 : j = i
            · have ha : HasDerivAt (fun t : ℝ ↦ f i (x_star i + t)) (f' i (x_star i) * 1) 0 :=
                (hderiv i (x_star i)).comp_of_eq (0 : ℝ)
                  ((hasDerivAt_id (0 : ℝ)).const_add (x_star i)) (by simp)
              exact (ha.congr_of_eventuallyEq
                (Filter.Eventually.of_forall fun t ↦ by simp [h1])).congr_deriv
                (by simp [h1])
            · by_cases h2 : j = i₀
              · have hs : HasDerivAt (fun t : ℝ ↦ f i₀ (x_star i₀ - t))
                    (f' i₀ (x_star i₀) * (-1)) 0 :=
                  (hderiv i₀ (x_star i₀)).comp_of_eq (0 : ℝ)
                    ((hasDerivAt_id (0 : ℝ)).const_sub (x_star i₀)) (by simp)
                exact (hs.congr_of_eventuallyEq
                  (Filter.Eventually.of_forall fun t ↦ by simp [h2, Ne.symm hi])).congr_deriv
                  (by simp [h2, Ne.symm hi])
              · exact ((hasDerivAt_const (0 : ℝ) (f j (x_star j))).congr_of_eventuallyEq
                  (Filter.Eventually.of_forall fun t ↦ by simp [h1, h2])).congr_deriv
                  (by simp [h1, h2])
          have hsum_val :
              (∑ j ∈ Finset.univ,
                if j = i then f' i (x_star i) else if j = i₀ then -f' i₀ (x_star i₀) else 0) =
              f' i (x_star i) - f' i₀ (x_star i₀) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ i₀⟩)]
            have h0 : ∑ j ∈ (Finset.univ.erase i).erase i₀,
                (if j = i then f' i (x_star i)
                 else if j = i₀ then -f' i₀ (x_star i₀) else 0) = 0 :=
              Finset.sum_eq_zero fun j hj ↦ by
                have hj0 : j ≠ i₀ := (Finset.mem_erase.mp hj).1
                have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
                simp [hji, hj0]
            simp [Ne.symm hi, h0, sub_eq_add_neg]
          exact hsum_val ▸ hsum_d
        exact sub_eq_zero.mp (hψ_min.hasDerivAt_eq_zero hψ_deriv)
  · have hle_term : ∀ i : V, f i (x_star i) + φ_star * (x i - x_star i) ≤ f i (x i) := by
      intro i
      rw [← hφ i]
      exact convex_tangent_le (hconv i).convexOn (hderiv i) (x_star i) (x i)
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hle_term i
    have hx_sum : ∑ i : V, x i = b := hx
    have hxs_sum : ∑ i : V, x_star i = b := hfeas
    have hzero : ∑ i : V, φ_star * (x i - x_star i) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hx_sum, hxs_sum, sub_self, mul_zero]
    simp only [Finset.sum_add_distrib, hzero, add_zero] at hsum
    exact hsum

/-- **Uniqueness of the optimal solution to Problem $\mathcal{P}_1$ (`eq_dra`)**:
if `x₁` and `x₂` are both feasible minimizers under strict convexity and differentiability, then
`x₁ = x₂`. -/
theorem optimal_unique_of_strictConvex {V : Type*} [Fintype V] {f f' : V → ℝ → ℝ} {b : ℝ}
    (hconv : ∀ i : V, StrictConvexOn ℝ Set.univ (f i))
    (hderiv : ∀ i : V, ∀ x : ℝ, HasDerivAt (f i) (f' i x) x)
    {x₁ x₂ : V → ℝ} (h1 : IsOptimalAllocation f b x₁) (h2 : IsOptimalAllocation f b x₂) :
    x₁ = x₂ := by
  by_contra hne
  obtain ⟨φ_star, hφ⟩ := (kkt_iff_optimal hconv hderiv h1.1).mp h1
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hle : ∀ i : V, f i (x₁ i) + φ_star * (x₂ i - x₁ i) ≤ f i (x₂ i) := fun i ↦ by
    rw [← hφ i]
    exact convex_tangent_le (hconv i).convexOn (hderiv i) (x₁ i) (x₂ i)
  have hlt : f i₀ (x₁ i₀) + φ_star * (x₂ i₀ - x₁ i₀) < f i₀ (x₂ i₀) := by
    rw [← hφ i₀]
    exact strictConvex_tangent_lt (hconv i₀) (hderiv i₀) hi₀
  have hsum_lt :
      ∑ i : V, (f i (x₁ i) + φ_star * (x₂ i - x₁ i)) < ∑ i : V, f i (x₂ i) :=
    Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hlt⟩
  have h2_sum : ∑ i : V, x₂ i = b := h2.1
  have h1_sum : ∑ i : V, x₁ i = b := h1.1
  have hzero : ∑ i : V, φ_star * (x₂ i - x₁ i) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, h2_sum, h1_sum, sub_self, mul_zero]
  simp only [Finset.sum_add_distrib, hzero, add_zero] at hsum_lt
  have hopt_le := h2.2 x₁ h1.1
  change ∑ i : V, f i (x₂ i) ≤ ∑ i : V, f i (x₁ i) at hopt_le
  linarith

/-- Strong convexity (`StronglyConvexObjectiveAss`) implies `RepairedLocalObjectiveAss`, including
strict convexity and global existence of a feasible optimizer $\mathbf{x}^*$ whenever the feasible
set is nonempty. -/
theorem stronglyConvexObjectiveAss_to_repaired {V : Type*} [Fintype V] {f f' : V → ℝ → ℝ}
    {b v u : ℝ} (hsc : StronglyConvexObjectiveAss f f' v u)
    (hne_feas : ∃ x₀ : V → ℝ, IsFeasibleAllocation b x₀) :
    RepairedLocalObjectiveAss f f' b u := by
  classical
  rcases hsc with ⟨hv, hvu, hderiv, hmono, hlip⟩
  have hstrict : ∀ i : V, StrictConvexOn ℝ Set.univ (f i) := by
    intro i
    refine ⟨convex_univ, fun x _ y _ hxy a c ha hc hac ↦ ?_⟩
    set m : ℝ := a * x + c * y
    have h1 : f i m + f' i m * (x - m) + v * (x - m) ^ 2 ≤ f i x :=
      strong_convex_lower_of_deriv (hderiv i) (hmono i) m x
    have h2 : f i m + f' i m * (y - m) + v * (y - m) ^ 2 ≤ f i y :=
      strong_convex_lower_of_deriv (hderiv i) (hmono i) m y
    have hmx : x - m = c * (x - y) := by
      calc x - m = (a + c) * x - (a * x + c * y) := by dsimp [m]; rw [hac, one_mul]
        _ = c * (x - y) := by ring
    have hmy : y - m = -a * (x - y) := by
      calc y - m = (a + c) * y - (a * x + c * y) := by dsimp [m]; rw [hac, one_mul]
        _ = -a * (x - y) := by ring
    have hlin : a * (x - m) + c * (y - m) = 0 := by rw [hmx, hmy]; ring
    have hquad_pos : 0 < a * (v * (x - m) ^ 2) + c * (v * (y - m) ^ 2) := by
      rw [hmx, hmy]
      have heq : a * (v * (c * (x - y)) ^ 2) + c * (v * (-a * (x - y)) ^ 2) =
          a * c * v * (x - y) ^ 2 := by
        calc a * (v * (c * (x - y)) ^ 2) + c * (v * (-a * (x - y)) ^ 2)
              = a * c * v * (a + c) * (x - y) ^ 2 := by ring
          _ = a * c * v * (x - y) ^ 2 := by rw [hac, mul_one]
      rw [heq]
      exact mul_pos (mul_pos (mul_pos ha hc) hv) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    have hcomb_eq :
        a * (f i m + f' i m * (x - m) + v * (x - m) ^ 2) +
          c * (f i m + f' i m * (y - m) + v * (y - m) ^ 2) =
        f i m + f' i m * (a * (x - m) + c * (y - m)) +
          (a * (v * (x - m) ^ 2) + c * (v * (y - m) ^ 2)) := by
      linear_combination (f i m) * hac
    have ha1 := mul_le_mul_of_nonneg_left h1 ha.le
    have hc1 := mul_le_mul_of_nonneg_left h2 hc.le
    have hlt : f i m < a * f i x + c * f i y :=
      calc f i m < f i m + f' i m * (a * (x - m) + c * (y - m)) +
              (a * (v * (x - m) ^ 2) + c * (v * (y - m) ^ 2)) := by
            rw [hlin, mul_zero, add_zero]; linarith
        _ = a * (f i m + f' i m * (x - m) + v * (x - m) ^ 2) +
              c * (f i m + f' i m * (y - m) + v * (y - m) ^ 2) := hcomb_eq.symm
        _ ≤ a * f i x + c * f i y := add_le_add ha1 hc1
    simpa [smul_eq_mul, m] using hlt
  refine ⟨lt_of_lt_of_le hv hvu, hstrict, hderiv, hlip, ?_⟩
  rcases isEmpty_or_nonempty V with hE | hN
  · obtain ⟨x₀, hx₀⟩ := hne_feas
    exact ⟨x₀, hx₀, fun x _ ↦ by simp [totalObjective]⟩
  · obtain ⟨x₀, hx₀⟩ := hne_feas
    let slack : ℝ := ∑ i : V, (f' i (x₀ i)) ^ 2 / (2 * v)
    let R : ℝ := Real.sqrt ((2 / v) * (slack + 1)) + 1
    let S : Set (V → ℝ) := {x : V → ℝ | IsFeasibleAllocation b x ∧ ∀ i : V, |x i - x₀ i| ≤ R}
    have hS_closed : IsClosed S := by
      have h1 : IsClosed {x : V → ℝ | ∑ i : V, x i = b} :=
        isClosed_eq
          (continuous_sum_fun Finset.univ (fun i x ↦ x i) fun i _ ↦ continuous_apply i)
          continuous_const
      have h2 : IsClosed {x : V → ℝ | ∀ i : V, |x i - x₀ i| ≤ R} := by
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun i ↦
          isClosed_le (continuous_abs.comp ((continuous_apply i).sub continuous_const))
            continuous_const
      exact h1.inter h2
    have hS_bdd : Bornology.IsBounded S := by
      rw [Metric.isBounded_iff]
      refine ⟨2 * R, fun x hx y hy ↦ ?_⟩
      rw [dist_pi_le_iff (by positivity)]
      intro i
      calc dist (x i) (y i) = |(x i - x₀ i) - (y i - x₀ i)| := by rw [Real.dist_eq]; ring_nf
        _ ≤ |x i - x₀ i| + |y i - x₀ i| := abs_sub _ _
        _ ≤ R + R := add_le_add (hx.2 i) (hy.2 i)
        _ = 2 * R := by ring
    have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
    have hx₀_mem : x₀ ∈ S := ⟨hx₀, fun i ↦ by simp only [sub_self, abs_zero]; positivity⟩
    have hcont : Continuous (totalObjective f) :=
      continuous_sum_fun Finset.univ (fun i x ↦ f i (x i))
        fun i _ ↦ (continuous_iff_continuousAt.mpr fun z ↦ (hderiv i z).continuousAt).comp
          (continuous_apply i)
    obtain ⟨x_star, hx_star_mem, hx_star_min⟩ :=
      hS_compact.exists_isMinOn ⟨x₀, hx₀_mem⟩ hcont.continuousOn
    refine ⟨x_star, hx_star_mem.1, fun x hx ↦ ?_⟩
    by_cases hx_mem : x ∈ S
    · exact hx_star_min hx_mem
    · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : V, R < |x i₀ - x₀ i₀| := by
        by_contra! hall
        exact hx_mem ⟨hx, hall⟩
      have hcs : ∀ i : V,
          f i (x₀ i) - (f' i (x₀ i)) ^ 2 / (2 * v) + (v / 2) * (x i - x₀ i) ^ 2 ≤ f i (x i) := by
        intro i
        have hlow := strong_convex_lower_of_deriv (hderiv i) (hmono i) (x₀ i) (x i)
        have hsq : 0 ≤ (v * (x i - x₀ i) + f' i (x₀ i)) ^ 2 / (2 * v) := by positivity
        have heq : f' i (x₀ i) * (x i - x₀ i) + v * (x i - x₀ i) ^ 2 =
            -(f' i (x₀ i) ^ 2 / (2 * v)) + (v / 2) * (x i - x₀ i) ^ 2 +
              (v * (x i - x₀ i) + f' i (x₀ i)) ^ 2 / (2 * v) := by
          field_simp; ring
        linarith
      have hsum_all :
          totalObjective f x₀ - slack + (v / 2) * ∑ i : V, (x i - x₀ i) ^ 2 ≤
            totalObjective f x := by
        have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcs i
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
        exact hs
      have hR_pos : 0 < R := by dsimp [R]; positivity
      have hR2 : (2 / v) * (slack + 1) < R ^ 2 := by
        have h0 : 0 ≤ (2 / v) * (slack + 1) := by positivity
        have hlt : Real.sqrt ((2 / v) * (slack + 1)) < R := by dsimp [R]; linarith
        calc (2 / v) * (slack + 1) = Real.sqrt ((2 / v) * (slack + 1)) ^ 2 :=
              (Real.sq_sqrt h0).symm
          _ < R ^ 2 := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
      have hsingle : R ^ 2 < ∑ i : V, (x i - x₀ i) ^ 2 := by
        have h1 : R ^ 2 < (x i₀ - x₀ i₀) ^ 2 := by
          rw [← sq_abs (x i₀ - x₀ i₀)]
          exact pow_lt_pow_left₀ hi₀ hR_pos.le two_ne_zero
        exact h1.trans_le (Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i - x₀ i))
          (Finset.mem_univ i₀))
      have hv_term : slack + 1 < (v / 2) * ∑ i : V, (x i - x₀ i) ^ 2 := by
        have hmul : (v / 2) * ((2 / v) * (slack + 1)) < (v / 2) * ∑ i : V, (x i - x₀ i) ^ 2 :=
          mul_lt_mul_of_pos_left (hR2.trans hsingle) (by positivity)
        have heq : (v / 2) * ((2 / v) * (slack + 1)) = slack + 1 := by field_simp
        linarith
      have hx0_opt : totalObjective f x_star ≤ totalObjective f x₀ := hx_star_min hx₀_mem
      linarith

/-- **Sublevel-ball containment for strictly convex objectives**:
if `RepairedLocalObjectiveAss f f' b u` holds and `x_star` is the unique feasible minimizer, then
every sublevel set $\{x : \sum_i x_i = b, F(x) < F(x^*) + \delta\}$ for sufficiently small
$\delta > 0$ lies inside the $\ell^\infty$-ball $\{x : \forall i, |x_i - x_i^*| < r\}$. -/
theorem sublevel_ball_of_unique_optimal {V : Type*} [Fintype V] {f f' : V → ℝ → ℝ} {b u : ℝ}
    (hloc : RepairedLocalObjectiveAss f f' b u) {x_star : V → ℝ}
    (hx_star : IsOptimalAllocation f b x_star) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x : V → ℝ, IsFeasibleAllocation b x →
        totalObjective f x - totalObjective f x_star < δ →
        ∀ i : V, |x i - x_star i| < r := by
  classical
  rcases hloc with ⟨_, hconv, hderiv, _, _⟩
  rcases isEmpty_or_nonempty V with hE | hN
  · exact ⟨1, zero_lt_one, fun _ _ _ i ↦ hE.elim i⟩
  · let S_r : Set (V → ℝ) :=
      {y : V → ℝ | IsFeasibleAllocation b y ∧ (∃ i : V, |y i - x_star i| = r) ∧
        (∀ i : V, |y i - x_star i| ≤ r)}
    by_cases hS_ne : S_r.Nonempty
    · have hS_closed : IsClosed S_r := by
        have h1 : IsClosed {y : V → ℝ | ∑ i : V, y i = b} :=
          isClosed_eq
            (continuous_sum_fun Finset.univ (fun i y ↦ y i) fun i _ ↦ continuous_apply i)
            continuous_const
        have h2 : IsClosed (⋃ i : V, {y : V → ℝ | |y i - x_star i| = r}) :=
          isClosed_iUnion_of_finite fun i ↦
            isClosed_eq (continuous_abs.comp ((continuous_apply i).sub continuous_const))
              continuous_const
        have h3 : IsClosed {y : V → ℝ | ∀ i : V, |y i - x_star i| ≤ r} := by
          rw [Set.ofPred_forall]
          exact isClosed_iInter fun i ↦
            isClosed_le (continuous_abs.comp ((continuous_apply i).sub continuous_const))
              continuous_const
        convert h1.inter (h2.inter h3) using 1
        ext y; simp [S_r]
      have hS_bdd : Bornology.IsBounded S_r := by
        rw [Metric.isBounded_iff]
        refine ⟨2 * r, fun x hx y hy ↦ ?_⟩
        rw [dist_pi_le_iff (by positivity)]
        intro i
        calc dist (x i) (y i) = |(x i - x_star i) - (y i - x_star i)| := by
              rw [Real.dist_eq]; ring_nf
          _ ≤ |x i - x_star i| + |y i - x_star i| := abs_sub _ _
          _ ≤ r + r := add_le_add (hx.2.2 i) (hy.2.2 i)
          _ = 2 * r := by ring
      have hS_compact : IsCompact S_r := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
      have hcont : Continuous (totalObjective f) :=
        continuous_sum_fun Finset.univ (fun i x ↦ f i (x i))
          fun i _ ↦ (continuous_iff_continuousAt.mpr fun z ↦ (hderiv i z).continuousAt).comp
            (continuous_apply i)
      obtain ⟨y_min, hy_mem, hy_min⟩ := hS_compact.exists_isMinOn hS_ne hcont.continuousOn
      have hy_ne : y_min ≠ x_star := by
        obtain ⟨i₀, hi₀⟩ := hy_mem.2.1
        intro heq
        rw [heq, sub_self, abs_zero] at hi₀
        linarith
      have hopt_le : totalObjective f x_star ≤ totalObjective f y_min := hx_star.2 y_min hy_mem.1
      have hopt_ne : totalObjective f x_star ≠ totalObjective f y_min := by
        intro heq
        have hy_opt : IsOptimalAllocation f b y_min :=
          ⟨hy_mem.1, fun x hx ↦ heq ▸ hx_star.2 x hx⟩
        exact hy_ne (optimal_unique_of_strictConvex hconv hderiv hy_opt hx_star)
      set δ : ℝ := totalObjective f y_min - totalObjective f x_star
      have hδ_pos : 0 < δ := sub_pos.mpr (lt_of_le_of_ne hopt_le hopt_ne)
      refine ⟨δ, hδ_pos, fun x hx hsub i ↦ ?_⟩
      by_contra! hge
      let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |x j - x_star j|)
      have hi_le_M : |x i - x_star i| ≤ M :=
        Finset.le_sup' (fun j ↦ |x j - x_star j|) (Finset.mem_univ i)
      have hM_ge : r ≤ M := hge.trans hi_le_M
      have hM_pos : 0 < M := hr.trans_le hM_ge
      obtain ⟨j₀, _, hj₀_eq⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ |x j - x_star j|)
      change M = |x j₀ - x_star j₀| at hj₀_eq
      let t : ℝ := r / M
      have ht_pos : 0 < t := div_pos hr hM_pos
      have ht_le : t ≤ 1 := (div_le_one hM_pos).mpr hM_ge
      let z : V → ℝ := fun j ↦ (1 - t) * x_star j + t * x j
      have hz_feas : IsFeasibleAllocation b z := by
        rw [isFeasibleAllocation_iff]
        have hxs_sum : ∑ j : V, x_star j = b := hx_star.1
        have hx_sum : ∑ j : V, x j = b := hx
        have hsum : ∑ j : V, ((1 - t) * x_star j + t * x j) =
            (1 - t) * ∑ j : V, x_star j + t * ∑ j : V, x j := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [hsum, hxs_sum, hx_sum]
        ring
      have hz_diff : ∀ j : V, z j - x_star j = t * (x j - x_star j) := fun j ↦ by
        dsimp [z]; ring
      have hz_mem : z ∈ S_r := by
        refine ⟨hz_feas, ⟨j₀, ?_⟩, fun j ↦ ?_⟩
        · rw [hz_diff j₀, abs_mul, abs_of_pos ht_pos, ← hj₀_eq]
          dsimp [t]; field_simp
        · rw [hz_diff j, abs_mul, abs_of_pos ht_pos]
          calc t * |x j - x_star j| ≤ t * M :=
                mul_le_mul_of_nonneg_left
                  (Finset.le_sup' (fun k ↦ |x k - x_star k|) (Finset.mem_univ j)) ht_pos.le
            _ = r := by dsimp [t]; field_simp
      have hconv_z : totalObjective f z ≤
          (1 - t) * totalObjective f x_star + t * totalObjective f x := by
        have hterm : ∀ j : V, f j (z j) ≤ (1 - t) * f j (x_star j) + t * f j (x j) := fun j ↦ by
          simpa [z, smul_eq_mul] using (hconv j).convexOn.2 (Set.mem_univ (x_star j))
            (Set.mem_univ (x j)) (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t)
        calc totalObjective f z = ∑ j : V, f j (z j) := rfl
          _ ≤ ∑ j : V, ((1 - t) * f j (x_star j) + t * f j (x j)) :=
                Finset.sum_le_sum fun j _ ↦ hterm j
          _ = (1 - t) * totalObjective f x_star + t * totalObjective f x := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                rfl
      have hy_le_z : totalObjective f y_min ≤ totalObjective f z := hy_min hz_mem
      have hfx_ge : totalObjective f x_star ≤ totalObjective f x := hx_star.2 x hx
      have hcomb_le : (1 - t) * totalObjective f x_star + t * totalObjective f x ≤
          totalObjective f x := by
        nlinarith
      linarith
    · refine ⟨1, zero_lt_one, fun x hx _ i ↦ ?_⟩
      by_contra! hge
      let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |x j - x_star j|)
      have hM_ge : r ≤ M :=
        hge.trans (Finset.le_sup' (fun j ↦ |x j - x_star j|) (Finset.mem_univ i))
      have hM_pos : 0 < M := hr.trans_le hM_ge
      obtain ⟨j₀, _, hj₀_eq⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ |x j - x_star j|)
      change M = |x j₀ - x_star j₀| at hj₀_eq
      let t : ℝ := r / M
      have ht_pos : 0 < t := div_pos hr hM_pos
      let z : V → ℝ := fun j ↦ (1 - t) * x_star j + t * x j
      have hz_feas : IsFeasibleAllocation b z := by
        rw [isFeasibleAllocation_iff]
        have hxs_sum : ∑ j : V, x_star j = b := hx_star.1
        have hx_sum : ∑ j : V, x j = b := hx
        have hsum : ∑ j : V, ((1 - t) * x_star j + t * x j) =
            (1 - t) * ∑ j : V, x_star j + t * ∑ j : V, x j := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [hsum, hxs_sum, hx_sum]
        ring
      have hz_diff : ∀ j : V, z j - x_star j = t * (x j - x_star j) := fun j ↦ by
        dsimp [z]; ring
      refine hS_ne ⟨z, hz_feas, ⟨j₀, ?_⟩, fun j ↦ ?_⟩
      · rw [hz_diff j₀, abs_mul, abs_of_pos ht_pos, ← hj₀_eq]
        dsimp [t]; field_simp
      · rw [hz_diff j, abs_mul, abs_of_pos ht_pos]
        calc t * |x j - x_star j| ≤ t * M :=
              mul_le_mul_of_nonneg_left
                (Finset.le_sup' (fun k ↦ |x k - x_star k|) (Finset.mem_univ j)) ht_pos.le
          _ = r := by dsimp [t]; field_simp

end ProblemAndConvexity

/-! ### 2. Distributed Allocation Dynamics (`eq_sol`), Uniform Connectivity, and Nonlinearities -/

section DynamicsAndAssumptions

/-- Single iteration step of the distributed nonlinear gradient-tracking allocation algorithm
(`Eq. eq_sol` / Algorithm 1):
$$x_i(k + 1) = x_i(k) - \eta \sum_{j \in V} W_{ij} g_n\bigl(g_l(f_i'(x_i(k))) -
g_l(f_j'(x_j(k)))\bigr).$$ -/
def allocStep {V : Type*} [Fintype V] (f' : V → ℝ → ℝ) (W : Matrix V V ℝ)
    (g_n g_l : ℝ → ℝ) (η : ℝ) (x : V → ℝ) : V → ℝ :=
  fun i ↦ x i - η * ∑ j : V, W i j * g_n (g_l (f' i (x i)) - g_l (f' j (x j)))

@[simp]
theorem allocStep_apply {V : Type*} [Fintype V] (f' : V → ℝ → ℝ) (W : Matrix V V ℝ)
    (g_n g_l : ℝ → ℝ) (η : ℝ) (x : V → ℝ) (i : V) :
    allocStep f' W g_n g_l η x i =
      x i - η * ∑ j : V, W i j * g_n (g_l (f' i (x i)) - g_l (f' j (x j))) :=
  rfl

/-- Trajectory `allocSeq f' W_seq g_n g_l η x₀ k` generated by Algorithm 1 (`Eq. eq_sol`) starting
from `x₀` over time-varying weight matrices `W_seq : ℕ → Matrix V V ℝ`. -/
def allocSeq {V : Type*} [Fintype V] (f' : V → ℝ → ℝ) (W_seq : ℕ → Matrix V V ℝ)
    (g_n g_l : ℝ → ℝ) (η : ℝ) (x₀ : V → ℝ) : ℕ → V → ℝ
  | 0 => x₀
  | k + 1 => allocStep f' (W_seq k) g_n g_l η (allocSeq f' W_seq g_n g_l η x₀ k)

@[simp]
theorem allocSeq_zero {V : Type*} [Fintype V] (f' : V → ℝ → ℝ) (W_seq : ℕ → Matrix V V ℝ)
    (g_n g_l : ℝ → ℝ) (η : ℝ) (x₀ : V → ℝ) :
    allocSeq f' W_seq g_n g_l η x₀ 0 = x₀ :=
  rfl

@[simp]
theorem allocSeq_succ {V : Type*} [Fintype V] (f' : V → ℝ → ℝ) (W_seq : ℕ → Matrix V V ℝ)
    (g_n g_l : ℝ → ℝ) (η : ℝ) (x₀ : V → ℝ) (k : ℕ) :
    allocSeq f' W_seq g_n g_l η x₀ (k + 1) =
      allocStep f' (W_seq k) g_n g_l η (allocSeq f' W_seq g_n g_l η x₀ k) :=
  rfl

/-- Uniform $B$-connectivity and spectral bounds (`Assumption 2` / `ass_con` and `Theorem 1`):
each `W_seq k` is entrywise nonnegative and symmetric, and for every starting time `k : ℕ` the
$(B + 1)$-step union weight matrix $W_B(k) = \sum_{s=0}^{B} W_{\mathrm{seq}}(k + s)$ has
algebraic connectivity $\ge \lambda_2 > 0$ and maximum Laplacian eigenvalue $\le \lambda_n$. -/
def UniformSpectralBounds {V : Type*} [Fintype V] (W_seq : ℕ → Matrix V V ℝ)
    (B : ℕ) (lam2 lamn : ℝ) : Prop :=
  0 < lam2 ∧ lam2 ≤ lamn ∧
    (∀ k : ℕ, ∀ i j : V, 0 ≤ W_seq k i j) ∧
    (∀ k : ℕ, (W_seq k).IsSymm) ∧
    (∀ k : ℕ,
      let W_B : Matrix V V ℝ := ∑ s : Fin (B + 1), W_seq (k + s.val)
      lam2 ≤ W_B.algebraicConnectivity ∧ W_B.maxLapEigenvalue ≤ lamn)

/-- On a nontrivial finite agent set `[Nontrivial V]`, if `W_seq` is entrywise nonnegative and
symmetric and the family of $(B + 1)$-step union matrices $\{W_B(k) \mid k \in \mathbb{N}\}$
is finite and every $W_B(k)$ has connected positive-weight support graph, then uniform spectral
bounds `0 < lam2 ≤ lamn` automatically exist. -/
theorem exists_uniformSpectralBounds_of_finite_range {V : Type*} [Fintype V] [Nontrivial V]
    (W_seq : ℕ → Matrix V V ℝ) (B : ℕ)
    (hnonneg : ∀ k : ℕ, ∀ i j : V, 0 ≤ W_seq k i j)
    (hsymm : ∀ k : ℕ, (W_seq k).IsSymm)
    (hfin : (Set.range fun k : ℕ ↦ ∑ s : Fin (B + 1), W_seq (k + s.val)).Finite)
    (hconn : ∀ k : ℕ,
      (∑ s : Fin (B + 1), W_seq (k + s.val)).supportSimpleGraph.Connected) :
    ∃ lam2 lamn : ℝ, UniformSpectralBounds W_seq B lam2 lamn := by
  classical
  let W_B : ℕ → Matrix V V ℝ := fun k ↦ ∑ s : Fin (B + 1), W_seq (k + s.val)
  have hWB_nonneg : ∀ k : ℕ, ∀ i j : V, 0 ≤ W_B k i j := fun k i j ↦ by
    dsimp [W_B]
    rw [Matrix.sum_apply]
    exact Finset.sum_nonneg fun s _ ↦ hnonneg (k + s.val) i j
  have hWB_symm : ∀ k : ℕ, (W_B k).IsSymm := fun k ↦ by
    ext i j
    dsimp [W_B]
    rw [Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun s _ ↦ (hsymm (k + s.val)).apply i j
  let S : Finset (Matrix V V ℝ) := hfin.toFinset
  have hS_ne : S.Nonempty := ⟨W_B 0, hfin.mem_toFinset.mpr ⟨0, rfl⟩⟩
  let L2 : Finset ℝ := S.image Matrix.algebraicConnectivity
  let Ln : Finset ℝ := S.image Matrix.maxLapEigenvalue
  have hL2_ne : L2.Nonempty := hS_ne.image _
  have hLn_ne : Ln.Nonempty := hS_ne.image _
  let lam2 : ℝ := L2.min' hL2_ne
  let lamn : ℝ := Ln.max' hLn_ne
  have hlam2_pos : 0 < lam2 := by
    obtain ⟨M, hMS, hMeq⟩ := Finset.mem_image.mp (Finset.min'_mem L2 hL2_ne)
    obtain ⟨k, rfl⟩ := hfin.mem_toFinset.mp hMS
    change 0 < L2.min' hL2_ne
    rw [← hMeq]
    exact (hWB_symm k).algebraicConnectivity_pos_of_connected (hWB_nonneg k) (hconn k)
  have hlam2_le : ∀ k : ℕ, lam2 ≤ (W_B k).algebraicConnectivity := fun k ↦
    Finset.min'_le L2 _ (Finset.mem_image.mpr ⟨W_B k, hfin.mem_toFinset.mpr ⟨k, rfl⟩, rfl⟩)
  have hlamn_ge : ∀ k : ℕ, (W_B k).maxLapEigenvalue ≤ lamn := fun k ↦
    Finset.le_max' Ln _ (Finset.mem_image.mpr ⟨W_B k, hfin.mem_toFinset.mpr ⟨k, rfl⟩, rfl⟩)
  have h2n : lam2 ≤ lamn := by
    calc lam2 ≤ (W_B 0).algebraicConnectivity := hlam2_le 0
      _ ≤ (W_B 0).maxLapEigenvalue :=
            Matrix.algebraicConnectivity_le_maxLapEigenvalue
              (hWB_nonneg 0) (hWB_symm 0).isWeightBalanced
      _ ≤ lamn := hlamn_ge 0
  exact ⟨lam2, lamn, hlam2_pos, h2n, hnonneg, hsymm, fun k ↦ ⟨hlam2_le k, hlamn_ge k⟩⟩

/-- Literal statement of Assumption 3 (`ass_gx` / `eq_boundkK`) in `arXiv:2208.14116v1`:
`g` is odd, `g 0 = 0`, strongly sign-preserving (`g z * z > 0` for `z ≠ 0`), and sector-bounded
at the origin (`κ ≤ g z / z ≤ K` for `z ≠ 0`). As shown in `Quantization.lean`, applying this
origin-only sector bound to the link nonlinearity $g_l(z_i) - g_l(z_j)$ allows $g_l$ to be
non-injective away from $0$, creating spurious non-optimal equilibria. -/
def LiteralNonlinearityAss (g : ℝ → ℝ) (κ K : ℝ) : Prop :=
  0 < κ ∧ κ ≤ K ∧ (∀ z : ℝ, g (-z) = -g z) ∧ g 0 = 0 ∧
    (∀ z : ℝ, z ≠ 0 → 0 < g z * z) ∧
    (∀ z : ℝ, z ≠ 0 → κ ≤ g z / z ∧ g z / z ≤ K)

/-- Repaired Assumption 3 for the node nonlinearity $g_n : \mathbb{R} \to \mathbb{R}$ (`ass_gx`):
odd, $g_n(0) = 0$, and sector-bounded $\kappa_n \le g_n(w) / w \le \mathcal{K}_n$ for $w \ne 0$
with $0 < \kappa_n \le \mathcal{K}_n$. Because $g_n$ is evaluated on the difference
$w = g_l(z_i) - g_l(z_j)$, a sector bound centered at $0$ suffices. -/
def NodeNonlinearityAss (g_n : ℝ → ℝ) (κ_n K_n : ℝ) : Prop :=
  0 < κ_n ∧ κ_n ≤ K_n ∧ (∀ w : ℝ, g_n (-w) = -g_n w) ∧ g_n 0 = 0 ∧
    (∀ w : ℝ, w ≠ 0 → κ_n ≤ g_n w / w ∧ g_n w / w ≤ K_n)

/-- Repaired Assumption 3 for the link nonlinearity $g_l : \mathbb{R} \to \mathbb{R}$ (`ass_gx`):
odd, $g_l(0) = 0$, and **incrementally** sector-bounded (strongly monotone and Lipschitz):
$$\kappa_l \le \frac{g_l(a) - g_l(b)}{a - b} \le \mathcal{K}_l \quad \forall a \ne b,$$
with $0 < \kappa_l \le \mathcal{K}_l$. -/
def LinkNonlinearityAss (g_l : ℝ → ℝ) (κ_l K_l : ℝ) : Prop :=
  0 < κ_l ∧ κ_l ≤ K_l ∧ (∀ z : ℝ, g_l (-z) = -g_l z) ∧ g_l 0 = 0 ∧
    (∀ a b : ℝ, a ≠ b → κ_l ≤ (g_l a - g_l b) / (a - b) ∧ (g_l a - g_l b) / (a - b) ≤ K_l)

/-- Joint repaired Assumption 3 (`ass_gx`) for `(g_n, g_l)`. -/
def RepairedNonlinearityAss (g_n g_l : ℝ → ℝ) (κ_n K_n κ_l K_l : ℝ) : Prop :=
  NodeNonlinearityAss g_n κ_n K_n ∧ LinkNonlinearityAss g_l κ_l K_l

/-- Skew-symmetric Dirichlet pairing identity (`drop_comm.tex` line 239):
for any symmetric weight matrix $W$, any vectors $z, u : V \to \mathbb{R}$, and any odd function
$g_n$,
$$\sum_{i \in V} z_i \sum_{j \in V} W_{ij} g_n(u_i - u_j) =
  \frac{1}{2} \sum_{i, j \in V} W_{ij} (z_i - z_j) g_n(u_i - u_j).$$ -/
theorem sum_mul_pair_odd_eq {V : Type*} [Fintype V] {W : Matrix V V ℝ} (hsymm : W.IsSymm)
    {g_n : ℝ → ℝ} (hodd : ∀ w : ℝ, g_n (-w) = -g_n w) (z u : V → ℝ) :
    ∑ i : V, z i * ∑ j : V, W i j * g_n (u i - u j) =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, W i j * (z i - z j) * g_n (u i - u j) := by
  have hswap :
      ∑ i : V, z i * ∑ j : V, W i j * g_n (u i - u j) =
        - ∑ i : V, z i * ∑ j : V, W i j * g_n (u j - u i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← neg_sub (u i) (u j), hodd (u i - u j)]
    ring
  have hcomm :
      ∑ i : V, z i * ∑ j : V, W i j * g_n (u j - u i) =
        ∑ i : V, ∑ j : V, W i j * z j * g_n (u i - u j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymm.apply i j]
    ring
  have hsplit :
      ∑ i : V, ∑ j : V, W i j * (z i - z j) * g_n (u i - u j) =
        (∑ i : V, ∑ j : V, W i j * z i * g_n (u i - u j)) -
          (∑ i : V, ∑ j : V, W i j * z j * g_n (u i - u j)) := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
  have hleft :
      ∑ i : V, ∑ j : V, W i j * z i * g_n (u i - u j) =
        ∑ i : V, z i * ∑ j : V, W i j * g_n (u i - u j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

/-- **All-time sum-preserving feasibility (`Section 3`, `all_time_feasibility`)**:
whenever each weight matrix `W_seq k` is symmetric and `g_n` is odd, every iterate
`allocSeq f' W_seq g_n g_l η x₀ k` preserves the total resource sum $\sum_{i \in V} x_i(k) =
\sum_{i \in V} x_i(0)$. -/
theorem all_time_feasibility {V : Type*} [Fintype V] (f' : V → ℝ → ℝ)
    (W_seq : ℕ → Matrix V V ℝ) (hsymm : ∀ k : ℕ, (W_seq k).IsSymm)
    {g_n : ℝ → ℝ} (hodd : ∀ w : ℝ, g_n (-w) = -g_n w) (g_l : ℝ → ℝ) (η : ℝ)
    (x₀ : V → ℝ) (k : ℕ) :
    ∑ i : V, allocSeq f' W_seq g_n g_l η x₀ k i = ∑ i : V, x₀ i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [allocSeq_succ]
    simp_rw [allocStep_apply]
    rw [Finset.sum_sub_distrib]
    have hpair := sum_mul_pair_odd_eq (hsymm k) hodd (fun _ ↦ 1)
      (fun i ↦ g_l (f' i (allocSeq f' W_seq g_n g_l η x₀ k i)))
    have hzero :
        ∑ i : V, η * ∑ j : V, W_seq k i j *
          g_n (g_l (f' i (allocSeq f' W_seq g_n g_l η x₀ k i)) -
            g_l (f' j (allocSeq f' W_seq g_n g_l η x₀ k j))) = 0 := by
      rw [← Finset.mul_sum]
      have h1 :
          ∑ i : V, ∑ j : V, W_seq k i j *
            g_n (g_l (f' i (allocSeq f' W_seq g_n g_l η x₀ k i)) -
              g_l (f' j (allocSeq f' W_seq g_n g_l η x₀ k j))) = 0 := by
        simpa using hpair
      rw [h1, mul_zero]
    rw [hzero, sub_zero, ih]

end DynamicsAndAssumptions

end Papers.arxiv_2208_14116
