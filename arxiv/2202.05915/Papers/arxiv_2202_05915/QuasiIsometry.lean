module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Thompson, Davin Hemmila, "Collapsing
   Maps and Quasi-Isometries", arXiv:2202.05915, https://arxiv.org/abs/2202.05915. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05915.CollapsingMap

import Mathlib.Tactic

/-!
# Collapsing Maps as Quasi-Isometries (Section 2 and Section 3)

This module formalizes Section 2 and the open conjectures of Section 3 of Thompson and Hemmila,
*Collapsing Maps and Quasi-Isometries* (`arXiv:2202.05915`), together with sharpness
counterexamples for two intermediate inequalities in the source preprint:

1. **Ratio and Lipschitz bound on the retract (Lemma 2.1)**:
   - `CollapsingSpace.collapsedDist_le_pathLipschitz_mul_on_retractSet`: for all $x, y \in T$,
     $\rho_\phi([x], [y]) \le L \, d(x, y)$.
   - `CollapsingSpace.collapsedDist_div_le_on_retractSet`: for distinct $x, y \in T$,
     $\rho_\phi([x], [y]) / d(x, y) \le L$.
2. **Fiber displacement bound on $S$ (Lemma 2.2)**:
   - `CollapsingSpace.dist_retract_pair_le`: for $x, y \in S$,
     $d(x', y') \le b^2 d(x, y) + (b(b + 1) f + (b + 1) c)$ (specializing at $(b, c) = (1, 0)$
     to $d(x', y') \le d(x, y) + 2f$ in `CollapsingSpace.dist_retract_pair_le_of_metric`).
   - `not_paper_lemma_fiber_bound`: counterexample on $\mathbb{R}$ showing that omitting the
     $b f$ term (writing $b^2 f + b c + c$) fails even for $b = 1, c = 0$.
3. **Upper and lower quasi-isometry bounds (Lemmas 2.3, 2.4, 2.5, 2.6)**:
   - `CollapsingSpace.collapsedDist_le_on_collapseSet` (and its split forms
     `collapsedDist_le_on_collapseSet_of_ge_fiberBound` for Lemma 2.3 and
     `collapsedDist_le_on_collapseSet_of_lt_fiberBound` for Lemma 2.4).
   - `CollapsingSpace.exists_collapsedDist_upper_bound` (Lemma 2.5) and
     `CollapsingSpace.exists_collapsedDist_lower_bound` (Lemma 2.6).
   - `not_paper_lemma_lower_drop_n`: counterexample on $\mathbb{R}$ showing that dropping
     $d(x', y')$ in the proof of Lemma 2.6 yields the false bound $d(x, y)/K - C \le r_x + r_y$.
4. **Main Theorems (Section 2)**:
   - `CollapsingSpace.exists_isSurjDistQuasiIsometry_collapsingMap` and
     `CollapsingSpace.exists_isDistQuasiIsometry_collapsingMap` (Theorem 2 / Intro Theorem).
   - `CollapsingSpace.exists_isBCMetric_collapsedDist` (Corollary 2.1) and its $c = 0, f = 0$
     $b$-metric specialization `CollapsingSpace.exists_isBMetric_collapsedDist_of_zero`.

## Main declarations

- `CollapsingSpace.collapsedDist_le_pathLipschitz_mul_on_retractSet`,
  `CollapsingSpace.collapsedDist_div_le_on_retractSet`.
- `CollapsingSpace.dist_retract_pair_le`, `CollapsingSpace.dist_retract_pair_le_of_metric`.
- `CollapsingSpace.collapsedDist_le_on_collapseSet`,
  `CollapsingSpace.exists_collapsedDist_upper_bound`,
  `CollapsingSpace.exists_collapsedDist_lower_bound`.
- `CollapsingSpace.exists_isSurjDistQuasiIsometry_collapsingMap`,
  `CollapsingSpace.exists_isDistQuasiIsometry_collapsingMap`,
  `CollapsingSpace.exists_isBCMetric_collapsedDist`.
- `not_paper_lemma_fiber_bound`, `not_paper_lemma_lower_drop_n`.
-/

@[expose] public section

namespace Papers.arxiv_2202_05915

namespace CollapsingSpace

variable {X : Type*} {b c : ℝ} {d : X → X → ℝ} (C : CollapsingSpace X d)

/-! ### Lemma 2.1: Ratio and Lipschitz Bound on the Retract $T$ -/

/-- **Lemma 2.1 (Lipschitz form)**: for all $x, y \in T$, the collapsed distance satisfies
$\rho_\phi([x], [y]) \le L \, d(x, y)$. -/
theorem collapsedDist_le_pathLipschitz_mul_on_retractSet (hd : IsBCMetric b c d)
    {x y : X} (hx : x ∈ C.retractSet) (hy : y ∈ C.retractSet) :
    C.collapsedDist hd.isSemimetric (C.collapsingMap x) (C.collapsingMap y) ≤
      C.pathLipschitz * d x y := by
  have hxS : x ∈ C.collapseSet := C.retractSet_subset hx
  have hyS : y ∈ C.collapseSet := C.retractSet_subset hy
  rw [C.collapsedDist_of_mem_of_mem hd.isSemimetric hxS hyS]
  have hle := C.pathDist_le (C.rep x) (C.rep y)
  rwa [C.rep_val_of_mem_retractSet hd.isSemimetric hx,
    C.rep_val_of_mem_retractSet hd.isSemimetric hy] at hle

/-- **Lemma 2.1 (Ratio form)**: there exists $K_L \ge 0$ (namely $K_L = L$) such that for all
distinct $x, y \in T$, $\rho_\phi([x], [y]) / d(x, y) \le K_L$. -/
theorem collapsedDist_div_le_on_retractSet (hd : IsBCMetric b c d) :
    ∃ K_L : ℝ, 0 ≤ K_L ∧ ∀ x ∈ C.retractSet, ∀ y ∈ C.retractSet, x ≠ y →
      C.collapsedDist hd.isSemimetric (C.collapsingMap x) (C.collapsingMap y) / d x y ≤ K_L := by
  refine ⟨C.pathLipschitz, C.pathLipschitz_nonneg, fun x hx y hy hxy ↦ ?_⟩
  have hd_pos : 0 < d x y :=
    lt_of_le_of_ne (hd.nonneg x y) (Ne.symm (mt hd.eq_zero_iff.mp hxy))
  exact (div_le_iff₀ hd_pos).mpr
    (C.collapsedDist_le_pathLipschitz_mul_on_retractSet hd hx hy)

/-! ### Lemma 2.2: Fiber-Displacement Bound on $S$ -/

/-- **Lemma 2.2**: for all $x, y \in S$ with fiber representatives $x' = \pi(x)$ and $y' = \pi(y)$,
$d(x', y') \le b^2 d(x, y) + (b(b + 1) f + (b + 1) c)$. -/
theorem dist_retract_pair_le (hd : IsBCMetric b c d)
    {x y : X} (hx : x ∈ C.collapseSet) (hy : y ∈ C.collapseSet) :
    d (C.retract ⟨x, hx⟩).1 (C.retract ⟨y, hy⟩).1 ≤
      b ^ 2 * d x y + (b * (b + 1) * C.fiberBound + (b + 1) * c) := by
  have hb0 : 0 ≤ b := hd.b_pos.le
  have hyy' : d y (C.retract ⟨y, hy⟩).1 ≤ C.fiberBound := C.dist_retract_le ⟨y, hy⟩
  have hxx' : d (C.retract ⟨x, hx⟩).1 x ≤ C.fiberBound := by
    rw [hd.symm]
    exact C.dist_retract_le ⟨x, hx⟩
  have hstep1 : d x (C.retract ⟨y, hy⟩).1 ≤ b * d x y + b * C.fiberBound + c := by
    have ht := hd.triangle x y (C.retract ⟨y, hy⟩).1
    have hmul : b * (d x y + d y (C.retract ⟨y, hy⟩).1) ≤ b * (d x y + C.fiberBound) :=
      mul_le_mul_of_nonneg_left (by linarith) hb0
    linarith
  have hstep2 :
      d (C.retract ⟨x, hx⟩).1 (C.retract ⟨y, hy⟩).1 ≤
        b * (C.fiberBound + (b * d x y + b * C.fiberBound + c)) + c := by
    have ht := hd.triangle (C.retract ⟨x, hx⟩).1 x (C.retract ⟨y, hy⟩).1
    have hmul :
        b * (d (C.retract ⟨x, hx⟩).1 x + d x (C.retract ⟨y, hy⟩).1) ≤
          b * (C.fiberBound + (b * d x y + b * C.fiberBound + c)) :=
      mul_le_mul_of_nonneg_left (by linarith) hb0
    linarith
  have hid :
      b * (C.fiberBound + (b * d x y + b * C.fiberBound + c)) + c =
        b ^ 2 * d x y + (b * (b + 1) * C.fiberBound + (b + 1) * c) := by ring
  linarith

/-- Metric-space specialization ($b = 1$, $c = 0$) of Lemma 2.2:
$d(x', y') \le d(x, y) + 2f$ for all $x, y \in S$. -/
theorem dist_retract_pair_le_of_metric (hd : IsBCMetric 1 0 d)
    {x y : X} (hx : x ∈ C.collapseSet) (hy : y ∈ C.collapseSet) :
    d (C.retract ⟨x, hx⟩).1 (C.retract ⟨y, hy⟩).1 ≤ d x y + 2 * C.fiberBound := by
  have h := C.dist_retract_pair_le hd hx hy
  linarith

/-! ### Lemmas 2.3 and 2.4: Upper Quasi-Isometry Bound on $S$ -/

/-- **Unified Lemma 2.3 / 2.4**: for all $x, y \in S$,
$\rho_\phi([x], [y]) \le b^2 L \, d(x, y) + L (b(b + 1) f + (b + 1) c)$. -/
theorem collapsedDist_le_on_collapseSet (hd : IsBCMetric b c d) :
    ∃ K C₀ : ℝ, 0 ≤ K ∧ 0 ≤ C₀ ∧ ∀ x ∈ C.collapseSet, ∀ y ∈ C.collapseSet,
      C.collapsedDist hd.isSemimetric (C.collapsingMap x) (C.collapsingMap y) ≤ K * d x y + C₀ := by
  have hb0 : 0 ≤ b := hd.b_pos.le
  have hc0 : 0 ≤ c := hd.c_nonneg
  have hf0 : 0 ≤ C.fiberBound := C.fiberBound_nonneg
  have hL0 : 0 ≤ C.pathLipschitz := C.pathLipschitz_nonneg
  refine ⟨b ^ 2 * C.pathLipschitz,
    C.pathLipschitz * (b * (b + 1) * C.fiberBound + (b + 1) * c),
    by positivity, by positivity, fun x hx y hy ↦ ?_⟩
  rw [C.collapsedDist_of_mem_of_mem hd.isSemimetric hx hy,
    C.rep_of_mem hd.isSemimetric hx, C.rep_of_mem hd.isSemimetric hy]
  have hp := C.pathDist_le (C.retract ⟨x, hx⟩) (C.retract ⟨y, hy⟩)
  have hfib := C.dist_retract_pair_le hd hx hy
  have hmul := mul_le_mul_of_nonneg_left hfib hL0
  have hid :
      C.pathLipschitz * (b ^ 2 * d x y + (b * (b + 1) * C.fiberBound + (b + 1) * c)) =
        b ^ 2 * C.pathLipschitz * d x y +
          C.pathLipschitz * (b * (b + 1) * C.fiberBound + (b + 1) * c) := by ring
  linarith

/-- **Lemma 2.3**: upper bound on $S$ for points with $d(x, y) \ge f$. -/
theorem collapsedDist_le_on_collapseSet_of_ge_fiberBound (hd : IsBCMetric b c d) :
    ∃ K C₀ : ℝ, 0 ≤ K ∧ 0 ≤ C₀ ∧ ∀ x ∈ C.collapseSet, ∀ y ∈ C.collapseSet,
      C.fiberBound ≤ d x y →
        C.collapsedDist hd.isSemimetric (C.collapsingMap x) (C.collapsingMap y) ≤
          K * d x y + C₀ := by
  obtain ⟨K, C₀, hK, hC₀, h⟩ := C.collapsedDist_le_on_collapseSet hd
  exact ⟨K, C₀, hK, hC₀, fun x hx y hy _ ↦ h x hx y hy⟩

/-- **Lemma 2.4**: upper bound on $S$ for points with $d(x, y) < f$. -/
theorem collapsedDist_le_on_collapseSet_of_lt_fiberBound (hd : IsBCMetric b c d) :
    ∃ K C₀ : ℝ, 0 ≤ K ∧ 0 ≤ C₀ ∧ ∀ x ∈ C.collapseSet, ∀ y ∈ C.collapseSet,
      d x y < C.fiberBound →
        C.collapsedDist hd.isSemimetric (C.collapsingMap x) (C.collapsingMap y) ≤
          K * d x y + C₀ := by
  obtain ⟨K, C₀, hK, hC₀, h⟩ := C.collapsedDist_le_on_collapseSet hd
  exact ⟨K, C₀, hK, hC₀, fun x hx y hy _ ↦ h x hx y hy⟩

/-! ### Lemma 2.5 and Lemma 2.6: Global Upper and Lower Quasi-Isometry Bounds on $X$ -/

/-- Auxiliary bound on $d(x', y')$ for any $x, y \in X$ in the vicinity of $S$
($r_x + r_y < d(x, y)$). -/
private lemma dist_rep_pair_le_of_vicinity (hd : IsBCMetric b c d) {x y : X}
    (hvic : C.distToSet x + C.distToSet y < d x y) :
    d (C.rep x).1 (C.rep y).1 ≤
      2 * b ^ 4 * d x y + b * (b + 1) * C.fiberBound + (b ^ 2 + 1) * (b + 1) * c := by
  have hb1 : 1 ≤ b := hd.one_le
  have hb0 : 0 ≤ b := hd.b_pos.le
  have hc0 : 0 ≤ c := hd.c_nonneg
  have hrx : 0 ≤ C.distToSet x := C.distToSet_nonneg x
  have hry : 0 ≤ C.distToSet y := C.distToSet_nonneg y
  have hx_xs : d (C.projS x).1 x = C.distToSet x := by
    rw [hd.symm]
    exact C.dist_projS x
  have hy_ys : d y (C.projS y).1 = C.distToSet y := C.dist_projS y
  have h_x_ys : d x (C.projS y).1 ≤ b * d x y + b * C.distToSet y + c := by
    have ht := hd.triangle x y (C.projS y).1
    have hmul : b * (d x y + d y (C.projS y).1) ≤ b * (d x y + C.distToSet y) :=
      mul_le_mul_of_nonneg_left (by linarith) hb0
    linarith
  have h_xs_ys :
      d (C.projS x).1 (C.projS y).1 ≤
        b ^ 2 * d x y + b * C.distToSet x + b ^ 2 * C.distToSet y + (b + 1) * c := by
    have ht := hd.triangle (C.projS x).1 x (C.projS y).1
    have hmul :
        b * (d (C.projS x).1 x + d x (C.projS y).1) ≤
          b * (C.distToSet x + (b * d x y + b * C.distToSet y + c)) :=
      mul_le_mul_of_nonneg_left (by linarith) hb0
    have hid :
        b * (C.distToSet x + (b * d x y + b * C.distToSet y + c)) + c =
          b ^ 2 * d x y + b * C.distToSet x + b ^ 2 * C.distToSet y + (b + 1) * c := by ring
    linarith
  have hb_le_b2 : b ≤ b ^ 2 := by nlinarith
  have hr_bound : b * C.distToSet x + b ^ 2 * C.distToSet y ≤ b ^ 2 * d x y := by
    have h1 : b * C.distToSet x ≤ b ^ 2 * C.distToSet x :=
      mul_le_mul_of_nonneg_right hb_le_b2 hrx
    have h2 : b ^ 2 * (C.distToSet x + C.distToSet y) ≤ b ^ 2 * d x y :=
      mul_le_mul_of_nonneg_left hvic.le (sq_nonneg b)
    linarith
  have h_xs_ys_d : d (C.projS x).1 (C.projS y).1 ≤ 2 * b ^ 2 * d x y + (b + 1) * c := by
    linarith
  have h_rep_fib := C.dist_retract_pair_le hd (C.projS x).2 (C.projS y).2
  have hmul :
      b ^ 2 * d (C.projS x).1 (C.projS y).1 ≤ b ^ 2 * (2 * b ^ 2 * d x y + (b + 1) * c) :=
    mul_le_mul_of_nonneg_left h_xs_ys_d (sq_nonneg b)
  have hid :
      b ^ 2 * (2 * b ^ 2 * d x y + (b + 1) * c) +
          (b * (b + 1) * C.fiberBound + (b + 1) * c) =
        2 * b ^ 4 * d x y + b * (b + 1) * C.fiberBound + (b ^ 2 + 1) * (b + 1) * c := by ring
  change d (C.retract (C.projS x)).1 (C.retract (C.projS y)).1 ≤ _
  linarith

/-- **Lemma 2.5**: there exist constants $K \ge 1$ and $C_0 \ge 0$ such that
$\rho_\phi([x], [y]) \le K \, d(x, y) + C_0$ for all $x, y \in X$. -/
theorem exists_collapsedDist_upper_bound (hd : IsBCMetric b c d) :
    ∃ K C₀ : ℝ, 1 ≤ K ∧ 0 ≤ C₀ ∧ ∀ x y : X,
      C.collapsedDist hd.isSemimetric (C.collapsingMap x) (C.collapsingMap y) ≤ K * d x y + C₀ := by
  have hb0 : 0 ≤ b := hd.b_pos.le
  have hc0 : 0 ≤ c := hd.c_nonneg
  have hf0 : 0 ≤ C.fiberBound := C.fiberBound_nonneg
  have hL0 : 0 ≤ C.pathLipschitz := C.pathLipschitz_nonneg
  let K : ℝ := 2 * C.pathLipschitz * b ^ 4 + 1
  let C₀ : ℝ :=
    C.pathLipschitz * (b * (b + 1) * C.fiberBound + (b ^ 2 + 1) * (b + 1) * c)
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 2 * C.pathLipschitz * b ^ 4 := by positivity
    linarith
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨K, C₀, hK1, hC₀, fun x y ↦ ?_⟩
  by_cases hvic : d x y ≤ C.distToSet x + C.distToSet y
  · rw [C.collapsedDist_eq_of_le hd.isSemimetric hvic]
    have hd_nn : 0 ≤ d x y := hd.nonneg x y
    have hmul : 1 * d x y ≤ K * d x y := mul_le_mul_of_nonneg_right hK1 hd_nn
    linarith
  · push Not at hvic
    rw [C.collapsedDist_eq_of_lt hd.isSemimetric hvic]
    have hp := C.pathDist_le (C.rep x) (C.rep y)
    have hrep := C.dist_rep_pair_le_of_vicinity hd hvic
    have hmul := mul_le_mul_of_nonneg_left hrep hL0
    have hid :
        C.pathLipschitz *
            (2 * b ^ 4 * d x y + b * (b + 1) * C.fiberBound + (b ^ 2 + 1) * (b + 1) * c) +
          (C.distToSet x + C.distToSet y) ≤ K * d x y + C₀ := by
      have hexp :
          C.pathLipschitz *
              (2 * b ^ 4 * d x y + b * (b + 1) * C.fiberBound + (b ^ 2 + 1) * (b + 1) * c) =
            2 * C.pathLipschitz * b ^ 4 * d x y + C₀ := by
        dsimp only [C₀]
        ring
      dsimp only [K]
      linarith
    linarith

/-- **Lemma 2.6**: there exist constants $K \ge 1$ and $C_0 \ge 0$ such that
$d(x, y) / K - C_0 \le \rho_\phi([x], [y])$ for all $x, y \in X$. -/
theorem exists_collapsedDist_lower_bound (hd : IsBCMetric b c d) :
    ∃ K C₀ : ℝ, 1 ≤ K ∧ 0 ≤ C₀ ∧ ∀ x y : X,
      d x y / K - C₀ ≤ C.collapsedDist hd.isSemimetric (C.collapsingMap x) (C.collapsingMap y) := by
  have hb1 : 1 ≤ b := hd.one_le
  have hb0 : 0 ≤ b := hd.b_pos.le
  have hc0 : 0 ≤ c := hd.c_nonneg
  have hf0 : 0 ≤ C.fiberBound := C.fiberBound_nonneg
  let K : ℝ := b ^ 3
  let C₀ : ℝ := (b ^ 2 * (b + 1) * C.fiberBound + (b + 1) ^ 2 * c) / b ^ 3
  have hK1 : 1 ≤ K := one_le_pow₀ hb1
  have hKpos : 0 < K := zero_lt_one.trans_le hK1
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨K, C₀, hK1, hC₀, fun x y ↦ ?_⟩
  by_cases hvic : d x y ≤ C.distToSet x + C.distToSet y
  · rw [C.collapsedDist_eq_of_le hd.isSemimetric hvic]
    have hd_nn : 0 ≤ d x y := hd.nonneg x y
    have hdiv : d x y / K ≤ d x y := div_le_self hd_nn hK1
    linarith
  · push Not at hvic
    rw [C.collapsedDist_eq_of_lt hd.isSemimetric hvic]
    have hx_rep : d x (C.rep x).1 ≤ b * (C.distToSet x + C.fiberBound) + c := by
      have ht := hd.triangle x (C.projS x).1 (C.rep x).1
      have h1 : d x (C.projS x).1 = C.distToSet x := C.dist_projS x
      have h2 : d (C.projS x).1 (C.rep x).1 ≤ C.fiberBound := C.dist_projS_rep_le x
      have hmul :
          b * (d x (C.projS x).1 + d (C.projS x).1 (C.rep x).1) ≤
            b * (C.distToSet x + C.fiberBound) :=
        mul_le_mul_of_nonneg_left (by linarith) hb0
      linarith
    have hy_rep : d (C.rep y).1 y ≤ b * (C.fiberBound + C.distToSet y) + c := by
      have ht := hd.triangle (C.rep y).1 (C.projS y).1 y
      have h1 : d (C.rep y).1 (C.projS y).1 ≤ C.fiberBound := by
        rw [hd.symm]
        exact C.dist_projS_rep_le y
      have h2 : d (C.projS y).1 y = C.distToSet y := by
        rw [hd.symm]
        exact C.dist_projS y
      have hmul :
          b * (d (C.rep y).1 (C.projS y).1 + d (C.projS y).1 y) ≤
            b * (C.fiberBound + C.distToSet y) :=
        mul_le_mul_of_nonneg_left (by linarith) hb0
      linarith
    have h_rep_y : d (C.rep x).1 y ≤ b * (d (C.rep x).1 (C.rep y).1 + d (C.rep y).1 y) + c :=
      hd.triangle (C.rep x).1 (C.rep y).1 y
    have h_xy :
        d x y ≤
          b ^ 2 * C.distToSet x + b ^ 3 * C.distToSet y + b ^ 2 * d (C.rep x).1 (C.rep y).1 +
            (b ^ 2 * (b + 1) * C.fiberBound + (b + 1) ^ 2 * c) := by
      have ht := hd.triangle x (C.rep x).1 y
      have hmul1 :
          b * (d (C.rep x).1 (C.rep y).1 + d (C.rep y).1 y) ≤
            b * (d (C.rep x).1 (C.rep y).1 + (b * (C.fiberBound + C.distToSet y) + c)) :=
        mul_le_mul_of_nonneg_left (by linarith) hb0
      have hmul2 :
          b * (d x (C.rep x).1 + d (C.rep x).1 y) ≤
            b * ((b * (C.distToSet x + C.fiberBound) + c) +
              (b * (d (C.rep x).1 (C.rep y).1 + (b * (C.fiberBound + C.distToSet y) + c)) + c)) :=
        mul_le_mul_of_nonneg_left (by linarith) hb0
      have hid :
          b * ((b * (C.distToSet x + C.fiberBound) + c) +
              (b * (d (C.rep x).1 (C.rep y).1 +
                (b * (C.fiberBound + C.distToSet y) + c)) + c)) + c =
            b ^ 2 * C.distToSet x + b ^ 3 * C.distToSet y + b ^ 2 * d (C.rep x).1 (C.rep y).1 +
              (b ^ 2 * (b + 1) * C.fiberBound + (b + 1) ^ 2 * c) := by ring
      linarith
    have hrx : 0 ≤ C.distToSet x := C.distToSet_nonneg x
    have hry : 0 ≤ C.distToSet y := C.distToSet_nonneg y
    have hrep_nn : 0 ≤ d (C.rep x).1 (C.rep y).1 := hd.nonneg _ _
    have hb2_le_b3 : b ^ 2 ≤ b ^ 3 := by nlinarith
    have h_dom :
        b ^ 2 * C.distToSet x + b ^ 3 * C.distToSet y + b ^ 2 * d (C.rep x).1 (C.rep y).1 ≤
          b ^ 3 * (C.distToSet x + C.distToSet y + d (C.rep x).1 (C.rep y).1) := by
      have h1 : b ^ 2 * C.distToSet x ≤ b ^ 3 * C.distToSet x :=
        mul_le_mul_of_nonneg_right hb2_le_b3 hrx
      have h2 : b ^ 2 * d (C.rep x).1 (C.rep y).1 ≤ b ^ 3 * d (C.rep x).1 (C.rep y).1 :=
        mul_le_mul_of_nonneg_right hb2_le_b3 hrep_nn
      linarith
    have h_path : d (C.rep x).1 (C.rep y).1 ≤ C.pathDist (C.rep x) (C.rep y) :=
      C.dist_le_pathDist (C.rep x) (C.rep y)
    have h_mul_path :
        b ^ 3 * (C.distToSet x + C.distToSet y + d (C.rep x).1 (C.rep y).1) ≤
          b ^ 3 * (C.pathDist (C.rep x) (C.rep y) + C.distToSet x + C.distToSet y) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h_total :
        d x y ≤
          K * (C.pathDist (C.rep x) (C.rep y) + C.distToSet x + C.distToSet y) +
            (b ^ 2 * (b + 1) * C.fiberBound + (b + 1) ^ 2 * c) := by
      dsimp only [K]
      linarith
    have hdiv :
        d x y / K ≤
          (K * (C.pathDist (C.rep x) (C.rep y) + C.distToSet x + C.distToSet y) +
            (b ^ 2 * (b + 1) * C.fiberBound + (b + 1) ^ 2 * c)) / K :=
      div_le_div_of_nonneg_right h_total hKpos.le
    have hdiv_simp :
        (K * (C.pathDist (C.rep x) (C.rep y) + C.distToSet x + C.distToSet y) +
          (b ^ 2 * (b + 1) * C.fiberBound + (b + 1) ^ 2 * c)) / K =
          (C.pathDist (C.rep x) (C.rep y) + C.distToSet x + C.distToSet y) + C₀ := by
      dsimp only [C₀, K]
      rw [add_div, mul_div_cancel_left₀ _ hKpos.ne']
    linarith

/-! ### Theorem 2 and Corollary 2.1: Collapsing Maps are Quasi-Isometries -/

/-- **Theorem 2 (and Introductory Theorem)**: if $(X, d)$ is a $(b, c)$-metric space and
$\phi : X \to X^*$ is a collapsing map, then there exist constants $K \ge 1$ and $C_0 \ge 0$ such
that $\phi$ is a surjective $(K, C_0)$-quasi-isometry between $(X, d)$ and $(X^*, \rho_\phi)$. -/
theorem exists_isSurjDistQuasiIsometry_collapsingMap (hd : IsBCMetric b c d) :
    ∃ K C₀ : ℝ,
      IsSurjDistQuasiIsometry K C₀ d (C.collapsedDist hd.isSemimetric) C.collapsingMap := by
  obtain ⟨K₁, C₁, hK₁, hC₁, hup⟩ := C.exists_collapsedDist_upper_bound hd
  obtain ⟨K₂, C₂, hK₂, hC₂, hlo⟩ := C.exists_collapsedDist_lower_bound hd
  let K : ℝ := max K₁ K₂
  let C₀ : ℝ := max C₁ C₂
  have hK_ge1 : 1 ≤ K := hK₁.trans (le_max_left K₁ K₂)
  have hK₁_le : K₁ ≤ K := le_max_left K₁ K₂
  have hK₂_le : K₂ ≤ K := le_max_right K₁ K₂
  have hK₂_pos : 0 < K₂ := zero_lt_one.trans_le hK₂
  have hC₀_nn : 0 ≤ C₀ := hC₁.trans (le_max_left C₁ C₂)
  have hC₁_le : C₁ ≤ C₀ := le_max_left C₁ C₂
  have hC₂_le : C₂ ≤ C₀ := le_max_right C₁ C₂
  refine ⟨K, C₀, ⟨hK_ge1, hC₀_nn, fun x y ↦ ?_⟩, C.surjective_collapsingMap⟩
  have hd_nn : 0 ≤ d x y := hd.nonneg x y
  constructor
  · have hinv : K⁻¹ ≤ K₂⁻¹ := inv_anti₀ hK₂_pos hK₂_le
    have hmul : K⁻¹ * d x y ≤ K₂⁻¹ * d x y := mul_le_mul_of_nonneg_right hinv hd_nn
    have hdiv_eq : K₂⁻¹ * d x y = d x y / K₂ := (div_eq_inv_mul _ _).symm
    have hlo_xy := hlo x y
    linarith
  · have hmul : K₁ * d x y ≤ K * d x y := mul_le_mul_of_nonneg_right hK₁_le hd_nn
    have hup_xy := hup x y
    linarith

/-- **Theorem 2 (Coarse-density form)**: $\phi : X \to X^*$ is a $(K, C_0)$-quasi-isometry
between $(X, d)$ and $(X^*, \rho_\phi)$. -/
theorem exists_isDistQuasiIsometry_collapsingMap (hd : IsBCMetric b c d) :
    ∃ K C₀ : ℝ, IsDistQuasiIsometry K C₀ d (C.collapsedDist hd.isSemimetric) C.collapsingMap := by
  obtain ⟨K, C₀, hqi⟩ := C.exists_isSurjDistQuasiIsometry_collapsingMap hd
  exact ⟨K, C₀, hqi.isDistQuasiIsometry (C.isSemimetric_collapsedDist hd.isSemimetric)⟩

/-- **Corollary 2.1**: if $(X, d)$ is a $(b, c)$-metric space with collapsing map
$\phi : X \to X^*$, then $(X^*, \rho_\phi)$ is a $(b', c')$-metric space for some $b' \ge 1$ and
$c' \ge 0$. -/
theorem exists_isBCMetric_collapsedDist (hd : IsBCMetric b c d) :
    ∃ b' c' : ℝ, IsBCMetric b' c' (C.collapsedDist hd.isSemimetric) := by
  obtain ⟨K, C₀, hqi⟩ := C.exists_isSurjDistQuasiIsometry_collapsingMap hd
  exact ⟨b * K ^ 2, 2 * b * C₀ * K ^ 2 + K * c + C₀,
    isBCMetric_target_of_surjDistQuasiIsometry hd
      (C.isSemimetric_collapsedDist hd.isSemimetric) hqi⟩

/-- Specialization of Corollary 2.1 when $c = 0$ and $f = 0$: if $(X, d)$ is a $b$-metric space
and every fiber has length $0$, then $(X^*, \rho_\phi)$ is a $b'$-metric space. -/
theorem exists_isBMetric_collapsedDist_of_zero (hd : BMetric.IsBMetric b d)
    (hf0 : C.fiberBound = 0) :
    ∃ b' : ℝ,
      BMetric.IsBMetric b' (C.collapsedDist (isBCMetric_b_zero_iff.mpr hd).isSemimetric) := by
  have hd_bc : IsBCMetric b 0 d := isBCMetric_b_zero_iff.mpr hd
  have hsem := hd_bc.isSemimetric
  have hb1 : 1 ≤ b := hd_bc.one_le
  have hb0 : 0 ≤ b := hd_bc.b_pos.le
  have hL0 : 0 ≤ C.pathLipschitz := C.pathLipschitz_nonneg
  let K₁ : ℝ := 2 * C.pathLipschitz * b ^ 4 + 1
  let K₂ : ℝ := b ^ 3
  let K : ℝ := max K₁ K₂
  have hK₁1 : 1 ≤ K₁ := by
    have : 0 ≤ 2 * C.pathLipschitz * b ^ 4 := by positivity
    dsimp only [K₁]
    linarith
  have hK₂1 : 1 ≤ K₂ := one_le_pow₀ hb1
  have hK1 : 1 ≤ K := hK₁1.trans (le_max_left K₁ K₂)
  have hK₂_pos : 0 < K₂ := zero_lt_one.trans_le hK₂1
  have hqi : IsSurjDistQuasiIsometry K 0 d (C.collapsedDist hsem) C.collapsingMap := by
    refine ⟨⟨hK1, le_rfl, fun x y ↦ ?_⟩, C.surjective_collapsingMap⟩
    have hd_nn : 0 ≤ d x y := hd_bc.nonneg x y
    by_cases hvic : d x y ≤ C.distToSet x + C.distToSet y
    · rw [C.collapsedDist_eq_of_le hsem hvic, sub_zero, add_zero]
      have hinv : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK1
      exact ⟨(mul_le_mul_of_nonneg_right hinv hd_nn).trans_eq (one_mul _),
        (one_mul (d x y)).symm.trans_le (mul_le_mul_of_nonneg_right hK1 hd_nn)⟩
    · push Not at hvic
      rw [C.collapsedDist_eq_of_lt hsem hvic, sub_zero, add_zero]
      constructor
      · have hx_rep : d x (C.rep x).1 ≤ b * C.distToSet x := by
          have ht := hd_bc.triangle x (C.projS x).1 (C.rep x).1
          have h1 : d x (C.projS x).1 = C.distToSet x := C.dist_projS x
          have h2 : d (C.projS x).1 (C.rep x).1 ≤ 0 := hf0 ▸ C.dist_projS_rep_le x
          have hmul :
              b * (d x (C.projS x).1 + d (C.projS x).1 (C.rep x).1) ≤ b * C.distToSet x :=
            mul_le_mul_of_nonneg_left (by linarith) hb0
          linarith
        have hy_rep : d (C.rep y).1 y ≤ b * C.distToSet y := by
          have ht := hd_bc.triangle (C.rep y).1 (C.projS y).1 y
          have h1 : d (C.rep y).1 (C.projS y).1 ≤ 0 := by
            rw [hd_bc.symm]
            exact hf0 ▸ C.dist_projS_rep_le y
          have h2 : d (C.projS y).1 y = C.distToSet y := by
            rw [hd_bc.symm]
            exact C.dist_projS y
          have hmul :
              b * (d (C.rep y).1 (C.projS y).1 + d (C.projS y).1 y) ≤ b * C.distToSet y :=
            mul_le_mul_of_nonneg_left (by linarith) hb0
          linarith
        have h_rep_y : d (C.rep x).1 y ≤ b * (d (C.rep x).1 (C.rep y).1 + d (C.rep y).1 y) := by
          have ht := hd_bc.triangle (C.rep x).1 (C.rep y).1 y
          linarith
        have h_xy :
            d x y ≤
              b ^ 2 * C.distToSet x + b ^ 3 * C.distToSet y +
                b ^ 2 * d (C.rep x).1 (C.rep y).1 := by
          have ht := hd_bc.triangle x (C.rep x).1 y
          have hmul1 :
              b * (d (C.rep x).1 (C.rep y).1 + d (C.rep y).1 y) ≤
                b * (d (C.rep x).1 (C.rep y).1 + b * C.distToSet y) :=
            mul_le_mul_of_nonneg_left (by linarith) hb0
          have hmul2 :
              b * (d x (C.rep x).1 + d (C.rep x).1 y) ≤
                b * (b * C.distToSet x + b * (d (C.rep x).1 (C.rep y).1 + b * C.distToSet y)) :=
            mul_le_mul_of_nonneg_left (by linarith) hb0
          have hid :
              b * (b * C.distToSet x + b * (d (C.rep x).1 (C.rep y).1 + b * C.distToSet y)) =
                b ^ 2 * C.distToSet x + b ^ 3 * C.distToSet y +
                  b ^ 2 * d (C.rep x).1 (C.rep y).1 := by ring
          linarith
        have hrx : 0 ≤ C.distToSet x := C.distToSet_nonneg x
        have hry : 0 ≤ C.distToSet y := C.distToSet_nonneg y
        have hrep_nn : 0 ≤ d (C.rep x).1 (C.rep y).1 := hd_bc.nonneg _ _
        have hb2_le_b3 : b ^ 2 ≤ b ^ 3 := by nlinarith
        have h_dom :
            b ^ 2 * C.distToSet x + b ^ 3 * C.distToSet y + b ^ 2 * d (C.rep x).1 (C.rep y).1 ≤
              b ^ 3 * (C.distToSet x + C.distToSet y + d (C.rep x).1 (C.rep y).1) := by
          have h1 : b ^ 2 * C.distToSet x ≤ b ^ 3 * C.distToSet x :=
            mul_le_mul_of_nonneg_right hb2_le_b3 hrx
          have h2 : b ^ 2 * d (C.rep x).1 (C.rep y).1 ≤ b ^ 3 * d (C.rep x).1 (C.rep y).1 :=
            mul_le_mul_of_nonneg_right hb2_le_b3 hrep_nn
          linarith
        have h_path := C.dist_le_pathDist (C.rep x) (C.rep y)
        have h_mul_path :
            K₂ * (C.distToSet x + C.distToSet y + d (C.rep x).1 (C.rep y).1) ≤
              K₂ * (C.pathDist (C.rep x) (C.rep y) + C.distToSet x + C.distToSet y) :=
          mul_le_mul_of_nonneg_left (by linarith) hK₂_pos.le
        have htot :
            d x y ≤ K₂ * (C.pathDist (C.rep x) (C.rep y) + C.distToSet x + C.distToSet y) := by
          dsimp only [K₂]
          linarith
        have hinv : K⁻¹ ≤ K₂⁻¹ := inv_anti₀ hK₂_pos (le_max_right K₁ K₂)
        have hmul_inv : K⁻¹ * d x y ≤ K₂⁻¹ * d x y := mul_le_mul_of_nonneg_right hinv hd_nn
        have hmul_K₂ :
            K₂⁻¹ * d x y ≤
              K₂⁻¹ * (K₂ * (C.pathDist (C.rep x) (C.rep y) + C.distToSet x + C.distToSet y)) :=
          mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hK₂_pos.le)
        rw [inv_mul_cancel_left₀ hK₂_pos.ne'] at hmul_K₂
        linarith
      · have hp := C.pathDist_le (C.rep x) (C.rep y)
        have hrep := C.dist_rep_pair_le_of_vicinity hd_bc hvic
        rw [hf0] at hrep
        have hrep0 : d (C.rep x).1 (C.rep y).1 ≤ 2 * b ^ 4 * d x y := by linarith
        have hmul := mul_le_mul_of_nonneg_left hrep0 hL0
        have hK₁_le : K₁ * d x y ≤ K * d x y :=
          mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) hd_nn
        dsimp only [K₁] at hK₁_le
        linarith
  exact ⟨b * K ^ 2,
    isBMetric_target_of_surjDistQuasiIsometry_zero hd (C.isSemimetric_collapsedDist hsem) hqi⟩

end CollapsingSpace

/-! ### Sharpness Counterexamples for Section 2 Intermediate Inequalities -/

section SectionTwoCounterexamples

/-- **Counterexample to unadjusted Lemma 2.2 constant**: on $\mathbb{R}$ ($b = 1$, $c = 0$),
taking $S = [-1, 1] \cup [2, 4]$ with fiber bound $f = 2$ and representatives $x' = -1$, $y' = 4$
for $x = 1, y = 2 \in S$, we have $\mathrm{dist}(x, x') = 2 \le f$ and
$\mathrm{dist}(y, y') = 2 \le f$, yet $\mathrm{dist}(x', y') = 5 > 3 = b^2 \mathrm{dist}(x, y) +
(b^2 f + b c + c)$, showing that the $+ b f$ term in $b(b + 1) f + (b + 1) c$ is necessary. -/
theorem not_paper_lemma_fiber_bound :
    let x : ℝ := 1
    let y : ℝ := 2
    let x' : ℝ := -1
    let y' : ℝ := 4
    let f : ℝ := 2
    let b : ℝ := 1
    let c : ℝ := 0
    dist x x' ≤ f ∧ dist y y' ≤ f ∧
      b ^ 2 * dist x y + (b ^ 2 * f + b * c + c) < dist x' y' := by
  dsimp only
  norm_num [Real.dist_eq]

/-- **Counterexample to dropping $d(x', y')$ in Lemma 2.6**: when $S = T = \mathbb{R}$
($r_x = r_y = 0$, $x' = x$, $y' = y$), the intermediate inequality
$d(x, y) / K - C_0 \le r_x + r_y$ obtained by dropping $n = d(x', y')$ fails for every $K \ge 1$
and $C_0 \ge 0$ at $x = 0$ and $y = K (C_0 + 1)$. -/
theorem not_paper_lemma_lower_drop_n (K C₀ : ℝ) (hK : 1 ≤ K) (hC₀ : 0 ≤ C₀) :
    let x : ℝ := 0
    let y : ℝ := K * (C₀ + 1)
    let r_x : ℝ := 0
    let r_y : ℝ := 0
    ¬ (dist x y / K - C₀ ≤ r_x + r_y) := by
  dsimp only
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hy_nn : 0 ≤ K * (C₀ + 1) := by positivity
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hy_nn, zero_add,
    mul_div_cancel_left₀ _ hKpos.ne']
  linarith

end SectionTwoCounterexamples

end Papers.arxiv_2202_05915
