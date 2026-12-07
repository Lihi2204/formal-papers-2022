module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raoul Müller, Anita Schöbel, Dominic
   Schuhmacher, "Location problems with cutoff", arXiv:2203.00910 (v1),
   https://arxiv.org/abs/2203.00910. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Papers.arxiv_2203_00910.Defs

/-!
# Cutoff Metric Spaces and Extended Empty-Option Metric Characterization

This module formalizes the metric-space properties from Section 2 of `arXiv:2203.00910v1`:
that $d_C(x, y) = \min\{d(x, y), C\}$ is a metric whenever $C > 0$, that extending the space by
an empty barycenter $\emptyset$ at distance $\alpha C$ yields a metric space if and only if
$\alpha \ge 1/2$, and why an analogous extension without finite cutoff ($d_{\infty,\alpha}$) fails
the triangle inequality on spaces of unbounded diameter.

## Main declarations

* `Papers.arxiv_2203_00910.WithCutoff`, `instMetricSpaceWithCutoff`: type wrapper equipping any
  metric space $(X, d)$ with the cutoff metric $d_C(x, y) = \min\{d(x, y), C\}$ for $C > 0$.
* `Papers.arxiv_2203_00910.emptyDist`, `IsEmptyCutoffMetric`, `isEmptyCutoffMetric_iff`,
  `isEmptyCutoffMetric_normed_iff`: characterization of $(X \cup \{\emptyset\}, d_{C,\alpha})$
  as a metric space iff $\alpha \ge 1/2$.
* `Papers.arxiv_2203_00910.WithEmptyCutoff`, `instMetricSpaceWithEmptyCutoff`: bundled
  `MetricSpace` instance for $C > 0$ and $\alpha \ge 1/2$.
* `Papers.arxiv_2203_00910.not_triangle_unbounded_emptyDist`: failure of the triangle inequality
  for the uncutoff extension $d_{\infty,\alpha}$ whenever $d(x, z) > 2 \alpha C$.

## Source correspondence

Corresponds to `MSS_Location_problems.tex` (`arXiv:2203.00910v1`):

* Section 2, unlabelled Lemma (`\cite{muller2020metrics}`, lines 225–227): `WithCutoff`,
  `instMetricSpaceWithCutoff`.
* Section 2, Lemma 2 (`MSS_Location_problems.tex:L260-294`): `emptyDist`,
  `IsEmptyCutoffMetric`, `isEmptyCutoffMetric_of_one_half_le`, `isEmptyCutoffMetric_iff`,
  `isEmptyCutoffMetric_normed_iff`, `WithEmptyCutoff`, `instMetricSpaceWithEmptyCutoff`.
* Section 2, post-proof observation on $d_{\infty,\alpha}$ (lines 296–299):
  `unboundedEmptyDist`, `not_triangle_unbounded_emptyDist`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2203_00910

/-- Type wrapper equipping $X$ with the cutoff distance $d_C(x, y) = \min\{d(x, y), C\}$. -/
structure WithCutoff (C : ℝ) (X : Type*) where
  /-- Underlying point of $X$. -/
  ofCutoff ::
  /-- Projection back to $X$. -/
  val : X

@[ext]
lemma WithCutoff.ext {C : ℝ} {X : Type*} {x y : WithCutoff C X} (h : x.val = y.val) :
    x = y := by
  cases x
  cases y
  simpa using h

/-- If $d$ is a metric on $X$ and $C > 0$, then $d_C(x, y) = \min\{d(x, y), C\}$ is a metric on
$X$ (Section 2, unlabelled Lemma citing `[MSM20]`). -/
noncomputable instance instMetricSpaceWithCutoff {X : Type*} [MetricSpace X] (C : ℝ)
    [Fact (0 < C)] : MetricSpace (WithCutoff C X) where
  dist x y := min (dist x.val y.val) C
  dist_self x := by
    have hC : (0 : ℝ) < C := Fact.out
    simp [hC.le]
  dist_comm x y := by simp [dist_comm]
  dist_triangle x y z := by
    refine min_le_iff.mpr ?_
    by_cases hxy : C ≤ dist x.val y.val
    · right
      have h2 : 0 ≤ min (dist y.val z.val) C :=
        le_min dist_nonneg (Fact.out : 0 < C).le
      have h1 : min (dist x.val y.val) C = C := min_eq_right hxy
      linarith
    · by_cases hyz : C ≤ dist y.val z.val
      · right
        have h1 : 0 ≤ min (dist x.val y.val) C :=
          le_min dist_nonneg (Fact.out : 0 < C).le
        have h2 : min (dist y.val z.val) C = C := min_eq_right hyz
        linarith
      · left
        push Not at hxy hyz
        rw [min_eq_left hxy.le, min_eq_left hyz.le]
        exact dist_triangle x.val y.val z.val
  eq_of_dist_eq_zero {x y} h := by
    apply WithCutoff.ext
    have hC : (0 : ℝ) < C := Fact.out
    rcases min_cases (dist x.val y.val) C with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin] at h
      exact dist_eq_zero.mp h
    · linarith

/-- Lemma 1 (`MSS_Location_problems.tex:L225`): if $d$ is a metric on $X$ and $C > 0$, then
$d_C(x, y) = \min\{d(x, y), C\}$ satisfies all metric-space axioms on $X$. -/
theorem cutoffDist_metric_axioms {X : Type*} [MetricSpace X] {C : ℝ} (hC : 0 < C) :
    (∀ x : X, min (dist x x) C = 0) ∧
      (∀ x y : X, min (dist x y) C = 0 → x = y) ∧
      (∀ x y : X, min (dist x y) C = min (dist y x) C) ∧
      (∀ x y z : X, min (dist x z) C ≤ min (dist x y) C + min (dist y z) C) := by
  let _ : Fact (0 < C) := ⟨hC⟩
  refine ⟨fun x ↦ dist_self (WithCutoff.ofCutoff x : WithCutoff C X),
    fun x y h ↦ ?_, fun x y ↦ dist_comm (WithCutoff.ofCutoff x : WithCutoff C X) _,
    fun x y z ↦ dist_triangle (WithCutoff.ofCutoff x : WithCutoff C X)
      (WithCutoff.ofCutoff y) (WithCutoff.ofCutoff z)⟩
  exact congrArg WithCutoff.val
    (eq_of_dist_eq_zero (x := (WithCutoff.ofCutoff x : WithCutoff C X))
      (y := WithCutoff.ofCutoff y) h)

@[simp]
lemma WithCutoff.dist_mk {X : Type*} [MetricSpace X] (C : ℝ) [Fact (0 < C)] (x y : X) :
    dist (WithCutoff.ofCutoff x : WithCutoff C X) (WithCutoff.ofCutoff y) =
      min (dist x y) C := by
  rfl

/-- Extended cutoff distance $d_{C,\alpha}$ on `Option X` (`none` representing $\emptyset$). -/
noncomputable def emptyDist {X : Type*} [MetricSpace X] (C α : ℝ) : Option X → Option X → ℝ
  | none, none => 0
  | none, some _ => α * C
  | some _, none => α * C
  | some x, some y => min (dist x y) C

@[simp]
lemma emptyDist_none_none {X : Type*} [MetricSpace X] (C α : ℝ) :
    emptyDist C α (none : Option X) none = 0 := by
  rfl

@[simp]
lemma emptyDist_none_some {X : Type*} [MetricSpace X] (C α : ℝ) (y : X) :
    emptyDist C α none (some y) = α * C := by
  rfl

@[simp]
lemma emptyDist_some_none {X : Type*} [MetricSpace X] (C α : ℝ) (x : X) :
    emptyDist C α (some x) none = α * C := by
  rfl

@[simp]
lemma emptyDist_some_some {X : Type*} [MetricSpace X] (C α : ℝ) (x y : X) :
    emptyDist C α (some x) (some y) = min (dist x y) C := by
  rfl

/-- Predicate expressing that `emptyDist C α` satisfies all metric-space axioms on `Option X`. -/
def IsEmptyCutoffMetric (X : Type*) [MetricSpace X] (C α : ℝ) : Prop :=
  (∀ u : Option X, emptyDist C α u u = 0) ∧
    (∀ u v : Option X, emptyDist C α u v = 0 → u = v) ∧
    (∀ u v : Option X, emptyDist C α u v = emptyDist C α v u) ∧
    (∀ u v w : Option X, emptyDist C α u w ≤ emptyDist C α u v + emptyDist C α v w)

@[simp]
lemma isEmptyCutoffMetric_iff_axioms {X : Type*} [MetricSpace X] (C α : ℝ) :
    IsEmptyCutoffMetric X C α ↔
      (∀ u : Option X, emptyDist C α u u = 0) ∧
        (∀ u v : Option X, emptyDist C α u v = 0 → u = v) ∧
        (∀ u v : Option X, emptyDist C α u v = emptyDist C α v u) ∧
        (∀ u v w : Option X, emptyDist C α u w ≤ emptyDist C α u v + emptyDist C α v w) := by
  rfl

/-- Sufficiency direction of Lemma 2: if $C > 0$ and
$\alpha \ge 1/2$, then $(X \cup \{\emptyset\}, d_{C,\alpha})$ satisfies the metric-space axioms. -/
theorem isEmptyCutoffMetric_of_one_half_le {X : Type*} [MetricSpace X] {C α : ℝ}
    (hC : 0 < C) (hα : (1 / 2 : ℝ) ≤ α) :
    IsEmptyCutoffMetric X C α := by
  have hα_pos : 0 < α := by linarith
  have hαC_pos : 0 < α * C := mul_pos hα_pos hC
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (_ | x)
    · rfl
    · simp [hC.le]
  · rintro (_ | x) (_ | y) h
    · rfl
    · simp only [emptyDist_none_some] at h
      linarith
    · simp only [emptyDist_some_none] at h
      linarith
    · simp only [emptyDist_some_some] at h
      rcases min_cases (dist x y) C with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm] at h
        exact congrArg some (dist_eq_zero.mp h)
      · linarith
  · rintro (_ | x) (_ | y) <;> simp [dist_comm]
  · rintro (_ | x) (_ | y) (_ | z)
    · simp
    · simp
    · simp [hαC_pos.le]
    · simp only [emptyDist_none_some, emptyDist_some_some]
      have h0 : 0 ≤ min (dist y z) C := le_min dist_nonneg hC.le
      linarith
    · simp
    · simp only [emptyDist_some_some, emptyDist_some_none, emptyDist_none_some]
      have hle : min (dist x z) C ≤ C := min_le_right _ _
      nlinarith
    · simp only [emptyDist_some_none, emptyDist_some_some]
      have h0 : 0 ≤ min (dist x y) C := le_min dist_nonneg hC.le
      linarith
    · let _ : Fact (0 < C) := ⟨hC⟩
      exact dist_triangle (WithCutoff.ofCutoff x : WithCutoff C X)
        (WithCutoff.ofCutoff y) (WithCutoff.ofCutoff z)

/-- Lemma 2: on any metric space $X$ containing two
points at distance at least $C > 0$, $(X \cup \{\emptyset\}, d_{C,\alpha})$ is a metric space if
and only if $\alpha \ge 1/2$. -/
theorem isEmptyCutoffMetric_iff {X : Type*} [MetricSpace X] {C α : ℝ}
    (hC : 0 < C) (hdiam : ∃ x z : X, C ≤ dist x z) :
    IsEmptyCutoffMetric X C α ↔ (1 / 2 : ℝ) ≤ α := by
  constructor
  · rintro ⟨_, _, _, htri⟩
    obtain ⟨x, z, hxz⟩ := hdiam
    have h := htri (some x) none (some z)
    simp only [emptyDist_some_some, emptyDist_some_none, emptyDist_none_some,
      min_eq_right hxz] at h
    nlinarith
  · exact isEmptyCutoffMetric_of_one_half_le hC

/-- Specialization of Lemma 2 to any nontrivial real
normed space (including $\mathbb{R}^k$ for all $k \ge 1$): $(E \cup \{\emptyset\}, d_{C,\alpha})$
is a metric space if and only if $\alpha \ge 1/2$. -/
theorem isEmptyCutoffMetric_normed_iff (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {C α : ℝ} (hC : 0 < C) :
    IsEmptyCutoffMetric E C α ↔ (1 / 2 : ℝ) ≤ α := by
  refine isEmptyCutoffMetric_iff hC ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨0, (C / ‖v‖) • v, ?_⟩
  rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (div_nonneg hC.le hnorm.le),
    div_mul_cancel₀ C hnorm.ne']

/-- Type wrapper equipping `Option X` with the metric $d_{C,\alpha}$ when $C > 0$ and
$\alpha \ge 1/2$. -/
structure WithEmptyCutoff (C α : ℝ) (X : Type*) where
  /-- Constructor wrapping an `Option X` point. -/
  ofOption ::
  /-- Underlying `Option X` value (`none` representing $\emptyset$). -/
  val : Option X

@[ext]
lemma WithEmptyCutoff.ext {C α : ℝ} {X : Type*} {x y : WithEmptyCutoff C α X}
    (h : x.val = y.val) : x = y := by
  cases x
  cases y
  simpa using h

/-- Bundled `MetricSpace` instance on `WithEmptyCutoff C α X` for $C > 0$ and $\alpha \ge 1/2$. -/
noncomputable instance instMetricSpaceWithEmptyCutoff {X : Type*} [MetricSpace X] (C α : ℝ)
    [Fact (0 < C)] [Fact ((1 / 2 : ℝ) ≤ α)] :
    MetricSpace (WithEmptyCutoff C α X) := by
  rcases (isEmptyCutoffMetric_iff_axioms (X := X) C α).mp
    (isEmptyCutoffMetric_of_one_half_le (X := X) (Fact.out : 0 < C)
      (Fact.out : (1 / 2 : ℝ) ≤ α)) with ⟨h1, h2, h3, h4⟩
  exact
    { dist x y := emptyDist C α x.val y.val
      dist_self x := h1 x.val
      dist_comm x y := h3 x.val y.val
      dist_triangle x y z := h4 x.val y.val z.val
      eq_of_dist_eq_zero h := WithEmptyCutoff.ext (h2 _ _ h) }

/-- Uncutoff extended distance $d_{\infty,\alpha}$ on `Option X` (Section 2, lines 296–299). -/
noncomputable def unboundedEmptyDist {X : Type*} [MetricSpace X] (C α : ℝ) :
    Option X → Option X → ℝ
  | none, none => 0
  | none, some _ => α * C
  | some _, none => α * C
  | some x, some y => dist x y

@[simp]
lemma unboundedEmptyDist_some_none {X : Type*} [MetricSpace X] (C α : ℝ) (x : X) :
    unboundedEmptyDist C α (some x) none = α * C := by
  rfl

@[simp]
lemma unboundedEmptyDist_none_some {X : Type*} [MetricSpace X] (C α : ℝ) (z : X) :
    unboundedEmptyDist C α none (some z) = α * C := by
  rfl

@[simp]
lemma unboundedEmptyDist_some_some {X : Type*} [MetricSpace X] (C α : ℝ) (x z : X) :
    unboundedEmptyDist C α (some x) (some z) = dist x z := by
  rfl

/-- Section 2 observation (lines 296–299): without cutoff,
$(X \cup \{\emptyset\}, d_{\infty,\alpha})$ violates the triangle inequality via $y = \emptyset$
whenever $\exists x, z \in X$ with $d(x, z) > 2 \alpha C$ (in particular on every nontrivial real
normed space). -/
theorem not_triangle_unbounded_emptyDist (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (C α : ℝ) :
    ¬ ∀ u v w : Option E,
      unboundedEmptyDist C α u w ≤
        unboundedEmptyDist C α u v + unboundedEmptyDist C α v w := by
  intro htri
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let R : ℝ := max (2 * α * C + 1) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR_gt : 2 * α * C < R := by
    have : 2 * α * C + 1 ≤ R := le_max_left _ _
    linarith
  let z : E := (R / ‖v‖) • v
  have hdist : dist (0 : E) z = R := by
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (div_nonneg hR_pos.le hnorm.le),
      div_mul_cancel₀ R hnorm.ne']
  have h := htri (some 0) none (some z)
  simp only [unboundedEmptyDist_some_some, unboundedEmptyDist_some_none,
    unboundedEmptyDist_none_some, hdist] at h
  linarith

end Papers.arxiv_2203_00910
