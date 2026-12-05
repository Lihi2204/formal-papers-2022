module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: V. Manuilov,
"Inverse semigroups of metrics on doubles related to certain subsets",
arXiv:2212.01863 (v1), https://arxiv.org/abs/2212.01863. Original paper
copyright (c) 2022 V. Manuilov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Algebra.Group.InverseSemigroup
public import PaperLib.Topology.Coarse.Basic
public import Mathlib.Order.Hom.Set
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.MonotoneContinuity
public import Papers.arxiv_2212_01863.PartialBijection

import Mathlib.Tactic

/-!
# Metrics on Doubles, Coarse Equivalence, and the Inverse Semigroup $M(X)$

Formalization of compatible double metrics on $X \sqcup X \cong X \times \mathrm{Bool}$, Roe's
coarse equivalence $\sim_c$ (together with `CoarseSpace` equality and Manuilov's $(0, \infty)$
monotone homeomorphism characterization under $1$-separation plus the non-$1$-separated
counterexample), and the inverse semigroup $M(X)$ from V. Manuilov, *Inverse semigroups of metrics
on doubles related to certain subsets* (`arXiv:2212.01863v1`).

## Main declarations

- `Papers.arxiv_2212_01863.CompatibleDoubleMetric`, `Papers.arxiv_2212_01863.DoubleSpace`:
  compatible metrics on the double $X \sqcup X \cong X \times \mathrm{Bool}$, metric space
  realization, cross-distance API, and `ofCross` constructor.
- `Papers.arxiv_2212_01863.CompatibleDoubleMetric.comp`,
  `Papers.arxiv_2212_01863.CompatibleDoubleMetric.inv`: composition $\rho \circ \sigma$ and
  involution $\rho^*$ on compatible double metrics.
- `Papers.arxiv_2212_01863.DoubleCoarseEquiv`,
  `Papers.arxiv_2212_01863.doubleCoarseEquiv_iff_coarseSpace_eq`,
  `Papers.arxiv_2212_01863.doubleCoarseEquiv_iff_homeomorph_Ioi`,
  `Papers.arxiv_2212_01863.doubleCoarseEquiv_homeomorph_counterexample`: Roe coarse equivalence,
  equivalence with equality of induced `CoarseSpace` structures, equivalence with Manuilov's
  $(0, \infty)$ homeomorphism definition under $1$-separation, and the concrete non-$1$-separated
  counterexample on $[0, \infty)$.
- `Papers.arxiv_2212_01863.DoubleMetricSemigroup`,
  `Papers.arxiv_2212_01863.instInverseSemigroupDoubleMetricSemigroup`,
  `Papers.arxiv_2212_01863.instIsOneIdentityDoubleMetricSemigroup`,
  `Papers.arxiv_2212_01863.instIsZeroAbsorbingDoubleMetricSemigroup`,
  `Papers.arxiv_2212_01863.isIdempotentElem_doubleMetricSemigroup_iff`: the inverse semigroup
  $M(X)$ with identity $1$ and zero $0$, diamond-free `IsOneIdentity` and `IsZeroAbsorbing`
  instances, and the idempotent diagonal characterization.

## Source correspondence

- `main.tex` Section 1 (lines 112–152).

## Formalization Notes

See `Papers/arxiv_2212_01863/doubleCoarseEquiv_homeomorph_counterexample` for the $1$-separation
remark on $(0, \infty)$ homeomorphism coarse equivalence versus Roe's monotone control definition.
-/

@[expose] public section

section CompatibleMetrics

/-- A metric on the double $X \times \mathrm{Bool}$ compatible with `dist` on $X$, meaning its
restrictions to both copies `(·, false)` and `(·, true)` coincide with `dist`. -/
structure Papers.arxiv_2212_01863.CompatibleDoubleMetric (X : Type*) [MetricSpace X] where
  /-- Underlying distance function on $X \times \mathrm{Bool}$. -/
  toDist : X × Bool → X × Bool → ℝ
  /-- Distance to self vanishes. -/
  dist_self : ∀ p, toDist p p = 0
  /-- Distance is symmetric. -/
  dist_comm : ∀ p q, toDist p q = toDist q p
  /-- Distance satisfies the triangle inequality. -/
  dist_triangle : ∀ p q r, toDist p r ≤ toDist p q + toDist q r
  /-- Points at distance zero are equal. -/
  eq_of_dist_eq_zero : ∀ {p q}, toDist p q = 0 → p = q
  /-- Restriction to the first copy `(·, false)` equals `dist` on $X$. -/
  dist_false_false : ∀ x y : X, toDist (x, false) (y, false) = dist x y
  /-- Restriction to the second copy `(·, true)` equals `dist` on $X$. -/
  dist_true_true : ∀ x y : X, toDist (x, true) (y, true) = dist x y

open Papers.arxiv_2212_01863

/-- Wrapper type carrying the genuine `MetricSpace` structure on $X \times \mathrm{Bool}$ induced
by a compatible double metric $\rho$. -/
@[ext]
structure Papers.arxiv_2212_01863.DoubleSpace {X : Type*} [MetricSpace X]
    (ρ : CompatibleDoubleMetric X) where
  /-- Underlying point in $X \times \mathrm{Bool}$. -/
  val : X × Bool

section DoubleSpaceAPI

variable {X : Type*} [MetricSpace X]

/-- Canonical `MetricSpace` structure on `DoubleSpace ρ` induced by `ρ.toDist`. -/
@[instance_reducible]
def Papers.arxiv_2212_01863.DoubleSpace.metricSpace (ρ : CompatibleDoubleMetric X) :
    MetricSpace (DoubleSpace ρ) where
  dist p q := ρ.toDist p.val q.val
  dist_self p := ρ.dist_self p.val
  dist_comm p q := ρ.dist_comm p.val q.val
  dist_triangle p q r := ρ.dist_triangle p.val q.val r.val
  eq_of_dist_eq_zero {p q} h := DoubleSpace.ext (ρ.eq_of_dist_eq_zero h)

attribute [local instance] DoubleSpace.metricSpace

/-- Canonical instance of `MetricSpace` on `DoubleSpace ρ`. -/
instance Papers.arxiv_2212_01863.DoubleSpace.instMetricSpace (ρ : CompatibleDoubleMetric X) :
    MetricSpace (DoubleSpace ρ) := DoubleSpace.metricSpace ρ

/-- First-copy embedding $x \mapsto (x, \mathrm{false})$ into `DoubleSpace ρ`. -/
def Papers.arxiv_2212_01863.DoubleSpace.inl (ρ : CompatibleDoubleMetric X) (x : X) :
    DoubleSpace ρ := ⟨(x, false)⟩

/-- Second-copy embedding $x \mapsto (x, \mathrm{true})$ into `DoubleSpace ρ`. -/
def Papers.arxiv_2212_01863.DoubleSpace.inr (ρ : CompatibleDoubleMetric X) (x : X) :
    DoubleSpace ρ := ⟨(x, true)⟩

/-- Distance on `DoubleSpace ρ` agrees with `ρ.toDist`. -/
@[grind =]
theorem Papers.arxiv_2212_01863.DoubleSpace.dist_eq (ρ : CompatibleDoubleMetric X)
    (p q : DoubleSpace ρ) : dist p q = ρ.toDist p.val q.val := rfl

/-- Restriction of the `DoubleSpace ρ` metric to the first copy `(·, false)` coincides with
`dist` on $X$. -/
@[simp, grind =]
theorem Papers.arxiv_2212_01863.DoubleSpace.dist_inl_inl (ρ : CompatibleDoubleMetric X)
    (x y : X) : dist (DoubleSpace.inl ρ x) (DoubleSpace.inl ρ y) = dist x y :=
  ρ.dist_false_false x y

/-- Restriction of the `DoubleSpace ρ` metric to the second copy `(·, true)` coincides with
`dist` on $X$. -/
@[simp, grind =]
theorem Papers.arxiv_2212_01863.DoubleSpace.dist_inr_inr (ρ : CompatibleDoubleMetric X)
    (x y : X) : dist (DoubleSpace.inr ρ x) (DoubleSpace.inr ρ y) = dist x y :=
  ρ.dist_true_true x y

end DoubleSpaceAPI

section CrossAPI

variable {X : Type*} [MetricSpace X]

/-- Cross-distance $\rho(x, y') = \rho((x, \mathrm{false}), (y, \mathrm{true}))$ between the two
copies of $X$ in a compatible double metric $\rho$. -/
def Papers.arxiv_2212_01863.CompatibleDoubleMetric.cross
    (ρ : CompatibleDoubleMetric X) (x y : X) : ℝ :=
  ρ.toDist (x, false) (y, true)

/-- Definitional formula for `CompatibleDoubleMetric.cross`. -/
theorem Papers.arxiv_2212_01863.CompatibleDoubleMetric.cross_def
    (ρ : CompatibleDoubleMetric X) (x y : X) :
    ρ.cross x y = ρ.toDist (x, false) (y, true) := rfl

/-- Distance between `DoubleSpace.inl ρ x` and `DoubleSpace.inr ρ y` equals `ρ.cross x y`. -/
@[simp, grind =]
theorem Papers.arxiv_2212_01863.DoubleSpace.dist_inl_inr (ρ : CompatibleDoubleMetric X)
    (x y : X) : dist (DoubleSpace.inl ρ x) (DoubleSpace.inr ρ y) = ρ.cross x y := rfl

/-- Evaluation of `ρ.toDist` in terms of `dist` on $X$ and `ρ.cross`. -/
@[simp]
theorem Papers.arxiv_2212_01863.CompatibleDoubleMetric.toDist_eq
    (ρ : CompatibleDoubleMetric X) :
    ∀ p q : X × Bool,
      ρ.toDist p q =
        match p.2, q.2 with
        | false, false => dist p.1 q.1
        | true, true => dist p.1 q.1
        | false, true => ρ.cross p.1 q.1
        | true, false => ρ.cross q.1 p.1
  | (_, false), (_, false) => ρ.dist_false_false _ _
  | (_, true), (_, true) => ρ.dist_true_true _ _
  | (_, false), (_, true) => rfl
  | (_, true), (_, false) => ρ.dist_comm (_, true) (_, false)

/-- Two compatible double metrics with the same cross-distances are equal. -/
@[ext]
theorem Papers.arxiv_2212_01863.CompatibleDoubleMetric.ext
    {ρ σ : CompatibleDoubleMetric X} (h : ∀ x y : X, ρ.cross x y = σ.cross x y) : ρ = σ := by
  cases ρ with | mk d₁ _ hc₁ _ _ hf₁ htr₁ =>
  cases σ with | mk d₂ _ hc₂ _ _ hf₂ htr₂ =>
    have hd : d₁ = d₂ := by
      funext p q
      rcases p with ⟨x, ⟨⟩⟩ <;> rcases q with ⟨y, ⟨⟩⟩
      · rw [hf₁, hf₂]
      · exact h x y
      · rw [hc₁, hc₂]; exact h y x
      · rw [htr₁, htr₂]
    subst hd; rfl

/-- Every cross-distance $\rho(x, y')$ of a compatible double metric is strictly positive. -/
theorem Papers.arxiv_2212_01863.CompatibleDoubleMetric.cross_pos
    (ρ : CompatibleDoubleMetric X) (x y : X) : 0 < ρ.cross x y := by
  have hnonneg : 0 ≤ ρ.cross x y := by
    have htri := ρ.dist_triangle (x, false) (y, true) (x, false)
    rw [ρ.dist_self, ρ.dist_comm (y, true) (x, false)] at htri
    change 0 ≤ ρ.cross x y + ρ.cross x y at htri
    linarith
  refine lt_of_le_of_ne hnonneg fun heq ↦ ?_
  cases ρ.eq_of_dist_eq_zero heq.symm

/-- Bridge inequality on the left copy: $\rho(x, y') \le d_X(x, z) + \rho(z, y')$. -/
theorem Papers.arxiv_2212_01863.CompatibleDoubleMetric.cross_le_dist_add_cross
    (ρ : CompatibleDoubleMetric X) (x z y : X) :
    ρ.cross x y ≤ dist x z + ρ.cross z y := by
  simpa only [CompatibleDoubleMetric.cross, ρ.dist_false_false] using
    ρ.dist_triangle (x, false) (z, false) (y, true)

/-- Bridge inequality on the right copy: $\rho(x, y') \le \rho(x, z') + d_X(z, y)$. -/
theorem Papers.arxiv_2212_01863.CompatibleDoubleMetric.cross_le_cross_add_dist
    (ρ : CompatibleDoubleMetric X) (x z y : X) :
    ρ.cross x y ≤ ρ.cross x z + dist z y := by
  simpa only [CompatibleDoubleMetric.cross, ρ.dist_true_true] using
    ρ.dist_triangle (x, false) (z, true) (y, true)

/-- Left-copy triangle inequality through the second copy:
$d_X(x, y) \le \rho(x, z') + \rho(y, z')$. -/
theorem Papers.arxiv_2212_01863.CompatibleDoubleMetric.dist_le_cross_add_cross_left
    (ρ : CompatibleDoubleMetric X) (x y z : X) :
    dist x y ≤ ρ.cross x z + ρ.cross y z := by
  have h := ρ.dist_triangle (x, false) (z, true) (y, false)
  rwa [ρ.dist_false_false, ρ.dist_comm (z, true) (y, false)] at h

/-- Right-copy triangle inequality through the first copy:
$d_X(x, y) \le \rho(z, x') + \rho(z, y')$. -/
theorem Papers.arxiv_2212_01863.CompatibleDoubleMetric.dist_le_cross_add_cross_right
    (ρ : CompatibleDoubleMetric X) (z x y : X) :
    dist x y ≤ ρ.cross z x + ρ.cross z y := by
  have h := ρ.dist_triangle (x, true) (z, false) (y, true)
  rwa [ρ.dist_true_true, ρ.dist_comm (x, true) (z, false)] at h

/-- Construct a compatible double metric on $X \times \mathrm{Bool}$ from a cross-distance
function $c : X \times X \to \mathbb{R}$ satisfying positivity and the four bridge triangle
inequalities. -/
def Papers.arxiv_2212_01863.CompatibleDoubleMetric.ofCross (c : X → X → ℝ)
    (hpos : ∀ x y, 0 < c x y)
    (hleft : ∀ x z y, c x y ≤ dist x z + c z y)
    (hright : ∀ x z y, c x y ≤ c x z + dist z y)
    (htriL : ∀ x y z, dist x y ≤ c x z + c y z)
    (htriR : ∀ z x y, dist x y ≤ c z x + c z y) : CompatibleDoubleMetric X where
  toDist p q :=
    match p.2, q.2 with
    | false, false => dist p.1 q.1
    | true, true => dist p.1 q.1
    | false, true => c p.1 q.1
    | true, false => c q.1 p.1
  dist_self p := by rcases p with ⟨x, ⟨⟩⟩ <;> exact _root_.dist_self x
  dist_comm p q := by
    rcases p with ⟨x, ⟨⟩⟩ <;> rcases q with ⟨y, ⟨⟩⟩ <;> first | exact _root_.dist_comm x y | rfl
  dist_triangle p q r := by
    rcases p with ⟨x, ⟨⟩⟩ <;> rcases q with ⟨y, ⟨⟩⟩ <;> rcases r with ⟨z, ⟨⟩⟩
    · exact _root_.dist_triangle x y z
    · exact hleft x y z
    · exact htriL x z y
    · exact hright x y z
    · dsimp only; rw [_root_.dist_comm y z, add_comm]; exact hleft z y x
    · exact htriR y x z
    · dsimp only; rw [_root_.dist_comm x y, add_comm]; exact hright z y x
    · exact _root_.dist_triangle x y z
  eq_of_dist_eq_zero {p q} h := by
    rcases p with ⟨x, ⟨⟩⟩ <;> rcases q with ⟨y, ⟨⟩⟩
    · simp only at h; rw [_root_.eq_of_dist_eq_zero h]
    · exact False.elim ((hpos x y).ne' h)
    · exact False.elim ((hpos y x).ne' h)
    · simp only at h; rw [_root_.eq_of_dist_eq_zero h]
  dist_false_false _ _ := rfl
  dist_true_true _ _ := rfl

/-- Cross-distance of `CompatibleDoubleMetric.ofCross c ...` evaluates to `c`. -/
@[simp, grind =]
theorem Papers.arxiv_2212_01863.CompatibleDoubleMetric.cross_ofCross (c : X → X → ℝ)
    (hpos : ∀ x y, 0 < c x y)
    (hleft : ∀ x z y, c x y ≤ dist x z + c z y)
    (hright : ∀ x z y, c x y ≤ c x z + dist z y)
    (htriL : ∀ x y z, dist x y ≤ c x z + c y z)
    (htriR : ∀ z x y, dist x y ≤ c z x + c z y) (x y : X) :
    (CompatibleDoubleMetric.ofCross c hpos hleft hright htriL htriR).cross x y = c x y := rfl

end CrossAPI

end CompatibleMetrics

section CompositionAndInvolution

variable {X : Type*} [MetricSpace X]

/-- Involution $\rho^*$ of a compatible double metric $\rho$, defined by
$\rho^*(x, y') = \rho(y, x')$. -/
def Papers.arxiv_2212_01863.CompatibleDoubleMetric.inv
    (ρ : CompatibleDoubleMetric X) : CompatibleDoubleMetric X :=
  CompatibleDoubleMetric.ofCross (fun x y ↦ ρ.cross y x)
    (fun x y ↦ ρ.cross_pos y x)
    (fun x z y ↦ by rw [_root_.dist_comm x z, add_comm]; exact ρ.cross_le_cross_add_dist y z x)
    (fun x z y ↦ by rw [_root_.dist_comm z y, add_comm]; exact ρ.cross_le_dist_add_cross y z x)
    (fun x y z ↦ ρ.dist_le_cross_add_cross_right z x y)
    (fun z x y ↦ ρ.dist_le_cross_add_cross_left x y z)

/-- Cross-distance of the involution $\rho^*$ swaps the arguments:
$(\rho^*)(x, y') = \rho(y, x')$. -/
@[simp, grind =]
theorem Papers.arxiv_2212_01863.CompatibleDoubleMetric.cross_inv
    (ρ : CompatibleDoubleMetric X) (x y : X) :
    ρ.inv.cross x y = ρ.cross y x := rfl

/-- Double involution on compatible double metrics is the identity: $(\rho^*)^* = \rho$. -/
@[simp, grind =]
theorem Papers.arxiv_2212_01863.CompatibleDoubleMetric.inv_inv
    (ρ : CompatibleDoubleMetric X) : ρ.inv.inv = ρ :=
  CompatibleDoubleMetric.ext fun _ _ ↦ rfl

lemma Papers.arxiv_2212_01863.CompatibleDoubleMetric.comp_bddBelow
    (ρ σ : CompatibleDoubleMetric X) (x y : X) :
    BddBelow (Set.range fun u : X ↦ σ.cross x u + 1 + ρ.cross u y) :=
  ⟨1, by rintro _ ⟨u, rfl⟩; linarith [σ.cross_pos x u, ρ.cross_pos u y]⟩

section Composition

variable [Nonempty X]

/-- Composition $\rho \circ \sigma$ of compatible double metrics on $X \times \mathrm{Bool}$, with
cross-distance $(\rho \circ \sigma)(x, y') = \inf_{u \in X} [\sigma(x, u') + 1 + \rho(u, y')]$. -/
noncomputable def Papers.arxiv_2212_01863.CompatibleDoubleMetric.comp
    (ρ σ : CompatibleDoubleMetric X) : CompatibleDoubleMetric X :=
  CompatibleDoubleMetric.ofCross
    (fun x y ↦ sInf (Set.range fun u : X ↦ σ.cross x u + 1 + ρ.cross u y))
    (fun x y ↦ by
      have hge : 1 ≤ sInf (Set.range fun u : X ↦ σ.cross x u + 1 + ρ.cross u y) :=
        le_csInf (Set.range_nonempty _) fun _ ⟨u, hu⟩ ↦ by
          rw [← hu]; linarith [σ.cross_pos x u, ρ.cross_pos u y]
      linarith)
    (fun x z y ↦ by
      have hle' : sInf (Set.range fun u : X ↦ σ.cross x u + 1 + ρ.cross u y) - dist x z ≤
          sInf (Set.range fun u : X ↦ σ.cross z u + 1 + ρ.cross u y) :=
        le_csInf (Set.range_nonempty _) fun _ ⟨u, hu⟩ ↦ by
          rw [← hu]
          have hle := csInf_le (CompatibleDoubleMetric.comp_bddBelow ρ σ x y) ⟨u, rfl⟩
          dsimp only at hle; linarith [σ.cross_le_dist_add_cross x z u]
      linarith)
    (fun x z y ↦ by
      have hle' : sInf (Set.range fun u : X ↦ σ.cross x u + 1 + ρ.cross u y) - dist z y ≤
          sInf (Set.range fun u : X ↦ σ.cross x u + 1 + ρ.cross u z) :=
        le_csInf (Set.range_nonempty _) fun _ ⟨u, hu⟩ ↦ by
          rw [← hu]
          have hle := csInf_le (CompatibleDoubleMetric.comp_bddBelow ρ σ x y) ⟨u, rfl⟩
          dsimp only at hle; linarith [ρ.cross_le_cross_add_dist u z y]
      linarith)
    (fun x y z ↦ by
      have h1 : ∀ u v : X,
          dist x y ≤ (σ.cross x u + 1 + ρ.cross u z) + (σ.cross y v + 1 + ρ.cross v z) :=
        fun u v ↦ by
          have hduv := ρ.dist_le_cross_add_cross_left u v z
          have hxv := σ.cross_le_cross_add_dist x u v
          have hxy := σ.dist_le_cross_add_cross_left x y v
          linarith
      have h2 : ∀ u : X, dist x y - (σ.cross x u + 1 + ρ.cross u z) ≤
          sInf (Set.range fun v : X ↦ σ.cross y v + 1 + ρ.cross v z) :=
        fun u ↦ le_csInf (Set.range_nonempty _) fun _ ⟨v, hv⟩ ↦ by rw [← hv]; linarith [h1 u v]
      have h3 : dist x y - sInf (Set.range fun v : X ↦ σ.cross y v + 1 + ρ.cross v z) ≤
          sInf (Set.range fun u : X ↦ σ.cross x u + 1 + ρ.cross u z) :=
        le_csInf (Set.range_nonempty _) fun _ ⟨u, hu⟩ ↦ by rw [← hu]; linarith [h2 u]
      linarith)
    (fun z x y ↦ by
      have h1 : ∀ u v : X,
          dist x y ≤ (σ.cross z u + 1 + ρ.cross u x) + (σ.cross z v + 1 + ρ.cross v y) :=
        fun u v ↦ by
          have hduv := σ.dist_le_cross_add_cross_right z u v
          have huy := ρ.cross_le_dist_add_cross u v y
          have hxy := ρ.dist_le_cross_add_cross_right u x y
          linarith
      have h2 : ∀ u : X, dist x y - (σ.cross z u + 1 + ρ.cross u x) ≤
          sInf (Set.range fun v : X ↦ σ.cross z v + 1 + ρ.cross v y) :=
        fun u ↦ le_csInf (Set.range_nonempty _) fun _ ⟨v, hv⟩ ↦ by rw [← hv]; linarith [h1 u v]
      have h3 : dist x y - sInf (Set.range fun v : X ↦ σ.cross z v + 1 + ρ.cross v y) ≤
          sInf (Set.range fun u : X ↦ σ.cross z u + 1 + ρ.cross u x) :=
        le_csInf (Set.range_nonempty _) fun _ ⟨u, hu⟩ ↦ by rw [← hu]; linarith [h2 u]
      linarith)

/-- Cross-distance formula for `CompatibleDoubleMetric.comp`. -/
theorem Papers.arxiv_2212_01863.CompatibleDoubleMetric.cross_comp
    (ρ σ : CompatibleDoubleMetric X) (x y : X) :
    (ρ.comp σ).cross x y = sInf (Set.range fun u : X ↦ σ.cross x u + 1 + ρ.cross u y) := rfl

/-- Cross-distance of any composition $\rho \circ \sigma$ is bounded below by $1$. -/
theorem Papers.arxiv_2212_01863.CompatibleDoubleMetric.one_le_cross_comp
    (ρ σ : CompatibleDoubleMetric X) (x y : X) : 1 ≤ (ρ.comp σ).cross x y := by
  rw [CompatibleDoubleMetric.cross_comp]
  exact le_csInf (Set.range_nonempty _) fun _ ⟨u, hu⟩ ↦ by
    rw [← hu]; linarith [σ.cross_pos x u, ρ.cross_pos u y]

/-- Involution is anti-multiplicative on compatible double metrics:
$(\rho \circ \sigma)^* = \sigma^* \circ \rho^*$. -/
theorem Papers.arxiv_2212_01863.CompatibleDoubleMetric.inv_comp
    (ρ σ : CompatibleDoubleMetric X) : (ρ.comp σ).inv = σ.inv.comp ρ.inv := by
  apply CompatibleDoubleMetric.ext
  intro x y
  change (ρ.comp σ).cross y x = (σ.inv.comp ρ.inv).cross x y
  rw [CompatibleDoubleMetric.cross_comp, CompatibleDoubleMetric.cross_comp]
  congr 1; ext t; constructor
  · rintro ⟨u, rfl⟩; exact ⟨u, by simp only [CompatibleDoubleMetric.cross_inv]; ring⟩
  · rintro ⟨u, rfl⟩; exact ⟨u, by simp only [CompatibleDoubleMetric.cross_inv]; ring⟩

end Composition

end CompositionAndInvolution

section CoarseEquivalence

variable {X : Type*} [MetricSpace X]

/-- Roe's coarse equivalence $\rho \sim_c \sigma$ on compatible double metrics: there exists a
monotone control function $\varphi : \mathbb{R} \to \mathbb{R}$ bounding `ρ.toDist` by
`φ ∘ σ.toDist` and `σ.toDist` by `φ ∘ ρ.toDist`. -/
def Papers.arxiv_2212_01863.DoubleCoarseEquiv
    (ρ σ : CompatibleDoubleMetric X) : Prop :=
  ∃ φ : ℝ → ℝ, Monotone φ ∧
    ∀ p q : X × Bool, ρ.toDist p q ≤ φ (σ.toDist p q) ∧ σ.toDist p q ≤ φ (ρ.toDist p q)

/-- Definitional characterization of `DoubleCoarseEquiv`. -/
theorem Papers.arxiv_2212_01863.doubleCoarseEquiv_def
    (ρ σ : CompatibleDoubleMetric X) :
    DoubleCoarseEquiv ρ σ ↔
      ∃ φ : ℝ → ℝ, Monotone φ ∧
        ∀ p q : X × Bool, ρ.toDist p q ≤ φ (σ.toDist p q) ∧ σ.toDist p q ≤ φ (ρ.toDist p q) :=
  Iff.rfl

/-- `DoubleCoarseEquiv` is equivalent to monotone control comparison on cross-distances alone. -/
theorem Papers.arxiv_2212_01863.doubleCoarseEquiv_iff_cross
    (ρ σ : CompatibleDoubleMetric X) :
    DoubleCoarseEquiv ρ σ ↔
      ∃ φ : ℝ → ℝ, Monotone φ ∧
        ∀ x y : X, ρ.cross x y ≤ φ (σ.cross x y) ∧ σ.cross x y ≤ φ (ρ.cross x y) := by
  constructor
  · rintro ⟨φ, hφ, hbd⟩; exact ⟨φ, hφ, fun x y ↦ hbd (x, false) (y, true)⟩
  · rintro ⟨φ, hφ, hbd⟩
    refine ⟨fun t ↦ max t (φ t), fun a b hab ↦ max_le_max hab (hφ hab), fun p q ↦ ?_⟩
    rcases p with ⟨x, ⟨⟩⟩ <;> rcases q with ⟨y, ⟨⟩⟩ <;>
      simp only [CompatibleDoubleMetric.toDist_eq]
    · exact ⟨le_max_left _ _, le_max_left _ _⟩
    · exact ⟨(hbd x y).1.trans (le_max_right _ _), (hbd x y).2.trans (le_max_right _ _)⟩
    · exact ⟨(hbd y x).1.trans (le_max_right _ _), (hbd y x).2.trans (le_max_right _ _)⟩
    · exact ⟨le_max_left _ _, le_max_left _ _⟩

/-- Symmetry of `DoubleCoarseEquiv`. -/
theorem Papers.arxiv_2212_01863.DoubleCoarseEquiv.symm
    {ρ σ : CompatibleDoubleMetric X} (h : DoubleCoarseEquiv ρ σ) : DoubleCoarseEquiv σ ρ :=
  let ⟨φ, hφ, hbd⟩ := h
  ⟨φ, hφ, fun p q ↦ ⟨(hbd p q).2, (hbd p q).1⟩⟩

/-- Reflexivity of `DoubleCoarseEquiv`. -/
@[refl]
theorem Papers.arxiv_2212_01863.DoubleCoarseEquiv.refl
    (ρ : CompatibleDoubleMetric X) : DoubleCoarseEquiv ρ ρ :=
  ⟨id, monotone_id, fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩

/-- Transitivity of `DoubleCoarseEquiv`. -/
theorem Papers.arxiv_2212_01863.DoubleCoarseEquiv.trans
    {ρ σ τ : CompatibleDoubleMetric X} (h₁ : DoubleCoarseEquiv ρ σ)
    (h₂ : DoubleCoarseEquiv σ τ) : DoubleCoarseEquiv ρ τ := by
  rcases h₁ with ⟨φ₁, hφ₁, hbd₁⟩
  rcases h₂ with ⟨φ₂, hφ₂, hbd₂⟩
  refine ⟨fun t ↦ max (φ₁ (φ₂ t)) (φ₂ (φ₁ t)),
    fun _ _ hab ↦ max_le_max (hφ₁ (hφ₂ hab)) (hφ₂ (hφ₁ hab)), fun p q ↦ ?_⟩
  exact ⟨((hbd₁ p q).1.trans (hφ₁ (hbd₂ p q).1)).trans (le_max_left _ _),
    ((hbd₂ p q).2.trans (hφ₂ (hbd₁ p q).2)).trans (le_max_right _ _)⟩

private def doubleStepSeq (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | n + 1 => max (doubleStepSeq f n) (f (n + 1))

private lemma doubleStepSeq_mono (f : ℕ → ℝ) : Monotone (doubleStepSeq f) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

private lemma le_doubleStepSeq (f : ℕ → ℝ) : ∀ n : ℕ, f n ≤ doubleStepSeq f n
  | 0 => le_rfl
  | _ + 1 => le_max_right _ _

/-- `DoubleCoarseEquiv ρ σ` holds if and only if the induced bounded-metric `CoarseSpace`
structures on `DoubleSpace` (transported to `X × Bool`) coincide. -/
theorem Papers.arxiv_2212_01863.doubleCoarseEquiv_iff_coarseSpace_eq
    (ρ σ : CompatibleDoubleMetric X) :
    DoubleCoarseEquiv ρ σ ↔
      @CoarseSpace.comap (X × Bool) (DoubleSpace ρ) (fun p ↦ ⟨p⟩)
          (CoarseSpace.ofPseudoMetricSpace (DoubleSpace ρ)) =
        @CoarseSpace.comap (X × Bool) (DoubleSpace σ) (fun p ↦ ⟨p⟩)
          (CoarseSpace.ofPseudoMetricSpace (DoubleSpace σ)) := by
  constructor
  · rintro ⟨φ, hφ, hbd⟩
    ext E
    simp only [CoarseSpace.isControlled_comap_iff, CoarseSpace.isControlled_ofPseudoMetricSpace_iff]
    constructor <;> rintro ⟨R, _, hR⟩
    · refine ⟨max 0 (φ R), le_max_left _ _, ?_⟩
      rintro _ ⟨⟨p, q⟩, hp, rfl⟩
      exact ((hbd p q).2.trans (hφ (hR (⟨p⟩, ⟨q⟩) ⟨⟨p, q⟩, hp, rfl⟩))).trans (le_max_right _ _)
    · refine ⟨max 0 (φ R), le_max_left _ _, ?_⟩
      rintro _ ⟨⟨p, q⟩, hp, rfl⟩
      exact ((hbd p q).1.trans (hφ (hR (⟨p⟩, ⟨q⟩) ⟨⟨p, q⟩, hp, rfl⟩))).trans (le_max_right _ _)
  · intro heq
    have hdir : ∀ R ≥ 0, ∃ S ≥ 0, ∀ p q : X × Bool, ρ.toDist p q ≤ R → σ.toDist p q ≤ S := by
      intro R hR
      let E : SetRel (X × Bool) (X × Bool) := {pq | ρ.toDist pq.1 pq.2 ≤ R}
      have hE₁ : @CoarseSpace.IsControlled (X × Bool)
          (@CoarseSpace.comap (X × Bool) (DoubleSpace ρ) (fun p ↦ ⟨p⟩)
            (CoarseSpace.ofPseudoMetricSpace (DoubleSpace ρ))) E := by
        rw [CoarseSpace.isControlled_comap_iff, CoarseSpace.isControlled_ofPseudoMetricSpace_iff]
        exact ⟨R, hR, fun _ ⟨⟨_, _⟩, hp, h⟩ ↦ h ▸ hp⟩
      have hE₂ : @CoarseSpace.IsControlled (X × Bool)
          (@CoarseSpace.comap (X × Bool) (DoubleSpace σ) (fun p ↦ ⟨p⟩)
            (CoarseSpace.ofPseudoMetricSpace (DoubleSpace σ))) E := heq ▸ hE₁
      rw [CoarseSpace.isControlled_comap_iff,
        CoarseSpace.isControlled_ofPseudoMetricSpace_iff] at hE₂
      rcases hE₂ with ⟨S, hS₀, hS⟩
      exact ⟨S, hS₀, fun p q hpq ↦ hS (⟨p⟩, ⟨q⟩) ⟨(p, q), hpq, rfl⟩⟩
    have hrev : ∀ R ≥ 0, ∃ S ≥ 0, ∀ p q : X × Bool, σ.toDist p q ≤ R → ρ.toDist p q ≤ S := by
      intro R hR
      let E : SetRel (X × Bool) (X × Bool) := {pq | σ.toDist pq.1 pq.2 ≤ R}
      have hE₂ : @CoarseSpace.IsControlled (X × Bool)
          (@CoarseSpace.comap (X × Bool) (DoubleSpace σ) (fun p ↦ ⟨p⟩)
            (CoarseSpace.ofPseudoMetricSpace (DoubleSpace σ))) E := by
        rw [CoarseSpace.isControlled_comap_iff, CoarseSpace.isControlled_ofPseudoMetricSpace_iff]
        exact ⟨R, hR, fun _ ⟨⟨_, _⟩, hp, h⟩ ↦ h ▸ hp⟩
      have hE₁ : @CoarseSpace.IsControlled (X × Bool)
          (@CoarseSpace.comap (X × Bool) (DoubleSpace ρ) (fun p ↦ ⟨p⟩)
            (CoarseSpace.ofPseudoMetricSpace (DoubleSpace ρ))) E := heq.symm ▸ hE₂
      rw [CoarseSpace.isControlled_comap_iff,
        CoarseSpace.isControlled_ofPseudoMetricSpace_iff] at hE₁
      rcases hE₁ with ⟨S, hS₀, hS⟩
      exact ⟨S, hS₀, fun p q hpq ↦ hS (⟨p⟩, ⟨q⟩) ⟨(p, q), hpq, rfl⟩⟩
    choose s₁ _ hs₁ using fun n : ℕ ↦ hdir n (Nat.cast_nonneg n)
    choose s₂ _ hs₂ using fun n : ℕ ↦ hrev n (Nat.cast_nonneg n)
    refine ⟨fun t ↦ max (doubleStepSeq s₁ ⌈t⌉₊) (doubleStepSeq s₂ ⌈t⌉₊),
      fun _ _ hab ↦ max_le_max ((doubleStepSeq_mono s₁) (Nat.ceil_mono hab))
        ((doubleStepSeq_mono s₂) (Nat.ceil_mono hab)), fun p q ↦ ⟨?_, ?_⟩⟩
    · exact ((hs₂ ⌈σ.toDist p q⌉₊ p q (Nat.le_ceil _)).trans
        (le_doubleStepSeq s₂ _)).trans (le_max_right _ _)
    · exact ((hs₁ ⌈ρ.toDist p q⌉₊ p q (Nat.le_ceil _)).trans
        (le_doubleStepSeq s₁ _)).trans (le_max_left _ _)

private lemma doubleCoarseEquiv_of_homeomorph_Ioi
    {ρ σ : Papers.arxiv_2212_01863.CompatibleDoubleMetric X}
    (hφ_exists : ∃ φ : Set.Ioi (0 : ℝ) ≃ₜ Set.Ioi (0 : ℝ), Monotone φ ∧
      ∀ (p q : X × Bool) (hp : 0 < ρ.toDist p q) (hq : 0 < σ.toDist p q),
        ρ.toDist p q ≤ (φ ⟨σ.toDist p q, hq⟩ : ℝ) ∧
          σ.toDist p q ≤ (φ ⟨ρ.toDist p q, hp⟩ : ℝ)) :
    Papers.arxiv_2212_01863.DoubleCoarseEquiv ρ σ := by
  rcases hφ_exists with ⟨φ, hφ_mono, hbd⟩
  let ψ : ℝ → ℝ := fun t ↦ if ht : 0 < t then (φ ⟨t, ht⟩ : ℝ) else 0
  refine ⟨ψ, fun a b hab ↦ ?_, fun p q ↦ ?_⟩
  · by_cases ha : 0 < a
    · have hb : 0 < b := lt_of_lt_of_le ha hab
      simp only [ψ, dite_eq_left ha, dite_eq_left hb]
      exact Subtype.coe_le_coe.mpr (hφ_mono (Subtype.mk_le_mk.mpr hab))
    · by_cases hb : 0 < b
      · simp only [ψ, dite_eq_right ha, dite_eq_left hb]; exact (φ ⟨b, hb⟩).prop.le
      · simp only [ψ, dite_eq_right ha, dite_eq_right hb, le_rfl]
  · by_cases hpq : p = q
    · subst hpq; simp only [ρ.dist_self, σ.dist_self, ψ, lt_irrefl, ↓reduceDIte, le_rfl, and_self]
    · have hρ_pos : 0 < ρ.toDist p q := by
        have htri := ρ.dist_triangle p q p; rw [ρ.dist_self, ρ.dist_comm q p] at htri
        exact lt_of_le_of_ne (by linarith) fun h ↦ hpq (ρ.eq_of_dist_eq_zero h.symm)
      have hσ_pos : 0 < σ.toDist p q := by
        have htri := σ.dist_triangle p q p; rw [σ.dist_self, σ.dist_comm q p] at htri
        exact lt_of_le_of_ne (by linarith) fun h ↦ hpq (σ.eq_of_dist_eq_zero h.symm)
      simpa only [ψ, dite_eq_left hσ_pos, dite_eq_left hρ_pos] using hbd p q hρ_pos hσ_pos

private noncomputable def strictIncStepSeq (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => max 1 (f 0)
  | n + 1 => max (strictIncStepSeq f n + 1) (f (n + 1))

private lemma strictIncStepSeq_strictMono (f : ℕ → ℝ) : StrictMono (strictIncStepSeq f) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    have hge : strictIncStepSeq f n + 1 ≤ strictIncStepSeq f (n + 1) := le_max_left _ _
    linarith

private lemma le_strictIncStepSeq (f : ℕ → ℝ) : ∀ n : ℕ, f n ≤ strictIncStepSeq f n
  | 0 => le_max_right _ _
  | _ + 1 => le_max_right _ _

private lemma natCast_le_strictIncStepSeq (f : ℕ → ℝ) :
    ∀ n : ℕ, (n : ℝ) + 1 ≤ strictIncStepSeq f n
  | 0 => by simp [strictIncStepSeq]
  | n + 1 => by
    have ih := natCast_le_strictIncStepSeq f n
    have hstep : strictIncStepSeq f n + 1 ≤ strictIncStepSeq f (n + 1) := le_max_left _ _
    push_cast; linarith

private noncomputable def homeoRamp (s : ℕ → ℝ) (t : ℝ) : ℝ :=
  s ⌊t⌋₊ + (t - (⌊t⌋₊ : ℝ)) * (s (⌊t⌋₊ + 1) - s ⌊t⌋₊)

private lemma homeoRamp_eq {s : ℕ → ℝ} {k : ℕ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht_lo : (k : ℝ) ≤ t) (ht_hi : t < (k : ℝ) + 1) :
    homeoRamp s t = s k + (t - (k : ℝ)) * (s (k + 1) - s k) := by
  simp only [homeoRamp, (Nat.floor_eq_iff ht0).mpr ⟨ht_lo, ht_hi⟩]

private lemma homeoRamp_piece {s : ℕ → ℝ} {k : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1)) :
    homeoRamp s x = s k + (x - (k : ℝ)) * (s (k + 1) - s k) := by
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · exact homeoRamp_eq ((Nat.cast_nonneg k).trans hx.1) hx.1 hlt
  · have hk1 : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by
      rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl]; exact Nat.floor_natCast _
    simp only [homeoRamp, hk1]; push_cast; ring

private lemma homeoRamp_strictMonoOn {s : ℕ → ℝ} (hs : StrictMono s) :
    StrictMonoOn (homeoRamp s) (Set.Ici (0 : ℝ)) := by
  have hpiece_mono : ∀ k : ℕ, ∀ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1),
      ∀ y ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), x < y → homeoRamp s x < homeoRamp s y := by
    intro k x hx y hy hxy
    rw [homeoRamp_piece hx, homeoRamp_piece hy]
    nlinarith [sub_pos.mpr (hs (Nat.lt_succ_self k))]
  have hstep_le : ∀ a b : ℕ, a ≤ b → ∀ x ∈ Set.Icc (a : ℝ) ((a : ℝ) + 1),
      ∀ y ∈ Set.Icc (b : ℝ) ((b : ℝ) + 1), x < y → homeoRamp s x < homeoRamp s y := by
    intro a b hab
    induction hab with
    | refl => exact hpiece_mono a
    | @step b hab ih =>
      intro x hx y hy hxy
      by_cases hxb : x < (b : ℝ) + 1
      · have h1 := ih x hx ((b : ℝ) + 1)
          ⟨by linarith [show (a : ℝ) ≤ b from Nat.cast_le.mpr hab], le_rfl⟩ hxb
        have h2 : homeoRamp s ((b : ℝ) + 1) ≤ homeoRamp s y := by
          rcases lt_or_eq_of_le (by simpa using hy.1 : (b : ℝ) + 1 ≤ y) with hlt | rfl
          · exact (hpiece_mono (b + 1) ((b : ℝ) + 1)
              ⟨by push_cast; linarith, by push_cast; linarith⟩ y hy hlt).le
          · exact le_rfl
        exact lt_of_lt_of_le h1 h2
      · have hxb_eq : x = (b : ℝ) + 1 := by
          linarith [hx.2, show (a : ℝ) ≤ b from Nat.cast_le.mpr hab]
        subst hxb_eq
        exact hpiece_mono (b + 1) ((b : ℝ) + 1)
          ⟨by push_cast; linarith, by push_cast; linarith⟩ y hy hxy
  intro x hx y hy hxy
  exact hstep_le ⌊x⌋₊ ⌊y⌋₊ (Nat.floor_mono hxy.le)
    x ⟨Nat.floor_le hx, (Nat.lt_floor_add_one x).le⟩
    y ⟨Nat.floor_le hy, (Nat.lt_floor_add_one y).le⟩ hxy

private lemma homeoRamp_continuousOn_Icc (s : ℕ → ℝ) (k : ℕ) :
    ContinuousOn (homeoRamp s) (Set.Icc (0 : ℝ) ((k : ℝ) + 1)) := by
  have hpiece : ∀ m : ℕ, ContinuousOn (homeoRamp s) (Set.Icc (m : ℝ) ((m : ℝ) + 1)) := fun m ↦
    (Continuous.continuousOn (by continuity)).congr fun _ hx ↦ homeoRamp_piece hx
  induction k with
  | zero => simpa using hpiece 0
  | succ m ih =>
    have hU : Set.Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) + 1) =
        Set.Icc (0 : ℝ) ((m : ℝ) + 1) ∪ Set.Icc ((m : ℝ) + 1) (((m + 1 : ℕ) : ℝ) + 1) := by
      ext t; simp only [Set.mem_Icc, Set.mem_union, Nat.cast_succ]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hm : t ≤ (m : ℝ) + 1
        · exact Or.inl ⟨h1, hm⟩
        · exact Or.inr ⟨le_of_not_ge hm, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
          exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) m], by linarith⟩
    rw [hU]
    exact ih.union_of_isClosed (by simpa [Nat.cast_succ] using hpiece (m + 1))
      isClosed_Icc isClosed_Icc

private lemma homeoRamp_surj_Ioi {s : ℕ → ℝ} (hs₀ : s 0 = 0)
    (htop : Filter.Tendsto s Filter.atTop Filter.atTop) :
    Set.Ioi (0 : ℝ) ⊆ homeoRamp s '' Set.Ioi (0 : ℝ) := by
  intro y hy
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp htop y
  have h0 : homeoRamp s 0 = 0 := by
    rw [homeoRamp_eq (k := 0) le_rfl (by norm_num) (by norm_num)]; simp [hs₀]
  have hN_val : y ≤ homeoRamp s (N : ℝ) := by
    rw [homeoRamp_eq (k := N) (Nat.cast_nonneg N) le_rfl (by linarith)]
    simpa using hN N le_rfl
  have hN_le : (N : ℝ) ≤ (N : ℝ) + 1 := by linarith
  have hconn := isPreconnected_Icc.image (homeoRamp s)
    ((homeoRamp_continuousOn_Icc s N).mono (Set.Icc_subset_Icc_right hN_le))
  have hsub := hconn.Icc_subset (Set.mem_image_of_mem _ ⟨le_rfl, Nat.cast_nonneg N⟩)
    (Set.mem_image_of_mem _ ⟨Nat.cast_nonneg N, le_rfl⟩)
  rcases hsub ⟨by linarith [h0, show 0 < y from hy], hN_val⟩ with ⟨t, ⟨ht0, _⟩, rfl⟩
  exact ⟨t, lt_of_le_of_ne ht0 fun h0' ↦ by rw [← h0', h0] at hy; exact lt_irrefl _ hy, rfl⟩

/-- Under $1$-separation ($\rho(x, y') \ge 1$ and $\sigma(x, y') \ge 1$), Roe's coarse equivalence
is equivalent to Manuilov's $(0, \infty)$ monotone homeomorphism definition: there exists a
monotone homeomorphism $\varphi : (0, \infty) \simeq_t (0, \infty)$ such that
$\rho(x, y') \le \varphi(\sigma(x, y'))$ and $\sigma(x, y') \le \varphi(\rho(x, y'))$ for all
$x, y \in X$ (and indeed for all pairs $p, q \in X \times \mathrm{Bool}$). -/
theorem Papers.arxiv_2212_01863.doubleCoarseEquiv_iff_homeomorph_Ioi
    (ρ σ : CompatibleDoubleMetric X)
    (hρ : ∀ x y : X, 1 ≤ ρ.cross x y) (hσ : ∀ x y : X, 1 ≤ σ.cross x y) :
    DoubleCoarseEquiv ρ σ ↔
      ∃ φ : Set.Ioi (0 : ℝ) ≃ₜ Set.Ioi (0 : ℝ), Monotone φ ∧
        ∀ (p q : X × Bool) (hp : 0 < ρ.toDist p q) (hq : 0 < σ.toDist p q),
          ρ.toDist p q ≤ (φ ⟨σ.toDist p q, hq⟩ : ℝ) ∧
            σ.toDist p q ≤ (φ ⟨ρ.toDist p q, hp⟩ : ℝ) := by
  constructor
  · rintro ⟨ψ, hψ_mono, hbd⟩
    let s : ℕ → ℝ := fun n ↦ match n with
      | 0 => 0
      | n + 1 => strictIncStepSeq (fun m ↦ max (m + 2 : ℝ) (ψ (m + 2))) n
    have hs₀ : s 0 = 0 := rfl
    have hs_strict : StrictMono s := by
      intro a b hab
      cases a with
      | zero =>
        cases b with
        | zero => exact (lt_irrefl 0 hab).elim
        | succ b =>
          have h1 := natCast_le_strictIncStepSeq (fun m ↦ max (m + 2 : ℝ) (ψ (m + 2))) b
          dsimp [s]; linarith [Nat.cast_nonneg (α := ℝ) b]
      | succ a =>
        cases b with
        | zero => exact (Nat.not_lt_zero _ hab).elim
        | succ b => exact strictIncStepSeq_strictMono _ (Nat.succ_lt_succ_iff.mp hab)
    have hs_top : Filter.Tendsto s Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro M; refine ⟨⌈max 0 M⌉₊ + 1, fun n hn ↦ ?_⟩
      cases n with
      | zero => exact (Nat.not_succ_le_zero _ hn).elim
      | succ m =>
        have h1 := natCast_le_strictIncStepSeq (fun m ↦ max (m + 2 : ℝ) (ψ (m + 2))) m
        have hM : max 0 M ≤ (m : ℝ) := (Nat.le_ceil _).trans
          (by exact_mod_cast Nat.succ_le_succ_iff.mp hn)
        dsimp [s]; linarith [le_max_right 0 M]
    have hpos_Ioi : ∀ x : Set.Ioi (0 : ℝ), 0 < homeoRamp s x.val := fun x ↦ by
      have h0 : homeoRamp s 0 = 0 := by
        rw [homeoRamp_eq (k := 0) le_rfl (by norm_num) (by norm_num)]; simp [s]
      linarith [homeoRamp_strictMonoOn hs_strict le_rfl x.prop.le x.prop]
    let f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) := fun x ↦ ⟨homeoRamp s x.val, hpos_Ioi x⟩
    have hf_strict : StrictMono f := fun _ _ hxy ↦
      Subtype.mk_lt_mk.mpr (homeoRamp_strictMonoOn hs_strict (by grind) (by grind) hxy)
    have hf_surj : Function.Surjective f := fun ⟨_, hy⟩ ↦
      let ⟨t, ht, h⟩ := homeoRamp_surj_Ioi hs₀ hs_top hy; ⟨⟨t, ht⟩, Subtype.ext h⟩
    let φ_ord := hf_strict.orderIsoOfSurjective f hf_surj
    have h_ge_one : ∀ t : ℝ, 1 ≤ t → t ≤ homeoRamp s t ∧ ψ t ≤ homeoRamp s t := by
      intro t ht1
      have ht0 : 0 ≤ t := by linarith
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.pos_iff_ne_zero.mp ((Nat.le_floor_iff ht0).mpr (by simpa using ht1)))
      have h_ge_sk : s ⌊t⌋₊ ≤ homeoRamp s t := by
        rw [homeoRamp_eq ht0 (Nat.floor_le ht0) (Nat.lt_floor_add_one t)]
        have hdiff : 0 ≤ s (⌊t⌋₊ + 1) - s ⌊t⌋₊ :=
          (sub_pos.mpr (hs_strict (Nat.lt_succ_self ⌊t⌋₊))).le
        have hmul : 0 ≤ (t - (⌊t⌋₊ : ℝ)) * (s (⌊t⌋₊ + 1) - s ⌊t⌋₊) :=
          mul_nonneg (sub_nonneg.mpr (Nat.floor_le ht0)) hdiff
        linarith
      have hle_m := le_strictIncStepSeq (fun k ↦ max (k + 2 : ℝ) (ψ (k + 2))) m
      have ht_le_m2 : t ≤ (m : ℝ) + 2 := by
        have : (⌊t⌋₊ : ℝ) = (m : ℝ) + 1 := by rw [hm]; push_cast; rfl
        linarith [Nat.lt_floor_add_one t]
      have hs_eq : s ⌊t⌋₊ = strictIncStepSeq (fun k ↦ max (k + 2 : ℝ) (ψ (k + 2))) m := by
        rw [hm]
      have hle_s : strictIncStepSeq (fun k ↦ max (k + 2 : ℝ) (ψ (k + 2))) m ≤ homeoRamp s t :=
        hs_eq ▸ h_ge_sk
      exact ⟨(ht_le_m2.trans ((le_max_left _ _).trans hle_m)).trans hle_s,
        ((hψ_mono ht_le_m2).trans ((le_max_right _ _).trans hle_m)).trans hle_s⟩
    have h_pos_all : ∀ t : ℝ, 0 < t → t ≤ homeoRamp s t := fun t ht ↦ by
      by_cases ht1 : 1 ≤ t
      · exact (h_ge_one t ht1).1
      · have hramp := homeoRamp_eq (s := s) (k := 0) ht.le (by simp [ht.le])
          (by simp [lt_of_not_ge ht1])
        have hs1 : 1 ≤ s 1 := by
          simpa [s] using natCast_le_strictIncStepSeq (fun m ↦ max (m + 2 : ℝ) (ψ (m + 2))) 0
        have hs0_eq : s 0 = 0 := hs₀
        have hs1_eq : s (0 + 1) = s 1 := rfl
        rw [hramp, hs0_eq, hs1_eq, zero_add, sub_zero, Nat.cast_zero]
        nlinarith [sub_zero t]
    refine ⟨φ_ord.toHomeomorph, φ_ord.monotone, fun p q hp hq ↦ ?_⟩
    have hφ_eq : ∀ u : ℝ, (hu : 0 < u) → (φ_ord.toHomeomorph ⟨u, hu⟩ : ℝ) = homeoRamp s u :=
      fun _ _ ↦ rfl
    rw [hφ_eq (σ.toDist p q) hq, hφ_eq (ρ.toDist p q) hp]
    rcases p with ⟨x, ⟨⟩⟩ <;> rcases q with ⟨y, ⟨⟩⟩ <;>
      simp only [CompatibleDoubleMetric.toDist_eq] at hp hq ⊢
    · exact ⟨h_pos_all (dist x y) hp, h_pos_all (dist x y) hq⟩
    · exact ⟨(hbd (x, false) (y, true)).1.trans (h_ge_one _ (hσ x y)).2,
        (hbd (x, false) (y, true)).2.trans (h_ge_one _ (hρ x y)).2⟩
    · have h1 := (hbd (x, true) (y, false)).1; have h2 := (hbd (x, true) (y, false)).2
      simp only [CompatibleDoubleMetric.toDist_eq] at h1 h2
      exact ⟨h1.trans (h_ge_one _ (hσ y x)).2, h2.trans (h_ge_one _ (hρ y x)).2⟩
    · exact ⟨h_pos_all (dist x y) hp, h_pos_all (dist x y) hq⟩
  · exact doubleCoarseEquiv_of_homeomorph_Ioi

private lemma counterexample_bddBelow (x y : Set.Ici (0 : ℝ)) :
    BddBelow (Set.range fun z : Set.Ici (0 : ℝ) ↦ dist x z + (1 + (z : ℝ))⁻¹ + dist z y) :=
  ⟨0, by rintro _ ⟨z, rfl⟩; have : 0 ≤ (z : ℝ) := z.prop; positivity⟩

/-- Counterexample showing that without $1$-separation, Manuilov's $(0, \infty)$ homeomorphism
definition does not yield an equivalence / semigroup closure: on $X = [0, \infty)$, let
$\rho(x, y') = \inf_{z \ge 0} [|x - z| + (1 + z)^{-1} + |z - y|]$. Then $\rho$ is a compatible
double metric with $\rho(n, n') \le (1 + n)^{-1} \to 0$, whereas $(\rho \circ \rho^* \circ \rho)$
has cross-distance $\ge 1$, so no homeomorphism $\varphi$ of $(0, \infty)$ can satisfy
$(\rho \circ \rho^* \circ \rho)(x, y') \le \varphi(\rho(x, y'))$ everywhere, even though
$\rho \circ \rho^* \circ \rho \sim_c \rho$ under Roe's coarse equivalence. -/
theorem Papers.arxiv_2212_01863.doubleCoarseEquiv_homeomorph_counterexample :
    ∃ ρ : CompatibleDoubleMetric (Set.Ici (0 : ℝ)),
      DoubleCoarseEquiv (ρ.comp (ρ.inv.comp ρ)) ρ ∧
      ¬ ∃ φ : Set.Ioi (0 : ℝ) ≃ₜ Set.Ioi (0 : ℝ), Monotone φ ∧
        ∀ (x y : Set.Ici (0 : ℝ)) (h : 0 < ρ.cross x y),
          (ρ.comp (ρ.inv.comp ρ)).cross x y ≤ (φ ⟨ρ.cross x y, h⟩ : ℝ) := by
  let w : Set.Ici (0 : ℝ) → ℝ := fun z ↦ (1 + (z : ℝ))⁻¹
  have hw_pos : ∀ z : Set.Ici (0 : ℝ), 0 < w z := fun z ↦
    inv_pos.mpr (by linarith [show 0 ≤ (z : ℝ) from z.prop])
  let c : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ) → ℝ :=
    fun x y ↦ sInf (Set.range fun z : Set.Ici (0 : ℝ) ↦ dist x z + w z + dist z y)
  have hc_pos : ∀ x y : Set.Ici (0 : ℝ), 0 < c x y := fun x y ↦ by
    let R : ℝ := max (x : ℝ) (y : ℝ) + 1
    have hx0 : 0 ≤ (x : ℝ) := x.prop
    have hy0 : 0 ≤ (y : ℝ) := y.prop
    have hR0 : 0 ≤ R := by linarith [le_max_left (x : ℝ) (y : ℝ)]
    have hR_ge1 : 1 ≤ 1 + R := by linarith
    have hmin : (1 + R)⁻¹ ≤ c x y := le_csInf (Set.range_nonempty _) fun _ ⟨z, hz⟩ ↦ by
      rw [← hz]; by_cases hzr : (z : ℝ) ≤ R
      · have hz0 : 0 ≤ (z : ℝ) := z.prop
        have hwz : (1 + R)⁻¹ ≤ w z := inv_anti₀ (by linarith) (by linarith)
        linarith [dist_nonneg (x := x) (y := z), dist_nonneg (x := z) (y := y)]
      · have hxz : 1 ≤ dist x z := by
          have h1 : (x : ℝ) ≤ R - 1 := by linarith [le_max_left (x : ℝ) (y : ℝ)]
          have h2 : R < (z : ℝ) := lt_of_not_ge hzr
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)]
          linarith
        linarith [inv_le_one_of_one_le₀ hR_ge1, hw_pos z, dist_nonneg (x := z) (y := y)]
    exact lt_of_lt_of_le (inv_pos.mpr (by linarith)) hmin
  let ρ : CompatibleDoubleMetric (Set.Ici (0 : ℝ)) := CompatibleDoubleMetric.ofCross c hc_pos
    (fun x z y ↦ by
      have hle' : c x y - dist x z ≤ c z y := le_csInf (Set.range_nonempty _) fun _ ⟨u, hu⟩ ↦ by
        rw [← hu]; have := csInf_le (counterexample_bddBelow x y) ⟨u, rfl⟩
        dsimp only at this; change _ ≤ dist x u + w u + dist u y at this
        linarith [dist_triangle x z u]
      linarith)
    (fun x z y ↦ by
      have hle' : c x y - dist z y ≤ c x z := le_csInf (Set.range_nonempty _) fun _ ⟨u, hu⟩ ↦ by
        rw [← hu]; have := csInf_le (counterexample_bddBelow x y) ⟨u, rfl⟩
        dsimp only at this; change _ ≤ dist x u + w u + dist u y at this
        linarith [dist_triangle u z y]
      linarith)
    (fun x y z ↦ by
      have h1 : ∀ u v : Set.Ici (0 : ℝ),
          dist x y ≤ (dist x u + w u + dist u z) + (dist y v + w v + dist v z) := fun u v ↦ by
        have hxu := dist_triangle x u z; have hzv := dist_triangle z v y
        have hxy := dist_triangle x z y; rw [dist_comm y v, dist_comm z v] at *
        linarith [hw_pos u, hw_pos v]
      have h2 : ∀ u : Set.Ici (0 : ℝ), dist x y - (dist x u + w u + dist u z) ≤ c y z :=
        fun u ↦ le_csInf (Set.range_nonempty _) fun _ ⟨v, hv⟩ ↦ by rw [← hv]; linarith [h1 u v]
      have h3 : dist x y - c y z ≤ c x z :=
        le_csInf (Set.range_nonempty _) fun _ ⟨u, hu⟩ ↦ by rw [← hu]; linarith [h2 u]
      linarith)
    (fun z x y ↦ by
      have h1 : ∀ u v : Set.Ici (0 : ℝ),
          dist x y ≤ (dist z u + w u + dist u x) + (dist z v + w v + dist v y) := fun u v ↦ by
        have hzx := dist_triangle z u x; have hzy := dist_triangle z v y
        have hxy := dist_triangle x z y; rw [dist_comm x z] at hxy; linarith [hw_pos u, hw_pos v]
      have h2 : ∀ u : Set.Ici (0 : ℝ), dist x y - (dist z u + w u + dist u x) ≤ c z y :=
        fun u ↦ le_csInf (Set.range_nonempty _) fun _ ⟨v, hv⟩ ↦ by rw [← hv]; linarith [h1 u v]
      have h3 : dist x y - c z y ≤ c z x :=
        le_csInf (Set.range_nonempty _) fun _ ⟨u, hu⟩ ↦ by rw [← hu]; linarith [h2 u]
      linarith)
  refine ⟨ρ, ?_, ?_⟩
  · rw [doubleCoarseEquiv_iff_cross]
    refine ⟨fun t ↦ 3 * t + 2, fun _ _ hab ↦ by linarith, fun x y ↦ ⟨?_, ?_⟩⟩
    · have h1 := csInf_le (CompatibleDoubleMetric.comp_bddBelow ρ (ρ.inv.comp ρ) x y) ⟨x, rfl⟩
      have h2 := csInf_le (CompatibleDoubleMetric.comp_bddBelow ρ.inv ρ x x) ⟨y, rfl⟩
      rw [← CompatibleDoubleMetric.cross_comp] at h1 h2
      have hinv : ρ.inv.cross y x = ρ.cross x y := rfl
      linarith
    · have h_tri_comp : ρ.cross x y ≤ (ρ.comp (ρ.inv.comp ρ)).cross x y := by
        rw [CompatibleDoubleMetric.cross_comp]
        refine le_csInf (Set.range_nonempty _) fun _ ⟨u, hu⟩ ↦ ?_
        rw [← hu]; dsimp only; rw [CompatibleDoubleMetric.cross_comp]
        have hle2 := le_csInf
          (Set.range_nonempty fun v : Set.Ici (0 : ℝ) ↦ ρ.cross x v + 1 + ρ.inv.cross v u)
          fun _ ⟨v, hv⟩ ↦ by
            rw [← hv]
            have h2 := ρ.cross_le_dist_add_cross x u y
            have h3 := ρ.dist_le_cross_add_cross_left x u v
            have h4 : ρ.inv.cross v u = ρ.cross u v := rfl
            linarith [ρ.cross_pos x v, ρ.cross_pos u v]
        linarith [ρ.cross_le_dist_add_cross x u y]
      exact h_tri_comp.trans (by linarith [ρ.one_le_cross_comp (ρ.inv.comp ρ) x y])
  · rintro ⟨φ, hφ_mono, hbd⟩
    let target : Set.Ioi (0 : ℝ) := φ.symm ⟨1, by norm_num⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ((target : ℝ)⁻¹)
    let x : Set.Ici (0 : ℝ) := ⟨(n : ℝ), Nat.cast_nonneg n⟩
    have hx_le : ρ.cross x x < (target : ℝ) := by
      have hle : ρ.cross x x ≤ (1 + (n : ℝ))⁻¹ := by
        have := csInf_le (counterexample_bddBelow x x) ⟨x, rfl⟩
        simpa [ρ, c, x, w, dist_self] using this
      exact hle.trans_lt ((inv_lt_comm₀ (by positivity) target.prop).mpr (by linarith))
    have h1 := hbd x x (ρ.cross_pos x x)
    have h2 := ρ.one_le_cross_comp (ρ.inv.comp ρ) x x
    have hmono_strict : StrictMono φ := fun _ _ hab ↦
      lt_of_le_of_ne (hφ_mono hab.le) fun heq ↦ hab.ne (φ.injective heq)
    let xpt : Set.Ioi (0 : ℝ) := ⟨ρ.cross x x, ρ.cross_pos x x⟩
    have hlt2 : φ xpt < φ target := hmono_strict (Subtype.mk_lt_mk.mpr hx_le)
    have h3 : (φ xpt : ℝ) < 1 := by simpa [target] using Subtype.coe_lt_coe.mpr hlt2
    linarith

end CoarseEquivalence

section InverseSemigroupStructure

section EquivalenceCongruence

/-- Setoid of compatible double metrics under `DoubleCoarseEquiv`. -/
def Papers.arxiv_2212_01863.doubleCoarseSetoid (X : Type*) [MetricSpace X] :
    Setoid (CompatibleDoubleMetric X) where
  r := DoubleCoarseEquiv
  iseqv := ⟨DoubleCoarseEquiv.refl, DoubleCoarseEquiv.symm, DoubleCoarseEquiv.trans⟩

/-- The quotient `M(X) = CompatibleDoubleMetric X / DoubleCoarseEquiv`. -/
abbrev Papers.arxiv_2212_01863.DoubleMetricSemigroup (X : Type*) [MetricSpace X] : Type _ :=
  Quotient (doubleCoarseSetoid X)

section CongruenceOps

variable {X : Type*} [MetricSpace X]

/-- `DoubleCoarseEquiv` is preserved by involution $\rho \mapsto \rho^*$. -/
theorem Papers.arxiv_2212_01863.DoubleCoarseEquiv.inv
    {ρ σ : CompatibleDoubleMetric X} (h : DoubleCoarseEquiv ρ σ) :
    DoubleCoarseEquiv ρ.inv σ.inv := by
  rw [doubleCoarseEquiv_iff_cross] at h ⊢
  rcases h with ⟨φ, hφ, hbd⟩
  exact ⟨φ, hφ, fun x y ↦ hbd y x⟩

section NonemptyOps

variable [Nonempty X]

/-- `DoubleCoarseEquiv` is a congruence for composition $\rho \circ \sigma$. -/
theorem Papers.arxiv_2212_01863.DoubleCoarseEquiv.comp
    {ρ₁ ρ₂ σ₁ σ₂ : CompatibleDoubleMetric X}
    (hρ : DoubleCoarseEquiv ρ₁ ρ₂) (hσ : DoubleCoarseEquiv σ₁ σ₂) :
    DoubleCoarseEquiv (ρ₁.comp σ₁) (ρ₂.comp σ₂) := by
  rw [doubleCoarseEquiv_iff_cross] at hρ hσ ⊢
  rcases hρ with ⟨φ₁, hφ₁, hbd₁⟩
  rcases hσ with ⟨φ₂, hφ₂, hbd₂⟩
  refine ⟨fun t ↦ φ₁ (t + 1) + φ₂ (t + 1) + 1,
    fun a b hab ↦ by
      linarith [hφ₁ (by linarith : a + 1 ≤ b + 1), hφ₂ (by linarith : a + 1 ≤ b + 1)],
    fun x y ↦ ⟨?_, ?_⟩⟩
  · have hlt : (ρ₂.comp σ₂).cross x y < (ρ₂.comp σ₂).cross x y + 1 := by linarith
    rw [CompatibleDoubleMetric.cross_comp] at hlt
    obtain ⟨_, ⟨u, rfl⟩, _⟩ :=
      (csInf_lt_iff (CompatibleDoubleMetric.comp_bddBelow ρ₂ σ₂ x y) (Set.range_nonempty _)).mp hlt
    have hcs := csInf_le (CompatibleDoubleMetric.comp_bddBelow ρ₁ σ₁ x y) ⟨u, rfl⟩
    rw [CompatibleDoubleMetric.cross_comp]; dsimp only at hcs
    have hσ_le : σ₁.cross x u ≤ φ₂ ((ρ₂.comp σ₂).cross x y + 1) :=
      (hbd₂ x u).1.trans (hφ₂ (by
        rw [CompatibleDoubleMetric.cross_comp]; linarith [ρ₂.cross_pos u y]))
    have hρ_le : ρ₁.cross u y ≤ φ₁ ((ρ₂.comp σ₂).cross x y + 1) :=
      (hbd₁ u y).1.trans (hφ₁ (by
        rw [CompatibleDoubleMetric.cross_comp]; linarith [σ₂.cross_pos x u]))
    linarith
  · have hlt : (ρ₁.comp σ₁).cross x y < (ρ₁.comp σ₁).cross x y + 1 := by linarith
    rw [CompatibleDoubleMetric.cross_comp] at hlt
    obtain ⟨_, ⟨u, rfl⟩, _⟩ :=
      (csInf_lt_iff (CompatibleDoubleMetric.comp_bddBelow ρ₁ σ₁ x y) (Set.range_nonempty _)).mp hlt
    have hcs := csInf_le (CompatibleDoubleMetric.comp_bddBelow ρ₂ σ₂ x y) ⟨u, rfl⟩
    rw [CompatibleDoubleMetric.cross_comp]; dsimp only at hcs
    have hσ_le : σ₂.cross x u ≤ φ₂ ((ρ₁.comp σ₁).cross x y + 1) :=
      (hbd₂ x u).2.trans (hφ₂ (by
        rw [CompatibleDoubleMetric.cross_comp]; linarith [ρ₁.cross_pos u y]))
    have hρ_le : ρ₂.cross u y ≤ φ₁ ((ρ₁.comp σ₁).cross x y + 1) :=
      (hbd₁ u y).2.trans (hφ₁ (by
        rw [CompatibleDoubleMetric.cross_comp]; linarith [σ₁.cross_pos x u]))
    linarith

/-- Strict associativity of composition on compatible double metrics:
$\rho \circ (\sigma \circ \tau) = (\rho \circ \sigma) \circ \tau$. -/
theorem Papers.arxiv_2212_01863.CompatibleDoubleMetric.comp_assoc
    (ρ σ τ : CompatibleDoubleMetric X) :
    (ρ.comp (σ.comp τ)) = ((ρ.comp σ).comp τ) := by
  apply CompatibleDoubleMetric.ext; intro x y
  simp only [CompatibleDoubleMetric.cross_comp]
  apply le_antisymm
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := (csInf_lt_iff
      (CompatibleDoubleMetric.comp_bddBelow (ρ.comp σ) τ x y)
      (Set.range_nonempty _)).mp (lt_add_of_pos_right _ (half_pos hε))
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := (csInf_lt_iff
      (CompatibleDoubleMetric.comp_bddBelow ρ σ u y)
      (Set.range_nonempty _)).mp (lt_add_of_pos_right _ (half_pos hε))
    have h1 := csInf_le (CompatibleDoubleMetric.comp_bddBelow ρ (σ.comp τ) x y) ⟨v, rfl⟩
    have h2 := csInf_le (CompatibleDoubleMetric.comp_bddBelow σ τ x v) ⟨u, rfl⟩
    dsimp only at hu hv h1 h2
    rw [CompatibleDoubleMetric.cross_comp] at hu h1
    change (σ.comp τ).cross x v ≤ τ.cross x u + 1 + σ.cross u v at h2
    change sInf (Set.range fun w : X ↦ (σ.comp τ).cross x w + 1 + ρ.cross w y) ≤
      (σ.comp τ).cross x v + 1 + ρ.cross v y at h1
    change τ.cross x u + 1 + sInf (Set.range fun w : X ↦ σ.cross u w + 1 + ρ.cross w y) <
      sInf (Set.range fun w : X ↦ τ.cross x w + 1 + (ρ.comp σ).cross w y) + ε / 2 at hu
    change σ.cross u v + 1 + ρ.cross v y <
      sInf (Set.range fun w : X ↦ σ.cross u w + 1 + ρ.cross w y) + ε / 2 at hv
    have h_mid : (σ.comp τ).cross x v + 1 + ρ.cross v y <
        sInf (Set.range fun w : X ↦ τ.cross x w + 1 + (ρ.comp σ).cross w y) + ε := by
      linarith
    exact h1.trans_lt h_mid
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := (csInf_lt_iff
      (CompatibleDoubleMetric.comp_bddBelow ρ (σ.comp τ) x y)
      (Set.range_nonempty _)).mp (lt_add_of_pos_right _ (half_pos hε))
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := (csInf_lt_iff
      (CompatibleDoubleMetric.comp_bddBelow σ τ x v)
      (Set.range_nonempty _)).mp (lt_add_of_pos_right _ (half_pos hε))
    have h1 := csInf_le (CompatibleDoubleMetric.comp_bddBelow (ρ.comp σ) τ x y) ⟨u, rfl⟩
    have h2 := csInf_le (CompatibleDoubleMetric.comp_bddBelow ρ σ u y) ⟨v, rfl⟩
    dsimp only at hu hv h1 h2
    rw [CompatibleDoubleMetric.cross_comp] at hv h1
    change (ρ.comp σ).cross u y ≤ σ.cross u v + 1 + ρ.cross v y at h2
    change sInf (Set.range fun w : X ↦ τ.cross x w + 1 + (ρ.comp σ).cross w y) ≤
      τ.cross x u + 1 + (ρ.comp σ).cross u y at h1
    change sInf (Set.range fun w : X ↦ τ.cross x w + 1 + σ.cross w v) + 1 + ρ.cross v y <
      sInf (Set.range fun w : X ↦ (σ.comp τ).cross x w + 1 + ρ.cross w y) + ε / 2 at hv
    change τ.cross x u + 1 + σ.cross u v <
      sInf (Set.range fun w : X ↦ τ.cross x w + 1 + σ.cross w v) + ε / 2 at hu
    have h_mid : τ.cross x u + 1 + (ρ.comp σ).cross u y <
        sInf (Set.range fun w : X ↦ (σ.comp τ).cross x w + 1 + ρ.cross w y) + ε := by
      linarith
    exact h1.trans_lt h_mid

end NonemptyOps

end CongruenceOps

end EquivalenceCongruence

section SemigroupOperations

variable {X : Type*} [MetricSpace X]

/-- Involution `*` on `DoubleMetricSemigroup X` induced by `CompatibleDoubleMetric.inv`. -/
noncomputable instance Papers.arxiv_2212_01863.instStarDoubleMetricSemigroup :
    Star (DoubleMetricSemigroup X) where
  star := Quotient.lift (fun ρ ↦ Quotient.mk (doubleCoarseSetoid X) ρ.inv)
    fun _ _ h ↦ Quotient.sound h.inv

/-- Definitional star involution formula on quotient representatives. -/
theorem Papers.arxiv_2212_01863.doubleMetricSemigroup_star_mk
    (ρ : CompatibleDoubleMetric X) :
    Star.star (Quotient.mk (doubleCoarseSetoid X) ρ) =
      Quotient.mk (doubleCoarseSetoid X) ρ.inv := rfl

section NonemptySemigroup

variable [Nonempty X]

/-- Multiplication on `DoubleMetricSemigroup X` induced by `CompatibleDoubleMetric.comp`. -/
noncomputable instance Papers.arxiv_2212_01863.instMulDoubleMetricSemigroup :
    Mul (DoubleMetricSemigroup X) where
  mul := Quotient.lift₂ (fun ρ σ ↦ Quotient.mk (doubleCoarseSetoid X) (ρ.comp σ))
    fun _ _ _ _ h₁ h₂ ↦ Quotient.sound (h₁.comp h₂)

/-- Definitional multiplication formula on quotient representatives. -/
theorem Papers.arxiv_2212_01863.doubleMetricSemigroup_mul_mk
    (ρ σ : CompatibleDoubleMetric X) :
    Quotient.mk (doubleCoarseSetoid X) ρ * Quotient.mk (doubleCoarseSetoid X) σ =
      Quotient.mk (doubleCoarseSetoid X) (ρ.comp σ) := rfl

end NonemptySemigroup

end SemigroupOperations

section InverseSemigroupInstances

/-- Canonical identity compatible double metric $\rho_X(x, y') = d_X(x, y) + 1$. -/
def Papers.arxiv_2212_01863.idDoubleMetric (X : Type*) [MetricSpace X] :
    CompatibleDoubleMetric X :=
  CompatibleDoubleMetric.ofCross (fun x y ↦ dist x y + 1)
    (fun x y ↦ by linarith [dist_nonneg (x := x) (y := y)])
    (fun x z y ↦ by linarith [dist_triangle x z y])
    (fun x z y ↦ by linarith [dist_triangle x z y])
    (fun x y z ↦ by linarith [dist_triangle x z y, dist_comm z y])
    (fun z x y ↦ by linarith [dist_triangle x z y, dist_comm x z])

@[simp, grind =]
theorem Papers.arxiv_2212_01863.cross_idDoubleMetric {X : Type*} [MetricSpace X] (x y : X) :
    (idDoubleMetric X).cross x y = dist x y + 1 := rfl

/-- Point-based zero compatible double metric
$\rho_{\{x_0\}}(x, y') = d_X(x, x_0) + 1 + d_X(x_0, y)$. -/
def Papers.arxiv_2212_01863.ptDoubleMetric {X : Type*} [MetricSpace X] (x₀ : X) :
    CompatibleDoubleMetric X :=
  CompatibleDoubleMetric.ofCross (fun x y ↦ dist x x₀ + 1 + dist x₀ y)
    (fun x y ↦ by linarith [dist_nonneg (x := x) (y := x₀), dist_nonneg (x := x₀) (y := y)])
    (fun x z y ↦ by linarith [dist_triangle x z x₀])
    (fun x z y ↦ by linarith [dist_triangle x₀ z y])
    (fun x y z ↦ by
      linarith [dist_triangle x x₀ y, dist_comm y x₀, dist_nonneg (x := x₀) (y := z)])
    (fun z x y ↦ by
      linarith [dist_triangle x x₀ y, dist_comm x x₀, dist_nonneg (x := z) (y := x₀)])

@[simp, grind =]
theorem Papers.arxiv_2212_01863.cross_ptDoubleMetric {X : Type*} [MetricSpace X] (x₀ x y : X) :
    (ptDoubleMetric x₀).cross x y = dist x x₀ + 1 + dist x₀ y := rfl

section InstanceDefs

variable {X : Type*} [MetricSpace X]

/-- Identity element $1 = [\rho_X]$ of `DoubleMetricSemigroup X`. -/
instance Papers.arxiv_2212_01863.instOneDoubleMetricSemigroup :
    One (DoubleMetricSemigroup X) where
  one := Quotient.mk (doubleCoarseSetoid X) (idDoubleMetric X)

/-- Definitional formula for `1` in `DoubleMetricSemigroup X`. -/
theorem Papers.arxiv_2212_01863.doubleMetricSemigroup_one_eq :
    (1 : DoubleMetricSemigroup X) = Quotient.mk (doubleCoarseSetoid X) (idDoubleMetric X) := rfl

section NonemptyInstances

variable [Nonempty X]

/-- Zero element $0 = [\rho_{\{x_0\}}]$ of `DoubleMetricSemigroup X`. -/
noncomputable instance Papers.arxiv_2212_01863.instZeroDoubleMetricSemigroup :
    Zero (DoubleMetricSemigroup X) where
  zero := Quotient.mk (doubleCoarseSetoid X) (ptDoubleMetric (Classical.arbitrary X))

/-- Definitional formula for `0` in `DoubleMetricSemigroup X`. -/
theorem Papers.arxiv_2212_01863.doubleMetricSemigroup_zero_eq :
    (0 : DoubleMetricSemigroup X) =
      Quotient.mk (doubleCoarseSetoid X) (ptDoubleMetric (Classical.arbitrary X)) := rfl

/-- Every point-based double metric $\rho_{\{x_0\}}$ represents `0` in `DoubleMetricSemigroup X`. -/
theorem Papers.arxiv_2212_01863.ptDoubleMetric_mk_eq_zero (x₀ : X) :
    Quotient.mk (doubleCoarseSetoid X) (ptDoubleMetric x₀) = 0 := by
  rw [doubleMetricSemigroup_zero_eq]; refine Quotient.sound ?_; change DoubleCoarseEquiv _ _
  rw [doubleCoarseEquiv_iff_cross]
  refine ⟨fun t ↦ t + 2 * dist x₀ (Classical.arbitrary X),
    fun _ _ hab ↦ by linarith, fun x y ↦ ⟨?_, ?_⟩⟩ <;> simp only [cross_ptDoubleMetric]
  · have h1 := dist_triangle x (Classical.arbitrary X) x₀
    have h2 := dist_triangle x₀ (Classical.arbitrary X) y
    rw [dist_comm (Classical.arbitrary X) x₀] at h1
    linarith
  · have h1 := dist_triangle x x₀ (Classical.arbitrary X)
    have h2 := dist_triangle (Classical.arbitrary X) x₀ y
    rw [dist_comm (Classical.arbitrary X) x₀] at h2
    linarith

private lemma cross_comp_inv_comp_self_le
    (ρ : Papers.arxiv_2212_01863.CompatibleDoubleMetric X) (x y : X) :
    (ρ.comp (ρ.inv.comp ρ)).cross x y ≤ 3 * ρ.cross x y + 2 := by
  have h1 := csInf_le
    (Papers.arxiv_2212_01863.CompatibleDoubleMetric.comp_bddBelow ρ (ρ.inv.comp ρ) x y) ⟨x, rfl⟩
  have h2 := csInf_le
    (Papers.arxiv_2212_01863.CompatibleDoubleMetric.comp_bddBelow ρ.inv ρ x x) ⟨y, rfl⟩
  rw [← Papers.arxiv_2212_01863.CompatibleDoubleMetric.cross_comp] at h1 h2
  have hinv : ρ.inv.cross y x = ρ.cross x y := rfl
  linarith

private lemma cross_le_cross_comp_inv_comp_self
    (ρ : Papers.arxiv_2212_01863.CompatibleDoubleMetric X) (x y : X) :
    ρ.cross x y ≤ (ρ.comp (ρ.inv.comp ρ)).cross x y := by
  rw [Papers.arxiv_2212_01863.CompatibleDoubleMetric.cross_comp]
  refine le_csInf (Set.range_nonempty _) fun _ ⟨u, hu⟩ ↦ ?_
  rw [← hu]; dsimp only
  rw [Papers.arxiv_2212_01863.CompatibleDoubleMetric.cross_comp]
  have hle2 := le_csInf (Set.range_nonempty fun v : X ↦ ρ.cross x v + 1 + ρ.inv.cross v u)
    fun _ ⟨v, hv⟩ ↦ by
      rw [← hv]
      have h2 := ρ.cross_le_dist_add_cross x u y
      have h3 := ρ.dist_le_cross_add_cross_left x u v
      have h4 : ρ.inv.cross v u = ρ.cross u v := rfl
      linarith [ρ.cross_pos x v, ρ.cross_pos u v]
  linarith [ρ.cross_le_dist_add_cross x u y]

private lemma isIdempotent_diagonal_control
    {ρ : Papers.arxiv_2212_01863.CompatibleDoubleMetric X}
    (h : Papers.arxiv_2212_01863.DoubleCoarseEquiv (ρ.comp ρ) ρ) :
    ∃ φ : ℝ → ℝ, Monotone φ ∧
      ∀ x y : X, ρ.cross x y ≤ φ (dist x y + ρ.cross x x + ρ.cross y y) ∧
        dist x y + ρ.cross x x + ρ.cross y y ≤ φ (ρ.cross x y) := by
  rw [Papers.arxiv_2212_01863.doubleCoarseEquiv_iff_cross] at h
  rcases h with ⟨φ, hφ, hbd⟩
  have hdiag_le : ∀ x y : X,
      dist x y + ρ.cross x x + ρ.cross y y ≤ 4 * ρ.cross x y + 4 * φ (ρ.cross x y) := by
    intro x y
    have hlt_xy : (ρ.comp ρ).cross x y < φ (ρ.cross x y) + 1 :=
      lt_of_le_of_lt (hbd x y).1 (by linarith)
    rw [Papers.arxiv_2212_01863.CompatibleDoubleMetric.cross_comp] at hlt_xy
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ :=
      (csInf_lt_iff (Papers.arxiv_2212_01863.CompatibleDoubleMetric.comp_bddBelow ρ ρ x y)
        (Set.range_nonempty _)).mp hlt_xy
    have hu1 : ρ.cross x u ≤ φ (ρ.cross x y) := by linarith [ρ.cross_pos u y]
    have hu2 : ρ.cross u y ≤ φ (ρ.cross x y) := by linarith [ρ.cross_pos x u]
    have hdxu := ρ.dist_le_cross_add_cross_left x u y
    have hdyu := ρ.dist_le_cross_add_cross_right x y u
    have hxx := ρ.cross_le_cross_add_dist x u x
    have hyy := ρ.cross_le_dist_add_cross y u y
    have hdu := dist_triangle x u y
    rw [dist_comm u x] at hxx; rw [dist_comm u y] at hdu
    linarith
  refine ⟨fun t ↦ max t (4 * t + 4 * φ t),
    fun _ _ hab ↦ max_le_max hab (by linarith [hφ hab]), fun x y ↦ ⟨?_, ?_⟩⟩
  · exact (by linarith [ρ.cross_le_dist_add_cross x y y, ρ.cross_pos x x] :
      ρ.cross x y ≤ dist x y + ρ.cross x x + ρ.cross y y).trans (le_max_left _ _)
  · exact (hdiag_le x y).trans (le_max_right _ _)

/-- `DoubleMetricSemigroup X` is an `InverseSemigroup` under composition and involution `*`. -/
noncomputable instance Papers.arxiv_2212_01863.instInverseSemigroupDoubleMetricSemigroup :
    InverseSemigroup (DoubleMetricSemigroup X) where
  mul_assoc a b c := by
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    exact Quotient.sound (by rw [CompatibleDoubleMetric.comp_assoc])
  star_involutive a := by
    induction a using Quotient.ind; exact Quotient.sound (by rw [CompatibleDoubleMetric.inv_inv])
  star_mul a b := by
    induction a using Quotient.ind; induction b using Quotient.ind
    exact Quotient.sound (by rw [CompatibleDoubleMetric.inv_comp])
  mul_star_mul_self a := by
    induction a using Quotient.ind with
    | _ ρ =>
      refine Quotient.sound ?_; change DoubleCoarseEquiv _ _; rw [doubleCoarseEquiv_iff_cross]
      refine ⟨fun t ↦ 3 * t + 2, fun _ _ hab ↦ by linarith, fun x y ↦ ⟨?_, ?_⟩⟩ <;>
        rw [← CompatibleDoubleMetric.comp_assoc]
      · exact cross_comp_inv_comp_self_le ρ x y
      · exact (cross_le_cross_comp_inv_comp_self ρ x y).trans
          (by linarith [ρ.cross_pos x y, (ρ.comp (ρ.inv.comp ρ)).cross_pos x y])
  comm_of_idempotent {e f} he hf := by
    induction e using Quotient.ind with | _ ρ =>
    induction f using Quotient.ind with | _ σ =>
      rcases isIdempotent_diagonal_control (Quotient.exact he) with ⟨φ₁, hφ₁, hbd₁⟩
      rcases isIdempotent_diagonal_control (Quotient.exact hf) with ⟨φ₂, hφ₂, hbd₂⟩
      refine Quotient.sound ?_; change DoubleCoarseEquiv _ _; rw [doubleCoarseEquiv_iff_cross]
      refine ⟨fun t ↦ φ₁ (t + 1) + φ₂ (t + 1) + 1,
        fun a b hab ↦ by
          have ha1 : a + 1 ≤ b + 1 := by linarith
          linarith [hφ₁ ha1, hφ₂ ha1],
        fun x y ↦ ⟨?_, ?_⟩⟩
      · have hlt : (σ.comp ρ).cross x y < (σ.comp ρ).cross x y + 1 := by linarith
        rw [CompatibleDoubleMetric.cross_comp] at hlt
        obtain ⟨_, ⟨u, rfl⟩, hu⟩ :=
          (csInf_lt_iff (CompatibleDoubleMetric.comp_bddBelow σ ρ x y)
            (Set.range_nonempty _)).mp hlt
        have hcs := csInf_le (CompatibleDoubleMetric.comp_bddBelow ρ σ x y) ⟨u, rfl⟩
        rw [CompatibleDoubleMetric.cross_comp]; dsimp only at hu hcs
        change sInf (Set.range fun w : X ↦ σ.cross x w + 1 + ρ.cross w y) ≤
          σ.cross x u + 1 + ρ.cross u y at hcs
        have hρ2 : dist x u + ρ.cross u u ≤ φ₁ ((σ.comp ρ).cross x y + 1) := by
          have hle := (hbd₁ x u).2
          have hmono := hφ₁ (show ρ.cross x u ≤ (σ.comp ρ).cross x y + 1 by
            rw [CompatibleDoubleMetric.cross_comp]; linarith [σ.cross_pos u y])
          linarith [ρ.cross_pos x x]
        have hσ2 : dist u y + σ.cross u u ≤ φ₂ ((σ.comp ρ).cross x y + 1) := by
          have hle := (hbd₂ u y).2
          have hmono := hφ₂ (show σ.cross u y ≤ (σ.comp ρ).cross x y + 1 by
            rw [CompatibleDoubleMetric.cross_comp]; linarith [ρ.cross_pos x u])
          linarith [σ.cross_pos y y]
        rw [CompatibleDoubleMetric.cross_comp] at hρ2 hσ2
        have h1 : σ.cross x u ≤ dist x u + σ.cross u u := σ.cross_le_dist_add_cross x u u
        have h2 : ρ.cross u y ≤ ρ.cross u u + dist u y := ρ.cross_le_cross_add_dist u u y
        change sInf (Set.range fun w : X ↦ σ.cross x w + 1 + ρ.cross w y) ≤
          φ₁ (sInf (Set.range fun w : X ↦ ρ.cross x w + 1 + σ.cross w y) + 1) +
            φ₂ (sInf (Set.range fun w : X ↦ ρ.cross x w + 1 + σ.cross w y) + 1) + 1
        linarith
      · have hlt : (ρ.comp σ).cross x y < (ρ.comp σ).cross x y + 1 := by linarith
        rw [CompatibleDoubleMetric.cross_comp] at hlt
        obtain ⟨_, ⟨u, rfl⟩, hu⟩ :=
          (csInf_lt_iff (CompatibleDoubleMetric.comp_bddBelow ρ σ x y)
            (Set.range_nonempty _)).mp hlt
        have hcs := csInf_le (CompatibleDoubleMetric.comp_bddBelow σ ρ x y) ⟨u, rfl⟩
        rw [CompatibleDoubleMetric.cross_comp]; dsimp only at hu hcs
        change sInf (Set.range fun w : X ↦ ρ.cross x w + 1 + σ.cross w y) ≤
          ρ.cross x u + 1 + σ.cross u y at hcs
        have hσ2 : dist x u + σ.cross u u ≤ φ₂ ((ρ.comp σ).cross x y + 1) := by
          have hle := (hbd₂ x u).2
          have hmono := hφ₂ (show σ.cross x u ≤ (ρ.comp σ).cross x y + 1 by
            rw [CompatibleDoubleMetric.cross_comp]; linarith [ρ.cross_pos u y])
          linarith [σ.cross_pos x x]
        have hρ2 : dist u y + ρ.cross u u ≤ φ₁ ((ρ.comp σ).cross x y + 1) := by
          have hle := (hbd₁ u y).2
          have hmono := hφ₁ (show ρ.cross u y ≤ (ρ.comp σ).cross x y + 1 by
            rw [CompatibleDoubleMetric.cross_comp]; linarith [σ.cross_pos x u])
          linarith [ρ.cross_pos y y]
        rw [CompatibleDoubleMetric.cross_comp] at hρ2 hσ2
        have h1 : ρ.cross x u ≤ dist x u + ρ.cross u u := ρ.cross_le_dist_add_cross x u u
        have h2 : σ.cross u y ≤ σ.cross u u + dist u y := σ.cross_le_cross_add_dist u u y
        change sInf (Set.range fun w : X ↦ ρ.cross x w + 1 + σ.cross w y) ≤
          φ₁ (sInf (Set.range fun w : X ↦ σ.cross x w + 1 + ρ.cross w y) + 1) +
            φ₂ (sInf (Set.range fun w : X ↦ σ.cross x w + 1 + ρ.cross w y) + 1) + 1
        linarith

/-- `1 = [idDoubleMetric X]` is a two-sided identity in `DoubleMetricSemigroup X`
(`IsOneIdentity`), avoiding a `Mul` diamond with `InverseSemigroup`. -/
instance Papers.arxiv_2212_01863.instIsOneIdentityDoubleMetricSemigroup :
    IsOneIdentity (DoubleMetricSemigroup X) where
  one_mul a := by
    induction a using Quotient.ind with | _ ρ =>
    rw [doubleMetricSemigroup_one_eq, doubleMetricSemigroup_mul_mk]
    refine Quotient.sound ?_; change DoubleCoarseEquiv _ _; rw [doubleCoarseEquiv_iff_cross]
    refine ⟨fun t ↦ t + 2, fun _ _ hab ↦ by linarith, fun x y ↦ ⟨?_, ?_⟩⟩
    · have hcs := csInf_le (CompatibleDoubleMetric.comp_bddBelow (idDoubleMetric X) ρ x y) ⟨y, rfl⟩
      rw [CompatibleDoubleMetric.cross_comp]; dsimp only at hcs
      rw [cross_idDoubleMetric, dist_self, zero_add] at hcs; linarith
    · rw [CompatibleDoubleMetric.cross_comp]
      have hle : ρ.cross x y ≤ sInf (Set.range fun u : X ↦
          ρ.cross x u + 1 + (idDoubleMetric X).cross u y) := by
        refine le_csInf (Set.range_nonempty _) fun _ ⟨u, hu⟩ ↦ ?_
        rw [← hu]; dsimp only; rw [cross_idDoubleMetric]
        linarith [ρ.cross_le_cross_add_dist x u y]
      change ρ.cross x y ≤ sInf (Set.range fun u : X ↦
        ρ.cross x u + 1 + (idDoubleMetric X).cross u y) + 2
      linarith
  mul_one a := by
    induction a using Quotient.ind with | _ ρ =>
    rw [doubleMetricSemigroup_one_eq, doubleMetricSemigroup_mul_mk]
    refine Quotient.sound ?_; change DoubleCoarseEquiv _ _; rw [doubleCoarseEquiv_iff_cross]
    refine ⟨fun t ↦ t + 2, fun _ _ hab ↦ by linarith, fun x y ↦ ⟨?_, ?_⟩⟩
    · have hcs := csInf_le (CompatibleDoubleMetric.comp_bddBelow ρ (idDoubleMetric X) x y) ⟨x, rfl⟩
      rw [CompatibleDoubleMetric.cross_comp]; dsimp only at hcs
      rw [cross_idDoubleMetric, dist_self, zero_add] at hcs; linarith
    · rw [CompatibleDoubleMetric.cross_comp]
      have hle : ρ.cross x y ≤ sInf (Set.range fun u : X ↦
          (idDoubleMetric X).cross x u + 1 + ρ.cross u y) := by
        refine le_csInf (Set.range_nonempty _) fun _ ⟨u, hu⟩ ↦ ?_
        rw [← hu]; dsimp only; rw [cross_idDoubleMetric]
        linarith [ρ.cross_le_dist_add_cross x u y]
      change ρ.cross x y ≤ sInf (Set.range fun u : X ↦
        (idDoubleMetric X).cross x u + 1 + ρ.cross u y) + 2
      linarith

/-- `0 = [ptDoubleMetric (Classical.arbitrary X)]` is a two-sided absorbing element in
`DoubleMetricSemigroup X` (`IsZeroAbsorbing`), avoiding a `Mul` diamond with `InverseSemigroup`. -/
instance Papers.arxiv_2212_01863.instIsZeroAbsorbingDoubleMetricSemigroup :
    IsZeroAbsorbing (DoubleMetricSemigroup X) where
  zero_mul a := by
    induction a using Quotient.ind with | _ ρ =>
    let x₀ : X := Classical.arbitrary X
    rw [doubleMetricSemigroup_zero_eq, doubleMetricSemigroup_mul_mk]
    refine Quotient.sound ?_; change DoubleCoarseEquiv _ _; rw [doubleCoarseEquiv_iff_cross]
    refine ⟨fun t ↦ 2 * t + 2 * ρ.cross x₀ x₀ + 2, fun _ _ hab ↦ by linarith, fun x y ↦ ⟨?_, ?_⟩⟩
    · have hcs := csInf_le
        (CompatibleDoubleMetric.comp_bddBelow (ptDoubleMetric x₀) ρ x y) ⟨x₀, rfl⟩
      rw [CompatibleDoubleMetric.cross_comp]; dsimp only at hcs
      rw [cross_ptDoubleMetric, dist_self, zero_add] at hcs
      rw [cross_ptDoubleMetric]
      linarith [ρ.cross_le_dist_add_cross x x₀ x₀, dist_nonneg (x := x₀) (y := y),
        dist_nonneg (x := x) (y := x₀), ρ.cross_pos x₀ x₀]
    · rw [CompatibleDoubleMetric.cross_comp, cross_ptDoubleMetric]
      have hle : dist x x₀ + 1 + dist x₀ y - ρ.cross x₀ x₀ ≤
          sInf (Set.range fun u : X ↦ ρ.cross x u + 1 + (ptDoubleMetric x₀).cross u y) := by
        refine le_csInf (Set.range_nonempty _) fun _ ⟨u, hu⟩ ↦ ?_
        rw [← hu]; dsimp only; rw [cross_ptDoubleMetric]
        have hx := ρ.dist_le_cross_add_cross_left x x₀ u
        have hxu := ρ.cross_le_cross_add_dist x₀ x₀ u
        rw [dist_comm u x₀]
        linarith [dist_nonneg (x := x₀) (y := y)]
      have hpos : 0 ≤ sInf (Set.range fun u : X ↦
          ρ.cross x u + 1 + (ptDoubleMetric x₀).cross u y) := by
        refine le_csInf (Set.range_nonempty _) fun _ ⟨u, hu⟩ ↦ ?_
        rw [← hu]; dsimp only; linarith [ρ.cross_pos x u, (ptDoubleMetric x₀).cross_pos u y]
      change dist x x₀ + 1 + dist x₀ y ≤
        2 * sInf (Set.range fun u : X ↦ ρ.cross x u + 1 + (ptDoubleMetric x₀).cross u y) +
          2 * ρ.cross x₀ x₀ + 2
      linarith [ρ.cross_pos x₀ x₀]
  mul_zero a := by
    induction a using Quotient.ind with | _ ρ =>
    let x₀ : X := Classical.arbitrary X
    rw [doubleMetricSemigroup_zero_eq, doubleMetricSemigroup_mul_mk]
    refine Quotient.sound ?_; change DoubleCoarseEquiv _ _; rw [doubleCoarseEquiv_iff_cross]
    refine ⟨fun t ↦ 2 * t + 2 * ρ.cross x₀ x₀ + 2, fun _ _ hab ↦ by linarith, fun x y ↦ ⟨?_, ?_⟩⟩
    · have hcs := csInf_le
        (CompatibleDoubleMetric.comp_bddBelow ρ (ptDoubleMetric x₀) x y) ⟨x₀, rfl⟩
      rw [CompatibleDoubleMetric.cross_comp]; dsimp only at hcs
      rw [cross_ptDoubleMetric, dist_self, add_zero] at hcs
      rw [cross_ptDoubleMetric]
      linarith [ρ.cross_le_cross_add_dist x₀ x₀ y, dist_nonneg (x := x) (y := x₀),
        dist_nonneg (x := x₀) (y := y), ρ.cross_pos x₀ x₀]
    · rw [CompatibleDoubleMetric.cross_comp, cross_ptDoubleMetric]
      have hle : dist x x₀ + 1 + dist x₀ y - ρ.cross x₀ x₀ ≤
          sInf (Set.range fun u : X ↦ (ptDoubleMetric x₀).cross x u + 1 + ρ.cross u y) := by
        refine le_csInf (Set.range_nonempty _) fun _ ⟨u, hu⟩ ↦ ?_
        rw [← hu]; dsimp only; rw [cross_ptDoubleMetric]
        have hy := ρ.dist_le_cross_add_cross_right u x₀ y
        have hux := ρ.cross_le_dist_add_cross u x₀ x₀
        rw [dist_comm u x₀] at hux
        linarith [dist_nonneg (x := x) (y := x₀)]
      have hpos : 0 ≤ sInf (Set.range fun u : X ↦
          (ptDoubleMetric x₀).cross x u + 1 + ρ.cross u y) := by
        refine le_csInf (Set.range_nonempty _) fun _ ⟨u, hu⟩ ↦ ?_
        rw [← hu]; dsimp only; linarith [ρ.cross_pos u y, (ptDoubleMetric x₀).cross_pos x u]
      change dist x x₀ + 1 + dist x₀ y ≤
        2 * sInf (Set.range fun u : X ↦ (ptDoubleMetric x₀).cross x u + 1 + ρ.cross u y) +
          2 * ρ.cross x₀ x₀ + 2
      linarith [ρ.cross_pos x₀ x₀]

/-- Characterization of idempotents $e \in E(M(X))$: $[\rho]$ is idempotent if and only if
$\rho \sim_c \rho_E$ where $\rho_E(x, y') = d_X(x, y) + \rho(x, x') + \rho(y, y')$ (equivalently
$\rho$ is coarsely equivalent to a symmetric double metric determined by its diagonal). -/
theorem Papers.arxiv_2212_01863.isIdempotentElem_doubleMetricSemigroup_iff
    (ρ : CompatibleDoubleMetric X) :
    IsIdempotentElem (Quotient.mk (doubleCoarseSetoid X) ρ) ↔
      ∃ φ : ℝ → ℝ, Monotone φ ∧
        ∀ x y : X, ρ.cross x y ≤ φ (dist x y + ρ.cross x x + ρ.cross y y) ∧
          dist x y + ρ.cross x x + ρ.cross y y ≤ φ (ρ.cross x y) := by
  constructor
  · exact fun he ↦ isIdempotent_diagonal_control (Quotient.exact he)
  · rintro ⟨φ, hφ, hbd⟩
    change Quotient.mk (doubleCoarseSetoid X) (ρ.comp ρ) = Quotient.mk (doubleCoarseSetoid X) ρ
    refine Quotient.sound ?_; change DoubleCoarseEquiv _ _; rw [doubleCoarseEquiv_iff_cross]
    refine ⟨fun t ↦ max (t + φ t + 1) (2 * φ t + 2), fun _ _ hab ↦
      max_le_max (by linarith [hφ hab]) (by linarith [hφ hab]), fun x y ↦ ⟨?_, ?_⟩⟩
    · have hcs := csInf_le (CompatibleDoubleMetric.comp_bddBelow ρ ρ x y) ⟨x, rfl⟩
      rw [CompatibleDoubleMetric.cross_comp]; dsimp only at hcs
      have hxx : ρ.cross x x ≤ φ (ρ.cross x y) := by
        linarith [(hbd x y).2, dist_nonneg (x := x) (y := y), ρ.cross_pos y y]
      exact (by linarith : sInf (Set.range fun u : X ↦ ρ.cross x u + 1 + ρ.cross u y) ≤
        ρ.cross x y + φ (ρ.cross x y) + 1).trans (le_max_left _ _)
    · rw [CompatibleDoubleMetric.cross_comp]
      have hlt : sInf (Set.range fun u : X ↦ ρ.cross x u + 1 + ρ.cross u y) <
          sInf (Set.range fun u : X ↦ ρ.cross x u + 1 + ρ.cross u y) + 1 := by linarith
      obtain ⟨_, ⟨u, rfl⟩, hu⟩ :=
        (csInf_lt_iff (CompatibleDoubleMetric.comp_bddBelow ρ ρ x y) (Set.range_nonempty _)).mp hlt
      have h1 : dist x u + ρ.cross u u ≤ φ (ρ.cross x u) := by
        linarith [(hbd x u).2, ρ.cross_pos x x]
      have h2 : dist u y + ρ.cross u u ≤ φ (ρ.cross u y) := by
        linarith [(hbd u y).2, ρ.cross_pos y y]
      have htri : ρ.cross x y ≤ dist x u + ρ.cross u u + dist u y := by
        have hxy := ρ.cross_le_dist_add_cross x u y
        have hux := ρ.cross_le_cross_add_dist u u y
        linarith [ρ.cross_pos u u]
      have hm1 := hφ (show ρ.cross x u ≤
        sInf (Set.range fun v : X ↦ ρ.cross x v + 1 + ρ.cross v y) by linarith [ρ.cross_pos u y])
      have hm2 := hφ (show ρ.cross u y ≤
        sInf (Set.range fun v : X ↦ ρ.cross x v + 1 + ρ.cross v y) by linarith [ρ.cross_pos x u])
      exact (by linarith [ρ.cross_pos u u] : ρ.cross x y ≤
        2 * φ (sInf (Set.range fun v : X ↦ ρ.cross x v + 1 + ρ.cross v y)) + 2).trans
        (le_max_right _ _)

end NonemptyInstances

end InstanceDefs

end InverseSemigroupInstances

end InverseSemigroupStructure
