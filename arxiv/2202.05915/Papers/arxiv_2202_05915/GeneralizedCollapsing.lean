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
# Generalized $\omega$-Metric Collapsing Spaces and Section 3 Conjectures

This module formalizes Section 3 (the open conjectures and generalized modulus framework) of
Thompson and Hemmila, *Collapsing Maps and Quasi-Isometries* (`arXiv:2202.05915`):

1. **$\omega$-Metrics and generalized collapsing spaces**:
   - `IsOmegaMetric`: semimetric satisfying $d(x, z) \le \omega(d(x, y)) + \omega(d(y, z)) + c$,
     bridged to `IsBCMetric` (`isOmegaMetric_bcMetric_iff`) and `IsGeneralizedABCMetric`
     (`isOmegaMetric_generalizedABC_iff`).
   - `GeneralizedCollapsingSpace`: generalized collapsing space omitting the linear
     `pathLipschitz` bound while retaining `fiberBound`, with quotient semimetric
     `GeneralizedCollapsingSpace.collapsedDist` (`isSemimetric_collapsedDist`), embedding
     `CollapsingSpace.toGeneralizedCollapsingSpace`, and the fiber-boundedness necessity theorem
     `GeneralizedCollapsingSpace.dist_retract_le_of_lower_bound`.
   - `nonLipschitzStripCollapsingSpace` and `exists_nonLipschitz_generalizedCollapsingSpace`:
     constructive $2$-Hölder flat collapsing strip failing every linear Lipschitz bound.
2. **Conjectures 3.1 and 3.2**:
   - `ConjectureQuasiIsometryFactorization` (Conjecture 3.1): quasi-isometry factorization into a
     collapsing map and a Lipschitz map.
   - `ConjectureGeneralizedCollapsing` (Conjecture 3.2) and `generalizedCollapsing_theorem`:
     generalized Theorem 2 and Corollary 2.1 under bounded fibers and finite affine-rescaled
     modulus iteration $\Omega = (K \omega(K \cdot + C_0) + C_0)^{[N]}$.

## Main declarations

- `IsOmegaMetric`, `isOmegaMetric_bcMetric_iff`, `isOmegaMetric_generalizedABC_iff`.
- `GeneralizedCollapsingSpace`, `GeneralizedCollapsingSpace.collapsedDist`,
  `GeneralizedCollapsingSpace.isSemimetric_collapsedDist`,
  `GeneralizedCollapsingSpace.dist_retract_le_of_lower_bound`.
- `CollapsingSpace.toGeneralizedCollapsingSpace`, `nonLipschitzStripCollapsingSpace`,
  `exists_nonLipschitz_generalizedCollapsingSpace`.
- `ConjectureQuasiIsometryFactorization`, `ConjectureGeneralizedCollapsing`,
  `generalizedCollapsing_theorem`.
-/

public section

namespace Papers.arxiv_2202_05915

/-! ### Generalized $\omega$-Metrics and Generalized Collapsing Spaces (Section 3) -/

section GeneralizedCollapsing

/-- An $\omega$-metric on $X$ with modulus $\omega : \mathbb{R} \to \mathbb{R}$ and additive
constant $c \ge 0$: a semimetric $d : X \to X \to \mathbb{R}$ satisfying the $\omega$-relaxed
triangle inequality $d(x, z) \le \omega(d(x, y)) + \omega(d(y, z)) + c$ for all $x, y, z \in X$.
At $\omega(t) = b t$ ($b \ge 1$) this recovers $(b, c)$-metrics (`IsBCMetric`), and at
$\omega(t) = a t^2 + b t$ ($a \ge 0, b \ge 1$) this recovers generalized $(a, b, c)$-metrics
(`IsGeneralizedABCMetric`). -/
@[expose]
def IsOmegaMetric {X : Type*} (ω : ℝ → ℝ) (c : ℝ) (d : X → X → ℝ) : Prop :=
  0 ≤ c ∧ Metric.IsSemimetric d ∧
    ∀ x y z : X, d x z ≤ ω (d x y) + ω (d y z) + c

/-- Definitional unfolding of `IsOmegaMetric`. -/
lemma isOmegaMetric_def {X : Type*} (ω : ℝ → ℝ) (c : ℝ) (d : X → X → ℝ) :
    IsOmegaMetric ω c d =
      (0 ≤ c ∧ Metric.IsSemimetric d ∧
        ∀ x y z : X, d x z ≤ ω (d x y) + ω (d y z) + c) :=
  rfl

/-- Logical characterization of `IsOmegaMetric`. -/
@[simp, grind =]
lemma isOmegaMetric_iff {X : Type*} {ω : ℝ → ℝ} {c : ℝ} {d : X → X → ℝ} :
    IsOmegaMetric ω c d ↔
      0 ≤ c ∧ Metric.IsSemimetric d ∧
        ∀ x y z : X, d x z ≤ ω (d x y) + ω (d y z) + c :=
  Iff.rfl

lemma IsOmegaMetric.c_nonneg {X : Type*} {ω : ℝ → ℝ} {c : ℝ} {d : X → X → ℝ}
    (hd : IsOmegaMetric ω c d) : 0 ≤ c := hd.1

lemma IsOmegaMetric.isSemimetric {X : Type*} {ω : ℝ → ℝ} {c : ℝ} {d : X → X → ℝ}
    (hd : IsOmegaMetric ω c d) : Metric.IsSemimetric d := hd.2.1

lemma IsOmegaMetric.nonneg {X : Type*} {ω : ℝ → ℝ} {c : ℝ} {d : X → X → ℝ}
    (hd : IsOmegaMetric ω c d) (x y : X) : 0 ≤ d x y :=
  hd.isSemimetric.nonneg x y

lemma IsOmegaMetric.eq_zero_iff {X : Type*} {ω : ℝ → ℝ} {c : ℝ} {d : X → X → ℝ}
    (hd : IsOmegaMetric ω c d) {x y : X} : d x y = 0 ↔ x = y :=
  hd.isSemimetric.eq_zero_iff

lemma IsOmegaMetric.self {X : Type*} {ω : ℝ → ℝ} {c : ℝ} {d : X → X → ℝ}
    (hd : IsOmegaMetric ω c d) (x : X) : d x x = 0 :=
  hd.isSemimetric.self x

lemma IsOmegaMetric.symm {X : Type*} {ω : ℝ → ℝ} {c : ℝ} {d : X → X → ℝ}
    (hd : IsOmegaMetric ω c d) (x y : X) : d x y = d y x :=
  hd.isSemimetric.comm x y

lemma IsOmegaMetric.triangle {X : Type*} {ω : ℝ → ℝ} {c : ℝ} {d : X → X → ℝ}
    (hd : IsOmegaMetric ω c d) (x y z : X) : d x z ≤ ω (d x y) + ω (d y z) + c :=
  hd.2.2 x y z

/-- Equivalence between `IsBCMetric b c d` and `IsOmegaMetric (b * ·) c d` for $b \ge 1$. -/
theorem isOmegaMetric_bcMetric_iff {X : Type*} {b c : ℝ} {d : X → X → ℝ} (hb : 1 ≤ b) :
    IsOmegaMetric (fun t ↦ b * t) c d ↔ IsBCMetric b c d := by
  simp only [isOmegaMetric_iff, isBCMetric_iff, hb, true_and]
  constructor
  · rintro ⟨hc, hsem, htri⟩
    exact ⟨hc, hsem, fun x y z ↦ by linarith [htri x y z]⟩
  · rintro ⟨hc, hsem, htri⟩
    exact ⟨hc, hsem, fun x y z ↦ by linarith [htri x y z]⟩

/-- Equivalence between `IsGeneralizedABCMetric a b c d` and
`IsOmegaMetric (fun t ↦ a * t ^ 2 + b * t) c d` for $a \ge 0$ and $b \ge 1$. -/
theorem isOmegaMetric_generalizedABC_iff {X : Type*} {a b c : ℝ} {d : X → X → ℝ}
    (ha : 0 ≤ a) (hb : 1 ≤ b) :
    IsOmegaMetric (fun t ↦ a * t ^ 2 + b * t) c d ↔ IsGeneralizedABCMetric a b c d := by
  simp only [isOmegaMetric_iff, isGeneralizedABCMetric_iff, ha, hb, true_and]
  constructor
  · rintro ⟨hc, hsem, htri⟩
    exact ⟨hc, hsem, fun x y z ↦ by linarith [htri x y z]⟩
  · rintro ⟨hc, hsem, htri⟩
    exact ⟨hc, hsem, fun x y z ↦ by linarith [htri x y z]⟩

/-- Generalized collapsing space without a global linear `pathLipschitz` requirement on
`pathDist`. Note that bounded fiber displacement (`fiberBound`) is retained because every
$s \in S$ shares an equivalence class with $\pi(s) \in T$ (so $\rho_\phi([s], [\pi(s)]) = 0$),
which forces $d(s, \pi(s)) \le \Omega(0)$ under any lower bound $d \le \Omega \circ \rho_\phi$
(see `GeneralizedCollapsingSpace.dist_retract_le_of_lower_bound`). -/
@[ext]
structure GeneralizedCollapsingSpace (X : Type*) (d : X → X → ℝ) where
  /-- The collapsing subset $S \subseteq X$. -/
  collapseSet : Set X
  /-- Nonemptiness of $S$. -/
  collapseSet_nonempty : collapseSet.Nonempty
  /-- The transverse retract subset $T \subseteq S$. -/
  retractSet : Set X
  /-- Inclusion $T \subseteq S$. -/
  retractSet_subset : retractSet ⊆ collapseSet
  /-- Fiber retraction $\pi : S \to T$ assigning each $x \in S$ to $x' = T \cap [x]$. -/
  retract : collapseSet → retractSet
  /-- `retract` fixes every point of $T$. -/
  retract_self : ∀ t : retractSet, retract ⟨t.1, retractSet_subset t.2⟩ = t
  /-- Distance $r_x$ from $x \in X$ to $S$. -/
  distToSet : X → ℝ
  /-- Nonnegativity $r_x \ge 0$. -/
  distToSet_nonneg : ∀ x : X, 0 ≤ distToSet x
  /-- Vanishing characterization $r_x = 0 \iff x \in S$. -/
  distToSet_eq_zero_iff : ∀ x : X, distToSet x = 0 ↔ x ∈ collapseSet
  /-- Infimal bound $r_x \le d(x, s)$ for all $s \in S$. -/
  distToSet_le : ∀ x : X, ∀ s ∈ collapseSet, distToSet x ≤ d x s
  /-- Closest-point projection $x \mapsto x_S \in S$ realizing $d(x, x_S) = r_x$. -/
  projS : X → collapseSet
  /-- Realization of $r_x$: $d(x, x_S) = r_x$. -/
  dist_projS : ∀ x : X, d x (projS x).1 = distToSet x
  /-- Unique closest-fiber invariance across all closest points in $S$. -/
  unique_closest_fiber : ∀ (x : X) (s : collapseSet),
    d x s.1 = distToSet x → retract s = retract (projS x)
  /-- Intrinsic path distance $d_T$ on $T$. -/
  pathDist : retractSet → retractSet → ℝ
  /-- $d_T$ is a semimetric on $T$. -/
  isSemimetric_pathDist : Metric.IsSemimetric pathDist
  /-- Path distance dominates ambient distance on $T$: $d(u, v) \le d_T(u, v)$. -/
  dist_le_pathDist : ∀ u v : retractSet, d u.1 v.1 ≤ pathDist u v
  /-- Upper bound $f \ge 0$ on fiber lengths. -/
  fiberBound : ℝ
  /-- Nonnegativity $f \ge 0$. -/
  fiberBound_nonneg : 0 ≤ fiberBound
  /-- Every point $s \in S$ has distance at most $f$ to its fiber representative $\pi(s) \in T$. -/
  dist_retract_le : ∀ s : collapseSet, d s.1 (retract s).1 ≤ fiberBound

namespace GeneralizedCollapsingSpace

variable {X : Type*} {d : X → X → ℝ} (G : GeneralizedCollapsingSpace X d)

/-- The canonical `Setoid X` determined by `G.retract`. -/
@[expose]
def setoid : Setoid X :=
  ⟨collapsingRel G.retract, equivalence_collapsingRel G.retract⟩

/-- The collapsed quotient space $X^* = X / \sim$. -/
@[expose]
def CollapsedSpace : Type _ := Quotient G.setoid

/-- The collapsing quotient map $\phi : X \to X^*$, $\phi(x) = [x]$. -/
@[expose]
def collapsingMap (x : X) : G.CollapsedSpace := Quotient.mk G.setoid x

/-- Surjectivity of the generalized collapsing map $\phi : X \to X^*$. -/
theorem surjective_collapsingMap : Function.Surjective G.collapsingMap :=
  Quotient.mk_surjective

/-- The projected representative $x' = \pi(x_S) \in T$ for any $x \in X$. -/
@[expose]
def rep (x : X) : G.retractSet := G.retract (G.projS x)

lemma projS_of_mem (hd : Metric.IsSemimetric d) {x : X} (hx : x ∈ G.collapseSet) :
    G.projS x = ⟨x, hx⟩ := by
  have hr : G.distToSet x = 0 := (G.distToSet_eq_zero_iff x).mpr hx
  have hd0 : d x (G.projS x).1 = 0 := (G.dist_projS x).trans hr
  exact Subtype.ext (hd.eq_zero_iff.mp hd0).symm

lemma rep_of_mem (hd : Metric.IsSemimetric d) {x : X} (hx : x ∈ G.collapseSet) :
    G.rep x = G.retract ⟨x, hx⟩ := by
  dsimp only [rep]
  rw [G.projS_of_mem hd hx]

/-- Unquotiented generalized collapsed distance formula on $X \times X$. -/
@[expose]
noncomputable def collapsedDistRaw (x y : X) : ℝ :=
  if d x y ≤ G.distToSet x + G.distToSet y then d x y
  else G.pathDist (G.rep x) (G.rep y) + G.distToSet x + G.distToSet y

lemma collapsedDistRaw_self (hd : Metric.IsSemimetric d) (x : X) :
    G.collapsedDistRaw x x = 0 := by
  have hle : d x x ≤ G.distToSet x + G.distToSet x := by
    rw [hd.self]
    linarith [G.distToSet_nonneg x]
  dsimp only [collapsedDistRaw]
  split_ifs
  exact hd.self x

lemma collapsedDistRaw_symm (hd : Metric.IsSemimetric d) (x y : X) :
    G.collapsedDistRaw x y = G.collapsedDistRaw y x := by
  dsimp only [collapsedDistRaw]
  have hd_symm : d x y = d y x := hd.comm x y
  have hp_symm : G.pathDist (G.rep x) (G.rep y) = G.pathDist (G.rep y) (G.rep x) :=
    G.isSemimetric_pathDist.comm _ _
  by_cases h : d x y ≤ G.distToSet x + G.distToSet y
  · have h' : d y x ≤ G.distToSet y + G.distToSet x := by linarith
    split_ifs
    exact hd_symm
  · have h' : ¬ d y x ≤ G.distToSet y + G.distToSet x := by linarith
    split_ifs
    rw [hp_symm]
    ring

lemma collapsedDistRaw_of_mem_left (hd : Metric.IsSemimetric d) {x : X}
    (hx : x ∈ G.collapseSet) (y : X) :
    G.collapsedDistRaw x y = G.pathDist (G.rep x) (G.rep y) + G.distToSet y := by
  have hrx : G.distToSet x = 0 := (G.distToSet_eq_zero_iff x).mpr hx
  have hry_le : G.distToSet y ≤ d y x := G.distToSet_le y x hx
  dsimp only [collapsedDistRaw]
  split_ifs with h
  · have hd_eq : d y x = G.distToSet y := le_antisymm (by rw [hd.comm]; linarith) hry_le
    have hfib : G.retract ⟨x, hx⟩ = G.retract (G.projS y) := G.unique_closest_fiber y ⟨x, hx⟩ hd_eq
    have hrep : G.rep x = G.rep y := (G.rep_of_mem hd hx).trans hfib
    rw [hrep, G.isSemimetric_pathDist.self, zero_add, hd.comm, hd_eq]
  · rw [hrx, add_zero]

lemma collapsedDistRaw_congr_left (hd : Metric.IsSemimetric d) {x₁ x₂ y : X}
    (hx : collapsingRel G.retract x₁ x₂) :
    G.collapsedDistRaw x₁ y = G.collapsedDistRaw x₂ y := by
  rcases hx with rfl | ⟨hx₁, hx₂, hre⟩
  · rfl
  · rw [G.collapsedDistRaw_of_mem_left hd hx₁ y, G.collapsedDistRaw_of_mem_left hd hx₂ y,
      G.rep_of_mem hd hx₁, G.rep_of_mem hd hx₂, hre]

lemma collapsedDistRaw_congr (hd : Metric.IsSemimetric d) {x₁ y₁ x₂ y₂ : X}
    (hx : collapsingRel G.retract x₁ x₂) (hy : collapsingRel G.retract y₁ y₂) :
    G.collapsedDistRaw x₁ y₁ = G.collapsedDistRaw x₂ y₂ := by
  calc
    G.collapsedDistRaw x₁ y₁ = G.collapsedDistRaw x₂ y₁ := G.collapsedDistRaw_congr_left hd hx
    _ = G.collapsedDistRaw y₁ x₂ := G.collapsedDistRaw_symm hd x₂ y₁
    _ = G.collapsedDistRaw y₂ x₂ := G.collapsedDistRaw_congr_left hd hy
    _ = G.collapsedDistRaw x₂ y₂ := G.collapsedDistRaw_symm hd y₂ x₂

/-- The deformed collapsed distance $\rho_\phi : X^* \times X^* \to \mathbb{R}$ on a
generalized collapsing space. -/
@[expose]
noncomputable def collapsedDist (hd : Metric.IsSemimetric d) :
    G.CollapsedSpace → G.CollapsedSpace → ℝ :=
  Quotient.lift₂ G.collapsedDistRaw fun _ _ _ _ hx hy ↦ G.collapsedDistRaw_congr hd hx hy

@[simp]
lemma collapsedDist_mk (hd : Metric.IsSemimetric d) (x y : X) :
    G.collapsedDist hd (G.collapsingMap x) (G.collapsingMap y) = G.collapsedDistRaw x y :=
  rfl

lemma collapsedDist_eq_of_le (hd : Metric.IsSemimetric d) {x y : X}
    (h : d x y ≤ G.distToSet x + G.distToSet y) :
    G.collapsedDist hd (G.collapsingMap x) (G.collapsingMap y) = d x y := by
  rw [collapsedDist_mk]
  dsimp only [collapsedDistRaw]
  split_ifs
  rfl

lemma collapsedDist_eq_of_lt (hd : Metric.IsSemimetric d) {x y : X}
    (h : G.distToSet x + G.distToSet y < d x y) :
    G.collapsedDist hd (G.collapsingMap x) (G.collapsingMap y) =
      G.pathDist (G.rep x) (G.rep y) + G.distToSet x + G.distToSet y := by
  rw [collapsedDist_mk]
  dsimp only [collapsedDistRaw]
  split_ifs with hle
  · linarith
  · rfl

/-- Theorem 1 for `GeneralizedCollapsingSpace`: $(X^*, \rho_\phi)$ is a semimetric space. -/
theorem isSemimetric_collapsedDist (hd : Metric.IsSemimetric d) :
    Metric.IsSemimetric (G.collapsedDist hd) := by
  rw [Metric.isSemimetric_iff]
  refine ⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩
  · refine Quotient.inductionOn₂ u v fun x y ↦ ?_
    change 0 ≤ G.collapsedDistRaw x y
    dsimp only [collapsedDistRaw]
    split_ifs
    · exact hd.nonneg x y
    · have hp := G.isSemimetric_pathDist.nonneg (G.rep x) (G.rep y)
      have hrx := G.distToSet_nonneg x
      have hry := G.distToSet_nonneg y
      linarith
  · refine Quotient.inductionOn₂ u v fun x y ↦ ?_
    change G.collapsedDistRaw x y = 0 ↔ Quotient.mk G.setoid x = Quotient.mk G.setoid y
    constructor
    · intro h0
      dsimp only [collapsedDistRaw] at h0
      split_ifs at h0 with hvic
      · obtain rfl : x = y := hd.eq_zero_iff.mp h0
        rfl
      · have hp := G.isSemimetric_pathDist.nonneg (G.rep x) (G.rep y)
        have hrx := G.distToSet_nonneg x
        have hry := G.distToSet_nonneg y
        have hrx0 : G.distToSet x = 0 := by linarith
        have hry0 : G.distToSet y = 0 := by linarith
        have hp0 : G.pathDist (G.rep x) (G.rep y) = 0 := by linarith
        have hxS : x ∈ G.collapseSet := (G.distToSet_eq_zero_iff x).mp hrx0
        have hyS : y ∈ G.collapseSet := (G.distToSet_eq_zero_iff y).mp hry0
        have hrep_eq : G.rep x = G.rep y := G.isSemimetric_pathDist.eq_zero_iff.mp hp0
        rw [G.rep_of_mem hd hxS, G.rep_of_mem hd hyS] at hrep_eq
        exact Quotient.sound (Or.inr ⟨hxS, hyS, hrep_eq⟩)
    · intro hq
      have hrel : collapsingRel G.retract x y := Quotient.exact hq
      rw [G.collapsedDistRaw_congr hd hrel (Or.inl rfl), G.collapsedDistRaw_self hd y]
  · refine Quotient.inductionOn₂ u v fun x y ↦ ?_
    exact G.collapsedDistRaw_symm hd x y

/-- Every point $s \in S$ collapses to the same quotient point as $\pi(s) \in T$, so
$\rho_\phi([s], [\pi(s)]) = 0$. -/
lemma collapsedDist_retract_eq_zero (hd : Metric.IsSemimetric d) (s : G.collapseSet) :
    G.collapsedDist hd (G.collapsingMap s.1) (G.collapsingMap (G.retract s).1) = 0 := by
  have hrel : collapsingRel G.retract s.1 (G.retract s).1 :=
    Or.inr ⟨s.2, G.retractSet_subset (G.retract s).2, (G.retract_self (G.retract s)).symm⟩
  have hq : G.collapsingMap s.1 = G.collapsingMap (G.retract s).1 := Quotient.sound hrel
  exact (G.isSemimetric_collapsedDist hd).eq_zero_iff.mpr hq

/-- Necessity of bounded fibers for any lower generalized quasi-isometry bound: if
$d(x, y) \le \Omega(\rho_\phi([x], [y]))$ for all $x, y \in X$, then every fiber displacement
$d(s, \pi(s))$ is bounded above by $\Omega(0)$. -/
theorem dist_retract_le_of_lower_bound (hd : Metric.IsSemimetric d) {Ω : ℝ → ℝ}
    (hlo : ∀ x y : X, d x y ≤ Ω (G.collapsedDist hd (G.collapsingMap x) (G.collapsingMap y)))
    (s : G.collapseSet) :
    d s.1 (G.retract s).1 ≤ Ω 0 := by
  have h := hlo s.1 (G.retract s).1
  rwa [G.collapsedDist_retract_eq_zero hd s] at h

end GeneralizedCollapsingSpace

/-- Every `CollapsingSpace X d` embeds canonically into `GeneralizedCollapsingSpace X d`. -/
@[expose]
def CollapsingSpace.toGeneralizedCollapsingSpace {X : Type*} {d : X → X → ℝ}
    (C : CollapsingSpace X d) : GeneralizedCollapsingSpace X d where
  collapseSet := C.collapseSet
  collapseSet_nonempty := C.collapseSet_nonempty
  retractSet := C.retractSet
  retractSet_subset := C.retractSet_subset
  retract := C.retract
  retract_self := C.retract_self
  distToSet := C.distToSet
  distToSet_nonneg := C.distToSet_nonneg
  distToSet_eq_zero_iff := C.distToSet_eq_zero_iff
  distToSet_le := C.distToSet_le
  projS := C.projS
  dist_projS := C.dist_projS
  unique_closest_fiber := C.unique_closest_fiber
  pathDist := C.pathDist
  isSemimetric_pathDist := C.isSemimetric_pathDist
  dist_le_pathDist := C.dist_le_pathDist
  fiberBound := C.fiberBound
  fiberBound_nonneg := C.fiberBound_nonneg
  dist_retract_le := C.dist_retract_le

lemma CollapsingSpace.toGeneralizedCollapsingSpace_collapsedDist {X : Type*} {d : X → X → ℝ}
    (C : CollapsingSpace X d) (hd : Metric.IsSemimetric d) (x y : X) :
    C.toGeneralizedCollapsingSpace.collapsedDist hd
      (C.toGeneralizedCollapsingSpace.collapsingMap x)
      (C.toGeneralizedCollapsingSpace.collapsingMap y) =
      C.collapsedDist hd (C.collapsingMap x) (C.collapsingMap y) :=
  rfl

private def nonLipschitzStripSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | -1 ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ 1}

private def nonLipschitzStripRetractSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p.ofLp 1 = 0}

private noncomputable def nonLipschitzStripRetract
    (s : nonLipschitzStripSet) : nonLipschitzStripRetractSet :=
  ⟨WithLp.toLp 2 ![s.1.ofLp 0, 0], rfl⟩

private noncomputable def nonLipschitzStripProj
    (p : EuclideanSpace ℝ (Fin 2)) : nonLipschitzStripSet :=
  ⟨WithLp.toLp 2 ![p.ofLp 0, max (-1) (min 1 (p.ofLp 1))], by
    change -1 ≤ max (-1) (min 1 (p.ofLp 1)) ∧ max (-1) (min 1 (p.ofLp 1)) ≤ 1
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

private noncomputable def nonLipschitzStripDistToSet
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |p.ofLp 1 - max (-1) (min 1 (p.ofLp 1))|

private lemma abs_sub_unitClamp_le (y z : ℝ) (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    |y - max (-1) (min 1 y)| ≤ |y - z| := by
  rcases lt_trichotomy y (-1) with hlt | rfl | hgt
  · have hmin : min 1 y = y := min_eq_right (by linarith)
    have hmax : max (-1) (min 1 y) = -1 := by rw [hmin]; exact max_eq_left hlt.le
    rw [hmax, abs_of_neg (by linarith), abs_of_neg (by linarith)]
    linarith
  · simp
  · rcases le_total y 1 with hle1 | hgt1
    · have hmin : min 1 y = y := min_eq_right hle1
      have hmax : max (-1) (min 1 y) = y := by rw [hmin]; exact max_eq_right hgt.le
      rw [hmax, sub_self, abs_zero]
      exact abs_nonneg _
    · have hmin : min 1 y = 1 := min_eq_left hgt1
      have hmax : max (-1) (min 1 y) = 1 := by rw [hmin]; exact max_eq_right (by norm_num)
      rw [hmax, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

private lemma dist_nonLipschitzStripProj (p : EuclideanSpace ℝ (Fin 2)) :
    dist p (nonLipschitzStripProj p).1 = nonLipschitzStripDistToSet p := by
  have hsq : dist p (nonLipschitzStripProj p).1 ^ 2 = nonLipschitzStripDistToSet p ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    change dist (p.ofLp 0) (p.ofLp 0) ^ 2 +
      dist (p.ofLp 1) (max (-1) (min 1 (p.ofLp 1))) ^ 2 = _
    simp [nonLipschitzStripDistToSet, Real.dist_eq]
  have h1 := congrArg Real.sqrt hsq
  dsimp only [nonLipschitzStripDistToSet] at h1 ⊢
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (abs_nonneg _)] at h1

private lemma nonLipschitzStripDistToSet_eq_zero_iff (p : EuclideanSpace ℝ (Fin 2)) :
    nonLipschitzStripDistToSet p = 0 ↔ p ∈ nonLipschitzStripSet := by
  rw [nonLipschitzStripDistToSet, abs_eq_zero, sub_eq_zero]
  constructor
  · intro hp
    change -1 ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ 1
    rw [hp]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · rintro ⟨hp1, hp2⟩
    rw [min_eq_right hp2, max_eq_right hp1]

private lemma unique_closest_fiber_nonLipschitzStrip (p : EuclideanSpace ℝ (Fin 2))
    (s : nonLipschitzStripSet) (hs : dist p s.1 = nonLipschitzStripDistToSet p) :
    nonLipschitzStripRetract s = nonLipschitzStripRetract (nonLipschitzStripProj p) := by
  have hs1 : -1 ≤ s.1.ofLp 1 ∧ s.1.ofLp 1 ≤ 1 := s.2
  have hclamp : nonLipschitzStripDistToSet p ≤ |p.ofLp 1 - s.1.ofLp 1| :=
    abs_sub_unitClamp_le (p.ofLp 1) (s.1.ofLp 1) hs1.1 hs1.2
  have hsq : |p.ofLp 0 - s.1.ofLp 0| ^ 2 + |p.ofLp 1 - s.1.ofLp 1| ^ 2 =
      nonLipschitzStripDistToSet p ^ 2 := by
    have h1 := congrArg (fun r : ℝ ↦ r ^ 2) hs
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq] at h1
    exact h1
  have hclamp_sq : nonLipschitzStripDistToSet p ^ 2 ≤ |p.ofLp 1 - s.1.ofLp 1| ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hclamp 2
  have hx_sq : |p.ofLp 0 - s.1.ofLp 0| ^ 2 ≤ 0 := by linarith
  have hx_abs : |p.ofLp 0 - s.1.ofLp 0| = 0 :=
    le_antisymm (by nlinarith [abs_nonneg (p.ofLp 0 - s.1.ofLp 0)]) (abs_nonneg _)
  have hx_eq : s.1.ofLp 0 = p.ofLp 0 := (sub_eq_zero.mp (abs_eq_zero.mp hx_abs)).symm
  apply Subtype.ext
  rw [WithLp.ext_iff]
  funext i
  fin_cases i
  · exact hx_eq
  · rfl

/-- Constructive non-Lipschitz ($2$-Hölder) `GeneralizedCollapsingSpace` on the flat strip
$\mathbb{R} \times [-1, 1] \subseteq \mathbb{R}^2$ collapsing vertically onto $\mathbb{R} \times
\{0\}$ with path distance $d_T(u, v) = \mathrm{dist}(u, v)^2 + \mathrm{dist}(u, v)$. -/
noncomputable def nonLipschitzStripCollapsingSpace :
    GeneralizedCollapsingSpace (EuclideanSpace ℝ (Fin 2)) dist where
  collapseSet := nonLipschitzStripSet
  collapseSet_nonempty := ⟨WithLp.toLp 2 ![0, 0], by change (-1 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1; norm_num⟩
  retractSet := nonLipschitzStripRetractSet
  retractSet_subset := fun _ hp ↦ by
    change -1 ≤ _ ∧ _ ≤ 1
    change _ = (0 : ℝ) at hp
    rw [hp]
    norm_num
  retract := nonLipschitzStripRetract
  retract_self := fun t ↦ by
    apply Subtype.ext
    rw [WithLp.ext_iff]
    funext i
    fin_cases i
    · rfl
    · exact t.2.symm
  distToSet := nonLipschitzStripDistToSet
  distToSet_nonneg := fun _ ↦ abs_nonneg _
  distToSet_eq_zero_iff := nonLipschitzStripDistToSet_eq_zero_iff
  distToSet_le := fun p s hs ↦ by
    have hs1 : -1 ≤ s.ofLp 1 ∧ s.ofLp 1 ≤ 1 := hs
    have hclamp : nonLipschitzStripDistToSet p ≤ |p.ofLp 1 - s.ofLp 1| :=
      abs_sub_unitClamp_le (p.ofLp 1) (s.ofLp 1) hs1.1 hs1.2
    have hcoord : |p.ofLp 1 - s.ofLp 1| ≤ dist p s := by
      have hsq : |p.ofLp 1 - s.ofLp 1| ^ 2 ≤ dist p s ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
        nlinarith [sq_nonneg |p.ofLp 0 - s.ofLp 0|]
      exact le_of_sq_le_sq hsq dist_nonneg
    exact hclamp.trans hcoord
  projS := nonLipschitzStripProj
  dist_projS := dist_nonLipschitzStripProj
  unique_closest_fiber := unique_closest_fiber_nonLipschitzStrip
  pathDist := fun u v ↦ dist u.1 v.1 ^ 2 + dist u.1 v.1
  isSemimetric_pathDist := by
    rw [Metric.isSemimetric_iff]
    refine ⟨fun _ _ ↦ by positivity, fun u v ↦ ?_, fun u v ↦ ?_⟩
    · constructor
      · intro h0
        have hd0 : dist u.1 v.1 = 0 :=
          le_antisymm (by nlinarith [sq_nonneg (dist u.1 v.1)]) dist_nonneg
        exact Subtype.ext (dist_eq_zero.mp hd0)
      · rintro rfl
        simp
    · rw [dist_comm u.1 v.1]
  dist_le_pathDist := fun u v ↦ by nlinarith [sq_nonneg (dist u.1 v.1)]
  fiberBound := 1
  fiberBound_nonneg := zero_le_one
  dist_retract_le := fun s ↦ by
    have hs : -1 ≤ s.1.ofLp 1 ∧ s.1.ofLp 1 ≤ 1 := s.2
    have hsq : dist s.1 (nonLipschitzStripRetract s).1 ^ 2 = |s.1.ofLp 1| ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      change dist (s.1.ofLp 0) (s.1.ofLp 0) ^ 2 + dist (s.1.ofLp 1) 0 ^ 2 = _
      simp
    have hdist : dist s.1 (nonLipschitzStripRetract s).1 = |s.1.ofLp 1| := by
      have h1 := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (abs_nonneg _)] at h1
    rw [hdist]
    exact abs_le.mpr hs

private lemma nonLipschitzStripCollapsingSpace_pathDist
    (u v : nonLipschitzStripCollapsingSpace.retractSet) :
    nonLipschitzStripCollapsingSpace.pathDist u v = dist u.1 v.1 ^ 2 + dist u.1 v.1 :=
  rfl

/-- `nonLipschitzStripCollapsingSpace` satisfies the $2$-Hölder quadratic path bound
$d_T(u, v) \le \mathrm{dist}(u, v)^2 + \mathrm{dist}(u, v)$ while failing every linear Lipschitz
bound $d_T(u, v) \le L \, \mathrm{dist}(u, v)$, showing `GeneralizedCollapsingSpace` strictly
generalizes `CollapsingSpace`. -/
theorem exists_nonLipschitz_generalizedCollapsingSpace :
    ∃ G : GeneralizedCollapsingSpace (EuclideanSpace ℝ (Fin 2)) dist,
      (∀ u v : G.retractSet, G.pathDist u v ≤ dist u.1 v.1 ^ 2 + dist u.1 v.1) ∧
      (∀ L : ℝ, ¬ ∀ u v : G.retractSet, G.pathDist u v ≤ L * dist u.1 v.1) := by
  refine ⟨nonLipschitzStripCollapsingSpace,
    fun u v ↦ (nonLipschitzStripCollapsingSpace_pathDist u v).le, fun L hL ↦ ?_⟩
  let R : ℝ := max L 0 + 1
  have hR_pos : 0 < R := by positivity
  have hLR : L < R := by linarith [le_max_left L 0]
  let u : nonLipschitzStripCollapsingSpace.retractSet := ⟨WithLp.toLp 2 ![0, 0], rfl⟩
  let v : nonLipschitzStripCollapsingSpace.retractSet := ⟨WithLp.toLp 2 ![R, 0], rfl⟩
  have hdist_sq : dist u.1 v.1 ^ 2 = R ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    change dist (0 : ℝ) R ^ 2 + dist (0 : ℝ) 0 ^ 2 = _
    simp [Real.dist_eq]
  have hdist : dist u.1 v.1 = R := by
    have h1 := congrArg Real.sqrt hdist_sq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hR_pos.le] at h1
  have hbound : nonLipschitzStripCollapsingSpace.pathDist u v ≤ L * dist u.1 v.1 := hL u v
  rw [nonLipschitzStripCollapsingSpace_pathDist, hdist] at hbound
  nlinarith

end GeneralizedCollapsing

/-! ### Open Conjectures and Generalizations from the Conclusion (Section 3) -/

section SectionThreeConjectures

universe u v

/-- **Conjecture 3.1**: any quasi-isometry between nonempty metric spaces can be expressed as the
composition of a collapsing map and a Lipschitz map (posed as an open conjecture in Section 3 of
`arXiv:2202.05915`). -/
@[expose]
def ConjectureQuasiIsometryFactorization : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] [Nonempty X]
      {K C₀ : ℝ} {f : X → Y},
    Metric.IsQuasiIsometry K C₀ f →
      ∃ (M : MetricCollapsingSpace X) (L : ℝ) (g : M.toCollapsingSpace.CollapsedSpace → Y),
        0 ≤ L ∧
          (∀ a b, dist (g a) (g b) ≤
            L * M.toCollapsingSpace.collapsedDist isBCMetric_dist.isSemimetric a b) ∧
          f = g ∘ M.toCollapsingSpace.collapsingMap

/-- Definitional unfolding of `ConjectureQuasiIsometryFactorization`. -/
lemma conjectureQuasiIsometryFactorization_def :
    ConjectureQuasiIsometryFactorization.{u, v} =
      (∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] [Nonempty X]
          {K C₀ : ℝ} {f : X → Y},
        Metric.IsQuasiIsometry K C₀ f →
          ∃ (M : MetricCollapsingSpace X) (L : ℝ) (g : M.toCollapsingSpace.CollapsedSpace → Y),
            0 ≤ L ∧
              (∀ a b, dist (g a) (g b) ≤
                L * M.toCollapsingSpace.collapsedDist isBCMetric_dist.isSemimetric a b) ∧
              f = g ∘ M.toCollapsingSpace.collapsingMap) :=
  rfl

/-- **Conjecture 3.2**: generalized Theorem 2 and Corollary 2.1 for an $\omega$-metric space
$(X, d)$ and generalized collapsing space (`GeneralizedCollapsingSpace`, retaining bounded fibers
per `GeneralizedCollapsingSpace.dist_retract_le_of_lower_bound`) whose retract path distortion is
governed by a modulus $\omega$ monotone on $[0, \infty)$ with $t \le \omega(t)$ for $t \ge 0$, via
finite affine-rescaled iteration $\Omega = (t \mapsto K \omega(K t + C_0) + C_0)^{[N]}$ ($1 \le N$,
$1 \le K$, $0 \le C_0$). At $\omega(t) = b t$ this keeps $\Omega$ linear, recovering Theorem 2 and
Corollary 2.1; at $\omega(t) = a t^2 + b t$ it keeps $\Omega$ polynomial of bounded degree $2^N$. -/
@[expose]
def ConjectureGeneralizedCollapsing : Prop :=
  ∀ {X : Type u} {c : ℝ} {d : X → X → ℝ} (G : GeneralizedCollapsingSpace X d)
      (ω : ℝ → ℝ),
    (∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → ω x ≤ ω y) →
    (∀ t : ℝ, 0 ≤ t → t ≤ ω t) →
    (hd : IsOmegaMetric ω c d) →
    (∀ u v : G.retractSet, G.pathDist u v ≤ ω (d u.1 v.1)) →
    ∃ (N : ℕ) (K C₀ : ℝ),
      1 ≤ N ∧ 1 ≤ K ∧ 0 ≤ C₀ ∧
        let Ω : ℝ → ℝ := (fun t ↦ K * ω (K * t + C₀) + C₀)^[N]
        (∀ x y : X,
          d x y ≤ Ω (G.collapsedDist hd.isSemimetric
            (G.collapsingMap x) (G.collapsingMap y)) ∧
          G.collapsedDist hd.isSemimetric
            (G.collapsingMap x) (G.collapsingMap y) ≤ Ω (d x y)) ∧
          IsOmegaMetric Ω C₀ (G.collapsedDist hd.isSemimetric)

/-- Definitional unfolding of `ConjectureGeneralizedCollapsing`. -/
lemma conjectureGeneralizedCollapsing_def :
    ConjectureGeneralizedCollapsing.{u} =
      (∀ {X : Type u} {c : ℝ} {d : X → X → ℝ} (G : GeneralizedCollapsingSpace X d)
          (ω : ℝ → ℝ),
        (∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → ω x ≤ ω y) →
        (∀ t : ℝ, 0 ≤ t → t ≤ ω t) →
        (hd : IsOmegaMetric ω c d) →
        (∀ u v : G.retractSet, G.pathDist u v ≤ ω (d u.1 v.1)) →
        ∃ (N : ℕ) (K C₀ : ℝ),
          1 ≤ N ∧ 1 ≤ K ∧ 0 ≤ C₀ ∧
            let Ω : ℝ → ℝ := (fun t ↦ K * ω (K * t + C₀) + C₀)^[N]
            (∀ x y : X,
              d x y ≤ Ω (G.collapsedDist hd.isSemimetric
                (G.collapsingMap x) (G.collapsingMap y)) ∧
              G.collapsedDist hd.isSemimetric
                (G.collapsingMap x) (G.collapsingMap y) ≤ Ω (d x y)) ∧
              IsOmegaMetric Ω C₀ (G.collapsedDist hd.isSemimetric)) :=
  rfl

private lemma le_g_step {ω : ℝ → ℝ} (hω_id : ∀ t : ℝ, 0 ≤ t → t ≤ ω t)
    {K C₀ t : ℝ} (hK : 1 ≤ K) (hC₀ : 0 ≤ C₀) (ht : 0 ≤ t) :
    t ≤ K * ω (K * t + C₀) + C₀ := by
  have h1 : t ≤ K * t + C₀ := by nlinarith
  have h2 : K * t + C₀ ≤ ω (K * t + C₀) := hω_id _ (by positivity)
  have h3 : ω (K * t + C₀) ≤ K * ω (K * t + C₀) + C₀ := by nlinarith
  linarith

private lemma g_step_mono {ω : ℝ → ℝ} (hω_mono : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → ω x ≤ ω y)
    {K C₀ x y : ℝ} (hK : 0 ≤ K) (hC₀ : 0 ≤ C₀) (hx : 0 ≤ x) (hxy : x ≤ y) :
    K * ω (K * x + C₀) + C₀ ≤ K * ω (K * y + C₀) + C₀ := by
  have h1 : 0 ≤ K * x + C₀ := by positivity
  have h2 : K * x + C₀ ≤ K * y + C₀ := by nlinarith
  linarith [mul_le_mul_of_nonneg_left (hω_mono h1 h2) hK]

private lemma le_g_iter {ω : ℝ → ℝ} (hω_id : ∀ t : ℝ, 0 ≤ t → t ≤ ω t)
    {K C₀ : ℝ} (hK : 1 ≤ K) (hC₀ : 0 ≤ C₀) :
    ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → t ≤ (fun s ↦ K * ω (K * s + C₀) + C₀)^[n] t
  | 0, _, _ => le_rfl
  | n + 1, t, ht => by
    rw [Function.iterate_succ_apply']
    have hprev := le_g_iter hω_id hK hC₀ n ht
    exact hprev.trans (le_g_step hω_id hK hC₀ (ht.trans hprev))

private lemma g_iter_mono {ω : ℝ → ℝ} (hω_mono : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → ω x ≤ ω y)
    (hω_id : ∀ t : ℝ, 0 ≤ t → t ≤ ω t) {K C₀ : ℝ} (hK : 1 ≤ K) (hC₀ : 0 ≤ C₀) :
    ∀ (n : ℕ) {x y : ℝ}, 0 ≤ x → x ≤ y →
      (fun s ↦ K * ω (K * s + C₀) + C₀)^[n] x ≤
        (fun s ↦ K * ω (K * s + C₀) + C₀)^[n] y
  | 0, _, _, _, hxy => hxy
  | n + 1, x, y, hx, hxy => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hprev := g_iter_mono hω_mono hω_id hK hC₀ n hx hxy
    have hnn := hx.trans (le_g_iter hω_id hK hC₀ n hx)
    exact g_step_mono hω_mono (zero_le_one.trans hK) hC₀ hnn hprev

private lemma g_iter_le_of_le {ω : ℝ → ℝ} (hω_id : ∀ t : ℝ, 0 ≤ t → t ≤ ω t)
    {K C₀ : ℝ} (hK : 1 ≤ K) (hC₀ : 0 ≤ C₀) {m n : ℕ} (hmn : m ≤ n)
    {t : ℝ} (ht : 0 ≤ t) :
    (fun s ↦ K * ω (K * s + C₀) + C₀)^[m] t ≤
      (fun s ↦ K * ω (K * s + C₀) + C₀)^[n] t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hmn
  rw [Function.iterate_add_apply]
  exact le_g_iter hω_id hK hC₀ k (ht.trans (le_g_iter hω_id hK hC₀ m ht))

private lemma omega_add_omega_le_g {ω : ℝ → ℝ}
    (hω_mono : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → ω x ≤ ω y)
    (hω_id : ∀ t : ℝ, 0 ≤ t → t ≤ ω t) {c K C₀ x y t : ℝ}
    (hc : c ≤ C₀) (hK : (3 : ℝ) ≤ K) (hC₀ : 0 ≤ C₀)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hxt : x ≤ K * t + C₀) (hyt : y ≤ K * t + C₀) (ht : 0 ≤ t) :
    ω x + ω y + c ≤ K * ω (K * t + C₀) + C₀ := by
  have hx' : ω x ≤ ω (K * t + C₀) := hω_mono hx0 hxt
  have hy' : ω y ≤ ω (K * t + C₀) := hω_mono hy0 hyt
  have hω_nn : 0 ≤ ω (K * t + C₀) :=
    (by positivity : 0 ≤ K * t + C₀).trans (hω_id _ (by positivity))
  nlinarith

private lemma omega_le_g {ω : ℝ → ℝ}
    (hω_mono : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → ω x ≤ ω y)
    (hω_id : ∀ t : ℝ, 0 ≤ t → t ≤ ω t) {K C₀ t : ℝ}
    (hK : 1 ≤ K) (hC₀ : 0 ≤ C₀) (ht : 0 ≤ t) :
    ω t ≤ K * ω (K * t + C₀) + C₀ := by
  have harg : t ≤ K * t + C₀ := by nlinarith
  have h1 : ω t ≤ ω (K * t + C₀) := hω_mono ht harg
  have hnn : 0 ≤ ω (K * t + C₀) :=
    (by positivity : 0 ≤ K * t + C₀).trans (hω_id _ (by positivity))
  nlinarith

/-- Verification that `ConjectureGeneralizedCollapsing` holds unconditionally under bounded fibers
(`GeneralizedCollapsingSpace`) and finite modulus iteration ($N = 13$, $K = 3$,
$C_0 = \max(c, f)$). -/
theorem generalizedCollapsing_theorem : ConjectureGeneralizedCollapsing.{u} := by
  intro X c d G ω hω_mono hω_id hd hpath
  let K : ℝ := 3
  let C₀ : ℝ := max c G.fiberBound
  let g : ℝ → ℝ := fun t ↦ K * ω (K * t + C₀) + C₀
  have hK1 : 1 ≤ K := by norm_num [K]
  have hK3 : (3 : ℝ) ≤ K := le_rfl
  have hC₀ : 0 ≤ C₀ := hd.c_nonneg.trans (le_max_left c G.fiberBound)
  have hc_le : c ≤ C₀ := le_max_left c G.fiberBound
  have hf_le : G.fiberBound ≤ C₀ := le_max_right c G.fiberBound
  have hg_retract : ∀ {x y : X} (hx : x ∈ G.collapseSet) (hy : y ∈ G.collapseSet),
      d (G.retract ⟨x, hx⟩).1 (G.retract ⟨y, hy⟩).1 ≤ g^[2] (d x y) := by
    intro x y hx hy
    have hd_nn : 0 ≤ d x y := hd.nonneg x y
    have hstep1 : d x (G.retract ⟨y, hy⟩).1 ≤ g (d x y) := by
      have ht := hd.triangle x y (G.retract ⟨y, hy⟩).1
      have hfib : d y (G.retract ⟨y, hy⟩).1 ≤ G.fiberBound := G.dist_retract_le ⟨y, hy⟩
      have h1 : d x y ≤ K * d x y + C₀ := by nlinarith
      have h2 : d y (G.retract ⟨y, hy⟩).1 ≤ K * d x y + C₀ := by linarith
      exact ht.trans (omega_add_omega_le_g hω_mono hω_id hc_le hK3 hC₀
        hd_nn (hd.nonneg _ _) h1 h2 hd_nn)
    rw [Function.iterate_succ_apply', Function.iterate_one]
    have hg_nn : 0 ≤ g (d x y) := hd_nn.trans (le_g_step hω_id hK1 hC₀ hd_nn)
    have ht := hd.triangle (G.retract ⟨x, hx⟩).1 x (G.retract ⟨y, hy⟩).1
    have hfib : d (G.retract ⟨x, hx⟩).1 x ≤ G.fiberBound := by
      rw [hd.symm]
      exact G.dist_retract_le ⟨x, hx⟩
    have h1 : d (G.retract ⟨x, hx⟩).1 x ≤ K * g (d x y) + C₀ := by linarith
    have h2 : d x (G.retract ⟨y, hy⟩).1 ≤ K * g (d x y) + C₀ := by nlinarith
    exact ht.trans (omega_add_omega_le_g hω_mono hω_id hc_le hK3 hC₀
      (hd.nonneg _ _) (hd.nonneg _ _) h1 h2 hg_nn)
  have hup6 : ∀ x y : X,
      G.collapsedDist hd.isSemimetric (G.collapsingMap x) (G.collapsingMap y) ≤
        g^[6] (d x y) := by
    intro x y
    have hd_nn : 0 ≤ d x y := hd.nonneg x y
    by_cases hvic : d x y ≤ G.distToSet x + G.distToSet y
    · rw [G.collapsedDist_eq_of_le hd.isSemimetric hvic]
      exact le_g_iter hω_id hK1 hC₀ 6 hd_nn
    · push Not at hvic
      rw [G.collapsedDist_eq_of_lt hd.isSemimetric hvic]
      have hrx : 0 ≤ G.distToSet x := G.distToSet_nonneg x
      have hry : 0 ≤ G.distToSet y := G.distToSet_nonneg y
      have hx_xs : d (G.projS x).1 x = G.distToSet x := by
        rw [hd.symm]
        exact G.dist_projS x
      have hy_ys : d y (G.projS y).1 = G.distToSet y := G.dist_projS y
      have hstepA : d x (G.projS y).1 ≤ g (d x y) := by
        have ht := hd.triangle x y (G.projS y).1
        have h1 : d x y ≤ K * d x y + C₀ := by nlinarith
        have h2 : d y (G.projS y).1 ≤ K * d x y + C₀ := by linarith
        exact ht.trans (omega_add_omega_le_g hω_mono hω_id hc_le hK3 hC₀
          hd_nn (hd.nonneg _ _) h1 h2 hd_nn)
      have hstepB : d (G.projS x).1 (G.projS y).1 ≤ g^[2] (d x y) := by
        rw [Function.iterate_succ_apply', Function.iterate_one]
        have hg_nn : 0 ≤ g (d x y) := hd_nn.trans (le_g_step hω_id hK1 hC₀ hd_nn)
        have ht := hd.triangle (G.projS x).1 x (G.projS y).1
        have h1 : d (G.projS x).1 x ≤ K * g (d x y) + C₀ := by
          have hg1 : d x y ≤ g (d x y) := le_g_step hω_id hK1 hC₀ hd_nn
          nlinarith
        have h2 : d x (G.projS y).1 ≤ K * g (d x y) + C₀ := by nlinarith
        exact ht.trans (omega_add_omega_le_g hω_mono hω_id hc_le hK3 hC₀
          (hd.nonneg _ _) (hd.nonneg _ _) h1 h2 hg_nn)
      have hstepC : d (G.rep x).1 (G.rep y).1 ≤ g^[4] (d x y) := by
        have hret := hg_retract (G.projS x).2 (G.projS y).2
        have hmono := g_iter_mono hω_mono hω_id hK1 hC₀ 2 (hd.nonneg _ _) hstepB
        have hcomp : g^[2] (g^[2] (d x y)) = g^[4] (d x y) := by
          rw [← Function.iterate_add_apply]
        change d (G.retract (G.projS x)).1 (G.retract (G.projS y)).1 ≤ _
        linarith
      have hstepD : G.pathDist (G.rep x) (G.rep y) ≤ g^[5] (d x y) := by
        have h4_nn : 0 ≤ g^[4] (d x y) := hd_nn.trans (le_g_iter hω_id hK1 hC₀ 4 hd_nn)
        have hpath_le := hpath (G.rep x) (G.rep y)
        have hωm := hω_mono (hd.nonneg _ _) hstepC
        have hωg := omega_le_g hω_mono hω_id hK1 hC₀ h4_nn
        change _ ≤ g (g^[4] (d x y))
        have hcomb := hpath_le.trans (hωm.trans hωg)
        simpa [Function.iterate_succ_apply'] using hcomb
      have h5_nn : 0 ≤ g^[5] (d x y) := hd_nn.trans (le_g_iter hω_id hK1 hC₀ 5 hd_nn)
      have h_d_le5 : d x y ≤ g^[5] (d x y) := le_g_iter hω_id hK1 hC₀ 5 hd_nn
      have hsum : G.pathDist (G.rep x) (G.rep y) + G.distToSet x + G.distToSet y ≤
          K * g^[5] (d x y) + C₀ := by nlinarith
      have h5_le6 : g^[5] (d x y) ≤ g^[6] (d x y) :=
        g_iter_le_of_le hω_id hK1 hC₀ (by decide : 5 ≤ 6) hd_nn
      have hK5_le6 : K * g^[5] (d x y) + C₀ ≤ g^[6] (d x y) := by
        have hid5 : g^[5] (d x y) ≤ ω (K * g^[5] (d x y) + C₀) := by
          have h1 : g^[5] (d x y) ≤ K * g^[5] (d x y) + C₀ := by nlinarith
          exact h1.trans (hω_id _ (by positivity))
        have h6def : g^[6] (d x y) = K * ω (K * g^[5] (d x y) + C₀) + C₀ :=
          Function.iterate_succ_apply' g 5 (d x y)
        nlinarith
      exact hsum.trans hK5_le6
  have hlo3 : ∀ x y : X,
      d x y ≤ g^[3] (G.collapsedDist hd.isSemimetric (G.collapsingMap x) (G.collapsingMap y)) := by
    intro x y
    let ρ : ℝ := G.collapsedDist hd.isSemimetric (G.collapsingMap x) (G.collapsingMap y)
    have hρ_nn : 0 ≤ ρ := (G.isSemimetric_collapsedDist hd.isSemimetric).nonneg _ _
    by_cases hvic : d x y ≤ G.distToSet x + G.distToSet y
    · have hEq : ρ = d x y := G.collapsedDist_eq_of_le hd.isSemimetric hvic
      rw [← hEq]
      exact le_g_iter hω_id hK1 hC₀ 3 hρ_nn
    · push Not at hvic
      have hEq : ρ = G.pathDist (G.rep x) (G.rep y) + G.distToSet x + G.distToSet y :=
        G.collapsedDist_eq_of_lt hd.isSemimetric hvic
      have hrx : 0 ≤ G.distToSet x := G.distToSet_nonneg x
      have hry : 0 ≤ G.distToSet y := G.distToSet_nonneg y
      have hp_nn : 0 ≤ G.pathDist (G.rep x) (G.rep y) :=
        G.isSemimetric_pathDist.nonneg (G.rep x) (G.rep y)
      have hrx_le : G.distToSet x ≤ ρ := by linarith
      have hry_le : G.distToSet y ≤ ρ := by linarith
      have hrep_le : d (G.rep x).1 (G.rep y).1 ≤ ρ := by
        have := G.dist_le_pathDist (G.rep x) (G.rep y)
        linarith
      have hx_rep : d x (G.rep x).1 ≤ g ρ := by
        have ht := hd.triangle x (G.projS x).1 (G.rep x).1
        have h1 : d x (G.projS x).1 ≤ K * ρ + C₀ := by rw [G.dist_projS x]; nlinarith
        have h2 : d (G.projS x).1 (G.rep x).1 ≤ K * ρ + C₀ := by
          have := G.dist_retract_le (G.projS x)
          change d (G.projS x).1 (G.retract (G.projS x)).1 ≤ _
          linarith
        exact ht.trans (omega_add_omega_le_g hω_mono hω_id hc_le hK3 hC₀
          (hd.nonneg _ _) (hd.nonneg _ _) h1 h2 hρ_nn)
      have hy_rep : d (G.rep y).1 y ≤ g ρ := by
        have ht := hd.triangle (G.rep y).1 (G.projS y).1 y
        have h1 : d (G.rep y).1 (G.projS y).1 ≤ K * ρ + C₀ := by
          rw [hd.symm]
          have := G.dist_retract_le (G.projS y)
          change d (G.projS y).1 (G.retract (G.projS y)).1 ≤ _
          linarith
        have h2 : d (G.projS y).1 y ≤ K * ρ + C₀ := by
          rw [hd.symm, G.dist_projS y]
          nlinarith
        exact ht.trans (omega_add_omega_le_g hω_mono hω_id hc_le hK3 hC₀
          (hd.nonneg _ _) (hd.nonneg _ _) h1 h2 hρ_nn)
      have hg1_nn : 0 ≤ g ρ := hρ_nn.trans (le_g_step hω_id hK1 hC₀ hρ_nn)
      have hrep_y : d (G.rep x).1 y ≤ g^[2] ρ := by
        rw [Function.iterate_succ_apply', Function.iterate_one]
        have ht := hd.triangle (G.rep x).1 (G.rep y).1 y
        have h1 : d (G.rep x).1 (G.rep y).1 ≤ K * g ρ + C₀ := by
          have hρ1 : ρ ≤ g ρ := le_g_step hω_id hK1 hC₀ hρ_nn
          nlinarith
        have h2 : d (G.rep y).1 y ≤ K * g ρ + C₀ := by nlinarith
        exact ht.trans (omega_add_omega_le_g hω_mono hω_id hc_le hK3 hC₀
          (hd.nonneg _ _) (hd.nonneg _ _) h1 h2 hg1_nn)
      have hg2_nn : 0 ≤ g^[2] ρ := hρ_nn.trans (le_g_iter hω_id hK1 hC₀ 2 hρ_nn)
      have ht := hd.triangle x (G.rep x).1 y
      have h1 : d x (G.rep x).1 ≤ K * g^[2] ρ + C₀ := by
        have h12 : g ρ ≤ g^[2] ρ := by
          rw [Function.iterate_succ_apply', Function.iterate_one]
          exact le_g_step hω_id hK1 hC₀ hg1_nn
        nlinarith
      have h2 : d (G.rep x).1 y ≤ K * g^[2] ρ + C₀ := by nlinarith
      have h3def : g^[3] ρ = K * ω (K * g^[2] ρ + C₀) + C₀ :=
        Function.iterate_succ_apply' g 2 ρ
      rw [h3def]
      exact ht.trans (omega_add_omega_le_g hω_mono hω_id hc_le hK3 hC₀
        (hd.nonneg _ _) (hd.nonneg _ _) h1 h2 hg2_nn)
  refine ⟨13, K, C₀, by decide, hK1, hC₀, ?_⟩
  dsimp only
  refine ⟨fun x y ↦ ⟨?_, ?_⟩, hC₀, G.isSemimetric_collapsedDist hd.isSemimetric, ?_⟩
  · have hρ_nn : 0 ≤ G.collapsedDist hd.isSemimetric (G.collapsingMap x) (G.collapsingMap y) :=
      (G.isSemimetric_collapsedDist hd.isSemimetric).nonneg _ _
    exact (hlo3 x y).trans (g_iter_le_of_le hω_id hK1 hC₀ (by decide : 3 ≤ 13) hρ_nn)
  · exact (hup6 x y).trans (g_iter_le_of_le hω_id hK1 hC₀ (by decide : 6 ≤ 13) (hd.nonneg x y))
  · intro a b c'
    obtain ⟨x, rfl⟩ := G.surjective_collapsingMap a
    obtain ⟨y, rfl⟩ := G.surjective_collapsingMap b
    obtain ⟨z, rfl⟩ := G.surjective_collapsingMap c'
    let u : ℝ := G.collapsedDist hd.isSemimetric (G.collapsingMap x) (G.collapsingMap y)
    let v : ℝ := G.collapsedDist hd.isSemimetric (G.collapsingMap y) (G.collapsingMap z)
    let m : ℝ := max u v
    have hu_nn : 0 ≤ u := (G.isSemimetric_collapsedDist hd.isSemimetric).nonneg _ _
    have hv_nn : 0 ≤ v := (G.isSemimetric_collapsedDist hd.isSemimetric).nonneg _ _
    have hm_nn : 0 ≤ m := hu_nn.trans (le_max_left u v)
    have hm6_nn : 0 ≤ g^[6] m := hm_nn.trans (le_g_iter hω_id hK1 hC₀ 6 hm_nn)
    have hxy_m : d x y ≤ g^[6] m := by
      have h1 := (hlo3 x y).trans (g_iter_le_of_le hω_id hK1 hC₀ (by decide : 3 ≤ 6) hu_nn)
      exact h1.trans (g_iter_mono hω_mono hω_id hK1 hC₀ 6 hu_nn (le_max_left u v))
    have hyz_m : d y z ≤ g^[6] m := by
      have h1 := (hlo3 y z).trans (g_iter_le_of_le hω_id hK1 hC₀ (by decide : 3 ≤ 6) hv_nn)
      exact h1.trans (g_iter_mono hω_mono hω_id hK1 hC₀ 6 hv_nn (le_max_right u v))
    have hxz_7 : d x z ≤ g^[7] m := by
      have ht := hd.triangle x y z
      have h1 : d x y ≤ K * g^[6] m + C₀ := by nlinarith
      have h2 : d y z ≤ K * g^[6] m + C₀ := by nlinarith
      have h7def : g^[7] m = K * ω (K * g^[6] m + C₀) + C₀ :=
        Function.iterate_succ_apply' g 6 m
      rw [h7def]
      exact ht.trans (omega_add_omega_le_g hω_mono hω_id hc_le hK3 hC₀
        (hd.nonneg x y) (hd.nonneg y z) h1 h2 hm6_nn)
    have hxz_13 :
        G.collapsedDist hd.isSemimetric (G.collapsingMap x) (G.collapsingMap z) ≤ g^[13] m := by
      have h6 := hup6 x z
      have hmono := g_iter_mono hω_mono hω_id hK1 hC₀ 6 (hd.nonneg x z) hxz_7
      have hcomp : g^[6] (g^[7] m) = g^[13] m := by rw [← Function.iterate_add_apply]
      exact h6.trans (hmono.trans_eq hcomp)
    have hu13_nn : 0 ≤ g^[13] u := hu_nn.trans (le_g_iter hω_id hK1 hC₀ 13 hu_nn)
    have hv13_nn : 0 ≤ g^[13] v := hv_nn.trans (le_g_iter hω_id hK1 hC₀ 13 hv_nn)
    have hm_le : g^[13] m ≤ g^[13] u + g^[13] v + C₀ := by
      rcases le_total u v with huv | hvu
      · have hm_eq : m = v := max_eq_right huv
        rw [hm_eq]
        linarith
      · have hm_eq : m = u := max_eq_left hvu
        rw [hm_eq]
        linarith
    exact hxz_13.trans hm_le

end SectionThreeConjectures

end Papers.arxiv_2202_05915
