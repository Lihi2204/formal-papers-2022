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

public import Papers.arxiv_2212_01863.SubsetDoubleMetric
public import Papers.arxiv_2212_01863.IdempotentSubsemigroup

import Mathlib.Tactic

/-!
# Almost Isometric Maps, Equivalent Subset Idempotents, and the Inverse Semigroup $M(X)_\Phi$

Formalization of Section 3 of V. Manuilov, *Inverse semigroups of metrics on doubles related to
certain subsets* (`arXiv:2212.01863v1`): almost isometric maps and spaces (`IsAlmostIsometric`,
`IsAlmostIdentity`, `AreAlmostIsometric`, `almostIsometricMaps`), equivalence in $M(X)$ of subset
idempotents $[\rho_{\psi(Y)}]$ and $[\rho_{\phi(Y)}]$ for almost isometric maps $\psi, \phi$
(Lemma 3.1), the idempotent family $\Phi = \{[\rho_{\psi(Y)}] : \psi \in \Psi\}$ and inverse
subsemigroup $M(X)_\Phi$, Lemma `\label{lem:existence}` extracting almost isometries from
non-vanishing $[\rho_A] s^* s \neq 0$ (Lemma 3.2), and the bounded-displacement property of
almost isometries of $[0, \infty)$.

## Main declarations

- `Papers.arxiv_2212_01863.IsAlmostIsometric`,
  `Papers.arxiv_2212_01863.IsAlmostIdentity`,
  `Papers.arxiv_2212_01863.AreAlmostIsometric`,
  `Papers.arxiv_2212_01863.almostIsometricMaps`: almost isometric maps, almost identity
  self-maps, almost isometric metric spaces, and the set $AI(Y, X)$.
- `Papers.arxiv_2212_01863.IsAlmostIsometric.areAlmostIsometric_range`: every almost isometric
  map $\psi : Y \to X$ induces an almost isometry between $Y$ and $\psi(Y)$.
- `Papers.arxiv_2212_01863.areEquivalentIdempotents_subsetDoubleMetricClass_of_isAlmostIsometric`:
  Lemma 3.1 proving that $[\rho_{\psi(Y)}]$ and $[\rho_{\phi(Y)}]$ are equivalent idempotents in
  $M(X)$ whenever $\psi, \phi \in AI(Y, X)$.
- `Papers.arxiv_2212_01863.subsetFamily`,
  `Papers.arxiv_2212_01863.isIdempotentFamily_subsetFamily`: the idempotent family
  $\Phi = \{[\rho_{\psi(Y)}] : \psi \in \Psi\} \subseteq E(M(X))$ when $Y$ is unbounded and
  $\Psi \subseteq AI(Y, X)$.
- `Papers.arxiv_2212_01863.exists_almostIsometry_of_mul_star_ne_zero`:
  Lemma `\label{lem:existence}` (Lemma 3.2) constructing almost isometries $f : A \to B$ and
  $g : B \to A$ at bounded $\rho$-cross-distance whenever $s \in M(X)_\Phi$ satisfies
  $[\rho_A] s^* s \neq 0$.
- `Papers.arxiv_2212_01863.IsAlmostIsometric.exists_dist_apply_lt_of_Ici`: every almost isometric
  self-map $f : [0, \infty) \to [0, \infty)$ has uniformly bounded displacement
  $\sup_{t \ge 0} |f(t) - t| < \infty$.

## Source correspondence

- `main.tex`, Section 3 (lines 230–292, including Lemma 3.1 and
  Lemma `\label{lem:existence}`).
-/

public section

namespace Papers.arxiv_2212_01863

/-! ### 1. Almost Isometric Maps and Spaces -/

section AlmostIsometricDefs

/-- A map $f : Y \to X$ between metric spaces is *almost isometric* if there exists $C > 0$ such
that $|d_X(f(x), f(y)) - d_Y(x, y)| < C$ for all $x, y \in Y$. -/
def IsAlmostIsometric {Y X : Type*} [MetricSpace Y] [MetricSpace X] (f : Y → X) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x y : Y, |dist (f x) (f y) - dist x y| < C

/-- Definitional characterization of `IsAlmostIsometric`. -/
@[simp, grind =]
theorem isAlmostIsometric_iff {Y X : Type*} [MetricSpace Y] [MetricSpace X] {f : Y → X} :
    IsAlmostIsometric f ↔ ∃ C : ℝ, 0 < C ∧ ∀ x y : Y, |dist (f x) (f y) - dist x y| < C :=
  Iff.rfl

/-- A self-map $h : X \to X$ on a metric space is an *almost identity* if there exists $C > 0$ such
that $d_X(x, h(x)) < C$ for all $x \in X$. -/
def IsAlmostIdentity {X : Type*} [MetricSpace X] (h : X → X) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : X, dist x (h x) < C

/-- Definitional characterization of `IsAlmostIdentity`. -/
@[simp, grind =]
theorem isAlmostIdentity_iff {X : Type*} [MetricSpace X] {h : X → X} :
    IsAlmostIdentity h ↔ ∃ C : ℝ, 0 < C ∧ ∀ x : X, dist x (h x) < C :=
  Iff.rfl

/-- Two metric spaces $Y_1$ and $Y_2$ are *almost isometric* if there exist almost isometric maps
$f : Y_1 \to Y_2$ and $g : Y_2 \to Y_1$ such that $f \circ g$ and $g \circ f$ are almost
identities on $Y_2$ and $Y_1$, respectively. -/
def AreAlmostIsometric (Y₁ Y₂ : Type*) [MetricSpace Y₁] [MetricSpace Y₂] : Prop :=
  ∃ (f : Y₁ → Y₂) (g : Y₂ → Y₁),
    IsAlmostIsometric f ∧ IsAlmostIsometric g ∧
      IsAlmostIdentity (f ∘ g) ∧ IsAlmostIdentity (g ∘ f)

/-- Definitional characterization of `AreAlmostIsometric`. -/
@[simp, grind =]
theorem areAlmostIsometric_iff (Y₁ Y₂ : Type*) [MetricSpace Y₁] [MetricSpace Y₂] :
    AreAlmostIsometric Y₁ Y₂ ↔
      ∃ (f : Y₁ → Y₂) (g : Y₂ → Y₁),
        IsAlmostIsometric f ∧ IsAlmostIsometric g ∧
          IsAlmostIdentity (f ∘ g) ∧ IsAlmostIdentity (g ∘ f) :=
  Iff.rfl

/-- The set $AI(Y, X)$ of all almost isometric maps from $Y$ to $X$. -/
def almostIsometricMaps (Y X : Type*) [MetricSpace Y] [MetricSpace X] : Set (Y → X) :=
  {f | IsAlmostIsometric f}

/-- Membership characterization for `almostIsometricMaps`. -/
@[simp, grind =]
theorem mem_almostIsometricMaps_iff {Y X : Type*} [MetricSpace Y] [MetricSpace X] {f : Y → X} :
    f ∈ almostIsometricMaps Y X ↔ IsAlmostIsometric f :=
  Iff.rfl

/-- Composition of two almost isometric maps is almost isometric. -/
theorem IsAlmostIsometric.comp {Y₁ Y₂ Y₃ : Type*}
    [MetricSpace Y₁] [MetricSpace Y₂] [MetricSpace Y₃]
    {g : Y₂ → Y₃} {f : Y₁ → Y₂} (hg : IsAlmostIsometric g) (hf : IsAlmostIsometric f) :
    IsAlmostIsometric (g ∘ f) := by
  rcases hg with ⟨C₂, hC₂, hg⟩
  rcases hf with ⟨C₁, hC₁, hf⟩
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun x y ↦ ?_⟩
  have h1 := hg (f x) (f y)
  have h2 := hf x y
  dsimp only [Function.comp_apply]
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith

/-- Composition of two almost identity self-maps is an almost identity. -/
theorem IsAlmostIdentity.comp {X : Type*} [MetricSpace X] {h₁ h₂ : X → X}
    (hh₁ : IsAlmostIdentity h₁) (hh₂ : IsAlmostIdentity h₂) :
    IsAlmostIdentity (h₁ ∘ h₂) := by
  rcases hh₁ with ⟨C₁, hC₁, hh₁⟩
  rcases hh₂ with ⟨C₂, hC₂, hh₂⟩
  refine ⟨C₂ + C₁, add_pos hC₂ hC₁, fun x ↦ ?_⟩
  calc dist x ((h₁ ∘ h₂) x)
      ≤ dist x (h₂ x) + dist (h₂ x) (h₁ (h₂ x)) := dist_triangle x (h₂ x) (h₁ (h₂ x))
    _ < C₂ + C₁ := add_lt_add (hh₂ x) (hh₁ (h₂ x))

/-- Every metric space is almost isometric to itself. -/
theorem AreAlmostIsometric.refl (Y : Type*) [MetricSpace Y] : AreAlmostIsometric Y Y :=
  ⟨id, id,
    ⟨1, zero_lt_one, fun x y ↦ by simp⟩,
    ⟨1, zero_lt_one, fun x y ↦ by simp⟩,
    ⟨1, zero_lt_one, fun x ↦ by simp⟩,
    ⟨1, zero_lt_one, fun x ↦ by simp⟩⟩

/-- Symmetry of `AreAlmostIsometric`. -/
theorem AreAlmostIsometric.symm {Y₁ Y₂ : Type*} [MetricSpace Y₁] [MetricSpace Y₂]
    (h : AreAlmostIsometric Y₁ Y₂) : AreAlmostIsometric Y₂ Y₁ :=
  let ⟨f, g, hf, hg, hfg, hgf⟩ := h
  ⟨g, f, hg, hf, hgf, hfg⟩

/-- Transitivity of `AreAlmostIsometric`. -/
theorem AreAlmostIsometric.trans {Y₁ Y₂ Y₃ : Type*}
    [MetricSpace Y₁] [MetricSpace Y₂] [MetricSpace Y₃]
    (h₁₂ : AreAlmostIsometric Y₁ Y₂) (h₂₃ : AreAlmostIsometric Y₂ Y₃) :
    AreAlmostIsometric Y₁ Y₃ := by
  rcases h₁₂ with ⟨f₁, g₁, hf₁, hg₁, ⟨Cfg₁, hCfg₁_pos, hCfg₁⟩, ⟨Cgf₁, hCgf₁_pos, hCgf₁⟩⟩
  rcases h₂₃ with ⟨f₂, g₂, hf₂, hg₂, ⟨Cfg₂, hCfg₂_pos, hCfg₂⟩, ⟨Cgf₂, hCgf₂_pos, hCgf₂⟩⟩
  rcases hf₂ with ⟨Cf₂, hCf₂_pos, hCf₂⟩
  rcases hg₁ with ⟨Cg₁, hCg₁_pos, hCg₁⟩
  refine ⟨f₂ ∘ f₁, g₁ ∘ g₂,
    IsAlmostIsometric.comp ⟨Cf₂, hCf₂_pos, hCf₂⟩ hf₁,
    IsAlmostIsometric.comp ⟨Cg₁, hCg₁_pos, hCg₁⟩ hg₂,
    ⟨Cfg₂ + Cfg₁ + Cf₂, by linarith, fun z ↦ ?_⟩,
    ⟨Cgf₁ + Cgf₂ + Cg₁, by linarith, fun x ↦ ?_⟩⟩
  · have hstep := abs_lt.mp (hCf₂ (g₂ z) (f₁ (g₁ (g₂ z))))
    have hmid := hCfg₁ (g₂ z)
    have htri := dist_triangle z (f₂ (g₂ z)) (f₂ (f₁ (g₁ (g₂ z))))
    have hout := hCfg₂ z
    dsimp only [Function.comp_apply] at hmid hout ⊢
    linarith
  · have hstep := abs_lt.mp (hCg₁ (f₁ x) (g₂ (f₂ (f₁ x))))
    have hmid := hCgf₂ (f₁ x)
    have htri := dist_triangle x (g₁ (f₁ x)) (g₁ (g₂ (f₂ (f₁ x))))
    have hout := hCgf₁ x
    dsimp only [Function.comp_apply] at hmid hout ⊢
    linarith

/-- Every almost isometric map $\psi : Y \to X$ induces an almost isometry between $Y$ and its
image $\psi(Y)$. -/
theorem IsAlmostIsometric.areAlmostIsometric_range {Y X : Type*} [MetricSpace Y] [MetricSpace X]
    {ψ : Y → X} (hψ : IsAlmostIsometric ψ) :
    AreAlmostIsometric Y (Set.range ψ) := by
  classical
  rcases hψ with ⟨C, hC, hψ⟩
  let f : Y → Set.range ψ := Set.rangeFactorization ψ
  let g : Set.range ψ → Y := fun a ↦ Classical.choose a.2
  have hg_spec : ∀ a : Set.range ψ, ψ (g a) = a.1 := fun a ↦ Classical.choose_spec a.2
  refine ⟨f, g,
    ⟨C, hC, fun x y ↦ by simpa [f, Subtype.dist_eq] using hψ x y⟩,
    ⟨C, hC, fun a b ↦ ?_⟩,
    ⟨1, zero_lt_one, fun a ↦ ?_⟩,
    ⟨C, hC, fun y ↦ ?_⟩⟩
  · have h := hψ (g a) (g b)
    rw [hg_spec a, hg_spec b, abs_sub_comm] at h
    simpa [Subtype.dist_eq] using h
  · have hfg : f (g a) = a := Subtype.ext (hg_spec a)
    simp [hfg]
  · have h := hψ y (g (f y))
    have hgf : ψ (g (f y)) = ψ y := hg_spec (f y)
    rw [hgf, dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at h
    exact h

end AlmostIsometricDefs

/-! ### 2. Lemma 3.1: Equivalence of Subset Idempotents under Almost Isometries -/

section Lemma31

private noncomputable def almostIsometryBridgeCross {X : Type*} [MetricSpace X]
    {A B : Set X} (f : A → B) (C : ℝ) (x y : X) : ℝ :=
  sInf (Set.range fun a : A ↦ dist x a.1 + 2 * C + dist (f a).1 y)

private lemma almostIsometryBridgeCross_bddBelow {X : Type*} [MetricSpace X]
    {A B : Set X} (f : A → B) (C : ℝ) (x y : X) :
    BddBelow (Set.range fun a : A ↦ dist x a.1 + 2 * C + dist (f a).1 y) :=
  ⟨2 * C, by
    rintro _ ⟨a, rfl⟩
    linarith [dist_nonneg (x := x) (y := a.1), dist_nonneg (x := (f a).1) (y := y)]⟩

private noncomputable def almostIsometryBridgeMetric {X : Type*} [MetricSpace X]
    {A B : Set X} (hA : A.Nonempty) (f : A → B) (C : ℝ) (hC : 0 < C)
    (hf : ∀ a₁ a₂ : A, |dist (f a₁).1 (f a₂).1 - dist a₁.1 a₂.1| < C) :
    CompatibleDoubleMetric X :=
  let _ : Nonempty A := hA.to_subtype
  CompatibleDoubleMetric.ofCross (almostIsometryBridgeCross f C)
    (fun x y ↦ by
      have hge : 2 * C ≤ almostIsometryBridgeCross f C x y :=
        le_csInf (Set.range_nonempty _) fun _ ⟨a, ha⟩ ↦ by
          rw [← ha]
          linarith [dist_nonneg (x := x) (y := a.1), dist_nonneg (x := (f a).1) (y := y)]
      linarith)
    (fun x z y ↦ by
      have hle' : almostIsometryBridgeCross f C x y - dist x z ≤
          almostIsometryBridgeCross f C z y := by
        refine le_csInf (Set.range_nonempty _) fun _ ⟨a, ha⟩ ↦ ?_
        rw [← ha]
        have hcs := csInf_le (almostIsometryBridgeCross_bddBelow f C x y) ⟨a, rfl⟩
        dsimp only at hcs
        have htri := dist_triangle x z a.1
        change almostIsometryBridgeCross f C x y - dist x z ≤
          dist z a.1 + 2 * C + dist (f a).1 y
        change almostIsometryBridgeCross f C x y ≤ dist x a.1 + 2 * C + dist (f a).1 y at hcs
        linarith
      linarith)
    (fun x z y ↦ by
      have hle' : almostIsometryBridgeCross f C x y - dist z y ≤
          almostIsometryBridgeCross f C x z := by
        refine le_csInf (Set.range_nonempty _) fun _ ⟨a, ha⟩ ↦ ?_
        rw [← ha]
        have hcs := csInf_le (almostIsometryBridgeCross_bddBelow f C x y) ⟨a, rfl⟩
        dsimp only at hcs
        have htri := dist_triangle (f a).1 z y
        change almostIsometryBridgeCross f C x y - dist z y ≤
          dist x a.1 + 2 * C + dist (f a).1 z
        change almostIsometryBridgeCross f C x y ≤ dist x a.1 + 2 * C + dist (f a).1 y at hcs
        linarith
      linarith)
    (fun x y z ↦ by
      have h1 : ∀ a b : A,
          dist x y ≤ (dist x a.1 + 2 * C + dist (f a).1 z) +
            (dist y b.1 + 2 * C + dist (f b).1 z) := by
        intro a b
        have hfab := abs_lt.mp (hf a b)
        have hxy1 := dist_triangle x a.1 y
        have hay := dist_triangle a.1 b.1 y
        have hfz := dist_triangle (f a).1 z (f b).1
        rw [dist_comm z (f b).1, dist_comm b.1 y] at *
        linarith
      have h2 : ∀ a : A,
          dist x y - (dist x a.1 + 2 * C + dist (f a).1 z) ≤
            almostIsometryBridgeCross f C y z :=
        fun a ↦ le_csInf (Set.range_nonempty _) fun _ ⟨b, hb⟩ ↦ by
          rw [← hb]; linarith [h1 a b]
      have h3 : dist x y - almostIsometryBridgeCross f C y z ≤
          almostIsometryBridgeCross f C x z :=
        le_csInf (Set.range_nonempty _) fun _ ⟨a, ha⟩ ↦ by
          rw [← ha]; linarith [h2 a]
      linarith)
    (fun z x y ↦ by
      have h1 : ∀ a b : A,
          dist x y ≤ (dist z a.1 + 2 * C + dist (f a).1 x) +
            (dist z b.1 + 2 * C + dist (f b).1 y) := by
        intro a b
        have hfab := abs_lt.mp (hf a b)
        have hxy1 := dist_triangle x (f a).1 y
        have hfay := dist_triangle (f a).1 (f b).1 y
        have hzab := dist_triangle a.1 z b.1
        rw [dist_comm x (f a).1, dist_comm a.1 z] at *
        linarith
      have h2 : ∀ a : A,
          dist x y - (dist z a.1 + 2 * C + dist (f a).1 x) ≤
            almostIsometryBridgeCross f C z y :=
        fun a ↦ le_csInf (Set.range_nonempty _) fun _ ⟨b, hb⟩ ↦ by
          rw [← hb]; linarith [h1 a b]
      have h3 : dist x y - almostIsometryBridgeCross f C z y ≤
          almostIsometryBridgeCross f C z x :=
        le_csInf (Set.range_nonempty _) fun _ ⟨a, ha⟩ ↦ by
          rw [← ha]; linarith [h2 a]
      linarith)

private lemma cross_almostIsometryBridgeMetric {X : Type*} [MetricSpace X]
    {A B : Set X} (hA : A.Nonempty) (f : A → B) (C : ℝ) (hC : 0 < C)
    (hf : ∀ a₁ a₂ : A, |dist (f a₁).1 (f a₂).1 - dist a₁.1 a₂.1| < C) (x y : X) :
    (almostIsometryBridgeMetric hA f C hC hf).cross x y =
      sInf (Set.range fun a : A ↦ dist x a.1 + 2 * C + dist (f a).1 y) :=
  rfl

/-- **Lemma 3.1**: If $\psi, \phi \in AI(Y, X)$ are almost isometric maps from a nonempty metric
space $Y$ into $X$, then $[\rho_{\psi(Y)}]$ and $[\rho_{\phi(Y)}]$ are equivalent idempotents in
$M(X)$. -/
theorem areEquivalentIdempotents_subsetDoubleMetricClass_of_isAlmostIsometric
    {Y X : Type*} [MetricSpace Y] [MetricSpace X] [Nonempty Y] [Nonempty X]
    {ψ φ : Y → X} (hψ : ψ ∈ almostIsometricMaps Y X) (hφ : φ ∈ almostIsometricMaps Y X) :
    AreEquivalentIdempotents
      (subsetDoubleMetricClass (Set.range ψ) (Set.range_nonempty ψ))
      (subsetDoubleMetricClass (Set.range φ) (Set.range_nonempty φ)) := by
  let A : Set X := Set.range ψ
  let B : Set X := Set.range φ
  have hA : A.Nonempty := Set.range_nonempty ψ
  have hB : B.Nonempty := Set.range_nonempty φ
  let _ : Nonempty A := hA.to_subtype
  let _ : Nonempty B := hB.to_subtype
  have hAB : AreAlmostIsometric A B :=
    (mem_almostIsometricMaps_iff.mp hψ).areAlmostIsometric_range.symm.trans
      (mem_almostIsometricMaps_iff.mp hφ).areAlmostIsometric_range
  rcases hAB with ⟨f, g, ⟨C₁, hC₁, hf⟩, ⟨C₂, hC₂, hg⟩, ⟨C₃, hC₃, hfg⟩, ⟨C₄, hC₄, hgf⟩⟩
  let C : ℝ := max (max C₁ C₂) (max C₃ C₄)
  have hC : 0 < C := lt_of_lt_of_le hC₁ ((le_max_left C₁ C₂).trans (le_max_left _ _))
  have hfC : ∀ a₁ a₂ : A, |dist (f a₁).1 (f a₂).1 - dist a₁.1 a₂.1| < C := fun a₁ a₂ ↦
    lt_of_lt_of_le (hf a₁ a₂) ((le_max_left C₁ C₂).trans (le_max_left _ _))
  have hfgC : ∀ b : B, dist b.1 (f (g b)).1 < C := fun b ↦
    lt_of_lt_of_le (hfg b) ((le_max_left C₃ C₄).trans (le_max_right _ _))
  let ρ := almostIsometryBridgeMetric hA f C hC hfC
  let s : DoubleMetricSemigroup X := Quotient.mk (doubleCoarseSetoid X) ρ
  refine AreEquivalentIdempotents.symm ⟨s, ?_, ?_⟩
  · rw [doubleMetricSemigroup_star_mk, doubleMetricSemigroup_mul_mk, subsetDoubleMetricClass_def]
    refine Quotient.sound ?_; change DoubleCoarseEquiv _ _; rw [doubleCoarseEquiv_iff_cross]
    refine ⟨fun t ↦ t + 6 * C + 1, fun _ _ hab ↦ by linarith, fun x y ↦ ⟨?_, ?_⟩⟩
    · rw [CompatibleDoubleMetric.cross_comp, cross_subsetDoubleMetric]
      have hle' : (ρ.comp ρ.inv).cross x y - 6 * C ≤
          sInf (Set.range fun b : B ↦ dist x b.1 + 1 + dist b.1 y) := by
        refine le_csInf (Set.range_nonempty _) fun _ ⟨b, hb⟩ ↦ ?_
        rw [← hb]; dsimp only
        have hcs := csInf_le (CompatibleDoubleMetric.comp_bddBelow ρ ρ.inv x y) ⟨(g b).1, rfl⟩
        dsimp only at hcs
        rw [CompatibleDoubleMetric.cross_inv] at hcs
        have h1 : ρ.cross (g b).1 x ≤ dist x b.1 + 3 * C := by
          have hcs1 := csInf_le (almostIsometryBridgeCross_bddBelow f C (g b).1 x) ⟨g b, rfl⟩
          rw [← cross_almostIsometryBridgeMetric hA f C hC hfC] at hcs1
          change ρ.cross (g b).1 x ≤ _ at hcs1
          dsimp only at hcs1
          have htri := dist_triangle (f (g b)).1 b.1 x
          have hgb := hfgC b
          rw [dist_comm b.1 (f (g b)).1, dist_comm b.1 x, dist_self] at *
          linarith
        have h2 : ρ.cross (g b).1 y ≤ dist b.1 y + 3 * C := by
          have hcs2 := csInf_le (almostIsometryBridgeCross_bddBelow f C (g b).1 y) ⟨g b, rfl⟩
          rw [← cross_almostIsometryBridgeMetric hA f C hC hfC] at hcs2
          change ρ.cross (g b).1 y ≤ _ at hcs2
          dsimp only at hcs2
          have htri := dist_triangle (f (g b)).1 b.1 y
          have hgb := hfgC b
          rw [dist_comm b.1 (f (g b)).1, dist_self] at *
          linarith
        rw [CompatibleDoubleMetric.cross_comp]
        change sInf (Set.range fun u : X ↦ ρ.inv.cross x u + 1 + ρ.cross u y) - 6 * C ≤
          dist x b.1 + 1 + dist b.1 y
        linarith
      rw [CompatibleDoubleMetric.cross_comp] at hle'
      linarith
    · rw [CompatibleDoubleMetric.cross_comp, cross_subsetDoubleMetric]
      have hle : sInf (Set.range fun b : B ↦ dist x b.1 + 1 + dist b.1 y) - 1 ≤
          sInf (Set.range fun z : X ↦ ρ.inv.cross x z + 1 + ρ.cross z y) := by
        refine le_csInf (Set.range_nonempty _) fun _ ⟨z, hz⟩ ↦ ?_
        rw [← hz]; dsimp only
        rw [CompatibleDoubleMetric.cross_inv, cross_almostIsometryBridgeMetric]
        have h1 : ∀ a b : A,
            sInf (Set.range fun c : B ↦ dist x c.1 + 1 + dist c.1 y) - 1 -
              (dist z b.1 + 2 * C + dist (f b).1 y) ≤
                dist z a.1 + 2 * C + dist (f a).1 x := by
          intro a b
          have hcsB := csInf_le
            (⟨1, by rintro _ ⟨c, rfl⟩; dsimp only; linarith [dist_nonneg (x := x) (y := c.1),
              dist_nonneg (x := c.1) (y := y)]⟩ :
              BddBelow (Set.range fun c : B ↦ dist x c.1 + 1 + dist c.1 y)) ⟨f a, rfl⟩
          dsimp only at hcsB
          have hfab := abs_lt.mp (hfC a b)
          have hfay := dist_triangle (f a).1 (f b).1 y
          have hzab := dist_triangle a.1 z b.1
          rw [dist_comm (f a).1 x, dist_comm a.1 z] at *
          linarith
        have h2 : ∀ a : A,
            sInf (Set.range fun c : B ↦ dist x c.1 + 1 + dist c.1 y) - 1 -
              (dist z a.1 + 2 * C + dist (f a).1 x) ≤
                sInf (Set.range fun b : A ↦ dist z b.1 + 2 * C + dist (f b).1 y) :=
          fun a ↦ le_csInf (Set.range_nonempty _) fun _ ⟨b, hb⟩ ↦ by
            rw [← hb]; dsimp only; linarith [h1 a b]
        have h3 : sInf (Set.range fun c : B ↦ dist x c.1 + 1 + dist c.1 y) - 1 -
            sInf (Set.range fun b : A ↦ dist z b.1 + 2 * C + dist (f b).1 y) ≤
              sInf (Set.range fun a : A ↦ dist z a.1 + 2 * C + dist (f a).1 x) :=
          le_csInf (Set.range_nonempty _) fun _ ⟨a, ha⟩ ↦ by
            rw [← ha]; dsimp only; linarith [h2 a]
        change sInf (Set.range fun c : B ↦ dist x c.1 + 1 + dist c.1 y) - 1 ≤
          sInf (Set.range fun a : A ↦ dist z a.1 + 2 * C + dist (f a).1 x) + 1 + ρ.cross z y
        rw [cross_almostIsometryBridgeMetric]
        linarith
      linarith
  · rw [doubleMetricSemigroup_star_mk, doubleMetricSemigroup_mul_mk, subsetDoubleMetricClass_def]
    refine Quotient.sound ?_; change DoubleCoarseEquiv _ _; rw [doubleCoarseEquiv_iff_cross]
    refine ⟨fun t ↦ t + 4 * C + 1, fun _ _ hab ↦ by linarith, fun x y ↦ ⟨?_, ?_⟩⟩
    · rw [CompatibleDoubleMetric.cross_comp, cross_subsetDoubleMetric]
      have hle' : (ρ.inv.comp ρ).cross x y - 4 * C ≤
          sInf (Set.range fun a : A ↦ dist x a.1 + 1 + dist a.1 y) := by
        refine le_csInf (Set.range_nonempty _) fun _ ⟨a, ha⟩ ↦ ?_
        rw [← ha]; dsimp only
        have hcs := csInf_le (CompatibleDoubleMetric.comp_bddBelow ρ.inv ρ x y) ⟨(f a).1, rfl⟩
        dsimp only at hcs
        rw [CompatibleDoubleMetric.cross_inv] at hcs
        have h1 : ρ.cross x (f a).1 ≤ dist x a.1 + 2 * C := by
          have hcs1 := csInf_le (almostIsometryBridgeCross_bddBelow f C x (f a).1) ⟨a, rfl⟩
          rw [← cross_almostIsometryBridgeMetric hA f C hC hfC] at hcs1
          change ρ.cross x (f a).1 ≤ _ at hcs1
          dsimp only at hcs1
          rw [dist_self] at hcs1
          linarith
        have h2 : ρ.cross y (f a).1 ≤ dist a.1 y + 2 * C := by
          have hcs2 := csInf_le (almostIsometryBridgeCross_bddBelow f C y (f a).1) ⟨a, rfl⟩
          rw [← cross_almostIsometryBridgeMetric hA f C hC hfC] at hcs2
          change ρ.cross y (f a).1 ≤ _ at hcs2
          dsimp only at hcs2
          rw [dist_self, dist_comm y a.1] at hcs2
          linarith
        rw [CompatibleDoubleMetric.cross_comp]
        change sInf (Set.range fun u : X ↦ ρ.cross x u + 1 + ρ.inv.cross u y) - 4 * C ≤
          dist x a.1 + 1 + dist a.1 y
        linarith
      rw [CompatibleDoubleMetric.cross_comp] at hle'
      linarith
    · rw [CompatibleDoubleMetric.cross_comp, cross_subsetDoubleMetric]
      have hle : sInf (Set.range fun a : A ↦ dist x a.1 + 1 + dist a.1 y) - 1 ≤
          sInf (Set.range fun z : X ↦ ρ.cross x z + 1 + ρ.inv.cross z y) := by
        refine le_csInf (Set.range_nonempty _) fun _ ⟨z, hz⟩ ↦ ?_
        rw [← hz]; dsimp only
        rw [CompatibleDoubleMetric.cross_inv, cross_almostIsometryBridgeMetric]
        have h1 : ∀ a b : A,
            sInf (Set.range fun c : A ↦ dist x c.1 + 1 + dist c.1 y) - 1 -
              (dist y b.1 + 2 * C + dist (f b).1 z) ≤
                dist x a.1 + 2 * C + dist (f a).1 z := by
          intro a b
          have hcsA := csInf_le
            (⟨1, by rintro _ ⟨c, rfl⟩; dsimp only; linarith [dist_nonneg (x := x) (y := c.1),
              dist_nonneg (x := c.1) (y := y)]⟩ :
              BddBelow (Set.range fun c : A ↦ dist x c.1 + 1 + dist c.1 y)) ⟨a, rfl⟩
          dsimp only at hcsA
          have hfab := abs_lt.mp (hfC a b)
          have hay := dist_triangle a.1 b.1 y
          have hfz := dist_triangle (f a).1 z (f b).1
          rw [dist_comm z (f b).1, dist_comm b.1 y] at *
          linarith
        have h2 : ∀ a : A,
            sInf (Set.range fun c : A ↦ dist x c.1 + 1 + dist c.1 y) - 1 -
              (dist x a.1 + 2 * C + dist (f a).1 z) ≤
                sInf (Set.range fun b : A ↦ dist y b.1 + 2 * C + dist (f b).1 z) :=
          fun a ↦ le_csInf (Set.range_nonempty _) fun _ ⟨b, hb⟩ ↦ by
            rw [← hb]; dsimp only; linarith [h1 a b]
        have h3 : sInf (Set.range fun c : A ↦ dist x c.1 + 1 + dist c.1 y) - 1 -
            sInf (Set.range fun b : A ↦ dist y b.1 + 2 * C + dist (f b).1 z) ≤
              sInf (Set.range fun a : A ↦ dist x a.1 + 2 * C + dist (f a).1 z) :=
          le_csInf (Set.range_nonempty _) fun _ ⟨a, ha⟩ ↦ by
            rw [← ha]; dsimp only; linarith [h2 a]
        change sInf (Set.range fun c : A ↦ dist x c.1 + 1 + dist c.1 y) - 1 ≤
          sInf (Set.range fun a : A ↦ dist x a.1 + 2 * C + dist (f a).1 z) + 1 + ρ.cross y z
        rw [cross_almostIsometryBridgeMetric]
        linarith
      linarith

end Lemma31

/-! ### 3. Idempotent Family of Subset Metrics -/

section SubsetFamily

/-- The family $\Phi = \{[\rho_{\psi(Y)}] : \psi \in \Psi\} \subseteq M(X)$ associated with a
collection $\Psi \subseteq AI(Y, X)$. -/
def subsetFamily {Y X : Type*} [MetricSpace X] (Ψ : Set (Y → X)) :
    Set (DoubleMetricSemigroup X) :=
  {s | ∃ (ψ : Y → X) (_ : ψ ∈ Ψ) (hA : (Set.range ψ).Nonempty),
    s = subsetDoubleMetricClass (Set.range ψ) hA}

/-- Membership characterization for `subsetFamily Ψ`. -/
@[simp, grind =]
theorem mem_subsetFamily_iff {Y X : Type*} [MetricSpace X] {Ψ : Set (Y → X)}
    {s : DoubleMetricSemigroup X} :
    s ∈ subsetFamily Ψ ↔
      ∃ (ψ : Y → X) (_ : ψ ∈ Ψ) (hA : (Set.range ψ).Nonempty),
        s = subsetDoubleMetricClass (Set.range ψ) hA :=
  Iff.rfl

/-- The image of an unbounded metric space under an almost isometric map is unbounded. -/
theorem IsAlmostIsometric.not_isBounded_range {Y X : Type*} [MetricSpace Y] [MetricSpace X]
    {ψ : Y → X} (hψ : IsAlmostIsometric ψ)
    (hYunbdd : ¬ Bornology.IsBounded (Set.univ : Set Y)) :
    ¬ Bornology.IsBounded (Set.range ψ) := by
  intro hbdd
  have hYne : Nonempty Y := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hYunbdd (Set.univ_eq_empty_iff.mpr hemp ▸ Bornology.isBounded_empty)
  rcases hYne with ⟨y₀⟩
  rcases hbdd.subset_closedBall (ψ y₀) with ⟨R, hR⟩
  rcases hψ with ⟨C, hC, hψ⟩
  apply hYunbdd
  rw [Metric.isBounded_iff_subset_closedBall y₀]
  refine ⟨R + C, fun y _ ↦ Metric.mem_closedBall.mpr ?_⟩
  have h1 := Metric.mem_closedBall.mp (hR (Set.mem_range_self y))
  have h2 := (abs_lt.mp (hψ y y₀)).1
  linarith

/-- When $Y$ is unbounded and $\Psi \subseteq AI(Y, X)$, the set
$\Phi = \{[\rho_{\psi(Y)}] : \psi \in \Psi\}$ forms an idempotent family in $M(X)$. -/
theorem isIdempotentFamily_subsetFamily {Y X : Type*} [MetricSpace Y] [MetricSpace X] [Nonempty X]
    {Ψ : Set (Y → X)} (hYunbdd : ¬ Bornology.IsBounded (Set.univ : Set Y))
    (hΨ : Ψ ⊆ almostIsometricMaps Y X) :
    IsIdempotentFamily (subsetFamily Ψ) := by
  have hYne : Nonempty Y := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hYunbdd (Set.univ_eq_empty_iff.mpr hemp ▸ Bornology.isBounded_empty)
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨ψ, _, hA, rfl⟩
    exact subsetDoubleMetricClass_mem_idempotents (Set.range ψ) hA
  · rintro _ ⟨ψ, hψ, hA, rfl⟩
    rcases ‹Nonempty X› with ⟨x₀⟩
    exact (subsetDoubleMetricClass_ne_zero_iff_unbounded hA x₀).mpr
      ((mem_almostIsometricMaps_iff.mp (hΨ hψ)).not_isBounded_range hYunbdd)
  · rintro _ ⟨ψ, hψ, hA, rfl⟩ _ ⟨φ, hφ, hB, rfl⟩
    exact areEquivalentIdempotents_subsetDoubleMetricClass_of_isAlmostIsometric (hΨ hψ) (hΨ hφ)

end SubsetFamily

/-! ### 4. Lemma 3.2: Extracting Almost Isometries -/

section Lemma32

private lemma exists_cross_lt_of_comp_subsetDoubleMetric_comp_inv
    {X : Type*} [MetricSpace X] [Nonempty X]
    {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (ρ : CompatibleDoubleMetric X)
    (heq : Quotient.mk (doubleCoarseSetoid X)
        (ρ.comp ((subsetDoubleMetric A hA).comp ρ.inv)) =
      subsetDoubleMetricClass B hB) :
    ∃ (C : ℝ) (g : B → A), 0 < C ∧ ∀ x : B, ρ.cross (g x).1 x.1 < C := by
  let _ : Nonempty A := hA.to_subtype
  rw [subsetDoubleMetricClass_def] at heq
  rcases (doubleCoarseEquiv_iff_cross _ _).mp (Quotient.exact heq) with ⟨φ, hφ_mono, hbd⟩
  let C : ℝ := max (φ 1) 0 + 1
  have hC : 0 < C := by dsimp [C]; linarith [le_max_right (φ 1) 0]
  have hpt : ∀ x : B, ∃ a : A, ρ.cross a.1 x.1 < C := by
    intro x
    have hB_le : (subsetDoubleMetric B hB).cross x.1 x.1 ≤ 1 := by
      rw [cross_subsetDoubleMetric]
      have hcs := csInf_le
        (⟨1, by
          rintro _ ⟨b, rfl⟩
          dsimp only
          linarith [dist_nonneg (x := x.1) (y := b.1), dist_nonneg (x := b.1) (y := x.1)]⟩ :
          BddBelow (Set.range fun b : B ↦ dist x.1 b.1 + 1 + dist b.1 x.1)) ⟨x, rfl⟩
      simpa [dist_self] using hcs
    have hlt_v : (ρ.comp ((subsetDoubleMetric A hA).comp ρ.inv)).cross x.1 x.1 < C :=
      lt_of_le_of_lt ((hbd x.1 x.1).1.trans (hφ_mono hB_le))
        (by dsimp [C]; linarith [le_max_left (φ 1) 0])
    rw [CompatibleDoubleMetric.cross_comp] at hlt_v
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ :=
      (csInf_lt_iff
        (CompatibleDoubleMetric.comp_bddBelow ρ ((subsetDoubleMetric A hA).comp ρ.inv) x.1 x.1)
        (Set.range_nonempty _)).mp hlt_v
    dsimp only at hv
    have hlt_u : ((subsetDoubleMetric A hA).comp ρ.inv).cross x.1 v < C := by
      linarith [ρ.cross_pos v x.1]
    rw [CompatibleDoubleMetric.cross_comp] at hlt_u
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ :=
      (csInf_lt_iff
        (CompatibleDoubleMetric.comp_bddBelow (subsetDoubleMetric A hA) ρ.inv x.1 v)
        (Set.range_nonempty _)).mp hlt_u
    dsimp only at hu
    have hlt_a : (subsetDoubleMetric A hA).cross u v < C - ρ.inv.cross x.1 u := by linarith
    rw [cross_subsetDoubleMetric] at hlt_a
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ :=
      (csInf_lt_iff
        (⟨1, by rintro _ ⟨c, rfl⟩; dsimp only; linarith [dist_nonneg (x := u) (y := c.1),
          dist_nonneg (x := c.1) (y := v)]⟩ :
          BddBelow (Set.range fun c : A ↦ dist u c.1 + 1 + dist c.1 v))
        (Set.range_nonempty _)).mp hlt_a
    dsimp only at ha
    rw [CompatibleDoubleMetric.cross_inv] at ha
    have htri := ρ.cross_le_dist_add_cross a.1 u x.1
    rw [dist_comm a.1 u] at htri
    exact ⟨a, by linarith [dist_nonneg (x := a.1) (y := v)]⟩
  choose g hg using hpt
  exact ⟨C, g, hC, hg⟩

private lemma isAlmostIsometric_of_cross_lt {X : Type*} [MetricSpace X]
    {A B : Set X} (ρ : CompatibleDoubleMetric X) (f : A → B) {C : ℝ} (hC : 0 < C)
    (hcross : ∀ x : A, ρ.cross x.1 (f x).1 < C) :
    IsAlmostIsometric f := by
  refine ⟨2 * C, by linarith, fun x y ↦ ?_⟩
  have h1 : dist (f x).1 (f y).1 ≤ ρ.cross x.1 (f x).1 + dist x.1 y + ρ.cross y.1 (f y).1 := by
    have h := ρ.dist_triangle ((f x).1, true) (x.1, false) (y.1, false)
    have h2 := ρ.dist_triangle ((f x).1, true) (y.1, false) ((f y).1, true)
    simp only [CompatibleDoubleMetric.toDist_eq] at h h2
    linarith
  have h2 : dist x.1 y ≤ ρ.cross x.1 (f x).1 + dist (f x).1 (f y).1 + ρ.cross y.1 (f y).1 := by
    have h := ρ.dist_triangle (x.1, false) ((f x).1, true) ((f y).1, true)
    have h2 := ρ.dist_triangle (x.1, false) ((f y).1, true) (y.1, false)
    simp only [CompatibleDoubleMetric.toDist_eq] at h h2
    linarith
  have hx := hcross x
  have hy := hcross y
  rw [Subtype.dist_eq, Subtype.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Lemma 3.2**: Let $\Phi = \{[\rho_{\psi(Y)}] : \psi \in \Psi\}$
be an idempotent family, $\psi \in \Psi$, $A = \psi(Y)$, and $s \in M(X)_\Phi$. If
$[\rho_A] s^* s \neq 0$, then there exists $\phi \in \Psi$ with $B = \phi(Y)$ such that
$s [\rho_A] = [\rho_B] s$ and $[\rho_B] s s^* = [\rho_B]$, and for every compatible double metric
$\rho$ representing $s$ there exist $C > 0$ and almost isometries $f : A \to B$ and $g : B \to A$
satisfying $\rho(x, f(x)') < C$ for all $x \in A$ and $\rho(g(x), x') < C$ for all $x \in B$. -/
theorem exists_almostIsometry_of_mul_star_ne_zero
    {Y X : Type*} [MetricSpace X] [Nonempty X]
    {Ψ : Set (Y → X)} {hΦ : IsIdempotentFamily (subsetFamily Ψ)}
    {ψ : Y → X} (hψ : ψ ∈ Ψ) (hA : (Set.range ψ).Nonempty)
    (s : idempotentSubsemigroup (subsetFamily Ψ) hΦ)
    (hne : subsetDoubleMetricClass (Set.range ψ) hA * star s.1 * s.1 ≠ 0) :
    ∃ (φ : Y → X) (_ : φ ∈ Ψ) (hB : (Set.range φ).Nonempty),
      s.1 * subsetDoubleMetricClass (Set.range ψ) hA =
        subsetDoubleMetricClass (Set.range φ) hB * s.1 ∧
      subsetDoubleMetricClass (Set.range φ) hB * s.1 * star s.1 =
        subsetDoubleMetricClass (Set.range φ) hB ∧
      ∀ ρ : CompatibleDoubleMetric X,
        Quotient.mk (doubleCoarseSetoid X) ρ = s.1 →
        ∃ (C : ℝ) (f : Set.range ψ → Set.range φ) (g : Set.range φ → Set.range ψ),
          0 < C ∧ IsAlmostIsometric f ∧ IsAlmostIsometric g ∧
          (∀ x : Set.range ψ, ρ.cross x.1 (f x).1 < C) ∧
          (∀ x : Set.range φ, ρ.cross (g x).1 x.1 < C) := by
  let e : DoubleMetricSemigroup X := subsetDoubleMetricClass (Set.range ψ) hA
  have heΦ : e ∈ subsetFamily Ψ := ⟨ψ, hψ, hA, rfl⟩
  have hs_right : s.1 ∈ rightIdealizer (subsetFamily Ψ) :=
    (mem_idempotentSubsemigroup_iff.mp s.2).1
  rcases hs_right e heΦ with hzero | ⟨hess, f₀, hf₀Φ, hse, hfs⟩
  · exact absurd hzero hne
  · rcases hf₀Φ with ⟨φ, hφ, hB, rfl⟩
    refine ⟨φ, hφ, hB, hse, hfs, fun ρ hρ ↦ ?_⟩
    let fB : DoubleMetricSemigroup X := subsetDoubleMetricClass (Set.range φ) hB
    have h1 : Quotient.mk (doubleCoarseSetoid X)
        (ρ.comp ((subsetDoubleMetric (Set.range ψ) hA).comp ρ.inv)) = fB := by
      rw [← doubleMetricSemigroup_mul_mk, ← doubleMetricSemigroup_mul_mk,
        ← doubleMetricSemigroup_star_mk, hρ, ← subsetDoubleMetricClass_def]
      calc s.1 * (e * star s.1) = (s.1 * e) * star s.1 := (mul_assoc _ _ _).symm
        _ = (fB * s.1) * star s.1 := by rw [hse]
        _ = fB * s.1 * star s.1 := rfl
        _ = fB := hfs
    have h2 : Quotient.mk (doubleCoarseSetoid X)
        (ρ.inv.comp ((subsetDoubleMetric (Set.range φ) hB).comp ρ.inv.inv)) = e := by
      rw [CompatibleDoubleMetric.inv_inv, ← doubleMetricSemigroup_mul_mk,
        ← doubleMetricSemigroup_mul_mk, ← doubleMetricSemigroup_star_mk, hρ,
        ← subsetDoubleMetricClass_def]
      have hcomm : star s.1 * s.1 * e = e * (star s.1 * s.1) :=
        InverseSemigroup.comm_of_idempotent
          (InverseSemigroup.star_mul_self_mem_idempotents s.1) (hΦ.1 heΦ)
      calc star s.1 * (fB * s.1) = star s.1 * (s.1 * e) := by rw [hse]
        _ = star s.1 * s.1 * e := (mul_assoc _ _ _).symm
        _ = e * (star s.1 * s.1) := hcomm
        _ = e * star s.1 * s.1 := (mul_assoc _ _ _).symm
        _ = e := hess
    rcases exists_cross_lt_of_comp_subsetDoubleMetric_comp_inv hA hB ρ h1 with ⟨C₁, g, hC₁, hg⟩
    rcases exists_cross_lt_of_comp_subsetDoubleMetric_comp_inv hB hA ρ.inv h2 with ⟨C₂, f, hC₂, hf⟩
    have hf' : ∀ x : Set.range ψ, ρ.cross x.1 (f x).1 < C₂ := fun x ↦ hf x
    let C : ℝ := 2 * max C₁ C₂
    have hC : 0 < C := by dsimp [C]; linarith [le_max_left C₁ C₂]
    refine ⟨C, f, g, hC,
      isAlmostIsometric_of_cross_lt ρ f hC (fun x ↦ lt_of_lt_of_le (hf' x) (by
        dsimp [C]; linarith [le_max_right C₁ C₂])),
      isAlmostIsometric_of_cross_lt ρ.inv g hC (fun x ↦ lt_of_lt_of_le (hg x) (by
        dsimp [C]; linarith [le_max_left C₁ C₂])),
      fun x ↦ lt_of_lt_of_le (hf' x) (by dsimp [C]; linarith [le_max_right C₁ C₂]),
      fun x ↦ lt_of_lt_of_le (hg x) (by dsimp [C]; linarith [le_max_left C₁ C₂])⟩

end Lemma32

/-! ### 5. Almost Isometric Self-Maps of $[0, \infty)$ -/

section HalfLine

/-- Every almost isometric map $f : [0, \infty) \to [0, \infty)$ stays within bounded distance of
the identity: there exists $C > 0$ such that $|f(t) - t| < C$ for all $t \ge 0$. -/
theorem IsAlmostIsometric.exists_dist_apply_lt_of_Ici
    {f : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ)} (hf : IsAlmostIsometric f) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : Set.Ici (0 : ℝ), dist (f t) t < C := by
  rcases hf with ⟨C₀, hC₀, hf⟩
  let z₀ : Set.Ici (0 : ℝ) := ⟨0, le_rfl⟩
  have ha₀ : (0 : ℝ) ≤ (f z₀ : ℝ) := (f z₀).2
  refine ⟨(f z₀ : ℝ) + C₀, by linarith, fun t ↦ ?_⟩
  have h := hf t z₀
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq] at h
  rw [Subtype.dist_eq, Real.dist_eq]
  have ht : (0 : ℝ) ≤ (t : ℝ) := t.2
  have hft : (0 : ℝ) ≤ (f t : ℝ) := (f t).2
  have hz₀ : (z₀ : ℝ) = 0 := rfl
  rw [hz₀, sub_zero, abs_of_nonneg ht] at h
  rw [abs_lt] at h ⊢
  constructor
  · have habs : |(f t : ℝ) - (f z₀ : ℝ)| ≤ (f t : ℝ) + (f z₀ : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    linarith
  · have habs : (f t : ℝ) - (f z₀ : ℝ) ≤ |(f t : ℝ) - (f z₀ : ℝ)| := le_abs_self _
    linarith

end HalfLine

end Papers.arxiv_2212_01863
