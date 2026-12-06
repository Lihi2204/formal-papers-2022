module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Zoltán Kiss, Péter L. Simon, "On
   parameter identifiability in network-based epidemic models", arXiv:2208.07543,
   https://arxiv.org/abs/2208.07543. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# General Parameter Identifiability Framework

Formalizes Section 2 of Kiss and Simon (`arXiv:2208.07543`): parameterized
ordinary differential equation systems $\dot{x}(t) = f(x(t), \mu)$ with observation maps
$y(t) = h(x(t), \mu)$, parameter identification equations $F(\mu) = 0$, strong and weak
unidentifiability in terms of non-uniqueness and infinite measure of sublevel sets
$\{\mu \in D \mid \|F(\mu)\| < \varepsilon\}$, general affine-in-$\tau$ linear systems, and
sufficient criteria for infinite one-dimensional Lebesgue measure of sublevel sets on rays.

## Main declarations

- `Papers.arxiv_2208_07543.IsOdeSolution`: solution predicate for $\dot{x}(t) = f(x(t), \mu)$.
- `Papers.arxiv_2208_07543.observedTrajectory`: observation trajectory $t \mapsto h(x(t), \mu)$.
- `Papers.arxiv_2208_07543.IdentifiableOn`: unique solvability of $F(\mu) = 0$ on a domain $D$.
- `Papers.arxiv_2208_07543.StronglyUnidentifiableOn`,
  `Papers.arxiv_2208_07543.InfinitelyStronglyUnidentifiableOn`: non-unique and infinite
  exact solution sets of $F(\mu) = 0$ on $D$.
- `Papers.arxiv_2208_07543.WeaklyUnidentifiableOn`,
  `Papers.arxiv_2208_07543.WeaklyUnidentifiableAt`: infinite measure of approximate solution
  sublevel sets $\{\mu \in D \mid \|F(\mu)\| < \varepsilon\}$.
- `Papers.arxiv_2208_07543.affineLinearSystem`,
  `Papers.arxiv_2208_07543.affineLinearSystem_iff_unique`: general linear system
  $\tau l(n) - \gamma = \lambda$ and $\tau - A(n)\gamma = 0$ in $(\tau, \gamma)$.
- `Papers.arxiv_2208_07543.volume_sublevel_tendsto_eq_top`,
  `Papers.arxiv_2208_07543.volume_sublevel_strictMono_eq_top`,
  `Papers.arxiv_2208_07543.volume_sublevel_strictAnti_eq_top`: infinite Lebesgue measure of
  $\varepsilon$-sublevel sets on $(a, \infty)$ for convergent and monotone functions.

## Source correspondence

- `param_unindent_cikk_arxiv.tex`, Section 2 (lines 143–185).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_07543

open Filter MeasureTheory Set Topology

section OdeAndIdentifiability

variable {E P F : Type*}

/-- A differentiable curve `x : ℝ → E` solves the parameterized autonomous ODE
`x'(t) = f (x t) μ` for all `t : ℝ`. -/
@[expose] def IsOdeSolution [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → P → E) (μ : P) (x : ℝ → E) : Prop :=
  ∀ t : ℝ, HasDerivAt x (f (x t) μ) t

theorem isOdeSolution_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → P → E) (μ : P) (x : ℝ → E) :
    IsOdeSolution f μ x ↔ ∀ t : ℝ, HasDerivAt x (f (x t) μ) t :=
  Iff.rfl

/-- The observation trajectory `y(t) = h(x(t), μ)` associated to a state trajectory `x` and
parameter `μ`. -/
@[expose] def observedTrajectory (h : E → P → F) (x : ℝ → E) (μ : P) (t : ℝ) : F :=
  h (x t) μ

@[simp]
theorem observedTrajectory_apply (h : E → P → F) (x : ℝ → E) (μ : P) (t : ℝ) :
    observedTrajectory h x μ t = h (x t) μ :=
  rfl

/-- Parameter identifiability on a domain `D : Set P`: the equation `F μ = 0` has at most one
solution in `D`. -/
@[expose] def IdentifiableOn [Zero F] (D : Set P) (F_map : P → F) : Prop :=
  {μ ∈ D | F_map μ = 0}.Subsingleton

theorem identifiableOn_def [Zero F] (D : Set P) (F_map : P → F) :
    IdentifiableOn D F_map ↔
      ∀ μ₁ ∈ D, ∀ μ₂ ∈ D, F_map μ₁ = 0 → F_map μ₂ = 0 → μ₁ = μ₂ :=
  ⟨fun h _ h₁ _ h₂ hf₁ hf₂ ↦ h ⟨h₁, hf₁⟩ ⟨h₂, hf₂⟩,
   fun h _ ⟨h₁, hf₁⟩ _ ⟨h₂, hf₂⟩ ↦ h _ h₁ _ h₂ hf₁ hf₂⟩

/-- Strong unidentifiability on a domain `D : Set P`: the equation `F μ = 0` has at least two
distinct solutions in `D`. -/
@[expose] def StronglyUnidentifiableOn [Zero F] (D : Set P) (F_map : P → F) : Prop :=
  {μ ∈ D | F_map μ = 0}.Nontrivial

theorem stronglyUnidentifiableOn_def [Zero F] (D : Set P) (F_map : P → F) :
    StronglyUnidentifiableOn D F_map ↔
      ∃ μ₁ ∈ D, ∃ μ₂ ∈ D, μ₁ ≠ μ₂ ∧ F_map μ₁ = 0 ∧ F_map μ₂ = 0 :=
  ⟨fun ⟨_, ⟨h₁, hf₁⟩, _, ⟨h₂, hf₂⟩, hne⟩ ↦ ⟨_, h₁, _, h₂, hne, hf₁, hf₂⟩,
   fun ⟨μ₁, h₁, μ₂, h₂, hne, hf₁, hf₂⟩ ↦ ⟨μ₁, ⟨h₁, hf₁⟩, μ₂, ⟨h₂, hf₂⟩, hne⟩⟩

theorem stronglyUnidentifiableOn_not_identifiableOn [Zero F] {D : Set P} {F_map : P → F}
    (h : StronglyUnidentifiableOn D F_map) : ¬ IdentifiableOn D F_map :=
  not_subsingleton_iff.mpr h

/-- Infinite strong unidentifiability on `D : Set P`: the exact solution set `{μ ∈ D | F μ = 0}`
is infinite. -/
@[expose] def InfinitelyStronglyUnidentifiableOn [Zero F] (D : Set P) (F_map : P → F) : Prop :=
  {μ ∈ D | F_map μ = 0}.Infinite

theorem infinitelyStronglyUnidentifiableOn_def [Zero F] (D : Set P) (F_map : P → F) :
    InfinitelyStronglyUnidentifiableOn D F_map ↔ {μ ∈ D | F_map μ = 0}.Infinite :=
  Iff.rfl

theorem InfinitelyStronglyUnidentifiableOn.stronglyUnidentifiableOn [Zero F]
    {D : Set P} {F_map : P → F} (h : InfinitelyStronglyUnidentifiableOn D F_map) :
    StronglyUnidentifiableOn D F_map :=
  h.nontrivial

/-- Weak unidentifiability on `D : Set P` with respect to a measure `ν`: for every `ε > 0`, the
approximate solution set `{μ ∈ D | ‖F μ‖ < ε}` has infinite measure (`⊤`). -/
@[expose] def WeaklyUnidentifiableOn [MeasurableSpace P] [NormedAddCommGroup F]
    (ν : Measure P) (D : Set P) (F_map : P → F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ν {μ ∈ D | ‖F_map μ‖ < ε} = ⊤

theorem weaklyUnidentifiableOn_def [MeasurableSpace P] [NormedAddCommGroup F]
    (ν : Measure P) (D : Set P) (F_map : P → F) :
    WeaklyUnidentifiableOn ν D F_map ↔ ∀ ε : ℝ, 0 < ε → ν {μ ∈ D | ‖F_map μ‖ < ε} = ⊤ :=
  Iff.rfl

/-- Weak unidentifiability around a reference parameter `μStar` at tolerance `ε`: the set of
parameters `μ ∈ D` with `‖F μ - F μStar‖ < ε` has infinite measure (`⊤`). -/
@[expose] def WeaklyUnidentifiableAt [MeasurableSpace P] [NormedAddCommGroup F]
    (ν : Measure P) (D : Set P) (F_map : P → F) (μStar : P) (ε : ℝ) : Prop :=
  ν {μ ∈ D | ‖F_map μ - F_map μStar‖ < ε} = ⊤

theorem weaklyUnidentifiableAt_def [MeasurableSpace P] [NormedAddCommGroup F]
    (ν : Measure P) (D : Set P) (F_map : P → F) (μStar : P) (ε : ℝ) :
    WeaklyUnidentifiableAt ν D F_map μStar ε ↔
      ν {μ ∈ D | ‖F_map μ - F_map μStar‖ < ε} = ⊤ :=
  Iff.rfl

end OdeAndIdentifiability

section AffineLinearSystem

/-- The general two-equation parameter identification system
`τ * l n - γ = lam` and `τ - A n * γ = 0`. -/
@[expose] def affineLinearSystem (l A : ℝ → ℝ) (lam n τ γ : ℝ) : Prop :=
  τ * l n - γ = lam ∧ τ - A n * γ = 0

theorem affineLinearSystem_def (l A : ℝ → ℝ) (lam n τ γ : ℝ) :
    affineLinearSystem l A lam n τ γ ↔ τ * l n - γ = lam ∧ τ - A n * γ = 0 :=
  Iff.rfl

/-- When `n` is known and the determinant `l n * A n - 1` is nonzero, the general linear system
for `(τ, γ)` has a unique closed-form solution. -/
theorem affineLinearSystem_iff_unique {l A : ℝ → ℝ} {lam n τ γ : ℝ}
    (hdet : l n * A n - 1 ≠ 0) :
    affineLinearSystem l A lam n τ γ ↔
      τ = lam * A n / (l n * A n - 1) ∧ γ = lam / (l n * A n - 1) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hτ : τ = A n * γ := sub_eq_zero.mp h2
    have hγ_eq : γ * (l n * A n - 1) = lam := by
      calc
        γ * (l n * A n - 1) = (A n * γ) * l n - γ := by ring
        _ = τ * l n - γ := by rw [← hτ]
        _ = lam := h1
    have hγ : γ = lam / (l n * A n - 1) := eq_div_of_mul_eq hdet hγ_eq
    refine ⟨?_, hγ⟩
    rw [hτ, hγ]
    ring
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [div_mul_eq_mul_div, ← sub_div,
        show lam * A n * l n - lam = lam * (l n * A n - 1) by ring,
        mul_div_cancel_right₀ _ hdet]
    · field_simp [hdet]
      ring

/-- Eliminating `τ` from `affineLinearSystem l A lam n τ γ` yields the single scalar relation
`lam + γ = γ * (l n * A n)`. -/
theorem affineLinearSystem_elim {l A : ℝ → ℝ} {lam n τ γ : ℝ}
    (h : affineLinearSystem l A lam n τ γ) :
    lam + γ = γ * (l n * A n) := by
  rcases h with ⟨h1, h2⟩
  have hτ : τ = A n * γ := sub_eq_zero.mp h2
  calc
    lam + γ = (τ * l n - γ) + γ := by rw [h1]
    _ = (A n * γ) * l n := by rw [hτ]; ring
    _ = γ * (l n * A n) := by ring

end AffineLinearSystem

section MeasureSublevelCriteria

/-- If `g : ℝ → ℝ` tends to `L` as `n → ∞`, then for every `a : ℝ` and every `ε > 0`, the
sublevel set `{n ∈ Ioi a | |g n - L| < ε}` contains an infinite half-line and therefore has
infinite Lebesgue measure (`⊤`). -/
theorem volume_sublevel_tendsto_eq_top {g : ℝ → ℝ} {L : ℝ}
    (htend : Tendsto g atTop (nhds L)) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    volume {n ∈ Ioi a | |g n - L| < ε} = ⊤ := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
  have hsub : Ioi (max a N) ⊆ {n ∈ Ioi a | |g n - L| < ε} := by
    intro n hn
    simp only [mem_Ioi, max_lt_iff] at hn
    refine ⟨hn.1, ?_⟩
    simpa [Real.dist_eq] using hN n (le_of_lt hn.2)
  exact measure_mono_top hsub Real.volume_Ioi

/-- If `g : ℝ → ℝ` is strictly increasing on `Ioi a` and tends to `L` as `n → ∞`, then for every
`nStar > a` and every `ε ≥ L - g nStar`, the sublevel set `{n ∈ Ioi a | |g n - g nStar| < ε}`
contains `Ioi nStar` and has infinite Lebesgue measure (`⊤`). -/
theorem volume_sublevel_strictMono_eq_top {g : ℝ → ℝ} {L a nStar ε : ℝ}
    (hmono : StrictMonoOn g (Ioi a)) (htend : Tendsto g atTop (nhds L))
    (hnStar : a < nStar) (hε : L - g nStar ≤ ε) :
    volume {n ∈ Ioi a | |g n - g nStar| < ε} = ⊤ := by
  have hltL : ∀ n ∈ Ioi a, g n < L := by
    intro n hn
    have hn1 : n + 1 ∈ Ioi a := by
      simp only [mem_Ioi] at hn ⊢
      linarith
    have hlt : g n < g (n + 1) := hmono hn hn1 (by linarith)
    have hle : g (n + 1) ≤ L := by
      refine ge_of_tendsto htend ?_
      filter_upwards [eventually_ge_atTop (n + 1)] with m hm
      rcases eq_or_lt_of_le hm with rfl | hmlt
      · exact le_rfl
      · exact (hmono hn1 (lt_trans hn1 hmlt) hmlt).le
    exact lt_of_lt_of_le hlt hle
  have hsub : Ioi nStar ⊆ {n ∈ Ioi a | |g n - g nStar| < ε} := by
    intro n hn
    have hn_gt : nStar < n := mem_Ioi.mp hn
    have hna : a < n := lt_trans hnStar hn_gt
    have hgn_gt : g nStar < g n := hmono hnStar hna hn_gt
    have hgn_lt : g n < L := hltL n hna
    refine ⟨hna, ?_⟩
    rw [abs_of_pos (sub_pos.mpr hgn_gt)]
    linarith
  exact measure_mono_top hsub Real.volume_Ioi

/-- If `g : ℝ → ℝ` is strictly decreasing on `Ioi a` and tends to `L` as `n → ∞`, then for every
`nStar > a` and every `ε ≥ g nStar - L`, the sublevel set `{n ∈ Ioi a | |g n - g nStar| < ε}`
contains `Ioi nStar` and has infinite Lebesgue measure (`⊤`). -/
theorem volume_sublevel_strictAnti_eq_top {g : ℝ → ℝ} {L a nStar ε : ℝ}
    (hanti : StrictAntiOn g (Ioi a)) (htend : Tendsto g atTop (nhds L))
    (hnStar : a < nStar) (hε : g nStar - L ≤ ε) :
    volume {n ∈ Ioi a | |g n - g nStar| < ε} = ⊤ := by
  have hgtL : ∀ n ∈ Ioi a, L < g n := by
    intro n hn
    have hn1 : n + 1 ∈ Ioi a := by
      simp only [mem_Ioi] at hn ⊢
      linarith
    have hgt : g (n + 1) < g n := hanti hn hn1 (by linarith)
    have hge : L ≤ g (n + 1) := by
      refine le_of_tendsto htend ?_
      filter_upwards [eventually_ge_atTop (n + 1)] with m hm
      rcases eq_or_lt_of_le hm with rfl | hmlt
      · exact le_rfl
      · exact (hanti hn1 (lt_trans hn1 hmlt) hmlt).le
    exact lt_of_le_of_lt hge hgt
  have hsub : Ioi nStar ⊆ {n ∈ Ioi a | |g n - g nStar| < ε} := by
    intro n hn
    have hn_gt : nStar < n := mem_Ioi.mp hn
    have hna : a < n := lt_trans hnStar hn_gt
    have hgn_lt : g n < g nStar := hanti hnStar hna hn_gt
    have hgn_gt : L < g n := hgtL n hna
    refine ⟨hna, ?_⟩
    rw [abs_of_neg (sub_neg.mpr hgn_lt)]
    linarith
  exact measure_mono_top hsub Real.volume_Ioi

end MeasureSublevelCriteria

end Papers.arxiv_2208_07543
