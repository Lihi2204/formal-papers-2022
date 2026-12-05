module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Curien, "Erd\"os-R\'enyi
   Poissonized", arXiv:2211.01828, https://arxiv.org/abs/2211.01828. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01828.FluidLimit

import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Giant Component Phase Transition for `G_{Poi}(α_n, c / n)` (`cor:giant`)

This module formalizes Corollary `\label{cor:giant}` from Section 2.1 of Nicolas Curien's
*Erdős–Rényi Poissonized* (`arXiv:2211.01828`, lines 248–253):

1. **Component-size observables on finite graphs**: `maxComponentSize` and `secondMaxComponentSize`,
   their isomorphism invariance, pullback monotonicity (`maxComponentSize_comap_le`), the
   supercritical sandwich dichotomy (`secondMaxComponentSize_comap_dichotomy`), uniqueness of the
   strictly largest component (`exists_unique_component_of_secondMaxComponentSize_lt`), and
   measurability on `PoissonERGraph`.
2. **Tail bound on remaining unexplored core vertices**:
   `tendsto_prob_explorationState_fst_ge_general` bounds `(explorationState ⌊x n⌋₊ g).1 / n`
   using `hasLaw_explorationState_fst` and Markov's inequality.
3. **Phase transition for `G_{Poi}(α_n, c / n)` and `G_{Poi}(n, c / n)` (`cor:giant`)**:
   - Subcritical (`0 < c < 1`): `cor_giant_subcritical_general` and `cor_giant_subcritical`.
   - Supercritical (`1 < c`): `cor_giant_supercritical_max_general`, `cor_giant_supercritical_max`,
     `cor_giant_supercritical_second_general`, `cor_giant_supercritical_second`, and
     `cor_giant_supercritical_unique`.

The depoissonization sandwich (`\label{paragraph:back}`, `\label{eq:sandwhich}`) and fixed-size
`G(n, c / n)` phase transition follow in `GiantSandwich.lean`.

## Source correspondence

`PoissonER.tex` (lines 248–253):
- Corollary `\label{cor:giant}`: `maxComponentSize`, `secondMaxComponentSize`,
  `tendsto_prob_explorationState_fst_ge_general`, `cor_giant_subcritical_general`,
  `cor_giant_subcritical`, `cor_giant_supercritical_max_general`, `cor_giant_supercritical_max`,
  `cor_giant_supercritical_second_general`, `cor_giant_supercritical_second`,
  `cor_giant_supercritical_unique`.
-/

public section

namespace Papers.arxiv_2211_01828

open Filter MeasureTheory ProbabilityTheory SimpleGraph Topology
open scoped ENNReal NNReal Finset

/-! ### 1. Component-Size Observables on Finite Simple Graphs -/

/-- The size (number of vertices) of a largest connected component of a finite simple graph `G`
(defaulting to `0` on an empty vertex type). -/
@[expose] noncomputable def maxComponentSize {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact Finset.univ.sup fun C : G.ConnectedComponent ↦ C.supp.ncard

/-- Definitional unfolding of `maxComponentSize`. -/
theorem maxComponentSize_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxComponentSize G =
      (by classical exact Finset.univ.sup fun C : G.ConnectedComponent ↦ C.supp.ncard) := rfl

/-- Every connected component of `G` has size at most `maxComponentSize G`. -/
theorem le_maxComponentSize {V : Type*} [Fintype V] {G : SimpleGraph V}
    (C : G.ConnectedComponent) : C.supp.ncard ≤ maxComponentSize G := by
  classical
  rw [maxComponentSize_def]
  exact Finset.le_sup (f := fun D : G.ConnectedComponent ↦ D.supp.ncard) (Finset.mem_univ C)

/-- `maxComponentSize G ≤ m` iff every connected component of `G` has size at most `m`. -/
theorem maxComponentSize_le_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ} :
    maxComponentSize G ≤ m ↔ ∀ C : G.ConnectedComponent, C.supp.ncard ≤ m := by
  classical
  rw [maxComponentSize_def, Finset.sup_le_iff]
  simp only [Finset.mem_univ, true_implies]

/-- On a nonempty finite graph `G`, `maxComponentSize G` is attained by some connected component. -/
theorem exists_component_ncard_eq_maxComponentSize {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ C : G.ConnectedComponent, C.supp.ncard = maxComponentSize G := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  have hne : (Finset.univ : Finset G.ConnectedComponent).Nonempty :=
    ⟨G.connectedComponentMk v, Finset.mem_univ _⟩
  obtain ⟨C, _, hC⟩ :=
    Finset.exists_mem_eq_sup _ hne (fun D : G.ConnectedComponent ↦ D.supp.ncard)
  exact ⟨C, hC.symm⟩

/-- Whenever `0 < maxComponentSize G`, some connected component attains `maxComponentSize G`. -/
theorem exists_component_ncard_eq_maxComponentSize_of_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hpos : 0 < maxComponentSize G) :
    ∃ C : G.ConnectedComponent, C.supp.ncard = maxComponentSize G := by
  have hne : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h0 : maxComponentSize G ≤ 0 := maxComponentSize_le_iff.mpr fun C ↦ by
      obtain ⟨v, _⟩ := C.nonempty_supp
      exact (IsEmpty.false v).elim
    omega
  exact exists_component_ncard_eq_maxComponentSize G

private lemma maxComponentSize_lt_real_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {r : ℝ} (hr : 0 < r) :
    (maxComponentSize G : ℝ) < r ↔ ∀ C : G.ConnectedComponent, (C.supp.ncard : ℝ) < r := by
  refine ⟨fun h C ↦ (Nat.cast_le.mpr (le_maxComponentSize C)).trans_lt h, fun h ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (maxComponentSize G) with h0 | hpos
  · rwa [h0, Nat.cast_zero]
  · obtain ⟨C, hC⟩ := exists_component_ncard_eq_maxComponentSize_of_pos hpos
    rw [← hC]; exact h C

private lemma image_supp_subset_map_supp {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G →g H) (C : G.ConnectedComponent) :
    φ '' C.supp ⊆ (C.map φ).supp := by
  rintro _ ⟨v, hv, rfl⟩
  rw [ConnectedComponent.mem_supp_iff] at hv ⊢
  rw [← hv, ConnectedComponent.map_mk]

/-- Pulling back a finite graph along an injective vertex map cannot increase its maximum
component size. -/
theorem maxComponentSize_comap_le {V W : Type*} [Fintype V] [Fintype W]
    {f : V → W} (hf : Function.Injective f) (H : SimpleGraph W) :
    maxComponentSize (H.comap f) ≤ maxComponentSize H := by
  rw [maxComponentSize_le_iff]
  intro C
  let φ : H.comap f →g H := ⟨f, fun h ↦ h⟩
  have hsub : f '' C.supp ⊆ (C.map φ).supp := image_supp_subset_map_supp φ C
  calc C.supp.ncard = (f '' C.supp).ncard := (Set.ncard_image_of_injective C.supp hf).symm
    _ ≤ (C.map φ).supp.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ maxComponentSize H := le_maxComponentSize (C.map φ)

/-- Graph isomorphisms preserve `maxComponentSize`. -/
theorem maxComponentSize_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    maxComponentSize G = maxComponentSize H := by
  have hG : G = H.comap e := by ext u v; exact e.map_rel_iff.symm
  have hH : H = G.comap e.symm := by ext u v; exact e.symm.map_rel_iff.symm
  exact le_antisymm (hG ▸ maxComponentSize_comap_le e.injective H)
    (hH ▸ maxComponentSize_comap_le e.symm.injective G)

/-- The size of a second-largest connected component of a finite simple graph `G`, defined as the
maximum of `min |C₁| |C₂|` over all pairs of distinct connected components `C₁ ≠ C₂` (and `0` if
`G` has at most one connected component). -/
@[expose] noncomputable def secondMaxComponentSize {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℕ := by
  classical
  exact Finset.univ.sup fun p : G.ConnectedComponent × G.ConnectedComponent ↦
    if p.1 ≠ p.2 then min p.1.supp.ncard p.2.supp.ncard else 0

/-- Definitional unfolding of `secondMaxComponentSize`. -/
theorem secondMaxComponentSize_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    secondMaxComponentSize G =
      (by
        classical
        exact Finset.univ.sup fun p : G.ConnectedComponent × G.ConnectedComponent ↦
          if p.1 ≠ p.2 then min p.1.supp.ncard p.2.supp.ncard else 0) := rfl

/-- `secondMaxComponentSize G ≤ m` iff every pair of distinct connected components has minimum
size at most `m`. -/
theorem secondMaxComponentSize_le_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ} :
    secondMaxComponentSize G ≤ m ↔
      ∀ C₁ C₂ : G.ConnectedComponent, C₁ ≠ C₂ → min C₁.supp.ncard C₂.supp.ncard ≤ m := by
  classical
  rw [secondMaxComponentSize_def, Finset.sup_le_iff]
  constructor
  · intro h C₁ C₂ hne
    simpa [hne] using h (C₁, C₂) (Finset.mem_univ _)
  · intro h p _
    split_ifs with hne
    · exact h p.1 p.2 hne
    · exact Nat.zero_le m

/-- For any two distinct connected components `C₁ ≠ C₂`, `min |C₁| |C₂| ≤ secondMaxComponentSize G`.
-/
theorem le_secondMaxComponentSize_of_ne {V : Type*} [Fintype V] {G : SimpleGraph V}
    {C₁ C₂ : G.ConnectedComponent} (hne : C₁ ≠ C₂) :
    min C₁.supp.ncard C₂.supp.ncard ≤ secondMaxComponentSize G :=
  secondMaxComponentSize_le_iff.mp le_rfl C₁ C₂ hne

/-- `secondMaxComponentSize G` never exceeds `maxComponentSize G`. -/
theorem secondMaxComponentSize_le_maxComponentSize {V : Type*} [Fintype V] (G : SimpleGraph V) :
    secondMaxComponentSize G ≤ maxComponentSize G :=
  secondMaxComponentSize_le_iff.mpr fun C₁ _ _ ↦ (min_le_left _ _).trans (le_maxComponentSize C₁)

private lemma secondMaxComponentSize_lt_real_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {r : ℝ} (hr : 0 < r) :
    (secondMaxComponentSize G : ℝ) < r ↔
      ∀ C₁ C₂ : G.ConnectedComponent, C₁ ≠ C₂ →
        ((min C₁.supp.ncard C₂.supp.ncard : ℕ) : ℝ) < r := by
  classical
  refine ⟨fun h C₁ C₂ hne ↦
    (Nat.cast_le.mpr (le_secondMaxComponentSize_of_ne hne)).trans_lt h, fun h ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (secondMaxComponentSize G) with h0 | hpos
  · rwa [h0, Nat.cast_zero]
  · have hne : (Finset.univ : Finset (G.ConnectedComponent × G.ConnectedComponent)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : secondMaxComponentSize G = 0 := by rw [secondMaxComponentSize_def, hemp]; simp
      omega
    obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup _ hne
      (fun q : G.ConnectedComponent × G.ConnectedComponent ↦
        if q.1 ≠ q.2 then min q.1.supp.ncard q.2.supp.ncard else 0)
    have hp' : secondMaxComponentSize G =
        if p.1 ≠ p.2 then min p.1.supp.ncard p.2.supp.ncard else 0 := hp
    split_ifs at hp' with hne_p
    · rw [hp']; exact h p.1 p.2 hne_p
    · omega

private lemma secondMaxComponentSize_le_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    secondMaxComponentSize G ≤ secondMaxComponentSize H := by
  rw [secondMaxComponentSize_le_iff]
  intro C₁ C₂ hne
  have hmap_inj : Function.Injective (ConnectedComponent.map e.toHom) := by
    intro A B hAB
    have hcomp : ConnectedComponent.map e.symm.toHom (ConnectedComponent.map e.toHom A) =
        ConnectedComponent.map e.symm.toHom (ConnectedComponent.map e.toHom B) :=
      congrArg (ConnectedComponent.map e.symm.toHom) hAB
    have hsymm : ∀ D : G.ConnectedComponent,
        ConnectedComponent.map e.symm.toHom (ConnectedComponent.map e.toHom D) = D := fun D ↦ by
      induction D using ConnectedComponent.ind with | _ v =>
      simp [ConnectedComponent.map_mk]
    simpa [hsymm] using hcomp
  have hcard : ∀ D : G.ConnectedComponent, D.supp.ncard ≤ (D.map e.toHom).supp.ncard := fun D ↦ by
    calc D.supp.ncard = (e '' D.supp).ncard :=
          (Set.ncard_image_of_injective D.supp e.injective).symm
      _ ≤ (D.map e.toHom).supp.ncard :=
        Set.ncard_le_ncard (image_supp_subset_map_supp e.toHom D) (Set.toFinite _)
  exact (min_le_min (hcard C₁) (hcard C₂)).trans
    (le_secondMaxComponentSize_of_ne (fun h ↦ hne (hmap_inj h)))

/-- Graph isomorphisms preserve `secondMaxComponentSize`. -/
theorem secondMaxComponentSize_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    secondMaxComponentSize G = secondMaxComponentSize H :=
  le_antisymm (secondMaxComponentSize_le_of_iso e) (secondMaxComponentSize_le_of_iso e.symm)

/-- Whenever `secondMaxComponentSize G < maxComponentSize G`, there is a unique connected component
of `G` attaining `maxComponentSize G`, and every other component has size at most
`secondMaxComponentSize G`. -/
theorem exists_unique_component_of_secondMaxComponentSize_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : secondMaxComponentSize G < maxComponentSize G) :
    ∃! C : G.ConnectedComponent,
      C.supp.ncard = maxComponentSize G ∧
        ∀ C' : G.ConnectedComponent, C' ≠ C → C'.supp.ncard ≤ secondMaxComponentSize G := by
  obtain ⟨C, hC⟩ := exists_component_ncard_eq_maxComponentSize_of_pos ((Nat.zero_le _).trans_lt h)
  refine ⟨C, ⟨hC, fun C' hne ↦ ?_⟩, fun C₁ ⟨hC₁, _⟩ ↦ ?_⟩
  · have hmin : min C'.supp.ncard C.supp.ncard ≤ secondMaxComponentSize G :=
      le_secondMaxComponentSize_of_ne hne
    rw [hC] at hmin
    omega
  · by_contra hne
    have hmin : min C₁.supp.ncard C.supp.ncard ≤ secondMaxComponentSize G :=
      le_secondMaxComponentSize_of_ne hne
    rw [hC, hC₁, min_self] at hmin
    omega

/-- **Deterministic sandwich dichotomy**: if `f : V → W` is injective, `H.comap f` has a component
`C₁` of size at least `a`, and `secondMaxComponentSize (H.comap f) ≥ b > 0`, then in `H` either
two distinct components have size at least `min a b` (so `min a b ≤ secondMaxComponentSize H`) or
`C₁` merges with another component of size at least `b` (so `a + b ≤ maxComponentSize H`). -/
theorem secondMaxComponentSize_comap_dichotomy {V W : Type*} [Fintype V] [Fintype W]
    {f : V → W} (hf : Function.Injective f) (H : SimpleGraph W)
    {C₁ : (H.comap f).ConnectedComponent} {a b : ℕ}
    (ha : a ≤ C₁.supp.ncard) (hb0 : 0 < b) (hb : b ≤ secondMaxComponentSize (H.comap f)) :
    min a b ≤ secondMaxComponentSize H ∨ a + b ≤ maxComponentSize H := by
  classical
  have hpos : 0 < secondMaxComponentSize (H.comap f) := lt_of_lt_of_le hb0 hb
  have hne : (Finset.univ :
      Finset ((H.comap f).ConnectedComponent × (H.comap f).ConnectedComponent)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : secondMaxComponentSize (H.comap f) = 0 := by
      rw [secondMaxComponentSize_def, hemp]; simp
    omega
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup _ hne
    (fun q : (H.comap f).ConnectedComponent × (H.comap f).ConnectedComponent ↦
      if q.1 ≠ q.2 then min q.1.supp.ncard q.2.supp.ncard else 0)
  have hp' : secondMaxComponentSize (H.comap f) =
      if p.1 ≠ p.2 then min p.1.supp.ncard p.2.supp.ncard else 0 := hp
  split_ifs at hp' with hp_ne
  · have hC₂ : ∃ C₂ : (H.comap f).ConnectedComponent, C₁ ≠ C₂ ∧ b ≤ C₂.supp.ncard := by
      by_cases h1 : C₁ = p.1
      · exact ⟨p.2, h1 ▸ hp_ne, hb.trans (hp'.le.trans (min_le_right _ _))⟩
      · exact ⟨p.1, h1, hb.trans (hp'.le.trans (min_le_left _ _))⟩
    obtain ⟨C₂, hne₁₂, hb₂⟩ := hC₂
    let φ : H.comap f →g H := ⟨f, fun h ↦ h⟩
    let D₁ := C₁.map φ; let D₂ := C₂.map φ
    have hsub₁ : f '' C₁.supp ⊆ D₁.supp := image_supp_subset_map_supp φ C₁
    have hsub₂ : f '' C₂.supp ⊆ D₂.supp := image_supp_subset_map_supp φ C₂
    have ha' : a ≤ D₁.supp.ncard :=
      ha.trans ((Set.ncard_image_of_injective C₁.supp hf).symm.trans_le
        (Set.ncard_le_ncard hsub₁ (Set.toFinite _)))
    have hb' : b ≤ D₂.supp.ncard :=
      hb₂.trans ((Set.ncard_image_of_injective C₂.supp hf).symm.trans_le
        (Set.ncard_le_ncard hsub₂ (Set.toFinite _)))
    by_cases hD : D₁ = D₂
    · right
      have hdisjC : Disjoint C₁.supp C₂.supp := Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
        rw [ConnectedComponent.mem_supp_iff] at hv₁ hv₂
        exact hne₁₂ (hv₁.symm.trans hv₂)
      have hdisjImg : Disjoint (f '' C₁.supp) (f '' C₂.supp) :=
        Set.disjoint_image_of_injective hf hdisjC
      have hunion : f '' C₁.supp ∪ f '' C₂.supp ⊆ D₁.supp :=
        Set.union_subset hsub₁ (hD ▸ hsub₂)
      calc a + b ≤ C₁.supp.ncard + C₂.supp.ncard := add_le_add ha hb₂
        _ = (f '' C₁.supp).ncard + (f '' C₂.supp).ncard := by
            rw [Set.ncard_image_of_injective _ hf, Set.ncard_image_of_injective _ hf]
        _ = (f '' C₁.supp ∪ f '' C₂.supp).ncard :=
            (Set.ncard_union_eq hdisjImg (Set.toFinite _) (Set.toFinite _)).symm
        _ ≤ D₁.supp.ncard := Set.ncard_le_ncard hunion (Set.toFinite _)
        _ ≤ maxComponentSize H := le_maxComponentSize D₁
    · left
      exact (min_le_min ha' hb').trans (le_secondMaxComponentSize_of_ne hD)
  · omega

private lemma measurable_of_finite_simpleGraph {V β : Type*} [Finite V] [MeasurableSpace β]
    (F : SimpleGraph V → β) : Measurable F := fun s _ ↦
  (Set.to_countable (F ⁻¹' s)).measurableSet

/-- Measurability of `maxComponentSize (coreGraph ·)` on `PoissonERGraph`. -/
@[fun_prop]
theorem measurable_maxComponentSize_coreGraph :
    Measurable fun g : PoissonERGraph ↦ maxComponentSize (coreGraph g) :=
  measurable_sigma_of_fiber _ fun N ↦
    (measurable_of_finite_simpleGraph (maxComponentSize (V := Fin N))).comp
      (SimpleGraph.measurable_comap (Sum.inr : Fin N → ℕ ⊕ Fin N))

/-- Measurability of `secondMaxComponentSize (coreGraph ·)` on `PoissonERGraph`. -/
@[fun_prop]
theorem measurable_secondMaxComponentSize_coreGraph :
    Measurable fun g : PoissonERGraph ↦ secondMaxComponentSize (coreGraph g) :=
  measurable_sigma_of_fiber _ fun N ↦
    (measurable_of_finite_simpleGraph (secondMaxComponentSize (V := Fin N))).comp
      (SimpleGraph.measurable_comap (Sum.inr : Fin N → ℕ ⊕ Fin N))

/-! ### 2. Tail Bound on Remaining Unexplored Core Vertices -/

private lemma lintegral_natCast_poissonMeasure (r : ℝ≥0) :
    ∫⁻ m : ℕ, ENNReal.ofReal (m : ℝ) ∂ProbabilityTheory.poissonMeasure r =
      ENNReal.ofReal (r : ℝ) := by
  refine TauCeti.Probability.lintegral_ofReal_poissonMeasure (fun m ↦ Nat.cast_nonneg m) r ?_
  simpa only [Nat.descFactorial_one, pow_one] using
    TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 1

/-- **Remaining core tail bound (line 252)**: for `c > 0`, `α n / n → 1`, `δ > 0`, and `η > 0`,
there exists a finite horizon `x ≥ 2` such that eventually the probability that more than `δ n`
core vertices remain unexplored after `⌊x n⌋₊` steps is strictly less than `η`. -/
theorem tendsto_prob_explorationState_fst_ge_general {c : ℝ} (hc : 0 < c) {α : ℕ → ℝ≥0}
    (hα : Tendsto (fun n ↦ (α n : ℝ) / (n : ℝ)) atTop (𝓝 1))
    {δ : ℝ} (hδ : 0 < δ) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ x : ℝ≥0, (2 : ℝ≥0) ≤ x ∧
      ∀ᶠ n : ℕ in atTop,
        poissonErdosRenyi (α n) (sparseEdgeProb c n)
          {g | δ ≤ ((explorationState ⌊(x : ℝ) * (n : ℝ)⌋₊ g).1 : ℝ) / (n : ℝ)} < η := by
  obtain ⟨r, hr0, hrη⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < η := by
    by_cases htop : η = ⊤
    · exact ⟨1, one_pos, htop ▸ ENNReal.ofReal_lt_top⟩
    · have hpos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' htop
      refine ⟨η.toReal / 2, half_pos hpos, ?_⟩
      calc ENNReal.ofReal (η.toReal / 2)
          < ENNReal.ofReal η.toReal := (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (half_lt_self hpos)
        _ = η := ENNReal.ofReal_toReal htop
  have hexp_lim : Tendsto (fun y : ℝ ↦ Real.exp (-c * y)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id)
  have hev_y : ∀ᶠ y : ℝ in atTop, 2 ≤ y ∧ Real.exp (-c * y) < δ * r / 2 :=
    (eventually_ge_atTop (2 : ℝ)).and
      (hexp_lim.eventually (Iio_mem_nhds (by positivity : 0 < δ * r / 2)))
  obtain ⟨y, hy2, hy_exp⟩ := hev_y.exists
  let x : ℝ≥0 := ⟨y, by linarith⟩
  have hx2 : (2 : ℝ≥0) ≤ x := NNReal.coe_le_coe.mp hy2
  refine ⟨x, hx2, ?_⟩
  have hα_lim : ∀ᶠ n : ℕ in atTop, |(α n : ℝ) / (n : ℝ) - 1| < δ * r / 4 := by
    filter_upwards [eventually_atTop.mpr ((Metric.tendsto_atTop.mp hα) (δ * r / 4) (by positivity))]
      with n hn using by simpa only [Real.dist_eq] using hn
  have hrate :=
    eventually_forall_abs_lukaRate_div_sub_lt hc hα x (by positivity : 0 < δ * r / 4)
  filter_upwards [eventually_ge_atTop 1, hα_lim, hrate] with n hn1 hαn hrate_n
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  set k : ℕ := ⌊(x : ℝ) * (n : ℝ)⌋₊
  have hk_comm : k = ⌊(n : ℝ) * (x : ℝ)⌋₊ := by simp only [k, mul_comm]
  set lam : ℝ≥0 := α n * (unitInterval.toNNReal (unitInterval.symm (sparseEdgeProb c n))) ^ k
  have hset_eq : {g : PoissonERGraph | δ ≤ ((explorationState k g).1 : ℝ) / (n : ℝ)} =
      (fun g ↦ (explorationState k g).1) ⁻¹' {m : ℕ | δ * (n : ℝ) ≤ (m : ℝ)} := by
    ext g; simp only [Set.mem_ofPred_eq, Set.mem_preimage, le_div_iff₀ hnR]
  have hm_expl : Measurable fun g : PoissonERGraph ↦ (explorationState k g).1 :=
    measurable_poissonER_fst.comp (measurable_explorationState k)
  rw [hset_eq, ← Measure.map_apply hm_expl (Set.to_countable _).measurableSet,
    (hasLaw_explorationState_fst (α n) (sparseEdgeProb c n) k).map_eq]
  have hmarkov : ProbabilityTheory.poissonMeasure lam {m : ℕ | δ * (n : ℝ) ≤ (m : ℝ)} ≤
      ENNReal.ofReal ((lam : ℝ) / (δ * (n : ℝ))) := by
    have hmul := MeasureTheory.mul_meas_ge_le_lintegral₀
      (μ := ProbabilityTheory.poissonMeasure lam)
      (f := fun m : ℕ ↦ ENNReal.ofReal (m : ℝ))
      (measurable_of_countable _).aemeasurable (ENNReal.ofReal (δ * (n : ℝ)))
    rw [lintegral_natCast_poissonMeasure] at hmul
    have hsub : {m : ℕ | δ * (n : ℝ) ≤ (m : ℝ)} ⊆
        {m : ℕ | ENNReal.ofReal (δ * (n : ℝ)) ≤ ENNReal.ofReal (m : ℝ)} := fun m hm ↦
      ENNReal.ofReal_le_ofReal hm
    have hδn : (0 : ℝ) < δ * (n : ℝ) := mul_pos hδ hnR
    have hle1 : ENNReal.ofReal (δ * (n : ℝ)) *
        ProbabilityTheory.poissonMeasure lam {m : ℕ | δ * (n : ℝ) ≤ (m : ℝ)} ≤
        ENNReal.ofReal (lam : ℝ) :=
      (mul_le_mul_right (measure_mono hsub) _).trans hmul
    rw [ENNReal.ofReal_div_of_pos hδn]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hδn).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])
  have hlam_eq : (lam : ℝ) / (n : ℝ) = (α n : ℝ) / (n : ℝ) -
      (lukaRate (α n) (sparseEdgeProb c n) k : ℝ) / (n : ℝ) := by
    have h1 : (lam : ℝ) = (α n : ℝ) * (1 - (sparseEdgeProb c n : ℝ)) ^ k := by
      simp [lam, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    rw [h1, coe_lukaRate]; ring
  have hrate_x := hrate_n x le_rfl
  rw [← hk_comm] at hrate_x
  have hlam_lt : (lam : ℝ) / (n : ℝ) < δ * r := by
    rw [hlam_eq]
    have h1 := (abs_lt.mp hαn).2
    have h2 := (abs_lt.mp hrate_x).1
    have h3 : Real.exp (-c * (x : ℝ)) < δ * r / 2 := hy_exp
    linarith
  have hdiv_lt : (lam : ℝ) / (δ * (n : ℝ)) < r := by
    rw [mul_comm δ (n : ℝ), ← div_div, div_lt_iff₀ hδ]; linarith
  exact hmarkov.trans_lt ((ENNReal.ofReal_le_ofReal hdiv_lt.le).trans_lt hrη)

/-! ### 3. Corollary `cor:giant`: Phase Transition for `G_{Poi}(α_n, c / n)` -/

private lemma fluidDrift_sub_le_exp_mul (c s t : ℝ) :
    fluidDrift c t - fluidDrift c s ≤ (c * Real.exp (-c * s) - 1) * (t - s) := by
  have hdiff : fluidDrift c t - fluidDrift c s =
      Real.exp (-c * s) * (1 - Real.exp (-c * (t - s))) - (t - s) := by
    rw [fluidDrift_def, fluidDrift_def, mul_sub, mul_one, ← Real.exp_add]
    have harg : -c * s + -c * (t - s) = -c * t := by ring
    rw [harg]; ring
  have h1 : 1 - Real.exp (-c * (t - s)) ≤ c * (t - s) := by
    linarith [Real.add_one_le_exp (-c * (t - s))]
  have h2 : Real.exp (-c * s) * (1 - Real.exp (-c * (t - s))) ≤
      Real.exp (-c * s) * (c * (t - s)) :=
    mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  rw [hdiff]; linarith

private lemma fluidDrift_sub_le_of_lt_one {c s t : ℝ} (hc0 : 0 < c) (hs0 : 0 ≤ s) (hst : s ≤ t) :
    fluidDrift c t - fluidDrift c s ≤ -(1 - c) * (t - s) := by
  have hexp : Real.exp (-c * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h := fluidDrift_sub_le_exp_mul c s t
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have hmul : (c * Real.exp (-c * s) - 1) * (t - s) ≤ (c - 1) * (t - s) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hts
  linarith

private lemma excursion_length_le_of_slope {c κ a δ₀ η : ℝ} {x : ℝ≥0} {n : ℕ}
    (hκ : 0 < κ) (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1) (hn1 : 1 ≤ n)
    (hslope : ∀ s t, a ≤ s → s ≤ t → fluidDrift c t - fluidDrift c s ≤ -κ * (t - s))
    (hη : η = κ * δ₀ / 6) (hn_δ : 1 / (n : ℝ) < δ₀ / 2) (hn_η : 1 / (n : ℝ) < η)
    {g : PoissonERGraph}
    (hfl : ∀ t : ℝ≥0, t ≤ x + 2 →
      |(lukasiewiczWalk g ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / (n : ℝ) - fluidDrift c t| < η)
    {I : ℕ} (hIa : a ≤ (I : ℝ) / (n : ℝ)) (hIx : I < ⌊(x : ℝ) * (n : ℝ)⌋₊) :
    firstHitBelow (lukasiewiczWalk g) I (lukasiewiczWalk g I - 1) - I ≤ ⌊δ₀ * (n : ℝ)⌋₊ := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hgood_k : ∀ k : ℕ, (k : ℝ) / (n : ℝ) ≤ (x : ℝ) + 2 →
      |(lukasiewiczWalk g k : ℝ) / (n : ℝ) - fluidDrift c ((k : ℝ) / (n : ℝ))| < η := fun k hk ↦ by
    let t : ℝ≥0 := ⟨(k : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg k) hnR.le⟩
    have hfl_k : ⌊(n : ℝ) * (t : ℝ)⌋₊ = k := by
      change ⌊(n : ℝ) * ((k : ℝ) / (n : ℝ))⌋₊ = k
      rw [mul_div_cancel₀ _ hnR.ne', Nat.floor_natCast]
    have ht_le : t ≤ x + 2 :=
      NNReal.coe_le_coe.mp (by change (k : ℝ) / (n : ℝ) ≤ (x : ℝ) + 2; exact hk)
    have hg := hfl t ht_le; rwa [hfl_k] at hg
  set d : ℕ := ⌊δ₀ * (n : ℝ)⌋₊
  set k : ℕ := I + d with hk_def
  have hI_div_le : (I : ℝ) / (n : ℝ) ≤ (x : ℝ) := by
    rw [div_le_iff₀ hnR]
    exact (Nat.cast_le.mpr hIx.le).trans (Nat.floor_le (mul_nonneg x.coe_nonneg hnR.le))
  have hd_div_le : (d : ℝ) / (n : ℝ) ≤ δ₀ :=
    (div_le_iff₀ hnR).mpr (Nat.floor_le (mul_nonneg hδ₀.le hnR.le))
  have hd_div_gt : δ₀ / 2 < (d : ℝ) / (n : ℝ) := by
    have h1 : δ₀ * (n : ℝ) - 1 < (d : ℝ) := by linarith [Nat.lt_floor_add_one (δ₀ * (n : ℝ))]
    have h2 : δ₀ - 1 / (n : ℝ) < (d : ℝ) / (n : ℝ) := by
      rw [sub_lt_iff_lt_add', ← add_div, lt_div_iff₀ hnR]; linarith
    linarith
  have hk_div : (k : ℝ) / (n : ℝ) = (I : ℝ) / (n : ℝ) + (d : ℝ) / (n : ℝ) := by
    rw [hk_def]; push_cast; rw [add_div]
  have hIk : (I : ℝ) / (n : ℝ) ≤ (k : ℝ) / (n : ℝ) := by
    rw [hk_div]; linarith [div_nonneg (Nat.cast_nonneg d) hnR.le]
  have hI_good := hgood_k I (by linarith)
  have hk_good := hgood_k k (by linarith)
  have hdrift_diff : fluidDrift c ((k : ℝ) / (n : ℝ)) - fluidDrift c ((I : ℝ) / (n : ℝ)) ≤
      -κ * ((d : ℝ) / (n : ℝ)) := by
    have h := hslope ((I : ℝ) / (n : ℝ)) ((k : ℝ) / (n : ℝ)) hIa hIk
    have hsub_eq : (k : ℝ) / (n : ℝ) - (I : ℝ) / (n : ℝ) = (d : ℝ) / (n : ℝ) := by rw [hk_div]; ring
    rwa [hsub_eq] at h
  have hSk_lt : (lukasiewiczWalk g k : ℝ) / (n : ℝ) <
      ((lukasiewiczWalk g I - 1 : ℤ) : ℝ) / (n : ℝ) := by
    push_cast; rw [sub_div]
    have h1 := (abs_lt.mp hk_good).2
    have h2 := (abs_lt.mp hI_good).1
    have h3 : -κ * ((d : ℝ) / (n : ℝ)) < -3 * η := by rw [hη]; nlinarith
    linarith
  have hSk_le : lukasiewiczWalk g (I + d) ≤ lukasiewiczWalk g I - 1 := by
    rw [← hk_def]
    exact (Int.cast_lt (R := ℝ).mp ((div_lt_div_iff_of_pos_right hnR).mp hSk_lt)).le
  have hJ_le_k : firstHitBelow (lukasiewiczWalk g) I (lukasiewiczWalk g I - 1) ≤ I + d := by
    by_contra! hlt
    have hex : ∃ i ≥ I, lukasiewiczWalk g i = lukasiewiczWalk g I - 1 :=
      exists_lukasiewiczWalk_eq g (by omega)
    have := firstHitBelow_lt (neg_one_le_lukasiewiczWalk_sub g) hex (by omega)
      (Nat.le_add_right I d) hlt
    omega
  omega

/-- **Corollary `cor:giant` (subcritical case, general `α n / n → 1`)**: when `0 < c < 1`, the
largest connected component of the core of `G_{Poi}(α n, c / n)` has size `o_ℙ(n)`. -/
theorem cor_giant_subcritical_general {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {α : ℕ → ℝ≥0}
    (hα : Tendsto (fun n ↦ (α n : ℝ) / (n : ℝ)) atTop (𝓝 1)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ poissonErdosRenyi (α n) (sparseEdgeProb c n)
      {g | δ ≤ (maxComponentSize (coreGraph g) : ℝ) / (n : ℝ)}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  rw [← eventually_atTop]
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨x, _, hrem_ev⟩ := tendsto_prob_explorationState_fst_ge_general hc0 hα hδ hε2
  set δ₀ : ℝ := min (δ / 2) 1
  have hδ₀ : 0 < δ₀ := lt_min (half_pos hδ) one_pos
  have hδ₀1 : δ₀ ≤ 1 := min_le_right _ _
  have hδ₀_lt : δ₀ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hκ : 0 < 1 - c := sub_pos.mpr hc1
  set η : ℝ := (1 - c) * δ₀ / 6
  have hη : 0 < η := by positivity
  have hfl_ev : ∀ᶠ n : ℕ in atTop,
      poissonErdosRenyi (α n) (sparseEdgeProb c n)
        {g | ∃ t : ℝ≥0, t ≤ x + 2 ∧
          η ≤ |(lukasiewiczWalk g ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / (n : ℝ) - fluidDrift c t|} <
        ε / 2 :=
    (prop_fluid_limit_general hc0 hα (x + 2) hη).eventually (Iio_mem_nhds hε2)
  have hn_inv : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (n : ℝ) < min (δ₀ / 2) η :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
      (Iio_mem_nhds (lt_min (half_pos hδ₀) hη))
  filter_upwards [eventually_ge_atTop 1, hn_inv, hrem_ev, hfl_ev] with n hn1 hinv hrem hfl
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsub : {g : PoissonERGraph | δ ≤ (maxComponentSize (coreGraph g) : ℝ) / (n : ℝ)} ⊆
      {g | δ ≤ ((explorationState ⌊(x : ℝ) * (n : ℝ)⌋₊ g).1 : ℝ) / (n : ℝ)} ∪
      {g | ∃ t : ℝ≥0, t ≤ x + 2 ∧
        η ≤ |(lukasiewiczWalk g ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / (n : ℝ) - fluidDrift c t|} := by
    intro g hg
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_exists, not_and] at hnot
    have hmax_lt : (maxComponentSize (coreGraph g) : ℝ) / (n : ℝ) < δ := by
      rw [div_lt_iff₀ hnR, maxComponentSize_lt_real_iff (mul_pos hδ hnR)]
      intro C
      rw [← div_lt_iff₀ hnR]
      rcases connectedComponent_excursion_or_disjoint g ⌊(x : ℝ) * (n : ℝ)⌋₊ C with
        ⟨_, hle⟩ | ⟨I, hIx, _, _, hle⟩
      · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) hnR.le).trans_lt hnot.1
      · have hlen := excursion_length_le_of_slope hκ hδ₀ hδ₀1 hn1
          (fun _ _ hs hst ↦ fluidDrift_sub_le_of_lt_one hc0 hs hst) rfl
          (hinv.trans_le (min_le_left _ _)) (hinv.trans_le (min_le_right _ _))
          hnot.2 (div_nonneg (Nat.cast_nonneg I) hnR.le) hIx
        have hC_le : C.supp.ncard ≤ ⌊δ₀ * (n : ℝ)⌋₊ := hle.trans ((Nat.sub_le _ 1).trans hlen)
        have hdiv : (C.supp.ncard : ℝ) / (n : ℝ) ≤ δ₀ :=
          (div_le_iff₀ hnR).mpr ((Nat.cast_le.mpr hC_le).trans (Nat.floor_le (by positivity)))
        exact hdiv.trans_lt hδ₀_lt
    exact (not_le_of_gt hmax_lt) hg
  calc poissonErdosRenyi (α n) (sparseEdgeProb c n)
        {g | δ ≤ (maxComponentSize (coreGraph g) : ℝ) / (n : ℝ)}
      ≤ poissonErdosRenyi (α n) (sparseEdgeProb c n)
          ({g | δ ≤ ((explorationState ⌊(x : ℝ) * (n : ℝ)⌋₊ g).1 : ℝ) / (n : ℝ)} ∪
          {g | ∃ t : ℝ≥0, t ≤ x + 2 ∧
            η ≤ |(lukasiewiczWalk g ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / (n : ℝ) - fluidDrift c t|}) :=
        measure_mono hsub
    _ ≤ _ + _ := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hrem.le hfl.le
    _ = ε := ENNReal.add_halves ε

private lemma tendsto_coe_nat_div_self :
    Tendsto (fun n : ℕ ↦ ((n : ℝ≥0) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  simp [div_self hnR]

/-- **Corollary `cor:giant` (subcritical case for `G_{Poi}(n, c / n)`)**: when `0 < c < 1`, all
connected components of the core of `G_{Poi}(n, c / n)` have size `o_ℙ(n)`. -/
theorem cor_giant_subcritical {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ poissonErdosRenyi (n : ℝ≥0) (sparseEdgeProb c n)
      {g | δ ≤ (maxComponentSize (coreGraph g) : ℝ) / (n : ℝ)}) atTop (𝓝 0) :=
  cor_giant_subcritical_general hc0 hc1 tendsto_coe_nat_div_self hδ

private lemma exists_supercritical_slope {c : ℝ} (hc : 1 < c) :
    ∃ γ κ : ℝ, 0 < γ ∧ 0 < κ ∧
      ∀ s t : ℝ, giantFraction c - γ ≤ s → s ≤ t →
        fluidDrift c t - fluidDrift c s ≤ -κ * (t - s) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  set β := giantFraction c
  set cstar := c * (1 - β)
  have hcstar : cstar < 1 := mul_one_sub_giantFraction_lt_one hc
  set κ := (1 - cstar) / 2 with hκ_def
  have hκ : 0 < κ := half_pos (sub_pos.mpr hcstar)
  have hcont : ContinuousAt (fun y : ℝ ↦ c * Real.exp (-c * y)) β := by fun_prop
  have hval : c * Real.exp (-c * β) < 1 - κ := by
    rw [exp_neg_mul_giantFraction hc, hκ_def]; change cstar < 1 - (1 - cstar) / 2; linarith
  have hev := (hcont.eventually (Iio_mem_nhds hval))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr0, hr⟩ := hev
  refine ⟨r / 2, κ, half_pos hr0, hκ, fun s t hs hst ↦ ?_⟩
  have hdist : dist (β - r / 2) β < r := by
    rw [Real.dist_eq, show β - r / 2 - β = -(r / 2) by ring, abs_neg, abs_of_pos (half_pos hr0)]
    exact half_lt_self hr0
  have hbase : c * Real.exp (-c * (β - r / 2)) < 1 - κ := hr hdist
  have hexp_le : Real.exp (-c * s) ≤ Real.exp (-c * (β - r / 2)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hslope : c * Real.exp (-c * s) - 1 ≤ -κ := by nlinarith
  exact (fluidDrift_sub_le_exp_mul c s t).trans
    (mul_le_mul_of_nonneg_right hslope (sub_nonneg.mpr hst))

private lemma cor_giant_supercritical_joint_general {c : ℝ} (hc : 1 < c) {α : ℕ → ℝ≥0}
    (hα : Tendsto (fun n ↦ (α n : ℝ) / (n : ℝ)) atTop (𝓝 1)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ poissonErdosRenyi (α n) (sparseEdgeProb c n)
      {g | δ ≤ |(maxComponentSize (coreGraph g) : ℝ) / (n : ℝ) - giantFraction c| ∨
        δ ≤ (secondMaxComponentSize (coreGraph g) : ℝ) / (n : ℝ)}) atTop (𝓝 0) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  set β := giantFraction c
  have hβ0 : 0 < β := giantFraction_pos hc
  set ε_cut : ℝ := β / 4
  have hε_cut0 : 0 < ε_cut := by positivity
  have hε_cut_lt : ε_cut < β / 2 := by dsimp only [ε_cut]; linarith
  obtain ⟨γ, κ, hγ0, hκ0, hslope⟩ := exists_supercritical_slope hc
  set δ₁ : ℝ := min (min (δ / 4) (β / 6)) (min γ 1)
  have hδ₁0 : 0 < δ₁ := lt_min (lt_min (by positivity) (by positivity)) (lt_min hγ0 one_pos)
  have hδ₁_δ : δ₁ ≤ δ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₁_β : δ₁ ≤ β / 6 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₁_γ : δ₁ ≤ γ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₁_1 : δ₁ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  set δ_rem : ℝ := min δ (β / 2)
  have hδ_rem0 : 0 < δ_rem := lt_min hδ (half_pos hβ0)
  set η_fl : ℝ := κ * δ₁ / 6
  have hη_fl0 : 0 < η_fl := by positivity
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  rw [← eventually_atTop]
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨x, _, hrem_ev⟩ := tendsto_prob_explorationState_fst_ge_general hc0 hα hδ_rem0 hε2
  let μ := fun n ↦ poissonErdosRenyi (α n) (sparseEdgeProb c n)
  let B₁ := fun n ↦ {g : PoissonERGraph | δ₁ ≤ (giantStartIndex ε_cut n g : ℝ) / (n : ℝ)}
  let B₂ := fun n ↦ {g : PoissonERGraph | δ₁ ≤ |(giantEndIndex ε_cut n g : ℝ) / (n : ℝ) - β|}
  let B₃ := fun n ↦ {g : PoissonERGraph | δ₁ ≤ (coreGiantStartIndex ε_cut n g : ℝ) / (n : ℝ)}
  let B₄ := fun n ↦
    {g : PoissonERGraph | δ₁ ≤ |(coreGiantEndIndex ε_cut n g : ℝ) / (n : ℝ) - β|}
  let B₅ := fun n ↦ {g : PoissonERGraph |
    giantStartIndex ε_cut n g + 1 ≤ ⌊ε_cut * (n : ℝ)⌋₊ ∧
      ⌊ε_cut * (n : ℝ)⌋₊ < giantEndIndex ε_cut n g}ᶜ
  let B₆ := fun n ↦ {g : PoissonERGraph | ∃ t : ℝ≥0, t ≤ x + 2 ∧
    η_fl ≤ |(lukasiewiczWalk g ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / (n : ℝ) - fluidDrift c t|}
  let B₇ := fun n ↦ {g : PoissonERGraph |
    δ_rem ≤ ((explorationState ⌊(x : ℝ) * (n : ℝ)⌋₊ g).1 : ℝ) / (n : ℝ)}
  have hB₁ : Tendsto (fun n ↦ μ n (B₁ n)) atTop (𝓝 0) :=
    tendsto_prob_giantStartIndex_div_general hc hα hε_cut0 hε_cut_lt hδ₁0
  have hB₂ : Tendsto (fun n ↦ μ n (B₂ n)) atTop (𝓝 0) :=
    tendsto_prob_giantEndIndex_div_general hc hα hε_cut0 hε_cut_lt hδ₁0
  have hB₃ : Tendsto (fun n ↦ μ n (B₃ n)) atTop (𝓝 0) :=
    tendsto_prob_coreGiantStartIndex_div_general hc hα hε_cut0 hε_cut_lt hδ₁0
  have hB₄ : Tendsto (fun n ↦ μ n (B₄ n)) atTop (𝓝 0) :=
    tendsto_prob_coreGiantEndIndex_div_general hc hα hε_cut0 hε_cut_lt hδ₁0
  have hB₅ : Tendsto (fun n ↦ μ n (B₅ n)) atTop (𝓝 0) := by
    have h1 := tendsto_prob_giantStartIndex_lt_horizon_lt_giantEndIndex_general hc hα
      hε_cut0 hε_cut_lt
    have hsub := ENNReal.Tendsto.sub tendsto_const_nhds h1 (Or.inl ENNReal.one_ne_top)
    rw [tsub_self] at hsub
    refine hsub.congr fun n ↦ ?_
    have hm : MeasurableSet {g : PoissonERGraph |
        giantStartIndex ε_cut n g + 1 ≤ ⌊ε_cut * (n : ℝ)⌋₊ ∧
          ⌊ε_cut * (n : ℝ)⌋₊ < giantEndIndex ε_cut n g} :=
      (measurableSet_le ((measurable_giantStartIndex ε_cut n).add measurable_const)
        measurable_const).inter
        (measurableSet_lt measurable_const (measurable_giantEndIndex ε_cut n))
    exact (prob_compl_eq_one_sub hm).symm
  have hB₆ : Tendsto (fun n ↦ μ n (B₆ n)) atTop (𝓝 0) :=
    prop_fluid_limit_general hc0 hα (x + 2) hη_fl0
  have hsum_lim : Tendsto (fun n ↦
      μ n (B₁ n) + (μ n (B₂ n) + (μ n (B₃ n) + (μ n (B₄ n) + (μ n (B₅ n) + μ n (B₆ n))))))
      atTop (𝓝 0) := by
    simpa only [add_zero] using hB₁.add (hB₂.add (hB₃.add (hB₄.add (hB₅.add hB₆))))
  have hsum_ev := hsum_lim.eventually (Iio_mem_nhds hε2)
  have hn_inv : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (n : ℝ) < min (δ₁ / 2) η_fl :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
      (Iio_mem_nhds (lt_min (half_pos hδ₁0) hη_fl0))
  filter_upwards [eventually_ge_atTop 1, hn_inv, hsum_ev, hrem_ev] with n hn1 hinv hsum hrem
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsub : {g : PoissonERGraph |
        δ ≤ |(maxComponentSize (coreGraph g) : ℝ) / (n : ℝ) - β| ∨
        δ ≤ (secondMaxComponentSize (coreGraph g) : ℝ) / (n : ℝ)} ⊆
      B₁ n ∪ (B₂ n ∪ (B₃ n ∪ (B₄ n ∪ (B₅ n ∪ (B₆ n ∪ B₇ n))))) := by
    intro g hg
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_le,
      not_exists, not_and, B₁, B₂, B₃, B₄, B₅, B₆, B₇] at hnot
    obtain ⟨hI_lt, hJ_close, hIt_lt, hJt_close, hbr, hfl_g, hrem_g⟩ := hnot
    have ⟨hMI, hMJ⟩ : giantStartIndex ε_cut n g + 1 ≤ ⌊ε_cut * (n : ℝ)⌋₊ ∧
        ⌊ε_cut * (n : ℝ)⌋₊ < giantEndIndex ε_cut n g := by
      by_contra h; exact hbr (not_and.mp h)
    set I := giantStartIndex ε_cut n g
    set J := giantEndIndex ε_cut n g
    set It := coreGiantStartIndex ε_cut n g
    set Jt := coreGiantEndIndex ε_cut n g
    have hI_min : ∀ j < I, lukasiewiczWalk g I < lukasiewiczWalk g j :=
      fun j hj ↦ earliestArgminOn_lt (Nat.zero_le j) hj
    have hIt_ge : I + 1 ≤ It := earliestArgminOn_ge _ _ _
    have hIt_le : It ≤ ⌊ε_cut * (n : ℝ)⌋₊ := earliestArgminOn_le hMI
    have hIt_min : ∀ j, I + 1 ≤ j → j < It → lukasiewiczWalk g It < lukasiewiczWalk g j :=
      fun _ hj1 hj2 ↦ earliestArgminOn_lt hj1 hj2
    obtain ⟨_, hIt_lt_Jt, _, C₀, hC₀_sub, hC₀_ge, hC₀_le⟩ :=
      argmin_excursion_component_card_ge g hI_min hMI hMJ hIt_ge hIt_le hIt_min
    have hJ_eq : firstHitBelow (lukasiewiczWalk g) I (lukasiewiczWalk g I - 1) = J := rfl
    have hJt_eq : firstHitBelow (lukasiewiczWalk g) It (lukasiewiczWalk g It - 1) = Jt := rfl
    rw [hJ_eq] at hC₀_sub hC₀_le
    rw [hJt_eq] at hIt_lt_Jt hC₀_ge
    have hC₀_lo : β - 2 * δ₁ < (C₀.supp.ncard : ℝ) / (n : ℝ) := by
      have h1 : (Jt : ℝ) - (It : ℝ) ≤ (C₀.supp.ncard : ℝ) := by
        have hcast : ((Jt - It : ℕ) : ℝ) = (Jt : ℝ) - (It : ℝ) := Nat.cast_sub hIt_lt_Jt.le
        rw [← hcast]; exact Nat.cast_le.mpr hC₀_ge
      have h2 : (Jt : ℝ) / (n : ℝ) - (It : ℝ) / (n : ℝ) ≤ (C₀.supp.ncard : ℝ) / (n : ℝ) := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right h1 hnR.le
      linarith [(abs_lt.mp hJt_close).1]
    have hC₀_hi : (C₀.supp.ncard : ℝ) / (n : ℝ) < β + δ₁ := by
      have h1 : (C₀.supp.ncard : ℝ) / (n : ℝ) ≤ (J : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (hC₀_le.trans (by omega))) hnR.le
      linarith [(abs_lt.mp hJ_close).2]
    have hother : ∀ C : (coreGraph g).ConnectedComponent, C ≠ C₀ →
        (C.supp.ncard : ℝ) / (n : ℝ) < δ_rem := by
      intro C hne
      rcases connectedComponent_excursion_or_disjoint g ⌊(x : ℝ) * (n : ℝ)⌋₊ C with
        ⟨_, hle⟩ | ⟨I', hI'x, hI'_min, hC_sub', hC_le'⟩
      · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) hnR.le).trans_lt hrem_g
      · set J' := firstHitBelow (lukasiewiczWalk g) I' (lukasiewiczWalk g I' - 1)
        rcases lt_trichotomy I' I with hlt | rfl | hgt
        · have hJ'_le_I : J' ≤ I := by
            by_contra! hI_lt_J'
            have hex : ∃ i ≥ I', lukasiewiczWalk g i = lukasiewiczWalk g I' - 1 :=
              exists_lukasiewiczWalk_eq g (by omega)
            have := firstHitBelow_lt (neg_one_le_lukasiewiczWalk_sub g) hex (by omega) hlt.le
              hI_lt_J'
            have := hI_min I' hlt
            omega
          have hleI : (C.supp.ncard : ℝ) / (n : ℝ) ≤ (I : ℝ) / (n : ℝ) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr (hC_le'.trans (by omega))) hnR.le
          exact hleI.trans_lt (hI_lt.trans_le (le_min (by linarith) (by linarith)))
        · have hdisj : Disjoint C.supp C₀.supp := Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
            rw [ConnectedComponent.mem_supp_iff] at hv₁ hv₂
            exact hne (hv₁.symm.trans hv₂)
          obtain ⟨_, hcard_exc, _⟩ := excursion_visitedCore_sdiff_union_components g hI_min
          have hJ'_eq : J' = J := rfl
          rw [hJ_eq] at hcard_exc
          rw [hJ'_eq] at hC_sub'
          have hunion : C.supp ∪ C₀.supp ⊆
              ((traceVisitedCore J g \ traceVisitedCore I g : Finset (Fin g.1)) : Set (Fin g.1)) :=
            Set.union_subset hC_sub' hC₀_sub
          have hsum_le : C.supp.ncard + C₀.supp.ncard ≤ J - I - 1 := by
            have hnc := Set.ncard_le_ncard hunion (Finset.finite_toSet _)
            rw [Set.ncard_union_eq hdisj C.supp.toFinite C₀.supp.toFinite, Set.ncard_coe_finset]
              at hnc
            exact hnc.trans hcard_exc.le
          have h1 : (C.supp.ncard : ℝ) + ((Jt : ℝ) - (It : ℝ)) ≤ (J : ℝ) := by
            have hcast : ((Jt - It : ℕ) : ℝ) = (Jt : ℝ) - (It : ℝ) := Nat.cast_sub hIt_lt_Jt.le
            have hnat : C.supp.ncard + (Jt - It) ≤ J := by omega
            have hR : ((C.supp.ncard + (Jt - It) : ℕ) : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr hnat
            push_cast at hR; linarith
          have hdiv : (C.supp.ncard : ℝ) / (n : ℝ) ≤
              (J : ℝ) / (n : ℝ) - (Jt : ℝ) / (n : ℝ) + (It : ℝ) / (n : ℝ) := by
            rw [← sub_div, ← add_div]
            exact div_le_div_of_nonneg_right (by linarith) hnR.le
          have h3δ₁ : (C.supp.ncard : ℝ) / (n : ℝ) < 3 * δ₁ := by
            linarith [(abs_lt.mp hJ_close).2, (abs_lt.mp hJt_close).1]
          exact h3δ₁.trans_le (le_min (by linarith) (by linarith))
        · have hJ_le_I' : J ≤ I' := by
            by_contra! hI'_lt_J
            have hex : ∃ i ≥ I, lukasiewiczWalk g i = lukasiewiczWalk g I - 1 :=
              exists_lukasiewiczWalk_eq g (by omega)
            have := firstHitBelow_lt (neg_one_le_lukasiewiczWalk_sub g) hex (by omega) hgt.le
              hI'_lt_J
            have := hI'_min I hgt
            omega
          have hI'_ge : β - γ ≤ (I' : ℝ) / (n : ℝ) := by
            have h1 : (J : ℝ) / (n : ℝ) ≤ (I' : ℝ) / (n : ℝ) :=
              div_le_div_of_nonneg_right (Nat.cast_le.mpr hJ_le_I') hnR.le
            linarith [(abs_lt.mp hJ_close).1]
          have hlen := excursion_length_le_of_slope hκ0 hδ₁0 hδ₁_1 hn1 hslope rfl
            (hinv.trans_le (min_le_left _ _)) (hinv.trans_le (min_le_right _ _))
            hfl_g hI'_ge hI'x
          have hC_le : C.supp.ncard ≤ ⌊δ₁ * (n : ℝ)⌋₊ :=
            hC_le'.trans ((Nat.sub_le _ 1).trans hlen)
          have hdiv : (C.supp.ncard : ℝ) / (n : ℝ) ≤ δ₁ :=
            (div_le_iff₀ hnR).mpr ((Nat.cast_le.mpr hC_le).trans (Nat.floor_le (by positivity)))
          exact hdiv.trans_lt (lt_min (by linarith) (by linarith))
    have hmax_eq : maxComponentSize (coreGraph g) = C₀.supp.ncard := by
      refine le_antisymm (maxComponentSize_le_iff.mpr fun C ↦ ?_) (le_maxComponentSize C₀)
      by_cases hEq : C = C₀
      · rw [hEq]
      · have h1 := hother C hEq
        have hlt : (C.supp.ncard : ℝ) / (n : ℝ) < (C₀.supp.ncard : ℝ) / (n : ℝ) :=
          lt_trans h1 (lt_of_le_of_lt (min_le_right δ (β / 2)) (by linarith))
        exact (Nat.cast_lt (α := ℝ).mp ((div_lt_div_iff_of_pos_right hnR).mp hlt)).le
    have hmax_close : |(maxComponentSize (coreGraph g) : ℝ) / (n : ℝ) - β| < δ := by
      rw [hmax_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    have hsec_lt : (secondMaxComponentSize (coreGraph g) : ℝ) / (n : ℝ) < δ := by
      rw [div_lt_iff₀ hnR, secondMaxComponentSize_lt_real_iff (mul_pos hδ hnR)]
      intro C₁ C₂ hne
      rw [← div_lt_iff₀ hnR]
      by_cases h1 : C₁ = C₀
      · have h2 : C₂ ≠ C₀ := fun h ↦ hne (h1.trans h.symm)
        have hle : ((min C₁.supp.ncard C₂.supp.ncard : ℕ) : ℝ) / (n : ℝ) ≤
            (C₂.supp.ncard : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) hnR.le
        exact hle.trans_lt ((hother C₂ h2).trans_le (min_le_left _ _))
      · have hle : ((min C₁.supp.ncard C₂.supp.ncard : ℕ) : ℝ) / (n : ℝ) ≤
            (C₁.supp.ncard : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) hnR.le
        exact hle.trans_lt ((hother C₁ h1).trans_le (min_le_left _ _))
    rcases hg with hbad1 | hbad2
    · exact not_le_of_gt hmax_close hbad1
    · exact not_le_of_gt hsec_lt hbad2
  have hunion_le : μ n (B₁ n ∪ (B₂ n ∪ (B₃ n ∪ (B₄ n ∪ (B₅ n ∪ (B₆ n ∪ B₇ n)))))) ≤
      (μ n (B₁ n) + (μ n (B₂ n) + (μ n (B₃ n) + (μ n (B₄ n) + (μ n (B₅ n) + μ n (B₆ n)))))) +
        μ n (B₇ n) := by
    have h1 := measure_union_le (μ := μ n) (B₁ n) (B₂ n ∪ (B₃ n ∪ (B₄ n ∪ (B₅ n ∪ (B₆ n ∪ B₇ n)))))
    have h2 := measure_union_le (μ := μ n) (B₂ n) (B₃ n ∪ (B₄ n ∪ (B₅ n ∪ (B₆ n ∪ B₇ n))))
    have h3 := measure_union_le (μ := μ n) (B₃ n) (B₄ n ∪ (B₅ n ∪ (B₆ n ∪ B₇ n)))
    have h4 := measure_union_le (μ := μ n) (B₄ n) (B₅ n ∪ (B₆ n ∪ B₇ n))
    have h5 := measure_union_le (μ := μ n) (B₅ n) (B₆ n ∪ B₇ n)
    have h6 := measure_union_le (μ := μ n) (B₆ n) (B₇ n)
    calc μ n (B₁ n ∪ (B₂ n ∪ (B₃ n ∪ (B₄ n ∪ (B₅ n ∪ (B₆ n ∪ B₇ n))))))
        ≤ μ n (B₁ n) + (μ n (B₂ n) + (μ n (B₃ n) + (μ n (B₄ n) +
            (μ n (B₅ n) + (μ n (B₆ n) + μ n (B₇ n)))))) :=
          h1.trans (add_le_add_right (h2.trans (add_le_add_right (h3.trans (add_le_add_right
            (h4.trans (add_le_add_right (h5.trans (add_le_add_right h6 _)) _)) _)) _)) _)
      _ = _ := by ring
  calc μ n {g | δ ≤ |(maxComponentSize (coreGraph g) : ℝ) / (n : ℝ) - β| ∨
          δ ≤ (secondMaxComponentSize (coreGraph g) : ℝ) / (n : ℝ)}
      ≤ μ n (B₁ n ∪ (B₂ n ∪ (B₃ n ∪ (B₄ n ∪ (B₅ n ∪ (B₆ n ∪ B₇ n)))))) := measure_mono hsub
    _ ≤ (μ n (B₁ n) + (μ n (B₂ n) + (μ n (B₃ n) + (μ n (B₄ n) +
          (μ n (B₅ n) + μ n (B₆ n)))))) + μ n (B₇ n) := hunion_le
    _ ≤ ε / 2 + ε / 2 := add_le_add hsum.le hrem.le
    _ = ε := ENNReal.add_halves ε

/-- **Corollary `cor:giant` (supercritical largest component, general `α n / n → 1`)**: when
`1 < c`, the largest core component size divided by `n` converges in probability to `β(c)`. -/
theorem cor_giant_supercritical_max_general {c : ℝ} (hc : 1 < c) {α : ℕ → ℝ≥0}
    (hα : Tendsto (fun n ↦ (α n : ℝ) / (n : ℝ)) atTop (𝓝 1)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ poissonErdosRenyi (α n) (sparseEdgeProb c n)
      {g | δ ≤ |(maxComponentSize (coreGraph g) : ℝ) / (n : ℝ) - giantFraction c|})
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (cor_giant_supercritical_joint_general hc hα hδ) (fun _ ↦ bot_le) fun _ ↦
    measure_mono fun _ hg ↦ Or.inl hg

/-- **Corollary `cor:giant` (supercritical largest component for `G_{Poi}(n, c / n)`)**. -/
theorem cor_giant_supercritical_max {c : ℝ} (hc : 1 < c) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ poissonErdosRenyi (n : ℝ≥0) (sparseEdgeProb c n)
      {g | δ ≤ |(maxComponentSize (coreGraph g) : ℝ) / (n : ℝ) - giantFraction c|})
      atTop (𝓝 0) :=
  cor_giant_supercritical_max_general hc tendsto_coe_nat_div_self hδ

/-- **Corollary `cor:giant` (supercritical second-largest component, general `α n / n → 1`)**: when
`1 < c`, the second-largest core component size is `o_ℙ(n)`. -/
theorem cor_giant_supercritical_second_general {c : ℝ} (hc : 1 < c) {α : ℕ → ℝ≥0}
    (hα : Tendsto (fun n ↦ (α n : ℝ) / (n : ℝ)) atTop (𝓝 1)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ poissonErdosRenyi (α n) (sparseEdgeProb c n)
      {g | δ ≤ (secondMaxComponentSize (coreGraph g) : ℝ) / (n : ℝ)}) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (cor_giant_supercritical_joint_general hc hα hδ) (fun _ ↦ bot_le) fun _ ↦
    measure_mono fun _ hg ↦ Or.inr hg

/-- **Corollary `cor:giant` (supercritical second-largest component for `G_{Poi}(n, c / n)`)**. -/
theorem cor_giant_supercritical_second {c : ℝ} (hc : 1 < c) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ poissonErdosRenyi (n : ℝ≥0) (sparseEdgeProb c n)
      {g | δ ≤ (secondMaxComponentSize (coreGraph g) : ℝ) / (n : ℝ)}) atTop (𝓝 0) :=
  cor_giant_supercritical_second_general hc tendsto_coe_nat_div_self hδ

/-- Deterministic uniqueness of the giant component whenever the largest component lies within `δ₁`
of `β` and the second-largest is below `δ₁`, for `δ₁ ≤ δ` and `δ₁ < β - δ`. -/
theorem exists_unique_giant_of_max_and_second {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} (hn1 : 1 ≤ n) {β δ δ₁ : ℝ} (hδ₁_le : δ₁ ≤ δ) (hδ₁_gap : δ₁ < β - δ)
    (hmax : |(maxComponentSize G : ℝ) / (n : ℝ) - β| < δ₁)
    (hsec : (secondMaxComponentSize G : ℝ) / (n : ℝ) < δ₁) :
    ∃! C : G.ConnectedComponent,
      |(C.supp.ncard : ℝ) / (n : ℝ) - β| < δ ∧
        ∀ C' : G.ConnectedComponent, C' ≠ C → (C'.supp.ncard : ℝ) / (n : ℝ) < δ := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hmax_gt_δ : δ < (maxComponentSize G : ℝ) / (n : ℝ) := by linarith [(abs_lt.mp hmax).1]
  have hsec_lt_max : secondMaxComponentSize G < maxComponentSize G :=
    Nat.cast_lt (α := ℝ).mp ((div_lt_div_iff_of_pos_right hnR).mp (by linarith))
  obtain ⟨C₀, ⟨hC₀_eq, hC₀_other⟩, _⟩ :=
    exists_unique_component_of_secondMaxComponentSize_lt hsec_lt_max
  refine ⟨C₀, ⟨by rw [hC₀_eq]; exact hmax.trans_le hδ₁_le, fun C' hne ↦
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hC₀_other C' hne)) hnR.le).trans_lt
      (hsec.trans_le hδ₁_le)⟩, fun C₁ ⟨_, hC₁_other⟩ ↦ ?_⟩
  by_contra hne
  have hlt := hC₁_other C₀ (Ne.symm hne)
  rw [hC₀_eq] at hlt
  linarith

/-- Union-bound helper converting two vanishing failure probabilities into a `𝓝 1` probability
limit for a family of events over possibly `n`-dependent measurable spaces. -/
theorem tendsto_prob_unique_of_max_and_second {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {E : ∀ n, Set (Ω n)} (hE_meas : ∀ n, MeasurableSet (E n))
    {A B : ∀ n, Set (Ω n)}
    (hA : Tendsto (fun n ↦ μ n (A n)) atTop (𝓝 0))
    (hB : Tendsto (fun n ↦ μ n (B n)) atTop (𝓝 0))
    (hsub : ∀ᶠ n : ℕ in atTop, (E n)ᶜ ⊆ A n ∪ B n) :
    Tendsto (fun n ↦ μ n (E n)) atTop (𝓝 1) := by
  have hcompl : Tendsto (fun n ↦ μ n (E n)ᶜ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using hA.add hB) (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hsub] with n hn
    exact (measure_mono hn).trans (measure_union_le _ _)
  have h1 := ENNReal.Tendsto.sub tendsto_const_nhds hcompl (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at h1
  refine h1.congr fun n ↦ ?_
  rw [prob_compl_eq_one_sub (hE_meas n), ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

/-- **Corollary `cor:giant` (supercritical unique giant component for `G_{Poi}(n, c / n)`)**: when
`1 < c` and `0 < δ < β(c)`, with probability tending to `1` the core of `G_{Poi}(n, c / n)` has a
unique component of size within `δ n` of `β(c) n` while all other components have size `< δ n`.
(The sharp condition `δ < β(c)` prevents small components from trivially satisfying both bounds.)
-/
theorem cor_giant_supercritical_unique {c : ℝ} (hc : 1 < c) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < giantFraction c) :
    Tendsto (fun n : ℕ ↦ poissonErdosRenyi (n : ℝ≥0) (sparseEdgeProb c n)
      {g | ∃! C : (coreGraph g).ConnectedComponent,
        |(C.supp.ncard : ℝ) / (n : ℝ) - giantFraction c| < δ ∧
          ∀ C' : (coreGraph g).ConnectedComponent, C' ≠ C → (C'.supp.ncard : ℝ) / (n : ℝ) < δ})
      atTop (𝓝 1) := by
  set δ₁ : ℝ := min δ ((giantFraction c - δ) / 2)
  have hδ₁0 : 0 < δ₁ := lt_min hδ0 (by linarith)
  have hmeas : ∀ n : ℕ, MeasurableSet
      {g : PoissonERGraph | ∃! C : (coreGraph g).ConnectedComponent,
        |(C.supp.ncard : ℝ) / (n : ℝ) - giantFraction c| < δ ∧
          ∀ C' : (coreGraph g).ConnectedComponent, C' ≠ C → (C'.supp.ncard : ℝ) / (n : ℝ) < δ} :=
    fun n ↦ (measurable_sigma_of_fiber
      (fun g : PoissonERGraph ↦ ∃! C : (coreGraph g).ConnectedComponent,
        |(C.supp.ncard : ℝ) / (n : ℝ) - giantFraction c| < δ ∧
          ∀ C' : (coreGraph g).ConnectedComponent, C' ≠ C → (C'.supp.ncard : ℝ) / (n : ℝ) < δ)
      fun N ↦ (measurable_of_finite_simpleGraph (fun G : SimpleGraph (Fin N) ↦
        ∃! C : G.ConnectedComponent,
          |(C.supp.ncard : ℝ) / (n : ℝ) - giantFraction c| < δ ∧
            ∀ C' : G.ConnectedComponent, C' ≠ C → (C'.supp.ncard : ℝ) / (n : ℝ) < δ)).comp
        (SimpleGraph.measurable_comap (Sum.inr : Fin N → ℕ ⊕ Fin N))).setOf
  refine tendsto_prob_unique_of_max_and_second
    (fun n ↦ poissonErdosRenyi (n : ℝ≥0) (sparseEdgeProb c n)) hmeas
    (cor_giant_supercritical_max hc hδ₁0) (cor_giant_supercritical_second hc hδ₁0) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1 g hg
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
  exact hg (exists_unique_giant_of_max_and_second hn1 (min_le_left _ _)
    ((min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hδ))) hnot.1 hnot.2)

end Papers.arxiv_2211_01828
