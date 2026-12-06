module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Das, Tanmoy Paul, "On
   property-$\bm{(R_1)}$ and relative Chebyshev centers in Banach spaces-II", arXiv:2207.09623,
   https://arxiv.org/abs/2207.09623, DOI: https://doi.org/10.2989/16073606.2023.2229557.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09623.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.DoubleDual

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# $\ell_1$-Direct Sums and Bidual Descent for Property-$(R_1)$

This module formalizes Proposition 2.13 and Theorems 2.14--2.16 of Syamantak Das and
Tanmoy Paul, *On property-$(R_1)$ and relative Chebyshev centers in Banach spaces-II*
(`arXiv:2207.09623v1`), under standard Lean axioms:

* Proposition 2.13 (`\label{P3}`): additivity of Chebyshev radii, relative Chebyshev radii,
  relative Chebyshev centers, and distances from the origin to relative Chebyshev centers on
  two-summand $\ell_1$-direct sums `WithLp 1 (X × X)` (`chebyshevRadius_withLpOne_prod`,
  `relChebyshevRadius_withLpOne_prod`, `relChebyshevCenter_withLpOne_prod`,
  `infDist_zero_relChebyshevCenter_withLpOne_prod`).
* Theorem 2.14 (`\label{T8}`): characterization of property-$(R_1)$ on finite $\ell_1$-sums
  `PiLp 1 (fun _ : Fin n ↦ X)` for finite box families (`hasPropertyR1_piLpOne_iff`).
* Theorem 2.15 (`\label{T7}`): characterization of property-$(R_1)$ on countable $\ell_1$-sums
  `lp (fun _ : ℕ ↦ X) 1` for finite-prefix box families (`hasPropertyR1_lpOne_iff`).
* Theorem 2.16: descent of property-$(R_1)$ from `(X**, Y^{\perp\perp}, \mathcal{F}(X**))` to
  `(X, Y, \mathcal{F}(X))` (`hasPropertyR1_of_doubleAnnihilator`).

## Source correspondence

* Proposition 2.13 (`\label{P3}`, `main.tex:358-366`) — `withLpOneProdSubspace`,
  `chebyshevRadius_withLpOne_prod`, `relChebyshevRadius_withLpOne_prod`,
  `relChebyshevCenter_withLpOne_prod`, `infDist_zero_relChebyshevCenter_withLpOne_prod`.
* Theorem 2.14 (`\label{T8}`, `main.tex:370-372`) — `piLpOneSubspace`, `finiteBoxSets`,
  `hasPropertyR1_piLpOne_iff`.
* Theorem 2.15 (`\label{T7}`, `main.tex:377-379`) — `lpOneSubspace`, `prefixBoxSets`,
  `hasPropertyR1_lpOne_iff`.
* Theorem 2.16 (`main.tex:394-396`) — `doubleAnnihilator`,
  `hasPropertyR1_of_doubleAnnihilator`.

## Formalization notes

None.
-/

public section

open Metric Set Bornology Filter Topology ENNReal
open scoped BigOperators

namespace Papers.arxiv_2207_09623

section Helpers

private lemma finiteSets_subset_closedBoundedSets (X : Type*) [NormedAddCommGroup X] :
    finiteSets X ⊆ closedBoundedSets X :=
  fun _ hF ↦ ⟨hF.1, hF.2.isClosed, hF.2.isBounded⟩

private lemma chebyshevRadius_image_eq_of_isometry {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (f : X → Y) (hf : ∀ x₁ x₂, ‖f x₁ - f x₂‖ = ‖x₁ - x₂‖) (x : X) (B : Set X) :
    chebyshevRadius (f x) (f '' B) = chebyshevRadius x B := by
  simp only [chebyshevRadius_def, image_image]
  congr 1; ext r; simp only [mem_image]
  exact ⟨fun ⟨b, hb, h⟩ ↦ ⟨b, hb, h ▸ (hf x b).symm⟩, fun ⟨b, hb, h⟩ ↦ ⟨b, hb, h ▸ hf x b⟩⟩

private lemma relChebyshevRadius_singleton_zero {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (Y : Submodule ℝ X) :
    relChebyshevRadius (Y : Set X) {(0 : X)} = 0 := by
  refine le_antisymm ?_
    (relChebyshevRadius_nonneg ⟨0, Y.zero_mem⟩ (singleton_nonempty 0) isBounded_singleton)
  have h0 : chebyshevRadius (0 : X) {(0 : X)} = 0 := by simp
  rw [← h0]
  exact relChebyshevRadius_le_chebyshevRadius (singleton_nonempty 0) isBounded_singleton Y.zero_mem

private lemma relChebyshevCenter_singleton_zero {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (Y : Submodule ℝ X) :
    relChebyshevCenter (Y : Set X) {(0 : X)} = {(0 : X)} := by
  ext y
  simp only [relChebyshevCenter_def, mem_ofPred_eq, chebyshevRadius_singleton, sub_zero,
    relChebyshevRadius_singleton_zero, norm_eq_zero, mem_singleton_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Y.zero_mem, h⟩⟩

end Helpers

section WithLpOneProdSubspace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The subspace `Y₁ ⊕₁ Y₂` of `WithLp 1 (X × X)` consisting of pairs `(y₁, y₂)` with
`y₁ ∈ Y₁` and `y₂ ∈ Y₂`. -/
def withLpOneProdSubspace (Y₁ Y₂ : Submodule ℝ X) : Submodule ℝ (WithLp 1 (X × X)) where
  carrier := {z | z.fst ∈ Y₁ ∧ z.snd ∈ Y₂}
  zero_mem' := ⟨Y₁.zero_mem, Y₂.zero_mem⟩
  add_mem' hx hy := ⟨Y₁.add_mem hx.1 hy.1, Y₂.add_mem hx.2 hy.2⟩
  smul_mem' c _ hx := ⟨Y₁.smul_mem c hx.1, Y₂.smul_mem c hx.2⟩

/-- Membership characterization for `withLpOneProdSubspace Y₁ Y₂`. -/
@[simp]
theorem mem_withLpOneProdSubspace_iff {Y₁ Y₂ : Submodule ℝ X} {z : WithLp 1 (X × X)} :
    z ∈ withLpOneProdSubspace Y₁ Y₂ ↔ z.fst ∈ Y₁ ∧ z.snd ∈ Y₂ :=
  Iff.rfl

/-- Definitional unfolding of `withLpOneProdSubspace`. -/
theorem withLpOneProdSubspace_def (Y₁ Y₂ : Submodule ℝ X) :
    (withLpOneProdSubspace Y₁ Y₂ : Set (WithLp 1 (X × X))) =
      {z | z.fst ∈ Y₁ ∧ z.snd ∈ Y₂} := by
  ext z; exact mem_withLpOneProdSubspace_iff

end WithLpOneProdSubspace

section WithLpOneProdNorm

variable {X : Type*} [NormedAddCommGroup X]

private lemma withLpOne_prod_norm (z : WithLp 1 (X × X)) :
    ‖z‖ = ‖z.fst‖ + ‖z.snd‖ := by
  simpa using WithLp.prod_norm_eq_add (p := 1) zero_lt_one z

private lemma isBounded_withLpOne_prod {F₁ F₂ : Set X}
    (hF₁b : IsBounded F₁) (hF₂b : IsBounded F₂) :
    IsBounded (WithLp.toLp 1 '' (F₁ ×ˢ F₂)) := by
  obtain ⟨C₁, hC₁⟩ := hF₁b.subset_closedBall 0
  obtain ⟨C₂, hC₂⟩ := hF₂b.subset_closedBall 0
  refine isBounded_iff_forall_norm_le.mpr ⟨max 0 C₁ + max 0 C₂, ?_⟩
  rintro _ ⟨⟨b₁, b₂⟩, ⟨hb₁, hb₂⟩, rfl⟩
  rw [withLpOne_prod_norm]
  exact add_le_add ((mem_closedBall_zero_iff.mp (hC₁ hb₁)).trans (le_max_right _ _))
    ((mem_closedBall_zero_iff.mp (hC₂ hb₂)).trans (le_max_right _ _))

private lemma chebyshevRadius_withLpOne_prod_apply (z : WithLp 1 (X × X))
    {F₁ F₂ : Set X} (hF₁ : F₁ ∈ closedBoundedSets X) (hF₂ : F₂ ∈ closedBoundedSets X) :
    chebyshevRadius z (WithLp.toLp 1 '' (F₁ ×ˢ F₂)) =
      chebyshevRadius z.fst F₁ + chebyshevRadius z.snd F₂ := by
  have ⟨hF₁ne, _, hF₁b⟩ := hF₁
  have ⟨hF₂ne, _, hF₂b⟩ := hF₂
  have hprod_ne : (WithLp.toLp 1 '' (F₁ ×ˢ F₂)).Nonempty := (hF₁ne.prod hF₂ne).image _
  have hprod_b : IsBounded (WithLp.toLp 1 '' (F₁ ×ˢ F₂)) := isBounded_withLpOne_prod hF₁b hF₂b
  refine le_antisymm ?_ ?_
  · refine (chebyshevRadius_le_iff hprod_ne hprod_b).mpr ?_
    rintro _ ⟨⟨b₁, b₂⟩, ⟨hb₁, hb₂⟩, rfl⟩
    rw [withLpOne_prod_norm]
    exact add_le_add (norm_sub_le_chebyshevRadius hF₁b hb₁) (norm_sub_le_chebyshevRadius hF₂b hb₂)
  · have hle : chebyshevRadius z.fst F₁ + chebyshevRadius z.snd F₂ -
        chebyshevRadius z (WithLp.toLp 1 '' (F₁ ×ˢ F₂)) ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      obtain ⟨_, ⟨b₁, hb₁, rfl⟩, h₁⟩ := exists_lt_of_lt_csSup (hF₁ne.image _)
        (by rw [← chebyshevRadius_def]; exact sub_lt_self (chebyshevRadius z.fst F₁) (half_pos hε))
      obtain ⟨_, ⟨b₂, hb₂, rfl⟩, h₂⟩ := exists_lt_of_lt_csSup (hF₂ne.image _)
        (by rw [← chebyshevRadius_def]; exact sub_lt_self (chebyshevRadius z.snd F₂) (half_pos hε))
      dsimp only at h₁ h₂
      have hbound := norm_sub_le_chebyshevRadius (x := z) hprod_b
        ⟨(b₁, b₂), ⟨hb₁, hb₂⟩, rfl⟩
      rw [withLpOne_prod_norm, WithLp.sub_fst, WithLp.sub_snd,
        WithLp.toLp_fst, WithLp.toLp_snd] at hbound
      change ‖z.fst - b₁‖ + ‖z.snd - b₂‖ ≤ _ at hbound
      linarith
    linarith

/-- Proposition 2.13(a) (`\label{P3}`, `main.tex:361`): the Chebyshev radius of `F₁ × F₂` in
`WithLp 1 (X × X)` from `(y₁, y₂)` is `r(y₁, F₁) + r(y₂, F₂)`. -/
theorem chebyshevRadius_withLpOne_prod (y₁ y₂ : X) {F₁ F₂ : Set X}
    (hF₁ : F₁ ∈ closedBoundedSets X) (hF₂ : F₂ ∈ closedBoundedSets X) :
    chebyshevRadius (WithLp.toLp 1 (y₁, y₂)) (WithLp.toLp 1 '' (F₁ ×ˢ F₂)) =
      chebyshevRadius y₁ F₁ + chebyshevRadius y₂ F₂ :=
  chebyshevRadius_withLpOne_prod_apply (WithLp.toLp 1 (y₁, y₂)) hF₁ hF₂

end WithLpOneProdNorm

section WithLpOneProdResults

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Proposition 2.13(b) (`\label{P3}`, `main.tex:362`): the relative Chebyshev radius of
`F₁ × F₂` with respect to `Y₁ ⊕₁ Y₂` is `rad_{Y₁}(F₁) + rad_{Y₂}(F₂)`. -/
theorem relChebyshevRadius_withLpOne_prod (Y₁ Y₂ : Submodule ℝ X) {F₁ F₂ : Set X}
    (hF₁ : F₁ ∈ closedBoundedSets X) (hF₂ : F₂ ∈ closedBoundedSets X) :
    relChebyshevRadius (withLpOneProdSubspace Y₁ Y₂ : Set (WithLp 1 (X × X)))
        (WithLp.toLp 1 '' (F₁ ×ˢ F₂)) =
      relChebyshevRadius (Y₁ : Set X) F₁ + relChebyshevRadius (Y₂ : Set X) F₂ := by
  have ⟨hF₁ne, _, hF₁b⟩ := hF₁
  have ⟨hF₂ne, _, hF₂b⟩ := hF₂
  have hprod_ne : (WithLp.toLp 1 '' (F₁ ×ˢ F₂)).Nonempty := (hF₁ne.prod hF₂ne).image _
  have hprod_b : IsBounded (WithLp.toLp 1 '' (F₁ ×ˢ F₂)) := isBounded_withLpOne_prod hF₁b hF₂b
  have hY₁ne : (Y₁ : Set X).Nonempty := ⟨0, Y₁.zero_mem⟩
  have hY₂ne : (Y₂ : Set X).Nonempty := ⟨0, Y₂.zero_mem⟩
  refine le_antisymm ?_ ?_
  · have hle : relChebyshevRadius (withLpOneProdSubspace Y₁ Y₂ : Set (WithLp 1 (X × X)))
          (WithLp.toLp 1 '' (F₁ ×ˢ F₂)) -
        (relChebyshevRadius (Y₁ : Set X) F₁ + relChebyshevRadius (Y₂ : Set X) F₂) ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      obtain ⟨_, ⟨y₁, hy₁, rfl⟩, h₁⟩ := exists_lt_of_csInf_lt
        (hY₁ne.image fun y ↦ chebyshevRadius y F₁)
        (by rw [← relChebyshevRadius_def]; exact lt_add_of_pos_right _ (half_pos hε))
      obtain ⟨_, ⟨y₂, hy₂, rfl⟩, h₂⟩ := exists_lt_of_csInf_lt
        (hY₂ne.image fun y ↦ chebyshevRadius y F₂)
        (by rw [← relChebyshevRadius_def]; exact lt_add_of_pos_right _ (half_pos hε))
      dsimp only at h₁ h₂
      have hy_mem :
          WithLp.toLp 1 (y₁, y₂) ∈ (withLpOneProdSubspace Y₁ Y₂ : Set (WithLp 1 (X × X))) :=
        ⟨hy₁, hy₂⟩
      have hrad_le := relChebyshevRadius_le_chebyshevRadius hprod_ne hprod_b hy_mem
      rw [chebyshevRadius_withLpOne_prod y₁ y₂ hF₁ hF₂] at hrad_le
      linarith
    linarith
  · refine (le_relChebyshevRadius_iff
      ⟨0, (withLpOneProdSubspace Y₁ Y₂).zero_mem⟩ hprod_ne hprod_b).mpr fun z hz ↦ ?_
    rw [chebyshevRadius_withLpOne_prod_apply z hF₁ hF₂]
    exact add_le_add (relChebyshevRadius_le_chebyshevRadius hF₁ne hF₁b hz.1)
      (relChebyshevRadius_le_chebyshevRadius hF₂ne hF₂b hz.2)

/-- Proposition 2.13(c) (`\label{P3}`, `main.tex:363`): the relative Chebyshev center set of
`F₁ × F₂` in `Y₁ ⊕₁ Y₂` is `Cent_{Y₁}(F₁) × Cent_{Y₂}(F₂)`. -/
theorem relChebyshevCenter_withLpOne_prod (Y₁ Y₂ : Submodule ℝ X) {F₁ F₂ : Set X}
    (hF₁ : F₁ ∈ closedBoundedSets X) (hF₂ : F₂ ∈ closedBoundedSets X) :
    relChebyshevCenter (withLpOneProdSubspace Y₁ Y₂ : Set (WithLp 1 (X × X)))
        (WithLp.toLp 1 '' (F₁ ×ˢ F₂)) =
      WithLp.toLp 1 ''
        (relChebyshevCenter (Y₁ : Set X) F₁ ×ˢ relChebyshevCenter (Y₂ : Set X) F₂) := by
  have ⟨hF₁ne, _, hF₁b⟩ := hF₁
  have ⟨hF₂ne, _, hF₂b⟩ := hF₂
  ext z
  simp only [relChebyshevCenter_def, mem_ofPred_eq, SetLike.mem_coe,
    mem_withLpOneProdSubspace_iff, chebyshevRadius_withLpOne_prod_apply z hF₁ hF₂,
    relChebyshevRadius_withLpOne_prod Y₁ Y₂ hF₁ hF₂, mem_image, mem_prod]
  constructor
  · rintro ⟨⟨hz₁, hz₂⟩, hsum⟩
    have h₁ := relChebyshevRadius_le_chebyshevRadius hF₁ne hF₁b hz₁
    have h₂ := relChebyshevRadius_le_chebyshevRadius hF₂ne hF₂b hz₂
    have hc₁ : chebyshevRadius z.fst F₁ = relChebyshevRadius (Y₁ : Set X) F₁ := by linarith
    have hc₂ : chebyshevRadius z.snd F₂ = relChebyshevRadius (Y₂ : Set X) F₂ := by linarith
    exact ⟨(z.fst, z.snd), ⟨⟨hz₁, hc₁⟩, ⟨hz₂, hc₂⟩⟩, rfl⟩
  · rintro ⟨⟨c₁, c₂⟩, ⟨⟨hc₁Y, hc₁r⟩, ⟨hc₂Y, hc₂r⟩⟩, rfl⟩
    exact ⟨⟨hc₁Y, hc₂Y⟩, by simp [hc₁r, hc₂r]⟩

/-- Proposition 2.13(d) (`\label{P3}`, `main.tex:364`): when `Cent_{Y₁}(F₁)` and
`Cent_{Y₂}(F₂)` are nonempty,
`d(0, Cent_{Y₁ ⊕₁ Y₂}(F₁ × F₂)) = d(0, Cent_{Y₁}(F₁)) + d(0, Cent_{Y₂}(F₂))`. -/
theorem infDist_zero_relChebyshevCenter_withLpOne_prod (Y₁ Y₂ : Submodule ℝ X) {F₁ F₂ : Set X}
    (hF₁ : F₁ ∈ closedBoundedSets X) (hF₂ : F₂ ∈ closedBoundedSets X)
    (hC₁ : (relChebyshevCenter (Y₁ : Set X) F₁).Nonempty)
    (hC₂ : (relChebyshevCenter (Y₂ : Set X) F₂).Nonempty) :
    Metric.infDist (0 : WithLp 1 (X × X))
        (relChebyshevCenter (withLpOneProdSubspace Y₁ Y₂ : Set (WithLp 1 (X × X)))
          (WithLp.toLp 1 '' (F₁ ×ˢ F₂))) =
      Metric.infDist (0 : X) (relChebyshevCenter (Y₁ : Set X) F₁) +
        Metric.infDist (0 : X) (relChebyshevCenter (Y₂ : Set X) F₂) := by
  rw [relChebyshevCenter_withLpOne_prod Y₁ Y₂ hF₁ hF₂]
  let C₁ := relChebyshevCenter (Y₁ : Set X) F₁
  let C₂ := relChebyshevCenter (Y₂ : Set X) F₂
  have : Nonempty (WithLp.toLp 1 '' (C₁ ×ˢ C₂)) := ((hC₁.prod hC₂).image _).to_subtype
  refine le_antisymm ?_ ?_
  · have hle : Metric.infDist (0 : WithLp 1 (X × X)) (WithLp.toLp 1 '' (C₁ ×ˢ C₂)) -
        (Metric.infDist (0 : X) C₁ + Metric.infDist (0 : X) C₂) ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      obtain ⟨c₁, hc₁, h₁⟩ := (Metric.infDist_lt_iff hC₁).mp (lt_add_of_pos_right _ (half_pos hε))
      obtain ⟨c₂, hc₂, h₂⟩ := (Metric.infDist_lt_iff hC₂).mp (lt_add_of_pos_right _ (half_pos hε))
      have hmem : WithLp.toLp 1 (c₁, c₂) ∈ WithLp.toLp 1 '' (C₁ ×ˢ C₂) :=
        ⟨(c₁, c₂), ⟨hc₁, hc₂⟩, rfl⟩
      have hdist := Metric.infDist_le_dist_of_mem (x := (0 : WithLp 1 (X × X))) hmem
      rw [dist_zero_left, withLpOne_prod_norm, WithLp.toLp_fst, WithLp.toLp_snd] at hdist
      rw [dist_zero_left] at h₁ h₂
      linarith
    linarith
  · rw [Metric.infDist_eq_iInf (x := (0 : WithLp 1 (X × X)))]
    refine le_ciInf ?_
    rintro ⟨_, ⟨c₁, c₂⟩, ⟨hc₁, hc₂⟩, rfl⟩
    rw [dist_zero_left, withLpOne_prod_norm, WithLp.toLp_fst, WithLp.toLp_snd]
    have h₁ := Metric.infDist_le_dist_of_mem (x := (0 : X)) hc₁
    have h₂ := Metric.infDist_le_dist_of_mem (x := (0 : X)) hc₂
    rw [dist_zero_left] at h₁ h₂
    exact add_le_add h₁ h₂

end WithLpOneProdResults

section BoxFamilies

/-- The family `ℋ` of finite box products `∏_{i=1}^n F_i` (`F_i ∈ ℱ(X)`) inside
`PiLp 1 (fun _ : Fin n ↦ X)`. -/
def finiteBoxSets (n : ℕ) (X : Type*) :
    Set (Set (PiLp 1 (fun _ : Fin n ↦ X))) :=
  {B | ∃ F : Fin n → Set X, (∀ i, F i ∈ finiteSets X) ∧ B = WithLp.toLp 1 '' Set.univ.pi F}

/-- Membership characterization for `finiteBoxSets n X`. -/
@[simp]
theorem mem_finiteBoxSets_iff {n : ℕ} {X : Type*}
    {B : Set (PiLp 1 (fun _ : Fin n ↦ X))} :
    B ∈ finiteBoxSets n X ↔
      ∃ F : Fin n → Set X, (∀ i, F i ∈ finiteSets X) ∧ B = WithLp.toLp 1 '' Set.univ.pi F :=
  Iff.rfl

/-- Definitional unfolding of `finiteBoxSets`. -/
theorem finiteBoxSets_def (n : ℕ) (X : Type*) :
    finiteBoxSets n X =
      {B | ∃ F : Fin n → Set X,
        (∀ i, F i ∈ finiteSets X) ∧ B = WithLp.toLp 1 '' Set.univ.pi F} := by
  ext B; exact mem_finiteBoxSets_iff

private lemma finiteBoxSets_subset_finiteSets (n : ℕ) (X : Type*) :
    finiteBoxSets n X ⊆ finiteSets (PiLp 1 (fun _ : Fin n ↦ X)) := by
  rintro _ ⟨F, hF, rfl⟩
  exact ⟨⟨WithLp.toLp 1 fun i ↦ (hF i).1.some,
    ⟨fun i ↦ (hF i).1.some, fun i _ ↦ (hF i).1.some_mem, rfl⟩⟩,
    (Set.Finite.pi fun i ↦ (hF i).2).image _⟩

/-- The family `𝔉` of finite-prefix box subsets `{(x_0, …, x_{n-1}, 0, …) | ∀ i < n, x_i ∈ F}`
(`F ∈ ℱ(X)`, `0 < n`) inside `lp (fun _ : ℕ ↦ X) 1`. -/
def prefixBoxSets (X : Type*) [NormedAddCommGroup X] :
    Set (Set (lp (fun _ : ℕ ↦ X) 1)) :=
  {B | ∃ (F : Set X) (n : ℕ), F ∈ finiteSets X ∧ 0 < n ∧
    B = {x : lp (fun _ : ℕ ↦ X) 1 | (∀ i < n, x i ∈ F) ∧ (∀ i ≥ n, x i = 0)}}

/-- Membership characterization for `prefixBoxSets X`. -/
@[simp]
theorem mem_prefixBoxSets_iff {X : Type*} [NormedAddCommGroup X]
    {B : Set (lp (fun _ : ℕ ↦ X) 1)} :
    B ∈ prefixBoxSets X ↔
      ∃ (F : Set X) (n : ℕ), F ∈ finiteSets X ∧ 0 < n ∧
        B = {x : lp (fun _ : ℕ ↦ X) 1 | (∀ i < n, x i ∈ F) ∧ (∀ i ≥ n, x i = 0)} :=
  Iff.rfl

/-- Definitional unfolding of `prefixBoxSets`. -/
theorem prefixBoxSets_def (X : Type*) [NormedAddCommGroup X] :
    prefixBoxSets X =
      {B | ∃ (F : Set X) (n : ℕ), F ∈ finiteSets X ∧ 0 < n ∧
        B = {x : lp (fun _ : ℕ ↦ X) 1 | (∀ i < n, x i ∈ F) ∧ (∀ i ≥ n, x i = 0)}} := by
  ext B; exact mem_prefixBoxSets_iff

private lemma memℓp_one_of_eq_zero_ge {X : Type*} [NormedAddCommGroup X]
    {f : ℕ → X} (N : ℕ) (hf : ∀ i ≥ N, f i = 0) :
    Memℓp f 1 := by
  refine (memℓp_zero ?_).of_exponent_ge zero_le
  refine (Finset.range N).finite_toSet.subset fun i hi ↦ ?_
  simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_range] at hi ⊢
  by_contra hlt
  exact hi (hf i (not_lt.mp hlt))

private lemma prefixBoxSets_subset_finiteSets (X : Type*) [NormedAddCommGroup X] :
    prefixBoxSets X ⊆ finiteSets (lp (fun _ : ℕ ↦ X) 1) := by
  rintro _ ⟨F, n, hF, _, rfl⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨b₀, hb₀⟩ := hF.1
    exact ⟨⟨fun i ↦ if i < n then b₀ else 0,
      memℓp_one_of_eq_zero_ge n fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hi)⟩,
      fun i hi ↦ by simp [hi, hb₀], fun i hi ↦ by simp [not_lt.mpr hi]⟩
  · let B : Set (lp (fun _ : ℕ ↦ X) 1) :=
      {x | (∀ i < n, x i ∈ F) ∧ (∀ i ≥ n, x i = 0)}
    have hinj : Set.InjOn (fun x : lp (fun _ : ℕ ↦ X) 1 ↦ fun i : Fin n ↦ x i.1) B := by
      intro x₁ hx₁ x₂ hx₂ heq
      ext i
      by_cases hi : i < n
      · exact congrFun heq ⟨i, hi⟩
      · rw [hx₁.2 i (not_lt.mp hi), hx₂.2 i (not_lt.mp hi)]
    have hmaps : MapsTo (fun x : lp (fun _ : ℕ ↦ X) 1 ↦ fun i : Fin n ↦ x i.1) B
        (Set.univ.pi fun _ : Fin n ↦ F) := fun x hx i _ ↦ hx.1 i.1 i.2
    exact Set.Finite.of_injOn hmaps hinj (Set.Finite.pi fun _ ↦ hF.2)

end BoxFamilies

section LpOneNormHelpers

variable {X : Type*} [NormedAddCommGroup X]

private lemma piLpOne_norm (n : ℕ) (z : PiLp 1 (fun _ : Fin n ↦ X)) :
    ‖z‖ = ∑ i : Fin n, ‖z i‖ := by
  simpa using PiLp.norm_eq_sum (p := 1) zero_lt_one z

private lemma chebyshevRadius_piLpOne_box (n : ℕ) (z : PiLp 1 (fun _ : Fin n ↦ X))
    {F : Fin n → Set X} (hF : ∀ i, F i ∈ finiteSets X) :
    chebyshevRadius z (WithLp.toLp 1 '' Set.univ.pi F) =
      ∑ i : Fin n, chebyshevRadius (z i) (F i) := by
  have hB := finiteBoxSets_subset_finiteSets n X ⟨F, hF, rfl⟩
  refine le_antisymm ?_ ?_
  · refine (chebyshevRadius_le_iff hB.1 hB.2.isBounded).mpr ?_
    rintro _ ⟨b, hb, rfl⟩
    rw [piLpOne_norm]
    exact Finset.sum_le_sum fun i _ ↦
      norm_sub_le_chebyshevRadius (hF i).2.isBounded (hb i (mem_univ i))
  · have hex_b : ∀ i : Fin n, ∃ b ∈ F i, chebyshevRadius (z i) (F i) = ‖z i - b‖ := fun i ↦ by
      have hne : ((fun b : X ↦ ‖z i - b‖) '' F i).Nonempty := (hF i).1.image _
      have hcomp : IsCompact ((fun b : X ↦ ‖z i - b‖) '' F i) := ((hF i).2.image _).isCompact
      obtain ⟨b, hb, hmax⟩ := hcomp.sSup_mem hne
      exact ⟨b, hb, chebyshevRadius_def (z i) (F i) ▸ hmax.symm⟩
    choose b hb hmax using hex_b
    calc ∑ i : Fin n, chebyshevRadius (z i) (F i)
      _ = ∑ i : Fin n, ‖z i - b i‖ := Finset.sum_congr rfl fun i _ ↦ hmax i
      _ = ‖z - WithLp.toLp 1 b‖ := (piLpOne_norm n (z - WithLp.toLp 1 b)).symm
      _ ≤ chebyshevRadius z (WithLp.toLp 1 '' Set.univ.pi F) :=
          norm_sub_le_chebyshevRadius hB.2.isBounded ⟨b, fun i _ ↦ hb i, rfl⟩

private lemma infDist_piLpOne_box (n : ℕ) (v : PiLp 1 (fun _ : Fin n ↦ X))
    {C : Fin n → Set X} (hC : ∀ i, (C i).Nonempty) :
    Metric.infDist v (WithLp.toLp 1 '' Set.univ.pi C) =
      ∑ i : Fin n, Metric.infDist (v i) (C i) := by
  have : Nonempty (WithLp.toLp 1 '' Set.univ.pi C) :=
    ⟨⟨WithLp.toLp 1 fun i ↦ (hC i).some,
      ⟨fun i ↦ (hC i).some, fun i _ ↦ (hC i).some_mem, rfl⟩⟩⟩
  refine le_antisymm ?_ ?_
  · have hle : Metric.infDist v (WithLp.toLp 1 '' Set.univ.pi C) -
        ∑ i : Fin n, Metric.infDist (v i) (C i) ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      let δ : ℝ := ε / ((n : ℝ) + 1)
      have hδ : 0 < δ := by positivity
      have hex_c : ∀ i : Fin n, ∃ c ∈ C i, dist (v i) c < Metric.infDist (v i) (C i) + δ :=
        fun i ↦ (Metric.infDist_lt_iff (hC i)).mp (lt_add_of_pos_right _ hδ)
      choose c hc hlt using hex_c
      have hmem : WithLp.toLp 1 c ∈ WithLp.toLp 1 '' Set.univ.pi C :=
        ⟨c, fun i _ ↦ hc i, rfl⟩
      have hdist := Metric.infDist_le_dist_of_mem (x := v) hmem
      rw [dist_eq_norm, piLpOne_norm] at hdist
      simp only [PiLp.sub_apply] at hdist
      have hsum_lt := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        (dist_eq_norm (v i) (c i) ▸ hlt i).le
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum_lt
      have hn_lt : (n : ℝ) * δ < ε := by
        dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      linarith
    linarith
  · rw [Metric.infDist_eq_iInf]
    refine le_ciInf ?_
    rintro ⟨_, c, hc, rfl⟩
    rw [dist_eq_norm, piLpOne_norm]
    exact Finset.sum_le_sum fun i _ ↦
      (Metric.infDist_le_dist_of_mem (x := v i) (hc i (mem_univ i))).trans_eq (dist_eq_norm _ _)

private lemma lpOne_norm (z : lp (fun _ : ℕ ↦ X) 1) :
    ‖z‖ = ∑' i : ℕ, ‖z i‖ := by
  simpa using lp.norm_eq_tsum_rpow (p := 1) zero_lt_one z

private lemma lpOne_norm_of_eq_zero_ge (z : lp (fun _ : ℕ ↦ X) 1) (l : ℕ)
    (hz : ∀ i ≥ l, z i = 0) :
    ‖z‖ = ∑ i ∈ Finset.range l, ‖z i‖ := by
  rw [lpOne_norm]
  exact tsum_eq_sum fun i hi ↦ by simp [hz i (not_lt.mp (Finset.mem_range.not.mp hi))]

private lemma lpOne_norm_sub_trunc (y : lp (fun _ : ℕ ↦ X) 1) (l : ℕ)
    (z : lp (fun _ : ℕ ↦ X) 1) (hz : ∀ i ≥ l, z i = 0) :
    ‖z - y‖ = (∑ i ∈ Finset.range l, ‖z i - y i‖) + ∑' k : ℕ, ‖y (l + k)‖ := by
  rw [lpOne_norm]
  have hsum : Summable (fun i : ℕ ↦ ‖(z - y) i‖) := by
    simpa using (lp.memℓp (z - y)).summable zero_lt_one
  rw [← hsum.sum_add_tsum_nat_add l]
  congr 1
  exact tsum_congr fun k ↦ by
    rw [lp.coeFn_sub, Pi.sub_apply, add_comm k l,
      hz (l + k) (Nat.le_add_right l k), zero_sub, norm_neg]

private lemma sum_fin_eq_sum_range_coe {l : ℕ} (g : ℕ → ℝ) :
    (∑ i : Fin l, g i.1) = ∑ i ∈ Finset.range l, g i := by
  rw [← Fin.sum_univ_eq_sum_range g]

private lemma chebyshevRadius_lpOne_prefixBox (y : lp (fun _ : ℕ ↦ X) 1)
    {F : Set X} (hF : F ∈ finiteSets X) {N l : ℕ} (hNl : N ≤ l) :
    chebyshevRadius y
        {x : lp (fun _ : ℕ ↦ X) 1 | (∀ i < N, x i ∈ F) ∧ (∀ i ≥ N, x i = 0)} =
      (∑ i ∈ Finset.range l, chebyshevRadius (y i) (if i < N then F else {(0 : X)})) +
        ∑' k : ℕ, ‖y (l + k)‖ := by
  let W := {x : lp (fun _ : ℕ ↦ X) 1 | (∀ i < N, x i ∈ F) ∧ (∀ i ≥ N, x i = 0)}
  let Wl : Fin l → Set X := fun i ↦ if i.1 < N then F else {(0 : X)}
  have hWl : ∀ i : Fin l, Wl i ∈ finiteSets X := fun i ↦ by
    dsimp only [Wl]; split_ifs
    · exact hF
    · exact ⟨singleton_nonempty 0, finite_singleton 0⟩
  let yl : PiLp 1 (fun _ : Fin l ↦ X) := WithLp.toLp 1 fun i : Fin l ↦ y i.1
  have hsum_fin :
      (∑ i ∈ Finset.range l, chebyshevRadius (y i) (if i < N then F else {(0 : X)})) =
        ∑ i : Fin l, chebyshevRadius (yl i) (Wl i) :=
    (sum_fin_eq_sum_range_coe (fun i ↦ chebyshevRadius (y i) (if i < N then F else {(0 : X)}))).symm
  rw [hsum_fin, ← chebyshevRadius_piLpOne_box l yl hWl]
  have hW_ne : W.Nonempty := by
    obtain ⟨b₀, hb₀⟩ := hF.1
    exact ⟨⟨fun i ↦ if i < N then b₀ else 0,
      memℓp_one_of_eq_zero_ge N fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hi)⟩,
      fun i hi ↦ by simp [hi, hb₀], fun i hi ↦ by simp [not_lt.mpr hi]⟩
  have hW_b : IsBounded W := by
    by_cases hN0 : N = 0
    · subst hN0
      have hW0 : W = {0} := by
        ext x
        simp only [W, mem_ofPred_eq, mem_singleton_iff, lp.ext_iff, lp.coeFn_zero]
        exact ⟨fun h ↦ funext fun i ↦ h.2 i (Nat.zero_le i),
          fun h ↦ ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero i), fun i _ ↦ congrFun h i⟩⟩
      rw [hW0]; exact isBounded_singleton
    · exact (prefixBoxSets_subset_finiteSets X ⟨F, N, hF, Nat.pos_of_ne_zero hN0, rfl⟩).2.isBounded
  have hBl_b := finiteBoxSets_subset_finiteSets l X ⟨Wl, hWl, rfl⟩
  refine le_antisymm ?_ ?_
  · refine (chebyshevRadius_le_iff hW_ne hW_b).mpr fun w hw ↦ ?_
    rw [norm_sub_rev, lpOne_norm_sub_trunc y l w fun i hi ↦ hw.2 i (hNl.trans hi)]
    refine add_le_add ?_ le_rfl
    let wl : PiLp 1 (fun _ : Fin l ↦ X) := WithLp.toLp 1 fun i : Fin l ↦ w i.1
    have hwl_mem : wl ∈ WithLp.toLp 1 '' Set.univ.pi Wl := by
      refine ⟨fun i : Fin l ↦ w i.1, fun i _ ↦ ?_, rfl⟩
      dsimp only [Wl]; split_ifs with hi
      · exact hw.1 i.1 hi
      · exact mem_singleton_iff.mpr (hw.2 i.1 (not_lt.mp hi))
    have hle := norm_sub_le_chebyshevRadius (x := yl) hBl_b.2.isBounded hwl_mem
    rw [piLpOne_norm] at hle
    simp only [PiLp.sub_apply] at hle
    have heq_sum : (∑ i ∈ Finset.range l, ‖w i - y i‖) = ∑ i : Fin l, ‖yl i - wl i‖ := by
      rw [← sum_fin_eq_sum_range_coe (fun i ↦ ‖w i - y i‖)]
      exact Finset.sum_congr rfl fun i _ ↦ norm_sub_rev (w i.1) (y i.1)
    rwa [heq_sum]
  · have hle : chebyshevRadius yl (WithLp.toLp 1 '' Set.univ.pi Wl) + (∑' k : ℕ, ‖y (l + k)‖) -
        chebyshevRadius y W ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      obtain ⟨_, ⟨_, ⟨bl, hbl, rfl⟩, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hBl_b.1.image _)
        (by rw [← chebyshevRadius_def]
            exact sub_lt_self (chebyshevRadius yl (WithLp.toLp 1 '' Set.univ.pi Wl)) hε)
      dsimp only at hlt
      let w_fn : ℕ → X := fun i ↦ if hi : i < l then bl ⟨i, hi⟩ else 0
      let w : lp (fun _ : ℕ ↦ X) 1 :=
        ⟨w_fn, memℓp_one_of_eq_zero_ge l fun i hi ↦ dite_eq_right (not_lt.mpr hi)⟩
      have hwW : w ∈ W := by
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · have hil : i < l := hi.trans_le hNl
          have hmem := hbl ⟨i, hil⟩ (mem_univ _)
          dsimp only [Wl] at hmem
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h] at hmem
          simpa [w, w_fn, dite_eq_left hil] using hmem
        · by_cases hil : i < l
          · have hmem := hbl ⟨i, hil⟩ (mem_univ _)
            dsimp only [Wl] at hmem
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hi),
              mem_singleton_iff] at hmem
            simpa [w, w_fn, dite_eq_left hil] using hmem
          · change w_fn i = 0; exact dite_eq_right hil
      have hbound := norm_sub_le_chebyshevRadius (x := y) hW_b hwW
      rw [norm_sub_rev,
        lpOne_norm_sub_trunc y l w fun i hi ↦ dite_eq_right (not_lt.mpr hi)] at hbound
      have heq_sum : (∑ i ∈ Finset.range l, ‖w i - y i‖) = ‖yl - WithLp.toLp 1 bl‖ := by
        rw [piLpOne_norm, ← sum_fin_eq_sum_range_coe (fun i ↦ ‖w i - y i‖)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ‖w_fn i.1 - y i.1‖ = ‖yl i - bl i‖
        dsimp only [w_fn]; rw [dite_eq_left i.2, norm_sub_rev]
      rw [heq_sum] at hbound
      linarith
    linarith

end LpOneNormHelpers

section LpOneResults

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The closed subspace `⨁_{\ell_1(n)} Y` of `PiLp 1 (fun _ : Fin n ↦ X)` consisting of
`n`-tuples taking values in `Y`. -/
def piLpOneSubspace (n : ℕ) (Y : Submodule ℝ X) :
    Submodule ℝ (PiLp 1 (fun _ : Fin n ↦ X)) where
  carrier := {x | ∀ i, x i ∈ Y}
  zero_mem' _ := Y.zero_mem
  add_mem' hx hy i := Y.add_mem (hx i) (hy i)
  smul_mem' c _ hx i := Y.smul_mem c (hx i)

/-- Membership characterization for `piLpOneSubspace n Y`. -/
@[simp]
theorem mem_piLpOneSubspace_iff {n : ℕ} {Y : Submodule ℝ X}
    {x : PiLp 1 (fun _ : Fin n ↦ X)} :
    x ∈ piLpOneSubspace n Y ↔ ∀ i, x i ∈ Y :=
  Iff.rfl

/-- Definitional unfolding of `piLpOneSubspace`. -/
theorem piLpOneSubspace_def (n : ℕ) (Y : Submodule ℝ X) :
    (piLpOneSubspace n Y : Set (PiLp 1 (fun _ : Fin n ↦ X))) = {x | ∀ i, x i ∈ Y} := by
  ext x; exact mem_piLpOneSubspace_iff

/-- `piLpOneSubspace n Y` is closed whenever `Y` is closed. -/
theorem isClosed_piLpOneSubspace (n : ℕ) {Y : Submodule ℝ X} (hYclosed : IsClosed (Y : Set X)) :
    IsClosed (piLpOneSubspace n Y : Set (PiLp 1 (fun _ : Fin n ↦ X))) := by
  have heq : (piLpOneSubspace n Y : Set (PiLp 1 (fun _ : Fin n ↦ X))) =
      ⋂ i : Fin n, (fun x : PiLp 1 (fun _ : Fin n ↦ X) ↦ x i) ⁻¹' (Y : Set X) := by ext x; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ hYclosed.preimage (PiLp.continuous_apply 1 _ i)

private lemma relChebyshevRadius_piLpOne_box (n : ℕ) (Y : Submodule ℝ X)
    {F : Fin n → Set X} (hF : ∀ i, F i ∈ finiteSets X) :
    relChebyshevRadius (piLpOneSubspace n Y : Set (PiLp 1 (fun _ : Fin n ↦ X)))
        (WithLp.toLp 1 '' Set.univ.pi F) =
      ∑ i : Fin n, relChebyshevRadius (Y : Set X) (F i) := by
  have hB := finiteBoxSets_subset_finiteSets n X ⟨F, hF, rfl⟩
  have hYne : (Y : Set X).Nonempty := ⟨0, Y.zero_mem⟩
  refine le_antisymm ?_ ?_
  · have hle : relChebyshevRadius (piLpOneSubspace n Y : Set (PiLp 1 (fun _ : Fin n ↦ X)))
          (WithLp.toLp 1 '' Set.univ.pi F) -
        ∑ i : Fin n, relChebyshevRadius (Y : Set X) (F i) ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      let δ : ℝ := ε / ((n : ℝ) + 1)
      have hδ : 0 < δ := by positivity
      have hex_y : ∀ i : Fin n, ∃ y ∈ Y,
          chebyshevRadius y (F i) < relChebyshevRadius (Y : Set X) (F i) + δ := by
        intro i
        obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
          (hYne.image fun y ↦ chebyshevRadius y (F i))
          (by rw [← relChebyshevRadius_def]; exact lt_add_of_pos_right _ hδ)
        dsimp only at hlt
        exact ⟨y, hy, hlt⟩
      choose y hy hlt using hex_y
      have hy_mem :
          WithLp.toLp 1 y ∈ (piLpOneSubspace n Y : Set (PiLp 1 (fun _ : Fin n ↦ X))) :=
        fun i ↦ hy i
      have hrad_le := relChebyshevRadius_le_chebyshevRadius hB.1 hB.2.isBounded hy_mem
      rw [chebyshevRadius_piLpOne_box n (WithLp.toLp 1 y) hF] at hrad_le
      have hsum_lt := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hlt i).le
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum_lt
      have hn_lt : (n : ℝ) * δ < ε := by
        dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      linarith
    linarith
  · refine (le_relChebyshevRadius_iff
      ⟨0, (piLpOneSubspace n Y).zero_mem⟩ hB.1 hB.2.isBounded).mpr fun z hz ↦ ?_
    rw [chebyshevRadius_piLpOne_box n z hF]
    exact Finset.sum_le_sum fun i _ ↦
      relChebyshevRadius_le_chebyshevRadius (hF i).1 (hF i).2.isBounded (hz i)

private lemma relChebyshevCenter_piLpOne_box (n : ℕ) (Y : Submodule ℝ X)
    {F : Fin n → Set X} (hF : ∀ i, F i ∈ finiteSets X) :
    relChebyshevCenter (piLpOneSubspace n Y : Set (PiLp 1 (fun _ : Fin n ↦ X)))
        (WithLp.toLp 1 '' Set.univ.pi F) =
      WithLp.toLp 1 '' Set.univ.pi fun i ↦ relChebyshevCenter (Y : Set X) (F i) := by
  ext z
  simp only [relChebyshevCenter_def, mem_ofPred_eq, SetLike.mem_coe, mem_piLpOneSubspace_iff,
    chebyshevRadius_piLpOne_box n z hF, relChebyshevRadius_piLpOne_box n Y hF, mem_image,
    Set.mem_pi, mem_univ, forall_true_left]
  constructor
  · rintro ⟨hzY, hsum⟩
    have hle : ∀ i ∈ Finset.univ,
        relChebyshevRadius (Y : Set X) (F i) ≤ chebyshevRadius (z i) (F i) := fun i _ ↦
      relChebyshevRadius_le_chebyshevRadius (hF i).1 (hF i).2.isBounded (hzY i)
    have heq := (Finset.sum_eq_sum_iff_of_le hle).mp hsum.symm
    exact ⟨WithLp.ofLp z, fun i ↦ ⟨hzY i, (heq i (Finset.mem_univ i)).symm⟩, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨fun i ↦ (hc i).1, Finset.sum_congr rfl fun i _ ↦ (hc i).2⟩

/-- Theorem 2.14 (`\label{T8}`, `main.tex:370-372`): for `0 < n`, `(X, Y, ℱ(X))` exhibits
property-$(R_1)$ if and only if `(⨁_{\ell_1(n)} X, ⨁_{\ell_1(n)} Y, ℋ)` exhibits
property-$(R_1)$. -/
theorem hasPropertyR1_piLpOne_iff [CompleteSpace X] {n : ℕ} (hn : 0 < n)
    {Y : Submodule ℝ X} (hYclosed : IsClosed (Y : Set X)) :
    HasPropertyR1 X (Y : Set X) (finiteSets X) ↔
      HasPropertyR1 (PiLp 1 (fun _ : Fin n ↦ X))
        (piLpOneSubspace n Y : Set (PiLp 1 (fun _ : Fin n ↦ X)))
        (finiteBoxSets n X) := by
  have hY_set : (Y : Set X) ∈ closedConvexSets X := ⟨⟨0, Y.zero_mem⟩, hYclosed, Y.convex⟩
  have hYn_set : (piLpOneSubspace n Y : Set (PiLp 1 (fun _ : Fin n ↦ X))) ∈
      closedConvexSets (PiLp 1 (fun _ : Fin n ↦ X)) :=
    ⟨⟨0, (piLpOneSubspace n Y).zero_mem⟩, isClosed_piLpOneSubspace n hYclosed,
      (piLpOneSubspace n Y).convex⟩
  have hbox_cb : finiteBoxSets n X ⊆ closedBoundedSets (PiLp 1 (fun _ : Fin n ↦ X)) :=
    (finiteBoxSets_subset_finiteSets n X).trans (finiteSets_subset_closedBoundedSets _)
  constructor
  · intro hR1
    refine (hasPropertyR1_iff_infDist hYn_set hbox_cb).mpr ?_
    rintro v hv _ ⟨F, hF, rfl⟩
    have hC_ne : ∀ i : Fin n, (relChebyshevCenter (Y : Set X) (F i)).Nonempty := fun i ↦
      hR1.hasRestrictedCenterProperty hY_set (finiteSets_subset_closedBoundedSets X) (F i) (hF i)
    rw [chebyshevRadius_piLpOne_box n v hF, relChebyshevRadius_piLpOne_box n Y hF,
      relChebyshevCenter_piLpOne_box n Y hF, infDist_piLpOne_box n v hC_ne,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      (hasPropertyR1_iff_infDist hY_set (finiteSets_subset_closedBoundedSets X)).mp
        hR1 (v i) (hv i) (F i) (hF i)
  · intro hR1n
    refine (hasPropertyR1_iff_infDist hY_set (finiteSets_subset_closedBoundedSets X)).mpr ?_
    intro v hv F hF
    let i₀ : Fin n := ⟨0, hn⟩
    let v' : PiLp 1 (fun _ : Fin n ↦ X) := PiLp.single (β := fun _ : Fin n ↦ X) 1 i₀ v
    have hv' : v' ∈ piLpOneSubspace n Y := fun i ↦ by
      change PiLp.single (β := fun _ : Fin n ↦ X) 1 i₀ v i ∈ Y
      by_cases hi : i = i₀
      · subst hi; rw [PiLp.single_eq_same]; exact hv
      · simp [hi, Y.zero_mem]
    let F' : Fin n → Set X := fun i ↦ if i = i₀ then F else {(0 : X)}
    have hF' : ∀ i : Fin n, F' i ∈ finiteSets X := fun i ↦ by
      dsimp only [F']; split_ifs
      · exact hF
      · exact ⟨singleton_nonempty 0, finite_singleton 0⟩
    have hC'_ne : ∀ i : Fin n, (relChebyshevCenter (Y : Set X) (F' i)).Nonempty := fun i ↦ by
      have hC_all := hR1n.hasRestrictedCenterProperty hYn_set hbox_cb
        (WithLp.toLp 1 '' Set.univ.pi F') ⟨F', hF', rfl⟩
      rw [relChebyshevCenter_piLpOne_box n Y hF'] at hC_all
      obtain ⟨_, c, hc, rfl⟩ := hC_all
      exact ⟨c i, hc i (mem_univ i)⟩
    have hinf_eq := (hasPropertyR1_iff_infDist hYn_set hbox_cb).mp
      hR1n v' hv' (WithLp.toLp 1 '' Set.univ.pi F') ⟨F', hF', rfl⟩
    rw [chebyshevRadius_piLpOne_box n v' hF', relChebyshevRadius_piLpOne_box n Y hF',
      relChebyshevCenter_piLpOne_box n Y hF', infDist_piLpOne_box n v' hC'_ne] at hinf_eq
    have hsum1 : (∑ i : Fin n, chebyshevRadius (v' i) (F' i)) = chebyshevRadius v F := by
      rw [Finset.sum_eq_single i₀]
      · simp [v', F']
      · intro i _ hi; simp [v', F', hi]
      · intro hi0; exact (hi0 (Finset.mem_univ i₀)).elim
    have hsum2 : (∑ i : Fin n, relChebyshevRadius (Y : Set X) (F' i)) =
        relChebyshevRadius (Y : Set X) F := by
      rw [Finset.sum_eq_single i₀]
      · simp [F']
      · intro i _ hi; simp [F', hi, relChebyshevRadius_singleton_zero]
      · intro hi0; exact (hi0 (Finset.mem_univ i₀)).elim
    have hsum3 : (∑ i : Fin n,
          Metric.infDist (v' i) (relChebyshevCenter (Y : Set X) (F' i))) =
        Metric.infDist v (relChebyshevCenter (Y : Set X) F) := by
      rw [Finset.sum_eq_single i₀]
      · simp [v', F']
      · intro i _ hi; simp [v', F', hi, relChebyshevCenter_singleton_zero]
      · intro hi0; exact (hi0 (Finset.mem_univ i₀)).elim
    linarith

/-- The closed subspace `⨁_{\ell_1} Y` of `lp (fun _ : ℕ ↦ X) 1` consisting of summable
sequences taking values in `Y`. -/
def lpOneSubspace (Y : Submodule ℝ X) : Submodule ℝ (lp (fun _ : ℕ ↦ X) 1) where
  carrier := {x | ∀ n, x n ∈ Y}
  zero_mem' _ := Y.zero_mem
  add_mem' hx hy n := Y.add_mem (hx n) (hy n)
  smul_mem' c _ hx n := Y.smul_mem c (hx n)

/-- Membership characterization for `lpOneSubspace Y`. -/
@[simp]
theorem mem_lpOneSubspace_iff {Y : Submodule ℝ X} {x : lp (fun _ : ℕ ↦ X) 1} :
    x ∈ lpOneSubspace Y ↔ ∀ n, x n ∈ Y :=
  Iff.rfl

/-- Definitional unfolding of `lpOneSubspace`. -/
theorem lpOneSubspace_def (Y : Submodule ℝ X) :
    (lpOneSubspace Y : Set (lp (fun _ : ℕ ↦ X) 1)) = {x | ∀ n, x n ∈ Y} := by
  ext x; exact mem_lpOneSubspace_iff

/-- `lpOneSubspace Y` is closed whenever `Y` is closed. -/
theorem isClosed_lpOneSubspace {Y : Submodule ℝ X} (hYclosed : IsClosed (Y : Set X)) :
    IsClosed (lpOneSubspace Y : Set (lp (fun _ : ℕ ↦ X) 1)) := by
  have heq : (lpOneSubspace Y : Set (lp (fun _ : ℕ ↦ X) 1)) =
      ⋂ n : ℕ, (fun x : lp (fun _ : ℕ ↦ X) 1 ↦ x n) ⁻¹' (Y : Set X) := by ext x; simp
  rw [heq]
  exact isClosed_iInter fun n ↦ hYclosed.preimage (lp.lipschitzWith_one_eval 1 n).continuous

/-- Theorem 2.15 (`\label{T7}`, `main.tex:377-379`): `(X, Y, ℱ(X))` exhibits property-$(R_1)$
if and only if `(⨁_{\ell_1} X, ⨁_{\ell_1} Y, 𝔉)` exhibits property-$(R_1)$. -/
theorem hasPropertyR1_lpOne_iff [CompleteSpace X] {Y : Submodule ℝ X}
    (hYclosed : IsClosed (Y : Set X)) :
    HasPropertyR1 X (Y : Set X) (finiteSets X) ↔
      HasPropertyR1 (lp (fun _ : ℕ ↦ X) 1)
        (lpOneSubspace Y : Set (lp (fun _ : ℕ ↦ X) 1))
        (prefixBoxSets X) := by
  have hY1_set : (lpOneSubspace Y : Set (lp (fun _ : ℕ ↦ X) 1)) ∈
      closedConvexSets (lp (fun _ : ℕ ↦ X) 1) :=
    ⟨⟨0, (lpOneSubspace Y).zero_mem⟩, isClosed_lpOneSubspace hYclosed, (lpOneSubspace Y).convex⟩
  have hpref_cb : prefixBoxSets X ⊆ closedBoundedSets (lp (fun _ : ℕ ↦ X) 1) :=
    (prefixBoxSets_subset_finiteSets X).trans (finiteSets_subset_closedBoundedSets _)
  constructor
  · intro hR1
    refine (hasPropertyR1_iff_strict hY1_set hpref_cb).mpr ?_
    rintro y hy _ ⟨F, N, hF, hNpos, rfl⟩ r₁ r₂ hr₁ hr₂ hlt hinter
    let W := {x : lp (fun _ : ℕ ↦ X) 1 | (∀ i < N, x i ∈ F) ∧ (∀ i ≥ N, x i = 0)}
    obtain ⟨z₀, hz₀S, hz₀Y⟩ := hinter
    have hy_sum : Summable (fun i : ℕ ↦ ‖y i‖) := by
      simpa using (lp.memℓp y).summable zero_lt_one
    have htail_tendsto : Tendsto (fun l : ℕ ↦ ∑' k : ℕ, ‖y (l + k)‖) atTop (𝓝 0) := by
      have heq : (fun l : ℕ ↦ ∑' k : ℕ, ‖y (l + k)‖) =
          fun l : ℕ ↦ (∑' i : ℕ, ‖y i‖) - ∑ i ∈ Finset.range l, ‖y i‖ := by
        ext l
        have hsum_split := hy_sum.sum_add_tsum_nat_add l
        have hcomm : (∑' k : ℕ, ‖y (k + l)‖) = ∑' k : ℕ, ‖y (l + k)‖ :=
          tsum_congr fun k ↦ by rw [add_comm]
        linarith
      rw [heq]
      simpa only [sub_self] using
        (tendsto_const_nhds (x := ∑' i : ℕ, ‖y i‖)).sub hy_sum.hasSum.tendsto_sum_nat
    let δ : ℝ := r₁ + r₂ - chebyshevRadius y W
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    obtain ⟨L, hL⟩ := eventually_atTop.mp (((tendsto_order.mp htail_tendsto).2 _
      (lt_min (half_pos hr₁) (half_pos hδ))).and (eventually_ge_atTop (N + 1)))
    obtain ⟨hL_tail, hL_gt⟩ := hL L le_rfl
    have hL_pos : 0 < L := by omega
    have hNL : N ≤ L := by omega
    let tailL : ℝ := ∑' k : ℕ, ‖y (L + k)‖
    let r₁' : ℝ := r₁ - tailL
    have hr₁' : 0 < r₁' := by
      have h1 : tailL < r₁ / 2 := lt_of_lt_of_le hL_tail (min_le_left _ _)
      dsimp only [r₁']; linarith
    let Wl : Fin L → Set X := fun i ↦ if i.1 < N then F else {(0 : X)}
    have hWl : ∀ i : Fin L, Wl i ∈ finiteSets X := fun i ↦ by
      dsimp only [Wl]; split_ifs
      · exact hF
      · exact ⟨singleton_nonempty 0, finite_singleton 0⟩
    let Bl := WithLp.toLp 1 '' Set.univ.pi Wl
    let Λ : PiLp 1 (fun _ : Fin L ↦ X) := WithLp.toLp 1 fun i : Fin L ↦ y i.1
    have hΛ_mem : Λ ∈ piLpOneSubspace L Y := fun i ↦ hy i.1
    have hΛ_rad : chebyshevRadius Λ Bl < r₁' + r₂ := by
      have hrad_y := chebyshevRadius_lpOne_prefixBox y hF hNL
      have hsum_fin :
          (∑ i ∈ Finset.range L, chebyshevRadius (y i) (if i < N then F else {(0 : X)})) =
            chebyshevRadius Λ Bl := by
        rw [chebyshevRadius_piLpOne_box L Λ hWl,
          sum_fin_eq_sum_range_coe (fun i ↦ chebyshevRadius (y i) (if i < N then F else {(0 : X)}))]
      have h2 : tailL < δ / 2 := lt_of_lt_of_le hL_tail (min_le_right _ _)
      dsimp only [r₁', δ, tailL] at *; linarith
    have hinter_l : (ballIntersectionSet Bl r₂ ∩
        (piLpOneSubspace L Y : Set (PiLp 1 (fun _ : Fin L ↦ X)))).Nonempty := by
      let Λ₀ : PiLp 1 (fun _ : Fin L ↦ X) := WithLp.toLp 1 fun i : Fin L ↦ z₀ i.1
      refine ⟨Λ₀, ?_, fun i ↦ hz₀Y i.1⟩
      change chebyshevRadius Λ₀ Bl ≤ r₂
      have hrad_z₀ := chebyshevRadius_lpOne_prefixBox z₀ hF hNL
      have hsum_fin :
          (∑ i ∈ Finset.range L, chebyshevRadius (z₀ i) (if i < N then F else {(0 : X)})) =
            chebyshevRadius Λ₀ Bl := by
        rw [chebyshevRadius_piLpOne_box L Λ₀ hWl, sum_fin_eq_sum_range_coe
          (fun i ↦ chebyshevRadius (z₀ i) (if i < N then F else {(0 : X)}))]
      have htail_z₀ : 0 ≤ ∑' k : ℕ, ‖z₀ (L + k)‖ := tsum_nonneg fun _ ↦ norm_nonneg _
      have hz₀S' : chebyshevRadius z₀ W ≤ r₂ := hz₀S
      linarith
    have hYn_set : (piLpOneSubspace L Y : Set (PiLp 1 (fun _ : Fin L ↦ X))) ∈
        closedConvexSets (PiLp 1 (fun _ : Fin L ↦ X)) :=
      ⟨⟨0, (piLpOneSubspace L Y).zero_mem⟩, isClosed_piLpOneSubspace L hYclosed,
        (piLpOneSubspace L Y).convex⟩
    have hbox_cb : finiteBoxSets L X ⊆ closedBoundedSets (PiLp 1 (fun _ : Fin L ↦ X)) :=
      (finiteBoxSets_subset_finiteSets L X).trans (finiteSets_subset_closedBoundedSets _)
    obtain ⟨ζ, ⟨hζY, hζball⟩, hζS⟩ := (hasPropertyR1_iff_strict hYn_set hbox_cb).mp
      ((hasPropertyR1_piLpOne_iff hL_pos hYclosed).mp hR1) Λ hΛ_mem Bl ⟨Wl, hWl, rfl⟩
      r₁' r₂ hr₁' hr₂ hΛ_rad hinter_l
    rw [mem_closedBall, dist_eq_norm, piLpOne_norm] at hζball
    let z_fn : ℕ → X := fun i ↦ if hi : i < L then ζ ⟨i, hi⟩ else 0
    let z : lp (fun _ : ℕ ↦ X) 1 :=
      ⟨z_fn, memℓp_one_of_eq_zero_ge L fun i hi ↦ dite_eq_right (not_lt.mpr hi)⟩
    refine ⟨z, ⟨fun i ↦ ?_, ?_⟩, ?_⟩
    · dsimp only [z, z_fn]; split_ifs with hi
      · exact hζY ⟨i, hi⟩
      · exact Y.zero_mem
    · rw [mem_closedBall, dist_eq_norm,
        lpOne_norm_sub_trunc y L z fun i hi ↦ dite_eq_right (not_lt.mpr hi)]
      have hsum_match : (∑ i ∈ Finset.range L, ‖z i - y i‖) ≤ r₁' := by
        rw [← sum_fin_eq_sum_range_coe (fun i ↦ ‖z i - y i‖)]
        refine (le_of_eq ?_).trans hζball
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ‖z_fn i.1 - y i.1‖ = ‖(ζ - Λ) i‖
        dsimp only [z_fn]; rw [dite_eq_left i.2]; rfl
      dsimp only [r₁', tailL] at hsum_match
      linarith
    · change chebyshevRadius z W ≤ r₂
      have hW_prop := prefixBoxSets_subset_finiteSets X ⟨F, N, hF, hNpos, rfl⟩
      refine (chebyshevRadius_le_iff hW_prop.1 hW_prop.2.isBounded).mpr fun w hw ↦ ?_
      rw [lpOne_norm_of_eq_zero_ge (z - w) L fun i hi ↦ by
        rw [lp.coeFn_sub, Pi.sub_apply]
        change z_fn i - w i = 0
        dsimp only [z_fn]
        rw [dite_eq_right (not_lt.mpr hi), hw.2 i (hNL.trans hi), sub_zero]]
      let wl : PiLp 1 (fun _ : Fin L ↦ X) := WithLp.toLp 1 fun i : Fin L ↦ w i.1
      have hwl_mem : wl ∈ Bl := by
        refine ⟨fun i : Fin L ↦ w i.1, fun i _ ↦ ?_, rfl⟩
        dsimp only [Wl]; split_ifs with hi
        · exact hw.1 i.1 hi
        · exact mem_singleton_iff.mpr (hw.2 i.1 (not_lt.mp hi))
      have hBl_prop := finiteBoxSets_subset_finiteSets L X ⟨Wl, hWl, rfl⟩
      have hbound := (chebyshevRadius_le_iff hBl_prop.1 hBl_prop.2.isBounded).mp hζS wl hwl_mem
      rw [piLpOne_norm] at hbound
      rw [← sum_fin_eq_sum_range_coe (fun i ↦ ‖(z - w) i‖)]
      refine (le_of_eq ?_).trans hbound
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖z_fn i.1 - w i.1‖ = ‖(ζ - wl) i‖
      dsimp only [z_fn]; rw [dite_eq_left i.2]; rfl
  · intro hR1_lp v hv F hF r₁ r₂ hr₁ hr₂ hle hinter ε hε
    have ⟨hFne, hFfin⟩ := hF
    let W := {x : lp (fun _ : ℕ ↦ X) 1 | (∀ i < 1, x i ∈ F) ∧ (∀ i ≥ 1, x i = 0)}
    have hW_mem : W ∈ prefixBoxSets X := ⟨F, 1, hF, zero_lt_one, rfl⟩
    let emb : X → lp (fun _ : ℕ ↦ X) 1 := lp.single (E := fun _ : ℕ ↦ X) 1 0
    have hemb_norm : ∀ x₁ x₂ : X, ‖emb x₁ - emb x₂‖ = ‖x₁ - x₂‖ := fun x₁ x₂ ↦ by
      rw [← dist_eq_norm, (lp.isometry_single 0).dist_eq, dist_eq_norm]
    have hW_eq : W = emb '' F := by
      ext x
      simp only [W, mem_ofPred_eq, Nat.lt_one_iff, forall_eq, ge_iff_le, mem_image]
      constructor
      · rintro ⟨hx0, hxge⟩
        refine ⟨x 0, hx0, ?_⟩
        ext i
        rcases eq_or_ne i 0 with rfl | hi
        · exact lp.single_apply_self (E := fun _ : ℕ ↦ X) 1 0 (x 0)
        · change lp.single (E := fun _ : ℕ ↦ X) 1 0 (x 0) i = x i
          rw [lp.single_apply_ne (E := fun _ : ℕ ↦ X) 1 0 (x 0) hi,
            hxge i (Nat.one_le_iff_ne_zero.mpr hi)]
      · rintro ⟨b, hb, rfl⟩
        exact ⟨by simpa [emb, lp.single_apply_self] using hb, fun i hi ↦
          lp.single_apply_ne (E := fun _ : ℕ ↦ X) 1 0 b (Nat.one_le_iff_ne_zero.mp hi)⟩
    have hv_lp : emb v ∈ lpOneSubspace Y := fun i ↦ by
      change lp.single (E := fun _ : ℕ ↦ X) 1 0 v i ∈ Y
      rcases eq_or_ne i 0 with rfl | hi
      · rw [lp.single_apply_self]; exact hv
      · rw [lp.single_apply_ne (E := fun _ : ℕ ↦ X) 1 0 v hi]; exact Y.zero_mem
    obtain ⟨y₀, hy₀S, hy₀Y⟩ := hinter
    have hinter_lp : (ballIntersectionSet W r₂ ∩
        (lpOneSubspace Y : Set (lp (fun _ : ℕ ↦ X) 1))).Nonempty := by
      refine ⟨emb y₀, ?_, fun i ↦ ?_⟩
      · change chebyshevRadius (emb y₀) W ≤ r₂
        rw [hW_eq, chebyshevRadius_image_eq_of_isometry emb hemb_norm]; exact hy₀S
      · change lp.single (E := fun _ : ℕ ↦ X) 1 0 y₀ i ∈ Y
        rcases eq_or_ne i 0 with rfl | hi
        · rw [lp.single_apply_self]; exact hy₀Y
        · rw [lp.single_apply_ne (E := fun _ : ℕ ↦ X) 1 0 y₀ hi]; exact Y.zero_mem
    obtain ⟨z, ⟨hzY, hzball⟩, hzS⟩ := hR1_lp (emb v) hv_lp W hW_mem r₁ r₂ hr₁ hr₂
      (by rw [hW_eq, chebyshevRadius_image_eq_of_isometry emb hemb_norm]; exact hle)
      hinter_lp ε hε
    rw [mem_closedBall, dist_eq_norm] at hzball
    refine ⟨z 0, ⟨hzY 0, ?_⟩, ?_⟩
    · rw [mem_closedBall, dist_eq_norm, ← lp.single_apply_self (E := fun _ : ℕ ↦ X) 1 0 v]
      exact (lp.norm_apply_le_norm one_ne_zero (z - emb v) 0).trans hzball
    · refine (chebyshevRadius_le_iff hFne hFfin.isBounded).mpr fun b hb ↦ ?_
      rw [← lp.single_apply_self (E := fun _ : ℕ ↦ X) 1 0 b]
      have hW_fin := prefixBoxSets_subset_finiteSets X hW_mem
      exact (lp.norm_apply_le_norm one_ne_zero (z - emb b) 0).trans
        ((chebyshevRadius_le_iff hW_fin.1 hW_fin.2.isBounded).mp hzS (emb b)
          (hW_eq ▸ ⟨b, hb, rfl⟩))

end LpOneResults

section BidualProdHelpers

private abbrev BidualProdSpace (X F : Type*) :=
  WithLp ∞ (X × PiLp ∞ (fun _ : F ↦ X))

private noncomputable def bidualProdInl {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : Type*) [Fintype F] :
    X →L[ℝ] BidualProdSpace X F :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp ∞ (x, 0)
      map_add' := fun x₁ x₂ ↦ by apply WithLp.ofLp_injective ∞; ext <;> simp
      map_smul' := fun c x ↦ by apply WithLp.ofLp_injective ∞; ext <;> simp }
    1 fun x ↦ by rw [one_mul, WithLp.prod_norm_eq_sup]; simp

private noncomputable def bidualProdInrSingle {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Type*} [Fintype F] [DecidableEq F] (b : F) :
    X →L[ℝ] BidualProdSpace X F :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp ∞ (0, PiLp.single ∞ b x)
      map_add' := fun x₁ x₂ ↦ by apply WithLp.ofLp_injective ∞; ext <;> simp [PiLp.single_add]
      map_smul' := fun c x ↦ by
        apply WithLp.ofLp_injective ∞
        ext i
        · simp
        · simp [PiLp.single_apply, smul_ite] }
    1 fun x ↦ by rw [one_mul, WithLp.prod_norm_eq_sup]; simp

end BidualProdHelpers

section BidualDescent

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The double annihilator `Y^{\perp\perp}` of a subspace `Y ≤ X` inside the bidual
`StrongDual ℝ (StrongDual ℝ X)`. -/
def doubleAnnihilator (Y : Submodule ℝ X) :
    Submodule ℝ (StrongDual ℝ (StrongDual ℝ X)) where
  carrier := {Φ | ∀ f : StrongDual ℝ X, (∀ y ∈ Y, f y = 0) → Φ f = 0}
  zero_mem' _ _ := rfl
  add_mem' hΦ hΨ f hf := by simp [hΦ f hf, hΨ f hf]
  smul_mem' c _ hΦ f hf := by simp [hΦ f hf]

/-- Membership characterization for `doubleAnnihilator Y`. -/
@[simp]
theorem mem_doubleAnnihilator_iff {Y : Submodule ℝ X}
    {Φ : StrongDual ℝ (StrongDual ℝ X)} :
    Φ ∈ doubleAnnihilator Y ↔ ∀ f : StrongDual ℝ X, (∀ y ∈ Y, f y = 0) → Φ f = 0 :=
  Iff.rfl

/-- Definitional unfolding of `doubleAnnihilator`. -/
theorem doubleAnnihilator_def (Y : Submodule ℝ X) :
    (doubleAnnihilator Y : Set (StrongDual ℝ (StrongDual ℝ X))) =
      {Φ | ∀ f : StrongDual ℝ X, (∀ y ∈ Y, f y = 0) → Φ f = 0} := by
  ext Φ; exact mem_doubleAnnihilator_iff

private lemma exists_dual_ge_mul_norm (f : StrongDual ℝ X) {R η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    ∃ x : X, ‖x‖ < R + η ∧ R * ‖f‖ ≤ f x := by
  by_cases hf : f = 0
  · subst hf; exact ⟨0, by simp; linarith, by simp⟩
  · have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf
    let r : ℝ := R + η / 2
    have hr_pos : 0 < r := by dsimp only [r]; linarith
    have hr_lt : r < R + η := by dsimp only [r]; linarith
    have hratio_lt : (R / r) * ‖f‖ < ‖f‖ :=
      mul_lt_of_lt_one_left hfnorm ((div_lt_one hr_pos).mpr (by dsimp only [r]; linarith))
    have hex_u : ∃ u : X, ‖u‖ ≤ 1 ∧ (R / r) * ‖f‖ < ‖f u‖ := by
      by_contra hnone; push Not at hnone
      have hle : ‖f‖ ≤ (R / r) * ‖f‖ := by
        refine f.opNorm_le_bound (by positivity) fun x ↦ ?_
        by_cases hx : x = 0
        · simp [hx]
        · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
          have hu1 : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne']
          have h1 := hnone (‖x‖⁻¹ • x) hu1
          calc ‖f x‖ = ‖f (‖x‖ • (‖x‖⁻¹ • x))‖ := by
                rw [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
            _ = ‖x‖ * ‖f (‖x‖⁻¹ • x)‖ := by
                rw [map_smul, norm_smul, Real.norm_of_nonneg hxpos.le]
            _ ≤ ‖x‖ * ((R / r) * ‖f‖) := mul_le_mul_of_nonneg_left h1 hxpos.le
            _ = (R / r) * ‖f‖ * ‖x‖ := mul_comm _ _
      linarith
    obtain ⟨u, hu_norm, hu_lt⟩ := hex_u
    rw [Real.norm_eq_abs] at hu_lt
    by_cases hfu : 0 ≤ f u
    · rw [abs_of_nonneg hfu] at hu_lt
      refine ⟨r • u, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
        exact (mul_le_of_le_one_right hr_pos.le hu_norm).trans_lt hr_lt
      · rw [map_smul, smul_eq_mul]
        have hmul := mul_le_mul_of_nonneg_left hu_lt.le hr_pos.le
        rwa [← mul_assoc, mul_div_cancel₀ _ hr_pos.ne'] at hmul
    · push Not at hfu
      rw [abs_of_neg hfu] at hu_lt
      refine ⟨(-r) • u, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hr_pos.le]
        exact (mul_le_of_le_one_right hr_pos.le hu_norm).trans_lt hr_lt
      · rw [map_smul, smul_eq_mul]
        have hmul := mul_le_mul_of_nonneg_left hu_lt.le hr_pos.le
        rw [← mul_assoc, mul_div_cancel₀ _ hr_pos.ne'] at hmul
        linarith

/-- Theorem 2.16 (`main.tex:394-396`): if `(X^{**}, Y^{\perp\perp}, ℱ(X^{**}))` exhibits
property-$(R_1)$, then `(X, Y, ℱ(X))` exhibits property-$(R_1)$. -/
theorem hasPropertyR1_of_doubleAnnihilator (Y : Submodule ℝ X)
    (hR1 : HasPropertyR1 (StrongDual ℝ (StrongDual ℝ X))
      (doubleAnnihilator Y : Set (StrongDual ℝ (StrongDual ℝ X)))
      (finiteSets (StrongDual ℝ (StrongDual ℝ X)))) :
    HasPropertyR1 X (Y : Set X) (finiteSets X) := by
  classical
  intro v hv F hF r₁ r₂ hr₁ hr₂ hle hinter ε hε
  obtain ⟨hFne, hFfin⟩ := hF
  have : Fintype F := hFfin.fintype
  let ι : X →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X) := NormedSpace.inclusionInDoubleDualLi ℝ
  have hiso : ∀ a b : X, ‖ι a - ι b‖ = ‖a - b‖ := fun a b ↦ by
    rw [← ι.map_sub, ι.norm_map]
  have hF_dd : ι '' F ∈ finiteSets (StrongDual ℝ (StrongDual ℝ X)) := ⟨hFne.image _, hFfin.image _⟩
  obtain ⟨y₀, hy₀S, hy₀Y⟩ := hinter
  obtain ⟨Φ, ⟨hΦY, hΦball⟩, hΦS⟩ := hR1 (ι v) (fun f hf ↦ hf v hv) (ι '' F) hF_dd r₁ r₂
    hr₁ hr₂ ((chebyshevRadius_image_eq_of_isometry ι hiso v F).trans_le hle)
    ⟨ι y₀, (chebyshevRadius_image_eq_of_isometry ι hiso y₀ F).trans_le hy₀S,
      fun f hf ↦ hf y₀ hy₀Y⟩
    (ε / 2) (half_pos hε)
  rw [mem_closedBall, dist_eq_norm] at hΦball
  let diag : X → BidualProdSpace X F := fun y ↦ WithLp.toLp ∞ (y, WithLp.toLp ∞ fun _ : F ↦ y)
  let U : Set (BidualProdSpace X F) :=
    {p | ‖p.fst - v‖ < r₁ + ε ∧ ∀ b : F, ‖p.snd b - b.1‖ < r₂ + ε}
  let D : Set (BidualProdSpace X F) := {p | ∃ y ∈ Y, p = diag y}
  by_cases hnotdisj : ¬ Disjoint U D
  · rw [Set.not_disjoint_iff] at hnotdisj
    obtain ⟨p, hpU, y, hyY, rfl⟩ := hnotdisj
    refine ⟨y, ⟨hyY, mem_closedBall.mpr (by rw [dist_eq_norm]; exact hpU.1.le)⟩,
      (chebyshevRadius_le_iff hFne hFfin.isBounded).mpr fun b hb ↦ (hpU.2 ⟨b, hb⟩).le⟩
  · push Not at hnotdisj
    have hU_open : IsOpen U := by
      have h1 : IsOpen {p : BidualProdSpace X F | ‖p.fst - v‖ < r₁ + ε} :=
        isOpen_lt
          (Continuous.sub (WithLp.continuous_fst ∞ X (PiLp ∞ fun _ : F ↦ X))
            continuous_const).norm continuous_const
      have h2 : IsOpen (⋂ b : F, {p : BidualProdSpace X F | ‖p.snd b - b.1‖ < r₂ + ε}) :=
        isOpen_iInter_of_finite fun b ↦
          isOpen_lt (Continuous.sub
            (Continuous.comp (PiLp.continuous_apply ∞ (fun _ : F ↦ X) b)
              (WithLp.continuous_snd ∞ X (PiLp ∞ fun _ : F ↦ X)))
            continuous_const).norm continuous_const
      convert h1.inter h2 using 1; ext p; simp [U]
    have hU_conv : Convex ℝ U := by
      intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      refine ⟨?_, fun c ↦ ?_⟩
      · have hdiff : (a • p₁ + b • p₂).fst - v = a • (p₁.fst - v) + b • (p₂.fst - v) := by
          rw [WithLp.add_fst, WithLp.smul_fst, WithLp.smul_fst]
          calc a • p₁.fst + b • p₂.fst - v
            _ = a • p₁.fst + b • p₂.fst - (a + b) • v := by rw [hab, one_smul]
            _ = a • p₁.fst - a • v + (b • p₂.fst - b • v) := by rw [add_smul]; abel
            _ = a • (p₁.fst - v) + b • (p₂.fst - v) := by rw [smul_sub, smul_sub]
        rw [hdiff]
        calc ‖a • (p₁.fst - v) + b • (p₂.fst - v)‖
          _ ≤ a * ‖p₁.fst - v‖ + b * ‖p₂.fst - v‖ := (norm_add_le _ _).trans_eq (by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
          _ < a * (r₁ + ε) + b * (r₁ + ε) := by
              rcases eq_or_lt_of_le ha with rfl | ha'
              · rw [zero_add] at hab; subst hab; simp [hp₂.1]
              · rcases eq_or_lt_of_le hb with rfl | hb'
                · rw [add_zero] at hab; subst hab; simp [hp₁.1]
                · exact add_lt_add (mul_lt_mul_of_pos_left hp₁.1 ha')
                    (mul_lt_mul_of_pos_left hp₂.1 hb')
          _ = r₁ + ε := by rw [← add_mul, hab, one_mul]
      · have hdiff : (a • p₁ + b • p₂).snd c - c.1 =
            a • (p₁.snd c - c.1) + b • (p₂.snd c - c.1) := by
          rw [WithLp.add_snd, WithLp.smul_snd, WithLp.smul_snd, PiLp.add_apply, PiLp.smul_apply,
            PiLp.smul_apply]
          calc a • p₁.snd c + b • p₂.snd c - c.1
            _ = a • p₁.snd c + b • p₂.snd c - (a + b) • c.1 := by rw [hab, one_smul]
            _ = a • p₁.snd c - a • c.1 + (b • p₂.snd c - b • c.1) := by rw [add_smul]; abel
            _ = a • (p₁.snd c - c.1) + b • (p₂.snd c - c.1) := by rw [smul_sub, smul_sub]
        rw [hdiff]
        calc ‖a • (p₁.snd c - c.1) + b • (p₂.snd c - c.1)‖
          _ ≤ a * ‖p₁.snd c - c.1‖ + b * ‖p₂.snd c - c.1‖ := (norm_add_le _ _).trans_eq (by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
          _ < a * (r₂ + ε) + b * (r₂ + ε) := by
              rcases eq_or_lt_of_le ha with rfl | ha'
              · rw [zero_add] at hab; subst hab; simp [hp₂.2 c]
              · rcases eq_or_lt_of_le hb with rfl | hb'
                · rw [add_zero] at hab; subst hab; simp [hp₁.2 c]
                · exact add_lt_add (mul_lt_mul_of_pos_left (hp₁.2 c) ha')
                    (mul_lt_mul_of_pos_left (hp₂.2 c) hb')
          _ = r₂ + ε := by rw [← add_mul, hab, one_mul]
    have hD_conv : Convex ℝ D := by
      rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ a b _ _ _
      refine ⟨a • y₁ + b • y₂, Y.add_mem (Y.smul_mem a hy₁) (Y.smul_mem b hy₂), ?_⟩
      apply WithLp.ofLp_injective ∞; ext <;> simp [diag]
    obtain ⟨L, u, hLU, hLD⟩ := geometric_hahn_banach_open hU_conv hU_open hD_conv hnotdisj
    have hu_le : u ≤ 0 := by
      have h0 := hLD 0 ⟨0, Y.zero_mem, by apply WithLp.ofLp_injective ∞; ext <;> simp [diag]⟩
      simpa using h0
    have hL_vanish : ∀ y ∈ Y, L (diag y) = 0 := by
      intro y hy
      have hscale : ∀ t : ℝ, diag (t • y) = t • diag y := fun t ↦ by
        apply WithLp.ofLp_injective ∞; ext <;> simp [diag]
      refine le_antisymm ?_ ?_
      · by_contra hgt; push Not at hgt
        have hbound := hLD _ ⟨((u - 1) / L (diag y)) • y, Y.smul_mem _ hy, rfl⟩
        rw [hscale, map_smul, smul_eq_mul, div_mul_cancel₀ _ hgt.ne'] at hbound; linarith
      · by_contra hlt'; push Not at hlt'
        have hbound := hLD _ ⟨((u - 1) / L (diag y)) • y, Y.smul_mem _ hy, rfl⟩
        rw [hscale, map_smul, smul_eq_mul, div_mul_cancel₀ _ hlt'.ne] at hbound; linarith
    let f₀ : StrongDual ℝ X := L.comp (bidualProdInl F)
    let fb : F → StrongDual ℝ X := fun b ↦ L.comp (bidualProdInrSingle b)
    have hsum_inr : ∀ (s : Finset F) (g : F → X),
        (∑ b ∈ s, bidualProdInrSingle b (g b)) =
          WithLp.toLp ∞ (0, WithLp.toLp ∞ fun i : F ↦ if i ∈ s then g i else 0) := by
      intro s g
      induction s using Finset.induction with
      | empty =>
        apply WithLp.ofLp_injective ∞; ext <;> simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ih]
        apply WithLp.ofLp_injective ∞
        ext i
        · simp [bidualProdInrSingle]
        · simp only [bidualProdInrSingle, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
            AddHom.coe_mk, WithLp.ofLp_add, Finset.mem_insert]
          by_cases hia : i = a
          · subst hia; simp [ha]
          · simp [hia]
    have hL_decomp : ∀ p : BidualProdSpace X F, L p = f₀ p.fst + ∑ b : F, fb b (p.snd b) := by
      intro p
      have hp_eq : p = bidualProdInl F p.fst + ∑ b : F, bidualProdInrSingle b (p.snd b) := by
        rw [hsum_inr]
        apply WithLp.ofLp_injective ∞
        ext <;> simp [bidualProdInl]
      conv_lhs => rw [hp_eq]
      rw [map_add, map_sum]; rfl
    have hg_ann : ∀ y ∈ Y, (f₀ + ∑ b : F, fb b) y = 0 := fun y hy ↦ by
      have h1 := hL_vanish y hy
      rw [hL_decomp] at h1
      simpa [diag, add_apply, sum_apply] using h1
    have hΦ_zero : Φ f₀ + ∑ b : F, Φ (fb b) = 0 := by
      have h0 := hΦY (f₀ + ∑ b : F, fb b) hg_ann
      rwa [map_add, map_sum] at h0
    obtain ⟨x₀, hx₀_norm, hx₀_val⟩ :=
      exists_dual_ge_mul_norm f₀ (by positivity : 0 < r₁ + ε / 2) (half_pos hε)
    have hex_xb : ∀ b : F, ∃ x : X, ‖x‖ < r₂ + ε ∧ (r₂ + ε / 2) * ‖fb b‖ ≤ fb b x := fun b ↦
      let ⟨x, hx1, hx2⟩ :=
        exists_dual_ge_mul_norm (fb b) (by positivity : 0 < r₂ + ε / 2) (half_pos hε)
      ⟨x, by linarith, hx2⟩
    choose xb hxb_norm hxb_val using hex_xb
    let p_test : BidualProdSpace X F :=
      WithLp.toLp ∞ (v + x₀, WithLp.toLp ∞ fun b : F ↦ b.1 + xb b)
    have hp_test_U : p_test ∈ U := ⟨by simpa [p_test] using (by linarith : ‖x₀‖ < r₁ + ε),
      fun b ↦ by simpa [p_test] using hxb_norm b⟩
    have hL_lt_zero : L p_test < 0 := (hLU p_test hp_test_U).trans_le hu_le
    have h_ineq₀ : 0 ≤ -(Φ - ι v) f₀ + f₀ x₀ := by
      have h1 := (le_abs_self _).trans ((Φ - ι v).le_opNorm f₀)
      have h2 := mul_le_mul_of_nonneg_right hΦball (norm_nonneg f₀)
      linarith
    have h_ineqb : ∀ b : F, 0 ≤ -(Φ - ι b.1) (fb b) + fb b (xb b) := fun b ↦ by
      have hb_rad : ‖Φ - ι b.1‖ ≤ r₂ + ε / 2 :=
        (chebyshevRadius_le_iff hF_dd.1 hF_dd.2.isBounded).mp hΦS (ι b.1) ⟨b.1, b.2, rfl⟩
      have h1 := (le_abs_self _).trans ((Φ - ι b.1).le_opNorm (fb b))
      have h2 := mul_le_mul_of_nonneg_right hb_rad (norm_nonneg (fb b))
      linarith [hxb_val b]
    have hL_ge_zero : 0 ≤ L p_test := by
      rw [hL_decomp]
      simp only [p_test, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.toLp_apply, map_add]
      rw [Finset.sum_add_distrib]
      have hι_eval : ∀ (x : X) (f : StrongDual ℝ X), (ι x) f = f x := fun _ _ ↦ rfl
      have hsub₀ : f₀ v = Φ f₀ - (Φ - ι v) f₀ := by
        rw [sub_apply, hι_eval]; ring
      have hsubb : (∑ b : F, fb b b.1) =
          (∑ b : F, Φ (fb b)) - ∑ b : F, (Φ - ι b.1) (fb b) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [sub_apply, hι_eval]; ring
      have hsum_nonneg : 0 ≤ (∑ b : F, -(Φ - ι b.1) (fb b)) + ∑ b : F, fb b (xb b) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_nonneg fun b _ ↦ h_ineqb b
      have hsum_neg : (∑ b : F, -(Φ - ι b.1) (fb b)) = -∑ b : F, (Φ - ι b.1) (fb b) := by
        simp
      calc (0 : ℝ)
        _ = Φ f₀ + ∑ b : F, Φ (fb b) := hΦ_zero.symm
        _ ≤ (Φ f₀ + ∑ b : F, Φ (fb b)) + (-(Φ - ι v) f₀ + f₀ x₀) +
              ((∑ b : F, -(Φ - ι b.1) (fb b)) + ∑ b : F, fb b (xb b)) := by linarith
        _ = f₀ v + f₀ x₀ + ((∑ b : F, fb b b.1) + ∑ b : F, fb b (xb b)) := by
              rw [hsub₀, hsubb, hsum_neg]; ring
    linarith

end BidualDescent

end Papers.arxiv_2207_09623
