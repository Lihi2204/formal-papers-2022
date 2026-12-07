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

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Relative Chebyshev Centers, Property-$(R_1)$, and Strong Property-$(R_1)$

This module formalizes the foundational definitions and Section 1 characterizations of
Syamantak Das and Tanmoy Paul, *On property-$(R_1)$ and relative Chebyshev centers in Banach
spaces-II* (`arXiv:2207.09623v2`), including relative Chebyshev radii and centers,
$\delta$-approximate centers, ball intersection sets, the restricted center property (`rcp`),
property-$(R_1)$, strong property-$(R_1)$, property-$(P_1)$, and locally constrained subspaces.

## Main declarations

* `Papers.arxiv_2207_09623.chebyshevRadius`, `Papers.arxiv_2207_09623.relChebyshevRadius`,
  `Papers.arxiv_2207_09623.relChebyshevCenter`,
  `Papers.arxiv_2207_09623.approxRelChebyshevCenter`,
  `Papers.arxiv_2207_09623.ballIntersectionSet`: relative Chebyshev radius, center,
  $\delta$-center, and ball-intersection sets.
* `Papers.arxiv_2207_09623.closedBoundedSets`, `Papers.arxiv_2207_09623.closedConvexSets`,
  `Papers.arxiv_2207_09623.compactSets`, `Papers.arxiv_2207_09623.finiteSets`: canonical
  families $\mathcal{B}(X)$, $\mathcal{C}(X)$, $\mathcal{K}(X)$, and $\mathcal{F}(X)$ of nonempty
  subsets of a normed space.
* `Papers.arxiv_2207_09623.HasRestrictedCenterProperty`,
  `Papers.arxiv_2207_09623.HasPropertyR1`, `Papers.arxiv_2207_09623.HasStrongPropertyR1`,
  `Papers.arxiv_2207_09623.HasPropertyP1`, `Papers.arxiv_2207_09623.IsLocallyConstrainedVia`:
  core geometric approximation properties.
* `Papers.arxiv_2207_09623.hasPropertyR1_iff_strict`,
  `Papers.arxiv_2207_09623.HasPropertyR1.hasRestrictedCenterProperty`,
  `Papers.arxiv_2207_09623.hasPropertyR1_iff_infDist`,
  `Papers.arxiv_2207_09623.hasStrongPropertyR1_iff_exists_center`,
  `Papers.arxiv_2207_09623.hasStrongPropertyR1_tfae`,
  `Papers.arxiv_2207_09623.hasPropertyR1_iff_zero`,
  `Papers.arxiv_2207_09623.hasStrongPropertyR1_iff_zero`: Section 1 characterizations of
  property-$(R_1)$ and strong property-$(R_1)$.

## Source correspondence

* Section 1.1 Notation (`main.tex:98-112`) — `chebyshevRadius`, `relChebyshevRadius`,
  `relChebyshevCenter`, `approxRelChebyshevCenter`, `ballIntersectionSet`.
* Restricted center property (`main.tex:115`) — `HasRestrictedCenterProperty`.
* Definition 1.1 (`\label{D2}`, `main.tex:122-127`) — `HasPropertyR1`.
* Strict inequality equivalence (`main.tex:129-131`) — `hasPropertyR1_iff_strict`.
* Theorem 1.2 (`main.tex:138-141`) — `hasPropertyR1_iff_infDist`.
* Definition 1.3 (`\label{D3}`, `main.tex:145-150`) — `HasStrongPropertyR1`.
* Theorem 1.4 (`\label{t01}`, `main.tex:154-161`) — `hasStrongPropertyR1_iff_exists_center`,
  `hasStrongPropertyR1_tfae`; reduction to $v = 0$ (`main.tex:162`) — `hasPropertyR1_iff_zero`,
  `hasPropertyR1_iff_infDist_zero`, `hasStrongPropertyR1_iff_zero`,
  `hasStrongPropertyR1_iff_exists_center_zero`.
* Definition 2.4 (`main.tex:219-221`) — `HasPropertyP1`.
* Definition 5.1 (`\label{D51}`, `main.tex:671-673`) — `IsLocallyConstrainedVia`,
  `isLocallyConstrainedVia_def`.

## Formalization notes

* Theorem 1.4 (`\label{t01}`, `main.tex:154-161`, `arXiv:2207.09623v2`) omits invariance
  assumptions on `ℱ`: `(b) → (a)` fails in general when `ℱ` is not closed under translation by `V`
  and positive scalar multiplication (refuted in `ErrataCounterexamples.lean`,
  `theorem_1_4_counterexample`). `hasStrongPropertyR1_tfae` formalizes the repaired equivalence
  under those invariance hypotheses; see `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Metric Set Bornology Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2207_09623

section NotationAndFamilies

variable {X : Type*} [SeminormedAddCommGroup X]

/-- The Chebyshev radius $r(x, B) = \sup \{\|x - b\| : b \in B\}$ of a subset `B` from `x`. -/
noncomputable def chebyshevRadius (x : X) (B : Set X) : ℝ :=
  sSup ((fun b ↦ ‖x - b‖) '' B)

/-- Explicit equational unfolding of `chebyshevRadius`. -/
lemma chebyshevRadius_def (x : X) (B : Set X) :
    chebyshevRadius x B = sSup ((fun b ↦ ‖x - b‖) '' B) :=
  rfl

/-- The relative Chebyshev radius $\mathrm{rad}_V(B) = \inf \{r(x, B) : x \in V\}$ of `B` with
respect to `V`. -/
noncomputable def relChebyshevRadius (V B : Set X) : ℝ :=
  sInf ((fun x ↦ chebyshevRadius x B) '' V)

/-- Explicit equational unfolding of `relChebyshevRadius`. -/
lemma relChebyshevRadius_def (V B : Set X) :
    relChebyshevRadius V B = sInf ((fun x ↦ chebyshevRadius x B) '' V) :=
  rfl

/-- The set of relative Chebyshev centers $\mathrm{Cent}_V(B) = \{v \in V : r(v, B) =
\mathrm{rad}_V(B)\}$. -/
noncomputable def relChebyshevCenter (V B : Set X) : Set X :=
  {v ∈ V | chebyshevRadius v B = relChebyshevRadius V B}

/-- Explicit equational unfolding of `relChebyshevCenter`. -/
lemma relChebyshevCenter_def (V B : Set X) :
    relChebyshevCenter V B = {v ∈ V | chebyshevRadius v B = relChebyshevRadius V B} :=
  rfl

/-- The $\delta$-approximate relative Chebyshev center set
$\delta\text{-}\mathrm{Cent}_V(B) = \{v \in V : r(v, B) \le \mathrm{rad}_V(B) + \delta\}$. -/
noncomputable def approxRelChebyshevCenter (V B : Set X) (δ : ℝ) : Set X :=
  {v ∈ V | chebyshevRadius v B ≤ relChebyshevRadius V B + δ}

/-- Explicit equational unfolding of `approxRelChebyshevCenter`. -/
lemma approxRelChebyshevCenter_def (V B : Set X) (δ : ℝ) :
    approxRelChebyshevCenter V B δ = {v ∈ V | chebyshevRadius v B ≤ relChebyshevRadius V B + δ} :=
  rfl

/-- The ball-intersection set $S_\eta(B) = \{x \in X : r(x, B) \le \eta\}$. -/
noncomputable def ballIntersectionSet (B : Set X) (η : ℝ) : Set X :=
  {x : X | chebyshevRadius x B ≤ η}

/-- Explicit equational unfolding of `ballIntersectionSet`. -/
lemma ballIntersectionSet_def (B : Set X) (η : ℝ) :
    ballIntersectionSet B η = {x : X | chebyshevRadius x B ≤ η} :=
  rfl

variable (X)

/-- The family $\mathcal{B}(X)$ of nonempty closed bounded subsets of `X`. -/
def closedBoundedSets : Set (Set X) :=
  {B : Set X | B.Nonempty ∧ IsClosed B ∧ IsBounded B}

/-- The family $\mathcal{C}(X)$ of nonempty closed convex subsets of `X`. -/
def closedConvexSets [NormedSpace ℝ X] : Set (Set X) :=
  {V : Set X | V.Nonempty ∧ IsClosed V ∧ Convex ℝ V}

/-- The family $\mathcal{K}(X)$ of nonempty compact subsets of `X`. -/
def compactSets : Set (Set X) :=
  {K : Set X | K.Nonempty ∧ IsCompact K}

/-- The family $\mathcal{F}(X)$ of nonempty finite subsets of `X`. -/
def finiteSets : Set (Set X) :=
  {F : Set X | F.Nonempty ∧ F.Finite}

end NotationAndFamilies

section CoreProperties

variable (X : Type*) [SeminormedAddCommGroup X]

/-- A triplet `(X, V, ℱ)` exhibits the *restricted center property* (`rcp`) if every `F ∈ ℱ`
admits at least one relative Chebyshev center in `V`. -/
def HasRestrictedCenterProperty (V : Set X) (ℱ : Set (Set X)) : Prop :=
  ∀ F ∈ ℱ, (relChebyshevCenter V F).Nonempty

/-- Explicit equational unfolding of `HasRestrictedCenterProperty`. -/
lemma hasRestrictedCenterProperty_def (V : Set X) (ℱ : Set (Set X)) :
    HasRestrictedCenterProperty X V ℱ = ∀ F ∈ ℱ, (relChebyshevCenter V F).Nonempty :=
  rfl

/-- Definition 1.1 (`\label{D2}`): `(X, V, ℱ)` exhibits *property-$(R_1)$* if for all `v ∈ V`,
`F ∈ ℱ`, and `r₁, r₂ > 0`, `r(v, F) ≤ r₁ + r₂` and `(S_{r₂}(F) ∩ V).Nonempty` imply
`(V ∩ closedBall v (r₁ + ε) ∩ S_{r₂ + ε}(F)).Nonempty` for all `ε > 0`. -/
def HasPropertyR1 (V : Set X) (ℱ : Set (Set X)) : Prop :=
  ∀ v ∈ V, ∀ F ∈ ℱ, ∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
    chebyshevRadius v F ≤ r₁ + r₂ →
    (ballIntersectionSet F r₂ ∩ V).Nonempty →
    ∀ ε : ℝ, 0 < ε →
      (V ∩ closedBall v (r₁ + ε) ∩ ballIntersectionSet F (r₂ + ε)).Nonempty

/-- Explicit equational unfolding of `HasPropertyR1`. -/
lemma hasPropertyR1_def (V : Set X) (ℱ : Set (Set X)) :
    HasPropertyR1 X V ℱ =
      (∀ v ∈ V, ∀ F ∈ ℱ, ∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
        chebyshevRadius v F ≤ r₁ + r₂ →
        (ballIntersectionSet F r₂ ∩ V).Nonempty →
        ∀ ε : ℝ, 0 < ε →
          (V ∩ closedBall v (r₁ + ε) ∩ ballIntersectionSet F (r₂ + ε)).Nonempty) :=
  rfl

/-- Definition 1.3 (`\label{D3}`): `(X, V, ℱ)` exhibits *strong property-$(R_1)$* if for all
`v ∈ V`, `F ∈ ℱ`, and `r₁, r₂ > 0`, `r(v, F) ≤ r₁ + r₂` and `(S_{r₂}(F) ∩ V).Nonempty` imply
`(V ∩ closedBall v r₁ ∩ S_{r₂}(F)).Nonempty`. -/
def HasStrongPropertyR1 (V : Set X) (ℱ : Set (Set X)) : Prop :=
  ∀ v ∈ V, ∀ F ∈ ℱ, ∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
    chebyshevRadius v F ≤ r₁ + r₂ →
    (ballIntersectionSet F r₂ ∩ V).Nonempty →
    (V ∩ closedBall v r₁ ∩ ballIntersectionSet F r₂).Nonempty

/-- Explicit equational unfolding of `HasStrongPropertyR1`. -/
lemma hasStrongPropertyR1_def (V : Set X) (ℱ : Set (Set X)) :
    HasStrongPropertyR1 X V ℱ =
      (∀ v ∈ V, ∀ F ∈ ℱ, ∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
        chebyshevRadius v F ≤ r₁ + r₂ →
        (ballIntersectionSet F r₂ ∩ V).Nonempty →
        (V ∩ closedBall v r₁ ∩ ballIntersectionSet F r₂).Nonempty) :=
  rfl

/-- Definition 2.4: `(X, V, ℱ)` exhibits *property-$(P_1)$* if for every `ε > 0` and `F ∈ ℱ`
there exists `δ > 0` such that `δ-Cent_V(F) ⊆ Cent_V(F) + ε B_X`. -/
def HasPropertyP1 (V : Set X) (ℱ : Set (Set X)) : Prop :=
  ∀ F ∈ ℱ, ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧
      approxRelChebyshevCenter V F δ ⊆ relChebyshevCenter V F + closedBall (0 : X) ε

/-- Explicit equational unfolding of `HasPropertyP1`. -/
lemma hasPropertyP1_def (V : Set X) (ℱ : Set (Set X)) :
    HasPropertyP1 X V ℱ =
      (∀ F ∈ ℱ, ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧
          approxRelChebyshevCenter V F δ ⊆ relChebyshevCenter V F + closedBall (0 : X) ε) :=
  rfl

/-- Definition 5.1 (`\label{D51}`): for closed subspaces `Z₁, Y ≤ X`, `Z₂ = Z₁ ⊓ Y` is *locally
constrained with respect to `Z₁` via `Y`* if for every `z ∈ Z₁` there exist contractive linear
projections `P` from `span {z} ⊔ (Z₁ ⊓ Y)` onto `Z₁ ⊓ Y` and `Q` from `span {z} ⊔ Y` onto `Y`
such that `(P ⟨z, _⟩ : X) = (Q ⟨z, _⟩ : X)`. -/
def IsLocallyConstrainedVia [NormedSpace ℝ X] (Z₁ Y : Submodule ℝ X) : Prop :=
  ∀ z : Z₁,
    let Z₂ : Submodule ℝ X := Z₁ ⊓ Y
    let E₂ : Submodule ℝ X := Submodule.span ℝ ({(z : X)} : Set X) ⊔ Z₂
    let EY : Submodule ℝ X := Submodule.span ℝ ({(z : X)} : Set X) ⊔ Y
    ∃ (P : E₂ →L[ℝ] Z₂) (Q : EY →L[ℝ] Y),
      (∀ w : E₂, (w : X) ∈ Z₂ → (P w : X) = w) ∧
      ‖P‖ ≤ 1 ∧
      (∀ w : EY, (w : X) ∈ Y → (Q w : X) = w) ∧
      ‖Q‖ ≤ 1 ∧
      (P ⟨z, Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)⟩ : X) =
        (Q ⟨z, Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)⟩ : X)

/-- Explicit equational unfolding of `IsLocallyConstrainedVia`. -/
lemma isLocallyConstrainedVia_def [NormedSpace ℝ X] (Z₁ Y : Submodule ℝ X) :
    IsLocallyConstrainedVia X Z₁ Y =
      (∀ z : Z₁,
        let Z₂ : Submodule ℝ X := Z₁ ⊓ Y
        let E₂ : Submodule ℝ X := Submodule.span ℝ ({(z : X)} : Set X) ⊔ Z₂
        let EY : Submodule ℝ X := Submodule.span ℝ ({(z : X)} : Set X) ⊔ Y
        ∃ (P : E₂ →L[ℝ] Z₂) (Q : EY →L[ℝ] Y),
          (∀ w : E₂, (w : X) ∈ Z₂ → (P w : X) = w) ∧
          ‖P‖ ≤ 1 ∧
          (∀ w : EY, (w : X) ∈ Y → (Q w : X) = w) ∧
          ‖Q‖ ≤ 1 ∧
          (P ⟨z, Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)⟩ : X) =
            (Q ⟨z, Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)⟩ : X)) :=
  rfl

end CoreProperties

section RadiusAPI

variable {X : Type*} [SeminormedAddCommGroup X]

lemma bddAbove_image_norm_sub (x : X) {B : Set X} (hB : IsBounded B) :
    BddAbove ((fun b ↦ ‖x - b‖) '' B) := by
  obtain ⟨C, hC⟩ := hB.subset_closedBall 0
  refine ⟨‖x‖ + C, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  have hb' : ‖b‖ ≤ C := by
    simpa only [mem_closedBall_zero_iff] using hC hb
  calc ‖x - b‖
    _ ≤ ‖x‖ + ‖b‖ := norm_sub_le x b
    _ ≤ ‖x‖ + C := add_le_add_right hb' _

lemma norm_sub_le_chebyshevRadius {x b : X} {B : Set X} (hB : IsBounded B) (hb : b ∈ B) :
    ‖x - b‖ ≤ chebyshevRadius x B :=
  le_csSup (bddAbove_image_norm_sub x hB) ⟨b, hb, rfl⟩

lemma chebyshevRadius_le_iff {x : X} {B : Set X} (hBne : B.Nonempty) (hB : IsBounded B) {r : ℝ} :
    chebyshevRadius x B ≤ r ↔ ∀ b ∈ B, ‖x - b‖ ≤ r := by
  rw [chebyshevRadius_def, csSup_le_iff (bddAbove_image_norm_sub x hB) (hBne.image _)]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

lemma chebyshevRadius_nonneg {x : X} {B : Set X} (hBne : B.Nonempty) (hB : IsBounded B) :
    0 ≤ chebyshevRadius x B := by
  obtain ⟨b, hb⟩ := hBne
  exact (norm_nonneg (x - b)).trans (norm_sub_le_chebyshevRadius hB hb)

@[simp]
lemma chebyshevRadius_singleton (x b : X) :
    chebyshevRadius x {b} = ‖x - b‖ := by
  rw [chebyshevRadius_def, image_singleton, csSup_singleton]

lemma bddBelow_image_chebyshevRadius (V : Set X) {B : Set X} (hBne : B.Nonempty)
    (hB : IsBounded B) :
    BddBelow ((fun x ↦ chebyshevRadius x B) '' V) :=
  ⟨0, by rintro _ ⟨_, -, rfl⟩; exact chebyshevRadius_nonneg hBne hB⟩

lemma relChebyshevRadius_le_chebyshevRadius {V B : Set X} (hBne : B.Nonempty) (hB : IsBounded B)
    {v : X} (hv : v ∈ V) :
    relChebyshevRadius V B ≤ chebyshevRadius v B :=
  csInf_le (bddBelow_image_chebyshevRadius V hBne hB) ⟨v, hv, rfl⟩

lemma le_relChebyshevRadius_iff {V B : Set X} (hVne : V.Nonempty) (hBne : B.Nonempty)
    (hB : IsBounded B) {r : ℝ} :
    r ≤ relChebyshevRadius V B ↔ ∀ v ∈ V, r ≤ chebyshevRadius v B := by
  rw [relChebyshevRadius_def,
    le_csInf_iff (bddBelow_image_chebyshevRadius V hBne hB) (hVne.image _)]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

lemma relChebyshevRadius_nonneg {V B : Set X} (hVne : V.Nonempty) (hBne : B.Nonempty)
    (hB : IsBounded B) :
    0 ≤ relChebyshevRadius V B :=
  (le_relChebyshevRadius_iff hVne hBne hB).mpr fun _ _ ↦ chebyshevRadius_nonneg hBne hB

lemma relChebyshevRadius_anti_left {V₁ V₂ B : Set X} (hV₁ : V₁.Nonempty) (hsub : V₁ ⊆ V₂)
    (hBne : B.Nonempty) (hB : IsBounded B) :
    relChebyshevRadius V₂ B ≤ relChebyshevRadius V₁ B :=
  (le_relChebyshevRadius_iff hV₁ hBne hB).mpr fun _ hv ↦
    relChebyshevRadius_le_chebyshevRadius hBne hB (hsub hv)

lemma relChebyshevRadius_mono_right {V B₁ B₂ : Set X} (hVne : V.Nonempty) (hB₁ : B₁.Nonempty)
    (hB₂ : IsBounded B₂) (hsub : B₁ ⊆ B₂) :
    relChebyshevRadius V B₁ ≤ relChebyshevRadius V B₂ := by
  refine (le_relChebyshevRadius_iff hVne (hB₁.mono hsub) hB₂).mpr fun v hv ↦ ?_
  refine (relChebyshevRadius_le_chebyshevRadius hB₁ (hB₂.subset hsub) hv).trans ?_
  exact (chebyshevRadius_le_iff hB₁ (hB₂.subset hsub)).mpr fun b hb ↦
    norm_sub_le_chebyshevRadius hB₂ (hsub hb)

lemma exists_mem_approxRelChebyshevCenter {V B : Set X} (hVne : V.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    (approxRelChebyshevCenter V B δ).Nonempty := by
  have hlt : relChebyshevRadius V B < relChebyshevRadius V B + δ := by linarith
  obtain ⟨_, ⟨v, hv, rfl⟩, hvr⟩ := exists_lt_of_csInf_lt (hVne.image _) hlt
  exact ⟨v, hv, hvr.le⟩

/-- Ball-intersection characterization of `ballIntersectionSet` (Notation 1(6)). -/
lemma ballIntersectionSet_eq_iInter {B : Set X} (hBne : B.Nonempty) (hB : IsBounded B) (η : ℝ) :
    ballIntersectionSet B η = ⋂ b ∈ B, closedBall b η := by
  ext x
  simp only [ballIntersectionSet_def, mem_ofPred_eq, chebyshevRadius_le_iff hBne hB, mem_iInter,
    mem_closedBall, dist_eq_norm]

/-- Ball-intersection characterization of `relChebyshevCenter` (`main.tex:108`). -/
lemma relChebyshevCenter_eq_iInter {V B : Set X} (hBne : B.Nonempty) (hB : IsBounded B) :
    relChebyshevCenter V B = V ∩ ⋂ b ∈ B, closedBall b (relChebyshevRadius V B) := by
  ext v
  simp only [relChebyshevCenter_def, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_closedBall,
    dist_eq_norm]
  constructor
  · rintro ⟨hv, hrad⟩
    refine ⟨hv, fun b hb ↦ ?_⟩
    rw [← hrad]
    exact norm_sub_le_chebyshevRadius hB hb
  · rintro ⟨hv, hball⟩
    refine ⟨hv, le_antisymm ((chebyshevRadius_le_iff hBne hB).mpr hball)
      (relChebyshevRadius_le_chebyshevRadius hBne hB hv)⟩

/-- Ball-intersection characterization of `approxRelChebyshevCenter` (`main.tex:110`). -/
lemma approxRelChebyshevCenter_eq_iInter {V B : Set X} (hBne : B.Nonempty) (hB : IsBounded B)
    (δ : ℝ) :
    approxRelChebyshevCenter V B δ =
      V ∩ ⋂ b ∈ B, closedBall b (relChebyshevRadius V B + δ) := by
  ext v
  simp only [approxRelChebyshevCenter_def, mem_ofPred_eq, chebyshevRadius_le_iff hBne hB,
    mem_inter_iff, mem_iInter, mem_closedBall, dist_eq_norm]

lemma isClosed_relChebyshevCenter {V B : Set X} (hV : IsClosed V) (hBne : B.Nonempty)
    (hB : IsBounded B) :
    IsClosed (relChebyshevCenter V B) := by
  rw [relChebyshevCenter_eq_iInter hBne hB]
  exact hV.inter (isClosed_biInter fun _ _ ↦ isClosed_closedBall)

lemma convex_relChebyshevCenter [NormedSpace ℝ X] {V B : Set X} (hV : Convex ℝ V)
    (hBne : B.Nonempty) (hB : IsBounded B) :
    Convex ℝ (relChebyshevCenter V B) := by
  rw [relChebyshevCenter_eq_iInter hBne hB]
  exact hV.inter (convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_closedBall _ _)

lemma abs_chebyshevRadius_sub_le (x y : X) {B : Set X} (hBne : B.Nonempty) (hB : IsBounded B) :
    |chebyshevRadius x B - chebyshevRadius y B| ≤ ‖x - y‖ := by
  rw [abs_sub_le_iff]
  constructor
  · have h1 : chebyshevRadius x B ≤ chebyshevRadius y B + ‖x - y‖ := by
      refine (chebyshevRadius_le_iff hBne hB).mpr fun b hb ↦ ?_
      calc ‖x - b‖
        _ ≤ ‖x - y‖ + ‖y - b‖ := norm_sub_le_norm_sub_add_norm_sub x y b
        _ ≤ ‖x - y‖ + chebyshevRadius y B :=
            add_le_add_right (norm_sub_le_chebyshevRadius hB hb) _
        _ = chebyshevRadius y B + ‖x - y‖ := add_comm _ _
    linarith
  · have h2 : chebyshevRadius y B ≤ chebyshevRadius x B + ‖x - y‖ := by
      refine (chebyshevRadius_le_iff hBne hB).mpr fun b hb ↦ ?_
      calc ‖y - b‖
        _ ≤ ‖y - x‖ + ‖x - b‖ := norm_sub_le_norm_sub_add_norm_sub y x b
        _ = ‖x - y‖ + ‖x - b‖ := by rw [norm_sub_rev]
        _ ≤ ‖x - y‖ + chebyshevRadius x B :=
            add_le_add_right (norm_sub_le_chebyshevRadius hB hb) _
        _ = chebyshevRadius x B + ‖x - y‖ := add_comm _ _
    linarith

lemma chebyshevRadius_le_add_hausdorffDist (x : X) {F₁ F₂ : Set X} (hF₁ne : F₁.Nonempty)
    (hF₁b : IsBounded F₁) (hF₂ne : F₂.Nonempty) (hF₂b : IsBounded F₂) :
    chebyshevRadius x F₁ ≤ chebyshevRadius x F₂ + hausdorffDist F₁ F₂ := by
  refine (chebyshevRadius_le_iff hF₁ne hF₁b).mpr fun b₁ hb₁ ↦ ?_
  have hfin : hausdorffEDist F₁ F₂ ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hF₁ne hF₂ne hF₁b hF₂b
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨b₂, hb₂, hb₁₂⟩ :=
    exists_dist_lt_of_hausdorffDist_lt hb₁ (lt_add_of_pos_right _ hε) hfin
  rw [dist_eq_norm] at hb₁₂
  calc ‖x - b₁‖
    _ ≤ ‖x - b₂‖ + ‖b₂ - b₁‖ := norm_sub_le_norm_sub_add_norm_sub x b₂ b₁
    _ = ‖x - b₂‖ + ‖b₁ - b₂‖ := by rw [norm_sub_rev b₂ b₁]
    _ ≤ chebyshevRadius x F₂ + (hausdorffDist F₁ F₂ + ε) :=
        add_le_add (norm_sub_le_chebyshevRadius hF₂b hb₂) hb₁₂.le
    _ = chebyshevRadius x F₂ + hausdorffDist F₁ F₂ + ε := by ring

lemma abs_chebyshevRadius_sub_le_hausdorffDist (x : X) {F₁ F₂ : Set X} (hF₁ne : F₁.Nonempty)
    (hF₁b : IsBounded F₁) (hF₂ne : F₂.Nonempty) (hF₂b : IsBounded F₂) :
    |chebyshevRadius x F₁ - chebyshevRadius x F₂| ≤ hausdorffDist F₁ F₂ := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [chebyshevRadius_le_add_hausdorffDist x hF₁ne hF₁b hF₂ne hF₂b]
  · rw [hausdorffDist_comm]
    linarith [chebyshevRadius_le_add_hausdorffDist x hF₂ne hF₂b hF₁ne hF₁b]

lemma relChebyshevRadius_le_add_hausdorffDist {V F₁ F₂ : Set X} (hVne : V.Nonempty)
    (hF₁ne : F₁.Nonempty) (hF₁b : IsBounded F₁) (hF₂ne : F₂.Nonempty) (hF₂b : IsBounded F₂) :
    relChebyshevRadius V F₁ ≤ relChebyshevRadius V F₂ + hausdorffDist F₁ F₂ := by
  have hle : relChebyshevRadius V F₁ - hausdorffDist F₁ F₂ ≤ relChebyshevRadius V F₂ := by
    refine (le_relChebyshevRadius_iff hVne hF₂ne hF₂b).mpr fun v hv ↦ ?_
    have h1 := relChebyshevRadius_le_chebyshevRadius hF₁ne hF₁b hv
    have h2 := chebyshevRadius_le_add_hausdorffDist v hF₁ne hF₁b hF₂ne hF₂b
    linarith
  linarith

lemma abs_relChebyshevRadius_sub_le_hausdorffDist {V F₁ F₂ : Set X} (hVne : V.Nonempty)
    (hF₁ne : F₁.Nonempty) (hF₁b : IsBounded F₁) (hF₂ne : F₂.Nonempty) (hF₂b : IsBounded F₂) :
    |relChebyshevRadius V F₁ - relChebyshevRadius V F₂| ≤ hausdorffDist F₁ F₂ := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [relChebyshevRadius_le_add_hausdorffDist hVne hF₁ne hF₁b hF₂ne hF₂b]
  · rw [hausdorffDist_comm]
    linarith [relChebyshevRadius_le_add_hausdorffDist hVne hF₂ne hF₂b hF₁ne hF₁b]

end RadiusAPI

section SectionOneCharacterizations

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma chebyshevRadius_convex_combo_le {F : Set X} (hFne : F.Nonempty) (hFb : IsBounded F)
    (x y : X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    chebyshevRadius (t • x + (1 - t) • y) F ≤
      t * chebyshevRadius x F + (1 - t) * chebyshevRadius y F := by
  refine (chebyshevRadius_le_iff hFne hFb).mpr fun b hb ↦ ?_
  have hsub : t • x + (1 - t) • y - b = t • (x - b) + (1 - t) • (y - b) := by
    rw [smul_sub, smul_sub, sub_smul, sub_smul, one_smul, one_smul]
    abel
  calc ‖t • x + (1 - t) • y - b‖
    _ = ‖t • (x - b) + (1 - t) • (y - b)‖ := by rw [hsub]
    _ ≤ ‖t • (x - b)‖ + ‖(1 - t) • (y - b)‖ := norm_add_le _ _
    _ = t * ‖x - b‖ + (1 - t) * ‖y - b‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0, Real.norm_of_nonneg (sub_nonneg.mpr ht1)]
    _ ≤ t * chebyshevRadius x F + (1 - t) * chebyshevRadius y F :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_sub_le_chebyshevRadius hFb hb) ht0)
          (mul_le_mul_of_nonneg_left (norm_sub_le_chebyshevRadius hFb hb) (sub_nonneg.mpr ht1))

private lemma half_pow_geom_sum_le (k : ℕ) :
    (∑ i ∈ Finset.range k, ((1 / 2 : ℝ) ^ i + (1 / 2 : ℝ) ^ (i + 2))) ≤ 3 := by
  have h_eq : ∀ m : ℕ, (∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i) = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_range_succ, ihn]
      ring
  have h1 : ∀ m : ℕ, (∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i) ≤ 2 := by
    intro m
    rw [h_eq m]
    have hp : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
    linarith
  have h2 : (∑ i ∈ Finset.range k, ((1 / 2 : ℝ) ^ i + (1 / 2 : ℝ) ^ (i + 2))) =
      (5 / 4 : ℝ) * ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h2]
  linarith [h1 k]

private lemma exists_relChebyshevCenter_near [CompleteSpace X] {V : Set X}
    (hV : V ∈ closedConvexSets X) {ℱ : Set (Set X)} (hℱ : ℱ ⊆ closedBoundedSets X)
    (hR1 : HasPropertyR1 X V ℱ) {F : Set X} (hF : F ∈ ℱ) {w : X} (hwV : w ∈ V)
    {δ : ℝ} (hδ_pos : 0 < δ) (hw_rad : chebyshevRadius w F ≤ relChebyshevRadius V F + δ) :
    ∃ z ∈ relChebyshevCenter V F, ‖z - w‖ ≤ 3 * δ := by
  obtain ⟨hVne, hVclosed, _⟩ := hV
  obtain ⟨hFne, _, hFb⟩ := hℱ hF
  let d : ℝ := relChebyshevRadius V F
  have hd_nn : 0 ≤ d := relChebyshevRadius_nonneg hVne hFne hFb
  have hstep : ∀ n : ℕ, ∀ u ∈ V, chebyshevRadius u F ≤ d + δ * ((1 / 2 : ℝ) ^ n) →
      ∃ u' ∈ V, ‖u' - u‖ ≤ δ * ((1 / 2 : ℝ) ^ n) + δ * ((1 / 2 : ℝ) ^ (n + 2)) ∧
        chebyshevRadius u' F ≤ d + δ * ((1 / 2 : ℝ) ^ (n + 1)) := by
    intro n u hu hun
    let a₁ : ℝ := δ * ((1 / 2 : ℝ) ^ n)
    let a₂ : ℝ := d + δ * ((1 / 2 : ℝ) ^ (n + 2))
    let ε' : ℝ := δ * ((1 / 2 : ℝ) ^ (n + 2))
    have ha₁_pos : 0 < a₁ := by positivity
    have ha₂_pos : 0 < a₂ := by dsimp only [a₂]; positivity
    have hε'_pos : 0 < ε' := by positivity
    have hasum : chebyshevRadius u F ≤ a₁ + a₂ := by dsimp only [a₁, a₂]; linarith
    have hainter : (ballIntersectionSet F a₂ ∩ V).Nonempty := by
      obtain ⟨y, hyV, hyr⟩ := exists_mem_approxRelChebyshevCenter hVne hε'_pos
      exact ⟨y, hyr, hyV⟩
    obtain ⟨u', ⟨hu'V, hu'ball⟩, hu'S⟩ :=
      hR1 u hu F hF a₁ a₂ ha₁_pos ha₂_pos hasum hainter ε' hε'_pos
    rw [mem_closedBall, dist_eq_norm] at hu'ball
    have ha₂_eq : a₂ + ε' = d + δ * ((1 / 2 : ℝ) ^ (n + 1)) := by dsimp only [a₂, ε']; ring
    exact ⟨u', hu'V, hu'ball, ha₂_eq ▸ hu'S⟩
  have hw0 : chebyshevRadius w F ≤ d + δ * ((1 / 2 : ℝ) ^ 0) := by
    simpa only [pow_zero, mul_one] using hw_rad
  let P (n : ℕ) := {u : X // u ∈ V ∧ chebyshevRadius u F ≤ d + δ * ((1 / 2 : ℝ) ^ n)}
  choose next hnext_norm hnext_rad using fun n (p : P n) ↦ hstep n p.1 p.2.1 p.2.2
  let seq : ∀ n : ℕ, P n :=
    Nat.rec ⟨w, hwV, hw0⟩ fun n p ↦ ⟨next n p, hnext_norm n p, (hnext_rad n p).2⟩
  have hcauchy : CauchySeq (fun n ↦ (seq n).1) := by
    refine cauchySeq_of_le_geometric (1 / 2) (2 * δ) (by norm_num) fun n ↦ ?_
    rw [dist_eq_norm, norm_sub_rev]
    have h1 := (hnext_rad n (seq n)).1
    have h2 : δ * ((1 / 2 : ℝ) ^ n) + δ * ((1 / 2 : ℝ) ^ (n + 2)) ≤
        (2 * δ) * ((1 / 2 : ℝ) ^ n) := by
      have hp : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      nlinarith
    exact h1.trans h2
  obtain ⟨z, hz_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hzV : z ∈ V := hVclosed.mem_of_tendsto hz_lim (Eventually.of_forall fun n ↦ (seq n).2.1)
  have hz_rad : chebyshevRadius z F ≤ d := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlim_rhs : Tendsto (fun n : ℕ ↦ d + δ * ((1 / 2 : ℝ) ^ n)) atTop (𝓝 d) := by
      simpa only [add_zero, mul_zero] using (tendsto_const_nhds (x := d)).add (hpow.const_mul δ)
    have hlim_lhs : Tendsto (fun n : ℕ ↦ chebyshevRadius (seq n).1 F) atTop
        (𝓝 (chebyshevRadius z F)) := by
      rw [Metric.tendsto_atTop] at hz_lim ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hz_lim ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      exact (abs_chebyshevRadius_sub_le _ _ hFne hFb).trans_lt
        (dist_eq_norm (seq n).1 z ▸ hN n hn)
    exact le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun n ↦ (seq n).2.2
  have hzC : z ∈ relChebyshevCenter V F :=
    ⟨hzV, le_antisymm hz_rad (relChebyshevRadius_le_chebyshevRadius hFne hFb hzV)⟩
  have hsum_step : ∀ n : ℕ, ‖(seq n).1 - w‖ ≤
      ∑ i ∈ Finset.range n, (δ * ((1 / 2 : ℝ) ^ i) + δ * ((1 / 2 : ℝ) ^ (i + 2))) := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ m ihm =>
      rw [Finset.sum_range_succ]
      calc ‖(seq (m + 1)).1 - w‖
        _ ≤ ‖(seq (m + 1)).1 - (seq m).1‖ + ‖(seq m).1 - w‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (δ * ((1 / 2 : ℝ) ^ m) + δ * ((1 / 2 : ℝ) ^ (m + 2))) +
            ∑ i ∈ Finset.range m, (δ * ((1 / 2 : ℝ) ^ i) + δ * ((1 / 2 : ℝ) ^ (i + 2))) :=
            add_le_add (hnext_rad m (seq m)).1 ihm
        _ = _ := add_comm _ _
  have hzw_bound : ∀ n : ℕ, ‖(seq n).1 - w‖ ≤ 3 * δ := by
    intro n
    calc ‖(seq n).1 - w‖
      _ ≤ ∑ i ∈ Finset.range n, (δ * ((1 / 2 : ℝ) ^ i) + δ * ((1 / 2 : ℝ) ^ (i + 2))) :=
          hsum_step n
      _ = δ * ∑ i ∈ Finset.range n, ((1 / 2 : ℝ) ^ i + (1 / 2 : ℝ) ^ (i + 2)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ δ * 3 := mul_le_mul_of_nonneg_left (half_pow_geom_sum_le n) hδ_pos.le
      _ = 3 * δ := mul_comm _ _
  exact ⟨z, hzC, le_of_tendsto' (hz_lim.sub_const w).norm hzw_bound⟩

/-- Every triplet with `HasPropertyR1` on a closed convex set `V` in a Banach space has the
restricted center property (`rcp`) for closed bounded sets (`main.tex:134`, Pai--Nowroji). -/
theorem HasPropertyR1.hasRestrictedCenterProperty [CompleteSpace X] {V : Set X}
    (hV : V ∈ closedConvexSets X) {ℱ : Set (Set X)} (hℱ : ℱ ⊆ closedBoundedSets X)
    (hR1 : HasPropertyR1 X V ℱ) :
    HasRestrictedCenterProperty X V ℱ := by
  intro F hF
  obtain ⟨hVne, hVclosed, hVconv⟩ := hV
  obtain ⟨w, hwV, hwr⟩ := exists_mem_approxRelChebyshevCenter hVne zero_lt_one
  obtain ⟨z, hzC, _⟩ := exists_relChebyshevCenter_near ⟨hVne, hVclosed, hVconv⟩
    hℱ hR1 hF hwV zero_lt_one hwr
  exact ⟨z, hzC⟩

omit [NormedSpace ℝ X] in
/-- Distance-to-center upper bound (`main.tex:136`): for any `v ∈ V` and nonempty `Cent_V(F)`,
`r(v, F) ≤ rad_V(F) + d(v, Cent_V(F))`. -/
lemma chebyshevRadius_le_relChebyshevRadius_add_infDist {V F : Set X} (hFne : F.Nonempty)
    (hFb : IsBounded F) (hCne : (relChebyshevCenter V F).Nonempty) (v : X) :
    chebyshevRadius v F ≤ relChebyshevRadius V F + infDist v (relChebyshevCenter V F) := by
  have : Nonempty (relChebyshevCenter V F) := hCne.to_subtype
  have hle : chebyshevRadius v F - relChebyshevRadius V F ≤ infDist v (relChebyshevCenter V F) := by
    rw [infDist_eq_iInf]
    refine le_ciInf fun z ↦ ?_
    have h1 := (abs_sub_le_iff.mp (abs_chebyshevRadius_sub_le v z.1 hFne hFb)).1
    have h2 : chebyshevRadius z.1 F = relChebyshevRadius V F := z.2.2
    rw [h2] at h1
    rw [dist_eq_norm]
    linarith
  linarith

private lemma exists_segment_point_of_center {V F : Set X} (hVconv : Convex ℝ V)
    (hFne : F.Nonempty) (hFb : IsBounded F) {v z : X} (hv : v ∈ V)
    (hzC : z ∈ relChebyshevCenter V F) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hd_le : relChebyshevRadius V F ≤ r₂)
    (hdiff_le : chebyshevRadius v F - relChebyshevRadius V F ≤ ‖v - z‖)
    (hvz_bound : ‖v - z‖ ≤ r₁ + r₂ - relChebyshevRadius V F) :
    (V ∩ closedBall v r₁ ∩ ballIntersectionSet F r₂).Nonempty := by
  by_cases hvz_le : ‖v - z‖ ≤ r₁
  · refine ⟨z, ⟨hzC.1, ?_⟩, ?_⟩
    · rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
      exact hvz_le
    · change chebyshevRadius z F ≤ r₂
      rw [hzC.2]
      exact hd_le
  · push Not at hvz_le
    have hvz_pos : 0 < ‖v - z‖ := by linarith
    let t : ℝ := r₁ / ‖v - z‖
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := (div_le_one hvz_pos).mpr hvz_le.le
    let w : X := t • z + (1 - t) • v
    have hwV : w ∈ V := hVconv hzC.1 hv ht0 (sub_nonneg.mpr ht1) (by ring)
    have hwv : ‖w - v‖ = r₁ := by
      have hdiff : w - v = t • (z - v) := by
        dsimp only [w]
        rw [smul_sub, sub_smul, one_smul]
        abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg ht0, norm_sub_rev]
      exact div_mul_cancel₀ _ hvz_pos.ne'
    have hw_rad : chebyshevRadius w F ≤ r₂ := by
      have hconv := chebyshevRadius_convex_combo_le hFne hFb z v ht0 ht1
      rw [hzC.2] at hconv
      have hmul : (1 - t) * (chebyshevRadius v F - relChebyshevRadius V F) ≤
          (1 - t) * ‖v - z‖ :=
        mul_le_mul_of_nonneg_left hdiff_le (sub_nonneg.mpr ht1)
      have h1t : (1 - t) * ‖v - z‖ = ‖v - z‖ - r₁ := by
        dsimp only [t]
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hvz_pos.ne']
      nlinarith
    refine ⟨w, ⟨hwV, ?_⟩, hw_rad⟩
    rw [mem_closedBall, dist_eq_norm]
    exact hwv.le

/-- Theorem 1.2 (`\label{D2}` / [DP, Theorem 2.4], `main.tex:138-141`): for `V ∈ 𝒞(X)` and
`ℱ ⊆ ℬ(X)`, `(X, V, ℱ)` exhibits property-$(R_1)$ if and only if for all `v ∈ V` and `F ∈ ℱ`,
`r(v, F) = rad_V(F) + d(v, Cent_V(F))`. -/
theorem hasPropertyR1_iff_infDist [CompleteSpace X] {V : Set X} (hV : V ∈ closedConvexSets X)
    {ℱ : Set (Set X)} (hℱ : ℱ ⊆ closedBoundedSets X) :
    HasPropertyR1 X V ℱ ↔
      ∀ v ∈ V, ∀ F ∈ ℱ,
        chebyshevRadius v F = relChebyshevRadius V F + infDist v (relChebyshevCenter V F) := by
  obtain ⟨hVne, hVclosed, hVconv⟩ := hV
  constructor
  · intro hR1 v hv F hF
    obtain ⟨hFne, _, hFb⟩ := hℱ hF
    have hCne : (relChebyshevCenter V F).Nonempty :=
      hR1.hasRestrictedCenterProperty ⟨hVne, hVclosed, hVconv⟩ hℱ F hF
    refine le_antisymm (chebyshevRadius_le_relChebyshevRadius_add_infDist hFne hFb hCne v) ?_
    let d : ℝ := relChebyshevRadius V F
    let r₁ : ℝ := chebyshevRadius v F - d
    have hr₁_nn : 0 ≤ r₁ := by
      dsimp only [r₁, d]
      linarith [relChebyshevRadius_le_chebyshevRadius hFne hFb hv]
    rcases eq_or_lt_of_le hr₁_nn with hr₁_zero | hr₁_pos
    · have hvC : v ∈ relChebyshevCenter V F := ⟨hv, sub_eq_zero.mp hr₁_zero.symm⟩
      have hinf0 : infDist v (relChebyshevCenter V F) = 0 := infDist_zero_of_mem hvC
      rw [hinf0, add_zero]
      exact relChebyshevRadius_le_chebyshevRadius hFne hFb hv
    · have hd_nn : 0 ≤ d := relChebyshevRadius_nonneg hVne hFne hFb
      rcases eq_or_lt_of_le hd_nn with hd_zero | hd_pos
      · obtain ⟨z, hzC⟩ := hCne
        have hz_rad : chebyshevRadius z F = 0 := hzC.2.trans hd_zero.symm
        have hF_sub : ∀ b ∈ F, b = z := fun b hb ↦ by
          have hzb : ‖z - b‖ ≤ 0 := hz_rad ▸ norm_sub_le_chebyshevRadius hFb hb
          exact (sub_eq_zero.mp (norm_le_zero_iff.mp hzb)).symm
        have hv_ge : ‖v - z‖ ≤ chebyshevRadius v F := by
          simpa only [hF_sub hFne.some hFne.some_mem] using
            norm_sub_le_chebyshevRadius hFb hFne.some_mem
        have hinf_le : infDist v (relChebyshevCenter V F) ≤ ‖v - z‖ :=
          (infDist_le_dist_of_mem hzC).trans_eq (dist_eq_norm v z)
        have hd_eq0 : relChebyshevRadius V F = 0 := hd_zero.symm
        rw [hd_eq0, zero_add]
        exact hinf_le.trans hv_ge
      · have hinter : (ballIntersectionSet F d ∩ V).Nonempty := by
          obtain ⟨z, hzC⟩ := hCne
          exact ⟨z, hzC.2.le, hzC.1⟩
        have hsum : chebyshevRadius v F ≤ r₁ + d := by dsimp only [r₁]; ring_nf; rfl
        have hinf_le : infDist v (relChebyshevCenter V F) ≤ r₁ := by
          refine le_of_forall_pos_le_add fun η hη ↦ ?_
          let δ : ℝ := η / 4
          have hδ_pos : 0 < δ := by positivity
          obtain ⟨w, ⟨hwV, hwball⟩, hwS⟩ := hR1 v hv F hF r₁ d hr₁_pos hd_pos hsum hinter δ hδ_pos
          rw [mem_closedBall, dist_eq_norm] at hwball
          obtain ⟨z, hzC, hzw⟩ := exists_relChebyshevCenter_near ⟨hVne, hVclosed, hVconv⟩
            hℱ hR1 hF hwV hδ_pos hwS
          calc infDist v (relChebyshevCenter V F)
            _ ≤ dist v z := infDist_le_dist_of_mem hzC
            _ = ‖v - z‖ := dist_eq_norm v z
            _ ≤ ‖v - w‖ + ‖w - z‖ := norm_sub_le_norm_sub_add_norm_sub v w z
            _ = ‖w - v‖ + ‖z - w‖ := by rw [norm_sub_rev w v, norm_sub_rev z w]
            _ ≤ (r₁ + δ) + 3 * δ := add_le_add hwball hzw
            _ = r₁ + η := by dsimp only [δ]; ring
        dsimp only [r₁] at hinf_le
        linarith
  · intro hinf v hv F hF r₁ r₂ hr₁ hr₂ hsum hinter ε hε
    obtain ⟨hFne, _, hFb⟩ := hℱ hF
    obtain ⟨y₀, hy₀S, hy₀V⟩ := hinter
    have hd_le : relChebyshevRadius V F ≤ r₂ :=
      (relChebyshevRadius_le_chebyshevRadius hFne hFb hy₀V).trans hy₀S
    have hinf_eq := hinf v hv F hF
    have hCne : (relChebyshevCenter V F).Nonempty := by
      by_contra hCempty
      rw [Set.not_nonempty_iff_eq_empty] at hCempty
      rw [hCempty, infDist_empty, add_zero] at hinf_eq
      exact hCempty.subset ⟨hv, hinf_eq⟩
    have hinf_lt : infDist v (relChebyshevCenter V F) < r₁ + r₂ - relChebyshevRadius V F + ε := by
      linarith
    obtain ⟨z, hzC, hvz_lt⟩ := (infDist_lt_iff hCne).mp hinf_lt
    rw [dist_eq_norm] at hvz_lt
    have hdiff_le : chebyshevRadius v F - relChebyshevRadius V F ≤ ‖v - z‖ := by
      linarith [chebyshevRadius_le_relChebyshevRadius_add_infDist hFne hFb hCne v,
        (infDist_le_dist_of_mem hzC).trans_eq (dist_eq_norm v z)]
    exact exists_segment_point_of_center hVconv hFne hFb hv hzC (by linarith) (by linarith)
      hdiff_le (by linarith)

/-- Strict inequality characterization of property-$(R_1)$ (`main.tex:129-131`,
[DP, Theorems 2.2, 2.4]). -/
theorem hasPropertyR1_iff_strict [CompleteSpace X] {V : Set X} (hV : V ∈ closedConvexSets X)
    {ℱ : Set (Set X)} (hℱ : ℱ ⊆ closedBoundedSets X) :
    HasPropertyR1 X V ℱ ↔
      ∀ v ∈ V, ∀ F ∈ ℱ, ∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
        chebyshevRadius v F < r₁ + r₂ →
        (ballIntersectionSet F r₂ ∩ V).Nonempty →
        (V ∩ closedBall v r₁ ∩ ballIntersectionSet F r₂).Nonempty := by
  obtain ⟨hVne, hVclosed, hVconv⟩ := hV
  constructor
  · intro hR1 v hv F hF r₁ r₂ hr₁ hr₂ hlt hinter
    obtain ⟨hFne, _, hFb⟩ := hℱ hF
    have hinf_eq := (hasPropertyR1_iff_infDist ⟨hVne, hVclosed, hVconv⟩ hℱ).mp hR1 v hv F hF
    obtain ⟨y₀, hy₀S, hy₀V⟩ := hinter
    have hd_le : relChebyshevRadius V F ≤ r₂ :=
      (relChebyshevRadius_le_chebyshevRadius hFne hFb hy₀V).trans hy₀S
    have hCne : (relChebyshevCenter V F).Nonempty :=
      hR1.hasRestrictedCenterProperty ⟨hVne, hVclosed, hVconv⟩ hℱ F hF
    have hinf_lt : infDist v (relChebyshevCenter V F) < r₁ + r₂ - relChebyshevRadius V F := by
      linarith
    obtain ⟨z, hzC, hvz_lt⟩ := (infDist_lt_iff hCne).mp hinf_lt
    rw [dist_eq_norm] at hvz_lt
    have hdiff_le : chebyshevRadius v F - relChebyshevRadius V F ≤ ‖v - z‖ := by
      linarith [chebyshevRadius_le_relChebyshevRadius_add_infDist hFne hFb hCne v,
        (infDist_le_dist_of_mem hzC).trans_eq (dist_eq_norm v z)]
    exact exists_segment_point_of_center hVconv hFne hFb hv hzC hr₁ hd_le hdiff_le hvz_lt.le
  · intro hstrict v hv F hF r₁ r₂ hr₁ hr₂ hle hinter ε hε
    obtain ⟨y₀, hy₀S, hy₀V⟩ := hinter
    have hlt : chebyshevRadius v F < (r₁ + ε) + (r₂ + ε) := by linarith
    have hy₀S' : y₀ ∈ ballIntersectionSet F (r₂ + ε) := by
      change chebyshevRadius y₀ F ≤ r₂ + ε
      exact hy₀S.trans (by linarith)
    exact hstrict v hv F hF (r₁ + ε) (r₂ + ε) (by linarith) (by linarith) hlt ⟨y₀, hy₀S', hy₀V⟩

omit [NormedSpace ℝ X] in
/-- Every triplet with `HasStrongPropertyR1` also satisfies `HasPropertyR1`. -/
theorem HasStrongPropertyR1.hasPropertyR1 {V : Set X} {ℱ : Set (Set X)}
    (hSR1 : HasStrongPropertyR1 X V ℱ) :
    HasPropertyR1 X V ℱ := by
  intro v hv F hF r₁ r₂ hr₁ hr₂ hle hinter ε hε
  obtain ⟨w, ⟨hwV, hwball⟩, hwS⟩ := hSR1 v hv F hF r₁ r₂ hr₁ hr₂ hle hinter
  rw [mem_closedBall, dist_eq_norm] at hwball
  have hwS' : w ∈ ballIntersectionSet F (r₂ + ε) := by
    change chebyshevRadius w F ≤ r₂ + ε
    exact hwS.trans (by linarith)
  refine ⟨w, ⟨hwV, ?_⟩, hwS'⟩
  rw [mem_closedBall, dist_eq_norm]
  linarith

/-- Characterization of `HasStrongPropertyR1` on a closed convex set `V` via attainment of the
distance to `Cent_V(F)` (Theorem 1.4(c), `main.tex:159`, extended to any `V ∈ 𝒞(X)`). -/
theorem hasStrongPropertyR1_iff_exists_center [CompleteSpace X] {V : Set X}
    (hV : V ∈ closedConvexSets X) {ℱ : Set (Set X)} (hℱ : ℱ ⊆ closedBoundedSets X) :
    HasStrongPropertyR1 X V ℱ ↔
      ∀ v ∈ V, ∀ F ∈ ℱ,
        ∃ z ∈ relChebyshevCenter V F, chebyshevRadius v F = relChebyshevRadius V F + ‖v - z‖ := by
  obtain ⟨hVne, hVclosed, hVconv⟩ := hV
  constructor
  · intro hSR1 v hv F hF
    obtain ⟨hFne, _, hFb⟩ := hℱ hF
    have hCne : (relChebyshevCenter V F).Nonempty :=
      hSR1.hasPropertyR1.hasRestrictedCenterProperty ⟨hVne, hVclosed, hVconv⟩ hℱ F hF
    let d : ℝ := relChebyshevRadius V F
    let r₁ : ℝ := chebyshevRadius v F - d
    have hr₁_nn : 0 ≤ r₁ := by
      dsimp only [r₁, d]
      linarith [relChebyshevRadius_le_chebyshevRadius hFne hFb hv]
    rcases eq_or_lt_of_le hr₁_nn with hr₁_zero | hr₁_pos
    · have hvC : v ∈ relChebyshevCenter V F := ⟨hv, sub_eq_zero.mp hr₁_zero.symm⟩
      refine ⟨v, hvC, ?_⟩
      rw [sub_self, norm_zero, add_zero]
      exact hvC.2
    · have hd_nn : 0 ≤ d := relChebyshevRadius_nonneg hVne hFne hFb
      rcases eq_or_lt_of_le hd_nn with hd_zero | hd_pos
      · obtain ⟨z, hzC⟩ := hCne
        have hz_rad : chebyshevRadius z F = 0 := hzC.2.trans hd_zero.symm
        have hF_sub : ∀ b ∈ F, b = z := fun b hb ↦ by
          have hzb : ‖z - b‖ ≤ 0 := hz_rad ▸ norm_sub_le_chebyshevRadius hFb hb
          exact (sub_eq_zero.mp (norm_le_zero_iff.mp hzb)).symm
        have hv_eq : chebyshevRadius v F = ‖v - z‖ := by
          refine le_antisymm
            ((chebyshevRadius_le_iff hFne hFb).mpr fun b hb ↦ by rw [hF_sub b hb]) ?_
          simpa only [hF_sub hFne.some hFne.some_mem] using
            norm_sub_le_chebyshevRadius hFb hFne.some_mem
        refine ⟨z, hzC, ?_⟩
        have hd_eq0 : relChebyshevRadius V F = 0 := hd_zero.symm
        rw [hd_eq0, zero_add]
        exact hv_eq
      · have hinter : (ballIntersectionSet F d ∩ V).Nonempty := by
          obtain ⟨z, hzC⟩ := hCne
          exact ⟨z, hzC.2.le, hzC.1⟩
        have hsum : chebyshevRadius v F ≤ r₁ + d := by dsimp only [r₁]; ring_nf; rfl
        obtain ⟨z, ⟨hzV, hzball⟩, hzS⟩ := hSR1 v hv F hF r₁ d hr₁_pos hd_pos hsum hinter
        rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hzball
        have hzC : z ∈ relChebyshevCenter V F :=
          ⟨hzV, le_antisymm hzS (relChebyshevRadius_le_chebyshevRadius hFne hFb hzV)⟩
        refine ⟨z, hzC, le_antisymm ?_ ?_⟩
        · have h1 := (abs_sub_le_iff.mp (abs_chebyshevRadius_sub_le v z hFne hFb)).1
          rw [hzC.2] at h1
          linarith
        · dsimp only [r₁] at hzball
          linarith
  · intro hex v hv F hF r₁ r₂ hr₁ hr₂ hle hinter
    obtain ⟨hFne, _, hFb⟩ := hℱ hF
    obtain ⟨y₀, hy₀S, hy₀V⟩ := hinter
    have hd_le : relChebyshevRadius V F ≤ r₂ :=
      (relChebyshevRadius_le_chebyshevRadius hFne hFb hy₀V).trans hy₀S
    obtain ⟨z, hzC, hrad_eq⟩ := hex v hv F hF
    exact exists_segment_point_of_center hVconv hFne hFb hv hzC hr₁ hd_le
      (by linarith) (by linarith)

/-- Theorem 1.4(a) ⇒ (b) (`\label{t01}`, `main.tex:158`): for a closed linear subspace `V ≤ X`,
if `(X, V, ℱ)` exhibits strong property-$(R_1)$, then `Cent_{B_V}(F)` is nonempty for every
`F ∈ ℱ`. -/
theorem HasStrongPropertyR1.hasRestrictedCenterProperty_closedBall [CompleteSpace X]
    {V : Submodule ℝ X} (hVclosed : IsClosed (V : Set X)) {ℱ : Set (Set X)}
    (hℱ : ℱ ⊆ closedBoundedSets X) (hSR1 : HasStrongPropertyR1 X (V : Set X) ℱ) :
    HasRestrictedCenterProperty X ((V : Set X) ∩ closedBall (0 : X) 1) ℱ := by
  intro F hF
  obtain ⟨hFne, _, hFb⟩ := hℱ hF
  let BV : Set X := (V : Set X) ∩ closedBall (0 : X) 1
  have hBVne : BV.Nonempty := ⟨0, V.zero_mem, mem_closedBall_self zero_le_one⟩
  have hV_set : (V : Set X) ∈ closedConvexSets X := ⟨⟨0, V.zero_mem⟩, hVclosed, V.convex⟩
  let d : ℝ := relChebyshevRadius BV F
  have hd_nn : 0 ≤ d := relChebyshevRadius_nonneg hBVne hFne hFb
  have hdV_le : relChebyshevRadius (V : Set X) F ≤ d :=
    relChebyshevRadius_anti_left hBVne inter_subset_left hFne hFb
  have h0_le : chebyshevRadius (0 : X) F ≤ 1 + d := by
    have hle : chebyshevRadius (0 : X) F - 1 ≤ d := by
      refine (le_relChebyshevRadius_iff hBVne hFne hFb).mpr fun y hy ↦ ?_
      have hy1 : ‖y‖ ≤ 1 := by simpa only [mem_closedBall_zero_iff] using hy.2
      have h1 := (abs_sub_le_iff.mp (abs_chebyshevRadius_sub_le 0 y hFne hFb)).1
      rw [zero_sub, norm_neg] at h1
      linarith
    linarith
  rcases eq_or_lt_of_le hd_nn with hd_zero | hd_pos
  · have hdV_zero : relChebyshevRadius (V : Set X) F = 0 :=
      le_antisymm (hdV_le.trans hd_zero.symm.le)
        (relChebyshevRadius_nonneg ⟨0, V.zero_mem⟩ hFne hFb)
    obtain ⟨z, hzC⟩ :=
      hSR1.hasPropertyR1.hasRestrictedCenterProperty hV_set hℱ F hF
    have hz_rad : chebyshevRadius z F = 0 := hzC.2.trans hdV_zero
    have hF_sub : ∀ b ∈ F, b = z := fun b hb ↦ by
      have hzb : ‖z - b‖ ≤ 0 := hz_rad ▸ norm_sub_le_chebyshevRadius hFb hb
      exact (sub_eq_zero.mp (norm_le_zero_iff.mp hzb)).symm
    have h1 : chebyshevRadius (0 : X) F ≤ ‖z‖ :=
      (chebyshevRadius_le_iff hFne hFb).mpr fun b hb ↦ by rw [hF_sub b hb, zero_sub, norm_neg]
    have h2 : ‖z‖ ≤ chebyshevRadius (0 : X) F := by
      have hsub0 : ‖(0 : X) - hFne.some‖ ≤ chebyshevRadius (0 : X) F :=
        norm_sub_le_chebyshevRadius hFb hFne.some_mem
      simpa only [hF_sub hFne.some hFne.some_mem, zero_sub, norm_neg] using hsub0
    have h0_eq : chebyshevRadius (0 : X) F = ‖z‖ := le_antisymm h1 h2
    have hz1 : ‖z‖ ≤ 1 := by
      have : chebyshevRadius (0 : X) F ≤ 1 := by linarith
      linarith
    refine ⟨z, ⟨hzC.1, mem_closedBall_zero_iff.mpr hz1⟩, ?_⟩
    rw [hz_rad, hd_zero]
  · obtain ⟨w, hwC⟩ :=
      hSR1.hasPropertyR1.hasRestrictedCenterProperty hV_set hℱ F hF
    have hinter : (ballIntersectionSet F d ∩ (V : Set X)).Nonempty :=
      ⟨w, hwC.2.le.trans hdV_le, hwC.1⟩
    obtain ⟨z, ⟨hzV, hzball⟩, hzS⟩ :=
      hSR1 0 V.zero_mem F hF 1 d zero_lt_one hd_pos h0_le hinter
    rw [mem_closedBall, dist_eq_norm, sub_zero] at hzball
    have hzBV : z ∈ BV := ⟨hzV, mem_closedBall_zero_iff.mpr hzball⟩
    exact ⟨z, hzBV, le_antisymm hzS (relChebyshevRadius_le_chebyshevRadius hFne hFb hzBV)⟩

/-- Theorem 1.4 (`\label{t01}`, `main.tex:154-161`): for a closed linear subspace `V ≤ X` and a
subfamily `ℱ ⊆ ℬ(X)` closed under translation by `V` and positive scalar multiplication, the three
conditions of Theorem 1.4 are equivalent:
(a) `(X, V, ℱ)` exhibits strong property-$(R_1)$;
(b) `(X, V, ℱ)` exhibits property-$(R_1)$ and `Cent_{B_V}(F)` is nonempty for all `F ∈ ℱ`;
(c) for all `v ∈ V` and `F ∈ ℱ`, `r(v, F) = rad_V(F) + ‖v - z‖` for some `z ∈ Cent_V(F)`. -/
theorem hasStrongPropertyR1_tfae [CompleteSpace X] {V : Submodule ℝ X}
    (hVclosed : IsClosed (V : Set X)) {ℱ : Set (Set X)} (hℱ : ℱ ⊆ closedBoundedSets X)
    (hℱ_trans : ∀ F ∈ ℱ, ∀ v ∈ V, (fun x ↦ x - v) '' F ∈ ℱ)
    (hℱ_smul : ∀ F ∈ ℱ, ∀ c : ℝ, 0 < c → (fun x ↦ c • x) '' F ∈ ℱ) :
    List.TFAE
      [HasStrongPropertyR1 X (V : Set X) ℱ,
       HasPropertyR1 X (V : Set X) ℱ ∧
         HasRestrictedCenterProperty X ((V : Set X) ∩ closedBall (0 : X) 1) ℱ,
       ∀ v ∈ V, ∀ F ∈ ℱ,
         ∃ z ∈ relChebyshevCenter (V : Set X) F,
           chebyshevRadius v F = relChebyshevRadius (V : Set X) F + ‖v - z‖] := by
  have hV_set : (V : Set X) ∈ closedConvexSets X := ⟨⟨0, V.zero_mem⟩, hVclosed, V.convex⟩
  tfae_have 1 → 2 := fun h ↦
    ⟨h.hasPropertyR1, h.hasRestrictedCenterProperty_closedBall hVclosed hℱ⟩
  tfae_have 1 ↔ 3 := hasStrongPropertyR1_iff_exists_center hV_set hℱ
  tfae_have 2 → 3 := by
    rintro ⟨hR1, hrcpBV⟩ v hv F hF
    obtain ⟨hFne, _, hFb⟩ := hℱ hF
    let Fv : Set X := (fun x ↦ x - v) '' F
    have hFv_mem : Fv ∈ ℱ := hℱ_trans F hF v hv
    obtain ⟨hFv_ne, _, hFv_b⟩ := hℱ hFv_mem
    have hrad_Fv : ∀ u ∈ V, chebyshevRadius u Fv = chebyshevRadius (u + v) F := by
      intro u _
      simp only [chebyshevRadius_def, Fv, image_image]
      congr 1
      ext r
      simp only [mem_image]
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨b, hb, by abel_nf⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨b, hb, by abel_nf⟩
    have hrel_Fv : relChebyshevRadius (V : Set X) Fv = relChebyshevRadius (V : Set X) F := by
      refine le_antisymm ?_ ?_
      · refine (le_relChebyshevRadius_iff ⟨0, V.zero_mem⟩ hFne hFb).mpr fun u hu ↦ ?_
        have h1 := relChebyshevRadius_le_chebyshevRadius hFv_ne hFv_b (V.sub_mem hu hv)
        rw [hrad_Fv (u - v) (V.sub_mem hu hv), sub_add_cancel] at h1
        exact h1
      · refine (le_relChebyshevRadius_iff ⟨0, V.zero_mem⟩ hFv_ne hFv_b).mpr fun u hu ↦ ?_
        have h1 := relChebyshevRadius_le_chebyshevRadius hFne hFb (V.add_mem hu hv)
        rw [← hrad_Fv u hu] at h1
        exact h1
    have h0_Fv : chebyshevRadius 0 Fv = chebyshevRadius v F := by
      rw [hrad_Fv 0 V.zero_mem, zero_add]
    let d : ℝ := relChebyshevRadius (V : Set X) Fv
    let R : ℝ := chebyshevRadius 0 Fv - d
    have hR_nn : 0 ≤ R := by
      dsimp only [R, d]
      linarith [relChebyshevRadius_le_chebyshevRadius hFv_ne hFv_b V.zero_mem]
    have hex0 : ∃ w ∈ relChebyshevCenter (V : Set X) Fv,
        chebyshevRadius 0 Fv = d + ‖w‖ := by
      rcases eq_or_lt_of_le hR_nn with hR0 | hRpos
      · have h0C : (0 : X) ∈ relChebyshevCenter (V : Set X) Fv :=
          ⟨V.zero_mem, sub_eq_zero.mp hR0.symm⟩
        refine ⟨0, h0C, ?_⟩
        rw [norm_zero, add_zero]
        exact h0C.2
      · let G : Set X := (fun x ↦ R⁻¹ • x) '' Fv
        have hG_mem : G ∈ ℱ := hℱ_smul Fv hFv_mem R⁻¹ (inv_pos.mpr hRpos)
        obtain ⟨hG_ne, _, hG_b⟩ := hℱ hG_mem
        have hrad_G_pt : ∀ u : X, chebyshevRadius u G = R⁻¹ * chebyshevRadius (R • u) Fv := by
          intro u
          have hscale : (fun b ↦ ‖u - b‖) '' G =
              (fun r ↦ R⁻¹ * r) '' ((fun b ↦ ‖R • u - b‖) '' Fv) := by
            ext r
            rw [mem_image, mem_image]
            constructor
            · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
              refine ⟨‖R • u - b‖, ⟨b, hb, rfl⟩, ?_⟩
              have h1 : u - R⁻¹ • b = R⁻¹ • (R • u - b) := by
                rw [smul_sub, smul_smul, inv_mul_cancel₀ hRpos.ne', one_smul]
              rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le)]
            · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
              refine ⟨R⁻¹ • b, ⟨b, hb, rfl⟩, ?_⟩
              have h1 : u - R⁻¹ • b = R⁻¹ • (R • u - b) := by
                rw [smul_sub, smul_smul, inv_mul_cancel₀ hRpos.ne', one_smul]
              rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le)]
          rw [chebyshevRadius_def, chebyshevRadius_def, hscale,
            Monotone.map_csSup_of_continuousAt (f := fun r ↦ R⁻¹ * r)
              (by fun_prop) (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hRpos.le))
              (hFv_ne.image _) (bddAbove_image_norm_sub _ hFv_b)]
        have hrel_G : relChebyshevRadius (V : Set X) G = R⁻¹ * d := by
          have himg : (fun u ↦ chebyshevRadius u G) '' (V : Set X) =
              (fun r ↦ R⁻¹ * r) '' ((fun u ↦ chebyshevRadius u Fv) '' (V : Set X)) := by
            ext r
            rw [mem_image, mem_image]
            constructor
            · rintro ⟨u, hu, rfl⟩
              refine ⟨chebyshevRadius (R • u) Fv, ⟨R • u, V.smul_mem R hu, rfl⟩, ?_⟩
              exact (hrad_G_pt u).symm
            · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
              refine ⟨R⁻¹ • u, V.smul_mem R⁻¹ hu, ?_⟩
              rw [hrad_G_pt, smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul]
          have hV_nonempty : ((fun u ↦ chebyshevRadius u Fv) '' (V : Set X)).Nonempty :=
            ⟨chebyshevRadius 0 Fv, ⟨0, V.zero_mem, rfl⟩⟩
          rw [relChebyshevRadius_def, himg,
            ← Monotone.map_csInf_of_continuousAt (f := fun r ↦ R⁻¹ * r)
              (by fun_prop) (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hRpos.le))
              hV_nonempty (bddBelow_image_chebyshevRadius (V : Set X) hFv_ne hFv_b)]
          rfl
        have hinf0_G : infDist (0 : X) (relChebyshevCenter (V : Set X) G) = 1 := by
          have h0 := (hasPropertyR1_iff_infDist hV_set hℱ).mp hR1 0 V.zero_mem G hG_mem
          rw [hrad_G_pt 0, smul_zero, hrel_G] at h0
          have hR_eq : chebyshevRadius 0 Fv = d + R := by dsimp only [R]; ring
          rw [hR_eq, mul_add, inv_mul_cancel₀ hRpos.ne'] at h0
          linarith
        have hCG_ne : (relChebyshevCenter (V : Set X) G).Nonempty :=
          hR1.hasRestrictedCenterProperty hV_set hℱ G hG_mem
        let BV : Set X := (V : Set X) ∩ closedBall (0 : X) 1
        have hBVne : BV.Nonempty := ⟨0, V.zero_mem, mem_closedBall_self zero_le_one⟩
        have hrad_BV_eq : relChebyshevRadius BV G = relChebyshevRadius (V : Set X) G := by
          refine le_antisymm ?_ (relChebyshevRadius_anti_left hBVne inter_subset_left hG_ne hG_b)
          have hle : relChebyshevRadius BV G - relChebyshevRadius (V : Set X) G ≤ 0 := by
            refine le_of_forall_pos_le_add fun ε hε ↦ ?_
            rw [zero_add]
            have hlt : infDist (0 : X) (relChebyshevCenter (V : Set X) G) < 1 + ε := by linarith
            obtain ⟨u, huC, hu_lt⟩ := (infDist_lt_iff hCG_ne).mp hlt
            rw [dist_zero_left] at hu_lt
            have hu1 : 1 ≤ ‖u‖ := by
              rw [← hinf0_G, ← dist_zero_left]
              exact infDist_le_dist_of_mem huC
            have hu_pos : 0 < ‖u‖ := by linarith
            let y : X := ‖u‖⁻¹ • u
            have hyBV : y ∈ BV := by
              refine ⟨V.smul_mem _ huC.1, mem_closedBall_zero_iff.mpr ?_⟩
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
                inv_mul_cancel₀ hu_pos.ne']
            have hyu : ‖y - u‖ < ε := by
              have hdiff : y - u = (‖u‖⁻¹ - 1) • u := by
                dsimp only [y]; rw [sub_smul, one_smul]
              rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by
                rw [sub_nonpos]; exact inv_le_one_of_one_le₀ hu1), neg_sub, sub_mul, one_mul,
                inv_mul_cancel₀ hu_pos.ne']
              linarith
            have h1 := relChebyshevRadius_le_chebyshevRadius hG_ne hG_b hyBV
            have h2 := (abs_sub_le_iff.mp (abs_chebyshevRadius_sub_le y u hG_ne hG_b)).1
            rw [huC.2] at h2
            linarith
          linarith
        obtain ⟨y, hyBV, hy_rad⟩ := hrcpBV G hG_mem
        have hyCG : y ∈ relChebyshevCenter (V : Set X) G :=
          ⟨hyBV.1, hy_rad.trans hrad_BV_eq⟩
        have hy1_ge : 1 ≤ ‖y‖ := by
          rw [← hinf0_G, ← dist_zero_left]
          exact infDist_le_dist_of_mem hyCG
        have hy1_le : ‖y‖ ≤ 1 := by simpa only [mem_closedBall_zero_iff] using hyBV.2
        have hy_norm : ‖y‖ = 1 := le_antisymm hy1_le hy1_ge
        let w : X := R • y
        have hwV : w ∈ V := V.smul_mem R hyBV.1
        have hw_rad : chebyshevRadius w Fv = d := by
          have h1 := hrad_G_pt y
          rw [hyCG.2, hrel_G] at h1
          exact mul_left_cancel₀ (inv_ne_zero hRpos.ne') h1.symm
        have hw_norm : ‖w‖ = R := by
          dsimp only [w]
          rw [norm_smul, Real.norm_of_nonneg hRpos.le, hy_norm, mul_one]
        refine ⟨w, ⟨hwV, hw_rad⟩, ?_⟩
        rw [hw_norm]
        dsimp only [R]
        ring
    obtain ⟨w, hwC, h0_eq⟩ := hex0
    refine ⟨w + v, ⟨V.add_mem hwC.1 hv, ?_⟩, ?_⟩
    · rw [← hrad_Fv w hwC.1, hwC.2, hrel_Fv]
    · have hsub : v - (w + v) = -w := by abel
      dsimp only [d] at h0_eq
      rw [hsub, norm_neg, ← h0_Fv, h0_eq, hrel_Fv]
  tfae_finish

omit [NormedSpace ℝ X] in
private lemma chebyshevRadius_sub_image (u v : X) (F : Set X) :
    chebyshevRadius u ((fun x ↦ x - v) '' F) = chebyshevRadius (u + v) F := by
  simp only [chebyshevRadius_def, image_image]
  congr 1
  ext r
  simp only [mem_image]
  exact ⟨fun ⟨b, hb, h⟩ ↦ ⟨b, hb, by rw [← h]; congr 1; abel⟩,
    fun ⟨b, hb, h⟩ ↦ ⟨b, hb, by rw [← h]; congr 1; abel⟩⟩

private lemma relChebyshevRadius_sub_image (V : Submodule ℝ X) {v : X} (hv : v ∈ V)
    {F : Set X} (hFne : F.Nonempty) (hFb : IsBounded F) :
    relChebyshevRadius (V : Set X) ((fun x ↦ x - v) '' F) = relChebyshevRadius (V : Set X) F := by
  have hFvb : IsBounded ((fun x ↦ x - v) '' F) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by simp [dist_eq_norm]).isBounded_image hFb
  refine le_antisymm ?_ ?_
  · refine (le_relChebyshevRadius_iff ⟨0, V.zero_mem⟩ hFne hFb).mpr fun u hu ↦ ?_
    have h1 := relChebyshevRadius_le_chebyshevRadius (hFne.image _) hFvb (V.sub_mem hu hv)
    rwa [chebyshevRadius_sub_image, sub_add_cancel] at h1
  · refine (le_relChebyshevRadius_iff ⟨0, V.zero_mem⟩ (hFne.image _) hFvb).mpr fun u hu ↦ ?_
    have h1 := relChebyshevRadius_le_chebyshevRadius hFne hFb (V.add_mem hu hv)
    rwa [← chebyshevRadius_sub_image] at h1

private lemma relChebyshevCenter_sub_image (V : Submodule ℝ X) {v : X} (hv : v ∈ V)
    {F : Set X} (hFne : F.Nonempty) (hFb : IsBounded F) :
    relChebyshevCenter (V : Set X) ((fun x ↦ x - v) '' F) =
      (fun x ↦ x - v) '' relChebyshevCenter (V : Set X) F := by
  ext w
  simp only [relChebyshevCenter_def, mem_ofPred_eq, SetLike.mem_coe, mem_image,
    chebyshevRadius_sub_image, relChebyshevRadius_sub_image V hv hFne hFb]
  constructor
  · rintro ⟨hwV, hrad⟩
    exact ⟨w + v, ⟨V.add_mem hwV hv, hrad⟩, add_sub_cancel_right w v⟩
  · rintro ⟨z, ⟨hzV, hrad⟩, rfl⟩
    refine ⟨V.sub_mem hzV hv, ?_⟩
    rwa [sub_add_cancel]

/-- Reduction to `v = 0` for `HasPropertyR1` (`main.tex:162`) when `V` is a linear subspace and
`ℱ` is closed under translation by `V`. -/
theorem hasPropertyR1_iff_zero {V : Submodule ℝ X} {ℱ : Set (Set X)}
    (hℱ_trans : ∀ F ∈ ℱ, ∀ v ∈ V, (fun x ↦ x - v) '' F ∈ ℱ) :
    HasPropertyR1 X (V : Set X) ℱ ↔
      ∀ F ∈ ℱ, ∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
        chebyshevRadius (0 : X) F ≤ r₁ + r₂ →
        (ballIntersectionSet F r₂ ∩ (V : Set X)).Nonempty →
        ∀ ε : ℝ, 0 < ε →
          ((V : Set X) ∩ closedBall (0 : X) (r₁ + ε) ∩
            ballIntersectionSet F (r₂ + ε)).Nonempty := by
  refine ⟨fun hR1 F hF ↦ hR1 0 V.zero_mem F hF, fun h0 v hv F hF r₁ r₂ hr₁ hr₂ hle hinter ε hε ↦ ?_⟩
  let Fv : Set X := (fun x ↦ x - v) '' F
  have hle0 : chebyshevRadius (0 : X) Fv ≤ r₁ + r₂ := by
    rwa [chebyshevRadius_sub_image, zero_add]
  have hinter0 : (ballIntersectionSet Fv r₂ ∩ (V : Set X)).Nonempty := by
    obtain ⟨y₀, hy₀S, hy₀V⟩ := hinter
    refine ⟨y₀ - v, ?_, V.sub_mem hy₀V hv⟩
    change chebyshevRadius (y₀ - v) Fv ≤ r₂
    rwa [chebyshevRadius_sub_image, sub_add_cancel]
  obtain ⟨w, ⟨hwV, hwball⟩, hwS⟩ := h0 Fv (hℱ_trans F hF v hv) r₁ r₂ hr₁ hr₂ hle0 hinter0 ε hε
  rw [mem_closedBall, dist_zero_right] at hwball
  refine ⟨w + v, ⟨V.add_mem hwV hv, ?_⟩, ?_⟩
  · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
    exact hwball
  · change chebyshevRadius (w + v) F ≤ r₂ + ε
    rwa [← chebyshevRadius_sub_image w v F]

/-- Reduction to `v = 0` for `HasStrongPropertyR1` (`main.tex:162`) when `V` is a linear subspace
and `ℱ` is closed under translation by `V`. -/
theorem hasStrongPropertyR1_iff_zero {V : Submodule ℝ X} {ℱ : Set (Set X)}
    (hℱ_trans : ∀ F ∈ ℱ, ∀ v ∈ V, (fun x ↦ x - v) '' F ∈ ℱ) :
    HasStrongPropertyR1 X (V : Set X) ℱ ↔
      ∀ F ∈ ℱ, ∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
        chebyshevRadius (0 : X) F ≤ r₁ + r₂ →
        (ballIntersectionSet F r₂ ∩ (V : Set X)).Nonempty →
        ((V : Set X) ∩ closedBall (0 : X) r₁ ∩ ballIntersectionSet F r₂).Nonempty := by
  refine ⟨fun hSR1 F hF ↦ hSR1 0 V.zero_mem F hF,
    fun h0 v hv F hF r₁ r₂ hr₁ hr₂ hle hinter ↦ ?_⟩
  let Fv : Set X := (fun x ↦ x - v) '' F
  have hle0 : chebyshevRadius (0 : X) Fv ≤ r₁ + r₂ := by
    rwa [chebyshevRadius_sub_image, zero_add]
  have hinter0 : (ballIntersectionSet Fv r₂ ∩ (V : Set X)).Nonempty := by
    obtain ⟨y₀, hy₀S, hy₀V⟩ := hinter
    refine ⟨y₀ - v, ?_, V.sub_mem hy₀V hv⟩
    change chebyshevRadius (y₀ - v) Fv ≤ r₂
    rwa [chebyshevRadius_sub_image, sub_add_cancel]
  obtain ⟨w, ⟨hwV, hwball⟩, hwS⟩ := h0 Fv (hℱ_trans F hF v hv) r₁ r₂ hr₁ hr₂ hle0 hinter0
  rw [mem_closedBall, dist_zero_right] at hwball
  refine ⟨w + v, ⟨V.add_mem hwV hv, ?_⟩, ?_⟩
  · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
    exact hwball
  · change chebyshevRadius (w + v) F ≤ r₂
    rwa [← chebyshevRadius_sub_image w v F]

/-- Reduction to `v = 0` in Theorem 1.2 (`main.tex:162`) when `V` is a closed linear subspace and
`ℱ` is closed under translation by `V`. -/
theorem hasPropertyR1_iff_infDist_zero [CompleteSpace X] {V : Submodule ℝ X}
    (hVclosed : IsClosed (V : Set X)) {ℱ : Set (Set X)} (hℱ : ℱ ⊆ closedBoundedSets X)
    (hℱ_trans : ∀ F ∈ ℱ, ∀ v ∈ V, (fun x ↦ x - v) '' F ∈ ℱ) :
    HasPropertyR1 X (V : Set X) ℱ ↔
      ∀ F ∈ ℱ, chebyshevRadius (0 : X) F =
        relChebyshevRadius (V : Set X) F + infDist (0 : X) (relChebyshevCenter (V : Set X) F) := by
  have hV_set : (V : Set X) ∈ closedConvexSets X := ⟨⟨0, V.zero_mem⟩, hVclosed, V.convex⟩
  rw [hasPropertyR1_iff_infDist hV_set hℱ]
  refine ⟨fun h F hF ↦ h 0 V.zero_mem F hF, fun h0 v hv F hF ↦ ?_⟩
  obtain ⟨hFne, _, hFb⟩ := hℱ hF
  have heq := h0 _ (hℱ_trans F hF v hv)
  rw [chebyshevRadius_sub_image, zero_add, relChebyshevRadius_sub_image V hv hFne hFb,
    relChebyshevCenter_sub_image V hv hFne hFb] at heq
  have hinf : infDist (0 : X) ((fun x ↦ x - v) '' relChebyshevCenter (V : Set X) F) =
      infDist v (relChebyshevCenter (V : Set X) F) := by
    rcases (relChebyshevCenter (V : Set X) F).eq_empty_or_nonempty with hEmp | hCne
    · simp [hEmp]
    · refine le_antisymm ?_ ?_
      · refine (le_infDist hCne).mpr fun z hz ↦ ?_
        refine (infDist_le_dist_of_mem (mem_image_of_mem (fun x ↦ x - v) hz)).trans_eq ?_
        rw [dist_eq_norm, zero_sub, norm_neg, dist_eq_norm, norm_sub_rev]
      · refine (le_infDist (hCne.image _)).mpr fun _ ⟨z, hz, hzw⟩ ↦ ?_
        rw [← hzw]
        refine (infDist_le_dist_of_mem hz).trans_eq ?_
        rw [dist_eq_norm, norm_sub_rev, dist_eq_norm, zero_sub, norm_neg]
  rwa [hinf] at heq

/-- Reduction to `v = 0` in Theorem 1.4(c) (`main.tex:162`) when `V` is a closed linear subspace
and `ℱ` is closed under translation by `V`. -/
theorem hasStrongPropertyR1_iff_exists_center_zero [CompleteSpace X] {V : Submodule ℝ X}
    (hVclosed : IsClosed (V : Set X)) {ℱ : Set (Set X)} (hℱ : ℱ ⊆ closedBoundedSets X)
    (hℱ_trans : ∀ F ∈ ℱ, ∀ v ∈ V, (fun x ↦ x - v) '' F ∈ ℱ) :
    HasStrongPropertyR1 X (V : Set X) ℱ ↔
      ∀ F ∈ ℱ, ∃ z ∈ relChebyshevCenter (V : Set X) F,
        chebyshevRadius (0 : X) F = relChebyshevRadius (V : Set X) F + ‖z‖ := by
  have hV_set : (V : Set X) ∈ closedConvexSets X := ⟨⟨0, V.zero_mem⟩, hVclosed, V.convex⟩
  rw [hasStrongPropertyR1_iff_exists_center hV_set hℱ]
  refine ⟨fun h F hF ↦ by simpa using h 0 V.zero_mem F hF, fun h0 v hv F hF ↦ ?_⟩
  obtain ⟨hFne, _, hFb⟩ := hℱ hF
  obtain ⟨w, hwC, heq⟩ := h0 _ (hℱ_trans F hF v hv)
  rw [chebyshevRadius_sub_image, zero_add, relChebyshevRadius_sub_image V hv hFne hFb] at heq
  rw [relChebyshevCenter_sub_image V hv hFne hFb] at hwC
  obtain ⟨z, hzC, rfl⟩ := hwC
  refine ⟨z, hzC, ?_⟩
  simpa only [norm_sub_rev] using heq

end SectionOneCharacterizations

section IsometricInvariance

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

@[simp]
lemma chebyshevRadius_image_linearIsometryEquiv (e : X ≃ₗᵢ[ℝ] Y) (x : X) (B : Set X) :
    chebyshevRadius (e x) (e '' B) = chebyshevRadius x B := by
  simp only [chebyshevRadius_def, image_image]
  congr 1
  ext r
  simp only [mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, hb, by rw [← map_sub, e.norm_map]⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, hb, by rw [← map_sub, e.norm_map]⟩

@[simp]
lemma relChebyshevRadius_image_linearIsometryEquiv (e : X ≃ₗᵢ[ℝ] Y) (V B : Set X) :
    relChebyshevRadius (e '' V) (e '' B) = relChebyshevRadius V B := by
  simp only [relChebyshevRadius_def, image_image, chebyshevRadius_image_linearIsometryEquiv]

@[simp]
lemma ballIntersectionSet_image_linearIsometryEquiv (e : X ≃ₗᵢ[ℝ] Y) (B : Set X) (η : ℝ) :
    ballIntersectionSet (e '' B) η = e '' ballIntersectionSet B η := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp only [ballIntersectionSet_def, mem_ofPred_eq, chebyshevRadius_image_linearIsometryEquiv,
    e.injective.mem_set_image]

theorem hasRestrictedCenterProperty_iff_linearIsometryEquiv (e : X ≃ₗᵢ[ℝ] Y)
    (V : Set X) (ℱ : Set (Set X)) :
    HasRestrictedCenterProperty X V ℱ ↔
      HasRestrictedCenterProperty Y (e '' V) ((fun F ↦ e '' F) '' ℱ) := by
  simp only [hasRestrictedCenterProperty_def, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun F _ ↦ ?_
  have himg : relChebyshevCenter (e '' V) (e '' F) = e '' relChebyshevCenter V F := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [relChebyshevCenter_def, mem_ofPred_eq, e.injective.mem_set_image,
      chebyshevRadius_image_linearIsometryEquiv, relChebyshevRadius_image_linearIsometryEquiv]
  rw [himg]
  exact image_nonempty.symm

theorem hasPropertyR1_iff_linearIsometryEquiv (e : X ≃ₗᵢ[ℝ] Y)
    (V : Set X) (ℱ : Set (Set X)) :
    HasPropertyR1 X V ℱ ↔
      HasPropertyR1 Y (e '' V) ((fun F ↦ e '' F) '' ℱ) := by
  simp only [hasPropertyR1_def, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun v _ ↦ forall₂_congr fun F _ ↦ ?_
  refine forall₄_congr fun r₁ r₂ _ _ ↦ ?_
  rw [chebyshevRadius_image_linearIsometryEquiv, ballIntersectionSet_image_linearIsometryEquiv,
    ← image_inter e.injective, image_nonempty]
  refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ ?_
  have hball : closedBall (e v) (r₁ + ε) = e '' closedBall v (r₁ + ε) := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [mem_closedBall, dist_eq_norm, ← map_sub, e.norm_map, e.injective.mem_set_image]
  rw [ballIntersectionSet_image_linearIsometryEquiv, hball, ← image_inter e.injective,
    ← image_inter e.injective, image_nonempty]

theorem hasStrongPropertyR1_iff_linearIsometryEquiv (e : X ≃ₗᵢ[ℝ] Y)
    (V : Set X) (ℱ : Set (Set X)) :
    HasStrongPropertyR1 X V ℱ ↔
      HasStrongPropertyR1 Y (e '' V) ((fun F ↦ e '' F) '' ℱ) := by
  simp only [hasStrongPropertyR1_def, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun v _ ↦ forall₂_congr fun F _ ↦ ?_
  refine forall₄_congr fun r₁ r₂ _ _ ↦ ?_
  have hball : closedBall (e v) r₁ = e '' closedBall v r₁ := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [mem_closedBall, dist_eq_norm, ← map_sub, e.norm_map, e.injective.mem_set_image]
  rw [chebyshevRadius_image_linearIsometryEquiv, ballIntersectionSet_image_linearIsometryEquiv,
    hball, ← image_inter e.injective, ← image_inter e.injective, ← image_inter e.injective,
    image_nonempty, image_nonempty]

end IsometricInvariance

end Papers.arxiv_2207_09623
