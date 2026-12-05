module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Cros, Pierre-Olivier Amblard,
   Christophe Prieur, Jean-François Da Rocha, "Conic Frameworks Infinitesimal Rigidity",
   arXiv:2207.03310 (arXiv:2207.03310v1), https://arxiv.org/abs/2207.03310. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.Congruence
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Conic Frameworks, Pseudo-Ranges, Motions, and the Conic Rigidity Matrix

Foundational definitions for $d$-dimensional conic frameworks $(\Gamma, p)$, pseudo-range
measurements, congruence, continuous motions, flexings, rigidity, smooth motion differentiation,
and the block conic rigidity matrix $M(\Gamma, p) = [M_e(\Gamma, p)\;\; B(\Gamma, p)]$ from
Section 2 of Cros, Amblard, Prieur, and Da Rocha, *Conic Frameworks Infinitesimal Rigidity*
(`arXiv:2207.03310v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2207.03310».ConicFramework`, `Papers.«arxiv-2207.03310».spatialPos`,
  `Papers.«arxiv-2207.03310».clockBias`, `Papers.«arxiv-2207.03310».pseudoRange`:
  conic frameworks and the asymmetrical pseudo-range map
  $r((x_e, \beta_e), (x_r, \beta_r)) = \|x_e - x_r\| + \beta_r - \beta_e$.
* `Papers.«arxiv-2207.03310».AreConicCongruent`, `Papers.«arxiv-2207.03310».IsConicMotion`,
  `Papers.«arxiv-2207.03310».IsConicFlexing`, `Papers.«arxiv-2207.03310».IsConicRigid`,
  `Papers.«arxiv-2207.03310».arc_infinitesimal_constraint_of_hasDerivAt`:
  conic congruence, continuous motions, flexings, continuous rigidity, and first-order
  differentiation along smooth distinct-position trajectories.
* `Papers.«arxiv-2207.03310».conicEuclideanBlock`, `Papers.«arxiv-2207.03310».conicDistDiag`,
  `Papers.«arxiv-2207.03310».digraphIncidenceTranspose`, `Papers.«arxiv-2207.03310».conicBiasBlock`,
  `Papers.«arxiv-2207.03310».conicRigidityMatrix`, `Papers.«arxiv-2207.03310».conicRigidityMap`,
  `Papers.«arxiv-2207.03310».IsAdmissibleConicVelocity`,
  `Papers.«arxiv-2207.03310».IsTrivialConicVelocity`,
  `Papers.«arxiv-2207.03310».trivialConicVelocitySubmodule`:
  the conic rigidity matrix, its spatial and bias blocks $B(\Gamma, p) = D(\Gamma, p)\,B(\Gamma)$,
  admissible instantaneous velocities, and trivial instantaneous velocities.

## Source correspondence

* `article.tex` (`arXiv:2207.03310v1`):
  - `\label{eq: Pseudo-range function}` (L68–73): `pseudoRange`,
    `norm_sub_eq_half_add_pseudoRange`, `bias_sub_eq_half_sub_pseudoRange`.
  - `\label{def: Conic framework}` (L94–96): `ConicFramework`, `spatialPos`, `clockBias`.
  - `\label{def: Congruence}` (L168–174): `AreConicCongruent`,
    `areConicCongruent_iff_dist_and_bias`, `areConicCongruent_of_affineIsometryEquiv_and_shift`.
  - Unlabelled motion/flexing/rigidity definitions (L176–192): `IsConicMotion`, `IsConicFlexing`,
    `IsConicRigid`.
  - `\label{eq: Derivative of the preservation of a PSR}`,
    `\label{eq: Derivative of the preservation of a PSR in 0}`,
    `\label{eq: Arc infinitesimal constraint}` (L198–212):
    `arc_infinitesimal_constraint_of_hasDerivAt`, `IsAdmissibleConicVelocity`.
  - `\label{eq: Decomposition B}` (L215–221): `conicEuclideanBlock`, `conicDistDiag`,
    `digraphIncidenceTranspose`, `conicBiasBlock`, `conicRigidityMatrix`, `conicRigidityMap`,
    `IsTrivialConicVelocity`, `trivialConicVelocitySubmodule`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2207_03310

/-! ### Conic Configurations, Pseudo-Ranges, and Congruence -/

section PseudoRangeAndCongruence

variable {V : Type*} {d : ℕ}

/-- A $d$-dimensional conic framework $(\Gamma, p)$ on vertex set $V$ consists of a loopless
directed graph $\Gamma$ together with a configuration
$p \colon V \to \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d) \times \mathbb{R}$. -/
structure ConicFramework (V : Type*) (d : ℕ) where
  /-- The underlying simple directed graph of pseudo-range constraints. -/
  graph : Digraph V
  /-- Simplicity (looplessness) of the directed graph. -/
  isLoopless : graph.IsLoopless
  /-- Assignment $u \mapsto (x_u, \beta_u)$ of spatial coordinates and clock biases. -/
  config : V → EuclideanSpace ℝ (Fin d) × ℝ

/-- Spatial configuration $u \mapsto x_u \in \mathbb{R}^d$ extracted from a conic configuration. -/
def spatialPos (p : V → EuclideanSpace ℝ (Fin d) × ℝ) (u : V) : EuclideanSpace ℝ (Fin d) :=
  (p u).1

/-- Definitional equation for `spatialPos`. -/
theorem spatialPos_def (p : V → EuclideanSpace ℝ (Fin d) × ℝ) :
    spatialPos p = fun u ↦ (p u).1 := by rfl

@[simp]
theorem spatialPos_apply (p : V → EuclideanSpace ℝ (Fin d) × ℝ) (u : V) :
    spatialPos p u = (p u).1 := by rfl

/-- Clock-bias assignment $u \mapsto \beta_u \in \mathbb{R}$ extracted from a conic
configuration. -/
def clockBias (p : V → EuclideanSpace ℝ (Fin d) × ℝ) (u : V) : ℝ :=
  (p u).2

/-- Definitional equation for `clockBias`. -/
theorem clockBias_def (p : V → EuclideanSpace ℝ (Fin d) × ℝ) :
    clockBias p = fun u ↦ (p u).2 := by rfl

@[simp]
theorem clockBias_apply (p : V → EuclideanSpace ℝ (Fin d) × ℝ) (u : V) :
    clockBias p u = (p u).2 := by rfl

/-- The asymmetrical pseudo-range $r((x_e, \beta_e), (x_r, \beta_r)) = \|x_e - x_r\| + \beta_r -
\beta_e$ from emitter state $a$ to receiver state $b$. -/
noncomputable def pseudoRange (a b : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  ‖a.1 - b.1‖ + b.2 - a.2

/-- Definitional equation for `pseudoRange`. -/
theorem pseudoRange_def (a b : EuclideanSpace ℝ (Fin d) × ℝ) :
    pseudoRange a b = ‖a.1 - b.1‖ + b.2 - a.2 := by rfl

@[simp]
theorem pseudoRange_apply (a b : EuclideanSpace ℝ (Fin d) × ℝ) :
    pseudoRange a b = ‖a.1 - b.1‖ + b.2 - a.2 := by rfl

/-- The pseudo-range from any state to itself vanishes. -/
theorem pseudoRange_self (a : EuclideanSpace ℝ (Fin d) × ℝ) : pseudoRange a a = 0 := by
  simp [pseudoRange_apply]

/-- Half the sum of the two symmetrical pseudo-ranges between $a$ and $b$ recovers the Euclidean
distance $\|a_1 - b_1\|$. -/
theorem norm_sub_eq_half_add_pseudoRange (a b : EuclideanSpace ℝ (Fin d) × ℝ) :
    ‖a.1 - b.1‖ = (pseudoRange a b + pseudoRange b a) / 2 := by
  have hsymm : ‖b.1 - a.1‖ = ‖a.1 - b.1‖ := norm_sub_rev b.1 a.1
  simp only [pseudoRange_apply, hsymm]
  ring

/-- Half the difference of the two symmetrical pseudo-ranges between $a$ and $b$ recovers the clock
bias difference $a_2 - b_2$. -/
theorem bias_sub_eq_half_sub_pseudoRange (a b : EuclideanSpace ℝ (Fin d) × ℝ) :
    a.2 - b.2 = (pseudoRange b a - pseudoRange a b) / 2 := by
  have hsymm : ‖b.1 - a.1‖ = ‖a.1 - b.1‖ := norm_sub_rev b.1 a.1
  simp only [pseudoRange_apply, hsymm]
  ring

/-- Two conic configurations $p, p'$ on $V$ are congruent if all pairwise pseudo-ranges agree:
$\forall u, w \in V,\; r(p_u, p_w) = r(p'_u, p'_w)$. -/
def AreConicCongruent (p p' : V → EuclideanSpace ℝ (Fin d) × ℝ) : Prop :=
  ∀ u w : V, pseudoRange (p u) (p w) = pseudoRange (p' u) (p' w)

/-- Definitional equation for `AreConicCongruent`. -/
theorem areConicCongruent_def (p p' : V → EuclideanSpace ℝ (Fin d) × ℝ) :
    AreConicCongruent p p' = ∀ u w : V, pseudoRange (p u) (p w) = pseudoRange (p' u) (p' w) := by
  rfl

/-- Unfolding characterization of `AreConicCongruent`. -/
theorem areConicCongruent_iff {p p' : V → EuclideanSpace ℝ (Fin d) × ℝ} :
    AreConicCongruent p p' ↔ ∀ u w : V, pseudoRange (p u) (p w) = pseudoRange (p' u) (p' w) := by
  rfl

/-- Reflexivity of conic congruence. -/
@[refl]
theorem AreConicCongruent.refl (p : V → EuclideanSpace ℝ (Fin d) × ℝ) : AreConicCongruent p p :=
  fun _ _ ↦ rfl

/-- Symmetry of conic congruence. -/
@[symm]
theorem AreConicCongruent.symm {p p' : V → EuclideanSpace ℝ (Fin d) × ℝ}
    (h : AreConicCongruent p p') : AreConicCongruent p' p :=
  fun u w ↦ (h u w).symm

/-- Transitivity of conic congruence. -/
@[trans]
theorem AreConicCongruent.trans {p p' p'' : V → EuclideanSpace ℝ (Fin d) × ℝ}
    (h₁ : AreConicCongruent p p') (h₂ : AreConicCongruent p' p'') : AreConicCongruent p p'' :=
  fun u w ↦ (h₁ u w).trans (h₂ u w)

/-- Conic congruence is equivalent to Euclidean congruence of spatial positions together with
equality of all pairwise bias differences. -/
theorem areConicCongruent_iff_dist_and_bias {p p' : V → EuclideanSpace ℝ (Fin d) × ℝ} :
    AreConicCongruent p p' ↔
      EuclideanGeometry.AreFrameworkCongruent (spatialPos p) (spatialPos p') ∧
        ∀ u w : V, clockBias p u - clockBias p w = clockBias p' u - clockBias p' w := by
  rw [areConicCongruent_iff, EuclideanGeometry.areFrameworkCongruent_iff]
  refine ⟨fun h ↦ ⟨fun u w ↦ ?_, fun u w ↦ ?_⟩, fun ⟨hd, hb⟩ u w ↦ ?_⟩
  · simp only [spatialPos_apply]
    rw [norm_sub_eq_half_add_pseudoRange (p u) (p w),
      norm_sub_eq_half_add_pseudoRange (p' u) (p' w), h u w, h w u]
  · simp only [clockBias_apply]
    rw [bias_sub_eq_half_sub_pseudoRange (p u) (p w),
      bias_sub_eq_half_sub_pseudoRange (p' u) (p' w), h u w, h w u]
  · have hbwu : (p u).2 - (p w).2 = (p' u).2 - (p' w).2 := hb u w
    have hduw : ‖(p u).1 - (p w).1‖ = ‖(p' u).1 - (p' w).1‖ := hd u w
    simp only [pseudoRange_apply]
    linarith

/-- Applying an ambient Euclidean affine isometry to spatial positions and adding a uniform shift
to all clock biases yields a congruent conic configuration. -/
theorem areConicCongruent_of_affineIsometryEquiv_and_shift
    (p : V → EuclideanSpace ℝ (Fin d) × ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    AreConicCongruent p (fun u ↦ (Φ (p u).1, (p u).2 + c)) := by
  rw [areConicCongruent_iff_dist_and_bias]
  exact ⟨EuclideanGeometry.areFrameworkCongruent_of_affineIsometryEquiv (spatialPos p) Φ,
    fun u w ↦ by simp⟩

end PseudoRangeAndCongruence

/-! ### Continuous Motions, Flexings, Rigidity, and First-Order Differentiation -/

section MotionsAndRigidity

variable {V : Type*} {d : ℕ}

/-- A continuous motion from $(\Gamma, p)$ to $(\Gamma, p')$ is a map
$P \colon [0, 1] \to V \to \mathbb{R}^d \times \mathbb{R}$ starting at $p$, ending at $p'$,
continuous in $t$ for each vertex $u$, and preserving the pseudo-ranges along all arcs of
$\Gamma$. -/
def IsConicMotion (Γ : Digraph V) (p p' : V → EuclideanSpace ℝ (Fin d) × ℝ)
    (P : Set.Icc (0 : ℝ) 1 → V → EuclideanSpace ℝ (Fin d) × ℝ) : Prop :=
  (∀ u : V, P ⟨0, ⟨le_rfl, zero_le_one⟩⟩ u = p u ∧ P ⟨1, ⟨zero_le_one, le_rfl⟩⟩ u = p' u) ∧
    (∀ u : V, Continuous fun t ↦ P t u) ∧
    ∀ u w : V, Γ.Adj u w → ∀ t : Set.Icc (0 : ℝ) 1,
      pseudoRange (P t u) (P t w) = pseudoRange (p u) (p w)

/-- Definitional equation for `IsConicMotion`. -/
theorem isConicMotion_def (Γ : Digraph V) (p p' : V → EuclideanSpace ℝ (Fin d) × ℝ)
    (P : Set.Icc (0 : ℝ) 1 → V → EuclideanSpace ℝ (Fin d) × ℝ) :
    IsConicMotion Γ p p' P =
      ((∀ u : V, P ⟨0, ⟨le_rfl, zero_le_one⟩⟩ u = p u ∧ P ⟨1, ⟨zero_le_one, le_rfl⟩⟩ u = p' u) ∧
        (∀ u : V, Continuous fun t ↦ P t u) ∧
        ∀ u w : V, Γ.Adj u w → ∀ t : Set.Icc (0 : ℝ) 1,
          pseudoRange (P t u) (P t w) = pseudoRange (p u) (p w)) := by rfl

/-- Unfolding characterization of `IsConicMotion`. -/
theorem isConicMotion_iff {Γ : Digraph V} {p p' : V → EuclideanSpace ℝ (Fin d) × ℝ}
    {P : Set.Icc (0 : ℝ) 1 → V → EuclideanSpace ℝ (Fin d) × ℝ} :
    IsConicMotion Γ p p' P ↔
      (∀ u : V, P ⟨0, ⟨le_rfl, zero_le_one⟩⟩ u = p u ∧ P ⟨1, ⟨zero_le_one, le_rfl⟩⟩ u = p' u) ∧
        (∀ u : V, Continuous fun t ↦ P t u) ∧
        ∀ u w : V, Γ.Adj u w → ∀ t : Set.Icc (0 : ℝ) 1,
          pseudoRange (P t u) (P t w) = pseudoRange (p u) (p w) := by rfl

/-- A flexing of $(\Gamma, p)$ is a motion starting at $(\Gamma, p)$ such that for every
$t \in (0, 1]$, $(\Gamma, P(t))$ and $(\Gamma, p)$ are not congruent. -/
def IsConicFlexing (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin d) × ℝ)
    (P : Set.Icc (0 : ℝ) 1 → V → EuclideanSpace ℝ (Fin d) × ℝ) : Prop :=
  (∃ p' : V → EuclideanSpace ℝ (Fin d) × ℝ, IsConicMotion Γ p p' P) ∧
    ∀ t : Set.Icc (0 : ℝ) 1, (0 : ℝ) < t.1 → ¬ AreConicCongruent (P t) p

/-- Definitional equation for `IsConicFlexing`. -/
theorem isConicFlexing_def (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin d) × ℝ)
    (P : Set.Icc (0 : ℝ) 1 → V → EuclideanSpace ℝ (Fin d) × ℝ) :
    IsConicFlexing Γ p P =
      ((∃ p' : V → EuclideanSpace ℝ (Fin d) × ℝ, IsConicMotion Γ p p' P) ∧
        ∀ t : Set.Icc (0 : ℝ) 1, (0 : ℝ) < t.1 → ¬ AreConicCongruent (P t) p) := by rfl

/-- Unfolding characterization of `IsConicFlexing`. -/
theorem isConicFlexing_iff {Γ : Digraph V} {p : V → EuclideanSpace ℝ (Fin d) × ℝ}
    {P : Set.Icc (0 : ℝ) 1 → V → EuclideanSpace ℝ (Fin d) × ℝ} :
    IsConicFlexing Γ p P ↔
      (∃ p' : V → EuclideanSpace ℝ (Fin d) × ℝ, IsConicMotion Γ p p' P) ∧
        ∀ t : Set.Icc (0 : ℝ) 1, (0 : ℝ) < t.1 → ¬ AreConicCongruent (P t) p := by rfl

/-- A conic framework $(\Gamma, p)$ is rigid if it admits no flexing. -/
def IsConicRigid (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin d) × ℝ) : Prop :=
  ¬ ∃ P : Set.Icc (0 : ℝ) 1 → V → EuclideanSpace ℝ (Fin d) × ℝ, IsConicFlexing Γ p P

/-- Definitional equation for `IsConicRigid`. -/
theorem isConicRigid_def (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin d) × ℝ) :
    IsConicRigid Γ p =
      ¬ ∃ P : Set.Icc (0 : ℝ) 1 → V → EuclideanSpace ℝ (Fin d) × ℝ, IsConicFlexing Γ p P := by rfl

/-- Unfolding characterization of `IsConicRigid`. -/
theorem isConicRigid_iff {Γ : Digraph V} {p : V → EuclideanSpace ℝ (Fin d) × ℝ} :
    IsConicRigid Γ p ↔
      ¬ ∃ P : Set.Icc (0 : ℝ) 1 → V → EuclideanSpace ℝ (Fin d) × ℝ, IsConicFlexing Γ p P := by rfl

/-- Adding arcs to $\Gamma$ preserves continuous conic rigidity. -/
theorem IsConicRigid.mono {Γ₁ Γ₂ : Digraph V} (hle : Γ₁ ≤ Γ₂)
    {p : V → EuclideanSpace ℝ (Fin d) × ℝ} (h : IsConicRigid Γ₁ p) : IsConicRigid Γ₂ p := by
  rw [isConicRigid_iff] at h ⊢
  rintro ⟨P, ⟨p', h01, hcont, hpres⟩, hnc⟩
  exact h ⟨P, ⟨p', h01, hcont, fun u w hadj ↦ hpres u w (hle hadj)⟩, hnc⟩

/-- First-order derivative of a smooth trajectory preserving a pseudo-range between distinct
spatial positions $x_u(t) \neq x_w(t)$:
$\frac{\langle x_u(t) - x_w(t), v_u(t) - v_w(t)\rangle}{\|x_u(t) - x_w(t)\|} + \alpha_w(t) -
\alpha_u(t) = 0$, and hence the cleared-denominator infinitesimal constraint holds. -/
theorem arc_infinitesimal_constraint_of_hasDerivAt
    {x_u x_w : ℝ → EuclideanSpace ℝ (Fin d)} {β_u β_w : ℝ → ℝ}
    {v_u v_w : EuclideanSpace ℝ (Fin d)} {α_u α_w : ℝ} {t₀ ρ : ℝ}
    (hne : x_u t₀ ≠ x_w t₀)
    (hxu : HasDerivAt x_u v_u t₀) (hxw : HasDerivAt x_w v_w t₀)
    (hβu : HasDerivAt β_u α_u t₀) (hβw : HasDerivAt β_w α_w t₀)
    (hpres : ∀ t : ℝ, pseudoRange (x_u t, β_u t) (x_w t, β_w t) = ρ) :
    ⟪x_u t₀ - x_w t₀, v_u - v_w⟫_ℝ / ‖x_u t₀ - x_w t₀‖ + α_w - α_u = 0 ∧
      ⟪x_u t₀ - x_w t₀, v_u - v_w⟫_ℝ + ‖x_u t₀ - x_w t₀‖ * (α_w - α_u) = 0 := by
  have hsub_ne : x_u t₀ - x_w t₀ ≠ 0 := sub_ne_zero.mpr hne
  have hnorm_ne : ‖x_u t₀ - x_w t₀‖ ≠ 0 := norm_ne_zero_iff.mpr hsub_ne
  have hnorm : HasDerivAt (fun t ↦ ‖x_u t - x_w t‖)
      (⟪x_u t₀ - x_w t₀, v_u - v_w⟫_ℝ / ‖x_u t₀ - x_w t₀‖) t₀ := by
    have hsq := ((hxu.sub hxw).norm_sq).sqrt (sq_pos_of_ne_zero hnorm_ne).ne'
    have hfun : (fun t ↦ √(‖(x_u - x_w) t‖ ^ 2)) = fun t ↦ ‖x_u t - x_w t‖ :=
      funext fun t ↦ Real.sqrt_sq (norm_nonneg _)
    have hval : 2 * ⟪(x_u - x_w) t₀, v_u - v_w⟫_ℝ / (2 * √(‖(x_u - x_w) t₀‖ ^ 2)) =
        ⟪x_u t₀ - x_w t₀, v_u - v_w⟫_ℝ / ‖x_u t₀ - x_w t₀‖ := by
      simp only [Pi.sub_apply, Real.sqrt_sq (norm_nonneg _)]
      field_simp [hnorm_ne]
    rwa [hfun, hval] at hsq
  have hpsr : HasDerivAt (fun t ↦ pseudoRange (x_u t, β_u t) (x_w t, β_w t))
      (⟪x_u t₀ - x_w t₀, v_u - v_w⟫_ℝ / ‖x_u t₀ - x_w t₀‖ + α_w - α_u) t₀ :=
    ((hnorm.add hβw).sub hβu).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ rfl)
  have hconst : HasDerivAt (fun t ↦ pseudoRange (x_u t, β_u t) (x_w t, β_w t)) 0 t₀ :=
    (hasDerivAt_const t₀ ρ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ hpres t)
  have hdiv : ⟪x_u t₀ - x_w t₀, v_u - v_w⟫_ℝ / ‖x_u t₀ - x_w t₀‖ + α_w - α_u = 0 :=
    hpsr.unique hconst
  refine ⟨hdiv, ?_⟩
  have hmul := congrArg (· * ‖x_u t₀ - x_w t₀‖) hdiv
  simp only [zero_mul] at hmul
  have hclear : (⟪x_u t₀ - x_w t₀, v_u - v_w⟫_ℝ / ‖x_u t₀ - x_w t₀‖ + α_w - α_u) *
      ‖x_u t₀ - x_w t₀‖ =
      ⟪x_u t₀ - x_w t₀, v_u - v_w⟫_ℝ + ‖x_u t₀ - x_w t₀‖ * (α_w - α_u) := by
    field_simp [hnorm_ne]
    ring
  exact hclear.symm.trans hmul

end MotionsAndRigidity

/-! ### Conic Rigidity Matrix, Blocks, and Admissible / Trivial Velocities -/

section RigidityMatrix

variable {V : Type*} {d : ℕ}

/-- Spatial Euclidean block $M_e(\Gamma, p)$ of the conic rigidity matrix, indexed by directed arcs
$e = (u, w)$ of $\Gamma$ and spatial coordinate pairs $(z, i) \in V \times \mathrm{Fin}\,d$. -/
noncomputable def conicEuclideanBlock (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin d) × ℝ) :
    Matrix {e : V × V // Γ.Adj e.1 e.2} (V × Fin d) ℝ := by
  classical
  exact Matrix.of fun e zi ↦
    (if zi.1 = e.1.1 then (p e.1.1).1 zi.2 - (p e.1.2).1 zi.2 else 0) +
      (if zi.1 = e.1.2 then (p e.1.2).1 zi.2 - (p e.1.1).1 zi.2 else 0)

@[simp]
theorem conicEuclideanBlock_apply [DecidableEq V] (Γ : Digraph V)
    (p : V → EuclideanSpace ℝ (Fin d) × ℝ) (e : {e : V × V // Γ.Adj e.1 e.2}) (zi : V × Fin d) :
    conicEuclideanBlock Γ p e zi =
      (if zi.1 = e.1.1 then (p e.1.1).1 zi.2 - (p e.1.2).1 zi.2 else 0) +
        (if zi.1 = e.1.2 then (p e.1.2).1 zi.2 - (p e.1.1).1 zi.2 else 0) := by
  dsimp [conicEuclideanBlock]
  congr 1 <;> split_ifs <;> rfl

/-- Diagonal matrix $D(\Gamma, p) = \mathrm{diag}(\|x_u - x_w\|)_{uw \in E}$ of inter-agent spatial
distances along the arcs of $\Gamma$. -/
noncomputable def conicDistDiag (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin d) × ℝ) :
    Matrix {e : V × V // Γ.Adj e.1 e.2} {e : V × V // Γ.Adj e.1 e.2} ℝ := by
  classical exact Matrix.diagonal fun e ↦ ‖(p e.1.1).1 - (p e.1.2).1‖

@[simp]
theorem conicDistDiag_apply_self (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin d) × ℝ)
    (e : {e : V × V // Γ.Adj e.1 e.2}) :
    conicDistDiag Γ p e e = ‖(p e.1.1).1 - (p e.1.2).1‖ := by
  classical
  dsimp [conicDistDiag, Matrix.diagonal]
  rw [ite_eq_left_iff]
  exact fun h ↦ (h rfl).elim

/-- Off-diagonal entries of `conicDistDiag` vanish. -/
theorem conicDistDiag_apply_of_ne (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin d) × ℝ)
    {e₁ e₂ : {e : V × V // Γ.Adj e.1 e.2}} (hne : e₁ ≠ e₂) :
    conicDistDiag Γ p e₁ e₂ = 0 := by
  classical
  dsimp [conicDistDiag, Matrix.diagonal]
  rw [ite_eq_right_iff]
  exact fun h ↦ (hne h).elim

/-- Transpose $B(\Gamma)$ of the directed incidence matrix of $\Gamma$, with row $e = (u, w)$
having $-1$ at $u$, $+1$ at $w$ (when $u \neq w$), and $0$ elsewhere, so $(B(\Gamma)\alpha)_{uw} =
\alpha_w - \alpha_u$. -/
noncomputable def digraphIncidenceTranspose (Γ : Digraph V) :
    Matrix {e : V × V // Γ.Adj e.1 e.2} V ℝ := by
  classical
  exact Matrix.of fun e z ↦
    (if z = e.1.2 then (1 : ℝ) else 0) - (if z = e.1.1 then (1 : ℝ) else 0)

@[simp]
theorem digraphIncidenceTranspose_apply [DecidableEq V] (Γ : Digraph V)
    (e : {e : V × V // Γ.Adj e.1 e.2}) (z : V) :
    digraphIncidenceTranspose Γ e z =
      (if z = e.1.2 then (1 : ℝ) else 0) - (if z = e.1.1 then (1 : ℝ) else 0) := by
  dsimp [digraphIncidenceTranspose]
  congr 1 <;> split_ifs <;> rfl

/-- Bias block $B(\Gamma, p) = D(\Gamma, p)\,B(\Gamma)$ of the conic rigidity matrix. -/
noncomputable def conicBiasBlock [Fintype V] (Γ : Digraph V)
    (p : V → EuclideanSpace ℝ (Fin d) × ℝ) :
    Matrix {e : V × V // Γ.Adj e.1 e.2} V ℝ := by
  classical
  let _ : Fintype {e : V × V // Γ.Adj e.1 e.2} := Subtype.fintype _
  exact conicDistDiag Γ p * digraphIncidenceTranspose Γ

/-- Factorization $B(\Gamma, p) = D(\Gamma, p)\,B(\Gamma)$ when the arc subtype carries a `Fintype`
instance. -/
theorem conicBiasBlock_eq_mul [Fintype V] (Γ : Digraph V) [Fintype {e : V × V // Γ.Adj e.1 e.2}]
    (p : V → EuclideanSpace ℝ (Fin d) × ℝ) :
    conicBiasBlock Γ p = conicDistDiag Γ p * digraphIncidenceTranspose Γ := by
  ext e z
  dsimp [conicBiasBlock, Matrix.mul_apply]
  exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ ↦ rfl

@[simp]
theorem conicBiasBlock_apply [Fintype V] [DecidableEq V] (Γ : Digraph V)
    (p : V → EuclideanSpace ℝ (Fin d) × ℝ) (e : {e : V × V // Γ.Adj e.1 e.2}) (z : V) :
    conicBiasBlock Γ p e z =
      ‖(p e.1.1).1 - (p e.1.2).1‖ *
        ((if z = e.1.2 then (1 : ℝ) else 0) - (if z = e.1.1 then (1 : ℝ) else 0)) := by
  classical
  let _ : Fintype {e : V × V // Γ.Adj e.1 e.2} := Subtype.fintype _
  rw [conicBiasBlock_eq_mul, Matrix.mul_apply,
    Finset.sum_eq_single e (fun e' _ he' ↦ by simp [conicDistDiag_apply_of_ne Γ p he'.symm])
      (fun he ↦ (he (Finset.mem_univ e)).elim),
    conicDistDiag_apply_self, digraphIncidenceTranspose_apply]

/-- The conic rigidity matrix $M(\Gamma, p) = [M_e(\Gamma, p)\;\; B(\Gamma, p)]$ with rows indexed
by the arcs of $\Gamma$ and columns indexed by $(V \times \mathrm{Fin}\,d) \oplus V$. -/
noncomputable def conicRigidityMatrix [Fintype V] (Γ : Digraph V)
    (p : V → EuclideanSpace ℝ (Fin d) × ℝ) :
    Matrix {e : V × V // Γ.Adj e.1 e.2} ((V × Fin d) ⊕ V) ℝ :=
  Matrix.of fun e ↦ Sum.elim (conicEuclideanBlock Γ p e) (conicBiasBlock Γ p e)

/-- Definitional column-block decomposition of `conicRigidityMatrix`. -/
theorem conicRigidityMatrix_def [Fintype V] (Γ : Digraph V)
    (p : V → EuclideanSpace ℝ (Fin d) × ℝ) :
    conicRigidityMatrix Γ p =
      Matrix.of fun e ↦ Sum.elim (conicEuclideanBlock Γ p e) (conicBiasBlock Γ p e) := by rfl

@[simp]
theorem conicRigidityMatrix_apply_inl [Fintype V] (Γ : Digraph V)
    (p : V → EuclideanSpace ℝ (Fin d) × ℝ) (e : {e : V × V // Γ.Adj e.1 e.2}) (zi : V × Fin d) :
    conicRigidityMatrix Γ p e (Sum.inl zi) = conicEuclideanBlock Γ p e zi := by rfl

@[simp]
theorem conicRigidityMatrix_apply_inr [Fintype V] (Γ : Digraph V)
    (p : V → EuclideanSpace ℝ (Fin d) × ℝ) (e : {e : V × V // Γ.Adj e.1 e.2}) (z : V) :
    conicRigidityMatrix Γ p e (Sum.inr z) = conicBiasBlock Γ p e z := by rfl

/-- Canonical linear equivalence stacking a spatial velocity $v \colon V \to \mathbb{R}^d$ and bias
velocity $\alpha \colon V \to \mathbb{R}$ into a column vector indexed by
$(V \times \mathrm{Fin}\,d) \oplus V$. -/
def stackConicVelocityEquiv :
    ((V → EuclideanSpace ℝ (Fin d)) × (V → ℝ)) ≃ₗ[ℝ] (((V × Fin d) ⊕ V) → ℝ) where
  toFun q := Sum.elim (fun zi ↦ q.1 zi.1 zi.2) q.2
  map_add' q₁ q₂ := by ext (zi | z) <;> simp
  map_smul' r q := by ext (zi | z) <;> simp
  invFun f := (fun u ↦ WithLp.toLp 2 fun i ↦ f (Sum.inl (u, i)), fun u ↦ f (Sum.inr u))
  left_inv q := by
    ext u i
    · rfl
    · rfl
  right_inv f := by ext (⟨u, i⟩ | u) <;> simp

@[simp]
theorem stackConicVelocityEquiv_apply_inl (q : (V → EuclideanSpace ℝ (Fin d)) × (V → ℝ))
    (zi : V × Fin d) : stackConicVelocityEquiv q (Sum.inl zi) = q.1 zi.1 zi.2 := by rfl

@[simp]
theorem stackConicVelocityEquiv_apply_inr (q : (V → EuclideanSpace ℝ (Fin d)) × (V → ℝ)) (z : V) :
    stackConicVelocityEquiv q (Sum.inr z) = q.2 z := by rfl

/-- Linear operator form of the conic rigidity matrix mapping instantaneous velocity pairs
$(v, \alpha)$ to arc constraints
$e = (u, w) \mapsto \langle x_u - x_w, v_u - v_w\rangle + \|x_u - x_w\|\,(\alpha_w - \alpha_u)$. -/
noncomputable def conicRigidityMap (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin d) × ℝ) :
    ((V → EuclideanSpace ℝ (Fin d)) × (V → ℝ)) →ₗ[ℝ] ({e : V × V // Γ.Adj e.1 e.2} → ℝ) where
  toFun q e :=
    ⟪(p e.1.1).1 - (p e.1.2).1, q.1 e.1.1 - q.1 e.1.2⟫_ℝ +
      ‖(p e.1.1).1 - (p e.1.2).1‖ * (q.2 e.1.2 - q.2 e.1.1)
  map_add' q₁ q₂ := by
    ext e
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    rw [show q₁.1 e.1.1 + q₂.1 e.1.1 - (q₁.1 e.1.2 + q₂.1 e.1.2) =
        (q₁.1 e.1.1 - q₁.1 e.1.2) + (q₂.1 e.1.1 - q₂.1 e.1.2) by abel, inner_add_right]
    ring
  map_smul' r q := by
    ext e
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← smul_sub, inner_smul_right]
    ring

/-- Definitional equation for `conicRigidityMap`. -/
theorem conicRigidityMap_def (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin d) × ℝ) :
    (conicRigidityMap Γ p :
      ((V → EuclideanSpace ℝ (Fin d)) × (V → ℝ)) → ({e : V × V // Γ.Adj e.1 e.2} → ℝ)) =
      fun q e ↦ ⟪(p e.1.1).1 - (p e.1.2).1, q.1 e.1.1 - q.1 e.1.2⟫_ℝ +
        ‖(p e.1.1).1 - (p e.1.2).1‖ * (q.2 e.1.2 - q.2 e.1.1) := by rfl

@[simp]
theorem conicRigidityMap_apply (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin d) × ℝ)
    (q : (V → EuclideanSpace ℝ (Fin d)) × (V → ℝ)) (e : {e : V × V // Γ.Adj e.1 e.2}) :
    conicRigidityMap Γ p q e =
      ⟪(p e.1.1).1 - (p e.1.2).1, q.1 e.1.1 - q.1 e.1.2⟫_ℝ +
        ‖(p e.1.1).1 - (p e.1.2).1‖ * (q.2 e.1.2 - q.2 e.1.1) := by rfl

/-- Multiplying `conicRigidityMatrix Γ p` by a stacked velocity vector agrees with
`conicRigidityMap Γ p`. -/
theorem conicRigidityMatrix_mulVec_stack [Fintype V] (Γ : Digraph V)
    (p : V → EuclideanSpace ℝ (Fin d) × ℝ) (q : (V → EuclideanSpace ℝ (Fin d)) × (V → ℝ)) :
    (conicRigidityMatrix Γ p) *ᵥ stackConicVelocityEquiv q = conicRigidityMap Γ p q := by
  classical
  ext ⟨⟨u, w⟩, huw⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    conicRigidityMatrix_apply_inl, conicRigidityMatrix_apply_inr, stackConicVelocityEquiv_apply_inl,
    stackConicVelocityEquiv_apply_inr, conicEuclideanBlock_apply, conicBiasBlock_apply,
    conicRigidityMap_apply]
  have hspatial :
      (∑ z : V, ∑ i : Fin d,
          ((if z = u then (p u).1 i - (p w).1 i else 0) +
            (if z = w then (p w).1 i - (p u).1 i else 0)) * q.1 z i) =
        ⟪(p u).1 - (p w).1, q.1 u - q.1 w⟫_ℝ := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun z i ↦ (if z = w then (p w).1 i - (p u).1 i else 0) * q.1 z i),
      ← Finset.sum_add_distrib]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h₁ : (∑ z : V, (if z = u then (p u).1 i - (p w).1 i else 0) * q.1 z i) =
        ((p u).1 i - (p w).1 i) * q.1 u i := by
      rw [Finset.sum_eq_single u (fun z _ hzu ↦ by simp [hzu])
        (fun hu ↦ (hu (Finset.mem_univ u)).elim)]
      simp
    have h₂ : (∑ z : V, (if z = w then (p w).1 i - (p u).1 i else 0) * q.1 z i) =
        ((p w).1 i - (p u).1 i) * q.1 w i := by
      rw [Finset.sum_eq_single w (fun z _ hzw ↦ by simp [hzw])
        (fun hw ↦ (hw (Finset.mem_univ w)).elim)]
      simp
    rw [h₁, h₂]
    ring
  have hbias :
      (∑ z : V, ‖(p u).1 - (p w).1‖ *
          ((if z = w then (1 : ℝ) else 0) - (if z = u then (1 : ℝ) else 0)) * q.2 z) =
        ‖(p u).1 - (p w).1‖ * (q.2 w - q.2 u) := by
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
    have h₁ : (∑ z : V, ‖(p u).1 - (p w).1‖ * (if z = w then (1 : ℝ) else 0) * q.2 z) =
        ‖(p u).1 - (p w).1‖ * q.2 w := by
      rw [Finset.sum_eq_single w (fun z _ hzw ↦ by simp [hzw])
        (fun hw ↦ (hw (Finset.mem_univ w)).elim)]
      simp
    have h₂ : (∑ z : V, ‖(p u).1 - (p w).1‖ * (if z = u then (1 : ℝ) else 0) * q.2 z) =
        ‖(p u).1 - (p w).1‖ * q.2 u := by
      rw [Finset.sum_eq_single u (fun z _ hzu ↦ by simp [hzu])
        (fun hu ↦ (hu (Finset.mem_univ u)).elim)]
      simp
    rw [h₁, h₂]
  rw [hspatial, hbias]

/-- Operator-composition form of `conicRigidityMatrix_mulVec_stack`. -/
theorem conicRigidityMatrix_mulVecLin_comp_stack [Fintype V] (Γ : Digraph V)
    (p : V → EuclideanSpace ℝ (Fin d) × ℝ) :
    (conicRigidityMatrix Γ p).mulVecLin.comp stackConicVelocityEquiv.toLinearMap =
      conicRigidityMap Γ p :=
  LinearMap.ext (conicRigidityMatrix_mulVec_stack Γ p)

/-- Matrix rank of `conicRigidityMatrix Γ p` equals the `finrank` of the range of
`conicRigidityMap Γ p`. -/
theorem rank_conicRigidityMatrix_eq_finrank_range [Fintype V] (Γ : Digraph V)
    (p : V → EuclideanSpace ℝ (Fin d) × ℝ) :
    (conicRigidityMatrix Γ p).rank = Module.finrank ℝ (LinearMap.range (conicRigidityMap Γ p)) := by
  rw [Matrix.rank, ← conicRigidityMatrix_mulVecLin_comp_stack Γ p,
    LinearMap.range_comp_of_range_eq_top _ stackConicVelocityEquiv.range]

/-- An instantaneous velocity vector $q = (v, \alpha)$ is admissible for $(\Gamma, p)$ if
$\langle x_u - x_w, v_u - v_w\rangle + \|x_u - x_w\|\,(\alpha_w - \alpha_u) = 0$ on every arc
$uw$ of $\Gamma$. -/
def IsAdmissibleConicVelocity (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin d) × ℝ)
    (q : (V → EuclideanSpace ℝ (Fin d)) × (V → ℝ)) : Prop :=
  conicRigidityMap Γ p q = 0

/-- Definitional equation for `IsAdmissibleConicVelocity`. -/
theorem isAdmissibleConicVelocity_def (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin d) × ℝ)
    (q : (V → EuclideanSpace ℝ (Fin d)) × (V → ℝ)) :
    IsAdmissibleConicVelocity Γ p q = (conicRigidityMap Γ p q = 0) := by rfl

/-- Pointwise arc characterization of `IsAdmissibleConicVelocity`. -/
theorem isAdmissibleConicVelocity_iff {Γ : Digraph V} {p : V → EuclideanSpace ℝ (Fin d) × ℝ}
    {q : (V → EuclideanSpace ℝ (Fin d)) × (V → ℝ)} :
    IsAdmissibleConicVelocity Γ p q ↔
      ∀ u w : V, Γ.Adj u w →
        ⟪(p u).1 - (p w).1, q.1 u - q.1 w⟫_ℝ + ‖(p u).1 - (p w).1‖ * (q.2 w - q.2 u) = 0 := by
  rw [isAdmissibleConicVelocity_def, funext_iff]
  exact ⟨fun h u w huw ↦ h ⟨(u, w), huw⟩, fun h ⟨⟨u, w⟩, huw⟩ ↦ h u w huw⟩

/-- Matrix-vector characterization $M(\Gamma, p) q = 0$ of admissible instantaneous velocities. -/
theorem isAdmissibleConicVelocity_iff_mulVec_eq_zero [Fintype V] {Γ : Digraph V}
    {p : V → EuclideanSpace ℝ (Fin d) × ℝ} {q : (V → EuclideanSpace ℝ (Fin d)) × (V → ℝ)} :
    IsAdmissibleConicVelocity Γ p q ↔
      (conicRigidityMatrix Γ p) *ᵥ stackConicVelocityEquiv q = 0 := by
  rw [isAdmissibleConicVelocity_def, conicRigidityMatrix_mulVec_stack]

/-- Submodule of uniform bias translations $\{\alpha \colon V \to \mathbb{R} \mid \exists c,\;
\forall u,\; \alpha_u = c\}$. -/
def constBiasSubmodule (V : Type*) : Submodule ℝ (V → ℝ) :=
  LinearMap.range (LinearMap.funLeft ℝ ℝ (fun _ : V ↦ ()))

@[simp]
theorem mem_constBiasSubmodule_iff {α : V → ℝ} :
    α ∈ constBiasSubmodule V ↔ ∃ c : ℝ, ∀ u : V, α u = c := by
  simp only [constBiasSubmodule, LinearMap.mem_range, LinearMap.funLeft_apply, funext_iff]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f (), fun u ↦ (hf u).symm⟩, fun ⟨c, hc⟩ ↦ ⟨fun _ ↦ c, fun u ↦ (hc u).symm⟩⟩

/-- On a nonempty vertex set, the space of uniform bias translations is $1$-dimensional. -/
theorem finrank_constBiasSubmodule [Nonempty V] :
    Module.finrank ℝ (constBiasSubmodule V) = 1 := by
  let u₀ : V := Classical.arbitrary V
  let e : ℝ ≃ₗ[ℝ] constBiasSubmodule V :=
    { toFun := fun c ↦ ⟨fun _ ↦ c, mem_constBiasSubmodule_iff.mpr ⟨c, fun _ ↦ rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun α ↦ α.1 u₀
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨α, hα⟩ ↦ Subtype.ext <| funext fun u ↦ by
        obtain ⟨c, hc⟩ := mem_constBiasSubmodule_iff.mp hα
        change α u₀ = α u
        rw [hc u₀, hc u] }
  simpa using e.symm.finrank_eq

/-- An instantaneous velocity vector $q = (v, \alpha)$ is trivial for $p$ if $v$ comes from an
infinitesimal Euclidean rigid motion of $\mathbb{R}^d$ and $\alpha$ is a uniform bias shift. -/
def IsTrivialConicVelocity (p : V → EuclideanSpace ℝ (Fin d) × ℝ)
    (q : (V → EuclideanSpace ℝ (Fin d)) × (V → ℝ)) : Prop :=
  q.1 ∈ EuclideanGeometry.trivialFlexSubmodule (spatialPos p) ∧ q.2 ∈ constBiasSubmodule V

/-- Definitional equation for `IsTrivialConicVelocity`. -/
theorem isTrivialConicVelocity_def (p : V → EuclideanSpace ℝ (Fin d) × ℝ)
    (q : (V → EuclideanSpace ℝ (Fin d)) × (V → ℝ)) :
    IsTrivialConicVelocity p q =
      (q.1 ∈ EuclideanGeometry.trivialFlexSubmodule (spatialPos p) ∧
        q.2 ∈ constBiasSubmodule V) := by rfl

/-- Explicit witness characterization of `IsTrivialConicVelocity`. -/
theorem isTrivialConicVelocity_iff {p : V → EuclideanSpace ℝ (Fin d) × ℝ}
    {q : (V → EuclideanSpace ℝ (Fin d)) × (V → ℝ)} :
    IsTrivialConicVelocity p q ↔
      q.1 ∈ EuclideanGeometry.trivialFlexSubmodule (spatialPos p) ∧
        ∃ c : ℝ, ∀ u : V, q.2 u = c := by
  rw [isTrivialConicVelocity_def, mem_constBiasSubmodule_iff]

/-- Submodule of trivial instantaneous velocity vectors of a conic configuration $p$. -/
noncomputable def trivialConicVelocitySubmodule (p : V → EuclideanSpace ℝ (Fin d) × ℝ) :
    Submodule ℝ ((V → EuclideanSpace ℝ (Fin d)) × (V → ℝ)) :=
  (EuclideanGeometry.trivialFlexSubmodule (spatialPos p)).prod (constBiasSubmodule V)

/-- Definitional equation for `trivialConicVelocitySubmodule`. -/
theorem trivialConicVelocitySubmodule_def (p : V → EuclideanSpace ℝ (Fin d) × ℝ) :
    trivialConicVelocitySubmodule p =
      (EuclideanGeometry.trivialFlexSubmodule (spatialPos p)).prod (constBiasSubmodule V) := by rfl

@[simp]
theorem mem_trivialConicVelocitySubmodule_iff {p : V → EuclideanSpace ℝ (Fin d) × ℝ}
    {q : (V → EuclideanSpace ℝ (Fin d)) × (V → ℝ)} :
    q ∈ trivialConicVelocitySubmodule p ↔ IsTrivialConicVelocity p q := by rfl

/-- Every trivial conic velocity is admissible for every digraph $\Gamma$. -/
theorem IsTrivialConicVelocity.isAdmissibleConicVelocity (Γ : Digraph V)
    {p : V → EuclideanSpace ℝ (Fin d) × ℝ} {q : (V → EuclideanSpace ℝ (Fin d)) × (V → ℝ)}
    (hq : IsTrivialConicVelocity p q) : IsAdmissibleConicVelocity Γ p q := by
  rw [isTrivialConicVelocity_iff] at hq
  rcases hq with ⟨hv, c, hα⟩
  obtain ⟨w, hw, hvw⟩ := EuclideanGeometry.mem_trivialFlexSubmodule_iff.mp hv
  rw [isAdmissibleConicVelocity_iff]
  intro u v _
  have hu : q.1 u = w (p u).1 := (congrFun hvw u).symm
  have hv' : q.1 v = w (p v).1 := (congrFun hvw v).symm
  have horth : ⟪(p u).1 - (p v).1, w (p u).1 - w (p v).1⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact EuclideanGeometry.isInfinitesimalRigidMotion_iff.mp hw (p u).1 (p v).1
  simp [hu, hv', horth, hα u, hα v]

/-- Trivial instantaneous velocities lie in the kernel of `conicRigidityMap Γ p`. -/
theorem trivialConicVelocitySubmodule_le_ker (Γ : Digraph V)
    (p : V → EuclideanSpace ℝ (Fin d) × ℝ) :
    trivialConicVelocitySubmodule p ≤ LinearMap.ker (conicRigidityMap Γ p) := fun _ hq ↦
  (mem_trivialConicVelocitySubmodule_iff.mp hq).isAdmissibleConicVelocity Γ

end RigidityMatrix

end Papers.arxiv_2207_03310
