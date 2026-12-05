module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grand-Clément, Christian Kroer,
   "Solving Optimization Problems with Blackwell Approachability", arXiv:2202.12277,
   https://arxiv.org/abs/2202.12277, DOI: https://doi.org/10.1287/moor.2023.1376. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Subdifferential

/-!
# Repeated-Game Folk Theorems for Convex–Concave Saddle-Point Problems

This module formalizes the repeated-game framework connecting weighted online regret bounds to the
saddle-point duality gap of a convex–concave objective `F : E → H₂ → ℝ` over convex sets
`X ⊆ E` and `Y ⊆ H₂` in arbitrary real inner product spaces (finite- or infinite-dimensional):

1. **Duality gap and weighted time-averages**: `Papers.«arxiv-2202.12277».dualityGap` and
   `Papers.«arxiv-2202.12277».weightedAverage`, together with convexity-preservation
   (`Papers.«arxiv-2202.12277».weightedAverage_mem_of_convex`) and Jensen's inequality
   specializations (`Papers.«arxiv-2202.12277».convexOn_map_weightedAverage_le`,
   `Papers.«arxiv-2202.12277».concaveOn_le_map_weightedAverage`).
2. **Weighted regrets and subdifferentials**: `Papers.«arxiv-2202.12277».weightedRegretMin`,
   `Papers.«arxiv-2202.12277».weightedRegretMax`, and explicit `TauCeti.subdifferential` iff
   characterizations (`Papers.«arxiv-2202.12277».mem_subdifferential_ite_innerₗ_iff`,
   `Papers.«arxiv-2202.12277».neg_mem_subdifferential_ite_innerₗ_neg_iff`) with compactness
   boundedness
   discharges (`Papers.«arxiv-2202.12277».bddBelow_weightedInner_of_isCompact`,
   `Papers.«arxiv-2202.12277».bddAbove_weightedInner_of_isCompact`).
3. **Folk theorems for simultaneous and alternating play**:
   - `Papers.«arxiv-2202.12277».weighted_folk_dualityGap_le` and its compact corollary
     `Papers.«arxiv-2202.12277».weighted_folk_dualityGap_le_of_isCompact`: general weighted Folk
     theorem.
   - `Papers.«arxiv-2202.12277».folk_dualityGap_le` and
     `Papers.«arxiv-2202.12277».folk_dualityGap_le_of_isCompact`:
     uniform-weight specialization.
   - `Papers.«arxiv-2202.12277».alternating_folk_dualityGap_le`,
     `Papers.«arxiv-2202.12277».alternating_folk_dualityGap_le_of_isCompact`, and
     `Papers.«arxiv-2202.12277».alternating_folk_dualityGap_le_of_nonpos`: repaired Folk theorem for
     alternating updates.
4. **Non-vacuity and sharpness witnesses**: concrete active trajectories for the bilinear game
   `F x y = ⟪x, y⟫_ℝ` on the closed unit ball of `EuclideanSpace ℝ (Fin 2)` for weighted, uniform,
   and alternating Folk theorems, together with a counterexample demonstrating necessity of the
   `BddBelow` guard on non-compact domains.

## Main declarations

- `Papers.«arxiv-2202.12277».dualityGap`, `Papers.«arxiv-2202.12277».dualityGap_def`,
  `Papers.«arxiv-2202.12277».dualityGap_apply`,
  `Papers.«arxiv-2202.12277».dualityGap_nonneg_of_mem`,
  `Papers.«arxiv-2202.12277».dualityGap_le_of_forall_sub_le`.
- `Papers.«arxiv-2202.12277».weightedAverage`, `Papers.«arxiv-2202.12277».weightedAverage_def`,
  `Papers.«arxiv-2202.12277».weightedAverage_apply`,
  `Papers.«arxiv-2202.12277».weightedAverage_eq_centerMass`,
  `Papers.«arxiv-2202.12277».weightedAverage_mem_of_convex`,
  `Papers.«arxiv-2202.12277».convexOn_map_weightedAverage_le`,
  `Papers.«arxiv-2202.12277».concaveOn_le_map_weightedAverage`.
- `Papers.«arxiv-2202.12277».weightedRegretMin`, `Papers.«arxiv-2202.12277».weightedRegretMin_def`,
  `Papers.«arxiv-2202.12277».weightedRegretMin_apply`,
  `Papers.«arxiv-2202.12277».weightedRegretMax`,
  `Papers.«arxiv-2202.12277».weightedRegretMax_def`,
  `Papers.«arxiv-2202.12277».weightedRegretMax_apply`,
  `Papers.«arxiv-2202.12277».bddBelow_weightedInner_of_isCompact`,
  `Papers.«arxiv-2202.12277».bddAbove_weightedInner_of_isCompact`,
  `Papers.«arxiv-2202.12277».mem_subdifferential_ite_innerₗ_iff`,
  `Papers.«arxiv-2202.12277».neg_mem_subdifferential_ite_innerₗ_neg_iff`.
- `Papers.«arxiv-2202.12277».weighted_folk_dualityGap_le`,
  `Papers.«arxiv-2202.12277».weighted_folk_dualityGap_le_of_isCompact`,
  `Papers.«arxiv-2202.12277».folk_dualityGap_le`,
  `Papers.«arxiv-2202.12277».folk_dualityGap_le_of_isCompact`,
  `Papers.«arxiv-2202.12277».alternating_folk_dualityGap_le`,
  `Papers.«arxiv-2202.12277».alternating_folk_dualityGap_le_of_isCompact`,
  `Papers.«arxiv-2202.12277».alternating_folk_dualityGap_le_of_nonpos`.
- `Papers.«arxiv-2202.12277».bilinear_closedBall_weighted_folk_witness`,
  `Papers.«arxiv-2202.12277».bilinear_closedBall_uniform_folk_witness`,
  `Papers.«arxiv-2202.12277».bilinear_closedBall_alternating_folk_witness`,
  `Papers.«arxiv-2202.12277».exists_not_weighted_folk_dualityGap_le_without_bddBelow`.

## Source correspondence

Anchored to `arXiv:2202.12277`:

- `\label{eq:spp}`, `\label{sec:game-setup}` (`introduction.tex`, `repeated-game-framework.tex`):
  `Papers.«arxiv-2202.12277».dualityGap`, `Papers.«arxiv-2202.12277».weightedRegretMin`,
  `Papers.«arxiv-2202.12277».weightedRegretMax`, `Papers.«arxiv-2202.12277».weightedAverage`.
- `\label{th:-folk-theorem}` (`repeated-game-framework.tex:20-24`):
  `Papers.«arxiv-2202.12277».folk_dualityGap_le`,
  `Papers.«arxiv-2202.12277».folk_dualityGap_le_of_isCompact`.
- `\label{app:proof-folk-final}` (`appendices.tex:26-45`):
  `Papers.«arxiv-2202.12277».weighted_folk_dualityGap_le`,
  `Papers.«arxiv-2202.12277».weighted_folk_dualityGap_le_of_isCompact`.
- `\label{th:folk-theorem-alternation}`, `\label{app:proof-folk-alternation}`,
  `\label{eq:alternation-is-improving}` (`conic-blackwell-algorithm.tex:277-290`,
  `appendices.tex:79-101`):
  `Papers.«arxiv-2202.12277».alternating_folk_dualityGap_le`,
  `Papers.«arxiv-2202.12277».alternating_folk_dualityGap_le_of_isCompact`,
  `Papers.«arxiv-2202.12277».alternating_folk_dualityGap_le_of_nonpos`.
-/

@[expose] public section

namespace Papers.arxiv_2202_12277

/-! ### 1. Duality gap and weighted averages -/

section DualityGap

variable {E H₂ : Type*}

/-- The saddle-point duality gap of `F : E → H₂ → ℝ` at `(x, y)` with respect to strategy sets
`X : Set E` and `Y : Set H₂`, defined as `sup_{y' ∈ Y} F x y' - inf_{x' ∈ X} F x' y`. -/
noncomputable def dualityGap (X : Set E) (Y : Set H₂) (F : E → H₂ → ℝ) (x : E) (y : H₂) : ℝ :=
  sSup ((fun y' ↦ F x y') '' Y) - sInf ((fun x' ↦ F x' y) '' X)

/-- Unapplied definitional equality for `dualityGap`. -/
theorem dualityGap_def (X : Set E) (Y : Set H₂) (F : E → H₂ → ℝ) :
    dualityGap X Y F =
      fun x y ↦ sSup ((fun y' ↦ F x y') '' Y) - sInf ((fun x' ↦ F x' y) '' X) :=
  rfl

/-- Evaluation formula for `dualityGap`. -/
@[simp, grind =]
theorem dualityGap_apply (X : Set E) (Y : Set H₂) (F : E → H₂ → ℝ) (x : E) (y : H₂) :
    dualityGap X Y F x y =
      sSup ((fun y' ↦ F x y') '' Y) - sInf ((fun x' ↦ F x' y) '' X) :=
  rfl

/-- The duality gap is nonnegative at any feasible pair `(x, y) ∈ X × Y` whenever both slice
images are appropriately bounded. -/
theorem dualityGap_nonneg_of_mem {X : Set E} {Y : Set H₂} {F : E → H₂ → ℝ}
    {x : E} {y : H₂} (hx : x ∈ X) (hy : y ∈ Y)
    (hBddY : BddAbove ((fun y' ↦ F x y') '' Y))
    (hBddX : BddBelow ((fun x' ↦ F x' y) '' X)) :
    0 ≤ dualityGap X Y F x y := by
  have h1 : sInf ((fun x' ↦ F x' y) '' X) ≤ F x y := csInf_le hBddX ⟨x, hx, rfl⟩
  have h2 : F x y ≤ sSup ((fun y' ↦ F x y') '' Y) := le_csSup hBddY ⟨y, hy, rfl⟩
  rw [dualityGap_apply]
  linarith

/-- Uniform pairwise difference bound `∀ x' ∈ X, ∀ y' ∈ Y, F x y' - F x' y ≤ c` on nonempty sets
`X` and `Y` implies `dualityGap X Y F x y ≤ c` (automatically discharging boundedness). -/
theorem dualityGap_le_of_forall_sub_le {X : Set E} {Y : Set H₂} {F : E → H₂ → ℝ}
    {x : E} {y : H₂} {c : ℝ} (hX : X.Nonempty) (hY : Y.Nonempty)
    (h : ∀ x' ∈ X, ∀ y' ∈ Y, F x y' - F x' y ≤ c) :
    dualityGap X Y F x y ≤ c := by
  have hsup : ∀ x' ∈ X, sSup ((fun y' ↦ F x y') '' Y) ≤ c + F x' y := by
    intro x' hx'
    refine csSup_le (hY.image _) ?_
    rintro _ ⟨y', hy', rfl⟩
    linarith [h x' hx' y' hy']
  have hinf : sSup ((fun y' ↦ F x y') '' Y) - c ≤ sInf ((fun x' ↦ F x' y) '' X) := by
    refine le_csInf (hX.image _) ?_
    rintro _ ⟨x', hx', rfl⟩
    linarith [hsup x' hx']
  rw [dualityGap_apply]
  linarith

end DualityGap

section WeightedAverage

variable {E : Type*}

/-- Weighted average `(∑ t ∈ Finset.range T, w t)⁻¹ • ∑ t ∈ Finset.range T, w t • z t` of the
first `T` iterates `z 0, …, z (T - 1)` with weights `w`. -/
noncomputable def weightedAverage [AddCommMonoid E] [Module ℝ E]
    (T : ℕ) (w : ℕ → ℝ) (z : ℕ → E) : E :=
  (∑ t ∈ Finset.range T, w t)⁻¹ • ∑ t ∈ Finset.range T, w t • z t

/-- Unapplied definitional equality for `weightedAverage`. -/
theorem weightedAverage_def [AddCommMonoid E] [Module ℝ E] (T : ℕ) (w : ℕ → ℝ) :
    weightedAverage (E := E) T w =
      fun z ↦ (∑ t ∈ Finset.range T, w t)⁻¹ • ∑ t ∈ Finset.range T, w t • z t :=
  rfl

/-- Evaluation formula for `weightedAverage`. -/
@[simp, grind =]
theorem weightedAverage_apply [AddCommMonoid E] [Module ℝ E]
    (T : ℕ) (w : ℕ → ℝ) (z : ℕ → E) :
    weightedAverage T w z = (∑ t ∈ Finset.range T, w t)⁻¹ • ∑ t ∈ Finset.range T, w t • z t :=
  rfl

/-- `weightedAverage T w z` coincides with Mathlib's `Finset.centerMass` over `Finset.range T`. -/
theorem weightedAverage_eq_centerMass [AddCommGroup E] [Module ℝ E]
    (T : ℕ) (w : ℕ → ℝ) (z : ℕ → E) :
    weightedAverage T w z = (Finset.range T).centerMass w z :=
  rfl

/-- A weighted average of iterates in a convex set `X` with nonnegative weights of positive total
weight belongs to `X`. -/
theorem weightedAverage_mem_of_convex [AddCommGroup E] [Module ℝ E]
    {T : ℕ} {w : ℕ → ℝ} {z : ℕ → E} {X : Set E}
    (hX : Convex ℝ X) (hw : ∀ t < T, 0 ≤ w t) (hS : 0 < ∑ t ∈ Finset.range T, w t)
    (hz : ∀ t < T, z t ∈ X) :
    weightedAverage T w z ∈ X := by
  rw [weightedAverage_eq_centerMass]
  exact hX.centerMass_mem (fun t ht ↦ hw t (Finset.mem_range.mp ht)) hS
    fun t ht ↦ hz t (Finset.mem_range.mp ht)

/-- **Convex Jensen's inequality** for `weightedAverage`:
`φ (weightedAverage T w z) ≤ (∑ t < T, w t)⁻¹ * ∑ t < T, w t * φ (z t)`. -/
theorem convexOn_map_weightedAverage_le [AddCommGroup E] [Module ℝ E]
    {T : ℕ} {w : ℕ → ℝ} {z : ℕ → E} {X : Set E} {φ : E → ℝ}
    (hφ : ConvexOn ℝ X φ) (hw : ∀ t < T, 0 ≤ w t) (hS : 0 < ∑ t ∈ Finset.range T, w t)
    (hz : ∀ t < T, z t ∈ X) :
    φ (weightedAverage T w z) ≤
      (∑ t ∈ Finset.range T, w t)⁻¹ * ∑ t ∈ Finset.range T, w t * φ (z t) := by
  rw [weightedAverage_eq_centerMass]
  simpa [Finset.centerMass, smul_eq_mul] using
    hφ.map_centerMass_le (fun t ht ↦ hw t (Finset.mem_range.mp ht)) hS
      fun t ht ↦ hz t (Finset.mem_range.mp ht)

/-- **Concave Jensen's inequality** for `weightedAverage`:
`(∑ t < T, w t)⁻¹ * ∑ t < T, w t * φ (z t) ≤ φ (weightedAverage T w z)`. -/
theorem concaveOn_le_map_weightedAverage [AddCommGroup E] [Module ℝ E]
    {T : ℕ} {w : ℕ → ℝ} {z : ℕ → E} {X : Set E} {φ : E → ℝ}
    (hφ : ConcaveOn ℝ X φ) (hw : ∀ t < T, 0 ≤ w t) (hS : 0 < ∑ t ∈ Finset.range T, w t)
    (hz : ∀ t < T, z t ∈ X) :
    (∑ t ∈ Finset.range T, w t)⁻¹ * ∑ t ∈ Finset.range T, w t * φ (z t) ≤
      φ (weightedAverage T w z) := by
  rw [weightedAverage_eq_centerMass]
  simpa [Finset.centerMass, smul_eq_mul] using
    hφ.le_map_centerMass (fun t ht ↦ hw t (Finset.mem_range.mp ht)) hS
      fun t ht ↦ hz t (Finset.mem_range.mp ht)

end WeightedAverage

/-! ### 2. Weighted regrets and subdifferential characterizations -/

section RegretAndSubdiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Weighted linearized regret of the minimizing player over `T` rounds with weights `ω`,
constraint set `X ⊆ E`, subgradients `f : ℕ → E`, and decisions `x : ℕ → E`:
`∑_{t < T} ω_t ⟨f_t, x_t⟩ - inf_{z ∈ X} ∑_{t < T} ω_t ⟨f_t, z⟩`. -/
noncomputable def weightedRegretMin (T : ℕ) (ω : ℕ → ℝ) (X : Set E) (f x : ℕ → E) : ℝ :=
  (∑ t ∈ Finset.range T, ω t * inner ℝ (f t) (x t)) -
    sInf ((fun z : E ↦ ∑ t ∈ Finset.range T, ω t * inner ℝ (f t) z) '' X)

/-- Unapplied definitional equality for `weightedRegretMin`. -/
theorem weightedRegretMin_def (T : ℕ) (ω : ℕ → ℝ) (X : Set E) (f : ℕ → E) :
    weightedRegretMin T ω X f = fun x ↦
      (∑ t ∈ Finset.range T, ω t * inner ℝ (f t) (x t)) -
        sInf ((fun z : E ↦ ∑ t ∈ Finset.range T, ω t * inner ℝ (f t) z) '' X) :=
  rfl

/-- Evaluation formula for `weightedRegretMin`. -/
@[simp, grind =]
theorem weightedRegretMin_apply (T : ℕ) (ω : ℕ → ℝ) (X : Set E) (f x : ℕ → E) :
    weightedRegretMin T ω X f x =
      (∑ t ∈ Finset.range T, ω t * inner ℝ (f t) (x t)) -
        sInf ((fun z : E ↦ ∑ t ∈ Finset.range T, ω t * inner ℝ (f t) z) '' X) :=
  rfl

/-- Weighted linearized regret of the maximizing player over `T` rounds with weights `θ`,
constraint set `Y ⊆ H₂`, supergradients `g : ℕ → H₂`, and decisions `y : ℕ → H₂`:
`sup_{z ∈ Y} ∑_{t < T} θ_t ⟨g_t, z⟩ - ∑_{t < T} θ_t ⟨g_t, y_t⟩`. -/
noncomputable def weightedRegretMax (T : ℕ) (θ : ℕ → ℝ) (Y : Set H₂) (g y : ℕ → H₂) : ℝ :=
  sSup ((fun z : H₂ ↦ ∑ t ∈ Finset.range T, θ t * inner ℝ (g t) z) '' Y) -
    ∑ t ∈ Finset.range T, θ t * inner ℝ (g t) (y t)

/-- Unapplied definitional equality for `weightedRegretMax`. -/
theorem weightedRegretMax_def (T : ℕ) (θ : ℕ → ℝ) (Y : Set H₂) (g : ℕ → H₂) :
    weightedRegretMax T θ Y g = fun y ↦
      sSup ((fun z : H₂ ↦ ∑ t ∈ Finset.range T, θ t * inner ℝ (g t) z) '' Y) -
        ∑ t ∈ Finset.range T, θ t * inner ℝ (g t) (y t) :=
  rfl

/-- Evaluation formula for `weightedRegretMax`. -/
@[simp, grind =]
theorem weightedRegretMax_apply (T : ℕ) (θ : ℕ → ℝ) (Y : Set H₂) (g y : ℕ → H₂) :
    weightedRegretMax T θ Y g y =
      sSup ((fun z : H₂ ↦ ∑ t ∈ Finset.range T, θ t * inner ℝ (g t) z) '' Y) -
        ∑ t ∈ Finset.range T, θ t * inner ℝ (g t) (y t) :=
  rfl

/-- On a compact set `X`, the weighted linear functional `z ↦ ∑ t < T, ω t * ⟪f t, z⟫_ℝ` is
bounded below. -/
theorem bddBelow_weightedInner_of_isCompact (T : ℕ) (ω : ℕ → ℝ) {X : Set E}
    (hX : IsCompact X) (f : ℕ → E) :
    BddBelow ((fun z : E ↦ ∑ t ∈ Finset.range T, ω t * inner ℝ (f t) z) '' X) :=
  (hX.image (by fun_prop)).bddBelow

/-- On a compact set `Y`, the weighted linear functional `z ↦ ∑ t < T, θ t * ⟪g t, z⟫_ℝ` is
bounded above. -/
theorem bddAbove_weightedInner_of_isCompact (T : ℕ) (θ : ℕ → ℝ) {Y : Set H₂}
    (hY : IsCompact Y) (g : ℕ → H₂) :
    BddAbove ((fun z : H₂ ↦ ∑ t ∈ Finset.range T, θ t * inner ℝ (g t) z) '' Y) :=
  (hY.image (by fun_prop)).bddAbove

/-- Any comparator `z ∈ X` yields a lower bound on `weightedRegretMin T ω X f x` when the
linearized objective is bounded below on `X`. -/
theorem sub_sum_weighted_inner_le_weightedRegretMin {T : ℕ} {ω : ℕ → ℝ} {X : Set E}
    {f x : ℕ → E} {z : E} (hz : z ∈ X)
    (hBdd : BddBelow ((fun u : E ↦ ∑ t ∈ Finset.range T, ω t * inner ℝ (f t) u) '' X)) :
    (∑ t ∈ Finset.range T, ω t * inner ℝ (f t) (x t)) -
        (∑ t ∈ Finset.range T, ω t * inner ℝ (f t) z) ≤
      weightedRegretMin T ω X f x := by
  have hinf : sInf ((fun u : E ↦ ∑ t ∈ Finset.range T, ω t * inner ℝ (f t) u) '' X) ≤
      ∑ t ∈ Finset.range T, ω t * inner ℝ (f t) z :=
    csInf_le hBdd ⟨z, hz, rfl⟩
  rw [weightedRegretMin_apply]
  linarith

/-- Any comparator `z ∈ Y` yields a lower bound on `weightedRegretMax T θ Y g y` when the
linearized objective is bounded above on `Y`. -/
theorem sub_sum_weighted_inner_le_weightedRegretMax {T : ℕ} {θ : ℕ → ℝ} {Y : Set H₂}
    {g y : ℕ → H₂} {z : H₂} (hz : z ∈ Y)
    (hBdd : BddAbove ((fun u : H₂ ↦ ∑ t ∈ Finset.range T, θ t * inner ℝ (g t) u) '' Y)) :
    (∑ t ∈ Finset.range T, θ t * inner ℝ (g t) z) -
        (∑ t ∈ Finset.range T, θ t * inner ℝ (g t) (y t)) ≤
      weightedRegretMax T θ Y g y := by
  have hsup : ∑ t ∈ Finset.range T, θ t * inner ℝ (g t) z ≤
      sSup ((fun u : H₂ ↦ ∑ t ∈ Finset.range T, θ t * inner ℝ (g t) u) '' Y) :=
    le_csSup hBdd ⟨z, hz, rfl⟩
  rw [weightedRegretMax_apply]
  linarith

/-- Subdifferential characterization for a real function `φ : E → ℝ` extended by `⊤` outside `X`
at `x₀ ∈ X`: `v ∈ ∂φ(x₀)` iff `φ x₀ + ⟪v, x' - x₀⟫_ℝ ≤ φ x'` for all `x' ∈ X`. -/
theorem mem_subdifferential_ite_innerₗ_iff {X : Set E} [DecidablePred (· ∈ X)]
    {φ : E → ℝ} {x₀ v : E} (hx₀ : x₀ ∈ X) :
    v ∈ TauCeti.subdifferential (innerₗ E)
        (fun x' ↦ if x' ∈ X then (φ x' : EReal) else ⊤) x₀ ↔
      ∀ x' ∈ X, φ x₀ + inner ℝ v (x' - x₀) ≤ φ x' := by
  rw [TauCeti.mem_subdifferential_ite_iff (innerₗ E) hx₀]
  refine forall₂_congr fun x' _ ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm]

/-- Superdifferential characterization for a concave function `ψ : H₂ → ℝ` on `Y` at `y₀ ∈ Y`:
`-w ∈ ∂(-ψ)(y₀)` (with `-ψ` extended by `⊤` outside `Y`) iff
`ψ y' ≤ ψ y₀ + ⟪w, y' - y₀⟫_ℝ` for all `y' ∈ Y`. -/
theorem neg_mem_subdifferential_ite_innerₗ_neg_iff {Y : Set H₂} [DecidablePred (· ∈ Y)]
    {ψ : H₂ → ℝ} {y₀ w : H₂} (hy₀ : y₀ ∈ Y) :
    -w ∈ TauCeti.subdifferential (innerₗ H₂)
        (fun y' ↦ if y' ∈ Y then (-ψ y' : EReal) else ⊤) y₀ ↔
      ∀ y' ∈ Y, ψ y' ≤ ψ y₀ + inner ℝ w (y' - y₀) := by
  have hfun : (fun y' ↦ if y' ∈ Y then (-(ψ y' : EReal)) else ⊤) =
      fun y' ↦ if y' ∈ Y then ((-ψ y' : ℝ) : EReal) else ⊤ := by
    ext y'
    split_ifs <;> simp
  rw [hfun, TauCeti.mem_subdifferential_ite_iff (innerₗ H₂) hy₀]
  refine forall₂_congr fun y' _ ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm, inner_neg_left]
  constructor <;> intro h <;> linarith

end RegretAndSubdiff

/-! ### 3. Folk theorems for simultaneous and alternating updates -/

section FolkTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Core two-trajectory Folk theorem bounding the duality gap of `(weightedAverage T w x',
weightedAverage T w y)` when primal subgradients are evaluated at `(x t, y t)` and dual
supergradients at `(x' t, y t)`. -/
private theorem folk_dualityGap_le_aux {T : ℕ} {w : ℕ → ℝ} {X : Set E} {Y : Set H₂}
    [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)]
    {F : E → H₂ → ℝ} {x x' f : ℕ → E} {y g : ℕ → H₂}
    (hw : ∀ t < T, 0 ≤ w t)
    (hS : 0 < ∑ t ∈ Finset.range T, w t)
    (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hx : ∀ t < T, x t ∈ X) (hx' : ∀ t < T, x' t ∈ X) (hy : ∀ t < T, y t ∈ Y)
    (hconv : ∀ y₀ ∈ Y, ConvexOn ℝ X (fun x₀ ↦ F x₀ y₀))
    (hconc : ∀ x₀ ∈ X, ConcaveOn ℝ Y (fun y₀ ↦ F x₀ y₀))
    (hsub_x : ∀ t < T, f t ∈ TauCeti.subdifferential (innerₗ E)
      (fun x₀ ↦ if x₀ ∈ X then (F x₀ (y t) : EReal) else ⊤) (x t))
    (hsub_y : ∀ t < T, -g t ∈ TauCeti.subdifferential (innerₗ H₂)
      (fun y₀ ↦ if y₀ ∈ Y then (-F (x' t) y₀ : EReal) else ⊤) (y t))
    (hBddX : BddBelow ((fun z : E ↦ ∑ t ∈ Finset.range T, w t * inner ℝ (f t) z) '' X))
    (hBddY : BddAbove ((fun z : H₂ ↦ ∑ t ∈ Finset.range T, w t * inner ℝ (g t) z) '' Y)) :
    dualityGap X Y F (weightedAverage T w x') (weightedAverage T w y) ≤
      (weightedRegretMax T w Y g y + weightedRegretMin T w X f x +
        ∑ t ∈ Finset.range T, w t * (F (x' t) (y t) - F (x t) (y t))) /
          ∑ t ∈ Finset.range T, w t := by
  set S : ℝ := ∑ t ∈ Finset.range T, w t
  set xBar : E := weightedAverage T w x'
  set yBar : H₂ := weightedAverage T w y
  have hY_nonneg : ∀ y₀ ∈ Y, S * F xBar y₀ ≤
      ∑ t ∈ Finset.range T, w t * F (x' t) (y t) + weightedRegretMax T w Y g y := by
    intro y₀ hy₀
    have hjensen := convexOn_map_weightedAverage_le (hconv y₀ hy₀) hw hS hx'
    have hmul : S * F xBar y₀ ≤ ∑ t ∈ Finset.range T, w t * F (x' t) y₀ := by
      have hscaled := mul_le_mul_of_nonneg_left hjensen hS.le
      simpa [S, xBar, ← mul_assoc, hS.ne'] using hscaled
    have hgrad : ∀ t ∈ Finset.range T,
        w t * F (x' t) y₀ ≤ w t * F (x' t) (y t) +
          (w t * inner ℝ (g t) y₀ - w t * inner ℝ (g t) (y t)) := by
      intro t ht
      have htT : t < T := Finset.mem_range.mp ht
      have hg_ineq := (neg_mem_subdifferential_ite_innerₗ_neg_iff (hy t htT)).1
        (hsub_y t htT) y₀ hy₀
      rw [inner_sub_right] at hg_ineq
      have hmul_t := mul_le_mul_of_nonneg_left hg_ineq (hw t htT)
      linarith
    have hsum_grad : ∑ t ∈ Finset.range T, w t * F (x' t) y₀ ≤
        ∑ t ∈ Finset.range T, w t * F (x' t) (y t) +
          (∑ t ∈ Finset.range T, w t * inner ℝ (g t) y₀ -
            ∑ t ∈ Finset.range T, w t * inner ℝ (g t) (y t)) := by
      calc ∑ t ∈ Finset.range T, w t * F (x' t) y₀
          ≤ ∑ t ∈ Finset.range T,
              (w t * F (x' t) (y t) + (w t * inner ℝ (g t) y₀ - w t * inner ℝ (g t) (y t))) :=
            Finset.sum_le_sum hgrad
        _ = ∑ t ∈ Finset.range T, w t * F (x' t) (y t) +
              (∑ t ∈ Finset.range T, w t * inner ℝ (g t) y₀ -
                ∑ t ∈ Finset.range T, w t * inner ℝ (g t) (y t)) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hreg := sub_sum_weighted_inner_le_weightedRegretMax (y := y) hy₀ hBddY
    linarith
  have hX_nonpos : ∀ x₀ ∈ X,
      ∑ t ∈ Finset.range T, w t * F (x t) (y t) - weightedRegretMin T w X f x ≤
        S * F x₀ yBar := by
    intro x₀ hx₀
    have hjensen := concaveOn_le_map_weightedAverage (hconc x₀ hx₀) hw hS hy
    have hmul : ∑ t ∈ Finset.range T, w t * F x₀ (y t) ≤ S * F x₀ yBar := by
      have hscaled := mul_le_mul_of_nonneg_left hjensen hS.le
      simpa [S, yBar, ← mul_assoc, hS.ne'] using hscaled
    have hgrad : ∀ t ∈ Finset.range T,
        w t * F (x t) (y t) - (w t * inner ℝ (f t) (x t) - w t * inner ℝ (f t) x₀) ≤
          w t * F x₀ (y t) := by
      intro t ht
      have htT : t < T := Finset.mem_range.mp ht
      have hf_ineq := (mem_subdifferential_ite_innerₗ_iff (hx t htT)).1
        (hsub_x t htT) x₀ hx₀
      rw [inner_sub_right] at hf_ineq
      have hmul_t := mul_le_mul_of_nonneg_left hf_ineq (hw t htT)
      linarith
    have hsum_grad : ∑ t ∈ Finset.range T, w t * F (x t) (y t) -
        (∑ t ∈ Finset.range T, w t * inner ℝ (f t) (x t) -
          ∑ t ∈ Finset.range T, w t * inner ℝ (f t) x₀) ≤
        ∑ t ∈ Finset.range T, w t * F x₀ (y t) := by
      calc ∑ t ∈ Finset.range T, w t * F (x t) (y t) -
              (∑ t ∈ Finset.range T, w t * inner ℝ (f t) (x t) -
                ∑ t ∈ Finset.range T, w t * inner ℝ (f t) x₀)
          = ∑ t ∈ Finset.range T,
              (w t * F (x t) (y t) - (w t * inner ℝ (f t) (x t) - w t * inner ℝ (f t) x₀)) := by
            simp only [Finset.sum_sub_distrib]
        _ ≤ ∑ t ∈ Finset.range T, w t * F x₀ (y t) := Finset.sum_le_sum hgrad
    have hreg := sub_sum_weighted_inner_le_weightedRegretMin (x := x) hx₀ hBddX
    linarith
  refine dualityGap_le_of_forall_sub_le hXne hYne fun x₀ hx₀ y₀ hy₀ ↦ ?_
  have hsub_le : S * (F xBar y₀ - F x₀ yBar) ≤
      weightedRegretMax T w Y g y + weightedRegretMin T w X f x +
        ∑ t ∈ Finset.range T, w t * (F (x' t) (y t) - F (x t) (y t)) := by
    have h1 := hY_nonneg y₀ hy₀
    have h2 := hX_nonpos x₀ hx₀
    have hdiff : ∑ t ∈ Finset.range T, w t * F (x' t) (y t) -
        ∑ t ∈ Finset.range T, w t * F (x t) (y t) =
        ∑ t ∈ Finset.range T, w t * (F (x' t) (y t) - F (x t) (y t)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    linarith
  exact (le_div_iff₀' hS).mpr hsub_le

/-- **Weighted Folk Theorem** for convex–concave repeated games: for nonnegative weights `ω`
with positive total sum `S_T = ∑ t < T, ω t`, the duality gap of the weighted average iterates
`(weightedAverage T ω x, weightedAverage T ω y)` is bounded above by the average combined weighted
regret `(weightedRegretMin T ω X f x + weightedRegretMax T ω Y g y) / S_T`. -/
theorem weighted_folk_dualityGap_le {T : ℕ} {ω : ℕ → ℝ} {X : Set E} {Y : Set H₂}
    [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)]
    {F : E → H₂ → ℝ} {x f : ℕ → E} {y g : ℕ → H₂}
    (hω : ∀ t < T, 0 ≤ ω t)
    (hS : 0 < ∑ t ∈ Finset.range T, ω t)
    (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hx : ∀ t < T, x t ∈ X) (hy : ∀ t < T, y t ∈ Y)
    (hconv : ∀ y' ∈ Y, ConvexOn ℝ X (fun x' ↦ F x' y'))
    (hconc : ∀ x' ∈ X, ConcaveOn ℝ Y (fun y' ↦ F x' y'))
    (hsub_x : ∀ t < T, f t ∈ TauCeti.subdifferential (innerₗ E)
      (fun x' ↦ if x' ∈ X then (F x' (y t) : EReal) else ⊤) (x t))
    (hsub_y : ∀ t < T, -g t ∈ TauCeti.subdifferential (innerₗ H₂)
      (fun y' ↦ if y' ∈ Y then (-F (x t) y' : EReal) else ⊤) (y t))
    (hBddX : BddBelow ((fun z : E ↦ ∑ t ∈ Finset.range T, ω t * inner ℝ (f t) z) '' X))
    (hBddY : BddAbove ((fun z : H₂ ↦ ∑ t ∈ Finset.range T, ω t * inner ℝ (g t) z) '' Y)) :
    dualityGap X Y F (weightedAverage T ω x) (weightedAverage T ω y) ≤
      (weightedRegretMin T ω X f x + weightedRegretMax T ω Y g y) /
        ∑ t ∈ Finset.range T, ω t := by
  have haux := folk_dualityGap_le_aux hω hS hXne hYne hx hx hy hconv hconc hsub_x hsub_y hBddX hBddY
  simp only [sub_self, mul_zero, Finset.sum_const_zero, add_zero] at haux
  rwa [add_comm] at haux

/-- **Compact Weighted Folk Theorem**: on compact sets `X` and `Y`, boundedness of the linearized
regret objectives is automatic, so the duality gap bound holds without explicit `BddBelow` or
`BddAbove` guards. -/
theorem weighted_folk_dualityGap_le_of_isCompact {T : ℕ} {ω : ℕ → ℝ} {X : Set E} {Y : Set H₂}
    [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)]
    {F : E → H₂ → ℝ} {x f : ℕ → E} {y g : ℕ → H₂}
    (hω : ∀ t < T, 0 ≤ ω t)
    (hS : 0 < ∑ t ∈ Finset.range T, ω t)
    (hXc : IsCompact X) (hYc : IsCompact Y)
    (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hx : ∀ t < T, x t ∈ X) (hy : ∀ t < T, y t ∈ Y)
    (hconv : ∀ y' ∈ Y, ConvexOn ℝ X (fun x' ↦ F x' y'))
    (hconc : ∀ x' ∈ X, ConcaveOn ℝ Y (fun y' ↦ F x' y'))
    (hsub_x : ∀ t < T, f t ∈ TauCeti.subdifferential (innerₗ E)
      (fun x' ↦ if x' ∈ X then (F x' (y t) : EReal) else ⊤) (x t))
    (hsub_y : ∀ t < T, -g t ∈ TauCeti.subdifferential (innerₗ H₂)
      (fun y' ↦ if y' ∈ Y then (-F (x t) y' : EReal) else ⊤) (y t)) :
    dualityGap X Y F (weightedAverage T ω x) (weightedAverage T ω y) ≤
      (weightedRegretMin T ω X f x + weightedRegretMax T ω Y g y) /
        ∑ t ∈ Finset.range T, ω t :=
  weighted_folk_dualityGap_le hω hS hXne hYne hx hy hconv hconc hsub_x hsub_y
    (bddBelow_weightedInner_of_isCompact T ω hXc f)
    (bddAbove_weightedInner_of_isCompact T ω hYc g)

/-- **Uniform Folk Theorem**: for `T > 0` rounds of repeated convex–concave play, the duality
gap at the uniform average strategies is at most the sum of the two players' uniform regrets
divided by `T`. -/
theorem folk_dualityGap_le {T : ℕ} {X : Set E} {Y : Set H₂}
    [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)]
    {F : E → H₂ → ℝ} {x f : ℕ → E} {y g : ℕ → H₂}
    (hT : 0 < T)
    (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hx : ∀ t < T, x t ∈ X) (hy : ∀ t < T, y t ∈ Y)
    (hconv : ∀ y' ∈ Y, ConvexOn ℝ X (fun x' ↦ F x' y'))
    (hconc : ∀ x' ∈ X, ConcaveOn ℝ Y (fun y' ↦ F x' y'))
    (hsub_x : ∀ t < T, f t ∈ TauCeti.subdifferential (innerₗ E)
      (fun x' ↦ if x' ∈ X then (F x' (y t) : EReal) else ⊤) (x t))
    (hsub_y : ∀ t < T, -g t ∈ TauCeti.subdifferential (innerₗ H₂)
      (fun y' ↦ if y' ∈ Y then (-F (x t) y' : EReal) else ⊤) (y t))
    (hBddX : BddBelow ((fun z : E ↦ ∑ t ∈ Finset.range T, (1 : ℝ) * inner ℝ (f t) z) '' X))
    (hBddY : BddAbove ((fun z : H₂ ↦ ∑ t ∈ Finset.range T, (1 : ℝ) * inner ℝ (g t) z) '' Y)) :
    dualityGap X Y F (weightedAverage T (fun _ ↦ 1) x) (weightedAverage T (fun _ ↦ 1) y) ≤
      (weightedRegretMin T (fun _ ↦ 1) X f x + weightedRegretMax T (fun _ ↦ 1) Y g y) /
        (T : ℝ) := by
  have hS : 0 < ∑ _t ∈ Finset.range T, (1 : ℝ) := by
    simpa using (Nat.cast_pos.mpr hT : (0 : ℝ) < T)
  have hmain := weighted_folk_dualityGap_le (fun _ _ ↦ zero_le_one) hS hXne hYne hx hy hconv hconc
    hsub_x hsub_y hBddX hBddY
  have hsum : ∑ _t ∈ Finset.range T, (1 : ℝ) = (T : ℝ) := by simp
  rwa [hsum] at hmain

/-- **Compact Uniform Folk Theorem**: specialization of `folk_dualityGap_le` to compact sets `X`
and `Y` without explicit boundedness guards. -/
theorem folk_dualityGap_le_of_isCompact {T : ℕ} {X : Set E} {Y : Set H₂}
    [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)]
    {F : E → H₂ → ℝ} {x f : ℕ → E} {y g : ℕ → H₂}
    (hT : 0 < T)
    (hXc : IsCompact X) (hYc : IsCompact Y)
    (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hx : ∀ t < T, x t ∈ X) (hy : ∀ t < T, y t ∈ Y)
    (hconv : ∀ y' ∈ Y, ConvexOn ℝ X (fun x' ↦ F x' y'))
    (hconc : ∀ x' ∈ X, ConcaveOn ℝ Y (fun y' ↦ F x' y'))
    (hsub_x : ∀ t < T, f t ∈ TauCeti.subdifferential (innerₗ E)
      (fun x' ↦ if x' ∈ X then (F x' (y t) : EReal) else ⊤) (x t))
    (hsub_y : ∀ t < T, -g t ∈ TauCeti.subdifferential (innerₗ H₂)
      (fun y' ↦ if y' ∈ Y then (-F (x t) y' : EReal) else ⊤) (y t)) :
    dualityGap X Y F (weightedAverage T (fun _ ↦ 1) x) (weightedAverage T (fun _ ↦ 1) y) ≤
      (weightedRegretMin T (fun _ ↦ 1) X f x + weightedRegretMax T (fun _ ↦ 1) Y g y) /
        (T : ℝ) :=
  folk_dualityGap_le hT hXne hYne hx hy hconv hconc hsub_x hsub_y
    (bddBelow_weightedInner_of_isCompact T (fun _ ↦ 1) hXc f)
    (bddAbove_weightedInner_of_isCompact T (fun _ ↦ 1) hYc g)

/-- **Alternating Folk Theorem** (repaired statement): under alternating updates where `g t` is
evaluated against `x (t + 1)` and `f t` against `(x t, y t)`, for nonnegative weights
`θ (t + 1)` (`t < T`) with `0 < ∑ t < T, θ (t + 1)`, the duality gap of the shifted weighted
averages `x̄ = weightedAverage T (fun t ↦ θ (t + 1)) (fun t ↦ x (t + 1))` and
`ȳ = weightedAverage T (fun t ↦ θ (t + 1)) y` is bounded by the combined weighted regrets plus the
alternation payoff-difference term `∑ t < T, θ (t + 1) * (F (x (t + 1)) (y t) - F (x t) (y t))`,
divided by the total weight. -/
theorem alternating_folk_dualityGap_le {T : ℕ} {θ : ℕ → ℝ} {X : Set E} {Y : Set H₂}
    [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)]
    {F : E → H₂ → ℝ} {x f : ℕ → E} {y g : ℕ → H₂}
    (hθ : ∀ t < T, 0 ≤ θ (t + 1))
    (hS : 0 < ∑ t ∈ Finset.range T, θ (t + 1))
    (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hx : ∀ t ≤ T, x t ∈ X) (hy : ∀ t < T, y t ∈ Y)
    (hconv : ∀ y' ∈ Y, ConvexOn ℝ X (fun x' ↦ F x' y'))
    (hconc : ∀ x' ∈ X, ConcaveOn ℝ Y (fun y' ↦ F x' y'))
    (hsub_x : ∀ t < T, f t ∈ TauCeti.subdifferential (innerₗ E)
      (fun x' ↦ if x' ∈ X then (F x' (y t) : EReal) else ⊤) (x t))
    (hsub_y : ∀ t < T, -g t ∈ TauCeti.subdifferential (innerₗ H₂)
      (fun y' ↦ if y' ∈ Y then (-F (x (t + 1)) y' : EReal) else ⊤) (y t))
    (hBddX : BddBelow ((fun z : E ↦
      ∑ t ∈ Finset.range T, θ (t + 1) * inner ℝ (f t) z) '' X))
    (hBddY : BddAbove ((fun z : H₂ ↦
      ∑ t ∈ Finset.range T, θ (t + 1) * inner ℝ (g t) z) '' Y)) :
    dualityGap X Y F
        (weightedAverage T (fun t ↦ θ (t + 1)) (fun t ↦ x (t + 1)))
        (weightedAverage T (fun t ↦ θ (t + 1)) y) ≤
      (weightedRegretMax T (fun t ↦ θ (t + 1)) Y g y +
          weightedRegretMin T (fun t ↦ θ (t + 1)) X f x +
          ∑ t ∈ Finset.range T, θ (t + 1) * (F (x (t + 1)) (y t) - F (x t) (y t))) /
        ∑ t ∈ Finset.range T, θ (t + 1) :=
  folk_dualityGap_le_aux hθ hS hXne hYne
    (fun t ht ↦ hx t ht.le) (fun t ht ↦ hx (t + 1) ht) hy hconv hconc
    hsub_x hsub_y hBddX hBddY

/-- **Compact Alternating Folk Theorem**: specialization of `alternating_folk_dualityGap_le` to
compact sets `X` and `Y` without explicit boundedness guards. -/
theorem alternating_folk_dualityGap_le_of_isCompact {T : ℕ} {θ : ℕ → ℝ} {X : Set E} {Y : Set H₂}
    [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)]
    {F : E → H₂ → ℝ} {x f : ℕ → E} {y g : ℕ → H₂}
    (hθ : ∀ t < T, 0 ≤ θ (t + 1))
    (hS : 0 < ∑ t ∈ Finset.range T, θ (t + 1))
    (hXc : IsCompact X) (hYc : IsCompact Y)
    (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hx : ∀ t ≤ T, x t ∈ X) (hy : ∀ t < T, y t ∈ Y)
    (hconv : ∀ y' ∈ Y, ConvexOn ℝ X (fun x' ↦ F x' y'))
    (hconc : ∀ x' ∈ X, ConcaveOn ℝ Y (fun y' ↦ F x' y'))
    (hsub_x : ∀ t < T, f t ∈ TauCeti.subdifferential (innerₗ E)
      (fun x' ↦ if x' ∈ X then (F x' (y t) : EReal) else ⊤) (x t))
    (hsub_y : ∀ t < T, -g t ∈ TauCeti.subdifferential (innerₗ H₂)
      (fun y' ↦ if y' ∈ Y then (-F (x (t + 1)) y' : EReal) else ⊤) (y t)) :
    dualityGap X Y F
        (weightedAverage T (fun t ↦ θ (t + 1)) (fun t ↦ x (t + 1)))
        (weightedAverage T (fun t ↦ θ (t + 1)) y) ≤
      (weightedRegretMax T (fun t ↦ θ (t + 1)) Y g y +
          weightedRegretMin T (fun t ↦ θ (t + 1)) X f x +
          ∑ t ∈ Finset.range T, θ (t + 1) * (F (x (t + 1)) (y t) - F (x t) (y t))) /
        ∑ t ∈ Finset.range T, θ (t + 1) :=
  alternating_folk_dualityGap_le hθ hS hXne hYne hx hy hconv hconc hsub_x hsub_y
    (bddBelow_weightedInner_of_isCompact T (fun t ↦ θ (t + 1)) hXc f)
    (bddAbove_weightedInner_of_isCompact T (fun t ↦ θ (t + 1)) hYc g)

/-- **Alternating Folk Theorem under nonpositive alternation drift**: when the weighted sum of
alternation differences `∑ t < T, θ (t + 1) * (F (x (t + 1)) (y t) - F (x t) (y t))` is
nonpositive, the duality gap is bounded purely by the sum of the two weighted regrets divided by
the total weight. -/
theorem alternating_folk_dualityGap_le_of_nonpos {T : ℕ} {θ : ℕ → ℝ} {X : Set E} {Y : Set H₂}
    [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)]
    {F : E → H₂ → ℝ} {x f : ℕ → E} {y g : ℕ → H₂}
    (hθ : ∀ t < T, 0 ≤ θ (t + 1))
    (hS : 0 < ∑ t ∈ Finset.range T, θ (t + 1))
    (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hx : ∀ t ≤ T, x t ∈ X) (hy : ∀ t < T, y t ∈ Y)
    (hconv : ∀ y' ∈ Y, ConvexOn ℝ X (fun x' ↦ F x' y'))
    (hconc : ∀ x' ∈ X, ConcaveOn ℝ Y (fun y' ↦ F x' y'))
    (hsub_x : ∀ t < T, f t ∈ TauCeti.subdifferential (innerₗ E)
      (fun x' ↦ if x' ∈ X then (F x' (y t) : EReal) else ⊤) (x t))
    (hsub_y : ∀ t < T, -g t ∈ TauCeti.subdifferential (innerₗ H₂)
      (fun y' ↦ if y' ∈ Y then (-F (x (t + 1)) y' : EReal) else ⊤) (y t))
    (hBddX : BddBelow ((fun z : E ↦
      ∑ t ∈ Finset.range T, θ (t + 1) * inner ℝ (f t) z) '' X))
    (hBddY : BddAbove ((fun z : H₂ ↦
      ∑ t ∈ Finset.range T, θ (t + 1) * inner ℝ (g t) z) '' Y))
    (himp : ∑ t ∈ Finset.range T, θ (t + 1) * (F (x (t + 1)) (y t) - F (x t) (y t)) ≤ 0) :
    dualityGap X Y F
        (weightedAverage T (fun t ↦ θ (t + 1)) (fun t ↦ x (t + 1)))
        (weightedAverage T (fun t ↦ θ (t + 1)) y) ≤
      (weightedRegretMax T (fun t ↦ θ (t + 1)) Y g y +
          weightedRegretMin T (fun t ↦ θ (t + 1)) X f x) /
        ∑ t ∈ Finset.range T, θ (t + 1) := by
  have hmain := alternating_folk_dualityGap_le hθ hS hXne hYne hx hy hconv hconc hsub_x hsub_y
    hBddX hBddY
  have hnum : weightedRegretMax T (fun t ↦ θ (t + 1)) Y g y +
        weightedRegretMin T (fun t ↦ θ (t + 1)) X f x +
        ∑ t ∈ Finset.range T, θ (t + 1) * (F (x (t + 1)) (y t) - F (x t) (y t)) ≤
      weightedRegretMax T (fun t ↦ θ (t + 1)) Y g y +
        weightedRegretMin T (fun t ↦ θ (t + 1)) X f x := by linarith
  exact hmain.trans (div_le_div_of_nonneg_right hnum hS.le)

end FolkTheorems

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def e0 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1

private lemma norm_e0 : ‖e0‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, e0, EuclideanSpace.inner_single_left]
  simp

private lemma e0_mem_closedBall : e0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  simp [Metric.mem_closedBall, dist_zero_right, norm_e0]

private lemma neg_e0_mem_closedBall :
    -e0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  simp [Metric.mem_closedBall, dist_zero_right, norm_e0]

private lemma sSup_smul_e0_closedBall {c : ℝ} (hc : 0 ≤ c) :
    sSup ((fun z ↦ inner ℝ (c • e0) z) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      c := by
  refine IsGreatest.csSup_eq ⟨⟨e0, e0_mem_closedBall, ?_⟩, ?_⟩
  · dsimp only
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_e0]
    ring
  · rintro _ ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hle := real_inner_le_norm (c • e0) z
    have hnorm : ‖c • e0‖ = c := by
      rw [norm_smul, Real.norm_of_nonneg hc, norm_e0, mul_one]
    rw [hnorm] at hle
    nlinarith

private lemma sInf_smul_e0_closedBall {c : ℝ} (hc : 0 ≤ c) :
    sInf ((fun z ↦ inner ℝ (c • e0) z) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      -c := by
  refine IsLeast.csInf_eq ⟨⟨-e0, neg_e0_mem_closedBall, ?_⟩, ?_⟩
  · dsimp only
    rw [inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_e0]
    ring
  · rintro _ ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hle := real_inner_le_norm (c • e0) (-z)
    have hnorm : ‖c • e0‖ = c := by
      rw [norm_smul, Real.norm_of_nonneg hc, norm_e0, mul_one]
    rw [hnorm, norm_neg, inner_neg_right] at hle
    nlinarith

private lemma dualityGap_closedBall_smul_e0 {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    dualityGap (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun a b ↦ inner ℝ a b) (c₁ • e0) (c₂ • e0) = c₁ + c₂ := by
  rw [dualityGap_apply, sSup_smul_e0_closedBall hc₁]
  have himg : (fun x' ↦ inner ℝ x' (c₂ • e0)) ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      (fun x' ↦ inner ℝ (c₂ • e0) x') ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext r; simp only [Set.mem_image, real_inner_comm]
  rw [himg, sInf_smul_e0_closedBall hc₂]
  ring

private lemma convexOn_inner_left_closedBall (y' : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun x' ↦ inner ℝ x' y') := by
  refine ⟨convex_closedBall 0 1, fun a _ b _ u v _ _ _ ↦ ?_⟩
  simp only [inner_add_left, real_inner_smul_left, smul_eq_mul, le_refl]

private lemma concaveOn_inner_right_closedBall (x' : EuclideanSpace ℝ (Fin 2)) :
    ConcaveOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun y' ↦ inner ℝ x' y') := by
  refine ⟨convex_closedBall 0 1, fun a _ b _ u v _ _ _ ↦ ?_⟩
  simp only [inner_add_right, real_inner_smul_right, smul_eq_mul, le_refl]

private lemma subdiff_inner_left {X : Set (EuclideanSpace ℝ (Fin 2))} [DecidablePred (· ∈ X)]
    {x₀ y₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ X) :
    y₀ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x' ↦ if x' ∈ X then (inner ℝ x' y₀ : EReal) else ⊤) x₀ := by
  refine (mem_subdifferential_ite_innerₗ_iff hx₀).2 fun x' _ ↦ ?_
  rw [inner_sub_right, real_inner_comm y₀ x', real_inner_comm y₀ x₀]
  linarith

private lemma neg_subdiff_inner_right {Y : Set (EuclideanSpace ℝ (Fin 2))}
    [DecidablePred (· ∈ Y)] {x₀ y₀ : EuclideanSpace ℝ (Fin 2)} (hy₀ : y₀ ∈ Y) :
    -x₀ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun y' ↦ if y' ∈ Y then (-inner ℝ x₀ y' : EReal) else ⊤) y₀ := by
  refine (neg_mem_subdifferential_ite_innerₗ_neg_iff hy₀).2 fun y' _ ↦ ?_
  rw [inner_sub_right]
  linarith

/-- Active non-vacuity witness on the nontrivial space `EuclideanSpace ℝ (Fin 2)` for the
weighted Folk theorem `weighted_folk_dualityGap_le_of_isCompact`: bilinear game `F x y = ⟪x, y⟫_ℝ`
on `X = Y = Metric.closedBall 0 1` with `T = 2`, `ω = [1, 2]`, `x = [e₀, 0]`, `y = [0, e₀]`,
evaluating `dualityGap = 1`, `weightedRegretMin = 2`, `weightedRegretMax = 1`, and confirming
`1 ≤ (2 + 1) / 3`. -/
theorem bilinear_closedBall_weighted_folk_witness :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let Y : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun x y ↦ inner ℝ x y
    let ω : ℕ → ℝ := fun t ↦ if t = 0 then 1 else 2
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t = 0 then EuclideanSpace.single 0 1 else 0
    let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t = 0 then 0 else EuclideanSpace.single 0 1
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      (∀ [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)],
        (∀ t < 2, 0 ≤ ω t) ∧
        0 < ∑ t ∈ Finset.range 2, ω t ∧
        IsCompact X ∧ IsCompact Y ∧
        X.Nonempty ∧ Y.Nonempty ∧
        (∀ t < 2, x t ∈ X) ∧ (∀ t < 2, y t ∈ Y) ∧
        (∀ y' ∈ Y, ConvexOn ℝ X (fun x' ↦ F x' y')) ∧
        (∀ x' ∈ X, ConcaveOn ℝ Y (fun y' ↦ F x' y')) ∧
        (∀ t < 2, y t ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun x' ↦ if x' ∈ X then (F x' (y t) : EReal) else ⊤) (x t)) ∧
        (∀ t < 2, -x t ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun y' ↦ if y' ∈ Y then (-F (x t) y' : EReal) else ⊤) (y t))) ∧
      dualityGap X Y F (weightedAverage 2 ω x) (weightedAverage 2 ω y) = 1 ∧
      weightedRegretMin 2 ω X y x = 2 ∧
      weightedRegretMax 2 ω Y x y = 1 ∧
      dualityGap X Y F (weightedAverage 2 ω x) (weightedAverage 2 ω y) ≤
        (weightedRegretMin 2 ω X y x + weightedRegretMax 2 ω Y x y) /
          ∑ t ∈ Finset.range 2, ω t := by
  classical
  dsimp only
  set B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  set ω : ℕ → ℝ := fun t ↦ if t = 0 then 1 else 2
  set x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t = 0 then EuclideanSpace.single 0 1 else 0
  set y : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t = 0 then 0 else EuclideanSpace.single 0 1
  have hx0 : x 0 = e0 := rfl
  have hy1 : y 1 = e0 := rfl
  have hxmem : ∀ t < 2, x t ∈ B := fun t ht ↦ by
    interval_cases t
    · exact e0_mem_closedBall
    · simp only [x, B, one_ne_zero, ↓reduceIte, Metric.mem_closedBall_self zero_le_one]
  have hymem : ∀ t < 2, y t ∈ B := fun t ht ↦ by
    interval_cases t
    · simp only [y, B, ↓reduceIte, Metric.mem_closedBall_self zero_le_one]
    · exact e0_mem_closedBall
  have hS : ∑ t ∈ Finset.range 2, ω t = 3 := by norm_num [Finset.sum_range_succ, ω]
  have hxBar : weightedAverage 2 ω x = ((1 / 3 : ℝ) • e0) := by
    rw [weightedAverage_apply, hS, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [ω, x, ↓reduceIte, one_ne_zero, one_smul, smul_zero, add_zero, one_div, hx0]
  have hyBar : weightedAverage 2 ω y = ((2 / 3 : ℝ) • e0) := by
    rw [weightedAverage_apply, hS, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [ω, y, ↓reduceIte, one_ne_zero, smul_zero, zero_add, hy1]
    rw [smul_smul]; norm_num
  have hgap : dualityGap B B (fun a b ↦ inner ℝ a b)
      (weightedAverage 2 ω x) (weightedAverage 2 ω y) = 1 := by
    rw [hxBar, hyBar, dualityGap_closedBall_smul_e0 (by positivity) (by positivity)]
    norm_num
  have hRmin : weightedRegretMin 2 ω B y x = 2 := by
    rw [weightedRegretMin_apply, Finset.sum_range_succ, Finset.sum_range_one]
    have hsum_z : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ∑ t ∈ Finset.range 2, ω t * inner ℝ (y t) z) = fun z ↦ inner ℝ ((2 : ℝ) • e0) z := by
      ext z
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [ω, y, real_inner_smul_left, e0]
    rw [hsum_z, sInf_smul_e0_closedBall (c := (2 : ℝ)) (by positivity)]
    simp only [ω, x, y, ↓reduceIte, one_ne_zero, inner_zero_left, inner_zero_right, mul_zero,
      add_zero, sub_neg_eq_add, zero_add]
  have hRmax : weightedRegretMax 2 ω B x y = 1 := by
    rw [weightedRegretMax_apply, Finset.sum_range_succ, Finset.sum_range_one]
    have hsum_z : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ∑ t ∈ Finset.range 2, ω t * inner ℝ (x t) z) = fun z ↦ inner ℝ ((1 : ℝ) • e0) z := by
      ext z
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [ω, x, e0]
    rw [hsum_z, sSup_smul_e0_closedBall (c := (1 : ℝ)) (by positivity)]
    simp only [ω, x, y, ↓reduceIte, one_ne_zero, inner_zero_right, inner_zero_left, mul_zero,
      add_zero, sub_zero]
  refine ⟨inferInstance, fun [DecidablePred (· ∈ B)] [DecidablePred (· ∈ B)] ↦ ?_,
    hgap, hRmin, hRmax, ?_⟩
  · refine ⟨fun t _ ↦ by split_ifs <;> norm_num, by linarith,
      isCompact_closedBall 0 1, isCompact_closedBall 0 1,
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩, ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
      hxmem, hymem, fun y' _ ↦ convexOn_inner_left_closedBall y',
      fun x' _ ↦ concaveOn_inner_right_closedBall x',
      fun t ht ↦ subdiff_inner_left (hxmem t ht),
      fun t ht ↦ neg_subdiff_inner_right (hymem t ht)⟩
  · rw [hgap, hRmin, hRmax, hS]
    norm_num

/-- Active non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for the uniform Folk theorem
`folk_dualityGap_le_of_isCompact`: bilinear game `F x y = ⟪x, y⟫_ℝ` on `Metric.closedBall 0 1`
with `T = 2`, `x = [e₀, 0]`, `y = [0, e₀]`, yielding `dualityGap = 1`, `weightedRegretMin = 1`,
`weightedRegretMax = 1`, and `1 ≤ (1 + 1) / 2`. -/
theorem bilinear_closedBall_uniform_folk_witness :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let Y : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun x y ↦ inner ℝ x y
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t = 0 then EuclideanSpace.single 0 1 else 0
    let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t = 0 then 0 else EuclideanSpace.single 0 1
    (∀ [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)],
      (0 < 2) ∧
      IsCompact X ∧ IsCompact Y ∧
      X.Nonempty ∧ Y.Nonempty ∧
      (∀ t < 2, x t ∈ X) ∧ (∀ t < 2, y t ∈ Y) ∧
      (∀ y' ∈ Y, ConvexOn ℝ X (fun x' ↦ F x' y')) ∧
      (∀ x' ∈ X, ConcaveOn ℝ Y (fun y' ↦ F x' y')) ∧
      (∀ t < 2, y t ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun x' ↦ if x' ∈ X then (F x' (y t) : EReal) else ⊤) (x t)) ∧
      (∀ t < 2, -x t ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun y' ↦ if y' ∈ Y then (-F (x t) y' : EReal) else ⊤) (y t))) ∧
    dualityGap X Y F (weightedAverage 2 (fun _ ↦ 1) x) (weightedAverage 2 (fun _ ↦ 1) y) = 1 ∧
    weightedRegretMin 2 (fun _ ↦ 1) X y x = 1 ∧
    weightedRegretMax 2 (fun _ ↦ 1) Y x y = 1 ∧
    dualityGap X Y F (weightedAverage 2 (fun _ ↦ 1) x) (weightedAverage 2 (fun _ ↦ 1) y) ≤
      (weightedRegretMin 2 (fun _ ↦ 1) X y x + weightedRegretMax 2 (fun _ ↦ 1) Y x y) /
        (2 : ℝ) := by
  classical
  dsimp only
  set B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  set x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t = 0 then EuclideanSpace.single 0 1 else 0
  set y : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t = 0 then 0 else EuclideanSpace.single 0 1
  have hx0 : x 0 = e0 := rfl
  have hy1 : y 1 = e0 := rfl
  have hxmem : ∀ t < 2, x t ∈ B := fun t ht ↦ by
    interval_cases t
    · exact e0_mem_closedBall
    · simp only [x, B, one_ne_zero, ↓reduceIte, Metric.mem_closedBall_self zero_le_one]
  have hymem : ∀ t < 2, y t ∈ B := fun t ht ↦ by
    interval_cases t
    · simp only [y, B, ↓reduceIte, Metric.mem_closedBall_self zero_le_one]
    · exact e0_mem_closedBall
  have hxBar : weightedAverage 2 (fun _ ↦ 1) x = ((1 / 2 : ℝ) • e0) := by
    rw [weightedAverage_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_smul, x, ↓reduceIte,
      one_ne_zero, add_zero]
    norm_num [one_div]; rfl
  have hyBar : weightedAverage 2 (fun _ ↦ 1) y = ((1 / 2 : ℝ) • e0) := by
    rw [weightedAverage_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_smul, y, ↓reduceIte,
      one_ne_zero]
    norm_num [one_div]; rfl
  have hgap : dualityGap B B (fun a b ↦ inner ℝ a b)
      (weightedAverage 2 (fun _ ↦ 1) x) (weightedAverage 2 (fun _ ↦ 1) y) = 1 := by
    rw [hxBar, hyBar, dualityGap_closedBall_smul_e0 (by positivity) (by positivity)]
    norm_num
  have hRmin : weightedRegretMin 2 (fun _ ↦ 1) B y x = 1 := by
    rw [weightedRegretMin_apply, Finset.sum_range_succ, Finset.sum_range_one]
    have hsum_z : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ∑ t ∈ Finset.range 2, (1 : ℝ) * inner ℝ (y t) z) = fun z ↦ inner ℝ ((1 : ℝ) • e0) z := by
      ext z
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [y, e0]
    rw [hsum_z, sInf_smul_e0_closedBall (c := (1 : ℝ)) (by positivity)]
    simp only [x, y, ↓reduceIte, one_ne_zero, inner_zero_left, inner_zero_right, mul_zero,
      add_zero, sub_neg_eq_add, zero_add]
  have hRmax : weightedRegretMax 2 (fun _ ↦ 1) B x y = 1 := by
    rw [weightedRegretMax_apply, Finset.sum_range_succ, Finset.sum_range_one]
    have hsum_z : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ∑ t ∈ Finset.range 2, (1 : ℝ) * inner ℝ (x t) z) = fun z ↦ inner ℝ ((1 : ℝ) • e0) z := by
      ext z
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [x, e0]
    rw [hsum_z, sSup_smul_e0_closedBall (c := (1 : ℝ)) (by positivity)]
    simp only [x, y, ↓reduceIte, one_ne_zero, inner_zero_right, inner_zero_left, mul_zero,
      add_zero, sub_zero]
  refine ⟨fun [DecidablePred (· ∈ B)] [DecidablePred (· ∈ B)] ↦ ?_, hgap, hRmin, hRmax, ?_⟩
  · refine ⟨by decide, isCompact_closedBall 0 1, isCompact_closedBall 0 1,
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩, ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
      hxmem, hymem, fun y' _ ↦ convexOn_inner_left_closedBall y',
      fun x' _ ↦ concaveOn_inner_right_closedBall x',
      fun t ht ↦ subdiff_inner_left (hxmem t ht),
      fun t ht ↦ neg_subdiff_inner_right (hymem t ht)⟩
  · rw [hgap, hRmin, hRmax]
    norm_num

/-- Active non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for the alternating Folk theorem
`alternating_folk_dualityGap_le_of_isCompact`: `T = 2`, `θ 1 = 1`, `θ 2 = 2`, `x = [0, e₀, 0]`,
`y = [0, e₀]`, `f t = y t`, `g t = x (t + 1)`, evaluating `dualityGap = 1`,
`weightedRegretMin = 4`, `weightedRegretMax = 1`, strictly negative alternation drift `-2`, and
`1 ≤ (1 + 4 + (-2)) / 3`. -/
theorem bilinear_closedBall_alternating_folk_witness :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let Y : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun x y ↦ inner ℝ x y
    let θ : ℕ → ℝ := fun t ↦ if t = 1 then 1 else 2
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t = 1 then EuclideanSpace.single 0 1 else 0
    let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t = 0 then 0 else EuclideanSpace.single 0 1
    let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x (t + 1)
    (∀ [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)],
      (∀ t < 2, 0 ≤ θ (t + 1)) ∧
      0 < ∑ t ∈ Finset.range 2, θ (t + 1) ∧
      IsCompact X ∧ IsCompact Y ∧
      X.Nonempty ∧ Y.Nonempty ∧
      (∀ t ≤ 2, x t ∈ X) ∧ (∀ t < 2, y t ∈ Y) ∧
      (∀ y' ∈ Y, ConvexOn ℝ X (fun x' ↦ F x' y')) ∧
      (∀ x' ∈ X, ConcaveOn ℝ Y (fun y' ↦ F x' y')) ∧
      (∀ t < 2, y t ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun x' ↦ if x' ∈ X then (F x' (y t) : EReal) else ⊤) (x t)) ∧
      (∀ t < 2, -g t ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun y' ↦ if y' ∈ Y then (-F (x (t + 1)) y' : EReal) else ⊤) (y t))) ∧
    dualityGap X Y F
        (weightedAverage 2 (fun t ↦ θ (t + 1)) (fun t ↦ x (t + 1)))
        (weightedAverage 2 (fun t ↦ θ (t + 1)) y) = 1 ∧
    weightedRegretMin 2 (fun t ↦ θ (t + 1)) X y x = 4 ∧
    weightedRegretMax 2 (fun t ↦ θ (t + 1)) Y g y = 1 ∧
    ∑ t ∈ Finset.range 2, θ (t + 1) * (F (x (t + 1)) (y t) - F (x t) (y t)) = -2 ∧
    dualityGap X Y F
        (weightedAverage 2 (fun t ↦ θ (t + 1)) (fun t ↦ x (t + 1)))
        (weightedAverage 2 (fun t ↦ θ (t + 1)) y) ≤
      (weightedRegretMax 2 (fun t ↦ θ (t + 1)) Y g y +
          weightedRegretMin 2 (fun t ↦ θ (t + 1)) X y x +
          ∑ t ∈ Finset.range 2, θ (t + 1) * (F (x (t + 1)) (y t) - F (x t) (y t))) /
        ∑ t ∈ Finset.range 2, θ (t + 1) := by
  classical
  dsimp only
  set B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  set θ : ℕ → ℝ := fun t ↦ if t = 1 then 1 else 2
  set x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t = 1 then EuclideanSpace.single 0 1 else 0
  set y : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t = 0 then 0 else EuclideanSpace.single 0 1
  have hx1 : x 1 = e0 := rfl
  have hy1 : y 1 = e0 := rfl
  have hxmem : ∀ t ≤ 2, x t ∈ B := fun t ht ↦ by
    interval_cases t
    · simp only [x, B, zero_ne_one, ↓reduceIte, Metric.mem_closedBall_self zero_le_one]
    · exact e0_mem_closedBall
    · simp only [x, B, OfNat.ofNat_ne_one, ↓reduceIte, Metric.mem_closedBall_self zero_le_one]
  have hymem : ∀ t < 2, y t ∈ B := fun t ht ↦ by
    interval_cases t
    · simp only [y, B, ↓reduceIte, Metric.mem_closedBall_self zero_le_one]
    · exact e0_mem_closedBall
  have hS : ∑ t ∈ Finset.range 2, θ (t + 1) = 3 := by
    norm_num [Finset.sum_range_succ, θ]
  have hxBar : weightedAverage 2 (fun t ↦ θ (t + 1)) (fun t ↦ x (t + 1)) = ((1 / 3 : ℝ) • e0) := by
    rw [weightedAverage_apply, hS, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [θ, x, zero_add, Nat.reduceAdd, ↓reduceIte, OfNat.ofNat_ne_one, one_smul,
      smul_zero, add_zero, one_div]
    rfl
  have hyBar : weightedAverage 2 (fun t ↦ θ (t + 1)) y = ((2 / 3 : ℝ) • e0) := by
    rw [weightedAverage_apply, hS, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [θ, y, zero_add, Nat.reduceAdd, ↓reduceIte, OfNat.ofNat_ne_one,
      smul_zero, zero_add, hy1]
    rw [smul_smul]; norm_num
  have hgap : dualityGap B B (fun a b ↦ inner ℝ a b)
      (weightedAverage 2 (fun t ↦ θ (t + 1)) (fun t ↦ x (t + 1)))
      (weightedAverage 2 (fun t ↦ θ (t + 1)) y) = 1 := by
    rw [hxBar, hyBar, dualityGap_closedBall_smul_e0 (by positivity) (by positivity)]
    norm_num
  have he0 : inner ℝ e0 e0 = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_e0]; norm_num
  have hRmin : weightedRegretMin 2 (fun t ↦ θ (t + 1)) B y x = 4 := by
    rw [weightedRegretMin_apply, Finset.sum_range_succ, Finset.sum_range_one]
    have hsum_z : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ∑ t ∈ Finset.range 2, θ (t + 1) * inner ℝ (y t) z) =
        fun z ↦ inner ℝ ((2 : ℝ) • e0) z := by
      ext z
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [θ, y, real_inner_smul_left, e0]
    rw [hsum_z, sInf_smul_e0_closedBall (c := (2 : ℝ)) (by positivity)]
    simp only [θ, x, y, zero_add, Nat.reduceAdd, ↓reduceIte, OfNat.ofNat_ne_one,
      inner_zero_left, mul_zero, zero_add, hx1, hy1, he0, mul_one, sub_neg_eq_add]
    norm_num
  have hRmax : weightedRegretMax 2 (fun t ↦ θ (t + 1)) B (fun t ↦ x (t + 1)) y = 1 := by
    rw [weightedRegretMax_apply, Finset.sum_range_succ, Finset.sum_range_one]
    have hsum_z : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ∑ t ∈ Finset.range 2, θ (t + 1) * inner ℝ (x (t + 1)) z) =
        fun z ↦ inner ℝ ((1 : ℝ) • e0) z := by
      ext z
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [θ, x, e0]
    rw [hsum_z, sSup_smul_e0_closedBall (c := (1 : ℝ)) (by positivity)]
    simp only [θ, x, y, zero_add, Nat.reduceAdd, ↓reduceIte, OfNat.ofNat_ne_one, one_ne_zero,
      inner_zero_right, inner_zero_left, mul_zero, add_zero, sub_zero]
  have hdrift : ∑ t ∈ Finset.range 2,
      θ (t + 1) * (inner ℝ (x (t + 1)) (y t) - inner ℝ (x t) (y t)) = -2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [θ, x, y, zero_add, Nat.reduceAdd, ↓reduceIte, OfNat.ofNat_ne_one,
      inner_zero_right, inner_zero_left, sub_self, mul_zero, zero_sub, hx1, hy1, he0, zero_add]
    norm_num
  refine ⟨fun [DecidablePred (· ∈ B)] [DecidablePred (· ∈ B)] ↦ ?_,
    hgap, hRmin, hRmax, hdrift, ?_⟩
  · refine ⟨fun t _ ↦ by split_ifs <;> norm_num, by linarith,
      isCompact_closedBall 0 1, isCompact_closedBall 0 1,
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩, ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
      hxmem, hymem, fun y' _ ↦ convexOn_inner_left_closedBall y',
      fun x' _ ↦ concaveOn_inner_right_closedBall x',
      fun t ht ↦ subdiff_inner_left (hxmem t (Nat.le_of_lt ht)),
      fun t ht ↦ neg_subdiff_inner_right (hymem t ht)⟩
  · rw [hgap, hRmin, hRmax, hdrift, hS]
    norm_num

/-- Sharpness witness showing that the `BddBelow` guard in `weighted_folk_dualityGap_le` cannot be
dropped: for `F x y = max (⟪e₀, x⟫_ℝ + 1) 0` on `X = Set.univ` and `Y = {0}`, all convexity,
concavity, weight, and subgradient hypotheses hold, yet `dualityGap = 1` while the unguarded
`sInf` in `weightedRegretMin` returns `0` (`1 > 0`). -/
theorem exists_not_weighted_folk_dualityGap_le_without_bddBelow :
    ∃ (X Y : Set (EuclideanSpace ℝ (Fin 2))) (_ : DecidablePred (· ∈ X))
      (_ : DecidablePred (· ∈ Y)) (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (ω : ℕ → ℝ) (x f : ℕ → EuclideanSpace ℝ (Fin 2)) (y g : ℕ → EuclideanSpace ℝ (Fin 2)),
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      (∀ t < 1, 0 ≤ ω t) ∧
      0 < ∑ t ∈ Finset.range 1, ω t ∧
      X.Nonempty ∧ Y.Nonempty ∧
      (∀ t < 1, x t ∈ X) ∧ (∀ t < 1, y t ∈ Y) ∧
      (∀ y' ∈ Y, ConvexOn ℝ X (fun x' ↦ F x' y')) ∧
      (∀ x' ∈ X, ConcaveOn ℝ Y (fun y' ↦ F x' y')) ∧
      (∀ t < 1, f t ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun x' ↦ if x' ∈ X then (F x' (y t) : EReal) else ⊤) (x t)) ∧
      (∀ t < 1, -g t ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun y' ↦ if y' ∈ Y then (-F (x t) y' : EReal) else ⊤) (y t)) ∧
      (weightedRegretMin 1 ω X f x + weightedRegretMax 1 ω Y g y) /
          ∑ t ∈ Finset.range 1, ω t <
        dualityGap X Y F (weightedAverage 1 ω x) (weightedAverage 1 ω y) := by
  classical
  refine ⟨Set.univ, {0}, inferInstance, inferInstance,
    fun x' _ ↦ max (inner ℝ e0 x' + 1) 0, fun _ ↦ 1,
    fun _ ↦ 0, fun _ ↦ e0, fun _ ↦ 0, fun _ ↦ 0,
    inferInstance, fun _ _ ↦ zero_le_one, by simp, Set.univ_nonempty, Set.singleton_nonempty 0,
    fun _ _ ↦ Set.mem_univ _, fun _ _ ↦ Set.mem_singleton 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _
    refine ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ ?_⟩
    dsimp only
    have hlin : inner ℝ e0 (u • a + v • b) + 1 =
        u * (inner ℝ e0 a + 1) + v * (inner ℝ e0 b + 1) := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linarith
    rw [hlin, smul_eq_mul, smul_eq_mul]
    exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hv))
      (add_nonneg (mul_nonneg hu (le_max_right _ _)) (mul_nonneg hv (le_max_right _ _)))
  · intro x' _
    refine ⟨convex_singleton 0, fun a ha b hb u v _ _ huv ↦ ?_⟩
    rcases ha with rfl; rcases hb with rfl
    dsimp only
    rw [smul_eq_mul, smul_eq_mul, ← add_mul, huv, one_mul]
  · intro t ht
    rw [Nat.lt_one_iff] at ht
    subst ht
    refine (mem_subdifferential_ite_innerₗ_iff (Set.mem_univ 0)).2 fun x' _ ↦ ?_
    simp only [inner_zero_right, zero_add, sub_zero]
    have h1 : (1 : ℝ) + inner ℝ e0 x' ≤ max (inner ℝ e0 x' + 1) 0 := by
      linarith [le_max_left (inner ℝ e0 x' + 1) 0]
    simpa [max_eq_left (zero_le_one : (0 : ℝ) ≤ 1)] using h1
  · intro t ht
    rw [Nat.lt_one_iff] at ht
    subst ht
    refine (neg_mem_subdifferential_ite_innerₗ_neg_iff (Set.mem_singleton 0)).2 fun y' hy' ↦ ?_
    rcases hy' with rfl
    simp
  · have havg : weightedAverage 1 (fun _ ↦ 1) (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) = 0 := by
      simp [weightedAverage_apply]
    have hgap : dualityGap Set.univ {(0 : EuclideanSpace ℝ (Fin 2))}
        (fun x' _ ↦ max (inner ℝ e0 x' + 1) 0)
        (weightedAverage 1 (fun _ ↦ 1) (fun _ ↦ 0))
        (weightedAverage 1 (fun _ ↦ 1) (fun _ ↦ 0)) = 1 := by
      rw [havg, dualityGap_apply]
      have hsup : sSup ((fun _ : EuclideanSpace ℝ (Fin 2) ↦
          max (inner ℝ e0 (0 : EuclideanSpace ℝ (Fin 2)) + 1) 0) '' {0}) = 1 := by
        simp
      have hinf : sInf ((fun x' : EuclideanSpace ℝ (Fin 2) ↦
          max (inner ℝ e0 x' + 1) 0) '' Set.univ) = 0 := by
        refine IsLeast.csInf_eq ⟨⟨-e0, Set.mem_univ _, ?_⟩, ?_⟩
        · have he : inner ℝ e0 (-e0) = -1 := by
            rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_e0]; norm_num
          simp [he]
        · rintro _ ⟨z, _, rfl⟩
          exact le_max_right _ _
      rw [hsup, hinf]
      norm_num
    have hRmin : weightedRegretMin 1 (fun _ ↦ 1) Set.univ
        (fun _ ↦ e0) (fun _ ↦ 0) = 0 := by
      rw [weightedRegretMin_apply]
      have hnot : ¬ BddBelow ((fun z : EuclideanSpace ℝ (Fin 2) ↦
          ∑ _t ∈ Finset.range 1, (1 : ℝ) * inner ℝ e0 z) '' Set.univ) := by
        rintro ⟨m, hm⟩
        have hmem := hm ⟨(m - 1) • e0, Set.mem_univ _, rfl⟩
        simp only [Finset.sum_range_one, one_mul, real_inner_smul_right,
          real_inner_self_eq_norm_sq, norm_e0, one_pow, mul_one] at hmem
        linarith
      rw [Real.sInf_of_not_bddBelow hnot]
      simp
    have hRmax : weightedRegretMax 1 (fun _ ↦ 1) {(0 : EuclideanSpace ℝ (Fin 2))}
        (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
      simp [weightedRegretMax_apply]
    rw [hgap, hRmin, hRmax]
    norm_num

end Witnesses

end Papers.arxiv_2202_12277
