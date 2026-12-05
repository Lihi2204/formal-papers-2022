module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Kabanov, Arthur Sidorenko, "An
   Axiomatic Viewpoint on the Rogers--Veraart and Suzuki--Elsinger Models of Systemic Risk",
   arXiv:2212.13188 (v1), https://arxiv.org/abs/2212.13188v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_13188.FixedPoint

import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Compact

/-!
# MILP Objective, Uniform Bounds, and Problem P1 (`arXiv:2212.13188`, §3.1)

Formalization of the first half of Section 3 (`lines 371–425`) of Kabanov and Sidorenko
(`arXiv:2212.13188v1`, `Kabanov-Sidorenko.tex`), defining the
linear MILP objective, asset evaluation maps `x(p, V)` and `y(p, V)`, uniform upper bounds `κ`
and `κ₁`, and characterizing the maximal clearing pair `(p*, V*)` via Problem **P1**.

## Main declarations

- **Objective, asset maps, and bounds**: `milpObjective`, `assetsMap`, `defaultAssetsMap`,
  `equityBoundMax`, `assetsBoundMax`, `equityBoundVec_le_equityBoundMax`,
  `assetsMap_le_assetsBoundMax`.
- **Problem P1 (`maximal clearing pair`)**: `IsP1Admissible`,
  `isP1Admissible_of_isClearingPair`, `exists_isMaxOn_p1Admissible`, `p1Opt_binary_eq_decide`,
  `p1Opt_eq_maximalClearingPair`, `maximalClearingPair_isMaxOn_p1Admissible`.

## Source correspondence

- `Kabanov-Sidorenko.tex`, Section 3 (`lines 371–425`):
  - Objective `f` and asset maps `x(p, V)`, `y(p, V)` (`lines 374–381`):
    `milpObjective`, `assetsMap`, `defaultAssetsMap`.
  - Bounds `κ`, `κ₁` (`lines 384–385, 428`): `equityBoundMax`, `assetsBoundMax`.
  - Problem **P1** (`lines 387–424`): `IsP1Admissible`, `isP1Admissible_of_isClearingPair`,
    `exists_isMaxOn_p1Admissible`, `p1Opt_binary_eq_decide`, `p1Opt_eq_maximalClearingPair`,
    `maximalClearingPair_isMaxOn_p1Admissible`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2212_13188

/-! ### 1. MILP objective, asset operators, and uniform bounds -/

section ObjectiveAndBounds

variable {ι : Type*} [Fintype ι]

/-- Linear MILP objective `f(a, p, V) = ∑ i, (f₁ i * a i + f₂ i * p i + f₃ i * V i)`. -/
@[expose] def milpObjective (f₁ f₂ f₃ : ι → ℝ) (a : ι → Bool) (p V : ι → ℝ) : ℝ :=
  ∑ i, (f₁ i * (if a i then (1 : ℝ) else 0) + f₂ i * p i + f₃ i * V i)

/-- Definitional formula for `milpObjective`. -/
theorem milpObjective_def (f₁ f₂ f₃ : ι → ℝ) (a : ι → Bool) (p V : ι → ℝ) :
    milpObjective f₁ f₂ f₃ a p V =
      ∑ i, (f₁ i * (if a i then (1 : ℝ) else 0) + f₂ i * p i + f₃ i * V i) := rfl

/-- Total assets map `x(p, V) = e + Π' p + Θ' V`. -/
@[expose] def assetsMap (e : ι → ℝ) (P Θ : Matrix ι ι ℝ) (p V : ι → ℝ) (i : ι) : ℝ :=
  e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i

/-- Definitional formula for `assetsMap`. -/
theorem assetsMap_def (e : ι → ℝ) (P Θ : Matrix ι ι ℝ) (p V : ι → ℝ) :
    assetsMap e P Θ p V = fun i ↦ e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i := rfl

@[simp, grind =]
theorem assetsMap_apply (e : ι → ℝ) (P Θ : Matrix ι ι ℝ) (p V : ι → ℝ) (i : ι) :
    assetsMap e P Θ p V i = e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i := rfl

/-- Default-adjusted assets map `y(p, V) = α e + β Π' p + γ Θ' V`. -/
@[expose] def defaultAssetsMap (e : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (p V : ι → ℝ)
    (i : ι) : ℝ :=
  α * e i + β * (Pᵀ *ᵥ p) i + γ * (Θᵀ *ᵥ V) i

/-- Definitional formula for `defaultAssetsMap`. -/
theorem defaultAssetsMap_def (e : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (p V : ι → ℝ) :
    defaultAssetsMap e P Θ α β γ p V =
      fun i ↦ α * e i + β * (Pᵀ *ᵥ p) i + γ * (Θᵀ *ᵥ V) i := rfl

@[simp, grind =]
theorem defaultAssetsMap_apply (e : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (p V : ι → ℝ)
    (i : ι) :
    defaultAssetsMap e P Θ α β γ p V i = α * e i + β * (Pᵀ *ᵥ p) i + γ * (Θᵀ *ᵥ V) i := rfl

/-- Total assets are nonnegative when `0 ≤ e`, `0 ≤ p`, `0 ≤ V`, and `P, Θ ≥ 0`. -/
theorem assetsMap_nonneg {e : ι → ℝ} {P Θ : Matrix ι ι ℝ} (he : 0 ≤ e)
    (hP : ∀ i j, 0 ≤ P i j) (hΘ : ∀ i j, 0 ≤ Θ i j) {p V : ι → ℝ} (hp : 0 ≤ p) (hV : 0 ≤ V) :
    0 ≤ assetsMap e P Θ p V := fun i ↦
  add_nonneg (add_nonneg (he i) (Matrix.mulVec_nonneg (fun a b ↦ hP b a) hp i))
    (Matrix.mulVec_nonneg (fun a b ↦ hΘ b a) hV i)

/-- `assetsMap` is monotone in `(p, V)` when `P, Θ ≥ 0`. -/
theorem assetsMap_mono (e : ι → ℝ) {P Θ : Matrix ι ι ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hΘ : ∀ i j, 0 ≤ Θ i j)
    {p₁ p₂ V₁ V₂ : ι → ℝ} (hp : p₁ ≤ p₂) (hV : V₁ ≤ V₂) :
    assetsMap e P Θ p₁ V₁ ≤ assetsMap e P Θ p₂ V₂ := fun i ↦ by
  have hPp := Matrix.mulVec_mono (show ∀ a b, 0 ≤ Pᵀ a b from fun a b ↦ hP b a) hp i
  have hΘV := Matrix.mulVec_mono (show ∀ a b, 0 ≤ Θᵀ a b from fun a b ↦ hΘ b a) hV i
  rw [assetsMap_apply, assetsMap_apply]; linarith

/-- Default-adjusted assets are nonnegative when `0 ≤ e, p, V`, `P, Θ ≥ 0`, and `α, β, γ ≥ 0`. -/
theorem defaultAssetsMap_nonneg {e : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ} (he : 0 ≤ e)
    (hP : ∀ i j, 0 ≤ P i j) (hΘ : ∀ i j, 0 ≤ Θ i j) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {p V : ι → ℝ} (hp : 0 ≤ p) (hV : 0 ≤ V) :
    0 ≤ defaultAssetsMap e P Θ α β γ p V := fun i ↦ by
  rw [defaultAssetsMap_apply]
  have hei : 0 ≤ e i := he i
  have hPp : 0 ≤ (Pᵀ *ᵥ p) i := Matrix.mulVec_nonneg (fun a b ↦ hP b a) hp i
  have hΘV : 0 ≤ (Θᵀ *ᵥ V) i := Matrix.mulVec_nonneg (fun a b ↦ hΘ b a) hV i
  positivity

/-- `defaultAssetsMap` is monotone in `(p, V)` when `P, Θ ≥ 0` and `0 ≤ β, γ`. -/
theorem defaultAssetsMap_mono (e : ι → ℝ) {P Θ : Matrix ι ι ℝ} (α : ℝ) {β γ : ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hΘ : ∀ i j, 0 ≤ Θ i j) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {p₁ p₂ V₁ V₂ : ι → ℝ} (hp : p₁ ≤ p₂) (hV : V₁ ≤ V₂) :
    defaultAssetsMap e P Θ α β γ p₁ V₁ ≤ defaultAssetsMap e P Θ α β γ p₂ V₂ := fun i ↦ by
  have hPp := Matrix.mulVec_mono (show ∀ a b, 0 ≤ Pᵀ a b from fun a b ↦ hP b a) hp i
  have hΘV := Matrix.mulVec_mono (show ∀ a b, 0 ≤ Θᵀ a b from fun a b ↦ hΘ b a) hV i
  rw [defaultAssetsMap_apply, defaultAssetsMap_apply]; nlinarith

/-- Default-adjusted assets satisfy `y(p, V) ≤ x(p, V)` under the standing assumptions. -/
theorem defaultAssetsMap_le_assetsMap {e : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hP : ∀ i j, 0 ≤ P i j) (hΘ : ∀ i j, 0 ≤ Θ i j)
    (hα : α ≤ 1) (hβ : β ≤ 1) (hγ : γ ≤ 1)
    {p V : ι → ℝ} (hp : 0 ≤ p) (hV : 0 ≤ V) :
    defaultAssetsMap e P Θ α β γ p V ≤ assetsMap e P Θ p V := fun i ↦ by
  have hPp : 0 ≤ (Pᵀ *ᵥ p) i := Matrix.mulVec_nonneg (fun a b ↦ hP b a) hp i
  have hΘV : 0 ≤ (Θᵀ *ᵥ V) i := Matrix.mulVec_nonneg (fun a b ↦ hΘ b a) hV i
  rw [defaultAssetsMap_apply, assetsMap_apply]
  exact add_le_add (add_le_add (mul_le_of_le_one_left (he i) hα)
    (mul_le_of_le_one_left hPp hβ)) (mul_le_of_le_one_left hΘV hγ)

private lemma bool_ite_mono {b₁ b₂ : Bool} (hb : b₁ ≤ b₂) :
    (if b₁ then (1 : ℝ) else 0) ≤ if b₂ then (1 : ℝ) else 0 := by
  cases b₁ <;> cases b₂
  · exact le_rfl
  · exact zero_le_one
  · exact absurd hb (by decide)
  · exact le_rfl

/-- Strict monotonicity of `milpObjective` when one coordinate strictly increases with positive
weight. -/
theorem milpObjective_lt_of_le_of_exists_lt (f₁ f₂ f₃ : ι → ℝ)
    (hf₁ : ∀ i, 0 ≤ f₁ i) (hf₂ : ∀ i, 0 ≤ f₂ i) (hf₃ : ∀ i, 0 ≤ f₃ i)
    {a₁ a₂ : ι → Bool} {p₁ p₂ V₁ V₂ : ι → ℝ} (ha : a₁ ≤ a₂) (hp : p₁ ≤ p₂) (hV : V₁ ≤ V₂)
    (hlt : ∃ i, (a₁ i = false ∧ a₂ i = true ∧ 0 < f₁ i) ∨
      (p₁ i < p₂ i ∧ 0 < f₂ i) ∨ (V₁ i < V₂ i ∧ 0 < f₃ i)) :
    milpObjective f₁ f₂ f₃ a₁ p₁ V₁ < milpObjective f₁ f₂ f₃ a₂ p₂ V₂ := by
  simp only [milpObjective_def]
  refine Finset.sum_lt_sum (fun i _ ↦ add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (bool_ite_mono (ha i)) (hf₁ i))
      (mul_le_mul_of_nonneg_left (hp i) (hf₂ i)))
    (mul_le_mul_of_nonneg_left (hV i) (hf₃ i))) ?_
  obtain ⟨i, hi⟩ := hlt
  refine ⟨i, Finset.mem_univ i, ?_⟩
  have ha_le := mul_le_mul_of_nonneg_left (bool_ite_mono (ha i)) (hf₁ i)
  have hp_le := mul_le_mul_of_nonneg_left (hp i) (hf₂ i)
  have hV_le := mul_le_mul_of_nonneg_left (hV i) (hf₃ i)
  rcases hi with ⟨h1, h2, hf⟩ | ⟨hltp, hf⟩ | ⟨hltV, hf⟩
  · have ha_lt : f₁ i * (if a₁ i then (1 : ℝ) else 0) < f₁ i * (if a₂ i then (1 : ℝ) else 0) :=
      by simp [h1, h2, hf]
    linarith
  · linarith [mul_lt_mul_of_pos_left hltp hf]
  · linarith [mul_lt_mul_of_pos_left hltV hf]

/-- Single-coordinate update inequalities for `milpObjective`. -/
theorem milpObjective_update_lt [DecidableEq ι] (f₁ f₂ f₃ : ι → ℝ) (j : ι)
    (a : ι → Bool) (p V : ι → ℝ) :
    (0 < f₁ j → a j = false →
      milpObjective f₁ f₂ f₃ a p V < milpObjective f₁ f₂ f₃ (Function.update a j true) p V) ∧
    (0 < f₁ j → a j = true →
      milpObjective f₁ f₂ f₃ (Function.update a j false) p V < milpObjective f₁ f₂ f₃ a p V) ∧
    (∀ q : ℝ, 0 < f₂ j → p j < q →
      milpObjective f₁ f₂ f₃ a p V < milpObjective f₁ f₂ f₃ a (Function.update p j q) V) ∧
    (∀ q : ℝ, 0 < f₂ j → q < p j →
      milpObjective f₁ f₂ f₃ a (Function.update p j q) V < milpObjective f₁ f₂ f₃ a p V) ∧
    (∀ w : ℝ, 0 < f₃ j → V j < w →
      milpObjective f₁ f₂ f₃ a p V < milpObjective f₁ f₂ f₃ a p (Function.update V j w)) ∧
    (∀ w : ℝ, 0 < f₃ j → w < V j →
      milpObjective f₁ f₂ f₃ a p (Function.update V j w) < milpObjective f₁ f₂ f₃ a p V) := by
  have hsum : ∀ (b : ι → Bool) (x y : ι → ℝ), milpObjective f₁ f₂ f₃ b x y =
      (f₁ j * (if b j then 1 else 0) + f₂ j * x j + f₃ j * y j) +
        ∑ i ∈ Finset.univ.erase j, (f₁ i * (if b i then 1 else 0) + f₂ i * x i + f₃ i * y i) :=
    fun b x y ↦ by rw [milpObjective_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have herase_a : ∀ v : Bool,
      ∑ i ∈ Finset.univ.erase j,
        (f₁ i * (if Function.update a j v i then (1 : ℝ) else 0) + f₂ i * p i + f₃ i * V i) =
      ∑ i ∈ Finset.univ.erase j, (f₁ i * (if a i then (1 : ℝ) else 0) + f₂ i * p i + f₃ i * V i) :=
    fun v ↦ Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  have herase_p : ∀ q : ℝ,
      ∑ i ∈ Finset.univ.erase j,
        (f₁ i * (if a i then (1 : ℝ) else 0) + f₂ i * Function.update p j q i + f₃ i * V i) =
      ∑ i ∈ Finset.univ.erase j, (f₁ i * (if a i then (1 : ℝ) else 0) + f₂ i * p i + f₃ i * V i) :=
    fun q ↦ Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  have herase_V : ∀ w : ℝ,
      ∑ i ∈ Finset.univ.erase j,
        (f₁ i * (if a i then (1 : ℝ) else 0) + f₂ i * p i + f₃ i * Function.update V j w i) =
      ∑ i ∈ Finset.univ.erase j, (f₁ i * (if a i then (1 : ℝ) else 0) + f₂ i * p i + f₃ i * V i) :=
    fun w ↦ Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  refine ⟨fun hf ha ↦ ?_, fun hf ha ↦ ?_, fun q hf hq ↦ ?_, fun q hf hq ↦ ?_,
    fun w hf hw ↦ ?_, fun w hf hw ↦ ?_⟩
  · rw [hsum a p V, hsum (Function.update a j true) p V, herase_a]
    simp only [ha, Bool.false_eq_true, ↓reduceIte, Function.update_self, mul_zero, mul_one]
    linarith
  · rw [hsum a p V, hsum (Function.update a j false) p V, herase_a]
    simp only [ha, ↓reduceIte, Function.update_self, Bool.false_eq_true, mul_zero, mul_one]
    linarith
  · rw [hsum a p V, hsum a (Function.update p j q) V, herase_p, Function.update_self]; nlinarith
  · rw [hsum a p V, hsum a (Function.update p j q) V, herase_p, Function.update_self]; nlinarith
  · rw [hsum a p V, hsum a p (Function.update V j w), herase_V, Function.update_self]; nlinarith
  · rw [hsum a p V, hsum a p (Function.update V j w), herase_V, Function.update_self]; nlinarith

/-- Continuity of `milpObjective` in `(p, V)`. -/
theorem continuous_milpObjective (f₁ f₂ f₃ : ι → ℝ) (a : ι → Bool) :
    Continuous fun pv : (ι → ℝ) × (ι → ℝ) ↦ milpObjective f₁ f₂ f₃ a pv.1 pv.2 := by
  simp only [milpObjective_def]
  exact continuous_finsetSum _ fun i _ ↦
    (continuous_const.add (continuous_const.mul ((continuous_apply i).comp continuous_fst))).add
      (continuous_const.mul ((continuous_apply i).comp continuous_snd))

/-- Continuity of each coordinate of `assetsMap` in `(p, V)`. -/
theorem continuous_assetsMap_coord (e : ι → ℝ) (P Θ : Matrix ι ι ℝ) (i : ι) :
    Continuous fun pv : (ι → ℝ) × (ι → ℝ) ↦ assetsMap e P Θ pv.1 pv.2 i := by
  simp only [assetsMap_apply, Matrix.mulVec, dotProduct]
  exact (continuous_const.add (continuous_finsetSum _ fun j _ ↦
    continuous_const.mul ((continuous_apply j).comp continuous_fst))).add
    (continuous_finsetSum _ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp continuous_snd))

/-- Continuity of each coordinate of `defaultAssetsMap` in `(p, V)`. -/
theorem continuous_defaultAssetsMap_coord (e : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ)
    (i : ι) :
    Continuous fun pv : (ι → ℝ) × (ι → ℝ) ↦ defaultAssetsMap e P Θ α β γ pv.1 pv.2 i := by
  simp only [defaultAssetsMap_apply, Matrix.mulVec, dotProduct]
  exact (continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun j _ ↦
    continuous_const.mul ((continuous_apply j).comp continuous_fst)))).add
    (continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp continuous_snd)))

/-- Uniform equity upper bound `κ = ‖K‖_∞ = ‖equityBoundVec e l P Θ‖`. -/
@[expose] noncomputable def equityBoundMax [DecidableEq ι] (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) : ℝ :=
  ‖equityBoundVec e l P Θ‖

/-- Definitional formula for `equityBoundMax`. -/
theorem equityBoundMax_def [DecidableEq ι] (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) :
    equityBoundMax e l P Θ = ‖equityBoundVec e l P Θ‖ := rfl

/-- `0 ≤ κ = equityBoundMax e l P Θ`. -/
theorem equityBoundMax_nonneg [DecidableEq ι] (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) :
    0 ≤ equityBoundMax e l P Θ := norm_nonneg _

/-- Every coordinate of `equityBoundVec e l P Θ` is at most `equityBoundMax e l P Θ`. -/
theorem equityBoundVec_le_equityBoundMax [DecidableEq ι] (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ)
    (i : ι) : equityBoundVec e l P Θ i ≤ equityBoundMax e l P Θ :=
  (le_abs_self _).trans (norm_le_pi_norm (equityBoundVec e l P Θ) i)

/-- Every equity solution `H(p) i` for `p ≤ l` is bounded by `κ = equityBoundMax e l P Θ`. -/
theorem equitySol_le_equityBoundMax [DecidableEq ι] {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0) {p : ι → ℝ} (hp : p ≤ l) (i : ι) :
    equitySol e l P Θ p i ≤ equityBoundMax e l P Θ :=
  (equitySol_le_equityBoundVec hP hΘ hEig hp i).trans
    (equityBoundVec_le_equityBoundMax e l P Θ i)

/-- Uniform asset upper bound `κ₁ = ‖e + Π' l + κ Θ' 1‖_∞`. -/
@[expose] noncomputable def assetsBoundMax [DecidableEq ι] (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) : ℝ :=
  ‖fun i ↦ e i + (Pᵀ *ᵥ l) i + equityBoundMax e l P Θ * (Θᵀ *ᵥ 1) i‖

/-- Definitional formula for `assetsBoundMax`. -/
theorem assetsBoundMax_def [DecidableEq ι] (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) :
    assetsBoundMax e l P Θ =
      ‖fun i ↦ e i + (Pᵀ *ᵥ l) i + equityBoundMax e l P Θ * (Θᵀ *ᵥ 1) i‖ := rfl

/-- `0 ≤ κ₁ = assetsBoundMax e l P Θ`. -/
theorem assetsBoundMax_nonneg [DecidableEq ι] (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) :
    0 ≤ assetsBoundMax e l P Θ := norm_nonneg _

/-- Whenever `p ≤ l` and `V ≤ K = equityBoundVec e l P Θ`, total assets at `(p, V)` are bounded
above by `κ₁ = assetsBoundMax e l P Θ`. -/
theorem assetsMap_le_assetsBoundMax [DecidableEq ι] {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hΘ : ∀ i j, 0 ≤ Θ i j) {p V : ι → ℝ} (hp : p ≤ l)
    (hV : V ≤ equityBoundVec e l P Θ) (i : ι) :
    e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i ≤ assetsBoundMax e l P Θ := by
  have hPp := Matrix.mulVec_mono (show ∀ a b, 0 ≤ Pᵀ a b from fun a b ↦ hP b a) hp i
  have hVK : V ≤ equityBoundMax e l P Θ • (1 : ι → ℝ) := fun j ↦ by
    simpa [Pi.smul_apply, smul_eq_mul] using
      (hV j).trans (equityBoundVec_le_equityBoundMax e l P Θ j)
  have hΘV : (Θᵀ *ᵥ V) i ≤ equityBoundMax e l P Θ * (Θᵀ *ᵥ (1 : ι → ℝ)) i := by
    simpa [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] using
      Matrix.mulVec_mono (show ∀ a b, 0 ≤ Θᵀ a b from fun a b ↦ hΘ b a) hVK i
  have hle : e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i ≤
      e i + (Pᵀ *ᵥ l) i + equityBoundMax e l P Θ * (Θᵀ *ᵥ (1 : ι → ℝ)) i := by linarith
  exact hle.trans ((le_abs_self _).trans
    (norm_le_pi_norm
      (fun j ↦ e j + (Pᵀ *ᵥ l) j + equityBoundMax e l P Θ * (Θᵀ *ᵥ (1 : ι → ℝ)) j) i))

end ObjectiveAndBounds

/-! ### 2. Problem P1 and the maximal clearing pair (`lines 387–425`) -/

section ProblemP1

variable {ι : Type*} [Fintype ι]

/-- Admissibility predicate for Problem **P1** on `{0,1}^N × [0, l] × ℝ_+^N`. -/
@[expose] def IsP1Admissible (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ κ : ℝ) (a : ι → Bool)
    (p V : ι → ℝ) : Prop :=
  p ∈ Set.Icc 0 l ∧ 0 ≤ V ∧
    (∀ i, p i ≤ defaultAssetsMap e P Θ α β γ p V i + (if a i then l i else 0)) ∧
    (∀ i, (if a i then l i else 0) ≤ assetsMap e P Θ p V i) ∧
    (∀ i, V i ≤ assetsMap e P Θ p V i - (if a i then l i else 0)) ∧
    (∀ i, V i ≤ if a i then κ else 0)

/-- Definitional expansion of `IsP1Admissible`. -/
theorem isP1Admissible_def (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ κ : ℝ) (a : ι → Bool)
    (p V : ι → ℝ) :
    IsP1Admissible e l P Θ α β γ κ a p V =
      (p ∈ Set.Icc 0 l ∧ 0 ≤ V ∧
        (∀ i, p i ≤ defaultAssetsMap e P Θ α β γ p V i + (if a i then l i else 0)) ∧
        (∀ i, (if a i then l i else 0) ≤ assetsMap e P Θ p V i) ∧
        (∀ i, V i ≤ assetsMap e P Θ p V i - (if a i then l i else 0)) ∧
        (∀ i, V i ≤ if a i then κ else 0)) := rfl

@[simp, grind =]
theorem isP1Admissible_iff {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ κ : ℝ} {a : ι → Bool}
    {p V : ι → ℝ} :
    IsP1Admissible e l P Θ α β γ κ a p V ↔
      p ∈ Set.Icc 0 l ∧ 0 ≤ V ∧
        (∀ i, p i ≤ defaultAssetsMap e P Θ α β γ p V i + (if a i then l i else 0)) ∧
        (∀ i, (if a i then l i else 0) ≤ assetsMap e P Θ p V i) ∧
        (∀ i, V i ≤ assetsMap e P Θ p V i - (if a i then l i else 0)) ∧
        (∀ i, V i ≤ if a i then κ else 0) := Iff.rfl

/-- Every clearing pair `(p, V) ∈ 𝒫` yields an admissible **P1** triple `(1_{p=l}, p, V)` at
`κ = equityBoundMax e l P Θ`. -/
theorem isP1Admissible_of_isClearingPair [DecidableEq ι] {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ}
    {α β γ : ℝ} (he : 0 ≤ e) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {p V : ι → ℝ} (h : IsClearingPair e l P Θ α β γ p V) :
    IsP1Admissible e l P Θ α β γ (equityBoundMax e l P Θ)
      (fun i ↦ decide (p i = l i)) p V := by
  have hcp := isClearingPair_iff.mp h
  have hVsol : V = equitySol e l P Θ p := eq_equitySol_of_isClearingPair hΘ hEig h
  have hy0 := defaultAssetsMap_nonneg he hP hΘ.nonneg hα hβ hγ hcp.1.1 hcp.2.1
  have hx0 := assetsMap_nonneg he hP hΘ.nonneg hcp.1.1 hcp.2.1
  refine isP1Admissible_iff.mpr ⟨hcp.1, hcp.2.1, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · by_cases hpi : p i = l i
    · simp only [hpi, decide_true, ↓reduceIte]
      have hyi : 0 ≤ defaultAssetsMap e P Θ α β γ p V i := hy0 i
      linarith
    · simp only [hpi, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [defaultAssetsMap_apply]; linarith [(hcp.2.2.2.1 i).resolve_left hpi]
  · by_cases hpi : p i = l i
    · simp only [hpi, decide_true, ↓reduceIte, assetsMap_apply]; linarith [hcp.2.2.1 i]
    · simp only [hpi, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hx0 i
  · have hVi := hcp.2.2.2.2 i
    by_cases hpi : p i = l i
    · simp only [hpi, decide_true, ↓reduceIte] at hVi ⊢; rw [assetsMap_apply, hVi]
    · simp only [hpi, decide_false, Bool.false_eq_true, ↓reduceIte, sub_zero] at hVi ⊢
      rw [hVi]; exact hx0 i
  · by_cases hpi : p i = l i
    · simp only [hpi, decide_true, ↓reduceIte, hVsol]
      exact equitySol_le_equityBoundMax hP hΘ hEig hcp.1.2 i
    · have hVi := hcp.2.2.2.2 i
      simp only [hpi, decide_false, Bool.false_eq_true, ↓reduceIte] at hVi ⊢; exact hVi.le

private lemma isClosed_p1Slice (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ κ : ℝ) (a : ι → Bool) :
    IsClosed {pv : (ι → ℝ) × (ι → ℝ) | IsP1Admissible e l P Θ α β γ κ a pv.1 pv.2} := by
  have h1 : IsClosed {pv : (ι → ℝ) × (ι → ℝ) | pv.1 ∈ Set.Icc 0 l} :=
    isClosed_Icc.preimage continuous_fst
  have h2 : IsClosed {pv : (ι → ℝ) × (ι → ℝ) | 0 ≤ pv.2} :=
    isClosed_Ici.preimage continuous_snd
  have hp (i : ι) : Continuous fun pv : (ι → ℝ) × (ι → ℝ) ↦ pv.1 i :=
    (continuous_apply i).comp continuous_fst
  have hV (i : ι) : Continuous fun pv : (ι → ℝ) × (ι → ℝ) ↦ pv.2 i :=
    (continuous_apply i).comp continuous_snd
  have h3 : IsClosed {pv : (ι → ℝ) × (ι → ℝ) |
      ∀ i, pv.1 i ≤ defaultAssetsMap e P Θ α β γ pv.1 pv.2 i + (if a i then l i else 0)} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le (hp i)
      ((continuous_defaultAssetsMap_coord e P Θ α β γ i).add continuous_const)
  have h4 : IsClosed {pv : (ι → ℝ) × (ι → ℝ) |
      ∀ i, (if a i then l i else 0) ≤ assetsMap e P Θ pv.1 pv.2 i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_assetsMap_coord e P Θ i)
  have h5 : IsClosed {pv : (ι → ℝ) × (ι → ℝ) |
      ∀ i, pv.2 i ≤ assetsMap e P Θ pv.1 pv.2 i - (if a i then l i else 0)} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦
      isClosed_le (hV i) ((continuous_assetsMap_coord e P Θ i).sub continuous_const)
  have h6 : IsClosed {pv : (ι → ℝ) × (ι → ℝ) | ∀ i, pv.2 i ≤ if a i then κ else 0} := by
    rw [Set.ofPred_forall]; exact isClosed_iInter fun i ↦ isClosed_le (hV i) continuous_const
  simpa only [isP1Admissible_def, Set.ofPred_and] using
    h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

/-- Problem **P1** admits an optimal admissible triple attaining the global maximum of
`milpObjective f₁ f₂ f₃` under the standing network assumptions. -/
theorem exists_isMaxOn_p1Admissible [DecidableEq ι] {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ}
    {α β γ : ℝ} (f₁ f₂ f₃ : ι → ℝ) (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j)
    (hΘ : Θ.IsRowSubstochastic) (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) :
    let S : Set ((ι → Bool) × (ι → ℝ) × (ι → ℝ)) :=
      {apv | IsP1Admissible e l P Θ α β γ (equityBoundMax e l P Θ) apv.1 apv.2.1 apv.2.2}
    ∃ apv ∈ S, IsMaxOn (fun apv ↦ milpObjective f₁ f₂ f₃ apv.1 apv.2.1 apv.2.2) S apv := by
  classical
  intro S
  let κ := equityBoundMax e l P Θ
  let slice : (ι → Bool) → Set ((ι → ℝ) × (ι → ℝ)) :=
    fun a ↦ {pv | IsP1Admissible e l P Θ α β γ κ a pv.1 pv.2}
  have hbox : IsCompact (Set.Icc ((0 : ι → ℝ), (0 : ι → ℝ)) (l, fun _ ↦ κ)) := isCompact_Icc
  have hcomp : ∀ a, IsCompact (slice a) := fun a ↦ by
    refine hbox.of_isClosed_subset (isClosed_p1Slice e l P Θ α β γ κ a) fun pv hpv ↦ ?_
    have hadm := isP1Admissible_iff.mp (Set.mem_ofPred_eq.mp hpv)
    refine ⟨⟨hadm.1.1, hadm.2.1⟩, ⟨hadm.1.2, fun i ↦ ?_⟩⟩
    have hi := hadm.2.2.2.2.2 i
    by_cases hai : a i = true
    · simpa [hai] using hi
    · simp only [hai, Bool.false_eq_true, ↓reduceIte] at hi
      exact hi.trans (equityBoundMax_nonneg e l P Θ)
  have hmax_slice : ∀ a : ι → Bool, (slice a).Nonempty →
      ∃ pv ∈ slice a, IsMaxOn (fun pv ↦ milpObjective f₁ f₂ f₃ a pv.1 pv.2) (slice a) pv :=
    fun a hne ↦ (hcomp a).exists_isMaxOn hne (continuous_milpObjective f₁ f₂ f₃ a).continuousOn
  let active : Finset (ι → Bool) := Finset.univ.filter fun a ↦ (slice a).Nonempty
  have hcp_mem := (mem_clearingPairs_iff).mp (isGreatest_clearingPairs he hl hP hΘ hEig hα hβ hγ).1
  set pMax := (maximalClearingPair e l P Θ α β γ).1
  set VMax := (maximalClearingPair e l P Θ α β γ).2
  let aMax : ι → Bool := fun i ↦ decide (pMax i = l i)
  have hadmMax : (pMax, VMax) ∈ slice aMax :=
    Set.mem_ofPred_eq.mpr (isP1Admissible_of_isClearingPair he hP hΘ hEig hα.1 hβ.1 hγ.1 hcp_mem)
  have hactive_ne : active.Nonempty :=
    ⟨aMax, Finset.mem_filter.mpr ⟨Finset.mem_univ aMax, ⟨(pMax, VMax), hadmMax⟩⟩⟩
  let pick : (ι → Bool) → (ι → ℝ) × (ι → ℝ) := fun a ↦
    if h : (slice a).Nonempty then (hmax_slice a h).choose else (0, 0)
  have hpick_spec : ∀ a ∈ active,
      pick a ∈ slice a ∧ IsMaxOn (fun pv ↦ milpObjective f₁ f₂ f₃ a pv.1 pv.2) (slice a) (pick a) :=
    fun a ha ↦ by
      have hne : (slice a).Nonempty := (Finset.mem_filter.mp ha).2
      simpa [pick, hne] using (hmax_slice a hne).choose_spec
  obtain ⟨aOpt, haOpt_mem, haOpt_max⟩ := Finset.exists_max_image active
    (fun a ↦ milpObjective f₁ f₂ f₃ a (pick a).1 (pick a).2) hactive_ne
  refine ⟨(aOpt, pick aOpt),
    Set.mem_ofPred_eq.mpr (Set.mem_ofPred_eq.mp (hpick_spec aOpt haOpt_mem).1), ?_⟩
  rintro ⟨a, p, V⟩ hapv
  have hapv' := Set.mem_ofPred_eq.mp hapv
  have ha_act : a ∈ active :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ a, ⟨(p, V), Set.mem_ofPred_eq.mpr hapv'⟩⟩
  exact ((hpick_spec a ha_act).2 (Set.mem_ofPred_eq.mpr hapv')).trans (haOpt_max a ha_act)

/-- Any optimal triple `(a, p, V)` of Problem **P1** with positive objective weights satisfies
`a i = decide (p i = l i)` for all `i`. -/
theorem p1Opt_binary_eq_decide {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ κ : ℝ}
    {f₁ f₂ f₃ : ι → ℝ} (hf₁ : ∀ i, 0 < f₁ i) (hf₂ : ∀ i, 0 < f₂ i)
    (he : 0 ≤ e) (hP : ∀ i j, 0 ≤ P i j) (hΘ : ∀ i j, 0 ≤ Θ i j)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) (hκ : 0 ≤ κ)
    {a : ι → Bool} {p V : ι → ℝ}
    (hadm : IsP1Admissible e l P Θ α β γ κ a p V)
    (hopt : IsMaxOn (fun apv ↦ milpObjective f₁ f₂ f₃ apv.1 apv.2.1 apv.2.2)
      {apv | IsP1Admissible e l P Θ α β γ κ apv.1 apv.2.1 apv.2.2} (a, p, V)) :
    a = fun i ↦ decide (p i = l i) := by
  classical
  have h1 := isP1Admissible_iff.mp hadm
  ext j
  by_cases hpj : p j = l j
  · simp only [hpj, decide_true]
    by_contra hfalse
    have haj : a j = false := Bool.eq_false_iff.mpr hfalse
    have hVj0 : V j = 0 := by
      have hle := h1.2.2.2.2.2 j
      simp only [haj, Bool.false_eq_true, ↓reduceIte] at hle
      exact le_antisymm hle (h1.2.1 j)
    have h31 := h1.2.2.1 j
    simp only [haj, Bool.false_eq_true, ↓reduceIte, add_zero, hpj] at h31
    have hll : l j ≤ assetsMap e P Θ p V j := h31.trans
      (defaultAssetsMap_le_assetsMap he hP hΘ hα.2 hβ.2 hγ.2 h1.1.1 h1.2.1 j)
    let a' := Function.update a j true
    have hadm' : IsP1Admissible e l P Θ α β γ κ a' p V := by
      refine isP1Admissible_iff.mpr ⟨h1.1, h1.2.1, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · by_cases hij : i = j
        · subst hij; simp only [a', Function.update_self, ↓reduceIte]
          have hy0 : 0 ≤ defaultAssetsMap e P Θ α β γ p V i :=
            defaultAssetsMap_nonneg he hP hΘ hα.1 hβ.1 hγ.1 h1.1.1 h1.2.1 i
          linarith [hpj]
        · simpa [a', hij] using h1.2.2.1 i
      · by_cases hij : i = j
        · subst hij; simpa [a'] using hll
        · simpa [a', hij] using h1.2.2.2.1 i
      · by_cases hij : i = j
        · subst hij; simp only [a', Function.update_self, ↓reduceIte]; linarith [hVj0, hll]
        · simpa [a', hij] using h1.2.2.2.2.1 i
      · by_cases hij : i = j
        · subst hij; simp only [a', Function.update_self, ↓reduceIte]; linarith [hVj0, hκ]
        · simpa [a', hij] using h1.2.2.2.2.2 i
    have hlt := (milpObjective_update_lt f₁ f₂ f₃ j a p V).1 (hf₁ j) haj
    have hmem' : (a', p, V) ∈ {apv | IsP1Admissible e l P Θ α β γ κ apv.1 apv.2.1 apv.2.2} :=
      Set.mem_ofPred_eq.mpr hadm'
    linarith [show milpObjective f₁ f₂ f₃ a' p V ≤ milpObjective f₁ f₂ f₃ a p V from hopt hmem']
  · simp only [hpj, decide_false]
    cases haj : a j
    · rfl
    · exfalso
      have hpj_lt : p j < l j := lt_of_le_of_ne (h1.1.2 j) hpj
      let p' := Function.update p j (l j)
      have hpp' : p ≤ p' := fun i ↦ by
        by_cases hij : i = j
        · subst hij; simp [p', hpj_lt.le]
        · simp [p', hij]
      have hadm' : IsP1Admissible e l P Θ α β γ κ a p' V := by
        refine isP1Admissible_iff.mpr ⟨⟨fun i ↦ (h1.1.1 i).trans (hpp' i), fun i ↦ ?_⟩, h1.2.1,
          fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, h1.2.2.2.2.2⟩
        · by_cases hij : i = j
          · subst hij; simp [p']
          · simpa [p', hij] using h1.1.2 i
        · have hy := defaultAssetsMap_mono e α hP hΘ hβ.1 hγ.1 hpp' (le_rfl : V ≤ V) i
          by_cases hij : i = j
          · subst hij; simp only [p', Function.update_self, haj, ↓reduceIte]
            have hy0 : 0 ≤ defaultAssetsMap e P Θ α β γ p V i :=
              defaultAssetsMap_nonneg he hP hΘ hα.1 hβ.1 hγ.1 h1.1.1 h1.2.1 i
            dsimp only [p'] at hy; linarith
          · simp only [p', Function.update_of_ne hij]; linarith [h1.2.2.1 i, hy]
        · linarith [h1.2.2.2.1 i, assetsMap_mono e hP hΘ hpp' (le_rfl : V ≤ V) i]
        · linarith [h1.2.2.2.2.1 i, assetsMap_mono e hP hΘ hpp' (le_rfl : V ≤ V) i]
      have hlt := (milpObjective_update_lt f₁ f₂ f₃ j a p V).2.2.1 (l j) (hf₂ j) hpj_lt
      have hmem' : (a, p', V) ∈ {apv | IsP1Admissible e l P Θ α β γ κ apv.1 apv.2.1 apv.2.2} :=
        Set.mem_ofPred_eq.mpr hadm'
      linarith [show milpObjective f₁ f₂ f₃ a p' V ≤ milpObjective f₁ f₂ f₃ a p V from hopt hmem']

private lemma isP1Admissible_snd_le_equityBoundVec [DecidableEq ι] {e l : ι → ℝ}
    {P Θ : Matrix ι ι ℝ} {α β γ κ : ℝ} (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0) {a : ι → Bool} {p V : ι → ℝ}
    (hadm : IsP1Admissible e l P Θ α β γ κ a p V) : V ≤ equityBoundVec e l P Θ := by
  have h1 := isP1Admissible_iff.mp hadm
  let zPos : ι → ℝ := fun i ↦ max (e i + (Pᵀ *ᵥ l) i - l i) 0
  have hsub : ((1 : Matrix ι ι ℝ) - Θᵀ) *ᵥ V ≤ zPos := fun i ↦ by
    change (((1 : Matrix ι ι ℝ) - Θᵀ) *ᵥ V) i ≤ zPos i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    by_cases hai : a i = true
    · have h33 := h1.2.2.2.2.1 i; simp only [hai, ↓reduceIte, assetsMap_apply] at h33
      have hPp := Matrix.mulVec_mono (show ∀ a b, 0 ≤ Pᵀ a b from fun a b ↦ hP b a) h1.1.2 i
      exact (show V i - (Θᵀ *ᵥ V) i ≤ e i + (Pᵀ *ᵥ l) i - l i by linarith).trans (le_max_left _ 0)
    · have haf : a i = false := Bool.eq_false_iff.mpr hai
      have h34 := h1.2.2.2.2.2 i; simp only [haf, Bool.false_eq_true, ↓reduceIte] at h34
      rw [le_antisymm h34 (h1.2.1 i), zero_sub]
      exact (neg_nonpos.mpr (Matrix.mulVec_nonneg (fun a b ↦ hΘ.nonneg b a) h1.2.1 i)).trans
        (le_max_right _ 0)
  have hρT : Matrix.perronRoot Θᵀ < 1 := by
    rw [Matrix.perronRoot_transpose]; exact hΘ.perronRoot_lt_one_of_ne_one hEig
  have hInv := Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one
    (show ∀ a b, 0 ≤ Θᵀ a b from fun a b ↦ hΘ.nonneg b a) hρT
  have hUnit := Matrix.isUnit_one_sub_of_perronRoot_lt_one hρT
  have hmul : ((1 : Matrix ι ι ℝ) - Θᵀ)⁻¹ * ((1 : Matrix ι ι ℝ) - Θᵀ) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
  intro i; have hprod := Matrix.mulVec_mono hInv hsub i
  rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec] at hprod; rwa [equityBoundVec_def]

/-- Any optimal triple `(a, p, V)` of Problem **P1** at `κ = equityBoundMax e l P Θ` with positive
objective weights satisfies `(p, V) = maximalClearingPair e l P Θ α β γ`. -/
theorem p1Opt_eq_maximalClearingPair [DecidableEq ι] {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ}
    {α β γ : ℝ} {f₁ f₂ f₃ : ι → ℝ} (hf₁ : ∀ i, 0 < f₁ i) (hf₂ : ∀ i, 0 < f₂ i)
    (hf₃ : ∀ i, 0 < f₃ i) (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j)
    (hΘ : Θ.IsRowSubstochastic) (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1)
    {a : ι → Bool} {p V : ι → ℝ}
    (hadm : IsP1Admissible e l P Θ α β γ (equityBoundMax e l P Θ) a p V)
    (hopt : IsMaxOn (fun apv ↦ milpObjective f₁ f₂ f₃ apv.1 apv.2.1 apv.2.2)
      {apv | IsP1Admissible e l P Θ α β γ (equityBoundMax e l P Θ) apv.1 apv.2.1 apv.2.2}
      (a, p, V)) :
    (p, V) = maximalClearingPair e l P Θ α β γ := by
  have ha_eq : a = fun i ↦ decide (p i = l i) :=
    p1Opt_binary_eq_decide hf₁ hf₂ he hP hΘ.nonneg hα hβ hγ (equityBoundMax_nonneg e l P Θ)
      hadm hopt
  have h1 := isP1Admissible_iff.mp hadm
  have hVK : V ≤ equityBoundVec e l P Θ :=
    isP1Admissible_snd_le_equityBoundVec hP hΘ hEig hadm
  have hll : ∀ i, p i ≤ e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i := fun i ↦ by
    by_cases hpi : p i = l i
    · have hai : a i = true := by simp [ha_eq, hpi]
      have h32 := h1.2.2.2.1 i
      simp only [hai, ↓reduceIte, assetsMap_apply] at h32; linarith [hpi]
    · have hai : a i = false := by simp [ha_eq, hpi]
      have h31 := h1.2.2.1 i
      simp only [hai, Bool.false_eq_true, ↓reduceIte, add_zero] at h31
      exact h31.trans (defaultAssetsMap_le_assetsMap he hP hΘ.nonneg hα.2 hβ.2 hγ.2
        h1.1.1 h1.2.1 i)
  have hprio : ∀ i, p i = l i ∨ p i = α * e i + β * (Pᵀ *ᵥ p) i + γ * (Θᵀ *ᵥ V) i := fun i ↦ by
    by_cases hpi : p i = l i
    · exact Or.inl hpi
    · right
      have hai : a i = false := by simp [ha_eq, hpi]
      have h31 := h1.2.2.1 i
      simp only [hai, Bool.false_eq_true, ↓reduceIte, add_zero, defaultAssetsMap_apply] at h31
      refine le_antisymm h31 ?_
      by_contra! hlt
      let q := min (α * e i + β * (Pᵀ *ᵥ p) i + γ * (Θᵀ *ᵥ V) i) (l i)
      have hpi_lt : p i < l i := lt_of_le_of_ne (h1.1.2 i) hpi
      have hlt_q : p i < q := lt_min hlt hpi_lt
      have hq_le : q ≤ l i := min_le_right _ _
      let p' := Function.update p i q
      have hpp' : p ≤ p' := fun k ↦ by
        by_cases hik : k = i
        · subst hik; simp [p', hlt_q.le]
        · simp [p', hik]
      have hadm' : IsP1Admissible e l P Θ α β γ (equityBoundMax e l P Θ) a p' V := by
        refine isP1Admissible_iff.mpr ⟨⟨fun k ↦ (h1.1.1 k).trans (hpp' k), fun k ↦ ?_⟩, h1.2.1,
          fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, h1.2.2.2.2.2⟩
        · by_cases hik : k = i
          · subst hik; simp [p', hq_le]
          · simpa [p', hik] using h1.1.2 k
        · have hy := defaultAssetsMap_mono e α hP hΘ.nonneg hβ.1 hγ.1 hpp' (le_rfl : V ≤ V) k
          by_cases hik : k = i
          · subst hik
            simp only [p', Function.update_self, hai, Bool.false_eq_true, ↓reduceIte, add_zero]
            have hle1 : q ≤ defaultAssetsMap e P Θ α β γ p V k := by
              rw [defaultAssetsMap_apply]; exact min_le_left _ _
            exact hle1.trans hy
          · simp only [p', Function.update_of_ne hik]; linarith [h1.2.2.1 k, hy]
        · exact (h1.2.2.2.1 k).trans (assetsMap_mono e hP hΘ.nonneg hpp' (le_rfl : V ≤ V) k)
        · exact (h1.2.2.2.2.1 k).trans (sub_le_sub_right
            (assetsMap_mono e hP hΘ.nonneg hpp' (le_rfl : V ≤ V) k) _)
      have hlt_obj := (milpObjective_update_lt f₁ f₂ f₃ i a p V).2.2.1 q (hf₂ i) hlt_q
      have hmem' : (a, p', V) ∈
          {apv | IsP1Admissible e l P Θ α β γ (equityBoundMax e l P Θ) apv.1 apv.2.1 apv.2.2} :=
        Set.mem_ofPred_eq.mpr hadm'
      linarith [show milpObjective f₁ f₂ f₃ a p' V ≤ milpObjective f₁ f₂ f₃ a p V from hopt hmem']
  have heq : ∀ i, V i = if p i = l i then e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i - p i else 0 :=
    fun i ↦ by
      by_cases hpi : p i = l i
      · have hai : a i = true := by simp [ha_eq, hpi]
        have h33 := h1.2.2.2.2.1 i; simp only [hai, ↓reduceIte, assetsMap_apply] at h33
        simp only [hpi, ↓reduceIte]
        refine le_antisymm (by linarith [h33]) ?_
        by_contra! hlt
        let w := e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i - l i
        have hw_le_K : w ≤ equityBoundVec e l P Θ i := by
          have hKi := congrFun (equityBoundVec_eq_add_mulVec e l P hΘ hEig) i
          have hPp := Matrix.mulVec_mono (show ∀ a b, 0 ≤ Pᵀ a b from fun a b ↦ hP b a) h1.1.2 i
          have hΘV := Matrix.mulVec_mono (show ∀ a b, 0 ≤ Θᵀ a b from fun a b ↦ hΘ.nonneg b a)
            hVK i
          rw [hKi, Pi.add_apply]; dsimp only [w]
          linarith [le_max_left (e i + (Pᵀ *ᵥ l) i - l i) 0]
        have hw_le_κ : w ≤ equityBoundMax e l P Θ :=
          hw_le_K.trans (equityBoundVec_le_equityBoundMax e l P Θ i)
        have hltw : V i < w := by dsimp only [w]; linarith
        let V' := Function.update V i w
        have hVV' : V ≤ V' := fun k ↦ by
          by_cases hik : k = i
          · subst hik; simp [V', hltw.le]
          · simp [V', hik]
        have hadm' : IsP1Admissible e l P Θ α β γ (equityBoundMax e l P Θ) a p V' := by
          refine isP1Admissible_iff.mpr ⟨h1.1, fun k ↦ (h1.2.1 k).trans (hVV' k),
            fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
          · linarith [h1.2.2.1 k,
              defaultAssetsMap_mono e α hP hΘ.nonneg hβ.1 hγ.1 (le_rfl : p ≤ p) hVV' k]
          · exact (h1.2.2.2.1 k).trans (assetsMap_mono e hP hΘ.nonneg (le_rfl : p ≤ p) hVV' k)
          · have hx := assetsMap_mono e hP hΘ.nonneg (le_rfl : p ≤ p) hVV' k
            by_cases hik : k = i
            · subst hik; simp only [V', Function.update_self, hai, ↓reduceIte]
              have hle_x : w ≤ assetsMap e P Θ p V k - l k := by rw [assetsMap_apply]
              exact hle_x.trans (sub_le_sub_right hx _)
            · simp only [V', Function.update_of_ne hik]
              exact (h1.2.2.2.2.1 k).trans (sub_le_sub_right hx _)
          · by_cases hik : k = i
            · subst hik; simpa [V', hai] using hw_le_κ
            · simpa [V', hik] using h1.2.2.2.2.2 k
        have hlt_obj := (milpObjective_update_lt f₁ f₂ f₃ i a p V).2.2.2.2.1 w (hf₃ i) hltw
        have hmem' : (a, p, V') ∈
            {apv | IsP1Admissible e l P Θ α β γ (equityBoundMax e l P Θ) apv.1 apv.2.1 apv.2.2} :=
          Set.mem_ofPred_eq.mpr hadm'
        linarith [show milpObjective f₁ f₂ f₃ a p V' ≤ milpObjective f₁ f₂ f₃ a p V from hopt hmem']
      · have hai : a i = false := by simp [ha_eq, hpi]
        have h34 := h1.2.2.2.2.2 i; simp only [hai, Bool.false_eq_true, ↓reduceIte] at h34
        simp only [hpi, ↓reduceIte]; exact le_antisymm h34 (h1.2.1 i)
  have hcp : IsClearingPair e l P Θ α β γ p V :=
    isClearingPair_iff.mpr ⟨h1.1, h1.2.1, hll, hprio, heq⟩
  have hgreat := isGreatest_clearingPairs he hl hP hΘ hEig hα hβ hγ
  have hle_cp : (p, V) ≤ maximalClearingPair e l P Θ α β γ := hgreat.2 hcp
  set pMax := (maximalClearingPair e l P Θ α β γ).1
  set VMax := (maximalClearingPair e l P Θ α β γ).2
  have hcpMax : IsClearingPair e l P Θ α β γ pMax VMax := (mem_clearingPairs_iff).mp hgreat.1
  let aMax : ι → Bool := fun i ↦ decide (pMax i = l i)
  have hmemMax : (aMax, pMax, VMax) ∈
      {apv | IsP1Admissible e l P Θ α β γ (equityBoundMax e l P Θ) apv.1 apv.2.1 apv.2.2} :=
    Set.mem_ofPred_eq.mpr (isP1Admissible_of_isClearingPair he hP hΘ hEig hα.1 hβ.1 hγ.1 hcpMax)
  have hobj_le : milpObjective f₁ f₂ f₃ aMax pMax VMax ≤ milpObjective f₁ f₂ f₃ a p V :=
    hopt hmemMax
  have ha_le : a ≤ aMax := fun i ↦ by
    by_cases hpi : p i = l i
    · have hpMaxi : pMax i = l i := le_antisymm ((isClearingPair_iff.mp hcpMax).1.2 i)
        (hpi ▸ hle_cp.1 i)
      simp [ha_eq, aMax, hpi, hpMaxi]
    · simp [ha_eq, hpi]
  by_contra hne
  have hlt_coord : ∃ i, p i < pMax i ∨ V i < VMax i := by
    by_contra hnot; push Not at hnot
    exact hne (Prod.ext (funext fun i ↦ le_antisymm (hle_cp.1 i) (hnot i).1)
      (funext fun i ↦ le_antisymm (hle_cp.2 i) (hnot i).2))
  have hlt_obj : milpObjective f₁ f₂ f₃ a p V < milpObjective f₁ f₂ f₃ aMax pMax VMax := by
    refine milpObjective_lt_of_le_of_exists_lt f₁ f₂ f₃ (fun i ↦ (hf₁ i).le) (fun i ↦ (hf₂ i).le)
      (fun i ↦ (hf₃ i).le) ha_le hle_cp.1 hle_cp.2 ?_
    obtain ⟨i, hi | hi⟩ := hlt_coord
    · exact ⟨i, Or.inr (Or.inl ⟨hi, hf₂ i⟩)⟩
    · exact ⟨i, Or.inr (Or.inr ⟨hi, hf₃ i⟩)⟩
  linarith

/-- Conversely, `((fun i ↦ decide ((maximalClearingPair e l P Θ α β γ).1 i = l i)),
maximalClearingPair e l P Θ α β γ)` belongs to the **P1** admissible set and maximizes
`milpObjective f₁ f₂ f₃` for any nonnegative objective weights `f₁, f₂, f₃`. -/
theorem maximalClearingPair_isMaxOn_p1Admissible [DecidableEq ι] {e l : ι → ℝ}
    {P Θ : Matrix ι ι ℝ} {α β γ : ℝ} {f₁ f₂ f₃ : ι → ℝ}
    (hf₁ : ∀ i, 0 ≤ f₁ i) (hf₂ : ∀ i, 0 ≤ f₂ i) (hf₃ : ∀ i, 0 ≤ f₃ i)
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j)
    (hΘ : Θ.IsRowSubstochastic) (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) :
    let S : Set ((ι → Bool) × (ι → ℝ) × (ι → ℝ)) :=
      {apv | IsP1Admissible e l P Θ α β γ (equityBoundMax e l P Θ) apv.1 apv.2.1 apv.2.2}
    let apvMax : (ι → Bool) × (ι → ℝ) × (ι → ℝ) :=
      ((fun i ↦ decide ((maximalClearingPair e l P Θ α β γ).1 i = l i)),
        maximalClearingPair e l P Θ α β γ)
    apvMax ∈ S ∧ IsMaxOn (fun apv ↦ milpObjective f₁ f₂ f₃ apv.1 apv.2.1 apv.2.2) S apvMax := by
  intro S apvMax
  have hcpMax : IsClearingPair e l P Θ α β γ
      (maximalClearingPair e l P Θ α β γ).1 (maximalClearingPair e l P Θ α β γ).2 :=
    (mem_clearingPairs_iff).mp (isGreatest_clearingPairs he hl hP hΘ hEig hα hβ hγ).1
  have hadmMax : apvMax ∈ S := Set.mem_ofPred_eq.mpr
    (isP1Admissible_of_isClearingPair he hP hΘ hEig hα.1 hβ.1 hγ.1 hcpMax)
  refine ⟨hadmMax, fun apv hapv ↦ ?_⟩
  have hmax_pos : ∀ ε : ℝ, 0 < ε →
      milpObjective (fun i ↦ f₁ i + ε) (fun i ↦ f₂ i + ε) (fun i ↦ f₃ i + ε)
          apv.1 apv.2.1 apv.2.2 ≤
        milpObjective (fun i ↦ f₁ i + ε) (fun i ↦ f₂ i + ε) (fun i ↦ f₃ i + ε)
          apvMax.1 apvMax.2.1 apvMax.2.2 := by
    intro ε hε
    obtain ⟨apvOpt, hapvOpt, hopt⟩ := exists_isMaxOn_p1Admissible
      (fun i ↦ f₁ i + ε) (fun i ↦ f₂ i + ε) (fun i ↦ f₃ i + ε)
      he hl hP hΘ hEig hα hβ hγ
    have hf₁ε : ∀ i, 0 < f₁ i + ε := fun i ↦ add_pos_of_nonneg_of_pos (hf₁ i) hε
    have hf₂ε : ∀ i, 0 < f₂ i + ε := fun i ↦ add_pos_of_nonneg_of_pos (hf₂ i) hε
    have hf₃ε : ∀ i, 0 < f₃ i + ε := fun i ↦ add_pos_of_nonneg_of_pos (hf₃ i) hε
    have hpv_eq : (apvOpt.2.1, apvOpt.2.2) = maximalClearingPair e l P Θ α β γ :=
      p1Opt_eq_maximalClearingPair hf₁ε hf₂ε hf₃ε he hl hP hΘ hEig hα hβ hγ
        (Set.mem_ofPred_eq.mp hapvOpt) hopt
    have ha_eq : apvOpt.1 = fun i ↦ decide (apvOpt.2.1 i = l i) :=
      p1Opt_binary_eq_decide hf₁ε hf₂ε he hP hΘ.nonneg hα hβ hγ (equityBoundMax_nonneg e l P Θ)
        (Set.mem_ofPred_eq.mp hapvOpt) hopt
    have hapvOpt_eq : apvOpt = apvMax := by
      refine Prod.ext ?_ (Prod.ext (congrArg Prod.fst hpv_eq) (congrArg Prod.snd hpv_eq))
      rw [ha_eq, congrArg Prod.fst hpv_eq]
    rw [← hapvOpt_eq]
    exact hopt hapv
  have hsplit : ∀ (ε : ℝ) (x : (ι → Bool) × (ι → ℝ) × (ι → ℝ)),
      milpObjective (fun i ↦ f₁ i + ε) (fun i ↦ f₂ i + ε) (fun i ↦ f₃ i + ε) x.1 x.2.1 x.2.2 =
        milpObjective f₁ f₂ f₃ x.1 x.2.1 x.2.2 +
          ε * milpObjective (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) x.1 x.2.1 x.2.2 := by
    intro ε x
    simp only [milpObjective_def, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  by_contra hle
  have hlt : milpObjective f₁ f₂ f₃ apvMax.1 apvMax.2.1 apvMax.2.2 <
      milpObjective f₁ f₂ f₃ apv.1 apv.2.1 apv.2.2 := lt_of_not_ge hle
  set lhs := milpObjective f₁ f₂ f₃ apv.1 apv.2.1 apv.2.2
  set rhs := milpObjective f₁ f₂ f₃ apvMax.1 apvMax.2.1 apvMax.2.2
  set c₁ := milpObjective (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) apv.1 apv.2.1 apv.2.2
  set c₂ := milpObjective (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) apvMax.1 apvMax.2.1 apvMax.2.2
  let δ := lhs - rhs
  have hδ : 0 < δ := sub_pos.mpr hlt
  let M : ℝ := |c₂ - c₁| + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  let ε := δ / (2 * M)
  have hε : 0 < ε := div_pos hδ (mul_pos two_pos hM)
  have hle_ε := hmax_pos ε hε
  rw [hsplit ε apv, hsplit ε apvMax] at hle_ε
  have hbound : ε * (c₂ - c₁) ≤ ε * M := by
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  have hεM : ε * M = δ / 2 := by
    dsimp only [ε]
    field_simp [hM.ne']
  linarith

end ProblemP1

end Papers.arxiv_2212_13188
