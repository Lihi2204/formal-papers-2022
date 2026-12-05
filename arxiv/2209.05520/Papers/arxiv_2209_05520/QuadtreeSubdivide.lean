module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05520.QuadtreePatchWalls
public import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Straight-Segment Grid Subdivision for Arora's Patching Lemma

Subdivides any cyclic tour of leaf cell centers `(cx, cy) ∈ {0, ..., 2L - 1}²` into an exact-length
Eulerian grid multigraph `subdivideTour` on `GVert`:

- `subdivideSeg`: traverses the straight line segment from leaf center `(x₁ + 1/2, y₁ + 1/2)` to
  `(x₂ + 1/2, y₂ + 1/2)` by merging vertical crossings (`i = 0..|x₂ - x₁| - 1`) and horizontal
  crossings (`j = 0..|y₂ - y₁| - 1`) via exact integer comparison
  `(2 * i + 1) * dy ≤ (2 * j + 1) * dx`.
- `subdivideSeg_spec`: exact Euclidean length `= dist P Q`, grid validity, and exact bridge count
  `|x₂ - x₁|` vertical bridges + `|y₂ - y₁|` horizontal bridges.
- `subdivideTour_spec`: builds an even-degree, connected, valid grid multigraph visiting every
  `GVert.leaf p.1 p.2` for `p ∈ pts`, with exact cost `= tourCostPoints` and total bridge count
  `≤ √2 * tourCostPoints`.
-/

public section

namespace Papers.arxiv_2209_05520

open Cslib.Algorithms.Lean.Euler

/-! ### Straight-Segment Interpolation Helpers -/

/-- Monotone grid cell step from `c₁` toward `c₂` after `k` crossings (`0 ≤ k ≤ |c₂ - c₁|`). -/
@[expose] def stepCoord (c₁ c₂ k : ℕ) : ℕ :=
  if c₁ ≤ c₂ then c₁ + k else c₁ - k

private theorem stepCoord_zero (c₁ c₂ : ℕ) : stepCoord c₁ c₂ 0 = c₁ := by
  simp [stepCoord]

private theorem stepCoord_dist (c₁ c₂ : ℕ) : stepCoord c₁ c₂ (Nat.dist c₁ c₂) = c₂ := by
  unfold stepCoord Nat.dist
  split_ifs <;> omega

private theorem stepCoord_lt {c₁ c₂ k M : ℕ} (h1 : c₁ < M) (h2 : c₂ < M)
    (hk : k ≤ Nat.dist c₁ c₂) : stepCoord c₁ c₂ k < M := by
  unfold stepCoord
  unfold Nat.dist at hk
  split_ifs <;> omega

/-- Signed coordinate step as a real number: `(c₂ : ℝ) - (c₁ : ℝ)`. -/
private theorem segPt_dist_formula (x₁ y₁ x₂ y₂ : ℕ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    let P := (GVert.leaf x₁ y₁).pos
    let Q := (GVert.leaf x₂ y₂).pos
    let interp (t : ℝ) := mkPlane ((1 - t) * ((x₁ : ℝ) + 1 / 2) + t * ((x₂ : ℝ) + 1 / 2))
      ((1 - t) * ((y₁ : ℝ) + 1 / 2) + t * ((y₂ : ℝ) + 1 / 2))
    dist (interp t₁) (interp t₂) = (t₂ - t₁) * dist P Q := by
  intro P Q interp
  rw [dist_eq_sqrt_plane, dist_eq_sqrt_plane]
  simp only [interp, P, Q, GVert.pos_leaf, mkPlane_zero, mkPlane_one]
  have hsq :
      (((1 - t₁) * ((x₁ : ℝ) + 1 / 2) + t₁ * ((x₂ : ℝ) + 1 / 2)) -
        ((1 - t₂) * ((x₁ : ℝ) + 1 / 2) + t₂ * ((x₂ : ℝ) + 1 / 2))) ^ 2 +
      (((1 - t₁) * ((y₁ : ℝ) + 1 / 2) + t₁ * ((y₂ : ℝ) + 1 / 2)) -
        ((1 - t₂) * ((y₁ : ℝ) + 1 / 2) + t₂ * ((y₂ : ℝ) + 1 / 2))) ^ 2 =
      (t₂ - t₁) ^ 2 *
        ((((x₁ : ℝ) + 1 / 2) - ((x₂ : ℝ) + 1 / 2)) ^ 2 +
          (((y₁ : ℝ) + 1 / 2) - ((y₂ : ℝ) + 1 / 2)) ^ 2) := by
    ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]

/-- Linear interpolation `y(t)` at vertical crossing `i` (`0 ≤ i < dx`). -/
@[expose] noncomputable def crossY (x₁ y₁ x₂ y₂ i : ℕ) : ℝ :=
  let dx : ℝ := (Nat.dist x₁ x₂ : ℝ)
  let t : ℝ := (2 * (i : ℝ) + 1) / (2 * dx)
  (1 - t) * ((y₁ : ℝ) + 1 / 2) + t * ((y₂ : ℝ) + 1 / 2)

/-- Linear interpolation `x(t)` at horizontal crossing `j` (`0 ≤ j < dy`). -/
@[expose] noncomputable def crossX (x₁ y₁ x₂ y₂ j : ℕ) : ℝ :=
  let dy : ℝ := (Nat.dist y₁ y₂ : ℝ)
  let t : ℝ := (2 * (j : ℝ) + 1) / (2 * dy)
  (1 - t) * ((x₁ : ℝ) + 1 / 2) + t * ((x₂ : ℝ) + 1 / 2)

private theorem crossY_bounds {x₁ y₁ x₂ y₂ i j : ℕ}
    (hi : i < Nat.dist x₁ x₂) (hj : j ≤ Nat.dist y₁ y₂)
    (hlo : j = 0 ∨ (2 * j - 1) * Nat.dist x₁ x₂ ≤ (2 * i + 1) * Nat.dist y₁ y₂)
    (hhi : (2 * i + 1) * Nat.dist y₁ y₂ ≤ (2 * j + 1) * Nat.dist x₁ x₂) :
    let cy := stepCoord y₁ y₂ j
    (cy : ℝ) ≤ crossY x₁ y₁ x₂ y₂ i ∧ crossY x₁ y₁ x₂ y₂ i ≤ (cy : ℝ) + 1 := by
  intro cy
  set dx := Nat.dist x₁ x₂
  set dy := Nat.dist y₁ y₂
  have hdx_pos : (0 : ℝ) < (dx : ℝ) := by exact_mod_cast (show 0 < dx by omega)
  have hhiR : (2 * (i : ℝ) + 1) * (dy : ℝ) ≤ (2 * (j : ℝ) + 1) * (dx : ℝ) := by
    exact_mod_cast hhi
  have hloR : (2 * (j : ℝ) - 1) * (dx : ℝ) ≤ (2 * (i : ℝ) + 1) * (dy : ℝ) := by
    by_cases hj0 : j = 0
    · subst hj0
      have hnn : (0 : ℝ) ≤ (2 * (i : ℝ) + 1) * (dy : ℝ) := by positivity
      simp only [Nat.cast_zero, mul_zero, zero_sub, neg_mul, one_mul]
      linarith
    · have h : (2 * j - 1) * dx ≤ (2 * i + 1) * dy := hlo.resolve_left hj0
      have hj1 : 1 ≤ 2 * j := by omega
      have hcast : (((2 * j - 1 : ℕ) : ℝ)) = 2 * (j : ℝ) - 1 := by
        rw [Nat.cast_sub hj1]; push_cast; ring
      have h' : (((2 * j - 1 : ℕ) : ℝ)) * (dx : ℝ) ≤ (2 * (i : ℝ) + 1) * (dy : ℝ) := by
        exact_mod_cast h
      rwa [hcast] at h'
  unfold crossY
  change (cy : ℝ) ≤ (1 - (2 * (i : ℝ) + 1) / (2 * (dx : ℝ))) * ((y₁ : ℝ) + 1 / 2) +
    (2 * (i : ℝ) + 1) / (2 * (dx : ℝ)) * ((y₂ : ℝ) + 1 / 2) ∧ _
  have hdy_eq : if y₁ ≤ y₂ then (y₂ : ℝ) - (y₁ : ℝ) = (dy : ℝ)
      else (y₁ : ℝ) - (y₂ : ℝ) = (dy : ℝ) := by
    split_ifs with h
    · have : dy = y₂ - y₁ := by unfold dy Nat.dist; omega
      rw [this, Nat.cast_sub h]
    · have : dy = y₁ - y₂ := by unfold dy Nat.dist; omega
      rw [this, Nat.cast_sub (by omega)]
  by_cases hy : y₁ ≤ y₂
  · simp only [hy, ↓reduceIte] at hdy_eq
    have hcy : (cy : ℝ) = (y₁ : ℝ) + (j : ℝ) := by
      simp [cy, stepCoord, hy]
    rw [hcy]
    have hval : (1 - (2 * (i : ℝ) + 1) / (2 * (dx : ℝ))) * ((y₁ : ℝ) + 1 / 2) +
        (2 * (i : ℝ) + 1) / (2 * (dx : ℝ)) * ((y₂ : ℝ) + 1 / 2) =
        (y₁ : ℝ) + 1 / 2 + ((2 * (i : ℝ) + 1) * (dy : ℝ)) / (2 * (dx : ℝ)) := by
      rw [← hdy_eq]; field_simp; ring
    rw [hval]
    constructor
    · rw [show (y₁ : ℝ) + (j : ℝ) ≤ (y₁ : ℝ) + 1 / 2 +
          (2 * (i : ℝ) + 1) * (dy : ℝ) / (2 * (dx : ℝ)) ↔
          (2 * (j : ℝ) - 1) * (dx : ℝ) ≤ (2 * (i : ℝ) + 1) * (dy : ℝ) by
        rw [← sub_nonneg, ← sub_nonneg (a := (2 * (i : ℝ) + 1) * (dy : ℝ))]
        have : (y₁ : ℝ) + 1 / 2 + (2 * (i : ℝ) + 1) * (dy : ℝ) / (2 * (dx : ℝ)) -
            ((y₁ : ℝ) + (j : ℝ)) =
            ((2 * (i : ℝ) + 1) * (dy : ℝ) - (2 * (j : ℝ) - 1) * (dx : ℝ)) / (2 * (dx : ℝ)) := by
          field_simp; ring
        rw [this, div_nonneg_iff]
        constructor
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact h1
          · linarith
        · intro h; exact Or.inl ⟨h, by linarith⟩]
      exact hloR
    · have h2 : (2 * (i : ℝ) + 1) * (dy : ℝ) / (2 * (dx : ℝ)) ≤ (j : ℝ) + 1 / 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith
  · simp only [hy, ↓reduceIte] at hdy_eq
    have hj_le : j ≤ y₁ := by unfold dy Nat.dist at hj; omega
    have hcy : (cy : ℝ) = (y₁ : ℝ) - (j : ℝ) := by
      simp [cy, stepCoord, hy, Nat.cast_sub hj_le]
    rw [hcy]
    have hval : (1 - (2 * (i : ℝ) + 1) / (2 * (dx : ℝ))) * ((y₁ : ℝ) + 1 / 2) +
        (2 * (i : ℝ) + 1) / (2 * (dx : ℝ)) * ((y₂ : ℝ) + 1 / 2) =
        (y₁ : ℝ) + 1 / 2 - ((2 * (i : ℝ) + 1) * (dy : ℝ)) / (2 * (dx : ℝ)) := by
      have : (y₂ : ℝ) - (y₁ : ℝ) = -(dy : ℝ) := by linarith
      have : (1 - (2 * (i : ℝ) + 1) / (2 * (dx : ℝ))) * ((y₁ : ℝ) + 1 / 2) +
          (2 * (i : ℝ) + 1) / (2 * (dx : ℝ)) * ((y₂ : ℝ) + 1 / 2) =
          (y₁ : ℝ) + 1 / 2 + (2 * (i : ℝ) + 1) / (2 * (dx : ℝ)) * ((y₂ : ℝ) - (y₁ : ℝ)) := by
        ring
      rw [this, ‹(y₂ : ℝ) - (y₁ : ℝ) = -(dy : ℝ)›]; field_simp; ring
    rw [hval]
    have h1 : (2 * (i : ℝ) + 1) * (dy : ℝ) / (2 * (dx : ℝ)) ≤ (j : ℝ) + 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h2 : (j : ℝ) - 1 / 2 ≤ (2 * (i : ℝ) + 1) * (dy : ℝ) / (2 * (dx : ℝ)) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    constructor <;> linarith

private theorem crossX_bounds {x₁ y₁ x₂ y₂ i j : ℕ}
    (hi : i ≤ Nat.dist x₁ x₂) (hj : j < Nat.dist y₁ y₂)
    (hlo : i = 0 ∨ (2 * i - 1) * Nat.dist y₁ y₂ ≤ (2 * j + 1) * Nat.dist x₁ x₂)
    (hhi : (2 * j + 1) * Nat.dist x₁ x₂ ≤ (2 * i + 1) * Nat.dist y₁ y₂) :
    let cx := stepCoord x₁ x₂ i
    (cx : ℝ) ≤ crossX x₁ y₁ x₂ y₂ j ∧ crossX x₁ y₁ x₂ y₂ j ≤ (cx : ℝ) + 1 := by
  simpa [crossX, crossY] using crossY_bounds (x₁ := y₁) (y₁ := x₁) (x₂ := y₂) (y₂ := x₂)
    (i := j) (j := i) hj hi hlo hhi

/-! ### Exact Straight-Segment Grid Walk (`subdivideSeg`) -/

/-- Auxiliary recursive generator for the straight-segment grid walk from cell step `(i, j)` to
`(dx, dy)`, where `rem = (dx - i) + (dy - j)` is the remaining number of grid crossings. -/
@[expose] noncomputable def subdivideSegAux (x₁ y₁ x₂ y₂ : ℕ) : ℕ → ℕ → ℕ → List GVert
  | 0, _, _ => [GVert.leaf x₂ y₂]
  | rem + 1, i, j =>
    let dx := Nat.dist x₁ x₂
    let dy := Nat.dist y₁ y₂
    let cx := stepCoord x₁ x₂ i
    let cy := stepCoord y₁ y₂ j
    if i < dx ∧ (j = dy ∨ (2 * i + 1) * dy ≤ (2 * j + 1) * dx) then
      let y := crossY x₁ y₁ x₂ y₂ i
      let vExit := if x₁ ≤ x₂ then GVert.port cx cy ⟨1, by omega⟩ y
        else GVert.port cx cy ⟨3, by omega⟩ y
      let vEnter := if x₁ ≤ x₂ then GVert.port (cx + 1) cy ⟨3, by omega⟩ y
        else GVert.port (cx - 1) cy ⟨1, by omega⟩ y
      vExit :: vEnter :: subdivideSegAux x₁ y₁ x₂ y₂ rem (i + 1) j
    else
      let x := crossX x₁ y₁ x₂ y₂ j
      let vExit := if y₁ ≤ y₂ then GVert.port cx cy ⟨2, by omega⟩ x
        else GVert.port cx cy ⟨0, by omega⟩ x
      let vEnter := if y₁ ≤ y₂ then GVert.port cx (cy + 1) ⟨0, by omega⟩ x
        else GVert.port cx (cy - 1) ⟨2, by omega⟩ x
      vExit :: vEnter :: subdivideSegAux x₁ y₁ x₂ y₂ rem i (j + 1)

/-- Straight-segment grid walk from `GVert.leaf x₁ y₁` to `GVert.leaf x₂ y₂`. -/
@[expose] noncomputable def subdivideSeg (x₁ y₁ x₂ y₂ : ℕ) : List GVert :=
  GVert.leaf x₁ y₁ :: subdivideSegAux x₁ y₁ x₂ y₂ (Nat.dist x₁ x₂ + Nat.dist y₁ y₂) 0 0

@[simp] theorem subdivideSegAux_zero (x₁ y₁ x₂ y₂ i j : ℕ) :
    subdivideSegAux x₁ y₁ x₂ y₂ 0 i j = [GVert.leaf x₂ y₂] := rfl

theorem subdivideSeg_eq (x₁ y₁ x₂ y₂ : ℕ) :
    subdivideSeg x₁ y₁ x₂ y₂ =
      GVert.leaf x₁ y₁ ::
        subdivideSegAux x₁ y₁ x₂ y₂ (Nat.dist x₁ x₂ + Nat.dist y₁ y₂) 0 0 := rfl

private theorem subdivideSegAux_ne_nil (x₁ y₁ x₂ y₂ rem i j : ℕ) :
    subdivideSegAux x₁ y₁ x₂ y₂ rem i j ≠ [] := by
  cases rem with
  | zero => simp [subdivideSegAux]
  | succ r =>
    rw [subdivideSegAux]
    by_cases h : i < Nat.dist x₁ x₂ ∧
        (j = Nat.dist y₁ y₂ ∨ (2 * i + 1) * Nat.dist y₁ y₂ ≤ (2 * j + 1) * Nat.dist x₁ x₂)
    · simp [h]
    · simp [h]

theorem subdivideSeg_head_last (x₁ y₁ x₂ y₂ : ℕ) :
    (subdivideSeg x₁ y₁ x₂ y₂).head? = some (GVert.leaf x₁ y₁) ∧
    (subdivideSeg x₁ y₁ x₂ y₂).getLast? = some (GVert.leaf x₂ y₂) := by
  have hlast : ∀ rem i j,
      (subdivideSegAux x₁ y₁ x₂ y₂ rem i j).getLast? = some (GVert.leaf x₂ y₂) := by
    intro rem
    induction rem with
    | zero => intro i j; simp [subdivideSegAux]
    | succ r ih =>
      intro i j
      rw [subdivideSegAux]
      by_cases h : i < Nat.dist x₁ x₂ ∧
          (j = Nat.dist y₁ y₂ ∨ (2 * i + 1) * Nat.dist y₁ y₂ ≤ (2 * j + 1) * Nat.dist x₁ x₂)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), List.getLast?_cons_cons,
          List.getLast?_cons_of_ne_nil (subdivideSegAux_ne_nil x₁ y₁ x₂ y₂ r (i + 1) j)]
        exact ih _ _
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h), List.getLast?_cons_cons,
          List.getLast?_cons_of_ne_nil (subdivideSegAux_ne_nil x₁ y₁ x₂ y₂ r i (j + 1))]
        exact ih _ _
  refine ⟨rfl, ?_⟩
  unfold subdivideSeg
  rw [List.getLast?_cons_of_ne_nil
    (subdivideSegAux_ne_nil x₁ y₁ x₂ y₂ (Nat.dist x₁ x₂ + Nat.dist y₁ y₂) 0 0)]
  exact hlast _ _ _

/-- Count of edges in `H` that are vertical or horizontal bridges (i.e., cross between distinct
leaf cells). -/
@[expose] noncomputable def bridgeCount (H : List (GVert × GVert)) : ℕ :=
  by classical exact (H.filter fun e => decide (e.1.cell ≠ e.2.cell)).length

theorem bridgeCount_eq (H : List (GVert × GVert)) :
    bridgeCount H = by classical exact (H.filter fun e => decide (e.1.cell ≠ e.2.cell)).length :=
  rfl

private theorem bridgeCount_cons {e : GVert × GVert} {es : List (GVert × GVert)} :
    bridgeCount (e :: es) = (if e.1.cell ≠ e.2.cell then 1 else 0) + bridgeCount es := by
  classical
  simp only [bridgeCount, List.filter_cons]
  split_ifs with h1 h2 h2 <;> simp_all; omega

private theorem bridgeCount_append (H₁ H₂ : List (GVert × GVert)) :
    bridgeCount (H₁ ++ H₂) = bridgeCount H₁ + bridgeCount H₂ := by
  classical
  simp [bridgeCount, List.filter_append]

private theorem bridgeCount_nil : bridgeCount [] = 0 := by
  classical simp [bridgeCount]

private theorem subdivideSegAux_spec {L x₁ y₁ x₂ y₂ : ℕ}
    (hx1 : x₁ < 2 * L) (hy1 : y₁ < 2 * L) (hx2 : x₂ < 2 * L) (hy2 : y₂ < 2 * L) :
    let dx := Nat.dist x₁ x₂
    let dy := Nat.dist y₁ y₂
    let P := (GVert.leaf x₁ y₁).pos
    let Q := (GVert.leaf x₂ y₂).pos
    let interp (t : ℝ) := mkPlane ((1 - t) * ((x₁ : ℝ) + 1 / 2) + t * ((x₂ : ℝ) + 1 / 2))
      ((1 - t) * ((y₁ : ℝ) + 1 / 2) + t * ((y₂ : ℝ) + 1 / 2))
    ∀ (rem i j : ℕ) (vPrev : GVert) (tPrev : ℝ),
      i ≤ dx → j ≤ dy → rem = (dx - i) + (dy - j) →
      vPrev.inGrid L → vPrev.cell = (stepCoord x₁ x₂ i, stepCoord y₁ y₂ j) →
      vPrev.pos = interp tPrev → 0 ≤ tPrev → tPrev ≤ 1 →
      (i < dx → tPrev ≤ (2 * (i : ℝ) + 1) / (2 * (dx : ℝ))) →
      (j < dy → tPrev ≤ (2 * (j : ℝ) + 1) / (2 * (dy : ℝ))) →
      (i = 0 ∨ j = dy ∨ (2 * i - 1) * dy ≤ (2 * j + 1) * dx) →
      (j = 0 ∨ i = dx ∨ (2 * j - 1) * dx ≤ (2 * i + 1) * dy) →
      (((vPrev :: subdivideSegAux x₁ y₁ x₂ y₂ rem i j).consecutivePairs).map gEdgeCost).sum =
        (1 - tPrev) * dist P Q ∧
      (∀ e ∈ (vPrev :: subdivideSegAux x₁ y₁ x₂ y₂ rem i j).consecutivePairs,
        IsValidGridEdge L e) ∧
      bridgeCount (vPrev :: subdivideSegAux x₁ y₁ x₂ y₂ rem i j).consecutivePairs = rem := by
  intro dx dy P Q interp rem
  induction rem with
  | zero =>
    intro i j vPrev tPrev hi hj hrem hv_in hv_cell hv_pos ht0 ht1 _ _ _ _
    have hi_eq : i = dx := by omega
    have hj_eq : j = dy := by omega
    subst hi_eq; subst hj_eq
    have hcell : vPrev.cell = (x₂, y₂) := by
      rw [hv_cell, stepCoord_dist, stepCoord_dist]
    have hQpos : (GVert.leaf x₂ y₂).pos = interp 1 := by
      simp [interp]
    have hcp : (vPrev :: subdivideSegAux x₁ y₁ x₂ y₂ 0 dx dy).consecutivePairs =
        [(vPrev, GVert.leaf x₂ y₂)] := rfl
    rw [hcp]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.mem_singleton]
    refine ⟨?_, ?_, ?_⟩
    · simp only [gEdgeCost_eq, hv_pos, hQpos]
      exact segPt_dist_formula x₁ y₁ x₂ y₂ ht1
    · rintro e rfl
      exact ⟨hv_in, ⟨hx2, hy2⟩, Or.inl (by simpa using hcell)⟩
    · rw [bridgeCount_cons, bridgeCount_nil]
      have : vPrev.cell = (GVert.leaf x₂ y₂).cell := by simpa using hcell
      simp [this]
  | succ r ih =>
    intro i j vPrev tPrev hi hj hrem hv_in hv_cell hv_pos ht0 ht1 hti htj hinvX hinvY
    set cx := stepCoord x₁ x₂ i
    set cy := stepCoord y₁ y₂ j
    have hcx_lt : cx < 2 * L := stepCoord_lt hx1 hx2 hi
    have hcy_lt : cy < 2 * L := stepCoord_lt hy1 hy2 hj
    by_cases hcond : i < dx ∧ (j = dy ∨ (2 * i + 1) * dy ≤ (2 * j + 1) * dx)
    · -- Vertical crossing at `i → i + 1`
      have hi_lt : i < dx := hcond.1
      have hrem' : r = (dx - (i + 1)) + (dy - j) := by omega
      have hdx_pos : (0 : ℝ) < (dx : ℝ) := by exact_mod_cast (show 0 < dx by omega)
      set t : ℝ := (2 * (i : ℝ) + 1) / (2 * (dx : ℝ))
      set y := crossY x₁ y₁ x₂ y₂ i
      have ht_ge : tPrev ≤ t := hti hi_lt
      have ht_0 : 0 ≤ t := by positivity
      have ht_1 : t ≤ 1 := by
        rw [div_le_one (by linarith)]
        have : (i : ℝ) + 1 ≤ (dx : ℝ) := by exact_mod_cast hi_lt
        linarith
      have hhi_ineq : (2 * i + 1) * dy ≤ (2 * j + 1) * dx := by
        rcases hcond.2 with rfl | h
        · have : 2 * i + 1 ≤ 2 * dx := by omega
          have : (2 * i + 1) * dy ≤ (2 * dx) * dy := Nat.mul_le_mul_right dy this
          nlinarith
        · exact h
      have hlo_ineq : j = 0 ∨ (2 * j - 1) * dx ≤ (2 * i + 1) * dy := by
        rcases hinvY with h | h | h
        · exact Or.inl h
        · omega
        · exact Or.inr h
      have hy_b : (cy : ℝ) ≤ y ∧ y ≤ (cy : ℝ) + 1 := crossY_bounds hi_lt hj hlo_ineq hhi_ineq
      -- Exact x-coordinate at `t`
      set u := if x₁ ≤ x₂ then cx + 1 else cx
      have hu1 : 1 ≤ u := by
        dsimp only [u, cx, stepCoord]; unfold dx Nat.dist at hi_lt; split_ifs <;> omega
      have hu2 : u < 2 * L := by
        dsimp only [u, cx, stepCoord]; unfold dx Nat.dist at hi_lt; split_ifs <;> omega
      have hx_t : (1 - t) * ((x₁ : ℝ) + 1 / 2) + t * ((x₂ : ℝ) + 1 / 2) = (u : ℝ) := by
        by_cases hx : x₁ ≤ x₂
        · have hdx_eq : (dx : ℝ) = (x₂ : ℝ) - (x₁ : ℝ) := by
            have : dx = x₂ - x₁ := by unfold dx Nat.dist; omega
            rw [this, Nat.cast_sub hx]
          have hne : (x₂ : ℝ) - (x₁ : ℝ) ≠ 0 := by linarith
          have hu_eq : (u : ℝ) = (x₁ : ℝ) + (i : ℝ) + 1 := by
            simp [u, cx, stepCoord, hx]
          rw [hu_eq]; dsimp only [t]; rw [hdx_eq]; field_simp; ring
        · have hdx_eq : (dx : ℝ) = (x₁ : ℝ) - (x₂ : ℝ) := by
            have : dx = x₁ - x₂ := by unfold dx Nat.dist; omega
            rw [this, Nat.cast_sub (by omega)]
          have hne : (x₁ : ℝ) - (x₂ : ℝ) ≠ 0 := by linarith
          have hi_le : i ≤ x₁ := by unfold dx Nat.dist at hi_lt; omega
          have hu_eq : (u : ℝ) = (x₁ : ℝ) - (i : ℝ) := by
            simp [u, cx, stepCoord, hx, Nat.cast_sub hi_le]
          rw [hu_eq]; dsimp only [t]; rw [hdx_eq]; field_simp; ring
      set vExit := if x₁ ≤ x₂ then GVert.port cx cy ⟨1, by omega⟩ y
        else GVert.port cx cy ⟨3, by omega⟩ y
      set vEnter := if x₁ ≤ x₂ then GVert.port (cx + 1) cy ⟨3, by omega⟩ y
        else GVert.port (cx - 1) cy ⟨1, by omega⟩ y
      have hvExit_pos : vExit.pos = interp t := by
        dsimp only [vExit, interp]; rw [hx_t]
        by_cases hx : x₁ ≤ x₂
        · simp [hx, u, y, crossY, t, dx]
        · simp [hx, u, y, crossY, t, dx]
      have hvEnter_pos : vEnter.pos = interp t := by
        dsimp only [vEnter, interp]; rw [hx_t]
        by_cases hx : x₁ ≤ x₂
        · simp [hx, u, y, crossY, t, dx]
        · have hcx_pos : 1 ≤ cx := by
            simp only [cx, stepCoord, hx, ↓reduceIte]; unfold dx Nat.dist at hi_lt; omega
          have hcast : ((cx - 1 : ℕ) : ℝ) + 1 = (cx : ℝ) := by rw [Nat.cast_sub hcx_pos]; simp
          simp [hx, u, hcast, y, crossY, t, dx]
      have hvExit_in : vExit.inGrid L := by
        dsimp only [vExit]; split_ifs <;> exact ⟨hcx_lt, hcy_lt, by simp [hy_b]⟩
      have hvEnter_cell : vEnter.cell = (stepCoord x₁ x₂ (i + 1), cy) := by
        dsimp only [vEnter, cx, stepCoord]; unfold dx Nat.dist at hi_lt; split_ifs <;>
          simp <;> omega
      have hvEnter_in : vEnter.inGrid L := by
        have hcx'_lt : stepCoord x₁ x₂ (i + 1) < 2 * L := stepCoord_lt hx1 hx2 hi_lt
        dsimp only [vEnter]; split_ifs with hx
        · have : cx + 1 = stepCoord x₁ x₂ (i + 1) := by simp [cx, stepCoord, hx]; omega
          exact ⟨this ▸ hcx'_lt, hcy_lt, by simp [hy_b]⟩
        · have : cx - 1 = stepCoord x₁ x₂ (i + 1) := by
            simp [cx, stepCoord, hx]; unfold dx Nat.dist at hi_lt; omega
          exact ⟨this ▸ hcx'_lt, hcy_lt, by simp [hy_b]⟩
      have hvb : IsVBridgeAt u cy y (vExit, vEnter) := by
        refine ⟨hu1, ?_⟩
        simp only [vExit, vEnter, u, mkVBridge_eq, Prod.swap]
        split_ifs with hx
        · left; simp
        · right; simp
      have hne_cell : vExit.cell ≠ vEnter.cell := by
        dsimp only [vExit, vEnter, cx, stepCoord]; unfold dx Nat.dist at hi_lt
        split_ifs <;> simp; omega
      have hti' : i + 1 < dx → t ≤ (2 * ((i + 1 : ℕ) : ℝ) + 1) / (2 * (dx : ℝ)) := by
        intro _; dsimp only [t]
        apply div_le_div_of_nonneg_right _ (by linarith); push_cast; linarith
      have htj' : j < dy → t ≤ (2 * (j : ℝ) + 1) / (2 * (dy : ℝ)) := by
        intro hj_lt
        have hdy_pos : (0 : ℝ) < (dy : ℝ) := by exact_mod_cast (show 0 < dy by omega)
        dsimp only [t]; rw [div_le_div_iff₀ (by linarith) (by linarith)]
        have : (2 * (i : ℝ) + 1) * (dy : ℝ) ≤ (2 * (j : ℝ) + 1) * (dx : ℝ) := by
          exact_mod_cast hhi_ineq
        linarith
      have hinvX' : i + 1 = 0 ∨ j = dy ∨ (2 * (i + 1) - 1) * dy ≤ (2 * j + 1) * dx := by
        right; rcases hcond.2 with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (by simpa [show 2 * (i + 1) - 1 = 2 * i + 1 by omega] using h)
      have hinvY' : j = 0 ∨ i + 1 = dx ∨ (2 * j - 1) * dx ≤ (2 * (i + 1) + 1) * dy := by
        rcases hlo_ineq with h | h
        · exact Or.inl h
        · right; right; nlinarith
      obtain ⟨hcost_tail, hval_tail, hbc_tail⟩ :=
        ih (i + 1) j vEnter t hi_lt hj hrem' hvEnter_in hvEnter_cell hvEnter_pos
          ht_0 ht_1 hti' htj' hinvX' hinvY'
      have hstep_eq : subdivideSegAux x₁ y₁ x₂ y₂ (r + 1) i j =
          vExit :: vEnter :: subdivideSegAux x₁ y₁ x₂ y₂ r (i + 1) j := by
        rw [subdivideSegAux, ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      rw [hstep_eq]
      have hcp : (vPrev :: vExit :: vEnter ::
            subdivideSegAux x₁ y₁ x₂ y₂ r (i + 1) j).consecutivePairs =
          (vPrev, vExit) :: (vExit, vEnter) ::
          (vEnter :: subdivideSegAux x₁ y₁ x₂ y₂ r (i + 1) j).consecutivePairs := rfl
      rw [hcp]
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, hcost_tail]
        have hc1 : gEdgeCost (vPrev, vExit) = (t - tPrev) * dist P Q := by
          simp only [gEdgeCost_eq, hv_pos, hvExit_pos]; exact segPt_dist_formula x₁ y₁ x₂ y₂ ht_ge
        have hc2 : gEdgeCost (vExit, vEnter) = 0 := by
          simp only [gEdgeCost_eq, hvExit_pos, hvEnter_pos, dist_self]
        rw [hc1, hc2]; ring
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | rfl | he'
        · refine ⟨hv_in, hvExit_in, Or.inl ?_⟩
          rw [hv_cell]; dsimp only [vExit]; split_ifs <;> rfl
        · exact ⟨hvExit_in, hvEnter_in, Or.inr (Or.inl ⟨u, cy, y, hvb⟩)⟩
        · exact hval_tail e he'
      · rw [bridgeCount_cons, bridgeCount_cons, hbc_tail]
        have heq_cell : vPrev.cell = vExit.cell := by
          rw [hv_cell]; dsimp only [vExit]; split_ifs <;> rfl
        simp [heq_cell, hne_cell]; omega
    · -- Horizontal crossing at `j → j + 1`
      have hj_lt : j < dy := by omega
      have hrem' : r = (dx - i) + (dy - (j + 1)) := by omega
      have hdy_pos : (0 : ℝ) < (dy : ℝ) := by exact_mod_cast (show 0 < dy by omega)
      set t : ℝ := (2 * (j : ℝ) + 1) / (2 * (dy : ℝ))
      set x := crossX x₁ y₁ x₂ y₂ j
      have ht_ge : tPrev ≤ t := htj hj_lt
      have ht_0 : 0 ≤ t := by positivity
      have ht_1 : t ≤ 1 := by
        rw [div_le_one (by linarith)]
        have : (j : ℝ) + 1 ≤ (dy : ℝ) := by exact_mod_cast hj_lt
        linarith
      have hhi_ineq : (2 * j + 1) * dx ≤ (2 * i + 1) * dy := by
        by_cases hi_lt : i < dx
        · have : ¬ (j = dy ∨ (2 * i + 1) * dy ≤ (2 * j + 1) * dx) := fun h => hcond ⟨hi_lt, h⟩
          omega
        · have hi_eq : i = dx := by omega
          subst hi_eq
          have : 2 * j + 1 ≤ 2 * dy := by omega
          have : (2 * j + 1) * dx ≤ (2 * dy) * dx := Nat.mul_le_mul_right dx this
          nlinarith
      have hlo_ineq : i = 0 ∨ (2 * i - 1) * dy ≤ (2 * j + 1) * dx := by
        rcases hinvX with h | h | h
        · exact Or.inl h
        · omega
        · exact Or.inr h
      have hx_b : (cx : ℝ) ≤ x ∧ x ≤ (cx : ℝ) + 1 := crossX_bounds hi hj_lt hlo_ineq hhi_ineq
      set v := if y₁ ≤ y₂ then cy + 1 else cy
      have hv1 : 1 ≤ v := by
        dsimp only [v, cy, stepCoord]; unfold dy Nat.dist at hj_lt; split_ifs <;> omega
      have hv2 : v < 2 * L := by
        dsimp only [v, cy, stepCoord]; unfold dy Nat.dist at hj_lt; split_ifs <;> omega
      have hy_t : (1 - t) * ((y₁ : ℝ) + 1 / 2) + t * ((y₂ : ℝ) + 1 / 2) = (v : ℝ) := by
        by_cases hy : y₁ ≤ y₂
        · have hdy_eq : (dy : ℝ) = (y₂ : ℝ) - (y₁ : ℝ) := by
            have : dy = y₂ - y₁ := by unfold dy Nat.dist; omega
            rw [this, Nat.cast_sub hy]
          have hne : (y₂ : ℝ) - (y₁ : ℝ) ≠ 0 := by linarith
          have hv_eq : (v : ℝ) = (y₁ : ℝ) + (j : ℝ) + 1 := by
            simp [v, cy, stepCoord, hy]
          rw [hv_eq]; dsimp only [t]; rw [hdy_eq]; field_simp; ring
        · have hdy_eq : (dy : ℝ) = (y₁ : ℝ) - (y₂ : ℝ) := by
            have : dy = y₁ - y₂ := by unfold dy Nat.dist; omega
            rw [this, Nat.cast_sub (by omega)]
          have hne : (y₁ : ℝ) - (y₂ : ℝ) ≠ 0 := by linarith
          have hj_le : j ≤ y₁ := by unfold dy Nat.dist at hj_lt; omega
          have hv_eq : (v : ℝ) = (y₁ : ℝ) - (j : ℝ) := by
            simp [v, cy, stepCoord, hy, Nat.cast_sub hj_le]
          rw [hv_eq]; dsimp only [t]; rw [hdy_eq]; field_simp; ring
      set vExit := if y₁ ≤ y₂ then GVert.port cx cy ⟨2, by omega⟩ x
        else GVert.port cx cy ⟨0, by omega⟩ x
      set vEnter := if y₁ ≤ y₂ then GVert.port cx (cy + 1) ⟨0, by omega⟩ x
        else GVert.port cx (cy - 1) ⟨2, by omega⟩ x
      have hvExit_pos : vExit.pos = interp t := by
        dsimp only [vExit, interp]; rw [hy_t]
        by_cases hy : y₁ ≤ y₂
        · simp [hy, v, x, crossX, t, dy]
        · simp [hy, v, x, crossX, t, dy]
      have hvEnter_pos : vEnter.pos = interp t := by
        dsimp only [vEnter, interp]; rw [hy_t]
        by_cases hy : y₁ ≤ y₂
        · simp [hy, v, x, crossX, t, dy]
        · have hcy_pos : 1 ≤ cy := by
            simp only [cy, stepCoord, hy, ↓reduceIte]; unfold dy Nat.dist at hj_lt; omega
          have hcast : ((cy - 1 : ℕ) : ℝ) + 1 = (cy : ℝ) := by rw [Nat.cast_sub hcy_pos]; simp
          simp [hy, v, hcast, x, crossX, t, dy]
      have hvExit_in : vExit.inGrid L := by
        dsimp only [vExit]; split_ifs <;> exact ⟨hcx_lt, hcy_lt, by simp [hx_b]⟩
      have hvEnter_cell : vEnter.cell = (cx, stepCoord y₁ y₂ (j + 1)) := by
        dsimp only [vEnter, cy, stepCoord]; unfold dy Nat.dist at hj_lt; split_ifs <;>
          simp <;> omega
      have hvEnter_in : vEnter.inGrid L := by
        have hcy'_lt : stepCoord y₁ y₂ (j + 1) < 2 * L := stepCoord_lt hy1 hy2 hj_lt
        dsimp only [vEnter]; split_ifs with hy
        · have : cy + 1 = stepCoord y₁ y₂ (j + 1) := by simp [cy, stepCoord, hy]; omega
          exact ⟨hcx_lt, this ▸ hcy'_lt, by simp [hx_b]⟩
        · have : cy - 1 = stepCoord y₁ y₂ (j + 1) := by
            simp [cy, stepCoord, hy]; unfold dy Nat.dist at hj_lt; omega
          exact ⟨hcx_lt, this ▸ hcy'_lt, by simp [hx_b]⟩
      have hhb : IsHBridgeAt cx v x (vExit, vEnter) := by
        refine ⟨hv1, ?_⟩
        simp only [vExit, vEnter, v, mkHBridge_eq, Prod.swap]
        split_ifs with hy
        · left; simp
        · right; simp
      have hne_cell : vExit.cell ≠ vEnter.cell := by
        dsimp only [vExit, vEnter, cy, stepCoord]; unfold dy Nat.dist at hj_lt
        split_ifs <;> simp; omega
      have hti' : i < dx → t ≤ (2 * (i : ℝ) + 1) / (2 * (dx : ℝ)) := by
        intro hi_lt
        have hdx_pos : (0 : ℝ) < (dx : ℝ) := by exact_mod_cast (show 0 < dx by omega)
        dsimp only [t]; rw [div_le_div_iff₀ (by linarith) (by linarith)]
        have : (2 * (j : ℝ) + 1) * (dx : ℝ) ≤ (2 * (i : ℝ) + 1) * (dy : ℝ) := by
          exact_mod_cast hhi_ineq
        linarith
      have htj' : j + 1 < dy → t ≤ (2 * ((j + 1 : ℕ) : ℝ) + 1) / (2 * (dy : ℝ)) := by
        intro _; dsimp only [t]
        apply div_le_div_of_nonneg_right _ (by linarith); push_cast; linarith
      have hinvX' : i = 0 ∨ j + 1 = dy ∨ (2 * i - 1) * dy ≤ (2 * (j + 1) + 1) * dx := by
        rcases hlo_ineq with h | h
        · exact Or.inl h
        · right; right; nlinarith
      have hinvY' : j + 1 = 0 ∨ i = dx ∨ (2 * (j + 1) - 1) * dx ≤ (2 * i + 1) * dy := by
        right; by_cases hi_lt : i < dx
        · exact Or.inr (by simpa [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] using hhi_ineq)
        · exact Or.inl (by omega)
      obtain ⟨hcost_tail, hval_tail, hbc_tail⟩ :=
        ih i (j + 1) vEnter t hi hj_lt hrem' hvEnter_in hvEnter_cell hvEnter_pos
          ht_0 ht_1 hti' htj' hinvX' hinvY'
      have hstep_eq : subdivideSegAux x₁ y₁ x₂ y₂ (r + 1) i j =
          vExit :: vEnter :: subdivideSegAux x₁ y₁ x₂ y₂ r i (j + 1) := by
        rw [subdivideSegAux, ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      rw [hstep_eq]
      have hcp : (vPrev :: vExit :: vEnter ::
            subdivideSegAux x₁ y₁ x₂ y₂ r i (j + 1)).consecutivePairs =
          (vPrev, vExit) :: (vExit, vEnter) ::
          (vEnter :: subdivideSegAux x₁ y₁ x₂ y₂ r i (j + 1)).consecutivePairs := rfl
      rw [hcp]
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, hcost_tail]
        have hc1 : gEdgeCost (vPrev, vExit) = (t - tPrev) * dist P Q := by
          simp only [gEdgeCost_eq, hv_pos, hvExit_pos]; exact segPt_dist_formula x₁ y₁ x₂ y₂ ht_ge
        have hc2 : gEdgeCost (vExit, vEnter) = 0 := by
          simp only [gEdgeCost_eq, hvExit_pos, hvEnter_pos, dist_self]
        rw [hc1, hc2]; ring
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | rfl | he'
        · refine ⟨hv_in, hvExit_in, Or.inl ?_⟩
          rw [hv_cell]; dsimp only [vExit]; split_ifs <;> rfl
        · exact ⟨hvExit_in, hvEnter_in, Or.inr (Or.inr ⟨cx, v, x, hhb⟩)⟩
        · exact hval_tail e he'
      · rw [bridgeCount_cons, bridgeCount_cons, hbc_tail]
        have heq_cell : vPrev.cell = vExit.cell := by
          rw [hv_cell]; dsimp only [vExit]; split_ifs <;> rfl
        simp [heq_cell, hne_cell]; omega

/-- Exact specification of `subdivideSeg`: exact length `dist P Q`, grid validity, and exact
bridge count `|x₂ - x₁| + |y₂ - y₁| ≤ √2 * dist P Q`. -/
theorem subdivideSeg_spec {L x₁ y₁ x₂ y₂ : ℕ}
    (hx1 : x₁ < 2 * L) (hy1 : y₁ < 2 * L) (hx2 : x₂ < 2 * L) (hy2 : y₂ < 2 * L) :
    ((subdivideSeg x₁ y₁ x₂ y₂).consecutivePairs.map gEdgeCost).sum =
      dist (GVert.leaf x₁ y₁).pos (GVert.leaf x₂ y₂).pos ∧
    (∀ e ∈ (subdivideSeg x₁ y₁ x₂ y₂).consecutivePairs, IsValidGridEdge L e) ∧
    (bridgeCount (subdivideSeg x₁ y₁ x₂ y₂).consecutivePairs : ℝ) ≤
      Real.sqrt 2 * dist (GVert.leaf x₁ y₁).pos (GVert.leaf x₂ y₂).pos := by
  have h0 := subdivideSegAux_spec hx1 hy1 hx2 hy2
    (Nat.dist x₁ x₂ + Nat.dist y₁ y₂) 0 0 (GVert.leaf x₁ y₁) 0
    (Nat.zero_le _) (Nat.zero_le _) (by omega)
    ⟨hx1, hy1⟩ (by simp [stepCoord_zero])
    (by simp) (le_refl 0) (by norm_num)
    (fun h => by positivity) (fun h => by positivity)
    (Or.inl rfl) (Or.inl rfl)
  obtain ⟨hcost, hval, hbc⟩ := h0
  refine ⟨by simpa [subdivideSeg] using hcost, by simpa [subdivideSeg] using hval, ?_⟩
  rw [show subdivideSeg x₁ y₁ x₂ y₂ =
    GVert.leaf x₁ y₁ :: subdivideSegAux x₁ y₁ x₂ y₂ (Nat.dist x₁ x₂ + Nat.dist y₁ y₂) 0 0 from rfl,
    hbc]
  have hdx : ((Nat.dist x₁ x₂ : ℝ)) ^ 2 = (((x₁ : ℝ) + 1 / 2) - ((x₂ : ℝ) + 1 / 2)) ^ 2 := by
    by_cases h : x₁ ≤ x₂
    · have : Nat.dist x₁ x₂ = x₂ - x₁ := by unfold Nat.dist; omega
      rw [this, Nat.cast_sub h]; ring
    · have : Nat.dist x₁ x₂ = x₁ - x₂ := by unfold Nat.dist; omega
      rw [this, Nat.cast_sub (by omega)]; ring
  have hdy : ((Nat.dist y₁ y₂ : ℝ)) ^ 2 = (((y₁ : ℝ) + 1 / 2) - ((y₂ : ℝ) + 1 / 2)) ^ 2 := by
    by_cases h : y₁ ≤ y₂
    · have : Nat.dist y₁ y₂ = y₂ - y₁ := by unfold Nat.dist; omega
      rw [this, Nat.cast_sub h]; ring
    · have : Nat.dist y₁ y₂ = y₁ - y₂ := by unfold Nat.dist; omega
      rw [this, Nat.cast_sub (by omega)]; ring
  rw [dist_eq_sqrt_plane]
  simp only [GVert.pos_leaf, mkPlane_zero, mkPlane_one, Nat.cast_add]
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq : ((Nat.dist x₁ x₂ : ℝ) + (Nat.dist y₁ y₂ : ℝ)) ^ 2 ≤
      2 * ((((x₁ : ℝ) + 1 / 2) - ((x₂ : ℝ) + 1 / 2)) ^ 2 +
        (((y₁ : ℝ) + 1 / 2) - ((y₂ : ℝ) + 1 / 2)) ^ 2) := by
    rw [← hdx, ← hdy]
    nlinarith [sq_nonneg ((Nat.dist x₁ x₂ : ℝ) - (Nat.dist y₁ y₂ : ℝ))]
  calc (Nat.dist x₁ x₂ : ℝ) + (Nat.dist y₁ y₂ : ℝ)
      = Real.sqrt (((Nat.dist x₁ x₂ : ℝ) + (Nat.dist y₁ y₂ : ℝ)) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt (2 * ((((x₁ : ℝ) + 1 / 2) - ((x₂ : ℝ) + 1 / 2)) ^ 2 +
          (((y₁ : ℝ) + 1 / 2) - ((y₂ : ℝ) + 1 / 2)) ^ 2)) :=
        Real.sqrt_le_sqrt hsq

/-! ### Full Cyclic Grid Tour Subdivision (`subdivideTour`) -/

/-- Cyclic consecutive pairs of a nonempty list `p₀ :: ps`: consecutive pairs plus `(last, p₀)`. -/
@[expose] def cyclePairs {α : Type*} : List α → List (α × α)
  | [] => []
  | p₀ :: ps => (p₀ :: ps).consecutivePairs ++ [((p₀ :: ps).getLast (List.cons_ne_nil p₀ ps), p₀)]

@[simp] theorem cyclePairs_nil {α : Type*} : cyclePairs ([] : List α) = [] := rfl

theorem cyclePairs_cons {α : Type*} (p₀ : α) (ps : List α) :
    cyclePairs (p₀ :: ps) =
      (p₀ :: ps).consecutivePairs ++ [((p₀ :: ps).getLast (List.cons_ne_nil p₀ ps), p₀)] := rfl

/-- Subdivided grid multigraph of a cyclic tour `pts` of leaf cells in `{0, ..., 2L - 1}²`. -/
@[expose] noncomputable def subdivideTour (pts : List (ℕ × ℕ)) : List (GVert × GVert) :=
  (cyclePairs pts).flatMap fun pq => (subdivideSeg pq.1.1 pq.1.2 pq.2.1 pq.2.2).consecutivePairs

private theorem mem_endpoints_of_mem_consecutivePairs {α : Type*} {l : List α} {p : α × α}
    (hp : p ∈ l.consecutivePairs) : p.1 ∈ l ∧ p.2 ∈ l := by
  induction l with
  | nil => simp [List.consecutivePairs] at hp
  | cons u us ih =>
    cases us with
    | nil => simp [List.consecutivePairs] at hp
    | cons v vs =>
      have hcp : (u :: v :: vs).consecutivePairs = (u, v) :: (v :: vs).consecutivePairs := rfl
      rw [hcp, List.mem_cons] at hp
      rcases hp with rfl | h'
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem u List.mem_cons_self⟩
      · obtain ⟨h1, h2⟩ := ih h'
        exact ⟨List.mem_cons_of_mem u h1, List.mem_cons_of_mem u h2⟩

private theorem cyclePairs_mem_endpoints {α : Type*} {l : List α} {p : α × α}
    (hp : p ∈ cyclePairs l) : p.1 ∈ l ∧ p.2 ∈ l := by
  cases l with
  | nil => simp [cyclePairs] at hp
  | cons a as =>
    simp only [cyclePairs, List.mem_append, List.mem_singleton] at hp
    rcases hp with hcon | rfl
    · exact mem_endpoints_of_mem_consecutivePairs hcon
    · exact ⟨List.getLast_mem (List.cons_ne_nil a as), List.mem_cons_self⟩

private theorem degree_cyclePairs_subdivideTour [DecidableEq GVert] (pts : List (ℕ × ℕ))
    (x : GVert) :
    Even (degree (subdivideTour pts) x) := by
  cases pts with
  | nil => simp [subdivideTour, cyclePairs, degree_nil]
  | cons p₀ ps =>
    have hflat : ∀ (qs : List ((ℕ × ℕ) × (ℕ × ℕ))),
        Even (degree (qs.flatMap fun pq =>
            (subdivideSeg pq.1.1 pq.1.2 pq.2.1 pq.2.2).consecutivePairs) x +
          (qs.map fun pq => (if x = GVert.leaf pq.1.1 pq.1.2 then 1 else 0) +
            (if x = GVert.leaf pq.2.1 pq.2.2 then 1 else 0)).sum) := by
      intro qs
      induction qs with
      | nil => simp [degree_nil]
      | cons pq qs ih =>
        simp only [List.flatMap_cons, degree_append, List.map_cons, List.sum_cons]
        obtain ⟨hh, hl⟩ := subdivideSeg_head_last pq.1.1 pq.1.2 pq.2.1 pq.2.2
        obtain ⟨k1, hk1⟩ := degree_consecutivePairs_parity hh hl x
        obtain ⟨k2, hk2⟩ := ih
        exact ⟨k1 + k2, by omega⟩
    have hcon : ∀ (l : List (ℕ × ℕ)) (a b : ℕ × ℕ),
        l.head? = some a → l.getLast? = some b →
        Even ((l.consecutivePairs.map fun pq =>
            (if x = GVert.leaf pq.1.1 pq.1.2 then 1 else 0) +
            (if x = GVert.leaf pq.2.1 pq.2.2 then 1 else 0)).sum +
          (if x = GVert.leaf a.1 a.2 then 1 else 0) +
          (if x = GVert.leaf b.1 b.2 then 1 else 0)) := by
      intro l
      induction l with
      | nil => intro a b h; simp at h
      | cons u us ih =>
        intro a b ha hb
        simp only [List.head?_cons, Option.some.injEq] at ha; subst ha
        cases us with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hb; subst hb
          have hcp : [u].consecutivePairs = [] := rfl
          rw [hcp, List.map_nil, List.sum_nil, zero_add]
          exact ⟨if x = GVert.leaf u.1 u.2 then 1 else 0, by omega⟩
        | cons v vs =>
          have hcp : (u :: v :: vs).consecutivePairs = (u, v) :: (v :: vs).consecutivePairs := rfl
          rw [hcp, List.map_cons, List.sum_cons]
          dsimp only
          have ih' := ih v b rfl (by simpa [List.getLast?_cons_cons] using hb)
          rw [Nat.even_iff] at ih' ⊢
          omega
    set last := (p₀ :: ps).getLast (List.cons_ne_nil p₀ ps)
    have hk1 := hflat (cyclePairs (p₀ :: ps))
    have hk2 := hcon (p₀ :: ps) p₀ last rfl (List.getLast?_eq_some_getLast _)
    simp only [cyclePairs, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton] at hk1
    rw [Nat.even_iff] at hk1 hk2 ⊢
    dsimp only [last] at hk2
    unfold subdivideTour; rw [cyclePairs]
    omega

/-- Full specification of `subdivideTour` for any nonempty cyclic tour `pts` of leaf cells in
`{0, ..., 2L - 1}²`: even degrees, grid validity, connectivity to `GVert.leaf p₀.1 p₀.2` (visiting
every `p ∈ pts`), exact cost equal to the Euclidean cyclic tour length, and total bridge count
`≤ √2` times the cyclic tour length. -/
theorem subdivideTour_spec {L : ℕ} {p₀ : ℕ × ℕ} {ps : List (ℕ × ℕ)}
    (hb : ∀ p ∈ p₀ :: ps, p.1 < 2 * L ∧ p.2 < 2 * L) [DecidableEq GVert] :
    let pts := p₀ :: ps
    let H := subdivideTour pts
    let root := GVert.leaf p₀.1 p₀.2
    (∀ x, Even (degree H x)) ∧
    (∀ e ∈ H, IsValidGridEdge L e) ∧
    (∀ p ∈ pts, Relation.EqvGen (fun a b => (a, b) ∈ H) (GVert.leaf p.1 p.2) root) ∧
    (∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 root) ∧
    (H.map gEdgeCost).sum =
      ((cyclePairs pts).map fun pq =>
        dist (GVert.leaf pq.1.1 pq.1.2).pos (GVert.leaf pq.2.1 pq.2.2).pos).sum ∧
    (bridgeCount H : ℝ) ≤
      Real.sqrt 2 * ((cyclePairs pts).map fun pq =>
        dist (GVert.leaf pq.1.1 pq.1.2).pos (GVert.leaf pq.2.1 pq.2.2).pos).sum := by
  intro pts H root
  have hseg_conn : ∀ pq ∈ cyclePairs pts,
      Relation.EqvGen (fun a b => (a, b) ∈ H)
        (GVert.leaf pq.1.1 pq.1.2) (GVert.leaf pq.2.1 pq.2.2) := by
    intro pq hpq
    obtain ⟨hh, hl⟩ := subdivideSeg_head_last pq.1.1 pq.1.2 pq.2.1 pq.2.2
    have h1 := eqvGen_consecutivePairs_mem hh (List.mem_of_getLast? hl)
    exact Relation.EqvGen.symm _ _ (eqvGen_mono (fun u v huv => Relation.EqvGen.rel u v (by
      exact List.mem_flatMap.mpr ⟨pq, hpq, huv⟩)) h1)
  have hpts_conn : ∀ p ∈ pts,
      Relation.EqvGen (fun a b => (a, b) ∈ H) (GVert.leaf p.1 p.2) root := by
    have hwalk : ∀ (l : List (ℕ × ℕ)) (a : ℕ × ℕ),
        l.head? = some a →
        (∀ pq ∈ l.consecutivePairs,
          Relation.EqvGen (fun u v => (u, v) ∈ H)
            (GVert.leaf pq.1.1 pq.1.2) (GVert.leaf pq.2.1 pq.2.2)) →
        ∀ p ∈ l, Relation.EqvGen (fun u v => (u, v) ∈ H)
          (GVert.leaf p.1 p.2) (GVert.leaf a.1 a.2) := by
      intro l
      induction l with
      | nil => intro a h; simp at h
      | cons u us ih =>
        intro a ha hst p hp
        simp only [List.head?_cons, Option.some.injEq] at ha; subst ha
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact Relation.EqvGen.refl _
        · cases us with
          | nil => simp at hp'
          | cons v vs =>
            have hcp : (u :: v :: vs).consecutivePairs = (u, v) :: (v :: vs).consecutivePairs := rfl
            have hsub := ih v rfl
              (fun pq hpq => hst pq (by rw [hcp]; exact List.mem_cons_of_mem _ hpq)) p hp'
            have huv := hst (u, v) (by rw [hcp]; exact List.mem_cons_self)
            exact Relation.EqvGen.trans _ (GVert.leaf v.1 v.2) _ hsub
              (Relation.EqvGen.symm _ _ huv)
    exact hwalk pts p₀ rfl (fun pq hpq =>
      hseg_conn pq (List.mem_append_left _ hpq))
  refine ⟨degree_cyclePairs_subdivideTour pts, ?_, hpts_conn, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨pq, hpq, he'⟩ := List.mem_flatMap.mp he
    obtain ⟨h1, h2⟩ := cyclePairs_mem_endpoints hpq
    exact (subdivideSeg_spec (hb pq.1 h1).1 (hb pq.1 h1).2 (hb pq.2 h2).1 (hb pq.2 h2).2).2.1 e he'
  · intro e he
    obtain ⟨pq, hpq, he'⟩ := List.mem_flatMap.mp he
    obtain ⟨hh, _⟩ := subdivideSeg_head_last pq.1.1 pq.1.2 pq.2.1 pq.2.2
    have hmem_v : e.1 ∈ subdivideSeg pq.1.1 pq.1.2 pq.2.1 pq.2.2 :=
      (mem_endpoints_of_mem_consecutivePairs he').1
    have hc1 := eqvGen_mono (H₂ := H) (fun u v huv => Relation.EqvGen.rel u v
      (List.mem_flatMap.mpr ⟨pq, hpq, huv⟩)) (eqvGen_consecutivePairs_mem hh hmem_v)
    exact Relation.EqvGen.trans _ (GVert.leaf pq.1.1 pq.1.2) _ hc1
      (hpts_conn pq.1 (cyclePairs_mem_endpoints hpq).1)
  · have hsum : ∀ (qs : List ((ℕ × ℕ) × (ℕ × ℕ))),
        (∀ pq ∈ qs, pq.1 ∈ pts ∧ pq.2 ∈ pts) →
        ((qs.flatMap fun pq =>
            (subdivideSeg pq.1.1 pq.1.2 pq.2.1 pq.2.2).consecutivePairs).map gEdgeCost).sum =
          (qs.map fun pq =>
            dist (GVert.leaf pq.1.1 pq.1.2).pos (GVert.leaf pq.2.1 pq.2.2).pos).sum := by
      intro qs hqs
      induction qs with
      | nil => simp
      | cons pq qs ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons]
        obtain ⟨h1, h2⟩ := hqs pq List.mem_cons_self
        rw [(subdivideSeg_spec (hb pq.1 h1).1 (hb pq.1 h1).2 (hb pq.2 h2).1 (hb pq.2 h2).2).1,
          ih fun q hq => hqs q (List.mem_cons_of_mem pq hq)]
    exact hsum (cyclePairs pts) (fun _ h => cyclePairs_mem_endpoints h)
  · have hbc : ∀ (qs : List ((ℕ × ℕ) × (ℕ × ℕ))),
        (∀ pq ∈ qs, pq.1 ∈ pts ∧ pq.2 ∈ pts) →
        (bridgeCount (qs.flatMap fun pq =>
            (subdivideSeg pq.1.1 pq.1.2 pq.2.1 pq.2.2).consecutivePairs) : ℝ) ≤
          Real.sqrt 2 * (qs.map fun pq =>
            dist (GVert.leaf pq.1.1 pq.1.2).pos (GVert.leaf pq.2.1 pq.2.2).pos).sum := by
      intro qs hqs
      induction qs with
      | nil => simp [bridgeCount_nil]
      | cons pq qs ih =>
        simp only [List.flatMap_cons, bridgeCount_append, Nat.cast_add, List.map_cons,
          List.sum_cons]
        obtain ⟨h1, h2⟩ := hqs pq List.mem_cons_self
        have hseg := (subdivideSeg_spec (hb pq.1 h1).1 (hb pq.1 h1).2
          (hb pq.2 h2).1 (hb pq.2 h2).2).2.2
        have htail := ih fun q hq => hqs q (List.mem_cons_of_mem pq hq)
        linarith
    exact hbc (cyclePairs pts) (fun _ h => cyclePairs_mem_endpoints h)

end Papers.arxiv_2209_05520
