module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Mitrofanov, "Total orders on compact
   metric spaces and covering dimension", arXiv:2206.06099, https://arxiv.org/abs/2206.06099v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Papers.arxiv_2206_06099.Defs
import PaperLib.Topology.Circle.Geodesic

/-! # Snake Numbers of a Segment and of a Circle

Formalization of the snake numbers of the unit interval `[0, 1]` with its standard linear order,
of the circle `Circle` with the glued segment order `circleGluedOrder` identifying `0 = 1` as the
minimum element, and of the lower bound `2 ≤ snakeNumber Circle T` for every total order `T` on
`Circle`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- `Papers.arxiv_2206_06099.snakeNumber_unitInterval_eq_one`: `snakeNumber [0, 1] T = 1`.
- `Papers.arxiv_2206_06099.circlePoint`: angular parametrization `t ↦ Circle.exp (2 * π * t)`.
- `Papers.arxiv_2206_06099.circleGluedOrder`: glued order on `Circle` with `1` minimal.
- `Papers.arxiv_2206_06099.snakeNumberPair_circleGluedOrder_circlePoint_lt`,
  `Papers.arxiv_2206_06099.snakeNumberPair_circleGluedOrder_circlePoint_gt`,
  `Papers.arxiv_2206_06099.snakeNumberPair_circleGluedOrder_counterexample`: pairwise snake
  numbers on `(0, 1)` depend on whether `x < y` (`1`) or `y < x` (`0`).
- `Papers.arxiv_2206_06099.snakeNumberPair_circleGluedOrder_one_circlePoint` and
  `Papers.arxiv_2206_06099.snakeNumberPair_circleGluedOrder_circlePoint_one`: pairwise snake
  numbers involving the glued basepoint `1`.
- `Papers.arxiv_2206_06099.snakeNumber_circleGluedOrder_eq_two`: global snake number `2` for
  `circleGluedOrder`.
- `Papers.arxiv_2206_06099.two_le_snakeNumber_circle`: `2 ≤ snakeNumber Circle T` for any
  total order `T` on `Circle`.
-/

public section

namespace Papers.arxiv_2206_06099

/-! ### Snake number of the unit interval -/

/-- The unit interval `[0, 1]` equipped with its natural linear order has snake number `1`. -/
theorem snakeNumber_unitInterval_eq_one :
    snakeNumber (Set.Icc (0 : ℝ) 1) inferInstance = 1 := by
  refine le_antisymm ?_ ?_
  · exact (snakeNumber_subtype_le _ fun _ _ => Iff.rfl).trans_eq snakeNumber_real_eq_one
  · have : Nontrivial (Set.Icc (0 : ℝ) 1) :=
      ⟨⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩, fun h => by simp at h⟩⟩
    exact one_le_snakeNumber_of_nontrivial _

/-! ### Parametrization and glued order on the circle -/

/-- The unit-speed angular parametrization of `Circle` sending `[0, 1)` bijectively onto
`Circle`, with `0` and `1` glued to `1`. -/
noncomputable def circlePoint (t : ℝ) : Circle :=
  Circle.exp (2 * Real.pi * t)

/-- Definitional unfolding of `circlePoint`. -/
theorem circlePoint_def (t : ℝ) : circlePoint t = Circle.exp (2 * Real.pi * t) := by
  rfl

/-- At `0`, `circlePoint` evaluates to `1`. -/
@[simp]
theorem circlePoint_zero : circlePoint 0 = 1 := by
  rw [circlePoint_def, mul_zero, Circle.exp_zero]

/-- At `1`, `circlePoint` evaluates to `1`. -/
@[simp]
theorem circlePoint_one : circlePoint 1 = 1 := by
  rw [circlePoint_def, mul_one, Circle.exp_two_pi]

/-- `circlePoint` is injective on `[0, 1)`. -/
theorem circlePoint_injOn : Set.InjOn circlePoint (Set.Ico 0 1) := by
  intro x hx y hy hxy
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hx' : 2 * Real.pi * x ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨mul_nonneg h2pi.le hx.1, by nlinarith [hx.2]⟩
  have hy' : 2 * Real.pi * y ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨mul_nonneg h2pi.le hy.1, by nlinarith [hy.2]⟩
  have hinj := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp) hx' hy'
    (by simpa only [circlePoint_def] using hxy)
  exact mul_left_cancel₀ h2pi.ne' hinj

/-- The glued linear order on `Circle` obtained by pulling back the standard real order along the
counterclockwise angle `Circle.angleDiff 1 z ∈ [0, 2π)`. -/
@[instance_reducible]
noncomputable def circleGluedOrder : LinearOrder Circle :=
  LinearOrder.lift' (fun z : Circle => Circle.angleDiff 1 z) fun x y h => by
    have h' : Circle.angleDiff 1 x = Circle.angleDiff 1 y := h
    rw [← Circle.exp_angleDiff_mul (x := 1) (y := x),
      ← Circle.exp_angleDiff_mul (x := 1) (y := y), h']

/-- Strict inequality in `circleGluedOrder` holds iff the counterclockwise angle from `1` is
strictly smaller. -/
@[simp]
theorem circleGluedOrder_lt_iff {x y : Circle} :
    circleGluedOrder.lt x y ↔ Circle.angleDiff 1 x < Circle.angleDiff 1 y := by
  rfl

/-- In `circleGluedOrder`, the glued basepoint `1` is strictly less than every other point of
`Circle`. -/
theorem one_lt_of_ne_one {x : Circle} (hx : x ≠ 1) : circleGluedOrder.lt 1 x := by
  rw [circleGluedOrder_lt_iff]
  have h1 : Circle.angleDiff 1 (1 : Circle) = 0 := by simp [Circle.angleDiff]
  rw [h1]
  exact Circle.angleDiff_pos hx.symm

/-- For `t ∈ [0, 1)`, the counterclockwise angle from `1` to `circlePoint t` equals
`2 * π * t`. -/
theorem angleDiff_one_circlePoint {t : ℝ} (ht : t ∈ Set.Ico 0 1) :
    Circle.angleDiff 1 (circlePoint t) = 2 * Real.pi * t := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have ht' : 2 * Real.pi * t ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨mul_nonneg h2pi.le ht.1, by nlinarith [ht.2]⟩
  have harg : Circle.angleDiff 1 (circlePoint t) ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨Circle.angleDiff_nonneg _ _, Circle.angleDiff_lt_two_pi _ _⟩
  have hexp : Circle.exp (Circle.angleDiff 1 (circlePoint t)) =
      Circle.exp (2 * Real.pi * t) := by
    calc
      Circle.exp (Circle.angleDiff 1 (circlePoint t)) =
          Circle.exp (Circle.angleDiff 1 (circlePoint t)) * 1 := (mul_one _).symm
      _ = circlePoint t := Circle.exp_angleDiff_mul
      _ = Circle.exp (2 * Real.pi * t) := circlePoint_def t
  exact Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp) harg ht' hexp

private lemma exists_circlePoint_Ioo_of_ne_one {z : Circle} (hz : z ≠ 1) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, circlePoint t = z := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨Circle.angleDiff 1 z / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
  · exact div_pos (Circle.angleDiff_pos hz.symm) h2pi
  · exact (div_lt_one h2pi).mpr (Circle.angleDiff_lt_two_pi 1 z)
  · rw [circlePoint_def, mul_div_cancel₀ _ h2pi.ne']
    calc
      Circle.exp (Circle.angleDiff 1 z) =
          Circle.exp (Circle.angleDiff 1 z) * 1 := (mul_one _).symm
      _ = z := Circle.exp_angleDiff_mul

private lemma angleDiff_one_eq_of_exp_mem_Ico {z : Circle} {θ : ℝ}
    (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) (hexp : Circle.exp θ = z) :
    Circle.angleDiff 1 z = θ := by
  have harg : Circle.angleDiff 1 z ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨Circle.angleDiff_nonneg _ _, Circle.angleDiff_lt_two_pi _ _⟩
  have hmul : Circle.exp (Circle.angleDiff 1 z) = Circle.exp θ := by
    calc
      Circle.exp (Circle.angleDiff 1 z) =
          Circle.exp (Circle.angleDiff 1 z) * 1 := (mul_one _).symm
      _ = z := Circle.exp_angleDiff_mul
      _ = Circle.exp θ := hexp.symm
  exact Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp) harg hθ hmul

private lemma abs_angleDiff_sub_lt_of_mem_ball {t δ : ℝ} (hδlo : δ ≤ 2 * Real.pi * t)
    (hδhi : δ ≤ 2 * Real.pi * (1 - t)) {z : Circle}
    (hz : z ∈ Metric.ball (circlePoint t) (2 / Real.pi * δ)) :
    |Circle.angleDiff 1 z - 2 * Real.pi * t| < δ := by
  set θ : ℝ := Complex.arg ((z * (circlePoint t)⁻¹ : Circle) : ℂ)
  have hdist : dist (circlePoint t) z < 2 / Real.pi * δ := by
    rw [dist_comm]
    exact Metric.mem_ball.mp hz
  have hθ_abs : |θ| < δ := by
    calc
      |θ| = Circle.geodesicDist (circlePoint t) z :=
        (Circle.geodesicDist_eq_abs_arg_div (circlePoint t) z).symm
      _ ≤ Real.pi / 2 * dist (circlePoint t) z :=
        Circle.geodesicDist_le_pi_div_two_mul_dist (circlePoint t) z
      _ < Real.pi / 2 * (2 / Real.pi * δ) := by
        exact mul_lt_mul_of_pos_left hdist (div_pos Real.pi_pos two_pos)
      _ = δ := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp
  obtain ⟨hθ_neg, hθ_pos⟩ := abs_lt.mp hθ_abs
  have hsum_mem : 2 * Real.pi * t + θ ∈ Set.Ico 0 (2 * Real.pi) := by
    refine ⟨by linarith, by linarith⟩
  have hexp : Circle.exp (2 * Real.pi * t + θ) = z := by
    rw [Circle.exp_add, ← circlePoint_def, Circle.exp_arg, mul_comm, inv_mul_cancel_right]
  rw [angleDiff_one_eq_of_exp_mem_Ico hsum_mem hexp]
  simpa [add_sub_cancel_left] using hθ_abs

private lemma angleDiff_one_lt_or_gt_of_mem_ball_one {δ : ℝ} (hδπ : δ ≤ Real.pi) {z : Circle}
    (hz : z ∈ Metric.ball (1 : Circle) (2 / Real.pi * δ)) :
    Circle.angleDiff 1 z < δ ∨ 2 * Real.pi - δ < Circle.angleDiff 1 z := by
  set θ : ℝ := Complex.arg (z : ℂ)
  have hdist : dist (1 : Circle) z < 2 / Real.pi * δ := by
    rw [dist_comm]
    exact Metric.mem_ball.mp hz
  have hθ_abs : |θ| < δ := by
    calc
      |θ| = Circle.geodesicDist 1 z := (Circle.geodesicDist_one_left z).symm
      _ ≤ Real.pi / 2 * dist (1 : Circle) z := Circle.geodesicDist_le_pi_div_two_mul_dist 1 z
      _ < Real.pi / 2 * (2 / Real.pi * δ) :=
        mul_lt_mul_of_pos_left hdist (div_pos Real.pi_pos two_pos)
      _ = δ := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp
  obtain ⟨hθ_neg, hθ_pos⟩ := abs_lt.mp hθ_abs
  rcases le_or_gt 0 θ with h0 | h0
  · refine Or.inl ?_
    have hmem : θ ∈ Set.Ico 0 (2 * Real.pi) := ⟨h0, by linarith⟩
    rw [angleDiff_one_eq_of_exp_mem_Ico hmem (Circle.exp_arg z)]
    exact hθ_pos
  · refine Or.inr ?_
    have hmem : 2 * Real.pi + θ ∈ Set.Ico 0 (2 * Real.pi) := ⟨by linarith, by linarith⟩
    have hexp : Circle.exp (2 * Real.pi + θ) = z := by
      rw [Circle.exp_add, Circle.exp_two_pi, one_mul, Circle.exp_arg]
    rw [angleDiff_one_eq_of_exp_mem_Ico hmem hexp]
    linarith

private lemma exists_circlePoint_mem_ball_one_and_gt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Circle, u ∈ Metric.ball (1 : Circle) ε ∧ circleGluedOrder.lt (circlePoint t) u := by
  set η : ℝ := min ((1 - t) / 2) (min (1 / 4) (ε / (4 * Real.pi)))
  have hη_pos : 0 < η := by
    refine lt_min (by linarith) (lt_min (by norm_num) ?_)
    exact div_pos hε (by positivity)
  have hη_sub : η ≤ (1 - t) / 2 := min_le_left _ _
  have hη_quarter : η ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_eps : η ≤ ε / (4 * Real.pi) := (min_le_right _ _).trans (min_le_right _ _)
  have ht_mem : t ∈ Set.Ico 0 1 := ⟨ht0, ht1⟩
  have hu_mem : 1 - η ∈ Set.Ico 0 1 := ⟨by linarith, by linarith⟩
  refine ⟨circlePoint (1 - η), ?_, ?_⟩
  · have hexp_neg : circlePoint (1 - η) = Circle.exp (-(2 * Real.pi * η)) := by
      rw [circlePoint_def, show 2 * Real.pi * (1 - η) = 2 * Real.pi + -(2 * Real.pi * η) by ring,
        Circle.exp_add, Circle.exp_two_pi, one_mul]
    have harg : Complex.arg (circlePoint (1 - η) : ℂ) = -(2 * Real.pi * η) := by
      rw [hexp_neg]
      exact Circle.arg_exp (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hdist : dist (circlePoint (1 - η)) 1 < ε := by
      calc
        dist (circlePoint (1 - η)) 1 ≤ Circle.geodesicDist (circlePoint (1 - η)) 1 :=
          Circle.dist_le_geodesicDist _ _
        _ = |Complex.arg (circlePoint (1 - η) : ℂ)| := Circle.geodesicDist_one_right _
        _ = 2 * Real.pi * η := by
          rw [harg, abs_neg, abs_of_pos (by positivity)]
        _ ≤ 2 * Real.pi * (ε / (4 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hη_eps (by positivity)
        _ = ε / 2 := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp
          norm_num
        _ < ε := half_lt_self hε
    exact Metric.mem_ball.mpr hdist
  · rw [circleGluedOrder_lt_iff, angleDiff_one_circlePoint ht_mem,
      angleDiff_one_circlePoint hu_mem]
    nlinarith [Real.pi_pos]

/-! ### Pairwise and global snake numbers for `circleGluedOrder` -/

/-- For `0 < x < y < 1`, the pairwise snake number of `(circlePoint x, circlePoint y)` under
`circleGluedOrder` is `1`. -/
theorem snakeNumberPair_circleGluedOrder_circlePoint_lt {x y : ℝ} (hx : 0 < x) (hy : y < 1)
    (hxy : x < y) :
    snakeNumberPair circleGluedOrder (circlePoint x) (circlePoint y) = 1 := by
  refine le_antisymm ?_ ?_
  · set δ : ℝ := min (min (2 * Real.pi * x) (2 * Real.pi * (1 - y))) (Real.pi * (y - x))
    have hδ_pos : 0 < δ := by
      refine lt_min (lt_min ?_ ?_) ?_ <;> nlinarith [Real.pi_pos]
    have hε_pos : 0 < 2 / Real.pi * δ := mul_pos (div_pos two_pos Real.pi_pos) hδ_pos
    refine snakeNumberPair_le_one_of_exists_ball_lt ⟨2 / Real.pi * δ, hε_pos, fun a ha b hb => ?_⟩
    have ha' := abs_angleDiff_sub_lt_of_mem_ball
      (min_le_of_left_le (min_le_left _ _))
      (min_le_of_left_le ((min_le_right _ _).trans (by nlinarith [Real.pi_pos]))) ha
    have hb' := abs_angleDiff_sub_lt_of_mem_ball
      (min_le_of_left_le ((min_le_left _ _).trans (by nlinarith [Real.pi_pos])))
      (min_le_of_left_le (min_le_right _ _)) hb
    have hδ_mid : δ ≤ Real.pi * (y - x) := min_le_right _ _
    rw [circleGluedOrder_lt_iff]
    linarith [(abs_lt.mp ha').2, (abs_lt.mp hb').1]
  · refine one_le_snakeNumberPair_of_lt ?_
    rw [circleGluedOrder_lt_iff,
      angleDiff_one_circlePoint ⟨hx.le, hxy.trans hy⟩,
      angleDiff_one_circlePoint ⟨(hx.trans hxy).le, hy⟩]
    nlinarith [Real.pi_pos]

/-- For `0 < y < x < 1`, the pairwise snake number of `(circlePoint x, circlePoint y)` under
`circleGluedOrder` is `0`. -/
theorem snakeNumberPair_circleGluedOrder_circlePoint_gt {x y : ℝ} (hx : x < 1) (hy : 0 < y)
    (hyx : y < x) :
    snakeNumberPair circleGluedOrder (circlePoint x) (circlePoint y) = 0 := by
  set δ : ℝ := min (min (2 * Real.pi * y) (2 * Real.pi * (1 - x))) (Real.pi * (x - y))
  have hδ_pos : 0 < δ := by
    refine lt_min (lt_min ?_ ?_) ?_ <;> nlinarith [Real.pi_pos]
  have hε_pos : 0 < 2 / Real.pi * δ := mul_pos (div_pos two_pos Real.pi_pos) hδ_pos
  refine snakeNumberPair_eq_zero_of_exists_ball_gt ⟨2 / Real.pi * δ, hε_pos, fun a ha b hb => ?_⟩
  have ha' := abs_angleDiff_sub_lt_of_mem_ball
    (min_le_of_left_le ((min_le_left _ _).trans (by nlinarith [Real.pi_pos])))
    (min_le_of_left_le (min_le_right _ _)) ha
  have hb' := abs_angleDiff_sub_lt_of_mem_ball
    (min_le_of_left_le (min_le_left _ _))
    (min_le_of_left_le ((min_le_right _ _).trans (by nlinarith [Real.pi_pos]))) hb
  have hδ_mid : δ ≤ Real.pi * (x - y) := min_le_right _ _
  rw [circleGluedOrder_lt_iff]
  linarith [(abs_lt.mp ha').1, (abs_lt.mp hb').2]

/-- Explicit witness that reversing the order of two interior points `(2 / 3, 1 / 3)` makes the
pairwise snake number under `circleGluedOrder` equal `0`. -/
theorem snakeNumberPair_circleGluedOrder_counterexample :
    snakeNumberPair circleGluedOrder (circlePoint (2 / 3)) (circlePoint (1 / 3)) = 0 :=
  snakeNumberPair_circleGluedOrder_circlePoint_gt (by norm_num) (by norm_num) (by norm_num)

/-- For `0 < t < 1`, the pairwise snake number of `(1, circlePoint t)` under `circleGluedOrder`
equals `2`. -/
theorem snakeNumberPair_circleGluedOrder_one_circlePoint {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    snakeNumberPair circleGluedOrder (1 : Circle) (circlePoint t) = 2 := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, snakeNumberPair_eq_natCast_iff]
  refine ⟨fun ε hε => ?_, ?_⟩
  · rw [containsSnake_two_iff]
    obtain ⟨a₂, ha₂_ball, ha₂_lt⟩ := exists_circlePoint_mem_ball_one_and_gt ht0.le ht1 hε
    have hne : circlePoint t ≠ 1 := by
      intro heq
      have h0 := circlePoint_injOn ⟨ht0.le, ht1⟩ (by simp) (heq.trans circlePoint_zero.symm)
      linarith
    exact ⟨1, Metric.mem_ball_self hε, circlePoint t, Metric.mem_ball_self hε, a₂, ha₂_ball,
      one_lt_of_ne_one hne, ha₂_lt⟩
  · set δ : ℝ := min (Real.pi * t) (Real.pi * (1 - t))
    have hδ_pos : 0 < δ :=
      lt_min (mul_pos Real.pi_pos ht0) (mul_pos Real.pi_pos (sub_pos.mpr ht1))
    have hδπ : δ ≤ Real.pi := by
      have : δ ≤ Real.pi * t := min_le_left _ _
      nlinarith [Real.pi_pos]
    have hε_pos : 0 < 2 / Real.pi * δ := mul_pos (div_pos two_pos Real.pi_pos) hδ_pos
    refine ⟨2 / Real.pi * δ, hε_pos, ?_⟩
    rw [containsSnake_iff]
    rintro ⟨a, ha_lt, ha_mem⟩
    have ha₁ : a 1 ∈ Metric.ball (circlePoint t) (2 / Real.pi * δ) := by
      simpa [show ¬ Even 1 by decide] using ha_mem 1
    have ha₂ : a 2 ∈ Metric.ball (1 : Circle) (2 / Real.pi * δ) := by
      simpa [show Even 2 by decide] using ha_mem 2
    have ha₃ : a 3 ∈ Metric.ball (circlePoint t) (2 / Real.pi * δ) := by
      simpa [show ¬ Even 3 by decide] using ha_mem 3
    have hb₁ := abs_angleDiff_sub_lt_of_mem_ball
      ((min_le_left _ _).trans (by nlinarith [Real.pi_pos]))
      ((min_le_right _ _).trans (by nlinarith [Real.pi_pos])) ha₁
    have hb₃ := abs_angleDiff_sub_lt_of_mem_ball
      ((min_le_left _ _).trans (by nlinarith [Real.pi_pos]))
      ((min_le_right _ _).trans (by nlinarith [Real.pi_pos])) ha₃
    have hδ₁ : δ ≤ Real.pi * t := min_le_left _ _
    have hδ₂ : δ ≤ Real.pi * (1 - t) := min_le_right _ _
    have h12 : Circle.angleDiff 1 (a 1) < Circle.angleDiff 1 (a 2) :=
      (circleGluedOrder_lt_iff).mp (ha_lt (by decide : (1 : Fin 4) < 2))
    have h23 : Circle.angleDiff 1 (a 2) < Circle.angleDiff 1 (a 3) :=
      (circleGluedOrder_lt_iff).mp (ha_lt (by decide : (2 : Fin 4) < 3))
    rcases angleDiff_one_lt_or_gt_of_mem_ball_one hδπ ha₂ with hlo | hhi
    · linarith [(abs_lt.mp hb₁).1]
    · linarith [(abs_lt.mp hb₃).2]

/-- For `0 < t < 1`, the pairwise snake number of `(circlePoint t, 1)` under `circleGluedOrder`
equals `1`. -/
theorem snakeNumberPair_circleGluedOrder_circlePoint_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    snakeNumberPair circleGluedOrder (circlePoint t) (1 : Circle) = 1 := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, snakeNumberPair_eq_natCast_iff]
  refine ⟨fun ε hε => ?_, ?_⟩
  · rw [containsSnake_one_iff]
    obtain ⟨a₁, ha₁_ball, ha₁_lt⟩ := exists_circlePoint_mem_ball_one_and_gt ht0.le ht1 hε
    exact ⟨circlePoint t, Metric.mem_ball_self hε, a₁, ha₁_ball, ha₁_lt⟩
  · set δ : ℝ := min (Real.pi * t) (Real.pi * (1 - t))
    have hδ_pos : 0 < δ :=
      lt_min (mul_pos Real.pi_pos ht0) (mul_pos Real.pi_pos (sub_pos.mpr ht1))
    have hδπ : δ ≤ Real.pi := by
      have : δ ≤ Real.pi * t := min_le_left _ _
      nlinarith [Real.pi_pos]
    have hε_pos : 0 < 2 / Real.pi * δ := mul_pos (div_pos two_pos Real.pi_pos) hδ_pos
    refine ⟨2 / Real.pi * δ, hε_pos, ?_⟩
    rw [containsSnake_two_iff]
    rintro ⟨a₀, ha₀, a₁, ha₁, a₂, ha₂, h₀₁, h₁₂⟩
    have hb₀ := abs_angleDiff_sub_lt_of_mem_ball
      ((min_le_left _ _).trans (by nlinarith [Real.pi_pos]))
      ((min_le_right _ _).trans (by nlinarith [Real.pi_pos])) ha₀
    have hb₂ := abs_angleDiff_sub_lt_of_mem_ball
      ((min_le_left _ _).trans (by nlinarith [Real.pi_pos]))
      ((min_le_right _ _).trans (by nlinarith [Real.pi_pos])) ha₂
    have hδ₁ : δ ≤ Real.pi * t := min_le_left _ _
    have hδ₂ : δ ≤ Real.pi * (1 - t) := min_le_right _ _
    rw [circleGluedOrder_lt_iff] at h₀₁ h₁₂
    rcases angleDiff_one_lt_or_gt_of_mem_ball_one hδπ ha₁ with hlo | hhi
    · linarith [(abs_lt.mp hb₀).1]
    · linarith [(abs_lt.mp hb₂).2]

/-- The global snake number of `Circle` equipped with `circleGluedOrder` equals `2`. -/
theorem snakeNumber_circleGluedOrder_eq_two :
    snakeNumber Circle circleGluedOrder = 2 := by
  refine le_antisymm ?_ ?_
  · rw [snakeNumber_le_iff]
    intro x y hxy
    rcases eq_or_ne x 1 with rfl | hx1
    · obtain ⟨t, ht, rfl⟩ := exists_circlePoint_Ioo_of_ne_one hxy.symm
      rw [snakeNumberPair_circleGluedOrder_one_circlePoint ht.1 ht.2]
    · rcases eq_or_ne y 1 with rfl | hy1
      · obtain ⟨t, ht, rfl⟩ := exists_circlePoint_Ioo_of_ne_one hx1
        rw [snakeNumberPair_circleGluedOrder_circlePoint_one ht.1 ht.2]
        exact one_le_two
      · obtain ⟨s, hs, rfl⟩ := exists_circlePoint_Ioo_of_ne_one hx1
        obtain ⟨t, ht, rfl⟩ := exists_circlePoint_Ioo_of_ne_one hy1
        have hst : s ≠ t := fun h => hxy (by rw [h])
        rcases lt_or_gt_of_ne hst with hlt | hgt
        · rw [snakeNumberPair_circleGluedOrder_circlePoint_lt hs.1 ht.2 hlt]
          exact one_le_two
        · rw [snakeNumberPair_circleGluedOrder_circlePoint_gt hs.2 ht.1 hgt]
          exact zero_le
  · have hne : (1 : Circle) ≠ circlePoint (1 / 2) := by
      intro heq
      have h0 := circlePoint_injOn (by simp) ⟨by norm_num, by norm_num⟩
        (circlePoint_zero.trans heq)
      norm_num at h0
    calc
      (2 : ℕ∞) = snakeNumberPair circleGluedOrder (1 : Circle) (circlePoint (1 / 2)) :=
        (snakeNumberPair_circleGluedOrder_one_circlePoint (by norm_num) (by norm_num)).symm
      _ ≤ snakeNumber Circle circleGluedOrder := snakeNumberPair_le_snakeNumber hne

/-! ### Universal lower bound for total orders on the circle -/

/-- Every linear order `T` on `Circle` has snake number at least `2`. -/
theorem two_le_snakeNumber_circle (T : LinearOrder Circle) :
    (2 : ℕ∞) ≤ snakeNumber Circle T := by
  let _ := T
  set B : Set Circle := {x : Circle | T.lt x (-x)}
  set R : Set Circle := {x : Circle | T.lt (-x) x}
  have hB_ne : B.Nonempty := by
    rcases lt_or_gt_of_ne (Circle.neg_ne_self (1 : Circle)).symm with h | h
    · exact ⟨1, h⟩
    · exact ⟨-1, by simpa [B] using h⟩
  have hR_eq : R = Bᶜ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, B, R]
    constructor
    · intro h hx
      exact lt_asymm h hx
    · intro hx
      exact (lt_or_gt_of_ne (Circle.neg_ne_self x)).resolve_right hx
  have hB_ne_univ : B ≠ Set.univ := by
    intro huniv
    obtain ⟨b, hb⟩ := hB_ne
    have hnb : -b ∈ B := by
      rw [huniv]
      trivial
    have hlt₁ : T.lt b (-b) := hb
    have hlt₂ : T.lt (-b) b := by simpa [B] using hnb
    exact lt_asymm hlt₁ hlt₂
  obtain ⟨x₀, hx₀⟩ := nonempty_frontier_iff.mpr ⟨hB_ne, hB_ne_univ⟩
  rw [frontier_eq_closure_inter_closure, ← hR_eq] at hx₀
  have hpick : ∀ n : ℕ, ∃ b r : Circle,
      b ∈ Metric.ball x₀ (1 / (n + 2 : ℝ)) ∩ B ∧
      r ∈ Metric.ball x₀ (1 / (n + 2 : ℝ)) ∩ R := by
    intro n
    have hε : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
    obtain ⟨b, hbB, hb_ball⟩ := Metric.mem_closure_iff.mp hx₀.1 (1 / (n + 2 : ℝ)) hε
    obtain ⟨r, hrR, hr_ball⟩ := Metric.mem_closure_iff.mp hx₀.2 (1 / (n + 2 : ℝ)) hε
    refine ⟨b, r, ⟨?_, hbB⟩, ⟨?_, hrR⟩⟩ <;> rwa [Metric.mem_ball, dist_comm]
  choose b r hb_mem hr_mem using hpick
  have hdist_neg : ∀ (y z : Circle) {ε : ℝ},
      y ∈ Metric.ball z ε → -y ∈ Metric.ball (-z) ε := by
    intro y z ε hy
    rw [Metric.mem_ball] at hy ⊢
    rw [Circle.dist_eq_two_mul_sin_geodesicDist_div_two, Circle.geodesicDist_neg,
      ← Circle.dist_eq_two_mul_sin_geodesicDist_div_two]
    exact hy
  have hne_anti : ∀ n : ℕ, -b n ≠ r n := by
    intro n heq
    have h2 : dist (b n) (-b n) = 2 := by
      have hpi : Circle.geodesicDist (b n) (-b n) = Real.pi :=
        Circle.geodesicDist_eq_pi_iff.mpr (neg_neg (b n)).symm
      rw [Circle.dist_eq_two_mul_sin_geodesicDist_div_two, hpi, Real.sin_pi_div_two, mul_one]
    have hbd : dist (b n) (r n) < 2 := by
      have h1 : dist (b n) x₀ < 1 / (n + 2 : ℝ) := Metric.mem_ball.mp (hb_mem n).1
      have h3 : dist x₀ (r n) < 1 / (n + 2 : ℝ) := by
        rw [dist_comm]
        exact Metric.mem_ball.mp (hr_mem n).1
      have hn : (1 / (n + 2 : ℝ)) ≤ 1 / 2 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]
        linarith
      calc
        dist (b n) (r n) ≤ dist (b n) x₀ + dist x₀ (r n) := dist_triangle _ _ _
        _ < 1 / (n + 2 : ℝ) + 1 / (n + 2 : ℝ) := add_lt_add h1 h3
        _ ≤ 1 / 2 + 1 / 2 := add_le_add hn hn
        _ < 2 := by norm_num
    rw [heq] at h2
    linarith
  let S : Set ℕ := {n : ℕ | T.lt (-b n) (r n)}
  have hS_or : S.Infinite ∨ Sᶜ.Infinite := by
    rw [← Set.infinite_union, Set.union_compl_self]
    exact Set.infinite_univ
  rcases hS_or with hS | hSc
  · refine le_trans ?_ (snakeNumberPair_le_snakeNumber (Circle.neg_ne_self x₀).symm)
    rw [← Nat.cast_two, natCast_le_snakeNumberPair_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hnS, hNn⟩ := hS.exists_gt N
    have hn_lt : 1 / (n + 2 : ℝ) < ε := by
      have h1 : (N : ℝ) + 1 < (n : ℝ) + 2 := by
        exact_mod_cast (show N + 1 < n + 2 by omega)
      have h2 : 1 / (n + 2 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) h1.le
      exact h2.trans_lt hN
    refine (ContainsSnake.subset (Metric.ball_subset_ball hn_lt.le)
      (Metric.ball_subset_ball hn_lt.le) ?_)
    rw [containsSnake_two_iff]
    exact ⟨b n, (hb_mem n).1, -b n, hdist_neg _ _ (hb_mem n).1, r n, (hr_mem n).1,
      (hb_mem n).2, hnS⟩
  · refine le_trans ?_ (snakeNumberPair_le_snakeNumber (Circle.neg_ne_self x₀))
    rw [← Nat.cast_two, natCast_le_snakeNumberPair_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hnSc, hNn⟩ := hSc.exists_gt N
    have hn_lt : 1 / (n + 2 : ℝ) < ε := by
      have h1 : (N : ℝ) + 1 < (n : ℝ) + 2 := by
        exact_mod_cast (show N + 1 < n + 2 by omega)
      have h2 : 1 / (n + 2 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) h1.le
      exact h2.trans_lt hN
    have hlt_rev : T.lt (r n) (-b n) := by
      have hnot : ¬ T.lt (-b n) (r n) := hnSc
      exact (lt_or_gt_of_ne (hne_anti n)).resolve_left hnot
    refine (ContainsSnake.subset (Metric.ball_subset_ball hn_lt.le)
      (Metric.ball_subset_ball hn_lt.le) ?_)
    rw [containsSnake_two_iff]
    exact ⟨-r n, hdist_neg _ _ (hr_mem n).1, r n, (hr_mem n).1, -b n, hdist_neg _ _ (hb_mem n).1,
      (hr_mem n).2, hlt_rev⟩

end Papers.arxiv_2206_06099

end
