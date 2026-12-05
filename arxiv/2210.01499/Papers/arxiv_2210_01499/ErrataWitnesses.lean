module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Karjoun, A. Beljadid, "A numerical model
   preserving nontrivial steady-state solutions for predicting waves run-up on coastal areas",
   arXiv:2210.01499 (v1), https://arxiv.org/abs/2210.01499. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01499.Witnesses

import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Source-Paper Discrepancies (`arXiv:2210.01499v1`)

This module provides compiling, genuine-carrier counterexamples for the four mathematical
discrepancies in the compiled LaTeX source of `arXiv:2210.01499v1` documented in
`README.md#formalization-notes`:

1. **Discrepancy 1 (Eq. `\ref{Eq4}`, `paper.tex:219`)**: the printed third entry of the
   `y`-direction flux vector `G` reads `q_x ^ 2 / (w - B) + (g / 2) * (w - B) ^ 2` instead of
   `q_y ^ 2 / (w - B) + (g / 2) * (w - B) ^ 2`, which disagrees with the primitive `y`-momentum
   flux `h * v ^ 2 + (g / 2) * h ^ 2` of Eq. `\ref{Eq1}` whenever `q_x ^ 2 ≠ q_y ^ 2`.
2. **Discrepancy 2 (Section 2.2 Eq. `\ref{Eqs6}` and Section 3.5 Main Theorem, `paper.tex:248–256`,
   `525–619`)**: the nontrivial steady-state solution with downward bed slope `B₀ > 0`
   (`∂_x B = -B₀`) requires `q₀ > 0` (downhill flow). For `q₀ < 0` (uphill flow), gravity and bed
   friction act in the same direction (`+g * B₀ * h₀ > 0` and
   `+g * n_f ^ 2 * |q₀| * (-q₀) / h₀ ^ (7/3) > 0`), so neither the continuous momentum balance nor
   the discrete semi-implicit update preserves `q_x = q₀`.
3. **Discrepancy 3 (Eq. `\ref{Grd3}`, `paper.tex:408`, and Eq. `\ref{Grd}` collinearity)**:
   the printed third Jawahar–Kamath weight omits `\partial` on the second factor (`‖U_{j2}‖_2^2`
   instead of `‖∂U_{j2}‖_2^2`), which breaks weight consistency when neighboring gradients agree
   and breaks affine gradient exactness even on a constant-slope affine field; moreover, even on a
   genuine conformal four-triangle planar mesh (`collinearStencilMesh`), the three neighboring
   cell centroids around a central cell can be strictly collinear (`centroidDet = 0`).
4. **Discrepancy 4 (Eq. `\ref{Fric}`, `paper.tex:500`)**: the desingularized friction factor
   `Φ_j = (g * n_f ^ 2 / 2) * hBar ^ (5 / 3) * √(qx ^ 2 + qy ^ 2) / (hBar ^ 4 + max(hBar ^ 4, ε))`
   omits a factor of `2` in the numerator relative to Eq. `\ref{Fri}`, so in the wet regime
   `ε ≤ hBar ^ 4` it equals `(1 / 2) * frictionFactor` and fails to preserve the nontrivial steady
   state of the Main Theorem (which requires the full friction factor `\ref{Fri}`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2210_01499

public section

/-! ### 1. Discrepancy 1: Printed `G^{(3)}` Formula in Eq. `\ref{Eq4}` (`paper.tex:219`) -/

/-- Alternate `y`-flux vector whose third component uses `q_x ^ 2` instead of `q_y ^ 2`. -/
noncomputable def printedSwFluxG (g : ℝ) (U : Fin 3 → ℝ) (B : ℝ) : Fin 3 → ℝ :=
  ![U 2, U 1 * U 2 / (U 0 - B), (U 1) ^ 2 / (U 0 - B) + (g / 2) * (U 0 - B) ^ 2]

/-- **Counterexample to Discrepancy 1**: for the wet state `U = ![1, 0, 1]` over bed `B = 0` with
`g = 9.81` (`h = 1`, `u = 0`, `v = 1`), `printedSwFluxG` gives `9.81 / 2` in the third component
whereas the primitive `y`-momentum flux `h * v ^ 2 + (g / 2) * h ^ 2` equals `1 + 9.81 / 2`. -/
theorem erratum1_printedFluxG_ne_primitive :
    let g : ℝ := 9.81
    let U : Fin 3 → ℝ := ![1, 0, 1]
    let B : ℝ := 0
    let h := U 0 - B
    let v := U 2 / h
    0 < h ∧ printedSwFluxG g U B 2 ≠ h * v ^ 2 + (g / 2) * h ^ 2 ∧
      swFluxG g U B 2 = h * v ^ 2 + (g / 2) * h ^ 2 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · simp only [printedSwFluxG, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    norm_num
  · simp only [swFluxG_two, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    norm_num

/-! ### 2. Discrepancy 2: Missing Sign Condition `q₀ > 0` for Downhill Steady Flow -/

/-- **Counterexample to Discrepancy 2 (continuous PDE)**: for uphill flow `q₀ = -0.1 < 0` on a
downward-sloping bed `B₀ = 0.015 > 0` with `g = 9.81` and `n_f = 0.05`, the depth formula
`h₀ = (n_f ^ 2 * q₀ ^ 2 / B₀) ^ (3 / 10)` yields a positive depth `h₀ > 0`, but the topographic
and Manning friction source terms add constructively instead of canceling (their sum equals
`2 * g * B₀ * h₀ > 0`). -/
theorem erratum2_negative_discharge_continuous_counterexample :
    let g : ℝ := 9.81
    let n_f : ℝ := 0.05
    let q₀ : ℝ := -0.1
    let B₀ : ℝ := 0.015
    let h₀ := nontrivialSteadyDepth n_f q₀ B₀
    0 < h₀ ∧
      (swTopoSource g ![h₀, q₀, 0] 0 (-B₀) 0 + swFrictionSource g n_f ![h₀, q₀, 0] 0) 1 ≠ 0 := by
  intro g n_f q₀ B₀ h₀
  have hh0 : 0 < h₀ := nontrivialSteadyDepth_pos (by norm_num) (by norm_num) (by norm_num)
  have hr7 : h₀ ^ ((7 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hh0 _).ne'
  have hr10 : B₀ * (h₀ ^ ((7 : ℝ) / 3) * h₀) = n_f ^ 2 * q₀ ^ 2 := by
    rw [rpow_seven_thirds_mul_self hh0]
    exact nontrivialSteadyDepth_rpow_ten_thirds (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hh0, ?_⟩
  simp only [Pi.add_apply, swTopoSource_one, swFrictionSource_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, sub_zero]
  have hsqrt : Real.sqrt (q₀ ^ 2 + (0 : ℝ) ^ 2) = -q₀ := by
    rw [zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs, abs_of_neg (by norm_num : q₀ < 0)]
  rw [hsqrt]
  have hsum : -g * h₀ * -B₀ + -(g * n_f ^ 2 / h₀ ^ ((7 : ℝ) / 3)) * q₀ * -q₀ =
      2 * g * B₀ * h₀ := by
    field_simp [hr7]
    linear_combination -g * hr10
  rw [hsum]
  have hpos : 0 < 2 * g * B₀ * h₀ := by positivity
  exact hpos.ne'

/-- **Counterexample to Discrepancy 2 (discrete scheme)**: on the conformal triangulation
`example41Triangulation` of `[0, 2.5] × [0, 0.2]` with `g = 9.81`, `n_f = 0.05`, `B₀ = 0.015`,
`dt = 0.01 > 0`, and uphill discharge `q₀ = -0.1 < 0`, a single semi-implicit forward-Euler step
does **not** preserve the state `nontrivialSteadyXState 0.05 (-0.1) 0.015 (0.015 * 2.53)`. -/
theorem erratum2_negative_discharge_discrete_counterexample (ε : ℝ) :
    meshEulerStep 9.81 0.05 (10⁻¹ ^ 7) (10⁻¹ ^ 6) ε 0.01
        example41Triangulation rectFourIfaceX example41Bed
        (nontrivialSteadyXState 0.05 (-0.1) 0.015 (0.015 * 2.53) example41Triangulation) ≠
      nontrivialSteadyXState 0.05 (-0.1) 0.015 (0.015 * 2.53) example41Triangulation := by
  set n_f : ℝ := 0.05
  set q₀ : ℝ := -0.1
  set B₀ : ℝ := 0.015
  set b_c : ℝ := 0.015 * 2.53
  set g : ℝ := 9.81
  set ξ : ℝ := 10⁻¹ ^ 7
  set η : ℝ := 10⁻¹ ^ 6
  set dt : ℝ := 0.01
  set T := example41Triangulation
  set iface := rectFourIfaceX
  set h₀ := nontrivialSteadyDepth n_f q₀ B₀
  have hh0 : 0 < h₀ := nontrivialSteadyDepth_pos (by norm_num) (by norm_num) (by norm_num)
  have hdet : ∀ j, centroidDet (meshStencilCentroids T iface j) ≠ 0 :=
    centroidDet_example41_ne_zero
  have hflux0 : meshCellFlux g ξ η ε T iface (slopingBedX b_c B₀)
      (nontrivialSteadyXState n_f q₀ B₀ b_c T) 0 = 0 :=
    nontrivialSteadyX_cellFlux_eq_zero η ε (by norm_num [g]) (by norm_num [ξ])
      (by norm_num [n_f]) (by norm_num [q₀]) (by norm_num [B₀]) b_c T iface rectFourIfaceX_valid
      hdet 0
  have htopo0 : meshTopoSource g ξ T iface (slopingBedX b_c B₀)
      (nontrivialSteadyXState n_f q₀ B₀ b_c T) 0 = ![0, g * B₀ * h₀, 0] :=
    nontrivialSteadyX_topoSource_eq (g := g) (by norm_num [ξ]) (by norm_num [n_f])
      (by norm_num [q₀]) (by norm_num [B₀]) b_c T iface rectFourIfaceX_valid hdet 0
  have hBar0 : nontrivialSteadyXState n_f q₀ B₀ b_c T 0 0 -
      cellTopoAffine T (slopingBedX b_c B₀) 0 (T 0).centroid = h₀ := by
    rw [cellTopoAffine_eq_of_affine]
    simp [h₀]
  have hden : 1 + dt * frictionFactor g n_f h₀ q₀ 0 ≠ 0 :=
    (one_add_dt_mul_frictionFactor_pos (by norm_num [g]) (by norm_num [dt]) hh0.le).ne'
  intro heq
  rw [example41Bed_def] at heq
  have h1 := congr_fun (congr_fun heq 0) 1
  rw [meshEulerStep_apply, eulerStep_one, hBar0, hflux0, htopo0] at h1
  simp only [nontrivialSteadyXState_apply, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero, Pi.zero_apply] at h1
  rw [div_eq_iff hden] at h1
  have hfric_pos : 0 < frictionFactor g n_f h₀ q₀ 0 := by
    rw [frictionFactor_def]
    have hsq : Real.sqrt (q₀ ^ 2 + (0 : ℝ) ^ 2) = 0.1 := by
      rw [zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs]
      norm_num [q₀]
    rw [hsq]
    have hr7p : 0 < h₀ ^ ((7 : ℝ) / 3) := Real.rpow_pos_of_pos hh0 _
    positivity
  have hterm1 : 0 < dt * g * B₀ * h₀ := by positivity
  have hterm2 : 0 < -2 * dt * frictionFactor g n_f h₀ q₀ 0 * q₀ := by
    have hnq : 0 < -q₀ := by norm_num [q₀]
    have : -2 * dt * frictionFactor g n_f h₀ q₀ 0 * q₀ =
        2 * dt * frictionFactor g n_f h₀ q₀ 0 * (-q₀) := by ring
    rw [this]
    positivity
  linarith

/-! ### 3. Discrepancy 3: Printed Third Weight in Eq. `\ref{Grd3}` (`paper.tex:408`) and Collinear
Stencils -/

/-- Alternate third Jawahar–Kamath weight in which `u2 ^ 2` (value norm squared) appears in place
of `gradNormSq (g 1)` (gradient norm squared). -/
noncomputable def printedJkWeightThree (ξ : ℝ) (g : Fin 3 → ℝ × ℝ) (u2 : ℝ) : ℝ :=
  (gradNormSq (g 0) * u2 ^ 2 + ξ ^ 2) / jkDenom ξ g

/-- **Counterexample to Discrepancy 3a (weight typo)**: on an affine field with uniform gradient
`g k = (1, 0)` (e.g. `u(x, y) = 10 + x`, where `u2 = 10` at centroid 2) and `ξ = 10⁻⁷`, the
printed weights `W_1 + W_2 + W_3^{printed}` strictly exceed `1` and the resulting limited gradient
fails to reproduce the exact affine slope `1`. -/
theorem erratum3_printedJkWeightThree_counterexample :
    let ξ : ℝ := 10⁻¹ ^ 7
    let g : Fin 3 → ℝ × ℝ := fun _ ↦ (1, 0)
    let u2 : ℝ := 10
    jkWeight ξ g 0 + jkWeight ξ g 1 + printedJkWeightThree ξ g u2 ≠ 1 ∧
      (jkWeight ξ g 0 * (g 0).1 + jkWeight ξ g 1 * (g 1).1 +
        printedJkWeightThree ξ g u2 * (g 2).1) ≠ 1 := by
  intro ξ g u2
  have hsum : jkWeight ξ g 0 + jkWeight ξ g 1 + printedJkWeightThree ξ g u2 =
      (102 + 3 * ξ ^ 2) / (3 + 3 * ξ ^ 2) := by
    rw [jkWeight_def, jkWeight_def, printedJkWeightThree, jkDenom_def]
    simp only [g, gradNormSq_def, u2]
    ring
  have hne : (102 + 3 * ξ ^ 2) / (3 + 3 * ξ ^ 2) ≠ 1 := by
    intro h
    have hpos : 3 + 3 * ξ ^ 2 ≠ 0 := by positivity
    rw [div_eq_iff hpos] at h
    linarith
  refine ⟨by rw [hsum]; exact hne, ?_⟩
  simp only [g, mul_one]
  rw [hsum]
  exact hne

private abbrev mkPt (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]

/-- Vertex triples of a four-triangle conformal planar mesh whose central cell `0` has three
edge-adjacent neighbors (`1`, `2`, `3`) with strictly collinear centroids `(2, 1/2)`, `(1/2, 1)`,
and `(5, -1/2)` on the line `x + 3 * y = 7 / 2`. -/
noncomputable def collinearStencilPts : Fin 4 → Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => ![mkPt 0 0, mkPt 2 0, mkPt 1 1]
  | 1 => ![mkPt 2 0, mkPt 1 1, mkPt 3 (1 / 2)]
  | 2 => ![mkPt 1 1, mkPt 0 0, mkPt (1 / 2) 2]
  | 3 => ![mkPt 0 0, mkPt 2 0, mkPt 13 (-3 / 2)]

private lemma linearIndependent_collinearStencilPts (t : Fin 4) :
    LinearIndependent ℝ (fun i : Fin 2 ↦
      collinearStencilPts t i.succ - collinearStencilPts t 0) := by
  fin_cases t <;>
    exact SimplexSpline.linearIndependent_sub_zero_fin2 _ (by norm_num [collinearStencilPts])

/-- Conformal four-triangle planar triangulation whose central cell `0` has three edge-adjacent
neighbors with collinear centroids. -/
noncomputable def collinearStencilMesh :
    Fin 4 → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  fun t ↦ Affine.Simplex.ofLinearIndependentSubZero
    (collinearStencilPts t) (linearIndependent_collinearStencilPts t)

/-- Interface adjacency for `collinearStencilMesh`, pairing each edge `k = 0, 1, 2` of central
cell `0` with its actual edge-adjacent neighbor `1`, `2`, `3`. -/
def collinearStencilIface : Fin 4 → Fin 3 → InterfaceKind (Fin 4)
  | 0, 0 => .interior 1
  | 0, 1 => .interior 2
  | 0, 2 => .interior 3
  | 1, 2 => .interior 0
  | 2, 2 => .interior 0
  | 3, 2 => .interior 0
  | _, _ => .constSurfaceWall

private lemma collinearStencilMesh_points (t : Fin 4) :
    (collinearStencilMesh t).points = collinearStencilPts t := rfl

private lemma mem_collinearStencil_cell0 {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (collinearStencilMesh 0).closedSimplex) :
    0 ≤ x 1 ∧ x 0 + x 1 ≤ 2 ∧ x 1 ≤ x 0 ∧
      (x 0 + x 1 = 2 → x ∈ segment ℝ (mkPt 2 0) (mkPt 1 1)) ∧
      (x 1 = x 0 → x ∈ segment ℝ (mkPt 1 1) (mkPt 0 0)) ∧
      (x 1 = 0 → x ∈ segment ℝ (mkPt 0 0) (mkPt 2 0)) := by
  obtain ⟨w, hw0, hw1, rfl⟩ := (Affine.Simplex.mem_closedSimplex_iff _).mp hx
  rw [Fin.sum_univ_three] at hw1
  have h0 : (∑ i : Fin 3, w i • (collinearStencilMesh 0).points i) 0 = 2 * w 1 + w 2 := by
    rw [Fin.sum_univ_three]
    simp only [collinearStencilMesh_points, collinearStencilPts, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have h1 : (∑ i : Fin 3, w i • (collinearStencilMesh 0).points i) 1 = w 2 := by
    rw [Fin.sum_univ_three]
    simp only [collinearStencilMesh_points, collinearStencilPts, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  refine ⟨by linarith [hw0 2], by linarith [hw0 0], by linarith [hw0 1], ?_, ?_, ?_⟩
  · intro heq
    rw [segment_eq_image]
    refine ⟨w 2, ⟨hw0 2, by linarith [hw0 0, hw0 1]⟩, ?_⟩
    ext i
    fin_cases i <;> simp [h0, h1]; linarith [hw0 0]
  · intro heq
    rw [segment_eq_image]
    refine ⟨w 0, ⟨hw0 0, by linarith [hw0 1, hw0 2]⟩, ?_⟩
    ext i
    fin_cases i <;> simp [h0, h1] <;> linarith [hw0 1]
  · intro heq
    rw [segment_eq_image]
    refine ⟨w 1, ⟨hw0 1, by linarith [hw0 0, hw0 2]⟩, ?_⟩
    ext i
    fin_cases i <;> simp [h0, h1] <;> linarith [hw0 2]

private lemma mem_collinearStencil_cell1 {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (collinearStencilMesh 1).closedSimplex) :
    2 ≤ x 0 + x 1 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 ∧ (x 0 = 1 → x 1 = 1) ∧ (x 1 = 0 → x 0 = 2) := by
  obtain ⟨w, hw0, hw1, rfl⟩ := (Affine.Simplex.mem_closedSimplex_iff _).mp hx
  rw [Fin.sum_univ_three] at hw1
  have h0 : (∑ i : Fin 3, w i • (collinearStencilMesh 1).points i) 0 =
      2 * w 0 + w 1 + 3 * w 2 := by
    rw [Fin.sum_univ_three]
    simp only [collinearStencilMesh_points, collinearStencilPts, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have h1 : (∑ i : Fin 3, w i • (collinearStencilMesh 1).points i) 1 = w 1 + w 2 / 2 := by
    rw [Fin.sum_univ_three]
    simp only [collinearStencilMesh_points, collinearStencilPts, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  refine ⟨by linarith [hw0 2], by linarith [hw0 1, hw0 2], by linarith [hw0 0, hw0 2],
    fun hx0 ↦ by linarith [hw0 0, hw0 2], fun hx1 ↦ by linarith [hw0 1, hw0 2]⟩

private lemma mem_collinearStencil_cell2 {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (collinearStencilMesh 2).closedSimplex) :
    x 0 ≤ x 1 ∧ 0 ≤ x 1 ∧ x 0 ≤ 1 ∧ (x 1 = 0 → x 0 = 0) := by
  obtain ⟨w, hw0, hw1, rfl⟩ := (Affine.Simplex.mem_closedSimplex_iff _).mp hx
  rw [Fin.sum_univ_three] at hw1
  have h0 : (∑ i : Fin 3, w i • (collinearStencilMesh 2).points i) 0 = w 0 + w 2 / 2 := by
    rw [Fin.sum_univ_three]
    simp only [collinearStencilMesh_points, collinearStencilPts, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have h1 : (∑ i : Fin 3, w i • (collinearStencilMesh 2).points i) 1 = w 0 + 2 * w 2 := by
    rw [Fin.sum_univ_three]
    simp only [collinearStencilMesh_points, collinearStencilPts, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  refine ⟨by linarith [hw0 2], by linarith [hw0 0, hw0 2], by linarith [hw0 1, hw0 2],
    fun hx1 ↦ by linarith [hw0 0, hw0 2]⟩

private lemma mem_collinearStencil_cell3 {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (collinearStencilMesh 3).closedSimplex) :
    x 1 ≤ 0 := by
  obtain ⟨w, hw0, _, rfl⟩ := (Affine.Simplex.mem_closedSimplex_iff _).mp hx
  have h1 : (∑ i : Fin 3, w i • (collinearStencilMesh 3).points i) 1 = -(3 / 2) * w 2 := by
    rw [Fin.sum_univ_three]
    simp only [collinearStencilMesh_points, collinearStencilPts, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  linarith [hw0 2]

private lemma conformal_pair_lt {t₁ t₂ : Fin 4} (hlt : t₁ < t₂) :
    (collinearStencilMesh t₁).closedSimplex ∩ (collinearStencilMesh t₂).closedSimplex = ∅ ∨
    (∃ v, v ∈ SimplexSpline.triVertexSet (collinearStencilMesh t₁) ∧
      v ∈ SimplexSpline.triVertexSet (collinearStencilMesh t₂) ∧
      (collinearStencilMesh t₁).closedSimplex ∩ (collinearStencilMesh t₂).closedSimplex = {v}) ∨
    (∃ u v, s(u, v) ∈ SimplexSpline.triEdgeSet (collinearStencilMesh t₁) ∧
      s(u, v) ∈ SimplexSpline.triEdgeSet (collinearStencilMesh t₂) ∧
      (collinearStencilMesh t₁).closedSimplex ∩ (collinearStencilMesh t₂).closedSimplex =
        segment ℝ u v) := by
  have he : ∀ (t : Fin 4) (i j : Fin 3), i ≠ j →
      s((collinearStencilMesh t).points i, (collinearStencilMesh t).points j) ∈
        SimplexSpline.triEdgeSet (collinearStencilMesh t) := by
    intro t i j hij
    rw [SimplexSpline.mem_triEdgeSet_iff]
    fin_cases i <;> fin_cases j <;> simp_all [Sym2.eq_swap]
  have hseg : ∀ (a b : Fin 4) (u v : EuclideanSpace ℝ (Fin 2)),
      s(u, v) ∈ SimplexSpline.triEdgeSet (collinearStencilMesh a) →
      s(u, v) ∈ SimplexSpline.triEdgeSet (collinearStencilMesh b) →
      (∀ x ∈ (collinearStencilMesh a).closedSimplex ∩ (collinearStencilMesh b).closedSimplex,
        x ∈ segment ℝ u v) →
      (collinearStencilMesh a).closedSimplex ∩ (collinearStencilMesh b).closedSimplex =
        segment ℝ u v :=
    fun a b u v ha hb hsub ↦ Set.Subset.antisymm hsub (Set.subset_inter
      (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ ha).2.2.2
      (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ hb).2.2.2)
  have hpt : ∀ (a b : Fin 4) (ia ib : Fin 3) (v : EuclideanSpace ℝ (Fin 2)),
      (collinearStencilMesh a).points ia = v → (collinearStencilMesh b).points ib = v →
      (∀ x ∈ (collinearStencilMesh a).closedSimplex ∩ (collinearStencilMesh b).closedSimplex,
        x = v) →
      ∃ w, w ∈ SimplexSpline.triVertexSet (collinearStencilMesh a) ∧
        w ∈ SimplexSpline.triVertexSet (collinearStencilMesh b) ∧
        (collinearStencilMesh a).closedSimplex ∩ (collinearStencilMesh b).closedSimplex = {w} :=
    fun a b ia ib v ha hb hsub ↦
      ⟨v, ha ▸ SimplexSpline.point_mem_triVertexSet _ ia,
        hb ▸ SimplexSpline.point_mem_triVertexSet _ ib,
        Set.Subset.antisymm (fun x hx ↦ Set.mem_singleton_iff.mpr (hsub x hx))
          (Set.singleton_subset_iff.mpr
            ⟨ha ▸ (collinearStencilMesh a).point_mem_closedSimplex ia,
             hb ▸ (collinearStencilMesh b).point_mem_closedSimplex ib⟩)⟩
  have hvec : ∀ (x : EuclideanSpace ℝ (Fin 2)) (a b : ℝ), x 0 = a → x 1 = b → x = mkPt a b := by
    intro x a b h0 h1
    ext i; fin_cases i <;> simpa
  fin_cases t₁ <;> fin_cases t₂ <;> simp at hlt
  · have ha : s(mkPt 2 0, mkPt 1 1) ∈ SimplexSpline.triEdgeSet (collinearStencilMesh 0) :=
      he 0 1 2 (by decide)
    have hb : s(mkPt 2 0, mkPt 1 1) ∈ SimplexSpline.triEdgeSet (collinearStencilMesh 1) :=
      he 1 0 1 (by decide)
    exact Or.inr (Or.inr ⟨mkPt 2 0, mkPt 1 1, ha, hb, hseg 0 1 _ _ ha hb fun x ⟨hx0, hx1⟩ ↦ by
      have h0 := mem_collinearStencil_cell0 hx0
      have h1 := mem_collinearStencil_cell1 hx1
      exact h0.2.2.2.1 (le_antisymm h0.2.1 h1.1)⟩)
  · have ha : s(mkPt 1 1, mkPt 0 0) ∈ SimplexSpline.triEdgeSet (collinearStencilMesh 0) :=
      he 0 2 0 (by decide)
    have hb : s(mkPt 1 1, mkPt 0 0) ∈ SimplexSpline.triEdgeSet (collinearStencilMesh 2) :=
      he 2 0 1 (by decide)
    exact Or.inr (Or.inr ⟨mkPt 1 1, mkPt 0 0, ha, hb, hseg 0 2 _ _ ha hb fun x ⟨hx0, hx2⟩ ↦ by
      have h0 := mem_collinearStencil_cell0 hx0
      have h2 := mem_collinearStencil_cell2 hx2
      exact h0.2.2.2.2.1 (le_antisymm h0.2.2.1 h2.1)⟩)
  · have ha : s(mkPt 0 0, mkPt 2 0) ∈ SimplexSpline.triEdgeSet (collinearStencilMesh 0) :=
      he 0 0 1 (by decide)
    have hb : s(mkPt 0 0, mkPt 2 0) ∈ SimplexSpline.triEdgeSet (collinearStencilMesh 3) :=
      he 3 0 1 (by decide)
    exact Or.inr (Or.inr ⟨mkPt 0 0, mkPt 2 0, ha, hb, hseg 0 3 _ _ ha hb fun x ⟨hx0, hx3⟩ ↦ by
      have h0 := mem_collinearStencil_cell0 hx0
      have h3 := mem_collinearStencil_cell3 hx3
      exact h0.2.2.2.2.2 (le_antisymm h3 h0.1)⟩)
  · exact Or.inr (Or.inl (hpt 1 2 1 0 (mkPt 1 1) rfl rfl fun x ⟨hx1, hx2⟩ ↦ by
      have h1 := mem_collinearStencil_cell1 hx1
      have h2 := mem_collinearStencil_cell2 hx2
      have hx0 : x 0 = 1 := le_antisymm h2.2.2.1 h1.2.2.1
      exact hvec x 1 1 hx0 (h1.2.2.2.1 hx0)))
  · exact Or.inr (Or.inl (hpt 1 3 0 1 (mkPt 2 0) rfl rfl fun x ⟨hx1, hx3⟩ ↦ by
      have h1 := mem_collinearStencil_cell1 hx1
      have h3 := mem_collinearStencil_cell3 hx3
      have hx1' : x 1 = 0 := le_antisymm h3 h1.2.1
      exact hvec x 2 0 (h1.2.2.2.2 hx1') hx1'))
  · exact Or.inr (Or.inl (hpt 2 3 1 0 (mkPt 0 0) rfl rfl fun x ⟨hx2, hx3⟩ ↦ by
      have h2 := mem_collinearStencil_cell2 hx2
      have h3 := mem_collinearStencil_cell3 hx3
      have hx1' : x 1 = 0 := le_antisymm h3 h2.2.1
      exact hvec x 0 0 (h2.2.2.2 hx1') hx1'))

/-- `collinearStencilMesh` is a conformal planar triangulation. -/
theorem isConformalTriangulation_collinearStencilMesh :
    SimplexSpline.IsConformalTriangulation collinearStencilMesh := by
  intro t₁ t₂ hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact conformal_pair_lt hlt
  · rcases conformal_pair_lt hgt with hemp | ⟨v, h2, h1, hv⟩ | ⟨u, v, h2, h1, huv⟩
    · exact Or.inl (by rw [Set.inter_comm]; exact hemp)
    · exact Or.inr (Or.inl ⟨v, h1, h2, by rw [Set.inter_comm]; exact hv⟩)
    · exact Or.inr (Or.inr ⟨u, v, h1, h2, by rw [Set.inter_comm]; exact huv⟩)

private lemma collinearStencilMesh_centroid (t : Fin 4) :
    (collinearStencilMesh t).centroid =
      match t with
      | 0 => mkPt 1 (1 / 3)
      | 1 => mkPt 2 (1 / 2)
      | 2 => mkPt (1 / 2) 1
      | 3 => mkPt 5 (-1 / 2) := by
  have hcent : ∀ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 2),
      T.centroid.ofLp i =
        ((T.points 0).ofLp i + (T.points 1).ofLp i + (T.points 2).ofLp i) / 3 := by
    intro T i
    simpa using affine_centroid_eq_avg_vertices T (EuclideanSpace.projₗ i).toAffineMap
  ext i
  fin_cases i
  · change (collinearStencilMesh t).centroid.ofLp 0 = _
    rw [hcent _ 0]
    fin_cases t <;> simp [collinearStencilMesh_points, collinearStencilPts] <;> norm_num
  · change (collinearStencilMesh t).centroid.ofLp 1 = _
    rw [hcent _ 1]
    fin_cases t <;> simp [collinearStencilMesh_points, collinearStencilPts] <;> norm_num

/-- **Counterexample to Discrepancy 3b (collinear stencil centroids on a conformal triangulation)**:
`collinearStencilMesh` is a conformal four-triangle planar triangulation whose cells `1`, `2`, `3`
share the three edges of central cell `0`, yet their three distinct centroids `(2, 1/2)`,
`(1/2, 1)`, `(5, -1/2)` are collinear and satisfy `centroidDet = 0`. -/
theorem erratum3_collinear_centroids_det_zero :
    SimplexSpline.IsConformalTriangulation collinearStencilMesh ∧
      s((collinearStencilMesh 0).points 1, (collinearStencilMesh 0).points 2) ∈
        SimplexSpline.triEdgeSet (collinearStencilMesh 1) ∧
      s((collinearStencilMesh 0).points 2, (collinearStencilMesh 0).points 0) ∈
        SimplexSpline.triEdgeSet (collinearStencilMesh 2) ∧
      s((collinearStencilMesh 0).points 0, (collinearStencilMesh 0).points 1) ∈
        SimplexSpline.triEdgeSet (collinearStencilMesh 3) ∧
      Function.Injective (meshStencilCentroids collinearStencilMesh collinearStencilIface 0) ∧
      centroidDet (meshStencilCentroids collinearStencilMesh collinearStencilIface 0) = 0 := by
  refine ⟨isConformalTriangulation_collinearStencilMesh, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SimplexSpline.mem_triEdgeSet_iff]; exact Or.inl rfl
  · rw [SimplexSpline.mem_triEdgeSet_iff]; exact Or.inl rfl
  · rw [SimplexSpline.mem_triEdgeSet_iff]; exact Or.inl rfl
  · intro i j hij
    have h0 := congr_fun (congrArg WithLp.ofLp hij) 0
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (simp only [meshStencilCentroids_def, collinearStencilIface, collinearStencilMesh_centroid]
          at h0; norm_num at h0)
  · rw [centroidDet_def]
    simp only [meshStencilCentroids_def, collinearStencilIface, collinearStencilMesh_centroid,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-! ### 4. Discrepancy 4: Missing Factor of `2` in Desingularized Friction Eq. `\ref{Fric}`
(`paper.tex:500`) -/

/-- **Counterexample to Discrepancy 4**: in the wet regime (`ε ≤ h₀ ^ 4`), `desingFrictionFactor`
equals half of `frictionFactor`, so `meshEulerStepDesing` does **not** preserve the subcritical
steady state (`g = 9.81`, `n_f = 0.05`, `q₀ = 0.1`, `B₀ = 0.015`) on `example41Triangulation` for
`dt = 0.01 > 0` and `ε = 0`. -/
theorem erratum4_desingFriction_breaks_wellBalanced :
    meshEulerStepDesing 9.81 0.05 (10⁻¹ ^ 7) (10⁻¹ ^ 6) 0 0.01
        example41Triangulation rectFourIfaceX example41Bed
        (nontrivialSteadyXState 0.05 0.1 0.015 (0.015 * 2.53) example41Triangulation) ≠
      nontrivialSteadyXState 0.05 0.1 0.015 (0.015 * 2.53) example41Triangulation := by
  set n_f : ℝ := 0.05
  set q₀ : ℝ := 0.1
  set B₀ : ℝ := 0.015
  set b_c : ℝ := 0.015 * 2.53
  set g : ℝ := 9.81
  set ξ : ℝ := 10⁻¹ ^ 7
  set η : ℝ := 10⁻¹ ^ 6
  set dt : ℝ := 0.01
  set T := example41Triangulation
  set iface := rectFourIfaceX
  set h₀ := nontrivialSteadyDepth n_f q₀ B₀
  have hh0 : 0 < h₀ := nontrivialSteadyDepth_pos (by norm_num) (by norm_num) (by norm_num)
  have hdet : ∀ j, centroidDet (meshStencilCentroids T iface j) ≠ 0 :=
    centroidDet_example41_ne_zero
  have hflux0 : meshCellFlux g ξ η 0 T iface (slopingBedX b_c B₀)
      (nontrivialSteadyXState n_f q₀ B₀ b_c T) 0 = 0 :=
    nontrivialSteadyX_cellFlux_eq_zero η 0 (by norm_num [g]) (by norm_num [ξ])
      (by norm_num [n_f]) (by norm_num [q₀]) (by norm_num [B₀]) b_c T iface rectFourIfaceX_valid
      hdet 0
  have htopo0 : meshTopoSource g ξ T iface (slopingBedX b_c B₀)
      (nontrivialSteadyXState n_f q₀ B₀ b_c T) 0 = ![0, g * B₀ * h₀, 0] :=
    nontrivialSteadyX_topoSource_eq (g := g) (by norm_num [ξ]) (by norm_num [n_f])
      (by norm_num [q₀]) (by norm_num [B₀]) b_c T iface rectFourIfaceX_valid hdet 0
  have hstep := nontrivialSteadyX_wellBalanced_step (g := g) (n_f := n_f) (ξ := ξ) (η := η)
    (ε := 0) (dt := dt) (q₀ := q₀) (B₀ := B₀) (b_c := b_c)
    (by norm_num [g]) (by norm_num [n_f]) (by norm_num [ξ]) (by norm_num [q₀])
    (by norm_num [B₀]) (by norm_num [dt]) T iface rectFourIfaceX_valid hdet
  have h1_exact := congr_fun (congr_fun hstep 0) 1
  intro hdesing
  rw [example41Bed_def] at hdesing
  have h1_desing := congr_fun (congr_fun hdesing 0) 1
  have hBar : nontrivialSteadyXState n_f q₀ B₀ b_c T 0 0 -
      cellTopoAffine T (slopingBedX b_c B₀) 0 (T 0).centroid = h₀ := by
    rw [cellTopoAffine_eq_of_affine]
    simp [h₀]
  have hhalf : desingFrictionFactor g n_f 0 h₀ q₀ 0 =
      (1 / 2) * frictionFactor g n_f h₀ q₀ 0 :=
    desingFrictionFactor_eq_half_frictionFactor hh0 (by positivity)
  have hΦpos : 0 < frictionFactor g n_f h₀ q₀ 0 := by
    rw [frictionFactor_def]
    have hsq : Real.sqrt (q₀ ^ 2 + (0 : ℝ) ^ 2) = q₀ := by
      rw [zero_pow (by norm_num), add_zero, Real.sqrt_sq (by norm_num [q₀])]
    rw [hsq]
    have hr7p : 0 < h₀ ^ ((7 : ℝ) / 3) := Real.rpow_pos_of_pos hh0 _
    positivity
  have hden1 : 1 + dt * frictionFactor g n_f h₀ q₀ 0 ≠ 0 :=
    (one_add_dt_mul_frictionFactor_pos (by norm_num [g]) (by norm_num [dt]) hh0.le).ne'
  have hden2 : 1 + dt * desingFrictionFactor g n_f 0 h₀ q₀ 0 ≠ 0 :=
    (one_add_dt_mul_desingFrictionFactor_pos (by norm_num [g]) (by norm_num [dt]) hh0.le).ne'
  rw [meshEulerStep_apply, eulerStep_one, hBar, hflux0, htopo0] at h1_exact
  rw [meshEulerStepDesing_apply, eulerStep_one, hBar, hflux0, htopo0] at h1_desing
  simp only [nontrivialSteadyXState_apply, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero, Pi.zero_apply] at h1_exact h1_desing
  rw [div_eq_iff hden1] at h1_exact
  rw [div_eq_iff hden2, hhalf] at h1_desing
  have hprod : 0 < dt * frictionFactor g n_f h₀ q₀ 0 * q₀ := by positivity
  have hzero : dt * frictionFactor g n_f h₀ q₀ 0 * q₀ = 0 := by
    linear_combination h1_desing - h1_exact
  linarith

end

end Papers.arxiv_2210_01499
