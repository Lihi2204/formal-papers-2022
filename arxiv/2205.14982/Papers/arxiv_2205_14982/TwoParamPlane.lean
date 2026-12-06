module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debasmita Mukherjee, Sishu Shankar Muni,
   Hammed Olawale Fatoyinbo, "Dynamical Model of Mild Atherosclerosis: Applied Mathematical
   Aspects", arXiv:2205.14982, https://arxiv.org/abs/2205.14982. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14982.BifurcationAnalysis
public import PaperLib.Analysis.Bifurcation.PolarHopf

import PaperLib.Analysis.Bifurcation.HopfNormalForm
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Full `(b, d)`-Plane Two-Parameter Analysis (`e = 1`)

Completes the two-parameter `(b, d)`-plane analysis (`0 < b`, `0 < d`, `e = 1`) of Section 3.2
(two-parameter bifurcation diagram and Table 2) of Mukherjee, Muni, and Fatoyinbo
(`arXiv:2205.14982`):

1. **Global `(b, d)` saddle-node (`LP`) and Bogdanov–Takens (`BT`) thresholds**:
   `table1SaddleNodeMOfD`, `table1SaddleNodeBOfD`, `table1EquilBOfD`, `table1EquilMonocyteOfD`,
   `table1BTM`, `table1BTD`, `table1BTB`.
2. **Region III non-existence of equilibria and non-constant periodic orbits**
   (`table1_regionIII_2d`, `table1_regionIII_no_periodicSol`): for every `0 < b`, `0 < d` with
   either `d ≤ 3 / 22` or `b < table1SaddleNodeBOfD d`, there are no positive interior equilibria,
   every boundary equilibrium `(0, M₁)` (`M₁ ≥ 0`) is Lyapunov stable, and no non-constant
   periodic orbit of `reducedField (table1Params b d 1)` remains in the nonnegative quadrant.
3. **Post-fold Region II for `3 / 22 < d ≤ table1BTD`** (`table1_postLP_le_BT_regionII`): for
   `3 / 22 < d ≤ table1BTD` and every `table1SaddleNodeBOfD d < b`, `upperEquil` is already locally
   asymptotically stable (`tr J < 0`, `det J > 0`) without crossing a Hopf curve.
4. **Global Hopf (`HB`) curve, Region I, and Region II for `table1BTD < d`**
   (`table1HopfMOfD`, `table1HopfBOfD`, `table1_2d_hopf_locus`, `table1_2d_regionI`,
   `table1_2d_regionII`): for every `table1BTD < d`, `traceCubic2D d` has a unique root
   `table1HopfMOfD d ∈ (table1SaddleNodeMOfD d, (22 * d - 3) / 3)` giving the unique Hopf curve
   `b = table1HopfBOfD d > table1SaddleNodeBOfD d` where `tr J = 0`, `det J > 0`, and
   `deriv (fun b ↦ tr J(b)) (table1HopfBOfD d) < 0`, separating Region I (`b_LP < b < b_HB`,
   both interior equilibria unstable alongside the Lyapunov-stable boundary branch) from Region II
   (`b > b_HB`, `upperEquil` locally asymptotically stable alongside the Lyapunov-stable boundary
   branch and unstable lower saddle).
5. **Consistency with the `d = 3` slice** (`table1SaddleNodeBOfD_three`, `table1HopfMOfD_three`,
   `table1HopfBOfD_three`) and continuity of `table1HopfMOfD` at `d = 3`.
-/

public section

namespace Papers.arxiv_2205_14982

open Filter Matrix Metric ODE Set Topology

/-! ### 1. Two-Parameter `(b, d)` Curve Definitions (`e = 1`) -/

/-- Macrophage concentration `M_LP(d) = √(22 d / 3) - 1` along the `e = 1` saddle-node (`LP`)
curve for `d > 3 / 22`. -/
@[expose] noncomputable def table1SaddleNodeMOfD (d : ℝ) : ℝ :=
  Real.sqrt (22 * d / 3) - 1

/-- Explicit defining formula for `table1SaddleNodeMOfD`. -/
theorem table1SaddleNodeMOfD_def (d : ℝ) :
    table1SaddleNodeMOfD d = Real.sqrt (22 * d / 3) - 1 := rfl

/-- Fold parameter `b_LP(d) = 5 / (12 (M_LP(d)) ^ 2)` along the `e = 1` saddle-node (`LP`)
curve for `d > 3 / 22`. -/
@[expose] noncomputable def table1SaddleNodeBOfD (d : ℝ) : ℝ :=
  5 / (12 * (table1SaddleNodeMOfD d) ^ 2)

/-- Explicit defining formula for `table1SaddleNodeBOfD`. -/
theorem table1SaddleNodeBOfD_def (d : ℝ) :
    table1SaddleNodeBOfD d = 5 / (12 * (table1SaddleNodeMOfD d) ^ 2) := rfl

/-- Parameterization `b(d, M) = 5 (M + 1) / (4 M (22 d - 3 (M + 1)))` of the `e = 1` interior
equilibrium manifold. -/
@[expose] noncomputable def table1EquilBOfD (d M : ℝ) : ℝ :=
  5 * (M + 1) / (4 * M * (22 * d - 3 * (M + 1)))

/-- Explicit defining formula for `table1EquilBOfD`. -/
theorem table1EquilBOfD_def (d M : ℝ) :
    table1EquilBOfD d M = 5 * (M + 1) / (4 * M * (22 * d - 3 * (M + 1))) := rfl

/-- Monocyte concentration `m(d, M) = 3 (M + 1) / (22 d - 3 (M + 1))` along the `e = 1` interior
equilibrium manifold. -/
@[expose] noncomputable def table1EquilMonocyteOfD (d M : ℝ) : ℝ :=
  3 * (M + 1) / (22 * d - 3 * (M + 1))

/-- Explicit defining formula for `table1EquilMonocyteOfD`. -/
theorem table1EquilMonocyteOfD_def (d M : ℝ) :
    table1EquilMonocyteOfD d M = 3 * (M + 1) / (22 * d - 3 * (M + 1)) := rfl

private lemma btCubic1_unique_pos :
    ∃ M : ℝ, 0 < M ∧ 132 * M ^ 3 - 15 * M - 125 = 0 ∧
      ∀ M' : ℝ, 0 < M' → 132 * M' ^ 3 - 15 * M' - 125 = 0 → M' = M := by
  let q : ℝ → ℝ := fun M ↦ 132 * M ^ 3 - 15 * M - 125
  have hcont : Continuous q := by
    rw [show q = fun M : ℝ ↦ 132 * M ^ 3 - 15 * M - 125 from rfl]; fun_prop
  obtain ⟨M, hM_mem, hzM⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2) hcont.continuousOn
    (by dsimp [q]; norm_num : (0 : ℝ) ∈ Icc (q 0) (q 2))
  have hM_pos : 0 < M := lt_of_le_of_ne hM_mem.1 fun h ↦ by
    rw [← h] at hzM; dsimp [q] at hzM; norm_num at hzM
  have hquad_pos : 15 < 132 * M ^ 2 := by
    have hz : 132 * M ^ 3 - 15 * M - 125 = 0 := hzM
    have h1 : 15 * M < 132 * M ^ 3 := by linarith
    exact lt_of_mul_lt_mul_right (by linarith : (15 : ℝ) * M < (132 * M ^ 2) * M) hM_pos.le
  refine ⟨M, hM_pos, hzM, fun M' hM' hzM' ↦ ?_⟩
  have hsub : q M' - q M = (M' - M) * (132 * (M' ^ 2 + M' * M + M ^ 2) - 15) := by
    dsimp [q]; ring
  rw [show q M' = 0 from hzM', show q M = 0 from hzM, sub_self, eq_comm, mul_eq_zero] at hsub
  rcases hsub with hMM | hfac
  · exact sub_eq_zero.mp hMM
  · exfalso; have hpos : 0 < 132 * (M' ^ 2 + M' * M) := by positivity
    linarith

/-- Bogdanov–Takens (`BT`) macrophage coordinate `M_BT(1) ∈ (1.02, 1.03)` for `e = 1`. -/
noncomputable def table1BTM : ℝ :=
  Classical.choose btCubic1_unique_pos

/-- Bogdanov–Takens (`BT`) intake threshold `d_BT = 3 (M_BT + 1) ^ 2 / 22 ∈ (0.55, 0.57)` for
`e = 1`. -/
@[expose] noncomputable def table1BTD : ℝ :=
  3 * (table1BTM + 1) ^ 2 / 22

/-- Explicit defining formula for `table1BTD`. -/
theorem table1BTD_def :
    table1BTD = 3 * (table1BTM + 1) ^ 2 / 22 := rfl

/-- Bogdanov–Takens (`BT`) ingestion threshold `b_BT = 5 / (12 M_BT ^ 2) ∈ (0.39, 0.41)` for
`e = 1`. -/
@[expose] noncomputable def table1BTB : ℝ :=
  5 / (12 * table1BTM ^ 2)

/-- Explicit defining formula for `table1BTB`. -/
theorem table1BTB_def :
    table1BTB = 5 / (12 * table1BTM ^ 2) := rfl

/-- Trace cubic numerator `2 M (22 d - 3 (M + 1)) ^ 2 - 5 d (3 M + 25)` governing the sign of
`J.trace` along the `e = 1` interior equilibrium manifold. -/
@[expose] def traceCubic2D (d M : ℝ) : ℝ :=
  2 * M * (22 * d - 3 * (M + 1)) ^ 2 - 5 * d * (3 * M + 25)

/-- Explicit defining formula for `traceCubic2D`. -/
theorem traceCubic2D_def (d M : ℝ) :
    traceCubic2D d M = 2 * M * (22 * d - 3 * (M + 1)) ^ 2 - 5 * d * (3 * M + 25) := rfl

/-- Equational unfolding of `traceCubic2D`. -/
@[simp, grind =] theorem traceCubic2D_apply (d M : ℝ) :
    traceCubic2D d M = 2 * M * (22 * d - 3 * (M + 1)) ^ 2 - 5 * d * (3 * M + 25) := rfl

/-! ### 2. Quadratic Identities and Basic `e = 1` Curve Properties -/

lemma table1BTM_bounds :
    table1BTM ∈ Ioo (102 / 100 : ℝ) (103 / 100 : ℝ) ∧
      table1BTD ∈ Ioo (55 / 100 : ℝ) (57 / 100 : ℝ) ∧
      table1BTB ∈ Ioo (39 / 100 : ℝ) (41 / 100 : ℝ) ∧
      132 * table1BTM ^ 3 - 15 * table1BTM - 125 = 0 ∧
      (∀ M' : ℝ, 0 < M' → 132 * M' ^ 3 - 15 * M' - 125 = 0 → M' = table1BTM) := by
  obtain ⟨hM_0, hz, huniq⟩ := Classical.choose_spec btCubic1_unique_pos
  change 0 < table1BTM at hM_0
  change 132 * table1BTM ^ 3 - 15 * table1BTM - 125 = 0 at hz
  have hM_lo : (102 / 100 : ℝ) < table1BTM := by
    by_contra hle; push Not at hle
    have hfac : (table1BTM - 102 / 100) *
        (132 * (table1BTM ^ 2 + (102 / 100) * table1BTM + (102 / 100) ^ 2) - 15) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith)
    linarith
  have hM_hi : table1BTM < (103 / 100 : ℝ) := by
    by_contra hle; push Not at hle
    have hfac : 0 ≤ (table1BTM - 103 / 100) *
        (132 * (table1BTM ^ 2 + (103 / 100) * table1BTM + (103 / 100) ^ 2) - 15) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  refine ⟨⟨hM_lo, hM_hi⟩, ?_, ?_, hz, huniq⟩
  · rw [table1BTD_def]; constructor <;> nlinarith
  · rw [table1BTB_def]
    exact ⟨by rw [lt_div_iff₀ (by positivity)]; nlinarith,
      by rw [div_lt_iff₀ (by positivity)]; nlinarith⟩

lemma three_div_22_lt_table1BTD : (3 / 22 : ℝ) < table1BTD := by
  linarith [table1BTM_bounds.2.1.1]

private lemma table1SaddleNodeMOfD_spec {d : ℝ} (hd : 3 / 22 < d) :
    0 < table1SaddleNodeMOfD d ∧
      3 * (table1SaddleNodeMOfD d + 1) ^ 2 = 22 * d ∧
      0 < table1SaddleNodeBOfD d ∧
      table1SaddleNodeMOfD d < (22 * d - 3) / 3 ∧
      22 * d - 3 * (table1SaddleNodeMOfD d + 1) =
        3 * table1SaddleNodeMOfD d * (table1SaddleNodeMOfD d + 1) := by
  have hgt1 : 1 < 22 * d / 3 := by linarith
  have hsq : Real.sqrt (22 * d / 3) ^ 2 = 22 * d / 3 := Real.sq_sqrt (by linarith)
  have hlt : 1 < Real.sqrt (22 * d / 3) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) hgt1
  have hu_pos : 0 < table1SaddleNodeMOfD d := by rw [table1SaddleNodeMOfD_def]; linarith
  have hu_sq : 3 * (table1SaddleNodeMOfD d + 1) ^ 2 = 22 * d := by
    rw [table1SaddleNodeMOfD_def, sub_add_cancel, hsq]; ring
  have hb_pos : 0 < table1SaddleNodeBOfD d := by
    rw [table1SaddleNodeBOfD_def]; positivity
  have hu_lt : table1SaddleNodeMOfD d < (22 * d - 3) / 3 := by
    nlinarith [sq_pos_of_pos hu_pos]
  have hW_eq : 22 * d - 3 * (table1SaddleNodeMOfD d + 1) =
      3 * table1SaddleNodeMOfD d * (table1SaddleNodeMOfD d + 1) := by
    linarith [hu_sq]
  exact ⟨hu_pos, hu_sq, hb_pos, hu_lt, hW_eq⟩

private lemma table1_2d_quad_coeffs (b d : ℝ) :
    let p := table1Params b d 1
    quadA p = (3 / 25) * b ∧
      quadB p = 1 / 20 - ((22 * d - 3) / 25) * b ∧
      quadC p = 1 / 20 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [quadA_eq]; simp; ring
  · rw [quadB_eq]; simp; ring
  · simp

private lemma table1_2d_quad_identity_gt {b d : ℝ} (hd : 3 / 22 < d) (M : ℝ) :
    let p := table1Params b d 1
    let u := table1SaddleNodeMOfD d
    25 * (quadA p * M ^ 2 + quadB p * M + quadC p) =
      3 * b * (M - u) ^ 2 + (5 / 4 - 3 * b * u ^ 2) * (M + 1) := by
  intro p u
  obtain ⟨_, hu_sq, _, _, _⟩ := table1SaddleNodeMOfD_spec hd
  obtain ⟨hA, hB, hC⟩ := table1_2d_quad_coeffs b d
  rw [hA, hB, hC]
  have hd_u : 22 * d - 3 = 3 * u ^ 2 + 6 * u := by linarith
  calc 25 * ((3 / 25) * b * M ^ 2 + (1 / 20 - (22 * d - 3) / 25 * b) * M + 1 / 20)
      = 3 * b * M ^ 2 - (22 * d - 3) * b * M + 5 / 4 * (M + 1) := by ring
    _ = 3 * b * M ^ 2 - (3 * u ^ 2 + 6 * u) * b * M + 5 / 4 * (M + 1) := by rw [hd_u]
    _ = 3 * b * (M - u) ^ 2 + (5 / 4 - 3 * b * u ^ 2) * (M + 1) := by ring

private lemma table1_2d_quad_pos_of_regionIII {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hIII : d ≤ 3 / 22 ∨ b < table1SaddleNodeBOfD d) {M : ℝ} (hM : 0 ≤ M) :
    0 < quadA (table1Params b d 1) * M ^ 2 +
      quadB (table1Params b d 1) * M + quadC (table1Params b d 1) := by
  rcases hIII with hd_le | hb_lt
  · obtain ⟨hA, hB, hC⟩ := table1_2d_quad_coeffs b d
    rw [hA, hB, hC]
    have h1 : 0 ≤ (3 / 25) * b * M ^ 2 := by positivity
    have h2 : 0 ≤ -((22 * d - 3) / 25 * b) * M := by
      have : 22 * d - 3 ≤ 0 := by linarith
      have h_eq : -((22 * d - 3) / 25 * b) = ((3 - 22 * d) / 25) * b := by ring
      rw [h_eq]
      exact mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by norm_num)) hb.le) hM
    linarith
  · by_cases hd_gt : 3 / 22 < d
    · obtain ⟨hu_pos, _, _, _, _⟩ := table1SaddleNodeMOfD_spec hd_gt
      have hid := table1_2d_quad_identity_gt (b := b) hd_gt M
      dsimp only at hid
      have h54 : 0 < 5 / 4 - 3 * b * table1SaddleNodeMOfD d ^ 2 := by
        rw [table1SaddleNodeBOfD_def] at hb_lt
        have hmul : b * (12 * table1SaddleNodeMOfD d ^ 2) < 5 :=
          (lt_div_iff₀ (by positivity)).mp hb_lt
        linarith
      have hterm1 : 0 ≤ 3 * b * (M - table1SaddleNodeMOfD d) ^ 2 := by positivity
      have hterm2 : 0 < (5 / 4 - 3 * b * table1SaddleNodeMOfD d ^ 2) * (M + 1) :=
        mul_pos h54 (by linarith)
      linarith
    · push Not at hd_gt
      obtain ⟨hA, hB, hC⟩ := table1_2d_quad_coeffs b d
      rw [hA, hB, hC]
      have h1 : 0 ≤ (3 / 25) * b * M ^ 2 := by positivity
      have h2 : 0 ≤ -((22 * d - 3) / 25 * b) * M := by
        have : 22 * d - 3 ≤ 0 := by linarith
        have h_eq : -((22 * d - 3) / 25 * b) = ((3 - 22 * d) / 25) * b := by ring
        rw [h_eq]
        exact mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by norm_num)) hb.le) hM
      linarith

private lemma table1_2d_quad_at_equil {b d M : ℝ}
    (hM0 : 0 < M) (hMtop : M < (22 * d - 3) / 3) :
    let p := table1Params b d 1
    quadA p * M ^ 2 + quadB p * M + quadC p =
      (3 / 25) * M * ((22 * d - 3) / 3 - M) * (table1EquilBOfD d M - b) := by
  intro p
  obtain ⟨hA, hB, hC⟩ := table1_2d_quad_coeffs b d
  have hW_pos : 0 < 22 * d - 3 * (M + 1) := by linarith
  dsimp only [p]
  rw [hA, hB, hC, table1EquilBOfD_def]
  field_simp [hM0.ne', hW_pos.ne']
  ring

private lemma table1EquilBOfD_sub {d M₁ M₂ : ℝ}
    (hM₁0 : 0 < M₁) (hM₁top : M₁ < (22 * d - 3) / 3)
    (hM₂0 : 0 < M₂) (hM₂top : M₂ < (22 * d - 3) / 3) :
    table1EquilBOfD d M₂ - table1EquilBOfD d M₁ =
      5 * (M₂ - M₁) * (3 * (M₁ + 1) * (M₂ + 1) - 22 * d) /
        (4 * M₁ * M₂ * (22 * d - 3 * (M₁ + 1)) * (22 * d - 3 * (M₂ + 1))) := by
  have hW₁ : 0 < 22 * d - 3 * (M₁ + 1) := by linarith
  have hW₂ : 0 < 22 * d - 3 * (M₂ + 1) := by linarith
  rw [table1EquilBOfD_def, table1EquilBOfD_def, div_sub_div _ _ (by positivity) (by positivity),
    div_eq_div_iff (by positivity) (by positivity)]
  ring

lemma strictAntiOn_table1EquilBOfD {d : ℝ} (hd : 3 / 22 < d) :
    StrictAntiOn (table1EquilBOfD d) (Ioc 0 (table1SaddleNodeMOfD d)) := by
  intro M₁ hM₁ M₂ hM₂ hlt
  obtain ⟨_, hu_sq, _, hu_lt, _⟩ := table1SaddleNodeMOfD_spec hd
  have hM₁0 : 0 < M₁ := hM₁.1
  have hM₂0 : 0 < M₂ := hM₂.1
  have hM₁top : M₁ < (22 * d - 3) / 3 := lt_of_le_of_lt hM₁.2 hu_lt
  have hM₂top : M₂ < (22 * d - 3) / 3 := lt_of_le_of_lt hM₂.2 hu_lt
  have hsub := table1EquilBOfD_sub hM₁0 hM₁top hM₂0 hM₂top
  have hnum_neg : 3 * (M₁ + 1) * (M₂ + 1) - 22 * d < 0 := by
    have h1 : M₁ + 1 < table1SaddleNodeMOfD d + 1 := by linarith [hlt, hM₂.2]
    have h2 : M₂ + 1 ≤ table1SaddleNodeMOfD d + 1 := by linarith [hM₂.2]
    have hmul1 : (M₁ + 1) * (M₂ + 1) < (table1SaddleNodeMOfD d + 1) * (M₂ + 1) :=
      mul_lt_mul_of_pos_right h1 (by linarith)
    have hmul2 : (table1SaddleNodeMOfD d + 1) * (M₂ + 1) ≤
        (table1SaddleNodeMOfD d + 1) ^ 2 := by nlinarith [hM₁0]
    linarith [hu_sq, hmul1, hmul2]
  have hden_pos : 0 < 4 * M₁ * M₂ * (22 * d - 3 * (M₁ + 1)) * (22 * d - 3 * (M₂ + 1)) := by
    have hW₁ : 0 < 22 * d - 3 * (M₁ + 1) := by linarith
    have hW₂ : 0 < 22 * d - 3 * (M₂ + 1) := by linarith
    positivity
  have hdiff_neg : table1EquilBOfD d M₂ - table1EquilBOfD d M₁ < 0 := by
    rw [hsub]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) hnum_neg) hden_pos
  linarith

lemma strictMonoOn_table1EquilBOfD {d : ℝ} (hd : 3 / 22 < d) :
    StrictMonoOn (table1EquilBOfD d) (Ico (table1SaddleNodeMOfD d) ((22 * d - 3) / 3)) := by
  intro M₁ hM₁ M₂ hM₂ hlt
  obtain ⟨hu_pos, hu_sq, _, _, _⟩ := table1SaddleNodeMOfD_spec hd
  have hM₁0 : 0 < M₁ := lt_of_lt_of_le hu_pos hM₁.1
  have hM₂0 : 0 < M₂ := lt_of_lt_of_le hu_pos hM₂.1
  have hsub := table1EquilBOfD_sub hM₁0 hM₁.2 hM₂0 hM₂.2
  have hnum_pos : 0 < 3 * (M₁ + 1) * (M₂ + 1) - 22 * d := by
    have h1 : table1SaddleNodeMOfD d + 1 ≤ M₁ + 1 := by linarith [hM₁.1]
    have h2 : table1SaddleNodeMOfD d + 1 < M₂ + 1 := by linarith
    nlinarith [hu_sq, hu_pos]
  have hden_pos : 0 < 4 * M₁ * M₂ * (22 * d - 3 * (M₁ + 1)) * (22 * d - 3 * (M₂ + 1)) := by
    have hW₁ : 0 < 22 * d - 3 * (M₁ + 1) := by linarith [hM₁.2]
    have hW₂ : 0 < 22 * d - 3 * (M₂ + 1) := by linarith [hM₂.2]
    positivity
  have hdiff_pos : 0 < table1EquilBOfD d M₂ - table1EquilBOfD d M₁ := by
    rw [hsub]
    exact div_pos (mul_pos (by linarith) hnum_pos) hden_pos
  linarith

lemma table1EquilBOfD_saddleNodeM {d : ℝ} (hd : 3 / 22 < d) :
    table1EquilBOfD d (table1SaddleNodeMOfD d) = table1SaddleNodeBOfD d := by
  obtain ⟨hu_pos, _, _, _, hW_eq⟩ := table1SaddleNodeMOfD_spec hd
  rw [table1EquilBOfD_def, table1SaddleNodeBOfD_def, hW_eq, div_eq_div_iff (by positivity)
    (by positivity)]
  ring

lemma table1EquilBOfD_eq_table1EquilB (M : ℝ) :
    table1EquilBOfD 3 M = table1EquilB M := by
  rw [table1EquilBOfD_def, table1EquilB_def]
  congr 1; ring

lemma table1EquilMonocyteOfD_eq_table1EquilMonocyte (M : ℝ) :
    table1EquilMonocyteOfD 3 M = table1EquilMonocyte M := by
  rw [table1EquilMonocyteOfD_def, table1EquilMonocyte_def,
    show (22 : ℝ) * 3 - 3 * (M + 1) = 3 * (21 - M) by ring,
    mul_div_mul_left _ _ (by norm_num)]

lemma table1SaddleNodeMOfD_three :
    table1SaddleNodeMOfD 3 = table1SaddleNodeM := by
  rw [table1SaddleNodeMOfD_def, table1SaddleNodeM_def]
  ring_nf

lemma table1SaddleNodeBOfD_three :
    table1SaddleNodeBOfD 3 = table1SaddleNodeB := by
  rw [table1SaddleNodeBOfD_def, table1SaddleNodeMOfD_three, table1SaddleNodeM_def,
    table1SaddleNodeB_eq]
  have hsq : Real.sqrt 22 ^ 2 = 22 := Real.sq_sqrt (by norm_num)
  have hne1 : -1 + Real.sqrt 22 ≠ 0 := by
    have : 1 < Real.sqrt 22 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hden_ne : 12 * (-1 + Real.sqrt 22) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hne1)
  rw [div_eq_div_iff hden_ne (by norm_num)]
  have hsub_sq : (-1 + Real.sqrt 22) ^ 2 = 23 - 2 * Real.sqrt 22 := by linear_combination hsq
  rw [hsub_sq]
  linear_combination 240 * hsq

/-! ### 3. Region III: Equilibrium Non-Existence and Periodic-Orbit Non-Existence -/

private lemma periodic_no_zero_of_neg_deriv_at_zero {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic g T) (hcont : Continuous g)
    (hneg : ∀ t : ℝ, g t = 0 → ∃ g' : ℝ, HasDerivAt g g' t ∧ g' < 0) :
    ∀ t : ℝ, g t ≠ 0 := by
  intro t₀ hz
  obtain ⟨g₀', hg₀', hg₀'_neg⟩ := hneg t₀ hz
  have hslope_lt : ∀ᶠ t in 𝓝[>] t₀, (g t - g t₀) / (t - t₀) < 0 := by
    have h1 := ((hasDerivAt_iff_tendsto_slope.mp hg₀').mono_left
      (nhdsWithin_mono t₀ fun _ (ht : _ ∈ Ioi t₀) ↦ ht.ne')).eventually (Iio_mem_nhds hg₀'_neg)
    simpa [slope_def_field] using h1
  have hnear : ∀ᶠ t in 𝓝[>] t₀, g t < 0 := by
    filter_upwards [hslope_lt, self_mem_nhdsWithin] with t ht_sl (ht_gt : t₀ < t)
    have hsub : 0 < t - t₀ := sub_pos.mpr ht_gt
    rw [hz, sub_zero, div_lt_iff₀ hsub, zero_mul] at ht_sl
    exact ht_sl
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hnear)
  let t_a : ℝ := t₀ + min (δ / 2) (T / 2)
  have hta_gt : t₀ < t_a := by dsimp [t_a]; linarith [lt_min (half_pos hδ_pos) (half_pos hT)]
  have hta_lt : t_a < t₀ + T := by dsimp [t_a]; linarith [min_le_right (δ / 2) (T / 2)]
  have hta_neg : g t_a < 0 := by
    refine hball ?_ hta_gt
    rw [Real.dist_eq, abs_lt]
    dsimp [t_a]
    constructor <;>
      linarith [min_le_left (δ / 2) (T / 2), lt_min (half_pos hδ_pos) (half_pos hT)]
  let S : Set ℝ := {t ∈ Icc t_a (t₀ + T) | 0 ≤ g t}
  have hS_ne : S.Nonempty := ⟨t₀ + T, ⟨hta_lt.le, le_rfl⟩, by rw [hper t₀, hz]⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hcont)
  have hS_bdd : BddBelow S := ⟨t_a, fun _ hx ↦ hx.1.1⟩
  let t₁ : ℝ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₁_gt : t_a < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h ↦ by
    have := ht₁_mem.2; rw [← h] at this; linarith
  have hlt_neg : ∀ t ∈ Ico t_a t₁, g t < 0 := fun t ht ↦ by
    by_contra hge; push Not at hge
    have ht_S : t ∈ S := ⟨⟨ht.1, ht.2.le.trans ht₁_mem.1.2⟩, hge⟩
    exact (csInf_le hS_bdd ht_S).not_gt ht.2
  have ht₁_le_zero : g t₁ ≤ 0 := by
    have hmem_nhds : t₁ ∈ closure (Ico t_a t₁) := by
      rw [closure_Ico ht₁_gt.ne]; exact ⟨ht₁_gt.le, le_rfl⟩
    have hsub : Ico t_a t₁ ⊆ g ⁻¹' Iic 0 := fun t ht ↦ (hlt_neg t ht).le
    exact (isClosed_Iic.preimage hcont).closure_subset_iff.mpr hsub hmem_nhds
  have ht₁_zero : g t₁ = 0 := le_antisymm ht₁_le_zero ht₁_mem.2
  obtain ⟨g₁', hg₁', hg₁'_neg⟩ := hneg t₁ ht₁_zero
  have hslope₁ : ∀ᶠ t in 𝓝[<] t₁, (g t - g t₁) / (t - t₁) < 0 := by
    have h1 := ((hasDerivAt_iff_tendsto_slope.mp hg₁').mono_left
      (nhdsWithin_mono t₁ fun _ (ht : _ ∈ Iio t₁) ↦ ht.ne)).eventually (Iio_mem_nhds hg₁'_neg)
    simpa [slope_def_field] using h1
  have hpos_left : ∀ᶠ t in 𝓝[<] t₁, 0 < g t := by
    filter_upwards [hslope₁, self_mem_nhdsWithin] with t ht_sl (ht_lt : t < t₁)
    have hsub_neg : t - t₁ < 0 := sub_neg.mpr ht_lt
    rw [ht₁_zero, sub_zero, div_lt_iff_of_neg hsub_neg, zero_mul] at ht_sl
    exact ht_sl
  have hmem_ico : ∀ᶠ t in 𝓝[<] t₁, t ∈ Ico t_a t₁ := Ico_mem_nhdsLT ht₁_gt
  obtain ⟨t, ht_pos, ht_ico⟩ := (hpos_left.and hmem_ico).exists
  exact absurd ht_pos (not_lt.mpr (hlt_neg t ht_ico).le)

/-- **Region III non-existence of non-constant periodic orbits**: for every `0 < b`, `0 < d` in
Region III (`d ≤ 3 / 22` or `b < table1SaddleNodeBOfD d`), every `T`-periodic solution `γ` (`0 < T`)
of `reducedField (table1Params b d 1)` staying in the nonnegative quadrant `{q | 0 ≤ q.1 ∧ 0 ≤ q.2}`
is constant (`∀ t, γ t = γ 0`); in particular no `Bifurcation.IsNonconstantPeriodicSol` exists. -/
theorem table1_regionIII_no_periodicSol {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hIII : d ≤ 3 / 22 ∨ b < table1SaddleNodeBOfD d) :
    (∀ {T : ℝ} {γ : ℝ → ℝ × ℝ}, 0 < T → Function.Periodic γ T →
      (∀ t : ℝ, 0 ≤ (γ t).1 ∧ 0 ≤ (γ t).2) →
      (∀ t : ℝ, HasDerivAt γ (reducedField (table1Params b d 1) (γ t)) t) →
      ∀ t : ℝ, γ t = γ 0) ∧
    ¬ ∃ (T : ℝ) (γ : ℝ → ℝ × ℝ), Bifurcation.IsNonconstantPeriodicSol
      (reducedField (table1Params b d 1)) {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} T γ := by
  have hp : (table1Params b d 1).IsPositive :=
    isPositive_table1Params hb hd (by norm_num)
  have hcore : ∀ {T : ℝ} {γ : ℝ → ℝ × ℝ}, 0 < T → Function.Periodic γ T →
      (∀ t : ℝ, 0 ≤ (γ t).1 ∧ 0 ≤ (γ t).2) →
      (∀ t : ℝ, HasDerivAt γ (reducedField (table1Params b d 1) (γ t)) t) →
      ∀ t : ℝ, γ t = γ 0 := by
    intro T γ hT hper hnonneg hsol
    let p := table1Params b d 1
    let φ : ℝ × ℝ → ℝ := fun q ↦ 22 * d * q.1 - 3 * (1 + q.1) * (q.2 + 1)
    let g : ℝ → ℝ := fun t ↦ φ (γ t)
    have hD_pos : ∀ t : ℝ, 0 < reducedDenom p (γ t).1 (γ t).2 := fun t ↦
      (nonneg_quadrant_subset_admissibleDom hp (hnonneg t)).2.2
    have hm_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ (γ s).1)
        (reducedField1 p (γ t).1 (γ t).2) t := fun t ↦
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hsol t)
    have hM_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ (γ s).2)
        (reducedField2 p (γ t).1 (γ t).2) t := fun t ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hsol t)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g
        ((22 * d - 3 * ((γ t).2 + 1)) * reducedField1 p (γ t).1 (γ t).2 -
          3 * (1 + (γ t).1) * reducedField2 p (γ t).1 (γ t).2) t := fun t ↦ by
      have h1 := ((hm_deriv t).const_mul (22 * d)).sub
        ((((hasDerivAt_const t (1 : ℝ)).add (hm_deriv t)).const_mul (3 : ℝ)).mul
          ((hM_deriv t).add (hasDerivAt_const t (1 : ℝ))))
      exact (h1.congr_deriv (by dsimp; ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ rfl)
    have hg_cont : Continuous g :=
      continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t).continuousAt
    have hg_per : Function.Periodic g T := fun t ↦ by simp [g, hper t]
    have hf1_eq : ∀ q : ℝ × ℝ, 0 ≤ q.1 → 0 ≤ q.2 →
        reducedField1 p q.1 q.2 =
          q.1 / (50 * reducedDenom p q.1 q.2) * φ q := fun q hq1 hq2 ↦ by
      have hD := nonneg_quadrant_subset_admissibleDom hp ⟨hq1, hq2⟩
      rw [reducedField1_eq_div_reducedDenom hD.1.ne' hD.2.1.ne']
      dsimp [φ]
      simp only [p, table1Params_d, table1Params_e, table1Params_f]
      have hD_pos' : 0 < (1 + q.1) * (q.2 + 1) + d * q.1 := by
        simpa [p, reducedDenom_apply] using hD.2.2
      field_simp [hD_pos'.ne']; ring
    have hf2_eq : ∀ q : ℝ × ℝ, 0 ≤ q.1 → 0 ≤ q.2 →
        reducedField2 p q.1 q.2 =
          q.1 / (20 * reducedDenom p q.1 q.2) *
            (reducedDenom p q.1 q.2 - 20 * b * d * q.2) := fun q hq1 hq2 ↦ by
      have hD := nonneg_quadrant_subset_admissibleDom hp ⟨hq1, hq2⟩
      rw [reducedField2_eq_div_reducedDenom hD.1.ne' hD.2.1.ne']
      have hD_ne : reducedDenom p q.1 q.2 ≠ 0 := hD.2.2.ne'
      dsimp only [p] at hD_ne ⊢
      simp only [table1Params_b, table1Params_c, table1Params_d]
      field_simp [hD_ne]
    have hg_neg_at_zero : ∀ t : ℝ, g t = 0 → ∃ g' : ℝ, HasDerivAt g g' t ∧ g' < 0 := by
      intro t hzt
      set m := (γ t).1
      set M := (γ t).2
      have hm0 : 0 ≤ m := (hnonneg t).1
      have hM0 : 0 ≤ M := (hnonneg t).2
      have hφ0 : 22 * d * m = 3 * (1 + m) * (M + 1) := by
        dsimp [g, φ] at hzt; linarith
      have hm_pos : 0 < m := by
        by_contra hle; push Not at hle
        have hm_z : m = 0 := le_antisymm hle hm0
        rw [hm_z] at hφ0
        linarith
      have hW_pos : 0 < 22 * d - 3 * (M + 1) := by
        have hmul : (22 * d - 3 * (M + 1)) * m = 3 * (M + 1) := by linarith
        have h3M : 0 < 3 * (M + 1) := by linarith
        nlinarith
      have hD_def : reducedDenom p m M = (1 + m) * (M + 1) + d * m := by
        rw [reducedDenom_apply]; simp [p]
      have hWD_eq : (22 * d - 3 * (M + 1)) * reducedDenom p m M = 25 * d * (M + 1) := by
        rw [hD_def]
        have hmul : (22 * d - 3 * (M + 1)) * m = 3 * (M + 1) := by linarith
        calc (22 * d - 3 * (M + 1)) * ((1 + m) * (M + 1) + d * m)
            = (22 * d - 3 * (M + 1)) * (M + 1) +
                ((22 * d - 3 * (M + 1)) * m) * (M + 1 + d) := by ring
          _ = (22 * d - 3 * (M + 1)) * (M + 1) + (3 * (M + 1)) * (M + 1 + d) := by rw [hmul]
          _ = 25 * d * (M + 1) := by ring
      have hquad_pos := table1_2d_quad_pos_of_regionIII hb hd hIII hM0
      obtain ⟨hA, hB, hC⟩ := table1_2d_quad_coeffs b d
      rw [hA, hB, hC] at hquad_pos
      have hD_sub_pos : 0 < reducedDenom p m M - 20 * b * d * M := by
        have hprod : (22 * d - 3 * (M + 1)) * (reducedDenom p m M - 20 * b * d * M) =
            500 * d * ((3 / 25) * b * M ^ 2 + (1 / 20 - (22 * d - 3) / 25 * b) * M + 1 / 20) := by
          calc (22 * d - 3 * (M + 1)) * (reducedDenom p m M - 20 * b * d * M)
              = (22 * d - 3 * (M + 1)) * reducedDenom p m M -
                  20 * b * d * M * (22 * d - 3 * (M + 1)) := by ring
            _ = 25 * d * (M + 1) - 20 * b * d * M * (22 * d - 3 * (M + 1)) := by rw [hWD_eq]
            _ = 500 * d * ((3 / 25) * b * M ^ 2 +
                  (1 / 20 - (22 * d - 3) / 25 * b) * M + 1 / 20) := by ring
        have hpos_prod : 0 < (22 * d - 3 * (M + 1)) * (reducedDenom p m M - 20 * b * d * M) := by
          rw [hprod]; positivity
        nlinarith
      have hf1_0 : reducedField1 p m M = 0 := by
        rw [hf1_eq (γ t) hm0 hM0]; change m / (50 * reducedDenom p m M) * g t = 0
        rw [hzt, mul_zero]
      have hf2_pos : 0 < reducedField2 p m M := by
        rw [hf2_eq (γ t) hm0 hM0]
        exact mul_pos (div_pos hm_pos (mul_pos (by norm_num) (hD_pos t))) hD_sub_pos
      refine ⟨_, hg_deriv t, ?_⟩
      change (22 * d - 3 * (M + 1)) * reducedField1 p m M - 3 * (1 + m) * reducedField2 p m M < 0
      rw [hf1_0, mul_zero, zero_sub]
      nlinarith
    have hg_ne : ∀ t : ℝ, g t ≠ 0 :=
      periodic_no_zero_of_neg_deriv_at_zero hT hg_per hg_cont hg_neg_at_zero
    have hsign_const : (∀ t : ℝ, 0 < g t) ∨ (∀ t : ℝ, g t < 0) := by
      rcases lt_or_gt_of_ne (hg_ne 0) with hneg0 | hpos0
      · right; intro t
        by_contra hge; push Not at hge
        have h0 : 0 ≤ g t := hge
        rcases le_total 0 t with ht0 | ht0
        · obtain ⟨c, _, hzc⟩ := intermediate_value_Icc ht0 hg_cont.continuousOn ⟨hneg0.le, h0⟩
          exact hg_ne c hzc
        · obtain ⟨c, _, hzc⟩ := intermediate_value_Icc' ht0 hg_cont.continuousOn ⟨hneg0.le, h0⟩
          exact hg_ne c hzc
      · left; intro t
        by_contra hle; push Not at hle
        rcases le_total 0 t with ht0 | ht0
        · obtain ⟨c, _, hzc⟩ := intermediate_value_Icc' ht0 hg_cont.continuousOn ⟨hle, hpos0.le⟩
          exact hg_ne c hzc
        · obtain ⟨c, _, hzc⟩ := intermediate_value_Icc ht0 hg_cont.continuousOn ⟨hle, hpos0.le⟩
          exact hg_ne c hzc
    rcases hsign_const with hg_pos | hg_neg
    · exfalso
      have hm_pos : ∀ t : ℝ, 0 < (γ t).1 := fun t ↦ by
        rcases lt_or_eq_of_le (hnonneg t).1 with hpos | hz
        · exact hpos
        · exfalso
          have hg_t := hg_pos t
          dsimp [g, φ] at hg_t
          rw [← hz] at hg_t
          linarith [(hnonneg t).2]
      have hm_strict : StrictMono (fun t ↦ (γ t).1) :=
        strictMono_of_deriv_pos fun t ↦ by
          rw [(hm_deriv t).deriv, hf1_eq (γ t) (hnonneg t).1 (hnonneg t).2]
          exact mul_pos (div_pos (hm_pos t) (mul_pos (by norm_num) (hD_pos t))) (hg_pos t)
      have hlt := hm_strict hT
      have heq : (γ T).1 = (γ 0).1 := by simpa using congrArg Prod.fst (hper 0)
      linarith
    · have hm_anti : Antitone (fun t ↦ (γ t).1) :=
        antitone_of_deriv_nonpos (fun t ↦ (hm_deriv t).differentiableAt) fun t ↦ by
          rw [(hm_deriv t).deriv, hf1_eq (γ t) (hnonneg t).1 (hnonneg t).2]
          exact mul_nonpos_of_nonneg_of_nonpos
            (div_nonneg (hnonneg t).1 (mul_nonneg (by norm_num) (hD_pos t).le)) (hg_neg t).le
      have hper_nat : ∀ (k : ℕ) (s : ℝ), γ (s + k * T) = γ s := fun k ↦ by
        induction k with
        | zero => intro s; simp
        | succ k ih =>
          intro s; rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, hper, ih]
      have hm_zero : ∀ t : ℝ, (γ t).1 = 0 := by
        have hm_const : ∀ t : ℝ, (γ t).1 = (γ 0).1 := fun t ↦ by
          obtain ⟨n, hn⟩ := exists_nat_ge (-t / T)
          obtain ⟨k, hk⟩ := exists_nat_ge (t / T)
          have h1 : 0 ≤ t + (n : ℝ) * T := by
            have := mul_le_mul_of_nonneg_right hn hT.le
            rw [div_mul_cancel₀ _ hT.ne'] at this; linarith
          have h2 : t ≤ (0 : ℝ) + (k : ℝ) * T := by
            have := mul_le_mul_of_nonneg_right hk hT.le
            rw [div_mul_cancel₀ _ hT.ne'] at this; linarith
          have ha1 : (γ (t + (n : ℝ) * T)).1 ≤ (γ 0).1 := hm_anti h1
          have ha2 : (γ (0 + (k : ℝ) * T)).1 ≤ (γ t).1 := hm_anti h2
          rw [hper_nat n t] at ha1
          rw [hper_nat k 0] at ha2
          linarith
        have hm'_zero : ∀ t : ℝ, reducedField1 p (γ t).1 (γ t).2 = 0 := fun t ↦ by
          have hconst : HasDerivAt (fun _ : ℝ ↦ (γ 0).1) 0 t := hasDerivAt_const t _
          have hsame : (fun s ↦ (γ s).1) = fun _ : ℝ ↦ (γ 0).1 := funext hm_const
          rw [← hsame] at hconst
          exact (hm_deriv t).unique hconst
        intro t
        have hz := hm'_zero t
        rw [hf1_eq (γ t) (hnonneg t).1 (hnonneg t).2, mul_eq_zero] at hz
        rcases hz with hdiv | hgz
        · rw [div_eq_zero_iff] at hdiv
          rcases hdiv with hm_z | hD_z
          · exact hm_z
          · exfalso; linarith [hD_pos t]
        · exact absurd hgz (hg_neg t).ne
      have hM_deriv_zero : ∀ t : ℝ, HasDerivAt (fun s ↦ (γ s).2) 0 t := fun t ↦ by
        have hd := hM_deriv t
        have hzero : reducedField2 p (γ t).1 (γ t).2 = 0 := by
          rw [hm_zero t, reducedField2_zero_left]
        rwa [hzero] at hd
      have hM_const : ∀ t : ℝ, (γ t).2 = (γ 0).2 :=
        fun t ↦ is_const_of_deriv_eq_zero (fun s ↦ (hM_deriv_zero s).differentiableAt)
          (fun s ↦ (hM_deriv_zero s).deriv) t 0
      intro t
      exact Prod.ext (by rw [hm_zero t, hm_zero 0]) (hM_const t)
  refine ⟨@hcore, ?_⟩
  rintro ⟨T, γ, hsol⟩
  obtain ⟨t₁, t₂, hne⟩ := hsol.exists_ne
  have h1 := hcore hsol.period_pos hsol.periodic hsol.mem hsol.hasDerivAt t₁
  have h2 := hcore hsol.period_pos hsol.periodic hsol.mem hsol.hasDerivAt t₂
  exact hne (h1.trans h2.symm)

/-- **Region III complete characterization in `(b, d)` (`e = 1`)**: for every `0 < b`, `0 < d` with
`d ≤ 3 / 22` or `b < table1SaddleNodeBOfD d`, there are no positive interior equilibria, every
boundary equilibrium `(0, M₁)` (`M₁ ≥ 0`) is Lyapunov stable, and no non-constant periodic orbit
stays in `{q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}`. -/
theorem table1_regionIII_2d {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hIII : d ≤ 3 / 22 ∨ b < table1SaddleNodeBOfD d) :
    (∀ m M : ℝ, 0 < m → 0 < M → reducedField (table1Params b d 1) (m, M) ≠ (0, 0)) ∧
      (∀ M₁ ≥ 0, ODE.IsLyapunovStable (reducedField (table1Params b d 1)) (0, M₁)) ∧
      ¬ ∃ (T : ℝ) (γ : ℝ → ℝ × ℝ), Bifurcation.IsNonconstantPeriodicSol
        (reducedField (table1Params b d 1)) {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} T γ := by
  have hp : (table1Params b d 1).IsPositive := isPositive_table1Params hb hd (by norm_num)
  refine ⟨fun m M hm hM heq ↦ ?_, fun M₁ hM₁ ↦ ?_, (table1_regionIII_no_periodicSol hb hd hIII).2⟩
  · have hdom : (m, M) ∈ admissibleDom (table1Params b d 1) :=
      nonneg_quadrant_subset_admissibleDom hp ⟨hm.le, hM.le⟩
    have hiff := (reducedField_eq_zero_iff hp hdom).mp heq
    rcases hiff with hm0 | ⟨_, hq⟩
    · linarith
    · linarith [table1_2d_quad_pos_of_regionIII hb hd hIII hM.le]
  · exact isLyapunovStable_boundaryEquil hp.f_pos (by rw [table1Params_e]; linarith)
      hp.one_add_σ_pos (add_pos hp.ε_pos hp.c_pos)

/-! ### 4. Post-Fold Equilibria, `d ≤ d_BT` Region II, and `d > d_BT` Hopf Curve -/

/-- **Post-fold two-parameter `(b, d)` interior equilibria (`d > 3 / 22`, `b > b_LP(d)`)**: for
every `3 / 22 < d` and `table1SaddleNodeBOfD d < b`, `lowerEquil p` and `upperEquil p` lie
strictly in `(0, ∞) × (0, ∞)` with `0 < lowerEquilM p < M_LP(d) < upperEquilM p < (22 d - 3) / 3`,
have `det < 0` at `lowerEquil` and `0 < det` at `upperEquil`, and satisfy
`J.trace = 3 * traceCubic2D d M / (2500 * d * M * (22 * d - 3 * (M + 1)))`. -/
theorem table1_2d_two_equil_of_gt_saddleNodeB {b d : ℝ} (hd : 3 / 22 < d)
    (hb : table1SaddleNodeBOfD d < b) :
    let p := table1Params b d 1
    let u := table1SaddleNodeMOfD d
    let Mtop := (22 * d - 3) / 3
    0 < b ∧ p.IsPositive ∧ quadB p < 0 ∧ 0 < quadDisc p ∧
      lowerEquilM p ∈ Ioo 0 u ∧ upperEquilM p ∈ Ioo u Mtop ∧
      table1EquilBOfD d (lowerEquilM p) = b ∧ table1EquilBOfD d (upperEquilM p) = b ∧
      lowerEquil p = (table1EquilMonocyteOfD d (lowerEquilM p), lowerEquilM p) ∧
      upperEquil p = (table1EquilMonocyteOfD d (upperEquilM p), upperEquilM p) ∧
      0 < (lowerEquil p).1 ∧ 0 < (lowerEquil p).2 ∧
      0 < (upperEquil p).1 ∧ 0 < (upperEquil p).2 ∧
      reducedField p (lowerEquil p) = (0, 0) ∧ reducedField p (upperEquil p) = (0, 0) ∧
      (reducedJacobian p (lowerEquil p).1 (lowerEquil p).2).det < 0 ∧
      0 < (reducedJacobian p (upperEquil p).1 (upperEquil p).2).det ∧
      (reducedJacobian p (upperEquil p).1 (upperEquil p).2).trace =
        3 * traceCubic2D d (upperEquilM p) /
          (2500 * d * upperEquilM p * (22 * d - 3 * (upperEquilM p + 1))) := by
  intro p u Mtop
  obtain ⟨hu_pos, hu_sq, hb_LP_pos, hu_lt, _⟩ := table1SaddleNodeMOfD_spec hd
  have hb_pos : 0 < b := hb_LP_pos.trans hb
  have hd_pos : 0 < d := by linarith
  have hp : p.IsPositive := isPositive_table1Params hb_pos hd_pos (by norm_num)
  obtain ⟨hA, hB, hC⟩ := table1_2d_quad_coeffs b d
  have hA_pos : 0 < quadA p := by rw [hA]; positivity
  have hC_pos : 0 < quadC p := by rw [hC]; norm_num
  have h54_neg : 5 / 4 - 3 * b * u ^ 2 < 0 := by
    rw [table1SaddleNodeBOfD_def] at hb
    have hmul : 5 < b * (12 * table1SaddleNodeMOfD d ^ 2) := (div_lt_iff₀ (by positivity)).mp hb
    dsimp only [u]; linarith
  have h_u_neg : quadA p * u ^ 2 + quadB p * u + quadC p < 0 := by
    have hid := table1_2d_quad_identity_gt (b := b) hd u
    dsimp only [p, u] at hid ⊢
    rw [sub_self, zero_pow (by norm_num), mul_zero, zero_add] at hid
    have : 25 * (quadA p * u ^ 2 + quadB p * u + quadC p) < 0 := by
      rw [hid]; exact mul_neg_of_neg_of_pos h54_neg (by linarith)
    linarith
  have hB_neg : quadB p < 0 := by
    have : quadB p * u < -(quadA p * u ^ 2 + quadC p) := by linarith
    have : quadB p * u < 0 := by nlinarith [sq_nonneg u]
    nlinarith
  have hdisc_eq_u : quadDisc p = (2 * quadA p * u + quadB p) ^ 2 -
      4 * quadA p * (quadA p * u ^ 2 + quadB p * u + quadC p) := by
    rw [quadDisc_def]; ring
  have hdisc_pos : 0 < quadDisc p := by
    rw [hdisc_eq_u]
    have h1 : 0 ≤ (2 * quadA p * u + quadB p) ^ 2 := sq_nonneg _
    have h2 : 0 < -4 * quadA p * (quadA p * u ^ 2 + quadB p * u + quadC p) := by nlinarith
    linarith
  have hsq_lt_disc : (2 * quadA p * u + quadB p) ^ 2 < quadDisc p := by nlinarith [hdisc_eq_u]
  have habs_u : |2 * quadA p * u + quadB p| < Real.sqrt (quadDisc p) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt_disc
  obtain ⟨hlow_u_neg, hu_hi_pos⟩ := abs_lt.mp habs_u
  have hsqrt_lt_negB : Real.sqrt (quadDisc p) < -quadB p := by
    have hsq : quadDisc p < (-quadB p) ^ 2 := by rw [quadDisc_def]; nlinarith
    rw [← Real.sqrt_sq (by linarith : 0 ≤ -quadB p)]
    exact Real.sqrt_lt_sqrt hdisc_pos.le hsq
  have hlow_pos : 0 < lowerEquilM p := by
    rw [lowerEquilM_def]; exact div_pos (by linarith) (by linarith)
  have hlow_lt_u : lowerEquilM p < u := by
    rw [lowerEquilM_def, div_lt_iff₀ (by linarith)]; linarith
  have hu_lt_hi : u < upperEquilM p := by
    rw [upperEquilM_def, lt_div_iff₀ (by linarith)]; linarith
  have h_top_pos : 0 < quadA p * Mtop ^ 2 + quadB p * Mtop + quadC p := by
    rw [hA, hB, hC]
    have hMtop_eq : 3 * Mtop = 22 * d - 3 := by dsimp [Mtop]; ring
    have : 25 * ((3 / 25) * b * Mtop ^ 2 + (1 / 20 - (22 * d - 3) / 25 * b) * Mtop + 1 / 20) =
        5 / 4 * (Mtop + 1) := by
      calc 25 * ((3 / 25) * b * Mtop ^ 2 + (1 / 20 - (22 * d - 3) / 25 * b) * Mtop + 1 / 20)
          = b * Mtop * (3 * Mtop - (22 * d - 3)) + 5 / 4 * (Mtop + 1) := by ring
        _ = 5 / 4 * (Mtop + 1) := by rw [hMtop_eq, sub_self, mul_zero, zero_add]
    have hMtop_pos : 0 < Mtop := hu_pos.trans hu_lt
    linarith
  have hlin_top_pos : 0 < 2 * quadA p * Mtop + quadB p := by
    rw [hA, hB]
    have hMtop_eq : 3 * Mtop = 22 * d - 3 := by dsimp [Mtop]; ring
    have hlin_eq : 25 * (2 * ((3 / 25) * b) * Mtop + (1 / 20 - (22 * d - 3) / 25 * b)) =
        b * (3 * Mtop) + 5 / 4 := by
      calc 25 * (2 * ((3 / 25) * b) * Mtop + (1 / 20 - (22 * d - 3) / 25 * b))
          = b * (3 * Mtop) + b * (3 * Mtop - (22 * d - 3)) + 5 / 4 := by ring
        _ = b * (3 * Mtop) + 5 / 4 := by rw [hMtop_eq, sub_self, mul_zero, add_zero]
    have hMtop_pos : 0 < Mtop := hu_pos.trans hu_lt
    have hbm_pos : 0 < b * (3 * Mtop) := by positivity
    linarith
  have hdisc_lt_top : quadDisc p < (2 * quadA p * Mtop + quadB p) ^ 2 := by
    rw [quadDisc_def]; nlinarith
  have hhi_lt_top : upperEquilM p < Mtop := by
    rw [upperEquilM_def, div_lt_iff₀ (by linarith)]
    have hsqrt_top : Real.sqrt (quadDisc p) < 2 * quadA p * Mtop + quadB p := by
      rw [← Real.sqrt_sq hlin_top_pos.le]; exact Real.sqrt_lt_sqrt hdisc_pos.le hdisc_lt_top
    linarith
  have hlow_quad : quadA p * lowerEquilM p ^ 2 + quadB p * lowerEquilM p + quadC p = 0 := by
    rw [lowerEquilM_def]
    set s := Real.sqrt (quadDisc p)
    have hs2 : s ^ 2 = quadB p ^ 2 - 4 * quadA p * quadC p := by
      dsimp [s]; rw [Real.sq_sqrt hdisc_pos.le, quadDisc_def, ← quadC_apply]
    field_simp [hA_pos.ne']; linear_combination hs2
  have hhi_quad : quadA p * upperEquilM p ^ 2 + quadB p * upperEquilM p + quadC p = 0 := by
    rw [upperEquilM_def]
    set s := Real.sqrt (quadDisc p)
    have hs2 : s ^ 2 = quadB p ^ 2 - 4 * quadA p * quadC p := by
      dsimp [s]; rw [Real.sq_sqrt hdisc_pos.le, quadDisc_def, ← quadC_apply]
    field_simp [hA_pos.ne']; linear_combination hs2
  have hlow_top : lowerEquilM p < Mtop := hlow_lt_u.trans hu_lt
  have hlow_b : table1EquilBOfD d (lowerEquilM p) = b := by
    have hq := table1_2d_quad_at_equil (b := b) hlow_pos hlow_top
    dsimp only [p] at hq
    rw [hlow_quad, eq_comm, mul_eq_zero] at hq
    rcases hq with h0 | hsub
    · exfalso
      have hpos_lhs : 0 < 3 / 25 * lowerEquilM (table1Params b d 1) *
          ((22 * d - 3) / 3 - lowerEquilM (table1Params b d 1)) := by
        dsimp only [p, Mtop] at hlow_pos hlow_top
        exact mul_pos (mul_pos (by norm_num) hlow_pos) (sub_pos.mpr hlow_top)
      exact absurd h0 hpos_lhs.ne'
    · exact sub_eq_zero.mp hsub
  have hhi_b : table1EquilBOfD d (upperEquilM p) = b := by
    have hq := table1_2d_quad_at_equil (b := b) (hu_pos.trans hu_lt_hi) hhi_lt_top
    dsimp only [p] at hq
    rw [hhi_quad, eq_comm, mul_eq_zero] at hq
    rcases hq with h0 | hsub
    · exfalso
      have hpos_lhs : 0 < 3 / 25 * upperEquilM (table1Params b d 1) *
          ((22 * d - 3) / 3 - upperEquilM (table1Params b d 1)) := by
        dsimp only [p, Mtop] at hu_pos hu_lt_hi hhi_lt_top
        exact mul_pos (mul_pos (by norm_num) (hu_pos.trans hu_lt_hi)) (sub_pos.mpr hhi_lt_top)
      exact absurd h0 hpos_lhs.ne'
    · exact sub_eq_zero.mp hsub
  have hlow_spec := lowerEquil_pos_and_isEquil hp hB_neg hdisc_pos.le
  have hhi_spec := upperEquil_pos_and_isEquil hp hB_neg hdisc_pos.le
  have hlow_det := reducedJacobian_det_lowerEquil_neg hp hB_neg hdisc_pos
  have hhi_det := reducedJacobian_det_upperEquil_pos hp hB_neg hdisc_pos
  have hW_low : 0 < 22 * d - 3 * (lowerEquilM p + 1) := by dsimp [Mtop] at hlow_top; linarith
  have hW_hi : 0 < 22 * d - 3 * (upperEquilM p + 1) := by dsimp [Mtop] at hhi_lt_top; linarith
  have hm_eq_of : ∀ M : ℝ, 0 < M → 0 < 22 * d - 3 * (M + 1) → table1EquilBOfD d M = b →
      interiorMonocyte p M = table1EquilMonocyteOfD d M := by
    intro M hM0 hW hMb
    rw [interiorMonocyte_def, table1EquilMonocyteOfD_def]
    simp only [p, table1Params_b, table1Params_c, table1Params_e, table1Params_f, table1Params_d]
    rw [← hMb, table1EquilBOfD_def]
    set W := 22 * d - 3 * (M + 1)
    have hW0 : W ≠ 0 := hW.ne'
    have hden1 : (1 / 20 : ℝ) * (M * 1 + d + 1) ≠ 0 := by linarith
    field_simp [hden1, hM0.ne', hW0]
    dsimp only [W]
    ring
  have hlow_m_eq : interiorMonocyte p (lowerEquilM p) = table1EquilMonocyteOfD d (lowerEquilM p) :=
    hm_eq_of (lowerEquilM p) hlow_pos hW_low hlow_b
  have hhi_m_eq : interiorMonocyte p (upperEquilM p) = table1EquilMonocyteOfD d (upperEquilM p) :=
    hm_eq_of (upperEquilM p) (hu_pos.trans hu_lt_hi) hW_hi hhi_b
  have hgen := table1_gen_jac hd_pos (by norm_num : (0 : ℝ) < 1) (hu_pos.trans hu_lt_hi)
    (by simpa using hW_hi)
  dsimp only at hgen
  have hgen_tr := hgen.2.2.2.2.2.2.2.2.2.2.1
  have hb_gen_eq :
      5 * (upperEquilM p * 1 + 1) /
        (4 * upperEquilM p * (22 * d - 3 * (upperEquilM p * 1 + 1))) = b := by
    simpa [table1EquilBOfD_def] using hhi_b
  have hm_gen_eq : 3 * (upperEquilM p * 1 + 1) / (22 * d - 3 * (upperEquilM p * 1 + 1)) =
      table1EquilMonocyteOfD d (upperEquilM p) := by
    rw [table1EquilMonocyteOfD_def, mul_one]
  rw [hb_gen_eq, hm_gen_eq] at hgen_tr
  refine ⟨hb_pos, hp, hB_neg, hdisc_pos, ⟨hlow_pos, hlow_lt_u⟩, ⟨hu_lt_hi, hhi_lt_top⟩,
    hlow_b, hhi_b, ?_, ?_, hlow_spec.1, hlow_spec.2.1, hhi_spec.1, hhi_spec.2.1,
    hlow_spec.2.2.2.1, hhi_spec.2.2.2.1, hlow_det, hhi_det, ?_⟩
  · rw [lowerEquil_def, hlow_m_eq]
  · rw [upperEquil_def, hhi_m_eq]
  · rw [upperEquil_def, hhi_m_eq, traceCubic2D_apply]
    simpa only [mul_one, show (3 : ℝ) * upperEquilM p + 25 = 3 * (upperEquilM p + 1) + 22 by ring]
      using hgen_tr

private lemma traceCubic2D_at_saddleNodeM {d : ℝ} (hd : 3 / 22 < d) :
    traceCubic2D d (table1SaddleNodeMOfD d) =
      (3 * (table1SaddleNodeMOfD d + 1) ^ 2 / 22) *
        (132 * table1SaddleNodeMOfD d ^ 3 - 15 * table1SaddleNodeMOfD d - 125) := by
  obtain ⟨_, hu_sq, _, _, hW_eq⟩ := table1SaddleNodeMOfD_spec hd
  set u := table1SaddleNodeMOfD d
  rw [traceCubic2D_apply, hW_eq]
  have hd_eq : d = 3 * (u + 1) ^ 2 / 22 := by linarith [hu_sq]
  rw [hd_eq]
  ring

private lemma btCubic1_pos_of_gt {M : ℝ} (hM : table1BTM < M) :
    0 < 132 * M ^ 3 - 15 * M - 125 := by
  obtain ⟨hbt_mem, _, _, hz_bt, _⟩ := table1BTM_bounds
  have hsub : 132 * M ^ 3 - 15 * M - 125 - (132 * table1BTM ^ 3 - 15 * table1BTM - 125) =
      (M - table1BTM) * (132 * (M ^ 2 + M * table1BTM + table1BTM ^ 2) - 15) := by ring
  rw [hz_bt, sub_zero] at hsub
  have hquad : 0 < 132 * (M ^ 2 + M * table1BTM + table1BTM ^ 2) - 15 := by
    have : 1 < table1BTM := by linarith [hbt_mem.1]
    nlinarith
  rw [hsub]; exact mul_pos (sub_pos.mpr hM) hquad

private lemma btCubic1_nonpos_of_le {M : ℝ} (hM0 : 0 < M) (hM : M ≤ table1BTM) :
    132 * M ^ 3 - 15 * M - 125 ≤ 0 := by
  obtain ⟨hbt_mem, _, _, hz_bt, _⟩ := table1BTM_bounds
  have hsub : 132 * M ^ 3 - 15 * M - 125 - (132 * table1BTM ^ 3 - 15 * table1BTM - 125) =
      (M - table1BTM) * (132 * (M ^ 2 + M * table1BTM + table1BTM ^ 2) - 15) := by ring
  rw [hz_bt, sub_zero] at hsub
  have hquad : 0 < 132 * (M ^ 2 + M * table1BTM + table1BTM ^ 2) - 15 := by
    have : 1 < table1BTM := by linarith [hbt_mem.1]
    nlinarith
  rw [hsub]; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hM) hquad.le

private lemma traceCubic2D_deriv_neg_helper {d u Mtop x : ℝ} (hu_pos : 0 < u)
    (hu_lt : u < 103 / 100) (hu_sq : 3 * (u + 1) ^ 2 = 22 * d)
    (hMtop_eq : Mtop = u * (u + 2)) (hx_u : u ≤ x) (hx_top : x ≤ Mtop) :
    18 * (Mtop - x) * (Mtop - 3 * x) - 15 * d < 0 := by
  by_cases hx3 : Mtop / 3 ≤ x
  · have h1 : 0 ≤ Mtop - x := sub_nonneg.mpr hx_top
    have h2 : Mtop - 3 * x ≤ 0 := by linarith
    have h3 : 18 * (Mtop - x) * (Mtop - 3 * x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) h1) h2
    have hd_pos : 0 < d := by nlinarith
    linarith
  · push Not at hx3
    have h2 : 0 < Mtop - 3 * x := by linarith
    have hprod_le : 18 * (Mtop - x) * (Mtop - 3 * x) ≤ 18 * (Mtop - u) * (Mtop - 3 * u) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) (by linarith) h2.le
        (mul_nonneg (by norm_num) (by linarith))
    have hval_eq : 18 * (Mtop - u) * (Mtop - 3 * u) = 18 * u ^ 2 * (u ^ 2 - 1) := by
      rw [hMtop_eq]; ring
    have h0_lt_Mu : 0 ≤ Mtop - 3 * u := by linarith
    have hu_1 : 1 ≤ u := by
      have : 0 ≤ u * (u - 1) := by rw [hMtop_eq] at h0_lt_Mu; linarith
      by_contra hlt1; push Not at hlt1; nlinarith
    have hu_sq_lt : u ^ 2 < (103 / 100) ^ 2 := by nlinarith
    have hupper : 18 * u ^ 2 * (u ^ 2 - 1) < 2 := by nlinarith
    have h15d : 8 < 15 * d := by nlinarith
    linarith

/-- **Post-fold Region II for `3 / 22 < d ≤ table1BTD`**: for every `3 / 22 < d ≤ table1BTD` and
every `table1SaddleNodeBOfD d < b`, `upperEquil (table1Params b d 1)` is already locally
asymptotically stable (`tr J < 0`, `det J > 0`), `lowerEquil` is an unstable saddle, and `(0, M₁)`
is Lyapunov stable. -/
theorem table1_postLP_le_BT_regionII {b d : ℝ} (hd : 3 / 22 < d) (hd_le : d ≤ table1BTD)
    (hb : table1SaddleNodeBOfD d < b) :
    let p := table1Params b d 1
    ODE.IsLocallyAsymptoticallyStable (reducedField p) (upperEquil p) ∧
      ¬ ODE.IsLyapunovStable (reducedField p) (lowerEquil p) ∧
      ∀ M₁ ≥ 0, ODE.IsLyapunovStable (reducedField p) (0, M₁) := by
  intro p
  obtain ⟨hb_pos, hp, hB_neg, hdisc_pos, _, hhi_mem, _, _, _, _, _, _, hhi_m, hhi_M,
    _, hhi_eq, _, _, htr_eq⟩ := table1_2d_two_equil_of_gt_saddleNodeB hd hb
  obtain ⟨hu_pos, hu_sq, _, hu_lt, _⟩ := table1SaddleNodeMOfD_spec hd
  obtain ⟨hbt_mem, _, _, _, _⟩ := table1BTM_bounds
  have hu_le_bt : table1SaddleNodeMOfD d ≤ table1BTM := by
    have h1 : 3 * (table1SaddleNodeMOfD d + 1) ^ 2 ≤ 3 * (table1BTM + 1) ^ 2 := by
      rw [hu_sq]; rw [table1BTD_def] at hd_le; linarith
    have hdiff : (table1SaddleNodeMOfD d - table1BTM) *
        (table1SaddleNodeMOfD d + table1BTM + 2) ≤ 0 := by nlinarith
    have hsum_pos : 0 < table1SaddleNodeMOfD d + table1BTM + 2 := by linarith [hu_pos, hbt_mem.1]
    nlinarith
  have hPu_nonpos : traceCubic2D d (table1SaddleNodeMOfD d) ≤ 0 := by
    rw [traceCubic2D_at_saddleNodeM hd]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (btCubic1_nonpos_of_le hu_pos hu_le_bt)
  let u := table1SaddleNodeMOfD d
  let Mtop := (22 * d - 3) / 3
  let M := upperEquilM p
  have hM_gt_u : u < M := hhi_mem.1
  have hM_lt_top : M < Mtop := hhi_mem.2
  have hMtop_eq : Mtop = u * (u + 2) := by dsimp [Mtop, u]; linarith [hu_sq]
  let P' : ℝ → ℝ := fun x ↦ 18 * (Mtop - x) * (Mtop - 3 * x) - 15 * d
  have hP_hasDeriv : ∀ x : ℝ, HasDerivAt (traceCubic2D d) (P' x) x := fun x ↦ by
    have hsq : HasDerivAt (fun t : ℝ ↦ (22 * d - 3 * (t + 1)) ^ 2)
        (-6 * (22 * d - 3 * (x + 1))) x :=
      (((((hasDerivAt_id' x).add_const 1).const_mul 3).const_sub (22 * d)).pow 2).congr_deriv
        (by norm_num; ring)
    have hlin := ((hasDerivAt_id' x).const_mul 2).mul hsq
    have hsub := (((hasDerivAt_id' x).const_mul 3).add_const 25).const_mul (5 * d)
    have hfull : HasDerivAt (fun t ↦ 2 * t * (22 * d - 3 * (t + 1)) ^ 2 - 5 * d * (3 * t + 25))
        (2 * 1 * (22 * d - 3 * (x + 1)) ^ 2 + 2 * x * (-6 * (22 * d - 3 * (x + 1))) -
          5 * d * (3 * 1)) x :=
      hlin.sub hsub
    exact hfull.congr_deriv (by dsimp [P', Mtop]; ring)
  have hP_anti : StrictAntiOn (traceCubic2D d) (Icc u Mtop) :=
    strictAntiOn_of_deriv_neg (convex_Icc u Mtop)
      (fun x _ ↦ (hP_hasDeriv x).continuousAt.continuousWithinAt)
      fun x hx ↦ by
        rw [interior_Icc] at hx
        rw [(hP_hasDeriv x).deriv]
        exact traceCubic2D_deriv_neg_helper hu_pos (lt_of_le_of_lt hu_le_bt hbt_mem.2) hu_sq
          hMtop_eq hx.1.le hx.2.le
  have hPM_neg : traceCubic2D d M < 0 :=
    (hP_anti ⟨le_rfl, hu_lt.le⟩ ⟨hM_gt_u.le, hM_lt_top.le⟩ hM_gt_u).trans_le hPu_nonpos
  have htr_neg : (reducedJacobian p (upperEquil p).1 (upperEquil p).2).trace < 0 := by
    rw [htr_eq]
    have hden : 0 < 2500 * d * M * (22 * d - 3 * (M + 1)) := by
      have hM_pos : 0 < M := hhi_M
      have hW_pos : 0 < 22 * d - 3 * (M + 1) := by dsimp [Mtop] at hM_lt_top; linarith
      positivity
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hPM_neg) hden
  refine ⟨isLocallyAsymptoticallyStable_upperEquil_of_trace_neg hp hB_neg hdisc_pos htr_neg,
    not_isLyapunovStable_lowerEquil hp hB_neg hdisc_pos,
    fun M₁ hM₁ ↦ isLyapunovStable_boundaryEquil hp.f_pos (by rw [table1Params_e]; linarith)
      hp.one_add_σ_pos (add_pos hp.ε_pos hp.c_pos)⟩

private lemma traceCubic2D_factorization {d : ℝ} (hd : table1BTD < d) :
    let u := table1SaddleNodeMOfD d
    let Mtop := (22 * d - 3) / 3
    ∃ r₁ r₂ r₃ : ℝ,
      r₁ ∈ Ioo 0 u ∧ r₂ ∈ Ioo u Mtop ∧ r₃ ∈ Ioo Mtop (2 * Mtop + 10 * d + 20) ∧
      traceCubic2D d r₁ = 0 ∧ traceCubic2D d r₂ = 0 ∧ traceCubic2D d r₃ = 0 ∧
      ∀ M : ℝ, traceCubic2D d M = 18 * (M - r₁) * (M - r₂) * (M - r₃) := by
  intro u Mtop
  have hd_gt : 3 / 22 < d := three_div_22_lt_table1BTD.trans hd
  obtain ⟨hu_pos, hu_sq, _, hu_lt, _⟩ := table1SaddleNodeMOfD_spec hd_gt
  obtain ⟨hbt_mem, _, _, _, _⟩ := table1BTM_bounds
  have hu_gt_bt : table1BTM < u := by
    have h1 : 3 * (table1BTM + 1) ^ 2 < 3 * (u + 1) ^ 2 := by
      rw [hu_sq]; rw [table1BTD_def] at hd; linarith
    have hdiff : 0 < (u - table1BTM) * (u + table1BTM + 2) := by nlinarith
    have hsum_pos : 0 < u + table1BTM + 2 := by linarith [hu_pos, hbt_mem.1]
    nlinarith
  have hd_pos : 0 < d := by linarith
  have hMtop_pos : 0 < Mtop := hu_pos.trans hu_lt
  have hP0 : traceCubic2D d 0 < 0 := by rw [traceCubic2D_apply]; linarith
  have hPu : 0 < traceCubic2D d u := by
    rw [traceCubic2D_at_saddleNodeM hd_gt]
    exact mul_pos (by positivity) (btCubic1_pos_of_gt hu_gt_bt)
  have hPtop : traceCubic2D d Mtop < 0 := by
    rw [traceCubic2D_apply]
    have h0 : 22 * d - 3 * (Mtop + 1) = 0 := by dsimp [Mtop]; ring
    rw [h0]; nlinarith
  let R : ℝ := 2 * Mtop + 10 * d + 20
  have hMtop_lt_R : Mtop < R := by dsimp [R]; linarith
  have hPR : 0 < traceCubic2D d R := by
    rw [traceCubic2D_apply]
    have hW_R : 22 * d - 3 * (R + 1) = -3 * (Mtop + 10 * d + 20) := by
      dsimp [R, Mtop]; ring
    rw [hW_R]
    have h1 : 3 * R + 25 = 6 * Mtop + 30 * d + 85 := by dsimp [R]; ring
    rw [h1]
    have h3 : (Mtop + 10 * d + 20) ^ 2 > 10 * d + 400 := by nlinarith
    nlinarith [sq_nonneg d, sq_nonneg Mtop]
  have hcont : Continuous (traceCubic2D d) := by
    rw [show traceCubic2D d = fun M : ℝ ↦ 2 * M * (22 * d - 3 * (M + 1)) ^ 2 - 5 * d * (3 * M + 25)
      from funext (traceCubic2D_apply d)]
    fun_prop
  obtain ⟨r₁, hr₁_mem, hr₁_z⟩ :=
    intermediate_value_Icc hu_pos.le hcont.continuousOn ⟨hP0.le, hPu.le⟩
  obtain ⟨r₂, hr₂_mem, hr₂_z⟩ :=
    intermediate_value_Icc' hu_lt.le hcont.continuousOn ⟨hPtop.le, hPu.le⟩
  obtain ⟨r₃, hr₃_mem, hr₃_z⟩ :=
    intermediate_value_Icc hMtop_lt_R.le hcont.continuousOn ⟨hPtop.le, hPR.le⟩
  have hr₁_Ioo : r₁ ∈ Ioo 0 u :=
    ⟨lt_of_le_of_ne hr₁_mem.1 fun h ↦ by rw [← h] at hr₁_z; linarith [hP0, hr₁_z],
     lt_of_le_of_ne hr₁_mem.2 fun h ↦ by rw [h] at hr₁_z; linarith [hPu, hr₁_z]⟩
  have hr₂_Ioo : r₂ ∈ Ioo u Mtop :=
    ⟨lt_of_le_of_ne hr₂_mem.1 fun h ↦ by rw [← h] at hr₂_z; linarith [hPu, hr₂_z],
     lt_of_le_of_ne hr₂_mem.2 fun h ↦ by rw [h] at hr₂_z; linarith [hPtop, hr₂_z]⟩
  have hr₃_Ioo : r₃ ∈ Ioo Mtop R :=
    ⟨lt_of_le_of_ne hr₃_mem.1 fun h ↦ by rw [← h] at hr₃_z; linarith [hPtop, hr₃_z],
     lt_of_le_of_ne hr₃_mem.2 fun h ↦ by rw [h] at hr₃_z; linarith [hPR, hr₃_z]⟩
  have hr₁₂ : r₁ ≠ r₂ := (hr₁_Ioo.2.trans hr₂_Ioo.1).ne
  have hr₂₃ : r₂ ≠ r₃ := (hr₂_Ioo.2.trans hr₃_Ioo.1).ne
  have hr₁₃ : r₁ ≠ r₃ := (hr₁_Ioo.2.trans (hr₂_Ioo.1.trans (hr₂_Ioo.2.trans hr₃_Ioo.1))).ne
  refine ⟨r₁, r₂, r₃, hr₁_Ioo, hr₂_Ioo, hr₃_Ioo, hr₁_z, hr₂_z, hr₃_z, fun M ↦ ?_⟩
  let a : ℝ := 18 * (r₁ + r₂ + r₃) - 12 * (22 * d - 3)
  let b_q : ℝ := 2 * (22 * d - 3) ^ 2 - 15 * d - 18 * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃)
  let c_q : ℝ := 18 * r₁ * r₂ * r₃ - 125 * d
  have hQ_id : ∀ x : ℝ, traceCubic2D d x - 18 * (x - r₁) * (x - r₂) * (x - r₃) =
      a * x ^ 2 + b_q * x + c_q := fun x ↦ by
    rw [traceCubic2D_apply]; dsimp [a, b_q, c_q]; ring
  have hQ1 : a * r₁ ^ 2 + b_q * r₁ + c_q = 0 := by
    have := hQ_id r₁; rw [hr₁_z] at this
    linarith [show 18 * (r₁ - r₁) * (r₁ - r₂) * (r₁ - r₃) = 0 by ring]
  have hQ2 : a * r₂ ^ 2 + b_q * r₂ + c_q = 0 := by
    have := hQ_id r₂; rw [hr₂_z] at this
    linarith [show 18 * (r₂ - r₁) * (r₂ - r₂) * (r₂ - r₃) = 0 by ring]
  have hQ3 : a * r₃ ^ 2 + b_q * r₃ + c_q = 0 := by
    have := hQ_id r₃; rw [hr₃_z] at this
    linarith [show 18 * (r₃ - r₁) * (r₃ - r₂) * (r₃ - r₃) = 0 by ring]
  have h21 : a * (r₂ + r₁) + b_q = 0 := by
    have hsub : (r₂ - r₁) * (a * (r₂ + r₁) + b_q) = 0 := by linear_combination hQ2 - hQ1
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hr₁₂.symm)
  have h31 : a * (r₃ + r₁) + b_q = 0 := by
    have hsub : (r₃ - r₁) * (a * (r₃ + r₁) + b_q) = 0 := by linear_combination hQ3 - hQ1
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hr₁₃.symm)
  have ha0 : a = 0 := by
    have hsub : a * (r₃ - r₂) = 0 := by linear_combination h31 - h21
    exact (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hr₂₃.symm)
  have hb0 : b_q = 0 := by rw [ha0, zero_mul, zero_add] at h21; exact h21
  have hc0 : c_q = 0 := by rw [ha0, hb0, zero_mul, zero_mul, zero_add, zero_add] at hQ1; exact hQ1
  have hM := hQ_id M
  rw [ha0, hb0, hc0, zero_mul, zero_mul, zero_add, zero_add, sub_eq_zero] at hM
  exact hM

/-- Macrophage concentration `M_HB(d) ∈ (M_LP(d), (22 d - 3) / 3)` along the `e = 1` Hopf (`HB`)
curve for `d > table1BTD`. -/
noncomputable def table1HopfMOfD (d : ℝ) : ℝ :=
  if hd : table1BTD < d then
    Classical.choose (Classical.choose_spec (traceCubic2D_factorization hd))
  else 0

/-- Ingestion parameter `b_HB(d) = table1EquilBOfD d (table1HopfMOfD d)` along the `e = 1` Hopf
(`HB`) curve for `d > table1BTD`. -/
@[expose] noncomputable def table1HopfBOfD (d : ℝ) : ℝ :=
  table1EquilBOfD d (table1HopfMOfD d)

/-- Explicit defining formula for `table1HopfBOfD`. -/
theorem table1HopfBOfD_def (d : ℝ) :
    table1HopfBOfD d = table1EquilBOfD d (table1HopfMOfD d) := rfl

private lemma table1HopfMOfD_spec {d : ℝ} (hd : table1BTD < d) :
    let u := table1SaddleNodeMOfD d
    let Mtop := (22 * d - 3) / 3
    ∃ r₁ r₃ : ℝ,
      r₁ ∈ Ioo 0 u ∧ table1HopfMOfD d ∈ Ioo u Mtop ∧
      r₃ ∈ Ioo Mtop (2 * Mtop + 10 * d + 20) ∧
      traceCubic2D d r₁ = 0 ∧ traceCubic2D d (table1HopfMOfD d) = 0 ∧ traceCubic2D d r₃ = 0 ∧
      (∀ M : ℝ, traceCubic2D d M =
        18 * (M - r₁) * (M - table1HopfMOfD d) * (M - r₃)) ∧
      table1SaddleNodeBOfD d < table1HopfBOfD d := by
  have hdef : table1HopfMOfD d =
      Classical.choose (Classical.choose_spec (traceCubic2D_factorization hd)) := by
    dsimp [table1HopfMOfD]; split_ifs; rfl
  rw [hdef]
  set r₁ := Classical.choose (traceCubic2D_factorization hd)
  set r₂ := Classical.choose (Classical.choose_spec (traceCubic2D_factorization hd))
  set r₃ := Classical.choose (Classical.choose_spec (Classical.choose_spec
    (traceCubic2D_factorization hd)))
  obtain ⟨hr₁, hr₂, hr₃, hz₁, hz₂, hz₃, hfac⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (traceCubic2D_factorization hd)))
  have hd_gt : 3 / 22 < d := three_div_22_lt_table1BTD.trans hd
  have hb_lt : table1SaddleNodeBOfD d < table1HopfBOfD d := by
    rw [← table1EquilBOfD_saddleNodeM hd_gt, table1HopfBOfD_def, hdef]
    obtain ⟨_, _, _, hu_lt, _⟩ := table1SaddleNodeMOfD_spec hd_gt
    exact strictMonoOn_table1EquilBOfD hd_gt ⟨le_rfl, hu_lt⟩ ⟨hr₂.1.le, hr₂.2⟩ hr₂.1
  exact ⟨r₁, r₃, hr₁, hr₂, hr₃, hz₁, hz₂, hz₃, hfac, hb_lt⟩

lemma table1HopfMOfD_three :
    table1HopfMOfD 3 = table1HopfM := by
  have hbt : table1BTD < (3 : ℝ) := by linarith [table1BTM_bounds.2.1.2]
  obtain ⟨r₁, r₃, _, hr₂, _, _, hz₂, _, _⟩ := table1HopfMOfD_spec hbt
  have htr_3 : traceCubic2D 3 (table1HopfMOfD 3) = 3 * table1TraceCubic (table1HopfMOfD 3) := by
    rw [traceCubic2D_apply, table1TraceCubic_apply]; ring
  rw [hz₂, eq_comm, mul_eq_zero, or_iff_right (by norm_num)] at htr_3
  obtain ⟨h1, h2, h3, hz1, hz2, hz3, _, hc2, _, hfac⟩ := table1TraceCubic_roots_factorization
  have hfac_M := hfac (table1HopfMOfD 3)
  rw [htr_3, eq_comm, mul_eq_zero, mul_eq_zero, mul_eq_zero] at hfac_M
  have hu3 : table1SaddleNodeMOfD 3 = table1SaddleNodeM := table1SaddleNodeMOfD_three
  have hu3_lt : table1SaddleNodeM < table1HopfMOfD 3 := by rw [← hu3]; exact hr₂.1
  have htop3 : table1HopfMOfD 3 < 21 := by
    have : ((22 * (3 : ℝ) - 3) / 3) = 21 := by norm_num
    linarith [hr₂.2]
  rcases hfac_M with (((h6 | hr1_eq) | hr2_eq) | hr3_eq)
  · norm_num at h6
  · exfalso
    have : h1 < table1SaddleNodeM := by linarith [hz1.2, table1SaddleNodeM_mem_Ioo.1]
    linarith [sub_eq_zero.mp hr1_eq]
  · have h_eq : table1HopfMOfD 3 = h2 := sub_eq_zero.mp hr2_eq
    have hr2_uniq := (table1_unique_hopfBifurcation.2.2.2.2 h2
      ⟨by linarith [hz2.1, table1SaddleNodeM_mem_Ioo.2], hz2.2.trans (by norm_num)⟩).mp ?_
    · exact h_eq.trans hr2_uniq
    · have htr_r2 :=
        (table1Equil_trace_and_det ⟨by linarith [hz2.1], by linarith [hz2.2]⟩).2.2.2.2.1
      rw [htr_r2, hc2, zero_div]
  · exfalso
    linarith [hz3.1, sub_eq_zero.mp hr3_eq]

lemma table1HopfBOfD_three :
    table1HopfBOfD 3 = table1HopfB := by
  rw [table1HopfBOfD_def, table1HopfMOfD_three, table1EquilBOfD_eq_table1EquilB, table1HopfB_def]

/-- **Unique Hopf (`HB`) locus in `(b, d)` (`d > table1BTD`, `e = 1`)**: at `b = table1HopfBOfD d`,
`upperEquil` has `J.trace = 0`, `0 < J.det`, purely imaginary eigenvalues `± i √(J.det)`, and
strictly decreasing trace crossing zero (`deriv_b (tr J) < 0`). -/
theorem table1_2d_hopf_locus {d : ℝ} (hd : table1BTD < d) :
    let b_HB := table1HopfBOfD d
    let M_HB := table1HopfMOfD d
    let p_HB := table1Params b_HB d 1
    let J_HB := reducedJacobian p_HB (upperEquil p_HB).1 (upperEquil p_HB).2
    table1SaddleNodeBOfD d < b_HB ∧
      M_HB ∈ Ioo (table1SaddleNodeMOfD d) ((22 * d - 3) / 3) ∧
      upperEquil p_HB = (table1EquilMonocyteOfD d M_HB, M_HB) ∧
      J_HB.trace = 0 ∧ 0 < J_HB.det ∧
      (∀ μ : ℂ, (J_HB.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = Complex.I * ((Real.sqrt J_HB.det : ℝ) : ℂ) ∨
          μ = -Complex.I * ((Real.sqrt J_HB.det : ℝ) : ℂ)) ∧
      (∀ M ∈ Ioo (table1SaddleNodeMOfD d) ((22 * d - 3) / 3),
        (reducedJacobian (table1Params (table1EquilBOfD d M) d 1)
          (table1EquilMonocyteOfD d M) M).trace = 0 ↔ M = M_HB) ∧
      deriv (fun b : ℝ ↦ (reducedJacobian (table1Params b d 1)
        (upperEquil (table1Params b d 1)).1 (upperEquil (table1Params b d 1)).2).trace)
        b_HB < 0 := by
  intro b_HB M_HB p_HB J_HB
  have hd_gt : 3 / 22 < d := three_div_22_lt_table1BTD.trans hd
  have hd_pos : 0 < d := by linarith
  obtain ⟨hu_pos, _, _, hu_lt, _⟩ := table1SaddleNodeMOfD_spec hd_gt
  obtain ⟨r₁, r₃, hr₁, hr₂, hr₃, _, hz₂, _, hfac, hb_lt⟩ := table1HopfMOfD_spec hd
  obtain ⟨hb_pos, hp, hB_neg, hdisc_pos, _, hhi_mem, _, hhi_b, _, hhi_eq, _, _, hhi_m, hhi_M,
    _, _, _, hhi_det, htr_eq⟩ := table1_2d_two_equil_of_gt_saddleNodeB hd_gt hb_lt
  have hM_eq : upperEquilM p_HB = M_HB := by
    rcases lt_trichotomy (upperEquilM p_HB) M_HB with hlt | heq | hgt
    · have := strictMonoOn_table1EquilBOfD hd_gt ⟨hhi_mem.1.le, hhi_mem.2⟩ ⟨hr₂.1.le, hr₂.2⟩ hlt
      rw [hhi_b, ← table1HopfBOfD_def] at this; linarith
    · exact heq
    · have := strictMonoOn_table1EquilBOfD hd_gt ⟨hr₂.1.le, hr₂.2⟩ ⟨hhi_mem.1.le, hhi_mem.2⟩ hgt
      rw [hhi_b, ← table1HopfBOfD_def] at this; linarith
  have hup_eq : upperEquil p_HB = (table1EquilMonocyteOfD d M_HB, M_HB) := by
    rw [hhi_eq, hM_eq]
  have htr0 : J_HB.trace = 0 := by
    dsimp only [J_HB]
    rw [htr_eq, hM_eq, hz₂, mul_zero, zero_div]
  have hdet_pos : 0 < J_HB.det := hhi_det
  have hchar : ∀ μ : ℂ, (J_HB.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = Complex.I * ((Real.sqrt J_HB.det : ℝ) : ℂ) ∨
        μ = -Complex.I * ((Real.sqrt J_HB.det : ℝ) : ℂ) := fun μ ↦ by
    rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
      ← Matrix.trace_fin_two, ← Matrix.det_fin_two, htr0]
    have hdet_c : (J_HB.det : ℂ) =
        -((Complex.I * ((Real.sqrt J_HB.det : ℝ) : ℂ)) ^ 2) := by
      have hsq : (Real.sqrt J_HB.det) ^ 2 = J_HB.det := Real.sq_sqrt hdet_pos.le
      calc (J_HB.det : ℂ) = (((Real.sqrt J_HB.det) ^ 2 : ℝ) : ℂ) := by rw [hsq]
        _ = -((Complex.I * ((Real.sqrt J_HB.det : ℝ) : ℂ)) ^ 2) := by
            push_cast; rw [mul_pow, Complex.I_sq]; ring
    rw [hdet_c]; push_cast; simp only [zero_mul, sub_zero]
    have hfac_c : μ ^ 2 + -((Complex.I * ((Real.sqrt J_HB.det : ℝ) : ℂ)) ^ 2) =
        (μ - Complex.I * ((Real.sqrt J_HB.det : ℝ) : ℂ)) *
          (μ - -Complex.I * ((Real.sqrt J_HB.det : ℝ) : ℂ)) := by ring
    rw [hfac_c, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have huniq_M : ∀ M ∈ Ioo (table1SaddleNodeMOfD d) ((22 * d - 3) / 3),
      (reducedJacobian (table1Params (table1EquilBOfD d M) d 1)
        (table1EquilMonocyteOfD d M) M).trace = 0 ↔ M = M_HB := fun M hM ↦ by
    have hM_pos : 0 < M := hu_pos.trans hM.1
    have hW_pos : 0 < 22 * d - 3 * (M + 1) := by linarith [hM.2]
    have hgen := table1_gen_jac hd_pos (by norm_num : (0 : ℝ) < 1) hM_pos (by simpa using hW_pos)
    dsimp only at hgen
    have htr_M := hgen.2.2.2.2.2.2.2.2.2.2.1
    simp only [mul_one] at htr_M
    rw [← table1EquilBOfD_def, ← table1EquilMonocyteOfD_def] at htr_M
    rw [htr_M, div_eq_zero_iff, or_iff_left (by positivity), mul_eq_zero,
      or_iff_right (by norm_num : (3 : ℝ) ≠ 0)]
    have hcub_eq : 2 * M * (22 * d - 3 * (M + 1)) ^ 2 - 5 * d * (3 * (M + 1) + 22) =
        traceCubic2D d M := by rw [traceCubic2D_apply]; ring
    rw [hcub_eq, hfac M, mul_eq_zero, mul_eq_zero, mul_eq_zero]
    constructor
    · rintro (((h18 | h1) | h2) | h3)
      · linarith
      · exfalso; linarith [hr₁.2, hM.1, sub_eq_zero.mp h1]
      · exact sub_eq_zero.mp h2
      · exfalso; linarith [hr₃.1, hM.2, sub_eq_zero.mp h3]
    · intro h; rw [h]; left; right; exact sub_self M_HB
  -- Transversality: `deriv_b (tr J(b)) < 0` at `b_HB`
  have htrans : deriv (fun b : ℝ ↦ (reducedJacobian (table1Params b d 1)
      (upperEquil (table1Params b d 1)).1 (upperEquil (table1Params b d 1)).2).trace)
      b_HB < 0 := by
    let Mfun : ℝ → ℝ := fun b ↦ upperEquilM (table1Params b d 1)
    let Bfun : ℝ → ℝ := table1EquilBOfD d
    let Tfun : ℝ → ℝ := fun M ↦ 3 * traceCubic2D d M / (2500 * d * M * (22 * d - 3 * (M + 1)))
    have hA_diff : HasDerivAt (fun b : ℝ ↦ quadA (table1Params b d 1)) (3 / 25) b_HB := by
      have h_eq : (fun b : ℝ ↦ quadA (table1Params b d 1)) = fun b ↦ (3 / 25) * b :=
        funext fun b ↦ (table1_2d_quad_coeffs b d).1
      rw [h_eq]; simpa using (hasDerivAt_id b_HB).const_mul (3 / 25)
    have hB_diff : HasDerivAt (fun b : ℝ ↦ quadB (table1Params b d 1))
        (-((22 * d - 3) / 25)) b_HB := by
      have h_eq : (fun b : ℝ ↦ quadB (table1Params b d 1)) =
          fun b ↦ 1 / 20 - ((22 * d - 3) / 25) * b :=
        funext fun b ↦ (table1_2d_quad_coeffs b d).2.1
      rw [h_eq]
      exact (((hasDerivAt_id' b_HB).const_mul ((22 * d - 3) / 25)).const_sub
        (1 / 20 : ℝ)).congr_deriv (by ring)
    have hdisc_diff : DifferentiableAt ℝ (fun b ↦ quadDisc (table1Params b d 1)) b_HB := by
      have h_eq : (fun b : ℝ ↦ quadDisc (table1Params b d 1)) =
          fun b ↦ quadB (table1Params b d 1) ^ 2 -
            4 * quadA (table1Params b d 1) * (1 / 20) := funext fun b ↦ by
        rw [quadDisc_def, (table1_2d_quad_coeffs b d).2.2]
      rw [h_eq]
      exact (hB_diff.differentiableAt.pow 2).sub
        ((hA_diff.differentiableAt.const_mul 4).mul_const _)
    have hsqrt_diff : DifferentiableAt ℝ (fun b ↦ Real.sqrt (quadDisc (table1Params b d 1))) b_HB :=
      DifferentiableAt.sqrt hdisc_diff hdisc_pos.ne'
    have hM_diff : DifferentiableAt ℝ Mfun b_HB := by
      have hnum : DifferentiableAt ℝ (fun b ↦ -quadB (table1Params b d 1) +
          Real.sqrt (quadDisc (table1Params b d 1))) b_HB :=
        hB_diff.differentiableAt.neg.add hsqrt_diff
      have hden : DifferentiableAt ℝ (fun b ↦ 2 * quadA (table1Params b d 1)) b_HB :=
        hA_diff.differentiableAt.const_mul 2
      have h2A_ne : 2 * quadA (table1Params b_HB d 1) ≠ 0 := by
        rw [(table1_2d_quad_coeffs b_HB d).1]; positivity
      exact hnum.div hden h2A_ne
    have hB_hasDeriv : HasDerivAt Bfun
        (5 * (3 * M_HB ^ 2 + 6 * M_HB + 3 - 22 * d) /
          (4 * M_HB ^ 2 * (22 * d - 3 * (M_HB + 1)) ^ 2)) M_HB := by
      have hM_pos : 0 < M_HB := hu_pos.trans hr₂.1
      have hW_pos : 0 < 22 * d - 3 * (M_HB + 1) := by linarith [hr₂.2]
      have hnum : HasDerivAt (fun M : ℝ ↦ 5 * (M + 1)) 5 M_HB := by
        simpa using ((hasDerivAt_id' M_HB).add_const 1).const_mul 5
      have hden : HasDerivAt (fun M : ℝ ↦ 4 * M * (22 * d - 3 * (M + 1)))
          (4 * (22 * d - 3 * (M_HB + 1)) + 4 * M_HB * (-3)) M_HB := by
        have hd1 : HasDerivAt (fun M : ℝ ↦ 4 * M) 4 M_HB := by
          simpa using (hasDerivAt_id' M_HB).const_mul 4
        have hd2 : HasDerivAt (fun M : ℝ ↦ 22 * d - 3 * (M + 1)) (-3) M_HB :=
          ((((hasDerivAt_id' M_HB).add_const 1).const_mul 3).const_sub (22 * d)).congr_deriv
            (by ring)
        exact hd1.mul hd2
      have hden_ne : 4 * M_HB * (22 * d - 3 * (M_HB + 1)) ≠ 0 := by positivity
      refine (hnum.div hden hden_ne).congr_deriv ?_
      field_simp [hden_ne]
      ring
    have hBM_ev : (fun b ↦ Bfun (Mfun b)) =ᶠ[𝓝 b_HB] id := by
      filter_upwards [Ioi_mem_nhds hb_lt] with b hb'
      exact (table1_2d_two_equil_of_gt_saddleNodeB hd_gt hb').2.2.2.2.2.2.2.1
    have hBM_deriv : HasDerivAt (fun b ↦ Bfun (Mfun b)) 1 b_HB :=
      (hasDerivAt_id b_HB).congr_of_eventuallyEq hBM_ev
    have hcomp := (hM_eq ▸ hB_hasDeriv).comp b_HB hM_diff.hasDerivAt
    have hchain_eq := hcomp.unique hBM_deriv
    have hB'_pos : 0 < 5 * (3 * M_HB ^ 2 + 6 * M_HB + 3 - 22 * d) /
        (4 * M_HB ^ 2 * (22 * d - 3 * (M_HB + 1)) ^ 2) := by
      have hM_pos : 0 < M_HB := hu_pos.trans hr₂.1
      have hW_pos : 0 < 22 * d - 3 * (M_HB + 1) := by linarith [hr₂.2]
      have hnum_pos : 0 < 3 * M_HB ^ 2 + 6 * M_HB + 3 - 22 * d := by
        obtain ⟨_, hu_sq, _, _, _⟩ := table1SaddleNodeMOfD_spec hd_gt
        have hlt : table1SaddleNodeMOfD d < M_HB := hr₂.1
        nlinarith [hu_pos]
      exact div_pos (mul_pos (by norm_num) hnum_pos) (by positivity)
    have hM'_pos : 0 < deriv Mfun b_HB := by
      rw [hM_eq, ← hM_diff.hasDerivAt.deriv] at hchain_eq
      by_contra hle; push Not at hle
      have hnonpos : 5 * (3 * M_HB ^ 2 + 6 * M_HB + 3 - 22 * d) /
          (4 * M_HB ^ 2 * (22 * d - 3 * (M_HB + 1)) ^ 2) * deriv Mfun b_HB ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hB'_pos.le hle
      linarith
    have hT_num_deriv : HasDerivAt (fun M ↦ 3 * traceCubic2D d M)
        (54 * (M_HB - r₁) * (M_HB - r₃)) M_HB := by
      have hf1 : (fun M : ℝ ↦ 3 * traceCubic2D d M) =
          fun M ↦ 54 * ((M - r₁) * (M - M_HB) * (M - r₃)) := funext fun M ↦ by
        rw [hfac M]; ring
      rw [hf1]
      have hd_r1 : HasDerivAt (fun M : ℝ ↦ M - r₁) 1 M_HB := (hasDerivAt_id' M_HB).sub_const r₁
      have hd_r2 : HasDerivAt (fun M : ℝ ↦ M - M_HB) 1 M_HB := (hasDerivAt_id' M_HB).sub_const M_HB
      have hd_r3 : HasDerivAt (fun M : ℝ ↦ M - r₃) 1 M_HB := (hasDerivAt_id' M_HB).sub_const r₃
      exact (((hd_r1.mul hd_r2).mul hd_r3).const_mul 54).congr_deriv
        (by simp only [Pi.mul_apply]; ring)
    have hT_den_pos : 0 < 2500 * d * M_HB * (22 * d - 3 * (M_HB + 1)) := by
      have hM_pos : 0 < M_HB := hu_pos.trans hr₂.1
      have hW_pos : 0 < 22 * d - 3 * (M_HB + 1) := by linarith [hr₂.2]
      positivity
    have hT_den_diff : HasDerivAt (fun M : ℝ ↦ 2500 * d * M * (22 * d - 3 * (M + 1)))
        (2500 * d * (22 * d - 3 * (M_HB + 1)) + 2500 * d * M_HB * (-3)) M_HB := by
      have h1 : HasDerivAt (fun M : ℝ ↦ 2500 * d * M) (2500 * d) M_HB := by
        simpa using (hasDerivAt_id' M_HB).const_mul (2500 * d)
      have h2 : HasDerivAt (fun M : ℝ ↦ 22 * d - 3 * (M + 1)) (-3) M_HB := by
        have h := (((hasDerivAt_id' M_HB).add_const 1).const_mul 3).const_sub (22 * d)
        exact h.congr_deriv (by ring)
      exact h1.mul h2
    have hT_hasDeriv : HasDerivAt Tfun ((54 * (M_HB - r₁) * (M_HB - r₃)) /
        (2500 * d * M_HB * (22 * d - 3 * (M_HB + 1)))) M_HB := by
      set D := 2500 * d * M_HB * (22 * d - 3 * (M_HB + 1))
      have hdiv := hT_num_deriv.div hT_den_diff hT_den_pos.ne'
      refine hdiv.congr_deriv ?_
      have hzero : 3 * traceCubic2D d M_HB = 0 := by rw [hz₂, mul_zero]
      rw [hzero, zero_mul, sub_zero]
      change 54 * (M_HB - r₁) * (M_HB - r₃) * D / D ^ 2 = 54 * (M_HB - r₁) * (M_HB - r₃) / D
      rw [sq, div_mul_eq_div_div, mul_div_cancel_right₀ _ hT_den_pos.ne']
    have hT_ev : (fun b : ℝ ↦ (reducedJacobian (table1Params b d 1)
        (upperEquil (table1Params b d 1)).1 (upperEquil (table1Params b d 1)).2).trace) =ᶠ[𝓝 b_HB]
        fun b ↦ Tfun (Mfun b) := by
      filter_upwards [Ioi_mem_nhds hb_lt] with b hb'
      exact (table1_2d_two_equil_of_gt_saddleNodeB hd_gt hb').2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have h_tr_deriv :=
      ((hM_eq ▸ hT_hasDeriv).comp b_HB hM_diff.hasDerivAt).congr_of_eventuallyEq hT_ev
    rw [h_tr_deriv.deriv]
    have hT'_neg : 54 * (M_HB - r₁) * (M_HB - r₃) /
        (2500 * d * M_HB * (22 * d - 3 * (M_HB + 1))) < 0 := by
      have h1 : 0 < M_HB - r₁ := by linarith [hr₁.2, hr₂.1]
      have h2 : M_HB - r₃ < 0 := by linarith [hr₂.2, hr₃.1]
      exact div_neg_of_neg_of_pos (by nlinarith) hT_den_pos
    rw [← hM_eq] at hT'_neg
    rw [← hM_diff.hasDerivAt.deriv]
    exact mul_neg_of_neg_of_pos hT'_neg hM'_pos
  exact ⟨hb_lt, hr₂, hup_eq, htr0, hdet_pos, hchar, huniq_M, htrans⟩

/-- **Region I in `(b, d)` (`d > table1BTD`, `b_LP(d) < b < b_HB(d)`, `e = 1`)**: both interior
equilibria `upperEquil` (`tr J > 0, det J > 0`) and `lowerEquil` (`det J < 0`) are unstable,
while every boundary equilibrium `(0, M₁)` (`M₁ ≥ 0`) is nonlinearly Lyapunov stable. -/
theorem table1_2d_regionI {b d : ℝ} (hd : table1BTD < d)
    (hb : b ∈ Ioo (table1SaddleNodeBOfD d) (table1HopfBOfD d)) :
    let p := table1Params b d 1
    ¬ ODE.IsLyapunovStable (reducedField p) (upperEquil p) ∧
      ¬ ODE.IsLyapunovStable (reducedField p) (lowerEquil p) ∧
      ∀ M₁ ≥ 0, ODE.IsLyapunovStable (reducedField p) (0, M₁) := by
  intro p
  have hd_gt : 3 / 22 < d := three_div_22_lt_table1BTD.trans hd
  obtain ⟨hb_pos, hp, hB_neg, hdisc_pos, _, hhi_mem, _, hhi_b, _, _, _, _, hhi_m, hhi_M,
    _, hhi_eq, _, hhi_det, htr_eq⟩ := table1_2d_two_equil_of_gt_saddleNodeB hd_gt hb.1
  obtain ⟨r₁, r₃, hr₁, hr₂, hr₃, _, _, _, hfac, _⟩ := table1HopfMOfD_spec hd
  have hM_lt_HB : upperEquilM p < table1HopfMOfD d := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hhi_b; rw [← table1HopfBOfD_def] at hhi_b; linarith [hb.2]
    · have := strictMonoOn_table1EquilBOfD hd_gt ⟨hr₂.1.le, hr₂.2⟩ ⟨hhi_mem.1.le, hhi_mem.2⟩ hlt
      rw [hhi_b, ← table1HopfBOfD_def] at this; linarith [hb.2]
  have hPM_pos : 0 < traceCubic2D d (upperEquilM p) := by
    rw [hfac]
    have h1 : 0 < upperEquilM p - r₁ := by linarith [hr₁.2, hhi_mem.1]
    have h2 : upperEquilM p - table1HopfMOfD d < 0 := sub_neg.mpr hM_lt_HB
    have h3 : upperEquilM p - r₃ < 0 := by linarith [hhi_mem.2, hr₃.1]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos (by norm_num) h1) h2) h3
  have htr_pos : 0 < (reducedJacobian p (upperEquil p).1 (upperEquil p).2).trace := by
    rw [htr_eq]
    have hden : 0 < 2500 * d * upperEquilM p * (22 * d - 3 * (upperEquilM p + 1)) := by
      have hM_pos : 0 < upperEquilM p := hhi_M
      have hW : 0 < 22 * d - 3 * (upperEquilM p + 1) := by linarith [hhi_mem.2]
      have hd_pos : 0 < d := by linarith
      positivity
    exact div_pos (mul_pos (by norm_num) hPM_pos) hden
  exact ⟨not_isLyapunovStable_of_trace_pos_det_pos hp.one_add_σ_pos.ne'
      (nonneg_quadrant_subset_admissibleDom hp ⟨hhi_m.le, hhi_M.le⟩) hhi_eq htr_pos hhi_det,
    not_isLyapunovStable_lowerEquil hp hB_neg hdisc_pos,
    fun M₁ hM₁ ↦ isLyapunovStable_boundaryEquil hp.f_pos (by rw [table1Params_e]; linarith)
      hp.one_add_σ_pos (add_pos hp.ε_pos hp.c_pos)⟩

/-- **Region II in `(b, d)` (`d > table1BTD`, `b > b_HB(d)`, `e = 1`)**: `upperEquil` is locally
asymptotically stable (`tr J < 0`, `det J > 0`), `lowerEquil` is an unstable saddle, and every
boundary equilibrium `(0, M₁)` (`M₁ ≥ 0`) is Lyapunov stable. -/
theorem table1_2d_regionII {b d : ℝ} (hd : table1BTD < d) (hb : table1HopfBOfD d < b) :
    let p := table1Params b d 1
    ODE.IsLocallyAsymptoticallyStable (reducedField p) (upperEquil p) ∧
      ¬ ODE.IsLyapunovStable (reducedField p) (lowerEquil p) ∧
      ∀ M₁ ≥ 0, ODE.IsLyapunovStable (reducedField p) (0, M₁) := by
  intro p
  have hd_gt : 3 / 22 < d := three_div_22_lt_table1BTD.trans hd
  obtain ⟨r₁, r₃, hr₁, hr₂, hr₃, _, _, _, hfac, hLP_lt_HB⟩ := table1HopfMOfD_spec hd
  obtain ⟨hb_pos, hp, hB_neg, hdisc_pos, _, hhi_mem, _, hhi_b, _, _, _, _, _, hhi_M,
    _, _, _, _, htr_eq⟩ := table1_2d_two_equil_of_gt_saddleNodeB hd_gt (hLP_lt_HB.trans hb)
  have hHB_lt_M : table1HopfMOfD d < upperEquilM p := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hhi_b; rw [← table1HopfBOfD_def] at hhi_b; linarith [hb]
    · have := strictMonoOn_table1EquilBOfD hd_gt ⟨hhi_mem.1.le, hhi_mem.2⟩ ⟨hr₂.1.le, hr₂.2⟩ hlt
      rw [hhi_b, ← table1HopfBOfD_def] at this; linarith [hb]
  have hPM_neg : traceCubic2D d (upperEquilM p) < 0 := by
    rw [hfac]
    have h1 : 0 < upperEquilM p - r₁ := by linarith [hr₁.2, hhi_mem.1]
    have h2 : 0 < upperEquilM p - table1HopfMOfD d := sub_pos.mpr hHB_lt_M
    have h3 : upperEquilM p - r₃ < 0 := by linarith [hhi_mem.2, hr₃.1]
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) h1) h2) h3
  have htr_neg : (reducedJacobian p (upperEquil p).1 (upperEquil p).2).trace < 0 := by
    rw [htr_eq]
    have hden : 0 < 2500 * d * upperEquilM p * (22 * d - 3 * (upperEquilM p + 1)) := by
      have hM_pos : 0 < upperEquilM p := hhi_M
      have hW : 0 < 22 * d - 3 * (upperEquilM p + 1) := by linarith [hhi_mem.2]
      have hd_pos : 0 < d := by linarith
      positivity
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hPM_neg) hden
  exact ⟨isLocallyAsymptoticallyStable_upperEquil_of_trace_neg hp hB_neg hdisc_pos htr_neg,
    not_isLyapunovStable_lowerEquil hp hB_neg hdisc_pos,
    fun M₁ hM₁ ↦ isLyapunovStable_boundaryEquil hp.f_pos (by rw [table1Params_e]; linarith)
      hp.one_add_σ_pos (add_pos hp.ε_pos hp.c_pos)⟩

lemma continuousAt_table1HopfMOfD_three :
    ContinuousAt table1HopfMOfD 3 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have h3_gt : table1BTD < (3 : ℝ) := by linarith [table1BTM_bounds.2.1.2]
  have hM3 : table1HopfMOfD 3 ∈ Ioo table1SaddleNodeM 21 := by
    rw [table1HopfMOfD_three]; exact table1_unique_hopfBifurcation.2.1
  let a : ℝ := max (table1SaddleNodeM + (table1HopfMOfD 3 - table1SaddleNodeM) / 2)
    (table1HopfMOfD 3 - ε / 2)
  let b : ℝ := min (21 - (21 - table1HopfMOfD 3) / 2) (table1HopfMOfD 3 + ε / 2)
  have ha_gt_LP : table1SaddleNodeM < a := lt_max_of_lt_left (by linarith [hM3.1])
  have ha_lt_M3 : a < table1HopfMOfD 3 := max_lt (by linarith [hM3.1]) (by linarith)
  have hb_gt_M3 : table1HopfMOfD 3 < b := lt_min (by linarith [hM3.2]) (by linarith)
  have hb_lt_21 : b < 21 := min_lt_of_left_lt (by linarith [hM3.2])
  obtain ⟨r₁, r₃, hr₁, hr₂, hr₃, _, _, _, hfac, _⟩ := table1HopfMOfD_spec h3_gt
  have h21 : ((22 * (3 : ℝ) - 3) / 3) = 21 := by norm_num
  have hPa_pos : 0 < traceCubic2D 3 a := by
    rw [hfac]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos (by norm_num)
      (by linarith [hr₁.2, table1SaddleNodeMOfD_three, ha_gt_LP])) (sub_neg.mpr ha_lt_M3))
      (by linarith [ha_lt_M3, hM3.2, hr₃.1, h21])
  have hPb_neg : traceCubic2D 3 b < 0 := by
    rw [hfac]
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num)
      (by linarith [hr₁.2, table1SaddleNodeMOfD_three, hM3.1, hb_gt_M3])) (sub_pos.mpr hb_gt_M3))
      (by linarith [hb_lt_21, hr₃.1, h21])
  have hcont_Pa : Continuous (fun d : ℝ ↦ traceCubic2D d a) := by
    rw [show (fun d : ℝ ↦ traceCubic2D d a) =
      fun d ↦ 2 * a * (22 * d - 3 * (a + 1)) ^ 2 - 5 * d * (3 * a + 25) from
      funext (fun d ↦ traceCubic2D_apply d a)]; fun_prop
  have hcont_Pb : Continuous (fun d : ℝ ↦ traceCubic2D d b) := by
    rw [show (fun d : ℝ ↦ traceCubic2D d b) =
      fun d ↦ 2 * b * (22 * d - 3 * (b + 1)) ^ 2 - 5 * d * (3 * b + 25) from
      funext (fun d ↦ traceCubic2D_apply d b)]; fun_prop
  have hcont_LP : ContinuousAt table1SaddleNodeMOfD 3 := by
    rw [show table1SaddleNodeMOfD = fun d : ℝ ↦ Real.sqrt (22 * d / 3) - 1 from
      funext table1SaddleNodeMOfD_def]
    have hlin : Continuous (fun d : ℝ ↦ 22 * d / 3) := by fun_prop
    exact (Real.continuous_sqrt.continuousAt.comp (hlin.continuousAt (x := 3))).sub
      continuousAt_const
  have hcont_top : ContinuousAt (fun d : ℝ ↦ (22 * d - 3) / 3) 3 := by fun_prop
  have hev1 : ∀ᶠ d in 𝓝 (3 : ℝ), table1BTD < d := Ioi_mem_nhds h3_gt
  have hev2 := hcont_LP.eventually (Iio_mem_nhds (by rwa [table1SaddleNodeMOfD_three]))
  have hev3 := hcont_top.eventually
    (Ioi_mem_nhds (show b < (22 * (3 : ℝ) - 3) / 3 by linarith [hb_lt_21]))
  have hev4 := hcont_Pa.continuousAt.eventually (Ioi_mem_nhds hPa_pos)
  have hev5 := hcont_Pb.continuousAt.eventually (Iio_mem_nhds hPb_neg)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hev1.and (hev2.and (hev3.and (hev4.and hev5))))
  refine ⟨δ, hδ, fun d hd_dist ↦ ?_⟩
  obtain ⟨hd_bt, hLP_a, hb_top, hPa_d, hPb_d⟩ := hball hd_dist
  obtain ⟨rd1, rd3, hrd1, _, hrd3, _, _, _, hfac_d, _⟩ := table1HopfMOfD_spec hd_bt
  have ha_lt_M : a < table1HopfMOfD d := by
    by_contra hle; push Not at hle
    have : traceCubic2D d a ≤ 0 := by
      rw [hfac_d]; exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (by norm_num)
        (by linarith [hrd1.2, hLP_a])) (sub_nonneg.mpr hle))
        (by linarith [ha_lt_M3, hb_gt_M3, hb_top, hrd3.1])
    linarith
  have hM_lt_b : table1HopfMOfD d < b := by
    by_contra hle; push Not at hle
    have : 0 ≤ traceCubic2D d b := by
      rw [hfac_d]; exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by norm_num) (by linarith [hrd1.2, hLP_a, ha_lt_M3, hb_gt_M3]))
        (sub_nonpos.mpr hle)) (by linarith [hb_top, hrd3.1])
    linarith
  have ha_ge : table1HopfMOfD 3 - ε / 2 ≤ a := le_max_right _ _
  have hb_le : b ≤ table1HopfMOfD 3 + ε / 2 := min_le_right _ _
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end Papers.arxiv_2205_14982

end
