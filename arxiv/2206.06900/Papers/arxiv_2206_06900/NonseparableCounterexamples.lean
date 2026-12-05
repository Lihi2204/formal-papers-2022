module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Defazio, Baoyu Zhou, Lin Xiao,
   "Grad-GradaGrad? A Non-Monotone Adaptive Stochastic Gradient Method", arXiv:2206.06900 (v1),
   https://arxiv.org/abs/2206.06900. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06900.WeightedMetrics

import Mathlib.Tactic.Positivity

/-!
# Counterexamples on Non-Separable Compact Convex Domains

Formalizes the 2D geometric and trajectory counterexamples demonstrating that standard unweighted
Euclidean projection (`Optimization.metricProj X`) fails to be nonexpansive in positive diagonal
weighted norms `‖·‖_w` on non-separable closed convex sets `X ⊆ ℝ²`, refuting Lemma 6
(`lem:onestep`, `adaptive2022.tex:556–565`) and the projection step in Theorem 2
(`thm:telescoped-bound`, `adaptive2022.tex:592`) unless `X` is coordinatewise separable
(`X = Optimization.productSet Ω`).

## Main declarations

- `Papers.arxiv_2206_06900.nonseparable_metricProj_counterexample`
- `Papers.arxiv_2206_06900.nonseparable_onestep_counterexample`

## Source correspondence

- Lemma 6 (`lem:onestep`, `adaptive2022.tex:556–571`) & Theorem 2 (`thm:telescoped-bound`,
  `adaptive2022.tex:592`) → `nonseparable_metricProj_counterexample`,
  `nonseparable_onestep_counterexample`.
-/

@[expose] public section

open Finset Set
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2206_06900

/-! ### Non-separable convex domain counterexamples -/

section NonseparableCounterexamples

private def antiDiagSegment : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 + x 1 = 0 ∧ x 0 ∈ Set.Icc (-1 : ℝ) 1}

private lemma antiDiagSegment_nonempty : antiDiagSegment.Nonempty :=
  ⟨0, by simp [antiDiagSegment]⟩

private lemma antiDiagSegment_isClosed : IsClosed antiDiagSegment := by
  have h1 : IsClosed {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 = 0} :=
    isClosed_eq ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).add
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)) continuous_const
  have h2 : IsClosed {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (-1 : ℝ) 1} :=
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  exact h1.inter h2

private lemma antiDiagSegment_convex : Convex ℝ antiDiagSegment := by
  rw [convex_iff_forall_pos]
  intro u hu v hv a b ha hb hab
  simp only [antiDiagSegment, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hu hv ⊢
  refine ⟨by linear_combination a * hu.1 + b * hv.1, ?_⟩
  constructor <;> nlinarith [hu.2.1, hu.2.2, hv.2.1, hv.2.2]

private lemma metricProj_antiDiagSegment_eq (a b : ℝ)
    (hlo : (-1 : ℝ) ≤ (a - b) / 2) (hhi : (a - b) / 2 ≤ 1) :
    Optimization.metricProj antiDiagSegment (WithLp.toLp 2 ![a, b]) =
      WithLp.toLp 2 ![(a - b) / 2, -(a - b) / 2] := by
  set u := (a - b) / 2
  set p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u, -u]
  refine ((Optimization.eq_metricProj_iff antiDiagSegment_nonempty
    antiDiagSegment_isClosed antiDiagSegment_convex).mpr ⟨?_, ?_⟩).symm
  · refine ⟨?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, u]
      ring
    · simpa using ⟨hlo, hhi⟩
  · intro y hy
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hy1 : y 1 = -y 0 := by linarith [hy.1]
    rw [hy1]
    have hzero : (y 0 - u) * (a - u) + (-y 0 - -(a - b) / 2) * (b - -(a - b) / 2) = 0 := by
      dsimp only [u]; ring
    rw [hzero]

/-- **Counterexample to diagonal-weighted projection nonexpansiveness on non-separable sets**:
on the compact convex segment `X = {x ∈ ℝ² | x₀ + x₁ = 0, -1 ≤ x₀ ≤ 1}` (`antiDiagSegment`),
with `x_* = (0, 0) ∈ X`, `z' = (1, 0)`, and positive diagonal weights `w = (1, 100)`,
`‖proj_X(z') - x_*‖_w² = 101 / 4 > 1 = ‖z' - x_*‖_w²`, refuting the unweighted projection
inequality `𝔼[‖z_{k+1} - x_*‖_{A_{k+1}}²] ≤ 𝔼[‖z'_{k+1} - x_*‖_{A_{k+1}}²]` used in
`adaptive2022.tex` lines 571 and 592 (`lem:onestep`, `thm:telescoped-bound`). -/
theorem nonseparable_metricProj_counterexample :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 2))) (w : Fin 2 → ℝ)
      (z' xStar : EuclideanSpace ℝ (Fin 2)),
      X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧
      (∀ x ∈ X, ∀ i : Fin 2, |x i - xStar i| ≤ (1 : ℝ)) ∧
      xStar ∈ X ∧ (∀ i, 0 < w i) ∧
      ¬ (diagNormSq w (Optimization.metricProj X z' - xStar) ≤ diagNormSq w (z' - xStar)) := by
  refine ⟨antiDiagSegment, ![1, 100], WithLp.toLp 2 ![1, 0], 0,
    antiDiagSegment_nonempty, antiDiagSegment_isClosed, antiDiagSegment_convex,
    ?_, by simp [antiDiagSegment], fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  · intro x hx i
    fin_cases i
    · change |x 0 - 0| ≤ 1
      exact abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
    · change |x 1 - 0| ≤ 1
      have hx1 : x 1 = -x 0 := by linarith [hx.1]
      rw [hx1]
      exact abs_le.mpr ⟨by linarith [hx.2.2], by linarith [hx.2.1]⟩
  · have hproj : Optimization.metricProj antiDiagSegment (WithLp.toLp 2 ![1, 0]) =
        WithLp.toLp 2 ![1 / 2, -1 / 2] := by
      simpa using metricProj_antiDiagSegment_eq 1 0 (by norm_num) (by norm_num)
    rw [hproj]
    simp only [diagNormSq_def, Fin.sum_univ_two, PiLp.sub_apply, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num

private lemma fourAffineMax_convexOn (c₀ c₁ c₂ : ℝ) (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      max (0 : ℝ) (max (c₂ + ⟪v₂, x⟫_ℝ) (max (c₁ + ⟪v₁, x⟫_ℝ) (c₀ + ⟪v₀, x⟫_ℝ)))) := by
  have haff : ∀ (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      ConvexOn ℝ Set.univ (fun x ↦ c + ⟪v, x⟫_ℝ) := by
    intro c v
    rw [convexOn_iff_forall_pos]
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simp only [smul_eq_mul]
    have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    linarith
  exact (convexOn_const (0 : ℝ) convex_univ).sup
    ((haff c₂ v₂).sup ((haff c₁ v₁).sup (haff c₀ v₀)))

private noncomputable def ceParamT : ℝ :=
  ((Real.sqrt 7)⁻¹ - Real.sqrt (149 / 100) / 10) / 2

private lemma ceParamT_bounds : (1 / 10 : ℝ) < ceParamT ∧ ceParamT < 7 / 50 := by
  have hs149_gt : (12 / 10 : ℝ) < Real.sqrt (149 / 100) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs149_lt : Real.sqrt (149 / 100) < 13 / 10 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs7_pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hs7_gt : (5 / 2 : ℝ) < Real.sqrt 7 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs7_lt : Real.sqrt 7 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hinv7_gt : (1 / 3 : ℝ) < (Real.sqrt 7)⁻¹ := by
    simpa only [one_div] using (inv_lt_inv₀ (by norm_num) hs7_pos).mpr hs7_lt
  have hinv7_lt : (Real.sqrt 7)⁻¹ < 2 / 5 := by
    have h := (inv_lt_inv₀ hs7_pos (by norm_num)).mpr hs7_gt
    norm_num at h
    exact h
  dsimp only [ceParamT]
  exact ⟨by linarith, by linarith⟩

private noncomputable def ceGrad : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, -1]
  | 1 => WithLp.toLp 2 ![1 / 10, 1]
  | _ => WithLp.toLp 2 ![-1 / 2, 0]

private lemma ce_step12 (b : Bool) :
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, 1 / 2]
    let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2 + ceParamT, 1 / 2 - ceParamT]
    let traj := diagGradaGradGenTraj b antiDiagSegment 1 10 0 1 2 x₀ ceGrad
    (traj 1).x = x₁ ∧
    (traj 1).m = WithLp.toLp 2 ![1 / 2, -1 / 2] ∧
    (traj 2).alpha 0 = 1 ∧
    (traj 2).gamma 0 = Real.sqrt (149 / 100) ∧
    (traj 2).alpha 1 = 7 ∧
    (traj 2).gamma 1 = 1 ∧
    (traj 2).z = x₂ ∧
    (traj 2).x = x₂ ∧
    (traj 2).m = WithLp.toLp 2 ![-ceParamT / Real.sqrt (149 / 100), Real.sqrt 7 * ceParamT] := by
  dsimp only
  set x₀ : EuclideanSpace ℝ (Fin 2) := 0
  set x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, 1 / 2]
  set x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2 + ceParamT, 1 / 2 - ceParamT]
  set traj := diagGradaGradGenTraj b antiDiagSegment 1 10 0 1 2 x₀ ceGrad
  obtain ⟨ht_gt, ht_lt⟩ := ceParamT_bounds
  have hs149_lt : Real.sqrt (149 / 100) < 13 / 10 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hA0 : ∀ i : Fin 2, diagGradaGradA b antiDiagSegment 1 10 0 1 2 x₀ ceGrad 0 i = 1 := by
    intro i; fin_cases i <;> simp [diagGradaGradA_def]
  have hz1 : (traj 1).z = x₁ := by
    rw [diagGradaGrad_z_succ]
    have hin : (traj 0).z -
        diagMul (diagInv (diagGradaGradA b antiDiagSegment 1 10 0 1 2 x₀ ceGrad 0)) (ceGrad 0) =
        WithLp.toLp 2 ![0, 1] := by
      ext i; fin_cases i <;> simp [traj, hA0, x₀, ceGrad]
    rw [hin]
    simpa [x₁] using metricProj_antiDiagSegment_eq 0 1 (by norm_num) (by norm_num)
  have hx1 : (traj 1).x = x₁ := by
    rw [diagGradaGrad_x_succ, hz1]
    ext i; fin_cases i <;> simp [x₁]
  have hm1 : (traj 1).m = WithLp.toLp 2 ![1 / 2, -1 / 2] := by
    rw [diagGradaGrad_m_succ, hx1]
    ext i; fin_cases i <;> simp [hA0, x₀, x₁] <;> norm_num
  have hγ1_ne : ∀ i : Fin 2, (traj 1).gamma i ≠ 2 := by
    intro i; fin_cases i <;> simp [traj]
  have hraw1_0 :
      diagGradaGradRawV b 10 2 1 1 ((traj 1).gamma 0) (ceGrad 1 0) ((traj 1).m 0) = -49 / 100 := by
    simp [diagGradaGradRawV_def, hγ1_ne 0, hm1, ceGrad]
    norm_num
  have hraw1_1 :
      diagGradaGradRawV b 10 2 1 1 ((traj 1).gamma 1) (ceGrad 1 1) ((traj 1).m 1) = 6 := by
    simp [diagGradaGradRawV_def, hγ1_ne 1, hm1, ceGrad]
    norm_num
  have hα2_0 : (traj 2).alpha 0 = 1 := by
    dsimp only [traj]
    rw [diagGradaGradGenTraj_succ, diagGradaGradStep_alpha,
      diagGradaGradNextAlpha_of_neg (by linarith)]
    simp
  have hγ2_0 : (traj 2).gamma 0 = Real.sqrt (149 / 100) := by
    dsimp only [traj]
    rw [diagGradaGradGenTraj_succ, diagGradaGradStep_gamma,
      diagGradaGradNextGamma_of_neg (by linarith)]
    have hα1_0 : (diagGradaGradGenTraj b antiDiagSegment 1 10 0 1 2 x₀ ceGrad 1).alpha 0 = 1 := by
      simp
    have hγ1_0 : (diagGradaGradGenTraj b antiDiagSegment 1 10 0 1 2 x₀ ceGrad 1).gamma 0 = 1 := by
      simp
    have hclip : diagGradaGradClipV b 10 2 1 1
        ((diagGradaGradGenTraj b antiDiagSegment 1 10 0 1 2 x₀ ceGrad 1).alpha 0)
        ((diagGradaGradGenTraj b antiDiagSegment 1 10 0 1 2 x₀ ceGrad 1).gamma 0)
        (ceGrad 1 0)
        ((diagGradaGradGenTraj b antiDiagSegment 1 10 0 1 2 x₀ ceGrad 1).m 0) = -49 / 100 := by
      change diagGradaGradClipV b 10 2 1 1 ((traj 1).alpha 0) ((traj 1).gamma 0)
        (ceGrad 1 0) ((traj 1).m 0) = -49 / 100
      rw [diagGradaGradClipV_def, hraw1_0]
      dsimp only
      split_ifs with h0
      · linarith
      · simp only [hm1, ceGrad, Matrix.cons_val_zero]
        rw [show (traj 1).alpha 0 = 1 from hα1_0]
        norm_num
    rw [hclip, hα1_0, hγ1_0]
    have h149 : (1 : ℝ) - (-49 / 100) / 1 = 149 / 100 := by norm_num
    rw [h149, one_mul, min_eq_left (by linarith)]
  have hα2_1 : (traj 2).alpha 1 = 7 := by
    dsimp only [traj]
    rw [diagGradaGradGenTraj_succ, diagGradaGradStep_alpha,
      diagGradaGradNextAlpha_of_nonneg (by linarith)]
    have hα1_1 : (diagGradaGradGenTraj b antiDiagSegment 1 10 0 1 2 x₀ ceGrad 1).alpha 1 = 1 := by
      simp
    rw [hα1_1, hraw1_1]
    norm_num
  have hγ2_1 : (traj 2).gamma 1 = 1 := by
    dsimp only [traj]
    rw [diagGradaGradGenTraj_succ, diagGradaGradStep_gamma,
      diagGradaGradNextGamma_of_nonneg (by linarith)]
    simp
  have hA1_0 : diagGradaGradA b antiDiagSegment 1 10 0 1 2 x₀ ceGrad 1 0 =
      (Real.sqrt (149 / 100))⁻¹ := by
    have h1 : diagGradaGradA b antiDiagSegment 1 10 0 1 2 x₀ ceGrad 1 0 =
        Real.sqrt ((traj 2).alpha 0) / (traj 2).gamma 0 := rfl
    rw [h1, hα2_0, hγ2_0, Real.sqrt_one, one_div]
  have hA1_1 : diagGradaGradA b antiDiagSegment 1 10 0 1 2 x₀ ceGrad 1 1 = Real.sqrt 7 := by
    have h1 : diagGradaGradA b antiDiagSegment 1 10 0 1 2 x₀ ceGrad 1 1 =
        Real.sqrt ((traj 2).alpha 1) / (traj 2).gamma 1 := rfl
    rw [h1, hα2_1, hγ2_1, div_one]
  have hz2 : (traj 2).z = x₂ := by
    rw [diagGradaGrad_z_succ]
    have hin : (traj 1).z -
        diagMul (diagInv (diagGradaGradA b antiDiagSegment 1 10 0 1 2 x₀ ceGrad 1)) (ceGrad 1) =
        WithLp.toLp 2 ![-1 / 2 - Real.sqrt (149 / 100) / 10, 1 / 2 - (Real.sqrt 7)⁻¹] := by
      ext i
      fin_cases i
      · simp only [PiLp.sub_apply, hz1, x₁, diagMul_apply, diagInv_apply, ceGrad]
        change -1 / 2 - (diagGradaGradA b antiDiagSegment 1 10 0 1 2 x₀ ceGrad 1 0)⁻¹ *
          ![1 / 10, 1] 0 = ![-1 / 2 - Real.sqrt (149 / 100) / 10, 1 / 2 - (Real.sqrt 7)⁻¹] 0
        rw [hA1_0, inv_inv]
        norm_num
        ring
      · simp only [PiLp.sub_apply, hz1, x₁, diagMul_apply, diagInv_apply, ceGrad]
        change 1 / 2 - (diagGradaGradA b antiDiagSegment 1 10 0 1 2 x₀ ceGrad 1 1)⁻¹ *
          ![1 / 10, 1] 1 = ![-1 / 2 - Real.sqrt (149 / 100) / 10, 1 / 2 - (Real.sqrt 7)⁻¹] 1
        rw [hA1_1]
        norm_num
    rw [hin]
    have hmid : ((-1 / 2 - Real.sqrt (149 / 100) / 10) - (1 / 2 - (Real.sqrt 7)⁻¹)) / 2 =
        -1 / 2 + ceParamT := by
      dsimp only [ceParamT]; ring
    have hproj := metricProj_antiDiagSegment_eq
      (-1 / 2 - Real.sqrt (149 / 100) / 10) (1 / 2 - (Real.sqrt 7)⁻¹)
      (by rw [hmid]; linarith) (by rw [hmid]; linarith)
    rw [hmid] at hproj
    convert hproj using 2
    ext i
    fin_cases i
    · rfl
    · change 1 / 2 - ceParamT =
        -(-1 / 2 - Real.sqrt (149 / 100) / 10 - (1 / 2 - (Real.sqrt 7)⁻¹)) / 2
      dsimp only [ceParamT]
      ring
  have hx2 : (traj 2).x = x₂ := by
    rw [diagGradaGrad_x_succ, hz2]
    ext i; fin_cases i <;> simp
  have hm2 : (traj 2).m =
      WithLp.toLp 2 ![-ceParamT / Real.sqrt (149 / 100), Real.sqrt 7 * ceParamT] := by
    rw [diagGradaGrad_m_succ, hx1, hx2]
    ext i
    fin_cases i
    · simp only [diagMul_apply, PiLp.sub_apply, x₁, x₂]
      change diagGradaGradA b antiDiagSegment 1 10 0 1 2 x₀ ceGrad 1 0 *
        (![-1 / 2, 1 / 2] 0 - ![-1 / 2 + ceParamT, 1 / 2 - ceParamT] 0) =
        ![-ceParamT / Real.sqrt (149 / 100), Real.sqrt 7 * ceParamT] 0
      rw [hA1_0]
      simp only [Matrix.cons_val_zero]
      ring
    · simp only [diagMul_apply, PiLp.sub_apply, x₁, x₂]
      change diagGradaGradA b antiDiagSegment 1 10 0 1 2 x₀ ceGrad 1 1 *
        (![-1 / 2, 1 / 2] 1 - ![-1 / 2 + ceParamT, 1 / 2 - ceParamT] 1) =
        ![-ceParamT / Real.sqrt (149 / 100), Real.sqrt 7 * ceParamT] 1
      rw [hA1_1]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
  exact ⟨hx1, hm1, hα2_0, hγ2_0, hα2_1, hγ2_1, hz2, hx2, hm2⟩

private lemma ce_obj_exists :
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, 1 / 2]
    let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2 + ceParamT, 1 / 2 - ceParamT]
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      ConvexOn ℝ Set.univ f ∧
      f x₂ = 0 ∧
      f x₁ = ceParamT / 2 ∧
      (∀ x, f x₂ ≤ f x) ∧
      (∀ b : Bool, ∀ k ≤ 2,
        ceGrad k ∈ Optimization.hilbertSubdiff f
          ((diagGradaGradGenTraj b antiDiagSegment 1 10 0 1 2 x₀ ceGrad k).x)) := by
  dsimp only
  set x₀ : EuclideanSpace ℝ (Fin 2) := 0
  set x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, 1 / 2]
  set x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2 + ceParamT, 1 / 2 - ceParamT]
  obtain ⟨ht_gt, ht_lt⟩ := ceParamT_bounds
  let f₁ : ℝ := ⟪ceGrad 2, x₁ - x₂⟫_ℝ
  have hf₁_eq : f₁ = ceParamT / 2 := by
    dsimp only [f₁]
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, ceGrad, x₁, x₂,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  let f₀ : ℝ := max (0 : ℝ) (max ⟪ceGrad 2, x₀ - x₂⟫_ℝ (f₁ + ⟪ceGrad 1, x₀ - x₁⟫_ℝ))
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    max (0 : ℝ) (max ⟪ceGrad 2, x - x₂⟫_ℝ
      (max (f₁ + ⟪ceGrad 1, x - x₁⟫_ℝ) (f₀ + ⟪ceGrad 0, x - x₀⟫_ℝ)))
  have hg0_2 : ⟪ceGrad 0, x₂ - x₀⟫_ℝ = ceParamT - 1 / 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.zero_apply, ceGrad, x₀, x₂,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hg0_1 : ⟪ceGrad 0, x₁ - x₀⟫_ℝ = -1 / 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.zero_apply, ceGrad, x₀, x₁,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hg2_0 : ⟪ceGrad 2, x₀ - x₂⟫_ℝ = -(1 / 2 - ceParamT) / 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.zero_apply, ceGrad, x₀, x₂,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hg1_0 : ⟪ceGrad 1, x₀ - x₁⟫_ℝ = -9 / 20 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.zero_apply, ceGrad, x₀, x₁,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hf₀_le : f₀ ≤ 1 / 4 := by
    dsimp only [f₀]
    rw [hf₁_eq, hg2_0, hg1_0]
    exact max_le (by norm_num) (max_le (by linarith) (by linarith))
  have hf_conv : ConvexOn ℝ Set.univ f := by
    have heq : f = fun x : EuclideanSpace ℝ (Fin 2) ↦
        max (0 : ℝ) (max (-⟪ceGrad 2, x₂⟫_ℝ + ⟪ceGrad 2, x⟫_ℝ)
          (max ((f₁ - ⟪ceGrad 1, x₁⟫_ℝ) + ⟪ceGrad 1, x⟫_ℝ)
            ((f₀ - ⟪ceGrad 0, x₀⟫_ℝ) + ⟪ceGrad 0, x⟫_ℝ))) := by
      ext x
      simp only [f, inner_sub_right]
      ring_nf
    rw [heq]
    exact fourAffineMax_convexOn (f₀ - ⟪ceGrad 0, x₀⟫_ℝ) (f₁ - ⟪ceGrad 1, x₁⟫_ℝ)
      (-⟪ceGrad 2, x₂⟫_ℝ) (ceGrad 0) (ceGrad 1) (ceGrad 2)
  have hf_x₂ : f x₂ = 0 := by
    have h1 : ⟪ceGrad 2, x₂ - x₂⟫_ℝ ≤ 0 := by simp
    have h2 : f₁ + ⟪ceGrad 1, x₂ - x₁⟫_ℝ ≤ 0 := by
      rw [hf₁_eq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, ceGrad, x₁, x₂,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
    have h0_le : f₀ + ⟪ceGrad 0, x₂ - x₀⟫_ℝ ≤ 0 := by linarith
    dsimp only [f]
    rw [max_eq_left (max_le h1 (max_le h2 h0_le))]
  have hf_x₁ : f x₁ = ceParamT / 2 := by
    have h0_nn : 0 ≤ f₁ := by linarith
    have h0_le : f₀ + ⟪ceGrad 0, x₁ - x₀⟫_ℝ ≤ f₁ := by linarith
    have h1_self : f₁ + ⟪ceGrad 1, x₁ - x₁⟫_ℝ = f₁ := by simp
    have hmax1 : max (f₁ + ⟪ceGrad 1, x₁ - x₁⟫_ℝ) (f₀ + ⟪ceGrad 0, x₁ - x₀⟫_ℝ) = f₁ := by
      rw [h1_self, max_eq_left h0_le]
    have hmax2 :
        max ⟪ceGrad 2, x₁ - x₂⟫_ℝ (max (f₁ + ⟪ceGrad 1, x₁ - x₁⟫_ℝ) (f₀ + ⟪ceGrad 0, x₁ - x₀⟫_ℝ)) =
          f₁ := by
      rw [hmax1]
      exact max_eq_right le_rfl
    dsimp only [f]
    rw [hmax2, max_eq_right h0_nn, hf₁_eq]
  have hf_x₀ : f x₀ = f₀ := by
    have h1 : 0 ≤ f₀ := le_max_left _ _
    have h2 : ⟪ceGrad 2, x₀ - x₂⟫_ℝ ≤ f₀ := (le_max_left _ _).trans (le_max_right _ _)
    have h3 : f₁ + ⟪ceGrad 1, x₀ - x₁⟫_ℝ ≤ f₀ := (le_max_right _ _).trans (le_max_right _ _)
    have h4 : f₀ + ⟪ceGrad 0, x₀ - x₀⟫_ℝ = f₀ := by simp
    dsimp only [f]
    rw [h4, max_eq_right h3, max_eq_right h2, max_eq_right h1]
  refine ⟨f, hf_conv, hf_x₂, hf_x₁, fun _ ↦ hf_x₂ ▸ le_max_left _ _, fun b k hk ↦ ?_⟩
  obtain ⟨hx1, _, _, _, _, _, _, hx2, _⟩ := ce_step12 b
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y
  rcases Nat.le_succ_iff.mp hk with hk1 | rfl
  · rcases Nat.le_succ_iff.mp hk1 with hk0 | rfl
    · obtain rfl := Nat.le_zero.mp hk0
      have hx0_eq : (diagGradaGradGenTraj b antiDiagSegment 1 10 0 1 2 x₀ ceGrad 0).x = x₀ := rfl
      rw [hx0_eq, hf_x₀]
      exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    · rw [hx1, hf_x₁, ← hf₁_eq]
      exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  · rw [hx2, hf_x₂, zero_add]
    exact (le_max_left _ _).trans (le_max_right _ _)

/-- **Counterexample to Lemma 6 (`lem:onestep`, `adaptive2022.tex:556–565`) on non-separable
compact convex domains**: on `X = {x ∈ ℝ² | x₀ + x₁ = 0, -1 ≤ x₀ ≤ 1}` with `γ₀ = 1`, `D_∞ = 2`,
`G_∞ = 1`, `β = 0`, `ρ = 10`, convex objective `f : ℝ² → ℝ` globally minimized on `ℝ²` (and on
`X`) at `x_* = x_2`, and deterministic subgradients `g_k ∈ ∂f(x_k)` (`‖g_k‖_∞ ≤ G_∞`), both
`diagGradaGradTraj` and `diagGradaGradPaperTraj` violate the one-step descent inequality of
Lemma 6 at step `k = 2`. -/
theorem nonseparable_onestep_counterexample :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ xStar : EuclideanSpace ℝ (Fin 2)) (g : ℕ → EuclideanSpace ℝ (Fin 2)),
      X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧
      ConvexOn ℝ Set.univ f ∧
      x₀ ∈ X ∧ xStar ∈ X ∧
      (∀ x ∈ X, ∀ i : Fin 2, |x i - xStar i| ≤ (2 : ℝ)) ∧
      (∀ x ∈ X, f xStar ≤ f x) ∧
      (∀ x, f xStar ≤ f x) ∧
      (∀ k (i : Fin 2), |g k i| ≤ (1 : ℝ)) ∧
      (∀ b : Bool, ∀ k ≤ 2,
        g k ∈ Optimization.hilbertSubdiff f
          ((diagGradaGradGenTraj b X 1 10 0 1 2 x₀ g k).x)) ∧
      (∀ b : Bool,
        let traj := diagGradaGradGenTraj b X 1 10 0 1 2 x₀ g
        let A := diagGradaGradA b X 1 10 0 1 2 x₀ g
        ¬ (2 * (f (traj 2).x - f xStar) ≤
          diagNormSq (A 2) ((traj 2).z - xStar) -
            diagNormSq (A 2) ((traj 3).z - xStar) -
            10 * (f (traj 2).x - f xStar) + 10 * (f (traj 1).x - f xStar) +
            (diagNormSq (diagInv (A 2)) (g 2) -
              10 * diagInner (diagInv (A 1)) (g 2) (traj 2).m))) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, 1 / 2]
  let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2 + ceParamT, 1 / 2 - ceParamT]
  obtain ⟨ht_gt, ht_lt⟩ := ceParamT_bounds
  obtain ⟨f, hf_conv, hf_x₂, hf_x₁, hf_min, hsubgrad⟩ := ce_obj_exists
  have hs149_pos : 0 < Real.sqrt (149 / 100) := Real.sqrt_pos.mpr (by norm_num)
  have hs149_gt : (12 / 10 : ℝ) < Real.sqrt (149 / 100) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs149_lt : Real.sqrt (149 / 100) < 13 / 10 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs7_gt : (5 / 2 : ℝ) < Real.sqrt 7 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  refine ⟨antiDiagSegment, f, x₀, x₂, ceGrad, antiDiagSegment_nonempty, antiDiagSegment_isClosed,
    antiDiagSegment_convex, hf_conv, by simp [antiDiagSegment, x₀],
    ⟨by norm_num [x₂], by simp only [x₂, Matrix.cons_val_zero]; exact ⟨by linarith, by linarith⟩⟩,
    ?_, fun x _ ↦ hf_min x, hf_min,
    fun k i ↦ by rcases k with _ | _ | k <;> fin_cases i <;> norm_num [ceGrad],
    hsubgrad, ?_⟩
  · intro x hx i
    fin_cases i
    · change |x 0 - (-1 / 2 + ceParamT)| ≤ 2
      exact abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
    · change |x 1 - (1 / 2 - ceParamT)| ≤ 2
      have hx1 : x 1 = -x 0 := by linarith [hx.1]
      rw [hx1]
      exact abs_le.mpr ⟨by linarith [hx.2.2], by linarith [hx.2.1]⟩
  · intro b hle
    set traj := diagGradaGradGenTraj b antiDiagSegment 1 10 0 1 2 x₀ ceGrad
    set A := diagGradaGradA b antiDiagSegment 1 10 0 1 2 x₀ ceGrad
    obtain ⟨hx1, _, hα2_0, hγ2_0, hα2_1, hγ2_1, hz2, hx2, hm2⟩ := ce_step12 b
    have hA1_0 : A 1 0 = (Real.sqrt (149 / 100))⁻¹ := by
      have h1 : A 1 0 = Real.sqrt ((traj 2).alpha 0) / (traj 2).gamma 0 := rfl
      rw [h1, hα2_0, hγ2_0, Real.sqrt_one, one_div]
    have hγ2_ne : (traj 2).gamma 0 ≠ 2 := by rw [hγ2_0]; linarith
    have hm2_0 : (traj 2).m 0 = -ceParamT / Real.sqrt (149 / 100) := by
      rw [hm2]; rfl
    have hraw2_0 :
        diagGradaGradRawV b 10 2 1 2 ((traj 2).gamma 0) (ceGrad 2 0) ((traj 2).m 0) < 0 := by
      have hraw_eq :
          diagGradaGradRawV b 10 2 1 2 ((traj 2).gamma 0) (ceGrad 2 0) ((traj 2).m 0) =
            1 / 4 - 5 * ceParamT / Real.sqrt (149 / 100) := by
        simp only [diagGradaGradRawV_def, hm2_0]
        split_ifs <;> first
          | omega
          | contradiction
          | exact absurd ‹_ ∧ _›.2 hγ2_ne
          | (simp only [ceGrad, Matrix.cons_val_zero]; ring)
      have hdiv : (5 * (1 / 10 : ℝ)) / (13 / 10) < 5 * ceParamT / Real.sqrt (149 / 100) := by
        have h1 : (5 * (1 / 10 : ℝ)) / (13 / 10) < (5 * ceParamT) / (13 / 10) :=
          div_lt_div_of_pos_right (by linarith) (by norm_num)
        have h2 : (5 * ceParamT) / (13 / 10) < (5 * ceParamT) / Real.sqrt (149 / 100) :=
          div_lt_div_of_pos_left (by linarith) hs149_pos hs149_lt
        exact h1.trans h2
      linarith
    have hraw2_1_eq :
        diagGradaGradRawV b 10 2 1 2 ((traj 2).gamma 1) (ceGrad 2 1) ((traj 2).m 1) = 0 := by
      simp [diagGradaGradRawV_def, ceGrad]
    have hraw2_1 :
        0 ≤ diagGradaGradRawV b 10 2 1 2 ((traj 2).gamma 1) (ceGrad 2 1) ((traj 2).m 1) :=
      hraw2_1_eq.ge
    have hα3_0 : (traj 3).alpha 0 = 1 := by
      dsimp only [traj]
      rw [diagGradaGradGenTraj_succ, diagGradaGradStep_alpha,
        diagGradaGradNextAlpha_of_neg hraw2_0.not_ge]
      exact hα2_0
    have hγ3_ge : Real.sqrt (149 / 100) ≤ (traj 3).gamma 0 := by
      rw [← hγ2_0]
      exact (diagGradaGrad_gamma_pos_and_le_Dinf b antiDiagSegment 0 zero_lt_one (by norm_num)
        (by norm_num) zero_lt_one x₀ ceGrad 2 0).2.2
    have hγ3_le : (traj 3).gamma 0 ≤ 2 :=
      (diagGradaGrad_gamma_pos_and_le_Dinf b antiDiagSegment 0 zero_lt_one (by norm_num)
        (by norm_num) zero_lt_one x₀ ceGrad 3 0).2.1
    have hγ3_pos : 0 < (traj 3).gamma 0 := hs149_pos.trans_le hγ3_ge
    have hA2_0_ge : 1 / 2 ≤ A 2 0 := by
      have h1 : A 2 0 = Real.sqrt ((traj 3).alpha 0) / (traj 3).gamma 0 := rfl
      rw [h1, hα3_0, Real.sqrt_one]
      simpa only [one_div] using inv_anti₀ hγ3_pos hγ3_le
    have hA2_0_lt : A 2 0 < 5 / 6 := by
      have h1 : A 2 0 = Real.sqrt ((traj 3).alpha 0) / (traj 3).gamma 0 := rfl
      rw [h1, hα3_0, Real.sqrt_one, one_div]
      have h := inv_anti₀ hs149_pos hγ3_ge
      have hgt' : (5 / 6 : ℝ)⁻¹ < Real.sqrt (149 / 100) := by linarith
      have h2 : (Real.sqrt (149 / 100))⁻¹ < 5 / 6 := inv_lt_of_inv_lt₀ (by norm_num) hgt'
      linarith
    have hα3_1 : (traj 3).alpha 1 = 7 := by
      dsimp only [traj]
      rw [diagGradaGradGenTraj_succ, diagGradaGradStep_alpha,
        diagGradaGradNextAlpha_of_nonneg hraw2_1, hraw2_1_eq, add_zero]
      exact hα2_1
    have hγ3_1 : (traj 3).gamma 1 = 1 := by
      dsimp only [traj]
      rw [diagGradaGradGenTraj_succ, diagGradaGradStep_gamma,
        diagGradaGradNextGamma_of_nonneg hraw2_1]
      exact hγ2_1
    have hA2_1 : A 2 1 = Real.sqrt 7 := by
      have h1 : A 2 1 = Real.sqrt ((traj 3).alpha 1) / (traj 3).gamma 1 := rfl
      rw [h1, hα3_1, hγ3_1, div_one]
    have hA2_0_pos : 0 < A 2 0 := by linarith
    have hs_hi : -1 / 2 + ceParamT + (4 * A 2 0)⁻¹ ≤ 1 := by
      have h1 : 2 ≤ 4 * A 2 0 := by linarith
      have h2 : (4 * A 2 0)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
      linarith
    have hz3 : (traj 3).z =
        WithLp.toLp 2 ![-1 / 2 + ceParamT + (4 * A 2 0)⁻¹, 1 / 2 - ceParamT - (4 * A 2 0)⁻¹] := by
      rw [diagGradaGrad_z_succ]
      have hin : (traj 2).z - diagMul (diagInv (A 2)) (ceGrad 2) =
          WithLp.toLp 2 ![-1 / 2 + ceParamT + (2 * A 2 0)⁻¹, 1 / 2 - ceParamT] := by
        ext i
        fin_cases i
        · simp only [PiLp.sub_apply, diagMul_apply, diagInv_apply, ceGrad]
          rw [hz2]
          norm_num
        · simp only [PiLp.sub_apply, diagMul_apply, diagInv_apply, ceGrad]
          rw [hz2]
          norm_num
      rw [hin]
      have hmid : ((-1 / 2 + ceParamT + (2 * A 2 0)⁻¹) - (1 / 2 - ceParamT)) / 2 =
          -1 / 2 + ceParamT + (4 * A 2 0)⁻¹ := by ring
      have hinv_pos : 0 < (4 * A 2 0)⁻¹ := by positivity
      have hproj := metricProj_antiDiagSegment_eq
        (-1 / 2 + ceParamT + (2 * A 2 0)⁻¹) (1 / 2 - ceParamT)
        (by rw [hmid]; linarith) (by rw [hmid]; exact hs_hi)
      rw [hmid] at hproj
      convert hproj using 2
      ext i; fin_cases i <;> simp; ring
    have hcancel : 10 * (f (traj 2).x - f x₂) + 10 * (f (traj 1).x - f x₂) -
        10 * diagInner (diagInv (A 1)) (ceGrad 2) (traj 2).m = 0 := by
      rw [hx1, hx2, hf_x₁, hf_x₂]
      have hinner_eq : diagInner (diagInv (A 1)) (ceGrad 2) (traj 2).m = ceParamT / 2 := by
        dsimp only [traj]
        rw [diagInner_def, Fin.sum_univ_two, hm2]
        simp only [diagInv_apply, ceGrad, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        rw [hA1_0, inv_inv]
        field_simp [hs149_pos.ne']
        ring
      rw [hinner_eq]
      ring
    have hnorm_diff :
        diagNormSq (A 2) ((traj 2).z - x₂) - diagNormSq (A 2) ((traj 3).z - x₂) +
          diagNormSq (diagInv (A 2)) (ceGrad 2) =
        (3 * A 2 0 - A 2 1) / (16 * A 2 0 ^ 2) := by
      have hz2_sub : diagNormSq (A 2) ((traj 2).z - x₂) = 0 := by
        rw [hz2, sub_self]
        simp
      have hz3_sub : diagNormSq (A 2) ((traj 3).z - x₂) =
          (A 2 0 + A 2 1) / (16 * A 2 0 ^ 2) := by
        rw [diagNormSq_def, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, hz3, x₂, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        field_simp [hA2_0_pos.ne']
        ring
      have hg2_norm : diagNormSq (diagInv (A 2)) (ceGrad 2) = 1 / (4 * A 2 0) := by
        rw [diagNormSq_def, Fin.sum_univ_two]
        simp only [diagInv_apply, ceGrad, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        ring
      rw [hz2_sub, hz3_sub, hg2_norm]
      field_simp [hA2_0_pos.ne']
      ring
    have hdiv_neg : (3 * A 2 0 - A 2 1) / (16 * A 2 0 ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by rw [hA2_1]; linarith) (by positivity)
    have hlhs_zero : 2 * (f (traj 2).x - f x₂) = 0 := by
      rw [hx2, hf_x₂]
      ring
    linarith

end NonseparableCounterexamples

end Papers.arxiv_2206_06900
