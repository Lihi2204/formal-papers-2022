module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Ferrandi, Michiel E. Hochstenbach,
   Natasa Krejic, "A harmonic framework for stepsize selection in gradient methods",
   arXiv:2202.10213, https://arxiv.org/abs/2202.10213. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10213.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Cotangent-Family Target Stepsizes (`COT`)

This module formalizes Section 4.3 of Ferrandi, Hochstenbach, and Krejić (`arXiv:2202.10213`) on
the cotangent-family target choice `τ(θ) = -cos^q(θ) / sin^r(θ)` with `q, r > 0`
(`cotAngleTarget`, `cotTarget`, Eq. (16)):

- Strict monotonicity of `cotAngleTarget` on `(0, π / 2)`, boundary limits at `0⁺` and `(π / 2)⁻`,
  and strict inclusion `∠(s, A s) ∈ (0, π / 2)` for SPD `A` and non-eigenvector `s`.
- Strict antitonicity of `θ ↦ quadTBBStep A s (cotAngleTarget q r θ)` on `(0, π / 2)` and limits
  `β^{BB1}_A(s)` (as `θ → 0⁺`) and `β^{BB2}_A(s)` (as `θ → (π / 2)⁻`).
- Repaired strict BB bracketing `quadBB2Step A s < quadTBBStep A s (cotTarget s (matOp A s) q r) <
  quadBB1Step A s` (`quadTBBStep_cotTarget_bounds`, correcting the reversed signs at
  `harmstep.tex:691`).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Real

namespace Papers.arxiv_2202_10213

section CotangentFamily

variable {n : ℕ}

/-- Cotangent-family target function `τ(θ) = - cos^q(θ) / sin^r(θ)` for `q, r > 0`
(Section 4.3, Eq. (16)). -/
@[expose] noncomputable def cotAngleTarget (q r θ : ℝ) : ℝ :=
  -(Real.cos θ ^ q / Real.sin θ ^ r)

theorem cotAngleTarget_def (q r θ : ℝ) :
    cotAngleTarget q r θ = -(Real.cos θ ^ q / Real.sin θ ^ r) := rfl

@[simp]
theorem cotTarget_eq_cotAngleTarget {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (s y : H) (q r : ℝ) :
    cotTarget s y q r = cotAngleTarget q r (InnerProductGeometry.angle s y) := rfl

theorem cotAngleTarget_neg_of_mem_Ioo {q r θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    cotAngleTarget q r θ < 0 := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
    ⟨lt_trans (by linarith [Real.pi_pos]) hθ.1, hθ.2⟩
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo
    ⟨hθ.1, lt_trans hθ.2 (half_lt_self Real.pi_pos)⟩
  rw [cotAngleTarget_def, neg_lt_zero]
  exact div_pos (Real.rpow_pos_of_pos hcos q) (Real.rpow_pos_of_pos hsin r)

/-- For `q, r > 0`, `θ ↦ -cos^q(θ) / sin^r(θ)` is strictly increasing on `(0, π / 2)`
(Section 4.3). -/
theorem cotAngleTarget_strictMonoOn {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    StrictMonoOn (cotAngleTarget q r) (Set.Ioo 0 (Real.pi / 2)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have hcos₁ : 0 < Real.cos θ₁ := Real.cos_pos_of_mem_Ioo
    ⟨lt_trans (by linarith [Real.pi_pos]) hθ₁.1, hθ₁.2⟩
  have hcos₂ : 0 < Real.cos θ₂ := Real.cos_pos_of_mem_Ioo
    ⟨lt_trans (by linarith [Real.pi_pos]) hθ₂.1, hθ₂.2⟩
  have hsin₁ : 0 < Real.sin θ₁ := Real.sin_pos_of_mem_Ioo
    ⟨hθ₁.1, lt_trans hθ₁.2 (half_lt_self Real.pi_pos)⟩
  have hsin₂ : 0 < Real.sin θ₂ := Real.sin_pos_of_mem_Ioo
    ⟨hθ₂.1, lt_trans hθ₂.2 (half_lt_self Real.pi_pos)⟩
  have hcos_lt : Real.cos θ₂ < Real.cos θ₁ :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hθ₁.1.le
      (le_trans hθ₂.2.le (half_le_self Real.pi_pos.le)) hlt
  have hsin_lt : Real.sin θ₁ < Real.sin θ₂ :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (le_trans (by linarith [Real.pi_pos]) hθ₁.1.le) hθ₂.2.le hlt
  have hcos_pow : Real.cos θ₂ ^ q < Real.cos θ₁ ^ q :=
    Real.rpow_lt_rpow hcos₂.le hcos_lt hq
  have hsin_pow : Real.sin θ₁ ^ r < Real.sin θ₂ ^ r :=
    Real.rpow_lt_rpow hsin₁.le hsin_lt hr
  have hdiv : Real.cos θ₂ ^ q / Real.sin θ₂ ^ r < Real.cos θ₁ ^ q / Real.sin θ₁ ^ r :=
    div_lt_div₀ hcos_pow hsin_pow.le (Real.rpow_pos_of_pos hcos₁ q).le
      (Real.rpow_pos_of_pos hsin₁ r)
  rw [cotAngleTarget_def, cotAngleTarget_def]
  exact neg_lt_neg hdiv

/-- As `θ → 0⁺`, `-cos^q(θ) / sin^r(θ) → -∞` for `q, r > 0` (Section 4.3). -/
theorem tendsto_cotAngleTarget_zero_right {q r : ℝ} (hr : 0 < r) :
    Tendsto (cotAngleTarget q r) (nhdsWithin 0 (Set.Ioi 0)) atBot := by
  have hcos_lim : Tendsto (fun θ : ℝ ↦ Real.cos θ ^ q) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h1 : ContinuousAt (fun θ : ℝ ↦ Real.cos θ ^ q) 0 :=
      Real.continuous_cos.continuousAt.rpow continuousAt_const (Or.inl (by simp))
    simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
  have hsin_lim : Tendsto (fun θ : ℝ ↦ Real.sin θ ^ r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 : ContinuousAt (fun θ : ℝ ↦ Real.sin θ ^ r) 0 :=
      Real.continuous_sin.continuousAt.rpow continuousAt_const (Or.inr hr)
    simpa [Real.zero_rpow hr.ne'] using h1.tendsto.mono_left nhdsWithin_le_nhds
  have hsin_pos : ∀ᶠ θ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < Real.sin θ ^ r := by
    have hmem : Set.Ioo 0 (Real.pi / 2) ∈ nhdsWithin 0 (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (half_pos Real.pi_pos)
    filter_upwards [hmem] with θ hθ
    exact Real.rpow_pos_of_pos
      (Real.sin_pos_of_mem_Ioo ⟨hθ.1, lt_trans hθ.2 (half_lt_self Real.pi_pos)⟩) r
  have hsin_nhdsGT : Tendsto (fun θ : ℝ ↦ Real.sin θ ^ r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsin_lim hsin_pos
  have hinv_top : Tendsto (fun θ : ℝ ↦ (Real.sin θ ^ r)⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsin_nhdsGT
  have hquot_top : Tendsto (fun θ : ℝ ↦ Real.cos θ ^ q / Real.sin θ ^ r)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa only [div_eq_mul_inv] using
      Filter.Tendsto.pos_mul_atTop zero_lt_one hcos_lim hinv_top
  change Tendsto (fun θ : ℝ ↦ -(Real.cos θ ^ q / Real.sin θ ^ r))
    (nhdsWithin 0 (Set.Ioi 0)) atBot
  exact tendsto_neg_atTop_atBot.comp hquot_top

/-- As `θ → (π / 2)⁻`, `-cos^q(θ) / sin^r(θ) → 0` for `q > 0` (Section 4.3). -/
theorem tendsto_cotAngleTarget_pi_div_two_left {q r : ℝ} (hq : 0 < q) :
    Tendsto (cotAngleTarget q r) (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds 0) := by
  have hcos_lim : Tendsto (fun θ : ℝ ↦ Real.cos θ ^ q)
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds 0) := by
    have h1 : ContinuousAt (fun θ : ℝ ↦ Real.cos θ ^ q) (Real.pi / 2) :=
      Real.continuous_cos.continuousAt.rpow continuousAt_const (Or.inr hq)
    simpa [Real.zero_rpow hq.ne'] using h1.tendsto.mono_left nhdsWithin_le_nhds
  have hsin_lim : Tendsto (fun θ : ℝ ↦ Real.sin θ ^ r)
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds 1) := by
    have h1 : ContinuousAt (fun θ : ℝ ↦ Real.sin θ ^ r) (Real.pi / 2) :=
      Real.continuous_sin.continuousAt.rpow continuousAt_const (Or.inl (by simp))
    simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
  change Tendsto (fun θ : ℝ ↦ -(Real.cos θ ^ q / Real.sin θ ^ r))
    (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds 0)
  simpa using (hcos_lim.div hsin_lim one_ne_zero).neg

/-- For SPD `A` and non-eigenvector `s`, the angle `∠(s, A s)` lies strictly in `(0, π / 2)`
(Section 4.3). -/
theorem angle_map_mem_Ioo {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    InnerProductGeometry.angle s (matOp A s) ∈ Set.Ioo 0 (Real.pi / 2) := by
  set θ := InnerProductGeometry.angle s (matOp A s)
  have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr hs.ne_zero
  have hy0 : 0 < ‖matOp A s‖ := norm_pos_iff.mpr hs.map_ne_zero
  have hsy : 0 < ⟪s, matOp A s⟫_ℝ := hs.inner_pos hA
  have hcos_pos : 0 < Real.cos θ := by
    rw [InnerProductGeometry.cos_angle]
    exact div_pos hsy (mul_pos hs0 hy0)
  have hcos_lt_one : Real.cos θ < 1 := by
    have hsq : Real.cos θ ^ 2 < 1 := by
      rw [InnerProductGeometry.cos_angle, div_pow, mul_pow,
        ← real_inner_self_eq_norm_sq s, ← real_inner_self_eq_norm_sq (matOp A s),
        div_lt_one (mul_pos (real_inner_self_pos.mpr hs.ne_zero)
          (real_inner_self_pos.mpr hs.map_ne_zero))]
      exact hs.inner_sq_lt
    nlinarith [hcos_pos]
  refine ⟨?_, ?_⟩
  · refine lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) fun h0 ↦ ?_
    rw [← h0, Real.cos_zero] at hcos_lt_one
    exact lt_irrefl 1 hcos_lt_one
  · by_contra hle
    push Not at hle
    have hcos_le : Real.cos θ ≤ 0 := by
      have h1 := Real.cos_le_cos_of_nonneg_of_le_pi
        (by positivity : 0 ≤ Real.pi / 2) (InnerProductGeometry.angle_le_pi s (matOp A s)) hle
      simpa only [Real.cos_pi_div_two] using h1
    linarith

private theorem quadTBBStep_sub_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) (τ₁ τ₂ : ℝ)
    (hd₁ : ⟪matOp A s, matOp A s⟫_ℝ - τ₁ * ⟪s, matOp A s⟫_ℝ ≠ 0)
    (hd₂ : ⟪matOp A s, matOp A s⟫_ℝ - τ₂ * ⟪s, matOp A s⟫_ℝ ≠ 0) :
    quadTBBStep A s τ₂ - quadTBBStep A s τ₁ =
      ((τ₁ - τ₂) * (⟪s, s⟫_ℝ * ⟪matOp A s, matOp A s⟫_ℝ - ⟪s, matOp A s⟫_ℝ ^ 2)) /
        ((⟪matOp A s, matOp A s⟫_ℝ - τ₂ * ⟪s, matOp A s⟫_ℝ) *
          (⟪matOp A s, matOp A s⟫_ℝ - τ₁ * ⟪s, matOp A s⟫_ℝ)) := by
  have hsymm : ⟪matOp A s, s⟫_ℝ = ⟪s, matOp A s⟫_ℝ := real_inner_comm _ _
  rw [quadTBBStep_eq_shifted_quad, quadTBBStep_eq_shifted_quad, hsymm]
  have hprod : (⟪matOp A s, matOp A s⟫_ℝ - τ₂ * ⟪s, matOp A s⟫_ℝ) *
      (⟪matOp A s, matOp A s⟫_ℝ - τ₁ * ⟪s, matOp A s⟫_ℝ) ≠ 0 :=
    mul_ne_zero hd₂ hd₁
  rw [div_sub_div _ _ hd₂ hd₁, div_eq_div_iff hprod hprod]
  ring

private theorem quadTBBStep_strictAntiOn_Iic_zero {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    StrictAntiOn (quadTBBStep A s) (Set.Iic 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  have hsy : 0 < ⟪s, matOp A s⟫_ℝ := hs.inner_pos hA
  have hyy : 0 < ⟪matOp A s, matOp A s⟫_ℝ := real_inner_self_pos.mpr hs.map_ne_zero
  have hd₁ : 0 < ⟪matOp A s, matOp A s⟫_ℝ - τ₁ * ⟪s, matOp A s⟫_ℝ := by
    nlinarith [show τ₁ ≤ 0 from hτ₁]
  have hd₂ : 0 < ⟪matOp A s, matOp A s⟫_ℝ - τ₂ * ⟪s, matOp A s⟫_ℝ := by
    nlinarith [show τ₂ ≤ 0 from hτ₂]
  have hdet : 0 < ⟪s, s⟫_ℝ * ⟪matOp A s, matOp A s⟫_ℝ - ⟪s, matOp A s⟫_ℝ ^ 2 :=
    sub_pos.mpr hs.inner_sq_lt
  rw [← sub_lt_zero, quadTBBStep_sub_eq A s τ₁ τ₂ hd₁.ne' hd₂.ne']
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hdet) (mul_pos hd₂ hd₁)

private theorem tendsto_quadTBBStep_atBot_cot {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    Tendsto (quadTBBStep A s) atBot (nhds (quadBB1Step A s)) := by
  have hsy : 0 < ⟪s, matOp A s⟫_ℝ := hs.inner_pos hA
  have hsymm : ⟪matOp A s, s⟫_ℝ = ⟪s, matOp A s⟫_ℝ := real_inner_comm _ _
  have hev : ∀ᶠ τ : ℝ in atBot,
      quadTBBStep A s τ =
        (⟪s, matOp A s⟫_ℝ * τ⁻¹ - ⟪s, s⟫_ℝ) /
          (⟪matOp A s, matOp A s⟫_ℝ * τ⁻¹ - ⟪s, matOp A s⟫_ℝ) := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with τ hτ
    rw [quadTBBStep_eq_shifted_quad, hsymm]
    field_simp [hτ.ne]
  rw [tendsto_congr' hev]
  have hnum : Tendsto (fun τ : ℝ ↦ ⟪s, matOp A s⟫_ℝ * τ⁻¹ - ⟪s, s⟫_ℝ)
      atBot (nhds (-⟪s, s⟫_ℝ)) := by
    have h := ((tendsto_const_nhds (x := ⟪s, matOp A s⟫_ℝ)).mul tendsto_inv_atBot_zero).sub
      (tendsto_const_nhds (x := ⟪s, s⟫_ℝ))
    simpa only [mul_zero, zero_sub] using h
  have hden : Tendsto (fun τ : ℝ ↦ ⟪matOp A s, matOp A s⟫_ℝ * τ⁻¹ - ⟪s, matOp A s⟫_ℝ)
      atBot (nhds (-⟪s, matOp A s⟫_ℝ)) := by
    have h := ((tendsto_const_nhds (x := ⟪matOp A s, matOp A s⟫_ℝ)).mul
      tendsto_inv_atBot_zero).sub (tendsto_const_nhds (x := ⟪s, matOp A s⟫_ℝ))
    simpa only [mul_zero, zero_sub] using h
  have hlim : (-⟪s, s⟫_ℝ) / (-⟪s, matOp A s⟫_ℝ) = quadBB1Step A s := by
    rw [quadBB1Step_def, neg_div_neg_eq]
  rw [← hlim]
  exact hnum.div hden (neg_ne_zero.mpr hsy.ne')

private theorem tendsto_quadTBBStep_zero_cot {A : Matrix (Fin n) (Fin n) ℝ}
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    Tendsto (quadTBBStep A s) (nhds 0) (nhds (quadBB2Step A s)) := by
  have hyy : 0 < ⟪matOp A s, matOp A s⟫_ℝ := real_inner_self_pos.mpr hs.map_ne_zero
  have hsymm : ⟪matOp A s, s⟫_ℝ = ⟪s, matOp A s⟫_ℝ := real_inner_comm _ _
  have hrew : ∀ τ : ℝ, quadTBBStep A s τ =
      (⟪s, matOp A s⟫_ℝ - τ * ⟪s, s⟫_ℝ) /
        (⟪matOp A s, matOp A s⟫_ℝ - τ * ⟪s, matOp A s⟫_ℝ) := fun τ ↦ by
    rw [quadTBBStep_eq_shifted_quad, hsymm]
  have hnum : Tendsto (fun τ : ℝ ↦ ⟪s, matOp A s⟫_ℝ - τ * ⟪s, s⟫_ℝ)
      (nhds 0) (nhds ⟪s, matOp A s⟫_ℝ) := by
    have hcont : Continuous (fun τ : ℝ ↦ ⟪s, matOp A s⟫_ℝ - τ * ⟪s, s⟫_ℝ) :=
      continuous_const.sub (continuous_id.mul continuous_const)
    simpa only [zero_mul, sub_zero] using hcont.continuousAt (x := (0 : ℝ)) |>.tendsto
  have hden : Tendsto (fun τ : ℝ ↦ ⟪matOp A s, matOp A s⟫_ℝ - τ * ⟪s, matOp A s⟫_ℝ)
      (nhds 0) (nhds ⟪matOp A s, matOp A s⟫_ℝ) := by
    have hcont : Continuous (fun τ : ℝ ↦ ⟪matOp A s, matOp A s⟫_ℝ - τ * ⟪s, matOp A s⟫_ℝ) :=
      continuous_const.sub (continuous_id.mul continuous_const)
    simpa only [zero_mul, sub_zero] using hcont.continuousAt (x := (0 : ℝ)) |>.tendsto
  rw [quadBB2Step_def]
  have hdiv := hnum.div hden hyy.ne'
  rw [tendsto_congr fun τ ↦ hrew τ]
  exact hdiv

/-- Unlabelled Proposition (Section 4.3, part 1): for `q, r > 0` and non-eigenvector `s`,
`θ ↦ β_A(s, -cos^q(θ) / sin^r(θ))` is strictly decreasing on `(0, π / 2)`. -/
theorem quadTBBStep_cotAngleTarget_strictAntiOn {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    StrictAntiOn (fun θ ↦ quadTBBStep A s (cotAngleTarget q r θ)) (Set.Ioo 0 (Real.pi / 2)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  exact quadTBBStep_strictAntiOn_Iic_zero hA hs
    (cotAngleTarget_neg_of_mem_Ioo hθ₁).le
    (cotAngleTarget_neg_of_mem_Ioo hθ₂).le
    (cotAngleTarget_strictMonoOn hq hr hθ₁ hθ₂ hlt)

/-- Unlabelled Proposition (Section 4.3, part 2): as `θ → 0⁺`,
`β_A(s, -cos^q(θ) / sin^r(θ)) → β^{BB1}_A(s)`. -/
theorem tendsto_quadTBBStep_cotAngleTarget_zero_right {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) {r : ℝ} (hr : 0 < r) (q : ℝ) :
    Tendsto (fun θ ↦ quadTBBStep A s (cotAngleTarget q r θ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (quadBB1Step A s)) :=
  (tendsto_quadTBBStep_atBot_cot hA hs).comp (tendsto_cotAngleTarget_zero_right hr)

/-- Unlabelled Proposition (Section 4.3, part 3): as `θ → (π / 2)⁻`,
`β_A(s, -cos^q(θ) / sin^r(θ)) → β^{BB2}_A(s)`. -/
theorem tendsto_quadTBBStep_cotAngleTarget_pi_div_two_left {A : Matrix (Fin n) (Fin n) ℝ}
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) {q : ℝ}
    (hq : 0 < q) (r : ℝ) :
    Tendsto (fun θ ↦ quadTBBStep A s (cotAngleTarget q r θ))
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds (quadBB2Step A s)) :=
  (tendsto_quadTBBStep_zero_cot hs).comp (tendsto_cotAngleTarget_pi_div_two_left hq)

/-- Strict BB1/BB2 bracketing for the cotangent target `τ = -cos^q(∠(s, A s)) / sin^r(∠(s, A s))`
(Section 4.3): `β^{BB2}_A(s) < β_A(s, τ) < β^{BB1}_A(s)`. -/
theorem quadTBBStep_cotTarget_bounds {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) (q r : ℝ) :
    quadBB2Step A s < quadTBBStep A s (cotTarget s (matOp A s) q r) ∧
      quadTBBStep A s (cotTarget s (matOp A s) q r) < quadBB1Step A s := by
  have hθ : InnerProductGeometry.angle s (matOp A s) ∈ Set.Ioo 0 (Real.pi / 2) :=
    angle_map_mem_Ioo hA hs
  have hτ : cotTarget s (matOp A s) q r < 0 := by
    rw [cotTarget_eq_cotAngleTarget]
    exact cotAngleTarget_neg_of_mem_Ioo hθ
  have hsymm : ⟪matOp A s, s⟫_ℝ = ⟪s, matOp A s⟫_ℝ := real_inner_comm _ _
  have hsy : 0 < ⟪s, matOp A s⟫_ℝ := hs.inner_pos hA
  have hyy : 0 < ⟪matOp A s, matOp A s⟫_ℝ := real_inner_self_pos.mpr hs.map_ne_zero
  have hdet : 0 < ⟪s, s⟫_ℝ * ⟪matOp A s, matOp A s⟫_ℝ - ⟪s, matOp A s⟫_ℝ ^ 2 :=
    sub_pos.mpr hs.inner_sq_lt
  have hden : 0 < ⟪matOp A s, matOp A s⟫_ℝ - cotTarget s (matOp A s) q r * ⟪s, matOp A s⟫_ℝ := by
    nlinarith
  constructor
  · rw [← quadTBBStep_zero A s]
    exact quadTBBStep_strictAntiOn_Iic_zero hA hs hτ.le le_rfl hτ
  · rw [← sub_pos, quadBB1Step_def, quadTBBStep_eq_shifted_quad, hsymm]
    have hdiff : ⟪s, s⟫_ℝ / ⟪s, matOp A s⟫_ℝ -
        (⟪s, matOp A s⟫_ℝ - cotTarget s (matOp A s) q r * ⟪s, s⟫_ℝ) /
          (⟪matOp A s, matOp A s⟫_ℝ - cotTarget s (matOp A s) q r * ⟪s, matOp A s⟫_ℝ) =
        (⟪s, s⟫_ℝ * ⟪matOp A s, matOp A s⟫_ℝ - ⟪s, matOp A s⟫_ℝ ^ 2) /
          (⟪s, matOp A s⟫_ℝ *
            (⟪matOp A s, matOp A s⟫_ℝ - cotTarget s (matOp A s) q r * ⟪s, matOp A s⟫_ℝ)) := by
      have hprod : ⟪s, matOp A s⟫_ℝ *
          (⟪matOp A s, matOp A s⟫_ℝ - cotTarget s (matOp A s) q r * ⟪s, matOp A s⟫_ℝ) ≠ 0 :=
        mul_ne_zero hsy.ne' hden.ne'
      rw [div_sub_div _ _ hsy.ne' hden.ne', div_eq_div_iff hprod hprod]
      ring
    rw [hdiff]
    exact div_pos hdet (mul_pos hsy hden)

end CotangentFamily

end Papers.arxiv_2202_10213

end
