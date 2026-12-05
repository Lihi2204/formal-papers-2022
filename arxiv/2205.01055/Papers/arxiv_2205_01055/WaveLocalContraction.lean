module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Eckmann, Farbod Hassani, Hatem
   Zaag, "Instabilities Appearing in Cosmological Effective Field theories: When and How?",
   arXiv:2205.01055, https://arxiv.org/abs/2205.01055 (DOI:
   https://doi.org/10.1088/1361-6544/ace769). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.RealLineMultiplier
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2205_01055.MildWaveDefs

import PaperLib.Analysis.Wave.Duhamel1D
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Local Contraction Operator for Mild Cosmological Wave Solutions

Sets up the Duhamel spatial-velocity contraction operator `phiOp`, its fixed point `fixedVel`,
and the resulting normalized mild local solution with time and space derivatives
(`local_sol_derivs_and_mild`) on `[0, t₀] × ℝ` (`main.tex`,
Section 1 lines 308–311, Appendix B lines 743–747).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01055

open Filter Function MeasureTheory Metric Set TauCeti TauCeti.PDE intervalIntegral
open scoped BoundedContinuousFunction NNReal Topology

/-! ### 1. Slab Clamping and Velocity Integral Operators -/

section ContractionOperators

/-- Clamping map projecting `ℝ` onto `[0, t₀]`. -/
def clampIcc (t₀ s : ℝ) : ℝ := max 0 (min s t₀)

/-- Definitional formula for `clampIcc`. -/
theorem clampIcc_def (t₀ s : ℝ) : clampIcc t₀ s = max 0 (min s t₀) := by rfl

/-- Membership of `clampIcc t₀ s` in `Icc 0 t₀` for `0 ≤ t₀`. -/
theorem clampIcc_mem {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (s : ℝ) : clampIcc t₀ s ∈ Icc 0 t₀ :=
  ⟨le_max_left _ _, max_le ht₀ (min_le_right _ _)⟩

/-- `clampIcc t₀` fixes points already in `Icc 0 t₀`. -/
theorem clampIcc_eq_self {t₀ s : ℝ} (hs : s ∈ Icc 0 t₀) : clampIcc t₀ s = s := by
  rw [clampIcc_def, min_eq_left hs.2, max_eq_right hs.1]

/-- Continuity of `clampIcc t₀`. -/
theorem continuous_clampIcc (t₀ : ℝ) : Continuous (clampIcc t₀) :=
  continuous_const.max (continuous_id.min continuous_const)

/-- Extension of a bounded continuous field on `Icc 0 t₀ × ℝ` to `ℝ × ℝ` by clamping time. -/
def slabExt {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (v : (↥(Icc 0 t₀) × ℝ) →ᵇ ℝ) (s y : ℝ) : ℝ :=
  v (⟨clampIcc t₀ s, clampIcc_mem ht₀ s⟩, y)

/-- Evaluation of `slabExt` on `ℝ × ℝ`. -/
theorem slabExt_apply {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (v : (↥(Icc 0 t₀) × ℝ) →ᵇ ℝ) (s y : ℝ) :
    slabExt ht₀ v s y = v (⟨clampIcc t₀ s, clampIcc_mem ht₀ s⟩, y) := by rfl

/-- On `s ∈ Icc 0 t₀`, `slabExt ht₀ v s y` agrees with `v (⟨s, hs⟩, y)`. -/
theorem slabExt_eq {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (v : (↥(Icc 0 t₀) × ℝ) →ᵇ ℝ)
    {s : ℝ} (hs : s ∈ Icc 0 t₀) (y : ℝ) : slabExt ht₀ v s y = v (⟨s, hs⟩, y) := by
  rw [slabExt_apply]; congr 2; exact Subtype.ext (clampIcc_eq_self hs)

/-- Joint continuity of `slabExt ht₀ v` on `ℝ × ℝ`. -/
theorem continuous_slabExt {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (v : (↥(Icc 0 t₀) × ℝ) →ᵇ ℝ) :
    Continuous (uncurry (slabExt ht₀ v)) :=
  v.continuous.comp (((continuous_clampIcc t₀).comp continuous_fst).subtype_mk _ |>.prodMk
    continuous_snd)

/-- Uniform sup-norm bound on `slabExt`. -/
theorem abs_slabExt_le {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (v : (↥(Icc 0 t₀) × ℝ) →ᵇ ℝ)
    (s y : ℝ) : |slabExt ht₀ v s y| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs, slabExt_apply] using v.norm_coe_le_norm _

/-- Linear spatial velocity $\partial_x (\mathrm{dAlembert}\,f\,g)(t, x)$ expressed in terms of
$f'$ and $g$. -/
def linVel (f' g : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (1 / 2) * (f' (x + t) + f' (x - t) + g (x + t) - g (x - t))

/-- Evaluation of `linVel`. -/
theorem linVel_apply (f' g : ℝ → ℝ) (t x : ℝ) :
    linVel f' g t x = (1 / 2) * (f' (x + t) + f' (x - t) + g (x + t) - g (x - t)) := by rfl

/-- Nonlinear Duhamel velocity contribution $\partial_x (\frac{1}{2} \int_0^t \int_{x-t+s}^{x+t-s}
v(s, y)^2\,\mathrm{d}y\,\mathrm{d}s)$. -/
def duhVel {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (v : (↥(Icc 0 t₀) × ℝ) →ᵇ ℝ) (t x : ℝ) : ℝ :=
  (1 / 2) * ∫ s in (0 : ℝ)..t,
    ((slabExt ht₀ v s (x + t - s)) ^ 2 - (slabExt ht₀ v s (x - t + s)) ^ 2)

/-- Evaluation of `duhVel`. -/
theorem duhVel_apply {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (v : (↥(Icc 0 t₀) × ℝ) →ᵇ ℝ) (t x : ℝ) :
    duhVel ht₀ v t x = (1 / 2) * ∫ s in (0 : ℝ)..t,
      ((slabExt ht₀ v s (x + t - s)) ^ 2 - (slabExt ht₀ v s (x - t + s)) ^ 2) := by rfl

/-- Joint continuity of `linVel f' g` when `f'` and `g` are continuous. -/
theorem continuous_linVel {f' g : ℝ → ℝ} (hf' : Continuous f') (hg : Continuous g) :
    Continuous (uncurry (linVel f' g)) :=
  continuous_const.mul ((((hf'.comp (continuous_snd.add continuous_fst)).add
    (hf'.comp (continuous_snd.sub continuous_fst))).add
    (hg.comp (continuous_snd.add continuous_fst))).sub
    (hg.comp (continuous_snd.sub continuous_fst)))

/-- Joint continuity of `duhVel ht₀.le v` on `[0, t₀ + 1) × ℝ`. -/
theorem continuousOn_duhVel {t₀ : ℝ} (ht₀ : 0 < t₀) (v : (↥(Icc 0 t₀) × ℝ) →ᵇ ℝ) :
    ContinuousOn (uncurry (duhVel ht₀.le v)) (Ico 0 (t₀ + 1) ×ˢ univ) := by
  let F : ℝ → ℝ → ℝ := fun s y ↦ (slabExt ht₀.le v s y) ^ 2
  have hF : ContinuousOn (uncurry F) (Ico 0 (t₀ + 1) ×ˢ univ) :=
    ((continuous_slabExt ht₀.le v).pow 2).continuousOn
  have hW := PDE.contDiffOn_one_waveDuhamel1D (T := t₀ + 1) (by positivity) hF
  have hS : UniqueDiffOn ℝ (Ico 0 (t₀ + 1) ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Ico 0 (t₀ + 1)).prod uniqueDiffOn_univ
  refine ((hW.continuousOn_fderivWithin hS le_rfl).clm_apply
    (continuousOn_const : ContinuousOn (fun _ ↦ ((0, 1) : ℝ × ℝ)) _)).congr fun ⟨t, x⟩ hp ↦ ?_
  have hline : HasDerivWithinAt (fun y : ℝ ↦ (t, y)) (0, 1) univ x := by
    simpa using (((hasDerivAt_const x t).hasFDerivAt.prodMk
      (hasDerivAt_id x).hasFDerivAt).hasFDerivWithinAt (s := univ)).hasDerivWithinAt
  have hd : HasDerivAt (PDE.waveDuhamel1D F t)
      ((fderivWithin ℝ (uncurry (PDE.waveDuhamel1D F)) (Ico 0 (t₀ + 1) ×ˢ univ) (t, x)) (0, 1))
      x :=
    hasDerivWithinAt_univ.1
      (((hW.differentiableOn one_ne_zero (t, x) hp).hasFDerivWithinAt).comp_hasDerivWithinAt x hline
        fun (y : ℝ) _ ↦ (⟨hp.1, trivial⟩ : (t, y) ∈ Ico 0 (t₀ + 1) ×ˢ univ))
  dsimp only [uncurry]
  rw [← hd.deriv, PDE.deriv_waveDuhamel1D_space (T := t₀ + 1) hF hp.1 x, smul_eq_mul, duhVel_apply]
  dsimp [F]; norm_num

/-- Uniform pointwise bound on `linVel f' g`. -/
theorem abs_linVel_le {A B : ℝ} {f' g : ℝ → ℝ}
    (hf'b : ∀ x, |f' x| ≤ A) (hgb : ∀ x, |g x| ≤ B) (t x : ℝ) :
    |linVel f' g t x| ≤ A + B := by
  rw [linVel_apply, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sub_eq_add_neg]
  have h1 := abs_add_le (f' (x + t) + f' (x - t) + g (x + t)) (-g (x - t))
  have h2 := abs_add_le (f' (x + t) + f' (x - t)) (g (x + t))
  have h3 := abs_add_le (f' (x + t)) (f' (x - t))
  rw [abs_neg] at h1; linarith [hf'b (x + t), hf'b (x - t), hgb (x + t), hgb (x - t)]

/-- Uniform pointwise bound on `duhVel ht₀.le v` over `[0, t₀] × ℝ`. -/
theorem abs_duhVel_le {t₀ : ℝ} (ht₀ : 0 < t₀) (v : (↥(Icc 0 t₀) × ℝ) →ᵇ ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 t₀) (x : ℝ) : |duhVel ht₀.le v t x| ≤ ‖v‖ ^ 2 * t₀ := by
  rw [duhVel_apply, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← Real.norm_eq_abs]
  have hint : ‖∫ s in (0 : ℝ)..t,
      ((slabExt ht₀.le v s (x + t - s)) ^ 2 - (slabExt ht₀.le v s (x - t + s)) ^ 2)‖ ≤
      2 * ‖v‖ ^ 2 * |t - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ by
      rw [Real.norm_eq_abs]
      have hsq := abs_sub ((slabExt ht₀.le v s (x + t - s)) ^ 2)
        ((slabExt ht₀.le v s (x - t + s)) ^ 2)
      rw [abs_pow, abs_pow] at hsq
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_slabExt_le ht₀.le v s (x + t - s)) 2
      have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_slabExt_le ht₀.le v s (x - t + s)) 2
      linarith
  rw [sub_zero, abs_of_nonneg ht.1] at hint
  linarith [mul_le_mul_of_nonneg_left ht.2 (sq_nonneg ‖v‖)]

end ContractionOperators

/-! ### 2. Contraction Mapping, Fixed Point, and Local Mild Derivatives -/

section ContractionFixedPoint

/-- Contraction operator `phiOp` on `(↥(Icc 0 t₀) × ℝ) →ᵇ ℝ` solving the fixed-point equation
$v = \partial_x u$ for the normalized nonlinear wave Duhamel integral. -/
@[expose] def phiOp {t₀ A B : ℝ} (ht₀ : 0 < t₀) {f' g : ℝ → ℝ}
    (hf' : Continuous f') (hg : Continuous g)
    (hf'b : ∀ x, |f' x| ≤ A) (hgb : ∀ x, |g x| ≤ B)
    (v : (↥(Icc 0 t₀) × ℝ) →ᵇ ℝ) : (↥(Icc 0 t₀) × ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun p ↦ linVel f' g p.1.1 p.2 + duhVel ht₀.le v p.1.1 p.2,
      ((continuous_linVel hf' hg).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).add
        ((continuousOn_duhVel ht₀ v).comp_continuous
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
          fun p ↦ ⟨⟨p.1.2.1, p.1.2.2.trans_lt (lt_add_one t₀)⟩, trivial⟩)⟩
    (2 * (A + B + ‖v‖ ^ 2 * t₀)) fun ⟨⟨t₁, ht₁⟩, x₁⟩ ⟨⟨t₂, ht₂⟩, x₂⟩ ↦ by
      rw [Real.dist_eq]
      have hb₁ : |linVel f' g t₁ x₁ + duhVel ht₀.le v t₁ x₁| ≤ A + B + ‖v‖ ^ 2 * t₀ :=
        (abs_add_le _ _).trans (add_le_add (abs_linVel_le hf'b hgb t₁ x₁)
          (abs_duhVel_le ht₀ v ht₁ x₁))
      have hb₂ : |linVel f' g t₂ x₂ + duhVel ht₀.le v t₂ x₂| ≤ A + B + ‖v‖ ^ 2 * t₀ :=
        (abs_add_le _ _).trans (add_le_add (abs_linVel_le hf'b hgb t₂ x₂)
          (abs_duhVel_le ht₀ v ht₂ x₂))
      change |(linVel f' g t₁ x₁ + duhVel ht₀.le v t₁ x₁) -
          (linVel f' g t₂ x₂ + duhVel ht₀.le v t₂ x₂)| ≤ _
      exact (abs_sub _ _).trans (by linarith)

/-- Pointwise evaluation of `phiOp`. -/
theorem phiOp_apply {t₀ A B : ℝ} (ht₀ : 0 < t₀) {f' g : ℝ → ℝ}
    (hf' : Continuous f') (hg : Continuous g)
    (hf'b : ∀ x, |f' x| ≤ A) (hgb : ∀ x, |g x| ≤ B)
    (v : (↥(Icc 0 t₀) × ℝ) →ᵇ ℝ) (p : ↥(Icc 0 t₀) × ℝ) :
    phiOp ht₀ hf' hg hf'b hgb v p = linVel f' g p.1.1 p.2 + duhVel ht₀.le v p.1.1 p.2 := by
  dsimp [phiOp]; rfl

private lemma norm_phiOp_le {t₀ A B : ℝ} (ht₀ : 0 < t₀) {f' g : ℝ → ℝ}
    (hf' : Continuous f') (hg : Continuous g)
    (hf'b : ∀ x, |f' x| ≤ A) (hgb : ∀ x, |g x| ≤ B)
    (v : (↥(Icc 0 t₀) × ℝ) →ᵇ ℝ) :
    ‖phiOp ht₀ hf' hg hf'b hgb v‖ ≤ A + B + ‖v‖ ^ 2 * t₀ := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (hf'b 0)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hgb 0)
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun ⟨⟨t, ht⟩, x⟩ ↦ ?_
  rw [Real.norm_eq_abs, phiOp_apply]
  exact (abs_add_le _ _).trans (add_le_add (abs_linVel_le hf'b hgb t x) (abs_duhVel_le ht₀ v ht x))

/-- Invariance of the closed ball of radius `R` under `phiOp` for `t₀ = 1 / (8 * R)` when
`A + B ≤ R / 2`. -/
theorem phiOp_mapsTo_closedBall {A B R : ℝ} (hR : 0 < R) (hAB : A + B ≤ R / 2)
    {f' g : ℝ → ℝ} (hf' : Continuous f') (hg : Continuous g)
    (hf'b : ∀ x, |f' x| ≤ A) (hgb : ∀ x, |g x| ≤ B) :
    let t₀ : ℝ := 1 / (8 * R)
    MapsTo (phiOp (by positivity : 0 < t₀) hf' hg hf'b hgb)
      (closedBall (0 : (↥(Icc 0 t₀) × ℝ) →ᵇ ℝ) R)
      (closedBall (0 : (↥(Icc 0 t₀) × ℝ) →ᵇ ℝ) R) := by
  intro t₀ v hv; rw [mem_closedBall, dist_zero_right] at hv ⊢
  refine (norm_phiOp_le (by positivity) hf' hg hf'b hgb v).trans ?_
  have h1 : ‖v‖ ^ 2 * t₀ ≤ R ^ 2 * t₀ :=
    mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg v]) (by positivity)
  have h2 : R ^ 2 * t₀ = R / 8 := by dsimp [t₀]; field_simp
  linarith

/-- Contraction property of `phiOp` with factor `1 / 2` on the closed ball of radius `R`. -/
theorem contractingWith_phiOp {A B R : ℝ} (hR : 0 < R) (hAB : A + B ≤ R / 2)
    {f' g : ℝ → ℝ} (hf' : Continuous f') (hg : Continuous g)
    (hf'b : ∀ x, |f' x| ≤ A) (hgb : ∀ x, |g x| ≤ B) :
    let t₀ : ℝ := 1 / (8 * R)
    let Φ := phiOp (by positivity : 0 < t₀) hf' hg hf'b hgb
    ContractingWith (1 / 2 : ℝ≥0)
      ((phiOp_mapsTo_closedBall hR hAB hf' hg hf'b hgb).restrict Φ _ _) := by
  intro t₀ Φ
  have ht₀_nn : 0 ≤ t₀ := by dsimp [t₀]; positivity
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ⟨v, hv⟩ ⟨w, hw⟩ ↦ ?_⟩
  rw [mem_closedBall, dist_zero_right] at hv hw
  change dist (Φ v) (Φ w) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist v w
  rw [dist_eq_norm, dist_eq_norm]
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun ⟨⟨t, ht⟩, x⟩ ↦ ?_
  rw [FunLike.coe_sub, Pi.sub_apply, phiOp_apply, phiOp_apply, Real.norm_eq_abs]
  have hint_eq : (linVel f' g t x + duhVel ht₀_nn v t x) -
      (linVel f' g t x + duhVel ht₀_nn w t x) = (1 / 2) * ∫ s in (0 : ℝ)..t,
        (((slabExt ht₀_nn v s (x + t - s)) ^ 2 - (slabExt ht₀_nn w s (x + t - s)) ^ 2) -
          ((slabExt ht₀_nn v s (x - t + s)) ^ 2 - (slabExt ht₀_nn w s (x - t + s)) ^ 2)) := by
    rw [duhVel_apply, duhVel_apply]
    have hi : ∀ z : (↥(Icc 0 t₀) × ℝ) →ᵇ ℝ, IntervalIntegrable (fun s ↦
        (slabExt ht₀_nn z s (x + t - s)) ^ 2 - (slabExt ht₀_nn z s (x - t + s)) ^ 2)
        volume 0 t := fun z ↦
      ((((continuous_slabExt ht₀_nn z).comp (continuous_id.prodMk
          ((continuous_const.add continuous_const).sub continuous_id))).pow 2).sub
        (((continuous_slabExt ht₀_nn z).comp (continuous_id.prodMk
          ((continuous_const.sub continuous_const).add continuous_id))).pow 2)).intervalIntegrable
        0 t
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← intervalIntegral.integral_sub (hi v) (hi w)]
    congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hint_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← Real.norm_eq_abs]
  have hint : ‖∫ s in (0 : ℝ)..t,
      (((slabExt ht₀_nn v s (x + t - s)) ^ 2 - (slabExt ht₀_nn w s (x + t - s)) ^ 2) -
        ((slabExt ht₀_nn v s (x - t + s)) ^ 2 - (slabExt ht₀_nn w s (x - t + s)) ^ 2))‖ ≤
      4 * R * ‖v - w‖ * |t - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ by
      rw [Real.norm_eq_abs]
      have hdiff : ∀ y : ℝ,
          |(slabExt ht₀_nn v s y) ^ 2 - (slabExt ht₀_nn w s y) ^ 2| ≤ 2 * R * ‖v - w‖ := fun y ↦ by
        rw [sq_sub_sq, abs_mul]
        have hd : |slabExt ht₀_nn v s y - slabExt ht₀_nn w s y| ≤ ‖v - w‖ := by
          simpa [slabExt_apply, Real.norm_eq_abs] using (v - w).norm_coe_le_norm _
        have hs : |slabExt ht₀_nn v s y + slabExt ht₀_nn w s y| ≤ 2 * R := by
          have := abs_add_le (slabExt ht₀_nn v s y) (slabExt ht₀_nn w s y)
          linarith [abs_slabExt_le ht₀_nn v s y, abs_slabExt_le ht₀_nn w s y]
        exact (mul_le_mul hs hd (abs_nonneg _) (by positivity)).trans_eq (by ring)
      exact (abs_sub _ _).trans (by linarith [hdiff (x + t - s), hdiff (x - t + s)])
  rw [sub_zero, abs_of_nonneg ht.1] at hint
  have ht_le : t ≤ 1 / (8 * R) := ht.2
  calc (1 / 2) * ‖∫ s in (0 : ℝ)..t, _‖
      ≤ (1 / 2) * (4 * R * ‖v - w‖ * t) := by gcongr
    _ ≤ (1 / 2) * (4 * R * ‖v - w‖ * (1 / (8 * R))) := by gcongr
    _ = (1 / 4) * ‖v - w‖ := by field_simp; ring
    _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * ‖v - w‖ := by norm_num; linarith [norm_nonneg (v - w)]

/-- Unique fixed point `fixedVel` of `phiOp` in `closedBall 0 R`. -/
def fixedVel {A B R : ℝ} (hR : 0 < R) (hAB : A + B ≤ R / 2)
    {f' g : ℝ → ℝ} (hf' : Continuous f') (hg : Continuous g)
    (hf'b : ∀ x, |f' x| ≤ A) (hgb : ∀ x, |g x| ≤ B) : (↥(Icc 0 (1 / (8 * R))) × ℝ) →ᵇ ℝ :=
  (contractingWith_phiOp hR hAB hf' hg hf'b hgb).efixedPoint' _
    isClosed_closedBall.isComplete (phiOp_mapsTo_closedBall hR hAB hf' hg hf'b hgb) 0
    (mem_closedBall_self hR.le) (edist_ne_top _ _)

/-- Definitional formula for `fixedVel`. -/
theorem fixedVel_def {A B R : ℝ} (hR : 0 < R) (hAB : A + B ≤ R / 2)
    {f' g : ℝ → ℝ} (hf' : Continuous f') (hg : Continuous g)
    (hf'b : ∀ x, |f' x| ≤ A) (hgb : ∀ x, |g x| ≤ B) :
    fixedVel hR hAB hf' hg hf'b hgb =
      (contractingWith_phiOp hR hAB hf' hg hf'b hgb).efixedPoint' _
        isClosed_closedBall.isComplete (phiOp_mapsTo_closedBall hR hAB hf' hg hf'b hgb) 0
        (mem_closedBall_self hR.le) (edist_ne_top _ _) := by rfl

/-- Sup-norm bound `‖fixedVel‖ ≤ R`. -/
theorem fixedVel_mem_closedBall {A B R : ℝ} (hR : 0 < R) (hAB : A + B ≤ R / 2)
    {f' g : ℝ → ℝ} (hf' : Continuous f') (hg : Continuous g)
    (hf'b : ∀ x, |f' x| ≤ A) (hgb : ∀ x, |g x| ≤ B) :
    ‖fixedVel hR hAB hf' hg hf'b hgb‖ ≤ R := by
  simpa [fixedVel_def, mem_closedBall, dist_zero_right] using
    (contractingWith_phiOp hR hAB hf' hg hf'b hgb).efixedPoint_mem' isClosed_closedBall.isComplete
      (phiOp_mapsTo_closedBall hR hAB hf' hg hf'b hgb) (mem_closedBall_self hR.le)
        (edist_ne_top _ _)

/-- Pointwise fixed-point equation satisfied by `fixedVel`. -/
theorem fixedVel_eq {A B R : ℝ} (hR : 0 < R) (hAB : A + B ≤ R / 2)
    {f' g : ℝ → ℝ} (hf' : Continuous f') (hg : Continuous g)
    (hf'b : ∀ x, |f' x| ≤ A) (hgb : ∀ x, |g x| ≤ B)
    {t : ℝ} (ht : t ∈ Icc 0 (1 / (8 * R))) (x : ℝ) :
    fixedVel hR hAB hf' hg hf'b hgb (⟨t, ht⟩, x) = linVel f' g t x +
      duhVel (by positivity : 0 ≤ 1 / (8 * R)) (fixedVel hR hAB hf' hg hf'b hgb) t x := by
  have heq := (contractingWith_phiOp hR hAB hf' hg hf'b hgb).efixedPoint_isFixedPt'
    isClosed_closedBall.isComplete (phiOp_mapsTo_closedBall hR hAB hf' hg hf'b hgb)
    (mem_closedBall_self hR.le) (edist_ne_top _ _)
  simpa [fixedVel_def, phiOp_apply] using (DFunLike.congr_fun heq (⟨t, ht⟩, x)).symm

/-- Normalized mild Duhamel solution on `[0, 1 / (8 * R)) × ℝ` together with joint continuity,
uniform bounds, and exact spatial/temporal derivatives. -/
theorem local_sol_derivs_and_mild {A B R : ℝ} (hR : 0 < R) (hAB : A + B ≤ R / 2)
    {f f' g : ℝ → ℝ} (hf_deriv : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') (hg : Continuous g)
    (hf'b : ∀ x, |f' x| ≤ A) (hgb : ∀ x, |g x| ≤ B) :
    let t₀ : ℝ := 1 / (8 * R)
    let v : ℝ → ℝ → ℝ := slabExt (by positivity : 0 ≤ t₀) (fixedVel hR hAB hf' hg hf'b hgb)
    let u : ℝ → ℝ → ℝ := fun t x ↦ dAlembert f g t x +
      (1 / 2) * ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), (v s y) ^ 2
    let vt : ℝ → ℝ → ℝ := fun t x ↦
      (1 / 2) * (f' (x + t) - f' (x - t) + g (x + t) + g (x - t)) +
      (1 / 2) * ∫ s in (0 : ℝ)..t, ((v s (x + t - s)) ^ 2 + (v s (x - t + s)) ^ 2)
    IsNormalizedMildWaveSolOn 1 (Ico 0 t₀ ×ˢ univ) f g u v ∧
      ContinuousOn (uncurry vt) (Ico 0 (t₀ + 1) ×ˢ univ) ∧
      (∀ t ∈ Icc 0 t₀, ∀ x, |v t x| ≤ R ∧ |vt t x| ≤ A + B + t₀ * R ^ 2) ∧
      (∀ t ∈ Icc 0 t₀, ∀ x, HasDerivAt (u t) (v t x) x) ∧
      (∀ t ∈ Ico 0 (t₀ + 1), ∀ x,
        HasDerivWithinAt (fun r ↦ u r x) (vt t x) (Ico 0 (t₀ + 1)) t) ∧
      (∀ t ∈ Icc 0 t₀, ∀ x, u t x - u 0 x = ∫ s in (0 : ℝ)..t, vt s x) := by
  intro t₀ v u vt
  have ht₀ : 0 < t₀ := by dsimp [t₀]; positivity
  have hv_norm : ‖fixedVel hR hAB hf' hg hf'b hgb‖ ≤ R :=
    fixedVel_mem_closedBall hR hAB hf' hg hf'b hgb
  have hv_cont : Continuous (uncurry v) := continuous_slabExt ht₀.le _
  have hF_cont : Continuous (uncurry fun s y ↦ (v s y) ^ 2) := hv_cont.pow 2
  have hu_eq_duh : ∀ t x, u t x =
      dAlembert f g t x + PDE.waveDuhamel1D (fun s y ↦ (v s y) ^ 2) t x := fun t x ↦ by
    dsimp [u]; rw [PDE.waveDuhamel1D_def, smul_eq_mul]
    simp_rw [show ∀ s, x - (t - s) = x - t + s by intro s; ring,
      show ∀ s, x + (t - s) = x + t - s by intro s; ring]; norm_num
  have hdx : ∀ t ∈ Icc 0 t₀, ∀ x, HasDerivAt (u t) (v t x) x := fun t ht x ↦ by
    have hd := (hasDerivAt_dAlembert_space (fun z ↦ (hf_deriv z).differentiableAt) hg t x).add
      (PDE.hasDerivAt_waveDuhamel1D_space hF_cont.continuousOn
        ⟨ht.1, ht.2.trans_lt (lt_add_one t₀)⟩ x)
    rw [funext (hu_eq_duh t)]
    refine hd.congr_deriv ?_
    rw [show v t x = fixedVel hR hAB hf' hg hf'b hgb (⟨t, ht⟩, x) from
      slabExt_eq ht₀.le _ ht x, fixedVel_eq hR hAB hf' hg hf'b hgb ht x,
      linVel_apply, duhVel_apply]
    simp only [smul_eq_mul, (hf_deriv _).deriv]; ring
  have hdt : ∀ t ∈ Ico 0 (t₀ + 1), ∀ x,
      HasDerivWithinAt (fun r ↦ u r x) (vt t x) (Ico 0 (t₀ + 1)) t := fun t ht x ↦ by
    have hd := ((hasDerivAt_dAlembert_time (fun z ↦ (hf_deriv z).differentiableAt) hg t
      x).hasDerivWithinAt (s := Ico 0 (t₀ + 1))).add
      (PDE.hasDerivWithinAt_waveDuhamel1D_time (T := t₀ + 1) hF_cont.continuousOn ht x)
    refine (hd.congr (fun r _ ↦ hu_eq_duh r x) (hu_eq_duh t x)).congr_deriv ?_
    simp only [smul_eq_mul, vt, (hf_deriv _).deriv]; ring
  have hvt_cont : ContinuousOn (uncurry vt) (Ico 0 (t₀ + 1) ×ˢ univ) := by
    let F : ℝ → ℝ → ℝ := fun s y ↦ (v s y) ^ 2
    have hW := PDE.contDiffOn_one_waveDuhamel1D (T := t₀ + 1) (by positivity) hF_cont.continuousOn
    have hS : UniqueDiffOn ℝ (Ico 0 (t₀ + 1) ×ˢ (univ : Set ℝ)) :=
      (uniqueDiffOn_Ico 0 (t₀ + 1)).prod uniqueDiffOn_univ
    have hduh_t : ContinuousOn (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..p.1,
        ((v s (p.2 + p.1 - s)) ^ 2 + (v s (p.2 - p.1 + s)) ^ 2)) (Ico 0 (t₀ + 1) ×ˢ univ) := by
      refine ((hW.continuousOn_fderivWithin hS le_rfl).clm_apply
        (continuousOn_const : ContinuousOn (fun _ ↦ ((1, 0) : ℝ × ℝ)) _)).congr
        fun ⟨t, x⟩ hp ↦ ?_
      have hline : HasDerivWithinAt (fun r : ℝ ↦ (r, x)) (1, 0) (Ico 0 (t₀ + 1)) t := by
        simpa using (((hasDerivAt_id t).hasFDerivAt.prodMk
          (hasDerivAt_const t x).hasFDerivAt).hasFDerivWithinAt (s :=
            Ico 0 (t₀ + 1))).hasDerivWithinAt
      have hd : HasDerivWithinAt (fun r ↦ PDE.waveDuhamel1D F r x)
          ((fderivWithin ℝ (uncurry (PDE.waveDuhamel1D F)) (Ico 0 (t₀ + 1) ×ˢ univ) (t, x)) (1, 0))
          (Ico 0 (t₀ + 1)) t :=
        (hW.differentiableOn one_ne_zero (t, x) hp).hasFDerivWithinAt.comp_hasDerivWithinAt
          t hline fun (r : ℝ) (hr : r ∈ Ico 0 (t₀ + 1)) ↦ (⟨hr, trivial⟩ : (r, x) ∈ Ico 0 (t₀ +
            1) ×ˢ univ)
      dsimp only; rw [← hd.derivWithin (uniqueDiffOn_Ico 0 (t₀ + 1) t hp.1),
        PDE.derivWithin_waveDuhamel1D_time (T := t₀ + 1) hF_cont.continuousOn hp.1 x, smul_eq_mul]
      norm_num [F]
    have hlin_t : Continuous (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) *
        (f' (p.2 + p.1) - f' (p.2 - p.1) + g (p.2 + p.1) + g (p.2 - p.1))) :=
      continuous_const.mul ((((hf'.comp (continuous_snd.add continuous_fst)).sub
        (hf'.comp (continuous_snd.sub continuous_fst))).add
        (hg.comp (continuous_snd.add continuous_fst))).add
        (hg.comp (continuous_snd.sub continuous_fst)))
    exact hlin_t.continuousOn.add hduh_t
  have hmild : IsNormalizedMildWaveSolOn 1 (Ico 0 t₀ ×ˢ univ) f g u v := by
    refine ⟨prod_mono Ico_subset_Ici_self Subset.rfl, ?_, fun _ _ ↦ hv_cont.continuousOn, ?_, ?_⟩
    · rintro ⟨t, _⟩ ⟨ht, _⟩ ⟨s, _⟩ ⟨hs0, hst, _⟩; exact ⟨⟨hs0, hst.trans_lt ht.2⟩, trivial⟩
    · rintro ⟨_, _⟩ _; rfl
    · intro t a b hab hsub
      have ht : t ∈ Ico 0 t₀ := (@hsub (t, a) ⟨rfl, left_mem_Icc.2 hab⟩).1
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := u t) (f' := v t)
        (fun y _ ↦ hdx t (Ico_subset_Icc_self ht) y)
        ((hv_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)).symm
  have hbd : ∀ t ∈ Icc 0 t₀, ∀ x, |v t x| ≤ R ∧ |vt t x| ≤ A + B + t₀ * R ^ 2 := by
    intro t ht x
    have hv_le : ∀ s y, |v s y| ≤ R := fun s y ↦ (abs_slabExt_le ht₀.le _ s y).trans hv_norm
    refine ⟨hv_le t x, (abs_add_le _ _).trans (add_le_add ?_ ?_)⟩
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sub_eq_add_neg]
      have h1 := abs_add_le (f' (x + t) + -f' (x - t) + g (x + t)) (g (x - t))
      have h2 := abs_add_le (f' (x + t) + -f' (x - t)) (g (x + t))
      have h3 := abs_add_le (f' (x + t)) (-f' (x - t))
      rw [abs_neg] at h3; linarith [hf'b (x + t), hf'b (x - t), hgb (x + t), hgb (x - t)]
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← Real.norm_eq_abs]
      have hint : ‖∫ s in (0 : ℝ)..t, ((v s (x + t - s)) ^ 2 + (v s (x - t + s)) ^ 2)‖ ≤
          2 * R ^ 2 * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ by
          rw [Real.norm_eq_abs]
          have h1 := pow_le_pow_left₀ (abs_nonneg _) (hv_le s (x + t - s)) 2
          have h2 := pow_le_pow_left₀ (abs_nonneg _) (hv_le s (x - t + s)) 2
          exact (abs_add_le _ _).trans (by rw [abs_pow, abs_pow]; linarith)
      rw [sub_zero, abs_of_nonneg ht.1] at hint
      linarith [mul_le_mul_of_nonneg_right ht.2 (sq_nonneg R)]
  have hftc_t : ∀ t ∈ Icc 0 t₀, ∀ x, u t x - u 0 x = ∫ s in (0 : ℝ)..t, vt s x := by
    intro t ht x
    have hsub : Icc 0 t ⊆ Ico 0 (t₀ + 1) := fun r hr ↦ ⟨hr.1, hr.2.trans_lt (by linarith [ht.2])⟩
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (fun s hs ↦ ((hdt s (hsub hs) x).continuousWithinAt).mono hsub)
      (fun s hs ↦ (hdt s (hsub (Ioo_subset_Icc_self hs)) x).hasDerivAt
        (Filter.mem_of_superset (Ioo_mem_nhds hs.1 (hs.2.trans_le (ht.2.trans (by norm_num))))
          Ioo_subset_Ico_self))
      ((hvt_cont.comp (continuousOn_id.prodMk continuousOn_const : ContinuousOn _ (Icc 0 t))
        fun s hs ↦ ⟨hsub hs, trivial⟩).intervalIntegrable_of_Icc ht.1)).symm
  exact ⟨hmild, hvt_cont, hbd, hdx, hdt, hftc_t⟩

end ContractionFixedPoint

/-! ### 3. Sobolev Packing Helpers -/

section SobolevPacking

/-- Pack a bounded continuous function with bounded continuous FTC derivative into
`TauCeti.W1p (volume : Measure ℝ) ⊤ ⊤`. -/
def mkW1p (M : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hfb : ∀ x, |f x| ≤ M)
    (hg : Continuous g) (hgb : ∀ x, |g x| ≤ M)
    (hftc : ∀ a b : ℝ, a ≤ b → f b - f a = ∫ y in a..b, g y) :
    TauCeti.W1p (volume : Measure ℝ) ⊤ ⊤ :=
  TauCeti.W1p.ofRealLineW1Infty hf ⟨M, hfb⟩ ⟨M, hgb⟩ hg.aestronglyMeasurable hftc

/-- Definitional formula for `mkW1p`. -/
theorem mkW1p_def (M : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hfb : ∀ x, |f x| ≤ M)
    (hg : Continuous g) (hgb : ∀ x, |g x| ≤ M)
    (hftc : ∀ a b : ℝ, a ≤ b → f b - f a = ∫ y in a..b, g y) :
    mkW1p M hf hfb hg hgb hftc =
      TauCeti.W1p.ofRealLineW1Infty hf ⟨M, hfb⟩ ⟨M, hgb⟩ hg.aestronglyMeasurable hftc := by rfl

/-- Pack a bounded continuous function into `Lp ℝ ⊤ (volume : Measure ℝ)`. -/
def mkLp (M : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (hgb : ∀ x, |g x| ≤ M) :
    Lp ℝ ⊤ (volume : Measure ℝ) :=
  (memLp_top_of_bound hg.aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hgb x)).toLp g

/-- Definitional formula for `mkLp`. -/
theorem mkLp_def (M : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (hgb : ∀ x, |g x| ≤ M) :
    mkLp M hg hgb = (memLp_top_of_bound hg.aestronglyMeasurable M
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hgb x)).toLp g := by rfl

/-- Continuity of a function satisfying FTC with continuous integrand `g`. -/
theorem continuous_of_ftc {f g : ℝ → ℝ} (hg : Continuous g)
    (hftc : ∀ a b : ℝ, a ≤ b → f b - f a = ∫ y in a..b, g y) : Continuous f :=
  continuous_iff_continuousAt.2 fun x ↦ by
    have h1 : ∀ z, f z = f 0 + ∫ y in (0 : ℝ)..z, g y := fun z ↦ by
      rcases le_total 0 z with hz | hz
      · linarith [hftc 0 z hz]
      · have := hftc z 0 hz; rw [intervalIntegral.integral_symm]; linarith
    rw [funext h1]
    exact ((hg.integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt).const_add _

/-- Assemble `IsMildCosmologicalWaveSolBefore` from continuous `vx`, `vt`, uniform bounds,
Duhamel identity, and spatial/temporal FTC identities. -/
theorem isMildBefore_of_data {α β T : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {f g : ℝ → ℝ} {u vx vt : ℝ → ℝ → ℝ}
    (hvx : ContinuousOn (uncurry vx) (Ico 0 T ×ˢ univ))
    (hvt : ContinuousOn (uncurry vt) (Ico 0 T ×ˢ univ))
    (hbdd : ∀ T' ∈ Ioo 0 T, ∃ M : ℝ, ∀ t ∈ Icc 0 T', ∀ y : ℝ,
      |u t y| ≤ M ∧ |vx t y| ≤ M ∧ |vt t y| ≤ M)
    (hduh : ∀ t ∈ Ico 0 T, ∀ y : ℝ,
      u t y = (1 / 2) * (f (y + Real.sqrt β * t) + f (y - Real.sqrt β * t)) +
        (1 / (2 * Real.sqrt β)) *
          (∫ z in (y - Real.sqrt β * t)..(y + Real.sqrt β * t), g z) +
        (α / (2 * Real.sqrt β)) * ∫ s in (0 : ℝ)..t,
          ∫ z in (y - Real.sqrt β * (t - s))..(y + Real.sqrt β * (t - s)), (vx s z) ^ 2)
    (hftc_x : ∀ t ∈ Ico 0 T, ∀ a b : ℝ, a ≤ b → u t b - u t a = ∫ y in a..b, vx t y)
    (hftc_t : ∀ t ∈ Ico 0 T, ∀ y : ℝ, u t y - u 0 y = ∫ s in (0 : ℝ)..t, vt s y) :
    IsMildCosmologicalWaveSolBefore α β T f g u := by
  refine ⟨hT, hβ, vx, vt, hvx, hvt, hbdd, fun t ht ↦ ?_, fun t ht ↦ ?_, hduh, hftc_x, hftc_t⟩
  · obtain ⟨M, hM⟩ := hbdd ((t + T) / 2) ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩
    have ht' : t ∈ Icc 0 ((t + T) / 2) := ⟨ht.1, by linarith [ht.2]⟩
    have hv_c : Continuous (vx t) := continuousOn_univ.1 <|
      hvx.comp (continuousOn_const.prodMk continuousOn_id) fun _ _ ↦ ⟨ht, trivial⟩
    have hu_c : Continuous (u t) := continuous_of_ftc hv_c (hftc_x t ht)
    exact ⟨mkW1p M hu_c (fun y ↦ (hM t ht' y).1) hv_c (fun y ↦ (hM t ht' y).2.1) (hftc_x t ht),
      TauCeti.W1p.value_ofRealLineW1Infty_ae hu_c _ _ _ _,
      TauCeti.W1p.gradient_ofRealLineW1Infty_ae hu_c _ _ _ _⟩
  · obtain ⟨M, hM⟩ := hbdd ((t + T) / 2) ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩
    have ht' : t ∈ Icc 0 ((t + T) / 2) := ⟨ht.1, by linarith [ht.2]⟩
    have ht_c : Continuous (vt t) := continuousOn_univ.1 <|
      hvt.comp (continuousOn_const.prodMk continuousOn_id) fun _ _ ↦ ⟨ht, trivial⟩
    exact ⟨mkLp M ht_c (fun y ↦ (hM t ht' y).2.2), MemLp.coeFn_toLp _⟩

end SobolevPacking

end Papers.arxiv_2205_01055

end

end
