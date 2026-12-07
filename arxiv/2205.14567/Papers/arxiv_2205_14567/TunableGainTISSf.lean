module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Anil Alan,
   Adam K. Kiss, Aaron D. Ames, and Gábor Orosz, "Input-to-State Safety with Input Delay in
   Longitudinal Vehicle Control", arXiv:2205.14567 (v2), https://arxiv.org/abs/2205.14567.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2205_14567.DelayFreeSafety
public import Papers.arxiv_2205_14567.DelayedInputToStateSafety
public import Papers.arxiv_2205_14567.DelaySafety
public import Papers.arxiv_2205_14567.InputToStateSafety
public import Papers.arxiv_2205_14567.Preliminaries

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tunable Gain Families, TISSf Controller Modification, and Remark 2

Formalization of Section 4.1 tunable gain families and controller modification, and Section 4.2
Remark 2 of `arXiv:2205.14567v2` (*Input-to-State Safety with Input Delay in Longitudinal
Vehicle Control*):

1. **Tunable Gain Families (`expTunableGain`, `reciprocalGain`)**:
   exponential gain $\sigma(h) = \sigma_0 \exp(-\lambda h)$ and reciprocal gain
   $\sigma(h) = 1 / \epsilon(h)$, with positivity, $C^1$ regularity, and derivative nonpositivity.
2. **TISSf Controller Modification (`tissfModify_satisfies_condition`, `safety_of_tissfModify`)**:
   adding $\sigma(h(x)) L_g h^\top(t, x)$ turns any locally Lipschitz nominal CBF controller into
   a locally Lipschitz TISSf-CBF controller rendering $S_\delta$ forward invariant.
3. **Remark 2 Violation Bounds and Zero-Horizon Delay-Free Reduction
   (`issfSafeSet_subset_gt_of_large_gain`, `issfSafeSet_subset_gt_of_expTunableGain`,
   `safety_of_delayFree_as_approx_predictor`)**:
   arbitrarily small safety violation $S_\delta \subseteq \{x \mid h(x) > -\varepsilon\}$ via
   large tunable gain $\sigma$, and safety of a delay-free TISSf controller applied directly to a
   delayed system ($\hat{x}_{\rm p} = x$, $\hat{t}_{\rm p} = t$).

## Main declarations

- `Papers.arxiv_2205_14567.expTunableGain`, `Papers.arxiv_2205_14567.expTunableGain_pos`,
  `Papers.arxiv_2205_14567.contDiff_expTunableGain`,
  `Papers.arxiv_2205_14567.deriv_expTunableGain_nonpos`.
- `Papers.arxiv_2205_14567.reciprocalGain`, `Papers.arxiv_2205_14567.reciprocalGain_pos`,
  `Papers.arxiv_2205_14567.deriv_reciprocalGain_nonpos`.
- `Papers.arxiv_2205_14567.tissfModify_satisfies_condition`,
  `Papers.arxiv_2205_14567.safety_of_tissfModify`.
- `Papers.arxiv_2205_14567.issfSafeSet_subset_gt_of_large_gain`,
  `Papers.arxiv_2205_14567.issfSafeSet_subset_gt_of_expTunableGain`,
  `Papers.arxiv_2205_14567.safety_of_delayFree_as_approx_predictor`.

## Source correspondence

- `tds2022.tex`:
  Section 4.1 (lines 496–516) and Section 4.2 Remark 2 (lines 608–614).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2205_14567

section TunableGainAndRemark2

/-- Exponential tunable gain $\sigma(r) = \sigma_0 \exp(-\lambda r)$. -/
noncomputable def expTunableGain (σ₀ lam r : ℝ) : ℝ :=
  σ₀ * Real.exp (-lam * r)

theorem expTunableGain_def (σ₀ lam r : ℝ) :
    expTunableGain σ₀ lam r = σ₀ * Real.exp (-lam * r) := by rfl

@[simp, grind =]
theorem expTunableGain_apply (σ₀ lam r : ℝ) :
    expTunableGain σ₀ lam r = σ₀ * Real.exp (-lam * r) := by rfl

theorem expTunableGain_pos {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (lam r : ℝ) :
    0 < expTunableGain σ₀ lam r :=
  mul_pos hσ₀ (Real.exp_pos _)

theorem contDiff_expTunableGain (σ₀ lam : ℝ) :
    ContDiff ℝ 1 (expTunableGain σ₀ lam) :=
  contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)

theorem hasDerivAt_expTunableGain (σ₀ lam r : ℝ) :
    HasDerivAt (expTunableGain σ₀ lam) (-lam * σ₀ * Real.exp (-lam * r)) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) r := by
    have h0 : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam * 1) r :=
      (hasDerivAt_id r).const_mul (-lam)
    rwa [mul_one] at h0
  have h2 := (h1.exp).const_mul σ₀
  have hval : σ₀ * (Real.exp (-lam * r) * -lam) = -lam * σ₀ * Real.exp (-lam * r) := by ring
  rw [hval] at h2
  exact h2

theorem deriv_expTunableGain_nonpos {σ₀ lam : ℝ} (hσ₀ : 0 ≤ σ₀) (hlam : 0 ≤ lam) (r : ℝ) :
    deriv (expTunableGain σ₀ lam) r ≤ 0 := by
  rw [(hasDerivAt_expTunableGain σ₀ lam r).deriv]
  have h1 : -lam * σ₀ ≤ 0 := by nlinarith
  exact mul_nonpos_of_nonpos_of_nonneg h1 (Real.exp_pos _).le

/-- Reciprocal tunable gain $\sigma(r) = 1 / \epsilon(r)$. -/
noncomputable def reciprocalGain (ε : ℝ → ℝ) (r : ℝ) : ℝ :=
  (ε r)⁻¹

theorem reciprocalGain_def (ε : ℝ → ℝ) : reciprocalGain ε = fun r ↦ (ε r)⁻¹ := by rfl

@[simp, grind =]
theorem reciprocalGain_apply (ε : ℝ → ℝ) (r : ℝ) : reciprocalGain ε r = (ε r)⁻¹ := by rfl

theorem reciprocalGain_pos {ε : ℝ → ℝ} {r : ℝ} (hε : 0 < ε r) :
    0 < reciprocalGain ε r :=
  inv_pos.mpr hε

theorem deriv_reciprocalGain_nonpos {ε : ℝ → ℝ} (hε_diff : ContDiff ℝ 1 ε)
    (hε_pos : ∀ r : ℝ, 0 < ε r) (hε_nonneg : ∀ r : ℝ, 0 ≤ deriv ε r) (r : ℝ) :
    deriv (reciprocalGain ε) r ≤ 0 := by
  have hd_ε : HasDerivAt ε (deriv ε r) r := (hε_diff.differentiable one_ne_zero r).hasDerivAt
  have hd_inv : HasDerivAt (reciprocalGain ε) (-deriv ε r / ε r ^ 2) r :=
    hd_ε.inv (hε_pos r).ne'
  rw [hd_inv.deriv]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hε_nonneg r)) (sq_nonneg _)

/-- Adding $\sigma(h(x)) L_g h^\top(t, x)$ turns any CBF-satisfying controller into a TISSf-CBF
controller satisfying the robust drift inequality. -/
theorem tissfModify_satisfies_condition {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {σ α : ℝ → ℝ} {k : ℝ → State n → Input m} {t : ℝ} {x : State n}
    (hk : -α (h x) ≤ barrierDeriv h f g t x (k t x)) :
    -α (h x) + σ (h x) * ‖lieDerivG h g t x‖ ^ 2 ≤
      barrierDeriv h f g t x (tissfModify h g σ t x (k t x)) := by
  rw [barrierDeriv_tissfModify]
  linarith

private lemma locallyLipschitz_of_contDiff_one {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : E → F} (hφ : ContDiff ℝ 1 φ) :
    LocallyLipschitz φ := by
  intro p
  have hcont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  let C : ℝ≥0 := ‖fderiv ℝ φ p‖₊ + 1
  have hnhds : {x : E | dist (fderiv ℝ φ x) (fderiv ℝ φ p) < 1} ∈ 𝓝 p :=
    hcont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨C, Metric.ball p r, Metric.ball_mem_nhds p hr_pos, ?_⟩
  refine (convex_ball p r).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (fun x _ ↦ (hφ.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
    (fun x hx ↦ ?_)
  have hdist : dist (fderiv ℝ φ x) (fderiv ℝ φ p) < 1 := hr_sub hx
  have hsub : ‖fderiv ℝ φ x‖ - ‖fderiv ℝ φ p‖ ≤ 1 :=
    (norm_sub_norm_le _ _).trans (by simpa only [dist_eq_norm] using hdist.le)
  change ‖fderiv ℝ φ x‖ ≤ ‖fderiv ℝ φ p‖ + 1
  linarith

private lemma locallyLipschitz_smul_vec {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {a : X → ℝ} {v : X → V}
    (ha : LocallyLipschitz a) (hv : LocallyLipschitz v) :
    LocallyLipschitz (fun p ↦ a p • v p) := by
  intro p
  obtain ⟨Ka, U₁, hU₁, hKa⟩ := ha p
  obtain ⟨Kv, U₂, hU₂, hKv⟩ := hv p
  let Ca : ℝ≥0 := ‖a p‖₊ + 1
  let Cv : ℝ≥0 := ‖v p‖₊ + 1
  have hU₃ : {q : X | dist (a q) (a p) < 1} ∈ 𝓝 p :=
    ha.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one)
  have hU₄ : {q : X | dist (v q) (v p) < 1} ∈ 𝓝 p :=
    hv.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one)
  refine ⟨Ca * Kv + Cv * Ka, U₁ ∩ U₂ ∩
    ({q | dist (a q) (a p) < 1} ∩ {q | dist (v q) (v p) < 1}),
    inter_mem (inter_mem hU₁ hU₂) (inter_mem hU₃ hU₄), fun x hx y hy ↦ ?_⟩
  have hax : ‖a x‖ ≤ Ca := by
    have h1 : dist (a x) (a p) < 1 := hx.2.1
    have hsub : ‖a x‖ - ‖a p‖ ≤ 1 :=
      (norm_sub_norm_le _ _).trans (by simpa only [dist_eq_norm] using h1.le)
    change ‖a x‖ ≤ ‖a p‖ + 1; linarith
  have hvy : ‖v y‖ ≤ Cv := by
    have h2 : dist (v y) (v p) < 1 := hy.2.2
    have hsub : ‖v y‖ - ‖v p‖ ≤ 1 :=
      (norm_sub_norm_le _ _).trans (by simpa only [dist_eq_norm] using h2.le)
    change ‖v y‖ ≤ ‖v p‖ + 1; linarith
  have hsplit : a x • v x - a y • v y = a x • (v x - v y) + (a x - a y) • v y := by
    rw [smul_sub, sub_smul]; abel
  have hnorm : ‖a x • v x - a y • v y‖ ≤ (Ca : ℝ) * ‖v x - v y‖ + (Cv : ℝ) * ‖a x - a y‖ := by
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hax (norm_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hvy (abs_nonneg _)).trans_eq (mul_comm _ _)
  rw [edist_dist, dist_eq_norm]
  calc ENNReal.ofReal ‖a x • v x - a y • v y‖
    _ ≤ ENNReal.ofReal ((Ca : ℝ) * ‖v x - v y‖ + (Cv : ℝ) * ‖a x - a y‖) :=
        ENNReal.ofReal_le_ofReal hnorm
    _ = (Ca : ℝ≥0∞) * edist (v x) (v y) + (Cv : ℝ≥0∞) * edist (a x) (a y) := by
        rw [ENNReal.ofReal_add (mul_nonneg Ca.coe_nonneg (norm_nonneg _))
          (mul_nonneg Cv.coe_nonneg (norm_nonneg _)),
          ENNReal.ofReal_mul Ca.coe_nonneg, ENNReal.ofReal_mul Cv.coe_nonneg,
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
          edist_dist, dist_eq_norm, edist_dist, dist_eq_norm]
    _ ≤ (Ca : ℝ≥0∞) * ((Kv : ℝ≥0∞) * edist x y) +
          (Cv : ℝ≥0∞) * ((Ka : ℝ≥0∞) * edist x y) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_left (hKv hx.1.2 hy.1.2) bot_le
        · exact mul_le_mul_of_nonneg_left (hKa hx.1.1 hy.1.1) bot_le
    _ = ((Ca * Kv + Cv * Ka : ℝ≥0) : ℝ≥0∞) * edist x y := by push_cast; ring

private lemma locallyLipschitz_lieDerivG {n m : ℕ} {h : State n → ℝ}
    {g : ℝ → State n → (Input m →L[ℝ] State n)}
    (hh : ContDiff ℝ 2 h) (hg : ContDiff ℝ 1 (uncurry g)) :
    LocallyLipschitz (fun p : ℝ × State n ↦ lieDerivG h g p.1 p.2) := by
  have hg_lip : LocallyLipschitz (uncurry g) := locallyLipschitz_of_contDiff_one hg
  have hgrad_cd : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right (le_refl 2)
  have hgrad_lip : LocallyLipschitz (fderiv ℝ h) := locallyLipschitz_of_contDiff_one hgrad_cd
  intro p
  obtain ⟨Kf, U₁, hU₁, hKf⟩ := (hgrad_lip.comp LipschitzWith.prod_snd.locallyLipschitz) p
  obtain ⟨Kg, U₂, hU₂, hKg⟩ := hg_lip p
  let Cf : ℝ≥0 := ‖fderiv ℝ h p.2‖₊ + 1
  let Cg : ℝ≥0 := ‖g p.1 p.2‖₊ + 1
  have hU₃ : {q : ℝ × State n | dist (fderiv ℝ h q.2) (fderiv ℝ h p.2) < 1} ∈ 𝓝 p :=
    ((hgrad_lip.continuous.comp continuous_snd).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds _ zero_lt_one))
  have hU₄ : {q : ℝ × State n | dist (g q.1 q.2) (g p.1 p.2) < 1} ∈ 𝓝 p :=
    (hg.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one))
  refine ⟨Cf * Kg + Cg * Kf, U₁ ∩ U₂ ∩
    ({q | dist (fderiv ℝ h q.2) (fderiv ℝ h p.2) < 1} ∩
     {q | dist (g q.1 q.2) (g p.1 p.2) < 1}),
    inter_mem (inter_mem hU₁ hU₂) (inter_mem hU₃ hU₄), fun a ha b hb ↦ ?_⟩
  have hfa : ‖fderiv ℝ h a.2‖ ≤ Cf := by
    have h1 : dist (fderiv ℝ h a.2) (fderiv ℝ h p.2) < 1 := ha.2.1
    have hsub : ‖fderiv ℝ h a.2‖ - ‖fderiv ℝ h p.2‖ ≤ 1 :=
      (norm_sub_norm_le _ _).trans (by simpa only [dist_eq_norm] using h1.le)
    change ‖fderiv ℝ h a.2‖ ≤ ‖fderiv ℝ h p.2‖ + 1; linarith
  have hgb : ‖g b.1 b.2‖ ≤ Cg := by
    have h2 : dist (g b.1 b.2) (g p.1 p.2) < 1 := hb.2.2
    have hsub : ‖g b.1 b.2‖ - ‖g p.1 p.2‖ ≤ 1 :=
      (norm_sub_norm_le _ _).trans (by simpa only [dist_eq_norm] using h2.le)
    change ‖g b.1 b.2‖ ≤ ‖g p.1 p.2‖ + 1; linarith
  have hsplit : lieDerivG h g a.1 a.2 - lieDerivG h g b.1 b.2 =
      (fderiv ℝ h a.2).comp (g a.1 a.2 - g b.1 b.2) +
        (fderiv ℝ h a.2 - fderiv ℝ h b.2).comp (g b.1 b.2) := by
    ext u
    simp [lieDerivG_apply, sub_apply]
  have hnorm : ‖lieDerivG h g a.1 a.2 - lieDerivG h g b.1 b.2‖ ≤
      (Cf : ℝ) * ‖g a.1 a.2 - g b.1 b.2‖ +
        (Cg : ℝ) * ‖fderiv ℝ h a.2 - fderiv ℝ h b.2‖ := by
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((fderiv ℝ h a.2).opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_right hfa (norm_nonneg _))
    · exact ((fderiv ℝ h a.2 - fderiv ℝ h b.2).opNorm_comp_le _).trans
        ((mul_le_mul_of_nonneg_left hgb (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hed : edist (lieDerivG h g a.1 a.2) (lieDerivG h g b.1 b.2) ≤
      (Cf : ℝ≥0∞) * edist (g a.1 a.2) (g b.1 b.2) +
        (Cg : ℝ≥0∞) * edist (fderiv ℝ h a.2) (fderiv ℝ h b.2) := by
    rw [edist_dist, dist_eq_norm, edist_dist (g a.1 a.2) (g b.1 b.2), dist_eq_norm,
      edist_dist (fderiv ℝ h a.2) (fderiv ℝ h b.2), dist_eq_norm]
    calc ENNReal.ofReal ‖lieDerivG h g a.1 a.2 - lieDerivG h g b.1 b.2‖
      _ ≤ ENNReal.ofReal ((Cf : ℝ) * ‖g a.1 a.2 - g b.1 b.2‖ +
            (Cg : ℝ) * ‖fderiv ℝ h a.2 - fderiv ℝ h b.2‖) :=
          ENNReal.ofReal_le_ofReal hnorm
      _ = (Cf : ℝ≥0∞) * ENNReal.ofReal ‖g a.1 a.2 - g b.1 b.2‖ +
            (Cg : ℝ≥0∞) * ENNReal.ofReal ‖fderiv ℝ h a.2 - fderiv ℝ h b.2‖ := by
          rw [ENNReal.ofReal_add (mul_nonneg Cf.coe_nonneg (norm_nonneg _))
            (mul_nonneg Cg.coe_nonneg (norm_nonneg _)),
            ENNReal.ofReal_mul Cf.coe_nonneg, ENNReal.ofReal_mul Cg.coe_nonneg,
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  calc edist (lieDerivG h g a.1 a.2) (lieDerivG h g b.1 b.2)
    _ ≤ (Cf : ℝ≥0∞) * ((Kg : ℝ≥0∞) * edist a b) +
          (Cg : ℝ≥0∞) * ((Kf : ℝ≥0∞) * edist a b) := by
        refine hed.trans (add_le_add ?_ ?_)
        · exact mul_le_mul_of_nonneg_left (hKg ha.1.2 hb.1.2) bot_le
        · exact mul_le_mul_of_nonneg_left (hKf ha.1.1 hb.1.1) bot_le
    _ = ((Cf * Kg + Cg * Kf : ℝ≥0) : ℝ≥0∞) * edist a b := by push_cast; ring

private lemma locallyLipschitz_tissfModify {n m : ℕ} {h : State n → ℝ}
    {g : ℝ → State n → (Input m →L[ℝ] State n)} {σ : ℝ → ℝ} {k : ℝ → State n → Input m}
    (hh : ContDiff ℝ 2 h) (hg : ContDiff ℝ 1 (uncurry g)) (hσ_diff : ContDiff ℝ 1 σ)
    (hk_lip : LocallyLipschitz (uncurry k)) :
    LocallyLipschitz (uncurry (fun t z ↦ tissfModify h g σ t z (k t z))) := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  have hσh_lip : LocallyLipschitz (fun p : ℝ × State n ↦ σ (h p.2)) :=
    (locallyLipschitz_of_contDiff_one hσ_diff).comp
      ((locallyLipschitz_of_contDiff_one hh1).comp LipschitzWith.prod_snd.locallyLipschitz)
  have hlg_lip : LocallyLipschitz (fun p : ℝ × State n ↦ lieDerivG h g p.1 p.2) :=
    locallyLipschitz_lieDerivG hh hg
  have hlgt_lip : LocallyLipschitz (fun p : ℝ × State n ↦ lieDerivGTranspose h g p.1 p.2) := by
    intro p
    obtain ⟨K, U, hU, hK⟩ := hlg_lip p
    refine ⟨K, U, hU, fun a ha b hb ↦ ?_⟩
    have hdist : edist (lieDerivGTranspose h g a.1 a.2) (lieDerivGTranspose h g b.1 b.2) =
        edist (lieDerivG h g a.1 a.2) (lieDerivG h g b.1 b.2) := by
      rw [edist_dist, dist_eq_norm, edist_dist, dist_eq_norm, lieDerivGTranspose_def,
        lieDerivGTranspose_def, ← map_sub, LinearIsometryEquiv.norm_map]
    rw [hdist]
    exact hK ha hb
  have hsmul_lip : LocallyLipschitz
      (fun p : ℝ × State n ↦ σ (h p.2) • lieDerivGTranspose h g p.1 p.2) :=
    locallyLipschitz_smul_vec hσh_lip hlgt_lip
  have hfun : uncurry (fun t z ↦ tissfModify h g σ t z (k t z)) =
      fun p : ℝ × State n ↦ k p.1 p.2 + σ (h p.2) • lieDerivGTranspose h g p.1 p.2 := by
    funext ⟨t, z⟩
    exact tissfModify_apply h g σ t z (k t z)
  rw [hfun]
  exact hk_lip.add hsmul_lip

/-- **TISSf Controller Modification Safety Theorem**:
If `k` is locally Lipschitz and satisfies the nominal CBF condition on all of `[0, ∞) × ℝ^n`, then
`tissfModify h g σ` is locally Lipschitz and renders $S_\delta$ forward invariant. -/
theorem safety_of_tissfModify {n m : ℕ} {h : State n → ℝ}
    (hh : ContDiff ℝ 2 h) {f : ℝ → State n → State n}
    {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {σ α : ℝ → ℝ} {k : ℝ → State n → Input m} {d : ℝ → Input m}
    {δ : ℝ} {x : ℝ → State n}
    (hf : LocallyLipschitz (uncurry f)) (hg : ContDiff ℝ 1 (uncurry g))
    (htissf : IsTISSfCBFWith h f g σ α) (hσ_deriv : ∀ r : ℝ, deriv σ r ≤ 0)
    (hα_inv : ContDiff ℝ 1 (isTISSfCBFWith_iff.mp htissf).2.2.1.invFun)
    (hk_lip : LocallyLipschitz (uncurry k))
    (hk_cbf : ∀ t ≥ (0 : ℝ), ∀ x : State n, -α (h x) ≤ barrierDeriv h f g t x (k t x))
    (hd_meas : AEStronglyMeasurable d (volume.restrict (Ici 0)))
    (hd_bd : ∀ t ≥ (0 : ℝ), ‖d t‖ ≤ δ)
    (hx_sol : IsCaratheodorySol
      (disturbedClosedLoopField f g (fun t z ↦ tissfModify h g σ t z (k t z)) d) x)
    (hx0 : x 0 ∈ issfSafeSet h (isTISSfCBFWith_iff.mp htissf).2.2.1 σ δ) :
    ∀ t ≥ (0 : ℝ), x t ∈ issfSafeSet h (isTISSfCBFWith_iff.mp htissf).2.2.1 σ δ := by
  obtain ⟨hσ_diff, _, _, _⟩ := isTISSfCBFWith_iff.mp htissf
  exact safety_of_tissf_cbfWith (hh.of_le one_le_two) hf (locallyLipschitz_of_contDiff_one hg)
    htissf hσ_deriv hα_inv (locallyLipschitz_tissfModify hh hg hσ_diff hk_lip)
    (fun t ht x ↦ tissfModify_satisfies_condition (hk_cbf t ht x))
    hd_meas hd_bd hx_sol hx0

/-- **Arbitrarily Small Safety Violation**:
For any $\varepsilon > 0$ and disturbance bound $\delta \ge 0$, if
$\sigma(r) > \delta^2 / (4 (-\alpha(-\varepsilon)))$ for all $r \le -\varepsilon$ (with
$\sigma > 0$ everywhere), then $S_\delta \subseteq \{x \mid h(x) > -\varepsilon\}$. -/
theorem issfSafeSet_subset_gt_of_large_gain {E : Type*} {h : E → ℝ}
    {α : ℝ → ℝ} (hα : IsExtendedClassKInf α) {σ : ℝ → ℝ} (hσ_pos : ∀ r : ℝ, 0 < σ r)
    {δ ε : ℝ} (hε : 0 < ε)
    (hσ_large : ∀ r ≤ -ε, δ ^ 2 / (4 * (-α (-ε))) < σ r) :
    issfSafeSet h hα σ δ ⊆ {x | -ε < h x} := by
  intro x hx
  rw [Set.mem_ofPred_eq]
  by_contra hle
  push Not at hle
  rw [mem_issfSafeSet_iff, issfBarrier_apply, issfMargin_def] at hx
  have hinv_le : hα.invFun (-(δ ^ 2) / (4 * σ (h x))) ≤ h x := by linarith
  have hα_ge : -(δ ^ 2) / (4 * σ (h x)) ≤ α (h x) := by
    have hmono := hα.strictMono.monotone hinv_le
    rwa [hα.apply_invFun] at hmono
  have hα_neg : α (-ε) < 0 := hα.neg_iff.mpr (by linarith)
  have hα_pos : 0 < -α (-ε) := neg_pos.mpr hα_neg
  have hα_hx : α (h x) ≤ α (-ε) := hα.strictMono.monotone hle
  have hσ_hx : δ ^ 2 / (4 * (-α (-ε))) < σ (h x) := hσ_large (h x) hle
  have hσ_hx_pos : 0 < σ (h x) := hσ_pos (h x)
  have hmul : δ ^ 2 < 4 * (-α (-ε)) * σ (h x) := by
    have h1 := (div_lt_iff₀ (by positivity : 0 < 4 * (-α (-ε)))).mp hσ_hx
    linarith
  have hdiv : α (-ε) < -(δ ^ 2) / (4 * σ (h x)) := by
    rw [lt_div_iff₀ (by positivity : 0 < 4 * σ (h x))]
    linarith
  linarith

/-- Exponential gain specialization of `issfSafeSet_subset_gt_of_large_gain`: for any
$\varepsilon > 0$ and $\lambda > 0$, choosing
$\sigma_0 > \frac{\delta^2}{4(-\alpha(-\varepsilon))} \exp(-\lambda\varepsilon)$ guarantees
$S_\delta \subseteq \{x \mid h(x) > -\varepsilon\}$. -/
theorem issfSafeSet_subset_gt_of_expTunableGain {E : Type*} {h : E → ℝ}
    {α : ℝ → ℝ} (hα : IsExtendedClassKInf α)
    {δ ε σ₀ lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    (hσ₀ : (δ ^ 2 / (4 * (-α (-ε)))) * Real.exp (-lam * ε) < σ₀) :
    issfSafeSet h hα (expTunableGain σ₀ lam) δ ⊆ {x | -ε < h x} := by
  have hα_pos : 0 < -α (-ε) := neg_pos.mpr (hα.neg_iff.mpr (by linarith))
  have hσ₀_pos : 0 < σ₀ :=
    lt_of_le_of_lt (mul_nonneg (div_nonneg (sq_nonneg δ) (by positivity)) (Real.exp_pos _).le) hσ₀
  refine issfSafeSet_subset_gt_of_large_gain hα (expTunableGain_pos hσ₀_pos lam) hε fun r hr ↦ ?_
  rw [expTunableGain_apply]
  have hexp_ge : Real.exp (lam * ε) ≤ Real.exp (-lam * r) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hmul : (δ ^ 2 / (4 * (-α (-ε)))) * Real.exp (-lam * ε) * Real.exp (lam * ε) <
      σ₀ * Real.exp (-lam * r) := by
    calc (δ ^ 2 / (4 * (-α (-ε)))) * Real.exp (-lam * ε) * Real.exp (lam * ε)
      _ < σ₀ * Real.exp (lam * ε) := mul_lt_mul_of_pos_right hσ₀ (Real.exp_pos _)
      _ ≤ σ₀ * Real.exp (-lam * r) := mul_le_mul_of_nonneg_left hexp_ge hσ₀_pos.le
  have hcancel : (δ ^ 2 / (4 * (-α (-ε)))) * Real.exp (-lam * ε) * Real.exp (lam * ε) =
      δ ^ 2 / (4 * (-α (-ε))) := by
    rw [mul_assoc, ← Real.exp_add]
    have hzero : -lam * ε + lam * ε = 0 := by ring
    rw [hzero, Real.exp_zero, mul_one]
  rwa [hcancel] at hmul

/-- **Delay-Free TISSf Design Treating Delay as Disturbance**:
Applying a delay-free TISSf controller $k_{\rm fb}(t, x)$ satisfying the delay-free TISSf-CBF
condition directly to a delayed system (corresponding to $\hat{x}_{\rm p} = x$ and
$\hat{t}_{\rm p} = t$) renders $S_{\hat{\delta}}$ forward invariant whenever
$\|d(t) + k_{\rm fb}(t - \tau, x(t - \tau)) - k_{\rm fb}(t, x(t))\| \le \hat{\delta}$. -/
theorem safety_of_delayFree_as_approx_predictor {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {d : ℝ → Input m} {τ : ℝ} {σ α : ℝ → ℝ}
    {k_fb : ℝ → State n → Input m}
    {u₀ : InputHistory τ m} {δ δhat : ℝ} {x : ℝ → State n} {uhat : ℝ → Input m}
    (hτ : 0 < τ) (hh : ContDiff ℝ 1 h) (hf : LocallyLipschitz (uncurry f))
    (hg : LocallyLipschitz (uncurry g)) (hσ_diff : ContDiff ℝ 1 σ)
    (hσ_pos : ∀ r : ℝ, 0 < σ r) (hσ_deriv : ∀ r : ℝ, deriv σ r ≤ 0)
    (hα : IsExtendedClassKInf α) (hα_inv : ContDiff ℝ 1 hα.invFun)
    (hk_fb : ∀ t ≥ (0 : ℝ), ∀ z : State n,
      -α (h z) + σ (h z) * ‖lieDerivG h g t z‖ ^ 2 ≤ barrierDeriv h f g t z (k_fb t z))
    (hd_meas : AEStronglyMeasurable d (volume.restrict (Ici 0)))
    (hd_bd : ∀ t ≥ (0 : ℝ), ‖d t‖ ≤ δ)
    (htraj : IsDisturbedDelayedClosedLoopTraj f g d τ u₀ (fun t z _ ↦ k_fb t z) x uhat)
    (hdhat_bd : ∀ t ≥ (0 : ℝ),
      ‖effectiveDisturbance d uhat
        (idealInputOfTraj τ u₀
          (fun t z η ↦ k_fb (t + τ) (disturbedPredictorFlow f g d τ τ t z η)) x uhat)
        τ t‖ ≤ δhat)
    (hx_init : ∀ t ∈ Icc 0 τ, x t ∈ issfSafeSet h hα σ δhat) :
    ∀ t ≥ (0 : ℝ), x t ∈ issfSafeSet h hα σ δhat :=
  safety_of_approx_predictor_tissf_cbf hτ hh hf hg hσ_diff hσ_pos hσ_deriv
    hα hα_inv
    (fun t ht z η ↦ hk_fb (t + τ) (by linarith) (disturbedPredictorFlow f g d τ τ t z η))
    hd_meas hd_bd htraj hdhat_bd hx_init

end TunableGainAndRemark2

end Papers.arxiv_2205_14567
