module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, "On the behavior of
   multidimensional axisymmetric solutions of the repulsive Euler-Poisson equations",
   arXiv:2201.11099, https://arxiv.org/abs/2201.11099, DOI:
   https://doi.org/10.1016/j.physd.2022.133578. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11099.CharacteristicFlow

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharp Lemma 4, Inverse-Characteristic Reconstruction, Continuation, and Disproof

Formalization of the sharp compact/boundedness continuation lemma, inverse-characteristic
reconstruction (`reconstruct_polarSol_of_q_pos`, `polarSol_exists_of_uv_solOn`,
`polarSol_extend_of_div_bdd`), the counterexample `not_lemmaP4_unbounded_noncompact` showing why
boundedness on `[0, t_*) × [0, ∞)` cannot be relaxed to compact spatial intervals, and the
affine global smoothness corollary (`affine_global_smooth_pos_density`).

## Main declarations

* `polarSol_div_bddOn_compact`: boundedness of `D, λ` on compact rectangles `[t₁, t₂] × [0, R]`.
* `tendsto_charRadius_atTop_of_bdd`: properness of `r₀ ↦ charRadiusCurve d (fun _ ↦ G₀) ... r₀ t`.
* `reconstruct_polarSol_of_q_pos`, `polarSol_exists_of_uv_solOn`, `polarSol_extend_of_div_bdd`:
  reconstruction from `q > 0` or bounded `(u, v)`, and sharp continuation past `t_*`.
* `not_lemmaP4_unbounded_noncompact`: disproof of unguarded noncompact Lemma `\ref{P4}` for `d = 2`.
* `affine_global_smooth_pos_density`: global `C^∞` affine solution corollary for `2 ≤ d`.

## Source correspondence

Corresponds to `Radial_EP_5.tex` (`arXiv:2201.11099v2`): Section 3 Lemma `\ref{P4}` (lines 489–507),
Lemma (lines 544–558), and Corollary (lines 561–578).

## Formalization Notes

Lemma `\ref{P4}` (lines 489–507) omits spatial uniformity: `not_lemmaP4_unbounded_noncompact`
constructs an explicit `d = 2` counterexample with globally bounded positive density on `[0, t_*)`
whose divergence `D` is unbounded on `[0, t_*) × [0, ∞)`.
See `README.md` (`## Formalization Notes`).
-/

open Filter Interval MeasureTheory Set Topology
open scoped ContDiff NNReal
namespace Papers.arxiv_2201_11099
public noncomputable section

/-! ### 4. Sharp Compact Lemma, Reconstruction, Continuation, Disproof & Affine Corollary -/

private lemma one_sub_mul_pos {d : ℕ} (hd : 1 ≤ d) {G : ℝ} (hG : G < 1 / (d : ℝ)) :
    0 < 1 - (d : ℝ) * G := by
  rw [lt_div_iff₀ (Nat.cast_pos.mpr (by omega)), mul_comm, ← sub_pos] at hG; exact hG

private lemma cont_of_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} (hf : ∀ s, HasDerivAt f (f' s) s) : Continuous f :=
  continuous_iff_continuousAt.mpr fun s ↦ (hf s).continuousAt

/-- For any `C¹` polar solution, `D` and `λ` are bounded on every compact `[t₁, t₂] × [0, R]`. -/
theorem polarSol_div_bddOn_compact {d : ℕ} {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {F G : ℝ → ℝ → ℝ} (hpol : IsPolarColdPlasmaSolOn d I F G) {t₁ t₂ R : ℝ}
    (hI_sub : Icc t₁ t₂ ⊆ I) :
    ∃ C : ℝ, ∀ t ∈ Icc t₁ t₂, ∀ r ∈ Icc 0 R,
      |radialDivProfile d (F t) r| ≤ C ∧ |radialDivProfile d (G t) r| ≤ C := by
  have hb : ∀ {H : ℝ → ℝ → ℝ}, ContDiffOn ℝ 1 (Function.uncurry H) (I ×ˢ Ici 0) →
      ∃ C : ℝ, ∀ t ∈ Icc t₁ t₂, ∀ r ∈ Icc 0 R, |radialDivProfile d (H t) r| ≤ C := fun {H} hH ↦ by
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ (d : ℝ) * H p.1 p.2 +
        p.2 * fderivWithin ℝ (Function.uncurry H) (I ×ˢ Ici 0) p (0, 1)) (Icc t₁ t₂ ×ˢ Icc 0 R) :=
      ((continuousOn_const.mul hH.continuousOn).add (continuousOn_snd.mul
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
          (hH.continuousOn_fderivWithin (hI.prod (uniqueDiffOn_Ici 0)) le_rfl)))).mono
        fun _ hp ↦ ⟨hI_sub hp.1, hp.2.1⟩
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
    exact ⟨C, fun t ht r hr ↦ by
      have hp := hC (t, r) ⟨ht, hr⟩
      rwa [Real.norm_eq_abs, ← (derivWithin_rad_eq_fderiv hH (hI_sub ht) hr.1).2,
        ← radialDivProfile_def] at hp⟩
  have hp := (isPolarColdPlasmaSolOn_def d I F G).mp hpol
  obtain ⟨C₁, hC₁⟩ := hb hp.1; obtain ⟨C₂, hC₂⟩ := hb hp.2.1
  exact ⟨max C₁ C₂, fun t ht r hr ↦
    ⟨(hC₁ t ht r hr).trans (le_max_left _ _), (hC₂ t ht r hr).trans (le_max_right _ _)⟩⟩

private lemma exists_contDiff_one_extension {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0)) :
    ∃ f_ext : ℝ → ℝ, ContDiff ℝ 1 f_ext ∧ EqOn f_ext f (Ici 0) := by
  let f' := derivWithin f (Ici 0); let q : ℝ → ℝ := fun r ↦ f 0 + f' 0 * r
  let f_ext : ℝ → ℝ := fun r ↦ if 0 ≤ r then f r else q r
  have hf_d : ∀ r, HasDerivAt f_ext (if 0 ≤ r then f' r else f' 0) r := fun r ↦ by
    have hq : HasDerivAt q (f' 0) r :=
      ((hasDerivAt_const r (f 0)).add ((hasDerivAt_id' r).const_mul (f' 0))).congr_deriv (by ring)
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · simpa [hr.not_ge] using hq.congr_of_eventuallyEq
        (Eventually.mono (Iio_mem_nhds hr) fun x hx ↦ by simp [f_ext, hx.not_ge])
    · simp only [le_rfl, ↓reduceIte, ← hasDerivWithinAt_univ]; rw [← Ici_union_Iic]
      exact (((hf.differentiableOn one_ne_zero 0 le_rfl).hasDerivWithinAt).congr
        (fun x (hx : 0 ≤ x) ↦ by simp [f_ext, hx]) (by simp [f_ext])).union
        (hq.hasDerivWithinAt.congr (fun x (hx : x ≤ 0) ↦ by
          rcases hx.eq_or_lt with rfl | h <;> simp [f_ext, q, *]) (by simp [f_ext, q]))
    · simpa [hr.le] using (hasDerivAt_Ici_of_c1 hf hr).congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds hr) fun x hx ↦ by simp [f_ext, hx.le])
  refine ⟨f_ext, contDiff_one_iff_deriv.mpr ⟨fun r ↦ (hf_d r).differentiableAt, ?_⟩,
    fun _ (h : 0 ≤ _) ↦ by simp [f_ext, h]⟩
  rw [show deriv f_ext = fun r ↦ if 0 ≤ r then f' r else f' 0 from funext fun r ↦ (hf_d r).deriv]
  exact continuous_if_le continuous_const continuous_id
    ((hf.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono fun _ h ↦ h)
    continuousOn_const fun _ h ↦ by rw [← h]

theorem charVarQ_congr {d : ℕ} {G₁ F₁ G₂ F₂ : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hG : EqOn G₁ G₂ (Ici 0)) (hF : EqOn F₁ F₂ (Ici 0)) (t : ℝ) :
    charVarQ d G₁ F₁ r₀ t = charVarQ d G₂ F₂ r₀ t := by
  simp only [charVarQ_def, charVarP1_def]; congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ congrArg (r₀ * ·) (EventuallyEq.deriv_eq ?_)
  filter_upwards [Ioi_mem_nhds hr₀] with ρ (hρ : 0 < ρ); rw [hG hρ.le, hF hρ.le]

theorem polarSol_density_along_char {d : ℕ} (hd : 2 ≤ d) {I : Set ℝ}
    (hI0 : (0 : ℝ) ∈ I) (hI_sub : I ⊆ Ici 0) (hI_conv : Convex ℝ I) (hI_ud : UniqueDiffOn ℝ I)
    {F G : ℝ → ℝ → ℝ} (hpol : IsPolarColdPlasmaSolOn d I F G) {F₀ G₀ : ℝ → ℝ}
    (h0 : ∀ r ≥ 0, F 0 r = F₀ r ∧ G 0 r = G₀ r) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hG₀ : G₀ r₀ < 1 / (d : ℝ)) {t : ℝ} (ht : t ∈ I) :
    radialDensityProfile d (G t) (charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀ t) =
      ((1 - (d : ℝ) * (charTraj d (G₀ r₀) (F₀ r₀) t).1) / (1 - (d : ℝ) * G₀ r₀)) *
        (radialDensityProfile d G₀ r₀ / charVarQ d G₀ F₀ r₀ t) ∧
    0 < charVarQ d G₀ F₀ r₀ t := by
  have hjac := (polarSol_radon_jacobian_eq hd hI0 hI_sub hI_conv hI_ud hpol hr₀
    (by rw [(h0 r₀ hr₀.le).2]; exact hG₀)).2 t ht
  have hrt : charRadiusCurve d G F r₀ t = charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀ t := by
    simp only [charRadiusCurve_def, (h0 r₀ hr₀.le).1, (h0 r₀ hr₀.le).2]
  have hGn0 : radialDensityProfile d (G 0) r₀ = radialDensityProfile d G₀ r₀ := by
    rw [radialDensityProfile_def, radialDivProfile_def, radialDensityProfile_def,
      radialDivProfile_def, (h0 r₀ hr₀.le).2,
      derivWithin_congr (fun ρ hρ ↦ (h0 ρ hρ).2) (h0 r₀ hr₀.le).2]
  have hq := charVarQ_congr (d := d) hr₀ (fun ρ hρ ↦ (h0 ρ hρ).2) (fun ρ hρ ↦ (h0 ρ hρ).1) t
  rw [hrt, (h0 r₀ hr₀.le).1, (h0 r₀ hr₀.le).2, hGn0, hq] at hjac; exact ⟨hjac.2.2.2.2, hjac.2.2.1⟩

/-- Properness of `r₀ ↦ charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀ t` when `G₀ ≤ 1 / d - δ`
(`0 < δ`) and `|F₀| ≤ M` on `[0, ∞)`. -/
theorem tendsto_charRadius_atTop_of_bdd {d : ℕ} (hd : 2 ≤ d) {F₀ G₀ : ℝ → ℝ} {δ M : ℝ}
    (hδ : 0 < δ) (hG₀ : ∀ r ≥ 0, G₀ r ≤ 1 / (d : ℝ) - δ) (hF₀ : ∀ r ≥ 0, |F₀ r| ≤ M) :
    (∃ c > (0 : ℝ), ∀ r₀ ≥ 0, ∀ t : ℝ,
      c * r₀ ≤ charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀ t) ∧
    ∀ t : ℝ, Tendsto (fun r₀ ↦ charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀ t) atTop atTop := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let G_top := 1 / (d : ℝ) - δ; have hG_top_lt : G_top < 1 / (d : ℝ) := by dsimp [G_top]; linarith
  let S_max := max 1 (newtonCoord d G_top); have hS_ge1 : 1 ≤ S_max := le_max_left _ _
  let E_max := (1 / 2) * (M * S_max) ^ 2 + newtonPotential d S_max
  obtain ⟨s_low, hs_low_pos, hs_low⟩ := Metric.eventually_nhds_iff.mp <|
    eventually_nhdsWithin_iff.mp <| (tendsto_newtonPotential_zero hd).eventually
      (eventually_gt_atTop E_max)
  let s_l := min (1 / 2) (s_low / 2)
  have hs_l_pos : 0 < s_l := lt_min (by norm_num) (by positivity)
  let C_d : ℝ := (d : ℝ) * ((d : ℝ) - 2) * M ^ 2 / 2 + ((d : ℝ) - 2) / 2 + 1
  have hC_ge1 : 1 ≤ C_d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have : 0 ≤ (d : ℝ) * ((d : ℝ) - 2) * M ^ 2 / 2 + ((d : ℝ) - 2) / 2 := by positivity
    dsimp [C_d]; linarith
  let c₂ : ℝ := if d = 2 then Real.exp (-(M ^ 2 + 1 / 2)) else C_d⁻¹
  let c := min (s_l / S_max) c₂
  have hc_pos : 0 < c := lt_min (div_pos hs_l_pos (zero_lt_one.trans_le hS_ge1))
    (by by_cases h : d = 2 <;> simp [c₂, h, Real.exp_pos, zero_lt_one.trans_le hC_ge1])
  have hbd : ∀ r₀ ≥ 0, ∀ t : ℝ, c * r₀ ≤ charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀ t := by
    intro r₀ hr₀ t; rcases hr₀.eq_or_lt with rfl | hr₀_pos; · simp
    have hGr : G₀ r₀ < 1 / (d : ℝ) := (hG₀ r₀ hr₀).trans_lt hG_top_lt
    let g := (charTraj d (G₀ r₀) (F₀ r₀) t).1; let f := (charTraj d (G₀ r₀) (F₀ r₀) t).2
    have hg_lt : g < 1 / (d : ℝ) := charTraj_fst_lt hd hGr t
    let s₀ := newtonCoord d (G₀ r₀); let s₁ := newtonCoord d g
    have hs₀_pos := newtonCoord_pos hd1 hGr; have hs₁_pos := newtonCoord_pos hd1 hg_lt
    have hs₀_le : s₀ ≤ S_max := le_trans ((hG₀ r₀ hr₀).eq_or_lt.elim
      (fun h ↦ by dsimp [s₀, G_top]; rw [h])
      fun h ↦ ((strictMonoOn_newtonCoord hd1) hGr hG_top_lt h).le) (le_max_right _ _)
    have hs_inv : ∀ {G : ℝ}, G < 1 / (d : ℝ) → newtonCoord d G ^ d * (1 - (d : ℝ) * G) = 1 :=
      fun {G} hG ↦ by
        have h := invNewtonCoord_newtonCoord hd1 hG
        rw [invNewtonCoord_def, div_eq_iff hd_pos.ne'] at h
        rw [show 1 - (d : ℝ) * G = (newtonCoord d G ^ d)⁻¹ by
          rw [← zpow_natCast, ← zpow_neg]; linarith]
        exact mul_inv_cancel₀ (pow_pos (newtonCoord_pos hd1 hG) d).ne'
    have hratio : charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀ t = r₀ * (s₁ / s₀) := by
      have hpow := pow_mul_one_sub_mul_G_eq convex_univ ((isCharSol_charTraj hd (F₀ := F₀ r₀)
        hGr).isCharSolOn univ) (fun s _ ↦ (hasDerivAt_charRadiusCurve hd (fun _ ↦ G₀)
          (fun _ ↦ F₀) hGr s).hasDerivWithinAt) (mem_univ 0) (mem_univ t)
      rw [charTraj_zero, charRadiusCurve_zero] at hpow
      have hpow' : (charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀ t * s₀) ^ d *
          (1 - (d : ℝ) * g) = (r₀ * s₁) ^ d * (1 - (d : ℝ) * g) := by
        calc _ = (charRadiusCurve d _ _ r₀ t ^ d * (1 - (d : ℝ) * g)) * s₀ ^ d := by
              rw [mul_pow]; ring
          _ = r₀ ^ d * (s₀ ^ d * (1 - (d : ℝ) * G₀ r₀)) := by rw [hpow]; ring
          _ = r₀ ^ d * 1 := by rw [hs_inv hGr]
          _ = r₀ ^ d * (s₁ ^ d * (1 - (d : ℝ) * g)) := by rw [hs_inv hg_lt]
          _ = (r₀ * s₁) ^ d * (1 - (d : ℝ) * g) := by rw [mul_pow]; ring
      exact (eq_div_of_mul_eq hs₀_pos.ne' ((pow_left_inj₀ (mul_pos (charRadiusCurve_pos d _ _
        hr₀_pos t) hs₀_pos).le (mul_pos hr₀_pos hs₁_pos).le (by omega)).mp
        (mul_right_cancel₀ (one_sub_mul_pos hd1 hg_lt).ne' hpow'))).trans (by ring)
    have hpot_le : newtonPotential d s₁ ≤ (1 / 2) * (F₀ r₀ * s₀) ^ 2 + newtonPotential d s₀ := by
      have : 0 ≤ (1 / 2 : ℝ) * (f * s₁) ^ 2 := by positivity
      have h2 := charEnergy_charTraj hd (F₀ := F₀ r₀) hGr t
      rw [charEnergy_def, charEnergy_def] at h2; linarith
    have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hF₀ r₀ hr₀)
    have hc_le : c ≤ s₁ / s₀ := by
      rcases le_or_gt 1 s₀ with hs₀_ge1 | hs₀_lt1
      · have hE_le : newtonPotential d s₁ ≤ E_max := by
          have hF_le : (F₀ r₀ * s₀) ^ 2 ≤ (M * S_max) ^ 2 := by
            rw [← sq_abs (F₀ r₀ * s₀), abs_mul, abs_of_pos hs₀_pos]
            exact sq_le_sq' (by nlinarith [abs_nonneg (F₀ r₀), hF₀ r₀ hr₀, hs₀_le])
              (mul_le_mul (hF₀ r₀ hr₀) hs₀_le hs₀_pos.le hM_nn)
          have hV := (strictMonoOn_newtonPotential_Ici hd1).monotoneOn hs₀_ge1 hS_ge1 hs₀_le
          dsimp [E_max]; linarith
        have hs₁_ge : s_l ≤ s₁ := by
          by_contra! hlt
          have hdist : dist s₁ 0 < s_low := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hs₁_pos]
            exact hlt.trans_le ((min_le_right _ _).trans (by linarith))
          linarith [hs_low hdist hs₁_pos]
        exact le_trans (min_le_left _ _) (div_le_div₀ hs₁_pos.le hs₁_ge hs₀_pos hs₀_le)
      · have hF_le : (F₀ r₀ * s₀) ^ 2 ≤ M ^ 2 := by
          have := mul_le_mul (hF₀ r₀ hr₀) hs₀_lt1.le hs₀_pos.le hM_nn
          rw [← sq_abs (F₀ r₀ * s₀), abs_mul, abs_of_pos hs₀_pos]
          exact sq_le_sq' (by nlinarith [abs_nonneg (F₀ r₀)]) (by nlinarith)
        refine le_trans (min_le_right _ _) ?_; by_cases hd2 : d = 2
        · subst hd2; simp only [c₂, ↓reduceIte]
          rw [newtonPotential_two, newtonPotential_two] at hpot_le
          have hlog : -(M ^ 2 + 1 / 2) ≤ Real.log (s₁ / s₀) := by
            rw [Real.log_div hs₁_pos.ne' hs₀_pos.ne']
            nlinarith [sq_nonneg s₁, (by nlinarith [hs₀_pos, hs₀_lt1] : s₀ ^ 2 ≤ 1)]
          exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (div_pos hs₁_pos hs₀_pos))
        · simp only [c₂, hd2, ↓reduceIte]
          have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast (by omega : 3 ≤ d)
          have hdm2 : 0 ≤ (d : ℝ) - 2 := by linarith
          let A : ℝ := (d : ℝ) * ((d : ℝ) - 2); have hA : 0 < A := mul_pos hd_pos (by linarith)
          have hz : ∀ {x : ℝ}, x ^ (2 - (d : ℤ)) = (x ^ (d - 2))⁻¹ := fun {x} ↦ by
            rw [show (2 - (d : ℤ)) = -((d - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
          rw [newtonPotential_of_ne_two hd2, newtonPotential_of_ne_two hd2,
            hz, hz, sub_div, sub_div, sub_div, sub_div] at hpot_le
          have h1 : (s₁ ^ (d - 2))⁻¹ / A ≤ 1 / 2 * M ^ 2 + 1 / (2 * (d : ℝ)) +
              (s₀ ^ (d - 2))⁻¹ / A := by
            have : 0 ≤ s₁ ^ 2 / (2 * (d : ℝ)) := by positivity
            have : s₀ ^ 2 / (2 * (d : ℝ)) ≤ 1 / (2 * (d : ℝ)) :=
              div_le_div_of_nonneg_right (by nlinarith [hs₀_pos, hs₀_lt1]) (by positivity)
            dsimp only [A] at *; linarith
          have hmul :=
            mul_le_mul_of_nonneg_right h1 (mul_nonneg hA.le (pow_nonneg hs₀_pos.le (d - 2)))
          have hL : (s₁ ^ (d - 2))⁻¹ / A * (A * s₀ ^ (d - 2)) = (s₀ / s₁) ^ (d - 2) := by
            rw [div_pow]; field_simp [hA.ne', hs₀_pos.ne', hs₁_pos.ne']
          have hR1 : (1 / 2 * M ^ 2 + 1 / (2 * (d : ℝ)) + (s₀ ^ (d - 2))⁻¹ / A) *
              (A * s₀ ^ (d - 2)) = (A * M ^ 2 / 2 + ((d : ℝ) - 2) / 2) * s₀ ^ (d - 2) + 1 := by
            have : (s₀ ^ (d - 2))⁻¹ / A * (A * s₀ ^ (d - 2)) = 1 := by
              rw [← mul_assoc, div_mul_cancel₀ _ hA.ne', inv_mul_cancel₀ (pow_pos hs₀_pos _).ne']
            rw [add_mul, this]; dsimp [A]; field_simp [hd_pos.ne']
          have h_cd : (A * M ^ 2 / 2 + ((d : ℝ) - 2) / 2) * s₀ ^ (d - 2) + 1 ≤ C_d := by
            have : s₀ ^ (d - 2) ≤ 1 := pow_le_one₀ hs₀_pos.le hs₀_lt1.le
            have : 0 ≤ A * M ^ 2 / 2 + ((d : ℝ) - 2) / 2 := by positivity
            dsimp [C_d, A] at *; nlinarith
          rw [hL, hR1] at hmul
          have hle := le_of_pow_le_pow_left₀ (by omega) (zero_le_one.trans hC_ge1)
            (hmul.trans (h_cd.trans (le_self_pow₀ hC_ge1 (by omega))))
          simpa [inv_div] using (inv_le_inv₀ (by positivity) (div_pos hs₀_pos hs₁_pos)).mpr hle
    rw [hratio]; exact (mul_le_mul_of_nonneg_right hc_le hr₀).trans_eq (by ring)
  exact ⟨⟨c, hc_pos, hbd⟩, fun t ↦ tendsto_atTop_mono' atTop
    ((eventually_ge_atTop 0).mono fun r₀ hr₀ ↦ hbd r₀ hr₀ t) (tendsto_id.const_mul_atTop hc_pos)⟩

/-- **Inverse-characteristic reconstruction**: under `2 ≤ d`, `IsInitialData d F₀ G₀`, bounded
data, and `q(t, r₀) > 0` on `[0, t_*)`, the characteristic flow yields a `C¹` polar and spatial
solution on `[0, t_*)` with strictly positive density and surjective characteristics. -/
theorem reconstruct_polarSol_of_q_pos {d : ℕ} (hd : 2 ≤ d) {t_star : WithTop ℝ}
    (ht_star : 0 < t_star) {F₀ G₀ : ℝ → ℝ} (hinit : IsInitialData d F₀ G₀)
    (hbdd : ∃ δ M : ℝ, 0 < δ ∧ ∀ r ≥ 0, G₀ r ≤ 1 / (d : ℝ) - δ ∧ |F₀ r| ≤ M)
    (hq_pos : ∀ r₀ > 0, ∀ t ∈ timeInterval t_star, 0 < charVarQ d G₀ F₀ r₀ t) :
    ∃ F G : ℝ → ℝ → ℝ, IsPolarColdPlasmaSolOn d (timeInterval t_star) F G ∧
      IsColdPlasmaSolOn d (timeInterval t_star)
        (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t)) ∧
      (∀ r ≥ 0, F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
      (∀ t ∈ timeInterval t_star, ∀ r ≥ 0, 0 < radialDensityProfile d (G t) r) ∧
      (∀ t ∈ timeInterval t_star, ∀ r₀ ≥ 0,
        F t (charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀ t) =
          (charTraj d (G₀ r₀) (F₀ r₀) t).2 ∧
        G t (charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀ t) =
          (charTraj d (G₀ r₀) (F₀ r₀) t).1) ∧
      (∀ t ∈ timeInterval t_star, ∀ r ≥ 0,
        ∃ r₀ ≥ 0, charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀ t = r) := by
  obtain ⟨hF₀_c2, hG₀_c2, hn₀_pos⟩ := (isInitialData_def d F₀ G₀).mp hinit
  obtain ⟨δ, M, hδ, hBM⟩ := hbdd; have hG₀_lt := lt_inv_dim_init hd hinit
  obtain ⟨F_ext, hF_ext_c1, hF_ext_eq⟩ := exists_contDiff_one_extension (hF₀_c2.of_le one_le_two)
  obtain ⟨G_ext, hG_ext_c1, hG_ext_eq⟩ := exists_contDiff_one_extension (hG₀_c2.of_le one_le_two)
  let U₀ : Set ℝ := {ρ : ℝ | G_ext ρ < 1 / (d : ℝ)}
  have hU₀_open : IsOpen U₀ := isOpen_lt hG_ext_c1.continuous continuous_const
  have hIci_sub_U₀ : Ici 0 ⊆ U₀ := fun r hr ↦ by dsimp [U₀]; rw [hG_ext_eq hr]; exact hG₀_lt r hr
  let R_ext : ℝ → ℝ → ℝ := fun t r₀ ↦
    r₀ * Real.exp (∫ τ in (0 : ℝ)..t, (charTraj d (G_ext r₀) (F_ext r₀) τ).2)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, R_ext p.1 p.2)
  have hR_eq : ∀ t : ℝ, ∀ r₀ ≥ 0,
      R_ext t r₀ = charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀ t :=
    fun t r₀ hr₀ ↦ by dsimp [R_ext]; rw [charRadiusCurve_def, hG_ext_eq hr₀, hF_ext_eq hr₀]
  have hΦ_c1 : ContDiffOn ℝ 1 Φ (univ ×ˢ U₀) := by
    let H : ℝ × ℝ → ℝ → ℝ := fun p s ↦ (charTraj d (G_ext p.2) (F_ext p.2) (p.1 * s)).2
    have hH_c1 : ContDiffOn ℝ (1 : ℕ∞) H.uncurry ((univ ×ˢ U₀) ×ˢ [[(0 : ℝ), 1]]) :=
      contDiff_snd.contDiffOn.comp (((contDiffOn_charTraj hd).of_le (by simp)).comp
        (((hG_ext_c1.comp (contDiff_snd.comp contDiff_fst)).prodMk
          (hF_ext_c1.comp (contDiff_snd.comp contDiff_fst))).contDiffOn.prodMk
            ((contDiff_fst.comp contDiff_fst).mul contDiff_snd).contDiffOn)
        fun q hq ↦ ⟨hq.1.2, mem_univ _⟩) (mapsTo_univ _ _)
    have hInt := hH_c1.parametric_intervalIntegral (μ := volume) (isOpen_univ.prod hU₀_open)
    exact contDiffOn_fst.prodMk ((contDiffOn_snd.mul (contDiffOn_fst.mul hInt).exp).congr
      fun p _ ↦ by
        dsimp [R_ext]; rw [show (∫ τ in (0 : ℝ)..p.1, (charTraj d (G_ext p.2)
          (F_ext p.2) τ).2) = p.1 * ∫ s in (0 : ℝ)..1, H p s from by
            simpa only [mul_zero, mul_one, smul_eq_mul, H] using
              (intervalIntegral.smul_integral_comp_mul_left (fun τ ↦ (charTraj d (G_ext p.2)
                (F_ext p.2) τ).2) p.1 (a := 0) (b := 1)).symm])
  have hq_ext_pos : ∀ t ∈ timeInterval t_star, ∀ r₀ ≥ 0, 0 < charVarQ d G_ext F_ext r₀ t :=
    fun t ht r₀ hr₀ ↦ hr₀.eq_or_lt.elim (fun h ↦ by subst h; simp [charVarQ_origin]) fun h ↦ by
      rw [charVarQ_congr h hG_ext_eq hF_ext_eq t]; exact hq_pos r₀ h t ht
  have hR_d : ∀ t ∈ timeInterval t_star, ∀ r₀ ≥ 0, HasDerivAt (R_ext t) (Real.exp
      (∫ τ in (0 : ℝ)..t, (charTraj d (G_ext r₀) (F_ext r₀) τ).2) * charVarQ d G_ext F_ext r₀ t)
      r₀ := fun t _ r₀ hr₀ ↦ hasDerivAt_charRadius_rad_open hd hU₀_open (hIci_sub_U₀ hr₀)
    hG_ext_c1.contDiffOn hF_ext_c1.contDiffOn (fun _ h ↦ h) t
  have hR_mono : ∀ t ∈ timeInterval t_star, StrictMonoOn (R_ext t) (Ici 0) := fun t ht ↦
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun r₀ hr₀ ↦ (hR_d t ht r₀ hr₀).continuousAt.continuousWithinAt) fun r₀ hr₀ ↦ by
        rw [(hR_d t ht r₀ (interior_subset hr₀)).deriv]
        exact mul_pos (Real.exp_pos _) (hq_ext_pos t ht r₀ (interior_subset hr₀))
  have hR_surj : ∀ t ∈ timeInterval t_star, ∀ r ≥ 0, ∃ r₀ ≥ 0, R_ext t r₀ = r := fun t ht r hr ↦ by
    have htend := ((tendsto_charRadius_atTop_of_bdd hd hδ (fun s hs ↦ (hBM s hs).1)
      (fun s hs ↦ (hBM s hs).2)).2 t).congr'
      ((eventually_ge_atTop 0).mono fun s hs ↦ (hR_eq t s hs).symm)
    obtain ⟨B, hBr, hB0⟩ := ((htend.eventually (eventually_ge_atTop r)).and
      (eventually_ge_atTop 0)).exists
    obtain ⟨r₀, hr₀, hr₀_eq⟩ := intermediate_value_Icc hB0
      (fun s hs ↦ (hR_d t ht s hs.1).continuousAt.continuousWithinAt)
      ⟨by simpa [R_ext] using hr, hBr⟩
    exact ⟨r₀, hr₀.1, hr₀_eq⟩
  let r₀_inv : ℝ → ℝ → ℝ := fun t r ↦ by
    classical exact if h : ∃ ρ ≥ 0, R_ext t ρ = r then h.choose else 0
  have hr₀_mem : ∀ t ∈ timeInterval t_star, ∀ r ≥ 0, 0 ≤ r₀_inv t r ∧ R_ext t (r₀_inv t r) = r :=
    fun t ht r hr ↦ by
      classical dsimp [r₀_inv]; split_ifs with h
      exacts [h.choose_spec, (h (hR_surj t ht r hr)).elim]
  have hr₀_uniq : ∀ {t : ℝ}, t ∈ timeInterval t_star → ∀ {r₀ : ℝ}, 0 ≤ r₀ →
      r₀_inv t (R_ext t r₀) = r₀ := fun {t} ht {r₀} hr₀ ↦
    (hR_mono t ht).injOn (hr₀_mem t ht _ (by dsimp [R_ext]; positivity)).1 hr₀
      (hr₀_mem t ht _ (by dsimp [R_ext]; positivity)).2
  let F : ℝ → ℝ → ℝ := fun t r ↦ (charTraj d (G₀ (r₀_inv t r)) (F₀ (r₀_inv t r)) t).2
  let G : ℝ → ℝ → ℝ := fun t r ↦ (charTraj d (G₀ (r₀_inv t r)) (F₀ (r₀_inv t r)) t).1
  have hinv_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (p.1, r₀_inv p.1 p.2))
      (timeInterval t_star ×ˢ Ici 0) := fun ⟨t₀, r_pt⟩ ⟨ht₀, hr_pt⟩ ↦ by
    let r₀ := r₀_inv t₀ r_pt; have hr₀_nn : 0 ≤ r₀ := (hr₀_mem t₀ ht₀ r_pt hr_pt).1
    have hΦ_at : ContDiffAt ℝ (1 : ℕ∞) Φ (t₀, r₀) :=
      hΦ_c1.contDiffAt ((isOpen_univ.prod hU₀_open).mem_nhds ⟨mem_univ _, hIci_sub_U₀ hr₀_nn⟩)
    let a := (charTraj d (G_ext r₀) (F_ext r₀) t₀).2 * R_ext t₀ r₀
    let b := Real.exp (∫ τ in (0 : ℝ)..t₀, (charTraj d (G_ext r₀) (F_ext r₀) τ).2) *
      charVarQ d G_ext F_ext r₀ t₀
    have hb_pos : 0 < b := mul_pos (Real.exp_pos _) (hq_ext_pos t₀ ht₀ r₀ hr₀_nn)
    let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      { toFun := fun v ↦ (v.1, a * v.1 + b * v.2), invFun := fun w ↦ (w.1, (w.2 - a * w.1) / b),
        map_add' := fun _ _ ↦ by ext <;> simp; ring,
        map_smul' := fun _ _ ↦ by ext <;> simp; ring,
        left_inv := fun _ ↦ by ext <;> simp [hb_pos.ne'],
        right_inv := fun _ ↦ by ext <;> simp; field_simp [hb_pos.ne']; ring,
        continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
    have hΦ_d : HasFDerivAt Φ (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (t₀, r₀) := by
      have hfd := (hΦ_at.differentiableAt one_ne_zero).hasFDerivAt
      have hG₀' : G_ext r₀ < 1 / (d : ℝ) := (hG_ext_eq hr₀_nn) ▸ hG₀_lt r₀ hr₀_nn
      have hRt : HasDerivAt (fun t ↦ R_ext t r₀) a t₀ :=
        (((isCharSol_charTraj hd (F₀ := F_ext r₀) hG₀').continuous_F.integral_hasStrictDerivAt
          0 t₀).hasDerivAt.exp.const_mul r₀).congr_deriv (by dsimp [a, R_ext]; ring)
      have hc1 := (hfd.comp_hasDerivAt t₀ ((hasDerivAt_id' t₀).prodMk
        (hasDerivAt_const t₀ r₀))).unique ((hasDerivAt_id' t₀).prodMk hRt)
      have hc2 := (hfd.comp_hasDerivAt r₀ ((hasDerivAt_const r₀ t₀).prodMk
        (hasDerivAt_id' r₀))).unique ((hasDerivAt_const r₀ t₀).prodMk (hR_d t₀ ht₀ r₀ hr₀_nn))
      refine hfd.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_)
      rw [show (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
        map_add, map_smul, map_smul, map_add, map_smul, map_smul, hc1, hc2]; ext <;> simp [L, b]
    let Ψ := hΦ_at.localInverse hΦ_d one_ne_zero
    have hpt : (t₀, r_pt) = Φ (t₀, r₀) := Prod.ext rfl (hr₀_mem t₀ ht₀ r_pt hr_pt).2.symm
    have hΨ_eq : ∀ q ∈ timeInterval t_star ×ˢ Ici 0, Φ (Ψ q) = q → (q.1, r₀_inv q.1 q.2) = Ψ q :=
      fun q hq hqΦ ↦ by
        have hq1 : (Ψ q).1 = q.1 := by simpa [Φ] using congrArg Prod.fst hqΦ
        have hqR : R_ext q.1 (Ψ q).2 = q.2 := by simpa [Φ, hq1] using congrArg Prod.snd hqΦ
        have hΨ_nn : 0 ≤ (Ψ q).2 := by
          by_contra! hneg; have hq2 : 0 ≤ q.2 := hq.2; dsimp [R_ext] at hqR; rw [← hqR] at hq2
          linarith [mul_neg_of_neg_of_pos hneg (Real.exp_pos
            (∫ τ in (0 : ℝ)..q.1, (charTraj d (G_ext (Ψ q).2) (F_ext (Ψ q).2) τ).2))]
        exact Prod.ext hq1.symm (by rw [← hqR, hr₀_uniq hq.1 hΨ_nn])
    have h1 : ∀ᶠ q in 𝓝 (t₀, r_pt), Φ (Ψ q) = q :=
      hpt ▸ (hΦ_at.hasStrictFDerivAt hΦ_d one_ne_zero).eventually_right_inverse
    exact (hpt ▸ hΦ_at.to_localInverse hΦ_d one_ne_zero).contDiffWithinAt.congr_of_eventuallyEq
      (by filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with q hqΦ hqS
          exact hΨ_eq q hqS hqΦ) (hΨ_eq (t₀, r_pt) ⟨ht₀, hr_pt⟩ h1.self_of_nhds)
  have hFG_comp : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
      charTraj d (G_ext (r₀_inv p.1 p.2)) (F_ext (r₀_inv p.1 p.2)) p.1)
      (timeInterval t_star ×ˢ Ici 0) :=
    ((contDiffOn_charTraj hd).of_le (by simp)).comp (((hG_ext_c1.contDiffOn.comp
      (contDiffOn_snd.comp hinv_c1 (mapsTo_univ _ _)) (mapsTo_univ _ _)).prodMk
        (hF_ext_c1.contDiffOn.comp (contDiffOn_snd.comp hinv_c1 (mapsTo_univ _ _))
          (mapsTo_univ _ _))).prodMk contDiffOn_fst) fun p hp ↦
      ⟨by dsimp; rw [hG_ext_eq (hr₀_mem p.1 hp.1 p.2 hp.2).1]
          exact hG₀_lt _ (hr₀_mem p.1 hp.1 p.2 hp.2).1, mem_univ _⟩
  have hF_c1 : ContDiffOn ℝ 1 (Function.uncurry F) (timeInterval t_star ×ˢ Ici 0) :=
    (contDiff_snd.contDiffOn.comp hFG_comp (mapsTo_univ _ _)).congr fun p hp ↦ by
      dsimp [Function.uncurry, F]; rw [hG_ext_eq (hr₀_mem p.1 hp.1 p.2 hp.2).1,
        hF_ext_eq (hr₀_mem p.1 hp.1 p.2 hp.2).1]
  have hG_c1 : ContDiffOn ℝ 1 (Function.uncurry G) (timeInterval t_star ×ˢ Ici 0) :=
    (contDiff_fst.contDiffOn.comp hFG_comp (mapsTo_univ _ _)).congr fun p hp ↦ by
      dsimp [Function.uncurry, G]; rw [hG_ext_eq (hr₀_mem p.1 hp.1 p.2 hp.2).1,
        hF_ext_eq (hr₀_mem p.1 hp.1 p.2 hp.2).1]
  have hchar_FG : ∀ t ∈ timeInterval t_star, ∀ r₀ ≥ 0,
      F t (charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀ t) = (charTraj d (G₀ r₀) (F₀ r₀) t).2 ∧
      G t (charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀ t) = (charTraj d (G₀ r₀) (F₀ r₀) t).1 :=
    fun t ht r₀ hr₀ ↦ by dsimp [F, G]; rw [← hR_eq t r₀ hr₀, hr₀_uniq ht hr₀]; exact ⟨rfl, rfl⟩
  have hpde : ∀ (H : ℝ → ℝ → ℝ), ContDiffOn ℝ 1 (Function.uncurry H) (timeInterval t_star ×ˢ Ici 0)
      → ∀ (idx : ℝ × ℝ → ℝ), (∀ s ∈ timeInterval t_star, ∀ r₀ ≥ 0,
        H s (charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀ s) = idx (charTraj d (G₀ r₀) (F₀ r₀) s))
      → ∀ (rhs : ℝ → ℝ → ℝ), (∀ r₀ ≥ 0, ∀ s : ℝ, HasDerivAt
        (fun τ ↦ idx (charTraj d (G₀ r₀) (F₀ r₀) τ))
        (rhs (charTraj d (G₀ r₀) (F₀ r₀) s).1 (charTraj d (G₀ r₀) (F₀ r₀) s).2) s) →
      ∀ t ∈ timeInterval t_star, ∀ r ≥ 0, derivWithin (fun s ↦ H s r) (timeInterval t_star) t +
        F t r * r * derivWithin (H t) (Ici 0) r = rhs (G t r) (F t r) := by
    intro H hH idx hH_eq rhs hrhs t ht r hr
    let r₀ := r₀_inv t r; have hr₀ := (hr₀_mem t ht r hr).1
    have hρt : charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀ t = r := by
      rw [← hR_eq t r₀ hr₀]; exact (hr₀_mem t ht r hr).2
    have hLHS := hasDerivWithinAt_along_curve (uniqueDiffOn_timeInterval ht_star) Subset.rfl
      hH (fun _ _ ↦ by rw [charRadiusCurve_def]; positivity) ht
      ((hasDerivAt_charRadiusCurve hd (fun _ ↦ G₀) (fun _ ↦ F₀) (hG₀_lt r₀ hr₀)
        t).hasDerivWithinAt (s := timeInterval t_star))
    have hRHS := ((hrhs r₀ hr₀ t).hasDerivWithinAt.congr (fun s hs ↦ hH_eq s hs r₀ hr₀)
      (hH_eq t ht r₀ hr₀)).congr_deriv (by rw [← (hchar_FG t ht r₀ hr₀).1,
        ← (hchar_FG t ht r₀ hr₀).2, hρt])
    have hEq := (hLHS.derivWithin (uniqueDiffOn_timeInterval ht_star t ht)).symm.trans
      (hRHS.derivWithin (uniqueDiffOn_timeInterval ht_star t ht))
    rwa [hρt, ← (hchar_FG t ht r₀ hr₀).1, hρt] at hEq
  have hpol : IsPolarColdPlasmaSolOn d (timeInterval t_star) F G :=
    (isPolarColdPlasmaSolOn_def d (timeInterval t_star) F G).mpr ⟨hF_c1, hG_c1,
      hpde G hG_c1 Prod.fst (fun s hs r₀ hr₀ ↦ (hchar_FG s hs r₀ hr₀).2)
        (fun g f ↦ f - (d : ℝ) * f * g) (fun r₀ hr₀ s ↦ ((isCharSol_iff d _ _).mp
          (isCharSol_charTraj hd (F₀ := F₀ r₀) (hG₀_lt r₀ hr₀)) s).1),
      hpde F hF_c1 Prod.snd (fun s hs r₀ hr₀ ↦ (hchar_FG s hs r₀ hr₀).1)
        (fun g f ↦ -f ^ 2 - g) (fun r₀ hr₀ s ↦ ((isCharSol_iff d _ _).mp
          (isCharSol_charTraj hd (F₀ := F₀ r₀) (hG₀_lt r₀ hr₀)) s).2)⟩
  have h0 : ∀ r ≥ 0, F 0 r = F₀ r ∧ G 0 r = G₀ r := fun r hr ↦ by
    simpa [charTraj_zero] using hchar_FG 0 (zero_mem_timeInterval ht_star) r hr
  have hn_pos : ∀ t ∈ timeInterval t_star, ∀ r ≥ 0, 0 < radialDensityProfile d (G t) r := by
    intro t ht r hr; rcases hr.eq_or_lt with rfl | hr_pos
    · rw [radialDensityProfile_at_zero, show G t 0 = (charTraj d (G₀ 0) (F₀ 0) t).1 by
        simpa [charRadiusCurve_origin] using (hchar_FG t ht 0 le_rfl).2]
      exact one_sub_mul_pos (by omega) (charTraj_fst_lt hd (hG₀_lt 0 le_rfl) t)
    · let r₀ := r₀_inv t r; have hr₀_nn := (hr₀_mem t ht r hr).1
      have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hr₀_nn fun h0 ↦ by
        have h := (hr₀_mem t ht r hr).2; change R_ext t r₀ = r at h
        rw [← h0] at h; simp [R_ext] at h; linarith
      have hd_eq := polarSol_density_along_char hd (zero_mem_timeInterval ht_star)
        (timeInterval_subset_Ici t_star) (convex_timeInterval t_star)
        (uniqueDiffOn_timeInterval ht_star) hpol h0 hr₀_pos (hG₀_lt r₀ hr₀_nn) ht
      rw [← hR_eq t r₀ hr₀_nn, (hr₀_mem t ht r hr).2] at hd_eq; rw [hd_eq.1]
      exact mul_pos (div_pos (one_sub_mul_pos (by omega)
          (charTraj_fst_lt hd (F₀ := F₀ r₀) (hG₀_lt r₀ hr₀_nn) t))
        (one_sub_mul_pos (by omega) (hG₀_lt r₀ hr₀_nn))) (div_pos (hn₀_pos r₀ hr₀_nn) hd_eq.2)
  exact ⟨F, G, hpol, (isColdPlasmaSolOn_radialField_iff (by omega)
    (uniqueDiffOn_timeInterval ht_star) hF_c1 hG_c1).mpr hpol, h0, hn_pos, hchar_FG,
    fun t ht r hr ↦ let ⟨r₀, hr₀, h⟩ := hR_surj t ht r hr; ⟨r₀, hr₀, (hR_eq t r₀ hr₀).symm.trans h⟩⟩

private lemma linear_matr_ode_gronwall {d : ℕ} {g f : ℝ → ℝ} {a b B : ℝ} (_hab : a ≤ b)
    (hB : 0 ≤ B) {y : ℝ → ℝ × ℝ × ℝ} (hy_cont : ContinuousOn y (Icc a b))
    (hgb : ∀ s ∈ Icc a b, |g s| ≤ B) (hfb : ∀ s ∈ Icc a b, |f s| ≤ B)
    (hy_d : ∀ s ∈ Ico a b, HasDerivWithinAt y
      ((y s).2.1, -2 * f s * (y s).2.1 - (y s).2.2,
        (1 - (d : ℝ) * g s) * (y s).2.1 - (d : ℝ) * f s * (y s).2.2) (Ici s) s) :
    ∀ t ∈ Icc a b, ‖y t‖ ≤ ‖y a‖ * Real.exp ((2 + (3 + 2 * (d : ℝ)) * B) * (t - a)) := by
  let K := 2 + (3 + 2 * (d : ℝ)) * B
  have hbd : ∀ s ∈ Ico a b, ‖((y s).2.1, -2 * f s * (y s).2.1 - (y s).2.2,
      (1 - (d : ℝ) * g s) * (y s).2.1 - (d : ℝ) * f s * (y s).2.2)‖ ≤ K * ‖y s‖ + 0 := by
    intro s hs; have hsI : s ∈ Icc a b := ⟨hs.1, hs.2.le⟩
    have hn2 : |(y s).2.1| ≤ ‖y s‖ :=
      Real.norm_eq_abs _ ▸ (norm_fst_le (y s).2).trans (norm_snd_le _)
    have hn3 : |(y s).2.2| ≤ ‖y s‖ :=
      Real.norm_eq_abs _ ▸ (norm_snd_le (y s).2).trans (norm_snd_le _)
    have hK1 : 1 ≤ K := by dsimp [K]; linarith [show 0 ≤ (3 + 2 * (d : ℝ)) * B by positivity]
    have hdB : 0 ≤ (d : ℝ) * B * ‖y s‖ := by positivity
    have ha : |-2 * f s * (y s).2.1 - (y s).2.2| ≤ K * ‖y s‖ := by
      have ha1 : |-2 * f s * (y s).2.1| ≤ 2 * B * ‖y s‖ := by
        rw [abs_mul, abs_mul, abs_neg, abs_two]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hfb s hsI) zero_le_two) hn2 (abs_nonneg _)
          (by positivity)
      exact ((abs_sub _ _).trans (add_le_add ha1 hn3)).trans
        (by dsimp [K]; nlinarith [norm_nonneg (y s), mul_nonneg hB (norm_nonneg (y s))])
    have hb : |(1 - (d : ℝ) * g s) * (y s).2.1 - (d : ℝ) * f s * (y s).2.2| ≤ K * ‖y s‖ := by
      have h1 : |1 - (d : ℝ) * g s| ≤ 1 + (d : ℝ) * B :=
        (abs_sub 1 _).trans (by rw [abs_one, abs_mul, Nat.abs_cast]; gcongr; exact hgb s hsI)
      have h2 : |(d : ℝ) * f s| ≤ (d : ℝ) * B := by
        rw [abs_mul, Nat.abs_cast]; gcongr; exact hfb s hsI
      exact calc |(1 - (d : ℝ) * g s) * (y s).2.1 - (d : ℝ) * f s * (y s).2.2|
          ≤ |(1 - (d : ℝ) * g s) * (y s).2.1| + |(d : ℝ) * f s * (y s).2.2| := abs_sub _ _
        _ = |1 - (d : ℝ) * g s| * |(y s).2.1| + |(d : ℝ) * f s| * |(y s).2.2| := by
          rw [abs_mul, abs_mul]
        _ ≤ (1 + (d : ℝ) * B) * ‖y s‖ + (d : ℝ) * B * ‖y s‖ :=
          add_le_add (mul_le_mul h1 hn2 (abs_nonneg _) (by positivity))
            (mul_le_mul h2 hn3 (abs_nonneg _) (by positivity))
        _ ≤ K * ‖y s‖ := by
          dsimp [K]; nlinarith [norm_nonneg (y s), mul_nonneg hB (norm_nonneg (y s))]
    rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      add_zero, max_le_iff, max_le_iff]
    exact ⟨hn2.trans (le_mul_of_one_le_left (norm_nonneg _) hK1), ha, hb⟩
  intro t ht
  simpa only [gronwallBound_ε0] using
    norm_le_gronwallBound_of_norm_deriv_right_le hy_cont hy_d le_rfl hbd t ht

private def clampIcc (a b y : ℝ) : ℝ := max a (min y b)
private lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (y : ℝ) : clampIcc a b y ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
private lemma clampIcc_of_mem {a b y : ℝ} (hy : y ∈ Icc a b) : clampIcc a b y = y := by
  dsimp [clampIcc]; rw [min_eq_left hy.2, max_eq_right hy.1]
private lemma cont_clamp (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_id.min continuous_const)

/-- If `2 ≤ d`, `IsInitialData d F₀ G₀` is bounded, and along each characteristic `r₀ > 0`
the ODE system for `(u, v)` has a solution on `[0, t_*)`, then there exists a `C¹` polar and
spatial solution on `[0, t_*)` with positive density and compactly bounded divergences. -/
theorem polarSol_exists_of_uv_solOn {d : ℕ} (hd : 2 ≤ d) {t_star : WithTop ℝ}
    (ht_star : 0 < t_star) {F₀ G₀ : ℝ → ℝ} (hinit : IsInitialData d F₀ G₀)
    (hbdd : ∃ δ M : ℝ, 0 < δ ∧ ∀ r ≥ 0, G₀ r ≤ 1 / (d : ℝ) - δ ∧ |F₀ r| ≤ M)
    (huv : ∀ r₀ > 0, ∃ u v : ℝ → ℝ,
      u 0 = r₀ * derivWithin F₀ (Ici 0) r₀ ∧ v 0 = r₀ * derivWithin G₀ (Ici 0) r₀ ∧
      ∀ t ∈ timeInterval t_star,
        HasDerivWithinAt u (-u t ^ 2 - 2 * (charTraj d (G₀ r₀) (F₀ r₀) t).2 * u t - v t)
          (timeInterval t_star) t ∧
        HasDerivWithinAt v (-u t * v t +
          (1 - (d : ℝ) * (charTraj d (G₀ r₀) (F₀ r₀) t).1) * u t -
          (d : ℝ) * (charTraj d (G₀ r₀) (F₀ r₀) t).2 * v t) (timeInterval t_star) t) :
    ∃ F G : ℝ → ℝ → ℝ, IsPolarColdPlasmaSolOn d (timeInterval t_star) F G ∧
      IsColdPlasmaSolOn d (timeInterval t_star)
        (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t)) ∧
      (∀ r ≥ 0, F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
      (∀ t ∈ timeInterval t_star, ∀ r ≥ 0, 0 < radialDensityProfile d (G t) r) ∧
      (∀ t' ∈ timeInterval t_star, ∀ R : ℝ, ∃ C : ℝ, ∀ t ∈ Icc 0 t', ∀ r ∈ Icc 0 R,
        |radialDivProfile d (F t) r| ≤ C ∧ |radialDivProfile d (G t) r| ≤ C) := by
  obtain ⟨hF₀_c2, hG₀_c2, _⟩ := (isInitialData_def d F₀ G₀).mp hinit
  have hG₀_lt := lt_inv_dim_init hd hinit
  have hq : ∀ r₀ > 0, ∀ t ∈ timeInterval t_star, 0 < charVarQ d G₀ F₀ r₀ t := by
    intro r₀ hr₀ t ht; rw [mem_timeInterval_iff] at ht
    rcases ht.1.eq_or_lt with rfl | ht_pos; · simp [charVarQ_zero]
    obtain ⟨u, v, hu0, hv0, huv_d⟩ := huv r₀ hr₀
    have hIcc : Icc 0 t ⊆ timeInterval t_star := fun s hs ↦
      (mem_timeInterval_iff _ _).mpr ⟨hs.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2) ht.2⟩
    let u_ext : ℝ → ℝ := fun s ↦ u (clampIcc 0 t s)
    have hu_c : ContinuousOn u (timeInterval t_star) := fun s hs ↦ (huv_d s hs).1.continuousWithinAt
    have hu_cont : Continuous u_ext := hu_c.comp_continuous (cont_clamp 0 t)
      fun s ↦ hIcc (clampIcc_mem ht_pos.le s)
    let Q : ℝ → ℝ := fun s ↦ Real.exp (∫ τ in (0 : ℝ)..s, u_ext τ)
    have hQ_d : ∀ s ∈ Icc 0 t, HasDerivAt Q (u s * Q s) s := fun s hs ↦ by
      have hQd := (hu_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.exp
      dsimp [u_ext] at hQd; rw [clampIcc_of_mem hs] at hQd
      exact hQd.congr_deriv (by dsimp [Q]; ring)
    let P₁ : ℝ → ℝ := fun s ↦ Q s * u s; let P₂ : ℝ → ℝ := fun s ↦ Q s * v s
    let q := charVarQ d G₀ F₀ r₀; let p₁ := charVarP1 d G₀ F₀ r₀; let p₂ := charVarP2 d G₀ F₀ r₀
    have hmatr := hasDerivAt_charVar_matr hd (hG₀_c2.of_le one_le_two)
      (hF₀_c2.of_le one_le_two) hr₀ (hG₀_lt r₀ hr₀.le)
    let y : ℝ → ℝ × ℝ × ℝ := fun s ↦ (Q s - q s, P₁ s - p₁ s, P₂ s - p₂ s)
    let c := charTraj d (G₀ r₀) (F₀ r₀)
    have hsol_c := isCharSol_charTraj hd (F₀ := F₀ r₀) (hG₀_lt r₀ hr₀.le)
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hsol_c.continuous_G.abs.max hsol_c.continuous_F.abs).continuousOn :
        ContinuousOn _ (Icc 0 t))
    have hB_le : ∀ s ∈ Icc 0 t, max |(c s).1| |(c s).2| ≤ B := fun s hs ↦
      (Real.norm_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))) ▸ hB s hs
    have hB0 : 0 ≤ B :=
      (le_trans (abs_nonneg _) (le_max_left _ _)).trans (hB_le 0 ⟨le_rfl, ht_pos.le⟩)
    have hQ_c : Continuous Q :=
      cont_of_deriv fun s ↦ (hu_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.exp
    have hy_cont : ContinuousOn y (Icc 0 t) :=
      ((hQ_c.continuousOn.sub (cont_of_deriv fun s ↦ (hmatr s).2.2.2.1).continuousOn).prodMk
        (((hQ_c.continuousOn.mul (hu_c.mono hIcc)).sub
          (cont_of_deriv fun s ↦ (hmatr s).2.2.2.2.1).continuousOn).prodMk
          ((hQ_c.continuousOn.mul fun s hs ↦ (huv_d s (hIcc hs)).2.continuousWithinAt.mono hIcc).sub
            (cont_of_deriv fun s ↦ (hmatr s).2.2.2.2.2).continuousOn)))
    have hy_d : ∀ s ∈ Ico 0 t, HasDerivWithinAt y ((y s).2.1, -2 * (c s).2 * (y s).2.1 - (y s).2.2,
        (1 - (d : ℝ) * (c s).1) * (y s).2.1 - (d : ℝ) * (c s).2 * (y s).2.2) (Ici s) s := by
      intro s hs; have hsI : s ∈ Icc 0 t := ⟨hs.1, hs.2.le⟩
      have hnhds : timeInterval t_star ∈ 𝓝[Ici s] s := mem_of_superset
        (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds hs.2))
        fun τ hτ ↦ hIcc ⟨hs.1.trans hτ.1, hτ.2.le⟩
      have hQd := (hQ_d s hsI).hasDerivWithinAt (s := Ici s)
      have hP1 := hQd.mul ((huv_d s (hIcc hsI)).1.mono_of_mem_nhdsWithin hnhds)
      have hP2 := hQd.mul ((huv_d s (hIcc hsI)).2.mono_of_mem_nhdsWithin hnhds)
      exact ((hQd.sub (hmatr s).2.2.2.1.hasDerivWithinAt).prodMk
        ((hP1.sub (hmatr s).2.2.2.2.1.hasDerivWithinAt).prodMk
          (hP2.sub (hmatr s).2.2.2.2.2.hasDerivWithinAt))).congr_deriv
        (by dsimp [y, P₁, P₂]; refine Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
    have h0 := linear_matr_ode_gronwall (d := d) ht_pos.le hB0 hy_cont
      (fun s hs ↦ (le_max_left _ _).trans (hB_le s hs))
      (fun s hs ↦ (le_max_right _ _).trans (hB_le s hs)) hy_d t ⟨ht_pos.le, le_rfl⟩
    have hy0 : y 0 = 0 := by
      dsimp [y, Q, P₁, P₂, q, p₁, p₂]; simp [hu0, hv0, (hmatr 0).1, (hmatr 0).2.1, (hmatr 0).2.2.1]
    rw [hy0, norm_zero, zero_mul] at h0
    have hq_eq := sub_eq_zero.mp (congrArg Prod.fst (norm_le_zero_iff.mp h0))
    dsimp [q] at hq_eq; rw [← hq_eq]; exact Real.exp_pos _
  obtain ⟨F, G, hpol, hcp, h0, hn_pos, _, _⟩ :=
    reconstruct_polarSol_of_q_pos hd ht_star hinit hbdd hq
  refine ⟨F, G, hpol, hcp, h0, hn_pos, fun t' ht' R ↦ polarSol_div_bddOn_compact
    (uniqueDiffOn_timeInterval ht_star) hpol fun s hs ↦ (mem_timeInterval_iff _ _).mpr
      ⟨hs.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2) ((mem_timeInterval_iff _ _).mp ht').2⟩⟩

/-- **Sharp continuation half**: if `(F, G)` solves `IsPolarColdPlasmaSolOn` on `[0, t_star)` with
bounded initial data and bounded `D, λ` on `[0, t_star) × [0, ∞)`, it extends past `t_star`. -/
theorem polarSol_extend_of_div_bdd {d : ℕ} (hd : 2 ≤ d) {t_star : ℝ} (ht_star : 0 < t_star)
    {F G : ℝ → ℝ → ℝ} (hpol : IsPolarColdPlasmaSolOn d (Ico 0 t_star) F G)
    (hinit : IsInitialData d (F 0) (G 0))
    (hbdd_init : ∃ δ M : ℝ, 0 < δ ∧ ∀ r ≥ 0, -M ≤ G 0 r ∧ G 0 r ≤ 1 / (d : ℝ) - δ ∧ |F 0 r| ≤ M)
    (hdiv_bdd : ∃ C : ℝ, ∀ t ∈ Ico 0 t_star, ∀ r ≥ 0,
      |radialDivProfile d (F t) r| ≤ C ∧ |radialDivProfile d (G t) r| ≤ C) :
    ∃ ε > (0 : ℝ), ∃ F_ext G_ext : ℝ → ℝ → ℝ,
      IsPolarColdPlasmaSolOn d (Ico 0 (t_star + ε)) F_ext G_ext ∧
      (∀ t ∈ Ico 0 t_star, ∀ r ≥ 0, F_ext t r = F t r ∧ G_ext t r = G t r) ∧
      (∀ t ∈ Ico 0 (t_star + ε), ∀ r ≥ 0, 0 < radialDensityProfile d (G_ext t) r) := by
  obtain ⟨δ, M, hδ, hBM⟩ := hbdd_init; obtain ⟨C_div, hCD⟩ := hdiv_bdd
  obtain ⟨hF₀_c2, hG₀_c2, _⟩ := (isInitialData_def d (F 0) (G 0)).mp hinit
  obtain ⟨B_tr, hB_tr⟩ := ((isCompact_Icc.prod isCompact_Icc).prod
    isCompact_Icc).exists_bound_of_continuousOn ((contDiffOn_charTraj hd).continuousOn.mono
      (show (Icc (-M) (1 / (d : ℝ) - δ) ×ˢ Icc (-M) M) ×ˢ Icc 0 (t_star + 1) ⊆
          {p : ℝ × ℝ | p.1 < 1 / (d : ℝ)} ×ˢ univ from
        fun q hq ↦ ⟨hq.1.1.2.trans_lt (by linarith), mem_univ _⟩))
  have hB_tr_bd : ∀ r₀ ≥ 0, ∀ s ∈ Icc 0 (t_star + 1), ‖charTraj d (G 0 r₀) (F 0 r₀) s‖ ≤ B_tr :=
    fun r₀ hr₀ s hs ↦ hB_tr ((G 0 r₀, F 0 r₀), s) ⟨⟨⟨(hBM r₀ hr₀).1, (hBM r₀ hr₀).2.1⟩,
      abs_le.mp (hBM r₀ hr₀).2.2⟩, hs⟩
  have hB_tr_nn : 0 ≤ B_tr := (norm_nonneg _).trans (hB_tr_bd 0 le_rfl 0 ⟨le_rfl, by linarith⟩)
  have hrad_le : ∀ {H : ℝ → ℝ} {r : ℝ}, |radialDivProfile d H r| ≤ C_div →
      |r * derivWithin H (Ici 0) r| ≤ C_div + (d : ℝ) * |H r| := fun {H r} hD ↦ by
    rw [radialDivProfile_def] at hD
    calc |r * derivWithin H (Ici 0) r|
        = |((d : ℝ) * H r + r * derivWithin H (Ici 0) r) - (d : ℝ) * H r| := by congr 1; ring
      _ ≤ |((d : ℝ) * H r + r * derivWithin H (Ici 0) r)| + |(d : ℝ) * H r| := abs_sub _ _
      _ ≤ C_div + (d : ℝ) * |H r| := by rw [abs_mul, Nat.abs_cast]; linarith
  let K_u := C_div + (d : ℝ) * B_tr; let c₀ := Real.exp (-K_u * t_star)
  have hc₀_pos : 0 < c₀ := Real.exp_pos _
  have hq_ge_c₀ : ∀ r₀ > 0, ∀ t ∈ Ico 0 t_star, c₀ ≤ charVarQ d (G 0) (F 0) r₀ t :=
    fun r₀ hr₀ t ht ↦ by
    have hjac := (polarSol_radon_jacobian_eq hd (I := Ico 0 t_star) (left_mem_Ico.mpr ht_star)
      Ico_subset_Ici_self (convex_Ico 0 t_star) (uniqueDiffOn_Ico 0 t_star) hpol hr₀
      (lt_of_le_of_lt (hBM r₀ hr₀.le).2.1 (by linarith))).2 t ht
    rw [hjac.2.2.2.1]
    have h_le : ∀ τ ∈ Ico 0 t_star, |charRadiusCurve d G F r₀ τ *
        derivWithin (F τ) (Ici 0) (charRadiusCurve d G F r₀ τ)| ≤ K_u := fun τ hτ ↦ by
      have hFτ := (polarSol_eq_charTraj_along_char hd (I := Ico 0 t_star)
        (left_mem_Ico.mpr ht_star) Ico_subset_Ici_self (convex_Ico 0 t_star)
        (uniqueDiffOn_Ico 0 t_star) hpol hr₀.le
        (lt_of_le_of_lt (hBM r₀ hr₀.le).2.1 (by linarith)) hτ).2
      have hF_bd : |F τ (charRadiusCurve d G F r₀ τ)| ≤ B_tr := by
        rw [hFτ]; exact (Real.norm_eq_abs _ ▸ norm_snd_le _).trans
          (hB_tr_bd r₀ hr₀.le τ ⟨hτ.1, hτ.2.le.trans (by linarith)⟩)
      exact (hrad_le (hCD τ hτ _ (charRadiusCurve_pos d G F hr₀ τ).le).1).trans
        (by dsimp [K_u]; gcongr)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) fun τ hτ ↦
      (Real.norm_eq_abs _).trans_le
        (h_le τ (by rw [uIoc_of_le ht.1] at hτ; exact ⟨hτ.1.le, hτ.2.trans_lt ht.2⟩))
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hnorm
    have hK_nn : 0 ≤ K_u := by
      have := (abs_nonneg _).trans (hCD 0 (left_mem_Ico.mpr ht_star) 0 le_rfl).1
      dsimp [K_u]; positivity
    exact Real.exp_le_exp.mpr (by have := (abs_le.mp hnorm).1; nlinarith [ht.2])
  let B₀ : ℝ := max 1 (max (C_div + (d : ℝ) * M) (C_div + (d : ℝ) * max M (1 / (d : ℝ))))
  let K_gr := 2 + (3 + 2 * (d : ℝ)) * B_tr; let K₁ := B₀ * Real.exp (K_gr * (t_star + 1))
  have hK₁_pos : 0 < K₁ := by positivity
  let ε := min 1 (c₀ / (2 * K₁)); have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hq_ext : ∀ r₀ > 0, ∀ t ∈ timeInterval ((t_star + ε : ℝ) : WithTop ℝ),
      0 < charVarQ d (G 0) (F 0) r₀ t := fun r₀ hr₀ t ht ↦ by
    rw [timeInterval_coe] at ht; rcases lt_or_ge t t_star with ht_lt | ht_ge
    · exact hc₀_pos.trans_le (hq_ge_c₀ r₀ hr₀ t ⟨ht.1, ht_lt⟩)
    · have hmatr := hasDerivAt_charVar_matr hd (hG₀_c2.of_le one_le_two)
        (hF₀_c2.of_le one_le_two) hr₀ (lt_of_le_of_lt (hBM r₀ hr₀.le).2.1 (by linarith))
      let y : ℝ → ℝ × ℝ × ℝ := fun s ↦
        (charVarQ d (G 0) (F 0) r₀ s, charVarP1 d (G 0) (F 0) r₀ s, charVarP2 d (G 0) (F 0) r₀ s)
      have hgr := linear_matr_ode_gronwall (d := d) (by linarith : (0 : ℝ) ≤ t_star + 1) hB_tr_nn
        (cont_of_deriv fun s ↦ (hmatr s).2.2.2.1.prodMk
          ((hmatr s).2.2.2.2.1.prodMk (hmatr s).2.2.2.2.2)).continuousOn
        (fun s hs ↦ (Real.norm_eq_abs _ ▸ norm_fst_le _).trans (hB_tr_bd r₀ hr₀.le s hs))
        (fun s hs ↦ (Real.norm_eq_abs _ ▸ norm_snd_le _).trans (hB_tr_bd r₀ hr₀.le s hs))
        (fun s _ ↦ ((hmatr s).2.2.2.1.prodMk
          ((hmatr s).2.2.2.2.1.prodMk (hmatr s).2.2.2.2.2)).hasDerivWithinAt)
      have hy0_bd : ‖y 0‖ ≤ B₀ := by
        have h0 := hCD 0 (left_mem_Ico.mpr ht_star) r₀ hr₀.le
        have hG_abs : |G 0 r₀| ≤ max M (1 / (d : ℝ)) := abs_le.mpr
          ⟨by linarith [(hBM r₀ hr₀.le).1, le_max_left M (1 / (d : ℝ))],
            by linarith [(hBM r₀ hr₀.le).2.1, le_max_right M (1 / (d : ℝ))]⟩
        simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
        refine ⟨by simp [y, (hmatr 0).1, B₀],
          ((hmatr 0).2.1 ▸ hrad_le h0.1).trans (le_trans (by gcongr; exact (hBM r₀ hr₀.le).2.2)
            ((le_max_left _ _).trans (le_max_right _ _))),
          ((hmatr 0).2.2.1 ▸ hrad_le h0.2).trans (le_trans (by gcongr)
            ((le_max_right _ _).trans (le_max_right _ _)))⟩
      have hp1_bd : ∀ s ∈ Icc t_star t, |charVarP1 d (G 0) (F 0) r₀ s| ≤ K₁ := fun s hs ↦ by
        have hs' : s ∈ Icc 0 (t_star + 1) :=
          ⟨ht_star.le.trans hs.1, hs.2.trans (by linarith [ht.2, min_le_left 1 (c₀ / (2 * K₁))])⟩
        have h2 : |(y s).2.1| ≤ ‖y s‖ :=
          Real.norm_eq_abs _ ▸ (norm_fst_le (y s).2).trans (norm_snd_le _)
        have hK_nn : 0 ≤ K_gr := by dsimp [K_gr]; positivity
        exact (h2.trans (hgr s hs')).trans (mul_le_mul hy0_bd
          (Real.exp_le_exp.mpr (by nlinarith [hs'.2])) (Real.exp_pos _).le (by positivity))
      have hqt_star : c₀ ≤ charVarQ d (G 0) (F 0) r₀ t_star :=
        isClosed_Ici.mem_of_tendsto ((hmatr t_star).2.2.2.1.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[<] t_star ≤ 𝓝 t_star)) (Eventually.mono (Ioo_mem_nhdsLT ht_star)
            fun s hs ↦ hq_ge_c₀ r₀ hr₀ s ⟨hs.1.le, hs.2⟩)
      have hdiff : |charVarQ d (G 0) (F 0) r₀ t - charVarQ d (G 0) (F 0) r₀ t_star| ≤
          K₁ * (t - t_star) := by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht_ge)] using
          (convex_Icc t_star t).norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun s _ ↦ (hmatr s).2.2.2.1.hasDerivWithinAt)
            (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hp1_bd s hs) ⟨le_rfl, ht_ge⟩ ⟨ht_ge, le_rfl⟩
      have h1 : t - t_star < c₀ / (2 * K₁) := by linarith [ht.2, min_le_right 1 (c₀ / (2 * K₁))]
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * K₁)] at h1; linarith [(abs_le.mp hdiff).1]
  have hε_wt : (0 : WithTop ℝ) < (t_star + ε : ℝ) := WithTop.coe_lt_coe.mpr (by linarith)
  obtain ⟨F_ext, G_ext, hpol_ext, _, _, hn_ext, hchar_ext, hsurj_ext⟩ :=
    reconstruct_polarSol_of_q_pos hd hε_wt hinit
      ⟨δ, M, hδ, fun r hr ↦ ⟨(hBM r hr).2.1, (hBM r hr).2.2⟩⟩ hq_ext
  rw [timeInterval_coe] at hpol_ext hn_ext hchar_ext hsurj_ext
  refine ⟨ε, hε_pos, F_ext, G_ext, hpol_ext, fun t ht r hr ↦ ?_, hn_ext⟩
  obtain ⟨r₀, hr₀, hr₀_eq⟩ := hsurj_ext t ⟨ht.1, ht.2.trans (by linarith)⟩ r hr
  have h1 := hchar_ext t ⟨ht.1, ht.2.trans (by linarith)⟩ r₀ hr₀
  have h2 := polarSol_eq_charTraj_along_char hd (left_mem_Ico.mpr ht_star) Ico_subset_Ici_self
    (convex_Ico 0 t_star) (uniqueDiffOn_Ico 0 t_star) hpol hr₀
    (lt_of_le_of_lt (hBM r₀ hr₀.le).2.1 (by linarith)) ht
  rw [hr₀_eq] at h1; rw [charRadiusCurve_def] at hr₀_eq
  rw [show charRadiusCurve d G F r₀ t = r from (charRadiusCurve_def d G F r₀ t).trans hr₀_eq] at h2
  exact ⟨h1.1.trans h2.2.symm, h1.2.trans h2.1.symm⟩

/-- **Disproof of unguarded noncompact global divergence boundedness**: for `d = 2`, there exist
`t_star > 0`, bounded data, and a `C¹` polar solution on `[0, t_star)` with globally bounded
positive density `0 < n(t, r) ≤ M`, yet `D` is unbounded on `[0, t_star) × [0, ∞)`. -/
theorem not_lemmaP4_unbounded_noncompact :
    ∃ (d : ℕ) (_ : 2 ≤ d) (t_star : ℝ) (_ : 0 < t_star) (F₀ G₀ : ℝ → ℝ) (F G : ℝ → ℝ → ℝ)
      (M : ℝ), IsInitialData d F₀ G₀ ∧ IsPolarColdPlasmaSolOn d (Ico 0 t_star) F G ∧
      (∀ r ≥ 0, F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
      (∀ t ∈ Ico 0 t_star, ∀ r ≥ 0,
        0 < radialDensityProfile d (G t) r ∧ radialDensityProfile d (G t) r ≤ M) ∧
      ¬ ∃ C : ℝ, ∀ t ∈ Ico 0 t_star, ∀ r ≥ 0, |radialDivProfile d (F t) r| ≤ C := by
  let φ := Real.smoothTransition
  let term : ℕ → ℝ → ℝ := fun n r ↦ (2⁻¹ : ℝ) ^ (n + 1) * φ (r - (4 : ℝ) ^ (n + 1))
  let F₀ : ℝ → ℝ := fun r ↦ ∑' n : ℕ, term n r; let G₀ : ℝ → ℝ := fun _ ↦ (-1 : ℝ)
  have hs_geom : Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
  have hsum1 : ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) = 1 := by
    rw [show (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1)) = fun n ↦ (2⁻¹ : ℝ) ^ n * (2⁻¹ : ℝ) from
      funext fun n ↦ pow_succ _ n, tsum_mul_right,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hterm_bd : ∀ n r, 0 ≤ term n r ∧ term n r ≤ (2⁻¹ : ℝ) ^ (n + 1) := fun n r ↦
    ⟨mul_nonneg (by positivity) (Real.smoothTransition.nonneg _),
      mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)⟩
  have hsumm : ∀ r, Summable (fun n ↦ term n r) := fun r ↦
    Summable.of_nonneg_of_le (fun n ↦ (hterm_bd n r).1) (fun n ↦ (hterm_bd n r).2) hs_geom
  have hF₀_bd : ∀ r, 0 ≤ F₀ r ∧ F₀ r ≤ 1 := fun r ↦
    ⟨tsum_nonneg fun n ↦ (hterm_bd n r).1,
      ((hsumm r).tsum_le_tsum (fun n ↦ (hterm_bd n r).2) hs_geom).trans_eq hsum1⟩
  have hF₀_mono : Monotone F₀ := fun x y _ ↦ (hsumm x).tsum_le_tsum (fun n ↦
    mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by linarith)) (by positivity))
    (hsumm y)
  have hF₀_fin : ∀ N r₀, |r₀| + 2 ≤ (4 : ℝ) ^ (N + 1) →
      ∀ r ∈ Metric.ball r₀ (1 / 2), F₀ r = ∑ k ∈ Finset.range N, term k r := fun N r₀ hN r hr ↦ by
    refine tsum_eq_sum fun k hk ↦ ?_; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
    have hpow : (4 : ℝ) ^ (N + 1) ≤ (4 : ℝ) ^ (k + 1) :=
      pow_le_pow_right₀ (by norm_num) (by have := Finset.mem_range.not.mp hk; omega)
    dsimp [term, φ]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith [le_abs_self r₀]), mul_zero]
  have hF₀_c2 : ContDiffOn ℝ 2 F₀ (Ici 0) := (contDiff_iff_contDiffAt.mpr fun r₀ ↦ by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (|r₀| + 2) (by norm_num : (1 : ℝ) < 4)
    have hN1 : (4 : ℝ) ^ N ≤ (4 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ N)
    exact (ContDiffAt.sum fun n _ ↦ (contDiffAt_const.mul ((Real.smoothTransition.contDiffAt).comp
      r₀ (contDiffAt_id.sub contDiffAt_const)))).congr_of_eventuallyEq
      (Eventually.mono (Metric.ball_mem_nhds r₀ (by norm_num : (0 : ℝ) < 1 / 2))
        (hF₀_fin N r₀ (hN.le.trans hN1)))).contDiffOn
  have hinit : IsInitialData 2 F₀ G₀ := (isInitialData_def 2 F₀ G₀).mpr
    ⟨hF₀_c2, contDiff_const.contDiffOn, fun r hr ↦ by
      rw [radialDensityProfile_def, radialDivProfile_def]
      norm_num [G₀, (hasDerivWithinAt_const r (Ici 0) (-1 : ℝ)).derivWithin
        (uniqueDiffOn_Ici 0 r hr)]⟩
  let g : ℝ × ℝ → ℝ := fun p ↦ (charFlowDeriv 2 (-1) p.1 0 1 p.2).2
  have hg_cont : Continuous g := by
    have heq : g = fun p ↦ (fderivWithin ℝ (fun q : (ℝ × ℝ) × ℝ ↦ charTraj 2 q.1.1 q.1.2 q.2)
        ({p : ℝ × ℝ | p.1 < 1 / ((2 : ℕ) : ℝ)} ×ˢ univ) (((-1 : ℝ), p.1), p.2)
          (((0 : ℝ), (1 : ℝ)), (0 : ℝ))).2 :=
      funext fun p ↦ congrArg Prod.snd
        (charFlowDeriv_eq_fderivWithin (by decide : 2 ≤ 2) (by norm_num) 0 1 p.2)
    rw [heq]; exact continuous_snd.comp ((ContinuousLinearMap.apply ℝ (ℝ × ℝ)
      (((0 : ℝ), (1 : ℝ)), (0 : ℝ))).continuous.comp (((contDiffOn_charTraj (by decide : 2 ≤ 2)
        ).continuousOn_fderivWithin (isOpen_charDom 2).uniqueDiffOn (by simp)).comp_continuous
        ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
        fun _ ↦ ⟨by norm_num, mem_univ _⟩))
  obtain ⟨u, v, _, hv_open, hu_sub, hv_sub, huv_pos⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) isCompact_singleton
    ((isOpen_Ioi (a := (0 : ℝ))).preimage hg_cont) fun p hp ↦ by
      have : p.2 = 0 := hp.2; simp [this, g, charFlowDeriv_zero]
  obtain ⟨t_star, ht_star, ht_sub⟩ := Metric.isOpen_iff.mp hv_open 0 (hv_sub rfl)
  have hq_ge1 : ∀ r₀ > 0, ∀ t ∈ Ico 0 t_star, 1 ≤ charVarQ 2 G₀ F₀ r₀ t := fun r₀ hr₀ t ht ↦ by
    rw [charVarQ_def]
    refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.1 fun τ hτ ↦ ?_)
    have hG0' : derivWithin G₀ (Ici 0) r₀ = 0 :=
      (hasDerivWithinAt_const r₀ (Ici 0) (-1 : ℝ)).derivWithin (uniqueDiffOn_Ici 0 r₀ hr₀.le)
    have hpair := charVarPair_eq_charFlowDeriv (by decide : 2 ≤ 2)
      (contDiff_const (c := (-1 : ℝ))).contDiffOn (hF₀_c2.of_le one_le_two) hr₀ (by norm_num) τ
    have hlin := (fderiv ℝ (fun p : ℝ × ℝ ↦ charTraj 2 p.1 p.2 τ) (-1, F₀ r₀)).map_smul
      (r₀ * derivWithin F₀ (Ici 0) r₀) ((0 : ℝ), (1 : ℝ))
    have hp1_eq : charVarP1 2 G₀ F₀ r₀ τ =
        (r₀ * derivWithin F₀ (Ici 0) r₀) * (charFlowDeriv 2 (-1) (F₀ r₀) 0 1 τ).2 := by
      have h1 := congrArg Prod.snd hpair
      rw [charFlowDeriv_def, hG0', mul_zero,
        show ((0 : ℝ), r₀ * derivWithin F₀ (Ici 0) r₀) =
          (r₀ * derivWithin F₀ (Ici 0) r₀) • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, hlin] at h1
      simpa [charFlowDeriv_def, G₀, smul_eq_mul] using h1
    have hg_pos : 0 < (charFlowDeriv 2 (-1) (F₀ r₀) 0 1 τ).2 := huv_pos (mk_mem_prod
      (hu_sub (mem_Icc.mpr (hF₀_bd r₀))) (ht_sub (Metric.mem_ball.mpr (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]; exact hτ.2.trans_lt ht.2))))
    rw [hp1_eq]
    exact mul_nonneg (mul_nonneg hr₀.le (hF₀_mono.monotoneOn _).derivWithin_nonneg) hg_pos.le
  obtain ⟨F, G, hpol, _, h0, hn_pos, hchar, hsurj⟩ := reconstruct_polarSol_of_q_pos
    (by decide : 2 ≤ 2) (WithTop.coe_lt_coe.mpr ht_star) hinit ⟨1, 1, zero_lt_one, fun r _ ↦
      ⟨by norm_num [G₀], abs_le.mpr ⟨by linarith [(hF₀_bd r).1], (hF₀_bd r).2⟩⟩⟩
    fun r₀ hr₀ t ht ↦ by
      rw [timeInterval_coe] at ht; exact zero_lt_one.trans_le (hq_ge1 r₀ hr₀ t ht)
  rw [timeInterval_coe] at hpol hn_pos hchar hsurj
  obtain ⟨B_tr, hB_tr⟩ := (isCompact_singleton.prod isCompact_Icc |>.prod isCompact_Icc :
    IsCompact (({(-1 : ℝ)} ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc 0 t_star)).exists_bound_of_continuousOn
      ((contDiffOn_charTraj (by decide : 2 ≤ 2)).continuousOn.mono fun q hq ↦
        ⟨by dsimp; rw [mem_singleton_iff.mp hq.1.1]; norm_num, mem_univ _⟩)
  refine ⟨2, le_rfl, t_star, ht_star, F₀, G₀, F, G, 1 + 2 * B_tr, hinit, hpol, h0,
    fun t ht r hr ↦ ⟨hn_pos t ht r hr, ?_⟩, ?_⟩
  · obtain ⟨r₀, hr₀_nn, hr₀_eq⟩ := hsurj t ht r hr
    have htr_le : |(charTraj 2 (-1) (F₀ r₀) t).1| ≤ B_tr :=
      (Real.norm_eq_abs _ ▸ norm_fst_le _).trans
        (hB_tr ((-1, F₀ r₀), t) ⟨⟨rfl, hF₀_bd r₀⟩, ⟨ht.1, ht.2.le⟩⟩)
    rcases hr₀_nn.eq_or_lt with rfl | hr₀_pos
    · have hr0 : r = 0 := by rw [← hr₀_eq]; simp
      have hGt0 : G t 0 = (charTraj 2 (-1) (F₀ 0) t).1 := by
        simpa [G₀] using (hchar t ht 0 le_rfl).2
      rw [hr0, radialDensityProfile_at_zero, hGt0]; norm_num; linarith [(abs_le.mp htr_le).1]
    · have hd_eq := polarSol_density_along_char (by decide : 2 ≤ 2) (left_mem_Ico.mpr ht_star)
        Ico_subset_Ici_self (convex_Ico 0 t_star) (uniqueDiffOn_Ico 0 t_star) hpol h0 hr₀_pos
        (by norm_num [G₀]) ht
      have hn0_eq : radialDensityProfile 2 G₀ r₀ = 3 := by
        rw [radialDensityProfile_def, radialDivProfile_def,
          (hasDerivWithinAt_const r₀ (Ici 0) (-1 : ℝ)).derivWithin (uniqueDiffOn_Ici 0 r₀ hr₀_nn)]
        norm_num [G₀]
      rw [hr₀_eq, hn0_eq] at hd_eq; rw [hd_eq.1]
      have hlt := charTraj_fst_lt (by decide : 2 ≤ 2) (G₀ := -1) (F₀ := F₀ r₀) (by norm_num) t
      norm_num [G₀] at hlt ⊢
      rw [show (1 - 2 * (charTraj 2 (-1) (F₀ r₀) t).1) / 3 * (3 / charVarQ 2 G₀ F₀ r₀ t) =
        (1 - 2 * (charTraj 2 (-1) (F₀ r₀) t).1) / charVarQ 2 G₀ F₀ r₀ t by ring]
      exact (div_le_self (by linarith) (hq_ge1 r₀ hr₀_pos t ht)).trans
        (by linarith [(abs_le.mp htr_le).1])
  · rintro ⟨C, hC⟩
    obtain ⟨x₀, hx₀, hx₀_d⟩ := exists_deriv_eq_slope φ zero_lt_one
      Real.smoothTransition.continuous.continuousOn fun x _ ↦
        ((Real.smoothTransition.contDiff (n := 1)).differentiable
          one_ne_zero).differentiableAt.differentiableWithinAt
    dsimp [φ] at hx₀_d; rw [Real.smoothTransition.one, Real.smoothTransition.zero] at hx₀_d
    norm_num at hx₀_d
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max C 0) (by norm_num : (1 : ℝ) < 2)
    let r_n : ℝ := (4 : ℝ) ^ (n + 1) + x₀
    have hr_n_pos : 0 < r_n := by
      have : (1 : ℝ) ≤ (4 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num); linarith [hx₀.1]
    have hbd_rn : |r_n| + 2 ≤ (4 : ℝ) ^ (n + 1 + 1) := by
      rw [abs_of_pos hr_n_pos, pow_succ (4 : ℝ) (n + 1)]
      nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := n + 1), hx₀.2]
    have hev_n : F₀ =ᶠ[𝓝 r_n] fun r ↦ (∑ k ∈ Finset.range n, (2⁻¹ : ℝ) ^ (k + 1)) + term n r := by
      filter_upwards [Metric.ball_mem_nhds r_n (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
      rw [hF₀_fin (n + 1) r_n hbd_rn r hr, Finset.sum_range_succ]; congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
      have h4n : (4 : ℝ) ≤ (4 : ℝ) ^ n :=
        le_self_pow₀ (by norm_num) (by have := Finset.mem_range.mp hk; omega)
      have hpow : (4 : ℝ) ^ (k + 1) ≤ (4 : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hk)
      have hge : 1 ≤ r - (4 : ℝ) ^ (k + 1) := calc
        1 ≤ 3 * (4 : ℝ) ^ n - 1 / 2 := by linarith
        _ = (4 : ℝ) ^ (n + 1) - 1 / 2 - (4 : ℝ) ^ n := by rw [pow_succ']; ring
        _ ≤ r - (4 : ℝ) ^ (k + 1) := by dsimp [r_n] at hr; linarith [hx₀.1]
      dsimp [term, φ]; rw [Real.smoothTransition.one_of_one_le hge, mul_one]
    have hd_term : HasDerivAt (fun r ↦ (∑ k ∈ Finset.range n, (2⁻¹ : ℝ) ^ (k + 1)) + term n r)
        ((2⁻¹ : ℝ) ^ (n + 1)) r_n := by
      have hd_φ : HasDerivAt φ 1 (r_n - (4 : ℝ) ^ (n + 1)) := by
        rw [show r_n - (4 : ℝ) ^ (n + 1) = x₀ by dsimp [r_n]; ring, ← hx₀_d]
        exact ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x₀).hasDerivAt
      exact ((hasDerivAt_const r_n _).add ((hd_φ.comp r_n ((hasDerivAt_id r_n).sub_const
        ((4 : ℝ) ^ (n + 1)))).const_mul ((2⁻¹ : ℝ) ^ (n + 1)))).congr_deriv (by ring)
    have hF_deriv : derivWithin (F 0) (Ici 0) r_n = (2⁻¹ : ℝ) ^ (n + 1) := by
      rw [derivWithin_congr (fun ρ hρ ↦ (h0 ρ hρ).1) (h0 r_n hr_n_pos.le).1]
      exact ((hd_term.congr_of_eventuallyEq hev_n).hasDerivWithinAt (s := Ici 0)).derivWithin
        (uniqueDiffOn_Ici 0 r_n hr_n_pos.le)
    have hD_big : (2 : ℝ) ^ n < radialDivProfile 2 (F 0) r_n := by
      rw [radialDivProfile_def, (h0 r_n hr_n_pos.le).1, hF_deriv]
      have h1 : (2 : ℝ) ^ (n + 1) = (4 : ℝ) ^ (n + 1) * (2⁻¹ : ℝ) ^ (n + 1) := by
        rw [← mul_pow]; norm_num
      have h2 : (2 : ℝ) ^ n < (2 : ℝ) ^ (n + 1) := by
        rw [pow_succ]; linarith [show (0 : ℝ) < 2 ^ n by positivity]
      have h3 : (4 : ℝ) ^ (n + 1) * (2⁻¹ : ℝ) ^ (n + 1) ≤ r_n * (2⁻¹ : ℝ) ^ (n + 1) :=
        mul_le_mul_of_nonneg_right (by dsimp [r_n]; linarith [hx₀.1]) (by positivity)
      linarith [(hF₀_bd r_n).1]
    have hCb := hC 0 (left_mem_Ico.mpr ht_star) r_n hr_n_pos.le
    linarith [le_abs_self (radialDivProfile 2 (F 0) r_n), le_max_left C 0]

/-- **Affine global smoothness corollary**: for `2 ≤ d` and constant data `g₀ < 1 / d`,
the characteristic trajectory yields a global `C^∞` affine solution with positive density. -/
theorem affine_global_smooth_pos_density {d : ℕ} (hd : 2 ≤ d) {f₀ g₀ : ℝ}
    (hg₀ : g₀ < 1 / (d : ℝ)) :
    let g := fun t ↦ (charTraj d g₀ f₀ t).1; let f := fun t ↦ (charTraj d g₀ f₀ t).2
    let V := fun t ↦ radialField (d := d) (fun _ ↦ f t)
    let E := fun t ↦ radialField (d := d) (fun _ ↦ g t)
    IsPolarColdPlasmaSolOn d univ (fun t _ ↦ f t) (fun t _ ↦ g t) ∧
    IsAffineColdPlasmaSolOn d univ V E ∧ IsColdPlasmaSolOn d univ V E ∧
    (∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (V t) ∧ ContDiff ℝ (⊤ : ℕ∞) (E t)) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), V 0 x = f₀ • x ∧ E 0 x = g₀ • x) ∧
    (∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), 0 < 1 - euclideanDiv (E t) x) := by
  intro g f V E
  have hc_cinf : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ charTraj d g₀ f₀ t) := contDiffOn_univ.mp
    ((contDiffOn_charTraj hd).comp
      ((contDiff_const (c := (g₀, f₀))).prodMk contDiff_id).contDiffOn
      fun t _ ↦ ⟨hg₀, mem_univ t⟩)
  have hsol := (isCharSol_iff d _ _).mp (isCharSol_charTraj hd (F₀ := f₀) hg₀)
  have hpol : IsPolarColdPlasmaSolOn d univ (fun t _ ↦ f t) (fun t _ ↦ g t) :=
    (isPolarColdPlasmaSolOn_const_rad_iff).mpr
      ⟨(contDiff_snd.comp hc_cinf).of_le (by simp) |>.contDiffOn,
        (contDiff_fst.comp hc_cinf).of_le (by simp) |>.contDiffOn,
        fun t _ ↦ by simpa [derivWithin_univ] using (hsol t).1.deriv,
        fun t _ ↦ by simpa [derivWithin_univ] using (hsol t).2.deriv⟩
  have haff : IsAffineColdPlasmaSolOn d univ V E :=
    (isAffineColdPlasmaSolOn_radialField_iff (by omega) uniqueDiffOn_univ
      ((isPolarColdPlasmaSolOn_def d univ _ _).mp hpol).1
      ((isPolarColdPlasmaSolOn_def d univ _ _).mp hpol).2.1).mpr ⟨hpol, fun _ _ _ _ ↦ ⟨rfl, rfl⟩⟩
  refine ⟨hpol, haff, ((isAffineColdPlasmaSolOn_def d univ V E).mp haff).1, fun t ↦ ⟨?_, ?_⟩,
    fun x ↦ by simp [V, E, radialField_def, f, g, charTraj_zero], fun t x ↦ ?_⟩
  · rw [show V t = fun x : EuclideanSpace ℝ (Fin d) ↦ f t • x from
      funext fun x ↦ radialField_def _ x]
    exact (contDiff_const (c := f t)).smul contDiff_id
  · rw [show E t = fun x : EuclideanSpace ℝ (Fin d) ↦ g t • x from
      funext fun x ↦ radialField_def _ x]
    exact (contDiff_const (c := g t)).smul contDiff_id
  · rw [euclideanDiv_radialField contDiff_const.contDiffOn x, radialDivProfile_def,
      (hasDerivWithinAt_const ‖x‖ (Ici 0) (g t)).derivWithin
        (uniqueDiffOn_Ici 0 _ (norm_nonneg x)), mul_zero, add_zero]
    exact one_sub_mul_pos (by omega) (charTraj_fst_lt hd (F₀ := f₀) hg₀ t)

end
end Papers.arxiv_2201_11099
