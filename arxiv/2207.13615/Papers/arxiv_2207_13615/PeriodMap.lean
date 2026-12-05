module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukihiko Nakata, "Period two solution for a
   class of distributed delay differential equations", arXiv:2207.13615v3 (2025-02-26),
   https://arxiv.org/abs/2207.13615v3. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2207_13615.SchaafCoords
public import Papers.arxiv_2207_13615.PeriodicDDE
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Period Map `T(p)` and Periodic Orbits of the Separable Hamiltonian System

Formalization (under standard Lean axioms) of `periodMap` (`main.tex:546`), its quarter-orbit
integral split `periodMap_eq_four_mul_sum`, strict positivity (`periodMap_pos`), continuity on
`(0, ∞)` (`continuousOn_periodMap`), periodic orbit existence (`exists_isSepHamSol_periodMap`,
`main.tex:524-547`), and minimal-period identification (`IsSepHamSol.period_eq_periodMap`) from
Section 4 of `main.tex` (`arXiv:2207.13615v3`).

## Main declarations

* Period map and orbit characterization: `Papers.arxiv_2207_13615.periodMap`,
  `Papers.arxiv_2207_13615.periodMap_def`,
  `Papers.arxiv_2207_13615.periodMap_eq_four_mul_sum`,
  `Papers.arxiv_2207_13615.periodMap_pos`,
  `Papers.arxiv_2207_13615.continuousOn_periodMap`,
  `Papers.arxiv_2207_13615.exists_isSepHamSol_periodMap`,
  `Papers.arxiv_2207_13615.IsSepHamSol.period_eq_periodMap`.
-/

public section

namespace Papers.arxiv_2207_13615

open Filter MeasureTheory Set
open scoped Interval Topology

/-! ### 1. Period Map and Non-Singular Integral Split -/

/-- The Schaaf period map `T(p) = 4 ∫_0^{π/2} x_u(p cos θ) y_v(p sin θ) dθ` (`main.tex:546`). -/
@[expose] noncomputable def periodMap (f g : ℝ → ℝ) (p : ℝ) : ℝ :=
  4 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
    (p * Real.cos θ / (2 * f (xOfU f (p * Real.cos θ)))) *
      (p * Real.sin θ / g (yOfV g (p * Real.sin θ)))

/-- Explicit defining formula for `Papers.arxiv_2207_13615.periodMap`. -/
theorem periodMap_def (f g : ℝ → ℝ) (p : ℝ) :
    periodMap f g p =
      4 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (p * Real.cos θ / (2 * f (xOfU f (p * Real.cos θ)))) *
          (p * Real.sin θ / g (yOfV g (p * Real.sin θ))) :=
  rfl

private lemma hamPotential_two_mul_eq' (f : ℝ → ℝ) (x : ℝ) :
    hamPotential (fun z ↦ 2 * f z) x = 2 * hamPotential f x := by
  rw [hamPotential_def, hamPotential_def, intervalIntegral.integral_const_mul]

private lemma dual_hyps {f g : ℝ → ℝ} (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop) (hg : OddSignCond g Set.univ)
    (hg_cont : Continuous g) (hG_top : Tendsto (hamPotential g) atTop atTop) :
    OddSignCond (fun z ↦ g z / 2) Set.univ ∧ Continuous (fun z ↦ g z / 2) ∧
      Tendsto (hamPotential (fun z ↦ g z / 2)) atTop atTop ∧
      OddSignCond (fun z ↦ 2 * f z) Set.univ ∧ Continuous (fun z ↦ 2 * f z) ∧
      Tendsto (hamPotential (fun z ↦ 2 * f z)) atTop atTop :=
  ⟨⟨isOpen_univ, convex_univ, Set.mem_univ 0, fun _ _ ↦ Set.mem_univ _,
    fun x _ ↦ by dsimp only; rw [hg.odd (Set.mem_univ x), neg_div],
    fun x _ hx0 ↦ by
      rw [show x * (g x / 2) = x * g x / 2 by ring]
      exact div_pos (hg.mul_pos (Set.mem_univ x) hx0) zero_lt_two⟩,
    hg_cont.div_const 2,
    (by
      have heq : hamPotential (fun z ↦ g z / 2) = fun y ↦ hamPotential g y / 2 :=
        funext fun y ↦ by rw [hamPotential_def, hamPotential_def, intervalIntegral.integral_div]
      rw [heq]; exact hG_top.atTop_div_const zero_lt_two),
    ⟨isOpen_univ, convex_univ, Set.mem_univ 0, fun _ _ ↦ Set.mem_univ _,
      fun x _ ↦ by dsimp only; rw [hf.odd (Set.mem_univ x)]; ring,
      fun x _ hx0 ↦ by
        rw [show x * (2 * f x) = 2 * (x * f x) by ring]
        exact mul_pos zero_lt_two (hf.mul_pos (Set.mem_univ x) hx0)⟩,
    hf_cont.const_mul 2,
    by rw [funext (hamPotential_two_mul_eq' f)]; exact hF_top.const_mul_atTop zero_lt_two⟩

private lemma yOfV_two_mul_eq_xOfU {f : ℝ → ℝ} (x : ℝ) :
    yOfV (fun z ↦ 2 * f z) x = xOfU f x := by rw [yOfV_eq_xOfU]; congr 1; ext z; ring

private lemma dual_piece2_eq (f g : ℝ → ℝ) (p x : ℝ) :
    1 / (2 * (g (xOfU (fun z ↦ g z / 2)
      (Real.sqrt (p ^ 2 - 2 * hamPotential (fun z ↦ 2 * f z) x))) / 2)) =
    1 / g (yOfV g (Real.sqrt (p ^ 2 - 4 * hamPotential f x))) := by
  rw [← yOfV_eq_xOfU, hamPotential_two_mul_eq',
    show 2 * (2 * hamPotential f x) = 4 * hamPotential f x by ring]
  simp only [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]

private lemma dual_trig_eq (f g : ℝ → ℝ) (p θ : ℝ) :
    (p * Real.cos θ / (2 * (g (xOfU (fun z ↦ g z / 2) (p * Real.cos θ)) / 2))) *
      (p * Real.sin θ / (2 * f (yOfV (fun z ↦ 2 * f z) (p * Real.sin θ)))) =
    (p * Real.cos (Real.pi / 2 - θ) / (2 * f (xOfU f (p * Real.cos (Real.pi / 2 - θ))))) *
      (p * Real.sin (Real.pi / 2 - θ) / g (yOfV g (p * Real.sin (Real.pi / 2 - θ)))) := by
  rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, ← yOfV_eq_xOfU, yOfV_two_mul_eq_xOfU]
  simp only [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]; ring

private lemma continuous_hamPotential' {f : ℝ → ℝ} (hf_cont : Continuous f) :
    Continuous (hamPotential f) := continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_hamPotential
  hf_cont.continuousOn isOpen_univ convex_univ (Set.mem_univ 0) (Set.mem_univ x)).continuousAt

private lemma two_mul_hamPotential_lt_sq_of_mem_Ioo {g : ℝ → ℝ}
    (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop) {p y : ℝ} (hp : 0 < p)
    (hy : y ∈ Set.Ioo (-yOfV g p) (yOfV g p)) : 0 < p ^ 2 - 2 * hamPotential g y := by
  have hG_abs : hamPotential g y = hamPotential g |y| := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, hamPotential_neg hg (Set.mem_univ y)]
  have hmono := strictMonoOn_hamPotential_nonneg hg hg_cont.continuousOn
    ⟨Set.mem_univ |y|, abs_nonneg y⟩
    ⟨Set.mem_univ (yOfV g p), ((yOfV_pos_iff hg hg_cont hG_top p).mpr hp).le⟩ (abs_lt.mpr hy)
  rw [hamPotential_yOfV hg hg_cont hG_top p, ← hG_abs] at hmono; linarith

private lemma two_mul_f_xOfU_sqrt_pos {f g : ℝ → ℝ}
    (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop) {p y : ℝ} (hp : 0 < p)
    (hy : y ∈ Set.Ioo (-yOfV g p) (yOfV g p)) :
    0 < 2 * f (xOfU f (Real.sqrt (p ^ 2 - 2 * hamPotential g y))) :=
  mul_pos zero_lt_two (hf.pos_of_pos (Set.mem_univ _) ((xOfU_pos_iff hf hf_cont hF_top _).mpr
    (Real.sqrt_pos.mpr (two_mul_hamPotential_lt_sq_of_mem_Ioo hg hg_cont hG_top hp hy))))

private lemma quarter_first_piece_integrand_cont_pos {f g : ℝ → ℝ}
    (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop) {p : ℝ} (hp : 0 < p) :
    ContinuousOn (fun y ↦ 1 / (2 * f (xOfU f (Real.sqrt (p ^ 2 - 2 * hamPotential g y)))))
        (Set.Ioo (-yOfV g p) (yOfV g p)) ∧
      ∀ y ∈ Set.Ioo (-yOfV g p) (yOfV g p),
        0 < 1 / (2 * f (xOfU f (Real.sqrt (p ^ 2 - 2 * hamPotential g y)))) :=
  ⟨continuousOn_const.div (continuous_const.mul (hf_cont.comp ((continuous_xOfU hf hf_cont
      hF_top).comp (Continuous.sqrt (continuous_const.sub (continuous_const.mul
        (continuous_hamPotential' hg_cont))))))).continuousOn
      fun _ hy ↦ (two_mul_f_xOfU_sqrt_pos hf hf_cont hF_top hg hg_cont hG_top hp hy).ne',
    fun _ hy ↦ div_pos one_pos (two_mul_f_xOfU_sqrt_pos hf hf_cont hF_top hg hg_cont hG_top hp hy)⟩

private lemma quarter_first_piece_Icc_subset {g : ℝ → ℝ} (hg : OddSignCond g Set.univ)
    (hg_cont : Continuous g) (hG_top : Tendsto (hamPotential g) atTop atTop) {p : ℝ} (hp : 0 < p) :
    Set.Icc (0 : ℝ) (yOfV g (p / Real.sqrt 2)) ⊆ Set.Ioo (-yOfV g p) (yOfV g p) := fun _ hy ↦
  ⟨lt_of_lt_of_le (neg_lt_zero.mpr ((yOfV_pos_iff hg hg_cont hG_top p).mpr hp)) hy.1,
    lt_of_le_of_lt hy.2 (strictMono_yOfV hg hg_cont hG_top
      (div_lt_self hp (by rw [Real.lt_sqrt (by norm_num)]; norm_num)))⟩

private lemma quarter_first_piece_pos {f g : ℝ → ℝ}
    (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop) {p : ℝ} (hp : 0 < p) :
    0 < ∫ y in (0 : ℝ)..yOfV g (p / Real.sqrt 2),
      1 / (2 * f (xOfU f (Real.sqrt (p ^ 2 - 2 * hamPotential g y)))) :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    (((quarter_first_piece_integrand_cont_pos hf hf_cont hF_top hg hg_cont hG_top hp).1.mono
      (quarter_first_piece_Icc_subset hg hg_cont hG_top hp)).intervalIntegrable_of_Icc
        ((yOfV_pos_iff hg hg_cont hG_top _).mpr (div_pos hp (Real.sqrt_pos.mpr zero_lt_two))).le)
    (fun y hy ↦ (quarter_first_piece_integrand_cont_pos hf hf_cont hF_top hg hg_cont hG_top hp).2 y
      (quarter_first_piece_Icc_subset hg hg_cont hG_top hp (Set.Ioo_subset_Icc_self hy)))
    ((yOfV_pos_iff hg hg_cont hG_top _).mpr (div_pos hp (Real.sqrt_pos.mpr zero_lt_two)))

private lemma quarter_first_piece_sub {f g : ℝ → ℝ}
    (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop) {p : ℝ} (hp : 0 < p) :
    IntervalIntegrable (fun θ ↦ (p * Real.cos θ / (2 * f (xOfU f (p * Real.cos θ)))) *
        (p * Real.sin θ / g (yOfV g (p * Real.sin θ)))) volume 0 (Real.pi / 4) ∧
      (∫ θ in (0 : ℝ)..(Real.pi / 4), (p * Real.cos θ / (2 * f (xOfU f (p * Real.cos θ)))) *
          (p * Real.sin θ / g (yOfV g (p * Real.sin θ)))) =
        ∫ y in (0 : ℝ)..yOfV g (p / Real.sqrt 2),
          1 / (2 * f (xOfU f (Real.sqrt (p ^ 2 - 2 * hamPotential g y)))) := by
  let φ : ℝ → ℝ := fun θ ↦ yOfV g (p * Real.sin θ)
  let φ' : ℝ → ℝ := fun θ ↦ (p * Real.sin θ / g (yOfV g (p * Real.sin θ))) * (p * Real.cos θ)
  let h : ℝ → ℝ := fun y ↦ 1 / (2 * f (xOfU f (Real.sqrt (p ^ 2 - 2 * hamPotential g y))))
  have hpi4 : (0 : ℝ) ≤ Real.pi / 4 := by positivity
  have hφ_cont : ContinuousOn φ [[(0 : ℝ), Real.pi / 4]] :=
    ((continuous_yOfV hg hg_cont hG_top).comp
      (continuous_const.mul Real.continuous_sin)).continuousOn
  have hφ_deriv : ∀ θ ∈ Set.Ioo (min (0 : ℝ) (Real.pi / 4)) (max (0 : ℝ) (Real.pi / 4)),
      HasDerivAt φ (φ' θ) θ := fun θ hθ ↦ by
    rw [min_eq_left hpi4, max_eq_right hpi4] at hθ
    exact (hasDerivAt_yOfV hg hg_cont hG_top (mul_pos hp (Real.sin_pos_of_pos_of_lt_pi hθ.1
      (by linarith [hθ.2, Real.pi_pos]))).ne').comp θ ((Real.hasDerivAt_sin θ).const_mul p)
  have hφ_nonneg : ∀ θ ∈ Set.Ioo (min (0 : ℝ) (Real.pi / 4)) (max (0 : ℝ) (Real.pi / 4)),
      0 ≤ φ' θ := fun θ hθ ↦ by
    rw [min_eq_left hpi4, max_eq_right hpi4] at hθ
    have hv := mul_pos hp (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]))
    have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    exact mul_nonneg (div_nonneg hv.le (hg.pos_of_pos (Set.mem_univ _)
      ((yOfV_pos_iff hg hg_cont hG_top _).mpr hv)).le) (mul_nonneg hp.le hc)
  have hφ0 : φ 0 = 0 := by simp only [φ, Real.sin_zero, mul_zero, yOfV_zero hg hg_cont]
  have hφpi4 : φ (Real.pi / 4) = yOfV g (p / Real.sqrt 2) := by
    dsimp only [φ]; rw [Real.sin_pi_div_four]; congr 1
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; rw [Real.sq_sqrt zero_le_two]
  have hh_int : IntervalIntegrable h volume (φ 0) (φ (Real.pi / 4)) := by
    rw [hφ0, hφpi4]
    exact ((quarter_first_piece_integrand_cont_pos hf hf_cont hF_top hg hg_cont hG_top hp).1.mono
      (quarter_first_piece_Icc_subset hg hg_cont hG_top hp)).intervalIntegrable_of_Icc
        ((yOfV_pos_iff hg hg_cont hG_top _).mpr (div_pos hp (Real.sqrt_pos.mpr zero_lt_two))).le
  have hae : ∀ θ ∈ Ι (0 : ℝ) (Real.pi / 4), (h ∘ φ) θ * φ' θ =
      (p * Real.cos θ / (2 * f (xOfU f (p * Real.cos θ)))) *
        (p * Real.sin θ / g (yOfV g (p * Real.sin θ))) := fun θ hθ ↦ by
    rw [uIoc_of_le hpi4] at hθ
    have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    have hsq : Real.sqrt (p ^ 2 - 2 * hamPotential g (φ θ)) = p * Real.cos θ := by
      dsimp only [φ]; rw [hamPotential_yOfV hg hg_cont hG_top (p * Real.sin θ)]
      have hsc := Real.sin_sq_add_cos_sq θ
      rw [show p ^ 2 - 2 * ((p * Real.sin θ) ^ 2 / 2) = (p * Real.cos θ) ^ 2 by nlinarith,
        Real.sqrt_sq (mul_nonneg hp.le hcos)]
    dsimp only [Function.comp_def, h, φ']; rw [hsq]; ring
  refine ⟨((intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg hφ_cont hφ_deriv
      hφ_nonneg).mpr hh_int).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ hae)),
    ?_⟩
  rw [← intervalIntegral.integral_congr_ae (ae_of_all _ hae),
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hφ_cont hφ_deriv hφ_nonneg, hφ0, hφpi4]

private lemma quarter_first_piece_continuousAt {f g : ℝ → ℝ}
    (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop) {p₀ : ℝ} (hp₀ : 0 < p₀) :
    ContinuousAt (fun p ↦ ∫ y in (0 : ℝ)..yOfV g (p / Real.sqrt 2),
      1 / (2 * f (xOfU f (Real.sqrt (p ^ 2 - 2 * hamPotential g y))))) p₀ := by
  let pLo : ℝ := (7 / 8 : ℝ) * p₀; let pHi : ℝ := (9 / 8 : ℝ) * p₀
  let b : ℝ := yOfV g (pHi / Real.sqrt 2); let b₀ : ℝ := yOfV g (p₀ / Real.sqrt 2)
  have hb₀_pos : 0 < b₀ :=
    (yOfV_pos_iff hg hg_cont hG_top _).mpr (div_pos hp₀ (Real.sqrt_pos.mpr zero_lt_two))
  have hb₀_lt_b : b₀ < b := strictMono_yOfV hg hg_cont hG_top
    (div_lt_div_of_pos_right (by dsimp only [pHi]; linarith) (Real.sqrt_pos.mpr zero_lt_two))
  have hb_pos : 0 < b := hb₀_pos.trans hb₀_lt_b
  let F : ℝ → ℝ → ℝ := fun p y ↦
    1 / (2 * f (xOfU f (Real.sqrt (p ^ 2 - 2 * hamPotential g (max 0 y)))))
  have hF_pos : ∀ p ∈ Set.Icc pLo pHi, ∀ y ∈ Set.Icc (-1 : ℝ) b,
      0 < 2 * f (xOfU f (Real.sqrt (p ^ 2 - 2 * hamPotential g (max 0 y)))) := fun p hp y hy ↦ by
    have hG_le := (strictMonoOn_hamPotential_nonneg hg hg_cont.continuousOn).monotoneOn
      ⟨Set.mem_univ _, le_max_left 0 y⟩ ⟨Set.mem_univ b, hb_pos.le⟩ (max_le hb_pos.le hy.2)
    rw [hamPotential_yOfV hg hg_cont hG_top (pHi / Real.sqrt 2), div_pow,
      Real.sq_sqrt zero_le_two] at hG_le
    have hp2 : pLo ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (by dsimp only [pLo]; positivity) hp.1 2
    have hgap : (17 / 128 : ℝ) * p₀ ^ 2 = pLo ^ 2 - pHi ^ 2 / 2 := by dsimp only [pLo, pHi]; ring
    exact mul_pos zero_lt_two (hf.pos_of_pos (Set.mem_univ _)
      ((xOfU_pos_iff hf hf_cont hF_top _).mpr
        (Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos hp₀]))))
  have hS_cont : ContinuousOn (fun q : ℝ × ℝ ↦ F q.1 q.2) (Set.Icc pLo pHi ×ˢ Set.Icc (-1 : ℝ) b) :=
    continuousOn_const.div (continuous_const.mul (hf_cont.comp ((continuous_xOfU hf hf_cont
      hF_top).comp (Continuous.sqrt ((continuous_fst.pow 2).sub (continuous_const.mul
        ((continuous_hamPotential' hg_cont).comp (continuous_const.max
          continuous_snd)))))))).continuousOn fun q hq ↦ (hF_pos q.1 hq.1 q.2 hq.2).ne'
  obtain ⟨q_max, _, hq_max⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(p₀, 0), ⟨by dsimp only [pLo]; linarith, by dsimp only [pHi]; linarith⟩,
      ⟨by norm_num, hb_pos.le⟩⟩ hS_cont.norm
  let M : ℝ := ‖F q_max.1 q_max.2‖
  have hF_meas : ∀ p, AEStronglyMeasurable (F p) (volume.restrict (Ι (-1) b)) := fun p ↦
    (Measurable.div measurable_const (Measurable.const_mul (hf_cont.measurable.comp
      ((continuous_xOfU hf hf_cont hF_top).measurable.comp (Continuous.sqrt
        (continuous_const.sub (continuous_const.mul ((continuous_hamPotential' hg_cont).comp
          (continuous_const.max continuous_id))))).measurable)) 2)).aestronglyMeasurable
  have h_bound : ∀ᶠ p in 𝓝 p₀, ∀ᵐ y ∂volume.restrict (Ι (-1) b), ‖F p y‖ ≤ M := by
    have hI : Set.Ioo pLo pHi ∈ 𝓝 p₀ :=
      Ioo_mem_nhds (by dsimp only [pLo]; linarith) (by dsimp only [pHi]; linarith)
    filter_upwards [hI] with p hp
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
    rw [uIoc_of_le (by linarith : (-1 : ℝ) ≤ b)] at hy
    exact hq_max (Set.mk_mem_prod (Set.Ioo_subset_Icc_self hp) (Set.Ioc_subset_Icc_self hy))
  have h_cont : ∀ᵐ y ∂volume.restrict (Ι (-1) b), ContinuousAt (fun p ↦ F p y) p₀ := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
    rw [uIoc_of_le (by linarith : (-1 : ℝ) ≤ b)] at hy
    exact continuousAt_const.div (continuous_const.mul (hf_cont.comp ((continuous_xOfU hf hf_cont
      hF_top).comp (Continuous.sqrt ((continuous_pow 2).sub
        (continuous_const.mul continuous_const)))))).continuousAt
      (hF_pos p₀ ⟨by dsimp only [pLo]; linarith, by dsimp only [pHi]; linarith⟩
        y (Set.Ioc_subset_Icc_self hy)).ne'
  have hparam := intervalIntegral.continuousAt_parametric_primitive_of_dominated
    (μ := volume) (fun _ ↦ M) (-1) b (a₀ := 0) (b₀ := b₀) (x₀ := p₀)
    hF_meas h_bound intervalIntegrable_const h_cont ⟨by norm_num, hb_pos⟩
    ⟨by linarith, hb₀_lt_b⟩ (measure_singleton b₀)
  let γ : ℝ → ℝ × ℝ := fun p ↦ (p, yOfV g (p / Real.sqrt 2))
  have hγ_cont : ContinuousAt γ p₀ :=
    (continuous_id.prodMk ((continuous_yOfV hg hg_cont hG_top).comp
      (continuous_id.div_const (Real.sqrt 2)))).continuousAt
  have hγ₀ : γ p₀ = (p₀, b₀) := rfl
  refine (ContinuousAt.comp (g := fun q : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..q.2, F q.1 y)
    (hγ₀ ▸ hparam) hγ_cont).congr ?_
  filter_upwards [Ioi_mem_nhds hp₀] with p hp
  have hy_nonneg : 0 ≤ yOfV g (p / Real.sqrt 2) :=
    ((yOfV_pos_iff hg hg_cont hG_top _).mpr (div_pos hp (Real.sqrt_pos.mpr zero_lt_two))).le
  exact intervalIntegral.integral_congr fun y hy ↦ by
    dsimp only [γ]; rw [Set.uIcc_of_le hy_nonneg] at hy; rw [max_eq_right hy.1]

/-- Quarter-orbit decomposition of `periodMap f g p` (`main.tex:546`) into two non-singular
integrals of continuous strictly positive integrands on `[0, yOfV g (p / √2)]` and
`[0, xOfU f (p / √2)]`. -/
theorem periodMap_eq_four_mul_sum {f g : ℝ → ℝ}
    (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop) {p : ℝ} (hp : 0 < p) :
    periodMap f g p =
      4 * ((∫ y in (0 : ℝ)..yOfV g (p / Real.sqrt 2),
          1 / (2 * f (xOfU f (Real.sqrt (p ^ 2 - 2 * hamPotential g y))))) +
        (∫ x in (0 : ℝ)..xOfU f (p / Real.sqrt 2),
          1 / g (yOfV g (Real.sqrt (p ^ 2 - 4 * hamPotential f x))))) := by
  obtain ⟨hg', hg_c, hG', hf', hf_c, hF'⟩ := dual_hyps hf hf_cont hF_top hg hg_cont hG_top
  obtain ⟨hint1, hval1⟩ := quarter_first_piece_sub hf hf_cont hF_top hg hg_cont hG_top hp
  obtain ⟨hint2_raw, hval2_raw⟩ := quarter_first_piece_sub hg' hg_c hG' hf' hf_c hF' hp
  have h1 : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
  have h2 : Real.pi / 2 - 0 = Real.pi / 2 := by ring
  have hint2 : IntervalIntegrable (fun θ ↦
      (p * Real.cos θ / (2 * f (xOfU f (p * Real.cos θ)))) *
        (p * Real.sin θ / g (yOfV g (p * Real.sin θ)))) volume (Real.pi / 4) (Real.pi / 2) := by
    have hcomp := (hint2_raw.comp_sub_left (Real.pi / 2)).symm; rw [h1, h2] at hcomp
    exact hcomp.congr_ae (Eventually.of_forall fun θ ↦ by
      simpa only [sub_sub_cancel] using dual_trig_eq f g p (Real.pi / 2 - θ))
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := Real.pi / 4)
    (fun θ ↦ (p * Real.cos θ / (2 * f (xOfU f (p * Real.cos θ)))) *
      (p * Real.sin θ / g (yOfV g (p * Real.sin θ)))) (Real.pi / 2)
  rw [h1, h2] at hsub
  have hval2 : (∫ θ in (Real.pi / 4)..(Real.pi / 2),
      (p * Real.cos θ / (2 * f (xOfU f (p * Real.cos θ)))) *
        (p * Real.sin θ / g (yOfV g (p * Real.sin θ)))) =
      ∫ x in (0 : ℝ)..xOfU f (p / Real.sqrt 2),
        1 / g (yOfV g (Real.sqrt (p ^ 2 - 4 * hamPotential f x))) := by
    rw [← hsub, intervalIntegral.integral_congr fun θ _ ↦ (dual_trig_eq f g p θ).symm, hval2_raw,
      yOfV_two_mul_eq_xOfU]
    exact intervalIntegral.integral_congr fun x _ ↦ dual_piece2_eq f g p x
  rw [periodMap_def, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hval1, hval2]

/-- Strict positivity `0 < periodMap f g p` for `0 < p`. -/
theorem periodMap_pos {f g : ℝ → ℝ}
    (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop) {p : ℝ} (hp : 0 < p) :
    0 < periodMap f g p := by
  obtain ⟨hg', hg_c, hG', hf', hf_c, hF'⟩ := dual_hyps hf hf_cont hF_top hg hg_cont hG_top
  rw [periodMap_eq_four_mul_sum hf hf_cont hF_top hg hg_cont hG_top hp]
  have h1 := quarter_first_piece_pos hf hf_cont hF_top hg hg_cont hG_top hp
  have h2 := quarter_first_piece_pos hg' hg_c hG' hf' hf_c hF' hp
  rw [yOfV_two_mul_eq_xOfU] at h2
  rw [← intervalIntegral.integral_congr fun x _ ↦ dual_piece2_eq f g p x]
  linarith

/-- Continuity of `periodMap f g` on `(0, ∞)`. -/
theorem continuousOn_periodMap {f g : ℝ → ℝ}
    (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop) :
    ContinuousOn (periodMap f g) (Set.Ioi 0) := by
  obtain ⟨hg', hg_c, hG', hf', hf_c, hF'⟩ := dual_hyps hf hf_cont hF_top hg hg_cont hG_top
  refine ContinuousOn.congr (fun p₀ hp₀ ↦ ?_)
    (fun p hp ↦ periodMap_eq_four_mul_sum hf hf_cont hF_top hg hg_cont hG_top hp)
  have hS1 := quarter_first_piece_continuousAt hf hf_cont hF_top hg hg_cont hG_top hp₀
  have hS2 : ContinuousAt (fun p ↦ ∫ x in (0 : ℝ)..xOfU f (p / Real.sqrt 2),
      1 / g (yOfV g (Real.sqrt (p ^ 2 - 4 * hamPotential f x)))) p₀ :=
    (quarter_first_piece_continuousAt hg' hg_c hG' hf' hf_c hF' hp₀).congr
      (Eventually.of_forall fun p ↦ by
        dsimp only; rw [yOfV_two_mul_eq_xOfU]
        exact intervalIntegral.integral_congr fun x _ ↦ dual_piece2_eq f g p x)
  exact ((hS1.add hS2).const_mul 4).continuousWithinAt

/-! ### 2. Periodic Orbit Construction (`main.tex:524-547`) -/

private lemma hasDerivAt_congr_ode {f g x y x₀ y₀ : ℝ → ℝ} {t : ℝ}
    (hx : x =ᶠ[𝓝 t] x₀) (hy : y =ᶠ[𝓝 t] y₀)
    (hd : HasDerivAt x₀ (-g (y₀ t)) t ∧ HasDerivAt y₀ (2 * f (x₀ t)) t) :
    HasDerivAt x (-g (y t)) t ∧ HasDerivAt y (2 * f (x t)) t := by
  rw [hx.eq_of_nhds, hy.eq_of_nhds]
  exact ⟨hd.1.congr_of_eventuallyEq hx, hd.2.congr_of_eventuallyEq hy⟩

private lemma hasDerivAt_comp_sub {h : ℝ → ℝ} {a d t : ℝ} (hd : HasDerivAt h d (a - t)) :
    HasDerivAt (fun s ↦ h (a - s)) (-d) t :=
  (hd.comp t ((hasDerivAt_id' t).const_sub a)).congr_deriv (by ring)

private lemma hasDerivAt_neg_comp_sub {h : ℝ → ℝ} {a d t : ℝ} (hd : HasDerivAt h d (a - t)) :
    HasDerivAt (fun s ↦ -h (a - s)) d t :=
  ((hasDerivAt_neg (h (a - t))).comp t (hasDerivAt_comp_sub hd)).congr_deriv (by ring)

private lemma hasDerivAt_piecewise_le {h₁ h₂ : ℝ → ℝ} {c d : ℝ}
    (hc : h₁ c = h₂ c) (hd₁ : HasDerivAt h₁ d c) (hd₂ : HasDerivAt h₂ d c) :
    HasDerivAt (fun t ↦ if t ≤ c then h₁ t else h₂ t) d c := by
  let h : ℝ → ℝ := fun t ↦ if t ≤ c then h₁ t else h₂ t
  have hL : HasDerivWithinAt h d (Set.Iic c) c := hd₁.hasDerivWithinAt.congr
    (fun t ht ↦ ite_eq_left_iff.mpr fun hn ↦ (hn ht).elim)
    (ite_eq_left_iff.mpr fun hn ↦ (hn le_rfl).elim)
  have hR : HasDerivWithinAt h d (Set.Ici c) c := hd₂.hasDerivWithinAt.congr
    (fun t ht ↦ by dsimp only [h]; split_ifs with hle <;> [rw [le_antisymm hle ht, hc]; rfl])
    ((ite_eq_left_iff.mpr fun hn ↦ (hn le_rfl).elim).trans hc)
  exact (hL.union hR).hasDerivAt (by rw [Set.Iic_union_Ici]; exact univ_mem)

private lemma hasDerivAt_piecewise_open {f g x₁ y₁ x₂ y₂ : ℝ → ℝ} {a a₂ b₁ b c : ℝ}
    (hac : a < c) (hcb : c < b) (hcb₁ : c < b₁) (ha₂c : a₂ < c)
    (h1 : ∀ t ∈ Set.Ioo a b₁, HasDerivAt x₁ (-g (y₁ t)) t ∧ HasDerivAt y₁ (2 * f (x₁ t)) t)
    (h2 : ∀ t ∈ Set.Ioo a₂ b, HasDerivAt x₂ (-g (y₂ t)) t ∧ HasDerivAt y₂ (2 * f (x₂ t)) t)
    (hxeq : x₁ c = x₂ c) (hyeq : y₁ c = y₂ c) :
    ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun s ↦ if s ≤ c then x₁ s else x₂ s) (-g (if t ≤ c then y₁ t else y₂ t)) t ∧
      HasDerivAt (fun s ↦ if s ≤ c then y₁ s else y₂ s) (2 * f (if t ≤ c then x₁ t else x₂ t)) t :=
  fun t ht ↦ by
  let x : ℝ → ℝ := fun s ↦ if s ≤ c then x₁ s else x₂ s
  let y : ℝ → ℝ := fun s ↦ if s ≤ c then y₁ s else y₂ s
  change HasDerivAt x (-g (y t)) t ∧ HasDerivAt y (2 * f (x t)) t
  rcases lt_trichotomy t c with hlt | heq | hgt
  · have hL (h₁ h₂ : ℝ → ℝ) : (fun s ↦ if s ≤ c then h₁ s else h₂ s) =ᶠ[𝓝 t] h₁ :=
      Filter.Eventually.mono (Iio_mem_nhds hlt) fun _ hs ↦
        ite_eq_left_iff.mpr fun n ↦ (n hs.le).elim
    exact hasDerivAt_congr_ode (hL x₁ x₂) (hL y₁ y₂) (h1 t ⟨ht.1, hlt.trans hcb₁⟩)
  · subst t; obtain ⟨hx1, hy1⟩ := h1 c ⟨hac, hcb₁⟩; obtain ⟨hx2, hy2⟩ := h2 c ⟨ha₂c, hcb⟩
    dsimp only [x, y]
    rw [ite_eq_left_iff.mpr fun n ↦ (n le_rfl).elim, ite_eq_left_iff.mpr fun n ↦ (n le_rfl).elim]
    exact ⟨hasDerivAt_piecewise_le hxeq hx1 (hyeq ▸ hx2),
      hasDerivAt_piecewise_le hyeq hy1 (hxeq ▸ hy2)⟩
  · have hR (h₁ h₂ : ℝ → ℝ) : (fun s ↦ if s ≤ c then h₁ s else h₂ s) =ᶠ[𝓝 t] h₂ :=
      Filter.Eventually.mono (Ioi_mem_nhds hgt) fun _ hs ↦
        ite_eq_right_iff.mpr fun n ↦ (not_le.mpr hs n).elim
    exact hasDerivAt_congr_ode (hR x₁ x₂) (hR y₁ y₂) (h2 t ⟨ha₂c.trans hgt, ht.2⟩)

private lemma quarter_seg1_existence {f g : ℝ → ℝ}
    (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop) {p : ℝ} (hp : 0 < p) :
    let T₁ : ℝ := ∫ y in (0 : ℝ)..yOfV g (p / Real.sqrt 2),
      1 / (2 * f (xOfU f (Real.sqrt (p ^ 2 - 2 * hamPotential g y))))
    0 < T₁ ∧ ∃ a b : ℝ, a < 0 ∧ T₁ < b ∧ ∃ x₁ y₁ : ℝ → ℝ,
      (∀ t ∈ Set.Ioo a b, HasDerivAt x₁ (-g (y₁ t)) t ∧ HasDerivAt y₁ (2 * f (x₁ t)) t) ∧
      x₁ 0 = xOfU f p ∧ y₁ 0 = 0 ∧
      x₁ T₁ = xOfU f (p / Real.sqrt 2) ∧ y₁ T₁ = yOfV g (p / Real.sqrt 2) ∧
      (∀ t ∈ Set.Icc 0 T₁, 0 ≤ y₁ t ∧ 0 < x₁ t) ∧ (∀ t ∈ Set.Ioc 0 T₁, 0 < y₁ t) := by
  intro T₁
  let y_half := yOfV g (p / Real.sqrt 2); let y_max := yOfV g p
  have hy_half_pos : 0 < y_half :=
    (yOfV_pos_iff hg hg_cont hG_top _).mpr (div_pos hp (Real.sqrt_pos.mpr zero_lt_two))
  have hy_half_lt : y_half < y_max := strictMono_yOfV hg hg_cont hG_top
    (div_lt_self hp (by rw [Real.lt_sqrt (by norm_num)]; norm_num))
  let ay := -(y_half / 2); let by_ := (y_half + y_max) / 2
  have hay_neg : ay < 0 := neg_lt_zero.mpr (half_pos hy_half_pos)
  have hby_gt : y_half < by_ := by dsimp only [by_]; linarith
  have hIcc_sub : Set.Icc ay by_ ⊆ Set.Ioo (-y_max) y_max := fun _ hy ↦
    ⟨lt_of_lt_of_le (by dsimp only [ay]; linarith) hy.1,
      lt_of_le_of_lt hy.2 (by dsimp only [by_]; linarith)⟩
  let d : ℝ → ℝ := fun y ↦ 1 / (2 * f (xOfU f (Real.sqrt (p ^ 2 - 2 * hamPotential g y))))
  let φ : ℝ → ℝ := fun y ↦ ∫ η in (0 : ℝ)..y, d η
  have hprop := quarter_first_piece_integrand_cont_pos hf hf_cont hF_top hg hg_cont hG_top hp
  have hd_pos : ∀ y ∈ Set.Icc ay by_, 0 < d y := fun y hy ↦ hprop.2 y (hIcc_sub hy)
  have hd_int : IntervalIntegrable d volume ay by_ :=
    (hprop.1.mono hIcc_sub).intervalIntegrable_of_Icc (by linarith)
  have hφ_deriv : ∀ y ∈ Set.Icc ay by_, HasDerivAt φ (d y) y := fun y hy ↦ by
    have hsub : Set.uIcc 0 y ⊆ Set.uIcc ay by_ := by
      rw [Set.uIcc_of_le (by linarith : ay ≤ by_)]
      exact (convex_Icc ay by_).ordConnected.uIcc_subset ⟨hay_neg.le, by linarith⟩ hy
    simpa only [φ] using intervalIntegral.integral_hasDerivAt_right (hd_int.mono_set hsub)
      (hprop.1.stronglyMeasurableAtFilter isOpen_Ioo y (hIcc_sub hy))
      (hprop.1.continuousAt (isOpen_Ioo.mem_nhds (hIcc_sub hy)))
  have hφ_cont : ContinuousOn φ (Set.Icc ay by_) :=
    fun y hy ↦ (hφ_deriv y hy).continuousAt.continuousWithinAt
  have hφ_mono : StrictMonoOn φ (Set.Icc ay by_) :=
    strictMonoOn_of_deriv_pos (convex_Icc ay by_) hφ_cont fun y hy ↦ by
      rw [interior_Icc] at hy; rw [(hφ_deriv y (Set.Ioo_subset_Icc_self hy)).deriv]
      exact hd_pos y (Set.Ioo_subset_Icc_self hy)
  have h0_mem : (0 : ℝ) ∈ Set.Icc ay by_ := ⟨hay_neg.le, by linarith⟩
  have hy1_mem : y_half ∈ Set.Icc ay by_ := ⟨by linarith, hby_gt.le⟩
  have hφ0 : φ 0 = 0 := by simp only [φ, intervalIntegral.integral_same]
  have hφ1 : φ y_half = T₁ := rfl
  refine ⟨by rw [← hφ0, ← hφ1]; exact hφ_mono h0_mem hy1_mem hy_half_pos,
    φ ay, φ by_, hφ0 ▸ hφ_mono ⟨le_rfl, by linarith⟩ h0_mem hay_neg,
    hφ1 ▸ hφ_mono hy1_mem ⟨by linarith, le_rfl⟩ hby_gt, ?_⟩
  let y₁ := Function.invFunOn φ (Set.Icc ay by_)
  let x₁ : ℝ → ℝ := fun t ↦ xOfU f (Real.sqrt (p ^ 2 - 2 * hamPotential g (y₁ t)))
  have hmem_Icc : ∀ s ∈ Set.Icc (φ ay) (φ by_), y₁ s ∈ Set.Icc ay by_ ∧ φ (y₁ s) = s := fun s hs ↦
    have hex := intermediate_value_Icc (by linarith : ay ≤ by_) hφ_cont hs
    ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩
  have hmem_t : ∀ t ∈ Set.Icc 0 T₁, t ∈ Set.Icc (φ ay) (φ by_) := fun t ht ↦
    ⟨(hφ0 ▸ hφ_mono ⟨le_rfl, by linarith⟩ h0_mem hay_neg).le.trans ht.1,
      ht.2.trans (hφ1 ▸ hφ_mono hy1_mem ⟨by linarith, le_rfl⟩ hby_gt).le⟩
  have hy0 : y₁ 0 = 0 := by
    dsimp only [y₁]; conv_lhs => rw [← hφ0]; exact hφ_mono.injOn.leftInvOn_invFunOn h0_mem
  have hy1 : y₁ T₁ = y_half := by
    dsimp only [y₁]; conv_lhs => rw [← hφ1]; exact hφ_mono.injOn.leftInvOn_invFunOn hy1_mem
  refine ⟨x₁, y₁, fun t ht ↦ ?_, ?_, hy0, ?_, hy1, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨hyt_Icc, hφyt⟩ := hmem_Icc t (Set.Ioo_subset_Icc_self ht)
    have hyt_Ioo : y₁ t ∈ Set.Ioo ay by_ :=
      ⟨lt_of_le_of_ne hyt_Icc.1 (fun e ↦ by rw [← e] at hφyt; linarith [ht.1]),
       lt_of_le_of_ne hyt_Icc.2 (fun e ↦ by rw [e] at hφyt; linarith [ht.2])⟩
    have hy₁_mono : StrictMonoOn y₁ (Set.Icc (φ ay) (φ by_)) := fun s₁ hs₁ s₂ hs₂ _ ↦ by
      by_contra hle; push Not at hle
      linarith [hφ_mono.monotoneOn (hmem_Icc s₂ hs₂).1 (hmem_Icc s₁ hs₁).1 hle,
        (hmem_Icc s₁ hs₁).2, (hmem_Icc s₂ hs₂).2]
    have hsub_img : Set.Ioo ay by_ ⊆ y₁ '' Set.Ioo (φ ay) (φ by_) := fun y hy ↦
      ⟨φ y, ⟨hφ_mono ⟨le_rfl, by linarith⟩ (Set.Ioo_subset_Icc_self hy) hy.1,
        hφ_mono (Set.Ioo_subset_Icc_self hy) ⟨by linarith, le_rfl⟩ hy.2⟩,
        hφ_mono.injOn.leftInvOn_invFunOn (Set.Ioo_subset_Icc_self hy)⟩
    have hy₁_cont : ContinuousAt y₁ t := (hy₁_mono.mono
      Set.Ioo_subset_Icc_self).continuousAt_of_image_mem_nhds (Ioo_mem_nhds ht.1 ht.2)
      (mem_of_superset (Ioo_mem_nhds hyt_Ioo.1 hyt_Ioo.2) hsub_img)
    have hy_d : HasDerivAt y₁ (2 * f (x₁ t)) t := by
      simpa only [d, one_div, inv_inv] using HasDerivAt.of_local_left_inverse hy₁_cont
        (hφ_deriv (y₁ t) (Set.Ioo_subset_Icc_self hyt_Ioo))
        (hd_pos (y₁ t) (Set.Ioo_subset_Icc_self hyt_Ioo)).ne'
        (Filter.Eventually.mono (Ioo_mem_nhds ht.1 ht.2)
          fun s hs ↦ (hmem_Icc s (Set.Ioo_subset_Icc_self hs)).2)
    have hyt_Ioo' := hIcc_sub (Set.Ioo_subset_Icc_self hyt_Ioo)
    have hsq_pos := two_mul_hamPotential_lt_sq_of_mem_Ioo hg hg_cont hG_top hp hyt_Ioo'
    have hu_pos := Real.sqrt_pos.mpr hsq_pos
    have hG_d := (hasDerivAt_hamPotential hg_cont.continuousOn isOpen_univ convex_univ
      (Set.mem_univ 0) (Set.mem_univ (y₁ t))).comp t hy_d
    have harg_d : HasDerivAt (fun s ↦ p ^ 2 - 2 * hamPotential g (y₁ s))
        (-(2 * (g (y₁ t) * (2 * f (x₁ t))))) t :=
      ((hG_d.const_mul 2).const_sub (p ^ 2)).congr_deriv (by ring)
    have hx_d := (hasDerivAt_xOfU hf hf_cont hF_top hu_pos.ne').comp t
      ((Real.hasDerivAt_sqrt hsq_pos.ne').comp t harg_d)
    have hfx_ne : f (xOfU f (Real.sqrt (p ^ 2 - 2 * hamPotential g (y₁ t)))) ≠ 0 := by
      have := two_mul_f_xOfU_sqrt_pos hf hf_cont hF_top hg hg_cont hG_top hp hyt_Ioo'; linarith
    exact ⟨hx_d.congr_deriv (by dsimp only [x₁]; field_simp [hu_pos.ne', hfx_ne]), hy_d⟩
  · dsimp only [x₁]; rw [hy0, hamPotential_zero, mul_zero, sub_zero, Real.sqrt_sq hp.le]
  · dsimp only [x₁]; rw [hy1, show 2 * hamPotential g y_half = p ^ 2 / 2 by
        dsimp only [y_half]; rw [hamPotential_yOfV hg hg_cont hG_top, div_pow,
          Real.sq_sqrt zero_le_two]; ring,
      show p ^ 2 - p ^ 2 / 2 = (p / Real.sqrt 2) ^ 2 by
        rw [div_pow, Real.sq_sqrt zero_le_two]; ring,
      Real.sqrt_sq (div_nonneg hp.le (Real.sqrt_nonneg 2))]
  · have ht_Icc := hmem_t t ht
    refine ⟨?_, (xOfU_pos_iff hf hf_cont hF_top _).mpr (Real.sqrt_pos.mpr
      (two_mul_hamPotential_lt_sq_of_mem_Ioo hg hg_cont hG_top hp
        (hIcc_sub (hmem_Icc t ht_Icc).1)))⟩
    by_contra hneg; push Not at hneg
    linarith [hφ_mono (hmem_Icc t ht_Icc).1 h0_mem hneg, ht.1, hφ0, (hmem_Icc t ht_Icc).2]
  · have ht_Icc := hmem_t t ⟨ht.1.le, ht.2⟩
    by_contra hle; push Not at hle
    linarith [hφ_mono.monotoneOn (hmem_Icc t ht_Icc).1 h0_mem hle, ht.1, hφ0, (hmem_Icc t ht_Icc).2]

private lemma half_extend_quarter {f g : ℝ → ℝ} (hf : OddSignCond f Set.univ)
    {x_q y_q : ℝ → ℝ} {a_q b_q T : ℝ} (ha_q : a_q < 0) (hb_q : T / 4 < b_q) (hT : 0 < T)
    (hx_qtr : x_q (T / 4) = 0)
    (hode_q : ∀ t ∈ Set.Ioo a_q b_q,
      HasDerivAt x_q (-g (y_q t)) t ∧ HasDerivAt y_q (2 * f (x_q t)) t) :
    ∃ x_h y_h : ℝ → ℝ,
      (∀ t ∈ Set.Ioo a_q (T / 2 - a_q),
        HasDerivAt x_h (-g (y_h t)) t ∧ HasDerivAt y_h (2 * f (x_h t)) t) ∧
      x_h 0 = x_q 0 ∧ y_h 0 = y_q 0 ∧ x_h (T / 2) = -x_q 0 ∧ y_h (T / 2) = y_q 0 ∧
      (∀ t ∈ Set.Icc 0 (T / 4), x_h t = x_q t ∧ y_h t = y_q t) ∧
      (∀ t ∈ Set.Ioo (T / 4) (T / 2), y_h t = y_q (T / 2 - t)) := by
  let x₂ : ℝ → ℝ := fun u ↦ -x_q (T / 2 - u); let y₂ : ℝ → ℝ := fun u ↦ y_q (T / 2 - u)
  have hrefl : ∀ s ∈ Set.Ioo (T / 2 - b_q) (T / 2 - a_q),
      HasDerivAt x₂ (-g (y₂ s)) s ∧ HasDerivAt y₂ (2 * f (x₂ s)) s := fun s hs ↦ by
    obtain ⟨hx_d, hy_d⟩ := hode_q (T / 2 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact ⟨hasDerivAt_neg_comp_sub hx_d,
      (by rw [hf.odd (Set.mem_univ _)]; ring :
        -(2 * f (x_q (T / 2 - s))) = 2 * f (-x_q (T / 2 - s))) ▸ hasDerivAt_comp_sub hy_d⟩
  have hsub_eq : T / 2 - T / 4 = T / 4 := by ring
  have hhalf_sub : T / 2 - T / 2 = 0 := by ring
  refine ⟨fun t ↦ if t ≤ T / 4 then x_q t else x₂ t, fun t ↦ if t ≤ T / 4 then y_q t else y₂ t,
    hasDerivAt_piecewise_open (by linarith) (by linarith) hb_q (by linarith) hode_q hrefl
      (by dsimp only [x₂]; rw [hsub_eq, hx_qtr, neg_zero]) (by dsimp only [y₂]; rw [hsub_eq]),
    ite_eq_left_iff.mpr fun hn ↦ (hn (by linarith)).elim,
    ite_eq_left_iff.mpr fun hn ↦ (hn (by linarith)).elim,
    by dsimp only [x₂]; rw [ite_eq_right_iff.mpr fun n ↦ by linarith, hhalf_sub],
    by dsimp only [y₂]; rw [ite_eq_right_iff.mpr fun n ↦ by linarith, hhalf_sub],
    fun t ht ↦ by simp only [ite_eq_left_iff.mpr fun hn ↦ (hn ht.2).elim, and_self],
    fun t ht ↦ ite_eq_right_iff.mpr fun hn ↦ (not_le.mpr ht.1 hn).elim⟩

private lemma periodic_extend_half {f g : ℝ → ℝ} (hg : OddSignCond g Set.univ)
    {x_h y_h : ℝ → ℝ} {a_h T : ℝ} (ha_h : a_h < 0) (hT : 0 < T)
    (hy0 : y_h 0 = 0) (hy_half : y_h (T / 2) = 0)
    (hode_h : ∀ t ∈ Set.Ioo a_h (T / 2 - a_h),
      HasDerivAt x_h (-g (y_h t)) t ∧ HasDerivAt y_h (2 * f (x_h t)) t) :
    ∃ x y : ℝ → ℝ, IsSepHamSol f g Set.univ x y ∧ Function.Periodic (fun t ↦ (x t, y t)) T ∧
      (∀ t ∈ Set.Ico 0 (T / 2), x t = x_h t ∧ y t = y_h t) ∧
      x (T / 2) = x_h (T / 2) ∧ y (T / 2) = 0 ∧
      (∀ t ∈ Set.Ioo (T / 2) T, y t = -y_h (T - t)) := by
  let r : ℝ → ℝ := fun t ↦ t - (⌊t / T⌋ : ℝ) * T
  let x : ℝ → ℝ := fun t ↦ if r t ≤ T / 2 then x_h (r t) else x_h (T - r t)
  let y : ℝ → ℝ := fun t ↦ if r t ≤ T / 2 then y_h (r t) else -y_h (T - r t)
  have hr_shift (t : ℝ) : r (t + T) = r t := by
    dsimp only [r]; rw [add_div, div_self hT.ne', Int.floor_add_one, Int.cast_add,
      Int.cast_one]; ring
  have hr_sub_int (t : ℝ) (k : ℤ) : r (t - (k : ℝ) * T) = r t := by
    dsimp only [r]
    rw [sub_div, mul_div_cancel_right₀ _ hT.ne', Int.floor_sub_intCast, Int.cast_sub]; ring
  have hr_id {s : ℝ} (hs : s ∈ Set.Ico 0 T) : r s = s := by
    dsimp only [r]; rw [Int.floor_eq_zero_iff.mpr ⟨div_nonneg hs.1 hT.le, (div_lt_one hT).mpr hs.2⟩,
      Int.cast_zero, zero_mul, sub_zero]
  have hr_neg {s : ℝ} (hs : s ∈ Set.Ioo (-(T / 2)) 0) : r s = s + T := by
    have hfl : ⌊s / T⌋ = -1 := Int.floor_eq_iff.mpr
      ⟨by simp only [Int.cast_neg, Int.cast_one]; rw [le_div_iff₀ hT]; linarith [hs.1],
       by simp only [Int.cast_neg, Int.cast_one,
         neg_add_cancel]; exact div_neg_of_neg_of_pos hs.2 hT⟩
    dsimp only [r]; rw [hfl, Int.cast_neg, Int.cast_one]; ring
  have hrefl_T : ∀ u ∈ Set.Ioo (T / 2 + a_h) (T - a_h),
      HasDerivAt (fun v ↦ x_h (T - v)) (-g (-y_h (T - u))) u ∧
        HasDerivAt (fun v ↦ -y_h (T - v)) (2 * f (x_h (T - u))) u := fun u hu ↦ by
    obtain ⟨hx_d, hy_d⟩ := hode_h (T - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    exact ⟨(by rw [hg.odd (Set.mem_univ _)] : -(-g (y_h (T - u))) = -g (-y_h (T - u))) ▸
      hasDerivAt_comp_sub hx_d, hasDerivAt_neg_comp_sub hy_d⟩
  have hode_Ico : ∀ s ∈ Set.Ico 0 T, HasDerivAt x (-g (y s)) s ∧ HasDerivAt y (2 * f (x s)) s :=
    fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · have hev : ∀ᶠ u in 𝓝 (0 : ℝ), x u = (if u ≤ 0 then x_h (0 - u) else x_h u) ∧
          y u = (if u ≤ 0 then -y_h (0 - u) else y_h u) := by
        filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr (half_pos hT)) (half_pos hT)] with u hu
        rcases le_or_gt u 0 with hu0 | hu0
        · rcases eq_or_lt_of_le hu0 with rfl | hu_neg
          · simp only [x, y, le_refl, ↓reduceIte, hr_id ⟨le_rfl, hT⟩,
              ite_eq_left_iff.mpr fun n ↦ (n (half_pos hT).le).elim, sub_zero, hy0, neg_zero,
              and_self]
          · have hru := hr_neg ⟨hu.1, hu_neg⟩
            have hnot : ¬ r u ≤ T / 2 := by rw [hru]; linarith [hu.1]
            simp only [x, y, ite_eq_left_iff.mpr fun n ↦ (n hu_neg.le).elim,
              ite_eq_right_iff.mpr fun n ↦ (hnot n).elim, hru, show T - (u + T) = 0 - u by ring,
              and_self]
        · have hru := hr_id ⟨hu0.le, hu.2.trans (by linarith)⟩
          simp only [x, y, ite_eq_right_iff.mpr fun n ↦ (not_le.mpr hu0 n).elim,
            ite_eq_left_iff.mpr fun n ↦ (n (hru ▸ hu.2.le)).elim, hru, and_self]
      obtain ⟨hx0, hy0'⟩ := hode_h 0 ⟨ha_h, by linarith⟩
      have hx0_r : HasDerivAt (fun u ↦ x_h (0 - u)) (-g (y_h 0)) 0 :=
        (hasDerivAt_comp_sub (by simpa only [sub_zero] using hx0 :
          HasDerivAt x_h (-g (y_h 0)) (0 - 0))).congr_deriv (by rw [hy0, hg.map_zero]; ring)
      have hy0_r : HasDerivAt (fun u ↦ -y_h (0 - u)) (2 * f (x_h 0)) 0 :=
        hasDerivAt_neg_comp_sub (by simpa only [sub_zero] using hy0')
      have hx_p := (hasDerivAt_piecewise_le (by rw [sub_zero]) hx0_r hx0).congr_deriv
        (show -g (y_h 0) = -g (-y_h 0) by rw [hy0, neg_zero])
      have hy_p := hasDerivAt_piecewise_le (by rw [sub_zero, hy0, neg_zero]) hy0_r hy0'
      exact hasDerivAt_congr_ode (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)
        ⟨by simpa only [le_refl, ↓reduceIte, sub_zero] using hx_p,
          by simpa only [le_refl, ↓reduceIte, sub_zero] using hy_p⟩
    · have hev_Ioo := Ioo_mem_nhds hs_pos hs.2
      rcases lt_trichotomy s (T / 2) with hs_lt | rfl | hs_gt
      · have hev : ∀ᶠ u in 𝓝 s, x u = x_h u ∧ y u = y_h u := by
          filter_upwards [hev_Ioo, Iio_mem_nhds hs_lt] with u hu1 hu2
          have hru := hr_id ⟨hu1.1.le, hu1.2⟩
          simp only [x, y, ite_eq_left_iff.mpr fun n ↦ (n (hru ▸ hu2.le)).elim, hru, and_self]
        exact hasDerivAt_congr_ode (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)
          (hode_h s ⟨ha_h.trans hs_pos, by linarith⟩)
      · have hev : ∀ᶠ u in 𝓝 (T / 2), x u = (if u ≤ T / 2 then x_h u else x_h (T - u)) ∧
            y u = (if u ≤ T / 2 then y_h u else -y_h (T - u)) := by
          filter_upwards [hev_Ioo] with u hu
          dsimp only [x, y]; rw [hr_id ⟨hu.1.le, hu.2⟩]; exact ⟨rfl, rfl⟩
        obtain ⟨hx1, hy1⟩ := hode_h (T / 2) ⟨by linarith, by linarith⟩
        obtain ⟨hx2, hy2⟩ := hrefl_T (T / 2) ⟨by linarith, by linarith⟩
        have harg : T - T / 2 = T / 2 := by ring
        have hx_p := hasDerivAt_piecewise_le (show x_h (T / 2) = x_h (T - T / 2) by rw [harg]) hx1
          (by simpa only [harg, hy_half, neg_zero] using hx2)
        have hy_p := hasDerivAt_piecewise_le
          (show y_h (T / 2) = -y_h (T - T / 2) by rw [harg, hy_half, neg_zero]) hy1
          (by simpa only [harg] using hy2)
        exact hasDerivAt_congr_ode (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)
          ⟨by simpa only [le_refl, ↓reduceIte] using hx_p,
            by simpa only [le_refl, ↓reduceIte] using hy_p⟩
      · have hev : ∀ᶠ u in 𝓝 s, x u = x_h (T - u) ∧ y u = -y_h (T - u) := by
          filter_upwards [hev_Ioo, Ioi_mem_nhds hs_gt] with u hu1 hu2
          have hru := hr_id ⟨hu1.1.le, hu1.2⟩
          simp only [x, y, ite_eq_right_iff.mpr fun n ↦ (not_le.mpr hu2 (hru ▸ n)).elim, hru,
            and_self]
        exact hasDerivAt_congr_ode (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)
          (hrefl_T s ⟨by linarith, by linarith [hs.2]⟩)
  refine ⟨x, y, fun t ↦ ⟨Set.mem_univ _, ?_⟩, fun t ↦ by dsimp only [x, y]; rw [hr_shift t],
    fun t ht ↦ by
      have hrt := hr_id ⟨ht.1, ht.2.trans (by linarith)⟩
      simp only [x, y, ite_eq_left_iff.mpr fun n ↦ (n (hrt ▸ ht.2.le)).elim, hrt, and_self],
    by dsimp only [x]; rw [hr_id ⟨by linarith, by linarith⟩,
      ite_eq_left_iff.mpr fun n ↦ (n le_rfl).elim],
    by dsimp only [y]; rw [hr_id ⟨by linarith, by linarith⟩,
      ite_eq_left_iff.mpr fun n ↦ (n le_rfl).elim, hy_half],
    fun t ht ↦ by dsimp only [y]; rw [hr_id ⟨by linarith [ht.1], ht.2⟩,
      ite_eq_right_iff.mpr fun n ↦ (not_le.mpr ht.1 n).elim]⟩
  · let k : ℤ := ⌊t / T⌋; let s : ℝ := r t
    have hs_mem : s ∈ Set.Ico 0 T := by
      have hd := And.intro (sub_nonneg.mpr (Int.floor_le (t / T)))
        (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (t / T)))
      have heq : s = T * (t / T - k) := by dsimp only [s, r, k]; field_simp [hT.ne']
      exact ⟨heq ▸ mul_nonneg hT.le hd.1, heq ▸ (mul_lt_iff_lt_one_right hT).mpr hd.2⟩
    obtain ⟨hdx, hdy⟩ := hode_Ico s hs_mem
    have hsx : (fun u ↦ x (u - (k : ℝ) * T)) = x :=
      funext fun u ↦ by dsimp only [x]; rw [hr_sub_int]
    have hsy : (fun u ↦ y (u - (k : ℝ) * T)) = y :=
      funext fun u ↦ by dsimp only [y]; rw [hr_sub_int]
    have hxs : x s = x t := by dsimp only [s, x]; rw [hr_id hs_mem]
    have hys : y s = y t := by dsimp only [s, y]; rw [hr_id hs_mem]
    exact ⟨by simpa only [Function.comp_def, hsx, mul_one, hys] using
        hdx.comp t ((hasDerivAt_id' t).sub_const ((k : ℝ) * T)),
      by simpa only [Function.comp_def, hsy, mul_one, hxs] using
        hdy.comp t ((hasDerivAt_id' t).sub_const ((k : ℝ) * T))⟩

/-- Existence of a periodic separable Hamiltonian orbit with initial state `(xOfU f p, 0)`,
minimal positive period `periodMap f g p`, and first-quadrant sign control (`main.tex:524-547`).
-/
theorem exists_isSepHamSol_periodMap {f g : ℝ → ℝ}
    (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop) {p : ℝ} (hp : 0 < p) :
    ∃ x y : ℝ → ℝ,
      IsSepHamSol f g Set.univ x y ∧ x 0 = xOfU f p ∧ y 0 = 0 ∧
        IsLeast {q : ℝ | 0 < q ∧ Function.Periodic (fun t ↦ (x t, y t)) q} (periodMap f g p) ∧
        (∀ t ∈ Set.Ico 0 (periodMap f g p / 4), 0 ≤ y t ∧ 0 < x t) ∧
        (∀ t ∈ Set.Ioo 0 (periodMap f g p / 2), 0 < y t) ∧ x (periodMap f g p / 4) = 0 := by
  let T := periodMap f g p; have hT_pos := periodMap_pos hf hf_cont hF_top hg hg_cont hG_top hp
  let T₁ := ∫ y in (0 : ℝ)..yOfV g (p / Real.sqrt 2),
    1 / (2 * f (xOfU f (Real.sqrt (p ^ 2 - 2 * hamPotential g y))))
  let T₂ := ∫ x in (0 : ℝ)..xOfU f (p / Real.sqrt 2),
    1 / g (yOfV g (Real.sqrt (p ^ 2 - 4 * hamPotential f x)))
  have hqtr_eq : T / 4 = T₁ + T₂ := by
    have h := periodMap_eq_four_mul_sum hf hf_cont hF_top hg hg_cont hG_top hp; linarith
  obtain ⟨hg', hg_c, hG', hf', hf_c, hF'⟩ := dual_hyps hf hf_cont hF_top hg hg_cont hG_top
  obtain ⟨hT₁_pos, a₁, b₁, ha₁, hb₁, x₁, y₁, hode₁, hx₁0, hy₁0, hx₁T₁, hy₁T₁, hpos₁, hy_pos₁⟩ :=
    quarter_seg1_existence hf hf_cont hF_top hg hg_cont hG_top hp
  have hT2_eq : T₂ = ∫ x in (0 : ℝ)..yOfV (fun z ↦ 2 * f z) (p / Real.sqrt 2),
      1 / (2 * (g (xOfU (fun z ↦ g z / 2)
        (Real.sqrt (p ^ 2 - 2 * hamPotential (fun z ↦ 2 * f z) x))) / 2)) := by
    dsimp only [T₂]; rw [yOfV_two_mul_eq_xOfU]
    exact intervalIntegral.integral_congr fun x _ ↦ (dual_piece2_eq f g p x).symm
  obtain ⟨hT₂_pos, a₂, b₂, ha₂, hb₂, y₂d, x₂d, hode₂, _, hx₂d0,
      hy₂dT₂, hx₂dT₂, hpos₂, hx_pos₂⟩ := quarter_seg1_existence hg' hg_c hG' hf' hf_c hF' hp
  rw [← hT2_eq] at hT₂_pos hb₂ hy₂dT₂ hx₂dT₂ hpos₂ hx_pos₂
  let x₂ : ℝ → ℝ := fun t ↦ x₂d (T / 4 - t); let y₂ : ℝ → ℝ := fun t ↦ y₂d (T / 4 - t)
  let x_q : ℝ → ℝ := fun t ↦ if t ≤ T₁ then x₁ t else x₂ t
  let y_q : ℝ → ℝ := fun t ↦ if t ≤ T₁ then y₁ t else y₂ t
  have hode_q : ∀ t ∈ Set.Ioo a₁ (T / 4 - a₂),
      HasDerivAt x_q (-g (y_q t)) t ∧ HasDerivAt y_q (2 * f (x_q t)) t :=
    hasDerivAt_piecewise_open (a := a₁) (a₂ := T / 4 - b₂) (b₁ := b₁)
      (b := T / 4 - a₂) (c := T₁) (f := f) (g := g) (ha₁.trans hT₁_pos) (by linarith) hb₁
      (by linarith) hode₁ (fun t ht ↦ by
        obtain ⟨hy_d, hx_d⟩ := hode₂ (T / 4 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        exact ⟨hasDerivAt_comp_sub (by simpa only [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
          using hx_d), by simpa only [neg_neg] using hasDerivAt_comp_sub hy_d⟩)
      (by dsimp only [x₂]; rw [show T / 4 - T₁ = T₂ by linarith,
        hx₂dT₂, yOfV_two_mul_eq_xOfU, hx₁T₁])
      (by dsimp only [y₂]; rw [show T / 4 - T₁ = T₂ by linarith, hy₂dT₂, ← yOfV_eq_xOfU, hy₁T₁])
  have hxq0 : x_q 0 = xOfU f p := by
    dsimp only [x_q]; rw [ite_eq_left_iff.mpr fun hn ↦ (hn hT₁_pos.le).elim, hx₁0]
  have hyq0 : y_q 0 = 0 := by
    dsimp only [y_q]; rw [ite_eq_left_iff.mpr fun hn ↦ (hn hT₁_pos.le).elim, hy₁0]
  have hxq_qtr : x_q (T / 4) = 0 := by
    dsimp only [x_q, x₂]; rw [ite_eq_right_iff.mpr fun hn ↦ by linarith, sub_self, hx₂d0]
  obtain ⟨x_h, y_h, hode_h, hxh0, hyh0, hxh_half, hyh_half, hh_qtr, hh_refl⟩ :=
    half_extend_quarter hf ha₁ (by linarith) hT_pos hxq_qtr hode_q
  obtain ⟨x, y, hsol, hper, hxy_half, hx_half_eq, _, hy_refl⟩ :=
    periodic_extend_half hg ha₁ hT_pos (by rw [hyh0, hyq0]) (by rw [hyh_half, hyq0]) hode_h
  have hy_q_pos : ∀ t ∈ Set.Ioc 0 (T / 4), 0 < y_q t := fun t ht ↦ by
    by_cases ht1 : t ≤ T₁
    · simp only [y_q, ite_eq_left_iff.mpr fun hn ↦ (hn ht1).elim]; exact hy_pos₁ t ⟨ht.1, ht1⟩
    · simp only [y_q, ite_eq_right_iff.mpr fun hn ↦ (ht1 hn).elim]
      exact (hpos₂ (T / 4 - t) ⟨by linarith [ht.2], by linarith [not_le.mp ht1]⟩).2
  have hhalf_pos : ∀ t ∈ Set.Ioo 0 (T / 2), 0 < y t := fun t ht ↦ by
    rw [(hxy_half t ⟨ht.1.le, ht.2⟩).2]
    rcases le_or_gt t (T / 4) with hle | hgt
    · rw [(hh_qtr t ⟨ht.1.le, hle⟩).2]; exact hy_q_pos t ⟨ht.1, hle⟩
    · rw [hh_refl t ⟨hgt, ht.2⟩]; exact hy_q_pos (T / 2 - t) ⟨by linarith [ht.2], by linarith⟩
  refine ⟨x, y, hsol, by rw [(hxy_half 0 ⟨le_rfl, half_pos hT_pos⟩).1, hxh0, hxq0],
    by rw [(hxy_half 0 ⟨le_rfl, half_pos hT_pos⟩).2, hyh0, hyq0],
    ⟨⟨hT_pos, hper⟩, fun q ⟨hq_pos, hq_per⟩ ↦ by
      by_contra hlt; push Not at hlt
      have hyq : y q = 0 := by
        have h := congrArg Prod.snd (hq_per 0); dsimp only at h
        rwa [zero_add, (hxy_half 0 ⟨le_rfl, half_pos hT_pos⟩).2, hyh0, hyq0] at h
      rcases lt_trichotomy q (T / 2) with hq1 | rfl | hq2
      · exact (hhalf_pos q ⟨hq_pos, hq1⟩).ne' hyq
      · have h0 := congrArg Prod.fst (hq_per 0); dsimp only at h0
        rw [zero_add, (hxy_half 0 ⟨le_rfl, half_pos hT_pos⟩).1, hxh0, hxq0,
          hx_half_eq, hxh_half, hxq0] at h0
        linarith [(xOfU_pos_iff hf hf_cont hF_top p).mpr hp]
      · have hsub := hhalf_pos (T - q) ⟨by linarith, by linarith⟩
        rw [hy_refl q ⟨hq2, hlt⟩] at hyq
        rw [(hxy_half (T - q) ⟨by linarith, by linarith⟩).2] at hsub; linarith⟩,
    fun t ht ↦ by
      obtain ⟨hxt, hyt⟩ := hxy_half t ⟨ht.1, ht.2.trans (by linarith)⟩
      rw [hxt, (hh_qtr t (Set.Ico_subset_Icc_self ht)).1, hyt,
        (hh_qtr t (Set.Ico_subset_Icc_self ht)).2]
      by_cases ht1 : t ≤ T₁
      · simp only [x_q, y_q, ite_eq_left_iff.mpr fun hn ↦ (hn ht1).elim]; exact hpos₁ t ⟨ht.1, ht1⟩
      · simp only [x_q, y_q, ite_eq_right_iff.mpr fun hn ↦ (ht1 hn).elim]
        have hs : T / 4 - t ∈ Set.Ioc 0 T₂ := ⟨by linarith [ht.2], by linarith [not_le.mp ht1]⟩
        exact ⟨(hpos₂ (T / 4 - t) (Set.Ioc_subset_Icc_self hs)).2.le, hx_pos₂ (T / 4 - t) hs⟩,
    hhalf_pos, by rw [(hxy_half (T / 4) ⟨by linarith, by linarith⟩).1,
      (hh_qtr (T / 4) ⟨by linarith, le_rfl⟩).1, hxq_qtr]⟩

/-- Any separable Hamiltonian solution `(x, y)` starting at `(x 0, 0)` with `0 < x 0` has minimal
positive period `periodMap f g (uCoord f (x 0))`. -/
theorem IsSepHamSol.period_eq_periodMap {f g : ℝ → ℝ}
    (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop)
    {x y : ℝ → ℝ} (h : IsSepHamSol f g Set.univ x y) (hx0 : 0 < x 0) (hy0 : y 0 = 0) :
    IsLeast {T : ℝ | 0 < T ∧ Function.Periodic (fun t ↦ (x t, y t)) T}
      (periodMap f g (uCoord f (x 0))) := by
  have hp : 0 < uCoord f (x 0) := (uCoord_pos_iff hf hf_cont (x 0)).mpr hx0
  obtain ⟨x', y', hsol', hx'0, hy'0, hT', -⟩ :=
    exists_isSepHamSol_periodMap hf hf_cont hF_top hg hg_cont hG_top hp
  obtain ⟨hx_eq, hy_eq⟩ := IsSepHamSol.eq_of_eq_at_of_oddSignCond hf hf_cont.continuousOn hg
    hg_cont hsol' h (by rw [hx'0, xOfU_uCoord hf hf_cont (x 0)]) (by rw [hy'0, hy0])
  simpa only [hx_eq, hy_eq] using hT'

end Papers.arxiv_2207_13615

end
