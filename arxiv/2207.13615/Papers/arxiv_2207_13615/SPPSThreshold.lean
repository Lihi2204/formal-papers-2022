module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukihiko Nakata, "Period two solution for a
   class of distributed delay differential equations", arXiv:2207.13615v3 (2025-02-26),
   https://arxiv.org/abs/2207.13615v3. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2207_13615.PeriodMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Asymptotics of the Period Map and Period-2 Existence Threshold (`thm:SPPScond`)

Formalization (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) of
Section 4, Lemma 9 (`main.tex:552-558`), Theorem `\label{thm:SPPScond}` (`main.tex:562-570`), a
superlinear non-vacuity witness (`f(x) = x + x^3`, `g = id`), and an explicit `0 · ∞`
indeterminate counterexample (`thm_SPPScond_indeterminate_counterexample`, `main.tex:562-570`)
from `main.tex` (`arXiv:2207.13615v3`).
-/

public section

namespace Papers.arxiv_2207_13615

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Extended-Real Period Limit Expression -/

/-- Limiting period expression `√(2 / (a * b)) * π` on `[0, ∞] × [0, ∞]` with `1 / 0 = ∞` and
`1 / ∞ = 0` (`main.tex:555-557`). -/
@[expose] noncomputable def periodLimit (a b : EReal) : EReal :=
  if a = 0 ∨ b = 0 then ⊤
  else if a = ⊤ ∨ b = ⊤ then 0
  else ((Real.sqrt (2 / (a.toReal * b.toReal)) * Real.pi : ℝ) : EReal)

/-- Explicit defining formula for `Papers.arxiv_2207_13615.periodLimit`. -/
theorem periodLimit_def (a b : EReal) : periodLimit a b =
    if a = 0 ∨ b = 0 then ⊤ else if a = ⊤ ∨ b = ⊤ then 0
    else ((Real.sqrt (2 / (a.toReal * b.toReal)) * Real.pi : ℝ) : EReal) := rfl

/-- Evaluation of `periodLimit` when `a = 0`. -/
@[simp] theorem periodLimit_zero_left (b : EReal) : periodLimit 0 b = ⊤ := by
  simp only [periodLimit_def, true_or, ↓reduceIte]

/-- Evaluation of `periodLimit` when `b = 0`. -/
@[simp] theorem periodLimit_zero_right (a : EReal) : periodLimit a 0 = ⊤ := by
  simp only [periodLimit_def, or_true, ↓reduceIte]

/-- Evaluation of `periodLimit` when `a = ⊤` and `b ≠ 0`. -/
@[simp] theorem periodLimit_top_left {b : EReal} (hb : b ≠ 0) : periodLimit ⊤ b = 0 := by
  have h1 : ¬ ((⊤ : EReal) = 0 ∨ b = 0) := by simp [hb]
  simp only [periodLimit_def, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim, true_or, ↓reduceIte]

/-- Evaluation of `periodLimit` when `b = ⊤` and `a ≠ 0`. -/
@[simp] theorem periodLimit_top_right {a : EReal} (ha : a ≠ 0) : periodLimit a ⊤ = 0 := by
  have h1 : ¬ (a = 0 ∨ (⊤ : EReal) = 0) := by simp [ha]
  simp only [periodLimit_def, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim, or_true, ↓reduceIte]

/-- Evaluation of `periodLimit` on finite positive values `0 < a, b < ⊤`. -/
theorem periodLimit_coe {a b : EReal} (ha0 : 0 < a) (haT : a < ⊤) (hb0 : 0 < b) (hbT : b < ⊤) :
    periodLimit a b = ((Real.sqrt (2 / (a.toReal * b.toReal)) * Real.pi : ℝ) : EReal) := by
  have h1 : ¬ (a = 0 ∨ b = 0) := by simp [ha0.ne', hb0.ne']
  have h2 : ¬ (a = ⊤ ∨ b = ⊤) := by simp [haT.ne, hbT.ne]
  rw [periodLimit_def, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]

private lemma ereal_nonneg_nhdsNE {f : ℝ → ℝ} {a : EReal} (hf : OddSignCond f Set.univ)
    (ha : Tendsto (fun x ↦ (f x / x : EReal)) (𝓝[≠] 0) (𝓝 a)) : 0 ≤ a := by
  refine ge_of_tendsto ha ?_; filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < f x / x := by
    rw [show f x / x = (x * f x) / x ^ 2 by field_simp [hx]]
    exact div_pos (hf.mul_pos (Set.mem_univ x) hx) (sq_pos_of_ne_zero hx)
  exact EReal.coe_nonneg.mpr hp.le

private lemma ereal_nonneg_atTop {f : ℝ → ℝ} {A : EReal} (hf : OddSignCond f Set.univ)
    (hA : Tendsto (fun x ↦ (f x / x : EReal)) atTop (𝓝 A)) : 0 ≤ A := by
  refine ge_of_tendsto hA ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact EReal.coe_nonneg.mpr (div_pos (hf.pos_of_pos (Set.mem_univ x) hx) hx).le

private lemma toReal_pos_of_ereal {c : EReal} (hc0 : 0 < c) (hcT : c < ⊤) : 0 < c.toReal := by
  have h := hc0
  rw [← EReal.coe_toReal hcT.ne (ne_of_gt (lt_trans EReal.bot_lt_zero hc0))] at h
  exact EReal.coe_lt_coe_iff.mp h

private lemma coe_toReal_nn {c : EReal} (hc0 : 0 ≤ c) (hcT : c < ⊤) :
    ((c.toReal : ℝ) : EReal) = c :=
  EReal.coe_toReal hcT.ne (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hc0))

private lemma lt_periodLimit_of_mul_lt {a b : EReal} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (h : a * b < ((Real.pi ^ 2 / 2 : ℝ) : EReal)) : (2 : EReal) < periodLimit a b := by
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · rw [periodLimit_zero_left]; exact EReal.coe_lt_top 2
  rcases eq_or_lt_of_le hb0 with rfl | hb_pos
  · rw [periodLimit_zero_right]; exact EReal.coe_lt_top 2
  have haT : a < ⊤ := lt_of_le_of_ne le_top fun e ↦ by
    rw [e, EReal.top_mul_of_pos hb_pos] at h; exact (EReal.coe_lt_top _).not_ge h.le
  have hbT : b < ⊤ := lt_of_le_of_ne le_top fun e ↦ by
    rw [e, EReal.mul_top_of_pos ha_pos] at h; exact (EReal.coe_lt_top _).not_ge h.le
  rw [← coe_toReal_nn ha0 haT, ← coe_toReal_nn hb0 hbT, ← EReal.coe_mul,
    EReal.coe_lt_coe_iff] at h
  have ha_r := toReal_pos_of_ereal ha_pos haT; have hb_r := toReal_pos_of_ereal hb_pos hbT
  rw [periodLimit_coe ha_pos haT hb_pos hbT, show (2 : EReal) = ((2 : ℝ) : EReal) from rfl,
    EReal.coe_lt_coe_iff]
  have hdiv : (2 / Real.pi) ^ 2 < 2 / (a.toReal * b.toReal) := by
    rw [div_pow, lt_div_iff₀ (mul_pos ha_r hb_r), div_mul_eq_mul_div,
      div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)]; linarith
  have hsq := Real.sqrt_lt_sqrt (sq_nonneg _) hdiv
  rw [Real.sqrt_sq (div_nonneg zero_le_two Real.pi_pos.le)] at hsq
  calc (2 : ℝ) = (2 / Real.pi) * Real.pi := by field_simp [Real.pi_ne_zero]
    _ < Real.sqrt (2 / (a.toReal * b.toReal)) * Real.pi := mul_lt_mul_of_pos_right hsq Real.pi_pos

private lemma periodLimit_lt_of_lt_mul {a b : EReal} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (h : ((Real.pi ^ 2 / 2 : ℝ) : EReal) < a * b) : periodLimit a b < (2 : EReal) := by
  have ha_ne : a ≠ 0 := by
    rintro rfl; rw [EReal.zero_mul] at h; exact (EReal.coe_pos.mpr (by positivity)).not_ge h.le
  have hb_ne : b ≠ 0 := by
    rintro rfl; rw [mul_zero] at h; exact (EReal.coe_pos.mpr (by positivity)).not_ge h.le
  have ha_pos := lt_of_le_of_ne ha0 ha_ne.symm; have hb_pos := lt_of_le_of_ne hb0 hb_ne.symm
  rcases eq_or_lt_of_le (le_top : a ≤ ⊤) with rfl | haT
  · rw [periodLimit_top_left hb_ne]; exact EReal.coe_pos.mpr zero_lt_two
  rcases eq_or_lt_of_le (le_top : b ≤ ⊤) with rfl | hbT
  · rw [periodLimit_top_right ha_ne]; exact EReal.coe_pos.mpr zero_lt_two
  rw [← coe_toReal_nn ha0 haT, ← coe_toReal_nn hb0 hbT, ← EReal.coe_mul,
    EReal.coe_lt_coe_iff] at h
  have ha_r := toReal_pos_of_ereal ha_pos haT; have hb_r := toReal_pos_of_ereal hb_pos hbT
  rw [periodLimit_coe ha_pos haT hb_pos hbT, show (2 : EReal) = ((2 : ℝ) : EReal) from rfl,
    EReal.coe_lt_coe_iff]
  have hdiv : 2 / (a.toReal * b.toReal) < (2 / Real.pi) ^ 2 := by
    rw [div_pow, div_lt_iff₀ (mul_pos ha_r hb_r), div_mul_eq_mul_div,
      lt_div_iff₀ (sq_pos_of_pos Real.pi_pos)]; linarith
  have hsq := Real.sqrt_lt_sqrt (div_nonneg zero_le_two (mul_pos ha_r hb_r).le) hdiv
  rw [Real.sqrt_sq (div_nonneg zero_le_two Real.pi_pos.le)] at hsq
  calc Real.sqrt (2 / (a.toReal * b.toReal)) * Real.pi < (2 / Real.pi) * Real.pi :=
      mul_lt_mul_of_pos_right hsq Real.pi_pos
    _ = 2 := by field_simp [Real.pi_ne_zero]

/-! ### 2. Weighted Polar-Angle Comparison and Dual Period Identity -/

private lemma dual_hyps' {f g : ℝ → ℝ} (hf : OddSignCond f Set.univ) (hf_c : Continuous f)
    (hF : Tendsto (hamPotential f) atTop atTop) (hg : OddSignCond g Set.univ)
    (hg_c : Continuous g) (hG : Tendsto (hamPotential g) atTop atTop) :
    OddSignCond (fun z ↦ g z / 2) Set.univ ∧ Continuous (fun z ↦ g z / 2) ∧
      Tendsto (hamPotential (fun z ↦ g z / 2)) atTop atTop ∧
      OddSignCond (fun z ↦ 2 * f z) Set.univ ∧ Continuous (fun z ↦ 2 * f z) ∧
      Tendsto (hamPotential (fun z ↦ 2 * f z)) atTop atTop :=
  ⟨⟨isOpen_univ, convex_univ, Set.mem_univ 0, fun _ _ ↦ Set.mem_univ _,
    fun x _ ↦ by dsimp only; rw [hg.odd (Set.mem_univ x), neg_div],
    fun x _ hx ↦ by
      rw [show x * (g x / 2) = x * g x / 2 by ring]
      exact div_pos (hg.mul_pos (Set.mem_univ x) hx) zero_lt_two⟩, hg_c.div_const 2,
    (show hamPotential (fun z ↦ g z / 2) = fun y ↦ hamPotential g y / 2 from funext fun y ↦ by
      rw [hamPotential_def, hamPotential_def, intervalIntegral.integral_div]) ▸
      hG.atTop_div_const zero_lt_two,
    ⟨isOpen_univ, convex_univ, Set.mem_univ 0, fun _ _ ↦ Set.mem_univ _,
      fun x _ ↦ by dsimp only; rw [hf.odd (Set.mem_univ x)]; ring,
      fun x _ hx ↦ by
        rw [show x * (2 * f x) = 2 * (x * f x) by ring]
        exact mul_pos zero_lt_two (hf.mul_pos (Set.mem_univ x) hx)⟩, hf_c.const_mul 2,
    (show hamPotential (fun z ↦ 2 * f z) = fun x ↦ 2 * hamPotential f x from funext fun x ↦ by
      rw [hamPotential_def, hamPotential_def, intervalIntegral.integral_const_mul]) ▸
      hF.const_mul_atTop zero_lt_two⟩

private lemma periodMap_dual_eq (f g : ℝ → ℝ) (p : ℝ) :
    periodMap (fun z ↦ g z / 2) (fun z ↦ 2 * f z) p = periodMap f g p := by
  have hyV : ∀ u : ℝ, yOfV (fun z ↦ 2 * f z) u = xOfU f u := fun u ↦ by
    rw [yOfV_eq_xOfU]; congr 1; ext z; ring
  have htrig : ∀ θ : ℝ,
      (p * Real.cos θ / (2 * (g (xOfU (fun z ↦ g z / 2) (p * Real.cos θ)) / 2))) *
        (p * Real.sin θ / (2 * f (yOfV (fun z ↦ 2 * f z) (p * Real.sin θ)))) =
      (p * Real.cos (Real.pi / 2 - θ) / (2 * f (xOfU f (p * Real.cos (Real.pi / 2 - θ))))) *
        (p * Real.sin (Real.pi / 2 - θ) / g (yOfV g (p * Real.sin (Real.pi / 2 - θ)))) :=
    fun θ ↦ by
      rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, ← yOfV_eq_xOfU, hyV]
      simp only [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]; ring
  rw [periodMap_def, periodMap_def, intervalIntegral.integral_congr fun θ _ ↦ htrig θ]
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := Real.pi / 2)
    (fun θ ↦ (p * Real.cos θ / (2 * f (xOfU f (p * Real.cos θ)))) *
      (p * Real.sin θ / g (yOfV g (p * Real.sin θ)))) (Real.pi / 2)
  rw [sub_self, sub_zero] at hsub; rw [hsub]

private lemma tendsto_const_mul_ereal_top {φ : ℝ → ℝ} {l : Filter ℝ} {r : ℝ} (hr : 0 < r)
    (h : Tendsto (fun x ↦ (φ x / x : EReal)) l (𝓝 ⊤)) :
    Tendsto (fun x ↦ ((r * φ x : ℝ) : EReal) / (x : EReal)) l (𝓝 ⊤) := by
  rw [EReal.tendsto_nhds_top_iff_real] at h ⊢; intro M
  filter_upwards [h (M / r)] with x hx
  rw [← EReal.coe_div, EReal.coe_lt_coe_iff] at hx ⊢
  have hlt := (div_lt_iff₀' hr).mp hx; rwa [show r * (φ x / x) = r * φ x / x by ring] at hlt

private lemma tendsto_const_mul_ereal_coe {φ : ℝ → ℝ} {l : Filter ℝ} {c : EReal} {r : ℝ}
    (hc0 : 0 ≤ c) (hcT : c < ⊤) (h : Tendsto (fun x ↦ (φ x / x : EReal)) l (𝓝 c)) :
    Tendsto (fun x ↦ ((r * φ x : ℝ) : EReal) / (x : EReal)) l
      (𝓝 ((r * c.toReal : ℝ) : EReal)) := by
  have h' : Tendsto (fun x ↦ ((φ x / x : ℝ) : EReal)) l (𝓝 ((c.toReal : ℝ) : EReal)) :=
    ((coe_toReal_nn hc0 hcT).symm ▸ h).congr fun x ↦ by rw [EReal.coe_div]
  rw [EReal.tendsto_coe] at h'
  have hmul : Tendsto (fun x ↦ r * φ x / x) l (𝓝 (r * c.toReal)) :=
    (h'.const_mul r).congr fun x ↦ by ring
  exact (EReal.tendsto_coe.mpr hmul).congr fun x ↦ by rw [EReal.coe_div]

private lemma psi_hasDerivAt {f g x y : ℝ → ℝ} (hsol : IsSepHamSol f g Set.univ x y)
    {c₁ c₂ t : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hx_pos : 0 < x t) :
    HasDerivAt (fun s ↦ Real.arctan (Real.sqrt c₂ * y s / (Real.sqrt (2 * c₁) * x s)))
      (Real.sqrt (2 * c₁ * c₂) * (2 * x t * f (x t) + y t * g (y t)) /
        (2 * c₁ * x t ^ 2 + c₂ * y t ^ 2)) t := by
  let α := Real.sqrt (2 * c₁); let β := Real.sqrt c₂
  have hα_ne : α ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'; have hx_ne : x t ≠ 0 := hx_pos.ne'
  have hα2 : α ^ 2 = 2 * c₁ := Real.sq_sqrt (by positivity)
  have hβ2 : β ^ 2 = c₂ := Real.sq_sqrt hc₂.le
  have hαβ : α * β = Real.sqrt (2 * c₁ * c₂) := (Real.sqrt_mul (by positivity) c₂).symm
  have hden2 : α ^ 2 * x t ^ 2 + β ^ 2 * y t ^ 2 ≠ 0 := by rw [hα2, hβ2]; positivity
  have h1d : 1 + (β * y t / (α * x t)) ^ 2 ≠ 0 := by positivity
  have hq := ((hsol.hasDerivAt_snd t).const_mul β).div
    ((hsol.hasDerivAt_fst t).const_mul α) (mul_ne_zero hα_ne hx_ne)
  refine ((Real.hasDerivAt_arctan (β * y t / (α * x t))).comp t hq).congr_deriv ?_
  calc 1 / (1 + (β * y t / (α * x t)) ^ 2) *
        ((β * (2 * f (x t)) * (α * x t) - β * y t * (α * (-g (y t)))) / (α * x t) ^ 2)
        = (α * β * (2 * x t * f (x t) + y t * g (y t))) / (α ^ 2 * x t ^ 2 + β ^ 2 * y t ^ 2) := by
          field_simp [hα_ne, hx_ne, hden2, h1d]; ring
    _ = Real.sqrt (2 * c₁ * c₂) * (2 * x t * f (x t) + y t * g (y t)) /
          (2 * c₁ * x t ^ 2 + c₂ * y t ^ 2) := by rw [hα2, hβ2, hαβ]

private lemma psi_tendsto_qtr {x y : ℝ → ℝ} (hx_cont : Continuous x) (hy_cont : Continuous y)
    {T c₁ c₂ : ℝ} (hT : 0 < T) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hx_pos : ∀ t ∈ Set.Ioo 0 (T / 4), 0 < x t) (hx_qtr : x (T / 4) = 0) (hy_qtr : 0 < y (T / 4)) :
    Tendsto (fun s ↦ Real.arctan (Real.sqrt c₂ * y s / (Real.sqrt (2 * c₁) * x s)))
      (𝓝[<] (T / 4)) (𝓝 (Real.pi / 2)) := by
  have hnh : 𝓝[<] (T / 4) ≤ 𝓝 (T / 4) := nhdsWithin_le_nhds
  have hnum := (hy_cont.continuousAt.tendsto.mono_left hnh).const_mul (Real.sqrt c₂)
  have hden_lim : Tendsto (fun s ↦ Real.sqrt (2 * c₁) * x s) (𝓝[<] (T / 4)) (𝓝 0) := by
    simpa only [hx_qtr, mul_zero] using (hx_cont.continuousAt.tendsto.mono_left hnh).const_mul _
  have hden : Tendsto (fun s ↦ Real.sqrt (2 * c₁) * x s) (𝓝[<] (T / 4)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden_lim ?_
    filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < T / 4)] with s hs
    exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (hx_pos s hs)
  exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    ((hnum.pos_mul_atTop (mul_pos (Real.sqrt_pos.mpr hc₂) hy_qtr)
      hden.inv_tendsto_nhdsGT_zero).congr fun _ ↦ rfl)

private lemma pi_div_two_sub_arctan_le {x : ℝ} (hx : 0 < x) :
    Real.pi / 2 - Real.arctan x ≤ 1 / x := by
  have h1 := Real.arctan_lt_pi_div_two x; have h0 := Real.arctan_pos.mpr hx
  have htan : Real.tan (Real.pi / 2 - Real.arctan x) = 1 / x := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, one_div,
      ← inv_div, ← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  calc Real.pi / 2 - Real.arctan x
      = Real.arctan (Real.tan (Real.pi / 2 - Real.arctan x)) :=
        (Real.arctan_tan (by linarith) (by linarith)).symm
    _ = Real.arctan (1 / x) := by rw [htan]
    _ ≤ 1 / x := Real.arctan_le_self (by positivity)

private lemma psi_le_on_Icc {f g x y : ℝ → ℝ} (hsol : IsSepHamSol f g Set.univ x y)
    {c₁ c₂ u v : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (huv : u ≤ v)
    (hx_pos : ∀ t ∈ Set.Icc u v, 0 < x t) (hy_nn : ∀ t ∈ Set.Icc u v, 0 ≤ y t)
    (hbd : ∀ t ∈ Set.Icc u v, f (x t) ≤ c₁ * x t ∧ g (y t) ≤ c₂ * y t) :
    Real.arctan (Real.sqrt c₂ * y v / (Real.sqrt (2 * c₁) * x v)) -
        Real.arctan (Real.sqrt c₂ * y u / (Real.sqrt (2 * c₁) * x u)) ≤
      Real.sqrt (2 * c₁ * c₂) * (v - u) := by
  have hd : ∀ t ∈ Set.Icc u v, HasDerivAt
      (fun s ↦ Real.arctan (Real.sqrt c₂ * y s / (Real.sqrt (2 * c₁) * x s))) _ t :=
    fun t ht ↦ psi_hasDerivAt hsol hc₁ hc₂ (hx_pos t ht)
  refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc u v)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_) u ⟨le_rfl, huv⟩ v ⟨huv, le_rfl⟩ huv
  have hi := interior_subset ht
  have hdp : 0 < 2 * c₁ * x t ^ 2 + c₂ * y t ^ 2 := by have := hx_pos t hi; positivity
  rw [(hd t hi).deriv, div_le_iff₀ hdp]
  have h1 := mul_le_mul_of_nonneg_left (hbd t hi).1 (by linarith [hx_pos t hi] : 0 ≤ 2 * x t)
  have h2 := mul_le_mul_of_nonneg_left (hbd t hi).2 (hy_nn t hi)
  exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.sqrt_nonneg _)

private lemma le_psi_on_Icc {f g x y : ℝ → ℝ} (hsol : IsSepHamSol f g Set.univ x y)
    {c₁ c₂ u v : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (huv : u ≤ v)
    (hx_pos : ∀ t ∈ Set.Icc u v, 0 < x t) (hy_nn : ∀ t ∈ Set.Icc u v, 0 ≤ y t)
    (hbd : ∀ t ∈ Set.Icc u v, c₁ * x t ≤ f (x t) ∧ c₂ * y t ≤ g (y t)) :
    Real.sqrt (2 * c₁ * c₂) * (v - u) ≤
      Real.arctan (Real.sqrt c₂ * y v / (Real.sqrt (2 * c₁) * x v)) -
        Real.arctan (Real.sqrt c₂ * y u / (Real.sqrt (2 * c₁) * x u)) := by
  have hd : ∀ t ∈ Set.Icc u v, HasDerivAt
      (fun s ↦ Real.arctan (Real.sqrt c₂ * y s / (Real.sqrt (2 * c₁) * x s))) _ t :=
    fun t ht ↦ psi_hasDerivAt hsol hc₁ hc₂ (hx_pos t ht)
  refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc u v)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_) u ⟨le_rfl, huv⟩ v ⟨huv, le_rfl⟩ huv
  have hi := interior_subset ht
  have hdp : 0 < 2 * c₁ * x t ^ 2 + c₂ * y t ^ 2 := by have := hx_pos t hi; positivity
  rw [(hd t hi).deriv, le_div_iff₀ hdp]
  have h1 := mul_le_mul_of_nonneg_left (hbd t hi).1 (by linarith [hx_pos t hi] : 0 ≤ 2 * x t)
  have h2 := mul_le_mul_of_nonneg_left (hbd t hi).2 (hy_nn t hi)
  exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.sqrt_nonneg _)

private lemma sqrt_two_div_mul_pi_eq {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Real.sqrt (2 / (c₁ * c₂)) * Real.pi = 2 * Real.pi / Real.sqrt (2 * c₁ * c₂) := by
  have hsq_pos : 0 < Real.sqrt (2 * c₁ * c₂) := Real.sqrt_pos.mpr (by positivity)
  have h1 : Real.sqrt (2 / (c₁ * c₂)) * Real.sqrt (2 * c₁ * c₂) = 2 := by
    rw [← Real.sqrt_mul (by positivity),
      show (2 / (c₁ * c₂)) * (2 * c₁ * c₂) = 2 ^ 2 by field_simp [hc₁.ne', hc₂.ne'],
      Real.sqrt_sq zero_le_two]
  field_simp [hsq_pos.ne']; linarith

private lemma quarter_orbit_bounds {f g : ℝ → ℝ}
    (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop) {p : ℝ} (hp : 0 < p) :
    let T := periodMap f g p
    ∃ x y : ℝ → ℝ, IsSepHamSol f g Set.univ x y ∧ x 0 = xOfU f p ∧ y 0 = 0 ∧
      x (T / 4) = 0 ∧ 0 < y (T / 4) ∧ StrictAntiOn x (Set.Icc 0 (T / 4)) ∧
      StrictMonoOn y (Set.Icc 0 (T / 4)) ∧
      (∀ t ∈ Set.Ico 0 (T / 4), 0 ≤ y t ∧ 0 < x t) ∧
      (∀ t ∈ Set.Icc 0 (T / 4), x t ≤ xOfU f p ∧ y t ≤ yOfV g p) ∧
      (∀ t : ℝ, hamPotential g (y t) + 2 * hamPotential f (x t) = p ^ 2 / 2) := by
  intro T
  obtain ⟨x, y, hsol, hx0, hy0, _, hqtr_pos, hhalf_pos, hxqtr⟩ :=
    exists_isSepHamSol_periodMap hf hf_cont hF_top hg hg_cont hG_top hp
  have hT_pos := periodMap_pos hf hf_cont hF_top hg hg_cont hG_top hp
  have hy_qtr : 0 < y (T / 4) := hhalf_pos (T / 4) ⟨by positivity, by linarith⟩
  have hE : ∀ t : ℝ, hamPotential g (y t) + 2 * hamPotential f (x t) = p ^ 2 / 2 := fun t ↦ by
    have heq := (hamSepEnergy_eq_const isOpen_univ convex_univ (Set.mem_univ 0)
      hf_cont.continuousOn hg_cont hsol t).trans (hamSepEnergy_eq_const isOpen_univ convex_univ
      (Set.mem_univ 0) hf_cont.continuousOn hg_cont hsol 0).symm
    rw [hamSepEnergy_def, hamSepEnergy_def, hy0, hx0, hamPotential_zero, zero_add,
      two_mul_hamPotential_xOfU hf hf_cont hF_top p] at heq; exact heq
  have hx_anti : StrictAntiOn x (Set.Icc 0 (T / 4)) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 (T / 4)) hsol.continuous_fst.continuousOn fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hsol.hasDerivAt_fst t).deriv]
      exact neg_lt_zero.mpr
        (hg.pos_of_pos (Set.mem_univ _) (hhalf_pos t ⟨ht.1, ht.2.trans (by linarith)⟩))
  have hy_mono : StrictMonoOn y (Set.Icc 0 (T / 4)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 (T / 4)) hsol.continuous_snd.continuousOn fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hsol.hasDerivAt_snd t).deriv]
      exact mul_pos zero_lt_two (hf.pos_of_pos (Set.mem_univ _) (hqtr_pos t ⟨ht.1.le, ht.2⟩).2)
  refine ⟨x, y, hsol, hx0, hy0, hxqtr, hy_qtr, hx_anti, hy_mono, hqtr_pos, fun t ht ↦ ?_, hE⟩
  have hy_qtr_val : y (T / 4) = yOfV g p := by
    have hEt := hE (T / 4)
    rw [hxqtr, hamPotential_zero, mul_zero, add_zero,
      ← hamPotential_yOfV hg hg_cont hG_top p] at hEt
    exact hamPotential_injOn_nonneg hg hg_cont.continuousOn ⟨Set.mem_univ _, hy_qtr.le⟩
      ⟨Set.mem_univ _, ((yOfV_pos_iff hg hg_cont hG_top p).mpr hp).le⟩ hEt
  exact ⟨hx0 ▸ hx_anti.antitoneOn ⟨le_rfl, by positivity⟩ ht ht.1,
    hy_qtr_val ▸ hy_mono.monotoneOn ht ⟨by positivity, le_rfl⟩ ht.2⟩

private lemma periodMap_ge_of_le_on {f g : ℝ → ℝ}
    (hf : OddSignCond f Set.univ) (hf_c : Continuous f) (hF : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_c : Continuous g) (hG : Tendsto (hamPotential g) atTop atTop)
    {p c₁ c₂ : ℝ} (hp : 0 < p) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hf_le : ∀ ξ ∈ Set.Ioc 0 (xOfU f p), f ξ ≤ c₁ * ξ)
    (hg_le : ∀ η ∈ Set.Ioc 0 (yOfV g p), g η ≤ c₂ * η) :
    Real.sqrt (2 / (c₁ * c₂)) * Real.pi ≤ periodMap f g p := by
  obtain ⟨x, y, hsol, _, hy0, hxqtr, hyqtr, _, _, hpos, hle, _⟩ :=
    quarter_orbit_bounds hf hf_c hF hg hg_c hG hp
  have hT := periodMap_pos hf hf_c hF hg hg_c hG hp
  have hpi2 : Real.pi / 2 ≤ Real.sqrt (2 * c₁ * c₂) * (periodMap f g p / 4) := by
    refine le_of_tendsto (psi_tendsto_qtr hsol.continuous_fst hsol.continuous_snd hT hc₁ hc₂
      (fun t ht ↦ (hpos t ⟨ht.1.le, ht.2⟩).2) hxqtr hyqtr) ?_
    filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < periodMap f g p / 4)] with v hv
    have hmv := psi_le_on_Icc hsol hc₁ hc₂ hv.1.le
      (fun t ht ↦ (hpos t ⟨ht.1, ht.2.trans_lt hv.2⟩).2)
      (fun t ht ↦ (hpos t ⟨ht.1, ht.2.trans_lt hv.2⟩).1)
      (fun t ht ↦ by
        have hi : t ∈ Set.Ico 0 (periodMap f g p / 4) := ⟨ht.1, ht.2.trans_lt hv.2⟩
        refine ⟨hf_le (x t) ⟨(hpos t hi).2, (hle t (Set.Ico_subset_Icc_self hi)).1⟩, ?_⟩
        rcases eq_or_lt_of_le (hpos t hi).1 with he | hp'
        · rw [← he, hg.map_zero, mul_zero]
        · exact hg_le (y t) ⟨hp', (hle t (Set.Ico_subset_Icc_self hi)).2⟩)
    rw [hy0, mul_zero, zero_div, Real.arctan_zero, sub_zero] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left (by linarith [hv.2]) (Real.sqrt_nonneg _))
  rw [sqrt_two_div_mul_pi_eq hc₁ hc₂, div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]; linarith

private lemma periodMap_le_of_ge_on {f g : ℝ → ℝ}
    (hf : OddSignCond f Set.univ) (hf_c : Continuous f) (hF : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_c : Continuous g) (hG : Tendsto (hamPotential g) atTop atTop)
    {p c₁ c₂ : ℝ} (hp : 0 < p) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hf_ge : ∀ ξ ∈ Set.Ioc 0 (xOfU f p), c₁ * ξ ≤ f ξ)
    (hg_ge : ∀ η ∈ Set.Ioc 0 (yOfV g p), c₂ * η ≤ g η) :
    periodMap f g p ≤ Real.sqrt (2 / (c₁ * c₂)) * Real.pi := by
  obtain ⟨x, y, hsol, _, hy0, hxqtr, _, _, _, hpos, hle, _⟩ :=
    quarter_orbit_bounds hf hf_c hF hg hg_c hG hp
  have hT := periodMap_pos hf hf_c hF hg hg_c hG hp
  have hlim : Tendsto (fun v : ℝ ↦ Real.sqrt (2 * c₁ * c₂) * v)
      (𝓝[<] (periodMap f g p / 4)) (𝓝 (Real.sqrt (2 * c₁ * c₂) * (periodMap f g p / 4))) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hpi2 : Real.sqrt (2 * c₁ * c₂) * (periodMap f g p / 4) ≤ Real.pi / 2 := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < periodMap f g p / 4)] with v hv
    have hmv := le_psi_on_Icc hsol hc₁ hc₂ hv.1.le
      (fun t ht ↦ (hpos t ⟨ht.1, ht.2.trans_lt hv.2⟩).2)
      (fun t ht ↦ (hpos t ⟨ht.1, ht.2.trans_lt hv.2⟩).1)
      (fun t ht ↦ by
        have hi : t ∈ Set.Ico 0 (periodMap f g p / 4) := ⟨ht.1, ht.2.trans_lt hv.2⟩
        refine ⟨hf_ge (x t) ⟨(hpos t hi).2, (hle t (Set.Ico_subset_Icc_self hi)).1⟩, ?_⟩
        rcases eq_or_lt_of_le (hpos t hi).1 with he | hp'
        · rw [← he, hg.map_zero, mul_zero]
        · exact hg_ge (y t) ⟨hp', (hle t (Set.Ico_subset_Icc_self hi)).2⟩)
    rw [hy0, mul_zero, zero_div, Real.arctan_zero, sub_zero, sub_zero] at hmv
    exact hmv.trans (Real.arctan_lt_pi_div_two _).le
  rw [sqrt_two_div_mul_pi_eq hc₁ hc₂, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]; linarith

/-! ### 3. Asymptotics of the Period Map (Section 4, Lemma 9, `main.tex:552-558`) -/

private lemma eventually_Ioc_le_nhdsNE {f : ℝ → ℝ} {a : EReal} {c : ℝ}
    (ha : Tendsto (fun x ↦ (f x / x : EReal)) (𝓝[≠] 0) (𝓝 a)) (hca : a < (c : EReal)) :
    ∃ δ > 0, ∀ ξ ∈ Set.Ioo 0 δ, f ξ ≤ c * ξ := by
  obtain ⟨δ, hδ, hδp⟩ := Metric.mem_nhdsWithin_iff.mp (ha (Iio_mem_nhds hca))
  refine ⟨δ, hδ, fun ξ hξ ↦ ?_⟩
  have hlt : (f ξ / ξ : EReal) < (c : EReal) :=
    hδp ⟨by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hξ.1] using hξ.2,
      hξ.1.ne'⟩
  rw [← EReal.coe_div, EReal.coe_lt_coe_iff] at hlt; exact ((div_lt_iff₀ hξ.1).mp hlt).le

private lemma eventually_Ioc_ge_nhdsNE {f : ℝ → ℝ} {a : EReal} {c : ℝ}
    (ha : Tendsto (fun x ↦ (f x / x : EReal)) (𝓝[≠] 0) (𝓝 a)) (hca : (c : EReal) < a) :
    ∃ δ > 0, ∀ ξ ∈ Set.Ioo 0 δ, c * ξ ≤ f ξ := by
  obtain ⟨δ, hδ, hδp⟩ := Metric.mem_nhdsWithin_iff.mp (ha (Ioi_mem_nhds hca))
  refine ⟨δ, hδ, fun ξ hξ ↦ ?_⟩
  have hlt : (c : EReal) < (f ξ / ξ : EReal) :=
    hδp ⟨by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hξ.1] using hξ.2,
      hξ.1.ne'⟩
  rw [← EReal.coe_div, EReal.coe_lt_coe_iff] at hlt; exact ((lt_div_iff₀ hξ.1).mp hlt).le

private lemma tendsto_periodLimit_of_cases {l : Filter ℝ} {f g : ℝ → ℝ} {a b : EReal}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hz : (a = 0 ∨ b = 0) → Tendsto (periodMap f g) l atTop)
    (ht : (a = ⊤ ∨ b = ⊤) → Tendsto (periodMap f g) l (𝓝 0))
    (hf : (0 < a ∧ a < ⊤) → (0 < b ∧ b < ⊤) →
      Tendsto (periodMap f g) l (𝓝 (Real.sqrt (2 / (a.toReal * b.toReal)) * Real.pi))) :
    Tendsto (fun p ↦ (periodMap f g p : EReal)) l (𝓝 (periodLimit a b)) := by
  rcases eq_or_lt_of_le ha0 with rfl | ha_p
  · rw [periodLimit_zero_left]; exact EReal.tendsto_coe_atTop.comp (hz (Or.inl rfl))
  rcases eq_or_lt_of_le hb0 with rfl | hb_p
  · rw [periodLimit_zero_right]; exact EReal.tendsto_coe_atTop.comp (hz (Or.inr rfl))
  rcases eq_or_lt_of_le (le_top : a ≤ ⊤) with rfl | ha_t
  · rw [periodLimit_top_left hb_p.ne']; exact EReal.tendsto_coe.mpr (ht (Or.inl rfl))
  rcases eq_or_lt_of_le (le_top : b ≤ ⊤) with rfl | hb_t
  · rw [periodLimit_top_right ha_p.ne']; exact EReal.tendsto_coe.mpr (ht (Or.inr rfl))
  rw [periodLimit_coe ha_p ha_t hb_p hb_t]
  exact EReal.tendsto_coe.mpr (hf ⟨ha_p, ha_t⟩ ⟨hb_p, hb_t⟩)

private lemma xOfU_tendsto_zero {f : ℝ → ℝ} (hf : OddSignCond f Set.univ) (hf_c : Continuous f)
    (hF : Tendsto (hamPotential f) atTop atTop) : Tendsto (xOfU f) (𝓝[>] 0) (𝓝 0) := by
  simpa only [xOfU_zero hf hf_c] using (continuous_xOfU hf hf_c hF).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)

private lemma yOfV_tendsto_zero {g : ℝ → ℝ} (hg : OddSignCond g Set.univ) (hg_c : Continuous g)
    (hG : Tendsto (hamPotential g) atTop atTop) : Tendsto (yOfV g) (𝓝[>] 0) (𝓝 0) := by
  simpa only [yOfV_zero hg hg_c] using (continuous_yOfV hg hg_c hG).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)

private lemma nhdsGT_zero_ge_of_lt {f g : ℝ → ℝ} {a b : EReal} {c₁ c₂ : ℝ}
    (hf : OddSignCond f Set.univ) (hf_c : Continuous f) (hF : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_c : Continuous g) (hG : Tendsto (hamPotential g) atTop atTop)
    (ha_lim : Tendsto (fun x ↦ (f x / x : EReal)) (𝓝[≠] 0) (𝓝 a))
    (hb_lim : Tendsto (fun y ↦ (g y / y : EReal)) (𝓝[≠] 0) (𝓝 b))
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (ha : a < (c₁ : EReal)) (hb : b < (c₂ : EReal)) :
    ∀ᶠ p in 𝓝[>] 0, Real.sqrt (2 / (c₁ * c₂)) * Real.pi ≤ periodMap f g p := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := eventually_Ioc_le_nhdsNE ha_lim ha
  obtain ⟨δ₂, hδ₂, h₂⟩ := eventually_Ioc_le_nhdsNE hb_lim hb
  filter_upwards [self_mem_nhdsWithin, (xOfU_tendsto_zero hf hf_c hF) (Iio_mem_nhds hδ₁),
    (yOfV_tendsto_zero hg hg_c hG) (Iio_mem_nhds hδ₂)] with p hp hxp hyp
  exact periodMap_ge_of_le_on hf hf_c hF hg hg_c hG hp hc₁ hc₂
    (fun ξ hξ ↦ h₁ ξ ⟨hξ.1, hξ.2.trans_lt hxp⟩) (fun η hη ↦ h₂ η ⟨hη.1, hη.2.trans_lt hyp⟩)

private lemma nhdsGT_zero_le_of_gt {f g : ℝ → ℝ} {a b : EReal} {c₁ c₂ : ℝ}
    (hf : OddSignCond f Set.univ) (hf_c : Continuous f) (hF : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_c : Continuous g) (hG : Tendsto (hamPotential g) atTop atTop)
    (ha_lim : Tendsto (fun x ↦ (f x / x : EReal)) (𝓝[≠] 0) (𝓝 a))
    (hb_lim : Tendsto (fun y ↦ (g y / y : EReal)) (𝓝[≠] 0) (𝓝 b))
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (ha : (c₁ : EReal) < a) (hb : (c₂ : EReal) < b) :
    ∀ᶠ p in 𝓝[>] 0, periodMap f g p ≤ Real.sqrt (2 / (c₁ * c₂)) * Real.pi := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := eventually_Ioc_ge_nhdsNE ha_lim ha
  obtain ⟨δ₂, hδ₂, h₂⟩ := eventually_Ioc_ge_nhdsNE hb_lim hb
  filter_upwards [self_mem_nhdsWithin, (xOfU_tendsto_zero hf hf_c hF) (Iio_mem_nhds hδ₁),
    (yOfV_tendsto_zero hg hg_c hG) (Iio_mem_nhds hδ₂)] with p hp hxp hyp
  exact periodMap_le_of_ge_on hf hf_c hF hg hg_c hG hp hc₁ hc₂
    (fun ξ hξ ↦ h₁ ξ ⟨hξ.1, hξ.2.trans_lt hxp⟩) (fun η hη ↦ h₂ η ⟨hη.1, hη.2.trans_lt hyp⟩)

private lemma sqrt_two_div_pi_sq {c₂ r : ℝ} (hc₂ : 0 < c₂) (hr : 0 < r) :
    Real.sqrt (2 / ((2 * Real.pi ^ 2 / (c₂ * r ^ 2)) * c₂)) * Real.pi = r := by
  rw [show 2 / ((2 * Real.pi ^ 2 / (c₂ * r ^ 2)) * c₂) = (r / Real.pi) ^ 2 by
    field_simp [Real.pi_ne_zero, hc₂.ne'], Real.sqrt_sq (div_nonneg hr.le Real.pi_pos.le)]
  field_simp [Real.pi_ne_zero]

private lemma pos_ereal_lt_exists {b : EReal} (hb : 0 < b) : ∃ c : ℝ, 0 < c ∧ (c : EReal) < b := by
  rcases eq_or_lt_of_le (le_top : b ≤ ⊤) with rfl | hbT
  · exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
  · exact ⟨b.toReal / 2, half_pos (toReal_pos_of_ereal hb hbT),
      (EReal.coe_lt_coe_iff.mpr (by linarith [toReal_pos_of_ereal hb hbT])).trans_eq
        (coe_toReal_nn hb.le hbT)⟩

private lemma dist_pair_add_sub (a b : ℝ) {η η₀ : ℝ} (hη : 0 < η) (hle : η ≤ η₀ / 2) :
    dist (a + η, b + η) (a, b) < η₀ ∧ dist (a - η, b - η) (a, b) < η₀ := by
  refine ⟨?_, ?_⟩ <;>
  · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [add_sub_cancel_left, sub_sub_cancel_left, abs_neg, abs_of_pos hη]
    exact max_lt (by linarith) (by linarith)

private lemma nhdsGT_zero_left_zero {f g : ℝ → ℝ} {b : EReal}
    (hf : OddSignCond f Set.univ) (hf_c : Continuous f) (hF : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_c : Continuous g) (hG : Tendsto (hamPotential g) atTop atTop)
    (ha_lim : Tendsto (fun x ↦ (f x / x : EReal)) (𝓝[≠] 0) (𝓝 0))
    (hb_lim : Tendsto (fun y ↦ (g y / y : EReal)) (𝓝[≠] 0) (𝓝 b)) (hb_lt : b < ⊤) :
    Tendsto (periodMap f g) (𝓝[>] 0) atTop := by
  have hb0 := ereal_nonneg_nhdsNE hg hb_lim
  let c₂ := b.toReal + 1; have hc₂ : 0 < c₂ := by linarith [EReal.toReal_nonneg hb0]
  have hbc : b < (c₂ : EReal) := (coe_toReal_nn hb0 hb_lt).symm.trans_lt
    (EReal.coe_lt_coe_iff.mpr (by dsimp only [c₂]; linarith))
  rw [tendsto_atTop]; intro M
  let r := max M 1; have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let c₁ := 2 * Real.pi ^ 2 / (c₂ * r ^ 2); have hc₁ : 0 < c₁ := by positivity
  filter_upwards [nhdsGT_zero_ge_of_lt hf hf_c hF hg hg_c hG ha_lim hb_lim hc₁ hc₂
    (EReal.coe_pos.mpr hc₁) hbc] with p hge
  rw [sqrt_two_div_pi_sq hc₂ hr] at hge; exact (le_max_left M 1).trans hge

private lemma nhdsGT_zero_left_top {f g : ℝ → ℝ} {b : EReal}
    (hf : OddSignCond f Set.univ) (hf_c : Continuous f) (hF : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_c : Continuous g) (hG : Tendsto (hamPotential g) atTop atTop)
    (ha_lim : Tendsto (fun x ↦ (f x / x : EReal)) (𝓝[≠] 0) (𝓝 ⊤))
    (hb_lim : Tendsto (fun y ↦ (g y / y : EReal)) (𝓝[≠] 0) (𝓝 b)) (hb_pos : 0 < b) :
    Tendsto (periodMap f g) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c₂, hc₂, hc₂_lt⟩ := pos_ereal_lt_exists hb_pos
  rw [Metric.tendsto_nhds]; intro ε hε
  let c₁ := 2 * Real.pi ^ 2 / (c₂ * (ε / 2) ^ 2); have hc₁ : 0 < c₁ := by positivity
  filter_upwards [self_mem_nhdsWithin, nhdsGT_zero_le_of_gt hf hf_c hF hg hg_c hG ha_lim hb_lim
    hc₁ hc₂ (EReal.coe_lt_top c₁) hc₂_lt] with p hp hle
  rw [sqrt_two_div_pi_sq hc₂ (half_pos hε)] at hle
  rw [Real.dist_eq, sub_zero, abs_of_pos (periodMap_pos hf hf_c hF hg hg_c hG hp)]; linarith

private lemma nhdsGT_zero_finite {f g : ℝ → ℝ} {a b : EReal}
    (hf : OddSignCond f Set.univ) (hf_c : Continuous f) (hF : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_c : Continuous g) (hG : Tendsto (hamPotential g) atTop atTop)
    (ha_lim : Tendsto (fun x ↦ (f x / x : EReal)) (𝓝[≠] 0) (𝓝 a))
    (hb_lim : Tendsto (fun y ↦ (g y / y : EReal)) (𝓝[≠] 0) (𝓝 b))
    (ha0 : 0 < a) (haT : a < ⊤) (hb0 : 0 < b) (hbT : b < ⊤) :
    Tendsto (periodMap f g) (𝓝[>] 0) (𝓝 (Real.sqrt (2 / (a.toReal * b.toReal)) * Real.pi)) := by
  let a₀ := a.toReal; let b₀ := b.toReal
  have ha₀ := toReal_pos_of_ereal ha0 haT; have hb₀ := toReal_pos_of_ereal hb0 hbT
  let φ : ℝ × ℝ → ℝ := fun q ↦ Real.sqrt (2 / (q.1 * q.2)) * Real.pi
  have hφ : ContinuousAt φ (a₀, b₀) := ((continuousAt_const.div
    (continuous_fst.mul continuous_snd).continuousAt (mul_pos ha₀ hb₀).ne').sqrt.mul
      continuousAt_const)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.continuousAt_iff.mp hφ ε hε
  let η : ℝ := min (min (a₀ / 2) (b₀ / 2)) (η₀ / 2)
  have hη_pos : 0 < η := by positivity
  have hηa : η ≤ a₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hηb : η ≤ b₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη₀le : η ≤ η₀ / 2 := min_le_right _ _
  have ha_eq := coe_toReal_nn ha0.le haT; have hb_eq := coe_toReal_nn hb0.le hbT
  have hlow := nhdsGT_zero_ge_of_lt hf hf_c hF hg hg_c hG ha_lim hb_lim (by linarith) (by linarith)
    (ha_eq.symm.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith : a₀ < a₀ + η)))
    (hb_eq.symm.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith : b₀ < b₀ + η)))
  have hupp := nhdsGT_zero_le_of_gt hf hf_c hF hg hg_c hG ha_lim hb_lim (by linarith) (by linarith)
    ((EReal.coe_lt_coe_iff.mpr (by linarith : a₀ - η < a₀)).trans_eq ha_eq)
    ((EReal.coe_lt_coe_iff.mpr (by linarith : b₀ - η < b₀)).trans_eq hb_eq)
  obtain ⟨hd_u, hd_l⟩ := dist_pair_add_sub a₀ b₀ hη_pos hη₀le
  have hφ_u := hη₀ hd_u; have hφ_l := hη₀ hd_l
  dsimp only [φ] at hφ_u hφ_l; rw [Real.dist_eq, abs_lt] at hφ_u hφ_l
  filter_upwards [hlow, hupp] with p hpl hpu
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma tendsto_periodMap_dual_zero {l₁ l₂ : Filter ℝ} {f g : ℝ → ℝ} {a : EReal}
    (hf : OddSignCond f Set.univ) (hf_c : Continuous f) (hF : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_c : Continuous g) (hG : Tendsto (hamPotential g) atTop atTop)
    (ha_lim : Tendsto (fun x ↦ (f x / x : EReal)) l₁ (𝓝 a))
    (hb_lim : Tendsto (fun y ↦ (g y / y : EReal)) l₁ (𝓝 0)) (ha0 : 0 ≤ a) (ha_lt : a < ⊤)
    (hl : ∀ {f' g' : ℝ → ℝ} {b' : EReal}, OddSignCond f' Set.univ → Continuous f' →
      Tendsto (hamPotential f') atTop atTop → OddSignCond g' Set.univ → Continuous g' →
      Tendsto (hamPotential g') atTop atTop →
      Tendsto (fun x ↦ (f' x / x : EReal)) l₁ (𝓝 0) →
      Tendsto (fun y ↦ (g' y / y : EReal)) l₁ (𝓝 b') → b' < ⊤ →
      Tendsto (periodMap f' g') l₂ atTop) :
    Tendsto (periodMap f g) l₂ atTop := by
  obtain ⟨hg', hg'_c, hG', hf', hf'_c, hF'⟩ := dual_hyps' hf hf_c hF hg hg_c hG
  have hgb : Tendsto (fun y ↦ ((g y / 2 : ℝ) : EReal) / (y : EReal)) l₁ (𝓝 0) := by
    have h0 := tendsto_const_mul_ereal_coe (r := 1 / 2) le_rfl (EReal.coe_lt_top 0) hb_lim
    rw [EReal.toReal_zero, mul_zero, EReal.coe_zero] at h0
    exact h0.congr fun y ↦ by rw [← EReal.coe_div, ← EReal.coe_div]; congr 1; ring
  exact (hl hg' hg'_c hG' hf' hf'_c hF' hgb
    (tendsto_const_mul_ereal_coe (r := 2) ha0 ha_lt ha_lim)
    (EReal.coe_lt_top _)).congr (periodMap_dual_eq f g)

private lemma tendsto_periodMap_dual_top {l₁ l₂ : Filter ℝ} {f g : ℝ → ℝ} {a : EReal}
    (hf : OddSignCond f Set.univ) (hf_c : Continuous f) (hF : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_c : Continuous g) (hG : Tendsto (hamPotential g) atTop atTop)
    (ha_lim : Tendsto (fun x ↦ (f x / x : EReal)) l₁ (𝓝 a))
    (hb_lim : Tendsto (fun y ↦ (g y / y : EReal)) l₁ (𝓝 ⊤)) (ha_pos : 0 < a)
    (hl : ∀ {f' g' : ℝ → ℝ} {b' : EReal}, OddSignCond f' Set.univ → Continuous f' →
      Tendsto (hamPotential f') atTop atTop → OddSignCond g' Set.univ → Continuous g' →
      Tendsto (hamPotential g') atTop atTop →
      Tendsto (fun x ↦ (f' x / x : EReal)) l₁ (𝓝 ⊤) →
      Tendsto (fun y ↦ (g' y / y : EReal)) l₁ (𝓝 b') → 0 < b' →
      Tendsto (periodMap f' g') l₂ (𝓝 0)) :
    Tendsto (periodMap f g) l₂ (𝓝 0) := by
  obtain ⟨hg', hg'_c, hG', hf', hf'_c, hF'⟩ := dual_hyps' hf hf_c hF hg hg_c hG
  have hgb : Tendsto (fun y ↦ ((g y / 2 : ℝ) : EReal) / (y : EReal)) l₁ (𝓝 ⊤) :=
    (tendsto_const_mul_ereal_top (by norm_num : (0 : ℝ) < 1 / 2) hb_lim).congr
      fun y ↦ by rw [← EReal.coe_div, ← EReal.coe_div]; congr 1; ring
  rcases eq_or_lt_of_le (le_top : a ≤ ⊤) with rfl | ha_lt
  · exact (hl hg' hg'_c hG' hf' hf'_c hF' hgb
      (tendsto_const_mul_ereal_top zero_lt_two ha_lim) EReal.zero_lt_top).congr
      (periodMap_dual_eq f g)
  · exact (hl hg' hg'_c hG' hf' hf'_c hF' hgb
      (tendsto_const_mul_ereal_coe (r := 2) ha_pos.le ha_lt ha_lim)
      (EReal.coe_pos.mpr (mul_pos zero_lt_two (toReal_pos_of_ereal ha_pos ha_lt)))).congr
      (periodMap_dual_eq f g)

/-- Section 4, Lemma 9 (first half, `main.tex:552-558`): asymptotic limit of `periodMap f g p`
as `p → 0⁺` under `(H1)`, `(H2)`, `(f1-3)`, `(g1-3)` away from the indeterminate `0 · ∞` case. -/
theorem tendsto_periodMap_nhdsGT_zero {f g : ℝ → ℝ} {a b : EReal}
    (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop)
    (ha_lim : Tendsto (fun x ↦ (f x / x : EReal)) (𝓝[≠] 0) (𝓝 a))
    (hb_lim : Tendsto (fun y ↦ (g y / y : EReal)) (𝓝[≠] 0) (𝓝 b))
    (hnot : ¬ (a = 0 ∧ b = ⊤) ∧ ¬ (a = ⊤ ∧ b = 0)) :
    ((a = 0 ∨ b = 0) → Tendsto (periodMap f g) (𝓝[>] 0) atTop) ∧
      ((a = ⊤ ∨ b = ⊤) → Tendsto (periodMap f g) (𝓝[>] 0) (𝓝 0)) ∧
      ((0 < a ∧ a < ⊤) → (0 < b ∧ b < ⊤) →
        Tendsto (periodMap f g) (𝓝[>] 0)
          (𝓝 (Real.sqrt (2 / (a.toReal * b.toReal)) * Real.pi))) ∧
      Tendsto (fun p ↦ (periodMap f g p : EReal)) (𝓝[>] 0) (𝓝 (periodLimit a b)) := by
  have ha0 := ereal_nonneg_nhdsNE hf ha_lim; have hb0 := ereal_nonneg_nhdsNE hg hb_lim
  have h_zero : (a = 0 ∨ b = 0) → Tendsto (periodMap f g) (𝓝[>] 0) atTop := by
    rintro (rfl | rfl)
    · exact nhdsGT_zero_left_zero hf hf_cont hF_top hg hg_cont hG_top ha_lim hb_lim
        (lt_of_le_of_ne le_top fun h ↦ hnot.1 ⟨rfl, h⟩)
    · exact tendsto_periodMap_dual_zero hf hf_cont hF_top hg hg_cont hG_top ha_lim hb_lim ha0
        (lt_of_le_of_ne le_top fun h ↦ hnot.2 ⟨h, rfl⟩) nhdsGT_zero_left_zero
  have h_top : (a = ⊤ ∨ b = ⊤) → Tendsto (periodMap f g) (𝓝[>] 0) (𝓝 0) := by
    rintro (rfl | rfl)
    · exact nhdsGT_zero_left_top hf hf_cont hF_top hg hg_cont hG_top ha_lim hb_lim
        (lt_of_le_of_ne hb0 fun h ↦ hnot.2 ⟨rfl, h.symm⟩)
    · exact tendsto_periodMap_dual_top hf hf_cont hF_top hg hg_cont hG_top ha_lim hb_lim
        (lt_of_le_of_ne ha0 fun h ↦ hnot.1 ⟨h.symm, rfl⟩) nhdsGT_zero_left_top
  have h_fin : (0 < a ∧ a < ⊤) → (0 < b ∧ b < ⊤) → Tendsto (periodMap f g) (𝓝[>] 0)
      (𝓝 (Real.sqrt (2 / (a.toReal * b.toReal)) * Real.pi)) := fun ⟨ha_p, ha_t⟩ ⟨hb_p, hb_t⟩ ↦
    nhdsGT_zero_finite hf hf_cont hF_top hg hg_cont hG_top ha_lim hb_lim ha_p ha_t hb_p hb_t
  exact ⟨h_zero, h_top, h_fin, tendsto_periodLimit_of_cases ha0 hb0 h_zero h_top h_fin⟩

private lemma eventually_atTop_le_of_lt {f : ℝ → ℝ} {A : EReal} {c : ℝ}
    (hA_lim : Tendsto (fun x ↦ (f x / x : EReal)) atTop (𝓝 A)) (hAc : A < (c : EReal)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ ξ : ℝ, M ≤ ξ → f ξ ≤ c * ξ := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hA_lim (Iio_mem_nhds hAc))
  refine ⟨max M₀ 1, le_max_right M₀ 1, fun ξ hξ ↦ ?_⟩
  have hlt : (f ξ / ξ : EReal) < (c : EReal) := hM₀ ξ ((le_max_left M₀ 1).trans hξ)
  rw [← EReal.coe_div, EReal.coe_lt_coe_iff] at hlt
  exact ((div_lt_iff₀ (lt_of_lt_of_le zero_lt_one ((le_max_right M₀ 1).trans hξ))).mp hlt).le

private lemma eventually_atTop_ge_of_gt {f : ℝ → ℝ} {A : EReal} {c : ℝ}
    (hA_lim : Tendsto (fun x ↦ (f x / x : EReal)) atTop (𝓝 A)) (hAc : (c : EReal) < A) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ ξ : ℝ, M ≤ ξ → c * ξ ≤ f ξ := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hA_lim (Ioi_mem_nhds hAc))
  refine ⟨max M₀ 1, le_max_right M₀ 1, fun ξ hξ ↦ ?_⟩
  have hlt : (c : EReal) < (f ξ / ξ : EReal) := hM₀ ξ ((le_max_left M₀ 1).trans hξ)
  rw [← EReal.coe_div, EReal.coe_lt_coe_iff] at hlt
  exact ((lt_div_iff₀ (lt_of_lt_of_le zero_lt_one ((le_max_right M₀ 1).trans hξ))).mp hlt).le

private lemma quarter_split_pts {f g : ℝ → ℝ}
    (hf : OddSignCond f Set.univ) (hf_c : Continuous f) (hF : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_c : Continuous g) (hG : Tendsto (hamPotential g) atTop atTop)
    {M R p : ℝ} (hM : 0 < M) (hMR : M ≤ R) (hp : 0 < p)
    (hp_sq : 4 * hamPotential f R + 2 * hamPotential g R < p ^ 2) :
    let T := periodMap f g p
    ∃ x y : ℝ → ℝ, ∃ t₁ t₂ : ℝ, IsSepHamSol f g Set.univ x y ∧ y 0 = 0 ∧ x (T / 4) = 0 ∧
      0 < t₁ ∧ t₁ < t₂ ∧ t₂ < T / 4 ∧ y t₁ = M ∧ x t₂ = M ∧ R < x t₁ ∧ R < y t₂ ∧
      (∀ t ∈ Set.Icc 0 t₁, R < x t) ∧ (∀ t ∈ Set.Icc t₁ t₂, M ≤ x t ∧ M ≤ y t) ∧
      (∀ t ∈ Set.Icc t₂ (T / 4), R < y t) := by
  intro T
  obtain ⟨x, y, hsol, _, hy0, hxqtr, hyqtr, hx_anti, hy_mono, hpos, _, hE⟩ :=
    quarter_orbit_bounds hf hf_c hF hg hg_c hG hp
  have hT_pos := periodMap_pos hf hf_c hF hg hg_c hG hp
  have hF_m := (strictMonoOn_hamPotential_nonneg hf hf_c.continuousOn).monotoneOn
  have hG_m := (strictMonoOn_hamPotential_nonneg hg hg_c.continuousOn).monotoneOn
  have hFM : hamPotential f M ≤ hamPotential f R :=
    hF_m ⟨Set.mem_univ _, hM.le⟩ ⟨Set.mem_univ _, hM.le.trans hMR⟩ hMR
  have hGM : hamPotential g M ≤ hamPotential g R :=
    hG_m ⟨Set.mem_univ _, hM.le⟩ ⟨Set.mem_univ _, hM.le.trans hMR⟩ hMR
  have hRx0 : R < x 0 := by
    have h := hE 0; rw [hy0, hamPotential_zero, zero_add] at h
    by_contra hle; push Not at hle
    have := hF_m ⟨Set.mem_univ _, (hpos 0 ⟨le_rfl, by positivity⟩).2.le⟩
      ⟨Set.mem_univ _, hM.le.trans hMR⟩ hle
    linarith [hamPotential_nonneg hg hg_c.continuousOn (Set.mem_univ R)]
  have hRyq : R < y (T / 4) := by
    have h := hE (T / 4); rw [hxqtr, hamPotential_zero, mul_zero, add_zero] at h
    by_contra hle; push Not at hle
    have := hG_m ⟨Set.mem_univ _, hyqtr.le⟩ ⟨Set.mem_univ _, hM.le.trans hMR⟩ hle
    linarith [hamPotential_nonneg hf hf_c.continuousOn (Set.mem_univ R)]
  obtain ⟨t₁, ht₁_m, hyt₁⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ T / 4)
    hsol.continuous_snd.continuousOn ⟨by rw [hy0]; exact hM.le, hMR.trans hRyq.le⟩
  obtain ⟨t₂, ht₂_m, hxt₂⟩ := intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ T / 4)
    hsol.continuous_fst.continuousOn ⟨by rw [hxqtr]; exact hM.le, hMR.trans hRx0.le⟩
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_m.1 fun e ↦ by rw [← e, hy0] at hyt₁; linarith
  have ht₁_lt : t₁ < T / 4 := lt_of_le_of_ne ht₁_m.2 fun e ↦ by rw [e] at hyt₁; linarith
  have ht₂_pos : 0 < t₂ := lt_of_le_of_ne ht₂_m.1 fun e ↦ by rw [← e] at hxt₂; linarith
  have ht₂_lt : t₂ < T / 4 := lt_of_le_of_ne ht₂_m.2 fun e ↦ by rw [e, hxqtr] at hxt₂; linarith
  have hxt₁_pos : 0 < x t₁ := (hpos t₁ ⟨ht₁_pos.le, ht₁_lt⟩).2
  have hyt₂_pos : 0 < y t₂ := by
    rcases eq_or_lt_of_le (hpos t₂ ⟨ht₂_pos.le, ht₂_lt⟩).1 with e | h
    · exfalso; have := hy_mono ⟨le_rfl, by positivity⟩ ht₂_m ht₂_pos; rw [hy0, ← e] at this
      exact lt_irrefl 0 this
    · exact h
  have hR_xt₁ : R < x t₁ := by
    have h := hE t₁; rw [hyt₁] at h; by_contra hle; push Not at hle
    linarith [hF_m ⟨Set.mem_univ _, hxt₁_pos.le⟩ ⟨Set.mem_univ _, hM.le.trans hMR⟩ hle]
  have hR_yt₂ : R < y t₂ := by
    have h := hE t₂; rw [hxt₂] at h; by_contra hle; push Not at hle
    linarith [hG_m ⟨Set.mem_univ _, hyt₂_pos.le⟩ ⟨Set.mem_univ _, hM.le.trans hMR⟩ hle]
  have ht₁₂ : t₁ < t₂ := by
    by_contra hle; push Not at hle
    have := hx_anti.antitoneOn ht₂_m ht₁_m hle; rw [hxt₂] at this; linarith
  refine ⟨x, y, t₁, t₂, hsol, hy0, hxqtr, ht₁_pos, ht₁₂, ht₂_lt, hyt₁, hxt₂, hR_xt₁, hR_yt₂,
    fun t ht ↦ hR_xt₁.trans_le (hx_anti.antitoneOn ⟨ht.1, ht.2.trans ht₁_lt.le⟩ ht₁_m ht.2),
    fun t ht ↦ ⟨hxt₂ ▸ hx_anti.antitoneOn ⟨ht₁_pos.le.trans ht.1, ht.2.trans ht₂_lt.le⟩
      ht₂_m ht.2, hyt₁ ▸ hy_mono.monotoneOn ht₁_m ⟨ht₁_pos.le.trans ht.1,
      ht.2.trans ht₂_lt.le⟩ ht.1⟩,
    fun t ht ↦ hR_yt₂.trans_le (hy_mono.monotoneOn ht₂_m ⟨ht₂_pos.le.trans ht.1, ht.2⟩ ht.1)⟩

private lemma atTop_gt_of_le {f g : ℝ → ℝ}
    (hf : OddSignCond f Set.univ) (hf_c : Continuous f) (hF : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_c : Continuous g) (hG : Tendsto (hamPotential g) atTop atTop)
    {M c₁ c₂ L : ℝ} (hM : 0 < M) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hf_le : ∀ ξ : ℝ, M ≤ ξ → f ξ ≤ c₁ * ξ) (hg_le : ∀ η : ℝ, M ≤ η → g η ≤ c₂ * η)
    (hL : L < Real.sqrt (2 / (c₁ * c₂)) * Real.pi) :
    ∀ᶠ p in atTop, L < periodMap f g p := by
  let S := Real.sqrt (2 * c₁ * c₂); have hS : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hLS : L * S / 4 < Real.pi / 2 := by
    rw [sqrt_two_div_mul_pi_eq hc₁ hc₂, lt_div_iff₀ hS] at hL; linarith
  let δ : ℝ := (Real.pi / 2 - L * S / 4) / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have h2δ : L * S / 4 < Real.pi / 2 - 2 * δ := by dsimp only [δ]; linarith
  let R : ℝ := max M (max (Real.sqrt c₂ * M / (Real.sqrt (2 * c₁) * δ))
    (Real.sqrt (2 * c₁) * M / (Real.sqrt c₂ * δ)))
  have hMR : M ≤ R := le_max_left _ _
  have hR1 : Real.sqrt c₂ * M / (Real.sqrt (2 * c₁) * δ) ≤ R :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hR2 : Real.sqrt (2 * c₁) * M / (Real.sqrt c₂ * δ) ≤ R :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hR_pos : 0 < R := hM.trans_le hMR
  filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_pow_atTop two_ne_zero).eventually_gt_atTop
    (4 * hamPotential f R + 2 * hamPotential g R)] with p hp hp_sq
  obtain ⟨x, y, t₁, t₂, hsol, _, _, _, ht₁₂, _, hyt₁, hxt₂, hRx, hRy, _, hmid, _⟩ :=
    quarter_split_pts hf hf_c hF hg hg_c hG hM hMR hp hp_sq
  have hle := psi_le_on_Icc hsol hc₁ hc₂ ht₁₂.le
    (fun t ht ↦ lt_of_lt_of_le hM (hmid t ht).1) (fun t ht ↦ hM.le.trans (hmid t ht).2)
    (fun t ht ↦ ⟨hf_le (x t) (hmid t ht).1, hg_le (y t) (hmid t ht).2⟩)
  have hψ₁ : Real.arctan (Real.sqrt c₂ * y t₁ / (Real.sqrt (2 * c₁) * x t₁)) ≤ δ := by
    rw [hyt₁]; refine (Real.arctan_le_self (by have := hR_pos.trans hRx; positivity)).trans ?_
    rw [div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr (by positivity)) (hR_pos.trans hRx))]
    have hmul := (div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr (by positivity)) hδ)).mp hR1
    nlinarith [mul_le_mul_of_nonneg_left hRx.le (mul_nonneg (Real.sqrt_nonneg (2 * c₁)) hδ.le)]
  have hψ₂ : Real.pi / 2 - δ ≤ Real.arctan (Real.sqrt c₂ * y t₂ / (Real.sqrt (2 * c₁) * x t₂)) := by
    have h_pos : 0 < Real.sqrt c₂ * y t₂ / (Real.sqrt (2 * c₁) * x t₂) := by
      have := hR_pos.trans hRy; rw [hxt₂]; positivity
    have hsub := pi_div_two_sub_arctan_le h_pos
    have hinv : 1 / (Real.sqrt c₂ * y t₂ / (Real.sqrt (2 * c₁) * x t₂)) ≤ δ := by
      rw [one_div_div, hxt₂, div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr hc₂) (hR_pos.trans hRy))]
      have hmul := (div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr hc₂) hδ)).mp hR2
      nlinarith [mul_le_mul_of_nonneg_left hRy.le (mul_nonneg (Real.sqrt_nonneg c₂) hδ.le)]
    linarith
  have hS_lt : L * S / 4 < S * (periodMap f g p / 4) := by
    have hmul : S * (t₂ - t₁) ≤ S * (periodMap f g p / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) hS.le
    have hS_eq : S = Real.sqrt (2 * c₁ * c₂) := rfl
    linarith
  exact lt_of_mul_lt_mul_right (by linarith) hS.le

private lemma atTop_lt_of_ge {f g : ℝ → ℝ}
    (hf : OddSignCond f Set.univ) (hf_c : Continuous f) (hF : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_c : Continuous g) (hG : Tendsto (hamPotential g) atTop atTop)
    {M c₁ c₂ U : ℝ} (hM : 0 < M) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hf_ge : ∀ ξ : ℝ, M ≤ ξ → c₁ * ξ ≤ f ξ) (hg_ge : ∀ η : ℝ, M ≤ η → c₂ * η ≤ g η)
    (hU : Real.sqrt (2 / (c₁ * c₂)) * Real.pi < U) :
    ∀ᶠ p in atTop, periodMap f g p < U := by
  let δ : ℝ := (U - Real.sqrt (2 / (c₁ * c₂)) * Real.pi) / 16
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have h16δ : 16 * δ = U - Real.sqrt (2 / (c₁ * c₂)) * Real.pi := by dsimp only [δ]; ring
  let R : ℝ := max M (max (M / (2 * c₁ * δ)) (M / (c₂ * δ)))
  have hMR : M ≤ R := le_max_left _ _
  have hR1 : M / (2 * c₁ * δ) ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR2 : M / (c₂ * δ) ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hR_pos : 0 < R := hM.trans_le hMR
  filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_pow_atTop two_ne_zero).eventually_gt_atTop
    (4 * hamPotential f R + 2 * hamPotential g R)] with p hp hp_sq
  obtain ⟨x, y, t₁, t₂, hsol, hy0, hxqtr, ht₁_pos, ht₁₂, ht₂_qtr, hyt₁, hxt₂, _, _,
    hlow, hmid, hupp⟩ := quarter_split_pts hf hf_c hF hg hg_c hG hM hMR hp hp_sq
  have ht₁_le : t₁ ≤ δ := by
    have hmv := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc 0 t₁)
      hsol.continuous_snd.continuousOn
      (fun t _ ↦ (hsol.hasDerivAt_snd t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have hi := interior_subset ht; rw [(hsol.hasDerivAt_snd t).deriv]
        have hmul : 2 * c₁ * R ≤ 2 * (c₁ * x t) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hlow t hi).le hc₁.le)
            zero_le_two
        exact hmul.trans (mul_le_mul_of_nonneg_left (hf_ge (x t) (hMR.trans (hlow t hi).le))
          zero_le_two))
      0 ⟨le_rfl, ht₁_pos.le⟩ t₁ ⟨ht₁_pos.le, le_rfl⟩ ht₁_pos.le
    rw [hyt₁, hy0, sub_zero, sub_zero] at hmv
    have hmul := (div_le_iff₀ (by positivity : 0 < 2 * c₁ * δ)).mp hR1
    exact le_of_mul_le_mul_left (hmv.trans (by linarith)) (by positivity : 0 < 2 * c₁ * R)
  have ht₂_le : periodMap f g p / 4 - t₂ ≤ δ := by
    have hmv := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc t₂ (periodMap f g p / 4))
      hsol.continuous_fst.neg.continuousOn
      (fun t _ ↦ (hsol.hasDerivAt_fst t).neg.differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have hi := interior_subset ht
        rw [(hsol.hasDerivAt_fst t).neg.deriv, neg_neg]
        exact (mul_le_mul_of_nonneg_left (hupp t hi).le hc₂.le).trans
          (hg_ge (y t) (hMR.trans (hupp t hi).le)))
      t₂ ⟨le_rfl, ht₂_qtr.le⟩ (periodMap f g p / 4) ⟨ht₂_qtr.le, le_rfl⟩ ht₂_qtr.le
    change c₂ * R * (periodMap f g p / 4 - t₂) ≤ -x (periodMap f g p / 4) - -x t₂ at hmv
    rw [hxqtr, hxt₂, neg_zero, zero_sub, neg_neg] at hmv
    have hmul := (div_le_iff₀ (by positivity : 0 < c₂ * δ)).mp hR2
    exact le_of_mul_le_mul_left (hmv.trans (by linarith)) (mul_pos hc₂ hR_pos)
  have hm := le_psi_on_Icc hsol hc₁ hc₂ ht₁₂.le (fun t ht ↦ lt_of_lt_of_le hM (hmid t ht).1)
    (fun t ht ↦ hM.le.trans (hmid t ht).2)
    (fun t ht ↦ ⟨hf_ge (x t) (hmid t ht).1, hg_ge (y t) (hmid t ht).2⟩)
  have h1 := Real.arctan_lt_pi_div_two (Real.sqrt c₂ * y t₂ / (Real.sqrt (2 * c₁) * x t₂))
  have h2 : 0 ≤ Real.arctan (Real.sqrt c₂ * y t₁ / (Real.sqrt (2 * c₁) * x t₁)) :=
    Real.arctan_nonneg.mpr (div_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (hM.le.trans (hmid t₁ ⟨le_rfl, ht₁₂.le⟩).2))
      (mul_nonneg (Real.sqrt_nonneg _) (hM.le.trans (hmid t₁ ⟨le_rfl, ht₁₂.le⟩).1)))
  have hsq_p : 0 < Real.sqrt (2 * c₁ * c₂) := Real.sqrt_pos.mpr (by positivity)
  have hm_t : t₂ - t₁ ≤ Real.sqrt (2 / (c₁ * c₂)) * Real.pi / 4 := by
    rw [sqrt_two_div_mul_pi_eq hc₁ hc₂, le_div_iff₀ (by positivity), le_div_iff₀ hsq_p]; linarith
  linarith

private lemma atTop_left_zero {f g : ℝ → ℝ} {B : EReal}
    (hf : OddSignCond f Set.univ) (hf_c : Continuous f) (hF : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_c : Continuous g) (hG : Tendsto (hamPotential g) atTop atTop)
    (hA_lim : Tendsto (fun x ↦ (f x / x : EReal)) atTop (𝓝 0))
    (hB_lim : Tendsto (fun y ↦ (g y / y : EReal)) atTop (𝓝 B)) (hB_lt : B < ⊤) :
    Tendsto (periodMap f g) atTop atTop := by
  have hB0 := ereal_nonneg_atTop hg hB_lim
  let c₂ := B.toReal + 1; have hc₂ : 0 < c₂ := by linarith [EReal.toReal_nonneg hB0]
  obtain ⟨M₂, _, hM₂⟩ := eventually_atTop_le_of_lt (c := c₂) hB_lim
    ((coe_toReal_nn hB0 hB_lt).symm.trans_lt (EReal.coe_lt_coe_iff.mpr
      (by dsimp only [c₂]; linarith)))
  rw [tendsto_atTop]; intro L
  let r := max L 1 + 1; have hr : 0 < r := by dsimp only [r]; linarith [le_max_right L 1]
  let c₁ := 2 * Real.pi ^ 2 / (c₂ * r ^ 2); have hc₁ : 0 < c₁ := by positivity
  obtain ⟨M₁, hM₁_ge, hM₁⟩ := eventually_atTop_le_of_lt (c := c₁) hA_lim (EReal.coe_pos.mpr hc₁)
  have hgt := atTop_gt_of_le (L := L) hf hf_c hF hg hg_c hG
    (lt_of_lt_of_le zero_lt_one (hM₁_ge.trans (le_max_left M₁ M₂))) hc₁ hc₂
    (fun ξ hξ ↦ hM₁ ξ ((le_max_left M₁ M₂).trans hξ))
    (fun η hη ↦ hM₂ η ((le_max_right M₁ M₂).trans hη))
    (by rw [sqrt_two_div_pi_sq hc₂ hr]; dsimp only [r]; linarith [le_max_left L 1])
  filter_upwards [hgt] with p hp; exact hp.le

private lemma atTop_left_top {f g : ℝ → ℝ} {B : EReal}
    (hf : OddSignCond f Set.univ) (hf_c : Continuous f) (hF : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_c : Continuous g) (hG : Tendsto (hamPotential g) atTop atTop)
    (hA_lim : Tendsto (fun x ↦ (f x / x : EReal)) atTop (𝓝 ⊤))
    (hB_lim : Tendsto (fun y ↦ (g y / y : EReal)) atTop (𝓝 B)) (hB_pos : 0 < B) :
    Tendsto (periodMap f g) atTop (𝓝 0) := by
  obtain ⟨c₂, hc₂, hc₂_lt⟩ := pos_ereal_lt_exists hB_pos
  obtain ⟨M₂, _, hM₂⟩ := eventually_atTop_ge_of_gt hB_lim hc₂_lt
  rw [Metric.tendsto_nhds]; intro ε hε
  let c₁ := 2 * Real.pi ^ 2 / (c₂ * (ε / 2) ^ 2); have hc₁ : 0 < c₁ := by positivity
  obtain ⟨M₁, hM₁_ge, hM₁⟩ := eventually_atTop_ge_of_gt hA_lim (EReal.coe_lt_top c₁)
  have hU : Real.sqrt (2 / (c₁ * c₂)) * Real.pi < ε := by
    rw [sqrt_two_div_pi_sq hc₂ (half_pos hε)]; linarith
  have hlt := atTop_lt_of_ge hf hf_c hF hg hg_c hG (lt_of_lt_of_le zero_lt_one (hM₁_ge.trans
    (le_max_left M₁ M₂))) hc₁ hc₂ (fun ξ hξ ↦ hM₁ ξ ((le_max_left M₁ M₂).trans hξ))
    (fun η hη ↦ hM₂ η ((le_max_right M₁ M₂).trans hη)) hU
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlt] with p hp hpu
  rw [Real.dist_eq, sub_zero, abs_of_pos (periodMap_pos hf hf_c hF hg hg_c hG hp)]; exact hpu

private lemma atTop_finite {f g : ℝ → ℝ} {A B : EReal}
    (hf : OddSignCond f Set.univ) (hf_c : Continuous f) (hF : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_c : Continuous g) (hG : Tendsto (hamPotential g) atTop atTop)
    (hA_lim : Tendsto (fun x ↦ (f x / x : EReal)) atTop (𝓝 A))
    (hB_lim : Tendsto (fun y ↦ (g y / y : EReal)) atTop (𝓝 B))
    (hA0 : 0 < A) (hAT : A < ⊤) (hB0 : 0 < B) (hBT : B < ⊤) :
    Tendsto (periodMap f g) atTop (𝓝 (Real.sqrt (2 / (A.toReal * B.toReal)) * Real.pi)) := by
  let A₀ := A.toReal; let B₀ := B.toReal
  have hA₀ := toReal_pos_of_ereal hA0 hAT; have hB₀ := toReal_pos_of_ereal hB0 hBT
  let φ : ℝ × ℝ → ℝ := fun q ↦ Real.sqrt (2 / (q.1 * q.2)) * Real.pi
  have hφ : ContinuousAt φ (A₀, B₀) := ((continuousAt_const.div
    (continuous_fst.mul continuous_snd).continuousAt (mul_pos hA₀ hB₀).ne').sqrt.mul
      continuousAt_const)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.continuousAt_iff.mp hφ ε hε
  let η : ℝ := min (min (A₀ / 2) (B₀ / 2)) (η₀ / 2)
  have hη_pos : 0 < η := by positivity
  have hηA : η ≤ A₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hηB : η ≤ B₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη₀le : η ≤ η₀ / 2 := min_le_right _ _
  have hA_eq := coe_toReal_nn hA0.le hAT; have hB_eq := coe_toReal_nn hB0.le hBT
  obtain ⟨M₁, hM₁_ge, h₁⟩ := eventually_atTop_ge_of_gt (c := A₀ - η) hA_lim
    ((EReal.coe_lt_coe_iff.mpr (by linarith)).trans_eq hA_eq)
  obtain ⟨M₂, _, h₂⟩ := eventually_atTop_le_of_lt (c := A₀ + η) hA_lim
    (hA_eq.symm.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith)))
  obtain ⟨M₃, _, h₃⟩ := eventually_atTop_ge_of_gt (c := B₀ - η) hB_lim
    ((EReal.coe_lt_coe_iff.mpr (by linarith)).trans_eq hB_eq)
  obtain ⟨M₄, _, h₄⟩ := eventually_atTop_le_of_lt (c := B₀ + η) hB_lim
    (hB_eq.symm.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith)))
  let M := max (max M₁ M₂) (max M₃ M₄)
  have hM : 0 < M :=
    lt_of_lt_of_le zero_lt_one (hM₁_ge.trans ((le_max_left _ _).trans (le_max_left _ _)))
  obtain ⟨hd_u, hd_l⟩ := dist_pair_add_sub A₀ B₀ hη_pos hη₀le
  have hφ_u := hη₀ hd_u; have hφ_l := hη₀ hd_l
  dsimp only [φ] at hφ_u hφ_l; rw [Real.dist_eq, abs_lt] at hφ_u hφ_l
  have hlow := atTop_gt_of_le (L := Real.sqrt (2 / (A₀ * B₀)) * Real.pi - ε)
    hf hf_c hF hg hg_c hG hM (by linarith) (by linarith)
    (fun ξ hξ ↦ h₂ ξ (((le_max_right _ _).trans (le_max_left _ _)).trans hξ))
    (fun η' hη' ↦ h₄ η' (((le_max_right _ _).trans (le_max_right _ _)).trans hη')) (by linarith)
  have hupp := atTop_lt_of_ge (U := Real.sqrt (2 / (A₀ * B₀)) * Real.pi + ε)
    hf hf_c hF hg hg_c hG hM (by linarith) (by linarith)
    (fun ξ hξ ↦ h₁ ξ (((le_max_left _ _).trans (le_max_left _ _)).trans hξ))
    (fun η' hη' ↦ h₃ η' (((le_max_left _ _).trans (le_max_right _ _)).trans hη')) (by linarith)
  filter_upwards [hlow, hupp] with p hpl hpu
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Section 4, Lemma 9 (second half, `main.tex:552-558`): asymptotic limit of `periodMap f g p`
as `p → +∞` under `(H1)`, `(H2)`, `(f1-3)`, `(g1-3)` away from the indeterminate `0 · ∞` case. -/
theorem tendsto_periodMap_atTop {f g : ℝ → ℝ} {A B : EReal}
    (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop)
    (hA_lim : Tendsto (fun x ↦ (f x / x : EReal)) atTop (𝓝 A))
    (hB_lim : Tendsto (fun y ↦ (g y / y : EReal)) atTop (𝓝 B))
    (hnot : ¬ (A = 0 ∧ B = ⊤) ∧ ¬ (A = ⊤ ∧ B = 0)) :
    ((A = 0 ∨ B = 0) → Tendsto (periodMap f g) atTop atTop) ∧
      ((A = ⊤ ∨ B = ⊤) → Tendsto (periodMap f g) atTop (𝓝 0)) ∧
      ((0 < A ∧ A < ⊤) → (0 < B ∧ B < ⊤) →
        Tendsto (periodMap f g) atTop
          (𝓝 (Real.sqrt (2 / (A.toReal * B.toReal)) * Real.pi))) ∧
      Tendsto (fun p ↦ (periodMap f g p : EReal)) atTop (𝓝 (periodLimit A B)) := by
  have hA0 := ereal_nonneg_atTop hf hA_lim; have hB0 := ereal_nonneg_atTop hg hB_lim
  have h_zero : (A = 0 ∨ B = 0) → Tendsto (periodMap f g) atTop atTop := by
    rintro (rfl | rfl)
    · exact atTop_left_zero hf hf_cont hF_top hg hg_cont hG_top hA_lim hB_lim
        (lt_of_le_of_ne le_top fun h ↦ hnot.1 ⟨rfl, h⟩)
    · exact tendsto_periodMap_dual_zero hf hf_cont hF_top hg hg_cont hG_top hA_lim hB_lim hA0
        (lt_of_le_of_ne le_top fun h ↦ hnot.2 ⟨h, rfl⟩) atTop_left_zero
  have h_top : (A = ⊤ ∨ B = ⊤) → Tendsto (periodMap f g) atTop (𝓝 0) := by
    rintro (rfl | rfl)
    · exact atTop_left_top hf hf_cont hF_top hg hg_cont hG_top hA_lim hB_lim
        (lt_of_le_of_ne hB0 fun h ↦ hnot.2 ⟨rfl, h.symm⟩)
    · exact tendsto_periodMap_dual_top hf hf_cont hF_top hg hg_cont hG_top hA_lim hB_lim
        (lt_of_le_of_ne hA0 fun h ↦ hnot.1 ⟨h.symm, rfl⟩) atTop_left_top
  have h_fin : (0 < A ∧ A < ⊤) → (0 < B ∧ B < ⊤) → Tendsto (periodMap f g) atTop
      (𝓝 (Real.sqrt (2 / (A.toReal * B.toReal)) * Real.pi)) := fun ⟨hA_p, hA_t⟩ ⟨hB_p, hB_t⟩ ↦
    atTop_finite hf hf_cont hF_top hg hg_cont hG_top hA_lim hB_lim hA_p hA_t hB_p hB_t
  exact ⟨h_zero, h_top, h_fin, tendsto_periodLimit_of_cases hA0 hB0 h_zero h_top h_fin⟩

/-- Section 4, Lemma 9 (`main.tex:552-558`): asymptotic limits of `periodMap f g p` as `p → 0⁺`
and as `p → +∞` under `(H1)`, `(H2)`, `(f1-3)`, `(g1-3)` away from the indeterminate `0 · ∞`
cases `{a, b} = {0, ∞}` and `{A, B} = {0, ∞}`. -/
theorem section4_lemma2 {f g : ℝ → ℝ} {a A b B : EReal}
    (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop)
    (ha_lim : Tendsto (fun x ↦ (f x / x : EReal)) (𝓝[≠] 0) (𝓝 a))
    (hA_lim : Tendsto (fun x ↦ (f x / x : EReal)) atTop (𝓝 A))
    (hb_lim : Tendsto (fun y ↦ (g y / y : EReal)) (𝓝[≠] 0) (𝓝 b))
    (hB_lim : Tendsto (fun y ↦ (g y / y : EReal)) atTop (𝓝 B)) :
    (¬ (a = 0 ∧ b = ⊤) ∧ ¬ (a = ⊤ ∧ b = 0) →
      ((a = 0 ∨ b = 0) → Tendsto (periodMap f g) (𝓝[>] 0) atTop) ∧
      ((a = ⊤ ∨ b = ⊤) → Tendsto (periodMap f g) (𝓝[>] 0) (𝓝 0)) ∧
      ((0 < a ∧ a < ⊤) → (0 < b ∧ b < ⊤) →
        Tendsto (periodMap f g) (𝓝[>] 0)
          (𝓝 (Real.sqrt (2 / (a.toReal * b.toReal)) * Real.pi))) ∧
      Tendsto (fun p ↦ (periodMap f g p : EReal)) (𝓝[>] 0) (𝓝 (periodLimit a b))) ∧
    (¬ (A = 0 ∧ B = ⊤) ∧ ¬ (A = ⊤ ∧ B = 0) →
      ((A = 0 ∨ B = 0) → Tendsto (periodMap f g) atTop atTop) ∧
      ((A = ⊤ ∨ B = ⊤) → Tendsto (periodMap f g) atTop (𝓝 0)) ∧
      ((0 < A ∧ A < ⊤) → (0 < B ∧ B < ⊤) →
        Tendsto (periodMap f g) atTop
          (𝓝 (Real.sqrt (2 / (A.toReal * B.toReal)) * Real.pi))) ∧
      Tendsto (fun p ↦ (periodMap f g p : EReal)) atTop (𝓝 (periodLimit A B))) :=
  ⟨fun h ↦ tendsto_periodMap_nhdsGT_zero hf hf_cont hF_top hg hg_cont hG_top ha_lim hb_lim h,
    fun h ↦ tendsto_periodMap_atTop hf hf_cont hF_top hg hg_cont hG_top hA_lim hB_lim h⟩

/-! ### 4. Existence of Period-2 Solutions (`\label{thm:SPPScond}`, `main.tex:562-570`) -/

/-- Section 4, Theorem `\label{thm:SPPScond}` (`main.tex:562-570`): under `(f1-3)`, `(g1-3)`,
`(H1-2)` and non-indeterminacy `¬ (a = 0 ∧ b = ⊤) ∧ ¬ (a = ⊤ ∧ b = 0)` and
`¬ (A = 0 ∧ B = ⊤) ∧ ¬ (A = ⊤ ∧ B = 0)`, if `ab < π² / 2 < AB` or `AB < π² / 2 < ab`, then the
separable Hamiltonian system has a closed orbit of minimal positive period `2` and the distributed
DDE has an SSPS. -/
theorem thm_SPPScond {f g : ℝ → ℝ} {a A b B : EReal}
    (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop)
    (ha_lim : Tendsto (fun x ↦ (f x / x : EReal)) (𝓝[≠] 0) (𝓝 a))
    (hA_lim : Tendsto (fun x ↦ (f x / x : EReal)) atTop (𝓝 A))
    (hb_lim : Tendsto (fun y ↦ (g y / y : EReal)) (𝓝[≠] 0) (𝓝 b))
    (hB_lim : Tendsto (fun y ↦ (g y / y : EReal)) atTop (𝓝 B))
    (hab_ne : ¬ (a = 0 ∧ b = ⊤) ∧ ¬ (a = ⊤ ∧ b = 0))
    (hAB_ne : ¬ (A = 0 ∧ B = ⊤) ∧ ¬ (A = ⊤ ∧ B = 0))
    (hcond : (a * b < ((Real.pi ^ 2 / 2 : ℝ) : EReal) ∧ ((Real.pi ^ 2 / 2 : ℝ) : EReal) < A * B) ∨
      (A * B < ((Real.pi ^ 2 / 2 : ℝ) : EReal) ∧ ((Real.pi ^ 2 / 2 : ℝ) : EReal) < a * b)) :
    (∃ x y : ℝ → ℝ, IsSepHamSol f g Set.univ x y ∧
        IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦ (x t, y t)) p} 2) ∧
      (∃ x : ℝ → ℝ, IsDDESSPS f g Set.univ x) := by
  have ha0 := ereal_nonneg_nhdsNE hf ha_lim; have hb0 := ereal_nonneg_nhdsNE hg hb_lim
  have hA0 := ereal_nonneg_atTop hf hA_lim; have hB0 := ereal_nonneg_atTop hg hB_lim
  have hlim0 := (tendsto_periodMap_nhdsGT_zero hf hf_cont hF_top hg hg_cont hG_top
    ha_lim hb_lim hab_ne).2.2.2
  have hlimInf := (tendsto_periodMap_atTop hf hf_cont hF_top hg hg_cont hG_top
    hA_lim hB_lim hAB_ne).2.2.2
  have hp_br : ∃ p₁ p₂ : ℝ, 0 < p₁ ∧ 0 < p₂ ∧ periodMap f g p₁ ≤ 2 ∧ 2 ≤ periodMap f g p₂ := by
    rcases hcond with ⟨hab, hAB⟩ | ⟨hAB, hab⟩
    · obtain ⟨δ, hδ, hδp⟩ := (nhdsGT_basis 0).eventually_iff.mp
        (hlim0 (Ioi_mem_nhds (lt_periodLimit_of_mul_lt ha0 hb0 hab)))
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        (hlimInf (Iio_mem_nhds (periodLimit_lt_of_lt_mul hA0 hB0 hAB)))
      let q₁ := max 1 M; let q₂ := δ / 2
      have h1 : (periodMap f g q₁ : EReal) < ((2 : ℝ) : EReal) := hM q₁ (le_max_right 1 M)
      have h2 : ((2 : ℝ) : EReal) < (periodMap f g q₂ : EReal) :=
        hδp ⟨half_pos hδ, half_lt_self hδ⟩
      rw [EReal.coe_lt_coe_iff] at h1 h2
      exact ⟨q₁, q₂, lt_of_lt_of_le zero_lt_one (le_max_left 1 M), half_pos hδ, h1.le, h2.le⟩
    · obtain ⟨δ, hδ, hδp⟩ := (nhdsGT_basis 0).eventually_iff.mp
        (hlim0 (Iio_mem_nhds (periodLimit_lt_of_lt_mul ha0 hb0 hab)))
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        (hlimInf (Ioi_mem_nhds (lt_periodLimit_of_mul_lt hA0 hB0 hAB)))
      let q₁ := δ / 2; let q₂ := max 1 M
      have h1 : (periodMap f g q₁ : EReal) < ((2 : ℝ) : EReal) :=
        hδp ⟨half_pos hδ, half_lt_self hδ⟩
      have h2 : ((2 : ℝ) : EReal) < (periodMap f g q₂ : EReal) := hM q₂ (le_max_right 1 M)
      rw [EReal.coe_lt_coe_iff] at h1 h2
      exact ⟨q₁, q₂, half_pos hδ, lt_of_lt_of_le zero_lt_one (le_max_left 1 M), h1.le, h2.le⟩
  obtain ⟨p₁, p₂, hp₁, hp₂, h1, h2⟩ := hp_br
  have hsub : Set.uIcc p₁ p₂ ⊆ Set.Ioi 0 := fun q hq ↦ by
    rcases le_total p₁ p₂ with h | h
    · rw [Set.uIcc_of_le h] at hq; exact hp₁.trans_le hq.1
    · rw [Set.uIcc_of_ge h] at hq; exact hp₂.trans_le hq.1
  obtain ⟨p, hpm, hp_eq⟩ := intermediate_value_uIcc
    ((continuousOn_periodMap hf hf_cont hF_top hg hg_cont hG_top).mono hsub)
    (Set.mem_uIcc.mpr (Or.inl ⟨h1, h2⟩))
  obtain ⟨x, y, hsol, _, _, hT, _, _, _⟩ :=
    exists_isSepHamSol_periodMap hf hf_cont hF_top hg hg_cont hG_top (hsub hpm)
  rw [hp_eq] at hT
  exact ⟨⟨x, y, hsol, hT⟩, ⟨x, isDDESSPS_of_isSepHamSol hf hf_cont.continuousOn hg hg_cont hsol hT⟩⟩

/-! ### 5. Non-Vacuity Witness and `0 · ∞` Indeterminate Counterexample -/

/-- Superlinear non-vacuity witness for `\label{thm:SPPScond}` with `f(x) = x + x^3` and `g = id`,
satisfying `a = 1`, `b = 1`, `A = ⊤`, `B = 1`, and `a * b < π² / 2 < A * B`. -/
theorem thm_SPPScond_superlinear_witness :
    let f : ℝ → ℝ := fun x ↦ x + x ^ 3
    OddSignCond f Set.univ ∧ Continuous f ∧ Tendsto (hamPotential f) atTop atTop ∧
      OddSignCond id Set.univ ∧ Continuous (id : ℝ → ℝ) ∧
      Tendsto (hamPotential id) atTop atTop ∧
      Tendsto (fun x : ℝ ↦ ((f x / x : ℝ) : EReal)) (𝓝[≠] 0) (𝓝 (1 : EReal)) ∧
      Tendsto (fun x : ℝ ↦ ((f x / x : ℝ) : EReal)) atTop (𝓝 (⊤ : EReal)) ∧
      Tendsto (fun y : ℝ ↦ ((id y / y : ℝ) : EReal)) (𝓝[≠] 0) (𝓝 (1 : EReal)) ∧
      Tendsto (fun y : ℝ ↦ ((id y / y : ℝ) : EReal)) atTop (𝓝 (1 : EReal)) ∧
      (1 : EReal) * (1 : EReal) < ((Real.pi ^ 2 / 2 : ℝ) : EReal) ∧
      ((Real.pi ^ 2 / 2 : ℝ) : EReal) < (⊤ : EReal) * (1 : EReal) ∧
      (∃ x y : ℝ → ℝ, IsSepHamSol f id Set.univ x y ∧
        IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦ (x t, y t)) p} 2) ∧
      (∃ x : ℝ → ℝ, IsDDESSPS f id Set.univ x) := by
  dsimp only; let f : ℝ → ℝ := fun x ↦ x + x ^ 3
  have hf_odd : OddSignCond f Set.univ :=
    ⟨isOpen_univ, convex_univ, Set.mem_univ 0, fun _ _ ↦ Set.mem_univ _,
      fun x _ ↦ by dsimp only [f]; ring, fun x _ hx ↦ by
        rw [show x * f x = x ^ 2 * (1 + x ^ 2) by dsimp only [f]; ring]
        exact mul_pos (sq_pos_of_ne_zero hx) (by positivity)⟩
  have hf_cont : Continuous f := continuous_id.add (continuous_pow 3)
  have hF_top : Tendsto (hamPotential f) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_hamPotential_id_atTop
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact intervalIntegral.integral_mono_on hx (continuous_id.intervalIntegrable 0 x)
      (hf_cont.intervalIntegrable 0 x) fun ξ hξ ↦ by
        dsimp only [f, id_eq]; linarith [pow_nonneg hξ.1 3]
  have hf_lim0 : Tendsto (fun x : ℝ ↦ ((f x / x : ℝ) : EReal)) (𝓝[≠] 0) (𝓝 (1 : EReal)) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 + x ^ 2) (𝓝[≠] 0) (𝓝 1) := by
      simpa only [zero_pow two_ne_zero, add_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds
    rw [show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, EReal.tendsto_coe]
    refine h1.congr' ?_; filter_upwards [self_mem_nhdsWithin] with x hx
    dsimp only [f]; rw [add_div, div_self hx, show x ^ 3 / x = x ^ 2 by field_simp [hx]]
  have hf_limTop : Tendsto (fun x : ℝ ↦ ((f x / x : ℝ) : EReal)) atTop (𝓝 (⊤ : EReal)) := by
    refine (EReal.tendsto_coe_atTop.comp
      ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop (tendsto_pow_atTop two_ne_zero))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp_def, f]
    rw [add_div, div_self hx.ne', show x ^ 3 / x = x ^ 2 by field_simp [hx.ne']]
  have hg_lim0 : Tendsto (fun y : ℝ ↦ ((id y / y : ℝ) : EReal)) (𝓝[≠] 0) (𝓝 (1 : EReal)) := by
    refine tendsto_const_nhds.congr' ?_; filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [id_eq, div_self hy, EReal.coe_one]
  have hg_limTop : Tendsto (fun y : ℝ ↦ ((id y / y : ℝ) : EReal)) atTop (𝓝 (1 : EReal)) := by
    refine tendsto_const_nhds.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    simp only [id_eq, div_self hy.ne', EReal.coe_one]
  have hlt1 : (1 : EReal) * (1 : EReal) < ((Real.pi ^ 2 / 2 : ℝ) : EReal) := by
    rw [mul_one, show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, EReal.coe_lt_coe_iff]
    nlinarith [Real.pi_gt_three]
  have hlt2 : ((Real.pi ^ 2 / 2 : ℝ) : EReal) < (⊤ : EReal) * (1 : EReal) := by
    rw [mul_one]; exact EReal.coe_lt_top _
  obtain ⟨hsol, hdde⟩ := thm_SPPScond hf_odd hf_cont hF_top oddSignCond_id continuous_id
    tendsto_hamPotential_id_atTop hf_lim0 hf_limTop hg_lim0 hg_limTop
    (by simp) (by simp) (Or.inl ⟨hlt1, hlt2⟩)
  exact ⟨hf_odd, hf_cont, hF_top, oddSignCond_id, continuous_id, tendsto_hamPotential_id_atTop,
    hf_lim0, hf_limTop, hg_lim0, hg_limTop, hlt1, hlt2, hsol, hdde⟩

private noncomputable abbrev indetF (x : ℝ) : ℝ :=
  if |x| ≤ 1 then 1000 * x ^ 3 else 1000 * x

private noncomputable abbrev indetG (y : ℝ) : ℝ :=
  if |y| ≤ 1 then (2000 / 3 : ℝ) * (if 0 ≤ y then 1 else -1) * |y| ^ (1 / 3 : ℝ)
  else (2000 / 3 : ℝ) * y

private lemma indetF_oddSign : OddSignCond indetF Set.univ :=
  ⟨isOpen_univ, convex_univ, Set.mem_univ 0, fun _ _ ↦ Set.mem_univ _,
    fun x _ ↦ by dsimp only [indetF]; rw [abs_neg]; split_ifs <;> ring, fun x _ hx ↦ by
      dsimp only [indetF]; split_ifs
      · rw [show x * (1000 * x ^ 3) = 1000 * (x ^ 2) ^ 2 by ring]
        exact mul_pos (by norm_num) (sq_pos_of_ne_zero (sq_pos_of_ne_zero hx).ne')
      · rw [show x * (1000 * x) = 1000 * x ^ 2 by ring]
        exact mul_pos (by norm_num) (sq_pos_of_ne_zero hx)⟩

private lemma indetF_cont : Continuous indetF :=
  continuous_if_le continuous_abs continuous_const
    (continuous_const.mul (continuous_pow 3)).continuousOn
    (continuous_const.mul continuous_id).continuousOn fun x hx ↦ by
      rcases abs_eq zero_le_one |>.mp hx with rfl | rfl <;> norm_num

private lemma indetF_hamPotential_unit {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    hamPotential indetF x = 250 * x ^ 4 := by
  rw [hamPotential_def, intervalIntegral.integral_congr (fun ξ hξ ↦ by
    rw [Set.uIcc_of_le hx] at hξ
    simp only [indetF, abs_of_nonneg hξ.1, hξ.2.trans hx1, ↓reduceIte] :
    ∀ ξ ∈ Set.uIcc 0 x, indetF ξ = 1000 * ξ ^ 3),
    intervalIntegral.integral_const_mul, integral_pow, zero_pow (by norm_num), sub_zero]; ring

private lemma indetF_hamPotential_nn {x : ℝ} (hx : 0 ≤ x) :
    hamPotential indetF x = if x ≤ 1 then 250 * x ^ 4 else 500 * x ^ 2 - 250 := by
  split_ifs with hx1
  · exact indetF_hamPotential_unit hx hx1
  · have h1 : (1 : ℝ) ≤ x := le_of_not_ge hx1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (indetF_cont.intervalIntegrable (μ := volume) 0 1)
      (indetF_cont.intervalIntegrable (μ := volume) 1 x)
    have hp1 : (∫ ξ in (0 : ℝ)..1, indetF ξ) = 250 := by
      simpa [hamPotential_def] using indetF_hamPotential_unit zero_le_one le_rfl
    have hp2 : (∫ ξ in (1 : ℝ)..x, indetF ξ) = 500 * x ^ 2 - 500 := by
      rw [intervalIntegral.integral_congr (fun ξ hξ ↦ by
        rw [Set.uIcc_of_le h1] at hξ; rcases eq_or_lt_of_le hξ.1 with rfl | hgt
        · simp only [indetF, abs_one, le_refl, ↓reduceIte, one_pow, mul_one]
        · simp only [indetF, abs_of_pos (zero_lt_one.trans hgt), not_le.mpr hgt, ↓reduceIte] :
        ∀ ξ ∈ Set.uIcc (1 : ℝ) x, indetF ξ = 1000 * ξ),
        intervalIntegral.integral_const_mul, integral_id]; ring
    rw [hamPotential_def, ← hsplit, hp1, hp2]; ring

private lemma indetG_oddSign : OddSignCond indetG Set.univ := by
  refine ⟨isOpen_univ, convex_univ, Set.mem_univ 0, fun _ _ ↦ Set.mem_univ _, fun y _ ↦ ?_,
    fun y _ hy ↦ ?_⟩
  · dsimp only [indetG]; rw [abs_neg]
    rcases lt_trichotomy y 0 with hyn | rfl | hyp
    · simp only [not_le.mpr hyn, (neg_pos.mpr hyn).le, ↓reduceIte]; split_ifs <;> ring
    · simp only [neg_zero, abs_zero, zero_le_one, ↓reduceIte, le_refl,
        Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), mul_zero, neg_zero]
    · simp only [hyp.le, not_le.mpr (neg_lt_zero.mpr hyp), ↓reduceIte]; split_ifs <;> ring
  · dsimp only [indetG]; split_ifs with h1 h0
    · have hp := lt_of_le_of_ne h0 hy.symm; rw [abs_of_pos hp]
      exact mul_pos hp (mul_pos (by positivity) (Real.rpow_pos_of_pos hp _))
    · have hr : 0 < |y| ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (abs_pos.mpr hy) _
      rw [show y * ((2000 / 3 : ℝ) * -1 * |y| ^ (1 / 3 : ℝ)) =
        (-y) * (2000 / 3 : ℝ) * |y| ^ (1 / 3 : ℝ) by ring]
      exact mul_pos (mul_pos (neg_pos.mpr (not_le.mp h0)) (by norm_num)) hr
    · rw [show y * ((2000 / 3 : ℝ) * y) = (2000 / 3 : ℝ) * y ^ 2 by ring]
      exact mul_pos (by norm_num) (sq_pos_of_ne_zero hy)

private lemma indetG_cont : Continuous indetG := by
  let h_in : ℝ → ℝ := fun y ↦ (2000 / 3 : ℝ) * (if 0 ≤ y then 1 else -1) * |y| ^ (1 / 3 : ℝ)
  have h_eq : h_in = fun y ↦ if 0 ≤ y then (2000 / 3 : ℝ) * y ^ (1 / 3 : ℝ)
      else -((2000 / 3 : ℝ) * (-y) ^ (1 / 3 : ℝ)) := by
    ext y; dsimp only [h_in]; split_ifs with hy
    · rw [abs_of_nonneg hy, mul_one]
    · rw [abs_of_neg (not_le.mp hy)]; ring
  have h_cont : Continuous h_in := by
    rw [h_eq]
    refine continuous_if_le continuous_const continuous_id
      (continuous_const.mul (Real.continuous_rpow_const (by norm_num))).continuousOn
      (continuous_const.mul ((Real.continuous_rpow_const (by norm_num)).comp
        continuous_neg)).neg.continuousOn fun y hy ↦ by
      rw [← hy, neg_zero, Real.zero_rpow (by norm_num)]; ring
  refine continuous_if_le continuous_abs continuous_const h_cont.continuousOn
    (continuous_const.mul continuous_id).continuousOn fun y hy ↦ ?_
  change h_in y = (2000 / 3 : ℝ) * y; dsimp only [h_in]
  rcases abs_eq zero_le_one |>.mp hy with rfl | rfl <;> norm_num

private lemma indetG_hamPotential_unit {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    hamPotential indetG y = 500 * y ^ (4 / 3 : ℝ) := by
  rw [hamPotential_def, intervalIntegral.integral_congr (fun ξ hξ ↦ by
    rw [Set.uIcc_of_le hy] at hξ
    simp only [indetG, abs_of_nonneg hξ.1, hξ.2.trans hy1, ↓reduceIte, hξ.1, mul_one] :
    ∀ ξ ∈ Set.uIcc 0 y, indetG ξ = (2000 / 3 : ℝ) * ξ ^ (1 / 3 : ℝ)),
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
    show (1 / 3 : ℝ) + 1 = 4 / 3 by norm_num, Real.zero_rpow (by norm_num), sub_zero]; ring

private lemma indetG_hamPotential_nn {y : ℝ} (hy : 0 ≤ y) :
    hamPotential indetG y =
      if y ≤ 1 then 500 * y ^ (4 / 3 : ℝ) else (1000 / 3 : ℝ) * y ^ 2 + 500 / 3 := by
  split_ifs with hy1
  · exact indetG_hamPotential_unit hy hy1
  · have h1 : (1 : ℝ) ≤ y := le_of_not_ge hy1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (indetG_cont.intervalIntegrable (μ := volume) 0 1)
      (indetG_cont.intervalIntegrable (μ := volume) 1 y)
    have hp1 : (∫ ξ in (0 : ℝ)..1, indetG ξ) = 500 := by
      simpa [hamPotential_def] using indetG_hamPotential_unit zero_le_one le_rfl
    have hp2 : (∫ ξ in (1 : ℝ)..y, indetG ξ) = (1000 / 3 : ℝ) * y ^ 2 - 1000 / 3 := by
      rw [intervalIntegral.integral_congr (fun ξ hξ ↦ by
        rw [Set.uIcc_of_le h1] at hξ; rcases eq_or_lt_of_le hξ.1 with rfl | hgt
        · simp only [indetG, abs_one, le_refl, ↓reduceIte, zero_le_one, mul_one, Real.one_rpow]
        · simp only [indetG, abs_of_pos (zero_lt_one.trans hgt), not_le.mpr hgt, ↓reduceIte] :
        ∀ ξ ∈ Set.uIcc (1 : ℝ) y, indetG ξ = (2000 / 3 : ℝ) * ξ),
        intervalIntegral.integral_const_mul, integral_id]; ring
    rw [hamPotential_def, ← hsplit, hp1, hp2]; ring

private lemma indetF_tendsto_top : Tendsto (hamPotential indetF) atTop atTop := by
  refine (((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num : (0 : ℝ) < 500)).atTop_add
    (tendsto_const_nhds (x := (-250 : ℝ)))).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [indetF_hamPotential_nn (zero_le_one.trans hx.le),
    ite_eq_right_iff.mpr fun n ↦ (not_le.mpr hx n).elim]; ring

private lemma indetG_tendsto_top : Tendsto (hamPotential indetG) atTop atTop := by
  refine (((tendsto_pow_atTop two_ne_zero).const_mul_atTop
    (by norm_num : (0 : ℝ) < 1000 / 3)).atTop_add
      (tendsto_const_nhds (x := (500 / 3 : ℝ)))).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
  rw [indetG_hamPotential_nn (zero_le_one.trans hy.le),
    ite_eq_right_iff.mpr fun n ↦ (not_le.mpr hy n).elim]

private lemma indetF_lower {ξ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 ≤ η)
    (hle : hamPotential indetG η ≤ 2 * hamPotential indetF ξ) : 250 * η ≤ 2 * indetF ξ := by
  have hF := indetF_hamPotential_nn hξ; have hG := indetG_hamPotential_nn hη
  dsimp only [indetF]; rw [abs_of_nonneg hξ]; split_ifs at hF ⊢ with hξ1
  · have hη1 : η ≤ 1 := by
      by_contra hgt; push Not at hgt
      rw [ite_eq_right_iff.mpr fun n ↦ (not_le.mpr hgt n).elim] at hG
      nlinarith [pow_le_one₀ hξ hξ1 (n := 4), show 1 ≤ η ^ 2 by nlinarith]
    rw [ite_eq_left_iff.mpr fun n ↦ (n hη1).elim] at hG
    have hr : (ξ ^ 3) ^ (4 / 3 : ℝ) = ξ ^ 4 := by
      rw [← Real.rpow_natCast ξ 3, ← Real.rpow_mul hξ]; norm_num
    have hpow := (Real.rpow_le_rpow_iff hη (pow_nonneg hξ 3) (by norm_num : (0 : ℝ) < 4 / 3)).mp
      (by rw [hr]; linarith)
    linarith
  · rcases le_or_gt η 1 with hη1 | hη1
    · linarith [not_le.mp hξ1]
    · rw [ite_eq_right_iff.mpr fun n ↦ (not_le.mpr hη1 n).elim] at hG
      have hsq : η ^ 2 ≤ (8 * ξ) ^ 2 := by nlinarith
      nlinarith [show η ≤ 8 * ξ by nlinarith]

private lemma indetG_lower {ξ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 ≤ η)
    (hle : 2 * hamPotential indetF ξ ≤ hamPotential indetG η) : 250 * ξ ≤ indetG η := by
  have hF := indetF_hamPotential_nn hξ; have hG := indetG_hamPotential_nn hη
  simp only [indetG, abs_of_nonneg hη, hη, ↓reduceIte, mul_one]; split_ifs at hG ⊢ with hη1
  · have hξ1 : ξ ≤ 1 := by
      by_contra hgt; push Not at hgt
      rw [ite_eq_right_iff.mpr fun n ↦ (not_le.mpr hgt n).elim] at hF
      have hpow : η ^ (4 / 3 : ℝ) ≤ 1 := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow hη hη1 (by norm_num : (0 : ℝ) ≤ 4 / 3)
      nlinarith [show 1 ≤ ξ ^ 2 by nlinarith]
    rw [ite_eq_left_iff.mpr fun n ↦ (n hξ1).elim] at hF
    have hpow : ξ ^ (4 : ℝ) ≤ (η ^ (1 / 3 : ℝ)) ^ (4 : ℝ) := by
      rw [← Real.rpow_mul hη, show (1 / 3 : ℝ) * 4 = 4 / 3 by norm_num,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; linarith
    linarith [(Real.rpow_le_rpow_iff hξ (Real.rpow_nonneg hη _) (by norm_num : (0 : ℝ) < 4)).mp
      hpow]
  · rcases le_or_gt ξ 1 with hξ1 | hξ1
    · linarith [not_le.mp hη1]
    · rw [ite_eq_right_iff.mpr fun n ↦ (not_le.mpr hξ1 n).elim] at hF
      have hsq : ξ ^ 2 ≤ η ^ 2 := by nlinarith [show 1 ≤ η ^ 2 by nlinarith [not_le.mp hη1]]
      nlinarith [show ξ ≤ η by nlinarith]

private lemma periodMap_indet_lt_two {p : ℝ} (hp : 0 < p) : periodMap indetF indetG p < 2 := by
  let T := periodMap indetF indetG p
  obtain ⟨x, y, hsol, _, hy0, hxqtr, hyqtr, hx_anti, hy_mono, _, _, hE⟩ :=
    quarter_orbit_bounds indetF_oddSign indetF_cont indetF_tendsto_top
      indetG_oddSign indetG_cont indetG_tendsto_top hp
  have hT_pos := periodMap_pos indetF_oddSign indetF_cont indetF_tendsto_top
    indetG_oddSign indetG_cont indetG_tendsto_top hp
  let E := p ^ 2 / 2; have hE_pos : 0 < E := by positivity
  have hG_qtr : hamPotential indetG (y (T / 4)) = E := by
    have h := hE (T / 4); rw [hxqtr, hamPotential_zero, mul_zero, add_zero] at h; exact h
  have hc_G : Continuous (hamPotential indetG) := continuous_iff_continuousAt.mpr fun z ↦
    (hasDerivAt_hamPotential indetG_cont.continuousOn isOpen_univ convex_univ
      (Set.mem_univ 0) (Set.mem_univ z)).continuousAt
  obtain ⟨t_star, ht_star_m, hGt⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ T / 4)
    (hc_G.comp hsol.continuous_snd).continuousOn
    ⟨by change hamPotential indetG (y 0) ≤ E / 2; rw [hy0, hamPotential_zero]; linarith,
      by change E / 2 ≤ hamPotential indetG (y (T / 4)); rw [hG_qtr]; linarith⟩
  change hamPotential indetG (y t_star) = E / 2 at hGt
  have ht_pos : 0 < t_star := lt_of_le_of_ne ht_star_m.1 fun e ↦ by
    rw [← e, hy0, hamPotential_zero] at hGt; linarith
  have ht_lt : t_star < T / 4 := lt_of_le_of_ne ht_star_m.2 fun e ↦ by
    rw [e, hG_qtr] at hGt; linarith
  have hx_nn : ∀ t ∈ Set.Icc (0 : ℝ) (T / 4), 0 ≤ x t := fun t ht ↦
    hxqtr ▸ hx_anti.antitoneOn ht ⟨by positivity, le_rfl⟩ ht.2
  have hy_nn : ∀ t ∈ Set.Icc (0 : ℝ) (T / 4), 0 ≤ y t := fun t ht ↦
    hy0 ▸ hy_mono.monotoneOn ⟨le_rfl, by positivity⟩ ht ht.1
  have hy_star_pos : 0 < y t_star := hy0 ▸ hy_mono ⟨le_rfl, by positivity⟩ ht_star_m ht_pos
  have hx_star_pos : 0 < x t_star := hxqtr ▸ hx_anti ht_star_m ⟨by positivity, le_rfl⟩ ht_lt
  have hG_m := (strictMonoOn_hamPotential_nonneg indetG_oddSign indetG_cont.continuousOn).monotoneOn
  have hmv1 := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc 0 t_star)
    hsol.continuous_snd.continuousOn
    (fun t _ ↦ (hsol.hasDerivAt_snd t).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      have hh : t ∈ Set.Icc 0 (T / 4) :=
        ⟨(interior_subset ht).1, (interior_subset ht).2.trans ht_lt.le⟩
      have hG_le := hG_m ⟨Set.mem_univ _, hy_nn t hh⟩ ⟨Set.mem_univ _, hy_nn t_star ht_star_m⟩
        (hy_mono.monotoneOn hh ht_star_m (interior_subset ht).2)
      have htE := hE t; dsimp only [E] at hGt; rw [(hsol.hasDerivAt_snd t).deriv]
      exact indetF_lower (hx_nn t hh) hy_star_pos.le (by linarith))
    0 ⟨le_rfl, ht_pos.le⟩ t_star ⟨ht_pos.le, le_rfl⟩ ht_pos.le
  rw [hy0, sub_zero, sub_zero] at hmv1
  have ht1 : t_star ≤ 1 / 250 := by nlinarith
  have hmv2 := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc t_star (T / 4))
    hsol.continuous_fst.neg.continuousOn
    (fun t _ ↦ (hsol.hasDerivAt_fst t).neg.differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      have hh : t ∈ Set.Icc 0 (T / 4) :=
        ⟨ht_pos.le.trans (interior_subset ht).1, (interior_subset ht).2⟩
      have hG_ge := hG_m ⟨Set.mem_univ _, hy_nn t_star ht_star_m⟩ ⟨Set.mem_univ _, hy_nn t hh⟩
        (hy_mono.monotoneOn ht_star_m hh (interior_subset ht).1)
      have htE := hE t_star; dsimp only [E] at hGt
      rw [(hsol.hasDerivAt_fst t).neg.deriv, neg_neg]
      exact indetG_lower hx_star_pos.le (hy_nn t hh) (by linarith))
    t_star ⟨le_rfl, ht_lt.le⟩ (T / 4) ⟨ht_lt.le, le_rfl⟩ ht_lt.le
  change 250 * x t_star * (T / 4 - t_star) ≤ -x (T / 4) - -x t_star at hmv2
  rw [hxqtr, neg_zero, zero_sub, neg_neg] at hmv2
  have ht2 : T / 4 - t_star ≤ 1 / 250 := by nlinarith
  linarith

private lemma no_period2_of_indet :
    ¬ ∃ x y : ℝ → ℝ, IsSepHamSol indetF indetG Set.univ x y ∧
      IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦ (x t, y t)) p} 2 := by
  rintro ⟨x_raw, y_raw, hsol_raw, hT_raw⟩
  have hx_per_raw : Function.Periodic x_raw 2 :=
    fun u ↦ congrArg Prod.fst ((isLeast_periodic_periodic hT_raw) u)
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_two⟩
    hsol_raw.continuous_fst.continuousOn
  have ht_max_g : IsMaxOn x_raw Set.univ t_max := fun t _ ↦ by
    let k : ℤ := ⌊t / 2⌋
    have hs : t - (k : ℝ) * 2 ∈ Set.Icc (0 : ℝ) 2 :=
      ⟨sub_nonneg.mpr (by have := Int.floor_le (t / 2); linarith),
       by have := Int.lt_floor_add_one (t / 2); linarith⟩
    change x_raw t ≤ x_raw t_max; rw [(hx_per_raw.sub_int_mul_eq k).symm]; exact ht_max hs
  have hy_max : y_raw t_max = 0 := by
    have hd0 : deriv x_raw t_max = 0 := (ht_max_g.isLocalMax Filter.univ_mem).deriv_eq_zero
    rw [(hsol_raw.hasDerivAt_fst t_max).deriv] at hd0
    exact (indetG_oddSign.eq_zero_iff (Set.mem_univ _)).mp (by linarith)
  let x := fun t ↦ x_raw (t + t_max); let y := fun t ↦ y_raw (t + t_max)
  have hsol := hsol_raw.shift t_max; have hT := isLeast_periodic_shift hT_raw t_max
  have hy0 : y 0 = 0 := by simpa only [y, zero_add] using hy_max
  have hanti := hsol.half_period_antiperiodic indetF_oddSign indetF_cont.continuousOn
    indetG_oddSign indetG_cont hT
  have hx0_pos : 0 < x 0 := by
    by_contra hle; push Not at hle
    have hx_le : ∀ t : ℝ, x t ≤ 0 := fun t ↦ (ht_max_g (Set.mem_univ (t + t_max))).trans
      ((show x 0 = x_raw t_max by simp only [x, zero_add]) ▸ hle)
    have hx_zero : x = fun _ ↦ 0 := funext fun t ↦ by
      have ha : x (t + 2 / 2) = -x t := (hanti t).1; linarith [hx_le t, hx_le (t + 2 / 2)]
    have hTx := (isLeast_periodic_pair_iff_fst_of_isSepHamSol indetF_cont.continuousOn isOpen_univ
      convex_univ (Set.mem_univ 0) indetG_oddSign indetG_cont hsol 2).mp hT
    change IsLeast {p | 0 < p ∧ Function.Periodic x p} 2 at hTx
    rw [hx_zero] at hTx; exact not_isLeast_periodic_const 0 2 zero_lt_two hTx
  let p := uCoord indetF (x 0)
  have hp : 0 < p := (uCoord_pos_iff indetF_oddSign indetF_cont (x 0)).mpr hx0_pos
  obtain ⟨x', y', hsol', hx'0, hy'0, hT', _, _, _⟩ := exists_isSepHamSol_periodMap
    indetF_oddSign indetF_cont indetF_tendsto_top indetG_oddSign indetG_cont indetG_tendsto_top hp
  have hx_eq0 : x' 0 = x 0 := hx'0.trans (xOfU_uCoord indetF_oddSign indetF_cont (x 0))
  obtain ⟨rfl, rfl⟩ := hsol'.eq_of_eq_at_of_oddSignCond indetF_oddSign indetF_cont.continuousOn
    indetG_oddSign indetG_cont hsol hx_eq0 (hy'0.trans hy0.symm)
  have heq : periodMap indetF indetG p = 2 := le_antisymm (hT'.2 hT.1) (hT.2 hT'.1)
  linarith [periodMap_indet_lt_two hp]

/-- Explicit counterexample showing the necessity of `¬ (a = 0 ∧ b = ⊤)` in `\label{thm:SPPScond}`
(`main.tex:562-570`): for `f(x) = 1000 x³` (`|x| ≤ 1`), `1000 x` (`|x| > 1`) and
`g(y) = (2000 / 3) sgn(y) |y|^{1/3}` (`|y| ≤ 1`), `(2000 / 3) y` (`|y| > 1`), all of `(f1-3)`,
`(g1-3)`, `(H1-2)` hold with `a = 0`, `b = ⊤`, `A = 1000`, `B = 2000 / 3` and
`a * b = 0 < π² / 2 < A * B` in `EReal`, yet no minimal period-`2` closed orbit or SSPS exists. -/
theorem thm_SPPScond_indeterminate_counterexample :
    let f : ℝ → ℝ := fun x ↦ if |x| ≤ 1 then 1000 * x ^ 3 else 1000 * x
    let g : ℝ → ℝ := fun y ↦
      if |y| ≤ 1 then (2000 / 3 : ℝ) * (if 0 ≤ y then 1 else -1) * |y| ^ (1 / 3 : ℝ)
      else (2000 / 3 : ℝ) * y
    OddSignCond f Set.univ ∧ Continuous f ∧ Tendsto (hamPotential f) atTop atTop ∧
      OddSignCond g Set.univ ∧ Continuous g ∧ Tendsto (hamPotential g) atTop atTop ∧
      Tendsto (fun x : ℝ ↦ ((f x / x : ℝ) : EReal)) (𝓝[≠] 0) (𝓝 (0 : EReal)) ∧
      Tendsto (fun x : ℝ ↦ ((f x / x : ℝ) : EReal)) atTop (𝓝 (1000 : EReal)) ∧
      Tendsto (fun y : ℝ ↦ ((g y / y : ℝ) : EReal)) (𝓝[≠] 0) (𝓝 (⊤ : EReal)) ∧
      Tendsto (fun y : ℝ ↦ ((g y / y : ℝ) : EReal)) atTop (𝓝 ((2000 / 3 : ℝ) : EReal)) ∧
      (0 : EReal) * (⊤ : EReal) < ((Real.pi ^ 2 / 2 : ℝ) : EReal) ∧
      ((Real.pi ^ 2 / 2 : ℝ) : EReal) < (1000 : EReal) * ((2000 / 3 : ℝ) : EReal) ∧
      (¬ ∃ x y : ℝ → ℝ, IsSepHamSol f g Set.univ x y ∧
        IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦ (x t, y t)) p} 2) ∧
      (¬ ∃ x : ℝ → ℝ, IsDDESSPS f g Set.univ x) := by
  dsimp only
  have hf_lim0 : Tendsto (fun x : ℝ ↦ ((indetF x / x : ℝ) : EReal)) (𝓝[≠] 0) (𝓝 (0 : EReal)) := by
    rw [← EReal.coe_zero, EReal.tendsto_coe]
    have hq : Tendsto (fun x : ℝ ↦ 1000 * x ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_pow two_ne_zero, mul_zero] using ((tendsto_const_nhds (x := (1000 : ℝ))).mul
        ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds
    refine hq.congr' ?_; filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with x hx hb
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hb
    dsimp only [indetF]; rw [ite_eq_left_iff.mpr fun n ↦ (n hb.le).elim]; field_simp [hx]
  have hf_limTop : Tendsto (fun x : ℝ ↦ ((indetF x / x : ℝ) : EReal)) atTop (𝓝 (1000 : EReal)) := by
    rw [show (1000 : EReal) = ((1000 : ℝ) : EReal) from rfl, EReal.tendsto_coe]
    refine tendsto_const_nhds.congr' ?_; filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    dsimp only [indetF]
    rw [ite_eq_right_iff.mpr fun n ↦ (not_le.mpr hx (abs_of_pos (zero_lt_one.trans hx) ▸ n)).elim]
    field_simp [(zero_lt_one.trans hx).ne']
  have hg_lim0 : Tendsto (fun y : ℝ ↦ ((indetG y / y : ℝ) : EReal)) (𝓝[≠] 0) (𝓝 (⊤ : EReal)) := by
    have hpow : Tendsto (fun y : ℝ ↦ |y| ^ (2 / 3 : ℝ)) (𝓝[≠] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun y : ℝ ↦ |y| ^ (2 / 3 : ℝ)) :=
          (Real.continuous_rpow_const (by norm_num)).comp continuous_abs
        simpa only [abs_zero, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] using
          (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact Real.rpow_pos_of_pos (abs_pos.mpr hy) _
    refine (EReal.tendsto_coe_atTop.comp
      (hpow.inv_tendsto_nhdsGT_zero.const_mul_atTop (by norm_num : (0 : ℝ) < 2000 / 3))).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with y hy hb
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hb
    dsimp only [Function.comp_def, Pi.inv_apply, indetG]
    rw [ite_eq_left_iff.mpr fun n ↦ (n hb.le).elim]; congr 1
    rcases lt_or_gt_of_ne hy with hyn | hyp
    · rw [ite_eq_right_iff.mpr fun n ↦ (not_le.mpr hyn n).elim, abs_of_neg hyn]
      have hsub : (-y) ^ (1 / 3 : ℝ) * (-y) ^ (2 / 3 : ℝ) = -y := by
        rw [← Real.rpow_add (neg_pos.mpr hyn)]; norm_num
      field_simp [hyn.ne, (Real.rpow_pos_of_pos (neg_pos.mpr hyn) (2 / 3 : ℝ)).ne']; linarith
    · rw [ite_eq_left_iff.mpr fun n ↦ (n hyp.le).elim, abs_of_pos hyp]
      have hsub : y ^ (1 / 3 : ℝ) * y ^ (2 / 3 : ℝ) = y := by rw [← Real.rpow_add hyp]; norm_num
      field_simp [hyp.ne', (Real.rpow_pos_of_pos hyp (2 / 3 : ℝ)).ne']; linarith
  have hg_limTop :
      Tendsto (fun y : ℝ ↦ ((indetG y / y : ℝ) : EReal)) atTop (𝓝 ((2000 / 3 : ℝ) : EReal)) := by
    rw [EReal.tendsto_coe]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    dsimp only [indetG]
    rw [ite_eq_right_iff.mpr fun n ↦ (not_le.mpr hy (abs_of_pos (zero_lt_one.trans hy) ▸ n)).elim]
    field_simp [(zero_lt_one.trans hy).ne']
  have hlt1 : (0 : EReal) * (⊤ : EReal) < ((Real.pi ^ 2 / 2 : ℝ) : EReal) := by
    rw [EReal.zero_mul]; exact EReal.coe_pos.mpr (by positivity)
  have hlt2 : ((Real.pi ^ 2 / 2 : ℝ) : EReal) < (1000 : EReal) * ((2000 / 3 : ℝ) : EReal) := by
    rw [show (1000 : EReal) = ((1000 : ℝ) : EReal) from rfl, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  exact ⟨indetF_oddSign, indetF_cont, indetF_tendsto_top, indetG_oddSign, indetG_cont,
    indetG_tendsto_top, hf_lim0, hf_limTop, hg_lim0, hg_limTop, hlt1, hlt2, no_period2_of_indet,
    fun ⟨x, hx⟩ ↦ no_period2_of_indet ⟨x, fun t ↦ ∫ s in (0 : ℝ)..1, indetF (x (t - s)),
      isSepHamSol_of_isDDESSPS indetF_oddSign indetF_cont.continuousOn hx⟩⟩

end Papers.arxiv_2207_13615

end
