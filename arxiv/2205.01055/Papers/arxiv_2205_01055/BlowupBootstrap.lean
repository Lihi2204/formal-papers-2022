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

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Papers.arxiv_2205_01055.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# M-Type ODE Blowup Bootstrap and Compactly Supported Gaussian-Cutoff Witnesses

Explicit computable finite-time blowup horizon `mTypeBlowupHorizon`, a four-stage second-order
differential inequality blowup theorem (`le_mTypeBlowupHorizon_of_second_order_ineq`) keeping the
exact `(t + X)` denominator, and smooth compactly supported Gaussian-cutoff Cauchy data witnesses
(`unitSupportBump`, `compactGaussianBump`) on `(-1, 1)`.

## Main declarations

- **Explicit M-type blowup horizon and 4-stage ODE bootstrap**:
  `Papers.arxiv_2205_01055.mTypeBlowupHorizon`,
  `Papers.arxiv_2205_01055.mTypeBlowupHorizon_def`,
  `Papers.arxiv_2205_01055.half_sub_lt_mTypeBlowupHorizon`,
  `Papers.arxiv_2205_01055.mTypeBlowupHorizon_pos`,
  `Papers.arxiv_2205_01055.lt_mTypeBlowupHorizon_of_second_order_ineq`,
  `Papers.arxiv_2205_01055.le_mTypeBlowupHorizon_of_second_order_ineq`.
- **Compactly supported Gaussian-cutoff Cauchy data witnesses**:
  `Papers.arxiv_2205_01055.unitSupportBump`,
  `Papers.arxiv_2205_01055.unitSupportBump_rIn`,
  `Papers.arxiv_2205_01055.unitSupportBump_rOut`,
  `Papers.arxiv_2205_01055.compactGaussianBump`,
  `Papers.arxiv_2205_01055.compactGaussianBump_def`,
  `Papers.arxiv_2205_01055.compactGaussianBump_apply`,
  `Papers.arxiv_2205_01055.contDiff_compactGaussianBump`,
  `Papers.arxiv_2205_01055.compactGaussianBump_eq_zero_of_one_le_abs`,
  `Papers.arxiv_2205_01055.compactGaussianBump_nonneg`,
  `Papers.arxiv_2205_01055.compactGaussianBump_eq_exp_of_abs_le_half`,
  `Papers.arxiv_2205_01055.compactGaussianBump_zero`,
  `Papers.arxiv_2205_01055.deriv_compactGaussianBump_zero`,
  `Papers.arxiv_2205_01055.deriv_deriv_compactGaussianBump_zero`,
  `Papers.arxiv_2205_01055.vTypeEnergy_zero_compactGaussianBump_ne_zero`,
  `Papers.arxiv_2205_01055.edgeWaveMoment_zero_compactGaussianBump_nonneg`,
  `Papers.arxiv_2205_01055.integral_edgeWaveMoment_zero_compactGaussianBump_pos`,
  `Papers.arxiv_2205_01055.deriv_neg_compactGaussianBump_zero`,
  `Papers.arxiv_2205_01055.deriv_deriv_neg_compactGaussianBump_zero`.

## Source correspondence

`main.tex` (`arXiv:2205.01055`):
- `\label{eq:lem2}`, `\label{eq:181}`–`\label{eq:exp}` (lines 842–987,
  `\label{thm:t1}` and `\label{lem:3}`, adapting Rammaha's Lemma 1 with the exact `(t + X)`
  denominator): `mTypeBlowupHorizon`, `mTypeBlowupHorizon_def`,
  `half_sub_lt_mTypeBlowupHorizon`, `mTypeBlowupHorizon_pos`,
  `le_mTypeBlowupHorizon_of_second_order_ineq`.
- `\label{fig:u}`, `\label{fig:allm}`
  (lines 290–297, 467–509, smooth compactly supported Gaussian-cutoff initial velocity witnesses):
  `unitSupportBump`, `compactGaussianBump`, `contDiff_compactGaussianBump`,
  `compactGaussianBump_eq_zero_of_one_le_abs`, `compactGaussianBump_nonneg`,
  `compactGaussianBump_eq_exp_of_abs_le_half`, `compactGaussianBump_zero`,
  `deriv_compactGaussianBump_zero`, `deriv_deriv_compactGaussianBump_zero`,
  `vTypeEnergy_zero_compactGaussianBump_ne_zero`,
  `edgeWaveMoment_zero_compactGaussianBump_nonneg`,
  `integral_edgeWaveMoment_zero_compactGaussianBump_pos`,
  `deriv_neg_compactGaussianBump_zero`, `deriv_deriv_neg_compactGaussianBump_zero`.

## Formalization notes

In `main.tex` line 890, the proof drops the
`(t + X)` factor from `\label{eq:lem2}` (line 844) and writes `t^2` in place of `(t - X_1)^2`.
`le_mTypeBlowupHorizon_of_second_order_ineq` establishes the finite-time blowup bound using the
exact `(t + X)` denominator and `(t - X_1)^2` factor. The numerical figures truncate an uncutoff
Gaussian to `[-\pi, \pi]`; `compactGaussianBump` provides a $C_c^\infty((-1, 1))$ witness
satisfying the compact-support, nonnegativity, positivity, and curvature hypotheses.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01055

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff Topology

/-! ### 1. Explicit Computable M-Type Blowup Horizon -/

section BlowupHorizon

/-- Explicit computable upper bound on the lifespan of a classical second-order differential
inequality trajectory with positive forcing $\varepsilon > 0$ and quadratic growth weighted by
$(t - X_1)^{-2} (t + X)^{-1}$ past $X_1 = (X - X_0) / 2$. -/
def mTypeBlowupHorizon (X₀ X ε : ℝ) : ℝ :=
  let X₁ := (X - X₀) / 2
  let L := X₁ + X
  let κ := 1 / (4 * X₁ ^ 2)
  let c₃ := κ * ε ^ 2 / 192
  let μ := Real.sqrt (κ * c₃)
  let A := 2 * ε * L ^ 2
  let c₄ := Real.sqrt (A * μ ^ 6 / 92160)
  let K := κ * c₄
  let C₀ := (20 / K) ^ 2
  let Y₀ := 8 * ε * L ^ 2
  let V₀ := 4 * ε * L
  let B := max 1 (C₀ / Y₀ + 4 * C₀ / V₀ + 1)
  X₁ + 4 * L + B + 1

/-- Definitional formula for `mTypeBlowupHorizon`. -/
theorem mTypeBlowupHorizon_def (X₀ X ε : ℝ) :
    mTypeBlowupHorizon X₀ X ε =
      let X₁ := (X - X₀) / 2
      let L := X₁ + X
      let κ := 1 / (4 * X₁ ^ 2)
      let c₃ := κ * ε ^ 2 / 192
      let μ := Real.sqrt (κ * c₃)
      let A := 2 * ε * L ^ 2
      let c₄ := Real.sqrt (A * μ ^ 6 / 92160)
      let K := κ * c₄
      let C₀ := (20 / K) ^ 2
      let Y₀ := 8 * ε * L ^ 2
      let V₀ := 4 * ε * L
      let B := max 1 (C₀ / Y₀ + 4 * C₀ / V₀ + 1)
      X₁ + 4 * L + B + 1 := by rfl

/-- For $0 < X_0 < X$ and $\varepsilon > 0$, the starting time $(X - X_0) / 2$ lies strictly below
`mTypeBlowupHorizon X₀ X ε`. -/
theorem half_sub_lt_mTypeBlowupHorizon {X₀ X ε : ℝ}
    (hX₀ : 0 < X₀) (hX : X₀ < X) (hε : 0 < ε) :
    (X - X₀) / 2 < mTypeBlowupHorizon X₀ X ε := by
  rw [mTypeBlowupHorizon_def]
  extract_lets X₁ L κ c₃ μ A c₄ K C₀ Y₀ V₀ B
  have hL : 0 < L := by dsimp [L, X₁]; linarith
  have hY₀ : 0 < Y₀ := by dsimp [Y₀]; positivity
  have hV₀ : 0 < V₀ := by dsimp [V₀]; positivity
  have hB : 0 < B := lt_max_of_lt_right (by positivity)
  change X₁ < X₁ + 4 * L + B + 1
  linarith

/-- For $0 < X_0 < X$ and $\varepsilon > 0$, `mTypeBlowupHorizon X₀ X ε` is strictly positive. -/
theorem mTypeBlowupHorizon_pos {X₀ X ε : ℝ}
    (hX₀ : 0 < X₀) (hX : X₀ < X) (hε : 0 < ε) :
    0 < mTypeBlowupHorizon X₀ X ε := by
  have hX₁ : 0 < (X - X₀) / 2 := by linarith
  exact hX₁.trans (half_sub_lt_mTypeBlowupHorizon hX₀ hX hε)

end BlowupHorizon

/-! ### 2. Four-Stage Second-Order ODE Blowup Bootstrap -/

section BlowupBootstrap

private lemma le_of_sub_deriv_nonneg {a b : ℝ} (hab : a ≤ b)
    {f f' p p' : ℝ → ℝ}
    (hf : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s)
    (hp : ∀ s ∈ Icc a b, HasDerivAt p (p' s) s)
    (h0 : p a ≤ f a)
    (hd : ∀ s ∈ Ioo a b, p' s ≤ f' s) :
    ∀ s ∈ Icc a b, p s ≤ f s := by
  have hmono : MonotoneOn (fun s ↦ f s - p s) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun s hs ↦ ((hf s hs).sub (hp s hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ ?_) fun s hs ↦ ?_
    · rw [interior_Icc] at hs
      exact ((hf s (Ioo_subset_Icc_self hs)).fun_sub
        (hp s (Ioo_subset_Icc_self hs))).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      have hhs := Ioo_subset_Icc_self hs
      rw [((hf s hhs).fun_sub (hp s hhs)).deriv]
      exact sub_nonneg.2 (hd s hs)
  intro s hs
  have h := hmono (left_mem_Icc.2 hab) hs hs.1
  linarith

private lemma second_order_comparison {a b : ℝ} (hab : a ≤ b)
    {f f' f'' g g' g'' : ℝ → ℝ}
    (hf : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ Icc a b, HasDerivAt f' (f'' s) s)
    (hg : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s)
    (hg' : ∀ s ∈ Icc a b, HasDerivAt g' (g'' s) s)
    (h0 : g a ≤ f a) (hv0 : g' a < f' a)
    (hmono : ∀ s ∈ Icc a b, g s ≤ f s → g'' s ≤ f'' s) :
    ∀ s ∈ Icc a b, g s ≤ f s ∧ g' s < f' s := by
  let d : ℝ → ℝ := fun s ↦ f s - g s
  let d' : ℝ → ℝ := fun s ↦ f' s - g' s
  let d'' : ℝ → ℝ := fun s ↦ f'' s - g'' s
  have hd : ∀ s ∈ Icc a b, HasDerivAt d (d' s) s :=
    fun s hs ↦ (hf s hs).sub (hg s hs)
  have hd' : ∀ s ∈ Icc a b, HasDerivAt d' (d'' s) s :=
    fun s hs ↦ (hf' s hs).sub (hg' s hs)
  have hd'_pos : ∀ s ∈ Icc a b, 0 < d' s := by
    by_contra! hnot
    let E : Set ℝ := {s ∈ Icc a b | d' s ≤ 0}
    have hE_ne : E.Nonempty := by
      rcases hnot with ⟨s, hs, hle⟩
      exact ⟨s, hs, hle⟩
    have hE_bdd : BddBelow E := ⟨a, fun _ h ↦ h.1.1⟩
    have hcont_d' : ContinuousOn d' (Icc a b) :=
      fun s hs ↦ (hd' s hs).continuousAt.continuousWithinAt
    have hE_closed : IsClosed E := by
      have hE_eq : E = Icc a b ∩ d' ⁻¹' Iic 0 := by ext s; simp [E]
      rw [hE_eq]
      exact hcont_d'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let s₀ : ℝ := sInf E
    have hs₀_mem : s₀ ∈ E := hE_closed.csInf_mem hE_ne hE_bdd
    have hs₀_Icc : s₀ ∈ Icc a b := hs₀_mem.1
    have hs₀_le : d' s₀ ≤ 0 := hs₀_mem.2
    have hda_pos : 0 < d' a := sub_pos.2 hv0
    have has₀ : a < s₀ := lt_of_le_of_ne hs₀_Icc.1 fun heq ↦ by
      rw [← heq] at hs₀_le; linarith
    have hsub_s₀ : Icc a s₀ ⊆ Icc a b := Icc_subset_Icc_right hs₀_Icc.2
    have h_pos_on : ∀ s ∈ Ico a s₀, 0 < d' s := by
      intro s hs
      by_contra! hle
      exact notMem_of_lt_csInf hs.2 hE_bdd ⟨⟨hs.1, hs.2.le.trans hs₀_Icc.2⟩, hle⟩
    have hd_nonneg_on : ∀ s ∈ Icc a s₀, 0 ≤ d s :=
      le_of_sub_deriv_nonneg has₀.le (fun s hs ↦ hd s (hsub_s₀ hs))
        (fun s _ ↦ hasDerivAt_const s (0 : ℝ)) (sub_nonneg.2 h0)
        fun s hs ↦ (h_pos_on s ⟨hs.1.le, hs.2⟩).le
    have hds₀ : d' a ≤ d' s₀ := by
      have h := le_of_sub_deriv_nonneg has₀.le (fun s hs ↦ hd' s (hsub_s₀ hs))
        (fun s _ ↦ hasDerivAt_const s (d' a)) le_rfl
        fun s hs ↦ sub_nonneg.2
          (hmono s (hsub_s₀ (Ioo_subset_Icc_self hs))
            (sub_nonneg.1 (hd_nonneg_on s (Ioo_subset_Icc_self hs))))
      exact h s₀ ⟨has₀.le, le_rfl⟩
    linarith
  have hd_nonneg : ∀ s ∈ Icc a b, 0 ≤ d s :=
    le_of_sub_deriv_nonneg hab hd (fun s _ ↦ hasDerivAt_const s (0 : ℝ))
      (sub_nonneg.2 h0) (fun s hs ↦ (hd'_pos s (Ioo_subset_Icc_self hs)).le)
  exact fun s hs ↦ ⟨sub_nonneg.1 (hd_nonneg s hs), sub_pos.1 (hd'_pos s hs)⟩

private lemma le_of_sub_deriv_nonneg_Ico {a b : ℝ} (hab : a < b)
    {f f' p p' : ℝ → ℝ}
    (hf : ∀ s ∈ Ico a b, HasDerivAt f (f' s) s)
    (hp : ∀ s ∈ Ico a b, HasDerivAt p (p' s) s)
    (h0 : p a ≤ f a)
    (hd : ∀ s ∈ Ioo a b, p' s ≤ f' s) :
    ∀ s ∈ Ico a b, p s ≤ f s := by
  have hmono : MonotoneOn (fun s ↦ f s - p s) (Ico a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico a b)
      (fun s hs ↦ ((hf s hs).sub (hp s hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ ?_) fun s hs ↦ ?_
    · rw [interior_Ico] at hs
      exact ((hf s (Ioo_subset_Ico_self hs)).fun_sub
        (hp s (Ioo_subset_Ico_self hs))).differentiableAt.differentiableWithinAt
    · rw [interior_Ico] at hs
      have hhs := Ioo_subset_Ico_self hs
      rw [((hf s hhs).fun_sub (hp s hhs)).deriv]
      exact sub_nonneg.2 (hd s hs)
  intro s hs
  have h := hmono (left_mem_Ico.2 hab) hs hs.1
  linarith

private lemma stage1_quadratic_bound {ε S : ℝ} (hS : 0 < S)
    {y y' y'' : ℝ → ℝ}
    (hy0 : y 0 = 0) (hy'0 : y' 0 = 0)
    (hy : ∀ s ∈ Ico 0 S, HasDerivAt y (y' s) s)
    (hy' : ∀ s ∈ Ico 0 S, HasDerivAt y' (y'' s) s)
    (hy'' : ∀ s ∈ Ico 0 S, ε ≤ y'' s) :
    ∀ s ∈ Ico 0 S, ε * s ≤ y' s ∧ (ε / 2) * s ^ 2 ≤ y s := by
  have h1 : ∀ s ∈ Ico 0 S, ε * s ≤ y' s :=
    le_of_sub_deriv_nonneg_Ico hS hy'
      (fun s _ ↦ by simpa using (hasDerivAt_id s).const_mul ε)
      (by linarith [hy'0]) (fun s hs ↦ hy'' s (Ioo_subset_Ico_self hs))
  have h2 : ∀ s ∈ Ico 0 S, (ε / 2) * s ^ 2 ≤ y s :=
    le_of_sub_deriv_nonneg_Ico hS hy
      (fun s _ ↦ by convert (hasDerivAt_pow 2 s).const_mul (ε / 2) using 1; norm_num; ring)
      (by linarith [hy0]) (fun s hs ↦ h1 s (Ioo_subset_Ico_self hs))
  exact fun s hs ↦ ⟨h1 s hs, h2 s hs⟩

private lemma stage2_cubic_bound {X₁ L ε S : ℝ} (hX₁ : 0 < X₁) (hL : 0 < L) (hε : 0 < ε)
    (hLS : L ≤ S) {y y' y'' : ℝ → ℝ}
    (hy : ∀ s ∈ Icc L S, HasDerivAt y (y' s) s)
    (hy' : ∀ s ∈ Icc L S, HasDerivAt y' (y'' s) s)
    (hy_quad : ∀ s ∈ Icc L S, (y s) ^ 2 / (2 * X₁ ^ 2 * s ^ 2 * (s + L)) ≤ y'' s)
    (hstage1 : ∀ s ∈ Icc L S, ε * s ≤ y' s ∧ (ε / 2) * s ^ 2 ≤ y s) :
    let κ := 1 / (4 * X₁ ^ 2)
    let c₃ := κ * ε ^ 2 / 192
    (∀ s ∈ Icc L S, κ * (y s) ^ 2 / s ^ 3 ≤ y'' s) ∧
      (∀ s ∈ Icc (2 * L) S, c₃ * s ^ 3 ≤ y s) := by
  intro κ c₃
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hratio : ∀ s ∈ Icc L S, κ * (y s) ^ 2 / s ^ 3 ≤ y'' s := by
    intro s hs
    have hs_pos : 0 < s := hL.trans_le hs.1
    have hden_le : 2 * X₁ ^ 2 * s ^ 2 * (s + L) ≤ 4 * X₁ ^ 2 * s ^ 3 := by
      have : 4 * X₁ ^ 2 * s ^ 3 - 2 * X₁ ^ 2 * s ^ 2 * (s + L) =
          2 * X₁ ^ 2 * s ^ 2 * (s - L) := by ring
      nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * X₁ ^ 2 * s ^ 2) (sub_nonneg.2 hs.1)]
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg (y s)) (by positivity) hden_le
    rw [show κ * (y s) ^ 2 / s ^ 3 = (y s) ^ 2 / (4 * X₁ ^ 2 * s ^ 3) by dsimp [κ]; ring]
    exact hdiv.trans (hy_quad s hs)
  have hlin : ∀ s ∈ Icc L S, (κ * ε ^ 2 / 4) * (s - L) ≤ y'' s := by
    intro s hs
    have hs_pos : 0 < s := hL.trans_le hs.1
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hys := (hstage1 s hs).2
    have hys_nn : 0 ≤ (ε / 2) * s ^ 2 := by positivity
    have hsq : (ε ^ 2 / 4) * s ^ 4 ≤ (y s) ^ 2 := by
      have : (ε ^ 2 / 4) * s ^ 4 = ((ε / 2) * s ^ 2) ^ 2 := by ring
      nlinarith
    have hstep1 : (κ * ε ^ 2 / 4) * (s - L) ≤ (κ * ε ^ 2 / 4) * s :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hstep2 : (κ * ε ^ 2 / 4) * s ≤ κ * (y s) ^ 2 / s ^ 3 := by
      rw [show (κ * ε ^ 2 / 4) * s = κ * ((ε ^ 2 / 4) * s ^ 4) / s ^ 3 by field_simp]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hκ.le) (by positivity)
    exact (hstep1.trans hstep2).trans (hratio s hs)
  have hy'_lb : ∀ s ∈ Icc L S, (κ * ε ^ 2 / 8) * (s - L) ^ 2 ≤ y' s := by
    refine le_of_sub_deriv_nonneg hLS hy' (fun s _ ↦ ?_) ?_
      (fun s hs ↦ hlin s (Ioo_subset_Icc_self hs))
    · convert (((hasDerivAt_id' s).sub_const L).pow 2).const_mul (κ * ε ^ 2 / 8) using 1
      norm_num; ring
    · simpa using (by positivity : (0 : ℝ) ≤ ε * L).trans (hstage1 L ⟨le_rfl, hLS⟩).1
  have hy_lb : ∀ s ∈ Icc L S, (κ * ε ^ 2 / 24) * (s - L) ^ 3 ≤ y s := by
    refine le_of_sub_deriv_nonneg hLS hy (fun s _ ↦ ?_) ?_
      (fun s hs ↦ hy'_lb s (Ioo_subset_Icc_self hs))
    · convert (((hasDerivAt_id' s).sub_const L).pow 3).const_mul (κ * ε ^ 2 / 24) using 1
      norm_num; ring
    · simpa using (by positivity : (0 : ℝ) ≤ (ε / 2) * L ^ 2).trans (hstage1 L ⟨le_rfl, hLS⟩).2
  refine ⟨hratio, fun s hs ↦ ?_⟩
  have hpow : (s / 2) ^ 3 ≤ (s - L) ^ 3 :=
    pow_le_pow_left₀ (by linarith [hs.1]) (by linarith [hs.1]) 3
  rw [show c₃ * s ^ 3 = (κ * ε ^ 2 / 24) * (s / 2) ^ 3 by dsimp [c₃]; ring]
  exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans (hy_lb s ⟨by linarith [hs.1], hs.2⟩)

private lemma stage3_exp_bound {L ε S κ : ℝ} (hL : 0 < L) (hε : 0 < ε) (hκ : 0 < κ)
    (h2LS : 2 * L ≤ S) {y y' y'' : ℝ → ℝ}
    (hy : ∀ s ∈ Icc (2 * L) S, HasDerivAt y (y' s) s)
    (hy' : ∀ s ∈ Icc (2 * L) S, HasDerivAt y' (y'' s) s)
    (hy_ratio : ∀ s ∈ Icc (2 * L) S, κ * (y s) ^ 2 / s ^ 3 ≤ y'' s)
    (hy_cubic : ∀ s ∈ Icc (2 * L) S, (κ * ε ^ 2 / 192) * s ^ 3 ≤ y s)
    (hy2L : 2 * ε * L ^ 2 ≤ y (2 * L)) (hy'2L : 2 * ε * L ≤ y' (2 * L)) :
    let c₃ := κ * ε ^ 2 / 192
    let μ := Real.sqrt (κ * c₃)
    let A := 2 * ε * L ^ 2
    ∀ s ∈ Icc (2 * L) S, (A / 2) * Real.exp (μ * (s - 2 * L)) ≤ y s := by
  intro c₃ μ A
  have hc₃ : 0 < c₃ := by dsimp [c₃]; positivity
  have hμ_sq : μ ^ 2 = κ * c₃ := Real.sq_sqrt (by positivity)
  have hy''_lin : ∀ s ∈ Icc (2 * L) S, μ ^ 2 * y s ≤ y'' s := by
    intro s hs
    have hs_pos : 0 < s := by linarith [hs.1]
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hy_nn : 0 ≤ y s := le_trans (by positivity) (hy_cubic s hs)
    have hmul : c₃ * s ^ 3 * y s ≤ (y s) ^ 2 :=
      (mul_le_mul_of_nonneg_right (hy_cubic s hs) hy_nn).trans_eq (by ring)
    rw [show μ ^ 2 * y s = κ * (c₃ * s ^ 3 * y s) / s ^ 3 by rw [hμ_sq]; field_simp]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmul hκ.le)
      (by positivity)).trans (hy_ratio s hs)
  let w : ℝ → ℝ := fun s ↦
    (A / 2) * (Real.exp (μ * (s - 2 * L)) + Real.exp (-μ * (s - 2 * L)))
  let w' : ℝ → ℝ := fun s ↦
    (A / 2) * μ * (Real.exp (μ * (s - 2 * L)) - Real.exp (-μ * (s - 2 * L)))
  let w'' : ℝ → ℝ := fun s ↦ μ ^ 2 * w s
  have hd1 : ∀ s, HasDerivAt (fun r ↦ μ * (r - 2 * L)) μ s := fun s ↦ by
    simpa using ((hasDerivAt_id s).sub_const (2 * L)).const_mul μ
  have hd2 : ∀ s, HasDerivAt (fun r ↦ -μ * (r - 2 * L)) (-μ) s := fun s ↦ by
    simpa using ((hasDerivAt_id s).sub_const (2 * L)).const_mul (-μ)
  have hw : ∀ s, HasDerivAt w (w' s) s := fun s ↦ by
    convert ((hd1 s).exp.add (hd2 s).exp).const_mul (A / 2) using 1; dsimp [w']; ring
  have hw' : ∀ s, HasDerivAt w' (w'' s) s := fun s ↦ by
    convert ((hd1 s).exp.sub (hd2 s).exp).const_mul ((A / 2) * μ) using 1; dsimp [w'', w]; ring
  have hw0 : w (2 * L) ≤ y (2 * L) := by
    rw [show w (2 * L) = A by dsimp [w]; norm_num]; exact hy2L
  have hw'0 : w' (2 * L) < y' (2 * L) := by
    rw [show w' (2 * L) = 0 by dsimp [w']; norm_num]
    exact lt_of_lt_of_le (by positivity) hy'2L
  have hcomp := second_order_comparison h2LS hy hy' (fun s _ ↦ hw s) (fun s _ ↦ hw' s)
    hw0 hw'0 fun s hs hle ↦ (mul_le_mul_of_nonneg_left hle (sq_nonneg μ)).trans (hy''_lin s hs)
  intro s hs
  calc (A / 2) * Real.exp (μ * (s - 2 * L))
      ≤ w s := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le)
          (by dsimp [A]; positivity)
    _ ≤ y s := (hcomp s hs).1

private lemma hasDerivAt_const_div_sub_pow_succ {S₀ C : ℝ} {m : ℕ} {s : ℝ} (hs : s < S₀) :
    HasDerivAt (fun r ↦ C / (S₀ - r) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * C / (S₀ - s) ^ (m + 2)) s := by
  have hpos : 0 < S₀ - s := sub_pos.2 hs
  have hsub : HasDerivAt (fun r ↦ S₀ - r) (-1) s := by
    simpa using (hasDerivAt_const s S₀).fun_sub (hasDerivAt_id s)
  convert (hasDerivAt_const s C).fun_div (hsub.fun_pow (m + 1))
    (pow_ne_zero (m + 1) hpos.ne') using 1
  simp only [Nat.add_sub_cancel]; field_simp; ring

private lemma div_pow_lt_of_div_lt {B C D : ℝ} {n : ℕ} (hB : 1 ≤ B) (hn : n ≠ 0)
    (hD : 0 < D) (hCD : C / D < B) : C / B ^ n < D := by
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  refine (div_lt_iff₀ (pow_pos hB_pos n)).2 ?_
  simpa [mul_div_cancel₀ C hD.ne'] using
    mul_lt_mul_of_pos_left (hCD.trans_le (le_self_pow₀ hB hn)) hD

private lemma stage4_blowup_contradiction {L ε κ B : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hκ : 0 < κ) (hB : 1 ≤ B)
    {y y' y'' : ℝ → ℝ}
    (hy : ∀ s ∈ Icc (4 * L) (4 * L + B), HasDerivAt y (y' s) s)
    (hy' : ∀ s ∈ Icc (4 * L) (4 * L + B), HasDerivAt y' (y'' s) s)
    (hy_ratio : ∀ s ∈ Icc (4 * L) (4 * L + B), κ * (y s) ^ 2 / s ^ 3 ≤ y'' s)
    (hy_exp : ∀ s ∈ Icc (4 * L) (4 * L + B),
      let c₃ := κ * ε ^ 2 / 192
      let μ := Real.sqrt (κ * c₃)
      let A := 2 * ε * L ^ 2
      (A / 2) * Real.exp (μ * (s - 2 * L)) ≤ y s)
    (hy4L : 8 * ε * L ^ 2 ≤ y (4 * L)) (hy'4L : 4 * ε * L ≤ y' (4 * L))
    (hB_bound :
      let c₃ := κ * ε ^ 2 / 192
      let μ := Real.sqrt (κ * c₃)
      let A := 2 * ε * L ^ 2
      let c₄ := Real.sqrt (A * μ ^ 6 / 92160)
      let K := κ * c₄
      let C₀ := (20 / K) ^ 2
      let Y₀ := 8 * ε * L ^ 2
      let V₀ := 4 * ε * L
      C₀ / Y₀ + 4 * C₀ / V₀ + 1 ≤ B) : False := by
  let S₀ : ℝ := 4 * L + B
  let c₃ : ℝ := κ * ε ^ 2 / 192
  let μ : ℝ := Real.sqrt (κ * c₃)
  let A : ℝ := 2 * ε * L ^ 2
  let c₄ : ℝ := Real.sqrt (A * μ ^ 6 / 92160)
  let K : ℝ := κ * c₄
  let C₀ : ℝ := (20 / K) ^ 2
  let Y₀ : ℝ := 8 * ε * L ^ 2
  let V₀ : ℝ := 4 * ε * L
  have hc₄_sq : c₄ ^ 2 = A * μ ^ 6 / 92160 := Real.sq_sqrt (by positivity)
  have hμ : 0 < μ := Real.sqrt_pos.2 (by dsimp [c₃]; positivity)
  have hc₄ : 0 < c₄ := Real.sqrt_pos.2 (by dsimp [A]; positivity)
  have hK : 0 < K := mul_pos hκ hc₄
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hY₀ : 0 < Y₀ := by dsimp [Y₀]; positivity
  have hV₀ : 0 < V₀ := by dsimp [V₀]; positivity
  have hy_sqrt_ode : ∀ s ∈ Icc (4 * L) S₀, K * (y s * Real.sqrt (y s)) ≤ y'' s := by
    intro s hs
    have hs_pos : 0 < s := by linarith [hs.1]
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hpow_le : (c₄ * s ^ 3) ^ 2 ≤ y s := by
      have htaylor := Real.pow_div_factorial_le_exp (μ * (s / 2)) (by positivity) 6
      have hexp_le := htaylor.trans (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left (show s / 2 ≤ s - 2 * L by linarith [hs.1]) hμ.le))
      rw [show (c₄ * s ^ 3) ^ 2 = (A / 2) * ((μ * (s / 2)) ^ 6 / (Nat.factorial 6 : ℝ)) by
        rw [mul_pow, hc₄_sq, show (s ^ 3) ^ 2 = s ^ 6 by ring]; norm_num [Nat.factorial]; ring]
      exact (mul_le_mul_of_nonneg_left hexp_le (by dsimp [A]; positivity)).trans (hy_exp s hs)
    have hsqrt_lb : c₄ * s ^ 3 ≤ Real.sqrt (y s) := by
      calc c₄ * s ^ 3 = Real.sqrt ((c₄ * s ^ 3) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (y s) := Real.sqrt_le_sqrt hpow_le
    have hys_nn : 0 ≤ y s := le_trans (by positivity) (hy_exp s hs)
    have hsq_factor : c₄ * s ^ 3 * (y s * Real.sqrt (y s)) ≤ (y s) ^ 2 := by
      calc c₄ * s ^ 3 * (y s * Real.sqrt (y s))
          ≤ Real.sqrt (y s) * (y s * Real.sqrt (y s)) :=
            mul_le_mul_of_nonneg_right hsqrt_lb (mul_nonneg hys_nn (Real.sqrt_nonneg _))
        _ = (y s) ^ 2 := by rw [mul_left_comm, Real.mul_self_sqrt hys_nn]; ring
    rw [show K * (y s * Real.sqrt (y s)) =
        κ * (c₄ * s ^ 3 * (y s * Real.sqrt (y s))) / s ^ 3 by dsimp [K]; field_simp]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_factor hκ.le)
      (by positivity)).trans (hy_ratio s hs)
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    (fun s hs ↦ (hy s hs).continuousAt.continuousWithinAt : ContinuousOn y (Icc (4 * L) S₀))
  let M₁ : ℝ := max M 0
  have hy_lt_M : ∀ s ∈ Icc (4 * L) S₀, y s < M₁ + 1 := fun s hs ↦
    lt_of_le_of_lt ((hM ⟨s, hs, rfl⟩).trans (le_max_left M 0)) (lt_add_one M₁)
  let δ : ℝ := min (B / 2) (min 1 (C₀ / (M₁ + 1)))
  have hM₁_nn : 0 ≤ M₁ := le_max_right M 0
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  let s₁ : ℝ := S₀ - δ
  have hs₁_gt : 4 * L < s₁ := by
    have := min_le_left (B / 2) (min 1 (C₀ / (M₁ + 1)))
    dsimp [s₁, S₀]; linarith
  have hs₁_lt : s₁ < S₀ := by dsimp [s₁]; linarith
  have hz_s₁_ge : M₁ + 1 ≤ C₀ / δ ^ 4 := by
    have hδ_le_one : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_le_ratio : δ ≤ C₀ / (M₁ + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have hδ4_le : δ ^ 4 ≤ δ := by
      have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
      have hδ3 : δ ^ 3 ≤ 1 := by nlinarith
      nlinarith
    have hM_le : M₁ + 1 ≤ C₀ / δ := (le_div_iff₀ hδ_pos).2
      ((mul_le_mul_of_nonneg_left hδ_le_ratio (by positivity)).trans_eq
        (mul_div_cancel₀ C₀ (by positivity)))
    exact hM_le.trans (div_le_div_of_nonneg_left hC₀.le (pow_pos hδ_pos 4) hδ4_le)
  let z : ℝ → ℝ := fun s ↦ C₀ / (S₀ - s) ^ 4
  let z' : ℝ → ℝ := fun s ↦ 4 * C₀ / (S₀ - s) ^ 5
  let z'' : ℝ → ℝ := fun s ↦ 20 * C₀ / (S₀ - s) ^ 6
  have hz_deriv : ∀ s ∈ Icc (4 * L) s₁, HasDerivAt z (z' s) s := fun s hs ↦ by
    simpa [z, z'] using hasDerivAt_const_div_sub_pow_succ (C := C₀) (m := 3) (hs.2.trans_lt hs₁_lt)
  have hz'_deriv : ∀ s ∈ Icc (4 * L) s₁, HasDerivAt z' (z'' s) s := fun s hs ↦ by
    convert hasDerivAt_const_div_sub_pow_succ (C := 4 * C₀) (m := 4)
      (hs.2.trans_lt hs₁_lt) using 1
    norm_num; ring
  have hz0 : z (4 * L) ≤ y (4 * L) := by
    rw [show z (4 * L) = C₀ / B ^ 4 by dsimp [z, S₀]; ring_nf]
    exact (div_pow_lt_of_div_lt hB (by omega) hY₀
      (by linarith [hB_bound, show 0 < 4 * C₀ / V₀ by positivity])).le.trans hy4L
  have hz'0 : z' (4 * L) < y' (4 * L) := by
    rw [show z' (4 * L) = 4 * C₀ / B ^ 5 by dsimp [z', S₀]; ring_nf]
    exact (div_pow_lt_of_div_lt hB (by omega) hV₀
      (by linarith [hB_bound, show 0 < C₀ / Y₀ by positivity])).trans_le hy'4L
  have hsub_s₁ : Icc (4 * L) s₁ ⊆ Icc (4 * L) S₀ := Icc_subset_Icc_right hs₁_lt.le
  have hcomp := second_order_comparison hs₁_gt.le
    (fun s hs ↦ hy s (hsub_s₁ hs)) (fun s hs ↦ hy' s (hsub_s₁ hs))
    hz_deriv hz'_deriv hz0 hz'0 fun s hs hle ↦ by
      have hpos : 0 < S₀ - s := sub_pos.2 (hs.2.trans_lt hs₁_lt)
      have hz_sqrt : Real.sqrt (z s) = (20 / K) / (S₀ - s) ^ 2 := by
        rw [show z s = ((20 / K) / (S₀ - s) ^ 2) ^ 2 by dsimp [z, C₀]; field_simp,
          Real.sqrt_sq (by positivity)]
      have hz''_eq : z'' s = K * (z s * Real.sqrt (z s)) := by
        rw [hz_sqrt]; dsimp [z, z'']; field_simp
      have hprod_le : z s * Real.sqrt (z s) ≤ y s * Real.sqrt (y s) :=
        mul_le_mul hle (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _)
          (le_trans (by dsimp [z]; positivity) hle)
      calc z'' s = K * (z s * Real.sqrt (z s)) := hz''_eq
        _ ≤ K * (y s * Real.sqrt (y s)) := mul_le_mul_of_nonneg_left hprod_le hK.le
        _ ≤ y'' s := hy_sqrt_ode s (hsub_s₁ hs)
  have hzs₁_le : z s₁ ≤ y s₁ := (hcomp s₁ ⟨hs₁_gt.le, le_rfl⟩).1
  have hzs₁_eq : z s₁ = C₀ / δ ^ 4 := by dsimp [z, s₁]; ring_nf
  linarith [hz_s₁_ge, hzs₁_le, hy_lt_M s₁ ⟨hs₁_gt.le, hs₁_lt.le⟩, hzs₁_eq]

/-- **Strict explicit finite-time ODE blowup theorem.** If $0 < X_0 < X$, $\varepsilon > 0$,
$X_1 := (X - X_0)/2 < T$, and $H, H', H'' : \mathbb{R} \to \mathbb{R}$ satisfy
$H(X_1) = H'(X_1) = 0$, $H''(t) \ge \varepsilon$ on $[X_1, T)$, and
$H''(t) \ge H(t)^2 / (2 X_1^2 (t - X_1)^2 (t + X))$ on $(X_1, T)$, then
$T < \mathrm{mTypeBlowupHorizon}\,X_0\,X\,\varepsilon$. -/
theorem lt_mTypeBlowupHorizon_of_second_order_ineq
    {X₀ X ε T : ℝ} {H H' H'' : ℝ → ℝ}
    (hX₀ : 0 < X₀) (hX : X₀ < X) (hε : 0 < ε) (hT : (X - X₀) / 2 < T)
    (hH₀ : H ((X - X₀) / 2) = 0) (hH'₀ : H' ((X - X₀) / 2) = 0)
    (hH_deriv : ∀ t ∈ Ico ((X - X₀) / 2) T, HasDerivAt H (H' t) t)
    (hH'_deriv : ∀ t ∈ Ico ((X - X₀) / 2) T, HasDerivAt H' (H'' t) t)
    (hH''_lb : ∀ t ∈ Ico ((X - X₀) / 2) T, ε ≤ H'' t)
    (hH''_quad : ∀ t ∈ Ioo ((X - X₀) / 2) T,
      (H t) ^ 2 / (2 * ((X - X₀) / 2) ^ 2 * (t - (X - X₀) / 2) ^ 2 * (t + X)) ≤ H'' t) :
    T < mTypeBlowupHorizon X₀ X ε := by
  let X₁ : ℝ := (X - X₀) / 2
  let S : ℝ := T - X₁
  have hS_pos : 0 < S := sub_pos.2 hT
  let y : ℝ → ℝ := fun s ↦ H (X₁ + s)
  let y' : ℝ → ℝ := fun s ↦ H' (X₁ + s)
  let y'' : ℝ → ℝ := fun s ↦ H'' (X₁ + s)
  have hshift : ∀ s ∈ Ico 0 S, X₁ + s ∈ Ico X₁ T := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hy_all : ∀ s ∈ Ico 0 S, HasDerivAt y (y' s) s := fun s hs ↦ by
    simpa [y, Function.comp_def] using
      (hH_deriv (X₁ + s) (hshift s hs)).comp s ((hasDerivAt_id s).const_add X₁)
  have hy'_all : ∀ s ∈ Ico 0 S, HasDerivAt y' (y'' s) s := fun s hs ↦ by
    simpa [y', Function.comp_def] using
      (hH'_deriv (X₁ + s) (hshift s hs)).comp s ((hasDerivAt_id s).const_add X₁)
  have hs1 := stage1_quadratic_bound hS_pos (by simpa [y, X₁] using hH₀)
    (by simpa [y', X₁] using hH'₀) hy_all hy'_all
    (fun s hs ↦ hH''_lb (X₁ + s) (hshift s hs))
  by_contra! hge
  rw [mTypeBlowupHorizon_def] at hge
  extract_lets L κ c₃ μ A c₄ K C₀ Y₀ V₀ B at hge
  let S₀ : ℝ := 4 * L + B
  have hX₁ : 0 < X₁ := by dsimp [X₁]; linarith
  have hL : 0 < L := by dsimp [L, X₁]; linarith
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hB_ge1 : 1 ≤ B := le_max_left _ _
  have hB_bound : C₀ / Y₀ + 4 * C₀ / V₀ + 1 ≤ B := le_max_right _ _
  have hS_gt : S₀ < S := by dsimp [S₀, S]; linarith
  have hLS : L ≤ S₀ := by dsimp [S₀]; linarith
  have h2LS : 2 * L ≤ S₀ := by dsimp [S₀]; linarith
  have hS₀_sub : Icc 0 S₀ ⊆ Ico 0 S := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt hS_gt⟩
  have hy_quad : ∀ s ∈ Icc L S₀, (y s) ^ 2 / (2 * X₁ ^ 2 * s ^ 2 * (s + L)) ≤ y'' s := by
    intro s hs
    have hq := hH''_quad (X₁ + s) ⟨by linarith [hs.1], by linarith [hs.2, hS_gt]⟩
    rwa [show 2 * X₁ ^ 2 * s ^ 2 * (s + L) =
        2 * X₁ ^ 2 * (X₁ + s - X₁) ^ 2 * (X₁ + s + X) by dsimp [L]; ring]
  have hL_sub : Icc L S₀ ⊆ Icc 0 S₀ := Icc_subset_Icc_left hL.le
  have h2L_sub : Icc (2 * L) S₀ ⊆ Icc L S₀ := Icc_subset_Icc_left (by linarith)
  have h4L_sub : Icc (4 * L) S₀ ⊆ Icc (2 * L) S₀ := Icc_subset_Icc_left (by linarith)
  have hs2 := stage2_cubic_bound hX₁ hL hε hLS
    (fun s hs ↦ hy_all s (hS₀_sub (hL_sub hs))) (fun s hs ↦ hy'_all s (hS₀_sub (hL_sub hs)))
    hy_quad (fun s hs ↦ hs1 s (hS₀_sub (hL_sub hs)))
  have h2L_mem : 2 * L ∈ Ico 0 S := hS₀_sub ⟨by linarith, h2LS⟩
  have h4L_mem : 4 * L ∈ Ico 0 S := hS₀_sub ⟨by linarith, by dsimp [S₀]; linarith⟩
  have hy2L : 2 * ε * L ^ 2 ≤ y (2 * L) := le_of_eq_of_le (by ring) (hs1 (2 * L) h2L_mem).2
  have hy'2L : 2 * ε * L ≤ y' (2 * L) := le_of_eq_of_le (by ring) (hs1 (2 * L) h2L_mem).1
  have hy4L : 8 * ε * L ^ 2 ≤ y (4 * L) := le_of_eq_of_le (by ring) (hs1 (4 * L) h4L_mem).2
  have hy'4L : 4 * ε * L ≤ y' (4 * L) := le_of_eq_of_le (by ring) (hs1 (4 * L) h4L_mem).1
  have hs3 := stage3_exp_bound hL hε hκ h2LS
    (fun s hs ↦ hy_all s (hS₀_sub (hL_sub (h2L_sub hs))))
    (fun s hs ↦ hy'_all s (hS₀_sub (hL_sub (h2L_sub hs))))
    (fun s hs ↦ hs2.1 s (h2L_sub hs)) hs2.2 hy2L hy'2L
  exact stage4_blowup_contradiction hL hε hκ hB_ge1
    (fun s hs ↦ hy_all s (hS₀_sub (hL_sub (h2L_sub (h4L_sub hs)))))
    (fun s hs ↦ hy'_all s (hS₀_sub (hL_sub (h2L_sub (h4L_sub hs)))))
    (fun s hs ↦ hs2.1 s (h2L_sub (h4L_sub hs)))
    (fun s hs ↦ hs3 s (h4L_sub hs)) hy4L hy'4L hB_bound

/-- **Explicit finite-time ODE blowup theorem.** Non-strict upper bound corollary of
`lt_mTypeBlowupHorizon_of_second_order_ineq`. -/
theorem le_mTypeBlowupHorizon_of_second_order_ineq
    {X₀ X ε T : ℝ} {H H' H'' : ℝ → ℝ}
    (hX₀ : 0 < X₀) (hX : X₀ < X) (hε : 0 < ε) (hT : (X - X₀) / 2 < T)
    (hH₀ : H ((X - X₀) / 2) = 0) (hH'₀ : H' ((X - X₀) / 2) = 0)
    (hH_deriv : ∀ t ∈ Ico ((X - X₀) / 2) T, HasDerivAt H (H' t) t)
    (hH'_deriv : ∀ t ∈ Ico ((X - X₀) / 2) T, HasDerivAt H' (H'' t) t)
    (hH''_lb : ∀ t ∈ Ico ((X - X₀) / 2) T, ε ≤ H'' t)
    (hH''_quad : ∀ t ∈ Ioo ((X - X₀) / 2) T,
      (H t) ^ 2 / (2 * ((X - X₀) / 2) ^ 2 * (t - (X - X₀) / 2) ^ 2 * (t + X)) ≤ H'' t) :
    T ≤ mTypeBlowupHorizon X₀ X ε :=
  (lt_mTypeBlowupHorizon_of_second_order_ineq hX₀ hX hε hT hH₀ hH'₀ hH_deriv hH'_deriv
    hH''_lb hH''_quad).le

end BlowupBootstrap

/-! ### 3. Smooth Compactly Supported Gaussian-Cutoff Cauchy Data Witnesses -/

section GaussianCutoffWitness

/-- Smooth radial bump function on $\mathbb{R}$ centered at $0$ equal to $1$ on $[-1/2, 1/2]$ and
supported on $(-1, 1)$. -/
def unitSupportBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Inner radius of `unitSupportBump`. -/
@[simp, grind =] theorem unitSupportBump_rIn : unitSupportBump.rIn = 1 / 2 := by rfl

/-- Outer radius of `unitSupportBump`. -/
@[simp, grind =] theorem unitSupportBump_rOut : unitSupportBump.rOut = 1 := by rfl

/-- Smooth compactly supported Gaussian-cutoff profile $\chi(x) \exp(-x^2)$ supported in $(-1, 1)$
and equal to $\exp(-x^2)$ on $[-1/2, 1/2]$. -/
def compactGaussianBump (x : ℝ) : ℝ := unitSupportBump x * Real.exp (-x ^ 2)

/-- Definitional formula for `compactGaussianBump`. -/
theorem compactGaussianBump_def :
    compactGaussianBump = fun x ↦ unitSupportBump x * Real.exp (-x ^ 2) := by rfl

/-- Pointwise evaluation of `compactGaussianBump`. -/
@[simp, grind =] theorem compactGaussianBump_apply (x : ℝ) :
    compactGaussianBump x = unitSupportBump x * Real.exp (-x ^ 2) := by rfl

/-- `compactGaussianBump` is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_compactGaussianBump : ContDiff ℝ ∞ compactGaussianBump := by
  rw [compactGaussianBump_def]
  exact unitSupportBump.contDiff.mul ((contDiff_id.pow 2).neg.exp)

/-- `compactGaussianBump x` vanishes whenever $1 \le |x|$. -/
theorem compactGaussianBump_eq_zero_of_one_le_abs (x : ℝ) (hx : 1 ≤ |x|) :
    compactGaussianBump x = 0 := by
  have hd : unitSupportBump.rOut ≤ dist x 0 := by simpa [Real.dist_eq] using hx
  simp [unitSupportBump.zero_of_le_dist hd]

/-- `compactGaussianBump` is everywhere nonnegative. -/
theorem compactGaussianBump_nonneg (x : ℝ) : 0 ≤ compactGaussianBump x := by
  rw [compactGaussianBump_apply]
  exact mul_nonneg unitSupportBump.nonneg (Real.exp_pos _).le

/-- On $[-1/2, 1/2]$, `compactGaussianBump x` equals $\exp(-x^2)$ identically. -/
theorem compactGaussianBump_eq_exp_of_abs_le_half (x : ℝ) (hx : |x| ≤ 1 / 2) :
    compactGaussianBump x = Real.exp (-x ^ 2) := by
  have hm : x ∈ Metric.closedBall (0 : ℝ) unitSupportBump.rIn := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hx
  simp [unitSupportBump.one_of_mem_closedBall hm]

/-- At the origin $x = 0$, `compactGaussianBump 0 = 1`. -/
theorem compactGaussianBump_zero : compactGaussianBump 0 = 1 := by
  rw [compactGaussianBump_eq_exp_of_abs_le_half 0 (by norm_num)]
  norm_num

private lemma deriv_neg_sq_exp (x : ℝ) :
    deriv (fun y : ℝ ↦ Real.exp (-y ^ 2)) x = -2 * x * Real.exp (-x ^ 2) := by
  have hd : HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2)) (-2 * x * Real.exp (-x ^ 2)) x := by
    convert (((hasDerivAt_pow 2 x).neg).exp) using 1
    norm_num; ring
  exact hd.deriv

private lemma compactGaussianBump_eventuallyEq_exp_near (y : ℝ)
    (hy : y ∈ Metric.ball (0 : ℝ) (1 / 2)) :
    compactGaussianBump =ᶠ[𝓝 y] fun x ↦ Real.exp (-x ^ 2) := by
  filter_upwards [unitSupportBump.eventuallyEq_one_of_mem_ball (by simpa using hy)] with x hx
  simp [hx]

/-- The first derivative of `compactGaussianBump` vanishes at $x = 0$. -/
theorem deriv_compactGaussianBump_zero : deriv compactGaussianBump 0 = 0 := by
  have heq : compactGaussianBump =ᶠ[𝓝 (0 : ℝ)] fun x ↦ Real.exp (-x ^ 2) :=
    compactGaussianBump_eventuallyEq_exp_near 0 (Metric.mem_ball_self (by norm_num))
  rw [heq.deriv_eq, deriv_neg_sq_exp]
  ring

/-- The second derivative of `compactGaussianBump` at $x = 0$ equals $-2$. -/
theorem deriv_deriv_compactGaussianBump_zero : deriv (deriv compactGaussianBump) 0 = -2 := by
  have heq : deriv compactGaussianBump =ᶠ[𝓝 (0 : ℝ)] fun x ↦ -2 * x * Real.exp (-x ^ 2) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    rw [(compactGaussianBump_eventuallyEq_exp_near y hy).deriv_eq, deriv_neg_sq_exp]
  rw [heq.deriv_eq]
  have hd_lin : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
  have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2)) 0 0 := by
    convert (((hasDerivAt_pow 2 (0 : ℝ)).neg).exp) using 1; norm_num
  exact (by convert hd_lin.mul hd_exp using 1; norm_num :
    HasDerivAt (fun x : ℝ ↦ -2 * x * Real.exp (-x ^ 2)) (-2) 0).deriv

/-- For any nonlinearity parameter $\alpha \in \mathbb{R}$, the V-type curvature energy of zero
initial displacement and `compactGaussianBump` initial velocity is nonzero at $x = 0$. -/
theorem vTypeEnergy_zero_compactGaussianBump_ne_zero :
    ∀ {α : ℝ},
      vTypeEnergy α (deriv (deriv (0 : ℝ → ℝ)) 0) (deriv (deriv compactGaussianBump) 0) ≠ 0 := by
  intro α
  rw [vTypeEnergy_def, deriv_deriv_compactGaussianBump_zero,
    show deriv (deriv (0 : ℝ → ℝ)) 0 = 0 by simp]
  norm_num

/-- On $(1/8, 1)$, the edge-wave moment of zero initial displacement and `compactGaussianBump`
initial velocity is nonnegative. -/
theorem edgeWaveMoment_zero_compactGaussianBump_nonneg :
    ∀ x ∈ Ioo (1 / 8 : ℝ) 1, 0 ≤ edgeWaveMoment 0 compactGaussianBump 1 x := by
  intro x hx
  rw [edgeWaveMoment_apply]
  simp only [Pi.zero_apply, mul_zero, zero_add]
  refine mul_nonneg (by norm_num) ?_
  exact intervalIntegral.integral_nonneg hx.2.le fun ξ _ ↦ compactGaussianBump_nonneg ξ

/-- The integral of the edge-wave moment of `(0, compactGaussianBump)` over `[1/8, 1]` is
strictly positive. -/
theorem integral_edgeWaveMoment_zero_compactGaussianBump_pos :
    0 < ∫ ξ in (1 / 8 : ℝ)..1, edgeWaveMoment 0 compactGaussianBump 1 ξ := by
  have hcont : Continuous compactGaussianBump := contDiff_compactGaussianBump.continuous
  have hint : ∀ a b : ℝ, IntervalIntegrable compactGaussianBump volume a b :=
    fun a b ↦ hcont.intervalIntegrable a b
  have hM_eq : ∀ x : ℝ,
      edgeWaveMoment 0 compactGaussianBump 1 x =
        -(1 / 2) * ∫ ξ in (1 : ℝ)..x, compactGaussianBump ξ := fun x ↦ by
    rw [edgeWaveMoment_apply, Pi.zero_apply, mul_zero, zero_add, intervalIntegral.integral_symm]
    ring
  have hM_cont : Continuous (edgeWaveMoment 0 compactGaussianBump 1) := by
    rw [funext hM_eq]
    exact continuous_const.mul
      (intervalIntegral.continuous_primitive (fun a b ↦ hint a b) 1)
  have hM_nn : ∀ x ∈ Ioc (1 / 8 : ℝ) 1, 0 ≤ edgeWaveMoment 0 compactGaussianBump 1 x := by
    intro x hx
    rw [edgeWaveMoment_apply, Pi.zero_apply, mul_zero, zero_add]
    exact mul_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg hx.2 fun ξ _ ↦ compactGaussianBump_nonneg ξ)
  have hM_pos_quarter : 0 < edgeWaveMoment 0 compactGaussianBump 1 (1 / 4) := by
    rw [edgeWaveMoment_apply, Pi.zero_apply, mul_zero, zero_add]
    refine mul_pos (by norm_num) ?_
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hint (1 / 4) 1) (fun ξ hξ ↦ ?_)
      (by norm_num)
    rw [compactGaussianBump_apply]
    have hball : ξ ∈ Metric.ball (0 : ℝ) unitSupportBump.rOut := by
      rw [unitSupportBump_rOut, mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hξ.1, hξ.2]
    exact mul_pos (unitSupportBump.pos_of_mem_ball hball) (Real.exp_pos _)
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (1 / 8 : ℝ) < 1) continuousOn_const hM_cont.continuousOn hM_nn
    ⟨1 / 4, ⟨by norm_num, by norm_num⟩, hM_pos_quarter⟩
  simpa using hlt

/-- The first derivative of `-compactGaussianBump` vanishes at $x = 0$. -/
theorem deriv_neg_compactGaussianBump_zero : deriv (fun x ↦ -compactGaussianBump x) 0 = 0 := by
  rw [deriv.fun_neg, deriv_compactGaussianBump_zero, neg_zero]

/-- The second derivative of `-compactGaussianBump` at $x = 0$ equals $2$. -/
theorem deriv_deriv_neg_compactGaussianBump_zero :
    deriv (deriv fun x ↦ -compactGaussianBump x) 0 = 2 := by
  rw [deriv.fun_neg', deriv.fun_neg, deriv_deriv_compactGaussianBump_zero]
  norm_num

end GaussianCutoffWitness

end Papers.arxiv_2205_01055
