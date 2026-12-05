module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katsuaki Morisawa, Takiko Sasaki, Hiroyuki
   Takamura, "The combined effect in one space dimension beyond the general theory for nonlinear
   wave equations", arXiv:2205.07198, https://arxiv.org/abs/2205.07198, DOI:
   https://doi.org/10.3934/cpaa.2023040. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07198.BlowUpEngines

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lifespan Upper Bounds (`thm:upper-bound_non-zero` and `thm:upper-bound_zero`)

Formalizes Section 8 of `arXiv:2205.07198v3` under standard Lean axioms, establishing sharp
upper-bound blow-up estimates for classical `C^2(ℝ × [0, T])` solutions of
`u_{tt} - u_{xx} = A |u_t|^p + B |u|^q` with compactly supported initial data `(ε f, ε g)`:

1. `thm_upper_bound_non_zero`: when `\int_{\mathbb{R}} g(x)\,dx > 0`, no classical solution
   exists for `T ≥ C ε^{-(p-1)}` (`p ≤ (q+1)/2`) or `T ≥ C ε^{-(q-1)/2}` (`(q+1)/2 < p`).
2. `thm_upper_bound_zero`: when `f ≥ 0` (`f ≢ 0`), `f' < 0` on `(0, R)`, and `g ≡ 0`, no
   classical solution exists for `T ≥ C ε^{-(p-1)}` (`p ≤ (q+1)/2`),
   `T ≥ C ε^{-p(q-1)/(q+1)}` (`(q+1)/2 < p ≤ q`), or `T ≥ C ε^{-q(q-1)/(q+1)}` (`q < p`).

## Main declarations

- `Papers.arxiv_2205_07198.integralSol_blowup_non_zero_p`,
  `Papers.arxiv_2205_07198.integralSol_blowup_non_zero_q`: integral-system blow-up bounds for
  `\int_{\mathbb{R}} g > 0`.
- `Papers.arxiv_2205_07198.integralSol_blowup_zero_p`,
  `Papers.arxiv_2205_07198.integralSol_blowup_zero_q`,
  `Papers.arxiv_2205_07198.integralSol_blowup_zero_combined`: integral-system blow-up bounds
  for `g ≡ 0` and monotone decreasing `f ≥ 0` on `(0, R)`.
- `Papers.arxiv_2205_07198.thm_upper_bound_non_zero`: Theorem `thm:upper-bound_non-zero`.
- `Papers.arxiv_2205_07198.thm_upper_bound_zero`: Theorem `thm:upper-bound_zero`.

## Source correspondence

- Theorems `thm:upper-bound_non-zero`, `thm:upper-bound_zero` (lines 445–492) and Section 8
  (lines 2243–2555) in `MST_arXiv3.tex` (`arXiv:2205.07198v3`).

## Formalization Notes

None (in `MST_arXiv3.tex:2334` a factor `1/2` is omitted from `L'(|w|^p)` and in
`MST_arXiv3.tex:2438, 2463` the characteristic lower bound restricts `α` to `[β, t + x]` inside
`D_+`; both adjustments only rescale positive constants `C` independent of `ε`).
-/

namespace Papers.arxiv_2205_07198

open MeasureTheory Set

public section

/-! ### Private Support, Positivity, and Integral-System Comparison Helpers -/

private lemma eq_zero_of_le_abs {h : ℝ → ℝ} (hh : Continuous h) {R : ℝ}
    (hvan : ∀ y, R < |y| → h y = 0) {y : ℝ} (hy : R ≤ |y|) : h y = 0 := by
  by_contra hne
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hh.continuousAt |h y| (abs_pos.mpr hne)
  set z : ℝ := y + if 0 ≤ y then δ / 2 else -(δ / 2)
  have hdist : dist z y < δ := by
    rw [Real.dist_eq]; dsimp only [z]
    split_ifs <;> simp [abs_of_pos (by linarith : 0 < δ / 2)] <;> linarith
  have hlt : R < |z| := by
    dsimp only [z]; split_ifs with hy0
    · rw [abs_of_nonneg hy0] at hy; rw [abs_of_pos (by linarith)]; linarith
    · push Not at hy0
      rw [abs_of_neg hy0] at hy; rw [abs_of_neg (by linarith)]; linarith
  have hhd := hball hdist
  rw [hvan z hlt, dist_zero_left, Real.norm_eq_abs] at hhd
  linarith

private lemma deriv_eq_zero_of_vanish_gt {f : ℝ → ℝ} {R y : ℝ}
    (hvan : ∀ z, R < |z| → f z = 0) (hy : R < |y|) : deriv f y = 0 := by
  have hev : f =ᶠ[nhds y] 0 := Filter.eventuallyEq_of_mem
    ((isOpen_lt continuous_const continuous_abs).mem_nhds hy) hvan
  simp [hev.deriv_eq]

private lemma deriv_eq_zero_of_le_abs {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {R : ℝ}
    (hvan : ∀ z, R < |z| → f z = 0) {y : ℝ} (hy : R ≤ |y|) : deriv f y = 0 :=
  eq_zero_of_le_abs (hf.continuous_deriv le_rfl)
    (fun z ↦ deriv_eq_zero_of_vanish_gt hvan (y := z)) hy

private lemma deriv_nonpos_on_Icc {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {R : ℝ} (hR : 0 < R)
    (hvan : ∀ z, R < |z| → f z = 0) (hneg : ∀ x ∈ Ioo 0 R, deriv f x < 0) :
    ∀ x ∈ Icc 0 R, deriv f x ≤ 0 := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · by_contra hnot; push Not at hnot
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.continuousAt_iff.mp (hf.continuous_deriv le_rfl).continuousAt (deriv f 0) hnot
    set z : ℝ := min (R / 2) (δ / 2)
    have hz_mem : z ∈ Ioo 0 R :=
      ⟨lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    have hdist : dist z 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hz_mem.1]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hhd := hball hdist
    rw [Real.dist_eq, abs_lt] at hhd
    linarith [hneg z hz_mem]
  · rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
    · exact le_of_eq (deriv_eq_zero_of_le_abs hf hvan (by rw [abs_of_pos hR]))
    · exact le_of_lt (hneg x ⟨hx_pos, hx_lt⟩)

private lemma intervalIntegral_pos_of_exists_pos {h : ℝ → ℝ} {a b x₀ : ℝ}
    (hh : Continuous h) (hnn : ∀ x ∈ Icc a b, 0 ≤ h x)
    (hx₀ : x₀ ∈ Ioo a b) (hpos : 0 < h x₀) :
    0 < ∫ x in a..b, h x := by
  obtain ⟨δ₀, hδ₀, hδ₀_bd⟩ :=
    Metric.continuousAt_iff.mp hh.continuousAt (h x₀ / 2) (by linarith)
  set δ : ℝ := min (δ₀ / 2) (min ((x₀ - a) / 2) ((b - x₀) / 2))
  have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith [hx₀.1]) (by linarith [hx₀.2]))
  have hδ_a : a ≤ x₀ - δ := by
    linarith [min_le_right (δ₀ / 2) (min ((x₀ - a) / 2) ((b - x₀) / 2)),
      min_le_left ((x₀ - a) / 2) ((b - x₀) / 2)]
  have hδ_b : x₀ + δ ≤ b := by
    linarith [min_le_right (δ₀ / 2) (min ((x₀ - a) / 2) ((b - x₀) / 2)),
      min_le_right ((x₀ - a) / 2) ((b - x₀) / 2)]
  have h_mid : 2 * δ * (h x₀ / 2) ≤ ∫ x in (x₀ - δ)..(x₀ + δ), h x := by
    have h_pw : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), h x₀ / 2 ≤ h x := fun x hx ↦ by
      have hdist : dist x x₀ < δ₀ := by
        rw [Real.dist_eq, abs_lt]
        have hδ0 : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        constructor <;> linarith [hx.1, hx.2]
      have hhd := hδ₀_bd hdist
      rw [Real.dist_eq, abs_lt] at hhd; linarith
    have hm := intervalIntegral.integral_mono_on (μ := volume)
      (by linarith : x₀ - δ ≤ x₀ + δ) intervalIntegrable_const
      (hh.intervalIntegrable (x₀ - δ) (x₀ + δ)) h_pw
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm; linarith
  have h_left : 0 ≤ ∫ x in a..(x₀ - δ), h x :=
    intervalIntegral.integral_nonneg hδ_a fun x hx ↦ hnn x ⟨hx.1, le_trans hx.2 (by linarith)⟩
  have h_right : 0 ≤ ∫ x in (x₀ + δ)..b, h x :=
    intervalIntegral.integral_nonneg hδ_b fun x hx ↦ hnn x ⟨le_trans (by linarith) hx.1, hx.2⟩
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hh.intervalIntegrable (μ := volume) a (x₀ - δ))
    (hh.intervalIntegrable (μ := volume) (x₀ - δ) (x₀ + δ))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hh.intervalIntegrable (μ := volume) a (x₀ + δ))
    (hh.intervalIntegrable (μ := volume) (x₀ + δ) b)
  nlinarith [show 0 < 2 * δ * (h x₀ / 2) by positivity]

private lemma clamp_continuous_comp {T : ℝ} (hT : 0 ≤ T) {φ : ℝ × ℝ → ℝ}
    (hφ : ContinuousOn φ (univ ×ˢ Icc (0 : ℝ) T)) :
    Continuous fun r : ℝ × ℝ ↦ φ (r.1, clampTime T r.2) :=
  hφ.comp_continuous (continuous_fst.prodMk ((continuous_clampTime T).comp continuous_snd))
    fun r ↦ ⟨trivial, clampTime_mem_Icc hT r.2⟩

private lemma continuous_clamped_mul_abs_rpow {c α T : ℝ} (hα : 1 < α) (hT : 0 ≤ T)
    {φ : ℝ × ℝ → ℝ} (hφ : ContinuousOn φ (univ ×ˢ Icc (0 : ℝ) T)) :
    Continuous fun r : ℝ × ℝ ↦ c * |φ (r.1, clampTime T r.2)| ^ α :=
  continuous_const.mul
    ((clamp_continuous_comp hT hφ).abs.rpow_const fun _ ↦ Or.inr (by linarith))

private lemma continuous_clamped_nonlin {A B p q T : ℝ} (hp : 1 < p) (hq : 1 < q) (hT : 0 ≤ T)
    {u w : ℝ × ℝ → ℝ} (hu : ContinuousOn u (univ ×ˢ Icc (0 : ℝ) T))
    (hw : ContinuousOn w (univ ×ˢ Icc (0 : ℝ) T)) :
    Continuous fun r : ℝ × ℝ ↦
      A * |w (r.1, clampTime T r.2)| ^ p + B * |u (r.1, clampTime T r.2)| ^ q :=
  (continuous_clamped_mul_abs_rpow hp hT hw).add (continuous_clamped_mul_abs_rpow hq hT hu)

private lemma integralSol_u_ge_duhamelOp_u {A B p q ε T : ℝ} {f g : ℝ → ℝ}
    {u w : ℝ × ℝ → ℝ} (hA : 0 < A) (hp : 1 < p) (hq : 1 < q) (hT : 0 ≤ T)
    (hsol : IsIntegralWaveSol A B p q f g ε T u w) (x : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ε * freeWave f g x t + B * duhamelOp (fun r ↦ |u r| ^ q) x t ≤ u (x, t) := by
  obtain ⟨hu_cont, hw_cont, hu_eq, _⟩ := isIntegralWaveSol_iff.mp hsol
  let v : ℝ × ℝ → ℝ := fun r ↦ A * |w r| ^ p + B * |u r| ^ q
  have hBq_cont := continuous_clamped_mul_abs_rpow (c := B) hq hT hu_cont
  have hv₀_cont := continuous_clamped_nonlin (A := A) (B := B) hp hq hT hu_cont hw_cont
  have hmono := duhamelOp_mono hBq_cont hv₀_cont (x := x) ht.1 fun y s _ _ ↦ by
    have : 0 ≤ A * |w (y, clampTime T s)| ^ p := by positivity
    dsimp only; linarith
  have h_eq : duhamelOp (fun r ↦ v (r.1, clampTime T r.2)) x t = duhamelOp v x t :=
    duhamelOp_clampTime v x ht
  have h_lhs : duhamelOp (fun r ↦ B * |u (r.1, clampTime T r.2)| ^ q) x t =
      B * duhamelOp (fun r ↦ |u r| ^ q) x t := by
    rw [duhamelOp_smul]
    congr 1
    exact duhamelOp_clampTime (fun r ↦ |u r| ^ q) x ht
  rw [hu_eq x t ht, ← h_eq, ← h_lhs]
  linarith

private lemma integralSol_u_ge_duhamelOp_w {A B p q ε T : ℝ} {f g : ℝ → ℝ}
    {u w : ℝ × ℝ → ℝ} (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hT : 0 ≤ T)
    (hsol : IsIntegralWaveSol A B p q f g ε T u w) (x : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ε * freeWave f g x t + A * duhamelOp (fun r ↦ |w r| ^ p) x t ≤ u (x, t) := by
  obtain ⟨hu_cont, hw_cont, hu_eq, _⟩ := isIntegralWaveSol_iff.mp hsol
  let v : ℝ × ℝ → ℝ := fun r ↦ A * |w r| ^ p + B * |u r| ^ q
  have hAp_cont := continuous_clamped_mul_abs_rpow (c := A) hp hT hw_cont
  have hv₀_cont := continuous_clamped_nonlin (A := A) (B := B) hp hq hT hu_cont hw_cont
  have hmono := duhamelOp_mono hAp_cont hv₀_cont (x := x) ht.1 fun y s _ _ ↦ by
    have : 0 ≤ B * |u (y, clampTime T s)| ^ q := by positivity
    dsimp only; linarith
  have h_eq : duhamelOp (fun r ↦ v (r.1, clampTime T r.2)) x t = duhamelOp v x t :=
    duhamelOp_clampTime v x ht
  have h_lhs : duhamelOp (fun r ↦ A * |w (r.1, clampTime T r.2)| ^ p) x t =
      A * duhamelOp (fun r ↦ |w r| ^ p) x t := by
    rw [duhamelOp_smul]
    congr 1
    exact duhamelOp_clampTime (fun r ↦ |w r| ^ p) x ht
  rw [hu_eq x t ht, ← h_eq, ← h_lhs]
  linarith

private lemma integralSol_w_ge_duhamelDt_w {A B p q ε T : ℝ} {f g : ℝ → ℝ}
    {u w : ℝ × ℝ → ℝ} (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hT : 0 ≤ T)
    (hsol : IsIntegralWaveSol A B p q f g ε T u w) (x : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ε * freeWaveDt f g x t + A * duhamelDt (fun r ↦ |w r| ^ p) x t ≤ w (x, t) := by
  obtain ⟨hu_cont, hw_cont, _, hw_eq⟩ := isIntegralWaveSol_iff.mp hsol
  let v : ℝ × ℝ → ℝ := fun r ↦ A * |w r| ^ p + B * |u r| ^ q
  have hAp_cont := continuous_clamped_mul_abs_rpow (c := A) hp hT hw_cont
  have hv₀_cont := continuous_clamped_nonlin (A := A) (B := B) hp hq hT hu_cont hw_cont
  have hmono := duhamelDt_mono hAp_cont hv₀_cont (x := x) ht.1 fun y s _ ↦ by
    have : 0 ≤ B * |u (y, clampTime T s)| ^ q := by positivity
    dsimp only; linarith
  have h_eq : duhamelDt (fun r ↦ v (r.1, clampTime T r.2)) x t = duhamelDt v x t :=
    duhamelDt_clampTime v x ht
  have h_lhs : duhamelDt (fun r ↦ A * |w (r.1, clampTime T r.2)| ^ p) x t =
      A * duhamelDt (fun r ↦ |w r| ^ p) x t := by
    rw [duhamelDt_smul]
    congr 1
    exact duhamelDt_clampTime (fun r ↦ |w r| ^ p) x ht
  rw [hw_eq x t ht, ← h_eq, ← h_lhs]
  linarith

private lemma integralSol_freeWave_le_u {A B p q ε T : ℝ} {f g : ℝ → ℝ}
    {u w : ℝ × ℝ → ℝ} (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hT : 0 ≤ T)
    (hsol : IsIntegralWaveSol A B p q f g ε T u w) {x t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ε * freeWave f g x t ≤ u (x, t) := by
  have h1 := integralSol_u_ge_duhamelOp_u hA hp hq hT hsol x ht
  have h2 : 0 ≤ B * duhamelOp (fun r ↦ |u r| ^ q) x t :=
    mul_nonneg (le_of_lt hB) (duhamelOp_nonneg ht.1 fun _ _ _ _ ↦ by positivity)
  linarith

private lemma integralSol_freeWaveDt_le_w {A B p q ε T : ℝ} {f g : ℝ → ℝ}
    {u w : ℝ × ℝ → ℝ} (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hT : 0 ≤ T)
    (hsol : IsIntegralWaveSol A B p q f g ε T u w) {x t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ε * freeWaveDt f g x t ≤ w (x, t) := by
  have h1 := integralSol_w_ge_duhamelDt_w hB hp hq hT hsol x ht
  have h2 : 0 ≤ A * duhamelDt (fun r ↦ |w r| ^ p) x t :=
    mul_nonneg (le_of_lt hA) (duhamelDt_nonneg ht.1 fun _ _ _ ↦ by positivity)
  linarith

private lemma integralSol_duhamelOp_triangle_le_u {A B p q ε T R : ℝ} {f g : ℝ → ℝ}
    {u w : ℝ × ℝ → ℝ} (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q)
    (hR : 0 < R) (hT : 0 < T) (hε : 0 < ε)
    (hsol : IsIntegralWaveSol A B p q f g ε T u w)
    (hfree_nn : ∀ x t, 0 ≤ x → R ≤ t - x → t ≤ T → 0 ≤ freeWave f g x t) :
    ∀ x t, 0 ≤ x → R ≤ t - x → t ≤ T →
      (B / 4) * ∫ β in R..(t - x), ∫ α in β..(t + x), |u ((α - β) / 2, (α + β) / 2)| ^ q ≤
        u (x, t) := by
  intro x t hx hRx htT
  have ht0 : 0 ≤ t := by linarith
  have h_u := integralSol_u_ge_duhamelOp_u hA hp hq (le_of_lt hT) hsol x ⟨ht0, htT⟩
  have h_free : 0 ≤ ε * freeWave f g x t := mul_nonneg (le_of_lt hε) (hfree_nn x t hx hRx htT)
  have hu_cont := (isIntegralWaveSol_iff.mp hsol).1
  have h_sub : Icc (x - t) (x + t) ×ˢ Icc (0 : ℝ) t ⊆ univ ×ˢ Icc (0 : ℝ) T :=
    fun _ hr ↦ ⟨trivial, hr.2.1, le_trans hr.2.2 htT⟩
  have hΦ_cont : ContinuousOn (fun r : ℝ × ℝ ↦ |u r| ^ q)
      (Icc (x - t) (x + t) ×ˢ Icc (0 : ℝ) t) :=
    (hu_cont.mono h_sub).abs.rpow_const fun _ _ ↦ Or.inr (by linarith)
  have h_tri := duhamelOp_ge_quarter_triangle (le_of_lt hR) hx hRx hΦ_cont
    (fun _ _ ↦ by positivity)
  have h_mul := mul_le_mul_of_nonneg_left h_tri (le_of_lt hB)
  linarith

private lemma duhamelOp_ge_rect_linear {Φ : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ} {R T x t a₀ b₀ : ℝ}
    (hT : 0 ≤ T) (hx : 0 ≤ x) (hRx : R ≤ t - x) (htT : t ≤ T)
    (hab : a₀ ≤ b₀) (ha₀ : -R ≤ a₀) (hb₀ : b₀ ≤ R)
    (hΦ_cont : ContinuousOn Φ (univ ×ˢ Icc (0 : ℝ) T))
    (hΦ_nn : ∀ r ∈ univ ×ˢ Icc (0 : ℝ) T, 0 ≤ Φ r)
    (hψ_cont : Continuous ψ)
    (h_pw : ∀ β ∈ Icc a₀ b₀, ∀ α ∈ Icc R (t + x), ψ β ≤ Φ ((α - β) / 2, (α + β) / 2)) :
    (1 / 4 : ℝ) * (∫ β in a₀..b₀, ψ β) * (t + x - R) ≤ duhamelOp Φ x t := by
  have ht0 : 0 ≤ t := by linarith
  have h_sub : Icc (x - t) (x + t) ×ˢ Icc (0 : ℝ) t ⊆ univ ×ˢ Icc (0 : ℝ) T :=
    fun _ hr ↦ ⟨trivial, hr.2.1, le_trans hr.2.2 htT⟩
  have h_rect := duhamelOp_ge_quarter_rect hx hRx hab ha₀ hb₀ (hΦ_cont.mono h_sub)
    (fun r hr ↦ hΦ_nn r (h_sub hr))
  let Φ₀ : ℝ × ℝ → ℝ := fun r ↦ Φ (r.1, clampTime T r.2)
  have hΦ₀_cont : Continuous Φ₀ := clamp_continuous_comp hT hΦ_cont
  have h_inner : ∀ β ∈ Icc a₀ b₀,
      (t + x - R) * ψ β ≤ ∫ α in R..(t + x), Φ ((α - β) / 2, (α + β) / 2) := fun β hβ ↦ by
    have hc_rhs : ContinuousOn (fun α ↦ Φ ((α - β) / 2, (α + β) / 2)) (Icc R (t + x)) :=
      hΦ_cont.comp (by fun_prop) fun α hα ↦
        ⟨trivial, by linarith [hα.1, hβ.1], by linarith [hα.2, hβ.2]⟩
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : R ≤ t + x)
      intervalIntegrable_const (hc_rhs.intervalIntegrable_of_Icc (by linarith)) (h_pw β hβ)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    exact hm
  have h_rhs_cont : ContinuousOn
      (fun β ↦ ∫ α in R..(t + x), Φ ((α - β) / 2, (α + β) / 2)) (Icc a₀ b₀) := by
    have h_eq : EqOn (fun β ↦ ∫ α in R..(t + x), Φ ((α - β) / 2, (α + β) / 2))
        (fun β ↦ ∫ α in R..(t + x), Φ₀ ((α - β) / 2, (α + β) / 2)) (Icc a₀ b₀) := by
      intro β hβ
      refine intervalIntegral.integral_congr fun α hα ↦ ?_
      rw [uIcc_of_le (by linarith)] at hα
      dsimp only [Φ₀]
      rw [clampTime_of_mem_Icc ⟨by linarith [hα.1, hβ.1], by linarith [hα.2, hβ.2]⟩]
    have h_param : Continuous fun β ↦
        ∫ α in R..(t + x), Φ₀ ((α - β) / 2, (α + β) / 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun β α ↦ Φ₀ ((α - β) / 2, (α + β) / 2))
        (hΦ₀_cont.comp (Continuous.prodMk (by fun_prop) (by fun_prop))) R (t + x)
    exact h_param.continuousOn.congr h_eq
  have h_outer := intervalIntegral.integral_mono_on (μ := volume) hab
    ((continuous_const.mul hψ_cont : Continuous fun β ↦ (t + x - R) * ψ β).intervalIntegrable
      a₀ b₀)
    (h_rhs_cont.intervalIntegrable_of_Icc hab) h_inner
  change ∫ β in a₀..b₀, (t + x - R) * ψ β ≤ _ at h_outer
  rw [intervalIntegral.integral_const_mul] at h_outer
  linarith

private lemma riccati_charLine_threshold {A B p q t₀ k y₀ : ℝ} {f g : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q)
    (ht₀ : 0 < t₀) (hk : 0 < k)
    (hfree : ∀ t, t₀ ≤ t → freeWaveDt f g (t + y₀) t = 2 * k) :
    ∃ ε₀ > 0, ∃ C₀ > 0, ∀ {ε T : ℝ}, 0 < ε → ε ≤ ε₀ → C₀ * ε ^ (-(p - 1)) ≤ T →
      ∀ u w : ℝ × ℝ → ℝ, IsIntegralWaveSol A B p q f g ε T u w → False := by
  set K₁ : ℝ := ((p - 1) * (A / 2) * k ^ (p - 1))⁻¹
  have hK₁ : 0 < K₁ := by dsimp only [K₁]; positivity
  set C₀ : ℝ := 2 * K₁
  have hC₀ : 0 < C₀ := by positivity
  set ε₀ : ℝ := (K₁ / t₀) ^ (1 / (p - 1))
  have hε₀ : 0 < ε₀ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨ε₀, hε₀, C₀, hC₀, ?_⟩
  intro ε T hε hε_le hT_ineq u w hsol
  have hp1 : 0 < p - 1 := by linarith
  have h_pow_le : ε₀ ^ (-(p - 1)) ≤ ε ^ (-(p - 1)) :=
    Real.rpow_le_rpow_of_nonpos hε hε_le (by linarith)
  have hε₀_pow : ε₀ ^ (-(p - 1)) = t₀ / K₁ := by
    dsimp only [ε₀]
    rw [← Real.rpow_mul (by positivity),
      show (1 / (p - 1)) * (-(p - 1)) = -1 by field_simp [ne_of_gt hp1],
      Real.rpow_neg (by positivity), Real.rpow_one, inv_div]
  have ht₀_le_K₁ : t₀ ≤ K₁ * ε ^ (-(p - 1)) := by
    have hmul := mul_le_mul_of_nonneg_left h_pow_le (le_of_lt hK₁)
    rw [hε₀_pow] at hmul
    simpa [mul_div_cancel₀ t₀ (ne_of_gt hK₁)] using hmul
  have ht₀T : t₀ ≤ T := by
    have hK₁_nn : 0 ≤ K₁ * ε ^ (-(p - 1)) := by positivity
    have hC₀_eq : C₀ * ε ^ (-(p - 1)) = 2 * (K₁ * ε ^ (-(p - 1))) := by dsimp only [C₀]; ring
    linarith
  have hT : 0 < T := lt_of_lt_of_le ht₀ ht₀T
  have hw_cont := (isIntegralWaveSol_iff.mp hsol).2.1
  let φ : ℝ → ℝ := fun s ↦ w (s + y₀, s)
  have hφ_cont : ContinuousOn φ (Icc t₀ T) :=
    hw_cont.comp ((continuous_id.add continuous_const).prodMk continuous_id).continuousOn
      fun s hs ↦ ⟨trivial, le_trans (le_of_lt ht₀) hs.1, hs.2⟩
  let w₀ : ℝ × ℝ → ℝ := fun r ↦ w (r.1, clampTime T r.2)
  have hw₀_cont : Continuous w₀ := clamp_continuous_comp (le_of_lt hT) hw_cont
  have hc₀ : 0 < k * ε := mul_pos hk hε
  have hφ_ineq : ∀ t ∈ Icc t₀ T, 2 * (k * ε) + (A / 2) * ∫ s in t₀..t, |φ s| ^ p ≤ φ t := by
    intro t ht
    have ht_mem : t ∈ Icc (0 : ℝ) T := ⟨le_trans (le_of_lt ht₀) ht.1, ht.2⟩
    have hw_ge := integralSol_w_ge_duhamelDt_w hB hp hq (le_of_lt hT) hsol (t + y₀) ht_mem
    have h_clamp : duhamelDt (fun r ↦ |w r| ^ p) (t + y₀) t =
        duhamelDt (fun r ↦ |w₀ r| ^ p) (t + y₀) t :=
      (duhamelDt_clampTime (fun r ↦ |w r| ^ p) (t + y₀) ht_mem).symm
    have h_int_ge : ∫ s in t₀..t, |φ s| ^ p ≤
        ∫ s in (0 : ℝ)..t, (|w₀ ((t + y₀) + t - s, s)| ^ p + |w₀ ((t + y₀) - t + s, s)| ^ p) := by
      have hw₀_abs : Continuous fun r : ℝ × ℝ ↦ |w₀ r| ^ p :=
        hw₀_cont.abs.rpow_const fun _ ↦ Or.inr (by linarith)
      have hc_s : Continuous fun s ↦ |w₀ (s + y₀, s)| ^ p := hw₀_abs.comp (by fun_prop)
      have hc_sum : Continuous fun s ↦
          |w₀ ((t + y₀) + t - s, s)| ^ p + |w₀ ((t + y₀) - t + s, s)| ^ p :=
        (hw₀_abs.comp (by fun_prop)).add (hw₀_abs.comp (by fun_prop))
      have h_mono := intervalIntegral.integral_mono_on (μ := volume) ht_mem.1
        (hc_s.intervalIntegrable 0 t) (hc_sum.intervalIntegrable 0 t) fun s _ ↦ by
          have : 0 ≤ |w₀ ((t + y₀) + t - s, s)| ^ p := by positivity
          have heq : (t + y₀) - t + s = s + y₀ := by ring
          rw [heq]; linarith
      have h_split := intervalIntegral.integral_add_adjacent_intervals
        (hc_s.intervalIntegrable (μ := volume) 0 t₀)
        (hc_s.intervalIntegrable (μ := volume) t₀ t)
      have h_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t₀, |w₀ (s + y₀, s)| ^ p :=
        intervalIntegral.integral_nonneg (le_of_lt ht₀) fun _ _ ↦ by positivity
      have h_congr : ∫ s in t₀..t, |w₀ (s + y₀, s)| ^ p = ∫ s in t₀..t, |φ s| ^ p := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs
        dsimp only [w₀, φ]
        rw [clampTime_of_mem_Icc ⟨le_trans (le_of_lt ht₀) hs.1, le_trans hs.2 ht.2⟩]
      linarith
    rw [hfree t ht.1, h_clamp, duhamelDt_apply] at hw_ge
    change ε * (2 * k) + A * ((1 / 2 : ℝ) * _) ≤ φ t at hw_ge
    nlinarith
  have hblow := ode_riccati_blowup hp (by positivity : 0 < A / 2) hc₀ ht₀T hφ_cont hφ_ineq
  have h_rhs : ((p - 1) * (A / 2) * (k * ε) ^ (p - 1))⁻¹ = K₁ * ε ^ (-(p - 1)) := by
    rw [Real.mul_rpow (le_of_lt hk) (le_of_lt hε), ← mul_assoc, mul_inv,
      ← Real.rpow_neg (le_of_lt hε)]
  rw [h_rhs] at hblow
  have hC₀_eq : C₀ * ε ^ (-(p - 1)) = 2 * (K₁ * ε ^ (-(p - 1))) := by dsimp only [C₀]; ring
  linarith

private lemma cone_iteration_threshold {R B q a₁ α c_init : ℝ}
    (hR : 0 < R) (hB : 0 < B) (hq : 1 < q) (ha₁0 : 0 ≤ a₁) (ha₁1 : a₁ ≤ 1)
    (hα : 0 < α) (hc_init : 0 < c_init) :
    ∃ ε₀ > 0, ∃ C₀ > 0, ∀ {ε T : ℝ}, 0 < ε → ε ≤ ε₀ →
      C₀ * ε ^ (-(α * (q - 1) / (2 + (q - 1) * a₁))) ≤ T →
      ∀ u : ℝ × ℝ → ℝ, ContinuousOn u (univ ×ˢ Icc (0 : ℝ) T) →
      (∀ x t, 0 ≤ x → R ≤ t - x → t ≤ T →
        (c_init * ε ^ α) * (t + x - R) ^ a₁ * (t - x - R) ^ (0 : ℝ) ≤ u (x, t)) →
      (∀ x t, 0 ≤ x → R ≤ t - x → t ≤ T →
        (B / 4) * ∫ β in R..(t - x), ∫ α' in β..(t + x),
          |u ((α' - β) / 2, (α' + β) / 2)| ^ q ≤ u (x, t)) →
      False := by
  set β_T : ℝ := 2 + (q - 1) * a₁
  have hq1 : 0 < q - 1 := by linarith
  have hβ_T : 0 < β_T := by dsimp only [β_T]; nlinarith
  set Kq : ℝ := (B * ((q - 1) ^ 2 / 8)) *
    q ^ (-(2 * (q - 1) * ((2 * q - 1) / (q - 1) ^ 2)))
  have hKq : 0 < Kq := by
    have := Real.rpow_pos_of_pos (by linarith : 0 < q)
      (-(2 * (q - 1) * ((2 * q - 1) / (q - 1) ^ 2)))
    dsimp only [Kq]; positivity
  set D : ℝ := Kq * c_init ^ (q - 1) * (1 / 4)
  have hD : 0 < D := by dsimp only [D]; positivity
  set C₀ : ℝ := (2 / D) ^ (1 / β_T)
  have hC₀ : 0 < C₀ := Real.rpow_pos_of_pos (by positivity) _
  set ε₀ : ℝ := (C₀ / (4 * R)) ^ (β_T / (α * (q - 1)))
  refine ⟨ε₀, Real.rpow_pos_of_pos (by positivity) _, C₀, hC₀, ?_⟩
  intro ε T hε hε_le hT_ineq u hu_cont hbase hiter
  have h_pow_le := Real.rpow_le_rpow_of_nonpos hε hε_le
    (neg_nonpos.mpr (by positivity) : -(α * (q - 1) / β_T) ≤ 0)
  have hε₀_pow : ε₀ ^ (-(α * (q - 1) / β_T)) = (4 * R) / C₀ := by
    dsimp only [ε₀]
    rw [← Real.rpow_mul (by positivity),
      show (β_T / (α * (q - 1))) * (-(α * (q - 1) / β_T)) = -1 by
        field_simp [ne_of_gt hβ_T, ne_of_gt hα, ne_of_gt hq1],
      Real.rpow_neg (by positivity), Real.rpow_one, inv_div]
  have h4R_T : 4 * R ≤ T := by
    have hmul := mul_le_mul_of_nonneg_left h_pow_le (le_of_lt hC₀)
    rw [hε₀_pow, mul_div_cancel₀ (4 * R) (ne_of_gt hC₀)] at hmul
    exact le_trans hmul hT_ineq
  have hT : 0 < T := by linarith
  have hC₀_pow : C₀ ^ β_T = 2 / D := by
    dsimp only [C₀]
    rw [← Real.rpow_mul (by positivity),
      show (1 / β_T) * β_T = 1 by field_simp [ne_of_gt hβ_T], Real.rpow_one]
  have hT_pow : (2 / D) * ε ^ (-(α * (q - 1))) ≤ T ^ β_T := by
    have hr := Real.rpow_le_rpow (by positivity) hT_ineq (le_of_lt hβ_T)
    rw [Real.mul_rpow (le_of_lt hC₀) (by positivity), hC₀_pow, ← Real.rpow_mul (le_of_lt hε),
      show (-(α * (q - 1) / β_T)) * β_T = -(α * (q - 1)) by
        field_simp [ne_of_gt hβ_T]] at hr
    exact hr
  have h_lhs_ge : (1 / 4 : ℝ) * T ^ β_T ≤
      (T + T / 2 - R) ^ (1 + (q - 1) * a₁) * (T - T / 2 - R) ^ (1 + (q - 1) * 0) := by
    have hp1 : T ^ (1 + (q - 1) * a₁) ≤ (T + T / 2 - R) ^ (1 + (q - 1) * a₁) :=
      Real.rpow_le_rpow (le_of_lt hT) (by linarith) (by positivity)
    have hp2 : T / 4 ≤ (T - T / 2 - R) ^ (1 + (q - 1) * (0 : ℝ)) := by
      simpa using (by linarith : T / 4 ≤ T - T / 2 - R)
    have hprod := mul_le_mul hp1 hp2 (by positivity) (Real.rpow_nonneg (by linarith) _)
    have hadd : T ^ (1 + (q - 1) * a₁) * T ^ (1 : ℝ) = T ^ β_T := by
      rw [← Real.rpow_add hT]; congr 1; dsimp only [β_T]; ring
    rw [Real.rpow_one] at hadd; linarith
  have hZ : 1 < (B * ((q - 1) ^ 2 / 8)) *
      q ^ (-(2 * (q - 1) * ((2 * q - 1) / (q - 1) ^ 2))) *
      (c_init * ε ^ α) ^ (q - 1) * (T + T / 2 - R) ^ (1 + (q - 1) * a₁) *
      (T - T / 2 - R) ^ (1 + (q - 1) * (0 : ℝ)) := by
    have hM_pow : (c_init * ε ^ α) ^ (q - 1) = c_init ^ (q - 1) * ε ^ (α * (q - 1)) := by
      rw [Real.mul_rpow (le_of_lt hc_init) (by positivity), ← Real.rpow_mul (le_of_lt hε)]
    have hε_cancel : ε ^ (α * (q - 1)) * ε ^ (-(α * (q - 1))) = 1 := by
      rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]
    have h_step1 : D * ε ^ (α * (q - 1)) * T ^ β_T ≤
        Kq * (c_init * ε ^ α) ^ (q - 1) *
          ((T + T / 2 - R) ^ (1 + (q - 1) * a₁) *
            (T - T / 2 - R) ^ (1 + (q - 1) * (0 : ℝ))) := by
      calc D * ε ^ (α * (q - 1)) * T ^ β_T
          = Kq * (c_init ^ (q - 1) * ε ^ (α * (q - 1))) * ((1 / 4 : ℝ) * T ^ β_T) := by
            dsimp only [D]; ring
        _ = Kq * (c_init * ε ^ α) ^ (q - 1) * ((1 / 4 : ℝ) * T ^ β_T) := by rw [← hM_pow]
        _ ≤ _ := by gcongr
    have h_step2 : (2 : ℝ) ≤ D * ε ^ (α * (q - 1)) * T ^ β_T := by
      calc (2 : ℝ) = D * (2 / D) * (ε ^ (α * (q - 1)) * ε ^ (-(α * (q - 1)))) := by
            rw [hε_cancel, mul_one]; field_simp [ne_of_gt hD]
        _ = D * (ε ^ (α * (q - 1)) * ((2 / D) * ε ^ (-(α * (q - 1))))) := by ring
        _ ≤ D * (ε ^ (α * (q - 1)) * T ^ β_T) := by gcongr
        _ = D * ε ^ (α * (q - 1)) * T ^ β_T := by ring
    change 1 < Kq * (c_init * ε ^ α) ^ (q - 1) *
      (T + T / 2 - R) ^ (1 + (q - 1) * a₁) * (T - T / 2 - R) ^ (1 + (q - 1) * (0 : ℝ))
    linarith
  exact cone_iteration_blowup hR hB hq hT hu_cont le_rfl ha₁0 ha₁1 (by positivity) hbase hiter
    (by linarith) (by linarith) le_rfl hZ

/-! ### Integral-System Blow-Up Bounds (`IsIntegralWaveSol`) -/

/-- Integral-system `p`-exponent blow-up bound when `\int_{\mathbb{R}} g(x)\,dx > 0`. -/
theorem integralSol_blowup_non_zero_p {A B p q R : ℝ} {f g : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hR : 0 < R)
    (hf : ContDiff ℝ 1 f) (hg : Continuous g) (hsupp : HasInitialSupport f g R)
    (hg_pos : 0 < ∫ x, g x) :
    ∃ ε₀ > 0, ∃ C₀ > 0, ∀ {ε T : ℝ}, 0 < ε → ε ≤ ε₀ → C₀ * ε ^ (-(p - 1)) ≤ T →
      ∀ u w : ℝ × ℝ → ℝ, IsIntegralWaveSol A B p q f g ε T u w → False := by
  rw [hasInitialSupport_iff] at hsupp
  have hf_cont : Continuous f := hf.continuous
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hf_pmR : f R = 0 ∧ f (-R) = 0 :=
    ⟨eq_zero_of_le_abs hf_cont hsupp.1 (by rw [abs_of_pos hR]),
     eq_zero_of_le_abs hf_cont hsupp.1 (by rw [abs_neg, abs_of_pos hR])⟩
  have hdf_int : ∫ y in (-R)..R, deriv f y = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ (hf.differentiable one_ne_zero y).hasDerivAt)
      (hdf_cont.intervalIntegrable (-R) R)
    rw [hf_pmR.1, hf_pmR.2, sub_zero] at hftc
    exact hftc
  have hg_int : ∫ y in (-R)..R, g y = ∫ y, g y :=
    intervalIntegral_eq_integral_of_support (le_of_lt hR) hsupp.2
  have hdiff_pos : 0 < ∫ y in (-R)..R, (g y - deriv f y) := by
    rw [intervalIntegral.integral_sub (hg.intervalIntegrable (-R) R)
      (hdf_cont.intervalIntegrable (-R) R), hg_int, hdf_int, sub_zero]
    exact hg_pos
  have h_exists_y₀ : ∃ y₀ ∈ Ioo (-R) R, 0 < g y₀ - deriv f y₀ := by
    by_contra hnot; push Not at hnot
    have h_le : ∀ y ∈ Icc (-R) R, g y - deriv f y ≤ 0 := fun y hy ↦ by
      rcases eq_or_lt_of_le hy.1 with rfl | hy1
      · have hg0 := eq_zero_of_le_abs hg hsupp.2 (by rw [abs_neg, abs_of_pos hR])
        have hdf0 := deriv_eq_zero_of_le_abs hf hsupp.1 (by rw [abs_neg, abs_of_pos hR])
        linarith
      · rcases eq_or_lt_of_le hy.2 with rfl | hy2
        · have hg0 := eq_zero_of_le_abs hg hsupp.2 (by rw [abs_of_pos hR])
          have hdf0 := deriv_eq_zero_of_le_abs hf hsupp.1 (by rw [abs_of_pos hR])
          linarith
        · exact hnot y ⟨hy1, hy2⟩
    have h_int_nonpos : ∫ y in (-R)..R, (g y - deriv f y) ≤ 0 := by
      have hi := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -R ≤ R)
        ((hg.sub hdf_cont).intervalIntegrable (-R) R) intervalIntegrable_const h_le
      simpa using hi
    linarith
  obtain ⟨y₀, hy₀, hy₀_pos⟩ := h_exists_y₀
  set k : ℝ := (1 / 4 : ℝ) * (g y₀ - deriv f y₀)
  have hk : 0 < k := by dsimp only [k]; positivity
  refine riccati_charLine_threshold hA hB hp hq hR hk (y₀ := y₀) fun t _ ↦ ?_
  have hgt : R < |(t + y₀) + t| := by
    have : R < (t + y₀) + t := by linarith [hy₀.1]
    rw [abs_of_pos (by linarith)]; exact this
  have h1 : deriv f ((t + y₀) + t) = 0 := deriv_eq_zero_of_vanish_gt hsupp.1 hgt
  have h2 : g ((t + y₀) + t) = 0 := hsupp.2 _ hgt
  rw [freeWaveDt_apply, h1, h2, show (t + y₀) - t = y₀ by ring]
  dsimp only [k]; ring

/-- Integral-system `q`-exponent blow-up bound when `\int_{\mathbb{R}} g(x)\,dx > 0`. -/
theorem integralSol_blowup_non_zero_q {A B p q R : ℝ} {f g : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hR : 0 < R)
    (hf : Continuous f) (hg : Continuous g) (hsupp : HasInitialSupport f g R)
    (hg_pos : 0 < ∫ x, g x) :
    ∃ ε₀ > 0, ∃ C₀ > 0, ∀ {ε T : ℝ}, 0 < ε → ε ≤ ε₀ → C₀ * ε ^ (-((q - 1) / 2)) ≤ T →
      ∀ u w : ℝ × ℝ → ℝ, IsIntegralWaveSol A B p q f g ε T u w → False := by
  rw [hasInitialSupport_iff] at hsupp
  set Ig : ℝ := ∫ x, g x
  have hIg : 0 < Ig := hg_pos
  have hfree_eq : ∀ x t, 0 ≤ x → R ≤ t - x → freeWave f g x t = (1 / 2 : ℝ) * Ig := by
    intro x t hx hRx
    have hf1 : f (x + t) = 0 :=
      eq_zero_of_le_abs hf hsupp.1 (by rw [abs_of_nonneg (by linarith)]; linarith)
    have hf2 : f (x - t) = 0 :=
      eq_zero_of_le_abs hf hsupp.1 (by rw [abs_of_nonpos (by linarith)]; linarith)
    have h_g_int : ∫ y in (x - t)..(x + t), g y = Ig := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable (μ := volume) (x - t) (-R))
        (hg.intervalIntegrable (μ := volume) (-R) R)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable (μ := volume) (x - t) R)
        (hg.intervalIntegrable (μ := volume) R (x + t))
      have hleft : ∫ y in (x - t)..(-R), g y = 0 := by
        have hz : EqOn g (fun _ ↦ 0) (uIcc (x - t) (-R)) := fun y hy ↦ by
          rw [uIcc_of_le (by linarith)] at hy
          exact eq_zero_of_le_abs hg hsupp.2
            (by rw [abs_of_nonpos (by linarith [hy.2])]; linarith [hy.2])
        rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
      have hright : ∫ y in R..(x + t), g y = 0 := by
        have hz : EqOn g (fun _ ↦ 0) (uIcc R (x + t)) := fun y hy ↦ by
          rw [uIcc_of_le (by linarith)] at hy
          exact eq_zero_of_le_abs hg hsupp.2
            (by rw [abs_of_nonneg (by linarith [hy.1])]; linarith [hy.1])
        rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
      have hmid : ∫ y in (-R)..R, g y = Ig :=
        intervalIntegral_eq_integral_of_support (le_of_lt hR) hsupp.2
      linarith
    rw [freeWave_apply, hf1, hf2, h_g_int]; ring
  obtain ⟨ε₀, hε₀, C₀, hC₀, hblow⟩ := cone_iteration_threshold (a₁ := 0) (α := 1)
    hR hB hq le_rfl zero_le_one zero_lt_one (by positivity : 0 < Ig / 2)
  refine ⟨ε₀, hε₀, C₀, hC₀, ?_⟩
  intro ε T hε hε_le hT_ineq u w hsol
  rw [show -(1 * (q - 1) / (2 + (q - 1) * 0)) = -((q - 1) / 2) by ring] at hblow
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hT_ineq
  have hu_cont := (isIntegralWaveSol_iff.mp hsol).1
  refine hblow hε hε_le hT_ineq u hu_cont (fun x t hx hRx htT ↦ ?_)
    (integralSol_duhamelOp_triangle_le_u hA hB hp hq hR hT hε hsol fun x t hx hRx _ ↦ by
      rw [hfree_eq x t hx hRx]; positivity)
  have h_le := integralSol_freeWave_le_u hA hB hp hq (le_of_lt hT) hsol
    (x := x) ⟨by linarith, htT⟩
  rw [hfree_eq x t hx hRx] at h_le
  simp only [Real.rpow_zero, Real.rpow_one, mul_one]
  linarith

/-- Integral-system `p`-exponent blow-up bound for `g ≡ 0` and `f' < 0` on `(0, R)`. -/
theorem integralSol_blowup_zero_p {A B p q R : ℝ} {f g : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hR : 0 < R)
    (hf : ContDiff ℝ 1 f) (hsupp : HasInitialSupport f g R)
    (hf_deriv_neg : ∀ x ∈ Ioo 0 R, deriv f x < 0) (hg_zero : ∀ x, g x = 0) :
    ∃ ε₀ > 0, ∃ C₀ > 0, ∀ {ε T : ℝ}, 0 < ε → ε ≤ ε₀ → C₀ * ε ^ (-(p - 1)) ≤ T →
      ∀ u w : ℝ × ℝ → ℝ, IsIntegralWaveSol A B p q f g ε T u w → False := by
  rw [hasInitialSupport_iff] at hsupp
  have hdf_half : deriv f (R / 2) < 0 := hf_deriv_neg (R / 2) ⟨by linarith, by linarith⟩
  set k : ℝ := -(1 / 4 : ℝ) * deriv f (R / 2)
  have hk : 0 < k := by dsimp only [k]; linarith
  refine riccati_charLine_threshold hA hB hp hq (by linarith : 0 < R / 4) hk (y₀ := R / 2) ?_
  intro t _
  have h_ge : R ≤ |(t + R / 2) + t| := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have h1 : deriv f ((t + R / 2) + t) = 0 := deriv_eq_zero_of_le_abs hf hsupp.1 h_ge
  rw [freeWaveDt_apply, h1, hg_zero, hg_zero, show (t + R / 2) - t = R / 2 by ring]
  dsimp only [k]; ring

/-- Integral-system `q`-exponent blow-up bound for `g ≡ 0`, `f ≥ 0`, `f ≢ 0`. -/
theorem integralSol_blowup_zero_q {A B p q R : ℝ} {f g : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hR : 0 < R)
    (hf : Continuous f) (hsupp : HasInitialSupport f g R)
    (hf_nn : ∀ x, 0 ≤ f x) (hf_ne : ∃ x, f x ≠ 0) (hg_zero : ∀ x, g x = 0) :
    ∃ ε₀ > 0, ∃ C₀ > 0, ∀ {ε T : ℝ}, 0 < ε → ε ≤ ε₀ →
      C₀ * ε ^ (-(q * (q - 1) / (q + 1))) ≤ T →
      ∀ u w : ℝ × ℝ → ℝ, IsIntegralWaveSol A B p q f g ε T u w → False := by
  rw [hasInitialSupport_iff] at hsupp
  obtain ⟨x₀, hx₀_ne⟩ := hf_ne
  have hx₀_mem : x₀ ∈ Ioo (-R) R := by
    by_contra hnot
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hnot
    have h_abs : R ≤ |x₀| := hnot.elim (fun h ↦ le_trans (by linarith) (neg_le_abs x₀))
      (fun h ↦ le_trans h (le_abs_self x₀))
    exact hx₀_ne (eq_zero_of_le_abs hf hsupp.1 h_abs)
  have hx₀_pos : 0 < |f x₀| ^ q := Real.rpow_pos_of_pos (abs_pos.mpr hx₀_ne) q
  set Ifq : ℝ := ∫ y in (-R)..R, |f y| ^ q
  have hIfq : 0 < Ifq := intervalIntegral_pos_of_exists_pos
    (hf.abs.rpow_const fun _ ↦ Or.inr (by linarith)) (fun _ _ ↦ by positivity) hx₀_mem hx₀_pos
  set c_init : ℝ := (B / 4) * (1 / 2) ^ q * Ifq
  have hc_init : 0 < c_init := by dsimp only [c_init]; positivity
  obtain ⟨ε₀, hε₀, C₀, hC₀, hblow⟩ := cone_iteration_threshold (a₁ := 1) (α := q)
    hR hB hq zero_le_one le_rfl (by linarith) hc_init
  refine ⟨ε₀, hε₀, C₀, hC₀, ?_⟩
  intro ε T hε hε_le hT_ineq u w hsol
  rw [show -(q * (q - 1) / (2 + (q - 1) * 1)) = -(q * (q - 1) / (q + 1)) by ring] at hblow
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hT_ineq
  have hu_cont := (isIntegralWaveSol_iff.mp hsol).1
  have hfree_nn : ∀ x t, 0 ≤ x → R ≤ t - x → t ≤ T → 0 ≤ freeWave f g x t := by
    intro x t _ _ _
    rw [freeWave_apply, show (∫ y in (x - t)..(x + t), g y) = 0 by
      simp [hg_zero]]
    have h1 := hf_nn (x + t); have h2 := hf_nn (x - t); positivity
  refine hblow hε hε_le hT_ineq u hu_cont (fun x t hx hRx htT ↦ ?_)
    (integralSol_duhamelOp_triangle_le_u hA hB hp hq hR hT hε hsol hfree_nn)
  have h_rect := duhamelOp_ge_rect_linear (Φ := fun r ↦ |u r| ^ q)
    (ψ := fun β ↦ (ε / 2) ^ q * |f (-β)| ^ q) (le_of_lt hT) hx hRx htT (by linarith : -R ≤ R)
    le_rfl le_rfl (hu_cont.abs.rpow_const fun _ _ ↦ Or.inr (by linarith))
    (fun _ _ ↦ by positivity) (continuous_const.mul ((hf.comp continuous_neg).abs.rpow_const
      fun _ ↦ Or.inr (by linarith))) ?_
  · have h_u := integralSol_u_ge_duhamelOp_u hA hp hq (le_of_lt hT) hsol x ⟨by linarith, htT⟩
    have h_fnn : 0 ≤ ε * freeWave f g x t :=
      mul_nonneg (le_of_lt hε) (hfree_nn x t hx hRx htT)
    have h_int_eq : ∫ β in (-R)..R, (ε / 2) ^ q * |f (-β)| ^ q = (ε / 2) ^ q * Ifq := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_neg (fun y ↦ |f y| ^ q)]
      simp [Ifq]
    have h_pow_eq : (ε / 2) ^ q = (1 / 2 : ℝ) ^ q * ε ^ q := by
      rw [div_eq_mul_one_div, Real.mul_rpow (le_of_lt hε) (by positivity)]; ring
    rw [h_int_eq, h_pow_eq] at h_rect
    have h_mul := mul_le_mul_of_nonneg_left h_rect (le_of_lt hB)
    simp only [Real.rpow_one, Real.rpow_zero, mul_one]
    have h_rhs : (c_init * ε ^ q) * (t + x - R) =
        B * ((1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ q * ε ^ q * Ifq) * (t + x - R)) := by
      dsimp only [c_init]; ring
    linarith
  · intro β hβ α hα
    have hs_mem : (α + β) / 2 ∈ Icc (0 : ℝ) T :=
      ⟨by linarith [hα.1, hβ.1], by linarith [hα.2, hβ.2]⟩
    have h_le := integralSol_freeWave_le_u hA hB hp hq (le_of_lt hT) hsol
      (x := (α - β) / 2) hs_mem
    have h_plus : f ((α - β) / 2 + (α + β) / 2) = 0 := by
      rw [show (α - β) / 2 + (α + β) / 2 = α by ring]
      exact eq_zero_of_le_abs hf hsupp.1 (by rw [abs_of_nonneg (by linarith [hα.1])]; exact hα.1)
    have h_g_zero :
        ∫ y in (((α - β) / 2) - ((α + β) / 2))..(((α - β) / 2) + ((α + β) / 2)), g y = 0 := by
      simp [hg_zero]
    rw [freeWave_apply, h_plus, h_g_zero, show (α - β) / 2 - (α + β) / 2 = -β by ring] at h_le
    have h_nn : 0 ≤ (ε / 2) * |f (-β)| := by positivity
    have h_abs_eq : f (-β) = |f (-β)| := (abs_of_nonneg (hf_nn (-β))).symm
    have h_le2 : (ε / 2) * |f (-β)| ≤ |u ((α - β) / 2, (α + β) / 2)| := by
      rw [← h_abs_eq]
      exact le_trans (by linarith) (le_abs_self _)
    have hr := Real.rpow_le_rpow h_nn h_le2 (by linarith : 0 ≤ q)
    rwa [Real.mul_rpow (by positivity) (abs_nonneg _)] at hr

/-- Integral-system combined `(p, q)`-exponent blow-up bound for `g ≡ 0` and
`f' < 0` on `(0, R)`. -/
theorem integralSol_blowup_zero_combined {A B p q R : ℝ} {f g : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hR : 0 < R)
    (hf : ContDiff ℝ 1 f) (hsupp : HasInitialSupport f g R)
    (hf_deriv_neg : ∀ x ∈ Ioo 0 R, deriv f x < 0) (hg_zero : ∀ x, g x = 0) :
    ∃ ε₀ > 0, ∃ C₀ > 0, ∀ {ε T : ℝ}, 0 < ε → ε ≤ ε₀ →
      C₀ * ε ^ (-(p * (q - 1) / (q + 1))) ≤ T →
      ∀ u w : ℝ × ℝ → ℝ, IsIntegralWaveSol A B p q f g ε T u w → False := by
  rw [hasInitialSupport_iff] at hsupp
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hdf_nonpos : ∀ x ∈ Icc 0 R, deriv f x ≤ 0 := deriv_nonpos_on_Icc hf hR hsupp.1 hf_deriv_neg
  have hβ₀_pos : 0 < |deriv f (-(-(R / 2)))| ^ p := by
    rw [neg_neg]
    exact Real.rpow_pos_of_pos
      (abs_pos.mpr (ne_of_lt (hf_deriv_neg (R / 2) ⟨by linarith, by linarith⟩))) p
  set Idfp : ℝ := ∫ β in (-R)..0, |deriv f (-β)| ^ p
  have hIdfp : 0 < Idfp := intervalIntegral_pos_of_exists_pos
    ((hdf_cont.comp continuous_neg).abs.rpow_const fun _ ↦ Or.inr (by linarith))
    (fun _ _ ↦ by positivity) ⟨by linarith, by linarith⟩ hβ₀_pos
  set c_init : ℝ := (A / 4) * (1 / 2) ^ p * Idfp
  have hc_init : 0 < c_init := by dsimp only [c_init]; positivity
  obtain ⟨ε₀, hε₀, C₀, hC₀, hblow⟩ := cone_iteration_threshold (a₁ := 1) (α := p)
    hR hB hq zero_le_one le_rfl (by linarith) hc_init
  refine ⟨ε₀, hε₀, C₀, hC₀, ?_⟩
  intro ε T hε hε_le hT_ineq u w hsol
  rw [show -(p * (q - 1) / (2 + (q - 1) * 1)) = -(p * (q - 1) / (q + 1)) by ring] at hblow
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hT_ineq
  obtain ⟨hu_cont, hw_cont, _, _⟩ := isIntegralWaveSol_iff.mp hsol
  have hfree_zero : ∀ x t, 0 ≤ x → R ≤ t - x → t ≤ T → freeWave f g x t = 0 := by
    intro x t hx hRx _
    have hf1 : f (x + t) = 0 :=
      eq_zero_of_le_abs hf.continuous hsupp.1 (by rw [abs_of_nonneg (by linarith)]; linarith)
    have hf2 : f (x - t) = 0 :=
      eq_zero_of_le_abs hf.continuous hsupp.1 (by rw [abs_of_nonpos (by linarith)]; linarith)
    rw [freeWave_apply, hf1, hf2, show (∫ y in (x - t)..(x + t), g y) = 0 by simp [hg_zero]]
    ring
  refine hblow hε hε_le hT_ineq u hu_cont (fun x t hx hRx htT ↦ ?_)
    (integralSol_duhamelOp_triangle_le_u hA hB hp hq hR hT hε hsol fun x t hx hRx htT ↦
      by rw [hfree_zero x t hx hRx htT])
  have h_rect := duhamelOp_ge_rect_linear (Φ := fun r ↦ |w r| ^ p)
    (ψ := fun β ↦ (ε / 2) ^ p * |deriv f (-β)| ^ p) (le_of_lt hT) hx hRx htT
    (by linarith : -R ≤ 0) le_rfl (le_of_lt hR)
    (hw_cont.abs.rpow_const fun _ _ ↦ Or.inr (by linarith)) (fun _ _ ↦ by positivity)
    (continuous_const.mul ((hdf_cont.comp continuous_neg).abs.rpow_const
      fun _ ↦ Or.inr (by linarith))) ?_
  · have h_u := integralSol_u_ge_duhamelOp_w hB hp hq (le_of_lt hT) hsol x ⟨by linarith, htT⟩
    rw [hfree_zero x t hx hRx htT, mul_zero, zero_add] at h_u
    have h_int_eq : ∫ β in (-R)..0, (ε / 2) ^ p * |deriv f (-β)| ^ p = (ε / 2) ^ p * Idfp := by
      rw [intervalIntegral.integral_const_mul]
    have h_pow_eq : (ε / 2) ^ p = (1 / 2 : ℝ) ^ p * ε ^ p := by
      rw [div_eq_mul_one_div, Real.mul_rpow (le_of_lt hε) (by positivity)]; ring
    rw [h_int_eq, h_pow_eq] at h_rect
    have h_mul := mul_le_mul_of_nonneg_left h_rect (le_of_lt hA)
    simp only [Real.rpow_one, Real.rpow_zero, mul_one]
    have h_rhs : (c_init * ε ^ p) * (t + x - R) =
        A * ((1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ p * ε ^ p * Idfp) * (t + x - R)) := by
      dsimp only [c_init]; ring
    linarith
  · intro β hβ α hα
    have hs_mem : (α + β) / 2 ∈ Icc (0 : ℝ) T :=
      ⟨by linarith [hα.1, hβ.1], by linarith [hα.2, hβ.2]⟩
    have h_le := integralSol_freeWaveDt_le_w hA hB hp hq (le_of_lt hT) hsol
      (x := (α - β) / 2) hs_mem
    have h_plus : deriv f ((α - β) / 2 + (α + β) / 2) = 0 := by
      rw [show (α - β) / 2 + (α + β) / 2 = α by ring]
      exact deriv_eq_zero_of_le_abs hf hsupp.1
        (by rw [abs_of_nonneg (by linarith [hα.1])]; exact hα.1)
    rw [freeWaveDt_apply, h_plus, hg_zero, hg_zero,
      show (α - β) / 2 - (α + β) / 2 = -β by ring] at h_le
    have h_neg_eq : -deriv f (-β) = |deriv f (-β)| :=
      (abs_of_nonpos (hdf_nonpos (-β) ⟨by linarith [hβ.2], by linarith [hβ.1]⟩)).symm
    have h_nn : 0 ≤ (ε / 2) * |deriv f (-β)| := by positivity
    have h_le2 : (ε / 2) * |deriv f (-β)| ≤ |w ((α - β) / 2, (α + β) / 2)| := by
      rw [← h_neg_eq]
      exact le_trans (by linarith) (le_abs_self _)
    have hr := Real.rpow_le_rpow h_nn h_le2 (by linarith : 0 ≤ p)
    rwa [Real.mul_rpow (by positivity) (abs_nonneg _)] at hr

/-! ### Main Upper-Bound Lifespan Theorems (`thm:upper-bound_non-zero`, `thm:upper-bound_zero`) -/

/-- **Theorem `thm:upper-bound_non-zero`** (`arXiv:2205.07198v3`, Section 8):
For `A, B > 0`, `p, q > 1`, `R ≥ 1`, and compactly supported `(f, g) ∈ C^2(ℝ) × C^1(ℝ)` with
`supp f, supp g ⊆ [-R, R]` and `\int_{\mathbb{R}} g(x)\,dx > 0`, there exist `ε₃ > 0` and
`C > 0` independent of `ε` such that no classical `C^2(ℝ × [0, T])` solution of
`u_{tt} - u_{xx} = A|u_t|^p + B|u|^q` with initial data `(ε f, ε g)` exists whenever `0 < ε ≤ ε₃`
and `T ≥ C ε^{-(p-1)}` (for `p ≤ (q+1)/2`) or `T ≥ C ε^{-(q-1)/2}` (for `(q+1)/2 < p`). -/
theorem thm_upper_bound_non_zero {A B p q R : ℝ} {f g : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hR : 1 ≤ R)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (hsupp : HasInitialSupport f g R)
    (hg_pos : 0 < ∫ x, g x) :
    ∃ ε₃ > 0, ∃ C > 0, ∀ {ε T : ℝ},
      0 < ε → ε ≤ ε₃ →
      (if p ≤ (q + 1) / 2 then C * ε ^ (-(p - 1)) else C * ε ^ (-((q - 1) / 2))) ≤ T →
      ∀ u : ℝ × ℝ → ℝ, ¬ IsClassicalWaveSol A B p q f g ε T u := by
  have hR_pos : 0 < R := by linarith
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  obtain ⟨ε_p, hε_p, C_p, hC_p, hblow_p⟩ := integralSol_blowup_non_zero_p
    hA hB hp hq hR_pos hf1 hg.continuous hsupp hg_pos
  obtain ⟨ε_q, hε_q, C_q, hC_q, hblow_q⟩ := integralSol_blowup_non_zero_q
    hA hB hp hq hR_pos hf.continuous hg.continuous hsupp hg_pos
  refine ⟨min ε_p ε_q, lt_min hε_p hε_q, max C_p C_q, lt_of_lt_of_le hC_p (le_max_left _ _), ?_⟩
  intro ε T hε hε_le hT_ineq u hsol
  split_ifs at hT_ineq with hpq
  · have hT : 0 < T := lt_of_lt_of_le
      (mul_pos (lt_of_lt_of_le hC_p (le_max_left _ _)) (Real.rpow_pos_of_pos hε _)) hT_ineq
    have hsol_int := isC1IntegralWaveSol_to_isIntegralWaveSol
      (classicalSol_to_integralSystem hp hq hT hf hg hsol)
    have hT_p : C_p * ε ^ (-(p - 1)) ≤ T :=
      le_trans (mul_le_mul_of_nonneg_right (le_max_left C_p C_q) (by positivity)) hT_ineq
    exact hblow_p hε (le_trans hε_le (min_le_left _ _)) hT_p u _ hsol_int
  · have hT : 0 < T := lt_of_lt_of_le
      (mul_pos (lt_of_lt_of_le hC_q (le_max_right _ _)) (Real.rpow_pos_of_pos hε _)) hT_ineq
    have hsol_int := isC1IntegralWaveSol_to_isIntegralWaveSol
      (classicalSol_to_integralSystem hp hq hT hf hg hsol)
    have hT_q : C_q * ε ^ (-((q - 1) / 2)) ≤ T :=
      le_trans (mul_le_mul_of_nonneg_right (le_max_right C_p C_q) (by positivity)) hT_ineq
    exact hblow_q hε (le_trans hε_le (min_le_right _ _)) hT_q u _ hsol_int

/-- **Theorem `thm:upper-bound_zero`** (`arXiv:2205.07198v3`, Section 8):
For `A, B > 0`, `p, q > 1`, `R ≥ 1`, and compactly supported `(f, g) ∈ C^2(ℝ) × C^1(ℝ)` with
`supp f, supp g ⊆ [-R, R]`, `f ≥ 0` (`f ≢ 0`), `f' < 0` on `(0, R)`, and `g ≡ 0`, there exist
`ε₄ > 0` and `C > 0` independent of `ε` such that no classical `C^2(ℝ × [0, T])` solution of
`u_{tt} - u_{xx} = A|u_t|^p + B|u|^q` with initial data `(ε f, ε g)` exists whenever `0 < ε ≤ ε₄`
and `T ≥ C ε^{-(p-1)}` (`p ≤ (q+1)/2`), `T ≥ C ε^{-p(q-1)/(q+1)}` (`(q+1)/2 < p ≤ q`), or
`T ≥ C ε^{-q(q-1)/(q+1)}` (`q < p`). -/
theorem thm_upper_bound_zero {A B p q R : ℝ} {f g : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hR : 1 ≤ R)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (hsupp : HasInitialSupport f g R)
    (hf_nn : ∀ x, 0 ≤ f x) (hf_ne : ∃ x, f x ≠ 0)
    (hf_deriv_neg : ∀ x ∈ Ioo 0 R, deriv f x < 0) (hg_zero : ∀ x, g x = 0) :
    ∃ ε₄ > 0, ∃ C > 0, ∀ {ε T : ℝ},
      0 < ε → ε ≤ ε₄ →
      (if p ≤ (q + 1) / 2 then C * ε ^ (-(p - 1))
       else if p ≤ q then C * ε ^ (-(p * (q - 1) / (q + 1)))
       else C * ε ^ (-(q * (q - 1) / (q + 1)))) ≤ T →
      ∀ u : ℝ × ℝ → ℝ, ¬ IsClassicalWaveSol A B p q f g ε T u := by
  have hR_pos : 0 < R := by linarith
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  obtain ⟨ε_p, hε_p, C_p, hC_p, hblow_p⟩ := integralSol_blowup_zero_p
    hA hB hp hq hR_pos hf1 hsupp hf_deriv_neg hg_zero
  obtain ⟨ε_c, hε_c, C_c, hC_c, hblow_c⟩ := integralSol_blowup_zero_combined
    hA hB hp hq hR_pos hf1 hsupp hf_deriv_neg hg_zero
  obtain ⟨ε_q, hε_q, C_q, hC_q, hblow_q⟩ := integralSol_blowup_zero_q
    hA hB hp hq hR_pos hf.continuous hsupp hf_nn hf_ne hg_zero
  refine ⟨min ε_p (min ε_c ε_q), lt_min hε_p (lt_min hε_c hε_q),
    max C_p (max C_c C_q), lt_of_lt_of_le hC_p (le_max_left _ _), ?_⟩
  intro ε T hε hε_le hT_ineq u hsol
  split_ifs at hT_ineq with hpq1 hpq2
  · have hT : 0 < T := lt_of_lt_of_le
      (mul_pos (lt_of_lt_of_le hC_p (le_max_left _ _)) (Real.rpow_pos_of_pos hε _)) hT_ineq
    have hsol_int := isC1IntegralWaveSol_to_isIntegralWaveSol
      (classicalSol_to_integralSystem hp hq hT hf hg hsol)
    have hT_p : C_p * ε ^ (-(p - 1)) ≤ T :=
      le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hT_ineq
    exact hblow_p hε (le_trans hε_le (min_le_left _ _)) hT_p u _ hsol_int
  · have hT : 0 < T := lt_of_lt_of_le
      (mul_pos (lt_of_lt_of_le hC_c (le_trans (le_max_left _ _) (le_max_right _ _)))
        (Real.rpow_pos_of_pos hε _)) hT_ineq
    have hsol_int := isC1IntegralWaveSol_to_isIntegralWaveSol
      (classicalSol_to_integralSystem hp hq hT hf hg hsol)
    have hT_c : C_c * ε ^ (-(p * (q - 1) / (q + 1))) ≤ T := le_trans
      (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _))
        (by positivity)) hT_ineq
    exact hblow_c hε (le_trans hε_le (le_trans (min_le_right _ _) (min_le_left _ _)))
      hT_c u _ hsol_int
  · have hT : 0 < T := lt_of_lt_of_le
      (mul_pos (lt_of_lt_of_le hC_q (le_trans (le_max_right _ _) (le_max_right _ _)))
        (Real.rpow_pos_of_pos hε _)) hT_ineq
    have hsol_int := isC1IntegralWaveSol_to_isIntegralWaveSol
      (classicalSol_to_integralSystem hp hq hT hf hg hsol)
    have hT_q : C_q * ε ^ (-(q * (q - 1) / (q + 1))) ≤ T := le_trans
      (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _))
        (by positivity)) hT_ineq
    exact hblow_q hε (le_trans hε_le (le_trans (min_le_right _ _) (min_le_right _ _)))
      hT_q u _ hsol_int

end

end Papers.arxiv_2205_07198
