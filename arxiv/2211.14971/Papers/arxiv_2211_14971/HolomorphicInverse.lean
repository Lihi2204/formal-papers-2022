module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Gupta, Sanjay Kumar Pant, "A note on
   squeezing function and its generalizations", arXiv:2211.14971,
   https://arxiv.org/abs/2211.14971. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Biholomorphicity of Injective Holomorphic Maps on $\mathbb{C}^n$

Osgood's theorem and the holomorphic inverse function theorem on open subsets of
`EuclideanSpace ℂ (Fin n)`: every injective complex-differentiable map $f : U \to \mathbb{C}^n$
on an open set $U \subseteq \mathbb{C}^n$ has bijective Fréchet derivative everywhere on $U$,
open image $f(U)$, and complex-differentiable inverse on $f(U)$.

## Main declarations

* `Papers.arxiv_2211_14971.deriv_ne_zero_of_differentiableOn_injOn`: nonvanishing of the
  derivative of an injective holomorphic function on an open subset of `ℂ`.
* `Papers.arxiv_2211_14971.isOpen_image_and_isBiholomorphicOn_of_bijective_fderiv`: holomorphic
  inverse function theorem from pointwise bijectivity of `fderiv ℂ f z`.
* `Papers.arxiv_2211_14971.bijective_fderiv_of_differentiableOn_injOn`: Osgood's theorem
  establishing bijectivity of `fderiv ℂ f z` everywhere on an open set
  `U ⊆ EuclideanSpace ℂ (Fin n)` for injective holomorphic `f`.
* `Papers.arxiv_2211_14971.isBiholomorphicOn_image_of_differentiableOn_injOn`: openness of
  `f '' U` and `Complex.IsBiholomorphicOn f U (f '' U)` for injective holomorphic `f`.

## Source correspondence

Supports the inverse-map steps in `main.tex`:

* Section 3, Theorem 3.4 (, lines 437–438): $l_{\Omega_1}(0, w) =
  l_{g(\Omega_1)}(g(0), g(w))$ for injective holomorphic $g : \Omega_1 \to \Omega_2$.
* Section 4, Lemma 4.1 (, line 496): holomorphic inverse $g = f^{-1}$ on
  $\Omega(r) \subseteq f(D)$.

## Formalization notes

None.
-/

public section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2211_14971

section OneDimensional

/-- An injective holomorphic function on an open subset $V \subseteq \mathbb{C}$ has nonvanishing
derivative at every point of $V$. -/
theorem deriv_ne_zero_of_differentiableOn_injOn {V : Set ℂ} (hV : IsOpen V)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h V) (hinj : InjOn h V)
    {z₀ : ℂ} (hz₀ : z₀ ∈ V) :
    deriv h z₀ ≠ 0 := by
  intro hderiv0
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV z₀ hz₀
  have hball_open : IsOpen (ball z₀ r) := isOpen_ball
  have hball_conn : IsPreconnected (ball z₀ r) := (convex_ball z₀ r).isPreconnected
  have hex_deriv_ne : ∃ z₁ ∈ ball z₀ (r / 2), z₁ ≠ z₀ ∧ deriv h z₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hderiv_zero : EqOn (deriv h) 0 (ball z₀ (r / 2)) := by
      intro z hz
      by_cases hzz₀ : z = z₀
      · subst hzz₀; exact hderiv0
      · exact hall z hz hzz₀
    have hsub2 : ball z₀ (r / 2) ⊆ V :=
      (ball_subset_ball (by linarith)).trans hr_sub
    let w : ℂ := z₀ + ((r / 4 : ℝ) : ℂ)
    have hw_mem : w ∈ ball z₀ (r / 2) := by
      rw [mem_ball, dist_eq_norm]
      simp only [w, add_sub_cancel_left]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have hw_ne : w ≠ z₀ := by
      simp only [w, ne_eq, add_eq_left, Complex.ofReal_eq_zero]
      positivity
    have heq := isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball z₀ (r / 2)).isPreconnected (hh.mono hsub2) hderiv_zero
      hw_mem (mem_ball_self (half_pos hr_pos))
    exact hw_ne (hinj (hsub2 hw_mem) hz₀ heq)
  have hex_seq : ∀ k : ℕ, ∃ z ∈ ball z₀ (min (r / 2) (r / ((k : ℝ) + 2))),
      z ≠ z₀ ∧ deriv h z ≠ 0 := by
    intro k
    let rk : ℝ := min (r / 2) (r / ((k : ℝ) + 2))
    have hrk_pos : 0 < rk := lt_min (half_pos hr_pos) (by positivity)
    by_contra hall
    push Not at hall
    have hderiv_zero : EqOn (deriv h) 0 (ball z₀ rk) := by
      intro z hz
      by_cases hzz₀ : z = z₀
      · subst hzz₀; exact hderiv0
      · exact hall z hz hzz₀
    have hrk_sub : ball z₀ rk ⊆ V :=
      (ball_subset_ball ((min_le_left _ _).trans (by linarith))).trans hr_sub
    let w : ℂ := z₀ + ((rk / 2 : ℝ) : ℂ)
    have hw_mem : w ∈ ball z₀ rk := by
      rw [mem_ball, dist_eq_norm]
      simp only [w, add_sub_cancel_left]
      rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hrk_pos).le]
      linarith
    have hw_ne : w ≠ z₀ := by
      simp only [w, ne_eq, add_eq_left, Complex.ofReal_eq_zero]
      positivity
    have heq := isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball z₀ rk).isPreconnected (hh.mono hrk_sub) hderiv_zero
      hw_mem (mem_ball_self hrk_pos)
    exact hw_ne (hinj (hrk_sub hw_mem) hz₀ heq)
  choose seq hseq_ball hseq_ne hseq_deriv using hex_seq
  have hseq_lim : Tendsto seq atTop (𝓝 z₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (r / ε)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hdist : dist (seq k) z₀ < r / ((k : ℝ) + 2) :=
      lt_of_lt_of_le (mem_ball.mp (hseq_ball k)) (min_le_right _ _)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hK_le : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have hdiv_lt : r / ((k : ℝ) + 2) < ε := by
      rw [div_lt_iff₀ hk_pos]
      rw [div_lt_iff₀ hε] at hK
      nlinarith
    exact hdist.trans hdiv_lt
  have hseq_mem_ball : ∀ k, seq k ∈ ball z₀ r := fun k ↦
    ball_subset_ball ((min_le_left _ _).trans (by linarith)) (hseq_ball k)
  let q : ℕ → ℂ → ℂ := fun k z ↦ dslope h (seq k) z
  let q₀ : ℂ → ℂ := dslope h z₀
  have hq_holo : ∀ k, DifferentiableOn ℂ (q k) (ball z₀ r) := fun k ↦
    (Complex.differentiableOn_dslope (hball_open.mem_nhds (hseq_mem_ball k))).mpr
      (hh.mono hr_sub)
  have hq_ne_zero : ∀ k (z : ℂ), z ∈ ball z₀ r → q k z ≠ 0 := by
    intro k z hz
    dsimp [q]
    by_cases hzk : z = seq k
    · subst hzk
      rw [dslope_same]
      exact hseq_deriv k
    · rw [dslope_of_ne _ hzk, slope_def_field]
      refine div_ne_zero (sub_ne_zero.mpr fun heq ↦ hzk (hinj (hr_sub hz)
        (hr_sub (hseq_mem_ball k)) heq)) (sub_ne_zero.mpr hzk)
  have hanalytic : AnalyticOnNhd ℂ h (ball z₀ r) :=
    (hh.mono hr_sub).analyticOnNhd hball_open
  have hderiv_cont : ContinuousOn (deriv h) (ball z₀ r) :=
    hanalytic.deriv.continuousOn
  have hdslope_int : ∀ c ∈ ball z₀ r, ∀ z ∈ ball z₀ r,
      dslope h c z = ∫ t in (0 : ℝ)..1, deriv h (c + (t : ℂ) • (z - c)) := by
    intro c hc z hz
    by_cases hzc : z = c
    · subst hzc
      simp
    · rw [dslope_of_ne _ hzc, slope_def_field]
      have hseg_sub : ∀ t : ℝ, t ∈ uIcc (0 : ℝ) 1 → c + (t : ℂ) • (z - c) ∈ ball z₀ r := by
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        have hconv := convex_ball z₀ r hc hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
        have heq : (1 - t) • c + t • z = c + (t : ℂ) • (z - c) := by
          simp only [Complex.coe_smul]; module
        rwa [heq] at hconv
      have hhas : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ h (c + (s : ℂ) • (z - c)))
            (deriv h (c + (t : ℂ) • (z - c)) * (z - c)) t := by
        intro t ht
        have hdiff_at : DifferentiableAt ℂ h (c + (t : ℂ) • (z - c)) :=
          (hh.mono hr_sub).differentiableAt (hball_open.mem_nhds (hseg_sub t ht))
        have hline : HasDerivAt (fun s : ℝ ↦ c + (s : ℂ) • (z - c)) (1 * (z - c)) t := by
          simpa using ((Complex.ofRealCLM.hasDerivAt).smul_const (z - c)).const_add c
        have hcomp := (hdiff_at.hasDerivAt).scomp t hline
        simpa [Function.comp_def, smul_eq_mul, one_mul, mul_comm] using hcomp
      have hint_cont : IntervalIntegrable (fun t : ℝ ↦ deriv h (c + (t : ℂ) • (z - c)))
          MeasureTheory.volume 0 1 :=
        ContinuousOn.intervalIntegrable (hderiv_cont.comp (by fun_prop) fun t ht ↦ hseg_sub t ht)
      have hint_mul := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hhas t ht) (hint_cont.mul_const (z - c))
      rw [intervalIntegral.integral_mul_const] at hint_mul
      simp only [Complex.ofReal_one, one_smul, add_sub_cancel, Complex.ofReal_zero, zero_smul,
        add_zero] at hint_mul
      rw [div_eq_iff (sub_ne_zero.mpr hzc)]
      exact hint_mul.symm
  have hq_lim : TendstoLocallyUniformlyOn q q₀ atTop (ball z₀ r) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hball_open]
    intro K hK_sub hK_cpt
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let B₁ : Set ℂ := closedBall z₀ (r / 2)
    have hB₁_sub : B₁ ⊆ ball z₀ r := closedBall_subset_ball (by linarith)
    let S : Set ℂ := {w : ℂ | ∃ (c : ℂ) (z : ℂ) (t : ℝ),
      c ∈ B₁ ∧ z ∈ K ∧ t ∈ Icc (0 : ℝ) 1 ∧ w = c + (t : ℂ) • (z - c)}
    have hS_eq : S = (fun p : (ℂ × ℂ) × ℝ ↦ p.1.1 + (p.2 : ℂ) • (p.1.2 - p.1.1)) ''
        ((B₁ ×ˢ K) ×ˢ Icc (0 : ℝ) 1) := by
      ext w; simp [S]; aesop
    have hS_cpt : IsCompact S := by
      rw [hS_eq]
      exact (((isCompact_closedBall z₀ (r / 2)).prod hK_cpt).prod isCompact_Icc).image (by fun_prop)
    have hS_sub : S ⊆ ball z₀ r := by
      rintro _ ⟨c, z, t, hc, hz, ht, rfl⟩
      have hconv := convex_ball z₀ r (hB₁_sub hc) (hK_sub hz)
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      have heq : (1 - t) • c + t • z = c + (t : ℂ) • (z - c) := by
        simp only [Complex.coe_smul]; module
      rwa [heq] at hconv
    have hunif : UniformContinuousOn (deriv h) S :=
      hS_cpt.uniformContinuousOn_of_continuous (hderiv_cont.mono hS_sub)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hseq_lim (min δ (r / 2))
      (lt_min hδ_pos (half_pos hr_pos))
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk z hz ↦ ?_⟩
    have hseq_B₁ : seq k ∈ B₁ :=
      mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le (hN k hk) (min_le_right _ _)))
    have hz₀_B₁ : z₀ ∈ B₁ := mem_closedBall_self (by positivity)
    dsimp [q, q₀]
    rw [hdslope_int z₀ (mem_ball_self hr_pos) z (hK_sub hz),
      hdslope_int (seq k) (hseq_mem_ball k) z (hK_sub hz), dist_eq_norm]
    have hsub_int : (∫ t in (0 : ℝ)..1, deriv h (z₀ + (t : ℂ) • (z - z₀))) -
        (∫ t in (0 : ℝ)..1, deriv h (seq k + (t : ℂ) • (z - seq k))) =
        ∫ t in (0 : ℝ)..1, (deriv h (z₀ + (t : ℂ) • (z - z₀)) -
          deriv h (seq k + (t : ℂ) • (z - seq k))) := by
      refine (intervalIntegral.integral_sub ?_ ?_).symm
      · refine ContinuousOn.intervalIntegrable (hderiv_cont.comp (by fun_prop) fun t ht ↦ ?_)
        rw [uIcc_of_le zero_le_one] at ht
        exact hS_sub ⟨z₀, z, t, hz₀_B₁, hz, ht, rfl⟩
      · refine ContinuousOn.intervalIntegrable (hderiv_cont.comp (by fun_prop) fun t ht ↦ ?_)
        rw [uIcc_of_le zero_le_one] at ht
        exact hS_sub ⟨seq k, z, t, hseq_B₁, hz, ht, rfl⟩
    rw [hsub_int]
    have hbound : ∀ t ∈ uIcc (0 : ℝ) 1,
        ‖deriv h (z₀ + (t : ℂ) • (z - z₀)) - deriv h (seq k + (t : ℂ) • (z - seq k))‖ ≤ ε / 2 := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hp1 : z₀ + (t : ℂ) • (z - z₀) ∈ S := ⟨z₀, z, t, hz₀_B₁, hz, ht, rfl⟩
      have hp2 : seq k + (t : ℂ) • (z - seq k) ∈ S := ⟨seq k, z, t, hseq_B₁, hz, ht, rfl⟩
      have hdist_pts : dist (z₀ + (t : ℂ) • (z - z₀)) (seq k + (t : ℂ) • (z - seq k)) < δ := by
        rw [dist_eq_norm]
        have heq : (z₀ + (t : ℂ) • (z - z₀)) - (seq k + (t : ℂ) • (z - seq k)) =
            ((1 - t : ℝ) : ℂ) • (z₀ - seq k) := by
          simp only [Complex.coe_smul]; module
        rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
        have h1t : 1 - t ≤ 1 := by linarith [ht.1]
        have hdk : ‖z₀ - seq k‖ < δ := by
          rw [← dist_eq_norm, dist_comm]
          exact lt_of_lt_of_le (hN k hk) (min_le_left _ _)
        nlinarith [norm_nonneg (z₀ - seq k)]
      rw [← dist_eq_norm]
      exact (hδ _ hp1 _ hp2 hdist_pts).le
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t ht ↦ hbound t (uIoc_subset_uIcc ht))
    simp only [sub_zero, abs_one, mul_one] at hint_le
    linarith
  have hhurw := Complex.hurwitz_forall_ne_or_forall_eq_zero hball_open hball_conn
    (Eventually.of_forall hq_holo) hq_lim
    (Eventually.of_forall hq_ne_zero).frequently
  rcases hhurw with hall_ne | hall_zero
  · have hq₀_z₀ : q₀ z₀ = 0 := by
      dsimp [q₀]
      rw [dslope_same]
      exact hderiv0
    exact hall_ne z₀ (mem_ball_self hr_pos) hq₀_z₀
  · let w : ℂ := z₀ + ((r / 2 : ℝ) : ℂ)
    have hw_mem : w ∈ ball z₀ r := by
      rw [mem_ball, dist_eq_norm]
      simp only [w, add_sub_cancel_left]
      rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hr_pos).le]
      linarith
    have hw_ne : w ≠ z₀ := by
      simp only [w, ne_eq, add_eq_left, Complex.ofReal_eq_zero]
      positivity
    have hq₀_w := hall_zero w hw_mem
    dsimp [q₀] at hq₀_w
    rw [dslope_of_ne _ hw_ne, slope_def_field, div_eq_zero_iff] at hq₀_w
    rcases hq₀_w with hsub0 | hden0
    · exact hw_ne (hinj (hr_sub hw_mem) hz₀ (sub_eq_zero.mp hsub0))
    · exact sub_ne_zero.mpr hw_ne hden0

end OneDimensional

section InverseFunctionTheorem

/-- **Holomorphic inverse function theorem**: if $f : U \to \mathbb{C}^n$ is complex
differentiable and injective on an open set $U \subseteq \mathbb{C}^n$ and `fderiv ℂ f z` is
bijective at every $z \in U$, then $f(U)$ is open and $f$ is biholomorphic from $U$ onto $f(U)$. -/
theorem isOpen_image_and_isBiholomorphicOn_of_bijective_fderiv {n : ℕ}
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U)
    (hbij_df : ∀ z ∈ U, Function.Bijective (fderiv ℂ f z)) :
    IsOpen (f '' U) ∧ Complex.IsBiholomorphicOn f U (f '' U) := by
  classical
  have hcd_on : ContDiffOn ℂ 2 f U := hf.contDiffOn_of_finiteDimensional hU
  have hstrict : ∀ z ∈ U,
      ∃ (df_eq : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n)),
        HasStrictFDerivAt f
          (df_eq : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) z := by
    intro z hz
    let df_eq : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
      ContinuousLinearEquiv.ofBijective (fderiv ℂ f z)
        (LinearMap.ker_eq_bot.mpr (hbij_df z hz).1)
        (LinearMap.range_eq_top.mpr (hbij_df z hz).2)
    have hcd : ContDiffAt ℂ 2 f z := (hcd_on z hz).contDiffAt (hU.mem_nhds hz)
    exact ⟨df_eq,
      hcd.hasStrictFDerivAt (hcd.differentiableAt (by norm_num)).hasFDerivAt (by norm_num)⟩
  have himg_open : IsOpen (f '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨df_eq, hf_strict⟩ := hstrict z hz
    rw [← hf_strict.map_nhds_eq_of_equiv]
    exact image_mem_map (hU.mem_nhds hz)
  let g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) :=
    fun w ↦ if hw : w ∈ f '' U then Classical.choose hw else 0
  have hg_mem_U : ∀ w (hw : w ∈ f '' U), g w ∈ U := fun w hw ↦ by
    dsimp [g]
    split_ifs
    exact (Classical.choose_spec hw).1
  have hfg : ∀ w (hw : w ∈ f '' U), f (g w) = w := fun w hw ↦ by
    dsimp [g]
    split_ifs
    exact (Classical.choose_spec hw).2
  have hgf : ∀ z ∈ U, g (f z) = z := fun z hz ↦
    hinj (hg_mem_U _ ⟨z, hz, rfl⟩) hz (hfg _ ⟨z, hz, rfl⟩)
  have hg_diff : DifferentiableOn ℂ g (f '' U) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨df_eq, hf_strict⟩ := hstrict z hz
    have hev_left : ∀ᶠ x in 𝓝 z, g (f x) = x :=
      eventually_of_mem (hU.mem_nhds hz) hgf
    have hev_right : ∀ᶠ y in 𝓝 (f z), g y = hf_strict.localInverse f df_eq z y :=
      hf_strict.localInverse_unique hev_left
    exact (hf_strict.to_localInverse.differentiableAt.congr_of_eventuallyEq
      hev_right).differentiableWithinAt
  exact ⟨himg_open, Complex.IsBiholomorphicOn.of_inv hf hg_diff (mapsTo_image f U)
    hg_mem_U hgf hfg⟩

end InverseFunctionTheorem

section OsgoodTheorem

private noncomputable def equivFinOne : ℂ ≃L[ℂ] EuclideanSpace ℂ (Fin 1) :=
  { toFun := fun c ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ c)
    map_add' := fun x y ↦ by ext i; simp
    map_smul' := fun c x ↦ by ext i; simp
    invFun := fun v ↦ v 0
    left_inv := fun _ ↦ rfl
    right_inv := fun v ↦ by ext i; fin_cases i; rfl
    continuous_toFun :=
      (WithLp.linearEquiv 2 ℂ (Fin 1 → ℂ)).symm.toContinuousLinearEquiv.continuous.comp
        (continuous_pi fun _ ↦ continuous_id)
    continuous_invFun := (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).continuous }

private noncomputable def dropCoord {n : ℕ} (j₀ : Fin (n + 1)) :
    EuclideanSpace ℂ (Fin (n + 1)) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (((WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toContinuousLinearEquiv :
      (Fin n → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin n))).comp
    (ContinuousLinearMap.pi fun i : Fin n ↦
      EuclideanSpace.proj (𝕜 := ℂ) (j₀.succAbove i))

private lemma eq_of_apply_eq_of_dropCoord_eq {n : ℕ} (j₀ : Fin (n + 1))
    {w₁ w₂ : EuclideanSpace ℂ (Fin (n + 1))}
    (hj₀ : w₁ j₀ = w₂ j₀) (hdrop : dropCoord j₀ w₁ = dropCoord j₀ w₂) :
    w₁ = w₂ := by
  ext j
  by_cases hj : j = j₀
  · subst hj; exact hj₀
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
    have h := congr_arg (fun v : EuclideanSpace ℂ (Fin n) ↦ v i) hdrop
    dsimp [dropCoord] at h
    exact h

private noncomputable def splitEquiv {n : ℕ}
    (ℓ : EuclideanSpace ℂ (Fin (n + 1)) →L[ℂ] ℂ)
    (u₀ : EuclideanSpace ℂ (Fin (n + 1))) (hu₀ : ℓ u₀ ≠ 0) :
    (ℂ × EuclideanSpace ℂ (Fin n)) ≃L[ℂ] EuclideanSpace ℂ (Fin (n + 1)) := by
  have hrange : LinearMap.range (ℓ : EuclideanSpace ℂ (Fin (n + 1)) →ₗ[ℂ] ℂ) = ⊤ := by
    rw [eq_top_iff]
    intro c _
    refine ⟨(c / ℓ u₀) • u₀, ?_⟩
    simp [map_smul, div_mul_cancel₀ _ hu₀]
  have hker_dim :
      Module.finrank ℂ (LinearMap.ker (ℓ : EuclideanSpace ℂ (Fin (n + 1)) →ₗ[ℂ] ℂ)) = n := by
    have hrk :=
      LinearMap.finrank_range_add_finrank_ker (ℓ : EuclideanSpace ℂ (Fin (n + 1)) →ₗ[ℂ] ℂ)
    rw [hrange, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrk
    omega
  let e_ker : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ]
      LinearMap.ker (ℓ : EuclideanSpace ℂ (Fin (n + 1)) →ₗ[ℂ] ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [hker_dim])
  let T : (ℂ × EuclideanSpace ℂ (Fin n)) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (n + 1)) :=
    { toFun := fun p ↦ (p.1 / ℓ u₀) • u₀ + (e_ker p.2 : EuclideanSpace ℂ (Fin (n + 1)))
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, add_div, add_smul, map_add, Submodule.coe_add]
        module
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_div_assoc, mul_smul, map_smul,
          Submodule.coe_smul_of_tower, RingHom.id_apply, smul_add]
      invFun := fun v ↦
        (ℓ v, e_ker.symm ⟨v - (ℓ v / ℓ u₀) • u₀, by
          rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_smul, smul_eq_mul,
            div_mul_cancel₀ _ hu₀, sub_self]⟩)
      left_inv := fun p ↦ by
        ext
        · have hmem := (e_ker p.2).2
          rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmem
          simp [map_add, map_smul, div_mul_cancel₀ _ hu₀, hmem]
        · have hmem := (e_ker p.2).2
          rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmem
          have hℓp :
              ℓ ((p.1 / ℓ u₀) • u₀ + (e_ker p.2 : EuclideanSpace ℂ (Fin (n + 1)))) = p.1 := by
            simp [map_add, map_smul, div_mul_cancel₀ _ hu₀, hmem]
          simp only [hℓp, add_sub_cancel_left, Subtype.coe_eta, LinearEquiv.symm_apply_apply]
      right_inv := fun v ↦ by
        simp [Submodule.coe_mk] }
  exact T.toContinuousLinearEquiv

private lemma splitEquiv_apply_zero_fst {n : ℕ}
    (ℓ : EuclideanSpace ℂ (Fin (n + 1)) →L[ℂ] ℂ)
    (u₀ : EuclideanSpace ℂ (Fin (n + 1))) (hu₀ : ℓ u₀ ≠ 0) (c : ℂ) :
    splitEquiv ℓ u₀ hu₀ (c, 0) = (c / ℓ u₀) • u₀ := by
  simp [splitEquiv]

private lemma apply_splitEquiv {n : ℕ}
    (ℓ : EuclideanSpace ℂ (Fin (n + 1)) →L[ℂ] ℂ)
    (u₀ : EuclideanSpace ℂ (Fin (n + 1))) (hu₀ : ℓ u₀ ≠ 0)
    (p : ℂ × EuclideanSpace ℂ (Fin n)) :
    ℓ (splitEquiv ℓ u₀ hu₀ p) = p.1 := by
  have h := congr_arg Prod.fst ((splitEquiv ℓ u₀ hu₀).symm_apply_apply p)
  simpa [splitEquiv] using h

private lemma exists_implicit_slice {n : ℕ}
    {U : Set (EuclideanSpace ℂ (Fin (n + 1)))} (hU : IsOpen U)
    {h : EuclideanSpace ℂ (Fin (n + 1)) → ℂ} (hh : DifferentiableOn ℂ h U)
    {z₀ : EuclideanSpace ℂ (Fin (n + 1))} (hz₀ : z₀ ∈ U) (hhz₀ : h z₀ = 0)
    {u₀ : EuclideanSpace ℂ (Fin (n + 1))} (hu₀ : fderiv ℂ h z₀ u₀ ≠ 0) :
    ∃ δ > 0, ∃ ι : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin (n + 1)),
      ι 0 = z₀ ∧ MapsTo ι (ball 0 δ) U ∧ DifferentiableOn ℂ ι (ball 0 δ) ∧
      InjOn ι (ball 0 δ) ∧ (∀ y ∈ ball 0 δ, h (ι y) = 0) ∧
      (∀ v ∈ LinearMap.ker (fderiv ℂ h z₀ : EuclideanSpace ℂ (Fin (n + 1)) →ₗ[ℂ] ℂ),
        ∃ y : EuclideanSpace ℂ (Fin n), fderiv ℂ ι 0 y = v) ∧
      (∀ y ∈ ball 0 δ, ∀ c ∈ ball (0 : ℂ) δ, h (ι y + c • u₀) = 0 → c = 0) := by
  let ℓ : EuclideanSpace ℂ (Fin (n + 1)) →L[ℂ] ℂ := fderiv ℂ h z₀
  let T := splitEquiv ℓ u₀ hu₀
  let Φ : ℂ × EuclideanSpace ℂ (Fin n) → ℂ × EuclideanSpace ℂ (Fin n) :=
    fun p ↦ (h (z₀ + T p), p.2)
  have hU' : IsOpen {p : ℂ × EuclideanSpace ℂ (Fin n) | z₀ + T p ∈ U} :=
    hU.preimage (continuous_const.add T.continuous)
  have h0_mem : (0 : ℂ × EuclideanSpace ℂ (Fin n)) ∈ {p | z₀ + T p ∈ U} := by
    simpa using hz₀
  have hΦ_diff : DifferentiableOn ℂ Φ {p | z₀ + T p ∈ U} :=
    (hh.comp ((differentiable_const z₀).add T.differentiable).differentiableOn
      fun _ hp ↦ hp).prodMk differentiable_snd.differentiableOn
  have hΦ_at : HasFDerivAt Φ
      (ContinuousLinearMap.id ℂ (ℂ × EuclideanSpace ℂ (Fin n))) 0 := by
    have hh_at : HasFDerivAt h ℓ (z₀ + T 0) := by
      simpa using (hh.differentiableAt (hU.mem_nhds hz₀)).hasFDerivAt
    have haff_at : HasFDerivAt (fun p : ℂ × EuclideanSpace ℂ (Fin n) ↦ z₀ + T p)
        (T : ℂ × EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin (n + 1))) 0 :=
      (T.hasFDerivAt).const_add z₀
    have h1 : HasFDerivAt (fun p ↦ h (z₀ + T p)) (ℓ.comp (T : _ →L[ℂ] _)) 0 :=
      hh_at.comp 0 haff_at
    have hcomp_eq :
        ℓ.comp (T : ℂ × EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin (n + 1))) =
          ContinuousLinearMap.fst ℂ ℂ (EuclideanSpace ℂ (Fin n)) :=
      ContinuousLinearMap.ext fun p ↦ apply_splitEquiv ℓ u₀ hu₀ p
    rw [hcomp_eq] at h1
    exact h1.prodMk hasFDerivAt_snd
  have hΦ_strict : HasStrictFDerivAt Φ
      ((ContinuousLinearEquiv.refl ℂ (ℂ × EuclideanSpace ℂ (Fin n)) :
        ℂ × EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ × EuclideanSpace ℂ (Fin n))) 0 := by
    have hcd : ContDiffAt ℂ 2 Φ 0 :=
      ((hΦ_diff.contDiffOn_of_finiteDimensional (n := 2) hU') 0 h0_mem).contDiffAt
        (hU'.mem_nhds h0_mem)
    have hs := hcd.hasStrictFDerivAt hΦ_at (by norm_num)
    simpa using hs
  let φ := hΦ_strict.toOpenPartialHomeomorph Φ
  have hΦ0 : Φ 0 = 0 := by
    ext <;> simp [Φ, hhz₀]
  have h0_tgt : (0 : ℂ × EuclideanSpace ℂ (Fin n)) ∈ φ.target := by
    rw [← hΦ0]
    exact hΦ_strict.image_mem_toOpenPartialHomeomorph_target
  have hΦ_cd : ContDiffOn ℂ 2 Φ {p | z₀ + T p ∈ U} :=
    hΦ_diff.contDiffOn_of_finiteDimensional hU'
  have hdf_cont : ContinuousAt (fderiv ℂ Φ) 0 :=
    ((hΦ_cd 0 h0_mem).contDiffAt (hU'.mem_nhds h0_mem)).continuousAt_fderiv (by norm_num)
  have hunit_nhds :
      {p | ‖ContinuousLinearMap.id ℂ (ℂ × EuclideanSpace ℂ (Fin n)) - fderiv ℂ Φ p‖ < 1} ∈
        𝓝 (0 : ℂ × EuclideanSpace ℂ (Fin n)) :=
    (continuousAt_const.sub hdf_cont).norm.eventually
      (gt_mem_nhds (by simp [hΦ_at.fderiv]))
  have hsymm0 : φ.symm 0 = 0 := by
    have hφ0' : φ 0 = 0 := by
      rw [hΦ_strict.toOpenPartialHomeomorph_coe]
      exact hΦ0
    calc φ.symm 0 = φ.symm (φ 0) := by rw [hφ0']
      _ = 0 := φ.left_inv hΦ_strict.mem_toOpenPartialHomeomorph_source
  let goodSrc : Set (ℂ × EuclideanSpace ℂ (Fin n)) :=
    φ.source ∩ {p | z₀ + T p ∈ U} ∩
      interior {p | ‖ContinuousLinearMap.id ℂ (ℂ × EuclideanSpace ℂ (Fin n)) - fderiv ℂ Φ p‖ < 1}
  have hopen_goodSrc : IsOpen goodSrc :=
    (φ.open_source.inter hU').inter isOpen_interior
  have h0_goodSrc : (0 : ℂ × EuclideanSpace ℂ (Fin n)) ∈ goodSrc :=
    ⟨⟨hΦ_strict.mem_toOpenPartialHomeomorph_source, h0_mem⟩,
      mem_interior_iff_mem_nhds.mpr hunit_nhds⟩
  have hopen_good : IsOpen (φ.target ∩ φ.symm ⁻¹' goodSrc) :=
    φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hopen_goodSrc
  have h0_good : (0 : ℂ × EuclideanSpace ℂ (Fin n)) ∈ φ.target ∩ φ.symm ⁻¹' goodSrc := by
    refine ⟨h0_tgt, ?_⟩
    rw [mem_preimage, hsymm0]
    exact h0_goodSrc
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hopen_good 0 h0_good
  let ψ_shift : EuclideanSpace ℂ (Fin n) × ℂ → ℂ × EuclideanSpace ℂ (Fin n) :=
    fun yc ↦ φ.symm (0, yc.1) + (yc.2 * ℓ u₀, 0)
  have hψ_cont : ContinuousAt ψ_shift 0 := by
    have hsymm_cont : ContinuousAt φ.symm (0, (0 : EuclideanSpace ℂ (Fin n))) :=
      φ.continuousAt_symm h0_tgt
    have hpair : ContinuousAt (fun yc : EuclideanSpace ℂ (Fin n) × ℂ ↦
        ((0 : ℂ), yc.1)) 0 :=
      continuousAt_const.prodMk continuous_fst.continuousAt
    have hcomp_symm : ContinuousAt (fun yc : EuclideanSpace ℂ (Fin n) × ℂ ↦
        φ.symm (0, yc.1)) 0 :=
      ContinuousAt.comp (g := φ.symm)
        (f := fun yc : EuclideanSpace ℂ (Fin n) × ℂ ↦ ((0 : ℂ), yc.1)) hsymm_cont hpair
    exact hcomp_symm.add
      ((continuous_snd.continuousAt.mul continuousAt_const).prodMk continuousAt_const)
  have hψ0 : ψ_shift 0 = 0 := by
    have hpair0 : ((0 : ℂ), (0 : EuclideanSpace ℂ (Fin n))) = 0 := rfl
    change φ.symm ((0 : ℂ), (0 : EuclideanSpace ℂ (Fin n))) + (0 * ℓ u₀, 0) = 0
    rw [hpair0, hsymm0, zero_mul]
    simp
  have hsrc_nhds : φ.source ∈ 𝓝 (ψ_shift 0) := by
    rw [hψ0]
    exact φ.open_source.mem_nhds hΦ_strict.mem_toOpenPartialHomeomorph_source
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.eventually_nhds_iff.mp
    (hψ_cont.tendsto.eventually hsrc_nhds)
  let δ : ℝ := min (r₁ / 2) (r₂ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)
  let ι : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin (n + 1)) :=
    fun y ↦ z₀ + T (φ.symm (0, y))
  have hy_good : ∀ y ∈ ball (0 : EuclideanSpace ℂ (Fin n)) δ,
      (0, y) ∈ φ.target ∩ φ.symm ⁻¹' goodSrc := by
    intro y hy
    refine hr₁_sub ?_
    rw [mem_ball, dist_zero_right] at hy ⊢
    rw [Prod.norm_def]
    simp only [norm_zero, max_eq_right (norm_nonneg y)]
    have : δ ≤ r₁ / 2 := min_le_left _ _
    linarith
  refine ⟨δ, hδ_pos, ι, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change z₀ + T (φ.symm 0) = z₀
    rw [hsymm0]
    simp
  · intro y hy
    exact (hy_good y hy).2.1.2
  · intro y hy
    let p := φ.symm (0, y)
    have hp_src : p ∈ φ.source := (hy_good y hy).2.1.1
    have hp_U' : p ∈ {p | z₀ + T p ∈ U} := (hy_good y hy).2.1.2
    have hp_unit :
        ‖ContinuousLinearMap.id ℂ (ℂ × EuclideanSpace ℂ (Fin n)) - fderiv ℂ Φ p‖ < 1 :=
      interior_subset (hy_good y hy).2.2
    let u := Units.oneSub
      (ContinuousLinearMap.id ℂ (ℂ × EuclideanSpace ℂ (Fin n)) - fderiv ℂ Φ p) hp_unit
    let df_eq : (ℂ × EuclideanSpace ℂ (Fin n)) ≃L[ℂ] (ℂ × EuclideanSpace ℂ (Fin n)) :=
      { toFun := u.val
        map_add' := map_add u.val
        map_smul' := map_smul u.val
        invFun := u.inv
        left_inv := fun x ↦ congrArg (fun L : _ →L[ℂ] _ ↦ L x) u.inv_mul
        right_inv := fun x ↦ congrArg (fun L : _ →L[ℂ] _ ↦ L x) u.mul_inv
        continuous_toFun := u.val.cont
        continuous_invFun := u.inv.cont }
    have hdf_eq : (df_eq : _ →L[ℂ] _) = fderiv ℂ Φ p := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      change u.val v = _
      simp [u, Units.oneSub, sub_sub_cancel]
    have hp_cd : ContDiffAt ℂ 2 Φ p := (hΦ_cd p hp_U').contDiffAt (hU'.mem_nhds hp_U')
    have hp_strict : HasStrictFDerivAt Φ (df_eq : _ →L[ℂ] _) p := by
      rw [hdf_eq]
      exact hp_cd.hasStrictFDerivAt (hp_cd.differentiableAt (by norm_num)).hasFDerivAt (by norm_num)
    have hev_left : ∀ᶠ x in 𝓝 p, φ.symm (Φ x) = x := by
      filter_upwards [φ.open_source.mem_nhds hp_src] with x hx
      rw [← hΦ_strict.toOpenPartialHomeomorph_coe]
      exact φ.left_inv hx
    have hev_right : ∀ᶠ q in 𝓝 (Φ p), φ.symm q = hp_strict.localInverse Φ df_eq p q :=
      hp_strict.localInverse_unique hev_left
    have hΦp : Φ p = (0, y) := by
      rw [← hΦ_strict.toOpenPartialHomeomorph_coe]
      exact φ.right_inv (hy_good y hy).1
    have hsymm_at : DifferentiableAt ℂ φ.symm (0, y) := by
      rw [← hΦp]
      exact hp_strict.to_localInverse.differentiableAt.congr_of_eventuallyEq hev_right
    have hpair_at : DifferentiableAt ℂ (fun w : EuclideanSpace ℂ (Fin n) ↦ ((0 : ℂ), w)) y :=
      (differentiableAt_const (0 : ℂ)).prodMk differentiableAt_id
    exact
      ((T.differentiableAt.comp _ (hsymm_at.comp y hpair_at)).const_add z₀).differentiableWithinAt
  · intro y₁ hy₁ y₂ hy₂ heq
    have hT_eq : φ.symm (0, y₁) = φ.symm (0, y₂) :=
      T.injective (add_left_cancel heq)
    have hΦ_eq := congrArg Φ hT_eq
    rw [← hΦ_strict.toOpenPartialHomeomorph_coe] at hΦ_eq
    rw [φ.right_inv (hy_good y₁ hy₁).1, φ.right_inv (hy_good y₂ hy₂).1] at hΦ_eq
    exact congrArg Prod.snd hΦ_eq
  · intro y hy
    have hright := congrArg Prod.fst (φ.right_inv (hy_good y hy).1)
    rw [hΦ_strict.toOpenPartialHomeomorph_coe] at hright
    simpa [Φ, ι] using hright
  · intro v hv
    have hv_eq : T (0, (T.symm v).2) = v := by
      have hℓv : ℓ v = 0 := hv
      have hsymm : T.symm v = (0, (T.symm v).2) := by
        ext
        · simpa [T, splitEquiv] using hℓv
        · rfl
      rw [← hsymm]
      exact T.apply_symm_apply v
    refine ⟨(T.symm v).2, ?_⟩
    let idL : ℂ × EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ × EuclideanSpace ℂ (Fin n) :=
      ((ContinuousLinearEquiv.refl ℂ (ℂ × EuclideanSpace ℂ (Fin n))).symm :
        ℂ × EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ × EuclideanSpace ℂ (Fin n))
    have hsymm_at : HasFDerivAt φ.symm idL (0, 0) := by
      have h00 : Φ 0 = (0, 0) := hΦ0
      rw [← h00]
      exact hΦ_strict.to_localInverse.hasFDerivAt
    have hpair_at : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦ ((0 : ℂ), w))
        ((0 : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ _)) 0 :=
      (hasFDerivAt_const (0 : ℂ) (0 : EuclideanSpace ℂ (Fin n))).prodMk (hasFDerivAt_id 0)
    have hcomp_at : HasFDerivAt ι
        ((T : ℂ × EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin (n + 1))).comp
          (idL.comp ((0 : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).prod
            (ContinuousLinearMap.id ℂ _)))) 0 := by
      exact (T.hasFDerivAt.comp 0 (hsymm_at.comp 0 hpair_at)).const_add z₀
    rw [hcomp_at.fderiv]
    simpa [idL] using hv_eq
  · intro y hy c hc hzero
    have hshift_src : φ.symm (0, y) + (c * ℓ u₀, 0) ∈ φ.source := by
      refine hr₂_sub (y := (y, c)) ?_
      rw [dist_zero_right, Prod.norm_def, max_lt_iff]
      refine ⟨?_, ?_⟩
      · have : δ ≤ r₂ / 2 := min_le_right _ _
        linarith [mem_ball_zero_iff.mp hy]
      · have : δ ≤ r₂ / 2 := min_le_right _ _
        linarith [mem_ball_zero_iff.mp hc]
    have hT_shift : ι y + c • u₀ = z₀ + T (φ.symm (0, y) + (c * ℓ u₀, 0)) := by
      dsimp [ι]
      rw [map_add, splitEquiv_apply_zero_fst, mul_div_cancel_right₀ _ hu₀]
      module
    have hΦ_shift : Φ (φ.symm (0, y) + (c * ℓ u₀, 0)) = (0, y) := by
      refine Prod.ext ?_ ?_
      · change h (z₀ + T (φ.symm (0, y) + (c * ℓ u₀, 0))) = 0
        rw [← hT_shift]
        exact hzero
      · change (φ.symm (0, y)).2 + 0 = y
        rw [add_zero]
        have hright := congrArg Prod.snd (φ.right_inv (hy_good y hy).1)
        rw [hΦ_strict.toOpenPartialHomeomorph_coe] at hright
        exact hright
    have heq_pts : φ.symm (0, y) + (c * ℓ u₀, 0) = φ.symm (0, y) := by
      refine φ.injOn hshift_src (hy_good y hy).2.1.1 ?_
      rw [hΦ_strict.toOpenPartialHomeomorph_coe, hΦ_shift, ← hΦ_strict.toOpenPartialHomeomorph_coe,
        φ.right_inv (hy_good y hy).1]
    have hc_mul : c * ℓ u₀ = 0 := by
      have := congrArg Prod.fst heq_pts
      simpa using this
    exact (mul_eq_zero.mp hc_mul).resolve_right hu₀

private lemma iteratedDeriv_line_eq_iteratedFDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {U : Set E} (hU : IsOpen U) {f : E → ℂ}
    (hf : AnalyticOnNhd ℂ f U) {z u : E} {ρ : ℝ}
    (hmaps : MapsTo (fun ζ : ℂ ↦ z + ζ • u) (ball (0 : ℂ) ρ) U) :
    ∀ (k : ℕ) (ζ : ℂ), ζ ∈ ball (0 : ℂ) ρ →
      iteratedDeriv k (fun w : ℂ ↦ f (z + w • u)) ζ =
        iteratedFDeriv ℂ k f (z + ζ • u) (fun _ ↦ u)
  | 0, ζ, _ => by simp
  | k + 1, ζ, hζ => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun w : ℂ ↦ f (z + w • u)) =ᶠ[𝓝 ζ]
        fun w ↦ iteratedFDeriv ℂ k f (z + w • u) (fun _ ↦ u) :=
      eventually_of_mem (isOpen_ball.mem_nhds hζ)
        (iteratedDeriv_line_eq_iteratedFDeriv hU hf hmaps k)
    rw [hev.deriv_eq]
    have hpt_mem : z + ζ • u ∈ U := hmaps hζ
    have hiter_diff : DifferentiableAt ℂ (iteratedFDeriv ℂ k f) (z + ζ • u) :=
      ((hf.iteratedFDeriv k) _ hpt_mem).differentiableAt
    have hline_deriv : HasDerivAt (fun w : ℂ ↦ z + w • u) u ζ := by
      simpa using ((hasDerivAt_id ζ).smul_const u).const_add z
    have hcomp_deriv :=
      ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin k ↦ E) ℂ (fun _ ↦ u)).hasFDerivAt.comp
        (z + ζ • u) hiter_diff.hasFDerivAt).comp_hasDerivAt ζ hline_deriv
    refine hcomp_deriv.deriv.trans ?_
    rw [fderiv_iteratedFDeriv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
      Function.comp_apply, continuousMultilinearCurryLeftEquiv_apply]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl

/-- **Osgood's theorem**: every injective complex-differentiable map $f : U \to \mathbb{C}^n$ on
an open set $U \subseteq \mathbb{C}^n$ has bijective Fréchet derivative at every point of $U$. -/
theorem bijective_fderiv_of_differentiableOn_injOn :
    ∀ {n : ℕ} {U : Set (EuclideanSpace ℂ (Fin n))} (_hU : IsOpen U)
      {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
      (_hf : DifferentiableOn ℂ f U) (_hinj : InjOn f U)
      {z₀ : EuclideanSpace ℂ (Fin n)} (_hz₀ : z₀ ∈ U),
      Function.Bijective (fderiv ℂ f z₀)
  | 0, _, _, _, _, _, _, _ =>
    ⟨fun x y _ ↦ Subsingleton.elim x y, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
  | 1, U, hU, f, hf, hinj, z₀, hz₀ => by
    let V : Set ℂ := equivFinOne ⁻¹' U
    have hV : IsOpen V := hU.preimage equivFinOne.continuous
    let h : ℂ → ℂ := equivFinOne.symm ∘ f ∘ equivFinOne
    have hf_comp : DifferentiableOn ℂ (f ∘ equivFinOne) V :=
      hf.comp equivFinOne.differentiable.differentiableOn (fun _ hx ↦ hx)
    have hh : DifferentiableOn ℂ h V :=
      equivFinOne.symm.differentiable.differentiableOn.comp hf_comp (mapsTo_univ _ _)
    have hinj_h : InjOn h V := fun x hx y hy hxy ↦
      equivFinOne.injective (hinj hx hy (equivFinOne.symm.injective hxy))
    have hw₀ : equivFinOne.symm z₀ ∈ V := by
      change equivFinOne (equivFinOne.symm z₀) ∈ U
      simpa using hz₀
    have hderiv_ne := deriv_ne_zero_of_differentiableOn_injOn hV hh hinj_h hw₀
    have hfderiv_1 : fderiv ℂ f z₀ (equivFinOne 1) ≠ 0 := by
      intro hzero
      apply hderiv_ne
      have hat1 : HasFDerivAt equivFinOne
          (equivFinOne : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 1)) (equivFinOne.symm z₀) :=
        equivFinOne.hasFDerivAt
      have hat2 : HasFDerivAt f (fderiv ℂ f z₀) (equivFinOne (equivFinOne.symm z₀)) := by
        have hz₀' : equivFinOne (equivFinOne.symm z₀) = z₀ := by simp
        rw [hz₀']
        exact (hf.differentiableAt (hU.mem_nhds hz₀)).hasFDerivAt
      have hat3 : HasFDerivAt equivFinOne.symm
          (equivFinOne.symm : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ)
          (f (equivFinOne (equivFinOne.symm z₀))) :=
        equivFinOne.symm.hasFDerivAt
      have hcomp :=
        (hat3.comp (equivFinOne.symm z₀) (hat2.comp (equivFinOne.symm z₀) hat1)).fderiv
      have hderiv_eq : deriv h (equivFinOne.symm z₀) = fderiv ℂ h (equivFinOne.symm z₀) 1 := by
        rw [← toSpanSingleton_deriv]
        simp
      rw [hderiv_eq, hcomp]
      simp [hzero]
    have hinj_df : Function.Injective (fderiv ℂ f z₀) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hv_eq : v = (v 0) • equivFinOne 1 := by
        ext i; fin_cases i
        change v.ofLp 0 = v.ofLp 0 * 1
        ring
      rw [hv_eq, map_smul, smul_eq_zero] at hv
      rcases hv with hv0 | h10
      · rw [hv_eq, hv0, zero_smul]
      · exact absurd h10 hfderiv_1
    exact ⟨hinj_df, LinearMap.injective_iff_surjective.mp hinj_df⟩
  | n + 2, U, hU, f, hf, hinj, z₀, hz₀ => by
    let E := EuclideanSpace ℂ (Fin (n + 2))
    -- Step 1: Any point `z ∈ U` where `fderiv ℂ f z ≠ 0` has bijective `fderiv ℂ f z`.
    have hnonzero_bij : ∀ z ∈ U, fderiv ℂ f z ≠ 0 → Function.Bijective (fderiv ℂ f z) := by
      intro z hz hne
      have hex_coord : ∃ (u₀ : E) (j₀ : Fin (n + 2)), (fderiv ℂ f z u₀) j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hne
        ext u j
        exact hall u j
      obtain ⟨u₀, j₀, hu₀⟩ := hex_coord
      let h_coord : E → ℂ := fun w ↦ f w j₀ - f z j₀
      have hh_diff : DifferentiableOn ℂ h_coord U :=
        ((EuclideanSpace.proj (𝕜 := ℂ) j₀).differentiable.differentiableOn.comp
          hf (mapsTo_univ _ _)).sub_const (f z j₀)
      have hderiv_coord : fderiv ℂ h_coord z =
          (EuclideanSpace.proj (𝕜 := ℂ) j₀).comp (fderiv ℂ f z) := by
        have h1 : HasFDerivAt h_coord
            ((EuclideanSpace.proj (𝕜 := ℂ) j₀).comp (fderiv ℂ f z)) z :=
          ((EuclideanSpace.proj (𝕜 := ℂ) j₀).hasFDerivAt.comp z
            (hf.differentiableAt (hU.mem_nhds hz)).hasFDerivAt).sub_const (f z j₀)
        exact h1.fderiv
      have hu₀' : fderiv ℂ h_coord z u₀ ≠ 0 := by
        rw [hderiv_coord]
        exact hu₀
      obtain ⟨δ, hδ_pos, ι, hι0, hι_maps, hι_diff, hι_inj, hι_zero, hι_ker, -⟩ :=
        exists_implicit_slice hU hh_diff hz (sub_self _) hu₀'
      let g : EuclideanSpace ℂ (Fin (n + 1)) → EuclideanSpace ℂ (Fin (n + 1)) :=
        dropCoord j₀ ∘ f ∘ ι
      have hg_diff : DifferentiableOn ℂ g (ball 0 δ) :=
        (dropCoord j₀).differentiable.differentiableOn.comp
          (hf.comp hι_diff hι_maps) (fun _ hy ↦ mem_image_of_mem f (hι_maps hy))
      have hg_inj : InjOn g (ball 0 δ) := by
        intro y₁ hy₁ y₂ hy₂ hgeq
        have hj₀_eq : f (ι y₁) j₀ = f (ι y₂) j₀ := by
          have h1 := hι_zero y₁ hy₁
          have h2 := hι_zero y₂ hy₂
          dsimp [h_coord] at h1 h2
          linear_combination h1 - h2
        have hf_eq : f (ι y₁) = f (ι y₂) :=
          eq_of_apply_eq_of_dropCoord_eq j₀ hj₀_eq hgeq
        exact hι_inj hy₁ hy₂ (hinj (hι_maps hy₁) (hι_maps hy₂) hf_eq)
      have hbij_g := bijective_fderiv_of_differentiableOn_injOn
        (n := n + 1) isOpen_ball hg_diff hg_inj (mem_ball_self hδ_pos)
      have hinj_df : Function.Injective (fderiv ℂ f z) := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        have hv_ker_h : v ∈ LinearMap.ker (fderiv ℂ h_coord z : E →ₗ[ℂ] ℂ) := by
          rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hderiv_coord]
          simp [hv]
        obtain ⟨y, hy_eq⟩ := hι_ker v hv_ker_h
        have hcomp_g : fderiv ℂ g 0 =
            (dropCoord j₀).comp ((fderiv ℂ f z).comp (fderiv ℂ ι 0)) := by
          have h1 : HasFDerivAt ι (fderiv ℂ ι 0) 0 :=
            (hι_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ_pos))).hasFDerivAt
          have h2 : HasFDerivAt f (fderiv ℂ f z) (ι 0) := by
            rw [hι0]
            exact (hf.differentiableAt (hU.mem_nhds hz)).hasFDerivAt
          have h3 : HasFDerivAt (dropCoord j₀) (dropCoord j₀) (f (ι 0)) :=
            (dropCoord j₀).hasFDerivAt
          exact (h3.comp 0 (h2.comp 0 h1)).fderiv
        have hgy0 : fderiv ℂ g 0 y = 0 := by
          rw [hcomp_g]
          simp [hy_eq, hv]
        have hy0 : y = 0 := hbij_g.1 (by simpa using hgy0)
        rw [← hy_eq, hy0, map_zero]
      exact ⟨hinj_df, LinearMap.injective_iff_surjective.mp hinj_df⟩
    -- Step 2: Prove `fderiv ℂ f z₀ ≠ 0` using the Jacobian determinant `J(z) = det (Df(z))`.
    by_cases hfz₀ : fderiv ℂ f z₀ = 0
    · exfalso
      let J : E → ℂ := fun z ↦ LinearMap.det (fderiv ℂ f z : E →ₗ[ℂ] E)
      have hJ_analytic : AnalyticOnNhd ℂ J U := by
        let b := (EuclideanSpace.basisFun (Fin (n + 2)) ℂ).toBasis
        have hJ_eq :
            J = fun z ↦ Matrix.det (LinearMap.toMatrix b b (fderiv ℂ f z : E →ₗ[ℂ] E)) := by
          ext z; exact (LinearMap.det_toMatrix b (fderiv ℂ f z : E →ₗ[ℂ] E)).symm
        rw [hJ_eq]
        have hf_an : AnalyticOnNhd ℂ f U := hf.analyticOnNhd_of_finiteDimensional hU
        have hdf_an : AnalyticOnNhd ℂ (fderiv ℂ f) U := hf_an.fderiv
        intro z hz
        have hentry : ∀ i j : Fin (n + 2),
            AnalyticAt ℂ (fun w ↦ LinearMap.toMatrix b b (fderiv ℂ f w : E →ₗ[ℂ] E) i j) z := by
          intro i j
          have heq_ij : (fun w ↦ LinearMap.toMatrix b b (fderiv ℂ f w : E →ₗ[ℂ] E) i j) =
              fun w ↦ b.repr (fderiv ℂ f w (b j)) i := by
            ext w; simp [LinearMap.toMatrix_apply]
          rw [heq_ij]
          have hproj : AnalyticAt ℂ (ContinuousLinearMap.apply ℂ E (b j))
              ((fun w ↦ fderiv ℂ f w) z) :=
            (ContinuousLinearMap.apply ℂ E (b j)).analyticAt (fderiv ℂ f z)
          have h1 : AnalyticAt ℂ (fun w ↦ fderiv ℂ f w (b j)) z := hproj.comp (hdf_an z hz)
          have hproj2 : AnalyticAt ℂ (EuclideanSpace.proj (𝕜 := ℂ) i) (fderiv ℂ f z (b j)) :=
            (EuclideanSpace.proj (𝕜 := ℂ) i).analyticAt (fderiv ℂ f z (b j))
          exact hproj2.comp_of_eq h1 rfl
        simp_rw [Matrix.det_apply']
        let term : Equiv.Perm (Fin (n + 2)) → E → ℂ := fun σ w ↦
          (Equiv.Perm.sign σ : ℂ) *
            ∏ i, LinearMap.toMatrix b b (fderiv ℂ f w : E →ₗ[ℂ] E) (σ i) i
        have hsum_eq :
            (fun w ↦ ∑ σ, (Equiv.Perm.sign σ : ℂ) *
              ∏ i, LinearMap.toMatrix b b (fderiv ℂ f w : E →ₗ[ℂ] E) (σ i) i) =
            ∑ σ, term σ := by
          ext w; simp [term, Finset.sum_apply]
        rw [hsum_eq]
        refine Finset.analyticAt_sum (𝕜 := ℂ) Finset.univ fun σ _ ↦ ?_
        let prodFn : E → ℂ :=
          ∏ i, fun w ↦ LinearMap.toMatrix b b (fderiv ℂ f w : E →ₗ[ℂ] E) (σ i) i
        have hterm_eq : term σ = fun w ↦ (Equiv.Perm.sign σ : ℂ) * prodFn w := by
          ext w; simp [term, prodFn, Finset.prod_apply]
        rw [hterm_eq]
        exact analyticAt_const.mul
          (Finset.analyticAt_prod (𝕜 := ℂ) Finset.univ fun i _ ↦ hentry (σ i) i)
      have hJ_diff : DifferentiableOn ℂ J U := hJ_analytic.differentiableOn
      have hJ_zero_iff : ∀ z ∈ U, J z = 0 ↔ fderiv ℂ f z = 0 := by
        intro z hz
        refine ⟨fun hJz ↦ ?_, fun h0 ↦ by simp [J, h0]⟩
        by_contra hne
        have hbij := hnonzero_bij z hz hne
        have hker : LinearMap.ker (fderiv ℂ f z : E →ₗ[ℂ] E) = ⊥ := LinearMap.ker_eq_bot.mpr hbij.1
        have hunit : IsUnit (fderiv ℂ f z : E →ₗ[ℂ] E) :=
          (LinearMap.isUnit_iff_ker_eq_bot _).mpr hker
        rcases hunit with ⟨u, hu⟩
        dsimp [J] at hJz
        rw [← hu] at hJz
        have hdet_mul : LinearMap.det ((u : E →ₗ[ℂ] E) * (↑u⁻¹ : E →ₗ[ℂ] E)) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
        rw [map_mul, hJz, zero_mul] at hdet_mul
        exact zero_ne_one hdet_mul
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
      have hJ_not_const_zero : ¬ ∀ z ∈ ball z₀ r, J z = 0 := by
        intro hall0
        have hdf0 : ∀ z ∈ ball z₀ r, fderiv ℂ f z = 0 := fun z hz ↦
          (hJ_zero_iff z (hr_sub hz)).mp (hall0 z hz)
        let w : E := z₀ + ((r / 2 : ℝ) : ℂ) • EuclideanSpace.single 0 1
        have hw_mem : w ∈ ball z₀ r := by
          rw [mem_ball, dist_eq_norm]
          simp only [w, add_sub_cancel_left]
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (half_pos hr_pos).le,
            PiLp.norm_single, norm_one, mul_one]
          linarith
        have hw_ne : w ≠ z₀ := by
          intro h0
          simp only [w] at h0
          have h1 : ((r / 2 : ℝ) : ℂ) • EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℂ) = 0 :=
            add_left_cancel (h0.trans (add_zero z₀).symm)
          have h2 := congrArg norm h1
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (half_pos hr_pos).le,
            PiLp.norm_single, norm_one, mul_one, norm_zero] at h2
          linarith
        have hconst := isOpen_ball.is_const_of_fderiv_eq_zero
          (convex_ball z₀ r).isPreconnected (hf.mono hr_sub) hdf0 hw_mem (mem_ball_self hr_pos)
        exact hw_ne (hinj (hr_sub hw_mem) hz₀ hconst)
      -- Existence of a finite positive directional vanishing order `m ≥ 1` in `ball z₀ r`.
      have hex_m : ∃ m : ℕ, 1 ≤ m ∧ ∃ z ∈ ball z₀ r, ∃ u : E,
          J z = 0 ∧ iteratedFDeriv ℂ m J z (fun _ ↦ u) ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hJ_not_const_zero
        intro w hw
        rcases eq_or_ne w z₀ with rfl | hwz₀
        · exact (hJ_zero_iff w hz₀).mpr hfz₀
        · let u : E := w - z₀
          have hu_pos : 0 < ‖u‖ := norm_sub_pos_iff.mpr hwz₀
          have hu_lt_r : ‖u‖ < r := by simpa [u, mem_ball, dist_eq_norm] using hw
          let ρ_w : ℝ := (r + ‖u‖) / (2 * ‖u‖)
          have hρw_gt1 : 1 < ρ_w := by
            dsimp [ρ_w]
            rw [one_lt_div (by positivity)]
            linarith
          have hρw_pos : 0 < ρ_w := zero_lt_one.trans hρw_gt1
          have hline_maps : MapsTo (fun ζ : ℂ ↦ z₀ + ζ • u) (ball (0 : ℂ) ρ_w) U := by
            intro ζ hζ
            apply hr_sub
            rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
            rw [mem_ball_zero_iff] at hζ
            have h1 : ‖ζ‖ * ‖u‖ < ρ_w * ‖u‖ := mul_lt_mul_of_pos_right hζ hu_pos
            have h2 : ρ_w * ‖u‖ = (r + ‖u‖) / 2 := by
              dsimp [ρ_w]
              field_simp [hu_pos.ne']
            linarith
          let φ : ℂ → ℂ := fun ζ ↦ J (z₀ + ζ • u)
          have hφ_an_on : AnalyticOnNhd ℂ φ (ball (0 : ℂ) ρ_w) := by
            intro ζ hζ
            have hJ_pt : AnalyticAt ℂ J (z₀ + ζ • u) := hJ_analytic _ (hline_maps hζ)
            have h1 : AnalyticAt ℂ (fun w' : ℂ ↦ z₀ + w' • u) ζ :=
              analyticAt_const.add (analyticAt_id.smul analyticAt_const)
            exact hJ_pt.comp_of_eq h1 rfl
          have hφ_an : AnalyticAt ℂ φ 0 := hφ_an_on 0 (mem_ball_self hρw_pos)
          have hiter_zero : ∀ k : ℕ, iteratedDeriv k φ 0 = 0 := by
            intro k
            rw [iteratedDeriv_line_eq_iteratedFDeriv hU hJ_analytic hline_maps k 0
              (mem_ball_self hρw_pos)]
            simp only [zero_smul, add_zero]
            rcases eq_or_ne k 0 with rfl | hk0
            · simp [(hJ_zero_iff z₀ hz₀).mpr hfz₀]
            · exact hall k (Nat.one_le_iff_ne_zero.mpr hk0) z₀ (mem_ball_self hr_pos) u
                ((hJ_zero_iff z₀ hz₀).mpr hfz₀)
          have hev : φ =ᶠ[𝓝 (0 : ℂ)] fun _ : ℂ ↦ (0 : ℂ) := by
            have hp := hφ_an.hasFPowerSeriesAt
            have hcoeff : ∀ k : ℕ,
                (FormalMultilinearSeries.ofScalars ℂ
                  (fun n ↦ iteratedDeriv n φ 0 / (n.factorial : ℂ))).coeff k = 0 := fun k ↦ by
              simp [hiter_zero k]
            filter_upwards [hasFPowerSeriesAt_iff'.mp hp] with ζ hsum
            have h0 : HasSum (fun k : ℕ ↦ (ζ - 0) ^ k •
                (FormalMultilinearSeries.ofScalars ℂ
                  (fun n ↦ iteratedDeriv n φ 0 / (n.factorial : ℂ))).coeff k) 0 := by
              simp [hcoeff]
            exact hsum.unique h0
          have hball0' : EqOn φ (fun _ : ℂ ↦ (0 : ℂ)) (ball (0 : ℂ) ρ_w) :=
            hφ_an_on.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
              (convex_ball (0 : ℂ) ρ_w).isPreconnected (mem_ball_self hρw_pos) hev
          have hone_mem : (1 : ℂ) ∈ ball (0 : ℂ) ρ_w := by
            rw [mem_ball_zero_iff, norm_one]
            exact hρw_gt1
          have hval := hball0' hone_mem
          simpa [φ, u] using hval
      classical
      let m_min : ℕ := Nat.find hex_m
      obtain ⟨hm_pos, z_star, hz_star_ball, u₀, hJz_star, hu₀_diag⟩ := Nat.find_spec hex_m
      have hm_minimal : ∀ k < m_min, ∀ z ∈ ball z₀ r, ∀ u : E,
          J z = 0 → iteratedFDeriv ℂ k J z (fun _ ↦ u) = 0 := by
        intro k hk z hz u hJz
        rcases eq_or_ne k 0 with rfl | hk0
        · simp [hJz]
        · by_contra hne_k
          exact Nat.find_min hex_m hk ⟨Nat.one_le_iff_ne_zero.mpr hk0, z, hz, u, hJz, hne_k⟩
      let v_tuple : Fin (m_min - 1) → E := fun _ ↦ u₀
      let g_ord : E → ℂ := fun z ↦ iteratedFDeriv ℂ (m_min - 1) J z v_tuple
      have hg_ord_an : AnalyticOnNhd ℂ g_ord (ball z₀ r) := by
        intro z hz
        have happ : AnalyticAt ℂ
            (ContinuousMultilinearMap.apply ℂ (fun _ : Fin (m_min - 1) ↦ E) ℂ v_tuple)
            (iteratedFDeriv ℂ (m_min - 1) J z) :=
          (ContinuousMultilinearMap.apply ℂ (fun _ : Fin (m_min - 1) ↦ E) ℂ v_tuple).analyticAt _
        exact happ.comp_of_eq ((hJ_analytic.mono hr_sub).iteratedFDeriv (m_min - 1) z hz) rfl
      have hg_ord_zstar : g_ord z_star = 0 :=
        hm_minimal (m_min - 1) (by omega) z_star hz_star_ball u₀ hJz_star
      have hg_ord_deriv : fderiv ℂ g_ord z_star u₀ ≠ 0 := by
        have hiter_diff : DifferentiableAt ℂ (iteratedFDeriv ℂ (m_min - 1) J) z_star :=
          ((hJ_analytic.mono hr_sub).iteratedFDeriv (m_min - 1) z_star
            hz_star_ball).differentiableAt
        have h1 := ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin (m_min - 1) ↦ E) ℂ
          v_tuple).hasFDerivAt.comp z_star hiter_diff.hasFDerivAt).fderiv
        have h2 : fderiv ℂ g_ord z_star u₀ =
            iteratedFDeriv ℂ ((m_min - 1) + 1) J z_star (Fin.cons u₀ v_tuple) := by
          change fderiv ℂ ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin (m_min - 1) ↦ E) ℂ
            v_tuple) ∘ iteratedFDeriv ℂ (m_min - 1) J) z_star u₀ = _
          rw [h1, fderiv_iteratedFDeriv]
          simp [continuousMultilinearCurryLeftEquiv_apply]
        have hm_eq : (m_min - 1) + 1 = m_min := Nat.sub_add_cancel hm_pos
        have hcons : (Fin.cons u₀ v_tuple : Fin ((m_min - 1) + 1) → E) = fun _ ↦ u₀ := by
          funext i
          cases i using Fin.cases <;> rfl
        rw [h2, hcons]
        clear h2 hcons
        revert hm_eq
        generalize (m_min - 1) + 1 = m'
        rintro rfl
        exact hu₀_diag
      obtain ⟨δ, hδ_pos, ι, hι0, hι_maps, hι_diff, hι_inj, hι_zero, _, hι_unique⟩ :=
        exists_implicit_slice isOpen_ball hg_ord_an.differentiableOn hz_star_ball hg_ord_zstar
          hg_ord_deriv
      have hJ_not_zero_slice :
          ¬ ∀ y ∈ ball (0 : EuclideanSpace ℂ (Fin (n + 1))) δ, J (ι y) = 0 := by
        intro hall0
        have hdf_slice : ∀ y ∈ ball (0 : EuclideanSpace ℂ (Fin (n + 1))) δ,
            fderiv ℂ (f ∘ ι) y = 0 := by
          intro y hy
          have hJ0 : J (ι y) = 0 := hall0 y hy
          have hdf0 : fderiv ℂ f (ι y) = 0 :=
            (hJ_zero_iff (ι y) (hr_sub (hι_maps hy))).mp hJ0
          have h1 := ((hf.differentiableAt (hU.mem_nhds (hr_sub (hι_maps hy)))).hasFDerivAt.comp y
            (hι_diff.differentiableAt (isOpen_ball.mem_nhds hy)).hasFDerivAt).fderiv
          rw [h1, hdf0, ContinuousLinearMap.zero_comp]
        let y₁ : EuclideanSpace ℂ (Fin (n + 1)) :=
          ((δ / 2 : ℝ) : ℂ) • EuclideanSpace.single 0 1
        have hy₁_mem : y₁ ∈ ball (0 : EuclideanSpace ℂ (Fin (n + 1))) δ := by
          rw [mem_ball_zero_iff]
          dsimp [y₁]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos),
            PiLp.norm_single, norm_one, mul_one]
          linarith
        have hy₁_ne : y₁ ≠ 0 := by
          intro h0
          have h1 := congrArg norm h0
          dsimp [y₁] at h1
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos),
            PiLp.norm_single, norm_one, mul_one, norm_zero] at h1
          linarith
        have hconst := isOpen_ball.is_const_of_fderiv_eq_zero
          (convex_ball (0 : EuclideanSpace ℂ (Fin (n + 1))) δ).isPreconnected
          ((hf.mono hr_sub).comp hι_diff hι_maps) hdf_slice hy₁_mem (mem_ball_self hδ_pos)
        exact hy₁_ne (hι_inj hy₁_mem (mem_ball_self hδ_pos)
          (hinj (hr_sub (hι_maps hy₁_mem)) (hr_sub (hι_maps (mem_ball_self hδ_pos))) hconst))
      by_cases hm1 : m_min = 1
      · apply hJ_not_zero_slice
        intro y hy
        have h1 := hι_zero y hy
        dsimp [g_ord, v_tuple] at h1
        have hm0 : m_min - 1 = 0 := by omega
        have h0_eq : iteratedFDeriv ℂ (m_min - 1) J (ι y) (fun _ ↦ u₀) =
            iteratedFDeriv ℂ 0 J (ι y) (fun _ ↦ u₀) := by
          rw [hm0]
        rw [h0_eq, iteratedFDeriv_zero_apply] at h1
        exact h1
      · have hm_ge2 : 2 ≤ m_min := by omega
        obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.isOpen_iff.mp isOpen_ball z_star hz_star_ball
        have hu₀_pos : 0 < ‖u₀‖ := by
          have : Nonempty (Fin m_min) := Fin.pos_iff_nonempty.mp hm_pos
          refine norm_pos_iff.mpr fun h0 ↦ ?_
          apply hu₀_diag
          have hfun : (fun _ : Fin m_min ↦ u₀) = 0 := funext fun _ ↦ h0
          rw [hfun, ContinuousMultilinearMap.map_zero]
        let ρ : ℝ := min (δ / 2) (ρ₀ / (2 * ‖u₀‖))
        have hρ_pos : 0 < ρ := lt_min (half_pos hδ_pos) (by positivity)
        have hline_maps : ∀ w ∈ ball z_star (ρ₀ / 2),
            MapsTo (fun ζ : ℂ ↦ w + ζ • u₀) (ball (0 : ℂ) ρ) (ball z_star ρ₀) := by
          intro w hw ζ hζ
          rw [mem_ball, dist_eq_norm] at hw ⊢
          rw [mem_ball_zero_iff] at hζ
          have h1 : ‖w + ζ • u₀ - z_star‖ ≤ ‖w - z_star‖ + ‖ζ‖ * ‖u₀‖ := by
            calc ‖w + ζ • u₀ - z_star‖ = ‖(w - z_star) + ζ • u₀‖ := by congr 1; abel
              _ ≤ ‖w - z_star‖ + ‖ζ • u₀‖ := norm_add_le _ _
              _ = ‖w - z_star‖ + ‖ζ‖ * ‖u₀‖ := by rw [norm_smul]
          have h2 : ‖ζ‖ * ‖u₀‖ ≤ ρ₀ / 2 := by
            have hρ_le : ρ ≤ ρ₀ / (2 * ‖u₀‖) := min_le_right _ _
            have h3 : ‖ζ‖ * ‖u₀‖ ≤ (ρ₀ / (2 * ‖u₀‖)) * ‖u₀‖ :=
              mul_le_mul_of_nonneg_right (hζ.le.trans hρ_le) hu₀_pos.le
            have h4 : (ρ₀ / (2 * ‖u₀‖)) * ‖u₀‖ = ρ₀ / 2 := by field_simp [hu₀_pos.ne']
            linarith
          linarith
        let F : EuclideanSpace ℂ (Fin (n + 1)) → ℂ → ℂ := fun y ζ ↦ J (ι y + ζ • u₀)
        let F₀ : ℂ → ℂ := fun ζ ↦ J (z_star + ζ • u₀)
        have hF₀_not_zero : ¬ ∀ ζ ∈ ball (0 : ℂ) ρ, F₀ ζ = 0 := by
          intro hall0
          have hF₀_an : AnalyticAt ℂ F₀ 0 := by
            have hJ_pt : AnalyticAt ℂ J (z_star + (0 : ℂ) • u₀) := by
              simpa using hJ_analytic z_star (hr_sub hz_star_ball)
            have h1 : AnalyticAt ℂ (fun ζ : ℂ ↦ z_star + ζ • u₀) 0 :=
              analyticAt_const.add (analyticAt_id.smul analyticAt_const)
            exact hJ_pt.comp_of_eq h1 rfl
          have hiter_zero : iteratedDeriv m_min F₀ 0 = 0 := by
            have hev : F₀ =ᶠ[𝓝 (0 : ℂ)] 0 :=
              eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ_pos)) hall0
            rw [hev.iteratedDeriv_eq]
            simp
          have hiter_eq : iteratedDeriv m_min F₀ 0 =
              iteratedFDeriv ℂ m_min J z_star (fun _ ↦ u₀) := by
            have hline_U : MapsTo (fun ζ : ℂ ↦ z_star + ζ • u₀) (ball (0 : ℂ) ρ) U :=
              fun ζ hζ ↦ hr_sub (hρ₀_sub (hline_maps z_star (mem_ball_self (half_pos hρ₀_pos)) hζ))
            simpa using iteratedDeriv_line_eq_iteratedFDeriv hU hJ_analytic hline_U
              m_min 0 (mem_ball_self hρ_pos)
          exact hu₀_diag (hiter_eq.symm.trans hiter_zero)
        have hι_an : AnalyticOnNhd ℂ ι (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) δ) :=
          hι_diff.analyticOnNhd_of_finiteDimensional isOpen_ball
        have hι_cont : ContinuousAt ι 0 :=
          (hι_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ_pos)))
        have hev_ι_ball : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℂ (Fin (n + 1))),
            ι y ∈ ball z_star (ρ₀ / 2) := by
          have h0 : ι 0 ∈ ball z_star (ρ₀ / 2) := by
            rw [hι0]; exact mem_ball_self (half_pos hρ₀_pos)
          exact hι_cont.preimage_mem_nhds (isOpen_ball.mem_nhds h0)
        have hF_diff : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℂ (Fin (n + 1))),
            DifferentiableOn ℂ (F y) (ball (0 : ℂ) ρ) := by
          refine hev_ι_ball.mono fun y hy ↦ ?_
          have hline_diff : DifferentiableOn ℂ (fun ζ : ℂ ↦ ι y + ζ • u₀) (ball (0 : ℂ) ρ) :=
            (differentiable_const (ι y)).differentiableOn.add
              (differentiable_id.smul_const u₀).differentiableOn
          exact (hJ_diff.mono (hr_sub.trans' hρ₀_sub)).comp hline_diff (hline_maps (ι y) hy)
        have hF_conv : TendstoLocallyUniformlyOn F F₀
            (𝓝 (0 : EuclideanSpace ℂ (Fin (n + 1)))) (ball (0 : ℂ) ρ) := by
          rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
          intro K hK_sub hK_comp
          obtain ⟨η₀, hη₀_pos, hη₀_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
            (hev_ι_ball.and (isOpen_ball.mem_nhds (mem_ball_self hδ_pos)))
          let η : ℝ := η₀ / 2
          have hη_pos : 0 < η := half_pos hη₀_pos
          have hη_closed_sub : closedBall (0 : EuclideanSpace ℂ (Fin (n + 1))) η ⊆ ball 0 η₀ :=
            closedBall_subset_ball (half_lt_self hη₀_pos)
          let C : Set (EuclideanSpace ℂ (Fin (n + 1)) × ℂ) :=
            closedBall (0 : EuclideanSpace ℂ (Fin (n + 1))) η ×ˢ K
          have hC_comp : IsCompact C :=
            (isCompact_closedBall (x := (0 : EuclideanSpace ℂ (Fin (n + 1)))) (r := η)).prod hK_comp
          let Φ : EuclideanSpace ℂ (Fin (n + 1)) × ℂ → ℂ := fun p ↦ J (ι p.1 + p.2 • u₀)
          have hΦ_cont : ContinuousOn Φ C := by
            intro p hp
            have hp1_ball : p.1 ∈ ball 0 η₀ := hη_closed_sub hp.1
            have hp1_δ : p.1 ∈ ball 0 δ := (hη₀_sub hp1_ball).2
            have hp1_ι : ι p.1 ∈ ball z_star (ρ₀ / 2) := (hη₀_sub hp1_ball).1
            have hp_line_mem : ι p.1 + p.2 • u₀ ∈ U :=
              hr_sub (hρ₀_sub (hline_maps (ι p.1) hp1_ι (hK_sub hp.2)))
            have hline_cont : ContinuousAt (fun q : EuclideanSpace ℂ (Fin (n + 1)) × ℂ ↦
                ι q.1 + q.2 • u₀) p :=
              ((hι_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hp1_δ)).comp
                continuousAt_fst).add (continuousAt_snd.smul continuousAt_const)
            have hJ_cont : ContinuousAt J (ι p.1 + p.2 • u₀) :=
              (hJ_diff.differentiableAt (hU.mem_nhds hp_line_mem)).continuousAt
            exact (hJ_cont.comp_of_eq hline_cont rfl).continuousWithinAt
          have hΦ_ucont : UniformContinuousOn Φ C :=
            hC_comp.uniformContinuousOn_of_continuous hΦ_cont
          rw [Metric.tendstoUniformlyOn_iff]
          intro ε hε
          obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hΦ_ucont ε hε
          filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℂ (Fin (n + 1)))
            (lt_min hη_pos hδ₁_pos)] with y hy ζ hζ
          have hy_lt_η : ‖y‖ < η :=
            lt_of_lt_of_le (mem_ball_zero_iff.mp hy) (min_le_left _ _)
          have hy_lt_δ₁ : dist y 0 < δ₁ :=
            lt_of_lt_of_le (mem_ball.mp hy) (min_le_right _ _)
          have hmem_y : (y, ζ) ∈ C :=
            ⟨mem_closedBall_zero_iff.mpr hy_lt_η.le, hζ⟩
          have hmem_0 : ((0 : EuclideanSpace ℂ (Fin (n + 1))), ζ) ∈ C :=
            ⟨mem_closedBall_self hη_pos.le, hζ⟩
          have hdist_prod : dist ((0 : EuclideanSpace ℂ (Fin (n + 1))), ζ) (y, ζ) < δ₁ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
            exact hy_lt_δ₁
          simpa [Φ, F, F₀, hι0] using hδ₁ ((0 : EuclideanSpace ℂ (Fin (n + 1))), ζ) hmem_0
            (y, ζ) hmem_y hdist_prod
        have hev_zero := Complex.hurwitz_eventually_exists_eq_zero
          isOpen_ball (convex_ball (0 : ℂ) ρ).isPreconnected
          hF_diff hF_conv (mem_ball_self hρ_pos) (by simp [F₀, hJz_star]) hF₀_not_zero hρ_pos
        have hJι_ev : (J ∘ ι) =ᶠ[𝓝 (0 : EuclideanSpace ℂ (Fin (n + 1)))] 0 := by
          filter_upwards [hev_zero, hev_ι_ball,
            isOpen_ball.mem_nhds (mem_ball_self hδ_pos)] with y ⟨ζ, ⟨hζ, _⟩, hFyζ⟩ hy_ι hy_δ
          change J (ι y) = 0
          rcases eq_or_ne ζ 0 with rfl | hζ_ne
          · simpa [F] using hFyζ
          · exfalso
            have hw_ball : ι y + ζ • u₀ ∈ ball z₀ r :=
              hρ₀_sub (hline_maps (ι y) hy_ι hζ)
            have hm1_zero : iteratedFDeriv ℂ (m_min - 1) J (ι y + ζ • u₀) (fun _ ↦ u₀) = 0 :=
              hm_minimal (m_min - 1) (by omega) _ hw_ball u₀ hFyζ
            have hg_zero : g_ord (ι y + ζ • u₀) = 0 := hm1_zero
            have hζ_lt_δ : ζ ∈ ball (0 : ℂ) δ :=
              ball_subset_ball ((min_le_left _ _).trans (half_le_self hδ_pos.le)) hζ
            exact hζ_ne (hι_unique y hy_δ ζ hζ_lt_δ hg_zero)
        have hJι_an : AnalyticOnNhd ℂ (J ∘ ι)
            (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) δ) :=
          (hJ_analytic.mono hr_sub).comp hι_an hι_maps
        have hJι_all := hJι_an.eqOn_of_preconnected_of_eventuallyEq
          analyticOnNhd_const (convex_ball (0 : EuclideanSpace ℂ (Fin (n + 1))) δ).isPreconnected
          (mem_ball_self hδ_pos) hJι_ev
        exact hJ_not_zero_slice fun y hy ↦ hJι_all hy
    · exact hnonzero_bij z₀ hz₀ hfz₀

/-- Every injective complex-differentiable map $f : U \to \mathbb{C}^n$ on an open set
$U \subseteq \mathbb{C}^n$ has open image $f(U)$ and is biholomorphic from $U$ onto $f(U)$. -/
theorem isBiholomorphicOn_image_of_differentiableOn_injOn {n : ℕ}
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) :
    IsOpen (f '' U) ∧ Complex.IsBiholomorphicOn f U (f '' U) :=
  isOpen_image_and_isBiholomorphicOn_of_bijective_fderiv hU hf hinj
    (fun _ hz ↦ bijective_fderiv_of_differentiableOn_injOn hU hf hinj hz)

end OsgoodTheorem

end Papers.arxiv_2211_14971

