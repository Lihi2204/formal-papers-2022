module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Limei Dai, Jiguang Bao, Bo Wang, "Necessary
   and sufficient conditions on existence of radial solutions for exterior Dirichlet problem of
   fully nonlinear elliptic equations", arXiv:2206.09095, https://arxiv.org/abs/2206.09095.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09095.RadialOde
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Uniqueness, Monotonicity, and Decay Bounds for Radial ODE Profiles

Establishes uniqueness of radial ODE solutions on `[1, ∞)` (Lemma 2.3), asymptotic convergence
`lim_{r → ∞} W(r, α) = c_*` (`\eqref{Wlimit}`), strict monotonicity in `α` (Lemma 2.4),
coercivity `lim_{α → +∞} W(r, α) = +∞` (`\eqref{Walpha}`), and the uniform `O(r^{-n})` decay
rate `|W(r, α) - c_*| ≤ C r^{-n}` for `arXiv:2206.09095`.

## Main declarations

- `Papers.arxiv_2206_09095.isRadialOdeSol_unique`: uniqueness of radial ODE solutions
  (Lemma 2.3).
- `Papers.arxiv_2206_09095.tendsto_radialOdeProfile_atTop`: asymptotic convergence
  `lim_{r → ∞} W(r, α) = c_*` (`\eqref{Wlimit}`).
- `Papers.arxiv_2206_09095.radialOdeProfile_strictMonoOn`: strict monotonicity of `α ↦ W(r, α)`
  for `r ≥ 1` (Lemma 2.4).
- `Papers.arxiv_2206_09095.radialOdeProfile_ge_of_ge_cStar`: lower bound
  `c_* + (α - c_*) r^{-n} ≤ W(r, α)` for `α ≥ c_*`.
- `Papers.arxiv_2206_09095.tendsto_radialOdeProfile_atTop_alpha`: blow-up
  `lim_{α → ∞} W(r, α) = +∞` (`\eqref{Walpha}`).
- `Papers.arxiv_2206_09095.exists_radialOdeProfile_sub_cStar_le`: uniform decay bound
  `|W(s, α) - c_*| ≤ C s^{-n}` on `[1, ∞)`.

## Source correspondence

- `main.tex`: Lemma 2.3 (`\label{lemW}`, lines 198–216),
  Lemma 2.4 (`\label{lemma2}`, lines 221–261), and equations `\eqref{Wlimit}`, `\eqref{Walpha}`,
  `\eqref{asymp}`.
-/

public section

namespace Papers.arxiv_2206_09095

open Filter
open scoped Topology

section Helpers

private lemma two_le_of_generator' {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) : 2 ≤ n := by
  rcases hg with ⟨_, hγc, _, _, hderiv_neg, hderiv_c, _, _, _⟩
  have h1 : deriv g cStar < 0 := hderiv_neg cStar hγc
  rw [hderiv_c] at h1
  have hn1 : (1 : ℝ) < (n : ℝ) := by linarith
  exact_mod_cast hn1

private lemma continuousOn_g' {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) : ContinuousOn g (Set.Ioi γ₀) :=
  hg.2.2.1.continuousOn

private lemma differentiableOn_g' {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) : DifferentiableOn ℝ g (Set.Ioi γ₀) :=
  hg.2.2.1.differentiableOn (by norm_num)

private lemma strictAntiOn_g' {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) : StrictAntiOn g (Set.Ioi γ₀) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi γ₀) (continuousOn_g' hg) ?_
  rw [interior_Ioi]
  exact hg.2.2.2.2.1

private lemma g_sub_id_pos' {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) {w : ℝ} (hw : w ∈ Set.Ioo γ₀ cStar) :
    0 < g w - w := by
  have hgt : g cStar < g w := strictAntiOn_g' hg hw.1 hg.2.1 hw.2
  rw [hg.2.2.2.1] at hgt
  linarith [hw.2]

private lemma id_sub_g_pos' {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) {w : ℝ} (hw : w ∈ Set.Ioi cStar) :
    0 < w - g w := by
  have hlt : g w < g cStar := strictAntiOn_g' hg hg.2.1 (lt_trans hg.2.1 hw) hw
  rw [hg.2.2.2.1] at hlt
  linarith [show cStar < w from hw]

private lemma monotoneOn_deriv_g' {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) : MonotoneOn (deriv g) (Set.Ioi γ₀) :=
  hg.2.2.2.2.2.2.1.monotoneOn_deriv fun _ hx ↦
    (differentiableOn_g' hg).differentiableAt (Ioi_mem_nhds hx)

private lemma g_sub_id_ge_n_mul {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) {w : ℝ} (hw : w ∈ Set.Ioo γ₀ cStar) :
    (n : ℝ) * (cStar - w) ≤ g w - w := by
  have hdiff : ∀ x ∈ Set.Icc w cStar, HasDerivAt g (deriv g x) x := fun x hx ↦
    ((differentiableOn_g' hg).differentiableAt
      (Ioi_mem_nhds (lt_of_lt_of_le hw.1 hx.1))).hasDerivAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hw.2
    (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hdiff x (Set.Ioo_subset_Icc_self hx))
  have hξ_mem : ξ ∈ Set.Ioi γ₀ := lt_trans hw.1 hξ.1
  have hmono : deriv g ξ ≤ deriv g cStar := monotoneOn_deriv_g' hg hξ_mem hg.2.1 hξ.2.le
  rw [hg.2.2.2.2.2.1] at hmono
  have hcw : 0 < cStar - w := sub_pos.mpr hw.2
  have h1 : g cStar - g w = deriv g ξ * (cStar - w) := (div_eq_iff hcw.ne').mp hslope.symm
  rw [hg.2.2.2.1] at h1
  have h2 : deriv g ξ * (cStar - w) ≤ (1 - (n : ℝ)) * (cStar - w) :=
    mul_le_mul_of_nonneg_right hmono hcw.le
  linarith [hw.2]

private lemma id_sub_g_le_n_mul {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) {w : ℝ} (hw : w ∈ Set.Ioi cStar) :
    w - g w ≤ (n : ℝ) * (w - cStar) := by
  have hdiff : ∀ x ∈ Set.Icc cStar w, HasDerivAt g (deriv g x) x := fun x hx ↦
    ((differentiableOn_g' hg).differentiableAt
      (Ioi_mem_nhds (lt_of_lt_of_le hg.2.1 hx.1))).hasDerivAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hw
    (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hdiff x (Set.Ioo_subset_Icc_self hx))
  have hξ_mem : ξ ∈ Set.Ioi γ₀ := lt_trans hg.2.1 hξ.1
  have hmono : deriv g cStar ≤ deriv g ξ := monotoneOn_deriv_g' hg hg.2.1 hξ_mem hξ.1.le
  rw [hg.2.2.2.2.2.1] at hmono
  have hwc : 0 < w - cStar := sub_pos.mpr hw
  have h1 : g w - g cStar = deriv g ξ * (w - cStar) := (div_eq_iff hwc.ne').mp hslope.symm
  rw [hg.2.2.2.1] at h1
  have h2 : (1 - (n : ℝ)) * (w - cStar) ≤ deriv g ξ * (w - cStar) :=
    mul_le_mul_of_nonneg_right hmono hwc.le
  linarith [show cStar < w from hw]

private lemma exists_quadratic_upper_g_right {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) :
    ∃ M > 0, ∃ δ > 0, ∀ w ∈ Set.Icc cStar (cStar + δ),
      g w - w ≤ -(n : ℝ) * (w - cStar) + (M / 2) * (w - cStar) ^ 2 := by
  have h1 : ContDiffOn ℝ 1 (deriv g) (Set.Ioi γ₀) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp hg.2.2.1).2.2
  have hdiff : DifferentiableAt ℝ (deriv g) cStar :=
    (h1.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hg.2.1)
  have hhas : HasDerivAt (deriv g) (deriv (deriv g) cStar) cStar := hdiff.hasDerivAt
  have hev : ∀ᶠ w in nhds cStar,
      ‖deriv g w - deriv g cStar - (w - cStar) • deriv (deriv g) cStar‖ ≤ 1 * ‖w - cStar‖ :=
    hhas.isLittleO.bound zero_lt_one
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₀, hδ₀, hball⟩ := hev
  set M : ℝ := |deriv (deriv g) cStar| + 1
  set δ : ℝ := δ₀ / 2
  refine ⟨M, by positivity, δ, by positivity, fun w hw ↦ ?_⟩
  rcases eq_or_lt_of_le hw.1 with rfl | hw_gt
  · simp [hg.2.2.2.1]
  · have hdg_bound : ∀ t ∈ Set.Icc cStar w, deriv g t ≤ (1 - (n : ℝ)) + M * (t - cStar) := by
      intro t ht
      have hdist : dist t cStar < δ₀ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        have hδ_eq : δ = δ₀ / 2 := rfl
        linarith [ht.2, hw.2, hδ_eq]
      have hb := hball hdist
      rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_nonneg (sub_nonneg.mpr ht.1),
        abs_le, hg.2.2.2.2.2.1] at hb
      have hM : (t - cStar) * deriv (deriv g) cStar ≤ |deriv (deriv g) cStar| * (t - cStar) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (sub_nonneg.mpr ht.1)
      linarith [hb.2, ht.1]
    have hftc_g : ∫ t in cStar..w, deriv g t = g w - cStar := by
      have hd : ∀ t ∈ Set.uIcc cStar w, HasDerivAt g (deriv g t) t := by
        intro t ht
        rw [Set.uIcc_of_le hw.1] at ht
        exact ((differentiableOn_g' hg).differentiableAt
          (Ioi_mem_nhds (lt_of_lt_of_le hg.2.1 ht.1))).hasDerivAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd, hg.2.2.2.1]
      exact (h1.continuousOn.mono (by
        rw [Set.uIcc_of_le hw.1]
        exact fun t ht ↦ lt_of_lt_of_le hg.2.1 ht.1)).intervalIntegrable
    have hftc_rhs : ∫ t in cStar..w, ((1 - (n : ℝ)) + M * (t - cStar)) =
        (1 - (n : ℝ)) * (w - cStar) + (M / 2) * (w - cStar) ^ 2 := by
      have hd : ∀ t ∈ Set.uIcc cStar w,
          HasDerivAt (fun x : ℝ ↦ (1 - (n : ℝ)) * (x - cStar) + (M / 2) * (x - cStar) ^ 2)
            ((1 - (n : ℝ)) + M * (t - cStar)) t := by
        intro t _
        have hx : HasDerivAt (fun x : ℝ ↦ x - cStar) 1 t := by
          simpa using (hasDerivAt_id t).sub_const cStar
        convert (hx.const_mul (1 - (n : ℝ))).add ((hx.pow 2).const_mul (M / 2)) using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
      · simp
      · exact ContinuousOn.intervalIntegrable (by fun_prop)
    have hint_le : ∫ t in cStar..w, deriv g t ≤
        ∫ t in cStar..w, ((1 - (n : ℝ)) + M * (t - cStar)) := by
      refine intervalIntegral.integral_mono_on hw.1 ?_ ?_ hdg_bound
      · exact (h1.continuousOn.mono (by
          rw [Set.uIcc_of_le hw.1]
          exact fun t ht ↦ lt_of_lt_of_le hg.2.1 ht.1)).intervalIntegrable
      · exact ContinuousOn.intervalIntegrable (by fun_prop)
    rw [hftc_g, hftc_rhs] at hint_le
    linarith

private lemma radialOdeSol_eq_on_Icc_of_pos_mem {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar a b : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) (hab : a ≤ b) (ha : 1 ≤ a)
    {W₁ W₂ : ℝ → ℝ}
    (hW₁_cont : ContinuousOn W₁ (Set.Icc a b))
    (hW₂_cont : ContinuousOn W₂ (Set.Icc a b))
    (hW₁_mem : ∀ r ∈ Set.Icc a b, γ₀ < W₁ r)
    (hW₂_mem : ∀ r ∈ Set.Icc a b, γ₀ < W₂ r)
    (hW₁_ode : ∀ r ∈ Set.Ioo a b, DifferentiableAt ℝ W₁ r ∧ deriv W₁ r = (g (W₁ r) - W₁ r) / r)
    (hW₂_ode : ∀ r ∈ Set.Ioo a b, DifferentiableAt ℝ W₂ r ∧ deriv W₂ r = (g (W₂ r) - W₂ r) / r)
    (heq_a : W₁ a = W₂ a) :
    ∀ r ∈ Set.Icc a b, W₁ r = W₂ r := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · intro r hr
    have : r = a := le_antisymm hr.2 hr.1
    subst this; exact heq_a
  have hcomp1 : IsCompact (W₁ '' Set.Icc a b) := isCompact_Icc.image_of_continuousOn hW₁_cont
  have hcomp2 : IsCompact (W₂ '' Set.Icc a b) := isCompact_Icc.image_of_continuousOn hW₂_cont
  have hcomp : IsCompact (W₁ '' Set.Icc a b ∪ W₂ '' Set.Icc a b) := hcomp1.union hcomp2
  have hsub : W₁ '' Set.Icc a b ∪ W₂ '' Set.Icc a b ⊆ Set.Ioi γ₀ := by
    rintro w (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact hW₁_mem r hr
    · exact hW₂_mem r hr
  have h1 : ContDiffOn ℝ 1 (deriv g) (Set.Ioi γ₀) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp hg.2.2.1).2.2
  have hcont_dg : ContinuousOn (fun w ↦ |deriv g w|) (W₁ '' Set.Icc a b ∪ W₂ '' Set.Icc a b) :=
    h1.continuousOn.abs.mono hsub
  have hne_comp : (W₁ '' Set.Icc a b ∪ W₂ '' Set.Icc a b).Nonempty :=
    ⟨W₁ a, Or.inl ⟨a, Set.left_mem_Icc.mpr hab, rfl⟩⟩
  obtain ⟨w_max, _, hw_max⟩ := hcomp.exists_isMaxOn hne_comp hcont_dg
  set L : ℝ := |deriv g w_max| + 1
  have hL_pos : 0 < L := by positivity
  let E : ℝ → ℝ := fun r ↦ Real.exp (-2 * L * r) * (W₁ r - W₂ r) ^ 2
  have hE_cont : ContinuousOn E (Set.Icc a b) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((hW₁_cont.sub hW₂_cont).pow 2)
  have hE_anti : AntitoneOn E (Set.Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hE_cont ?_ ?_
    · rw [interior_Icc]
      intro r hr
      have hd := ((hasDerivAt_id r).const_mul (-2 * L)).exp.mul
        (((hW₁_ode r hr).1.sub (hW₂_ode r hr).1).hasDerivAt.pow 2)
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      have hd1 := (hW₁_ode r hr).1.hasDerivAt
      have hd2 := (hW₂_ode r hr).1.hasDerivAt
      have hdE := (((hasDerivAt_id r).const_mul (-2 * L)).exp.mul
        ((hd1.sub hd2).pow 2))
      have hE_eq : E = (fun x ↦ Real.exp (-2 * L * id x)) * (W₁ - W₂) ^ 2 := rfl
      rw [hE_eq, hdE.deriv]
      have hr_pos : 0 < r := by linarith [hr.1]
      have hr1 : 1 ≤ r := by linarith [hr.1]
      have hdiff_g : |g (W₁ r) - g (W₂ r)| ≤ L * |W₁ r - W₂ r| := by
        rcases le_total (W₁ r) (W₂ r) with hle | hle
        · rcases eq_or_lt_of_le hle with heq | hlt
          · simp [heq]
          · have hdiff_seg : ∀ x ∈ Set.Icc (W₁ r) (W₂ r), HasDerivAt g (deriv g x) x :=
              fun x hx ↦
                ((differentiableOn_g' hg).differentiableAt
                  (Ioi_mem_nhds
                    (lt_of_lt_of_le (hW₁_mem r (Set.Ioo_subset_Icc_self hr)) hx.1))).hasDerivAt
            obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
              (fun x hx ↦ (hdiff_seg x hx).continuousAt.continuousWithinAt)
              (fun x hx ↦ hdiff_seg x (Set.Ioo_subset_Icc_self hx))
            have hξ_mem : ξ ∈ Set.Ioi γ₀ :=
              lt_trans (hW₁_mem r (Set.Ioo_subset_Icc_self hr)) hξ.1
            have hdg_le : |deriv g ξ| ≤ L := by
              have hmono_dg := monotoneOn_deriv_g' hg
              have hlo := hmono_dg (hW₁_mem r (Set.Ioo_subset_Icc_self hr)) hξ_mem hξ.1.le
              have hhi := hmono_dg hξ_mem (hW₂_mem r (Set.Ioo_subset_Icc_self hr)) hξ.2.le
              have hb1 : |deriv g (W₁ r)| ≤ |deriv g w_max| :=
                hw_max (Or.inl ⟨r, Set.Ioo_subset_Icc_self hr, rfl⟩)
              have hb2 : |deriv g (W₂ r)| ≤ |deriv g w_max| :=
                hw_max (Or.inr ⟨r, Set.Ioo_subset_Icc_self hr, rfl⟩)
              rw [abs_le] at hb1 hb2 ⊢
              constructor <;> linarith [hb1.1, hb2.2]
            have h1' : g (W₂ r) - g (W₁ r) = deriv g ξ * (W₂ r - W₁ r) :=
              (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hslope.symm
            rw [abs_sub_comm, h1', abs_mul, abs_sub_comm (W₂ r)]
            exact mul_le_mul_of_nonneg_right hdg_le (abs_nonneg _)
        · rcases eq_or_lt_of_le hle with heq | hlt
          · simp [heq]
          · have hdiff_seg : ∀ x ∈ Set.Icc (W₂ r) (W₁ r), HasDerivAt g (deriv g x) x :=
              fun x hx ↦
                ((differentiableOn_g' hg).differentiableAt
                  (Ioi_mem_nhds
                    (lt_of_lt_of_le (hW₂_mem r (Set.Ioo_subset_Icc_self hr)) hx.1))).hasDerivAt
            obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
              (fun x hx ↦ (hdiff_seg x hx).continuousAt.continuousWithinAt)
              (fun x hx ↦ hdiff_seg x (Set.Ioo_subset_Icc_self hx))
            have hξ_mem : ξ ∈ Set.Ioi γ₀ :=
              lt_trans (hW₂_mem r (Set.Ioo_subset_Icc_self hr)) hξ.1
            have hdg_le : |deriv g ξ| ≤ L := by
              have hmono_dg := monotoneOn_deriv_g' hg
              have hlo := hmono_dg (hW₂_mem r (Set.Ioo_subset_Icc_self hr)) hξ_mem hξ.1.le
              have hhi := hmono_dg hξ_mem (hW₁_mem r (Set.Ioo_subset_Icc_self hr)) hξ.2.le
              have hb1 : |deriv g (W₁ r)| ≤ |deriv g w_max| :=
                hw_max (Or.inl ⟨r, Set.Ioo_subset_Icc_self hr, rfl⟩)
              have hb2 : |deriv g (W₂ r)| ≤ |deriv g w_max| :=
                hw_max (Or.inr ⟨r, Set.Ioo_subset_Icc_self hr, rfl⟩)
              rw [abs_le] at hb1 hb2 ⊢
              constructor <;> linarith [hb2.1, hb1.2]
            have h1' : g (W₁ r) - g (W₂ r) = deriv g ξ * (W₁ r - W₂ r) :=
              (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hslope.symm
            rw [h1', abs_mul]
            exact mul_le_mul_of_nonneg_right hdg_le (abs_nonneg _)
      have hderiv_sub : deriv W₁ r - deriv W₂ r =
          ((g (W₁ r) - g (W₂ r)) - (W₁ r - W₂ r)) / r := by
        rw [(hW₁_ode r hr).2, (hW₂_ode r hr).2]
        ring
      have hbound : (W₁ r - W₂ r) * (deriv W₁ r - deriv W₂ r) ≤ L * (W₁ r - W₂ r) ^ 2 := by
        rw [hderiv_sub]
        have hnum : (W₁ r - W₂ r) * ((g (W₁ r) - g (W₂ r)) - (W₁ r - W₂ r)) ≤
            L * (W₁ r - W₂ r) ^ 2 := by
          have habs : (W₁ r - W₂ r) * (g (W₁ r) - g (W₂ r)) ≤ L * (W₁ r - W₂ r) ^ 2 := by
            calc (W₁ r - W₂ r) * (g (W₁ r) - g (W₂ r))
                ≤ |W₁ r - W₂ r| * |g (W₁ r) - g (W₂ r)| := by
                  rw [← abs_mul]; exact le_abs_self _
              _ ≤ |W₁ r - W₂ r| * (L * |W₁ r - W₂ r|) :=
                  mul_le_mul_of_nonneg_left hdiff_g (abs_nonneg _)
              _ = L * (W₁ r - W₂ r) ^ 2 := by rw [← sq_abs]; ring
          nlinarith [sq_nonneg (W₁ r - W₂ r)]
        calc (W₁ r - W₂ r) * (((g (W₁ r) - g (W₂ r)) - (W₁ r - W₂ r)) / r)
            = ((W₁ r - W₂ r) * ((g (W₁ r) - g (W₂ r)) - (W₁ r - W₂ r))) / r := by ring
          _ ≤ (L * (W₁ r - W₂ r) ^ 2) / r := div_le_div_of_nonneg_right hnum hr_pos.le
          _ ≤ L * (W₁ r - W₂ r) ^ 2 := div_le_self (by positivity) hr1
      have hexp_pos : 0 < Real.exp (-2 * L * r) := Real.exp_pos _
      simp only [id_eq, mul_one, Nat.cast_ofNat, Pi.pow_apply, Pi.sub_apply]
      have hpow1 : (W₁ r - W₂ r) ^ (2 - 1) = W₁ r - W₂ r := pow_one _
      rw [hpow1]
      have h_lin : (-2 * L) * (W₁ r - W₂ r) ^ 2 +
          2 * ((W₁ r - W₂ r) * (deriv W₁ r - deriv W₂ r)) ≤ 0 := by
        nlinarith [sq_nonneg (W₁ r - W₂ r)]
      calc Real.exp (-2 * L * r) * (-2 * L) * (W₁ r - W₂ r) ^ 2 +
            Real.exp (-2 * L * r) * (2 * (W₁ r - W₂ r) * (deriv W₁ r - deriv W₂ r))
          = Real.exp (-2 * L * r) * ((-2 * L) * (W₁ r - W₂ r) ^ 2 +
              2 * ((W₁ r - W₂ r) * (deriv W₁ r - deriv W₂ r))) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hexp_pos.le h_lin
  intro r hr
  have hle := hE_anti (Set.left_mem_Icc.mpr hab) hr hr.1
  have ha0 : E a = 0 := by simp [E, heq_a]
  rw [ha0] at hle
  have hnonneg : 0 ≤ E r := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hzero : E r = 0 := le_antisymm hle hnonneg
  have hsq : (W₁ r - W₂ r) ^ 2 = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (Real.exp_pos _).ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

end Helpers

/-- Uniqueness of radial ODE solutions `\eqref{W}`–`\eqref{Wboun}` on `[1, ∞)` for every
`α ≥ γ₀`. -/
theorem isRadialOdeSol_unique {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar α : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) (hα : γ₀ ≤ α)
    {W₁ W₂ : ℝ → ℝ} (hW₁ : IsRadialOdeSol g γ₀ α W₁) (hW₂ : IsRadialOdeSol g γ₀ α W₂)
    {r : ℝ} (hr : 1 ≤ r) :
    W₁ r = W₂ r := by
  rcases eq_or_lt_of_le hα with rfl | hα_gt
  · rcases eq_or_lt_of_le hr with rfl | hr_gt
    · exact hW₁.2.1.trans hW₂.2.1.symm
    · have h_near : ∀ W : ℝ → ℝ, IsRadialOdeSol g γ₀ γ₀ W →
          ∃ r₀ ∈ Set.Ioo 1 r, W r₀ < cStar ∧ leftPrimitive g γ₀ (W r₀) = Real.log r₀ := by
        intro W hW
        have hlim : Tendsto W (𝓝[>] 1) (nhds γ₀) := by
          have hc := (hW.1 1 (Set.mem_Ici.mpr le_rfl)).mono_left
            (nhdsWithin_mono 1 Set.Ioi_subset_Ici_self)
          simpa [hW.2.1] using hc
        have hev : ∀ᶠ s in 𝓝[>] 1, W s < cStar := hlim.eventually (Iio_mem_nhds hg.2.1)
        obtain ⟨r₀, hr₀_lt, hr₀_mem⟩ := (hev.and (Ioo_mem_nhdsGT hr_gt)).exists
        have h_below : ∀ s ∈ Set.Icc 1 r₀, W s < cStar := by
          intro s hs
          rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
          · rw [hW.2.1]; exact hg.2.1
          · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
            · exact hr₀_lt
            · have hmono : MonotoneOn W (Set.Icc s r₀) := by
                refine monotoneOn_of_deriv_nonneg (convex_Icc s r₀)
                  (hW.1.mono fun z hz ↦ (lt_of_lt_of_le hs_gt hz.1).le) ?_ ?_
                · rw [interior_Icc]
                  intro z hz
                  exact (hW.2.2 z (lt_trans hs_gt hz.1)).2.1.differentiableWithinAt
                · rw [interior_Icc]
                  intro z hz
                  have hz1 : 1 < z := lt_trans hs_gt hz.1
                  obtain ⟨hz_gt, _, hz_ode⟩ := hW.2.2 z hz1
                  rw [hz_ode]
                  have hz_c : W z < cStar := by
                    by_contra hge; push Not at hge
                    obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc' hz.2.le
                      (hW.1.mono fun q hq ↦ (lt_of_lt_of_le hz1 hq.1).le) ⟨hr₀_lt.le, hge⟩
                    have hu1 : 1 < u := lt_of_lt_of_le hz1 hu.1
                    have heq_u : W r₀ = (fun _ ↦ cStar) r₀ :=
                      radialOdeSol_eq_on_Icc_of_pos_mem hg hu.2 hu1.le
                        (hW.1.mono fun q hq ↦ (lt_of_lt_of_le hu1 hq.1).le) continuousOn_const
                        (fun q hq ↦ (hW.2.2 q (lt_of_lt_of_le hu1 hq.1)).1) (fun _ _ ↦ hg.2.1)
                        (fun q hq ↦ ⟨(hW.2.2 q (lt_trans hu1 hq.1)).2.1,
                          (hW.2.2 q (lt_trans hu1 hq.1)).2.2⟩)
                        (fun _ _ ↦ ⟨differentiableAt_const _, by simp [hg.2.2.2.1]⟩)
                        hu_eq r₀ (Set.right_mem_Icc.mpr hu.2)
                    linarith
                  exact div_nonneg (g_sub_id_pos' hg ⟨hz_gt, hz_c⟩).le (by linarith)
              exact lt_of_le_of_lt (hmono (Set.left_mem_Icc.mpr hs_lt.le)
                (Set.right_mem_Icc.mpr hs_lt.le) hs_lt.le) hr₀_lt
        have hprim_deriv : ∀ s ∈ Set.Ioo 1 r₀,
            HasDerivAt (fun t ↦ leftPrimitive g γ₀ (W t) - Real.log t) 0 s := by
          intro s hs
          have hs_gt : 1 < s := hs.1
          have hs0 : s ≠ 0 := by linarith
          obtain ⟨hWs_gt, hWs_diff, hWs_ode⟩ := hW.2.2 s hs_gt
          have hWs_lt : W s < cStar := h_below s (Set.Ioo_subset_Icc_self hs)
          have hF := (hasDerivAt_leftPrimitive hg ⟨hWs_gt, hWs_lt⟩).comp s hWs_diff.hasDerivAt
          have hsub := hF.sub (Real.hasDerivAt_log hs0)
          convert hsub using 1
          · ext t; rfl
          · rw [hWs_ode]
            have hpos := (g_sub_id_pos' hg ⟨hWs_gt, hWs_lt⟩).ne'
            field_simp [hpos, hs0]
            ring
        have hcont_sub :
            ContinuousOn (fun t ↦ leftPrimitive g γ₀ (W t) - Real.log t) (Set.Icc 1 r₀) := by
          have hmem_ico : Set.MapsTo W (Set.Icc 1 r₀) (Set.Ico γ₀ cStar) := by
            intro z hz
            refine ⟨?_, h_below z hz⟩
            rcases eq_or_lt_of_le hz.1 with rfl | hz_gt
            · rw [hW.2.1]
            · exact le_of_lt (hW.2.2 z hz_gt).1
          exact ((continuousOn_leftPrimitive hg).comp
            (hW.1.mono Set.Icc_subset_Ici_self) hmem_ico).sub
            (Real.continuousOn_log.mono fun z hz ↦
              (by linarith [show (1 : ℝ) ≤ z from hz.1] : z ≠ 0))
        have h_mono := monotoneOn_of_deriv_nonneg (convex_Icc 1 r₀) hcont_sub
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            exact (hprim_deriv s hs).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            rw [(hprim_deriv s hs).deriv])
        have h_anti := antitoneOn_of_deriv_nonpos (convex_Icc 1 r₀) hcont_sub
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            exact (hprim_deriv s hs).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            rw [(hprim_deriv s hs).deriv])
        have h1_le := h_mono (Set.left_mem_Icc.mpr hr₀_mem.1.le)
          (Set.right_mem_Icc.mpr hr₀_mem.1.le) hr₀_mem.1.le
        have h1_ge := h_anti (Set.left_mem_Icc.mpr hr₀_mem.1.le)
          (Set.right_mem_Icc.mpr hr₀_mem.1.le) hr₀_mem.1.le
        dsimp only at h1_le h1_ge
        have hconst : leftPrimitive g γ₀ (W r₀) - Real.log r₀ = 0 := by
          rw [le_antisymm h1_ge h1_le, hW.2.1, leftPrimitive_self, Real.log_one, sub_self]
        exact ⟨r₀, hr₀_mem, hr₀_lt, sub_eq_zero.mp hconst⟩
      obtain ⟨r₁, hr₁_mem, hW₁_lt, hr₁_eq⟩ := h_near W₁ hW₁
      obtain ⟨r₂, hr₂_mem, hW₂_lt, hr₂_eq⟩ := h_near W₂ hW₂
      let W₀ := radialOdeProfile g γ₀ cStar γ₀
      have hW₀ := isRadialOdeSol_radialOdeProfile hg le_rfl
      have heq_r₁ : W₁ r₁ = W₀ r₁ := by
        obtain ⟨hW₀_mem, hW₀_eq⟩ := radialOdeProfile_of_lt_cStar hg le_rfl hg.2.1 hr₁_mem.1.le
        rw [leftPrimitive_self, zero_add] at hW₀_eq
        have hW₁_r₁ : W₁ r₁ ∈ Set.Ico γ₀ cStar :=
          ⟨le_of_lt (hW₁.2.2 r₁ hr₁_mem.1).1, hW₁_lt⟩
        exact (strictMonoOn_leftPrimitive hg).injOn hW₁_r₁ hW₀_mem (hr₁_eq.trans hW₀_eq.symm)
      have heq_r₂ : W₂ r₂ = W₀ r₂ := by
        obtain ⟨hW₀_mem, hW₀_eq⟩ := radialOdeProfile_of_lt_cStar hg le_rfl hg.2.1 hr₂_mem.1.le
        rw [leftPrimitive_self, zero_add] at hW₀_eq
        have hW₂_r₂ : W₂ r₂ ∈ Set.Ico γ₀ cStar :=
          ⟨le_of_lt (hW₂.2.2 r₂ hr₂_mem.1).1, hW₂_lt⟩
        exact (strictMonoOn_leftPrimitive hg).injOn hW₂_r₂ hW₀_mem (hr₂_eq.trans hW₀_eq.symm)
      have hW₁_r : W₁ r = W₀ r :=
        radialOdeSol_eq_on_Icc_of_pos_mem hg hr₁_mem.2.le hr₁_mem.1.le
          (hW₁.1.mono fun z hz ↦ (lt_of_lt_of_le hr₁_mem.1 hz.1).le)
          (hW₀.1.mono fun z hz ↦ (lt_of_lt_of_le hr₁_mem.1 hz.1).le)
          (fun z hz ↦ (hW₁.2.2 z (lt_of_lt_of_le hr₁_mem.1 hz.1)).1)
          (fun z hz ↦ (hW₀.2.2 z (lt_of_lt_of_le hr₁_mem.1 hz.1)).1)
          (fun z hz ↦ ⟨(hW₁.2.2 z (lt_trans hr₁_mem.1 hz.1)).2.1,
            (hW₁.2.2 z (lt_trans hr₁_mem.1 hz.1)).2.2⟩)
          (fun z hz ↦ ⟨(hW₀.2.2 z (lt_trans hr₁_mem.1 hz.1)).2.1,
            (hW₀.2.2 z (lt_trans hr₁_mem.1 hz.1)).2.2⟩)
          heq_r₁ r (Set.right_mem_Icc.mpr hr₁_mem.2.le)
      have hW₂_r : W₂ r = W₀ r :=
        radialOdeSol_eq_on_Icc_of_pos_mem hg hr₂_mem.2.le hr₂_mem.1.le
          (hW₂.1.mono fun z hz ↦ (lt_of_lt_of_le hr₂_mem.1 hz.1).le)
          (hW₀.1.mono fun z hz ↦ (lt_of_lt_of_le hr₂_mem.1 hz.1).le)
          (fun z hz ↦ (hW₂.2.2 z (lt_of_lt_of_le hr₂_mem.1 hz.1)).1)
          (fun z hz ↦ (hW₀.2.2 z (lt_of_lt_of_le hr₂_mem.1 hz.1)).1)
          (fun z hz ↦ ⟨(hW₂.2.2 z (lt_trans hr₂_mem.1 hz.1)).2.1,
            (hW₂.2.2 z (lt_trans hr₂_mem.1 hz.1)).2.2⟩)
          (fun z hz ↦ ⟨(hW₀.2.2 z (lt_trans hr₂_mem.1 hz.1)).2.1,
            (hW₀.2.2 z (lt_trans hr₂_mem.1 hz.1)).2.2⟩)
          heq_r₂ r (Set.right_mem_Icc.mpr hr₂_mem.2.le)
      exact hW₁_r.trans hW₂_r.symm
  · exact radialOdeSol_eq_on_Icc_of_pos_mem hg hr le_rfl
      (hW₁.1.mono Set.Icc_subset_Ici_self) (hW₂.1.mono Set.Icc_subset_Ici_self)
      (fun s hs ↦ by
        rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
        · rw [hW₁.2.1]; exact hα_gt
        · exact (hW₁.2.2 s hs_gt).1)
      (fun s hs ↦ by
        rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
        · rw [hW₂.2.1]; exact hα_gt
        · exact (hW₂.2.2 s hs_gt).1)
      (fun s hs ↦ ⟨(hW₁.2.2 s hs.1).2.1, (hW₁.2.2 s hs.1).2.2⟩)
      (fun s hs ↦ ⟨(hW₂.2.2 s hs.1).2.1, (hW₂.2.2 s hs.1).2.2⟩)
      (hW₁.2.1.trans hW₂.2.1.symm) r (Set.right_mem_Icc.mpr hr)

/-- Asymptotic convergence `lim_{r → ∞} W(r, α) = c_*` (`\eqref{Wlimit}`). -/
theorem tendsto_radialOdeProfile_atTop {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar α : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) (hα : γ₀ ≤ α) :
    Tendsto (radialOdeProfile g γ₀ cStar α) atTop (nhds cStar) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hlt : α < cStar
  · set b : ℝ := max ((γ₀ + cStar) / 2) (cStar - ε / 2)
    have hb_gt : γ₀ < b := lt_of_lt_of_le (by linarith [hg.2.1]) (le_max_left _ _)
    have hb_lt : b < cStar := max_lt (by linarith [hg.2.1]) (by linarith)
    have htend : Tendsto (fun r : ℝ ↦ leftPrimitive g γ₀ α + Real.log r) atTop atTop :=
      tendsto_atTop_add_const_left atTop (leftPrimitive g γ₀ α) Real.tendsto_log_atTop
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
      (htend.eventually (eventually_gt_atTop (leftPrimitive g γ₀ b)))
    refine ⟨max 1 R₀, fun r hr ↦ ?_⟩
    have hr1 : 1 ≤ r := le_trans (le_max_left 1 R₀) hr
    have hrR : R₀ ≤ r := le_trans (le_max_right 1 R₀) hr
    obtain ⟨hw_mem, hw_eq⟩ := radialOdeProfile_of_lt_cStar hg hα hlt hr1
    have hlt_F : leftPrimitive g γ₀ b < leftPrimitive g γ₀ (radialOdeProfile g γ₀ cStar α r) := by
      rw [hw_eq]; exact hR₀ r hrR
    have hb_w : b < radialOdeProfile g γ₀ cStar α r := by
      by_contra hle; push Not at hle
      have := (strictMonoOn_leftPrimitive hg).monotoneOn hw_mem ⟨hb_gt.le, hb_lt⟩ hle
      linarith
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hw_mem.2)]
    have hb_ge : cStar - ε / 2 ≤ b := le_max_right _ _
    linarith
  · push Not at hlt
    rcases eq_or_lt_of_le hlt with h_eq_c | hgt
    · subst h_eq_c
      refine ⟨1, fun r _ ↦ ?_⟩
      rw [radialOdeProfile_of_eq_cStar, dist_self]
      exact hε
    · set b : ℝ := cStar + ε / 2
      have hb_eq : b = cStar + ε / 2 := rfl
      have hb_gt : cStar < b := by linarith [hb_eq, hε]
      have htend : Tendsto (fun r : ℝ ↦ rightPrimitive g cStar α - Real.log r) atTop atBot := by
        have hsub_eq : (fun r : ℝ ↦ rightPrimitive g cStar α - Real.log r) =
            fun r ↦ rightPrimitive g cStar α + (-Real.log r) := by ext r; ring
        rw [hsub_eq]
        exact tendsto_atBot_add_const_left atTop (rightPrimitive g cStar α)
          (Filter.tendsto_neg_atTop_atBot.comp Real.tendsto_log_atTop)
      obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
        (htend.eventually (eventually_lt_atBot (rightPrimitive g cStar b)))
      refine ⟨max 1 R₀, fun r hr ↦ ?_⟩
      have hrR : R₀ ≤ r := le_trans (le_max_right 1 R₀) hr
      obtain ⟨hw_mem, hw_eq⟩ := radialOdeProfile_of_gt_cStar (r := r) hg hgt
      have hlt_F : rightPrimitive g cStar (radialOdeProfile g γ₀ cStar α r) <
          rightPrimitive g cStar b := by
        rw [hw_eq]; exact hR₀ r hrR
      have hw_b : radialOdeProfile g γ₀ cStar α r < b := by
        by_contra hge; push Not at hge
        have := (strictMonoOn_rightPrimitive hg).monotoneOn hb_gt hw_mem hge
        linarith
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hw_mem)]
      linarith [hb_eq]

/-- Strict monotonicity of `α ↦ W(r, α)` on `[γ₀, ∞)` for every `r ≥ 1` (Lemma 2.4). -/
theorem radialOdeProfile_strictMonoOn {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar r : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) (hr : 1 ≤ r) :
    StrictMonoOn (fun α ↦ radialOdeProfile g γ₀ cStar α r) (Set.Ici γ₀) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  dsimp only
  by_cases h₂ : α₂ < cStar
  · have h₁ : α₁ < cStar := lt_trans hlt h₂
    obtain ⟨hw₁_mem, hw₁_eq⟩ := radialOdeProfile_of_lt_cStar hg hα₁ h₁ hr
    obtain ⟨hw₂_mem, hw₂_eq⟩ := radialOdeProfile_of_lt_cStar hg hα₂ h₂ hr
    have hF_lt : leftPrimitive g γ₀ (radialOdeProfile g γ₀ cStar α₁ r) <
        leftPrimitive g γ₀ (radialOdeProfile g γ₀ cStar α₂ r) := by
      rw [hw₁_eq, hw₂_eq]
      have hFα := strictMonoOn_leftPrimitive hg ⟨hα₁, h₁⟩ ⟨hα₂, h₂⟩ hlt
      linarith
    by_contra hge; push Not at hge
    have := (strictMonoOn_leftPrimitive hg).monotoneOn hw₂_mem hw₁_mem hge
    linarith
  · push Not at h₂
    by_cases h₁ : α₁ < cStar
    · obtain ⟨hw₁_mem, _⟩ := radialOdeProfile_of_lt_cStar hg hα₁ h₁ hr
      rcases eq_or_lt_of_le h₂ with h_eq_c | h₂_gt
      · subst h_eq_c
        rw [radialOdeProfile_of_eq_cStar]; exact hw₁_mem.2
      · obtain ⟨hw₂_mem, _⟩ := radialOdeProfile_of_gt_cStar (r := r) hg h₂_gt
        exact lt_trans hw₁_mem.2 hw₂_mem
    · push Not at h₁
      rcases eq_or_lt_of_le h₁ with h_eq_c | h₁_gt
      · subst h_eq_c
        rw [radialOdeProfile_of_eq_cStar]
        exact (radialOdeProfile_of_gt_cStar (r := r) hg hlt).1
      · have h₂_gt : cStar < α₂ := lt_trans h₁_gt hlt
        obtain ⟨hw₁_mem, hw₁_eq⟩ := radialOdeProfile_of_gt_cStar (r := r) hg h₁_gt
        obtain ⟨hw₂_mem, hw₂_eq⟩ := radialOdeProfile_of_gt_cStar (r := r) hg h₂_gt
        have hF_lt : rightPrimitive g cStar (radialOdeProfile g γ₀ cStar α₁ r) <
            rightPrimitive g cStar (radialOdeProfile g γ₀ cStar α₂ r) := by
          rw [hw₁_eq, hw₂_eq]
          have hFα := strictMonoOn_rightPrimitive hg h₁_gt h₂_gt hlt
          linarith
        by_contra hge; push Not at hge
        have := (strictMonoOn_rightPrimitive hg).monotoneOn hw₂_mem hw₁_mem hge
        linarith

/-- Lower bound `c_* + (α - c_*) r^{-n} ≤ W(r, α)` for `α ≥ c_*` and `r ≥ 1`. -/
theorem radialOdeProfile_ge_of_ge_cStar {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar α r : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) (hα : cStar ≤ α) (hr : 1 ≤ r) :
    cStar + (α - cStar) * r ^ (-(n : ℝ)) ≤ radialOdeProfile g γ₀ cStar α r := by
  rcases eq_or_lt_of_le hα with h_eq_c | hα_gt
  · subst h_eq_c
    simp [radialOdeProfile_of_eq_cStar]
  · set W := radialOdeProfile g γ₀ cStar α
    have hsol := isRadialOdeSol_radialOdeProfile hg (le_trans hg.2.1.le hα)
    let Φ : ℝ → ℝ := fun s ↦ s ^ (n : ℝ) * (W s - cStar)
    have hΦ_cont : ContinuousOn Φ (Set.Icc 1 r) :=
      ((continuousOn_id.rpow_const (fun s hs ↦ Or.inl (by simp only [id_eq]; linarith [hs.1]))).mul
        ((hsol.1.mono Set.Icc_subset_Ici_self).sub continuousOn_const))
    have hΦ_mono : MonotoneOn Φ (Set.Icc 1 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 1 r) hΦ_cont ?_ ?_
      · rw [interior_Icc]
        intro s hs
        have hs0 : s ≠ 0 := by linarith [hs.1]
        have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (n : ℝ)) ((n : ℝ) * s ^ ((n : ℝ) - 1)) s :=
          Real.hasDerivAt_rpow_const (Or.inl hs0)
        have hd2 : HasDerivAt (fun t : ℝ ↦ W t - cStar) (deriv W s) s :=
          (hsol.2.2 s hs.1).2.1.hasDerivAt.sub_const cStar
        exact (hd1.mul hd2).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro s hs
        have hs_pos : 0 < s := by linarith [hs.1]
        have hs0 : s ≠ 0 := hs_pos.ne'
        have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (n : ℝ)) ((n : ℝ) * s ^ ((n : ℝ) - 1)) s :=
          Real.hasDerivAt_rpow_const (Or.inl hs0)
        have hd2 : HasDerivAt (fun t : ℝ ↦ W t - cStar) (deriv W s) s :=
          (hsol.2.2 s hs.1).2.1.hasDerivAt.sub_const cStar
        have hΦ_eq : Φ = (fun t : ℝ ↦ t ^ (n : ℝ)) * (fun t : ℝ ↦ W t - cStar) := rfl
        rw [hΦ_eq, (hd1.mul hd2).deriv]
        have hw_gt : cStar < W s := (radialOdeProfile_of_gt_cStar (r := s) hg hα_gt).1
        have hode : deriv W s = (g (W s) - W s) / s := (hsol.2.2 s hs.1).2.2
        have hlin : W s - g (W s) ≤ (n : ℝ) * (W s - cStar) := id_sub_g_le_n_mul hg hw_gt
        have hrpow : s ^ (n : ℝ) = s ^ ((n : ℝ) - 1) * s := by
          rw [← Real.rpow_add_one hs0, sub_add_cancel]
        rw [hode, hrpow]
        have hfac : (n : ℝ) * s ^ ((n : ℝ) - 1) * (W s - cStar) +
            s ^ ((n : ℝ) - 1) * s * ((g (W s) - W s) / s) =
            s ^ ((n : ℝ) - 1) * ((n : ℝ) * (W s - cStar) - (W s - g (W s))) := by
          field_simp [hs0]
          ring
        rw [hfac]
        exact mul_nonneg (Real.rpow_nonneg hs_pos.le _) (by linarith)
    have hle := hΦ_mono (Set.left_mem_Icc.mpr hr) (Set.right_mem_Icc.mpr hr) hr
    dsimp only [Φ, W] at hle
    rw [Real.one_rpow, one_mul, hsol.2.1] at hle
    have hr_pos : 0 < r := by linarith
    have hr_neg : r ^ (-(n : ℝ)) * r ^ (n : ℝ) = 1 := by
      rw [← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero]
    have hmul : r ^ (-(n : ℝ)) * (α - cStar) ≤ W r - cStar := by
      calc r ^ (-(n : ℝ)) * (α - cStar)
          ≤ r ^ (-(n : ℝ)) * (r ^ (n : ℝ) * (W r - cStar)) :=
            mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hr_pos.le _)
        _ = (r ^ (-(n : ℝ)) * r ^ (n : ℝ)) * (W r - cStar) := by ring
        _ = W r - cStar := by rw [hr_neg, one_mul]
    linarith

/-- Blow-up `lim_{α → +∞} W(r, α) = +∞` for every fixed `r ≥ 1` (`\eqref{Walpha}`). -/
theorem tendsto_radialOdeProfile_atTop_alpha {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar r : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) (hr : 1 ≤ r) :
    Tendsto (fun α ↦ radialOdeProfile g γ₀ cStar α r) atTop atTop := by
  have hr_pos : 0 < r := by linarith
  have hpow_pos : 0 < r ^ (-(n : ℝ)) := Real.rpow_pos_of_pos hr_pos _
  have hlin : Tendsto (fun α : ℝ ↦ cStar + (α - cStar) * r ^ (-(n : ℝ))) atTop atTop :=
    tendsto_atTop_add_const_left atTop cStar
      ((tendsto_atTop_add_const_right atTop (-cStar) tendsto_id).atTop_mul_const hpow_pos)
  refine tendsto_atTop_mono' _ ?_ hlin
  filter_upwards [eventually_ge_atTop cStar] with α hα
  exact radialOdeProfile_ge_of_ge_cStar hg hα hr

/-- Uniform `O(s^{-n})` convergence bound `|W(s, α) - c_*| ≤ C s^{-n}` on `[1, ∞)` for every
`α ≥ γ₀`. -/
theorem exists_radialOdeProfile_sub_cStar_le {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar α : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) (hα : γ₀ ≤ α) :
    ∃ C > 0, ∀ s : ℝ, 1 ≤ s →
      |radialOdeProfile g γ₀ cStar α s - cStar| ≤ C * s ^ (-(n : ℝ)) := by
  set W := radialOdeProfile g γ₀ cStar α
  have hsol := isRadialOdeSol_radialOdeProfile hg hα
  by_cases hlt : α < cStar
  · refine ⟨cStar - α + 1, by linarith, fun s hs ↦ ?_⟩
    obtain ⟨hw_mem, _⟩ := radialOdeProfile_of_lt_cStar hg hα hlt hs
    let Φ : ℝ → ℝ := fun t ↦ t ^ (n : ℝ) * (cStar - W t)
    have hΦ_cont : ContinuousOn Φ (Set.Icc 1 s) :=
      ((continuousOn_id.rpow_const (fun t ht ↦ Or.inl (by simp only [id_eq]; linarith [ht.1]))).mul
        (continuousOn_const.sub (hsol.1.mono Set.Icc_subset_Ici_self)))
    have hΦ_anti : AntitoneOn Φ (Set.Icc 1 s) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 1 s) hΦ_cont ?_ ?_
      · rw [interior_Icc]
        intro t ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ (n : ℝ)) ((n : ℝ) * t ^ ((n : ℝ) - 1)) t :=
          Real.hasDerivAt_rpow_const (Or.inl ht0)
        have hd2 : HasDerivAt (fun x : ℝ ↦ cStar - W x) (-deriv W t) t :=
          (hsol.2.2 t ht.1).2.1.hasDerivAt.const_sub cStar
        exact (hd1.mul hd2).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        have ht_pos : 0 < t := by linarith [ht.1]
        have ht0 : t ≠ 0 := ht_pos.ne'
        have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ (n : ℝ)) ((n : ℝ) * t ^ ((n : ℝ) - 1)) t :=
          Real.hasDerivAt_rpow_const (Or.inl ht0)
        have hd2 : HasDerivAt (fun x : ℝ ↦ cStar - W x) (-deriv W t) t :=
          (hsol.2.2 t ht.1).2.1.hasDerivAt.const_sub cStar
        have hΦ_eq : Φ = (fun x : ℝ ↦ x ^ (n : ℝ)) * (fun x : ℝ ↦ cStar - W x) := rfl
        rw [hΦ_eq, (hd1.mul hd2).deriv]
        have hwt_gt : γ₀ < W t := (hsol.2.2 t ht.1).1
        have hwt_lt : W t < cStar := (radialOdeProfile_of_lt_cStar hg hα hlt ht.1.le).1.2
        have hode : deriv W t = (g (W t) - W t) / t := (hsol.2.2 t ht.1).2.2
        have hlin : (n : ℝ) * (cStar - W t) ≤ g (W t) - W t :=
          g_sub_id_ge_n_mul hg ⟨hwt_gt, hwt_lt⟩
        have hrpow : t ^ (n : ℝ) = t ^ ((n : ℝ) - 1) * t := by
          rw [← Real.rpow_add_one ht0, sub_add_cancel]
        rw [hode, hrpow]
        have hfac : (n : ℝ) * t ^ ((n : ℝ) - 1) * (cStar - W t) +
            t ^ ((n : ℝ) - 1) * t * (-((g (W t) - W t) / t)) =
            t ^ ((n : ℝ) - 1) * ((n : ℝ) * (cStar - W t) - (g (W t) - W t)) := by
          field_simp [ht0]
          ring
        rw [hfac]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ht_pos.le _) (by linarith)
    have hle := hΦ_anti (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs) hs
    dsimp only [Φ] at hle
    rw [Real.one_rpow, one_mul, show W 1 = α from hsol.2.1] at hle
    have hs_pos : 0 < s := by linarith
    have hs_neg : s ^ (-(n : ℝ)) * s ^ (n : ℝ) = 1 := by
      rw [← Real.rpow_add hs_pos, neg_add_cancel, Real.rpow_zero]
    rw [abs_of_neg (sub_neg.mpr hw_mem.2), neg_sub]
    calc cStar - W s
        = (s ^ (-(n : ℝ)) * s ^ (n : ℝ)) * (cStar - W s) := by rw [hs_neg, one_mul]
      _ = s ^ (-(n : ℝ)) * (s ^ (n : ℝ) * (cStar - W s)) := by ring
      _ ≤ s ^ (-(n : ℝ)) * (cStar - α) :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hs_pos.le _)
      _ ≤ (cStar - α + 1) * s ^ (-(n : ℝ)) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hs_pos.le _)
  · push Not at hlt
    rcases eq_or_lt_of_le hlt with h_eq_c | hgt
    · subst h_eq_c
      refine ⟨1, zero_lt_one, fun s hs ↦ ?_⟩
      simp only [W, radialOdeProfile_of_eq_cStar, sub_self, abs_zero, one_mul]
      exact Real.rpow_nonneg (by linarith) _
    · obtain ⟨M, hM_pos, δ₁, hδ₁_pos, hquad⟩ := exists_quadratic_upper_g_right hg
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have := two_le_of_generator' hg
        positivity
      set C₀ : ℝ := M / (2 * (n : ℝ))
      have hC₀_pos : 0 < C₀ := by positivity
      set δ : ℝ := min δ₁ (1 / (2 * C₀))
      have hδ_pos : 0 < δ := lt_min hδ₁_pos (by positivity)
      have htend := tendsto_radialOdeProfile_atTop hg hα
      obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp htend δ hδ_pos
      set R : ℝ := max 1 R₀
      have hR1 : 1 ≤ R := le_max_left 1 R₀
      have hden_bounds : ∀ u : ℝ, 0 ≤ u → u < δ → 1 / 2 < 1 - C₀ * u ∧ 1 - C₀ * u ≤ 1 := by
        intro u hu0 huδ
        have hδ_le : δ ≤ 1 / (2 * C₀) := min_le_right _ _
        have hcu : C₀ * u < 1 / 2 := by
          calc C₀ * u < C₀ * δ := mul_lt_mul_of_pos_left huδ hC₀_pos
            _ ≤ C₀ * (1 / (2 * C₀)) := mul_le_mul_of_nonneg_left hδ_le hC₀_pos.le
            _ = 1 / 2 := by field_simp [hC₀_pos.ne']
        exact ⟨by linarith, by nlinarith⟩
      let Ψ : ℝ → ℝ := fun t ↦
        t ^ (n : ℝ) * ((W t - cStar) / (1 - C₀ * (W t - cStar)))
      have hΨ_anti : ∀ s ≥ R, Ψ s ≤ Ψ R := by
        intro s hs
        have hΨ_cont : ContinuousOn Ψ (Set.Icc R s) := by
          refine ((continuousOn_id.rpow_const (fun t (ht : t ∈ Set.Icc R s) ↦
            Or.inl (by simp only [id_eq]; linarith [hR1, ht.1]))).mul ?_)
          refine ((hsol.1.mono (fun t (ht : t ∈ Set.Icc R s) ↦ le_trans hR1 ht.1)).sub
            continuousOn_const).div ?_ ?_
          · exact continuousOn_const.sub (continuousOn_const.mul
              ((hsol.1.mono (fun t (ht : t ∈ Set.Icc R s) ↦ le_trans hR1 ht.1)).sub
                continuousOn_const))
          · intro t (ht : t ∈ Set.Icc R s)
            have hwt : cStar < W t := (radialOdeProfile_of_gt_cStar (r := t) hg hgt).1
            have hdist := hR₀ t (le_trans (le_max_right 1 R₀) ht.1)
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hwt)] at hdist
            exact (by linarith [(hden_bounds (W t - cStar) (sub_nonneg.mpr hwt.le) hdist).1] :
              1 - C₀ * (W t - cStar) ≠ 0)
        have hΨ_mono : AntitoneOn Ψ (Set.Icc R s) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc R s) hΨ_cont ?_ ?_
          · rw [interior_Icc]
            intro t ht
            have ht1 : 1 < t := lt_of_le_of_lt hR1 ht.1
            have ht0 : t ≠ 0 := by linarith
            have hwt : cStar < W t := (radialOdeProfile_of_gt_cStar (r := t) hg hgt).1
            have hdist := hR₀ t (le_trans (le_max_right 1 R₀) ht.1.le)
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hwt)] at hdist
            have hden : 1 - C₀ * (W t - cStar) ≠ 0 := by
              linarith [(hden_bounds (W t - cStar) (sub_nonneg.mpr hwt.le) hdist).1]
            have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ (n : ℝ)) ((n : ℝ) * t ^ ((n : ℝ) - 1)) t :=
              Real.hasDerivAt_rpow_const (Or.inl ht0)
            have hdu : HasDerivAt (fun x : ℝ ↦ W x - cStar) (deriv W t) t :=
              (hsol.2.2 t ht1).2.1.hasDerivAt.sub_const cStar
            have hdden : HasDerivAt (fun x : ℝ ↦ 1 - C₀ * (W x - cStar)) (-(C₀ * deriv W t)) t :=
              (hdu.const_mul C₀).const_sub 1
            exact (hd1.mul (hdu.div hdden hden)).differentiableAt.differentiableWithinAt
          · rw [interior_Icc]
            intro t ht
            have ht1 : 1 < t := lt_of_le_of_lt hR1 ht.1
            have ht_pos : 0 < t := by linarith
            have ht0 : t ≠ 0 := ht_pos.ne'
            have hwt : cStar < W t := (radialOdeProfile_of_gt_cStar (r := t) hg hgt).1
            have hdist := hR₀ t (le_trans (le_max_right 1 R₀) ht.1.le)
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hwt)] at hdist
            have hden : 1 - C₀ * (W t - cStar) ≠ 0 := by
              linarith [(hden_bounds (W t - cStar) (sub_nonneg.mpr hwt.le) hdist).1]
            have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ (n : ℝ)) ((n : ℝ) * t ^ ((n : ℝ) - 1)) t :=
              Real.hasDerivAt_rpow_const (Or.inl ht0)
            have hdu : HasDerivAt (fun x : ℝ ↦ W x - cStar) (deriv W t) t :=
              (hsol.2.2 t ht1).2.1.hasDerivAt.sub_const cStar
            have hdden : HasDerivAt (fun x : ℝ ↦ 1 - C₀ * (W x - cStar)) (-(C₀ * deriv W t)) t :=
              (hdu.const_mul C₀).const_sub 1
            have hΨ_eq : Ψ = (fun x : ℝ ↦ x ^ (n : ℝ)) *
                ((fun x : ℝ ↦ W x - cStar) / (fun x : ℝ ↦ 1 - C₀ * (W x - cStar))) := rfl
            rw [hΨ_eq, (hd1.mul (hdu.div hdden hden)).deriv]
            simp only [Pi.div_apply]
            have hode : deriv W t = (g (W t) - W t) / t := (hsol.2.2 t ht1).2.2
            have hq : g (W t) - W t ≤ -(n : ℝ) * (W t - cStar) + (M / 2) * (W t - cStar) ^ 2 :=
              hquad (W t) ⟨hwt.le, by linarith [min_le_left δ₁ (1 / (2 * C₀))]⟩
            have hrpow : t ^ (n : ℝ) = t ^ ((n : ℝ) - 1) * t := by
              rw [← Real.rpow_add_one ht0, sub_add_cancel]
            rw [hode, hrpow]
            set u : ℝ := W t - cStar
            set z : ℝ := g (W t) - W t
            have hq' : z ≤ -((n : ℝ) * u) + (M / 2) * u ^ 2 := by convert hq using 1; ring
            have hnum_le : (n : ℝ) * u * (1 - C₀ * u) + z ≤ 0 := by
              have hC₀_mul : (n : ℝ) * C₀ = M / 2 := by
                dsimp only [C₀]
                field_simp [hn_pos.ne']
              have h1 : (n : ℝ) * u * (1 - C₀ * u) = (n : ℝ) * u - ((n : ℝ) * C₀) * u ^ 2 := by
                ring
              rw [h1, hC₀_mul]
              linarith [hq']
            have hfac : (n : ℝ) * t ^ ((n : ℝ) - 1) * (u / (1 - C₀ * u)) +
                t ^ ((n : ℝ) - 1) * t *
                  (((g (W t) - W t) / t * (1 - C₀ * u) -
                    u * (-((C₀ * ((g (W t) - W t) / t))))) /
                    (1 - C₀ * u) ^ 2) =
                (t ^ ((n : ℝ) - 1) / (1 - C₀ * u) ^ 2) *
                  ((n : ℝ) * u * (1 - C₀ * u) + (g (W t) - W t)) := by
              field_simp [ht0, hden]
              ring
            rw [hfac]
            exact mul_nonpos_of_nonneg_of_nonpos
              (div_nonneg (Real.rpow_nonneg ht_pos.le _) (sq_nonneg _)) hnum_le
        exact hΨ_mono (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs) hs
      have hcomp_cont : ContinuousOn (fun t : ℝ ↦ t ^ (n : ℝ) * (W t - cStar)) (Set.Icc 1 R) :=
        ((continuousOn_id.rpow_const (fun t ht ↦
          Or.inl (by simp only [id_eq]; linarith [ht.1]))).mul
          ((hsol.1.mono Set.Icc_subset_Ici_self).sub continuousOn_const))
      obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn
        ⟨1, Set.left_mem_Icc.mpr hR1⟩ hcomp_cont
      set K₁ : ℝ := max (t_max ^ (n : ℝ) * (W t_max - cStar)) 0
      set K₂ : ℝ := max (Ψ R) 0
      refine ⟨max K₁ K₂ + 1, by positivity, fun s hs ↦ ?_⟩
      have hws : cStar < W s := (radialOdeProfile_of_gt_cStar (r := s) hg hgt).1
      have hs_pos : 0 < s := by linarith
      have hs_neg : s ^ (-(n : ℝ)) * s ^ (n : ℝ) = 1 := by
        rw [← Real.rpow_add hs_pos, neg_add_cancel, Real.rpow_zero]
      rw [abs_of_pos (sub_pos.mpr hws)]
      rcases le_or_gt s R with hsR | hsR
      · have hle1 : s ^ (n : ℝ) * (W s - cStar) ≤ K₁ :=
          le_trans (ht_max ⟨hs, hsR⟩) (le_max_left _ _)
        calc W s - cStar
            = s ^ (-(n : ℝ)) * (s ^ (n : ℝ) * (W s - cStar)) := by
              rw [← mul_assoc, hs_neg, one_mul]
          _ ≤ s ^ (-(n : ℝ)) * K₁ := mul_le_mul_of_nonneg_left hle1 (Real.rpow_nonneg hs_pos.le _)
          _ ≤ (max K₁ K₂ + 1) * s ^ (-(n : ℝ)) := by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right
                (le_trans (le_max_left K₁ K₂) (by linarith)) (Real.rpow_nonneg hs_pos.le _)
      · have hΨ_le := hΨ_anti s hsR.le
        have hsR₀ : R₀ ≤ s := le_trans (le_max_right 1 R₀) hsR.le
        have hdist := hR₀ s hsR₀
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hws)] at hdist
        obtain ⟨hden_gt, hden_le1⟩ := hden_bounds (W s - cStar) (sub_nonneg.mpr hws.le) hdist
        have hden_pos : 0 < 1 - C₀ * (W s - cStar) := by linarith
        have hle2 : s ^ (n : ℝ) * (W s - cStar) ≤ K₂ := by
          have hstep : s ^ (n : ℝ) * (W s - cStar) ≤ Ψ R := by
            have hmul : s ^ (n : ℝ) * (W s - cStar) =
                (1 - C₀ * (W s - cStar)) * Ψ s := by
              dsimp only [Ψ]
              rw [mul_comm (1 - C₀ * (W s - cStar)), mul_assoc, div_mul_cancel₀ _ hden_pos.ne']
            rw [hmul]
            have hΨs_nonneg : 0 ≤ Ψ s :=
              mul_nonneg (Real.rpow_nonneg hs_pos.le _)
                (div_nonneg (sub_nonneg.mpr hws.le) hden_pos.le)
            calc (1 - C₀ * (W s - cStar)) * Ψ s
                ≤ 1 * Ψ s := mul_le_mul_of_nonneg_right hden_le1 hΨs_nonneg
              _ = Ψ s := one_mul _
              _ ≤ Ψ R := hΨ_le
          exact le_trans hstep (le_max_left _ _)
        calc W s - cStar
            = s ^ (-(n : ℝ)) * (s ^ (n : ℝ) * (W s - cStar)) := by
              rw [← mul_assoc, hs_neg, one_mul]
          _ ≤ s ^ (-(n : ℝ)) * K₂ := mul_le_mul_of_nonneg_left hle2 (Real.rpow_nonneg hs_pos.le _)
          _ ≤ (max K₁ K₂ + 1) * s ^ (-(n : ℝ)) := by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right
                (le_trans (le_max_right K₁ K₂) (by linarith)) (Real.rpow_nonneg hs_pos.le _)

end Papers.arxiv_2206_09095
