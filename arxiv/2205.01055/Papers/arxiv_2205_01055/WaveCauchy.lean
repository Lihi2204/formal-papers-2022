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

public import Papers.arxiv_2205_01055.WaveLocalContraction

import PaperLib.Analysis.Wave.Duhamel1D
import Mathlib.Topology.Sets.Opens
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Local Mild $W^{1,\infty} \times L^\infty$ Existence and $BUC^1 \times BUC$ Continuity

Local-in-time mild $W^{1,\infty} \times L^\infty$ existence on $[0, T) \times \mathbb{R}$ for
$C_b^1 \times C_b$ data (`exists_isNormalizedMildWaveSolOn_slab`,
`exists_isMildCosmologicalWaveSolBefore_normalized`, `exists_isMildCosmologicalWaveSolBefore`),
and strong $C([0, t_0], W^{1,\infty} \times L^\infty)$ continuity for $BUC^1 \times BUC$ data in
both the normalized (`continuousOn_w1p_lp_of_buc`) and general $(\alpha \in \mathbb{R}, \beta > 0)$
(`continuousOn_w1p_lp_of_buc_general`) settings (`main.tex`,
Section 1 lines 308–311 and Appendix B lines 743–747).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01055

open Filter Function MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace intervalIntegral
open scoped BoundedContinuousFunction NNReal Topology

/-! ### 1. Local-in-Time Mild $W^{1,\infty} \times L^\infty$ Existence -/

section LocalMildExistence

/-- Local-in-time normalized mild solution on a forward slab `[0, t₀) × ℝ` for any
nonlinearity parameter `α : ℝ` and $C_b^1 \times C_b$ data, with uniform bound on `v`. -/
theorem exists_isNormalizedMildWaveSolOn_slab (α : ℝ) {A B : ℝ}
    {f f' g : ℝ → ℝ} (hf_deriv : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') (hg : Continuous g)
    (hf'b : ∀ x, |f' x| ≤ A) (hgb : ∀ x, |g x| ≤ B) :
    ∃ t₀ > 0, ∃ u v : ℝ → ℝ → ℝ,
      IsNormalizedMildWaveSolOn α (Ico 0 t₀ ×ˢ univ) f g u v ∧
        ∃ R ≥ 0, ∀ t ∈ Ico 0 t₀, ∀ x, |v t x| ≤ R := by
  by_cases hα : α = 0
  · subst hα
    refine ⟨1, zero_lt_one, dAlembert f g, linVel f' g, ⟨prod_mono Ico_subset_Ici_self Subset.rfl,
      fun ⟨t, _⟩ ⟨ht, _⟩ ⟨_, _⟩ ⟨hs0, hst, _⟩ ↦ ⟨⟨hs0, hst.trans_lt ht.2⟩, trivial⟩,
      fun _ _ ↦ (continuous_linVel hf' hg).continuousOn, fun _ _ ↦ by simp,
      fun t a b _ _ ↦ ?_⟩, max 0 (A + B), le_max_left _ _,
      fun t _ x ↦ (abs_linVel_le hf'b hgb t x).trans (le_max_right _ _)⟩
    have hdx : ∀ y, HasDerivAt (dAlembert f g t) (linVel f' g t y) y := fun y ↦ by
      refine (hasDerivAt_dAlembert_space (fun z ↦ (hf_deriv z).differentiableAt)
        hg t y).congr_deriv ?_
      simp only [smul_eq_mul, linVel_apply, (hf_deriv _).deriv]; ring
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hdx y)
      (((continuous_linVel hf' hg).comp (continuous_const.prodMk
        continuous_id)).intervalIntegrable a b)).symm
  · set R₁ : ℝ := max 1 (2 * (|α| * A + |α| * B))
    have hR₁ : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hAB₁ : |α| * A + |α| * B ≤ R₁ / 2 := by linarith [le_max_right 1 (2 * (|α| * A + |α| * B))]
    let f₁ : ℝ → ℝ := fun z ↦ α * f z; let f₁' : ℝ → ℝ := fun z ↦ α * f' z
    let g₁ : ℝ → ℝ := fun z ↦ α * g z
    have hfd : ∀ x, HasDerivAt f₁ (f₁' x) x := fun x ↦ (hf_deriv x).const_mul α
    have hf₁' : Continuous f₁' := continuous_const.mul hf'
    have hg₁ : Continuous g₁ := continuous_const.mul hg
    have hfb₁ : ∀ x, |f₁' x| ≤ |α| * A := fun x ↦ by
      dsimp [f₁']; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf'b x) (abs_nonneg α)
    have hgb₁ : ∀ x, |g₁ x| ≤ |α| * B := fun x ↦ by
      dsimp [g₁]; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hgb x) (abs_nonneg α)
    rcases local_sol_derivs_and_mild hR₁ hAB₁ hfd hf₁' hg₁ hfb₁ hgb₁ with
      ⟨⟨_, _, hcont₁, hduh₁, hftc₁⟩, _, hbd₁, _, _, _⟩
    set t₀ : ℝ := 1 / (8 * R₁)
    let v₁ := slabExt (by positivity : 0 ≤ t₀) (fixedVel hR₁ hAB₁ hf₁' hg₁ hfb₁ hgb₁)
    let u₁ : ℝ → ℝ → ℝ := fun t x ↦ dAlembert f₁ g₁ t x +
      (1 / 2) * ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), (v₁ s y) ^ 2
    refine ⟨t₀, by dsimp [t₀]; positivity, fun t x ↦ u₁ t x / α, fun t x ↦ v₁ t x / α,
      ⟨prod_mono Ico_subset_Ici_self Subset.rfl,
      fun ⟨t, _⟩ ⟨ht, _⟩ ⟨_, _⟩ ⟨hs0, hst, _⟩ ↦ ⟨⟨hs0, hst.trans_lt ht.2⟩, trivial⟩,
      fun p hp ↦ (hcont₁ p hp).div_const α, ?_, ?_⟩, R₁ / |α|, by positivity, fun t ht x ↦ ?_⟩
    · rintro ⟨t, x⟩ hp; have hd := hduh₁ (t, x) hp; dsimp only at hd
      dsimp only [u₁, v₁]; rw [hd, dAlembert_def, dAlembert_def]
      have hg_ch : ∫ y in (x - t)..(x + t), g₁ y = α * ∫ y in (x - t)..(x + t), g y := by
        dsimp [g₁]; rw [intervalIntegral.integral_const_mul]
      have hnl_ch : (∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), (v₁ s y) ^ 2) =
          α ^ 2 * ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), (v₁ s y / α) ^ 2 := by
        have h1 : ∀ s, (∫ y in (x - t + s)..(x + t - s), (v₁ s y) ^ 2) =
            α ^ 2 * ∫ y in (x - t + s)..(x + t - s), (v₁ s y / α) ^ 2 := fun s ↦ by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun y _ ↦ by field_simp
        simp_rw [h1, intervalIntegral.integral_const_mul]
      dsimp [f₁]; rw [hg_ch, hnl_ch]; field_simp; ring
    · intro t a b hab hsub; dsimp only; rw [← sub_div, hftc₁ t a b hab hsub,
      intervalIntegral.integral_div]
    · rw [abs_div]
      exact div_le_div_of_nonneg_right (hbd₁ t (Ico_subset_Icc_self ht) x).1 (abs_nonneg α)

/-- Normalized ($u_{tt} - u_{xx} = u_x^2$) local-in-time mild $W^{1,\infty} \times L^\infty$
existence for $C_b^1 \times C_b$ Cauchy data. -/
theorem exists_isMildCosmologicalWaveSolBefore_normalized {A₀ A₁ B : ℝ}
    {f f' g : ℝ → ℝ} (hf_deriv : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') (hg : Continuous g)
    (hfb : ∀ x, |f x| ≤ A₀) (hf'b : ∀ x, |f' x| ≤ A₁) (hgb : ∀ x, |g x| ≤ B) :
    ∃ T > 0, ∃ u : ℝ → ℝ → ℝ, IsMildCosmologicalWaveSolBefore 1 1 T f g u := by
  set R : ℝ := max 1 (2 * (A₁ + B))
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hAB : A₁ + B ≤ R / 2 := by linarith [le_max_right 1 (2 * (A₁ + B))]
  set t₀ : ℝ := 1 / (8 * R)
  have ht₀ : 0 < t₀ := by dsimp [t₀]; positivity
  rcases local_sol_derivs_and_mild hR hAB hf_deriv hf' hg hf'b hgb with
    ⟨⟨_, _, _, hduh, hftc_x⟩, hvt_cont, hbd, _, _, hftc_t⟩
  let v := slabExt ht₀.le (fixedVel hR hAB hf' hg hf'b hgb)
  let u : ℝ → ℝ → ℝ := fun t x ↦ dAlembert f g t x +
    (1 / 2) * ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), (v s y) ^ 2
  set M : ℝ := max (A₀ + t₀ * B + 2⁻¹ * t₀ ^ 2 * R ^ 2) (max R (A₁ + B + t₀ * R ^ 2))
  refine ⟨t₀, ht₀, u,
    isMildBefore_of_data ht₀ zero_lt_one (continuous_slabExt ht₀.le _).continuousOn
    (hvt_cont.mono (prod_mono (Ico_subset_Ico_right (by linarith)) Subset.rfl))
    (fun T' hT' ↦ ⟨M, fun t ht y ↦ ?_⟩) (fun t ht y ↦ ?_)
    (fun t ht a b hab ↦ hftc_x t a b hab fun p hp ↦ ⟨hp.1 ▸ ht, trivial⟩)
    (fun t ht ↦ hftc_t t (Ico_subset_Icc_self ht))⟩
  · have ht' : t ∈ Icc 0 t₀ := ⟨ht.1, ht.2.trans hT'.2.le⟩
    have hda : |dAlembert f g t y| ≤ A₀ + t₀ * B := by
      have h1 := norm_dAlembert_le (f := f) (g := g) (t := t) (x := y)
        (fun z _ ↦ by simpa [Real.norm_eq_abs] using hfb z)
        (fun z _ ↦ by simpa [Real.norm_eq_abs] using hgb z)
      rw [Real.norm_eq_abs, abs_of_nonneg ht.1] at h1
      linarith [mul_le_mul_of_nonneg_right ht'.2 ((abs_nonneg _).trans (hgb 0))]
    have hdu : |PDE.waveDuhamel1D (fun s z ↦ (v s z) ^ 2) t y| ≤ 2⁻¹ * t₀ ^ 2 * R ^ 2 := by
      have h1 : ‖PDE.waveDuhamel1D (fun s z ↦ (v s z) ^ 2) t y‖ ≤ 2⁻¹ * t ^ 2 * R ^ 2 :=
        PDE.norm_waveDuhamel1D_le fun s hs z _ ↦ by
          rw [uIcc_of_le ht.1] at hs; rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbd s ⟨hs.1, hs.2.trans ht'.2⟩ z).1 2
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht'.2 2) (by norm_num)) (sq_nonneg R))
    have hu_eq : u t y = dAlembert f g t y + PDE.waveDuhamel1D (fun s z ↦ (v s z) ^ 2) t y := by
      dsimp [u]; rw [PDE.waveDuhamel1D_def, smul_eq_mul]
      simp_rw [show ∀ s, y - (t - s) = y - t + s by intro s; ring,
        show ∀ s, y + (t - s) = y + t - s by intro s; ring]; norm_num
    exact ⟨((hu_eq ▸ (abs_add_le _ _).trans (add_le_add hda hdu)).trans (le_max_left _ _)),
      (hbd t ht' y).1.trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hbd t ht' y).2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · have hd := hduh (t, y) ⟨ht, trivial⟩; dsimp [u] at hd ⊢
    rw [hd, dAlembert_def, Real.sqrt_one]; simp only [smul_eq_mul, one_mul, mul_one,
      show ∀ s, y - (t - s) = y - t + s by intro s; ring,
      show ∀ s, y + (t - s) = y + t - s by intro s; ring]; ring

private lemma zeroAlpha_mild_data {β A₀ A₁ B : ℝ} (hβ : 0 < β)
    {f f' g : ℝ → ℝ} (hf_deriv : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') (hg : Continuous g)
    (hfb : ∀ x, |f x| ≤ A₀) (hf'b : ∀ x, |f' x| ≤ A₁) (hgb : ∀ x, |g x| ≤ B) :
    let sβ := Real.sqrt β
    let u : ℝ → ℝ → ℝ := fun t y ↦
      dAlembert (fun x ↦ f (sβ * x)) (fun x ↦ g (sβ * x)) t (y / sβ)
    let vx : ℝ → ℝ → ℝ := fun t y ↦ (1 / 2) * (f' (y + sβ * t) + f' (y - sβ * t)) +
      (1 / (2 * sβ)) * (g (y + sβ * t) - g (y - sβ * t))
    let vt : ℝ → ℝ → ℝ := fun t y ↦ (sβ / 2) * (f' (y + sβ * t) - f' (y - sβ * t)) +
      (1 / 2) * (g (y + sβ * t) + g (y - sβ * t))
    let M : ℝ := max (A₀ + B) (max (A₁ + B / sβ) (sβ * A₁ + B))
    0 ≤ M ∧ IsMildCosmologicalWaveSolBefore 0 β 1 f g u ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Continuous (u t) ∧ Continuous (vx t) ∧ Continuous (vt t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y, |u t y| ≤ M ∧ |vx t y| ≤ M ∧ |vt t y| ≤ M) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ a b : ℝ, a ≤ b → u t b - u t a = ∫ y in a..b, vx t y) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y, u t y - u 0 y = ∫ s in (0 : ℝ)..t, vt s y) := by
  intro sβ u vx vt M
  have hs_pos : 0 < sβ := Real.sqrt_pos.2 hβ
  have hs : sβ ≠ 0 := hs_pos.ne'
  let fs : ℝ → ℝ := fun x ↦ f (sβ * x); let gs : ℝ → ℝ := fun x ↦ g (sβ * x)
  have hfs : ∀ z, HasDerivAt fs (sβ * f' (sβ * z)) z := fun z ↦
    ((hf_deriv (sβ * z)).comp z ((hasDerivAt_id z).const_mul sβ)).congr_deriv (by ring)
  have hgs : Continuous gs := hg.comp (continuous_const.mul continuous_id)
  have hplus : Continuous (fun p : ℝ × ℝ ↦ p.2 + sβ * p.1) :=
    continuous_snd.add (continuous_const.mul continuous_fst)
  have hminus : Continuous (fun p : ℝ × ℝ ↦ p.2 - sβ * p.1) :=
    continuous_snd.sub (continuous_const.mul continuous_fst)
  have hvx_c : Continuous (uncurry vx) := (continuous_const.mul
    ((hf'.comp hplus).add (hf'.comp hminus))).add
    (continuous_const.mul ((hg.comp hplus).sub (hg.comp hminus)))
  have hvt_c : Continuous (uncurry vt) := (continuous_const.mul
    ((hf'.comp hplus).sub (hf'.comp hminus))).add
    (continuous_const.mul ((hg.comp hplus).add (hg.comp hminus)))
  have hdx : ∀ t y, HasDerivAt (u t) (vx t y) y := fun t y ↦ by
    refine ((hasDerivAt_dAlembert_space (fun z ↦ (hfs z).differentiableAt)
      hgs t (y / sβ)).comp y ((hasDerivAt_id y).div_const sβ)).congr_deriv ?_
    simp only [(hfs _).deriv, gs, smul_eq_mul, vx, show sβ * (y / sβ + t) =
      y + sβ * t by field_simp,
      show sβ * (y / sβ - t) = y - sβ * t by field_simp]; field_simp; ring
  have hdt : ∀ t y, HasDerivAt (fun r ↦ u r y) (vt t y) t := fun t y ↦ by
    refine (hasDerivAt_dAlembert_time (fun z ↦ (hfs z).differentiableAt)
      hgs t (y / sβ)).congr_deriv ?_
    simp only [(hfs _).deriv, gs, smul_eq_mul, vt, show sβ * (y / sβ + t) =
      y + sβ * t by field_simp,
      show sβ * (y / sβ - t) = y - sβ * t by field_simp]; ring
  have hB : 0 ≤ B := (abs_nonneg _).trans (hgb 0)
  have hA₀ : 0 ≤ A₀ := (abs_nonneg _).trans (hfb 0)
  have hM_nn : 0 ≤ M := (add_nonneg hA₀ hB).trans (le_max_left _ _)
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, |u t y| ≤ M ∧ |vx t y| ≤ M ∧ |vt t y| ≤ M := fun t ht y ↦ by
    have hu_b : |u t y| ≤ A₀ + B := by
      have h1 := norm_dAlembert_le (f := fs) (g := gs) (t := t) (x := y / sβ)
        (fun z _ ↦ by simpa [Real.norm_eq_abs, fs] using hfb _)
        (fun z _ ↦ by simpa [Real.norm_eq_abs, gs] using hgb _)
      rw [Real.norm_eq_abs, abs_of_nonneg ht.1] at h1
      linarith [mul_le_mul_of_nonneg_right ht.2 hB]
    have hvx_b : |vx t y| ≤ A₁ + B / sβ := by
      have hf2 : |f' (y + sβ * t) + f' (y - sβ * t)| ≤ 2 * A₁ := by
        linarith [abs_add_le (f' (y + sβ * t)) (f' (y - sβ * t)), hf'b (y + sβ * t),
          hf'b (y - sβ * t)]
      have hg2 : |g (y + sβ * t) - g (y - sβ * t)| ≤ 2 * B := by
        linarith [abs_sub (g (y + sβ * t)) (g (y - sβ * t)), hgb (y + sβ * t), hgb (y - sβ * t)]
      have h1 : |vx t y| ≤ (1 / 2) * |f' (y + sβ * t) + f' (y - sβ * t)| +
          (1 / (2 * sβ)) * |g (y + sβ * t) - g (y - sβ * t)| := by
        dsimp [vx]; refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_pos (div_pos one_pos (mul_pos two_pos hs_pos))]
      have hc' : (1 / (2 * sβ)) * |g (y + sβ * t) - g (y - sβ * t)| ≤ B / sβ := by
        rw [one_div, inv_mul_eq_div, div_le_div_iff₀ (mul_pos two_pos hs_pos) hs_pos]
        nlinarith [hs_pos]
      linarith
    have hvt_b : |vt t y| ≤ sβ * A₁ + B := by
      have hf2 : |f' (y + sβ * t) - f' (y - sβ * t)| ≤ 2 * A₁ := by
        linarith [abs_sub (f' (y + sβ * t)) (f' (y - sβ * t)), hf'b (y + sβ * t),
          hf'b (y - sβ * t)]
      have hg2 : |g (y + sβ * t) + g (y - sβ * t)| ≤ 2 * B := by
        linarith [abs_add_le (g (y + sβ * t)) (g (y - sβ * t)), hgb (y + sβ * t),
          hgb (y - sβ * t)]
      have h1 : |vt t y| ≤ (sβ / 2) * |f' (y + sβ * t) - f' (y - sβ * t)| +
          (1 / 2) * |g (y + sβ * t) + g (y - sβ * t)| := by
        dsimp [vt]; refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_pos (half_pos hs_pos),
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      nlinarith [hs_pos]
    exact ⟨hu_b.trans (le_max_left _ _), hvx_b.trans ((le_max_left _ _).trans (le_max_right _ _)),
      hvt_b.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hftc_x : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b : ℝ, a ≤ b → u t b - u t a = ∫ y in a..b, vx t y :=
    fun t _ a b _ ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hdx t y)
      ((hvx_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)).symm
  have hftc_t : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, u t y - u 0 y = ∫ s in (0 : ℝ)..t, vt s y :=
    fun t _ y ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hdt s y)
      ((hvt_c.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 t)).symm
  have hmild : IsMildCosmologicalWaveSolBefore 0 β 1 f g u := by
    refine isMildBefore_of_data zero_lt_one hβ hvx_c.continuousOn hvt_c.continuousOn
      (fun T' hT' ↦ ⟨M, fun t ht y ↦ hbd t ⟨ht.1, ht.2.trans hT'.2.le⟩ y⟩) (fun t _ y ↦ ?_)
      (fun t ht ↦ hftc_x t (Ico_subset_Icc_self ht))
      (fun t ht ↦ hftc_t t (Ico_subset_Icc_self ht))
    dsimp [u]; rw [dAlembert_def, smul_eq_mul]
    have h1 := intervalIntegral.integral_comp_mul_left g hs (a := y / sβ - t) (b := y / sβ + t)
    rw [smul_eq_mul, show sβ * (y / sβ - t) = y - sβ * t by field_simp,
      show sβ * (y / sβ + t) = y + sβ * t by field_simp] at h1
    dsimp [fs, gs]; rw [show sβ * (y / sβ + t) = y + sβ * t by field_simp,
      show sβ * (y / sβ - t) = y - sβ * t by field_simp, h1]
    change _ = (1 / 2) * (f (y + sβ * t) + f (y - sβ * t)) +
      (1 / (2 * sβ)) * (∫ z in (y - sβ * t)..(y + sβ * t), g z) + _
    rw [zero_div, zero_mul, add_zero, show sβ⁻¹ = 1 / sβ from inv_eq_one_div sβ]; ring
  refine ⟨hM_nn, hmild, fun t _ ↦ ⟨continuous_iff_continuousAt.2 fun y ↦ (hdx t y).continuousAt,
    hvx_c.comp (continuous_const.prodMk continuous_id),
    hvt_c.comp (continuous_const.prodMk continuous_id)⟩, hbd, hftc_x, hftc_t⟩

private lemma isMildBefore_unscale {α β t₀ : ℝ} (hα : α ≠ 0) (hβ : 0 < β) (ht₀ : 0 < t₀)
    {f g : ℝ → ℝ} {u₁ vx₁ vt₁ : ℝ → ℝ → ℝ}
    (hvx₁ : ContinuousOn (uncurry vx₁) (Ico 0 t₀ ×ˢ univ))
    (hvt₁ : ContinuousOn (uncurry vt₁) (Ico 0 t₀ ×ˢ univ))
    (hbdd₁ : ∀ T' ∈ Ioo 0 t₀, ∃ M₁ : ℝ, ∀ t ∈ Icc 0 T', ∀ y : ℝ,
      |u₁ t y| ≤ M₁ ∧ |vx₁ t y| ≤ M₁ ∧ |vt₁ t y| ≤ M₁)
    (hduh₁ : ∀ t ∈ Ico 0 t₀, ∀ y : ℝ,
      u₁ t y = dAlembert (fun x ↦ (α / β) * f (Real.sqrt β * x))
          (fun x ↦ (α / β) * g (Real.sqrt β * x)) t y +
        (1 / 2) * ∫ s in (0 : ℝ)..t, ∫ z in (y - (t - s))..(y + (t - s)), (vx₁ s z) ^ 2)
    (hftc_x₁ : ∀ t ∈ Ico 0 t₀, ∀ a b : ℝ, a ≤ b → u₁ t b - u₁ t a = ∫ y in a..b, vx₁ t y)
    (hftc_t₁ : ∀ t ∈ Ico 0 t₀, ∀ y : ℝ, u₁ t y - u₁ 0 y = ∫ s in (0 : ℝ)..t, vt₁ s y) :
    IsMildCosmologicalWaveSolBefore α β t₀ f g (unscaleNormalizedWave α β u₁) := by
  have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have hs : Real.sqrt β ≠ 0 := hs_pos.ne'
  set sβ := Real.sqrt β
  have hsq : sβ ^ 2 = β := Real.sq_sqrt hβ.le
  let u := unscaleNormalizedWave α β u₁
  let vx : ℝ → ℝ → ℝ := fun t y ↦ (sβ / α) * vx₁ t (y / sβ)
  let vt : ℝ → ℝ → ℝ := fun t y ↦ (β / α) * vt₁ t (y / sβ)
  have hm_map : MapsTo (fun p : ℝ × ℝ ↦ (p.1, p.2 / sβ)) (Ico 0 t₀ ×ˢ univ) (Ico 0 t₀ ×ˢ univ) :=
    fun _ hp ↦ ⟨hp.1, trivial⟩
  refine isMildBefore_of_data (vx := vx) (vt := vt) ht₀ hβ
    (continuousOn_const.mul (hvx₁.comp (continuousOn_fst.prodMk
      (continuousOn_snd.div_const sβ)) hm_map))
    (continuousOn_const.mul (hvt₁.comp (continuousOn_fst.prodMk
      (continuousOn_snd.div_const sβ)) hm_map)) ?_ ?_ ?_ ?_
  · intro T' hT'; obtain ⟨M₁, hM₁⟩ := hbdd₁ T' hT'
    set C := max |β / α| |sβ / α|; have hC : 0 ≤ C := le_trans (abs_nonneg _) (le_max_left _ _)
    refine ⟨C * M₁, fun t ht y ↦ ?_⟩; have h1 := hM₁ t ht (y / sβ)
    exact ⟨(by rw [unscaleNormalizedWave_apply, abs_mul]
               exact mul_le_mul (le_max_left _ _) h1.1 (abs_nonneg _) hC),
      (by dsimp [vx]; rw [abs_mul]; exact mul_le_mul (le_max_right _ _) h1.2.1 (abs_nonneg _) hC),
      (by dsimp [vt]; rw [abs_mul]; exact mul_le_mul (le_max_left _ _) h1.2.2 (abs_nonneg _) hC)⟩
  · intro t ht y
    rw [unscaleNormalizedWave_apply, hduh₁ t ht (y / sβ), dAlembert_def]
    simp only [smul_eq_mul, one_div]
    have hg_ch : ∫ z in (y / sβ - t)..(y / sβ + t), (α / β) * g (Real.sqrt β * z) =
        (α / (β * sβ)) * ∫ z in (y - sβ * t)..(y + sβ * t), g z := by
      have h1 := intervalIntegral.integral_comp_mul_left g hs (a := y / sβ - t) (b := y / sβ + t)
      rw [smul_eq_mul, show sβ * (y / sβ - t) = y - sβ * t by field_simp,
        show sβ * (y / sβ + t) = y + sβ * t by field_simp] at h1
      change ∫ z in (y / sβ - t)..(y / sβ + t), (α / β) * g (sβ * z) = _
      rw [intervalIntegral.integral_const_mul, h1]
      ring
    have hnl_ch : (∫ s in (0 : ℝ)..t, ∫ z in (y / sβ - (t - s))..(y / sβ + (t - s)),
        (vx₁ s z) ^ 2) = (α ^ 2 / (β * sβ)) * ∫ s in (0 : ℝ)..t,
          ∫ z in (y - sβ * (t - s))..(y + sβ * (t - s)), (vx s z) ^ 2 := by
      have h1 : ∀ s, (∫ z in (y / sβ - (t - s))..(y / sβ + (t - s)), (vx₁ s z) ^ 2) =
          (α ^ 2 / (β * sβ)) *
            ∫ z in (y - sβ * (t - s))..(y + sβ * (t - s)), (vx s z) ^ 2 := fun s ↦ by
        have hch := intervalIntegral.integral_comp_div (fun z ↦ (vx₁ s z) ^ 2) hs
          (a := y - sβ * (t - s)) (b := y + sβ * (t - s))
        have h2 : (∫ z in (y - sβ * (t - s))..(y + sβ * (t - s)), (vx₁ s (z / sβ)) ^ 2) =
            (α ^ 2 / β) * ∫ z in (y - sβ * (t - s))..(y + sβ * (t - s)), (vx s z) ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun z _ ↦ by
            dsimp [vx]; field_simp; rw [← hsq]; ring
        rw [smul_eq_mul, show (y - sβ * (t - s)) / sβ = y / sβ - (t - s) by field_simp,
          show (y + sβ * (t - s)) / sβ = y / sβ + (t - s) by field_simp, h2] at hch
        apply mul_left_cancel₀ hs; rw [← hch]; field_simp
      simp_rw [h1, intervalIntegral.integral_const_mul]
    rw [hg_ch, hnl_ch,
      show Real.sqrt β * (y / sβ + t) = y + sβ * t by dsimp only [sβ]; field_simp,
      show Real.sqrt β * (y / sβ - t) = y - sβ * t by dsimp only [sβ]; field_simp]
    have hβ_ne : β ≠ 0 := hβ.ne'
    have h_alg : ∀ A₁ A₂ I₁ I₂ : ℝ,
        (β / α) * (2⁻¹ * ((α / β) * A₁ + (α / β) * A₂) + 2⁻¹ * ((α / (β * sβ)) * I₁) +
          2⁻¹ * ((α ^ 2 / (β * sβ)) * I₂)) =
        2⁻¹ * (A₁ + A₂) + (2 * sβ)⁻¹ * I₁ + α / (2 * sβ) * I₂ := fun A₁ A₂ I₁ I₂ ↦ by field_simp
    simpa only [sβ] using h_alg _ _ _ _
  · intro t ht a b hab
    have hch := intervalIntegral.integral_comp_div (vx₁ t) hs (a := a) (b := b)
    rw [smul_eq_mul] at hch
    have hch' : ∫ y in a / sβ..b / sβ, vx₁ t y = sβ⁻¹ * ∫ y in a..b, vx₁ t (y / sβ) := by
      rw [hch]; field_simp
    rw [unscaleNormalizedWave_apply, unscaleNormalizedWave_apply, ← mul_sub,
      hftc_x₁ t ht (a / sβ) (b / sβ) (div_le_div_of_nonneg_right hab hs_pos.le), hch',
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ by dsimp [vx]; field_simp; rw [← hsq]
  · intro t ht y; rw [unscaleNormalizedWave_apply, unscaleNormalizedWave_apply,
      ← mul_sub, hftc_t₁ t ht (y / sβ), intervalIntegral.integral_const_mul]

/-- General $(\alpha \in \mathbb{R}, \beta > 0)$ local-in-time mild $W^{1,\infty} \times L^\infty$
existence for $C_b^1 \times C_b$ Cauchy data. -/
theorem exists_isMildCosmologicalWaveSolBefore (α : ℝ) {β A₀ A₁ B : ℝ} (hβ : 0 < β)
    {f f' g : ℝ → ℝ} (hf_deriv : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') (hg : Continuous g)
    (hfb : ∀ x, |f x| ≤ A₀) (hf'b : ∀ x, |f' x| ≤ A₁) (hgb : ∀ x, |g x| ≤ B) :
    ∃ T > 0, ∃ u : ℝ → ℝ → ℝ, IsMildCosmologicalWaveSolBefore α β T f g u := by
  by_cases hα : α = 0
  · subst hα
    exact ⟨1, zero_lt_one, _, (zeroAlpha_mild_data hβ hf_deriv hf' hg hfb hf'b hgb).2.1⟩
  · have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
    set sβ := Real.sqrt β
    have hsq : sβ ^ 2 = β := Real.sq_sqrt hβ.le
    let f₁ : ℝ → ℝ := fun x ↦ (α / β) * f (sβ * x)
    let f₁' : ℝ → ℝ := fun x ↦ (α / sβ) * f' (sβ * x)
    let g₁ : ℝ → ℝ := fun x ↦ (α / β) * g (sβ * x)
    have hfd₁ : ∀ x, HasDerivAt f₁ (f₁' x) x := fun x ↦ by
      refine (((hf_deriv (sβ * x)).comp x ((hasDerivAt_id x).const_mul sβ)).const_mul
        (α / β)).congr_deriv ?_
      dsimp [f₁']; field_simp [hs_pos.ne']; rw [hsq]
    have hf₁' : Continuous f₁' :=
      continuous_const.mul (hf'.comp (continuous_const.mul continuous_id))
    have hg₁ : Continuous g₁ :=
      continuous_const.mul (hg.comp (continuous_const.mul continuous_id))
    have hfb₁ : ∀ x, |f₁ x| ≤ |α / β| * A₀ := fun x ↦ by
      dsimp [f₁]; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hfb _) (abs_nonneg _)
    have hf'b₁ : ∀ x, |f₁' x| ≤ |α / sβ| * A₁ := fun x ↦ by
      dsimp [f₁']; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf'b _) (abs_nonneg _)
    have hgb₁ : ∀ x, |g₁ x| ≤ |α / β| * B := fun x ↦ by
      dsimp [g₁]; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hgb _) (abs_nonneg _)
    obtain ⟨T, hT, u₁, _, _, vx₁, vt₁, hvx₁, hvt₁, hbdd₁, _, _, hduh₁, hftc_x₁, hftc_t₁⟩ :=
      exists_isMildCosmologicalWaveSolBefore_normalized hfd₁ hf₁' hg₁ hfb₁ hf'b₁ hgb₁
    refine ⟨T, hT, unscaleNormalizedWave α β u₁,
      isMildBefore_unscale hα hβ hT hvx₁ hvt₁ hbdd₁ (fun t ht y ↦ ?_) hftc_x₁ hftc_t₁⟩
    have h1 := hduh₁ t ht y
    dsimp only [f₁, g₁, sβ] at h1
    rw [h1, dAlembert_def]
    simp only [Real.sqrt_one, one_mul, mul_one, smul_eq_mul, one_div]

end LocalMildExistence

/-! ### 2. Strong $C([0, t_0], W^{1,\infty} \times L^\infty)$ Continuity for $BUC^1 \times BUC$ -/

section BUCContinuity

private lemma uniformContinuous_duhKernel {t₀ R c : ℝ} (ht₀ : 0 < t₀) (hR : 0 ≤ R)
    (v : (↥(Icc 0 t₀) × ℝ) →ᵇ ℝ) (hv_uc : UniformContinuous v) (hv_bd : ‖v‖ ≤ R) :
    UniformContinuous (fun p : ↥(Icc 0 t₀) × ℝ ↦
      ∫ s in (0 : ℝ)..p.1.1, (slabExt ht₀.le v s (p.2 + c * (p.1.1 - s))) ^ 2) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  set ε₁ : ℝ := ε / (2 * (R ^ 2 + 1))
  set ε₂ : ℝ := ε / (2 * (2 * R * t₀ + 1))
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuous_iff.1 hv_uc ε₂ (by positivity)
  refine ⟨min ε₁ (δ₀ / (|c| + 2)), lt_min (by positivity) (by positivity), ?_⟩
  rintro ⟨⟨t₁, ht₁⟩, x₁⟩ ⟨⟨t₂, ht₂⟩, x₂⟩ hp
  have hdt : |t₁ - t₂| < min ε₁ (δ₀ / (|c| + 2)) :=
    (le_max_left (dist (⟨t₁, ht₁⟩ : ↥(Icc 0 t₀)) ⟨t₂, ht₂⟩) (dist x₁ x₂)).trans_lt hp
  have hdx : |x₁ - x₂| < min ε₁ (δ₀ / (|c| + 2)) :=
    (le_max_right (dist (⟨t₁, ht₁⟩ : ↥(Icc 0 t₀)) ⟨t₂, ht₂⟩) (dist x₁ x₂)).trans_lt hp
  let F₁ : ℝ → ℝ := fun s ↦ (slabExt ht₀.le v s (x₁ + c * (t₁ - s))) ^ 2
  let F₂ : ℝ → ℝ := fun s ↦ (slabExt ht₀.le v s (x₂ + c * (t₂ - s))) ^ 2
  have hF₁c : Continuous F₁ :=
    ((continuous_slabExt ht₀.le v).comp (continuous_id.prodMk (continuous_const.add
      (continuous_const.mul (continuous_const.sub continuous_id))))).pow 2
  have hF₂c : Continuous F₂ :=
    ((continuous_slabExt ht₀.le v).comp (continuous_id.prodMk (continuous_const.add
      (continuous_const.mul (continuous_const.sub continuous_id))))).pow 2
  have hsplit : (∫ s in (0 : ℝ)..t₁, F₁ s) - ∫ s in (0 : ℝ)..t₂, F₂ s =
      (∫ s in (0 : ℝ)..t₁, (F₁ s - F₂ s)) + ∫ s in t₂..t₁, F₂ s := by
    have h1 := intervalIntegral.integral_sub (μ := volume) (hF₁c.intervalIntegrable 0 t₁)
      (hF₂c.intervalIntegrable 0 t₁)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hF₂c.intervalIntegrable 0 t₂) (hF₂c.intervalIntegrable t₂ t₁)
    linarith
  have h_main : ‖∫ s in (0 : ℝ)..t₁, (F₁ s - F₂ s)‖ < ε / 2 := by
    have hbd : ∀ s ∈ uIcc 0 t₁, ‖F₁ s - F₂ s‖ ≤ 2 * R * ε₂ := by
      intro s hs; rw [uIcc_of_le ht₁.1] at hs
      have hs₀ : s ∈ Icc 0 t₀ := ⟨hs.1, hs.2.trans ht₁.2⟩
      have hdist_pt : dist ((⟨s, hs₀⟩ : ↥(Icc 0 t₀)), x₁ + c * (t₁ - s))
          (⟨s, hs₀⟩, x₂ + c * (t₂ - s)) < δ₀ := by
        rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg), Real.dist_eq]
        have htri : |(x₁ + c * (t₁ - s)) - (x₂ + c * (t₂ - s))| ≤ |x₁ - x₂| + |c| * |t₁ - t₂| := by
          rw [show (x₁ + c * (t₁ - s)) - (x₂ + c * (t₂ - s)) = (x₁ - x₂) + c * (t₁ - t₂) by ring,
            ← abs_mul]; exact abs_add_le _ _
        have hδ : min ε₁ (δ₀ / (|c| + 2)) ≤ δ₀ / (|c| + 2) := min_le_right _ _
        have hc_pos : 0 < |c| + 2 := by positivity
        have h1 : |x₁ - x₂| < δ₀ / (|c| + 2) := hdx.trans_le hδ
        have h2 : |c| * |t₁ - t₂| ≤ |c| * (δ₀ / (|c| + 2)) :=
          mul_le_mul_of_nonneg_left (hdt.trans_le hδ).le (abs_nonneg c)
        calc |(x₁ + c * (t₁ - s)) - (x₂ + c * (t₂ - s))|
            ≤ |x₁ - x₂| + |c| * |t₁ - t₂| := htri
          _ < δ₀ / (|c| + 2) + |c| * (δ₀ / (|c| + 2)) := add_lt_add_of_lt_of_le h1 h2
          _ ≤ (|c| + 2) * (δ₀ / (|c| + 2)) := by
            have : (0 : ℝ) < δ₀ / (|c| + 2) := by positivity
            linarith
          _ = δ₀ := mul_div_cancel₀ _ hc_pos.ne'
      have hdv : |v (⟨s, hs₀⟩, x₁ + c * (t₁ - s)) - v (⟨s, hs₀⟩, x₂ + c * (t₂ - s))| ≤ ε₂ :=
        (Real.dist_eq _ _ ▸ huc hdist_pt).le
      have hsum : |v (⟨s, hs₀⟩, x₁ + c * (t₁ - s)) + v (⟨s, hs₀⟩, x₂ + c * (t₂ - s))| ≤ 2 * R := by
        have := abs_add_le (v (⟨s, hs₀⟩, x₁ + c * (t₁ - s))) (v (⟨s, hs₀⟩, x₂ + c * (t₂ - s)))
        have hv1 : |v (⟨s, hs₀⟩, x₁ + c * (t₁ - s))| ≤ R :=
          (Real.norm_eq_abs _ ▸ v.norm_coe_le_norm _).trans hv_bd
        have hv2 : |v (⟨s, hs₀⟩, x₂ + c * (t₂ - s))| ≤ R :=
          (Real.norm_eq_abs _ ▸ v.norm_coe_le_norm _).trans hv_bd
        linarith
      rw [Real.norm_eq_abs]; dsimp [F₁, F₂]
      rw [slabExt_eq ht₀.le v hs₀, slabExt_eq ht₀.le v hs₀, sq_sub_sq, abs_mul]
      exact mul_le_mul hsum hdv (abs_nonneg _) (by positivity)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
      hbd s (uIoc_subset_uIcc hs)
    rw [sub_zero, abs_of_nonneg ht₁.1] at hint
    have hmul : 2 * R * ε₂ * t₁ ≤ 2 * R * t₀ * ε₂ := by
      have : 0 ≤ 2 * R * ε₂ := by positivity
      calc 2 * R * ε₂ * t₁ ≤ 2 * R * ε₂ * t₀ := mul_le_mul_of_nonneg_left ht₁.2 this
        _ = 2 * R * t₀ * ε₂ := by ring
    have hlt : 2 * R * t₀ * ε₂ < ε / 2 := by
      dsimp [ε₂]; rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact hint.trans_lt (hmul.trans_lt hlt)
  have h_tail : ‖∫ s in t₂..t₁, F₂ s‖ < ε / 2 := by
    have hint : ‖∫ s in t₂..t₁, F₂ s‖ ≤ R ^ 2 * |t₁ - t₂| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ by
        rw [Real.norm_eq_abs]; dsimp [F₂]; rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_slabExt_le ht₀.le v s _).trans hv_bd) 2
    have hlt : R ^ 2 * |t₁ - t₂| < ε / 2 := by
      have h1 : |t₁ - t₂| < ε₁ := hdt.trans_le (min_le_left _ _)
      have h2 : R ^ 2 * |t₁ - t₂| ≤ (R ^ 2 + 1) * |t₁ - t₂| := by nlinarith [abs_nonneg (t₁ - t₂)]
      have h3 : (R ^ 2 + 1) * |t₁ - t₂| < (R ^ 2 + 1) * ε₁ :=
        mul_lt_mul_of_pos_left h1 (by positivity)
      have h4 : (R ^ 2 + 1) * ε₁ = ε / 2 := by dsimp [ε₁]; field_simp
      linarith
    exact hint.trans_lt hlt
  rw [Real.dist_eq, hsplit, ← Real.norm_eq_abs]
  exact (norm_add_le _ _).trans_lt (by linarith [h_main, h_tail])

private lemma continuousOn_mkW1p_mkLp_of_buc_data {t₀ M : ℝ} (ht₀ : 0 < t₀) (hM : 0 ≤ M)
    {u vx vt : ℝ → ℝ → ℝ}
    (huc : ∀ t ∈ Icc 0 t₀, Continuous (u t))
    (hvx_c : ∀ t ∈ Icc 0 t₀, Continuous (vx t))
    (hvt_c : ∀ t ∈ Icc 0 t₀, Continuous (vt t))
    (hu_bd : ∀ t ∈ Icc 0 t₀, ∀ x, |u t x| ≤ M)
    (hvx_bd : ∀ t ∈ Icc 0 t₀, ∀ x, |vx t x| ≤ M)
    (hvt_bd : ∀ t ∈ Icc 0 t₀, ∀ x, |vt t x| ≤ M)
    (hvx_uc : UniformContinuous (fun p : ↥(Icc 0 t₀) × ℝ ↦ vx p.1.1 p.2))
    (hvt_uc : UniformContinuous (fun p : ↥(Icc 0 t₀) × ℝ ↦ vt p.1.1 p.2))
    (hftc_x : ∀ t ∈ Icc 0 t₀, ∀ a b : ℝ, a ≤ b → u t b - u t a = ∫ y in a..b, vx t y)
    (hftc_t : ∀ t ∈ Icc 0 t₀, ∀ x, u t x - u 0 x = ∫ s in (0 : ℝ)..t, vt s x) :
    ∃ U : ℝ → TauCeti.W1p (volume : Measure ℝ) ⊤ ⊤,
      ∃ Ut : ℝ → Lp ℝ ⊤ (volume : Measure ℝ),
        (∀ t ∈ Icc 0 t₀, (W1p.value (U t) : ℝ → ℝ) =ᵐ[volume] u t ∧
          (W1p.gradient (U t) : ℝ → ℝ) =ᵐ[volume] vx t) ∧
        (∀ t ∈ Icc 0 t₀, (Ut t : ℝ → ℝ) =ᵐ[volume] vt t) ∧
        ContinuousOn U (Icc 0 t₀) ∧ ContinuousOn Ut (Icc 0 t₀) := by
  let U : ℝ → TauCeti.W1p (volume : Measure ℝ) ⊤ ⊤ := fun t ↦ if ht : t ∈ Icc 0 t₀ then
    mkW1p M (huc t ht) (hu_bd t ht) (hvx_c t ht) (hvx_bd t ht) (hftc_x t ht)
    else 0
  let Ut : ℝ → Lp ℝ ⊤ (volume : Measure ℝ) := fun t ↦ if ht : t ∈ Icc 0 t₀ then
    mkLp M (hvt_c t ht) (hvt_bd t ht)
    else 0
  have hU_cont : ContinuousOn U (Icc 0 t₀) := Metric.continuousOn_iff.2 fun t ht ε hε ↦ by
    obtain ⟨δ₁, hδ₁, huc₁⟩ := Metric.uniformContinuous_iff.1 hvx_uc (ε / 2) (by positivity)
    refine ⟨min δ₁ (ε / (2 * (M + 1))), lt_min hδ₁ (by positivity), fun s hs hst ↦ ?_⟩
    rw [dist_eq_norm]
    have hle := TauCeti.W1p.norm_le_norm_value_add_norm_gradient (U s - U t)
    have hval_ae : (W1p.value (U s - U t) : ℝ → ℝ) =ᵐ[volume.restrict (⊤ : Opens ℝ)]
        u s - u t := by
      have hsub := W1p.value_sub_ae (U s) (U t)
      have hUs : (W1p.value (U s) : ℝ → ℝ) =ᵐ[volume.restrict (⊤ : Opens ℝ)] u s := by
        dsimp [U]; rw [dite_eq_left hs, mkW1p_def]
        simpa [Opens.coe_top, Measure.restrict_univ] using
          TauCeti.W1p.value_ofRealLineW1Infty_ae _ _ _ _ _
      have hUt : (W1p.value (U t) : ℝ → ℝ) =ᵐ[volume.restrict (⊤ : Opens ℝ)] u t := by
        dsimp [U]; rw [dite_eq_left ht, mkW1p_def]
        simpa [Opens.coe_top, Measure.restrict_univ] using
          TauCeti.W1p.value_ofRealLineW1Infty_ae _ _ _ _ _
      exact hsub.trans (hUs.sub hUt)
    have hval_bd : ‖W1p.value (U s - U t)‖ < ε / 2 := by
      have h1 : ‖W1p.value (U s - U t)‖ ≤ M * |s - t| := by
        refine Lp.norm_top_le_of_ae_bound
          (mul_nonneg ((abs_nonneg _).trans (hu_bd 0 (left_mem_Icc.2 ht₀.le) 0)) (abs_nonneg _))
          ?_
        filter_upwards [hval_ae] with x hx
        rw [hx, Pi.sub_apply, Real.norm_eq_abs]
        have hvt_s : ContinuousOn (fun r ↦ vt r x) (Icc 0 t₀) := by
          rw [continuousOn_iff_continuous_domRestrict]
          exact hvt_uc.continuous.comp
            (continuous_id.prodMk (continuous_const : Continuous fun _ : ↥(Icc 0 t₀) ↦ x))
        have hsub_int : u s x - u t x = ∫ r in t..s, vt r x := by
          have hi₁ : IntervalIntegrable (fun r ↦ vt r x) volume 0 t :=
            (hvt_s.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
          have hi₂ : IntervalIntegrable (fun r ↦ vt r x) volume 0 s :=
            (hvt_s.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
          rw [← intervalIntegral.integral_interval_sub_left hi₂ hi₁, ← hftc_t s hs x,
            ← hftc_t t ht x]
          ring
        rw [hsub_int, ← Real.norm_eq_abs]
        exact (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun r hr ↦ by
          rw [Real.norm_eq_abs]
          exact hvt_bd r (uIcc_subset_Icc ht hs (uIoc_subset_uIcc hr)) x).trans_eq
          (by rw [mul_comm])
      have hlt : |s - t| < ε / (2 * (M + 1)) := hst.trans_le (min_le_right _ _)
      calc ‖W1p.value (U s - U t)‖ ≤ M * |s - t| := h1
        _ ≤ (M + 1) * |s - t| := by nlinarith [abs_nonneg (s - t)]
        _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left hlt (by positivity)
        _ = ε / 2 := by field_simp
    have hgrad_ae : (W1p.gradient (U s - U t) : ℝ → ℝ) =ᵐ[volume.restrict (⊤ : Opens ℝ)]
        vx s - vx t := by
      rw [W1p.gradient_sub]
      have hsub : (⇑(W1p.gradient (U s) - W1p.gradient (U t)) : ℝ → ℝ) =ᵐ[volume.restrict
          (⊤ : Opens ℝ)] (W1p.gradient (U s) : ℝ → ℝ) - (W1p.gradient (U t) : ℝ → ℝ) :=
        Lp.coeFn_sub (W1p.gradient (U s)) (W1p.gradient (U t))
      have hUs : (W1p.gradient (U s) : ℝ → ℝ) =ᵐ[volume.restrict (⊤ : Opens ℝ)] vx s := by
        dsimp [U]; rw [dite_eq_left hs, mkW1p_def]
        simpa [Opens.coe_top, Measure.restrict_univ] using
          TauCeti.W1p.gradient_ofRealLineW1Infty_ae _ _ _ _ _
      have hUt : (W1p.gradient (U t) : ℝ → ℝ) =ᵐ[volume.restrict (⊤ : Opens ℝ)] vx t := by
        dsimp [U]; rw [dite_eq_left ht, mkW1p_def]
        simpa [Opens.coe_top, Measure.restrict_univ] using
          TauCeti.W1p.gradient_ofRealLineW1Infty_ae _ _ _ _ _
      exact hsub.trans (hUs.sub hUt)
    have hgrad_bd : ‖W1p.gradient (U s - U t)‖ ≤ ε / 2 := by
      refine Lp.norm_top_le_of_ae_bound (by positivity) ?_
      filter_upwards [hgrad_ae] with x hx
      rw [hx, Pi.sub_apply, Real.norm_eq_abs]
      have hdist : dist ((⟨s, hs⟩ : ↥(Icc 0 t₀)), x) (⟨t, ht⟩, x) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hst.trans_le (min_le_left _ _)
      exact (Real.dist_eq _ _ ▸ huc₁ hdist).le
    linarith
  have hUt_cont : ContinuousOn Ut (Icc 0 t₀) := Metric.continuousOn_iff.2 fun t ht ε hε ↦ by
    obtain ⟨δ, hδ, huc_t⟩ := Metric.uniformContinuous_iff.1 hvt_uc (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub_ae : (⇑(Ut s - Ut t) : ℝ → ℝ) =ᵐ[volume] vt s - vt t := by
      have hUs : (Ut s : ℝ → ℝ) =ᵐ[volume] vt s := by
        dsimp [Ut]; rw [dite_eq_left hs, mkLp_def]; exact MemLp.coeFn_toLp _
      have hUt : (Ut t : ℝ → ℝ) =ᵐ[volume] vt t := by
        dsimp [Ut]; rw [dite_eq_left ht, mkLp_def]; exact MemLp.coeFn_toLp _
      exact (Lp.coeFn_sub (Ut s) (Ut t)).trans (hUs.sub hUt)
    refine (Lp.norm_top_le_of_ae_bound (by positivity) ?_).trans_lt (half_lt_self hε)
    filter_upwards [hsub_ae] with x hx
    rw [hx, Pi.sub_apply, Real.norm_eq_abs]
    have hdist : dist ((⟨s, hs⟩ : ↥(Icc 0 t₀)), x) (⟨t, ht⟩, x) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hst
    exact (Real.dist_eq _ _ ▸ huc_t hdist).le
  refine ⟨U, Ut, fun t ht ↦ ?_, fun t ht ↦ ?_, hU_cont, hUt_cont⟩
  · dsimp [U]; rw [dite_eq_left ht, mkW1p_def]
    exact ⟨TauCeti.W1p.value_ofRealLineW1Infty_ae _ _ _ _ _,
      TauCeti.W1p.gradient_ofRealLineW1Infty_ae _ _ _ _ _⟩
  · dsimp [Ut]; rw [dite_eq_left ht, mkLp_def]; exact MemLp.coeFn_toLp _

private lemma exists_normalized_buc_sol_data {A₀ A₁ B : ℝ}
    {f f' g : ℝ → ℝ} (hf_deriv : ∀ x, HasDerivAt f (f' x) x)
    (hf'_uc : UniformContinuous f') (hg_uc : UniformContinuous g)
    (hfb : ∀ x, |f x| ≤ A₀) (hf'b : ∀ x, |f' x| ≤ A₁) (hgb : ∀ x, |g x| ≤ B) :
    ∃ t₀ M : ℝ, 0 < t₀ ∧ 0 ≤ M ∧ ∃ u vx vt : ℝ → ℝ → ℝ,
      IsNormalizedMildWaveSolOn 1 (Ico 0 t₀ ×ˢ univ) f g u vx ∧
      (∀ t ∈ Icc 0 t₀, Continuous (u t)) ∧
      (∀ t ∈ Icc 0 t₀, Continuous (vx t)) ∧
      (∀ t ∈ Icc 0 t₀, Continuous (vt t)) ∧
      (∀ t ∈ Icc 0 t₀, ∀ x, |u t x| ≤ M) ∧
      (∀ t ∈ Icc 0 t₀, ∀ x, |vx t x| ≤ M) ∧
      (∀ t ∈ Icc 0 t₀, ∀ x, |vt t x| ≤ M) ∧
      UniformContinuous (fun p : ↥(Icc 0 t₀) × ℝ ↦ vx p.1.1 p.2) ∧
      UniformContinuous (fun p : ↥(Icc 0 t₀) × ℝ ↦ vt p.1.1 p.2) ∧
      (∀ t ∈ Icc 0 t₀, ∀ a b : ℝ, a ≤ b → u t b - u t a = ∫ y in a..b, vx t y) ∧
      (∀ t ∈ Icc 0 t₀, ∀ x, u t x - u 0 x = ∫ s in (0 : ℝ)..t, vt s x) ∧
      (∀ t ∈ Icc 0 t₀, ∀ x, HasDerivAt (u t) (vx t x) x) := by
  set R : ℝ := max 1 (2 * (A₁ + B))
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hAB : A₁ + B ≤ R / 2 := by linarith [le_max_right 1 (2 * (A₁ + B))]
  set t₀ : ℝ := 1 / (8 * R)
  have ht₀ : 0 < t₀ := by dsimp [t₀]; positivity
  have hf' : Continuous f' := hf'_uc.continuous; have hg : Continuous g := hg_uc.continuous
  let Φ := phiOp ht₀ hf' hg hf'b hgb
  let S : Set ((↥(Icc 0 t₀) × ℝ) →ᵇ ℝ) :=
    closedBall 0 R ∩ {w | UniformContinuous (w : ↥(Icc 0 t₀) × ℝ → ℝ)}
  have hS_closed : IsClosed S := by
    refine isClosed_closedBall.inter (closure_eq_iff_isClosed.1 (Subset.antisymm (fun w hw ↦ ?_)
      subset_closure))
    rw [Metric.mem_closure_iff] at hw
    change UniformContinuous (w : ↥(Icc 0 t₀) × ℝ → ℝ)
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨z, hz_mem, hzw⟩ := hw (ε / 3) (by positivity)
    obtain ⟨δ, hδ, hz_uc⟩ := Metric.uniformContinuous_iff.1 hz_mem (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun {p q} hpq ↦ ?_⟩
    have h1 := BoundedContinuousFunction.dist_coe_le_dist (f := w) (g := z) p
    have h2 := BoundedContinuousFunction.dist_coe_le_dist (f := w) (g := z) q
    calc dist (w p) (w q) ≤ dist (w p) (z p) + dist (z p) (z q) + dist (z q) (w q) :=
          dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add (h1.trans_lt hzw) (hz_uc hpq))
          (by rw [dist_comm (z q) (w q)]; exact h2.trans_lt hzw)
      _ = ε := by ring
  have hlin_uc : UniformContinuous (fun p : ↥(Icc 0 t₀) × ℝ ↦ linVel f' g p.1.1 p.2) := by
    simp_rw [linVel_apply]
    have hp : UniformContinuous (fun p : ↥(Icc 0 t₀) × ℝ ↦ p.2 + p.1.1) :=
      uniformContinuous_snd.add (uniformContinuous_subtype_val.comp uniformContinuous_fst)
    have hm : UniformContinuous (fun p : ↥(Icc 0 t₀) × ℝ ↦ p.2 - p.1.1) :=
      uniformContinuous_snd.sub (uniformContinuous_subtype_val.comp uniformContinuous_fst)
    exact ((((hf'_uc.comp hp).add (hf'_uc.comp hm)).add (hg_uc.comp hp)).sub
      (hg_uc.comp hm)).const_mul' (1 / 2)
  have hMapsS : MapsTo Φ S S := by
    intro w ⟨hw_ball, hw_uc⟩
    have hw_bd : ‖w‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hw_ball
    refine ⟨phiOp_mapsTo_closedBall hR hAB hf' hg hf'b hgb hw_ball, ?_⟩
    have hduh_uc : UniformContinuous (fun p : ↥(Icc 0 t₀) × ℝ ↦ duhVel ht₀.le w p.1.1 p.2) := by
      have h1 := uniformContinuous_duhKernel (c := 1) ht₀ hR.le w hw_uc hw_bd
      have h2 := uniformContinuous_duhKernel (c := -1) ht₀ hR.le w hw_uc hw_bd
      have heq : (fun p : ↥(Icc 0 t₀) × ℝ ↦ duhVel ht₀.le w p.1.1 p.2) = fun p ↦ (1 / 2 : ℝ) *
          ((∫ s in (0 : ℝ)..p.1.1, (slabExt ht₀.le w s (p.2 + 1 * (p.1.1 - s))) ^ 2) -
            (∫ s in (0 : ℝ)..p.1.1, (slabExt ht₀.le w s (p.2 + (-1) * (p.1.1 - s))) ^ 2)) := by
        ext ⟨⟨t, _⟩, x⟩; rw [duhVel_apply]
        have hi : ∀ c : ℝ, IntervalIntegrable (fun s ↦ (slabExt ht₀.le w s (x + c * (t - s))) ^ 2)
            volume 0 t := fun c ↦
          ((continuous_slabExt ht₀.le w).comp (continuous_id.prodMk (continuous_const.add
            (continuous_const.mul (continuous_const.sub continuous_id)))) |>.pow
            2).intervalIntegrable 0 t
        rw [← intervalIntegral.integral_sub (hi 1) (hi (-1))]
        refine congrArg ((1 / 2 : ℝ) * ·) (intervalIntegral.integral_congr fun s _ ↦ ?_)
        rw [one_mul, neg_one_mul, ← sub_eq_add_neg]; ring_nf
      rw [heq]; exact (h1.sub h2).const_mul' (1 / 2)
    exact hlin_uc.add hduh_uc
  have hContr : ContractingWith (1 / 2 : ℝ≥0)
      ((phiOp_mapsTo_closedBall hR hAB hf' hg hf'b hgb).restrict Φ _ _) :=
    contractingWith_phiOp hR hAB hf' hg hf'b hgb
  have hContrS : ContractingWith (1 / 2 : ℝ≥0) (hMapsS.restrict Φ S S) :=
    ⟨hContr.1, LipschitzWith.of_dist_le_mul fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ↦
      hContr.2.dist_le_mul ⟨v₁, hv₁.1⟩ ⟨v₂, hv₂.1⟩⟩
  let vS := hContrS.efixedPoint' Φ hS_closed.isComplete hMapsS 0
    ⟨mem_closedBall_self hR.le, uniformContinuous_const⟩ (edist_ne_top _ _)
  have hvS_eq : fixedVel hR hAB hf' hg hf'b hgb = vS := by
    have hv₁ := hContr.efixedPoint_isFixedPt' isClosed_closedBall.isComplete
      (phiOp_mapsTo_closedBall hR hAB hf' hg hf'b hgb) (mem_closedBall_self hR.le)
        (edist_ne_top _ _)
    rw [← fixedVel_def hR hAB hf' hg hf'b hgb] at hv₁
    change IsFixedPt Φ (fixedVel hR hAB hf' hg hf'b hgb) at hv₁
    have hv₂ := hContrS.efixedPoint_isFixedPt' hS_closed.isComplete hMapsS
      ⟨mem_closedBall_self hR.le, uniformContinuous_const⟩ (edist_ne_top _ _)
    change IsFixedPt Φ vS at hv₂
    have hmem₁ := hContr.efixedPoint_mem' isClosed_closedBall.isComplete
      (phiOp_mapsTo_closedBall hR hAB hf' hg hf'b hgb) (mem_closedBall_self hR.le)
        (edist_ne_top _ _)
    rw [← fixedVel_def hR hAB hf' hg hf'b hgb] at hmem₁
    have hmem₂ := (hContrS.efixedPoint_mem' hS_closed.isComplete hMapsS
      ⟨mem_closedBall_self hR.le, uniformContinuous_const⟩ (edist_ne_top _ _)).1
    have hdist : dist (fixedVel hR hAB hf' hg hf'b hgb) vS ≤
        (1 / 2 : ℝ) * dist (fixedVel hR hAB hf' hg hf'b hgb) vS := by
      have hlip := hContr.2.dist_le_mul ⟨_, hmem₁⟩ ⟨_, hmem₂⟩
      change dist (Φ (fixedVel hR hAB hf' hg hf'b hgb)) (Φ vS) ≤
        ((1 / 2 : ℝ≥0) : ℝ) * dist (fixedVel hR hAB hf' hg hf'b hgb) vS at hlip
      rw [hv₁.eq, hv₂.eq] at hlip
      norm_num at hlip; exact hlip
    have hdn : 0 ≤ dist (fixedVel hR hAB hf' hg hf'b hgb) vS := dist_nonneg
    exact dist_eq_zero.1 (le_antisymm (by linarith) hdn)
  have hfv_uc : UniformContinuous (fixedVel hR hAB hf' hg hf'b hgb : ↥(Icc 0 t₀) × ℝ → ℝ) := by
    rw [hvS_eq]; exact (hContrS.efixedPoint_mem' hS_closed.isComplete hMapsS
      ⟨mem_closedBall_self hR.le, uniformContinuous_const⟩ (edist_ne_top _ _)).2
  rcases local_sol_derivs_and_mild hR hAB hf_deriv hf' hg hf'b hgb with
    ⟨hmild, hvt_cont, hbd, hdx, _, hftc_t⟩
  let v := slabExt ht₀.le (fixedVel hR hAB hf' hg hf'b hgb)
  let u : ℝ → ℝ → ℝ := fun t x ↦ dAlembert f g t x +
    (1 / 2) * ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), (v s y) ^ 2
  let vt : ℝ → ℝ → ℝ := fun t x ↦
    (1 / 2) * (f' (x + t) - f' (x - t) + g (x + t) + g (x - t)) +
    (1 / 2) * ∫ s in (0 : ℝ)..t, ((v s (x + t - s)) ^ 2 + (v s (x - t + s)) ^ 2)
  set M : ℝ := max (A₀ + t₀ * B + 2⁻¹ * t₀ ^ 2 * R ^ 2) (max R (A₁ + B + t₀ * R ^ 2))
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (le_trans (hbd 0 (left_mem_Icc.2 ht₀.le) 0).1
    (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hu_bd : ∀ t ∈ Icc 0 t₀, ∀ y, |u t y| ≤ M := fun t ht y ↦ by
    have hda : |dAlembert f g t y| ≤ A₀ + t₀ * B := by
      have h1 := norm_dAlembert_le (f := f) (g := g) (t := t) (x := y)
        (fun z _ ↦ by simpa [Real.norm_eq_abs] using hfb z)
        (fun z _ ↦ by simpa [Real.norm_eq_abs] using hgb z)
      rw [Real.norm_eq_abs, abs_of_nonneg ht.1] at h1
      linarith [mul_le_mul_of_nonneg_right ht.2 ((abs_nonneg _).trans (hgb 0))]
    have hdu : |PDE.waveDuhamel1D (fun s z ↦ (v s z) ^ 2) t y| ≤ 2⁻¹ * t₀ ^ 2 * R ^ 2 := by
      have h1 : ‖PDE.waveDuhamel1D (fun s z ↦ (v s z) ^ 2) t y‖ ≤ 2⁻¹ * t ^ 2 * R ^ 2 :=
        PDE.norm_waveDuhamel1D_le fun s hs z _ ↦ by
          rw [uIcc_of_le ht.1] at hs; rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbd s ⟨hs.1, hs.2.trans ht.2⟩ z).1 2
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2) (by norm_num)) (sq_nonneg R))
    have hu_eq : u t y = dAlembert f g t y + PDE.waveDuhamel1D (fun s z ↦ (v s z) ^ 2) t y := by
      dsimp [u]; rw [PDE.waveDuhamel1D_def, smul_eq_mul]
      simp_rw [show ∀ s, y - (t - s) = y - t + s by intro s; ring,
        show ∀ s, y + (t - s) = y + t - s by intro s; ring]; norm_num
    exact (hu_eq ▸ (abs_add_le _ _).trans (add_le_add hda hdu)).trans (le_max_left _ _)
  have huc : ∀ t ∈ Icc 0 t₀, Continuous (u t) := fun t ht ↦ continuous_iff_continuousAt.2 fun x ↦ by
    have h1 : ∀ z, u t z = u t 0 + ∫ y in (0 : ℝ)..z, v t y := fun z ↦ by
      have hvc : Continuous (v t) :=
        (continuous_slabExt ht₀.le _).comp (continuous_const.prodMk continuous_id)
      have hi := (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ hdx t ht y) (hvc.intervalIntegrable 0 z)).symm
      dsimp [u] at hi ⊢; linarith
    rw [funext h1]
    exact ((((continuous_slabExt ht₀.le _).comp
      (continuous_const.prodMk continuous_id)).integral_hasStrictDerivAt
      0 x).hasDerivAt.continuousAt).const_add _
  have hvc : ∀ t ∈ Icc 0 t₀, Continuous (v t) := fun t _ ↦
    (continuous_slabExt ht₀.le _).comp (continuous_const.prodMk continuous_id)
  have hvtc : ∀ t ∈ Icc 0 t₀, Continuous (vt t) := fun t ht ↦ continuousOn_univ.1 <|
    hvt_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ _ ↦ ⟨⟨ht.1, ht.2.trans_lt (lt_add_one t₀)⟩, trivial⟩
  have hftc_x' : ∀ t ∈ Icc 0 t₀, ∀ a b : ℝ, a ≤ b → u t b - u t a = ∫ y in a..b, v t y :=
    fun t ht a b _ ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hdx t ht y)
      ((hvc t ht).intervalIntegrable a b)).symm
  have hv_uc : UniformContinuous (fun p : ↥(Icc 0 t₀) × ℝ ↦ v p.1.1 p.2) := by
    have heq : (fun p : ↥(Icc 0 t₀) × ℝ ↦ v p.1.1 p.2) =
        fixedVel hR hAB hf' hg hf'b hgb :=
      funext fun ⟨⟨t, ht⟩, x⟩ ↦ slabExt_eq ht₀.le _ ht x
    rw [heq]; exact hfv_uc
  have hvt_uc : UniformContinuous (fun p : ↥(Icc 0 t₀) × ℝ ↦ vt p.1.1 p.2) := by
    have hp : UniformContinuous (fun p : ↥(Icc 0 t₀) × ℝ ↦ p.2 + p.1.1) :=
      uniformContinuous_snd.add (uniformContinuous_subtype_val.comp uniformContinuous_fst)
    have hm : UniformContinuous (fun p : ↥(Icc 0 t₀) × ℝ ↦ p.2 - p.1.1) :=
      uniformContinuous_snd.sub (uniformContinuous_subtype_val.comp uniformContinuous_fst)
    have hlin_t := ((((hf'_uc.comp hp).sub (hf'_uc.comp hm)).add (hg_uc.comp hp)).add
      (hg_uc.comp hm)).const_mul' (1 / 2)
    have h1 := uniformContinuous_duhKernel (c := 1) ht₀ hR.le _ hfv_uc
      (fixedVel_mem_closedBall hR hAB hf' hg hf'b hgb)
    have h2 := uniformContinuous_duhKernel (c := -1) ht₀ hR.le _ hfv_uc
      (fixedVel_mem_closedBall hR hAB hf' hg hf'b hgb)
    have heq : (fun p : ↥(Icc 0 t₀) × ℝ ↦ vt p.1.1 p.2) = fun p ↦
        (1 / 2 : ℝ) * (f' (p.2 + p.1.1) - f' (p.2 - p.1.1) + g (p.2 + p.1.1) + g (p.2 - p.1.1)) +
        (1 / 2 : ℝ) * ((∫ s in (0 : ℝ)..p.1.1, (v s (p.2 + 1 * (p.1.1 - s))) ^ 2) +
          (∫ s in (0 : ℝ)..p.1.1, (v s (p.2 + (-1) * (p.1.1 - s))) ^ 2)) := by
      ext ⟨⟨t, _⟩, x⟩; dsimp [vt]
      have hi : ∀ c : ℝ, IntervalIntegrable (fun s ↦ (v s (x + c * (t - s))) ^ 2)
          volume 0 t := fun c ↦
        ((continuous_slabExt ht₀.le _).comp (continuous_id.prodMk (continuous_const.add
          (continuous_const.mul (continuous_const.sub continuous_id)))) |>.pow
          2).intervalIntegrable 0 t
      rw [← intervalIntegral.integral_add (hi 1) (hi (-1))]
      refine congrArg (_ + (1 / 2 : ℝ) * ·) (intervalIntegral.integral_congr fun s _ ↦ ?_)
      rw [one_mul, neg_one_mul, ← sub_eq_add_neg]; ring_nf
    rw [heq]; exact hlin_t.add ((h1.add h2).const_mul' (1 / 2))
  exact ⟨t₀, M, ht₀, hM_nn, u, v, vt, hmild, huc, hvc, hvtc, hu_bd,
    fun t ht y ↦ (hbd t ht y).1.trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun t ht y ↦ (hbd t ht y).2.trans ((le_max_right _ _).trans (le_max_right _ _)),
    hv_uc, hvt_uc, hftc_x', hftc_t, hdx⟩

/-- Strong $C([0, t_0], W^{1,\infty}(\mathbb{R}) \times L^\infty(\mathbb{R}))$ continuity of the
local mild contraction solution for $BUC^1 \times BUC$ Cauchy data. -/
theorem continuousOn_w1p_lp_of_buc {A₀ A₁ B : ℝ}
    {f f' g : ℝ → ℝ} (hf_deriv : ∀ x, HasDerivAt f (f' x) x)
    (hf'_uc : UniformContinuous f') (hg_uc : UniformContinuous g)
    (hfb : ∀ x, |f x| ≤ A₀) (hf'b : ∀ x, |f' x| ≤ A₁) (hgb : ∀ x, |g x| ≤ B) :
    ∃ t₀ > 0, ∃ U : ℝ → TauCeti.W1p (volume : Measure ℝ) ⊤ ⊤,
      ∃ Ut : ℝ → Lp ℝ ⊤ (volume : Measure ℝ), ∃ u v vt : ℝ → ℝ → ℝ,
        IsNormalizedMildWaveSolOn 1 (Ico 0 t₀ ×ˢ univ) f g u v ∧
        (∀ t ∈ Icc 0 t₀, (W1p.value (U t) : ℝ → ℝ) =ᵐ[volume] u t ∧
          (W1p.gradient (U t) : ℝ → ℝ) =ᵐ[volume] v t) ∧
        (∀ t ∈ Icc 0 t₀, (Ut t : ℝ → ℝ) =ᵐ[volume] vt t) ∧
        (∀ t ∈ Icc 0 t₀, ∀ x, u t x - u 0 x = ∫ s in (0 : ℝ)..t, vt s x) ∧
        ContinuousOn U (Icc 0 t₀) ∧ ContinuousOn Ut (Icc 0 t₀) := by
  obtain ⟨t₀, M, ht₀, hM, u, v, vt, hmild, huc, hvc, hvtc, hub, hvb, hvtb, hv_uc, hvt_uc,
    hftc_x, hftc_t, _⟩ := exists_normalized_buc_sol_data hf_deriv hf'_uc hg_uc hfb hf'b hgb
  obtain ⟨U, Ut, hU_ae, hUt_ae, hU_cont, hUt_cont⟩ :=
    continuousOn_mkW1p_mkLp_of_buc_data ht₀ hM huc hvc hvtc hub hvb hvtb hv_uc hvt_uc hftc_x hftc_t
  exact ⟨t₀, ht₀, U, Ut, u, v, vt, hmild, hU_ae, hUt_ae, hftc_t, hU_cont, hUt_cont⟩

private lemma continuousOn_Ico_of_uniformContinuous {t₀ : ℝ} {w : ℝ → ℝ → ℝ}
    (hw_uc : UniformContinuous (fun p : ↥(Icc 0 t₀) × ℝ ↦ w p.1.1 p.2)) :
    ContinuousOn (uncurry w) (Ico 0 t₀ ×ˢ univ) := by
  have h1 : ContinuousOn (uncurry w) (Icc 0 t₀ ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hw_uc.continuous.comp
      (((continuous_fst.comp continuous_subtype_val).subtype_mk fun p ↦ p.2.1).prodMk
        (continuous_snd.comp continuous_subtype_val))
  exact h1.mono (prod_mono Ico_subset_Icc_self Subset.rfl)

/-- Strong $C([0, t_0], W^{1,\infty}(\mathbb{R}) \times L^\infty(\mathbb{R}))$ continuity of the
local mild solution for general $(\alpha \in \mathbb{R}, \beta > 0)$ and $BUC^1 \times BUC$ Cauchy
data. -/
theorem continuousOn_w1p_lp_of_buc_general (α : ℝ) {β A₀ A₁ B : ℝ} (hβ : 0 < β)
    {f f' g : ℝ → ℝ} (hf_deriv : ∀ x, HasDerivAt f (f' x) x)
    (hf'_uc : UniformContinuous f') (hg_uc : UniformContinuous g)
    (hfb : ∀ x, |f x| ≤ A₀) (hf'b : ∀ x, |f' x| ≤ A₁) (hgb : ∀ x, |g x| ≤ B) :
    ∃ t₀ > 0, ∃ U : ℝ → TauCeti.W1p (volume : Measure ℝ) ⊤ ⊤,
      ∃ Ut : ℝ → Lp ℝ ⊤ (volume : Measure ℝ), ∃ u vx vt : ℝ → ℝ → ℝ,
        IsMildCosmologicalWaveSolBefore α β t₀ f g u ∧
        (∀ t ∈ Icc 0 t₀, (W1p.value (U t) : ℝ → ℝ) =ᵐ[volume] u t ∧
          (W1p.gradient (U t) : ℝ → ℝ) =ᵐ[volume] vx t) ∧
        (∀ t ∈ Icc 0 t₀, (Ut t : ℝ → ℝ) =ᵐ[volume] vt t) ∧
        (∀ t ∈ Icc 0 t₀, ∀ x, u t x - u 0 x = ∫ s in (0 : ℝ)..t, vt s x) ∧
        ContinuousOn U (Icc 0 t₀) ∧ ContinuousOn Ut (Icc 0 t₀) := by
  have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have hs : Real.sqrt β ≠ 0 := hs_pos.ne'
  set sβ := Real.sqrt β
  have hsq : sβ ^ 2 = β := Real.sq_sqrt hβ.le
  by_cases hα : α = 0
  · subst hα
    rcases zeroAlpha_mild_data hβ hf_deriv hf'_uc.continuous hg_uc.continuous hfb hf'b hgb with
      ⟨hM_nn, hmild, hc, hbd, hftc_x, hftc_t⟩
    have hplus_u : UniformContinuous (fun p : ↥(Icc (0 : ℝ) 1) × ℝ ↦ p.2 + sβ * p.1.1) :=
      uniformContinuous_snd.add
        ((uniformContinuous_subtype_val.comp uniformContinuous_fst).const_mul' sβ)
    have hminus_u : UniformContinuous (fun p : ↥(Icc (0 : ℝ) 1) × ℝ ↦ p.2 - sβ * p.1.1) :=
      uniformContinuous_snd.sub
        ((uniformContinuous_subtype_val.comp uniformContinuous_fst).const_mul' sβ)
    have hvx_uc : UniformContinuous (fun p : ↥(Icc (0 : ℝ) 1) × ℝ ↦
        (1 / 2) * (f' (p.2 + sβ * p.1.1) + f' (p.2 - sβ * p.1.1)) +
          (1 / (2 * sβ)) * (g (p.2 + sβ * p.1.1) - g (p.2 - sβ * p.1.1))) :=
      (((hf'_uc.comp hplus_u).add (hf'_uc.comp hminus_u)).const_mul' (1 / 2)).add
        (((hg_uc.comp hplus_u).sub (hg_uc.comp hminus_u)).const_mul' (1 / (2 * sβ)))
    have hvt_uc : UniformContinuous (fun p : ↥(Icc (0 : ℝ) 1) × ℝ ↦
        (sβ / 2) * (f' (p.2 + sβ * p.1.1) - f' (p.2 - sβ * p.1.1)) +
          (1 / 2) * (g (p.2 + sβ * p.1.1) + g (p.2 - sβ * p.1.1))) :=
      (((hf'_uc.comp hplus_u).sub (hf'_uc.comp hminus_u)).const_mul' (sβ / 2)).add
        (((hg_uc.comp hplus_u).add (hg_uc.comp hminus_u)).const_mul' (1 / 2))
    obtain ⟨U, Ut, hU_ae, hUt_ae, hU_cont, hUt_cont⟩ :=
      continuousOn_mkW1p_mkLp_of_buc_data zero_lt_one hM_nn (fun t ht ↦ (hc t ht).1)
        (fun t ht ↦ (hc t ht).2.1) (fun t ht ↦ (hc t ht).2.2) (fun t ht y ↦ (hbd t ht y).1)
        (fun t ht y ↦ (hbd t ht y).2.1) (fun t ht y ↦ (hbd t ht y).2.2)
        hvx_uc hvt_uc hftc_x hftc_t
    exact ⟨1, zero_lt_one, U, Ut, _, _, _, hmild, hU_ae, hUt_ae, hftc_t, hU_cont, hUt_cont⟩
  · let f₁ : ℝ → ℝ := fun x ↦ (α / β) * f (sβ * x)
    let f₁' : ℝ → ℝ := fun x ↦ (α / sβ) * f' (sβ * x)
    let g₁ : ℝ → ℝ := fun x ↦ (α / β) * g (sβ * x)
    have hfd₁ : ∀ x, HasDerivAt f₁ (f₁' x) x := fun x ↦ by
      refine (((hf_deriv (sβ * x)).comp x ((hasDerivAt_id x).const_mul sβ)).const_mul
        (α / β)).congr_deriv ?_
      dsimp [f₁']; field_simp; rw [hsq]
    have hf₁'_uc : UniformContinuous f₁' :=
      (hf'_uc.comp (uniformContinuous_id.const_mul' sβ)).const_mul' (α / sβ)
    have hg₁_uc : UniformContinuous g₁ :=
      (hg_uc.comp (uniformContinuous_id.const_mul' sβ)).const_mul' (α / β)
    have hfb₁ : ∀ x, |f₁ x| ≤ |α / β| * A₀ := fun x ↦ by
      dsimp [f₁]; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hfb _) (abs_nonneg _)
    have hf'b₁ : ∀ x, |f₁' x| ≤ |α / sβ| * A₁ := fun x ↦ by
      dsimp [f₁']; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf'b _) (abs_nonneg _)
    have hgb₁ : ∀ x, |g₁ x| ≤ |α / β| * B := fun x ↦ by
      dsimp [g₁]; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hgb _) (abs_nonneg _)
    obtain ⟨t₀, M₁, ht₀, hM₁_nn, u₁, vx₁, vt₁, hmild₁, hu₁_c, hvx₁_c, hvt₁_c,
      hu₁_bd, hvx₁_bd, hvt₁_bd, hvx₁_uc, hvt₁_uc, hftc_x₁, hftc_t₁, _⟩ :=
      exists_normalized_buc_sol_data hfd₁ hf₁'_uc hg₁_uc hfb₁ hf'b₁ hgb₁
    let u := unscaleNormalizedWave α β u₁
    let vx : ℝ → ℝ → ℝ := fun t y ↦ (sβ / α) * vx₁ t (y / sβ)
    let vt : ℝ → ℝ → ℝ := fun t y ↦ (β / α) * vt₁ t (y / sβ)
    set C := max |β / α| |sβ / α|
    have hC : 0 ≤ C := le_trans (abs_nonneg _) (le_max_left _ _)
    have hM_nn : 0 ≤ C * M₁ := mul_nonneg hC hM₁_nn
    have hmap_uc : UniformContinuous (fun p : ↥(Icc 0 t₀) × ℝ ↦ (p.1, p.2 / sβ)) := by
      simpa only [div_eq_inv_mul] using
        uniformContinuous_fst.prodMk (uniformContinuous_snd.const_mul' sβ⁻¹)
    have hvx_uc : UniformContinuous (fun p : ↥(Icc 0 t₀) × ℝ ↦ vx p.1.1 p.2) :=
      (hvx₁_uc.comp hmap_uc).const_mul' (sβ / α)
    have hvt_uc : UniformContinuous (fun p : ↥(Icc 0 t₀) × ℝ ↦ vt p.1.1 p.2) :=
      (hvt₁_uc.comp hmap_uc).const_mul' (β / α)
    have hftc_x : ∀ t ∈ Icc 0 t₀, ∀ a b : ℝ, a ≤ b → u t b - u t a = ∫ y in a..b, vx t y := by
      intro t ht a b hab
      have hch := intervalIntegral.integral_comp_div (vx₁ t) hs (a := a) (b := b)
      rw [smul_eq_mul] at hch
      have hch' : ∫ y in a / sβ..b / sβ, vx₁ t y = sβ⁻¹ * ∫ y in a..b, vx₁ t (y / sβ) := by
        rw [hch]; field_simp
      dsimp [u]; rw [unscaleNormalizedWave_apply, unscaleNormalizedWave_apply, ← mul_sub,
        hftc_x₁ t ht (a / sβ) (b / sβ) (div_le_div_of_nonneg_right hab hs_pos.le), hch',
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by dsimp [vx]; field_simp; rw [← hsq]
    have hftc_t : ∀ t ∈ Icc 0 t₀, ∀ y, u t y - u 0 y = ∫ s in (0 : ℝ)..t, vt s y := by
      intro t ht y; dsimp [u]; rw [unscaleNormalizedWave_apply, unscaleNormalizedWave_apply,
        ← mul_sub, hftc_t₁ t ht (y / sβ), intervalIntegral.integral_const_mul]
    have hmild : IsMildCosmologicalWaveSolBefore α β t₀ f g u := by
      refine isMildBefore_unscale hα hβ ht₀ (continuousOn_Ico_of_uniformContinuous hvx₁_uc)
        (continuousOn_Ico_of_uniformContinuous hvt₁_uc)
        (fun T' hT' ↦ ⟨M₁, fun t ht y ↦
          let ht' : t ∈ Icc 0 t₀ := ⟨ht.1, ht.2.trans hT'.2.le⟩;
          ⟨hu₁_bd t ht' y, hvx₁_bd t ht' y, hvt₁_bd t ht' y⟩⟩)
        (fun t ht y ↦ ?_) (fun t ht ↦ hftc_x₁ t (Ico_subset_Icc_self ht))
        (fun t ht ↦ hftc_t₁ t (Ico_subset_Icc_self ht))
      simpa only [show ∀ s, y - t + s = y - (t - s) by intro s; ring,
        show ∀ s, y + t - s = y + (t - s) by intro s; ring] using
        hmild₁.2.2.2.1 (t, y) ⟨ht, trivial⟩
    obtain ⟨U, Ut, hU_ae, hUt_ae, hU_cont, hUt_cont⟩ :=
      continuousOn_mkW1p_mkLp_of_buc_data (u := u) (vx := vx) (vt := vt) ht₀ hM_nn
        (fun t ht ↦ (continuous_const.mul
          ((hu₁_c t ht).comp (continuous_id.div_const sβ))).congr
          fun y ↦ (unscaleNormalizedWave_apply α β u₁ t y).symm)
        (fun t ht ↦ continuous_const.mul ((hvx₁_c t ht).comp (continuous_id.div_const sβ)))
        (fun t ht ↦ continuous_const.mul ((hvt₁_c t ht).comp (continuous_id.div_const sβ)))
        (fun t ht y ↦ by
          rw [show u t y = (β / α) * u₁ t (y / sβ) from unscaleNormalizedWave_apply α β u₁ t y,
            abs_mul]
          exact mul_le_mul (le_max_left _ _) (hu₁_bd t ht (y / sβ)) (abs_nonneg _) hC)
        (fun t ht y ↦ by
          dsimp [vx]; rw [abs_mul]
          exact mul_le_mul (le_max_right _ _) (hvx₁_bd t ht (y / sβ)) (abs_nonneg _) hC)
        (fun t ht y ↦ by
          dsimp [vt]; rw [abs_mul]
          exact mul_le_mul (le_max_left _ _) (hvt₁_bd t ht (y / sβ)) (abs_nonneg _) hC)
        hvx_uc hvt_uc hftc_x hftc_t
    exact ⟨t₀, ht₀, U, Ut, u, vx, vt, hmild, hU_ae, hUt_ae, hftc_t, hU_cont, hUt_cont⟩

end BUCContinuity

end Papers.arxiv_2205_01055

end

end
