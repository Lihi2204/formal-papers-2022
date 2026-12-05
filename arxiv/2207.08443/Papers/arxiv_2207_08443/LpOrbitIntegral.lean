module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Arnold, C. Coine, "Growth rate of
   eventually positive Kreiss bounded $C_0$-semigroups on $L^p$ and $\mathcal{C}(K)$",
   arXiv:2207.08443, https://arxiv.org/abs/2207.08443, DOI:
   https://doi.org/10.1007/s00028-022-00860-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08443.Defs

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Integrated and Summed $L^p$-Orbit Bounds for Uniformly Eventually Positive Semigroups

This module formalizes the $L^p$-orbit integral and sum bounds from Section 3 of `arXiv:2207.08443`
(L. Arnold and C. Coine, *Growth rate of eventually positive Kreiss bounded $C_0$-semigroups on
$L^p$ and $\mathcal{C}(K)$*, J. Evol. Equ. 2022), completely proved under standard Lean axioms:

1. **Parameterized Vogt $L^p$ orbit-integral inequality**
   (`integral_norm_rpow_le_of_lp_integral_bound`): for a uniformly eventually positive
   complex-linear $C_0$-semigroup on `Lp ℂ p μ` ($1 \le p < \infty$), any upper bound
   $\left\|\int_0^r T_s z\,\mathrm{d}s\right\| \le g(t)\|z\|$ ($0 < r \le t$, $t \ge 1$) with
   $g$ bounded below away from zero upgrades to
   $\int_0^t \|T_s z\|_{L^p}^p\,\mathrm{d}s \le K g(t)^p \|z\|_{L^p}^p$.
2. **Proposition 3.2**: `integral_norm_rpow_le_of_lp_cesaroBounded`,
   giving $\int_0^t \|T_s x\|_{L^p}^p\,\mathrm{d}s \le C t^p \|x\|_{L^p}^p$ ($t \ge 1$) for
   uniformly eventually positive Cesàro bounded $C_0$-semigroups on $L^p(\Omega, \mu)$
   ($1 \le p < \infty$).
3. **Remark 3.3**: elementary `SigmaFinite`-free $L^1$-integral estimates
   (`integral_norm_le_of_l1_positive_cesaroBounded` and `integral_norm_le_of_l1_cesaroBounded`)
   for all $t > 0$.
4. **Discrete $L^p$ orbit-sum estimate** (`sum_norm_rpow_le_of_lp_discreteCesaroBounded`):
   $\sum_{k=0}^{n-1} \|T^k x\|_{L^p}^p \le C n^p \|x\|_{L^p}^p$ ($n \ge 1$) for uniformly
   eventually positive discrete Cesàro bounded bounded linear operators on $L^p(\Omega, \mu)$
   ($1 \le p < \infty$).

## Main declarations

- `Papers.arxiv_2207_08443.integral_norm_rpow_le_of_lp_integral_bound`
- `Papers.arxiv_2207_08443.integral_norm_rpow_le_of_lp_cesaroBounded`
- `Papers.arxiv_2207_08443.integral_norm_le_of_l1_positive_cesaroBounded`
- `Papers.arxiv_2207_08443.integral_norm_le_of_l1_cesaroBounded`
- `Papers.arxiv_2207_08443.sum_norm_rpow_le_of_lp_discreteCesaroBounded`

## Source correspondence

In `main.tex` (`arXiv:2207.08443`):
-  (`main.tex:421-457`): `integral_norm_rpow_le_of_lp_cesaroBounded` (proved
  via `integral_norm_rpow_le_of_lp_integral_bound`).
- Remark 3.3 (`main.tex:460-465`): `integral_norm_le_of_l1_positive_cesaroBounded` and
  `integral_norm_le_of_l1_cesaroBounded`.
- Discrete Section 3 adaptation (`main.tex:549-553`):
  `sum_norm_rpow_le_of_lp_discreteCesaroBounded`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_08443

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal
open TauCeti.Semigroups

/-! ### 1. Finite `ℓᵖ` Duality, `Lᵖ` Cone Helpers, and Riemann Passage to the Limit -/

section Helpers

private lemma exists_growthBound_nonneg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (S : StronglyContinuousSemigroup X) :
    ∃ ω M : ℝ, 0 ≤ ω ∧ 0 < M ∧ S.HasGrowthBound ω M := by
  obtain ⟨ω₀, M₀, hb⟩ := S.existsGrowthBound
  exact ⟨max ω₀ 0, max M₀ 1, le_max_right _ _, zero_lt_one.trans_le (le_max_right _ _),
    hb.mono (le_max_left _ _) (le_max_left _ _)⟩

private lemma rpow_add_le_mul_rpow_add_rpow {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 ≤ r) :
    (a + b) ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) :=
  calc (a + b) ^ r ≤ (2 * max a b) ^ r := Real.rpow_le_rpow (by positivity)
        (by linarith [le_max_left a b, le_max_right a b]) (zero_le_one.trans hr)
    _ = (2 : ℝ) ^ r * (max a b) ^ r := Real.mul_rpow zero_le_two (ha.trans (le_max_left a b))
    _ ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := mul_le_mul_of_nonneg_left (by
        rcases max_choice a b with h | h <;> rw [h]
        · linarith [Real.rpow_nonneg hb r]
        · linarith [Real.rpow_nonneg ha r]) (by positivity)

private lemma rpow_four_le_mul {a b c d r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hr : 1 ≤ r) :
    (a + b + c + d) ^ r ≤ (4 : ℝ) ^ r * (a ^ r + b ^ r + c ^ r + d ^ r) := by
  have h1 := rpow_add_le_mul_rpow_add_rpow (add_nonneg ha hb) (add_nonneg hc hd) hr
  have h2 := rpow_add_le_mul_rpow_add_rpow ha hb hr
  have h3 := rpow_add_le_mul_rpow_add_rpow hc hd hr
  have h22 : (2 : ℝ) ^ r * (2 : ℝ) ^ r = (4 : ℝ) ^ r := by
    rw [← Real.mul_rpow zero_le_two zero_le_two]; norm_num
  calc (a + b + c + d) ^ r = ((a + b) + (c + d)) ^ r := by ring_nf
    _ ≤ (2 : ℝ) ^ r * ((2 : ℝ) ^ r * (a ^ r + b ^ r) + (2 : ℝ) ^ r * (c ^ r + d ^ r)) :=
        h1.trans (mul_le_mul_of_nonneg_left (add_le_add h2 h3) (by positivity))
    _ = (4 : ℝ) ^ r * (a ^ r + b ^ r + c ^ r + d ^ r) := by rw [← h22]; ring

private lemma four_rpow_add_le {a b c d x B r : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d)
    (ha : a ≤ x) (hb : b ≤ x) (hc : c ≤ x) (hd : d ≤ x) :
    (4 : ℝ) ^ r * (B * a ^ r + B * b ^ r + B * c ^ r + B * d ^ r) ≤
      (4 : ℝ) ^ (r + 1) * B * x ^ r := by
  have hle : ∀ u : ℝ, 0 ≤ u → u ≤ x → B * u ^ r ≤ B * x ^ r := fun u hu0 hux ↦
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu0 hux hr) hB
  calc (4 : ℝ) ^ r * (B * a ^ r + B * b ^ r + B * c ^ r + B * d ^ r)
      ≤ (4 : ℝ) ^ r * (4 * (B * x ^ r)) := mul_le_mul_of_nonneg_left
          (by linarith [hle a ha0 ha, hle b hb0 hb, hle c hc0 hc, hle d hd0 hd]) (by positivity)
    _ = (4 : ℝ) ^ (r + 1) * B * x ^ r := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 4), Real.rpow_one]; ring

private lemma lp_smul_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    {c : ℝ} {y : Lp ℝ p μ} (hc : 0 ≤ c) (hy : 0 ≤ y) : 0 ≤ c • y := by
  rw [← Lp.coeFn_nonneg] at hy ⊢
  filter_upwards [Lp.coeFn_smul c y, hy] with ω' h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hc h2

private lemma intervalIntegral_nonneg_of_continuousOn_lp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ} (hab : a ≤ b) {w : ℝ → Lp ℝ p μ}
    (hw : ContinuousOn w (Icc a b)) (hnn : ∀ s ∈ Icc a b, 0 ≤ w s) :
    0 ≤ ∫ s in a..b, w s := by
  by_contra hnot
  have hconv : Convex ℝ (Set.Ici (0 : Lp ℝ p μ)) := fun _ hx _ hy _ _ ha hb _ ↦
    add_nonneg (lp_smul_nonneg ha hx) (lp_smul_nonneg hb hy)
  obtain ⟨φ, u, hlt, hgt⟩ := geometric_hahn_banach_point_closed hconv isClosed_Ici hnot
  have hu0 : u < 0 := by simpa using hgt 0 (show (0 : Lp ℝ p μ) ≤ 0 from le_rfl)
  have hφ_nn : ∀ y : Lp ℝ p μ, 0 ≤ y → 0 ≤ φ y := fun y hy ↦ by
    by_contra! hy_neg
    obtain ⟨k, hk⟩ := exists_nat_gt (-u / (-φ y))
    have h1 := hgt ((k : ℝ) • y) (lp_smul_nonneg (Nat.cast_nonneg k) hy)
    rw [map_smul, smul_eq_mul] at h1; linarith [(div_lt_iff₀ (neg_pos.mpr hy_neg)).mp hk]
  have hint := intervalIntegral.integral_nonneg (μ := volume) hab
    fun s hs ↦ hφ_nn (w s) (hnn s hs)
  rw [φ.intervalIntegral_comp_comm (hw.intervalIntegrable_of_Icc hab)] at hint; linarith

private lemma intervalIntegral_lp_le_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ} (hab : a ≤ b) {u₁ u₂ : ℝ → Lp ℝ p μ}
    (hu₁ : ContinuousOn u₁ (Icc a b)) (hu₂ : ContinuousOn u₂ (Icc a b))
    (hle : ∀ s ∈ Icc a b, u₁ s ≤ u₂ s) : ∫ s in a..b, u₁ s ≤ ∫ s in a..b, u₂ s := by
  have hnn := intervalIntegral_nonneg_of_continuousOn_lp hab (hu₂.sub hu₁)
    fun s hs ↦ sub_nonneg.mpr (hle s hs)
  change 0 ≤ ∫ s in a..b, (u₂ s - u₁ s) at hnn
  rw [intervalIntegral.integral_sub (hu₂.intervalIntegrable_of_Icc hab)
    (hu₁.intervalIntegrable_of_Icc hab)] at hnn
  exact sub_nonneg.mp hnn

private lemma finset_weighted_ell_p_le_of_rat_duality {M : ℕ} {δ r q : ℝ} (hδ : 0 < δ)
    (hr : 1 < r) (hrq : r.HolderConjugate q) {v : ℕ → ℝ} (hv : ∀ m < M, 0 ≤ v m) {Y : ℝ}
    (hY : 0 ≤ Y)
    (hrat : ∀ c : Fin M → ℚ, (∀ m : Fin M, 0 ≤ c m) →
      ∑ m : Fin M, δ * ((c m : ℝ) ^ q) ≤ 1 →
      ∑ m : Fin M, δ * (c m : ℝ) * v m.1 ≤ Y) :
    (∑ m ∈ Finset.range M, δ * v m ^ r) ^ (1 / r) ≤ Y := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hq_pos : 0 < q := hrq.symm.pos
  set S : ℝ := ∑ m ∈ Finset.range M, δ * v m ^ r
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun m hm ↦
    mul_nonneg hδ.le (Real.rpow_nonneg (hv m (Finset.mem_range.mp hm)) r)
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · rw [← hS0, Real.zero_rpow (one_div_ne_zero hr_pos.ne')]; exact hY
  · by_contra! hgt
    let B : ℝ := S ^ (1 / r)
    have hB_pos : 0 < B := Real.rpow_pos_of_pos hS_pos _
    have hBp : B ^ r = S := by
      dsimp [B]; rw [← Real.rpow_mul hS_nn, one_div_mul_cancel hr_pos.ne', Real.rpow_one]
    let c_real : Fin M → ℝ := fun m ↦ (v m.1 / B) ^ (r - 1)
    have hc_nn : ∀ m : Fin M, 0 ≤ c_real m := fun m ↦
      Real.rpow_nonneg (div_nonneg (hv m.1 m.2) hB_pos.le) _
    have hc_norm : ∑ m : Fin M, δ * (c_real m ^ q) = 1 := by
      have h1 : ∀ m : Fin M, c_real m ^ q = v m.1 ^ r / S := fun m ↦ by
        dsimp [c_real]
        rw [← Real.rpow_mul (div_nonneg (hv m.1 m.2) hB_pos.le), hrq.sub_one_mul_conj,
          Real.div_rpow (hv m.1 m.2) hB_pos.le, hBp]
      simp_rw [h1, ← mul_div_assoc, ← Finset.sum_div,
        Fin.sum_univ_eq_sum_range (fun m ↦ δ * v m ^ r) M]
      exact div_self hS_pos.ne'
    have hc_pair : ∑ m : Fin M, δ * c_real m * v m.1 = B := by
      have h1 : ∀ m : Fin M, c_real m * v m.1 = v m.1 ^ r / B ^ (r - 1) := fun m ↦ by
        dsimp [c_real]
        rcases eq_or_lt_of_le (hv m.1 m.2) with hv0 | hv_pos
        · simp [← hv0, hr_pos.ne', (sub_pos.mpr hr).ne']
        · rw [Real.div_rpow hv_pos.le hB_pos.le, div_mul_eq_mul_div,
            ← Real.rpow_add_one hv_pos.ne', sub_add_cancel]
      calc ∑ m : Fin M, δ * c_real m * v m.1
          = (∑ m : Fin M, δ * v m.1 ^ r) / B ^ (r - 1) := by
            simp_rw [mul_assoc, h1, ← mul_div_assoc, ← Finset.sum_div]
        _ = B ^ r / B ^ (r - 1) := by
            rw [Fin.sum_univ_eq_sum_range (fun m ↦ δ * v m ^ r) M, hBp]
        _ = B := by rw [← Real.rpow_sub hB_pos, sub_sub_cancel, Real.rpow_one]
    let Vmax : ℝ := 1 + ∑ m : Fin M, δ * v m.1
    have hVmax_pos : 0 < Vmax := add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun m _ ↦ mul_nonneg hδ.le (hv m.1 m.2))
    let ε : ℝ := (B - Y) / (2 * Vmax)
    have hε_pos : 0 < ε := div_pos (sub_pos.mpr hgt) (by positivity)
    have hrat_approx : ∀ m : Fin M, ∃ qm : ℚ, 0 ≤ qm ∧ (qm : ℝ) ≤ c_real m ∧
        c_real m - ε ≤ (qm : ℝ) := fun m ↦ by
      rcases le_or_gt (c_real m) ε with hle | hgt_m
      · exact ⟨0, le_rfl, by simpa using hc_nn m, by simpa using sub_nonpos.mpr hle⟩
      · obtain ⟨qm, hqm1, hqm2⟩ := exists_rat_btwn (sub_lt_self (c_real m) hε_pos)
        exact ⟨qm, Rat.cast_nonneg.mp ((sub_pos.mpr hgt_m).trans hqm1).le, hqm2.le, hqm1.le⟩
    choose q_tup hq_nn hq_le hq_ge using hrat_approx
    have hq_norm : ∑ m : Fin M, δ * ((q_tup m : ℝ) ^ q) ≤ 1 := by
      rw [← hc_norm]
      exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Rat.cast_nonneg.mpr (hq_nn m)) (hq_le m) hq_pos.le) hδ.le
    have hq_pair_le := hrat q_tup hq_nn hq_norm
    have hdiff : B - ∑ m : Fin M, δ * (q_tup m : ℝ) * v m.1 ≤ (B - Y) / 2 := by
      calc B - ∑ m : Fin M, δ * (q_tup m : ℝ) * v m.1
          = ∑ m : Fin M, (c_real m - (q_tup m : ℝ)) * (δ * v m.1) := by
            rw [← hc_pair, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun m _ ↦ by ring
        _ ≤ ε * ∑ m : Fin M, δ * v m.1 := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right
              (by linarith [hq_ge m]) (mul_nonneg hδ.le (hv m.1 m.2))
        _ ≤ ε * Vmax := mul_le_mul_of_nonneg_left (by dsimp [Vmax]; linarith) hε_pos.le
        _ = (B - Y) / 2 := by dsimp [ε]; field_simp [hVmax_pos.ne']
    linarith

private lemma norm_ofRealCLM_compLpL {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hptop : p ≠ ∞) (y : Lp ℝ p μ) :
    ‖Complex.ofRealCLM.compLpL p μ y‖ = ‖y‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hint_eq : (∫ ω, ‖(Complex.ofRealCLM.compLpL p μ y) ω‖ ^ p.toReal ∂μ) =
      ∫ ω, ‖y ω‖ ^ p.toReal ∂μ := integral_congr_ae (by
    filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM (p := p) (μ := μ) y]
      with ω hω; rw [hω, Complex.ofRealCLM_apply, Complex.norm_real])
  have hrpow_eq : ‖Complex.ofRealCLM.compLpL p μ y‖ ^ p.toReal = ‖y‖ ^ p.toReal := by
    rw [← MeasureTheory.Lp.integral_norm_rpow_eq_norm_rpow hp0 hptop _,
      ← MeasureTheory.Lp.integral_norm_rpow_eq_norm_rpow hp0 hptop y, hint_eq]
  rw [← Real.rpow_rpow_inv (norm_nonneg (Complex.ofRealCLM.compLpL p μ y)) hr_pos.ne', hrpow_eq,
    Real.rpow_rpow_inv (norm_nonneg y) hr_pos.ne']

private lemma lp_cone_ofReal_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {y : Lp ℝ p μ} (hy : 0 ≤ y) :
    ∀ᵐ ω' ∂μ, (Complex.ofRealCLM.compLpL p μ y ω').im = 0 ∧
      0 ≤ (Complex.ofRealCLM.compLpL p μ y ω').re := by
  filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM (p := p) (μ := μ) y,
    (Lp.coeFn_nonneg y).mpr hy] with ω' h1 h2
  rw [h1, Complex.ofRealCLM_apply]; exact ⟨Complex.ofReal_im _, by simpa using h2⟩

private lemma lp_cone_lift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hptop : p ≠ ∞) {f : Lp ℂ p μ}
    (hf : ∀ᵐ ω' ∂μ, (f ω').im = 0 ∧ 0 ≤ (f ω').re) :
    0 ≤ Complex.reCLM.compLpL p μ f ∧
      Complex.ofRealCLM.compLpL p μ (Complex.reCLM.compLpL p μ f) = f ∧
      ‖Complex.reCLM.compLpL p μ f‖ = ‖f‖ := by
  have hnn : 0 ≤ Complex.reCLM.compLpL p μ f := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.reCLM (p := p) (μ := μ) f, hf]
      with ω' h1 h2; change (0 : ℝ) ≤ (Complex.reCLM.compLpL p μ f) ω'
    rw [h1, Complex.reCLM_apply]; exact h2.2
  have hι : Complex.ofRealCLM.compLpL p μ (Complex.reCLM.compLpL p μ f) = f := by
    ext1
    filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM (p := p) (μ := μ)
        (Complex.reCLM.compLpL p μ f),
      ContinuousLinearMap.coeFn_compLpL Complex.reCLM (p := p) (μ := μ) f, hf] with ω' h1 h2 h3
    rw [h1, h2, Complex.ofRealCLM_apply, Complex.reCLM_apply]; exact Complex.ext rfl h3.1.symm
  exact ⟨hnn, hι, by rw [← norm_ofRealCLM_compLpL hptop (Complex.reCLM.compLpL p μ f), hι]⟩

private lemma lp_complex_decomp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (z : Lp ℂ p μ) :
    ∃ a b c d : Lp ℝ p μ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
      ‖a‖ ≤ ‖z‖ ∧ ‖b‖ ≤ ‖z‖ ∧ ‖c‖ ≤ ‖z‖ ∧ ‖d‖ ≤ ‖z‖ ∧
      z = (Complex.ofRealCLM.compLpL p μ a - Complex.ofRealCLM.compLpL p μ b) +
        Complex.I • (Complex.ofRealCLM.compLpL p μ c - Complex.ofRealCLM.compLpL p μ d) := by
  let ure := Complex.reCLM.compLpL p μ z
  let uim := Complex.imCLM.compLpL p μ z
  have hop : ∀ (L : ℂ →L[ℝ] ℝ), (∀ w, ‖L w‖ ≤ ‖w‖) → ‖L.compLpL p μ z‖ ≤ ‖z‖ := fun L hL ↦
    ((L.compLpL p μ).le_opNorm z).trans ((mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.norm_compLpL_le L).trans
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by simpa using hL w))
      (norm_nonneg z)).trans_eq (one_mul _))
  have hre_le := hop Complex.reCLM Complex.abs_re_le_norm
  have him_le := hop Complex.imCLM Complex.abs_im_le_norm
  have hpos_le : ∀ u : Lp ℝ p μ, ‖u⁺‖ ≤ ‖u‖ := fun u ↦ (norm_le_norm_of_nonneg_of_le
    (posPart_nonneg u) (posPart_def u ▸ sup_le (le_abs_self u) (abs_nonneg u))).trans_eq
    (norm_abs_eq_norm u)
  have hneg_le : ∀ u : Lp ℝ p μ, ‖u⁻‖ ≤ ‖u‖ := fun u ↦ (norm_le_norm_of_nonneg_of_le
    (negPart_nonneg u) (negPart_def u ▸ sup_le (neg_le_abs u) (abs_nonneg u))).trans_eq
    (norm_abs_eq_norm u)
  refine ⟨ure⁺, ure⁻, uim⁺, uim⁻, posPart_nonneg _, negPart_nonneg _, posPart_nonneg _,
    negPart_nonneg _, (hpos_le _).trans hre_le, (hneg_le _).trans hre_le,
    (hpos_le _).trans him_le, (hneg_le _).trans him_le, ?_⟩
  rw [← map_sub, posPart_sub_negPart, ← map_sub, posPart_sub_negPart]; ext1
  filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLpL p μ ure)
      (Complex.I • Complex.ofRealCLM.compLpL p μ uim),
    Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLpL p μ uim),
    ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM (p := p) (μ := μ) ure,
    ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM (p := p) (μ := μ) uim,
    ContinuousLinearMap.coeFn_compLpL Complex.reCLM (p := p) (μ := μ) z,
    ContinuousLinearMap.coeFn_compLpL Complex.imCLM (p := p) (μ := μ) z]
    with ω' hadd hsmul h1 h2 hre him
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, h1, h2, hre, him,
    Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    mul_comm Complex.I, Complex.re_add_im]

private lemma lp_complex_linear_rpow_four_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞) (L : Lp ℂ p μ →L[ℝ] Lp ℂ p μ)
    (hI : ∀ w : Lp ℂ p μ, L (Complex.I • w) = Complex.I • L w) {a b c d : Lp ℝ p μ}
    {z : Lp ℂ p μ}
    (hz : z = (Complex.ofRealCLM.compLpL p μ a - Complex.ofRealCLM.compLpL p μ b) +
      Complex.I • (Complex.ofRealCLM.compLpL p μ c - Complex.ofRealCLM.compLpL p μ d)) :
    ‖L z‖ ^ p.toReal ≤ (4 : ℝ) ^ p.toReal *
      (‖L (Complex.ofRealCLM.compLpL p μ a)‖ ^ p.toReal +
       ‖L (Complex.ofRealCLM.compLpL p μ b)‖ ^ p.toReal +
       ‖L (Complex.ofRealCLM.compLpL p μ c)‖ ^ p.toReal +
       ‖L (Complex.ofRealCLM.compLpL p μ d)‖ ^ p.toReal) := by
  have hr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop (Fact.out : 1 ≤ p)
  let ι := Complex.ofRealCLM.compLpL p μ
  have hsplit : L z = (L (ι a) - L (ι b)) + Complex.I • (L (ι c) - L (ι d)) := by
    conv_lhs => rw [hz]; simp only [map_add, map_sub, hI]
  have htri : ‖L z‖ ≤ ‖L (ι a)‖ + ‖L (ι b)‖ + ‖L (ι c)‖ + ‖L (ι d)‖ := by
    rw [hsplit]
    have h1 := norm_add_le (L (ι a) - L (ι b)) (Complex.I • (L (ι c) - L (ι d)))
    rw [norm_smul, Complex.norm_I, one_mul] at h1
    linarith [norm_sub_le (L (ι a)) (L (ι b)), norm_sub_le (L (ι c)) (L (ι d))]
  exact (Real.rpow_le_rpow (norm_nonneg _) htri (zero_le_one.trans hr1)).trans
    (rpow_four_le_mul (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hr1)

private lemma lp_coeFn_finset_sum_smul {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} (s : Finset ι) (c : ι → ℝ) (v : ι → Lp ℝ p μ) :
    ∀ᵐ ω' ∂μ, (∑ j ∈ s, c j • v j) ω' = ∑ j ∈ s, c j * v j ω' := by
  classical
  induction s using Finset.induction with
  | empty => filter_upwards [Lp.coeFn_zero ℝ p μ] with ω' h0; simpa using h0
  | insert j s hj ih =>
    filter_upwards [Lp.coeFn_add (c j • v j) (∑ i ∈ s, c i • v i),
      Lp.coeFn_smul (c j) (v j), ih] with ω' hadd hsmul hih
    rw [Finset.sum_insert hj, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul,
      hih, Finset.sum_insert hj]

private lemma lp_finset_weighted_norm_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (hr_gt1 : 1 < p.toReal) {q_real : ℝ} (hrq : p.toReal.HolderConjugate q_real)
    {M : ℕ} {δ : ℝ} (hδ : 0 < δ) {w : ℕ → Lp ℝ p μ} (hw_nn : ∀ m < M, 0 ≤ w m)
    {Y : Lp ℝ p μ} (hY_nn : 0 ≤ Y)
    (hrat_order : ∀ c : Fin M → ℚ, (∀ m : Fin M, 0 ≤ c m) →
      ∑ m : Fin M, δ * (c m : ℝ) ^ q_real ≤ 1 →
      ∑ m : Fin M, (δ * (c m : ℝ)) • w m.1 ≤ Y) :
    ∑ m ∈ Finset.range M, δ * ‖w m‖ ^ p.toReal ≤ ‖Y‖ ^ p.toReal := by
  have hr_pos : 0 < p.toReal := zero_lt_one.trans hr_gt1
  have hrat_ae : ∀ᵐ ω' ∂μ, ∀ c : Fin M → ℚ, (∀ m : Fin M, 0 ≤ c m) →
      ∑ m : Fin M, δ * ((c m : ℝ) ^ q_real) ≤ 1 →
      ∑ m : Fin M, δ * (c m : ℝ) * w m.1 ω' ≤ Y ω' := ae_all_iff.mpr fun c ↦ by
    by_cases hc : (∀ m : Fin M, 0 ≤ c m) ∧ ∑ m : Fin M, δ * ((c m : ℝ) ^ q_real) ≤ 1
    · filter_upwards [(Lp.coeFn_le _ _).mpr (hrat_order c hc.1 hc.2),
        lp_coeFn_finset_sum_smul (Finset.univ : Finset (Fin M))
          (fun m ↦ δ * (c m : ℝ)) (fun m ↦ w m.1)] with ω' hle hsum_ω' _ _
      rwa [← hsum_ω']
    · exact ae_of_all _ fun _ hc₁ hc₂ ↦ (hc ⟨hc₁, hc₂⟩).elim
  have hw_ae : ∀ᵐ ω' ∂μ, ∀ m : Fin M, 0 ≤ w m.1 ω' :=
    ae_all_iff.mpr fun m ↦ (Lp.coeFn_nonneg (w m.1)).mpr (hw_nn m.1 m.2)
  have hpoint_rpow : ∀ᵐ ω' ∂μ,
      ∑ m ∈ Finset.range M, δ * ‖w m ω'‖ ^ p.toReal ≤ ‖Y ω'‖ ^ p.toReal := by
    filter_upwards [hrat_ae, hw_ae, (Lp.coeFn_nonneg Y).mpr hY_nn] with ω' hrat_ω' hw_ω' hY_ω'
    have hv_nn : ∀ m < M, 0 ≤ w m ω' := fun m hm ↦ hw_ω' ⟨m, hm⟩
    have hduality := finset_weighted_ell_p_le_of_rat_duality hδ hr_gt1 hrq hv_nn hY_ω' hrat_ω'
    have hsum_nn : 0 ≤ ∑ m ∈ Finset.range M, δ * w m ω' ^ p.toReal :=
      Finset.sum_nonneg fun m hm ↦
        mul_nonneg hδ.le (Real.rpow_nonneg (hv_nn m (Finset.mem_range.mp hm)) _)
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn _) hduality hr_pos.le
    rw [← Real.rpow_mul hsum_nn, one_div_mul_cancel hr_pos.ne', Real.rpow_one] at hrpow
    calc ∑ m ∈ Finset.range M, δ * ‖w m ω'‖ ^ p.toReal
        = ∑ m ∈ Finset.range M, δ * w m ω' ^ p.toReal := Finset.sum_congr rfl fun m hm ↦ by
          rw [Real.norm_of_nonneg (hv_nn m (Finset.mem_range.mp hm))]
      _ ≤ Y ω' ^ p.toReal := hrpow
      _ = ‖Y ω'‖ ^ p.toReal := by rw [Real.norm_of_nonneg hY_ω']
  have hint_w : ∀ m ∈ Finset.range M,
      Integrable (fun ω' ↦ δ * ‖w m ω'‖ ^ p.toReal) μ := fun m _ ↦
    ((memLp_one_iff_integrable.mp ((Lp.memLp (w m)).norm_rpow hp0 hptop)).const_mul δ)
  have hint_sum := integral_mono_ae (integrable_finsetSum (Finset.range M) hint_w)
    (memLp_one_iff_integrable.mp ((Lp.memLp Y).norm_rpow hp0 hptop)) hpoint_rpow
  rw [integral_finsetSum (Finset.range M) hint_w,
    MeasureTheory.Lp.integral_norm_rpow_eq_norm_rpow hp0 hptop Y] at hint_sum
  simpa only [integral_const_mul,
    MeasureTheory.Lp.integral_norm_rpow_eq_norm_rpow hp0 hptop] using hint_sum

private noncomputable def l1IntegralCLM {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    Lp ℝ 1 μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ ω', f ω' ∂μ
      map_add' := fun f₁ f₂ ↦ by
        rw [← integral_add (memLp_one_iff_integrable.mp (Lp.memLp f₁))
          (memLp_one_iff_integrable.mp (Lp.memLp f₂))]
        exact integral_congr_ae (Lp.coeFn_add f₁ f₂)
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← integral_smul]; exact integral_congr_ae (Lp.coeFn_smul c f) }
    1 fun f ↦ by
      rw [Real.norm_eq_abs, one_mul, MeasureTheory.L1.norm_eq_integral_norm]
      exact abs_integral_le_integral_abs

private lemma l1_intervalIntegral_norm_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : StronglyContinuousSemigroup (Lp ℂ 1 μ)} {a b : ℝ} (hab : a ≤ b) {y : Lp ℝ 1 μ}
    (hcone : ∀ s : ℝ, a ≤ s → ∀ᵐ ω' ∂μ,
      (S.realOperator s (Complex.ofRealCLM.compLpL 1 μ y) ω').im = 0 ∧
        0 ≤ (S.realOperator s (Complex.ofRealCLM.compLpL 1 μ y) ω').re) :
    ∫ s in a..b, ‖S.realOperator s (Complex.ofRealCLM.compLpL 1 μ y)‖ =
      ‖(∫ s in (0 : ℝ)..b, S.realOperator s (Complex.ofRealCLM.compLpL 1 μ y)) -
        (∫ s in (0 : ℝ)..a, S.realOperator s (Complex.ofRealCLM.compLpL 1 μ y))‖ := by
  let ι := Complex.ofRealCLM.compLpL 1 μ
  let Tpos : ℝ → Lp ℝ 1 μ := fun s ↦ Complex.reCLM.compLpL 1 μ (S.realOperator s (ι y))
  have hTpos_cont : Continuous Tpos :=
    (Complex.reCLM.compLpL 1 μ).continuous.comp (S.continuous_realOperator_apply (ι y))
  have hlhs : ∀ s, a ≤ s → 0 ≤ Tpos s ∧ ι (Tpos s) = S.realOperator s (ι y) ∧
      ‖Tpos s‖ = ‖S.realOperator s (ι y)‖ := fun s hs ↦
    lp_cone_lift ENNReal.one_ne_top (hcone s hs)
  have hY_nn : 0 ≤ ∫ s in a..b, Tpos s := intervalIntegral_nonneg_of_continuousOn_lp hab
    hTpos_cont.continuousOn fun s hs ↦ (hlhs s hs.1).1
  have hcongr : ∀ s ∈ uIcc a b, ‖S.realOperator s (ι y)‖ = l1IntegralCLM μ (Tpos s) :=
    fun s hs ↦ by
      rw [uIcc_of_le hab] at hs
      rw [← (hlhs s hs.1).2.2, MeasureTheory.L1.norm_eq_integral_of_nonneg (hlhs s hs.1).1]; rfl
  have hint_eq : ∫ s in a..b, ‖S.realOperator s (ι y)‖ = ‖∫ s in a..b, Tpos s‖ := by
    rw [intervalIntegral.integral_congr hcongr,
      (l1IntegralCLM μ).intervalIntegral_comp_comm (hTpos_cont.intervalIntegrable a b)]
    exact (MeasureTheory.L1.norm_eq_integral_of_nonneg hY_nn).symm
  have hι_int : ι (∫ s in a..b, Tpos s) = (∫ s in (0 : ℝ)..b, S.realOperator s (ι y)) -
      (∫ s in (0 : ℝ)..a, S.realOperator s (ι y)) := by
    have hcongr_l1 : ∫ s in a..b, ι (Tpos s) = ∫ s in a..b, S.realOperator s (ι y) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hab] at hs; exact (hlhs s hs.1).2.1
    rw [← ι.intervalIntegral_comp_comm (hTpos_cont.intervalIntegrable a b), hcongr_l1,
      ← intervalIntegral.integral_add_adjacent_intervals
        ((S.continuous_realOperator_apply (ι y)).intervalIntegrable (μ := volume) 0 a)
        ((S.continuous_realOperator_apply (ι y)).intervalIntegrable (μ := volume) a b),
      add_sub_cancel_left]
  rw [hint_eq, ← norm_ofRealCLM_compLpL ENNReal.one_ne_top (∫ s in a..b, Tpos s), hι_int]

private lemma semigroup_real_to_complex_integral_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞)
    {S : StronglyContinuousSemigroup (Lp ℂ p μ)} (hS : S.IsComplexLinear)
    {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hcone : ∀ y : Lp ℝ p μ, 0 ≤ y →
      ∫ s in (0 : ℝ)..t, ‖S.realOperator s (Complex.ofRealCLM.compLpL p μ y)‖ ^ p.toReal ≤
        B * ‖y‖ ^ p.toReal) (z : Lp ℂ p μ) :
    ∫ s in (0 : ℝ)..t, ‖S.realOperator s z‖ ^ p.toReal ≤
      (4 : ℝ) ^ (p.toReal + 1) * B * ‖z‖ ^ p.toReal := by
  have hr_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hptop
  let ι := Complex.ofRealCLM.compLpL p μ
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hna, hnb, hnc, hnd, hz_eq⟩ := lp_complex_decomp z
  have hpt : ∀ s : ℝ, ‖S.realOperator s z‖ ^ p.toReal ≤ (4 : ℝ) ^ p.toReal *
      (‖S.realOperator s (ι a)‖ ^ p.toReal + ‖S.realOperator s (ι b)‖ ^ p.toReal +
        ‖S.realOperator s (ι c)‖ ^ p.toReal + ‖S.realOperator s (ι d)‖ ^ p.toReal) := fun s ↦
    lp_complex_linear_rpow_four_le hptop (S.realOperator s)
      (fun w ↦ by rw [S.realOperator_def]; exact hS.map_smul s.toNNReal Complex.I w) hz_eq
  have hint_orb : ∀ y : Lp ℝ p μ, IntervalIntegrable
      (fun s : ℝ ↦ ‖S.realOperator s (ι y)‖ ^ p.toReal) volume 0 t := fun y ↦
    ((S.continuous_realOperator_apply (ι y)).norm.rpow_const
      fun _ ↦ Or.inr hr_pos.le).intervalIntegrable 0 t
  calc ∫ s in (0 : ℝ)..t, ‖S.realOperator s z‖ ^ p.toReal
      ≤ ∫ s in (0 : ℝ)..t, (4 : ℝ) ^ p.toReal * (‖S.realOperator s (ι a)‖ ^ p.toReal +
          ‖S.realOperator s (ι b)‖ ^ p.toReal + ‖S.realOperator s (ι c)‖ ^ p.toReal +
          ‖S.realOperator s (ι d)‖ ^ p.toReal) :=
        intervalIntegral.integral_mono_on ht
          (((S.continuous_realOperator_apply z).norm.rpow_const
            fun _ ↦ Or.inr hr_pos.le).intervalIntegrable 0 t)
          ((((((hint_orb a).add (hint_orb b)).add (hint_orb c)).add (hint_orb d)).const_mul _))
          fun s _ ↦ hpt s
    _ = (4 : ℝ) ^ p.toReal * ((∫ s in (0 : ℝ)..t, ‖S.realOperator s (ι a)‖ ^ p.toReal) +
          (∫ s in (0 : ℝ)..t, ‖S.realOperator s (ι b)‖ ^ p.toReal) +
          (∫ s in (0 : ℝ)..t, ‖S.realOperator s (ι c)‖ ^ p.toReal) +
          (∫ s in (0 : ℝ)..t, ‖S.realOperator s (ι d)‖ ^ p.toReal)) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (((hint_orb a).add (hint_orb b)).add (hint_orb c))
            (hint_orb d),
          intervalIntegral.integral_add ((hint_orb a).add (hint_orb b)) (hint_orb c),
          intervalIntegral.integral_add (hint_orb a) (hint_orb b)]
    _ ≤ (4 : ℝ) ^ p.toReal * (B * ‖a‖ ^ p.toReal + B * ‖b‖ ^ p.toReal +
          B * ‖c‖ ^ p.toReal + B * ‖d‖ ^ p.toReal) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (hcone a ha) (hcone b hb))
          (hcone c hc)) (hcone d hd)) (Real.rpow_nonneg (by positivity) _)
    _ ≤ (4 : ℝ) ^ (p.toReal + 1) * B * ‖z‖ ^ p.toReal :=
        four_rpow_add_le hr_pos.le hB (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
          (norm_nonneg _) hna hnb hnc hnd

private lemma norm_double_avg_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s δ C : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ → E}
    (hF : Continuous (Function.uncurry F))
    (hb : ∀ a ∈ Icc (s - δ) s, ∀ b ∈ Icc (0 : ℝ) δ, ‖F a b‖ ≤ C) :
    ‖(δ ^ 2)⁻¹ • ∫ a in (s - δ)..s, ∫ b in (0 : ℝ)..δ, F a b‖ ≤ C := by
  have hinner :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hF 0 δ
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  calc (δ ^ 2)⁻¹ * ‖∫ a in (s - δ)..s, ∫ b in (0 : ℝ)..δ, F a b‖
      ≤ (δ ^ 2)⁻¹ * ∫ a in (s - δ)..s, ‖∫ b in (0 : ℝ)..δ, F a b‖ :=
        mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm
          (by linarith)) (inv_nonneg.mpr (by positivity))
    _ ≤ (δ ^ 2)⁻¹ * ∫ _ in (s - δ)..s, δ * C := by
        refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by linarith)
          (hinner.norm.intervalIntegrable _ _) intervalIntegrable_const fun a ha ↦ ?_)
          (inv_nonneg.mpr (by positivity))
        calc ‖∫ b in (0 : ℝ)..δ, F a b‖ ≤ ∫ b in (0 : ℝ)..δ, ‖F a b‖ :=
              intervalIntegral.norm_integral_le_integral_norm hδ.le
          _ ≤ ∫ _ in (0 : ℝ)..δ, C := intervalIntegral.integral_mono_on hδ.le
              ((hF.comp (continuous_const.prodMk continuous_id)).norm.intervalIntegrable 0 δ)
              intervalIntegrable_const fun b hmem ↦ hb a ha b hmem
          _ = δ * C := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    _ = C := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel]; field_simp [hδ.ne']

private lemma vogt_pass_to_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a₀ t r B : ℝ} (hgt : a₀ < t) (hr_pos : 0 < r) {u : ℝ → E}
    (hu_cont : Continuous u)
    (hmesh : ∀ n : ℕ,
      let N : ℕ := n + 2
      let δ : ℝ := 1 / (N : ℝ)
      let M_N : ℕ := ⌊(t - a₀) * (N : ℝ)⌋₊
      let wtilde : ℕ → E := fun m ↦
        (δ ^ 2)⁻¹ • ∫ a in (a₀ + (m : ℝ) * δ - δ)..(a₀ + (m : ℝ) * δ),
          ∫ b in (0 : ℝ)..δ, u (a + b)
      ∑ m ∈ Finset.range M_N, δ * ‖wtilde m‖ ^ r ≤ B) :
    ∫ s in a₀..t, ‖u s‖ ^ r ≤ B := by
  obtain ⟨M_u, hM_u⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu_cont.continuousOn (s := Icc (a₀ - 1) (t + 1)))
  let B_u : ℝ := max M_u 1
  have hB_u_pos : 0 < B_u := zero_lt_one.trans_le (le_max_right _ _)
  have hu_le_B : ∀ s ∈ Icc (a₀ - 1) (t + 1), ‖u s‖ ≤ B_u := fun s hs ↦
    (hM_u s hs).trans (le_max_left _ _)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let ε₀ : ℝ := ε / (4 * (t - a₀) + 2)
  obtain ⟨η, hη_pos, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous ((continuous_id.rpow_const
      fun _ ↦ Or.inr hr_pos.le).continuousOn (s := Icc (0 : ℝ) B_u))) ε₀ (div_pos hε (by linarith))
  obtain ⟨δ₀, hδ₀_pos, hδ₀_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hu_cont.continuousOn (s := Icc (a₀ - 1) (t + 1)))) (η / 2) (half_pos hη_pos)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (lt_min hδ₀_pos zero_lt_one)
    (div_pos hε (by positivity : 0 < 2 * B_u ^ r + 1)))
  let N : ℕ := n + 2
  let δ : ℝ := 1 / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hδ_pos : 0 < δ := div_pos zero_lt_one hN_pos
  have hδ_lt : δ < min (min δ₀ 1) (ε / (2 * B_u ^ r + 1)) :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by dsimp [N]; push_cast; linarith)) hn
  have hδ_lt_one : δ < 1 := hδ_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_lt_ε : δ < ε / (2 * B_u ^ r + 1) := hδ_lt.trans_le (min_le_right _ _)
  have hNδ : (N : ℝ) * δ = 1 := mul_one_div_cancel hN_pos.ne'
  let M_N : ℕ := ⌊(t - a₀) * (N : ℝ)⌋₊
  let s_pt : ℕ → ℝ := fun m ↦ a₀ + (m : ℝ) * δ
  let wtilde : ℕ → E := fun m ↦
    (δ ^ 2)⁻¹ • ∫ a in (s_pt m - δ)..s_pt m, ∫ b in (0 : ℝ)..δ, u (a + b)
  have hMN_δ_le : (M_N : ℝ) * δ ≤ t - a₀ :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg (sub_nonneg.mpr hgt.le) hN_pos.le))
      hδ_pos.le).trans_eq (by rw [mul_assoc, hNδ, mul_one])
  have hs_pt_mem : ∀ m ≤ M_N, s_pt m ∈ Icc a₀ t := fun m hm ↦ ⟨by
      dsimp [s_pt]; linarith [mul_nonneg (Nat.cast_nonneg m) hδ_pos.le],
    by have : (m : ℝ) ≤ (M_N : ℝ) := by exact_mod_cast hm
       dsimp [s_pt]; nlinarith [hδ_pos]⟩
  have hs_pt_big : ∀ s ∈ Icc a₀ t, s ∈ Icc (a₀ - 1) (t + 1) := fun _ hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcont_add : Continuous (Function.uncurry fun a b ↦ u (a + b)) := by fun_prop
  have hwtilde_norm_le : ∀ m < M_N, ‖wtilde m‖ ≤ B_u := fun m hm ↦
    norm_double_avg_le hδ_pos hcont_add fun a ha b hb ↦
      hu_le_B (a + b) ⟨by linarith [ha.1, hb.1, (hs_pt_mem m hm.le).1, hδ_lt_one],
        by linarith [ha.2, hb.2, (hs_pt_mem m hm.le).2, hδ_lt_one]⟩
  have hr_uc : ∀ {x y : ℝ}, 0 ≤ x → x ≤ B_u → 0 ≤ y → y ≤ B_u → dist x y < η →
      |x ^ r - y ^ r| < ε₀ := fun hx0 hxB hy0 hyB hd ↦ by
    simpa only [id, Real.dist_eq] using hη_uc _ ⟨hx0, hxB⟩ _ ⟨hy0, hyB⟩ hd
  have hwtilde_err : ∀ m < M_N, |‖wtilde m‖ ^ r - ‖u (s_pt m)‖ ^ r| < ε₀ := fun m hm ↦ by
    have hsm := hs_pt_mem m hm.le
    have hdiff_eq : wtilde m - u (s_pt m) = (δ ^ 2)⁻¹ • ∫ a in (s_pt m - δ)..s_pt m,
        ∫ b in (0 : ℝ)..δ, (u (a + b) - u (s_pt m)) := by
      have hconst_w : (δ ^ 2)⁻¹ • ∫ _ in (s_pt m - δ)..s_pt m,
          ∫ _ in (0 : ℝ)..δ, u (s_pt m) = u (s_pt m) := by
        rw [intervalIntegral.integral_const, intervalIntegral.integral_const, sub_zero,
          sub_sub_cancel, smul_smul, smul_smul,
          show (δ ^ 2)⁻¹ * δ * δ = 1 by field_simp [hδ_pos.ne'], one_smul]
      conv_lhs => rw [← hconst_w]; dsimp [wtilde]
      rw [← smul_sub, ← intervalIntegral.integral_sub
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
          hcont_add 0 δ).intervalIntegrable _ _) intervalIntegrable_const]
      congr 1; refine intervalIntegral.integral_congr fun a _ ↦ ?_
      rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun b : ℝ ↦ u (a + b)).intervalIntegrable 0 δ)
        intervalIntegrable_const]
    have hdiff_norm : ‖wtilde m - u (s_pt m)‖ ≤ η / 2 := by
      rw [hdiff_eq]; refine norm_double_avg_le hδ_pos (by fun_prop) fun a ha b hb ↦ ?_
      rw [← dist_eq_norm]
      refine (hδ₀_uc (a + b) ⟨by linarith [ha.1, hb.1, hsm.1, hδ_lt_one],
        by linarith [ha.2, hb.2, hsm.2, hδ_lt_one]⟩ (s_pt m) (hs_pt_big _ hsm) ?_).le
      rw [Real.dist_eq, abs_lt]
      have hδ_lt_δ₀ : δ < δ₀ := hδ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      exact ⟨by linarith [ha.1, hb.1, hδ_lt_δ₀], by linarith [ha.2, hb.2, hδ_lt_δ₀]⟩
    refine hr_uc (norm_nonneg _) (hwtilde_norm_le m hm) (norm_nonneg _)
      (hu_le_B _ (hs_pt_big _ hsm)) ?_
    rw [Real.dist_eq]
    exact (abs_norm_sub_norm_le _ _).trans_lt (hdiff_norm.trans_lt (half_lt_self hη_pos))
  have hu_err : ∀ m < M_N, ∀ s ∈ Icc (s_pt m) (s_pt (m + 1)),
      ‖u s‖ ^ r ≤ ‖wtilde m‖ ^ r + 2 * ε₀ := fun m hm s hs ↦ by
    have hsm := hs_pt_mem m hm.le
    have hstep : s_pt (m + 1) = s_pt m + δ := by dsimp [s_pt]; push_cast; ring
    have hs_mem : s ∈ Icc (a₀ - 1) (t + 1) :=
      ⟨by linarith [hs.1, hsm.1], hs.2.trans (by linarith [hstep, hsm.2, hδ_lt_one])⟩
    have hdu : dist ‖u s‖ ‖u (s_pt m)‖ < η := by
      rw [Real.dist_eq]; refine (abs_norm_sub_norm_le _ _).trans_lt ?_; rw [← dist_eq_norm]
      have hδ_lt_δ₀ : δ < δ₀ := hδ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      exact (hδ₀_uc s hs_mem (s_pt m) (hs_pt_big _ hsm) (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2, hstep, hδ_lt_δ₀])).trans (half_lt_self hη_pos)
    linarith [(abs_lt.mp (hr_uc (norm_nonneg _) (hu_le_B s hs_mem) (norm_nonneg _)
      (hu_le_B _ (hs_pt_big _ hsm)) hdu)).2, (abs_lt.mp (hwtilde_err m hm)).1]
  have hu_rpow_int := fun a b : ℝ ↦
    (hu_cont.norm.rpow_const fun _ ↦ Or.inr hr_pos.le).intervalIntegrable (μ := volume) a b
  have hsum_step : ∑ m ∈ Finset.range M_N, ∫ s in s_pt m..s_pt (m + 1), ‖u s‖ ^ r ≤
      (∑ m ∈ Finset.range M_N, δ * ‖wtilde m‖ ^ r) + (t - a₀) * (2 * ε₀) := by
    calc ∑ m ∈ Finset.range M_N, ∫ s in s_pt m..s_pt (m + 1), ‖u s‖ ^ r
        ≤ ∑ m ∈ Finset.range M_N, ∫ _ in s_pt m..s_pt (m + 1), (‖wtilde m‖ ^ r + 2 * ε₀) :=
          Finset.sum_le_sum fun m hm ↦ intervalIntegral.integral_mono_on
            (by dsimp [s_pt]; push_cast; linarith [hδ_pos]) (hu_rpow_int _ _)
            intervalIntegrable_const fun s hs ↦ hu_err m (Finset.mem_range.mp hm) s hs
      _ = (∑ m ∈ Finset.range M_N, δ * ‖wtilde m‖ ^ r) + (M_N : ℝ) * δ * (2 * ε₀) := by
          have hterm : ∀ m, ∫ _ in s_pt m..s_pt (m + 1), (‖wtilde m‖ ^ r + 2 * ε₀) =
              δ * ‖wtilde m‖ ^ r + δ * (2 * ε₀) := fun m ↦ by
            rw [intervalIntegral.integral_const, smul_eq_mul,
              show s_pt (m + 1) - s_pt m = δ by dsimp [s_pt]; push_cast; ring]; ring
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ (∑ m ∈ Finset.range M_N, δ * ‖wtilde m‖ ^ r) + (t - a₀) * (2 * ε₀) := by gcongr
  have htail_rem : ∫ s in s_pt M_N..t, ‖u s‖ ^ r < ε / 2 := by
    have ht_sub : t - s_pt M_N < δ := by
      have := (show t - a₀ = ((t - a₀) * (N : ℝ)) * δ by rw [mul_assoc, hNδ, mul_one]).trans_lt
        (mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hδ_pos)
      dsimp [s_pt]; linarith
    have hrem_le : ∫ s in s_pt M_N..t, ‖u s‖ ^ r ≤ (t - s_pt M_N) * B_u ^ r :=
      (intervalIntegral.integral_mono_on (hs_pt_mem M_N le_rfl).2 (hu_rpow_int _ _)
        intervalIntegrable_const fun s hs ↦ Real.rpow_le_rpow (norm_nonneg _)
          (hu_le_B s (hs_pt_big s ⟨(hs_pt_mem M_N le_rfl).1.trans hs.1, hs.2⟩)) hr_pos.le).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul])
    have := mul_lt_mul_of_pos_right ht_sub (Real.rpow_pos_of_pos hB_u_pos r)
    have h2 := mul_lt_mul_of_pos_right hδ_lt_ε (by positivity : 0 < 2 * B_u ^ r + 1)
    rw [div_mul_cancel₀ _ (by positivity)] at h2; linarith
  have hsplit : ∫ s in a₀..t, ‖u s‖ ^ r =
      (∑ m ∈ Finset.range M_N, ∫ s in s_pt m..s_pt (m + 1), ‖u s‖ ^ r) +
        ∫ s in s_pt M_N..t, ‖u s‖ ^ r := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun m _ ↦ hu_rpow_int _ _),
      show s_pt 0 = a₀ by simp [s_pt],
      ← intervalIntegral.integral_add_adjacent_intervals (hu_rpow_int _ _) (hu_rpow_int _ _)]
  have herr_eps : (t - a₀) * (2 * ε₀) ≤ ε / 2 := by
    dsimp [ε₀]
    calc (t - a₀) * (2 * (ε / (4 * (t - a₀) + 2)))
        = (2 * (t - a₀) / (4 * (t - a₀) + 2)) * ε := by ring
      _ ≤ (1 / 2) * ε := mul_le_mul_of_nonneg_right
          ((div_le_div_iff₀ (by linarith [hgt]) zero_lt_two).mpr (by linarith [hgt])) hε.le
      _ = ε / 2 := by ring
  have hmesh_n : ∑ m ∈ Finset.range M_N, δ * ‖wtilde m‖ ^ r ≤ B := by
    simpa only [N, δ, M_N, wtilde, s_pt] using hmesh n
  rw [hsplit]; linarith

end Helpers

/-! ### 2. Parameterized Vogt $L^p$ Orbit-Integral Estimate (`1 ≤ p < ∞`) -/

section VogtEstimate

private lemma vogt_mesh_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hp_gt1 : 1 < p)
    {S : StronglyContinuousSemigroup (Lp ℂ p μ)} {t₀ : ℝ≥0}
    (ht₀ : ∀ t : ℝ≥0, t₀ ≤ t → ∀ ⦃f : Lp ℂ p μ⦄,
      (∀ᵐ ω ∂μ, (f ω).im = 0 ∧ 0 ≤ (f ω).re) →
        ∀ᵐ ω ∂μ, (S t f ω).im = 0 ∧ 0 ≤ (S t f ω).re)
    {ω M : ℝ} (hω : 0 ≤ ω) (hb : S.HasGrowthBound ω M) (hM : 0 < M)
    {g : ℝ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀) (hg_lb : ∀ t : ℝ, 1 ≤ t → c₀ ≤ g t)
    (hg_int : ∀ (t : ℝ), 1 ≤ t → ∀ (r : ℝ), 0 < r → r ≤ t → ∀ z : Lp ℂ p μ,
      ‖∫ s in (0 : ℝ)..r, S.realOperator s z‖ ≤ g t * ‖z‖)
    {x : Lp ℝ p μ} (hx : 0 ≤ x) {t : ℝ} (ht1 : 1 ≤ t) (hgt : 2 * (t₀ : ℝ) + 2 < t) (n : ℕ) :
    let a₀ : ℝ := 2 * (t₀ : ℝ) + 2
    let N : ℕ := n + 2
    let δ : ℝ := 1 / (N : ℝ)
    let M_N : ℕ := ⌊(t - a₀) * (N : ℝ)⌋₊
    let π : Lp ℂ p μ →L[ℝ] Lp ℝ p μ := Complex.reCLM.compLpL p μ
    let u : ℝ → Lp ℝ p μ := fun s ↦ π (S.realOperator s (Complex.ofRealCLM.compLpL p μ x))
    let wtilde : ℕ → Lp ℝ p μ := fun m ↦
      (δ ^ 2)⁻¹ • ∫ a in (a₀ + (m : ℝ) * δ - δ)..(a₀ + (m : ℝ) * δ),
        ∫ b in (0 : ℝ)..δ, u (a + b)
    let M_unit : ℝ := M * Real.exp (ω * ((t₀ : ℝ) + 1))
    ∑ m ∈ Finset.range M_N, δ * ‖wtilde m‖ ^ p.toReal ≤
      (2 * M_unit) ^ p.toReal * g t ^ p.toReal * ‖x‖ ^ p.toReal := by
  intro a₀ N δ M_N π u wtilde M_unit
  let ι := Complex.ofRealCLM.compLpL p μ
  let Tpos : ℝ → (Lp ℝ p μ →L[ℝ] Lp ℝ p μ) := fun s ↦ π.comp ((S.realOperator s).comp ι)
  have hr_gt1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hptop hp_gt1
  have hr_pos : 0 < p.toReal := zero_lt_one.trans hr_gt1
  let q_real : ℝ := p.toReal.conjExponent
  have hrq : p.toReal.HolderConjugate q_real := Real.HolderConjugate.conjExponent hr_gt1
  have hM_unit_pos : 0 < M_unit := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hδ_pos : 0 < δ := div_pos zero_lt_one hN_pos
  have hNδ : (N : ℝ) * δ = 1 := mul_one_div_cancel hN_pos.ne'
  have hι_norm : ∀ y : Lp ℝ p μ, ‖ι y‖ = ‖y‖ := norm_ofRealCLM_compLpL hptop
  have hTpos_cone : ∀ {s : ℝ}, (t₀ : ℝ) ≤ s → ∀ {y : Lp ℝ p μ}, 0 ≤ y →
      0 ≤ Tpos s y ∧ ι (Tpos s y) = S.realOperator s (ι y) ∧
        ‖Tpos s y‖ = ‖S.realOperator s (ι y)‖ := fun {s} hs {y} hy ↦ by
    refine lp_cone_lift hptop ?_; rw [S.realOperator_def]
    exact ht₀ s.toNNReal ((Real.le_toNNReal_iff_coe_le (t₀.coe_nonneg.trans hs)).mpr hs)
      (lp_cone_ofReal_ae hy)
  have hTpos_cont : ∀ y : Lp ℝ p μ, Continuous (fun s : ℝ ↦ Tpos s y) := fun y ↦
    π.continuous.comp (S.continuous_realOperator_apply (ι y))
  have hTpos_add : ∀ {s₁ s₂ : ℝ}, (t₀ : ℝ) ≤ s₁ → (t₀ : ℝ) ≤ s₂ → ∀ {y : Lp ℝ p μ}, 0 ≤ y →
      Tpos s₁ (Tpos s₂ y) = Tpos (s₁ + s₂) y := fun {s₁ s₂} hs₁ hs₂ {y} hy ↦ by
    change π (S.realOperator s₁ (ι (Tpos s₂ y))) = π (S.realOperator (s₁ + s₂) (ι y))
    rw [(hTpos_cone hs₂ hy).2.1,
      S.realOperator_add s₁ s₂ (t₀.coe_nonneg.trans hs₁) (t₀.coe_nonneg.trans hs₂),
      ContinuousLinearMap.comp_apply]
  have hu_cont : Continuous u := hTpos_cont x
  let v : ℕ → Lp ℝ p μ := fun j ↦
    δ⁻¹ • ∫ τ in ((t₀ : ℝ) + (j : ℝ) * δ)..((t₀ : ℝ) + ((j : ℝ) + 1) * δ), u τ
  have hv_nn : ∀ j < N, 0 ≤ v j := fun j _ ↦ lp_smul_nonneg (inv_nonneg.mpr hδ_pos.le)
    (intervalIntegral_nonneg_of_continuousOn_lp (by linarith) hu_cont.continuousOn
      fun τ hτ ↦ (hTpos_cone (by linarith [hτ.1, mul_nonneg (Nat.cast_nonneg j) hδ_pos.le]) hx).1)
  have hv_norm : ∀ j < N, ‖v j‖ ≤ M_unit * ‖x‖ := fun j hj ↦ by
    have hj_le : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hj
    have hhi : (t₀ : ℝ) + ((j : ℝ) + 1) * δ ≤ (t₀ : ℝ) + 1 := by
      linarith [mul_le_mul_of_nonneg_right hj_le hδ_pos.le, hNδ]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
    calc δ⁻¹ * ‖∫ τ in ((t₀ : ℝ) + (j : ℝ) * δ)..((t₀ : ℝ) + ((j : ℝ) + 1) * δ), u τ‖
        ≤ δ⁻¹ * ∫ τ in ((t₀ : ℝ) + (j : ℝ) * δ)..((t₀ : ℝ) + ((j : ℝ) + 1) * δ), ‖u τ‖ :=
          mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm
            (by linarith)) (inv_nonneg.mpr hδ_pos.le)
      _ ≤ δ⁻¹ * ∫ _ in ((t₀ : ℝ) + (j : ℝ) * δ)..((t₀ : ℝ) + ((j : ℝ) + 1) * δ),
            M_unit * ‖x‖ := by
          refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by linarith)
            (hu_cont.norm.intervalIntegrable _ _) intervalIntegrable_const fun τ hτ ↦ ?_)
            (inv_nonneg.mpr hδ_pos.le)
          have hτ_ge : (t₀ : ℝ) ≤ τ := by linarith [hτ.1, mul_nonneg (Nat.cast_nonneg j) hδ_pos.le]
          change ‖Tpos τ x‖ ≤ M_unit * ‖x‖; rw [(hTpos_cone hτ_ge hx).2.2]
          calc ‖S.realOperator τ (ι x)‖ ≤ ‖S.realOperator τ‖ * ‖ι x‖ :=
                (S.realOperator τ).le_opNorm _
            _ ≤ (M * Real.exp (ω * τ)) * ‖x‖ := by
                rw [hι_norm]; exact mul_le_mul_of_nonneg_right
                  (hb.bound τ (t₀.coe_nonneg.trans hτ_ge)) (norm_nonneg x)
            _ ≤ M_unit * ‖x‖ := by dsimp [M_unit]; gcongr; exact hτ.2.trans hhi
      _ = M_unit * ‖x‖ := by
          rw [intervalIntegral.integral_const, smul_eq_mul,
            show ((t₀ : ℝ) + ((j : ℝ) + 1) * δ) - ((t₀ : ℝ) + (j : ℝ) * δ) = δ by ring,
            inv_mul_cancel_left₀ hδ_pos.ne']
  let f_raw : Ω → ℝ := fun ω' ↦ (∑ j ∈ Finset.range N, δ * ‖v j ω'‖ ^ p.toReal) ^ (1 / p.toReal)
  have hf_aesm : AEStronglyMeasurable f_raw μ :=
    ((Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun j _ ↦
      ((Lp.aestronglyMeasurable (v j)).norm.aemeasurable.pow_const
        _).aestronglyMeasurable.const_mul δ).aemeasurable.pow_const _).aestronglyMeasurable
  have hf_rpow_eq : ∀ ω', ‖f_raw ω'‖ ^ p.toReal =
      ∑ j ∈ Finset.range N, δ * ‖v j ω'‖ ^ p.toReal := fun ω' ↦ by
    have hnn_sum : 0 ≤ ∑ j ∈ Finset.range N, δ * ‖v j ω'‖ ^ p.toReal :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg hδ_pos.le (by positivity)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn_sum _), ← Real.rpow_mul hnn_sum,
      one_div_mul_cancel hr_pos.ne', Real.rpow_one]
  have hf_mem : MemLp f_raw p μ := by
    have hiff := memLp_norm_rpow_iff (μ := μ) (p := p) (q := p) hf_aesm hp0 hptop
    rw [ENNReal.div_self hp0 hptop] at hiff; refine hiff.mp ?_
    rw [show (fun ω' ↦ ‖f_raw ω'‖ ^ p.toReal) =
        fun ω' ↦ ∑ j ∈ Finset.range N, δ * ‖v j ω'‖ ^ p.toReal from funext hf_rpow_eq]
    exact memLp_finsetSum (Finset.range N) fun j _ ↦
      ((Lp.memLp (v j)).norm_rpow hp0 hptop).const_mul δ
  let f_N : Lp ℝ p μ := hf_mem.toLp f_raw
  have hf_N_nn : 0 ≤ f_N := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [hf_mem.coeFn_toLp] with ω' hω'; rw [hω']; positivity
  have hf_N_norm_rpow : ‖f_N‖ ^ p.toReal ≤ M_unit ^ p.toReal * ‖x‖ ^ p.toReal := by
    rw [← MeasureTheory.Lp.integral_norm_rpow_eq_norm_rpow hp0 hptop f_N,
      integral_congr_ae (by filter_upwards [hf_mem.coeFn_toLp] with ω' hω'; rw [hω', hf_rpow_eq]),
      integral_finsetSum (Finset.range N) fun j _ ↦
        ((memLp_one_iff_integrable.mp ((Lp.memLp (v j)).norm_rpow hp0 hptop)).const_mul δ)]
    calc ∑ j ∈ Finset.range N, ∫ ω', δ * ‖v j ω'‖ ^ p.toReal ∂μ
        = ∑ j ∈ Finset.range N, δ * ‖v j‖ ^ p.toReal := Finset.sum_congr rfl fun j _ ↦ by
          rw [integral_const_mul, MeasureTheory.Lp.integral_norm_rpow_eq_norm_rpow hp0 hptop (v j)]
      _ ≤ ∑ _ ∈ Finset.range N, δ * (M_unit * ‖x‖) ^ p.toReal := Finset.sum_le_sum fun j hj ↦
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
            (hv_norm j (Finset.mem_range.mp hj)) hr_pos.le) hδ_pos.le
      _ = M_unit ^ p.toReal * ‖x‖ ^ p.toReal := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hNδ, one_mul,
            Real.mul_rpow hM_unit_pos.le (norm_nonneg x)]
  have ht_sub_ge : (t₀ : ℝ) ≤ t - (t₀ : ℝ) := by linarith [t₀.coe_nonneg]
  let Y_N : Lp ℝ p μ := ∫ s in (t₀ : ℝ)..(t - (t₀ : ℝ)), Tpos s f_N
  have hY_N_nn : 0 ≤ Y_N := intervalIntegral_nonneg_of_continuousOn_lp ht_sub_ge
    (hTpos_cont f_N).continuousOn fun s hs ↦ (hTpos_cone hs.1 hf_N_nn).1
  have hY_N_norm : ‖Y_N‖ ≤ 2 * g t * ‖f_N‖ := by
    have hι_YN : ι Y_N = (∫ s in (0 : ℝ)..(t - (t₀ : ℝ)), S.realOperator s (ι f_N)) -
        (∫ s in (0 : ℝ)..(t₀ : ℝ), S.realOperator s (ι f_N)) := by
      have hcongr_YN : ∫ s in (t₀ : ℝ)..(t - (t₀ : ℝ)), ι (Tpos s f_N) =
          ∫ s in (t₀ : ℝ)..(t - (t₀ : ℝ)), S.realOperator s (ι f_N) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le ht_sub_ge] at hs; exact (hTpos_cone hs.1 hf_N_nn).2.1
      rw [← ι.intervalIntegral_comp_comm ((hTpos_cont f_N).intervalIntegrable _ _), hcongr_YN,
        ← intervalIntegral.integral_add_adjacent_intervals
          ((S.continuous_realOperator_apply (ι f_N)).intervalIntegrable (μ := volume) 0 (t₀ : ℝ))
          ((S.continuous_realOperator_apply (ι f_N)).intervalIntegrable (μ := volume)
            (t₀ : ℝ) (t - (t₀ : ℝ))), add_sub_cancel_left]
    rw [← hι_norm Y_N, hι_YN]
    have h1 := hg_int t ht1 (t - (t₀ : ℝ)) (by linarith [t₀.coe_nonneg])
      (sub_le_self t t₀.coe_nonneg) (ι f_N)
    have h2 : ‖∫ s in (0 : ℝ)..(t₀ : ℝ), S.realOperator s (ι f_N)‖ ≤ g t * ‖ι f_N‖ := by
      rcases eq_or_lt_of_le t₀.coe_nonneg with ht₀0 | ht₀_pos
      · rw [← ht₀0, intervalIntegral.integral_same, norm_zero]
        exact mul_nonneg (hc₀.le.trans (hg_lb t ht1)) (norm_nonneg _)
      · exact hg_int t ht1 (t₀ : ℝ) ht₀_pos (by linarith [t₀.coe_nonneg]) (ι f_N)
    calc ‖(∫ s in (0 : ℝ)..(t - (t₀ : ℝ)), S.realOperator s (ι f_N)) -
            (∫ s in (0 : ℝ)..(t₀ : ℝ), S.realOperator s (ι f_N))‖
        ≤ ‖∫ s in (0 : ℝ)..(t - (t₀ : ℝ)), S.realOperator s (ι f_N)‖ +
            ‖∫ s in (0 : ℝ)..(t₀ : ℝ), S.realOperator s (ι f_N)‖ := norm_sub_le _ _
      _ ≤ g t * ‖ι f_N‖ + g t * ‖ι f_N‖ := add_le_add h1 h2
      _ = 2 * g t * ‖f_N‖ := by rw [hι_norm]; ring
  let s_pt : ℕ → ℝ := fun m ↦ a₀ + (m : ℝ) * δ
  have hwtilde_nn : ∀ m < M_N, 0 ≤ wtilde m := fun m _ ↦
    lp_smul_nonneg (inv_nonneg.mpr (by positivity))
      (intervalIntegral_nonneg_of_continuousOn_lp (by linarith)
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
          (by fun_prop : Continuous (Function.uncurry fun a b ↦ u (a + b))) 0 δ).continuousOn
        fun a ha ↦ intervalIntegral_nonneg_of_continuousOn_lp hδ_pos.le
          (hu_cont.comp (continuous_const.add continuous_id)).continuousOn fun b hb ↦ by
            have hs_ge : (t₀ : ℝ) ≤ a + b := by
              have ha1 : a₀ + (m : ℝ) * δ - δ ≤ a := ha.1
              have hδ1 : δ ≤ 1 := div_le_one_of_le₀ (by dsimp [N]; norm_cast; omega) (by positivity)
              dsimp [a₀] at ha1
              linarith [hb.1, t₀.coe_nonneg, mul_nonneg (Nat.cast_nonneg m) hδ_pos.le]
            exact (hTpos_cone hs_ge hx).1)
  let r_pt : ℕ → ℝ := fun k ↦ (a₀ - (t₀ : ℝ) - 1) + (k : ℝ) * δ
  have hr_pt_ge : ∀ k : ℕ, (t₀ : ℝ) ≤ r_pt k := fun k ↦ by
    dsimp [r_pt, a₀]; linarith [t₀.coe_nonneg, mul_nonneg (Nat.cast_nonneg k) hδ_pos.le]
  have hr_pt_le : ∀ k : ℕ, r_pt k ≤ r_pt (k + 1) := fun k ↦ by
    dsimp [r_pt]; push_cast; linarith [hδ_pos]
  have hwtilde_eq_j : ∀ m < M_N, ∀ j' < N,
      ∫ s in r_pt (m + j')..r_pt (m + j' + 1), Tpos s (v (N - 1 - j')) = δ • wtilde m := by
    intro m _ j' hj'; set j := N - 1 - j'
    have hj_cast : (j : ℝ) + (j' : ℝ) + 1 = (N : ℝ) := by exact_mod_cast (by omega : j + j' + 1 = N)
    have hTpos_vj : ∀ s ∈ uIcc (r_pt (m + j')) (r_pt (m + j' + 1)),
        Tpos s (v j) = δ⁻¹ • ∫ b in (0 : ℝ)..δ, u (s + (t₀ : ℝ) + (j : ℝ) * δ + b) := by
      intro s hs; rw [uIcc_of_le (hr_pt_le _)] at hs
      have hs_ge : (t₀ : ℝ) ≤ s := (hr_pt_ge _).trans hs.1; dsimp [v]
      have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm (Tpos s)
        (hu_cont.intervalIntegrable (μ := volume) ((t₀ : ℝ) + (j : ℝ) * δ)
          ((t₀ : ℝ) + ((j : ℝ) + 1) * δ))
      rw [(Tpos s).map_smul, ← hcomm]; congr 1
      have hcongr_add : ∫ τ in ((t₀ : ℝ) + (j : ℝ) * δ)..((t₀ : ℝ) + ((j : ℝ) + 1) * δ),
          Tpos s (u τ) =
          ∫ τ in ((t₀ : ℝ) + (j : ℝ) * δ)..((t₀ : ℝ) + ((j : ℝ) + 1) * δ), u (s + τ) :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [uIcc_of_le (by linarith)] at hτ
          exact hTpos_add hs_ge
            (by linarith [hτ.1, mul_nonneg (Nat.cast_nonneg j) hδ_pos.le]) hx
      have hshift := intervalIntegral.integral_comp_add_right
        (fun τ : ℝ ↦ u (s + τ)) ((t₀ : ℝ) + (j : ℝ) * δ) (a := 0) (b := δ)
      rw [zero_add, show δ + ((t₀ : ℝ) + (j : ℝ) * δ) = (t₀ : ℝ) + ((j : ℝ) + 1) * δ by ring]
        at hshift
      rw [hcongr_add, ← hshift]; exact intervalIntegral.integral_congr fun b _ ↦ by congr 1; ring
    have hNδ' : ((j : ℝ) + (j' : ℝ) + 1) * δ = 1 := by rw [hj_cast, hNδ]
    have hshift_a := intervalIntegral.integral_comp_add_right
      (fun a : ℝ ↦ ∫ b in (0 : ℝ)..δ, u (a + b)) ((t₀ : ℝ) + (j : ℝ) * δ)
      (a := r_pt (m + j')) (b := r_pt (m + j' + 1))
    rw [show r_pt (m + j') + ((t₀ : ℝ) + (j : ℝ) * δ) = s_pt m - δ by
          dsimp [r_pt, s_pt]; push_cast; linarith,
        show r_pt (m + j' + 1) + ((t₀ : ℝ) + (j : ℝ) * δ) = s_pt m by
          dsimp [r_pt, s_pt]; push_cast; linarith] at hshift_a
    have hcongr_u :
        ∫ s in r_pt (m + j')..r_pt (m + j' + 1),
          ∫ b in (0 : ℝ)..δ, u (s + (t₀ : ℝ) + (j : ℝ) * δ + b) =
        ∫ s in r_pt (m + j')..r_pt (m + j' + 1),
          ∫ b in (0 : ℝ)..δ, u (s + ((t₀ : ℝ) + (j : ℝ) * δ) + b) :=
      intervalIntegral.integral_congr fun s _ ↦ intervalIntegral.integral_congr fun b _ ↦
        congrArg u (by ring)
    rw [intervalIntegral.integral_congr hTpos_vj, intervalIntegral.integral_smul,
      hcongr_u, hshift_a]
    dsimp [wtilde]; rw [smul_smul]; congr 1; field_simp [hδ_pos.ne']
  have hrat_order : ∀ (c : Fin M_N → ℚ), (∀ m : Fin M_N, 0 ≤ c m) →
      ∑ m : Fin M_N, δ * ((c m : ℝ) ^ q_real) ≤ 1 →
      ∑ m : Fin M_N, (δ * (c m : ℝ)) • wtilde m.1 ≤ Y_N := fun c hc_nn hc_norm ↦ by
    rcases Nat.eq_zero_or_pos M_N with hM0 | _
    · simp [hM0, hY_N_nn]
    · let c_ext : ℕ → ℝ := fun m ↦ if hm : m < M_N then (c ⟨m, hm⟩ : ℝ) else 0
      have hc_ext_nn : ∀ m : ℕ, 0 ≤ c_ext m := fun m ↦ by
        dsimp [c_ext]; split_ifs with hm
        · exact Rat.cast_nonneg.mpr (hc_nn ⟨m, hm⟩)
        · exact le_rfl
      have hsum_eq : ∑ m : Fin M_N, (δ * (c m : ℝ)) • wtilde m.1 =
          ∑ p_idx ∈ Finset.range M_N ×ˢ Finset.range N,
            ∫ s in r_pt (p_idx.1 + p_idx.2)..r_pt (p_idx.1 + p_idx.2 + 1),
              Tpos s ((δ * c_ext p_idx.1) • v (N - 1 - p_idx.2)) := by
        rw [Finset.sum_product, ← Fin.sum_univ_eq_sum_range _ M_N]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hinner : ∀ j' ∈ Finset.range N,
            ∫ s in r_pt (m.1 + j')..r_pt (m.1 + j' + 1),
              Tpos s ((δ * c_ext m.1) • v (N - 1 - j')) = ((δ * (c m : ℝ)) * δ) • wtilde m.1 :=
          fun j' hj' ↦ by
            have hce : c_ext m.1 = (c m : ℝ) := by
              dsimp [c_ext]; split_ifs with hm
              · rfl
              · exact (hm m.2).elim
            rw [hce, show (fun s : ℝ ↦ Tpos s ((δ * (c m : ℝ)) • v (N - 1 - j'))) =
                fun s ↦ (δ * (c m : ℝ)) • Tpos s (v (N - 1 - j')) from
                funext fun s ↦ (Tpos s).map_smul _ _,
              intervalIntegral.integral_smul, hwtilde_eq_j m.1 m.2 j' (Finset.mem_range.mp hj'),
              smul_smul (δ * (c m : ℝ)) δ (wtilde m.1)]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range,
          ← Nat.cast_smul_eq_nsmul ℝ N, smul_smul (N : ℝ) ((δ * (c m : ℝ)) * δ) (wtilde m.1)]
        congr 1; rw [show (N : ℝ) * ((δ * (c m : ℝ)) * δ) =
          ((N : ℝ) * δ) * (δ * (c m : ℝ)) by ring, hNδ, one_mul]
      let K_tot : ℕ := M_N + N - 1
      have hmaps : ∀ p_idx ∈ Finset.range M_N ×ˢ Finset.range N,
          p_idx.1 + p_idx.2 ∈ Finset.range K_tot := fun p_idx hp ↦ by
        rcases Finset.mem_product.mp hp with ⟨hm, hj'⟩
        rw [Finset.mem_range] at hm hj' ⊢; dsimp [K_tot, N] at hm hj' ⊢; omega
      rw [hsum_eq, ← Finset.sum_fiberwise_of_maps_to hmaps]
      refine le_trans (Finset.sum_le_sum (g := fun k ↦ ∫ s in r_pt k..r_pt (k + 1), Tpos s f_N)
        fun k _ ↦ ?_) ?_
      · let fib := (Finset.range M_N ×ˢ Finset.range N).filter (fun p_idx ↦ p_idx.1 + p_idx.2 = k)
        have hcongr_k : ∑ p_idx ∈ fib,
            ∫ s in r_pt (p_idx.1 + p_idx.2)..r_pt (p_idx.1 + p_idx.2 + 1),
              Tpos s ((δ * c_ext p_idx.1) • v (N - 1 - p_idx.2)) =
            ∫ s in r_pt k..r_pt (k + 1), Tpos s
              (∑ p_idx ∈ fib, (δ * c_ext p_idx.1) • v (N - 1 - p_idx.2)) := by
          rw [Finset.sum_congr rfl fun p_idx hp ↦ by rw [(Finset.mem_filter.mp hp).2],
            ← intervalIntegral.integral_finsetSum fun p_idx _ ↦
              (hTpos_cont _).intervalIntegrable _ _]
          exact intervalIntegral.integral_congr fun s _ ↦ (map_sum (Tpos s) _ _).symm
        rw [hcongr_k]
        let g_fib : Lp ℝ p μ := ∑ p_idx ∈ fib, (δ * c_ext p_idx.1) • v (N - 1 - p_idx.2)
        have hg_fib_le : g_fib ≤ f_N := by
          classical
          let P : ℕ → Prop := fun j ↦ N ≤ k + j + 1 ∧ k + j + 1 - N < M_N
          let J_fib : Finset ℕ := (Finset.range N).filter P
          let coeff_j : ℕ → ℝ := fun j ↦ if P j then c_ext (k + j + 1 - N) else 0
          have hg_fib_eq : g_fib = ∑ j ∈ Finset.range N, (δ * coeff_j j) • v j := by
            have hbij : g_fib = ∑ j ∈ J_fib, (δ * c_ext (k + j + 1 - N)) • v j :=
              Finset.sum_bij (fun p_idx _ ↦ N - 1 - p_idx.2)
                (fun p_idx hp ↦ by
                  rcases Finset.mem_filter.mp hp with ⟨hprod, _⟩
                  rcases Finset.mem_product.mp hprod with ⟨hm, hj'⟩
                  rw [Finset.mem_range] at hm hj'
                  simp only [J_fib, Finset.mem_filter, Finset.mem_range, P]; omega)
                (fun p₁ hp₁ p₂ hp₂ _ ↦ by
                  have := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2
                  have := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2
                  have := (Finset.mem_filter.mp hp₁).2; have := (Finset.mem_filter.mp hp₂).2
                  exact Prod.ext (by omega) (by omega))
                (fun j hj ↦ by
                  simp only [J_fib, Finset.mem_filter, Finset.mem_range, P] at hj
                  refine ⟨(k + j + 1 - N, N - 1 - j), ?_, by omega⟩
                  simp only [fib, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega)
                (fun p_idx hp ↦ by
                  have hp_lt := Finset.mem_range.mp
                    (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
                  have hp_sum := (Finset.mem_filter.mp hp).2
                  have hm_eq : p_idx.1 = k + (N - 1 - p_idx.2) + 1 - N := by omega
                  rw [← hm_eq])
            rw [hbij]; dsimp [J_fib, coeff_j]; rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
          have hcoeff_nn : ∀ j, 0 ≤ coeff_j j := fun j ↦ by
            dsimp [coeff_j]; split_ifs
            · exact hc_ext_nn _
            · exact le_rfl
          have hcoeff_norm : ∑ j ∈ Finset.range N, δ * coeff_j j ^ q_real ≤ 1 := by
            have hsum_J : ∑ j ∈ Finset.range N, δ * coeff_j j ^ q_real =
                ∑ j ∈ J_fib, δ * c_ext (k + j + 1 - N) ^ q_real := by
              dsimp [J_fib]; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              dsimp [coeff_j]; split_ifs
              · rfl
              · rw [Real.zero_rpow hrq.symm.pos.ne', mul_zero]
            rw [hsum_J, ← Finset.sum_image (f := fun m ↦ δ * c_ext m ^ q_real)
              (fun j₁ hj₁ j₂ hj₂ _ ↦ by
                simp only [J_fib, Finset.mem_coe, Finset.mem_filter, P] at hj₁ hj₂; omega)]
            calc ∑ m ∈ J_fib.image (fun j ↦ k + j + 1 - N), δ * c_ext m ^ q_real
                ≤ ∑ m ∈ Finset.range M_N, δ * c_ext m ^ q_real :=
                  Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
                    rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
                    simp only [J_fib, Finset.mem_filter, P] at hj
                    exact Finset.mem_range.mpr hj.2.2)
                    fun _ _ _ ↦ mul_nonneg hδ_pos.le (Real.rpow_nonneg (hc_ext_nn _) _)
              _ = ∑ m : Fin M_N, δ * (c m : ℝ) ^ q_real := by
                  rw [← Fin.sum_univ_eq_sum_range (fun m ↦ δ * c_ext m ^ q_real) M_N]
                  exact Finset.sum_congr rfl fun m _ ↦ by simp [c_ext, m.2]
              _ ≤ 1 := hc_norm
          rw [hg_fib_eq, ← Lp.coeFn_le]
          filter_upwards [lp_coeFn_finset_sum_smul (Finset.range N) (fun j ↦ δ * coeff_j j) v,
            hf_mem.coeFn_toLp, ae_all_iff.mpr fun j : Fin N ↦
              (Lp.coeFn_nonneg (v j.1)).mpr (hv_nn j.1 j.2)] with ω' hsum_ω' hf_ω' hv_ω'
          rw [hsum_ω', hf_ω']
          let A : ℕ → ℝ := fun j ↦ δ ^ (1 / q_real) * coeff_j j
          let B : ℕ → ℝ := fun j ↦ δ ^ (1 / p.toReal) * max (v j ω') 0
          have hB_eq : ∀ j ∈ Finset.range N, B j = δ ^ (1 / p.toReal) * v j ω' := fun j hj ↦ by
            have hnv : 0 ≤ v j ω' := hv_ω' ⟨j, Finset.mem_range.mp hj⟩
            dsimp [B]; rw [max_eq_left hnv]
          have hprod : ∀ j ∈ Finset.range N, (δ * coeff_j j) * v j ω' = A j * B j := fun j hj ↦ by
            have hδ_split : δ ^ (1 / q_real) * δ ^ (1 / p.toReal) = δ := by
              rw [← Real.rpow_add hδ_pos, one_div, one_div, hrq.symm.inv_add_inv_eq_one,
                Real.rpow_one]
            rw [hB_eq j hj]; dsimp [A]
            calc (δ * coeff_j j) * v j ω'
                = (δ ^ (1 / q_real) * δ ^ (1 / p.toReal)) * coeff_j j * v j ω' := by rw [hδ_split]
              _ = (δ ^ (1 / q_real) * coeff_j j) * (δ ^ (1 / p.toReal) * v j ω') := by ring
          have hAq : ∀ j ∈ Finset.range N, A j ^ q_real = δ * coeff_j j ^ q_real := fun j _ ↦ by
            dsimp [A]; rw [Real.mul_rpow (Real.rpow_nonneg hδ_pos.le _) (hcoeff_nn j),
              ← Real.rpow_mul hδ_pos.le, one_div_mul_cancel hrq.symm.pos.ne', Real.rpow_one]
          have hBr : ∀ j ∈ Finset.range N, B j ^ p.toReal = δ * ‖v j ω'‖ ^ p.toReal := fun j hj ↦ by
            have hnv : 0 ≤ v j ω' := hv_ω' ⟨j, Finset.mem_range.mp hj⟩
            rw [hB_eq j hj, Real.mul_rpow (Real.rpow_nonneg hδ_pos.le _) hnv,
              ← Real.rpow_mul hδ_pos.le, one_div_mul_cancel hr_pos.ne', Real.rpow_one,
              Real.norm_of_nonneg hnv]
          rw [Finset.sum_congr rfl hprod]
          calc ∑ j ∈ Finset.range N, A j * B j
              ≤ (∑ j ∈ Finset.range N, A j ^ q_real) ^ (1 / q_real) *
                  (∑ j ∈ Finset.range N, B j ^ p.toReal) ^ (1 / p.toReal) :=
                Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.range N) hrq.symm
                  (fun j _ ↦ mul_nonneg (Real.rpow_nonneg hδ_pos.le _) (hcoeff_nn j))
                  fun j _ ↦ mul_nonneg (Real.rpow_nonneg hδ_pos.le _) (le_max_right _ _)
            _ = (∑ j ∈ Finset.range N, δ * coeff_j j ^ q_real) ^ (1 / q_real) * f_raw ω' := by
                rw [Finset.sum_congr rfl hAq, Finset.sum_congr rfl hBr]
            _ ≤ (1 : ℝ) ^ (1 / q_real) * f_raw ω' := mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (Finset.sum_nonneg fun j _ ↦
                  mul_nonneg hδ_pos.le (Real.rpow_nonneg (hcoeff_nn j) _)) hcoeff_norm
                  (one_div_nonneg.mpr hrq.symm.pos.le)) (by positivity)
            _ = f_raw ω' := by rw [Real.one_rpow, one_mul]
        refine intervalIntegral_lp_le_of_le (hr_pt_le k) (hTpos_cont g_fib).continuousOn
          (hTpos_cont f_N).continuousOn fun s hs ↦ ?_
        have hdiff := (hTpos_cone ((hr_pt_ge k).trans hs.1) (sub_nonneg.mpr hg_fib_le)).1
        rw [(Tpos s).map_sub] at hdiff; exact sub_nonneg.mp hdiff
      · rw [intervalIntegral.sum_integral_adjacent_intervals
          (fun k _ ↦ (hTpos_cont f_N).intervalIntegrable _ _)]
        have hK_le : r_pt K_tot ≤ t - (t₀ : ℝ) := by
          have hMN_δ : (M_N : ℝ) * δ ≤ t - a₀ :=
            (mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg (sub_nonneg.mpr hgt.le)
              hN_pos.le)) hδ_pos.le).trans_eq (by rw [mul_assoc, hNδ, mul_one])
          have hK_cast : (K_tot : ℝ) = (M_N : ℝ) + (N : ℝ) - 1 := by
            dsimp [K_tot]; rw [Nat.cast_sub (by dsimp [N]; omega), Nat.cast_add, Nat.cast_one]
          dsimp [r_pt, a₀]; rw [hK_cast]
          have : ((M_N : ℝ) + (N : ℝ) - 1) * δ = (M_N : ℝ) * δ + (N : ℝ) * δ - δ := by ring
          linarith [hNδ, hδ_pos]
        have h1_nn : 0 ≤ ∫ s in (t₀ : ℝ)..r_pt 0, Tpos s f_N :=
          intervalIntegral_nonneg_of_continuousOn_lp (hr_pt_ge 0) (hTpos_cont f_N).continuousOn
            fun s hs ↦ (hTpos_cone hs.1 hf_N_nn).1
        have h3_nn : 0 ≤ ∫ s in r_pt K_tot..(t - (t₀ : ℝ)), Tpos s f_N :=
          intervalIntegral_nonneg_of_continuousOn_lp hK_le (hTpos_cont f_N).continuousOn
            fun s hs ↦ (hTpos_cone ((hr_pt_ge K_tot).trans hs.1) hf_N_nn).1
        dsimp [Y_N]
        rw [← intervalIntegral.integral_add_adjacent_intervals
            ((hTpos_cont f_N).intervalIntegrable (t₀ : ℝ) (r_pt 0))
            ((hTpos_cont f_N).intervalIntegrable (r_pt 0) (t - (t₀ : ℝ))),
          ← intervalIntegral.integral_add_adjacent_intervals
            ((hTpos_cont f_N).intervalIntegrable (r_pt 0) (r_pt K_tot))
            ((hTpos_cont f_N).intervalIntegrable (r_pt K_tot) (t - (t₀ : ℝ)))]
        exact le_trans (le_add_of_nonneg_right h3_nn) (le_add_of_nonneg_left h1_nn)
  calc ∑ m ∈ Finset.range M_N, δ * ‖wtilde m‖ ^ p.toReal
      ≤ ‖Y_N‖ ^ p.toReal :=
        lp_finset_weighted_norm_rpow_le hp0 hptop hr_gt1 hrq hδ_pos hwtilde_nn hY_N_nn hrat_order
    _ ≤ (2 * g t * ‖f_N‖) ^ p.toReal := Real.rpow_le_rpow (norm_nonneg _) hY_N_norm hr_pos.le
    _ = (2 * g t) ^ p.toReal * ‖f_N‖ ^ p.toReal :=
        Real.mul_rpow (mul_nonneg zero_le_two (hc₀.le.trans (hg_lb t ht1))) (norm_nonneg _)
    _ ≤ (2 * g t) ^ p.toReal * (M_unit ^ p.toReal * ‖x‖ ^ p.toReal) := mul_le_mul_of_nonneg_left
        hf_N_norm_rpow (Real.rpow_nonneg (mul_nonneg zero_le_two (hc₀.le.trans (hg_lb t ht1))) _)
    _ = (2 * M_unit) ^ p.toReal * g t ^ p.toReal * ‖x‖ ^ p.toReal := by
        rw [Real.mul_rpow zero_le_two (hc₀.le.trans (hg_lb t ht1)),
          Real.mul_rpow zero_le_two hM_unit_pos.le]; ring

private lemma lp_integral_bound_real_cone {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞) {S : StronglyContinuousSemigroup (Lp ℂ p μ)}
    (hpos : IsLpUniformlyEventuallyPositive S) {g : ℝ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hg_lb : ∀ t : ℝ, 1 ≤ t → c₀ ≤ g t)
    (hg_int : ∀ (t : ℝ), 1 ≤ t → ∀ (r : ℝ), 0 < r → r ≤ t → ∀ z : Lp ℂ p μ,
      ‖∫ s in (0 : ℝ)..r, S.realOperator s z‖ ≤ g t * ‖z‖) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ (x : Lp ℝ p μ), 0 ≤ x → ∀ (t : ℝ), 1 ≤ t →
      ∫ s in (0 : ℝ)..t, ‖S.realOperator s (Complex.ofRealCLM.compLpL p μ x)‖ ^ p.toReal ≤
        K₀ * g t ^ p.toReal * ‖x‖ ^ p.toReal := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  obtain ⟨t₀, ht₀⟩ := isLpUniformlyEventuallyPositive_iff.mp hpos
  obtain ⟨ω, M, hω, hM, hb⟩ := exists_growthBound_nonneg S
  let ι := Complex.ofRealCLM.compLpL p μ
  let π := Complex.reCLM.compLpL p μ
  let a₀ : ℝ := 2 * (t₀ : ℝ) + 2
  let B_init : ℝ := a₀ * (M * Real.exp (ω * a₀)) ^ p.toReal / c₀ ^ p.toReal
  have hB_init_pos : 0 < B_init := by positivity
  have hι_norm : ∀ y : Lp ℝ p μ, ‖ι y‖ = ‖y‖ := norm_ofRealCLM_compLpL hptop
  have horb_int := fun (x : Lp ℝ p μ) (a b : ℝ) ↦
    ((S.continuous_realOperator_apply (ι x)).norm.rpow_const
      (fun _ ↦ Or.inr hr_pos.le)).intervalIntegrable (μ := volume) a b
  have hinit_bound : ∀ (x : Lp ℝ p μ) (b : ℝ), 0 ≤ b → b ≤ a₀ → ∀ (t : ℝ), 1 ≤ t →
      ∫ s in (0 : ℝ)..b, ‖S.realOperator s (ι x)‖ ^ p.toReal ≤
        B_init * g t ^ p.toReal * ‖x‖ ^ p.toReal := fun x b hb0 hba₀ t ht1 ↦ by
    have hgt : c₀ ≤ g t := hg_lb t ht1
    have h1 : 1 ≤ (g t / c₀) ^ p.toReal := Real.one_le_rpow ((one_le_div hc₀).mpr hgt) hr_pos.le
    have h2 : b ≤ a₀ * (g t / c₀) ^ p.toReal :=
      hba₀.trans (le_mul_of_one_le_right (by positivity) h1)
    calc ∫ s in (0 : ℝ)..b, ‖S.realOperator s (ι x)‖ ^ p.toReal
        ≤ ∫ _ in (0 : ℝ)..b, (M * Real.exp (ω * a₀) * ‖x‖) ^ p.toReal :=
          intervalIntegral.integral_mono_on hb0 (horb_int x 0 b) intervalIntegrable_const
            fun s hs ↦ Real.rpow_le_rpow (norm_nonneg _) (((S.realOperator s).le_opNorm _).trans
              (by rw [hι_norm]; exact (mul_le_mul_of_nonneg_right (hb.bound s hs.1)
                (norm_nonneg x)).trans (by gcongr; exact hs.2.trans hba₀))) hr_pos.le
      _ = b * (M * Real.exp (ω * a₀)) ^ p.toReal * ‖x‖ ^ p.toReal := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
            Real.mul_rpow (by positivity) (norm_nonneg x), mul_assoc]
      _ ≤ (a₀ * (g t / c₀) ^ p.toReal) * (M * Real.exp (ω * a₀)) ^ p.toReal * ‖x‖ ^ p.toReal :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
      _ = B_init * g t ^ p.toReal * ‖x‖ ^ p.toReal := by
          rw [Real.div_rpow (hc₀.le.trans hgt) hc₀.le]; dsimp [B_init]; ring
  have hcone_ae : ∀ {x : Lp ℝ p μ}, 0 ≤ x → ∀ s : ℝ, a₀ ≤ s → ∀ᵐ ω' ∂μ,
      (S.realOperator s (ι x) ω').im = 0 ∧ 0 ≤ (S.realOperator s (ι x) ω').re := fun hx s hs ↦ by
    have hs_ge : (t₀ : ℝ) ≤ s := by dsimp [a₀] at hs; linarith [t₀.coe_nonneg]
    rw [S.realOperator_def]
    exact ht₀ s.toNNReal ((Real.le_toNNReal_iff_coe_le (t₀.coe_nonneg.trans hs_ge)).mpr hs_ge)
      (lp_cone_ofReal_ae hx)
  rcases eq_or_lt_of_le hp1 with hp_eq1 | hp_gt1
  · subst hp_eq1
    refine ⟨B_init + 2, by positivity, fun x hx t ht1 ↦ ?_⟩
    rcases le_or_gt t a₀ with hle | hgt
    · refine (hinit_bound x t (zero_le_one.trans ht1) hle t ht1).trans ?_
      have : 0 ≤ 2 * g t ^ (1 : ℝ≥0∞).toReal * ‖x‖ ^ (1 : ℝ≥0∞).toReal :=
        mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (hc₀.le.trans (hg_lb t ht1)) _))
          (Real.rpow_nonneg (norm_nonneg x) _)
      linarith
    · rw [← intervalIntegral.integral_add_adjacent_intervals (horb_int x 0 a₀) (horb_int x a₀ t)]
      have hpart1 := hinit_bound x a₀ (by positivity) le_rfl t ht1
      have hpart2 : ∫ s in a₀..t, ‖S.realOperator s (ι x)‖ ^ (1 : ℝ≥0∞).toReal ≤
          2 * g t ^ (1 : ℝ≥0∞).toReal * ‖x‖ ^ (1 : ℝ≥0∞).toReal := by
        simp only [ENNReal.toReal_one, Real.rpow_one]
        rw [l1_intervalIntegral_norm_eq hgt.le (hcone_ae hx)]
        exact (norm_sub_le _ _).trans ((add_le_add (hg_int t ht1 t (by linarith) le_rfl (ι x))
          (hg_int t ht1 a₀ (by dsimp [a₀]; positivity) hgt.le (ι x))).trans_eq
          (by rw [hι_norm]; ring))
      linarith
  · let M_unit : ℝ := M * Real.exp (ω * ((t₀ : ℝ) + 1))
    refine ⟨B_init + (2 * M_unit) ^ p.toReal, by positivity, fun x hx t ht1 ↦ ?_⟩
    rcases le_or_gt t a₀ with hle | hgt
    · refine (hinit_bound x t (zero_le_one.trans ht1) hle t ht1).trans ?_
      have : 0 ≤ (2 * M_unit) ^ p.toReal * g t ^ p.toReal * ‖x‖ ^ p.toReal :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_nonneg (hc₀.le.trans (hg_lb t ht1)) _)) (Real.rpow_nonneg (norm_nonneg x) _)
      linarith
    · rw [← intervalIntegral.integral_add_adjacent_intervals (horb_int x 0 a₀) (horb_int x a₀ t)]
      have hpart1 := hinit_bound x a₀ (by positivity) le_rfl t ht1
      have hcongr_norm : ∫ s in a₀..t, ‖S.realOperator s (ι x)‖ ^ p.toReal =
          ∫ s in a₀..t, ‖π (S.realOperator s (ι x))‖ ^ p.toReal :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hgt.le] at hs; rw [(lp_cone_lift hptop (hcone_ae hx s hs.1)).2.2]
      have hpart2 : ∫ s in a₀..t, ‖S.realOperator s (ι x)‖ ^ p.toReal ≤
          (2 * M_unit) ^ p.toReal * g t ^ p.toReal * ‖x‖ ^ p.toReal := hcongr_norm ▸
        vogt_pass_to_limit hgt hr_pos (u := fun s ↦ π (S.realOperator s (ι x)))
          (π.continuous.comp (S.continuous_realOperator_apply (ι x)))
          (vogt_mesh_step hp0 hptop hp_gt1 ht₀ hω hb hM hc₀ hg_lb hg_int hx ht1 hgt)
      linarith

/-- Parameterized $L^p$ orbit-integral inequality for uniformly eventually positive complex-linear
$C_0$-semigroups on `Lp ℂ p μ` ($1 \le p < \infty$): if
$\left\|\int_0^r S_s z\,\mathrm{d}s\right\| \le g(t) \|z\|$ whenever $t \ge 1$ and
$0 < r \le t$, with $g(t) \ge c_0 > 0$ on $[1, \infty)$, then
$\int_0^t \|S_s z\|_{L^p}^p\,\mathrm{d}s \le K g(t)^p \|z\|_{L^p}^p$ for all $t \ge 1$. -/
theorem integral_norm_rpow_le_of_lp_integral_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞)
    {S : StronglyContinuousSemigroup (Lp ℂ p μ)} (hS : S.IsComplexLinear)
    (hpos : IsLpUniformlyEventuallyPositive S)
    {g : ℝ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀) (hg_lb : ∀ t : ℝ, 1 ≤ t → c₀ ≤ g t)
    (hg_int : ∀ (t : ℝ), 1 ≤ t → ∀ (r : ℝ), 0 < r → r ≤ t → ∀ z : Lp ℂ p μ,
      ‖∫ s in (0 : ℝ)..r, S.realOperator s z‖ ≤ g t * ‖z‖) :
    ∃ K : ℝ, 0 < K ∧ ∀ (z : Lp ℂ p μ) (t : ℝ), 1 ≤ t →
      ∫ s in (0 : ℝ)..t, ‖S.realOperator s z‖ ^ p.toReal ≤
        K * g t ^ p.toReal * ‖z‖ ^ p.toReal := by
  obtain ⟨K₀, hK₀, hreal⟩ := lp_integral_bound_real_cone hptop hpos hc₀ hg_lb hg_int
  refine ⟨(4 : ℝ) ^ (p.toReal + 1) * K₀, by positivity, fun z t ht1 ↦ ?_⟩
  exact (semigroup_real_to_complex_integral_rpow hptop hS (zero_le_one.trans ht1)
    (mul_nonneg hK₀.le (Real.rpow_nonneg (hc₀.le.trans (hg_lb t ht1)) _))
    (fun y hy ↦ hreal y hy t ht1) z).trans_eq (by ring)

end VogtEstimate

/-! ### 3. Continuous-Time $L^p$ and $L^1$ Orbit-Integral Bounds -/

section ContinuousOrbitBounds

/-- For a uniformly eventually positive, Cesàro bounded complex-linear $C_0$-semigroup $S$ on
`Lp ℂ p μ` ($1 \le p < \infty$), there exists $C > 0$ such that
$\int_0^t \|S_s x\|_{L^p}^p\,\mathrm{d}s \le C t^p \|x\|_{L^p}^p$ for every $x \in L^p(\mu)$ and
every $t \ge 1$. -/
theorem integral_norm_rpow_le_of_lp_cesaroBounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞)
    {S : StronglyContinuousSemigroup (Lp ℂ p μ)} (hS : S.IsComplexLinear)
    (hpos : IsLpUniformlyEventuallyPositive S) (hces : IsCesaroBounded S) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Lp ℂ p μ) (t : ℝ), 1 ≤ t →
      ∫ s in (0 : ℝ)..t, ‖S.realOperator s x‖ ^ p.toReal ≤
        C * t ^ p.toReal * ‖x‖ ^ p.toReal := by
  obtain ⟨C₀, hC₀, hbound⟩ := isCesaroBounded_iff_norm_integral_le.mp hces
  obtain ⟨K, hK, hmain⟩ := integral_norm_rpow_le_of_lp_integral_bound hptop hS hpos
    (g := fun t ↦ C₀ * t) (c₀ := C₀) hC₀ (fun t ht1 ↦ le_mul_of_one_le_right hC₀.le ht1)
    (fun t _ r hr0 hrt z ↦ (hbound r hr0 z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrt hC₀.le) (norm_nonneg z)))
  refine ⟨K * C₀ ^ p.toReal, mul_pos hK (Real.rpow_pos_of_pos hC₀ _), fun x t ht1 ↦ ?_⟩
  have h1 := hmain x t ht1; rw [Real.mul_rpow hC₀.le (zero_le_one.trans ht1)] at h1
  exact h1.trans_eq (by ring)

/-- Elementary `SigmaFinite`-free $L^1$ estimate: for a positive Cesàro bounded complex-linear
$C_0$-semigroup $S$ on `Lp ℂ 1 μ`, $\int_0^t \|S_s x\|_{L^1}\,\mathrm{d}s \le C t \|x\|_{L^1}$
for all $x \in L^1(\mu)$ and $t > 0$. -/
theorem integral_norm_le_of_l1_positive_cesaroBounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {S : StronglyContinuousSemigroup (Lp ℂ 1 μ)}
    (hS : S.IsComplexLinear) (hpos : IsLpPositiveSemigroup S) (hces : IsCesaroBounded S) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Lp ℂ 1 μ) (t : ℝ), 0 < t →
      ∫ s in (0 : ℝ)..t, ‖S.realOperator s x‖ ≤ C * t * ‖x‖ := by
  obtain ⟨C₀, hC₀, hbound⟩ := isCesaroBounded_iff_norm_integral_le.mp hces
  refine ⟨16 * C₀, by positivity, fun x t ht ↦ ?_⟩
  have hcone : ∀ y : Lp ℝ 1 μ, 0 ≤ y →
      ∫ s in (0 : ℝ)..t, ‖S.realOperator s (Complex.ofRealCLM.compLpL 1 μ y)‖ ^ (1 : ℝ≥0∞).toReal ≤
        (C₀ * t) * ‖y‖ ^ (1 : ℝ≥0∞).toReal := fun y hy ↦ by
    simp only [ENNReal.toReal_one, Real.rpow_one]
    have hcone_s : ∀ s : ℝ, 0 ≤ s → ∀ᵐ ω' ∂μ,
        (S.realOperator s (Complex.ofRealCLM.compLpL 1 μ y) ω').im = 0 ∧
          0 ≤ (S.realOperator s (Complex.ofRealCLM.compLpL 1 μ y) ω').re := fun s _ ↦ by
      rw [S.realOperator_def]
      exact isLpPositiveSemigroup_iff.mp hpos s.toNNReal (lp_cone_ofReal_ae hy)
    rw [l1_intervalIntegral_norm_eq ht.le hcone_s, intervalIntegral.integral_same, sub_zero,
      ← norm_ofRealCLM_compLpL ENNReal.one_ne_top y]
    simpa [mul_assoc] using hbound t ht (Complex.ofRealCLM.compLpL 1 μ y)
  have hres := semigroup_real_to_complex_integral_rpow ENNReal.one_ne_top hS ht.le
    (mul_nonneg hC₀.le ht.le) hcone x
  simp only [ENNReal.toReal_one, Real.rpow_one] at hres; norm_num at hres; linarith

/-- Elementary `SigmaFinite`-free $L^1$ estimate: for a uniformly eventually positive Cesàro bounded
complex-linear $C_0$-semigroup $S$ on `Lp ℂ 1 μ`,
$\int_0^t \|S_s x\|_{L^1}\,\mathrm{d}s \le C t \|x\|_{L^1}$ for all $x \in L^1(\mu)$ and $t > 0$.
-/
theorem integral_norm_le_of_l1_cesaroBounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {S : StronglyContinuousSemigroup (Lp ℂ 1 μ)}
    (hS : S.IsComplexLinear) (hpos : IsLpUniformlyEventuallyPositive S)
    (hces : IsCesaroBounded S) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Lp ℂ 1 μ) (t : ℝ), 0 < t →
      ∫ s in (0 : ℝ)..t, ‖S.realOperator s x‖ ≤ C * t * ‖x‖ := by
  obtain ⟨t₀, ht₀⟩ := isLpUniformlyEventuallyPositive_iff.mp hpos
  obtain ⟨C₀, hC₀, hbound⟩ := isCesaroBounded_iff_norm_integral_le.mp hces
  obtain ⟨ω, M, hω, hM, hb⟩ := exists_growthBound_nonneg S
  let B₀ : ℝ := M * Real.exp (ω * (t₀ : ℝ))
  have hι_norm := norm_ofRealCLM_compLpL (μ := μ) ENNReal.one_ne_top
  have hhead : ∀ (z : Lp ℂ 1 μ) (b : ℝ), 0 ≤ b → b ≤ (t₀ : ℝ) →
      ∫ s in (0 : ℝ)..b, ‖S.realOperator s z‖ ≤ b * B₀ * ‖z‖ := fun z b hb0 hbt ↦
    calc ∫ s in (0 : ℝ)..b, ‖S.realOperator s z‖
        ≤ ∫ _ in (0 : ℝ)..b, B₀ * ‖z‖ := intervalIntegral.integral_mono_on hb0
          ((S.continuous_realOperator_apply z).norm.intervalIntegrable 0 b)
          intervalIntegrable_const fun s hs ↦ ((S.realOperator s).le_opNorm z).trans
            (mul_le_mul_of_nonneg_right ((hb.bound s hs.1).trans (by
              dsimp [B₀]; gcongr; exact hs.2.trans hbt)) (norm_nonneg z))
      _ = b * B₀ * ‖z‖ := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
  refine ⟨16 * (B₀ + 2 * C₀), by positivity, fun x t ht ↦ ?_⟩
  have hcone : ∀ y : Lp ℝ 1 μ, 0 ≤ y →
      ∫ s in (0 : ℝ)..t, ‖S.realOperator s (Complex.ofRealCLM.compLpL 1 μ y)‖ ^ (1 : ℝ≥0∞).toReal ≤
        ((B₀ + 2 * C₀) * t) * ‖y‖ ^ (1 : ℝ≥0∞).toReal := fun y hy ↦ by
    simp only [ENNReal.toReal_one, Real.rpow_one]
    let ιy := Complex.ofRealCLM.compLpL 1 μ y
    rcases le_or_gt t (t₀ : ℝ) with hle | hgt
    · refine (hhead ιy t ht.le hle).trans ?_
      rw [hι_norm]
      calc t * B₀ * ‖y‖ ≤ t * (B₀ + 2 * C₀) * ‖y‖ := by gcongr; linarith
        _ = (B₀ + 2 * C₀) * t * ‖y‖ := by ring
    · rw [← intervalIntegral.integral_add_adjacent_intervals
          ((S.continuous_realOperator_apply ιy).norm.intervalIntegrable (μ := volume) 0 (t₀ : ℝ))
          ((S.continuous_realOperator_apply ιy).norm.intervalIntegrable (μ := volume) (t₀ : ℝ) t)]
      have h1 : ∫ s in (0 : ℝ)..(t₀ : ℝ), ‖S.realOperator s ιy‖ ≤ B₀ * t * ‖y‖ := by
        refine (hhead ιy (t₀ : ℝ) t₀.coe_nonneg le_rfl).trans ?_
        rw [hι_norm, mul_comm (t₀ : ℝ) B₀]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgt.le (by positivity))
          (norm_nonneg y)
      have hcone_s : ∀ s : ℝ, (t₀ : ℝ) ≤ s → ∀ᵐ ω' ∂μ,
          (S.realOperator s ιy ω').im = 0 ∧ 0 ≤ (S.realOperator s ιy ω').re := fun s hs ↦ by
        rw [S.realOperator_def]
        exact ht₀ s.toNNReal ((Real.le_toNNReal_iff_coe_le (t₀.coe_nonneg.trans hs)).mpr hs)
          (lp_cone_ofReal_ae hy)
      have h2 : ∫ s in (t₀ : ℝ)..t, ‖S.realOperator s ιy‖ ≤ 2 * C₀ * t * ‖y‖ := by
        rw [l1_intervalIntegral_norm_eq hgt.le hcone_s]
        have ht₀_int : ‖∫ s in (0 : ℝ)..(t₀ : ℝ), S.realOperator s ιy‖ ≤ C₀ * t * ‖ιy‖ := by
          rcases eq_or_lt_of_le t₀.coe_nonneg with ht₀0 | ht₀_pos
          · rw [← ht₀0, intervalIntegral.integral_same, norm_zero]; positivity
          · exact (hbound (t₀ : ℝ) ht₀_pos ιy).trans (by gcongr)
        exact (norm_sub_le _ _).trans ((add_le_add (hbound t ht ιy) ht₀_int).trans_eq
          (by rw [hι_norm]; ring))
      linarith
  have hres := semigroup_real_to_complex_integral_rpow ENNReal.one_ne_top hS ht.le
    (mul_nonneg (by positivity) ht.le) hcone x
  simp only [ENNReal.toReal_one, Real.rpow_one] at hres; norm_num at hres; linarith

end ContinuousOrbitBounds

/-! ### 4. Discrete $L^p$ Orbit-Sum Estimate -/

section DiscreteOrbitBounds

private lemma discrete_real_to_complex_sum_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞)
    (T : Lp ℂ p μ →L[ℂ] Lp ℂ p μ) {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hcone : ∀ y : Lp ℝ p μ, 0 ≤ y →
      ∑ k ∈ Finset.range n, ‖(T ^ k) (Complex.ofRealCLM.compLpL p μ y)‖ ^ p.toReal ≤
        B * ‖y‖ ^ p.toReal) (x : Lp ℂ p μ) :
    ∑ k ∈ Finset.range n, ‖(T ^ k) x‖ ^ p.toReal ≤
      (4 : ℝ) ^ (p.toReal + 1) * B * ‖x‖ ^ p.toReal := by
  have hr_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hptop
  let ι := Complex.ofRealCLM.compLpL p μ
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hna, hnb, hnc, hnd, hx_eq⟩ := lp_complex_decomp x
  calc ∑ k ∈ Finset.range n, ‖(T ^ k) x‖ ^ p.toReal
      ≤ ∑ k ∈ Finset.range n, (4 : ℝ) ^ p.toReal * (‖(T ^ k) (ι a)‖ ^ p.toReal +
          ‖(T ^ k) (ι b)‖ ^ p.toReal + ‖(T ^ k) (ι c)‖ ^ p.toReal +
          ‖(T ^ k) (ι d)‖ ^ p.toReal) := Finset.sum_le_sum fun k _ ↦
        lp_complex_linear_rpow_four_le hptop ((T ^ k).restrictScalars ℝ)
          (fun w ↦ (T ^ k).map_smul Complex.I w) hx_eq
    _ = (4 : ℝ) ^ p.toReal * ((∑ k ∈ Finset.range n, ‖(T ^ k) (ι a)‖ ^ p.toReal) +
          (∑ k ∈ Finset.range n, ‖(T ^ k) (ι b)‖ ^ p.toReal) +
          (∑ k ∈ Finset.range n, ‖(T ^ k) (ι c)‖ ^ p.toReal) +
          (∑ k ∈ Finset.range n, ‖(T ^ k) (ι d)‖ ^ p.toReal)) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (4 : ℝ) ^ p.toReal * (B * ‖a‖ ^ p.toReal + B * ‖b‖ ^ p.toReal +
          B * ‖c‖ ^ p.toReal + B * ‖d‖ ^ p.toReal) := mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (add_le_add (hcone a ha) (hcone b hb)) (hcone c hc))
          (hcone d hd)) (Real.rpow_nonneg (by positivity) _)
    _ ≤ (4 : ℝ) ^ (p.toReal + 1) * B * ‖x‖ ^ p.toReal :=
        four_rpow_add_le hr_pos.le hB (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
          (norm_nonneg _) hna hnb hnc hnd

/-- Discrete $L^p$ orbit-sum estimate: if $T$ is a uniformly eventually positive discrete Cesàro
bounded complex-linear operator on `Lp ℂ p μ` ($1 \le p < \infty$), then there exists
$C > 0$ such that $\sum_{k=0}^{n-1} \|T^k x\|_{L^p}^p \le C n^p \|x\|_{L^p}^p$ for every
$x \in L^p(\mu)$ and every $n \ge 1$. -/
theorem sum_norm_rpow_le_of_lp_discreteCesaroBounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞)
    {T : Lp ℂ p μ →L[ℂ] Lp ℂ p μ} (hpos : IsLpDiscreteUniformlyEventuallyPositive T)
    (hces : IsDiscreteCesaroBounded T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Lp ℂ p μ) (n : ℕ), 1 ≤ n →
      ∑ k ∈ Finset.range n, ‖(T ^ k) x‖ ^ p.toReal ≤ C * (n : ℝ) ^ p.toReal * ‖x‖ ^ p.toReal := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  obtain ⟨n₀, hn₀⟩ := isLpDiscreteUniformlyEventuallyPositive_iff.mp hpos
  obtain ⟨C₀, hC₀, hbound⟩ := isDiscreteCesaroBounded_iff_forall_apply.mp hces
  let ι := Complex.ofRealCLM.compLpL p μ
  let π := Complex.reCLM.compLpL p μ
  let Treal : ℕ → (Lp ℝ p μ →L[ℝ] Lp ℝ p μ) := fun k ↦ π.comp (((T ^ k).restrictScalars ℝ).comp ι)
  have hι_norm := norm_ofRealCLM_compLpL (μ := μ) hptop
  have hTreal_cone : ∀ {k : ℕ}, n₀ ≤ k → ∀ {y : Lp ℝ p μ}, 0 ≤ y →
      0 ≤ Treal k y ∧ ι (Treal k y) = (T ^ k) (ι y) ∧ ‖Treal k y‖ = ‖(T ^ k) (ι y)‖ :=
    fun {_} hk {_} hy ↦ lp_cone_lift hptop (hn₀ _ hk (lp_cone_ofReal_ae hy))
  let K_head : ℝ := ∑ k ∈ Finset.range n₀, ‖T ^ k‖ ^ p.toReal
  have hK_head_nn : 0 ≤ K_head := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hhead : ∀ (x : Lp ℝ p μ) (n : ℕ), 1 ≤ n →
      ∑ k ∈ Finset.range (min n n₀), ‖(T ^ k) (ι x)‖ ^ p.toReal ≤
        K_head * (n : ℝ) ^ p.toReal * ‖x‖ ^ p.toReal := fun x n hn ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ p.toReal := Real.one_le_rpow (by exact_mod_cast hn) hr_pos.le
    calc ∑ k ∈ Finset.range (min n n₀), ‖(T ^ k) (ι x)‖ ^ p.toReal
        ≤ ∑ k ∈ Finset.range n₀, ‖(T ^ k) (ι x)‖ ^ p.toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_right n n₀))
            fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      _ ≤ ∑ k ∈ Finset.range n₀, (‖T ^ k‖ * ‖x‖) ^ p.toReal :=
          Finset.sum_le_sum fun k _ ↦ Real.rpow_le_rpow (norm_nonneg _)
            (((T ^ k).le_opNorm (ι x)).trans_eq (by rw [hι_norm])) hr_pos.le
      _ = K_head * 1 * ‖x‖ ^ p.toReal := by
          dsimp [K_head]; simp_rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg x), ← Finset.sum_mul]
          ring
      _ ≤ K_head * (n : ℝ) ^ p.toReal * ‖x‖ ^ p.toReal := by gcongr
  have htail_norm : ∀ (x : Lp ℝ p μ) (n : ℕ), n₀ < n →
      ‖∑ k ∈ Finset.Ico n₀ n, (T ^ k) (ι x)‖ ≤ 2 * C₀ * (n : ℝ) * ‖x‖ := fun x n hn ↦ by
    rcases Nat.eq_zero_or_pos n₀ with rfl | hn₀_pos
    · rw [Nat.Ico_zero_eq_range]
      refine (hbound n (by omega) (ι x)).trans ?_
      rw [hι_norm]; gcongr; linarith
    · rw [eq_sub_of_add_eq' (Finset.sum_range_add_sum_Ico (fun k ↦ (T ^ k) (ι x)) hn.le)]
      have hn₀_le : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.le
      refine (norm_sub_le _ _).trans ((add_le_add (hbound n (by omega) (ι x))
        (hbound n₀ hn₀_pos (ι x))).trans ?_)
      rw [hι_norm]
      calc C₀ * (n : ℝ) * ‖x‖ + C₀ * (n₀ : ℝ) * ‖x‖
          ≤ C₀ * (n : ℝ) * ‖x‖ + C₀ * (n : ℝ) * ‖x‖ := by gcongr
        _ = 2 * C₀ * (n : ℝ) * ‖x‖ := by ring
  have hreal_cone : ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ (x : Lp ℝ p μ), 0 ≤ x → ∀ (n : ℕ), 1 ≤ n →
      ∑ k ∈ Finset.range n, ‖(T ^ k) (ι x)‖ ^ p.toReal ≤
        K₀ * (n : ℝ) ^ p.toReal * ‖x‖ ^ p.toReal := by
    rcases eq_or_lt_of_le hp1 with hp_eq1 | hp_gt1
    · subst hp_eq1
      refine ⟨K_head + 2 * C₀ + 1, by positivity, fun x hx n hn ↦ ?_⟩
      simp only [ENNReal.toReal_one, Real.rpow_one]
      rcases le_or_gt n n₀ with hle | hgt
      · have h1 := hhead x n hn; rw [min_eq_left hle] at h1
        simp only [ENNReal.toReal_one, Real.rpow_one] at h1
        have : 0 ≤ (2 * C₀ + 1) * (n : ℝ) * ‖x‖ := by positivity
        linarith
      · have h1 := hhead x n hn; rw [min_eq_right hgt.le] at h1
        simp only [ENNReal.toReal_one, Real.rpow_one] at h1
        have hY_nn : 0 ≤ ∑ k ∈ Finset.Ico n₀ n, Treal k x :=
          Finset.sum_nonneg fun k hk ↦ (hTreal_cone (Finset.mem_Ico.mp hk).1 hx).1
        have h2 : ∑ k ∈ Finset.Ico n₀ n, ‖(T ^ k) (ι x)‖ ≤ 2 * C₀ * (n : ℝ) * ‖x‖ := by
          have hcongr : ∀ k ∈ Finset.Ico n₀ n, ‖(T ^ k) (ι x)‖ = l1IntegralCLM μ (Treal k x) :=
            fun k hk ↦ by
              have hk_ge := (Finset.mem_Ico.mp hk).1
              rw [← (hTreal_cone hk_ge hx).2.2,
                MeasureTheory.L1.norm_eq_integral_of_nonneg (hTreal_cone hk_ge hx).1]; rfl
          rw [Finset.sum_congr rfl hcongr, ← map_sum (l1IntegralCLM μ),
            show l1IntegralCLM μ (∑ k ∈ Finset.Ico n₀ n, Treal k x) =
              ‖∑ k ∈ Finset.Ico n₀ n, Treal k x‖ from
              (MeasureTheory.L1.norm_eq_integral_of_nonneg hY_nn).symm,
            ← hι_norm, map_sum,
            Finset.sum_congr rfl fun k hk ↦ (hTreal_cone (Finset.mem_Ico.mp hk).1 hx).2.1]
          exact htail_norm x n hgt
        rw [← Finset.sum_range_add_sum_Ico (fun k ↦ ‖(T ^ k) (ι x)‖) hgt.le]
        have : 0 ≤ 1 * (n : ℝ) * ‖x‖ := by positivity
        linarith
    · have hr_gt1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hptop hp_gt1
      let q_real : ℝ := p.toReal.conjExponent
      have hrq : p.toReal.HolderConjugate q_real := Real.HolderConjugate.conjExponent hr_gt1
      refine ⟨K_head + (2 * C₀) ^ p.toReal + 1, by positivity, fun x hx n hn ↦ ?_⟩
      rcases le_or_gt n n₀ with hle | hgt
      · have h1 := hhead x n hn; rw [min_eq_left hle] at h1
        have : 0 ≤ ((2 * C₀) ^ p.toReal + 1) * (n : ℝ) ^ p.toReal * ‖x‖ ^ p.toReal := by
          positivity
        linarith
      · have h1 := hhead x n hn; rw [min_eq_right hgt.le] at h1
        let M : ℕ := n - n₀
        let w : ℕ → Lp ℝ p μ := fun i ↦ Treal (n₀ + i) x
        have hw_nn : ∀ i : ℕ, 0 ≤ w i := fun i ↦ (hTreal_cone (Nat.le_add_right n₀ i) hx).1
        let Y : Lp ℝ p μ := ∑ i ∈ Finset.range M, w i
        have hY_nn : 0 ≤ Y := Finset.sum_nonneg fun i _ ↦ hw_nn i
        have hY_norm : ‖Y‖ ≤ 2 * C₀ * (n : ℝ) * ‖x‖ := by
          have hι_Y : ι Y = ∑ k ∈ Finset.Ico n₀ n, (T ^ k) (ι x) := by
            dsimp [Y]; rw [map_sum, Finset.sum_Ico_eq_sum_range]
            exact Finset.sum_congr rfl fun i _ ↦ (hTreal_cone (Nat.le_add_right n₀ i) hx).2.1
          rw [← hι_norm Y, hι_Y]; exact htail_norm x n hgt
        have hrat_order : ∀ (c : Fin M → ℚ), (∀ i : Fin M, 0 ≤ c i) →
            ∑ i : Fin M, (1 : ℝ) * ((c i : ℝ) ^ q_real) ≤ 1 →
            ∑ i : Fin M, ((1 : ℝ) * (c i : ℝ)) • w i.1 ≤ Y := fun c hc_nn hc_norm ↦ by
          calc ∑ i : Fin M, ((1 : ℝ) * (c i : ℝ)) • w i.1
              ≤ ∑ i : Fin M, w i.1 := Finset.sum_le_sum fun i _ ↦ by
                have hci_le1 : (c i : ℝ) ≤ 1 := by
                  by_contra! hgt1
                  have h1 := Real.one_lt_rpow hgt1 hrq.symm.pos
                  have h2 : (1 : ℝ) * (c i : ℝ) ^ q_real ≤
                      ∑ j : Fin M, (1 : ℝ) * (c j : ℝ) ^ q_real :=
                    Finset.single_le_sum (fun j _ ↦ mul_nonneg zero_le_one
                      (Real.rpow_nonneg (Rat.cast_nonneg.mpr (hc_nn j)) q_real))
                      (Finset.mem_univ i)
                  linarith
                rw [one_mul, ← sub_nonneg]
                simpa [sub_smul] using lp_smul_nonneg (sub_nonneg.mpr hci_le1) (hw_nn i.1)
            _ = Y := Fin.sum_univ_eq_sum_range w M
        have hw_rpow := lp_finset_weighted_norm_rpow_le hp0 hptop hr_gt1 hrq zero_lt_one
          (fun i _ ↦ hw_nn i) hY_nn hrat_order
        simp only [one_mul] at hw_rpow
        have h2 : ∑ k ∈ Finset.Ico n₀ n, ‖(T ^ k) (ι x)‖ ^ p.toReal ≤
            (2 * C₀) ^ p.toReal * (n : ℝ) ^ p.toReal * ‖x‖ ^ p.toReal := by
          rw [Finset.sum_Ico_eq_sum_range, Finset.sum_congr rfl fun i _ ↦ by
            rw [← (hTreal_cone (Nat.le_add_right n₀ i) hx).2.2]]
          calc ∑ i ∈ Finset.range M, ‖w i‖ ^ p.toReal ≤ ‖Y‖ ^ p.toReal := hw_rpow
            _ ≤ (2 * C₀ * (n : ℝ) * ‖x‖) ^ p.toReal :=
                Real.rpow_le_rpow (norm_nonneg _) hY_norm hr_pos.le
            _ = (2 * C₀) ^ p.toReal * (n : ℝ) ^ p.toReal * ‖x‖ ^ p.toReal := by
                rw [Real.mul_rpow (by positivity) (norm_nonneg x),
                  Real.mul_rpow (by positivity) (Nat.cast_nonneg n)]
        rw [← Finset.sum_range_add_sum_Ico (fun k ↦ ‖(T ^ k) (ι x)‖ ^ p.toReal) hgt.le]
        have : 0 ≤ 1 * (n : ℝ) ^ p.toReal * ‖x‖ ^ p.toReal := by positivity
        linarith
  obtain ⟨K₀, hK₀, hreal⟩ := hreal_cone
  exact ⟨(4 : ℝ) ^ (p.toReal + 1) * K₀, by positivity, fun x n hn ↦
    (discrete_real_to_complex_sum_rpow hptop T (by positivity)
      (fun y hy ↦ hreal y hy n hn) x).trans_eq (by ring)⟩

end DiscreteOrbitBounds

end Papers.arxiv_2207_08443

end
