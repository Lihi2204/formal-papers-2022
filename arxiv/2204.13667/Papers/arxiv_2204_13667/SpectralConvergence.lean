module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Khartov, "On weak convergence of
   quasi-infinitely divisible laws", arXiv:2204.13667 (v1), https://arxiv.org/abs/2204.13667,
   DOI: https://doi.org/10.2140/pjm.2023.322.341. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_13667.FourierStieltjes
public import Papers.arxiv_2204_13667.ZolotarevKernel

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Measure.LevyConvergence

/-!
# Weak and Basic Spectral Convergence Under Bounded Total Variation

Sufficient, necessary, and two-way weak convergence theorems for sequences of quasi-infinitely
divisible cumulative distribution functions whose Zolotarev spectral functions have uniformly
bounded total variation, proved under standard Lean axioms (`arXiv:2204.13667v1`, Sections 3–4).

## Main declarations

* `exists_hasQIDSpectralPair_and_weaklyConvergesBV_of_weaklyConvergesBV_spectral`
* `exists_hasQIDSpectralPair_of_weaklyConvergesBV_of_totalVariation_bdd`
* `exists_hasQIDSpectralPair_and_weaklyConvergesBV_of_isRelativelyCompact`
* `weaklyConvergesBV_of_isRelativelyCompact_of_totalVariation_bdd`
* `weaklyConvergesBV_iff_of_totalVariation_bdd`

## Source correspondence

* `arXiv:2204.13667v1`, Section 3 (`\label{th_LPS1}`, `main.tex` lines 288–290): Theorem 3
  (`exists_hasQIDSpectralPair_and_weaklyConvergesBV_of_weaklyConvergesBV_spectral`).
* `arXiv:2204.13667v1`, Sections 3 & 4 (`\label{th_FnconvtoF}`, `main.tex` lines 321–323,
  589–777): Theorem 5
  (`exists_hasQIDSpectralPair_of_weaklyConvergesBV_of_totalVariation_bdd`).
* `arXiv:2204.13667v1`, Sections 3 & 4 (`\label{th_FnconvtoF_suff}`, `main.tex` lines 364–378,
  847–861): Theorem 7, Corollary 3, and
  Theorem 8 (`exists_hasQIDSpectralPair_and_weaklyConvergesBV_of_isRelativelyCompact`,
  `weaklyConvergesBV_of_isRelativelyCompact_of_totalVariation_bdd`,
  `weaklyConvergesBV_iff_of_totalVariation_bdd`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_13667

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Sufficient condition from weak spectral convergence -/

section WeakSpectralSufficiency

private lemma cdfProbabilityMeasure_cdf_eq (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (cdfProbabilityMeasure (isCdf_cdf ν) : Measure ℝ) = ν := by
  let S := (isCdf_cdf ν).toStieltjesFunction
  have htend : Tendsto S atBot (nhds 0) := by
    rw [IsCdf.coe_toStieltjesFunction]; exact (isCdf_cdf ν).tendsto_atBot
  exact Measure.ext_of_Iic _ _ fun x ↦ by
    rw [coe_cdfProbabilityMeasure, S.measure_Iic htend x, IsCdf.coe_toStieltjesFunction, sub_zero,
      cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]

/-- If a sequence of quasi-infinitely divisible distribution functions `F_seq` has Zolotarev
spectral pairs `(γ_seq n, G_seq n)` at centering parameter `τ` with `γ_seq → γ` and `G_seq`
converging weakly in bounded variation to `G`, then `(γ, G)` is the Zolotarev spectral pair of a
cumulative distribution function `F` to which `F_seq` converges weakly. -/
theorem exists_hasQIDSpectralPair_and_weaklyConvergesBV_of_weaklyConvergesBV_spectral
    {τ : ℝ} {F_seq : ℕ → ℝ → ℝ} {γ_seq : ℕ → ℝ} {G_seq : ℕ → ℝ → ℝ} {γ : ℝ} {G : ℝ → ℝ}
    (hQID : ∀ n, HasQIDSpectralPair τ (F_seq n) (γ_seq n) (G_seq n))
    (hγ : Filter.Tendsto γ_seq Filter.atTop (nhds γ))
    (hG : WeaklyConvergesBV G_seq G) :
    ∃ F : ℝ → ℝ, HasQIDSpectralPair τ F γ G ∧ WeaklyConvergesBV F_seq F := by
  have hτ : 0 < τ := (hQID 0).pos_tau
  have hFn (n : ℕ) : IsCdf (F_seq n) := (hQID n).isCdf
  rcases weaklyConvergesBV_iff_complex.mp hG with ⟨_, hG_bv, hG_int⟩
  let f : ℝ → ℂ := fun t ↦ Complex.exp (zolotarevExponent τ γ G t)
  have hf_cont : Continuous f :=
    Complex.continuous_exp.comp (continuous_zolotarevExponent hτ γ G)
  have hcf_tendsto (t : ℝ) :
      Tendsto (fun n ↦ MeasureTheory.charFun (cdfProbabilityMeasure (hFn n) : Measure ℝ) t)
        atTop (nhds (f t)) := by
    have hst := hG_int (zolotarevKernel t τ) (continuous_zolotarevKernel hτ t)
      (isBounded_range_zolotarevKernel hτ t)
    have hdr : Tendsto (fun n ↦ Complex.I * (t : ℂ) * (γ_seq n : ℂ))
        atTop (nhds (Complex.I * (t : ℂ) * (γ : ℂ))) :=
      ((Complex.continuous_ofReal.tendsto γ).comp hγ).const_mul (Complex.I * (t : ℂ))
    have hexp : Tendsto (fun n ↦ zolotarevExponent τ (γ_seq n) (G_seq n) t)
        atTop (nhds (zolotarevExponent τ γ G t)) := by
      simp only [zolotarevExponent_def]
      exact hdr.add hst
    have hcexp := (Complex.continuous_exp.tendsto _).comp hexp
    refine hcexp.congr fun n ↦ ?_
    rw [Function.comp_apply, ← (hQID n).charFunCdf_eq t, charFunCdf_eq_charFun (hFn n) t]
  obtain ⟨μ₀, ⟨hchar₀, hμ₀⟩, -⟩ :=
    TauCeti.exists_probabilityMeasure_of_tendsto_charFun hf_cont.continuousAt hcf_tendsto
  let F : ℝ → ℝ := fun x ↦ cdf (μ₀ : Measure ℝ) x
  have hF : IsCdf F := isCdf_cdf (μ₀ : Measure ℝ)
  have hμF : cdfProbabilityMeasure hF = μ₀ :=
    Subtype.ext (cdfProbabilityMeasure_cdf_eq (μ₀ : Measure ℝ))
  refine ⟨F, hasQIDSpectralPair_iff.mpr ⟨hτ, hF, hG_bv, fun t ↦ ?_⟩,
    (weaklyConvergesBV_iff_tendsto_probabilityMeasure hFn hF).mpr (hμF.symm ▸ hμ₀)⟩
  rw [charFunCdf_eq_charFun hF t, cdfProbabilityMeasure_cdf_eq, congr_fun hchar₀ t]

end WeakSpectralSufficiency

/-! ### Necessary spectral convergence under bounded total variation -/

section BoundedVariationClosure

private lemma exists_forall_le_of_isBoundedUnder {u : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop u) : ∃ B₀ : ℝ, ∀ n, u n ≤ B₀ := by
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_map.mp hC)
  refine ⟨max C (∑ i ∈ Finset.range N₀, u i), fun n ↦ ?_⟩
  by_cases hn : N₀ ≤ n
  · exact (hN₀ n hn).trans (le_max_left _ _)
  · exact (Finset.single_le_sum (fun i _ ↦ h0 i)
      (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))).trans (le_max_right _ _)

private lemma norm_charFunCdf_ge_of_weaklyConvergesBV
    {τ : ℝ} {F_seq : ℕ → ℝ → ℝ} {γ_seq : ℕ → ℝ} {G_seq : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {B : ℝ}
    (hQID : ∀ n, HasQIDSpectralPair τ (F_seq n) (γ_seq n) (G_seq n))
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ totalVariationReal (G_seq n)))
    (hB : limsup (fun n ↦ totalVariationReal (G_seq n)) atTop ≤ B)
    (hw : WeaklyConvergesBV F_seq F) (t : ℝ) :
    Real.exp (-(t ^ 2 / 2 + 2) * B) ≤ ‖charFunCdf F t‖ := by
  have hnorm_lim : Tendsto (fun n ↦ ‖charFunCdf (F_seq n) t‖) atTop (nhds ‖charFunCdf F t‖) :=
    (continuous_norm.tendsto _).comp (tendsto_charFunCdf_of_weaklyConvergesBV hw t)
  have hε_le {ε : ℝ} (hε : 0 < ε) :
      Real.exp (-(t ^ 2 / 2 + 2) * (B + ε)) ≤ ‖charFunCdf F t‖ := by
    refine ge_of_tendsto hnorm_lim ?_
    filter_upwards [eventually_lt_of_limsup_lt (lt_add_of_le_of_pos hB hε) hbdd] with n hn
    refine (Real.exp_le_exp.mpr ?_).trans ((hQID n).norm_charFunCdf_ge t)
    have hc : 0 ≤ t ^ 2 / 2 + 2 := by positivity
    nlinarith
  have hseq : Tendsto (fun k : ℕ ↦ Real.exp (-(t ^ 2 / 2 + 2) * (B + 1 / ((k : ℝ) + 1))))
      atTop (nhds (Real.exp (-(t ^ 2 / 2 + 2) * (B + 0)))) :=
    (Real.continuous_exp.tendsto _).comp
      (((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)).const_mul _)
  rw [add_zero] at hseq
  exact le_of_tendsto hseq (Eventually.of_forall fun k ↦ hε_le (by positivity))

private lemma charFunCdf_ne_zero_of_weaklyConvergesBV
    {τ : ℝ} {F_seq : ℕ → ℝ → ℝ} {γ_seq : ℕ → ℝ} {G_seq : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {B : ℝ}
    (hQID : ∀ n, HasQIDSpectralPair τ (F_seq n) (γ_seq n) (G_seq n))
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ totalVariationReal (G_seq n)))
    (hB : limsup (fun n ↦ totalVariationReal (G_seq n)) atTop ≤ B)
    (hw : WeaklyConvergesBV F_seq F) (t : ℝ) :
    charFunCdf F t ≠ 0 :=
  norm_pos_iff.mp ((Real.exp_pos _).trans_le
    (norm_charFunCdf_ge_of_weaklyConvergesBV hQID hbdd hB hw t))

private noncomputable def secondDiff (Φ : ℝ → ℂ) (t s : ℝ) : ℂ :=
  Φ t - (1 / 2 : ℂ) * (Φ (t - s) + Φ (t + s))

private lemma secondDiff_apply (Φ : ℝ → ℂ) (t s : ℝ) :
    secondDiff Φ t s = Φ t - (1 / 2 : ℂ) * (Φ (t - s) + Φ (t + s)) := rfl

private lemma continuous_secondDiff {Φ : ℝ → ℂ} (hΦ : Continuous Φ) (t : ℝ) :
    Continuous (secondDiff Φ t) :=
  (hΦ.comp continuous_const).sub
    (((hΦ.comp (continuous_const.sub continuous_id)).add
      (hΦ.comp (continuous_const.add continuous_id))).const_mul _)

private lemma tendsto_secondDiff {Φ_seq : ℕ → ℝ → ℂ} {Φ : ℝ → ℂ}
    (hpt : ∀ u : ℝ, Tendsto (fun n ↦ Φ_seq n u) atTop (nhds (Φ u))) (t s : ℝ) :
    Tendsto (fun n ↦ secondDiff (Φ_seq n) t s) atTop (nhds (secondDiff Φ t s)) :=
  (hpt t).sub (((hpt (t - s)).add (hpt (t + s))).const_mul (1 / 2 : ℂ))

private lemma tendstoUniformlyOn_secondDiff_prod {Φ_seq : ℕ → ℝ → ℂ} {Φ : ℝ → ℂ} {T : ℝ}
    (hunif : TendstoUniformlyOn Φ_seq Φ atTop (Icc (-(2 * T)) (2 * T))) :
    TendstoUniformlyOn (fun n (p : ℝ × ℝ) ↦ secondDiff (Φ_seq n) p.1 p.2)
      (fun p : ℝ × ℝ ↦ secondDiff Φ p.1 p.2) atTop (Icc (-T) T ×ˢ Icc (-T) T) := by
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  filter_upwards [hunif (ε / 2) (half_pos hε)] with n hn ⟨t, s⟩ ⟨ht, hs⟩
  have ht2 : t ∈ Icc (-(2 * T)) (2 * T) := ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have htm : t - s ∈ Icc (-(2 * T)) (2 * T) :=
    ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  have htp : t + s ∈ Icc (-(2 * T)) (2 * T) :=
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have h1 : ‖Φ_seq n t - Φ t‖ < ε / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hn t ht2
  have h2 : ‖Φ_seq n (t - s) - Φ (t - s)‖ < ε / 2 := by
    simpa [dist_eq_norm, norm_sub_rev] using hn (t - s) htm
  have h3 : ‖Φ_seq n (t + s) - Φ (t + s)‖ < ε / 2 := by
    simpa [dist_eq_norm, norm_sub_rev] using hn (t + s) htp
  rw [dist_eq_norm, norm_sub_rev, secondDiff_apply, secondDiff_apply,
    show Φ_seq n t - (1 / 2 : ℂ) * (Φ_seq n (t - s) + Φ_seq n (t + s)) -
        (Φ t - (1 / 2 : ℂ) * (Φ (t - s) + Φ (t + s))) =
      (Φ_seq n t - Φ t) -
        (1 / 2 : ℂ) * ((Φ_seq n (t - s) - Φ (t - s)) + (Φ_seq n (t + s) - Φ (t + s))) by ring]
  have hsub := norm_sub_le (Φ_seq n t - Φ t)
    ((1 / 2 : ℂ) * ((Φ_seq n (t - s) - Φ (t - s)) + (Φ_seq n (t + s) - Φ (t + s))))
  rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at hsub
  have hadd := norm_add_le (Φ_seq n (t - s) - Φ (t - s)) (Φ_seq n (t + s) - Φ (t + s))
  linarith

private lemma norm_secondDiff_zolotarevExponent_le {τ γ B₀ : ℝ} {G : ℝ → ℝ} (hτ : 0 < τ)
    (hG : IsRightContBVZeroAtBot G) (hB₀ : totalVariationReal G ≤ B₀) (t s : ℝ) :
    ‖secondDiff (zolotarevExponent τ γ G) t s‖ ≤ (s ^ 2 / 2 + 2) * B₀ := by
  rw [secondDiff_apply, zolotarevExponent_secondDiff hτ γ G t s]
  refine (norm_stieltjesIntegral_le_mul_totalVariationReal hG
    (C := s ^ 2 / 2 + 2) fun x ↦ ?_).trans (mul_le_mul_of_nonneg_left hB₀ (by positivity))
  have hexp : ‖Complex.exp (↑t * ↑x * Complex.I)‖ = 1 := by
    simpa [Complex.ofReal_mul] using Complex.norm_exp_ofReal_mul_I (t * x)
  rw [norm_mul, hexp, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (cosineLevyKernel_nonneg s x)]
  exact cosineLevyKernel_le s x

private lemma integral_Ioc_exp_neg_le_one {h : ℝ} (hh : 0 ≤ h) :
    ∫ s in Set.Ioc (0 : ℝ) h, Real.exp (-s) ≤ 1 := by
  rw [← intervalIntegral.integral_of_le hh]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) h,
      HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-s)) s := fun s _ ↦ by
    simpa using ((hasDerivAt_id' s).fun_neg.exp).fun_neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 h)]
  simp only [neg_zero, Real.exp_zero, sub_neg_eq_add]
  linarith [Real.exp_pos (-h)]

private lemma integrableOn_secondDiff_mul_exp_neg {Φ : ℝ → ℂ} {B₀ : ℝ} (hΦ : Continuous Φ)
    (hbnd : ∀ t s : ℝ, ‖secondDiff Φ t s‖ ≤ (s ^ 2 / 2 + 2) * B₀) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ secondDiff Φ t s * (Real.exp (-s) : ℂ)) (Set.Ioi 0) volume := by
  refine (((integrableOn_sq_add_const_mul_exp_neg 4).const_mul (B₀ / 2))).mono'
    ((continuous_secondDiff hΦ t).mul (by fun_prop)).aestronglyMeasurable.restrict
    (Eventually.of_forall fun s ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact (mul_le_mul_of_nonneg_right (hbnd t s) (Real.exp_nonneg _)).trans_eq (by ring)

private lemma tendstoUniformlyOn_laplace_secondDiff {Φ_seq : ℕ → ℝ → ℂ} {Φ : ℝ → ℂ} {B₀ : ℝ}
    (hΦ_seq_cont : ∀ n, Continuous (Φ_seq n)) (hΦ_cont : Continuous Φ)
    (hbnd_seq : ∀ n t s, ‖secondDiff (Φ_seq n) t s‖ ≤ (s ^ 2 / 2 + 2) * B₀)
    (hbnd : ∀ t s, ‖secondDiff Φ t s‖ ≤ (s ^ 2 / 2 + 2) * B₀)
    (hunif : ∀ R : ℝ, 0 ≤ R → TendstoUniformlyOn Φ_seq Φ atTop (Set.Icc (-R) R))
    {T : ℝ} (hT : 0 ≤ T) :
    TendstoUniformlyOn
      (fun n t ↦ ∫ s in Set.Ioi (0 : ℝ), secondDiff (Φ_seq n) t s * (Real.exp (-s) : ℂ))
      (fun t ↦ ∫ s in Set.Ioi (0 : ℝ), secondDiff Φ t s * (Real.exp (-s) : ℂ))
      atTop (Set.Icc (-T) T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htail_lim : Tendsto (fun h : ℝ ↦ B₀ * ∫ s in Set.Ioi h, (s ^ 2 + 4) * Real.exp (-s))
      atTop (nhds 0) := by
    simpa using (tendsto_setIntegral_Ioi_sq_add_const_mul_exp_neg 4).const_mul B₀
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.mp ((tendsto_order.mp htail_lim).2 (ε / 2) (half_pos hε))
  set h_ε : ℝ := max H₀ 1
  have hh_pos : 0 < h_ε := zero_lt_one.trans_le (le_max_right H₀ 1)
  have htail_lt : B₀ * ∫ s in Set.Ioi h_ε, (s ^ 2 + 4) * Real.exp (-s) < ε / 2 :=
    hH₀ h_ε (le_max_left H₀ 1)
  set T_ε : ℝ := max T h_ε
  have hT_ε_nn : 0 ≤ T_ε := hT.trans (le_max_left T h_ε)
  have hunif_sd := tendstoUniformlyOn_secondDiff_prod (T := T_ε)
    (hunif (2 * T_ε) (by positivity))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_sd (ε / 2) (half_pos hε)] with n hn t ht
  let diff_fn : ℝ → ℂ := fun s ↦
    (secondDiff (Φ_seq n) t s - secondDiff Φ t s) * (Real.exp (-s) : ℂ)
  let dom_fn : ℝ → ℝ := fun s ↦ B₀ * ((s ^ 2 + 4) * Real.exp (-s))
  have hdom_int : IntegrableOn dom_fn (Set.Ioi 0) volume :=
    (integrableOn_sq_add_const_mul_exp_neg 4).const_mul B₀
  have hdiff_norm_le (s : ℝ) : ‖diff_fn s‖ ≤ dom_fn s := by
    dsimp only [diff_fn, dom_fn]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hsum : ‖secondDiff (Φ_seq n) t s - secondDiff Φ t s‖ ≤ (s ^ 2 + 4) * B₀ :=
      (norm_sub_le _ _).trans ((add_le_add (hbnd_seq n t s) (hbnd t s)).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_right hsum (Real.exp_nonneg _)).trans_eq (by ring)
  have hn_int : IntegrableOn (fun s ↦ ‖diff_fn s‖) (Set.Ioi 0) volume :=
    hdom_int.mono'
      (((continuous_secondDiff (hΦ_seq_cont n) t).sub (continuous_secondDiff hΦ_cont t)).mul
        (by fun_prop)).norm.aestronglyMeasurable.restrict
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hdiff_norm_le s)
  have hunion : Set.Ioc (0 : ℝ) h_ε ∪ Set.Ioi h_ε = Set.Ioi 0 := by
    ext s; simp only [mem_union, mem_Ioc, mem_Ioi]
    exact ⟨fun hs ↦ hs.elim And.left (lt_trans hh_pos),
      fun hs ↦ (le_or_gt s h_ε).imp (⟨hs, ·⟩) id⟩
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) h_ε) (Set.Ioi h_ε) :=
    Set.disjoint_left.mpr fun _ hs₁ hs₂ ↦ hs₁.2.not_gt hs₂
  have hsub_int :
      (∫ s in Set.Ioi (0 : ℝ), secondDiff (Φ_seq n) t s * (Real.exp (-s) : ℂ)) -
        (∫ s in Set.Ioi (0 : ℝ), secondDiff Φ t s * (Real.exp (-s) : ℂ)) =
      ∫ s in Set.Ioi (0 : ℝ), diff_fn s := by
    rw [← integral_sub (integrableOn_secondDiff_mul_exp_neg (hΦ_seq_cont n) (hbnd_seq n) t)
      (integrableOn_secondDiff_mul_exp_neg hΦ_cont hbnd t)]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by dsimp [diff_fn]; ring
  have hJ1 : ∫ s in Set.Ioc (0 : ℝ) h_ε, ‖diff_fn s‖ ≤ ε / 2 := by
    have hexp_cont : Continuous (fun s : ℝ ↦ (ε / 2) * Real.exp (-s)) := by fun_prop
    have hexp_int : IntegrableOn (fun s : ℝ ↦ (ε / 2) * Real.exp (-s)) (Set.Ioc 0 h_ε) volume :=
      (hexp_cont.intervalIntegrable 0 h_ε).1
    calc
      ∫ s in Set.Ioc (0 : ℝ) h_ε, ‖diff_fn s‖
        ≤ ∫ s in Set.Ioc (0 : ℝ) h_ε, (ε / 2) * Real.exp (-s) := by
          refine setIntegral_mono_on (hn_int.mono_set Set.Ioc_subset_Ioi_self) hexp_int
            measurableSet_Ioc fun s hs ↦ ?_
          dsimp only [diff_fn]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          have ht_mem : t ∈ Set.Icc (-T_ε) T_ε :=
            ⟨(neg_le_neg (le_max_left T h_ε)).trans ht.1, ht.2.trans (le_max_left T h_ε)⟩
          have hs_mem : s ∈ Set.Icc (-T_ε) T_ε :=
            ⟨by linarith [hs.1, hT_ε_nn], hs.2.trans (le_max_right T h_ε)⟩
          have hpt_lt := hn (t, s) ⟨ht_mem, hs_mem⟩
          rw [dist_eq_norm, norm_sub_rev] at hpt_lt
          exact hpt_lt.le
      _ = (ε / 2) * ∫ s in Set.Ioc (0 : ℝ) h_ε, Real.exp (-s) := integral_const_mul _ _
      _ ≤ (ε / 2) * 1 :=
          mul_le_mul_of_nonneg_left (integral_Ioc_exp_neg_le_one hh_pos.le) (by positivity)
      _ = ε / 2 := mul_one _
  have hJ2 : ∫ s in Set.Ioi h_ε, ‖diff_fn s‖ < ε / 2 := by
    have hsub_ioi : Set.Ioi h_ε ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi hh_pos.le
    calc
      ∫ s in Set.Ioi h_ε, ‖diff_fn s‖
        ≤ ∫ s in Set.Ioi h_ε, dom_fn s :=
          setIntegral_mono_on (hn_int.mono_set hsub_ioi) (hdom_int.mono_set hsub_ioi)
            measurableSet_Ioi fun s _ ↦ hdiff_norm_le s
      _ = B₀ * ∫ s in Set.Ioi h_ε, (s ^ 2 + 4) * Real.exp (-s) := integral_const_mul _ _
      _ < ε / 2 := htail_lt
  rw [dist_eq_norm, norm_sub_rev, hsub_int]
  calc
    ‖∫ s in Set.Ioi (0 : ℝ), diff_fn s‖
      ≤ ∫ s in Set.Ioi (0 : ℝ), ‖diff_fn s‖ := norm_integral_le_integral_norm _
    _ = (∫ s in Set.Ioc (0 : ℝ) h_ε, ‖diff_fn s‖) + ∫ s in Set.Ioi h_ε, ‖diff_fn s‖ := by
        rw [← hunion, setIntegral_union hdisj measurableSet_Ioi
          (hn_int.mono_set Set.Ioc_subset_Ioi_self)
          (hn_int.mono_set (Set.Ioi_subset_Ioi hh_pos.le))]
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hJ1 hJ2
    _ = ε := add_halves ε

private lemma continuous_of_tendstoUniformlyOn_Icc {g_seq : ℕ → ℝ → ℂ} {g : ℝ → ℂ}
    (hcont : ∀ n, Continuous (g_seq n))
    (hunif : ∀ T : ℝ, 0 ≤ T → TendstoUniformlyOn g_seq g atTop (Set.Icc (-T) T)) :
    Continuous g := by
  rw [continuous_iff_continuousAt]
  intro t₀
  set T : ℝ := |t₀| + 1
  have hon : ContinuousOn g (Set.Icc (-T) T) :=
    (hunif T (by positivity)).continuousOn
      (Eventually.of_forall fun n ↦ (hcont n).continuousOn).frequently
  exact hon.continuousAt (Icc_mem_nhds (by dsimp [T]; linarith [neg_abs_le t₀])
    (by dsimp [T]; linarith [le_abs_self t₀]))

private lemma tendsto_stieltjesIntegral_zolotarevKernel_of_tendstoUniformlyOn
    {τ : ℝ} {G_seq : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (hτ : 0 < τ)
    (hGn : ∀ n, IsRightContBVZeroAtBot (G_seq n)) (hG : IsRightContBVZeroAtBot G)
    (hunif : ∀ T : ℝ, 0 ≤ T →
      TendstoUniformlyOn (fun n ↦ fourierStieltjes (G_seq n)) (fourierStieltjes G)
        atTop (Set.Icc (-T) T))
    (t : ℝ) :
    Tendsto (fun n ↦ stieltjesIntegral (G_seq n) (zolotarevKernel t τ))
      atTop (nhds (stieltjesIntegral G (zolotarevKernel t τ))) := by
  set R : ℝ := max |t| τ
  have hR : 0 ≤ R := hτ.le.trans (le_max_right |t| τ)
  have hW : IsRightContBVZeroAtBot (zolotarevW t τ) := isRightContBVZeroAtBot_zolotarevW hτ t
  have hint (H : ℝ → ℝ) (hH : IsRightContBVZeroAtBot H) :
      (signedStieltjesMeasure (zolotarevW t τ)).Integrable (fourierStieltjes H) :=
    integrable_signedStieltjesMeasure_of_bound (zolotarevW t τ)
      (continuous_fourierStieltjes H).aestronglyMeasurable (totalVariationReal H)
      (norm_fourierStieltjes_le_totalVariationReal hH)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := totalVariationReal (zolotarevW t τ) + 1
  have hM_pos : 0 < M := by linarith [totalVariationReal_nonneg (zolotarevW t τ)]
  let η : ℝ := ε / M
  have hη_pos : 0 < η := div_pos hε hM_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (hunif R hR) η hη_pos)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, stieltjesIntegral_zolotarevKernel_eq hτ (G_seq n) t,
    stieltjesIntegral_zolotarevKernel_eq hτ G t,
    ← stieltjesSetIntegral_sub (zolotarevSupport t τ) (hint _ (hGn n)) (hint _ hG)]
  have hle : ‖stieltjesSetIntegral (zolotarevW t τ) (zolotarevSupport t τ)
      (fourierStieltjes (G_seq n) - fourierStieltjes G)‖ ≤
      η * totalVariationReal (zolotarevW t τ) := by
    refine norm_stieltjesSetIntegral_le_mul_totalVariationReal hW hη_pos.le fun s hs ↦ ?_
    rw [zolotarevSupport_eq_Icc] at hs
    have hns := hN n hn s hs
    rw [dist_eq_norm, norm_sub_rev] at hns
    exact hns.le
  have hlt : η * totalVariationReal (zolotarevW t τ) < ε := by
    have htv_lt : totalVariationReal (zolotarevW t τ) < M := by dsimp [M]; linarith
    calc
      η * totalVariationReal (zolotarevW t τ) < η * M := mul_lt_mul_of_pos_left htv_lt hη_pos
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'
  exact hle.trans_lt hlt

/-- If a sequence of quasi-infinitely divisible distribution functions `F_seq` with Zolotarev
spectral pairs `(γ_seq n, G_seq n)` at centering parameter `τ` has uniformly bounded total
variations `totalVariationReal (G_seq n)` with `limsup ≤ B` and converges weakly to a cumulative
distribution function `F`, then `F` admits a Zolotarev spectral pair `(γ, G)` at `τ` with
`totalVariationReal G ≤ B`, `γ_seq → γ`, `G_seq` converging basically to `G`, and
`limAtTop (G_seq n) → limAtTop G`. -/
theorem exists_hasQIDSpectralPair_of_weaklyConvergesBV_of_totalVariation_bdd
    {τ : ℝ} {F_seq : ℕ → ℝ → ℝ} {γ_seq : ℕ → ℝ} {G_seq : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {B : ℝ}
    (hQID : ∀ n, HasQIDSpectralPair τ (F_seq n) (γ_seq n) (G_seq n))
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ totalVariationReal (G_seq n)))
    (hB : Filter.limsup (fun n ↦ totalVariationReal (G_seq n)) Filter.atTop ≤ B)
    (hF : IsCdf F) (hw : WeaklyConvergesBV F_seq F) :
    ∃ γ : ℝ, ∃ G : ℝ → ℝ, HasQIDSpectralPair τ F γ G ∧ totalVariationReal G ≤ B ∧
      Filter.Tendsto γ_seq Filter.atTop (nhds γ) ∧
      ConvergesBasically G_seq G ∧
      Filter.Tendsto (fun n ↦ limAtTop (G_seq n)) Filter.atTop (nhds (limAtTop G)) := by
  have hτ : 0 < τ := (hQID 0).pos_tau
  have hFn (n : ℕ) : IsCdf (F_seq n) := (hQID n).isCdf
  have hGn (n : ℕ) : IsRightContBVZeroAtBot (G_seq n) := (hQID n).bv_spectral
  obtain ⟨B₀, hB₀⟩ :=
    exists_forall_le_of_isBoundedUnder (fun n ↦ totalVariationReal_nonneg (G_seq n)) hbdd
  have hf_ne : ∀ t : ℝ, charFunCdf F t ≠ 0 :=
    charFunCdf_ne_zero_of_weaklyConvergesBV hQID hbdd hB hw
  have hf_cont : Continuous (charFunCdf F) := continuous_charFunCdf F
  have hf_zero : charFunCdf F 0 = 1 := charFunCdf_zero hF
  let Φ_seq : ℕ → ℝ → ℂ := fun n ↦ zolotarevExponent τ (γ_seq n) (G_seq n)
  let Φ : ℝ → ℂ := distinguishedLog (charFunCdf F)
  have hΦ_seq_eq (n : ℕ) : distinguishedLog (charFunCdf (F_seq n)) = Φ_seq n :=
    funext (hQID n).distinguishedLog_charFunCdf_eq
  have hΦ_unif (T : ℝ) (hT : 0 ≤ T) : TendstoUniformlyOn Φ_seq Φ atTop (Set.Icc (-T) T) := by
    simpa only [hΦ_seq_eq] using tendstoUniformlyOn_distinguishedLog_Icc
      (fun n ↦ continuous_charFunCdf (F_seq n)) (fun n t ↦ (hQID n).charFunCdf_ne_zero t)
      (fun n ↦ charFunCdf_zero (hFn n)) hf_cont hf_ne hf_zero hT
      (tendstoUniformlyOn_charFunCdf_Icc hFn hF hw T)
  have hΦ_pt (t : ℝ) : Tendsto (fun n ↦ Φ_seq n t) atTop (nhds (Φ t)) :=
    (hΦ_unif |t| (abs_nonneg t)).tendsto_at ⟨neg_abs_le t, le_abs_self t⟩
  let γ : ℝ := (Φ τ).im / τ
  have hγ_tendsto : Tendsto γ_seq atTop (nhds γ) := by
    have him := ((Complex.continuous_im.tendsto (Φ τ)).comp (hΦ_pt τ)).div_const τ
    refine him.congr fun n ↦ ?_
    rw [Function.comp_apply, im_zolotarevExponent_self hτ (γ_seq n) (G_seq n),
      mul_div_cancel_left₀ _ hτ.ne']
  have hΦ_seq_cont (n : ℕ) : Continuous (Φ_seq n) :=
    continuous_zolotarevExponent hτ (γ_seq n) (G_seq n)
  have hΦ_cont : Continuous Φ := continuous_distinguishedLog hf_cont hf_ne hf_zero
  have hbnd_seq (n : ℕ) (t s : ℝ) : ‖secondDiff (Φ_seq n) t s‖ ≤ (s ^ 2 / 2 + 2) * B₀ :=
    norm_secondDiff_zolotarevExponent_le hτ (hGn n) (hB₀ n) t s
  have hbnd_Φ (t s : ℝ) : ‖secondDiff Φ t s‖ ≤ (s ^ 2 / 2 + 2) * B₀ :=
    le_of_tendsto ((continuous_norm.tendsto _).comp (tendsto_secondDiff hΦ_pt t s))
      (Eventually.of_forall fun n ↦ hbnd_seq n t s)
  let g : ℝ → ℂ := fun t ↦ ∫ s in Set.Ioi (0 : ℝ), secondDiff Φ t s * (Real.exp (-s) : ℂ)
  have hgn_eq (n : ℕ) (t : ℝ) :
      (∫ s in Set.Ioi (0 : ℝ), secondDiff (Φ_seq n) t s * (Real.exp (-s) : ℂ)) =
        fourierStieltjes (G_seq n) t :=
    integral_zolotarevExponent_secondDiff_mul_exp_neg hτ (γ_seq n) (G_seq n) t
  have hg_unif (T : ℝ) (hT : 0 ≤ T) :
      TendstoUniformlyOn (fun n ↦ fourierStieltjes (G_seq n)) g atTop (Set.Icc (-T) T) := by
    have hun := tendstoUniformlyOn_laplace_secondDiff hΦ_seq_cont hΦ_cont hbnd_seq hbnd_Φ
      hΦ_unif hT
    rwa [show (fun n t ↦ ∫ s in Set.Ioi (0 : ℝ), secondDiff (Φ_seq n) t s * (Real.exp (-s) : ℂ)) =
      fun n ↦ fourierStieltjes (G_seq n) from funext fun n ↦ funext (hgn_eq n)] at hun
  have hg_pt (t : ℝ) : Tendsto (fun n ↦ fourierStieltjes (G_seq n) t) atTop (nhds (g t)) :=
    (hg_unif |t| (abs_nonneg t)).tendsto_at ⟨neg_abs_le t, le_abs_self t⟩
  have hg_cont : Continuous g :=
    continuous_of_tendstoUniformlyOn_Icc (fun n ↦ continuous_fourierStieltjes (G_seq n)) hg_unif
  obtain ⟨G, hG_bv, hG_tv, -, hg_eq_fs, -, hbasic, hlim_fn⟩ :=
    exists_bv_of_ae_tendsto_fourierStieltjes hGn hbdd hB (Eventually.of_forall hg_pt)
  have hg_eq : g = fourierStieltjes G := funext fun t ↦ hg_eq_fs t hg_cont.continuousAt
  have hlim_top : Tendsto (fun n ↦ limAtTop (G_seq n)) atTop (nhds (limAtTop G)) :=
    hlim_fn (hg_pt 0) hg_cont.continuousAt
  have hzk_tendsto (t : ℝ) :
      Tendsto (fun n ↦ stieltjesIntegral (G_seq n) (zolotarevKernel t τ))
        atTop (nhds (stieltjesIntegral G (zolotarevKernel t τ))) :=
    tendsto_stieltjesIntegral_zolotarevKernel_of_tendstoUniformlyOn hτ hGn hG_bv
      (fun T hT ↦ hg_eq ▸ hg_unif T hT) t
  refine ⟨γ, G, hasQIDSpectralPair_iff.mpr ⟨hτ, hF, hG_bv, fun t ↦ ?_⟩, hG_tv, hγ_tendsto,
    hbasic, hlim_top⟩
  have hexp_lim : Tendsto (fun n ↦ Φ_seq n t) atTop (nhds (zolotarevExponent τ γ G t)) := by
    simp only [Φ_seq, zolotarevExponent_def]
    exact (((Complex.continuous_ofReal.tendsto γ).comp hγ_tendsto).const_mul
      (Complex.I * (t : ℂ))).add (hzk_tendsto t)
  have hΦ_eq : distinguishedLog (charFunCdf F) t = zolotarevExponent τ γ G t :=
    tendsto_nhds_unique (hΦ_pt t) hexp_lim
  rw [← exp_distinguishedLog hf_cont hf_ne hf_zero t, hΦ_eq]

end BoundedVariationClosure

/-! ### Relative compactness criteria under bounded total variation -/

section RelativeCompactnessCriteria

private lemma isBoundedUnder_subseq {u : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop u) (θ : ℕ → ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (fun k ↦ u (θ k)) := by
  obtain ⟨B₀, hB₀⟩ := exists_forall_le_of_isBoundedUnder h0 hbdd
  exact isBoundedUnder_of ⟨B₀, fun k ↦ hB₀ (θ k)⟩

private lemma hasQIDSpectralPair_of_subseq_weaklyConvergesBV
    {τ : ℝ} {F_seq : ℕ → ℝ → ℝ} {γ_seq : ℕ → ℝ} {G_seq : ℕ → ℝ → ℝ}
    {γ : ℝ} {G F_sub : ℝ → ℝ} {θ : ℕ → ℕ}
    (hQID : ∀ n, HasQIDSpectralPair τ (F_seq n) (γ_seq n) (G_seq n))
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ totalVariationReal (G_seq n)))
    (hγ : Tendsto γ_seq atTop (nhds γ))
    (hbasic : ConvergesBasically G_seq G)
    (hθ : StrictMono θ) (hF_sub : IsCdf F_sub)
    (hw_sub : WeaklyConvergesBV (fun k ↦ F_seq (θ k)) F_sub) :
    HasQIDSpectralPair τ F_sub γ G := by
  have hbdd_θ := isBoundedUnder_subseq (fun n ↦ totalVariationReal_nonneg (G_seq n)) hbdd θ
  obtain ⟨γ_sub, G_sub, hQID_sub, -, hγ_sub, hbasic_sub, -⟩ :=
    exists_hasQIDSpectralPair_of_weaklyConvergesBV_of_totalVariation_bdd
      (fun k ↦ hQID (θ k)) hbdd_θ le_rfl hF_sub hw_sub
  have hγ_eq : γ_sub = γ := tendsto_nhds_unique hγ_sub (hγ.comp hθ.tendsto_atTop)
  have hG_eq : G_sub = G := hbasic_sub.unique (hbasic.subseq hθ)
  exact hγ_eq ▸ hG_eq ▸ hQID_sub

/-- If a relatively compact sequence `F_seq` of quasi-infinitely divisible distribution functions
with Zolotarev spectral pairs `(γ_seq n, G_seq n)` at centering parameter `τ` has uniformly
bounded total variations `totalVariationReal (G_seq n)`, `γ_seq → γ`, and `G_seq` converging
basically to `G`, then `(γ, G)` is the Zolotarev spectral pair of a cumulative distribution
function `F` to which `F_seq` converges weakly. -/
theorem exists_hasQIDSpectralPair_and_weaklyConvergesBV_of_isRelativelyCompact
    {τ : ℝ} {F_seq : ℕ → ℝ → ℝ} {γ_seq : ℕ → ℝ} {G_seq : ℕ → ℝ → ℝ} {γ : ℝ} {G : ℝ → ℝ}
    (hQID : ∀ n, HasQIDSpectralPair τ (F_seq n) (γ_seq n) (G_seq n))
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ totalVariationReal (G_seq n)))
    (hcomp : IsRelativelyCompactCdfSeq F_seq)
    (hγ : Filter.Tendsto γ_seq Filter.atTop (nhds γ))
    (hbasic : ConvergesBasically G_seq G) :
    ∃ F : ℝ → ℝ, HasQIDSpectralPair τ F γ G ∧ WeaklyConvergesBV F_seq F := by
  rcases (isRelativelyCompactCdfSeq_def F_seq).mp hcomp with ⟨hFn, hsub⟩
  obtain ⟨ψ₀, hψ₀, F, hF_cdf, hw₀⟩ := hsub id strictMono_id
  have hF_QID : HasQIDSpectralPair τ F γ G :=
    hasQIDSpectralPair_of_subseq_weaklyConvergesBV hQID hbdd hγ hbasic hψ₀ hF_cdf hw₀
  refine ⟨F, hF_QID, weaklyConvergesBV_of_subseq_of_subseq hFn hF_cdf fun φ hφ ↦ ?_⟩
  obtain ⟨ψ, hψ, F', hF'_cdf, hw'⟩ := hsub φ hφ
  have hF'_QID : HasQIDSpectralPair τ F' γ G :=
    hasQIDSpectralPair_of_subseq_weaklyConvergesBV hQID hbdd hγ hbasic (hφ.comp hψ) hF'_cdf hw'
  have hEq : F' = F := eq_of_charFunCdf_eq hF'_cdf hF_cdf fun t ↦ by
    rw [hF'_QID.charFunCdf_eq t, hF_QID.charFunCdf_eq t]
  exact ⟨ψ, hψ, hEq ▸ hw'⟩

/-- If `F_seq` has Zolotarev spectral pairs `(γ_seq n, G_seq n)` at `τ` with uniformly bounded
total variations `totalVariationReal (G_seq n)`, `F` has Zolotarev spectral pair `(γ, G)` at `τ`,
`F_seq` is relatively compact, `γ_seq → γ`, and `G_seq` converges basically to `G`, then `F_seq`
converges weakly to `F`. -/
theorem weaklyConvergesBV_of_isRelativelyCompact_of_totalVariation_bdd
    {τ : ℝ} {F_seq : ℕ → ℝ → ℝ} {γ_seq : ℕ → ℝ} {G_seq : ℕ → ℝ → ℝ}
    {F : ℝ → ℝ} {γ : ℝ} {G : ℝ → ℝ}
    (hQID : ∀ n, HasQIDSpectralPair τ (F_seq n) (γ_seq n) (G_seq n))
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ totalVariationReal (G_seq n)))
    (hF : HasQIDSpectralPair τ F γ G)
    (hcomp : IsRelativelyCompactCdfSeq F_seq)
    (hγ : Filter.Tendsto γ_seq Filter.atTop (nhds γ))
    (hbasic : ConvergesBasically G_seq G) :
    WeaklyConvergesBV F_seq F := by
  obtain ⟨F', hF', hw⟩ :=
    exists_hasQIDSpectralPair_and_weaklyConvergesBV_of_isRelativelyCompact
      hQID hbdd hcomp hγ hbasic
  have hEq : F' = F := eq_of_charFunCdf_eq hF'.isCdf hF.isCdf fun t ↦ by
    rw [hF'.charFunCdf_eq t, hF.charFunCdf_eq t]
  exact hEq ▸ hw

/-- Necessary and sufficient criterion for weak convergence `F_seq → F` of quasi-infinitely
divisible distribution functions under uniformly bounded spectral total variations
`totalVariationReal (G_seq n)`, together with convergence `limAtTop (G_seq n) → limAtTop G`. -/
theorem weaklyConvergesBV_iff_of_totalVariation_bdd
    {τ : ℝ} {F_seq : ℕ → ℝ → ℝ} {γ_seq : ℕ → ℝ} {G_seq : ℕ → ℝ → ℝ}
    {F : ℝ → ℝ} {γ : ℝ} {G : ℝ → ℝ}
    (hQID : ∀ n, HasQIDSpectralPair τ (F_seq n) (γ_seq n) (G_seq n))
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ totalVariationReal (G_seq n)))
    (hF : HasQIDSpectralPair τ F γ G) :
    (WeaklyConvergesBV F_seq F ↔
      IsRelativelyCompactCdfSeq F_seq ∧
        Filter.Tendsto γ_seq Filter.atTop (nhds γ) ∧
        ConvergesBasically G_seq G) ∧
    (WeaklyConvergesBV F_seq F →
      Filter.Tendsto (fun n ↦ limAtTop (G_seq n)) Filter.atTop (nhds (limAtTop G))) := by
  have hnec (hw : WeaklyConvergesBV F_seq F) :
      (IsRelativelyCompactCdfSeq F_seq ∧
        Tendsto γ_seq atTop (nhds γ) ∧
        ConvergesBasically G_seq G) ∧
      Tendsto (fun n ↦ limAtTop (G_seq n)) atTop (nhds (limAtTop G)) := by
    obtain ⟨γ', G', hF', -, hγ', hbasic', hlim'⟩ :=
      exists_hasQIDSpectralPair_of_weaklyConvergesBV_of_totalVariation_bdd
        hQID hbdd le_rfl hF.isCdf hw
    obtain ⟨rfl, rfl⟩ := hF'.unique hF
    exact ⟨⟨hw.isRelativelyCompactCdfSeq (fun n ↦ (hQID n).isCdf) hF.isCdf, hγ', hbasic'⟩, hlim'⟩
  refine ⟨⟨fun hw ↦ (hnec hw).1, fun ⟨hcomp, hγ, hbasic⟩ ↦
    weaklyConvergesBV_of_isRelativelyCompact_of_totalVariation_bdd
      hQID hbdd hF hcomp hγ hbasic⟩, fun hw ↦ (hnec hw).2⟩

end RelativeCompactnessCriteria

end Papers.arxiv_2204_13667
