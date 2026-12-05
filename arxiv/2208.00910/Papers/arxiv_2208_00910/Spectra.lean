module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Casadio Tarabusi, Massimo A.
   Picardello, "Spherical functions and spectrum of the Laplacian on semi-homogeneous trees",
   arXiv:2208.00910, https://arxiv.org/abs/2208.00910, DOI:
   https://doi.org/10.1007/s11118-025-10244-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00910.BandSpectrum
public import Papers.arxiv_2208_00910.SpectrumDuality
public import Papers.arxiv_2208_00910.SphericalLpBehavior
public import Papers.arxiv_2208_00910.ResolventSeries
public import Papers.arxiv_2208_00910.GreenKernelAndSubdivision
public import Papers.arxiv_2208_00910.SphericalFunctions
public import Papers.arxiv_2208_00910.GeneralizedHittingAsymptotics
public import Papers.arxiv_2208_00910.GeneralizedHitting
public import Papers.arxiv_2208_00910.RadialWalk
public import PaperLib.Combinatorics.SimpleGraph.SemiHomogeneousTree

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Exact $\ell^p$-Spectra of $\mu_1$, $\mu_1^2|_{V_\pm}$, and $\mu_2^\pm$

Formalization of Sections 8–9 spectral characterizations of Casadio Tarabusi and Picardello
(`arXiv:2208.00910v1`) across all `1 ≤ p ≤ ∞` under standard Lean axioms:

1. **Exact $\ell^p$-spectrum of `laplacianCLM h p`** across all `1 ≤ p ≤ ∞`:
   `spectrum ℂ (laplacianCLM h p) = {γ : ℂ | γ ^ 2 ∈ sigmaEllipse qPlus qMinus p} ∪ {0}`
   (repaired `theo:the_spectrum_of_M1`).
2. **Exact $\ell^p$-spectra of `laplacianSqPlusCLM`, `laplacianSqMinusCLM`,
   `halvedLaplacianPlusCLM`, and `halvedLaplacianMinusCLM`**: affine spectral correspondence
   (`eq:sum_of_spectra`), `halvedLaplacianGammaPlus`/`Minus` (`eq:Gamma`), repaired
   `prop:spectrum_of_M1^2`, and refutation of the `D_p` resolvent claim on `V_+` when
   `qPlus < qMinus` and `pCrit qPlus qMinus < p`.

## Source correspondence

`ArxiV-Semihomogeneous_spectra_2022-12-18.tex`:
Sections 8–9 (`eq:sum_of_spectra`, `eq:spectrum_of_M1`, `eq:Gamma`, `prop:spectrum_of_M1^2`,
`theo:the_spectrum_of_M1`).
-/

public section

namespace Papers.arxiv_2208_00910

open SimpleGraph Filter Topology
open scoped ENNReal NNReal

/-! ### 1. Exact $\ell^p$-Spectrum of `laplacianCLM` Across `1 ≤ p ≤ ∞` -/

section FullLpSpectrum

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ}

private lemma one_lt_qmean_lp {qPlus qMinus : ℕ} (hp : 1 < qPlus) (hm : 1 < qMinus) :
    1 < qmean qPlus qMinus := by
  rw [qmean_def, Real.lt_sqrt zero_le_one, one_pow]
  exact_mod_cast lt_of_lt_of_le hp (Nat.le_mul_of_pos_right qPlus (zero_lt_one.trans hm))

private lemma mem_spectrum_laplacianCLM_of_sphericalFunc
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus)
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (γ : ℂ) (hmem : Memℓp (sphericalFunc h γ) r) :
    γ ∈ spectrum ℂ (laplacianCLM h r) := by
  let f : lp (fun _ : V ↦ ℂ) r := ⟨sphericalFunc h γ, hmem⟩
  have hf_ne : f ≠ 0 := fun h0 ↦ one_ne_zero ((sphericalFunc_at_root h γ).symm.trans
    (congrArg (fun g : lp (fun _ : V ↦ ℂ) r ↦ g o) h0))
  rw [spectrum.mem_iff]; rintro ⟨u, hu⟩
  have hAf : (algebraMap ℂ (lp (fun _ : V ↦ ℂ) r →L[ℂ] lp (fun _ : V ↦ ℂ) r) γ -
      laplacianCLM h r) f = 0 := by
    ext v
    rw [sub_apply, ContinuousLinearMap.algebraMap_apply, lp.coeFn_sub, lp.coeFn_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, laplacianCLM_apply]
    change γ * sphericalFunc h γ v - laplacianAvg G (sphericalFunc h γ) v = 0
    rw [isEigenfunction_sphericalFunc h hp hm γ v, sub_self]
  have hu0 : (u : lp (fun _ : V ↦ ℂ) r →L[ℂ] lp (fun _ : V ↦ ℂ) r) f = 0 := by
    rw [hu]; exact hAf
  have hinv := congrArg (fun B : lp (fun _ : V ↦ ℂ) r →L[ℂ] lp (fun _ : V ↦ ℂ) r ↦ B f)
    u.inv_mul
  change (u⁻¹.val) (u.val f) = f at hinv
  rw [hu0, map_zero] at hinv
  exact hf_ne hinv.symm

private lemma sigmaEllipse_nondegenerate_pt {qPlus qMinus : ℕ} (hp : 1 < qPlus) (hm : 1 < qMinus)
    {p : ℝ≥0∞} (hp2 : 2 < p) {w : ℂ} (hw : w ∈ sigmaEllipse qPlus qMinus p)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    let wt := (1 - (t : ℂ)) * w + (t : ℂ) * (sigmaCenter qPlus qMinus : ℂ)
    ∀ ξ : ℂ, ξ ^ 2 = wt →
      (qmean qPlus qMinus) ^ (-tauExp p) < ‖hitProdB qPlus qMinus ξ‖ := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  have hqm_gt1 : 1 < qmean qPlus qMinus := one_lt_qmean_lp hp hm
  have hqm_pos : 0 < qmean qPlus qMinus := zero_lt_one.trans hqm_gt1
  have hp1 : (1 : ℝ≥0∞) ≤ p := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp2.le
  have hτ_pos : 0 < tauExp p := tauExp_pos_of_ne_two hp1 hp2.ne'
  set c : ℝ := (qmean qPlus qMinus) ^ tauExp p
  have hc_gt1 : 1 < c := Real.one_lt_rpow hqm_gt1 hτ_pos
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt1
  intro wt ξ hξ
  have hδ_aff : deltaParam qPlus qMinus wt = (1 - (t : ℂ)) * deltaParam qPlus qMinus w := by
    rw [deltaParam_def, deltaParam_def]
    have hqmsq : ((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1) * (sigmaCenter qPlus qMinus : ℂ) =
        (qPlus : ℂ) + (qMinus : ℂ) := by
      rw [sigmaCenter_def]; push_cast
      have hden : ((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1) ≠ 0 := by
        exact_mod_cast (by positivity : 0 < ((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)).ne'
      field_simp [hden]
    dsimp [wt]
    rw [mul_add, ← mul_assoc, mul_left_comm _ (t : ℂ), hqmsq]
    field_simp [Complex.ofReal_ne_zero.mpr (mul_pos two_pos hqm_pos).ne']
    ring
  have hadd : deltaParam qPlus qMinus wt + 1 =
      (1 - (t : ℂ)) * (deltaParam qPlus qMinus w + 1) + (t : ℂ) := by rw [hδ_aff]; ring
  have hsub : deltaParam qPlus qMinus wt - 1 =
      (1 - (t : ℂ)) * (deltaParam qPlus qMinus w - 1) + (-(t : ℂ)) := by rw [hδ_aff]; ring
  have h1t : ‖(1 - (t : ℂ))‖ = 1 - t := by
    rw [show 1 - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hnorm_sum : ‖deltaParam qPlus qMinus wt + 1‖ + ‖deltaParam qPlus qMinus wt - 1‖ <
      c + c⁻¹ := by
    have hw' : ‖deltaParam qPlus qMinus w + 1‖ + ‖deltaParam qPlus qMinus w - 1‖ ≤ c + c⁻¹ := by
      simpa [sigmaEllipse_def, c, Real.rpow_neg hqm_pos.le] using hw
    have hbd1 : ‖deltaParam qPlus qMinus wt + 1‖ ≤
        (1 - t) * ‖deltaParam qPlus qMinus w + 1‖ + t := by
      rw [hadd]
      calc ‖(1 - (t : ℂ)) * (deltaParam qPlus qMinus w + 1) + (t : ℂ)‖
          ≤ ‖(1 - (t : ℂ)) * (deltaParam qPlus qMinus w + 1)‖ + ‖(t : ℂ)‖ := norm_add_le _ _
        _ = (1 - t) * ‖deltaParam qPlus qMinus w + 1‖ + t := by
            rw [norm_mul, h1t, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have hbd2 : ‖deltaParam qPlus qMinus wt - 1‖ ≤
        (1 - t) * ‖deltaParam qPlus qMinus w - 1‖ + t := by
      rw [hsub]
      calc ‖(1 - (t : ℂ)) * (deltaParam qPlus qMinus w - 1) + -(t : ℂ)‖
          ≤ ‖(1 - (t : ℂ)) * (deltaParam qPlus qMinus w - 1)‖ + ‖-(t : ℂ)‖ := norm_add_le _ _
        _ = (1 - t) * ‖deltaParam qPlus qMinus w - 1‖ + t := by
            rw [norm_mul, h1t, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have htwo_lt : 2 < c + c⁻¹ := by
      have hdiff : c + c⁻¹ - 2 = (c - 1) ^ 2 / c := by field_simp [hc_pos.ne']; ring
      linarith [div_pos (sq_pos_of_pos (by linarith : 0 < c - 1)) hc_pos]
    nlinarith
  have hmul := hitProdB_mul_tilde hp0 hm0 ξ
  have hB0 : hitProdB qPlus qMinus ξ ≠ 0 := fun h0 ↦ by simp [h0] at hmul
  have hB_pos : 0 < ‖hitProdB qPlus qMinus ξ‖ := norm_pos_iff.mpr hB0
  have hsum_B := hitProdB_add_tilde qPlus qMinus ξ
  rw [← inv_eq_of_mul_eq_one_right hmul, hξ] at hsum_B
  have hnorm_B := norm_add_norm_inv_eq_norm_add_one_add_norm_sub_one hB0 hsum_B
  rw [norm_inv] at hnorm_B
  have hstrict : ‖hitProdB qPlus qMinus ξ‖ + ‖hitProdB qPlus qMinus ξ‖⁻¹ < c + c⁻¹ := by linarith
  have hBle : ‖hitProdB qPlus qMinus ξ‖ ≤ 1 := norm_hitProdB_le_one hp0 hm0 ξ
  by_contra hle; push Not at hle
  rw [Real.rpow_neg hqm_pos.le] at hle
  have hinv_ge : c ≤ ‖hitProdB qPlus qMinus ξ‖⁻¹ := (le_inv_comm₀ hB_pos hc_pos).mp hle
  have hfac : (‖hitProdB qPlus qMinus ξ‖ + ‖hitProdB qPlus qMinus ξ‖⁻¹) - (c + c⁻¹) =
      (‖hitProdB qPlus qMinus ξ‖ - c) * (‖hitProdB qPlus qMinus ξ‖ - c⁻¹) /
        ‖hitProdB qPlus qMinus ξ‖ := by
    field_simp [hB_pos.ne', hc_pos.ne']; ring
  have hprod_nonneg : 0 ≤ (‖hitProdB qPlus qMinus ξ‖ - c) * (‖hitProdB qPlus qMinus ξ‖ - c⁻¹) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hdiv_nonneg : 0 ≤ (‖hitProdB qPlus qMinus ξ‖ - c) *
      (‖hitProdB qPlus qMinus ξ‖ - c⁻¹) / ‖hitProdB qPlus qMinus ξ‖ :=
    div_nonneg hprod_nonneg hB_pos.le
  linarith

private lemma exists_holderConjugate_gt_two {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    ∃ q : ℝ≥0∞, ENNReal.HolderConjugate p q ∧ Fact (1 ≤ q) ∧ 2 < q := by
  have h1_lt_pinv : (2 : ℝ≥0∞)⁻¹ < p⁻¹ := ENNReal.inv_strictAnti hp2
  have hpinv_le : p⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.mpr hp1
  let q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  have hqinv : q⁻¹ = 1 - p⁻¹ := inv_inv (1 - p⁻¹)
  have hconj_eq : p⁻¹ + q⁻¹ = 1 := by rw [hqinv]; exact add_tsub_cancel_of_le hpinv_le
  have hconj : ENNReal.HolderConjugate p q := ENNReal.holderConjugate_iff.mpr hconj_eq
  have hqinv_lt : q⁻¹ < (2 : ℝ≥0∞)⁻¹ := by
    by_contra hle; push Not at hle
    have h2inv_ne : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
    have hsum_le : (2 : ℝ≥0∞)⁻¹ + p⁻¹ ≤ q⁻¹ + p⁻¹ := add_le_add hle le_rfl
    rw [hqinv, tsub_add_cancel_of_le hpinv_le] at hsum_le
    have hstrict : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ < (2 : ℝ≥0∞)⁻¹ + p⁻¹ :=
      ENNReal.add_lt_add_left h2inv_ne h1_lt_pinv
    rw [show (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = (1 : ℝ≥0∞) by
      rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]] at hstrict
    exact lt_irrefl _ (hstrict.trans_le hsum_le)
  have hq2 : 2 < q := by rwa [← ENNReal.inv_lt_inv]
  exact ⟨q, hconj, ⟨(by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hq2.le⟩, hq2⟩

private lemma zero_mem_spectrum_laplacianCLM
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hp : 1 < qPlus) (hm : 1 < qMinus)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : (0 : ℂ) ∈ spectrum ℂ (laplacianCLM h p) := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  have hzero_ge_two : ∀ r : ℝ≥0∞, [Fact (1 ≤ r)] → 2 ≤ r →
      (0 : ℂ) ∈ spectrum ℂ (laplacianCLM h r) := fun r _ hr2 ↦ by
    rcases eq_or_ne r ∞ with rfl | hrtop
    · have hmem : Memℓp (sphericalFunc h 0) ∞ :=
        (memℓp_top_sphericalFunc_iff h hp hm 0).mpr <| by
          rw [hitProdB_zero_eq hp0 hm0, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (qmean_nonneg _ _)),
            div_eq_mul_inv]
          exact le_mul_of_one_le_left (inv_nonneg.mpr (qmean_nonneg _ _))
            (by exact_mod_cast Nat.le_min.mpr ⟨hp0, hm0⟩)
      exact mem_spectrum_laplacianCLM_of_sphericalFunc h hp.le hm.le ∞ 0 hmem
    · rcases eq_or_lt_of_le hr2 with rfl | hgt2
      · exact zero_mem_spectrum_laplacianCLM_two h hp.le hm.le
      · by_cases hne : qPlus = qMinus
        · subst hne
          have hb_pos : 0 < bandOuter qPlus qPlus := bandOuter_pos (Or.inl hp0)
          let γn : ℕ → ℝ := fun n ↦ bandOuter qPlus qPlus / ((n : ℝ) + 2)
          have hseq : ∀ n : ℕ, (γn n : ℂ) ∈ spectrum ℂ (laplacianCLM h r) := fun n ↦ by
            have hγn_pos : 0 < γn n := div_pos hb_pos (by positivity)
            have hγn_lt : γn n < bandOuter qPlus qPlus :=
              div_lt_self hb_pos (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
            have hIcc : |γn n| ∈ Set.Icc (bandInner qPlus qPlus) (bandOuter qPlus qPlus) := by
              rw [bandInner_eq_zero_of_eq, abs_of_pos hγn_pos]; exact ⟨hγn_pos.le, hγn_lt.le⟩
            have hBn : ‖hitProdB qPlus qPlus (γn n : ℂ)‖ = 1 :=
              (norm_hitProdB_eq_one_iff hp0 hm0).mpr ⟨rfl, by simpa using hIcc⟩
            have hr2' : 2 < r.toReal := by
              rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal by norm_num]
              exact ENNReal.toReal_strict_mono hrtop hgt2
            have hqm_gt1 : 1 < qmean qPlus qPlus := one_lt_qmean_lp hp hm
            have hlam_lt : (qmean qPlus qPlus) ^ (2 / r.toReal - 1) <
                ‖hitProdB qPlus qPlus (γn n : ℂ)‖ := by
              rw [hBn]
              exact Real.rpow_lt_one_of_one_lt_of_neg hqm_gt1
                (by rw [sub_neg, div_lt_one (by linarith)]; exact hr2')
            have hmem := (memℓp_sphericalFunc_iff_of_two_lt h hp hm hgt2 hrtop
              (Complex.ofReal_ne_zero.mpr hγn_pos.ne')).mpr hlam_lt
            exact mem_spectrum_laplacianCLM_of_sphericalFunc h hp.le hm.le r (γn n : ℂ) hmem
          have hlim : Tendsto (fun n : ℕ ↦ (γn n : ℂ)) atTop (𝓝 (0 : ℂ)) := by
            have hrlim : Tendsto γn atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            exact (Complex.continuous_ofReal.tendsto 0).comp hrlim
          exact (spectrum.isClosed (laplacianCLM h r)).mem_of_tendsto hlim
            (Eventually.of_forall hseq)
        · have hpc_lt2 : pCrit (min qPlus qMinus) (max qPlus qMinus) < 2 := by
            have hmin_ge2 : 2 ≤ min qPlus qMinus := Nat.le_min.mpr ⟨hp, hm⟩
            have hmax_ge2 : 2 ≤ max qPlus qMinus := hmin_ge2.trans min_le_max
            have hmin_lt : min qPlus qMinus < max qPlus qMinus :=
              lt_of_le_of_ne min_le_max (fun heq ↦ hne <| by
                rcases le_total qPlus qMinus with hle | hge
                · rwa [min_eq_left hle, max_eq_right hle] at heq
                · rw [min_eq_right hge, max_eq_left hge] at heq; exact heq.symm)
            rw [pCrit_eq_one_add (by omega) hmax_ge2]
            have hlog_max : 0 < Real.log ((max qPlus qMinus : ℕ) : ℝ) :=
              Real.log_pos (by exact_mod_cast hmax_ge2)
            have hlog_lt : Real.log ((min qPlus qMinus : ℕ) : ℝ) <
                Real.log ((max qPlus qMinus : ℕ) : ℝ) :=
              Real.log_lt_log (by exact_mod_cast (by omega : 0 < min qPlus qMinus))
                (by exact_mod_cast hmin_lt)
            have hdiv : Real.log ((min qPlus qMinus : ℕ) : ℝ) /
                Real.log ((max qPlus qMinus : ℕ) : ℝ) < 1 := (div_lt_one hlog_max).mpr hlog_lt
            linarith
          have hof_lt : ENNReal.ofReal (pCrit (min qPlus qMinus) (max qPlus qMinus)) < r :=
            lt_of_lt_of_le (by simpa using (ENNReal.ofReal_lt_ofReal_iff
              (by norm_num : (0 : ℝ) < 2)).mpr hpc_lt2) hr2
          exact zero_mem_spectrum_laplacianCLM_of_gt_pCrit h hp.le hm.le hne hof_lt
  rcases lt_or_ge p 2 with hp2 | hp2
  · obtain ⟨q, _, _, hq2⟩ := exists_holderConjugate_gt_two Fact.out hp2
    rw [spectrum_laplacianCLM_eq_holderConjugate h p q]
    exact hzero_ge_two q hq2.le
  · exact hzero_ge_two p hp2

/-- Exact characterization of `spectrum ℂ (laplacianCLM h p)` for every `1 ≤ p ≤ ∞`
(`theo:the_spectrum_of_M1`, repaired to use `ℓ^p` rather than `ℓ^{p'}` and include `0`):
`spectrum ℂ (laplacianCLM h p) = {γ : ℂ | γ ^ 2 ∈ sigmaEllipse qPlus qMinus p} ∪ {0}`. -/
theorem spectrum_laplacianCLM_eq (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 1 < qPlus) (hm : 1 < qMinus) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    spectrum ℂ (laplacianCLM h p) =
      {γ : ℂ | γ ^ 2 ∈ sigmaEllipse qPlus qMinus p} ∪ {0} := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  have hsup : ∀ r : ℝ≥0∞, [Fact (1 ≤ r)] → 2 ≤ r →
      {γ : ℂ | γ ^ 2 ∈ sigmaEllipse qPlus qMinus r} ∪ {0} ⊆
        spectrum ℂ (laplacianCLM h r) := fun r _ hr2 γ hγ ↦ by
    rcases hγ with hsq | rfl
    · change γ ^ 2 ∈ sigmaEllipse qPlus qMinus r at hsq
      rcases eq_or_lt_of_le hr2 with rfl | hgt2
      · rw [spectrum_laplacianCLM_two_eq h hp hm]
        rw [sq_mem_sigmaEllipse_iff_norm_hitProdB hp0 hm0, tauExp_two, neg_zero,
          Real.rpow_zero] at hsq
        exact Or.inl ((norm_hitProdB_eq_one_iff hp0 hm0).mp
          (le_antisymm (norm_hitProdB_le_one hp0 hm0 γ) hsq))
      · rcases eq_or_ne r ∞ with rfl | hrtop
        · rw [sq_mem_sigmaEllipse_iff_norm_hitProdB hp0 hm0, tauExp_top] at hsq
          have hmem := (memℓp_top_sphericalFunc_iff h hp hm γ).mpr <| by
            rwa [Real.rpow_neg (qmean_nonneg _ _), Real.rpow_one] at hsq
          exact mem_spectrum_laplacianCLM_of_sphericalFunc h hp.le hm.le ∞ γ hmem
        · by_cases hγ0 : γ = 0
          · subst hγ0; exact zero_mem_spectrum_laplacianCLM h hp hm r
          · let rseq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
            let wt : ℕ → ℂ := fun n ↦
              (1 - (rseq n : ℂ)) * (γ ^ 2) + (rseq n : ℂ) * (sigmaCenter qPlus qMinus : ℂ)
            let ξ : ℕ → ℂ := fun n ↦ γ * Complex.exp (Complex.log (wt n / γ ^ 2) / 2)
            have hwt_lim : Tendsto wt atTop (𝓝 (γ ^ 2)) := by
              have hr0 : Tendsto rseq atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop
                  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              have ht0 : Tendsto (fun n : ℕ ↦ (rseq n : ℂ)) atTop (𝓝 0) :=
                (Complex.continuous_ofReal.tendsto 0).comp hr0
              simpa using (((tendsto_const_nhds (x := (1 : ℂ))).sub ht0).mul
                tendsto_const_nhds).add (ht0.mul tendsto_const_nhds)
            have hξ_lim : Tendsto ξ atTop (𝓝 γ) := by
              have harg : Tendsto (fun n : ℕ ↦ wt n / γ ^ 2) atTop (𝓝 1) := by
                have hdiv := hwt_lim.div_const (γ ^ 2)
                rwa [div_self (pow_ne_zero 2 hγ0)] at hdiv
              have hlog : Tendsto (fun n : ℕ ↦ Complex.log (wt n / γ ^ 2)) atTop (𝓝 0) := by
                simpa [Complex.log_one] using harg.clog Complex.one_mem_slitPlane
              have hexp : Tendsto (fun n : ℕ ↦ Complex.exp (Complex.log (wt n / γ ^ 2) / 2)) atTop
                  (𝓝 1) := by
                have hdiv2 : Tendsto (fun n : ℕ ↦ Complex.log (wt n / γ ^ 2) / 2) atTop (𝓝 0) := by
                  simpa using hlog.div_const 2
                have hexp0 := (Complex.continuous_exp.tendsto 0).comp hdiv2
                rw [Complex.exp_zero] at hexp0
                exact hexp0
              simpa [ξ] using tendsto_const_nhds.mul hexp
            have hξ_ev : ∀ᶠ n : ℕ in atTop, ξ n ∈ spectrum ℂ (laplacianCLM h r) := by
              filter_upwards [hξ_lim.eventually_ne hγ0,
                hwt_lim.eventually_ne (pow_ne_zero 2 hγ0)] with n hξn0 hwn0
              have hξsq : ξ n ^ 2 = wt n := by
                dsimp [ξ]; rw [mul_pow, ← Complex.exp_nat_mul]
                rw [show (2 : ℕ) * (Complex.log (wt n / γ ^ 2) / 2) =
                    Complex.log (wt n / γ ^ 2) by ring]
                rw [Complex.exp_log (div_ne_zero hwn0 (pow_ne_zero 2 hγ0))]
                field_simp [pow_ne_zero 2 hγ0]
              have hstrict := sigmaEllipse_nondegenerate_pt hp hm hgt2 hsq
                (by dsimp [rseq]; positivity : 0 < rseq n)
                (div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
                  (by positivity)) (ξ n) hξsq
              have hτ_eq : -tauExp r = 2 / r.toReal - 1 := by
                have hr2' : 2 < r.toReal := by
                  rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal by norm_num]
                  exact ENNReal.toReal_strict_mono hrtop hgt2
                have hr0 : 0 < r.toReal := by linarith
                rw [tauExp_def, abs_of_neg (by rw [sub_neg, div_lt_one hr0]; exact hr2'), neg_neg]
              rw [hτ_eq] at hstrict
              have hmem := (memℓp_sphericalFunc_iff_of_two_lt h hp hm hgt2 hrtop hξn0).mpr hstrict
              exact mem_spectrum_laplacianCLM_of_sphericalFunc h hp.le hm.le r (ξ n) hmem
            exact (spectrum.isClosed (laplacianCLM h r)).mem_of_tendsto hξ_lim hξ_ev
    · exact zero_mem_spectrum_laplacianCLM h hp hm r
  refine Set.Subset.antisymm (spectrum_laplacianCLM_subset h hp hm p) ?_
  rcases lt_or_ge p 2 with hp2 | hp2
  · obtain ⟨q, _, _, hq2⟩ := exists_holderConjugate_gt_two Fact.out hp2
    rw [spectrum_laplacianCLM_eq_holderConjugate h p q]
    have heq_ell : sigmaEllipse qPlus qMinus q = sigmaEllipse qPlus qMinus p := by
      ext w; simp [sigmaEllipse_def, tauExp_holderConjugate (p := p) (q := q)]
    rw [← heq_ell]; exact hsup q hq2.le
  · exact hsup p hp2

end FullLpSpectrum

/-! ### 2. Spectra of `laplacianSqPlusCLM`, `laplacianSqMinusCLM`, and `halvedLaplacian` -/

section StepTwoSpectra

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ}

local notation "S₊[" G ", " o "]" => evenParitySet G o
local notation "S₋[" G ", " o "]" => (evenParitySet G o)ᶜ
local notation "ℓp₊[" G ", " o ", " p "]" => lp (fun _ : ↑(evenParitySet G o) ↦ ℂ) p
local notation "ℓp₋[" G ", " o ", " p "]" => lp (fun _ : ↑(evenParitySet G o)ᶜ ↦ ℂ) p

private lemma isUnit_smul_iff {A : Type*} [Ring A] [Algebra ℂ A] {c : ℂ} (hc : c ≠ 0) (T : A) :
    IsUnit (c • T) ↔ IsUnit T := by
  simp only [isUnit_iff_exists]
  constructor
  · rintro ⟨u, hu1, hu2⟩
    refine ⟨c • u, ?_, ?_⟩
    · rw [mul_smul_comm, ← smul_mul_assoc]; exact hu1
    · rw [smul_mul_assoc, ← mul_smul_comm]; exact hu2
  · rintro ⟨u, hu1, hu2⟩
    refine ⟨c⁻¹ • u, ?_, ?_⟩
    · rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, hu1]
    · rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, hu2]

private lemma sigmaEllipse_convex (qPlus qMinus : ℕ) (p : ℝ≥0∞) :
    Convex ℝ (sigmaEllipse qPlus qMinus p) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [sigmaEllipse_def, Set.mem_ofPred_eq] at hw₁ hw₂ ⊢
  have hδ : deltaParam qPlus qMinus (a • w₁ + b • w₂) =
      (a : ℂ) * deltaParam qPlus qMinus w₁ + (b : ℂ) * deltaParam qPlus qMinus w₂ := by
    simp only [deltaParam_def, Complex.real_smul]
    have hq_eq : (qPlus : ℂ) + (qMinus : ℂ) =
        ((a : ℂ) + (b : ℂ)) * ((qPlus : ℂ) + (qMinus : ℂ)) := by
      have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      rw [hab', one_mul]
    conv_lhs => rw [hq_eq]
    ring
  have h1 : deltaParam qPlus qMinus (a • w₁ + b • w₂) + 1 =
      (a : ℂ) * (deltaParam qPlus qMinus w₁ + 1) + (b : ℂ) * (deltaParam qPlus qMinus w₂ + 1) := by
    rw [hδ]; have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    linear_combination -hab'
  have h2 : deltaParam qPlus qMinus (a • w₁ + b • w₂) - 1 =
      (a : ℂ) * (deltaParam qPlus qMinus w₁ - 1) + (b : ℂ) * (deltaParam qPlus qMinus w₂ - 1) := by
    rw [hδ]; have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    linear_combination hab'
  have ha' : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha]
  have hb' : ‖(b : ℂ)‖ = b := by rw [Complex.norm_real, Real.norm_of_nonneg hb]
  calc ‖deltaParam qPlus qMinus (a • w₁ + b • w₂) + 1‖ +
        ‖deltaParam qPlus qMinus (a • w₁ + b • w₂) - 1‖
      ≤ (a * ‖deltaParam qPlus qMinus w₁ + 1‖ + b * ‖deltaParam qPlus qMinus w₂ + 1‖) +
          (a * ‖deltaParam qPlus qMinus w₁ - 1‖ + b * ‖deltaParam qPlus qMinus w₂ - 1‖) := by
        rw [h1, h2]
        refine add_le_add ((norm_add_le _ _).trans ?_) ((norm_add_le _ _).trans ?_)
        · rw [norm_mul, norm_mul, ha', hb']
        · rw [norm_mul, norm_mul, ha', hb']
    _ = a * (‖deltaParam qPlus qMinus w₁ + 1‖ + ‖deltaParam qPlus qMinus w₁ - 1‖) +
          b * (‖deltaParam qPlus qMinus w₂ + 1‖ + ‖deltaParam qPlus qMinus w₂ - 1‖) := by ring
    _ ≤ a * ((qmean qPlus qMinus) ^ tauExp p + (qmean qPlus qMinus) ^ (-tauExp p)) +
          b * ((qmean qPlus qMinus) ^ tauExp p + (qmean qPlus qMinus) ^ (-tauExp p)) := by gcongr
    _ = (qmean qPlus qMinus) ^ tauExp p + (qmean qPlus qMinus) ^ (-tauExp p) := by
        rw [← add_mul, hab, one_mul]

private lemma sigmaCenter_mem_sigmaEllipse {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus)
    (p : ℝ≥0∞) : (sigmaCenter qPlus qMinus : ℂ) ∈ sigmaEllipse qPlus qMinus p := by
  have hδ0 : deltaParam qPlus qMinus (sigmaCenter qPlus qMinus : ℂ) = 0 := by
    rw [deltaParam_def, sigmaCenter_def]
    have hden : ((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1) ≠ 0 := by
      exact_mod_cast (by positivity : 0 < ((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)).ne'
    push_cast; field_simp [hden]; simp
  rw [sigmaEllipse_def, Set.mem_ofPred_eq, hδ0, zero_add, zero_sub, norm_one, norm_neg, norm_one]
  set c : ℝ := (qmean qPlus qMinus) ^ tauExp p
  have hc_ge1 : 1 ≤ c := Real.one_le_rpow (by
    rw [qmean_def, Real.le_sqrt zero_le_one (by positivity), one_pow]
    exact_mod_cast le_trans hp (Nat.le_mul_of_pos_right qPlus hm)) (tauExp_nonneg p)
  have hc_pos : 0 < c := zero_lt_one.trans_le hc_ge1
  rw [Real.rpow_neg (qmean_nonneg _ _)]
  have hsq : 0 ≤ (c - 1) ^ 2 / c := div_nonneg (sq_nonneg _) hc_pos.le
  have hid : c + c⁻¹ - (1 + 1) = (c - 1) ^ 2 / c := by field_simp [hc_pos.ne']; ring
  linarith

private lemma zero_mem_sigmaEllipse_of_le_pCrit {qPlus qMinus : ℕ}
    (hp : 1 < qPlus) (hm : 1 < qMinus) (hle : qPlus ≤ qMinus) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hpc : p ≤ ENNReal.ofReal (pCrit qPlus qMinus)) :
    (0 : ℂ) ∈ sigmaEllipse qPlus qMinus p := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  rw [zero_mem_sigmaEllipse_iff hp0 hm0, min_eq_left (by exact_mod_cast hle)]
  have hpc_nonneg : 0 ≤ pCrit qPlus qMinus := by
    rw [pCrit_eq_one_add hp.le hm]; positivity
  have hpc_le2 : pCrit qPlus qMinus ≤ 2 := by
    rw [pCrit_eq_one_add hp.le hm]
    have hlog_m : 0 < Real.log (qMinus : ℝ) := Real.log_pos (by exact_mod_cast hm)
    have hlog_le : Real.log (qPlus : ℝ) ≤ Real.log (qMinus : ℝ) :=
      Real.log_le_log (by exact_mod_cast hp0) (by exact_mod_cast hle)
    linarith [(div_le_one hlog_m).mpr hlog_le]
  have hptop : p ≠ ∞ := (hpc.trans_lt (by simp)).ne
  have hr_ge1 : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hptop).mpr hp1
  have hr_le_pc : p.toReal ≤ pCrit qPlus qMinus := by
    simpa [ENNReal.toReal_ofReal hpc_nonneg] using
      (ENNReal.toReal_le_toReal hptop ENNReal.ofReal_ne_top).mpr hpc
  have hr_le2 : p.toReal ≤ 2 := hr_le_pc.trans hpc_le2
  have hr_pos : 0 < p.toReal := by linarith
  have hτ_eq : 1 - tauExp p = 2 - 2 / p.toReal := by
    rw [tauExp_def, abs_of_nonneg (sub_nonneg.mpr ((one_le_div hr_pos).mpr hr_le2))]; ring
  have hqm_pos : 0 < qmean qPlus qMinus := qmean_pos hp0 hm0
  rw [hτ_eq, ← Real.log_le_log_iff (Real.rpow_pos_of_pos hqm_pos _) (by exact_mod_cast hp0),
    Real.log_rpow hqm_pos]
  have hlog_qm : Real.log (qmean qPlus qMinus) =
      (Real.log (qPlus : ℝ) + Real.log (qMinus : ℝ)) / 2 := by
    have h2 : 2 * Real.log (qmean qPlus qMinus) =
        Real.log (qPlus : ℝ) + Real.log (qMinus : ℝ) := by
      rw [show (2 : ℝ) * Real.log (qmean qPlus qMinus) =
          ((2 : ℕ) : ℝ) * Real.log (qmean qPlus qMinus) by norm_num, ← Real.log_pow,
        qmean_sq, Real.log_mul (by exact_mod_cast hp0.ne') (by exact_mod_cast hm0.ne')]
    linarith
  have hlog_pc : Real.log (qPlus : ℝ) + Real.log (qMinus : ℝ) =
      pCrit qPlus qMinus * Real.log (qMinus : ℝ) := by
    rw [pCrit_def, Real.log_mul (by exact_mod_cast hp0.ne') (by exact_mod_cast hm0.ne'),
      div_mul_cancel₀ _ (Real.log_pos (by exact_mod_cast hm)).ne']
  have hmul_le : p.toReal * Real.log (qMinus : ℝ) ≤
      Real.log (qPlus : ℝ) + Real.log (qMinus : ℝ) := by
    rw [hlog_pc]
    exact mul_le_mul_of_nonneg_right hr_le_pc (Real.log_pos (by exact_mod_cast hm)).le
  have hdiv_le :
      Real.log (qMinus : ℝ) ≤ (Real.log (qPlus : ℝ) + Real.log (qMinus : ℝ)) / p.toReal :=
    (le_div_iff₀ hr_pos).mpr (by linarith)
  rw [hlog_qm, show (2 - 2 / p.toReal) * ((Real.log (qPlus : ℝ) + Real.log (qMinus : ℝ)) / 2) =
      (Real.log (qPlus : ℝ) + Real.log (qMinus : ℝ)) -
        (Real.log (qPlus : ℝ) + Real.log (qMinus : ℝ)) / p.toReal by
    field_simp [hr_pos.ne']]
  linarith

private lemma exists_sq_eq (w : ℂ) : ∃ γ : ℂ, γ ^ 2 = w := by
  by_cases hw : w = 0
  · exact ⟨0, by simp [hw]⟩
  · refine ⟨Complex.exp (Complex.log w / 2), ?_⟩
    rw [← Complex.exp_nat_mul, show (2 : ℕ) * (Complex.log w / 2) = Complex.log w by ring,
      Complex.exp_log hw]

/-- Exact `ℓ^p`-spectrum of `laplacianSqPlusCLM` (`prop:spectrum_of_M1^2`, repaired):
`Σ_p` together with `{0}` precisely when `q_+ < q_-` and `p_c(q_+, q_-) < p`. -/
theorem spectrum_laplacianSqPlusCLM_eq (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 1 < qPlus) (hm : 1 < qMinus) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    spectrum ℂ (laplacianSqPlusCLM h p) =
      sigmaEllipse qPlus qMinus p ∪
        (if qPlus < qMinus ∧ ENNReal.ofReal (pCrit qPlus qMinus) < p then {0} else ∅) := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  refine Set.Subset.antisymm ?_ ?_
  · intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      by_cases hcond : qPlus < qMinus ∧ ENNReal.ofReal (pCrit qPlus qMinus) < p
      · exact Or.inr (by simp [hcond])
      · left; rw [not_and, not_lt] at hcond
        rcases lt_trichotomy qPlus qMinus with hlt | heq | hgt
        · exact zero_mem_sigmaEllipse_of_le_pCrit hp hm hlt.le Fact.out (hcond hlt)
        · subst heq; rw [zero_mem_sigmaEllipse_iff hp0 hm0, min_self]
          have hq_ge : 1 ≤ qmean qPlus qPlus := by
            rw [qmean_diag]; exact_mod_cast hp0
          simpa [qmean_diag] using
            Real.rpow_le_self_of_one_le hq_ge (sub_le_self 1 (tauExp_nonneg p))
        · exact spectrum_laplacianSqPlusCLM_subset_of_lt h hp hm hgt p hw
    · exact Or.inl ((spectrum_laplacianSqPlusCLM_subset h hp hm p hw).resolve_right hw0)
  · intro w hw
    rcases hw with hw_ell | hw_if
    · by_cases hw0 : w = 0
      · subst hw0
        have hc_pos : 0 < sigmaCenter qPlus qMinus := by rw [sigmaCenter_def]; positivity
        let an : ℕ → ℝ := fun n ↦ (1 / ((n : ℝ) + 2)) * sigmaCenter qPlus qMinus
        have hseq : ∀ n : ℕ, (an n : ℂ) ∈ spectrum ℂ (laplacianSqPlusCLM h p) := fun n ↦ by
          set t : ℝ := 1 / ((n : ℝ) + 2)
          have ht0 : 0 < t := by positivity
          have ht1 : t ≤ 1 := div_le_one_of_le₀
            (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) (by positivity)
          have hwt_ell : (an n : ℂ) ∈ sigmaEllipse qPlus qMinus p := by
            have hconv := sigmaEllipse_convex qPlus qMinus p hw_ell
              (sigmaCenter_mem_sigmaEllipse hp0 hm0 p) (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
            simpa [an, t, Complex.real_smul] using hconv
          have hwt_ne : (an n : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (mul_pos ht0 hc_pos).ne'
          obtain ⟨γ, hγ⟩ := exists_sq_eq (an n : ℂ)
          have hγ_spec : γ ∈ spectrum ℂ (laplacianCLM h p) := by
            rw [spectrum_laplacianCLM_eq h hp hm p]; left
            change γ ^ 2 ∈ sigmaEllipse qPlus qMinus p
            rwa [hγ]
          rw [mem_spectrum_laplacianCLM_iff_sq, hγ] at hγ_spec
          rcases hγ_spec with hplus | hminus
          · exact hplus
          · exact ((spectrum_nonzero_laplacianSqPlusCLM_eq_minus h p).symm.subset
              ⟨hminus, hwt_ne⟩).1
        have hlim : Tendsto (fun n : ℕ ↦ (an n : ℂ)) atTop (𝓝 (0 : ℂ)) := by
          have hr0 : Tendsto an atTop (𝓝 0) := by
            simpa using (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul
              (tendsto_const_nhds (x := sigmaCenter qPlus qMinus))
          exact (Complex.continuous_ofReal.tendsto 0).comp hr0
        exact (spectrum.isClosed (laplacianSqPlusCLM h p)).mem_of_tendsto hlim
          (Eventually.of_forall hseq)
      · obtain ⟨γ, rfl⟩ := exists_sq_eq w
        have hγ_spec : γ ∈ spectrum ℂ (laplacianCLM h p) := by
          rw [spectrum_laplacianCLM_eq h hp hm p]; exact Or.inl hw_ell
        rw [mem_spectrum_laplacianCLM_iff_sq] at hγ_spec
        rcases hγ_spec with hplus | hminus
        · exact hplus
        · exact ((spectrum_nonzero_laplacianSqPlusCLM_eq_minus h p).symm.subset ⟨hminus, hw0⟩).1
    · split_ifs at hw_if with hcond
      · rcases hw_if with rfl
        exact zero_mem_spectrum_laplacianSqPlusCLM_of_gt_pCrit h hp.le hm hcond.right
      · exact False.elim hw_if

/-- Exact `ℓ^p`-spectrum of `laplacianSqMinusCLM` (`prop:spectrum_of_M1^2`, repaired):
`Σ_p` together with `{0}` precisely when `q_- < q_+` and `p_c(q_-, q_+) < p`. -/
theorem spectrum_laplacianSqMinusCLM_eq (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 1 < qPlus) (hm : 1 < qMinus) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    spectrum ℂ (laplacianSqMinusCLM h p) =
      sigmaEllipse qPlus qMinus p ∪
        (if qMinus < qPlus ∧ ENNReal.ofReal (pCrit qMinus qPlus) < p then {0} else ∅) := by
  obtain ⟨_v₁, h', _hadj, hspec, _⟩ := exists_reroot_odd_spectrum_eq h p
  rw [hspec, spectrum_laplacianSqPlusCLM_eq h' hm hp p]
  have heq : sigmaEllipse qMinus qPlus p = sigmaEllipse qPlus qMinus p := by
    ext w; rw [sigmaEllipse_def, sigmaEllipse_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      qmean_swap qMinus qPlus, show deltaParam qMinus qPlus w = deltaParam qPlus qMinus w by
        rw [deltaParam_def, deltaParam_def, qmean_swap qMinus qPlus]; ring]
  rw [heq]

/-- Repaired squared spectral identity (`eq:spectrum_of_M1`):
the image of `spectrum ℂ (laplacianCLM h p)` under `γ ↦ γ ^ 2` equals the union of the spectra of
`laplacianSqPlusCLM h p` and `laplacianSqMinusCLM h p`. -/
theorem image_sq_spectrum_laplacianCLM_eq (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (fun γ : ℂ ↦ γ ^ 2) '' spectrum ℂ (laplacianCLM h p) =
      spectrum ℂ (laplacianSqPlusCLM h p) ∪ spectrum ℂ (laplacianSqMinusCLM h p) := by
  ext w; constructor
  · rintro ⟨γ, hγ, rfl⟩; exact (mem_spectrum_laplacianCLM_iff_sq h p γ).mp hγ
  · intro hw; obtain ⟨γ, rfl⟩ := exists_sq_eq w
    exact ⟨γ, (mem_spectrum_laplacianCLM_iff_sq h p γ).mpr hw, rfl⟩

/-- Affine spectral correspondence between `halvedLaplacianPlusCLM` (`μ_2^+`) and
`laplacianSqPlusCLM` (`μ_1^2|_{V_+}`). -/
theorem mem_spectrum_halvedLaplacianPlusCLM_iff
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hm : 0 < qMinus) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : ℂ) :
    w ∈ spectrum ℂ (halvedLaplacianPlusCLM h p) ↔
      ((qMinus : ℂ) * w + 1) / ((qMinus : ℂ) + 1) ∈ spectrum ℂ (laplacianSqPlusCLM h p) := by
  let c : ℂ := (qMinus : ℂ) / ((qMinus : ℂ) + 1)
  have hc_ne : c ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
    (by exact_mod_cast Nat.succ_ne_zero qMinus)
  have hqm1 : (qMinus : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero qMinus
  have hlin : ((((qMinus : ℂ) * w + 1) / ((qMinus : ℂ) + 1)) •
        ContinuousLinearMap.id ℂ ℓp₊[G, o, p] - laplacianSqPlusCLM h p) =
      c • (w • ContinuousLinearMap.id ℂ ℓp₊[G, o, p] - halvedLaplacianPlusCLM h p) := by
    rw [laplacianSqPlusCLM_eq_halvedLaplacianPlusCLM]
    push_cast; simp only [c]; ext f u
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    field_simp [hqm1]; ring
  rw [spectrum.mem_iff, spectrum.mem_iff, not_iff_not]
  change IsUnit (w • ContinuousLinearMap.id ℂ ℓp₊[G, o, p] - halvedLaplacianPlusCLM h p) ↔
    IsUnit ((((qMinus : ℂ) * w + 1) / ((qMinus : ℂ) + 1)) •
      ContinuousLinearMap.id ℂ ℓp₊[G, o, p] - laplacianSqPlusCLM h p)
  rw [hlin, isUnit_smul_iff hc_ne]

/-- Inverted-direction affine spectral correspondence (`eq:sum_of_spectra`, repaired):
`λ ∈ spectrum ℂ (laplacianSqPlusCLM h p)` iff `(((q_- + 1) * λ - 1) / q_-) ∈ spectrum (μ_2^+)`. -/
theorem mem_spectrum_laplacianSqPlusCLM_iff_halved
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hm : 0 < qMinus) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (lam : ℂ) :
    lam ∈ spectrum ℂ (laplacianSqPlusCLM h p) ↔
      (((qMinus : ℂ) + 1) * lam - 1) / (qMinus : ℂ) ∈
        spectrum ℂ (halvedLaplacianPlusCLM h p) := by
  have hm0 : (qMinus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hm1 : (qMinus : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero qMinus
  rw [mem_spectrum_halvedLaplacianPlusCLM_iff h hm p]
  have hid : ((qMinus : ℂ) * ((((qMinus : ℂ) + 1) * lam - 1) / (qMinus : ℂ)) + 1) /
      ((qMinus : ℂ) + 1) = lam := by field_simp [hm0, hm1]; ring
  rw [hid]

/-- Repaired image characterization (`eq:sum_of_spectra`): `spectrum ℂ (laplacianSqPlusCLM h p)`
is the affine image of `spectrum ℂ (halvedLaplacianPlusCLM h p)` under
`w ↦ (q_- w + 1) / (q_- + 1)`. -/
theorem spectrum_laplacianSqPlusCLM_eq_halved_image
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hm : 0 < qMinus) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    spectrum ℂ (laplacianSqPlusCLM h p) =
      (fun w : ℂ ↦ ((qMinus : ℂ) * w + 1) / ((qMinus : ℂ) + 1)) ''
        spectrum ℂ (halvedLaplacianPlusCLM h p) := by
  have hm0 : (qMinus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hm1 : (qMinus : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero qMinus
  ext lam; constructor
  · intro hlam
    refine ⟨(((qMinus : ℂ) + 1) * lam - 1) / (qMinus : ℂ),
      (mem_spectrum_laplacianSqPlusCLM_iff_halved h hm p lam).mp hlam, ?_⟩
    field_simp [hm0, hm1]; ring
  · rintro ⟨w, hw, rfl⟩
    exact (mem_spectrum_halvedLaplacianPlusCLM_iff h hm p w).mp hw

/-- Exact `ℓ^p`-spectrum of `halvedLaplacianPlusCLM h p` (`μ_2^+`). -/
theorem spectrum_halvedLaplacianPlusCLM_eq (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 1 < qPlus) (hm : 1 < qMinus) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    spectrum ℂ (halvedLaplacianPlusCLM h p) =
      {w : ℂ | ((qMinus : ℂ) * w + 1) / ((qMinus : ℂ) + 1) ∈ sigmaEllipse qPlus qMinus p} ∪
        (if qPlus < qMinus ∧ ENNReal.ofReal (pCrit qPlus qMinus) < p then
          {-((qMinus : ℂ)⁻¹)} else ∅) := by
  have hm0 : 0 < qMinus := by omega
  have hmc0 : (qMinus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have hmc1 : (qMinus : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero qMinus
  ext w
  rw [mem_spectrum_halvedLaplacianPlusCLM_iff h hm0 p w, spectrum_laplacianSqPlusCLM_eq h hp hm p]
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  refine or_congr_right ?_
  split_ifs with hcond
  · simp only [Set.mem_singleton_iff]
    constructor
    · intro heq
      have h1 : (qMinus : ℂ) * w + 1 = 0 := (div_eq_zero_iff.mp heq).resolve_right hmc1
      calc w = (qMinus : ℂ)⁻¹ * (((qMinus : ℂ) * w + 1) - 1) := by field_simp [hmc0]; ring
        _ = -((qMinus : ℂ)⁻¹) := by rw [h1, zero_sub, mul_neg_one]
    · rintro rfl; field_simp [hmc0, hmc1]; simp
  · simp

/-- Exact `ℓ^p`-spectrum of `halvedLaplacianMinusCLM h p` (`μ_2^-`). -/
theorem spectrum_halvedLaplacianMinusCLM_eq (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 1 < qPlus) (hm : 1 < qMinus) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    spectrum ℂ (halvedLaplacianMinusCLM h p) =
      {w : ℂ | ((qPlus : ℂ) * w + 1) / ((qPlus : ℂ) + 1) ∈ sigmaEllipse qPlus qMinus p} ∪
        (if qMinus < qPlus ∧ ENNReal.ofReal (pCrit qMinus qPlus) < p then
          {-((qPlus : ℂ)⁻¹)} else ∅) := by
  have hp0 : 0 < qPlus := by omega
  have hpc0 : (qPlus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
  have hpc1 : (qPlus : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero qPlus
  let c : ℂ := (qPlus : ℂ) / ((qPlus : ℂ) + 1)
  have hc_ne : c ≠ 0 := div_ne_zero hpc0 hpc1
  have hiff : ∀ w : ℂ, w ∈ spectrum ℂ (halvedLaplacianMinusCLM h p) ↔
      ((qPlus : ℂ) * w + 1) / ((qPlus : ℂ) + 1) ∈ spectrum ℂ (laplacianSqMinusCLM h p) := by
    intro w
    have hlin : ((((qPlus : ℂ) * w + 1) / ((qPlus : ℂ) + 1)) •
          ContinuousLinearMap.id ℂ ℓp₋[G, o, p] - laplacianSqMinusCLM h p) =
        c • (w • ContinuousLinearMap.id ℂ ℓp₋[G, o, p] - halvedLaplacianMinusCLM h p) := by
      rw [laplacianSqMinusCLM_eq_halvedLaplacianMinusCLM]
      push_cast; simp only [c]; ext f u
      simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
        lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      field_simp [hpc1]; ring
    rw [spectrum.mem_iff, spectrum.mem_iff, not_iff_not]
    change IsUnit (w • ContinuousLinearMap.id ℂ ℓp₋[G, o, p] - halvedLaplacianMinusCLM h p) ↔
      IsUnit ((((qPlus : ℂ) * w + 1) / ((qPlus : ℂ) + 1)) •
        ContinuousLinearMap.id ℂ ℓp₋[G, o, p] - laplacianSqMinusCLM h p)
    rw [hlin, isUnit_smul_iff hc_ne]
  ext w; rw [hiff w, spectrum_laplacianSqMinusCLM_eq h hp hm p]
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  refine or_congr_right ?_
  split_ifs with hcond
  · simp only [Set.mem_singleton_iff]
    constructor
    · intro heq
      have h1 : (qPlus : ℂ) * w + 1 = 0 := (div_eq_zero_iff.mp heq).resolve_right hpc1
      calc w = (qPlus : ℂ)⁻¹ * (((qPlus : ℂ) * w + 1) - 1) := by field_simp [hpc0]; ring
        _ = -((qPlus : ℂ)⁻¹) := by rw [h1, zero_sub, mul_neg_one]
    · rintro rfl; field_simp [hpc0, hpc1]; simp
  · simp

/-- Genuine counterexample refuting the `D_p` resolvent claim in `arXiv:2208.00910v1`: whenever
`1 < q_+ < q_-` and `pCrit qPlus qMinus < p`, `-1 / q_-` always lies in
`spectrum ℂ (halvedLaplacianPlusCLM h p)`. -/
theorem neg_inv_qMinus_mem_spectrum_halvedLaplacianPlusCLM
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hp : 1 < qPlus) (hm : 1 < qMinus)
    (hlt : qPlus < qMinus) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpc : ENNReal.ofReal (pCrit qPlus qMinus) < p) :
    -((qMinus : ℂ)⁻¹) ∈ spectrum ℂ (halvedLaplacianPlusCLM h p) := by
  rw [spectrum_halvedLaplacianPlusCLM_eq h hp hm p]
  exact Or.inr (by simp [hlt, hpc])

/-- Step-2 eigenvalue map `Γ_+(z)` for `μ_2^+` (`eq:Gamma`). -/
noncomputable def halvedLaplacianGammaPlus (qPlus qMinus : ℕ) (z : ℂ) : ℂ :=
  ((qmean qPlus qMinus : ℂ) ^ (2 * z) + (qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)) +
    (qMinus : ℂ) - 1) / (((qPlus : ℂ) + 1) * (qMinus : ℂ))

theorem halvedLaplacianGammaPlus_def (qPlus qMinus : ℕ) (z : ℂ) :
    halvedLaplacianGammaPlus qPlus qMinus z =
      ((qmean qPlus qMinus : ℂ) ^ (2 * z) + (qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)) +
        (qMinus : ℂ) - 1) / (((qPlus : ℂ) + 1) * (qMinus : ℂ)) := by rfl

/-- Step-2 eigenvalue map `Γ_-(z)` for `μ_2^-` (`eq:Gamma`). -/
noncomputable def halvedLaplacianGammaMinus (qPlus qMinus : ℕ) (z : ℂ) : ℂ :=
  halvedLaplacianGammaPlus qMinus qPlus z

theorem halvedLaplacianGammaMinus_def (qPlus qMinus : ℕ) (z : ℂ) :
    halvedLaplacianGammaMinus qPlus qMinus z =
      ((qmean qPlus qMinus : ℂ) ^ (2 * z) + (qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)) +
        (qPlus : ℂ) - 1) / (((qMinus : ℂ) + 1) * (qPlus : ℂ)) := by
  rw [halvedLaplacianGammaMinus, halvedLaplacianGammaPlus_def, qmean_swap]

private lemma qmean_cpow_two_mul {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus)
    (z : ℂ) : (qmean qPlus qMinus : ℂ) ^ (2 * z) = (qPlus : ℂ) ^ z * (qMinus : ℂ) ^ z := by
  have hqm_pos := qmean_pos hp hm
  have hp_pos : (0 : ℝ) < qPlus := Nat.cast_pos.mpr hp
  have hm_pos : (0 : ℝ) < qMinus := Nat.cast_pos.mpr hm
  have hqp0 : (qPlus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hqm0 : (qMinus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hqm_ne : (qmean qPlus qMinus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqm_pos.ne'
  rw [Complex.cpow_def_of_ne_zero hqm_ne, Complex.cpow_def_of_ne_zero hqp0,
    Complex.cpow_def_of_ne_zero hqm0, ← Complex.exp_add]
  congr 1
  have hlog : 2 * Real.log (qmean qPlus qMinus) =
      Real.log (qPlus : ℝ) + Real.log (qMinus : ℝ) := by
    rw [show (2 : ℝ) * Real.log (qmean qPlus qMinus) =
        ((2 : ℕ) : ℝ) * Real.log (qmean qPlus qMinus) by norm_num,
      ← Real.log_pow, qmean_sq, Real.log_mul hp_pos.ne' hm_pos.ne']
  have hlogc : 2 * Complex.log (qmean qPlus qMinus : ℂ) =
      Complex.log (qPlus : ℂ) + Complex.log (qMinus : ℂ) := by
    rw [← Complex.ofReal_log hqm_pos.le, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hp_pos.le, ← Complex.ofReal_log hm_pos.le]
    exact_mod_cast hlog
  linear_combination z * hlogc

/-- Affine identity `eq:eigenvalues_of_M1^2_and_M2`:
`γ(z)^2 = (q_- Γ_+(z) + 1) / (q_- + 1)` and `γ(z)^2 = (q_+ Γ_-(z) + 1) / (q_+ + 1)`. -/
theorem semihomEigenvalueSq_eq_halvedLaplacianGammaPlus {qPlus qMinus : ℕ}
    (hp : 0 < qPlus) (hm : 0 < qMinus) (z : ℂ) :
    semihomEigenvalueSq qPlus qMinus z =
      ((qMinus : ℂ) * halvedLaplacianGammaPlus qPlus qMinus z + 1) / ((qMinus : ℂ) + 1) := by
  have hp0 : (qPlus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hm0 : (qMinus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hp1 : (qPlus : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero qPlus
  have hm1 : (qMinus : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero qMinus
  have hp_pow : (qPlus : ℂ) ^ z * (qPlus : ℂ) ^ (1 - z) = (qPlus : ℂ) := by
    rw [← Complex.cpow_add _ _ hp0, add_sub_cancel, Complex.cpow_one]
  have hm_pow : (qMinus : ℂ) ^ z * (qMinus : ℂ) ^ (1 - z) = (qMinus : ℂ) := by
    rw [← Complex.cpow_add _ _ hm0, add_sub_cancel, Complex.cpow_one]
  have hnum : ((qPlus : ℂ) ^ z + (qMinus : ℂ) ^ (1 - z)) *
      ((qMinus : ℂ) ^ z + (qPlus : ℂ) ^ (1 - z)) =
      (qPlus : ℂ) ^ z * (qMinus : ℂ) ^ z + (qPlus : ℂ) ^ (1 - z) * (qMinus : ℂ) ^ (1 - z) +
        (qPlus : ℂ) + (qMinus : ℂ) := by
    calc ((qPlus : ℂ) ^ z + (qMinus : ℂ) ^ (1 - z)) *
            ((qMinus : ℂ) ^ z + (qPlus : ℂ) ^ (1 - z)) =
          (qPlus : ℂ) ^ z * (qMinus : ℂ) ^ z +
            (qPlus : ℂ) ^ (1 - z) * (qMinus : ℂ) ^ (1 - z) +
            (qPlus : ℂ) ^ z * (qPlus : ℂ) ^ (1 - z) +
            (qMinus : ℂ) ^ z * (qMinus : ℂ) ^ (1 - z) := by ring
      _ = _ := by rw [hp_pow, hm_pow]
  rw [semihomEigenvalueSq_def, halvedLaplacianGammaPlus_def, hnum,
    qmean_cpow_two_mul hp hm z, qmean_cpow_two_mul hp hm (1 - z)]
  field_simp [hm0, hp1, hm1]; ring

theorem semihomEigenvalueSq_eq_halvedLaplacianGammaMinus {qPlus qMinus : ℕ}
    (hp : 0 < qPlus) (hm : 0 < qMinus) (z : ℂ) :
    semihomEigenvalueSq qPlus qMinus z =
      ((qPlus : ℂ) * halvedLaplacianGammaMinus qPlus qMinus z + 1) / ((qPlus : ℂ) + 1) := by
  have hsymm : semihomEigenvalueSq qPlus qMinus z = semihomEigenvalueSq qMinus qPlus z := by
    rw [semihomEigenvalueSq_def, semihomEigenvalueSq_def]; ring
  rw [hsymm, halvedLaplacianGammaMinus]
  exact semihomEigenvalueSq_eq_halvedLaplacianGammaPlus hm hp z

end StepTwoSpectra

end Papers.arxiv_2208_00910
