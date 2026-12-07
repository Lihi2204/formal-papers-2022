module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Burhan Wafai, Ankit Dubey, and Chinmoy Kundu, "Transmitter Selection for Secrecy Against
Colluding Eavesdroppers with Backhaul Uncertainty", arXiv:2212.13931 (v3),
https://arxiv.org/abs/2212.13931. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2212_13931.ChannelHelpers
import TauCeti.Probability.Distributions.Relations

/-!
# Minimal Eavesdropping Selection in the BKU Case (`MIN-ES-BKU`)

This module formalizes Section III-A (`\label{sub_sec_min_es_bku}`, Lemma 1 and Eqs. (10)–(14))
of `arXiv:2212.13931v3`: the CDF of $\Gamma_{\mathrm{SE}}^{(n^*)}$, the CDF of the end-to-end
SNR ratio $\Gamma_{\mathrm{R}}^{(n^*)}$, the secrecy outage probability (SOP), and the non-zero
secrecy rate (NZSR) for `MIN-ES-BKU`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_13931

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal BigOperators

/-- **Lemma 1** (`\label{lemma1}`, Eq. (14)): CDF of $\Gamma_{\mathrm{SE}}^{(n^*)} =
\min_{n \in \{1,\dots,N\}} \Gamma_{\mathrm{SE}}^{(n)}$ for $x \ge 0$,
$$F_{\Gamma_{\mathrm{SE}}^{(n^*)}}(x) = 1 - \sum_{\mathbf{i} \in \mathcal{M}^{(N)}}
\binom{N}{i_1,\dots,i_K} \left(\prod_{k=1}^K w_k^{i_k}\right)
e^{-\tilde{\lambda}_{\mathrm{E}}(\mathbf{i}) x}.$$ -/
theorem cdf_minEavesSnrBku_eq {N K : ℕ} [NeZero N] [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {SE : Fin N → Ω → ℝ} {lamE : Fin K → ℝ}
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    {x : ℝ} (hx : 0 ≤ x) :
    cdf (P.map (minEavesSnrBku SE)) x =
      1 - ∑ i ∈ multiIndexSet K N,
        hypoMinWeight lamE i * Real.exp (-(tildeLamE lamE i * x)) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hlamE_pos
  rw [minEavesSnrBku_def, TauCeti.Probability.cdf_min_iid hSE_indep hSE_law x, Fintype.card_fin,
    cdf_colludingEavesSNR_eq hlamE_pos hlamE_inj hx]
  have hsub : 1 - (1 - ∑ k : Fin K, hypoDistinctWeight lamE k * Real.exp (-(lamE k * x))) =
      ∑ k : Fin K, hypoDistinctWeight lamE k * Real.exp (-(lamE k * x)) := by ring
  rw [hsub, sum_pow_eq_sum_multiIndexSet K N]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ prod_hypoDistinctWeight_mul_exp lamE i x

/-- **Eq. (11)** (`\label{gamma_r_min_without}`): CDF of the end-to-end SNR ratio
$\Gamma_{\mathrm{R}}^{(n^*)}$ for `MIN-ES-BKU` at any $y \ge 1$,
$$F_{\Gamma_{\mathrm{R}}^{(n^*)}}(y) = 1 - \sum_{\mathbf{i} \in \mathcal{M}^{(N)}}
\binom{N}{i_1,\dots,i_K} \left(\prod_{k=1}^K w_k^{i_k}\right)
\frac{s \tilde{\lambda}_{\mathrm{E}}(\mathbf{i}) e^{-\lambda_{\mathrm{D}}(y - 1)}}
{y \lambda_{\mathrm{D}} + \tilde{\lambda}_{\mathrm{E}}(\mathbf{i})}.$$ -/
theorem cdf_snrRatioMinEsBku_eq {N K : ℕ} [NeZero N] [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSD_indep : iIndepFun SD P) (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hB_SDSE : IndepFun (fun ω n ↦ B n ω) (fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω)) P)
    (hSD_BSE : IndepFun (fun ω n ↦ SD n ω) (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SE n ω)) P)
    {y : ℝ} (hy : 1 ≤ y) :
    cdf (P.map (snrRatioMinEsBku B SD SE)) y =
      1 - ∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i *
        (s * tildeLamE lamE i * Real.exp (-(lamD * (y - 1))) /
          (y * lamD + tildeLamE lamE i)) := by
  let _ := isProbabilityMeasure_bernoulliBool hs0 hs1
  let _ := isProbabilityMeasure_expMeasure hlamD
  let _ := TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hlamE_pos
  let Q := canonicalChannelMeasure N s lamD lamE
  let _ : IsProbabilityMeasure Q :=
    isProbabilityMeasure_canonicalChannelMeasure N K hs0 hs1 hlamD hlamE_pos
  let b0 : Fin N → CanonicalChannelTuple N → Bool := fun n p ↦ p.1 n
  let d0 : Fin N → CanonicalChannelTuple N → ℝ := fun n p ↦ p.2.1 n
  let e0 : Fin N → CanonicalChannelTuple N → ℝ := fun n p ↦ p.2.2 n
  have hσ_meas : Measurable (fun e : Fin N → ℝ ↦ argMinFin e) :=
    measurable_argMinFin fun n ↦ measurable_pi_apply n
  have hfV_meas : Measurable (fun e : Fin N → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty e) := by
    have hfun : (fun e : Fin N → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty e) =
        fun e ↦ e (argMinFin e) := by
      ext e; exact (apply_argMinFin_eq_inf' e).symm
    rw [hfun]
    intro u hu
    have hpre : (fun e : Fin N → ℝ ↦ e (argMinFin e)) ⁻¹' u =
        ⋃ n : Fin N, ((fun e : Fin N → ℝ ↦ e n) ⁻¹' u) ∩ (argMinFin ⁻¹' {n}) := by
      ext e; simp [eq_comm]
    rw [hpre]
    exact MeasurableSet.iUnion fun n ↦
      (measurable_pi_apply n hu).inter (hσ_meas (measurableSet_singleton n))
  have hR_meas : Measurable (snrRatioMinEsBku b0 d0 e0) := by
    have hn_meas : Measurable (fun p : CanonicalChannelTuple N ↦ argMinFin fun n ↦ e0 n p) :=
      hσ_meas.comp (measurable_snd.comp measurable_snd)
    have hU_meas : ∀ n : Fin N, Measurable (fun p : CanonicalChannelTuple N ↦ (b0 n p, d0 n p)) :=
      fun n ↦ ((measurable_pi_apply n).comp measurable_fst).prodMk
        ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd))
    have hbd_meas : Measurable (fun p : CanonicalChannelTuple N ↦
        (b0 (argMinFin fun n ↦ e0 n p) p, d0 (argMinFin fun n ↦ e0 n p) p)) := by
      intro s' hs'
      have hpre : (fun p : CanonicalChannelTuple N ↦
          (b0 (argMinFin fun n ↦ e0 n p) p, d0 (argMinFin fun n ↦ e0 n p) p)) ⁻¹' s' =
          ⋃ n : Fin N, ((fun p : CanonicalChannelTuple N ↦ (b0 n p, d0 n p)) ⁻¹' s') ∩
            ((fun p : CanonicalChannelTuple N ↦ argMinFin fun m ↦ e0 m p) ⁻¹' {n}) := by
        ext p; simp [eq_comm]
      rw [hpre]
      exact MeasurableSet.iUnion fun n ↦ (hU_meas n hs').inter (hn_meas (measurableSet_singleton n))
    have he_meas : Measurable (fun p : CanonicalChannelTuple N ↦ e0 (argMinFin fun n ↦ e0 n p) p)
      := by
      have hfun : (fun p : CanonicalChannelTuple N ↦ e0 (argMinFin fun n ↦ e0 n p) p) =
          (fun e : Fin N → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty e) ∘
            (fun p : CanonicalChannelTuple N ↦ p.2.2) := by
        ext p; exact apply_argMinFin_eq_inf' fun n ↦ e0 n p
      rw [hfun]
      exact hfV_meas.comp (measurable_snd.comp measurable_snd)
    exact Measurable.ite ((measurable_fst.comp hbd_meas) (measurableSet_singleton true))
      ((measurable_const.add (measurable_snd.comp hbd_meas)).div (measurable_const.add he_meas))
      measurable_const
  have hΦ_aemeas : AEMeasurable (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SD n ω, fun n ↦ SE n ω)) P :=
    (aemeasurable_pi_iff.mpr fun n ↦ (hB_law n).aemeasurable).prodMk
      ((aemeasurable_pi_iff.mpr fun n ↦ (hSD_law n).aemeasurable).prodMk
        (aemeasurable_pi_iff.mpr fun n ↦ (hSE_law n).aemeasurable))
  have hmap_eq : P.map (snrRatioMinEsBku B SD SE) = Q.map (snrRatioMinEsBku b0 d0 e0) := by
    have hcomp : snrRatioMinEsBku B SD SE =
        (snrRatioMinEsBku b0 d0 e0) ∘
          (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SD n ω, fun n ↦ SE n ω)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hR_meas.aemeasurable hΦ_aemeas,
      map_triples_eq_canonicalChannelMeasure hs0 hs1 hlamD hlamE_pos
        hB_indep hB_law hSD_indep hSD_law hSE_indep hSE_law hB_SDSE hSD_BSE]
  rw [hmap_eq]
  have hUV : IndepFun (fun (p : CanonicalChannelTuple N) n ↦ (b0 n p, d0 n p))
      (fun p : CanonicalChannelTuple N ↦ p.2.2) Q := by
    have h12 : IndepFun (fun p : CanonicalChannelTuple N ↦ (p.1, p.2.1))
        (fun p : CanonicalChannelTuple N ↦ p.2.2) Q :=
      (indepFun_prod_right _ _ _).symm
    let φ12 : (Fin N → Bool) × (Fin N → ℝ) → Fin N → Bool × ℝ := fun q n ↦ (q.1 n, q.2 n)
    have hφ12 : Measurable φ12 :=
      Measurable.of_eval fun n ↦
        ((measurable_pi_apply n).comp measurable_fst).prodMk
          ((measurable_pi_apply n).comp measurable_snd)
    exact h12.comp hφ12 measurable_id
  have hU_law : ∀ n : Fin N, HasLaw (fun p : CanonicalChannelTuple N ↦ (b0 n p, d0 n p))
      ((bernoulliBool s).prod (expMeasure lamD)) Q := fun n ↦ by
    have hcomp : (fun p : CanonicalChannelTuple N ↦ (b0 n p, d0 n p)) =
        (Prod.map (fun f : Fin N → Bool ↦ f n) (fun f : Fin N → ℝ ↦ f n)) ∘
          (fun p : CanonicalChannelTuple N ↦ (p.1, p.2.1)) := rfl
    have h12_law : (Q.map (fun p : CanonicalChannelTuple N ↦ (p.1, p.2.1))) =
        (Measure.pi fun _ : Fin N ↦ bernoulliBool s).prod
          (Measure.pi fun _ : Fin N ↦ expMeasure lamD) := by
      have hmap_pm : (fun p : CanonicalChannelTuple N ↦ (p.1, p.2.1)) =
          Prod.map id Prod.fst := rfl
      dsimp only [Q]
      rw [canonicalChannelMeasure_def, hmap_pm,
        ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
        Measure.map_fst_prod, measure_univ, one_smul]
    refine ⟨by fun_prop, ?_⟩
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), h12_law,
      ← Measure.map_prod_map _ _ (measurable_pi_apply n) (measurable_pi_apply n),
      (measurePreserving_eval (fun _ : Fin N ↦ bernoulliBool s) n).map_eq,
      (measurePreserving_eval (fun _ : Fin N ↦ expMeasure lamD) n).map_eq]
  obtain ⟨hbd_law, hbd_indep⟩ := hasLaw_and_indepFun_eval_of_indepFun
    (fun n ↦ by fun_prop) hU_law measurable_snd.snd hUV hσ_meas
  let bStar : CanonicalChannelTuple N → Bool := fun p ↦ b0 (argMinFin fun n ↦ e0 n p) p
  let dStar : CanonicalChannelTuple N → ℝ := fun p ↦ d0 (argMinFin fun n ↦ e0 n p) p
  have hR_eq : snrRatioMinEsBku b0 d0 e0 =
      gatedSnrRatio bStar dStar (minEavesSnrBku e0) := by
    ext p
    simp only [snrRatioMinEsBku_apply, gatedSnrRatio_apply, minEavesSnrBku_apply, bStar, dStar]
    have hinf := apply_argMinFin_eq_inf' (fun n ↦ e0 n p)
    rw [hinf]
  have he0_indep : iIndepFun e0 Q := by
    have hcomp : (fun (p : CanonicalChannelTuple N) n ↦ e0 n p) =
        id ∘ (Prod.snd ∘ Prod.snd) := rfl
    dsimp only [Q]
    rw [iIndepFun_iff_map_fun_eq_pi_map (by fun_prop), hcomp, canonicalChannelMeasure_def,
      ← Measure.map_map measurable_id (measurable_snd.comp measurable_snd),
      ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_snd_prod, measure_univ, one_smul, Measure.map_id]
    congr 1; funext n
    have hcomp_n : e0 n = (fun g : Fin N → ℝ ↦ g n) ∘ (Prod.snd ∘ Prod.snd) := rfl
    rw [hcomp_n, ← Measure.map_map (measurable_pi_apply n) (measurable_snd.comp measurable_snd),
      ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_snd_prod, measure_univ, one_smul,
      (measurePreserving_eval (fun _ : Fin N ↦
        TauCeti.Probability.hypoexponentialMeasure lamE) n).map_eq]
  have he0_law : ∀ n : Fin N, HasLaw (e0 n) (TauCeti.Probability.hypoexponentialMeasure lamE) Q :=
    fun n ↦ by
      refine ⟨by fun_prop, ?_⟩
      have hcomp_n : e0 n = (fun g : Fin N → ℝ ↦ g n) ∘ (Prod.snd ∘ Prod.snd) := rfl
      dsimp only [Q]
      rw [canonicalChannelMeasure_def, hcomp_n,
        ← Measure.map_map (measurable_pi_apply n) (measurable_snd.comp measurable_snd),
        ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod, measure_univ,
          one_smul,
        Measure.map_snd_prod, measure_univ, one_smul,
        (measurePreserving_eval (fun _ : Fin N ↦
          TauCeti.Probability.hypoexponentialMeasure lamE) n).map_eq]
  have he_nonneg : ∀ᵐ p ∂Q, 0 ≤ minEavesSnrBku e0 p := by
    have hae : ∀ᵐ p ∂Q, ∀ n : Fin N, 0 < e0 n p := by
      rw [ae_all_iff]
      intro n
      have hpos : ∀ᵐ x ∂(Q.map (e0 n)), 0 < x := by
        rw [(he0_law n).map_eq]
        exact TauCeti.Probability.ae_pos_hypoexponentialMeasure lamE
      exact ae_of_ae_map (he0_law n).aemeasurable hpos
    filter_upwards [hae] with p hp
    rw [minEavesSnrBku_apply, Finset.le_inf'_iff]
    intro n _
    exact (hp n).le
  have hcdf_g := cdf_gatedSnrRatio_of_pair hs0 hs1 hbd_law hbd_indep measurable_snd.snd hfV_meas
    he_nonneg hy
  have hR_eq' : snrRatioMinEsBku b0 d0 e0 =
      gatedSnrRatio (fun p ↦ b0 (argMinFin p.2.2) p) (fun p ↦ d0 (argMinFin p.2.2) p)
        ((fun e ↦ Finset.univ.inf' Finset.univ_nonempty e) ∘ fun p : CanonicalChannelTuple N ↦
          p.2.2) := hR_eq
  rw [hR_eq', hcdf_g]
  let ν := Q.map (minEavesSnrBku e0)
  have hν_eq : Q.map ((fun e ↦ Finset.univ.inf' Finset.univ_nonempty e) ∘
      fun p : CanonicalChannelTuple N ↦ p.2.2) = ν := rfl
  rw [hν_eq]
  have hν_nonneg : ∀ᵐ x ∂ν, 0 ≤ x := by
    have hmin_meas : Measurable (minEavesSnrBku e0) :=
      hfV_meas.comp (measurable_snd.comp measurable_snd)
    exact (ae_map_iff hmin_meas.aemeasurable measurableSet_Ici).mpr he_nonneg
  have hF : ∀ t : ℝ, 0 < t → 1 - cdf ν t =
      ∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i * Real.exp (-(tildeLamE lamE i * t)) :=
    fun t ht ↦ by rw [cdf_minEavesSnrBku_eq hlamE_pos hlamE_inj he0_indep he0_law ht.le]; ring
  have hint := integral_exp_cdf_comp_mul_add_sub hν_nonneg (multiIndexSet K N)
    (hypoMinWeight lamE) (tildeLamE lamE)
    (fun i hi ↦ tildeLamE_pos hlamE_pos (NeZero.pos N) hi) hF hlamD hy
  rw [hint]
  have hsplit : (1 : ℝ) - ∑ i ∈ multiIndexSet K N,
      hypoMinWeight lamE i * (lamD * y) / (lamD * y + tildeLamE lamE i) =
      ∑ i ∈ multiIndexSet K N,
        hypoMinWeight lamE i * tildeLamE lamE i / (lamD * y + tildeLamE lamE i) := by
    have hsum1 : (1 : ℝ) = ∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i :=
      (sum_hypoMinWeight_eq_one hlamE_pos hlamE_inj N).symm
    rw [hsum1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hpos_i := tildeLamE_pos hlamE_pos (NeZero.pos N) hi
    have hden : lamD * y + tildeLamE lamE i ≠ 0 := by positivity
    field_simp [hden]
    ring
  rw [hsplit]
  have hsum_s : (1 - s) + s * (1 - Real.exp (-(lamD * (y - 1))) *
      ∑ i ∈ multiIndexSet K N,
        hypoMinWeight lamE i * tildeLamE lamE i / (lamD * y + tildeLamE lamE i)) =
      1 - s * Real.exp (-(lamD * (y - 1))) *
        ∑ i ∈ multiIndexSet K N,
          hypoMinWeight lamE i * tildeLamE lamE i / (lamD * y + tildeLamE lamE i) := by
    ring
  rw [hsum_s, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Almost-sure positivity of `snrRatioMinEsBku B SD SE`. -/
lemma ae_pos_snrRatioMinEsBku {N K : ℕ} [NeZero N] [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {lamD : ℝ} {lamE : Fin K → ℝ} (_hlamD : 0 < lamD) (_hlamE_pos : ∀ k, 0 < lamE k)
    (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P) :
    ∀ᵐ ω ∂P, 0 < snrRatioMinEsBku B SD SE ω := by
  have hD_pos : ∀ᵐ ω ∂P, ∀ n : Fin N, 0 < SD n ω :=
    ae_all_iff.mpr fun n ↦
      TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hSD_law n)
  have hE_pos : ∀ᵐ ω ∂P, ∀ n : Fin N, 0 < SE n ω :=
    ae_all_iff.mpr fun n ↦ by
      have hpos : ∀ᵐ x ∂(P.map (SE n)), 0 < x := by
        rw [(hSE_law n).map_eq]
        exact TauCeti.Probability.ae_pos_hypoexponentialMeasure lamE
      exact ae_of_ae_map (hSE_law n).aemeasurable hpos
  filter_upwards [hD_pos, hE_pos] with ω hD hE
  simp only [snrRatioMinEsBku_apply, gatedSnrRatio_apply]
  split_ifs
  · exact div_pos (by linarith [hD (argMinFin fun n ↦ SE n ω)])
      (by linarith [hE (argMinFin fun n ↦ SE n ω)])
  · exact zero_lt_one

/-- AEMeasurability of `snrRatioMinEsBku B SD SE`. -/
lemma aemeasurable_snrRatioMinEsBku {N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    (hB : ∀ n, AEMeasurable (B n) P) (hSD : ∀ n, AEMeasurable (SD n) P)
    (hSE : ∀ n, AEMeasurable (SE n) P) :
    AEMeasurable (snrRatioMinEsBku B SD SE) P := by
  let b0 : Fin N → (Fin N → Bool) × (Fin N → ℝ) × (Fin N → ℝ) → Bool := fun n p ↦ p.1 n
  let d0 : Fin N → (Fin N → Bool) × (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun n p ↦ p.2.1 n
  let e0 : Fin N → (Fin N → Bool) × (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun n p ↦ p.2.2 n
  have hσ_meas : Measurable (fun e : Fin N → ℝ ↦ argMinFin e) :=
    measurable_argMinFin fun n ↦ measurable_pi_apply n
  let sel : (Fin N → Bool) × (Fin N → ℝ) × (Fin N → ℝ) → Fin N :=
    fun p ↦ argMinFin fun n ↦ e0 n p
  have hn_meas : Measurable sel := hσ_meas.comp (measurable_snd.comp measurable_snd)
  have hR_meas : Measurable (snrRatioMinEsBku b0 d0 e0) := by
    have hb_meas : Measurable (fun p : (Fin N → Bool) × (Fin N → ℝ) × (Fin N → ℝ) ↦
        b0 (sel p) p) := by
      intro s' hs'
      have hpre : (fun p : (Fin N → Bool) × (Fin N → ℝ) × (Fin N → ℝ) ↦
          b0 (sel p) p) ⁻¹' s' =
          ⋃ n : Fin N, (b0 n ⁻¹' s') ∩ (sel ⁻¹' {n}) := by ext p; simp [eq_comm]
      rw [hpre]
      exact MeasurableSet.iUnion fun n ↦
        (((measurable_pi_apply n).comp measurable_fst) hs').inter
          (hn_meas (measurableSet_singleton n))
    have hd_meas : Measurable (fun p : (Fin N → Bool) × (Fin N → ℝ) × (Fin N → ℝ) ↦
        d0 (sel p) p) := by
      intro s' hs'
      have hpre : (fun p : (Fin N → Bool) × (Fin N → ℝ) × (Fin N → ℝ) ↦
          d0 (sel p) p) ⁻¹' s' =
          ⋃ n : Fin N, (d0 n ⁻¹' s') ∩ (sel ⁻¹' {n}) := by ext p; simp [eq_comm]
      rw [hpre]
      exact MeasurableSet.iUnion fun n ↦
        (((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)) hs').inter
          (hn_meas (measurableSet_singleton n))
    have he_meas : Measurable (fun p : (Fin N → Bool) × (Fin N → ℝ) × (Fin N → ℝ) ↦
        e0 (sel p) p) := by
      intro s' hs'
      have hpre : (fun p : (Fin N → Bool) × (Fin N → ℝ) × (Fin N → ℝ) ↦
          e0 (sel p) p) ⁻¹' s' =
          ⋃ n : Fin N, (e0 n ⁻¹' s') ∩ (sel ⁻¹' {n}) := by ext p; simp [eq_comm]
      rw [hpre]
      exact MeasurableSet.iUnion fun n ↦
        (((measurable_pi_apply n).comp (measurable_snd.comp measurable_snd)) hs').inter
          (hn_meas (measurableSet_singleton n))
    exact Measurable.ite (hb_meas (measurableSet_singleton true))
      ((measurable_const.add hd_meas).div (measurable_const.add he_meas)) measurable_const
  exact hR_meas.comp_aemeasurable
    ((aemeasurable_pi_iff.mpr hB).prodMk
      ((aemeasurable_pi_iff.mpr hSD).prodMk (aemeasurable_pi_iff.mpr hSE)))

/-- Secrecy outage probability $\mathcal{P}_{\text{out}}(R_{th})$ for `MIN-ES-BKU`
for any threshold rate $R_{th} \ge 0$ ($\rho = 2^{R_{th}}$). -/
theorem sop_minEsBku_eq {N K : ℕ} [NeZero N] [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSD_indep : iIndepFun SD P) (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hB_SDSE : IndepFun (fun ω n ↦ B n ω) (fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω)) P)
    (hSD_BSE : IndepFun (fun ω n ↦ SD n ω) (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SE n ω)) P)
    {Rth : ℝ} (hRth : 0 ≤ Rth) :
    sop P (snrRatioMinEsBku B SD SE) Rth =
      1 - ∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i *
        (s * tildeLamE lamE i * Real.exp (-(lamD * ((2 : ℝ) ^ Rth - 1))) /
          ((2 : ℝ) ^ Rth * lamD + tildeLamE lamE i)) := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ Rth := Real.one_le_rpow (by norm_num) hRth
  rw [sop_eq_cdf_exp2 (aemeasurable_snrRatioMinEsBku (fun n ↦ (hB_law n).aemeasurable)
    (fun n ↦ (hSD_law n).aemeasurable) (fun n ↦ (hSE_law n).aemeasurable))
    (ae_pos_snrRatioMinEsBku hlamD hlamE_pos hSD_law hSE_law) hRth]
  exact cdf_snrRatioMinEsBku_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hB_indep hB_law hSD_indep hSD_law
    hSE_indep hSE_law hB_SDSE hSD_BSE h1

/-- Non-zero secrecy rate $\mathcal{P}_{\text{NZ}}$ for `MIN-ES-BKU`. -/
theorem nzsr_minEsBku_eq {N K : ℕ} [NeZero N] [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSD_indep : iIndepFun SD P) (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hB_SDSE : IndepFun (fun ω n ↦ B n ω) (fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω)) P)
    (hSD_BSE : IndepFun (fun ω n ↦ SD n ω) (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SE n ω)) P) :
    nzsr P (snrRatioMinEsBku B SD SE) =
      ∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i *
        (s * tildeLamE lamE i / (lamD + tildeLamE lamE i)) := by
  rw [nzsr_eq_one_sub_sop_zero (aemeasurable_snrRatioMinEsBku (fun n ↦ (hB_law n).aemeasurable)
    (fun n ↦ (hSD_law n).aemeasurable) (fun n ↦ (hSE_law n).aemeasurable))
    (ae_pos_snrRatioMinEsBku hlamD hlamE_pos hSD_law hSE_law),
    sop_minEsBku_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hB_indep hB_law
      hSD_indep hSD_law hSE_indep hSE_law hB_SDSE hSD_BSE le_rfl]
  simp

end Papers.arxiv_2212_13931
