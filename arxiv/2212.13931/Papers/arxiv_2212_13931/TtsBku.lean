module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Burhan Wafai, Ankit Dubey, and Chinmoy Kundu, "Transmitter Selection for Secrecy Against
Colluding Eavesdroppers with Backhaul Uncertainty", arXiv:2212.13931 (v1),
https://arxiv.org/abs/2212.13931. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2212_13931.CanonicalSpace
public import Papers.arxiv_2212_13931.ChannelHelpers

import TauCeti.Probability.Distributions.Relations

/-!
# Traditional Transmitter Selection in the BKU Case (`TTS-BKU`)

This module formalizes Section III-C (`\label{sub_sec_tts_bku}`, Lemma 3 and Eqs. (20)–(24))
of `arXiv:2212.13931v1`:
1. The closed-form CDF of $\Gamma_{\mathrm{SD}}^{(n^*)} = \max_{n \in \{1,\dots,N\}}
   \Gamma_{\mathrm{SD}}^{(n)}$ (Lemma 3, Eq. (24) / `\label{CDF_TTS_without_max}`).
2. The corrected closed-form CDF of the end-to-end SNR ratio $\Gamma_{\mathrm{R}}^{(n^*)}$
   for `TTS-BKU` (Eq. (23) / `\label{gamma_r_tts_without}`), together with almost-sure positivity,
   aemeasurability, secrecy outage probability (SOP), and non-zero secrecy rate (NZSR).
3. An explicit counterexample on `CanonicalBackhaulOmega 2 1` showing that the literal printed
   formula in Eq. (23) (`\label{gamma_r_tts_without}`), which omits the factor $n$ in the
   exponent $e^{-\lambda_{\mathrm{D}}(y - 1)}$, disagrees with the true CDF whenever $N \ge 2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_13931

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal BigOperators

/-! ### Private Measurability and Coupling Helpers -/

private lemma measurable_snrRatioTtsBku_tuple (N : ℕ) [NeZero N] :
    Measurable
      (snrRatioTtsBku
        (fun n (p : (Fin N → Bool) × (Fin N → ℝ) × (Fin N → ℝ)) ↦ p.1 n)
        (fun n p ↦ p.2.1 n)
        (fun n p ↦ p.2.2 n)) := by
  let b0 : Fin N → (Fin N → Bool) × (Fin N → ℝ) × (Fin N → ℝ) → Bool := fun n p ↦ p.1 n
  let d0 : Fin N → (Fin N → Bool) × (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun n p ↦ p.2.1 n
  let e0 : Fin N → (Fin N → Bool) × (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun n p ↦ p.2.2 n
  have hσ_meas : Measurable (fun d : Fin N → ℝ ↦ argMaxFin d) :=
    measurable_argMaxFin fun n ↦ measurable_pi_apply n
  let sel : (Fin N → Bool) × (Fin N → ℝ) × (Fin N → ℝ) → Fin N :=
    fun p ↦ argMaxFin fun n ↦ d0 n p
  have hn_meas : Measurable sel := hσ_meas.comp (measurable_fst.comp measurable_snd)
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

private lemma indepFun_triple_of_pair_indep {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Ω → Bool} {Y : Ω → ℝ} {V : Ω → β}
    {μB : Measure Bool} {μY : Measure ℝ} [IsProbabilityMeasure μB] [IsProbabilityMeasure μY]
    (hBY_law : HasLaw (fun ω ↦ (B ω, Y ω)) (μB.prod μY) P)
    (hBY_V : IndepFun (fun ω ↦ (B ω, Y ω)) V P) (hV_meas : Measurable V)
    {fV : β → ℝ} (hfV_meas : Measurable fV) :
    HasLaw B μB P ∧ HasLaw (fV ∘ V) (P.map (fV ∘ V)) P ∧ HasLaw Y μY P ∧
      IndepFun B (fun ω ↦ ((fV ∘ V) ω, Y ω)) P ∧ IndepFun (fV ∘ V) Y P := by
  let X : Ω → ℝ := fV ∘ V
  have hX_meas : Measurable X := hfV_meas.comp hV_meas
  let _ : IsProbabilityMeasure (P.map X) := ⟨by
    rw [Measure.map_apply_of_aemeasurable hX_meas.aemeasurable MeasurableSet.univ]
    exact measure_univ⟩
  have hB_law : HasLaw B μB P := by
    refine ⟨measurable_fst.aemeasurable.comp_aemeasurable hBY_law.aemeasurable, ?_⟩
    have hc : B = Prod.fst ∘ (fun ω ↦ (B ω, Y ω)) := rfl
    rw [hc, ← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      hBY_law.aemeasurable, hBY_law.map_eq, Measure.map_fst_prod, measure_univ, one_smul]
  have hY_law : HasLaw Y μY P := by
    refine ⟨measurable_snd.aemeasurable.comp_aemeasurable hBY_law.aemeasurable, ?_⟩
    have hc : Y = Prod.snd ∘ (fun ω ↦ (B ω, Y ω)) := rfl
    rw [hc, ← AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      hBY_law.aemeasurable, hBY_law.map_eq, Measure.map_snd_prod, measure_univ, one_smul]
  have hX_law : HasLaw X (P.map X) P := ⟨hX_meas.aemeasurable, rfl⟩
  have htri_byx : P.map (fun ω ↦ (B ω, Y ω, X ω)) = μB.prod (μY.prod (P.map X)) := by
    have hBY_X : IndepFun (fun ω ↦ (B ω, Y ω)) X P := hBY_V.comp measurable_id hfV_meas
    have hpair1 : P.map (fun ω ↦ ((B ω, Y ω), X ω)) = (μB.prod μY).prod (P.map X) := by
      rw [hBY_X.map_prod_eq_prod_map_map hBY_law.aemeasurable hX_law.aemeasurable,
        hBY_law.map_eq]
    have hcomp : (fun ω ↦ (B ω, Y ω, X ω)) =
        MeasurableEquiv.prodAssoc ∘ (fun ω ↦ ((B ω, Y ω), X ω)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
        MeasurableEquiv.prodAssoc.measurable.aemeasurable
        (hBY_law.aemeasurable.prodMk hX_law.aemeasurable), hpair1]
    refine (Measure.prod_eq fun s1 s23 hs1m hs23m ↦ ?_).symm
    rw [Measure.map_apply MeasurableEquiv.prodAssoc.measurable (hs1m.prod hs23m)]
    let g : (Bool × ℝ) × ℝ → ENNReal := fun q ↦
      Set.indicator s1 (fun _ ↦ (1 : ENNReal)) q.1.1 *
        Set.indicator s23 (fun _ ↦ (1 : ENNReal)) (q.1.2, q.2)
    have hg : Measurable g :=
      ((Measurable.indicator measurable_const hs1m).comp (measurable_fst.comp measurable_fst)).mul
        ((Measurable.indicator measurable_const hs23m).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hpre : ((MeasurableEquiv.prodAssoc ⁻¹' (s1 ×ˢ s23)).indicator (fun _ ↦ (1 : ENNReal))) =
        g := by
      ext q
      by_cases h1 : q.1.1 ∈ s1 <;> by_cases h2 : (q.1.2, q.2) ∈ s23 <;>
        simp [g, Set.indicator, h1, h2, MeasurableEquiv.prodAssoc]
    rw [← setLIntegral_one, ← lintegral_indicator
      (MeasurableEquiv.prodAssoc.measurable (hs1m.prod hs23m)), hpre,
      lintegral_prod g hg.aemeasurable]
    have hinner : ∀ q1 : Bool × ℝ,
        ∫⁻ q2 : ℝ, g (q1, q2) ∂(P.map X) =
          Set.indicator s1 (fun _ ↦ (1 : ENNReal)) q1.1 *
            ∫⁻ q2 : ℝ, Set.indicator s23 (fun _ ↦ (1 : ENNReal)) (q1.2, q2) ∂(P.map X) := by
      intro q1
      dsimp only [g]
      exact lintegral_const_mul _
        ((Measurable.indicator measurable_const hs23m).comp (measurable_const.prodMk measurable_id))
    simp_rw [hinner]
    rw [lintegral_prod (fun q1 : Bool × ℝ ↦
        Set.indicator s1 (fun _ ↦ (1 : ENNReal)) q1.1 *
          ∫⁻ q2 : ℝ, Set.indicator s23 (fun _ ↦ (1 : ENNReal)) (q1.2, q2) ∂(P.map X))
      (((Measurable.indicator measurable_const hs1m).comp measurable_fst).mul
        ((Measurable.lintegral_prod_right' (Measurable.indicator measurable_const hs23m)).comp
          measurable_snd)).aemeasurable]
    have hinner2 : ∀ b1 : Bool,
        ∫⁻ y1 : ℝ, Set.indicator s1 (fun _ ↦ (1 : ENNReal)) b1 *
          ∫⁻ q2 : ℝ, Set.indicator s23 (fun _ ↦ (1 : ENNReal)) (y1, q2) ∂(P.map X) ∂μY =
          Set.indicator s1 (fun _ ↦ (1 : ENNReal)) b1 *
            ∫⁻ y1 : ℝ, ∫⁻ q2 : ℝ, Set.indicator s23 (fun _ ↦ (1 : ENNReal)) (y1, q2)
              ∂(P.map X) ∂μY := fun _ ↦
      lintegral_const_mul _
        (Measurable.lintegral_prod_right' (Measurable.indicator measurable_const hs23m))
    simp_rw [hinner2]
    rw [lintegral_mul_const _ (Measurable.indicator measurable_const hs1m),
      lintegral_indicator hs1m, setLIntegral_one,
      ← lintegral_prod _ (Measurable.indicator measurable_const hs23m).aemeasurable,
      lintegral_indicator hs23m, setLIntegral_one]
  let swap23 : Bool × ℝ × ℝ → Bool × ℝ × ℝ := fun q ↦ (q.1, q.2.2, q.2.1)
  have hswap_meas : Measurable swap23 :=
    measurable_fst.prodMk
      ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
  have hmap_swap : (μB.prod (μY.prod (P.map X))).map swap23 =
      μB.prod ((P.map X).prod μY) := by
    have hswap_eq : swap23 = Prod.map id Prod.swap := rfl
    rw [hswap_eq, ← Measure.map_prod_map μB (μY.prod (P.map X)) measurable_id measurable_swap,
      Measure.map_id, Measure.prod_swap]
  have htri_bxy : P.map (fun ω ↦ (B ω, X ω, Y ω)) = μB.prod ((P.map X).prod μY) := by
    have hcomp : (fun ω ↦ (B ω, X ω, Y ω)) = swap23 ∘ (fun ω ↦ (B ω, Y ω, X ω)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hswap_meas.aemeasurable
        (hB_law.aemeasurable.prodMk (hY_law.aemeasurable.prodMk hX_law.aemeasurable)),
      htri_byx, hmap_swap]
  have hXY_meas : AEMeasurable (fun ω ↦ (X ω, Y ω)) P :=
    hX_law.aemeasurable.prodMk hY_law.aemeasurable
  have hpair_xy : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod μY := by
    have hcomp : (fun ω ↦ (X ω, Y ω)) = Prod.snd ∘ (fun ω ↦ (B ω, X ω, Y ω)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
        (hB_law.aemeasurable.prodMk hXY_meas),
      htri_bxy, Measure.map_snd_prod, measure_univ, one_smul]
  have hB_XY : IndepFun B (fun ω ↦ (X ω, Y ω)) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hB_law.aemeasurable hXY_meas,
      hB_law.map_eq, hpair_xy]
    exact htri_bxy
  have hXY : IndepFun X Y P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hX_law.aemeasurable hY_law.aemeasurable,
      hY_law.map_eq]
    exact hpair_xy
  exact ⟨hB_law, hX_law, hY_law, hB_XY, hXY⟩

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (M : Finset ι) {f : ι → α → ℝ} (hf : ∀ m ∈ M, Integrable (f m) μ) :
    Integrable (fun x ↦ ∑ m ∈ M, f m x) μ := by
  classical
  induction M using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (M : Finset ι) {f : ι → α → ℝ} (hf : ∀ m ∈ M, Integrable (f m) μ) :
    (∫ x, ∑ m ∈ M, f m x ∂μ) = ∑ m ∈ M, ∫ x, f m x ∂μ := by
  classical
  induction M using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_aux s fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)),
      ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)]

/-! ### Main Theorems for Section III-C (`TTS-BKU`) -/

/-- **Lemma 3** (`\label{lemma3}`, Eq. (24) / `CDF_TTS_without_max`): CDF of
$\Gamma_{\mathrm{SD}}^{(n^*)} = \max_{n \in \{1,\dots,N\}} \Gamma_{\mathrm{SD}}^{(n)}$ for
$x \ge 0$,
$$F_{\Gamma_{\mathrm{SD}}^{(n^*)}}(x) = 1 - \sum_{n=1}^N \binom{N}{n} (-1)^{n+1}
e^{-n \lambda_{\mathrm{D}} x}.$$ -/
theorem cdf_maxDestSnrBku_eq {N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {SD : Fin N → Ω → ℝ} {lamD : ℝ}
    (hlamD : 0 < lamD) (hSD_indep : iIndepFun SD P)
    (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P) {x : ℝ} (hx : 0 ≤ x) :
    cdf (P.map (maxDestSnrBku SD)) x =
      1 - ∑ n ∈ Finset.Icc 1 N,
        (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * Real.exp (-(n * lamD * x)) := by
  let _ := isProbabilityMeasure_expMeasure hlamD
  rw [maxDestSnrBku_def, TauCeti.Probability.cdf_max_iid hSD_indep hSD_law x, Fintype.card_fin,
    cdf_expMeasure_eq hlamD x]
  simp only [hx, ↓reduceIte]
  rw [one_sub_pow_eq_sum_Icc]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hexp : Real.exp (-(lamD * x)) ^ n = Real.exp (-(n * lamD * x)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp]

/-- **Eq. (23)** (`\label{gamma_r_tts_without}`, corrected): CDF of the end-to-end SNR ratio
$\Gamma_{\mathrm{R}}^{(n^*)}$ for `TTS-BKU` at any $y \ge 1$,
$$F_{\Gamma_{\mathrm{R}}^{(n^*)}}(y) = 1 - \sum_{n=1}^N \sum_{k=1}^K \binom{N}{n}
\frac{(-1)^{n+1} s \left(\prod_{m=1}^K \lambda_{\mathrm{E}}^{(m)}\right)
e^{-n \lambda_{\mathrm{D}}(y - 1)}}
{(n y \lambda_{\mathrm{D}} + \lambda_{\mathrm{E}}^{(k)})
\prod_{\substack{j=1 \\ j \ne k}}^K (\lambda_{\mathrm{E}}^{(j)} - \lambda_{\mathrm{E}}^{(k)})}.$$
Note: the printed expression in `BACKHAUL_BW.tex:503` omits the factor $n$ in the exponent
$e^{-\lambda_{\mathrm{D}}(y - 1)}$; see `counterexample_gamma_r_tts_without_literal`. -/
theorem cdf_snrRatioTtsBku_eq {N K : ℕ} [NeZero N] [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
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
    cdf (P.map (snrRatioTtsBku B SD SE)) y =
      1 - ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K,
        (Nat.choose N n : ℝ) *
          ((-1 : ℝ) ^ (n + 1) * s * hypoDistinctPDFWeight lamE k *
            Real.exp (-(n * lamD * (y - 1))) /
            (n * y * lamD + lamE k)) := by
  let _ := isProbabilityMeasure_bernoulliBool hs0 hs1
  let _ := isProbabilityMeasure_expMeasure hlamD
  let _ := TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hlamE_pos
  let Q := canonicalChannelMeasure N s lamD lamE
  let _ : IsProbabilityMeasure Q :=
    isProbabilityMeasure_canonicalChannelMeasure N K hs0 hs1 hlamD hlamE_pos
  let b0 : Fin N → CanonicalChannelTuple N → Bool := fun n p ↦ p.1 n
  let d0 : Fin N → CanonicalChannelTuple N → ℝ := fun n p ↦ p.2.1 n
  let e0 : Fin N → CanonicalChannelTuple N → ℝ := fun n p ↦ p.2.2 n
  have hR_meas : Measurable (snrRatioTtsBku b0 d0 e0) := measurable_snrRatioTtsBku_tuple N
  have hΦ_aemeas : AEMeasurable (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SD n ω, fun n ↦ SE n ω)) P :=
    (aemeasurable_pi_iff.mpr fun n ↦ (hB_law n).aemeasurable).prodMk
      ((aemeasurable_pi_iff.mpr fun n ↦ (hSD_law n).aemeasurable).prodMk
        (aemeasurable_pi_iff.mpr fun n ↦ (hSE_law n).aemeasurable))
  have hmap_eq : P.map (snrRatioTtsBku B SD SE) = Q.map (snrRatioTtsBku b0 d0 e0) := by
    have hcomp : snrRatioTtsBku B SD SE =
        (snrRatioTtsBku b0 d0 e0) ∘
          (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SD n ω, fun n ↦ SE n ω)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hR_meas.aemeasurable hΦ_aemeas,
      map_triples_eq_canonicalChannelMeasure hs0 hs1 hlamD hlamE_pos
        hB_indep hB_law hSD_indep hSD_law hSE_indep hSE_law hB_SDSE hSD_BSE]
  rw [hmap_eq]
  have hσ_meas : Measurable (fun d : Fin N → ℝ ↦ argMaxFin d) :=
    measurable_argMaxFin fun n ↦ measurable_pi_apply n
  have hfV_meas : Measurable (fun d : Fin N → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty d) := by
    have hfun : (fun d : Fin N → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty d) =
        fun d ↦ d (argMaxFin d) := by
      ext d; exact (apply_argMaxFin_eq_sup' d).symm
    rw [hfun]
    intro u hu
    have hpre : (fun d : Fin N → ℝ ↦ d (argMaxFin d)) ⁻¹' u =
        ⋃ n : Fin N, ((fun d : Fin N → ℝ ↦ d n) ⁻¹' u) ∩ (argMaxFin ⁻¹' {n}) := by
      ext d; simp [eq_comm]
    rw [hpre]
    exact MeasurableSet.iUnion fun n ↦
      (measurable_pi_apply n hu).inter (hσ_meas (measurableSet_singleton n))
  have hUV : IndepFun (fun (p : CanonicalChannelTuple N) n ↦ (b0 n p, e0 n p))
      (fun p : CanonicalChannelTuple N ↦ p.2.1) Q := by
    have h13 : IndepFun (fun p : CanonicalChannelTuple N ↦ (p.1, p.2.2))
        (fun p : CanonicalChannelTuple N ↦ p.2.1) Q :=
      (indepFun_prod_mid _ _ _).symm
    let φ13 : (Fin N → Bool) × (Fin N → ℝ) → Fin N → Bool × ℝ := fun q n ↦ (q.1 n, q.2 n)
    have hφ13 : Measurable φ13 :=
      Measurable.of_eval fun n ↦
        ((measurable_pi_apply n).comp measurable_fst).prodMk
          ((measurable_pi_apply n).comp measurable_snd)
    exact h13.comp hφ13 measurable_id
  have hU_law : ∀ n : Fin N, HasLaw (fun p : CanonicalChannelTuple N ↦ (b0 n p, e0 n p))
      ((bernoulliBool s).prod (TauCeti.Probability.hypoexponentialMeasure lamE)) Q := fun n ↦ by
    have hcomp : (fun p : CanonicalChannelTuple N ↦ (b0 n p, e0 n p)) =
        (Prod.map (fun f : Fin N → Bool ↦ f n) (fun f : Fin N → ℝ ↦ f n)) ∘
          (fun p : CanonicalChannelTuple N ↦ (p.1, p.2.2)) := rfl
    have h13_law : (Q.map (fun p : CanonicalChannelTuple N ↦ (p.1, p.2.2))) =
        (Measure.pi fun _ : Fin N ↦ bernoulliBool s).prod
          (Measure.pi fun _ : Fin N ↦ TauCeti.Probability.hypoexponentialMeasure lamE) := by
      have hmap_pm : (fun p : CanonicalChannelTuple N ↦ (p.1, p.2.2)) =
          Prod.map id Prod.snd := rfl
      dsimp only [Q]
      rw [canonicalChannelMeasure_def, hmap_pm,
        ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
        Measure.map_snd_prod, measure_univ, one_smul]
    refine ⟨by fun_prop, ?_⟩
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), h13_law,
      ← Measure.map_prod_map _ _ (measurable_pi_apply n) (measurable_pi_apply n),
      (measurePreserving_eval (fun _ : Fin N ↦ bernoulliBool s) n).map_eq,
      (measurePreserving_eval (fun _ : Fin N ↦
        TauCeti.Probability.hypoexponentialMeasure lamE) n).map_eq]
  obtain ⟨hbe_law, hbe_indep⟩ := hasLaw_and_indepFun_eval_of_indepFun
    (fun n ↦ by fun_prop) hU_law measurable_snd.fst hUV hσ_meas
  let bStar : CanonicalChannelTuple N → Bool := fun p ↦ b0 (argMaxFin p.2.1) p
  let eStar : CanonicalChannelTuple N → ℝ := fun p ↦ e0 (argMaxFin p.2.1) p
  obtain ⟨hbStar_law, hdStar_law, heStar_law, hb_de_indep, hd_e_indep⟩ :=
    indepFun_triple_of_pair_indep hbe_law hbe_indep measurable_snd.fst hfV_meas
  have hcomp_d : (fun d : Fin N → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty d) ∘
      (fun p : CanonicalChannelTuple N ↦ p.2.1) = maxDestSnrBku d0 := rfl
  let _ : IsProbabilityMeasure (Q.map (maxDestSnrBku d0)) := ⟨by
    rw [← hcomp_d, Measure.map_apply_of_aemeasurable
      (hfV_meas.comp measurable_snd.fst).aemeasurable MeasurableSet.univ]
    exact measure_univ⟩
  have hd0_law : ∀ n : Fin N, HasLaw (d0 n) (expMeasure lamD) Q := fun n ↦ by
    refine ⟨by fun_prop, ?_⟩
    have hcomp_n : d0 n = (fun g : Fin N → ℝ ↦ g n) ∘ (Prod.fst ∘ Prod.snd) := rfl
    dsimp only [Q]
    rw [canonicalChannelMeasure_def, hcomp_n,
      ← Measure.map_map (measurable_pi_apply n) (measurable_fst.comp measurable_snd),
      ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_fst_prod, measure_univ, one_smul,
      (measurePreserving_eval (fun _ : Fin N ↦ expMeasure lamD) n).map_eq]
  have hd0_indep : iIndepFun d0 Q := by
    have hcomp : (fun (p : CanonicalChannelTuple N) n ↦ d0 n p) =
        (fun (g : Fin N → ℝ) n ↦ g n) ∘ (Prod.fst ∘ Prod.snd) := rfl
    dsimp only [Q]
    rw [iIndepFun_iff_map_fun_eq_pi_map (by fun_prop), hcomp, canonicalChannelMeasure_def,
      ← Measure.map_map (by fun_prop) (measurable_fst.comp measurable_snd),
      ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_fst_prod, measure_univ, one_smul]
    change (Measure.pi fun _ : Fin N ↦ expMeasure lamD).map id = _
    rw [Measure.map_id]
    congr 1; funext n
    exact (hd0_law n).map_eq.symm
  have he_nonneg : ∀ᵐ p ∂Q, 0 ≤ eStar p := by
    have hpos : ∀ᵐ x ∂(Q.map eStar), 0 < x := by
      rw [heStar_law.map_eq]
      exact TauCeti.Probability.ae_pos_hypoexponentialMeasure lamE
    exact (ae_of_ae_map heStar_law.aemeasurable hpos).mono fun _ h ↦ h.le
  have hR_eq : snrRatioTtsBku b0 d0 e0 =
      gatedSnrRatio bStar (maxDestSnrBku d0) eStar := by
    ext p
    simp only [snrRatioTtsBku_apply, gatedSnrRatio_apply, maxDestSnrBku_apply, bStar, eStar]
    have hsup : d0 (argMaxFin fun n ↦ d0 n p) p =
        Finset.univ.sup' Finset.univ_nonempty fun n ↦ d0 n p :=
      apply_argMaxFin_eq_sup' (fun n ↦ d0 n p)
    rw [hsup]
  rw [hcomp_d] at hdStar_law hb_de_indep hd_e_indep
  rw [hR_eq, cdf_gatedSnrRatio_eq hs0 hs1 hbStar_law hb_de_indep hd_e_indep hdStar_law heStar_law
    he_nonneg hy]
  let ν := TauCeti.Probability.hypoexponentialMeasure lamE
  have hν_nonneg : ∀ᵐ x ∂ν, 0 ≤ x :=
    (TauCeti.Probability.ae_pos_hypoexponentialMeasure lamE).mono fun _ h ↦ h.le
  let g : ℕ → ℝ → ℝ := fun n x ↦
    (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
      (1 - cdf (expMeasure ((n : ℝ) * lamD)) (y * (x + 1) - 1))
  have hint_cdf : ∀ n : ℕ, Integrable (fun x : ℝ ↦
      cdf (expMeasure ((n : ℝ) * lamD)) (y * (x + 1) - 1)) ν := fun n ↦ by
    have hmeas : Measurable (fun x : ℝ ↦
        cdf (expMeasure ((n : ℝ) * lamD)) (y * (x + 1) - 1)) :=
      (monotone_cdf _).measurable.comp
        ((measurable_const.mul (measurable_id.add measurable_const)).sub measurable_const)
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (cdf_nonneg _ _)]
    exact cdf_le_one _ _
  have hg_int : ∀ n ∈ Finset.Icc 1 N, Integrable (g n) ν := fun n _ ↦
    ((integrable_const 1).sub (hint_cdf n)).const_mul _
  have hint_congr : ∫ x, cdf (Q.map (maxDestSnrBku d0)) (y * (x + 1) - 1) ∂ν =
      ∫ x, (1 - ∑ n ∈ Finset.Icc 1 N, g n x) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hν_nonneg] with x hx
    have hnonneg : 0 ≤ y * (x + 1) - 1 := by nlinarith
    rw [cdf_maxDestSnrBku_eq hlamD hd0_indep hd0_law hnonneg]
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 0 < n := (Finset.mem_Icc.mp hn).1
    have hnlam : 0 < (n : ℝ) * lamD := mul_pos (Nat.cast_pos.mpr hn1) hlamD
    dsimp only [g]
    rw [cdf_expMeasure_eq hnlam]
    simp only [hnonneg, ↓reduceIte]
    ring
  have hint_eval : ∀ n ∈ Finset.Icc 1 N,
      ∫ x, g n x ∂ν =
        (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
          ∑ k : Fin K, hypoDistinctPDFWeight lamE k *
            Real.exp (-((n : ℝ) * lamD * (y - 1))) / ((n : ℝ) * lamD * y + lamE k) := by
    intro n hn
    have hn1 : 0 < n := (Finset.mem_Icc.mp hn).1
    have hnlam : 0 < (n : ℝ) * lamD := mul_pos (Nat.cast_pos.mpr hn1) hlamD
    dsimp only [g]
    rw [integral_const_mul, integral_sub (integrable_const 1) (hint_cdf n), integral_const,
      probReal_univ, one_smul,
      integral_exp_hypo_cdf_comp_mul_add_sub hlamE_pos hlamE_inj hnlam hy]
    ring
  have hint_sum : Integrable (fun x ↦ ∑ n ∈ Finset.Icc 1 N, g n x) ν :=
    integrable_finset_sum_aux _ hg_int
  rw [hint_congr, integral_sub (integrable_const 1) hint_sum, integral_const, probReal_univ,
    one_smul, integral_finset_sum_aux _ hg_int, Finset.sum_congr rfl hint_eval]
  have houter : (1 - s) + s * (1 - ∑ n ∈ Finset.Icc 1 N,
      (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
        ∑ k : Fin K, hypoDistinctPDFWeight lamE k *
          Real.exp (-((n : ℝ) * lamD * (y - 1))) / ((n : ℝ) * lamD * y + lamE k)) =
      1 - ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K,
        (Nat.choose N n : ℝ) *
          ((-1 : ℝ) ^ (n + 1) * s * hypoDistinctPDFWeight lamE k *
            Real.exp (-(n * lamD * (y - 1))) /
            (n * y * lamD + lamE k)) := by
    have hmul_s : s * ∑ n ∈ Finset.Icc 1 N,
        (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
          ∑ k : Fin K, hypoDistinctPDFWeight lamE k *
            Real.exp (-((n : ℝ) * lamD * (y - 1))) / ((n : ℝ) * lamD * y + lamE k) =
        ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K,
          (Nat.choose N n : ℝ) *
            ((-1 : ℝ) ^ (n + 1) * s * hypoDistinctPDFWeight lamE k *
              Real.exp (-(n * lamD * (y - 1))) /
              (n * y * lamD + lamE k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    linarith
  exact houter

/-- Almost-sure positivity of `snrRatioTtsBku B SD SE`. -/
lemma ae_pos_snrRatioTtsBku {N K : ℕ} [NeZero N] [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {lamD : ℝ} {lamE : Fin K → ℝ} (_hlamD : 0 < lamD) (_hlamE_pos : ∀ k, 0 < lamE k)
    (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P) :
    ∀ᵐ ω ∂P, 0 < snrRatioTtsBku B SD SE ω := by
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
  simp only [snrRatioTtsBku_apply, gatedSnrRatio_apply]
  split_ifs
  · exact div_pos (by linarith [hD (argMaxFin fun n ↦ SD n ω)])
      (by linarith [hE (argMaxFin fun n ↦ SD n ω)])
  · exact zero_lt_one

/-- AEMeasurability of `snrRatioTtsBku B SD SE`. -/
lemma aemeasurable_snrRatioTtsBku {N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    (hB : ∀ n, AEMeasurable (B n) P) (hSD : ∀ n, AEMeasurable (SD n) P)
    (hSE : ∀ n, AEMeasurable (SE n) P) :
    AEMeasurable (snrRatioTtsBku B SD SE) P :=
  (measurable_snrRatioTtsBku_tuple N).comp_aemeasurable
    ((aemeasurable_pi_iff.mpr hB).prodMk
      ((aemeasurable_pi_iff.mpr hSD).prodMk (aemeasurable_pi_iff.mpr hSE)))

/-- Secrecy outage probability $\mathcal{P}_{\text{out}}(R_{th})$ for `TTS-BKU`
for any threshold rate $R_{th} \ge 0$ ($\rho = 2^{R_{th}}$). -/
theorem sop_ttsBku_eq {N K : ℕ} [NeZero N] [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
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
    sop P (snrRatioTtsBku B SD SE) Rth =
      1 - ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K,
        (Nat.choose N n : ℝ) *
          ((-1 : ℝ) ^ (n + 1) * s * hypoDistinctPDFWeight lamE k *
            Real.exp (-(n * lamD * ((2 : ℝ) ^ Rth - 1))) /
            (n * (2 : ℝ) ^ Rth * lamD + lamE k)) := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ Rth := Real.one_le_rpow (by norm_num) hRth
  rw [sop_eq_cdf_exp2 (aemeasurable_snrRatioTtsBku (fun n ↦ (hB_law n).aemeasurable)
    (fun n ↦ (hSD_law n).aemeasurable) (fun n ↦ (hSE_law n).aemeasurable))
    (ae_pos_snrRatioTtsBku hlamD hlamE_pos hSD_law hSE_law) hRth]
  exact cdf_snrRatioTtsBku_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hB_indep hB_law hSD_indep hSD_law
    hSE_indep hSE_law hB_SDSE hSD_BSE h1

/-- Non-zero secrecy rate $\mathcal{P}_{\text{NZ}}$ for `TTS-BKU`. -/
theorem nzsr_ttsBku_eq {N K : ℕ} [NeZero N] [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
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
    nzsr P (snrRatioTtsBku B SD SE) =
      ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K,
        (Nat.choose N n : ℝ) *
          ((-1 : ℝ) ^ (n + 1) * s * hypoDistinctPDFWeight lamE k /
            (n * lamD + lamE k)) := by
  rw [nzsr_eq_one_sub_sop_zero (aemeasurable_snrRatioTtsBku (fun n ↦ (hB_law n).aemeasurable)
    (fun n ↦ (hSD_law n).aemeasurable) (fun n ↦ (hSE_law n).aemeasurable))
    (ae_pos_snrRatioTtsBku hlamD hlamE_pos hSD_law hSE_law),
    sop_ttsBku_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hB_indep hB_law
      hSD_indep hSD_law hSE_indep hSE_law hB_SDSE hSD_BSE le_rfl]
  simp

/-- Counterexample to the literal printed formula in Eq. (23) (`\label{gamma_r_tts_without}`,
`BACKHAUL_BW.tex:503`) on `CanonicalBackhaulOmega 2 1` with $s = 1$, $\lambda_{\mathrm{D}} = 1$,
$\lambda_{\mathrm{E}} = (1)$, and $y = 2$. -/
theorem counterexample_gamma_r_tts_without_literal :
    cdf ((canonicalBackhaulMeasure 2 1 1 1 ![1]).map
        (snrRatioTtsBku (canonicalBackhaulB 2 1) (canonicalBackhaulSD 2 1)
          (canonicalBackhaulSE 2 1))) 2 ≠
      1 - ∑ n ∈ Finset.Icc 1 2, ∑ k : Fin 1,
        (Nat.choose 2 n : ℝ) *
          ((-1 : ℝ) ^ (n + 1) * 1 * hypoDistinctPDFWeight (![1] : Fin 1 → ℝ) k *
            Real.exp (-((1 : ℝ) * (2 - 1))) /
            (n * 2 * 1 + (![1] : Fin 1 → ℝ) k)) := by
  have hs0 : (0 : ℝ) ≤ 1 := zero_le_one
  have hs1 : (1 : ℝ) ≤ 1 := le_rfl
  have hlamD : (0 : ℝ) < 1 := zero_lt_one
  have hlamE_pos : ∀ k : Fin 1, 0 < (![1] : Fin 1 → ℝ) k := fun k ↦ by
    fin_cases k
    exact zero_lt_one
  have hlamE_inj : Function.Injective (![1] : Fin 1 → ℝ) := fun a b _ ↦ Subsingleton.elim a b
  let _ : IsProbabilityMeasure (canonicalBackhaulMeasure 2 1 1 1 ![1]) :=
    isProbabilityMeasure_canonicalBackhaulMeasure 2 1 hs0 hs1 hlamD hlamE_pos
  have hB_indep := iIndepFun_canonicalBackhaulB 2 1 hs0 hs1 hlamD hlamE_pos
  have hB_law := hasLaw_canonicalBackhaulB 2 1 hs0 hs1 hlamD hlamE_pos
  have hSD_indep := iIndepFun_canonicalBackhaulSD 2 1 hs0 hs1 hlamD hlamE_pos
  have hSD_law := hasLaw_canonicalBackhaulSD 2 1 hs0 hs1 hlamD hlamE_pos
  have hSE_indep := iIndepFun_canonicalBackhaulSE 2 1 hs0 hs1 hlamD hlamE_pos
  have hSE_law := hasLaw_canonicalBackhaulSE 2 1 hs0 hs1 hlamD hlamE_pos
  let πE : (Fin 2 → Fin 1 → ℝ) → Fin 2 → ℝ := fun g n ↦ ∑ k : Fin 1, g n k
  have hπE : Measurable πE :=
    Measurable.of_eval fun n ↦
      Finset.measurable_sum Finset.univ fun k _ ↦
        (measurable_pi_apply k).comp (measurable_pi_apply n)
  have hB_eq : (fun ω : CanonicalBackhaulOmega 2 1 ↦ fun n ↦ canonicalBackhaulB 2 1 n ω) =
      id ∘ (fun ω ↦ ω.1) := rfl
  have hSDSE_eq : (fun ω : CanonicalBackhaulOmega 2 1 ↦
      (fun n ↦ canonicalBackhaulSD 2 1 n ω, fun n ↦ canonicalBackhaulSE 2 1 n ω)) =
      (Prod.map id πE) ∘ (fun ω ↦ (ω.2.1, ω.2.2)) := rfl
  have hB_SDSE : IndepFun
      (fun ω n ↦ canonicalBackhaulB 2 1 n ω)
      (fun ω ↦ (fun n ↦ canonicalBackhaulSD 2 1 n ω, fun n ↦ canonicalBackhaulSE 2 1 n ω))
      (canonicalBackhaulMeasure 2 1 1 1 ![1]) := by
    rw [hB_eq, hSDSE_eq]
    exact (indepFun_canonicalBackhaul_B_SD_SE 2 1 hs0 hs1 hlamD hlamE_pos).comp
      measurable_id (measurable_id.prodMap hπE)
  have hSD_eq : (fun ω : CanonicalBackhaulOmega 2 1 ↦ fun n ↦ canonicalBackhaulSD 2 1 n ω) =
      id ∘ (fun ω ↦ ω.2.1) := rfl
  have hBSE_eq : (fun ω : CanonicalBackhaulOmega 2 1 ↦
      (fun n ↦ canonicalBackhaulB 2 1 n ω, fun n ↦ canonicalBackhaulSE 2 1 n ω)) =
      (Prod.map id πE) ∘ (fun ω ↦ (ω.1, ω.2.2)) := rfl
  have hSD_BSE : IndepFun
      (fun ω n ↦ canonicalBackhaulSD 2 1 n ω)
      (fun ω ↦ (fun n ↦ canonicalBackhaulB 2 1 n ω, fun n ↦ canonicalBackhaulSE 2 1 n ω))
      (canonicalBackhaulMeasure 2 1 1 1 ![1]) := by
    rw [hSD_eq, hBSE_eq]
    exact (indepFun_canonicalBackhaul_SD_B_SE 2 1 hs0 hs1 hlamD hlamE_pos).comp
      measurable_id (measurable_id.prodMap hπE)
  have htrue := cdf_snrRatioTtsBku_eq hs0 hs1 hlamD hlamE_pos hlamE_inj
    hB_indep hB_law hSD_indep hSD_law hSE_indep hSE_law hB_SDSE hSD_BSE (by norm_num : (1 : ℝ) ≤ 2)
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have hw0 : hypoDistinctPDFWeight (![1] : Fin 1 → ℝ) 0 = 1 := by
    simp [hypoDistinctPDFWeight_apply]
  have hc1 : Nat.choose 2 1 = 2 := by decide
  have hc2 : Nat.choose 2 2 = 1 := by decide
  rw [htrue]
  simp only [hIcc, Finset.sum_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
    Finset.sum_singleton, Fin.sum_univ_one, hw0, Matrix.cons_val_zero]
  norm_num [hc1, hc2]

end Papers.arxiv_2212_13931
