module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashi Bhushan Kotwal, Chinmoy Kundu,
   Sudhakar Modem, Mark F. Flanagan, "Transmitter Selection for Secrecy in Frequency-Selective
   Fading with Multiple Eavesdroppers and Wireless Backhaul Links", arXiv:2212.11543 (v1),
   https://arxiv.org/abs/2212.11543. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11543.SystemModel
public import Papers.arxiv_2212_11543.CombinatoricsAndIntegrals
public import Papers.arxiv_2212_11543.SOPKA

/-!
# Secrecy Outage Probability in the Backhaul Unknown-Availability Scenario

General backhaul mixture identity, closed-form CDFs, SOPs, high-SNR limits, and KA/KU asymptotic
SOP comparisons for SS and OS in the backhaul KU scenario (`arXiv:2212.11543v1`, Section IV,
Eqs. (23)–(28), `main.tex:410–472`). Source discrepancies: None in Eqs. (23)–(28) (inheriting
Section III coefficient repairs in `upsilonSSKA` and `osKACDFInner`; prose at `main.tex:461`
cites `1 - \zeta` for KA OS rather than `(1 - \zeta)^K`).
- Main: `atomMixture_zero_eq_self`, `cdf_ku_mixture`, `kStarSSKU`, `ssKUBaseSNR`,
  `ssKUSecrecySNR`, `ssKUExactCDF`, `cdf_ssKUBaseSNR_eq`, `cdf_ssKUSecrecySNR_eq`,
  `sop_ssKUSecrecySNR_eq_mix`, `sop_ssKU_eq`, `tendsto_sop_ssKU_atTop`, `kStarOSKU`, `osKUBaseSNR`,
  `osKUSecrecySNR`, `osKUExactCDF`, `cdf_osKUBaseSNR_eq`, `cdf_osKUSecrecySNR_eq`,
  `sop_osKUSecrecySNR_eq_mix`, `sop_osKU_eq`, `tendsto_sop_osKU_atTop`, `asymp_sop_ka_lt_ku`.
-/

public section
namespace Papers.arxiv_2212_11543
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open Real (exp)
open scoped ENNReal unitInterval Topology

/-! ### General KU Mixture Formula (`Eq. (23)`) -/

/-- Mixing a measure with an atom of weight `unitInterval.symm 1 = 0` gives itself. -/
theorem atomMixture_zero_eq_self (μ : Measure ℝ) :
    μ.atomMixture 0 (unitInterval.symm 1) = μ := unitInterval.symm_one ▸ μ.atomMixture_zero 0
/-- General KU mixture CDF on `[0, ∞)` for `Γ * ind` with `Γ ⟂ᵢ ind` and `ind ~ Ber(1, 0, zeta)`. -/
theorem cdf_ku_mixture {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Γ ind : Ω → ℝ} {zeta : unitInterval} (hΓI : IndepFun Γ ind P) (hΓ_meas : AEMeasurable Γ P)
    (hI : HasLaw ind Ber((1 : ℝ), 0, zeta) P) {x : ℝ} (hx : 0 ≤ x) :
    cdf (P.map fun ω ↦ Γ ω * ind ω) x = (1 - (zeta : ℝ)) + (zeta : ℝ) * cdf (P.map Γ) x :=
  have _ : IsProbabilityMeasure (P.map Γ) := (Measure.isProbabilityMeasure_map_iff hΓ_meas).mpr ‹_›
  cdf_mul_bernoulli_atomMixture hΓI ⟨hΓ_meas, rfl⟩ hI hx

section CanonicalKU
variable {K N MD ME : ℕ}
private abbrev ProjDE (K N MD ME : ℕ) := (Fin K → Fin MD → ℂ) × (Fin K → Fin N → Fin ME → ℂ)
private def snrDE (hN : 1 ≤ N) (lamD lamE : ℝ) (p : ProjDE K N MD ME) : (Fin K → ℝ) × (Fin K → ℝ) :=
  (fun k ↦ lamD * ∑ i, ‖p.1 k i‖ ^ 2,
   fun k ↦ Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun n ↦ lamE * ∑ j, ‖p.2 k n j‖ ^ 2))
private abbrev ratioAtSel {K : ℕ} (kSel : (Fin K → ℝ) × (Fin K → ℝ) → Fin K)
    (p : (Fin K → ℝ) × (Fin K → ℝ)) : ℝ := (1 + p.1 (kSel p)) / (1 + p.2 (kSel p))
private lemma measurable_snrDE (hN : 1 ≤ N) (lamD lamE : ℝ) :
    Measurable (@snrDE K N MD ME hN lamD lamE) := by
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩; unfold snrDE
  refine (measurable_pi_iff.mpr fun _ ↦ by fun_prop).prodMk (measurable_pi_iff.mpr fun k ↦ ?_)
  simp_rw [Finset.sup'_univ_eq_ciSup]; exact Measurable.iSup fun _ ↦ by fun_prop
private lemma snrDE_comp_proj (hN : 1 ≤ N) (lamD lamE : ℝ) :
    (fun ω : CanonicalCSCGSpace K N MD ME ↦ (fun k ↦ destSNR lamD k ω,
      fun k ↦ eaveSNR hN lamE k ω)) = fun ω ↦ snrDE hN lamD lamE (ω.1, ω.2.1) :=
  funext fun _ ↦ Prod.ext (funext fun _ ↦ destSNR_def ..)
    (funext fun _ ↦ by simp [snrDE, eaveSNR_def, eaveLinkSNR_def])
private lemma measurable_snrDE_canon (hN : 1 ≤ N) (lamD lamE : ℝ) : Measurable fun ω :
    CanonicalCSCGSpace K N MD ME ↦ (fun k ↦ destSNR lamD k ω, fun k ↦ eaveSNR hN lamE k ω) :=
  (snrDE_comp_proj hN lamD lamE).symm ▸ (measurable_snrDE hN lamD lamE).comp (by fun_prop)
private lemma measurable_eval_fin {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Finite α] [MeasurableSingletonClass α] [MeasurableSpace β] {idx : Ω → α}
    (hidx : Measurable idx) {f : α → Ω → β} (hf : ∀ a, Measurable (f a)) :
    Measurable fun ω ↦ f (idx ω) ω := fun s hs ↦ by
  rw [show (fun ω ↦ f (idx ω) ω) ⁻¹' s = ⋃ a, idx ⁻¹' {a} ∩ f a ⁻¹' s by ext; simp]
  exact .iUnion fun a ↦ (hidx (.singleton a)).inter (hf a hs)
private lemma measurable_ratioAtSel {K : ℕ} {kSel : (Fin K → ℝ) × (Fin K → ℝ) → Fin K}
    (hk : Measurable kSel) : Measurable (ratioAtSel kSel) :=
  (measurable_const.add (measurable_eval_fin hk fun k ↦ (measurable_pi_apply k).comp
    measurable_fst)).div (measurable_const.add (measurable_eval_fin hk fun k ↦
      (measurable_pi_apply k).comp measurable_snd))
private lemma aemeasurable_ku_base (hN : 1 ≤ N) (lamD lamE : ℝ) {kSel : (Fin K → ℝ) × (Fin K → ℝ)
    → Fin K} (hk : Measurable kSel) (zeta : unitInterval) {base : CanonicalCSCGSpace K N MD ME →
    ℝ} (hb : ∀ ω, base ω = ratioAtSel kSel (fun k ↦ destSNR lamD k ω, fun k ↦ eaveSNR hN lamE k
    ω)) : AEMeasurable base (canonicalCSCGMeasure K N MD ME zeta) := (funext hb).symm ▸
  ((measurable_ratioAtSel hk).comp (measurable_snrDE_canon hN lamD lamE)).aemeasurable
private lemma aemeasurable_ku_sec (hN : 1 ≤ N) (lamD lamE : ℝ) {kSel : (Fin K → ℝ) × (Fin K → ℝ) →
    Fin K} (hk : Measurable kSel) (zeta : unitInterval) {sec : CanonicalCSCGSpace K N MD ME → ℝ}
    (hs : ∀ ω, sec ω = ratioAtSel kSel (fun k ↦ destSNR lamD k ω, fun k ↦ eaveSNR hN lamE k ω) *
      backhaulInd (kSel (fun k ↦ destSNR lamD k ω, fun k ↦ eaveSNR hN lamE k ω)) ω) :
    AEMeasurable sec (canonicalCSCGMeasure K N MD ME zeta) :=
  have hm := measurable_snrDE_canon (K := K) (MD := MD) (ME := ME) hN lamD lamE
  (funext hs).symm ▸ (((measurable_ratioAtSel hk).comp hm).mul (measurable_eval_fin (hk.comp hm)
    (f := @backhaulInd K N MD ME) fun k ↦ by rw [show @backhaulInd K N MD ME k = fun ω ↦ ω.2.2 k
      from funext fun _ ↦ backhaulInd_def ..]; fun_prop)).aemeasurable
private lemma nonneg_ku_ratio (hN : 1 ≤ N) {lamD lamE : ℝ} (hlamD : 0 ≤ lamD) (hlamE : 0 ≤ lamE)
    (idx : CanonicalCSCGSpace K N MD ME → Fin K) (ω : CanonicalCSCGSpace K N MD ME) : 0 ≤ (1 +
    destSNR lamD (idx ω) ω) / (1 + eaveSNR hN lamE (idx ω) ω) := div_nonneg (add_nonneg zero_le_one
  (nonneg_destSNR_canonical hlamD (idx ω) ω)) (add_nonneg zero_le_one <| eaveSNR_def (K := K) hN
  lamE (idx ω) ω ▸ (Finset.le_sup' (f := fun n ↦ eaveLinkSNR lamE (idx ω) n ω) (Finset.mem_univ
  ⟨0, hN⟩)).trans' (by rw [eaveLinkSNR_def]; positivity))
private lemma nonneg_ku_mul_backhaul {base : CanonicalCSCGSpace K N MD ME → ℝ} (zeta : unitInterval)
    (hb : ∀ ω, 0 ≤ base ω) (idx : CanonicalCSCGSpace K N MD ME → Fin K) : ∀ᵐ ω
    ∂canonicalCSCGMeasure K N MD ME zeta, 0 ≤ base ω * backhaulInd (idx ω) ω :=
  (show ∀ᵐ ω ∂canonicalCSCGMeasure K N MD ME zeta, ∀ k : Fin K, 0 ≤ @backhaulInd K N MD ME k ω
    from ae_all_iff.mpr fun k ↦ (@backhaulInd_ae_zero_or_one K N MD ME zeta k).mono fun _ hω ↦ by
      rcases hω with h | h <;> linarith).mono fun ω hω ↦ mul_nonneg (hb ω) (hω (idx ω))
private lemma ae_hatGammaD_eq_destSNR (lamD : ℝ) : ∀ᵐ ω ∂canonicalCSCGMeasure K N MD ME 1,
    ∀ k : Fin K, hatGammaD lamD k ω = destSNR lamD k ω := (ae_all_iff.mpr fun k ↦ by
  have hl := hasLaw_backhaulInd_canonical (K := K) (N := N) (MD := MD) (ME := ME) 1 k
  rw [ae_iff, show {ω | ¬ backhaulInd k ω = 1} = backhaulInd k ⁻¹' ({(1 : ℝ)}ᶜ) by ext; simp,
    ← Measure.map_apply_of_aemeasurable hl.aemeasurable (by measurability), hl.map_eq,
    bernoulliMeasure_one]; simp).mono fun _ h k ↦ by rw [hatGammaD_def, h k, mul_one]
private lemma selector_ku_common (hN : 1 ≤ N) (lamD lamE : ℝ) (zeta : unitInterval) {kSel : (Fin K
    → ℝ) × (Fin K → ℝ) → Fin K} (hkSel : Measurable kSel) : HasLaw (fun ω : CanonicalCSCGSpace K N
    MD ME ↦ backhaulInd (kSel (fun k ↦ destSNR lamD k ω, fun k ↦ eaveSNR hN lamE k ω)) ω) Ber((1 :
    ℝ), 0, zeta) (canonicalCSCGMeasure K N MD ME zeta) ∧ IndepFun (fun ω : CanonicalCSCGSpace K N
    MD ME ↦ ratioAtSel kSel (fun k ↦ destSNR lamD k ω, fun k ↦ eaveSNR hN lamE k ω)) (fun ω ↦
    backhaulInd (kSel (fun k ↦ destSNR lamD k ω, fun k ↦ eaveSNR hN lamE k ω)) ω)
    (canonicalCSCGMeasure K N MD ME zeta) := by
  have hm := measurable_snrDE_canon (K := K) (MD := MD) (ME := ME) hN lamD lamE
  have hres := indepFun_eval_selector_ku (fun k ↦ hm.fst.eval.aemeasurable)
    (fun k ↦ hm.snd.eval.aemeasurable) (hasLaw_backhaulInd_canonical zeta)
    (indepFun_dest_eave_with_backhaul_canonical hN lamD lamE zeta) hkSel
  refine ⟨hres.1, ?_⟩; simpa only [Function.comp_def, id_eq] using
    hres.2.comp (measurable_ratioAtSel hkSel) measurable_id
private lemma hasLaw_ku_backhaulInd (hN : 1 ≤ N) (lamD lamE : ℝ) (zeta : unitInterval)
    {kSel : (Fin K → ℝ) × (Fin K → ℝ) → Fin K} (hk : Measurable kSel) {idx : CanonicalCSCGSpace K
      N MD ME → Fin K} (hi : ∀ ω, idx ω = kSel (fun k ↦ destSNR lamD k ω, fun k ↦ eaveSNR hN lamE
      k ω)) : HasLaw (fun ω : CanonicalCSCGSpace K N MD ME ↦ backhaulInd (idx ω) ω) Ber((1 : ℝ), 0,
      zeta) (canonicalCSCGMeasure K N MD ME zeta) := by
  rw [show (fun ω ↦ backhaulInd (idx ω) ω) = _ from funext fun ω ↦ by rw [hi ω]]
  exact (selector_ku_common hN lamD lamE zeta hk).1
private lemma indepFun_ku_base (hN : 1 ≤ N) (lamD lamE : ℝ) (zeta : unitInterval)
    {kSel : (Fin K → ℝ) × (Fin K → ℝ) → Fin K} (hk : Measurable kSel) {idx : CanonicalCSCGSpace K
      N MD ME → Fin K} {base : CanonicalCSCGSpace K N MD ME → ℝ} (hi : ∀ ω, idx ω = kSel (fun k
      ↦ destSNR lamD k ω, fun k ↦ eaveSNR hN lamE k ω)) (hb : ∀ ω, base ω = ratioAtSel kSel (fun
      k ↦ destSNR lamD k ω, fun k ↦ eaveSNR hN lamE k ω)) : IndepFun base (fun ω ↦ backhaulInd
      (idx ω) ω) (canonicalCSCGMeasure K N MD ME zeta) := by
  rw [funext hb, show (fun ω ↦ backhaulInd (idx ω) ω) = _ from funext fun ω ↦ by rw [hi ω]]
  exact (selector_ku_common hN lamD lamE zeta hk).2
private lemma cdf_ku_sec_eq (zeta : unitInterval) {x mix : ℝ} (hx : 1 ≤ x)
    (idx : CanonicalCSCGSpace K N MD ME → Fin K) (base sec : CanonicalCSCGSpace K N MD ME → ℝ)
    (hsec : ∀ ω, sec ω = base ω * backhaulInd (idx ω) ω) (hbase_m : AEMeasurable base
      (canonicalCSCGMeasure K N MD ME zeta)) (hI : HasLaw (fun ω ↦ backhaulInd (idx ω) ω)
      Ber((1 : ℝ), 0, zeta) (canonicalCSCGMeasure K N MD ME zeta)) (hBI : IndepFun base (fun ω ↦
      backhaulInd (idx ω) ω) (canonicalCSCGMeasure K N MD ME zeta)) {baseCDF : ℝ} (hbase_c : cdf
      ((canonicalCSCGMeasure K N MD ME zeta).map base) x = baseCDF) (hmix : mix = (1 - (zeta : ℝ))
      + (zeta : ℝ) * baseCDF) : cdf ((canonicalCSCGMeasure K N MD ME zeta).map sec) x = mix := by
  rw [funext hsec, cdf_ku_mixture hBI hbase_m hI (zero_le_one.trans hx), hbase_c, hmix]
private lemma sop_ku_eq_mix_of_ae (hN : 1 ≤ N) {lamD lamE Rth : ℝ} (hlamD : 0 ≤ lamD)
    (hlamE : 0 ≤ lamE) (zeta : unitInterval) (hRth : 0 ≤ Rth) {kSel : (Fin K → ℝ) × (Fin K → ℝ) →
    Fin K} (hkSel : Measurable kSel) (sec ka : CanonicalCSCGSpace K N MD ME → ℝ) (hsec : ∀ ω, sec
    ω = ratioAtSel kSel (fun k ↦ destSNR lamD k ω, fun k ↦ eaveSNR hN lamE k ω) * backhaulInd
    (kSel (fun k ↦ destSNR lamD k ω, fun k ↦ eaveSNR hN lamE k ω)) ω) (hKA_nn : ∀ᵐ ω
    ∂canonicalCSCGMeasure K N MD ME 1, 0 ≤ ka ω) (hKA_meas : AEMeasurable ka (canonicalCSCGMeasure K
    N MD ME 1)) (hae : ∀ ω, (∀ k, hatGammaD lamD k ω = destSNR lamD k ω) → ka ω = ratioAtSel kSel
    (fun k ↦ destSNR lamD k ω, fun k ↦ eaveSNR hN lamE k ω)) : sop (canonicalCSCGMeasure K N MD ME
    zeta) sec Rth = (1 - (zeta : ℝ)) + (zeta : ℝ) * sop (canonicalCSCGMeasure K N MD ME 1) ka Rth
    := by
  let base₀ : ProjDE K N MD ME → ℝ := ratioAtSel kSel ∘ snrDE hN lamD lamE
  let proj : CanonicalCSCGSpace K N MD ME → ProjDE K N MD ME := fun ω ↦ (ω.1, ω.2.1)
  have hBase₀ : Measurable base₀ := (measurable_ratioAtSel hkSel).comp (measurable_snrDE hN lamD
    lamE)
  have hmp (z : unitInterval) : MeasurePreserving proj (canonicalCSCGMeasure K N MD ME z)
      ((Measure.pi fun _ : Fin K ↦ properComplexGaussianMeasure 0 (1 : Matrix (Fin MD) (Fin MD)
        ℂ)).prod (Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin N ↦
        properComplexGaussianMeasure 0 (1 : Matrix (Fin ME) (Fin ME) ℂ))) := by
    rw [canonicalCSCGMeasure_def]; exact measurePreserving_fst.comp
      (measurePreserving_prodAssoc _ _ _).symm
  have hbp : (fun ω : CanonicalCSCGSpace K N MD ME ↦ ratioAtSel kSel (fun k ↦ destSNR lamD k ω,
      fun k ↦ eaveSNR hN lamE k ω)) = base₀ ∘ proj :=
    funext fun ω ↦ congrArg (ratioAtSel kSel) (congrFun (snrDE_comp_proj hN lamD lamE) ω)
  have hsel := selector_ku_common (K := K) (MD := MD) (ME := ME) hN lamD lamE zeta hkSel
  have hSec_nn : ∀ᵐ ω ∂canonicalCSCGMeasure K N MD ME zeta, 0 ≤ sec ω := (nonneg_ku_mul_backhaul
    zeta (fun ω ↦ nonneg_ku_ratio hN hlamD hlamE (fun ω ↦ kSel (fun k ↦ destSNR lamD k ω,
      fun k ↦ eaveSNR hN lamE k ω)) ω) _).mono fun ω h ↦ (hsec ω).symm ▸ h
  have hae' : ka =ᵐ[canonicalCSCGMeasure K N MD ME 1] fun ω ↦ ratioAtSel kSel (fun k ↦ destSNR
      lamD k ω, fun k ↦ eaveSNR hN lamE k ω) := (ae_hatGammaD_eq_destSNR lamD).mono hae
  rw [sop_eq_cdf hSec_nn (aemeasurable_ku_sec hN lamD lamE hkSel zeta hsec) hRth, funext hsec,
    cdf_ku_mixture hsel.2 (hbp ▸ hBase₀.comp (by fun_prop)).aemeasurable hsel.1 (by positivity),
    hbp, ← Measure.map_map hBase₀ (hmp zeta).measurable, (hmp zeta).map_eq, ← (hmp 1).map_eq,
    Measure.map_map hBase₀ (hmp 1).measurable, ← hbp, Measure.map_congr hae'.symm,
    ← sop_eq_cdf hKA_nn hKA_meas hRth]
private lemma tendsto_sop_ku_of_mix {K : ℕ} (hK : 1 ≤ K) (zeta : unitInterval) {fKU fKA : ℝ → ℝ}
    (hKA : Tendsto fKA atTop (𝓝 ((1 - ((1 : unitInterval) : ℝ)) ^ K))) (hmix : ∀ᶠ lamD in atTop,
      fKU lamD = (1 - (zeta : ℝ)) + (zeta : ℝ) * fKA lamD) : Tendsto fKU atTop (𝓝 (1 -
      (zeta : ℝ))) := by
  have ht := (tendsto_const_nhds (x := 1 - (zeta : ℝ))).add (hKA.const_mul (zeta : ℝ))
  rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, sub_self, zero_pow (Nat.ne_of_gt hK),
    mul_zero, add_zero] at ht; exact ht.congr' (hmix.mono fun _ h ↦ h.symm)

/-! ### SS Scheme in the Backhaul KU Scenario (`Eqs. (24)–(25)`) -/

/-- Selected transmitter index `k*` under suboptimal selection (SS) in the KU scenario. -/
@[expose] def kStarSSKU (hK : 1 ≤ K) (lamD : ℝ) (ω : CanonicalCSCGSpace K N MD ME) : Fin K :=
  argmaxFin hK (fun k ↦ destSNR lamD k ω)
/-- Unfolding identity for `kStarSSKU`. -/
theorem kStarSSKU_def (hK : 1 ≤ K) (lamD : ℝ) (ω : CanonicalCSCGSpace K N MD ME) :
    kStarSSKU hK lamD ω = argmaxFin hK (fun k ↦ destSNR lamD k ω) := rfl
/-- Secrecy SNR `Γ_S^{(k*)}` without the backhaul indicator under SS selection in KU. -/
@[expose] def ssKUBaseSNR (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ)
    (ω : CanonicalCSCGSpace K N MD ME) : ℝ :=
  (1 + destSNR lamD (kStarSSKU hK lamD ω) ω) / (1 + eaveSNR hN lamE (kStarSSKU hK lamD ω) ω)
/-- Unfolding identity for `ssKUBaseSNR`. -/
theorem ssKUBaseSNR_def (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (ω : CanonicalCSCGSpace K N MD
    ME) : ssKUBaseSNR hK hN lamD lamE ω = (1 + destSNR lamD (kStarSSKU hK lamD ω) ω) / (1 +
    eaveSNR hN lamE (kStarSSKU hK lamD ω) ω) := rfl
/-- Instantaneous secrecy SNR `Γ_S^{(k*)} * I^{(k*)}` under SS selection in KU. -/
@[expose] def ssKUSecrecySNR (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ)
    (ω : CanonicalCSCGSpace K N MD ME) : ℝ :=
  ssKUBaseSNR hK hN lamD lamE ω * backhaulInd (kStarSSKU hK lamD ω) ω
/-- Unfolding identity for `ssKUSecrecySNR`. -/
theorem ssKUSecrecySNR_def (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (ω : CanonicalCSCGSpace K N MD
    ME) : ssKUSecrecySNR hK hN lamD lamE ω = ssKUBaseSNR hK hN lamD lamE ω * backhaulInd (kStarSSKU
    hK lamD ω) ω := rfl
private lemma measurable_kSelSS {K : ℕ} (hK : 1 ≤ K) :
    Measurable fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ argmaxFin hK p.1 :=
  (measurable_argmaxFin hK).comp measurable_fst
/-- On `CanonicalCSCGSpace`, `ssKUBaseSNR` is nonnegative everywhere when `0 ≤ lamD, lamE`. -/
theorem nonneg_ssKUBaseSNR (hK : 1 ≤ K) (hN : 1 ≤ N) {lamD lamE : ℝ} (hlamD : 0 ≤ lamD)
    (hlamE : 0 ≤ lamE) (ω : CanonicalCSCGSpace K N MD ME) : 0 ≤ ssKUBaseSNR hK hN lamD lamE ω :=
  ssKUBaseSNR_def .. ▸ nonneg_ku_ratio hN hlamD hlamE (kStarSSKU hK lamD) ω
/-- On `CanonicalCSCGSpace`, `ssKUBaseSNR` is `AEMeasurable`. -/
theorem aemeasurable_ssKUBaseSNR (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (zeta : unitInterval) :
    AEMeasurable (@ssKUBaseSNR K N MD ME hK hN lamD lamE) (canonicalCSCGMeasure K N MD ME zeta) :=
  aemeasurable_ku_base hN lamD lamE (measurable_kSelSS hK) zeta
    fun _ ↦ ssKUBaseSNR_def .. ▸ kStarSSKU_def .. ▸ rfl
/-- On `CanonicalCSCGSpace`, `ssKUSecrecySNR` is nonnegative almost everywhere. -/
theorem nonneg_ssKUSecrecySNR (hK : 1 ≤ K) (hN : 1 ≤ N) {lamD lamE : ℝ} (hlamD : 0 ≤ lamD)
    (hlamE : 0 ≤ lamE) (zeta : unitInterval) : ∀ᵐ ω ∂canonicalCSCGMeasure K N MD ME zeta,
      0 ≤ ssKUSecrecySNR hK hN lamD lamE ω := (nonneg_ku_mul_backhaul zeta (nonneg_ssKUBaseSNR hK hN
  hlamD hlamE) _).mono fun _ h ↦ (ssKUSecrecySNR_def ..).symm ▸ h
/-- On `CanonicalCSCGSpace`, `ssKUSecrecySNR` is `AEMeasurable`. -/
theorem aemeasurable_ssKUSecrecySNR (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ)
    (zeta : unitInterval) : AEMeasurable (@ssKUSecrecySNR K N MD ME hK hN lamD lamE)
      (canonicalCSCGMeasure K N MD ME zeta) := aemeasurable_ku_sec hN lamD lamE
  (measurable_kSelSS hK) zeta fun _ ↦ by rw [ssKUSecrecySNR_def, ssKUBaseSNR_def, kStarSSKU_def]
/-- Under SS KU selection, `backhaulInd (kStarSSKU hK lamD ω) ω` has law `Ber(1, 0, zeta)`. -/
theorem hasLaw_backhaulInd_kStarSSKU (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ)
    (zeta : unitInterval) : HasLaw (fun ω : CanonicalCSCGSpace K N MD ME ↦ backhaulInd (kStarSSKU
      hK lamD ω) ω) Ber((1 : ℝ), 0, zeta) (canonicalCSCGMeasure K N MD ME zeta) :=
  hasLaw_ku_backhaulInd hN lamD lamE zeta (measurable_kSelSS hK) fun _ ↦ kStarSSKU_def ..
/-- Under SS KU selection, `ssKUBaseSNR` and `backhaulInd (kStarSSKU ...)` are independent. -/
theorem indepFun_ssKUBaseSNR_backhaulInd (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ)
    (zeta : unitInterval) : IndepFun (ssKUBaseSNR hK hN lamD lamE) (fun ω ↦ backhaulInd (kStarSSKU
      hK lamD ω) ω) (canonicalCSCGMeasure K N MD ME zeta) := indepFun_ku_base hN lamD lamE zeta
  (measurable_kSelSS hK) (fun _ ↦ kStarSSKU_def ..) (fun _ ↦ ssKUBaseSNR_def .. ▸ kStarSSKU_def
    .. ▸ rfl)
/-- Closed-form CDF of the secrecy SNR under the SS scheme in the backhaul KU scenario. -/
@[expose] def ssKUExactCDF (K N MD ME : ℕ) (zeta lamD lamE x : ℝ) : ℝ := 1 - zeta * ∑ k ∈
  Finset.Icc 1 K, ∑ n : Fin N, ∑ t : Fin k → MDTriple MD, ∑ mE : Fin n.1 → Fin ME, (-1 : ℝ) ^ (k
  + 1) * (K.choose k : ℝ) * upsilonSSKA k N MD ME lamD lamE n t mE * x ^ ((∑ q, (t q).1.1) - ∑ q,
  (t q).2.2.1) * exp (-(k : ℝ) * x / lamD) / (x + ((n.1 : ℝ) + 1) * lamD / ((k : ℝ) * lamE)) ^
  (ME + (∑ q, (t q).2.1.1) + ∑ i, (mE i).1)
/-- Unfolding identity for `ssKUExactCDF`. -/
theorem ssKUExactCDF_def (K N MD ME : ℕ) (zeta lamD lamE x : ℝ) : ssKUExactCDF K N MD ME zeta lamD
    lamE x = 1 - zeta * ∑ k ∈ Finset.Icc 1 K, ∑ n : Fin N, ∑ t : Fin k → MDTriple MD, ∑ mE : Fin
    n.1 → Fin ME, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) * upsilonSSKA k N MD ME lamD lamE n t mE * x
    ^ ((∑ q, (t q).1.1) - ∑ q, (t q).2.2.1) * exp (-(k : ℝ) * x / lamD) / (x + ((n.1 : ℝ) + 1) *
    lamD / ((k : ℝ) * lamE)) ^ (ME + (∑ q, (t q).2.1.1) + ∑ i, (mE i).1) := rfl
/-- Mixture decomposition of `ssKUExactCDF` via the perfect-backhaul `ssKAExactCDF`. -/
theorem ssKUExactCDF_eq_mix (K N MD ME : ℕ) (zeta lamD lamE x : ℝ) : ssKUExactCDF K N MD ME zeta
    lamD lamE x = (1 - zeta) + zeta * ssKAExactCDF K N MD ME 1 lamD lamE x := by
  simp only [ssKUExactCDF_def, ssKAExactCDF_def, one_pow, mul_one]; ring
/-- Exact closed-form CDF of `ssKUBaseSNR` for `1 ≤ x` (`ssKAExactCDF` at `zeta = 1`). -/
theorem cdf_ssKUBaseSNR_eq (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤ ME)
    (zeta : unitInterval) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE) {x : ℝ} (hx : 1 ≤
    x) : cdf ((canonicalCSCGMeasure K N MD ME zeta).map (ssKUBaseSNR hK hN lamD lamE)) x =
    ssKAExactCDF K N MD ME 1 lamD lamE x := by
  have _ := isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hMD) (inv_pos.mpr hlamD)
  rw [show ssKUBaseSNR hK hN lamD lamE = fun ω ↦ (1 + destSNR lamD (argmaxFin hK fun k ↦ destSNR
    lamD k ω) ω) / (1 + eaveSNR hN lamE (argmaxFin hK fun k ↦ destSNR lamD k ω) ω) from funext
    fun _ ↦ by rw [ssKUBaseSNR_def, kStarSSKU_def]]
  exact cdf_ss_ratio_eq_closed hK hN hMD hME (zeta := (1 : unitInterval)) hlamD hlamE
    (iIndepFun_destSNR_canonical hN lamD lamE zeta) (fun k ↦ (atomMixture_zero_eq_self
      (gammaMeasure (MD : ℝ) lamD⁻¹)).symm ▸ hasLaw_destSNR_canonical hMD hlamD zeta k)
    (hasLaw_eaveSNR_canonical hN hME hlamE zeta) ((indepFun_dest_eave_backhaul_canonical hN lamD
      lamE zeta).comp measurable_id (by fun_prop : Measurable fun f : Fin K → ℝ × ℝ ↦ fun k ↦
      (f k).1)) hx
/-- On `CanonicalCSCGSpace`, the CDF of `ssKUSecrecySNR` for `1 ≤ x` equals `ssKUExactCDF`. -/
theorem cdf_ssKUSecrecySNR_eq (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤ ME)
    (zeta : unitInterval) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE) {x : ℝ} (hx : 1 ≤
    x) : cdf ((canonicalCSCGMeasure K N MD ME zeta).map (ssKUSecrecySNR hK hN lamD lamE)) x =
    ssKUExactCDF K N MD ME zeta lamD lamE x := cdf_ku_sec_eq zeta hx _ (ssKUBaseSNR hK hN lamD lamE)
  _ (fun _ ↦ ssKUSecrecySNR_def ..) (aemeasurable_ssKUBaseSNR hK hN lamD lamE zeta)
  (hasLaw_backhaulInd_kStarSSKU hK hN lamD lamE zeta) (indepFun_ssKUBaseSNR_backhaulInd hK hN lamD
  lamE zeta) (cdf_ssKUBaseSNR_eq hK hN hMD hME zeta hlamD hlamE hx) (ssKUExactCDF_eq_mix K N MD ME
  zeta lamD lamE x)
/-- Mixture relation expressing the SS KU SOP in terms of the perfect-backhaul SS KA SOP. -/
theorem sop_ssKUSecrecySNR_eq_mix (hK : 1 ≤ K) (hN : 1 ≤ N) (zeta : unitInterval) {lamD lamE Rth :
    ℝ} (hlamD : 0 ≤ lamD) (hlamE : 0 ≤ lamE) (hRth : 0 ≤ Rth) : sop (canonicalCSCGMeasure K N MD ME
    zeta) (ssKUSecrecySNR hK hN lamD lamE) Rth = (1 - (zeta : ℝ)) + (zeta : ℝ) * sop
    (canonicalCSCGMeasure K N MD ME 1) (ssKASecrecySNR hK hN lamD lamE) Rth := sop_ku_eq_mix_of_ae
  hN hlamD hlamE zeta hRth (measurable_kSelSS hK) (ssKUSecrecySNR hK hN lamD lamE) (ssKASecrecySNR
  hK hN lamD lamE) (fun _ ↦ by rw [ssKUSecrecySNR_def, ssKUBaseSNR_def, kStarSSKU_def])
  (nonneg_ssKASecrecySNR hK hN hlamD hlamE 1) (aemeasurable_ssKASecrecySNR hK hN lamD lamE 1) fun ω
  hD ↦ by simp only [ssKASecrecySNR_def, kStarSSKA_def, hD]
/-- Exact closed-form SOP of the SS scheme in the backhaul KU scenario for `0 ≤ Rth`. -/
theorem sop_ssKU_eq (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤ ME) (zeta : unitInterval)
    {lamD lamE Rth : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE) (hRth : 0 ≤ Rth) : sop
    (canonicalCSCGMeasure K N MD ME zeta) (ssKUSecrecySNR hK hN lamD lamE) Rth = ssKUExactCDF K N MD
    ME zeta lamD lamE ((2 : ℝ) ^ Rth) := (sop_eq_cdf (nonneg_ssKUSecrecySNR hK hN hlamD.le hlamE.le
  zeta) (aemeasurable_ssKUSecrecySNR hK hN lamD lamE zeta) hRth).trans (cdf_ssKUSecrecySNR_eq hK hN
  hMD hME zeta hlamD hlamE (Real.one_le_rpow one_le_two hRth))
/-- High-SNR asymptotic SOP limit `1 - zeta` for the SS KU scheme (`lamD → ∞`). -/
theorem tendsto_sop_ssKU_atTop (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤ ME) (zeta :
    unitInterval) {lamE Rth : ℝ} (hlamE : 0 < lamE) (hRth : 0 ≤ Rth) : Tendsto (fun lamD ↦ sop
    (canonicalCSCGMeasure K N MD ME zeta) (ssKUSecrecySNR hK hN lamD lamE) Rth) atTop (𝓝 (1 - (zeta
    : ℝ))) := tendsto_sop_ku_of_mix hK zeta (tendsto_sop_ssKA_atTop hK hN hMD hME 1 hlamE hRth)
  ((eventually_ge_atTop (0 : ℝ)).mono fun _ h ↦ sop_ssKUSecrecySNR_eq_mix hK hN zeta h hlamE.le
    hRth)

/-! ### OS Scheme in the Backhaul KU Scenario (`Eqs. (27)–(28)`) -/

/-- Selected transmitter index `k*` under optimal selection (OS) in the KU scenario. -/
@[expose] def kStarOSKU (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (ω : CanonicalCSCGSpace K N MD ME)
    : Fin K := argmaxFin hK (fun k ↦ (1 + destSNR lamD k ω) / (1 + eaveSNR hN lamE k ω))
/-- Unfolding identity for `kStarOSKU`. -/
theorem kStarOSKU_def (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (ω : CanonicalCSCGSpace K N MD ME) :
    kStarOSKU hK hN lamD lamE ω = argmaxFin hK (fun k ↦ (1 + destSNR lamD k ω) /
      (1 + eaveSNR hN lamE k ω)) := rfl
/-- Secrecy SNR `Γ_S^{(k*)}` without the backhaul indicator under OS selection in KU. -/
@[expose] def osKUBaseSNR (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (ω : CanonicalCSCGSpace K N MD
    ME) : ℝ := (1 + destSNR lamD (kStarOSKU hK hN lamD lamE ω) ω) / (1 + eaveSNR hN lamE
  (kStarOSKU hK hN lamD lamE ω) ω)
/-- Unfolding identity for `osKUBaseSNR`. -/
theorem osKUBaseSNR_def (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (ω : CanonicalCSCGSpace K N MD
    ME) : osKUBaseSNR hK hN lamD lamE ω = (1 + destSNR lamD (kStarOSKU hK hN lamD lamE ω) ω) / (1 +
    eaveSNR hN lamE (kStarOSKU hK hN lamD lamE ω) ω) := rfl
/-- Pointwise supremum characterization of `osKUBaseSNR`. -/
theorem osKUBaseSNR_eq_sup' (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (ω : CanonicalCSCGSpace K N
    MD ME) : osKUBaseSNR hK hN lamD lamE ω = Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun k ↦
    (1 + destSNR lamD k ω) / (1 + eaveSNR hN lamE k ω)) := osKUBaseSNR_def .. ▸ kStarOSKU_def .. ▸
  argmaxFin_spec hK (fun k ↦ (1 + destSNR lamD k ω) / (1 + eaveSNR hN lamE k ω))
/-- Instantaneous secrecy SNR `Γ_S^{(k*)} * I^{(k*)}` under OS selection in KU. -/
@[expose] def osKUSecrecySNR (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (ω : CanonicalCSCGSpace K N
    MD ME) : ℝ := osKUBaseSNR hK hN lamD lamE ω * backhaulInd (kStarOSKU hK hN lamD lamE ω) ω
/-- Unfolding identity for `osKUSecrecySNR`. -/
theorem osKUSecrecySNR_def (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (ω : CanonicalCSCGSpace K N MD
    ME) : osKUSecrecySNR hK hN lamD lamE ω = osKUBaseSNR hK hN lamD lamE ω * backhaulInd (kStarOSKU
    hK hN lamD lamE ω) ω := rfl
private lemma measurable_kSelOS {K : ℕ} (hK : 1 ≤ K) : Measurable fun p : (Fin K → ℝ) × (Fin K → ℝ)
    ↦ argmaxFin hK (fun k ↦ (1 + p.1 k) / (1 + p.2 k)) :=
  (measurable_argmaxFin hK).comp (measurable_pi_iff.mpr fun k ↦ (measurable_const.add
    ((measurable_pi_apply k).comp measurable_fst)).div (measurable_const.add
    ((measurable_pi_apply k).comp measurable_snd)))
/-- On `CanonicalCSCGSpace`, `osKUBaseSNR` is nonnegative everywhere when `0 ≤ lamD, lamE`. -/
theorem nonneg_osKUBaseSNR (hK : 1 ≤ K) (hN : 1 ≤ N) {lamD lamE : ℝ} (hlamD : 0 ≤ lamD)
    (hlamE : 0 ≤ lamE) (ω : CanonicalCSCGSpace K N MD ME) : 0 ≤ osKUBaseSNR hK hN lamD lamE ω :=
  osKUBaseSNR_def .. ▸ nonneg_ku_ratio hN hlamD hlamE (kStarOSKU hK hN lamD lamE) ω
/-- On `CanonicalCSCGSpace`, `osKUBaseSNR` is `AEMeasurable`. -/
theorem aemeasurable_osKUBaseSNR (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (zeta : unitInterval) :
    AEMeasurable (@osKUBaseSNR K N MD ME hK hN lamD lamE) (canonicalCSCGMeasure K N MD ME zeta) :=
  aemeasurable_ku_base hN lamD lamE (measurable_kSelOS hK) zeta
    fun _ ↦ osKUBaseSNR_def .. ▸ kStarOSKU_def .. ▸ rfl
/-- On `CanonicalCSCGSpace`, `osKUSecrecySNR` is nonnegative almost everywhere. -/
theorem nonneg_osKUSecrecySNR (hK : 1 ≤ K) (hN : 1 ≤ N) {lamD lamE : ℝ} (hlamD : 0 ≤ lamD)
    (hlamE : 0 ≤ lamE) (zeta : unitInterval) : ∀ᵐ ω ∂canonicalCSCGMeasure K N MD ME zeta,
      0 ≤ osKUSecrecySNR hK hN lamD lamE ω := (nonneg_ku_mul_backhaul zeta (nonneg_osKUBaseSNR hK hN
  hlamD hlamE) _).mono fun _ h ↦ (osKUSecrecySNR_def ..).symm ▸ h
/-- On `CanonicalCSCGSpace`, `osKUSecrecySNR` is `AEMeasurable`. -/
theorem aemeasurable_osKUSecrecySNR (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ)
    (zeta : unitInterval) : AEMeasurable (@osKUSecrecySNR K N MD ME hK hN lamD lamE)
      (canonicalCSCGMeasure K N MD ME zeta) := aemeasurable_ku_sec hN lamD lamE
  (measurable_kSelOS hK) zeta fun _ ↦ by rw [osKUSecrecySNR_def, osKUBaseSNR_def, kStarOSKU_def]
/-- Under OS KU selection, `backhaulInd (kStarOSKU ...)` has law `Ber(1, 0, zeta)`. -/
theorem hasLaw_backhaulInd_kStarOSKU (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ)
    (zeta : unitInterval) : HasLaw (fun ω : CanonicalCSCGSpace K N MD ME ↦ backhaulInd (kStarOSKU
      hK hN lamD lamE ω) ω) Ber((1 : ℝ), 0, zeta) (canonicalCSCGMeasure K N MD ME zeta) :=
  hasLaw_ku_backhaulInd hN lamD lamE zeta (measurable_kSelOS hK) fun _ ↦ kStarOSKU_def ..
/-- Under OS KU selection, `osKUBaseSNR` and `backhaulInd (kStarOSKU ...)` are independent. -/
theorem indepFun_osKUBaseSNR_backhaulInd (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ)
    (zeta : unitInterval) : IndepFun (osKUBaseSNR hK hN lamD lamE) (fun ω ↦ backhaulInd (kStarOSKU
      hK hN lamD lamE ω) ω) (canonicalCSCGMeasure K N MD ME zeta) := indepFun_ku_base hN lamD lamE
  zeta (measurable_kSelOS hK) (fun _ ↦ kStarOSKU_def ..) (fun _ ↦ osKUBaseSNR_def .. ▸
    kStarOSKU_def .. ▸ rfl)
/-- Closed-form CDF of the secrecy SNR under the OS scheme in the backhaul KU scenario. -/
@[expose] def osKUExactCDF (K N MD ME : ℕ) (zeta lamD lamE x : ℝ) : ℝ :=
  1 - zeta + zeta * (osKACDFInner N MD ME 1 lamD lamE x) ^ K
/-- Unfolding identity for `osKUExactCDF`. -/
theorem osKUExactCDF_def (K N MD ME : ℕ) (zeta lamD lamE x : ℝ) : osKUExactCDF K N MD ME zeta lamD
    lamE x = 1 - zeta + zeta * (osKACDFInner N MD ME 1 lamD lamE x) ^ K := rfl
/-- Mixture decomposition of `osKUExactCDF` via the perfect-backhaul `osKAExactCDF`. -/
theorem osKUExactCDF_eq_mix (K N MD ME : ℕ) (zeta lamD lamE x : ℝ) : osKUExactCDF K N MD ME zeta
    lamD lamE x = (1 - zeta) + zeta * osKAExactCDF K N MD ME 1 lamD lamE x := rfl
/-- Exact closed-form CDF of `osKUBaseSNR` for `1 ≤ x` (`osKAExactCDF` at `zeta = 1`). -/
theorem cdf_osKUBaseSNR_eq (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤ ME)
    (zeta : unitInterval) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE) {x : ℝ} (hx : 1 ≤
    x) : cdf ((canonicalCSCGMeasure K N MD ME zeta).map (osKUBaseSNR hK hN lamD lamE)) x =
    osKAExactCDF K N MD ME 1 lamD lamE x := by
  have _ := isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hMD) (inv_pos.mpr hlamD)
  rw [funext (osKUBaseSNR_eq_sup' hK hN lamD lamE)]
  exact cdf_os_ratio_eq_closed hK hN hMD hME (zeta := (1 : unitInterval)) hlamD hlamE
    ((iIndepFun_snr_triple_canonical hN lamD lamE zeta).comp (fun _ p ↦ (p.1, p.2.1)) fun _ ↦ by
      fun_prop) (fun k ↦ ((indepFun_dest_eave_backhaul_canonical hN lamD lamE zeta).comp
      (measurable_pi_apply k) (measurable_pi_apply k)).comp measurable_id (by fun_prop : Measurable
        fun p : ℝ × ℝ ↦ p.1)) (fun k ↦ (atomMixture_zero_eq_self (gammaMeasure (MD : ℝ)
      lamD⁻¹)).symm ▸ hasLaw_destSNR_canonical hMD hlamD zeta k) (hasLaw_eaveSNR_canonical hN hME
      hlamE zeta) hx
/-- On `CanonicalCSCGSpace`, the CDF of `osKUSecrecySNR` for `1 ≤ x` equals `osKUExactCDF`. -/
theorem cdf_osKUSecrecySNR_eq (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤ ME)
    (zeta : unitInterval) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE) {x : ℝ} (hx : 1 ≤
    x) : cdf ((canonicalCSCGMeasure K N MD ME zeta).map (osKUSecrecySNR hK hN lamD lamE)) x =
    osKUExactCDF K N MD ME zeta lamD lamE x := cdf_ku_sec_eq zeta hx _ (osKUBaseSNR hK hN lamD lamE)
  _ (fun _ ↦ osKUSecrecySNR_def ..) (aemeasurable_osKUBaseSNR hK hN lamD lamE zeta)
  (hasLaw_backhaulInd_kStarOSKU hK hN lamD lamE zeta) (indepFun_osKUBaseSNR_backhaulInd hK hN lamD
  lamE zeta) (cdf_osKUBaseSNR_eq hK hN hMD hME zeta hlamD hlamE hx) (osKUExactCDF_eq_mix K N MD ME
  zeta lamD lamE x)
/-- Mixture relation expressing the OS KU SOP in terms of the perfect-backhaul OS KA SOP. -/
theorem sop_osKUSecrecySNR_eq_mix (hK : 1 ≤ K) (hN : 1 ≤ N) (zeta : unitInterval) {lamD lamE Rth :
    ℝ} (hlamD : 0 ≤ lamD) (hlamE : 0 ≤ lamE) (hRth : 0 ≤ Rth) : sop (canonicalCSCGMeasure K N MD ME
    zeta) (osKUSecrecySNR hK hN lamD lamE) Rth = (1 - (zeta : ℝ)) + (zeta : ℝ) * sop
    (canonicalCSCGMeasure K N MD ME 1) (osKASecrecySNR hK hN lamD lamE) Rth := sop_ku_eq_mix_of_ae
  hN hlamD hlamE zeta hRth (measurable_kSelOS hK) (osKUSecrecySNR hK hN lamD lamE) (osKASecrecySNR
  hK hN lamD lamE) (fun _ ↦ by rw [osKUSecrecySNR_def, osKUBaseSNR_def, kStarOSKU_def])
  (nonneg_osKASecrecySNR hK hN hlamD hlamE 1) (aemeasurable_osKASecrecySNR hK hN lamD lamE 1) fun ω
  hD ↦ by simp only [osKASecrecySNR_def, kStarOSKA_def, hD]
/-- Exact closed-form SOP of the OS scheme in the backhaul KU scenario for `0 ≤ Rth`. -/
theorem sop_osKU_eq (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤ ME) (zeta : unitInterval)
    {lamD lamE Rth : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE) (hRth : 0 ≤ Rth) : sop
    (canonicalCSCGMeasure K N MD ME zeta) (osKUSecrecySNR hK hN lamD lamE) Rth = osKUExactCDF K N MD
    ME zeta lamD lamE ((2 : ℝ) ^ Rth) := (sop_eq_cdf (nonneg_osKUSecrecySNR hK hN hlamD.le hlamE.le
  zeta) (aemeasurable_osKUSecrecySNR hK hN lamD lamE zeta) hRth).trans (cdf_osKUSecrecySNR_eq hK hN
  hMD hME zeta hlamD hlamE (Real.one_le_rpow one_le_two hRth))
/-- High-SNR asymptotic SOP limit `1 - zeta` for the OS KU scheme (`lamD → ∞`). -/
theorem tendsto_sop_osKU_atTop (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤ ME) (zeta :
    unitInterval) {lamE Rth : ℝ} (hlamE : 0 < lamE) (hRth : 0 ≤ Rth) : Tendsto (fun lamD ↦ sop
    (canonicalCSCGMeasure K N MD ME zeta) (osKUSecrecySNR hK hN lamD lamE) Rth) atTop (𝓝 (1 - (zeta
    : ℝ))) := tendsto_sop_ku_of_mix hK zeta (tendsto_sop_osKA_atTop hK hN hMD hME 1 hlamE hRth)
  ((eventually_ge_atTop (0 : ℝ)).mono fun _ h ↦ sop_osKUSecrecySNR_eq_mix hK hN zeta h hlamE.le
    hRth)
end CanonicalKU

/-! ### Comparison of Asymptotic SOP Limits (`lines 444–468`) -/

/-- For `K ≥ 2` and `0 < zeta < 1`, the KA asymptotic SOP `(1 - zeta) ^ K` is strictly less
than the KU asymptotic SOP `1 - zeta`. -/
theorem asymp_sop_ka_lt_ku {K : ℕ} (hK : 2 ≤ K) {zeta : unitInterval}
    (hz0 : 0 < (zeta : ℝ)) (hz1 : (zeta : ℝ) < 1) : (1 - (zeta : ℝ)) ^ K < 1 - (zeta : ℝ) :=
  pow_lt_self_of_lt_one₀ (sub_pos.mpr hz1) (sub_lt_self 1 hz0) (by omega)

end
end Papers.arxiv_2212_11543
end
