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

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Relations

/-!
# Secrecy Outage Probability in the Backhaul Known-Availability Scenario

Closed-form CDFs, SOPs, high-SNR limits, and secrecy diversity orders for SS and OS in the backhaul
KA scenario (`arXiv:2212.11543v1`, Section III, Eqs. (8)–(22), `main.tex:259–409`, including
`erlangMixture_eq_one_sub_add_tail` for repaired Eq. (15)). Errata: `main.tex:286, 290` print
`x^{m_D-1}` for `x^{m_D-l}` and `\rho` for `x`; Eq. (12) omits `!` on `m_E^{(i)}`; Eq. (15) omits
`\zeta`, alternating signs, and `i=0`; Eq. (22) omits `\Gamma(M_E)`.
-/

public section
namespace Papers.arxiv_2212_11543
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open Real (exp log Gamma)
open Finset (range sum_congr mul_sum sum_mul sum_div sum_add_distrib sum_neg_distrib
  prod_mul_distrib prod_pow_eq_pow_sum prod_congr prod_div_distrib)
open scoped ENNReal unitInterval Topology

private lemma sc {ι M : Type*} [AddCommMonoid M] {s : Finset ι} {f g : ι → M} (h : ∀ i ∈ s, f i =
    g i) : ∑ i ∈ s, f i = ∑ i ∈ s, g i := sum_congr rfl h
private lemma ev0 {P : ℝ → Prop} (h : ∀ x > 0, P x) : ∀ᶠ x in atTop, P x :=
  (eventually_gt_atTop 0).mono h
private lemma mEf_ne {n ME : ℕ} (mE : Fin n → Fin ME) : (∏ i, ((mE i).1.factorial : ℝ)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
private lemma int_sum2_exp {N ME : ℕ} {c : (n : Fin N) → (Fin n.1 → Fin ME) → ℝ} (hc : ∀ n mE, 0
    < c n mE) (m : (n : Fin N) → (Fin n.1 → Fin ME) → ℕ) (a : (n : Fin N) → (Fin n.1 → Fin ME) →
    ℝ) : IntegrableOn (fun y ↦ ∑ n, ∑ mE, a n mE * (y ^ m n mE * exp (-(c n mE * y)))) (Ioi 0) ∧ ∫
    y in Ioi (0 : ℝ), ∑ n, ∑ mE, a n mE * (y ^ m n mE * exp (-(c n mE * y))) = ∑ n, ∑ mE, ∫ y in
    Ioi (0 : ℝ), a n mE * (y ^ m n mE * exp (-(c n mE * y))) :=
  have he n mE := (integrableOn_Ioi_zero_pow_mul_exp_neg_mul (m n mE) (hc n mE)).const_mul (a n mE)
  have hi n := integrable_finsetSum _ fun mE _ ↦ he n mE
  ⟨integrable_finsetSum _ fun n _ ↦ hi n, (integral_finsetSum _ fun n _ ↦ hi n).trans (sc fun n _
    ↦ integral_finsetSum _ fun mE _ ↦ he n mE)⟩
private lemma intExp_gamma {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 1 ≤ m) (a : ℝ) : ∫ y in Ioi (0 :
    ℝ), a * (y ^ (m - 1) * exp (-(c * y))) = a * Gamma (m : ℝ) / c ^ m := by
  rw [integral_const_mul, integral_Ioi_zero_pow_mul_exp_neg_mul (m - 1) hc, Nat.sub_add_cancel hm,
    ← Real.Gamma_nat_eq_factorial, Nat.cast_pred hm, sub_add_cancel]; ring
private abbrev erlSum (M : ℕ) (u : ℝ) : ℝ := ∑ m ∈ range M, u ^ m / (m.factorial : ℝ)
private abbrev meDenom {N : ℕ} (ME : ℕ) (lamE : ℝ) {n : Fin N} (mE : Fin n.1 → Fin ME) : ℝ :=
  lamE ^ (ME + ∑ i, (mE i).1) * (∏ i, ((mE i).1.factorial : ℝ)) * Gamma (ME : ℝ)
private abbrev mgC {N : ℕ} (ME : ℕ) (lamE : ℝ) (n : Fin N) (mE : Fin n.1 → Fin ME) : ℝ := (-1 : ℝ)
  ^ n.1 * ((N - 1).choose n.1 : ℝ) * (N : ℝ) / meDenom ME lamE mE
private abbrev mdRatio (MD : ℕ) (lamD : ℝ) (t : MDTriple MD) : ℝ := (-1 : ℝ) ^ t.2.2.1 *
  (t.1.1.choose t.2.1.1 : ℝ) * ((t.1.1 - t.2.1.1).choose t.2.2.1 : ℝ) / (lamD ^ t.1.1 *
    (t.1.1.factorial : ℝ))
private abbrev ssKC {N : ℕ} (MD ME : ℕ) (zeta lamD lamE x : ℝ) (k : ℕ) (t : Fin k → MDTriple MD)
    (n : Fin N) (mE : Fin n.1 → Fin ME) : ℝ := zeta ^ k * exp ((k : ℝ) / lamD) * exp (-(k : ℝ) *
  x / lamD) * x ^ ((∑ q, (t q).1.1) - ∑ q, (t q).2.2.1) * (∏ q : Fin k, mdRatio MD lamD (t q)) *
  mgC ME lamE n mE

/-! ### Backhaul-Modulated Destination SNR (`Eq. (8)`) -/
/-- Backhaul-modulated destination SNR `destSNR lamD k ω * backhaulInd k ω`. -/
@[expose] def hatGammaD {K N MD ME : ℕ} (lamD : ℝ) (k : Fin K) (ω : CanonicalCSCGSpace K N MD ME) :
    ℝ := destSNR lamD k ω * backhaulInd k ω
/-- Unfolding identity for `hatGammaD`. -/
theorem hatGammaD_def {K N MD ME : ℕ} (lamD : ℝ) (k : Fin K) (ω : CanonicalCSCGSpace K N MD ME) :
    hatGammaD lamD k ω = destSNR lamD k ω * backhaulInd k ω := rfl
private lemma indepFun_destSNR_backhaulInd {K N MD ME : ℕ} (lamD : ℝ) (zeta : unitInterval)
    (k : Fin K) : IndepFun (@destSNR K N MD ME lamD k) (backhaulInd k) (canonicalCSCGMeasure K N MD
      ME zeta) := by
  let f : (Fin K → Fin MD → ℂ) → ℝ := fun x ↦ lamD * ∑ i, ‖x k i‖ ^ 2
  let g : (Fin K → Fin N → Fin ME → ℂ) × (Fin K → ℝ) → ℝ := fun p ↦ p.2 k
  rw [canonicalCSCGMeasure_def, show @destSNR K N MD ME lamD k = f ∘ Prod.fst from funext fun _ ↦
    destSNR_def .., show @backhaulInd K N MD ME k = g ∘ Prod.snd from funext fun _ ↦
      backhaulInd_def ..]; exact indepFun_prod (by fun_prop) (by fun_prop)
/-- On `CanonicalCSCGSpace`, `hatGammaD lamD k` follows the `0`-atom mixture of `gammaMeasure`. -/
theorem hasLaw_hatGammaD_canonical {K N MD ME : ℕ} (hMD : 1 ≤ MD) {lamD : ℝ} (hlamD : 0 < lamD)
    (zeta : unitInterval) (k : Fin K) : HasLaw (@hatGammaD K N MD ME lamD k) ((gammaMeasure (MD : ℝ)
      lamD⁻¹).atomMixture 0 (unitInterval.symm zeta)) (canonicalCSCGMeasure K N MD ME zeta) :=
  have _ := isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hMD) (inv_pos.mpr hlamD)
  hasLaw_mul_bernoulli_atomMixture (indepFun_destSNR_backhaulInd lamD zeta k)
    (hasLaw_destSNR_canonical hMD hlamD zeta k) (hasLaw_backhaulInd_canonical zeta k)
/-- General CDF on `[0, ∞)` for `X * ind` with `X ~ Gamma(MD, lamD⁻¹)` independent of `ind`. -/
theorem cdf_gamma_bernoulli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X ind : Ω → ℝ}
    {MD : ℕ} (hMD : 1 ≤ MD) {lamD : ℝ} (hlamD : 0 < lamD) {zeta : unitInterval} (hXI : IndepFun X
    ind P) (hX : HasLaw X (gammaMeasure (MD : ℝ) lamD⁻¹) P) (hI : HasLaw ind Ber((1 : ℝ), 0, zeta)
    P) {x : ℝ} (hx : 0 ≤ x) : cdf (P.map fun ω ↦ X ω * ind ω) x = 1 - (zeta : ℝ) * exp (-x / lamD)
    * ∑ m ∈ range MD, (x / lamD) ^ m / (m.factorial : ℝ) := by
  have _ := isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hMD) (inv_pos.mpr hlamD)
  rw [cdf_mul_bernoulli_atomMixture hXI hX hI hx, cdf_gammaMeasure_nat hMD hlamD x,
    erlangCDF_of_nonneg MD lamD hx]; ring
/-- On `CanonicalCSCGSpace`, the CDF of `hatGammaD lamD k` on `[0, ∞)` matches `Eq. (8)`. -/
theorem cdf_hatGammaD_canonical {K N MD ME : ℕ} (hMD : 1 ≤ MD) {lamD : ℝ} (hlamD : 0 < lamD)
    (zeta : unitInterval) (k : Fin K) {x : ℝ} (hx : 0 ≤ x) : cdf ((canonicalCSCGMeasure K N MD ME
    zeta).map (hatGammaD lamD k)) x = 1 - (zeta : ℝ) * exp (-x / lamD) * ∑ m ∈ range MD, (x / lamD)
    ^ m / (m.factorial : ℝ) := cdf_gamma_bernoulli hMD hlamD (indepFun_destSNR_backhaulInd lamD zeta
  k) (hasLaw_destSNR_canonical hMD hlamD zeta k) (hasLaw_backhaulInd_canonical zeta k) hx

/-! ### Closed-Form SS KA Definitions (`Eqs. (11)–(12)`) -/
/-- Auxiliary coefficient `Υ` for the exact SS KA CDF (with repaired `(mE i).1!` denominator). -/
@[expose] def upsilonSSKA (k N MD ME : ℕ) (lamD lamE : ℝ) (n : Fin N) (t : Fin k → MDTriple MD)
    (mE : Fin n.1 → Fin ME) : ℝ := (-1 : ℝ) ^ n.1 * ((N - 1).choose n.1 : ℝ) * (∏ q : Fin k, (-1 :
    ℝ) ^ (t q).2.2.1 * ((t q).1.1.choose (t q).2.1.1 : ℝ) * (((t q).1.1 - (t q).2.1.1).choose
    (t q).2.2.1 : ℝ) * lamD ^ (((t q).2.1.1 : ℤ) - ((t q).1.1 : ℤ)) / ((k : ℝ) ^ (t q).2.1.1 *
    ((t q).1.1.factorial : ℝ))) * (N : ℝ) * exp ((k : ℝ) / lamD) * lamD ^ (ME + ∑ i, (mE i).1) *
    Gamma ((ME + (∑ q, (t q).2.1.1) + ∑ i, (mE i).1 : ℕ) : ℝ) / (((k : ℝ) * lamE) ^ (ME + ∑ i,
    (mE i).1) * (∏ i, ((mE i).1.factorial : ℝ)) * Gamma (ME : ℝ))
/-- Unfolding identity for `upsilonSSKA`. -/
theorem upsilonSSKA_def (k N MD ME : ℕ) (lamD lamE : ℝ) (n : Fin N) (t : Fin k → MDTriple MD)
    (mE : Fin n.1 → Fin ME) : upsilonSSKA k N MD ME lamD lamE n t mE = (-1 : ℝ) ^ n.1 * ((N -
    1).choose n.1 : ℝ) * (∏ q : Fin k, (-1 : ℝ) ^ (t q).2.2.1 * ((t q).1.1.choose (t q).2.1.1 : ℝ) *
    (((t q).1.1 - (t q).2.1.1).choose (t q).2.2.1 : ℝ) * lamD ^ (((t q).2.1.1 : ℤ) - ((t q).1.1 :
    ℤ)) / ((k : ℝ) ^ (t q).2.1.1 * ((t q).1.1.factorial : ℝ))) * (N : ℝ) * exp ((k : ℝ) / lamD) *
    lamD ^ (ME + ∑ i, (mE i).1) * Gamma ((ME + (∑ q, (t q).2.1.1) + ∑ i, (mE i).1 : ℕ) : ℝ) /
    (((k : ℝ) * lamE) ^ (ME + ∑ i, (mE i).1) * (∏ i, ((mE i).1.factorial : ℝ)) * Gamma (ME : ℝ))
    := rfl
/-- Closed-form CDF of the secrecy SNR under the SS scheme in the backhaul KA scenario. -/
@[expose] def ssKAExactCDF (K N MD ME : ℕ) (zeta lamD lamE x : ℝ) : ℝ := 1 - ∑ k ∈ Finset.Icc 1
    K, ∑ n : Fin N, ∑ t : Fin k → MDTriple MD, ∑ mE : Fin n.1 → Fin ME, (-1 : ℝ) ^ (k + 1) *
    (K.choose k : ℝ) * zeta ^ k * upsilonSSKA k N MD ME lamD lamE n t mE * x ^ ((∑ q, (t q).1.1) -
    ∑ q, (t q).2.2.1) * exp (-(k : ℝ) * x / lamD) / (x + ((n.1 : ℝ) + 1) * lamD / ((k : ℝ) *
    lamE)) ^ (ME + (∑ q, (t q).2.1.1) + ∑ i, (mE i).1)
/-- Unfolding identity for `ssKAExactCDF`. -/
theorem ssKAExactCDF_def (K N MD ME : ℕ) (zeta lamD lamE x : ℝ) : ssKAExactCDF K N MD ME zeta
    lamD lamE x = 1 - ∑ k ∈ Finset.Icc 1 K, ∑ n : Fin N, ∑ t : Fin k → MDTriple MD, ∑ mE : Fin n.1
    → Fin ME, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) * zeta ^ k * upsilonSSKA k N MD ME lamD lamE n t
    mE * x ^ ((∑ q, (t q).1.1) - ∑ q, (t q).2.2.1) * exp (-(k : ℝ) * x / lamD) / (x + ((n.1 : ℝ) +
    1) * lamD / ((k : ℝ) * lamE)) ^ (ME + (∑ q, (t q).2.1.1) + ∑ i, (mE i).1) := rfl

/-! ### SS KA Selection, General Ratio CDF, and Exact SOP (`Eqs. (9)–(14)`) -/
/-- Selected transmitter index `k*` under suboptimal selection (SS) in the KA scenario. -/
@[expose] def kStarSSKA {K N MD ME : ℕ} (hK : 1 ≤ K) (lamD : ℝ) (ω : CanonicalCSCGSpace K N MD ME) :
    Fin K := argmaxFin hK (fun k ↦ hatGammaD lamD k ω)
/-- Unfolding identity for `kStarSSKA`. -/
theorem kStarSSKA_def {K N MD ME : ℕ} (hK : 1 ≤ K) (lamD : ℝ) (ω : CanonicalCSCGSpace K N MD ME) :
    kStarSSKA hK lamD ω = argmaxFin hK (fun k ↦ hatGammaD lamD k ω) := rfl
/-- Instantaneous secrecy SNR under suboptimal selection (SS) in the KA scenario. -/
@[expose] def ssKASecrecySNR {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (ω :
    CanonicalCSCGSpace K N MD ME) : ℝ := (1 + hatGammaD lamD (kStarSSKA hK lamD ω) ω) / (1 + eaveSNR
    hN lamE (kStarSSKA hK lamD ω) ω)
/-- Unfolding identity for `ssKASecrecySNR`. -/
theorem ssKASecrecySNR_def {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (ω :
    CanonicalCSCGSpace K N MD ME) : ssKASecrecySNR hK hN lamD lamE ω = (1 + hatGammaD lamD
    (kStarSSKA hK lamD ω) ω) / (1 + eaveSNR hN lamE (kStarSSKA hK lamD ω) ω) := rfl
private lemma measurable_hatGammaD {K N MD ME : ℕ} (lamD : ℝ) (k : Fin K) : Measurable (@hatGammaD
    K N MD ME lamD k) := by rw [show @hatGammaD K N MD ME lamD k = fun ω ↦ (lamD * ∑ i, ‖ω.1 k i‖
  ^ 2) * ω.2.2 k by ext; simp [hatGammaD_def, destSNR_def, backhaulInd_def]]; fun_prop
private lemma measurable_eaveSNR_canonical {K N MD ME : ℕ} (hN : 1 ≤ N) (lamE : ℝ) (k : Fin K) :
    Measurable (@eaveSNR K N MD ME hN lamE k) := by
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩; rw [show @eaveSNR K N MD ME hN lamE k = fun ω ↦ ⨆ n :
    Fin N, lamE * ∑ j, ‖ω.2.1 k n j‖ ^ 2 by ext; simp [eaveSNR_def, eaveLinkSNR_def,
      Finset.sup'_univ_eq_ciSup]]; exact .iSup fun _ ↦ by fun_prop
private lemma measurable_eval_fin {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] [MeasurableSpace β] {idx : Ω → α} (hidx : Measurable idx)
    {f : α → Ω → β} (hf : ∀ a, Measurable (f a)) : Measurable fun ω ↦ f (idx ω) ω := fun s hs ↦ by
  rw [show (fun ω ↦ f (idx ω) ω) ⁻¹' s = ⋃ a, idx ⁻¹' {a} ∩ f a ⁻¹' s by ext; simp]
  exact .iUnion fun a ↦ (hidx (.singleton a)).inter (hf a hs)
private lemma nonneg_ka_ratio {K N MD ME : ℕ} (hN : 1 ≤ N) {lamD lamE : ℝ} (hlamD : 0 ≤ lamD)
    (hlamE : 0 ≤ lamE) (zeta : unitInterval) (idx : CanonicalCSCGSpace K N MD ME → Fin K) : ∀ᵐ ω
    ∂canonicalCSCGMeasure K N MD ME zeta, 0 ≤ (1 + hatGammaD lamD (idx ω) ω) / (1 + eaveSNR hN
    lamE (idx ω) ω) :=
  have hD : ∀ᵐ ω ∂canonicalCSCGMeasure K N MD ME zeta, ∀ k : Fin K, 0 ≤ @hatGammaD K N MD ME lamD
      k ω := ae_all_iff.mpr fun k ↦ (@backhaulInd_ae_zero_or_one K N MD ME zeta k).mono fun ω hω ↦
    by rw [hatGammaD_def]; rcases hω with h0 | h1 <;> simp [*, nonneg_destSNR_canonical hlamD k ω]
  hD.mono fun ω hω ↦ div_nonneg (by linarith [hω (idx ω)]) (add_nonneg zero_le_one <| eaveSNR_def
    (K := K) hN lamE (idx ω) ω ▸ (Finset.le_sup' (f := fun n ↦ eaveLinkSNR lamE (idx ω) n ω)
    (Finset.mem_univ ⟨0, hN⟩)).trans' (by rw [eaveLinkSNR_def]; positivity))
/-- On `CanonicalCSCGSpace`, `ssKASecrecySNR` is nonnegative almost everywhere. -/
theorem nonneg_ssKASecrecySNR {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) {lamD lamE : ℝ} (hlamD : 0
    ≤ lamD) (hlamE : 0 ≤ lamE) (zeta : unitInterval) : ∀ᵐ ω ∂canonicalCSCGMeasure K N MD ME zeta, 0
    ≤ ssKASecrecySNR hK hN lamD lamE ω := (nonneg_ka_ratio hN hlamD hlamE zeta _).mono fun _ ↦ id
/-- On `CanonicalCSCGSpace`, `ssKASecrecySNR` is `AEMeasurable`. -/
theorem aemeasurable_ssKASecrecySNR {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ)
    (zeta : unitInterval) : AEMeasurable (@ssKASecrecySNR K N MD ME hK hN lamD lamE)
      (canonicalCSCGMeasure K N MD ME zeta) :=
  have hk := (measurable_argmaxFin hK).comp (measurable_pi_iff.mpr (measurable_hatGammaD lamD))
  ((measurable_const.add (measurable_eval_fin hk (measurable_hatGammaD lamD))).div
    (measurable_const.add (measurable_eval_fin hk (measurable_eaveSNR_canonical hN
      lamE)))).aemeasurable
private lemma ae_nonneg_of_hasLaw_maxGamma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω
    → ℝ} {ME N : ℕ} {lamE : ℝ} (hY : HasLaw Y (volume.withDensity fun y ↦ ENNReal.ofReal
    (maxGammaPDFReal ME lamE N y)) P) : ∀ᵐ ω ∂P, 0 ≤ Y ω := by
  rw [ae_iff, show {ω | ¬ 0 ≤ Y ω} = Y ⁻¹' Iio (0 : ℝ) by ext; simp,
    ← Measure.map_apply_of_aemeasurable hY.aemeasurable measurableSet_Iio, hY.map_eq,
    withDensity_apply _ measurableSet_Iio, setLIntegral_congr_fun measurableSet_Iio (g := fun _ ↦
    (0 : ℝ≥0∞)) fun y hy ↦ by simp [maxGammaPDFReal_of_neg ME lamE N hy], lintegral_zero]
private lemma integral_Ioi_maxGammaPDFReal {ME N : ℕ} (hME : 1 ≤ ME) (hN : 1 ≤ N) {lamE : ℝ}
    (hlamE : 0 < lamE) : ∫ y in Ioi (0 : ℝ), maxGammaPDFReal ME lamE N y = 1 := by
  rw [← integral_Ici_eq_integral_Ioi, setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
    maxGammaPDFReal_of_neg ME lamE N (not_le.mp hy), integral_maxGammaPDFReal hME hN hlamE]
private lemma maxGammaPDFReal_eq_sum {ME N : ℕ} (hME : 1 ≤ ME) (hN : 1 ≤ N) {lamE : ℝ}
    (hlamE : 0 < lamE) {y : ℝ} (hy : 0 < y) : maxGammaPDFReal ME lamE N y = ∑ n : Fin N, ∑ mE :
    Fin n.1 → Fin ME, mgC ME lamE n mE * (y ^ (ME + ∑ i, (mE i).1 - 1) * exp (-(((n.1 : ℝ) + 1) /
    lamE * y))) := by
  let u := exp (-y / lamE) * erlSum ME (y / lamE)
  have hpow : (1 - u) ^ (N - 1) = ∑ n : Fin N, (-1 : ℝ) ^ n.1 * ((N - 1).choose n.1 : ℝ) * u ^
      n.1 := by
    rw [show (1 - u) ^ (N - 1) = ((-1 : ℝ) * u + 1) ^ (N - 1) by ring, add_pow, Nat.sub_add_cancel
      hN, ← Fin.sum_univ_eq_sum_range _ N]; exact sc fun _ _ ↦ by rw [mul_pow, one_pow]; ring
  have hu (n : Fin N) : u ^ n.1 = exp (-(n.1 : ℝ) * y / lamE) * ∑ mE : Fin n.1 → Fin ME, y ^ (∑ i,
      (mE i).1) / (lamE ^ (∑ i, (mE i).1) * ∏ i, ((mE i).1.factorial : ℝ)) := by
    rw [mul_pow, ← Real.exp_nat_mul, erlSum, ← Fin.sum_univ_eq_sum_range _ ME, pow_sum_fin]
    exact congrArg₂ (· * ·) (congrArg exp (by ring)) (sc fun _ _ ↦ by
      simp_rw [div_pow, prod_div_distrib, prod_pow_eq_pow_sum, div_div])
  rw [maxGammaPDFReal_def, cdf_gammaMeasure_nat hME hlamE y, erlangCDF_of_nonneg ME lamE hy.le,
    hpow, gammaPDFReal_of_nonneg hy.le, Real.rpow_natCast, show y ^ ((ME : ℝ) - 1) = y ^ (ME - 1)
      by rw [← Nat.cast_one, ← Nat.cast_sub hME, Real.rpow_natCast], mul_sum, sum_mul]
  refine sc fun n _ ↦ ?_; rw [hu n]; simp_rw [mul_sum, sum_mul]; refine sc fun mE _ ↦ ?_
  dsimp [mgC, meDenom]; rw [inv_pow, pow_add, show y ^ (ME + ∑ i, (mE i).1 - 1) = y ^ (ME - 1) * y
    ^ (∑ i, (mE i).1) by rw [← pow_add, Nat.sub_add_comm hME], show exp (-(((n.1 : ℝ) + 1) / lamE *
    y)) = exp (-(n.1 : ℝ) * y / lamE) * exp (-y / lamE) by rw [← Real.exp_add]; congr 1; ring,
    show -(lamE⁻¹ * y) = -y / lamE by ring]; ring
private lemma erlangPoly_eq_sum_mdTriple (MD : ℕ) (lamD x y : ℝ) : erlSum MD ((x * (1 + y) - 1) /
    lamD) = ∑ mD : Fin MD, ∑ mu : Fin (mD.1 + 1), ∑ l : Fin (mD.1 - mu.1 + 1), mdRatio MD lamD
    ⟨mD, mu, l⟩ * x ^ (mD.1 - l.1) * y ^ mu.1 := by
  rw [erlSum, ← Fin.sum_univ_eq_sum_range _ MD]; refine sc fun mD _ ↦ ?_; rw [div_pow, div_div,
    show x * (1 + y) - 1 = x * y + (x - 1) by ring, add_pow, ← Fin.sum_univ_eq_sum_range _ (mD.1 +
    1), sum_div]; refine sc fun mu _ ↦ ?_; rw [show x - 1 = (-1 : ℝ) + x by ring, add_pow,
    ← Fin.sum_univ_eq_sum_range _ (mD.1 - mu.1 + 1), mul_pow]; simp_rw [mul_sum, sum_mul, sum_div]
  refine sc fun l _ ↦ ?_; have h1 := Nat.lt_succ_iff.mp mu.2; have h2 := Nat.lt_succ_iff.mp l.2
  rw [show x ^ (mD.1 - l.1) = x ^ mu.1 * x ^ (mD.1 - mu.1 - l.1) from by
    rw [← pow_add]; congr 1; omega]; ring
private lemma ssKAIntegrand_expand {N MD ME : ℕ} (hN : 1 ≤ N) (hME : 1 ≤ ME) (zeta : ℝ)
    {lamD lamE x : ℝ} (hlamE : 0 < lamE) {k : ℕ} {y : ℝ} (hy : 0 < y) : (zeta * exp (-(x * (1 +
    y) - 1) / lamD) * erlSum MD ((x * (1 + y) - 1) / lamD)) ^ k * maxGammaPDFReal ME lamE N y = ∑
    t : Fin k → MDTriple MD, ∑ n : Fin N, ∑ mE : Fin n.1 → Fin ME, ssKC MD ME zeta lamD lamE x k t
    n mE * (y ^ (ME + (∑ q, (t q).2.1.1) + ∑ i, (mE i).1 - 1) * exp (-(((k : ℝ) * x / lamD + ((n.1
    : ℝ) + 1) / lamE) * y))) := by
  have hexp : exp ((k : ℝ) * (-(x * (1 + y) - 1) / lamD)) = exp ((k : ℝ) / lamD) * exp (-(k : ℝ) *
      x / lamD) * exp (-((k : ℝ) * x / lamD * y)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hAk : (zeta * exp (-(x * (1 + y) - 1) / lamD) * erlSum MD ((x * (1 + y) - 1) / lamD)) ^ k =
      ∑ t : Fin k → MDTriple MD, zeta ^ k * exp ((k : ℝ) / lamD) * exp (-(k : ℝ) * x / lamD) * (x
      ^ ((∑ q, (t q).1.1) - ∑ q, (t q).2.2.1) * (∏ q : Fin k, mdRatio MD lamD (t q)) * y ^ (∑ q, (t
      q).2.1.1) * exp (-((k : ℝ) * x / lamD * y))) := by
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, erlangPoly_eq_sum_mdTriple, pow_sum_mdTriple, hexp,
      mul_sum]; refine sc fun t _ ↦ ?_; simp only [prod_mul_distrib, prod_pow_eq_pow_sum]
    have hsub : ∑ q : Fin k, ((t q).1.1 - (t q).2.2.1) = (∑ q, (t q).1.1) - ∑ q, (t q).2.2.1 := by
      refine Nat.eq_sub_of_add_eq ?_; rw [← sum_add_distrib]; exact sc fun q _ ↦
        Nat.sub_add_cancel ((Nat.lt_succ_iff.mp (t q).2.2.2).trans (Nat.sub_le _ _))
    rw [hsub]; ring
  rw [hAk, maxGammaPDFReal_eq_sum hME hN hlamE hy, sum_mul]; simp_rw [mul_sum]
  refine sc fun t _ ↦ sc fun n _ ↦ sc fun mE _ ↦ ?_
  have hy1 : y ^ (ME + (∑ q, (t q).2.1.1) + ∑ i, (mE i).1 - 1) = y ^ (∑ q, (t q).2.1.1) * y ^ (ME
      + ∑ i, (mE i).1 - 1) := by
    rw [← pow_add, ← Nat.add_sub_assoc (hME.trans (Nat.le_add_right _ _))]; congr 2; omega
  have hexp2 : exp (-(((k : ℝ) * x / lamD + ((n.1 : ℝ) + 1) / lamE) * y)) = exp (-((k : ℝ) * x /
      lamD * y)) * exp (-(((n.1 : ℝ) + 1) / lamE * y)) := by rw [← Real.exp_add]; congr 1; ring
  rw [hy1, hexp2]; dsimp [ssKC]; ring
private lemma ssKAExactCDF_eq_integral {K N MD ME : ℕ} (hN : 1 ≤ N) (hME : 1 ≤ ME) (zeta : ℝ)
    {lamD lamE x : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE) (hx : 0 < x) : ∫ y in Ioi (0 : ℝ), (1
    - zeta * exp (-(x * (1 + y) - 1) / lamD) * erlSum MD ((x * (1 + y) - 1) / lamD)) ^ K *
    maxGammaPDFReal ME lamE N y = ssKAExactCDF K N MD ME zeta lamD lamE x := by
  let A : ℝ → ℝ := fun y ↦ zeta * exp (-(x * (1 + y) - 1) / lamD) * erlSum MD ((x * (1 + y) - 1)
    / lamD)
  have h1sub a : (1 - a) ^ K = 1 - ∑ k ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) *
      a ^ k := by
    rw [sub_eq_add_neg, add_comm 1 (-a), add_pow, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot K.succ_pos]; simp only [pow_zero, Nat.sub_zero, one_pow,
      Nat.choose_zero_right, Nat.cast_one, mul_one, zero_add, sub_eq_add_neg, ← sum_neg_distrib,
      show Finset.Ico 1 K.succ = Finset.Icc 1 K by ext; simp]
    exact congrArg (1 + ·) (sc fun _ _ ↦ by rw [neg_eq_neg_one_mul a, mul_pow, pow_succ]; ring)
  have hkpos k (hk : k ∈ Finset.Icc 1 K) : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
  have hs k (hk : k ∈ Finset.Icc 1 K) (t : Fin k → MDTriple MD) := int_sum2_exp
    (c := fun (n : Fin N) _ ↦ (k : ℝ) * x / lamD + ((n.1 : ℝ) + 1) / lamE)
    (fun _ _ ↦ by have := hkpos k hk; positivity)
    (fun _ mE ↦ ME + (∑ q, (t q).2.1.1) + ∑ i, (mE i).1 - 1) (ssKC MD ME zeta lamD lamE x k t)
  have hintA k (hk : k ∈ Finset.Icc 1 K) : IntegrableOn (fun y ↦ A y ^ k * maxGammaPDFReal ME lamE
      N y) (Ioi 0) := IntegrableOn.congr_fun (integrable_finsetSum _ fun t _ ↦ (hs k hk t).1)
    (fun y hy ↦ (ssKAIntegrand_expand hN hME zeta hlamE hy).symm) measurableSet_Ioi
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun y ↦ maxGammaPDFReal ME lamE N y - ∑ k ∈
      Finset.Icc 1 K, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) * (A y ^ k * maxGammaPDFReal ME lamE N
      y)) (fun y _ ↦ by dsimp; rw [h1sub, sub_mul, one_mul, sum_mul]; exact congrArg (_ - ·) (sc
        fun _ _ ↦ mul_assoc _ _ _)),
    integral_sub (integrable_maxGammaPDFReal hME hlamE N).integrableOn (integrable_finsetSum _ fun k
      hk ↦ (hintA k hk).const_mul _), integral_Ioi_maxGammaPDFReal hME hN hlamE,
    integral_finsetSum _ fun k hk ↦ (hintA k hk).const_mul _, ssKAExactCDF_def]
  refine congrArg (1 - ·) (sc fun k hk ↦ ?_)
  rw [integral_const_mul, setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ssKAIntegrand_expand
    hN hME zeta hlamE hy, integral_finsetSum _ fun t _ ↦ (hs k hk t).1, Finset.sum_comm]
  simp_rw [mul_sum]; refine sc fun t _ ↦ ?_; rw [(hs k hk t).2]; simp_rw [mul_sum]
  refine sc fun n _ ↦ sc fun mE _ ↦ ?_; have := hkpos k hk; let mS := ∑ i, (mE i).1
  have hlamP : (∏ q : Fin k, mdRatio MD lamD (t q)) / ((k : ℝ) / lamD) ^ (∑ q, (t q).2.1.1) = ∏ q
      : Fin k, (-1 : ℝ) ^ (t q).2.2.1 * ((t q).1.1.choose (t q).2.1.1 : ℝ) * (((t q).1.1 - (t
      q).2.1.1).choose (t q).2.2.1 : ℝ) * lamD ^ (((t q).2.1.1 : ℤ) - ((t q).1.1 : ℤ)) / ((k : ℝ)
      ^ (t q).2.1.1 * ((t q).1.1.factorial : ℝ)) := by
    rw [div_eq_mul_inv, ← inv_pow, inv_div, ← prod_pow_eq_pow_sum _ _ (lamD / k),
      ← prod_mul_distrib]
    exact prod_congr rfl fun q _ ↦ by
      rw [div_pow, zpow_sub₀ hlamD.ne', zpow_natCast, zpow_natCast]; field_simp
  rw [intExp_gamma (by positivity : 0 < (k : ℝ) * x / lamD + ((n.1 : ℝ) + 1) / lamE) (by omega),
    show (k : ℝ) * x / lamD + ((n.1 : ℝ) + 1) / lamE = ((k : ℝ) / lamD) * (x + ((n.1 : ℝ) + 1) *
      lamD / ((k : ℝ) * lamE)) by field_simp, mul_pow, div_pow, upsilonSSKA_def,
    show (k : ℝ) ^ (ME + (∑ q, (t q).2.1.1) + mS) / lamD ^ (ME + (∑ q, (t q).2.1.1) + mS) =
      (k : ℝ) ^ (ME + mS) / lamD ^ (ME + mS) * ((k : ℝ) / lamD) ^ (∑ q, (t q).2.1.1) by
        rw [add_right_comm ME _ mS, pow_add, pow_add, div_pow]; ring]
  dsimp [mS, ssKC, mgC, meDenom]; rw [← hlamP, mul_pow]
  field_simp [(Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hME)).ne', mEf_ne mE]
private lemma integral_cdf_atomMixture_pow_eq_ssKA {K N MD ME : ℕ} (hN : 1 ≤ N) (hMD : 1 ≤ MD)
    (hME : 1 ≤ ME) (zeta : unitInterval) {lamD lamE x : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE)
    (hx : 1 ≤ x) : ∫ y in Ioi (0 : ℝ), cdf ((gammaMeasure (MD : ℝ) lamD⁻¹).atomMixture 0
    (unitInterval.symm zeta)) (x * (1 + y) - 1) ^ K * maxGammaPDFReal ME lamE N y = ssKAExactCDF K
    N MD ME zeta lamD lamE x := by
  have _ := isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hMD) (inv_pos.mpr hlamD)
  refine (setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_).trans
    (ssKAExactCDF_eq_integral hN hME (zeta : ℝ) hlamD hlamE (zero_lt_one.trans_le hx))
  have hz : 0 ≤ x * (1 + y) - 1 := by nlinarith
  rw [Measure.cdf_atomMixture, cdf_gammaMeasure_nat hMD hlamD, erlangCDF_of_nonneg MD lamD hz]
  simp only [unitInterval.coe_symm_eq, hz, ↓reduceIte, mul_one, sub_sub_cancel]; dsimp [erlSum]
  congr 2; ring
/-- General `(Ω, P)` closed-form CDF of `(1 + γD k*) / (1 + γE k*)` under SS selection. -/
theorem cdf_ss_ratio_eq_closed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD)
    (hME : 1 ≤ ME) {zeta : unitInterval} {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE)
    {γD γE : Fin K → Ω → ℝ} (hindD : iIndepFun γD P) (hlawD : ∀ k, HasLaw (γD k) ((gammaMeasure
      (MD : ℝ) lamD⁻¹).atomMixture 0 (unitInterval.symm zeta)) P) (hlawE : ∀ k, HasLaw (γE k)
      (volume.withDensity fun y ↦ ENNReal.ofReal (maxGammaPDFReal ME lamE N y)) P) (hindDE :
      IndepFun (fun ω k ↦ γD k ω) (fun ω k ↦ γE k ω) P) {x : ℝ} (hx : 1 ≤ x) : cdf (P.map fun ω ↦
    (1 + γD (argmaxFin hK fun k ↦ γD k ω) ω) / (1 + γE (argmaxFin hK fun k ↦ γD k ω) ω)) x =
    ssKAExactCDF K N MD ME zeta lamD lamE x := by
  let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  let X : Ω → ℝ := fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ γD k ω)
  have _ := isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hMD) (inv_pos.mpr hlamD)
  have _ := isProbabilityMeasure_withDensity_maxGammaPDFReal hME hN hlamE
  have hmD : ∀ k, AEMeasurable (γD k) P := fun k ↦ (hlawD k).aemeasurable
  have hX : AEMeasurable X P := by simp_rw [X, Finset.sup'_univ_eq_ciSup]; exact .iSup hmD
  have hY := hasLaw_eval_argmax_of_indepFun hmD hlawE hindDE (measurable_argmaxFin hK)
  rw [show (fun ω ↦ (1 + γD (argmaxFin hK fun k ↦ γD k ω) ω) / (1 + γE (argmaxFin hK fun k ↦ γD k
      ω) ω)) = fun ω ↦ (1 + X ω) / (1 + γE (argmaxFin hK fun k ↦ γD k ω) ω) from funext fun ω ↦ by
        dsimp [X]; rw [argmaxFin_spec hK (fun k ↦ γD k ω)], cdf_one_add_div_one_add
      (indepFun_eval_argmax_of_indepFun hK hmD hlawE hindDE (measurable_argmaxFin hK)).2 hX hY
      (ae_nonneg_of_hasLaw_maxGamma hY) (maxGammaPDFReal_nonneg hME hlamE N)
      (measurable_maxGammaPDFReal ME lamE N).aemeasurable x, ← integral_cdf_atomMixture_pow_eq_ssKA
      hN hMD hME zeta hlamD hlamE hx]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
    rw [cdf_max_iid hindD hlawD, Fintype.card_fin]
private lemma indepFun_hatGammaD_eaveSNR_canonical {K N MD ME : ℕ} (hN : 1 ≤ N) (lamD lamE : ℝ)
    (zeta : unitInterval) : IndepFun (fun (ω : CanonicalCSCGSpace K N MD ME) k ↦ hatGammaD lamD k ω)
    (fun ω k ↦ eaveSNR hN lamE k ω) (canonicalCSCGMeasure K N MD ME zeta) :=
  (@indepFun_dest_backhaul_eave_canonical K N MD ME hN lamD lamE zeta).comp
    (by fun_prop : Measurable fun (f : Fin K → ℝ × ℝ) k ↦ (f k).1 * (f k).2) measurable_id
/-- On `CanonicalCSCGSpace`, the CDF of `ssKASecrecySNR` for `1 ≤ x` equals `ssKAExactCDF`. -/
theorem cdf_ssKASecrecySNR_eq {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD)
    (hME : 1 ≤ ME) (zeta : unitInterval) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE)
    {x : ℝ} (hx : 1 ≤ x) : cdf ((canonicalCSCGMeasure K N MD ME zeta).map (ssKASecrecySNR hK hN
    lamD lamE)) x = ssKAExactCDF K N MD ME zeta lamD lamE x := cdf_ss_ratio_eq_closed hK hN hMD hME
  hlamD hlamE ((@iIndepFun_snr_triple_canonical K N MD ME hN lamD lamE zeta).comp (fun _ p ↦ p.1 *
  p.2.2) fun _ ↦ by fun_prop) (hasLaw_hatGammaD_canonical hMD hlamD zeta) (hasLaw_eaveSNR_canonical
  hN hME hlamE zeta) (indepFun_hatGammaD_eaveSNR_canonical hN lamD lamE zeta) hx
/-- Exact closed-form SOP of the SS scheme in the backhaul KA scenario for `0 ≤ Rth`. -/
theorem sop_ssKA_eq {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤ ME)
    (zeta : unitInterval) {lamD lamE Rth : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE) (hRth : 0 ≤
    Rth) : sop (canonicalCSCGMeasure K N MD ME zeta) (ssKASecrecySNR hK hN lamD lamE) Rth =
    ssKAExactCDF K N MD ME zeta lamD lamE ((2 : ℝ) ^ Rth) := (sop_eq_cdf (nonneg_ssKASecrecySNR hK
  hN hlamD.le hlamE.le zeta) (aemeasurable_ssKASecrecySNR hK hN lamD lamE zeta) hRth).trans
  (cdf_ssKASecrecySNR_eq hK hN hMD hME zeta hlamD hlamE (Real.one_le_rpow one_le_two hRth))

/-! ### Asymptotic SOP and Diversity Order of the SS KA Scheme (`Eqs. (15)–(18)`) -/
/-- Exact decomposition separating the `(1 - zeta)` saturation floor from the Erlang tail. -/
theorem erlangMixture_eq_one_sub_add_tail (MD : ℕ) (zeta lamD x : ℝ) : 1 - zeta * exp (-x / lamD) *
    ∑ m ∈ range MD, (x / lamD) ^ m / (m.factorial : ℝ) = (1 - zeta) + zeta * (1 - exp (-x / lamD)
    * ∑ m ∈ range MD, (x / lamD) ^ m / (m.factorial : ℝ)) := by ring
private lemma meas_erlMix (MD : ℕ) (c : ℝ) {z : ℝ → ℝ} (hz : Measurable z) (lamD : ℝ) :
    Measurable fun y ↦ 1 - c * exp (-(z y / lamD)) * erlSum MD (z y / lamD) :=
  measurable_const.sub ((measurable_const.mul (Real.measurable_exp.comp (hz.div_const _).neg)).mul
    (Finset.measurable_sum _ fun m _ ↦ ((hz.div_const _).pow_const m).div_const _))
private lemma tendsto_ssKA_sop_dct {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD)
    (hME : 1 ≤ ME) (zeta : unitInterval) {lamE Rth : ℝ} (hlamE : 0 < lamE) (hRth : 0 ≤ Rth)
    {s : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {bound lim : ℝ → ℝ} (hm : ∀ᶠ l in atTop, Measurable (g l))
    (hb : ∀ᶠ l in atTop, ∀ y > 0, ‖g l y‖ ≤ bound y) (hib : IntegrableOn (fun y ↦ bound y *
    maxGammaPDFReal ME lamE N y) (Ioi 0)) (hl : ∀ y > 0, Tendsto (fun l ↦ g l y) atTop (𝓝 (lim y)))
    (hc : ∀ᶠ l in atTop, ∀ y > 0, s l * (1 - (zeta : ℝ) * exp (-(((2 : ℝ) ^ Rth * (1 + y) - 1)
    / l)) * erlSum MD (((2 : ℝ) ^ Rth * (1 + y) - 1) / l)) ^ K = g l y) : Tendsto (fun l ↦ s l *
    sop (canonicalCSCGMeasure K N MD ME zeta) (ssKASecrecySNR hK hN l lamE) Rth) atTop (𝓝 (∫ y in
    Ioi (0 : ℝ), lim y * maxGammaPDFReal ME lamE N y)) :=
  (tendsto_integral_filter_of_dominated_convergence (F := fun l y ↦ g l y * maxGammaPDFReal ME
      lamE N y) (fun y ↦ bound y * maxGammaPDFReal ME lamE N y) (hm.mono fun _ h ↦ (h.mul
      (measurable_maxGammaPDFReal ME lamE N)).aestronglyMeasurable) (hb.mono fun _ h ↦
      (ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ by
        rw [norm_mul, Real.norm_of_nonneg (maxGammaPDFReal_nonneg hME hlamE N y)]
        exact mul_le_mul_of_nonneg_right (h y hy) (maxGammaPDFReal_nonneg hME hlamE N y)) hib
      ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ (hl y hy).mul_const _)).congr'
    ((ev0 fun l hl0 ↦ (sop_ssKA_eq hK hN hMD hME zeta hl0 hlamE hRth).trans
      (ssKAExactCDF_eq_integral hN hME (zeta : ℝ) hl0 hlamE (by positivity)).symm).mp
      (hc.mono fun l hcl hS ↦ by
        simp only [hS, ← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun y
          hy ↦ by rw [← hcl y hy, neg_div, mul_assoc]))
private lemma tendsto_pow_erlTail {MD : ℕ} (hMD : 1 ≤ MD) {u : ℝ} (hu : 0 ≤ u) : Tendsto (fun l ↦ l
    ^ MD * (1 - exp (-(u / l)) * erlSum MD (u / l))) atTop (𝓝 (u ^ MD / (MD.factorial : ℝ))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
    simpa using (tendsto_const_nhds (x := u ^ MD / (MD.factorial : ℝ))).sub
      (tendsto_inv_atTop_zero.const_mul (u ^ (MD + 1) / (((MD - 1).factorial : ℝ) * (MD + 1)))))
    tendsto_const_nhds (ev0 fun l hl ↦ (mul_le_mul_of_nonneg_left (erlangTail_lower_bound hMD
      (div_nonneg hu hl.le)) (pow_nonneg hl.le MD)).trans_eq' (by
      rw [div_pow, div_pow, pow_succ u, pow_succ l]; field_simp)) (ev0 fun l hl ↦
    (mul_le_mul_of_nonneg_left (erlangTail_upper_bound hMD (div_nonneg hu hl.le)) (pow_nonneg hl.le
      MD)).trans_eq (by rw [div_pow]; field_simp))
private lemma tendsto_erlTail {MD : ℕ} (hMD : 1 ≤ MD) {u : ℝ} (hu : 0 ≤ u) : Tendsto (fun l ↦ 1 -
    exp (-(u / l)) * erlSum MD (u / l)) atTop (𝓝 0) := by
  simpa [zero_pow (Nat.ne_of_gt hMD)] using ((tendsto_inv_atTop_zero.pow MD).mul
    (tendsto_pow_erlTail hMD hu)).congr' (ev0 fun _ h ↦ by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ h.ne', one_pow, one_mul])
/-- High-SNR asymptotic SOP limit `(1 - zeta) ^ K` for the SS KA scheme (`lamD → ∞`). -/
theorem tendsto_sop_ssKA_atTop {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD)
    (hME : 1 ≤ ME) (zeta : unitInterval) {lamE Rth : ℝ} (hlamE : 0 < lamE) (hRth : 0 ≤ Rth) :
    Tendsto (fun lamD ↦ sop (canonicalCSCGMeasure K N MD ME zeta) (ssKASecrecySNR hK hN lamD lamE)
      Rth) atTop (𝓝 ((1 - (zeta : ℝ)) ^ K)) := by
  let rho : ℝ := (2 : ℝ) ^ Rth; have hrho : 1 ≤ rho := Real.one_le_rpow one_le_two hRth
  let z : ℝ → ℝ := fun y ↦ rho * (1 + y) - 1; have hz y (hy : 0 < y) : 0 ≤ z y := by
    dsimp [z]; nlinarith
  simpa [integral_const_mul, integral_Ioi_maxGammaPDFReal hME hN hlamE] using
    tendsto_ssKA_sop_dct hK hN hMD hME zeta hlamE hRth (s := fun _ ↦ 1) (g := fun lamD y ↦ (1 -
      (zeta : ℝ) * exp (-(z y / lamD)) * erlSum MD (z y / lamD)) ^ K) (bound := fun _ ↦ 1)
      (lim := fun _ ↦ (1 - (zeta : ℝ)) ^ K) (Eventually.of_forall fun lamD ↦ (meas_erlMix MD
        (zeta : ℝ) (by fun_prop) lamD).pow_const K) (ev0 fun lamD hlamD y hy ↦ by
        have hzy := hz y hy; have hT := erlangTail_nonneg hMD (div_nonneg hzy hlamD.le)
        have hU : 0 ≤ exp (-(z y / lamD)) * erlSum MD (z y / lamD) := by positivity
        have hmix : 1 - (zeta : ℝ) * exp (-(z y / lamD)) * erlSum MD (z y / lamD) ∈ Icc (0 : ℝ) 1
            := ⟨by nlinarith [zeta.2.1, zeta.2.2], by nlinarith [zeta.2.1, zeta.2.2]⟩
        rw [Real.norm_of_nonneg (pow_nonneg hmix.1 K)]; exact pow_le_one₀ hmix.1 hmix.2)
      ((integrable_maxGammaPDFReal hME hlamE N).integrableOn.const_mul 1) (fun y hy ↦ by
        simp_rw [← neg_div, erlangMixture_eq_one_sub_add_tail, neg_div]
        simpa using ((tendsto_const_nhds (x := 1 - (zeta : ℝ))).add ((tendsto_erlTail hMD (hz y
          hy)).const_mul _)).pow K) (Eventually.of_forall fun _ _ _ ↦ by dsimp [z, rho]; simp)
/-- Leading asymptotic coefficient of `lamD ^ (K * MD) * P_out` for SS KA with `zeta = 1`. -/
@[expose] def ssKAPerfectAsympConst (K N MD ME : ℕ) (lamE rho : ℝ) : ℝ := ∑ mu ∈ range (K * MD +
    1), ∑ n : Fin N, ∑ mE : Fin n.1 → Fin ME, (-1 : ℝ) ^ n.1 * ((K * MD).choose mu : ℝ) * ((N -
    1).choose n.1 : ℝ) * (N : ℝ) * lamE ^ mu * rho ^ mu * (rho - 1) ^ (K * MD - mu) * Gamma ((ME +
    mu + ∑ i, (mE i).1 : ℕ) : ℝ) / ((MD.factorial : ℝ) ^ K * (∏ i, ((mE i).1.factorial : ℝ)) *
    Gamma (ME : ℝ) * ((n.1 : ℝ) + 1) ^ (ME + mu + ∑ i, (mE i).1))
/-- Unfolding identity for `ssKAPerfectAsympConst`. -/
theorem ssKAPerfectAsympConst_def (K N MD ME : ℕ) (lamE rho : ℝ) : ssKAPerfectAsympConst K N MD ME
    lamE rho = ∑ mu ∈ range (K * MD + 1), ∑ n : Fin N, ∑ mE : Fin n.1 → Fin ME, (-1 : ℝ) ^ n.1 *
    ((K * MD).choose mu : ℝ) * ((N - 1).choose n.1 : ℝ) * (N : ℝ) * lamE ^ mu * rho ^ mu * (rho -
    1) ^ (K * MD - mu) * Gamma ((ME + mu + ∑ i, (mE i).1 : ℕ) : ℝ) / ((MD.factorial : ℝ) ^ K * (∏
    i, ((mE i).1.factorial : ℝ)) * Gamma (ME : ℝ) * ((n.1 : ℝ) + 1) ^ (ME + mu + ∑ i, (mE i).1)) :=
  rfl
private lemma ssKAPerfectAsympConst_integral {K N MD ME : ℕ} (hN : 1 ≤ N) (hME : 1 ≤ ME)
    {lamE : ℝ} (hlamE : 0 < lamE) (rho : ℝ) : IntegrableOn (fun y ↦ ((rho * (1 + y) - 1) ^ (K *
    MD) / (MD.factorial : ℝ) ^ K) * maxGammaPDFReal ME lamE N y) (Ioi 0) ∧ ssKAPerfectAsympConst K
    N MD ME lamE rho = ∫ y in Ioi (0 : ℝ), ((rho * (1 + y) - 1) ^ (K * MD) / (MD.factorial : ℝ) ^
    K) * maxGammaPDFReal ME lamE N y := by
  let coeff (mu : ℕ) (n : Fin N) (mE : Fin n.1 → Fin ME) : ℝ := (-1 : ℝ) ^ n.1 * ((K * MD).choose
    mu : ℝ) * ((N - 1).choose n.1 : ℝ) * (N : ℝ) * rho ^ mu * (rho - 1) ^ (K * MD - mu) /
    ((MD.factorial : ℝ) ^ K * meDenom ME lamE mE)
  have hcongr : EqOn (fun y ↦ ((rho * (1 + y) - 1) ^ (K * MD) / (MD.factorial : ℝ) ^ K) *
      maxGammaPDFReal ME lamE N y) (fun y ↦ ∑ mu ∈ range (K * MD + 1), ∑ n : Fin N, ∑ mE : Fin n.1
      → Fin ME, coeff mu n mE * (y ^ (ME + mu + ∑ i, (mE i).1 - 1) * exp (-(((n.1 : ℝ) + 1) / lamE
      * y)))) (Ioi 0) := fun y hy ↦ by
    dsimp; rw [show rho * (1 + y) - 1 = rho * y + (rho - 1) by ring, add_pow, sum_div, sum_mul]
    refine sc fun mu _ ↦ ?_; rw [maxGammaPDFReal_eq_sum hME hN hlamE hy]; simp_rw [mul_sum]
    refine sc fun n _ ↦ sc fun mE _ ↦ ?_
    rw [mul_pow, (show y ^ (ME + mu + ∑ i, (mE i).1 - 1) = y ^ mu * y ^ (ME + ∑ i, (mE i).1 - 1)
      by rw [← pow_add, ← Nat.add_sub_assoc (by omega : 1 ≤ ME + ∑ i, (mE i).1)]; congr 1; omega)]
    dsimp [coeff, mgC]; ring
  have hs (mu : ℕ) := int_sum2_exp (c := fun (n : Fin N) _ ↦ ((n.1 : ℝ) + 1) / lamE)
    (fun _ _ ↦ by positivity) (fun _ mE ↦ ME + mu + ∑ i, (mE i).1 - 1) (coeff mu)
  refine ⟨IntegrableOn.congr_fun (integrable_finsetSum _ fun mu _ ↦ (hs mu).1) hcongr.symm
    measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_finsetSum _ fun mu _ ↦ (hs mu).1,
    ssKAPerfectAsympConst_def]; refine sc fun mu _ ↦ ?_; rw [(hs mu).2]
  refine sc fun n _ ↦ sc fun mE _ ↦ ?_; rw [intExp_gamma (by positivity : 0 < ((n.1 : ℝ) + 1) /
    lamE) (by omega), div_pow, show lamE ^ (ME + mu + ∑ i, (mE i).1) = lamE ^ (ME + ∑ i, (mE
    i).1) * lamE ^ mu by rw [add_right_comm ME mu _, pow_add]]
  dsimp [coeff, meDenom]; field_simp [(Real.Gamma_pos_of_pos (by positivity)).ne', mEf_ne mE]
/-- Strict positivity of `ssKAPerfectAsympConst` for `1 ≤ N, ME`, `0 < lamE`, and `1 ≤ rho`. -/
theorem ssKAPerfectAsympConst_pos {K N MD ME : ℕ} (hN : 1 ≤ N) (hME : 1 ≤ ME) {lamE rho : ℝ}
    (hlamE : 0 < lamE) (hrho : 1 ≤ rho) : 0 < ssKAPerfectAsympConst K N MD ME lamE rho := by
  have ⟨hi, heq⟩ := ssKAPerfectAsympConst_integral (K := K) (MD := MD) hN hME hlamE rho
  have hMEp : (0 : ℝ) < ME := Nat.cast_pos.mpr hME
  have hf : ∀ y ∈ Ioi (0 : ℝ), 0 < ((rho * (1 + y) - 1) ^ (K * MD) / (MD.factorial : ℝ) ^ K) *
      maxGammaPDFReal ME lamE N y := fun y (hy : 0 < y) ↦ by
    have hcdf := (cdf_gammaMeasure_eq hMEp (inv_pos.mpr hlamE) y).symm ▸
      TauCeti.regularizedGamma_pos hMEp (by positivity : 0 < lamE⁻¹ * y)
    rw [maxGammaPDFReal_def]; exact mul_pos (div_pos (pow_pos (by nlinarith) _) (by positivity))
      (mul_pos (mul_pos (Nat.cast_pos.mpr hN) (pow_pos hcdf _))
        (gammaPDFReal_pos hMEp (inv_pos.mpr hlamE) hy))
  rw [heq, setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioi).mono fun y
    hy ↦ (hf y hy).le) hi, Set.inter_eq_right.mpr fun y hy ↦ (hf y hy).ne']; simp
/-- High-SNR perfect-backhaul (`zeta = 1`) asymptotic scaling of the SS KA SOP (`Eq. (17)`). -/
theorem tendsto_scaled_sop_ssKA_perfect {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N)
    (hMD : 1 ≤ MD) (hME : 1 ≤ ME) {lamE Rth : ℝ} (hlamE : 0 < lamE) (hRth : 0 ≤ Rth) : Tendsto
    (fun lamD ↦ lamD ^ (K * MD) * sop (canonicalCSCGMeasure K N MD ME 1) (ssKASecrecySNR hK hN lamD
      lamE) Rth) atTop (𝓝 (ssKAPerfectAsympConst K N MD ME lamE ((2 : ℝ) ^ Rth))) := by
  let rho : ℝ := (2 : ℝ) ^ Rth; have hrho : 1 ≤ rho := Real.one_le_rpow one_le_two hRth
  let z : ℝ → ℝ := fun y ↦ rho * (1 + y) - 1; let b : ℝ → ℝ := fun y ↦ (z y) ^ (K * MD) /
    (MD.factorial : ℝ) ^ K; have hz y (hy : 0 < y) : 0 ≤ z y := by dsimp [z]; nlinarith
  exact (ssKAPerfectAsympConst_integral hN hME hlamE rho).2 ▸ tendsto_ssKA_sop_dct hK hN hMD hME 1
    hlamE hRth (s := (· ^ (K * MD))) (g := fun lamD y ↦ (lamD ^ MD * (1 - exp (-(z y / lamD)) *
      erlSum MD (z y / lamD))) ^ K) (bound := b) (lim := b) (Eventually.of_forall fun lamD ↦ by
      simpa only [one_mul] using ((meas_erlMix MD 1 (by fun_prop : Measurable z) lamD).const_mul
        (lamD ^ MD)).pow_const K) (ev0 fun lamD hlamD y hy ↦ by
      have hT0 := mul_nonneg (pow_nonneg hlamD.le MD) (erlangTail_nonneg hMD (div_nonneg (hz y hy)
        hlamD.le))
      have hT1 : lamD ^ MD * (1 - exp (-(z y / lamD)) * erlSum MD (z y / lamD)) ≤ (z y) ^ MD /
          (MD.factorial : ℝ) := (mul_le_mul_of_nonneg_left (erlangTail_upper_bound hMD (div_nonneg
          (hz y hy) hlamD.le)) (pow_nonneg hlamD.le _)).trans_eq (by rw [div_pow]; field_simp)
      rw [Real.norm_of_nonneg (pow_nonneg hT0 K)]; exact (pow_le_pow_left₀ hT0 hT1 K).trans_eq (by
        dsimp [b]; rw [div_pow, ← pow_mul, mul_comm])) (ssKAPerfectAsympConst_integral hN hME hlamE
    rho).1 (fun y hy ↦ by simpa [b, div_pow, ← pow_mul, mul_comm MD K] using
      (tendsto_pow_erlTail hMD (hz y hy)).pow K) (Eventually.of_forall fun l y _ ↦ by
        dsimp [z, rho]; rw [one_mul, mul_comm K MD, pow_mul, ← mul_pow])
private lemma tendsto_neg_log_div_log_of_tendsto_pow_mul {p : ℝ → ℝ} {d : ℕ} {C : ℝ} (hC : 0 < C)
    (hp : Tendsto (fun lamD ↦ lamD ^ d * p lamD) atTop (𝓝 C)) : Tendsto (fun lamD ↦ -(log (p
    lamD) / log lamD)) atTop (𝓝 (d : ℝ)) := by
  simpa using ((tendsto_const_nhds (x := (d : ℝ))).sub (((Real.continuousAt_log
      hC.ne').tendsto.comp hp).div_atTop Real.tendsto_log_atTop)).congr' (by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hp.eventually (Ioi_mem_nhds hC)] with l hl hp
    have hl0 : 0 < l := zero_lt_one.trans hl; dsimp only [Function.comp_def]
    rw [Real.log_mul (pow_pos hl0 d).ne' ((mul_pos_iff_of_pos_left (pow_pos hl0 d)).mp hp).ne',
      Real.log_pow, add_div, mul_div_cancel_right₀ _ (Real.log_pos hl).ne']; ring)
/-- Secrecy diversity order of the SS KA scheme under perfect backhaul (`zeta = 1`) is `K * MD`. -/
theorem tendsto_secrecyDiversityOrder_ssKA {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD)
    (hME : 1 ≤ ME) {lamE Rth : ℝ} (hlamE : 0 < lamE) (hRth : 0 ≤ Rth) : Tendsto (fun lamD ↦ -(log
    (sop (canonicalCSCGMeasure K N MD ME 1) (ssKASecrecySNR hK hN lamD lamE) Rth) / log lamD))
    atTop (𝓝 ((K * MD : ℕ) : ℝ)) := tendsto_neg_log_div_log_of_tendsto_pow_mul
  (ssKAPerfectAsympConst_pos hN hME hlamE (Real.one_le_rpow one_le_two hRth))
  (tendsto_scaled_sop_ssKA_perfect hK hN hMD hME hlamE hRth)

/-! ### OS KA Selection, Exact CDF, Asymptotics, and Diversity Order (`Eqs. (19)–(22)`) -/
/-- Selected transmitter index `k*` under optimal selection (OS) in the KA scenario. -/
@[expose] def kStarOSKA {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ)
    (ω : CanonicalCSCGSpace K N MD ME) : Fin K := argmaxFin hK (fun k ↦ (1 + hatGammaD lamD k ω) /
  (1 + eaveSNR hN lamE k ω))
/-- Unfolding identity for `kStarOSKA`. -/
theorem kStarOSKA_def {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ)
    (ω : CanonicalCSCGSpace K N MD ME) : kStarOSKA hK hN lamD lamE ω = argmaxFin hK (fun k ↦ (1 +
    hatGammaD lamD k ω) / (1 + eaveSNR hN lamE k ω)) := rfl
/-- Instantaneous secrecy SNR under optimal selection (OS) in the KA scenario. -/
@[expose] def osKASecrecySNR {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ)
    (ω : CanonicalCSCGSpace K N MD ME) : ℝ := (1 + hatGammaD lamD (kStarOSKA hK hN lamD lamE ω) ω)
    / (1 + eaveSNR hN lamE (kStarOSKA hK hN lamD lamE ω) ω)
/-- Unfolding identity for `osKASecrecySNR`. -/
theorem osKASecrecySNR_def {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ)
    (ω : CanonicalCSCGSpace K N MD ME) : osKASecrecySNR hK hN lamD lamE ω = (1 + hatGammaD lamD
    (kStarOSKA hK hN lamD lamE ω) ω) / (1 + eaveSNR hN lamE (kStarOSKA hK hN lamD lamE ω) ω) := rfl
/-- Pointwise supremum characterization of `osKASecrecySNR`. -/
theorem osKASecrecySNR_eq_sup' {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ)
    (ω : CanonicalCSCGSpace K N MD ME) : osKASecrecySNR hK hN lamD lamE ω = Finset.univ.sup'
      ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun k ↦ (1 + hatGammaD lamD k ω) / (1 + eaveSNR hN lamE k ω))
    := osKASecrecySNR_def .. ▸ kStarOSKA_def .. ▸ argmaxFin_spec hK (fun k ↦ (1 + hatGammaD lamD k
  ω) / (1 + eaveSNR hN lamE k ω))
/-- On `CanonicalCSCGSpace`, `osKASecrecySNR` is nonnegative almost everywhere. -/
theorem nonneg_osKASecrecySNR {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) {lamD lamE : ℝ} (hlamD : 0
    ≤ lamD) (hlamE : 0 ≤ lamE) (zeta : unitInterval) : ∀ᵐ ω ∂canonicalCSCGMeasure K N MD ME zeta, 0
    ≤ osKASecrecySNR hK hN lamD lamE ω := (nonneg_ka_ratio hN hlamD hlamE zeta _).mono fun _ ↦ id
/-- On `CanonicalCSCGSpace`, `osKASecrecySNR` is `AEMeasurable`. -/
theorem aemeasurable_osKASecrecySNR {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ)
    (zeta : unitInterval) : AEMeasurable (@osKASecrecySNR K N MD ME hK hN lamD lamE)
      (canonicalCSCGMeasure K N MD ME zeta) := by
  let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  rw [funext fun ω ↦ (osKASecrecySNR_eq_sup' hK hN lamD lamE ω).trans (Finset.sup'_univ_eq_ciSup _)]
  exact .iSup fun k ↦ ((measurable_const.add (measurable_hatGammaD lamD k)).div
    (measurable_const.add (measurable_eaveSNR_canonical hN lamE k))).aemeasurable
/-- Inner bracket for a single transmitter in the exact closed-form CDF of the OS KA scheme
(`Eq. (21)`). -/
@[expose] def osKACDFInner (N MD ME : ℕ) (zeta lamD lamE x : ℝ) : ℝ := 1 - ∑ mD : Fin MD, ∑ mu :
    Fin (mD.1 + 1), ∑ l : Fin (mD.1 - mu.1 + 1), ∑ n : Fin N, ∑ mE : Fin n.1 → Fin ME, (-1 : ℝ) ^
    (n.1 + l.1) * (mD.1.choose mu.1 : ℝ) * ((mD.1 - mu.1).choose l.1 : ℝ) * ((N - 1).choose n.1 :
    ℝ) * zeta * (N : ℝ) * lamD ^ ((ME + mu.1 + ∑ i, (mE i).1 : ℤ) - (mD.1 : ℤ)) * Gamma ((ME +
    mu.1 + ∑ i, (mE i).1 : ℕ) : ℝ) * x ^ (mD.1 - l.1) * exp (-(x - 1) / lamD) / (lamE ^ (ME + ∑
    i, (mE i).1) * Gamma (ME : ℝ) * (mD.1.factorial : ℝ) * (∏ i, ((mE i).1.factorial : ℝ)) * (x +
    ((n.1 : ℝ) + 1) * lamD / lamE) ^ (ME + mu.1 + ∑ i, (mE i).1))
/-- Unfolding identity for `osKACDFInner`. -/
theorem osKACDFInner_def (N MD ME : ℕ) (zeta lamD lamE x : ℝ) : osKACDFInner N MD ME zeta lamD lamE
    x = 1 - ∑ mD : Fin MD, ∑ mu : Fin (mD.1 + 1), ∑ l : Fin (mD.1 - mu.1 + 1), ∑ n : Fin N,
    ∑ mE : Fin n.1 → Fin ME, (-1 : ℝ) ^ (n.1 + l.1) * (mD.1.choose mu.1 : ℝ) * ((mD.1 -
    mu.1).choose l.1 : ℝ) * ((N - 1).choose n.1 : ℝ) * zeta * (N : ℝ) * lamD ^ ((ME + mu.1 + ∑ i,
    (mE i).1 : ℤ) - (mD.1 : ℤ)) * Gamma ((ME + mu.1 + ∑ i, (mE i).1 : ℕ) : ℝ) * x ^ (mD.1 - l.1)
    * exp (-(x - 1) / lamD) / (lamE ^ (ME + ∑ i, (mE i).1) * Gamma (ME : ℝ) * (mD.1.factorial : ℝ)
    * (∏ i, ((mE i).1.factorial : ℝ)) * (x + ((n.1 : ℝ) + 1) * lamD / lamE) ^ (ME + mu.1 + ∑ i,
    (mE i).1)) := rfl
/-- Closed-form CDF of the secrecy SNR under the OS scheme in the backhaul KA scenario. -/
@[expose] def osKAExactCDF (K N MD ME : ℕ) (zeta lamD lamE x : ℝ) : ℝ := (osKACDFInner N MD ME zeta
  lamD lamE x) ^ K
/-- Unfolding identity for `osKAExactCDF`. -/
theorem osKAExactCDF_def (K N MD ME : ℕ) (zeta lamD lamE x : ℝ) : osKAExactCDF K N MD ME zeta lamD
    lamE x = (osKACDFInner N MD ME zeta lamD lamE x) ^ K := rfl
/-- For `lamD ≠ 0`, `osKACDFInner` equals the single-transmitter SS KA CDF `ssKAExactCDF 1`. -/
theorem osKACDFInner_eq_ssKAExactCDF_one (N MD ME : ℕ) (zeta : ℝ) {lamD : ℝ} (hlamD : lamD ≠ 0)
    (lamE x : ℝ) : osKACDFInner N MD ME zeta lamD lamE x = ssKAExactCDF 1 N MD ME zeta lamD lamE x
    := by
  have hsig (g : (mD : Fin MD) → (mu : Fin (mD.1 + 1)) → Fin (mD.1 - mu.1 + 1) → ℝ) : (∑ mD, ∑ mu,
      ∑ l, g mD mu l) = ∑ t : MDTriple MD, g t.1 t.2.1 t.2.2 := by simp only [Fintype.sum_sigma]
  let e : MDTriple MD ≃ (Fin 1 → MDTriple MD) := ⟨fun t _ ↦ t, fun f ↦ f 0, fun _ ↦ rfl, fun f ↦
    funext fun i ↦ by rw [Fin.fin_one_eq_zero i]⟩
  rw [osKACDFInner_def, ssKAExactCDF_def, show Finset.Icc 1 1 = {1} by rfl, Finset.sum_singleton]
  refine congrArg (1 - ·) ?_; rw [Finset.sum_comm (f := fun (n : Fin N) (t : Fin 1 → MDTriple MD)
    ↦ ∑ mE : Fin n.1 → Fin ME, _), hsig]; refine Fintype.sum_equiv e _ _ fun t ↦ sc fun n _ ↦ sc
    fun mE _ ↦ ?_
  simp only [e, Equiv.coe_fn_mk, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Finset.prod_singleton, upsilonSSKA_def, Nat.cast_one, one_pow, one_mul, pow_one, show (-1 : ℝ)
    ^ (1 + 1) = 1 by norm_num, Nat.choose_self]
  have hlam : lamD ^ ((ME + t.2.1.1 + ∑ i, (mE i).1 : ℤ) - (t.1.1 : ℤ)) = lamD ^ ((t.2.1.1 : ℤ) -
      (t.1.1 : ℤ)) * lamD ^ (ME + ∑ i, (mE i).1) := by
    rw [← zpow_natCast lamD (ME + ∑ i, (mE i).1), ← zpow_add₀ hlamD]; congr 1; push_cast; omega
  rw [hlam, show exp (-(x - 1) / lamD) = exp (1 / lamD) * exp (-1 * x / lamD) from by
    rw [← Real.exp_add]; congr 1; ring, pow_add (-1 : ℝ) n.1 t.2.2.1]
  push_cast; rw [add_right_comm (ME : ℝ) (t.2.1.1 : ℝ)]; ring
/-- General `(Ω, P)` closed-form CDF of `max_k (1 + γD k) / (1 + γE k)` under OS selection. -/
theorem cdf_os_ratio_eq_closed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD)
    (hME : 1 ≤ ME) {zeta : unitInterval} {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE)
    {γD γE : Fin K → Ω → ℝ} (hind : iIndepFun (fun k ω ↦ (γD k ω, γE k ω)) P)
    (hindDE : ∀ k, IndepFun (γD k) (γE k) P) (hlawD : ∀ k, HasLaw (γD k) ((gammaMeasure (MD : ℝ)
      lamD⁻¹).atomMixture 0 (unitInterval.symm zeta)) P) (hlawE : ∀ k, HasLaw (γE k)
      (volume.withDensity fun y ↦ ENNReal.ofReal (maxGammaPDFReal ME lamE N y)) P) {x : ℝ}
    (hx : 1 ≤ x) : cdf (P.map fun ω ↦ Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun k ↦ (1 +
    γD k ω) / (1 + γE k ω))) x = osKAExactCDF K N MD ME zeta lamD lamE x := by
  let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩; let R : Fin K → Ω → ℝ := fun k ω ↦ (1 + γD k ω) / (1 +
    γE k ω); have hRm : ∀ k, AEMeasurable (R k) P := fun k ↦ (aemeasurable_const.add
      (hlawD k).aemeasurable).div (aemeasurable_const.add (hlawE k).aemeasurable)
  have _ k := (Measure.isProbabilityMeasure_map_iff (hRm k)).mpr ‹_›
  have hR_ind : iIndepFun R P := hind.comp (fun _ p ↦ (1 + p.1) / (1 + p.2)) fun _ ↦ by fun_prop
  rw [cdf_max_indep hR_ind (fun k ↦ ⟨hRm k, rfl⟩) x, osKAExactCDF_def, Finset.prod_eq_pow_card
    (b := osKACDFInner N MD ME zeta lamD lamE x) fun k _ ↦ ?_, Finset.card_fin]
  rw [cdf_one_add_div_one_add (hindDE k) (hlawD k).aemeasurable (hlawE k)
    (ae_nonneg_of_hasLaw_maxGamma (hlawE k)) (maxGammaPDFReal_nonneg hME hlamE N)
    (measurable_maxGammaPDFReal ME lamE N).aemeasurable x, (hlawD k).map_eq,
    osKACDFInner_eq_ssKAExactCDF_one N MD ME (zeta : ℝ) hlamD.ne' lamE x,
    ← integral_cdf_atomMixture_pow_eq_ssKA (K := 1) hN hMD hME zeta hlamD hlamE hx]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [pow_one]
/-- On `CanonicalCSCGSpace`, the CDF of `osKASecrecySNR` for `1 ≤ x` equals `osKAExactCDF`. -/
theorem cdf_osKASecrecySNR_eq {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD)
    (hME : 1 ≤ ME) (zeta : unitInterval) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE)
    {x : ℝ} (hx : 1 ≤ x) : cdf ((canonicalCSCGMeasure K N MD ME zeta).map (osKASecrecySNR hK hN
    lamD lamE)) x = osKAExactCDF K N MD ME zeta lamD lamE x :=
  (funext (osKASecrecySNR_eq_sup' hK hN lamD lamE)) ▸ cdf_os_ratio_eq_closed hK hN hMD hME hlamD
    hlamE ((@iIndepFun_snr_triple_canonical K N MD ME hN lamD lamE zeta).comp (fun _ p ↦ (p.1 *
    p.2.2, p.2.1)) fun _ ↦ by fun_prop) (fun k ↦ (indepFun_hatGammaD_eaveSNR_canonical hN lamD lamE
    zeta).comp (measurable_pi_apply k) (measurable_pi_apply k)) (hasLaw_hatGammaD_canonical hMD
    hlamD zeta) (hasLaw_eaveSNR_canonical hN hME hlamE zeta) hx
/-- Exact closed-form SOP of the OS scheme in the backhaul KA scenario for `0 ≤ Rth`. -/
theorem sop_osKA_eq {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤ ME)
    (zeta : unitInterval) {lamD lamE Rth : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE) (hRth : 0 ≤
    Rth) : sop (canonicalCSCGMeasure K N MD ME zeta) (osKASecrecySNR hK hN lamD lamE) Rth =
    osKAExactCDF K N MD ME zeta lamD lamE ((2 : ℝ) ^ Rth) := (sop_eq_cdf (nonneg_osKASecrecySNR hK
  hN hlamD.le hlamE.le zeta) (aemeasurable_osKASecrecySNR hK hN lamD lamE zeta) hRth).trans
  (cdf_osKASecrecySNR_eq hK hN hMD hME zeta hlamD hlamE (Real.one_le_rpow one_le_two hRth))
private lemma sop_osKA_eq_pow_ssKA_one {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD)
    (hME : 1 ≤ ME) (zeta : unitInterval) {lamD lamE Rth : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE)
    (hRth : 0 ≤ Rth) : sop (canonicalCSCGMeasure K N MD ME zeta) (osKASecrecySNR hK hN lamD lamE)
    Rth = (sop (canonicalCSCGMeasure 1 N MD ME zeta) (ssKASecrecySNR le_rfl hN lamD lamE) Rth) ^ K
    := by rw [sop_osKA_eq hK hN hMD hME zeta hlamD hlamE hRth, osKAExactCDF_def,
  osKACDFInner_eq_ssKAExactCDF_one N MD ME (zeta : ℝ) hlamD.ne' lamE _, ← sop_ssKA_eq le_rfl hN hMD
    hME zeta hlamD hlamE hRth]
/-- High-SNR asymptotic SOP limit `(1 - zeta) ^ K` for the OS KA scheme (`lamD → ∞`). -/
theorem tendsto_sop_osKA_atTop {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD)
    (hME : 1 ≤ ME) (zeta : unitInterval) {lamE Rth : ℝ} (hlamE : 0 < lamE) (hRth : 0 ≤ Rth) :
    Tendsto (fun lamD ↦ sop (canonicalCSCGMeasure K N MD ME zeta) (osKASecrecySNR hK hN lamD lamE)
      Rth) atTop (𝓝 ((1 - (zeta : ℝ)) ^ K)) := by
  simpa only [pow_one] using ((tendsto_sop_ssKA_atTop le_rfl hN hMD hME zeta hlamE hRth).pow
    K).congr' (ev0 fun _ h ↦ (sop_osKA_eq_pow_ssKA_one hK hN hMD hME zeta h hlamE hRth).symm)
/-- Leading asymptotic coefficient of `lamD ^ (K * MD) * P_out` for OS KA with `zeta = 1`. -/
@[expose] def osKAPerfectAsympConst (K N MD ME : ℕ) (lamE rho : ℝ) : ℝ := (ssKAPerfectAsympConst 1
  N MD ME lamE rho) ^ K
/-- Unfolding identity for `osKAPerfectAsympConst`. -/
theorem osKAPerfectAsympConst_def (K N MD ME : ℕ) (lamE rho : ℝ) : osKAPerfectAsympConst K N MD ME
    lamE rho = (ssKAPerfectAsympConst 1 N MD ME lamE rho) ^ K := rfl
/-- Expanded sum-power form of `osKAPerfectAsympConst` (repaired `Eq. (22)` with `Gamma(ME)`). -/
theorem osKAPerfectAsympConst_eq_pow_sum (K N MD ME : ℕ) (lamE rho : ℝ) : osKAPerfectAsympConst K
    N MD ME lamE rho = (∑ mu ∈ range (MD + 1), ∑ n : Fin N, ∑ mE : Fin n.1 → Fin ME, (-1 : ℝ) ^
    n.1 * (MD.choose mu : ℝ) * ((N - 1).choose n.1 : ℝ) * (N : ℝ) * lamE ^ mu * rho ^ mu * (rho -
    1) ^ (MD - mu) * Gamma ((ME + mu + ∑ i, (mE i).1 : ℕ) : ℝ) / ((MD.factorial : ℝ) * (∏ i,
    ((mE i).1.factorial : ℝ)) * Gamma (ME : ℝ) * ((n.1 : ℝ) + 1) ^ (ME + mu + ∑ i, (mE i).1))) ^
    K := by simp [osKAPerfectAsympConst_def, ssKAPerfectAsympConst_def]
/-- Strict positivity of `osKAPerfectAsympConst` for `1 ≤ N, ME`, `0 < lamE`, and `1 ≤ rho`. -/
theorem osKAPerfectAsympConst_pos {K N MD ME : ℕ} (hN : 1 ≤ N) (hME : 1 ≤ ME) {lamE rho : ℝ}
    (hlamE : 0 < lamE) (hrho : 1 ≤ rho) : 0 < osKAPerfectAsympConst K N MD ME lamE rho :=
  osKAPerfectAsympConst_def .. ▸ pow_pos (ssKAPerfectAsympConst_pos hN hME hlamE hrho) K
/-- High-SNR perfect-backhaul (`zeta = 1`) asymptotic scaling of the OS KA SOP (`Eq. (22)`). -/
theorem tendsto_scaled_sop_osKA_perfect {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD)
    (hME : 1 ≤ ME) {lamE Rth : ℝ} (hlamE : 0 < lamE) (hRth : 0 ≤ Rth) : Tendsto (fun lamD ↦ lamD
    ^ (K * MD) * sop (canonicalCSCGMeasure K N MD ME 1) (osKASecrecySNR hK hN lamD lamE) Rth) atTop
    (𝓝 (osKAPerfectAsympConst K N MD ME lamE ((2 : ℝ) ^ Rth))) := osKAPerfectAsympConst_def .. ▸
  ((tendsto_scaled_sop_ssKA_perfect le_rfl hN hMD hME hlamE hRth).pow K).congr' (ev0 fun _ hlamD ↦
    by dsimp only; rw [sop_osKA_eq_pow_ssKA_one hK hN hMD hME 1 hlamD hlamE hRth, one_mul, mul_pow,
      ← pow_mul, mul_comm MD K])
/-- Secrecy diversity order of the OS KA scheme under perfect backhaul (`zeta = 1`) is `K * MD`. -/
theorem tendsto_secrecyDiversityOrder_osKA {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD)
    (hME : 1 ≤ ME) {lamE Rth : ℝ} (hlamE : 0 < lamE) (hRth : 0 ≤ Rth) : Tendsto (fun lamD ↦ -(log
    (sop (canonicalCSCGMeasure K N MD ME 1) (osKASecrecySNR hK hN lamD lamE) Rth) / log lamD))
    atTop (𝓝 ((K * MD : ℕ) : ℝ)) := tendsto_neg_log_div_log_of_tendsto_pow_mul
  (osKAPerfectAsympConst_pos hN hME hlamE (Real.one_le_rpow one_le_two hRth))
  (tendsto_scaled_sop_osKA_perfect hK hN hMD hME hlamE hRth)

end
end Papers.arxiv_2212_11543
end
