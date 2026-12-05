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
public import Papers.arxiv_2212_11543.SOPKU
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Relations
/-! # Ergodic Secrecy Rate of Optimal Selection in Backhaul KA and KU Scenarios
Exact, high-SNR, and asymptotic ESRs & slopes (`arXiv:2212.11543v1`, Secs. V.C–D, VI.C–D, Eqs.
43–62 & 67–70; repairing `eq_Gamma_S_BHKA_OS_High_SNR` / `eq_Gamma_S_BHKU_OS_High_SNR`
denominators and `eq_I_1_Asympt_OS_BHKA_case_1` / `eq_I_1_Asympt_OS_BHKA_case_2` exponents/sets).
-/
public section
namespace Papers.arxiv_2212_11543
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability Real
open Finset hiding Ioi Iic Ici Ico Icc Nonempty ext
open scoped ENNReal unitInterval Topology
private abbrev CS := CanonicalCSCGSpace
private abbrev μC := canonicalCSCGMeasure
private abbrev mgP := maxGammaPDFReal
private abbrev sR := secrecyRate
private abbrev bI {K N MD ME} := @backhaulInd K N MD ME
private abbrev dS {K N MD ME} := @destSNR K N MD ME
private abbrev eS {K N MD ME} := @eaveSNR K N MD ME
private abbrev hG {K N MD ME} := @hatGammaD K N MD ME
private abbrev supK {K} (hK : 1 ≤ K) (f : Fin K → ℝ) := Finset.univ.sup' ⟨⟨0, hK⟩, mem_univ _⟩ f
private abbrev infK {K} (hK : 1 ≤ K) (f : Fin K → ℝ) := Finset.univ.inf' ⟨⟨0, hK⟩, mem_univ _⟩ f
private abbrev meDen {N} (ME : ℕ) (lE : ℝ) {n : Fin N} (m : Fin n.1 → Fin ME) :=
  lE ^ (ME + ∑ i, (m i).1) * (∏ i, ((m i).1.factorial : ℝ)) * Gamma (ME : ℝ)
private abbrev oD {k M N E} (t : Fin k → OSTerm M N E) := (∑ q, (t q).1.1.1) - ∑ q, (t q).1.2.2.1
private abbrev oN {k M N E} (t : Fin k → OSTerm M N E) q := (t q).2.1
private abbrev oA {k M N E} (t : Fin k → OSTerm M N E) q := E + (t q).1.2.1.1 + ∑ i, ((t q).2.2 i).1
private abbrev oH {k M N E} (t : Fin k → OSHighTerm M N E) := ∑ q, (t q).1.1
private abbrev oNh {k M N E} (t : Fin k → OSHighTerm M N E) q := (t q).2.1
private abbrev oB {k M N E} (t : Fin k → OSHighTerm M N E) q := E + (t q).1.1 + ∑ i, ((t q).2.2 i).1
private abbrev ok1 (f : ℝ → ℝ) (v : ℝ) := IntegrableOn f (Ioi 1) ∧ ∫ x in Ioi (1 : ℝ), f x = v
private abbrev ev0 {P : ℝ → Prop} (h : ∀ x > 0, P x) := (eventually_gt_atTop 0).mono h
private abbrev sOk {K N MD ME : ℕ} (z : unitInterval) (Γ : CS K N MD ME → ℝ) := (∀ᵐ ω ∂μC K N MD
  ME z, 0 ≤ Γ ω) ∧ AEMeasurable Γ (μC K N MD ME z) ∧ Integrable (fun ω ↦ sR (Γ ω)) (μC K N MD ME z)
private lemma uI_one : ((1 : unitInterval) : ℝ) = 1 := rfl
private lemma le_supK {K} (hK : 1 ≤ K) (f : Fin K → ℝ) k : f k ≤ supK hK f := le_sup' f (mem_univ k)
private lemma sc {ι M : Type*} [AddCommMonoid M] {s : Finset ι} {f g : ι → M}
    (h : ∀ i ∈ s, f i = g i) : ∑ i ∈ s, f i = ∑ i ∈ s, g i := sum_congr rfl h
private lemma si {f g : ℝ → ℝ} (h : EqOn f g (Ioi 1)) :
    ∫ x in Ioi (1 : ℝ), f x = ∫ x in Ioi (1 : ℝ), g x := setIntegral_congr_fun measurableSet_Ioi h
private lemma ioi_eq {f g : ℝ → ℝ} {v : ℝ} (h : EqOn f g (Ioi 1)) (hg : ok1 g v) : ok1 f v :=
  ⟨hg.1.congr_fun h.symm measurableSet_Ioi, (si h).trans hg.2⟩
private lemma tSum0 {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {l : Filter α}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) : Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) :=
  (sum_fn s f).symm ▸ sum_induction f (Tendsto · l (𝓝 0)) (fun _ _ a b ↦ add_zero (0 : ℝ) ▸ a.add b)
  tendsto_const_nhds hf
private lemma oneSubPow (K : ℕ) (a : ℝ) : (1 - a) ^ K = 1 - ∑ k ∈ Finset.Icc 1 K, (-1 : ℝ) ^
    (k + 1) * (K.choose k : ℝ) * a ^ k := by
  rw [sub_eq_add_neg, add_comm 1 (-a), add_pow, range_eq_Ico, sum_eq_sum_Ico_succ_bot K.succ_pos,
    ← Finset.Ico_succ_right_eq_Icc]; simp only [pow_zero, Nat.sub_zero, one_pow,
    Nat.choose_zero_right, Nat.cast_one, mul_one, sub_eq_add_neg, ← sum_neg_distrib]
  exact congrArg (1 + ·) (sc fun _ _ ↦ by rw [neg_eq_neg_one_mul a, mul_pow, pow_succ]; ring)
section CanonHelpers
variable {K N MD ME : ℕ}
private lemma mBI (k : Fin K) : Measurable (@bI K N MD ME k) :=
  (funext fun _ ↦ backhaulInd_def .. : @bI K N MD ME k = _) ▸ by fun_prop
private lemma mDest l (k : Fin K) : Measurable (@dS K N MD ME l k) :=
  (funext fun _ ↦ destSNR_def .. : @dS K N MD ME l k = _) ▸ by fun_prop
private lemma mHD l k : Measurable (@hG K N MD ME l k) :=
  (funext fun _ ↦ hatGammaD_def .. : @hG K N MD ME l k = _).symm ▸ (mDest l k).mul (mBI k)
private lemma mE (hN : 1 ≤ N) l k : Measurable (@eS K N MD ME hN l k) :=
  have _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩; (funext fun _ ↦ by simp [eaveSNR_def, eaveLinkSNR_def,
    sup'_univ_eq_ciSup] : @eS K N MD ME hN l k = fun ω ↦ ⨆ n : Fin N, l * ∑ j, ‖ω.2.1 k n j‖ ^ 2)
  ▸ .iSup fun _ ↦ by fun_prop
private lemma dSc l k ω : @dS K N MD ME l k ω = l * dS 1 k ω := by simp [destSNR_def]
private lemma evNN (hN : 1 ≤ N) {lE : ℝ} (hE : 0 ≤ lE) k (ω : CS K N MD ME) :
    0 ≤ eS hN lE k ω := by
  dsimp [eS]; rw [eaveSNR_def]
  exact (le_sup' _ (mem_univ ⟨0, hN⟩)).trans' (by rw [eaveLinkSNR_def]; positivity)
private lemma aeBI z : ∀ᵐ ω ∂μC K N MD ME z, ∀ k : Fin K, @bI K N MD ME k ω = 0 ∨ @bI K N MD ME k
  ω = 1 := ae_all_iff.mpr (backhaulInd_ae_zero_or_one z)
private lemma aeEP (hN : 1 ≤ N) (hME : 1 ≤ ME) {lE : ℝ} (hE : 0 < lE) z :
    ∀ᵐ ω ∂μC K N MD ME z, ∀ k : Fin K, 0 < @eS K N MD ME hN lE k ω :=
  ae_all_iff.mpr (ae_pos_eaveSNR_canonical hN hME hE z)
private lemma hdBd {lD : ℝ} (hD : 0 ≤ lD) k {ω : CS K N MD ME} (h : bI k ω = 0 ∨ bI k ω = 1) :
    0 ≤ hG lD k ω ∧ hG lD k ω ≤ dS lD k ω := by
  dsimp [hG, dS]; rw [hatGammaD_def]
  rcases h with h0 | h1 <;> dsimp [bI] at * <;> simp [*, nonneg_destSNR_canonical hD k ω]
private lemma sDnn (hK : 1 ≤ K) {lD : ℝ} (hD : 0 ≤ lD) (ω : CS K N MD ME) :
    0 ≤ supK hK (dS lD · ω) :=
  (nonneg_destSNR_canonical hD ⟨0, hK⟩ ω).trans (le_supK hK (dS lD · ω) ⟨0, hK⟩)
private lemma iDMax (hK : 1 ≤ K) (hMD : 1 ≤ MD) {lD : ℝ} (hD : 0 < lD) z :
    Integrable (fun ω : CS K N MD ME ↦ supK hK (dS lD · ω)) (μC K N MD ME z) :=
  have _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩; integrable_sup'_of_integrable fun k ↦
  (@hasLaw_destSNR_canonical K N MD ME hMD lD hD z k).integrable <| (integrable_pow_gammaMeasure
  (Nat.cast_pos.mpr hMD) (inv_pos.mpr hD) 1).congr (ae_of_all _ fun _ ↦ pow_one _)
private lemma iELogInf (hK : 1 ≤ K) (hN : 1 ≤ N) (hME : 1 ≤ ME) {lE : ℝ} (hE : 0 < lE) z :
    Integrable (fun ω : CS K N MD ME ↦ log (infK hK (eS hN lE · ω))) (μC K N MD ME z) :=
  have _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩; have _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  integrable_log_inf_of_integrable_log (fun k ↦ (mE hN lE k).aemeasurable) fun k ↦ (funext fun _ ↦
  congrArg log (eaveSNR_def ..) : _ = _).symm ▸ integrable_log_sup_of_integrable_log (fun n ↦
  (hasLaw_eaveLinkSNR_canonical (K := K) (MD := MD) hME hE z k n).aemeasurable) fun n ↦
  (hasLaw_eaveLinkSNR_canonical (K := K) (MD := MD) hME hE z k n).integrable_fun_comp
  (integrable_log_gammaMeasure (Nat.cast_pos.mpr hME) (inv_pos.mpr hE))
private lemma iSRka (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) z {lD lE : ℝ} (hD : 0 < lD) (hE : 0 ≤
    lE) {Γ : CS K N MD ME → ℝ} (hnn : ∀ᵐ ω ∂μC K N MD ME z, 0 ≤ Γ ω) (hm : AEMeasurable Γ (μC K N
    MD ME z)) (hle : ∀ᵐ ω ∂μC K N MD ME z, Γ ω ≤ supK hK fun k ↦ (1 + dS lD k ω) / (1 + eS hN lE k
    ω)) : Integrable (fun ω ↦ sR (Γ ω)) (μC K N MD ME z) :=
  integrable_secrecyRate_of_le_one_add hnn hm (iDMax hK hMD hD z) (ae_of_all _ (sDnn hK hD.le)) <|
  hle.mono fun ω h ↦ h.trans <| sup'_le _ _ fun k _ ↦ (div_le_self (add_nonneg zero_le_one
  (nonneg_destSNR_canonical hD.le k ω)) (le_add_of_nonneg_right (evNN hN hE k ω))).trans
  (add_le_add le_rfl (le_supK hK (dS lD · ω) k))
private lemma iSRhi (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤ ME) z {lD lE : ℝ} (hD : 0 <
    lD) (hE : 0 < lE) {Γ : CS K N MD ME → ℝ} (hnn : ∀ᵐ ω ∂μC K N MD ME z, 0 ≤ Γ ω) (hm :
    AEMeasurable Γ (μC K N MD ME z)) (hle : ∀ᵐ ω ∂μC K N MD ME z, Γ ω ≤ supK hK fun k ↦ dS lD k ω
    / eS hN lE k ω) : Integrable (fun ω ↦ sR (Γ ω)) (μC K N MD ME z) :=
  integrable_secrecyRate_of_le_div hnn hm (iDMax hK hMD hD z) (ae_of_all _ (sDnn hK hD.le)) ((aeEP
  hN hME hE z).mono fun _ h ↦ (lt_inf'_iff _).2 fun k _ ↦ h k) (iELogInf hK hN hME hE z) <| hle.mp
  <| (aeEP hN hME hE z).mono fun ω hEv h ↦ h.trans <| sup'_le _ _ fun k _ ↦ div_le_div₀ (sDnn hK
  hD.le ω) (le_supK hK (dS lD · ω) k) ((lt_inf'_iff _).2 fun j _ ↦ hEv j) (inf'_le _ (mem_univ k))
end CanonHelpers
/-! ### Exact Expanded CDF and ESR of OS KA (`Eqs 43–51`) -/
/-- Auxiliary coefficient `\Upsilon` in the expanded OS KA CDF (`Eq 44`, `eq_upsilon_OS`). -/
@[expose] def upsilonOSKA (k N MD ME : ℕ) (lamD lamE : ℝ) (t : Fin k → OSTerm MD N ME) : ℝ := ∏ q :
  Fin k, (-1 : ℝ) ^ ((t q).2.1.1 + (t q).1.2.2.1) * ((t q).1.1.1.choose (t q).1.2.1.1 : ℝ) * (((t
  q).1.1.1 - (t q).1.2.1.1).choose (t q).1.2.2.1 : ℝ) * ((N - 1).choose (t q).2.1.1 : ℝ) * (N : ℝ) *
  lamD ^ ((ME + (t q).1.2.1.1 + ∑ i, ((t q).2.2 i).1 : ℤ) - ((t q).1.1.1 : ℤ)) * Gamma ((ME + (t
  q).1.2.1.1 + ∑ i, ((t q).2.2 i).1 : ℕ) : ℝ) * exp (1 / lamD) / (lamE ^ (ME + ∑ i, ((t q).2.2 i).1)
  * Gamma (ME : ℝ) * ((t q).1.1.1.factorial : ℝ) * (∏ i, (((t q).2.2 i).1.factorial : ℝ)))
theorem upsilonOSKA_def (k N MD ME : ℕ) (lamD lamE : ℝ) (t : Fin k → OSTerm MD N ME) : upsilonOSKA k
  N MD ME lamD lamE t = ∏ q : Fin k, (-1 : ℝ) ^ ((t q).2.1.1 + (t q).1.2.2.1) * ((t q).1.1.1.choose
  (t q).1.2.1.1 : ℝ) * (((t q).1.1.1 - (t q).1.2.1.1).choose (t q).1.2.2.1 : ℝ) * ((N - 1).choose (t
  q).2.1.1 : ℝ) * (N : ℝ) * lamD ^ ((ME + (t q).1.2.1.1 + ∑ i, ((t q).2.2 i).1 : ℤ) - ((t q).1.1.1 :
  ℤ)) * Gamma ((ME + (t q).1.2.1.1 + ∑ i, ((t q).2.2 i).1 : ℕ) : ℝ) * exp (1 / lamD) / (lamE ^ (ME +
  ∑ i, ((t q).2.2 i).1) * Gamma (ME : ℝ) * ((t q).1.1.1.factorial : ℝ) * (∏ i, (((t q).2.2
  i).1.factorial : ℝ))) := rfl
/-- Expanded sum-of-products CDF of the OS KA secrecy SNR (`Eq 43`,
`eq_CDF_Gamma_S_OS_BHKA_psi_form`). -/
@[expose] def osKAExpandedCDF (K N MD ME : ℕ) (zeta lamD lamE x : ℝ) : ℝ := 1 - ∑ k ∈ Finset.Icc 1
  K, ∑ t : Fin k → OSTerm MD N ME, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) * zeta ^ k * upsilonOSKA k
  N MD ME lamD lamE t * x ^ ((∑ q, (t q).1.1.1) - ∑ q, (t q).1.2.2.1) * exp (-(k : ℝ) * x / lamD) /
  ∏ q : Fin k, (x + (((t q).2.1.1 : ℝ) + 1) * lamD / lamE) ^ (ME + (t q).1.2.1.1 + ∑ i, ((t q).2.2
  i).1)
theorem osKAExpandedCDF_def (K N MD ME : ℕ) (zeta lamD lamE x : ℝ) : osKAExpandedCDF K N MD ME zeta
  lamD lamE x = 1 - ∑ k ∈ Finset.Icc 1 K, ∑ t : Fin k → OSTerm MD N ME, (-1 : ℝ) ^ (k + 1) *
  (K.choose k : ℝ) * zeta ^ k * upsilonOSKA k N MD ME lamD lamE t * x ^ ((∑ q, (t q).1.1.1) - ∑ q,
  (t q).1.2.2.1) * exp (-(k : ℝ) * x / lamD) / ∏ q : Fin k, (x + (((t q).2.1.1 : ℝ) + 1) * lamD /
  lamE) ^ (ME + (t q).1.2.1.1 + ∑ i, ((t q).2.2 i).1) := rfl
/-- `osKAExpandedCDF` agrees identically with `osKAExactCDF`. -/
theorem osKAExpandedCDF_eq_osKAExactCDF (K N MD ME : ℕ) (zeta lamD lamE x : ℝ) : osKAExpandedCDF K N
  MD ME zeta lamD lamE x = osKAExactCDF K N MD ME zeta lamD lamE x := by
  rw [osKAExactCDF_def, osKACDFInner_def, oneSubPow, osKAExpandedCDF_def]
  refine congrArg (1 - ·) (sc fun k _ ↦ ?_); rw [pow_sum_osTerm MD N ME k, mul_sum]
  refine sc fun t _ ↦ ?_; have hs : ∑ q : Fin k, ((t q).1.1.1 - (t q).1.2.2.1) = oD t :=
    Nat.eq_sub_of_add_eq <| sum_add_distrib.symm.trans (sc fun q _ ↦ Nat.sub_add_cancel <|
    (Nat.lt_succ_iff.mp (t q).1.2.2.2).trans (Nat.sub_le _ _))
  have he : exp (-(x - 1) / lamD) ^ k = exp (1 / lamD) ^ k * exp (-(k : ℝ) * x / lamD) := by
    simp_rw [← exp_nat_mul, ← exp_add]; congr 1; ring
  rw [upsilonOSKA_def]; simp only [prod_div_distrib, prod_mul_distrib, prod_const, card_fin,
    prod_pow_eq_pow_sum, hs, he]; ring
/-- Scaled eavesdropper pole coordinate `((v + 1) * lamD / lamE)` for `v : Fin N`. -/
@[expose] def osPoleCoord {N : ℕ} (lamD lamE : ℝ) (v : Fin N) : ℝ := ((v.1 : ℝ) + 1) * lamD / lamE
theorem osPoleCoord_def {N : ℕ} (lamD lamE : ℝ) (v : Fin N) : osPoleCoord lamD lamE v = ((v.1 : ℝ) +
  1) * lamD / lamE := rfl
/-- Total pole multiplicity at distinct active value `v ∈ activePoleVals n`. -/
@[expose] def osPoleOrd {k N : ℕ} (n : Fin k → Fin N) (alpha : Fin k → ℕ) (v : {v : Fin N // v ∈
  activePoleVals n}) : ℕ := ∑ q ∈ poleFiber n v.1, alpha q
theorem osPoleOrd_def {k N : ℕ} (n : Fin k → Fin N) (alpha : Fin k → ℕ) (v : {v : Fin N // v ∈
  activePoleVals n}) : osPoleOrd n alpha v = ∑ q ∈ poleFiber n v.1, alpha q := rfl
/-- Splitting `activePoleVals n` into `repeatedPoleVals n` and `uniquePoleIndices n`. -/
@[expose] def osPoleSplit {k N : ℕ} (n : Fin k → Fin N) (f : {v : Fin N // v ∈ activePoleVals n} →
  ℝ) : ℝ := (∑ v ∈ repeatedPoleVals n, if hv : v ∈ activePoleVals n then f ⟨v, hv⟩ else 0) + ∑ q ∈
  uniquePoleIndices n, f ⟨n q, (mem_activePoleVals_iff n (n q)).mpr ⟨q, poleFiber_def n (n q) ▸
  Finset.mem_filter.mpr ⟨Finset.mem_univ q, rfl⟩⟩⟩
theorem osPoleSplit_def {k N : ℕ} (n : Fin k → Fin N) (f : {v : Fin N // v ∈ activePoleVals n} → ℝ)
  : osPoleSplit n f = (∑ v ∈ repeatedPoleVals n, if hv : v ∈ activePoleVals n then f ⟨v, hv⟩ else 0)
  + ∑ q ∈ uniquePoleIndices n, f ⟨n q, (mem_activePoleVals_iff n (n q)).mpr ⟨q, poleFiber_def n (n
  q) ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ q, rfl⟩⟩⟩ := rfl
private abbrev pc {N} (lD lE : ℝ) (v : Fin N) := osPoleCoord lD lE v
private abbrev po {k N} (n : Fin k → Fin N) (A : Fin k → ℕ) := osPoleOrd n A
private abbrev apv {k N} (n : Fin k → Fin N) := activePoleVals n
private abbrev AP {k N : ℕ} (n : Fin k → Fin N) := {v : Fin N // v ∈ apv n}
private abbrev aPole {k N} (lD lE : ℝ) (n : Fin k → Fin N) (v : AP n) := pc lD lE v.1
private abbrev APInj {k N} (lD lE : ℝ) (n : Fin k → Fin N) := Function.Injective (aPole lD lE n)
private abbrev APPos {k N} (lD lE : ℝ) (n : Fin k → Fin N) := ∀ v : AP n, 0 < aPole lD lE n v
private lemma splitSum {k N} (n : Fin k → Fin N) (f : AP n → ℝ) : osPoleSplit n f = ∑ v : AP n, f v
  := (osPoleSplit_def n f).trans <| (congrArg₂ (· + ·) rfl (sc fun _ _ ↦ (dite_eq_left
  _).symm)).trans <| (sum_activePoleSubtype_eq n fun v ↦ if hv : v ∈ apv n then f ⟨v, hv⟩ else
  0).symm.trans (sc fun v _ ↦ dite_eq_left v.2)
private lemma pcPos {N} {lD lE : ℝ} (hD : 0 < lD) (hE : 0 < lE) (v : Fin N) : 0 < pc lD lE v := by
  dsimp [pc]; rw [osPoleCoord_def]; positivity
private lemma pcInjPos {k N} (n : Fin k → Fin N) {lD lE : ℝ} (hD : 0 < lD) (hE : 0 < lE) : APInj
    lD lE n ∧ APPos lD lE n :=
  ⟨fun _ _ h ↦ Subtype.ext <| Fin.ext <| Nat.cast_injective <| add_right_cancel <|
    mul_right_cancel₀ hD.ne' <| (div_left_inj₀ hE.ne').mp (by simpa [osPoleCoord_def] using h),
    fun v ↦ pcPos hD hE v.1⟩
private lemma pcScale {N} (lD lE : ℝ) (v : Fin N) : pc lD lE v = lD * pc 1 lE v := by
  simp [osPoleCoord_def]; ring
private lemma poPos {k N} {n : Fin k → Fin N} {A : Fin k → ℕ} (ha : ∀ q, 1 ≤ A q) (v : AP n) :
    1 ≤ po n A v := let ⟨_, hq⟩ := (mem_activePoleVals_iff n v.1).mp v.2; (ha _).trans
  (single_le_sum (fun _ _ ↦ Nat.zero_le _) hq)
private lemma sumPO {k N} (n : Fin k → Fin N) (A : Fin k → ℕ) :
    ∑ v : AP n, po n A v = ∑ q, A q := by
  dsimp [po, apv]; simp only [osPoleOrd_def]
  rw [Finset.sum_attach (activePoleVals n) fun v ↦ ∑ q ∈ poleFiber n v, A q]
  simp_rw [poleFiber_def]
  exact sum_fiberwise_of_maps_to (fun q _ ↦ by
    rw [activePoleVals_def]; exact mem_image_of_mem _ (mem_univ q)) A
private lemma apNE {k N} (hk : 1 ≤ k) (n : Fin k → Fin N) : Nonempty (AP n) :=
  ⟨⟨n ⟨0, hk⟩, by dsimp [apv]; rw [activePoleVals_def]; exact mem_image_of_mem _ (mem_univ _)⟩⟩
private lemma esrPole {K N MD ME : ℕ} (z : unitInterval) {lD lE : ℝ} (hD : 0 < lD) (hE : 0 < lE)
    {Γ : CS K N MD ME → ℝ} (hΓ : sOk z Γ) {α : ℕ → Type*} [∀ k, Fintype (α k)] (w : ∀ k, α k → ℝ)
    (d : ∀ {k}, α k → ℕ) (n : ∀ {k}, α k → Fin k → Fin N) (A : ∀ {k}, α k → Fin k → ℕ) (g : ℕ → ℝ
    → ℝ) (I0 I1 : ∀ {k}, α k → ℝ) (hcdf : ∀ x ∈ Ioi (1 : ℝ), cdf ((μC K N MD ME z).map Γ) x = 1 -
    ∑ k ∈ Finset.Icc 1 K, ∑ t : α k, w k t * (x ^ d t * g k x / ∏ q, (x + pc lD lE (n t q)) ^ A t
    q)) (h0 : ∀ {k}, 1 ≤ k → ∀ t : α k, ∀ [Nonempty (AP (n t))], APInj lD lE (n t) → APPos lD lE
    (n t) → ok1 (fun x ↦ g k x / (x * ∏ v, (x + aPole lD lE (n t) v) ^ po (n t) (A t) v)) (I0 t))
    (h1s : ∀ {k}, 1 ≤ k → ∀ t : α k, 1 ≤ d t → ∀ v₀, apv (n t) = {v₀} → (apv (n t)).card = 1 → ok1
    (fun x ↦ x ^ (d t - 1) * g k x / (x + pc lD lE v₀) ^ ∑ q, A t q) (I1 t))
    (h1m : ∀ {k}, 1 ≤ k → ∀ t : α k, 1 ≤ d t → ∀ [Nonempty (AP (n t))], APInj lD lE (n t) → APPos
    lD lE (n t) → (apv (n t)).card ≠ 1 → ok1 (fun x ↦ x ^ (d t - 1) * g k x / ∏ v, (x + aPole lD lE
    (n t) v) ^ po (n t) (A t) v) (I1 t)) :
    esr (μC K N MD ME z) Γ = (log 2)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∑ t : α k, w k t * (if d t = 0 then
    I0 t else I1 t) := by
  have hI k (hk : k ∈ Finset.Icc 1 K) (t : α k) : ok1 (fun x ↦ (x ^ d t * g k x / ∏ q, (x + pc lD
      lE (n t q)) ^ A t q) / x) (if d t = 0 then I0 t else I1 t) := by
    have hk1 := (Finset.mem_Icc.mp hk).1; have _ := apNE hk1 (n t); have ⟨ha, hap⟩ := pcInjPos (n t)
      hD hE
    have hp x : ∏ q, (x + pc lD lE (n t q)) ^ A t q = ∏ v, (x + aPole lD lE (n t) v) ^ po (n t) (A
        t) v := by
      simp_rw [osPoleOrd_def]; exact prod_fin_pow_eq_prod_activePoleVals (n t) (fun v ↦ x + pc lD lE
        v) (A t)
    split_ifs with hd
    · exact ioi_eq (fun _ _ ↦ by rw [hd, pow_zero, one_mul, hp]; ring) (h0 hk1 t ha hap)
    · have hd1 := Nat.one_le_iff_ne_zero.mpr hd; have hx {x : ℝ} : x ^ d t = x ^ (d t - 1) * x :=
        by rw [← pow_succ, Nat.sub_add_cancel hd1]
      by_cases hc : (apv (n t)).card = 1
      · obtain ⟨v₀, hv₀⟩ := card_eq_one.mp hc; refine ioi_eq (fun x hx0 ↦ ?_) (h1s hk1 t hd1 v₀ hv₀
          hc); have hnq q : n t q = v₀ := Finset.mem_singleton.mp (by
            dsimp [apv] at hv₀; rw [← hv₀, activePoleVals_def]; exact mem_image_of_mem _ (mem_univ
              q)); simp_rw [hnq, prod_pow_eq_pow_sum, hx]; field_simp
          [(zero_lt_one.trans hx0.out).ne']
      · exact ioi_eq (fun _ hx0 ↦ by rw [hp, hx]; field_simp [(zero_lt_one.trans hx0.out).ne'])
          (h1m hk1 t hd1 ha hap hc)
  rw [esr_eq_integral_one_sub_cdf hΓ.1 hΓ.2.1 hΓ.2.2, si (g := fun x ↦ ∑ k ∈ Finset.Icc 1 K, ∑ t :
    α k, w k t * ((x ^ d t * g k x / ∏ q, (x + pc lD lE (n t q)) ^ A t q) / x)) fun x hx ↦ by
    simp only [hcdf x hx, sub_sub_cancel, sum_div, mul_div_assoc], integral_finsetSum _ fun k hk ↦
    integrable_finsetSum _ fun t _ ↦ (hI k hk t).1.const_mul _]
  exact congrArg ((log 2)⁻¹ * ·) (sc fun k hk ↦ (integral_finsetSum _ fun t _ ↦ (hI k hk
    t).1.const_mul _).trans (sc fun t _ ↦ by rw [integral_const_mul, (hI k hk t).2]))
/-- Exact OS KA integral `\mathcal{I}_0^{(k)}` for `d = 0` (`Eqs 47, 49`). -/
@[expose] def osKAI0 {k N : ℕ} (lamD lamE : ℝ) (n : Fin k → Fin N) (alpha : Fin k → ℕ) : ℝ :=
  let a : {v : Fin N // v ∈ activePoleVals n} → ℝ := fun v ↦ osPoleCoord lamD lamE v.1
  let p := osPoleOrd n alpha; let c := pfCoeffZero a p; c.1 * Real.upperIncompleteGamma 0 ((k : ℝ) /
  lamD) + osPoleSplit n fun v ↦ ∑ r ∈ range (p v), c.2 v r * wGamma ((k : ℝ) / lamD) (a v) (r : ℤ)
theorem osKAI0_def {k N : ℕ} (lamD lamE : ℝ) (n : Fin k → Fin N) (alpha : Fin k → ℕ) : osKAI0 lamD
  lamE n alpha =
  let a : {v : Fin N // v ∈ activePoleVals n} → ℝ := fun v ↦ osPoleCoord lamD lamE v.1
  let p := osPoleOrd n alpha; let c := pfCoeffZero a p; c.1 * Real.upperIncompleteGamma 0 ((k : ℝ) /
  lamD) + osPoleSplit n fun v ↦ ∑ r ∈ range (p v), c.2 v r * wGamma ((k : ℝ) / lamD) (a v) (r : ℤ)
  := rfl
/-- Exact OS KA integral `\mathcal{I}_1^{(k)}` for `d ≥ 1` (`Eqs 48, 50–51`). -/
@[expose] def osKAI1 {k N : ℕ} (d : ℕ) (lamD lamE : ℝ) (n : Fin k → Fin N) (alpha : Fin k → ℕ) : ℝ
  := if (activePoleVals n).card = 1 then ∑ v ∈ activePoleVals n, ∑ j ∈ range d, ((d - 1).choose j :
  ℝ) * (-osPoleCoord lamD lamE v) ^ (d - 1 - j) * wGamma ((k : ℝ) / lamD) (osPoleCoord lamD lamE v)
  ((∑ q, alpha q : ℤ) - (j : ℤ) - 1) else
  let a : {v : Fin N // v ∈ activePoleVals n} → ℝ := fun v ↦ osPoleCoord lamD lamE v.1
  let p := osPoleOrd n alpha; osPoleSplit n fun v ↦ ∑ r ∈ range (p v), pfCoeffProd 0 a p v r * ∑ j ∈
  range d, ((d - 1).choose j : ℝ) * (-a v) ^ (d - 1 - j) * wGamma ((k : ℝ) / lamD) (a v) ((r : ℤ) -
  (j : ℤ))
theorem osKAI1_def {k N : ℕ} (d : ℕ) (lamD lamE : ℝ) (n : Fin k → Fin N) (alpha : Fin k → ℕ) :
  osKAI1 d lamD lamE n alpha = if (activePoleVals n).card = 1 then ∑ v ∈ activePoleVals n, ∑ j ∈
  range d, ((d - 1).choose j : ℝ) * (-osPoleCoord lamD lamE v) ^ (d - 1 - j) * wGamma ((k : ℝ) /
  lamD) (osPoleCoord lamD lamE v) ((∑ q, alpha q : ℤ) - (j : ℤ) - 1) else
  let a : {v : Fin N // v ∈ activePoleVals n} → ℝ := fun v ↦ osPoleCoord lamD lamE v.1
  let p := osPoleOrd n alpha; osPoleSplit n fun v ↦ ∑ r ∈ range (p v), pfCoeffProd 0 a p v r * ∑ j ∈
  range d, ((d - 1).choose j : ℝ) * (-a v) ^ (d - 1 - j) * wGamma ((k : ℝ) / lamD) (a v) ((r : ℤ) -
  (j : ℤ)) := rfl
/-- Exact closed-form ESR of the OS scheme in the backhaul KA scenario (`Eq 46`). -/
@[expose] def osKAExactESR (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : ℝ := (log 2)⁻¹ * ∑ k ∈ Finset.Icc
  1 K, ∑ t : Fin k → OSTerm MD N ME, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) * zeta ^ k * upsilonOSKA
  k N MD ME lamD lamE t * (let d := (∑ q, (t q).1.1.1) - ∑ q, (t q).1.2.2.1; let n := fun q ↦ (t
  q).2.1; let alpha := fun q ↦ ME + (t q).1.2.1.1 + ∑ i, ((t q).2.2 i).1; if d = 0 then osKAI0 lamD
  lamE n alpha else osKAI1 d lamD lamE n alpha)
theorem osKAExactESR_def (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : osKAExactESR K N MD ME zeta lamD
  lamE = (log 2)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∑ t : Fin k → OSTerm MD N ME, (-1 : ℝ) ^ (k + 1) *
  (K.choose k : ℝ) * zeta ^ k * upsilonOSKA k N MD ME lamD lamE t * (let d := (∑ q, (t q).1.1.1) - ∑
  q, (t q).1.2.2.1; let n := fun q ↦ (t q).2.1; let alpha := fun q ↦ ME + (t q).1.2.1.1 + ∑ i, ((t
  q).2.2 i).1; if d = 0 then osKAI0 lamD lamE n alpha else osKAI1 d lamD lamE n alpha) := rfl
/-- On `CanonicalCSCGSpace`, `secrecyRate (osKASecrecySNR ...)` is integrable. -/
theorem integrable_secrecyRate_osKASecrecySNR {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤
  MD) (zeta : unitInterval) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 ≤ lamE) : Integrable (fun
  ω ↦ secrecyRate (osKASecrecySNR hK hN lamD lamE ω)) (canonicalCSCGMeasure K N MD ME zeta) := iSRka
  hK hN hMD zeta hlamD hlamE (nonneg_osKASecrecySNR hK hN hlamD.le hlamE zeta)
  (aemeasurable_osKASecrecySNR hK hN lamD lamE zeta) <| (aeBI zeta).mono fun ω hω ↦
  osKASecrecySNR_eq_sup' hK hN lamD lamE ω ▸ sup'_le _ _ fun k _ ↦ (div_le_div_of_nonneg_right
  (add_le_add le_rfl (hdBd hlamD.le k (hω k)).2) (add_nonneg zero_le_one (evNN hN hlamE k ω))).trans
  (le_supK hK (fun j ↦ (1 + dS lamD j ω) / (1 + eS hN lamE j ω)) k)
private lemma okKA {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (z : unitInterval)
    {lD lE : ℝ} (hD : 0 < lD) (hE : 0 ≤ lE) : @sOk K N MD ME z (osKASecrecySNR hK hN lD lE) :=
  ⟨nonneg_osKASecrecySNR hK hN hD.le hE z, aemeasurable_osKASecrecySNR hK hN lD lE z,
    integrable_secrecyRate_osKASecrecySNR hK hN hMD z hD hE⟩
/-- Exact closed-form ESR of the OS scheme in the backhaul KA scenario (`Eq 46`). -/
theorem esr_osKA_eq {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤ ME) (zeta :
  unitInterval) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE) : esr (canonicalCSCGMeasure K
  N MD ME zeta) (osKASecrecySNR hK hN lamD lamE) = osKAExactESR K N MD ME zeta lamD lamE := by
  have hb {k : ℕ} (hk : 1 ≤ k) : 0 < (k : ℝ) / lamD := div_pos (Nat.cast_pos.mpr hk) hlamD
  refine (esrPole zeta hlamD hlamE (okKA hK hN hMD zeta hlamD hlamE.le) (fun k t ↦ (-1 : ℝ) ^ (k +
    1) * (K.choose k : ℝ) * (zeta : ℝ) ^ k * upsilonOSKA k N MD ME lamD lamE t) oD oN oA (fun k x
    ↦ exp (-((k : ℝ) / lamD * x))) (fun t ↦ osKAI0 lamD lamE (oN t) (oA t)) (fun t ↦ osKAI1 (oD
    t) lamD lamE (oN t) (oA t)) (fun x hx ↦ ?_) (fun hk1 t _ ha hap ↦ ?_) (fun hk1 t hd1 v₀ hv₀ hc
    ↦ ?_) fun hk1 t hd1 _ ha hap hc ↦ ?_).trans (osKAExactESR_def ..).symm
  · rw [cdf_osKASecrecySNR_eq hK hN hMD hME zeta hlamD hlamE hx.le,
      ← osKAExpandedCDF_eq_osKAExactCDF, osKAExpandedCDF_def]
    exact congrArg (1 - ·) (sc fun k _ ↦ sc fun t _ ↦ by
      have hexp : -(k : ℝ) * x / lamD = -((k : ℝ) / lamD * x) := by ring
      dsimp [oD, oN, oA, pc]
      simp_rw [osPoleCoord_def]
      rw [hexp]; ring)
  · exact ⟨integrableOn_Ioi_one_exp_neg_div_x_mul_prod_add_pow (hb hk1) hap _,
      (integral_Ioi_one_exp_neg_div_x_mul_prod_add_pow (hb hk1) ha hap _).trans <| by
        rw [osKAI0_def]; dsimp only [pc, po]; rw [splitSum]⟩
  · exact ⟨integrableOn_Ioi_one_pow_mul_exp_neg_div_add_pow (hb hk1) (pcPos hlamD hlamE v₀) _ _,
      (integral_Ioi_one_pow_mul_exp_neg_div_add_pow (hb hk1) (pcPos hlamD hlamE v₀) hd1 _).trans <|
      by
        dsimp [apv] at hc hv₀
        rw [osKAI1_def, ite_eq_left hc, hv₀, sum_singleton]
        dsimp only [pc, oN, oA]; simp only [Nat.cast_sum]⟩
  · have hs : 0 < ∑ v : AP (oN t), po (oN t) (oA t) v := by
      rw [sumPO]; exact sum_pos (fun q _ ↦ by dsimp [oA]; omega) ⟨⟨0, hk1⟩, mem_univ _⟩
    exact ⟨integrableOn_Ioi_one_pow_mul_exp_neg_div_prod_add_pow (hb hk1) hap _ (oD t - 1),
      (integral_Ioi_one_pow_mul_exp_neg_div_prod_add_pow (hb hk1) ha hap hs hd1).trans <| by
        dsimp [apv] at hc
        rw [osKAI1_def, ite_eq_right hc]
        dsimp only [pc, po]; rw [splitSum]⟩
/-! ### High-SNR and Asymptotic ESR of OS KA (`Eqs 52–62`) -/
section OSHighKA
variable {K N MD ME : ℕ}
/-- Selected transmitter index `k*` under high-SNR OS KA. -/
@[expose] def kStarOSKAHighSNR (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (ω : CanonicalCSCGSpace K N
  MD ME) : Fin K := argmaxFin hK fun k ↦ hatGammaD lamD k ω / eaveSNR hN lamE k ω
theorem kStarOSKAHighSNR_def (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (ω : CanonicalCSCGSpace K N
  MD ME) : kStarOSKAHighSNR hK hN lamD lamE ω = argmaxFin hK fun k ↦ hatGammaD lamD k ω / eaveSNR hN
  lamE k ω := rfl
/-- High-SNR secrecy SNR under OS KA. -/
@[expose] def osKAHighSNRSNR (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (ω : CanonicalCSCGSpace K N
  MD ME) : ℝ := hatGammaD lamD (kStarOSKAHighSNR hK hN lamD lamE ω) ω / eaveSNR hN lamE
  (kStarOSKAHighSNR hK hN lamD lamE ω) ω
theorem osKAHighSNRSNR_def (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (ω : CanonicalCSCGSpace K N MD
  ME) : osKAHighSNRSNR hK hN lamD lamE ω = hatGammaD lamD (kStarOSKAHighSNR hK hN lamD lamE ω) ω /
  eaveSNR hN lamE (kStarOSKAHighSNR hK hN lamD lamE ω) ω := rfl
/-- Pointwise supremum characterization of `osKAHighSNRSNR`. -/
theorem osKAHighSNRSNR_eq_sup' (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (ω : CanonicalCSCGSpace K N
  MD ME) : osKAHighSNRSNR hK hN lamD lamE ω = Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun k ↦
  hatGammaD lamD k ω / eaveSNR hN lamE k ω) := osKAHighSNRSNR_def .. ▸ kStarOSKAHighSNR_def .. ▸
  argmaxFin_spec hK fun k ↦ hG lamD k ω / eS hN lamE k ω
/-- On `CanonicalCSCGSpace`, `osKAHighSNRSNR` is nonnegative almost everywhere. -/
theorem nonneg_osKAHighSNRSNR (hK : 1 ≤ K) (hN : 1 ≤ N) {lamD lamE : ℝ} (hlamD : 0 ≤ lamD) (hlamE :
  0 ≤ lamE) (zeta : unitInterval) : ∀ᵐ ω ∂canonicalCSCGMeasure K N MD ME zeta, 0 ≤ osKAHighSNRSNR hK
  hN lamD lamE ω := (aeBI zeta).mono fun ω hω ↦ osKAHighSNRSNR_def .. ▸ div_nonneg (hdBd hlamD _ (hω
  _)).1 (evNN hN hlamE _ ω)
/-- On `CanonicalCSCGSpace`, `osKAHighSNRSNR` is `AEMeasurable`. -/
theorem aemeasurable_osKAHighSNRSNR (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (zeta : unitInterval)
  : AEMeasurable (@osKAHighSNRSNR K N MD ME hK hN lamD lamE) (canonicalCSCGMeasure K N MD ME zeta)
  := have _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩; (funext fun ω ↦ (osKAHighSNRSNR_eq_sup' hK hN lamD lamE
  ω).trans (sup'_univ_eq_ciSup _)) ▸ (Measurable.iSup fun k ↦ (mHD lamD k).div (mE hN lamE
  k)).aemeasurable
/-- On `CanonicalCSCGSpace`, `secrecyRate (osKAHighSNRSNR ...)` is integrable. -/
theorem integrable_secrecyRate_osKAHighSNRSNR (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤
  ME) (zeta : unitInterval) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE) : Integrable (fun
  ω ↦ secrecyRate (osKAHighSNRSNR hK hN lamD lamE ω)) (canonicalCSCGMeasure K N MD ME zeta) := iSRhi
  hK hN hMD hME zeta hlamD hlamE (nonneg_osKAHighSNRSNR hK hN hlamD.le hlamE.le zeta)
  (aemeasurable_osKAHighSNRSNR hK hN lamD lamE zeta) <| (aeBI zeta).mono fun ω hI ↦
  osKAHighSNRSNR_eq_sup' hK hN lamD lamE ω ▸ sup'_le _ _ fun k _ ↦ (div_le_div_of_nonneg_right (hdBd
  hlamD.le k (hI k)).2 (evNN hN hlamE.le k ω)).trans (le_supK hK (fun j ↦ dS lamD j ω / eS hN lamE j
  ω) k)
end OSHighKA
/-- Auxiliary coefficient `\Upsilon` in the high-SNR OS KA CDF (`Eq 53`, `eq_upsilon_OSH`). -/
@[expose] def upsilonOSKAHighSNR (k N MD ME : ℕ) (lamD lamE : ℝ) (t : Fin k → OSHighTerm MD N ME) :
  ℝ := ∏ q : Fin k, (-1 : ℝ) ^ (t q).2.1.1 * ((N - 1).choose (t q).2.1.1 : ℝ) * (N : ℝ) * (lamD /
  lamE) ^ (ME + ∑ i, ((t q).2.2 i).1) * Gamma ((ME + (t q).1.1 + ∑ i, ((t q).2.2 i).1 : ℕ) : ℝ) /
  (((t q).1.1.factorial : ℝ) * (∏ i, ((t q).2.2 i).1.factorial : ℝ) * Gamma (ME : ℝ))
theorem upsilonOSKAHighSNR_def (k N MD ME : ℕ) (lamD lamE : ℝ) (t : Fin k → OSHighTerm MD N ME) :
  upsilonOSKAHighSNR k N MD ME lamD lamE t = ∏ q : Fin k, (-1 : ℝ) ^ (t q).2.1.1 * ((N - 1).choose
  (t q).2.1.1 : ℝ) * (N : ℝ) * (lamD / lamE) ^ (ME + ∑ i, ((t q).2.2 i).1) * Gamma ((ME + (t q).1.1
  + ∑ i, ((t q).2.2 i).1 : ℕ) : ℝ) / (((t q).1.1.factorial : ℝ) * (∏ i, (((t q).2.2 i).1.factorial :
  ℝ)) * Gamma (ME : ℝ)) := rfl
private abbrev upsH := upsilonOSKAHighSNR
/-- High-SNR CDF of the OS KA secrecy SNR (`Eq 52`, with `\prod_{q=1}^k` in denominator). -/
@[expose] def osKAHighSNRCDF (K N MD ME : ℕ) (zeta lamD lamE x : ℝ) : ℝ := 1 - ∑ k ∈ Finset.Icc 1 K,
  ∑ t : Fin k → OSHighTerm MD N ME, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) * zeta ^ k *
  upsilonOSKAHighSNR k N MD ME lamD lamE t * x ^ (∑ q, (t q).1.1) / ∏ q : Fin k, (x + osPoleCoord
  lamD lamE (t q).2.1) ^ (ME + (t q).1.1 + ∑ i, ((t q).2.2 i).1)
theorem osKAHighSNRCDF_def (K N MD ME : ℕ) (zeta lamD lamE x : ℝ) : osKAHighSNRCDF K N MD ME zeta
  lamD lamE x = 1 - ∑ k ∈ Finset.Icc 1 K, ∑ t : Fin k → OSHighTerm MD N ME, (-1 : ℝ) ^ (k + 1) *
  (K.choose k : ℝ) * zeta ^ k * upsilonOSKAHighSNR k N MD ME lamD lamE t * x ^ (∑ q, (t q).1.1) / ∏
  q : Fin k, (x + osPoleCoord lamD lamE (t q).2.1) ^ (ME + (t q).1.1 + ∑ i, ((t q).2.2 i).1) := rfl
private lemma mgPDFSum {ME N : ℕ} (hME : 1 ≤ ME) (hN : 1 ≤ N) {lE : ℝ} (hE : 0 < lE) {y : ℝ}
    (hy : 0 < y) : mgP ME lE N y = ∑ n : Fin N, ∑ m : Fin n.1 → Fin ME, ((-1 : ℝ) ^ n.1 * ((N -
    1).choose n.1 : ℝ) * (N : ℝ) / meDen ME lE m) * (y ^ (ME + ∑ i, (m i).1 - 1) * exp (-(((n.1 :
    ℝ) + 1) / lE * y))) := by
  dsimp [mgP]
  rw [maxGammaPDFReal_def, cdf_gammaMeasure_nat hME hE y, erlangCDF_of_nonneg ME lE hy.le,
    sub_eq_neg_add, add_pow, Nat.sub_add_cancel hN, ← Fin.sum_univ_eq_sum_range,
    gammaPDFReal_of_nonneg hy.le, rpow_natCast, ← Nat.cast_pred hME, rpow_natCast, mul_sum, sum_mul]
  refine sc fun n _ ↦ ?_; rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, mul_pow,
    ← exp_nat_mul, ← Fin.sum_univ_eq_sum_range _ ME, pow_sum_fin]
  simp only [div_pow, prod_div_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, div_div, mul_sum,
    sum_mul]; refine sc fun m _ ↦ ?_; dsimp [meDen]; rw [inv_pow, pow_add, show y ^ (ME + ∑ i, (m
    i).1 - 1) = y ^ (ME - 1) * y ^ ∑ i, (m i).1 by rw [← pow_add, Nat.sub_add_comm hME], show
    -(((n.1 : ℝ) + 1) / lE * y) = (n.1 : ℝ) * (-y / lE) + -(lE⁻¹ * y) by ring, exp_add]; ring
private lemma intHighInner {N MD ME : ℕ} (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤ ME)
    (z : unitInterval) {lD lE : ℝ} (hD : 0 < lD) (hE : 0 < lE) {x : ℝ} (hx : 0 ≤ x) :
    ∫ y in Ioi (0 : ℝ), cdf ((gammaMeasure (MD : ℝ) lD⁻¹).atomMixture 0 (unitInterval.symm z))
      (x * y) * mgP ME lE N y = 1 - ∑ t : OSHighTerm MD N ME, (z : ℝ) * upsH 1 N MD ME lD lE (fun
      _ ↦ t) * x ^ t.1.1 / (x + pc lD lE t.2.1) ^ (ME + t.1.1 + ∑ i, (t.2.2 i).1) := by
  have _ := isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hMD) (inv_pos.mpr hD)
  let c (t : OSHighTerm MD N ME) := (-1 : ℝ) ^ t.2.1.1 * ((N - 1).choose t.2.1.1 : ℝ) * (z : ℝ) *
    (N : ℝ) * x ^ t.1.1 / (lD ^ t.1.1 * (t.1.1.factorial : ℝ) * meDen ME lE t.2.2)
  let m (t : OSHighTerm MD N ME) := ME + t.1.1 + ∑ i, (t.2.2 i).1
  let r (t : OSHighTerm MD N ME) := x / lD + ((t.2.1.1 : ℝ) + 1) / lE
  have hT t := (integrableOn_Ioi_zero_pow_mul_exp_neg_mul (m t - 1) (by dsimp [r]; positivity : 0 <
    r t)).const_mul (c t)
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun y ↦ mgP ME lE N y - ∑ t, c t * (y ^ (m t -
    1) * exp (-(r t * y)))) fun y hy ↦ ?_, integral_sub (integrable_maxGammaPDFReal hME hE
    N).integrableOn (integrable_finsetSum _ fun t _ ↦ hT t), ← integral_Ici_eq_integral_Ioi,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun _ h ↦ maxGammaPDFReal_of_neg ME lE N
    (not_le.mp h), integral_maxGammaPDFReal hME hN hE, integral_finsetSum _ fun t _ ↦ hT t]
  · refine congrArg (1 - ·) (sc fun t _ ↦ ?_); have hm : 0 < m t := by dsimp [m]; omega
    rw [integral_const_mul, integral_Ioi_zero_pow_mul_exp_neg_mul _ (by dsimp [r]; positivity),
      Nat.sub_add_cancel hm, ← Gamma_nat_eq_factorial, Nat.cast_pred hm, sub_add_cancel]
    simp only [c, m, r, meDen, upsH, upsilonOSKAHighSNR_def, Fin.prod_univ_one]
    rw [show x / lD + ((t.2.1.1 : ℝ) + 1) / lE = (x + pc lD lE t.2.1) / lD by
      dsimp [pc]; rw [osPoleCoord_def]; field_simp, div_pow, show ME + t.1.1 + ∑ i, (t.2.2 i).1 =
      (ME + ∑ i, (t.2.2 i).1) + t.1.1 by omega, pow_add lD, div_pow]
    field_simp [(Gamma_pos_of_pos (Nat.cast_pos.mpr hME)).ne', (by positivity : (∏ i, ((t.2.2
      i).1.factorial : ℝ)) ≠ 0)]
  · have hxy := mul_nonneg hx hy.out.le
    simp only [Measure.cdf_atomMixture, cdf_gammaMeasure_nat hMD hD, erlangCDF_of_nonneg MD lD hxy,
      unitInterval.coe_symm_eq, hxy, ↓reduceIte, mul_one]
    rw [sub_sub_cancel, mul_sub, mul_one, ← add_sub_assoc, sub_add_cancel, sub_mul, one_mul,
      ← Fin.sum_univ_eq_sum_range _ MD, ← mul_assoc (z : ℝ), mul_sum, sum_mul, mgPDFSum hME hN hE
      hy]
    refine congrArg (_ - ·) ?_; simp_rw [mul_sum, Fintype.sum_sigma]
    refine sc fun mD _ ↦ sc fun n _ ↦ sc fun mE _ ↦ ?_; dsimp [c, m, r]
    rw [show ME + mD.1 + ∑ i, (mE i).1 - 1 = mD.1 + (ME + ∑ i, (mE i).1 - 1) by omega, pow_add,
      show -((x / lD + ((n.1 : ℝ) + 1) / lE) * y) = -(x * y) / lD + -(((n.1 : ℝ) + 1) / lE * y) by
      ring, exp_add, div_pow, mul_pow]; ring
/-- General `(Ω, P)` high-SNR closed-form CDF of `max_k (γD k / γE k)` for `0 ≤ x`. -/
theorem cdf_os_highSNR_ratio_eq_closed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤ ME)
  {zeta : unitInterval} {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE) {γD γE : Fin K → Ω →
  ℝ} (hind : iIndepFun (fun k ω ↦ (γD k ω, γE k ω)) P) (hindDE : ∀ k, IndepFun (γD k) (γE k) P)
  (hlawD : ∀ k, HasLaw (γD k) ((gammaMeasure (MD : ℝ) lamD⁻¹).atomMixture 0 (unitInterval.symm
  zeta)) P) (hlawE : ∀ k, HasLaw (γE k) (volume.withDensity fun y ↦ ENNReal.ofReal (maxGammaPDFReal
  ME lamE N y)) P) {x : ℝ} (hx : 0 ≤ x) : cdf (P.map fun ω ↦ Finset.univ.sup' ⟨⟨0, hK⟩,
  Finset.mem_univ _⟩ (fun k ↦ γD k ω / γE k ω)) x = osKAHighSNRCDF K N MD ME zeta lamD lamE x := by
  have _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩; let R : Fin K → Ω → ℝ := fun k ω ↦ γD k ω / γE k ω
  have hRm k : AEMeasurable (R k) P := (hlawD k).aemeasurable.div (hlawE k).aemeasurable
  have _ k := (Measure.isProbabilityMeasure_map_iff (hRm k)).mpr ‹_›
  have _ := isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hMD) (inv_pos.mpr hlamD)
  have _ := isProbabilityMeasure_withDensity_maxGammaPDFReal hME hN hlamE
  have hRi : iIndepFun R P := hind.comp (fun _ p ↦ p.1 / p.2) fun _ ↦ by fun_prop
  have hEp k : ∀ᵐ ω ∂P, 0 < γE k ω := ae_of_ae_map (hlawE k).aemeasurable ((hlawE k).map_eq ▸
    ae_iff.mpr (by rw [show {y : ℝ | ¬0 < y} = Iic 0 by ext; simp, withDensity_apply _
      measurableSet_Iic, Measure.restrict_congr_set Iio_ae_eq_Iic.symm, setLIntegral_congr_fun
      measurableSet_Iio (g := fun _ ↦ 0) fun _ hy ↦ by simp [maxGammaPDFReal_of_neg ME lamE N hy],
      lintegral_zero]))
  rw [show (fun ω ↦ Finset.univ.sup' ⟨⟨0, hK⟩, mem_univ _⟩ fun k ↦ γD k ω / γE k ω) = fun ω ↦
    Finset.univ.sup' univ_nonempty (R · ω) from rfl, cdf_max_indep hRi (fun k ↦ ⟨hRm k, rfl⟩) x,
    prod_eq_pow_card (b := _) (fun k _ ↦ (cdf_div_of_indepFun (hindDE k) (hlawD k).aemeasurable
    (hlawE k) (hEp k) (maxGammaPDFReal_nonneg hME hlamE N) (measurable_maxGammaPDFReal ME lamE
    N).aemeasurable x).trans ((hlawD k).map_eq ▸ intHighInner hN hMD hME zeta hlamD hlamE hx)),
    card_fin, oneSubPow, osKAHighSNRCDF_def]
  refine congrArg (1 - ·) (sc fun k _ ↦ ?_); rw [← Fin.prod_const k _, Fintype.prod_sum, mul_sum]
  exact sc fun _ _ ↦ by simp only [upsH, upsilonOSKAHighSNR_def, Fin.prod_univ_one]; simp only
    [prod_div_distrib, prod_mul_distrib, prod_const, card_fin, prod_pow_eq_pow_sum]; ring
/-- On `CanonicalCSCGSpace`, the CDF of `osKAHighSNRSNR` for `0 ≤ x` equals `osKAHighSNRCDF`. -/
theorem cdf_osKAHighSNRSNR_eq {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤
  ME) (zeta : unitInterval) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE) {x : ℝ} (hx : 0 ≤
  x) : cdf ((canonicalCSCGMeasure K N MD ME zeta).map (osKAHighSNRSNR hK hN lamD lamE)) x =
  osKAHighSNRCDF K N MD ME zeta lamD lamE x :=
(funext (osKAHighSNRSNR_eq_sup' hK hN lamD lamE)) ▸
  cdf_os_highSNR_ratio_eq_closed hK hN hMD hME hlamD hlamE ((@iIndepFun_snr_triple_canonical K N MD
  ME hN lamD lamE zeta).comp (fun _ p ↦ (p.1 * p.2.2, p.2.1)) fun _ ↦ by fun_prop) (fun k ↦
  ((indepFun_dest_backhaul_eave_canonical hN lamD lamE zeta).comp ((measurable_fst.comp
  (measurable_pi_apply k)).mul (measurable_snd.comp (measurable_pi_apply k))) (measurable_pi_apply
  k)).congr (Eventually.of_forall fun _ ↦ rfl) (EventuallyEq.refl _ _)) (hasLaw_hatGammaD_canonical
  hMD hlamD zeta) (hasLaw_eaveSNR_canonical hN hME hlamE zeta) hx
/-- High-SNR OS KA integral `\mathcal{I}_0^{(k)}` (`Eqs 55, 57`, standard partial-fraction
signs). -/
@[expose] def osKAHighSNRI0 {k N : ℕ} (lamD lamE : ℝ) (n : Fin k → Fin N) (beta : Fin k → ℕ) : ℝ :=
  let a : {v : Fin N // v ∈ activePoleVals n} → ℝ := fun v ↦ osPoleCoord lamD lamE v.1
  let p := osPoleOrd n beta; let B := (pfCoeffZero a p).2; osPoleSplit n fun v ↦ -(B v 0 * log (1 +
  a v)) + ∑ t ∈ Finset.Ico 1 (p v), B v t / ((t : ℝ) * (1 + a v) ^ t)
theorem osKAHighSNRI0_def {k N : ℕ} (lamD lamE : ℝ) (n : Fin k → Fin N) (beta : Fin k → ℕ) :
  osKAHighSNRI0 lamD lamE n beta =
  let a : {v : Fin N // v ∈ activePoleVals n} → ℝ := fun v ↦ osPoleCoord lamD lamE v.1
  let p := osPoleOrd n beta; let B := (pfCoeffZero a p).2; osPoleSplit n fun v ↦ -(B v 0 * log (1 +
  a v)) + ∑ t ∈ Finset.Ico 1 (p v), B v t / ((t : ℝ) * (1 + a v) ^ t) := rfl
/-- High-SNR OS KA integral `\mathcal{I}_1^{(k)}` for `d ≥ 1` (`Eqs 56, 58–59`). -/
@[expose] def osKAHighSNRI1 {k N : ℕ} (d : ℕ) (lamD lamE : ℝ) (n : Fin k → Fin N) (beta : Fin k → ℕ)
  : ℝ := if (activePoleVals n).card = 1 then ∑ v ∈ activePoleVals n, ∑ j ∈ range d, ((d - 1).choose
  j : ℝ) * (-osPoleCoord lamD lamE v) ^ (d - 1 - j) / (((∑ q, beta q : ℝ) - (j : ℝ) - 1) * (1 +
  osPoleCoord lamD lamE v) ^ ((∑ q, beta q) - j - 1)) else
  let a : {v : Fin N // v ∈ activePoleVals n} → ℝ := fun v ↦ osPoleCoord lamD lamE v.1
  let p := osPoleOrd n beta; let B := pfCoeffProd (d - 1) a p; osPoleSplit n fun v ↦ -(B v 0 * log
  (1 + a v)) + ∑ t ∈ Finset.Ico 1 (p v), B v t / ((t : ℝ) * (1 + a v) ^ t)
theorem osKAHighSNRI1_def {k N : ℕ} (d : ℕ) (lamD lamE : ℝ) (n : Fin k → Fin N) (beta : Fin k → ℕ) :
  osKAHighSNRI1 d lamD lamE n beta = if (activePoleVals n).card = 1 then ∑ v ∈ activePoleVals n, ∑ j
  ∈ range d, ((d - 1).choose j : ℝ) * (-osPoleCoord lamD lamE v) ^ (d - 1 - j) / (((∑ q, beta q : ℝ)
  - (j : ℝ) - 1) * (1 + osPoleCoord lamD lamE v) ^ ((∑ q, beta q) - j - 1)) else
  let a : {v : Fin N // v ∈ activePoleVals n} → ℝ := fun v ↦ osPoleCoord lamD lamE v.1
  let p := osPoleOrd n beta; let B := pfCoeffProd (d - 1) a p; osPoleSplit n fun v ↦ -(B v 0 * log
  (1 + a v)) + ∑ t ∈ Finset.Ico 1 (p v), B v t / ((t : ℝ) * (1 + a v) ^ t) := rfl
/-- High-SNR ESR of the OS scheme in the backhaul KA scenario (`Eq 54`). -/
@[expose] def osKAHighSNRESR (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : ℝ := (log 2)⁻¹ * ∑ k ∈
  Finset.Icc 1 K, ∑ t : Fin k → OSHighTerm MD N ME, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) * zeta ^ k
  * upsilonOSKAHighSNR k N MD ME lamD lamE t * (let d := ∑ q, (t q).1.1; let n := fun q ↦ (t q).2.1;
  let beta := fun q ↦ ME + (t q).1.1 + ∑ i, ((t q).2.2 i).1; if d = 0 then osKAHighSNRI0 lamD lamE n
  beta else osKAHighSNRI1 d lamD lamE n beta)
theorem osKAHighSNRESR_def (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : osKAHighSNRESR K N MD ME zeta lamD
  lamE = (log 2)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∑ t : Fin k → OSHighTerm MD N ME, (-1 : ℝ) ^ (k + 1) *
  (K.choose k : ℝ) * zeta ^ k * upsilonOSKAHighSNR k N MD ME lamD lamE t * (let d := ∑ q, (t q).1.1;
  let n := fun q ↦ (t q).2.1; let beta := fun q ↦ ME + (t q).1.1 + ∑ i, ((t q).2.2 i).1; if d = 0
  then osKAHighSNRI0 lamD lamE n beta else osKAHighSNRI1 d lamD lamE n beta) := rfl
private lemma pfI {k N} (n : Fin k → Fin N) (a : AP n → ℝ) (p : AP n → ℕ) (B : AP n → ℕ → ℝ) :
    (osPoleSplit n fun v ↦ -(B v 0 * log (1 + a v)) + ∑ t ∈ Finset.Ico 1 (p v), B v t / ((t : ℝ)
    * (1 + a v) ^ t)) = pfHighSNRIntegral a p B := by
  rw [splitSum, pfHighSNRIntegral_def, sum_add_distrib, sum_neg_distrib]
private lemma pfA {k N} (n : Fin k → Fin N) (a : AP n → ℝ) (p : AP n → ℕ) (B : AP n → ℕ → ℝ) :
    (osPoleSplit n fun v ↦ -(B v 0 * log (a v)) + ∑ t ∈ Finset.Ico 1 (p v), B v t / ((t : ℝ) * (a
    v) ^ t)) = pfHighSNRApprox a p B := by
  rw [splitSum, pfHighSNRApprox_def, sum_add_distrib, sum_neg_distrib]
private lemma okKAh {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤ ME)
    (z : unitInterval) {lD lE : ℝ} (hD : 0 < lD) (hE : 0 < lE) :
    @sOk K N MD ME z (osKAHighSNRSNR hK hN lD lE) := ⟨nonneg_osKAHighSNRSNR hK hN hD.le hE.le z,
  aemeasurable_osKAHighSNRSNR hK hN lD lE z, integrable_secrecyRate_osKAHighSNRSNR hK hN hMD hME z
  hD hE⟩
/-- High-SNR ESR of `osKAHighSNRSNR` equals `osKAHighSNRESR`. -/
theorem esr_osKA_highSNR_eq {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤ ME)
  (zeta : unitInterval) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE) : esr
  (canonicalCSCGMeasure K N MD ME zeta) (osKAHighSNRSNR hK hN lamD lamE) = osKAHighSNRESR K N MD ME
  zeta lamD lamE := by
  have ob1 {k} (t : Fin k → OSHighTerm MD N ME) q : 1 ≤ oB t q := by dsimp [oB]; omega
  have obLt {k} (hk : 1 ≤ k) (t : Fin k → OSHighTerm MD N ME) : oH t < ∑ q, oB t q :=
    sum_lt_sum (fun q _ ↦ by dsimp [oB]; omega) ⟨⟨0, hk⟩, mem_univ _, by dsimp [oB]; omega⟩
  refine (esrPole zeta hlamD hlamE (okKAh hK hN hMD hME zeta hlamD hlamE) (fun k t ↦ (-1 : ℝ) ^ (k
    + 1) * (K.choose k : ℝ) * (zeta : ℝ) ^ k * upsH k N MD ME lamD lamE t) oH oNh oB (fun _ _ ↦ 1)
    (fun t ↦ osKAHighSNRI0 lamD lamE (oNh t) (oB t)) (fun t ↦ osKAHighSNRI1 (oH t) lamD lamE (oNh t)
    (oB t)) (fun x hx ↦ ?_) (fun _ t _ ha hap ↦ ?_) (fun hk1 t hd1 v₀ hv₀ hc ↦ ?_) fun hk1 t hd1
    _ ha hap hc ↦ ?_).trans (osKAHighSNRESR_def ..).symm
  · rw [cdf_osKAHighSNRSNR_eq hK hN hMD hME zeta hlamD hlamE (zero_le_one.trans hx.le),
      osKAHighSNRCDF_def]; exact congrArg (1 - ·) (sc fun _ _ ↦ sc fun _ _ ↦ by
        dsimp [upsH, oH, oNh, oB, pc]; ring)
  · exact ⟨integrableOn_Ioi_one_div_x_mul_prod_add_pow hap (poPos (ob1 t)),
      (integral_Ioi_one_div_x_mul_prod_add_pow ha hap (poPos (ob1 t))).trans <| by
        rw [osKAHighSNRI0_def]; dsimp only [pc, po]; rw [pfI]⟩
  · simp_rw [mul_one]
    have hint := integral_Ioi_one_pow_div_add_pow (pcPos hlamD hlamE v₀) hd1 (obLt hk1 t)
    exact ⟨integrableOn_Ioi_one_pow_div_add_pow (pcPos hlamD hlamE v₀)
      (Nat.sub_add_cancel hd1 ▸ obLt hk1 t), hint.trans <| by
        dsimp [apv] at hc hv₀; rw [osKAHighSNRI1_def, ite_eq_left hc, hv₀, sum_singleton]
        dsimp [pc, oNh, oB]; push_cast; rfl⟩
  · have hlt : oH t - 1 + 1 < ∑ v, po (oNh t) (oB t) v := by
      rw [Nat.sub_add_cancel hd1, sumPO]; exact obLt hk1 t
    simp_rw [mul_one]
    have hint := integral_Ioi_one_pow_div_prod_add_pow ha hap (poPos (ob1 t)) hlt
    exact ⟨integrableOn_Ioi_one_pow_div_prod_add_pow hap hlt, hint.trans <| by
      dsimp [apv] at hc; rw [osKAHighSNRI1_def, ite_eq_right hc]
      dsimp only [pc, po]; rw [pfI]⟩
/-- Asymptotic OS KA integral `\mathcal{I}_0^{(k)}` as `lamD → ∞`. -/
@[expose] def osKAAsympI0 {k N : ℕ} (lamD lamE : ℝ) (n : Fin k → Fin N) (beta : Fin k → ℕ) : ℝ :=
  let a : {v : Fin N // v ∈ activePoleVals n} → ℝ := fun v ↦ osPoleCoord lamD lamE v.1
  let p := osPoleOrd n beta; let B := (pfCoeffZero a p).2; osPoleSplit n fun v ↦ -(B v 0 * log (a
  v)) + ∑ t ∈ Finset.Ico 1 (p v), B v t / ((t : ℝ) * (a v) ^ t)
theorem osKAAsympI0_def {k N : ℕ} (lamD lamE : ℝ) (n : Fin k → Fin N) (beta : Fin k → ℕ) :
  osKAAsympI0 lamD lamE n beta =
  let a : {v : Fin N // v ∈ activePoleVals n} → ℝ := fun v ↦ osPoleCoord lamD lamE v.1
  let p := osPoleOrd n beta; let B := (pfCoeffZero a p).2; osPoleSplit n fun v ↦ -(B v 0 * log (a
  v)) + ∑ t ∈ Finset.Ico 1 (p v), B v t / ((t : ℝ) * (a v) ^ t) := rfl
/-- Asymptotic OS KA integral `\mathcal{I}_1^{(k)}` (repaired `Eq 61`,
`eq_I_1_Asympt_OS_BHKA_case_1`, and `Eq 62`, `eq_I_1_Asympt_OS_BHKA_case_2`). -/
@[expose] def osKAAsympI1 {k N : ℕ} (d : ℕ) (lamD lamE : ℝ) (n : Fin k → Fin N) (beta : Fin k → ℕ) :
  ℝ := if (activePoleVals n).card = 1 then ∑ v ∈ activePoleVals n, ∑ j ∈ range d, (-1 : ℝ) ^ (d - 1
  - j) * ((d - 1).choose j : ℝ) * (osPoleCoord lamD lamE v) ^ ((d : ℤ) - (∑ q, beta q : ℤ)) / ((∑ q,
  beta q : ℝ) - (j : ℝ) - 1) else
  let a : {v : Fin N // v ∈ activePoleVals n} → ℝ := fun v ↦ osPoleCoord lamD lamE v.1
  let p := osPoleOrd n beta; let B := pfCoeffProd (d - 1) a p; osPoleSplit n fun v ↦ -(B v 0 * log
  (a v)) + ∑ t ∈ Finset.Ico 1 (p v), B v t / ((t : ℝ) * (a v) ^ t)
theorem osKAAsympI1_def {k N : ℕ} (d : ℕ) (lamD lamE : ℝ) (n : Fin k → Fin N) (beta : Fin k → ℕ) :
  osKAAsympI1 d lamD lamE n beta = if (activePoleVals n).card = 1 then ∑ v ∈ activePoleVals n, ∑ j ∈
  range d, (-1 : ℝ) ^ (d - 1 - j) * ((d - 1).choose j : ℝ) * (osPoleCoord lamD lamE v) ^ ((d : ℤ) -
  (∑ q, beta q : ℤ)) / ((∑ q, beta q : ℝ) - (j : ℝ) - 1) else
  let a : {v : Fin N // v ∈ activePoleVals n} → ℝ := fun v ↦ osPoleCoord lamD lamE v.1
  let p := osPoleOrd n beta; let B := pfCoeffProd (d - 1) a p; osPoleSplit n fun v ↦ -(B v 0 * log
  (a v)) + ∑ t ∈ Finset.Ico 1 (p v), B v t / ((t : ℝ) * (a v) ^ t) := rfl
/-- Asymptotic ESR of the OS scheme in the backhaul KA scenario (`Eqs 54, 60–62` repaired). -/
@[expose] def osKAAsympESR (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : ℝ := (log 2)⁻¹ * ∑ k ∈ Finset.Icc
  1 K, ∑ t : Fin k → OSHighTerm MD N ME, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) * zeta ^ k *
  upsilonOSKAHighSNR k N MD ME lamD lamE t * (let d := ∑ q, (t q).1.1; let n := fun q ↦ (t q).2.1;
  let beta := fun q ↦ ME + (t q).1.1 + ∑ i, ((t q).2.2 i).1; if d = 0 then osKAAsympI0 lamD lamE n
  beta else osKAAsympI1 d lamD lamE n beta)
theorem osKAAsympESR_def (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : osKAAsympESR K N MD ME zeta lamD
  lamE = (log 2)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∑ t : Fin k → OSHighTerm MD N ME, (-1 : ℝ) ^ (k + 1) *
  (K.choose k : ℝ) * zeta ^ k * upsilonOSKAHighSNR k N MD ME lamD lamE t * (let d := ∑ q, (t q).1.1;
  let n := fun q ↦ (t q).2.1; let beta := fun q ↦ ME + (t q).1.1 + ∑ i, ((t q).2.2 i).1; if d = 0
  then osKAAsympI0 lamD lamE n beta else osKAAsympI1 d lamD lamE n beta) := rfl
/-- Asymptotic equivalence `osKAHighSNRESR - osKAAsympESR → 0` as `lamD → ∞`. -/
theorem tendsto_osKA_highSNR_sub_asymp (K N MD : ℕ) {ME : ℕ} (hME : 1 ≤ ME) (zeta : ℝ) {lamE : ℝ}
  (hlamE : 0 < lamE) : Tendsto (fun lamD ↦ osKAHighSNRESR K N MD ME zeta lamD lamE - osKAAsympESR K
  N MD ME zeta lamD lamE) atTop (𝓝 0) := by
  simp_rw [osKAHighSNRESR_def, osKAAsympESR_def, ← mul_sub, ← sum_sub_distrib, ← mul_sub]
  refine mul_zero (log 2)⁻¹ ▸ (tSum0 _ fun k hk ↦ tSum0 _ fun t _ ↦ ?_).const_mul _
  have hkpos := (Finset.mem_Icc.mp hk).1; have _ := apNE hkpos (oNh t)
  let M := ∑ q : Fin k, (ME + ∑ i, ((t q).2.2 i).1); have hb q : 1 ≤ oB t q := by dsimp [oB]; omega
  let C := (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) * zeta ^ k * upsH k N MD ME 1 lamE t
  have hup lD : (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) * zeta ^ k * upsH k N MD ME lD lamE t =
      C * lD ^ M := by
    dsimp [C, upsH]; rw [upsilonOSKAHighSNR_def, upsilonOSKAHighSNR_def, ← prod_pow_eq_pow_sum,
      mul_assoc (_ * _ * _), ← prod_mul_distrib]
    exact congrArg (_ * ·) (prod_congr rfl fun _ _ ↦ by simp_rw [div_pow, one_pow]; ring)
  have hphi : ∑ q, oB t q = M + oH t := by dsimp [M, oH, oB]; simp_rw [sum_add_distrib]; ring
  have ⟨hc, hcp⟩ := pcInjPos (oNh t) one_pos hlamE
  have hsc lD : (fun v : AP (oNh t) ↦ osPoleCoord lD lamE v.1) = fun v ↦ lD * pc 1 lamE v.1 :=
    funext fun v ↦ pcScale ..
  simp_rw [hup]; split_ifs with hd
  · refine (mul_zero C ▸ (tendsto_multiPoleZero_highSNR_diff hc hcp (poPos hb)).const_mul C).congr'
      (ev0 fun lD hD ↦ by
        dsimp only
        rw [show M = ∑ v, po (oNh t) (oB t) v by
          rw [sumPO, hphi, show oH t = 0 from hd, add_zero],
          osKAHighSNRI0_def, osKAAsympI0_def, hsc lD]
        dsimp only [po]
        rw [pfI, pfA, integral_Ioi_one_div_x_mul_prod_add_pow
          (fun _ _ h ↦ hc (mul_left_cancel₀ hD.ne' h)) (fun v ↦ mul_pos hD (hcp v)) (poPos hb)]
        dsimp only [pc, po]
        ring)
  · have hd1 := Nat.one_le_iff_ne_zero.mpr hd
    have hdp : oH t < ∑ q, oB t q := sum_lt_sum (fun q _ ↦ by dsimp [oB]; omega) ⟨⟨0, hkpos⟩,
      mem_univ _, by dsimp [oB]; omega⟩
    by_cases hcard : (apv (oNh t)).card = 1
    · obtain ⟨v₀, hv₀⟩ := card_eq_one.mp hcard; let c₀ := pc 1 lamE v₀; have hc₀ := pcPos one_pos
        hlamE v₀
      refine (mul_zero (C * (c₀ ^ M)⁻¹) ▸ ((tendsto_singlePolePow_highSNR_diff hd1 hdp).comp
        (tendsto_id.atTop_mul_const hc₀)).const_mul _).congr' (ev0 fun lD hD ↦ by
        have hI := integral_Ioi_one_pow_div_add_pow (pcPos hD hlamE v₀) hd1 hdp
        rw [pcScale lD lamE v₀] at hI; simp only [Nat.cast_sum] at hI
        dsimp only [Function.comp_def, id_eq]; dsimp [apv] at hcard hv₀
        rw [osKAHighSNRI1_def, osKAAsympI1_def, ite_eq_left hcard, ite_eq_left hcard, hv₀,
          sum_singleton, sum_singleton, show osPoleCoord lD lamE v₀ = lD * c₀ from
          pcScale lD lamE v₀, ← hI, show (lD * c₀) ^ ((oH t : ℤ) - ∑ q, (oB t q : ℤ)) =
          ((lD * c₀) ^ M)⁻¹ by
            rw [← Nat.cast_sum, hphi, Nat.cast_add, sub_add_cancel_right, zpow_neg, zpow_natCast]]
        simp_rw [← Nat.cast_sum, hphi, Nat.add_sub_cancel, mul_comm ((-1 : ℝ) ^ _) (((oH t -
          1).choose _ : ℝ)), mul_div_right_comm, ← sum_mul, mul_pow]
        dsimp [c₀] at *; field_simp [hD.ne', hc₀.ne'])
    · have hlt : oH t - 1 + 1 < ∑ v, po (oNh t) (oB t) v := by
        rw [Nat.sub_add_cancel hd1, sumPO]; exact hdp
      refine (mul_zero C ▸ (tendsto_multiPolePow_highSNR_diff hc hcp (poPos hb) hlt).const_mul
        C).congr' (ev0 fun lD hD ↦ by
          dsimp only
          rw [show M = ∑ v, po (oNh t) (oB t) v - (oH t - 1) - 1 from by
            rw [sumPO, hphi, Nat.sub_sub, Nat.sub_add_cancel hd1, Nat.add_sub_cancel],
            osKAHighSNRI1_def, osKAAsympI1_def]
          dsimp [apv] at hcard
          rw [ite_eq_right hcard, ite_eq_right hcard, hsc lD]
          dsimp only [po]
          rw [pfI, pfA, integral_Ioi_one_pow_div_prod_add_pow
            (fun _ _ h ↦ hc (mul_left_cancel₀ hD.ne' h)) (fun v ↦ mul_pos hD (hcp v)) (poPos hb)
            hlt]
          dsimp only [pc, po]
          ring)
private lemma kaSlope {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤ ME)
    (z : unitInterval) {lamE c : ℝ} (hE : 0 < lamE) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : Tendsto (fun l
    ↦ esr (μC K N MD ME z) (fun ω ↦ supK hK fun k ↦ (c + hG l k ω) / (c + eS hN lamE k ω)) / (log
    l / log 2)) atTop (𝓝 (1 - (1 - (z : ℝ)) ^ K)) := by
  have _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩; let P := μC K N MD ME z
  let A : Set (CS K N MD ME) := ⋂ k ∈ (univ : Finset (Fin K)), bI k ⁻¹' {0}
  have hA : MeasurableSet A := measurableSet_biInter _ fun _ _ ↦ (mBI _) (.singleton 0)
  have hProb : P.real Aᶜ = 1 - (1 - (z : ℝ)) ^ K := by
    rw [measureReal_compl hA, probReal_univ, measureReal_def, (@iIndepFun_backhaulInd_canonical K N
      MD ME hN 1 1 z).measure_inter_preimage_eq_mul _ fun _ _ ↦ .singleton 0, prod_congr rfl fun k
      _ ↦ ?_, prod_const, card_fin, ← ENNReal.ofReal_pow (sub_nonneg.mpr z.2.2),
      ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr z.2.2) K)]
    have hl := @hasLaw_backhaulInd_canonical K N MD ME z k
    rw [← Measure.map_apply_of_aemeasurable hl.aemeasurable (.singleton 0), hl.map_eq,
      bernoulliMeasure_def]
    simp [ENNReal.smul_def, ENNReal.coe_nnreal_eq, unitInterval.coe_symm_eq]
  let Γ l (ω : CS K N MD ME) := supK hK fun k ↦ (c + hG l k ω) / (c + eS hN lamE k ω)
  let F l ω := sR (Γ l ω) / (log l / log 2)
  let D (ω : CS K N MD ME) := supK hK (dS 1 · ω)
  let E (ω : CS K N MD ME) := infK hK (eS hN lamE · ω)
  have hl2 := log_pos one_lt_two; have hL2 {l} (hl : 2 ≤ l) := hl2.trans_le (log_le_log zero_lt_two
    hl); have hFl {l ω} (h1 : 1 ≤ Γ l ω) : F l ω = log (Γ l ω) / log l := (congrArg (· / _)
    (secrecyRate_of_one_le h1)).trans (div_div_div_cancel_right₀ hl2.ne' _ _)
  have hEp : ∀ᵐ ω ∂P, 0 < E ω := (aeEP hN hME hE z).mono fun _ h ↦ (lt_inf'_iff _).2 fun k _ ↦ h k
  have hΓ0 {ω l} (hl : 0 ≤ l) (hI : ∀ k, bI k ω = 0 ∨ bI k ω = 1) : 0 ≤ Γ l ω :=
    (div_nonneg (add_nonneg hc0 (hdBd hl ⟨0, hK⟩ (hI ⟨0, hK⟩)).1) (add_nonneg hc0 (evNN hN hE.le
    ⟨0, hK⟩ ω))).trans (le_supK hK (fun k ↦ (c + hG l k ω) / (c + eS hN lamE k ω)) ⟨0, hK⟩)
  have hF_up {l} (hl : 2 ≤ l) {ω} (hI : ∀ k, bI k ω = 0 ∨ bI k ω = 1) (hZ : 0 < E ω) :
      F l ω ≤ 1 + (D ω + ‖log (E ω)‖) / log l := by
    have hl0 := zero_lt_two.trans_le hl; rcases le_or_gt (Γ l ω) 1 with hΓ1 | hΓ1
    · dsimp [F, sR]; rw [secrecyRate_of_le_one (hΓ0 hl0.le hI) hΓ1, zero_div]
      have := sDnn hK zero_le_one ω; have := hL2 hl; positivity
    · have hD1 : 0 < 1 + D ω := by have := sDnn hK zero_le_one ω; linarith
      have hup : Γ l ω ≤ l * (1 + D ω) / E ω := sup'_le _ _ fun k _ ↦ div_le_div₀ (by positivity)
        (by nlinarith [(hdBd hl0.le k (hI k)).2, dSc l k ω, le_supK hK (dS 1 · ω) k]) hZ
        ((inf'_le _ (mem_univ k)).trans (le_add_of_nonneg_left hc0))
      rw [hFl hΓ1.le, div_le_iff₀ (hL2 hl), add_mul, one_mul, div_mul_cancel₀ _ (hL2 hl).ne']
      linarith [(log_le_log (by linarith) hup).trans_eq <| by
        rw [log_div (by positivity) hZ.ne', log_mul hl0.ne' hD1.ne'], log_le_sub_one_of_pos hD1,
        neg_le_abs (log (E ω)), norm_eq_abs (log (E ω))]
  have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun l ↦ F l ω) atTop (𝓝 (Aᶜ.indicator (fun _ ↦ 1) ω)) := by
    have hD : ∀ᵐ ω ∂P, ∀ k : Fin K, 0 < @dS K N MD ME 1 k ω := ae_all_iff.mpr fun k ↦
      have hl := @hasLaw_destSNR_canonical K N MD ME hMD 1 one_pos z k
      ae_of_ae_map hl.aemeasurable (hl.map_eq ▸ ae_pos_gammaMeasure _ _)
    filter_upwards [aeBI z, aeEP hN hME hE z, hD, hEp] with ω hI hEv hDω hZ; by_cases hmem : ω ∈ A
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hmem)]
      refine tendsto_const_nhds.congr' <| (eventually_ge_atTop 2).mono fun l hl ↦ ?_
      dsimp [F, sR]; rw [secrecyRate_of_le_one (hΓ0 (by linarith) hI) (sup'_le _ _ fun k _ ↦
        div_le_one_of_le₀ (by
          dsimp [hG, bI] at *; rw [hatGammaD_def, show backhaulInd k ω = 0 from mem_iInter₂.mp
            hmem k (mem_univ k), mul_zero, add_zero]; linarith [hEv k]) (by linarith [hEv k])),
        zero_div]
    · rw [indicator_of_mem hmem]
      obtain ⟨k₀, hk₀⟩ : ∃ k : Fin K, bI k ω ≠ 0 := by simpa [A] using hmem
      let L := dS 1 k₀ ω / (1 + eS hN lamE k₀ ω)
      have hL : 0 < L := div_pos (hDω k₀) (by linarith [hEv k₀])
      have ht x : Tendsto (fun l ↦ 1 + x / log l) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_log_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (ht (log L)) (ht _) ((eventually_ge_atTop
        (max 2 L⁻¹)).mono fun l hl ↦ ?_) ((eventually_ge_atTop 2).mono fun l hl ↦ hF_up hl hI hZ)
      have hl2' := (le_max_left ..).trans hl
      have hle : l * L ≤ Γ l ω := (le_supK hK (fun k ↦ (c + hG l k ω) / (c + eS hN lamE k ω))
        k₀).trans' <| by
        dsimp [hG, bI] at *
        rw [mul_div_assoc', hatGammaD_def, (hI k₀).resolve_left hk₀, mul_one,
          show destSNR l k₀ ω = l * dS 1 k₀ ω by simp [destSNR_def]]
        exact div_le_div₀ (add_nonneg hc0 (mul_nonneg (by linarith) (hDω k₀).le))
          (le_add_of_nonneg_left hc0) (by linarith [hEv k₀]) (add_le_add hc1 le_rfl)
      rw [hFl (((inv_le_iff_one_le_mul₀ hL).mp ((le_max_right ..).trans hl)).trans hle),
        one_add_div (hL2 hl2').ne', ← log_mul (by linarith) hL.ne']
      exact div_le_div_of_nonneg_right (log_le_log (mul_pos (by linarith) hL) hle) (hL2 hl2').le
  have hdct := tendsto_integral_filter_of_dominated_convergence (fun ω ↦ 1 + (D ω + ‖log (E ω)‖) /
    log 2) (.of_forall fun l ↦ ((measurable_secrecyRate.comp ((funext fun _ ↦ sup'_univ_eq_ciSup _ :
    Γ l = _) ▸ .iSup fun k ↦ (measurable_const.add (mHD l k)).div (measurable_const.add (mE hN lamE
    k)))).div_const _).aestronglyMeasurable) ((eventually_ge_atTop 2).mono fun l hl ↦ (aeBI z).mp <|
    hEp.mono fun ω hZ hI ↦ (norm_of_nonneg (div_nonneg (secrecyRate_nonneg _) (div_pos (hL2 hl)
    hl2).le)).trans_le <| (hF_up hl hI hZ).trans <| add_le_add le_rfl (div_le_div_of_nonneg_left
    (add_nonneg (sDnn hK zero_le_one ω) (norm_nonneg _)) hl2 (log_le_log zero_lt_two hl)))
    ((integrable_const 1).add (((iDMax hK hMD one_pos z).add
      (iELogInf hK hN hME hE z).norm).div_const _)) hF_lim
  rw [integral_indicator hA.compl, setIntegral_const, smul_eq_mul, mul_one, hProb] at hdct
  exact hdct.congr fun l ↦ by dsimp [F]; rw [integral_div, esr_def]
/-- High-SNR asymptotic ESR slope of exact `osKASecrecySNR` is `1 - (1 - zeta) ^ K`. -/
theorem tendsto_esr_slope_osKA {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤
  ME) (zeta : unitInterval) {lamE : ℝ} (hlamE : 0 < lamE) : Tendsto (fun lamD ↦ esr
  (canonicalCSCGMeasure K N MD ME zeta) (osKASecrecySNR hK hN lamD lamE) / (log lamD / log 2)) atTop
  (𝓝 (1 - (1 - (zeta : ℝ)) ^ K)) :=
(kaSlope hK hN hMD hME zeta hlamE zero_le_one
  le_rfl).congr fun l ↦ by simp_rw [← osKASecrecySNR_eq_sup' hK hN l lamE]
/-- High-SNR asymptotic ESR slope of `osKAHighSNRESR` is `1 - (1 - zeta) ^ K`. -/
theorem tendsto_osKAHighSNRESR_slope {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME :
  1 ≤ ME) (zeta : unitInterval) {lamE : ℝ} (hlamE : 0 < lamE) : Tendsto (fun lamD ↦ osKAHighSNRESR K
  N MD ME zeta lamD lamE / (log lamD / log 2)) atTop (𝓝 (1 - (1 - (zeta : ℝ)) ^ K)) :=
(kaSlope hK hN hMD hME zeta hlamE le_rfl
  zero_le_one).congr' (ev0 fun l hl ↦ by simp_rw [zero_add, ← osKAHighSNRSNR_eq_sup' hK hN l lamE,
  esr_osKA_highSNR_eq hK hN hMD hME zeta hl hlamE])
/-- High-SNR asymptotic ESR slope of `osKAAsympESR` is `1 - (1 - zeta) ^ K`. -/
theorem tendsto_osKAAsympESR_slope {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1
  ≤ ME) (zeta : unitInterval) {lamE : ℝ} (hlamE : 0 < lamE) : Tendsto (fun lamD ↦ osKAAsympESR K N
  MD ME zeta lamD lamE / (log lamD / log 2)) atTop (𝓝 (1 - (1 - (zeta : ℝ)) ^ K)) := by
  simpa using ((tendsto_osKAHighSNRESR_slope hK hN hMD hME zeta hlamE).sub
    ((tendsto_osKA_highSNR_sub_asymp K N MD hME (zeta : ℝ) hlamE).div_atTop
    (tendsto_log_atTop.atTop_div_const (log_pos one_lt_two)))).congr fun _ ↦ by ring
/-! ### Exact, High-SNR, and Asymptotic ESR of OS KU (`Eqs 67–70`) -/
section OSKU
variable {K N MD ME : ℕ}
/-- Selected transmitter index `k*` under high-SNR OS KU. -/
@[expose] def kStarOSKUHighSNR (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (ω : CanonicalCSCGSpace K N
  MD ME) : Fin K := argmaxFin hK fun k ↦ destSNR lamD k ω / eaveSNR hN lamE k ω
theorem kStarOSKUHighSNR_def (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (ω : CanonicalCSCGSpace K N
  MD ME) : kStarOSKUHighSNR hK hN lamD lamE ω = argmaxFin hK fun k ↦ destSNR lamD k ω / eaveSNR hN
  lamE k ω := rfl
/-- High-SNR secrecy SNR under OS KU (`(max_k (destSNR k / eaveSNR k)) * backhaulInd k*`). -/
@[expose] def osKUHighSNRSNR (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (ω : CanonicalCSCGSpace K N
  MD ME) : ℝ := (destSNR lamD (kStarOSKUHighSNR hK hN lamD lamE ω) ω / eaveSNR hN lamE
  (kStarOSKUHighSNR hK hN lamD lamE ω) ω) * backhaulInd (kStarOSKUHighSNR hK hN lamD lamE ω) ω
theorem osKUHighSNRSNR_def (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (ω : CanonicalCSCGSpace K N MD
  ME) : osKUHighSNRSNR hK hN lamD lamE ω = (destSNR lamD (kStarOSKUHighSNR hK hN lamD lamE ω) ω /
  eaveSNR hN lamE (kStarOSKUHighSNR hK hN lamD lamE ω) ω) * backhaulInd (kStarOSKUHighSNR hK hN lamD
  lamE ω) ω := rfl
private lemma kuHighMul (hK : 1 ≤ K) (hN : 1 ≤ N) (lD lE : ℝ) (ω : CS K N MD ME) : osKUHighSNRSNR
    hK hN lD lE ω = (supK hK fun k ↦ dS lD k ω / eS hN lE k ω) * bI (kStarOSKUHighSNR hK hN lD lE ω)
    ω := by
  rw [osKUHighSNRSNR_def]
  exact congrArg (· * bI (kStarOSKUHighSNR hK hN lD lE ω) ω) (argmaxFin_spec hK fun k ↦ destSNR
    lD k ω / eaveSNR hN lE k ω)
/-- On `CanonicalCSCGSpace`, `osKUHighSNRSNR` is nonnegative almost everywhere. -/
theorem nonneg_osKUHighSNRSNR (hK : 1 ≤ K) (hN : 1 ≤ N) {lamD lamE : ℝ} (hlamD : 0 ≤ lamD) (hlamE :
  0 ≤ lamE) (zeta : unitInterval) : ∀ᵐ ω ∂canonicalCSCGMeasure K N MD ME zeta, 0 ≤ osKUHighSNRSNR hK
  hN lamD lamE ω := (aeBI zeta).mono fun ω hω ↦ by
  rw [osKUHighSNRSNR_def]
  refine mul_nonneg (div_nonneg (nonneg_destSNR_canonical hlamD _ ω) (evNN hN hlamE _ ω)) ?_
  rcases hω (kStarOSKUHighSNR hK hN lamD lamE ω) with h | h <;> dsimp [bI] at h <;> simp [h]
private lemma mDivK {K} (k : Fin K) : Measurable fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ p.1 k / p.2
  k := ((measurable_pi_apply k).comp measurable_fst).div ((measurable_pi_apply k).comp
  measurable_snd)
private lemma mSupDiv {K} (hK : 1 ≤ K) : Measurable fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ supK hK
    fun k ↦ p.1 k / p.2 k :=
  have _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩; (funext fun _ ↦ sup'_univ_eq_ciSup _ :
    (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ supK hK fun k ↦ p.1 k / p.2 k) = _) ▸ .iSup mDivK
private lemma kuHighSel (hK : 1 ≤ K) (hN : 1 ≤ N) (lD lE : ℝ) (z : unitInterval) : HasLaw (fun ω :
    CS K N MD ME ↦ bI (kStarOSKUHighSNR hK hN lD lE ω) ω) Ber((1 : ℝ), 0, z) (μC K N MD ME z) ∧
    IndepFun (fun ω ↦ supK hK fun k ↦ dS lD k ω / eS hN lE k ω) (fun ω ↦ bI (kStarOSKUHighSNR hK
    hN lD lE ω) ω) (μC K N MD ME z) :=
  have h := indepFun_eval_selector_ku (fun k ↦ (mDest lD k).aemeasurable) (fun k ↦ (mE hN lE
    k).aemeasurable) (hasLaw_backhaulInd_canonical z) (indepFun_dest_eave_with_backhaul_canonical
    hN lD lE z) ((measurable_argmaxFin hK).comp (measurable_pi_iff.mpr mDivK))
  ⟨h.1, h.2.comp (mSupDiv hK) measurable_id⟩
/-- On `CanonicalCSCGSpace`, `osKUHighSNRSNR` is `AEMeasurable`. -/
theorem aemeasurable_osKUHighSNRSNR (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (zeta : unitInterval)
  : AEMeasurable (@osKUHighSNRSNR K N MD ME hK hN lamD lamE) (canonicalCSCGMeasure K N MD ME zeta)
  := (funext (kuHighMul hK hN lamD lamE)).symm ▸ ((mSupDiv hK).comp ((measurable_pi_iff.mpr (mDest
  lamD)).prodMk (measurable_pi_iff.mpr (mE hN lamE)))).aemeasurable.mul (kuHighSel hK hN lamD lamE
  zeta).1.aemeasurable
/-- On `CanonicalCSCGSpace`, `secrecyRate (osKUSecrecySNR ...)` is integrable. -/
theorem integrable_secrecyRate_osKUSecrecySNR (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (zeta :
  unitInterval) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 ≤ lamE) : Integrable (fun ω ↦
  secrecyRate (osKUSecrecySNR hK hN lamD lamE ω)) (canonicalCSCGMeasure K N MD ME zeta) := iSRka hK
  hN hMD zeta hlamD hlamE (nonneg_osKUSecrecySNR hK hN hlamD.le hlamE zeta)
  (aemeasurable_osKUSecrecySNR hK hN lamD lamE zeta) <| (aeBI zeta).mono fun ω hω ↦
  osKUSecrecySNR_def .. ▸ (mul_le_of_le_one_right (nonneg_osKUBaseSNR hK hN hlamD.le hlamE ω) ((hω
  _).elim (· ▸ zero_le_one) le_of_eq)).trans_eq (osKUBaseSNR_eq_sup' hK hN lamD lamE ω)
/-- On `CanonicalCSCGSpace`, `secrecyRate (osKUHighSNRSNR ...)` is integrable. -/
theorem integrable_secrecyRate_osKUHighSNRSNR (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤
  ME) (zeta : unitInterval) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE) : Integrable (fun
  ω ↦ secrecyRate (osKUHighSNRSNR hK hN lamD lamE ω)) (canonicalCSCGMeasure K N MD ME zeta) := iSRhi
  hK hN hMD hME zeta hlamD hlamE (nonneg_osKUHighSNRSNR hK hN hlamD.le hlamE.le zeta)
  (aemeasurable_osKUHighSNRSNR hK hN lamD lamE zeta) <| (aeBI zeta).mono fun ω hI ↦ by
    rw [kuHighMul]; exact mul_le_of_le_one_right ((div_nonneg (nonneg_destSNR_canonical hlamD.le
      ⟨0, hK⟩ ω) (evNN hN hlamE.le ⟨0, hK⟩ ω)).trans (le_supK hK (fun j ↦ dS lamD j ω / eS hN lamE
      j ω) _)) ((hI (kStarOSKUHighSNR hK hN lamD lamE ω)).elim
        (fun h ↦ by dsimp [bI] at h ⊢; rw [h]; exact zero_le_one)
        fun h ↦ by dsimp [bI] at h ⊢; rw [h])
end OSKU
private lemma sumZM {K : ℕ} (z : ℝ) {ι : ℕ → Type*} (u v : ∀ k, ι k → ℝ) [∀ k, Fintype (ι k)] :
    (log 2)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∑ t : ι k, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) * z *
    u k t * v k t = z * ((log 2)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∑ t : ι k, (-1 : ℝ) ^ (k + 1) *
    (K.choose k : ℝ) * 1 ^ k * u k t * v k t) := by
  rw [mul_left_comm z]; refine congrArg ((log 2)⁻¹ * ·) ?_; simp_rw [mul_sum, one_pow, mul_one]
  exact sc fun _ _ ↦ sc fun _ _ ↦ by ring
/-- Exact closed-form ESR of the OS scheme in the backhaul KU scenario (`Eq 68`). -/
@[expose] def osKUExactESR (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : ℝ := (log 2)⁻¹ * ∑ k ∈ Finset.Icc
  1 K, ∑ t : Fin k → OSTerm MD N ME, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) * zeta * upsilonOSKA k N
  MD ME lamD lamE t * (let d := (∑ q, (t q).1.1.1) - ∑ q, (t q).1.2.2.1; let n := fun q ↦ (t q).2.1;
  let alpha := fun q ↦ ME + (t q).1.2.1.1 + ∑ i, ((t q).2.2 i).1; if d = 0 then osKAI0 lamD lamE n
  alpha else osKAI1 d lamD lamE n alpha)
theorem osKUExactESR_def (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : osKUExactESR K N MD ME zeta lamD
  lamE = (log 2)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∑ t : Fin k → OSTerm MD N ME, (-1 : ℝ) ^ (k + 1) *
  (K.choose k : ℝ) * zeta * upsilonOSKA k N MD ME lamD lamE t * (let d := (∑ q, (t q).1.1.1) - ∑ q,
  (t q).1.2.2.1; let n := fun q ↦ (t q).2.1; let alpha := fun q ↦ ME + (t q).1.2.1.1 + ∑ i, ((t
  q).2.2 i).1; if d = 0 then osKAI0 lamD lamE n alpha else osKAI1 d lamD lamE n alpha) := rfl
/-- Mixture scaling `osKUExactESR = zeta * osKAExactESR (zeta := 1)`. -/
theorem osKUExactESR_eq_zeta_mul (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : osKUExactESR K N MD ME zeta
  lamD lamE = zeta * osKAExactESR K N MD ME 1 lamD lamE := by
  rw [osKUExactESR_def, osKAExactESR_def]
  exact sumZM zeta (upsilonOSKA · N MD ME lamD lamE) fun _ t ↦
    if oD t = 0 then osKAI0 lamD lamE (oN t) (oA t) else osKAI1 (oD t) lamD lamE (oN t) (oA t)
/-- High-SNR CDF of the OS KU secrecy SNR (`Eq 69`, with `\prod_{q=1}^k` in denominator). -/
@[expose] def osKUHighSNRCDF (K N MD ME : ℕ) (zeta lamD lamE x : ℝ) : ℝ := 1 - ∑ k ∈ Finset.Icc 1 K,
  ∑ t : Fin k → OSHighTerm MD N ME, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) * zeta *
  upsilonOSKAHighSNR k N MD ME lamD lamE t * x ^ (∑ q, (t q).1.1) / ∏ q : Fin k, (x + osPoleCoord
  lamD lamE (t q).2.1) ^ (ME + (t q).1.1 + ∑ i, ((t q).2.2 i).1)
theorem osKUHighSNRCDF_def (K N MD ME : ℕ) (zeta lamD lamE x : ℝ) : osKUHighSNRCDF K N MD ME zeta
  lamD lamE x = 1 - ∑ k ∈ Finset.Icc 1 K, ∑ t : Fin k → OSHighTerm MD N ME, (-1 : ℝ) ^ (k + 1) *
  (K.choose k : ℝ) * zeta * upsilonOSKAHighSNR k N MD ME lamD lamE t * x ^ (∑ q, (t q).1.1) / ∏ q :
  Fin k, (x + osPoleCoord lamD lamE (t q).2.1) ^ (ME + (t q).1.1 + ∑ i, ((t q).2.2 i).1) := rfl
/-- Mixture decomposition `osKUHighSNRCDF = (1 - zeta) + zeta * osKAHighSNRCDF (zeta := 1)`. -/
theorem osKUHighSNRCDF_eq_mix (K N MD ME : ℕ) (zeta lamD lamE x : ℝ) : osKUHighSNRCDF K N MD ME zeta
  lamD lamE x = (1 - zeta) + zeta * osKAHighSNRCDF K N MD ME 1 lamD lamE x := by
  rw [osKUHighSNRCDF_def, osKAHighSNRCDF_def, mul_sub, mul_one, add_sub_assoc', sub_add_cancel]
  exact congrArg (1 - ·) (by simp_rw [mul_sum]; exact sc fun _ _ ↦ sc fun _ _ ↦ by simp; ring)
/-- High-SNR ESR of the OS scheme in the backhaul KU scenario (`Eq 70`). -/
@[expose] def osKUHighSNRESR (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : ℝ := (log 2)⁻¹ * ∑ k ∈
  Finset.Icc 1 K, ∑ t : Fin k → OSHighTerm MD N ME, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) * zeta *
  upsilonOSKAHighSNR k N MD ME lamD lamE t * (let d := ∑ q, (t q).1.1; let n := fun q ↦ (t q).2.1;
  let beta := fun q ↦ ME + (t q).1.1 + ∑ i, ((t q).2.2 i).1; if d = 0 then osKAHighSNRI0 lamD lamE n
  beta else osKAHighSNRI1 d lamD lamE n beta)
theorem osKUHighSNRESR_def (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : osKUHighSNRESR K N MD ME zeta lamD
  lamE = (log 2)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∑ t : Fin k → OSHighTerm MD N ME, (-1 : ℝ) ^ (k + 1) *
  (K.choose k : ℝ) * zeta * upsilonOSKAHighSNR k N MD ME lamD lamE t * (let d := ∑ q, (t q).1.1; let
  n := fun q ↦ (t q).2.1; let beta := fun q ↦ ME + (t q).1.1 + ∑ i, ((t q).2.2 i).1; if d = 0 then
  osKAHighSNRI0 lamD lamE n beta else osKAHighSNRI1 d lamD lamE n beta) := rfl
/-- Mixture scaling `osKUHighSNRESR = zeta * osKAHighSNRESR (zeta := 1)`. -/
theorem osKUHighSNRESR_eq_zeta_mul (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : osKUHighSNRESR K N MD ME
  zeta lamD lamE = zeta * osKAHighSNRESR K N MD ME 1 lamD lamE := by
  rw [osKUHighSNRESR_def, osKAHighSNRESR_def]
  exact sumZM zeta (upsH · N MD ME lamD lamE) fun _ t ↦
    if oH t = 0 then osKAHighSNRI0 lamD lamE (oNh t) (oB t) else
      osKAHighSNRI1 (oH t) lamD lamE (oNh t) (oB t)
/-- Asymptotic ESR of the OS scheme in the backhaul KU scenario. -/
@[expose] def osKUAsympESR (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : ℝ := (log 2)⁻¹ * ∑ k ∈ Finset.Icc
  1 K, ∑ t : Fin k → OSHighTerm MD N ME, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) * zeta *
  upsilonOSKAHighSNR k N MD ME lamD lamE t * (let d := ∑ q, (t q).1.1; let n := fun q ↦ (t q).2.1;
  let beta := fun q ↦ ME + (t q).1.1 + ∑ i, ((t q).2.2 i).1; if d = 0 then osKAAsympI0 lamD lamE n
  beta else osKAAsympI1 d lamD lamE n beta)
theorem osKUAsympESR_def (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : osKUAsympESR K N MD ME zeta lamD
  lamE = (log 2)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∑ t : Fin k → OSHighTerm MD N ME, (-1 : ℝ) ^ (k + 1) *
  (K.choose k : ℝ) * zeta * upsilonOSKAHighSNR k N MD ME lamD lamE t * (let d := ∑ q, (t q).1.1; let
  n := fun q ↦ (t q).2.1; let beta := fun q ↦ ME + (t q).1.1 + ∑ i, ((t q).2.2 i).1; if d = 0 then
  osKAAsympI0 lamD lamE n beta else osKAAsympI1 d lamD lamE n beta) := rfl
/-- Mixture scaling `osKUAsympESR = zeta * osKAAsympESR (zeta := 1)`. -/
theorem osKUAsympESR_eq_zeta_mul (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : osKUAsympESR K N MD ME zeta
  lamD lamE = zeta * osKAAsympESR K N MD ME 1 lamD lamE := by
  rw [osKUAsympESR_def, osKAAsympESR_def]
  exact sumZM zeta (upsH · N MD ME lamD lamE) fun _ t ↦
    if oH t = 0 then osKAAsympI0 lamD lamE (oNh t) (oB t) else
      osKAAsympI1 (oH t) lamD lamE (oNh t) (oB t)
private lemma esrKUMul {K N MD ME : ℕ} (z : unitInterval) {fKU fKA : CS K N MD ME → ℝ}
    (hKU : sOk z fKU) (hKA : sOk 1 fKA) (hc : ∀ x ∈ Ioi (1 : ℝ), cdf ((μC K N MD ME z).map fKU) x =
    (1 - (z : ℝ)) + (z : ℝ) * cdf ((μC K N MD ME 1).map fKA) x) :
    esr (μC K N MD ME z) fKU = (z : ℝ) * esr (μC K N MD ME 1) fKA := by
  rw [esr_eq_integral_one_sub_cdf hKU.1 hKU.2.1 hKU.2.2, esr_eq_integral_one_sub_cdf hKA.1 hKA.2.1
    hKA.2.2, si (g := fun x ↦ (z : ℝ) * ((1 - cdf ((μC K N MD ME 1).map fKA) x) / x)) fun x hx ↦
    by dsimp only; rw [hc x hx]; ring, integral_const_mul]; ring
/-- Exact closed-form ESR of the OS scheme in the backhaul KU scenario (`Eq 68`). -/
theorem esr_osKU_eq {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤ ME) (zeta :
  unitInterval) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE) : esr (canonicalCSCGMeasure K
  N MD ME zeta) (osKUSecrecySNR hK hN lamD lamE) = osKUExactESR K N MD ME zeta lamD lamE := by
  refine (esrKUMul zeta ⟨nonneg_osKUSecrecySNR hK hN hlamD.le hlamE.le zeta,
    aemeasurable_osKUSecrecySNR hK hN lamD lamE zeta, integrable_secrecyRate_osKUSecrecySNR hK hN
    hMD zeta hlamD hlamE.le⟩ (okKA hK hN hMD 1 hlamD hlamE.le) fun x hx ↦ ?_).trans ?_
  · rw [cdf_osKUSecrecySNR_eq hK hN hMD hME zeta hlamD hlamE hx.le, osKUExactCDF_eq_mix,
      cdf_osKASecrecySNR_eq hK hN hMD hME 1 hlamD hlamE hx.le, uI_one]
  · rw [esr_osKA_eq hK hN hMD hME 1 hlamD hlamE, osKUExactESR_eq_zeta_mul, uI_one]
/-- On `CanonicalCSCGSpace`, the CDF of `osKUHighSNRSNR` for `0 ≤ x` equals `osKUHighSNRCDF`. -/
theorem cdf_osKUHighSNRSNR_eq {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤
  ME) (zeta : unitInterval) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE) {x : ℝ} (hx : 0 ≤
  x) : cdf ((canonicalCSCGMeasure K N MD ME zeta).map (osKUHighSNRSNR hK hN lamD lamE)) x =
  osKUHighSNRCDF K N MD ME zeta lamD lamE x := by
  have hsel := kuHighSel (MD := MD) (ME := ME) hK hN lamD lamE zeta
  have _ := isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hMD) (inv_pos.mpr hlamD)
  rw [funext (kuHighMul hK hN lamD lamE), cdf_ku_mixture hsel.2 ((mSupDiv hK).comp
    ((measurable_pi_iff.mpr (mDest lamD)).prodMk (measurable_pi_iff.mpr (mE hN
    lamE)))).aemeasurable hsel.1 hx, cdf_os_highSNR_ratio_eq_closed hK hN hMD hME (zeta := 1) hlamD
    hlamE ((iIndepFun_snr_triple_canonical hN lamD lamE zeta).comp (fun _ p ↦ (p.1, p.2.1)) fun _
    ↦ by fun_prop) (fun k ↦ (indepFun_dest_eave_backhaul_canonical hN lamD lamE zeta).comp
    (measurable_pi_apply k) (measurable_fst.comp (measurable_pi_apply k))) (fun k ↦
    (atomMixture_zero_eq_self (gammaMeasure (MD : ℝ) lamD⁻¹)).symm ▸ hasLaw_destSNR_canonical hMD
    hlamD zeta k) (hasLaw_eaveSNR_canonical hN hME hlamE zeta) hx, uI_one, osKUHighSNRCDF_eq_mix]
/-- High-SNR ESR of `osKUHighSNRSNR` equals `osKUHighSNRESR` (`Eq 70`). -/
theorem esr_osKU_highSNR_eq {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤ ME)
  (zeta : unitInterval) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE) : esr
  (canonicalCSCGMeasure K N MD ME zeta) (osKUHighSNRSNR hK hN lamD lamE) = osKUHighSNRESR K N MD ME
  zeta lamD lamE := by
  refine (esrKUMul zeta ⟨nonneg_osKUHighSNRSNR hK hN hlamD.le hlamE.le zeta,
    aemeasurable_osKUHighSNRSNR hK hN lamD lamE zeta, integrable_secrecyRate_osKUHighSNRSNR hK hN
    hMD hME zeta hlamD hlamE⟩ (okKAh hK hN hMD hME 1 hlamD hlamE) fun x hx ↦ ?_).trans ?_
  · rw [cdf_osKUHighSNRSNR_eq hK hN hMD hME zeta hlamD hlamE (zero_le_one.trans hx.le),
      osKUHighSNRCDF_eq_mix, cdf_osKAHighSNRSNR_eq hK hN hMD hME 1 hlamD hlamE (zero_le_one.trans
      hx.le), uI_one]
  · rw [esr_osKA_highSNR_eq hK hN hMD hME 1 hlamD hlamE, osKUHighSNRESR_eq_zeta_mul, uI_one]
/-- Asymptotic equivalence `osKUHighSNRESR - osKUAsympESR → 0` as `lamD → ∞`. -/
theorem tendsto_osKU_highSNR_sub_asymp (K N MD : ℕ) {ME : ℕ} (hME : 1 ≤ ME) (zeta : ℝ) {lamE : ℝ}
  (hlamE : 0 < lamE) : Tendsto (fun lamD ↦ osKUHighSNRESR K N MD ME zeta lamD lamE - osKUAsympESR K
  N MD ME zeta lamD lamE) atTop (𝓝 0) := by
  refine (mul_zero zeta ▸ (tendsto_osKA_highSNR_sub_asymp K N MD hME 1 hlamE).const_mul zeta).congr
    fun _ ↦ by rw [osKUHighSNRESR_eq_zeta_mul, osKUAsympESR_eq_zeta_mul, mul_sub]
private lemma kuSlopeOfKA {K} (hK : 1 ≤ K) (z : unitInterval) {fKA fKU : ℝ → ℝ}
    (hKA : Tendsto (fun l ↦ fKA l / (log l / log 2)) atTop (𝓝 (1 - (1 - ((1 : unitInterval) :
    ℝ)) ^ K))) (heq : ∀ᶠ l in atTop, fKU l = (z : ℝ) * fKA l) :
    Tendsto (fun l ↦ fKU l / (log l / log 2)) atTop (𝓝 (z : ℝ)) := by
  have h1 := hKA.const_mul (z : ℝ); rw [uI_one, sub_self, zero_pow (by omega), sub_zero, mul_one]
    at h1; exact h1.congr' (heq.mono fun _ h ↦ by dsimp; rw [h, mul_div_assoc])
/-- High-SNR asymptotic ESR slope of `osKUHighSNRESR` is `zeta`. -/
theorem tendsto_osKUHighSNRESR_slope {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME :
  1 ≤ ME) (zeta : unitInterval) {lamE : ℝ} (hlamE : 0 < lamE) : Tendsto (fun lamD ↦ osKUHighSNRESR K
  N MD ME zeta lamD lamE / (log lamD / log 2)) atTop (𝓝 (zeta : ℝ)) := kuSlopeOfKA hK zeta
  (tendsto_osKAHighSNRESR_slope hK hN hMD hME 1 hlamE) (Eventually.of_forall fun _ ↦
  osKUHighSNRESR_eq_zeta_mul K N MD ME zeta _ lamE)
/-- High-SNR asymptotic ESR slope of `osKUAsympESR` is `zeta`. -/
theorem tendsto_osKUAsympESR_slope {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1
  ≤ ME) (zeta : unitInterval) {lamE : ℝ} (hlamE : 0 < lamE) : Tendsto (fun lamD ↦ osKUAsympESR K N
  MD ME zeta lamD lamE / (log lamD / log 2)) atTop (𝓝 (zeta : ℝ)) := kuSlopeOfKA hK zeta
  (tendsto_osKAAsympESR_slope hK hN hMD hME 1 hlamE) (Eventually.of_forall fun _ ↦
  osKUAsympESR_eq_zeta_mul K N MD ME zeta _ lamE)
/-- High-SNR asymptotic ESR slope of exact `osKUSecrecySNR` is `zeta`. -/
theorem tendsto_esr_slope_osKU {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤
  ME) (zeta : unitInterval) {lamE : ℝ} (hlamE : 0 < lamE) : Tendsto (fun lamD ↦ esr
  (canonicalCSCGMeasure K N MD ME zeta) (osKUSecrecySNR hK hN lamD lamE) / (log lamD / log 2)) atTop
  (𝓝 (zeta : ℝ)) := by
  refine kuSlopeOfKA hK zeta (tendsto_esr_slope_osKA hK hN hMD hME 1 hlamE) (ev0 fun l hl ↦ ?_)
  rw [esr_osKU_eq hK hN hMD hME zeta hl hlamE, osKUExactESR_eq_zeta_mul, ← uI_one,
    ← esr_osKA_eq hK hN hMD hME 1 hl hlamE]
end
end Papers.arxiv_2212_11543
end
