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
/-!
# Ergodic Secrecy Rate for Suboptimal Transmitter Selection

Exact, high-SNR, and asymptotic ESR and ESR slope for SS in KA and KU (`arXiv:2212.11543v1`, Secs.
V.A–B & VI.A–B, Eqs. (29)–(42) & (63)–(66)). Erratum: Eq. (41) (`main.tex:555`)
prints `M_E + \widehat{m}_E^{(n)} - j - 1` instead of `\phi^{(k,n)} - j - 1` (`ssKAHighSNRI1`).
-/
public section
namespace Papers.arxiv_2212_11543
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability Real
open Finset hiding Ioi Iic Ici Ico Icc Nonempty mem_singleton mem_image ext
open scoped ENNReal unitInterval Topology
private abbrev CS := CanonicalCSCGSpace
private abbrev μC := canonicalCSCGMeasure
private abbrev supK {K} (hK : 1 ≤ K) (f : Fin K → ℝ) := Finset.univ.sup' ⟨⟨0, hK⟩, mem_univ _⟩ f
private abbrev ioiOK (f : ℝ → ℝ) (v : ℝ) := IntegrableOn f (Ioi 1) ∧ ∫ x in Ioi (1 : ℝ), f x = v
private abbrev ev0 {P : ℝ → Prop} (h : ∀ x > 0, P x) := (eventually_gt_atTop 0).mono h
private lemma uI_one : ((1 : unitInterval) : ℝ) = 1 := rfl
private abbrev erlSum (M : ℕ) (u : ℝ) : ℝ := ∑ m ∈ range M, u ^ m / (m.factorial : ℝ)
private abbrev sD {k M : ℕ} (m : Fin k → Fin M) := ∑ q, (m q).1
private abbrev fP {n M : ℕ} (m : Fin n → Fin M) : ℝ := ∏ i, ((m i).1.factorial : ℝ)
private abbrev aK {N : ℕ} (n : Fin N) (k : ℕ) (lD lE : ℝ) := ((n.1 : ℝ) + 1) * lD / ((k : ℝ) * lE)
private abbrev mgC {N} (ME : ℕ) (lE : ℝ) (n : Fin N) (e : Fin n.1 → Fin ME) : ℝ := (-1 : ℝ) ^ n.1 *
  ((N - 1).choose n.1 : ℝ) * (N : ℝ) / (lE ^ (ME + sD e) * fP e * Gamma (ME : ℝ))
private lemma le_supK {K} (hK : 1 ≤ K) (f : Fin K → ℝ) k : f k ≤ supK hK f := le_sup' _ (mem_univ _)
private lemma sc {ι M : Type*} [AddCommMonoid M] {s : Finset ι} {f g : ι → M}
    (h : ∀ i ∈ s, f i = g i) : ∑ i ∈ s, f i = ∑ i ∈ s, g i := sum_congr rfl h
private lemma sc4 {K N} {α : ℕ → Type*} {β : Fin N → Type*} [∀ k, Fintype (α k)] [∀ n, Fintype
    (β n)] {f g : ∀ k (n : Fin N), α k → β n → ℝ} (h : ∀ k ∈ Finset.Icc 1 K, ∀ n a b, f k n a b =
    g k n a b) : (∑ k ∈ Finset.Icc 1 K, ∑ n, ∑ a, ∑ b, f k n a b) = ∑ k ∈ Finset.Icc 1 K, ∑ n,
    ∑ a, ∑ b, g k n a b := sc fun k hk ↦ sc fun n _ ↦ sc fun a _ ↦ sc fun b _ ↦ h k hk n a b
private lemma si {f g : ℝ → ℝ} (h : EqOn f g (Ioi 1)) :
    ∫ x in Ioi (1 : ℝ), f x = ∫ x in Ioi (1 : ℝ), g x := setIntegral_congr_fun measurableSet_Ioi h
private lemma ioi_eq {f g : ℝ → ℝ} {r : ℝ} (hc : EqOn f g (Ioi 1)) (hg : ioiOK g r) : ioiOK f r :=
  ⟨hg.1.congr_fun hc.symm measurableSet_Ioi, (si hc).trans hg.2⟩
private lemma iSum {ι} (s : Finset ι) {f : ι → ℝ → ℝ} {r : ι → ℝ} (h : ∀ i ∈ s, ioiOK (f i)
    (r i)) : ioiOK (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, r i) := ⟨integrable_finsetSum s fun i hi
  ↦ (h i hi).1, (integral_finsetSum s fun i hi ↦ (h i hi).1).trans (sc fun i hi ↦ (h i hi).2)⟩
private lemma tSum0 {ι} (s : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0))
    : Tendsto (fun x ↦ ∑ i ∈ s, f i x) atTop (𝓝 0) := (sum_fn s f).symm ▸ sum_induction f
  (Tendsto · atTop (𝓝 0)) (fun _ _ a b ↦ add_zero (0 : ℝ) ▸ a.add b) tendsto_const_nhds hf
private lemma fac_ne {n M : ℕ} (m : Fin n → Fin M) : (∏ i, ((m i).1.factorial : ℝ)) ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
private lemma pSub1 {x : ℝ} (hx : x ≠ 0) {d : ℕ} (hd : d ≠ 0) : x ^ (d - 1) = x ^ d / x := by
  rw [eq_div_iff hx, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hd)]
private lemma intExp2 {N ME : ℕ} {r : Fin N → ℝ} (hr : ∀ n, 0 < r n) {m0 : ℕ} (hm0 : 1 ≤ m0)
    (a : (n : Fin N) → (Fin n.1 → Fin ME) → ℝ) : IntegrableOn (fun y ↦ ∑ n, ∑ e, a n e * (y ^
    (m0 + sD e - 1) * exp (-(r n * y)))) (Ioi 0) ∧ ∫ y in Ioi (0 : ℝ), ∑ n, ∑ e, a n e * (y ^
    (m0 + sD e - 1) * exp (-(r n * y))) = ∑ n, ∑ e, a n e * Gamma ((m0 + sD e : ℕ) : ℝ) / r n ^
    (m0 + sD e) :=
  have he n e := (integrableOn_Ioi_zero_pow_mul_exp_neg_mul (m0 + sD e - 1) (hr n)).const_mul _
  let hi n := integrable_finsetSum _ fun e _ ↦ he n e
  ⟨integrable_finsetSum _ fun n _ ↦ hi n, (integral_finsetSum _ fun n _ ↦ hi n).trans <| sc fun n
    _ ↦ (integral_finsetSum _ fun e _ ↦ he n e).trans <| sc fun e _ ↦ by
      rw [integral_const_mul, integral_Ioi_zero_pow_mul_exp_neg_mul _ (hr n), Nat.sub_add_cancel
        (by omega), ← Gamma_nat_eq_factorial, Nat.cast_pred (by omega), sub_add_cancel]; ring⟩
private lemma oneSubPow {K : ℕ} (z : ℝ) : (1 - z) ^ K = 1 - ∑ k ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (k +
    1) * (K.choose k : ℝ) * z ^ k := by
  rw [sub_eq_add_neg, add_comm 1 (-z), add_pow, range_eq_Ico, sum_eq_sum_Ico_succ_bot K.succ_pos,
    ← Finset.Ico_succ_right_eq_Icc]; simp only [pow_zero, Nat.sub_zero, one_pow,
    Nat.choose_zero_right, Nat.cast_one, mul_one, sub_eq_add_neg, ← sum_neg_distrib]
  exact congrArg (1 + ·) (sc fun _ _ ↦ by rw [neg_eq_neg_one_mul z, mul_pow, pow_succ]; ring)
private lemma expErlPow (M k : ℕ) (u l : ℝ) : (exp (-(u / l)) * erlSum M (u / l)) ^ k = exp (-(k :
    ℝ) * u / l) * ∑ m : Fin k → Fin M, u ^ sD m / (l ^ sD m * fP m) :=
  (mul_pow ..).trans <| congrArg₂ (· * ·) ((exp_nat_mul ..).symm.trans <| congrArg exp (by ring))
    (((congrArg (· ^ k) (Fin.sum_univ_eq_sum_range (fun m ↦ (u / l) ^ m / (m.factorial : ℝ))
      M).symm).trans (pow_sum_fin ..)).trans <| sc fun _ _ ↦
      (by simp_rw [fP, div_pow, prod_div_distrib, prod_pow_eq_pow_sum, div_div]))
private lemma mgSum {ME N : ℕ} (hME : 1 ≤ ME) (hN : 1 ≤ N) {lE : ℝ} (hE : 0 < lE) {y : ℝ} (hy : 0
    < y) : maxGammaPDFReal ME lE N y = ∑ n : Fin N, ∑ e : Fin n.1 → Fin ME, mgC ME lE n e * (y ^
    (ME + sD e - 1) * exp (-(((n.1 : ℝ) + 1) / lE * y))) := by
  rw [maxGammaPDFReal_def, cdf_gammaMeasure_nat hME hE y, erlangCDF_of_nonneg ME lE hy.le, neg_div,
    sub_eq_add_neg, add_comm 1, neg_eq_neg_one_mul, add_pow, Nat.sub_add_cancel hN,
    ← Fin.sum_univ_eq_sum_range _ N, gammaPDFReal_of_nonneg hy.le, rpow_natCast,
    ← Nat.cast_pred hME, rpow_natCast, mul_sum, sum_mul]
  refine sc fun n _ ↦ ?_; rw [mul_pow, one_pow, mul_one, expErlPow]; simp only [mul_sum, sum_mul]
  exact sc fun e _ ↦ by { dsimp [mgC]; rw [inv_pow, pow_add, Nat.sub_add_comm hME, pow_add, show
    -(((n.1 : ℝ) + 1) / lE * y) = -(n.1 : ℝ) * y / lE + -(lE⁻¹ * y) by ring, exp_add]; ring }
private lemma esrSum4 {K N} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure
    P] {Γ : Ω → ℝ} (hnn : ∀ᵐ ω ∂P, 0 ≤ Γ ω) (hm : AEMeasurable Γ P) (hi : Integrable (secrecyRate ∘
    Γ) P) {α : ℕ → Type*} {β : Fin N → Type*} [∀ k, Fintype (α k)] [∀ n, Fintype (β n)] (c r : ∀
    k (n : Fin N), α k → β n → ℝ) (f : ∀ k (n : Fin N), α k → β n → ℝ → ℝ) (hc : ∀ x ∈ Ioi (1 : ℝ),
    1 - cdf (P.map Γ) x = ∑ k ∈ Finset.Icc 1 K, ∑ n : Fin N, ∑ t : α k, ∑ e : β n, c k n t e * f
    k n t e x) (hf : ∀ k ∈ Finset.Icc 1 K, ∀ n t e, ioiOK (fun x ↦ f k n t e x / x) (r k n t e)) :
    esr P Γ = (log 2)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∑ n : Fin N, ∑ t : α k, ∑ e : β n, c k n t e * r
    k n t e := (esr_eq_integral_one_sub_cdf hnn hm hi).trans <| congrArg ((log 2)⁻¹ * ·) <|
  (si fun x hx ↦ by simp only [hc x hx, sum_div, mul_div_assoc]).trans (iSum (Finset.Icc 1 K) fun k
    hk ↦ iSum univ fun n _ ↦ iSum univ fun t _ ↦ iSum univ fun e _ ↦ ⟨(hf k hk n t e).1.const_mul
    _, (integral_const_mul _ _).trans (congrArg _ (hf k hk n t e).2)⟩).2
private lemma sum4Z {K N} {α : ℕ → Type*} {β : Fin N → Type*} [∀ k, Fintype (α k)] [∀ n, Fintype
    (β n)] (z : ℝ) (f g : (k : ℕ) → (n : Fin N) → α k → β n → ℝ) (h : ∀ k ∈ Finset.Icc 1 K, ∀ n t
    e, f k n t e = z * g k n t e) : (log 2)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∑ n, ∑ t, ∑ e, f k n t e
    = z * ((log 2)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∑ n, ∑ t, ∑ e, g k n t e) := (congrArg ((log 2)⁻¹ *
  ·) ((sc4 h).trans (by simp_rw [← mul_sum]))).trans (mul_left_comm ..)
section PrivHelpers
variable {K N MD ME : ℕ}
private lemma mDest (l : ℝ) (k : Fin K) : Measurable (@destSNR K N MD ME l k) :=
  (funext fun _ ↦ destSNR_def .. : @destSNR K N MD ME l k = _) ▸ by fun_prop
private lemma mBI (k : Fin K) : Measurable (@backhaulInd K N MD ME k) :=
  (funext fun _ ↦ backhaulInd_def .. : @backhaulInd K N MD ME k = _) ▸ by fun_prop
private lemma mHD (l : ℝ) (k : Fin K) : Measurable (@hatGammaD K N MD ME l k) :=
  (funext fun _ ↦ hatGammaD_def .. : @hatGammaD K N MD ME l k = _) ▸ (mDest l k).mul (mBI k)
private lemma mE (hN : 1 ≤ N) (l : ℝ) (k : Fin K) : Measurable (@eaveSNR K N MD ME hN l k) :=
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩; (funext fun _ ↦ (by simp [eaveSNR_def, eaveLinkSNR_def,
    sup'_univ_eq_ciSup]) : @eaveSNR K N MD ME hN l k = fun ω ↦ ⨆ n : Fin N, l * ∑ j, ‖ω.2.1 k n
    j‖ ^ 2) ▸ .iSup fun _ ↦ by fun_prop
private lemma mEval {Ω} [MeasurableSpace Ω] {idx : Ω → Fin K} (hidx : Measurable idx) {f :
    Fin K → Ω → ℝ} (hf : ∀ a, Measurable (f a)) : Measurable fun ω ↦ f (idx ω) ω := fun s hs ↦
  (by ext; simp : (fun ω ↦ f (idx ω) ω) ⁻¹' s = ⋃ a, idx ⁻¹' {a} ∩ f a ⁻¹' s) ▸ .iUnion fun a ↦
    (hidx (.singleton a)).inter (hf a hs)
private lemma aeBI (z : unitInterval) : ∀ᵐ ω ∂μC K N MD ME z, ∀ k : Fin K, 0 ≤ @backhaulInd K N
    MD ME k ω ∧ @backhaulInd K N MD ME k ω ≤ 1 := (ae_all_iff.mpr fun k ↦
  @backhaulInd_ae_zero_or_one K N MD ME z k).mono fun _ h k ↦ by rcases h k with _ | _ <;> simp [*]
private lemma aeHDBd (hK : 1 ≤ K) {l : ℝ} (hl : 0 ≤ l) (z : unitInterval) : ∀ᵐ ω ∂μC K N MD ME z,
    ∀ k : Fin K, 0 ≤ hatGammaD l k ω ∧ hatGammaD l k ω ≤ supK hK (destSNR l · ω) := (aeBI z).mono
  fun ω h k ↦ let hn := nonneg_destSNR_canonical hl k ω; hatGammaD_def .. ▸ ⟨mul_nonneg hn (h k).1,
  (mul_le_of_le_one_right hn (h k).2).trans (le_supK hK (destSNR l · ω) k)⟩
private lemma evNN (hN : 1 ≤ N) {l : ℝ} (hl : 0 ≤ l) (k : Fin K) (ω : CS K N MD ME) : 0 ≤ eaveSNR
    hN l k ω := eaveSNR_def (K := K) hN l k ω ▸ (le_sup' (f := fun n ↦ eaveLinkSNR l k n ω)
  (mem_univ ⟨0, hN⟩)).trans' (by rw [eaveLinkSNR_def]; positivity)
private lemma intMG (hME : 1 ≤ ME) (hN : 1 ≤ N) {l : ℝ} (hl : 0 < l) : ∫ y in Ioi (0 : ℝ),
    maxGammaPDFReal ME l N y = 1 := (integral_Ici_eq_integral_Ioi ..).symm.trans <|
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hy ↦ maxGammaPDFReal_of_neg ME l N
    (not_le.mp hy)).trans (integral_maxGammaPDFReal hME hN hl)
private lemma intDMax (hK : 1 ≤ K) (hMD : 1 ≤ MD) (z : unitInterval) {l : ℝ} (hl : 0 < l) :
    Integrable (fun ω : CS K N MD ME ↦ supK hK (destSNR l · ω)) (μC K N MD ME z) ∧ ∀ ω : CS K N
    MD ME, 0 ≤ supK hK (destSNR l · ω) := let k₀ : Fin K := ⟨0, hK⟩; let _ : Nonempty _ := ⟨k₀⟩
  ⟨integrable_sup'_of_integrable fun k ↦ (hasLaw_destSNR_canonical hMD hl z k).integrable <|
    (integrable_pow_gammaMeasure (Nat.cast_pos.mpr hMD) (inv_pos.mpr hl) 1).congr (ae_of_all _
    pow_one), fun ω ↦ (nonneg_destSNR_canonical hl.le k₀ ω).trans (le_supK hK (destSNR l · ω) k₀)⟩
private lemma iSR1Add (hK : 1 ≤ K) (hMD : 1 ≤ MD) (z : unitInterval) {l : ℝ} (hl : 0 < l) {Γ : CS
    K N MD ME → ℝ} (hnn : ∀ᵐ ω ∂μC K N MD ME z, 0 ≤ Γ ω) (hm : AEMeasurable Γ (μC K N MD ME z))
    (hle : ∀ᵐ ω ∂μC K N MD ME z, Γ ω ≤ 1 + supK hK (destSNR l · ω)) : Integrable (secrecyRate ∘ Γ)
    (μC K N MD ME z) := let hd := intDMax hK hMD z hl
  integrable_secrecyRate_of_le_one_add hnn hm hd.1 (ae_of_all _ hd.2) hle
private lemma iSRDiv (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤ ME) (z : unitInterval)
    {lD lE : ℝ} (hD : 0 < lD) (hE : 0 < lE) (idx : CS K N MD ME → Fin K) {Γ : CS K N MD ME → ℝ}
    (hnn : ∀ᵐ ω ∂μC K N MD ME z, 0 ≤ Γ ω) (hm : AEMeasurable Γ (μC K N MD ME z)) (hle : ∀ᵐ ω ∂μC
    K N MD ME z, 0 < eaveSNR hN lE (idx ω) ω → Γ ω ≤ supK hK (destSNR lD · ω) / eaveSNR hN lE
    (idx ω) ω) : Integrable (secrecyRate ∘ Γ) (μC K N MD ME z) :=
  let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩; let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let hd := intDMax hK hMD z hD
  let hZ := ae_all_iff.mpr fun k ↦ ae_pos_eaveSNR_canonical (K := K) (MD := MD) hN hME hE z k
  integrable_secrecyRate_of_le_div hnn hm hd.1 (ae_of_all _ hd.2) (hZ.mono fun _ h ↦ (lt_inf'_iff
    _).2 fun k _ ↦ h k) (integrable_log_inf_of_integrable_log (fun k ↦ (mE hN lE k).aemeasurable)
    fun k ↦ let hl := hasLaw_eaveLinkSNR_canonical (K := K) (MD := MD) hME hE z k
    (funext fun _ ↦ congrArg log (eaveSNR_def (K := K) hN lE k _) : _ = _).symm ▸
    integrable_log_sup_of_integrable_log (fun n ↦ (hl n).aemeasurable) fun n ↦ (hl
    n).integrable_fun_comp (integrable_log_gammaMeasure (Nat.cast_pos.mpr hME) (inv_pos.mpr hE)))
    (hZ.mp (hle.mono fun ω h hZ ↦ (h (hZ _)).trans (div_le_div_of_nonneg_left (hd.2 ω)
    ((lt_inf'_iff _).2 fun k _ ↦ hZ k) (inf'_le _ (mem_univ _)))))
private lemma esrKUMul (z : unitInterval) {fKU fKA : CS K N MD ME → ℝ} (h1 : ∀ᵐ ω ∂μC K N MD ME z,
    0 ≤ fKU ω) (h2 : AEMeasurable fKU (μC K N MD ME z)) (h3 : Integrable (secrecyRate ∘ fKU) (μC K
    N MD ME z)) (h4 : ∀ᵐ ω ∂μC K N MD ME 1, 0 ≤ fKA ω) (h5 : AEMeasurable fKA (μC K N MD ME 1))
    (h6 : Integrable (secrecyRate ∘ fKA) (μC K N MD ME 1)) (hc : ∀ x ∈ Ioi (1 : ℝ), cdf ((μC K N MD
    ME z).map fKU) x = (1 - (z : ℝ)) + (z : ℝ) * cdf ((μC K N MD ME 1).map fKA) x) : esr (μC K N MD
    ME z) fKU = (z : ℝ) * esr (μC K N MD ME 1) fKA := by
  rw [esr_eq_integral_one_sub_cdf h1 h2 h3, esr_eq_integral_one_sub_cdf h4 h5 h6, ← mul_left_comm]
  congr 1; rw [← integral_const_mul]; exact si fun x hx ↦ by rw [hc x hx]; ring
end PrivHelpers
/-! ### Exact ESR of the SS Scheme in the Backhaul KA Scenario (`Eqs. (29)–(34)`) -/
/-- Exact single-pole integral `\mathcal{I}_0^{(k)}` (`Eq. (31)`–`(32)`). -/
@[expose] def ssKAI0 {N : ℕ} (k : ℕ) (n : Fin N) (theta : ℕ) (lamD lamE : ℝ) : ℝ := (((n.1 : ℝ) +
  1) * lamD / ((k : ℝ) * lamE)) ^ (-(theta : ℤ)) * upperIncompleteGamma 0 ((k : ℝ) / lamD) - ∑ r ∈
  Finset.Icc 1 theta, (((n.1 : ℝ) + 1) * lamD / ((k : ℝ) * lamE)) ^ (-((theta - r + 1 : ℕ) : ℤ)) *
  wGamma ((k : ℝ) / lamD) (((n.1 : ℝ) + 1) * lamD / ((k : ℝ) * lamE)) ((r : ℤ) - 1)
theorem ssKAI0_def {N : ℕ} (k : ℕ) (n : Fin N) (theta : ℕ) (lamD lamE : ℝ) : ssKAI0 k n theta
    lamD lamE = (((n.1 : ℝ) + 1) * lamD / ((k : ℝ) * lamE)) ^ (-(theta : ℤ)) *
    upperIncompleteGamma 0 ((k : ℝ) / lamD) - ∑ r ∈ Finset.Icc 1 theta, (((n.1 : ℝ) + 1) * lamD /
    ((k : ℝ) * lamE)) ^ (-((theta - r + 1 : ℕ) : ℤ)) * wGamma ((k : ℝ) / lamD) (((n.1 : ℝ) + 1) *
    lamD / ((k : ℝ) * lamE)) ((r : ℤ) - 1) := rfl
/-- Exact single-pole integral `\mathcal{I}_1^{(k)}` (`Eqs. (33)–(34)`) for `1 ≤ d`. -/
@[expose] def ssKAI1 {N : ℕ} (k : ℕ) (n : Fin N) (d theta : ℕ) (lamD lamE : ℝ) : ℝ := ∑ j ∈
  range d, ((d - 1).choose j : ℝ) * (-(((n.1 : ℝ) + 1) * lamD / ((k : ℝ) * lamE))) ^ (d - 1 - j) *
  wGamma ((k : ℝ) / lamD) (((n.1 : ℝ) + 1) * lamD / ((k : ℝ) * lamE)) ((theta : ℤ) - (j : ℤ) - 1)
theorem ssKAI1_def {N : ℕ} (k : ℕ) (n : Fin N) (d theta : ℕ) (lamD lamE : ℝ) : ssKAI1 k n d theta
    lamD lamE = ∑ j ∈ range d, ((d - 1).choose j : ℝ) * (-(((n.1 : ℝ) + 1) * lamD / ((k : ℝ) *
    lamE))) ^ (d - 1 - j) * wGamma ((k : ℝ) / lamD) (((n.1 : ℝ) + 1) * lamD / ((k : ℝ) * lamE))
    ((theta : ℤ) - (j : ℤ) - 1) := rfl
/-- Exact closed-form ESR of the SS scheme in the backhaul KA scenario (`Eq. (29)`). -/
@[expose] def ssKAExactESR (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : ℝ := (log 2)⁻¹ * ∑ k ∈ Finset.Icc
  1 K, ∑ n : Fin N, ∑ t : Fin k → MDTriple MD, ∑ mE : Fin n.1 → Fin ME, (-1 : ℝ) ^ (k + 1) *
  (K.choose k : ℝ) * zeta ^ k * upsilonSSKA k N MD ME lamD lamE n t mE * if (∑ q, (t q).1.1) - ∑ q,
  (t q).2.2.1 = 0 then ssKAI0 k n (ME + (∑ q, (t q).2.1.1) + ∑ i, (mE i).1) lamD lamE else ssKAI1 k
  n ((∑ q, (t q).1.1) - ∑ q, (t q).2.2.1) (ME + (∑ q, (t q).2.1.1) + ∑ i, (mE i).1) lamD lamE
theorem ssKAExactESR_def (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : ssKAExactESR K N MD ME zeta lamD
    lamE = (log 2)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∑ n : Fin N, ∑ t : Fin k → MDTriple MD, ∑ mE : Fin n.1
    → Fin ME, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) * zeta ^ k * upsilonSSKA k N MD ME lamD lamE n t
    mE * if (∑ q, (t q).1.1) - ∑ q, (t q).2.2.1 = 0 then ssKAI0 k n (ME + (∑ q, (t q).2.1.1) + ∑ i,
    (mE i).1) lamD lamE else ssKAI1 k n ((∑ q, (t q).1.1) - ∑ q, (t q).2.2.1) (ME + (∑ q,
    (t q).2.1.1) + ∑ i, (mE i).1) lamD lamE := rfl
/-- On `CanonicalCSCGSpace`, `secrecyRate ∘ ssKASecrecySNR` is integrable. -/
theorem integrable_secrecyRate_ssKASecrecySNR {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤
    MD) (zeta : unitInterval) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 ≤ lamE) : Integrable
    (fun ω ↦ secrecyRate (ssKASecrecySNR hK hN lamD lamE ω)) (canonicalCSCGMeasure K N MD ME zeta)
    := iSR1Add hK hMD zeta hlamD (nonneg_ssKASecrecySNR hK hN hlamD.le hlamE zeta)
  (aemeasurable_ssKASecrecySNR ..) ((aeHDBd hK hlamD.le zeta).mono fun ω h ↦
    let hk := h (kStarSSKA hK lamD ω); ssKASecrecySNR_def .. ▸ (div_le_self (by linarith [hk.1])
      (le_add_of_nonneg_right (evNN hN hlamE _ ω))).trans (by linarith [hk.2]))
/-- Exact closed-form ESR of the SS scheme in the backhaul KA scenario (`Eqs. (29)–(34)`). -/
theorem esr_ssKA_eq {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤ ME)
    (zeta : unitInterval) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE) :
    esr (canonicalCSCGMeasure K N MD ME zeta) (ssKASecrecySNR hK hN lamD lamE) = ssKAExactESR K N MD
    ME zeta lamD lamE := by
  refine (esrSum4 (nonneg_ssKASecrecySNR hK hN hlamD.le hlamE.le zeta) (aemeasurable_ssKASecrecySNR
    ..) (integrable_secrecyRate_ssKASecrecySNR hK hN hMD zeta hlamD hlamE.le) _ _ (fun k n t mE x ↦
    x ^ ((∑ q, (t q).1.1) - ∑ q, (t q).2.2.1) * exp (-(k : ℝ) * x / lamD) / (x + aK n k lamD lamE)
    ^ (ME + (∑ q, (t q).2.1.1) + sD mE)) (fun x hx ↦ by
      rw [cdf_ssKASecrecySNR_eq hK hN hMD hME zeta hlamD hlamE hx.out.le, ssKAExactCDF_def,
        sub_sub_cancel]; exact sc4 fun _ _ _ _ _ ↦ by dsimp [aK, sD]; ring)
    fun k hk n t mE ↦ ?_).trans (ssKAExactESR_def ..).symm
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (mem_Icc.mp hk).1; have hb := div_pos hk' hlamD
  have ha : 0 < aK n k lamD lamE := by positivity
  have heq (x : ℝ) : -(k : ℝ) * x / lamD = -((k : ℝ) / lamD * x) := (by ring); split_ifs with hd
  · exact ioi_eq (fun x _ ↦ by rw [hd, pow_zero, one_mul, heq]; ring)
      ⟨integrableOn_Ioi_one_exp_neg_div_x_mul_add_pow hb ha _,
        (integral_Ioi_one_exp_neg_div_x_mul_add_pow hb ha (by omega)).trans (ssKAI0_def ..).symm⟩
  · exact ioi_eq (fun (x : ℝ) hx ↦ by rw [heq, pSub1 (zero_lt_one.trans hx).ne' hd]; ring)
      ⟨integrableOn_Ioi_one_pow_mul_exp_neg_div_add_pow hb ha _ _,
      (integral_Ioi_one_pow_mul_exp_neg_div_add_pow hb ha (by omega) _).trans (ssKAI1_def ..).symm⟩
/-! ### High-SNR and Asymptotic ESR of the SS KA Scheme (`Eqs. (35)–(42)`) -/
/-- High-SNR secrecy SNR under suboptimal selection (SS) in the KA scenario. -/
@[expose] def ssKAHighSNRSNR {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (ω :
    CanonicalCSCGSpace K N MD ME) : ℝ := hatGammaD lamD (kStarSSKA hK lamD ω) ω / eaveSNR hN lamE
  (kStarSSKA hK lamD ω) ω
theorem ssKAHighSNRSNR_def {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (ω :
    CanonicalCSCGSpace K N MD ME) : ssKAHighSNRSNR hK hN lamD lamE ω = hatGammaD lamD (kStarSSKA hK
    lamD ω) ω / eaveSNR hN lamE (kStarSSKA hK lamD ω) ω := rfl
/-- On `CanonicalCSCGSpace`, `ssKAHighSNRSNR` is nonnegative almost everywhere. -/
theorem nonneg_ssKAHighSNRSNR {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) {lamD lamE : ℝ} (hlamD : 0
    ≤ lamD) (hlamE : 0 ≤ lamE) (zeta : unitInterval) : ∀ᵐ ω ∂canonicalCSCGMeasure K N MD ME zeta,
    0 ≤ ssKAHighSNRSNR hK hN lamD lamE ω := (aeHDBd hK hlamD zeta).mono fun ω hω ↦
  div_nonneg (hω (kStarSSKA hK lamD ω)).1 (evNN hN hlamE _ ω)
/-- On `CanonicalCSCGSpace`, `ssKAHighSNRSNR` is `AEMeasurable`. -/
theorem aemeasurable_ssKAHighSNRSNR {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ)
    (zeta : unitInterval) : AEMeasurable (@ssKAHighSNRSNR K N MD ME hK hN lamD lamE)
    (canonicalCSCGMeasure K N MD ME zeta) :=
  let hk := (measurable_argmaxFin hK).comp (measurable_pi_iff.mpr (@mHD K N MD ME lamD))
  ((mEval hk (mHD lamD)).div (mEval hk (mE hN lamE))).aemeasurable
/-- On `CanonicalCSCGSpace`, `secrecyRate ∘ ssKAHighSNRSNR` is integrable. -/
theorem integrable_secrecyRate_ssKAHighSNRSNR {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤
    MD) (hME : 1 ≤ ME) (zeta : unitInterval) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE)
    : Integrable (fun ω ↦ secrecyRate (ssKAHighSNRSNR hK hN lamD lamE ω)) (canonicalCSCGMeasure K N
    MD ME zeta) := iSRDiv hK hN hMD hME zeta hlamD hlamE (kStarSSKA hK lamD)
  (nonneg_ssKAHighSNRSNR hK hN hlamD.le hlamE.le zeta) (aemeasurable_ssKAHighSNRSNR ..)
  ((aeHDBd hK hlamD.le zeta).mono fun _ h hZ ↦ div_le_div_of_nonneg_right (h _).2 hZ.le)
/-- Auxiliary coefficient `\Upsilon` for the high-SNR SS KA CDF (`Eq. (36)`). -/
@[expose] def upsilonSSKAHighSNR (k N MD ME : ℕ) (lamD lamE : ℝ) (n : Fin N) (mD : Fin k → Fin
    MD) (mE : Fin n.1 → Fin ME) : ℝ := (-1 : ℝ) ^ n.1 * ((N - 1).choose n.1 : ℝ) * (N : ℝ) * (lamD
  / lamE) ^ (ME + ∑ i, (mE i).1) * Gamma ((ME + (∑ q, (mD q).1) + ∑ i, (mE i).1 : ℕ) : ℝ) / ((k
  : ℝ) ^ (ME + (∑ q, (mD q).1) + ∑ i, (mE i).1) * Gamma (ME : ℝ) * (∏ q, ((mD q).1.factorial : ℝ))
  * (∏ i, ((mE i).1.factorial : ℝ)))
theorem upsilonSSKAHighSNR_def (k N MD ME : ℕ) (lamD lamE : ℝ) (n : Fin N) (mD : Fin k → Fin MD)
    (mE : Fin n.1 → Fin ME) : upsilonSSKAHighSNR k N MD ME lamD lamE n mD mE = (-1 : ℝ) ^ n.1 *
    ((N - 1).choose n.1 : ℝ) * (N : ℝ) * (lamD / lamE) ^ (ME + ∑ i, (mE i).1) * Gamma ((ME + (∑ q,
    (mD q).1) + ∑ i, (mE i).1 : ℕ) : ℝ) / ((k : ℝ) ^ (ME + (∑ q, (mD q).1) + ∑ i, (mE i).1) *
    Gamma (ME : ℝ) * (∏ q, ((mD q).1.factorial : ℝ)) * (∏ i, ((mE i).1.factorial : ℝ))) := rfl
/-- High-SNR closed-form CDF of the secrecy SNR under SS KA (`Eq. (35)`). -/
@[expose] def ssKAHighSNRCDF (K N MD ME : ℕ) (zeta lamD lamE x : ℝ) : ℝ := 1 - ∑ k ∈ Finset.Icc 1
  K, ∑ n : Fin N, ∑ mD : Fin k → Fin MD, ∑ mE : Fin n.1 → Fin ME, (-1 : ℝ) ^ (k + 1) * (K.choose k
  : ℝ) * zeta ^ k * upsilonSSKAHighSNR k N MD ME lamD lamE n mD mE * x ^ (∑ q, (mD q).1) / (x +
  ((n.1 : ℝ) + 1) * lamD / ((k : ℝ) * lamE)) ^ (ME + (∑ q, (mD q).1) + ∑ i, (mE i).1)
theorem ssKAHighSNRCDF_def (K N MD ME : ℕ) (zeta lamD lamE x : ℝ) : ssKAHighSNRCDF K N MD ME zeta
    lamD lamE x = 1 - ∑ k ∈ Finset.Icc 1 K, ∑ n : Fin N, ∑ mD : Fin k → Fin MD, ∑ mE : Fin n.1 →
    Fin ME, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) * zeta ^ k * upsilonSSKAHighSNR k N MD ME lamD
    lamE n mD mE * x ^ (∑ q, (mD q).1) / (x + ((n.1 : ℝ) + 1) * lamD / ((k : ℝ) * lamE)) ^ (ME +
    (∑ q, (mD q).1) + ∑ i, (mE i).1) := rfl
/-- High-SNR single-pole integral `\mathcal{I}_0^{(k)}` (`Eqs. (38)–(39)`) for `mDHat = 0`. -/
@[expose] def ssKAHighSNRI0 (a : ℝ) (phi : ℕ) : ℝ := a ^ (-(phi : ℤ)) * log (1 + a) - ∑ t ∈
  Finset.Icc 2 phi, a ^ (-((phi - t + 1 : ℕ) : ℤ)) / ((t - 1 : ℝ) * (1 + a) ^ (t - 1))
theorem ssKAHighSNRI0_def (a : ℝ) (phi : ℕ) : ssKAHighSNRI0 a phi = a ^ (-(phi : ℤ)) * log (1 + a)
    - ∑ t ∈ Finset.Icc 2 phi, a ^ (-((phi - t + 1 : ℕ) : ℤ)) / ((t - 1 : ℝ) * (1 + a) ^ (t - 1)) :=
  rfl
/-- High-SNR single-pole integral `\mathcal{I}_1^{(k)}` (repaired `Eq. (41)`, `1 ≤ mDHat < phi`). -/
@[expose] def ssKAHighSNRI1 (a : ℝ) (mDHat phi : ℕ) : ℝ := ∑ j ∈ range mDHat, ((mDHat - 1).choose j
  : ℝ) * (-a) ^ (mDHat - 1 - j) / (((phi : ℝ) - (j : ℝ) - 1) * (1 + a) ^ (phi - j - 1))
theorem ssKAHighSNRI1_def (a : ℝ) (mDHat phi : ℕ) : ssKAHighSNRI1 a mDHat phi = ∑ j ∈ range mDHat,
    ((mDHat - 1).choose j : ℝ) * (-a) ^ (mDHat - 1 - j) / (((phi : ℝ) - (j : ℝ) - 1) * (1 + a) ^
    (phi - j - 1)) := rfl
/-- High-SNR closed-form ESR of the SS scheme in the backhaul KA scenario (`Eq. (37)`). -/
@[expose] def ssKAHighSNRESR (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : ℝ := (log 2)⁻¹ * ∑ k ∈
  Finset.Icc 1 K, ∑ n : Fin N, ∑ mD : Fin k → Fin MD, ∑ mE : Fin n.1 → Fin ME, (-1 : ℝ) ^ (k + 1)
  * (K.choose k : ℝ) * zeta ^ k * upsilonSSKAHighSNR k N MD ME lamD lamE n mD mE * if ∑ q,
  (mD q).1 = 0 then ssKAHighSNRI0 (((n.1 : ℝ) + 1) * lamD / ((k : ℝ) * lamE)) (ME + ∑ i,
  (mE i).1) else ssKAHighSNRI1 (((n.1 : ℝ) + 1) * lamD / ((k : ℝ) * lamE)) (∑ q, (mD q).1) (ME +
  (∑ q, (mD q).1) + ∑ i, (mE i).1)
theorem ssKAHighSNRESR_def (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : ssKAHighSNRESR K N MD ME zeta
    lamD lamE = (log 2)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∑ n : Fin N, ∑ mD : Fin k → Fin MD, ∑ mE : Fin
    n.1 → Fin ME, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) * zeta ^ k * upsilonSSKAHighSNR k N MD ME
    lamD lamE n mD mE * if ∑ q, (mD q).1 = 0 then ssKAHighSNRI0 (((n.1 : ℝ) + 1) * lamD / ((k : ℝ)
    * lamE)) (ME + ∑ i, (mE i).1) else ssKAHighSNRI1 (((n.1 : ℝ) + 1) * lamD / ((k : ℝ) * lamE)) (∑
    q, (mD q).1) (ME + (∑ q, (mD q).1) + ∑ i, (mE i).1) := rfl
/-- Asymptotic closed-form ESR `C_{\mathrm{erg}}^\infty` of the SS KA scheme (`Eq. (42)`). -/
@[expose] def ssKAAsympESR (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : ℝ := (log 2)⁻¹ * ∑ k ∈ Finset.Icc
  1 K, ∑ n : Fin N, ∑ mD : Fin k → Fin MD, ∑ mE : Fin n.1 → Fin ME, ((-1 : ℝ) ^ (k + n.1 + 1) *
  (K.choose k : ℝ) * ((N - 1).choose n.1 : ℝ) * zeta ^ k * (N : ℝ) * Gamma ((ME + (∑ q, (mD q).1) +
  ∑ i, (mE i).1 : ℕ) : ℝ) / ((k : ℝ) ^ (∑ q, (mD q).1) * ((n.1 : ℝ) + 1) ^ (ME + ∑ i, (mE i).1) *
  Gamma (ME : ℝ) * (∏ q, ((mD q).1.factorial : ℝ)) * (∏ i, ((mE i).1.factorial : ℝ)))) * if ∑ q, (mD
  q).1 = 0 then log (((n.1 : ℝ) + 1) * lamD / ((k : ℝ) * lamE)) - (harmonic (ME + ∑ i, (mE i).1 - 1)
  : ℝ) else ∑ j ∈ range (∑ q, (mD q).1), (-1 : ℝ) ^ ((∑ q, (mD q).1) - j - 1) * (((∑ q, (mD q).1) -
  1).choose j : ℝ) / (((ME + (∑ q, (mD q).1) + ∑ i, (mE i).1 : ℕ) : ℝ) - (j : ℝ) - 1)
theorem ssKAAsympESR_def (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : ssKAAsympESR K N MD ME zeta lamD
    lamE = (log 2)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∑ n : Fin N, ∑ mD : Fin k → Fin MD, ∑ mE : Fin n.1 →
    Fin ME, ((-1 : ℝ) ^ (k + n.1 + 1) * (K.choose k : ℝ) * ((N - 1).choose n.1 : ℝ) * zeta ^ k * (N
    : ℝ) * Gamma ((ME + (∑ q, (mD q).1) + ∑ i, (mE i).1 : ℕ) : ℝ) / ((k : ℝ) ^ (∑ q, (mD q).1) *
    ((n.1 : ℝ) + 1) ^ (ME + ∑ i, (mE i).1) * Gamma (ME : ℝ) * (∏ q, ((mD q).1.factorial : ℝ)) * (∏
    i, ((mE i).1.factorial : ℝ)))) * if ∑ q, (mD q).1 = 0 then log (((n.1 : ℝ) + 1) * lamD / ((k :
    ℝ) * lamE)) - (harmonic (ME + ∑ i, (mE i).1 - 1) : ℝ) else ∑ j ∈ range (∑ q, (mD q).1), (-1 :
    ℝ) ^ ((∑ q, (mD q).1) - j - 1) * (((∑ q, (mD q).1) - 1).choose j : ℝ) / (((ME + (∑ q, (mD
    q).1) + ∑ i, (mE i).1 : ℕ) : ℝ) - (j : ℝ) - 1) := rfl
private lemma ssKAHighSNRCDF_eq_integral {K N MD ME : ℕ} (hN : 1 ≤ N) (hME : 1 ≤ ME) (z : ℝ)
    {lD lE x : ℝ} (hD : 0 < lD) (hE : 0 < lE) (hx : 0 ≤ x) : ∫ y in Ioi (0 : ℝ), (1 - z * exp
    (-(x * y / lD)) * erlSum MD (x * y / lD)) ^ K * maxGammaPDFReal ME lE N y = ssKAHighSNRCDF K N
    MD ME z lD lE x := by
  let A y := z * (exp (-(x * y / lD)) * erlSum MD (x * y / lD)); let C k (mD : Fin k → Fin MD)
    (n : Fin N) (e : Fin n.1 → Fin ME) := z ^ k * x ^ sD mD / (lD ^ sD mD * fP mD) * mgC ME lE n e
  have hExp k {y : ℝ} (hy : 0 < y) : A y ^ k * maxGammaPDFReal ME lE N y = ∑ mD, ∑ n, ∑ e, C k mD
      n e * (y ^ (ME + sD mD + sD e - 1) * exp (-(((k : ℝ) * x / lD + ((n.1 : ℝ) + 1) / lE) *
      y))) := by
    rw [mul_pow, expErlPow, mul_sum, mul_sum, mgSum hME hN hE hy, sum_mul]; simp_rw [mul_sum]
    refine sc fun mD _ ↦ sc fun n _ ↦ sc fun e _ ↦ ?_; dsimp [C]
    rw [mul_pow, show ME + sD mD + sD e - 1 = sD mD + (ME + sD e - 1) by omega, pow_add, add_mul,
      neg_add, exp_add, div_mul_eq_mul_div (_ * x), mul_assoc (k : ℝ), neg_mul, ← neg_div]; ring
  have hI (k : ℕ) mD := intExp2 (N := N) (ME := ME) (r := fun n ↦ (k : ℝ) * x / lD + ((n.1 : ℝ) +
    1) / lE) (fun _ ↦ by positivity) (by omega : 1 ≤ ME + sD mD) (C k mD)
  have hA k := (IntegrableOn.congr_fun (integrable_finsetSum _ fun mD _ ↦ (hI k mD).1) (fun _ hy
    ↦ (hExp k hy).symm) measurableSet_Ioi).const_mul ((-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ))
  rw [setIntegral_congr_fun measurableSet_Ioi (fun _ _ ↦ by
      simp_rw [mul_assoc z, oneSubPow, sub_mul, one_mul, sum_mul]
      exact congrArg (_ - ·) (sc fun _ _ ↦ mul_assoc ..)),
    integral_sub (integrable_maxGammaPDFReal hME hE N).integrableOn (integrable_finsetSum _ fun k
      _ ↦ hA k), intMG hME hN hE, integral_finsetSum _ fun k _ ↦ hA k, ssKAHighSNRCDF_def]
  refine congrArg (1 - ·) (sc fun k hk ↦ by
    have hkp : (0 : ℝ) < k := Nat.cast_pos.mpr (mem_Icc.mp hk).1
    rw [integral_const_mul, setIntegral_congr_fun measurableSet_Ioi fun _ hy ↦ hExp k hy,
      integral_finsetSum _ fun mD _ ↦ (hI k mD).1, sc fun mD _ ↦ (hI k mD).2, sum_comm]
    simp_rw [mul_sum]; refine sc fun n _ ↦ sc fun mD _ ↦ sc fun e _ ↦ ?_
    rw [show (k : ℝ) * x / lD + ((n.1 : ℝ) + 1) / lE = (k : ℝ) / lD * (x + aK n k lD lE) from
      (by field_simp [hkp.ne', hD.ne', hE.ne']), mul_pow, div_pow, upsilonSSKAHighSNR_def,
      add_right_comm ME (sD mD), pow_add lD, div_pow]; dsimp [C, mgC, fP]
    field_simp [hkp.ne', hD.ne', hE.ne', (Gamma_pos_of_pos (by omega)).ne', fac_ne mD, fac_ne e])
/-- General `(Ω, P)` high-SNR closed-form CDF of `γD k* / γE k*` under SS selection. -/
theorem cdf_ss_highSNR_ratio_eq_closed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD)
    (hME : 1 ≤ ME) {zeta : unitInterval} {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE)
    {γD γE : Fin K → Ω → ℝ} (hindD : iIndepFun γD P) (hlawD : ∀ k, HasLaw (γD k) ((gammaMeasure
    (MD : ℝ) lamD⁻¹).atomMixture 0 (unitInterval.symm zeta)) P) (hlawE : ∀ k, HasLaw (γE k)
    (volume.withDensity fun y ↦ ENNReal.ofReal (maxGammaPDFReal ME lamE N y)) P) (hindDE : IndepFun
    (fun ω k ↦ γD k ω) (fun ω k ↦ γE k ω) P) {x : ℝ} (hx : 0 ≤ x) : cdf (P.map fun ω ↦ γD
    (argmaxFin hK fun k ↦ γD k ω) ω / γE (argmaxFin hK fun k ↦ γD k ω) ω) x = ssKAHighSNRCDF K N
    MD ME zeta lamD lamE x := by
  let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩; let sel ω := argmaxFin hK (γD · ω); have hmD k :=
    (hlawD k).aemeasurable; have _ := isProbabilityMeasure_withDensity_maxGammaPDFReal hME hN hlamE
  have _ := isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hMD) (inv_pos.mpr hlamD)
  have hY := hasLaw_eval_argmax_of_indepFun hmD hlawE hindDE (measurable_argmaxFin hK)
  have hYpos : ∀ᵐ ω ∂P, 0 < γE (sel ω) ω := ae_iff.mpr <| by rw [show {ω | ¬0 < γE (sel ω) ω}
    = (fun ω ↦ γE (sel ω) ω) ⁻¹' Iic 0 by ext; simp, ← Measure.map_apply_of_aemeasurable
    hY.aemeasurable measurableSet_Iic, hY.map_eq, withDensity_apply _ measurableSet_Iic,
    ← Measure.restrict_congr_set Iio_ae_eq_Iic, setLIntegral_congr_fun measurableSet_Iio fun _
    hy ↦ ENNReal.ofReal_eq_zero.mpr (maxGammaPDFReal_of_neg ME lamE N hy).le, lintegral_zero]
  rw [show (fun ω ↦ γD (sel ω) ω / γE (sel ω) ω) = fun ω ↦ supK hK (γD · ω) / γE (sel ω) ω from
    funext fun ω ↦ congrArg (· / _) (argmaxFin_spec hK (γD · ω)), cdf_div_of_indepFun
    (indepFun_eval_argmax_of_indepFun hK hmD hlawE hindDE (measurable_argmaxFin hK)).2 ((funext
    fun _ ↦ sup'_univ_eq_ciSup _ : (fun ω ↦ supK hK (γD · ω)) = _) ▸ .iSup hmD) hY hYpos
    (maxGammaPDFReal_nonneg hME hlamE N) (measurable_maxGammaPDFReal ME lamE N).aemeasurable x,
    ← ssKAHighSNRCDF_eq_integral hN hME (zeta : ℝ) hlamD hlamE hx]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_; have hxy := mul_nonneg hx hy.out.le
  rw [cdf_max_iid hindD hlawD, Fintype.card_fin, Measure.cdf_atomMixture, cdf_gammaMeasure_nat hMD
    hlamD, erlangCDF_of_nonneg MD lamD hxy]; simp only [unitInterval.coe_symm_eq, hxy, ↓reduceIte,
    mul_one, sub_sub_cancel, neg_div, erlSum]; congr 2; ring
/-- On `CanonicalCSCGSpace`, the CDF of `ssKAHighSNRSNR` for `0 ≤ x` equals `ssKAHighSNRCDF`. -/
theorem cdf_ssKAHighSNRSNR_eq {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤
    ME) (zeta : unitInterval) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE) {x : ℝ} (hx : 0
    ≤ x) : cdf ((canonicalCSCGMeasure K N MD ME zeta).map (ssKAHighSNRSNR hK hN lamD lamE)) x =
    ssKAHighSNRCDF K N MD ME zeta lamD lamE x := cdf_ss_highSNR_ratio_eq_closed hK hN hMD hME hlamD
  hlamE ((@iIndepFun_snr_triple_canonical K N MD ME hN lamD lamE zeta).comp (fun _ p ↦ p.1 * p.2.2)
  fun _ ↦ by fun_prop) (hasLaw_hatGammaD_canonical hMD hlamD zeta) (hasLaw_eaveSNR_canonical hN hME
  hlamE zeta) ((@indepFun_dest_backhaul_eave_canonical K N MD ME hN lamD lamE zeta).comp
  (by fun_prop : Measurable fun (f : Fin K → ℝ × ℝ) k ↦ (f k).1 * (f k).2) measurable_id) hx
/-- High-SNR closed-form ESR of the SS scheme in the backhaul KA scenario (`Eq. (37)`). -/
theorem esr_ssKA_highSNR_eq {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤ ME)
    (zeta : unitInterval) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE) : esr
    (canonicalCSCGMeasure K N MD ME zeta) (ssKAHighSNRSNR hK hN lamD lamE) = ssKAHighSNRESR K N MD
    ME zeta lamD lamE := by
  refine (esrSum4 (nonneg_ssKAHighSNRSNR hK hN hlamD.le hlamE.le zeta) (aemeasurable_ssKAHighSNRSNR
    ..) (integrable_secrecyRate_ssKAHighSNRSNR hK hN hMD hME zeta hlamD hlamE) _ _ (fun k n mD mE x
    ↦ x ^ sD mD / (x + aK n k lamD lamE) ^ (ME + sD mD + sD mE)) (fun x hx ↦ by
      rw [cdf_ssKAHighSNRSNR_eq hK hN hMD hME zeta hlamD hlamE (zero_le_one.trans hx.out.le),
        ssKAHighSNRCDF_def, sub_sub_cancel]; exact sc4 fun _ _ _ _ _ ↦ mul_div_assoc _ _ _)
    fun k hk n mD mE ↦ ?_).trans (ssKAHighSNRESR_def ..).symm
  have ha : 0 < aK n k lamD lamE := div_pos (mul_pos (by positivity) hlamD)
    (mul_pos (Nat.cast_pos.mpr (mem_Icc.mp hk).1) hlamE); split_ifs with hmD
  · exact ioi_eq (fun x _ ↦ by dsimp [sD]; rw [hmD, pow_zero, add_zero]; ring)
      ⟨integrableOn_Ioi_one_div_x_mul_add_pow ha (by omega),
        (integral_Ioi_one_div_x_mul_add_pow ha (by omega)).trans (ssKAHighSNRI0_def ..).symm⟩
  · exact ioi_eq (fun x hx ↦ by rw [pSub1 (zero_lt_one.trans hx).ne' hmD]; ring)
      ⟨integrableOn_Ioi_one_pow_div_add_pow ha (by omega), (integral_Ioi_one_pow_div_add_pow ha
        (Nat.pos_of_ne_zero hmD) (by omega)).trans (ssKAHighSNRI1_def ..).symm⟩
/-- Asymptotic ESR convergence `ssKAHighSNRESR - ssKAAsympESR → 0` as `lamD → ∞` (`Eq. (42)`). -/
theorem tendsto_ssKA_highSNR_sub_asymp (K N MD : ℕ) {ME : ℕ} (hME : 1 ≤ ME) (zeta : ℝ)
    {lamE : ℝ} (hlamE : 0 < lamE) : Tendsto (fun lamD ↦ ssKAHighSNRESR K N MD ME zeta lamD lamE -
    ssKAAsympESR K N MD ME zeta lamD lamE) atTop (𝓝 0) := by
  simp_rw [ssKAHighSNRESR_def, ssKAAsympESR_def, ← mul_sub, ← sum_sub_distrib]
  refine mul_zero (log 2)⁻¹ ▸ (tSum0 (Finset.Icc 1 K) fun k hk ↦ tSum0 univ fun n _ ↦ tSum0 univ
    fun mD _ ↦ tSum0 univ fun mE _ ↦ ?_).const_mul (log 2)⁻¹
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (mem_Icc.mp hk).1; let c := ((n.1 : ℝ) + 1) / ((k
    : ℝ) * lamE); have hc : 0 < c := by { positivity }; let C := (-1 : ℝ) ^ (k + n.1 + 1) *
    (K.choose k : ℝ) * ((N - 1).choose n.1 : ℝ) * zeta ^ k * (N : ℝ) * Gamma ((ME + sD mD + sD mE
    : ℕ) : ℝ) / ((k : ℝ) ^ sD mD * ((n.1 : ℝ) + 1) ^ (ME + sD mE) * Gamma (ME : ℝ) * fP mD *
    fP mE)
  have hUps lamD : (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) * zeta ^ k * upsilonSSKAHighSNR k N MD ME
      lamD lamE n mD mE = C * (c * lamD) ^ (ME + sD mE) := by
    dsimp [C, c]; rw [upsilonSSKAHighSNR_def, add_right_comm k n.1 1, pow_add (-1 : ℝ),
      pow_succ (-1 : ℝ), add_right_comm ME (∑ q, (mD q).1), pow_add (k : ℝ), mul_pow, div_pow,
      div_pow]; dsimp [sD, fP]; field_simp [hkpos.ne']; ring
  have hSc {f g : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) (hg : ∀ l > 0, C * f (c * l) = g l) :
      Tendsto g atTop (𝓝 0) :=
    (mul_zero C ▸ ((hf.comp (tendsto_id.const_mul_atTop hc)).const_mul C)).congr' (ev0 hg)
  have ha l : ((n.1 : ℝ) + 1) * l / ((k : ℝ) * lamE) = c * l := by dsimp [c]; ring
  split_ifs with hmD
  · refine hSc (tendsto_singlePoleZero_highSNR_diff (phi := ME + sD mE) (by omega)) fun l hl ↦ by
        rw [hUps, ha, (integral_Ioi_one_div_x_mul_add_pow (mul_pos hc hl) (by omega)).trans
          (ssKAHighSNRI0_def ..).symm, mul_sub, mul_assoc C]
  · have hp := Nat.pos_of_ne_zero hmD; have hlt : sD mD < ME + sD mD + sD mE := by omega
    refine hSc (tendsto_singlePolePow_highSNR_diff hp hlt) fun l hl ↦ by
      rw [hUps, ha, show ME + sD mD + sD mE - sD mD = ME + sD mE by omega,
        (integral_Ioi_one_pow_div_add_pow (mul_pos hc hl) hp hlt).trans
        (ssKAHighSNRI1_def ..).symm, mul_sub, mul_assoc C]
      dsimp [C, sD, fP]; simp_rw [Nat.sub_right_comm _ _ 1, mul_comm ((-1 : ℝ) ^ _)]
private lemma mgSum1 {N ME : ℕ} (hN : 1 ≤ N) (hME : 1 ≤ ME) : ∑ n : Fin N, ∑ e : Fin n.1 → Fin ME,
    (-1 : ℝ) ^ n.1 * ((N - 1).choose n.1 : ℝ) * (N : ℝ) * Gamma ((ME + sD e : ℕ) : ℝ) / (((n.1 :
    ℝ) + 1) ^ (ME + sD e) * Gamma (ME : ℝ) * fP e) = 1 := by
  have h1 := (intExp2 (N := N) (ME := ME) (r := fun n ↦ (n.1 : ℝ) + 1) (fun _ ↦ by positivity)
    hME (mgC ME 1)).2; rw [setIntegral_congr_fun measurableSet_Ioi fun _ hy ↦ by simpa [div_one]
    using (mgSum hME hN one_pos hy).symm, intMG hME hN one_pos] at h1
  refine (sc fun _ _ ↦ sc fun e _ ↦ ?_).trans h1.symm; dsimp [mgC, fP]
  field_simp [(Gamma_pos_of_pos (Nat.cast_pos.mpr hME)).ne', fac_ne e]; simp
/-- Exact affine-logarithmic decomposition of `ssKAAsympESR` (`Eq. (42)` slope identity). -/
theorem ssKAAsympESR_slope_formula {K N MD ME : ℕ} (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤ ME)
    (zeta : ℝ) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE) :
    ssKAAsympESR K N MD ME zeta lamD lamE = (1 - (1 - zeta) ^ K) * (log lamD / log 2) +
    ssKAAsympESR K N MD ME zeta 1 lamE := by
  refine eq_add_of_sub_eq ?_; rw [ssKAAsympESR_def, ssKAAsympESR_def, ← mul_sub, ← sum_sub_distrib,
    oneSubPow zeta, sub_sub_cancel]; refine (congrArg ((log 2)⁻¹ * ·) ((sc fun k hk ↦ ?_).trans
    (sum_mul (Finset.Icc 1 K) _ (log lamD)).symm)).trans (by ring)
  let mD0 : Fin k → Fin MD := fun _ ↦ ⟨0, hMD⟩; simp_rw [← sum_sub_distrib, ← mul_sub]
  rw [sum_comm (s := univ) (t := univ), sum_eq_single mD0 (fun mD _ hne ↦ sum_eq_zero fun _ _ ↦
    sum_eq_zero fun _ _ ↦ by simp [show sD mD ≠ 0 from fun h ↦ hne (funext fun q ↦ Fin.ext
    (sum_eq_zero_iff.mp h q (mem_univ q)))]) (absurd (mem_univ _))]
  refine .symm <| ((mul_one _).symm.trans <| congrArg (_ * ·) (mgSum1 hN hME).symm).trans ?_
  simp_rw [mul_sum]; refine sc fun n _ ↦ sc fun mE _ ↦ ?_
  simp only [mD0, sum_const_zero, ↓reduceIte, add_zero, pow_zero, one_mul, mul_one,
    Nat.factorial_zero, Nat.cast_one, prod_const_one, sub_sub_sub_cancel_right]; rw [mul_comm
    (_ + 1) lamD, mul_div_assoc lamD, log_mul hlamD.ne' (div_pos (by positivity) (mul_pos
    (Nat.cast_pos.mpr (mem_Icc.mp hk).1) hlamE)).ne', add_sub_cancel_right, add_right_comm k
    n.1 1, pow_add (-1 : ℝ)]; ring
/-- The asymptotic ESR slope of `ssKAAsympESR` as `lamD → ∞` is `1 - (1 - zeta) ^ K`. -/
theorem tendsto_ssKAAsympESR_slope {K N MD ME : ℕ} (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤ ME)
    (zeta : ℝ) {lamE : ℝ} (hlamE : 0 < lamE) : Tendsto (fun lamD ↦ ssKAAsympESR K N MD ME zeta
    lamD lamE / (log lamD / log 2)) atTop (𝓝 (1 - (1 - zeta) ^ K)) :=
  (add_zero (1 - (1 - zeta) ^ K) ▸ (tendsto_const_nhds.add ((tendsto_const_nhds (x :=
    ssKAAsympESR K N MD ME zeta 1 lamE)).div_atTop (tendsto_log_atTop.atTop_div_const (log_pos
    one_lt_two))))).congr' ((eventually_gt_atTop (1 : ℝ)).mono fun _ hl ↦ by
      dsimp; rw [ssKAAsympESR_slope_formula hN hMD hME zeta (zero_lt_one.trans hl) hlamE, add_div,
        mul_div_cancel_right₀ _ (div_pos (log_pos hl) (log_pos one_lt_two)).ne'])
/-- The high-SNR ESR slope of `ssKAHighSNRESR` as `lamD → ∞` is `1 - (1 - zeta) ^ K`. -/
theorem tendsto_ssKAHighSNRESR_slope {K N MD ME : ℕ} (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤ ME)
    (zeta : ℝ) {lamE : ℝ} (hlamE : 0 < lamE) : Tendsto (fun lamD ↦ ssKAHighSNRESR K N MD ME zeta
    lamD lamE / (log lamD / log 2)) atTop (𝓝 (1 - (1 - zeta) ^ K)) := by
  simpa using (((tendsto_ssKA_highSNR_sub_asymp K N MD hME zeta hlamE).div_atTop
    (tendsto_log_atTop.atTop_div_const (log_pos one_lt_two))).add
    (tendsto_ssKAAsympESR_slope hN hMD hME zeta hlamE)).congr fun _ ↦ by ring
private lemma tendsto_sr_div {d E : ℝ} (hd : 0 < d) {e : ℝ → ℝ} (he : ∀ l, 0 ≤ e l ∧ e l ≤ E) :
    Tendsto (fun l ↦ secrecyRate ((1 + l * d) / (1 + e l)) / (log l / log 2)) atTop (𝓝 1) := by
  have h1 := ((continuousAt_log hd.ne').tendsto.comp (zero_add d ▸
    tendsto_inv_atTop_zero.add_const d)).div_atTop tendsto_log_atTop
  have h2 : Tendsto (fun l ↦ log (1 + e l) / log l) atTop (𝓝 0) := squeeze_zero'
    ((eventually_gt_atTop 1).mono fun l hl ↦ div_nonneg (log_nonneg (by linarith [(he l).1]))
      (log_pos hl).le) ((eventually_gt_atTop 1).mono fun l hl ↦ div_le_div_of_nonneg_right
      (log_le_log (by linarith [(he l).1]) (by linarith [(he l).2])) (log_pos hl).le)
    ((tendsto_const_nhds (x := log (1 + E))).div_atTop tendsto_log_atTop)
  refine (add_zero (1 : ℝ) ▸ sub_zero (0 : ℝ) ▸ (tendsto_const_nhds (x := (1 : ℝ))).add
    (h1.sub h2)).congr' ((eventually_gt_atTop (max 1 (E / d))).mono fun l hl ↦ ?_)
  obtain ⟨hgt, hEd⟩ := max_lt_iff.mp hl; have hp : 0 < 1 + e l := by linarith [(he l).1]
  have hle := (one_le_div hp).2 (add_le_add le_rfl ((he l).2.trans ((div_lt_iff₀ hd).mp hEd).le))
  dsimp; rw [secrecyRate_of_one_le hle, div_div_div_cancel_right₀ (log_pos one_lt_two).ne',
    show 1 + l * d = l * (l⁻¹ + d) by field_simp [(zero_lt_one.trans hgt).ne'],
    log_div (by positivity) hp.ne', log_mul (zero_lt_one.trans hgt).ne' (by positivity),
    add_sub_assoc, add_div, div_self (log_pos hgt).ne', sub_div]
/-- The exact ESR slope of the SS KA scheme as `lamD → ∞` is `1 - (1 - zeta) ^ K`. -/
theorem tendsto_esr_slope_ssKA {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD)
    (zeta : unitInterval) {lamE : ℝ} (hlamE : 0 ≤ lamE) : Tendsto (fun lamD ↦ esr
    (canonicalCSCGMeasure K N MD ME zeta) (ssKASecrecySNR hK hN lamD lamE) / (log lamD / log 2))
    atTop (𝓝 (1 - (1 - (zeta : ℝ)) ^ K)) := by
  let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩; let P := μC K N MD ME zeta; have hl2 := log_pos one_lt_two
  let D0 (ω : CS K N MD ME) := supK hK (hatGammaD 1 · ω); let M (ω : CS K N MD ME) := supK hK
    (destSNR 1 · ω); let lim := ({ω | 0 < D0 ω}).indicator (1 : CS K N MD ME → ℝ); let F lamD
    (ω : CS K N MD ME) := secrecyRate (ssKASecrecySNR hK hN lamD lamE ω) / (log lamD / log 2)
  have hnum {lamD : ℝ} (hl : 0 < lamD) ω : hatGammaD lamD (kStarSSKA hK lamD ω) ω = lamD * D0 ω :=
    (kStarSSKA_def .. ▸ argmaxFin_spec hK _).trans <| ((Finset.mul₀_sup' hl.le _ univ _).trans <|
      congrArg (supK hK) (funext fun j ↦ by simp [hatGammaD_def, destSNR_def, mul_assoc])).symm
  have hae : ∀ᵐ ω ∂P, 0 ≤ D0 ω ∧ D0 ω ≤ M ω := (aeHDBd hK zero_le_one zeta).mono fun ω h ↦
    ⟨(h ⟨0, hK⟩).1.trans (le_supK hK (hatGammaD 1 · ω) _), sup'_le _ _ fun k _ ↦ (h k).2⟩
  have hbound : ∀ᶠ lamD in atTop, ∀ᵐ ω ∂P, ‖F lamD ω‖ ≤ 1 + M ω / log 2 :=
    (eventually_ge_atTop (2 : ℝ)).mono fun lamD hlD ↦ hae.mp <| (nonneg_ssKASecrecySNR hK hN
      (zero_lt_two.trans_le hlD).le hlamE zeta).mono fun ω h0 ⟨hD0, hDM⟩ ↦ by
      have hl0 := zero_lt_two.trans_le hlD; have hM : 0 ≤ M ω := hD0.trans hDM
      have hll : 0 < log lamD := log_pos (one_lt_two.trans_le hlD)
      rw [norm_of_nonneg (div_nonneg (secrecyRate_nonneg _) (by positivity)), secrecyRate_def,
        div_le_iff₀ (by positivity), mul_div_assoc']
      refine max_le (by positivity) (div_le_div_of_nonneg_right (h0.eq_or_lt.elim (fun e ↦ by
        rw [← e, log_zero]; positivity) fun hp ↦ ?_) hl2.le)
      have h1 := (log_le_log hp (ssKASecrecySNR_def .. ▸ hnum hl0 ω ▸ (div_le_self (by nlinarith)
        (le_add_of_nonneg_right (evNN hN hlamE _ ω))).trans (by nlinarith : 1 + lamD * D0 ω ≤
        lamD * (1 + M ω)))).trans_eq (log_mul hl0.ne' (by linarith))
      rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc]
      nlinarith [log_le_sub_one_of_pos (x := 1 + M ω) (by linarith), mul_le_mul_of_nonneg_left
        ((one_le_div hl2).2 (log_le_log zero_lt_two hlD)) hM]
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun lamD ↦ F lamD ω) atTop (𝓝 (lim ω)) := hae.mono fun ω ⟨hD0, _⟩
      ↦ hD0.eq_or_lt.elim (fun h0 ↦ (show lim ω = 0 by simp [lim, h0]) ▸ tendsto_const_nhds.congr'
    (ev0 fun lamD hlD ↦ by
      dsimp [F]; rw [ssKASecrecySNR_def, hnum hlD ω, ← h0, mul_zero, add_zero, one_div,
        secrecyRate_of_le_one (inv_nonneg.mpr (add_nonneg zero_le_one (evNN hN hlamE _ ω)))
          (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (evNN hN hlamE _ ω))), zero_div]))
    fun hpos ↦ (show lim ω = 1 by simp [lim, hpos]) ▸ (tendsto_sr_div hpos fun _ ↦ ⟨evNN hN hlamE _
      ω, single_le_sum (fun k _ ↦ evNN hN hlamE k ω) (mem_univ _)⟩).congr'
      (ev0 fun _ hlD ↦ by dsimp [F]; rw [ssKASecrecySNR_def, hnum hlD ω])
  have hD0m : Measurable D0 := (funext fun _ ↦ sup'_univ_eq_ciSup _ : D0 = _) ▸ .iSup (mHD 1)
  have _ := isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hMD) (inv_pos.mpr one_pos)
  have hind : iIndepFun (fun k ω ↦ hatGammaD 1 k ω) P := (@iIndepFun_snr_triple_canonical K N MD ME
    hN 1 lamE zeta).comp (fun _ p ↦ p.1 * p.2.2) fun _ ↦ by fun_prop
  have hint : ∫ ω, lim ω ∂P = 1 - (1 - (zeta : ℝ)) ^ K := by
    rw [integral_indicator_one (measurableSet_lt measurable_const hD0m), show {ω | 0 < D0 ω} =
      ({ω | D0 ω ≤ 0})ᶜ by ext; simp, measureReal_compl (measurableSet_le hD0m measurable_const),
      probReal_univ, measureReal_setOf_max_le_iid hind (hasLaw_hatGammaD_canonical hMD one_pos
      zeta), Fintype.card_fin, Measure.cdf_atomMixture, cdf_gammaMeasure_nat hMD one_pos,
      erlangCDF_of_nonneg MD 1 le_rfl, ← Nat.sub_add_cancel hMD]; simp [sum_range_succ']
  exact (hint ▸ tendsto_integral_filter_of_dominated_convergence (fun ω ↦ 1 + M ω / log 2)
    (Eventually.of_forall fun lamD ↦ ((measurable_secrecyRate.comp_aemeasurable
      (aemeasurable_ssKASecrecySNR hK hN lamD lamE zeta)).div_const _).aestronglyMeasurable) hbound
    ((integrable_const 1).add ((intDMax hK hMD zeta one_pos).1.div_const (log 2))) hlim).congr
    fun _ ↦ by dsimp [F]; rw [esr_def, integral_div]
/-! ### Exact, High-SNR, and Asymptotic ESR of the SS KU Scheme (`Eqs. (63)–(66)`) -/
/-- High-SNR secrecy SNR under suboptimal selection (SS) in the KU scenario. -/
@[expose] def ssKUHighSNRSNR {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (ω :
    CanonicalCSCGSpace K N MD ME) : ℝ := (destSNR lamD (kStarSSKU hK lamD ω) ω / eaveSNR hN lamE
  (kStarSSKU hK lamD ω) ω) * backhaulInd (kStarSSKU hK lamD ω) ω
theorem ssKUHighSNRSNR_def {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ) (ω :
    CanonicalCSCGSpace K N MD ME) : ssKUHighSNRSNR hK hN lamD lamE ω = (destSNR lamD (kStarSSKU hK
    lamD ω) ω / eaveSNR hN lamE (kStarSSKU hK lamD ω) ω) * backhaulInd (kStarSSKU hK lamD ω) ω :=
  rfl
/-- On `CanonicalCSCGSpace`, `ssKUHighSNRSNR` is nonnegative almost everywhere. -/
theorem nonneg_ssKUHighSNRSNR {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) {lamD lamE : ℝ} (hlamD : 0
    ≤ lamD) (hlamE : 0 ≤ lamE) (zeta : unitInterval) : ∀ᵐ ω ∂canonicalCSCGMeasure K N MD ME zeta,
    0 ≤ ssKUHighSNRSNR hK hN lamD lamE ω := (aeBI zeta).mono fun ω h ↦ mul_nonneg (div_nonneg
  (nonneg_destSNR_canonical hlamD _ ω) (evNN hN hlamE _ ω)) (h _).1
/-- On `CanonicalCSCGSpace`, `ssKUHighSNRSNR` is `AEMeasurable`. -/
theorem aemeasurable_ssKUHighSNRSNR {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (lamD lamE : ℝ)
    (zeta : unitInterval) : AEMeasurable (@ssKUHighSNRSNR K N MD ME hK hN lamD lamE)
    (canonicalCSCGMeasure K N MD ME zeta) :=
  let hk := (measurable_argmaxFin hK).comp (measurable_pi_iff.mpr (@mDest K N MD ME lamD))
  (((mEval hk (mDest lamD)).div (mEval hk (mE hN lamE))).mul (mEval hk mBI)).aemeasurable
/-- On `CanonicalCSCGSpace`, `secrecyRate ∘ ssKUSecrecySNR` is integrable. -/
theorem integrable_secrecyRate_ssKUSecrecySNR {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤
    MD) (zeta : unitInterval) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 ≤ lamE) : Integrable
    (fun ω ↦ secrecyRate (ssKUSecrecySNR hK hN lamD lamE ω)) (canonicalCSCGMeasure K N MD ME zeta)
    := iSR1Add hK hMD zeta hlamD (nonneg_ssKUSecrecySNR hK hN hlamD.le hlamE zeta)
  (aemeasurable_ssKUSecrecySNR ..) ((aeBI zeta).mono fun ω h ↦ ssKUSecrecySNR_def .. ▸
  (mul_le_of_le_one_right (nonneg_ssKUBaseSNR hK hN hlamD.le hlamE ω) (h _).2).trans
  (ssKUBaseSNR_def .. ▸ (div_le_self (add_nonneg zero_le_one (nonneg_destSNR_canonical hlamD.le _
  ω)) (le_add_of_nonneg_right (evNN hN hlamE _ ω))).trans (add_le_add le_rfl (le_supK hK
  (destSNR lamD · ω) _))))
/-- On `CanonicalCSCGSpace`, `secrecyRate ∘ ssKUHighSNRSNR` is integrable. -/
theorem integrable_secrecyRate_ssKUHighSNRSNR {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤
    MD) (hME : 1 ≤ ME) (zeta : unitInterval) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE)
    : Integrable (fun ω ↦ secrecyRate (ssKUHighSNRSNR hK hN lamD lamE ω)) (canonicalCSCGMeasure K N
    MD ME zeta) := iSRDiv hK hN hMD hME zeta hlamD hlamE (kStarSSKU hK lamD)
  (nonneg_ssKUHighSNRSNR hK hN hlamD.le hlamE.le zeta) (aemeasurable_ssKUHighSNRSNR ..)
  ((aeBI zeta).mono fun ω h hZ ↦ ssKUHighSNRSNR_def .. ▸ (mul_le_of_le_one_right (div_nonneg
    (nonneg_destSNR_canonical hlamD.le _ ω) hZ.le) (h _).2).trans (div_le_div_of_nonneg_right
    (le_supK hK (destSNR lamD · ω) _) hZ.le))
/-- Exact closed-form ESR of the SS scheme in the backhaul KU scenario (`Eq. (63)`). -/
@[expose] def ssKUExactESR (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : ℝ := (log 2)⁻¹ * ∑ k ∈ Finset.Icc
  1 K, ∑ n : Fin N, ∑ t : Fin k → MDTriple MD, ∑ mE : Fin n.1 → Fin ME, (-1 : ℝ) ^ (k + 1) *
  (K.choose k : ℝ) * zeta * upsilonSSKA k N MD ME lamD lamE n t mE * if (∑ q, (t q).1.1) - ∑ q, (t
  q).2.2.1 = 0 then ssKAI0 k n (ME + (∑ q, (t q).2.1.1) + ∑ i, (mE i).1) lamD lamE else ssKAI1 k n
  ((∑ q, (t q).1.1) - ∑ q, (t q).2.2.1) (ME + (∑ q, (t q).2.1.1) + ∑ i, (mE i).1) lamD lamE
theorem ssKUExactESR_def (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : ssKUExactESR K N MD ME zeta lamD
    lamE = (log 2)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∑ n : Fin N, ∑ t : Fin k → MDTriple MD, ∑ mE : Fin n.1
    → Fin ME, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) * zeta * upsilonSSKA k N MD ME lamD lamE n t mE
    * if (∑ q, (t q).1.1) - ∑ q, (t q).2.2.1 = 0 then ssKAI0 k n (ME + (∑ q, (t q).2.1.1) + ∑ i,
    (mE i).1) lamD lamE else ssKAI1 k n ((∑ q, (t q).1.1) - ∑ q, (t q).2.2.1) (ME + (∑ q,
    (t q).2.1.1) + ∑ i, (mE i).1) lamD lamE := rfl
/-- Exact SS KU ESR equals `zeta` times the perfect-backhaul (`zeta = 1`) exact SS KA ESR. -/
theorem ssKUExactESR_eq_zeta_mul (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : ssKUExactESR K N MD ME zeta
    lamD lamE = zeta * ssKAExactESR K N MD ME 1 lamD lamE :=
  sum4Z zeta _ _ fun _ _ _ _ _ ↦ by simp only [one_pow, mul_one]; ring
/-- High-SNR closed-form CDF of the secrecy SNR under SS KU (`Eq. (64)`). -/
@[expose] def ssKUHighSNRCDF (K N MD ME : ℕ) (zeta lamD lamE x : ℝ) : ℝ := 1 - ∑ k ∈ Finset.Icc 1
  K, ∑ n : Fin N, ∑ mD : Fin k → Fin MD, ∑ mE : Fin n.1 → Fin ME, (-1 : ℝ) ^ (k + 1) * zeta *
  (K.choose k : ℝ) * upsilonSSKAHighSNR k N MD ME lamD lamE n mD mE * x ^ (∑ q, (mD q).1) / (x +
  ((n.1 : ℝ) + 1) * lamD / ((k : ℝ) * lamE)) ^ (ME + (∑ q, (mD q).1) + ∑ i, (mE i).1)
theorem ssKUHighSNRCDF_def (K N MD ME : ℕ) (zeta lamD lamE x : ℝ) : ssKUHighSNRCDF K N MD ME zeta
    lamD lamE x = 1 - ∑ k ∈ Finset.Icc 1 K, ∑ n : Fin N, ∑ mD : Fin k → Fin MD, ∑ mE : Fin n.1 →
    Fin ME, (-1 : ℝ) ^ (k + 1) * zeta * (K.choose k : ℝ) * upsilonSSKAHighSNR k N MD ME lamD lamE n
    mD mE * x ^ (∑ q, (mD q).1) / (x + ((n.1 : ℝ) + 1) * lamD / ((k : ℝ) * lamE)) ^ (ME + (∑ q,
    (mD q).1) + ∑ i, (mE i).1) := rfl
/-- Mixture decomposition of `ssKUHighSNRCDF` via the perfect-backhaul `ssKAHighSNRCDF`. -/
theorem ssKUHighSNRCDF_eq_mix (K N MD ME : ℕ) (zeta lamD lamE x : ℝ) : ssKUHighSNRCDF K N MD ME
    zeta lamD lamE x = (1 - zeta) + zeta * ssKAHighSNRCDF K N MD ME 1 lamD lamE x := by
  rw [ssKUHighSNRCDF_def, ssKAHighSNRCDF_def, mul_sub, mul_one, add_sub_assoc', sub_add_cancel]
  simp_rw [mul_sum]; exact congrArg (1 - ·) (sc4 fun _ _ _ _ _ ↦ by simp; ring)
/-- High-SNR closed-form ESR of the SS scheme in the backhaul KU scenario (`Eq. (65)`). -/
@[expose] def ssKUHighSNRESR (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : ℝ := (log 2)⁻¹ * ∑ k ∈
  Finset.Icc 1 K, ∑ n : Fin N, ∑ mD : Fin k → Fin MD, ∑ mE : Fin n.1 → Fin ME, (-1 : ℝ) ^ (k + 1)
  * (K.choose k : ℝ) * zeta * upsilonSSKAHighSNR k N MD ME lamD lamE n mD mE * if ∑ q, (mD q).1 =
  0 then ssKAHighSNRI0 (((n.1 : ℝ) + 1) * lamD / ((k : ℝ) * lamE)) (ME + ∑ i, (mE i).1) else
  ssKAHighSNRI1 (((n.1 : ℝ) + 1) * lamD / ((k : ℝ) * lamE)) (∑ q, (mD q).1) (ME + (∑ q, (mD q).1)
  + ∑ i, (mE i).1)
theorem ssKUHighSNRESR_def (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : ssKUHighSNRESR K N MD ME zeta
    lamD lamE = (log 2)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∑ n : Fin N, ∑ mD : Fin k → Fin MD, ∑ mE : Fin
    n.1 → Fin ME, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) * zeta * upsilonSSKAHighSNR k N MD ME lamD
    lamE n mD mE * if ∑ q, (mD q).1 = 0 then ssKAHighSNRI0 (((n.1 : ℝ) + 1) * lamD / ((k : ℝ) *
    lamE)) (ME + ∑ i, (mE i).1) else ssKAHighSNRI1 (((n.1 : ℝ) + 1) * lamD / ((k : ℝ) * lamE)) (∑
    q, (mD q).1) (ME + (∑ q, (mD q).1) + ∑ i, (mE i).1) := rfl
/-- High-SNR SS KU ESR equals `zeta` times the perfect-backhaul high-SNR SS KA ESR. -/
theorem ssKUHighSNRESR_eq_zeta_mul (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : ssKUHighSNRESR K N MD ME
    zeta lamD lamE = zeta * ssKAHighSNRESR K N MD ME 1 lamD lamE :=
  sum4Z zeta _ _ fun _ _ _ _ _ ↦ by simp only [one_pow, mul_one]; ring
/-- Asymptotic closed-form ESR `C_{\mathrm{erg}}^\infty` of the SS KU scheme (`Eq. (66)`). -/
@[expose] def ssKUAsympESR (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : ℝ := (log 2)⁻¹ * ∑ k ∈ Finset.Icc
  1 K, ∑ n : Fin N, ∑ mD : Fin k → Fin MD, ∑ mE : Fin n.1 → Fin ME, ((-1 : ℝ) ^ (k + n.1 + 1) *
  (K.choose k : ℝ) * ((N - 1).choose n.1 : ℝ) * zeta * (N : ℝ) * Gamma ((ME + (∑ q, (mD q).1) + ∑ i,
  (mE i).1 : ℕ) : ℝ) / ((k : ℝ) ^ (∑ q, (mD q).1) * ((n.1 : ℝ) + 1) ^ (ME + ∑ i, (mE i).1) * Gamma
  (ME : ℝ) * (∏ q, ((mD q).1.factorial : ℝ)) * (∏ i, ((mE i).1.factorial : ℝ)))) * if ∑ q, (mD q).1
  = 0 then log (((n.1 : ℝ) + 1) * lamD / ((k : ℝ) * lamE)) - (harmonic (ME + ∑ i, (mE i).1 - 1) : ℝ)
  else ∑ j ∈ range (∑ q, (mD q).1), (-1 : ℝ) ^ ((∑ q, (mD q).1) - j - 1) * (((∑ q, (mD q).1) -
  1).choose j : ℝ) / (((ME + (∑ q, (mD q).1) + ∑ i, (mE i).1 : ℕ) : ℝ) - (j : ℝ) - 1)
theorem ssKUAsympESR_def (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : ssKUAsympESR K N MD ME zeta lamD
    lamE = (log 2)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∑ n : Fin N, ∑ mD : Fin k → Fin MD, ∑ mE : Fin n.1 →
    Fin ME, ((-1 : ℝ) ^ (k + n.1 + 1) * (K.choose k : ℝ) * ((N - 1).choose n.1 : ℝ) * zeta * (N :
    ℝ) * Gamma ((ME + (∑ q, (mD q).1) + ∑ i, (mE i).1 : ℕ) : ℝ) / ((k : ℝ) ^ (∑ q, (mD q).1) *
    ((n.1 : ℝ) + 1) ^ (ME + ∑ i, (mE i).1) * Gamma (ME : ℝ) * (∏ q, ((mD q).1.factorial : ℝ)) * (∏
    i, ((mE i).1.factorial : ℝ)))) * if ∑ q, (mD q).1 = 0 then log (((n.1 : ℝ) + 1) * lamD / ((k :
    ℝ) * lamE)) - (harmonic (ME + ∑ i, (mE i).1 - 1) : ℝ) else ∑ j ∈ range (∑ q, (mD q).1), (-1 :
    ℝ) ^ ((∑ q, (mD q).1) - j - 1) * (((∑ q, (mD q).1) - 1).choose j : ℝ) / (((ME + (∑ q, (mD
    q).1) + ∑ i, (mE i).1 : ℕ) : ℝ) - (j : ℝ) - 1) := rfl
/-- Asymptotic SS KU ESR equals `zeta` times the perfect-backhaul asymptotic SS KA ESR. -/
theorem ssKUAsympESR_eq_zeta_mul (K N MD ME : ℕ) (zeta lamD lamE : ℝ) : ssKUAsympESR K N MD ME zeta
    lamD lamE = zeta * ssKAAsympESR K N MD ME 1 lamD lamE :=
  sum4Z zeta _ _ fun _ _ _ _ _ ↦ by simp only [one_pow, mul_one]; ring
/-- The SS KU ESR equals `(zeta : ℝ)` times the perfect-backhaul (`zeta = 1`) SS KA ESR. -/
theorem esr_ssKUSecrecySNR_eq_zeta_mul {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD)
    (zeta : unitInterval) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 ≤ lamE) : esr
    (canonicalCSCGMeasure K N MD ME zeta) (ssKUSecrecySNR hK hN lamD lamE) = (zeta : ℝ) * esr
    (canonicalCSCGMeasure K N MD ME 1) (ssKASecrecySNR hK hN lamD lamE) :=
  esrKUMul zeta (nonneg_ssKUSecrecySNR hK hN hlamD.le hlamE zeta) (aemeasurable_ssKUSecrecySNR ..)
    (integrable_secrecyRate_ssKUSecrecySNR hK hN hMD zeta hlamD hlamE) (nonneg_ssKASecrecySNR hK hN
    hlamD.le hlamE 1) (aemeasurable_ssKASecrecySNR ..) (integrable_secrecyRate_ssKASecrecySNR hK hN
    hMD 1 hlamD hlamE) fun x (hx : 1 < x) ↦ by
    have hr := div_nonneg (log_nonneg hx.le) (log_pos one_lt_two).le
    simpa [sop_eq_cdf (nonneg_ssKUSecrecySNR hK hN hlamD.le hlamE zeta) (aemeasurable_ssKUSecrecySNR
      ..) hr, sop_eq_cdf (nonneg_ssKASecrecySNR hK hN hlamD.le hlamE 1) (aemeasurable_ssKASecrecySNR
      ..) hr, rpow_def_of_pos zero_lt_two, mul_div_cancel₀ _ (log_pos one_lt_two).ne', exp_log
      (zero_lt_one.trans hx)] using sop_ssKUSecrecySNR_eq_mix (MD := MD) (ME := ME) hK hN zeta
      hlamD.le hlamE hr
/-- Exact closed-form ESR of the SS scheme in the backhaul KU scenario (`Eq. (63)`). -/
theorem esr_ssKU_eq {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤ ME)
    (zeta : unitInterval) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE) : esr
    (canonicalCSCGMeasure K N MD ME zeta) (ssKUSecrecySNR hK hN lamD lamE) = ssKUExactESR K N MD ME
    zeta lamD lamE := (esr_ssKUSecrecySNR_eq_zeta_mul hK hN hMD zeta hlamD hlamE.le).trans <| by
  rw [esr_ssKA_eq hK hN hMD hME 1 hlamD hlamE, ssKUExactESR_eq_zeta_mul]; rfl
/-- On `CanonicalCSCGSpace`, the CDF of `ssKUHighSNRSNR` for `0 ≤ x` equals `ssKUHighSNRCDF`. -/
theorem cdf_ssKUHighSNRSNR_eq {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤
    ME) (zeta : unitInterval) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE) {x : ℝ} (hx : 0
    ≤ x) : cdf ((canonicalCSCGMeasure K N MD ME zeta).map (ssKUHighSNRSNR hK hN lamD lamE)) x =
    ssKUHighSNRCDF K N MD ME zeta lamD lamE x := by
  let hkSel : Measurable fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ argmaxFin hK p.1 :=
    (measurable_argmaxFin hK).comp measurable_fst
  have hk := (measurable_argmaxFin hK).comp (measurable_pi_iff.mpr (@mDest K N MD ME lamD))
  have hBI := (indepFun_eval_selector_ku (fun k ↦ (@mDest K N MD ME lamD k).aemeasurable)
    (fun k ↦ (@mE K N MD ME hN lamE k).aemeasurable) (hasLaw_backhaulInd_canonical zeta)
    (indepFun_dest_eave_with_backhaul_canonical hN lamD lamE zeta) hkSel).2.comp
    ((mEval hkSel fun k ↦ (measurable_pi_apply k).comp measurable_fst).div
      (mEval hkSel fun k ↦ (measurable_pi_apply k).comp measurable_snd)) measurable_id
  simp only [Function.comp_def, Pi.div_apply, id_eq, ← kStarSSKU_def] at hBI
  exact (cdf_ku_mixture hBI ((mEval hk (mDest lamD)).div (mEval hk (mE hN lamE))).aemeasurable
    (hasLaw_backhaulInd_kStarSSKU hK hN lamD lamE zeta) hx).trans <| by
    simp_rw [kStarSSKU_def]
    rw [cdf_ss_highSNR_ratio_eq_closed hK hN hMD hME (zeta := 1) hlamD hlamE
      (iIndepFun_destSNR_canonical hN lamD lamE zeta) (fun k ↦ (atomMixture_zero_eq_self
      (gammaMeasure (MD : ℝ) lamD⁻¹)).symm ▸ hasLaw_destSNR_canonical hMD hlamD zeta k)
      (hasLaw_eaveSNR_canonical hN hME hlamE zeta) ((indepFun_dest_eave_backhaul_canonical hN lamD
      lamE zeta).comp measurable_id ((by fun_prop) : Measurable fun (f : Fin K → ℝ × ℝ) k ↦ (f
      k).1)) hx, uI_one, ssKUHighSNRCDF_eq_mix]
/-- High-SNR closed-form ESR of the SS scheme in the backhaul KU scenario (`Eq. (65)`). -/
theorem esr_ssKU_highSNR_eq {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD) (hME : 1 ≤ ME)
    (zeta : unitInterval) {lamD lamE : ℝ} (hlamD : 0 < lamD) (hlamE : 0 < lamE) : esr
    (canonicalCSCGMeasure K N MD ME zeta) (ssKUHighSNRSNR hK hN lamD lamE) = ssKUHighSNRESR K N MD
    ME zeta lamD lamE := (esrKUMul zeta (nonneg_ssKUHighSNRSNR hK hN hlamD.le hlamE.le zeta)
  (aemeasurable_ssKUHighSNRSNR ..) (integrable_secrecyRate_ssKUHighSNRSNR hK hN hMD hME zeta hlamD
  hlamE) (nonneg_ssKAHighSNRSNR hK hN hlamD.le hlamE.le 1) (aemeasurable_ssKAHighSNRSNR ..)
  (integrable_secrecyRate_ssKAHighSNRSNR hK hN hMD hME 1 hlamD hlamE) fun x (hx : 1 < x) ↦ by
    rw [cdf_ssKUHighSNRSNR_eq hK hN hMD hME zeta hlamD hlamE (by linarith), ssKUHighSNRCDF_eq_mix,
      cdf_ssKAHighSNRSNR_eq hK hN hMD hME 1 hlamD hlamE (by linarith), uI_one]).trans <| by
  rw [esr_ssKA_highSNR_eq hK hN hMD hME 1 hlamD hlamE, uI_one, ssKUHighSNRESR_eq_zeta_mul]
/-- Asymptotic SS KU ESR convergence `ssKUHighSNRESR - ssKUAsympESR → 0` (`Eq. (66)`). -/
theorem tendsto_ssKU_highSNR_sub_asymp (K N MD : ℕ) {ME : ℕ} (hME : 1 ≤ ME) (zeta : ℝ) {lamE : ℝ}
    (hlamE : 0 < lamE) : Tendsto (fun lamD ↦ ssKUHighSNRESR K N MD ME zeta lamD lamE -
    ssKUAsympESR K N MD ME zeta lamD lamE) atTop (𝓝 0) := by
  simpa [ssKUHighSNRESR_eq_zeta_mul, ssKUAsympESR_eq_zeta_mul, ← mul_sub] using
    (tendsto_ssKA_highSNR_sub_asymp K N MD hME 1 hlamE).const_mul zeta
/-- The high-SNR ESR slope of `ssKUHighSNRESR` as `lamD → ∞` is `zeta`. -/
theorem tendsto_ssKUHighSNRESR_slope {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD)
    (hME : 1 ≤ ME) (zeta : ℝ) {lamE : ℝ} (hlamE : 0 < lamE) : Tendsto (fun lamD ↦ ssKUHighSNRESR K
    N MD ME zeta lamD lamE / (log lamD / log 2)) atTop (𝓝 zeta) := by
  simpa [ssKUHighSNRESR_eq_zeta_mul, mul_div_assoc, zero_pow (Nat.one_le_iff_ne_zero.mp hK)] using
    (tendsto_ssKAHighSNRESR_slope (K := K) hN hMD hME 1 hlamE).const_mul zeta
/-- The exact ESR slope of the SS KU scheme as `lamD → ∞` is `(zeta : ℝ)`. -/
theorem tendsto_esr_slope_ssKU {K N MD ME : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hMD : 1 ≤ MD)
    (zeta : unitInterval) {lamE : ℝ} (hlamE : 0 ≤ lamE) : Tendsto (fun lamD ↦ esr
    (canonicalCSCGMeasure K N MD ME zeta) (ssKUSecrecySNR hK hN lamD lamE) / (log lamD / log 2))
    atTop (𝓝 (zeta : ℝ)) := by
  simpa [zero_pow (by omega : K ≠ 0)] using ((tendsto_esr_slope_ssKA (MD := MD) (ME := ME) hK hN
    hMD 1 hlamE).const_mul (zeta : ℝ)).congr' (ev0 fun _ hlD ↦ by
      rw [esr_ssKUSecrecySNR_eq_zeta_mul hK hN hMD zeta hlD hlamE, mul_div_assoc])
end
end Papers.arxiv_2212_11543
end
