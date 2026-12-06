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

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Errata Counterexamples for Printed Formulas in `arXiv:2212.11543v1`

Compiling counterexamples on `CanonicalCSCGSpace` and integral carriers demonstrating five
printed formula discrepancies in `main.tex` (`arXiv:2212.11543v1`):
- Eq. (12) (`main.tex:300`): omits the factorial `!` on `m_E^{(i)}`.
- Eq. (15) (`main.tex:333`): omits `\zeta` before the series and miswrites
  the Taylor expansion indices.
- Eq. (22) (`main.tex:404`): omits `\Gamma(M_E)` in the denominator.
- Eq. (41) (`main.tex:555`): omits `\widehat{m}_D^{(k)}` in the exponent of
  `1 + a`.
- Eq. (61) (`main.tex:725`): prints
  `\widehat{m}_E^{(k)} - \widehat{\beta}^{(k)}` instead of
  `\widehat{m}_D^{(k)} - \widehat{\beta}^{(k)}`.

## Main declarations
* `upsilonSSKAPrinted`, `ssKAExactCDFPrinted`, `erratum_eq12_upsilon_mismatch`,
  `erratum_eq12_sop_mismatch`: counterexamples for the omitted factorial in `\Upsilon`.
* `hatGammaDCDFPrinted`, `erratum_eq16_cdf_mismatch_zeta_half`,
  `erratum_eq16_cdf_mismatch_MD_two`: counterexamples for the backhaul-modulated destination SNR
  series expansion.
* `osKAPerfectAsympConstPrinted`, `erratum_eq24_const_mismatch`: constant and asymptotic-limit
  counterexamples for the omitted `\Gamma(M_E)` denominator factor.
* `i1HighSNRSSKAPrinted`, `erratum_eq45_integral_mismatch`: exact integral mismatch for the
  omitted `\widehat{m}_D^{(k)}` in the `(1 + a)` denominator exponent.
* `i1AsympOSCase1Printed`, `erratum_eq63_asymp_limit_mismatch`: high-SNR asymptotic limit and
  pointwise evaluation mismatch for the exponent `\widehat{m}_E^{(k)}`.
-/

public section
namespace Papers.arxiv_2212_11543
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open Real (exp Gamma)
open scoped Topology unitInterval

private lemma gamma_nat_eval (n : ℕ) : Gamma ((n + 1 : ℕ) : ℝ) = (n.factorial : ℝ) := by
  simp [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]

private lemma gamma3_eq : Gamma (3 : ℝ) = 2 := by
  simp [Nat.factorial]

private lemma gamma4_eq : Gamma (4 : ℝ) = 6 := by
  simp [Nat.factorial]

/-! ### Printed `\Upsilon` and Exact SS KA CDF -/

/-- Printed SS KA auxiliary coefficient `\Upsilon` with `∏ i, mE i` instead of `∏ i, (mE i)!`. -/
@[expose] def upsilonSSKAPrinted (k N MD ME : ℕ) (lamD lamE : ℝ) (n : Fin N)
    (t : Fin k → MDTriple MD) (mE : Fin n.1 → Fin ME) : ℝ :=
  (-1 : ℝ) ^ n.1 * ((N - 1).choose n.1 : ℝ) * (∏ q : Fin k, (-1 : ℝ) ^ (t q).2.2.1 *
    ((t q).1.1.choose (t q).2.1.1 : ℝ) * (((t q).1.1 - (t q).2.1.1).choose (t q).2.2.1 : ℝ) *
    lamD ^ (((t q).2.1.1 : ℤ) - ((t q).1.1 : ℤ)) /
    ((k : ℝ) ^ (t q).2.1.1 * ((t q).1.1.factorial : ℝ))) * (N : ℝ) * exp ((k : ℝ) / lamD) *
    lamD ^ (ME + ∑ i, (mE i).1) * Gamma ((ME + (∑ q, (t q).2.1.1) + ∑ i, (mE i).1 : ℕ) : ℝ) /
    (((k : ℝ) * lamE) ^ (ME + ∑ i, (mE i).1) * (∏ i, ((mE i).1 : ℝ)) * Gamma (ME : ℝ))

/-- Unfolding identity for `upsilonSSKAPrinted`. -/
theorem upsilonSSKAPrinted_def (k N MD ME : ℕ) (lamD lamE : ℝ) (n : Fin N)
    (t : Fin k → MDTriple MD) (mE : Fin n.1 → Fin ME) :
    upsilonSSKAPrinted k N MD ME lamD lamE n t mE = (-1 : ℝ) ^ n.1 * ((N - 1).choose n.1 : ℝ) *
      (∏ q : Fin k, (-1 : ℝ) ^ (t q).2.2.1 * ((t q).1.1.choose (t q).2.1.1 : ℝ) *
        (((t q).1.1 - (t q).2.1.1).choose (t q).2.2.1 : ℝ) *
        lamD ^ (((t q).2.1.1 : ℤ) - ((t q).1.1 : ℤ)) /
        ((k : ℝ) ^ (t q).2.1.1 * ((t q).1.1.factorial : ℝ))) * (N : ℝ) * exp ((k : ℝ) / lamD) *
      lamD ^ (ME + ∑ i, (mE i).1) * Gamma ((ME + (∑ q, (t q).2.1.1) + ∑ i, (mE i).1 : ℕ) : ℝ) /
      (((k : ℝ) * lamE) ^ (ME + ∑ i, (mE i).1) * (∏ i, ((mE i).1 : ℝ)) * Gamma (ME : ℝ)) := rfl

/-- Printed exact SS KA secrecy SNR CDF using `upsilonSSKAPrinted`. -/
@[expose] def ssKAExactCDFPrinted (K N MD ME : ℕ) (zeta lamD lamE x : ℝ) : ℝ :=
  1 - ∑ k ∈ Finset.Icc 1 K, ∑ n : Fin N, ∑ t : Fin k → MDTriple MD, ∑ mE : Fin n.1 → Fin ME,
    (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) * zeta ^ k *
    upsilonSSKAPrinted k N MD ME lamD lamE n t mE * x ^ ((∑ q, (t q).1.1) - ∑ q, (t q).2.2.1) *
    exp (-(k : ℝ) * x / lamD) / (x + ((n.1 : ℝ) + 1) * lamD / ((k : ℝ) * lamE)) ^
      (ME + (∑ q, (t q).2.1.1) + ∑ i, (mE i).1)

/-- Unfolding identity for `ssKAExactCDFPrinted`. -/
theorem ssKAExactCDFPrinted_def (K N MD ME : ℕ) (zeta lamD lamE x : ℝ) :
    ssKAExactCDFPrinted K N MD ME zeta lamD lamE x =
      1 - ∑ k ∈ Finset.Icc 1 K, ∑ n : Fin N, ∑ t : Fin k → MDTriple MD, ∑ mE : Fin n.1 → Fin ME,
        (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) * zeta ^ k *
        upsilonSSKAPrinted k N MD ME lamD lamE n t mE *
        x ^ ((∑ q, (t q).1.1) - ∑ q, (t q).2.2.1) * exp (-(k : ℝ) * x / lamD) /
        (x + ((n.1 : ℝ) + 1) * lamD / ((k : ℝ) * lamE)) ^
          (ME + (∑ q, (t q).2.1.1) + ∑ i, (mE i).1) := rfl

private lemma upsilon_n1_eval (m : Fin 4) :
    upsilonSSKAPrinted 1 2 1 4 1 1 1 (fun _ ↦ ⟨0, 0, 0⟩) (fun _ : Fin (1 : Fin 2).1 ↦ m) =
      -2 * exp 1 * ((3 + m.1).factorial : ℝ) / ((m.1 : ℝ) * 6) ∧
    upsilonSSKA 1 2 1 4 1 1 1 (fun _ ↦ ⟨0, 0, 0⟩) (fun _ : Fin (1 : Fin 2).1 ↦ m) =
      -2 * exp 1 * ((3 + m.1).factorial : ℝ) / ((m.1.factorial : ℝ) * 6) := by
  have hg : Gamma ((4 + m.1 : ℕ) : ℝ) = ((3 + m.1).factorial : ℝ) := by
    rw [show (4 + m.1 : ℕ) = (3 + m.1) + 1 by omega]
    exact gamma_nat_eval (3 + m.1)
  constructor
  · rw [upsilonSSKAPrinted_def]
    simp only [Fin.val_one, Fin.val_zero, add_zero, Nat.cast_one, Fin.prod_univ_one,
      Fin.sum_univ_one]
    rw [show Gamma (4 : ℕ) = Gamma (4 : ℝ) by norm_num, gamma4_eq, hg]
    norm_num [Nat.factorial, Nat.choose]
  · rw [upsilonSSKA_def]
    simp only [Fin.val_one, Fin.val_zero, add_zero, Nat.cast_one, Fin.prod_univ_one,
      Fin.sum_univ_one]
    rw [show Gamma (4 : ℕ) = Gamma (4 : ℝ) by norm_num, gamma4_eq, hg]
    norm_num [Nat.factorial, Nat.choose]

/-- At valid parameters with all denominator factors nonzero, `upsilonSSKAPrinted ≠ upsilonSSKA`. -/
theorem erratum_eq12_upsilon_mismatch :
    upsilonSSKAPrinted 1 2 1 4 1 1 ⟨1, by decide⟩ (fun _ ↦ ⟨0, 0, 0⟩)
        (fun _ ↦ ⟨3, by decide⟩) ≠
      upsilonSSKA 1 2 1 4 1 1 ⟨1, by decide⟩ (fun _ ↦ ⟨0, 0, 0⟩)
        (fun _ ↦ ⟨3, by decide⟩) := by
  obtain ⟨hp, hr⟩ := upsilon_n1_eval ⟨3, by decide⟩
  change upsilonSSKAPrinted 1 2 1 4 1 1 1 (fun _ ↦ ⟨0, 0, 0⟩)
      (fun _ : Fin (1 : Fin 2).1 ↦ ⟨3, by decide⟩) ≠
    upsilonSSKA 1 2 1 4 1 1 1 (fun _ ↦ ⟨0, 0, 0⟩)
      (fun _ : Fin (1 : Fin 2).1 ↦ ⟨3, by decide⟩)
  rw [hp, hr]
  norm_num [Nat.factorial]
  linarith [Real.exp_pos 1]

private lemma ssKA_n0_eq (mE : Fin (0 : Fin 2).1 → Fin 4) :
    upsilonSSKAPrinted 1 2 1 4 1 1 0 (fun _ ↦ ⟨0, 0, 0⟩) mE =
      upsilonSSKA 1 2 1 4 1 1 0 (fun _ ↦ ⟨0, 0, 0⟩) mE := by
  rw [upsilonSSKAPrinted_def, upsilonSSKA_def]
  simp

/-- The exact SS KA SOP on `CanonicalCSCGSpace` differs from `ssKAExactCDFPrinted` at valid
parameters `K = 1, N = 2, MD = 1, ME = 4, zeta = 1, lamD = 1, lamE = 1, Rth = 1`. -/
theorem erratum_eq12_sop_mismatch :
    sop (canonicalCSCGMeasure 1 2 1 4 1) (ssKASecrecySNR le_rfl (by decide) 1 1) 1 ≠
      ssKAExactCDFPrinted 1 2 1 4 1 1 1 2 := by
  rw [sop_ssKA_eq le_rfl (by decide) le_rfl (by decide) 1 one_pos one_pos zero_le_one]
  intro heq
  rw [Real.rpow_one, show ((1 : unitInterval) : ℝ) = 1 from rfl] at heq
  have hdiff : ssKAExactCDF 1 2 1 4 1 1 1 2 - ssKAExactCDFPrinted 1 2 1 4 1 1 1 2 =
      (11 / 2048 : ℝ) * exp (-1) := by
    have ht_uniq : (Finset.univ : Finset (Fin 1 → MDTriple 1)) = {fun _ ↦ ⟨0, 0, 0⟩} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext q
      rw [Fin.fin_one_eq_zero q]; rcases f 0 with ⟨a, b, c⟩
      obtain rfl : a = 0 := Fin.fin_one_eq_zero a
      obtain rfl : b = 0 := Fin.fin_one_eq_zero b
      obtain rfl : c = 0 := Fin.fin_one_eq_zero c; rfl
    rw [ssKAExactCDF_def, ssKAExactCDFPrinted_def]
    simp only [Finset.Icc_self, Finset.sum_singleton, ht_uniq, Fin.sum_univ_two]
    simp_rw [ssKA_n0_eq]
    let e : (Fin (1 : Fin 2).1 → Fin 4) ≃ Fin 4 :=
      ⟨fun f ↦ f ⟨0, by decide⟩, fun m _ ↦ m,
        fun f ↦ funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl, fun _ ↦ rfl⟩
    have h4 : ∀ (g : (Fin (1 : Fin 2).1 → Fin 4) → ℝ),
        (∑ mE : Fin (1 : Fin 2).1 → Fin 4, g mE) =
          ∑ m : Fin 4, g (fun _ : Fin (1 : Fin 2).1 ↦ m) :=
      fun g ↦ Fintype.sum_equiv e _ (fun m ↦ g (fun _ ↦ m))
        fun x ↦ congrArg g (e.symm_apply_apply x).symm
    simp only [h4]
    have hrew1 (m : Fin 4) := (upsilon_n1_eval m).2
    have hrew2 (m : Fin 4) := (upsilon_n1_eval m).1
    simp_rw [hrew1, hrew2]
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Nat.cast_one, one_pow, one_mul,
      Nat.choose_self, Fin.sum_univ_one, Fin.isValue]
    have hexp : exp 1 * exp (-2) = exp (-1) := by rw [← Real.exp_add]; norm_num
    norm_num [Nat.factorial]
    linear_combination (11 / 2048 : ℝ) * hexp
  have hpos : (0 : ℝ) < (11 / 2048 : ℝ) * exp (-1) := by positivity
  linarith

/-! ### Printed Destination SNR Series Expansion -/

/-- Printed asymptotic series expression for the backhaul-modulated destination SNR CDF. -/
@[expose] def hatGammaDCDFPrinted (MD : ℕ) (zeta lamD x : ℝ) : ℝ :=
  (1 - zeta) + ∑' i : ℕ, ∑ mD ∈ Finset.range MD,
    (-1 : ℝ) ^ (i + 1) / ((mD.factorial : ℝ) * ((i + 1).factorial : ℝ)) *
      (x / lamD) ^ (i + 1 + mD)

/-- Unfolding identity for `hatGammaDCDFPrinted`. -/
theorem hatGammaDCDFPrinted_def (MD : ℕ) (zeta lamD x : ℝ) :
    hatGammaDCDFPrinted MD zeta lamD x =
      (1 - zeta) + ∑' i : ℕ, ∑ mD ∈ Finset.range MD,
        (-1 : ℝ) ^ (i + 1) / ((mD.factorial : ℝ) * ((i + 1).factorial : ℝ)) *
          (x / lamD) ^ (i + 1 + mD) := rfl

private lemma hatGammaDCDFPrinted_eq (MD : ℕ) (zeta lamD x : ℝ) :
    hatGammaDCDFPrinted MD zeta lamD x =
      (1 - zeta) + (exp (-(x / lamD)) - 1) *
        ∑ mD ∈ Finset.range MD, (x / lamD) ^ mD / (mD.factorial : ℝ) := by
  let u : ℝ := x / lamD
  have hhas : HasSum (fun n : ℕ ↦ (-u) ^ n / (n.factorial : ℝ)) (exp (-u)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-u)
  have hsum_shift : Summable (fun i : ℕ ↦ (-u) ^ (i + 1) / ((i + 1).factorial : ℝ)) :=
    (summable_nat_add_iff 1).mpr hhas.summable
  have htsum_shift :
      (∑' i : ℕ, (-u) ^ (i + 1) / ((i + 1).factorial : ℝ)) = exp (-u) - 1 := by
    have h0 := hhas.summable.tsum_eq_zero_add
    rw [hhas.tsum_eq] at h0
    norm_num at h0
    linarith
  let f : ℕ → ℕ → ℝ := fun mD i ↦
    (-1 : ℝ) ^ (i + 1) / ((mD.factorial : ℝ) * ((i + 1).factorial : ℝ)) * u ^ (i + 1 + mD)
  have hf_eq : ∀ mD i, f mD i =
      (u ^ mD / (mD.factorial : ℝ)) * ((-u) ^ (i + 1) / ((i + 1).factorial : ℝ)) := by
    intro mD i
    dsimp [f]
    rw [pow_add, neg_eq_neg_one_mul u, mul_pow]
    ring
  have hf_sum : ∀ mD ∈ Finset.range MD, Summable (f mD) := fun mD _ ↦
    (hsum_shift.mul_left (u ^ mD / (mD.factorial : ℝ))).congr fun i ↦ (hf_eq mD i).symm
  rw [hatGammaDCDFPrinted_def]
  change (1 - zeta) + (∑' i : ℕ, ∑ mD ∈ Finset.range MD, f mD i) = _
  rw [Summable.tsum_finsetSum hf_sum]
  congr 1
  calc
    ∑ mD ∈ Finset.range MD, ∑' i : ℕ, f mD i
        = ∑ mD ∈ Finset.range MD,
            (u ^ mD / (mD.factorial : ℝ)) * ∑' i : ℕ, (-u) ^ (i + 1) / ((i + 1).factorial : ℝ) :=
          Finset.sum_congr rfl fun mD _ ↦ by
            simp_rw [hf_eq]
            exact tsum_mul_left
    _ = ∑ mD ∈ Finset.range MD, (u ^ mD / (mD.factorial : ℝ)) * (exp (-u) - 1) := by
          simp_rw [htsum_shift]
    _ = (exp (-u) - 1) * ∑ mD ∈ Finset.range MD, u ^ mD / (mD.factorial : ℝ) := by
          rw [← Finset.sum_mul, mul_comm]

/-- For `zeta = 1 / 2`, the destination CDF on `CanonicalCSCGSpace` differs from
`hatGammaDCDFPrinted` because the printed series omits the `\zeta` factor and misaligns terms. -/
theorem erratum_eq16_cdf_mismatch_zeta_half :
    cdf ((canonicalCSCGMeasure 1 1 1 1 ⟨1 / 2, by norm_num⟩).map (hatGammaD 1 0)) 1 ≠
      hatGammaDCDFPrinted 1 (1 / 2) 1 1 := by
  rw [cdf_hatGammaD_canonical (K := 1) (N := 1) (MD := 1) (ME := 1) le_rfl one_pos
      ⟨1 / 2, by norm_num⟩ 0 zero_le_one,
    hatGammaDCDFPrinted_eq]
  norm_num [Finset.sum_range_one]
  have hlt : exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Even for `zeta = 1`, at `MD = 2` the destination CDF on `CanonicalCSCGSpace` differs from
`hatGammaDCDFPrinted` because the `m_D = 1` term of
`1 - \exp(-x/\lambda_D) \sum (x/\lambda_D)^{m_D}/m_D!` is omitted. -/
theorem erratum_eq16_cdf_mismatch_MD_two :
    cdf ((canonicalCSCGMeasure 1 1 2 1 1).map (hatGammaD 1 0)) 1 ≠
      hatGammaDCDFPrinted 2 1 1 1 := by
  rw [cdf_hatGammaD_canonical (K := 1) (N := 1) (MD := 2) (ME := 1) (by decide) one_pos
      1 0 zero_le_one,
    hatGammaDCDFPrinted_eq]
  norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp2 : (2 : ℝ) < exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp_pos : 0 < exp (-1) := Real.exp_pos (-1)
  have hprod : exp 1 * exp (-1) = 1 := by
    rw [← Real.exp_add]
    simp
  have hlt : 4 * exp (-1) < 3 := by nlinarith
  linarith

/-!
### Printed OS KA Perfect-Backhaul Constant
-/

/-- Printed leading asymptotic constant for the OS KA SOP at `zeta = 1`, omitting `\Gamma(M_E)`. -/
@[expose] def osKAPerfectAsympConstPrinted (K N MD ME : ℕ) (lamE rho : ℝ) : ℝ :=
  (∑ mu ∈ Finset.range (MD + 1), ∑ n : Fin N, ∑ mE : Fin n.1 → Fin ME,
    (-1 : ℝ) ^ n.1 * (MD.choose mu : ℝ) * ((N - 1).choose n.1 : ℝ) * (N : ℝ) *
    lamE ^ mu * rho ^ mu * (rho - 1) ^ (MD - mu) *
    Gamma ((ME + mu + ∑ i, (mE i).1 : ℕ) : ℝ) /
    ((MD.factorial : ℝ) * (∏ i, ((mE i).1.factorial : ℝ)) *
      ((n.1 : ℝ) + 1) ^ (ME + mu + ∑ i, (mE i).1))) ^ K

/-- Unfolding identity for `osKAPerfectAsympConstPrinted`. -/
theorem osKAPerfectAsympConstPrinted_def (K N MD ME : ℕ) (lamE rho : ℝ) :
    osKAPerfectAsympConstPrinted K N MD ME lamE rho =
      (∑ mu ∈ Finset.range (MD + 1), ∑ n : Fin N, ∑ mE : Fin n.1 → Fin ME,
        (-1 : ℝ) ^ n.1 * (MD.choose mu : ℝ) * ((N - 1).choose n.1 : ℝ) * (N : ℝ) *
        lamE ^ mu * rho ^ mu * (rho - 1) ^ (MD - mu) *
        Gamma ((ME + mu + ∑ i, (mE i).1 : ℕ) : ℝ) /
        ((MD.factorial : ℝ) * (∏ i, ((mE i).1.factorial : ℝ)) *
          ((n.1 : ℝ) + 1) ^ (ME + mu + ∑ i, (mE i).1))) ^ K := rfl

/-- At `K = 1, N = 1, MD = 1, ME = 3, lamE = 1, rho = 2`, the printed constant (`14`) differs
from the repaired constant (`7`), and the true scaled OS KA SOP limit is not `14`. -/
theorem erratum_eq24_const_mismatch :
    osKAPerfectAsympConstPrinted 1 1 1 3 1 2 ≠ osKAPerfectAsympConst 1 1 1 3 1 2 ∧
      ¬ Tendsto (fun lamD ↦ lamD ^ 1 * sop (canonicalCSCGMeasure 1 1 1 3 1)
        (osKASecrecySNR le_rfl le_rfl lamD 1) 1) atTop
        (𝓝 (osKAPerfectAsympConstPrinted 1 1 1 3 1 2)) := by
  have hp : osKAPerfectAsympConstPrinted 1 1 1 3 1 2 = 14 := by
    rw [osKAPerfectAsympConstPrinted_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Fin.sum_univ_one,
      Fin.val_zero]
    simp only [Fintype.sum_unique, Fin.sum_univ_zero, Fin.prod_univ_zero]
    have h0 : Gamma ((3 + 0 + 0 : ℕ) : ℝ) = 2 := by norm_num [gamma3_eq]
    have h1 : Gamma ((3 + 1 + 0 : ℕ) : ℝ) = 6 := by norm_num [gamma4_eq]
    rw [h0, h1]
    norm_num [Nat.factorial, Nat.choose]
  have hr : osKAPerfectAsympConst 1 1 1 3 1 2 = 7 := by
    rw [osKAPerfectAsympConst_eq_pow_sum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Fin.sum_univ_one,
      Fin.val_zero]
    simp only [Fintype.sum_unique, Fin.sum_univ_zero, Fin.prod_univ_zero]
    have h0 : Gamma ((3 + 0 + 0 : ℕ) : ℝ) = 2 := by norm_num [gamma3_eq]
    have h1 : Gamma ((3 + 1 + 0 : ℕ) : ℝ) = 6 := by norm_num [gamma4_eq]
    rw [h0, h1]
    norm_num [Nat.factorial, Nat.choose]
  have ht := tendsto_scaled_sop_osKA_perfect (K := 1) (N := 1) (MD := 1) (ME := 3)
    le_rfl le_rfl le_rfl (by decide) one_pos zero_le_one
  simp only [Nat.mul_one, Real.rpow_one] at ht
  refine ⟨by rw [hp, hr]; norm_num, fun hbad ↦ ?_⟩
  have heq := tendsto_nhds_unique hbad ht
  rw [hp, hr] at heq
  norm_num at heq

/-! ### Printed High-SNR `\mathcal{I}_1` Formula -/

/-- Printed high-SNR SS KA integral `\mathcal{I}_1^{(k)}` with exponent `phi - mDHat - j - 1` on
`1 + a` instead of `phi - j - 1`. -/
@[expose] def i1HighSNRSSKAPrinted (a : ℝ) (mDHat phi : ℕ) : ℝ :=
  ∑ j ∈ Finset.range mDHat,
    (-1 : ℝ) ^ (mDHat - j - 1) * ((mDHat - 1).choose j : ℝ) * a ^ (mDHat - j - 1) /
      (((phi : ℝ) - j - 1) * (1 + a) ^ ((phi - mDHat : ℤ) - j - 1))

/-- Unfolding identity for `i1HighSNRSSKAPrinted`. -/
theorem i1HighSNRSSKAPrinted_def (a : ℝ) (mDHat phi : ℕ) :
    i1HighSNRSSKAPrinted a mDHat phi =
      ∑ j ∈ Finset.range mDHat,
        (-1 : ℝ) ^ (mDHat - j - 1) * ((mDHat - 1).choose j : ℝ) * a ^ (mDHat - j - 1) /
          (((phi : ℝ) - j - 1) * (1 + a) ^ ((phi - mDHat : ℤ) - j - 1)) := rfl

/-- At valid parameters `a = 1, mDHat = 1, phi = 2` (`ME = 1, mEHat = 0`), the integral equals
`1 / 2` whereas `i1HighSNRSSKAPrinted 1 1 2 = 1`. -/
theorem erratum_eq45_integral_mismatch :
    ∫ x in Set.Ioi (1 : ℝ), x ^ (1 - 1) / (x + 1) ^ 2 ≠ i1HighSNRSSKAPrinted 1 1 2 := by
  have hint := integral_Ioi_one_pow_div_add_pow (a := 1) one_pos (d := 1) (phi := 2)
    le_rfl (by decide)
  rw [hint, i1HighSNRSSKAPrinted_def]
  norm_num [Finset.sum_range_one]

/-!
### Printed High-SNR Asymptotic `\mathcal{I}_1` Formula
-/

/-- Printed asymptotic OS KA integral `\mathcal{I}_1^{(k)}` (equal poles) with exponent
`mEHat - betaHat` instead of `mDHat - betaHat`. -/
@[expose] def i1AsympOSCase1Printed (a : ℝ) (mDHat mEHat betaHat : ℕ) : ℝ :=
  ∑ j ∈ Finset.range mDHat,
    (-1 : ℝ) ^ (mDHat - 1 - j) * ((mDHat - 1).choose j : ℝ) *
      a ^ ((mEHat : ℤ) - (betaHat : ℤ)) / ((betaHat : ℝ) - j - 1)

/-- Unfolding identity for `i1AsympOSCase1Printed`. -/
theorem i1AsympOSCase1Printed_def (a : ℝ) (mDHat mEHat betaHat : ℕ) :
    i1AsympOSCase1Printed a mDHat mEHat betaHat =
      ∑ j ∈ Finset.range mDHat,
        (-1 : ℝ) ^ (mDHat - 1 - j) * ((mDHat - 1).choose j : ℝ) *
          a ^ ((mEHat : ℤ) - (betaHat : ℤ)) / ((betaHat : ℝ) - j - 1) := rfl

/-- At `MD = 2, ME = 1, mDHat = 1, mEHat = 0, betaHat = 2`, the scaled integral converges to `1`
as `lamD → ∞`, whereas `lamD ^ 1 * i1AsympOSCase1Printed lamD 1 0 2 → 0 ≠ 1` and
`i1AsympOSCase1Printed 2 1 0 2 = 1 / 4 ≠ 1 / 2`. -/
theorem erratum_eq63_asymp_limit_mismatch :
    Tendsto (fun lamD : ℝ ↦ lamD ^ 1 * ∫ x in Set.Ioi (1 : ℝ), x ^ (1 - 1) / (x + lamD) ^ 2)
        atTop (𝓝 1) ∧
      ¬ Tendsto (fun lamD : ℝ ↦ lamD ^ 1 * i1AsympOSCase1Printed lamD 1 0 2) atTop (𝓝 1) ∧
      i1AsympOSCase1Printed 2 1 0 2 = 1 / 4 ∧
      i1AsympOSCase1Printed 2 1 0 2 ≠ 1 / 2 := by
  have htrue : Tendsto (fun lamD : ℝ ↦
      lamD ^ 1 * ∫ x in Set.Ioi (1 : ℝ), x ^ (1 - 1) / (x + lamD) ^ 2) atTop (𝓝 1) := by
    have h := tendsto_singlePolePow_highSNR_diff (d := 1) (phi := 2) le_rfl (by decide)
    simp only [Nat.reduceSub, Finset.sum_range_one, Nat.sub_self, Nat.choose_self, Nat.cast_one,
      pow_zero, mul_one, Nat.cast_ofNat, CharP.cast_eq_zero, sub_zero] at h
    norm_num at h
    simpa using tendsto_sub_nhds_zero_iff.mp h
  have hzero : Tendsto (fun lamD : ℝ ↦ lamD ^ 1 * i1AsympOSCase1Printed lamD 1 0 2)
      atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun l hl ↦ ?_)
    dsimp only
    rw [i1AsympOSCase1Printed_def]
    simp only [Finset.sum_range_one, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
      one_mul, CharP.cast_eq_zero, Nat.cast_ofNat, sub_zero, pow_one]
    rw [show (0 : ℤ) - 2 = -2 by decide, zpow_neg, zpow_two, mul_inv_rev]
    norm_num
    field_simp [hl.ne']
  have hval : i1AsympOSCase1Printed 2 1 0 2 = 1 / 4 := by
    rw [i1AsympOSCase1Printed_def]
    simp only [Finset.sum_range_one, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
      one_mul, CharP.cast_eq_zero, Nat.cast_ofNat, sub_zero]
    norm_num
  refine ⟨htrue, fun hbad ↦ ?_, hval, by rw [hval]; norm_num⟩
  have heq := tendsto_nhds_unique hzero hbad
  norm_num at heq

end
end Papers.arxiv_2212_11543
end
