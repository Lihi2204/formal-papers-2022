module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehsan Seifi, Amir K. Khandani, "Diversity
   Multiplexing Trade-off and Selection Gain in Media-Based Modulation", arXiv:2202.02882 (v1),
   https://arxiv.org/abs/2202.02882. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2202_02882.CodedDMT
public import Papers.arxiv_2202_02882.Defs
public import TauCeti.InformationTheory.Coding.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.NumberTheory.Bertrand
import Papers.arxiv_2202_02882.CodedMLBounds
import Papers.arxiv_2202_02882.ExactPEP
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Achievable MDS-Coded Media-Based Modulation DMT and Section 5.2 Counterexample

This module completes Section 5.2 and equation `(67)` of Seifi
and Khandani (`arXiv:2202.02882v1`) by proving the achievable coded diversity-multiplexing
trade-off (DMT) $d(r) = D N_r - r / \tau$ for general $(N, K, D)$ MDS code families (together
with disjoint-subset encoders and two-sided ensemble ML word error bounds), unconditional
prime-field $(N, K, N - K + 1)$ Reed–Solomon realizations via `TauCeti.reedSolomonCode` and
Bertrand's postulate, prime-field repetition-code realizations, and an explicit MDS-code
counterexample to equation `(299)`.

## Main declarations

- `Papers.arxiv_2202_02882.codedMBM_achievesDMT_of_mds_family` and
  `Papers.arxiv_2202_02882.codedMBM_ml_achievesDMT_of_mds_family`: achievable two-sided DMT
  $d(r) = D N_r - r / \tau$ for $(N, K, D)$ MDS code families with field sizes
  $\frac{1}{2}(1 + \mathsf{snr}/2)^{r / \tau} \le q(\mathsf{snr}) \le
  C_q (1 + \mathsf{snr}/2)^{r / \tau}$ (covering both $r = 0$ and $r > 0$), for both the
  union bound `codedWordErrorBound` and the actual ensemble ML word error probability
  `codedEnsembleMLWordError`.
- `Papers.arxiv_2202_02882.exists_reedSolomon_codedMBM_achievesDMT` and
  `Papers.arxiv_2202_02882.exists_reedSolomon_codedMBM_ml_achievesDMT`: unconditional existence
  for all $1 \le K \le N$ of prime-field $(N, K, N - K + 1)$ Reed–Solomon MBM code families with
  disjoint-subset encoders achieving DMT $(r, (N - K + 1) N_r - r / (K / N))$ on both
  `codedWordErrorBound` and `codedEnsembleMLWordError`.
- `Papers.arxiv_2202_02882.exists_primeField_repetition_codedMBM_achievesDMT` and
  `Papers.arxiv_2202_02882.exists_primeField_repetition_codedMBM_ml_achievesDMT`: prime-field
  $(N, 1, N)$ repetition-code MBM specializations.
- `Papers.arxiv_2202_02882.errata_eq299_mds_counterexample`: counterexample showing eq. `(299)`
  fails for the $(2, 1, 2)$ MDS repetition code over $\mathbb{F}_7$ at $n = 4$ and $c = 2$.

## Source correspondence

- `DMT_arxiv.tex` (`arXiv:2202.02882v1`):
  - Section 1.1 (`Diversity and Multiplexing`, lines 64–68, Eq. (3)):
    `codedMBM_achievesDMT_of_mds_family`, `codedMBM_ml_achievesDMT_of_mds_family`,
    `exists_reedSolomon_codedMBM_achievesDMT`, `exists_reedSolomon_codedMBM_ml_achievesDMT`,
    `exists_primeField_repetition_codedMBM_achievesDMT`,
    `exists_primeField_repetition_codedMBM_ml_achievesDMT`.
  - Section 5.2 (`Decoder Analysis`, lines 296–316, Eq. (26) and Eq. (31)):
    `codedMBM_achievesDMT_of_mds_family`, `codedMBM_ml_achievesDMT_of_mds_family`,
    `exists_reedSolomon_codedMBM_achievesDMT`, `exists_reedSolomon_codedMBM_ml_achievesDMT`,
    `errata_eq299_mds_counterexample`.

## Formalization Notes

See `README.md#formalization-notes`. In Section 5.2 (lines 296–299), substituting `(142)` omits
the factor `2` bounding `1 + (n*i + 1) / ((n*i + 2) * c) ≤ 2`, causing eq. `(299)` to fail for
the `(2, 1, 2)` MDS repetition code over `ZMod 7` at `n = 4`, `c = 2`
(`errata_eq299_mds_counterexample`).
-/

public section

namespace Papers.arxiv_2202_02882

open scoped NNReal ENNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

/-! ### Section 5.2 & Eq. `(67)`: Coded MBM Diversity-Multiplexing Trade-off -/

private lemma rpow_neg_le_two_pow_mul_snr {snr d : ℝ} (hsnr : 0 < snr) (hd : 0 ≤ d) :
    (1 + halfSnr snr) ^ (-d) ≤ 2 ^ d * snr ^ (-d) := by
  have hrpow_le := Real.rpow_le_rpow_of_nonpos (div_pos hsnr two_pos)
    (show snr / 2 ≤ 1 + halfSnr snr by rw [halfSnr_def]; linarith) (neg_nonpos.mpr hd)
  rw [Real.div_rpow hsnr.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
    mul_comm] at hrpow_le
  simpa [Real.rpow_neg zero_le_two] using hrpow_le

private lemma lowerBound_le_exactPEPIntegral {m : ℕ} (hm : 1 ≤ m)
    {snr : ℝ} (hc : 1 ≤ halfSnr snr) :
    (gaussianQ 1 * Real.exp (-(1 / 2 : ℝ)) * 2 / ((m : ℝ) * Real.Gamma ((m : ℝ) / 2))) *
      snr ^ (-((m : ℝ) / 2)) ≤ exactPEPIntegral m snr := by
  set c := halfSnr snr; have hc_eq : c = snr / 2 := halfSnr_def snr
  have hc_pos : 0 < c := by linarith
  have hsnr_pos : 0 < snr := by linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hgam_pos : 0 < Real.Gamma ((m : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  let L : ℝ :=
    gaussianQ 1 * Real.exp (-(1 / 2 : ℝ)) / (2 ^ ((m : ℝ) / 2) * Real.Gamma ((m : ℝ) / 2))
  have hdom_lhs : IntegrableOn (fun x : ℝ ↦ L * x ^ ((m : ℝ) / 2 - 1)) (Ioc 0 c⁻¹) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (inv_pos.mpr hc_pos).le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul L
  have hint_rhs : IntegrableOn
      (fun x : ℝ ↦ gaussianQ (Real.sqrt (snr * x / 2)) * TauCeti.Probability.chiSquaredPDFReal m x)
      (Ioi 0) := (integrable_gaussianQ_mul_chiSquaredPDFReal hm snr).integrableOn
  have hpt : ∀ x ∈ Ioc (0 : ℝ) c⁻¹, L * x ^ ((m : ℝ) / 2 - 1) ≤
      gaussianQ (Real.sqrt (snr * x / 2)) * TauCeti.Probability.chiSquaredPDFReal m x := by
    intro x hx
    obtain ⟨hx0, hxc⟩ := mem_Ioc.mp hx
    have hq_ge : gaussianQ 1 ≤ gaussianQ (Real.sqrt (snr * x / 2)) := antitone_gaussianQ <| by
      have harg : snr * x / 2 ≤ 1 := by
        rw [show snr * x / 2 = c * x by rw [hc_eq]; ring]
        exact (mul_le_mul_of_nonneg_left hxc hc_pos.le).trans_eq (mul_inv_cancel₀ hc_pos.ne')
      exact (Real.sqrt_le_sqrt harg).trans_eq Real.sqrt_one
    have hxc1 : x ≤ 1 := hxc.trans (inv_le_one_of_one_le₀ hc)
    rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg hx0.le]
    calc L * x ^ ((m : ℝ) / 2 - 1)
        = gaussianQ 1 * (x ^ ((m : ℝ) / 2 - 1) * Real.exp (-(1 / 2 : ℝ)) /
            (2 ^ ((m : ℝ) / 2) * Real.Gamma ((m : ℝ) / 2))) := by simp only [L]; ring
      _ ≤ gaussianQ (Real.sqrt (snr * x / 2)) *
            (x ^ ((m : ℝ) / 2 - 1) * Real.exp (-x / 2) /
              (2 ^ ((m : ℝ) / 2) * Real.Gamma ((m : ℝ) / 2))) :=
          mul_le_mul hq_ge (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith)) (Real.rpow_nonneg hx0.le _)) (by positivity))
            (by positivity) (gaussianQ_nonneg _)
  rw [exactPEPIntegral_def]
  calc (gaussianQ 1 * Real.exp (-(1 / 2 : ℝ)) * 2 / ((m : ℝ) * Real.Gamma ((m : ℝ) / 2))) *
        snr ^ (-((m : ℝ) / 2))
      = L * ((c⁻¹ ^ (((m : ℝ) / 2 - 1) + 1) - (0 : ℝ) ^ (((m : ℝ) / 2 - 1) + 1)) /
          (((m : ℝ) / 2 - 1) + 1)) := by
        rw [sub_add_cancel, Real.zero_rpow (by positivity), sub_zero, Real.inv_rpow hc_pos.le,
          ← Real.rpow_neg hc_pos.le, show c ^ (-((m : ℝ) / 2)) =
            2 ^ ((m : ℝ) / 2) * snr ^ (-((m : ℝ) / 2)) by
              rw [hc_eq, Real.div_rpow hsnr_pos.le zero_le_two, Real.rpow_neg zero_le_two,
                div_inv_eq_mul, mul_comm]]
        simp only [L]; field_simp [(Real.rpow_pos_of_pos two_pos _).ne', hgam_pos.ne', hm_pos.ne']
    _ = ∫ x in Ioc (0 : ℝ) c⁻¹, L * x ^ ((m : ℝ) / 2 - 1) := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le (inv_pos.mpr hc_pos).le,
          integral_rpow (Or.inl (by linarith))]
    _ ≤ ∫ x in Ioc (0 : ℝ) c⁻¹,
          gaussianQ (Real.sqrt (snr * x / 2)) * TauCeti.Probability.chiSquaredPDFReal m x :=
        setIntegral_mono_on hdom_lhs (hint_rhs.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc hpt
    _ ≤ ∫ x in Ioi (0 : ℝ),
          gaussianQ (Real.sqrt (snr * x / 2)) * TauCeti.Probability.chiSquaredPDFReal m x :=
        setIntegral_mono_set hint_rhs (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦
          mul_nonneg (gaussianQ_nonneg _)
            (TauCeti.Probability.chiSquaredPDFReal_nonneg hm_pos.le x))
          (ae_of_all _ fun _ h ↦ Ioc_subset_Ioi_self h)

private lemma mds_single_term_ge_lowerBound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N D Nr : ℕ} (hNr : 1 ≤ Nr) (hD : 1 ≤ D) (hDN : D ≤ N) {Δ : TauCeti.LinearCode F (Fin N)}
    (hMDS : TauCeti.IsMDS Δ) (hdist : (Δ : Set (Fin N → F)).hammingMinDist = D)
    {snr : ℝ} (hc : 1 ≤ halfSnr snr) :
    ((Fintype.card F : ℝ) - 1) *
        (gaussianQ 1 * Real.exp (-(1 / 2 : ℝ)) * 2 /
          (((realDim Nr * D : ℕ) : ℝ) * Real.Gamma (((realDim Nr * D : ℕ) : ℝ) / 2))) *
        snr ^ (-((D : ℝ) * Nr)) ≤
      codedWordErrorBound Δ (realDim Nr) snr := by
  obtain ⟨I₀, _, hI₀_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N)))
    (by simpa using hDN)
  have hm₀_pos : 1 ≤ realDim Nr * D := Nat.mul_pos (by rw [realDim_eq]; omega) hD
  have hmem : I₀ ∈ Finset.univ.filter (fun I : Finset (Fin N) ↦
      (Δ : Set (Fin N → F)).hammingMinDist ≤ I.card) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hdist, hI₀_card]⟩
  have hterm : (Nat.card (exactSupportSubcode Δ I₀) : ℝ) *
        exactPEPIntegral (realDim Nr * I₀.card) snr ≤ codedWordErrorBound Δ (realDim Nr) snr := by
    rw [codedWordErrorBound_def]
    exact Finset.single_le_sum (f := fun I : Finset (Fin N) ↦
      (Nat.card (exactSupportSubcode Δ I) : ℝ) * exactPEPIntegral (realDim Nr * I.card) snr)
      (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (exactPEPIntegral_nonneg _ _)) hmem
  have hcard : (Nat.card (exactSupportSubcode Δ I₀) : ℝ) = (Fintype.card F : ℝ) - 1 := by
    rw [mds_exactSupportSubcode_card_eq_sub_one hMDS (hI₀_card.trans hdist.symm),
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hlow := lowerBound_le_exactPEPIntegral hm₀_pos hc
  rw [show -(((realDim Nr * D : ℕ) : ℝ) / 2) = -((D : ℝ) * Nr) by
    rw [realDim_eq]; push_cast; ring] at hlow
  have hq1 : (0 : ℝ) ≤ (Fintype.card F : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Fintype.card F := Nat.one_le_cast.mpr Fintype.card_pos; linarith
  calc ((Fintype.card F : ℝ) - 1) *
        (gaussianQ 1 * Real.exp (-(1 / 2 : ℝ)) * 2 /
          (((realDim Nr * D : ℕ) : ℝ) * Real.Gamma (((realDim Nr * D : ℕ) : ℝ) / 2))) *
        snr ^ (-((D : ℝ) * Nr))
      = ((Fintype.card F : ℝ) - 1) * ((gaussianQ 1 * Real.exp (-(1 / 2 : ℝ)) * 2 /
          (((realDim Nr * D : ℕ) : ℝ) * Real.Gamma (((realDim Nr * D : ℕ) : ℝ) / 2))) *
          snr ^ (-((D : ℝ) * Nr))) := by ring
    _ ≤ (Nat.card (exactSupportSubcode Δ I₀) : ℝ) *
          exactPEPIntegral (realDim Nr * I₀.card) snr := by
        rw [hcard, hI₀_card]; exact mul_le_mul_of_nonneg_left hlow hq1
    _ ≤ codedWordErrorBound Δ (realDim Nr) snr := hterm

/-- **Theorem (MDS-Coded SIMO-MBM Diversity-Multiplexing Trade-off, Section 5.2 & eq. `(67)`)**:
Let $\Delta(\mathsf{snr})$ be a family of $(N, K, D)$ MDS codes over finite fields
$\mathbb{F}_{q(\mathsf{snr})}$ with dimensionless rate $\tau = K / N$ and field sizes scaling as
$\frac{1}{2}(1 + \mathsf{snr}/2)^{r / \tau} \le q(\mathsf{snr}) \le
C_q (1 + \mathsf{snr}/2)^{r / \tau}$ for $0 \le r$ and $r / \tau < N_r$ (accommodating both fixed
finite fields at $r = 0$ and growing finite fields at $r > 0$). Then `codedWordErrorBound` achieves
DMT $(r, D N_r - r / \tau)$, and every `(Δ snr)` admits a disjoint-subset MBM encoder `g snr`
whose ensemble ML word error probability `codedEnsembleMLWordError` is eventually bounded above by
`codedWordErrorBound` and by `snr ^ (-((D N_r - r / τ) - ε))` for every `ε > 0`. -/
theorem codedMBM_achievesDMT_of_mds_family
    {Nr N K D : ℕ} (hNr : 1 ≤ Nr) (hN : 1 ≤ N) (hK : 1 ≤ K) (hD : 1 ≤ D)
    (hKD : K + D = N + 1)
    {F : ℝ → Type*} [∀ snr, Field (F snr)] [∀ snr, Fintype (F snr)] [∀ snr, DecidableEq (F snr)]
    (Δ : ∀ snr, TauCeti.LinearCode (F snr) (Fin N))
    (hMDS : ∀ᶠ snr in atTop, TauCeti.IsMDS (Δ snr))
    (hdim : ∀ᶠ snr in atTop, Module.finrank (F snr) (Δ snr) = K)
    {r : ℝ} (hr0 : 0 ≤ r) (hr_lt : r / ((K : ℝ) / (N : ℝ)) < Nr)
    (hq_lo : ∀ᶠ snr in atTop,
      (1 / 2 : ℝ) * (1 + halfSnr snr) ^ (r / ((K : ℝ) / (N : ℝ))) ≤
        (Fintype.card (F snr) : ℝ))
    (hq_hi : ∃ Cq : ℝ, ∀ᶠ snr in atTop,
      (Fintype.card (F snr) : ℝ) ≤
        Cq * (1 + halfSnr snr) ^ (r / ((K : ℝ) / (N : ℝ)))) :
    AchievesDMT
      (fun snr : ℝ ↦ ((K : ℝ) / (N : ℝ)) * Real.log (Fintype.card (F snr) : ℝ))
      (fun snr : ℝ ↦ codedWordErrorBound (Δ snr) (realDim Nr) snr)
      r ((D : ℝ) * Nr - r / ((K : ℝ) / (N : ℝ))) ∧
    ∃ (M : ℝ → ℕ) (g : ∀ snr : ℝ, DisjointMBMEncoder (F snr) N (M snr)),
      (∀ snr : ℝ, N * Fintype.card (F snr) ≤ M snr) ∧
      (∀ᶠ snr in atTop, ∀ (hsnr : 0 < snr) (u : Fin N → F snr),
        u ∈ Δ snr →
          codedEnsembleMLWordError (Δ snr) (g snr) (realDim Nr) ⟨snr, hsnr.le⟩ u ≤
            codedWordErrorBound (Δ snr) (realDim Nr) snr) ∧
      (∀ ε > 0, ∀ᶠ snr in atTop, ∀ (hsnr : 0 < snr) (u : Fin N → F snr),
        u ∈ Δ snr →
          codedEnsembleMLWordError (Δ snr) (g snr) (realDim Nr) ⟨snr, hsnr.le⟩ u ≤
            snr ^ (-(((D : ℝ) * Nr - r / ((K : ℝ) / (N : ℝ))) - ε))) := by
  obtain ⟨Cq, hq_hi⟩ := hq_hi
  set τ : ℝ := (K : ℝ) / (N : ℝ)
  have hτ : 0 < τ := div_pos (Nat.cast_pos.mpr hK) (Nat.cast_pos.mpr hN)
  have hexp_nn : 0 ≤ r / τ := div_nonneg hr0 hτ.le
  have hCq_pos : 0 < Cq := by
    obtain ⟨snr₀, hhi₀, hsnr₀⟩ := (hq_hi.and (eventually_ge_atTop (2 : ℝ))).exists
    have hq2 : (2 : ℝ) ≤ Fintype.card (F snr₀) := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
    have hc1₀ : 0 < 1 + halfSnr snr₀ := by rw [halfSnr_def]; linarith
    have hrpow₀ : 0 < (1 + halfSnr snr₀) ^ (r / τ) := Real.rpow_pos_of_pos hc1₀ _
    nlinarith
  set d : ℝ := (D : ℝ) * Nr - r / τ
  have hd_pos : 0 < d := by
    have : (1 : ℝ) * Nr ≤ (D : ℝ) * Nr :=
      mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr hD) (Nat.cast_nonneg _)
    linarith
  let m₀ : ℕ := realDim Nr * D
  have hm₀_pos : 1 ≤ m₀ := Nat.mul_pos (by rw [realDim_eq]; omega) hD
  have hgam_pos : 0 < Real.Gamma ((m₀ : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  let C_pep : ℝ :=
    gaussianQ 1 * Real.exp (-(1 / 2 : ℝ)) * 2 / ((m₀ : ℝ) * Real.Gamma ((m₀ : ℝ) / 2))
  let C₁ : ℝ := (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (r / τ) * C_pep
  let C₂ : ℝ := ((2 : ℝ) ^ N / Real.sqrt (2 * Real.pi * Nr) * Cq) * 2 ^ d
  have hδ_pos : 0 < (Nr : ℝ) - r / τ := by linarith
  have hc_top : Tendsto (fun snr : ℝ ↦ 1 + halfSnr snr) atTop atTop := by
    rw [show (fun snr : ℝ ↦ 1 + halfSnr snr) = fun snr : ℝ ↦ 1 + snr / 2 by
      ext snr; rw [halfSnr_def]]
    exact tendsto_atTop_add_const_left atTop 1 ((tendsto_id (α := ℝ)).atTop_div_const two_pos)
  have hCq_lim : Tendsto (fun snr : ℝ ↦ Cq * (1 + halfSnr snr) ^ (-((Nr : ℝ) - r / τ)))
      atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hδ_pos).comp hc_top).const_mul Cq
  have hCq_ev : ∀ᶠ snr in atTop, Cq ≤ (1 + halfSnr snr) ^ ((Nr : ℝ) - r / τ) := by
    filter_upwards [hCq_lim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
      eventually_ge_atTop (2 : ℝ)] with snr hle hsnr2
    have hc1 : 0 < 1 + halfSnr snr := by rw [halfSnr_def]; linarith
    have hp := Real.rpow_pos_of_pos hc1 ((Nr : ℝ) - r / τ)
    calc Cq = Cq * (1 + halfSnr snr) ^ (-((Nr : ℝ) - r / τ)) *
          (1 + halfSnr snr) ^ ((Nr : ℝ) - r / τ) := by
          rw [mul_assoc, ← Real.rpow_add hc1, neg_add_cancel, Real.rpow_zero, mul_one]
      _ ≤ 1 * (1 + halfSnr snr) ^ ((Nr : ℝ) - r / τ) := mul_le_mul_of_nonneg_right hle hp.le
      _ = (1 + halfSnr snr) ^ ((Nr : ℝ) - r / τ) := one_mul _
  have hbound_ev : ∀ᶠ snr in atTop,
      C₁ * snr ^ (-d) ≤ codedWordErrorBound (Δ snr) (realDim Nr) snr ∧
        codedWordErrorBound (Δ snr) (realDim Nr) snr ≤ C₂ * snr ^ (-d) := by
    filter_upwards [hMDS, hdim, hq_lo, hq_hi, hCq_ev, eventually_ge_atTop (2 : ℝ)]
      with snr hmds_s hdim_s hlo hhi hCq_le hsnr2
    have hsnr_pos : 0 < snr := by linarith
    have hc : 1 ≤ halfSnr snr := by rw [halfSnr_def]; linarith
    have hc1 : 0 < 1 + halfSnr snr := by linarith
    have hdist_eq : (Δ snr : Set (Fin N → F snr)).hammingMinDist = D := by
      have h1 := hmds_s.finrank_add_hammingMinDist; rw [hdim_s, Fintype.card_fin] at h1; omega
    refine ⟨?_, ?_⟩
    · have hq_ge2 : (2 : ℝ) ≤ Fintype.card (F snr) := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
      have hq_sub1_ge : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (r / τ) * snr ^ (r / τ) ≤
          (Fintype.card (F snr) : ℝ) - 1 := by
        have hrpow_ge := Real.rpow_le_rpow (by positivity)
          (show (1 / 2 : ℝ) * snr ≤ 1 + halfSnr snr by rw [halfSnr_def]; linarith) hexp_nn
        rw [Real.mul_rpow (by norm_num) hsnr_pos.le] at hrpow_ge; linarith
      have hrpow_split : snr ^ (-d) = snr ^ (r / τ) * snr ^ (-((D : ℝ) * Nr)) := by
        rw [← Real.rpow_add hsnr_pos]; congr 1; simp only [d]; ring
      calc C₁ * snr ^ (-d)
          = ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (r / τ) * snr ^ (r / τ)) *
              (C_pep * snr ^ (-((D : ℝ) * Nr))) := by simp only [C₁]; rw [hrpow_split]; ring
        _ ≤ ((Fintype.card (F snr) : ℝ) - 1) * (C_pep * snr ^ (-((D : ℝ) * Nr))) :=
            mul_le_mul_of_nonneg_right hq_sub1_ge (by have := gaussianQ_pos 1; positivity)
        _ ≤ codedWordErrorBound (Δ snr) (realDim Nr) snr := by
            rw [← mul_assoc]
            exact mds_single_term_ge_lowerBound hNr hD (by omega) hmds_s hdist_eq hc
    · have hq_nr : (Fintype.card (F snr) : ℝ) ≤ (1 + halfSnr snr) ^ Nr := by
        calc (Fintype.card (F snr) : ℝ)
            ≤ Cq * (1 + halfSnr snr) ^ (r / τ) := hhi
          _ ≤ (1 + halfSnr snr) ^ ((Nr : ℝ) - r / τ) * (1 + halfSnr snr) ^ (r / τ) :=
              mul_le_mul_of_nonneg_right hCq_le (Real.rpow_nonneg hc1.le _)
          _ = (1 + halfSnr snr) ^ Nr := by
              rw [← Real.rpow_add hc1, sub_add_cancel, Real.rpow_natCast]
      have hcard_ub := codedWordErrorBound_realDim_le_mul_card hmds_s hNr hc hq_nr
      rw [hdist_eq] at hcard_ub
      have hmid :
          ((2 : ℝ) ^ N / Real.sqrt (2 * Real.pi * Nr)) * (Fintype.card (F snr) : ℝ) *
            (1 + halfSnr snr) ^ (-((D : ℝ) * Nr)) ≤
            ((2 : ℝ) ^ N / Real.sqrt (2 * Real.pi * Nr) * Cq) *
              (1 + halfSnr snr) ^ (-d) := by
        calc ((2 : ℝ) ^ N / Real.sqrt (2 * Real.pi * Nr)) * (Fintype.card (F snr) : ℝ) *
              (1 + halfSnr snr) ^ (-((D : ℝ) * Nr))
            ≤ ((2 : ℝ) ^ N / Real.sqrt (2 * Real.pi * Nr)) *
                (Cq * (1 + halfSnr snr) ^ (r / τ)) *
                (1 + halfSnr snr) ^ (-((D : ℝ) * Nr)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hhi (by positivity))
                (Real.rpow_nonneg hc1.le _)
          _ = ((2 : ℝ) ^ N / Real.sqrt (2 * Real.pi * Nr) * Cq) *
                ((1 + halfSnr snr) ^ (r / τ) * (1 + halfSnr snr) ^ (-((D : ℝ) * Nr))) := by ring
          _ = ((2 : ℝ) ^ N / Real.sqrt (2 * Real.pi * Nr) * Cq) *
                (1 + halfSnr snr) ^ (-d) := by
              rw [← Real.rpow_add hc1]; congr 2; simp only [d]; ring
      refine hcard_ub.trans (hmid.trans ?_)
      simp only [C₂]
      rw [mul_assoc ((2 : ℝ) ^ N / Real.sqrt (2 * Real.pi * Nr) * Cq)]
      exact mul_le_mul_of_nonneg_left
        (rpow_neg_le_two_pow_mul_snr hsnr_pos hd_pos.le) (by positivity)
  have hdmt : AchievesDMT
      (fun snr : ℝ ↦ τ * Real.log (Fintype.card (F snr) : ℝ))
      (fun snr : ℝ ↦ codedWordErrorBound (Δ snr) (realDim Nr) snr) r d := by
    rw [achievesDMT_def]; refine ⟨?_, ?_⟩
    · rw [achievesMultiplexingGain_def]
      let c₀ : ℝ := τ * Real.log ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (r / τ))
      let c₁ : ℝ := τ * Real.log Cq
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
          simpa using (tendsto_const_nhds (x := c₀)).div_atTop Real.tendsto_log_atTop |>.add
            tendsto_const_nhds) (by
          simpa using (tendsto_const_nhds (x := c₁)).div_atTop Real.tendsto_log_atTop |>.add
            tendsto_const_nhds) ?_ ?_
      · filter_upwards [hq_lo, eventually_ge_atTop (2 : ℝ)] with snr hlo hsnr2
        have hsnr_pos : 0 < snr := by linarith
        have hlog_pos : 0 < Real.log snr := Real.log_pos (by linarith)
        have hrpow_ge := Real.rpow_le_rpow (by positivity)
          (show (1 / 2 : ℝ) * snr ≤ 1 + halfSnr snr by rw [halfSnr_def]; linarith) hexp_nn
        rw [Real.mul_rpow (by norm_num) hsnr_pos.le] at hrpow_ge
        have hlog_le := Real.log_le_log (by positivity) (by linarith :
          ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (r / τ)) * snr ^ (r / τ) ≤ (Fintype.card (F snr) : ℝ))
        rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hsnr_pos _).ne',
          Real.log_rpow hsnr_pos] at hlog_le
        have hmul_le := mul_le_mul_of_nonneg_left hlog_le hτ.le
        rw [show τ * (Real.log ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (r / τ)) + r / τ * Real.log snr) =
          c₀ + r * Real.log snr by simp only [c₀]; field_simp [hτ.ne']] at hmul_le
        exact ((div_le_div_of_nonneg_right hmul_le hlog_pos.le).trans_eq' (by
          field_simp [hlog_pos.ne']))
      · filter_upwards [hq_hi, eventually_ge_atTop (2 : ℝ)] with snr hhi hsnr2
        have hsnr_pos : 0 < snr := by linarith
        have hlog_pos : 0 < Real.log snr := Real.log_pos (by linarith)
        have hq_le_snr : (Fintype.card (F snr) : ℝ) ≤ Cq * snr ^ (r / τ) := hhi.trans <|
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by rw [halfSnr_def]; linarith)
              (by rw [halfSnr_def]; linarith) hexp_nn) hCq_pos.le
        have hlog_le := Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) hq_le_snr
        rw [Real.log_mul hCq_pos.ne' (Real.rpow_pos_of_pos hsnr_pos _).ne',
          Real.log_rpow hsnr_pos] at hlog_le
        have hmul_le := mul_le_mul_of_nonneg_left hlog_le hτ.le
        rw [show τ * (Real.log Cq + r / τ * Real.log snr) =
          c₁ + r * Real.log snr by simp only [c₁]; field_simp [hτ.ne']] at hmul_le
        exact (div_le_div_of_nonneg_right hmul_le hlog_pos.le).trans_eq (by
          field_simp [hlog_pos.ne'])
    · exact achievesDiversityGain_of_sandwich (C₁ := C₁) (C₂ := C₂)
        (by have := gaussianQ_pos 1; positivity) hbound_ev
  let gEnc : ∀ snr : ℝ, DisjointMBMEncoder (F snr) N (N * Fintype.card (F snr)) :=
    fun snr ↦ Classical.choice (exists_disjointMBMEncoder (F snr) le_rfl)
  refine ⟨hdmt, fun snr ↦ N * Fintype.card (F snr), gEnc, fun _ ↦ le_rfl, ?_, ?_⟩
  · have hn_dim : 1 ≤ realDim Nr := by rw [realDim_eq]; omega
    filter_upwards [hMDS] with snr hmds_s hsnr u hu
    exact codedEnsemble_mlWordError_prob_le hn_dim hmds_s.ne_bot (gEnc snr)
      (show (0 : ℝ≥0) < ⟨snr, hsnr.le⟩ from hsnr) hu
  · intro ε hε
    have hn_dim : 1 ≤ realDim Nr := by rw [realDim_eq]; omega
    have hC₂_lim : Tendsto (fun snr : ℝ ↦ C₂ * snr ^ (-ε)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hε).const_mul C₂
    filter_upwards [hMDS, hbound_ev, eventually_ge_atTop (2 : ℝ),
      hC₂_lim.eventually (Iio_mem_nhds zero_lt_one)] with snr hmds_s hbev hsnr2 hC₂_lt hsnr u hu
    have hsnr_pos : 0 < snr := by linarith
    have hml := codedEnsemble_mlWordError_prob_le hn_dim hmds_s.ne_bot (gEnc snr)
      (show (0 : ℝ≥0) < ⟨snr, hsnr.le⟩ from hsnr) hu
    refine hml.trans (hbev.2.trans ?_)
    calc C₂ * snr ^ (-d)
        = (C₂ * snr ^ (-ε)) * snr ^ (-(d - ε)) := by
          rw [mul_assoc C₂, ← Real.rpow_add hsnr_pos]; congr 2; ring
      _ ≤ 1 * snr ^ (-(d - ε)) :=
          mul_le_mul_of_nonneg_right (le_of_lt hC₂_lt) (Real.rpow_nonneg hsnr_pos.le _)
      _ = snr ^ (-(d - ε)) := one_mul _

/-- **Corollary (Prime-Field Reed–Solomon MBM Achieves General `(N, K, N - K + 1)` DMT)**:
For any $N_r \ge 1$, $1 \le K \le N$, and multiplexing gain $r \ge 0$ with $r / (K / N) < N_r$,
Bertrand's postulate yields primes $p(\mathsf{snr}) \ge \max(2, N)$ and $(N, K, N - K + 1)$
Reed–Solomon codes $\Delta(\mathsf{snr})$ over $\mathbb{F}_{p(\mathsf{snr})}$ with disjoint-subset
MBM encoders achieving DMT $(r, (N - K + 1) N_r - r / (K / N))$ while bounding the ensemble ML
word error probability `codedEnsembleMLWordError`. -/
theorem exists_reedSolomon_codedMBM_achievesDMT
    {Nr N K : ℕ} (hNr : 1 ≤ Nr) (hK : 1 ≤ K) (hKN : K ≤ N)
    {r : ℝ} (hr0 : 0 ≤ r) (hr_lt : r / ((K : ℝ) / (N : ℝ)) < Nr) :
    ∃ (p : ℝ → ℕ) (hp : ∀ snr : ℝ, Nat.Prime (p snr)) (M : ℝ → ℕ)
      (α : ∀ snr : ℝ, Fin N → ZMod (p snr))
      (g : ∀ snr : ℝ, DisjointMBMEncoder (ZMod (p snr)) N (M snr)),
      let _ : ∀ snr : ℝ, Fact (Nat.Prime (p snr)) := fun snr ↦ ⟨hp snr⟩
      (∀ snr : ℝ, N ≤ p snr ∧ Function.Injective (α snr) ∧ N * p snr ≤ M snr ∧
        TauCeti.IsMDS (TauCeti.reedSolomonCode (α snr) K) ∧
        Module.finrank (ZMod (p snr)) (TauCeti.reedSolomonCode (α snr) K) = K ∧
        (TauCeti.reedSolomonCode (α snr) K : Set (Fin N → ZMod (p snr))).hammingMinDist =
          N - K + 1) ∧
      (∀ (snr : ℝ) (hsnr : 0 < snr) (u : Fin N → ZMod (p snr)),
        u ∈ TauCeti.reedSolomonCode (α snr) K →
        codedEnsembleMLWordError (TauCeti.reedSolomonCode (α snr) K) (g snr) (realDim Nr)
          ⟨snr, hsnr.le⟩ u ≤
          codedWordErrorBound (TauCeti.reedSolomonCode (α snr) K) (realDim Nr) snr) ∧
      (∀ ε > 0, ∀ᶠ snr in atTop, ∀ (hsnr : 0 < snr) (u : Fin N → ZMod (p snr)),
        u ∈ TauCeti.reedSolomonCode (α snr) K →
        codedEnsembleMLWordError (TauCeti.reedSolomonCode (α snr) K) (g snr) (realDim Nr)
          ⟨snr, hsnr.le⟩ u ≤
          snr ^ (-((((N - K + 1 : ℕ) : ℝ) * Nr - r / ((K : ℝ) / (N : ℝ))) - ε))) ∧
      AchievesDMT
        (fun snr : ℝ ↦ ((K : ℝ) / (N : ℝ)) * Real.log (p snr : ℝ))
        (fun snr : ℝ ↦
          codedWordErrorBound (TauCeti.reedSolomonCode (α snr) K) (realDim Nr) snr)
        r (((N - K + 1 : ℕ) : ℝ) * Nr - r / ((K : ℝ) / (N : ℝ))) := by
  have hN : 1 ≤ N := le_trans hK hKN
  have hD : 1 ≤ N - K + 1 := by omega
  have hKD : K + (N - K + 1) = N + 1 := by omega
  have hn_dim : 1 ≤ realDim Nr := by rw [realDim_eq]; omega
  set τ : ℝ := (K : ℝ) / (N : ℝ)
  have hτ : 0 < τ := div_pos (Nat.cast_pos.mpr hK) (Nat.cast_pos.mpr hN)
  have hprime_choice : ∃ (p : ℝ → ℕ) (hp : ∀ snr : ℝ, Nat.Prime (p snr)),
      (∀ snr : ℝ, N ≤ p snr) ∧
      (∀ᶠ snr in atTop, (1 / 2 : ℝ) * (1 + halfSnr snr) ^ (r / τ) ≤ (p snr : ℝ)) ∧
      (∃ Cq : ℝ, ∀ᶠ snr in atTop, (p snr : ℝ) ≤ Cq * (1 + halfSnr snr) ^ (r / τ)) := by
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · obtain ⟨p₀, hp₀_ge, hp₀_prime⟩ := Nat.exists_infinite_primes (max 2 N)
      have hp₀_2 : 2 ≤ p₀ := le_trans (le_max_left 2 N) hp₀_ge
      have hp₀_N : N ≤ p₀ := le_trans (le_max_right 2 N) hp₀_ge
      refine ⟨fun _ ↦ p₀, fun _ ↦ hp₀_prime, fun _ ↦ hp₀_N, ?_, (p₀ : ℝ), ?_⟩
      · filter_upwards with snr
        have hp₀_real : (2 : ℝ) ≤ p₀ := Nat.ofNat_le_cast.mpr hp₀_2
        rw [zero_div, Real.rpow_zero, mul_one]; linarith
      · filter_upwards with snr; rw [zero_div, Real.rpow_zero, mul_one]
    · have hexp_pos : 0 < r / τ := div_pos hr_pos hτ
      let target : ℝ → ℕ := fun snr ↦ max (max 1 N) ⌊(1 + halfSnr snr) ^ (r / τ) / 2⌋₊
      choose p hp hp_gt hp_le using fun snr : ℝ ↦ Nat.exists_prime_lt_and_le_two_mul (target snr)
        (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le zero_lt_one
          (le_trans (le_max_left 1 N) (le_max_left (max 1 N) _))))
      have hp_N : ∀ snr : ℝ, N ≤ p snr := fun snr ↦
        (le_trans (le_max_right 1 N) (le_max_left (max 1 N) _)).trans (hp_gt snr).le
      refine ⟨p, hp, hp_N, ?_, 1, ?_⟩
      · filter_upwards [eventually_ge_atTop (2 : ℝ)] with snr _
        set X : ℝ := (1 + halfSnr snr) ^ (r / τ)
        have hgt_real : (target snr : ℝ) + 1 ≤ p snr := by
          exact_mod_cast Nat.succ_le_of_lt (hp_gt snr)
        by_cases hX2 : X / 2 < 1
        · have : (1 : ℝ) ≤ target snr := Nat.one_le_cast.mpr
            (le_trans (le_max_left 1 N) (le_max_left (max 1 N) _))
          linarith
        · push Not at hX2
          have : X / 2 - 1 < (⌊X / 2⌋₊ : ℝ) := Nat.sub_one_lt_floor _
          have : (⌊X / 2⌋₊ : ℝ) ≤ target snr := Nat.cast_le.mpr (le_max_right (max 1 N) _)
          linarith
      · have htend_X : Tendsto (fun snr : ℝ ↦ (1 + halfSnr snr) ^ (r / τ)) atTop atTop := by
          rw [show (fun snr : ℝ ↦ (1 + halfSnr snr) ^ (r / τ)) =
              fun snr : ℝ ↦ (1 + snr / 2) ^ (r / τ) by ext snr; rw [halfSnr_def]]
          exact (tendsto_rpow_atTop hexp_pos).comp
            (tendsto_atTop_add_const_left atTop 1 ((tendsto_id (α := ℝ)).atTop_div_const two_pos))
        filter_upwards [htend_X.eventually (eventually_ge_atTop (2 * (max 1 N : ℝ)))]
          with snr hX2_ge
        set X : ℝ := (1 + halfSnr snr) ^ (r / τ)
        have hmax_le : ((max 1 N : ℕ) : ℝ) ≤ X / 2 := by
          rw [Nat.cast_max, Nat.cast_one]
          linarith
        have hX2_nn : 0 ≤ X / 2 := le_trans (Nat.cast_nonneg _) hmax_le
        have ht_eq : target snr = ⌊X / 2⌋₊ :=
          max_eq_right ((Nat.le_floor_iff hX2_nn).mpr hmax_le)
        have hle_real : (p snr : ℝ) ≤ 2 * (target snr : ℝ) := by exact_mod_cast hp_le snr
        have hfl : (⌊X / 2⌋₊ : ℝ) ≤ X / 2 := Nat.floor_le hX2_nn
        rw [ht_eq] at hle_real; linarith
  obtain ⟨p, hp, hp_N, hq_lo, Cq, hq_hi⟩ := hprime_choice
  let _ : ∀ snr : ℝ, Fact (Nat.Prime (p snr)) := fun snr ↦ ⟨hp snr⟩
  let _ : ∀ snr : ℝ, NeZero (p snr) := fun snr ↦ ⟨(hp snr).ne_zero⟩
  let α : ∀ snr : ℝ, Fin N → ZMod (p snr) := fun snr i ↦ (i.1 : ZMod (p snr))
  have hα_inj : ∀ snr : ℝ, Function.Injective (α snr) := fun snr i₁ i₂ heq ↦ by
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i₁.2 (hp_N snr)),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le i₂.2 (hp_N snr))] at hval
    exact Fin.ext hval
  let Δ : ∀ snr : ℝ, TauCeti.LinearCode (ZMod (p snr)) (Fin N) :=
    fun snr ↦ TauCeti.reedSolomonCode (α snr) K
  have hMDS_all : ∀ snr : ℝ, TauCeti.IsMDS (Δ snr) := fun snr ↦
    TauCeti.isMDS_reedSolomonCode (hα_inj snr) hK (by simpa using hKN)
  have hdim_all : ∀ snr : ℝ, Module.finrank (ZMod (p snr)) (Δ snr) = K := fun snr ↦
    TauCeti.finrank_reedSolomonCode (hα_inj snr) (by simpa using hKN)
  have hdist_all : ∀ snr : ℝ, (Δ snr : Set (Fin N → ZMod (p snr))).hammingMinDist = N - K + 1 :=
    fun snr ↦ by
      simpa using TauCeti.hammingMinDist_reedSolomonCode (hα_inj snr) hK (by simpa using hKN)
  have hmain := codedMBM_achievesDMT_of_mds_family hNr hN hK hD hKD Δ
    (Eventually.of_forall hMDS_all) (Eventually.of_forall hdim_all) hr0 hr_lt
    (hq_lo.mono fun snr h ↦ by simpa [ZMod.card] using h)
    ⟨Cq, hq_hi.mono fun snr h ↦ by simpa [ZMod.card] using h⟩
  obtain ⟨hdmt, M, g, hM_ge, _, hdecay⟩ := hmain
  refine ⟨p, hp, M, α, g,
    fun snr ↦ ⟨hp_N snr, hα_inj snr, by simpa [ZMod.card] using hM_ge snr,
      hMDS_all snr, hdim_all snr, hdist_all snr⟩,
    fun snr hsnr u hu ↦ codedEnsemble_mlWordError_prob_le hn_dim (hMDS_all snr).ne_bot
      (g snr) (show (0 : ℝ≥0) < ⟨snr, hsnr.le⟩ from hsnr) hu,
    fun ε hε ↦ ?_,
    by simpa [ZMod.card] using hdmt⟩
  filter_upwards [hdecay ε hε] with snr hdec hsnr u hu
  exact hdec hsnr u hu

/-- **Corollary (Prime-Field Repetition-Code MBM Achieves DMT)**: For every $N_r \ge 1$,
$N \ge 1$, and multiplexing gain $r \ge 0$ with $r / (1 / N) < N_r$, Bertrand's postulate yields
primes $p(\mathsf{snr})$ such that $(N, 1, N)$ repetition codes over $\mathbb{F}_{p(\mathsf{snr})}$
with disjoint-subset MBM encoders over $M(\mathsf{snr}) = N p(\mathsf{snr})$ constellation points
bound the ensemble ML word error probability by `codedWordErrorBound` and achieve the DMT pair
$(r, N \cdot N_r - r / (1 / N))$. -/
theorem exists_primeField_repetition_codedMBM_achievesDMT
    {Nr N : ℕ} (hNr : 1 ≤ Nr) (hN : 1 ≤ N)
    {r : ℝ} (hr0 : 0 ≤ r) (hr_lt : r / ((1 : ℝ) / N) < Nr) :
    ∃ (p : ℝ → ℕ) (M : ℝ → ℕ) (g : ∀ snr : ℝ, DisjointMBMEncoder (ZMod (p snr)) N (M snr)),
      (∀ snr : ℝ, Nat.Prime (p snr) ∧ N * p snr ≤ M snr) ∧
      (∀ (snr : ℝ) (hsnr : 0 < snr) (u : Fin N → ZMod (p snr)),
        u ∈ TauCeti.repetitionCode (ZMod (p snr)) (Fin N) →
        codedEnsembleMLWordError (TauCeti.repetitionCode (ZMod (p snr)) (Fin N)) (g snr)
          (realDim Nr) ⟨snr, hsnr.le⟩ u ≤
          codedWordErrorBound (TauCeti.repetitionCode (ZMod (p snr)) (Fin N)) (realDim Nr) snr) ∧
      AchievesDMT
        (fun snr : ℝ ↦ ((1 : ℝ) / N) * Real.log (p snr : ℝ))
        (fun snr : ℝ ↦
          codedWordErrorBound (TauCeti.repetitionCode (ZMod (p snr)) (Fin N)) (realDim Nr) snr)
        r ((N : ℝ) * Nr - r / ((1 : ℝ) / N)) := by
  have hne_fin : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hn_dim : 1 ≤ realDim Nr := by rw [realDim_eq]; omega
  set τ : ℝ := (1 : ℝ) / N; have hτ : 0 < τ := div_pos zero_lt_one (Nat.cast_pos.mpr hN)
  have hchoice : ∃ (p : ℝ → ℕ) (hp : ∀ snr : ℝ, Nat.Prime (p snr)),
      (∀ᶠ snr in atTop, (1 / 2 : ℝ) * (1 + halfSnr snr) ^ (r / τ) ≤ (p snr : ℝ)) ∧
      (∃ Cq : ℝ, ∀ᶠ snr in atTop, (p snr : ℝ) ≤ Cq * (1 + halfSnr snr) ^ (r / τ)) := by
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · refine ⟨fun _ ↦ 2, fun _ ↦ Nat.prime_two, ?_, 2, ?_⟩
      · filter_upwards with snr; rw [zero_div, Real.rpow_zero, mul_one]; norm_num
      · filter_upwards with snr; rw [zero_div, Real.rpow_zero, mul_one]; norm_num
    · have hexp_pos : 0 < r / τ := div_pos hr_pos hτ
      let target : ℝ → ℕ := fun snr ↦ max 1 ⌊(1 + halfSnr snr) ^ (r / τ) / 2⌋₊
      choose p hp hp_gt hp_le using fun snr : ℝ ↦ Nat.exists_prime_lt_and_le_two_mul (target snr)
        (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)))
      refine ⟨p, hp, ?_, 1, ?_⟩
      · filter_upwards [eventually_ge_atTop (2 : ℝ)] with snr _
        set X : ℝ := (1 + halfSnr snr) ^ (r / τ)
        have hgt_real : (target snr : ℝ) + 1 ≤ p snr := by
          exact_mod_cast Nat.succ_le_of_lt (hp_gt snr)
        by_cases hX2 : X / 2 < 1
        · have : (1 : ℝ) ≤ target snr := Nat.one_le_cast.mpr (le_max_left 1 _); linarith
        · push Not at hX2
          have : X / 2 - 1 < (⌊X / 2⌋₊ : ℝ) := Nat.sub_one_lt_floor _
          have : (⌊X / 2⌋₊ : ℝ) ≤ target snr := Nat.cast_le.mpr (le_max_right 1 _); linarith
      · have htend_X : Tendsto (fun snr : ℝ ↦ (1 + halfSnr snr) ^ (r / τ)) atTop atTop := by
          rw [show (fun snr : ℝ ↦ (1 + halfSnr snr) ^ (r / τ)) =
              fun snr : ℝ ↦ (1 + snr / 2) ^ (r / τ) by ext snr; rw [halfSnr_def]]
          exact (tendsto_rpow_atTop hexp_pos).comp
            (tendsto_atTop_add_const_left atTop 1 ((tendsto_id (α := ℝ)).atTop_div_const two_pos))
        filter_upwards [htend_X.eventually (eventually_ge_atTop (2 : ℝ))] with snr hX2_ge
        set X : ℝ := (1 + halfSnr snr) ^ (r / τ)
        have ht_eq : target snr = ⌊X / 2⌋₊ :=
          max_eq_right ((Nat.le_floor_iff (by linarith)).mpr (by linarith))
        have hle_real : (p snr : ℝ) ≤ 2 * (target snr : ℝ) := by exact_mod_cast hp_le snr
        have hfl : (⌊X / 2⌋₊ : ℝ) ≤ X / 2 := Nat.floor_le (by linarith)
        rw [ht_eq] at hle_real; linarith
  obtain ⟨p, hp, hq_lo, Cq, hq_hi⟩ := hchoice
  let _ : ∀ snr : ℝ, Fact (Nat.Prime (p snr)) := fun snr ↦ ⟨hp snr⟩
  let _ : ∀ snr : ℝ, NeZero (p snr) := fun snr ↦ ⟨(hp snr).ne_zero⟩
  let g : ∀ snr : ℝ, DisjointMBMEncoder (ZMod (p snr)) N (N * p snr) := fun snr ↦
    Classical.choice (exists_disjointMBMEncoder (ZMod (p snr)) (by simp [ZMod.card]))
  have hmain := codedMBM_achievesDMT_of_mds_family (Nr := Nr) (N := N) (K := 1) (D := N)
    hNr hN le_rfl hN (by omega)
    (fun snr ↦ TauCeti.repetitionCode (ZMod (p snr)) (Fin N))
    (Eventually.of_forall fun _ ↦ TauCeti.isMDS_repetitionCode)
    (Eventually.of_forall fun _ ↦ TauCeti.finrank_repetitionCode)
    hr0 (by rw [Nat.cast_one]; exact hr_lt)
    (hq_lo.mono fun snr h ↦ by rw [Nat.cast_one, ZMod.card]; exact h)
    ⟨Cq, hq_hi.mono fun snr h ↦ by rw [Nat.cast_one, ZMod.card]; exact h⟩
  refine ⟨p, fun snr ↦ N * p snr, g, fun snr ↦ ⟨hp snr, le_rfl⟩, fun snr hsnr u hu ↦
      codedEnsemble_mlWordError_prob_le hn_dim TauCeti.isMDS_repetitionCode.ne_bot
        (g snr) (show (0 : ℝ≥0) < ⟨snr, hsnr.le⟩ from hsnr) hu, ?_⟩
  have hdmt := hmain.1
  rw [Nat.cast_one] at hdmt
  simpa only [ZMod.card] using hdmt

/-- **Counterexample to Section 5.2 eq. `(299)`**: for the `(2, 1, 2)` MDS repetition code `Δ`
over `ZMod 7` with `n = realDim 2 = 4` and `c = halfSnr 4 = 2`, we have `2 ≤ D`,
`(n + 1) / ((n + 2) * c) ≤ 1`, and `q = 7 < 9 = (1 + c)^{n/2}`, yet `codedWordErrorBound Δ 4 4`
strictly exceeds the factor-1 sum `(299)`. -/
theorem errata_eq299_mds_counterexample :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let Δ : TauCeti.LinearCode (ZMod 7) (Fin 2) := TauCeti.repetitionCode (ZMod 7) (Fin 2)
    TauCeti.IsMDS Δ ∧
      2 ≤ (Δ : Set (Fin 2 → ZMod 7)).hammingMinDist ∧
      ((realDim 2 : ℝ) + 1) / (((realDim 2 : ℝ) + 2) * halfSnr 4) ≤ 1 ∧
      (Fintype.card (ZMod 7) : ℝ) < (1 + halfSnr 4) ^ ((realDim 2 : ℝ) / 2) ∧
      ∑ i ∈ Finset.Icc (Δ : Set (Fin 2 → ZMod 7)).hammingMinDist 2,
        ((2 : ℕ).choose i : ℝ) * (Fintype.card (ZMod 7) : ℝ) ^
          (i - (Δ : Set (Fin 2 → ZMod 7)).hammingMinDist + 1) *
          ((Real.Gamma ((((realDim 2 * i : ℕ) : ℝ) + 1) / 2) /
            (2 * Real.sqrt Real.pi * Real.Gamma ((((realDim 2 * i : ℕ) : ℝ) + 2) / 2))) *
            (1 + halfSnr 4) ^ (-(((realDim 2 * i : ℕ) : ℝ) / 2))) <
        codedWordErrorBound Δ (realDim 2) 4 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  dsimp only
  set Δ : TauCeti.LinearCode (ZMod 7) (Fin 2) := TauCeti.repetitionCode (ZMod 7) (Fin 2)
  have hMDS : TauCeti.IsMDS Δ := TauCeti.isMDS_repetitionCode
  have hdist : (Δ : Set (Fin 2 → ZMod 7)).hammingMinDist = 2 := by
    have h1 := hMDS.finrank_add_hammingMinDist
    rw [TauCeti.finrank_repetitionCode, Fintype.card_fin] at h1; omega
  have hfilt : Finset.univ.filter (fun I : Finset (Fin 2) ↦
      (Δ : Set (Fin 2 → ZMod 7)).hammingMinDist ≤ I.card) = {Finset.univ} := by
    rw [hdist]; ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ Finset.eq_univ_of_card I (by
        rw [Fintype.card_fin]
        exact le_antisymm (by simpa using Finset.card_le_univ I) h),
      fun h ↦ by simp [h]⟩
  have hbound : codedWordErrorBound Δ (realDim 2) 4 = (6 : ℝ) * exactPEPIntegral (realDim 4) 4 := by
    rw [codedWordErrorBound_def, hfilt, Finset.sum_singleton,
      mds_exactSupportSubcode_card_eq_sub_one hMDS (by simp [hdist]), ZMod.card]
    norm_num [realDim_eq]
  have ⟨_, _, _, hc4, hrhs8, hlt⟩ := errata_eq299_pep_step_counterexample
  refine ⟨hMDS, by omega, by simpa [realDim_eq] using hc4, ?_, ?_⟩
  · rw [ZMod.card, halfSnr_def, realDim_eq]; norm_num
  · rw [hdist, Finset.Icc_self, Finset.sum_singleton, ZMod.card, hbound,
      show (2 : ℕ).choose 2 = 1 by decide, show realDim 2 * 2 = 8 by rw [realDim_eq]]
    simp only [Nat.cast_one, one_mul, Nat.sub_self, zero_add, pow_one, Nat.cast_ofNat]
    rw [← neg_div, hrhs8]
    exact hlt

/-! ### Two-Sided DMT for Actual MDS-Coded Ensemble ML Word Error Probability -/

private lemma gaussianReal_zero_one_Icc_neg_one_one_pos' :
    0 < (gaussianReal 0 1).real (Icc (-1 : ℝ) 1) := by
  have hsub : Ioc (0 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 := fun x ⟨h0, h1⟩ ↦ ⟨by linarith, h1⟩
  have hdiff : Ioc (0 : ℝ) 1 = Ioi (0 : ℝ) \ Ioi (1 : ℝ) := by
    ext x; simp
  have hle := measureReal_mono (μ := gaussianReal 0 1) hsub
  rw [hdiff, measureReal_sdiff (fun x hx ↦ lt_trans zero_lt_one hx) measurableSet_Ioi,
    ← gaussianQ_eq_measureReal_Ioi, ← gaussianQ_eq_measureReal_Ioi] at hle
  have hq : gaussianQ 1 < gaussianQ 0 := strictAnti_gaussianQ zero_lt_one
  linarith

/-- **Theorem (MDS-Coded SIMO-MBM Ensemble ML DMT, Section 5.2 & Eq. (3))**:
under the hypotheses of `codedMBM_achievesDMT_of_mds_family`, there exists a family of
disjoint-subset MBM encoders `g snr` over `M snr ≥ N * |F snr|` points such that the actual
ensemble ML word error probability `codedEnsembleMLWordError` satisfies matching high-SNR lower
and upper bounds uniformly in `u ∈ Δ snr`, and achieves the exact two-sided DMT pair
`(r, D * N_r - r / τ)` for every eventually-valid codeword family `u snr ∈ Δ snr`. -/
theorem codedMBM_ml_achievesDMT_of_mds_family
    {Nr N K D : ℕ} (hNr : 1 ≤ Nr) (hN : 1 ≤ N) (hK : 1 ≤ K) (hD : 1 ≤ D)
    (hKD : K + D = N + 1)
    {F : ℝ → Type*} [∀ snr, Field (F snr)] [∀ snr, Fintype (F snr)] [∀ snr, DecidableEq (F snr)]
    (Δ : ∀ snr, TauCeti.LinearCode (F snr) (Fin N))
    (hMDS : ∀ᶠ snr in atTop, TauCeti.IsMDS (Δ snr))
    (hdim : ∀ᶠ snr in atTop, Module.finrank (F snr) (Δ snr) = K)
    {r : ℝ} (hr0 : 0 ≤ r) (hr_lt : r / ((K : ℝ) / (N : ℝ)) < Nr)
    (hq_lo : ∀ᶠ snr in atTop,
      (1 / 2 : ℝ) * (1 + halfSnr snr) ^ (r / ((K : ℝ) / (N : ℝ))) ≤
        (Fintype.card (F snr) : ℝ))
    (hq_hi : ∃ Cq : ℝ, ∀ᶠ snr in atTop,
      (Fintype.card (F snr) : ℝ) ≤
        Cq * (1 + halfSnr snr) ^ (r / ((K : ℝ) / (N : ℝ)))) :
    ∃ (M : ℝ → ℕ) (g : ∀ snr : ℝ, DisjointMBMEncoder (F snr) N (M snr)),
      (∀ snr : ℝ, N * Fintype.card (F snr) ≤ M snr) ∧
      (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ snr in atTop, ∀ (hsnr : 0 < snr) (u : Fin N → F snr),
        u ∈ Δ snr →
          C₁ * snr ^ (-((D : ℝ) * Nr - r / ((K : ℝ) / (N : ℝ)))) ≤
            codedEnsembleMLWordError (Δ snr) (g snr) (realDim Nr) ⟨snr, hsnr.le⟩ u ∧
          codedEnsembleMLWordError (Δ snr) (g snr) (realDim Nr) ⟨snr, hsnr.le⟩ u ≤
            C₂ * snr ^ (-((D : ℝ) * Nr - r / ((K : ℝ) / (N : ℝ))))) ∧
      (∀ u : ∀ snr : ℝ, Fin N → F snr, (∀ᶠ snr in atTop, u snr ∈ Δ snr) →
        AchievesDMT
          (fun snr : ℝ ↦ ((K : ℝ) / (N : ℝ)) * Real.log (Fintype.card (F snr) : ℝ))
          (fun snr : ℝ ↦
            codedEnsembleMLWordError (Δ snr) (g snr) (realDim Nr) (Real.toNNReal snr) (u snr))
          r ((D : ℝ) * Nr - r / ((K : ℝ) / (N : ℝ)))) := by
  obtain ⟨Cq, hq_hi_ev⟩ := hq_hi
  have hmain := codedMBM_achievesDMT_of_mds_family hNr hN hK hD hKD Δ hMDS hdim hr0 hr_lt hq_lo
    ⟨Cq, hq_hi_ev⟩
  obtain ⟨hdmt_ub, M, g, hM_ge, hml_ub, _⟩ := hmain
  set τ : ℝ := (K : ℝ) / (N : ℝ)
  have hτ : 0 < τ := div_pos (Nat.cast_pos.mpr hK) (Nat.cast_pos.mpr hN)
  have hexp_nn : 0 ≤ r / τ := div_nonneg hr0 hτ.le
  set d : ℝ := (D : ℝ) * Nr - r / τ
  have hd_pos : 0 < d := by
    have : (1 : ℝ) * Nr ≤ (D : ℝ) * Nr :=
      mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr hD) (Nat.cast_nonneg _)
    linarith
  have hCq_pos : 0 < Cq := by
    obtain ⟨snr₀, hhi₀, hsnr₀⟩ := (hq_hi_ev.and (eventually_ge_atTop (2 : ℝ))).exists
    have hq2 : (2 : ℝ) ≤ Fintype.card (F snr₀) := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
    have hc1₀ : 0 < 1 + halfSnr snr₀ := by rw [halfSnr_def]; linarith
    have hrpow₀ : 0 < (1 + halfSnr snr₀) ^ (r / τ) := Real.rpow_pos_of_pos hc1₀ _
    nlinarith
  have hδ_pos : 0 < (Nr : ℝ) - r / τ := by linarith
  have hc_top : Tendsto (fun snr : ℝ ↦ 1 + halfSnr snr) atTop atTop := by
    rw [show (fun snr : ℝ ↦ 1 + halfSnr snr) = fun snr : ℝ ↦ 1 + snr / 2 by
      ext snr; rw [halfSnr_def]]
    exact tendsto_atTop_add_const_left atTop 1 ((tendsto_id (α := ℝ)).atTop_div_const two_pos)
  have hCq_lim : Tendsto (fun snr : ℝ ↦ Cq * (1 + halfSnr snr) ^ (-((Nr : ℝ) - r / τ)))
      atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hδ_pos).comp hc_top).const_mul Cq
  have hCq_ev : ∀ᶠ snr in atTop, Cq ≤ (1 + halfSnr snr) ^ ((Nr : ℝ) - r / τ) := by
    filter_upwards [hCq_lim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
      eventually_ge_atTop (2 : ℝ)] with snr hle hsnr2
    have hc1 : 0 < 1 + halfSnr snr := by rw [halfSnr_def]; linarith
    have hp := Real.rpow_pos_of_pos hc1 ((Nr : ℝ) - r / τ)
    calc Cq = Cq * (1 + halfSnr snr) ^ (-((Nr : ℝ) - r / τ)) *
          (1 + halfSnr snr) ^ ((Nr : ℝ) - r / τ) := by
          rw [mul_assoc, ← Real.rpow_add hc1, neg_add_cancel, Real.rpow_zero, mul_one]
      _ ≤ 1 * (1 + halfSnr snr) ^ ((Nr : ℝ) - r / τ) := mul_le_mul_of_nonneg_right hle hp.le
      _ = (1 + halfSnr snr) ^ ((Nr : ℝ) - r / τ) := one_mul _
  let n : ℕ := realDim Nr
  have hn_pos : 0 < n := by dsimp [n]; rw [realDim_eq]; omega
  have hnD_pos : 0 < n * D := Nat.mul_pos hn_pos hD
  let c₀ : ℝ := (gaussianReal 0 1).real (Icc (-1 : ℝ) 1)
  have hc₀_pos : 0 < c₀ := gaussianReal_zero_one_Icc_neg_one_one_pos'
  let δ : ℝ := 1 / (2 * ((n * D : ℕ) : ℝ))
  let c₁ : ℝ := (2 * δ / Real.sqrt (2 * Real.pi)) * Real.exp (-2)
  have hc₁_pos : 0 < c₁ := by
    have hδ0 : 0 < δ := by dsimp [δ]; positivity
    positivity
  let C_box : ℝ := c₁ ^ (n * D)
  have hC_box_pos : 0 < C_box := pow_pos hc₁_pos (n * D)
  let C₁ : ℝ := gaussianQ (1 / 2) * c₀ ^ (n * D) *
    (((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (r / τ) * C_box) / (1 + Cq * C_box))
  let C₂ : ℝ := ((2 : ℝ) ^ N / Real.sqrt (2 * Real.pi * Nr) * Cq) * 2 ^ d
  have hC₁_pos : 0 < C₁ := mul_pos
    (mul_pos (gaussianQ_pos (1 / 2)) (pow_pos hc₀_pos (n * D)))
    (div_pos (by positivity) (by positivity))
  have hC₂_pos : 0 < C₂ := by positivity
  have hbound_ev : ∀ᶠ snr in atTop, ∀ (hsnr : 0 < snr) (u : Fin N → F snr),
      u ∈ Δ snr →
        C₁ * snr ^ (-d) ≤
          codedEnsembleMLWordError (Δ snr) (g snr) (realDim Nr) ⟨snr, hsnr.le⟩ u ∧
        codedEnsembleMLWordError (Δ snr) (g snr) (realDim Nr) ⟨snr, hsnr.le⟩ u ≤
          C₂ * snr ^ (-d) := by
    filter_upwards [hMDS, hdim, hq_lo, hq_hi_ev, hCq_ev, hml_ub,
      eventually_ge_atTop (2 : ℝ)] with snr hmds_s hdim_s hlo hhi hCq_le hml_u hsnr2
    intro hsnr u hu
    have hsnr1 : 1 ≤ snr := by linarith
    have hc : 1 ≤ halfSnr snr := by rw [halfSnr_def]; linarith
    have hc1 : 0 < 1 + halfSnr snr := by linarith
    have hdist_eq : (Δ snr : Set (Fin N → F snr)).hammingMinDist = D := by
      have h1 := hmds_s.finrank_add_hammingMinDist; rw [hdim_s, Fintype.card_fin] at h1; omega
    refine ⟨?_, ?_⟩
    · have hprob_ge := codedEnsemble_mlWordError_prob_ge hmds_s hNr (g snr)
        (show 1 ≤ ((⟨snr, hsnr.le⟩ : ℝ≥0) : ℝ) from hsnr1) hu
      simp only [hdist_eq] at hprob_ge
      let p_box : ℝ := C_box * snr ^ (-((D : ℝ) * Nr))
      have hp_box_nn : 0 ≤ p_box := by positivity
      have hq_ge1 : 1 ≤ Fintype.card (F snr) := Fintype.card_pos
      have hq_sub1_cast : ((Fintype.card (F snr) - 1 : ℕ) : ℝ) =
          (Fintype.card (F snr) : ℝ) - 1 := by
        rw [Nat.cast_sub hq_ge1, Nat.cast_one]
      have hq_sub1_ge : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (r / τ) * snr ^ (r / τ) ≤
          ((Fintype.card (F snr) - 1 : ℕ) : ℝ) := by
        rw [hq_sub1_cast]
        have hrpow_ge := Real.rpow_le_rpow (by positivity)
          (show (1 / 2 : ℝ) * snr ≤ 1 + halfSnr snr by rw [halfSnr_def]; linarith) hexp_nn
        rw [Real.mul_rpow (by norm_num) hsnr.le] at hrpow_ge
        have hq_ge2 : (2 : ℝ) ≤ Fintype.card (F snr) := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
        linarith
      have hq_le_snr : ((Fintype.card (F snr) - 1 : ℕ) : ℝ) ≤ Cq * snr ^ (r / τ) := by
        rw [hq_sub1_cast]
        have h1 : (Fintype.card (F snr) : ℝ) ≤ Cq * snr ^ (r / τ) := hhi.trans <|
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by rw [halfSnr_def]; linarith)
              (by rw [halfSnr_def]; linarith) hexp_nn) hCq_pos.le
        linarith
      have hden_le : 1 + ((Fintype.card (F snr) - 1 : ℕ) : ℝ) * p_box ≤ 1 + Cq * C_box := by
        have hprod_le : ((Fintype.card (F snr) - 1 : ℕ) : ℝ) * p_box ≤ Cq * C_box := by
          calc ((Fintype.card (F snr) - 1 : ℕ) : ℝ) * p_box
              ≤ (Cq * snr ^ (r / τ)) * (C_box * snr ^ (-((D : ℝ) * Nr))) :=
                mul_le_mul hq_le_snr le_rfl hp_box_nn (by positivity)
            _ = (Cq * C_box) * snr ^ (-d) := by
                have hs : snr ^ (r / τ) * snr ^ (-((D : ℝ) * Nr)) = snr ^ (-d) := by
                  rw [← Real.rpow_add hsnr]; congr 1; simp only [d]; ring
                calc (Cq * snr ^ (r / τ)) * (C_box * snr ^ (-((D : ℝ) * Nr)))
                    = (Cq * C_box) * (snr ^ (r / τ) * snr ^ (-((D : ℝ) * Nr))) := by ring
                  _ = (Cq * C_box) * snr ^ (-d) := by rw [hs]
            _ ≤ (Cq * C_box) * 1 := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact Real.rpow_le_one_of_one_le_of_nonpos hsnr1 (by linarith)
            _ = Cq * C_box := mul_one _
        linarith
      have hnum_ge : ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (r / τ) * C_box) * snr ^ (-d) ≤
          ((Fintype.card (F snr) - 1 : ℕ) : ℝ) * p_box := by
        have hs : snr ^ (-d) = snr ^ (r / τ) * snr ^ (-((D : ℝ) * Nr)) := by
          rw [← Real.rpow_add hsnr]; congr 1; simp only [d]; ring
        calc ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (r / τ) * C_box) * snr ^ (-d)
            = ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (r / τ) * snr ^ (r / τ)) * p_box := by
              rw [hs]; simp only [p_box]; ring
          _ ≤ ((Fintype.card (F snr) - 1 : ℕ) : ℝ) * p_box :=
              mul_le_mul_of_nonneg_right hq_sub1_ge hp_box_nn
      have hfrac_ge :
          (((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (r / τ) * C_box) / (1 + Cq * C_box)) * snr ^ (-d) ≤
            ((Fintype.card (F snr) - 1 : ℕ) : ℝ) * p_box /
              (1 + ((Fintype.card (F snr) - 1 : ℕ) : ℝ) * p_box) := by
        calc (((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (r / τ) * C_box) / (1 + Cq * C_box)) * snr ^ (-d)
            = (((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (r / τ) * C_box) * snr ^ (-d)) /
                (1 + Cq * C_box) := by ring
          _ ≤ (((Fintype.card (F snr) - 1 : ℕ) : ℝ) * p_box) / (1 + Cq * C_box) :=
              div_le_div_of_nonneg_right hnum_ge (by positivity)
          _ ≤ ((Fintype.card (F snr) - 1 : ℕ) : ℝ) * p_box /
                (1 + ((Fintype.card (F snr) - 1 : ℕ) : ℝ) * p_box) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      calc C₁ * snr ^ (-d)
          = gaussianQ (1 / 2) * c₀ ^ (n * D) *
              ((((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (r / τ) * C_box) / (1 + Cq * C_box)) *
                snr ^ (-d)) := by simp only [C₁]; ring
        _ ≤ gaussianQ (1 / 2) * c₀ ^ (n * D) *
              (((Fintype.card (F snr) - 1 : ℕ) : ℝ) * p_box /
                (1 + ((Fintype.card (F snr) - 1 : ℕ) : ℝ) * p_box)) :=
            mul_le_mul_of_nonneg_left hfrac_ge (mul_nonneg (gaussianQ_nonneg _) (by positivity))
        _ ≤ codedEnsembleMLWordError (Δ snr) (g snr) (realDim Nr) ⟨snr, hsnr.le⟩ u := hprob_ge
    · refine (hml_u hsnr u hu).trans ?_
      have hq_nr : (Fintype.card (F snr) : ℝ) ≤ (1 + halfSnr snr) ^ Nr := by
        calc (Fintype.card (F snr) : ℝ)
            ≤ Cq * (1 + halfSnr snr) ^ (r / τ) := hhi
          _ ≤ (1 + halfSnr snr) ^ ((Nr : ℝ) - r / τ) * (1 + halfSnr snr) ^ (r / τ) :=
              mul_le_mul_of_nonneg_right hCq_le (Real.rpow_nonneg hc1.le _)
          _ = (1 + halfSnr snr) ^ Nr := by
              rw [← Real.rpow_add hc1, sub_add_cancel, Real.rpow_natCast]
      have hcard_ub := codedWordErrorBound_realDim_le_mul_card hmds_s hNr hc hq_nr
      rw [hdist_eq] at hcard_ub
      have hmid :
          ((2 : ℝ) ^ N / Real.sqrt (2 * Real.pi * Nr)) * (Fintype.card (F snr) : ℝ) *
            (1 + halfSnr snr) ^ (-((D : ℝ) * Nr)) ≤
            ((2 : ℝ) ^ N / Real.sqrt (2 * Real.pi * Nr) * Cq) * (1 + halfSnr snr) ^ (-d) := by
        calc ((2 : ℝ) ^ N / Real.sqrt (2 * Real.pi * Nr)) * (Fintype.card (F snr) : ℝ) *
              (1 + halfSnr snr) ^ (-((D : ℝ) * Nr))
            ≤ ((2 : ℝ) ^ N / Real.sqrt (2 * Real.pi * Nr)) *
                (Cq * (1 + halfSnr snr) ^ (r / τ)) * (1 + halfSnr snr) ^ (-((D : ℝ) * Nr)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hhi (by positivity)) (Real.rpow_nonneg hc1.le _)
          _ = ((2 : ℝ) ^ N / Real.sqrt (2 * Real.pi * Nr) * Cq) *
                ((1 + halfSnr snr) ^ (r / τ) * (1 + halfSnr snr) ^ (-((D : ℝ) * Nr))) := by ring
          _ = ((2 : ℝ) ^ N / Real.sqrt (2 * Real.pi * Nr) * Cq) *
                (1 + halfSnr snr) ^ (-d) := by
              rw [← Real.rpow_add hc1]; congr 2; simp only [d]; ring
      refine hcard_ub.trans (hmid.trans ?_)
      simp only [C₂]
      rw [mul_assoc ((2 : ℝ) ^ N / Real.sqrt (2 * Real.pi * Nr) * Cq)]
      exact mul_le_mul_of_nonneg_left
        (rpow_neg_le_two_pow_mul_snr hsnr hd_pos.le) (by positivity)
  refine ⟨M, g, hM_ge, ⟨C₁, C₂, hC₁_pos, hC₂_pos, hbound_ev⟩, fun u hu_ev ↦ ?_⟩
  refine (achievesDMT_def _ _ _ _).mpr ⟨(achievesDMT_def _ _ _ _).mp hdmt_ub |>.1, ?_⟩
  refine achievesDiversityGain_of_sandwich (C₁ := C₁) (C₂ := C₂) hC₁_pos ?_
  filter_upwards [hbound_ev, hu_ev, eventually_gt_atTop (0 : ℝ)] with snr hbev hu_s hsnr
  have hpair := hbev hsnr (u snr) hu_s
  have hnn : Real.toNNReal snr = ⟨snr, hsnr.le⟩ := Real.toNNReal_of_nonneg hsnr.le
  simpa only [hnn] using hpair

/-- **Corollary (Prime-Field Reed–Solomon MBM Achieves Exact Ensemble ML DMT)**:
for any $N_r \ge 1$, $1 \le K \le N$, and $r \ge 0$ with $r / (K / N) < N_r$, Bertrand's postulate
yields primes $p(\mathsf{snr}) \ge \max(2, N)$ and $(N, K, N - K + 1)$ Reed–Solomon codes over
$\mathbb{F}_{p(\mathsf{snr})}$ with disjoint-subset MBM encoders achieving the exact two-sided DMT
pair $(r, (N - K + 1) N_r - r / (K / N))$ on the actual ensemble ML word error probability
`codedEnsembleMLWordError` for every eventually-valid codeword family `u`. -/
theorem exists_reedSolomon_codedMBM_ml_achievesDMT
    {Nr N K : ℕ} (hNr : 1 ≤ Nr) (hK : 1 ≤ K) (hKN : K ≤ N)
    {r : ℝ} (hr0 : 0 ≤ r) (hr_lt : r / ((K : ℝ) / (N : ℝ)) < Nr) :
    ∃ (p : ℝ → ℕ) (hp : ∀ snr : ℝ, Nat.Prime (p snr)) (M : ℝ → ℕ)
      (α : ∀ snr : ℝ, Fin N → ZMod (p snr))
      (g : ∀ snr : ℝ, DisjointMBMEncoder (ZMod (p snr)) N (M snr)),
      let _ : ∀ snr : ℝ, Fact (Nat.Prime (p snr)) := fun snr ↦ ⟨hp snr⟩
      (∀ snr : ℝ, N ≤ p snr ∧ Function.Injective (α snr) ∧ N * p snr ≤ M snr ∧
        TauCeti.IsMDS (TauCeti.reedSolomonCode (α snr) K) ∧
        Module.finrank (ZMod (p snr)) (TauCeti.reedSolomonCode (α snr) K) = K ∧
        (TauCeti.reedSolomonCode (α snr) K : Set (Fin N → ZMod (p snr))).hammingMinDist =
          N - K + 1) ∧
      (∀ u : ∀ snr : ℝ, Fin N → ZMod (p snr),
        (∀ᶠ snr in atTop, u snr ∈ TauCeti.reedSolomonCode (α snr) K) →
        AchievesDMT
          (fun snr : ℝ ↦ ((K : ℝ) / (N : ℝ)) * Real.log (p snr : ℝ))
          (fun snr : ℝ ↦
            codedEnsembleMLWordError (TauCeti.reedSolomonCode (α snr) K) (g snr) (realDim Nr)
              (Real.toNNReal snr) (u snr))
          r (((N - K + 1 : ℕ) : ℝ) * Nr - r / ((K : ℝ) / (N : ℝ)))) := by
  have hN : 1 ≤ N := le_trans hK hKN
  have hD : 1 ≤ N - K + 1 := by omega
  have hKD : K + (N - K + 1) = N + 1 := by omega
  set τ : ℝ := (K : ℝ) / (N : ℝ)
  have hτ : 0 < τ := div_pos (Nat.cast_pos.mpr hK) (Nat.cast_pos.mpr hN)
  have hprime_choice : ∃ (p : ℝ → ℕ) (hp : ∀ snr : ℝ, Nat.Prime (p snr)),
      (∀ snr : ℝ, N ≤ p snr) ∧
      (∀ᶠ snr in atTop, (1 / 2 : ℝ) * (1 + halfSnr snr) ^ (r / τ) ≤ (p snr : ℝ)) ∧
      (∃ Cq : ℝ, ∀ᶠ snr in atTop, (p snr : ℝ) ≤ Cq * (1 + halfSnr snr) ^ (r / τ)) := by
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · obtain ⟨p₀, hp₀_ge, hp₀_prime⟩ := Nat.exists_infinite_primes (max 2 N)
      have hp₀_2 : 2 ≤ p₀ := le_trans (le_max_left 2 N) hp₀_ge
      have hp₀_N : N ≤ p₀ := le_trans (le_max_right 2 N) hp₀_ge
      refine ⟨fun _ ↦ p₀, fun _ ↦ hp₀_prime, fun _ ↦ hp₀_N, ?_, (p₀ : ℝ), ?_⟩
      · filter_upwards with snr
        have hp₀_real : (2 : ℝ) ≤ p₀ := Nat.ofNat_le_cast.mpr hp₀_2
        rw [zero_div, Real.rpow_zero, mul_one]; linarith
      · filter_upwards with snr; rw [zero_div, Real.rpow_zero, mul_one]
    · have hexp_pos : 0 < r / τ := div_pos hr_pos hτ
      let target : ℝ → ℕ := fun snr ↦ max (max 1 N) ⌊(1 + halfSnr snr) ^ (r / τ) / 2⌋₊
      choose p hp hp_gt hp_le using fun snr : ℝ ↦ Nat.exists_prime_lt_and_le_two_mul (target snr)
        (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le zero_lt_one
          (le_trans (le_max_left 1 N) (le_max_left (max 1 N) _))))
      have hp_N : ∀ snr : ℝ, N ≤ p snr := fun snr ↦
        (le_trans (le_max_right 1 N) (le_max_left (max 1 N) _)).trans (hp_gt snr).le
      refine ⟨p, hp, hp_N, ?_, 1, ?_⟩
      · filter_upwards [eventually_ge_atTop (2 : ℝ)] with snr _
        set X : ℝ := (1 + halfSnr snr) ^ (r / τ)
        have hgt_real : (target snr : ℝ) + 1 ≤ p snr := by
          exact_mod_cast Nat.succ_le_of_lt (hp_gt snr)
        by_cases hX2 : X / 2 < 1
        · have : (1 : ℝ) ≤ target snr := Nat.one_le_cast.mpr
            (le_trans (le_max_left 1 N) (le_max_left (max 1 N) _))
          linarith
        · push Not at hX2
          have : X / 2 - 1 < (⌊X / 2⌋₊ : ℝ) := Nat.sub_one_lt_floor _
          have : (⌊X / 2⌋₊ : ℝ) ≤ target snr := Nat.cast_le.mpr (le_max_right (max 1 N) _)
          linarith
      · have htend_X : Tendsto (fun snr : ℝ ↦ (1 + halfSnr snr) ^ (r / τ)) atTop atTop := by
          rw [show (fun snr : ℝ ↦ (1 + halfSnr snr) ^ (r / τ)) =
              fun snr : ℝ ↦ (1 + snr / 2) ^ (r / τ) by ext snr; rw [halfSnr_def]]
          exact (tendsto_rpow_atTop hexp_pos).comp
            (tendsto_atTop_add_const_left atTop 1 ((tendsto_id (α := ℝ)).atTop_div_const two_pos))
        filter_upwards [htend_X.eventually (eventually_ge_atTop (2 * (max 1 N : ℝ)))]
          with snr hX2_ge
        set X : ℝ := (1 + halfSnr snr) ^ (r / τ)
        have hmax_le : ((max 1 N : ℕ) : ℝ) ≤ X / 2 := by rw [Nat.cast_max, Nat.cast_one]; linarith
        have hX2_nn : 0 ≤ X / 2 := le_trans (Nat.cast_nonneg _) hmax_le
        have ht_eq : target snr = ⌊X / 2⌋₊ :=
          max_eq_right ((Nat.le_floor_iff hX2_nn).mpr hmax_le)
        have hle_real : (p snr : ℝ) ≤ 2 * (target snr : ℝ) := by exact_mod_cast hp_le snr
        have hfl : (⌊X / 2⌋₊ : ℝ) ≤ X / 2 := Nat.floor_le hX2_nn
        rw [ht_eq] at hle_real; linarith
  obtain ⟨p, hp, hp_N, hq_lo, Cq, hq_hi⟩ := hprime_choice
  let _ : ∀ snr : ℝ, Fact (Nat.Prime (p snr)) := fun snr ↦ ⟨hp snr⟩
  let _ : ∀ snr : ℝ, NeZero (p snr) := fun snr ↦ ⟨(hp snr).ne_zero⟩
  let α : ∀ snr : ℝ, Fin N → ZMod (p snr) := fun snr i ↦ (i.1 : ZMod (p snr))
  have hα_inj : ∀ snr : ℝ, Function.Injective (α snr) := fun snr i₁ i₂ heq ↦ by
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i₁.2 (hp_N snr)),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le i₂.2 (hp_N snr))] at hval
    exact Fin.ext hval
  let Δ : ∀ snr : ℝ, TauCeti.LinearCode (ZMod (p snr)) (Fin N) :=
    fun snr ↦ TauCeti.reedSolomonCode (α snr) K
  have hMDS_all : ∀ snr : ℝ, TauCeti.IsMDS (Δ snr) := fun snr ↦
    TauCeti.isMDS_reedSolomonCode (hα_inj snr) hK (by simpa using hKN)
  have hdim_all : ∀ snr : ℝ, Module.finrank (ZMod (p snr)) (Δ snr) = K := fun snr ↦
    TauCeti.finrank_reedSolomonCode (hα_inj snr) (by simpa using hKN)
  have hdist_all : ∀ snr : ℝ, (Δ snr : Set (Fin N → ZMod (p snr))).hammingMinDist = N - K + 1 :=
    fun snr ↦ by
      simpa using TauCeti.hammingMinDist_reedSolomonCode (hα_inj snr) hK (by simpa using hKN)
  have hmain := codedMBM_ml_achievesDMT_of_mds_family hNr hN hK hD hKD Δ
    (Eventually.of_forall hMDS_all) (Eventually.of_forall hdim_all) hr0 hr_lt
    (hq_lo.mono fun snr h ↦ by simpa [ZMod.card] using h)
    ⟨Cq, hq_hi.mono fun snr h ↦ by simpa [ZMod.card] using h⟩
  obtain ⟨M, g, hM_ge, _, hdmt_ml⟩ := hmain
  refine ⟨p, hp, M, α, g,
    fun snr ↦ ⟨hp_N snr, hα_inj snr, by simpa [ZMod.card] using hM_ge snr,
      hMDS_all snr, hdim_all snr, hdist_all snr⟩,
    fun u hu ↦ ?_⟩
  simpa [ZMod.card] using hdmt_ml u hu

/-- **Corollary (Prime-Field Repetition-Code MBM Achieves Exact Ensemble ML DMT)**:
for every $N_r \ge 1$, $N \ge 1$, and $r \ge 0$ with $r / (1 / N) < N_r$, Bertrand's postulate
yields primes $p(\mathsf{snr})$ such that $(N, 1, N)$ repetition codes over
$\mathbb{F}_{p(\mathsf{snr})}$ with disjoint-subset MBM encoders over
$M(\mathsf{snr}) \ge N p(\mathsf{snr})$ points achieve the exact two-sided DMT pair
$(r, N \cdot N_r - r / (1 / N))$ on the actual ensemble ML word error probability
`codedEnsembleMLWordError` for every eventually-valid codeword family `u`. -/
theorem exists_primeField_repetition_codedMBM_ml_achievesDMT
    {Nr N : ℕ} (hNr : 1 ≤ Nr) (hN : 1 ≤ N)
    {r : ℝ} (hr0 : 0 ≤ r) (hr_lt : r / ((1 : ℝ) / N) < Nr) :
    ∃ (p : ℝ → ℕ) (M : ℝ → ℕ) (g : ∀ snr : ℝ, DisjointMBMEncoder (ZMod (p snr)) N (M snr)),
      (∀ snr : ℝ, Nat.Prime (p snr) ∧ N * p snr ≤ M snr) ∧
      (∀ u : ∀ snr : ℝ, Fin N → ZMod (p snr),
        (∀ᶠ snr in atTop, u snr ∈ TauCeti.repetitionCode (ZMod (p snr)) (Fin N)) →
        AchievesDMT
          (fun snr : ℝ ↦ ((1 : ℝ) / N) * Real.log (p snr : ℝ))
          (fun snr : ℝ ↦
            codedEnsembleMLWordError (TauCeti.repetitionCode (ZMod (p snr)) (Fin N)) (g snr)
              (realDim Nr) (Real.toNNReal snr) (u snr))
          r ((N : ℝ) * Nr - r / ((1 : ℝ) / N))) := by
  have hne_fin : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  set τ : ℝ := (1 : ℝ) / N; have hτ : 0 < τ := div_pos zero_lt_one (Nat.cast_pos.mpr hN)
  have hchoice : ∃ (p : ℝ → ℕ) (hp : ∀ snr : ℝ, Nat.Prime (p snr)),
      (∀ᶠ snr in atTop, (1 / 2 : ℝ) * (1 + halfSnr snr) ^ (r / τ) ≤ (p snr : ℝ)) ∧
      (∃ Cq : ℝ, ∀ᶠ snr in atTop, (p snr : ℝ) ≤ Cq * (1 + halfSnr snr) ^ (r / τ)) := by
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · refine ⟨fun _ ↦ 2, fun _ ↦ Nat.prime_two, ?_, 2, ?_⟩
      · filter_upwards with snr; rw [zero_div, Real.rpow_zero, mul_one]; norm_num
      · filter_upwards with snr; rw [zero_div, Real.rpow_zero, mul_one]; norm_num
    · have hexp_pos : 0 < r / τ := div_pos hr_pos hτ
      let target : ℝ → ℕ := fun snr ↦ max 1 ⌊(1 + halfSnr snr) ^ (r / τ) / 2⌋₊
      choose p hp hp_gt hp_le using fun snr : ℝ ↦ Nat.exists_prime_lt_and_le_two_mul (target snr)
        (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)))
      refine ⟨p, hp, ?_, 1, ?_⟩
      · filter_upwards [eventually_ge_atTop (2 : ℝ)] with snr _
        set X : ℝ := (1 + halfSnr snr) ^ (r / τ)
        have hgt_real : (target snr : ℝ) + 1 ≤ p snr := by
          exact_mod_cast Nat.succ_le_of_lt (hp_gt snr)
        by_cases hX2 : X / 2 < 1
        · have : (1 : ℝ) ≤ target snr := Nat.one_le_cast.mpr (le_max_left 1 _); linarith
        · push Not at hX2
          have : X / 2 - 1 < (⌊X / 2⌋₊ : ℝ) := Nat.sub_one_lt_floor _
          have : (⌊X / 2⌋₊ : ℝ) ≤ target snr := Nat.cast_le.mpr (le_max_right 1 _); linarith
      · have htend_X : Tendsto (fun snr : ℝ ↦ (1 + halfSnr snr) ^ (r / τ)) atTop atTop := by
          rw [show (fun snr : ℝ ↦ (1 + halfSnr snr) ^ (r / τ)) =
              fun snr : ℝ ↦ (1 + snr / 2) ^ (r / τ) by ext snr; rw [halfSnr_def]]
          exact (tendsto_rpow_atTop hexp_pos).comp
            (tendsto_atTop_add_const_left atTop 1 ((tendsto_id (α := ℝ)).atTop_div_const two_pos))
        filter_upwards [htend_X.eventually (eventually_ge_atTop (2 : ℝ))] with snr hX2_ge
        set X : ℝ := (1 + halfSnr snr) ^ (r / τ)
        have ht_eq : target snr = ⌊X / 2⌋₊ :=
          max_eq_right ((Nat.le_floor_iff (by linarith)).mpr (by linarith))
        have hle_real : (p snr : ℝ) ≤ 2 * (target snr : ℝ) := by exact_mod_cast hp_le snr
        have hfl : (⌊X / 2⌋₊ : ℝ) ≤ X / 2 := Nat.floor_le (by linarith)
        rw [ht_eq] at hle_real; linarith
  obtain ⟨p, hp, hq_lo, Cq, hq_hi⟩ := hchoice
  let _ : ∀ snr : ℝ, Fact (Nat.Prime (p snr)) := fun snr ↦ ⟨hp snr⟩
  let _ : ∀ snr : ℝ, NeZero (p snr) := fun snr ↦ ⟨(hp snr).ne_zero⟩
  have hmain := codedMBM_ml_achievesDMT_of_mds_family (Nr := Nr) (N := N) (K := 1) (D := N)
    hNr hN le_rfl hN (by omega)
    (fun snr ↦ TauCeti.repetitionCode (ZMod (p snr)) (Fin N))
    (Eventually.of_forall fun _ ↦ TauCeti.isMDS_repetitionCode)
    (Eventually.of_forall fun _ ↦ TauCeti.finrank_repetitionCode)
    hr0 (by rw [Nat.cast_one]; exact hr_lt)
    (hq_lo.mono fun snr h ↦ by rw [Nat.cast_one, ZMod.card]; exact h)
    ⟨Cq, hq_hi.mono fun snr h ↦ by rw [Nat.cast_one, ZMod.card]; exact h⟩
  obtain ⟨M, g, hM_ge, _, hdmt_ml⟩ := hmain
  refine ⟨p, M, g, fun snr ↦ ⟨hp snr, by simpa [ZMod.card] using hM_ge snr⟩, fun u hu ↦ ?_⟩
  have hres := hdmt_ml u hu
  rw [Nat.cast_one] at hres
  simpa only [ZMod.card] using hres

end Papers.arxiv_2202_02882

end
