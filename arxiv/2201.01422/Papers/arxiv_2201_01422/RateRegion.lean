module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Hongwen Yang,
   "On the Performance of Uplink ISAC Systems", arXiv:2201.01422 (v2),
   https://arxiv.org/abs/2201.01422. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
public import Papers.arxiv_2201_01422.QoSInvariance
public import Mathlib.Analysis.Convex.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Communication–Sensing Rate Regions, Power Tradeoff, and Concrete System Benchmark

Formalization in Lean 4 under standard Lean axioms of the uplink ISAC and baseline FDSAC
communication–sensing rate regions, strict sensing-rate dominance of ISAC over FDSAC at equal
positive communication rates, asymptotic ISAC rate floors (`M < L`) and decay (`M = L`), the
communication–sensing power-allocation tradeoff, and joint hypothesis satisfiability on the concrete
multi-antenna NOMA benchmark system from Ouyang, Liu, and Yang, "On the Performance of Uplink ISAC
Systems" (`arXiv:2201.01422v2`), building on `Papers.arxiv-2201.01422.QoSInvariance`.

## Main declarations
- **Rate regions & ISAC vs. FDSAC comparison**: `isacAvgErgodicCommRate`, `isacRateRegion`,
  `fdsacRateRegion`, `convex_isacRateRegion`, `isacRateRegion_eq_of_achieves_maxSensingRate`,
  `isacRateRegion_canonicalOptimal_eq`, `zero_comm_sensingRateDet_mem_isacRateRegion`,
  `zero_comm_maxSensing_mem_isacRateRegion`, `zero_comm_maxSensing_mem_fdsacRateRegion`,
  `isacAvgErgodicCommRate_zero_eq_fdsac_one`, `isacAvgErgodicCommRate_le_fdsac_one`,
  `isacAvgErgodicCommRate_canonicalOptimal_lt_fdsac_one`,
  `isac_sensingRate_gt_fdsac_of_pos_commRate`,
  `isac_sensingRate_gt_fdsac_of_pos_commRate_canonicalOptimal`,
  `extra_slots_lb_isacAvgErgodicCommRate_canonicalOptimal`,
  `tendsto_isacAvgErgodicCommRate_canonicalOptimal_zero_of_eq`.
- **Communication–sensing power tradeoff**: `isacAvgErgodicCommRate_canonicalOptimal_antitone_ps`,
  `comm_sensing_power_tradeoff`.
- **Concrete multi-user MIMO benchmark**: `section6Eigenvalues`, `section6CorrMatrix`,
  `section6CorrMatrix_posDef`, `section6CorrMatrix_sortedEigenvalues`,
  `section6System_joint_satisfiability`.

## Source correspondence
- Section V, eqs. (15)–(16), Abstract, Section VI (Figures 4(a)–4(b)), and Section VII:
  `isacRateRegion`, `isacRateRegion_eq_of_achieves_maxSensingRate`, `fdsacRateRegion`,
  `isac_sensingRate_gt_fdsac_of_pos_commRate`, `comm_sensing_power_tradeoff`, and
  `section6System_joint_satisfiability`.

## Formalization notes
Eq. (16) omits the expectation overbar on `\bar{\mathcal{R}}_{c,f}^\alpha` in display while
Section V's prose specifies the average ergodic sum communication rate; modeled directly using
`fdsacErgodicCommRate`).
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ComplexOrder ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2201_01422

/-! ### 1. Communication–Sensing Rate Regions and ISAC Dominance over FDSAC -/

section RateRegions

/-- Frame-averaged uplink ergodic sum communication rate `L⁻¹ ∑_{i=1}^L R̄_i` of the ISAC system. -/
def isacAvgErgodicCommRate (N : ℕ) {M L K : ℕ} (α α' : Fin K → ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) : ℝ :=
  (L : ℝ)⁻¹ * ∑ i : Fin L, ergodicSumRate N α α' R_T S pc i

/-- Definitional unfolding of `isacAvgErgodicCommRate`. -/
theorem isacAvgErgodicCommRate_def (N : ℕ) {M L K : ℕ} (α α' : Fin K → ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) :
    isacAvgErgodicCommRate N α α' R_T S pc =
      (L : ℝ)⁻¹ * ∑ i : Fin L, ergodicSumRate N α α' R_T S pc i := by rfl

/-- Nonnegativity of `isacAvgErgodicCommRate` for nonnegative power and SNR parameters. -/
theorem isacAvgErgodicCommRate_nonneg {N M L K : ℕ} (α α' : Fin K → ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ) {pc : ℝ}
    (hα : ∀ k, 0 ≤ α k) (hα' : ∀ k, 0 ≤ α' k) (hpc : 0 ≤ pc) :
    0 ≤ isacAvgErgodicCommRate N α α' R_T S pc := by
  rw [isacAvgErgodicCommRate_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L))
    (Finset.sum_nonneg fun i _ ↦ by
      rw [ergodicSumRate_def]
      exact Finset.sum_nonneg fun k _ ↦
        ergodicRateGroup_nonneg α α' R_T S pc k i (hα k) (hα' k) hpc)

/-- Achievable communication–sensing rate region of the uplink ISAC system under radar waveform
`S`: `{(R^c, R^s) | 0 ≤ R^c ≤ L⁻¹ ∑_i R̄_i(S) ∧ 0 ≤ R^s ≤ sensingRateDet R_T S N L}`. -/
def isacRateRegion (N : ℕ) {M L K : ℕ} (α α' : Fin K → ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) :
    Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ isacAvgErgodicCommRate N α α' R_T S pc ∧
    0 ≤ p.2 ∧ p.2 ≤ sensingRateDet R_T S N L}

/-- Definitional unfolding of `isacRateRegion`. -/
theorem isacRateRegion_def (N : ℕ) {M L K : ℕ} (α α' : Fin K → ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) :
    isacRateRegion N α α' R_T S pc =
      {p | 0 ≤ p.1 ∧ p.1 ≤ isacAvgErgodicCommRate N α α' R_T S pc ∧
        0 ≤ p.2 ∧ p.2 ≤ sensingRateDet R_T S N L} := by rfl

/-- Membership characterization for `isacRateRegion`. -/
@[simp]
theorem mem_isacRateRegion_iff {N M L K : ℕ} {α α' : Fin K → ℝ}
    {R_T : Matrix (Fin M) (Fin M) ℂ} {S : Matrix (Fin M) (Fin L) ℂ} {pc : ℝ} {p : ℝ × ℝ} :
    p ∈ isacRateRegion N α α' R_T S pc ↔
      0 ≤ p.1 ∧ p.1 ≤ isacAvgErgodicCommRate N α α' R_T S pc ∧
        0 ≤ p.2 ∧ p.2 ≤ sensingRateDet R_T S N L := by rfl

/-- Convexity of the rectangular ISAC communication–sensing rate region in `ℝ × ℝ`. -/
theorem convex_isacRateRegion (N : ℕ) {M L K : ℕ} (α α' : Fin K → ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) :
    Convex ℝ (isacRateRegion N α α' R_T S pc) := by
  have heq : isacRateRegion N α α' R_T S pc =
      Icc 0 (isacAvgErgodicCommRate N α α' R_T S pc) ×ˢ Icc 0 (sensingRateDet R_T S N L) := by
    ext ⟨rc, rs⟩
    simp only [mem_isacRateRegion_iff, Set.mem_prod, Set.mem_Icc]
    tauto
  rw [heq]
  exact (convex_Icc _ _).prod (convex_Icc _ _)

/-- Whenever `S` achieves the maximal sensing rate `maxSensingRate R_T ps N L`, `isacRateRegion`
reduces to the eq. (15) rectangle bounded by `maxSensingRate R_T ps N L`. -/
theorem isacRateRegion_eq_of_achieves_maxSensingRate {N M L K : ℕ} (α α' : Fin K → ℝ)
    {R_T : Matrix (Fin M) (Fin M) ℂ} {S : Matrix (Fin M) (Fin L) ℂ} {pc ps : ℝ}
    (hS : sensingRateDet R_T S N L = maxSensingRate R_T ps N L) :
    isacRateRegion N α α' R_T S pc =
      {p | 0 ≤ p.1 ∧ p.1 ≤ isacAvgErgodicCommRate N α α' R_T S pc ∧
        0 ≤ p.2 ∧ p.2 ≤ maxSensingRate R_T ps N L} := by
  simp only [isacRateRegion_def, hS]

/-- Under `canonicalOptimalWaveform`, `isacRateRegion` coincides with eq. (15). -/
theorem isacRateRegion_canonicalOptimal_eq {N M L K : ℕ} (hM : 0 < M) (hML : M ≤ L)
    (hN : 0 < N) (α α' : Fin K → ℝ) {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef)
    (pc : ℝ) {ps : ℝ} (hps : 0 ≤ ps) :
    isacRateRegion N α α' R_T (canonicalOptimalWaveform hML hRT ps) pc =
      {p | 0 ≤ p.1 ∧
        p.1 ≤ isacAvgErgodicCommRate N α α' R_T (canonicalOptimalWaveform hML hRT ps) pc ∧
        0 ≤ p.2 ∧ p.2 ≤ maxSensingRate R_T ps N L} :=
  isacRateRegion_eq_of_achieves_maxSensingRate α α'
    ((achieves_maxSensingRate_iff hM hML hN hRT hps
      (trace_canonicalOptimalWaveform_mul_conjTranspose hM hML hRT hps).le).mpr
      (canonicalOptimalWaveform_mul_conjTranspose hML hRT ps))

/-- Achievable communication–sensing rate region of the frequency-division sensing and
communications (FDSAC) baseline as bandwidth fraction `bwFrac` varies over `[0, 1]`. -/
def fdsacRateRegion (N M L K : ℕ) (α α' : Fin K → ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (pc ps : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ bwFrac ∈ Icc (0 : ℝ) 1,
    0 ≤ p.1 ∧ p.1 ≤ fdsacErgodicCommRate N M L K α α' pc bwFrac ∧
    0 ≤ p.2 ∧ p.2 ≤ fdsacMaxSensingRate R_T ps bwFrac N L}

/-- Definitional unfolding of `fdsacRateRegion`. -/
theorem fdsacRateRegion_def (N M L K : ℕ) (α α' : Fin K → ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (pc ps : ℝ) :
    fdsacRateRegion N M L K α α' R_T pc ps =
      {p | ∃ bwFrac ∈ Icc (0 : ℝ) 1,
        0 ≤ p.1 ∧ p.1 ≤ fdsacErgodicCommRate N M L K α α' pc bwFrac ∧
        0 ≤ p.2 ∧ p.2 ≤ fdsacMaxSensingRate R_T ps bwFrac N L} := by rfl

/-- Membership characterization for `fdsacRateRegion`. -/
@[simp]
theorem mem_fdsacRateRegion_iff {N M L K : ℕ} {α α' : Fin K → ℝ}
    {R_T : Matrix (Fin M) (Fin M) ℂ} {pc ps : ℝ} {p : ℝ × ℝ} :
    p ∈ fdsacRateRegion N M L K α α' R_T pc ps ↔
      ∃ bwFrac ∈ Icc (0 : ℝ) 1,
        0 ≤ p.1 ∧ p.1 ≤ fdsacErgodicCommRate N M L K α α' pc bwFrac ∧
        0 ≤ p.2 ∧ p.2 ≤ fdsacMaxSensingRate R_T ps bwFrac N L := by rfl

/-- Zero-communication sensing corner `(0, sensingRateDet R_T S N L)` belongs to
`isacRateRegion`. -/
theorem zero_comm_sensingRateDet_mem_isacRateRegion {N M L K : ℕ} (α α' : Fin K → ℝ)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosSemidef) (S : Matrix (Fin M) (Fin L) ℂ)
    {pc : ℝ} (hα : ∀ k, 0 ≤ α k) (hα' : ∀ k, 0 ≤ α' k) (hpc : 0 ≤ pc) :
    (0, sensingRateDet R_T S N L) ∈ isacRateRegion N α α' R_T S pc :=
  ⟨le_rfl, isacAvgErgodicCommRate_nonneg α α' R_T S hα hα' hpc,
    sensingRateDet_nonneg hRT S N L, le_rfl⟩

/-- Zero-communication pure-sensing corner `(0, R_s)` belongs to `isacRateRegion` whenever `S`
achieves `maxSensingRate R_T ps N L`. -/
theorem zero_comm_maxSensing_mem_isacRateRegion {N M L K : ℕ} (α α' : Fin K → ℝ)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) (S : Matrix (Fin M) (Fin L) ℂ)
    {pc ps : ℝ} (hS_opt : sensingRateDet R_T S N L = maxSensingRate R_T ps N L)
    (hα : ∀ k, 0 ≤ α k) (hα' : ∀ k, 0 ≤ α' k) (hpc : 0 ≤ pc) :
    (0, maxSensingRate R_T ps N L) ∈ isacRateRegion N α α' R_T S pc := by
  rw [← hS_opt]
  exact zero_comm_sensingRateDet_mem_isacRateRegion α α' hRT.posSemidef S hα hα' hpc

/-- Zero-communication pure-sensing corner `(0, R_s)` also belongs to `fdsacRateRegion`
(achieved at `bwFrac = 0`). -/
theorem zero_comm_maxSensing_mem_fdsacRateRegion {N M L K : ℕ} (hM : 0 < M) (hML : M ≤ L)
    (hN : 0 < N) (α α' : Fin K → ℝ) {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef)
    (pc : ℝ) {ps : ℝ} (hps : 0 ≤ ps) :
    (0, maxSensingRate R_T ps N L) ∈ fdsacRateRegion N M L K α α' R_T pc ps := by
  have hrs_nn : 0 ≤ maxSensingRate R_T ps N L := by
    rcases eq_or_lt_of_le hps with rfl | hps_pos
    · rw [maxSensingRate_zero hM hML hN hRT]
    · rw [← maxSensingRate_zero hM hML hN hRT]
      exact (maxSensingRate_strictMono_ps hM hML hN hRT le_rfl hps_pos).le
  exact ⟨0, ⟨le_rfl, zero_le_one⟩, le_rfl,
    (fdsacErgodicCommRate_zero N M L K α α' pc).symm.le, hrs_nn,
    (fdsacMaxSensingRate_zero hM hML hN hRT hps).symm.le⟩

/-- At zero radar interference (`S = 0`), the ISAC frame-averaged ergodic communication rate
coincides with the full-bandwidth (`bwFrac = 1`) FDSAC ergodic communication rate. -/
theorem isacAvgErgodicCommRate_zero_eq_fdsac_one {N M L K : ℕ} (hL : 0 < L)
    (α α' : Fin K → ℝ) {pc : ℝ} (hα : ∀ k, 0 ≤ α k) (hα' : ∀ k, 0 ≤ α' k) (hpc : 0 ≤ pc) :
    isacAvgErgodicCommRate N α α' (0 : Matrix (Fin M) (Fin M) ℂ)
      (0 : Matrix (Fin M) (Fin L) ℂ) pc = fdsacErgodicCommRate N M L K α α' pc 1 := by
  rw [isacAvgErgodicCommRate_def]
  have hterm : ∀ i : Fin L,
      ergodicSumRate N α α' (0 : Matrix (Fin M) (Fin M) ℂ) (0 : Matrix (Fin M) (Fin L) ℂ) pc i =
        fdsacErgodicCommRate N M L K α α' pc 1 := fun i ↦
    (fdsacErgodicCommRate_one_eq_ergodicSumRate_zero α α' pc i hα hα' hpc).symm
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hL.ne'), one_mul]

/-- For every radar waveform `S`, the ISAC frame-averaged ergodic communication rate is bounded
above by the full-bandwidth (`bwFrac = 1`) FDSAC ergodic communication rate. -/
theorem isacAvgErgodicCommRate_le_fdsac_one {N M L K : ℕ} (hL : 0 < L) (α α' : Fin K → ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ) {pc : ℝ}
    (hα : ∀ k, 0 ≤ α k) (hα' : ∀ k, 0 ≤ α' k) (hpc : 0 ≤ pc) :
    isacAvgErgodicCommRate N α α' R_T S pc ≤ fdsacErgodicCommRate N M L K α α' pc 1 := by
  rw [← isacAvgErgodicCommRate_zero_eq_fdsac_one hL α α' hα hα' hpc,
    isacAvgErgodicCommRate_def, isacAvgErgodicCommRate_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg L))
  have hσ : sigmaSq (0 : Matrix (Fin M) (Fin M) ℂ) (0 : Matrix (Fin M) (Fin L) ℂ) i ≤
      sigmaSq R_T S i := by
    have h0 : sigmaSq (0 : Matrix (Fin M) (Fin M) ℂ) (0 : Matrix (Fin M) (Fin L) ℂ) i = 1 := by
      simp [sigmaSq_def]
    rw [h0]; exact one_le_sigmaSq R_T S i
  exact ergodicSumRate_le_of_sigmaSq_le α α' hσ hα hα' hpc

/-- Under `canonicalOptimalWaveform` with `0 < M ≤ L`, `0 < ps`, and `0 < pc`, radar interference
at slot `0` makes the ISAC frame-averaged ergodic communication rate strictly smaller than the
full-bandwidth FDSAC rate `fdsacErgodicCommRate ... 1`. -/
theorem isacAvgErgodicCommRate_canonicalOptimal_lt_fdsac_one {N M L K : ℕ} (hK : 0 < K)
    (hN : 2 * K ≤ N) (hM : 0 < M) (hML : M ≤ L) (α α' : Fin K → ℝ)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {ps pc : ℝ} (hps : 0 < ps)
    (hpc : 0 < pc) (hα : ∀ k, 0 < α k) (hα' : ∀ k, 0 ≤ α' k) :
    isacAvgErgodicCommRate N α α' R_T (canonicalOptimalWaveform hML hRT ps) pc <
      fdsacErgodicCommRate N M L K α α' pc 1 := by
  have hL : 0 < L := lt_of_lt_of_le hM hML
  have hα_nn : ∀ k, 0 ≤ α k := fun k ↦ (hα k).le
  rw [← isacAvgErgodicCommRate_zero_eq_fdsac_one hL α α' hα_nn hα' hpc.le,
    isacAvgErgodicCommRate_def, isacAvgErgodicCommRate_def]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr (Nat.cast_pos.mpr hL))
  have hle : ∀ i : Fin L,
      ergodicSumRate N α α' R_T (canonicalOptimalWaveform hML hRT ps) pc i ≤
        ergodicSumRate N α α' (0 : Matrix (Fin M) (Fin M) ℂ)
          (0 : Matrix (Fin M) (Fin L) ℂ) pc i := fun i ↦ by
    refine ergodicSumRate_le_of_sigmaSq_le α α' ?_ hα_nn hα' hpc.le
    rw [show sigmaSq (0 : Matrix (Fin M) (Fin M) ℂ) (0 : Matrix (Fin M) (Fin L) ℂ) i = 1 by
      simp [sigmaSq_def]]
    exact one_le_sigmaSq _ _ i
  have hlt0 : ergodicSumRate N α α' R_T (canonicalOptimalWaveform hML hRT ps) pc
      ⟨0, hL⟩ <
      ergodicSumRate N α α' (0 : Matrix (Fin M) (Fin M) ℂ)
        (0 : Matrix (Fin M) (Fin L) ℂ) pc ⟨0, hL⟩ := by
    refine ergodicSumRate_strictAnti_sigmaSq hK hN α α' ?_ hα hα' hpc
    rw [show sigmaSq (0 : Matrix (Fin M) (Fin M) ℂ) (0 : Matrix (Fin M) (Fin L) ℂ) ⟨0, hL⟩ = 1 by
      simp [sigmaSq_def]]
    exact one_lt_sigmaSq_canonicalOptimal_zero hM hML hRT hps
  exact Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨⟨0, hL⟩, Finset.mem_univ _, hlt0⟩

/-- **Strict sensing-rate superiority of ISAC over FDSAC at equal positive communication rate**:
for any power-feasible sensing-optimal radar waveform `S` (`tr(S Sᴴ) ≤ p_s` and
`sensingRateDet R_T S N L = maxSensingRate R_T ps N L`), whenever `0 < ps` and `0 < rc ≤
isacAvgErgodicCommRate N α α' R_T S pc` with `(rc, rs) ∈ fdsacRateRegion`, ISAC achieves
`(rc, maxSensingRate R_T ps N L)` inside `isacRateRegion N α α' R_T S pc` while
`rs < maxSensingRate R_T ps N L` (and `S * Sᴴ` satisfies the water-filling Gram characterization).
-/
theorem isac_sensingRate_gt_fdsac_of_pos_commRate {N M L K : ℕ} (hM : 0 < M) (hML : M ≤ L)
    (hN : 0 < N) (α α' : Fin K → ℝ) {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) {ps rc rs : ℝ} (hps : 0 < ps)
    (hS_feas : (S * Sᴴ).trace.re ≤ ps)
    (hS_opt : sensingRateDet R_T S N L = maxSensingRate R_T ps N L)
    (hrc_pos : 0 < rc) (hrc_isac : rc ≤ isacAvgErgodicCommRate N α α' R_T S pc)
    (hfdsac : (rc, rs) ∈ fdsacRateRegion N M L K α α' R_T pc ps) :
    (rc, maxSensingRate R_T ps N L) ∈ isacRateRegion N α α' R_T S pc ∧
      rs < maxSensingRate R_T ps N L ∧
      S * Sᴴ = (sortedEigenvectorUnitary hRT.isHermitian : Matrix (Fin M) (Fin M) ℂ) *
        Matrix.diagonal
          (fun m ↦ (waterFillingAlloc (sortedEigenvalues hRT.isHermitian) ps m : ℂ)) *
        (sortedEigenvectorUnitary hRT.isHermitian : Matrix (Fin M) (Fin M) ℂ)ᴴ := by
  have hrs_max_pos : 0 < maxSensingRate R_T ps N L := by
    rw [← maxSensingRate_zero hM hML hN hRT]
    exact maxSensingRate_strictMono_ps hM hML hN hRT le_rfl hps
  have hcov := (achieves_maxSensingRate_iff hM hML hN hRT hps.le hS_feas).mp hS_opt
  refine ⟨⟨hrc_pos.le, hrc_isac, hrs_max_pos.le, hS_opt.symm.le⟩, ?_, hcov⟩
  obtain ⟨bwFrac, hbw_mem, _, hrc_le, _, hrs_le⟩ := hfdsac
  have hbw_pos : 0 < bwFrac := by
    rcases eq_or_lt_of_le hbw_mem.1 with rfl | hpos
    · rw [fdsacErgodicCommRate_zero] at hrc_le; linarith
    · exact hpos
  exact hrs_le.trans_lt (fdsacMaxSensingRate_lt_maxSensingRate hM hML hN hRT hps hbw_pos hbw_mem.2)

/-- Specialization of `isac_sensingRate_gt_fdsac_of_pos_commRate` to `canonicalOptimalWaveform`. -/
theorem isac_sensingRate_gt_fdsac_of_pos_commRate_canonicalOptimal {N M L K : ℕ} (hM : 0 < M)
    (hML : M ≤ L) (hN : 0 < N) (α α' : Fin K → ℝ) {R_T : Matrix (Fin M) (Fin M) ℂ}
    (hRT : R_T.PosDef) (pc : ℝ) {ps rc rs : ℝ} (hps : 0 < ps) (hrc_pos : 0 < rc)
    (hrc_isac : rc ≤ isacAvgErgodicCommRate N α α' R_T (canonicalOptimalWaveform hML hRT ps) pc)
    (hfdsac : (rc, rs) ∈ fdsacRateRegion N M L K α α' R_T pc ps) :
    (rc, maxSensingRate R_T ps N L) ∈
        isacRateRegion N α α' R_T (canonicalOptimalWaveform hML hRT ps) pc ∧
      rs < maxSensingRate R_T ps N L := by
  have hfeas := (trace_canonicalOptimalWaveform_mul_conjTranspose hM hML hRT hps.le).le
  have hopt := (achieves_maxSensingRate_iff hM hML hN hRT hps.le hfeas).mpr
    (canonicalOptimalWaveform_mul_conjTranspose hML hRT ps)
  obtain ⟨hmem, hlt, _⟩ := isac_sensingRate_gt_fdsac_of_pos_commRate hM hML hN α α' hRT
    (canonicalOptimalWaveform hML hRT ps) pc hps hfeas hopt hrc_pos hrc_isac hfdsac
  exact ⟨hmem, hlt⟩

/-- When `M < L`, the `L - M` radar-interference-free time slots guarantee a `ps`-independent
lower bound `((L - M) / L) * R̄_{c,f}^1 ≤ isacAvgErgodicCommRate` under
`canonicalOptimalWaveform`. -/
theorem extra_slots_lb_isacAvgErgodicCommRate_canonicalOptimal {N M L K : ℕ} (hML : M < L)
    (α α' : Fin K → ℝ) {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) (ps : ℝ) {pc : ℝ}
    (hα : ∀ k, 0 ≤ α k) (hα' : ∀ k, 0 ≤ α' k) (hpc : 0 ≤ pc) :
    (((L - M : ℕ) : ℝ) / (L : ℝ)) * fdsacErgodicCommRate N M L K α α' pc 1 ≤
      isacAvgErgodicCommRate N α α' R_T (canonicalOptimalWaveform hML.le hRT ps) pc := by
  let extraSet : Finset (Fin L) := Finset.univ.filter (fun i : Fin L ↦ M ≤ i.val)
  have hcard : extraSet.card = L - M := by
    let emb : Fin (L - M) ↪ Fin L :=
      ⟨fun j ↦ ⟨M + j.val, by omega⟩, fun a b h ↦ Fin.ext (by
        have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
    have heq : extraSet = Finset.univ.map emb := by
      ext i; simp only [extraSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hi
        exact ⟨⟨i.val - M, by omega⟩, Fin.ext (by change M + (i.val - M) = i.val; omega)⟩
      · rintro ⟨j, rfl⟩
        change M ≤ M + j.val
        omega
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hsum_ge : (((L - M : ℕ) : ℝ) * fdsacErgodicCommRate N M L K α α' pc 1) ≤
      ∑ i : Fin L, ergodicSumRate N α α' R_T (canonicalOptimalWaveform hML.le hRT ps) pc i := by
    have hsub : ∑ i ∈ extraSet,
        ergodicSumRate N α α' R_T (canonicalOptimalWaveform hML.le hRT ps) pc i ≤
        ∑ i : Fin L, ergodicSumRate N α α' R_T (canonicalOptimalWaveform hML.le hRT ps) pc i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ extraSet)
        (fun i _ _ ↦ by
          rw [ergodicSumRate_def]
          exact Finset.sum_nonneg fun k _ ↦
            ergodicRateGroup_nonneg α α' R_T _ pc k i (hα k) (hα' k) hpc)
    have hextra_eq : ∑ i ∈ extraSet,
        ergodicSumRate N α α' R_T (canonicalOptimalWaveform hML.le hRT ps) pc i =
        ((L - M : ℕ) : ℝ) * fdsacErgodicCommRate N M L K α α' pc 1 := by
      have hcongr : ∑ i ∈ extraSet,
          ergodicSumRate N α α' R_T (canonicalOptimalWaveform hML.le hRT ps) pc i =
          ∑ _ ∈ extraSet, fdsacErgodicCommRate N M L K α α' pc 1 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hge : M ≤ i.val := (Finset.mem_filter.mp hi).2
        rw [ergodicSumRate_canonicalOptimal_of_ge hML.le α α' hRT ps pc hge,
          fdsacErgodicCommRate_one_eq_ergodicSumRate_zero α α' pc i hα hα' hpc]
      rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul]
    linarith
  rw [isacAvgErgodicCommRate_def, div_mul_eq_mul_div, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr (Nat.cast_nonneg L))

/-- Conversely, when `M = L > 0` (zero radar-free slots), as sensing power `ps → ∞`, the ISAC
frame-averaged ergodic communication rate under `canonicalOptimalWaveform` decays to `0`. -/
theorem tendsto_isacAvgErgodicCommRate_canonicalOptimal_zero_of_eq {N M K : ℕ} (hM : 0 < M)
    (α α' : Fin K → ℝ) {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {pc : ℝ}
    (hα : ∀ k, 0 ≤ α k) (hα' : ∀ k, 0 ≤ α' k) (hpc : 0 ≤ pc) :
    Tendsto (fun ps : ℝ ↦
        isacAvgErgodicCommRate N α α' R_T (canonicalOptimalWaveform le_rfl hRT ps) pc)
      atTop (𝓝 0) := by
  let eigs := sortedEigenvalues hRT.isHermitian
  have heigs := sortedEigenvalues_pos hRT
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let C : ℝ := ∑ j : Fin M, 1 / eigs j
  have hC_pos : 0 < C :=
    Finset.sum_pos (fun j _ ↦ one_div_pos.mpr (heigs j)) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  let M_max : ℝ := Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun m ↦ 1 / eigs m)
  have hslot_zero : ∀ (i : Fin M) (k : Fin K),
      Tendsto (fun ps : ℝ ↦
          ergodicRateGroup N α α' R_T (canonicalOptimalWaveform le_rfl hRT ps) pc k i)
        atTop (𝓝 0) := fun i k ↦ by
    have hσ_atTop : Tendsto (fun ps : ℝ ↦
        sigmaSq R_T (canonicalOptimalWaveform le_rfl hRT ps) i) atTop atTop := by
      have hlin : Tendsto (fun ps : ℝ ↦
          1 + ((ps + C) / (M : ℝ) - 1 / eigs i) * eigs i) atTop atTop := by
        have h1 : Tendsto (fun ps : ℝ ↦ (eigs i / (M : ℝ)) * ps +
            (C * eigs i) / (M : ℝ)) atTop atTop :=
          (tendsto_id.const_mul_atTop (div_pos (heigs i) hM_pos)).atTop_add tendsto_const_nhds
        refine h1.congr fun ps ↦ ?_
        have hcancel : 1 / eigs i * eigs i = 1 := one_div_mul_cancel (heigs i).ne'
        rw [sub_mul, hcancel]
        ring
      refine tendsto_atTop_mono' atTop ?_ hlin
      filter_upwards [eventually_ge_atTop (max 1 ((M : ℝ) * M_max))] with ps hps
      have hlarge : ∀ m : Fin M, 1 / eigs m ≤ (ps + C) / (M : ℝ) := fun m ↦ by
        have hm_le : 1 / eigs m ≤ M_max := Finset.le_sup' (fun j ↦ 1 / eigs j) (Finset.mem_univ m)
        have hM_le : (M : ℝ) * M_max ≤ ps := (le_max_right _ _).trans hps
        refine (le_div_iff₀ hM_pos).mpr ?_
        calc (1 / eigs m) * (M : ℝ)
            ≤ M_max * (M : ℝ) := mul_le_mul_of_nonneg_right hm_le hM_pos.le
          _ = (M : ℝ) * M_max := mul_comm _ _
          _ ≤ ps := hM_le
          _ ≤ ps + C := le_add_of_nonneg_right hC_pos.le
      let ν : ℝ := ((ps + C) / (M : ℝ))⁻¹
      have hν_pos : 0 < ν := inv_pos.mpr
        (lt_of_lt_of_le (one_div_pos.mpr (heigs i)) (hlarge i))
      have hwf_m : ∀ m : Fin M, waterFillingPower eigs ν m = (ps + C) / (M : ℝ) - 1 / eigs m :=
        fun m ↦ by
          rw [waterFillingPower_apply, one_div, inv_inv]
          exact max_eq_right (sub_nonneg.mpr (hlarge m))
      have hwf_sum : ∑ m : Fin M, waterFillingPower eigs ν m = ps := by
        simp_rw [hwf_m, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        change (M : ℝ) * ((ps + C) / (M : ℝ)) - C = ps
        rw [mul_div_cancel₀ _ hM_pos.ne', add_sub_cancel_right]
      have halloc := waterFillingAlloc_eq_waterFillingPower hM heigs hν_pos hwf_sum
      rw [sigmaSq_canonicalOptimalWaveform, dite_eq_left i.isLt, show (⟨i.val, i.isLt⟩ : Fin M) = i
        from Fin.ext rfl, halloc, hwf_m i]
    have hdom_int : Integrable (fun ω : ISACSampleSpace N M M K ↦
        ((α k * nearGain (channelMat ω.1) k + α' k * edgeGain (channelMat ω.1) k) * pc) /
          Real.log 2) (isacMeasure N M M K pc) :=
      ((((integrable_nearGain_isac pc k).const_mul (α k)).add
        ((integrable_edgeGain_isac pc k).const_mul (α' k))).mul_const pc).div_const (Real.log 2)
    have hmaj_zero : Tendsto (fun ps : ℝ ↦
        (∫ ω : ISACSampleSpace N M M K,
          ((α k * nearGain (channelMat ω.1) k + α' k * edgeGain (channelMat ω.1) k) * pc) /
            Real.log 2 ∂isacMeasure N M M K pc) *
          (sigmaSq R_T (canonicalOptimalWaveform le_rfl hRT ps) i)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp hσ_atTop).const_mul _
    refine squeeze_zero
      (fun ps ↦ ergodicRateGroup_nonneg α α' R_T _ pc k i (hα k) (hα' k) hpc)
      (fun ps ↦ ?_) hmaj_zero
    rw [ergodicRateGroup_def, ← integral_mul_const]
    refine integral_mono (integrable_rateGroup α α' R_T _ pc k i (hα k) (hα' k) hpc)
      (hdom_int.mul_const _) fun ω ↦ ?_
    rw [rateGroup_def, ← Real.log_div_log]
    have hσ_pos := sigmaSq_pos R_T (canonicalOptimalWaveform le_rfl hRT ps) i
    rcases eq_or_lt_of_le hpc with rfl | hpc_pos
    · simp [sinrGroup_def]
    · have hsinr_eq : sinrGroup α α' R_T (canonicalOptimalWaveform le_rfl hRT ps) pc
          (channelMat ω.1) k i =
          ((α k * nearGain (channelMat ω.1) k + α' k * edgeGain (channelMat ω.1) k) * pc) *
            (sigmaSq R_T (canonicalOptimalWaveform le_rfl hRT ps) i)⁻¹ := by
        rw [sinrGroup_def, div_eq_mul_inv, mul_inv, inv_inv]
        ring
      have hnum_nn : 0 ≤ α k * nearGain (channelMat ω.1) k + α' k * edgeGain (channelMat ω.1) k :=
        add_nonneg (mul_nonneg (hα k) (nearGain_nonneg _ _))
          (mul_nonneg (hα' k) (edgeGain_nonneg _ _))
      have hsinr_nn : 0 ≤ sinrGroup α α' R_T (canonicalOptimalWaveform le_rfl hRT ps) pc
          (channelMat ω.1) k i := by rw [hsinr_eq]; positivity
      have h1pos : 0 < 1 + sinrGroup α α' R_T (canonicalOptimalWaveform le_rfl hRT ps) pc
          (channelMat ω.1) k i := by linarith
      calc Real.log (1 + sinrGroup α α' R_T (canonicalOptimalWaveform le_rfl hRT ps) pc
              (channelMat ω.1) k i) / Real.log 2
          ≤ sinrGroup α α' R_T (canonicalOptimalWaveform le_rfl hRT ps) pc
              (channelMat ω.1) k i / Real.log 2 :=
            div_le_div_of_nonneg_right
              (by linarith [Real.log_le_sub_one_of_pos h1pos])
              (Real.log_pos one_lt_two).le
        _ = (((α k * nearGain (channelMat ω.1) k + α' k * edgeGain (channelMat ω.1) k) * pc) /
              Real.log 2) *
              (sigmaSq R_T (canonicalOptimalWaveform le_rfl hRT ps) i)⁻¹ := by
            rw [hsinr_eq]; ring
  have hsum_tend : Tendsto (fun ps : ℝ ↦
      ∑ i : Fin M, ∑ k : Fin K,
        ergodicRateGroup N α α' R_T (canonicalOptimalWaveform le_rfl hRT ps) pc k i)
      atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _ : Fin M, ∑ _ : Fin K, (0 : ℝ) by simp]
    exact tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun k _ ↦ hslot_zero i k
  simpa [isacAvgErgodicCommRate_def, ergodicSumRate_def] using
    hsum_tend.const_mul ((M : ℝ)⁻¹)

end RateRegions

/-! ### 2. Communication–Sensing Power Tradeoff (`p_s = β p_c`) -/

section PowerTradeoff

/-- Antitonicity of the ISAC frame-averaged ergodic communication rate under
`canonicalOptimalWaveform` with respect to radar sensing power `ps`. -/
theorem isacAvgErgodicCommRate_canonicalOptimal_antitone_ps {N M L K : ℕ} (hM : 0 < M)
    (hML : M ≤ L) (α α' : Fin K → ℝ) {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef)
    {ps₁ ps₂ pc : ℝ} (hps : ps₁ ≤ ps₂)
    (hα : ∀ k, 0 ≤ α k) (hα' : ∀ k, 0 ≤ α' k) (hpc : 0 ≤ pc) :
    isacAvgErgodicCommRate N α α' R_T (canonicalOptimalWaveform hML hRT ps₂) pc ≤
      isacAvgErgodicCommRate N α α' R_T (canonicalOptimalWaveform hML hRT ps₁) pc := by
  rw [isacAvgErgodicCommRate_def, isacAvgErgodicCommRate_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg L))
  exact ergodicSumRate_le_of_sigmaSq_le α α'
    (sigmaSq_canonicalOptimalWaveform_mono_ps hM hML hRT hps i) hα hα' hpc

/-- **Communication–sensing power-allocation tradeoff**: under proportional sensing power
`p_s = β * p_c` with `0 < p_c` and `0 ≤ β₁ < β₂`, increasing `β` strictly increases the maximal
achievable sensing rate while monotonically decreasing the ISAC average ergodic communication rate
under `canonicalOptimalWaveform`. -/
theorem comm_sensing_power_tradeoff {N M L K : ℕ} (hM : 0 < M) (hML : M ≤ L) (hN : 0 < N)
    (α α' : Fin K → ℝ) {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef)
    {pc β₁ β₂ : ℝ} (hpc : 0 < pc) (hβ₁ : 0 ≤ β₁) (hβ : β₁ < β₂)
    (hα : ∀ k, 0 ≤ α k) (hα' : ∀ k, 0 ≤ α' k) :
    maxSensingRate R_T (β₁ * pc) N L < maxSensingRate R_T (β₂ * pc) N L ∧
      isacAvgErgodicCommRate N α α' R_T (canonicalOptimalWaveform hML hRT (β₂ * pc)) pc ≤
        isacAvgErgodicCommRate N α α' R_T (canonicalOptimalWaveform hML hRT (β₁ * pc)) pc := by
  have hps_lt : β₁ * pc < β₂ * pc := mul_lt_mul_of_pos_right hβ hpc
  exact ⟨maxSensingRate_strictMono_ps hM hML hN hRT (mul_nonneg hβ₁ hpc.le) hps_lt,
    isacAvgErgodicCommRate_canonicalOptimal_antitone_ps hM hML α α' hRT hps_lt.le hα hα' hpc.le⟩

end PowerTradeoff

/-! ### 3. Joint Hypothesis Satisfiability on the Concrete Multi-User MIMO System -/

section ConcreteBenchmark

/-- Eigenvalue profile `![5, 2, 1, 1 / 2]` of the `4 × 4` transmit correlation matrix in the
concrete multi-user MIMO ISAC system (`N = 4, M = 4, L = 5, K = 2`). -/
def section6Eigenvalues : Fin 4 → ℝ := ![5, 2, 1, 1 / 2]

/-- Definitional unfolding of `section6Eigenvalues`. -/
theorem section6Eigenvalues_def : section6Eigenvalues = ![5, 2, 1, 1 / 2] := by rfl

/-- Concrete `4 × 4` transmit correlation matrix `diag(5, 2, 1, 1 / 2)`. -/
def section6CorrMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal (fun m ↦ (section6Eigenvalues m : ℂ))

/-- Definitional unfolding of `section6CorrMatrix`. -/
theorem section6CorrMatrix_def :
    section6CorrMatrix = Matrix.diagonal (fun m ↦ (section6Eigenvalues m : ℂ)) := by rfl

/-- Positive definiteness of `section6CorrMatrix`. -/
theorem section6CorrMatrix_posDef : section6CorrMatrix.PosDef := by
  rw [section6CorrMatrix_def]
  exact Matrix.PosDef.diagonal fun m ↦ by
    fin_cases m <;> simp [section6Eigenvalues]

/-- Exact spectral identification `sortedEigenvalues section6CorrMatrix = ![5, 2, 1, 1 / 2]`. -/
theorem section6CorrMatrix_sortedEigenvalues :
    sortedEigenvalues section6CorrMatrix_posDef.isHermitian = section6Eigenvalues := by
  have hchar : section6CorrMatrix.charpoly =
      ∏ i : Fin 4, (Polynomial.X - Polynomial.C ((section6Eigenvalues i : ℝ) : ℂ)) := by
    rw [section6CorrMatrix_def, Matrix.charpoly_diagonal]
  have hroots : section6CorrMatrix.charpoly.roots =
      Multiset.map (fun i : Fin 4 ↦ ((section6Eigenvalues i : ℝ) : ℂ)) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp_rw [Polynomial.roots_X_sub_C]; exact Multiset.bind_singleton _ _
  have hre_roots : section6CorrMatrix.charpoly.roots.map RCLike.re =
      Multiset.ofList (List.ofFn (fun k : Fin (Fintype.card (Fin 4)) ↦
        section6Eigenvalues ((finCongr (Fintype.card_fin 4)) k))) := by
    rw [hroots, Multiset.map_map]
    simp only [Function.comp_def, RCLike.re_to_complex, Complex.ofReal_re]
    rw [Fin.univ_val_map]
    exact congrArg Multiset.ofList (List.ofFn_congr (Fintype.card_fin 4).symm _)
  have hanti : Antitone section6Eigenvalues := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [section6Eigenvalues] <;> norm_num
  have hpair :
      (List.ofFn (fun k : Fin (Fintype.card (Fin 4)) ↦
        section6Eigenvalues ((finCongr (Fintype.card_fin 4)) k))).Pairwise
        (fun a b ↦ decide (a ≥ b) = true) :=
    List.pairwise_ofFn.mpr fun i j hij ↦ decide_eq_true (hanti hij.le)
  have hsort_lhs := section6CorrMatrix_posDef.isHermitian.sort_roots_charpoly_eq_eigenvalues₀
  rw [hre_roots, Multiset.coe_sort, List.mergeSort_of_pairwise hpair] at hsort_lhs
  have heig₀ := List.ofFn_inj.mp hsort_lhs.symm
  funext m
  rw [sortedEigenvalues_def, heig₀]
  simp

/-- Joint satisfiability and strict rate positivity on the concrete intended-domain ISAC system
(`N = 4, M = 4, L = 5, K = 2`, `α_k = 1`, `α_{k'} = 4 / 5`, `R_T = diag(5, 2, 1, 1 / 2)`,
`p_c = p_s = 10`). -/
theorem section6System_joint_satisfiability :
    let N := 4; let M := 4; let L := 5; let K := 2
    let α : Fin K → ℝ := fun _ ↦ 1
    let α' : Fin K → ℝ := fun _ ↦ 4 / 5
    let pc : ℝ := 10; let ps : ℝ := 10
    0 < K ∧ 2 * K ≤ N ∧ 0 < M ∧ M < L ∧ N ≤ L ∧
      section6CorrMatrix.PosDef ∧
      (∀ k : Fin K, 0 < α k ∧ 0 < α' k ∧ α' k ≤ α k ∧ α' k < 2 * α k) ∧
      0 < maxSensingRate section6CorrMatrix ps N L ∧
      0 < isacAvgErgodicCommRate N α α' section6CorrMatrix
        (canonicalOptimalWaveform (by decide : M ≤ L) section6CorrMatrix_posDef ps) pc := by
  dsimp only
  have hRT : section6CorrMatrix.PosDef := section6CorrMatrix_posDef
  have hα : ∀ k : Fin 2, 0 ≤ (1 : ℝ) := fun _ ↦ zero_le_one
  have hα' : ∀ k : Fin 2, 0 ≤ (4 / 5 : ℝ) := fun _ ↦ by norm_num
  have hrs_pos : 0 < maxSensingRate section6CorrMatrix 10 4 5 := by
    rw [← maxSensingRate_zero (N := 4) (L := 5) (by omega) (by omega) (by omega) hRT]
    exact maxSensingRate_strictMono_ps (by omega) (by omega) (by omega) hRT le_rfl (by norm_num)
  have hfdsac_pos : 0 < fdsacErgodicCommRate 4 4 5 2 (fun _ ↦ 1) (fun _ ↦ 4 / 5) 10 1 := by
    rw [← fdsacErgodicCommRate_zero 4 4 5 2 (fun _ ↦ 1) (fun _ ↦ 4 / 5) 10]
    exact fdsacErgodicCommRate_strictMonoOn_bwFrac (by omega) (fun _ ↦ 1) (fun _ ↦ 4 / 5) 10
      hα hα' (by norm_num) ⟨0, Or.inl zero_lt_one⟩ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      zero_lt_one
  have hlb := extra_slots_lb_isacAvgErgodicCommRate_canonicalOptimal (N := 4) (M := 4) (L := 5)
    (K := 2) (pc := 10) (by omega) (fun _ ↦ 1) (fun _ ↦ 4 / 5) hRT 10 hα hα' (by norm_num)
  have hpos_lb : 0 < (((5 - 4 : ℕ) : ℝ) / (5 : ℝ)) *
      fdsacErgodicCommRate 4 4 5 2 (fun _ ↦ 1) (fun _ ↦ 4 / 5) 10 1 :=
    mul_pos (by norm_num) hfdsac_pos
  exact ⟨by omega, by omega, by omega, by omega, by omega, hRT,
    fun _ ↦ ⟨zero_lt_one, by norm_num, by norm_num, by norm_num⟩,
    hrs_pos, hpos_lb.trans_le hlb⟩

end ConcreteBenchmark

end Papers.arxiv_2201_01422
