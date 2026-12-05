module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinglin Chen, Tongyang Xu, Izzat Darwazeh,
   "Index Modulation Pattern Design for Non-Orthogonal Multicarrier Signal Waveforms",
   arXiv:2204.08213 (v1), https://arxiv.org/abs/2204.08213. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08213.Receiver
public import Papers.arxiv_2204_08213.PatternDesign

import Mathlib.Tactic.FinCases

/-!
# Constellations, Spectral-Efficiency Regimes, Channel Response, and LLR Complexity

This module formalizes Sections IV, V, and VI of Chen, Xu, and Darwazeh (`arXiv:2204.08213v1`),
covering canonical unit-energy zero-mean constellations (`BPSK`, `QPSK`, `8QAM`, `16QAM`) with
their exact and power-scaled minimum squared Euclidean distances, the instantiated
`SubblockCodebook` spectral efficiencies and structural properties across all four target regimes
(`0.75`, `1`, `1.1`, `1.25` bit/s/Hz coded; `1.5`, `2`, `2.2`, `2.5` bit/s/Hz uncoded), the
three-path static frequency-selective NB-IoT channel frequency response, the LLR computational
complexity bridge to Table V, and an end-to-end intended-domain NB-IoT coded SEFDM-IM theorem and
witness.

## Main declarations

* `Papers.arxiv_2204_08213.card_binaryIndexBits_eq` and
  `Papers.arxiv_2204_08213.card_binaryIndexBits_classes`: general balanced bit-class cardinality
  theorem `2 ^ (k - 1)` for `binaryIndexBits k (2 ^ k)` and its specialization to widths `1..4`.
* `Papers.arxiv_2204_08213.bpskConstellation`, `Papers.arxiv_2204_08213.qpskConstellation`,
  `Papers.arxiv_2204_08213.eightQamConstellation`, and
  `Papers.arxiv_2204_08213.sixteenQamConstellation`: canonical `BPSK`, `QPSK`, rectangular
  `8QAM`, and square `16QAM` constellations, each proved to satisfy `IsUnitEnergy`, `IsZeroMean`,
  `HasNoZeroSymbol`, exact `minSqDist` ordering `2 / 5 < 2 / 3 < 2 < 4`, and active-subcarrier
  power-scaled ordering `[4, 1] > [4, 2] > [4, 3]` (`scaled_minSqDist_strict_order` and
  `section5_constellation_scaled_minSqDist_comparisons`).
* `Papers.arxiv_2204_08213.section4_scenario1_spectral_efficiency` through
  `Papers.arxiv_2204_08213.section4_scenario4_spectral_efficiency` and
  `Papers.arxiv_2204_08213.section4_concrete_codebooks_props`: exact uncoded and rate-`1/2`
  coded spectral efficiencies, noiseless injectivity, guard-subcarrier vanishing, and unit
  expected SEFDM sample power across all instantiated Section IV codebooks.
* `Papers.arxiv_2204_08213.nbIotChannelTap2`,
  `Papers.arxiv_2204_08213.nbIotThreePathFreqResp`,
  `Papers.arxiv_2204_08213.nbIotThreePathFreqResp_periodic`,
  `Papers.arxiv_2204_08213.norm_nbIotThreePathFreqResp_bounds`,
  `Papers.arxiv_2204_08213.norm_nbIotThreePathFreqResp_quarter_notch`,
  `Papers.arxiv_2204_08213.norm_nbIotThreePathFreqResp_shallow_notch`, and
  `Papers.arxiv_2204_08213.norm_nbIotThreePathFreqResp_two_shallow_notches`: three-path static
  frequency-selective NB-IoT channel frequency response from Section V with periodicity, sharp
  uniform magnitude bounds, and exact deep/shallow notch comparisons.
* `Papers.arxiv_2204_08213.llrComplexity`, `Papers.arxiv_2204_08213.llrComplexityCeil`,
  `Papers.arxiv_2204_08213.table5_complexity_values`,
  `Papers.arxiv_2204_08213.codebooks_psiEvalsPerCodedBit_eq_llrComplexity`, and
  `Papers.arxiv_2204_08213.llrComplexity_strictMono_K_A`: exact LLR computational complexity
  per coded bit (Eqs. `(25)`–`(27)`), bridge to `SubblockCodebook.psiEvalsPerCodedBit`, Table V
  integer-ceiling values `(4, 7, 11, 11, 32)`, exponential growth in `K_A'`, and strict
  complexity reduction of proposed `[4,(1,2)]` codebooks over `[4,2]` and `[4,3]` baselines.
* `Papers.arxiv_2204_08213.nbIotCodedSefdmIm_endToEnd_nonvacuity` and
  `Papers.arxiv_2204_08213.nbIotCodedSefdmIm_witness`: strengthened end-to-end NB-IoT coded
  SEFDM-IM theorem and unconditional zero-hypothesis existential witness.

## Scope and Section IV–VI correspondence

* Section IV, Subsections A–D (lines 391–456): `bpskConstellation`, `qpskConstellation`,
  `eightQamConstellation`, `sixteenQamConstellation`, `card_binaryIndexBits_eq`,
  `section4_scenario1_spectral_efficiency`–`section4_scenario4_spectral_efficiency`, and
  `section4_concrete_codebooks_props`.
* Section V, Eq. for `h(t)` and Figs. 10 & 14 discussion (lines 502, 568–616):
  `minSqDist_constellation_strict_order`, `scaled_minSqDist_strict_order`,
  `section5_constellation_scaled_minSqDist_comparisons`, `nbIotChannelTap2`,
  `nbIotThreePathFreqResp`, `nbIotThreePathFreqResp_periodic`,
  `norm_nbIotThreePathFreqResp_bounds`, `norm_nbIotThreePathFreqResp_quarter_notch`,
  `norm_nbIotThreePathFreqResp_three_quarters_notch`, `norm_nbIotThreePathFreqResp_shallow_notch`,
  `norm_nbIotThreePathFreqResp_two_shallow_notches`, `nbIot_delaySpread`.
* Section VI, Eqs. `(25)`–`(27)` (`\eqref{eq:computational_complexity_calculations}`–
  `\eqref{eq:computational_complexity}`) and Table V (lines 631–672): `llrComplexity`,
  `llrComplexityCeil`, `table5_complexity_values`, `codebooks_psiEvalsPerCodedBit_eq_llrComplexity`,
  `llrComplexity_strictMono_K_A`, `proposed412_complexity_lt_42_at_se2`,
  `proposed412_complexity_lt_43_at_se22_25`, `nbIotCodedSefdmIm_endToEnd_nonvacuity`, and
  `nbIotCodedSefdmIm_witness`.
-/

public section

open scoped BigOperators Matrix MeasureTheory

namespace Papers.arxiv_2204_08213

/-! ### Balanced binary bit-labeling classes and canonical signal constellations -/

/-- Balanced bit-class cardinality for `binaryIndexBits`: for every bit width `k : ℕ`,
bit position `v : Fin k`, and bit value `b : ZMod 2`, exactly `2 ^ (k - 1)` indices in
`Fin (2 ^ k)` have `v`-th bit equal to `b`. -/
theorem card_binaryIndexBits_eq (k : ℕ) (v : Fin k) (b : ZMod 2) :
    (Finset.univ.filter (fun m : Fin (2 ^ k) ↦ binaryIndexBits k (2 ^ k) m v = b)).card =
      2 ^ (k - 1) := by
  classical
  let e₁ : {m : Fin (2 ^ k) // binaryIndexBits k (2 ^ k) m v = b} ≃
      {g : Fin k → ZMod 2 // g v = b} :=
    Equiv.subtypeEquiv (binaryIndexEquiv k) fun m ↦ by
      simp [binaryIndexEquiv_apply]
  let e₂ : {g : Fin k → ZMod 2 // g v = b} ≃ ({j : Fin k // j ≠ v} → ZMod 2) :=
    { toFun := fun g j ↦ g.1 j.1
      invFun := fun h ↦ ⟨fun j ↦ if hj : j = v then b else h ⟨j, hj⟩, by simp⟩
      left_inv := fun g ↦ Subtype.ext (funext fun j ↦ by
        by_cases hj : j = v <;> simp [hj, g.2])
      right_inv := fun h ↦ funext fun j ↦ by simp [j.2] }
  rw [← Fintype.card_subtype, Fintype.card_congr (e₁.trans e₂), Fintype.card_fun, ZMod.card,
    Fintype.card_subtype_compl (fun j : Fin k ↦ j = v), Fintype.card_fin, Fintype.card_unique]

/-- Balanced bit-class cardinalities for `binaryIndexBits` at bit widths `1, 2, 3, 4`. -/
theorem card_binaryIndexBits_classes :
    (∀ (v : Fin 1) (b : ZMod 2),
      (Finset.univ.filter (fun m : Fin 2 ↦ binaryIndexBits 1 2 m v = b)).card = 1) ∧
    (∀ (v : Fin 2) (b : ZMod 2),
      (Finset.univ.filter (fun m : Fin 4 ↦ binaryIndexBits 2 4 m v = b)).card = 2) ∧
    (∀ (v : Fin 3) (b : ZMod 2),
      (Finset.univ.filter (fun m : Fin 8 ↦ binaryIndexBits 3 8 m v = b)).card = 4) ∧
    (∀ (v : Fin 4) (b : ZMod 2),
      (Finset.univ.filter (fun m : Fin 16 ↦ binaryIndexBits 4 16 m v = b)).card = 8) :=
  ⟨fun v b ↦ card_binaryIndexBits_eq 1 v b,
   fun v b ↦ card_binaryIndexBits_eq 2 v b,
   fun v b ↦ card_binaryIndexBits_eq 3 v b,
   fun v b ↦ card_binaryIndexBits_eq 4 v b⟩

/-- Canonical BPSK constellation `{+1, -1} ⊆ ℂ`. -/
def bpskConstellation : Constellation 2 where
  toEmbedding :=
    { toFun := ![1, -1]
      inj' := fun a b h ↦ by
        fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> norm_num at h }

/-- Canonical QPSK constellation `{1, i, -1, -i} ⊆ ℂ`. -/
def qpskConstellation : Constellation 4 where
  toEmbedding :=
    { toFun := ![1, Complex.I, -1, -Complex.I]
      inj' := fun a b h ↦ by
        fin_cases a <;> fin_cases b <;> simp [Complex.ext_iff] at h ⊢ <;> linarith }

private def eightQamUnnorm : Fin 8 → ℂ
  | 0 => 1 + Complex.I
  | 1 => 1 - Complex.I
  | 2 => -1 + Complex.I
  | 3 => -1 - Complex.I
  | 4 => 3 + Complex.I
  | 5 => 3 - Complex.I
  | 6 => -3 + Complex.I
  | 7 => -3 - Complex.I

private theorem eightQamUnnorm_injective : Function.Injective eightQamUnnorm := by
  intro a b h
  fin_cases a <;> fin_cases b <;>
    simp [eightQamUnnorm, Complex.ext_iff] at h ⊢ <;> linarith

/-- Rectangular 8QAM constellation normalized by `1 / √6` to have unit average symbol energy. -/
noncomputable def eightQamConstellation : Constellation 8 :=
  scaleConstellation (1 / Real.sqrt 6) (by positivity) ⟨⟨eightQamUnnorm, eightQamUnnorm_injective⟩⟩

private def sixteenQamUnnorm (m : Fin 16) : ℂ :=
  let re : ℤ := if m.1 / 4 % 2 = 0 then (if m.1 / 8 = 0 then 1 else 3)
    else -(if m.1 / 8 = 0 then 1 else 3)
  let im : ℤ := if m.1 % 2 = 0 then (if m.1 / 2 % 2 = 0 then 1 else 3)
    else -(if m.1 / 2 % 2 = 0 then 1 else 3)
  (re : ℂ) + (im : ℂ) * Complex.I

private theorem sixteenQamUnnorm_injective : Function.Injective sixteenQamUnnorm := by
  intro a b h
  fin_cases a <;> fin_cases b <;>
    simp [sixteenQamUnnorm, Complex.ext_iff] at h ⊢ <;> norm_num at h

/-- Square 16QAM constellation normalized by `1 / √10` to have unit average symbol energy. -/
noncomputable def sixteenQamConstellation : Constellation 16 :=
  scaleConstellation (1 / Real.sqrt 10) (by positivity)
    ⟨⟨sixteenQamUnnorm, sixteenQamUnnorm_injective⟩⟩

/-- `bpskConstellation` is unit-energy, zero-mean, and nonzero on all symbol indices. -/
theorem bpskConstellation_props :
    bpskConstellation.IsUnitEnergy ∧
      bpskConstellation.IsZeroMean ∧
      bpskConstellation.HasNoZeroSymbol := by
  have hval : ∀ m : Fin 2, bpskConstellation m = (![1, -1] : Fin 2 → ℂ) m := fun _ ↦ rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [Constellation.isUnitEnergy_iff, Constellation.avgEnergy_def]
    simp_rw [hval]; simp [Fin.sum_univ_two]
  · rw [Constellation.isZeroMean_iff]; simp_rw [hval]; simp [Fin.sum_univ_two]
  · rw [Constellation.hasNoZeroSymbol_iff]; intro m; rw [hval]; fin_cases m <;> simp

/-- `qpskConstellation` is unit-energy, zero-mean, and nonzero on all symbol indices. -/
theorem qpskConstellation_props :
    qpskConstellation.IsUnitEnergy ∧
      qpskConstellation.IsZeroMean ∧
      qpskConstellation.HasNoZeroSymbol := by
  have hval : ∀ m : Fin 4, qpskConstellation m = (![1, Complex.I, -1, -Complex.I] : Fin 4 → ℂ) m :=
    fun _ ↦ rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [Constellation.isUnitEnergy_iff, Constellation.avgEnergy_def]
    simp_rw [hval]; simp [Fin.sum_univ_four]; norm_num
  · rw [Constellation.isZeroMean_iff]; simp_rw [hval]; simp [Fin.sum_univ_four]
  · rw [Constellation.hasNoZeroSymbol_iff]; intro m; rw [hval]; fin_cases m <;> simp

private theorem norm_sq_complex_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- `eightQamConstellation` is unit-energy, zero-mean, and nonzero on all symbol indices. -/
theorem eightQamConstellation_props :
    eightQamConstellation.IsUnitEnergy ∧
      eightQamConstellation.IsZeroMean ∧
      eightQamConstellation.HasNoZeroSymbol := by
  let c0 : Constellation 8 := ⟨⟨eightQamUnnorm, eightQamUnnorm_injective⟩⟩
  have hc0_energy : c0.avgEnergy = 6 := by
    rw [Constellation.avgEnergy_def]
    have hsum : (∑ m : Fin 8, ‖c0 m‖ ^ 2) = 48 := by
      simp_rw [norm_sq_complex_eq]
      change (∑ m : Fin 8, ((eightQamUnnorm m).re ^ 2 + (eightQamUnnorm m).im ^ 2)) = 48
      rw [Fin.sum_univ_eight]; simp [eightQamUnnorm]; norm_num
    rw [hsum]; norm_num
  have hc0_zero : c0.IsZeroMean := by
    rw [Constellation.isZeroMean_iff]
    change ∑ m : Fin 8, eightQamUnnorm m = 0
    rw [Fin.sum_univ_eight]; simp [eightQamUnnorm]
  have hc0_nz : c0.HasNoZeroSymbol := by
    rw [Constellation.hasNoZeroSymbol_iff]
    intro m; change eightQamUnnorm m ≠ 0
    fin_cases m <;> simp [eightQamUnnorm, Complex.ext_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [Constellation.isUnitEnergy_iff, eightQamConstellation, avgEnergy_scaleConstellation,
      hc0_energy, one_div, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · exact isZeroMean_scaleConstellation _ _ hc0_zero
  · exact hasNoZeroSymbol_scaleConstellation _ _ hc0_nz

/-- `sixteenQamConstellation` is unit-energy, zero-mean, and nonzero on all symbol indices. -/
theorem sixteenQamConstellation_props :
    sixteenQamConstellation.IsUnitEnergy ∧
      sixteenQamConstellation.IsZeroMean ∧
      sixteenQamConstellation.HasNoZeroSymbol := by
  let c0 : Constellation 16 := ⟨⟨sixteenQamUnnorm, sixteenQamUnnorm_injective⟩⟩
  have hc0_energy : c0.avgEnergy = 10 := by
    rw [Constellation.avgEnergy_def]
    have hsum : (∑ m : Fin 16, ‖c0 m‖ ^ 2) = 160 := by
      simp_rw [norm_sq_complex_eq]
      change (∑ m : Fin 16, ((sixteenQamUnnorm m).re ^ 2 + (sixteenQamUnnorm m).im ^ 2)) = 160
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, Fin.reduceSucc, sixteenQamUnnorm]
      norm_num
    rw [hsum]; norm_num
  have hc0_zero : c0.IsZeroMean := by
    rw [Constellation.isZeroMean_iff, Complex.ext_iff]
    change (∑ m : Fin 16, sixteenQamUnnorm m).re = 0 ∧ (∑ m : Fin 16, sixteenQamUnnorm m).im = 0
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc, sixteenQamUnnorm, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
      Complex.intCast_im]
    constructor <;> norm_num
  have hc0_nz : c0.HasNoZeroSymbol := by
    rw [Constellation.hasNoZeroSymbol_iff]
    intro m; change sixteenQamUnnorm m ≠ 0
    fin_cases m <;> simp [sixteenQamUnnorm, Complex.ext_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [Constellation.isUnitEnergy_iff, sixteenQamConstellation, avgEnergy_scaleConstellation,
      hc0_energy, one_div, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · exact isZeroMean_scaleConstellation _ _ hc0_zero
  · exact hasNoZeroSymbol_scaleConstellation _ _ hc0_nz

/-- Minimum squared Euclidean distance of `bpskConstellation` is `4`. -/
theorem minSqDist_bpsk : bpskConstellation.minSqDist (by omega) = 4 := by
  apply le_antisymm
  · have hle := Constellation.minSqDist_le_norm_sub_sq (by omega) bpskConstellation
      (by decide : (0 : Fin 2) ≠ 1)
    have h01 : ‖bpskConstellation 0 - bpskConstellation 1‖ ^ 2 = 4 := by
      change ‖((![1, -1] : Fin 2 → ℂ) 0) - (![1, -1] : Fin 2 → ℂ) 1‖ ^ 2 = 4
      simp [norm_sq_complex_eq]; norm_num
    linarith
  · rw [Constellation.minSqDist_def]
    refine Finset.le_inf' _ _ fun p hp ↦ ?_
    have hne : p.1 ≠ p.2 := Constellation.mem_distinctPairs.mp hp
    rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b
    · exact absurd rfl hne
    · change (4 : ℝ) ≤ ‖((![1, -1] : Fin 2 → ℂ) 0) - (![1, -1] : Fin 2 → ℂ) 1‖ ^ 2
      simp [norm_sq_complex_eq]; norm_num
    · change (4 : ℝ) ≤ ‖((![1, -1] : Fin 2 → ℂ) 1) - (![1, -1] : Fin 2 → ℂ) 0‖ ^ 2
      simp [norm_sq_complex_eq]; norm_num
    · exact absurd rfl hne

/-- Minimum squared Euclidean distance of `qpskConstellation` is `2`. -/
theorem minSqDist_qpsk : qpskConstellation.minSqDist (by omega) = 2 := by
  apply le_antisymm
  · have hle := Constellation.minSqDist_le_norm_sub_sq (by omega) qpskConstellation
      (by decide : (0 : Fin 4) ≠ 1)
    have h01 : ‖qpskConstellation 0 - qpskConstellation 1‖ ^ 2 = 2 := by
      change ‖((![1, Complex.I, -1, -Complex.I] : Fin 4 → ℂ) 0) -
        (![1, Complex.I, -1, -Complex.I] : Fin 4 → ℂ) 1‖ ^ 2 = 2
      simp [norm_sq_complex_eq]; norm_num
    linarith
  · rw [Constellation.minSqDist_def]
    refine Finset.le_inf' _ _ fun p hp ↦ ?_
    have hne : p.1 ≠ p.2 := Constellation.mem_distinctPairs.mp hp
    rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b
    all_goals
      first
      | exact absurd rfl hne
      | (change (2 : ℝ) ≤ ‖((![1, Complex.I, -1, -Complex.I] : Fin 4 → ℂ) _) -
            (![1, Complex.I, -1, -Complex.I] : Fin 4 → ℂ) _‖ ^ 2
         simp [norm_sq_complex_eq]; norm_num)

/-- Minimum squared Euclidean distance of `eightQamConstellation` is `2 / 3`. -/
theorem minSqDist_eightQam : eightQamConstellation.minSqDist (by omega) = 2 / 3 := by
  let c0 : Constellation 8 := ⟨⟨eightQamUnnorm, eightQamUnnorm_injective⟩⟩
  have hc0 : c0.minSqDist (by omega) = 4 := by
    apply le_antisymm
    · have hle := Constellation.minSqDist_le_norm_sub_sq (by omega) c0 (by decide : (0 : Fin 8) ≠ 1)
      have h01 : ‖c0 0 - c0 1‖ ^ 2 = 4 := by
        change ‖eightQamUnnorm 0 - eightQamUnnorm 1‖ ^ 2 = 4
        simp [eightQamUnnorm, norm_sq_complex_eq]; norm_num
      linarith
    · rw [Constellation.minSqDist_def]
      refine Finset.le_inf' _ _ fun p hp ↦ ?_
      have hne : p.1 ≠ p.2 := Constellation.mem_distinctPairs.mp hp
      have hsub : ∀ z : ℂ, z = c0 p.1 - c0 p.2 → (4 : ℝ) ≤ ‖z‖ ^ 2 := fun z hz ↦ by
        rw [hz, norm_sq_complex_eq]
        rcases p with ⟨a, b⟩
        fin_cases a <;> fin_cases b
        all_goals
          first
          | exact absurd rfl hne
          | (change (4 : ℝ) ≤ (eightQamUnnorm _ - eightQamUnnorm _).re ^ 2 +
                (eightQamUnnorm _ - eightQamUnnorm _).im ^ 2
             simp [eightQamUnnorm]; norm_num)
      exact hsub _ rfl
  rw [eightQamConstellation, minSqDist_scaleConstellation, hc0, one_div, inv_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- Minimum squared Euclidean distance of `sixteenQamConstellation` is `2 / 5`. -/
theorem minSqDist_sixteenQam : sixteenQamConstellation.minSqDist (by omega) = 2 / 5 := by
  let c0 : Constellation 16 := ⟨⟨sixteenQamUnnorm, sixteenQamUnnorm_injective⟩⟩
  have hre_vals : ∀ a : Fin 16,
      (sixteenQamUnnorm a).re = 1 ∨ (sixteenQamUnnorm a).re = -1 ∨
        (sixteenQamUnnorm a).re = 3 ∨ (sixteenQamUnnorm a).re = -3 := fun a ↦ by
    fin_cases a <;> simp [sixteenQamUnnorm]
  have him_vals : ∀ a : Fin 16,
      (sixteenQamUnnorm a).im = 1 ∨ (sixteenQamUnnorm a).im = -1 ∨
        (sixteenQamUnnorm a).im = 3 ∨ (sixteenQamUnnorm a).im = -3 := fun a ↦ by
    fin_cases a <;> simp [sixteenQamUnnorm]
  have hodd_diff_sq : ∀ x y : ℝ,
      (x = 1 ∨ x = -1 ∨ x = 3 ∨ x = -3) →
      (y = 1 ∨ y = -1 ∨ y = 3 ∨ y = -3) →
      x ≠ y → 4 ≤ (x - y) ^ 2 := by
    intro x y hx hy hne
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | norm_num
  have hc0 : c0.minSqDist (by omega) = 4 := by
    apply le_antisymm
    · have hle := Constellation.minSqDist_le_norm_sub_sq (by omega) c0
        (by decide : (0 : Fin 16) ≠ 1)
      have h01 : ‖c0 0 - c0 1‖ ^ 2 = 4 := by
        change ‖sixteenQamUnnorm 0 - sixteenQamUnnorm 1‖ ^ 2 = 4
        rw [norm_sq_complex_eq]
        simp [sixteenQamUnnorm]; norm_num
      linarith
    · rw [Constellation.minSqDist_def]
      refine Finset.le_inf' _ _ fun p hp ↦ ?_
      have hne : p.1 ≠ p.2 := Constellation.mem_distinctPairs.mp hp
      change (4 : ℝ) ≤ ‖sixteenQamUnnorm p.1 - sixteenQamUnnorm p.2‖ ^ 2
      rw [norm_sq_complex_eq, Complex.sub_re, Complex.sub_im]
      by_cases hre : (sixteenQamUnnorm p.1).re = (sixteenQamUnnorm p.2).re
      · have him : (sixteenQamUnnorm p.1).im ≠ (sixteenQamUnnorm p.2).im := fun him' ↦
          hne (sixteenQamUnnorm_injective (Complex.ext hre him'))
        have h1 := hodd_diff_sq _ _ (him_vals p.1) (him_vals p.2) him
        nlinarith [sq_nonneg ((sixteenQamUnnorm p.1).re - (sixteenQamUnnorm p.2).re)]
      · have h1 := hodd_diff_sq _ _ (hre_vals p.1) (hre_vals p.2) hre
        nlinarith [sq_nonneg ((sixteenQamUnnorm p.1).im - (sixteenQamUnnorm p.2).im)]
  rw [sixteenQamConstellation, minSqDist_scaleConstellation, hc0, one_div, inv_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- Strict minimum squared Euclidean distance hierarchy across canonical unit-energy
constellations: `16QAM (2/5) < 8QAM (2/3) < QPSK (2) < BPSK (4)`. -/
theorem minSqDist_constellation_strict_order :
    sixteenQamConstellation.minSqDist (by omega) < eightQamConstellation.minSqDist (by omega) ∧
      eightQamConstellation.minSqDist (by omega) < qpskConstellation.minSqDist (by omega) ∧
      qpskConstellation.minSqDist (by omega) < bpskConstellation.minSqDist (by omega) := by
  rw [minSqDist_sixteenQam, minSqDist_eightQam, minSqDist_qpsk, minSqDist_bpsk]
  norm_num

/-- Active-subcarrier power scaling `√(4 / K_A)` gives strict ordering of minimum squared
Euclidean distance across `[4, 3]`, `[4, 2]`, and `[4, 1]` for any `M`-ary constellation
(`1 < M`). -/
theorem scaled_minSqDist_strict_order {M : ℕ} (hM : 1 < M) (Υ : Constellation M) :
    (powerScaledConstellation 4 3 (by omega) (by omega) Υ).minSqDist hM <
      (powerScaledConstellation 4 2 (by omega) (by omega) Υ).minSqDist hM ∧
    (powerScaledConstellation 4 2 (by omega) (by omega) Υ).minSqDist hM <
      (powerScaledConstellation 4 1 (by omega) one_pos Υ).minSqDist hM := by
  rw [minSqDist_powerScaledConstellation, minSqDist_powerScaledConstellation,
    minSqDist_powerScaledConstellation]
  have hpos : 0 < Υ.minSqDist hM := Υ.minSqDist_pos hM
  constructor <;> norm_num <;> linarith

/-- Concrete active-symbol minimum squared Euclidean distance comparisons across Section IV/V
configurations:
* At `SE = 1.5` (`0.75` coded): `[4, 1]` QPSK (`8`) > `[4, 2]` QPSK (`4`).
* At `SE = 2.0` (`1.0` coded): `[4, 2]` QPSK (`4`) > `[4, 1]` 8QAM (`8 / 3`) = `[4, 3]` QPSK
  (`8 / 3`).
* At `SE = 2.2 / 2.5` (`1.1 / 1.25` coded): `[4, 3]` QPSK (`8 / 3`) > `[4, 1]` 16QAM (`8 / 5`). -/
theorem section5_constellation_scaled_minSqDist_comparisons :
    let d41Q := (powerScaledConstellation 4 1 (by omega) one_pos qpskConstellation).minSqDist
      (by omega)
    let d42Q :=
      (powerScaledConstellation 4 2 (by omega) (by omega) qpskConstellation).minSqDist (by omega)
    let d41E :=
      (powerScaledConstellation 4 1 (by omega) one_pos eightQamConstellation).minSqDist (by omega)
    let d43Q :=
      (powerScaledConstellation 4 3 (by omega) (by omega) qpskConstellation).minSqDist (by omega)
    let d41S :=
      (powerScaledConstellation 4 1 (by omega) one_pos sixteenQamConstellation).minSqDist
        (by omega)
    (d41Q = 8 ∧ d42Q = 4 ∧ d42Q < d41Q) ∧
    (d41E = 8 / 3 ∧ d43Q = 8 / 3 ∧ d41E = d43Q ∧ d41E < d42Q) ∧
    (d41S = 8 / 5 ∧ d41S < d43Q) := by
  simp only [minSqDist_powerScaledConstellation, minSqDist_qpsk, minSqDist_eightQam,
    minSqDist_sixteenQam]
  norm_num

/-! ### Spectral efficiency verification and structural properties on instantiated codebooks -/

/-- Rate-`1/2` systematic parity-check encoder on `Fin k → Fin (2 * k)` (`P = 1`). -/
def halfRateEncoder (k : ℕ) : BinaryParityCheckEncoder k (k + k) k :=
  systematicParityCheckEncoder (1 : Matrix (Fin k) (Fin k) (ZMod 2))

/-- Scenario 1 (`1.5` bit/s/Hz uncoded, `0.75` coded): `[4, 1]` QPSK (`traditional41Codebook`)
and proposed `[4, (1, 2)]` QPSK (`proposed412SignalingCodebook`, `proposed412RepetitionCodebook`,
`proposed412MixedCodebook`) at `α = 2 / 3` (preprint rounds to `0.67`), plus benchmark `[4, 2]`
QPSK (`traditional42Codebook`) at `α = 1`, all paired with rate-`1/2` encoders. -/
theorem section4_scenario1_spectral_efficiency :
    let enc := halfRateEncoder 4
    let cbTra41 := traditional41Codebook 2 (binaryIndexBits 2 4) (binaryIndexBits_bijective 2)
      qpskConstellation
    let cbSig := proposed412SignalingCodebook 2 (binaryIndexBits 2 4)
      (binaryIndexBits_bijective 2) qpskConstellation 1
    let cbRep := proposed412RepetitionCodebook 2 (binaryIndexBits 2 4)
      (binaryIndexBits_bijective 2) qpskConstellation
    let cbMix := proposed412MixedCodebook sefdmIm3Qpsk412 2
      (binaryIndexBits 2 sefdmIm3Qpsk412.M_A) (binaryIndexBits_bijective 2) qpskConstellation
      bpskConstellation bpskConstellation
    let cbOfdm42 := traditional42Codebook 4 (binaryIndexBits 4 (4 ^ 2))
      (binaryIndexBits_bijective 4) qpskConstellation
    cbTra41.spectralEfficiency (2 / 3) 1 = 3 / 2 ∧
    cbTra41.spectralEfficiency (2 / 3) (codingRate enc) = 3 / 4 ∧
    cbSig.spectralEfficiency (2 / 3) 1 = 3 / 2 ∧
    cbSig.spectralEfficiency (2 / 3) (codingRate enc) = 3 / 4 ∧
    cbRep.spectralEfficiency (2 / 3) 1 = 3 / 2 ∧
    cbRep.spectralEfficiency (2 / 3) (codingRate enc) = 3 / 4 ∧
    cbMix.spectralEfficiency (2 / 3) 1 = 3 / 2 ∧
    cbMix.spectralEfficiency (2 / 3) (codingRate enc) = 3 / 4 ∧
    |cbSig.spectralEfficiency (67 / 100) (codingRate enc) - 3 / 4| < 1 / 100 ∧
    cbOfdm42.spectralEfficiency 1 1 = 3 / 2 ∧
    cbOfdm42.spectralEfficiency 1 (codingRate enc) = 3 / 4 := by
  intro enc cbTra41 cbSig cbRep cbMix cbOfdm42
  have hr : codingRate enc = 1 / 2 :=
    codingRate_systematicParityCheckEncoder_half (by omega) _
  simp only [SubblockCodebook.spectralEfficiency_eq, codedSpectralEfficiency_def]
  rw [hr]
  norm_num

/-- Scenario 2 (`2` bit/s/Hz uncoded, `1` coded): `[4, 1]` and `[4, (1, 2)]` 8QAM at `α = 5 / 8`,
`[4, 2]` and `[4, (2, 3)]` QPSK at `α = 3 / 4`, and benchmark OFDM-IM `[4, 3]` QPSK at `α = 1`,
evaluated on the instantiated `SubblockCodebook`s with rate-`1/2` encoders. -/
theorem section4_scenario2_spectral_efficiency :
    let enc8 := halfRateEncoder 5
    let encQ := halfRateEncoder 6
    let encO := halfRateEncoder 8
    let cb8Tra := traditional41Codebook 3 (binaryIndexBits 3 8) (binaryIndexBits_bijective 3)
      eightQamConstellation
    let cb8Sig := proposed412SignalingCodebook 3 (binaryIndexBits 3 8)
      (binaryIndexBits_bijective 3) eightQamConstellation 1
    let cb8Rep := proposed412RepetitionCodebook 3 (binaryIndexBits 3 8)
      (binaryIndexBits_bijective 3) eightQamConstellation
    let cb8Mix := proposed412MixedCodebook sefdmIm3EightQam412 3
      (binaryIndexBits 3 sefdmIm3EightQam412.M_A) (binaryIndexBits_bijective 3)
      eightQamConstellation qpskConstellation bpskConstellation
    let cb42 := traditional42Codebook 4 (binaryIndexBits 4 (4 ^ 2))
      (binaryIndexBits_bijective 4) qpskConstellation
    let cb423Sig := proposed423SignalingCodebook 4 (binaryIndexBits 4 (4 ^ 2))
      (binaryIndexBits_bijective 4) qpskConstellation 1
    let cb423Rep := proposed423RepetitionCodebook 4 (binaryIndexBits 4 (4 ^ 2))
      (binaryIndexBits_bijective 4) qpskConstellation
    let cb423Mix := proposed423MixedCodebook sefdmIm3Qpsk423 4
      (binaryIndexBits 4 (sefdmIm3Qpsk423.M_A ^ 2)) (binaryIndexBits_bijective 4)
      qpskConstellation bpskConstellation qpskConstellation bpskConstellation
    let cbOfdm43 := traditional43Codebook 6 (binaryIndexBits 6 (4 ^ 3))
      (binaryIndexBits_bijective 6) qpskConstellation
    cb8Tra.spectralEfficiency (5 / 8) 1 = 2 ∧
    cb8Tra.spectralEfficiency (5 / 8) (codingRate enc8) = 1 ∧
    cb8Sig.spectralEfficiency (5 / 8) 1 = 2 ∧
    cb8Sig.spectralEfficiency (5 / 8) (codingRate enc8) = 1 ∧
    cb8Rep.spectralEfficiency (5 / 8) 1 = 2 ∧
    cb8Rep.spectralEfficiency (5 / 8) (codingRate enc8) = 1 ∧
    cb8Mix.spectralEfficiency (5 / 8) 1 = 2 ∧
    cb8Mix.spectralEfficiency (5 / 8) (codingRate enc8) = 1 ∧
    cb42.spectralEfficiency (3 / 4) 1 = 2 ∧
    cb42.spectralEfficiency (3 / 4) (codingRate encQ) = 1 ∧
    cb423Sig.spectralEfficiency (3 / 4) 1 = 2 ∧
    cb423Sig.spectralEfficiency (3 / 4) (codingRate encQ) = 1 ∧
    cb423Rep.spectralEfficiency (3 / 4) 1 = 2 ∧
    cb423Rep.spectralEfficiency (3 / 4) (codingRate encQ) = 1 ∧
    cb423Mix.spectralEfficiency (3 / 4) 1 = 2 ∧
    cb423Mix.spectralEfficiency (3 / 4) (codingRate encQ) = 1 ∧
    cbOfdm43.spectralEfficiency 1 1 = 2 ∧
    cbOfdm43.spectralEfficiency 1 (codingRate encO) = 1 := by
  intro enc8 encQ encO cb8Tra cb8Sig cb8Rep cb8Mix cb42 cb423Sig cb423Rep cb423Mix cbOfdm43
  have hr8 : codingRate enc8 = 1 / 2 :=
    codingRate_systematicParityCheckEncoder_half (by omega) _
  have hrQ : codingRate encQ = 1 / 2 :=
    codingRate_systematicParityCheckEncoder_half (by omega) _
  have hrO : codingRate encO = 1 / 2 :=
    codingRate_systematicParityCheckEncoder_half (by omega) _
  simp only [SubblockCodebook.spectralEfficiency_eq, codedSpectralEfficiency_def]
  rw [hr8, hrQ, hrO]
  norm_num

/-- Scenario 3 (`2.2` bit/s/Hz uncoded, `1.1` coded): `[4, 3]` QPSK at `α = 9 / 10` and
`[4, 1]` (`SEFDM-IM-M2`) / `[4, (1, 2)]` (`SEFDM-IM-1/2/3`) 16QAM at `α = 27 / 40` all achieve
exact spectral efficiency `20 / 9 ≈ 2.222` uncoded (`10 / 9 ≈ 1.111` coded), providing `1 / 9`
higher SE than `1` bit/s/Hz OFDM-IM and `10%` bandwidth saving at `α = 9 / 10`. -/
theorem section4_scenario3_spectral_efficiency :
    let enc16 := halfRateEncoder 6
    let enc43 := halfRateEncoder 8
    let cb43 := traditional43Codebook 6 (binaryIndexBits 6 (4 ^ 3))
      (binaryIndexBits_bijective 6) qpskConstellation
    let cb16M2 := traditional41Codebook 4 (binaryIndexBits 4 16) (binaryIndexBits_bijective 4)
      sixteenQamConstellation
    let cb16Sig := proposed412SignalingCodebook 4 (binaryIndexBits 4 16)
      (binaryIndexBits_bijective 4) sixteenQamConstellation 1
    let cb16Rep := proposed412RepetitionCodebook 4 (binaryIndexBits 4 16)
      (binaryIndexBits_bijective 4) sixteenQamConstellation
    let cb16Mix := proposed412MixedCodebook sefdmIm3SixteenQam412 4
      (binaryIndexBits 4 sefdmIm3SixteenQam412.M_A) (binaryIndexBits_bijective 4)
      sixteenQamConstellation qpskConstellation qpskConstellation
    cb43.spectralEfficiency (9 / 10) 1 = 20 / 9 ∧
    cb43.spectralEfficiency (9 / 10) (codingRate enc43) = 10 / 9 ∧
    cb16M2.spectralEfficiency (27 / 40) 1 = 20 / 9 ∧
    cb16M2.spectralEfficiency (27 / 40) (codingRate enc16) = 10 / 9 ∧
    cb16Sig.spectralEfficiency (27 / 40) 1 = 20 / 9 ∧
    cb16Sig.spectralEfficiency (27 / 40) (codingRate enc16) = 10 / 9 ∧
    cb16Rep.spectralEfficiency (27 / 40) 1 = 20 / 9 ∧
    cb16Rep.spectralEfficiency (27 / 40) (codingRate enc16) = 10 / 9 ∧
    cb16Mix.spectralEfficiency (27 / 40) 1 = 20 / 9 ∧
    cb16Mix.spectralEfficiency (27 / 40) (codingRate enc16) = 10 / 9 := by
  intro enc16 enc43 cb43 cb16M2 cb16Sig cb16Rep cb16Mix
  have hr16 : codingRate enc16 = 1 / 2 :=
    codingRate_systematicParityCheckEncoder_half (by omega) _
  have hr43 : codingRate enc43 = 1 / 2 :=
    codingRate_systematicParityCheckEncoder_half (by omega) _
  simp only [SubblockCodebook.spectralEfficiency_eq, codedSpectralEfficiency_def]
  rw [hr16, hr43]
  norm_num

/-- Scenario 4 (`2.5` bit/s/Hz uncoded, `1.25` coded): `[4, 3]` QPSK at `α = 4 / 5` and
`[4, 1]` (`SEFDM-IM-M2`) / `[4, (1, 2)]` (`SEFDM-IM-1/2/3`) 16QAM at `α = 3 / 5` all achieve
exact spectral efficiency `5 / 2 = 2.5` uncoded (`5 / 4 = 1.25` coded), `25%` higher than `1`
bit/s/Hz OFDM-IM. -/
theorem section4_scenario4_spectral_efficiency :
    let enc16 := halfRateEncoder 6
    let enc43 := halfRateEncoder 8
    let cb16M2 := traditional41Codebook 4 (binaryIndexBits 4 16) (binaryIndexBits_bijective 4)
      sixteenQamConstellation
    let cb16Sig := proposed412SignalingCodebook 4 (binaryIndexBits 4 16)
      (binaryIndexBits_bijective 4) sixteenQamConstellation 1
    let cb16Rep := proposed412RepetitionCodebook 4 (binaryIndexBits 4 16)
      (binaryIndexBits_bijective 4) sixteenQamConstellation
    let cb16Mix := proposed412MixedCodebook sefdmIm3SixteenQam412 4
      (binaryIndexBits 4 sefdmIm3SixteenQam412.M_A) (binaryIndexBits_bijective 4)
      sixteenQamConstellation qpskConstellation qpskConstellation
    let cb43 := traditional43Codebook 6 (binaryIndexBits 6 (4 ^ 3))
      (binaryIndexBits_bijective 6) qpskConstellation
    cb43.spectralEfficiency (4 / 5) 1 = 5 / 2 ∧
    cb43.spectralEfficiency (4 / 5) (codingRate enc43) = 5 / 4 ∧
    cb16M2.spectralEfficiency (3 / 5) 1 = 5 / 2 ∧
    cb16M2.spectralEfficiency (3 / 5) (codingRate enc16) = 5 / 4 ∧
    cb16Sig.spectralEfficiency (3 / 5) 1 = 5 / 2 ∧
    cb16Sig.spectralEfficiency (3 / 5) (codingRate enc16) = 5 / 4 ∧
    cb16Rep.spectralEfficiency (3 / 5) 1 = 5 / 2 ∧
    cb16Rep.spectralEfficiency (3 / 5) (codingRate enc16) = 5 / 4 ∧
    cb16Mix.spectralEfficiency (3 / 5) 1 = 5 / 2 ∧
    cb16Mix.spectralEfficiency (3 / 5) (codingRate enc16) = 5 / 4 := by
  intro enc16 enc43 cb16M2 cb16Sig cb16Rep cb16Mix cb43
  have hr16 : codingRate enc16 = 1 / 2 :=
    codingRate_systematicParityCheckEncoder_half (by omega) _
  have hr43 : codingRate enc43 = 1 / 2 :=
    codingRate_systematicParityCheckEncoder_half (by omega) _
  simp only [SubblockCodebook.spectralEfficiency_eq, codedSpectralEfficiency_def]
  rw [hr16, hr43]
  norm_num

/-- Structural verification across all concrete Section IV codebooks:
1. Noiseless injectivity (`Function.Injective (Function.uncurry cb.subblockVector)`) across all
   concrete schemes in Scenarios 1–4.
2. Guard subcarrier `ρ = 3` vanishes identically across all 12 proposed `[4, (1, 2)]` and
   `[4, (2, 3)]` codebooks.
3. Unit expected SEFDM time-domain sample power (`= 1`) across `G > 0` subblocks for arbitrary
   compression factor `α : ℝ` on all zero-mean uncorrelated concrete codebooks (`cbTra41`,
   `cbMix`, `cbOfdm42`, `cb8Tra`, `cb8Mix`, `cb423Mix`, `cbOfdm43`, `cb16M2`, `cb16Mix`). -/
theorem section4_concrete_codebooks_props (G : ℕ) (hG : 0 < G) (α : ℝ) :
    let db2 := binaryIndexBits 2 4
    let h2 := binaryIndexBits_bijective 2
    let db3 := binaryIndexBits 3 8
    let h3 := binaryIndexBits_bijective 3
    let db4 := binaryIndexBits 4 16
    let h4 := binaryIndexBits_bijective 4
    let db6 := binaryIndexBits 6 64
    let h6 := binaryIndexBits_bijective 6
    let cbTra41 := traditional41Codebook 2 db2 h2 qpskConstellation
    let cbOfdm42 := traditional42Codebook 4 db4 h4 qpskConstellation
    let cb8Tra := traditional41Codebook 3 db3 h3 eightQamConstellation
    let cbOfdm43 := traditional43Codebook 6 db6 h6 qpskConstellation
    let cb16M2 := traditional41Codebook 4 db4 h4 sixteenQamConstellation
    let cbSig := proposed412SignalingCodebook 2 db2 h2 qpskConstellation 1
    let cbRep := proposed412RepetitionCodebook 2 db2 h2 qpskConstellation
    let cbMix := proposed412MixedCodebook sefdmIm3Qpsk412 2 db2 h2 qpskConstellation
      bpskConstellation bpskConstellation
    let cb8Sig := proposed412SignalingCodebook 3 db3 h3 eightQamConstellation 1
    let cb8Rep := proposed412RepetitionCodebook 3 db3 h3 eightQamConstellation
    let cb8Mix := proposed412MixedCodebook sefdmIm3EightQam412 3 db3 h3
      eightQamConstellation qpskConstellation bpskConstellation
    let cb423Sig := proposed423SignalingCodebook 4 db4 h4 qpskConstellation 1
    let cb423Rep := proposed423RepetitionCodebook 4 db4 h4 qpskConstellation
    let cb423Mix := proposed423MixedCodebook sefdmIm3Qpsk423 4 db4 h4
      qpskConstellation bpskConstellation qpskConstellation bpskConstellation
    let cb16Sig := proposed412SignalingCodebook 4 db4 h4 sixteenQamConstellation 1
    let cb16Rep := proposed412RepetitionCodebook 4 db4 h4 sixteenQamConstellation
    let cb16Mix := proposed412MixedCodebook sefdmIm3SixteenQam412 4 db4 h4
      sixteenQamConstellation qpskConstellation qpskConstellation
    (Function.Injective (Function.uncurry cbTra41.subblockVector) ∧
      Function.Injective (Function.uncurry cbSig.subblockVector) ∧
      Function.Injective (Function.uncurry cbRep.subblockVector) ∧
      Function.Injective (Function.uncurry cbMix.subblockVector) ∧
      Function.Injective (Function.uncurry cbOfdm42.subblockVector) ∧
      Function.Injective (Function.uncurry cb8Tra.subblockVector) ∧
      Function.Injective (Function.uncurry cb8Sig.subblockVector) ∧
      Function.Injective (Function.uncurry cb8Rep.subblockVector) ∧
      Function.Injective (Function.uncurry cb8Mix.subblockVector) ∧
      Function.Injective (Function.uncurry cb423Sig.subblockVector) ∧
      Function.Injective (Function.uncurry cb423Rep.subblockVector) ∧
      Function.Injective (Function.uncurry cb423Mix.subblockVector) ∧
      Function.Injective (Function.uncurry cbOfdm43.subblockVector) ∧
      Function.Injective (Function.uncurry cb16M2.subblockVector) ∧
      Function.Injective (Function.uncurry cb16Sig.subblockVector) ∧
      Function.Injective (Function.uncurry cb16Rep.subblockVector) ∧
      Function.Injective (Function.uncurry cb16Mix.subblockVector)) ∧
    ((∀ u d, cbSig.subblockVector u d 3 = 0) ∧
      (∀ u d, cbRep.subblockVector u d 3 = 0) ∧
      (∀ u d, cbMix.subblockVector u d 3 = 0) ∧
      (∀ u d, cb8Sig.subblockVector u d 3 = 0) ∧
      (∀ u d, cb8Rep.subblockVector u d 3 = 0) ∧
      (∀ u d, cb8Mix.subblockVector u d 3 = 0) ∧
      (∀ u d, cb423Sig.subblockVector u d 3 = 0) ∧
      (∀ u d, cb423Rep.subblockVector u d 3 = 0) ∧
      (∀ u d, cb423Mix.subblockVector u d 3 = 0) ∧
      (∀ u d, cb16Sig.subblockVector u d 3 = 0) ∧
      (∀ u d, cb16Rep.subblockVector u d 3 = 0) ∧
      (∀ u d, cb16Mix.subblockVector u d 3 = 0)) ∧
    ((∑ u : Fin G → Fin cbTra41.patternCount, ∑ d : Fin G → Fin cbTra41.dataCount,
        avgSamplePower
          (sefdmModulate α (concatSubblocks fun g ↦ cbTra41.subblockVector (u g) (d g)))) /
        ((cbTra41.patternCount * cbTra41.dataCount : ℝ) ^ G) = 1 ∧
      (∑ u : Fin G → Fin cbMix.patternCount, ∑ d : Fin G → Fin cbMix.dataCount,
        avgSamplePower
          (sefdmModulate α (concatSubblocks fun g ↦ cbMix.subblockVector (u g) (d g)))) /
        ((cbMix.patternCount * cbMix.dataCount : ℝ) ^ G) = 1 ∧
      (∑ u : Fin G → Fin cbOfdm42.patternCount, ∑ d : Fin G → Fin cbOfdm42.dataCount,
        avgSamplePower
          (sefdmModulate α (concatSubblocks fun g ↦ cbOfdm42.subblockVector (u g) (d g)))) /
        ((cbOfdm42.patternCount * cbOfdm42.dataCount : ℝ) ^ G) = 1 ∧
      (∑ u : Fin G → Fin cb8Tra.patternCount, ∑ d : Fin G → Fin cb8Tra.dataCount,
        avgSamplePower
          (sefdmModulate α (concatSubblocks fun g ↦ cb8Tra.subblockVector (u g) (d g)))) /
        ((cb8Tra.patternCount * cb8Tra.dataCount : ℝ) ^ G) = 1 ∧
      (∑ u : Fin G → Fin cb8Mix.patternCount, ∑ d : Fin G → Fin cb8Mix.dataCount,
        avgSamplePower
          (sefdmModulate α (concatSubblocks fun g ↦ cb8Mix.subblockVector (u g) (d g)))) /
        ((cb8Mix.patternCount * cb8Mix.dataCount : ℝ) ^ G) = 1 ∧
      (∑ u : Fin G → Fin cb423Mix.patternCount, ∑ d : Fin G → Fin cb423Mix.dataCount,
        avgSamplePower
          (sefdmModulate α (concatSubblocks fun g ↦ cb423Mix.subblockVector (u g) (d g)))) /
        ((cb423Mix.patternCount * cb423Mix.dataCount : ℝ) ^ G) = 1 ∧
      (∑ u : Fin G → Fin cbOfdm43.patternCount, ∑ d : Fin G → Fin cbOfdm43.dataCount,
        avgSamplePower
          (sefdmModulate α (concatSubblocks fun g ↦ cbOfdm43.subblockVector (u g) (d g)))) /
        ((cbOfdm43.patternCount * cbOfdm43.dataCount : ℝ) ^ G) = 1 ∧
      (∑ u : Fin G → Fin cb16M2.patternCount, ∑ d : Fin G → Fin cb16M2.dataCount,
        avgSamplePower
          (sefdmModulate α (concatSubblocks fun g ↦ cb16M2.subblockVector (u g) (d g)))) /
        ((cb16M2.patternCount * cb16M2.dataCount : ℝ) ^ G) = 1 ∧
      (∑ u : Fin G → Fin cb16Mix.patternCount, ∑ d : Fin G → Fin cb16Mix.dataCount,
        avgSamplePower
          (sefdmModulate α (concatSubblocks fun g ↦ cb16Mix.subblockVector (u g) (d g)))) /
        ((cb16Mix.patternCount * cb16Mix.dataCount : ℝ) ^ G) = 1) := by
  have hB := bpskConstellation_props
  have hQ := qpskConstellation_props
  have h8 := eightQamConstellation_props
  have h16 := sixteenQamConstellation_props
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact traditional41Codebook_injective 2 _ (binaryIndexBits_bijective 2)
      qpskConstellation hQ.2.2
  · exact proposed412SignalingCodebook_injective 2 _ (binaryIndexBits_bijective 2)
      qpskConstellation hQ.2.2 one_ne_zero
  · exact proposed412RepetitionCodebook_injective 2 _ (binaryIndexBits_bijective 2)
      qpskConstellation hQ.2.2
  · exact proposed412MixedCodebook_injective sefdmIm3Qpsk412 2 _ (binaryIndexBits_bijective 2)
      qpskConstellation bpskConstellation bpskConstellation hQ.2.2 hB.2.2 hB.2.2
  · exact traditional42Codebook_injective 4 _ (binaryIndexBits_bijective 4)
      qpskConstellation hQ.2.2
  · exact traditional41Codebook_injective 3 _ (binaryIndexBits_bijective 3)
      eightQamConstellation h8.2.2
  · exact proposed412SignalingCodebook_injective 3 _ (binaryIndexBits_bijective 3)
      eightQamConstellation h8.2.2 one_ne_zero
  · exact proposed412RepetitionCodebook_injective 3 _ (binaryIndexBits_bijective 3)
      eightQamConstellation h8.2.2
  · exact proposed412MixedCodebook_injective sefdmIm3EightQam412 3 _
      (binaryIndexBits_bijective 3) eightQamConstellation qpskConstellation bpskConstellation
      h8.2.2 hQ.2.2 hB.2.2
  · exact proposed423SignalingCodebook_injective 4 _ (binaryIndexBits_bijective 4)
      qpskConstellation hQ.2.2 one_ne_zero
  · exact proposed423RepetitionCodebook_injective 4 _ (binaryIndexBits_bijective 4)
      qpskConstellation hQ.2.2
  · exact proposed423MixedCodebook_injective sefdmIm3Qpsk423 4 _ (binaryIndexBits_bijective 4)
      qpskConstellation bpskConstellation qpskConstellation bpskConstellation
      hQ.2.2 hB.2.2 hQ.2.2 hB.2.2
  · exact traditional43Codebook_injective 6 _ (binaryIndexBits_bijective 6)
      qpskConstellation hQ.2.2
  · exact traditional41Codebook_injective 4 _ (binaryIndexBits_bijective 4)
      sixteenQamConstellation h16.2.2
  · exact proposed412SignalingCodebook_injective 4 _ (binaryIndexBits_bijective 4)
      sixteenQamConstellation h16.2.2 one_ne_zero
  · exact proposed412RepetitionCodebook_injective 4 _ (binaryIndexBits_bijective 4)
      sixteenQamConstellation h16.2.2
  · exact proposed412MixedCodebook_injective sefdmIm3SixteenQam412 4 _
      (binaryIndexBits_bijective 4) sixteenQamConstellation qpskConstellation qpskConstellation
      h16.2.2 hQ.2.2 hQ.2.2
  · exact proposed412SignalingCodebook_guard_zero 2 _ (binaryIndexBits_bijective 2)
      qpskConstellation 1
  · exact proposed412RepetitionCodebook_guard_zero 2 _ (binaryIndexBits_bijective 2)
      qpskConstellation
  · exact proposed412MixedCodebook_guard_zero sefdmIm3Qpsk412 2 _ (binaryIndexBits_bijective 2)
      qpskConstellation bpskConstellation bpskConstellation
  · exact proposed412SignalingCodebook_guard_zero 3 _ (binaryIndexBits_bijective 3)
      eightQamConstellation 1
  · exact proposed412RepetitionCodebook_guard_zero 3 _ (binaryIndexBits_bijective 3)
      eightQamConstellation
  · exact proposed412MixedCodebook_guard_zero sefdmIm3EightQam412 3 _
      (binaryIndexBits_bijective 3) eightQamConstellation qpskConstellation bpskConstellation
  · exact proposed423SignalingCodebook_guard_zero 4 _ (binaryIndexBits_bijective 4)
      qpskConstellation 1
  · exact proposed423RepetitionCodebook_guard_zero 4 _ (binaryIndexBits_bijective 4)
      qpskConstellation
  · exact proposed423MixedCodebook_guard_zero sefdmIm3Qpsk423 4 _ (binaryIndexBits_bijective 4)
      qpskConstellation bpskConstellation qpskConstellation bpskConstellation
  · exact proposed412SignalingCodebook_guard_zero 4 _ (binaryIndexBits_bijective 4)
      sixteenQamConstellation 1
  · exact proposed412RepetitionCodebook_guard_zero 4 _ (binaryIndexBits_bijective 4)
      sixteenQamConstellation
  · exact proposed412MixedCodebook_guard_zero sefdmIm3SixteenQam412 4 _
      (binaryIndexBits_bijective 4) sixteenQamConstellation qpskConstellation qpskConstellation
  · exact expected_traditional41_sefdm_avgSamplePower_eq_one hG 2 _
      (binaryIndexBits_bijective 2) α hQ.2.1 hQ.1
  · exact expected_proposed412Mixed_sefdm_avgSamplePower_eq_one hG sefdmIm3Qpsk412 2 _
      (binaryIndexBits_bijective 2) α hQ.2.1 hB.2.1 hB.2.1 hQ.1 hB.1 hB.1
  · exact expected_traditional42_sefdm_avgSamplePower_eq_one hG 4 _
      (binaryIndexBits_bijective 4) α hQ.2.1 hQ.1
  · exact expected_traditional41_sefdm_avgSamplePower_eq_one hG 3 _
      (binaryIndexBits_bijective 3) α h8.2.1 h8.1
  · exact expected_proposed412Mixed_sefdm_avgSamplePower_eq_one hG sefdmIm3EightQam412 3 _
      (binaryIndexBits_bijective 3) α h8.2.1 hQ.2.1 hB.2.1 h8.1 hQ.1 hB.1
  · exact expected_proposed423Mixed_sefdm_avgSamplePower_eq_one hG sefdmIm3Qpsk423 4 _
      (binaryIndexBits_bijective 4) α hQ.2.1 hB.2.1 hQ.2.1 hB.2.1 hQ.1 hB.1 hQ.1 hB.1
  · exact expected_traditional43_sefdm_avgSamplePower_eq_one hG 6 _
      (binaryIndexBits_bijective 6) α hQ.2.1 hQ.1
  · exact expected_traditional41_sefdm_avgSamplePower_eq_one hG 4 _
      (binaryIndexBits_bijective 4) α h16.2.1 h16.1
  · exact expected_proposed412Mixed_sefdm_avgSamplePower_eq_one hG sefdmIm3SixteenQam412 4 _
      (binaryIndexBits_bijective 4) α h16.2.1 hQ.2.1 hQ.2.1 h16.1 hQ.1 hQ.1

/-! ### Three-path static frequency-selective NB-IoT channel -/

/-- Complex tap coefficient `-0.2532 * exp(i π / 2) = -0.2532 * i` at delay `3 T_s` in the
three-path NB-IoT channel impulse response. -/
noncomputable def nbIotChannelTap2 : ℂ :=
  (-(2532 / 10000 : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi / 2 : ℝ))

@[simp] theorem nbIotChannelTap2_eq :
    nbIotChannelTap2 = (-(2532 / 10000 : ℝ) : ℂ) * Complex.I := by
  rw [nbIotChannelTap2, mul_comm Complex.I]
  congr 1
  rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]

/-- NB-IoT three-path channel delay spread `3 * T_s` equals `1 / 60000` seconds (`16.67 μs`)
at sample rate `1 / T_s = 180 kHz`. -/
theorem nbIot_delaySpread : 3 * (1 / 180000 : ℝ) = 1 / 60000 := by norm_num

/-- Frequency response `H(f T_s) = 0.9137 + 0.3179 exp(-i 4π f T_s) - 0.2532 exp(i π / 2)
exp(-i 6π f T_s)` of the three-path static frequency-selective NB-IoT channel (`180 kHz`
bandwidth, delay spread `3 T_s`), parameterized by normalized frequency `u = f * T_s`. -/
noncomputable def nbIotThreePathFreqResp (u : ℝ) : ℂ :=
  ((9137 / 10000 : ℝ) : ℂ) +
    ((3179 / 10000 : ℝ) : ℂ) * Complex.exp (-Complex.I * (4 * Real.pi * u : ℝ)) +
    nbIotChannelTap2 * Complex.exp (-Complex.I * (6 * Real.pi * u : ℝ))

theorem nbIotThreePathFreqResp_def (u : ℝ) :
    nbIotThreePathFreqResp u =
      ((9137 / 10000 : ℝ) : ℂ) +
        ((3179 / 10000 : ℝ) : ℂ) * Complex.exp (-Complex.I * (4 * Real.pi * u : ℝ)) +
        nbIotChannelTap2 * Complex.exp (-Complex.I * (6 * Real.pi * u : ℝ)) := by rfl

/-- Periodicity `H(u + 1) = H(u)` of the discrete-time channel frequency response in normalized
frequency `u = f * T_s`. -/
theorem nbIotThreePathFreqResp_periodic (u : ℝ) :
    nbIotThreePathFreqResp (u + 1) = nbIotThreePathFreqResp u := by
  rw [nbIotThreePathFreqResp_def, nbIotThreePathFreqResp_def]
  have he4 : Complex.exp (-Complex.I * ((4 * Real.pi * (u + 1) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((4 * Real.pi * u : ℝ) : ℂ)) := by
    rw [show -Complex.I * ((4 * Real.pi * (u + 1) : ℝ) : ℂ) =
        -Complex.I * ((4 * Real.pi * u : ℝ) : ℂ) + ((-2 : ℤ) * (2 * Real.pi * Complex.I)) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have he6 : Complex.exp (-Complex.I * ((6 * Real.pi * (u + 1) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((6 * Real.pi * u : ℝ) : ℂ)) := by
    rw [show -Complex.I * ((6 * Real.pi * (u + 1) : ℝ) : ℂ) =
        -Complex.I * ((6 * Real.pi * u : ℝ) : ℂ) + ((-3 : ℤ) * (2 * Real.pi * Complex.I)) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [he4, he6]

private theorem norm_exp_neg_I_mul_ofReal (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
  rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Sharp uniform magnitude bounds for the three-path static channel frequency response:
`0.3426 ≤ ‖H(u)‖ ≤ 1.4848` for every normalized frequency `u = f T_s`. -/
theorem norm_nbIotThreePathFreqResp_bounds (u : ℝ) :
    (3426 / 10000 : ℝ) ≤ ‖nbIotThreePathFreqResp u‖ ∧
      ‖nbIotThreePathFreqResp u‖ ≤ (14848 / 10000 : ℝ) := by
  have he1 : ‖Complex.exp (-Complex.I * ((4 * Real.pi * u : ℝ) : ℂ))‖ = 1 :=
    norm_exp_neg_I_mul_ofReal (4 * Real.pi * u)
  have he2 : ‖Complex.exp (-Complex.I * ((6 * Real.pi * u : ℝ) : ℂ))‖ = 1 :=
    norm_exp_neg_I_mul_ofReal (6 * Real.pi * u)
  have ht1 : ‖((3179 / 10000 : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((4 * Real.pi * u : ℝ) : ℂ))‖ = 3179 / 10000 := by
    rw [norm_mul, he1, mul_one, Complex.norm_real]; norm_num
  have ht2 : ‖nbIotChannelTap2 *
      Complex.exp (-Complex.I * ((6 * Real.pi * u : ℝ) : ℂ))‖ = 2532 / 10000 := by
    rw [norm_mul, he2, mul_one, nbIotChannelTap2_eq, norm_mul, Complex.norm_I, mul_one,
      norm_neg, Complex.norm_real]
    norm_num
  have ht0 : ‖((9137 / 10000 : ℝ) : ℂ)‖ = 9137 / 10000 := by
    rw [Complex.norm_real]; norm_num
  rw [nbIotThreePathFreqResp_def]
  constructor
  · have htri := norm_add_le
      (((3179 / 10000 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((4 * Real.pi * u : ℝ) : ℂ)))
      (nbIotChannelTap2 * Complex.exp (-Complex.I * ((6 * Real.pi * u : ℝ) : ℂ)))
    have hsum_le :
        ‖((3179 / 10000 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((4 * Real.pi * u : ℝ) : ℂ)) +
          nbIotChannelTap2 * Complex.exp (-Complex.I * ((6 * Real.pi * u : ℝ) : ℂ))‖ ≤
        3179 / 10000 + 2532 / 10000 := by
      calc _ ≤ _ + _ := htri
        _ = 3179 / 10000 + 2532 / 10000 := by rw [ht1, ht2]
    have h1 := norm_sub_le
      (((9137 / 10000 : ℝ) : ℂ) +
        (((3179 / 10000 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((4 * Real.pi * u : ℝ) : ℂ)) +
          nbIotChannelTap2 * Complex.exp (-Complex.I * ((6 * Real.pi * u : ℝ) : ℂ))))
      (((3179 / 10000 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((4 * Real.pi * u : ℝ) : ℂ)) +
        nbIotChannelTap2 * Complex.exp (-Complex.I * ((6 * Real.pi * u : ℝ) : ℂ)))
    rw [add_sub_cancel_right, ht0, ← add_assoc] at h1
    linarith
  · calc ‖((9137 / 10000 : ℝ) : ℂ) +
        ((3179 / 10000 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((4 * Real.pi * u : ℝ) : ℂ)) +
        nbIotChannelTap2 * Complex.exp (-Complex.I * ((6 * Real.pi * u : ℝ) : ℂ))‖
      _ ≤ ‖((9137 / 10000 : ℝ) : ℂ) +
            ((3179 / 10000 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((4 * Real.pi * u : ℝ) : ℂ))‖ +
          ‖nbIotChannelTap2 * Complex.exp (-Complex.I * ((6 * Real.pi * u : ℝ) : ℂ))‖ :=
          norm_add_le _ _
      _ ≤ (‖((9137 / 10000 : ℝ) : ℂ)‖ +
            ‖((3179 / 10000 : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((4 * Real.pi * u : ℝ) : ℂ))‖) +
          ‖nbIotChannelTap2 * Complex.exp (-Complex.I * ((6 * Real.pi * u : ℝ) : ℂ))‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = 14848 / 10000 := by rw [ht0, ht1, ht2]; norm_num

/-- Deep frequency notch verification: at `u = -1 / 4` (corresponding to `-45 kHz` at `1 / T_s =
180 kHz`), `nbIotThreePathFreqResp (-1 / 4)` attains the exact minimum magnitude `0.3426`. -/
theorem norm_nbIotThreePathFreqResp_quarter_notch :
    ‖nbIotThreePathFreqResp (-1 / 4)‖ = (3426 / 10000 : ℝ) := by
  rw [nbIotThreePathFreqResp_def, nbIotChannelTap2_eq]
  have he1 : Complex.exp (-Complex.I * ((4 * Real.pi * (-1 / 4 : ℝ) : ℝ) : ℂ)) = -1 := by
    rw [show (-Complex.I * ((4 * Real.pi * (-1 / 4 : ℝ) : ℝ) : ℂ)) = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
  have he2 : Complex.exp (-Complex.I * ((6 * Real.pi * (-1 / 4 : ℝ) : ℝ) : ℂ)) = -Complex.I := by
    rw [show (-Complex.I * ((6 * Real.pi * (-1 / 4 : ℝ) : ℝ) : ℂ)) =
        (Real.pi + Real.pi / 2) * Complex.I by push_cast; ring,
      add_mul, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]; ring
  rw [he1, he2]
  have hval : ((9137 / 10000 : ℝ) : ℂ) + ((3179 / 10000 : ℝ) : ℂ) * (-1) +
      ((-(2532 / 10000 : ℝ) : ℂ) * Complex.I) * (-Complex.I) =
      ((3426 / 10000 : ℝ) : ℂ) := by
    calc ((9137 / 10000 : ℝ) : ℂ) + ((3179 / 10000 : ℝ) : ℂ) * (-1) +
          ((-(2532 / 10000 : ℝ) : ℂ) * Complex.I) * (-Complex.I)
      _ = ((9137 / 10000 : ℝ) : ℂ) - ((3179 / 10000 : ℝ) : ℂ) +
            ((2532 / 10000 : ℝ) : ℂ) * (Complex.I * Complex.I) := by ring
      _ = ((3426 / 10000 : ℝ) : ℂ) := by rw [Complex.I_mul_I]; norm_num
  rw [hval, Complex.norm_real]; norm_num

/-- By `1`-periodicity, `u = 3 / 4` also attains the exact deep notch `0.3426`. -/
theorem norm_nbIotThreePathFreqResp_three_quarters_notch :
    ‖nbIotThreePathFreqResp (3 / 4)‖ = (3426 / 10000 : ℝ) := by
  rw [show (3 / 4 : ℝ) = (-1 / 4 : ℝ) + 1 by norm_num, nbIotThreePathFreqResp_periodic]
  exact norm_nbIotThreePathFreqResp_quarter_notch

/-- Asymmetric shallow-notch verification: at `u = 1 / 4` (`+45 kHz`), `‖nbIotThreePathFreqResp
(1 / 4)‖ = 0.8490`, strictly above the deep negative-frequency notch `0.3426` at `-45 kHz`. -/
theorem norm_nbIotThreePathFreqResp_shallow_notch :
    ‖nbIotThreePathFreqResp (1 / 4)‖ = (8490 / 10000 : ℝ) := by
  rw [nbIotThreePathFreqResp_def, nbIotChannelTap2_eq]
  have he1 : Complex.exp (-Complex.I * ((4 * Real.pi * (1 / 4 : ℝ) : ℝ) : ℂ)) = -1 := by
    rw [show (-Complex.I * ((4 * Real.pi * (1 / 4 : ℝ) : ℝ) : ℂ)) = -(Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have he2 : Complex.exp (-Complex.I * ((6 * Real.pi * (1 / 4 : ℝ) : ℝ) : ℂ)) = Complex.I := by
    rw [show (-Complex.I * ((6 * Real.pi * (1 / 4 : ℝ) : ℝ) : ℂ)) =
        (Real.pi / 2) * Complex.I + (-1 : ℤ) * (2 * Real.pi * Complex.I) by
      push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_pi_div_two_mul_I]
  rw [he1, he2]
  have hval : ((9137 / 10000 : ℝ) : ℂ) + ((3179 / 10000 : ℝ) : ℂ) * (-1) +
      ((-(2532 / 10000 : ℝ) : ℂ) * Complex.I) * Complex.I =
      ((8490 / 10000 : ℝ) : ℂ) := by
    calc ((9137 / 10000 : ℝ) : ℂ) + ((3179 / 10000 : ℝ) : ℂ) * (-1) +
          ((-(2532 / 10000 : ℝ) : ℂ) * Complex.I) * Complex.I
      _ = ((9137 / 10000 : ℝ) : ℂ) - ((3179 / 10000 : ℝ) : ℂ) -
            ((2532 / 10000 : ℝ) : ℂ) * (Complex.I * Complex.I) := by ring
      _ = ((8490 / 10000 : ℝ) : ℂ) := by rw [Complex.I_mul_I]; norm_num
  rw [hval, Complex.norm_real]; norm_num

/-- Two shallow positive-frequency notches (Section V, Fig. 10): at `u = 1 / 6` (`+30 kHz`) and
`u = 1 / 3` (`+60 kHz`), `‖nbIotThreePathFreqResp (1 / 6)‖ = ‖nbIotThreePathFreqResp (1 / 3)‖`,
strictly between the deep notch `0.3426` (`u = -1 / 4`) and the central positive-frequency local
peak `0.8490` (`u = 1 / 4`). -/
theorem norm_nbIotThreePathFreqResp_two_shallow_notches :
    ‖nbIotThreePathFreqResp (1 / 6)‖ = ‖nbIotThreePathFreqResp (1 / 3)‖ ∧
      (3426 / 10000 : ℝ) < ‖nbIotThreePathFreqResp (1 / 6)‖ ∧
      ‖nbIotThreePathFreqResp (1 / 6)‖ < (8490 / 10000 : ℝ) ∧
      ‖nbIotThreePathFreqResp (-1 / 4)‖ < ‖nbIotThreePathFreqResp (1 / 6)‖ ∧
      ‖nbIotThreePathFreqResp (1 / 6)‖ < ‖nbIotThreePathFreqResp (1 / 4)‖ := by
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have he1_6 : Complex.exp (-Complex.I * ((4 * Real.pi * (1 / 6 : ℝ) : ℝ) : ℂ)) =
      ((-(1 / 2 : ℝ) : ℝ) : ℂ) + ((-(Real.sqrt 3 / 2 : ℝ) : ℝ) : ℂ) * Complex.I := by
    rw [show -Complex.I * ((4 * Real.pi * (1 / 6 : ℝ) : ℝ) : ℂ) =
        ((-(2 * Real.pi / 3 : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, hcos, hsin]
  have he2_6 : Complex.exp (-Complex.I * ((6 * Real.pi * (1 / 6 : ℝ) : ℝ) : ℂ)) = -1 := by
    rw [show -Complex.I * ((6 * Real.pi * (1 / 6 : ℝ) : ℝ) : ℂ) = -(Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have h16 : nbIotThreePathFreqResp (1 / 6) =
      ((15095 / 20000 : ℝ) : ℂ) +
        (((5064 - 3179 * Real.sqrt 3) / 20000 : ℝ) : ℂ) * Complex.I := by
    rw [nbIotThreePathFreqResp_def, nbIotChannelTap2_eq, he1_6, he2_6]
    push_cast; ring
  have he1_3 : Complex.exp (-Complex.I * ((4 * Real.pi * (1 / 3 : ℝ) : ℝ) : ℂ)) =
      ((-(1 / 2 : ℝ) : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [show -Complex.I * ((4 * Real.pi * (1 / 3 : ℝ) : ℝ) : ℂ) =
        (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) + (-1 : ℤ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  have he2_3 : Complex.exp (-Complex.I * ((6 * Real.pi * (1 / 3 : ℝ) : ℝ) : ℂ)) = 1 := by
    rw [show -Complex.I * ((6 * Real.pi * (1 / 3 : ℝ) : ℝ) : ℂ) =
        (-1 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have h13 : nbIotThreePathFreqResp (1 / 3) = star (nbIotThreePathFreqResp (1 / 6)) := by
    rw [nbIotThreePathFreqResp_def, nbIotChannelTap2_eq, he1_3, he2_3, h16]
    simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have hnorm_eq : ‖nbIotThreePathFreqResp (1 / 6)‖ = ‖nbIotThreePathFreqResp (1 / 3)‖ := by
    rw [h13, norm_star]
  have hlow : (3426 / 10000 : ℝ) < ‖nbIotThreePathFreqResp (1 / 6)‖ := by
    have hre : (15095 / 20000 : ℝ) ≤ ‖nbIotThreePathFreqResp (1 / 6)‖ := by
      have hre_eq : (nbIotThreePathFreqResp (1 / 6)).re = 15095 / 20000 := by
        rw [h16]; simp
      exact hre_eq ▸ Complex.re_le_norm (nbIotThreePathFreqResp (1 / 6))
    linarith
  have hsqrt_gt : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt_lt : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have him_abs : |(5064 - 3179 * Real.sqrt 3) / 20000| < 1885 / 20000 := by
    rw [abs_lt]; constructor <;> linarith
  have hhigh : ‖nbIotThreePathFreqResp (1 / 6)‖ < (8490 / 10000 : ℝ) := by
    rw [h16]
    calc ‖((15095 / 20000 : ℝ) : ℂ) +
          (((5064 - 3179 * Real.sqrt 3) / 20000 : ℝ) : ℂ) * Complex.I‖
      _ ≤ ‖((15095 / 20000 : ℝ) : ℂ)‖ +
            ‖(((5064 - 3179 * Real.sqrt 3) / 20000 : ℝ) : ℂ) * Complex.I‖ :=
          norm_add_le _ _
      _ = 15095 / 20000 + |(5064 - 3179 * Real.sqrt 3) / 20000| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      _ < 15095 / 20000 + 1885 / 20000 := by linarith
      _ = 8490 / 10000 := by norm_num
  refine ⟨hnorm_eq, hlow, hhigh, ?_, ?_⟩
  · rwa [norm_nbIotThreePathFreqResp_quarter_notch]
  · rwa [norm_nbIotThreePathFreqResp_shallow_notch]

/-! ### LLR computational complexity, codebook bridge, and end-to-end system witness -/

/-- Exact LLR computational complexity `(U * M' ^ K_A') / L`
(`Ψ` metric evaluations per coded bit). -/
noncomputable def llrComplexity (L U M' K_A' : ℕ) : ℝ :=
  (U : ℝ) * (M' : ℝ) ^ K_A' / (L : ℝ)

/-- Rounded-up integer LLR complexity `⌈llrComplexity L U M' K_A'⌉₊`. -/
noncomputable def llrComplexityCeil (L U M' K_A' : ℕ) : ℕ :=
  Nat.ceil (llrComplexity L U M' K_A')

theorem llrComplexity_def (L U M' K_A' : ℕ) :
    llrComplexity L U M' K_A' = (U : ℝ) * (M' : ℝ) ^ K_A' / (L : ℝ) := by rfl

/-- Exact exponential scaling theorem: for fixed `L > 0`, `U > 0`, and modulation cardinality
`M' > 1`, `llrComplexity L U M' K_A'` is strictly increasing in `K_A'`. -/
theorem llrComplexity_strictMono_K_A {L U M' : ℕ} (hL : 0 < L) (hU : 0 < U) (hM : 1 < M') :
    StrictMono (fun K_A' ↦ llrComplexity L U M' K_A') := by
  intro a b hab
  dsimp only
  rw [llrComplexity_def, llrComplexity_def]
  have hM_gt : (1 : ℝ) < (M' : ℝ) := by exact_mod_cast hM
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hM_gt hab) (by positivity)) (by positivity)

/-- Bridge connecting `SubblockCodebook.psiEvalsPerCodedBit` to `llrComplexity (2 + L₂) 4 M_A K_A'`
for all nine instantiated codebook families (`[4,1]`, `[4,2]`, `[4,3]`, `[4,(1,2)]`, and
`[4,(2,3)]`). -/
theorem codebooks_psiEvalsPerCodedBit_eq_llrComplexity :
    (∀ {M : ℕ} (L₂ : ℕ) (db : Fin M → Fin L₂ → ZMod 2) (hdb : Function.Bijective db)
      (Υ : Constellation M),
      (traditional41Codebook L₂ db hdb Υ).psiEvalsPerCodedBit = llrComplexity (2 + L₂) 4 M 1) ∧
    (∀ {M : ℕ} (L₂ : ℕ) (db : Fin (M ^ 2) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db)
      (Υ : Constellation M),
      (traditional42Codebook L₂ db hdb Υ).psiEvalsPerCodedBit = llrComplexity (2 + L₂) 4 M 2) ∧
    (∀ {M : ℕ} (L₂ : ℕ) (db : Fin (M ^ 3) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db)
      (Υ : Constellation M),
      (traditional43Codebook L₂ db hdb Υ).psiEvalsPerCodedBit = llrComplexity (2 + L₂) 4 M 3) ∧
    (∀ {M : ℕ} (L₂ : ℕ) (db : Fin M → Fin L₂ → ZMod 2) (hdb : Function.Bijective db)
      (Υ : Constellation M) (sig : ℂ),
      (proposed412SignalingCodebook L₂ db hdb Υ sig).psiEvalsPerCodedBit =
        llrComplexity (2 + L₂) 4 M 1) ∧
    (∀ {M : ℕ} (L₂ : ℕ) (db : Fin M → Fin L₂ → ZMod 2) (hdb : Function.Bijective db)
      (Υ : Constellation M),
      (proposed412RepetitionCodebook L₂ db hdb Υ).psiEvalsPerCodedBit =
        llrComplexity (2 + L₂) 4 M 1) ∧
    (∀ (p : SefdmIm3Params412) (L₂ : ℕ) (db : Fin p.M_A → Fin L₂ → ZMod 2)
      (hdb : Function.Bijective db) (Υ_A : Constellation p.M_A) (Υ_B : Constellation p.M_B)
      (Υ_C : Constellation p.M_C),
      (proposed412MixedCodebook p L₂ db hdb Υ_A Υ_B Υ_C).psiEvalsPerCodedBit =
        llrComplexity (2 + L₂) 4 p.M_A 1) ∧
    (∀ {M : ℕ} (L₂ : ℕ) (db : Fin (M ^ 2) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db)
      (Υ : Constellation M) (sig : ℂ),
      (proposed423SignalingCodebook L₂ db hdb Υ sig).psiEvalsPerCodedBit =
        llrComplexity (2 + L₂) 4 M 2) ∧
    (∀ {M : ℕ} (L₂ : ℕ) (db : Fin (M ^ 2) → Fin L₂ → ZMod 2) (hdb : Function.Bijective db)
      (Υ : Constellation M),
      (proposed423RepetitionCodebook L₂ db hdb Υ).psiEvalsPerCodedBit =
        llrComplexity (2 + L₂) 4 M 2) ∧
    (∀ (p : SefdmIm3Params423) (L₂ : ℕ) (db : Fin (p.M_A ^ 2) → Fin L₂ → ZMod 2)
      (hdb : Function.Bijective db) (Υ_A : Constellation p.M_A) (Υ_B : Constellation p.M_B)
      (Υ_C : Constellation p.M_C) (Υ_D : Constellation p.M_D),
      (proposed423MixedCodebook p L₂ db hdb Υ_A Υ_B Υ_C Υ_D).psiEvalsPerCodedBit =
        llrComplexity (2 + L₂) 4 p.M_A 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp [SubblockCodebook.psiEvalsPerCodedBit_def, llrComplexity_def]

/-- Exact rational and integer-ceiling LLR computational complexities across all five rows:
`[4,1]/[4,(1,2)]` QPSK (`4`), 8QAM (`32/5`, ceiling `7`), 16QAM (`32/3`, ceiling `11`),
`[4,2]/[4,(2,3)]` QPSK (`32/3`, ceiling `11`), and `[4,3]` QPSK (`32`). -/
theorem table5_complexity_values :
    llrComplexity 4 4 4 1 = 4 ∧ llrComplexityCeil 4 4 4 1 = 4 ∧
    llrComplexity 5 4 8 1 = 32 / 5 ∧ llrComplexityCeil 5 4 8 1 = 7 ∧
    llrComplexity 6 4 16 1 = 32 / 3 ∧ llrComplexityCeil 6 4 16 1 = 11 ∧
    llrComplexity 6 4 4 2 = 32 / 3 ∧ llrComplexityCeil 6 4 4 2 = 11 ∧
    llrComplexity 8 4 4 3 = 32 ∧ llrComplexityCeil 8 4 4 3 = 32 := by
  have h4 : llrComplexity 4 4 4 1 = 4 := by rw [llrComplexity_def]; norm_num
  have h5 : llrComplexity 5 4 8 1 = 32 / 5 := by rw [llrComplexity_def]; norm_num
  have h6a : llrComplexity 6 4 16 1 = 32 / 3 := by rw [llrComplexity_def]; norm_num
  have h6b : llrComplexity 6 4 4 2 = 32 / 3 := by rw [llrComplexity_def]; norm_num
  have h8 : llrComplexity 8 4 4 3 = 32 := by rw [llrComplexity_def]; norm_num
  refine ⟨h4, ?_, h5, ?_, h6a, ?_, h6b, ?_, h8, ?_⟩
  · rw [llrComplexityCeil, h4]; exact Nat.ceil_natCast 4
  · rw [llrComplexityCeil, h5, Nat.ceil_eq_iff (by norm_num)]; norm_num
  · rw [llrComplexityCeil, h6a, Nat.ceil_eq_iff (by norm_num)]; norm_num
  · rw [llrComplexityCeil, h6b, Nat.ceil_eq_iff (by norm_num)]; norm_num
  · rw [llrComplexityCeil, h8]; exact Nat.ceil_natCast 32

/-- At spectral efficiency `2` bit/s/Hz (`1` bit/s/Hz coded), the proposed `[4, (1, 2)]` 8QAM
codebook achieves strictly lower LLR complexity (`32 / 5`, ceiling `7`) than the `[4, 2]` QPSK
baseline (`32 / 3`, ceiling `11`). -/
theorem proposed412_complexity_lt_42_at_se2 :
    (proposed412RepetitionCodebook 3 (binaryIndexBits 3 8) (binaryIndexBits_bijective 3)
      eightQamConstellation).psiEvalsPerCodedBit <
    (traditional42Codebook 4 (binaryIndexBits 4 (4 ^ 2)) (binaryIndexBits_bijective 4)
      qpskConstellation).psiEvalsPerCodedBit := by
  rw [codebooks_psiEvalsPerCodedBit_eq_llrComplexity.2.2.2.2.1,
    codebooks_psiEvalsPerCodedBit_eq_llrComplexity.2.1,
    table5_complexity_values.2.2.1, table5_complexity_values.2.2.2.2.2.2.1]
  norm_num

/-- At spectral efficiencies `2.2` and `2.5` bit/s/Hz (`1.1` and `1.25` bit/s/Hz coded), the
proposed `[4, (1, 2)]` 16QAM codebooks achieve a `3×` reduction in LLR complexity (`32 / 3`,
ceiling `11`) relative to the `[4, 3]` QPSK baseline (`32`). -/
theorem proposed412_complexity_lt_43_at_se22_25 :
    let cb16 := proposed412MixedCodebook sefdmIm3SixteenQam412 4
      (binaryIndexBits 4 sefdmIm3SixteenQam412.M_A) (binaryIndexBits_bijective 4)
      sixteenQamConstellation qpskConstellation qpskConstellation
    let cb43 := traditional43Codebook 6 (binaryIndexBits 6 (4 ^ 3)) (binaryIndexBits_bijective 6)
      qpskConstellation
    3 * cb16.psiEvalsPerCodedBit = cb43.psiEvalsPerCodedBit ∧
      cb16.psiEvalsPerCodedBit < cb43.psiEvalsPerCodedBit := by
  intro cb16 cb43
  have h16 := codebooks_psiEvalsPerCodedBit_eq_llrComplexity.2.2.2.2.2.1 sefdmIm3SixteenQam412 4
    (binaryIndexBits 4 sefdmIm3SixteenQam412.M_A) (binaryIndexBits_bijective 4)
    sixteenQamConstellation qpskConstellation qpskConstellation
  have h43 := codebooks_psiEvalsPerCodedBit_eq_llrComplexity.2.2.1 6
    (binaryIndexBits 6 (4 ^ 3)) (binaryIndexBits_bijective 6) qpskConstellation
  change 3 * (proposed412MixedCodebook sefdmIm3SixteenQam412 4
      (binaryIndexBits 4 sefdmIm3SixteenQam412.M_A) (binaryIndexBits_bijective 4)
      sixteenQamConstellation qpskConstellation qpskConstellation).psiEvalsPerCodedBit =
    (traditional43Codebook 6 (binaryIndexBits 6 (4 ^ 3)) (binaryIndexBits_bijective 6)
      qpskConstellation).psiEvalsPerCodedBit ∧
    (proposed412MixedCodebook sefdmIm3SixteenQam412 4
      (binaryIndexBits 4 sefdmIm3SixteenQam412.M_A) (binaryIndexBits_bijective 4)
      sixteenQamConstellation qpskConstellation qpskConstellation).psiEvalsPerCodedBit <
    (traditional43Codebook 6 (binaryIndexBits 6 (4 ^ 3)) (binaryIndexBits_bijective 6)
      qpskConstellation).psiEvalsPerCodedBit
  rw [h16, h43, sefdmIm3SixteenQam412_M_A,
    table5_complexity_values.2.2.2.2.1, table5_complexity_values.2.2.2.2.2.2.2.2.1]
  constructor <;> norm_num

/-- End-to-end intended-domain NB-IoT coded SEFDM-IM theorem at the benchmark system parameters
`N = 12` (`G = 3` subblocks of size `K = 4`), `α = 3 / 5`, `N₀ = 1`:
1. Rate-`1/2` parity-check encoders for index bits (`3 → 6`) and data bits (`12 → 24`) generate
   zero-syndrome codewords with `codingRate = 1 / 2`.
2. `sixteenQamConstellation` and `qpskConstellation` are unit-energy, zero-mean, and have no
   zero symbol.
3. Guard-constrained `[4, (1, 2)]` `SEFDM-IM-3` (`proposed412MixedCodebook`) and `SEFDM-IM-2`
   (`proposed412RepetitionCodebook`) codebooks are noiselessly injective, vanish on every guard
   subcarrier `ρ = 3`, and enforce inter-subblock active-carrier spacing `≥ 2` across all
   `G = 3` subblocks.
4. `sefdmCorrelationMatrix 12 (3 / 5)` is non-orthogonal (`≠ 1`) with strict ICI magnitude
   reduction from subcarrier separation `1` to `2`, and `cbMix` achieves unit expected SEFDM
   time-domain sample power (`= 1`) across `G = 3` subblocks.
5. `subblockJointMeasure` on `sefdmSubblockCorrelationMatrix 3 4 (3 / 5)` is a genuine
   probability measure, matched-filter demodulation has law `CN(C12 *ᵥ S, C12)`, and Mathlib's
   `MeasureTheory.llr` between conditional index-bit laws equals `indexBitLLR` a.e.
6. Coded spectral efficiency equals `5 / 4 = 1.25` bit/s/Hz (`2.5` uncoded), with a `3×` LLR
   complexity reduction (`32 / 3` vs `32`) over the `[4, 3]` QPSK baseline. -/
theorem nbIotCodedSefdmIm_endToEnd_nonvacuity
    (b₁ : Fin 3 → ZMod 2) (b₂ : Fin 12 → ZMod 2)
    (u : Fin 3 → Fin 4) (ρ₁ ρ₂ : Fin 4) {g₁ g₂ : Fin 3} (hg : g₁ ≠ g₂)
    (hρ₁ : table2Patterns (u g₁) ρ₁ = 1) (hρ₂ : table2Patterns (u g₂) ρ₂ = 1) :
    let encIdx := halfRateEncoder 3
    let encData := halfRateEncoder 12
    let cbMix := proposed412MixedCodebook sefdmIm3SixteenQam412 4
      (binaryIndexBits 4 sefdmIm3SixteenQam412.M_A) (binaryIndexBits_bijective 4)
      sixteenQamConstellation qpskConstellation qpskConstellation
    let cbRep := proposed412RepetitionCodebook 4 (binaryIndexBits 4 16)
      (binaryIndexBits_bijective 4) sixteenQamConstellation
    let cb43 := traditional43Codebook 6 (binaryIndexBits 6 (4 ^ 3))
      (binaryIndexBits_bijective 6) qpskConstellation
    let C12 := sefdmCorrelationMatrix 12 (3 / 5)
    let C4 := sefdmSubblockCorrelationMatrix 3 4 (3 / 5)
    (encIdx.parityCheckMatrix *ᵥ encIdx.encode b₁ = 0 ∧ codingRate encIdx = 1 / 2) ∧
    (encData.parityCheckMatrix *ᵥ encData.encode b₂ = 0 ∧ codingRate encData = 1 / 2) ∧
    (sixteenQamConstellation.IsUnitEnergy ∧ sixteenQamConstellation.IsZeroMean ∧
      sixteenQamConstellation.HasNoZeroSymbol) ∧
    Function.Injective (Function.uncurry cbMix.subblockVector) ∧
    Function.Injective (Function.uncurry cbRep.subblockVector) ∧
    (∀ u₀ d₀, cbMix.subblockVector u₀ d₀ 3 = 0) ∧
    2 ≤ ((subblockIndex 3 4 g₁ ρ₁).1 - (subblockIndex 3 4 g₂ ρ₂).1 : ℤ).natAbs ∧
    C12 ≠ 1 ∧
    (∀ {k₁ k₂ m₁ m₂ : Fin 12},
      (k₂.1 : ℤ) - (k₁.1 : ℤ) = 1 → (m₂.1 : ℤ) - (m₁.1 : ℤ) = 2 →
      ‖C12 m₁ m₂‖ < ‖C12 k₁ k₂‖) ∧
    (∑ u₀ : Fin 3 → Fin cbMix.patternCount, ∑ d₀ : Fin 3 → Fin cbMix.dataCount,
      avgSamplePower
        (sefdmModulate (3 / 5) (concatSubblocks fun g ↦ cbMix.subblockVector (u₀ g) (d₀ g)))) /
      ((cbMix.patternCount * cbMix.dataCount : ℝ) ^ 3) = 1 ∧
    MeasureTheory.IsProbabilityMeasure (subblockJointMeasure cbMix 1 C4) ∧
    (∀ S : Fin 12 → ℂ,
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((1 : ℂ) • 1)).map
          (fun W ↦ matchedFilterDemod (3 / 5) (awgnReceived (sefdmModulate (3 / 5) S) W)) =
        TauCeti.Probability.properComplexGaussianMeasure (C12.mulVec S) ((1 : ℂ) • C12)) ∧
    (∀ l : Fin 2,
      MeasureTheory.llr
          (indexBitCondMeasure cbMix 1 C4 l 0) (indexBitCondMeasure cbMix 1 C4 l 1)
        =ᵐ[MeasureTheory.volume] fun R ↦ indexBitLLR cbMix 1 C4 R l) ∧
    cbMix.spectralEfficiency (3 / 5) (codingRate encIdx) = 5 / 4 ∧
    3 * cbMix.psiEvalsPerCodedBit = cb43.psiEvalsPerCodedBit := by
  intro encIdx encData cbMix cbRep cb43 C12 C4
  have h16 := sixteenQamConstellation_props
  have hQ := qpskConstellation_props
  have hrIdx : codingRate encIdx = 1 / 2 :=
    codingRate_systematicParityCheckEncoder_half (by omega) _
  have hrData : codingRate encData = 1 / 2 :=
    codingRate_systematicParityCheckEncoder_half (by omega) _
  refine ⟨⟨encIdx.mulVec_encode_eq_zero b₁, hrIdx⟩,
    ⟨encData.mulVec_encode_eq_zero b₂, hrData⟩, h16, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact proposed412MixedCodebook_injective sefdmIm3SixteenQam412 4
      (binaryIndexBits 4 sefdmIm3SixteenQam412.M_A) (binaryIndexBits_bijective 4)
      sixteenQamConstellation qpskConstellation qpskConstellation h16.2.2 hQ.2.2 hQ.2.2
  · exact proposed412RepetitionCodebook_injective 4 (binaryIndexBits 4 16)
      (binaryIndexBits_bijective 4) sixteenQamConstellation h16.2.2
  · intro u₀ d₀
    exact proposed412MixedCodebook_guard_zero sefdmIm3SixteenQam412 4
      (binaryIndexBits 4 sefdmIm3SixteenQam412.M_A) (binaryIndexBits_bijective 4)
      sixteenQamConstellation qpskConstellation qpskConstellation u₀ d₀
  · exact natAbs_sub_subblockIndex_ge_two_of_guard (by omega) (fun g ↦ table2Patterns (u g))
      (fun g ↦ table2Patterns_guard.1 (u g)) hg hρ₁ hρ₂
  · intro hC
    have h01 := congrFun (congrFun hC ⟨0, by omega⟩) ⟨1, by omega⟩
    rw [Matrix.one_apply_ne (by decide : (⟨0, by omega⟩ : Fin 12) ≠ ⟨1, by omega⟩)] at h01
    have hnorm := congrArg norm h01
    rw [norm_zero, norm_sefdmCorrelationMatrix_eq_sin_ratio (by norm_num) (by norm_num)
      (by decide : (⟨0, by omega⟩ : Fin 12) ≠ ⟨1, by omega⟩)] at hnorm
    have hsin1 : 0 < |Real.sin (Real.pi * (3 / 5) * ((0 : ℕ) - (1 : ℕ)))| := by
      rw [show (Real.pi * (3 / 5 : ℝ) * (((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ))) =
          -(3 * Real.pi / 5) by norm_num; ring, Real.sin_neg, abs_neg]
      exact abs_pos.mpr
        (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
    have hsin2 : 0 < (12 : ℝ) * |Real.sin (Real.pi * (3 / 5) * ((0 : ℕ) - (1 : ℕ)) / 12)| := by
      rw [show (Real.pi * (3 / 5 : ℝ) * (((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 12) =
          -(Real.pi / 20) by norm_num; ring, Real.sin_neg, abs_neg]
      refine mul_pos (by norm_num) (abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by nlinarith [Real.pi_pos])).ne')
    exact (div_pos hsin1 hsin2).ne' hnorm
  · intro k₁ k₂ m₁ m₂ hk hm
    exact norm_sefdmCorrelationMatrix_sep_two_lt_sep_one_nbIot (by simp) hk hm
  · exact expected_proposed412Mixed_sefdm_avgSamplePower_eq_one (by omega)
      sefdmIm3SixteenQam412 4 (binaryIndexBits 4 sefdmIm3SixteenQam412.M_A)
      (binaryIndexBits_bijective 4) (3 / 5) h16.2.1 hQ.2.1 hQ.2.1 h16.1 hQ.1 hQ.1
  · exact isProbabilityMeasure_subblockJointMeasure cbMix one_pos C4
  · intro S
    exact matchedFilterDemod_law (N := 12) (3 / 5) zero_le_one S
  · intro l
    exact llr_indexBitCondMeasure_ae_eq cbMix one_pos C4 l
  · simp [codedSpectralEfficiency_def]; norm_num
  · exact proposed412_complexity_lt_43_at_se22_25.1

/-- Unconditional zero-hypothesis existential witness inhabiting all hypotheses and conclusions
of `nbIotCodedSefdmIm_endToEnd_nonvacuity` on explicit non-degenerate NB-IoT inputs. -/
theorem nbIotCodedSefdmIm_witness :
    ∃ (b₁ : Fin 3 → ZMod 2) (b₂ : Fin 12 → ZMod 2) (u : Fin 3 → Fin 4)
      (g₁ g₂ : Fin 3) (ρ₁ ρ₂ : Fin 4),
      g₁ ≠ g₂ ∧
      table2Patterns (u g₁) ρ₁ = 1 ∧
      table2Patterns (u g₂) ρ₂ = 1 ∧
      let encIdx := halfRateEncoder 3
      let encData := halfRateEncoder 12
      let cbMix := proposed412MixedCodebook sefdmIm3SixteenQam412 4
        (binaryIndexBits 4 sefdmIm3SixteenQam412.M_A) (binaryIndexBits_bijective 4)
        sixteenQamConstellation qpskConstellation qpskConstellation
      let cbRep := proposed412RepetitionCodebook 4 (binaryIndexBits 4 16)
        (binaryIndexBits_bijective 4) sixteenQamConstellation
      let cb43 := traditional43Codebook 6 (binaryIndexBits 6 (4 ^ 3))
        (binaryIndexBits_bijective 6) qpskConstellation
      let C12 := sefdmCorrelationMatrix 12 (3 / 5)
      let C4 := sefdmSubblockCorrelationMatrix 3 4 (3 / 5)
      (encIdx.parityCheckMatrix *ᵥ encIdx.encode b₁ = 0 ∧ codingRate encIdx = 1 / 2) ∧
      (encData.parityCheckMatrix *ᵥ encData.encode b₂ = 0 ∧ codingRate encData = 1 / 2) ∧
      (sixteenQamConstellation.IsUnitEnergy ∧ sixteenQamConstellation.IsZeroMean ∧
        sixteenQamConstellation.HasNoZeroSymbol) ∧
      Function.Injective (Function.uncurry cbMix.subblockVector) ∧
      Function.Injective (Function.uncurry cbRep.subblockVector) ∧
      (∀ u₀ d₀, cbMix.subblockVector u₀ d₀ 3 = 0) ∧
      2 ≤ ((subblockIndex 3 4 g₁ ρ₁).1 - (subblockIndex 3 4 g₂ ρ₂).1 : ℤ).natAbs ∧
      C12 ≠ 1 ∧
      (∀ {k₁ k₂ m₁ m₂ : Fin 12},
        (k₂.1 : ℤ) - (k₁.1 : ℤ) = 1 → (m₂.1 : ℤ) - (m₁.1 : ℤ) = 2 →
        ‖C12 m₁ m₂‖ < ‖C12 k₁ k₂‖) ∧
      (∑ u₀ : Fin 3 → Fin cbMix.patternCount, ∑ d₀ : Fin 3 → Fin cbMix.dataCount,
        avgSamplePower
          (sefdmModulate (3 / 5) (concatSubblocks fun g ↦ cbMix.subblockVector (u₀ g) (d₀ g)))) /
        ((cbMix.patternCount * cbMix.dataCount : ℝ) ^ 3) = 1 ∧
      MeasureTheory.IsProbabilityMeasure (subblockJointMeasure cbMix 1 C4) ∧
      (∀ S : Fin 12 → ℂ,
        (TauCeti.Probability.properComplexGaussianMeasure 0 ((1 : ℂ) • 1)).map
            (fun W ↦ matchedFilterDemod (3 / 5) (awgnReceived (sefdmModulate (3 / 5) S) W)) =
          TauCeti.Probability.properComplexGaussianMeasure (C12.mulVec S) ((1 : ℂ) • C12)) ∧
      (∀ l : Fin 2,
        MeasureTheory.llr
            (indexBitCondMeasure cbMix 1 C4 l 0) (indexBitCondMeasure cbMix 1 C4 l 1)
          =ᵐ[MeasureTheory.volume] fun R ↦ indexBitLLR cbMix 1 C4 R l) ∧
      cbMix.spectralEfficiency (3 / 5) (codingRate encIdx) = 5 / 4 ∧
      3 * cbMix.psiEvalsPerCodedBit = cb43.psiEvalsPerCodedBit := by
  let b₁ : Fin 3 → ZMod 2 := ![1, 0, 1]
  let b₂ : Fin 12 → ZMod 2 := fun i ↦ if i.1 % 2 = 0 then 1 else 0
  let u : Fin 3 → Fin 4 := ![1, 0, 2]
  have hg : (0 : Fin 3) ≠ 1 := by decide
  have hρ₁ : table2Patterns (u 0) 2 = 1 := by decide
  have hρ₂ : table2Patterns (u 1) 0 = 1 := by decide
  exact ⟨b₁, b₂, u, 0, 1, 2, 0, hg, hρ₁, hρ₂,
    nbIotCodedSefdmIm_endToEnd_nonvacuity b₁ b₂ u 2 0 hg hρ₁ hρ₂⟩

end Papers.arxiv_2204_08213
