module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Menghuai Xu, Jiang Zhu, Jun Fang, Ning
   Zhang, Zhiwei Xu, "CFAR based NOMP for Line Spectral Estimation and Detection",
   arXiv:2210.10302 (v1), https://arxiv.org/abs/2210.10302. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10302.DetectionAnalysis
public import Papers.arxiv_2210_10302.FalseAlarmAnalysis
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Counterexamples and Repaired Statements (`arXiv:2210.10302v1`)

This module formalizes compiling counterexamples on genuine complex AWGN, exponential, and
order-statistic probability spaces for the three mathematical discrepancies in
`single12.tex` (`arXiv:2210.10302v1`), alongside their repaired
counterparts, proved in Lean with standard Lean axioms:

1. **Test-reference independence in CA-CFAR false alarm analysis** (Section III-A, Proposition 1,
   eqs. (19)–(20), and Section III-C1 / Appendix A, eq. (52) and eqs. (59)–(63)): deriving
   $\bar{\mathrm{P}}_{\mathrm{FA}} = \mathrm{caFalseAlarmSum}\, N\, N_r\, \alpha$ requires
   statistical independence between the $N$ DFT test cells and the $N_r$ reference cells, not
   merely the marginal $\mathrm{Gamma}(N_r, N_r / (\alpha \sigma^2))$ threshold law of eq. (18).
   Including explicit test-reference independence (`proposition1_caFalseAlarm`) recovers the exact
   formula.
2. **OS-CFAR threshold density parameterization** (Section III-A, Remark 3, eq. (36)): eq. (36)
   writes the OS-CFAR threshold density using the total DFT cell count $N$ rather than the
   reference-window size $N_r$ and omits the noise variance $\sigma^2$. Substituting the unscaled
   formula into eq. (26) violates $\sigma^2$-invariance and disagrees with the repaired
   `osFalseAlarmIntegral` (which satisfies `osFalseAlarmIntegral_sigma_invariant`).
3. **Conditional detection probability formula** (Section III-A, eq. (40)): eq. (40) omits a
   factor of $2$ in the intermediate event probability and writes $x^2$ instead of $|x|^2$ in the
   first argument of $Q_1$, whereas `condDetectionProb` uses
   $2 N |x|^2 |\beta_{\hat{\mathbf{n}}}|^2 / \sigma^2$.

## Main declarations

- `Papers.arxiv_2210_10302.proposition1_marginalOnly_counterexample`,
  `Papers.arxiv_2210_10302.proposition1_sameSpectrum_half_counterexample`,
  `Papers.arxiv_2210_10302.proposition1_sameSpectrum_two_counterexample`.
- `Papers.arxiv_2210_10302.osFalseAlarmSourceIntegral`,
  `Papers.arxiv_2210_10302.osFalseAlarmSourceIntegral_def`,
  `Papers.arxiv_2210_10302.osThresholdPDFReal_source_counterexample_Nr`,
  `Papers.arxiv_2210_10302.osFalseAlarmSourceIntegral_counterexample`,
  `Papers.arxiv_2210_10302.osThresholdPDFReal_errata_summary`.
- `Papers.arxiv_2210_10302.eq42_complex_sq_counterexample`,
  `Papers.arxiv_2210_10302.eq42_missing_factor_two_counterexample`,
  `Papers.arxiv_2210_10302.awgn_errata_canonical_witness`.

## Source correspondence

- `single12.tex` (`arXiv:2210.10302v1`), Section III-A
  (Proposition 1, eqs. (19)–(20); Remark 3, eq. (36); eq. (40)) and Section III-C1 / Appendix A
  (eq. (52), eqs. (59)–(63)).
-/

@[expose] public section

namespace Papers.arxiv_2210_10302

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Nat

local instance : ∀ d : Fin 1, NeZero (![1] d) := fun d ↦ ⟨by fin_cases d; decide⟩
local instance : ∀ d : Fin 1, NeZero (![2] d) := fun d ↦ ⟨by fin_cases d; decide⟩

section Proposition1IndependenceErrata

private lemma fin1_fin2_cases (k : ∀ d : Fin 1, Fin (![2] d)) :
    k = (fun d ↦ ⟨0, by fin_cases d; decide⟩) ∨
      k = (fun d ↦ ⟨1, by fin_cases d; decide⟩) := by
  have hk0 : (k 0).1 < 2 := (k 0).isLt
  have h01 : (k 0).1 = 0 ∨ (k 0).1 = 1 := by omega
  rcases h01 with h0 | h1
  · left; ext d; fin_cases d; exact h0
  · right; ext d; fin_cases d; exact h1

private lemma iIndepFun_fin1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Fin 1 → Ω → ℝ) :
    iIndepFun X P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s f _
  by_cases h0 : (0 : Fin 1) ∈ s
  · have hs : s = {0} := by ext i; fin_cases i; simp [h0]
    rw [hs]; simp
  · have hs : s = ∅ := by ext i; fin_cases i; simp [h0]
    rw [hs]; simp

private lemma ae_ne_of_indep_expMeasure_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : HasLaw X (expMeasure 1) P) (hY : HasLaw Y (expMeasure 1) P)
    (hind : IndepFun X Y P) :
    ∀ᵐ ω ∂P, X ω ≠ Y ω := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hprod := hind.hasLaw_prod hX hY
  have hs_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hzero : P ((fun ω ↦ (X ω, Y ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hprod.aemeasurable hs_meas, hprod.map_eq,
      Measure.prod_apply hs_meas]
    simp [MeasureTheory.measure_singleton]
  exact ae_iff.mpr (by simpa [ne_eq] using hzero)

private lemma prob_two_mul_le_of_indep_expMeasure_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : HasLaw X (expMeasure 1) P) (hY : HasLaw Y (expMeasure 1) P)
    (hind : IndepFun X Y P) :
    P.real {ω | 2 * Y ω ≤ X ω} = 1 / 3 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let X' : Ω → ℝ := hX.aemeasurable.mk X
  let Y' : Ω → ℝ := hY.aemeasurable.mk Y
  have hX'_ae : X =ᵐ[P] X' := hX.aemeasurable.ae_eq_mk
  have hY'_ae : Y =ᵐ[P] Y' := hY.aemeasurable.ae_eq_mk
  have hX' : HasLaw X' (expMeasure 1) P := hX.congr hX'_ae.symm
  have hY' : HasLaw Y' (expMeasure 1) P := hY.congr hY'_ae.symm
  have hind' : IndepFun X' Y' P := hind.congr hX'_ae hY'_ae
  let Z : Fin 1 → Ω → ℝ := fun _ ↦ X'
  let W : Fin 1 → Ω → ℝ := fun _ ↦ Y'
  have hZ_indep : iIndepFun Z P := iIndepFun_fin1 P Z
  have hW_indep : iIndepFun W P := iIndepFun_fin1 P W
  have hZ_law : ∀ i : Fin 1, HasLaw (Z i) (expMeasure (1 / 1)) P := by
    intro i; simpa [Z] using hX'
  have hW_law : ∀ j : Fin 1, HasLaw (W j) (expMeasure (1 / 1)) P := by
    intro j; simpa [W] using hY'
  have hmeas_const : Measurable (fun x : ℝ ↦ fun (_ : Fin 1) ↦ x) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hZW : IndepFun (fun ω i ↦ Z i ω) (fun ω j ↦ W j ω) P :=
    hind'.comp hmeas_const hmeas_const
  have hfa := caFalseAlarmProb_eq_caFalseAlarmSum (N := 1) (Nr := 1)
    one_pos one_pos (by norm_num : (0 : ℝ) < 2) one_pos hZ_indep hZ_law hW_indep hW_law hZW
  have hset : {ω | ((2 : ℝ) / (1 : ℕ)) * ∑ j : Fin 1, W j ω ≤
      Finset.univ.sup' ⟨⟨0, one_pos⟩, Finset.mem_univ _⟩ (fun i ↦ Z i ω)} =
      {ω | 2 * Y' ω ≤ X' ω} := by
    ext ω; simp [Z, W]
  rw [hset] at hfa
  have hae_set : ({ω | 2 * Y ω ≤ X ω} : Set Ω) =ᵐ[P] {ω | 2 * Y' ω ≤ X' ω} := by
    filter_upwards [hX'_ae, hY'_ae] with ω hx hy
    simp [hx, hy]
  have hsum : caFalseAlarmSum 1 1 2 = 1 / 3 := by
    rw [caFalseAlarmSum_def]
    norm_num [Finset.sum_range_succ]
  rw [measureReal_def, measure_congr hae_set, ← measureReal_def]
  exact hfa.trans hsum

/-- On 1D 2-point complex AWGN $\mathcal{Y} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_2)$, using
DFT bin $0$ as a single reference cell yields a threshold
$\hat{T} = \alpha |\tilde{\mathcal{Y}}_0|^2$ with the exact $\mathrm{Gamma}(1, 1/\alpha)$ marginal
law for every $\alpha > 0$, yet at $\alpha = 1$ the resulting false alarm event has probability
$1 \ne 2/3 = \mathrm{caFalseAlarmSum}\, 2\, 1\, 1$. -/
theorem proposition1_marginalOnly_counterexample
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → (∀ d : Fin 1, Fin (![2] d)) → ℂ}
    (hY : HasLaw Y (awgnTensorMeasure 1 ![2] 1) P) :
    (∀ {α : ℝ}, 0 < α →
      HasLaw (fun ω ↦ α * ‖normalizedDFT ![2] (WithLp.toLp 2 (Y ω)) (fun _ ↦ 0)‖ ^ 2)
        (gammaMeasure 1 (1 / α)) P) ∧
      P.real {ω | 1 * ‖normalizedDFT ![2] (WithLp.toLp 2 (Y ω)) (fun _ ↦ 0)‖ ^ 2 ≤
          Finset.univ.sup' Finset.univ_nonempty
            (fun n ↦ ‖normalizedDFT ![2] (WithLp.toLp 2 (Y ω)) n‖ ^ 2)} = 1 ∧
      caFalseAlarmSum 2 1 1 = 2 / 3 ∧
      P.real {ω | 1 * ‖normalizedDFT ![2] (WithLp.toLp 2 (Y ω)) (fun _ ↦ 0)‖ ^ 2 ≤
          Finset.univ.sup' Finset.univ_nonempty
            (fun n ↦ ‖normalizedDFT ![2] (WithLp.toLp 2 (Y ω)) n‖ ^ 2)} ≠
        caFalseAlarmSum 2 1 1 := by
  let _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hZ₀_raw := hasLaw_normSq_normalizedDFT_of_awgn zero_le_one hY (fun _ ↦ 0)
  have hZ₀ : HasLaw (fun ω ↦ ‖normalizedDFT ![2] (WithLp.toLp 2 (Y ω)) (fun _ ↦ 0)‖ ^ 2)
      (expMeasure 1) P := by
    simpa only [one_mul, Measure.map_id'] using hZ₀_raw
  have hprob_eq : P.real {ω | 1 * ‖normalizedDFT ![2] (WithLp.toLp 2 (Y ω)) (fun _ ↦ 0)‖ ^ 2 ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun n ↦ ‖normalizedDFT ![2] (WithLp.toLp 2 (Y ω)) n‖ ^ 2)} = 1 := by
    have huniv : {ω | 1 * ‖normalizedDFT ![2] (WithLp.toLp 2 (Y ω)) (fun _ ↦ 0)‖ ^ 2 ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun n ↦ ‖normalizedDFT ![2] (WithLp.toLp 2 (Y ω)) n‖ ^ 2)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, one_mul, Set.mem_univ, iff_true]
      exact Finset.le_sup' (fun n ↦ ‖normalizedDFT ![2] (WithLp.toLp 2 (Y ω)) n‖ ^ 2)
        (Finset.mem_univ (fun _ ↦ 0))
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
  have hsum_eq : caFalseAlarmSum 2 1 1 = 2 / 3 := by
    rw [caFalseAlarmSum_def]
    norm_num [Finset.sum_range_succ]
  refine ⟨?_, hprob_eq, hsum_eq, ?_⟩
  · intro α hα
    have hscaled := (hasLaw_map (measurable_const_mul α).aemeasurable).comp hZ₀
    rw [TauCeti.Probability.expMeasure_map_const_mul hα] at hscaled
    exact hscaled
  · rw [hprob_eq, hsum_eq]; norm_num

private lemma cfarTestStat_fin2_cases
    (refCells : (∀ d : Fin 1, Fin (![2] d)) → Finset (∀ d : Fin 1, Fin (![2] d)))
    (href0 : refCells (fun d ↦ ⟨0, by fin_cases d; decide⟩) =
      {fun d ↦ ⟨1, by fin_cases d; decide⟩})
    (href1 : refCells (fun d ↦ ⟨1, by fin_cases d; decide⟩) =
      {fun d ↦ ⟨0, by fin_cases d; decide⟩})
    (Y : SignalTensor 1 ![2])
    (hne : ‖normalizedDFT ![2] Y (fun d ↦ ⟨0, by fin_cases d; decide⟩)‖ ^ 2 ≠
      ‖normalizedDFT ![2] Y (fun d ↦ ⟨1, by fin_cases d; decide⟩)‖ ^ 2) :
    (‖normalizedDFT ![2] Y (fun d ↦ ⟨1, by fin_cases d; decide⟩)‖ ^ 2 <
        ‖normalizedDFT ![2] Y (fun d ↦ ⟨0, by fin_cases d; decide⟩)‖ ^ 2 ∧
      cfarTestStat ![2] refCells Y =
        ‖normalizedDFT ![2] Y (fun d ↦ ⟨0, by fin_cases d; decide⟩)‖ ^ 2 /
          ‖normalizedDFT ![2] Y (fun d ↦ ⟨1, by fin_cases d; decide⟩)‖ ^ 2) ∨
    (‖normalizedDFT ![2] Y (fun d ↦ ⟨0, by fin_cases d; decide⟩)‖ ^ 2 <
        ‖normalizedDFT ![2] Y (fun d ↦ ⟨1, by fin_cases d; decide⟩)‖ ^ 2 ∧
      cfarTestStat ![2] refCells Y =
        ‖normalizedDFT ![2] Y (fun d ↦ ⟨1, by fin_cases d; decide⟩)‖ ^ 2 /
          ‖normalizedDFT ![2] Y (fun d ↦ ⟨0, by fin_cases d; decide⟩)‖ ^ 2) := by
  let k₀ : ∀ d : Fin 1, Fin (![2] d) := fun d ↦ ⟨0, by fin_cases d; decide⟩
  let k₁ : ∀ d : Fin 1, Fin (![2] d) := fun d ↦ ⟨1, by fin_cases d; decide⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · right; refine ⟨hlt, ?_⟩
    have hpeak : peakCell ![2] Y = k₁ := by
      rcases fin1_fin2_cases (peakCell ![2] Y) with hp0 | hp1
      · have hle := normSq_normalizedDFT_le_peakCell ![2] Y k₁
        rw [hp0] at hle; exact absurd hlt (not_lt.mpr hle)
      · exact hp1
    have hca : caNoiseVarEst ![2] refCells Y = ‖normalizedDFT ![2] Y k₀‖ ^ 2 := by
      rw [caNoiseVarEst_def, hpeak, href1]
      simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one]; rfl
    rw [cfarTestStat_def, hpeak, hca]
  · left; refine ⟨hgt, ?_⟩
    have hpeak : peakCell ![2] Y = k₀ := by
      rcases fin1_fin2_cases (peakCell ![2] Y) with hp0 | hp1
      · exact hp0
      · have hle := normSq_normalizedDFT_le_peakCell ![2] Y k₀
        rw [hp1] at hle; exact absurd hgt (not_lt.mpr hle)
    have hca : caNoiseVarEst ![2] refCells Y = ‖normalizedDFT ![2] Y k₁‖ ^ 2 := by
      rw [caNoiseVarEst_def, hpeak, href0]
      simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one]; rfl
    rw [cfarTestStat_def, hpeak, hca]

private lemma cfarTestStat_fin2_comp_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → (∀ d : Fin 1, Fin (![2] d)) → ℂ}
    (hY : HasLaw Y (awgnTensorMeasure 1 ![2] 1) P) :
    let k₀ : ∀ d : Fin 1, Fin (![2] d) := fun d ↦ ⟨0, by fin_cases d; decide⟩
    let k₁ : ∀ d : Fin 1, Fin (![2] d) := fun d ↦ ⟨1, by fin_cases d; decide⟩
    let refCells : (∀ d : Fin 1, Fin (![2] d)) → Finset (∀ d : Fin 1, Fin (![2] d)) :=
      fun k ↦ {fun d ↦ ⟨1 - (k d).1, by
        have hk := (k d).isLt; fin_cases d; dsimp at hk ⊢; omega⟩}
    let Z₀ : Ω → ℝ := fun ω ↦ ‖normalizedDFT ![2] (WithLp.toLp 2 (Y ω)) k₀‖ ^ 2
    let Z₁ : Ω → ℝ := fun ω ↦ ‖normalizedDFT ![2] (WithLp.toLp 2 (Y ω)) k₁‖ ^ 2
    HasLaw Z₀ (expMeasure 1) P ∧ HasLaw Z₁ (expMeasure 1) P ∧ IndepFun Z₀ Z₁ P ∧
      ∀ᵐ ω ∂P, 0 < Z₀ ω ∧ 0 < Z₁ ω ∧
        ((Z₁ ω < Z₀ ω ∧
            cfarTestStat ![2] refCells (WithLp.toLp 2 (Y ω)) = Z₀ ω / Z₁ ω) ∨
          (Z₀ ω < Z₁ ω ∧
            cfarTestStat ![2] refCells (WithLp.toLp 2 (Y ω)) = Z₁ ω / Z₀ ω)) := by
  intro k₀ k₁ refCells Z₀ Z₁
  have hk_ne : k₀ ≠ k₁ := by
    intro h; have h0 := congrArg (fun f ↦ (f 0).1) h; simp [k₀, k₁] at h0
  have href0 : refCells k₀ = {k₁} := by
    ext k; simp only [refCells, Finset.mem_singleton, funext_iff]
    exact ⟨fun h d ↦ by fin_cases d; exact Fin.ext (by simpa [k₀, k₁] using congrArg Fin.val (h 0)),
      fun h d ↦ by fin_cases d; exact Fin.ext (by simpa [k₀, k₁] using congrArg Fin.val (h 0))⟩
  have href1 : refCells k₁ = {k₀} := by
    ext k; simp only [refCells, Finset.mem_singleton, funext_iff]
    exact ⟨fun h d ↦ by fin_cases d; exact Fin.ext (by simpa [k₀, k₁] using congrArg Fin.val (h 0)),
      fun h d ↦ by fin_cases d; exact Fin.ext (by simpa [k₀, k₁] using congrArg Fin.val (h 0))⟩
  have hZ₀ : HasLaw Z₀ (expMeasure 1) P := by
    simpa [Z₀, one_mul, Measure.map_id'] using
      hasLaw_normSq_normalizedDFT_of_awgn zero_le_one hY k₀
  have hZ₁ : HasLaw Z₁ (expMeasure 1) P := by
    simpa [Z₁, one_mul, Measure.map_id'] using
      hasLaw_normSq_normalizedDFT_of_awgn zero_le_one hY k₁
  have hind : IndepFun Z₀ Z₁ P :=
    (iIndepFun_normSq_normalizedDFT_of_awgn zero_le_one hY).indepFun hk_ne
  refine ⟨hZ₀, hZ₁, hind, ?_⟩
  filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hZ₀,
    TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hZ₁,
    ae_ne_of_indep_expMeasure_one hZ₀ hZ₁ hind] with ω h0 h1 hne
  exact ⟨h0, h1, cfarTestStat_fin2_cases refCells href0 href1 (WithLp.toLp 2 (Y ω)) hne⟩

/-- On 1D 2-point complex AWGN $\mathcal{Y} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_2)$ with
the complementary DFT bin used as the single reference cell ($N = 2, N_r = 1$), the CA-CFAR test
statistic is at least $1$ almost surely, so at $\alpha = 1/2$ the false alarm probability is
$1 \ne 5/6 = \mathrm{caFalseAlarmSum}\, 2\, 1\, (1/2)$. -/
theorem proposition1_sameSpectrum_half_counterexample
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → (∀ d : Fin 1, Fin (![2] d)) → ℂ}
    (hY : HasLaw Y (awgnTensorMeasure 1 ![2] 1) P) :
    let refCells : (∀ d : Fin 1, Fin (![2] d)) → Finset (∀ d : Fin 1, Fin (![2] d)) :=
      fun k ↦ {fun d ↦ ⟨1 - (k d).1, by
        have hk := (k d).isLt; fin_cases d; dsimp at hk ⊢; omega⟩}
    P.real {ω | (1 / 2 : ℝ) ≤ cfarTestStat ![2] refCells (WithLp.toLp 2 (Y ω))} = 1 ∧
      caFalseAlarmSum 2 1 (1 / 2) = 5 / 6 ∧
      P.real {ω | (1 / 2 : ℝ) ≤ cfarTestStat ![2] refCells (WithLp.toLp 2 (Y ω))} ≠
        caFalseAlarmSum 2 1 (1 / 2) := by
  intro refCells
  let _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  obtain ⟨_, _, _, hae_cases⟩ := cfarTestStat_fin2_comp_ae hY
  have hae : ∀ᵐ ω ∂P, (1 / 2 : ℝ) ≤ cfarTestStat ![2] refCells (WithLp.toLp 2 (Y ω)) := by
    filter_upwards [hae_cases] with ω ⟨h0, h1, hcases⟩
    rcases hcases with ⟨hlt, heq⟩ | ⟨hlt, heq⟩
    · rw [heq]; have hge1 := (one_le_div h1).mpr hlt.le; linarith
    · rw [heq]; have hge1 := (one_le_div h0).mpr hlt.le; linarith
  have hset_ae :
      ({ω | (1 / 2 : ℝ) ≤ cfarTestStat ![2] refCells (WithLp.toLp 2 (Y ω))} : Set Ω) =ᵐ[P]
        Set.univ := by
    filter_upwards [hae] with ω hω
    exact ⟨fun _ ↦ Set.mem_univ ω, fun _ ↦ hω⟩
  have hprob_eq :
      P.real {ω | (1 / 2 : ℝ) ≤ cfarTestStat ![2] refCells (WithLp.toLp 2 (Y ω))} = 1 := by
    rw [measureReal_def, measure_congr hset_ae, measure_univ, ENNReal.toReal_one]
  have hsum_eq : caFalseAlarmSum 2 1 (1 / 2) = 5 / 6 := by
    rw [caFalseAlarmSum_def]
    norm_num [Finset.sum_range_succ]
  refine ⟨hprob_eq, hsum_eq, ?_⟩
  rw [hprob_eq, hsum_eq]; norm_num

/-- On 1D 2-point complex AWGN $\mathcal{Y} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_2)$ with
the complementary DFT bin used as the single reference cell ($N = 2, N_r = 1$), at $\alpha = 2$
the false alarm probability is $2/3 \ne 7/15 = \mathrm{caFalseAlarmSum}\, 2\, 1\, 2$. -/
theorem proposition1_sameSpectrum_two_counterexample
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → (∀ d : Fin 1, Fin (![2] d)) → ℂ}
    (hY : HasLaw Y (awgnTensorMeasure 1 ![2] 1) P) :
    let refCells : (∀ d : Fin 1, Fin (![2] d)) → Finset (∀ d : Fin 1, Fin (![2] d)) :=
      fun k ↦ {fun d ↦ ⟨1 - (k d).1, by
        have hk := (k d).isLt; fin_cases d; dsimp at hk ⊢; omega⟩}
    P.real {ω | (2 : ℝ) ≤ cfarTestStat ![2] refCells (WithLp.toLp 2 (Y ω))} = 2 / 3 ∧
      caFalseAlarmSum 2 1 2 = 7 / 15 ∧
      P.real {ω | (2 : ℝ) ≤ cfarTestStat ![2] refCells (WithLp.toLp 2 (Y ω))} ≠
        caFalseAlarmSum 2 1 2 := by
  intro refCells
  let _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  obtain ⟨hZ₀, hZ₁, hind, hae_cases⟩ := cfarTestStat_fin2_comp_ae hY
  set Z₀ : Ω → ℝ := fun ω ↦ ‖normalizedDFT ![2] (WithLp.toLp 2 (Y ω))
    (fun d ↦ ⟨0, by fin_cases d; decide⟩)‖ ^ 2
  set Z₁ : Ω → ℝ := fun ω ↦ ‖normalizedDFT ![2] (WithLp.toLp 2 (Y ω))
    (fun d ↦ ⟨1, by fin_cases d; decide⟩)‖ ^ 2
  let S₁ : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ 2 * p.2 ≤ p.1}
  let S₂ : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 2 * p.1 ≤ p.2}
  have hS₁ : MeasurableSet S₁ :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le (measurable_snd.const_mul 2) measurable_fst)
  have hS₂ : MeasurableSet S₂ :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le (measurable_fst.const_mul 2) measurable_snd)
  have hdisj : Disjoint S₁ S₂ := by
    refine Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    simp only [S₁, S₂, Set.mem_ofPred_eq] at hp₁ hp₂
    linarith
  have hprod := hind.hasLaw_prod hZ₀ hZ₁
  have hpre_union : P.real ((fun ω ↦ (Z₀ ω, Z₁ ω)) ⁻¹' (S₁ ∪ S₂)) =
      P.real ((fun ω ↦ (Z₀ ω, Z₁ ω)) ⁻¹' S₁) + P.real ((fun ω ↦ (Z₀ ω, Z₁ ω)) ⁻¹' S₂) := by
    have hu : P.real ((fun ω ↦ (Z₀ ω, Z₁ ω)) ⁻¹' (S₁ ∪ S₂)) =
        ((expMeasure 1).prod (expMeasure 1)).real (S₁ ∪ S₂) :=
      hprod.measureReal_eq (hS₁.union hS₂)
    have h1 : P.real ((fun ω ↦ (Z₀ ω, Z₁ ω)) ⁻¹' S₁) =
        ((expMeasure 1).prod (expMeasure 1)).real S₁ :=
      hprod.measureReal_eq hS₁
    have h2 : P.real ((fun ω ↦ (Z₀ ω, Z₁ ω)) ⁻¹' S₂) =
        ((expMeasure 1).prod (expMeasure 1)).real S₂ :=
      hprod.measureReal_eq hS₂
    rw [hu, h1, h2, measureReal_union hdisj hS₂]
  have hset_main : ({ω | (2 : ℝ) ≤ cfarTestStat ![2] refCells (WithLp.toLp 2 (Y ω))} : Set Ω) =ᵐ[P]
      ((fun ω ↦ (Z₀ ω, Z₁ ω)) ⁻¹' (S₁ ∪ S₂)) := by
    filter_upwards [hae_cases] with ω ⟨h0, h1, hcases⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_union, S₁, S₂]
    have h0' : 0 < Z₀ ω := h0
    have h1' : 0 < Z₁ ω := h1
    rcases hcases with ⟨hlt, heq⟩ | ⟨hlt, heq⟩
    · have hlt' : Z₁ ω < Z₀ ω := hlt
      rw [heq, le_div_iff₀ h1']
      refine ⟨fun hle ↦ Or.inl ⟨h1', hle⟩, ?_⟩
      rintro (⟨_, hle⟩ | ⟨_, hle⟩)
      · exact hle
      · exfalso; linarith
    · have hlt' : Z₀ ω < Z₁ ω := hlt
      rw [heq, le_div_iff₀ h0']
      refine ⟨fun hle ↦ Or.inr ⟨h0', hle⟩, ?_⟩
      rintro (⟨_, hle⟩ | ⟨_, hle⟩)
      · exfalso; linarith
      · exact hle
  have hset_S₁ : ((fun ω ↦ (Z₀ ω, Z₁ ω)) ⁻¹' S₁) =ᵐ[P] {ω | 2 * Z₁ ω ≤ Z₀ ω} := by
    filter_upwards [hae_cases] with ω ⟨_, h1, _⟩; simp [S₁, h1]
  have hset_S₂ : ((fun ω ↦ (Z₀ ω, Z₁ ω)) ⁻¹' S₂) =ᵐ[P] {ω | 2 * Z₀ ω ≤ Z₁ ω} := by
    filter_upwards [hae_cases] with ω ⟨h0, _, _⟩; simp [S₂, h0]
  have hm1 : P.real ((fun ω ↦ (Z₀ ω, Z₁ ω)) ⁻¹' S₁) = P.real {ω | 2 * Z₁ ω ≤ Z₀ ω} := by
    rw [measureReal_def, measure_congr hset_S₁, ← measureReal_def]
  have hm2 : P.real ((fun ω ↦ (Z₀ ω, Z₁ ω)) ⁻¹' S₂) = P.real {ω | 2 * Z₀ ω ≤ Z₁ ω} := by
    rw [measureReal_def, measure_congr hset_S₂, ← measureReal_def]
  have hprob_eq :
      P.real {ω | (2 : ℝ) ≤ cfarTestStat ![2] refCells (WithLp.toLp 2 (Y ω))} = 2 / 3 := by
    rw [measureReal_def, measure_congr hset_main, ← measureReal_def, hpre_union,
      hm1, hm2, prob_two_mul_le_of_indep_expMeasure_one hZ₀ hZ₁ hind,
      prob_two_mul_le_of_indep_expMeasure_one hZ₁ hZ₀ hind.symm]
    norm_num
  have hsum_eq : caFalseAlarmSum 2 1 2 = 7 / 15 := by
    rw [caFalseAlarmSum_def]
    norm_num [Finset.sum_range_succ]
  refine ⟨hprob_eq, hsum_eq, ?_⟩
  rw [hprob_eq, hsum_eq]; norm_num

end Proposition1IndependenceErrata

section Remark3OSCFARErrata

/-- OS-CFAR false alarm integral obtained by substituting the unscaled $N$-indexed threshold
density `osThresholdPDFReal N r αOS 1` into the false alarm probability integral. -/
noncomputable def osFalseAlarmSourceIntegral (N r : ℕ) (αOS σSq : ℝ) : ℝ :=
  1 - ∫ t in Set.Ioi (0 : ℝ),
    (1 - Real.exp (-(t / σSq))) ^ N * osThresholdPDFReal N r αOS 1 t

theorem osFalseAlarmSourceIntegral_def (N r : ℕ) (αOS σSq : ℝ) :
    osFalseAlarmSourceIntegral N r αOS σSq =
      1 - ∫ t in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-(t / σSq))) ^ N * osThresholdPDFReal N r αOS 1 t :=
  rfl

private lemma eq_log_two_div_two_of_osThresholdPDFReal_eq {t : ℝ} (ht : 0 ≤ t)
    (heq : osThresholdPDFReal 2 1 1 1 t = osThresholdPDFReal 4 1 1 1 t) :
    t = Real.log 2 / 2 := by
  rw [osThresholdPDFReal_of_nonneg 2 1 1 1 ht, osThresholdPDFReal_of_nonneg 4 1 1 1 ht] at heq
  have hsim : 2 * Real.exp (-t) ^ 2 = 4 * Real.exp (-t) ^ 4 := by simpa using heq
  have hsq : Real.exp (-t) ^ 2 = 1 / 2 := by nlinarith [sq_pos_of_pos (Real.exp_pos (-t))]
  have hexp2t : Real.exp (2 * t) = 2 := by
    have hmul : Real.exp (2 * t) * Real.exp (-t) ^ 2 = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      have harg : 2 * t + (2 : ℕ) * (-t) = 0 := by ring
      rw [harg, Real.exp_zero]
    rw [hsq] at hmul; linarith
  have h2t : 2 * t = Real.log 2 := by
    calc 2 * t = Real.log (Real.exp (2 * t)) := (Real.log_exp (2 * t)).symm
      _ = Real.log 2 := by rw [hexp2t]
  linarith

/-- For $N_r = 2$ i.i.d. $\mathrm{Exp}(1)$ reference cells within an $N = 4$-cell DFT
($N > N_r \ge r = 1, \alpha_{\mathrm{OS}} = 1, \sigma^2 = 1$), the true order-statistic Lebesgue PDF
`osThresholdPDFReal 2 1 1 1` disagrees almost everywhere on $(0, 1)$ with the $N$-indexed formula
`osThresholdPDFReal 4 1 1 1`. -/
theorem osThresholdPDFReal_source_counterexample_Nr :
    let μ : Measure ℝ := expMeasure 1
    let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ ↦ μ
    (∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      osThresholdPDFReal 2 1 1 1 t ≠ osThresholdPDFReal 4 1 1 1 t) ∧
      ¬ (pdf (fun ω : Fin 2 → ℝ ↦
          (1 : ℝ) * TauCeti.orderStatistic ⟨1 - 1, by omega⟩ (fun j ↦ ω j)) P =ᵐ[volume]
        fun t ↦ ENNReal.ofReal (osThresholdPDFReal 4 1 1 1 t)) := by
  intro μ P
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure one_pos
  have hW_indep : iIndepFun (fun (j : Fin 2) (ω : Fin 2 → ℝ) ↦ ω j) P :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hW_law : ∀ j : Fin 2, HasLaw (fun ω : Fin 2 → ℝ ↦ ω j) (expMeasure (1 / 1)) P := fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable, by
      simpa [μ] using (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ μ) j).map_eq⟩
  have htrue := pdf_osThreshold_ae_eq (hr1 := le_rfl) (hrNr := (by decide : 1 ≤ 2))
    (hα := one_pos) (hσ := one_pos) hW_indep hW_law
  have hae_Ioo : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      osThresholdPDFReal 2 1 1 1 t ≠ osThresholdPDFReal 4 1 1 1 t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [(volume : Measure ℝ).ae_ne (Real.log 2 / 2)] with t ht hmem heq
    exact ht (eq_log_two_div_two_of_osThresholdPDFReal_eq hmem.1.le heq)
  refine ⟨hae_Ioo, fun hfalse ↦ ?_⟩
  have hae : (fun t ↦ ENNReal.ofReal (osThresholdPDFReal 2 1 1 1 t)) =ᵐ[volume]
      fun t ↦ ENNReal.ofReal (osThresholdPDFReal 4 1 1 1 t) :=
    htrue.symm.trans hfalse
  let _ : NeZero (volume.restrict (Set.Ioo (1 / 2 : ℝ) 1)) := ⟨by simp; norm_num⟩
  have hae_res : ∀ᵐ t ∂(volume.restrict (Set.Ioo (1 / 2 : ℝ) 1)),
      t ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
        ENNReal.ofReal (osThresholdPDFReal 2 1 1 1 t) =
          ENNReal.ofReal (osThresholdPDFReal 4 1 1 1 t) :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (by
      filter_upwards [hae] with t ht hmem
      exact ⟨hmem, ht⟩)
  obtain ⟨t, ht_mem, ht_eq⟩ := hae_res.exists
  have ht0 : 0 ≤ t := by linarith [ht_mem.1]
  have hL_pos : 0 < osThresholdPDFReal 2 1 1 1 t := by
    rw [osThresholdPDFReal_of_nonneg 2 1 1 1 ht0]; norm_num; positivity
  have hreal : osThresholdPDFReal 2 1 1 1 t = osThresholdPDFReal 4 1 1 1 t :=
    (ENNReal.ofReal_eq_ofReal_iff hL_pos.le (osThresholdPDFReal_nonneg 4 1 one_pos one_pos t)).mp
      ht_eq
  have ht_log := eq_log_two_div_two_of_osThresholdPDFReal_eq ht0 hreal
  have hexp_gt : 2 < Real.exp (2 * t) := by
    have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
    exact h2_lt_e.trans (Real.exp_lt_exp.mpr (by linarith [ht_mem.1]))
  have hexp_eq : Real.exp (2 * t) = 2 := by
    rw [ht_log, mul_div_cancel₀ _ two_ne_zero, Real.exp_log two_pos]
  linarith

private lemma integrableOn_exp_neg_mul_Ioi {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(b * t))) (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun t ↦ -b⁻¹ * Real.exp (-(b * t))
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (Real.exp (-(b * t))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ -(b * x)) (-b) t := by
      have h0 := ((hasDerivAt_id t).const_mul b).neg; rw [mul_one] at h0; exact h0
    exact ((h1.exp).const_mul (-b⁻¹)).congr_deriv (by field_simp [hb.ne'])
  have htop : Tendsto g atTop (𝓝 0) := by
    have hneg := tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hb)
    simpa [g] using (Real.tendsto_exp_atBot.comp hneg).const_mul (-b⁻¹)
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t _ ↦ (Real.exp_pos _).le) htop

private lemma integral_exp_neg_mul_Ioi {b : ℝ} (hb : 0 < b) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(b * t)) = b⁻¹ := by
  let g : ℝ → ℝ := fun t ↦ -b⁻¹ * Real.exp (-(b * t))
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (Real.exp (-(b * t))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ -(b * x)) (-b) t := by
      have h0 := ((hasDerivAt_id t).const_mul b).neg; rw [mul_one] at h0; exact h0
    exact ((h1.exp).const_mul (-b⁻¹)).congr_deriv (by field_simp [hb.ne'])
  have htop : Tendsto g atTop (𝓝 0) := by
    have hneg := tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hb)
    simpa [g] using (Real.tendsto_exp_atBot.comp hneg).const_mul (-b⁻¹)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun t _ ↦ (Real.exp_pos _).le) htop]
  simp [g]

private lemma integral_one_sub_exp_pow_mul_osPDF_r1 (N M : ℕ) (hM : 0 < M)
    {σSq : ℝ} (hσ : 0 < σSq) :
    1 - ∫ t in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-(t / σSq))) ^ N * osThresholdPDFReal M 1 1 1 t =
      1 - ∑ n ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ n * (N.choose n : ℝ) * (M : ℝ) * ((n : ℝ) / σSq + M)⁻¹ := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hcongr : ∫ t in Set.Ioi (0 : ℝ),
      (1 - Real.exp (-(t / σSq))) ^ N * osThresholdPDFReal M 1 1 1 t =
      ∫ t in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-(t / σSq))) ^ N * ((M : ℝ) * Real.exp (-((M : ℝ) * t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [osThresholdPDFReal_of_nonneg M 1 1 1 ht.le, Nat.sub_add_cancel hM]
    simp [← Real.exp_nat_mul]
  have heq (t : ℝ) :
      (1 - Real.exp (-(t / σSq))) ^ N * ((M : ℝ) * Real.exp (-((M : ℝ) * t))) =
        ∑ n ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ n * (N.choose n : ℝ) * (M : ℝ) *
            Real.exp (-(((n : ℝ) / σSq + M) * t)) := by
    have hbin : (1 - Real.exp (-(t / σSq))) ^ N =
        ∑ n ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ n * (N.choose n : ℝ) * Real.exp (-((n : ℝ) / σSq * t)) := by
      rw [sub_eq_add_neg, add_comm, add_pow (-Real.exp (-(t / σSq))) 1 N]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [one_pow, mul_one]
      rw [neg_eq_neg_one_mul, mul_pow, ← Real.exp_nat_mul]
      ring_nf
    rw [hbin, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hexp : Real.exp (-((n : ℝ) / σSq * t)) * Real.exp (-((M : ℝ) * t)) =
        Real.exp (-(((n : ℝ) / σSq + M) * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (-1 : ℝ) ^ n * (N.choose n : ℝ) * Real.exp (-((n : ℝ) / σSq * t)) *
          ((M : ℝ) * Real.exp (-((M : ℝ) * t)))
        = (-1 : ℝ) ^ n * (N.choose n : ℝ) * (M : ℝ) *
            (Real.exp (-((n : ℝ) / σSq * t)) * Real.exp (-((M : ℝ) * t))) := by ring
      _ = (-1 : ℝ) ^ n * (N.choose n : ℝ) * (M : ℝ) *
            Real.exp (-(((n : ℝ) / σSq + M) * t)) := by rw [hexp]
  have hint : ∀ n ∈ Finset.range (N + 1), IntegrableOn
      (fun t : ℝ ↦ (-1 : ℝ) ^ n * (N.choose n : ℝ) * (M : ℝ) *
        Real.exp (-(((n : ℝ) / σSq + M) * t))) (Set.Ioi 0) := fun n _ ↦
    (integrableOn_exp_neg_mul_Ioi (by positivity)).const_mul _
  rw [hcongr, setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ heq t),
    integral_finsetSum (Finset.range (N + 1)) hint]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_const_mul, integral_exp_neg_mul_Ioi (by positivity)]

/-- Substituting the unscaled $N$-indexed OS-CFAR threshold density `osThresholdPDFReal N r αOS 1`
into the false alarm probability integral violates $\sigma^2$-invariance and disagrees with the
true OS-CFAR false alarm probability both for $(N, N_r, r, \sigma^2) = (4, 2, 1, 4)$
($14/15 \ne 4844/4845 \ne 69/70$) and for $(1, 1, 1, 4)$ ($1/2 \ne 4/5 \ne 1/2$). -/
theorem osFalseAlarmSourceIntegral_counterexample :
    osFalseAlarmIntegral 4 2 1 1 4 = 14 / 15 ∧
      osFalseAlarmSourceIntegral 4 1 1 4 = 4844 / 4845 ∧
      osFalseAlarmSourceIntegral 4 1 1 1 = 69 / 70 ∧
      osFalseAlarmIntegral 4 2 1 1 4 ≠ osFalseAlarmSourceIntegral 4 1 1 4 ∧
      osFalseAlarmSourceIntegral 4 1 1 4 ≠ osFalseAlarmSourceIntegral 4 1 1 1 ∧
      osFalseAlarmIntegral 1 1 1 1 4 = 1 / 2 ∧
      osFalseAlarmSourceIntegral 1 1 1 4 = 4 / 5 ∧
      osFalseAlarmSourceIntegral 1 1 1 1 = 1 / 2 ∧
      osFalseAlarmIntegral 1 1 1 1 4 ≠ osFalseAlarmSourceIntegral 1 1 1 4 ∧
      osFalseAlarmSourceIntegral 1 1 1 4 ≠ osFalseAlarmSourceIntegral 1 1 1 1 := by
  have h4_true : osFalseAlarmIntegral 4 2 1 1 4 = 14 / 15 := by
    rw [osFalseAlarmIntegral_eq_unit_sigma 4 2 1 1 (by norm_num), osFalseAlarmIntegral_def,
      integral_one_sub_exp_pow_mul_osPDF_r1 4 2 (by decide) one_pos]
    norm_num [Finset.sum_range_succ, Nat.choose]
  have h4_src4 : osFalseAlarmSourceIntegral 4 1 1 4 = 4844 / 4845 := by
    rw [osFalseAlarmSourceIntegral_def,
      integral_one_sub_exp_pow_mul_osPDF_r1 4 4 (by decide) (by norm_num)]
    norm_num [Finset.sum_range_succ, Nat.choose]
  have h4_src1 : osFalseAlarmSourceIntegral 4 1 1 1 = 69 / 70 := by
    rw [osFalseAlarmSourceIntegral_def,
      integral_one_sub_exp_pow_mul_osPDF_r1 4 4 (by decide) one_pos]
    norm_num [Finset.sum_range_succ, Nat.choose]
  have h1_true : osFalseAlarmIntegral 1 1 1 1 4 = 1 / 2 := by
    rw [osFalseAlarmIntegral_eq_unit_sigma 1 1 1 1 (by norm_num), osFalseAlarmIntegral_def,
      integral_one_sub_exp_pow_mul_osPDF_r1 1 1 (by decide) one_pos]
    norm_num [Finset.sum_range_succ, Nat.choose]
  have h1_src4 : osFalseAlarmSourceIntegral 1 1 1 4 = 4 / 5 := by
    rw [osFalseAlarmSourceIntegral_def,
      integral_one_sub_exp_pow_mul_osPDF_r1 1 1 (by decide) (by norm_num)]
    norm_num [Finset.sum_range_succ, Nat.choose]
  have h1_src1 : osFalseAlarmSourceIntegral 1 1 1 1 = 1 / 2 := by
    rw [osFalseAlarmSourceIntegral_def,
      integral_one_sub_exp_pow_mul_osPDF_r1 1 1 (by decide) one_pos]
    norm_num [Finset.sum_range_succ, Nat.choose]
  refine ⟨h4_true, h4_src4, h4_src1, ?_, ?_, h1_true, h1_src4, h1_src1, ?_, ?_⟩
  · rw [h4_true, h4_src4]; norm_num
  · rw [h4_src4, h4_src1]; norm_num
  · rw [h1_true, h1_src4]; norm_num
  · rw [h1_src4, h1_src1]; norm_num

/-- Combined summary of the OS-CFAR threshold density discrepancies (normalization failure under
$N < r \le N_r$, $N$-vs.-$N_r$ discrepancy, $\sigma^2$-scaling discrepancy, and breakdown of
$\sigma^2$-invariance in the unscaled false alarm integral) contrasted with the exact
$\sigma^2$-invariance of the repaired `osFalseAlarmIntegral`. -/
theorem osThresholdPDFReal_errata_summary :
    (∫ t : ℝ, osThresholdPDFReal 1 2 1 1 t ≠ 1) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        osThresholdPDFReal 2 1 1 1 t ≠ osThresholdPDFReal 4 1 1 1 t) ∧
      (¬ (pdf (fun ω : Fin 1 → ℝ ↦
          (1 : ℝ) * TauCeti.orderStatistic ⟨1 - 1, by omega⟩ (fun j ↦ ω j))
          (Measure.pi fun _ : Fin 1 ↦ expMeasure (1 / 4)) =ᵐ[volume]
        fun t ↦ ENNReal.ofReal (osThresholdPDFReal 1 1 1 1 t))) ∧
      (osFalseAlarmIntegral 4 2 1 1 4 ≠ osFalseAlarmSourceIntegral 4 1 1 4) ∧
      (osFalseAlarmSourceIntegral 4 1 1 4 ≠ osFalseAlarmSourceIntegral 4 1 1 1) ∧
      (osFalseAlarmIntegral 1 1 1 1 4 ≠ osFalseAlarmSourceIntegral 1 1 1 4) ∧
      (osFalseAlarmSourceIntegral 1 1 1 4 ≠ osFalseAlarmSourceIntegral 1 1 1 1) ∧
      (∀ (N Nr r : ℕ) {αOS σSq₁ σSq₂ : ℝ}, 0 < σSq₁ → 0 < σSq₂ →
        osFalseAlarmIntegral N Nr r αOS σSq₁ = osFalseAlarmIntegral N Nr r αOS σSq₂) :=
  ⟨osThresholdPDFReal_source_counterexample_integral,
    osThresholdPDFReal_source_counterexample_Nr.1,
    osThresholdPDFReal_source_counterexample_sigma,
    osFalseAlarmSourceIntegral_counterexample.2.2.2.1,
    osFalseAlarmSourceIntegral_counterexample.2.2.2.2.1,
    osFalseAlarmSourceIntegral_counterexample.2.2.2.2.2.2.2.2.1,
    osFalseAlarmSourceIntegral_counterexample.2.2.2.2.2.2.2.2.2,
    fun N Nr r _ _ _ h1 h2 ↦ osFalseAlarmIntegral_sigma_invariant N Nr r h1 h2⟩

end Remark3OSCFARErrata

section ConditionalDetectionErrata

private lemma dirichletAttenuation_fin1_zero :
    dirichletAttenuation ![1] (fun _ ↦ 0) (fun d ↦ ⟨0, by fin_cases d; decide⟩) = 1 := by
  rw [dirichletAttenuation_def]
  refine Finset.prod_eq_one fun d _ ↦ ?_
  fin_cases d; dsimp
  rw [dirichletAttenuation1D_def, dftGridFreq_def]
  simp

/-- Counterexample on 1D complex AWGN $\varepsilon \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_1)$
showing that replacing $|x|^2$ by $x^2$ in the first argument of $Q_1$ fails for nonreal
complex amplitudes: for $x = \mathrm{i}$ ($|x|^2 = 1$, $\mathrm{Re}(x^2) = -1 < 0$), $\omega_0 = 0$,
$\hat{n} = 0$, and $\hat{T} = 1$, the true detection probability equals $Q_1(\sqrt{2}, \sqrt{2})$,
whereas using $\mathrm{Re}(x^2)$ yields $Q_1(\sqrt{-2}, \sqrt{2}) = \mathrm{e}^{-1}$ and
$\mathrm{e}^{-1} < Q_1(\sqrt{2}, \sqrt{2})$. -/
theorem eq42_complex_sq_counterexample
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → (∀ d : Fin 1, Fin (![1] d)) → ℂ}
    (hε : HasLaw ε (awgnTensorMeasure 1 ![1] 1) P) :
    let x : ℂ := Complex.I
    let ω₀ : Fin 1 → ℝ := fun _ ↦ 0
    let nHat : ∀ d : Fin 1, Fin (![1] d) := fun _ ↦ 0
    P.real {ω | 1 < ‖normalizedDFT ![1]
        (x • steeringTensor 1 ![1] ω₀ + WithLp.toLp 2 (ε ω)) nHat‖ ^ 2} =
        ProbabilityTheory.marcumQ1 (Real.sqrt 2) (Real.sqrt 2) ∧
      ProbabilityTheory.marcumQ1
        (Real.sqrt (2 * ((∏ d : Fin 1, ![1] d : ℕ) : ℝ) * (x ^ 2).re *
          ‖dirichletAttenuation ![1] ω₀ nHat‖ ^ 2 / 1))
        (Real.sqrt (2 * 1 / 1)) = Real.exp (-1) ∧
      Real.exp (-1) < ProbabilityTheory.marcumQ1 (Real.sqrt 2) (Real.sqrt 2) := by
  intro x ω₀ nHat
  have hdet := prob_normSq_gt_of_singleSinusoid one_pos zero_le_one hε x ω₀ nHat
  have hprod : (∏ d : Fin 1, ![1] d : ℕ) = 1 := by simp
  have hx_norm : ‖x‖ ^ 2 = 1 := by simp [x]
  have hdir : dirichletAttenuation ![1] ω₀ nHat = 1 := dirichletAttenuation_fin1_zero
  have htrue : P.real {ω | 1 < ‖normalizedDFT ![1]
      (x • steeringTensor 1 ![1] ω₀ + WithLp.toLp 2 (ε ω)) nHat‖ ^ 2} =
      ProbabilityTheory.marcumQ1 (Real.sqrt 2) (Real.sqrt 2) := by
    rw [hdet, condDetectionProb_def, hprod, hx_norm, hdir]; norm_num
  have hx_sq_re : (x ^ 2).re = -1 := by simp [x]
  have h22 : (-(2 / 2) : ℝ) = -1 := by norm_num
  have hfalse : ProbabilityTheory.marcumQ1
      (Real.sqrt (2 * ((∏ d : Fin 1, ![1] d : ℕ) : ℝ) * (x ^ 2).re *
        ‖dirichletAttenuation ![1] ω₀ nHat‖ ^ 2 / 1))
      (Real.sqrt (2 * 1 / 1)) = Real.exp (-1) := by
    rw [hprod, hx_sq_re, hdir]; norm_num
    rw [Real.sqrt_eq_zero_of_nonpos (by norm_num),
      ProbabilityTheory.marcumQ1_zero_left (Real.sqrt_nonneg 2), Real.sq_sqrt zero_le_two, h22]
  have hlt : Real.exp (-1) < ProbabilityTheory.marcumQ1 (Real.sqrt 2) (Real.sqrt 2) := by
    have h := ProbabilityTheory.exp_neg_sq_div_two_lt_marcumQ1
      (Real.sqrt_pos.mpr zero_lt_two) (Real.sqrt_pos.mpr zero_lt_two)
    rw [Real.sq_sqrt zero_le_two, h22] at h
    exact h
  exact ⟨htrue, hfalse, hlt⟩

/-- Counterexample on 1D complex AWGN $\varepsilon \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_1)$
showing that omitting the factor of $2$ on the left-hand side of the scaled threshold comparison
strictly underestimates the conditional detection probability: for $x = 1$, $\omega_0 = 0$,
$\hat{n} = 0$, $\sigma^2 = 1$, and $\hat{T} = 1$, the scaled comparison event has probability
$Q_1(\sqrt{2}, \sqrt{4}) < Q_1(\sqrt{2}, \sqrt{2})$. -/
theorem eq42_missing_factor_two_counterexample
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → (∀ d : Fin 1, Fin (![1] d)) → ℂ}
    (hε : HasLaw ε (awgnTensorMeasure 1 ![1] 1) P) :
    let x : ℂ := 1
    let ω₀ : Fin 1 → ℝ := fun _ ↦ 0
    let nHat : ∀ d : Fin 1, Fin (![1] d) := fun _ ↦ 0
    P.real {ω | ‖normalizedDFT ![1]
        (x • steeringTensor 1 ![1] ω₀ + WithLp.toLp 2 (ε ω)) nHat‖ ^ 2 / 1 > 2 * 1 / 1} =
        ProbabilityTheory.marcumQ1 (Real.sqrt 2) (Real.sqrt 4) ∧
      ProbabilityTheory.marcumQ1 (Real.sqrt 2) (Real.sqrt 4) <
        ProbabilityTheory.marcumQ1 (Real.sqrt 2) (Real.sqrt 2) := by
  intro x ω₀ nHat
  have hset : {ω | ‖normalizedDFT ![1]
      (x • steeringTensor 1 ![1] ω₀ + WithLp.toLp 2 (ε ω)) nHat‖ ^ 2 / 1 > 2 * 1 / 1} =
      {ω | (2 : ℝ) < ‖normalizedDFT ![1]
        (x • steeringTensor 1 ![1] ω₀ + WithLp.toLp 2 (ε ω)) nHat‖ ^ 2} := by
    ext ω; simp only [Set.mem_ofPred_eq, gt_iff_lt, div_one]; norm_num
  have hdet := prob_normSq_gt_of_singleSinusoid one_pos (by norm_num : (0 : ℝ) ≤ 2) hε x ω₀ nHat
  have hprod : (∏ d : Fin 1, ![1] d : ℕ) = 1 := by simp
  have hx_norm : ‖x‖ ^ 2 = 1 := by simp [x]
  have hdir : dirichletAttenuation ![1] ω₀ nHat = 1 := dirichletAttenuation_fin1_zero
  have hprob : P.real {ω | ‖normalizedDFT ![1]
      (x • steeringTensor 1 ![1] ω₀ + WithLp.toLp 2 (ε ω)) nHat‖ ^ 2 / 1 > 2 * 1 / 1} =
      ProbabilityTheory.marcumQ1 (Real.sqrt 2) (Real.sqrt 4) := by
    rw [hset, hdet, condDetectionProb_def, hprod, hx_norm, hdir]; norm_num
  have hlt : ProbabilityTheory.marcumQ1 (Real.sqrt 2) (Real.sqrt 4) <
      ProbabilityTheory.marcumQ1 (Real.sqrt 2) (Real.sqrt 2) :=
    ProbabilityTheory.strictAntiOn_marcumQ1_right (Real.sqrt 2)
      (Real.sqrt_nonneg 2) (Real.sqrt_nonneg 4) (Real.sqrt_lt_sqrt zero_le_two (by norm_num))
  exact ⟨hprob, hlt⟩

/-- Concrete instantiation of the complex AWGN counterexamples on the canonical coordinate spaces
`awgnTensorMeasure 1 ![2] 1` and `awgnTensorMeasure 1 ![1] 1` with identity random variables,
confirming joint satisfiability of the hypotheses on genuine complex Gaussian tensors. -/
theorem awgn_errata_canonical_witness :
    let P2 : Measure ((∀ d : Fin 1, Fin (![2] d)) → ℂ) := awgnTensorMeasure 1 ![2] 1
    let P1 : Measure ((∀ d : Fin 1, Fin (![1] d)) → ℂ) := awgnTensorMeasure 1 ![1] 1
    let refCells : (∀ d : Fin 1, Fin (![2] d)) → Finset (∀ d : Fin 1, Fin (![2] d)) :=
      fun k ↦ {fun d ↦ ⟨1 - (k d).1, by
        have hk := (k d).isLt; fin_cases d; dsimp at hk ⊢; omega⟩}
    P2.real {Y | 1 * ‖normalizedDFT ![2] (WithLp.toLp 2 Y) (fun _ ↦ 0)‖ ^ 2 ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun n ↦ ‖normalizedDFT ![2] (WithLp.toLp 2 Y) n‖ ^ 2)} ≠
      caFalseAlarmSum 2 1 1 ∧
    P2.real {Y | (1 / 2 : ℝ) ≤ cfarTestStat ![2] refCells (WithLp.toLp 2 Y)} ≠
      caFalseAlarmSum 2 1 (1 / 2) ∧
    P2.real {Y | (2 : ℝ) ≤ cfarTestStat ![2] refCells (WithLp.toLp 2 Y)} ≠
      caFalseAlarmSum 2 1 2 ∧
    P1.real {ε | 1 < ‖normalizedDFT ![1]
        (Complex.I • steeringTensor 1 ![1] (fun _ ↦ 0) + WithLp.toLp 2 ε) (fun _ ↦ 0)‖ ^ 2} =
      ProbabilityTheory.marcumQ1 (Real.sqrt 2) (Real.sqrt 2) ∧
    P1.real {ε | ‖normalizedDFT ![1]
        ((1 : ℂ) • steeringTensor 1 ![1] (fun _ ↦ 0) + WithLp.toLp 2 ε) (fun _ ↦ 0)‖ ^ 2 / 1 >
        2 * 1 / 1} =
      ProbabilityTheory.marcumQ1 (Real.sqrt 2) (Real.sqrt 4) := by
  intro P2 P1 refCells
  have hY2 : HasLaw (fun Y : (∀ d : Fin 1, Fin (![2] d)) → ℂ ↦ Y) P2 P2 := HasLaw.id
  have hε1 : HasLaw (fun ε : (∀ d : Fin 1, Fin (![1] d)) → ℂ ↦ ε) P1 P1 := HasLaw.id
  exact ⟨(proposition1_marginalOnly_counterexample hY2).2.2.2,
    (proposition1_sameSpectrum_half_counterexample hY2).2.2,
    (proposition1_sameSpectrum_two_counterexample hY2).2.2,
    (eq42_complex_sq_counterexample hε1).1,
    (eq42_missing_factor_two_counterexample hε1).1⟩

end ConditionalDetectionErrata

end Papers.arxiv_2210_10302
