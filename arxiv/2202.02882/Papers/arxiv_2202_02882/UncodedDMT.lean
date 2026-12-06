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

public import Papers.arxiv_2202_02882.Defs
public import Papers.arxiv_2202_02882.HypergeomPEP
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2202_02882.ExactPEP
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Uncoded Media-Based Modulation Diversity-Multiplexing Trade-off

This module formalizes the union bound on the average maximum-likelihood (ML) decoding error
probability, its high-SNR asymptotics, and the achievable diversity-multiplexing trade-off (DMT)
$d(r) = N_r - r$ for uncoded Single-Input Multiple-Output Media-Based Modulation (SIMO-MBM) over
static Rayleigh fading (building on the hypergeometric closed form and tight PEP upper bound in
`Papers/arxiv_2202_02882/HypergeomPEP.lean` and ensemble PEP identity in
`Papers/arxiv_2202_02882/ExactPEP.lean`).

## Main declarations

- `Papers.arxiv_2202_02882.awgn_mlDecodingError_prob_le_sum_gaussianQ`,
  `Papers.arxiv_2202_02882.mbmEnsemble_mlDecodingError_prob_le`, and
  `Papers.arxiv_2202_02882.uncodedUnionBound_le_tightUpperBound`: conditional and ensemble union
  bounds on the uncoded MBM average error probability.
- `Papers.arxiv_2202_02882.uncodedConstellationSize`,
  `Papers.arxiv_2202_02882.uncodedMBMRate`,
  `Papers.arxiv_2202_02882.uncodedMBMEnsembleMLError`,
  `Papers.arxiv_2202_02882.uncodedMBMUnionBoundError`,
  `Papers.arxiv_2202_02882.uncoded_mbm_achieves_dmt`, and
  `Papers.arxiv_2202_02882.uncoded_mbm_ml_achieves_dmt`: high-SNR asymptotics, two-sided
  ensemble ML error lower and upper bounds, and proofs that uncoded SIMO-MBM with $N_r$ receive
  antennas achieves the DMT pair $(r, N_r - r)$ for both the union bound and the actual ensemble
  ML decoding error probability `uncodedMBMEnsembleMLError` (when $0 \le r \le N_r$).

## Source correspondence

- `DMT_arxiv.tex` (`arXiv:2202.02882v1`):
  - Section 4 (lines 146–168):
    - Eq. (11) (line 148): `awgn_mlDecodingError_prob_le_sum_gaussianQ`,
      `mbmEnsemble_mlDecodingError_prob_le`, `uncodedUnionBound_le_tightUpperBound`.
    - High-SNR asymptotic and DMT $d = N_r - r$ (lines 152–157):
      `uncodedMBMUnionBoundError_le_highSNR`, `uncodedMBMEnsembleMLError_le_highSNR`,
      `uncodedMBMEnsembleMLError_ge_highSNR`, `tendsto_uncodedMBMEnsembleMLError_atTop`,
      `uncoded_mbm_achieves_dmt`, `uncoded_mbm_ml_achieves_dmt`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in later sections.
-/

public section

namespace Papers.arxiv_2202_02882

open scoped NNReal ENNReal Nat Topology
open Filter Finset MeasureTheory ProbabilityTheory Set

/-! ### Union Bound on Uncoded MBM Average Error Probability -/

/-- Conditional AWGN union bound: for any $M$-point constellation $\mathbf{h}$ and transmitted
message $m_0$, the ML decoding error probability under $\mathbf{z} \sim \mathcal{N}(0, I_n)$ is
bounded by the sum of pairwise error probabilities over $i \ne m_0$. -/
theorem awgn_mlDecodingError_prob_le_sum {M n : ℕ}
    (h : Fin M → EuclideanSpace ℝ (Fin n)) (m₀ : Fin M) :
    (awgnMeasure n).real
      {z : Fin n → ℝ | mlDecodingErrorEvent h m₀ (h m₀ + WithLp.toLp 2 z)} ≤
      ∑ i ∈ Finset.univ.erase m₀,
        (awgnMeasure n).real
          {z : Fin n → ℝ | mlPairwiseErrorEvent (h m₀) (h i) (h m₀ + WithLp.toLp 2 z)} := by
  have hset : {z : Fin n → ℝ | mlDecodingErrorEvent h m₀ (h m₀ + WithLp.toLp 2 z)} =
      ⋃ i ∈ Finset.univ.erase m₀,
        {z : Fin n → ℝ | mlPairwiseErrorEvent (h m₀) (h i) (h m₀ + WithLp.toLp 2 z)} := by
    ext z
    simp [mlDecodingErrorEvent_def, and_comm]
  rw [hset]
  exact measureReal_biUnion_finset_le (Finset.univ.erase m₀) _

/-- Conditional AWGN union bound in terms of $Q(\lVert \mathbf{h}_{m_0} - \mathbf{h}_i \rVert / 2)$
for an injective constellation $\mathbf{h} : \mathrm{Fin}\,M \to \mathbb{R}^n$. -/
theorem awgn_mlDecodingError_prob_le_sum_gaussianQ {M n : ℕ}
    {h : Fin M → EuclideanSpace ℝ (Fin n)} (hinj : Function.Injective h) (m₀ : Fin M) :
    (awgnMeasure n).real
      {z : Fin n → ℝ | mlDecodingErrorEvent h m₀ (h m₀ + WithLp.toLp 2 z)} ≤
      ∑ i ∈ Finset.univ.erase m₀, gaussianQ (‖h m₀ - h i‖ / 2) := by
  refine (awgn_mlDecodingError_prob_le_sum h m₀).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hne : h m₀ ≠ h i := hinj.ne (Finset.ne_of_mem_erase hi).symm
  exact (awgn_mlPairwiseError_prob hne).le

private lemma hasLaw_mbmEnsembleMeasure_coord {M n : ℕ} (snr : ℝ≥0) (m : Fin M) (d : Fin n) :
    HasLaw (fun h : Fin M → Fin n → ℝ ↦ h m d) (gaussianReal 0 snr)
      (mbmEnsembleMeasure M n snr) := by
  have hmd : Measurable (fun v : Fin n → ℝ ↦ v d) := measurable_pi_apply d
  have hmm : Measurable (fun h : Fin M → Fin n → ℝ ↦ h m) := measurable_pi_apply m
  refine ⟨(hmd.comp hmm).aemeasurable, ?_⟩
  have h1 := (measurePreserving_eval (fun _ : Fin M ↦ mbmPointMeasure n snr) m).map_eq
  have h2 := (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 snr) d).map_eq
  have hcomp : (fun h : Fin M → Fin n → ℝ ↦ h m d) =
      (fun v : Fin n → ℝ ↦ v d) ∘ (fun h : Fin M → Fin n → ℝ ↦ h m) := rfl
  rw [mbmEnsembleMeasure_def, hcomp, ← Measure.map_map hmd hmm, h1, mbmPointMeasure_def, h2]

/-- **Ensemble union bound on the uncoded MBM average error probability** (equation `(148)`):
for $n \ge 1$ real dimensions, $\mathsf{snr} > 0$, and any message $m_0 \in \mathrm{Fin}\,M$,
$$\mathbb{E}_{\mathbf{h}}\!\left[\mathbb{P}_{\mathbf{z}}\!\left(
\mathcal{E}_{\mathrm{ML}}(\mathbf{h}, m_0)\right)\right] \le
(M - 1)\, \overline{\phi(\mathbf{h}_0, \mathbf{h}_i)} \le
(M - 1)\, \mathrm{pepTightUpperBound}\!\left(n, \frac{\mathsf{snr}}{2}\right).$$ -/
theorem mbmEnsemble_mlDecodingError_prob_le {M n : ℕ} (hn : 1 ≤ n)
    {snr : ℝ≥0} (hsnr : 0 < snr) (m₀ : Fin M) :
    ∫ h : Fin M → Fin n → ℝ,
      (awgnMeasure n).real
        {z : Fin n → ℝ | mlDecodingErrorEvent
          (fun m ↦ WithLp.toLp 2 (h m)) m₀ (WithLp.toLp 2 (h m₀) + WithLp.toLp 2 z)}
      ∂(mbmEnsembleMeasure M n snr) ≤
      ((M : ℝ) - 1) * exactPEPIntegral n snr ∧
    ((M : ℝ) - 1) * exactPEPIntegral n snr ≤
      ((M : ℝ) - 1) * pepTightUpperBound n (halfSnr snr) := by
  have hsnr_pos : (0 : ℝ) < snr := NNReal.coe_pos.mpr hsnr
  let d₀ : Fin n := ⟨0, hn⟩
  let coord : Fin n → (Fin n → ℝ) → ℝ := fun d v ↦ v d
  have hcoord : ∀ d : Fin n, Measurable (coord d) := fun d ↦ measurable_pi_apply d
  let normSqFn : (Fin n → ℝ) → ℝ := fun v ↦ ∑ d : Fin n, v d ^ 2
  have hnormSqFn_cont : Continuous normSqFn := by fun_prop
  have hnorm_sq_eq : ∀ u v : Fin n → ℝ,
      ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖ ^ 2 = normSqFn (u - v) := by
    intro u v
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hnorm_single : ∀ u : Fin n → ℝ, ‖WithLp.toLp 2 u‖ ^ 2 = normSqFn u := fun u ↦ by
    simpa using hnorm_sq_eq u 0
  have hae_inj : ∀ᵐ h ∂(mbmEnsembleMeasure M n snr),
      Function.Injective (fun m : Fin M ↦ WithLp.toLp 2 (h m)) := by
    have hpair : ∀ m₁ m₂ : Fin M, m₁ ≠ m₂ →
        ∀ᵐ h ∂(mbmEnsembleMeasure M n snr), h m₁ d₀ ≠ h m₂ d₀ := by
      intro m₁ m₂ hne
      have hm₁ := hasLaw_mbmEnsembleMeasure_coord snr m₁ d₀
      have hm₂ := hasLaw_mbmEnsembleMeasure_coord snr m₂ d₀
      have hindep : IndepFun (fun h : Fin M → Fin n → ℝ ↦ h m₁ d₀)
          (fun h : Fin M → Fin n → ℝ ↦ h m₂ d₀) (mbmEnsembleMeasure M n snr) := by
        rw [mbmEnsembleMeasure_def]
        exact (iIndepFun_pi (μ := fun _ : Fin M ↦ mbmPointMeasure n snr)
          (X := fun (_ : Fin M) (v : Fin n → ℝ) ↦ v d₀)
          (fun _ ↦ (hcoord d₀).aemeasurable)).indepFun hne
      have hneg : HasLaw (fun h : Fin M → Fin n → ℝ ↦ -(h m₂ d₀)) (gaussianReal 0 snr)
          (mbmEnsembleMeasure M n snr) := by
        simpa using gaussianReal_const_sub hm₂ 0
      have hdiff : HasLaw (fun h : Fin M → Fin n → ℝ ↦ h m₁ d₀ - h m₂ d₀)
          (gaussianReal 0 (snr + snr)) (mbmEnsembleMeasure M n snr) := by
        have hsum := (hindep.comp measurable_id measurable_neg).hasLaw_add hm₁ hneg
        rw [ProbabilityTheory.gaussianReal_conv_gaussianReal, add_zero] at hsum
        have heq : ((fun h : Fin M → Fin n → ℝ ↦ h m₁ d₀) +
            fun h : Fin M → Fin n → ℝ ↦ -h m₂ d₀) =
            fun h : Fin M → Fin n → ℝ ↦ h m₁ d₀ - h m₂ d₀ := by
          ext h; simp [sub_eq_add_neg]
        rwa [heq] at hsum
      have hnoatoms : NullSingletonClass (gaussianReal 0 (snr + snr)) :=
        nullSingletonClass_gaussianReal (by positivity)
      have hzero : mbmEnsembleMeasure M n snr {h | h m₁ d₀ = h m₂ d₀} = 0 := by
        let f_diff : (Fin M → Fin n → ℝ) → ℝ := fun h ↦ h m₁ d₀ - h m₂ d₀
        have hf_meas : Measurable f_diff :=
          ((hcoord d₀).comp (measurable_pi_apply m₁)).sub
            ((hcoord d₀).comp (measurable_pi_apply m₂))
        have hdiff_eq : (mbmEnsembleMeasure M n snr).map f_diff = gaussianReal 0 (snr + snr) :=
          hdiff.map_eq
        have hset : {h : Fin M → Fin n → ℝ | h m₁ d₀ = h m₂ d₀} = f_diff ⁻¹' {(0 : ℝ)} := by
          ext h; simp [f_diff, sub_eq_zero]
        rw [hset, ← Measure.map_apply hf_meas (measurableSet_singleton 0), hdiff_eq]
        exact measure_singleton 0
      exact compl_mem_ae_iff.mpr hzero
    have hall : ∀ᵐ h ∂(mbmEnsembleMeasure M n snr),
        ∀ m₁ m₂ : Fin M, m₁ ≠ m₂ → h m₁ d₀ ≠ h m₂ d₀ := by
      rw [ae_all_iff]; intro m₁
      rw [ae_all_iff]; intro m₂
      by_cases hne : m₁ = m₂
      · exact ae_of_all _ fun _ h ↦ absurd hne h
      · exact (hpair m₁ m₂ hne).mono fun _ h _ ↦ h
    refine hall.mono fun h hh m₁ m₂ hEq ↦ ?_
    by_contra hne
    exact hh m₁ m₂ hne (congrFun (congrArg WithLp.ofLp hEq) d₀)
  have hq_norm_eq : ∀ (h : Fin M → Fin n → ℝ) (i : Fin M),
      gaussianQ (‖WithLp.toLp 2 (h m₀) - WithLp.toLp 2 (h i)‖ / 2) =
        gaussianQ (Real.sqrt (normSqFn (h m₀ - h i)) / 2) := fun h i ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq_eq]
  have hint_rhs_i : ∀ i : Fin M,
      Integrable (fun h : Fin M → Fin n → ℝ ↦
        gaussianQ (Real.sqrt (normSqFn (h m₀ - h i)) / 2))
        (mbmEnsembleMeasure M n snr) := by
    intro i
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun _ ↦ ?_)
    · have hcont : Continuous (fun h : Fin M → Fin n → ℝ ↦
          gaussianQ (Real.sqrt (normSqFn (h m₀ - h i)) / 2)) :=
        continuous_gaussianQ.comp ((Real.continuous_sqrt.comp
          (hnormSqFn_cont.comp ((continuous_apply m₀).sub (continuous_apply i)))).div_const 2)
      exact hcont.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (gaussianQ_nonneg _)]; exact (gaussianQ_lt_one _).le
  have hsum_pair : ∀ s : Finset (Fin M),
      Integrable (fun h : Fin M → Fin n → ℝ ↦
        ∑ i ∈ s, gaussianQ (Real.sqrt (normSqFn (h m₀ - h i)) / 2))
        (mbmEnsembleMeasure M n snr) ∧
      ∫ h : Fin M → Fin n → ℝ,
        ∑ i ∈ s, gaussianQ (Real.sqrt (normSqFn (h m₀ - h i)) / 2)
        ∂(mbmEnsembleMeasure M n snr) =
      ∑ i ∈ s, ∫ h : Fin M → Fin n → ℝ,
        gaussianQ (Real.sqrt (normSqFn (h m₀ - h i)) / 2)
        ∂(mbmEnsembleMeasure M n snr) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have heq : (fun h : Fin M → Fin n → ℝ ↦
          ∑ i ∈ insert a t, gaussianQ (Real.sqrt (normSqFn (h m₀ - h i)) / 2)) =
          (fun h ↦ gaussianQ (Real.sqrt (normSqFn (h m₀ - h a)) / 2)) +
          (fun h ↦ ∑ i ∈ t, gaussianQ (Real.sqrt (normSqFn (h m₀ - h i)) / 2)) := by
        ext h; simp [Finset.sum_insert ha]
      refine ⟨by rw [heq]; exact (hint_rhs_i a).add ih.1, ?_⟩
      simp only [Finset.sum_insert ha]
      rw [integral_add (hint_rhs_i a) ih.1, ih.2]
  have hint_lhs : Integrable (fun h : Fin M → Fin n → ℝ ↦
      (awgnMeasure n).real
        {z : Fin n → ℝ | mlDecodingErrorEvent
          (fun m ↦ WithLp.toLp 2 (h m)) m₀ (WithLp.toLp 2 (h m₀) + WithLp.toLp 2 z)})
      (mbmEnsembleMeasure M n snr) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun _ ↦ ?_)
    · have hmeas_set : MeasurableSet
          {p : (Fin M → Fin n → ℝ) × (Fin n → ℝ) |
            mlDecodingErrorEvent (fun m ↦ WithLp.toLp 2 (p.1 m)) m₀
              (WithLp.toLp 2 (p.1 m₀) + WithLp.toLp 2 p.2)} := by
        have hset_eq : {p : (Fin M → Fin n → ℝ) × (Fin n → ℝ) |
            mlDecodingErrorEvent (fun m ↦ WithLp.toLp 2 (p.1 m)) m₀
              (WithLp.toLp 2 (p.1 m₀) + WithLp.toLp 2 p.2)} =
            ⋃ i ∈ Finset.univ.erase m₀,
              {p : (Fin M → Fin n → ℝ) × (Fin n → ℝ) |
                normSqFn ((p.1 m₀ + p.2) - p.1 i) ≤ normSqFn ((p.1 m₀ + p.2) - p.1 m₀)} := by
          ext p
          simp [mlDecodingErrorEvent_def, mlPairwiseErrorEvent_def, hnorm_sq_eq, hnorm_single,
            and_comm]
        rw [hset_eq]
        refine Finset.measurableSet_biUnion _ fun i _ ↦ measurableSet_le ?_ ?_
        · exact hnormSqFn_cont.measurable.comp
            ((((measurable_pi_apply m₀).comp measurable_fst).add measurable_snd).sub
              ((measurable_pi_apply i).comp measurable_fst))
        · exact hnormSqFn_cont.measurable.comp
            ((((measurable_pi_apply m₀).comp measurable_fst).add measurable_snd).sub
              ((measurable_pi_apply m₀).comp measurable_fst))
      exact (measurable_measure_prodMk_left hmeas_set).ennreal_toReal.aestronglyMeasurable
    · rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have h1 : ∫ h : Fin M → Fin n → ℝ,
      (awgnMeasure n).real
        {z : Fin n → ℝ | mlDecodingErrorEvent
          (fun m ↦ WithLp.toLp 2 (h m)) m₀ (WithLp.toLp 2 (h m₀) + WithLp.toLp 2 z)}
      ∂(mbmEnsembleMeasure M n snr) ≤
      ((M : ℝ) - 1) * exactPEPIntegral n snr := by
    calc ∫ h : Fin M → Fin n → ℝ,
          (awgnMeasure n).real
            {z : Fin n → ℝ | mlDecodingErrorEvent
              (fun m ↦ WithLp.toLp 2 (h m)) m₀ (WithLp.toLp 2 (h m₀) + WithLp.toLp 2 z)}
          ∂(mbmEnsembleMeasure M n snr)
        ≤ ∫ h : Fin M → Fin n → ℝ,
            ∑ i ∈ Finset.univ.erase m₀,
              gaussianQ (Real.sqrt (normSqFn (h m₀ - h i)) / 2)
            ∂(mbmEnsembleMeasure M n snr) := by
          refine integral_mono_ae hint_lhs (hsum_pair _).1 ?_
          exact hae_inj.mono fun h hinj ↦ by
            simpa only [hq_norm_eq] using awgn_mlDecodingError_prob_le_sum_gaussianQ hinj m₀
      _ = ∑ i ∈ Finset.univ.erase m₀,
            ∫ h : Fin M → Fin n → ℝ,
              gaussianQ (Real.sqrt (normSqFn (h m₀ - h i)) / 2)
              ∂(mbmEnsembleMeasure M n snr) := (hsum_pair _).2
      _ = ∑ _i ∈ Finset.univ.erase m₀, exactPEPIntegral n snr := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp_rw [← hq_norm_eq]
          exact ensemble_pairwiseError_integral_eq hn hsnr (Finset.ne_of_mem_erase hi).symm
      _ = ((M : ℝ) - 1) * exactPEPIntegral n snr := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m₀),
            Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (Fin.pos m₀), Nat.cast_one]
  refine ⟨h1, ?_⟩
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr (Fin.pos m₀)
  exact mul_le_mul_of_nonneg_left (exactPEPIntegral_le_pepTightUpperBound hn hsnr_pos)
    (by linarith)

/-- Algebraic consequence of the tight PEP upper bound for an $M$-point constellation ($M \ge 1$):
$(M - 1)\, \overline{\phi(\mathbf{h}_0, \mathbf{h}_i)} \le
(M - 1)\, \mathrm{pepTightUpperBound}(n, \mathsf{snr}/2)$. -/
theorem uncodedUnionBound_le_tightUpperBound {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n)
    {snr : ℝ} (hsnr : 0 < snr) :
    ((M : ℝ) - 1) * exactPEPIntegral n snr ≤
      ((M : ℝ) - 1) * pepTightUpperBound n (halfSnr snr) :=
  mul_le_mul_of_nonneg_left (exactPEPIntegral_le_pepTightUpperBound hn hsnr)
    (by have : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM; linarith)

/-! ### Un-coded MBM Diversity-Multiplexing Trade-off -/

/-- Uncoded MBM constellation size $M(\mathsf{snr}) = \max(2, \lfloor \mathsf{snr}^r \rfloor)$
supporting target spatial multiplexing gain $r \ge 0$. -/
noncomputable def uncodedConstellationSize (r snr : ℝ) : ℕ := max 2 ⌊snr ^ r⌋₊

theorem uncodedConstellationSize_def (r snr : ℝ) :
    uncodedConstellationSize r snr = max 2 ⌊snr ^ r⌋₊ := by unfold uncodedConstellationSize; rfl

/-- Transmission rate $R(\mathsf{snr}) = \log M(\mathsf{snr})$ of the uncoded MBM family. -/
noncomputable def uncodedMBMRate (r snr : ℝ) : ℝ := Real.log (uncodedConstellationSize r snr : ℝ)

theorem uncodedMBMRate_def (r snr : ℝ) :
    uncodedMBMRate r snr = Real.log (uncodedConstellationSize r snr : ℝ) := by
  unfold uncodedMBMRate; rfl

/-- Ensemble union-bound error probability
$P_e^{\mathrm{ub}}(\mathsf{snr}) =
(M(\mathsf{snr}) - 1)\, \overline{\phi(\mathbf{h}_0, \mathbf{h}_i)}$
for an uncoded SIMO-MBM system with $N_r$ receive antennas ($n = 2 N_r$ real dimensions) and
target spatial multiplexing gain $r$. -/
noncomputable def uncodedMBMUnionBoundError (Nr : ℕ) (r snr : ℝ) : ℝ :=
  ((uncodedConstellationSize r snr : ℝ) - 1) * exactPEPIntegral (realDim Nr) snr

theorem uncodedMBMUnionBoundError_def (Nr : ℕ) (r snr : ℝ) :
    uncodedMBMUnionBoundError Nr r snr =
      ((uncodedConstellationSize r snr : ℝ) - 1) * exactPEPIntegral (realDim Nr) snr := by
  unfold uncodedMBMUnionBoundError; rfl

/-- Every constellation in the uncoded MBM family has at least $2$ points. -/
theorem two_le_uncodedConstellationSize (r snr : ℝ) : 2 ≤ uncodedConstellationSize r snr := by
  rw [uncodedConstellationSize_def]; exact le_max_left 2 _

/-- Upper bound $(M(\mathsf{snr}) - 1) \le \mathsf{snr}^r$ for $\mathsf{snr} \ge 1$ and
$r \ge 0$. -/
theorem uncodedConstellationSize_sub_one_le_rpow {r snr : ℝ} (hr : 0 ≤ r) (hsnr : 1 ≤ snr) :
    (uncodedConstellationSize r snr : ℝ) - 1 ≤ snr ^ r := by
  rw [uncodedConstellationSize_def]
  by_cases hle : ⌊snr ^ r⌋₊ ≤ 2
  · rw [max_eq_left hle]; norm_num; exact Real.one_le_rpow hsnr hr
  · push Not at hle; rw [max_eq_right hle.le]
    have hfl : (⌊snr ^ r⌋₊ : ℝ) ≤ snr ^ r := Nat.floor_le (Real.rpow_nonneg (by linarith) r)
    linarith

/-- Uniform lower bound $\frac{1}{3} \mathsf{snr}^r \le M(\mathsf{snr}) - 1$. -/
theorem third_rpow_le_uncodedConstellationSize_sub_one (r snr : ℝ) :
    (1 / 3 : ℝ) * snr ^ r ≤ (uncodedConstellationSize r snr : ℝ) - 1 := by
  have hM2 : (2 : ℝ) ≤ uncodedConstellationSize r snr :=
    Nat.ofNat_le_cast.mpr (two_le_uncodedConstellationSize r snr)
  by_cases hlt : snr ^ r < 3
  · linarith
  · push Not at hlt
    have hfl : snr ^ r - 1 < (⌊snr ^ r⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hleM : (⌊snr ^ r⌋₊ : ℝ) ≤ uncodedConstellationSize r snr := by
      rw [uncodedConstellationSize_def]; exact Nat.cast_le.mpr (le_max_right 2 _)
    linarith

/-- **High-SNR upper bound on uncoded MBM error probability** (equation `(154)`):
for $N_r \ge 1$, $r \ge 0$, and $\mathsf{snr} \ge 2$,
$$P_e^{\mathrm{ub}}(\mathsf{snr}) \le
\frac{2^{N_r}\, \Gamma(N_r + 1/2)}{\sqrt{\pi}\, \Gamma(N_r + 1)}\, \mathsf{snr}^{-(N_r - r)}.$$ -/
theorem uncodedMBMUnionBoundError_le_highSNR {Nr : ℕ} (hNr : 1 ≤ Nr)
    {r snr : ℝ} (hr : 0 ≤ r) (hsnr : 2 ≤ snr) :
    uncodedMBMUnionBoundError Nr r snr ≤
      ((2 : ℝ) ^ Nr * Real.Gamma ((Nr : ℝ) + 1 / 2) /
        (Real.sqrt Real.pi * Real.Gamma ((Nr : ℝ) + 1))) *
        snr ^ (-((Nr : ℝ) - r)) := by
  have hn : 1 ≤ realDim Nr := by rw [realDim_eq]; omega
  have hsnr_pos : 0 < snr := by linarith
  have hc : 1 ≤ halfSnr snr := by rw [halfSnr_def]; linarith
  set c := halfSnr snr
  have hc_eq : c = snr / 2 := halfSnr_def snr
  have hc_pos : 0 < c := by linarith
  have hM_le : (uncodedConstellationSize r snr : ℝ) - 1 ≤ snr ^ r :=
    uncodedConstellationSize_sub_one_le_rpow hr (by linarith)
  have hpep_le := exactPEPIntegral_le_pepTightUpperBound hn hsnr_pos
  rw [uncodedMBMUnionBoundError_def]
  calc ((uncodedConstellationSize r snr : ℝ) - 1) * exactPEPIntegral (realDim Nr) snr
      ≤ snr ^ r * pepTightUpperBound (realDim Nr) c :=
        mul_le_mul hM_le hpep_le (exactPEPIntegral_nonneg _ _) (Real.rpow_nonneg hsnr_pos.le _)
    _ ≤ ((2 : ℝ) ^ Nr * Real.Gamma ((Nr : ℝ) + 1 / 2) /
          (Real.sqrt Real.pi * Real.Gamma ((Nr : ℝ) + 1))) *
          snr ^ (-((Nr : ℝ) - r)) := by
        rw [pepTightUpperBound_def, realDim_eq]
        set m : ℝ := (Nr : ℝ)
        have hm_nn : 0 ≤ m := Nat.cast_nonneg Nr
        have hm2 : ((2 * Nr : ℕ) : ℝ) = 2 * m := by dsimp [m]; push_cast; ring
        have harg1 : (((2 * Nr : ℕ) : ℝ) + 1) / 2 = m + 1 / 2 := by rw [hm2]; ring
        have harg2 : (((2 * Nr : ℕ) : ℝ) + 2) / 2 = m + 1 := by rw [hm2]; ring
        have hexp : -(((2 * Nr : ℕ) : ℝ)) / 2 = -m := by rw [hm2]; ring
        rw [harg1, harg2, hexp, hm2]
        have h1c_le : (1 + c) ^ (-m) ≤ (2 : ℝ) ^ Nr * snr ^ (-m) := by
          have hrpow :=
            Real.rpow_le_rpow_of_nonpos hc_pos (by linarith : c ≤ 1 + c) (by linarith : -m ≤ 0)
          have hc_pow : c ^ (-m) = (2 : ℝ) ^ Nr * snr ^ (-m) := by
            rw [hc_eq, Real.div_rpow hsnr_pos.le zero_le_two,
              Real.rpow_neg two_pos.le, Real.rpow_natCast, div_eq_mul_inv, inv_inv, mul_comm]
          rwa [hc_pow] at hrpow
        have hbr_le : 1 + (2 * m + 1) / ((2 * m + 2) * c) ≤ 2 := by
          have hdiv : (2 * m + 1) / ((2 * m + 2) * c) ≤ 1 :=
            (div_le_one (by positivity)).mpr (by nlinarith)
          linarith
        have hg1 : 0 < Real.Gamma (m + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
        have hg2 : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos (by positivity)
        have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
        have hprod1 : (Real.Gamma (m + 1 / 2) / (2 * Real.sqrt Real.pi * Real.Gamma (m + 1))) *
              (1 + c) ^ (-m) * (1 + (2 * m + 1) / ((2 * m + 2) * c)) ≤
            (Real.Gamma (m + 1 / 2) / (2 * Real.sqrt Real.pi * Real.Gamma (m + 1))) *
              ((2 : ℝ) ^ Nr * snr ^ (-m)) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1c_le (by positivity)) hbr_le
            (by positivity) (by positivity)
        calc snr ^ r * ((Real.Gamma (m + 1 / 2) / (2 * Real.sqrt Real.pi * Real.Gamma (m + 1))) *
              (1 + c) ^ (-m) * (1 + (2 * m + 1) / ((2 * m + 2) * c)))
            ≤ snr ^ r * ((Real.Gamma (m + 1 / 2) / (2 * Real.sqrt Real.pi * Real.Gamma (m + 1))) *
                ((2 : ℝ) ^ Nr * snr ^ (-m)) * 2) :=
              mul_le_mul_of_nonneg_left hprod1 (Real.rpow_nonneg hsnr_pos.le _)
          _ = ((2 : ℝ) ^ Nr * Real.Gamma (m + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma (m + 1))) *
                (snr ^ r * snr ^ (-m)) := by ring
          _ = ((2 : ℝ) ^ Nr * Real.Gamma (m + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma (m + 1))) *
                snr ^ (-(m - r)) := by
              rw [← Real.rpow_add hsnr_pos]; congr 2; ring

/-- **High-SNR lower bound on uncoded MBM error probability**:
for $N_r \ge 1$, $r \ge 0$, and $\mathsf{snr} \ge 2$,
$$\frac{\Gamma(N_r + 1/2)}{6 \sqrt{2 \pi}\, \Gamma(N_r + 1)}\, \mathsf{snr}^{-(N_r - r)} \le
P_e^{\mathrm{ub}}(\mathsf{snr}).$$ -/
theorem uncodedMBMUnionBoundError_ge_highSNR {Nr : ℕ} (hNr : 1 ≤ Nr)
    {r snr : ℝ} (hsnr : 2 ≤ snr) :
    (Real.Gamma ((Nr : ℝ) + 1 / 2) /
      (6 * Real.sqrt (2 * Real.pi) * Real.Gamma ((Nr : ℝ) + 1))) *
      snr ^ (-((Nr : ℝ) - r)) ≤
      uncodedMBMUnionBoundError Nr r snr := by
  have hn : 1 ≤ realDim Nr := by rw [realDim_eq]; omega
  have hsnr_pos : 0 < snr := by linarith
  have hc_pos : 0 < halfSnr snr := by rw [halfSnr_def]; linarith
  set c := halfSnr snr
  have hc_eq : c = snr / 2 := halfSnr_def snr
  have hc1_pos : 0 < 1 + c := by linarith
  have hM_ge := third_rpow_le_uncodedConstellationSize_sub_one r snr
  have hM2 : (2 : ℝ) ≤ uncodedConstellationSize r snr :=
    Nat.ofNat_le_cast.mpr (two_le_uncodedConstellationSize r snr)
  have hpep_ge : (Real.sqrt (c / Real.pi) * Real.Gamma (((realDim Nr : ℝ) + 1) / 2)) /
      (2 * (1 + c) ^ (((realDim Nr : ℝ) + 1) / 2) * Real.Gamma (((realDim Nr : ℝ) + 2) / 2)) ≤
      exactPEPIntegral (realDim Nr) snr := by
    rw [exactPEPIntegral_eq_exactPEPHypergeom hn hsnr_pos]
    exact lowerBound_le_exactPEPHypergeom (realDim Nr) hc_pos
  have hlow_nn : 0 ≤ (Real.sqrt (c / Real.pi) * Real.Gamma (((realDim Nr : ℝ) + 1) / 2)) /
      (2 * (1 + c) ^ (((realDim Nr : ℝ) + 1) / 2) * Real.Gamma (((realDim Nr : ℝ) + 2) / 2)) := by
    have ha := Real.Gamma_pos_of_pos (by positivity : 0 < ((realDim Nr : ℝ) + 1) / 2)
    have hb := Real.Gamma_pos_of_pos (by positivity : 0 < ((realDim Nr : ℝ) + 2) / 2)
    positivity
  rw [uncodedMBMUnionBoundError_def]
  calc (Real.Gamma ((Nr : ℝ) + 1 / 2) /
        (6 * Real.sqrt (2 * Real.pi) * Real.Gamma ((Nr : ℝ) + 1))) *
        snr ^ (-((Nr : ℝ) - r))
      ≤ ((1 / 3 : ℝ) * snr ^ r) *
          ((Real.sqrt (c / Real.pi) * Real.Gamma (((realDim Nr : ℝ) + 1) / 2)) /
            (2 * (1 + c) ^ (((realDim Nr : ℝ) + 1) / 2) *
              Real.Gamma (((realDim Nr : ℝ) + 2) / 2))) := by
        rw [realDim_eq]
        set m : ℝ := (Nr : ℝ)
        have hm_nn : 0 ≤ m := Nat.cast_nonneg Nr
        have harg1 : (((2 * Nr : ℕ) : ℝ) + 1) / 2 = m + 1 / 2 := by dsimp [m]; push_cast; ring
        have harg2 : (((2 * Nr : ℕ) : ℝ) + 2) / 2 = m + 1 := by dsimp [m]; push_cast; ring
        rw [harg1, harg2]
        have hrpow_ge : snr ^ (-(m + 1 / 2)) ≤ (1 + c) ^ (-(m + 1 / 2)) :=
          Real.rpow_le_rpow_of_nonpos hc1_pos (by linarith) (by linarith)
        have hsqrt_c : Real.sqrt (c / Real.pi) = snr ^ ((1 : ℝ) / 2) / Real.sqrt (2 * Real.pi) := by
          rw [hc_eq, div_div, Real.sqrt_div hsnr_pos.le, Real.sqrt_eq_rpow]
        rw [hsqrt_c]
        have hg1 : 0 < Real.Gamma (m + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
        have hg2 : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos (by positivity)
        have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have h1c_ne : (1 + c) ^ (m + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hc1_pos _).ne'
        have hrewrite_rhs : ((1 / 3 : ℝ) * snr ^ r) *
              ((snr ^ ((1 : ℝ) / 2) / Real.sqrt (2 * Real.pi) * Real.Gamma (m + 1 / 2)) /
                (2 * (1 + c) ^ (m + 1 / 2) * Real.Gamma (m + 1))) =
            (Real.Gamma (m + 1 / 2) / (6 * Real.sqrt (2 * Real.pi) * Real.Gamma (m + 1))) *
              (snr ^ r * snr ^ ((1 : ℝ) / 2) * (1 + c) ^ (-(m + 1 / 2))) := by
          rw [Real.rpow_neg hc1_pos.le]; field_simp [h2pi_ne, hg2.ne', h1c_ne]; ring
        rw [hrewrite_rhs]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc snr ^ (-(m - r)) = snr ^ r * snr ^ ((1 : ℝ) / 2) * snr ^ (-(m + 1 / 2)) := by
              rw [← Real.rpow_add hsnr_pos, ← Real.rpow_add hsnr_pos]; congr 1; ring
          _ ≤ snr ^ r * snr ^ ((1 : ℝ) / 2) * (1 + c) ^ (-(m + 1 / 2)) :=
              mul_le_mul_of_nonneg_left hrpow_ge (by positivity)
    _ ≤ ((uncodedConstellationSize r snr : ℝ) - 1) * exactPEPIntegral (realDim Nr) snr :=
        mul_le_mul hM_ge hpep_ge hlow_nn (by linarith)

/-- Uncoded MBM achieves spatial multiplexing gain $r$ for every $r \ge 0$. -/
theorem uncoded_mbm_achievesMultiplexingGain {r : ℝ} (hr : 0 ≤ r) :
    AchievesMultiplexingGain (uncodedMBMRate r) r := by
  rw [achievesMultiplexingGain_def]
  rcases eq_or_lt_of_le hr with rfl | _
  · have hconst : ∀ snr : ℝ, uncodedMBMRate 0 snr = Real.log 2 := fun snr ↦ by
      rw [uncodedMBMRate_def, uncodedConstellationSize_def]; simp
    simp_rw [hconst]
    exact tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  · have hlim_lo : Tendsto (fun snr : ℝ ↦ Real.log (1 / 3) / Real.log snr + r) atTop (𝓝 r) := by
      simpa using (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
    have hlim_hi : Tendsto (fun snr : ℝ ↦ Real.log 2 / Real.log snr + r) atTop (𝓝 r) := by
      simpa using (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with snr hsnr
      have hsnr_pos : 0 < snr := by linarith
      have hlog_pos : 0 < Real.log snr := Real.log_pos (by linarith)
      have hM_ge : (1 / 3 : ℝ) * snr ^ r ≤ uncodedConstellationSize r snr := by
        linarith [third_rpow_le_uncodedConstellationSize_sub_one r snr]
      have hlog_le := Real.log_le_log (by positivity) hM_ge
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hsnr_pos _).ne',
        Real.log_rpow hsnr_pos] at hlog_le
      rw [uncodedMBMRate_def]
      have hdiv := div_le_div_of_nonneg_right hlog_le hlog_pos.le
      rwa [add_div, mul_div_cancel_right₀ _ hlog_pos.ne'] at hdiv
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with snr hsnr
      have hsnr_pos : 0 < snr := by linarith
      have hlog_pos : 0 < Real.log snr := Real.log_pos (by linarith)
      have h1 : (1 : ℝ) ≤ snr ^ r := Real.one_le_rpow (by linarith : (1 : ℝ) ≤ snr) hr
      have hM_le : (uncodedConstellationSize r snr : ℝ) ≤ 2 * snr ^ r := by
        linarith [uncodedConstellationSize_sub_one_le_rpow hr (by linarith : (1 : ℝ) ≤ snr)]
      have hM2 : (2 : ℝ) ≤ uncodedConstellationSize r snr :=
        Nat.ofNat_le_cast.mpr (two_le_uncodedConstellationSize r snr)
      have hlog_le := Real.log_le_log (by linarith) hM_le
      rw [Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hsnr_pos _).ne',
        Real.log_rpow hsnr_pos] at hlog_le
      rw [uncodedMBMRate_def]
      have hdiv := div_le_div_of_nonneg_right hlog_le hlog_pos.le
      rwa [add_div, mul_div_cancel_right₀ _ hlog_pos.ne'] at hdiv

/-- Uncoded MBM achieves diversity gain $d = N_r - r$ for every $N_r \ge 1$ and $r \ge 0$. -/
theorem uncoded_mbm_achievesDiversityGain {Nr : ℕ} (hNr : 1 ≤ Nr) {r : ℝ} (hr : 0 ≤ r) :
    AchievesDiversityGain (uncodedMBMUnionBoundError Nr r) ((Nr : ℝ) - r) := by
  have hg1_pos : 0 < Real.Gamma ((Nr : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hg2_pos : 0 < Real.Gamma ((Nr : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  refine achievesDiversityGain_of_sandwich
    (C₁ := Real.Gamma ((Nr : ℝ) + 1 / 2) /
      (6 * Real.sqrt (2 * Real.pi) * Real.Gamma ((Nr : ℝ) + 1)))
    (C₂ := (2 : ℝ) ^ Nr * Real.Gamma ((Nr : ℝ) + 1 / 2) /
      (Real.sqrt Real.pi * Real.Gamma ((Nr : ℝ) + 1)))
    (by positivity) ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with snr hsnr
  exact ⟨uncodedMBMUnionBoundError_ge_highSNR hNr hsnr,
    uncodedMBMUnionBoundError_le_highSNR hNr hr hsnr⟩

/-- Exact ensemble-averaged maximum-likelihood (ML) decoding error probability for uncoded
SIMO-MBM with constellation size $M(\mathsf{snr}) = \mathrm{uncodedConstellationSize}\ r\
\mathsf{snr}$, $N_r$ receive antennas ($n = 2 N_r$ real dimensions), and $\mathsf{snr} \ge 0$. -/
noncomputable def uncodedMBMEnsembleMLError (Nr : ℕ) (r snr : ℝ) : ℝ :=
  let m₀ : Fin (uncodedConstellationSize r snr) :=
    ⟨0, Nat.lt_of_lt_of_le zero_lt_two (two_le_uncodedConstellationSize r snr)⟩
  ∫ h : Fin (uncodedConstellationSize r snr) → Fin (realDim Nr) → ℝ,
    (awgnMeasure (realDim Nr)).real
      {z : Fin (realDim Nr) → ℝ | mlDecodingErrorEvent
        (fun m ↦ WithLp.toLp 2 (h m)) m₀ (WithLp.toLp 2 (h m₀) + WithLp.toLp 2 z)}
    ∂(mbmEnsembleMeasure (uncodedConstellationSize r snr) (realDim Nr) (Real.toNNReal snr))

theorem uncodedMBMEnsembleMLError_def (Nr : ℕ) (r snr : ℝ) :
    uncodedMBMEnsembleMLError Nr r snr =
      let m₀ : Fin (uncodedConstellationSize r snr) :=
        ⟨0, Nat.lt_of_lt_of_le zero_lt_two (two_le_uncodedConstellationSize r snr)⟩
      ∫ h : Fin (uncodedConstellationSize r snr) → Fin (realDim Nr) → ℝ,
        (awgnMeasure (realDim Nr)).real
          {z : Fin (realDim Nr) → ℝ | mlDecodingErrorEvent
            (fun m ↦ WithLp.toLp 2 (h m)) m₀ (WithLp.toLp 2 (h m₀) + WithLp.toLp 2 z)}
        ∂(mbmEnsembleMeasure (uncodedConstellationSize r snr) (realDim Nr) (Real.toNNReal snr)) :=
  by unfold uncodedMBMEnsembleMLError; rfl

theorem uncodedMBMEnsembleMLError_nonneg (Nr : ℕ) (r snr : ℝ) :
    0 ≤ uncodedMBMEnsembleMLError Nr r snr := by
  rw [uncodedMBMEnsembleMLError_def]
  exact integral_nonneg fun _ ↦ measureReal_nonneg

/-- Ensemble ML decoding error probability of the uncoded MBM family is upper-bounded by the
union-bound error probability `uncodedMBMUnionBoundError Nr r snr` for all $\mathsf{snr} > 0$. -/
theorem uncodedMBMEnsembleMLError_le_unionBound {Nr : ℕ} (hNr : 1 ≤ Nr) {r snr : ℝ}
    (hsnr : 0 < snr) :
    uncodedMBMEnsembleMLError Nr r snr ≤ uncodedMBMUnionBoundError Nr r snr := by
  have hn : 1 ≤ realDim Nr := by rw [realDim_eq]; omega
  have hsnr_nn : 0 < Real.toNNReal snr := Real.toNNReal_pos.mpr hsnr
  let m₀ : Fin (uncodedConstellationSize r snr) :=
    ⟨0, Nat.lt_of_lt_of_le zero_lt_two (two_le_uncodedConstellationSize r snr)⟩
  have hbound := (mbmEnsemble_mlDecodingError_prob_le (M := uncodedConstellationSize r snr)
    hn hsnr_nn m₀).1
  rw [Real.coe_toNNReal snr hsnr.le] at hbound
  simpa [uncodedMBMEnsembleMLError_def, uncodedMBMUnionBoundError_def] using hbound

/-- **High-SNR upper bound on actual uncoded MBM ensemble ML decoding error probability**:
for $N_r \ge 1$, $r \ge 0$, and $\mathsf{snr} \ge 2$,
$$\mathbb{E}_{\mathbf{h}}\!\left[\mathbb{P}_{\mathbf{z}}\!\left(
\mathcal{E}_{\mathrm{ML}}(\mathbf{h}, m_0)\right)\right] \le
\frac{2^{N_r}\, \Gamma(N_r + 1/2)}{\sqrt{\pi}\, \Gamma(N_r + 1)}\, \mathsf{snr}^{-(N_r - r)}.$$ -/
theorem uncodedMBMEnsembleMLError_le_highSNR {Nr : ℕ} (hNr : 1 ≤ Nr)
    {r snr : ℝ} (hr : 0 ≤ r) (hsnr : 2 ≤ snr) :
    uncodedMBMEnsembleMLError Nr r snr ≤
      ((2 : ℝ) ^ Nr * Real.Gamma ((Nr : ℝ) + 1 / 2) /
        (Real.sqrt Real.pi * Real.Gamma ((Nr : ℝ) + 1))) *
        snr ^ (-((Nr : ℝ) - r)) :=
  (uncodedMBMEnsembleMLError_le_unionBound hNr (by linarith)).trans
    (uncodedMBMUnionBoundError_le_highSNR hNr hr hsnr)

/-- For any $N_r \ge 1$, $r \ge 0$, and $\varepsilon > 0$, the actual uncoded MBM ensemble ML
decoding error probability satisfies $P_e^{\mathrm{ML}}(\mathsf{snr}) \le
\mathsf{snr}^{-(N_r - r - \varepsilon)}$ eventually as $\mathsf{snr} \to \infty$. -/
theorem uncodedMBMEnsembleMLError_eventually_le_rpow {Nr : ℕ} (hNr : 1 ≤ Nr)
    {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ snr in atTop,
      uncodedMBMEnsembleMLError Nr r snr ≤ snr ^ (-(((Nr : ℝ) - r) - ε)) := by
  let C : ℝ := (2 : ℝ) ^ Nr * Real.Gamma ((Nr : ℝ) + 1 / 2) /
    (Real.sqrt Real.pi * Real.Gamma ((Nr : ℝ) + 1))
  have hC_lim : Tendsto (fun snr : ℝ ↦ C * snr ^ (-ε)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hε).const_mul C
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    hC_lim.eventually (Iio_mem_nhds zero_lt_one)] with snr hsnr hC_lt
  have hsnr_pos : 0 < snr := by linarith
  refine (uncodedMBMEnsembleMLError_le_highSNR hNr hr hsnr).trans ?_
  calc C * snr ^ (-((Nr : ℝ) - r))
      = (C * snr ^ (-ε)) * snr ^ (-(((Nr : ℝ) - r) - ε)) := by
        rw [mul_assoc, ← Real.rpow_add hsnr_pos]; congr 2; ring
    _ ≤ 1 * snr ^ (-(((Nr : ℝ) - r) - ε)) :=
        mul_le_mul_of_nonneg_right (le_of_lt hC_lt) (Real.rpow_nonneg hsnr_pos.le _)
    _ = snr ^ (-(((Nr : ℝ) - r) - ε)) := one_mul _

/-- When $r < N_r$, the uncoded MBM union-bound error probability vanishes as
$\mathsf{snr} \to \infty$. -/
theorem tendsto_uncodedMBMUnionBoundError_atTop {Nr : ℕ} (hNr : 1 ≤ Nr)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Nr) :
    Tendsto (uncodedMBMUnionBoundError Nr r) atTop (𝓝 0) := by
  have hlim_hi : Tendsto (fun snr : ℝ ↦ ((2 : ℝ) ^ Nr * Real.Gamma ((Nr : ℝ) + 1 / 2) /
      (Real.sqrt Real.pi * Real.Gamma ((Nr : ℝ) + 1))) * snr ^ (-((Nr : ℝ) - r))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < (Nr : ℝ) - r)).const_mul _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with snr _
    rw [uncodedMBMUnionBoundError_def]
    have hM2 : (2 : ℝ) ≤ uncodedConstellationSize r snr :=
      Nat.ofNat_le_cast.mpr (two_le_uncodedConstellationSize r snr)
    exact mul_nonneg (by linarith) (exactPEPIntegral_nonneg _ _)
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with snr hsnr
    exact uncodedMBMUnionBoundError_le_highSNR hNr hr0 hsnr

/-- When $r < N_r$, the actual uncoded MBM ensemble ML decoding error probability vanishes as
$\mathsf{snr} \to \infty$. -/
theorem tendsto_uncodedMBMEnsembleMLError_atTop {Nr : ℕ} (hNr : 1 ≤ Nr)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Nr) :
    Tendsto (uncodedMBMEnsembleMLError Nr r) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_uncodedMBMUnionBoundError_atTop hNr hr0 hr)
    (Eventually.of_forall fun snr ↦ uncodedMBMEnsembleMLError_nonneg Nr r snr)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
        exact uncodedMBMEnsembleMLError_le_unionBound hNr hsnr)

/-- **Theorem (Uncoded SIMO-MBM Diversity-Multiplexing Trade-off, Section 4)**:
For any $N_r \ge 1$ receive antennas ($n = 2 N_r$ real dimensions) and spatial multiplexing
gain $r \ge 0$, uncoded Media-Based Modulation with constellation size
$M(\mathsf{snr}) = \max(2, \lfloor \mathsf{snr}^r \rfloor)$ achieves the DMT pair
$(r, N_r - r)$ on `uncodedMBMUnionBoundError`, while upper-bounding the actual ensemble ML
decoding error probability `uncodedMBMEnsembleMLError` by `uncodedMBMUnionBoundError` (for all
$\mathsf{snr} > 0$) and by $\mathsf{snr}^{-(N_r - r - \varepsilon)}$ eventually for every
$\varepsilon > 0$. -/
theorem uncoded_mbm_achieves_dmt {Nr : ℕ} (hNr : 1 ≤ Nr) {r : ℝ} (hr : 0 ≤ r) :
    AchievesDMT (uncodedMBMRate r) (uncodedMBMUnionBoundError Nr r) r ((Nr : ℝ) - r) ∧
      (∀ snr : ℝ, 0 < snr →
        uncodedMBMEnsembleMLError Nr r snr ≤ uncodedMBMUnionBoundError Nr r snr) ∧
      (∀ ε > 0, ∀ᶠ snr in atTop,
        uncodedMBMEnsembleMLError Nr r snr ≤ snr ^ (-(((Nr : ℝ) - r) - ε))) :=
  ⟨(achievesDMT_def _ _ _ _).mpr
      ⟨uncoded_mbm_achievesMultiplexingGain hr, uncoded_mbm_achievesDiversityGain hNr hr⟩,
    fun _ hsnr ↦ uncodedMBMEnsembleMLError_le_unionBound hNr hsnr,
    fun _ hε ↦ uncodedMBMEnsembleMLError_eventually_le_rpow hNr hr hε⟩

/-! ### Two-Sided DMT for Actual Uncoded Ensemble ML Decoding Error Probability -/

private lemma gaussianReal_real_Icc_sqrt_eq {snr : ℝ≥0} (hsnr : 0 < snr) :
    (gaussianReal 0 snr).real (Icc (-Real.sqrt snr) (Real.sqrt snr)) =
      (gaussianReal 0 1).real (Icc (-1 : ℝ) 1) := by
  have hsnr_pos : (0 : ℝ) < snr := NNReal.coe_pos.mpr hsnr
  have hsqrt_pos : 0 < Real.sqrt snr := Real.sqrt_pos.mpr hsnr_pos
  let a : ℝ := (Real.sqrt snr)⁻¹
  have ha_sq : NNReal.mk (a ^ 2) (sq_nonneg a) * snr = 1 := by
    ext; change a ^ 2 * (snr : ℝ) = 1
    simp only [a, inv_pow, Real.sq_sqrt hsnr_pos.le]
    exact inv_mul_cancel₀ hsnr_pos.ne'
  have hmap : (gaussianReal 0 snr).map (a * ·) = gaussianReal 0 1 := by
    rw [gaussianReal_map_const_mul, mul_zero, ha_sq]
  have hpre : (a * ·) ⁻¹' Icc (-1 : ℝ) 1 = Icc (-Real.sqrt snr) (Real.sqrt snr) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Icc, a, inv_mul_eq_div, le_div_iff₀ hsqrt_pos,
      div_le_iff₀ hsqrt_pos, neg_one_mul, one_mul]
  rw [← hpre, Measure.real_def, ← Measure.map_apply (measurable_const_mul a) measurableSet_Icc,
    hmap, ← Measure.real_def]

private lemma gaussianReal_zero_one_Icc_neg_one_one_pos :
    0 < (gaussianReal 0 1).real (Icc (-1 : ℝ) 1) := by
  have hsub : Ioc (0 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 := fun x ⟨h0, h1⟩ ↦ ⟨by linarith, h1⟩
  have hdiff : Ioc (0 : ℝ) 1 = Ioi (0 : ℝ) \ Ioi (1 : ℝ) := by
    ext x; simp
  have hle := measureReal_mono (μ := gaussianReal 0 1) hsub
  rw [hdiff, measureReal_sdiff (fun x hx ↦ lt_trans zero_lt_one hx) measurableSet_Ioi,
    ← gaussianQ_eq_measureReal_Ioi, ← gaussianQ_eq_measureReal_Ioi] at hle
  have hq : gaussianQ 1 < gaussianQ 0 := strictAnti_gaussianQ zero_lt_one
  linarith

private lemma gaussianReal_real_Icc_centered_ge {snr : ℝ≥0} (hsnr1 : 1 ≤ (snr : ℝ))
    {v δ : ℝ} (hv : |v| ≤ Real.sqrt snr) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (2 * δ / Real.sqrt (2 * Real.pi)) * Real.exp (-2) * (snr : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (gaussianReal 0 snr).real (Icc (v - δ) (v + δ)) := by
  have hsnr_pos : (0 : ℝ) < snr := lt_of_lt_of_le zero_lt_one hsnr1
  have hsnr_ne : snr ≠ 0 := NNReal.coe_ne_zero.mp hsnr_pos.ne'
  have hsqrt_ge1 : 1 ≤ Real.sqrt snr := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hsnr1
  let C : ℝ := (Real.sqrt (2 * Real.pi * (snr : ℝ)))⁻¹ * Real.exp (-2)
  have hC_nn : 0 ≤ C := by positivity
  have hpt : ∀ x ∈ Icc (v - δ) (v + δ), ENNReal.ofReal C ≤ gaussianPDF 0 snr x := by
    intro x hx
    rw [gaussianPDF_def]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [gaussianPDFReal_def, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hx_abs : |x| ≤ 2 * Real.sqrt snr := by
      have hxv : |x - v| ≤ δ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hsum : |x| ≤ |x - v| + |v| := by
        simpa [sub_add_cancel] using abs_add_le (x - v) v
      linarith
    have hx_sq : x ^ 2 ≤ 4 * (snr : ℝ) := by
      calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        _ ≤ (2 * Real.sqrt snr) ^ 2 := by gcongr
        _ = 4 * (snr : ℝ) := by rw [mul_pow, Real.sq_sqrt hsnr_pos.le]; ring
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity : 0 < 2 * (snr : ℝ))]
    linarith
  have hlint : ENNReal.ofReal C * volume (Icc (v - δ) (v + δ)) ≤
      (gaussianReal 0 snr) (Icc (v - δ) (v + δ)) := by
    rw [gaussianReal_apply 0 hsnr_ne]
    calc ENNReal.ofReal C * volume (Icc (v - δ) (v + δ))
        = ∫⁻ _ in Icc (v - δ) (v + δ), ENNReal.ofReal C := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Icc (v - δ) (v + δ), gaussianPDF 0 snr x :=
          setLIntegral_mono' measurableSet_Icc hpt
  have hreal : (C * (2 * δ)) ≤ (gaussianReal 0 snr).real (Icc (v - δ) (v + δ)) := by
    have hvol : volume (Icc (v - δ) (v + δ)) = ENNReal.ofReal (2 * δ) := by
      rw [Real.volume_Icc, show (v + δ) - (v - δ) = 2 * δ by ring]
    rw [hvol, ← ENNReal.ofReal_mul hC_nn] at hlint
    have hto := ENNReal.toReal_mono (measure_ne_top (gaussianReal 0 snr) _) hlint
    rwa [ENNReal.toReal_ofReal (by positivity), ← Measure.real_def] at hto
  refine le_trans (le_of_eq ?_) hreal
  have hsqrt_mul : Real.sqrt (2 * Real.pi * (snr : ℝ)) =
      Real.sqrt (2 * Real.pi) * Real.sqrt snr :=
    Real.sqrt_mul (by positivity) _
  have hpow : ((snr : ℝ) ^ (-(1 / 2 : ℝ))) = (Real.sqrt snr)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hsnr_pos.le]
  simp only [C]
  rw [hsqrt_mul, mul_inv, hpow]
  ring

private lemma one_sub_one_sub_pow_ge {p₀ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1) (k : ℕ) :
    (k : ℝ) * p₀ / (1 + (k : ℝ) * p₀) ≤ 1 - (1 - p₀) ^ k := by
  have h1p : 0 < 1 + p₀ := by linarith
  have hle_inv : 1 - p₀ ≤ (1 + p₀)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ h1p]
    nlinarith [sq_nonneg p₀]
  have hpow1 : (1 - p₀) ^ k ≤ ((1 + p₀) ^ k)⁻¹ := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by linarith) hle_inv k
  have hbern : 1 + (k : ℝ) * p₀ ≤ (1 + p₀) ^ k := one_add_mul_le_pow (by linarith) k
  have hpow2 : ((1 + p₀) ^ k)⁻¹ ≤ (1 + (k : ℝ) * p₀)⁻¹ := by
    rw [inv_le_inv₀ (pow_pos h1p k) (by positivity)]
    exact hbern
  have hdiv : 1 - (1 + (k : ℝ) * p₀)⁻¹ = (k : ℝ) * p₀ / (1 + (k : ℝ) * p₀) := by
    have hpos : (0 : ℝ) < 1 + (k : ℝ) * p₀ := by positivity
    field_simp [hpos.ne']
    ring
  linarith

private lemma awgn_mlDecodingError_prob_ge_of_close {M n : ℕ}
    {h : Fin M → EuclideanSpace ℝ (Fin n)} {m₀ i : Fin M} (hne : i ≠ m₀)
    (hclose : ‖h m₀ - h i‖ ≤ 1) :
    gaussianQ (1 / 2) ≤
      (awgnMeasure n).real
        {z : Fin n → ℝ | mlDecodingErrorEvent h m₀ (h m₀ + WithLp.toLp 2 z)} := by
  let pairSet : Set (Fin n → ℝ) :=
    {z : Fin n → ℝ | mlPairwiseErrorEvent (h m₀) (h i) (h m₀ + WithLp.toLp 2 z)}
  have hsub : pairSet ⊆
      {z : Fin n → ℝ | mlDecodingErrorEvent h m₀ (h m₀ + WithLp.toLp 2 z)} := fun z hz ↦ by
    rw [Set.mem_ofPred_eq, mlDecodingErrorEvent_def]
    exact ⟨i, hne, hz⟩
  have hmono : (awgnMeasure n).real pairSet ≤
      (awgnMeasure n).real
        {z : Fin n → ℝ | mlDecodingErrorEvent h m₀ (h m₀ + WithLp.toLp 2 z)} :=
    measureReal_mono hsub
  refine le_trans ?_ hmono
  by_cases heq : h m₀ = h i
  · have huniv : pairSet = Set.univ := by
      ext z; simp [pairSet, mlPairwiseErrorEvent_def, heq]
    rw [huniv, probReal_univ]
    exact (gaussianQ_lt_one (1 / 2)).le
  · rw [show (awgnMeasure n).real pairSet = gaussianQ (‖h m₀ - h i‖ / 2) from
      awgn_mlPairwiseError_prob heq]
    exact antitone_gaussianQ (by linarith)

/-- **High-SNR lower bound on actual uncoded MBM ensemble ML decoding error probability**:
for $N_r \ge 1$, $0 \le r \le N_r$, and $\mathsf{snr} \ge 2$, there exists a positive constant
$C_1 > 0$ depending only on $N_r$ such that
$$C_1\, \mathsf{snr}^{-(N_r - r)} \le
\mathbb{E}_{\mathbf{h}}\!\left[\mathbb{P}_{\mathbf{z}}\!\left(
\mathcal{E}_{\mathrm{ML}}(\mathbf{h}, m_0)\right)\right].$$ -/
theorem uncodedMBMEnsembleMLError_ge_highSNR {Nr : ℕ} (hNr : 1 ≤ Nr)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ Nr) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ snr : ℝ, 2 ≤ snr →
      C₁ * snr ^ (-((Nr : ℝ) - r)) ≤ uncodedMBMEnsembleMLError Nr r snr := by
  let n : ℕ := realDim Nr
  have hn : 1 ≤ n := by dsimp [n]; rw [realDim_eq]; omega
  let c₀ : ℝ := (gaussianReal 0 1).real (Icc (-1 : ℝ) 1)
  have hc₀_pos : 0 < c₀ := gaussianReal_zero_one_Icc_neg_one_one_pos
  let δ : ℝ := 1 / (2 * (n : ℝ))
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  let c₁ : ℝ := (2 * δ / Real.sqrt (2 * Real.pi)) * Real.exp (-2)
  have hc₁_pos : 0 < c₁ := by positivity
  let C_box : ℝ := c₁ ^ n
  have hC_box_pos : 0 < C_box := pow_pos hc₁_pos n
  let C₁ : ℝ := gaussianQ (1 / 2) * c₀ ^ n * ((1 / 3 : ℝ) * C_box / (1 + C_box))
  have hC₁_pos : 0 < C₁ := mul_pos (mul_pos (gaussianQ_pos (1 / 2)) (pow_pos hc₀_pos n))
    (div_pos (mul_pos (by norm_num) hC_box_pos) (by linarith))
  refine ⟨C₁, hC₁_pos, fun snr hsnr2 ↦ ?_⟩
  have hsnr1 : 1 ≤ snr := by linarith
  have hsnr_pos : 0 < snr := by linarith
  let snr_nn : ℝ≥0 := Real.toNNReal snr
  have hsnr_nn_coe : (snr_nn : ℝ) = snr := Real.coe_toNNReal snr hsnr_pos.le
  have hsnr_nn_pos : 0 < snr_nn := Real.toNNReal_pos.mpr hsnr_pos
  let M : ℕ := uncodedConstellationSize r snr
  have hM2 : 2 ≤ M := two_le_uncodedConstellationSize r snr
  let m₀ : Fin M := ⟨0, Nat.lt_of_lt_of_le zero_lt_two hM2⟩
  let B₀ : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Icc (-Real.sqrt snr) (Real.sqrt snr)
  let B₁ : (Fin n → ℝ) → Set (Fin n → ℝ) := fun v ↦
    Set.univ.pi fun d : Fin n ↦ Icc (v d - δ) (v d + δ)
  let G : Set (Fin M → Fin n → ℝ) :=
    {h : Fin M → Fin n → ℝ | h m₀ ∈ B₀ ∧ ∃ i : Fin M, i ≠ m₀ ∧ h i ∈ B₁ (h m₀)}
  have hB₀_meas : MeasurableSet B₀ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hG_meas : MeasurableSet G := by
    have hG_eq : G = (Function.eval m₀ ⁻¹' B₀) ∩
        ⋃ i ∈ Finset.univ.erase m₀,
          (⋂ d : Fin n, {h : Fin M → Fin n → ℝ | h m₀ d - δ ≤ h i d}) ∩
          (⋂ d : Fin n, {h : Fin M → Fin n → ℝ | h i d ≤ h m₀ d + δ}) := by
      ext h
      simp only [G, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, Finset.mem_erase,
        Finset.mem_univ, and_true, mem_ofPred_eq, B₁, Set.mem_pi, Set.mem_iInter, Set.mem_Icc,
        Function.eval, exists_prop]
      exact ⟨fun ⟨h0, i, hne, hi⟩ ↦
          ⟨h0, i, hne, fun d ↦ (hi d (Set.mem_univ d)).1, fun d ↦ (hi d (Set.mem_univ d)).2⟩,
        fun ⟨h0, i, hne, h1, h2⟩ ↦ ⟨h0, i, hne, fun d _ ↦ ⟨h1 d, h2 d⟩⟩⟩
    rw [hG_eq]
    refine (hB₀_meas.preimage (measurable_pi_apply m₀)).inter
      (Finset.measurableSet_biUnion _ fun i _ ↦ MeasurableSet.inter
        (MeasurableSet.iInter fun d ↦ measurableSet_le
          (by fun_prop : Measurable fun h : Fin M → Fin n → ℝ ↦ h m₀ d - δ)
          (by fun_prop : Measurable fun h : Fin M → Fin n → ℝ ↦ h i d))
        (MeasurableSet.iInter fun d ↦ measurableSet_le
          (by fun_prop : Measurable fun h : Fin M → Fin n → ℝ ↦ h i d)
          (by fun_prop : Measurable fun h : Fin M → Fin n → ℝ ↦ h m₀ d + δ)))
  have h_close_on_G : ∀ h ∈ G,
      gaussianQ (1 / 2) ≤ (awgnMeasure n).real {z : Fin n → ℝ | mlDecodingErrorEvent
        (fun m ↦ WithLp.toLp 2 (h m)) m₀ (WithLp.toLp 2 (h m₀) + WithLp.toLp 2 z)} := by
    intro h ⟨_, i, hne, hiB⟩
    refine awgn_mlDecodingError_prob_ge_of_close hne ?_
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_one.mpr ?_
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ d : Fin n, ‖(WithLp.toLp 2 (h m₀) - WithLp.toLp 2 (h i)).ofLp d‖ ^ 2 ≤
        δ ^ 2 := fun d ↦ by
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have hd := hiB d (Set.mem_univ d)
      rw [Set.mem_Icc] at hd
      have habs : |h m₀ d - h i d| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
      calc (h m₀ d - h i d) ^ 2 = |h m₀ d - h i d| ^ 2 := (sq_abs _).symm
        _ ≤ δ ^ 2 := by gcongr
    calc ∑ d : Fin n, ‖(WithLp.toLp 2 (h m₀) - WithLp.toLp 2 (h i)).ofLp d‖ ^ 2
        ≤ ∑ _d : Fin n, δ ^ 2 := Finset.sum_le_sum fun d _ ↦ hterm d
      _ = (n : ℝ) * δ ^ 2 := by simp
      _ = 1 / (4 * (n : ℝ)) := by dsimp [δ]; field_simp; ring
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
          linarith
  have hint_ml : Integrable (fun h : Fin M → Fin n → ℝ ↦
      (awgnMeasure n).real {z : Fin n → ℝ | mlDecodingErrorEvent
        (fun m ↦ WithLp.toLp 2 (h m)) m₀ (WithLp.toLp 2 (h m₀) + WithLp.toLp 2 z)})
      (mbmEnsembleMeasure M n snr_nn) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    let normSqFn : (Fin n → ℝ) → ℝ := fun v ↦ ∑ d : Fin n, v d ^ 2
    have hnorm_sq_eq : ∀ u v : Fin n → ℝ,
        ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖ ^ 2 = normSqFn (u - v) := fun u v ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun d _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    have hnorm_single : ∀ u : Fin n → ℝ, ‖WithLp.toLp 2 u‖ ^ 2 = normSqFn u := fun u ↦ by
      simpa using hnorm_sq_eq u 0
    have hmeas_set : MeasurableSet
        {p : (Fin M → Fin n → ℝ) × (Fin n → ℝ) |
          mlDecodingErrorEvent (fun m ↦ WithLp.toLp 2 (p.1 m)) m₀
            (WithLp.toLp 2 (p.1 m₀) + WithLp.toLp 2 p.2)} := by
      have hset_eq : {p : (Fin M → Fin n → ℝ) × (Fin n → ℝ) |
          mlDecodingErrorEvent (fun m ↦ WithLp.toLp 2 (p.1 m)) m₀
            (WithLp.toLp 2 (p.1 m₀) + WithLp.toLp 2 p.2)} =
          ⋃ i ∈ Finset.univ.erase m₀,
            {p : (Fin M → Fin n → ℝ) × (Fin n → ℝ) |
              normSqFn ((p.1 m₀ + p.2) - p.1 i) ≤ normSqFn ((p.1 m₀ + p.2) - p.1 m₀)} := by
        ext p
        simp [mlDecodingErrorEvent_def, mlPairwiseErrorEvent_def, hnorm_sq_eq, hnorm_single,
          and_comm]
      rw [hset_eq]
      refine Finset.measurableSet_biUnion _ fun i _ ↦ measurableSet_le ?_ ?_
      · exact (by fun_prop : Continuous normSqFn).measurable.comp
          ((((measurable_pi_apply m₀).comp measurable_fst).add measurable_snd).sub
            ((measurable_pi_apply i).comp measurable_fst))
      · exact (by fun_prop : Continuous normSqFn).measurable.comp
          ((((measurable_pi_apply m₀).comp measurable_fst).add measurable_snd).sub
            ((measurable_pi_apply m₀).comp measurable_fst))
    exact (measurable_measure_prodMk_left hmeas_set).ennreal_toReal.aestronglyMeasurable
  have hint_ind : Integrable (G.indicator fun _ : Fin M → Fin n → ℝ ↦ gaussianQ (1 / 2))
      (mbmEnsembleMeasure M n snr_nn) :=
    (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator hG_meas
  have hml_ge_ind : gaussianQ (1 / 2) * (mbmEnsembleMeasure M n snr_nn).real G ≤
      uncodedMBMEnsembleMLError Nr r snr := by
    rw [uncodedMBMEnsembleMLError_def]
    have hle := integral_mono hint_ind hint_ml fun h ↦ by
      by_cases hh : h ∈ G
      · simp only [indicator_of_mem hh]
        exact h_close_on_G h hh
      · simp only [indicator_of_notMem hh]
        exact measureReal_nonneg
    rw [integral_indicator hG_meas, setIntegral_const, smul_eq_mul, mul_comm] at hle
    exact hle
  -- Split Fin M at m₀ using TauCeti.measurePreserving_piSplitAt
  let eSplit := Equiv.piSplitAt m₀ (fun _ : Fin M ↦ Fin n → ℝ)
  have heSplit_symm_meas : Measurable (eSplit.symm :
      (Fin n → ℝ) × ({i : Fin M // i ≠ m₀} → Fin n → ℝ) → Fin M → Fin n → ℝ) :=
    measurable_pi_iff.mpr fun j ↦ by
      by_cases hj : j = m₀
      · subst hj; simpa [eSplit, Equiv.piSplitAt] using measurable_fst
      · have hfn : (fun p : (Fin n → ℝ) × ({i : Fin M // i ≠ m₀} → Fin n → ℝ) ↦
            eSplit.symm p j) = fun p ↦ p.2 ⟨j, hj⟩ := by
          ext p d; simp [eSplit, Equiv.piSplitAt, hj]
        rw [hfn]
        exact (measurable_pi_apply (⟨j, hj⟩ : {i : Fin M // i ≠ m₀})).comp measurable_snd
  have hmp_split := TauCeti.measurePreserving_piSplitAt
    (fun _ : Fin M ↦ mbmPointMeasure n snr_nn) m₀
  rw [← mbmEnsembleMeasure_def] at hmp_split
  let μ₀ : Measure (Fin n → ℝ) := mbmPointMeasure n snr_nn
  let μ₁ : Measure ({i : Fin M // i ≠ m₀} → Fin n → ℝ) :=
    Measure.pi fun _ ↦ mbmPointMeasure n snr_nn
  let G' : Set ((Fin n → ℝ) × ({i : Fin M // i ≠ m₀} → Fin n → ℝ)) := eSplit.symm ⁻¹' G
  have hG'_meas : MeasurableSet G' := hG_meas.preimage heSplit_symm_meas
  have hG_real : (mbmEnsembleMeasure M n snr_nn).real G = (μ₀.prod μ₁).real G' := by
    have hpre : eSplit ⁻¹' G' = G := by
      ext h; simp [G']
    dsimp only [μ₀, μ₁]
    rw [Measure.real_def, Measure.real_def, ← hpre,
      hmp_split.measure_preimage hG'_meas.nullMeasurableSet]
  have hB₀_prob : μ₀.real B₀ = c₀ ^ n := by
    rw [Measure.real_def, show μ₀ = mbmPointMeasure n snr_nn from rfl, mbmPointMeasure_def,
      Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [← Measure.real_def, ← hsnr_nn_coe]
    exact gaussianReal_real_Icc_sqrt_eq hsnr_nn_pos
  let p_box : ℝ := C_box * snr ^ (-(Nr : ℝ))
  have hp_box_nn : 0 ≤ p_box := by positivity
  have hp_box_le1 : p_box ≤ 1 := by
    have hB₁_zero : (mbmPointMeasure n snr_nn).real (B₁ 0) ≤ 1 := measureReal_le_one
    have hzero_le : p_box ≤ (mbmPointMeasure n snr_nn).real (B₁ 0) := by
      rw [mbmPointMeasure_def, Measure.real_def, Measure.pi_pi, ENNReal.toReal_prod]
      have hcard_n : (-(1 / 2 : ℝ)) * (n : ℝ) = -(Nr : ℝ) := by
        dsimp [n]; rw [realDim_eq]; push_cast; ring
      calc p_box = (c₁ * (snr_nn : ℝ) ^ (-(1 / 2 : ℝ))) ^ n := by
            rw [show p_box = c₁ ^ n * snr ^ (-(Nr : ℝ)) from rfl,
              ← hcard_n, Real.rpow_mul_natCast hsnr_pos.le, hsnr_nn_coe, ← mul_pow c₁ _ n]
        _ = ∏ _d : Fin n, (c₁ * (snr_nn : ℝ) ^ (-(1 / 2 : ℝ))) := by simp
        _ ≤ ∏ d : Fin n, ((gaussianReal 0 snr_nn) (Icc ((0 : Fin n → ℝ) d - δ)
              ((0 : Fin n → ℝ) d + δ))).toReal := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun d _ ↦ ?_
            rw [← Measure.real_def]
            refine gaussianReal_real_Icc_centered_ge (by linarith [hsnr_nn_coe]) ?_ hδ0 hδ1
            simp [Real.sqrt_nonneg]
    exact hzero_le.trans hB₁_zero
  let q_unc : ℝ := ((M - 1 : ℕ) : ℝ) * p_box / (1 + ((M - 1 : ℕ) : ℝ) * p_box)
  have hq_unc_nn : 0 ≤ q_unc := by positivity
  have hslice_ge : ∀ v ∈ B₀, ENNReal.ofReal q_unc ≤ μ₁ (Prod.mk v ⁻¹' G') := by
    intro v hv_mem
    have hv : ∀ d : Fin n, |v d| ≤ Real.sqrt snr := fun d ↦ by
      have hd := hv_mem d (Set.mem_univ d)
      rw [Set.mem_Icc] at hd
      exact abs_le.mpr hd
    let avoid : Set ({i : Fin M // i ≠ m₀} → Fin n → ℝ) :=
      Set.univ.pi fun _ : {i : Fin M // i ≠ m₀} ↦ (B₁ v)ᶜ
    have hsub_compl : avoidᶜ ⊆ Prod.mk v ⁻¹' G' := by
      intro h₁ hh₁
      simp only [Set.mem_compl_iff, avoid, Set.mem_pi, Set.mem_univ, true_implies, not_forall,
        not_notMem] at hh₁
      obtain ⟨j, hj⟩ := hh₁
      change eSplit.symm (v, h₁) ∈ G
      refine ⟨?_, j.1, j.2, ?_⟩
      · have h_m0 : eSplit.symm (v, h₁) m₀ = v := by
          simp [eSplit, Equiv.piSplitAt]
        rwa [h_m0]
      · have h_m0 : eSplit.symm (v, h₁) m₀ = v := by simp [eSplit, Equiv.piSplitAt]
        have h_j : eSplit.symm (v, h₁) j.1 = h₁ j := by
          simp [eSplit, Equiv.piSplitAt, j.2]
        rwa [h_m0, h_j]
    have hB₁_meas : MeasurableSet (B₁ v) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have havoid_meas : MeasurableSet avoid := MeasurableSet.univ_pi fun _ ↦ hB₁_meas.compl
    have hpv_ge : p_box ≤ (mbmPointMeasure n snr_nn).real (B₁ v) := by
      rw [mbmPointMeasure_def, Measure.real_def, Measure.pi_pi, ENNReal.toReal_prod]
      have hcard_n : (-(1 / 2 : ℝ)) * (n : ℝ) = -(Nr : ℝ) := by
        dsimp [n]; rw [realDim_eq]; push_cast; ring
      calc p_box = (c₁ * (snr_nn : ℝ) ^ (-(1 / 2 : ℝ))) ^ n := by
            rw [show p_box = c₁ ^ n * snr ^ (-(Nr : ℝ)) from rfl,
              ← hcard_n, Real.rpow_mul_natCast hsnr_pos.le, hsnr_nn_coe, ← mul_pow c₁ _ n]
        _ = ∏ _d : Fin n, (c₁ * (snr_nn : ℝ) ^ (-(1 / 2 : ℝ))) := by simp
        _ ≤ ∏ d : Fin n, ((gaussianReal 0 snr_nn) (Icc (v d - δ) (v d + δ))).toReal := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun d _ ↦ ?_
            rw [← Measure.real_def]
            refine gaussianReal_real_Icc_centered_ge (by linarith [hsnr_nn_coe]) ?_ hδ0 hδ1
            simpa [hsnr_nn_coe] using hv d
    have havoid_real : μ₁.real avoid = (1 - (mbmPointMeasure n snr_nn).real (B₁ v)) ^ (M - 1) := by
      dsimp only [avoid, μ₁]
      rw [Measure.real_def, Measure.pi_pi, ENNReal.toReal_prod]
      have hcard_sub : Fintype.card {i : Fin M // i ≠ m₀} = M - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      rw [Finset.prod_const, Finset.card_univ, hcard_sub]
      congr 1
      rw [← Measure.real_def, measureReal_compl hB₁_meas, probReal_univ]
    have hcomp_real : q_unc ≤ μ₁.real (avoidᶜ) := by
      rw [measureReal_compl havoid_meas, probReal_univ, havoid_real]
      have h1 : (1 - (mbmPointMeasure n snr_nn).real (B₁ v)) ^ (M - 1) ≤ (1 - p_box) ^ (M - 1) :=
        pow_le_pow_left₀
          (by have := measureReal_le_one (μ := mbmPointMeasure n snr_nn) (s := B₁ v); linarith)
          (by linarith) (M - 1)
      have h2 := one_sub_one_sub_pow_ge hp_box_nn hp_box_le1 (M - 1)
      linarith
    have hcomp_enn : ENNReal.ofReal q_unc ≤ μ₁ (avoidᶜ) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ₁ avoidᶜ)]
      exact ENNReal.ofReal_le_ofReal (by rwa [← Measure.real_def])
    exact hcomp_enn.trans (measure_mono hsub_compl)
  have hprod_ge : q_unc * c₀ ^ n ≤ (mbmEnsembleMeasure M n snr_nn).real G := by
    rw [hG_real, Measure.real_def]
    have hprod_eq : ∫⁻ v, μ₁ (Prod.mk v ⁻¹' G') ∂μ₀ = (μ₀.prod μ₁) G' :=
      (Measure.prod_apply hG'_meas).symm
    have hlint : ENNReal.ofReal q_unc * μ₀ B₀ ≤ (μ₀.prod μ₁) G' := by
      rw [← hprod_eq]
      calc ENNReal.ofReal q_unc * μ₀ B₀
          = ∫⁻ _ in B₀, ENNReal.ofReal q_unc ∂μ₀ := by rw [setLIntegral_const]
        _ ≤ ∫⁻ v in B₀, μ₁ (Prod.mk v ⁻¹' G') ∂μ₀ :=
            setLIntegral_mono' hB₀_meas hslice_ge
        _ ≤ ∫⁻ v, μ₁ (Prod.mk v ⁻¹' G') ∂μ₀ := setLIntegral_le_lintegral _ _
    have hto := ENNReal.toReal_mono (measure_ne_top _ _) hlint
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq_unc_nn, ← Measure.real_def, hB₀_prob] at hto
  -- Combine with M - 1 scaling: (1/3) * snr^r ≤ M - 1 ≤ snr^r
  have hM_sub_ge : (1 / 3 : ℝ) * snr ^ r ≤ ((M - 1 : ℕ) : ℝ) := by
    have h1 : (1 : ℕ) ≤ M := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
    exact third_rpow_le_uncodedConstellationSize_sub_one r snr
  have hM_sub_le : ((M - 1 : ℕ) : ℝ) ≤ snr ^ r := by
    have h1 : (1 : ℕ) ≤ M := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
    exact uncodedConstellationSize_sub_one_le_rpow hr0 hsnr1
  have hden_le : 1 + ((M - 1 : ℕ) : ℝ) * p_box ≤ 1 + C_box := by
    have hprod_le : ((M - 1 : ℕ) : ℝ) * p_box ≤ C_box := by
      calc ((M - 1 : ℕ) : ℝ) * p_box
          ≤ snr ^ r * (C_box * snr ^ (-(Nr : ℝ))) :=
            mul_le_mul hM_sub_le le_rfl hp_box_nn (by positivity)
        _ = C_box * snr ^ (-((Nr : ℝ) - r)) := by
            rw [mul_left_comm, ← Real.rpow_add hsnr_pos]; congr 2; ring
        _ ≤ C_box * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ hC_box_pos.le
            exact Real.rpow_le_one_of_one_le_of_nonpos hsnr1 (by linarith)
        _ = C_box := mul_one _
    linarith
  have hq_unc_ge : ((1 / 3 : ℝ) * C_box / (1 + C_box)) * snr ^ (-((Nr : ℝ) - r)) ≤ q_unc := by
    have hnum_ge : ((1 / 3 : ℝ) * C_box) * snr ^ (-((Nr : ℝ) - r)) ≤
        ((M - 1 : ℕ) : ℝ) * p_box := by
      calc ((1 / 3 : ℝ) * C_box) * snr ^ (-((Nr : ℝ) - r))
          = ((1 / 3 : ℝ) * snr ^ r) * (C_box * snr ^ (-(Nr : ℝ))) := by
            rw [show snr ^ (-((Nr : ℝ) - r)) = snr ^ r * snr ^ (-(Nr : ℝ)) by
              rw [← Real.rpow_add hsnr_pos]; congr 1; ring]
            ring
        _ ≤ ((M - 1 : ℕ) : ℝ) * p_box :=
            mul_le_mul_of_nonneg_right hM_sub_ge hp_box_nn
    calc ((1 / 3 : ℝ) * C_box / (1 + C_box)) * snr ^ (-((Nr : ℝ) - r))
        = (((1 / 3 : ℝ) * C_box) * snr ^ (-((Nr : ℝ) - r))) / (1 + C_box) := by ring
      _ ≤ (((M - 1 : ℕ) : ℝ) * p_box) / (1 + C_box) :=
          div_le_div_of_nonneg_right hnum_ge (by positivity)
      _ ≤ (((M - 1 : ℕ) : ℝ) * p_box) / (1 + ((M - 1 : ℕ) : ℝ) * p_box) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
  calc C₁ * snr ^ (-((Nr : ℝ) - r))
      = gaussianQ (1 / 2) * ((((1 / 3 : ℝ) * C_box / (1 + C_box)) *
          snr ^ (-((Nr : ℝ) - r))) * c₀ ^ n) := by simp only [C₁]; ring
    _ ≤ gaussianQ (1 / 2) * (q_unc * c₀ ^ n) := by
        refine mul_le_mul_of_nonneg_left ?_ (gaussianQ_nonneg _)
        exact mul_le_mul_of_nonneg_right hq_unc_ge (pow_nonneg hc₀_pos.le n)
    _ ≤ gaussianQ (1 / 2) * (mbmEnsembleMeasure M n snr_nn).real G :=
        mul_le_mul_of_nonneg_left hprod_ge (gaussianQ_nonneg _)
    _ ≤ uncodedMBMEnsembleMLError Nr r snr := hml_ge_ind

/-- Actual uncoded MBM ensemble ML decoding error probability achieves diversity gain $d = N_r - r$
for every $N_r \ge 1$ and $0 \le r \le N_r$. -/
theorem uncoded_mbm_ml_achievesDiversityGain {Nr : ℕ} (hNr : 1 ≤ Nr)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ Nr) :
    AchievesDiversityGain (uncodedMBMEnsembleMLError Nr r) ((Nr : ℝ) - r) := by
  obtain ⟨C₁, hC₁, hge⟩ := uncodedMBMEnsembleMLError_ge_highSNR hNr hr0 hr
  refine achievesDiversityGain_of_sandwich (C₁ := C₁)
    (C₂ := (2 : ℝ) ^ Nr * Real.Gamma ((Nr : ℝ) + 1 / 2) /
      (Real.sqrt Real.pi * Real.Gamma ((Nr : ℝ) + 1))) hC₁ ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with snr hsnr
  exact ⟨hge snr hsnr, uncodedMBMEnsembleMLError_le_highSNR hNr hr0 hsnr⟩

/-- **Theorem (Uncoded SIMO-MBM Ensemble ML Diversity-Multiplexing Trade-off, Section 4)**:
For any $N_r \ge 1$ receive antennas ($n = 2 N_r$ real dimensions) and spatial multiplexing
gain $0 \le r \le N_r$, uncoded Media-Based Modulation with constellation size
$M(\mathsf{snr}) = \max(2, \lfloor \mathsf{snr}^r \rfloor)$ achieves the exact two-sided DMT pair
$(r, N_r - r)$ for the actual ensemble ML decoding error probability
`uncodedMBMEnsembleMLError`. -/
theorem uncoded_mbm_ml_achieves_dmt {Nr : ℕ} (hNr : 1 ≤ Nr)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ Nr) :
    AchievesDMT (uncodedMBMRate r) (uncodedMBMEnsembleMLError Nr r) r ((Nr : ℝ) - r) :=
  (achievesDMT_def _ _ _ _).mpr
    ⟨uncoded_mbm_achievesMultiplexingGain hr0, uncoded_mbm_ml_achievesDiversityGain hNr hr0 hr⟩

end Papers.arxiv_2202_02882
end
