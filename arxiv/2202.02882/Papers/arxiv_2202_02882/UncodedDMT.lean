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
import Papers.arxiv_2202_02882.ExactPEP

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
  `Papers.arxiv_2202_02882.uncodedMBMUnionBoundError`, and
  `Papers.arxiv_2202_02882.uncoded_mbm_achieves_dmt`: high-SNR asymptotics, ensemble ML error
  bounds, and proof that uncoded SIMO-MBM with $N_r$ receive antennas achieves the DMT pair
  $(r, N_r - r)$ for the union-bound error probability `uncodedMBMUnionBoundError` while bounding
  `uncodedMBMEnsembleMLError` by `snr ^ (-((N_r - r) - ε))`.

## Source correspondence

- `DMT_arxiv.tex` (`arXiv:2202.02882v1`):
  - Section 4 (, lines 146–168):
    - `\eqref{eq:union_bound}` (line 148): `awgn_mlDecodingError_prob_le_sum_gaussianQ`,
      `mbmEnsemble_mlDecodingError_prob_le`, `uncodedUnionBound_le_tightUpperBound`.
    - High-SNR asymptotic and DMT $d = N_r - r$ (lines 152–157):
      `uncodedMBMUnionBoundError_le_highSNR`, `uncodedMBMEnsembleMLError_le_highSNR`,
      `tendsto_uncodedMBMEnsembleMLError_atTop`, `uncoded_mbm_achieves_dmt`.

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

end Papers.arxiv_2202_02882
end
