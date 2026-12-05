module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Fereydounian, Aryan Mokhtari,
   Ramtin Pedarsani, Hamed Hassani, "Provably Private Distributed Averaging Consensus: An
   Information-Theoretic Approach", arXiv:2202.09398, https://arxiv.org/abs/2202.09398, DOI:
   https://doi.org/10.1109/tit.2023.3300711. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09398.ConvergenceTime

import Mathlib.Analysis.PSeries
import TauCeti.Probability.Distributions.Gaussian.PDF

/-!
# Heavy-Tailed Non-Integrability Counterexample for PPAC Convergence Time

This module constructs an explicit continuous heavy-tailed randomness model for the Provably
Private Averaging Consensus (PPAC) protocol on the two-vertex complete graph $K_2$ showing that
independent continuous randomness sources admitting Lebesgue probability density functions need not
yield a Bochner-integrable convergence time $t_\varepsilon$ without finite-moment assumptions,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_09398.exists_ppacRandomness_not_integrable_ppacConvTime`: on $K_2$
  (`⊤ : SimpleGraph (Fin 2)`) with symmetric doubly-stochastic consensus matrix
  $W = \begin{pmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{pmatrix}$ satisfying
  $\rho(W - \frac{1}{2}\mathbf{1}_2\mathbf{1}_2^\top) \le 1/2 < 1$, independent continuous sources
  with $u_0$ distributed according to $f(x) = \frac{\log 2}{2(|x| + 2)(\log(|x| + 2))^2}$ and
  $u_1 \sim \mathcal{N}(0, 1)$ satisfy `IsPPACRandomness` yet satisfy
  $\int_\Omega t_{1/2}(\omega)\,\mathrm{d}P(\omega) = \infty$ and fail Bochner integrability.

## Source correspondence

* , ,  part (iii), `\eqref{ad2}` in
  `arxiv.tex` and `appendix.tex`:
  `exists_ppacRandomness_not_integrable_ppacConvTime`.

## Formalization Notes

* In  part (iii) (`\eqref{ad2}`, `arxiv.tex`,
  lines 458–468, and `appendix.tex`, lines 639–677,
  `arXiv:2202.09398`), the expected convergence-time bound is stated under
  (`IsPPACRandomness`), which requires mutually independent continuous random variables admitting
  Lebesgue probability density functions without requiring finite second moments. As shown in
  `exists_ppacRandomness_not_integrable_ppacConvTime`, heavy-tailed continuous densities satisfying
  `IsPPACRandomness` can produce $\int_\Omega t_{1/2}(\omega)\,\mathrm{d}P(\omega) = \infty$ so
  that $t_{1/2}$ is not Bochner-integrable; finite second moments are supplied in
  `Papers.arxiv_2202_09398.ExpectedConvergence`.
-/

public section

namespace Papers.arxiv_2202_09398

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.Operator

section HeavyTailDisproof

private noncomputable def heavyTailPDFReal (x : ℝ) : ℝ :=
  Real.log 2 / (2 * (|x| + 2) * (Real.log (|x| + 2)) ^ 2)

private lemma measurable_heavyTailPDFReal : Measurable heavyTailPDFReal := by
  change Measurable fun x : ℝ ↦ Real.log 2 / (2 * (|x| + 2) * (Real.log (|x| + 2)) ^ 2)
  fun_prop

private lemma hasDerivAt_neg_log2_div_log {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ -(Real.log 2 / Real.log (t + 2)))
      (Real.log 2 / ((x + 2) * (Real.log (x + 2)) ^ 2)) x := by
  have hx2 : 0 < x + 2 := by linarith
  have hlog_pos : 0 < Real.log (x + 2) := Real.log_pos (by linarith)
  have hadd : HasDerivAt (fun t : ℝ ↦ t + 2) 1 x := (hasDerivAt_id x).add_const 2
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t + 2)) (1 / (x + 2)) x := by
    convert HasDerivAt.log hadd hx2.ne' using 1
  have hconst := ((hlog.inv hlog_pos.ne').const_mul (Real.log 2)).neg
  rw [show (fun t : ℝ ↦ -(Real.log 2 / Real.log (t + 2))) =
    fun t : ℝ ↦ -(Real.log 2 * (Real.log (t + 2))⁻¹) by ext; simp [div_eq_mul_inv]]
  convert hconst using 1; field_simp [hx2.ne', hlog_pos.ne']

private lemma lintegral_heavyTailPDF_Ioi (a : ℝ) (ha : 0 ≤ a) :
    ∫⁻ x in Set.Ioi a, ENNReal.ofReal (heavyTailPDFReal x) =
      ENNReal.ofReal (Real.log 2 / (2 * Real.log (a + 2))) := by
  let F : ℝ → ℝ := fun t ↦ -(Real.log 2 / (2 * Real.log (t + 2)))
  let g : ℝ → ℝ := fun x ↦ Real.log 2 / (2 * (x + 2) * (Real.log (x + 2)) ^ 2)
  have heqF : F = fun t : ℝ ↦ (1 / 2 : ℝ) * -(Real.log 2 / Real.log (t + 2)) := by
    ext t; simp [F]; ring
  have hderiv : ∀ x ∈ Set.Ioi a, HasDerivAt F (g x) x := fun x hx ↦ by
    have hx0 : 0 < x := lt_of_le_of_lt ha (Set.mem_Ioi.mp hx)
    rw [heqF]; convert (hasDerivAt_neg_log2_div_log hx0).const_mul (1 / 2 : ℝ) using 1
    dsimp [g]
    have hx2 : 0 < x + 2 := by linarith
    have hlogx : 0 < Real.log (x + 2) := Real.log_pos (by linarith)
    field_simp [hx2.ne', hlogx.ne']
  have hcont : ContinuousWithinAt F (Set.Ici a) a := by
    have ha2 : (a + 2 : ℝ) ≠ 0 := by linarith
    have hlog_pos : 0 < Real.log (a + 2) := Real.log_pos (by linarith)
    have hlog_cont : ContinuousAt (fun t : ℝ ↦ Real.log (t + 2)) a :=
      (Real.continuousAt_log ha2).comp_of_eq (continuousAt_id.add continuousAt_const) rfl
    exact ((continuousAt_const.div (continuousAt_const.mul hlog_cont)
      (mul_ne_zero two_ne_zero hlog_pos.ne')).neg).continuousWithinAt
  have hg_nn : ∀ x ∈ Set.Ioi a, 0 ≤ g x := fun x hx ↦ by
    have hx0 : 0 < x := lt_of_le_of_lt ha (Set.mem_Ioi.mp hx)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogx : 0 < Real.log (x + 2) := Real.log_pos (by linarith)
    dsimp [g]; positivity
  have htend : Tendsto F atTop (nhds 0) := by
    rw [heqF]
    have hdiv := tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 2 tendsto_id))
      (a := Real.log 2)
    simpa using hdiv.neg.const_mul (1 / 2 : ℝ)
  have hg_int := integrableOn_Ioi_deriv_of_nonneg hcont hderiv hg_nn htend
  have hint_eq : ∫ x in Set.Ioi a, g x = Real.log 2 / (2 * Real.log (a + 2)) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hg_nn htend, zero_sub]; dsimp [F]; ring
  have hcongr : ∫⁻ x in Set.Ioi a, ENNReal.ofReal (heavyTailPDFReal x) =
      ∫⁻ x in Set.Ioi a, ENNReal.ofReal (g x) :=
    setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      simp [heavyTailPDFReal, g, abs_of_pos (lt_of_le_of_lt ha (Set.mem_Ioi.mp hx))]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hg_int
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hg_nn)), hint_eq]

private lemma lintegral_even_Iic_zero_eq_Ioi {f : ℝ → ℝ≥0∞} (heven : ∀ x, f (-x) = f x) :
    ∫⁻ x in Set.Iic (0 : ℝ), f x = ∫⁻ x in Set.Ioi (0 : ℝ), f x := by
  have hmeas_neg : MeasurableEmbedding (fun x : ℝ ↦ -x) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hmap := hmeas_neg.lintegral_map (μ := volume) (fun x ↦ Set.indicator (Set.Iic (0 : ℝ)) f x)
  rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at hmap
  have hcomp : ∫⁻ x in Set.Iic (0 : ℝ), f x = ∫⁻ x in Set.Ici (0 : ℝ), f (-x) := by
    rw [← lintegral_indicator measurableSet_Iic, hmap, ← lintegral_indicator measurableSet_Ici]
    exact lintegral_congr fun x ↦ by simp [Set.indicator_apply, Set.mem_Iic, Set.mem_Ici]
  rw [hcomp, Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := (volume : Measure ℝ)) (a := 0)).symm]
  exact setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ heven x

private noncomputable def heavyTailMeasure : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (heavyTailPDFReal x)

private lemma isProbabilityMeasure_heavyTailMeasure : IsProbabilityMeasure heavyTailMeasure where
  measure_univ := by
    have hpos : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (heavyTailPDFReal x) = 1 / 2 := by
      rw [lintegral_heavyTailPDF_Ioi 0 le_rfl, zero_add]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      rw [show Real.log 2 / (2 * Real.log 2) = (1 / 2 : ℝ) by field_simp [hlog2],
        show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
          rw [show (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
          norm_num]
    have hneg : ∫⁻ x in Set.Iic (0 : ℝ), ENNReal.ofReal (heavyTailPDFReal x) = 1 / 2 := by
      rw [lintegral_even_Iic_zero_eq_Ioi (fun x ↦ by simp [heavyTailPDFReal, abs_neg]), hpos]
    rw [heavyTailMeasure, withDensity_apply _ MeasurableSet.univ, ← Set.Iic_union_Ioi (a := 0),
      lintegral_union measurableSet_Ioi (Set.Iic_disjoint_Ioi le_rfl), hneg, hpos,
      ENNReal.add_halves]

private lemma heavyTailMeasure_Ioi (a : ℝ) (ha : 0 ≤ a) :
    heavyTailMeasure (Set.Ioi a) = ENNReal.ofReal (Real.log 2 / (2 * Real.log (a + 2))) := by
  rw [heavyTailMeasure, withDensity_apply _ measurableSet_Ioi, lintegral_heavyTailPDF_Ioi a ha]

/-- There exist a connected two-vertex graph $G = K_2$, a neighbor choice $m$, a symmetric
consensus matrix $W$ of deflated spectral radius at most $1 / 2 < 1$, and mutually independent
continuous randomness sources $(u, \eta)$ with Lebesgue probability density functions satisfying
`IsPPACRandomness G m u η P` such that $\int_\Omega t_{1/2}(\omega)\,\mathrm{d}P(\omega) = \infty$
and $t_{1/2}$ is not Bochner-integrable under $P$. -/
theorem exists_ppacRandomness_not_integrable_ppacConvTime :
    ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj) (m : Fin 2 → Fin 2)
      (W : Matrix (Fin 2) (Fin 2) ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (u : Ω → Fin 2 → ℝ) (η : Ω → PPACNoiseIdx G m → ℝ),
      IsNeighborChoice G m ∧
        W.IsConsensusMatrix ∧
        IsPPACRandomness G m u η P ∧
        (∫⁻ ω, (ppacConvTimeRV G m W u η (1 / 2) ω : ℝ≥0∞) ∂P = ⊤) ∧
        ¬ Integrable (fun ω ↦ (ppacConvTimeRV G m W u η (1 / 2) ω : ℝ)) P := by
  classical
  let G : SimpleGraph (Fin 2) := ⊤
  let m : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 1 else 0
  have hm : IsNeighborChoice G m := by
    rw [isNeighborChoice_iff]
    intro i; fin_cases i <;> simp [G, m]
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (3 / 4 : ℝ) else 1 / 4
  have hW : W.IsConsensusMatrix := by
    rw [Matrix.isConsensusMatrix_iff]
    refine ⟨by ext i; fin_cases i <;> simp [W, Matrix.mulVec, dotProduct] <;> norm_num,
      by ext i; fin_cases i <;> simp [W, Matrix.mulVec, dotProduct] <;> norm_num, ?_⟩
    let E : Matrix (Fin 2) (Fin 2) ℝ := W - Matrix.completeConsensus (Fin 2)
    have hE_entry : ∀ i j : Fin 2, E i j = if i = j then (1 / 4 : ℝ) else -(1 / 4 : ℝ) := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [E, W, Matrix.completeConsensus_apply] <;> norm_num
    let Eℂ : Matrix (Fin 2) (Fin 2) ℂ := E.map Complex.ofRealHom
    have hEℂ_norm : ‖Eℂ‖₊ ≤ (1 / 2 : ℝ≥0) := by
      rw [Matrix.linfty_opNNNorm_def]; refine Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.mp ?_
      push_cast
      have hrow : ∑ j : Fin 2, ‖Eℂ i j‖ = (1 / 2 : ℝ) := by
        fin_cases i <;> simp [Eℂ, hE_entry, Complex.norm_real] <;> norm_num
      simpa using hrow.le
    have hspec : E.realSpectralRadius ≤ 1 / 2 := by
      rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Matrix.ofReal_realSpectralRadius_eq]
      have hsr : spectralRadius ℂ Eℂ ≤ (‖Eℂ‖₊ : ℝ≥0∞) := by
        rw [spectralRadius_eq_of_unital]
        exact iSup₂_le fun μ hμ ↦ by
          have hnorm := spectrum.norm_le_norm_mul_of_mem hμ
          have h1 : (‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ : ℝ) = 1 := by simp
          exact_mod_cast (show ‖μ‖ ≤ (‖Eℂ‖₊ : ℝ) by simpa [h1] using hnorm)
      have hhalf : (‖Eℂ‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [show (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
        exact ENNReal.coe_le_coe.mpr hEℂ_norm
      exact hsr.trans hhalf
    linarith
  let μ : PPACSourceIdx G m → Measure ℝ := fun s ↦ match s with
    | Sum.inl 0 => heavyTailMeasure
    | Sum.inl 1 => gaussianReal 0 1
    | Sum.inr _ => gaussianReal 0 1
  have hprob : ∀ s : PPACSourceIdx G m, IsProbabilityMeasure (μ s) := fun s ↦ by
    rcases s with i | p
    · fin_cases i
      · exact isProbabilityMeasure_heavyTailMeasure
      · infer_instance
    · infer_instance
  let P : Measure (PPACSourceIdx G m → ℝ) := Measure.pi μ
  let u : (PPACSourceIdx G m → ℝ) → Fin 2 → ℝ := fun ω i ↦ ω (Sum.inl i)
  let η : (PPACSourceIdx G m → ℝ) → PPACNoiseIdx G m → ℝ := fun ω p ↦ ω (Sum.inr p)
  have hRand : IsPPACRandomness G m u η P := by
    rw [isPPACRandomness_iff]
    have hsrc_s : ∀ s : PPACSourceIdx G m,
        (fun ω ↦ ppacSourceRV G m u η ω s) = fun ω ↦ ω s := fun s ↦ by
      ext ω; rcases s with i | p <;> simp [u, η]
    rw [funext hsrc_s]
    simp_rw [hsrc_s]
    refine ⟨iIndepFun_pi (fun _ ↦ aemeasurable_id), fun s ↦ ?_⟩
    have hlaw : HasLaw (fun ω : PPACSourceIdx G m → ℝ ↦ ω s) (μ s) P :=
      (measurePreserving_eval μ s).hasLaw
    rcases s with i | p
    · fin_cases i
      · rw [Real.hasPDF_iff]
        exact ⟨(measurable_pi_apply _).aemeasurable,
          (hlaw.map_eq : Measure.map (fun ω : PPACSourceIdx G m → ℝ ↦ ω (Sum.inl 0)) P =
            heavyTailMeasure) ▸ withDensity_absolutelyContinuous _ _⟩
      · exact TauCeti.Probability.hasPDF_of_hasLaw_gaussianReal one_ne_zero hlaw
    · exact TauCeti.Probability.hasPDF_of_hasLaw_gaussianReal one_ne_zero hlaw
  have hnoise_empty : IsEmpty (PPACNoiseIdx G m) :=
    ⟨fun ⟨⟨a, b⟩, hadj, hne⟩ ↦ by fin_cases a <;> fin_cases b <;> simp [G, m] at hadj hne⟩
  have herr : ∀ (ω : PPACSourceIdx G m → ℝ) (t : ℕ),
      ‖WithLp.toLp 2 (ppacState G m W (u ω) (η ω) t - Matrix.consensusVec (u ω))‖ =
        (1 / 2 : ℝ) ^ t / Real.sqrt 2 * |u ω 0 - u ω 1| := by
    intro ω t
    have hv0 : ppacInit G m (u ω) (η ω) = fun i : Fin 2 ↦ if i = 0 then u ω 1 else u ω 0 := by
      ext i; rw [ppacInit_apply]
      fin_cases i
      · have hsum0 : ∑ k ∈ G.neighborFinset (0 : Fin 2),
            ppacFragmentMatrix G m (u ω) (η ω) k 0 =
              ppacFragmentMatrix G m (u ω) (η ω) 1 0 := by
          rw [show G.neighborFinset (0 : Fin 2) = {1} by decide, Finset.sum_singleton]
        change ∑ k ∈ G.neighborFinset (0 : Fin 2),
          ppacFragmentMatrix G m (u ω) (η ω) k 0 = u ω 1
        rw [hsum0, ppacFragmentMatrix_apply_of_eq_choice G m (by simp [G]) (by simp [m])]
        have : IsEmpty { q : Fin 2 // G.Adj 1 q ∧ q ≠ m 1 } :=
          ⟨fun q ↦ hnoise_empty.false ⟨(1, q.1), q.2.1, q.2.2⟩⟩
        simp
      · have hsum1 : ∑ k ∈ G.neighborFinset (1 : Fin 2),
            ppacFragmentMatrix G m (u ω) (η ω) k 1 =
              ppacFragmentMatrix G m (u ω) (η ω) 0 1 := by
          rw [show G.neighborFinset (1 : Fin 2) = {0} by decide, Finset.sum_singleton]
        change ∑ k ∈ G.neighborFinset (1 : Fin 2),
          ppacFragmentMatrix G m (u ω) (η ω) k 1 = u ω 0
        rw [hsum1, ppacFragmentMatrix_apply_of_eq_choice G m (by simp [G]) (by simp [m])]
        have : IsEmpty { q : Fin 2 // G.Adj 0 q ∧ q ≠ m 0 } :=
          ⟨fun q ↦ hnoise_empty.false ⟨(0, q.1), q.2.1, q.2.2⟩⟩
        simp
    have hE_pow : ∀ t : ℕ, (W - Matrix.completeConsensus (Fin 2)) ^ t *ᵥ
        (ppacInit G m (u ω) (η ω) - Matrix.consensusVec (u ω)) =
        fun i : Fin 2 ↦ if i = 0 then ((1 / 2 : ℝ) ^ t * ((u ω 1 - u ω 0) / 2))
          else -((1 / 2 : ℝ) ^ t * ((u ω 1 - u ω 0) / 2)) := fun t ↦ by
      induction t with
      | zero =>
        ext i; fin_cases i <;> simp [hv0, Matrix.consensusVec_apply, Fin.sum_univ_two] <;> ring
      | succ t ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
        ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, W,
            Matrix.completeConsensus_apply] <;> ring
    have hdiff : ppacState G m W (u ω) (η ω) t - Matrix.consensusVec (u ω) =
        (W - Matrix.completeConsensus (Fin 2)) ^ t *ᵥ
          (ppacInit G m (u ω) (η ω) - Matrix.consensusVec (u ω)) := by
      have hcons_eq :
          Matrix.consensusVec (ppacInit G m (u ω) (η ω)) = Matrix.consensusVec (u ω) :=
        funext fun i ↦ by
          rw [Matrix.consensusVec_apply, Matrix.consensusVec_apply, sum_ppacInit G hm]
      rw [ppacState_def, ← hcons_eq,
        Matrix.mulVec_pow_sub_consensusVec hW.mulVec_one hW.transpose_mulVec_one, hcons_eq]
    rw [hdiff, hE_pow t,
      ← Real.sqrt_sq (by positivity : 0 ≤ (1 / 2 : ℝ) ^ t / Real.sqrt 2 * |u ω 0 - u ω 1|),
      EuclideanSpace.norm_eq]
    congr 1; rw [Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
    simp only [ite_true, h10, ite_false]
    have hterm_sq : ((1 / 2 : ℝ) ^ t * ((u ω 1 - u ω 0) / 2)) ^ 2 +
        (-((1 / 2 : ℝ) ^ t * ((u ω 1 - u ω 0) / 2))) ^ 2 =
        ((1 / 2 : ℝ) ^ t) ^ 2 * (1 / 2 : ℝ) * (u ω 0 - u ω 1) ^ 2 := by ring
    have hrhs_sq : ((1 / 2 : ℝ) ^ t / Real.sqrt 2 * |u ω 0 - u ω 1|) ^ 2 =
        ((1 / 2 : ℝ) ^ t) ^ 2 * (1 / 2 : ℝ) * (u ω 0 - u ω 1) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), sq_abs]; ring
    exact hterm_sq.trans hrhs_sq.symm
  have hge_of_gt : ∀ (N : ℕ) (ω : PPACSourceIdx G m → ℝ),
      (2 : ℝ) ^ N < u ω 0 → u ω 1 ≤ 0 → N < ppacConvTimeRV G m W u η (1 / 2) ω := by
    intro N ω h0 h1
    rw [ppacConvTimeRV_apply]
    by_contra hle; push Not at hle
    let T := ppacConvTime G m W (u ω) (η ω) (1 / 2)
    have hT_le : T ≤ N := hle
    have hnorm_le : ‖WithLp.toLp 2 (ppacState G m W (u ω) (η ω) T -
        Matrix.consensusVec (u ω))‖ ≤ 1 / 2 := by
      have hm_mem := ppacConvTime_mem G hm hW (u ω) (η ω) (by norm_num : (0 : ℝ) < 1 / 2)
      rwa [← WithLp.toLp_sub] at hm_mem
    rw [herr ω T] at hnorm_le
    have hgap : (2 : ℝ) ^ N < |u ω 0 - u ω 1| := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      rw [abs_of_pos (by linarith)]; linarith
    have hpow_le : (1 / 2 : ℝ) ^ N / Real.sqrt 2 ≤ (1 / 2 : ℝ) ^ T / Real.sqrt 2 :=
      div_le_div_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hT_le)
        (Real.sqrt_nonneg _)
    have hsqrt2_lt : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h12 : (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ N / Real.sqrt 2 * (2 : ℝ) ^ N := by
      rw [div_mul_eq_mul_div, show (1 / 2 : ℝ) ^ N * (2 : ℝ) ^ N = 1 by rw [← mul_pow]; norm_num]
      exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr two_pos) hsqrt2_lt
    have hcontra := h12.trans_le ((mul_lt_mul_of_pos_left hgap (by positivity)).le.trans
      (mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)))
    linarith
  have hgauss_le0 : P { ω : PPACSourceIdx G m → ℝ | u ω 1 ≤ 0 } = 1 / 2 := by
    have hlaw1 : HasLaw (fun ω : PPACSourceIdx G m → ℝ ↦ u ω 1) (gaussianReal 0 1) P :=
      (measurePreserving_eval μ (Sum.inl 1)).hasLaw
    have hmeas1 : P { ω | u ω 1 ≤ 0 } = (gaussianReal 0 1) (Set.Iic 0) := by
      rw [← hlaw1.map_eq, Measure.map_apply (measurable_pi_apply _) measurableSet_Iic]; rfl
    rw [hmeas1, gaussianReal_apply _ one_ne_zero]
    have hIic_eq : ∫⁻ x in Set.Iic (0 : ℝ), gaussianPDF 0 1 x =
        ∫⁻ x in Set.Ioi (0 : ℝ), gaussianPDF 0 1 x :=
      lintegral_even_Iic_zero_eq_Ioi fun x ↦ by simp [gaussianPDF, gaussianPDFReal]
    have hsum1 : (∫⁻ x in Set.Ioi (0 : ℝ), gaussianPDF 0 1 x) +
        (∫⁻ x in Set.Ioi (0 : ℝ), gaussianPDF 0 1 x) = 1 := by
      have h := lintegral_add_compl (μ := volume) (gaussianPDF 0 1)
        (measurableSet_Iic (a := (0 : ℝ)))
      rw [Set.compl_Iic (a := (0 : ℝ)), hIic_eq] at h
      exact h.trans (lintegral_gaussianPDF_eq_one 0 one_ne_zero)
    rw [hIic_eq]
    have htwo : (2 : ℝ≥0∞) * ∫⁻ x in Set.Ioi (0 : ℝ), gaussianPDF 0 1 x = 1 := by
      rw [two_mul]; exact hsum1
    calc
      ∫⁻ x in Set.Ioi (0 : ℝ), gaussianPDF 0 1 x
          = ((1 / 2 : ℝ≥0∞) * 2) * ∫⁻ x in Set.Ioi (0 : ℝ), gaussianPDF 0 1 x := by
              rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ = (1 / 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) * ∫⁻ x in Set.Ioi (0 : ℝ), gaussianPDF 0 1 x) :=
          mul_assoc _ _ _
      _ = 1 / 2 := by rw [htwo, mul_one]
  have hind_01 : IndepFun (fun ω : PPACSourceIdx G m → ℝ ↦ u ω 0)
      (fun ω : PPACSourceIdx G m → ℝ ↦ u ω 1) P :=
    (iIndepFun_pi (fun _ ↦ aemeasurable_id)).indepFun
      (by decide : (Sum.inl 0 : PPACSourceIdx G m) ≠ Sum.inl 1)
  have htail : ∀ N : ℕ, (1 / 2 : ℝ≥0∞) *
      ENNReal.ofReal (Real.log 2 / (2 * Real.log ((2 : ℝ) ^ N + 2))) ≤
      P { ω | (N + 1 : ℝ≥0∞) ≤ (ppacConvTimeRV G m W u η (1 / 2) ω : ℝ≥0∞) } := fun N ↦ by
    have hsub : { ω : PPACSourceIdx G m → ℝ | (2 : ℝ) ^ N < u ω 0 } ∩
        { ω : PPACSourceIdx G m → ℝ | u ω 1 ≤ 0 } ⊆
        { ω | (N + 1 : ℝ≥0∞) ≤ (ppacConvTimeRV G m W u η (1 / 2) ω : ℝ≥0∞) } :=
      fun ω ⟨h0, h1⟩ ↦ by exact_mod_cast Nat.succ_le_of_lt (hge_of_gt N ω h0 h1)
    have hinter := hind_01.measure_inter_preimage_eq_mul (s := Set.Ioi ((2 : ℝ) ^ N))
      (t := Set.Iic 0) measurableSet_Ioi measurableSet_Iic
    have hlaw0 : HasLaw (fun ω : PPACSourceIdx G m → ℝ ↦ u ω 0) heavyTailMeasure P :=
      (measurePreserving_eval μ (Sum.inl 0)).hasLaw
    have hm0 : P { ω | (2 : ℝ) ^ N < u ω 0 } =
        ENNReal.ofReal (Real.log 2 / (2 * Real.log ((2 : ℝ) ^ N + 2))) := by
      change P ((fun ω ↦ u ω 0) ⁻¹' Set.Ioi ((2 : ℝ) ^ N)) = _
      rw [← Measure.map_apply (measurable_pi_apply _) measurableSet_Ioi, hlaw0.map_eq,
        heavyTailMeasure_Ioi _ (by positivity)]
    have hm_inter : P ({ ω | (2 : ℝ) ^ N < u ω 0 } ∩ { ω | u ω 1 ≤ 0 }) =
        (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Real.log 2 / (2 * Real.log ((2 : ℝ) ^ N + 2))) := by
      change P ((fun ω ↦ u ω 0) ⁻¹' Set.Ioi ((2 : ℝ) ^ N) ∩
        (fun ω ↦ u ω 1) ⁻¹' Set.Iic 0) = _
      rw [hinter]; change P { ω | (2 : ℝ) ^ N < u ω 0 } * P { ω | u ω 1 ≤ 0 } = _
      rw [hm0, hgauss_le0, mul_comm]
    exact hm_inter ▸ measure_mono hsub
  have hlog_bound : ∀ N : ℕ, 1 ≤ N → ENNReal.ofReal (1 / (4 * (N : ℝ))) ≤
      ENNReal.ofReal (Real.log 2 / (2 * Real.log ((2 : ℝ) ^ N + 2))) := fun N hN ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2N : (2 : ℝ) ≤ (2 : ℝ) ^ N := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hN
    have hle_pow : (2 : ℝ) ^ N + 2 ≤ (2 : ℝ) ^ (2 * N) := by
      rw [two_mul, pow_add]; nlinarith [h2N]
    have hlog_le : Real.log ((2 : ℝ) ^ N + 2) ≤ 2 * (N : ℝ) * Real.log 2 :=
      (Real.log_le_log (by positivity) hle_pow).trans_eq (by rw [Real.log_pow]; push_cast; ring)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hlog_pos : 0 < Real.log ((2 : ℝ) ^ N + 2) :=
      Real.log_pos (by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ N from one_le_pow₀ (by norm_num)])
    rw [show 1 / (4 * (N : ℝ)) = Real.log 2 / (4 * (N : ℝ) * Real.log 2) by
      field_simp [hlog2.ne', hN_pos.ne']]
    exact div_le_div_of_nonneg_left hlog2.le (by positivity) (by linarith)
  have htop : ∫⁻ ω, (ppacConvTimeRV G m W u η (1 / 2) ω : ℝ≥0∞) ∂P = ⊤ := by
    have hmeas_ge : ∀ n : ℕ, MeasurableSet
        { ω : PPACSourceIdx G m → ℝ | n + 1 ≤ ppacConvTimeRV G m W u η (1 / 2) ω } := fun n ↦ by
      have heq : { ω : PPACSourceIdx G m → ℝ | n + 1 ≤ ppacConvTimeRV G m W u η (1 / 2) ω } =
          ⋂ t ∈ Finset.range (n + 1), { ω : PPACSourceIdx G m → ℝ | (1 / 2 : ℝ) <
            ‖WithLp.toLp 2 (ppacState G m W (u ω) (η ω) t) -
              WithLp.toLp 2 (Matrix.consensusVec (u ω))‖ } := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, ppacConvTimeRV_apply,
          ppacConvTime_def]
        refine ⟨fun hge t ht ↦ lt_norm_sub_of_lt_seqConvTime (Nat.lt_of_lt_of_le ht hge),
          fun hall ↦ ?_⟩
        by_contra hlt; push Not at hlt
        exact (hall _ hlt).not_ge
          (seqConvTime_mem (tendsto_toLp_ppacState_consensusVec G hm hW (u ω) (η ω)) (by norm_num))
      rw [heq]
      refine MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun _ ↦ ?_
      have hcont : Continuous fun ω : PPACSourceIdx G m → ℝ ↦
          ‖WithLp.toLp 2 (ppacState G m W (u ω) (η ω) t) -
            WithLp.toLp 2 (Matrix.consensusVec (u ω))‖ := by
        have hfun : (fun ω : PPACSourceIdx G m → ℝ ↦
            ‖WithLp.toLp 2 (ppacState G m W (u ω) (η ω) t) -
              WithLp.toLp 2 (Matrix.consensusVec (u ω))‖) =
            fun ω ↦ (1 / 2 : ℝ) ^ t / Real.sqrt 2 * |u ω 0 - u ω 1| := by
          ext ω; rw [← WithLp.toLp_sub, herr ω t]
        rw [hfun]
        fun_prop
      exact measurableSet_lt measurable_const hcont.measurable
    have hsum_le : ∀ M : ℕ,
        ∑ n ∈ Finset.range M, (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (1 / (4 * ((n + 1 : ℕ) : ℝ))) ≤
          ∫⁻ ω, (ppacConvTimeRV G m W u η (1 / 2) ω : ℝ≥0∞) ∂P := fun M ↦ by
      let ind : ℕ → (PPACSourceIdx G m → ℝ) → ℝ≥0∞ := fun n ↦
        { ω : PPACSourceIdx G m → ℝ | n + 1 ≤ ppacConvTimeRV G m W u η (1 / 2) ω }.indicator
          (fun _ ↦ (1 : ℝ≥0∞))
      have hterm_le : ∀ n ∈ Finset.range M,
          (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (1 / (4 * ((n + 1 : ℕ) : ℝ))) ≤
            ∫⁻ ω, ind n ω ∂P := fun n _ ↦ by
        rw [lintegral_indicator (hmeas_ge n), setLIntegral_const, one_mul]
        refine ((mul_le_mul_right (hlog_bound (n + 1) (Nat.succ_pos n)) (1 / 2 : ℝ≥0∞)).trans
          (htail (n + 1))).trans (measure_mono fun ω hω ↦ ?_)
        rw [Set.mem_ofPred_eq] at hω ⊢
        have hle_cast : ((n + 1 : ℕ) : ℝ≥0∞) ≤ (ppacConvTimeRV G m W u η (1 / 2) ω : ℝ≥0∞) :=
          le_self_add.trans (by simpa [Nat.cast_add, Nat.cast_one] using hω)
        exact_mod_cast hle_cast
      have hpw : ∀ ω : PPACSourceIdx G m → ℝ,
          ∑ n ∈ Finset.range M, ind n ω ≤ (ppacConvTimeRV G m W u η (1 / 2) ω : ℝ≥0∞) := fun ω ↦ by
        let T := ppacConvTimeRV G m W u η (1 / 2) ω
        have hsub : ∀ n : ℕ, ind n ω = if n < T then (1 : ℝ≥0∞) else 0 := fun n ↦ by
          dsimp [ind]
          by_cases hn : n + 1 ≤ T
          · rw [Set.indicator_of_mem hn,
              ite_eq_left_iff.mpr fun hnot ↦ absurd (Nat.lt_of_succ_le hn) hnot]
          · rw [Set.indicator_of_notMem hn,
              ite_eq_right_iff.mpr fun hlt ↦ absurd (Nat.succ_le_of_lt hlt) hn]
        simp_rw [hsub, ← Finset.sum_filter]
        calc
          ∑ _n ∈ (Finset.range M).filter (fun n ↦ n < T), (1 : ℝ≥0∞)
              = (((Finset.range M).filter (fun n ↦ n < T)).card : ℝ≥0∞) := by simp
          _ ≤ ((Finset.range T).card : ℝ≥0∞) := by
              gcongr; exact fun n hn ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
          _ = (T : ℝ≥0∞) := by simp
      calc
        ∑ n ∈ Finset.range M, (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (1 / (4 * ((n + 1 : ℕ) : ℝ)))
            ≤ ∑ n ∈ Finset.range M, ∫⁻ ω, ind n ω ∂P := Finset.sum_le_sum hterm_le
        _ = ∫⁻ ω, ∑ n ∈ Finset.range M, ind n ω ∂P :=
            (lintegral_finsetSum _ fun n _ ↦ measurable_const.indicator (hmeas_ge n)).symm
        _ ≤ ∫⁻ ω, (ppacConvTimeRV G m W u η (1 / 2) ω : ℝ≥0∞) ∂P := lintegral_mono hpw
    have hscaled : Tendsto (fun M : ℕ ↦
        (1 / 8 : ℝ) * ∑ n ∈ Finset.range M, (1 : ℝ) / ((n : ℝ) + 1)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 8)
        Real.tendsto_sum_range_one_div_nat_succ_atTop
    have henn : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range M,
        (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (1 / (4 * ((n + 1 : ℕ) : ℝ)))) atTop (nhds ⊤) := by
      have heq : (fun M : ℕ ↦ ∑ n ∈ Finset.range M,
          (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (1 / (4 * ((n + 1 : ℕ) : ℝ)))) =
          fun M : ℕ ↦ ENNReal.ofReal ((1 / 8 : ℝ) *
            ∑ n ∈ Finset.range M, (1 : ℝ) / ((n : ℝ) + 1)) := by
        ext M; rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ by positivity)]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
          rw [show (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
          norm_num
        rw [h12, ← ENNReal.ofReal_mul (by norm_num)]; congr 1
        rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; rfl]; field_simp; ring
      rw [heq]; exact ENNReal.tendsto_ofReal_atTop.comp hscaled
    exact top_le_iff.mp (le_of_tendsto henn (Filter.Eventually.of_forall hsum_le))
  refine ⟨G, inferInstance, m, W, PPACSourceIdx G m → ℝ, inferInstance, P, u, η, hm, hW, hRand,
    htop, fun hint ↦ ?_⟩
  have hlt := hint.lintegral_lt_top
  rw [show ∫⁻ ω, ENNReal.ofReal (ppacConvTimeRV G m W u η (1 / 2) ω : ℝ) ∂P =
    ∫⁻ ω, (ppacConvTimeRV G m W u η (1 / 2) ω : ℝ≥0∞) ∂P from
    lintegral_congr fun _ ↦ ENNReal.ofReal_natCast _, htop] at hlt
  exact lt_irrefl ⊤ hlt

end HeavyTailDisproof

end Papers.arxiv_2202_09398
