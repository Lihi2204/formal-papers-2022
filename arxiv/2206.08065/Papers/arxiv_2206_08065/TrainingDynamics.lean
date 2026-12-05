module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Favaro, Sandra Fortini, Stefano
   Peluchetti, "Large-width asymptotics for ReLU neural networks with $\alpha$-Stable
   initializations", arXiv:2206.08065 (v1), https://arxiv.org/abs/2206.08065. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08065.NTKSpectrum
public import Papers.arxiv_2206_08065.TrajectoryExistence
import PaperLib.Probability.CentralLimitTheorem.MultivariateStableAttraction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2206_08065.NTKLimitsOne
import Papers.arxiv_2206_08065.NTKLimitsTwo
import Papers.arxiv_2206_08065.PriorLimit
import TauCeti.MeasureTheory.Measure.Portmanteau

/-!
# Large-Width Gradient Flow Stability and Linear Convergence (`teo_ntk0`, `teo_ntk`)

This module completes Section 3.2 (`\label{sec:lower_bound}`, lines 384–435) and Appendix B.4
(`\label{proofTh4}`, lines 1169–1469) of Favaro, Fortini, and Peluchetti (`arXiv:2206.08065v1`):

* `lem_stab4`: uniform high-probability stability of `rescaledNTKTwo` and strict positive lower
  bound `lam / 2` on `minEigenvalue (rescaledNTK α m X W)` throughout the ball
  `‖W - W0‖ ≤ (log m) ^ (2 / α)`.
* `lem_stab5`, `lem_stab5_initBounds`: uniform high-probability bounds on the first-layer
  gradient perturbation `(log m) ^ (1 / α) * ‖gradW_w0 W - gradW_w0 W0‖`, initial residual
  `‖Y - rescaledNNOutput ... W0‖`, and initial parameter gradients `(log m) ^ (1 / α) * ‖gradW W0‖`.
* `lem_stab6`: exit-time containment showing that every gradient-flow trajectory starting at `W0`
  remains inside `‖W t - W0‖ < (log m) ^ (2 / α)` for all `t ≥ 0` with high probability for
  sufficiently large width `m`.
* `teo_ntk0`: Theorem 4, high-probability global gradient-stability and
  uniform NTK lower-eigenvalue guarantees along any gradient-flow trajectory for all `t ≥ 0`.
* `teo_ntk`: Theorem 5, high-probability exponential loss decay
  `‖Y - rescaledNNOutput α m X (W t)‖ ^ 2 ≤ exp (-lam0 * t) * ‖Y - rescaledNNOutput α m X W0‖ ^ 2`
  for all `t ≥ 0` when `η = (log m) ^ (2 / α)`.
* `teo_ntk_orthonormal_witness`: joint non-vacuity instantiation on `orthonormalInputs hkd`
  exhibiting actual global trajectories via `exists_isGradientFlowTrajectory_orthonormal`.

## Main declarations

* `Papers.arxiv_2206_08065.lem_stab4`
* `Papers.arxiv_2206_08065.lem_stab5`
* `Papers.arxiv_2206_08065.lem_stab5_initBounds`
* `Papers.arxiv_2206_08065.lem_stab6`
* `Papers.arxiv_2206_08065.teo_ntk0`
* `Papers.arxiv_2206_08065.teo_ntk`
* `Papers.arxiv_2206_08065.teo_ntk_orthonormal_witness`

## Source correspondence

* Appendix B.4 (`\label{proofTh4}`, lines 1169–1469): `lem_stab4`, `lem_stab5`,
  `lem_stab5_initBounds`, `lem_stab6`.
* Section 3.2 (`\label{sec:lower_bound}`, lines 393–435): `teo_ntk0`, `teo_ntk`,
  `teo_ntk_orthonormal_witness`.

## Formalization Notes

* `teo_ntk0` and `teo_ntk` strictly generalize `FFP_ntk.tex` Theorems `\ref{teo_ntk0}` and
  `\ref{teo_ntk}` by requiring only `LinearIndependent ℝ X` (with `[NeZero k]`) without the
  redundant unit-norm assumption `∀ j, ‖X j‖ = 1` (which is separately witnessed on
  `orthonormalInputs hkd` in `teo_ntk_orthonormal_witness`).
* `lem_stab6` strictly generalizes `FFP_ntk.tex` Lemma `\ref{lem_stab6}` by proving the
  containment `‖W t - W0‖ < (log m) ^ (2 / α)` for every gradient-flow trajectory `W` without
  needing the redundant antecedent bound on `gradW_w` (which holds automatically on the ball by
  `lem_stab3`).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_08065

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace RealInnerProductSpace Matrix NNReal

/-! ### Tightness, Matrix Minimum-Eigenvalue Measurability, and Event Composition Helpers -/

private def symPart {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

private lemma isHermitian_symPart {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    (symPart M).IsHermitian := by
  ext i j
  simp only [symPart, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.transpose_apply]
  ring

private lemma symPart_eq_self_of_isHermitian {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) : symPart M = M := by
  ext i j
  have hij : M j i = M i j := by
    have := congrFun (congrFun hM i) j
    simpa [Matrix.conjTranspose_apply, star_trivial] using this
  simp only [symPart, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.transpose_apply, hij]
  ring

private lemma frobeniusNorm_symPart_sub_le {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) :
    frobeniusNorm (symPart A - symPart B) ≤ frobeniusNorm (A - B) := by
  have hhalf : symPart A - symPart B = (1 / 2 : ℝ) • ((A - B) + (A - B)ᵀ) := by
    ext i j
    simp [symPart]
    ring
  rw [hhalf]
  have hsq : frobeniusNorm ((1 / 2 : ℝ) • ((A - B) + (A - B)ᵀ)) ^ 2 ≤
      frobeniusNorm (A - B) ^ 2 := by
    rw [frobeniusNorm_sq, frobeniusNorm_sq]
    have hsum_t : ∑ i : Fin k, ∑ j : Fin k, ((A - B) j i) ^ 2 =
        ∑ i : Fin k, ∑ j : Fin k, ((A - B) i j) ^ 2 := Finset.sum_comm
    have hpt : ∀ i j : Fin k,
        (((1 / 2 : ℝ) • ((A - B) + (A - B)ᵀ)) i j) ^ 2 ≤
          ((A - B) i j ^ 2 + (A - B) j i ^ 2) / 2 := by
      intro i j
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.transpose_apply]
      nlinarith [sq_nonneg ((A - B) i j - (A - B) j i)]
    calc ∑ i : Fin k, ∑ j : Fin k, (((1 / 2 : ℝ) • ((A - B) + (A - B)ᵀ)) i j) ^ 2
        ≤ ∑ i : Fin k, ∑ j : Fin k, (((A - B) i j) ^ 2 + ((A - B) j i) ^ 2) / 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
      _ = (∑ i : Fin k, ∑ j : Fin k, ((A - B) i j) ^ 2 +
            ∑ i : Fin k, ∑ j : Fin k, ((A - B) j i) ^ 2) / 2 := by
          simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = ∑ i : Fin k, ∑ j : Fin k, ((A - B) i j) ^ 2 := by
          rw [hsum_t]; ring
  exact (sq_le_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp hsq

private lemma continuous_minEigenvalue_symPart {k : ℕ} [NeZero k] :
    Continuous (fun M : Matrix (Fin k) (Fin k) ℝ ↦ (isHermitian_symPart M).minEigenvalue) := by
  refine continuous_iff_continuousAt.mpr fun M ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  let r : ℝ := ε / (2 * (k : ℝ))
  have hr_pos : 0 < r := by positivity
  have hentry_ev : ∀ i j : Fin k, ∀ᶠ N : Matrix (Fin k) (Fin k) ℝ in 𝓝 M, |N i j - M i j| ≤ r :=
    fun i j ↦ by
      have hcont : Continuous (fun N : Matrix (Fin k) (Fin k) ℝ ↦ N i j) :=
        (continuous_apply j).comp (continuous_apply i)
      exact (Metric.tendsto_nhds.mp hcont.continuousAt r hr_pos).mono fun N hN ↦
        (Real.dist_eq (N i j) (M i j) ▸ hN).le
  refine (Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr (hentry_ev i)).mono
    fun N hN ↦ ?_
  have hfn : frobeniusNorm (N - M) ≤ (k : ℝ) * r := by
    simpa only [Fintype.card_fin, Matrix.sub_apply] using
      frobeniusNorm_le_card_mul_of_entry_le (N - M) hr_pos.le hN
  have hweyl := abs_minEigenvalue_sub_le_frobeniusNorm
    (isHermitian_symPart N) (isHermitian_symPart M)
  have hkr : (k : ℝ) * r = ε / 2 := by
    dsimp only [r]
    field_simp [hk_pos.ne']
  rw [Real.dist_eq]
  exact ((hweyl.trans (frobeniusNorm_symPart_sub_le N M)).trans hfn).trans_lt (by linarith)

private lemma measurableSet_minEigenvalue_rescaledNTKTwo_gt {d k : ℕ} [NeZero k]
    {α : ℝ} {m : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    {Ω : Type*} [MeasurableSpace Ω] {W0 : Ω → NNWeights d m} (hW0 : Measurable W0) (lam : ℝ) :
    MeasurableSet
      {ω | lam < (posSemidef_rescaledNTKTwo α m X (W0 ω)).isHermitian.minEigenvalue} := by
  have heq :
      {ω | lam < (posSemidef_rescaledNTKTwo α m X (W0 ω)).isHermitian.minEigenvalue} =
        (fun ω ↦ rescaledNTKTwo α m X (W0 ω)) ⁻¹'
          {M : Matrix (Fin k) (Fin k) ℝ | lam < (isHermitian_symPart M).minEigenvalue} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hsym := (posSemidef_rescaledNTKTwo α m X (W0 ω)).isHermitian
    rw [(isHermitian_symPart _).minEigenvalue_congr (symPart_eq_self_of_isHermitian hsym) hsym]
  rw [heq]
  exact (isOpen_lt continuous_const continuous_minEigenvalue_symPart).measurableSet.preimage
    ((measurable_rescaledNTKTwo α m X).comp hW0)

private lemma eventually_norm_lt_of_tendstoInDistribution_comp
    {E F : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Y : ∀ m, Ω m → E} (hY_meas : ∀ m, Measurable (Y m))
    {ν : Measure E} [IsProbabilityMeasure ν]
    (htend : TendstoInDistribution Y atTop id P ν)
    {g : E → F} (hg : Continuous g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ m : ℕ in Filter.atTop,
      1 - δ ≤ (P m).real {ω | ‖g (Y m ω)‖ < M} ∧
        MeasurableSet {ω | ‖g (Y m ω)‖ < M} := by
  have hcomp := htend.continuous_comp hg
  obtain ⟨R, hR⟩ := ProbabilityMeasure.exists_measure_nndist_ge_le_of_tendsto hcomp.tendsto
    (0 : F) (ENNReal.ofReal_pos.mpr hδ)
  refine ⟨(R : ℝ) + 1, by positivity, hR.mono fun m hm ↦ ?_⟩
  have hclosed : IsClosed {y : F | R ≤ nndist (0 : F) y} := by
    simp_rw [nndist_zero_left]
    exact isClosed_le continuous_const continuous_nnNorm
  have hmeas_lt : MeasurableSet {ω | ‖g (Y m ω)‖ < (R : ℝ) + 1} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet.preimage
      (hg.measurable.comp (hY_meas m))
  have hsub : {ω | ‖g (Y m ω)‖ < (R : ℝ) + 1}ᶜ ⊆
      (fun ω ↦ g (Y m ω)) ⁻¹' {y : F | R ≤ nndist (0 : F) y} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, Set.mem_preimage] at hω ⊢
    rw [← NNReal.coe_le_coe, coe_nndist, dist_zero_left]
    linarith
  have hmap_eq : (P m) ((fun ω ↦ g (Y m ω)) ⁻¹' {y : F | R ≤ nndist (0 : F) y}) =
      ((P m).map (g ∘ Y m)) {y : F | R ≤ nndist (0 : F) y} :=
    (Measure.map_apply (hg.measurable.comp (hY_meas m)) hclosed.measurableSet).symm
  have hmap_le : (P m) {ω | ‖g (Y m ω)‖ < (R : ℝ) + 1}ᶜ ≤ ENNReal.ofReal δ :=
    (measure_mono hsub).trans (hmap_eq ▸ hm)
  have hreal_le : (P m).real {ω | ‖g (Y m ω)‖ < (R : ℝ) + 1}ᶜ ≤ δ := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmap_le).trans_eq (ENNReal.toReal_ofReal hδ.le)
  rw [measureReal_compl hmeas_lt, probReal_univ] at hreal_le
  exact ⟨by linarith, hmeas_lt⟩

private lemma measureReal_inter_ge_of_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {a b : ℝ}
    (ha : 1 - a ≤ P.real A) (hb : 1 - b ≤ P.real B) :
    1 - (a + b) ≤ P.real (A ∩ B) ∧ MeasurableSet (A ∩ B) := by
  refine ⟨?_, hA.inter hB⟩
  have hcA : P.real Aᶜ ≤ a := by rw [measureReal_compl hA, probReal_univ] at *; linarith
  have hcB : P.real Bᶜ ≤ b := by rw [measureReal_compl hB, probReal_univ] at *; linarith
  have hcu : P.real (A ∩ B)ᶜ ≤ a + b := by
    rw [Set.compl_inter]
    exact (measureReal_union_le Aᶜ Bᶜ).trans (add_le_add hcA hcB)
  rw [measureReal_compl (hA.inter hB), probReal_univ] at hcu
  linarith

private lemma eventually_iInter_fin_ge {k : ℕ} [NeZero k]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {E : Fin k → ∀ m, Set (Ω m)} {δ : ℝ}
    (hE : ∀ j : Fin k, ∀ᶠ m : ℕ in Filter.atTop,
      1 - δ / (k : ℝ) ≤ (P m).real (E j m) ∧ MeasurableSet (E j m)) :
    ∀ᶠ m : ℕ in Filter.atTop,
      1 - δ ≤ (P m).real (⋂ j : Fin k, E j m) ∧ MeasurableSet (⋂ j : Fin k, E j m) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  refine (Filter.eventually_all.mpr hE).mono fun m hm ↦ ?_
  have hmeas : MeasurableSet (⋂ j : Fin k, E j m) := MeasurableSet.iInter fun j ↦ (hm j).2
  have hcompl : (P m).real (⋂ j : Fin k, E j m)ᶜ ≤ δ := by
    rw [Set.compl_iInter]
    have hbi : (P m).real (⋃ j ∈ (Finset.univ : Finset (Fin k)), (E j m)ᶜ) ≤
        ∑ j ∈ (Finset.univ : Finset (Fin k)), (P m).real (E j m)ᶜ :=
      measureReal_biUnion_finset_le _ _
    simp only [Finset.mem_univ, Set.iUnion_true] at hbi
    refine hbi.trans ((Finset.sum_le_sum (g := fun _ ↦ δ / (k : ℝ)) fun j _ ↦ ?_).trans_eq ?_)
    · have h1 := (hm j).1
      rw [measureReal_compl (hm j).2, probReal_univ] at *; linarith
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hk_pos.ne']
  rw [measureReal_compl hmeas, probReal_univ] at hcompl
  exact ⟨by linarith, hmeas⟩

private lemma eventually_sum_rpow_w0_sub_bound {d k : ℕ} {α γ c : ℝ}
    (hα : 0 < α) (hγ : γ ∈ Set.Ioo 0 1) (hc : 0 < c)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    ∀ᶠ m : ℕ in Filter.atTop,
      2 ≤ m ∧
      ∀ W W0 : NNWeights d m, ‖W - W0‖ ≤ (Real.log m) ^ (2 / α) →
        ∀ j : Fin k,
          (Real.log m) ^ (2 / α) * ‖gradW_w α m (X j) W - gradW_w α m (X j) W0‖ ^ 2 <
            c * (m : ℝ) ^ (-2 * γ / α) := by
  let M_X : ℝ := 1 + ∑ j : Fin k, ‖X j‖ ^ 2
  have hMX_pos : 0 < M_X := by
    have h0 : 0 ≤ ∑ j : Fin k, ‖X j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hbound :=
    (isLittleO_rpow_mul_log_rpow hα hγ).bound (div_pos hc (mul_pos two_pos hMX_pos))
  filter_upwards [eventually_ge_atTop 2, hbound] with m hm hle
  refine ⟨hm, fun W W0 hW j ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlog_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hrpow_pos : 0 < (m : ℝ) ^ (-2 * γ / α) := Real.rpow_pos_of_pos hm_pos _
  have hdet := gradW_w_sub_sq_le α hm (X j) hW
  rw [show ((Real.log m) ^ (2 / α)) ^ 2 = (Real.log m) ^ (4 / α) by
    rw [sq, ← Real.rpow_add hlog_pos]; congr 1; ring] at hdet
  have hXj : ‖X j‖ ^ 2 ≤ M_X := by
    linarith [Finset.single_le_sum (fun j' _ ↦ sq_nonneg ‖X j'‖) (Finset.mem_univ j)]
  have hle' : (m : ℝ) ^ (-(2 / α)) * (Real.log m) ^ (4 / α) ≤
      c / (2 * M_X) * (m : ℝ) ^ (-2 * γ / α) := by
    have hl : 0 ≤ (m : ℝ) ^ (-(2 / α)) * (Real.log m) ^ (4 / α) :=
      mul_nonneg (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg hlog_pos.le _)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hl, abs_of_pos hrpow_pos] using hle
  calc (Real.log m) ^ (2 / α) *
        ‖gradW_w α m (X j) W - gradW_w α m (X j) W0‖ ^ 2
      ≤ ‖X j‖ ^ 2 * ((m : ℝ) ^ (-(2 / α)) * (Real.log m) ^ (4 / α)) := hdet.trans_eq (by ring)
    _ ≤ M_X * (c / (2 * M_X) * (m : ℝ) ^ (-2 * γ / α)) := mul_le_mul hXj hle'
          (mul_nonneg (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg hlog_pos.le _))
          hMX_pos.le
    _ = (c / 2) * (m : ℝ) ^ (-2 * γ / α) := by field_simp [hMX_pos.ne']
    _ < c * (m : ℝ) ^ (-2 * γ / α) := by nlinarith

/-! ### Lemma `lem_stab4`: NTK Perturbation and Lower Eigenvalue on the Exit Ball -/

private lemma lem_stab4_event {d k : ℕ} [NeZero k] {α γ : ℝ}
    (hα : α ∈ Set.Ioo 0 2) (hγ : γ ∈ Set.Ioo 0 1)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (hX : LinearIndependent ℝ X)
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)}
    (init : ∀ m, AlphaStableInit (P m) α d m) {δ : ℝ} (hδ : 0 < δ) :
    let _ : ∀ m, IsProbabilityMeasure (P m) := fun m ↦ (init m).isProbabilityMeasure
    ∃ lam : ℝ, 0 < lam ∧ ∀ᶠ m : ℕ in Filter.atTop,
      ∃ G : Set (Ω m), MeasurableSet G ∧ 1 - δ ≤ (P m).real G ∧
        ∀ ω ∈ G, ∀ W : NNWeights d m,
          ‖W - (init m).W0 ω‖ ≤ (Real.log m) ^ (2 / α) →
            frobeniusNorm (rescaledNTKTwo α m X W - rescaledNTKTwo α m X ((init m).W0 ω)) <
                lam * (m : ℝ) ^ (-γ / α) ∧
              lam / 2 < (posSemidef_rescaledNTK α m X W).isHermitian.minEigenvalue := by
  intro _
  obtain ⟨_, _, lam, _, _, hlam_pos, hev_eig⟩ :=
    th_grad_asy2 hα X hX init (div_pos hδ two_pos)
  have hev_eig_meas : ∀ᶠ m : ℕ in Filter.atTop,
      1 - δ / 2 ≤ (P m).real
        {ω | lam < (posSemidef_rescaledNTKTwo α m X ((init m).W0 ω)).isHermitian.minEigenvalue} ∧
      MeasurableSet
        {ω | lam < (posSemidef_rescaledNTKTwo α m X ((init m).W0 ω)).isHermitian.minEigenvalue} :=
    hev_eig.mono fun m hm ↦ ⟨hm.2.1,
      measurableSet_minEigenvalue_rescaledNTKTwo_gt X (init m).measurable_W0 lam⟩
  have hdiag_bound : ∀ j : Fin k, ∃ Cj : ℝ, 0 < Cj ∧ ∀ᶠ m : ℕ in Filter.atTop,
      1 - (δ / 2) / (k : ℝ) ≤ (P m).real
        {ω | ‖rescaledNTKTwo α m X ((init m).W0 ω) j j‖ < Cj} ∧
      MeasurableSet {ω | ‖rescaledNTKTwo α m X ((init m).W0 ω) j j‖ < Cj} := fun j ↦
    eventually_norm_lt_of_tendstoInDistribution_comp
      (fun m ↦ (measurable_rescaledNTKTwo α m X).comp (init m).measurable_W0)
      (grad_asy_2 hα X init)
      ((continuous_apply j).comp (continuous_apply j) :
        Continuous (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M j j))
      (div_pos (div_pos hδ two_pos) (Nat.cast_pos.mpr (NeZero.pos k)))
  choose Cj hCj_pos hCj_ev using hdiag_bound
  let Cmax : ℝ := Finset.univ.sup' Finset.univ_nonempty Cj
  have hCmax_pos : 0 < Cmax := by
    obtain ⟨j₀, _⟩ := Finset.univ_nonempty (α := Fin k)
    exact (hCj_pos j₀).trans_le (Finset.le_sup' Cj (Finset.mem_univ j₀))
  let M : ℝ := Real.sqrt Cmax
  have hM_pos : 0 < M := Real.sqrt_pos.mpr hCmax_pos
  have hev_diag_all : ∀ᶠ m : ℕ in Filter.atTop,
      1 - δ / 2 ≤ (P m).real
        (⋂ j : Fin k, {ω | ‖rescaledNTKTwo α m X ((init m).W0 ω) j j‖ < Cj j}) ∧
      MeasurableSet (⋂ j : Fin k, {ω | ‖rescaledNTKTwo α m X ((init m).W0 ω) j j‖ < Cj j}) :=
    eventually_iInter_fin_ge hCj_ev
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  let eps0 : ℝ := min 1 (lam / (2 * (k : ℝ) * (2 * M + 1)))
  have heps0_pos : 0 < eps0 :=
    lt_min zero_lt_one (div_pos hlam_pos (mul_pos (mul_pos two_pos hk_pos) (by positivity)))
  have hev_det := eventually_sum_rpow_w0_sub_bound hα.1 hγ (sq_pos_of_pos heps0_pos) X
  have hev_small : ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ (-γ / α) ≤ 1 / 2 := by
    have hpow_tend : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-γ / α)) atTop (𝓝 0) := by
      rw [show (fun m : ℕ ↦ (m : ℝ) ^ (-γ / α)) = (fun x : ℝ ↦ x ^ (-(γ / α))) ∘ Nat.cast by
        ext m; simp [neg_div]]
      exact (tendsto_rpow_neg_atTop (div_pos hγ.1 hα.1)).comp tendsto_natCast_atTop_atTop
    exact (hpow_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun m hm ↦ hm.le
  refine ⟨lam, hlam_pos, ?_⟩
  filter_upwards [hev_eig_meas, hev_diag_all, hev_det, hev_small] with
    m ⟨hE1_p, hE1_m⟩ ⟨hE2_p, hE2_m⟩ ⟨hm2, hdet⟩ hmsmall
  let G : Set (Ω m) :=
    {ω | lam < (posSemidef_rescaledNTKTwo α m X ((init m).W0 ω)).isHermitian.minEigenvalue} ∩
      (⋂ j : Fin k, {ω | ‖rescaledNTKTwo α m X ((init m).W0 ω) j j‖ < Cj j})
  obtain ⟨hG_p, hG_m⟩ := measureReal_inter_ge_of_ge hE1_m hE2_m hE1_p hE2_p
  refine ⟨G, hG_m, by linarith, fun ω ⟨hω_eig, hω_diag⟩ W hW ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlog_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hW0_grad : ∀ j : Fin k,
      (Real.log m) ^ (1 / α) * ‖gradW_w α m (X j) ((init m).W0 ω)‖ ≤ M := fun j ↦ by
    have hj_lt : ‖rescaledNTKTwo α m X ((init m).W0 ω) j j‖ < Cj j :=
      (Set.mem_iInter.mp hω_diag j)
    have hdiag_eq := rescaledNTKTwo_entry_eq_inner_gradW_w α hm2 X ((init m).W0 ω) j j
    rw [real_inner_self_eq_norm_sq] at hdiag_eq
    have hsq_le : ((Real.log m) ^ (1 / α) * ‖gradW_w α m (X j) ((init m).W0 ω)‖) ^ 2 ≤
        M ^ 2 := by
      have hlog_eq : (Real.log m) ^ (2 / α) = ((Real.log m) ^ (1 / α)) ^ 2 := by
        rw [sq, ← Real.rpow_add hlog_pos]; congr 1; ring
      have hdiag_le : rescaledNTKTwo α m X ((init m).W0 ω) j j ≤ Cmax :=
        ((le_abs_self _).trans hj_lt.le).trans (Finset.le_sup' Cj (Finset.mem_univ j))
      rw [mul_pow, ← hlog_eq, hdiag_eq]
      exact hdiag_le.trans (Real.sq_sqrt hCmax_pos.le).symm.le
    exact (sq_le_sq₀ (mul_nonneg (Real.rpow_nonneg hlog_pos.le _) (norm_nonneg _))
      hM_pos.le).mp hsq_le
  let eps : ℝ := eps0 * (m : ℝ) ^ (-γ / α)
  have heps_pos : 0 < eps := mul_pos heps0_pos (Real.rpow_pos_of_pos hm_pos _)
  have hdiff_grad : ∀ j : Fin k,
      (Real.log m) ^ (1 / α) *
        ‖gradW_w α m (X j) W - gradW_w α m (X j) ((init m).W0 ω)‖ ≤ eps := fun j ↦ by
    have hsq_lt := hdet W ((init m).W0 ω) hW j
    have hlog_eq : (Real.log m) ^ (2 / α) = ((Real.log m) ^ (1 / α)) ^ 2 := by
      rw [sq, ← Real.rpow_add hlog_pos]; congr 1; ring
    have hm_eq : (m : ℝ) ^ (-2 * γ / α) = ((m : ℝ) ^ (-γ / α)) ^ 2 := by
      rw [sq, ← Real.rpow_add hm_pos]; congr 1; ring
    rw [hlog_eq, ← mul_pow, hm_eq, ← mul_pow] at hsq_lt
    exact ((sq_le_sq₀ (mul_nonneg (Real.rpow_nonneg hlog_pos.le _) (norm_nonneg _))
      heps_pos.le).mp hsq_lt.le)
  have hfrob_le :
      frobeniusNorm (rescaledNTKTwo α m X W - rescaledNTKTwo α m X ((init m).W0 ω)) ≤
        (k : ℝ) * ((2 * M + eps) * eps) :=
    frobeniusNorm_rescaledNTKTwo_sub_le α hm2 X hM_pos.le heps_pos.le hW0_grad hdiff_grad
  have hm_le_one : (m : ℝ) ^ (-γ / α) ≤ 1 := by
    exact hmsmall.trans (by norm_num)
  have heps_le_one : eps ≤ 1 := by
    calc eps = eps0 * (m : ℝ) ^ (-γ / α) := rfl
      _ ≤ 1 * 1 := mul_le_mul (min_le_left _ _) hm_le_one
          (Real.rpow_nonneg hm_pos.le _) zero_le_one
      _ = 1 := one_mul 1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hfrob_lt :
      frobeniusNorm (rescaledNTKTwo α m X W - rescaledNTKTwo α m X ((init m).W0 ω)) <
        lam * (m : ℝ) ^ (-γ / α) := by
    have h1 : (k : ℝ) * ((2 * M + eps) * eps) ≤ (lam / 2) * (m : ℝ) ^ (-γ / α) := by
      calc (k : ℝ) * ((2 * M + eps) * eps)
          ≤ (k : ℝ) * ((2 * M + 1) * ((lam / (2 * (k : ℝ) * (2 * M + 1))) *
              (m : ℝ) ^ (-γ / α))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) ?_ heps_pos.le
              (by positivity)) hk_pos.le
            exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hm_pos.le _)
        _ = (lam / 2) * (m : ℝ) ^ (-γ / α) := by
            field_simp [hk_pos.ne', (show 0 < 2 * M + 1 by positivity).ne']
    have h2 : (lam / 2) * (m : ℝ) ^ (-γ / α) < lam * (m : ℝ) ^ (-γ / α) := by
      have hm_rpow_pos : 0 < (m : ℝ) ^ (-γ / α) := Real.rpow_pos_of_pos hm_pos _
      nlinarith
    exact (hfrob_le.trans h1).trans_lt h2
  have hfrob_half :
      frobeniusNorm (rescaledNTKTwo α m X W - rescaledNTKTwo α m X ((init m).W0 ω)) < lam / 2 :=
    hfrob_lt.trans_le (by nlinarith [hmsmall, hlam_pos])
  exact ⟨hfrob_lt, half_lt_minEigenvalue_rescaledNTK_of_frobeniusNorm_lt α m X hω_eig hfrob_half⟩

/-- **Lemma `lem_stab4`** (`FFP_ntk.tex`, lines 1169–1257): under linear independence of `X`, for
every `δ > 0` and `γ ∈ (0, 1)` there exists `lam > 0` such that for sufficiently large `m`, with
probability at least `1 - δ`, every weight `W` within `‖W - W0‖ ≤ (log m) ^ (2 / α)` satisfies
`frobeniusNorm (rescaledNTKTwo α m X W - rescaledNTKTwo α m X W0) < lam * m ^ (-γ / α)` and
`lam / 2 < minEigenvalue (rescaledNTK α m X W)`. -/
theorem lem_stab4 {d k : ℕ} [NeZero k] {α γ : ℝ}
    (hα : α ∈ Set.Ioo 0 2) (hγ : γ ∈ Set.Ioo 0 1)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (hX : LinearIndependent ℝ X)
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)}
    (init : ∀ m, AlphaStableInit (P m) α d m) {δ : ℝ} (hδ : 0 < δ) :
    let _ : ∀ m, IsProbabilityMeasure (P m) := fun m ↦ (init m).isProbabilityMeasure
    ∃ lam : ℝ, 0 < lam ∧ ∀ᶠ m : ℕ in Filter.atTop,
      1 - δ ≤ (P m).real {ω | ∀ W : NNWeights d m,
        ‖W - (init m).W0 ω‖ ≤ (Real.log m) ^ (2 / α) →
          frobeniusNorm (rescaledNTKTwo α m X W - rescaledNTKTwo α m X ((init m).W0 ω)) <
              lam * (m : ℝ) ^ (-γ / α) ∧
            lam / 2 < (posSemidef_rescaledNTK α m X W).isHermitian.minEigenvalue} := by
  intro _
  obtain ⟨lam, hlam_pos, hev⟩ := lem_stab4_event hα hγ X hX init hδ
  refine ⟨lam, hlam_pos, hev.mono fun m ⟨G, _, hGp, hGspec⟩ ↦ ?_⟩
  exact hGp.trans (measureReal_mono (fun ω hω W hW ↦ hGspec ω hω W hW) (measure_ne_top _ _))

/-! ### Lemma `lem_stab5` and Initial Residual/Gradient Bounds (`lem_stab5_initBounds`) -/

private lemma hasMultivariateStableTail_sq_stable {α : ℝ} (hα : α ∈ Set.Ioo 0 2) :
    let σS := TauCeti.Probability.stableMeasure α 0 1 0
    let μsq : Measure ℝ := σS.map (fun y : ℝ ↦ y ^ 2)
    let Γsq : Measure ℝ :=
      ENNReal.ofReal (twoSidedStableTailConst α / twoSidedStableTailConst (α / 2)) •
        Measure.dirac (1 : ℝ)
    HasMultivariateStableTail μsq (α / 2) Γsq := by
  intro σS μsq Γsq
  have hα2 : α / 2 ∈ Set.Ioo 0 2 := ⟨half_pos hα.1, by linarith [hα.2]⟩
  have hC2_pos : 0 < twoSidedStableTailConst (α / 2) := twoSidedStableTailConst_pos hα2
  have hC1_pos : 0 < twoSidedStableTailConst α := twoSidedStableTailConst_pos hα
  rw [hasMultivariateStableTail_iff]
  intro x hx B hBm _
  have hS_meas : ∀ n : ℕ, MeasurableSet
      {z : ℝ | (n : ℝ) ^ (1 / (α / 2)) * x < ‖z‖ ∧ (‖z‖⁻¹ • z) ∈ B} := fun n ↦
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (hBm.preimage (continuous_norm.measurable.inv.smul measurable_id))
  by_cases h1B : (1 : ℝ) ∈ B
  · have hlim_base := tendsto_rpow_mul_stableMeasure_abs_gt_sqrt_const hα hx
    have hrpow_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 / α)) atTop atTop :=
      (tendsto_rpow_atTop (div_pos two_pos hα.1)).comp tendsto_natCast_atTop_atTop
    have hlim_nat := hlim_base.comp hrpow_atTop
    have hlim_tgt : twoSidedStableTailConst α * x ^ (-(α / 2)) =
        twoSidedStableTailConst (α / 2) * x ^ (-(α / 2)) * Γsq.real B := by
      have hΓB : Γsq.real B = twoSidedStableTailConst α / twoSidedStableTailConst (α / 2) := by
        dsimp only [Γsq]
        rw [measureReal_def, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hBm,
          Set.indicator_of_mem h1B, Pi.one_apply, mul_one,
          ENNReal.toReal_ofReal (div_nonneg hC1_pos.le hC2_pos.le)]
      rw [hΓB]
      field_simp [hC2_pos.ne']
    rw [← hlim_tgt]
    refine hlim_nat.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpow_mul : ((n : ℝ) ^ (2 / α)) ^ (α / 2) = n := by
      rw [← Real.rpow_mul hn_pos.le, show (2 / α) * (α / 2) = 1 by field_simp [hα.1.ne'],
        Real.rpow_one]
    have hpow_eq : (n : ℝ) ^ (1 / (α / 2)) = (n : ℝ) ^ (2 / α) := by congr 1; ring
    have hpre : (fun y : ℝ ↦ y ^ 2) ⁻¹'
        {z : ℝ | (n : ℝ) ^ (1 / (α / 2)) * x < ‖z‖ ∧ (‖z‖⁻¹ • z) ∈ B} =
        {y : ℝ | Real.sqrt ((n : ℝ) ^ (2 / α) * x) < |y|} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg y),
        smul_eq_mul, hpow_eq]
      constructor
      · rintro ⟨hlt, _⟩
        have hy_ne : y ≠ 0 := by
          intro h0
          rw [h0, zero_pow two_ne_zero] at hlt
          linarith [mul_pos (Real.rpow_pos_of_pos hn_pos (2 / α)) hx]
        refine (Real.sqrt_lt' (abs_pos.mpr hy_ne)).mpr ?_
        simpa only [sq_abs] using hlt
      · intro hlt
        have hy_pos : 0 < |y| := (Real.sqrt_nonneg _).trans_lt hlt
        have hsq_gt : (n : ℝ) ^ (2 / α) * x < y ^ 2 := by
          have := (Real.sqrt_lt' hy_pos).mp hlt
          simpa only [sq_abs] using this
        have hy2_pos : 0 < y ^ 2 := (mul_pos (Real.rpow_pos_of_pos hn_pos (2 / α)) hx).trans hsq_gt
        refine ⟨hsq_gt, ?_⟩
        rwa [inv_mul_cancel₀ hy2_pos.ne']
    dsimp only [Function.comp_apply, μsq]
    rw [map_measureReal_apply (continuous_pow 2).measurable (hS_meas n), hpre, hpow_mul]
  · have hΓB0 : Γsq.real B = 0 := by
      dsimp only [Γsq]
      rw [measureReal_def, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hBm,
        Set.indicator_of_notMem h1B, mul_zero, ENNReal.toReal_zero]
    rw [hΓB0, mul_zero]
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpre_empty : (fun y : ℝ ↦ y ^ 2) ⁻¹'
        {z : ℝ | (n : ℝ) ^ (1 / (α / 2)) * x < ‖z‖ ∧ (‖z‖⁻¹ • z) ∈ B} = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg y),
        smul_eq_mul, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hlt, hB⟩
      have hr_pos : 0 < (n : ℝ) ^ (1 / (α / 2)) * x :=
        mul_pos (Real.rpow_pos_of_pos hn_pos _) hx
      have hy2_pos : 0 < y ^ 2 := hr_pos.trans hlt
      rw [inv_mul_cancel₀ hy2_pos.ne'] at hB
      exact h1B hB
    dsimp only [μsq]
    rw [map_measureReal_apply (continuous_pow 2).measurable (hS_meas n), hpre_empty,
      measureReal_empty, mul_zero]

private lemma eventually_sum_sq_w_lt {d : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)}
    (init : ∀ m, AlphaStableInit (P m) α d m) {δ : ℝ} (hδ : 0 < δ) :
    let _ : ∀ m, IsProbabilityMeasure (P m) := fun m ↦ (init m).isProbabilityMeasure
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ m : ℕ in Filter.atTop,
      1 - δ ≤ (P m).real
        {ω | (m : ℝ) ^ (-(2 / α)) * ∑ i : Fin m, (((init m).W0 ω).w i) ^ 2 < K} ∧
      MeasurableSet
        {ω | (m : ℝ) ^ (-(2 / α)) * ∑ i : Fin m, (((init m).W0 ω).w i) ^ 2 < K} := by
  intro _
  have hα2 : α / 2 ∈ Set.Ioo 0 1 := ⟨half_pos hα.1, by linarith [hα.2]⟩
  have hα2' : α / 2 ∈ Set.Ioo 0 2 := ⟨hα2.1, hα2.2.trans one_lt_two⟩
  let σS := TauCeti.Probability.stableMeasure α 0 1 0
  let _ : IsProbabilityMeasure σS :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0) ⟨hα.1, hα.2.le⟩
      (by norm_num) 1 0
  let μsq : Measure ℝ := σS.map (fun y : ℝ ↦ y ^ 2)
  let _ : IsProbabilityMeasure μsq :=
    (Measure.isProbabilityMeasure_map_iff (continuous_pow 2).measurable.aemeasurable).mpr
      inferInstance
  let Γsq : Measure ℝ :=
    ENNReal.ofReal (twoSidedStableTailConst α / twoSidedStableTailConst (α / 2)) •
      Measure.dirac (1 : ℝ)
  have hΓsq : IsAmbientSpectralMeasure Γsq := by
    have hdir := ProbabilityTheory.isAmbientSpectralMeasure_dirac (by norm_num : ‖(1 : ℝ)‖ = 1)
    simpa [Γsq, ENNReal.ofReal] using
      hdir.smul (Real.toNNReal (twoSidedStableTailConst α / twoSidedStableTailConst (α / 2)))
  let ξ : ∀ m, Fin m → Ω m → ℝ := fun m i ω ↦ (((init m).W0 ω).w i) ^ 2
  have hξ_indep : ∀ m, iIndepFun (ξ m) (P m) := fun m ↦
    (init m).iIndepFun_w.comp (fun _ y ↦ y ^ 2) (fun _ ↦ (continuous_pow 2).measurable)
  have hξ_law : ∀ m i, HasLaw (ξ m i) μsq (P m) := fun m i ↦ by
    have hw := (init m).law_w i
    refine ⟨(continuous_pow 2).measurable.comp_aemeasurable hw.aemeasurable, ?_⟩
    change (P m).map ((fun y : ℝ ↦ y ^ 2) ∘ fun ω ↦ ((init m).W0 ω).w i) = μsq
    rw [← (continuous_pow 2).measurable.aemeasurable.map_map_of_aemeasurable hw.aemeasurable,
      hw.map_eq]
  have hclt := tendstoInDistribution_sum_inv_rpow_multivariateStable_of_lt_one
    hξ_indep hξ_law hα2 hΓsq (hasMultivariateStableTail_sq_stable hα)
    (⟨aemeasurable_id, Measure.map_id⟩ :
      HasLaw id (multivariateStableMeasure (α / 2) Γsq)
        (multivariateStableMeasure (α / 2) Γsq))
  have hpow_eq : -(1 / (α / 2)) = -(2 / α) := by ring
  have hmeas_sum : ∀ m : ℕ,
      Measurable (fun ω : Ω m ↦ (m : ℝ) ^ (-(2 / α)) * ∑ i : Fin m, (((init m).W0 ω).w i) ^ 2) :=
    fun m ↦ measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      (continuous_pow 2).measurable.comp ((init m).measurable_w i))
  have htend : TendstoInDistribution
      (fun (m : ℕ) (ω : Ω m) ↦ (m : ℝ) ^ (-(2 / α)) * ∑ i : Fin m, (((init m).W0 ω).w i) ^ 2)
      atTop id P (multivariateStableMeasure (α / 2) Γsq) :=
    hclt.congr (fun m ↦ Eventually.of_forall fun ω ↦ by
      simp only [smul_eq_mul, hpow_eq, ξ]) (Eventually.of_forall fun _ ↦ rfl)
  obtain ⟨K, hK_pos, hev⟩ := eventually_norm_lt_of_tendstoInDistribution_comp
    hmeas_sum htend continuous_id hδ
  refine ⟨K, hK_pos, hev.mono fun m ⟨hp, hms⟩ ↦ ?_⟩
  have hset_eq : {ω | ‖id ((m : ℝ) ^ (-(2 / α)) * ∑ i : Fin m, (((init m).W0 ω).w i) ^ 2)‖ < K} =
      {ω | (m : ℝ) ^ (-(2 / α)) * ∑ i : Fin m, (((init m).W0 ω).w i) ^ 2 < K} := by
    ext ω
    have hnn : 0 ≤ (m : ℝ) ^ (-(2 / α)) * ∑ i : Fin m, (((init m).W0 ω).w i) ^ 2 :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    simp only [Set.mem_ofPred_eq, id_eq, Real.norm_eq_abs, abs_of_nonneg hnn]
  rw [hset_eq] at hp hms
  exact ⟨hp, hms⟩

private lemma lem_stab5_event {d k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d))
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)}
    (init : ∀ m, AlphaStableInit (P m) α d m) {δ : ℝ} (hδ : 0 < δ) :
    let _ : ∀ m, IsProbabilityMeasure (P m) := fun m ↦ (init m).isProbabilityMeasure
    ∃ M₁ : ℝ, 0 < M₁ ∧ ∀ᶠ m : ℕ in Filter.atTop,
      ∃ G : Set (Ω m), MeasurableSet G ∧ 1 - δ ≤ (P m).real G ∧
        ∀ ω ∈ G, ∀ W : NNWeights d m,
          ‖W - (init m).W0 ω‖ ≤ (Real.log m) ^ (2 / α) →
            ∀ j : Fin k,
              (Real.log m) ^ (1 / α) *
                ‖gradW_w0 α m (X j) W - gradW_w0 α m (X j) ((init m).W0 ω)‖ < M₁ := by
  intro _
  obtain ⟨K, hK_pos, hev_w⟩ := eventually_sum_sq_w_lt hα init hδ
  have hlog_littleO : (fun m : ℕ ↦ (m : ℝ) ^ (-(2 / α)) * (Real.log m) ^ (4 / α)) =o[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
    have h1 := isLittleO_rpow_mul_log_rpow hα.1
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
    have h2 : (fun m : ℕ ↦ (m : ℝ) ^ (-2 * (1 / 2 : ℝ) / α)) =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
      have htend : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-(1 / α))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (one_div_pos.mpr hα.1)).comp tendsto_natCast_atTop_atTop
      simpa only [show -2 * (1 / 2 : ℝ) / α = -(1 / α) by ring] using
        Asymptotics.isLittleO_of_tendsto (fun _ h ↦ absurd h one_ne_zero)
          (by simpa using htend : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-(1 / α)) / (1 : ℝ)) atTop (𝓝 0))
    exact h1.trans h2
  have hlog_small : ∀ᶠ m : ℕ in Filter.atTop,
      (m : ℝ) ^ (-(2 / α)) * (Real.log m) ^ (4 / α) ≤ 1 := by
    have hbd := hlog_littleO.bound zero_lt_one
    filter_upwards [eventually_ge_atTop 2, hbd] with m hm hle
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hlog_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hnn : 0 ≤ (m : ℝ) ^ (-(2 / α)) * (Real.log m) ^ (4 / α) :=
      mul_nonneg (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg hlog_pos.le _)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnn, norm_one, one_mul] using hle
  let M_X : ℝ := 1 + ∑ j : Fin k, ‖X j‖ ^ 2
  have hMX_pos : 0 < M_X := by
    have h0 : 0 ≤ ∑ j : Fin k, ‖X j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  let M₁ : ℝ := Real.sqrt (M_X * (2 + 2 * K)) + 1
  have hM₁_pos : 0 < M₁ := by positivity
  refine ⟨M₁, hM₁_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hlog_small, hev_w] with m hm hlog_le ⟨hGp, hGm⟩
  refine ⟨_, hGm, hGp, fun ω hω W hW j ↦ ?_⟩
  have hGω : (m : ℝ) ^ (-(2 / α)) * ∑ i : Fin m, (((init m).W0 ω).w i) ^ 2 < K := hω
  have hdet := gradW_w0_sub_sq_le α hm (X j) W ((init m).W0 ω)
  have hlog_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hW_sq : ‖W - (init m).W0 ω‖ ^ 2 ≤ (Real.log m) ^ (4 / α) := by
    calc ‖W - (init m).W0 ω‖ ^ 2 ≤ ((Real.log m) ^ (2 / α)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hW 2
      _ = (Real.log m) ^ (4 / α) := by rw [sq, ← Real.rpow_add hlog_pos]; congr 1; ring
  have hterm1 : 2 * (m : ℝ) ^ (-(2 / α)) * ‖W - (init m).W0 ω‖ ^ 2 ≤ 2 := by
    calc 2 * (m : ℝ) ^ (-(2 / α)) * ‖W - (init m).W0 ω‖ ^ 2
        ≤ 2 * (m : ℝ) ^ (-(2 / α)) * (Real.log m) ^ (4 / α) :=
          mul_le_mul_of_nonneg_left hW_sq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
            (Real.rpow_nonneg hm_pos.le _))
      _ = 2 * ((m : ℝ) ^ (-(2 / α)) * (Real.log m) ^ (4 / α)) := mul_assoc _ _ _
      _ ≤ 2 * 1 := by linarith
      _ = 2 := by ring
  have hXj : ‖X j‖ ^ 2 ≤ M_X := by
    linarith [Finset.single_le_sum (fun j' _ ↦ sq_nonneg ‖X j'‖) (Finset.mem_univ j)]
  have hbound_sq :
      (Real.log m) ^ (2 / α) * ‖gradW_w0 α m (X j) W - gradW_w0 α m (X j) ((init m).W0 ω)‖ ^ 2 ≤
        M_X * (2 + 2 * K) := by
    calc (Real.log m) ^ (2 / α) *
          ‖gradW_w0 α m (X j) W - gradW_w0 α m (X j) ((init m).W0 ω)‖ ^ 2
        ≤ ‖X j‖ ^ 2 * (2 * (m : ℝ) ^ (-(2 / α)) * ‖W - (init m).W0 ω‖ ^ 2 +
            2 * ((m : ℝ) ^ (-(2 / α)) * ∑ i : Fin m, (((init m).W0 ω).w i) ^ 2)) :=
          hdet.trans_eq (by ring)
      _ ≤ M_X * (2 + 2 * K) := by
          refine mul_le_mul hXj (by linarith) ?_ hMX_pos.le
          exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hm_pos.le _))
            (sq_nonneg _)) (mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg hm_pos.le _)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  have hlog_sq : (Real.log m) ^ (2 / α) = ((Real.log m) ^ (1 / α)) ^ 2 := by
    rw [sq, ← Real.rpow_add hlog_pos]; congr 1; ring
  rw [hlog_sq, ← mul_pow] at hbound_sq
  have hle_sqrt := (sq_le_sq₀ (mul_nonneg (Real.rpow_nonneg hlog_pos.le _) (norm_nonneg _))
    (Real.sqrt_nonneg _)).mp (hbound_sq.trans (Real.sq_sqrt (by positivity)).symm.le)
  exact hle_sqrt.trans_lt (by linarith)

/-- **Lemma `lem_stab5`** (`FFP_ntk.tex`, lines 1259–1339): for every `δ > 0`, there exists
`M > 0` such that for sufficiently large `m`, with probability at least `1 - δ`, the first-layer
gradient perturbation satisfies
`(log m) ^ (1 / α) * ‖gradW_w0 α m (X j) W - gradW_w0 α m (X j) W0‖ < M`
simultaneously for all `j : Fin k` and all `W` with `‖W - W0‖ ≤ (log m) ^ (2 / α)`. -/
theorem lem_stab5 {d k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d))
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)}
    (init : ∀ m, AlphaStableInit (P m) α d m) {δ : ℝ} (hδ : 0 < δ) :
    let _ : ∀ m, IsProbabilityMeasure (P m) := fun m ↦ (init m).isProbabilityMeasure
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ m : ℕ in Filter.atTop,
      1 - δ ≤ (P m).real {ω | ∀ W : NNWeights d m,
        ‖W - (init m).W0 ω‖ ≤ (Real.log m) ^ (2 / α) →
          ∀ j : Fin k,
            (Real.log m) ^ (1 / α) *
              ‖gradW_w0 α m (X j) W - gradW_w0 α m (X j) ((init m).W0 ω)‖ < M} := by
  intro _
  obtain ⟨M, hM_pos, hev⟩ := lem_stab5_event hα X init hδ
  refine ⟨M, hM_pos, hev.mono fun m ⟨G, _, hGp, hGspec⟩ ↦ ?_⟩
  exact hGp.trans (measureReal_mono (fun ω hω W hW j ↦ hGspec ω hω W hW j) (measure_ne_top _ _))

/-- Uniform-in-width initial residual and gradient bounds (`FFP_ntk.tex`, lines 1327–1338): for
every `δ > 0`, there exists `M₂ > 0` and measurable events of probability at least `1 - δ` for
sufficiently large `m` on which `‖Y - rescaledNNOutput α m X W0‖ < M₂` and
`(log m) ^ (1 / α) * ‖gradW α m (X j) W0‖ < M₂` for every `j : Fin k`. -/
theorem lem_stab5_initBounds {d k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (Y : EuclideanSpace ℝ (Fin k))
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)}
    (init : ∀ m, AlphaStableInit (P m) α d m) {δ : ℝ} (hδ : 0 < δ) :
    let _ : ∀ m, IsProbabilityMeasure (P m) := fun m ↦ (init m).isProbabilityMeasure
    ∃ M₂ : ℝ, 0 < M₂ ∧ ∀ᶠ m : ℕ in Filter.atTop,
      ∃ G : Set (Ω m), MeasurableSet G ∧ 1 - δ ≤ (P m).real G ∧
        ∀ ω ∈ G,
          ‖Y - rescaledNNOutput α m X ((init m).W0 ω)‖ < M₂ ∧
          ∀ j : Fin k, (Real.log m) ^ (1 / α) * ‖gradW α m (X j) ((init m).W0 ω)‖ < M₂ := by
  intro _
  obtain ⟨M_out, hMout_pos, hev_out⟩ := eventually_norm_lt_of_tendstoInDistribution_comp
    (fun m ↦ (measurable_rescaledNNOutput α m X).comp (init m).measurable_W0)
    (teo_priorlimit hα X init) continuous_id (div_pos hδ two_pos)
  rcases eq_or_ne k 0 with rfl | hk_ne
  · refine ⟨‖Y‖ + M_out + 1, by positivity, ?_⟩
    filter_upwards [hev_out] with m ⟨hP, hmeas⟩
    refine ⟨{ω | ‖id (rescaledNNOutput α m X ((init m).W0 ω))‖ < M_out}, hmeas,
      (by linarith : 1 - δ ≤ 1 - δ / 2).trans hP, fun ω hω ↦ ⟨?_, fun j ↦ Fin.elim0 j⟩⟩
    have hnorm_lt : ‖rescaledNNOutput α m X ((init m).W0 ω)‖ < M_out := hω
    calc ‖Y - rescaledNNOutput α m X ((init m).W0 ω)‖
        ≤ ‖Y‖ + ‖rescaledNNOutput α m X ((init m).W0 ω)‖ := norm_sub_le _ _
      _ < ‖Y‖ + M_out + 1 := by linarith
  · have : NeZero k := ⟨hk_ne⟩
    have hdiag1 : ∀ j : Fin k, ∃ C₁j : ℝ, 0 < C₁j ∧ ∀ᶠ m : ℕ in Filter.atTop,
        1 - (δ / 4) / (k : ℝ) ≤ (P m).real
          {ω | ‖rescaledNTKOne α m X ((init m).W0 ω) j j‖ < C₁j} ∧
        MeasurableSet {ω | ‖rescaledNTKOne α m X ((init m).W0 ω) j j‖ < C₁j} := fun j ↦
      eventually_norm_lt_of_tendstoInDistribution_comp
        (fun m ↦ (measurable_rescaledNTKOne α m X).comp (init m).measurable_W0)
        (grad_asy_1 hα X init)
        ((continuous_apply j).comp (continuous_apply j) :
          Continuous (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M j j))
        (div_pos (div_pos hδ (by norm_num : (0 : ℝ) < 4)) (Nat.cast_pos.mpr (NeZero.pos k)))
    have hdiag2 : ∀ j : Fin k, ∃ C₂j : ℝ, 0 < C₂j ∧ ∀ᶠ m : ℕ in Filter.atTop,
        1 - (δ / 4) / (k : ℝ) ≤ (P m).real
          {ω | ‖rescaledNTKTwo α m X ((init m).W0 ω) j j‖ < C₂j} ∧
        MeasurableSet {ω | ‖rescaledNTKTwo α m X ((init m).W0 ω) j j‖ < C₂j} := fun j ↦
      eventually_norm_lt_of_tendstoInDistribution_comp
        (fun m ↦ (measurable_rescaledNTKTwo α m X).comp (init m).measurable_W0)
        (grad_asy_2 hα X init)
        ((continuous_apply j).comp (continuous_apply j) :
          Continuous (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M j j))
        (div_pos (div_pos hδ (by norm_num : (0 : ℝ) < 4)) (Nat.cast_pos.mpr (NeZero.pos k)))
    choose C₁j hC₁_pos hC₁_ev using hdiag1
    choose C₂j hC₂_pos hC₂_ev using hdiag2
    have hev1_all := eventually_iInter_fin_ge hC₁_ev
    have hev2_all := eventually_iInter_fin_ge hC₂_ev
    let C₁max : ℝ := Finset.univ.sup' Finset.univ_nonempty C₁j
    let C₂max : ℝ := Finset.univ.sup' Finset.univ_nonempty C₂j
    have hCmax_nn : 0 ≤ C₁max + C₂max := by
      obtain ⟨j₀, _⟩ := Finset.univ_nonempty (α := Fin k)
      exact add_nonneg ((hC₁_pos j₀).le.trans (Finset.le_sup' C₁j (Finset.mem_univ j₀)))
        ((hC₂_pos j₀).le.trans (Finset.le_sup' C₂j (Finset.mem_univ j₀)))
    let M₂ : ℝ := max (‖Y‖ + M_out) (Real.sqrt (C₁max + C₂max)) + 1
    have hM₂_pos : 0 < M₂ := by positivity
    refine ⟨M₂, hM₂_pos, ?_⟩
    filter_upwards [eventually_ge_atTop 2, hev_out, hev1_all, hev2_all] with
      m hm ⟨hP0, hm0⟩ ⟨hP1, hm1⟩ ⟨hP2, hm2⟩
    obtain ⟨hP12, hm12⟩ := measureReal_inter_ge_of_ge hm1 hm2 hP1 hP2
    obtain ⟨hP, hmG⟩ := measureReal_inter_ge_of_ge hm0 hm12 hP0 hP12
    let G : Set (Ω m) :=
      {ω | ‖id (rescaledNNOutput α m X ((init m).W0 ω))‖ < M_out} ∩
        ((⋂ j : Fin k, {ω | ‖rescaledNTKOne α m X ((init m).W0 ω) j j‖ < C₁j j}) ∩
         (⋂ j : Fin k, {ω | ‖rescaledNTKTwo α m X ((init m).W0 ω) j j‖ < C₂j j}))
    refine ⟨G, hmG, (by linarith : 1 - δ ≤ 1 - (δ / 2 + (δ / 4 + δ / 4))).trans hP,
      fun ω ⟨hω0, hω1, hω2⟩ ↦ ⟨?_, fun j ↦ ?_⟩⟩
    · have hnorm_lt : ‖rescaledNNOutput α m X ((init m).W0 ω)‖ < M_out := hω0
      calc ‖Y - rescaledNNOutput α m X ((init m).W0 ω)‖
          ≤ ‖Y‖ + ‖rescaledNNOutput α m X ((init m).W0 ω)‖ := norm_sub_le _ _
        _ < ‖Y‖ + M_out := by linarith
        _ < M₂ := by linarith [le_max_left (‖Y‖ + M_out) (Real.sqrt (C₁max + C₂max))]
    · have h1 := (Set.mem_iInter.mp hω1 j)
      have h2 := (Set.mem_iInter.mp hω2 j)
      have hlog_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
      have hlog_sq : (Real.log m) ^ (2 / α) = ((Real.log m) ^ (1 / α)) ^ 2 := by
        rw [sq, ← Real.rpow_add hlog_pos]; congr 1; ring
      have heq1 := rescaledNTKOne_entry_eq_inner_gradW_w0 α hm X ((init m).W0 ω) j j
      have heq2 := rescaledNTKTwo_entry_eq_inner_gradW_w α hm X ((init m).W0 ω) j j
      rw [real_inner_self_eq_norm_sq] at heq1 heq2
      have hgrad_sq : ‖gradW α m (X j) ((init m).W0 ω)‖ ^ 2 =
          ‖gradW_w0 α m (X j) ((init m).W0 ω)‖ ^ 2 +
            ‖gradW_w α m (X j) ((init m).W0 ω)‖ ^ 2 := by
        rw [NNWeights.norm_sq_eq]
        congr 1
        · rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp
        · rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [gradW_w_eq, Real.norm_eq_abs, sq_abs]
      have hsq_le : ((Real.log m) ^ (1 / α) * ‖gradW α m (X j) ((init m).W0 ω)‖) ^ 2 ≤
          C₁max + C₂max := by
        calc ((Real.log m) ^ (1 / α) * ‖gradW α m (X j) ((init m).W0 ω)‖) ^ 2
            = (Real.log m) ^ (2 / α) * ‖gradW_w0 α m (X j) ((init m).W0 ω)‖ ^ 2 +
                (Real.log m) ^ (2 / α) * ‖gradW_w α m (X j) ((init m).W0 ω)‖ ^ 2 := by
              rw [mul_pow, ← hlog_sq, hgrad_sq, mul_add]
          _ = rescaledNTKOne α m X ((init m).W0 ω) j j +
                rescaledNTKTwo α m X ((init m).W0 ω) j j := by rw [heq1, heq2]
          _ ≤ C₁j j + C₂j j := add_le_add ((le_abs_self _).trans h1.le)
                ((le_abs_self _).trans h2.le)
          _ ≤ C₁max + C₂max := add_le_add (Finset.le_sup' C₁j (Finset.mem_univ j))
                (Finset.le_sup' C₂j (Finset.mem_univ j))
      have hsqrt_le := (sq_le_sq₀ (mul_nonneg (Real.rpow_nonneg hlog_pos.le _) (norm_nonneg _))
        (Real.sqrt_nonneg _)).mp (hsq_le.trans (Real.sq_sqrt hCmax_nn).symm.le)
      exact hsqrt_le.trans_lt (by linarith [le_max_right (‖Y‖ + M_out) (Real.sqrt (C₁max + C₂max))])

/-! ### Exit-Time Containment (`lem_stab6`) and Theorems 4 & 5 (`teo_ntk0`, `teo_ntk`) -/

private lemma teo_ntk0_event {d k : ℕ} [NeZero k] {α γ c : ℝ}
    (hα : α ∈ Set.Ioo 0 2) (hγ : γ ∈ Set.Ioo 0 1) (hc : 0 < c)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (hX : LinearIndependent ℝ X)
    (Y : EuclideanSpace ℝ (Fin k))
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)}
    (init : ∀ m, AlphaStableInit (P m) α d m) {δ : ℝ} (hδ : 0 < δ) :
    let _ : ∀ m, IsProbabilityMeasure (P m) := fun m ↦ (init m).isProbabilityMeasure
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ᶠ m : ℕ in Filter.atTop,
      2 ≤ m ∧
      ∃ G : Set (Ω m), MeasurableSet G ∧ 1 - δ ≤ (P m).real G ∧
        ∀ ω ∈ G, ∀ W : ℝ → NNWeights d m,
          IsGradientFlowTrajectory α m ((Real.log m) ^ (2 / α)) X Y ((init m).W0 ω) W →
          ∀ t : ℝ, 0 ≤ t →
            ‖W t - (init m).W0 ω‖ < (Real.log m) ^ (2 / α) ∧
            (∀ j : Fin k,
              (Real.log m) ^ (2 / α) *
                ‖gradW_w α m (X j) (W t) - gradW_w α m (X j) ((init m).W0 ω)‖ ^ 2 <
                c * (m : ℝ) ^ (-2 * γ / α)) ∧
            frobeniusNorm (rescaledNTKTwo α m X (W t) -
              rescaledNTKTwo α m X ((init m).W0 ω)) < lam0 * (m : ℝ) ^ (-γ / α) ∧
            lam0 / 2 < (posSemidef_rescaledNTK α m X (W t)).isHermitian.minEigenvalue := by
  intro _
  obtain ⟨lam0, hlam0_pos, hev4⟩ :=
    lem_stab4_event hα hγ X hX init (div_pos hδ (by norm_num : (0 : ℝ) < 4))
  obtain ⟨M₁, hM₁_pos, hev5⟩ :=
    lem_stab5_event hα X init (div_pos hδ (by norm_num : (0 : ℝ) < 4))
  obtain ⟨M₂, hM₂_pos, hev_init⟩ :=
    lem_stab5_initBounds hα X Y init (div_pos hδ (by norm_num : (0 : ℝ) < 4))
  let cDet : ℝ := min c 1
  have hcDet_pos : 0 < cDet := lt_min hc zero_lt_one
  have hev_det := eventually_sum_rpow_w0_sub_bound hα.1 hγ hcDet_pos X
  let B : ℝ := M₂ + M₁ + 1
  have hB_pos : 0 < B := by positivity
  have hev_log : ∀ᶠ m : ℕ in Filter.atTop,
      (2 * (Real.log m) ^ (1 / α) / lam0) * ((k : ℝ) * B) * M₂ < (Real.log m) ^ (2 / α) := by
    let Ck : ℝ := 2 * ((k : ℝ) * B) * M₂ / lam0
    have hlog_div : Tendsto (fun m : ℕ ↦ (Real.log m) ^ (1 / α)) atTop atTop :=
      (tendsto_rpow_atTop (one_div_pos.mpr hα.1)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 2, hlog_div.eventually (eventually_gt_atTop Ck)] with
      m hm hCk
    have hlog_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hlog1_pos : 0 < (Real.log m) ^ (1 / α) := Real.rpow_pos_of_pos hlog_pos _
    have hlog2_eq : (Real.log m) ^ (2 / α) = (Real.log m) ^ (1 / α) * (Real.log m) ^ (1 / α) := by
      rw [← Real.rpow_add hlog_pos]; congr 1; ring
    rw [hlog2_eq]
    calc (2 * (Real.log m) ^ (1 / α) / lam0) * ((k : ℝ) * B) * M₂
        = Ck * (Real.log m) ^ (1 / α) := by dsimp only [Ck]; ring
      _ < (Real.log m) ^ (1 / α) * (Real.log m) ^ (1 / α) :=
          mul_lt_mul_of_pos_right hCk hlog1_pos
  have hev_m1 : ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ (-2 * γ / α) ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm)
      (div_nonpos_of_nonpos_of_nonneg (by linarith [hγ.1]) hα.1.le)
  refine ⟨lam0, hlam0_pos, ?_⟩
  filter_upwards [hev4, hev5, hev_init, hev_det, hev_log, hev_m1] with
    m ⟨G4, hGm4, hGp4, hG4⟩ ⟨G5, hGm5, hGp5, hG5⟩ ⟨Gi, hGmi, hGpi, hGi⟩ ⟨hm2, hdet⟩ hsmall hm1
  obtain ⟨hGp45, hGm45⟩ := measureReal_inter_ge_of_ge hGm4 hGm5 hGp4 hGp5
  obtain ⟨hGp, hGm⟩ := measureReal_inter_ge_of_ge hGmi hGm45 hGpi hGp45
  refine ⟨hm2, Gi ∩ (G4 ∩ G5), hGm, by linarith, fun ω ⟨hωi, hω4, hω5⟩ W hW t ht ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlog_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlog1_pos : 0 < (Real.log m) ^ (1 / α) := Real.rpow_pos_of_pos hlog_pos _
  obtain ⟨hY0, hgrad0⟩ := hGi ω hωi
  have hmin : ∀ W' : NNWeights d m, ‖W' - (init m).W0 ω‖ ≤ (Real.log m) ^ (2 / α) →
      lam0 / 2 < (posSemidef_rescaledNTK α m X W').isHermitian.minEigenvalue :=
    fun W' hW' ↦ (hG4 ω hω4 W' hW').2
  have hgrad : ∀ W' : NNWeights d m, ‖W' - (init m).W0 ω‖ ≤ (Real.log m) ^ (2 / α) →
      ∀ j : Fin k, ‖gradW α m (X j) W'‖ ≤ B * (Real.log m) ^ (-(1 / α)) := fun W' hW' j ↦ by
    have hinv_eq : (Real.log m) ^ (-(1 / α)) = ((Real.log m) ^ (1 / α))⁻¹ := by
      rw [Real.rpow_neg hlog_pos.le]
    have h0 : ‖gradW α m (X j) ((init m).W0 ω)‖ ≤ M₂ * (Real.log m) ^ (-(1 / α)) := by
      rw [hinv_eq, le_mul_inv_iff₀ hlog1_pos, mul_comm]
      exact (hgrad0 j).le
    have hw0 : ‖gradW_w0 α m (X j) W' - gradW_w0 α m (X j) ((init m).W0 ω)‖ ≤
        M₁ * (Real.log m) ^ (-(1 / α)) := by
      rw [hinv_eq, le_mul_inv_iff₀ hlog1_pos, mul_comm]
      exact (hG5 ω hω5 W' hW' j).le
    have hw : ‖gradW_w α m (X j) W' - gradW_w α m (X j) ((init m).W0 ω)‖ ≤
        1 * (Real.log m) ^ (-(1 / α)) := by
      have hsq_lt := (hdet W' ((init m).W0 ω) hW' j).trans_le
        (mul_le_mul (min_le_right c 1) hm1 (Real.rpow_nonneg hm_pos.le _) zero_le_one)
      have hlog2_eq : (Real.log m) ^ (2 / α) = ((Real.log m) ^ (1 / α)) ^ 2 := by
        rw [sq, ← Real.rpow_add hlog_pos]; congr 1; ring
      rw [hlog2_eq, ← mul_pow, show (1 : ℝ) * 1 = 1 ^ 2 by norm_num] at hsq_lt
      have hle1 := (sq_le_sq₀ (mul_nonneg hlog1_pos.le (norm_nonneg _)) zero_le_one).mp hsq_lt.le
      rw [hinv_eq, le_mul_inv_iff₀ hlog1_pos, mul_comm]
      exact hle1
    calc ‖gradW α m (X j) W'‖
        ≤ ‖gradW α m (X j) ((init m).W0 ω)‖ +
            ‖gradW_w0 α m (X j) W' - gradW_w0 α m (X j) ((init m).W0 ω)‖ +
            ‖gradW_w α m (X j) W' - gradW_w α m (X j) ((init m).W0 ω)‖ :=
          norm_gradW_le_of_parts α m (X j) W' ((init m).W0 ω)
      _ ≤ M₂ * (Real.log m) ^ (-(1 / α)) + M₁ * (Real.log m) ^ (-(1 / α)) +
            1 * (Real.log m) ^ (-(1 / α)) := add_le_add (add_le_add h0 hw0) hw
      _ = B * (Real.log m) ^ (-(1 / α)) := by dsimp only [B]; ring
  have hsmall_ω : (2 * (Real.log m) ^ (1 / α) / lam0) * ((k : ℝ) * B) *
      ‖Y - rescaledNNOutput α m X ((init m).W0 ω)‖ < (Real.log m) ^ (2 / α) := by
    have hcoeff_nn : 0 ≤ (2 * (Real.log m) ^ (1 / α) / lam0) * ((k : ℝ) * B) := by positivity
    calc (2 * (Real.log m) ^ (1 / α) / lam0) * ((k : ℝ) * B) *
          ‖Y - rescaledNNOutput α m X ((init m).W0 ω)‖
        ≤ (2 * (Real.log m) ^ (1 / α) / lam0) * ((k : ℝ) * B) * M₂ :=
          mul_le_mul_of_nonneg_left hY0.le hcoeff_nn
      _ < (Real.log m) ^ (2 / α) := hsmall
  have hlt_ball : ‖W t - (init m).W0 ω‖ < (Real.log m) ^ (2 / α) :=
    norm_sub_lt_log_rpow_of_gradFlow hm2 hW hlam0_pos hmin hgrad hsmall_ω ht
  have hdet_t : ∀ j : Fin k,
      (Real.log m) ^ (2 / α) *
        ‖gradW_w α m (X j) (W t) - gradW_w α m (X j) ((init m).W0 ω)‖ ^ 2 <
        c * (m : ℝ) ^ (-2 * γ / α) := fun j ↦
    (hdet (W t) ((init m).W0 ω) hlt_ball.le j).trans_le
      (mul_le_mul_of_nonneg_right (min_le_left c 1) (Real.rpow_nonneg hm_pos.le _))
  obtain ⟨hfrob_t, hmin_t⟩ := hG4 ω hω4 (W t) hlt_ball.le
  exact ⟨hlt_ball, hdet_t, hfrob_t, hmin_t⟩

/-- **Lemma `lem_stab6`** (`FFP_ntk.tex`, lines 1341–1451, strictly generalizing by dropping the
redundant `gradW_w` antecedent which holds automatically on the exit ball via `lem_stab3`): under
linear independence of `X` and `α ∈ (0, 2)`, for every `δ > 0`, for sufficiently large width `m`,
with probability at least `1 - δ`, every gradient-flow trajectory `W` with learning rate
`(log m) ^ (2 / α)` remains inside `‖W t - W0‖ < (log m) ^ (2 / α)` for all `t ≥ 0`. -/
theorem lem_stab6 {d k : ℕ} [NeZero k] {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (hX : LinearIndependent ℝ X)
    (Y : EuclideanSpace ℝ (Fin k))
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)}
    (init : ∀ m, AlphaStableInit (P m) α d m) {δ : ℝ} (hδ : 0 < δ) :
    let _ : ∀ m, IsProbabilityMeasure (P m) := fun m ↦ (init m).isProbabilityMeasure
    ∀ᶠ m : ℕ in Filter.atTop,
      1 - δ ≤ (P m).real {ω | ∀ W : ℝ → NNWeights d m,
        IsGradientFlowTrajectory α m ((Real.log m) ^ (2 / α)) X Y ((init m).W0 ω) W →
        ∀ t : ℝ, 0 ≤ t → ‖W t - (init m).W0 ω‖ < (Real.log m) ^ (2 / α)} := by
  intro _
  obtain ⟨_, _, hev⟩ := teo_ntk0_event hα (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
    zero_lt_one X hX Y init hδ
  refine hev.mono fun m ⟨_, G, _, hGp, hGspec⟩ ↦ ?_
  exact hGp.trans (measureReal_mono (fun ω hω W hW t ht ↦
    (hGspec ω hω W hW t ht).1) (measure_ne_top _ _))

/-- **Theorem 4 (`teo_ntk0`)** (`FFP_ntk.tex`, lines 393–409): under linear independence of `X`
(with `[NeZero k]`), for any `α ∈ (0, 2)`, `γ ∈ (0, 1)`, `c > 0`, targets `Y`, and `δ > 0`, there
exists `lam0 > 0` such that for sufficiently large width `m`, with probability at least `1 - δ`,
every gradient-flow trajectory `W` with learning rate `(log m) ^ (2 / α)` satisfies both the
`O(m ^ (-γ / α))` gradient/NTK-two stability bounds and `lam0 / 2 < minEigenvalue (rescaledNTK)`
for all `t ≥ 0`. -/
theorem teo_ntk0 {d k : ℕ} [NeZero k] {α γ c : ℝ}
    (hα : α ∈ Set.Ioo 0 2) (hγ : γ ∈ Set.Ioo 0 1) (hc : 0 < c)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (hX : LinearIndependent ℝ X)
    (Y : EuclideanSpace ℝ (Fin k))
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)}
    (init : ∀ m, AlphaStableInit (P m) α d m) {δ : ℝ} (hδ : 0 < δ) :
    let _ : ∀ m, IsProbabilityMeasure (P m) := fun m ↦ (init m).isProbabilityMeasure
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ᶠ m : ℕ in Filter.atTop,
      1 - δ ≤ (P m).real {ω | ∀ W : ℝ → NNWeights d m,
        IsGradientFlowTrajectory α m ((Real.log m) ^ (2 / α)) X Y ((init m).W0 ω) W →
        ∀ t : ℝ, 0 ≤ t →
          (∀ j : Fin k,
            (Real.log m) ^ (2 / α) *
              ‖gradW_w α m (X j) (W t) - gradW_w α m (X j) ((init m).W0 ω)‖ ^ 2 <
              c * (m : ℝ) ^ (-2 * γ / α)) ∧
          frobeniusNorm (rescaledNTKTwo α m X (W t) -
            rescaledNTKTwo α m X ((init m).W0 ω)) < lam0 * (m : ℝ) ^ (-γ / α) ∧
          lam0 / 2 < (posSemidef_rescaledNTK α m X (W t)).isHermitian.minEigenvalue} := by
  intro _
  obtain ⟨lam0, hlam0_pos, hev⟩ := teo_ntk0_event hα hγ hc X hX Y init hδ
  refine ⟨lam0, hlam0_pos, hev.mono fun m ⟨_, G, _, hGp, hGspec⟩ ↦ ?_⟩
  exact hGp.trans (measureReal_mono (fun ω hω W hW t ht ↦
    (hGspec ω hω W hW t ht).2) (measure_ne_top _ _))

/-- **Theorem 5 (`teo_ntk`)** (`FFP_ntk.tex`, lines 430–435): under linear independence of `X`
(with `[NeZero k]`), for any `α ∈ (0, 2)`, targets `Y`, and `δ > 0`, there exists `lam0 > 0` such
that for sufficiently large width `m`, with probability at least `1 - δ`, every gradient-flow
trajectory `W` starting at `W0` with learning rate `η_m = (log m) ^ (2 / α)` converges linearly to
zero training loss:
`‖Y - rescaledNNOutput α m X (W t)‖ ^ 2 ≤ exp (-lam0 * t) * ‖Y - rescaledNNOutput α m X W0‖ ^ 2`
for all `t ≥ 0`. -/
theorem teo_ntk {d k : ℕ} [NeZero k] {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (hX : LinearIndependent ℝ X)
    (Y : EuclideanSpace ℝ (Fin k))
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)}
    (init : ∀ m, AlphaStableInit (P m) α d m) {δ : ℝ} (hδ : 0 < δ) :
    let _ : ∀ m, IsProbabilityMeasure (P m) := fun m ↦ (init m).isProbabilityMeasure
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ᶠ m : ℕ in Filter.atTop,
      1 - δ ≤ (P m).real {ω | ∀ W : ℝ → NNWeights d m,
        IsGradientFlowTrajectory α m ((Real.log m) ^ (2 / α)) X Y ((init m).W0 ω) W →
        ∀ t : ℝ, 0 ≤ t →
          ‖Y - rescaledNNOutput α m X (W t)‖ ^ 2 ≤
            Real.exp (-lam0 * t) *
              ‖Y - rescaledNNOutput α m X ((init m).W0 ω)‖ ^ 2} := by
  intro _
  obtain ⟨lam0, hlam0_pos, hev⟩ := teo_ntk0_event hα (⟨by norm_num, by norm_num⟩ :
    (1 / 2 : ℝ) ∈ Set.Ioo 0 1) zero_lt_one X hX Y init hδ
  refine ⟨lam0, hlam0_pos, hev.mono fun m ⟨hm2, G, _, hGp, hGspec⟩ ↦ ?_⟩
  refine hGp.trans (measureReal_mono (fun ω hω W hW t ht ↦ ?_) (measure_ne_top _ _))
  exact hW.sq_norm_sub_rescaledNNOutput_le hm2 ht fun s hs ↦
    (hGspec ω hω W hW s hs.1).2.2.2.le

/-- **Joint non-vacuity and intended-domain witness**: for any `1 ≤ k ≤ d`, orthonormal
coordinate inputs `X = orthonormalInputs hkd` satisfy both `LinearIndependent ℝ X` and
`∀ j, ‖X j‖ = 1`, and on `canonicalInitMeasure α d m` an actual global gradient-flow trajectory
`W` exists for every `ω` and achieves linear training-loss convergence at uniform rate `lam0 > 0`
with probability at least `1 - δ` for all sufficiently large widths `m`. -/
theorem teo_ntk_orthonormal_witness {d k : ℕ} [NeZero k] (hkd : k ≤ d) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 2) (Y : EuclideanSpace ℝ (Fin k)) {δ : ℝ} (hδ : 0 < δ) :
    let X := orthonormalInputs hkd
    let _ : ∀ m, IsProbabilityMeasure (canonicalInitMeasure α d m) := fun m ↦
      isProbabilityMeasure_canonicalInitMeasure ⟨hα.1, hα.2.le⟩ d m
    LinearIndependent ℝ X ∧ (∀ j : Fin k, ‖X j‖ = 1) ∧
      ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ᶠ m : ℕ in Filter.atTop,
        1 - δ ≤ (canonicalInitMeasure α d m).real {ω | ∃ W : ℝ → NNWeights d m,
          IsGradientFlowTrajectory α m ((Real.log m) ^ (2 / α)) X Y
            ((canonicalInit ⟨hα.1, hα.2.le⟩ d m).W0 ω) W ∧
          ∀ t : ℝ, 0 ≤ t →
            ‖Y - rescaledNNOutput α m X (W t)‖ ^ 2 ≤
              Real.exp (-lam0 * t) *
                ‖Y - rescaledNNOutput α m X ((canonicalInit ⟨hα.1, hα.2.le⟩ d m).W0 ω)‖ ^ 2} := by
  intro X _
  let init : ∀ m, AlphaStableInit (canonicalInitMeasure α d m) α d m :=
    fun m ↦ canonicalInit ⟨hα.1, hα.2.le⟩ d m
  obtain ⟨lam0, hlam0_pos, hev⟩ := teo_ntk hα X (linearIndependent_orthonormalInputs hkd) Y
    init hδ
  refine ⟨linearIndependent_orthonormalInputs hkd, norm_orthonormalInputs hkd,
    lam0, hlam0_pos, hev.mono fun m hm ↦ ?_⟩
  refine hm.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  have hlog_nn : 0 ≤ (Real.log m) ^ (2 / α) := Real.rpow_nonneg (by
    rcases le_or_gt m 1 with hm1 | hm1
    · cases m with
      | zero => simp
      | succ n =>
        have : n = 0 := by omega
        subst this; simp
    · exact Real.log_nonneg (by exact_mod_cast hm1.le)) _
  obtain ⟨W, hW⟩ := exists_isGradientFlowTrajectory_orthonormal hkd α m hlog_nn Y ((init m).W0 ω)
  exact ⟨W, hW, hω W hW⟩

end Papers.arxiv_2206_08065

end
