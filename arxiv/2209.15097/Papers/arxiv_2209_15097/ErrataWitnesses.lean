module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yubo Zhuang, Xiaohui Chen, Yun Yang,
   "Likelihood Adjusted Semidefinite Programs for Clustering Heterogeneous Data",
   arXiv:2209.15097 (v1), https://arxiv.org/abs/2209.15097. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15097.ErrataCounterexamples

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Non-Vacuity Witness (`thm:main_thm`) and Counterexamples to Unrepaired Statements

Concrete joint non-vacuity witness for the main exact-recovery theorem (`thm:main_thm`) together
with compiling counterexamples on genuine `gmmSample`, `laSimMatrix`, `withinBlockSimDiff`,
`blockTargetVec`, and `IsLASDPFeasible` carriers documenting the repairs in
`Papers/arxiv-2209.15097/README.md` (`## Formalization Notes`) and sharpness of covariance
separation for *Likelihood Adjusted Semidefinite Programs for Clustering Heterogeneous Data*
(Yubo Zhuang, Xiaohui Chen, Yun Yang, `arXiv:2209.15097v1`), formalized in Lean with standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Concrete non-vacuity witness (`thm:main_thm`)**: `exists_main_thm_witness` constructs an
   explicit 2-cluster heterogeneous GMM (`p = 4000`, `n = 2000000`, `K = 2`, `Σ₀ = I_p`,
   `Σ₁ = 100000 I_p`, `β = 100000 / 100001`, `η = 1 / 2`, `δ = 1`) satisfying every hypothesis of
   `thm:main_thm` simultaneously with verified constants `C₁ = 500`, `C₂ = 1 / 20`, `C₃ = 99 / 100`,
   `C₄ = 10`, `C₅ = 100`, `C₆ = 100`, `C₇ = 28` and positive recovery probability `> 0.9998`,
   together with an explicit independent standard-Gaussian probability space
   (`exists_iIndepFun_stdGaussian`).
2. **Counterexamples for `lem:sepa2` (`MAIN.tex` lines 1203–1214, 1312–1331)**:
   `errata_lem_sepa2_vacuous_of_one_le_C` proves that `min_{k ≠ l} D_{(k, l)} ≥ C (1 + log n / p +
   p / n)` is uninhabited whenever `C ≥ 1`, and `errata_lem_sepa2_unbalanced_counterexample` (with
   concrete specialization `errata_lem_sepa2_unbalanced_concrete`) shows that without a cluster-size
   balance lower bound, a singleton cluster `|G₁| = 1` satisfies `D_{(k, l)} ≥ C (...)` for all
   `k ≠ l` while `withinBlockSimDiff < 0` deterministically everywhere.
3. **Counterexamples for `lem:sepa1` (`MAIN.tex` lines 1216–1241)**:
   `errata_lem_sepa1_diag_l_eq_l'_counterexample` shows that allowing `l' = l` with `k ≠ l` makes
   the left-hand side nonpositive while the right-hand side is strictly positive everywhere; and
   `errata_lem_sepa1_abs_value_M_gt_two_counterexample` shows that even for mutually distinct
   `k, l, l'` and with `min_{k ≠ l} D_{(k, l)} ≥ 99 / 100`, subtracting `(2 / n_l) * |[A_l 1]_j -
   [A_k 1]_j|` with an absolute value fails with probability at least `19 / 20` when `M > 2`.
4. **Sharpness of covariance separation (`errata_per_layer_isotropic_nonunique`)**:
   exhibits a feasible non-diagonal layer transfer `Ztilde` with identical objective and sum
   `liftedPartitionMatrix` when `Σ₀ = Σ₁ = I_1`, showing that isotropic covariances identify only
   the sum `∑ k, Z_k` (`prop:asdp_to_sdp`) rather than individual layers.

## Source correspondence

- `MAIN.tex`, Section 3.1 (`\label{thm:main_thm}`, lines 576–592)
  and Appendix A.5.3 (`\label{lem:sepa2}`, lines 1203–1214 and 1312–1331; `\label{lem:sepa1}`,
  lines 1216–1241).
-/

public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2209_15097

/-! ### 1. Shared Scalar-Covariance and Gaussian Space Helpers -/

section ScalarCovarianceHelpers

private lemma klDivEigRatio_smul_one_ge_99_div_100 {p : ℕ} (hp : 0 < p) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hratio : 1000 ≤ b / a ∨ 1000 ≤ a / b) :
    (99 / 100 : ℝ) ≤ klDivEigRatio (a • (1 : Matrix (Fin p) (Fin p) ℝ)) (b • 1) := by
  have hlog1000_ge : 6 ≤ Real.log 1000 := by
    have h1000 : Real.log (1000 : ℝ) = 3 * (Real.log 2 + Real.log 5) := by
      rw [show (1000 : ℝ) = (10 : ℝ) ^ 3 by norm_num, Real.log_pow, Real.log_ten_eq]
      push_cast; ring
    rw [h1000]; linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  rcases hratio with hge | hge
  · have hne : b ≠ a := fun h ↦ by subst h; rw [div_self ha.ne'] at hge; norm_num at hge
    set r : ℝ := b / a
    have hr_gt1 : 1 < r := by linarith
    have hr_pos : 0 < r := by linarith
    rw [klDivEigRatio_smul_one_eq hp ha hb hne]
    change (99 / 100 : ℝ) ≤ ((r - 1) - Real.log r) / |r - 1|
    rw [abs_of_pos (sub_pos.mpr hr_gt1), le_div_iff₀ (sub_pos.mpr hr_gt1)]
    have hlog1000_le : Real.log 1000 ≤ 7 := by
      have h1000 : Real.log (1000 : ℝ) = 3 * (Real.log 2 + Real.log 5) := by
        rw [show (1000 : ℝ) = (10 : ℝ) ^ 3 by norm_num, Real.log_pow, Real.log_ten_eq]
        push_cast; ring
      rw [h1000]; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
    have hlog_le : Real.log r ≤ 7 + (r - 1000) / 1000 := by
      have h1 : Real.log (r / 1000) ≤ r / 1000 - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hr_pos (by norm_num))
      have h2 : Real.log r = Real.log (r / 1000) + Real.log 1000 := by
        rw [Real.log_div hr_pos.ne' (by norm_num)]; ring
      linarith
    linarith
  · have hne : b ≠ a := fun h ↦ by subst h; rw [div_self ha.ne'] at hge; norm_num at hge
    set r : ℝ := a / b
    have hr_gt1 : 1 < r := by linarith
    have hr_pos : 0 < r := by linarith
    have hba : b / a = r⁻¹ := (inv_div a b).symm
    rw [klDivEigRatio_smul_one_eq hp ha hb hne, hba,
      abs_of_neg (sub_neg.mpr (inv_lt_one_of_one_lt₀ hr_gt1)), Real.log_inv, sub_neg_eq_add,
      neg_sub, le_div_iff₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ hr_gt1))]
    have hlog_ge : 6 ≤ Real.log r :=
      hlog1000_ge.trans (Real.log_le_log (by norm_num) hge)
    have hinv_pos : 0 < r⁻¹ := inv_pos.mpr hr_pos
    have hinv_lt1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr_gt1
    linarith

private lemma laSimMatrix_smul_one_one_dim {n : ℕ} {c : ℝ} (hc : 0 < c)
    (sc : Fin n → ℝ) (i j : Fin n) :
    laSimMatrix (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun t ↦ sc t • EuclideanSpace.single 0 (1 : ℝ)) i j =
      -Real.log c - (1 / 2 : ℝ) * (c⁻¹ * (sc i - sc j) ^ 2) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hlin : (c⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin e₀ = c⁻¹ • e₀ := by
    ext r; simp [e₀]
  have hm : ∀ u v : ℝ, mahalanobisInner (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹
      (u • e₀) (v • e₀) = c⁻¹ * (u * v) := fun u v ↦ by
    rw [smul_one_inv_ec hc.ne', mahalanobisInner_apply, map_smul, hlin, smul_smul,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      show ‖e₀‖ = 1 by simp [e₀, PiLp.norm_single]]
    ring
  have hdet : (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = c := by simp
  rw [laSimMatrix_apply, hdet, hm (sc i) (sc i), hm (sc j) (sc j), hm (sc i) (sc j)]
  ring

private lemma minClusterSize_eq_of_card_eq {n K m₀ : ℕ} (hK : 0 < K) {z : Fin n → Fin K}
    (hcard : ∀ k : Fin K, (clusterFiber z k).card = m₀) :
    minClusterSize z = (m₀ : ℝ) := by
  rw [minClusterSize_def, dite_eq_left hK]
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun k _ ↦ by rw [hcard k])
  have hle := Finset.inf'_le (fun k : Fin K ↦ ((clusterFiber z k).card : ℝ))
    (Finset.mem_univ ⟨0, hK⟩)
  rwa [hcard ⟨0, hK⟩] at hle

private lemma measureReal_abs_coord_stdGaussian_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : Ω → EuclideanSpace ℝ (Fin 1)}
    (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ (Fin 1))) P) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | √(2 * s) < |(g ω) 0|} ≤ 2 * Real.exp (-s) := by
  let θ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hθ_norm : ‖θ‖ = 1 := by simp [θ, PiLp.norm_single]
  have hinner : ∀ ω, ⟪θ, g ω⟫ = (g ω) 0 := fun ω ↦ by
    simp [θ, EuclideanSpace.inner_single_left]
  have hsub : HasSubgaussianMGF (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪θ, x⟫) (‖θ‖₊ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
    rw [← multivariateGaussian_zero_one]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · change t ∈ integrableExpSet (fun x ↦ ⟪θ, x⟫) (multivariateGaussian 0 1)
      rw [integrableExpSet_inner_multivariateGaussian]; trivial
    · rw [mgf_inner_multivariateGaussian 0 θ (Matrix.PosDef.one).posSemidef t,
        inner_zero_right, mul_zero, zero_add, Matrix.toLpLin_one, LinearMap.id_apply,
        real_inner_self_eq_norm_sq]
      push_cast; ring_nf; exact le_rfl
  have hsg : HasTwoSidedSubGammaMGF (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪θ, x⟫) (‖θ‖₊ ^ 2) 0
      (P.map g) := hg.map_eq.symm ▸ hsub.hasTwoSidedSubGammaMGF
  have hq := (hsg.of_map hg.aemeasurable).measureReal_abs_gt_quantile_le hs
  simpa only [Function.comp_def, NNReal.coe_pow, coe_nnNorm, hθ_norm, one_pow, mul_one,
    NNReal.coe_zero, zero_mul, add_zero, hinner] using hq

private lemma measureReal_eq_zero_of_forall_not {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {q : Ω → Prop} (h : ∀ ω, ¬ q ω) :
    P.real {ω | q ω} = 0 := by
  have hempty : {ω | q ω} = ∅ := Set.eq_empty_iff_forall_notMem.mpr h
  rw [hempty, measureReal_empty]

/-- Canonical independent standard Gaussian family on the product probability space
`(Fin n → EuclideanSpace ℝ (Fin p))`. -/
theorem exists_iIndepFun_stdGaussian (p n : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)),
      iIndepFun Z P ∧ ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P := by
  let μ : Measure (EuclideanSpace ℝ (Fin p)) := stdGaussian (EuclideanSpace ℝ (Fin p))
  let P : Measure (Fin n → EuclideanSpace ℝ (Fin p)) := Measure.pi fun _ ↦ μ
  let Z : Fin n → (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p) :=
    fun i ω ↦ ω i
  refine ⟨Fin n → EuclideanSpace ℝ (Fin p), inferInstance, P, Z, ?_, fun i ↦ ?_⟩
  · exact iIndepFun_pi (fun i ↦ measurable_id.aemeasurable)
  · exact (measurePreserving_eval (fun _ : Fin n ↦ μ) i).hasLaw

end ScalarCovarianceHelpers

/-! ### 2. Concrete Non-Vacuity Witness (`thm:main_thm`) -/

section MainTheoremWitness

/-- **Concrete joint non-vacuity witness (`thm:main_thm`)**: an explicit 2-cluster
heterogeneous Gaussian mixture (`p = 4000`, `n = 2000000`, `K = 2`, `Σ₀ = I_p`,
`Σ₁ = 100000 • I_p`, `β = 100000 / 100001`, `η = 1 / 2`, `δ = 1`) simultaneously satisfying all
`thm:main_thm` hypotheses with constants `C₁ = 500`, `C₂ = 1 / 20`, `C₃ = 99 / 100`, `C₄ = 10`,
`C₅ = 100`, `C₆ = 100`, `C₇ = 28`, strictly positive separation `0 < centroidSepSq μ Sigma`, and
positive recovery probability bound `0 < 1 - 28 K^3 n^{-δ}`. -/
theorem exists_main_thm_witness :
    ∃ (p n K : ℕ) (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
      (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) (delta beta eta : ℝ),
      0 < p ∧ 2 ≤ n ∧ 2 ≤ K ∧ (∀ k, (Sigma k).PosDef) ∧
      (∀ k, (clusterFiber z k).Nonempty) ∧
      0 < delta ∧ delta ≤ 1 ∧ 0 < beta ∧ beta < 1 ∧ 0 < eta ∧ eta < 1 ∧
      1 < covRatioOpNorm Sigma ∧
      max ((1 - beta) ^ 2 / beta ^ 2)
          ((1 - beta) * (1 - eta) * (K : ℝ) ^ 2 /
            (beta ^ 2 * max ((covRatioOpNorm Sigma - 1) ^ 2) 1)) *
          (500 * (n : ℝ) / minHarmonicClusterSize z) ≤ Real.log n ∧
      delta ≤ (beta ^ 2 / (1 - beta) ^ 2) *
          ((1 / 20 : ℝ) * (covRatioOpNorm Sigma) ^ ((1 : ℝ) / 2) / K) ∧
      4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z ∧
      (snrThresholdE1 p n delta beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) (minClusterSize z) 10 +
        snrThresholdE2 p n K beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) 100 100) * Real.log n ≤ centroidSepSq μ Sigma ∧
      (∀ k l : Fin K, k ≠ l →
        (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤
          klDivEigRatio (Sigma k) (Sigma l)) ∧
      0 < centroidSepSq μ Sigma ∧
      0 < 1 - 28 * (K : ℝ) ^ 3 * (n : ℝ) ^ (-delta) := by
  let p : ℕ := 4000
  let n : ℕ := 2000000
  let z : Fin n → Fin 2 := fun i ↦ if i.1 < 1000000 then 0 else 1
  let L : ℝ := 100000
  let beta : ℝ := 100000 / 100001
  let eta : ℝ := 1 / 2
  let delta : ℝ := 1
  let E₁ : ℝ := snrThresholdE1 p n delta beta eta L 1000000 1000000 10
  let E₂ : ℝ := snrThresholdE2 p n 2 beta eta L 1000000 100 100
  let T : ℝ := (E₁ + E₂) * Real.log (n : ℝ)
  let d : ℝ := √(L * (T + 1))
  let e₀ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, by norm_num⟩ 1
  let μ : Fin 2 → EuclideanSpace ℝ (Fin p) := fun k ↦ if k.1 = 0 then 0 else d • e₀
  let Sigma : Fin 2 → Matrix (Fin p) (Fin p) ℝ := fun k ↦ if k.1 = 0 then 1 else L • 1
  have hp : 0 < p := by norm_num
  have hK : (2 : ℕ) ≤ 2 := le_rfl
  have hL_pos : 0 < L := by norm_num
  have hSigma : ∀ k : Fin 2, (Sigma k).PosDef := fun k ↦ by
    fin_cases k
    · simpa [Sigma] using (Matrix.PosDef.one : (1 : Matrix (Fin p) (Fin p) ℝ).PosDef)
    · simpa [Sigma] using smul_one_posDef_ec hL_pos
  have hcard : ∀ k : Fin 2, (clusterFiber z k).card = 1000000 := fun k ↦ by
    fin_cases k
    · exact card_clusterFiber_fin_range_eq z 0 0 1000000 (by norm_num) fun i ↦ by simp [z]
    · exact card_clusterFiber_fin_range_eq z 1 1000000 1000000 (by norm_num) fun i ↦ by
        simp only [z]; split_ifs <;> simp <;> omega
  have hne : ∀ k : Fin 2, (clusterFiber z k).Nonempty := fun k ↦
    Finset.card_pos.mp (by rw [hcard k]; norm_num)
  have hnMin : minClusterSize z = 1000000 := minClusterSize_eq_of_card_eq (by norm_num) hcard
  have hm : minHarmonicClusterSize z = 1000000 :=
    minHarmonicClusterSize_eq_of_const_card hK hcard
  have hM : covRatioOpNorm Sigma = L := covRatioOpNorm_two_scale_eq hp hK (by norm_num)
  have hlog_n_eq : Real.log (n : ℝ) = 7 * Real.log 2 + 6 * Real.log 5 := by
    rw [show (n : ℝ) = 2 * (10 : ℝ) ^ 6 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_ten_eq]
    ring
  have hlog_n_ge : 14 ≤ Real.log (n : ℝ) := by
    rw [hlog_n_eq]; linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hlog_n_le : Real.log (n : ℝ) ≤ 15 := by
    rw [hlog_n_eq]; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hlog_n_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog_L_eq : Real.log L = 5 * (Real.log 2 + Real.log 5) := by
    rw [show L = (10 : ℝ) ^ 5 by norm_num, Real.log_pow, Real.log_ten_eq]; push_cast; ring
  have hlog_L_ge : 11 ≤ Real.log L := by
    rw [hlog_L_eq]; linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hlog_L_le : Real.log L ≤ 12 := by
    rw [hlog_L_eq]; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hlog_p_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by norm_num)
  have hE1_nn : 0 ≤ E₁ := by dsimp only [E₁]; rw [snrThresholdE1_def]; positivity
  have hE2_nn : 0 ≤ E₂ := by
    dsimp only [E₂]; rw [snrThresholdE2_def]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity)
      (le_min (by positivity) (by positivity)))
  have hT_nn : 0 ≤ T := mul_nonneg (add_nonneg hE1_nn hE2_nn) hlog_n_pos.le
  have hDelta : centroidSepSq μ Sigma = T + 1 :=
    centroidSepSq_two_scale_eq hp (by norm_num [L]) (by positivity)
  have hH1 : max ((1 - beta) ^ 2 / beta ^ 2)
      ((1 - beta) * (1 - eta) * (2 : ℝ) ^ 2 /
        (beta ^ 2 * max ((covRatioOpNorm Sigma - 1) ^ 2) 1)) *
      (500 * (n : ℝ) / minHarmonicClusterSize z) ≤ Real.log n := by
    rw [hM, hm]
    exact (by norm_num [beta, eta, L, n] : _ ≤ (14 : ℝ)).trans hlog_n_ge
  have hH2 : delta ≤ (beta ^ 2 / (1 - beta) ^ 2) *
      ((1 / 20 : ℝ) * (covRatioOpNorm Sigma) ^ ((1 : ℝ) / 2) / 2) := by
    rw [hM, ← Real.sqrt_eq_rpow]
    have hrt : (1 : ℝ) ≤ √L := Real.one_le_sqrt.mpr (by norm_num [L])
    exact (by norm_num [delta, beta] :
      delta ≤ (beta ^ 2 / (1 - beta) ^ 2) * ((1 / 20 : ℝ) * 1 / 2)).trans (by gcongr)
  have hH5 : ∀ k l : Fin 2, k ≠ l →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤
        klDivEigRatio (Sigma k) (Sigma l) := by
    have hrhs : (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ 996 / 1000 := by
      have h1 : Real.log n / p ≤ 15 / 4000 := by
        rw [show (p : ℝ) = 4000 by norm_num [p]]
        exact div_le_div_of_nonneg_right hlog_n_le (by norm_num)
      nlinarith [show (p : ℝ) = 4000 by norm_num [p], show (n : ℝ) = 2000000 by norm_num [n]]
    intro k l hkl
    fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one]
    · exact absurd rfl hkl
    · have heq := klDivEigRatio_smul_one_eq (p := p) hp zero_lt_one hL_pos (by norm_num [L])
      rw [one_smul, div_one, abs_of_pos (by norm_num [L] : (0 : ℝ) < L - 1)] at heq
      rw [show Sigma 0 = 1 from rfl, show Sigma 1 = L • 1 from rfl, heq]
      exact hrhs.trans ((le_div_iff₀ (by norm_num [L])).mpr (by norm_num [L]; linarith))
    · have heq := klDivEigRatio_smul_one_eq (p := p) hp hL_pos zero_lt_one (by norm_num [L])
      rw [one_smul, one_div, Real.log_inv, sub_neg_eq_add,
        abs_of_neg (by norm_num [L] : L⁻¹ - 1 < 0)] at heq
      rw [show Sigma 1 = L • 1 from rfl, show Sigma 0 = 1 from rfl, heq]
      exact hrhs.trans ((le_div_iff₀ (by norm_num [L])).mpr (by norm_num [L]; linarith))
    · exact absurd rfl hkl
  refine ⟨p, n, 2, z, μ, Sigma, delta, beta, eta, hp, by norm_num [n], hK, hSigma, hne,
    by norm_num [delta], by norm_num [delta], by norm_num [beta], by norm_num [beta],
    by norm_num [eta], by norm_num [eta], by rw [hM]; norm_num [L], hH1, hH2,
    by rw [hm]; norm_num [delta], ?_, hH5, by rw [hDelta]; linarith, ?_⟩
  · rw [hM, hm, hnMin, hDelta]; dsimp only [T, E₁, E₂]; linarith
  · rw [show (delta : ℝ) = 1 by rfl, Real.rpow_neg_one]; norm_num [n]

end MainTheoremWitness

/-! ### 3. Counterexamples for `lem:sepa2` (`MAIN.tex` lines 1203–1214, 1312–1331) -/

section LemmaSepa2Counterexamples

/-- **Vacuity of `lem:sepa2` for `C ≥ 1`**: for every `p ≥ 1`, `n ≥ 2`, `K ≥ 2`, `C ≥ 1`, and
any family of positive-definite covariances `Sigma`, the hypothesis
`min_{k ≠ l} D_{(k, l)} ≥ C (1 + log n / p + p / n)` of `lem:sepa2` (`MAIN.tex` line 1208) is
uninhabited because `min (D_{(0, 1)}, D_{(1, 0)}) ≤ 1 < C (1 + log n / p + p / n)`. -/
theorem errata_lem_sepa2_vacuous_of_one_le_C {p n K : ℕ} (hp : 0 < p) (hn : 2 ≤ n)
    (hK : 2 ≤ K) {C : ℝ} (hC : 1 ≤ C)
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ k : Fin K, (Sigma k).PosDef) :
    ∃ k l : Fin K, k ≠ l ∧
      klDivEigRatio (Sigma k) (Sigma l) < C * (1 + Real.log n / p + (p : ℝ) / n) := by
  let k₀ : Fin K := ⟨0, by omega⟩
  let l₀ : Fin K := ⟨1, by omega⟩
  have hkl : k₀ ≠ l₀ := by simp [k₀, l₀, Fin.ext_iff]
  have hmin : min (klDivEigRatio (Sigma k₀) (Sigma l₀))
      (klDivEigRatio (Sigma l₀) (Sigma k₀)) ≤ 1 :=
    min_klDivEigRatio_le_one (hSigma k₀) (hSigma l₀)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hgt : 1 < C * (1 + Real.log n / p + (p : ℝ) / n) := by
    have h1 : 1 < 1 + Real.log n / p + (p : ℝ) / n := by
      linarith [div_pos hlog_pos hp_pos, div_pos hp_pos hn_pos]
    nlinarith
  have hlt : min (klDivEigRatio (Sigma k₀) (Sigma l₀))
      (klDivEigRatio (Sigma l₀) (Sigma k₀)) < C * (1 + Real.log n / p + (p : ℝ) / n) :=
    lt_of_le_of_lt hmin hgt
  rcases min_lt_iff.mp hlt with h01 | h10
  · exact ⟨k₀, l₀, hkl, h01⟩
  · exact ⟨l₀, k₀, hkl.symm, h10⟩

/-- **Singleton-cluster counterexample for `lem:sepa2`**: for any `p ≥ 1`, `n ≥ 2`, and `C > 0`
with `C (1 + log n / p + p / n) < 1` and `4 C < n` (and on any probability space `(Ω, P)` with
any latent vectors `Z`), placing one sample in cluster `1` and `n - 1` samples in cluster `0`
with `Sigma = ![1, L • 1]` satisfies `∀ k ≠ l, C (1 + log n / p + p / n) ≤ D_{(k, l)}` while
`withinBlockSimDiff < 0` deterministically everywhere on `Ω`, giving probability `0 < 1 - 4 C / n`.
-/
theorem errata_lem_sepa2_unbalanced_counterexample {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p n : ℕ} (hp : 0 < p) (hn : 2 ≤ n) {C : ℝ}
    (hC_pos : 0 < C) (hθ : C * (1 + Real.log n / p + (p : ℝ) / n) < 1) (hnC : 4 * C < n)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) :
    ∃ (z : Fin n → Fin 2) (μ : Fin 2 → EuclideanSpace ℝ (Fin p))
      (Sigma : Fin 2 → Matrix (Fin p) (Fin p) ℝ),
      (∀ k, (clusterFiber z k).Nonempty) ∧
      (∀ k, (Sigma k).PosDef) ∧
      (∀ k l : Fin 2, k ≠ l →
        C * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l)) ∧
      (∀ ω : Ω, ¬ (∀ k l : Fin 2, k ≠ l → ∀ j ∈ clusterFiber z l,
        0 ≤ withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k l j)) ∧
      P.real {ω | ∀ k l : Fin 2, k ≠ l → ∀ j ∈ clusterFiber z l,
        0 ≤ withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k l j} = 0 ∧
      P.real {ω | ∀ k l : Fin 2, k ≠ l → ∀ j ∈ clusterFiber z l,
        0 ≤ withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k l j} <
          1 - C * (2 : ℝ) ^ 2 / n := by
  let θ : ℝ := C * (1 + Real.log n / p + (p : ℝ) / n)
  have hθ_pos : 0 < θ := mul_pos hC_pos (by positivity)
  let s : ℝ := max 3 (2 / (1 - θ) + 1)
  let L : ℝ := s ^ 2
  have hs3 : 3 ≤ s := le_max_left _ _
  have hs_pos : 0 < s := by linarith
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ
  have hs_bound : 2 / (1 - θ) < s := lt_of_lt_of_le (by linarith [hθ_pos]) (le_max_right _ _)
  have hL_ge9 : 9 ≤ L := by dsimp [L]; nlinarith
  have hL_gt1 : 1 < L := by linarith
  have hL_pos : 0 < L := by linarith
  have hlogL_gt2 : 2 < Real.log L := by
    have hexp2 : Real.exp 2 < L := by
      have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have h3 : Real.exp 1 ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
      linarith
    exact (Real.lt_log_iff_exp_lt hL_pos).mpr hexp2
  have hlogL_le : Real.log L ≤ 2 * (s - 1) := by
    have hlog_rt : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs_pos
    have hlog_eq : Real.log L = 2 * Real.log s := by
      rw [show L = s ^ 2 by rfl, Real.log_pow]; ring
    linarith
  let z : Fin n → Fin 2 := fun i ↦ if i.1 = 0 then 1 else 0
  let μ : Fin 2 → EuclideanSpace ℝ (Fin p) := 0
  let Sigma : Fin 2 → Matrix (Fin p) (Fin p) ℝ := fun k ↦ if k.1 = 0 then 1 else L • 1
  let j₀ : Fin n := ⟨0, by omega⟩
  have hj₀_mem : j₀ ∈ clusterFiber z 1 := by simp [z, j₀]
  have hclus1 : clusterFiber z 1 = {j₀} := by
    ext i; simp only [mem_clusterFiber_iff, Finset.mem_singleton, z, j₀]
    split_ifs with h
    · exact ⟨fun _ ↦ Fin.ext h, fun _ ↦ rfl⟩
    · exact ⟨fun h01 ↦ absurd h01 (by decide), fun hij ↦ absurd (congrArg Fin.val hij) h⟩
  have hne : ∀ k : Fin 2, (clusterFiber z k).Nonempty := fun k ↦ by
    fin_cases k
    · exact ⟨⟨1, by omega⟩, by simp [z]⟩
    · exact ⟨j₀, hj₀_mem⟩
  have hSigma : ∀ k : Fin 2, (Sigma k).PosDef := fun k ↦ by
    fin_cases k
    · simpa [Sigma] using (Matrix.PosDef.one : (1 : Matrix (Fin p) (Fin p) ℝ).PosDef)
    · simpa [Sigma] using smul_one_posDef_ec hL_pos
  have hsep : ∀ k l : Fin 2, k ≠ l → θ ≤ klDivEigRatio (Sigma k) (Sigma l) := fun k l hkl ↦ by
    fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one]
    · exact absurd rfl hkl
    · have hkl01 : klDivEigRatio (Sigma 0) (Sigma 1) = (L - 1 - Real.log L) / (L - 1) := by
        have heq := klDivEigRatio_smul_one_eq (p := p) hp zero_lt_one hL_pos hL_gt1.ne'
        rw [one_smul, div_one, abs_of_pos (sub_pos.mpr hL_gt1)] at heq
        simpa [Sigma] using heq
      rw [hkl01]
      have hdiv : Real.log L / (L - 1) ≤ 1 - θ := by
        have hL1 : L - 1 = (s - 1) * (s + 1) := by dsimp [L]; ring
        have hs1_pos : 0 < s - 1 := by linarith
        have hsp_pos : 0 < s + 1 := by linarith
        have h1 : Real.log L / (L - 1) ≤ (2 * (s - 1)) / ((s - 1) * (s + 1)) := by
          rw [hL1]; exact div_le_div_of_nonneg_right hlogL_le (mul_nonneg hs1_pos.le hsp_pos.le)
        have h2 : (2 * (s - 1)) / ((s - 1) * (s + 1)) = 2 / (s + 1) := by
          field_simp [hs1_pos.ne']
        have h3 : 2 / (s + 1) ≤ 1 - θ := by
          rw [div_le_iff₀ hsp_pos]
          have hmul := (div_lt_iff₀ h1θ_pos).mp hs_bound
          nlinarith
        linarith
      rw [show (L - 1 - Real.log L) / (L - 1) = 1 - Real.log L / (L - 1) by
        field_simp [(sub_pos.mpr hL_gt1).ne']]
      linarith
    · have hkl10 : klDivEigRatio (Sigma 1) (Sigma 0) =
          (L⁻¹ - 1 + Real.log L) / (1 - L⁻¹) := by
        have heq := klDivEigRatio_smul_one_eq (p := p) hp hL_pos zero_lt_one hL_gt1.ne
        rw [one_smul, one_div, Real.log_inv, sub_neg_eq_add,
          abs_of_neg (sub_neg.mpr (inv_lt_one_of_one_lt₀ hL_gt1))] at heq
        simpa [Sigma] using heq
      rw [hkl10]
      have hden_pos : 0 < 1 - L⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hL_gt1)
      have hge1 : 1 ≤ (L⁻¹ - 1 + Real.log L) / (1 - L⁻¹) := by
        rw [le_div_iff₀ hden_pos]; linarith [inv_pos.mpr hL_pos]
      exact hθ.le.trans hge1
    · exact absurd rfl hkl
  have hneg : ∀ ω : Ω,
      withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) 0 1 j₀ < 0 := fun ω ↦ by
    set X := gmmSample z μ Sigma Z ω
    rw [withinBlockSimDiff_apply, hclus1, Finset.sum_singleton, Finset.sum_singleton,
      laSimMatrix_apply, laSimMatrix_apply]
    have hsimp : -Real.log (Sigma 1).det -
          (1 / 2 : ℝ) * (mahalanobisInner (Sigma 1)⁻¹ (X j₀) (X j₀) +
            mahalanobisInner (Sigma 1)⁻¹ (X j₀) (X j₀)) +
          mahalanobisInner (Sigma 1)⁻¹ (X j₀) (X j₀) -
        (-Real.log (Sigma 0).det -
          (1 / 2 : ℝ) * (mahalanobisInner (Sigma 0)⁻¹ (X j₀) (X j₀) +
            mahalanobisInner (Sigma 0)⁻¹ (X j₀) (X j₀)) +
          mahalanobisInner (Sigma 0)⁻¹ (X j₀) (X j₀)) =
        Real.log (Sigma 0).det - Real.log (Sigma 1).det := by ring
    have hdet0 : (Sigma 0).det = 1 := by simp [Sigma]
    have hdet1 : (Sigma 1).det = L ^ p := by simp [Sigma]
    rw [hsimp, hdet0, hdet1, Real.log_one, Real.log_pow, zero_sub]
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    nlinarith
  have hfail : ∀ ω : Ω, ¬ (∀ k l : Fin 2, k ≠ l → ∀ j ∈ clusterFiber z l,
      0 ≤ withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k l j) := fun ω h ↦
    not_le_of_gt (hneg ω) (h 0 1 (by decide) j₀ hj₀_mem)
  have hp_meas : P.real {ω | ∀ k l : Fin 2, k ≠ l → ∀ j ∈ clusterFiber z l,
      0 ≤ withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k l j} = 0 :=
    measureReal_eq_zero_of_forall_not P hfail
  have hrhs_pos : 0 < 1 - C * (2 : ℝ) ^ 2 / n := by
    rw [sub_pos, div_lt_one (by exact_mod_cast (by omega : 0 < n))]; linarith
  exact ⟨z, μ, Sigma, hne, hSigma, hsep, hfail, hp_meas, hp_meas.trans_lt hrhs_pos⟩

/-- Concrete inhabited specialization of `errata_lem_sepa2_unbalanced_counterexample` at
`p = 100`, `n = 10000`, `K = 2`, `C = 1 / 2` with an independent standard Gaussian sample. -/
theorem errata_lem_sepa2_unbalanced_concrete :
    ∃ (p n K : ℕ) (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
      (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) (C : ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)),
      0 < p ∧ 2 ≤ n ∧ 2 ≤ K ∧ 0 < C ∧
      (∀ k, (clusterFiber z k).Nonempty) ∧ (∀ k, (Sigma k).PosDef) ∧
      (∀ k l : Fin K, k ≠ l →
        C * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l)) ∧
      iIndepFun Z P ∧ (∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P) ∧
      P.real {ω | ∀ k l : Fin K, k ≠ l → ∀ j ∈ clusterFiber z l,
        0 ≤ withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k l j} = 0 ∧
      P.real {ω | ∀ k l : Fin K, k ≠ l → ∀ j ∈ clusterFiber z l,
        0 ≤ withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k l j} <
          1 - C * (K : ℝ) ^ 2 / n := by
  obtain ⟨Ω, mΩ, P, Z, hindep, hZ⟩ := exists_iIndepFun_stdGaussian 100 10000
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hlog_eq : Real.log (10000 : ℝ) = 4 * (Real.log 2 + Real.log 5) := by
    rw [show (10000 : ℝ) = (10 : ℝ) ^ 4 by norm_num, Real.log_pow, Real.log_ten_eq]
    push_cast; ring
  have hlog_le : Real.log (10000 : ℝ) ≤ 10 := by
    rw [hlog_eq]; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hθ : (1 / 2 : ℝ) * (1 + Real.log (10000 : ℕ) / (100 : ℕ) + (100 : ℝ) / (10000 : ℕ)) < 1 :=
    by norm_num; linarith
  obtain ⟨z, μ, Sigma, hne, hSigma, hsep, _, hp0, hp_lt⟩ :=
    errata_lem_sepa2_unbalanced_counterexample (P := P) (p := 100) (n := 10000) (C := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) hθ (by norm_num) Z
  exact ⟨100, 10000, 2, z, μ, Sigma, 1 / 2, Ω, mΩ, P, Z, by norm_num, by norm_num, by norm_num,
    by norm_num, hne, hSigma, hsep, hindep, hZ, hp0, hp_lt⟩

end LemmaSepa2Counterexamples

/-! ### 4. Counterexamples for `lem:sepa1` (`MAIN.tex` lines 1216–1241) -/

section LemmaSepa1Counterexamples

/-- **Diagonal-pair `l' = l` counterexample for `lem:sepa1`**: even when `0 < δ ≤ 1`,
`0 < β, η < 1`, `4 (1 + δ)^2 / δ^2 ≤ m`, `min_{k ≠ l} D_{(k, l)} ≥ 99 / 100`, and BOTH
separation displays of `lem:sepa1` (`MAIN.tex` lines 1220–1227) hold, quantifying over
`(k, l, l') ≠ (k, k, k)` allows `l' = l` with `k ≠ l`, for which the `lem:sepa1` left-hand side
is `≤ 0` while the right-hand side is strictly positive (`> 1900`) everywhere on `Ω`. -/
theorem errata_lem_sepa1_diag_l_eq_l'_counterexample {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (Z : Fin 200 → Ω → EuclideanSpace ℝ (Fin 100000)) :
    ∃ (z : Fin 200 → Fin 2) (μ : Fin 2 → EuclideanSpace ℝ (Fin 100000))
      (Sigma : Fin 2 → Matrix (Fin 100000) (Fin 100000) ℝ) (delta beta eta : ℝ),
      (∀ k, (Sigma k).PosDef) ∧
      0 < delta ∧ delta ≤ 1 ∧ 0 < beta ∧ beta < 1 ∧ 0 < eta ∧ eta < 1 ∧
      4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z ∧
      (∀ k l : Fin 2, k ≠ l → (99 / 100 : ℝ) ≤ klDivEigRatio (Sigma k) (Sigma l)) ∧
      4 * (1 + delta) * (covRatioOpNorm Sigma) ^ 2 / ((1 - beta) ^ 2 * eta ^ 2) *
          ((covRatioOpNorm Sigma) ^ ((3 : ℝ) / 2) +
            √((covRatioOpNorm Sigma) ^ 3 +
              ((1 - beta) ^ 2 * covRatioOpNorm Sigma / (1 + delta)) *
                (((100000 : ℝ) + 2 * √((100000 : ℝ) * Real.log ((200 : ℝ) * 2)) +
                  4 * Real.log ((200 : ℝ) * 2)) /
                  (minHarmonicClusterSize z * Real.log 200)))) * Real.log 200 ≤
          centroidSepSq μ Sigma ∧
      (covRatioOpNorm Sigma) ^ 2 * (covRatioOpNorm Sigma - 1) ^ 2 /
          ((1 - beta) ^ 2 * (1 - eta) ^ 2) *
          (1 + 2 * (1 - beta) * (1 - eta) / covRatioOpNorm Sigma *
            (3 * Real.log (covRatioOpNorm Sigma) +
              4 * covRatioOpNorm Sigma * (covRatioOpNorm Sigma - 1) *
                ((100000 : ℝ) + 2 * √((100000 : ℝ) * Real.log ((200 : ℝ) * 2)) +
                  4 * Real.log ((200 : ℝ) * 2)))) ≤ centroidSepSq μ Sigma ∧
      (∀ (ω : Ω),
        let X : Fin 200 → EuclideanSpace ℝ (Fin 100000) := gmmSample z μ Sigma Z ω
        ¬ (∀ k l' l : Fin 2, (k, l, l') ≠ (k, k, k) → ∀ j ∈ clusterFiber z l',
          (‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin
              (sampleMean (clusterFiber z) X l - X j)‖ ^ 2 + Real.log (Sigma l).det) -
          (‖(CFC.sqrt (Sigma l'))⁻¹.toEuclideanLin
              (sampleMean (clusterFiber z) X l' - X j)‖ ^ 2 + Real.log (Sigma l').det) -
          (2 / ((clusterFiber z l).card : ℝ)) *
            |withinBlockSimDiff z Sigma X k l j| ≥
          (beta / covRatioOpNorm Sigma) *
              ‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 +
            (((clusterFiber z l).card : ℝ)⁻¹ + ((clusterFiber z l').card : ℝ)⁻¹) *
              (100000 : ℝ) -
            centerSepResidual z μ Sigma l' l)) ∧
      P.real {ω |
        let X : Fin 200 → EuclideanSpace ℝ (Fin 100000) := gmmSample z μ Sigma Z ω
        ∀ k l' l : Fin 2, (k, l, l') ≠ (k, k, k) → ∀ j ∈ clusterFiber z l',
          (‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin
              (sampleMean (clusterFiber z) X l - X j)‖ ^ 2 + Real.log (Sigma l).det) -
          (‖(CFC.sqrt (Sigma l'))⁻¹.toEuclideanLin
              (sampleMean (clusterFiber z) X l' - X j)‖ ^ 2 + Real.log (Sigma l').det) -
          (2 / ((clusterFiber z l).card : ℝ)) *
            |withinBlockSimDiff z Sigma X k l j| ≥
          (beta / covRatioOpNorm Sigma) *
              ‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 +
            (((clusterFiber z l).card : ℝ)⁻¹ + ((clusterFiber z l').card : ℝ)⁻¹) *
              (100000 : ℝ) -
            centerSepResidual z μ Sigma l' l} = 0 := by
  let p : ℕ := 100000
  let n : ℕ := 200
  let z : Fin n → Fin 2 := fun i ↦ if i.1 < 100 then 0 else 1
  let L : ℝ := 1000
  let beta : ℝ := 1 / 2
  let eta : ℝ := 1 / 2
  let delta : ℝ := 1
  let S₁ : ℝ := 4 * (1 + delta) * L ^ 2 / ((1 - beta) ^ 2 * eta ^ 2) *
    (L ^ ((3 : ℝ) / 2) + √(L ^ 3 + ((1 - beta) ^ 2 * L / (1 + delta)) *
      (((p : ℝ) + 2 * √((p : ℝ) * Real.log ((n : ℝ) * 2)) +
        4 * Real.log ((n : ℝ) * 2)) / (100 * Real.log n)))) * Real.log n
  let S₂ : ℝ := L ^ 2 * (L - 1) ^ 2 / ((1 - beta) ^ 2 * (1 - eta) ^ 2) *
    (1 + 2 * (1 - beta) * (1 - eta) / L * (3 * Real.log L + 4 * L * (L - 1) *
      ((p : ℝ) + 2 * √((p : ℝ) * Real.log ((n : ℝ) * 2)) + 4 * Real.log ((n : ℝ) * 2))))
  let d : ℝ := √(L * (max S₁ S₂ + 1))
  let e₀ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, by norm_num⟩ 1
  let μ : Fin 2 → EuclideanSpace ℝ (Fin p) := fun k ↦ if k.1 = 0 then 0 else d • e₀
  let Sigma : Fin 2 → Matrix (Fin p) (Fin p) ℝ := fun k ↦ if k.1 = 0 then 1 else L • 1
  have hp : 0 < p := by norm_num
  have hK : (2 : ℕ) ≤ 2 := le_rfl
  have hL_pos : 0 < L := by norm_num
  have hSigma : ∀ k : Fin 2, (Sigma k).PosDef := fun k ↦ by
    fin_cases k
    · simpa [Sigma] using (Matrix.PosDef.one : (1 : Matrix (Fin p) (Fin p) ℝ).PosDef)
    · simpa [Sigma] using smul_one_posDef_ec hL_pos
  have hcard : ∀ k : Fin 2, (clusterFiber z k).card = 100 := fun k ↦ by
    fin_cases k
    · exact card_clusterFiber_fin_range_eq z 0 0 100 (by norm_num) fun i ↦ by simp [z]
    · exact card_clusterFiber_fin_range_eq z 1 100 100 (by norm_num) fun i ↦ by
        simp only [z]; split_ifs <;> simp <;> omega
  have hm : minHarmonicClusterSize z = 100 :=
    minHarmonicClusterSize_eq_of_const_card hK hcard
  have hM : covRatioOpNorm Sigma = L := covRatioOpNorm_two_scale_eq hp hK (by norm_num)
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by norm_num [n])
  have hlog_nK_eq : Real.log ((n : ℝ) * 2) = 4 * Real.log 2 + 2 * Real.log 5 := by
    rw [show (n : ℝ) * 2 = 2 ^ 2 * (10 : ℝ) ^ 2 by norm_num [n],
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_ten_eq]
    ring
  have hlog_nK_nn : 0 ≤ Real.log ((n : ℝ) * 2) := Real.log_nonneg (by norm_num [n])
  have hlog_nK_le : Real.log ((n : ℝ) * 2) ≤ 7 := by
    rw [hlog_nK_eq]; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hS1_nn : 0 ≤ S₁ := by dsimp only [S₁]; positivity
  have hS2_nn : 0 ≤ S₂ := by dsimp only [S₂]; positivity
  have hDelta : centroidSepSq μ Sigma = max S₁ S₂ + 1 :=
    centroidSepSq_two_scale_eq hp (by norm_num [L]) (by positivity)
  have hsep : ∀ k l : Fin 2, k ≠ l → (99 / 100 : ℝ) ≤ klDivEigRatio (Sigma k) (Sigma l) := by
    intro k l hkl
    fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one]
    · exact absurd rfl hkl
    · simpa [Sigma] using klDivEigRatio_smul_one_ge_99_div_100 hp zero_lt_one hL_pos
        (Or.inl (by norm_num [L]))
    · simpa [Sigma] using klDivEigRatio_smul_one_ge_99_div_100 hp hL_pos zero_lt_one
        (Or.inr (by norm_num [L]))
    · exact absurd rfl hkl
  have hfail : ∀ ω : Ω,
      let X : Fin 200 → EuclideanSpace ℝ (Fin 100000) := gmmSample z μ Sigma Z ω
      ¬ (∀ k l' l : Fin 2, (k, l, l') ≠ (k, k, k) → ∀ j ∈ clusterFiber z l',
        (‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin
            (sampleMean (clusterFiber z) X l - X j)‖ ^ 2 + Real.log (Sigma l).det) -
        (‖(CFC.sqrt (Sigma l'))⁻¹.toEuclideanLin
            (sampleMean (clusterFiber z) X l' - X j)‖ ^ 2 + Real.log (Sigma l').det) -
        (2 / ((clusterFiber z l).card : ℝ)) *
          |withinBlockSimDiff z Sigma X k l j| ≥
        (beta / covRatioOpNorm Sigma) *
            ‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 +
          (((clusterFiber z l).card : ℝ)⁻¹ + ((clusterFiber z l').card : ℝ)⁻¹) * (100000 : ℝ) -
          centerSepResidual z μ Sigma l' l) := by
    intro ω X h
    let j₀ : Fin n := ⟨100, by norm_num [n]⟩
    have hj₀ : j₀ ∈ clusterFiber z 1 := by simp [z, j₀]
    have hineq := h 0 1 1 (by decide) j₀ hj₀
    have hlhs : (‖(CFC.sqrt (Sigma 1))⁻¹.toEuclideanLin
            (sampleMean (clusterFiber z) X 1 - X j₀)‖ ^ 2 + Real.log (Sigma 1).det) -
          (‖(CFC.sqrt (Sigma 1))⁻¹.toEuclideanLin
            (sampleMean (clusterFiber z) X 1 - X j₀)‖ ^ 2 + Real.log (Sigma 1).det) -
          (2 / ((clusterFiber z 1).card : ℝ)) * |withinBlockSimDiff z Sigma X 0 1 j₀| ≤ 0 := by
      rw [sub_self, zero_sub]
      have hnonneg : 0 ≤ (2 / ((clusterFiber z 1).card : ℝ)) *
          |withinBlockSimDiff z Sigma X 0 1 j₀| := by positivity
      linarith
    have hrt : √(2 * (p : ℝ) * Real.log ((n : ℝ) * 2)) ≤ 1200 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      nlinarith [show (p : ℝ) = 100000 by norm_num [p]]
    have hrhs_gt : 1900 < (beta / covRatioOpNorm Sigma) *
          ‖(CFC.sqrt (Sigma 1))⁻¹.toEuclideanLin (μ 1 - μ 1)‖ ^ 2 +
        (((clusterFiber z 1).card : ℝ)⁻¹ + ((clusterFiber z 1).card : ℝ)⁻¹) * (100000 : ℝ) -
        centerSepResidual z μ Sigma 1 1 := by
      rw [centerSepResidual_def, sub_self, map_zero, norm_zero, zero_pow (by norm_num),
        mul_zero, mul_zero, zero_add, hcard 1]
      norm_num [p] at *
      linarith
    linarith
  refine ⟨z, μ, Sigma, delta, beta, eta, hSigma,
    by norm_num [delta], by norm_num [delta], by norm_num [beta], by norm_num [beta],
    by norm_num [eta], by norm_num [eta], by rw [hm]; norm_num [delta], hsep, ?_, ?_, hfail, ?_⟩
  · rw [hM, hm, hDelta]; exact (le_max_left S₁ S₂).trans (by linarith)
  · rw [hM, hDelta]; exact (le_max_right S₁ S₂).trans (by linarith)
  · exact measureReal_eq_zero_of_forall_not P hfail

private lemma sep_abs_fail_on_bounded_noise {m₀ : ℕ} (hm₀_ge : 20 ≤ m₀)
    {B d : ℝ} (hB_nn : 0 ≤ B)
    (hd_ge_dMin : 1000000 * (Real.log (((3 * m₀ : ℕ) : ℝ) * 3) + B + 1) ≤ d)
    (Zω : Fin (3 * m₀) → EuclideanSpace ℝ (Fin 1))
    (hZω : ∀ i : Fin (3 * m₀), |(Zω i) 0| ≤ B) :
    let z : Fin (3 * m₀) → Fin 3 :=
      fun i ↦ if i.1 < m₀ then 0 else if i.1 < 2 * m₀ then 1 else 2
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single ⟨0, zero_lt_one⟩ 1
    let μ : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![0, d • e₀, (-d) • e₀]
    let Sigma : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := ![1, (1000 : ℝ) • 1, (1000000 : ℝ) • 1]
    let X : Fin (3 * m₀) → EuclideanSpace ℝ (Fin 1) :=
      fun i ↦ μ (z i) + (CFC.sqrt (Sigma (z i))).toEuclideanLin (Zω i)
    ¬ (∀ k l' l : Fin 3, k ≠ l → l' ≠ l → k ≠ l' → ∀ j ∈ clusterFiber z l',
      (‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin
          (sampleMean (clusterFiber z) X l - X j)‖ ^ 2 + Real.log (Sigma l).det) -
      (‖(CFC.sqrt (Sigma l'))⁻¹.toEuclideanLin
          (sampleMean (clusterFiber z) X l' - X j)‖ ^ 2 + Real.log (Sigma l').det) -
      (2 / ((clusterFiber z l).card : ℝ)) *
        |withinBlockSimDiff z Sigma X k l j| ≥
      ((1 / 2 : ℝ) / covRatioOpNorm Sigma) *
          ‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 +
        (((clusterFiber z l).card : ℝ)⁻¹ + ((clusterFiber z l').card : ℝ)⁻¹) * (1 : ℝ) -
        centerSepResidual z μ Sigma l' l) := by
  intro z e₀ μ Sigma X h
  let L₁ : ℝ := 1000
  let L₂ : ℝ := 1000000
  have hp : 0 < (1 : ℕ) := zero_lt_one
  have hm₀_pos : (0 : ℝ) < m₀ := Nat.cast_pos.mpr (by omega)
  have hL₁_pos : 0 < L₁ := by norm_num [L₁]
  have hS0 : Sigma 0 = 1 := by rfl
  have hS1 : Sigma 1 = L₁ • 1 := by rfl
  have hS2 : Sigma 2 = L₂ • 1 := by rfl
  have hμ1 : μ 1 = d • e₀ := by rfl
  have hμ2 : μ 2 = (-d) • e₀ := by rfl
  have hlog_nK_nn : 0 ≤ Real.log (((3 * m₀ : ℕ) : ℝ) * 3) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ (3 * m₀) * 3))
  have hd_ge_1e6 : 1000000 ≤ d := by linarith
  have hd_pos : 0 < d := by linarith
  have hlogL₁_le : Real.log L₁ ≤ 7 := by
    have hlogL₁_eq : Real.log L₁ = 3 * (Real.log 2 + Real.log 5) := by
      rw [show L₁ = (10 : ℝ) ^ 3 by norm_num [L₁], Real.log_pow, Real.log_ten_eq]; push_cast; ring
    rw [hlogL₁_eq]; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hrtL₁_le : √L₁ ≤ 32 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [L₁]⟩
  have hrtL₂_le : √L₂ ≤ 1000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [L₂]⟩
  have hcard1 : (clusterFiber z 1).card = m₀ :=
    card_clusterFiber_fin_range_eq z 1 m₀ m₀ (by omega) fun i ↦ by
      simp only [z]; split_ifs <;> simp <;> omega
  have hcard2 : (clusterFiber z 2).card = m₀ :=
    card_clusterFiber_fin_range_eq z 2 (2 * m₀) m₀ (by omega) fun i ↦ by
      simp only [z]; split_ifs <;> simp <;> omega
  let j₀ : Fin (3 * m₀) := ⟨2 * m₀, by omega⟩
  have hj₀ : j₀ ∈ clusterFiber z 2 := by
    simp only [mem_clusterFiber_iff, z, j₀]; split_ifs <;> simp <;> omega
  have hineq := h 0 2 1 (by decide) (by decide) (by decide) j₀ hj₀
  let sc : Fin (3 * m₀) → ℝ := fun i ↦
    (μ (z i)) 0 + √(if (z i).1 = 0 then 1 else if (z i).1 = 1 then L₁ else L₂) * (Zω i) 0
  have hX_sc : ∀ i : Fin (3 * m₀), X i = sc i • e₀ := fun i ↦ by
    have hz : z i = 0 ∨ z i = 1 ∨ z i = 2 := by
      have hv : (z i).1 < 3 := (z i).isLt
      rcases (by omega : (z i).1 = 0 ∨ (z i).1 = 1 ∨ (z i).1 = 2) with hv0 | hv1 | hv2
      · exact Or.inl (Fin.ext hv0)
      · exact Or.inr (Or.inl (Fin.ext hv1))
      · exact Or.inr (Or.inr (Fin.ext hv2))
    have hS : Sigma (z i) =
        (if (z i).1 = 0 then 1 else if (z i).1 = 1 then L₁ else L₂) • 1 := by
      rcases hz with hz0 | hz1 | hz2
      · simp [hz0, hS0]
      · simp [hz1, hS1]
      · simp [hz2, hS2]
    dsimp only [X]
    rw [hS, cfcSqrt_smul_one_ec (by split_ifs <;> norm_num [L₁, L₂])]
    ext r; fin_cases r
    simp [sc, e₀, EuclideanSpace.single, mul_comm]
  have hX_fun : X = fun t ↦ sc t • e₀ := funext hX_sc
  have hsc1 : ∀ b ∈ clusterFiber z 1, |sc b - d| ≤ 32 * B := fun b hb ↦ by
    have hzb : z b = 1 := (mem_clusterFiber_iff z 1 b).mp hb
    have heq : sc b - d = √L₁ * (Zω b) 0 := by simp [sc, hzb, hμ1, e₀]
    rw [heq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul hrtL₁_le (hZω b) (abs_nonneg _) (by positivity)
  have hsc2 : |sc j₀ + d| ≤ 1000 * B := by
    have hzj : z j₀ = 2 := (mem_clusterFiber_iff z 2 j₀).mp hj₀
    have heq : sc j₀ + d = √L₂ * (Zω j₀) 0 := by simp [sc, hzj, hμ2, e₀]
    rw [heq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul hrtL₂_le (hZω j₀) (abs_nonneg _) (by positivity)
  let c₁ : ℝ := ((clusterFiber z 1).card : ℝ)⁻¹ * ∑ b ∈ clusterFiber z 1, sc b
  have hXbar1 : sampleMean (clusterFiber z) X 1 = c₁ • e₀ := by
    rw [sampleMean_apply, Finset.sum_congr rfl fun b _ ↦ hX_sc b, ← Finset.sum_smul, smul_smul]
  have hcard1_pos : 0 < ((clusterFiber z 1).card : ℝ) := by rw [hcard1]; exact hm₀_pos
  have hcard1_ne : ((clusterFiber z 1).card : ℝ) ≠ 0 := hcard1_pos.ne'
  have hc₁_bd : |c₁ - d| ≤ 32 * B := by
    have hsub_eq : c₁ - d = ((clusterFiber z 1).card : ℝ)⁻¹ *
        ∑ b ∈ clusterFiber z 1, (sc b - d) := by
      dsimp only [c₁]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
        ← mul_assoc, inv_mul_cancel₀ hcard1_ne, one_mul]
    rw [hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr hcard1_pos)]
    calc ((clusterFiber z 1).card : ℝ)⁻¹ * |∑ b ∈ clusterFiber z 1, (sc b - d)|
        ≤ ((clusterFiber z 1).card : ℝ)⁻¹ * ∑ b ∈ clusterFiber z 1, |sc b - d| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.mpr hcard1_pos).le
      _ ≤ ((clusterFiber z 1).card : ℝ)⁻¹ * ∑ _b ∈ clusterFiber z 1, 32 * B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsc1) (inv_pos.mpr hcard1_pos).le
      _ = 32 * B := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard1_ne, one_mul]
  have hB_le_d : 1032 * B ≤ (1 / 100 : ℝ) * d := by linarith
  have hc₁_cj : |c₁ - sc j₀| ≤ (201 / 100 : ℝ) * d := by
    have h1 : |c₁ - sc j₀ - 2 * d| ≤ 1032 * B := by
      rw [show c₁ - sc j₀ - 2 * d = (c₁ - d) - (sc j₀ + d) by ring]
      exact (abs_sub _ _).trans ((add_le_add hc₁_bd hsc2).trans_eq (by ring))
    have h2 := (abs_sub_abs_le_abs_sub (c₁ - sc j₀) (2 * d)).trans h1
    rw [abs_of_pos (by linarith : 0 < 2 * d)] at h2
    linarith
  have hpiece1 : ‖(CFC.sqrt (Sigma 1))⁻¹.toEuclideanLin
        (sampleMean (clusterFiber z) X 1 - X j₀)‖ ^ 2 ≤ (5 / 1000 : ℝ) * d ^ 2 := by
    rw [hXbar1, hX_sc j₀, ← sub_smul, hS1,
      norm_sq_inv_sqrt_smul_one_single_ec hp hL₁_pos (c₁ - sc j₀)]
    have hsq : (c₁ - sc j₀) ^ 2 ≤ ((201 / 100 : ℝ) * d) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc₁_cj 2
    have hdiv : (c₁ - sc j₀) ^ 2 / L₁ ≤ ((201 / 100 : ℝ) * d) ^ 2 / L₁ :=
      div_le_div_of_nonneg_right hsq hL₁_pos.le
    refine hdiv.trans ?_
    rw [mul_pow, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (by norm_num [L₁]) (sq_nonneg d)
  have hlog_diff : Real.log (Sigma 1).det ≤ Real.log (Sigma 2).det := by
    rw [show (Sigma 1).det = L₁ by simp [hS1], show (Sigma 2).det = L₂ by simp [hS2]]
    exact Real.log_le_log hL₁_pos (by norm_num [L₁, L₂])
  have hpiece2_nn : 0 ≤ ‖(CFC.sqrt (Sigma 2))⁻¹.toEuclideanLin
      (sampleMean (clusterFiber z) X 2 - X j₀)‖ ^ 2 := sq_nonneg _
  have hblock_term : ∀ b ∈ clusterFiber z 1,
      (18 / 10 : ℝ) * d ^ 2 ≤ laSimMatrix (Sigma 1) X j₀ b - laSimMatrix (Sigma 0) X j₀ b := by
    intro b hb
    have hcb_diff : (199 / 100 : ℝ) * d ≤ sc b - sc j₀ := by
      have h1 : |sc b - sc j₀ - 2 * d| ≤ 1032 * B := by
        rw [show sc b - sc j₀ - 2 * d = (sc b - d) - (sc j₀ + d) by ring]
        exact (abs_sub _ _).trans ((add_le_add (hsc1 b hb) hsc2).trans_eq (by ring))
      linarith [(abs_le.mp h1).1]
    have hsq_ge : ((199 / 100 : ℝ) * d) ^ 2 ≤ (sc j₀ - sc b) ^ 2 := by
      rw [show (sc j₀ - sc b) ^ 2 = (sc b - sc j₀) ^ 2 by ring]
      exact pow_le_pow_left₀ (mul_nonneg (by norm_num) hd_pos.le) hcb_diff 2
    have hsim1 : laSimMatrix (Sigma 1) X j₀ b =
        -Real.log L₁ - (1 / 2 : ℝ) * (L₁⁻¹ * (sc j₀ - sc b) ^ 2) := by
      rw [hS1, hX_fun]; exact laSimMatrix_smul_one_one_dim hL₁_pos sc j₀ b
    have hsim0 : laSimMatrix (Sigma 0) X j₀ b =
        -Real.log 1 - (1 / 2 : ℝ) * (sc j₀ - sc b) ^ 2 := by
      have h0 := laSimMatrix_smul_one_one_dim zero_lt_one sc j₀ b
      rw [one_smul, inv_one, one_mul] at h0
      rw [hS0, hX_fun]; exact h0
    rw [hsim1, hsim0, Real.log_one, neg_zero]
    have hd2_ge : (1000000 : ℝ) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by norm_num) hd_ge_1e6 2
    have hlog_bound : Real.log L₁ ≤ (1 / 10 : ℝ) * d ^ 2 := by
      have : (7 : ℝ) ≤ (1 / 10 : ℝ) * d ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hd2_ge (by norm_num : (0 : ℝ) ≤ 1 / 10)]
      linarith
    have hmain : (19 / 10 : ℝ) * d ^ 2 ≤ (1 / 2 : ℝ) * (1 - L₁⁻¹) * (sc j₀ - sc b) ^ 2 := by
      have h1 : (1 / 2 : ℝ) * (1 - L₁⁻¹) * ((199 / 100 : ℝ) * d) ^ 2 ≤
          (1 / 2 : ℝ) * (1 - L₁⁻¹) * (sc j₀ - sc b) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_ge (by norm_num [L₁])
      have h2 : (19 / 10 : ℝ) * d ^ 2 ≤
          (1 / 2 : ℝ) * (1 - L₁⁻¹) * ((199 / 100 : ℝ) * d) ^ 2 := by
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num [L₁]) (sq_nonneg d)
      exact h2.trans h1
    linarith
  have hpiece3 : (36 / 10 : ℝ) * d ^ 2 ≤
      (2 / ((clusterFiber z 1).card : ℝ)) * |withinBlockSimDiff z Sigma X 0 1 j₀| := by
    have hsum_ge : ((clusterFiber z 1).card : ℝ) * ((18 / 10 : ℝ) * d ^ 2) ≤
        withinBlockSimDiff z Sigma X 0 1 j₀ := by
      rw [withinBlockSimDiff_apply, ← Finset.sum_sub_distrib]
      calc ((clusterFiber z 1).card : ℝ) * ((18 / 10 : ℝ) * d ^ 2)
          = ∑ _b ∈ clusterFiber z 1, (18 / 10 : ℝ) * d ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ b ∈ clusterFiber z 1, (laSimMatrix (Sigma 1) X j₀ b -
              laSimMatrix (Sigma 0) X j₀ b) := Finset.sum_le_sum hblock_term
    have hmul := mul_le_mul_of_nonneg_left (hsum_ge.trans (le_abs_self _))
      (div_nonneg zero_le_two hcard1_pos.le)
    calc (36 / 10 : ℝ) * d ^ 2
        = (2 / ((clusterFiber z 1).card : ℝ)) *
            (((clusterFiber z 1).card : ℝ) * ((18 / 10 : ℝ) * d ^ 2)) := by
          field_simp [hcard1_ne]; ring
      _ ≤ _ := hmul
  have hlhs_le : (‖(CFC.sqrt (Sigma 1))⁻¹.toEuclideanLin
          (sampleMean (clusterFiber z) X 1 - X j₀)‖ ^ 2 + Real.log (Sigma 1).det) -
        (‖(CFC.sqrt (Sigma 2))⁻¹.toEuclideanLin
          (sampleMean (clusterFiber z) X 2 - X j₀)‖ ^ 2 + Real.log (Sigma 2).det) -
        (2 / ((clusterFiber z 1).card : ℝ)) * |withinBlockSimDiff z Sigma X 0 1 j₀| ≤
        -3 * d ^ 2 := by
    linarith [sq_nonneg d]
  have hc1_ge1 : (1 : ℝ) ≤ (clusterFiber z 1).card := by
    rw [hcard1]; exact_mod_cast (by omega : 1 ≤ m₀)
  have hc2_ge1 : (1 : ℝ) ≤ (clusterFiber z 2).card := by
    rw [hcard2]; exact_mod_cast (by omega : 1 ≤ m₀)
  have hres_le : centerSepResidual z μ Sigma 2 1 ≤ d ^ 2 := by
    rw [centerSepResidual_def]
    have hdiff12 : μ 1 - μ 2 = (2 * d) • e₀ := by
      rw [hμ1, hμ2, neg_smul, sub_neg_eq_add, ← add_smul, two_mul]
    have hnorm12 : ‖(CFC.sqrt (Sigma 1))⁻¹.toEuclideanLin (μ 1 - μ 2)‖ ≤ 2 * d := by
      have hsq : ‖(CFC.sqrt (Sigma 1))⁻¹.toEuclideanLin (μ 1 - μ 2)‖ ^ 2 =
          (2 * d) ^ 2 / L₁ := by
        rw [hS1, hdiff12, norm_sq_inv_sqrt_smul_one_single_ec hp hL₁_pos (2 * d)]
      have hsq_le : ‖(CFC.sqrt (Sigma 1))⁻¹.toEuclideanLin (μ 1 - μ 2)‖ ^ 2 ≤ (2 * d) ^ 2 := by
        rw [hsq]; exact div_le_self (sq_nonneg _) (by norm_num [L₁])
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two hd_pos.le)).mp hsq_le
    have hinv1 : ((clusterFiber z 1).card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1_ge1
    have hinv2 : ((clusterFiber z 2).card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc2_ge1
    set lg : ℝ := Real.log (((3 * m₀ : ℕ) : ℝ) * 3)
    have hrt1 : √(lg / ((clusterFiber z 1).card : ℝ)) ≤ lg + 1 := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith [hlog_nK_nn], ?_⟩
      calc lg / ((clusterFiber z 1).card : ℝ) ≤ lg := div_le_self hlog_nK_nn hc1_ge1
        _ ≤ lg ^ 2 + 2 * lg + 1 := by linarith [sq_nonneg lg]
        _ = (lg + 1) ^ 2 := by ring
    have hrt2 : √(2 * ((1 : ℕ) : ℝ) * lg) ≤ 2 * lg + 1 := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith [hlog_nK_nn], ?_⟩
      calc 2 * ((1 : ℕ) : ℝ) * lg = 2 * lg := by norm_num
        _ ≤ 4 * lg ^ 2 + 4 * lg + 1 := by linarith [sq_nonneg lg]
        _ = (2 * lg + 1) ^ 2 := by ring
    have hlog_d : lg + 1 ≤ d / 1000000 := by linarith
    have ht1 : 4 * √(lg / ((clusterFiber z 1).card : ℝ)) *
        ‖(CFC.sqrt (Sigma 1))⁻¹.toEuclideanLin (μ 1 - μ 2)‖ ≤ (1 / 1000 : ℝ) * d ^ 2 := by
      calc 4 * √(lg / ((clusterFiber z 1).card : ℝ)) *
            ‖(CFC.sqrt (Sigma 1))⁻¹.toEuclideanLin (μ 1 - μ 2)‖
          ≤ 4 * (lg + 1) * (2 * d) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrt1 (by norm_num)) hnorm12
              (norm_nonneg _) (by linarith [hlog_nK_nn])
        _ ≤ 4 * (d / 1000000) * (2 * d) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_d (by norm_num))
              (mul_nonneg zero_le_two hd_pos.le)
        _ = (8 / 1000000 : ℝ) * d ^ 2 := by ring
        _ ≤ (1 / 1000 : ℝ) * d ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg d)
    have ht2 : 2 * (((clusterFiber z 1).card : ℝ)⁻¹ + ((clusterFiber z 2).card : ℝ)⁻¹) *
        √(2 * ((1 : ℕ) : ℝ) * lg) ≤ 8 * (lg + 1) := by
      have h4 : 2 * (((clusterFiber z 1).card : ℝ)⁻¹ + ((clusterFiber z 2).card : ℝ)⁻¹) ≤ 4 := by
        linarith
      calc 2 * (((clusterFiber z 1).card : ℝ)⁻¹ + ((clusterFiber z 2).card : ℝ)⁻¹) *
            √(2 * ((1 : ℕ) : ℝ) * lg)
          ≤ 4 * (2 * lg + 1) := mul_le_mul h4 hrt2 (Real.sqrt_nonneg _) (by norm_num)
        _ ≤ 8 * (lg + 1) := by linarith
    have ht3 : 4 * ((clusterFiber z 2).card : ℝ)⁻¹ * lg ≤ 4 * (lg + 1) := by
      have h4 : 4 * ((clusterFiber z 2).card : ℝ)⁻¹ ≤ 4 := by linarith
      linarith [mul_le_mul_of_nonneg_right h4 hlog_nK_nn]
    have ht23 : 12 * (lg + 1) ≤ (1 / 1000 : ℝ) * d ^ 2 := by
      calc 12 * (lg + 1) ≤ 12 * (d / 1000000) := mul_le_mul_of_nonneg_left hlog_d (by norm_num)
        _ ≤ (1 / 1000 : ℝ) * (1000000 * d) := by linarith
        _ ≤ (1 / 1000 : ℝ) * (d * d) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd_ge_1e6 hd_pos.le) (by norm_num)
        _ = (1 / 1000 : ℝ) * d ^ 2 := by ring
    have hd2_ge_2d2 : (2 / 1000 : ℝ) * d ^ 2 ≤ d ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg d) (by norm_num)
    change 4 * √(lg / ((clusterFiber z 1).card : ℝ)) *
          ‖(CFC.sqrt (Sigma 1))⁻¹.toEuclideanLin (μ 1 - μ 2)‖ +
        2 * (((clusterFiber z 1).card : ℝ)⁻¹ + ((clusterFiber z 2).card : ℝ)⁻¹) *
          √(2 * ((1 : ℕ) : ℝ) * lg) +
        4 * ((clusterFiber z 2).card : ℝ)⁻¹ * lg ≤ d ^ 2
    linarith
  have hrhs_ge : -d ^ 2 ≤ ((1 / 2 : ℝ) / covRatioOpNorm Sigma) *
        ‖(CFC.sqrt (Sigma 1))⁻¹.toEuclideanLin (μ 1 - μ 2)‖ ^ 2 +
      (((clusterFiber z 1).card : ℝ)⁻¹ + ((clusterFiber z 2).card : ℝ)⁻¹) * (1 : ℝ) -
      centerSepResidual z μ Sigma 2 1 := by
    have h1 : 0 ≤ ((1 / 2 : ℝ) / covRatioOpNorm Sigma) *
        ‖(CFC.sqrt (Sigma 1))⁻¹.toEuclideanLin (μ 1 - μ 2)‖ ^ 2 :=
      mul_nonneg (div_nonneg (by norm_num) (covRatioOpNorm_nonneg Sigma)) (sq_nonneg _)
    have h2 : 0 ≤ (((clusterFiber z 1).card : ℝ)⁻¹ +
        ((clusterFiber z 2).card : ℝ)⁻¹) * (1 : ℝ) :=
      mul_nonneg (add_nonneg (inv_nonneg.mpr (by linarith)) (inv_nonneg.mpr (by linarith)))
        zero_le_one
    linarith
  linarith [sq_pos_of_pos hd_pos]

/-- **Absolute-value counterexample for `lem:sepa1` when `M > 2` (even for mutually distinct
`(k, l, l')` and `min_{k ≠ l} D_{(k, l)} ≥ 99 / 100`)**: for any `C : ℝ`, there exists an
explicit 3-cluster 1D GMM (`p = 1`, `K = 3`, `Σ₀ = I₁`, `Σ₁ = 1000 • I₁`, `Σ₂ = 1000000 • I₁`,
so `M = 1000000 > 2` and `∀ k ≠ l, 99 / 100 ≤ klDivEigRatio (Sigma k) (Sigma l)`) satisfying
both separation displays of `lem:sepa1` (`MAIN.tex` lines 1220–1227) and `4 (1 + δ)^2 / δ^2 ≤ m`
such that on an independent standard-Gaussian probability space, the `- (2 / n_l) * |[A_l 1]_j -
[A_k 1]_j|` event for mutually distinct `(k, l, l')` has probability at most `1 / 20`, strictly
below `1 - C K^3 n^{-δ}`. -/
theorem errata_lem_sepa1_abs_value_M_gt_two_counterexample (C : ℝ) :
    ∃ (p n K : ℕ) (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
      (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) (delta beta eta : ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)),
      0 < p ∧ 2 ≤ n ∧ 2 ≤ K ∧ (∀ k, (Sigma k).PosDef) ∧
      2 < covRatioOpNorm Sigma ∧
      0 < delta ∧ delta ≤ 1 ∧ 0 < beta ∧ beta < 1 ∧ 0 < eta ∧ eta < 1 ∧
      4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z ∧
      (∀ k l : Fin K, k ≠ l → (99 / 100 : ℝ) ≤ klDivEigRatio (Sigma k) (Sigma l)) ∧
      4 * (1 + delta) * (covRatioOpNorm Sigma) ^ 2 / ((1 - beta) ^ 2 * eta ^ 2) *
          ((covRatioOpNorm Sigma) ^ ((3 : ℝ) / 2) +
            √((covRatioOpNorm Sigma) ^ 3 +
              ((1 - beta) ^ 2 * covRatioOpNorm Sigma / (1 + delta)) *
                (((p : ℝ) + 2 * √((p : ℝ) * Real.log ((n : ℝ) * K)) +
                  4 * Real.log ((n : ℝ) * K)) /
                  (minHarmonicClusterSize z * Real.log n)))) * Real.log n ≤
          centroidSepSq μ Sigma ∧
      (covRatioOpNorm Sigma) ^ 2 * (covRatioOpNorm Sigma - 1) ^ 2 /
          ((1 - beta) ^ 2 * (1 - eta) ^ 2) *
          (1 + 2 * (1 - beta) * (1 - eta) / covRatioOpNorm Sigma *
            (3 * Real.log (covRatioOpNorm Sigma) +
              4 * covRatioOpNorm Sigma * (covRatioOpNorm Sigma - 1) *
                ((p : ℝ) + 2 * √((p : ℝ) * Real.log ((n : ℝ) * K)) +
                  4 * Real.log ((n : ℝ) * K)))) ≤ centroidSepSq μ Sigma ∧
      iIndepFun Z P ∧ (∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P) ∧
      P.real {ω | ∀ k l' l : Fin K, k ≠ l → l' ≠ l → k ≠ l' → ∀ j ∈ clusterFiber z l',
        (‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin
            (sampleMean (clusterFiber z) (gmmSample z μ Sigma Z ω) l -
              gmmSample z μ Sigma Z ω j)‖ ^ 2 + Real.log (Sigma l).det) -
        (‖(CFC.sqrt (Sigma l'))⁻¹.toEuclideanLin
            (sampleMean (clusterFiber z) (gmmSample z μ Sigma Z ω) l' -
              gmmSample z μ Sigma Z ω j)‖ ^ 2 + Real.log (Sigma l').det) -
        (2 / ((clusterFiber z l).card : ℝ)) *
          |withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k l j| ≥
        (beta / covRatioOpNorm Sigma) *
            ‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 +
          (((clusterFiber z l).card : ℝ)⁻¹ + ((clusterFiber z l').card : ℝ)⁻¹) * (p : ℝ) -
          centerSepResidual z μ Sigma l' l} ≤ 1 / 20 ∧
      P.real {ω | ∀ k l' l : Fin K, k ≠ l → l' ≠ l → k ≠ l' → ∀ j ∈ clusterFiber z l',
        (‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin
            (sampleMean (clusterFiber z) (gmmSample z μ Sigma Z ω) l -
              gmmSample z μ Sigma Z ω j)‖ ^ 2 + Real.log (Sigma l).det) -
        (‖(CFC.sqrt (Sigma l'))⁻¹.toEuclideanLin
            (sampleMean (clusterFiber z) (gmmSample z μ Sigma Z ω) l' -
              gmmSample z μ Sigma Z ω j)‖ ^ 2 + Real.log (Sigma l').det) -
        (2 / ((clusterFiber z l).card : ℝ)) *
          |withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k l j| ≥
        (beta / covRatioOpNorm Sigma) *
            ‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 +
          (((clusterFiber z l).card : ℝ)⁻¹ + ((clusterFiber z l').card : ℝ)⁻¹) * (p : ℝ) -
          centerSepResidual z μ Sigma l' l} < 1 - C * (K : ℝ) ^ 3 * (n : ℝ) ^ (-delta) := by
  let m₀ : ℕ := max 20 (Nat.ceil (270 * max C 0))
  let p : ℕ := 1
  let n : ℕ := 3 * m₀
  let z : Fin n → Fin 3 := fun i ↦ if i.1 < m₀ then 0 else if i.1 < 2 * m₀ then 1 else 2
  let L₁ : ℝ := 1000
  let L₂ : ℝ := 1000000
  let beta : ℝ := 1 / 2
  let eta : ℝ := 1 / 2
  let delta : ℝ := 1
  let s : ℝ := Real.log (40 * (n : ℝ))
  let B : ℝ := √(2 * s)
  have hm₀_ge : 20 ≤ m₀ := le_max_left _ _
  have hn_ge : 60 ≤ n := by dsimp [n]; omega
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_nK_nn : 0 ≤ Real.log ((n : ℝ) * (3 : ℕ)) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n * 3))
  have hm₀_pos : (0 : ℝ) < m₀ := Nat.cast_pos.mpr (by omega)
  have hL₁_pos : 0 < L₁ := by norm_num
  have hL₂_pos : 0 < L₂ := by norm_num
  have hs_pos : 0 < s := Real.log_pos (by exact_mod_cast (by omega : 1 < 40 * n))
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  obtain ⟨S₁, S₂, hS₁_eq, hS₂_eq, hS1_nn, hS2_nn⟩ :
      ∃ S₁ S₂ : ℝ,
        S₁ = 4 * (1 + delta) * L₂ ^ 2 / ((1 - beta) ^ 2 * eta ^ 2) *
          (L₂ ^ ((3 : ℝ) / 2) + √(L₂ ^ 3 + ((1 - beta) ^ 2 * L₂ / (1 + delta)) *
            (((p : ℝ) + 2 * √((p : ℝ) * Real.log ((n : ℝ) * (3 : ℕ))) +
              4 * Real.log ((n : ℝ) * (3 : ℕ))) / ((m₀ : ℝ) * Real.log n)))) * Real.log n ∧
        S₂ = L₂ ^ 2 * (L₂ - 1) ^ 2 / ((1 - beta) ^ 2 * (1 - eta) ^ 2) *
          (1 + 2 * (1 - beta) * (1 - eta) / L₂ * (3 * Real.log L₂ + 4 * L₂ * (L₂ - 1) *
            ((p : ℝ) + 2 * √((p : ℝ) * Real.log ((n : ℝ) * (3 : ℕ))) +
              4 * Real.log ((n : ℝ) * (3 : ℕ))))) ∧
        0 ≤ S₁ ∧ 0 ≤ S₂ := by
    refine ⟨_, _, rfl, rfl, by positivity, ?_⟩
    have hlogL₂_nn : 0 ≤ Real.log L₂ := Real.log_nonneg (by norm_num [L₂])
    positivity
  obtain ⟨d, hd_ge_dMin, hd_sq_ge⟩ :
      ∃ d : ℝ, 1000000 * (Real.log ((n : ℝ) * 3) + B + 1) ≤ d ∧
        L₂ * (max S₁ S₂ + 1) ≤ d ^ 2 := by
    let d₀ : ℝ := max (1000000 * (Real.log ((n : ℝ) * 3) + B + 1)) (√(L₂ * (max S₁ S₂ + 1)))
    have hrt : √(L₂ * (max S₁ S₂ + 1)) ≤ d₀ := le_max_right _ _
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    exact ⟨d₀, le_max_left _ _, hsq⟩
  have hp : 0 < p := zero_lt_one
  let e₀ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, hp⟩ 1
  let μ : Fin 3 → EuclideanSpace ℝ (Fin p) := ![0, d • e₀, (-d) • e₀]
  let Sigma : Fin 3 → Matrix (Fin p) (Fin p) ℝ := ![1, L₁ • 1, L₂ • 1]
  obtain ⟨Ω, mΩ, P, Z, hindep, hZ⟩ := exists_iIndepFun_stdGaussian p n
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hK : (2 : ℕ) ≤ 3 := by norm_num
  have hS0 : Sigma 0 = 1 := by rfl
  have hS1 : Sigma 1 = L₁ • 1 := by rfl
  have hS2 : Sigma 2 = L₂ • 1 := by rfl
  have hμ0 : μ 0 = 0 := by rfl
  have hμ1 : μ 1 = d • e₀ := by rfl
  have hμ2 : μ 2 = (-d) • e₀ := by rfl
  have hSigma : ∀ k : Fin 3, (Sigma k).PosDef := fun k ↦ by
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact hS0 ▸ (Matrix.PosDef.one : (1 : Matrix (Fin p) (Fin p) ℝ).PosDef)
    · exact hS1 ▸ smul_one_posDef_ec hL₁_pos
    · exact hS2 ▸ smul_one_posDef_ec hL₂_pos
  have hcard : ∀ k : Fin 3, (clusterFiber z k).card = m₀ := fun k ↦ by
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact card_clusterFiber_fin_range_eq z 0 0 m₀ (by dsimp [n]; omega) fun i ↦ by
        simp only [z]; split_ifs <;> simp <;> omega
    · exact card_clusterFiber_fin_range_eq z 1 m₀ m₀ (by dsimp [n]; omega) fun i ↦ by
        simp only [z]; split_ifs <;> simp <;> omega
    · exact card_clusterFiber_fin_range_eq z 2 (2 * m₀) m₀ (by dsimp [n]; omega) fun i ↦ by
        simp only [z]; split_ifs <;> simp <;> omega
  have hm : minHarmonicClusterSize z = (m₀ : ℝ) :=
    minHarmonicClusterSize_eq_of_const_card hK hcard
  have hM : covRatioOpNorm Sigma = L₂ := by
    have hscale : ∀ k : Fin 3, ∃ s : ℝ, 1 ≤ s ∧ s ≤ L₂ ∧ Sigma k = s • 1 := fun k ↦ by
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact ⟨1, le_rfl, by norm_num [L₂], by rw [hS0, one_smul]⟩
      · exact ⟨L₁, by norm_num [L₁], by norm_num [L₁, L₂], hS1⟩
      · exact ⟨L₂, by norm_num [L₂], le_rfl, hS2⟩
    have hentry : ∀ a b : Fin 3,
        ‖CFC.sqrt (Sigma b) * (Sigma a)⁻¹ * CFC.sqrt (Sigma b)‖ ≤ L₂ := fun a b ↦ by
      rcases hscale a with ⟨sa, hsa1, _, ha_eq⟩
      rcases hscale b with ⟨sb, hsb1, hsb2, hb_eq⟩
      have hs : √sb * sa⁻¹ * √sb = sb * sa⁻¹ := by
        rw [mul_right_comm, Real.mul_self_sqrt (by linarith)]
      rw [ha_eq, hb_eq, cfcSqrt_smul_one_ec (by linarith), smul_one_inv_ec (by linarith),
        smul_mul_smul_comm, smul_mul_smul_comm, mul_one, mul_one, hs,
        l2_opNorm_smul_one_ec hp, abs_of_pos (by positivity)]
      rw [mul_inv_le_iff₀ (by linarith)]; nlinarith
    rw [covRatioOpNorm_def, dite_eq_left hK]
    refine le_antisymm (Finset.sup'_le _ _ fun q _ ↦ hentry q.1 q.2) ?_
    have hval : ‖CFC.sqrt (Sigma 2) * (Sigma 0)⁻¹ * CFC.sqrt (Sigma 2)‖ = L₂ := by
      rw [hS0, hS2, inv_one, Matrix.mul_one, cfcSqrt_smul_one_ec hL₂_pos.le, smul_mul_smul_comm,
        mul_one, Real.mul_self_sqrt hL₂_pos.le, l2_opNorm_smul_one_ec hp, abs_of_pos hL₂_pos]
    exact hval.symm.le.trans (Finset.le_sup' (fun q : Fin 3 × Fin 3 ↦
      ‖CFC.sqrt (Sigma q.2) * (Sigma q.1)⁻¹ * CFC.sqrt (Sigma q.2)‖)
      (by simp : ((0 : Fin 3), (2 : Fin 3)) ∈ _))
  have hsep : ∀ k l : Fin 3, k ≠ l → (99 / 100 : ℝ) ≤ klDivEigRatio (Sigma k) (Sigma l) := by
    intro k l hkl
    fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact absurd rfl hkl
    · simpa [hS0, hS1] using klDivEigRatio_smul_one_ge_99_div_100 hp zero_lt_one hL₁_pos
        (Or.inl (by norm_num [L₁]))
    · simpa [hS0, hS2] using klDivEigRatio_smul_one_ge_99_div_100 hp zero_lt_one hL₂_pos
        (Or.inl (by norm_num [L₂]))
    · simpa [hS1, hS0] using klDivEigRatio_smul_one_ge_99_div_100 hp hL₁_pos zero_lt_one
        (Or.inr (by norm_num [L₁]))
    · exact absurd rfl hkl
    · exact hS1.symm ▸ hS2.symm ▸ klDivEigRatio_smul_one_ge_99_div_100 hp hL₁_pos hL₂_pos
        (Or.inl (by norm_num [L₁, L₂]))
    · simpa [hS2, hS0] using klDivEigRatio_smul_one_ge_99_div_100 hp hL₂_pos zero_lt_one
        (Or.inr (by norm_num [L₂]))
    · exact hS2.symm ▸ hS1.symm ▸ klDivEigRatio_smul_one_ge_99_div_100 hp hL₂_pos hL₁_pos
        (Or.inr (by norm_num [L₁, L₂]))
    · exact absurd rfl hkl
  have hDelta : max S₁ S₂ + 1 ≤ centroidSepSq μ Sigma := by
    have hdiv : max S₁ S₂ + 1 ≤ d ^ 2 / L₂ := (le_div_iff₀ hL₂_pos).mpr (by linarith)
    have hpair : ∀ k l : Fin 3, k ≠ l →
        d ^ 2 / L₂ ≤ ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ k - μ l)‖ ^ 2 := by
      intro k l hkl
      have hk_norm : ∃ sa : ℝ, 0 < sa ∧ sa ≤ L₂ ∧ Sigma k = sa • 1 := by
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · exact ⟨1, zero_lt_one, by norm_num [L₂], by rw [hS0, one_smul]⟩
        · exact ⟨L₁, hL₁_pos, by norm_num [L₁, L₂], hS1⟩
        · exact ⟨L₂, hL₂_pos, le_rfl, hS2⟩
      rcases hk_norm with ⟨sa, hsa_pos, hsa_le, hSk⟩
      have hdiff : ∃ t : ℝ, d ^ 2 ≤ t ^ 2 ∧ μ k - μ l = t • e₀ := by
        have hd_2d : d ^ 2 ≤ (2 * d) ^ 2 := by
          rw [mul_pow]; exact le_mul_of_one_le_left (sq_nonneg d) (by norm_num)
        fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · exact absurd rfl hkl
        · exact ⟨-d, by rw [neg_sq], by rw [hμ0, hμ1, zero_sub, neg_smul]⟩
        · exact ⟨d, le_rfl, by rw [hμ0, hμ2, zero_sub, neg_smul, neg_neg]⟩
        · exact ⟨d, le_rfl, by rw [hμ1, hμ0, sub_zero]⟩
        · exact absurd rfl hkl
        · exact ⟨2 * d, hd_2d, by
            rw [hμ1, hμ2, neg_smul, sub_neg_eq_add, ← add_smul, two_mul]⟩
        · exact ⟨-d, by rw [neg_sq], by rw [hμ2, hμ0, sub_zero]⟩
        · exact ⟨-(2 * d), by rw [neg_sq]; exact hd_2d, by
            rw [hμ2, hμ1, neg_smul, ← neg_add', ← add_smul, two_mul, neg_smul]⟩
        · exact absurd rfl hkl
      rcases hdiff with ⟨t, ht_sq, hdiff_eq⟩
      rw [hSk, hdiff_eq, norm_sq_inv_sqrt_smul_one_single_ec hp hsa_pos t,
        div_le_div_iff₀ hL₂_pos hsa_pos]
      exact mul_le_mul ht_sq hsa_le hsa_pos.le (sq_nonneg t)
    rw [centroidSepSq_def, dite_eq_left hK]
    exact hdiv.trans (Finset.le_inf' _ _ fun q hq ↦ hpair q.1 q.2 (Finset.mem_filter.mp hq).2)
  let E : Set Ω := {ω | ∀ i : Fin n, |(Z i ω) 0| ≤ B}
  have hPE_compl : P.real Eᶜ ≤ 1 / 20 := by
    have hsub : Eᶜ ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin n)), {ω | B < |(Z i ω) 0|} := by
      intro ω hω
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le,
        Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and] at hω ⊢
      exact hω
    calc P.real Eᶜ
        ≤ P.real (⋃ i ∈ (Finset.univ : Finset (Fin n)), {ω | B < |(Z i ω) 0|}) :=
          measureReal_mono hsub (measure_ne_top P _)
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)), P.real {ω | B < |(Z i ω) 0|} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin n)), 2 * Real.exp (-s) :=
          Finset.sum_le_sum fun i _ ↦ measureReal_abs_coord_stdGaussian_gt_le (hZ i) hs_pos.le
      _ = (n : ℝ) * (2 * (40 * (n : ℝ))⁻¹) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, s,
            Real.exp_neg, Real.exp_log (by positivity : 0 < 40 * (n : ℝ))]
      _ = 1 / 20 := by
          have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          field_simp [hn_ne]; norm_num
  let Good : Set Ω :=
    {ω | ∀ k l' l : Fin 3, k ≠ l → l' ≠ l → k ≠ l' → ∀ j ∈ clusterFiber z l',
      (‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin
          (sampleMean (clusterFiber z) (gmmSample z μ Sigma Z ω) l -
            gmmSample z μ Sigma Z ω j)‖ ^ 2 + Real.log (Sigma l).det) -
      (‖(CFC.sqrt (Sigma l'))⁻¹.toEuclideanLin
          (sampleMean (clusterFiber z) (gmmSample z μ Sigma Z ω) l' -
            gmmSample z μ Sigma Z ω j)‖ ^ 2 + Real.log (Sigma l').det) -
      (2 / ((clusterFiber z l).card : ℝ)) *
        |withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k l j| ≥
      (beta / covRatioOpNorm Sigma) *
          ‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 +
        (((clusterFiber z l).card : ℝ)⁻¹ + ((clusterFiber z l').card : ℝ)⁻¹) * (p : ℝ) -
        centerSepResidual z μ Sigma l' l}
  have hsub_compl : Good ⊆ Eᶜ := fun ω hω hE ↦ by
    have hgmm : gmmSample z μ Sigma Z ω =
        fun i ↦ μ (z i) + (CFC.sqrt (Sigma (z i))).toEuclideanLin (Z i ω) :=
      funext fun i ↦ gmmSample_apply z μ Sigma Z ω i
    exact sep_abs_fail_on_bounded_noise hm₀_ge hB_nn hd_ge_dMin (fun i ↦ Z i ω) hE
      fun k l' l h1 h2 h3 j hj ↦ by
        simpa only [hgmm, show (p : ℝ) = 1 from Nat.cast_one] using hω k l' l h1 h2 h3 j hj
  have hprob_le : P.real Good ≤ 1 / 20 :=
    (measureReal_mono hsub_compl (measure_ne_top P _)).trans hPE_compl
  have hlt_bound : (1 / 20 : ℝ) < 1 - C * (3 : ℝ) ^ 3 * (n : ℝ) ^ (-delta) := by
    have hm₀_ge_C : 270 * max C 0 ≤ (m₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 20 (Nat.ceil (270 * max C 0)))
    have hn_eq : (n : ℝ) ^ (-delta) = (3 * (m₀ : ℝ))⁻¹ := by
      rw [show delta = 1 by rfl, Real.rpow_neg_one]; push_cast [n]; rfl
    have hC_le : C * (3 : ℝ) ^ 3 * (n : ℝ) ^ (-delta) ≤ 1 / 30 := by
      rw [hn_eq]
      have h1 : C * (3 : ℝ) ^ 3 * (3 * (m₀ : ℝ))⁻¹ ≤
          (max C 0) * (3 : ℝ) ^ 3 * (3 * (m₀ : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 0) (by norm_num))
          (by positivity)
      have h2 : (max C 0) * (3 : ℝ) ^ 3 * (3 * (m₀ : ℝ))⁻¹ ≤ 1 / 30 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
      linarith
    linarith
  have hm_ge : 4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z := by
    rw [hm]; exact (by norm_num [delta] : _ ≤ (16 : ℝ)).trans (by exact_mod_cast (by omega))
  refine ⟨p, n, 3, z, μ, Sigma, delta, beta, eta, Ω, mΩ, P, Z, hp, by omega, hK, hSigma,
    by rw [hM]; norm_num [L₂], by norm_num [delta], by norm_num [delta], by norm_num [beta],
    by norm_num [beta], by norm_num [eta], by norm_num [eta], hm_ge, hsep, ?_, ?_, hindep, hZ,
    hprob_le, lt_of_le_of_lt hprob_le hlt_bound⟩
  · rw [hM, hm, ← hS₁_eq]; linarith [le_max_left S₁ S₂]
  · rw [hM, ← hS₂_eq]; linarith [le_max_right S₁ S₂]

end LemmaSepa1Counterexamples

/-! ### 5. Per-Layer Non-Uniqueness Without Covariance Separation -/

section IsotropicNonUniqueness

private lemma kmeansSDPObjective_add_right {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    kmeansSDPObjective A (B + C) = kmeansSDPObjective A B + kmeansSDPObjective A C := by
  simp only [kmeansSDPObjective_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private lemma kmeansSDPObjective_zero_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    kmeansSDPObjective A 0 = 0 := by
  simp [kmeansSDPObjective_apply]

/-- **Per-layer non-uniqueness without covariance separation**: for `p = 1`, `n = 4`, `K = 2`,
balanced partition `z = ![0, 0, 1, 1]`, and equal isotropic covariances `Sigma = ![1, 1]`
(so `klDivEigRatio (Sigma k) (Sigma l) = 0` for all `k, l`), the collapsed matrix family
`Ztilde = ![clusterLiftedMatrix (clusterFiber z) 0 + clusterLiftedMatrix (clusterFiber z) 1, 0]` is
LA-SDP feasible, strictly distinct from `clusterLiftedMatrix (clusterFiber z)`, sums to
`liftedPartitionMatrix (clusterFiber z)`, and achieves the exact same LA-SDP objective for every
data sample `X : Fin 4 → EuclideanSpace ℝ (Fin 1)`. -/
theorem errata_per_layer_isotropic_nonunique
    (X : Fin 4 → EuclideanSpace ℝ (Fin 1)) :
    let z : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    let Sigma : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![1, 1]
    let Ztilde : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ :=
      ![clusterLiftedMatrix (clusterFiber z) 0 + clusterLiftedMatrix (clusterFiber z) 1, 0]
    IsLASDPFeasible 4 2 Ztilde ∧
      Ztilde ≠ clusterLiftedMatrix (clusterFiber z) ∧
      ∑ k : Fin 2, Ztilde k = liftedPartitionMatrix (clusterFiber z) ∧
      lasdpObjective (fun m ↦ laSimMatrix (Sigma m) X) Ztilde =
        lasdpObjective (fun m ↦ laSimMatrix (Sigma m) X)
          (clusterLiftedMatrix (clusterFiber z)) := by
  intro z Sigma Ztilde
  have hne : ∀ k : Fin 2, (clusterFiber z k).Nonempty := fun k ↦ by
    fin_cases k
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
  have hsum : ∑ k : Fin 2, Ztilde k = liftedPartitionMatrix (clusterFiber z) := by
    rw [Fin.sum_univ_two, liftedPartitionMatrix_def, Fin.sum_univ_two]
    simp [Ztilde]
  have hfeas : IsLASDPFeasible 4 2 Ztilde := by
    refine ⟨fun k ↦ ?_, ?_, ?_, fun k i j ↦ ?_⟩
    · fin_cases k
      · exact (posSemidef_clusterLiftedMatrix (clusterFiber z) 0).add
          (posSemidef_clusterLiftedMatrix (clusterFiber z) 1)
      · exact Matrix.PosSemidef.zero
    · rw [Fin.sum_univ_two]
      simp [Ztilde, Matrix.trace_add, trace_clusterLiftedMatrix_of_nonempty (hne 0),
        trace_clusterLiftedMatrix_of_nonempty (hne 1)]
      norm_num
    · rw [hsum]
      exact liftedPartitionMatrix_mulVec_ones (isLabelPartition_fiber z)
    · fin_cases k
      · exact add_nonneg (clusterLiftedMatrix_nonneg (clusterFiber z) 0 i j)
          (clusterLiftedMatrix_nonneg (clusterFiber z) 1 i j)
      · exact le_rfl
  have hne_mat : Ztilde ≠ clusterLiftedMatrix (clusterFiber z) := by
    intro heq
    have h122 := congrFun (congrFun (congrFun heq 1) 2) 2
    have hm2 : (2 : Fin 4) ∈ clusterFiber z 1 := by decide
    have hcard_ne : ((clusterFiber z 1).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (hne 1).card_ne_zero
    simp only [Ztilde, Matrix.cons_val_one, clusterLiftedMatrix_apply,
      hm2, and_self, ↓reduceIte] at h122
    exact inv_ne_zero hcard_ne h122.symm
  have hobj : lasdpObjective (fun m ↦ laSimMatrix (Sigma m) X) Ztilde =
      lasdpObjective (fun m ↦ laSimMatrix (Sigma m) X)
        (clusterLiftedMatrix (clusterFiber z)) := by
    rw [lasdpObjective_apply, lasdpObjective_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Ztilde, Sigma, Matrix.cons_val_zero, Matrix.cons_val_one,
      kmeansSDPObjective_add_right, kmeansSDPObjective_zero_right, add_zero]
  exact ⟨hfeas, hne_mat, hsum, hobj⟩

end IsotropicNonUniqueness

end Papers.arxiv_2209_15097

end
