module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harshvardhan, Avishek Ghosh, and Arya
   Mazumdar, "An Improved Algorithm for Clustered Federated Learning", arXiv:2210.11538 (v1),
   https://arxiv.org/abs/2210.11538v1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11538.ErrataModels

/-!
# Counterexamples and Source Discrepancy Witnesses for `arXiv:2210.11538v1` (Part III)

Constructs explicit, compiling Lean 4 counterexamples on genuine `IsRegularSampleLoss`,
`IsBoundedClosedConvex`, `IsClusteringStructure`, and `globalMeasure` / `Measure.pi` models for
the `lem:cluster_recover`, `lem:merge_error`, and `lem:recluster` discrepancies in
`proof.tex` (with `prop:lin_reg`, `lem:conv_node`, and `thm:init`
in `Errata.lean`, `lem:trmean` and `lem:cluster_conv` in `ErrataConvergence.lean`, and related
refinement/convergence discrepancies documented in `ErrataRefine.lean`, `ErrataConvergenceThm.lean`,
and `README.md`):

1. **Lemma `lem:cluster_recover` (`proof.tex:261–266`)**:
   `erratum_lem_cluster_recover_counterexample` shows that under all conditions of `thm:init`
   together with `t = minClusterSize CStar > 0`, a constant-size Rademacher cluster outlier at
   `n = 4` breaks cluster-label recovery with probability at least `3 / 16`, exceeding
   `(m / c_min) * exp(-a₁ * c_min)`.
2. **Lemma `lem:merge_error` (`proof.tex:279–284`)**:
   `erratum_lem_merge_error_counterexample` shows that under both side-condition variants
   (`proof.tex:280` and `theoretical_results.tex:67`), a large coordinate Lipschitz constant
   `L̂ = 2 + 8 √n` causes `mergeClusters` (and `refineStep`) to merge distinct clusters with
   probability at least `9 / 1024`, exceeding `(4 * d * m / t) * exp(-a₃' * n * Δ' / (2 * L̂))`.
3. **Lemma `lem:recluster` (`proof.tex:288–293`)**:
   `erratum_lem_recluster_counterexample` shows under both side conditions that `recluster` (and
   `refineStep`) moves a Rademacher client across clusters with probability at least `3 / 32`,
   exceeding `4 * d * (m / t) * exp(-a₃'' * n * Δ' / (2 * L̂)) + m * (p / m) ^ γ₂` for every
   `γ₂ ∈ (1, 2 - μ * B / (2 * Δ))`.

## Main declarations

* `Papers.arxiv_2210_11538.erratum_lem_cluster_recover_counterexample`,
  `Papers.arxiv_2210_11538.erratum_lem_merge_error_counterexample`,
  `Papers.arxiv_2210_11538.erratum_lem_recluster_counterexample`.

## Source correspondence

* `proof.tex`: Appendix D.
* `theoretical_results.tex`: side conditions for `\label{thm:init}`
  and `\label{thm:refine}`.

## Formalization Notes

See `Papers/arxiv_2210_11538/README.md` (`## Refuted Key Results` and `## Formalization Notes`),
`Papers/arxiv_2210_11538/Errata.lean`, `Papers/arxiv_2210_11538/ErrataConvergence.lean`,
`Papers/arxiv_2210_11538/ErrataRefine.lean`, and
`Papers/arxiv_2210_11538/ErrataConvergenceThm.lean`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Optimization ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2210_11538

/-! ### 1. Erratum 4: `lem:cluster_recover` (`proof.tex:261–266`) -/

section LemClusterRecover

/-- Counterexample to Lemma `lem:cluster_recover` (`proof.tex:261–266`): for every `b₁, a₁ > 0`,
there exists a genuine 1D, 2-cluster (`C = 2 > 1`) `IsRegularSampleLoss` system with
`t = minClusterSize CStar > 0`, `0 < η ≤ 1 / L`, `ε₁ < thresh < ε₂`, and `0 < Δ` satisfying
the `thm:init` side condition `(n^{2/3} Δ^{4/3}) / (D^{2/3} L̂^{2/3}) ≤ b₁ d`, where
`(m / c_min) * exp(-a₁ * c_min) < Pr[∃ c, cluster c has no active proxy in oneShotCluster]`. -/
theorem erratum_lem_cluster_recover_counterexample
    (b₁ a₁ : ℝ) (hb₁ : 0 < b₁) (ha₁ : 0 < a₁) :
    ∃ (d m C : ℕ) (_ : NeZero d) (_ : NeZero m) (_ : NeZero C)
      (𝒲 : Set (EuclideanSpace ℝ (Fin d))) (μ L D ε₁ ε₂ thresh η : ℝ)
      (Lcoord : Fin d → ℝ)
      (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
      (gradF : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
      (𝒟 : Fin m → Measure ℝ) (_ : ∀ i, IsProbabilityMeasure (𝒟 i))
      (n : Fin m → ℕ) (CStar : Fin m → Fin C) (t T : ℕ)
      (w₀ : EuclideanSpace ℝ (Fin d)),
      1 < C ∧
      IsRegularSampleLoss 𝒲 μ L Lcoord f gradF ∧
      IsBoundedClosedConvex 𝒲 D ∧
      0 < minSampleSize n ∧
      0 < euclidLipNorm Lcoord ∧
      IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂ ∧
      ε₁ < thresh ∧ thresh < ε₂ ∧
      0 < t ∧ t = minClusterSize CStar ∧
      0 < η ∧ η ≤ 1 / L ∧ w₀ ∈ 𝒲 ∧
      let Δ : ℝ := (μ / 2) * (min (thresh - ε₁) (ε₂ - thresh) / 2 -
        (1 - μ * η) ^ ((T : ℝ) / 2) * D)
      0 < Δ ∧
      ((minSampleSize n : ℝ) ^ ((2 : ℝ) / 3) * Δ ^ ((4 : ℝ) / 3)) /
        (D ^ ((2 : ℝ) / 3) * euclidLipNorm Lcoord ^ ((2 : ℝ) / 3)) ≤ b₁ * (d : ℝ) ∧
      ((m : ℝ) / (minClusterSize CStar : ℝ)) * Real.exp (-a₁ * (minClusterSize CStar : ℝ)) <
        (globalMeasure 𝒟 n).real {samp |
          ∃ c : Fin C, ¬ ∃ a ∈ activeClusters
              (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀)),
            IsClusterLabel
              (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀))
              CStar (some a) c} := by
  classical
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((12 : ℝ) / a₁ + 2)
  let K : ℕ := max K₀ 2
  have hK_ge2 : 2 ≤ K := le_max_right _ _
  have hK_pos : 0 < K := by omega
  have ha₁K : 12 < a₁ * (K : ℝ) := by
    have hK_gt : 12 / a₁ < (K : ℝ) := by
      have : (K₀ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
      linarith
    exact (div_lt_iff₀ ha₁).mp hK_gt |>.trans_eq (mul_comm _ _)
  have hexp_K : 2 * Real.exp (-a₁ * (K : ℝ)) < 3 / 16 := by
    have hle := real_exp_neg_le_inv_of_pos (show 0 < a₁ * (K : ℝ) by linarith)
    have hinv : 1 / (a₁ * (K : ℝ)) < 1 / 12 := one_div_lt_one_div_of_lt (by norm_num) ha₁K
    rw [neg_mul]; linarith
  obtain ⟨D₀_nat, hD₀_nat⟩ := exists_nat_gt ((4 : ℝ) / b₁ + 2)
  let D₀ : ℝ := (D₀_nat : ℝ)
  have hD₀_ge2 : 2 ≤ D₀ := by dsimp only [D₀]; linarith [show (0 : ℝ) < 4 / b₁ by positivity]
  have hD₀_inv : 4 / D₀ < b₁ :=
    (div_lt_iff₀ (by linarith : 0 < D₀)).mpr
      ((div_lt_iff₀ hb₁).mp (by dsimp only [D₀]; linarith) |>.trans_eq (mul_comm _ _))
  let m : ℕ := 2 * K
  have : NeZero m := ⟨by omega⟩
  let 𝒲 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 D₀
  let Lcoord : Fin 1 → ℝ := fun _ ↦ D₀ + 1
  let zVal : Fin m → ℝ := fun i ↦ if i.1 < K then 0 else 1 / 4
  let 𝒟 : Fin m → Measure ℝ := fun i ↦
    if i.1 = 0 then TauCeti.Probability.rademacherMeasure else Measure.dirac (zVal i)
  have h𝒟_prob : ∀ i : Fin m, IsProbabilityMeasure (𝒟 i) := fun i ↦ by
    dsimp only [𝒟]; split_ifs <;> infer_instance
  let n : Fin m → ℕ := fun _ ↦ 4
  let CStar : Fin m → Fin 2 := fun i ↦ if i.1 < K then 0 else 1
  have hreg : IsRegularSampleLoss 𝒲 1 1 Lcoord (lqLoss 1) (lqGrad 1) :=
    isRegularSampleLoss_lqLoss (by linarith) one_pos le_rfl (by linarith)
  have h𝒲 := isBoundedClosedConvex_closedBall (d := 1) (D₀ := D₀) (by linarith)
  have hn_min : minSampleSize n = 4 := by
    rw [minSampleSize_def]
    rcases Finset.mem_image.mp (Finset.min'_mem _ (Finset.univ_nonempty.image n)) with ⟨_, _, hi⟩
    exact hi.symm
  have hLhat_eq : euclidLipNorm Lcoord = D₀ + 1 := by
    rw [euclidLipNorm_def, Fin.sum_univ_one]
    simp [Lcoord, Real.sqrt_sq (by linarith : 0 ≤ D₀ + 1)]
  have hLhat_pos : 0 < euclidLipNorm Lcoord := by rw [hLhat_eq]; linarith
  have hcmin : minClusterSize CStar = K := minClusterSize_two_split (by omega) (by omega)
  have hcl0_card : (clusterNodes CStar 0).card = K := by
    have heq : clusterNodes CStar 0 =
        Finset.univ.image (fun r : Fin K ↦ (⟨r.1, by omega⟩ : Fin m)) := by
      ext i; simp only [mem_clusterNodes_iff, Finset.mem_image, Finset.mem_univ, true_and, CStar]
      constructor
      · intro hi
        by_cases hK' : i.1 < K
        · exact ⟨⟨i.1, hK'⟩, Fin.ext rfl⟩
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hK')] at hi; exact absurd hi (by decide)
      · rintro ⟨r, rfl⟩; simp [r.2]
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦
      Fin.ext (by simpa using congrArg Fin.val h)), Finset.card_fin]
  have hnode : ∀ i : Fin m, nodeMinimizer (lqLoss 1) 𝒟 𝒲 i =
      if i.1 < K then 0 else ofCoord ![1 / 4] := fun i ↦ by
    rw [nodeMinimizer_def]
    have hint : ∫ z, clamp1 z ∂(𝒟 i) = zVal i := by
      dsimp only [𝒟, zVal]
      by_cases hi0 : i.1 = 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi0 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : i.1 < K) h),
          TauCeti.Probability.integral_rademacherMeasure,
          clamp1_eq_self (by norm_num), clamp1_eq_self (by norm_num)]
        norm_num
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi0), integral_dirac]
        split_ifs <;> exact clamp1_eq_self (by norm_num)
    have hF : popLoss (lqLoss 1) 𝒟 i =
        fun w ↦ ((1 : ℝ) / 2) * ‖w‖ ^ 2 - zVal i * coord w 0 := by
      ext w; rw [popLoss_lqLoss 𝒟 1 i w, hint]
    rw [hF]
    by_cases hiK : i.1 < K
    · have hz0 : zVal i = 0 := ite_eq_left_iff.mpr fun h ↦ absurd hiK h
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hiK h), hz0,
        argminOn_quad_interior one_pos (by simp; linarith)]
      ext k; fin_cases k; simp
    · have hz1 : zVal i = 1 / 4 := ite_eq_right_iff.mpr fun h ↦ absurd h hiK
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hiK), hz1,
        argminOn_quad_interior one_pos (by
          rw [div_one, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith), div_one]
  have hclust : IsClusteringStructure (nodeMinimizer (lqLoss 1) 𝒟 𝒲) CStar 0 (1 / 4) := by
    refine ⟨le_rfl, by norm_num, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [hnode i, hnode j]
      by_cases hiK : i.1 < K <;> by_cases hjK : j.1 < K
      · simp [hiK, hjK]
      · exfalso; simp [CStar, hiK, hjK] at hij
      · exfalso; simp [CStar, hiK, hjK] at hij
      · simp [hiK, hjK]
    · rw [hnode i, hnode j]
      by_cases hiK : i.1 < K <;> by_cases hjK : j.1 < K
      · exfalso; simp [CStar, hiK, hjK] at hij
      · simp [hiK, hjK, norm_ofCoord_one]
      · simp [hiK, hjK, norm_ofCoord_one]
      · exfalso; simp [CStar, hiK, hjK] at hij
  have hΔ_eq : ((1 : ℝ) / 2) * (min (1 / 8 - 0) (1 / 4 - 1 / 8) / 2 -
      (1 - 1 * 1) ^ (((1 : ℕ) : ℝ) / 2) * (2 * D₀)) = 1 / 32 := by
    norm_num [Real.zero_rpow]
  have hside : ((minSampleSize n : ℝ) ^ ((2 : ℝ) / 3) * (1 / 32 : ℝ) ^ ((4 : ℝ) / 3)) /
      ((2 * D₀) ^ ((2 : ℝ) / 3) * euclidLipNorm Lcoord ^ ((2 : ℝ) / 3)) ≤ b₁ * (1 : ℝ) := by
    rw [hn_min, hLhat_eq]
    have hnum_le : ((4 : ℝ) ^ ((2 : ℝ) / 3) * (1 / 32 : ℝ) ^ ((4 : ℝ) / 3)) ≤ 4 := by
      have h1 : (4 : ℝ) ^ ((2 : ℝ) / 3) ≤ 4 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (2 : ℝ) / 3 ≤ 1)).trans_eq
          (Real.rpow_one 4)
      have h2 : (1 / 32 : ℝ) ^ ((4 : ℝ) / 3) ≤ 1 :=
        Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
      nlinarith [show (0 : ℝ) ≤ (4 : ℝ) ^ ((2 : ℝ) / 3) by positivity,
        show (0 : ℝ) ≤ (1 / 32 : ℝ) ^ ((4 : ℝ) / 3) by positivity]
    have hden_ge : D₀ ≤ (2 * D₀) ^ ((2 : ℝ) / 3) * (D₀ + 1) ^ ((2 : ℝ) / 3) := by
      have h1 : D₀ ^ ((2 : ℝ) / 3) ≤ (2 * D₀) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      have h2 : D₀ ^ ((2 : ℝ) / 3) ≤ (D₀ + 1) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      have h3 : D₀ ≤ D₀ ^ ((2 : ℝ) / 3) * D₀ ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add (by linarith), show (2 / 3 : ℝ) + 2 / 3 = 4 / 3 by norm_num]
        exact (Real.rpow_one D₀).symm.le.trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      exact h3.trans (mul_le_mul h1 h2 (by positivity) (by positivity))
    exact ((div_le_div₀ (by norm_num) hnum_le (by linarith) hden_ge).trans
      hD₀_inv.le).trans_eq (by ring)
  let i0 : Fin m := ⟨0, by omega⟩
  let BigSum : Set ((i : Fin m) → Fin (n i) → ℝ) :=
    {samp | ((4 : ℝ) / 4) < (∑ j : Fin (n i0), samp i0 j) ^ 2}
  let GoodAE : Set ((i : Fin m) → Fin (n i) → ℝ) := {samp |
    (∀ i ∈ ({i0} : Finset (Fin m)), ∀ j : Fin (n i), samp i j = 1 ∨ samp i j = -1) ∧
    (∀ i : Fin m, i ∉ ({i0} : Finset (Fin m)) → ∀ j : Fin (n i), samp i j = zVal i)}
  have hBigSum_prob : (3 / 16 : ℝ) ≤ (globalMeasure 𝒟 n).real BigSum := by
    let E₀ : Set (Fin 4 → ℝ) := {u | ((4 : ℝ) / 4) < (∑ j : Fin 4, u j) ^ 2}
    have hE₀_meas : MeasurableSet E₀ :=
      ((Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_pi_apply j).pow_const 2) measurableSet_Ioi
    have hmp := measurePreserving_eval (fun i' : Fin m ↦ clientMeasure 𝒟 n i') i0
    have heq_real : (globalMeasure 𝒟 n).real BigSum = (clientMeasure 𝒟 n i0).real E₀ := by
      change (globalMeasure 𝒟 n).real (Function.eval i0 ⁻¹' E₀) = (clientMeasure 𝒟 n i0).real E₀
      rw [globalMeasure_def, Measure.real, Measure.real,
        hmp.measure_preimage hE₀_meas.nullMeasurableSet]
    rw [heq_real, clientMeasure_def]
    exact rademacher_pi_sum_paley_zygmund (N := 4) (by norm_num)
  have hGoodAE_real : (3 / 16 : ℝ) ≤ (globalMeasure 𝒟 n).real (BigSum ∩ GoodAE) := by
    have hGc := globalMeasure_posBigSum_compl_null 𝒟 n {i0} zVal
      (fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; dsimp only [𝒟, i0]; simp)
      (fun i hi ↦ by
        have h0 : i.1 ≠ 0 := fun h ↦ hi (Finset.mem_singleton.mpr (Fin.ext h))
        dsimp only [𝒟]; exact ite_eq_right_iff.mpr fun h ↦ absurd h h0)
    exact hBigSum_prob.trans (measureReal_inter_ge_of_compl_null (globalMeasure 𝒟 n) hGc)
  have hgd_eval : ∀ samp : (i : Fin m) → Fin (n i) → ℝ, ∀ i : Fin m,
      localTrainGD 𝒲 (lqGrad 1) n samp 1 1 0 i =
        ofCoord ![(1 / (4 : ℝ)) * ∑ j : Fin 4, clamp1 (samp i j)] := fun samp i ↦ by
    let a : ℝ := (1 / (4 : ℝ)) * ∑ j : Fin 4, clamp1 (samp i j)
    have ha_abs : |a| ≤ 1 := by
      dsimp only [a]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      calc (1 / 4 : ℝ) * |∑ j : Fin 4, clamp1 (samp i j)|
          ≤ (1 / 4 : ℝ) * ∑ j : Fin 4, |clamp1 (samp i j)| :=
            mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)
        _ ≤ (1 / 4 : ℝ) * ∑ _j : Fin 4, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ abs_clamp1_le_one _)
              (by norm_num)
        _ = 1 := by simp
    have hstep : (0 : EuclideanSpace ℝ (Fin 1)) -
        (1 : ℝ) • empGrad (lqGrad 1) n samp i 0 = ofCoord ![a] := by
      dsimp only [n]
      ext k; have hk : k = 0 := Fin.eq_zero k; subst hk
      rw [empGrad_def, coord_sub, coord_zero, one_smul, coord_smul, coord_sum, coord_ofCoord]
      simp only [lqGrad_def, one_smul, zero_sub, coord_neg, coord_ofCoord,
        Matrix.cons_val_zero, Finset.sum_neg_distrib, mul_neg, neg_neg, a]
      norm_num
    rw [localTrainGD_def, Function.iterate_one, projGDStep_def, hstep]
    exact Optimization.metricProj_eq_self
      (by rw [Metric.mem_closedBall, dist_zero_right, norm_ofCoord_one]; linarith)
  have hbad_on : ∀ samp ∈ BigSum ∩ GoodAE,
      ∃ c : Fin 2, ¬ ∃ a ∈ activeClusters
          (oneShotCluster (1 / 8) K (localTrainGD 𝒲 (lqGrad 1) n samp 1 1 0)),
        IsClusterLabel
          (oneShotCluster (1 / 8) K (localTrainGD 𝒲 (lqGrad 1) n samp 1 1 0))
          CStar (some a) c := by
    intro samp ⟨hbig, hg0_all, hgrest⟩
    have hg0 : ∀ j : Fin (n i0), samp i0 j = 1 ∨ samp i0 j = -1 := hg0_all i0 (by simp)
    let wLocal := localTrainGD 𝒲 (lqGrad 1) n samp 1 1 0
    have hw0_coord : 1 / 2 ≤ |coord (wLocal i0) 0| := by
      have hsum_eq : ∑ j : Fin 4, clamp1 (samp i0 j) = ∑ j : Fin 4, samp i0 j :=
        Finset.sum_congr rfl fun j _ ↦ clamp1_eq_self (by
          rcases hg0 j with hj | hj <;> rw [hj] <;> norm_num)
      have h0val : coord (wLocal i0) 0 = (1 / 4 : ℝ) * ∑ j : Fin 4, samp i0 j := by
        dsimp only [wLocal]; rw [hgd_eval samp i0, hsum_eq, coord_ofCoord, Matrix.cons_val_zero]
      rw [h0val, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have hgt1 : (1 : ℝ) < (∑ j : Fin 4, samp i0 j) ^ 2 := by simpa [BigSum, i0, n] using hbig
      rw [Fin.sum_univ_four] at hgt1 ⊢
      rcases hg0 0 with h0 | h0 <;> rcases hg0 1 with h1 | h1 <;>
        rcases hg0 2 with h2 | h2 <;> rcases hg0 3 with h3 | h3 <;>
        rw [h0, h1, h2, h3] at hgt1 ⊢
      all_goals first | (exfalso; ring_nf at hgt1; linarith) | norm_num
    have hw_rest : ∀ i : Fin m, i.1 ≠ 0 →
        wLocal i = if i.1 < K then 0 else ofCoord ![1 / 4] := fun i hi0 ↦ by
      have hgi := hgrest i (fun h ↦ hi0 (by rw [Finset.mem_singleton.mp h]))
      dsimp only [wLocal]; rw [hgd_eval samp i]
      have havg : (1 / (4 : ℝ)) * ∑ j : Fin 4, clamp1 (samp i j) = zVal i := by
        have hpt : ∀ j : Fin 4, clamp1 (samp i j) = zVal i := fun j ↦ by
          rw [hgi j]; dsimp only [zVal]; split_ifs <;> exact clamp1_eq_self (by norm_num)
        simp [hpt]
      rw [havg]
      by_cases hiK : i.1 < K
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hiK h),
          show zVal i = 0 from ite_eq_left_iff.mpr (fun h ↦ absurd hiK h)]
        ext k; fin_cases k; simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hiK),
          show zVal i = 1 / 4 from ite_eq_right_iff.mpr (fun h ↦ absurd h hiK)]
    let Q : Fin m → Fin 3 := fun i ↦ if i.1 = 0 then 0 else if i.1 < K then 1 else 2
    have hQ0 : Q i0 = 0 := rfl
    have hQ1 : ∀ x : Fin m, x.1 ≠ 0 → x.1 < K → Q x = 1 := fun x hx0 hxK ↦ by
      dsimp only [Q]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx0), ite_eq_left_iff.mpr (fun h ↦ absurd hxK h)]
    have hQ2 : ∀ x : Fin m, ¬ x.1 < K → Q x = 2 := fun x hxK ↦ by
      dsimp only [Q]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hxK)]
    have hQ : ∀ u v : Fin m, u ≠ v → (Q u = Q v ↔ thresholdAdj (1 / 8) wLocal u v) := by
      intro u v huv; rw [thresholdAdj_iff]
      have h0_far : ∀ x : ℝ, |x| ≤ 1 / 4 →
          (1 / 8 : ℝ) < ‖wLocal i0 - ofCoord ![x]‖ := fun x hx ↦ by
        rw [← abs_coord_one_eq_norm, coord_sub, coord_ofCoord, Matrix.cons_val_zero]
        linarith [abs_sub_abs_le_abs_sub (coord (wLocal i0) 0) x]
      have h0_far0 : (1 / 8 : ℝ) < ‖wLocal i0‖ := by
        simpa [show ofCoord ![(0 : ℝ)] = 0 by ext k; fin_cases k; simp] using
          h0_far 0 (by norm_num)
      have h0_far14 : (1 / 8 : ℝ) < ‖wLocal i0 - ofCoord ![1 / 4]‖ :=
        h0_far (1 / 4) (by norm_num)
      have hmid_far : ‖(0 : EuclideanSpace ℝ (Fin 1)) - ofCoord ![1 / 4]‖ = 1 / 4 := by
        rw [zero_sub, norm_neg, norm_ofCoord_one]; norm_num
      by_cases hu0 : u.1 = 0 <;> by_cases hv0 : v.1 = 0
      · exact absurd (Fin.ext (hu0.trans hv0.symm)) huv
      · have hu_eq : u = i0 := Fin.ext hu0
        rw [hu_eq, hQ0, hw_rest v hv0]
        by_cases hvK : v.1 < K
        · rw [hQ1 v hv0 hvK, ite_eq_left_iff.mpr (fun h ↦ absurd hvK h), sub_zero]
          exact ⟨fun h ↦ absurd h (by decide), fun ⟨_, h⟩ ↦ absurd h h0_far0.not_ge⟩
        · rw [hQ2 v hvK, ite_eq_right_iff.mpr (fun h ↦ absurd h hvK)]
          exact ⟨fun h ↦ absurd h (by decide), fun ⟨_, h⟩ ↦ absurd h h0_far14.not_ge⟩
      · have hv_eq : v = i0 := Fin.ext hv0
        rw [hv_eq, hQ0, hw_rest u hu0]
        by_cases huK : u.1 < K
        · rw [hQ1 u hu0 huK, ite_eq_left_iff.mpr (fun h ↦ absurd huK h), zero_sub, norm_neg]
          exact ⟨fun h ↦ absurd h (by decide), fun ⟨_, h⟩ ↦ absurd h h0_far0.not_ge⟩
        · rw [hQ2 u huK, ite_eq_right_iff.mpr (fun h ↦ absurd h huK),
            norm_sub_rev (ofCoord ![1 / 4])]
          exact ⟨fun h ↦ absurd h (by decide), fun ⟨_, h⟩ ↦ absurd h h0_far14.not_ge⟩
      · rw [hw_rest u hu0, hw_rest v hv0]
        by_cases huK : u.1 < K <;> by_cases hvK : v.1 < K
        · rw [hQ1 u hu0 huK, hQ1 v hv0 hvK, ite_eq_left_iff.mpr (fun h ↦ absurd huK h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hvK h)]; simp [huv]
        · rw [hQ1 u hu0 huK, hQ2 v hvK, ite_eq_left_iff.mpr (fun h ↦ absurd huK h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hvK), hmid_far]; norm_num
        · rw [hQ2 u huK, hQ1 v hv0 hvK, ite_eq_right_iff.mpr (fun h ↦ absurd h huK),
            ite_eq_left_iff.mpr (fun h ↦ absurd hvK h), norm_sub_rev (ofCoord ![1 / 4]) 0,
            hmid_far]; norm_num
        · rw [hQ2 u huK, hQ2 v hvK, ite_eq_right_iff.mpr (fun h ↦ absurd h huK),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hvK)]; simp [huv]
    have hP := (@optCorrCluster_eq_of_zero_cost (Fin m) (Fin 3) _ _
      (thresholdAdj (1 / 8) wLocal) (Classical.decRel _) Q hQ).1
    let P := @optCorrCluster (Fin m) _ _ (thresholdAdj (1 / 8) wLocal) (Classical.decRel _)
    have hP_card0 : (clusterNodes P (P i0)).card < K := by
      have hsub : clusterNodes P (P i0) = {i0} := by
        ext j; rw [mem_clusterNodes_iff, Finset.mem_singleton, hP j i0, hQ0]
        refine ⟨fun hj ↦ ?_, fun h ↦ by rw [h]; rfl⟩
        by_cases hj0 : j.1 = 0
        · exact Fin.ext hj0
        · by_cases hjK : j.1 < K
          · rw [hQ1 j hj0 hjK] at hj; exact absurd hj (by decide)
          · rw [hQ2 j hjK] at hj; exact absurd hj (by decide)
      rw [hsub, Finset.card_singleton]; exact hK_ge2
    have hP_card_mid : ∀ i : Fin m, i.1 ≠ 0 → i.1 < K → (clusterNodes P (P i)).card < K := by
      intro i hi0 hiK
      have hsub : clusterNodes P (P i) ⊆ clusterNodes CStar 0 \ {i0} := by
        intro j hj; rw [mem_clusterNodes_iff, hP j i, hQ1 i hi0 hiK] at hj
        by_cases hj0 : j.1 = 0
        · have hj_eq : j = i0 := Fin.ext hj0
          rw [hj_eq, hQ0] at hj; exact absurd hj (by decide)
        · by_cases hjK : j.1 < K
          · exact Finset.mem_sdiff.mpr ⟨by simp [mem_clusterNodes_iff, CStar, hjK],
              fun hji0 ↦ hj0 (by rw [Finset.mem_singleton.mp hji0])⟩
          · rw [hQ2 j hjK] at hj; exact absurd hj (by decide)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
          (by simp [mem_clusterNodes_iff, CStar, i0, hK_pos])),
        hcl0_card, Finset.card_singleton] at hle
      omega
    refine ⟨0, ?_⟩
    rintro ⟨a, ha_act, ha_lbl⟩
    rcases mem_activeClusters_iff.mp ha_act with ⟨i, hi_eq⟩
    rw [oneShotCluster_def] at hi_eq; dsimp only at hi_eq
    split_ifs at hi_eq with hK_le
    have hPi : P i = a := Option.some.inj hi_eq
    have hi_geK : K ≤ i.1 := by
      by_contra hlt
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = i0 := Fin.ext hi0
        rw [hi_eq] at hK_le; exact absurd hK_le (not_le_of_gt hP_card0)
      · exact absurd hK_le (not_le_of_gt (hP_card_mid i hi0 (by omega)))
    have hcl_sub : ∀ j ∈ clusterNodes (oneShotCluster (1 / 8) K wLocal) (some a),
        CStar j = 1 := by
      intro j hj
      rw [oneShotCluster_clusterNodes_eq (1 / 8) K wLocal (hPi ▸ hK_le),
        mem_clusterNodes_iff, ← hPi, hP j i, hQ2 i (by omega)] at hj
      by_cases hjK : j.1 < K
      · by_cases hj0 : j.1 = 0
        · have hj_eq : j = i0 := Fin.ext hj0
          rw [hj_eq, hQ0] at hj; exact absurd hj (by decide)
        · rw [hQ1 j hj0 hjK] at hj; exact absurd hj (by decide)
      · simp [CStar, hjK]
    have hfilt_empty : (clusterNodes (oneShotCluster (1 / 8) K wLocal) (some a)).filter
        (fun j ↦ CStar j = 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j hj ↦ by rw [hcl_sub j hj]; decide
    rw [isClusterLabel_iff, hfilt_empty, Finset.card_empty, mul_zero] at ha_lbl
    omega
  refine ⟨1, m, 2, inferInstance, inferInstance, inferInstance, 𝒲, 1, 1, 2 * D₀, 0, 1 / 4,
    1 / 8, 1, Lcoord, lqLoss 1, lqGrad 1, 𝒟, h𝒟_prob, n, CStar, K, 1, 0,
    by norm_num, hreg, h𝒲, ?_, hLhat_pos, hclust, by norm_num, by norm_num, hK_pos, hcmin.symm,
    zero_lt_one, (by norm_num : (1 : ℝ) ≤ 1 / 1), ?_, ?_, ?_, ?_⟩
  · rw [hn_min]; norm_num
  · rw [Metric.mem_closedBall, dist_zero_right, norm_zero]; linarith
  · rw [hΔ_eq]; positivity
  · rw [hΔ_eq, Nat.cast_one]; exact hside
  · rw [hcmin]
    have hmK : ((m : ℝ) / (K : ℝ)) = 2 := by
      dsimp only [m]; push_cast; field_simp [(Nat.cast_pos.mpr hK_pos).ne']
    rw [hmK]
    have hmono : (globalMeasure 𝒟 n).real (BigSum ∩ GoodAE) ≤
        (globalMeasure 𝒟 n).real {samp |
          ∃ c : Fin 2, ¬ ∃ a ∈ activeClusters
              (oneShotCluster (1 / 8) K (localTrainGD 𝒲 (lqGrad 1) n samp 1 1 0)),
            IsClusterLabel
              (oneShotCluster (1 / 8) K (localTrainGD 𝒲 (lqGrad 1) n samp 1 1 0))
              CStar (some a) c} :=
      measureReal_mono hbad_on (measure_ne_top _ _)
    linarith [hexp_K, hGoodAE_real, hmono]

end LemClusterRecover

/-! ### 2. Errata 5–6: `lem:merge_error` and `lem:recluster` (`proof.tex:279–293`) -/

section LemMergeAndRecluster

private lemma mergeClusters_fst_all_eq_of_const_omega {d m : ℕ}
    (𝒞' : Fin m → Option (Fin m)) (ω : Fin m → EuclideanSpace ℝ (Fin d))
    (v₀ : EuclideanSpace ℝ (Fin d)) {thresh : ℝ} (hthresh : 0 ≤ thresh)
    {t : ℕ} (ht : t ≤ m)
    (hsome : ∀ i : Fin m, ∃ a, 𝒞' i = some a)
    (hconst : ∀ a ∈ activeClusters 𝒞', ω a = v₀) :
    ∀ i j : Fin m, (mergeClusters 𝒞' ω thresh t).1 i = (mergeClusters 𝒞' ω thresh t).1 j ∧
      (mergeClusters 𝒞' ω thresh t).1 i ≠ none := by
  classical
  let active := activeClusters 𝒞'
  let adj : active → active → Prop := fun u v ↦ thresholdAdj thresh (fun x : active ↦ ω x.1) u v
  let P := @optCorrCluster active _ _ adj (Classical.decRel _)
  let groupOf : active → Finset (Fin m) :=
    fun u ↦ (Finset.univ.filter (fun v : active ↦ P v = P u)).image Subtype.val
  let mergedClients : active → Finset (Fin m) :=
    fun u ↦ (groupOf u).biUnion (fun c ↦ clusterNodes 𝒞' (some c))
  let repOf : active → Fin m :=
    fun u ↦ (groupOf u).min' ⟨u.1, Finset.mem_image.mpr ⟨u, by simp, rfl⟩⟩
  have hQ : ∀ u v : active, u ≠ v → ((0 : Fin 1) = (0 : Fin 1) ↔ adj u v) := by
    intro u v huv
    simp only [true_iff, adj, thresholdAdj_iff, hconst u.1 u.2, hconst v.1 v.2, sub_self,
      norm_zero]
    exact ⟨huv, hthresh⟩
  have hP := (@optCorrCluster_eq_of_zero_cost active (Fin 1) _ _ adj (Classical.decRel _)
    (fun _ ↦ (0 : Fin 1)) hQ).1
  have hP_all : ∀ u v : active, P u = P v := fun u v ↦ (hP u v).mpr rfl
  have hgroup_eq : ∀ u v : active, groupOf u = groupOf v := fun u v ↦ by
    dsimp only [groupOf]
    simp_rw [hP_all u v]
  have hrep_eq : ∀ u v : active, repOf u = repOf v := fun u v ↦ by
    dsimp only [repOf]
    simp_rw [hgroup_eq u v]
  have hmc_univ : ∀ u : active, mergedClients u = Finset.univ := fun u ↦ by
    ext k
    simp only [mergedClients, Finset.mem_biUnion, Finset.mem_univ, iff_true, mem_clusterNodes_iff]
    obtain ⟨a, ha⟩ := hsome k
    have ha_act : a ∈ active := mem_activeClusters_iff.mpr ⟨k, ha⟩
    refine ⟨a, Finset.mem_image.mpr ⟨⟨a, ha_act⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_all _ _⟩, rfl⟩, ha⟩
  have hmc_ge : ∀ u : active, t ≤ (mergedClients u).card := fun u ↦ by
    rw [hmc_univ u, Finset.card_univ, Fintype.card_fin]
    exact ht
  intro i j
  obtain ⟨aᵢ, haᵢ⟩ := hsome i
  obtain ⟨aⱼ, haⱼ⟩ := hsome j
  have haᵢ_act : aᵢ ∈ active := mem_activeClusters_iff.mpr ⟨i, haᵢ⟩
  have haⱼ_act : aⱼ ∈ active := mem_activeClusters_iff.mpr ⟨j, haⱼ⟩
  have hi_out : (mergeClusters 𝒞' ω thresh t).1 i = some (repOf ⟨aᵢ, haᵢ_act⟩) := by
    rw [mergeClusters_def]; dsimp only; rw [haᵢ]; dsimp only
    change (if h : aᵢ ∈ active then
      if t ≤ (mergedClients ⟨aᵢ, h⟩).card then some (repOf ⟨aᵢ, h⟩) else none else none) =
      some (repOf ⟨aᵢ, haᵢ_act⟩)
    rw [dite_eq_left_of_eq_true (eq_true haᵢ_act),
      ite_eq_left_iff.mpr (fun h ↦ absurd (hmc_ge ⟨aᵢ, haᵢ_act⟩) h)]
  have hj_out : (mergeClusters 𝒞' ω thresh t).1 j = some (repOf ⟨aⱼ, haⱼ_act⟩) := by
    rw [mergeClusters_def]; dsimp only; rw [haⱼ]; dsimp only
    change (if h : aⱼ ∈ active then
      if t ≤ (mergedClients ⟨aⱼ, h⟩).card then some (repOf ⟨aⱼ, h⟩) else none else none) =
      some (repOf ⟨aⱼ, haⱼ_act⟩)
    rw [dite_eq_left_of_eq_true (eq_true haⱼ_act),
      ite_eq_left_iff.mpr (fun h ↦ absurd (hmc_ge ⟨aⱼ, haⱼ_act⟩) h)]
  rw [hi_out, hj_out]
  exact ⟨congrArg some (hrep_eq _ _), Option.some_ne_none _⟩

/-- Counterexample to Lemma `lem:merge_error` (`proof.tex:279–284`, `theoretical_results.tex:67`):
for every `u₁, a₃' > 0`, there exists a genuine 1D, 4-client, 2-cluster (`C = 2 > 1`)
`IsRegularSampleLoss` system with `t = minClusterSize CStar = 2 > 0`, `0 < η ≤ 1 / L`,
`ε₁ = 0 < thresh < ε₂`, exact initial proxy clustering `𝒞₀` (`EquivOptClustering 𝒞₀ CStar`, zero
impurities, zero gradient heterogeneity `H_grad = 0`), and large `L̂ = 2 + 8 √n` satisfying both
side-condition variants (`proof.tex:280` and `theoretical_results.tex:67`), where `mergeClusters`
(and `refineStep`) merges distinct true clusters with probability at least `9 / 1024`, exceeding
`(4 * d * m / t) * exp(-a₃' * n * Δ' / (2 * L̂))`. -/
theorem erratum_lem_merge_error_counterexample
    (u₁ a₃' : ℝ) (hu₁ : 0 < u₁) (ha₃' : 0 < a₃') :
    ∃ (d m C : ℕ) (_ : NeZero d) (_ : NeZero m) (_ : NeZero C)
      (𝒲 : Set (EuclideanSpace ℝ (Fin d))) (μ L D ε₁ ε₂ thresh η H_grad : ℝ)
      (Lcoord : Fin d → ℝ)
      (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
      (gradF : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
      (𝒟 : Fin m → Measure ℝ) (_ : ∀ i, IsProbabilityMeasure (𝒟 i))
      (n : Fin m → ℕ) (CStar : Fin m → Fin C) (𝒞₀ : Fin m → Option (Fin m))
      (t T : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)),
      1 < C ∧
      IsRegularSampleLoss 𝒲 μ L Lcoord f gradF ∧
      IsBoundedClosedConvex 𝒲 D ∧
      0 < minSampleSize n ∧
      0 < euclidLipNorm Lcoord ∧
      IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂ ∧
      ε₁ < thresh ∧ thresh < ε₂ ∧
      0 < t ∧ t = minClusterSize CStar ∧
      0 < η ∧ η ≤ 1 / L ∧ w₀ ∈ 𝒲 ∧
      EquivOptClustering 𝒞₀ CStar ∧
      (∀ c : Fin C, (clusterNodes CStar c).Nonempty →
        ∃ a ∈ activeClusters 𝒞₀, IsClusterLabel 𝒞₀ CStar (some a) c) ∧
      (∀ a ∈ activeClusters 𝒞₀,
        ∃ c : Fin C, IsClusterLabel 𝒞₀ CStar (some a) c ∧
          ((clusterNodes 𝒞₀ (some a)).filter (fun i ↦ CStar i ≠ c)).card = 0 ∧
          t ≤ (clusterNodes 𝒞₀ (some a)).card) ∧
      0 ≤ H_grad ∧
      (∀ w ∈ 𝒲, ∀ i : Fin m, ∀ k : Fin d,
        |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar (CStar i) w) k| ≤ H_grad) ∧
      let Δ : ℝ := (μ / 2) * (min (thresh - ε₁) (ε₂ - thresh) / 2 -
        (1 - μ * η) ^ ((T : ℝ) / 2) * D)
      let B : ℝ := Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ)
      let Δ' : ℝ := Δ - (μ * B) / 2
      0 < Δ ∧ 0 < Δ' ∧
      u₁ * (d : ℝ) ≤ min
        (((minSampleSize n : ℝ) ^ ((2 : ℝ) / 3) * Δ ^ ((4 : ℝ) / 3)) /
          (D ^ ((2 : ℝ) / 3) * euclidLipNorm Lcoord ^ ((2 : ℝ) / 3)))
        (((minSampleSize n : ℝ) ^ 2 * Δ' ^ 2) /
          (euclidLipNorm Lcoord ^ 2 * Real.log (minClusterSize CStar : ℝ))) ∧
      u₁ * (d : ℝ) ≤ min
        (((minSampleSize n : ℝ) ^ ((2 : ℝ) / 3) * Δ' ^ ((4 : ℝ) / 3)) /
          D ^ ((2 : ℝ) / 3))
        (((minSampleSize n : ℝ) ^ 2 * Δ' ^ 2) /
          (euclidLipNorm Lcoord ^ 2 * Real.log (minClusterSize CStar : ℝ))) ∧
      (4 * (d : ℝ) * (m : ℝ) / (t : ℝ)) *
          Real.exp (-a₃' * (minSampleSize n : ℝ) * Δ' / (2 * euclidLipNorm Lcoord)) <
        (globalMeasure 𝒟 n).real {samp |
          let wLocal := localTrainGD 𝒲 gradF n samp η T w₀
          let ω := fun c ↦
            trimmedMeanGD 𝒲 gradF n samp (1 / 4) η T w₀ (clusterNodes 𝒞₀ (some c))
          ¬ EquivOptClustering (mergeClusters 𝒞₀ ω thresh t).1 CStar ∧
          ¬ EquivOptClustering
            (refineStep 𝒲 gradF n samp wLocal (1 / 4) η thresh t T w₀ 𝒞₀).1 CStar} := by
  classical
  obtain ⟨N, hN1, hcond1, hcond2, hcond3, hcond4⟩ :=
    exists_nat_asymptotic_M hu₁ (by norm_num : (0 : ℝ) < 1 / 4) le_rfl
      (by positivity : 0 < a₃' / 8) (by positivity : 0 < (9 / 1024 : ℝ) / 8)
  have hN_pos : 0 < N := by omega
  have hsqrt1 : 1 ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hN1)
  let M : ℝ := 8 * Real.sqrt N
  have hM_ge : 8 ≤ M := by dsimp only [M]; linarith
  have hM_pos : 0 < M := by linarith
  let 𝒲 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2
  let Lcoord : Fin 1 → ℝ := fun _ ↦ 2 + M
  let zVal : Fin 4 → ℝ := fun i ↦ if i.1 < 2 then 0 else 2 / M
  let 𝒟 : Fin 4 → Measure ℝ := fun i ↦
    if i.1 < 2 then TauCeti.Probability.rademacherMeasure else Measure.dirac (zVal i)
  have h𝒟_prob : ∀ i : Fin 4, IsProbabilityMeasure (𝒟 i) := fun i ↦ by
    dsimp only [𝒟]; split_ifs <;> infer_instance
  let n : Fin 4 → ℕ := fun _ ↦ N
  let CStar : Fin 4 → Fin 2 := fun i ↦ if i.1 < 2 then 0 else 1
  let 𝒞₀ : Fin 4 → Option (Fin 4) := fun i ↦ some (if i.1 < 2 then 0 else 2)
  have hreg : IsRegularSampleLoss 𝒲 1 1 Lcoord (scaledLqLoss M) (scaledLqGrad M) :=
    isRegularSampleLoss_scaledLqLoss hM_pos.le
  have h𝒲 : IsBoundedClosedConvex 𝒲 4 := by
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using
      isBoundedClosedConvex_closedBall (d := 1) (D₀ := 2) (by norm_num)
  have hn_min : minSampleSize n = N := minSampleSize_const N
  have hLhat_eq : euclidLipNorm Lcoord = 2 + M := euclidLipNorm_one_const (by linarith)
  have hLhat_pos : 0 < euclidLipNorm Lcoord := by rw [hLhat_eq]; linarith
  have hcmin : minClusterSize CStar = 2 := minClusterSize_two_split (by omega) (by omega)
  have h2M_abs : |2 / M| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact div_le_one_of_le₀ (by linarith) hM_pos.le
  have hM2M_abs : |M * (2 / M)| ≤ 2 := by
    rw [mul_div_cancel₀ _ hM_pos.ne']; norm_num
  have hnode : ∀ i : Fin 4, nodeMinimizer (scaledLqLoss M) 𝒟 𝒲 i =
      if i.1 < 2 then 0 else ofCoord ![2] := fun i ↦ by
    by_cases hi : i.1 < 2
    · have h𝒟i : 𝒟 i = TauCeti.Probability.rademacherMeasure := by
        dsimp only [𝒟]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi h
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      exact nodeMinimizer_scaledLqLoss_rademacher 𝒟 M h𝒟i
    · have h𝒟i : 𝒟 i = Measure.dirac (2 / M) := by
        dsimp only [𝒟, zVal]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi,
          ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      have hres := nodeMinimizer_scaledLqLoss_dirac 𝒟 M (2 / M) h𝒟i h2M_abs hM2M_abs
      rwa [mul_div_cancel₀ _ hM_pos.ne'] at hres
  have hclust : IsClusteringStructure (nodeMinimizer (scaledLqLoss M) 𝒟 𝒲) CStar 0 2 := by
    refine ⟨le_rfl, by norm_num, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [hnode i, hnode j]
      dsimp only [CStar] at hij
      by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2
      · simp [hi, hj]
      · simp only [hi, hj, ↓reduceIte] at hij; exact absurd hij (by decide)
      · simp only [hi, hj, ↓reduceIte] at hij; exact absurd hij (by decide)
      · simp [hi, hj]
    · rw [hnode i, hnode j]
      dsimp only [CStar] at hij
      by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2
      · simp only [hi, hj, ↓reduceIte] at hij; exact absurd hij (by decide)
      · simp only [hi, hj, ↓reduceIte, zero_sub, norm_neg, norm_ofCoord_one]; norm_num
      · simp only [hi, hj, ↓reduceIte, sub_zero, norm_ofCoord_one]; norm_num
      · simp only [hi, hj, ↓reduceIte] at hij; exact absurd hij (by decide)
  have h𝒞₀_equiv : EquivOptClustering 𝒞₀ CStar := by
    rw [equivOptClustering_iff]
    refine ⟨fun i ↦ by simp [𝒞₀], fun i j ↦ ?_⟩
    dsimp only [𝒞₀, CStar]
    by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2 <;> simp [hi, hj]
  have hc_lbl : ∀ c : Fin 2, (clusterNodes CStar c).Nonempty →
      ∃ a ∈ activeClusters 𝒞₀, IsClusterLabel 𝒞₀ CStar (some a) c := fun c _ ↦ by
    fin_cases c
    · refine ⟨0, mem_activeClusters_iff.mpr ⟨0, rfl⟩, ?_⟩
      rw [isClusterLabel_iff]; decide
    · refine ⟨2, mem_activeClusters_iff.mpr ⟨2, rfl⟩, ?_⟩
      rw [isClusterLabel_iff]; decide
  have ha_imp : ∀ a ∈ activeClusters 𝒞₀,
      ∃ c : Fin 2, IsClusterLabel 𝒞₀ CStar (some a) c ∧
        ((clusterNodes 𝒞₀ (some a)).filter (fun i ↦ CStar i ≠ c)).card = 0 ∧
        2 ≤ (clusterNodes 𝒞₀ (some a)).card := fun a ha ↦ by
    rcases mem_activeClusters_iff.mp ha with ⟨i, hi⟩
    dsimp only [𝒞₀] at hi
    have ha_eq := (Option.some.inj hi).symm
    by_cases hi2 : i.1 < 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi2 h] at ha_eq; rw [ha_eq]
      exact ⟨0, by rw [isClusterLabel_iff]; decide, by decide, by decide⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi2] at ha_eq; rw [ha_eq]
      exact ⟨1, by rw [isClusterLabel_iff]; decide, by decide, by decide⟩
  have hhet : ∀ w ∈ 𝒲, ∀ i : Fin 4, ∀ k : Fin 1,
      |coord (popGrad (scaledLqGrad M) 𝒟 i w -
        clusterPopGrad (scaledLqGrad M) 𝒟 CStar (CStar i) w) k| ≤ 0 := fun w _ ↦ by
    refine het_zero_of_const_popGrad (scaledLqGrad M) 𝒟 CStar (fun c _ ↦ ?_) w
    fin_cases c
    · refine ⟨fun u ↦ u, fun i hi u ↦ popGrad_scaledLqGrad_rademacher 𝒟 M ?_ u⟩
      rw [mem_clusterNodes_iff] at hi; dsimp only [CStar] at hi
      have hi2 : i.1 < 2 := by
        by_contra h
        rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h] at hi
        exact absurd hi (by decide)
      dsimp only [𝒟]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi2 h
    · refine ⟨fun u ↦ u - ofCoord ![2], fun i hi u ↦ ?_⟩
      rw [mem_clusterNodes_iff] at hi; dsimp only [CStar] at hi
      have hi2 : ¬ i.1 < 2 := fun h ↦ by
        rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h'] at hi
        exact absurd hi (by decide)
      have h𝒟i : 𝒟 i = Measure.dirac (2 / M) := by
        dsimp only [𝒟, zVal]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi2,
          ite_eq_right_iff.mpr fun h ↦ absurd h hi2]
      have hres := popGrad_scaledLqGrad_dirac 𝒟 M (2 / M) h𝒟i h2M_abs u
      rwa [mul_div_cancel₀ _ hM_pos.ne'] at hres
  have hΔ_eq : ((1 : ℝ) / 2) * (min (1 - 0) (2 - 1) / 2 -
      (1 - 1 * 1) ^ (((1 : ℕ) : ℝ) / 2) * 4) = 1 / 4 := by
    norm_num [Real.zero_rpow]
  have hB_eq : Real.sqrt (2 * euclidLipNorm Lcoord * 0 / 1) = 0 := by simp
  have hexp_lt : (4 * (1 : ℝ) * (4 : ℝ) / (2 : ℝ)) *
      Real.exp (-a₃' * (N : ℝ) * (1 / 4) / (2 * (2 + M))) < 9 / 1024 := by
    have harg : -a₃' * (N : ℝ) * (1 / 4) / (2 * (2 + M)) =
        -(a₃' / 8) * (N : ℝ) / (2 + 8 * Real.sqrt N) := by
      have hden : (2 : ℝ) + 8 * Real.sqrt N ≠ 0 := by positivity
      dsimp only [M]; field_simp [hden]; ring
    rw [harg]
    linarith [hcond4]
  let BigSum0 : Set ((i : Fin 4) → Fin (n i) → ℝ) :=
    {samp | Real.sqrt N / 2 < ∑ j : Fin N, samp 0 j}
  let BigSum1 : Set ((i : Fin 4) → Fin (n i) → ℝ) :=
    {samp | Real.sqrt N / 2 < ∑ j : Fin N, samp 1 j}
  let GoodAE : Set ((i : Fin 4) → Fin (n i) → ℝ) := {samp |
    (∀ i ∈ ({0, 1} : Finset (Fin 4)), ∀ j : Fin (n i), samp i j = 1 ∨ samp i j = -1) ∧
    (∀ i : Fin 4, i ∉ ({0, 1} : Finset (Fin 4)) → ∀ j : Fin (n i), samp i j = 2 / M)}
  have hBigSum_prob : (9 / 1024 : ℝ) ≤ (globalMeasure 𝒟 n).real (BigSum0 ∩ BigSum1) :=
    globalMeasure_two_posBigSum_ge hN_pos 𝒟 (by decide : (0 : Fin 4) ≠ 1)
      (by simp [𝒟]) (by simp [𝒟])
  have hGoodAE_real :
      (9 / 1024 : ℝ) ≤ (globalMeasure 𝒟 n).real ((BigSum0 ∩ BigSum1) ∩ GoodAE) := by
    have hGc := globalMeasure_posBigSum_compl_null 𝒟 n {0, 1} (fun _ ↦ 2 / M)
      (fun i hi ↦ by
        have hi2 : i.1 < 2 := by
          rcases Finset.mem_insert.mp hi with rfl | hi1
          · decide
          · rw [Finset.mem_singleton.mp hi1]; decide
        dsimp only [𝒟]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi2 h)
      (fun i hi ↦ by
        have hi2 : ¬ i.1 < 2 := fun h ↦ by
          apply hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp h with h0 | h1
          · rw [show i = 0 from Fin.ext (by omega)]; simp
          · rw [show i = 1 from Fin.ext h1]; simp
        dsimp only [𝒟, zVal]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi2,
          ite_eq_right_iff.mpr fun h ↦ absurd h hi2])
    exact hBigSum_prob.trans (measureReal_inter_ge_of_compl_null (globalMeasure 𝒟 n) hGc)
  have hbad_on : ∀ samp ∈ (BigSum0 ∩ BigSum1) ∩ GoodAE,
      let wLocal := localTrainGD 𝒲 (scaledLqGrad M) n samp 1 1 0
      let ω := fun c ↦
        trimmedMeanGD 𝒲 (scaledLqGrad M) n samp (1 / 4) 1 1 0 (clusterNodes 𝒞₀ (some c))
      ¬ EquivOptClustering (mergeClusters 𝒞₀ ω 1 2).1 CStar ∧
      ¬ EquivOptClustering
        (refineStep 𝒲 (scaledLqGrad M) n samp wLocal (1 / 4) 1 1 2 1 0 𝒞₀).1 CStar := by
    intro samp ⟨⟨hbig0, hbig1⟩, hg01_all, hgrest⟩
    let wLocal := localTrainGD 𝒲 (scaledLqGrad M) n samp 1 1 0
    let ω : Fin 4 → EuclideanSpace ℝ (Fin 1) := fun c ↦
      trimmedMeanGD 𝒲 (scaledLqGrad M) n samp (1 / 4) 1 1 0 (clusterNodes 𝒞₀ (some c))
    have hs0 := scaledLqGrad_posBigSum hN1 samp (hg01_all 0 (by simp)) hbig0
    have hs1 := scaledLqGrad_posBigSum hN1 samp (hg01_all 1 (by simp)) hbig1
    have hω0 : ω 0 = ofCoord ![2] := by
      refine trimmedMeanGD_scaledLqGrad_pair_gt M n samp
        (by decide : (clusterNodes 𝒞₀ (some 0)).card = 2) fun i hi ↦ ?_
      have hi01 : i = 0 ∨ i = 1 := by
        rw [mem_clusterNodes_iff] at hi
        dsimp only [𝒞₀] at hi
        have hv := Option.some.inj hi
        by_cases hi2 : i.1 < 2
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi2 with h0 | h1
          · exact Or.inl (Fin.ext (by omega))
          · exact Or.inr (Fin.ext h1)
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi2] at hv
          exact absurd hv (by decide)
      rcases hi01 with rfl | rfl
      · exact hs0.1.trans (by norm_num)
      · exact hs1.1.trans (by norm_num)
    have hω2 : ω 2 = ofCoord ![2] := by
      refine trimmedMeanGD_scaledLqGrad_const M 2 (1 / 4) (by norm_num) (by norm_num) n samp
        (by decide : (clusterNodes 𝒞₀ (some 2)).Nonempty) (fun i hi ↦ ?_) (by norm_num)
      have hi_notin : i ∉ ({0, 1} : Finset (Fin 4)) := by
        rw [mem_clusterNodes_iff] at hi
        dsimp only [𝒞₀] at hi
        have hv := Option.some.inj hi
        have hi2 : ¬ i.1 < 2 := fun h ↦ by
          rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h'] at hv
          exact absurd hv (by decide)
        intro hmem
        rcases Finset.mem_insert.mp hmem with rfl | hmem1
        · exact absurd (by decide : (0 : Fin 4).1 < 2) hi2
        · rw [Finset.mem_singleton.mp hmem1] at hi2
          exact absurd (by decide : (1 : Fin 4).1 < 2) hi2
      have hres := (scaledLqGrad_dirac_samp M (2 / M) n samp hN_pos (hgrest i hi_notin)
        h2M_abs hM2M_abs).1
      rwa [mul_div_cancel₀ _ hM_pos.ne'] at hres
    have hconst_𝒞₀ : ∀ a ∈ activeClusters 𝒞₀, ω a = ofCoord ![2] := fun a ha ↦ by
      rcases mem_activeClusters_iff.mp ha with ⟨i, hi⟩
      dsimp only [𝒞₀] at hi
      have ha_eq := (Option.some.inj hi).symm
      by_cases hi2 : i.1 < 2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi2 h] at ha_eq; rw [ha_eq]; exact hω0
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi2] at ha_eq; rw [ha_eq]; exact hω2
    have hmerge_all := mergeClusters_fst_all_eq_of_const_omega 𝒞₀ ω (ofCoord ![2])
      (thresh := 1) (by norm_num) (t := 2) (by omega)
      (fun i ↦ ⟨if i.1 < 2 then 0 else 2, rfl⟩) hconst_𝒞₀
    have hmerge_bad : ¬ EquivOptClustering (mergeClusters 𝒞₀ ω 1 2).1 CStar := by
      intro hEq
      rw [equivOptClustering_iff] at hEq
      have h02 : CStar 0 = CStar 2 := (hEq.2 0 2).mp (hmerge_all 0 2).1
      exact absurd h02 (by decide)
    have hact_ne : (activeClusters 𝒞₀).Nonempty := ⟨0, mem_activeClusters_iff.mpr ⟨0, rfl⟩⟩
    let 𝒞' := recluster (activeClusters 𝒞₀) ω wLocal
    have hsome' : ∀ i : Fin 4, ∃ a, 𝒞' i = some a := fun i ↦
      ⟨nearestCluster (activeClusters 𝒞₀) ω (wLocal i),
        recluster_of_nonempty hact_ne ω wLocal i⟩
    have hconst' : ∀ a ∈ activeClusters 𝒞', ω a = ofCoord ![2] := fun a ha ↦ by
      rcases mem_activeClusters_iff.mp ha with ⟨i, hi⟩
      dsimp only [𝒞'] at hi
      rw [recluster_of_nonempty hact_ne] at hi
      exact hconst_𝒞₀ a (Option.some.inj hi ▸ nearestCluster_mem hact_ne ω (wLocal i))
    have href_all := mergeClusters_fst_all_eq_of_const_omega 𝒞' ω (ofCoord ![2])
      (thresh := 1) (by norm_num) (t := 2) (by omega) hsome' hconst'
    have href_bad :
        ¬ EquivOptClustering
          (refineStep 𝒲 (scaledLqGrad M) n samp wLocal (1 / 4) 1 1 2 1 0 𝒞₀).1 CStar := by
      intro hEq
      rw [refineStep_def] at hEq
      dsimp only at hEq
      rw [equivOptClustering_iff] at hEq
      have h02 : CStar 0 = CStar 2 := (hEq.2 0 2).mp (href_all 0 2).1
      exact absurd h02 (by decide)
    exact ⟨hmerge_bad, href_bad⟩
  refine ⟨1, 4, 2, inferInstance, inferInstance, inferInstance, 𝒲, 1, 1, 4, 0, 2, 1, 1, 0,
    Lcoord, scaledLqLoss M, scaledLqGrad M, 𝒟, h𝒟_prob, n, CStar, 𝒞₀, 2, 1, 0,
    by norm_num, hreg, h𝒲, ?_, hLhat_pos, hclust, by norm_num, by norm_num, by norm_num,
    hcmin.symm, zero_lt_one, by norm_num, ?_, h𝒞₀_equiv, hc_lbl, ha_imp, le_rfl, hhet,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hn_min]; exact hN_pos
  · rw [Metric.mem_closedBall, dist_zero_right, norm_zero]; norm_num
  · rw [hΔ_eq]; norm_num
  · rw [hΔ_eq, hB_eq]; norm_num
  · rw [hΔ_eq, hB_eq, hn_min, hLhat_eq, hcmin]
    dsimp only [M]
    simpa only [Nat.cast_one, Nat.cast_ofNat, mul_one, one_mul, zero_div, sub_zero] using
      le_min hcond1 hcond3
  · rw [hΔ_eq, hB_eq, hn_min, hLhat_eq, hcmin]
    dsimp only [M]
    simpa only [Nat.cast_one, Nat.cast_ofNat, mul_one, one_mul, zero_div, sub_zero] using
      le_min hcond2 hcond3
  · rw [hΔ_eq, hB_eq, hn_min, hLhat_eq]
    have hexp' : (4 * ((1 : ℕ) : ℝ) * ((4 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) *
        Real.exp (-a₃' * (N : ℝ) * (1 / 4 - 1 * 0 / 2) / (2 * (2 + M))) < 9 / 1024 := by
      simpa [sub_zero, mul_zero, zero_div] using hexp_lt
    have hmono : (globalMeasure 𝒟 n).real ((BigSum0 ∩ BigSum1) ∩ GoodAE) ≤
        (globalMeasure 𝒟 n).real {samp |
          let wLocal := localTrainGD 𝒲 (scaledLqGrad M) n samp 1 1 0
          let ω := fun c ↦
            trimmedMeanGD 𝒲 (scaledLqGrad M) n samp (1 / 4) 1 1 0 (clusterNodes 𝒞₀ (some c))
          ¬ EquivOptClustering (mergeClusters 𝒞₀ ω 1 2).1 CStar ∧
          ¬ EquivOptClustering
            (refineStep 𝒲 (scaledLqGrad M) n samp wLocal (1 / 4) 1 1 2 1 0 𝒞₀).1 CStar} :=
      measureReal_mono hbad_on (measure_ne_top _ _)
    linarith [hexp', hGoodAE_real, hmono]

/-- Counterexample to Lemma `lem:recluster` (`proof.tex:288–293`, `theoretical_results.tex:67`):
for every `u₂, a₃'', b₂ > 0`, there exists a genuine 1D, 8-client, 2-cluster (`C = 2 > 1`)
`IsRegularSampleLoss` system with `t = minClusterSize CStar = 4 > 0`, `0 < η ≤ 1 / L`,
`ε₁ = 0 < thresh < ε₂`, exact initial proxy clustering `𝒞₀` (`EquivOptClustering 𝒞₀ CStar`, zero
impurities, zero gradient heterogeneity `H_grad = 0`), and large `L̂ = 2 + 8 √n` satisfying both
side-condition variants (`proof.tex:289` and `theoretical_results.tex:67`), where for every
`γ₂ ∈ (1, 2 - μ * B / (2 * Δ))`, a single Rademacher client causes `recluster` (and `refineStep`)
to misassign client `0` to cluster `4` with probability at least `3 / 32`, exceeding
`4 * d * (m / t) * exp(-a₃'' * n * Δ' / (2 * L̂)) + m * (p / m) ^ γ₂`. -/
theorem erratum_lem_recluster_counterexample
    (u₂ a₃'' b₂ : ℝ) (hu₂ : 0 < u₂) (ha₃'' : 0 < a₃'') (hb₂ : 0 < b₂) :
    ∃ (d m C : ℕ) (_ : NeZero d) (_ : NeZero m) (_ : NeZero C)
      (𝒲 : Set (EuclideanSpace ℝ (Fin d))) (μ L D ε₁ ε₂ thresh η H_grad : ℝ)
      (Lcoord : Fin d → ℝ)
      (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
      (gradF : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
      (𝒟 : Fin m → Measure ℝ) (_ : ∀ i, IsProbabilityMeasure (𝒟 i))
      (n : Fin m → ℕ) (CStar : Fin m → Fin C) (𝒞₀ : Fin m → Option (Fin m))
      (t T : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)),
      1 < C ∧
      IsRegularSampleLoss 𝒲 μ L Lcoord f gradF ∧
      IsBoundedClosedConvex 𝒲 D ∧
      0 < minSampleSize n ∧
      0 < euclidLipNorm Lcoord ∧
      IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂ ∧
      ε₁ < thresh ∧ thresh < ε₂ ∧
      0 < t ∧ t = minClusterSize CStar ∧
      0 < η ∧ η ≤ 1 / L ∧ w₀ ∈ 𝒲 ∧
      EquivOptClustering 𝒞₀ CStar ∧
      (∀ c : Fin C, (clusterNodes CStar c).Nonempty →
        ∃ a ∈ activeClusters 𝒞₀, IsClusterLabel 𝒞₀ CStar (some a) c) ∧
      (∀ a ∈ activeClusters 𝒞₀,
        ∃ c : Fin C, IsClusterLabel 𝒞₀ CStar (some a) c ∧
          ((clusterNodes 𝒞₀ (some a)).filter (fun i ↦ CStar i ≠ c)).card = 0 ∧
          t ≤ (clusterNodes 𝒞₀ (some a)).card) ∧
      0 ≤ H_grad ∧
      (∀ w ∈ 𝒲, ∀ i : Fin m, ∀ k : Fin d,
        |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar (CStar i) w) k| ≤ H_grad) ∧
      let Δ : ℝ := (μ / 2) * (min (thresh - ε₁) (ε₂ - thresh) / 2 -
        (1 - μ * η) ^ ((T : ℝ) / 2) * D)
      let B : ℝ := Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ)
      let Δ' : ℝ := Δ - (μ * B) / 2
      let p : ℝ := (m : ℝ) * (d : ℝ) *
        Real.exp (-(minSampleSize n : ℝ) * b₂ * Δ / (euclidLipNorm Lcoord * Real.sqrt d))
      0 < Δ ∧ 0 < Δ' ∧
      u₂ * (d : ℝ) ≤ min
        (((minSampleSize n : ℝ) ^ ((2 : ℝ) / 3) * Δ ^ ((4 : ℝ) / 3)) /
          (D ^ ((2 : ℝ) / 3) * euclidLipNorm Lcoord ^ ((2 : ℝ) / 3)))
        (((minSampleSize n : ℝ) ^ 2 * Δ' ^ 2) /
          (euclidLipNorm Lcoord ^ 2 * Real.log (minClusterSize CStar : ℝ))) ∧
      u₂ * (d : ℝ) ≤ min
        (((minSampleSize n : ℝ) ^ ((2 : ℝ) / 3) * Δ' ^ ((4 : ℝ) / 3)) /
          D ^ ((2 : ℝ) / 3))
        (((minSampleSize n : ℝ) ^ 2 * Δ' ^ 2) /
          (euclidLipNorm Lcoord ^ 2 * Real.log (minClusterSize CStar : ℝ))) ∧
      ∀ γ₂ : ℝ, 1 < γ₂ → γ₂ < 2 - μ * B / (2 * Δ) →
        4 * (d : ℝ) * ((m : ℝ) / (t : ℝ)) *
            Real.exp (-a₃'' * (minSampleSize n : ℝ) * Δ' / (2 * euclidLipNorm Lcoord)) +
          (m : ℝ) * (p / (m : ℝ)) ^ γ₂ <
          (globalMeasure 𝒟 n).real {samp |
            let wLocal := localTrainGD 𝒲 gradF n samp η T w₀
            let ω := fun c ↦
              trimmedMeanGD 𝒲 gradF n samp (1 / 4) η T w₀ (clusterNodes 𝒞₀ (some c))
            ¬ EquivOptClustering (recluster (activeClusters 𝒞₀) ω wLocal) CStar ∧
            ¬ EquivOptClustering
              (refineStep 𝒲 gradF n samp wLocal (1 / 4) η thresh t T w₀ 𝒞₀).1 CStar} := by
  classical
  let cExp : ℝ := min (a₃'' / 8) (b₂ / 4)
  have hcExp : 0 < cExp := lt_min (by positivity) (by positivity)
  obtain ⟨N, hN1, hcond1, hcond2, hcond3, hcond4⟩ :=
    exists_nat_asymptotic_M hu₂ (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (2 : ℝ) ≤ 4)
      hcExp (by positivity : 0 < (3 / 32 : ℝ) / 16)
  have hN_pos : 0 < N := by omega
  have hsqrt1 : 1 ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hN1)
  let M : ℝ := 8 * Real.sqrt N
  have hM_ge : 8 ≤ M := by dsimp only [M]; linarith
  have hM_pos : 0 < M := by linarith
  let 𝒲 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2
  let Lcoord : Fin 1 → ℝ := fun _ ↦ 2 + M
  let zVal : Fin 8 → ℝ := fun i ↦ if i.1 < 4 then 0 else 2 / M
  let 𝒟 : Fin 8 → Measure ℝ := fun i ↦
    if i.1 = 0 then TauCeti.Probability.rademacherMeasure else Measure.dirac (zVal i)
  have h𝒟_prob : ∀ i : Fin 8, IsProbabilityMeasure (𝒟 i) := fun i ↦ by
    dsimp only [𝒟]; split_ifs <;> infer_instance
  let n : Fin 8 → ℕ := fun _ ↦ N
  let CStar : Fin 8 → Fin 2 := fun i ↦ if i.1 < 4 then 0 else 1
  let 𝒞₀ : Fin 8 → Option (Fin 8) := fun i ↦ some (if i.1 < 4 then 0 else 4)
  have hreg : IsRegularSampleLoss 𝒲 1 1 Lcoord (scaledLqLoss M) (scaledLqGrad M) :=
    isRegularSampleLoss_scaledLqLoss hM_pos.le
  have h𝒲 : IsBoundedClosedConvex 𝒲 4 := by
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using
      isBoundedClosedConvex_closedBall (d := 1) (D₀ := 2) (by norm_num)
  have hn_min : minSampleSize n = N := minSampleSize_const N
  have hLhat_eq : euclidLipNorm Lcoord = 2 + M := euclidLipNorm_one_const (by linarith)
  have hLhat_pos : 0 < euclidLipNorm Lcoord := by rw [hLhat_eq]; linarith
  have hcmin : minClusterSize CStar = 4 := minClusterSize_two_split (by omega) (by omega)
  have h2M_abs : |2 / M| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact div_le_one_of_le₀ (by linarith) hM_pos.le
  have hM2M_abs : |M * (2 / M)| ≤ 2 := by
    rw [mul_div_cancel₀ _ hM_pos.ne']; norm_num
  have hnode : ∀ i : Fin 8, nodeMinimizer (scaledLqLoss M) 𝒟 𝒲 i =
      if i.1 < 4 then 0 else ofCoord ![2] := fun i ↦ by
    by_cases hi4 : i.1 < 4
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi4 h]
      by_cases hi0 : i.1 = 0
      · have h𝒟i : 𝒟 i = TauCeti.Probability.rademacherMeasure := by
          dsimp only [𝒟]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi0 h
        exact nodeMinimizer_scaledLqLoss_rademacher 𝒟 M h𝒟i
      · have h𝒟i : 𝒟 i = Measure.dirac 0 := by
          dsimp only [𝒟, zVal]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
            ite_eq_left_iff.mpr fun h ↦ absurd hi4 h]
        have hres := nodeMinimizer_scaledLqLoss_dirac 𝒟 M 0 h𝒟i (by norm_num) (by norm_num)
        rw [mul_zero] at hres
        exact hres.trans (by ext k; fin_cases k; simp)
    · have h𝒟i : 𝒟 i = Measure.dirac (2 / M) := by
        have hi0 : i.1 ≠ 0 := by omega
        dsimp only [𝒟, zVal]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
          ite_eq_right_iff.mpr fun h ↦ absurd h hi4]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi4]
      have hres := nodeMinimizer_scaledLqLoss_dirac 𝒟 M (2 / M) h𝒟i h2M_abs hM2M_abs
      rwa [mul_div_cancel₀ _ hM_pos.ne'] at hres
  have hclust : IsClusteringStructure (nodeMinimizer (scaledLqLoss M) 𝒟 𝒲) CStar 0 2 := by
    refine ⟨le_rfl, by norm_num, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [hnode i, hnode j]
      dsimp only [CStar] at hij
      by_cases hi : i.1 < 4 <;> by_cases hj : j.1 < 4
      · simp [hi, hj]
      · simp only [hi, hj, ↓reduceIte] at hij; exact absurd hij (by decide)
      · simp only [hi, hj, ↓reduceIte] at hij; exact absurd hij (by decide)
      · simp [hi, hj]
    · rw [hnode i, hnode j]
      dsimp only [CStar] at hij
      by_cases hi : i.1 < 4 <;> by_cases hj : j.1 < 4
      · simp only [hi, hj, ↓reduceIte] at hij; exact absurd hij (by decide)
      · simp only [hi, hj, ↓reduceIte, zero_sub, norm_neg, norm_ofCoord_one]; norm_num
      · simp only [hi, hj, ↓reduceIte, sub_zero, norm_ofCoord_one]; norm_num
      · simp only [hi, hj, ↓reduceIte] at hij; exact absurd hij (by decide)
  have h𝒞₀_equiv : EquivOptClustering 𝒞₀ CStar := by
    rw [equivOptClustering_iff]
    refine ⟨fun i ↦ by simp [𝒞₀], fun i j ↦ ?_⟩
    dsimp only [𝒞₀, CStar]
    by_cases hi : i.1 < 4 <;> by_cases hj : j.1 < 4 <;> simp [hi, hj]
  have hc_lbl : ∀ c : Fin 2, (clusterNodes CStar c).Nonempty →
      ∃ a ∈ activeClusters 𝒞₀, IsClusterLabel 𝒞₀ CStar (some a) c := fun c _ ↦ by
    fin_cases c
    · refine ⟨0, mem_activeClusters_iff.mpr ⟨0, rfl⟩, ?_⟩
      rw [isClusterLabel_iff]; decide
    · refine ⟨4, mem_activeClusters_iff.mpr ⟨4, rfl⟩, ?_⟩
      rw [isClusterLabel_iff]; decide
  have ha_imp : ∀ a ∈ activeClusters 𝒞₀,
      ∃ c : Fin 2, IsClusterLabel 𝒞₀ CStar (some a) c ∧
        ((clusterNodes 𝒞₀ (some a)).filter (fun i ↦ CStar i ≠ c)).card = 0 ∧
        4 ≤ (clusterNodes 𝒞₀ (some a)).card := fun a ha ↦ by
    rcases mem_activeClusters_iff.mp ha with ⟨i, hi⟩
    dsimp only [𝒞₀] at hi
    have ha_eq := (Option.some.inj hi).symm
    by_cases hi4 : i.1 < 4
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi4 h] at ha_eq; rw [ha_eq]
      exact ⟨0, by rw [isClusterLabel_iff]; decide, by decide, by decide⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi4] at ha_eq; rw [ha_eq]
      exact ⟨1, by rw [isClusterLabel_iff]; decide, by decide, by decide⟩
  have hhet : ∀ w ∈ 𝒲, ∀ i : Fin 8, ∀ k : Fin 1,
      |coord (popGrad (scaledLqGrad M) 𝒟 i w -
        clusterPopGrad (scaledLqGrad M) 𝒟 CStar (CStar i) w) k| ≤ 0 := fun w _ ↦ by
    refine het_zero_of_const_popGrad (scaledLqGrad M) 𝒟 CStar (fun c _ ↦ ?_) w
    fin_cases c
    · refine ⟨fun u ↦ u, fun i hi u ↦ ?_⟩
      rw [mem_clusterNodes_iff] at hi; dsimp only [CStar] at hi
      have hi_lt : i.1 < 4 := by
        by_contra h
        rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h] at hi
        exact absurd hi (by decide)
      by_cases hi0 : i.1 = 0
      · have h𝒟i : 𝒟 i = TauCeti.Probability.rademacherMeasure := by
          dsimp only [𝒟]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi0 h
        exact popGrad_scaledLqGrad_rademacher 𝒟 M h𝒟i u
      · have h𝒟i : 𝒟 i = Measure.dirac 0 := by
          dsimp only [𝒟, zVal]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
            ite_eq_left_iff.mpr fun h ↦ absurd hi_lt h]
        have hres := popGrad_scaledLqGrad_dirac 𝒟 M 0 h𝒟i (by norm_num) u
        rw [mul_zero] at hres
        refine hres.trans ?_
        ext k; fin_cases k; simp
    · refine ⟨fun u ↦ u - ofCoord ![2], fun i hi u ↦ ?_⟩
      rw [mem_clusterNodes_iff] at hi; dsimp only [CStar] at hi
      have hi4 : ¬ i.1 < 4 := fun h ↦ by
        rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h'] at hi
        exact absurd hi (by decide)
      have hi0 : i.1 ≠ 0 := by omega
      have h𝒟i : 𝒟 i = Measure.dirac (2 / M) := by
        dsimp only [𝒟, zVal]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
          ite_eq_right_iff.mpr fun h ↦ absurd h hi4]
      have hres := popGrad_scaledLqGrad_dirac 𝒟 M (2 / M) h𝒟i h2M_abs u
      rwa [mul_div_cancel₀ _ hM_pos.ne'] at hres
  have hΔ_eq : ((1 : ℝ) / 2) * (min (1 - 0) (2 - 1) / 2 -
      (1 - 1 * 1) ^ (((1 : ℕ) : ℝ) / 2) * 4) = 1 / 4 := by
    norm_num [Real.zero_rpow]
  have hB_eq : Real.sqrt (2 * euclidLipNorm Lcoord * 0 / 1) = 0 := by simp
  let BigSum0 : Set ((i : Fin 8) → Fin (n i) → ℝ) :=
    {samp | Real.sqrt N / 2 < ∑ j : Fin N, samp 0 j}
  let GoodAE : Set ((i : Fin 8) → Fin (n i) → ℝ) := {samp |
    (∀ i ∈ ({0} : Finset (Fin 8)), ∀ j : Fin (n i), samp i j = 1 ∨ samp i j = -1) ∧
    (∀ i : Fin 8, i ∉ ({0} : Finset (Fin 8)) → ∀ j : Fin (n i), samp i j = zVal i)}
  have hBigSum_prob : (3 / 32 : ℝ) ≤ (globalMeasure 𝒟 n).real BigSum0 :=
    globalMeasure_posBigSum_ge hN_pos 𝒟 0 (by simp [𝒟])
  have hGoodAE_real : (3 / 32 : ℝ) ≤ (globalMeasure 𝒟 n).real (BigSum0 ∩ GoodAE) := by
    have hGc := globalMeasure_posBigSum_compl_null 𝒟 n {0} zVal
      (fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; simp [𝒟])
      (fun i hi ↦ by
        have h0 : i.1 ≠ 0 := fun h ↦ hi (Finset.mem_singleton.mpr (Fin.ext h))
        dsimp only [𝒟]; exact ite_eq_right_iff.mpr fun h ↦ absurd h h0)
    exact hBigSum_prob.trans (measureReal_inter_ge_of_compl_null (globalMeasure 𝒟 n) hGc)
  have hbad_on : ∀ samp ∈ BigSum0 ∩ GoodAE,
      let wLocal := localTrainGD 𝒲 (scaledLqGrad M) n samp 1 1 0
      let ω := fun c ↦
        trimmedMeanGD 𝒲 (scaledLqGrad M) n samp (1 / 4) 1 1 0 (clusterNodes 𝒞₀ (some c))
      ¬ EquivOptClustering (recluster (activeClusters 𝒞₀) ω wLocal) CStar ∧
      ¬ EquivOptClustering
        (refineStep 𝒲 (scaledLqGrad M) n samp wLocal (1 / 4) 1 1 4 1 0 𝒞₀).1 CStar := by
    intro samp ⟨hbig0, hg0_all, hgrest⟩
    let wLocal := localTrainGD 𝒲 (scaledLqGrad M) n samp 1 1 0
    let ω : Fin 8 → EuclideanSpace ℝ (Fin 1) := fun c ↦
      trimmedMeanGD 𝒲 (scaledLqGrad M) n samp (1 / 4) 1 1 0 (clusterNodes 𝒞₀ (some c))
    have hs0 := scaledLqGrad_posBigSum hN1 samp (hg0_all 0 (by simp)) hbig0
    have hw0 : wLocal 0 = ofCoord ![2] := hs0.2
    have hgrad123 : ∀ i : Fin 8, i.1 ≠ 0 → i.1 < 4 →
        empGrad (scaledLqGrad M) n samp i 0 = ofCoord ![0] := fun i hi0 hi4 ↦ by
      have hi_notin : i ∉ ({0} : Finset (Fin 8)) :=
        fun h ↦ hi0 (congrArg Fin.val (Finset.mem_singleton.mp h))
      have hz0 : zVal i = 0 := by dsimp only [zVal]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi4 h
      have hsz : ∀ j : Fin N, samp i j = 0 := fun j ↦ (hgrest i hi_notin j).trans hz0
      have hres := (scaledLqGrad_dirac_samp M 0 n samp hN_pos hsz (by norm_num) (by norm_num)).1
      simpa using hres
    have hgrad47 : ∀ i : Fin 8, 4 ≤ i.1 →
        empGrad (scaledLqGrad M) n samp i 0 = ofCoord ![-2] ∧
        wLocal i = ofCoord ![2] := fun i hi4 ↦ by
      have hi_notin : i ∉ ({0} : Finset (Fin 8)) := by
        intro h; have h0 := congrArg Fin.val (Finset.mem_singleton.mp h); omega
      have hz2M : zVal i = 2 / M := by
        dsimp only [zVal]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      have hsz : ∀ j : Fin N, samp i j = 2 / M := fun j ↦ (hgrest i hi_notin j).trans hz2M
      have hres := scaledLqGrad_dirac_samp M (2 / M) n samp hN_pos hsz h2M_abs hM2M_abs
      rwa [mul_div_cancel₀ _ hM_pos.ne'] at hres
    have hmem0_lt : ∀ i ∈ clusterNodes 𝒞₀ (some 0), i.1 < 4 := fun i hi ↦ by
      rw [mem_clusterNodes_iff] at hi; dsimp only [𝒞₀] at hi
      have hv := Option.some.inj hi
      by_contra h
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h] at hv
      exact absurd hv (by decide)
    have hω0 : ω 0 = 0 := by
      obtain ⟨c, hc_lo, hc_hi, hω_eq⟩ := trimmedMeanGD_scaledLqGrad_quarter_mem_Icc M 0 0
        (by norm_num) (by norm_num) n samp
        (by decide : 4 ≤ (clusterNodes 𝒞₀ (some 0)).card)
        (fun i hi ↦ by
          by_cases hi0 : i = 0
          · subst hi0; linarith [hs0.1]
          · rw [hgrad123 i (Fin.val_ne_of_ne hi0) (hmem0_lt i hi),
              coord_ofCoord, Matrix.cons_val_zero]
            norm_num)
        ⟨0, fun i hi hne ↦ by
          rw [hgrad123 i (Fin.val_ne_of_ne hne) (hmem0_lt i hi),
            coord_ofCoord, Matrix.cons_val_zero]
          norm_num⟩
      have hc0 : c = 0 := le_antisymm hc_hi hc_lo
      dsimp only [ω, 𝒲]
      rw [hω_eq, hc0]
      ext k; fin_cases k; simp
    have hω4 : ω 4 = ofCoord ![2] := by
      refine trimmedMeanGD_scaledLqGrad_const M 2 (1 / 4) (by norm_num) (by norm_num) n samp
        (by decide : (clusterNodes 𝒞₀ (some 4)).Nonempty) (fun i hi ↦ ?_) (by norm_num)
      have hi4 : 4 ≤ i.1 := by
        rw [mem_clusterNodes_iff] at hi; dsimp only [𝒞₀] at hi
        have hv := Option.some.inj hi
        by_contra h
        rw [ite_eq_left_iff.mpr fun h' ↦ absurd (by omega : i.1 < 4) h'] at hv
        exact absurd hv (by decide)
      exact (hgrad47 i hi4).1
    have hact_ne : (activeClusters 𝒞₀).Nonempty := ⟨0, mem_activeClusters_iff.mpr ⟨0, rfl⟩⟩
    have hact_cases : ∀ c' ∈ activeClusters 𝒞₀, c' = 0 ∨ c' = 4 := fun c' hc' ↦ by
      rcases mem_activeClusters_iff.mp hc' with ⟨i, hi⟩
      dsimp only [𝒞₀] at hi
      have hc'_eq := (Option.some.inj hi).symm
      by_cases hi4 : i.1 < 4
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi4 h] at hc'_eq; exact Or.inl hc'_eq
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi4] at hc'_eq; exact Or.inr hc'_eq
    have hnear4 : nearestCluster (activeClusters 𝒞₀) ω (ofCoord ![2]) = 4 := by
      refine nearestCluster_eq_of_strict_min ω (ofCoord ![2])
        (mem_activeClusters_iff.mpr ⟨4, rfl⟩) fun c' hc' hne ↦ ?_
      rcases hact_cases c' hc' with rfl | rfl
      · rw [hω4, hω0, sub_self, norm_zero, sub_zero, norm_ofCoord_one]; norm_num
      · exact absurd rfl hne
    have h𝒞'0 : recluster (activeClusters 𝒞₀) ω wLocal 0 = some 4 := by
      rw [recluster_of_nonempty hact_ne, hw0, hnear4]
    have h𝒞'4 : recluster (activeClusters 𝒞₀) ω wLocal 4 = some 4 := by
      rw [recluster_of_nonempty hact_ne, (hgrad47 4 (by decide)).2, hnear4]
    have hrecl_bad : ¬ EquivOptClustering (recluster (activeClusters 𝒞₀) ω wLocal) CStar := by
      intro hEq
      rw [equivOptClustering_iff] at hEq
      exact absurd ((hEq.2 0 4).mp (h𝒞'0.trans h𝒞'4.symm)) (by decide)
    have href_bad :
        ¬ EquivOptClustering
          (refineStep 𝒲 (scaledLqGrad M) n samp wLocal (1 / 4) 1 1 4 1 0 𝒞₀).1 CStar := by
      intro hEq
      rw [equivOptClustering_iff] at hEq
      apply (by decide : CStar 0 ≠ CStar 4)
      refine (hEq.2 0 4).mp ?_
      rw [refineStep_def, mergeClusters_def]
      dsimp only
      rw [h𝒞'0, h𝒞'4]
    exact ⟨hrecl_bad, href_bad⟩
  refine ⟨1, 8, 2, inferInstance, inferInstance, inferInstance, 𝒲, 1, 1, 4, 0, 2, 1, 1, 0,
    Lcoord, scaledLqLoss M, scaledLqGrad M, 𝒟, h𝒟_prob, n, CStar, 𝒞₀, 4, 1, 0,
    by norm_num, hreg, h𝒲, ?_, hLhat_pos, hclust, by norm_num, by norm_num, by norm_num,
    hcmin.symm, zero_lt_one, by norm_num, ?_, h𝒞₀_equiv, hc_lbl, ha_imp, le_rfl, hhet,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hn_min]; exact hN_pos
  · rw [Metric.mem_closedBall, dist_zero_right, norm_zero]; norm_num
  · rw [hΔ_eq]; norm_num
  · rw [hΔ_eq, hB_eq]; norm_num
  · rw [hΔ_eq, hB_eq, hn_min, hLhat_eq, hcmin]
    dsimp only [M]
    simpa only [Nat.cast_one, Nat.cast_ofNat, mul_one, one_mul, zero_div, sub_zero] using
      le_min hcond1 hcond3
  · rw [hΔ_eq, hB_eq, hn_min, hLhat_eq, hcmin]
    dsimp only [M]
    simpa only [Nat.cast_one, Nat.cast_ofNat, mul_one, one_mul, zero_div, sub_zero] using
      le_min hcond2 hcond3
  · intro γ₂ hγ₂ _
    rw [hΔ_eq, hB_eq, hn_min, hLhat_eq]
    have hexp_1 : Real.exp (-a₃'' * (N : ℝ) * (1 / 4 - 1 * 0 / 2) / (2 * (2 + M))) <
        (3 / 32 : ℝ) / 16 := by
      have harg_le : -a₃'' * (N : ℝ) * (1 / 4 - 1 * 0 / 2) / (2 * (2 + M)) ≤
          -cExp * (N : ℝ) / (2 + 8 * Real.sqrt N) := by
        have hmin_le : cExp ≤ a₃'' / 8 := min_le_left _ _
        have hfrac_nn : 0 ≤ (N : ℝ) / (2 + 8 * Real.sqrt N) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hmin_le hfrac_nn
        have hL : -a₃'' * (N : ℝ) * (1 / 4 - 1 * 0 / 2) / (2 * (2 + M)) =
            -(a₃'' / 8) * ((N : ℝ) / (2 + 8 * Real.sqrt N)) := by
          have hden : (2 : ℝ) + 8 * Real.sqrt N ≠ 0 := by positivity
          dsimp only [M]; field_simp [hden]; ring
        have hR : -cExp * (N : ℝ) / (2 + 8 * Real.sqrt N) =
            -cExp * ((N : ℝ) / (2 + 8 * Real.sqrt N)) := by ring
        linarith
      exact (Real.exp_le_exp.mpr harg_le).trans_lt hcond4
    let y : ℝ := (N : ℝ) * b₂ * (1 / 4) / (2 + M)
    have hy_nn : 0 ≤ y := by dsimp only [y]; positivity
    have hexp_2 : Real.exp (-y) < (3 / 32 : ℝ) / 16 := by
      have harg_le : -y ≤ -cExp * (N : ℝ) / (2 + 8 * Real.sqrt N) := by
        have hmin_le : cExp ≤ b₂ / 4 := min_le_right _ _
        have hfrac_nn : 0 ≤ (N : ℝ) / (2 + 8 * Real.sqrt N) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hmin_le hfrac_nn
        have hL : -y = -(b₂ / 4) * ((N : ℝ) / (2 + 8 * Real.sqrt N)) := by
          dsimp only [y, M]; ring
        have hR : -cExp * (N : ℝ) / (2 + 8 * Real.sqrt N) =
            -cExp * ((N : ℝ) / (2 + 8 * Real.sqrt N)) := by ring
        linarith
      exact (Real.exp_le_exp.mpr harg_le).trans_lt hcond4
    have hp_eq : (((8 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) *
        Real.exp (-(N : ℝ) * b₂ * (1 / 4) / ((2 + M) * Real.sqrt ((1 : ℕ) : ℝ)))) /
        ((8 : ℕ) : ℝ) = Real.exp (-y) := by
      have harg : -(N : ℝ) * b₂ * (1 / 4) / ((2 + M) * Real.sqrt ((1 : ℕ) : ℝ)) = -y := by
        dsimp only [y]; simp; ring
      rw [harg]
      norm_num
    have hrpow_lt : Real.exp (-y) ^ γ₂ < (3 / 32 : ℝ) / 16 :=
      (exp_neg_rpow_le hy_nn hγ₂.le).trans_lt hexp_2
    have hsum_lt : 4 * ((1 : ℕ) : ℝ) * (((8 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) *
        Real.exp (-a₃'' * (N : ℝ) * (1 / 4 - 1 * 0 / 2) / (2 * (2 + M))) +
        ((8 : ℕ) : ℝ) * ((((8 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) *
          Real.exp (-(N : ℝ) * b₂ * (1 / 4) / ((2 + M) * Real.sqrt ((1 : ℕ) : ℝ)))) /
          ((8 : ℕ) : ℝ)) ^ γ₂ < 3 / 32 := by
      rw [hp_eq]
      norm_num at hexp_1 hrpow_lt ⊢
      linarith
    have hmono : (globalMeasure 𝒟 n).real (BigSum0 ∩ GoodAE) ≤
        (globalMeasure 𝒟 n).real {samp |
          let wLocal := localTrainGD 𝒲 (scaledLqGrad M) n samp 1 1 0
          let ω := fun c ↦
            trimmedMeanGD 𝒲 (scaledLqGrad M) n samp (1 / 4) 1 1 0 (clusterNodes 𝒞₀ (some c))
          ¬ EquivOptClustering (recluster (activeClusters 𝒞₀) ω wLocal) CStar ∧
          ¬ EquivOptClustering
            (refineStep 𝒲 (scaledLqGrad M) n samp wLocal (1 / 4) 1 1 4 1 0 𝒞₀).1 CStar} :=
      measureReal_mono hbad_on (measure_ne_top _ _)
    exact hsum_lt.trans_le (hGoodAE_real.trans hmono)

end LemMergeAndRecluster

end Papers.arxiv_2210_11538

end
