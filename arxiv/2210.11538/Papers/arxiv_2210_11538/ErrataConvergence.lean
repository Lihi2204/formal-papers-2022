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

public import Papers.arxiv_2210_11538.Errata

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Counterexamples and Source Discrepancy Witnesses for `arXiv:2210.11538v1` (Part II)

Constructs explicit, compiling Lean 4 counterexamples on genuine `IsRegularSampleLoss`,
`IsBoundedClosedConvex`, `IsClusteringStructure`, and `globalMeasure` models for the
trimmed-mean and cluster-convergence discrepancies in `arXiv:2210.11538`
(with `prop:lin_reg`, `lem:conv_node`, and `thm:init` counterexamples in `Errata.lean`,
`lem:cluster_recover`, `lem:merge_error`, `lem:recluster`, `thm:refine`, and Multi-step `REFINE()`
counterexamples in `ErrataMultiStep.lean`, and `thm:convergence` in `ErrataConvergenceThm.lean`):

1. **Lemma `lem:trmean` (`proof.tex:503–518`)**:
   - `erratum_euclidLipNorm_strict_ineq_counterexample`: refutes `L̂ > L_k` at `d = 1`.
   - `erratum_lem_trmean_missing_het_counterexample`: even at `ε₁ = 0` and zero cluster impurities
     (`α = 0`), intra-cluster gradient heterogeneity forces `‖g_c(w) - ∇F_c(w)‖ = 3 / 4` almost
     surely for all `n`.
2. **Lemma `lem:cluster_conv` (`proof.tex:412–423`)**:
   - `erratum_lem_cluster_conv_missing_het_counterexample`: missing gradient heterogeneity causes
     `‖ω_{c,T} - ω_c^*‖ = 1 / 40 > 0` for all `T ≥ 1` and `n` at `α = 0`, `μ = L = η = 1`.
   - `erratum_lem_cluster_conv_missing_alpha_counterexample`: missing impurity condition `α ≤ β`
     causes `‖ω_{c,T} - ω_c^*‖ = 1 / 3 > 0` for all `T ≥ 1` and `n` even at `ε₁ = 0`, `H_grad = 0`.

## Main declarations

* `Papers.arxiv_2210_11538.erratum_euclidLipNorm_strict_ineq_counterexample`,
  `Papers.arxiv_2210_11538.erratum_lem_trmean_missing_het_counterexample`,
  `Papers.arxiv_2210_11538.erratum_lem_cluster_conv_missing_het_counterexample`,
  `Papers.arxiv_2210_11538.erratum_lem_cluster_conv_missing_alpha_counterexample`.

## Source correspondence

* `proof.tex`: Appendix D.6 and
  Appendix D.7.

## Formalization Notes

See `Papers/arxiv_2210_11538/README.md`, `Papers/arxiv_2210_11538/Errata.lean`,
`Papers/arxiv_2210_11538/ErrataMultiStep.lean`, and
`Papers/arxiv_2210_11538/ErrataConvergenceThm.lean`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Optimization ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2210_11538

/-! ### 1. Erratum 3: Trimmed-Mean and Cluster-Convergence Counterexamples -/

section Erratum3

private def unitClamp (t : ℝ) : ℝ := max 0 (min 1 t)

private lemma unitClamp_nonneg (t : ℝ) : 0 ≤ unitClamp t :=
  le_max_left _ _

private lemma unitClamp_le_one (t : ℝ) : unitClamp t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma unitClamp_of_le_zero {t : ℝ} (ht : t ≤ 0) : unitClamp t = 0 := by
  rw [unitClamp, min_eq_right (ht.trans zero_le_one), max_eq_left ht]

private lemma unitClamp_of_one_le {t : ℝ} (ht : 1 ≤ t) : unitClamp t = 1 := by
  rw [unitClamp, min_eq_left ht, max_eq_right zero_le_one]

private def scaledQuadLoss (w : EuclideanSpace ℝ (Fin 1)) (z : ℝ) : ℝ :=
  ((1 + 3 * unitClamp z) / 2) * ‖w - ofCoord ![2 * unitClamp (z - 2)]‖ ^ 2

private def scaledQuadGrad (w : EuclideanSpace ℝ (Fin 1)) (z : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  (1 + 3 * unitClamp z) • (w - ofCoord ![2 * unitClamp (z - 2)])

private lemma scaledQuadLoss_hasFDerivAt (w : EuclideanSpace ℝ (Fin 1)) (z : ℝ) :
    HasFDerivAt (fun u ↦ scaledQuadLoss u z) (innerSL ℝ (scaledQuadGrad w z)) w := by
  let α : ℝ := 1 + 3 * unitClamp z
  let c : EuclideanSpace ℝ (Fin 1) := ofCoord ![2 * unitClamp (z - 2)]
  have hfun : (fun u ↦ scaledQuadLoss u z) = fun u ↦ α * (1 / 2 * ‖u - c‖ ^ 2) := by
    ext u
    dsimp only [scaledQuadLoss, α, c]
    ring
  rw [hfun]
  have hhalf := (TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := EuclideanSpace ℝ (Fin 1))
    (L := 1) zero_le_one).hasFDerivAt (w - c)
  have hcomp := hhalf.comp w ((hasFDerivAt_id w).sub_const c)
  have hsm := hcomp.const_smul α
  refine hsm.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.smul_apply,
    Function.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, real_inner_smul_left,
    smul_eq_mul, scaledQuadGrad, α, c]
  ring

private lemma isRegularSampleLoss_scaledQuadLoss :
    IsRegularSampleLoss (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 3)
      1 4 (fun _ ↦ 20) scaledQuadLoss scaledQuadGrad := by
  refine ⟨zero_lt_one, by norm_num, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · let α : ℝ := 1 + 3 * unitClamp z
    let c : EuclideanSpace ℝ (Fin 1) := ofCoord ![2 * unitClamp (z - 2)]
    have hα_ge : 1 ≤ α := by linarith [unitClamp_nonneg z]
    have hα_nn : 0 ≤ α := by linarith
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h0 := (TauCeti.strongConvexOn_half_mul_norm_sq (E := EuclideanSpace ℝ (Fin 1)) 1).2
      (mem_univ (x - c)) (mem_univ (y - c)) ha hb hab
    have hxy : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
      calc
        (a • x + b • y) - c = (a • x + b • y) - (a + b) • c := by rw [hab, one_smul]
        _ = a • (x - c) + b • (y - c) := by rw [add_smul, smul_sub, smul_sub]; abel
    have hsub : (x - c) - (y - c) = x - y := by abel
    dsimp only at h0
    rw [← hxy, hsub, smul_eq_mul, smul_eq_mul] at h0
    have hmul := mul_le_mul_of_nonneg_left h0 hα_nn
    have hineq : a * b * (1 / 2 * ‖x - y‖ ^ 2) ≤ α * (a * b * (1 / 2 * ‖x - y‖ ^ 2)) :=
      le_mul_of_one_le_left (by positivity) hα_ge
    change α / 2 * ‖a • x + b • y - c‖ ^ 2 ≤
      a * (α / 2 * ‖x - c‖ ^ 2) + b * (α / 2 * ‖y - c‖ ^ 2) - a * b * (1 / 2 * ‖x - y‖ ^ 2)
    linarith
  · refine ⟨by norm_num, fun w ↦ scaledQuadLoss_hasFDerivAt w z, fun x y ↦ ?_⟩
    have hα_nn : 0 ≤ 1 + 3 * unitClamp z := by linarith [unitClamp_nonneg z]
    have hα_le : 1 + 3 * unitClamp z ≤ 4 := by linarith [unitClamp_le_one z]
    have hdiff : scaledQuadGrad x z - scaledQuadGrad y z =
        (1 + 3 * unitClamp z) • (x - y) := by
      dsimp only [scaledQuadGrad]
      rw [← smul_sub]
      congr 1
      abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg hα_nn]
    exact mul_le_mul_of_nonneg_right hα_le (norm_nonneg _)
  · refine ⟨fun _ ↦ by norm_num, fun w ↦ scaledQuadLoss_hasFDerivAt w z, fun w hw k ↦ ?_⟩
    have hk : k = 0 := Fin.eq_zero k
    subst hk
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hw0 : |coord w 0| ≤ 3 := (abs_coord_one_eq_norm w).le.trans hw
    have hα_nn : 0 ≤ 1 + 3 * unitClamp z := by linarith [unitClamp_nonneg z]
    have hα_le : 1 + 3 * unitClamp z ≤ 4 := by linarith [unitClamp_le_one z]
    have hc_le : |2 * unitClamp (z - 2)| ≤ 2 := by
      rw [abs_of_nonneg (mul_nonneg zero_le_two (unitClamp_nonneg _))]
      linarith [unitClamp_le_one (z - 2)]
    dsimp only [scaledQuadGrad]
    rw [coord_smul, coord_sub, coord_ofCoord, Matrix.cons_val_zero, abs_mul,
      abs_of_nonneg hα_nn]
    have hsub : |coord w 0 - 2 * unitClamp (z - 2)| ≤ 5 :=
      (abs_sub _ _).trans ((add_le_add hw0 hc_le).trans (by norm_num))
    nlinarith

private lemma nodeMinimizer_scaledQuadLoss_dirac {m : ℕ} (𝒟 : Fin m → Measure ℝ)
    (i : Fin m) {z : ℝ} (hz : 𝒟 i = Measure.dirac z)
    (hmem : ofCoord ![2 * unitClamp (z - 2)] ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 3) :
    nodeMinimizer scaledQuadLoss 𝒟 (Metric.closedBall 0 3) i =
      ofCoord ![2 * unitClamp (z - 2)] := by
  let 𝒲 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 3
  let u : EuclideanSpace ℝ (Fin 1) := ofCoord ![2 * unitClamp (z - 2)]
  have hpop : ∀ w : EuclideanSpace ℝ (Fin 1),
      popLoss scaledQuadLoss 𝒟 i w = scaledQuadLoss w z := fun w ↦ by
    rw [popLoss_def, hz, integral_dirac]
  have hex : ∃ w ∈ 𝒲, IsMinOn (popLoss scaledQuadLoss 𝒟 i) 𝒲 w := by
    refine ⟨u, hmem, fun w _ ↦ ?_⟩
    change popLoss scaledQuadLoss 𝒟 i u ≤ popLoss scaledQuadLoss 𝒟 i w
    rw [hpop, hpop]
    dsimp only [scaledQuadLoss, u]
    rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
    positivity [unitClamp_nonneg z]
  have hspec := argminOn_spec hex
  have hle : popLoss scaledQuadLoss 𝒟 i (argminOn (popLoss scaledQuadLoss 𝒟 i) 𝒲) ≤
      popLoss scaledQuadLoss 𝒟 i u := hspec.2 hmem
  rw [hpop, hpop] at hle
  dsimp only [scaledQuadLoss, u] at hle
  rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at hle
  have hα_pos : 0 < (1 + 3 * unitClamp z) / 2 := by linarith [unitClamp_nonneg z]
  have hnorm_nonpos : ‖argminOn (popLoss scaledQuadLoss 𝒟 i) 𝒲 - u‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hle hα_pos
  have hnorm_zero : ‖argminOn (popLoss scaledQuadLoss 𝒟 i) 𝒲 - u‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hnorm_nonpos (sq_nonneg _))
  rw [nodeMinimizer_def]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

lemma real_exp_neg_mul_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ -c * (n : ℝ)) atTop atBot := by
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) hnat
  exact Real.tendsto_exp_atBot.comp hlim

lemma measureReal_ge_one_of_compl_null {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G T : Set Ω}
    (hGc : μ Gᶜ = 0) (hsub : G ⊆ T) :
    (1 : ℝ) ≤ μ.real T := by
  have hGc_real : μ.real Gᶜ = 0 := by simp [Measure.real, hGc]
  have hunion_eq : (Set.univ : Set Ω) = G ∪ Gᶜ := (Set.union_compl_self G).symm
  have h1 : μ.real (G ∪ Gᶜ) = 1 := by rw [← hunion_eq, probReal_univ]
  have hunion_le := measureReal_union_le (μ := μ) G Gᶜ
  have hG_ge : (1 : ℝ) ≤ μ.real G := by linarith [h1, hunion_le, hGc_real]
  exact hG_ge.trans (measureReal_mono hsub (measure_ne_top _ _))

lemma exists_sample_threshold_two_exp {M c₁ c₂ k : ℝ}
    (hM : 0 ≤ M) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hk : 0 ≤ k) :
    ∃ N₀ : ℕ, ∀ {m : ℕ} [NeZero m] (n : Fin m → ℕ), (∀ i, N₀ ≤ n i) →
      (∀ i, 0 < n i) ∧
      M * (Real.exp (-c₁ * (minSampleSize n : ℝ)) +
        k * Real.exp (-c₂ * (minSampleSize n : ℝ))) < 1 / 2 := by
  have htend : Tendsto (fun N : ℕ ↦
      M * (Real.exp (-c₁ * (N : ℝ)) + k * Real.exp (-c₂ * (N : ℝ)))) atTop (𝓝 0) := by
    have h1 := real_exp_neg_mul_tendsto_zero hc₁
    have h2 := (real_exp_neg_mul_tendsto_zero hc₂).const_mul k
    simpa using (h1.add h2).const_mul M
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend) (1 / 2) (by norm_num)
  refine ⟨max N₁ 1, fun {m} _ n hn ↦ ⟨?_, ?_⟩⟩
  · exact fun i ↦ lt_of_lt_of_le (by omega : 0 < max N₁ 1) (hn i)
  · have hn_min : N₁ ≤ minSampleSize n := by
      rw [minSampleSize_def]
      rcases Finset.mem_image.mp (Finset.min'_mem _ (Finset.univ_nonempty.image n)) with
        ⟨i, _, hi⟩
      rw [← hi]
      exact (le_max_left N₁ 1).trans (hn i)
    have hdist := hN₁ (minSampleSize n) hn_min
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact hdist

/-- Refutation of `L̂ > L_k` (`proof.tex:518`): at `d = 1`, `euclidLipNorm Lcoord = Lcoord 0`. -/
theorem erratum_euclidLipNorm_strict_ineq_counterexample :
    ∃ (d : ℕ) (_ : NeZero d) (Lcoord : Fin d → ℝ),
      (∀ k : Fin d, 0 < Lcoord k) ∧ ∃ k : Fin d, ¬ Lcoord k < euclidLipNorm Lcoord := by
  refine ⟨1, inferInstance, fun _ ↦ 1, fun _ ↦ zero_lt_one, 0, ?_⟩
  rw [euclidLipNorm_def, Fin.sum_univ_one]
  norm_num

/-- Counterexample to Lemma `lem:trmean` (`proof.tex:503–513`): even with `ε₁ = 0` (`nodeMinimizer`
identical across cluster `0`) and zero cluster impurities (`α = 0`, `S = clusterNodes CStar 0`),
intra-cluster gradient heterogeneity gives `‖trimmedMeanFinset ... - clusterPopGrad ...‖ = 3 / 4`
almost surely at `w = ofCoord ![1]` for every sample-size vector `n`, refuting the concentration
bound for any `(r, s, δ)` below `3 / 4` and sufficiently large `n`. -/
theorem erratum_lem_trmean_missing_het_counterexample :
    ∃ (d m C : ℕ) (_ : NeZero d) (_ : NeZero m) (_ : NeZero C)
      (𝒲 : Set (EuclideanSpace ℝ (Fin d))) (μ L D ε₁ ε₂ β : ℝ)
      (Lcoord : Fin d → ℝ)
      (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
      (gradF : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
      (𝒟 : Fin m → Measure ℝ) (_ : ∀ i, IsProbabilityMeasure (𝒟 i))
      (CStar : Fin m → Fin C) (w : EuclideanSpace ℝ (Fin d)),
      IsRegularSampleLoss 𝒲 μ L Lcoord f gradF ∧
      IsBoundedClosedConvex 𝒲 D ∧
      0 < euclidLipNorm Lcoord ∧
      IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂ ∧
      ε₁ = 0 ∧ 0 < β ∧ β < 1 / 2 ∧ w ∈ 𝒲 ∧
      ∀ (r s δ : ℝ), 0 < r → 0 < s → 0 < δ →
        let thresh : ℝ :=
          Real.sqrt (2 * (d : ℝ)) * (r + 3 * β * s) / (1 - 2 * β) +
            Real.sqrt 2 * (2 * (1 + 3 * β)) / (1 - 2 * β) * δ * euclidLipNorm Lcoord
        thresh < 3 / 4 →
        ∃ N₀ : ℕ, ∀ (n : Fin m → ℕ), (∀ i, N₀ ≤ n i) →
          let S_c : ℕ := (clusterNodes CStar 0).card
          let Lhat : ℝ := euclidLipNorm Lcoord
          let paper_rhs : ℝ :=
            2 * (d : ℝ) * (1 + D / δ) ^ d *
              (Real.exp (-(S_c : ℝ) * (minSampleSize n : ℝ) *
                  min (r / (2 * Lhat)) (r ^ 2 / (2 * Lhat ^ 2))) +
                (S_c : ℝ) *
                  Real.exp (-(minSampleSize n : ℝ) *
                    min (s / (2 * Lhat)) (s ^ 2 / (2 * Lhat ^ 2))))
          paper_rhs <
            (globalMeasure 𝒟 n).real {samp |
              thresh ≤ ‖trimmedMeanFinset β (clusterNodes CStar 0)
                (fun i ↦ empGrad gradF n samp i w) -
                clusterPopGrad gradF 𝒟 CStar 0 w‖} := by
  let 𝒲 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 3
  let Lcoord : Fin 1 → ℝ := fun _ ↦ 20
  let 𝒟 : Fin 8 → Measure ℝ := fun i ↦
    if i.1 = 0 then Measure.dirac 0
    else if i.1 < 4 then Measure.dirac 1
    else Measure.dirac 3
  have h𝒟_prob : ∀ i : Fin 8, IsProbabilityMeasure (𝒟 i) := fun i ↦ by
    dsimp only [𝒟]
    split_ifs <;> infer_instance
  let CStar : Fin 8 → Fin 2 := fun i ↦ if i.1 < 4 then 0 else 1
  let w : EuclideanSpace ℝ (Fin 1) := ofCoord ![1]
  have h0_eq : ofCoord ![(0 : ℝ)] = 0 := by
    ext k
    have hk : k = 0 := Fin.eq_zero k
    subst hk
    simp
  have h𝒲 : IsBoundedClosedConvex 𝒲 6 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num]
    exact isBoundedClosedConvex_closedBall (d := 1) (D₀ := 3) (by norm_num)
  have hLhat : euclidLipNorm Lcoord = 20 := by
    rw [euclidLipNorm_def, Fin.sum_univ_one]
    dsimp only [Lcoord]
    exact Real.sqrt_sq (by norm_num)
  have hw0_mem : ofCoord ![2 * unitClamp (0 - 2)] ∈ 𝒲 := by
    rw [unitClamp_of_le_zero (by norm_num), mul_zero, h0_eq]
    exact Metric.mem_closedBall_self (by norm_num)
  have hw1_mem : ofCoord ![2 * unitClamp (1 - 2)] ∈ 𝒲 := by
    rw [unitClamp_of_le_zero (by norm_num), mul_zero, h0_eq]
    exact Metric.mem_closedBall_self (by norm_num)
  have hw3_mem : ofCoord ![2 * unitClamp (3 - 2)] ∈ 𝒲 := by
    rw [unitClamp_of_one_le (by norm_num)]
    rw [Metric.mem_closedBall, dist_zero_right, norm_ofCoord_one]
    norm_num
  have hnode : ∀ i : Fin 8, nodeMinimizer scaledQuadLoss 𝒟 𝒲 i =
      if i.1 < 4 then 0 else ofCoord ![2] := fun i ↦ by
    have hm0 : nodeMinimizer scaledQuadLoss 𝒟 𝒲 0 = 0 := by
      have hm := nodeMinimizer_scaledQuadLoss_dirac 𝒟 0 rfl hw0_mem
      rw [unitClamp_of_le_zero (by norm_num), mul_zero, h0_eq] at hm
      exact hm
    have hm1 : ∀ j : Fin 8, 𝒟 j = Measure.dirac 1 →
        nodeMinimizer scaledQuadLoss 𝒟 𝒲 j = 0 := fun j hj ↦ by
      have hm := nodeMinimizer_scaledQuadLoss_dirac 𝒟 j hj hw1_mem
      rw [unitClamp_of_le_zero (by norm_num), mul_zero, h0_eq] at hm
      exact hm
    have hm3 : ∀ j : Fin 8, 𝒟 j = Measure.dirac 3 →
        nodeMinimizer scaledQuadLoss 𝒟 𝒲 j = ofCoord ![2] := fun j hj ↦ by
      have hm := nodeMinimizer_scaledQuadLoss_dirac 𝒟 j hj hw3_mem
      rw [unitClamp_of_one_le (by norm_num), mul_one] at hm
      exact hm
    fin_cases i
    · exact hm0
    · exact hm1 1 rfl
    · exact hm1 2 rfl
    · exact hm1 3 rfl
    · exact hm3 4 rfl
    · exact hm3 5 rfl
    · exact hm3 6 rfl
    · exact hm3 7 rfl
  have hclust : IsClusteringStructure (nodeMinimizer scaledQuadLoss 𝒟 𝒲) CStar 0 2 := by
    refine ⟨le_rfl, zero_lt_two, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [hnode i, hnode j]
      fin_cases i <;> fin_cases j <;> simp_all [CStar]
    · rw [hnode i, hnode j]
      fin_cases i <;> fin_cases j <;> simp_all [CStar, norm_ofCoord_one]
  have hw_mem : w ∈ 𝒲 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_ofCoord_one]
    norm_num
  have hSc : (clusterNodes CStar 0).card = 4 := by decide
  have hcgrad : clusterPopGrad scaledQuadGrad 𝒟 CStar 0 w = ofCoord ![13 / 4] := by
    rw [clusterPopGrad_def, subsetPopGrad_def, hSc]
    have hcl0 : clusterNodes CStar 0 = ({0, 1, 2, 3} : Finset (Fin 8)) := by decide
    have hpop : ∀ (i : Fin 8) (z : ℝ), 𝒟 i = Measure.dirac z →
        popGrad scaledQuadGrad 𝒟 i w = scaledQuadGrad w z := fun i z hz ↦ by
      rw [popGrad_def, hz, integral_dirac]
    rw [hcl0]
    have hp0 : popGrad scaledQuadGrad 𝒟 0 w = ofCoord ![1] := by
      rw [hpop 0 0 rfl]
      ext k; have hk : k = 0 := Fin.eq_zero k; subst hk
      simp only [scaledQuadGrad, w, coord_smul, coord_sub, coord_ofCoord, Matrix.cons_val_zero]
      rw [unitClamp_of_le_zero le_rfl, unitClamp_of_le_zero (by norm_num)]
      norm_num
    have hp1 : popGrad scaledQuadGrad 𝒟 1 w = ofCoord ![4] := by
      rw [hpop 1 1 rfl]
      ext k; have hk : k = 0 := Fin.eq_zero k; subst hk
      simp only [scaledQuadGrad, w, coord_smul, coord_sub, coord_ofCoord, Matrix.cons_val_zero]
      rw [unitClamp_of_one_le le_rfl, unitClamp_of_le_zero (by norm_num)]
      norm_num
    have hp2 : popGrad scaledQuadGrad 𝒟 2 w = ofCoord ![4] := by
      rw [hpop 2 1 rfl]
      ext k; have hk : k = 0 := Fin.eq_zero k; subst hk
      simp only [scaledQuadGrad, w, coord_smul, coord_sub, coord_ofCoord, Matrix.cons_val_zero]
      rw [unitClamp_of_one_le le_rfl, unitClamp_of_le_zero (by norm_num)]
      norm_num
    have hp3 : popGrad scaledQuadGrad 𝒟 3 w = ofCoord ![4] := by
      rw [hpop 3 1 rfl]
      ext k; have hk : k = 0 := Fin.eq_zero k; subst hk
      simp only [scaledQuadGrad, w, coord_smul, coord_sub, coord_ofCoord, Matrix.cons_val_zero]
      rw [unitClamp_of_one_le le_rfl, unitClamp_of_le_zero (by norm_num)]
      norm_num
    rw [Finset.sum_insert (by decide : (0 : Fin 8) ∉ ({1, 2, 3} : Finset (Fin 8))),
      Finset.sum_insert (by decide : (1 : Fin 8) ∉ ({2, 3} : Finset (Fin 8))),
      Finset.sum_insert (by decide : (2 : Fin 8) ∉ ({3} : Finset (Fin 8))),
      Finset.sum_singleton, hp0, hp1, hp2, hp3]
    ext k; have hk : k = 0 := Fin.eq_zero k; subst hk
    simp only [coord_smul, coord_add, coord_ofCoord]
    norm_num
  refine ⟨1, 8, 2, inferInstance, inferInstance, inferInstance, 𝒲, 1, 4, 6, 0, 2, 1 / 4, Lcoord,
    scaledQuadLoss, scaledQuadGrad, 𝒟, h𝒟_prob, CStar, w, isRegularSampleLoss_scaledQuadLoss,
    h𝒲, by rw [hLhat]; norm_num, hclust, rfl, by norm_num, by norm_num, hw_mem, ?_⟩
  intro r s δ hr hs hδ thresh hthresh
  let c₁ : ℝ := 4 * min (r / (2 * 20)) (r ^ 2 / (2 * 20 ^ 2))
  let c₂ : ℝ := min (s / (2 * 20)) (s ^ 2 / (2 * 20 ^ 2))
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  let M_vol : ℝ := 2 * (1 : ℝ) * (1 + 6 / δ) ^ 1
  have hM_pos : 0 < M_vol := by dsimp only [M_vol]; positivity
  obtain ⟨N₀, hN₀⟩ := exists_sample_threshold_two_exp hM_pos.le hc₁ hc₂ (by norm_num : (0 : ℝ) ≤ 4)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨hn_pos, htail_lt⟩ := hN₀ n hn
  let Good0 : Set ((i : Fin 8) → Fin (n i) → ℝ) := {samp | ∀ j : Fin (n 0), samp 0 j = 0}
  let Good1 : Set ((i : Fin 8) → Fin (n i) → ℝ) := {samp | ∀ j : Fin (n 1), samp 1 j = 1}
  let Good2 : Set ((i : Fin 8) → Fin (n i) → ℝ) := {samp | ∀ j : Fin (n 2), samp 2 j = 1}
  let Good3 : Set ((i : Fin 8) → Fin (n i) → ℝ) := {samp | ∀ j : Fin (n 3), samp 3 j = 1}
  let GoodAE : Set ((i : Fin 8) → Fin (n i) → ℝ) := Good0 ∩ (Good1 ∩ (Good2 ∩ Good3))
  let Target : Set ((i : Fin 8) → Fin (n i) → ℝ) :=
    {samp | thresh ≤ ‖trimmedMeanFinset (1 / 4) (clusterNodes CStar 0)
      (fun i ↦ empGrad scaledQuadGrad n samp i w) -
      clusterPopGrad scaledQuadGrad 𝒟 CStar 0 w‖}
  have hGoodAE_sub : GoodAE ⊆ Target := by
    intro samp ⟨hs0, hs1, hs2, hs3⟩
    let S := clusterNodes CStar 0
    let v : Fin 4 → ℝ := fun r ↦
      coord (empGrad scaledQuadGrad n samp ((S.equivFin.symm r).1) w) 0
    have hemp_coord : ∀ i : Fin 8, ∀ z : ℝ, (∀ j : Fin (n i), samp i j = z) →
        coord (empGrad scaledQuadGrad n samp i w) 0 =
          (1 + 3 * unitClamp z) * (1 - 2 * unitClamp (z - 2)) := fun i z hsz ↦ by
      have hni_pos : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (hn_pos i)
      rw [empGrad_def, coord_smul, coord_sum]
      have hsum : ∑ j : Fin (n i), coord (scaledQuadGrad w (samp i j)) 0 =
          (n i : ℝ) * ((1 + 3 * unitClamp z) * (1 - 2 * unitClamp (z - 2))) := by
        calc
          ∑ j : Fin (n i), coord (scaledQuadGrad w (samp i j)) 0
            = ∑ _j : Fin (n i), (1 + 3 * unitClamp z) * (1 - 2 * unitClamp (z - 2)) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [hsz j]
                dsimp only [scaledQuadGrad, w]
                simp [coord_smul, coord_sub, coord_ofCoord]
          _ = (n i : ℝ) * ((1 + 3 * unitClamp z) * (1 - 2 * unitClamp (z - 2))) := by simp
      rw [hsum]
      field_simp [hni_pos.ne']
    have hc0 : coord (empGrad scaledQuadGrad n samp 0 w) 0 = 1 := by
      rw [hemp_coord 0 0 hs0, unitClamp_of_le_zero le_rfl,
        unitClamp_of_le_zero (by norm_num)]
      norm_num
    have hc1 : coord (empGrad scaledQuadGrad n samp 1 w) 0 = 4 := by
      rw [hemp_coord 1 1 hs1, unitClamp_of_one_le le_rfl,
        unitClamp_of_le_zero (by norm_num)]
      norm_num
    have hc2 : coord (empGrad scaledQuadGrad n samp 2 w) 0 = 4 := by
      rw [hemp_coord 2 1 hs2, unitClamp_of_one_le le_rfl,
        unitClamp_of_le_zero (by norm_num)]
      norm_num
    have hc3 : coord (empGrad scaledQuadGrad n samp 3 w) 0 = 4 := by
      rw [hemp_coord 3 1 hs3, unitClamp_of_one_le le_rfl,
        unitClamp_of_le_zero (by norm_num)]
      norm_num
    let i₀ : Fin 4 := S.equivFin ⟨0, by decide⟩
    have hv_three : ∃ r₀ : Fin 4, v r₀ = 1 ∧ ∀ r : Fin 4, r ≠ r₀ → v r = 4 := by
      refine ⟨i₀, ?_, fun r hr ↦ ?_⟩
      · have h0' : (S.equivFin.symm i₀).1 = 0 :=
          congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨0, by decide⟩)
        dsimp only [v]
        rw [h0', hc0]
      · have hne0 : (S.equivFin.symm r).1 ≠ 0 := by
          intro heq0
          apply hr
          exact S.equivFin.symm_apply_eq.mp (Subtype.ext heq0)
        have hm' : (S.equivFin.symm r).1 ∈ ({0, 1, 2, 3} : Finset (Fin 8)) :=
          (S.equivFin.symm r).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
        dsimp only [v]
        rcases hm' with h | h | h | h
        · exact absurd h hne0
        · rw [h]; exact hc1
        · rw [h]; exact hc2
        · rw [h]; exact hc3
    have htm1 : trimmedMean1D (1 / 4) v = 4 :=
      trimmedMean1D_four_one_three_ge (by norm_num) hv_three
    have htm_eq : trimmedMeanFinset (1 / 4) S (fun i ↦ empGrad scaledQuadGrad n samp i w) =
        ofCoord ![4] := by
      ext k; have hk : k = 0 := Fin.eq_zero k; subst hk
      rw [trimmedMeanFinset_def, coord_trimmedMean, coord_ofCoord, Matrix.cons_val_zero]
      exact htm1
    have hnorm : ‖trimmedMeanFinset (1 / 4) S (fun i ↦ empGrad scaledQuadGrad n samp i w) -
        clusterPopGrad scaledQuadGrad 𝒟 CStar 0 w‖ = 3 / 4 := by
      rw [htm_eq, hcgrad, ← abs_coord_one_eq_norm, coord_sub, coord_ofCoord, coord_ofCoord,
        Matrix.cons_val_zero]
      norm_num
    change thresh ≤ ‖trimmedMeanFinset (1 / 4) S (fun i ↦ empGrad scaledQuadGrad n samp i w) -
      clusterPopGrad scaledQuadGrad 𝒟 CStar 0 w‖
    linarith
  have hG0 : globalMeasure 𝒟 n Good0ᶜ = 0 := ae_iff.mp (globalMeasure_dirac_ae 𝒟 n 0 rfl)
  have hG1 : globalMeasure 𝒟 n Good1ᶜ = 0 := ae_iff.mp (globalMeasure_dirac_ae 𝒟 n 1 rfl)
  have hG2 : globalMeasure 𝒟 n Good2ᶜ = 0 := ae_iff.mp (globalMeasure_dirac_ae 𝒟 n 2 rfl)
  have hG3 : globalMeasure 𝒟 n Good3ᶜ = 0 := ae_iff.mp (globalMeasure_dirac_ae 𝒟 n 3 rfl)
  have hGc : globalMeasure 𝒟 n GoodAEᶜ = 0 := by
    have hcompl_eq : GoodAEᶜ = Good0ᶜ ∪ (Good1ᶜ ∪ (Good2ᶜ ∪ Good3ᶜ)) := by
      simp only [GoodAE, Set.compl_inter]
    rw [hcompl_eq]
    exact measure_union_null hG0 (measure_union_null hG1 (measure_union_null hG2 hG3))
  have hTarget_ge : (1 : ℝ) ≤ (globalMeasure 𝒟 n).real Target :=
    measureReal_ge_one_of_compl_null (globalMeasure 𝒟 n) hGc hGoodAE_sub
  dsimp only
  rw [hSc, hLhat]
  have harg1 : -(4 : ℝ) * (minSampleSize n : ℝ) * min (r / (2 * 20)) (r ^ 2 / (2 * 20 ^ 2)) =
      -c₁ * (minSampleSize n : ℝ) := by dsimp only [c₁]; ring
  have harg2 : -(minSampleSize n : ℝ) * min (s / (2 * 20)) (s ^ 2 / (2 * 20 ^ 2)) =
      -c₂ * (minSampleSize n : ℝ) := by dsimp only [c₂]; ring
  have hcomb : 2 * ((1 : ℕ) : ℝ) * (1 + 6 / δ) ^ 1 *
      (Real.exp (-((4 : ℕ) : ℝ) * (minSampleSize n : ℝ) *
          min (r / (2 * 20)) (r ^ 2 / (2 * 20 ^ 2))) +
        ((4 : ℕ) : ℝ) *
          Real.exp (-(minSampleSize n : ℝ) * min (s / (2 * 20)) (s ^ 2 / (2 * 20 ^ 2)))) =
      M_vol * (Real.exp (-c₁ * (minSampleSize n : ℝ)) +
        4 * Real.exp (-c₂ * (minSampleSize n : ℝ))) := by
    simp only [Nat.cast_one, Nat.cast_ofNat, harg1, harg2]
    dsimp only [M_vol]
  rw [hcomb]
  dsimp only [Target] at hTarget_ge
  linarith [htail_lt, hTarget_ge]

/-- Counterexample to Lemma `lem:cluster_conv` (`proof.tex:412–423`): even with zero cluster
impurities (`α = 0`, `C = 1`, `CStar = 0`, `IsClusterLabel` holding) and `μ = L = η = 1`,
intra-cluster gradient heterogeneity (`H_grad > 0`, omitted in `lem:cluster_conv`) causes
`‖trimmedMeanGD ... - clusterMinimizer ...‖ = 1 / 40 > 0` almost surely for all `T ≥ 1` and
all sample sizes `n`, whereas `(1 - μ / L)^(T / 2) * D = 0` and the paper's probabilistic RHS
tends to `0`. -/
theorem erratum_lem_cluster_conv_missing_het_counterexample :
    ∃ (d m C : ℕ) (_ : NeZero d) (_ : NeZero m) (_ : NeZero C)
      (𝒲 : Set (EuclideanSpace ℝ (Fin d))) (μ L D ε₁ ε₂ α β η : ℝ)
      (Lcoord : Fin d → ℝ)
      (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
      (gradF : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
      (𝒟 : Fin m → Measure ℝ) (_ : ∀ i, IsProbabilityMeasure (𝒟 i))
      (CStar : Fin m → Fin C) (w₀ : EuclideanSpace ℝ (Fin d)),
      IsRegularSampleLoss 𝒲 μ L Lcoord f gradF ∧
      IsBoundedClosedConvex 𝒲 D ∧
      0 < euclidLipNorm Lcoord ∧
      IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂ ∧
      α = 0 ∧ 0 < β ∧ β < 1 / 2 ∧
      0 < η ∧ η ≤ 1 / L ∧ w₀ ∈ 𝒲 ∧
      ∀ (r s δ : ℝ), 0 < r → 0 < s → 0 < δ →
        let thresh : ℝ :=
          Real.sqrt (2 * (d : ℝ)) * (r + 3 * β * s) / (1 - 2 * β) +
            Real.sqrt 2 * (2 * (1 + 3 * β)) / (1 - 2 * β) * δ * euclidLipNorm Lcoord
        (2 / μ) * thresh < 1 / 40 →
        ∃ N₀ : ℕ, ∀ (n : Fin m → ℕ), (∀ i, N₀ ≤ n i) → ∀ T : ℕ, 1 ≤ T →
          let S_c : ℕ := (clusterNodes CStar 0).card
          let Lhat : ℝ := euclidLipNorm Lcoord
          let paper_rhs : ℝ :=
            2 * (d : ℝ) * (1 + D / δ) ^ d *
              (Real.exp (-(1 - α) * (S_c : ℝ) * (minSampleSize n : ℝ) *
                  min (r / (2 * Lhat)) (r ^ 2 / (2 * Lhat ^ 2))) +
                (1 - α) * (S_c : ℝ) *
                  Real.exp (-(minSampleSize n : ℝ) *
                    min (s / (2 * Lhat)) (s ^ 2 / (2 * Lhat ^ 2))))
          paper_rhs <
            (globalMeasure 𝒟 n).real {samp |
              (1 - μ / L) ^ ((T : ℝ) / 2) * D + (2 / μ) * thresh ≤
                ‖trimmedMeanGD 𝒲 gradF n samp β η T w₀ (clusterNodes CStar 0) -
                  clusterMinimizer f 𝒟 𝒲 CStar 0‖} := by
  let 𝒲 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let Lcoord : Fin 1 → ℝ := fun _ ↦ 2
  let 𝒟 : Fin 4 → Measure ℝ := fun i ↦
    if i = 0 then Measure.dirac (-3 / 40) else Measure.dirac (1 / 40)
  have h𝒟_prob : ∀ i : Fin 4, IsProbabilityMeasure (𝒟 i) := fun i ↦ by
    fin_cases i <;> dsimp only [𝒟] <;> infer_instance
  let CStar : Fin 4 → Fin 1 := fun _ ↦ 0
  have hreg : IsRegularSampleLoss 𝒲 1 1 Lcoord (lqLoss 1) (lqGrad 1) :=
    isRegularSampleLoss_lqLoss zero_le_one one_pos le_rfl (by norm_num)
  have h𝒲 := isBoundedClosedConvex_closedBall (d := 1) (D₀ := 1) zero_le_one
  have hLhat : euclidLipNorm Lcoord = 2 := by
    rw [euclidLipNorm_def, Fin.sum_univ_one]
    dsimp only [Lcoord]
    exact Real.sqrt_sq (by norm_num)
  have hnode0 : nodeMinimizer (lqLoss 1) 𝒟 𝒲 0 = ofCoord ![-3 / 40] := by
    rw [nodeMinimizer_def]
    have hF : popLoss (lqLoss 1) 𝒟 0 =
        fun w ↦ ((1 : ℝ) / 2) * ‖w‖ ^ 2 - (-3 / 40) * coord w 0 := by
      ext w
      rw [popLoss_lqLoss 𝒟 1 0 w]
      have hint : ∫ z, clamp1 z ∂(𝒟 0) = -3 / 40 := by
        simp [𝒟, integral_dirac, clamp1_eq_self (by norm_num : |(-3 / 40 : ℝ)| ≤ 1)]
      rw [hint]
    rw [hF, argminOn_quad_interior one_pos (by norm_num), div_one]
  have hnode_pos : ∀ i : Fin 4, i ≠ 0 →
      nodeMinimizer (lqLoss 1) 𝒟 𝒲 i = ofCoord ![1 / 40] := fun i hi ↦ by
    rw [nodeMinimizer_def]
    have h𝒟i : 𝒟 i = Measure.dirac (1 / 40) := by dsimp only [𝒟]; simp [hi]
    have hF : popLoss (lqLoss 1) 𝒟 i =
        fun w ↦ ((1 : ℝ) / 2) * ‖w‖ ^ 2 - (1 / 40) * coord w 0 := by
      ext w
      rw [popLoss_lqLoss 𝒟 1 i w, h𝒟i, integral_dirac,
        clamp1_eq_self (by norm_num : |(1 / 40 : ℝ)| ≤ 1)]
    rw [hF, argminOn_quad_interior one_pos (by norm_num), div_one]
  have hnode : ∀ i : Fin 4, nodeMinimizer (lqLoss 1) 𝒟 𝒲 i =
      if i = 0 then ofCoord ![-3 / 40] else ofCoord ![1 / 40] := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simp [hnode0]
    · simp [hi, hnode_pos i hi]
  have hclust :
      IsClusteringStructure (nodeMinimizer (lqLoss 1) 𝒟 𝒲) CStar (1 / 10) 1 := by
    refine ⟨by norm_num, by norm_num, fun i j _ ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [hnode i, hnode j, ← abs_coord_one_eq_norm]
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj] <;> norm_num
    · exact absurd (Fin.eq_zero (CStar i) ▸ Fin.eq_zero (CStar j) ▸ rfl) hij
  have hSc : (clusterNodes CStar 0).card = 4 := by decide
  have hcl_min : clusterMinimizer (lqLoss 1) 𝒟 𝒲 CStar 0 = 0 := by
    rw [clusterMinimizer_def]
    have hcl0 : clusterNodes CStar 0 = Finset.univ := by decide
    have hF : clusterPopLoss (lqLoss 1) 𝒟 CStar 0 =
        fun w ↦ ((1 : ℝ) / 2) * ‖w‖ ^ 2 - 0 * coord w 0 := by
      ext w
      rw [clusterPopLoss_def, subsetPopLoss_def, hcl0, Finset.card_univ, Fintype.card_fin]
      have h0 : popLoss (lqLoss 1) 𝒟 0 w = (1 / 2) * ‖w‖ ^ 2 - (-3 / 40) * coord w 0 := by
        rw [popLoss_lqLoss 𝒟 1 0 w]
        simp [𝒟, integral_dirac, clamp1_eq_self (by norm_num : |(-3 / 40 : ℝ)| ≤ 1)]
      have hpos : ∀ i : Fin 4, i ≠ 0 →
          popLoss (lqLoss 1) 𝒟 i w = (1 / 2) * ‖w‖ ^ 2 - (1 / 40) * coord w 0 := by
        intro i hi
        have h𝒟i : 𝒟 i = Measure.dirac (1 / 40) := by dsimp only [𝒟]; simp [hi]
        rw [popLoss_lqLoss 𝒟 1 i w, h𝒟i,
          integral_dirac, clamp1_eq_self (by norm_num : |(1 / 40 : ℝ)| ≤ 1)]
      rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide,
        Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
        Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
        Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
        Finset.sum_singleton, h0, hpos 1 (by decide), hpos 2 (by decide), hpos 3 (by decide)]
      ring
    rw [hF, argminOn_quad_interior one_pos (by norm_num)]
    ext k; have hk : k = 0 := Fin.eq_zero k; subst hk; simp
  refine ⟨1, 4, 1, inferInstance, inferInstance, inferInstance, 𝒲, 1, 1, 2 * 1, 1 / 10, 1,
    0, 1 / 4, 1, Lcoord, lqLoss 1, lqGrad 1, 𝒟, h𝒟_prob, CStar, 0, hreg, h𝒲,
    by rw [hLhat]; norm_num, hclust, rfl, by norm_num, by norm_num, zero_lt_one,
    (by norm_num : (1 : ℝ) ≤ 1 / 1), Metric.mem_closedBall_self zero_le_one, ?_⟩
  intro r s δ hr hs hδ thresh hthresh
  let c₁ : ℝ := 4 * min (r / (2 * 2)) (r ^ 2 / (2 * 2 ^ 2))
  let c₂ : ℝ := min (s / (2 * 2)) (s ^ 2 / (2 * 2 ^ 2))
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  let M_vol : ℝ := 2 * (1 : ℝ) * (1 + 2 * 1 / δ) ^ 1
  have hM_pos : 0 < M_vol := by dsimp only [M_vol]; positivity
  obtain ⟨N₀, hN₀⟩ := exists_sample_threshold_two_exp hM_pos.le hc₁ hc₂ (by norm_num : (0 : ℝ) ≤ 4)
  refine ⟨N₀, fun n hn T hT ↦ ?_⟩
  obtain ⟨hn_pos, htail_lt⟩ := hN₀ n hn
  have hT_ne : (T : ℝ) / 2 ≠ 0 := by
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hpow0 : (1 - (1 : ℝ) / 1) ^ ((T : ℝ) / 2) * (2 * 1) = 0 := by
    rw [div_self one_ne_zero, sub_self, Real.zero_rpow hT_ne, zero_mul]
  let Good0 : Set ((i : Fin 4) → Fin (n i) → ℝ) :=
    {samp | ∀ j : Fin (n 0), samp 0 j = -3 / 40}
  let Good1 : Set ((i : Fin 4) → Fin (n i) → ℝ) :=
    {samp | ∀ j : Fin (n 1), samp 1 j = 1 / 40}
  let Good2 : Set ((i : Fin 4) → Fin (n i) → ℝ) :=
    {samp | ∀ j : Fin (n 2), samp 2 j = 1 / 40}
  let Good3 : Set ((i : Fin 4) → Fin (n i) → ℝ) :=
    {samp | ∀ j : Fin (n 3), samp 3 j = 1 / 40}
  let GoodAE : Set ((i : Fin 4) → Fin (n i) → ℝ) := Good0 ∩ (Good1 ∩ (Good2 ∩ Good3))
  let Target : Set ((i : Fin 4) → Fin (n i) → ℝ) :=
    {samp | (1 - (1 : ℝ) / 1) ^ ((T : ℝ) / 2) * (2 * 1) + (2 / 1) * thresh ≤
      ‖trimmedMeanGD 𝒲 (lqGrad 1) n samp (1 / 4) 1 T 0 (clusterNodes CStar 0) -
        clusterMinimizer (lqLoss 1) 𝒟 𝒲 CStar 0‖}
  have hGoodAE_sub : GoodAE ⊆ Target := by
    intro samp ⟨hs0, hs1, hs2, hs3⟩
    let S := clusterNodes CStar 0
    have hemp_coord : ∀ i : Fin 4, ∀ z : ℝ, |z| ≤ 1 →
        (∀ j : Fin (n i), samp i j = z) → ∀ w : EuclideanSpace ℝ (Fin 1),
        coord (empGrad (lqGrad 1) n samp i w) 0 = coord w 0 - z := by
      intro i z hz hsz w
      have hni_pos : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (hn_pos i)
      rw [empGrad_def, coord_smul, coord_sum]
      have hsum : ∑ j : Fin (n i), coord (lqGrad 1 w (samp i j)) 0 =
          (n i : ℝ) * (coord w 0 - z) := by
        calc
          ∑ j : Fin (n i), coord (lqGrad 1 w (samp i j)) 0
            = ∑ _j : Fin (n i), (coord w 0 - z) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [hsz j, lqGrad_def, one_smul, coord_sub, coord_ofCoord,
                  Matrix.cons_val_zero, clamp1_eq_self hz]
          _ = (n i : ℝ) * (coord w 0 - z) := by simp; ring
      rw [hsum]
      field_simp [hni_pos.ne']
    have htm_step : ∀ w : EuclideanSpace ℝ (Fin 1),
        trimmedMeanFinset (1 / 4) S (fun i ↦ empGrad (lqGrad 1) n samp i w) =
          w - ofCoord ![1 / 40] := by
      intro w
      let v : Fin 4 → ℝ := fun r ↦ coord (empGrad (lqGrad 1) n samp ((S.equivFin.symm r).1) w) 0
      let i₀ : Fin 4 := S.equivFin ⟨0, by decide⟩
      have hv0 : coord (empGrad (lqGrad 1) n samp 0 w) 0 = coord w 0 + 3 / 40 := by
        rw [hemp_coord 0 (-3 / 40) (by norm_num) hs0 w]
        ring
      have hv1 : coord (empGrad (lqGrad 1) n samp 1 w) 0 = coord w 0 - 1 / 40 :=
        hemp_coord 1 (1 / 40) (by norm_num) hs1 w
      have hv2 : coord (empGrad (lqGrad 1) n samp 2 w) 0 = coord w 0 - 1 / 40 :=
        hemp_coord 2 (1 / 40) (by norm_num) hs2 w
      have hv3 : coord (empGrad (lqGrad 1) n samp 3 w) 0 = coord w 0 - 1 / 40 :=
        hemp_coord 3 (1 / 40) (by norm_num) hs3 w
      have hv_three : ∃ r₀ : Fin 4, v r₀ = coord w 0 + 3 / 40 ∧
          ∀ r : Fin 4, r ≠ r₀ → v r = coord w 0 - 1 / 40 := by
        refine ⟨i₀, ?_, fun r hr ↦ ?_⟩
        · have h0' : (S.equivFin.symm i₀).1 = 0 :=
            congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨0, by decide⟩)
          dsimp only [v]
          rw [h0', hv0]
        · have hne0 : (S.equivFin.symm r).1 ≠ 0 := by
            intro heq0
            apply hr
            exact S.equivFin.symm_apply_eq.mp (Subtype.ext heq0)
          have hm' : (S.equivFin.symm r).1 ∈ ({0, 1, 2, 3} : Finset (Fin 4)) := by
            exact Finset.mem_univ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
          dsimp only [v]
          rcases hm' with h | h | h | h
          · exact absurd h hne0
          · rw [h]; exact hv1
          · rw [h]; exact hv2
          · rw [h]; exact hv3
      have htm1 : trimmedMean1D (1 / 4) v = coord w 0 - 1 / 40 :=
        trimmedMean1D_four_three_one_le (by linarith) hv_three
      ext k; have hk : k = 0 := Fin.eq_zero k; subst hk
      rw [trimmedMeanFinset_def, coord_trimmedMean, coord_sub, coord_ofCoord,
        Matrix.cons_val_zero]
      exact htm1
    have hstep_all : ∀ w : EuclideanSpace ℝ (Fin 1),
        projGDStep 𝒲 1
          (fun u ↦ trimmedMeanFinset (1 / 4) S (fun i ↦ empGrad (lqGrad 1) n samp i u)) w =
          ofCoord ![1 / 40] := fun w ↦ by
      rw [projGDStep_def, htm_step w, one_smul]
      have hdiff : w - (w - ofCoord ![1 / 40]) = ofCoord ![1 / 40] := by abel
      rw [hdiff]
      refine Optimization.metricProj_eq_self ?_
      rw [Metric.mem_closedBall, dist_zero_right, norm_ofCoord_one]
      norm_num
    have hgd : trimmedMeanGD 𝒲 (lqGrad 1) n samp (1 / 4) 1 T 0 S = ofCoord ![1 / 40] := by
      obtain ⟨T', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
      rw [trimmedMeanGD_def, Function.iterate_succ_apply']
      exact hstep_all _
    have hnorm : ‖trimmedMeanGD 𝒲 (lqGrad 1) n samp (1 / 4) 1 T 0 S -
        clusterMinimizer (lqLoss 1) 𝒟 𝒲 CStar 0‖ = 1 / 40 := by
      rw [hgd, hcl_min, sub_zero, norm_ofCoord_one]
      norm_num
    change (1 - (1 : ℝ) / 1) ^ ((T : ℝ) / 2) * (2 * 1) + (2 / 1) * thresh ≤
      ‖trimmedMeanGD 𝒲 (lqGrad 1) n samp (1 / 4) 1 T 0 S -
        clusterMinimizer (lqLoss 1) 𝒟 𝒲 CStar 0‖
    linarith [hpow0, hnorm, hthresh]
  have hG0 : globalMeasure 𝒟 n Good0ᶜ = 0 := ae_iff.mp (globalMeasure_dirac_ae 𝒟 n 0 rfl)
  have hG1 : globalMeasure 𝒟 n Good1ᶜ = 0 :=
    ae_iff.mp (globalMeasure_dirac_ae 𝒟 n 1 (by dsimp only [𝒟]; simp))
  have hG2 : globalMeasure 𝒟 n Good2ᶜ = 0 :=
    ae_iff.mp (globalMeasure_dirac_ae 𝒟 n 2 (by dsimp only [𝒟]; simp))
  have hG3 : globalMeasure 𝒟 n Good3ᶜ = 0 :=
    ae_iff.mp (globalMeasure_dirac_ae 𝒟 n 3 (by dsimp only [𝒟]; simp))
  have hGc : globalMeasure 𝒟 n GoodAEᶜ = 0 := by
    have hcompl_eq : GoodAEᶜ = Good0ᶜ ∪ (Good1ᶜ ∪ (Good2ᶜ ∪ Good3ᶜ)) := by
      simp only [GoodAE, Set.compl_inter]
    rw [hcompl_eq]
    exact measure_union_null hG0 (measure_union_null hG1 (measure_union_null hG2 hG3))
  have hTarget_ge : (1 : ℝ) ≤ (globalMeasure 𝒟 n).real Target :=
    measureReal_ge_one_of_compl_null (globalMeasure 𝒟 n) hGc hGoodAE_sub
  dsimp only
  rw [hSc, hLhat]
  have harg1 : -(1 - (0 : ℝ)) * (4 : ℝ) * (minSampleSize n : ℝ) *
      min (r / (2 * 2)) (r ^ 2 / (2 * 2 ^ 2)) = -c₁ * (minSampleSize n : ℝ) := by
    dsimp only [c₁]; ring
  have harg2 : -(minSampleSize n : ℝ) * min (s / (2 * 2)) (s ^ 2 / (2 * 2 ^ 2)) =
      -c₂ * (minSampleSize n : ℝ) := by
    dsimp only [c₂]; ring
  have hcomb : 2 * ((1 : ℕ) : ℝ) * (1 + 2 * 1 / δ) ^ 1 *
      (Real.exp (-(1 - 0) * ((4 : ℕ) : ℝ) * (minSampleSize n : ℝ) *
          min (r / (2 * 2)) (r ^ 2 / (2 * 2 ^ 2))) +
        (1 - 0) * ((4 : ℕ) : ℝ) *
          Real.exp (-(minSampleSize n : ℝ) * min (s / (2 * 2)) (s ^ 2 / (2 * 2 ^ 2)))) =
      M_vol * (Real.exp (-c₁ * (minSampleSize n : ℝ)) +
        4 * Real.exp (-c₂ * (minSampleSize n : ℝ))) := by
    simp only [Nat.cast_one, Nat.cast_ofNat, harg1, harg2]
    dsimp only [M_vol]
    ring
  rw [hcomb]
  dsimp only [Target] at hTarget_ge
  linarith [htail_lt, hTarget_ge]

private lemma trimmedMean1D_three {β : ℝ} (hβ1 : β < 1 / 3) (v : Fin 3 → ℝ) :
    trimmedMean1D β v = (v 0 + v 1 + v 2) / 3 := by
  have hq0 : Nat.floor (β * ((3 : ℕ) : ℝ)) = 0 :=
    Nat.floor_eq_zero.mpr (by norm_num; linarith)
  rw [trimmedMean1D_def]
  dsimp only
  have hlen : (1 / ((3 - 2 * Nat.floor (β * ((3 : ℕ) : ℝ)) : ℕ) : ℝ)) = (1 / 3 : ℝ) := by
    rw [hq0]; norm_num
  have hsum : ∑ r : Fin (3 - 2 * Nat.floor (β * ((3 : ℕ) : ℝ))),
      v (Tuple.sort v ⟨Nat.floor (β * ((3 : ℕ) : ℝ)) + r.1, by omega⟩) =
      v 0 + v 1 + v 2 := by
    calc
      ∑ r : Fin (3 - 2 * Nat.floor (β * ((3 : ℕ) : ℝ))),
          v (Tuple.sort v ⟨Nat.floor (β * ((3 : ℕ) : ℝ)) + r.1, by omega⟩)
        = ∑ r : Fin 3, v (Tuple.sort v r) :=
            Finset.sum_bij (fun r _ ↦ ⟨r.1, by have := r.2; omega⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
              (fun r _ ↦ ⟨⟨r.1, by rw [hq0]; exact r.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun r _ ↦ by
                congr 2
                exact Fin.ext (add_eq_right.mpr hq0))
      _ = ∑ i : Fin 3, v i := Equiv.sum_comp (Tuple.sort v) v
      _ = v 0 + v 1 + v 2 := Fin.sum_univ_three _
  rw [hlen, hsum]
  ring

/-- Counterexample to Lemma `lem:cluster_conv` (`proof.tex:412–423`) when `α ≤ β` is omitted:
even with `ε₁ = 0`, zero intra-cluster heterogeneity (`H_grad = 0`), `IsClusterLabel 𝒞₀ CStar
(some 0) 0` holding on `S = clusterNodes 𝒞₀ (some 0)`, and `0 < β < 1/2`, an impurity fraction
`α = 1 / 3 > β = 1 / 4` gives `‖ω_{0,T} - ω_0^*‖ = 1 / 3` almost surely for all `T ≥ 1` and
all `n`, while `(1 - μ / L)^(T / 2) * D = 0` and the paper's RHS tends to `0`. -/
theorem erratum_lem_cluster_conv_missing_alpha_counterexample :
    ∃ (d m C : ℕ) (_ : NeZero d) (_ : NeZero m) (_ : NeZero C)
      (𝒲 : Set (EuclideanSpace ℝ (Fin d))) (μ L D ε₁ ε₂ α β η : ℝ)
      (Lcoord : Fin d → ℝ)
      (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
      (gradF : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
      (𝒟 : Fin m → Measure ℝ) (_ : ∀ i, IsProbabilityMeasure (𝒟 i))
      (CStar : Fin m → Fin C) (𝒞₀ : Fin m → Option (Fin m))
      (w₀ : EuclideanSpace ℝ (Fin d)),
      IsRegularSampleLoss 𝒲 μ L Lcoord f gradF ∧
      IsBoundedClosedConvex 𝒲 D ∧
      0 < euclidLipNorm Lcoord ∧
      IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂ ∧
      ε₁ = 0 ∧
      (∀ w ∈ 𝒲, ∀ (c : Fin C) (i : Fin m), CStar i = c → ∀ k : Fin d,
        |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar c w) k| ≤ 0) ∧
      IsClusterLabel 𝒞₀ CStar (some 0) 0 ∧
      (((clusterNodes 𝒞₀ (some 0)).filter (fun i ↦ CStar i ≠ 0)).card : ℝ) =
        α * ((clusterNodes 𝒞₀ (some 0)).card : ℝ) ∧
      0 < α ∧ α < 1 / 2 ∧ 0 < β ∧ β < 1 / 2 ∧
      0 < η ∧ η ≤ 1 / L ∧ w₀ ∈ 𝒲 ∧
      ∀ (r s δ : ℝ), 0 < r → 0 < s → 0 < δ →
        let thresh : ℝ :=
          Real.sqrt (2 * (d : ℝ)) * (r + 3 * β * s) / (1 - 2 * β) +
            Real.sqrt 2 * (2 * (1 + 3 * β)) / (1 - 2 * β) * δ * euclidLipNorm Lcoord
        (2 / μ) * thresh < 1 / 3 →
        ∃ N₀ : ℕ, ∀ (n : Fin m → ℕ), (∀ i, N₀ ≤ n i) → ∀ T : ℕ, 1 ≤ T →
          let S_c : ℕ := (clusterNodes 𝒞₀ (some 0)).card
          let Lhat : ℝ := euclidLipNorm Lcoord
          let paper_rhs : ℝ :=
            2 * (d : ℝ) * (1 + D / δ) ^ d *
              (Real.exp (-(1 - α) * (S_c : ℝ) * (minSampleSize n : ℝ) *
                  min (r / (2 * Lhat)) (r ^ 2 / (2 * Lhat ^ 2))) +
                (1 - α) * (S_c : ℝ) *
                  Real.exp (-(minSampleSize n : ℝ) *
                    min (s / (2 * Lhat)) (s ^ 2 / (2 * Lhat ^ 2))))
          paper_rhs <
            (globalMeasure 𝒟 n).real {samp |
              (1 - μ / L) ^ ((T : ℝ) / 2) * D + (2 / μ) * thresh ≤
                ‖trimmedMeanGD 𝒲 gradF n samp β η T w₀ (clusterNodes 𝒞₀ (some 0)) -
                  clusterMinimizer f 𝒟 𝒲 CStar 0‖} := by
  let 𝒲 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2
  let Lcoord : Fin 1 → ℝ := fun _ ↦ 3
  let 𝒟 : Fin 3 → Measure ℝ := fun i ↦
    if i.1 < 2 then Measure.dirac 0 else Measure.dirac 1
  have h𝒟_prob : ∀ i : Fin 3, IsProbabilityMeasure (𝒟 i) := fun i ↦ by
    fin_cases i <;> dsimp only [𝒟] <;> infer_instance
  let CStar : Fin 3 → Fin 2 := fun i ↦ if i.1 < 2 then 0 else 1
  let 𝒞₀ : Fin 3 → Option (Fin 3) := fun _ ↦ some 0
  have h0_eq : ofCoord ![(0 : ℝ)] = 0 := by
    ext k; have hk : k = 0 := Fin.eq_zero k; subst hk; simp
  have hreg : IsRegularSampleLoss 𝒲 1 1 Lcoord (lqLoss 1) (lqGrad 1) :=
    isRegularSampleLoss_lqLoss (by norm_num) one_pos le_rfl (by norm_num)
  have h𝒲 := isBoundedClosedConvex_closedBall (d := 1) (D₀ := 2) (by norm_num)
  have hLhat : euclidLipNorm Lcoord = 3 := by
    rw [euclidLipNorm_def, Fin.sum_univ_one]
    dsimp only [Lcoord]
    exact Real.sqrt_sq (by norm_num)
  have hnode0 : nodeMinimizer (lqLoss 1) 𝒟 𝒲 0 = 0 := by
    rw [nodeMinimizer_def]
    have hF : popLoss (lqLoss 1) 𝒟 0 = fun w ↦ ((1 : ℝ) / 2) * ‖w‖ ^ 2 - 0 * coord w 0 := by
      ext w
      rw [popLoss_lqLoss 𝒟 1 0 w]
      simp [𝒟, integral_dirac, clamp1_eq_self (by norm_num : |(0 : ℝ)| ≤ 1)]
    rw [hF, argminOn_quad_interior one_pos (by norm_num)]
    ext k; have hk : k = 0 := Fin.eq_zero k; subst hk; simp
  have hnode1 : nodeMinimizer (lqLoss 1) 𝒟 𝒲 1 = 0 := by
    rw [nodeMinimizer_def]
    have hF : popLoss (lqLoss 1) 𝒟 1 = fun w ↦ ((1 : ℝ) / 2) * ‖w‖ ^ 2 - 0 * coord w 0 := by
      ext w
      rw [popLoss_lqLoss 𝒟 1 1 w]
      simp [𝒟, integral_dirac, clamp1_eq_self (by norm_num : |(0 : ℝ)| ≤ 1)]
    rw [hF, argminOn_quad_interior one_pos (by norm_num)]
    ext k; have hk : k = 0 := Fin.eq_zero k; subst hk; simp
  have hnode2 : nodeMinimizer (lqLoss 1) 𝒟 𝒲 2 = ofCoord ![1] := by
    rw [nodeMinimizer_def]
    have hF : popLoss (lqLoss 1) 𝒟 2 = fun w ↦ ((1 : ℝ) / 2) * ‖w‖ ^ 2 - 1 * coord w 0 := by
      ext w
      rw [popLoss_lqLoss 𝒟 1 2 w]
      simp [𝒟, integral_dirac, clamp1_eq_self (by norm_num : |(1 : ℝ)| ≤ 1)]
    rw [hF, argminOn_quad_interior one_pos (by norm_num), div_one]
  have hnode : ∀ i : Fin 3, nodeMinimizer (lqLoss 1) 𝒟 𝒲 i =
      if i.1 < 2 then 0 else ofCoord ![1] := fun i ↦ by
    fin_cases i
    · exact hnode0
    · exact hnode1
    · exact hnode2
  have hclust : IsClusteringStructure (nodeMinimizer (lqLoss 1) 𝒟 𝒲) CStar 0 1 := by
    refine ⟨le_rfl, zero_lt_one, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [hnode i, hnode j]
      fin_cases i <;> fin_cases j <;> simp_all [CStar]
    · rw [hnode i, hnode j]
      fin_cases i <;> fin_cases j <;> simp_all [CStar, norm_ofCoord_one]
  have hhet : ∀ w ∈ 𝒲, ∀ (c : Fin 2) (i : Fin 3), CStar i = c → ∀ k : Fin 1,
      |coord (popGrad (lqGrad 1) 𝒟 i w - clusterPopGrad (lqGrad 1) 𝒟 CStar c w) k| ≤ 0 := by
    intro w _ c i hic k
    have hk : k = 0 := Fin.eq_zero k
    subst hk
    have hp0 : popGrad (lqGrad 1) 𝒟 0 w = w := by
      rw [popGrad_lqGrad 𝒟 1 0 w]
      simp [𝒟, integral_dirac, clamp1_eq_self (by norm_num : |(0 : ℝ)| ≤ 1), h0_eq]
    have hp1 : popGrad (lqGrad 1) 𝒟 1 w = w := by
      rw [popGrad_lqGrad 𝒟 1 1 w]
      simp [𝒟, integral_dirac, clamp1_eq_self (by norm_num : |(0 : ℝ)| ≤ 1), h0_eq]
    have hp2 : popGrad (lqGrad 1) 𝒟 2 w = w - ofCoord ![1] := by
      rw [popGrad_lqGrad 𝒟 1 2 w]
      simp [𝒟, integral_dirac, clamp1_eq_self (by norm_num : |(1 : ℝ)| ≤ 1)]
    have hc0 : clusterPopGrad (lqGrad 1) 𝒟 CStar 0 w = w := by
      rw [clusterPopGrad_def, subsetPopGrad_def]
      have hcl : clusterNodes CStar 0 = ({0, 1} : Finset (Fin 3)) := by decide
      rw [hcl, Finset.card_insert_of_notMem (by decide), Finset.card_singleton,
        Finset.sum_insert (by decide), Finset.sum_singleton, hp0, hp1]
      ext j; have hj : j = 0 := Fin.eq_zero j; subst hj; simp; ring
    have hc1 : clusterPopGrad (lqGrad 1) 𝒟 CStar 1 w = w - ofCoord ![1] := by
      rw [clusterPopGrad_def, subsetPopGrad_def]
      have hcl : clusterNodes CStar 1 = ({2} : Finset (Fin 3)) := by decide
      rw [hcl, Finset.card_singleton, Finset.sum_singleton, hp2]
      ext j; have hj : j = 0 := Fin.eq_zero j; subst hj; simp
    fin_cases c <;> fin_cases i <;> simp_all [CStar]
  have hcl_label : IsClusterLabel 𝒞₀ CStar (some 0) 0 := by
    rw [isClusterLabel_iff]
    decide
  have himp_eq :
      (((clusterNodes 𝒞₀ (some 0)).filter (fun i ↦ CStar i ≠ 0)).card : ℝ) =
        (1 / 3 : ℝ) * ((clusterNodes 𝒞₀ (some 0)).card : ℝ) := by
    have h1 : ((clusterNodes 𝒞₀ (some 0)).filter (fun i ↦ CStar i ≠ 0)).card = 1 := by decide
    have h2 : (clusterNodes 𝒞₀ (some 0)).card = 3 := by decide
    rw [h1, h2]
    norm_num
  have hSc : (clusterNodes 𝒞₀ (some 0)).card = 3 := by decide
  have hcl_min : clusterMinimizer (lqLoss 1) 𝒟 𝒲 CStar 0 = 0 := by
    rw [clusterMinimizer_def]
    have hcl0 : clusterNodes CStar 0 = ({0, 1} : Finset (Fin 3)) := by decide
    have hF : clusterPopLoss (lqLoss 1) 𝒟 CStar 0 =
        fun w ↦ ((1 : ℝ) / 2) * ‖w‖ ^ 2 - 0 * coord w 0 := by
      ext w
      rw [clusterPopLoss_def, subsetPopLoss_def, hcl0,
        Finset.card_insert_of_notMem (by decide), Finset.card_singleton,
        Finset.sum_insert (by decide), Finset.sum_singleton]
      have hp0 : popLoss (lqLoss 1) 𝒟 0 w = ((1 : ℝ) / 2) * ‖w‖ ^ 2 - 0 * coord w 0 := by
        rw [popLoss_lqLoss 𝒟 1 0 w]
        simp [𝒟, integral_dirac, clamp1_eq_self (by norm_num : |(0 : ℝ)| ≤ 1)]
      have hp1 : popLoss (lqLoss 1) 𝒟 1 w = ((1 : ℝ) / 2) * ‖w‖ ^ 2 - 0 * coord w 0 := by
        rw [popLoss_lqLoss 𝒟 1 1 w]
        simp [𝒟, integral_dirac, clamp1_eq_self (by norm_num : |(0 : ℝ)| ≤ 1)]
      rw [hp0, hp1]
      ring
    rw [hF, argminOn_quad_interior one_pos (by norm_num)]
    ext k; have hk : k = 0 := Fin.eq_zero k; subst hk; simp
  refine ⟨1, 3, 2, inferInstance, inferInstance, inferInstance, 𝒲, 1, 1, 2 * 2, 0, 1,
    1 / 3, 1 / 4, 1, Lcoord, lqLoss 1, lqGrad 1, 𝒟, h𝒟_prob, CStar, 𝒞₀, 0,
    hreg, h𝒲, by rw [hLhat]; norm_num, hclust, rfl, hhet, hcl_label, himp_eq,
    by norm_num, by norm_num, by norm_num, by norm_num, zero_lt_one,
    (by norm_num : (1 : ℝ) ≤ 1 / 1), Metric.mem_closedBall_self (by norm_num), ?_⟩
  intro r s δ hr hs hδ thresh hthresh
  let c₁ : ℝ := (1 - 1 / 3) * 3 * min (r / (2 * 3)) (r ^ 2 / (2 * 3 ^ 2))
  let c₂ : ℝ := min (s / (2 * 3)) (s ^ 2 / (2 * 3 ^ 2))
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  let M_vol : ℝ := 2 * (1 : ℝ) * (1 + 2 * 2 / δ) ^ 1
  have hM_pos : 0 < M_vol := by dsimp only [M_vol]; positivity
  obtain ⟨N₀, hN₀⟩ := exists_sample_threshold_two_exp hM_pos.le hc₁ hc₂ (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨N₀, fun n hn T hT ↦ ?_⟩
  obtain ⟨hn_pos, htail_lt⟩ := hN₀ n hn
  have hT_ne : (T : ℝ) / 2 ≠ 0 := by
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hpow0 : (1 - (1 : ℝ) / 1) ^ ((T : ℝ) / 2) * (2 * 2) = 0 := by
    rw [div_self one_ne_zero, sub_self, Real.zero_rpow hT_ne, zero_mul]
  let Good0 : Set ((i : Fin 3) → Fin (n i) → ℝ) := {samp | ∀ j : Fin (n 0), samp 0 j = 0}
  let Good1 : Set ((i : Fin 3) → Fin (n i) → ℝ) := {samp | ∀ j : Fin (n 1), samp 1 j = 0}
  let Good2 : Set ((i : Fin 3) → Fin (n i) → ℝ) := {samp | ∀ j : Fin (n 2), samp 2 j = 1}
  let GoodAE : Set ((i : Fin 3) → Fin (n i) → ℝ) := Good0 ∩ (Good1 ∩ Good2)
  let Target : Set ((i : Fin 3) → Fin (n i) → ℝ) :=
    {samp | (1 - (1 : ℝ) / 1) ^ ((T : ℝ) / 2) * (2 * 2) + (2 / 1) * thresh ≤
      ‖trimmedMeanGD 𝒲 (lqGrad 1) n samp (1 / 4) 1 T 0 (clusterNodes 𝒞₀ (some 0)) -
        clusterMinimizer (lqLoss 1) 𝒟 𝒲 CStar 0‖}
  have hGoodAE_sub : GoodAE ⊆ Target := by
    intro samp ⟨hs0, hs1, hs2⟩
    let S := clusterNodes 𝒞₀ (some 0)
    have hemp_coord : ∀ i : Fin 3, ∀ z : ℝ, |z| ≤ 1 →
        (∀ j : Fin (n i), samp i j = z) → ∀ w : EuclideanSpace ℝ (Fin 1),
        coord (empGrad (lqGrad 1) n samp i w) 0 = coord w 0 - z := by
      intro i z hz hsz w
      have hni_pos : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (hn_pos i)
      rw [empGrad_def, coord_smul, coord_sum]
      have hsum : ∑ j : Fin (n i), coord (lqGrad 1 w (samp i j)) 0 =
          (n i : ℝ) * (coord w 0 - z) := by
        calc
          ∑ j : Fin (n i), coord (lqGrad 1 w (samp i j)) 0
            = ∑ _j : Fin (n i), (coord w 0 - z) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [hsz j, lqGrad_def, one_smul, coord_sub, coord_ofCoord,
                  Matrix.cons_val_zero, clamp1_eq_self hz]
          _ = (n i : ℝ) * (coord w 0 - z) := by simp; ring
      rw [hsum]
      field_simp [hni_pos.ne']
    have htm_step : ∀ w : EuclideanSpace ℝ (Fin 1),
        trimmedMeanFinset (1 / 4) S (fun i ↦ empGrad (lqGrad 1) n samp i w) =
          w - ofCoord ![1 / 3] := by
      intro w
      let v : Fin 3 → ℝ := fun r ↦ coord (empGrad (lqGrad 1) n samp ((S.equivFin.symm r).1) w) 0
      have hv0 : coord (empGrad (lqGrad 1) n samp 0 w) 0 = coord w 0 := by
        rw [hemp_coord 0 0 (by norm_num) hs0 w, sub_zero]
      have hv1 : coord (empGrad (lqGrad 1) n samp 1 w) 0 = coord w 0 := by
        rw [hemp_coord 1 0 (by norm_num) hs1 w, sub_zero]
      have hv2 : coord (empGrad (lqGrad 1) n samp 2 w) 0 = coord w 0 - 1 :=
        hemp_coord 2 1 (by norm_num) hs2 w
      have hsum_v : v 0 + v 1 + v 2 = 3 * coord w 0 - 1 := by
        have hsum_all : v 0 + v 1 + v 2 = ∑ r : Fin 3, v r := by
          rw [Fin.sum_univ_three]
        rw [hsum_all]
        change ∑ r : Fin S.card,
            coord (empGrad (lqGrad 1) n samp ((S.equivFin.symm r).1) w) 0 = 3 * coord w 0 - 1
        have hcomp : ∑ r : Fin S.card,
            coord (empGrad (lqGrad 1) n samp ((S.equivFin.symm r).1) w) 0 =
            ∑ x : S, coord (empGrad (lqGrad 1) n samp x.1 w) 0 :=
          Equiv.sum_comp S.equivFin.symm
            (fun x : S ↦ coord (empGrad (lqGrad 1) n samp x.1 w) 0)
        rw [hcomp, Finset.sum_coe_sort S (fun i ↦ coord (empGrad (lqGrad 1) n samp i w) 0)]
        have hSu : S = Finset.univ := by decide
        rw [hSu, Fin.sum_univ_three, hv0, hv1, hv2]
        ring
      have htm1 : trimmedMean1D (1 / 4) v = coord w 0 - 1 / 3 := by
        rw [trimmedMean1D_three (by norm_num) v, hsum_v]
        ring
      ext k; have hk : k = 0 := Fin.eq_zero k; subst hk
      rw [trimmedMeanFinset_def, coord_trimmedMean, coord_sub, coord_ofCoord,
        Matrix.cons_val_zero]
      exact htm1
    have hstep_all : ∀ w : EuclideanSpace ℝ (Fin 1),
        projGDStep 𝒲 1
          (fun u ↦ trimmedMeanFinset (1 / 4) S (fun i ↦ empGrad (lqGrad 1) n samp i u)) w =
          ofCoord ![1 / 3] := fun w ↦ by
      rw [projGDStep_def, htm_step w, one_smul]
      have hdiff : w - (w - ofCoord ![1 / 3]) = ofCoord ![1 / 3] := by abel
      rw [hdiff]
      refine Optimization.metricProj_eq_self ?_
      rw [Metric.mem_closedBall, dist_zero_right, norm_ofCoord_one]
      norm_num
    have hgd : trimmedMeanGD 𝒲 (lqGrad 1) n samp (1 / 4) 1 T 0 S = ofCoord ![1 / 3] := by
      obtain ⟨T', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
      rw [trimmedMeanGD_def, Function.iterate_succ_apply']
      exact hstep_all _
    have hnorm : ‖trimmedMeanGD 𝒲 (lqGrad 1) n samp (1 / 4) 1 T 0 S -
        clusterMinimizer (lqLoss 1) 𝒟 𝒲 CStar 0‖ = 1 / 3 := by
      rw [hgd, hcl_min, sub_zero, norm_ofCoord_one]
      norm_num
    change (1 - (1 : ℝ) / 1) ^ ((T : ℝ) / 2) * (2 * 2) + (2 / 1) * thresh ≤
      ‖trimmedMeanGD 𝒲 (lqGrad 1) n samp (1 / 4) 1 T 0 S -
        clusterMinimizer (lqLoss 1) 𝒟 𝒲 CStar 0‖
    linarith [hpow0, hnorm, hthresh]
  have hG0 : globalMeasure 𝒟 n Good0ᶜ = 0 := ae_iff.mp (globalMeasure_dirac_ae 𝒟 n 0 rfl)
  have hG1 : globalMeasure 𝒟 n Good1ᶜ = 0 := ae_iff.mp (globalMeasure_dirac_ae 𝒟 n 1 rfl)
  have hG2 : globalMeasure 𝒟 n Good2ᶜ = 0 := ae_iff.mp (globalMeasure_dirac_ae 𝒟 n 2 rfl)
  have hGc : globalMeasure 𝒟 n GoodAEᶜ = 0 := by
    have hcompl_eq : GoodAEᶜ = Good0ᶜ ∪ (Good1ᶜ ∪ Good2ᶜ) := by
      simp only [GoodAE, Set.compl_inter]
    rw [hcompl_eq]
    exact measure_union_null hG0 (measure_union_null hG1 hG2)
  have hTarget_ge : (1 : ℝ) ≤ (globalMeasure 𝒟 n).real Target :=
    measureReal_ge_one_of_compl_null (globalMeasure 𝒟 n) hGc hGoodAE_sub
  dsimp only
  rw [hSc, hLhat]
  have harg1 : -(1 - (1 / 3 : ℝ)) * (3 : ℝ) * (minSampleSize n : ℝ) *
      min (r / (2 * 3)) (r ^ 2 / (2 * 3 ^ 2)) = -c₁ * (minSampleSize n : ℝ) := by
    dsimp only [c₁]; ring
  have harg2 : -(minSampleSize n : ℝ) * min (s / (2 * 3)) (s ^ 2 / (2 * 3 ^ 2)) =
      -c₂ * (minSampleSize n : ℝ) := by
    dsimp only [c₂]; ring
  have hcomb : 2 * ((1 : ℕ) : ℝ) * (1 + 2 * 2 / δ) ^ 1 *
      (Real.exp (-(1 - 1 / 3) * ((3 : ℕ) : ℝ) * (minSampleSize n : ℝ) *
          min (r / (2 * 3)) (r ^ 2 / (2 * 3 ^ 2))) +
        (1 - 1 / 3) * ((3 : ℕ) : ℝ) *
          Real.exp (-(minSampleSize n : ℝ) * min (s / (2 * 3)) (s ^ 2 / (2 * 3 ^ 2)))) =
      M_vol * (Real.exp (-c₁ * (minSampleSize n : ℝ)) +
        2 * Real.exp (-c₂ * (minSampleSize n : ℝ))) := by
    simp only [Nat.cast_one, Nat.cast_ofNat, harg1, harg2]
    dsimp only [M_vol]
    ring
  rw [hcomb]
  dsimp only [Target] at hTarget_ge
  linarith [htail_lt, hTarget_ge]

end Erratum3

end Papers.arxiv_2210_11538

end
