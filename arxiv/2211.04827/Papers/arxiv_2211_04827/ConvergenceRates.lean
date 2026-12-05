module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, "Proximal gradient
   methods beyond monotony", arXiv:2211.04827, https://arxiv.org/abs/2211.04827, DOI:
   https://doi.org/10.46298/jnsao-2023-10290. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04827.AsymptoticConvergence
public import Papers.arxiv_2211_04827.DictionaryLearning
public import Papers.arxiv_2211_04827.WellDefinedness
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Convergence Rates, Fixed-Point Residual, and Boundedness of Accumulation Points

Formalizes Section 4.1 of Alberto De Marchi, *"Proximal gradient methods beyond monotony"*
(`arXiv:2211.04827`), together with finite-horizon nonasymptotic rates, fixed-point residual bounds,
stepsize boundedness away from zero under accumulation-set compactness, and a joint intended-domain
verification on the single-atom dictionary learning problem:

1. **Nonasymptotic iterate displacement rate**: `O(1 / √k)` minimum displacement bound over
   `1 ≤ j ≤ k` for arbitrary `NMPGTrace` sequences on complete real inner product spaces.
2. **Proximal-gradient mapping and fixed-point residual**: set-valued proximal-gradient map
   `proxGradMap` and residual `proxGradResidual`, with `dist(0, R_{γ_k}(x^{k-1})) ≤ r_k`.
3. **Subsequential sublinear stationarity rate**: finite prefix index sets `subseqPrefix K k` and
   `O(1 / √|K_k|)` stationarity-residual rates along any convergent subsequence when `∇f` is
   locally Lipschitz.
4. **Global stepsize lower bound and global sublinear rate**: closedness of `clusterPts`,
   boundedness of the full iterate sequence when `clusterPts` is nonempty and bounded in
   finite-dimensional real inner product spaces, uniform stepsize lower bound `γBar ≤ trace.γ k`,
   and global `O(1 / √k)` residual convergence rate.
5. **Joint intended-domain verification**: coercivity and iterate boundedness for single-atom
   dictionary learning (`DictionaryLearningSpace n 1 m`), and simultaneous instantiation of all
   asymptotic, stationarity, finite-termination, stepsize, and rate theorems on a non-degenerate
   nonmonotone spectral trace in `DictionaryLearningSpace 2 1 2`.

## Main declarations

* `Papers.arxiv_2211_04827.NMPGTrace.localRateIterates`:
  `O(1 / √k)` minimum step-displacement rate over `Finset.Icc 1 k`.
* `Papers.arxiv_2211_04827.proxGradMap`,
  `Papers.arxiv_2211_04827.proxGradResidual`,
  `Papers.arxiv_2211_04827.NMPGTrace.x_succ_mem_proxGradMap`,
  `Papers.arxiv_2211_04827.NMPGTrace.proxGradResidual_nonempty_and_infDist_le`:
  proximal-gradient mapping, fixed-point residual, and residual norm bound.
* `Papers.arxiv_2211_04827.subseqPrefix`,
  `Papers.arxiv_2211_04827.NMPGTrace.subseq_sublinear_rate_of_pos_le_gamma`,
  `Papers.arxiv_2211_04827.NMPGTrace.localLipschitzSubsequenceSublinearRate_at`,
  `Papers.arxiv_2211_04827.NMPGTrace.localLipschitzSubsequenceSublinearRate`:
  subsequential index prefix and `O(1 / √|K_k|)` stationarity-residual rates.
* `Papers.arxiv_2211_04827.clusterPts`,
  `Papers.arxiv_2211_04827.isClosed_clusterPts`,
  `Papers.arxiv_2211_04827.isCompact_clusterPts_of_isBounded`,
  `Papers.arxiv_2211_04827.NMPGTrace.isBounded_range_of_clusterPts_nonempty_isBounded`,
  `Papers.arxiv_2211_04827.NMPGTrace.localLipschitzAccumulationCompactBoundedGamma`,
  `Papers.arxiv_2211_04827.NMPGTrace.localLipschitzAccumulationCompactSublinearRate`,
  `Papers.arxiv_2211_04827.NMPGTrace.localLipschitzAccumulationCompactSublinearRate_of_isBounded`:
  cluster-point compactness, boundedness of iterates, uniform stepsize lower bound, and global
  `O(1 / √k)` stationarity-residual rate.
* `Papers.arxiv_2211_04827.dictionaryLearning_oneAtom_isBounded_range`,
  `Papers.arxiv_2211_04827.dictionaryLearning_joint_convergence_and_rates`:
  single-atom dictionary learning coercivity and joint convergence/rate sanity witness.

## Source correspondence

Read against `TeX/Text/NmLocalConvergence.tex` and
`TeX/Text/AdditionalMaterial.tex`:

* Corollary `thm:asymp:localRateIterates`: `NMPGTrace.localRateIterates`.
* Proximal-gradient map `T_γ` and residual `R_γ` (`NmLocalConvergence.tex` lines 20-23):
  `proxGradMap`, `proxGradResidual`, `NMPGTrace.x_succ_mem_proxGradMap`,
  `NMPGTrace.proxGradResidual_nonempty_and_infDist_le`.
* Theorem `thm:localLipschitzSubsequenceSublinearRate`: `subseqPrefix`,
  `NMPGTrace.subseq_sublinear_rate_of_pos_le_gamma`,
  `NMPGTrace.localLipschitzSubsequenceSublinearRate_at`,
  `NMPGTrace.localLipschitzSubsequenceSublinearRate`.
* Lemma `thm:localLipschitzAccumulationCompactBoundedGamma`: `clusterPts`, `isClosed_clusterPts`,
  `isCompact_clusterPts_of_isBounded`,
  `NMPGTrace.isBounded_range_of_clusterPts_nonempty_isBounded`,
  `NMPGTrace.localLipschitzAccumulationCompactBoundedGamma`.
* Corollary `thm:localLipschitzAccumulationCompactSublinearRate`:
  `NMPGTrace.localLipschitzAccumulationCompactSublinearRate`,
  `NMPGTrace.localLipschitzAccumulationCompactSublinearRate_of_isBounded`.

## Formalization Notes

* Lemma `thm:localLipschitzAccumulationCompactBoundedGamma` and Corollary
  `thm:localLipschitzAccumulationCompactSublinearRate` additionally assume
  `(clusterPts trace.x).Nonempty`: an unbounded divergent trace can have empty (hence vacuously
  bounded and compact) accumulation set `clusterPts trace.x = ∅` while stepsizes shrink to zero.
* Theorem `thm:localLipschitzSubsequenceSublinearRate` guards `Finset.inf'` and `1 / √|K_k|` by
  `(subseqPrefix K k).Nonempty` (satisfied automatically once `K 1 ≤ k`).
* Rates record the explicit denominator factor `p_min * (1 - α_max)` matching
  `eq:NMPG:asymp:summable`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2211_04827

/-! ### Nonasymptotic Iterate Rate, Proximal-Gradient Map, and Fixed-Point Residual -/

section LocalRateAndOperators

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

namespace NMPGTrace

variable {params : NMPGParams} {f : X → ℝ} {g : X → EReal} {x0 : X}

/-- Nonnegativity of the objective drop `φ(x^0) - φ_⋆` along any `NMPGTrace`. -/
theorem compositeObj_sub_φLim_nonneg (trace : NMPGTrace params f g x0)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x) :
    0 ≤ TauCeti.compositeObj f g x0 - trace.φLim := by
  have hle := trace.φLim_le_Φ hg_prop hφ_inf 0
  rw [trace.Φ_zero] at hle
  exact sub_nonneg.2 hle

/-- Nonnegativity of the radicand in the nonasymptotic iterate displacement rate bound. -/
theorem localRateIterates_radicand_nonneg (trace : NMPGTrace params f g x0)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x) :
    0 ≤ 2 * params.γMax * (TauCeti.compositeObj f g x0 - trace.φLim) /
      (params.pMin * (1 - params.αMax)) := by
  have hdiff := trace.compositeObj_sub_φLim_nonneg hg_prop hφ_inf
  have hγ := params.γMax_pos
  have hp := params.pMin_pos
  have hα := params.one_sub_αMax_pos
  positivity

private lemma sum_Icc_one_eq_sum_range (u : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, u j = ∑ j ∈ Finset.range k, u (j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), Finset.sum_range_succ, ih]

/-- Nonasymptotic `O(1 / √k)` minimum step-displacement rate: for every `k ≥ 1`,
`min_{1 ≤ j ≤ k} ‖x^j - x^{j-1}‖ ≤ (1 / √k) * √(2 γ_max (φ(x^0) - φ_⋆) / (p_min (1 - α_max)))`. -/
theorem localRateIterates (trace : NMPGTrace params f g x0)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x)
    (k : ℕ) (hk : 1 ≤ k) :
    (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.2 hk)
        (fun j ↦ ‖trace.x j - trace.x (j - 1)‖) ≤
      (1 / √(k : ℝ)) *
        √(2 * params.γMax * (TauCeti.compositeObj f g x0 - trace.φLim) /
          (params.pMin * (1 - params.αMax))) := by
  let hne : (Finset.Icc 1 k).Nonempty := Finset.nonempty_Icc.2 hk
  let M : ℝ := (Finset.Icc 1 k).inf' hne (fun j ↦ ‖trace.x j - trace.x (j - 1)‖)
  have hM_nonneg : 0 ≤ M :=
    (Finset.le_inf'_iff hne _).2 fun j _ ↦ norm_nonneg _
  have hγMax_pos : 0 < params.γMax := params.γMax_pos
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hterm : ∀ j ∈ Finset.Icc 1 k,
      M ^ 2 / params.γMax ≤ (1 / trace.γ j) * ‖trace.x j - trace.x (j - 1)‖ ^ 2 := by
    intro j hj
    have hM_le : M ≤ ‖trace.x j - trace.x (j - 1)‖ := Finset.inf'_le _ hj
    have hsq_le : M ^ 2 ≤ ‖trace.x j - trace.x (j - 1)‖ ^ 2 :=
      pow_le_pow_left₀ hM_nonneg hM_le 2
    have hγ_pos : 0 < trace.γ j := trace.γ_pos j
    have hinv_le : 1 / params.γMax ≤ 1 / trace.γ j :=
      one_div_le_one_div_of_le hγ_pos (trace.γ_le_γMax j)
    calc M ^ 2 / params.γMax
        = (1 / params.γMax) * M ^ 2 := by ring
      _ ≤ (1 / trace.γ j) * ‖trace.x j - trace.x (j - 1)‖ ^ 2 :=
          mul_le_mul hinv_le hsq_le (sq_nonneg M) (one_div_nonneg.2 hγ_pos.le)
  have hsum_low : (k : ℝ) * (M ^ 2 / params.γMax) ≤
      ∑ j ∈ Finset.Icc 1 k, (1 / trace.γ j) * ‖trace.x j - trace.x (j - 1)‖ ^ 2 := by
    have hcard : (Finset.Icc 1 k).card = k := by
      rw [Nat.card_Icc]
      omega
    calc (k : ℝ) * (M ^ 2 / params.γMax)
        = ((Finset.Icc 1 k).card : ℝ) * (M ^ 2 / params.γMax) := by rw [hcard]
      _ = ∑ _j ∈ Finset.Icc 1 k, (M ^ 2 / params.γMax) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Icc 1 k, (1 / trace.γ j) * ‖trace.x j - trace.x (j - 1)‖ ^ 2 :=
          Finset.sum_le_sum hterm
  have hsum_up :
      ∑ j ∈ Finset.Icc 1 k, (1 / trace.γ j) * ‖trace.x j - trace.x (j - 1)‖ ^ 2 ≤
        2 * (TauCeti.compositeObj f g x0 - trace.φLim) / (params.pMin * (1 - params.αMax)) := by
    rw [sum_Icc_one_eq_sum_range]
    have hle := trace.sum_div_gamma_norm_sq_le (trace.φLim_le_Φ hg_prop hφ_inf) k
    rw [trace.Φ_zero] at hle
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hle
    simp only [Nat.add_sub_cancel, le_rfl]
  have hcombined : (k : ℝ) * (M ^ 2 / params.γMax) ≤
      2 * (TauCeti.compositeObj f g x0 - trace.φLim) / (params.pMin * (1 - params.αMax)) :=
    hsum_low.trans hsum_up
  have hM_sq : M ^ 2 ≤ (1 / (k : ℝ)) *
      (2 * params.γMax * (TauCeti.compositeObj f g x0 - trace.φLim) /
        (params.pMin * (1 - params.αMax))) := by
    have h1 := mul_le_mul_of_nonneg_left hcombined (div_pos hγMax_pos hk_pos).le
    have hlhs : (params.γMax / (k : ℝ)) * ((k : ℝ) * (M ^ 2 / params.γMax)) = M ^ 2 := by
      field_simp [hk_pos.ne', hγMax_pos.ne']
    have hrhs : (params.γMax / (k : ℝ)) *
        (2 * (TauCeti.compositeObj f g x0 - trace.φLim) / (params.pMin * (1 - params.αMax))) =
        (1 / (k : ℝ)) *
          (2 * params.γMax * (TauCeti.compositeObj f g x0 - trace.φLim) /
            (params.pMin * (1 - params.αMax))) := by
      ring
    linarith
  have hsqrt := Real.sqrt_le_sqrt hM_sq
  rw [Real.sqrt_sq hM_nonneg,
    Real.sqrt_mul (one_div_nonneg.2 hk_pos.le),
    Real.sqrt_div zero_le_one (k : ℝ), Real.sqrt_one] at hsqrt
  exact hsqrt

end NMPGTrace

/-- Set-valued proximal-gradient mapping `T_γ(x) := prox_{γ g}^2 (x - γ ∇f(x))`. -/
def proxGradMap (f : X → ℝ) (g : X → EReal) (γ : ℝ) (x : X) : Set X :=
  VariationalAnalysis.highOrderProxOp g 2 γ (x - γ • gradient f x)

/-- Definitional unfolding of `proxGradMap`. -/
theorem proxGradMap_def (f : X → ℝ) (g : X → EReal) (γ : ℝ) (x : X) :
    proxGradMap f g γ x =
      VariationalAnalysis.highOrderProxOp g 2 γ (x - γ • gradient f x) := rfl

/-- Membership characterization for `proxGradMap`. -/
@[simp, grind =]
theorem mem_proxGradMap_iff {f : X → ℝ} {g : X → EReal} {γ : ℝ} {x z : X} :
    z ∈ proxGradMap f g γ x ↔
      z ∈ VariationalAnalysis.highOrderProxOp g 2 γ (x - γ • gradient f x) := Iff.rfl

/-- Set-valued fixed-point residual `R_γ(x) := (1 / γ) (x - T_γ(x))`. -/
def proxGradResidual (f : X → ℝ) (g : X → EReal) (γ : ℝ) (x : X) : Set X :=
  (fun z ↦ (1 / γ) • (x - z)) '' proxGradMap f g γ x

/-- Definitional unfolding of `proxGradResidual`. -/
theorem proxGradResidual_def (f : X → ℝ) (g : X → EReal) (γ : ℝ) (x : X) :
    proxGradResidual f g γ x = (fun z ↦ (1 / γ) • (x - z)) '' proxGradMap f g γ x := rfl

/-- Membership characterization for `proxGradResidual`. -/
@[simp, grind =]
theorem mem_proxGradResidual_iff {f : X → ℝ} {g : X → EReal} {γ : ℝ} {x v : X} :
    v ∈ proxGradResidual f g γ x ↔
      ∃ z ∈ proxGradMap f g γ x, (1 / γ) • (x - z) = v := Iff.rfl

/-- Equivalent membership characterization for `proxGradResidual` when `γ ≠ 0`. -/
theorem mem_proxGradResidual_iff_of_ne_zero {f : X → ℝ} {g : X → EReal} {γ : ℝ}
    (hγ : γ ≠ 0) {x v : X} :
    v ∈ proxGradResidual f g γ x ↔ x - γ • v ∈ proxGradMap f g γ x := by
  rw [mem_proxGradResidual_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have heq : x - γ • ((1 / γ) • (x - z)) = z := by
      rw [smul_smul, mul_one_div_cancel hγ, one_smul, sub_sub_cancel]
    rwa [heq]
  · intro hv
    refine ⟨x - γ • v, hv, ?_⟩
    rw [sub_sub_cancel, smul_smul, one_div_mul_cancel hγ, one_smul]

/-- Nonemptiness of `proxGradResidual f g γ x` is equivalent to nonemptiness of `proxGradMap`. -/
theorem proxGradResidual_nonempty_iff {f : X → ℝ} {g : X → EReal} {γ : ℝ} {x : X} :
    (proxGradResidual f g γ x).Nonempty ↔ (proxGradMap f g γ x).Nonempty :=
  Set.image_nonempty

namespace NMPGTrace

variable {params : NMPGParams} {f : X → ℝ} {g : X → EReal} {x0 : X}

/-- Every accepted iterate `trace.x (k + 1)` belongs to `proxGradMap f g (trace.γ (k + 1))`. -/
theorem x_succ_mem_proxGradMap (trace : NMPGTrace params f g x0) (k : ℕ) :
    trace.x (k + 1) ∈ proxGradMap f g (trace.γ (k + 1)) (trace.x k) :=
  trace.x_succ_mem_proxOp k

/-- For `1 ≤ k`, `proxGradResidual f g (trace.γ k) (trace.x (k - 1))` is nonempty and its
distance from `0` is bounded above by `‖trace.x k - trace.x (k - 1)‖ / trace.γ k`. -/
theorem proxGradResidual_nonempty_and_infDist_le (trace : NMPGTrace params f g x0)
    {k : ℕ} (hk : 1 ≤ k) :
    (proxGradResidual f g (trace.γ k) (trace.x (k - 1))).Nonempty ∧
      Metric.infDist (0 : X) (proxGradResidual f g (trace.γ k) (trace.x (k - 1))) ≤
        ‖trace.x k - trace.x (k - 1)‖ / trace.γ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hx_mem : trace.x (m + 1) ∈ proxGradMap f g (trace.γ (m + 1)) (trace.x m) :=
    trace.x_succ_mem_proxGradMap m
  let r : X := (1 / trace.γ (m + 1)) • (trace.x m - trace.x (m + 1))
  have hr_mem : r ∈ proxGradResidual f g (trace.γ (m + 1)) (trace.x m) :=
    ⟨trace.x (m + 1), hx_mem, rfl⟩
  refine ⟨⟨r, hr_mem⟩, ?_⟩
  have hdist := Metric.infDist_le_dist_of_mem (x := (0 : X)) hr_mem
  have hnorm : dist (0 : X) r = ‖trace.x (m + 1) - trace.x m‖ / trace.γ (m + 1) := by
    rw [dist_zero_left]
    dsimp only [r]
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 (trace.γ_pos (m + 1)).le),
      norm_sub_rev, one_div_mul_eq_div]
  exact hdist.trans_eq hnorm

end NMPGTrace

end LocalRateAndOperators

/-! ### Subsequence Prefix Sets and Subsequential Sublinear Stationarity Rate -/

section SubsequencePrefix

/-- Finite index prefix `{j ∈ Set.range K | 1 ≤ j ∧ j ≤ k}` represented constructively as an image
over `Finset.range (k + 1)`. -/
def subseqPrefix (K : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  ((Finset.range (k + 1)).filter (fun j ↦ 1 ≤ K j ∧ K j ≤ k)).image K

/-- Definitional unfolding of `subseqPrefix`. -/
theorem subseqPrefix_def (K : ℕ → ℕ) (k : ℕ) :
    subseqPrefix K k =
      ((Finset.range (k + 1)).filter (fun j ↦ 1 ≤ K j ∧ K j ≤ k)).image K := rfl

/-- Exact membership characterization of `subseqPrefix K k` for any strictly increasing `K`. -/
theorem mem_subseqPrefix_iff {K : ℕ → ℕ} (hK : StrictMono K) {k m : ℕ} :
    m ∈ subseqPrefix K k ↔ m ∈ Set.range K ∧ 1 ≤ m ∧ m ≤ k := by
  rw [subseqPrefix_def, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj_bounds := (Finset.mem_filter.1 hj).2
    exact ⟨⟨j, rfl⟩, hj_bounds.1, hj_bounds.2⟩
  · rintro ⟨⟨j, rfl⟩, hm1, hmk⟩
    refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hm1, hmk⟩, rfl⟩
    exact Nat.lt_succ_of_le ((hK.id_le j).trans hmk)

/-- Every `subseqPrefix K k` is contained in `Finset.Icc 1 k`. -/
theorem subseqPrefix_subset_Icc (K : ℕ → ℕ) (k : ℕ) : subseqPrefix K k ⊆ Finset.Icc 1 k := by
  intro m hm
  rw [subseqPrefix_def, Finset.mem_image] at hm
  rcases hm with ⟨j, hj, rfl⟩
  have hj_bounds := (Finset.mem_filter.1 hj).2
  exact Finset.mem_Icc.2 hj_bounds

/-- For strictly increasing `K`, `subseqPrefix K k` is nonempty whenever `K 1 ≤ k`. -/
theorem subseqPrefix_nonempty_of_le {K : ℕ → ℕ} (hK : StrictMono K) {k : ℕ}
    (hk : K 1 ≤ k) : (subseqPrefix K k).Nonempty := by
  refine ⟨K 1, (mem_subseqPrefix_iff hK).2 ⟨⟨1, rfl⟩, ?_, hk⟩⟩
  exact le_trans le_rfl (hK.id_le 1)

/-- For `K = id`, `subseqPrefix id k` coincides with `Finset.Icc 1 k`. -/
theorem subseqPrefix_id (k : ℕ) : subseqPrefix id k = Finset.Icc 1 k := by
  ext m
  rw [mem_subseqPrefix_iff strictMono_id, Finset.mem_Icc]
  simp

end SubsequencePrefix

section SubsequenceSublinearRate

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

namespace NMPGTrace

variable {params : NMPGParams} {f : X → ℝ} {g : X → EReal} {x0 : X}

/-- Nonnegativity of the radicand in the stationarity-residual sublinear rate bound. -/
theorem subseq_sublinear_rate_radicand_nonneg (trace : NMPGTrace params f g x0)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x)
    {γStar : ℝ} (hγStar_pos : 0 < γStar) :
    0 ≤ 2 * (TauCeti.compositeObj f g x0 - trace.φLim) /
      (γStar * params.pMin * (1 - params.αMax)) := by
  have hdiff := trace.compositeObj_sub_φLim_nonneg hg_prop hφ_inf
  have hp := params.pMin_pos
  have hα := params.one_sub_αMax_pos
  positivity

/-- Subsequential `O(1 / √|K_k|)` stationarity-residual rate given a positive lower bound `γStar`
on `{trace.γ (K j)}`. -/
theorem subseq_sublinear_rate_of_pos_le_gamma (trace : NMPGTrace params f g x0)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x)
    {K : ℕ → ℕ} (hK : StrictMono K) {γStar : ℝ} (hγStar_pos : 0 < γStar)
    (hγStar_le : ∀ j : ℕ, γStar ≤ trace.γ (K j))
    (k : ℕ) (hne : (subseqPrefix K k).Nonempty) :
    (subseqPrefix K k).inf' hne (fun j ↦ ‖trace.x j - trace.x (j - 1)‖ / trace.γ j) ≤
      (1 / √((subseqPrefix K k).card : ℝ)) *
        √(2 * (TauCeti.compositeObj f g x0 - trace.φLim) /
          (γStar * params.pMin * (1 - params.αMax))) := by
  let S : Finset ℕ := subseqPrefix K k
  let R : ℝ := S.inf' hne (fun j ↦ ‖trace.x j - trace.x (j - 1)‖ / trace.γ j)
  have hR_nonneg : 0 ≤ R :=
    (Finset.le_inf'_iff hne _).2 fun j _ ↦ div_nonneg (norm_nonneg _) (trace.γ_pos j).le
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hne.card_pos
  have hterm : ∀ m ∈ S,
      γStar * R ^ 2 ≤ (1 / trace.γ m) * ‖trace.x m - trace.x (m - 1)‖ ^ 2 := by
    intro m hm
    obtain ⟨⟨j, rfl⟩, _, _⟩ := (mem_subseqPrefix_iff hK).1 hm
    have hR_le : R ≤ ‖trace.x (K j) - trace.x (K j - 1)‖ / trace.γ (K j) :=
      Finset.inf'_le _ hm
    have hsq_le : R ^ 2 ≤ (‖trace.x (K j) - trace.x (K j - 1)‖ / trace.γ (K j)) ^ 2 :=
      pow_le_pow_left₀ hR_nonneg hR_le 2
    have hγ_pos : 0 < trace.γ (K j) := trace.γ_pos (K j)
    have hγ_ge : γStar ≤ trace.γ (K j) := hγStar_le j
    calc γStar * R ^ 2
        ≤ trace.γ (K j) * (‖trace.x (K j) - trace.x (K j - 1)‖ / trace.γ (K j)) ^ 2 :=
          mul_le_mul hγ_ge hsq_le (sq_nonneg R) hγ_pos.le
      _ = (1 / trace.γ (K j)) * ‖trace.x (K j) - trace.x (K j - 1)‖ ^ 2 := by
          field_simp [hγ_pos.ne']
  have hsum_low : (S.card : ℝ) * (γStar * R ^ 2) ≤
      ∑ m ∈ S, (1 / trace.γ m) * ‖trace.x m - trace.x (m - 1)‖ ^ 2 := by
    calc (S.card : ℝ) * (γStar * R ^ 2)
        = ∑ _m ∈ S, γStar * R ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ S, (1 / trace.γ m) * ‖trace.x m - trace.x (m - 1)‖ ^ 2 :=
          Finset.sum_le_sum hterm
  have hsum_sub :
      ∑ m ∈ S, (1 / trace.γ m) * ‖trace.x m - trace.x (m - 1)‖ ^ 2 ≤
        ∑ m ∈ Finset.Icc 1 k, (1 / trace.γ m) * ‖trace.x m - trace.x (m - 1)‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (subseqPrefix_subset_Icc K k) fun m _ _ ↦
      mul_nonneg (one_div_nonneg.2 (trace.γ_pos m).le) (sq_nonneg _)
  have hsum_up :
      ∑ m ∈ Finset.Icc 1 k, (1 / trace.γ m) * ‖trace.x m - trace.x (m - 1)‖ ^ 2 ≤
        2 * (TauCeti.compositeObj f g x0 - trace.φLim) / (params.pMin * (1 - params.αMax)) := by
    rw [sum_Icc_one_eq_sum_range]
    have hle := trace.sum_div_gamma_norm_sq_le (trace.φLim_le_Φ hg_prop hφ_inf) k
    rw [trace.Φ_zero] at hle
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hle
    simp only [Nat.add_sub_cancel, le_rfl]
  have hcombined : (S.card : ℝ) * (γStar * R ^ 2) ≤
      2 * (TauCeti.compositeObj f g x0 - trace.φLim) / (params.pMin * (1 - params.αMax)) :=
    hsum_low.trans (hsum_sub.trans hsum_up)
  have hR_sq : R ^ 2 ≤ (1 / (S.card : ℝ)) *
      (2 * (TauCeti.compositeObj f g x0 - trace.φLim) /
        (γStar * params.pMin * (1 - params.αMax))) := by
    have hdenom_pos : 0 < (S.card : ℝ) * γStar := mul_pos hcard_pos hγStar_pos
    have h1 := div_le_div_of_nonneg_right hcombined hdenom_pos.le
    have hlhs : ((S.card : ℝ) * (γStar * R ^ 2)) / ((S.card : ℝ) * γStar) = R ^ 2 := by
      field_simp [hcard_pos.ne', hγStar_pos.ne']
    have hrhs :
        (2 * (TauCeti.compositeObj f g x0 - trace.φLim) / (params.pMin * (1 - params.αMax))) /
          ((S.card : ℝ) * γStar) =
        (1 / (S.card : ℝ)) *
          (2 * (TauCeti.compositeObj f g x0 - trace.φLim) /
            (γStar * params.pMin * (1 - params.αMax))) := by
      field_simp [hcard_pos.ne', hγStar_pos.ne', params.pMin_pos.ne',
        params.one_sub_αMax_pos.ne']
    linarith
  have hsqrt := Real.sqrt_le_sqrt hR_sq
  rw [Real.sqrt_sq hR_nonneg,
    Real.sqrt_mul (one_div_nonneg.2 hcard_pos.le),
    Real.sqrt_div zero_le_one (S.card : ℝ), Real.sqrt_one] at hsqrt
  exact hsqrt

/-- Subsequential `O(1 / √|K_k|)` stationarity-residual rate along any convergent subsequence
`x^{K j} → xStar` assuming local Lipschitz continuity of `∇f` near `xStar`. -/
theorem localLipschitzSubsequenceSublinearRate_at (trace : NMPGTrace params f g x0)
    (hf : ContDiff ℝ 1 f) (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_prox : VariationalAnalysis.IsHighOrderProxBounded g 2)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x)
    {K : ℕ → ℕ} (hK : StrictMono K) {xStar : X}
    (hxK : Tendsto (fun j ↦ trace.x (K j)) atTop (𝓝 xStar))
    (hgrad_lip : ∃ L : ℝ≥0, ∃ U ∈ 𝓝 xStar, LipschitzOnWith L (gradient f) U) :
    ∃ γStar > (0 : ℝ), (∀ j : ℕ, γStar ≤ trace.γ (K j)) ∧
      ∀ k : ℕ, ∀ hne : (subseqPrefix K k).Nonempty,
        (subseqPrefix K k).inf' hne (fun j ↦ ‖trace.x j - trace.x (j - 1)‖ / trace.γ j) ≤
          (1 / √((subseqPrefix K k).card : ℝ)) *
            √(2 * (TauCeti.compositeObj f g x0 - trace.φLim) /
              (γStar * params.pMin * (1 - params.αMax))) := by
  obtain ⟨γStar, hγStar_pos, hγStar_le⟩ :=
    trace.exists_pos_le_gamma_of_subseq hf hg_prop hg_prox hφ_inf hK hxK hgrad_lip
  exact ⟨γStar, hγStar_pos, hγStar_le, fun k hne ↦
    trace.subseq_sublinear_rate_of_pos_le_gamma hg_prop hφ_inf hK hγStar_pos hγStar_le k hne⟩

/-- Subsequential `O(1 / √|K_k|)` stationarity-residual rate along any convergent subsequence
`x^{K j} → xStar` when `∇f` is locally Lipschitz continuous on `X`. -/
theorem localLipschitzSubsequenceSublinearRate (trace : NMPGTrace params f g x0)
    (hf : ContDiff ℝ 1 f) (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_prox : VariationalAnalysis.IsHighOrderProxBounded g 2)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x)
    (hgrad_loc : LocallyLipschitz (gradient f))
    {K : ℕ → ℕ} (hK : StrictMono K) {xStar : X}
    (hxK : Tendsto (fun j ↦ trace.x (K j)) atTop (𝓝 xStar)) :
    ∃ γStar > (0 : ℝ), (∀ j : ℕ, γStar ≤ trace.γ (K j)) ∧
      ∀ k : ℕ, ∀ hne : (subseqPrefix K k).Nonempty,
        (subseqPrefix K k).inf' hne (fun j ↦ ‖trace.x j - trace.x (j - 1)‖ / trace.γ j) ≤
          (1 / √((subseqPrefix K k).card : ℝ)) *
            √(2 * (TauCeti.compositeObj f g x0 - trace.φLim) /
              (γStar * params.pMin * (1 - params.αMax))) :=
  trace.localLipschitzSubsequenceSublinearRate_at hf hg_prop hg_prox hφ_inf hK hxK
    (hgrad_loc xStar)

end NMPGTrace

end SubsequenceSublinearRate

/-! ### Cluster Points, Uniform Stepsize Lower Bound, and Global Sublinear Rate -/

section ClusterPoints

section Topological

variable {X : Type*} [TopologicalSpace X]

/-- Set of accumulation (cluster) points `{xStar | MapClusterPt xStar atTop seq}` of a sequence
`seq : ℕ → X`. -/
def clusterPts (seq : ℕ → X) : Set X :=
  {xStar : X | MapClusterPt xStar atTop seq}

/-- Definitional unfolding of `clusterPts`. -/
theorem clusterPts_def (seq : ℕ → X) :
    clusterPts seq = {xStar : X | MapClusterPt xStar atTop seq} := rfl

/-- Membership characterization for `clusterPts`. -/
@[simp, grind =]
theorem mem_clusterPts_iff {seq : ℕ → X} {xStar : X} :
    xStar ∈ clusterPts seq ↔ MapClusterPt xStar atTop seq := Iff.rfl

/-- The set of accumulation points `clusterPts seq` is always closed. -/
theorem isClosed_clusterPts (seq : ℕ → X) : IsClosed (clusterPts seq) :=
  isClosed_setOfPred_clusterPt

end Topological

section MetricSpace

variable {X : Type*} [MetricSpace X]

/-- Every bounded sequence has bounded `clusterPts seq` (contained in `closure (Set.range seq)`). -/
theorem isBounded_clusterPts_of_isBounded_range {seq : ℕ → X}
    (hbdd : Bornology.IsBounded (Set.range seq)) : Bornology.IsBounded (clusterPts seq) := by
  refine hbdd.closure.subset fun x hx ↦ ?_
  rw [mem_closure_iff_clusterPt]
  have hle : Filter.map seq atTop ≤ 𝓟 (Set.range seq) :=
    Filter.le_principal_iff.2 (Filter.eventually_map.2 (Eventually.of_forall Set.mem_range_self))
  exact ClusterPt.mono ((mem_clusterPts_iff).1 hx).clusterPt hle

end MetricSpace

section ProperSpace

variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- In a proper metric space (in particular any finite-dimensional real normed space), every
bounded set of accumulation points `clusterPts seq` is compact. -/
theorem isCompact_clusterPts_of_isBounded {seq : ℕ → X}
    (hbdd : Bornology.IsBounded (clusterPts seq)) : IsCompact (clusterPts seq) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_clusterPts seq) hbdd

/-- In a proper metric space, every bounded sequence has a nonempty compact set of accumulation
points `clusterPts seq`. -/
theorem nonempty_and_isCompact_clusterPts_of_isBounded_range {seq : ℕ → X}
    (hbdd : Bornology.IsBounded (Set.range seq)) :
    (clusterPts seq).Nonempty ∧ IsCompact (clusterPts seq) := by
  refine ⟨?_, isCompact_clusterPts_of_isBounded (isBounded_clusterPts_of_isBounded_range hbdd)⟩
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (seq 0)
  have hmem : ∀ k : ℕ, seq k ∈ Metric.closedBall (seq 0) R := fun k ↦ hR (Set.mem_range_self k)
  obtain ⟨xStar, _, K, hK, hxK⟩ := (isCompact_closedBall (seq 0) R).tendsto_subseq hmem
  exact ⟨xStar, (mem_clusterPts_iff).2 (hxK.mapClusterPt.of_comp hK.tendsto_atTop)⟩

end ProperSpace

section FiniteDimRates

private lemma isBounded_range_of_tendsto_succ_sub_zero_of_clusterPts {X : Type*}
    [NormedAddCommGroup X] [ProperSpace X] {seq : ℕ → X}
    (hdiff : Tendsto (fun k ↦ ‖seq (k + 1) - seq k‖) atTop (𝓝 0))
    (hω_ne : (clusterPts seq).Nonempty)
    (hω_bdd : Bornology.IsBounded (clusterPts seq)) :
    Bornology.IsBounded (Set.range seq) := by
  by_contra hunbdd
  obtain ⟨R₀, hR₀⟩ := hω_bdd.subset_closedBall (0 : X)
  let R : ℝ := max R₀ 0 + 1
  have hω_sub : clusterPts seq ⊆ Metric.ball (0 : X) R := by
    intro y hy
    have hy_cb := hR₀ hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy_cb
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [R]
    linarith [le_max_left R₀ 0]
  obtain ⟨xStar, hxStar⟩ := hω_ne
  have hxStar_ball : xStar ∈ Metric.ball (0 : X) R := hω_sub hxStar
  have hfreq_ball : ∃ᶠ k in atTop, seq k ∈ Metric.ball (0 : X) R :=
    (mem_clusterPts_iff.1 hxStar).frequently (Metric.isOpen_ball.mem_nhds hxStar_ball)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((tendsto_order.1 hdiff).2 (1 / 2 : ℝ) (by norm_num))
  have hannulus : ∀ N : ℕ, ∃ m ≥ N,
      seq m ∈ Metric.closedBall (0 : X) (R + 2) \ Metric.ball (0 : X) (R + 1) := by
    intro N
    obtain ⟨a, ha_ge, ha_ball⟩ := (Filter.frequently_atTop.1 hfreq_ball) (max N N₀)
    have ha_norm : ‖seq a‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using ha_ball
    have hex_b : ∃ b ≥ a, R + 2 ≤ ‖seq b‖ := by
      by_contra hnone
      push Not at hnone
      let hne_a : (Finset.range (a + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos a)⟩
      let C : ℝ := max (R + 2) ((Finset.range (a + 1)).sup' hne_a (fun i ↦ ‖seq i‖))
      refine hunbdd ((Metric.isBounded_iff_subset_closedBall (0 : X)).2 ⟨C, ?_⟩)
      rintro _ ⟨k, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hka : k ≤ a
      · exact (Finset.le_sup' (fun i ↦ ‖seq i‖)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hka))).trans (le_max_right _ _)
      · exact (hnone k (by omega)).le.trans (le_max_left _ _)
    obtain ⟨b, hab, hb_ge⟩ := hex_b
    let S : Finset ℕ := (Finset.Icc a b).filter (fun i ↦ R + 1 ≤ ‖seq i‖)
    have hb_mem : b ∈ S := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hab, le_rfl⟩, by linarith⟩
    have hS_ne : S.Nonempty := ⟨b, hb_mem⟩
    let m₀ : ℕ := S.min' hS_ne
    have hm₀_mem : m₀ ∈ S := Finset.min'_mem S hS_ne
    have hm₀_Icc : m₀ ∈ Finset.Icc a b := (Finset.mem_filter.1 hm₀_mem).1
    have hm₀_ge : R + 1 ≤ ‖seq m₀‖ := (Finset.mem_filter.1 hm₀_mem).2
    have hm₀_ne_a : m₀ ≠ a := fun h_eq ↦ by
      rw [h_eq] at hm₀_ge
      linarith
    have ha_lt_m₀ : a < m₀ := lt_of_le_of_ne (Finset.mem_Icc.1 hm₀_Icc).1 hm₀_ne_a.symm
    let m : ℕ := m₀ - 1
    have hm_succ : m + 1 = m₀ := Nat.sub_add_cancel (Nat.one_le_of_lt ha_lt_m₀)
    have ha_le_m : a ≤ m := Nat.le_pred_of_lt ha_lt_m₀
    have hm_le_b : m ≤ b := (Nat.sub_le m₀ 1).trans (Finset.mem_Icc.1 hm₀_Icc).2
    have hm_lt : ‖seq m‖ < R + 1 := by
      by_contra hm_ge
      push Not at hm_ge
      have hm_in : m ∈ S := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨ha_le_m, hm_le_b⟩, hm_ge⟩
      have hm₀_le_m : m₀ ≤ m := Finset.min'_le S m hm_in
      omega
    have hm_N₀ : N₀ ≤ m := (le_max_right N N₀).trans (ha_ge.trans ha_le_m)
    have hstep_lt : ‖seq (m + 1) - seq m‖ < 1 / 2 := hN₀ m hm_N₀
    have hm₀_le : ‖seq m₀‖ ≤ R + 2 := by
      calc ‖seq m₀‖ = ‖seq m + (seq (m + 1) - seq m)‖ := by rw [hm_succ]; congr 1; abel
        _ ≤ ‖seq m‖ + ‖seq (m + 1) - seq m‖ := norm_add_le _ _
        _ ≤ R + 2 := by linarith
    refine ⟨m₀, (le_max_left N N₀).trans (ha_ge.trans ha_lt_m₀.le), ?_⟩
    simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt]
    exact ⟨hm₀_le, hm₀_ge⟩
  have hfreq_ann : ∃ᶠ m in atTop,
      seq m ∈ Metric.closedBall (0 : X) (R + 2) \ Metric.ball (0 : X) (R + 1) :=
    Filter.frequently_atTop.2 hannulus
  obtain ⟨K, hK_mono, hK_ann⟩ := Filter.extraction_of_frequently_atTop hfreq_ann
  have hcomp_ann : IsCompact (Metric.closedBall (0 : X) (R + 2) \ Metric.ball (0 : X) (R + 1)) :=
    (isCompact_closedBall (0 : X) (R + 2)).diff Metric.isOpen_ball
  obtain ⟨y, hy_ann, σ, hσ_mono, hy_lim⟩ := hcomp_ann.tendsto_subseq hK_ann
  have hy_mem : y ∈ clusterPts seq :=
    (mem_clusterPts_iff).2 (hy_lim.mapClusterPt.of_comp (hK_mono.comp hσ_mono).tendsto_atTop)
  have hy_ball : ‖y‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hω_sub hy_mem
  have hy_ge : R + 1 ≤ ‖y‖ := by
    have hnot := hy_ann.2
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hnot
    exact hnot
  linarith

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

namespace NMPGTrace

variable {params : NMPGParams} {f : X → ℝ} {g : X → EReal} {x0 : X}

/-- In a finite-dimensional real inner product space, if the set of accumulation points
`clusterPts trace.x` is nonempty and bounded, then the full iterate sequence `Set.range trace.x`
is bounded. -/
theorem isBounded_range_of_clusterPts_nonempty_isBounded (trace : NMPGTrace params f g x0)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x)
    (hω_ne : (clusterPts trace.x).Nonempty)
    (hω_bdd : Bornology.IsBounded (clusterPts trace.x)) :
    Bornology.IsBounded (Set.range trace.x) :=
  isBounded_range_of_tendsto_succ_sub_zero_of_clusterPts
    (trace.tendsto_norm_succ_sub_zero hg_prop hφ_inf) hω_ne hω_bdd

/-- Uniform positive lower bound on the accepted stepsizes `{trace.γ k}`: in a finite-dimensional
real inner product space, under `ContDiff ℝ 1 f`, properness and quadratic prox-boundedness of `g`,
`inf φ > ⊥`, `LocallyLipschitz (gradient f)`, and nonempty bounded `clusterPts trace.x`, there
exists `γBar > 0` such that `γBar ≤ trace.γ k` for all `k : ℕ`. -/
theorem localLipschitzAccumulationCompactBoundedGamma (trace : NMPGTrace params f g x0)
    (hf : ContDiff ℝ 1 f) (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_prox : VariationalAnalysis.IsHighOrderProxBounded g 2)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x)
    (hgrad_loc : LocallyLipschitz (gradient f))
    (hω_ne : (clusterPts trace.x).Nonempty)
    (hω_bdd : Bornology.IsBounded (clusterPts trace.x)) :
    ∃ γBar > (0 : ℝ), ∀ k : ℕ, γBar ≤ trace.γ k := by
  have hbdd_range := trace.isBounded_range_of_clusterPts_nonempty_isBounded
    hg_prop hφ_inf hω_ne hω_bdd
  obtain ⟨R, hR⟩ := hbdd_range.subset_closedBall (0 : X)
  by_contra hnot
  push Not at hnot
  let γMinPrefix : ℕ → ℝ := fun N ↦
    (Finset.range (N + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩ trace.γ
  have hprefix_pos : ∀ N : ℕ, 0 < γMinPrefix N := fun N ↦
    (Finset.lt_inf'_iff ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩).2 fun j _ ↦ trace.γ_pos j
  have hstep : ∀ prev n : ℕ, ∃ k : ℕ, prev < k ∧ trace.γ k < 1 / ((n : ℝ) + 1) := by
    intro prev n
    let ε : ℝ := min (1 / ((n : ℝ) + 1)) (γMinPrefix prev)
    have hε : 0 < ε := lt_min (by positivity) (hprefix_pos prev)
    obtain ⟨k, hk_lt⟩ := hnot ε hε
    have hk_lt1 : trace.γ k < 1 / ((n : ℝ) + 1) := hk_lt.trans_le (min_le_left _ _)
    have hk_lt2 : trace.γ k < γMinPrefix prev := hk_lt.trans_le (min_le_right _ _)
    have hprev_lt : prev < k := by
      by_contra hle
      push Not at hle
      have hmem : k ∈ Finset.range (prev + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hle)
      have hmin_le : γMinPrefix prev ≤ trace.γ k := Finset.inf'_le trace.γ hmem
      linarith
    exact ⟨k, hprev_lt, hk_lt1⟩
  have hk0 : ∃ k : ℕ, trace.γ k < 1 / ((0 : ℝ) + 1) := hnot _ (by positivity)
  let K : ℕ → ℕ := Nat.rec hk0.choose fun n prev ↦ (hstep prev (n + 1)).choose
  have hK_lt_succ : ∀ n : ℕ, K n < K (n + 1) := fun n ↦ (hstep (K n) (n + 1)).choose_spec.1
  have hK_mono : StrictMono K := strictMono_nat_of_lt_succ hK_lt_succ
  have hK_γ : ∀ n : ℕ, trace.γ (K n) < 1 / ((n : ℝ) + 1) := fun n ↦ by
    cases n with
    | zero =>
      have hK0 : K 0 = hk0.choose := rfl
      rw [hK0, Nat.cast_zero]
      exact hk0.choose_spec
    | succ n => exact (hstep (K n) (n + 1)).choose_spec.2
  have hK_ball : ∀ n : ℕ, trace.x (K n) ∈ Metric.closedBall (0 : X) R := fun n ↦
    hR (Set.mem_range_self (K n))
  obtain ⟨xStar, _, σ, hσ_mono, hxK'⟩ := (isCompact_closedBall (0 : X) R).tendsto_subseq hK_ball
  obtain ⟨γStar, hγStar_pos, hγStar_le⟩ :=
    trace.exists_pos_le_gamma_of_subseq hf hg_prop hg_prox hφ_inf (hK_mono.comp hσ_mono) hxK'
      (hgrad_loc xStar)
  obtain ⟨n, hn⟩ := ((tendsto_order.1 tendsto_one_div_add_atTop_nhds_zero_nat).2 γStar
    hγStar_pos).exists
  have hσ_ge : (n : ℝ) + 1 ≤ (σ n : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ (hσ_mono.id_le n)
  have hdiv_le : 1 / ((σ n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) hσ_ge
  have hγ_lt : trace.γ (K (σ n)) < γStar := (hK_γ (σ n)).trans (hdiv_le.trans_lt hn)
  have hγ_ge : γStar ≤ trace.γ (K (σ n)) := hγStar_le n
  linarith

/-- Global `O(1 / √k)` stationarity-residual rate: if `clusterPts trace.x` is nonempty and compact
in a finite-dimensional real inner product space, and `∇f` is locally Lipschitz, then there exists
`γStar > 0` with `γStar ≤ trace.γ k` for all `k` and
`min_{1 ≤ j ≤ k} ‖x^j - x^{j-1}‖ / γ_j ≤ (1 / √k) * √(2 (φ(x^0) - φ_⋆) / (γ_⋆ p_min (1 - α_max)))`.
-/
theorem localLipschitzAccumulationCompactSublinearRate (trace : NMPGTrace params f g x0)
    (hf : ContDiff ℝ 1 f) (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_prox : VariationalAnalysis.IsHighOrderProxBounded g 2)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x)
    (hgrad_loc : LocallyLipschitz (gradient f))
    (hω_ne : (clusterPts trace.x).Nonempty)
    (hω_comp : IsCompact (clusterPts trace.x)) :
    ∃ γStar > (0 : ℝ), (∀ k : ℕ, γStar ≤ trace.γ k) ∧
      ∀ k : ℕ, ∀ hk : 1 ≤ k,
        (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.2 hk)
            (fun j ↦ ‖trace.x j - trace.x (j - 1)‖ / trace.γ j) ≤
          (1 / √(k : ℝ)) *
            √(2 * (TauCeti.compositeObj f g x0 - trace.φLim) /
              (γStar * params.pMin * (1 - params.αMax))) := by
  obtain ⟨γStar, hγStar_pos, hγStar_le⟩ :=
    trace.localLipschitzAccumulationCompactBoundedGamma hf hg_prop hg_prox hφ_inf hgrad_loc
      hω_ne hω_comp.isBounded
  refine ⟨γStar, hγStar_pos, hγStar_le, fun k hk ↦ ?_⟩
  have hsub := trace.subseq_sublinear_rate_of_pos_le_gamma hg_prop hφ_inf strictMono_id
    hγStar_pos hγStar_le k (subseqPrefix_nonempty_of_le strictMono_id hk)
  have hcard : (Finset.Icc 1 k).card = k := by
    rw [Nat.card_Icc]
    omega
  simpa only [subseqPrefix_id, hcard] using hsub

/-- Bounded-cluster-set variant of `localLipschitzAccumulationCompactSublinearRate` using
`Bornology.IsBounded (clusterPts trace.x)` instead of `IsCompact (clusterPts trace.x)`. -/
theorem localLipschitzAccumulationCompactSublinearRate_of_isBounded
    (trace : NMPGTrace params f g x0)
    (hf : ContDiff ℝ 1 f) (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_prox : VariationalAnalysis.IsHighOrderProxBounded g 2)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x)
    (hgrad_loc : LocallyLipschitz (gradient f))
    (hω_ne : (clusterPts trace.x).Nonempty)
    (hω_bdd : Bornology.IsBounded (clusterPts trace.x)) :
    ∃ γStar > (0 : ℝ), (∀ k : ℕ, γStar ≤ trace.γ k) ∧
      ∀ k : ℕ, ∀ hk : 1 ≤ k,
        (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.2 hk)
            (fun j ↦ ‖trace.x j - trace.x (j - 1)‖ / trace.γ j) ≤
          (1 / √(k : ℝ)) *
            √(2 * (TauCeti.compositeObj f g x0 - trace.φLim) /
              (γStar * params.pMin * (1 - params.αMax))) :=
  trace.localLipschitzAccumulationCompactSublinearRate hf hg_prop hg_prox hφ_inf hgrad_loc
    hω_ne (isCompact_clusterPts_of_isBounded hω_bdd)

end NMPGTrace

end FiniteDimRates

end ClusterPoints

/-! ### Joint Intended-Domain Verification on Dictionary Learning -/

section DictionaryLearningJointSanity

/-- Sublevel coercivity bounds for single-atom (`l = 1`) dictionary learning: any feasible
`(D, C) ∈ effDom (dlNonsmoothReg lambda)` in the initial sublevel set satisfies `‖D‖ = 1` and
`‖C‖ ≤ √(2 * φ(x0)) + ‖Y‖`. -/
theorem dictionaryLearning_oneAtom_sublevel_norm_bounds {n m : ℕ}
    (Y : EuclideanSpace ℝ (Fin n × Fin m)) {lambda : ℝ} (hlambda : 0 ≤ lambda)
    {x0 z : DictionaryLearningSpace n 1 m}
    (hz_dom : z ∈ effDom (dlNonsmoothReg (n := n) (l := 1) (m := m) lambda))
    (hz_le : TauCeti.compositeObj (dlSmoothObj Y) (dlNonsmoothReg lambda) z ≤
      TauCeti.compositeObj (dlSmoothObj Y) (dlNonsmoothReg lambda) x0) :
    ‖z.fst‖ = 1 ∧
      ‖z.snd‖ ≤
        √(2 * TauCeti.compositeObj (dlSmoothObj Y) (dlNonsmoothReg lambda) x0) + ‖Y‖ := by
  rw [effDom_dlNonsmoothReg, mem_dlAtomConstraint_iff] at hz_dom
  have hz_con : z ∈ dlAtomConstraint n 1 m := hz_dom
  have hcol0 : ∑ i : Fin n, z.fst (i, 0) ^ 2 = 1 := hz_dom 0
  have hfst_sq : ‖z.fst‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_one]
    exact hcol0
  have hfst_norm : ‖z.fst‖ = 1 := by
    nlinarith [norm_nonneg z.fst]
  let dc : EuclideanSpace ℝ (Fin n × Fin m) :=
    WithLp.toLp 2 fun p : Fin n × Fin m ↦ ∑ j : Fin 1, z.fst (p.1, j) * z.snd (j, p.2)
  have hdc_sq : ‖dc‖ ^ 2 = ‖z.snd‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [dc, Fin.sum_univ_one, mul_pow]
    calc ∑ i : Fin n, ∑ k : Fin m, z.fst (i, 0) ^ 2 * z.snd (0, k) ^ 2
        = (∑ i : Fin n, z.fst (i, 0) ^ 2) * ∑ k : Fin m, z.snd (0, k) ^ 2 :=
          (Finset.sum_mul_sum Finset.univ Finset.univ (fun i ↦ z.fst (i, 0) ^ 2)
            (fun k ↦ z.snd (0, k) ^ 2)).symm
      _ = 1 * ∑ k : Fin m, z.snd (0, k) ^ 2 := by rw [hcol0]
      _ = ∑ k : Fin m, z.snd (0, k) ^ 2 := one_mul _
  have hdc_norm : ‖dc‖ = ‖z.snd‖ := by
    have h := congrArg Real.sqrt hdc_sq
    rwa [Real.sqrt_sq (norm_nonneg dc), Real.sqrt_sq (norm_nonneg z.snd)] at h
  have hdc_eq : dc = Y - dlResidual Y z := by
    ext ⟨i, k⟩
    simp [dc]
  have hres_sq : ‖dlResidual Y z‖ ^ 2 ≤
      2 * TauCeti.compositeObj (dlSmoothObj Y) (dlNonsmoothReg lambda) x0 := by
    have hobj_eq := dl_compositeObj_eq_of_mem Y lambda hz_con
    have hcard_nn : 0 ≤ lambda * (dlCardCount z.snd : ℝ) :=
      mul_nonneg hlambda (Nat.cast_nonneg _)
    linarith
  have hres_norm : ‖dlResidual Y z‖ ≤
      √(2 * TauCeti.compositeObj (dlSmoothObj Y) (dlNonsmoothReg lambda) x0) := by
    have hsqrt := Real.sqrt_le_sqrt hres_sq
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hsnd_norm : ‖z.snd‖ ≤
      √(2 * TauCeti.compositeObj (dlSmoothObj Y) (dlNonsmoothReg lambda) x0) + ‖Y‖ := by
    calc ‖z.snd‖ = ‖dc‖ := hdc_norm.symm
      _ = ‖Y - dlResidual Y z‖ := by rw [hdc_eq]
      _ ≤ ‖Y‖ + ‖dlResidual Y z‖ := norm_sub_le _ _
      _ ≤ √(2 * TauCeti.compositeObj (dlSmoothObj Y) (dlNonsmoothReg lambda) x0) + ‖Y‖ := by
          linarith
  exact ⟨hfst_norm, hsnd_norm⟩

/-- Every `NMPGTrace` for single-atom (`l = 1`) dictionary learning (`n > 0`, `lambda ≥ 0`) has
bounded iterate range and nonempty compact set of accumulation points. -/
theorem dictionaryLearning_oneAtom_isBounded_range {n m : ℕ} (hn : 0 < n)
    (Y : EuclideanSpace ℝ (Fin n × Fin m)) {lambda : ℝ} (hlambda : 0 ≤ lambda)
    (params : NMPGParams) (x0 : DictionaryLearningSpace n 1 m)
    (trace : NMPGTrace params (dlSmoothObj Y) (dlNonsmoothReg lambda) x0) :
    (∀ k : ℕ, ‖(trace.x k).fst‖ = 1 ∧
      ‖(trace.x k).snd‖ ≤
        √(2 * TauCeti.compositeObj (dlSmoothObj Y) (dlNonsmoothReg lambda) x0) + ‖Y‖) ∧
      Bornology.IsBounded (Set.range trace.x) ∧
      (clusterPts trace.x).Nonempty ∧ IsCompact (clusterPts trace.x) := by
  have hg_prop := dl_isProperPotential hn 1 m lambda
  have hbounds : ∀ k : ℕ, ‖(trace.x k).fst‖ = 1 ∧
      ‖(trace.x k).snd‖ ≤
        √(2 * TauCeti.compositeObj (dlSmoothObj Y) (dlNonsmoothReg lambda) x0) + ‖Y‖ := by
    intro k
    obtain ⟨hk_dom, _, hk_le, _⟩ := trace.mem_sublevel_and_effDom hg_prop k
    exact dictionaryLearning_oneAtom_sublevel_norm_bounds Y hlambda hk_dom hk_le
  let R : ℝ := 1 +
    (√(2 * TauCeti.compositeObj (dlSmoothObj Y) (dlNonsmoothReg lambda) x0) + ‖Y‖)
  have hbdd : Bornology.IsBounded (Set.range trace.x) := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : DictionaryLearningSpace n 1 m)).2 ⟨R, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    obtain ⟨hfst, hsnd⟩ := hbounds k
    have hsq : ‖trace.x k‖ ^ 2 ≤ R ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, hfst, one_pow]
      have hsnd_sq : ‖(trace.x k).snd‖ ^ 2 ≤
          (√(2 * TauCeti.compositeObj (dlSmoothObj Y) (dlNonsmoothReg lambda) x0) + ‖Y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hsnd 2
      have hcross : 0 ≤ 2 * (√(2 * TauCeti.compositeObj (dlSmoothObj Y)
          (dlNonsmoothReg lambda) x0) + ‖Y‖) := by positivity
      dsimp only [R]
      nlinarith
    have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
    have habs := sq_le_sq.1 hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hR_nn] at habs
  obtain ⟨hω_ne, hω_comp⟩ := nonempty_and_isCompact_clusterPts_of_isBounded_range hbdd
  exact ⟨hbounds, hbdd, hω_ne, hω_comp⟩

/-- Joint intended-domain witness on `DictionaryLearningSpace 2 1 2` (`Y ≠ 0`, `λ = 1 / 10`,
`p_k = 1 / 2`, spectral stepsize proposals `projectedSpectralStepsize`): produces a nonmonotone
trace on which boundedness, nonempty compact cluster set, asymptotic convergence, subsequential
M-stationarity, finite termination, nonasymptotic iterate displacement rate, uniform stepsize lower
bound, and global sublinear stationarity-residual rate all apply simultaneously. -/
theorem dictionaryLearning_joint_convergence_and_rates :
    let params : NMPGParams := {
      γMin := 1 / 2
      γMax := 2
      αMin := 1 / 4
      αMax := 1 / 2
      βMin := 1 / 2
      βMax := 1 / 2
      pMin := 1 / 2
      γMin_pos := by norm_num
      γMin_le_γMax := by norm_num
      αMin_pos := by norm_num
      αMin_le_αMax := by norm_num
      αMax_lt_one := by norm_num
      βMin_pos := by norm_num
      βMin_le_βMax := by norm_num
      βMax_lt_one := by norm_num
      pMin_pos := by norm_num
      pMin_le_one := by norm_num
    }
    let Y : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
      WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then (1 : ℝ) else 0
    let f := dlSmoothObj (l := 1) Y
    let g := dlNonsmoothReg (n := 2) (l := 1) (m := 2) (1 / 10)
    let x0 := dlInitPoint 2 1 2
    Y ≠ 0 ∧
      ∃ trace : NMPGTrace params f g x0,
        (∀ k : ℕ, trace.x k ∈ dlAtomConstraint 2 1 2) ∧
        (∀ k : ℕ, trace.p (k + 1) = 1 / 2) ∧
        ((trace.step 0).γ0 = projectedSpectralStepsize params f x0 x0) ∧
        (∀ k : ℕ, (trace.step (k + 1)).γ0 =
          projectedSpectralStepsize params f (trace.x k) (trace.x (k + 1))) ∧
        Bornology.IsBounded (Set.range trace.x) ∧
        ((clusterPts trace.x).Nonempty ∧ IsCompact (clusterPts trace.x)) ∧
        (∃ φStar : ℝ, (⨅ x : DictionaryLearningSpace 2 1 2,
              TauCeti.erealCompositeObj f g x).toReal ≤ φStar ∧
            Tendsto (fun k ↦ TauCeti.compositeObj f g (trace.x k)) atTop (𝓝 φStar) ∧
            Tendsto trace.Φ atTop (𝓝 φStar) ∧ (∀ k : ℕ, φStar ≤ trace.Φ k) ∧
            Summable (fun j : ℕ ↦ (1 / trace.γ (j + 1)) * ‖trace.x (j + 1) - trace.x j‖ ^ 2) ∧
            Tendsto (fun k ↦ ‖trace.x (k + 1) - trace.x k‖) atTop (𝓝 0)) ∧
        (∀ xStar ∈ clusterPts trace.x,
          IsMStationary (TauCeti.erealCompositeObj f g) xStar ∧
            TauCeti.compositeObj f g xStar = trace.φLim ∧
            Tendsto (fun k ↦ TauCeti.compositeObj f g (trace.x k)) atTop
              (𝓝 (TauCeti.compositeObj f g xStar)) ∧
            Tendsto trace.Φ atTop (𝓝 (TauCeti.compositeObj f g xStar))) ∧
        (∀ ε > (0 : ℝ), ∃ k : ℕ, 1 ≤ k ∧
          nmpgResidual f (trace.x (k - 1)) (trace.γ k) (trace.x k) ≤ ε ∧
          IsEpsMStationary (TauCeti.erealCompositeObj f g) (trace.x k) ε) ∧
        (∀ k : ℕ, ∀ hk : 1 ≤ k,
          (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.2 hk)
              (fun j ↦ ‖trace.x j - trace.x (j - 1)‖) ≤
            (1 / √(k : ℝ)) *
              √(2 * params.γMax * (TauCeti.compositeObj f g x0 - trace.φLim) /
                (params.pMin * (1 - params.αMax)))) ∧
        (∃ γBar > (0 : ℝ), ∀ k : ℕ, γBar ≤ trace.γ k) ∧
        (∃ γStar > (0 : ℝ), (∀ k : ℕ, γStar ≤ trace.γ k) ∧
          ∀ k : ℕ, ∀ hk : 1 ≤ k,
            (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.2 hk)
                (fun j ↦ ‖trace.x j - trace.x (j - 1)‖ / trace.γ j) ≤
              (1 / √(k : ℝ)) *
                √(2 * (TauCeti.compositeObj f g x0 - trace.φLim) /
                  (γStar * params.pMin * (1 - params.αMax)))) := by
  let params : NMPGParams := {
    γMin := 1 / 2
    γMax := 2
    αMin := 1 / 4
    αMax := 1 / 2
    βMin := 1 / 2
    βMax := 1 / 2
    pMin := 1 / 2
    γMin_pos := by norm_num
    γMin_le_γMax := by norm_num
    αMin_pos := by norm_num
    αMin_le_αMax := by norm_num
    αMax_lt_one := by norm_num
    βMin_pos := by norm_num
    βMin_le_βMax := by norm_num
    βMax_lt_one := by norm_num
    pMin_pos := by norm_num
    pMin_le_one := by norm_num
  }
  let Y : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then (1 : ℝ) else 0
  have hY : Y ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun M : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ M (0, 0)) h0
    simp [Y] at hval
  have hlambda : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have hn : 0 < 2 := by decide
  obtain ⟨trace, hcon, hp, hγ0, hγ_succ⟩ := dictionaryLearning_exists_spectral_nmpgTrace
    (n := 2) (l := 1) (m := 2) hn Y hlambda params (dlInitPoint_mem_dlAtomConstraint hn 1 2)
  obtain ⟨_, hbdd, hω_ne, hω_comp⟩ := dictionaryLearning_oneAtom_isBounded_range
    hn Y hlambda params (dlInitPoint 2 1 2) trace
  have hf := dl_smoothObj_contDiff_one (l := 1) Y
  have hgrad := dl_gradient_locallyLipschitz (l := 1) Y
  have hg_prop := dl_isProperPotential hn 1 2 (1 / 10)
  have hg_lsc := dl_lowerSemicontinuous (n := 2) (l := 1) (m := 2) hlambda
  have hg_prox := dl_isHighOrderProxBounded (n := 2) (l := 1) (m := 2) hlambda
  have hφ_inf := dl_iInf_erealCompositeObj_gt_bot (l := 1) Y hlambda
  refine ⟨hY, trace, hcon, hp, hγ0, hγ_succ, hbdd, ⟨hω_ne, hω_comp⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact trace.asymptotic_properties hg_prop hφ_inf
  · exact fun xStar hxStar ↦
      trace.subseqStationarity hf hg_prop hg_lsc hg_prox hφ_inf (Or.inr hgrad) hxStar
  · exact fun ε hε ↦
      trace.finiteTermination_of_clusterPt hf hg_prop hg_prox hφ_inf hε hω_ne
  · exact fun k hk ↦ trace.localRateIterates hg_prop hφ_inf k hk
  · exact trace.localLipschitzAccumulationCompactBoundedGamma hf hg_prop hg_prox hφ_inf hgrad
      hω_ne hω_comp.isBounded
  · exact trace.localLipschitzAccumulationCompactSublinearRate hf hg_prop hg_prox hφ_inf hgrad
      hω_ne hω_comp

end DictionaryLearningJointSanity

end Papers.arxiv_2211_04827
end
