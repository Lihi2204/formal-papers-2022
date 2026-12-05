module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laya Ghodrati, Victor M. Panaretos,
   "Minimax Rate for Optimal Transport Regression Between Distributions", arXiv:2206.01447v1,
   https://arxiv.org/abs/2206.01447. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01447.Defs
public import Papers.arxiv_2206_01447.IsotonicEmbedding

import PaperLib.MeasureTheory.Constructions.SuslinProbability
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Existence and Explicit Dirac Representation of the Fréchet Least-Squares Estimator

This module establishes the existence of the Fréchet least-squares estimator $\hat{T}_N$ on
$\Omega = [0, 1]$ with $Q = \mathrm{Unif}([0, 1])$ for arbitrary regressor/response samples,
and constructs the explicit closed-form isotonic regression estimator on Dirac samples:

1. **Characterization of $\mathcal{T}$ for $Q = \mathrm{Unif}([0, 1])$**
   (`mem_optimalTransportMapSet_unitIntervalUniform_iff`): $T \in \mathcal{T}$ if and only if
   $T : [0, 1] \to [0, 1]$ is non-decreasing (`Monotone T`).
2. **General existence (`exists_frechetLSEstimator`)**: for any $N \in \mathbb{N}$ and any
   sample $(\mu, \nu) \in \mathcal{W}_2([0, 1])^N \times \mathcal{W}_2(\mathbb{R})^N$, the
   Fréchet least-squares functional $M_N(T)$ attains its minimum on $\mathcal{T}$, proved via
   sequential Helly selection and dominated convergence along diagonal couplings.
3. **Closed-form isotonic Fréchet least-squares estimator (`diracIsoLSE`)**: the clamped
   min-max isotonic regression map, proved monotone, in $\mathcal{T}$, jointly measurable,
   satisfying upper/lower witness bounds, and minimizing $\sum_i (T(X_i) - Y_i)^2$ via KKT block
   conditions and Abel summation (`diracIsoLSE_isFrechetLSEstimator`).
4. **Dirac unembedding and measurable estimator (`diracUnembedSample`,
   `diracFrechetLSEstimator`)**: measurable recovery of $(X_i, Y_i)$ on Dirac pairs, joint
   $L^2(Q)$ measurability for arbitrary target maps $T_0$, and almost-everywhere optimality under
   `(gaussianDiracOTLaw N).sampleLaw T₀`.

## Main declarations

- `mem_optimalTransportMapSet_unitIntervalUniform_iff`: equivalence between
  `optimalTransportMapSet 0 1 unitIntervalUniform` and `Monotone`.
- `exists_frechetLSEstimator`: existence of a Fréchet least-squares estimator for arbitrary
  $(\mu, \nu)$.
- `diracIsoLSE`, `diracIsoLSE_isFrechetLSEstimator`: closed-form isotonic Fréchet least-squares
  estimator on Dirac regressor-response samples.
- `diracUnembedSample`, `diracFrechetLSEstimator`: measurable Dirac unembedding and full
  Fréchet least-squares estimator on $(\mathcal{W}_2([0, 1]) \times \mathcal{W}_2(\mathbb{R}))^N$.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2206.01447v1`):
- Section 1: characterization of $\mathcal{T}$ and
  existence of $\hat{T}_N = \arg\min_{T \in \mathcal{T}} M_N(T)$.
- Section 3 (lines 225–226): equivalence between Fréchet least squares on Dirac pairs and
  classical isotonic least squares, and measurability of the estimator in `otMinimaxRiskL2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2206_01447

open scoped Papers.arxiv_2206_01447

/-! ### 1. Characterization of `optimalTransportMapSet` for `unitIntervalUniform` -/

section ParameterSet

private def clamp01 (x : ℝ) : DomainInterval 0 1 :=
  ⟨max 0 (min 1 x), ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩⟩

private lemma clamp01_coe_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : (clamp01 x : ℝ) = x := by
  simp [clamp01, min_eq_right hx.2, max_eq_right hx.1]

private lemma clamp01_coe_self (x : DomainInterval 0 1) : clamp01 (x : ℝ) = x :=
  Subtype.ext (clamp01_coe_of_mem x.2)

private lemma clamp01_mono : Monotone clamp01 :=
  fun _ _ hxy ↦ Subtype.coe_le_coe.mp (max_le_max le_rfl (min_le_min le_rfl hxy))

private lemma clamp01_le_of_lt {q : ℝ} {x : DomainInterval 0 1} (hq : q < (x : ℝ)) : clamp01 q ≤
    x := by
  rw [← Subtype.coe_le_coe, clamp01]; exact max_le x.2.1 ((min_le_right 1 q).trans hq.le)

private lemma le_clamp01_of_lt {x : DomainInterval 0 1} {q : ℝ} (hq : (x : ℝ) < q) : x ≤
    clamp01 q := by
  rw [← Subtype.coe_le_coe, clamp01]; exact le_trans (le_min x.2.2 hq.le) (le_max_right 0 _)

private lemma monotone_extendIntervalMap {T : DomainInterval 0 1 → DomainInterval 0 1}
    (hT : Monotone T) : Monotone (extendIntervalMap T) := fun _ _ hxy ↦ by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  simp only [extendIntervalMap_def, h01, ↓reduceDIte]
  exact Subtype.coe_le_coe.mpr (hT (clamp01_mono hxy))

private lemma ae_unitIntervalUniform_of_ae_volume {P : ℝ → Prop}
    (hP : ∀ᵐ y ∂(volume : Measure ℝ), P y) :
    ∀ᵐ (x : DomainInterval 0 1) ∂unitIntervalUniform, P x.1 := by
  have hnull : (volume : Measure ℝ) {y | ¬ P y} = 0 := ae_iff.mp hP
  obtain ⟨s, hsub, hs_meas, hs_null⟩ := exists_measurable_superset_of_null hnull
  have hemb : MeasurableEmbedding (Subtype.val : DomainInterval 0 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  let pre : Set (DomainInterval 0 1) := (Subtype.val : DomainInterval 0 1 → ℝ) ⁻¹' s
  have hpre_meas : MeasurableSet pre := measurable_subtype_coe hs_meas
  have hcomap : unitIntervalUniform pre = 0 := by
    have hu : unitIntervalUniform pre =
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).comap Subtype.val) pre := rfl
    rw [hu, Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht ↦ hemb.measurableSet_image.mpr ht) _ hpre_meas]
    refine nonpos_iff_eq_zero.mp (le_trans (Measure.restrict_apply_le _ _) ?_)
    refine le_trans (measure_mono ?_) hs_null.le
    intro y ⟨x, hx, hxy⟩
    exact hxy ▸ hx
  rw [ae_iff]
  exact measure_mono_null (fun (x : DomainInterval 0 1) (hx : ¬ P x.1) ↦ hsub hx) hcomap

/-- For $\Omega = [0, 1]$ and $Q = \mathrm{Unif}([0, 1])$, membership in $\mathcal{T}$ is
equivalent to monotonicity of $T : [0, 1] \to [0, 1]$. -/
theorem mem_optimalTransportMapSet_unitIntervalUniform_iff
    {T : DomainInterval 0 1 → DomainInterval 0 1} :
    T ∈ optimalTransportMapSet 0 1 unitIntervalUniform ↔ Monotone T := by
  rw [mem_optimalTransportMapSet_iff]
  refine ⟨fun h ↦ h.1, fun hT ↦ ⟨hT, (ae_unitIntervalUniform_of_ae_volume
    (P := fun y ↦ y ∈ Set.Icc (0 : ℝ) 1 →
      DifferentiableWithinAt ℝ (extendIntervalMap T) (Set.Icc 0 1) y ∧
        0 ≤ derivWithin (extendIntervalMap T) (Set.Icc 0 1) y) ?_).mono
    fun x hx ↦ hx x.2⟩⟩
  filter_upwards [(monotone_extendIntervalMap hT).ae_hasDerivAt] with y hy hy_icc
  refine ⟨hy.differentiableAt.differentiableWithinAt, ?_⟩
  rw [hy.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one y hy_icc)]
  exact ENNReal.toReal_nonneg

end ParameterSet

/-! ### 2. Existence of a Fréchet Least-Squares Estimator via Helly Selection -/

section Existence

private lemma helly_rat_subseq (T : ℕ → DomainInterval 0 1 → DomainInterval 0 1)
    (hT : ∀ n, Monotone (T n)) :
    ∃ (g₀ : ℚ → DomainInterval 0 1) (φ : ℕ → ℕ), StrictMono φ ∧ Monotone g₀ ∧
      (∀ q₁ q₂ : ℚ, clamp01 (q₁ : ℝ) = clamp01 (q₂ : ℝ) → g₀ q₁ = g₀ q₂) ∧
      ∀ q : ℚ, Tendsto (fun n ↦ T (φ n) (clamp01 (q : ℝ))) atTop (𝓝 (g₀ q)) := by
  have hseq : ∃ g₀ ∈ (Set.univ : Set (ℚ → DomainInterval 0 1)), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto ((fun n (q : ℚ) ↦ T n (clamp01 (q : ℝ))) ∘ φ) atTop (𝓝 g₀) :=
    (isCompact_univ : IsCompact (Set.univ : Set (ℚ → DomainInterval 0 1))).isSeqCompact
      fun n ↦ Set.mem_univ (fun q : ℚ ↦ T n (clamp01 (q : ℝ)))
  obtain ⟨g₀, -, φ, hφ_mono, hφ_lim⟩ := hseq
  have hlim : ∀ q : ℚ, Tendsto (fun n ↦ T (φ n) (clamp01 (q : ℝ))) atTop (𝓝 (g₀ q)) :=
    tendsto_pi_nhds.mp hφ_lim
  refine ⟨g₀, φ, hφ_mono, fun q₁ q₂ hq ↦ le_of_tendsto_of_tendsto (hlim q₁) (hlim q₂)
    (Filter.Eventually.of_forall fun n ↦ hT (φ n) (clamp01_mono (Rat.cast_le.mpr hq))), ?_, hlim⟩
  intro q₁ q₂ hq
  exact tendsto_nhds_unique (hlim q₁)
    ((show (fun n ↦ T (φ n) (clamp01 (q₁ : ℝ))) = fun n ↦ T (φ n) (clamp01 (q₂ : ℝ)) from
      funext fun _ ↦ congrArg (T _) hq) ▸ hlim q₂)

private lemma helly_subseq_everywhere (T : ℕ → DomainInterval 0 1 → DomainInterval 0 1)
    (hT : ∀ n, Monotone (T n)) :
    ∃ (T_star : DomainInterval 0 1 → DomainInterval 0 1) (ψ : ℕ → ℕ),
      StrictMono ψ ∧ Monotone T_star ∧
      ∀ x : DomainInterval 0 1, Tendsto (fun n ↦ T (ψ n) x) atTop (𝓝 (T_star x)) := by
  classical
  obtain ⟨g₀, φ, hφ_mono, hg₀_mono, hg₀_clamp, hφ_lim⟩ := helly_rat_subseq T hT
  let S_rat (x : DomainInterval 0 1) : Set ℝ :=
    {r : ℝ | ∃ q : ℚ, (x : ℝ) ≤ (q : ℝ) ∧ r = (g₀ q : ℝ)}
  have hS_ne : ∀ x, (S_rat x).Nonempty := fun x ↦ by
    obtain ⟨q, hq⟩ := exists_rat_gt (x : ℝ); exact ⟨(g₀ q : ℝ), q, hq.le, rfl⟩
  have hS_bdd : ∀ x, BddBelow (S_rat x) := fun x ↦ ⟨0, by rintro _ ⟨q, _, rfl⟩; exact (g₀ q).2.1⟩
  let g : DomainInterval 0 1 → DomainInterval 0 1 := fun x ↦ clamp01 (sInf (S_rat x))
  have hg_coe : ∀ x, (g x : ℝ) = sInf (S_rat x) := fun x ↦ by
    refine clamp01_coe_of_mem ⟨le_csInf (hS_ne x) (by rintro _ ⟨q, _, rfl⟩; exact (g₀ q).2.1), ?_⟩
    obtain ⟨q, hq⟩ := exists_rat_gt (x : ℝ)
    exact (csInf_le (hS_bdd x) ⟨q, hq.le, rfl⟩).trans (g₀ q).2.2
  have hg_mono : Monotone g := fun x y hxy ↦ by
    rw [← Subtype.coe_le_coe, hg_coe, hg_coe]
    exact csInf_le_csInf (hS_bdd x) (hS_ne y)
      (by rintro _ ⟨q, hq, rfl⟩; exact ⟨q, (Subtype.coe_le_coe.mpr hxy).trans hq, rfl⟩)
  have hg_rat : ∀ r : ℚ, g (clamp01 (r : ℝ)) = g₀ r := fun r ↦ by
    let r' : ℚ := max 0 (min 1 r)
    have hr'_mem : (r' : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      simp only [r', Rat.cast_max, Rat.cast_zero, Rat.cast_min, Rat.cast_one]
      exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
    have hclamp_eq : clamp01 (r : ℝ) = clamp01 (r' : ℝ) := Subtype.ext (by
      rw [clamp01_coe_of_mem hr'_mem]; simp [clamp01, r'])
    have hr'_coe : (clamp01 (r : ℝ) : ℝ) = (r' : ℝ) := by
      rw [hclamp_eq, clamp01_coe_of_mem hr'_mem]
    apply Subtype.ext; rw [hg_coe, hg₀_clamp r r' hclamp_eq]
    refine le_antisymm (csInf_le (hS_bdd _) ⟨r', hr'_coe.le, rfl⟩) (le_csInf (hS_ne _) ?_)
    rintro _ ⟨q, hq, rfl⟩; rw [hr'_coe] at hq; exact hg₀_mono (Rat.cast_le.mp hq)
  have hconv_cont : ∀ x : DomainInterval 0 1, ContinuousAt (extendIntervalMap g) (x : ℝ) →
      Tendsto (fun n ↦ T (φ n) x) atTop (𝓝 (g x)) := by
    intro x hx_cont; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hx_cont (ε / 2) (half_pos hε)
    obtain ⟨q₁, _, hq₁_lt⟩ := exists_rat_btwn (sub_lt_self (x : ℝ) hδ)
    obtain ⟨q₂, hq₂_gt, _⟩ := exists_rat_btwn (lt_add_of_pos_right (x : ℝ) hδ)
    have h_ext : ∀ q : ℚ, dist (q : ℝ) (x : ℝ) < δ → |(g₀ q : ℝ) - (g x : ℝ)| < ε / 2 :=
      fun q hq_dist ↦ by
        have hd := hδ_ball hq_dist
        rw [extendIntervalMap_coe, extendIntervalMap_def] at hd
        have h01 : (0 : ℝ) ≤ 1 := zero_le_one; simp only [h01, ↓reduceDIte] at hd
        have hq_eq : (⟨max 0 (min 1 (q : ℝ)),
          ⟨le_max_left 0 _, max_le h01 (min_le_left 1 _)⟩⟩ : DomainInterval 0 1) =
          clamp01 (q : ℝ) := rfl
        rwa [hq_eq, hg_rat q, Real.dist_eq] at hd
    have hg1 := h_ext q₁ (by rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩)
    have hg2 := h_ext q₂ (by rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hφ_lim q₁) (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hφ_lim q₂) (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hlow := hN₁ n (le_trans (le_max_left _ _) hn)
    have hhigh := hN₂ n (le_trans (le_max_right _ _) hn)
    have hmono1 : (T (φ n) (clamp01 (q₁ : ℝ)) : ℝ) ≤ (T (φ n) x : ℝ) :=
      Subtype.coe_le_coe.mpr (hT (φ n) (clamp01_le_of_lt hq₁_lt))
    have hmono2 : (T (φ n) x : ℝ) ≤ (T (φ n) (clamp01 (q₂ : ℝ)) : ℝ) :=
      Subtype.coe_le_coe.mpr (hT (φ n) (le_clamp01_of_lt hq₂_gt))
    rw [abs_sub_lt_iff] at hg1 hg2
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_lt_iff] at hlow hhigh ⊢
    exact ⟨by linarith, by linarith⟩
  let D : Set (DomainInterval 0 1) := {x | ¬ ContinuousAt (extendIntervalMap g) (x : ℝ)}
  have : Countable D := ((monotone_extendIntervalMap hg_mono).countable_not_continuousAt.preimage
    Subtype.val_injective).to_subtype
  obtain ⟨hD, -, ψ', hψ'_mono, hψ'_lim⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (D → DomainInterval 0 1))).isSeqCompact
      fun n ↦ Set.mem_univ (fun d : D ↦ T (φ n) d.1)
  let ψ : ℕ → ℕ := φ ∘ ψ'
  let T_star : DomainInterval 0 1 → DomainInterval 0 1 :=
    fun x ↦ if hx : x ∈ D then hD ⟨x, hx⟩ else g x
  have hconv : ∀ x : DomainInterval 0 1, Tendsto (fun n ↦ T (ψ n) x) atTop (𝓝 (T_star x)) :=
    fun x ↦ by
      by_cases hx : x ∈ D
      · simpa [T_star, hx, ψ] using tendsto_pi_nhds.mp hψ'_lim ⟨x, hx⟩
      · dsimp only [T_star, ψ]; simp only [hx, ↓reduceDIte]
        exact (hconv_cont x (by simpa [D] using hx)).comp hψ'_mono.tendsto_atTop
  exact ⟨T_star, ψ, hφ_mono.comp hψ'_mono, fun x y hxy ↦
    le_of_tendsto_of_tendsto (hconv x) (hconv y)
      (Filter.Eventually.of_forall fun n ↦ hT (ψ n) hxy), hconv⟩

private lemma tendsto_pushforwardWasserstein_of_tendsto {N : ℕ}
    (μ : Fin N → RegressorSpace 0 1) (T : ℕ → DomainInterval 0 1 → DomainInterval 0 1)
    (hT : ∀ n, T n ∈ optimalTransportMapSet 0 1 unitIntervalUniform)
    {T_star : DomainInterval 0 1 → DomainInterval 0 1}
    (hT_star : T_star ∈ optimalTransportMapSet 0 1 unitIntervalUniform)
    (hconv : ∀ x : DomainInterval 0 1, Tendsto (fun n ↦ T n x) atTop (𝓝 (T_star x)))
    (i : Fin N) :
    Tendsto (fun n ↦ pushforwardWasserstein (hT n) (μ i)) atTop
      (𝓝 (pushforwardWasserstein hT_star (μ i))) := by
  let m : Measure (DomainInterval 0 1) :=
    ((μ i : ProbabilityMeasure (DomainInterval 0 1)) : Measure (DomainInterval 0 1))
  let π : Measure (DomainInterval 0 1 × DomainInterval 0 1) := m.map fun x ↦ (x, x)
  have hm_prob : IsProbabilityMeasure m := inferInstance
  have hdiag_meas : Measurable fun x : DomainInterval 0 1 ↦ (x, x) :=
    measurable_id.prodMk measurable_id
  have hπ : TauCeti.IsCoupling π m m :=
    ⟨(Measure.fst_map_prodMk measurable_id measurable_id).trans Measure.map_id,
     (Measure.snd_map_prodMk measurable_id measurable_id).trans Measure.map_id⟩
  have hT_meas : ∀ n, Measurable fun x : DomainInterval 0 1 ↦ (T n x : ℝ) := fun n ↦
    continuous_subtype_val.measurable.comp (measurable_of_mem_optimalTransportMapSet (hT n))
  have hTs_meas : Measurable fun x : DomainInterval 0 1 ↦ (T_star x : ℝ) :=
    continuous_subtype_val.measurable.comp (measurable_of_mem_optimalTransportMapSet hT_star)
  have h_elp_eq : ∀ n,
      eLpNorm (fun x : DomainInterval 0 1 ↦ edist (T n x : ℝ) (T_star x : ℝ)) 2 m =
        eLpNorm (fun x : DomainInterval 0 1 ↦ (T n x : ℝ) - (T_star x : ℝ)) 2 m := fun n ↦
    eLpNorm_congr_eNorm_ae ((hT_meas n).edist hTs_meas).aestronglyMeasurable
      ((hT_meas n).sub hTs_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        simp [edist_dist, Real.dist_eq, Real.eNorm_eq_ofReal_abs])
  have h_bdd : ∀ n x, |(T n x : ℝ) - (T_star x : ℝ)| ≤ 1 := fun n x ↦
    abs_le.mpr ⟨by linarith [(T n x).2.1, (T_star x).2.2],
      by linarith [(T n x).2.2, (T_star x).2.1]⟩
  have h_memLp : ∀ n, MemLp (fun x : DomainInterval 0 1 ↦ (T n x : ℝ) - (T_star x : ℝ)) 2 m :=
    fun n ↦ MemLp.of_bound ((hT_meas n).sub hTs_meas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using h_bdd n x)
  have h_int_tend : Tendsto
      (fun n ↦ ∫ x : DomainInterval 0 1, ((T n x : ℝ) - (T_star x : ℝ)) ^ 2 ∂m) atTop (𝓝 0) := by
    have h0 := tendsto_integral_of_dominated_convergence (μ := m)
      (F := fun n x ↦ ((T n x : ℝ) - (T_star x : ℝ)) ^ 2)
      (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
      (fun n ↦ ((Measurable.sub (hT_meas n) hTs_meas).pow_const 2).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; have := abs_le.mp (h_bdd n x); nlinarith)
      (Filter.Eventually.of_forall fun x ↦ by
        have hsub : Tendsto (fun n ↦ (T n x : ℝ) - (T_star x : ℝ)) atTop (𝓝 0) := by
          simpa using (continuous_subtype_val.tendsto _ |>.comp (hconv x)).sub_const (T_star x : ℝ)
        simpa using hsub.pow 2)
    simpa only [integral_zero] using h0
  have h_elp_tend : Tendsto
      (fun n ↦ (eLpNorm (fun x : DomainInterval 0 1 ↦ edist (T n x : ℝ) (T_star x : ℝ)) 2 m).toReal)
      atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp h_int_tend; rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n ↦ ?_
    have hnn : 0 ≤ ∫ x : DomainInterval 0 1, ((T n x : ℝ) - (T_star x : ℝ)) ^ 2 ∂m :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [Function.comp_apply, Real.sqrt_eq_iff_mul_self_eq hnn ENNReal.toReal_nonneg, ← sq,
      h_elp_eq n, (h_memLp n).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, sq_abs, Real.rpow_two]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_natCast, ← Real.rpow_mul hnn]
    norm_num
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_elp_tend
    (fun _ ↦ dist_nonneg) fun n ↦ ?_
  have h_ne_top :
      eLpNorm (fun x : DomainInterval 0 1 ↦ edist (T n x : ℝ) (T_star x : ℝ)) 2 m ≠ ⊤ := by
    rw [h_elp_eq n]; exact (h_memLp n).eLpNorm_lt_top.ne
  have h_edist_le :
      edist (pushforwardWasserstein (hT n) (μ i)) (pushforwardWasserstein hT_star (μ i)) ≤
        eLpNorm (fun x : DomainInterval 0 1 ↦ edist (T n x : ℝ) (T_star x : ℝ)) 2 m := by
    rw [TauCeti.WassersteinSpace.edist_def, coe_pushforwardWasserstein, coe_pushforwardWasserstein]
    refine (TauCeti.wassersteinEDist_map_le_eLpNorm hπ (hT_meas n).aestronglyMeasurable
      hTs_meas.aestronglyMeasurable).trans_eq ?_
    dsimp only [π]
    exact eLpNorm_map_measure
      (((hT_meas n).comp measurable_fst).edist
        ((hTs_meas).comp measurable_snd)).aestronglyMeasurable
      hdiag_meas.aemeasurable
  simpa [TauCeti.WassersteinSpace.dist_def] using ENNReal.toReal_mono h_ne_top h_edist_le

private lemma tendsto_fin_sum {M : ℕ} (f : Fin M → ℕ → ℝ) (l : Fin M → ℝ)
    (hf : ∀ i : Fin M, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i : Fin M, f i n) atTop (𝓝 (∑ i : Fin M, l i)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    simp_rw [Fin.sum_univ_succ]
    exact (hf 0).add (ih (fun i ↦ f i.succ) (fun i ↦ l i.succ) fun i ↦ hf i.succ)

/-- **Existence of a Fréchet least-squares estimator**: for any sample size $N$ and any pairs
$(\mu_i, \nu_i) \in \mathcal{W}_2([0, 1]) \times \mathcal{W}_2(\mathbb{R})$, there exists
$\hat{T}_N \in \mathcal{T}$ minimizing $M_N(T)$ over
`optimalTransportMapSet 0 1 unitIntervalUniform`. -/
theorem exists_frechetLSEstimator (N : ℕ) (μ : Fin N → RegressorSpace 0 1)
    (ν : Fin N → ResponseSpace) :
    ∃ T_hat, IsFrechetLSEstimator (Q := unitIntervalUniform) μ ν T_hat := by
  let 𝒯 := optimalTransportMapSet 0 1 unitIntervalUniform
  let Tconst : DomainInterval 0 1 → DomainInterval 0 1 := fun _ ↦ clamp01 0
  let vals : Set ℝ := {r | ∃ (T : DomainInterval 0 1 → DomainInterval 0 1) (hT : T ∈ 𝒯),
    r = frechetLeastSquaresObj μ ν hT}
  have hvals_ne : vals.Nonempty := ⟨_, Tconst,
    mem_optimalTransportMapSet_unitIntervalUniform_iff.mpr fun _ _ _ ↦ le_rfl, rfl⟩
  have hvals_bdd : BddBelow vals :=
    ⟨0, by rintro _ ⟨T, hT, rfl⟩; rw [frechetLeastSquaresObj_def]; positivity⟩
  have hseq_ex : ∀ n : ℕ, ∃ (T : DomainInterval 0 1 → DomainInterval 0 1),
      ∃ (hT : T ∈ 𝒯), frechetLeastSquaresObj μ ν hT < sInf vals + 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨_, ⟨T, hT, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hvals_ne
      (lt_add_of_pos_right (sInf vals) (one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)))
    exact ⟨T, hT, hr⟩
  choose T_seq hT_seq hlt_seq using hseq_ex
  obtain ⟨T_star, ψ, hψ_mono, hT_star_mono, hconv⟩ :=
    helly_subseq_everywhere T_seq fun n ↦ (hT_seq n).1
  have hT_star : T_star ∈ 𝒯 := mem_optimalTransportMapSet_unitIntervalUniform_iff.mpr hT_star_mono
  have hobj_sub_lim :
      Tendsto (fun n ↦ frechetLeastSquaresObj μ ν (hT_seq (ψ n))) atTop (𝓝 (sInf vals)) :=
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / (↑n + 1)) atTop (𝓝 0)))
      (fun n ↦ csInf_le hvals_bdd ⟨T_seq n, hT_seq n, rfl⟩)
      (fun n ↦ (hlt_seq n).le)).comp hψ_mono.tendsto_atTop
  have hobj_star_lim : Tendsto (fun n ↦ frechetLeastSquaresObj μ ν (hT_seq (ψ n))) atTop
      (𝓝 (frechetLeastSquaresObj μ ν hT_star)) := by
    simp only [frechetLeastSquaresObj_def]
    exact tendsto_const_nhds.mul (tendsto_fin_sum _ _ fun i ↦
      ((tendsto_pushforwardWasserstein_of_tendsto μ (fun n ↦ T_seq (ψ n))
        (fun n ↦ hT_seq (ψ n)) hT_star hconv i).dist tendsto_const_nhds).pow 2)
  refine ⟨T_star, hT_star, fun {T} hT ↦ ?_⟩
  rw [tendsto_nhds_unique hobj_star_lim hobj_sub_lim]; exact csInf_le hvals_bdd ⟨T, hT, rfl⟩

end Existence

/-! ### 3. Closed-Form Clamped Min-Max Isotonic Regression Estimator -/

section DiracIsoLSE

private def isoAvg (N : ℕ) (X : Fin N → DomainInterval 0 1) (Y : Fin N → ℝ) (i j : Fin N) : ℝ :=
  let S := Finset.univ.filter fun k : Fin N ↦ X i ≤ X k ∧ X k ≤ X j
  (∑ k ∈ S, Y k) / (S.card : ℝ)

private def diracIsoLSERaw (N : ℕ) (X : Fin N → DomainInterval 0 1) (Y : Fin N → ℝ)
    (x : DomainInterval 0 1) : ℝ :=
  let L := Finset.univ.filter fun i : Fin N ↦ X i ≤ x
  let R := Finset.univ.filter fun j : Fin N ↦ x ≤ X j
  if hL : L.Nonempty then
    if hR : R.Nonempty then L.sup' hL fun i ↦ R.inf' hR fun j ↦ isoAvg N X Y i j else 1
  else 0

/-- Closed-form clamped min-max isotonic regression estimator on $[0, 1]$ for Dirac pairs
$(\delta_{X_i}, \delta_{Y_i})_{i=1}^N$. -/
def diracIsoLSE (N : ℕ) (X : Fin N → DomainInterval 0 1) (Y : Fin N → ℝ)
    (x : DomainInterval 0 1) : DomainInterval 0 1 :=
  clamp01 (diracIsoLSERaw N X Y x)

/-- Definitional expansion of `diracIsoLSE` in terms of clamped min-max block averages. -/
theorem diracIsoLSE_eq_clamp_minmax (N : ℕ) (X : Fin N → DomainInterval 0 1) (Y : Fin N → ℝ)
    (x : DomainInterval 0 1) :
    (diracIsoLSE N X Y x : ℝ) =
      max 0 (min 1 (if hL : (Finset.univ.filter fun i : Fin N ↦ X i ≤ x).Nonempty then
        if hR : (Finset.univ.filter fun j : Fin N ↦ x ≤ X j).Nonempty then
          (Finset.univ.filter fun i : Fin N ↦ X i ≤ x).sup' hL fun i ↦
            (Finset.univ.filter fun j : Fin N ↦ x ≤ X j).inf' hR fun j ↦
              (∑ k ∈ Finset.univ.filter fun k : Fin N ↦ X i ≤ X k ∧ X k ≤ X j, Y k) /
                ((Finset.univ.filter fun k : Fin N ↦ X i ≤ X k ∧ X k ≤ X j).card : ℝ)
        else 1
      else 0)) := by
  simp only [diracIsoLSE, diracIsoLSERaw, isoAvg, clamp01]

/-- `diracIsoLSE N X Y` is non-decreasing (`Monotone`) on `[0, 1]`. -/
theorem monotone_diracIsoLSE (N : ℕ) (X : Fin N → DomainInterval 0 1) (Y : Fin N → ℝ) :
    Monotone (diracIsoLSE N X Y) := by
  intro x y hxy
  let Lx := Finset.univ.filter fun i : Fin N ↦ X i ≤ x
  let Rx := Finset.univ.filter fun j : Fin N ↦ x ≤ X j
  let Ly := Finset.univ.filter fun i : Fin N ↦ X i ≤ y
  let Ry := Finset.univ.filter fun j : Fin N ↦ y ≤ X j
  have hLx_sub : Lx ⊆ Ly := fun i hi ↦ by
    simp only [Lx, Ly, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.trans hxy
  have hRy_sub : Ry ⊆ Rx := fun j hj ↦ by
    simp only [Rx, Ry, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hxy.trans hj
  by_cases hLx : Lx.Nonempty
  · have hLy : Ly.Nonempty := hLx.mono hLx_sub
    by_cases hRx : Rx.Nonempty
    · by_cases hRy : Ry.Nonempty
      · refine clamp01_mono ?_
        dsimp only [diracIsoLSERaw]
        rw [dite_eq_left_of_eq_true (eq_true hLx), dite_eq_left_of_eq_true (eq_true hRx),
          dite_eq_left_of_eq_true (eq_true hLy), dite_eq_left_of_eq_true (eq_true hRy)]
        exact Finset.sup'_le hLx _ fun i hi ↦ le_trans
          (Finset.le_inf' hRy _ fun j hj ↦ Finset.inf'_le _ (hRy_sub hj))
          (Finset.le_sup' (fun i ↦ Ry.inf' hRy fun j ↦ isoAvg N X Y i j) (hLx_sub hi))
      · rw [← Subtype.coe_le_coe, show diracIsoLSE N X Y y = clamp01 1 from by
          dsimp only [diracIsoLSE, diracIsoLSERaw]
          rw [dite_eq_left_of_eq_true (eq_true hLy), dite_eq_right_of_eq_false (eq_false hRy)],
          clamp01_coe_of_mem ⟨zero_le_one, le_rfl⟩]
        exact (diracIsoLSE N X Y x).2.2
    · have hRy : ¬ Ry.Nonempty := fun h ↦ hRx (h.mono hRy_sub)
      rw [show diracIsoLSE N X Y x = clamp01 1 from by
          dsimp only [diracIsoLSE, diracIsoLSERaw]
          rw [dite_eq_left_of_eq_true (eq_true hLx), dite_eq_right_of_eq_false (eq_false hRx)],
        show diracIsoLSE N X Y y = clamp01 1 from by
          dsimp only [diracIsoLSE, diracIsoLSERaw]
          rw [dite_eq_left_of_eq_true (eq_true hLy), dite_eq_right_of_eq_false (eq_false hRy)]]
  · rw [← Subtype.coe_le_coe, show diracIsoLSE N X Y x = clamp01 0 from by
      dsimp only [diracIsoLSE, diracIsoLSERaw]; rw [dite_eq_right_of_eq_false (eq_false hLx)],
      clamp01_coe_of_mem ⟨le_rfl, zero_le_one⟩]
    exact (diracIsoLSE N X Y y).2.1

/-- `diracIsoLSE N X Y` always belongs to `optimalTransportMapSet 0 1 unitIntervalUniform`. -/
theorem diracIsoLSE_mem_optimalTransportMapSet (N : ℕ) (X : Fin N → DomainInterval 0 1)
    (Y : Fin N → ℝ) :
    diracIsoLSE N X Y ∈ optimalTransportMapSet 0 1 unitIntervalUniform :=
  mem_optimalTransportMapSet_unitIntervalUniform_iff.mpr (monotone_diracIsoLSE N X Y)

/-- Upper witness property for `diracIsoLSE`: if `T₀ x + t < diracIsoLSE N X Y x` for `t > 0`,
then there is an index `i` with `X i ≤ x` such that every `j` with `x ≤ X j` has block average
strictly exceeding `(T₀ x : ℝ) + t`. -/
theorem diracIsoLSE_upper_witness {N : ℕ} {X : Fin N → DomainInterval 0 1} {Y : Fin N → ℝ}
    {T₀ : DomainInterval 0 1 → DomainInterval 0 1} {x : DomainInterval 0 1} {t : ℝ}
    (ht : 0 < t) (hlt : (T₀ x : ℝ) + t < (diracIsoLSE N X Y x : ℝ)) :
    ∃ i : Fin N, X i ≤ x ∧ ∀ j : Fin N, x ≤ X j →
      (T₀ x : ℝ) + t <
        (∑ k ∈ Finset.univ.filter fun k : Fin N ↦ X i ≤ X k ∧ X k ≤ X j, Y k) /
          ((Finset.univ.filter fun k : Fin N ↦ X i ≤ X k ∧ X k ≤ X j).card : ℝ) := by
  have hraw_gt : (T₀ x : ℝ) + t < diracIsoLSERaw N X Y x := by
    rcases le_or_gt (diracIsoLSERaw N X Y x) 0 with hle | hgt
    · exfalso
      have h0 : (diracIsoLSE N X Y x : ℝ) = 0 := by
        simp [diracIsoLSE, clamp01, max_eq_left ((min_le_right 1 _).trans hle)]
      linarith [(T₀ x).2.1]
    · refine hlt.trans_le ?_
      simp only [diracIsoLSE, clamp01]; rw [max_eq_right (le_min zero_le_one hgt.le)]
      exact min_le_right 1 _
  let L := Finset.univ.filter fun i : Fin N ↦ X i ≤ x
  let R := Finset.univ.filter fun j : Fin N ↦ x ≤ X j
  by_cases hL : L.Nonempty
  · by_cases hR : R.Nonempty
    · dsimp only [diracIsoLSERaw] at hraw_gt
      rw [dite_eq_left_of_eq_true (eq_true hL), dite_eq_left_of_eq_true (eq_true hR)] at hraw_gt
      obtain ⟨i, hiL, hi_eq⟩ :=
        Finset.exists_mem_eq_sup' hL (fun i ↦ R.inf' hR fun j ↦ isoAvg N X Y i j)
      rw [hi_eq] at hraw_gt
      exact ⟨i, (Finset.mem_filter.mp hiL).2, fun j hj ↦ hraw_gt.trans_le
        (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))⟩
    · obtain ⟨i, hiL⟩ := hL
      exact ⟨i, (Finset.mem_filter.mp hiL).2, fun j hj ↦
        False.elim (hR ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)⟩
  · exfalso; dsimp only [diracIsoLSERaw] at hraw_gt
    rw [dite_eq_right_of_eq_false (eq_false hL)] at hraw_gt; linarith [(T₀ x).2.1]

/-- Lower witness property for `diracIsoLSE`: if `diracIsoLSE N X Y x < T₀ x - t` for `t > 0`,
then either no sample lies left of `x`, or both sides are nonempty and every `i` with `X i ≤ x`
has some `j` with `x ≤ X j` whose block average is strictly below `(T₀ x : ℝ) - t`. -/
theorem diracIsoLSE_lower_witness {N : ℕ} {X : Fin N → DomainInterval 0 1} {Y : Fin N → ℝ}
    {T₀ : DomainInterval 0 1 → DomainInterval 0 1} {x : DomainInterval 0 1} {t : ℝ}
    (ht : 0 < t) (hlt : (diracIsoLSE N X Y x : ℝ) < (T₀ x : ℝ) - t) :
    (∀ i : Fin N, ¬ X i ≤ x) ∨
      ((∃ i : Fin N, X i ≤ x) ∧ (∃ j : Fin N, x ≤ X j) ∧
        ∀ i : Fin N, X i ≤ x → ∃ j : Fin N, x ≤ X j ∧
          (∑ k ∈ Finset.univ.filter fun k : Fin N ↦ X i ≤ X k ∧ X k ≤ X j, Y k) /
            ((Finset.univ.filter fun k : Fin N ↦ X i ≤ X k ∧ X k ≤ X j).card : ℝ) <
            (T₀ x : ℝ) - t) := by
  have hraw_lt : diracIsoLSERaw N X Y x < (T₀ x : ℝ) - t := by
    rcases le_or_gt 1 (diracIsoLSERaw N X Y x) with hge | hlt'
    · exfalso; have h1 : (diracIsoLSE N X Y x : ℝ) = 1 := by
        simp [diracIsoLSE, clamp01, min_eq_left hge]
      linarith [(T₀ x).2.2]
    · refine lt_of_le_of_lt ?_ hlt
      simp only [diracIsoLSE, clamp01]; rw [min_eq_right hlt'.le]; exact le_max_right 0 _
  let L := Finset.univ.filter fun i : Fin N ↦ X i ≤ x
  let R := Finset.univ.filter fun j : Fin N ↦ x ≤ X j
  by_cases hL : L.Nonempty
  · right
    by_cases hR : R.Nonempty
    · dsimp only [diracIsoLSERaw] at hraw_lt
      rw [dite_eq_left_of_eq_true (eq_true hL), dite_eq_left_of_eq_true (eq_true hR)] at hraw_lt
      refine ⟨by obtain ⟨i, hi⟩ := hL; exact ⟨i, (Finset.mem_filter.mp hi).2⟩,
        by obtain ⟨j, hj⟩ := hR; exact ⟨j, (Finset.mem_filter.mp hj).2⟩, fun i hi ↦ ?_⟩
      have hle_sup := lt_of_le_of_lt (Finset.le_sup' (fun i ↦ R.inf' hR fun j ↦ isoAvg N X Y i j)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)) hraw_lt
      obtain ⟨j, hjR, hj_eq⟩ := Finset.exists_mem_eq_inf' hR (fun j ↦ isoAvg N X Y i j)
      rw [hj_eq] at hle_sup; dsimp only [isoAvg] at hle_sup
      exact ⟨j, (Finset.mem_filter.mp hjR).2, hle_sup⟩
    · exfalso; dsimp only [diracIsoLSERaw] at hraw_lt
      rw [dite_eq_left_of_eq_true (eq_true hL), dite_eq_right_of_eq_false (eq_false hR)] at hraw_lt
      linarith [(T₀ x).2.2]
  · exact Or.inl fun i hi ↦ hL ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

private lemma measurable_finset_inf' {P ι : Type*} [MeasurableSpace P]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → P → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable fun p ↦ s.inf' hs fun i ↦ f i p := by
  classical
  induction s using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert a t _ ih =>
    by_cases ht : t.Nonempty
    · rw [show (fun p ↦ (insert a t).inf' hs fun i ↦ f i p) =
        fun p ↦ min (f a p) (t.inf' ht fun i ↦ f i p) from funext fun _ ↦ Finset.inf'_insert ht _]
      exact (hf a).min (ih ht)
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht; simp [hf a]

private lemma measurable_finset_sup' {P ι : Type*} [MeasurableSpace P]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → P → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable fun p ↦ s.sup' hs fun i ↦ f i p := by
  classical
  induction s using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert a t _ ih =>
    by_cases ht : t.Nonempty
    · rw [show (fun p ↦ (insert a t).sup' hs fun i ↦ f i p) =
        fun p ↦ max (f a p) (t.sup' ht fun i ↦ f i p) from funext fun _ ↦ Finset.sup'_insert ht _]
      exact (hf a).max (ih ht)
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht; simp [hf a]

/-- Joint measurability of `diracIsoLSE` in the sample `(X, Y)` and evaluation point `x`. -/
theorem measurable_diracIsoLSE_prod (N : ℕ) :
    Measurable (fun p : (Fin N → DomainInterval 0 1 × ℝ) × DomainInterval 0 1 ↦
      diracIsoLSE N (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) p.2) := by
  let P := (Fin N → DomainInterval 0 1 × ℝ) × DomainInterval 0 1
  let X_of (p : P) (i : Fin N) : DomainInterval 0 1 := (p.1 i).1
  let Y_of (p : P) (i : Fin N) : ℝ := (p.1 i).2
  have hX : ∀ i : Fin N, Measurable fun p : P ↦ X_of p i := fun i ↦
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
  have hY : ∀ i : Fin N, Measurable fun p : P ↦ Y_of p i := fun i ↦
    measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)
  have havg_meas : ∀ i j : Fin N, Measurable fun p : P ↦ isoAvg N (X_of p) (Y_of p) i j := by
    intro i j
    have hS : ∀ k : Fin N, MeasurableSet {p : P | X_of p i ≤ X_of p k ∧ X_of p k ≤ X_of p j} :=
      fun k ↦ (measurableSet_le (hX i) (hX k)).inter (measurableSet_le (hX k) (hX j))
    have hnum : Measurable fun p : P ↦ ∑ k : Fin N,
        if X_of p i ≤ X_of p k ∧ X_of p k ≤ X_of p j then Y_of p k else 0 :=
      Finset.measurable_sum Finset.univ fun k _ ↦ Measurable.ite (hS k) (hY k) measurable_const
    have hden : Measurable fun p : P ↦ ((Finset.univ.filter fun k : Fin N ↦
        X_of p i ≤ X_of p k ∧ X_of p k ≤ X_of p j).card : ℝ) := by
      have hcard : ∀ p : P, ((Finset.univ.filter fun k : Fin N ↦
          X_of p i ≤ X_of p k ∧ X_of p k ≤ X_of p j).card : ℝ) =
          ∑ k : Fin N, if X_of p i ≤ X_of p k ∧ X_of p k ≤ X_of p j then (1 : ℝ) else 0 :=
        fun p ↦ by
          rw [Finset.card_filter (fun k : Fin N ↦ X_of p i ≤ X_of p k ∧ X_of p k ≤ X_of p j)
            Finset.univ, Nat.cast_sum]
          simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      simp_rw [hcard]
      exact Finset.measurable_sum Finset.univ fun k _ ↦
        Measurable.ite (hS k) measurable_const measurable_const
    rw [show (fun p : P ↦ isoAvg N (X_of p) (Y_of p) i j) = fun p : P ↦
        (∑ k : Fin N, if X_of p i ≤ X_of p k ∧ X_of p k ≤ X_of p j then Y_of p k else 0) /
          ((Finset.univ.filter fun k : Fin N ↦
            X_of p i ≤ X_of p k ∧ X_of p k ≤ X_of p j).card : ℝ) from funext fun p ↦ by
      simp [isoAvg, Finset.sum_filter]]
    exact hnum.div hden
  have hpiece_meas : ∀ (L₀ R₀ : Finset (Fin N)), Measurable fun p : P ↦
      if hL : L₀.Nonempty then
        if hR : R₀.Nonempty then L₀.sup' hL fun i ↦ R₀.inf' hR fun j ↦ isoAvg N (X_of p)
          (Y_of p) i j
        else (1 : ℝ)
      else 0 := fun L₀ R₀ ↦ by
    by_cases hL : L₀.Nonempty
    · by_cases hR : R₀.Nonempty
      · simp only [hL, hR, ↓reduceDIte]
        exact measurable_finset_sup' L₀ hL _ fun i ↦ measurable_finset_inf' R₀ hR _ (havg_meas i)
      · simp [hL, hR]
    · simp [hL]
  have hevent_meas : ∀ (L₀ R₀ : Finset (Fin N)),
      MeasurableSet {p : P | (Finset.univ.filter fun i : Fin N ↦ X_of p i ≤ p.2) = L₀ ∧
        (Finset.univ.filter fun j : Fin N ↦ p.2 ≤ X_of p j) = R₀} := by
    intro L₀ R₀
    have heq : {p : P | (Finset.univ.filter fun i : Fin N ↦ X_of p i ≤ p.2) = L₀ ∧
        (Finset.univ.filter fun j : Fin N ↦ p.2 ≤ X_of p j) = R₀} =
        ((⋂ i ∈ L₀, {p : P | X_of p i ≤ p.2}) ∩ (⋂ i ∈ L₀ᶜ, {p : P | ¬ X_of p i ≤ p.2})) ∩
        ((⋂ j ∈ R₀, {p : P | p.2 ≤ X_of p j}) ∩ (⋂ j ∈ R₀ᶜ, {p : P | ¬ p.2 ≤ X_of p j})) := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl,
        Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hL, hR⟩ ↦ ⟨⟨fun i hi ↦ (hL i).mpr hi, fun i hi h ↦ hi ((hL i).mp h)⟩,
          ⟨fun j hj ↦ (hR j).mpr hj, fun j hj h ↦ hj ((hR j).mp h)⟩⟩,
        fun ⟨⟨hL1, hL2⟩, ⟨hR1, hR2⟩⟩ ↦ ⟨fun i ↦ ⟨fun hi ↦ by_contra fun h ↦ hL2 i h hi, hL1 i⟩,
          fun j ↦ ⟨fun hj ↦ by_contra fun h ↦ hR2 j h hj, hR1 j⟩⟩⟩
    rw [heq]
    exact ((Finset.measurableSet_biInter L₀ fun i _ ↦ measurableSet_le (hX i) measurable_snd).inter
      (Finset.measurableSet_biInter L₀ᶜ fun i _ ↦
        (measurableSet_le (hX i) measurable_snd).compl)).inter
      ((Finset.measurableSet_biInter R₀ fun j _ ↦ measurableSet_le measurable_snd (hX j)).inter
      (Finset.measurableSet_biInter R₀ᶜ fun j _ ↦
        (measurableSet_le measurable_snd (hX j)).compl))
  have hraw_eq : (fun p : P ↦ diracIsoLSERaw N (X_of p) (Y_of p) p.2) =
      fun p : P ↦ ∑ L₀ : Finset (Fin N), ∑ R₀ : Finset (Fin N),
        if (Finset.univ.filter fun i : Fin N ↦ X_of p i ≤ p.2) = L₀ ∧
            (Finset.univ.filter fun j : Fin N ↦ p.2 ≤ X_of p j) = R₀ then
          (if hL : L₀.Nonempty then
            if hR : R₀.Nonempty then L₀.sup' hL fun i ↦ R₀.inf' hR fun j ↦ isoAvg N (X_of p)
              (Y_of p) i j
            else (1 : ℝ)
          else 0)
        else 0 := by
    ext p
    let Lp := Finset.univ.filter fun i : Fin N ↦ X_of p i ≤ p.2
    let Rp := Finset.univ.filter fun j : Fin N ↦ p.2 ≤ X_of p j
    rw [Finset.sum_eq_single Lp _ (by simp)]
    · rw [Finset.sum_eq_single Rp _ (by simp)]
      · dsimp only [diracIsoLSERaw, Lp, Rp]; simp
      · intro R₀ _ hR₀; simp [Lp, Rp, Ne.symm hR₀]
    · intro L₀ _ hL₀; simp [Lp, Ne.symm hL₀]
  have hraw_meas : Measurable fun p : P ↦ diracIsoLSERaw N (X_of p) (Y_of p) p.2 := by
    rw [hraw_eq]
    exact Finset.measurable_sum Finset.univ fun L₀ _ ↦ Finset.measurable_sum Finset.univ fun R₀ _ ↦
      Measurable.ite (hevent_meas L₀ R₀) (hpiece_meas L₀ R₀) measurable_const
  exact ((measurable_const.max (measurable_const.min measurable_id)).subtype_mk).comp hraw_meas

end DiracIsoLSE

/-! ### 4. KKT Block Conditions, Abel Summation, and Least-Squares Optimality -/

section KKTOptimality

private lemma sum_icc_split (f : ℕ → ℝ) {x y z : ℕ} (hxy : x ≤ y) (hyz : y < z) :
    ∑ r ∈ Finset.Icc x z, f r = ∑ r ∈ Finset.Icc x y, f r + ∑ r ∈ Finset.Icc (y + 1) z, f r := by
  have hU : Finset.Icc x z = Finset.Icc x y ∪ Finset.Icc (y + 1) z := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hD : Disjoint (Finset.Icc x y) (Finset.Icc (y + 1) z) := by
    rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hU, Finset.sum_union hD]

private lemma sum_icc_succ_bot (f : ℕ → ℝ) {x z : ℕ} (hxz : x < z) :
    ∑ r ∈ Finset.Icc x z, f r = f x + ∑ r ∈ Finset.Icc (x + 1) z, f r := by
  rw [sum_icc_split f le_rfl hxz, Finset.Icc_self, Finset.sum_singleton]

private lemma abel_sum_suffix_nonneg (a b : ℕ) (hab : a ≤ b) (d w : ℕ → ℝ)
    (hw_mono : ∀ r, a ≤ r → r < b → w r ≤ w (r + 1))
    (hsuf : ∀ k, a ≤ k → k ≤ b → 0 ≤ ∑ r ∈ Finset.Icc k b, d r)
    (hhead : (∑ r ∈ Finset.Icc a b, d r = 0) ∨ 0 ≤ w a) :
    0 ≤ ∑ r ∈ Finset.Icc a b, d r * w r := by
  let R : ℕ → ℝ := fun k ↦ if k ≤ b then ∑ r ∈ Finset.Icc k b, d r else 0
  have h_id : ∀ k, k ≤ b → ∑ r ∈ Finset.Icc k b, d r * w r =
      w k * R k + ∑ r ∈ Finset.Ico k b, (w (r + 1) - w r) * R (r + 1) := by
    intro k hkb; obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hkb
    induction n generalizing k with
    | zero =>
      have hk_eq : k = b := by omega
      subst hk_eq; simp [R]; ring
    | succ n ih =>
      have hk_lt : k < b := by omega
      have h_s2 : ∑ r ∈ Finset.Ico k b, (w (r + 1) - w r) * R (r + 1) =
          (w (k + 1) - w k) * R (k + 1) +
            ∑ r ∈ Finset.Ico (k + 1) b, (w (r + 1) - w r) * R (r + 1) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot hk_lt]
      have hd_eq : d k = R k - R (k + 1) := by
        simp only [R, hkb, show k + 1 ≤ b from hk_lt, ↓reduceIte]
        rw [sum_icc_succ_bot d hk_lt]; ring
      rw [sum_icc_succ_bot (fun r ↦ d r * w r) hk_lt, h_s2, ih (k + 1) hk_lt (by omega), hd_eq]
      ring
  rw [h_id a hab]
  have hR_nn : ∀ k, a ≤ k → k ≤ b → 0 ≤ R k := fun k hak hkb ↦ by
    simpa only [R, hkb, ↓reduceIte] using hsuf k hak hkb
  have h1 : 0 ≤ w a * R a := by
    rcases hhead with h0 | hw0
    · simp [R, hab, h0]
    · exact mul_nonneg hw0 (hR_nn a le_rfl hab)
  refine add_nonneg h1 (Finset.sum_nonneg fun r hr ↦ ?_)
  rw [Finset.mem_Ico] at hr
  exact mul_nonneg (sub_nonneg.mpr (hw_mono r hr.1 hr.2)) (hR_nn (r + 1) (by omega) hr.2)

private lemma abel_sum_prefix_nonneg (a b : ℕ) (hab : a ≤ b) (d w : ℕ → ℝ)
    (hw_mono : ∀ r, a ≤ r → r < b → w r ≤ w (r + 1))
    (hpre : ∀ k, a ≤ k → k ≤ b → ∑ r ∈ Finset.Icc a k, d r ≤ 0) (htail : w b ≤ 0) :
    0 ≤ ∑ r ∈ Finset.Icc a b, d r * w r := by
  let P : ℕ → ℝ := fun k ↦ if a ≤ k then ∑ r ∈ Finset.Icc a k, d r else 0
  have h_id : ∀ k, a ≤ k → ∑ r ∈ Finset.Icc a k, d r * w r =
      w k * P k - ∑ r ∈ Finset.Ico a k, (w (r + 1) - w r) * P r := by
    intro k hak; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hak
    induction n with
    | zero => simp [P, mul_comm]
    | succ n ih =>
      have hak1 : a ≤ a + n := by omega
      have h_s1 : ∑ r ∈ Finset.Icc a (a + (n + 1)), d r * w r =
          (∑ r ∈ Finset.Icc a (a + n), d r * w r) + d (a + n + 1) * w (a + n + 1) := by
        rw [show a + (n + 1) = (a + n) + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
      have h_s2 : ∑ r ∈ Finset.Ico a (a + (n + 1)), (w (r + 1) - w r) * P r =
          (∑ r ∈ Finset.Ico a (a + n), (w (r + 1) - w r) * P r) +
            (w (a + n + 1) - w (a + n)) * P (a + n) := by
        rw [show a + (n + 1) = (a + n) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
      have hd_eq : d (a + n + 1) = P (a + n + 1) - P (a + n) := by
        simp only [P, hak1, show a ≤ a + n + 1 by omega, ↓reduceIte]
        rw [Finset.sum_Icc_succ_top (by omega)]; ring
      rw [h_s1, h_s2, ih hak1, hd_eq]; simp only [show a + (n + 1) = a + n + 1 by omega]; ring
  rw [h_id b hab]
  have hP_np : ∀ k, a ≤ k → k ≤ b → P k ≤ 0 := fun k hak _ ↦ by
    simpa only [P, hak, ↓reduceIte] using hpre k hak ‹_›
  have h1 : 0 ≤ w b * P b := mul_nonneg_of_nonpos_of_nonpos htail (hP_np b hab le_rfl)
  have h2 : ∑ r ∈ Finset.Ico a b, (w (r + 1) - w r) * P r ≤ 0 := Finset.sum_nonpos fun r hr ↦ by
    rw [Finset.mem_Ico] at hr
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hw_mono r hr.1 hr.2))
      (hP_np r hr.1 hr.2.le)
  linarith

private lemma kkt_block_pre_nonpos {m a₀ b₀ : ℕ} (ha₀_le_b₀ : a₀ ≤ b₀) (hb₀_lt : b₀ < m)
    (u v grpSum : ℕ → ℝ) (grpCard : ℕ → ℕ) (huv_le : ∀ r, r < m → u r < 1 → v r ≤ u r)
    (hvu_le : ∀ r, r < m → 0 < u r → u r ≤ v r)
    (hcard_pos : ∀ a b, a ≤ b → b < m → 0 < ∑ r ∈ Finset.Icc a b, grpCard r)
    (hv_upper : ∀ r, r < m → ∃ a ≤ r, ∀ b, r ≤ b → b < m →
      v r ≤ (∑ j ∈ Finset.Icc a b, grpSum j) / ((∑ j ∈ Finset.Icc a b, grpCard j : ℕ) : ℝ))
    (hv_lower : ∀ r, r < m → ∀ a, a ≤ r → ∃ b, r ≤ b ∧ b < m ∧
      (∑ j ∈ Finset.Icc a b, grpSum j) / ((∑ j ∈ Finset.Icc a b, grpCard j : ℕ) : ℝ) ≤ v r)
    {c : ℝ} (hc_pos : 0 < c) (hc_le1 : c ≤ 1)
    (hu_a₀ : u a₀ = c) (hu_pred : 0 < a₀ → u (a₀ - 1) < c) :
    ∀ k, a₀ ≤ k → k ≤ b₀ → ∑ r ∈ Finset.Icc a₀ k, (c * (grpCard r : ℝ) - grpSum r) ≤ 0 := by
  intro k hak hkb
  have ha₀_lt : a₀ < m := lt_of_le_of_lt ha₀_le_b₀ hb₀_lt
  have hk_lt : k < m := lt_of_le_of_lt hkb hb₀_lt
  have hv_ge : c ≤ v a₀ := hu_a₀ ▸ hvu_le a₀ ha₀_lt (hu_a₀.symm ▸ hc_pos)
  obtain ⟨a_star, ha_star_le, ha_star_ub⟩ := hv_upper a₀ ha₀_lt
  have h_le_avg : ∀ a b, a ≤ b → b < m →
      c ≤ (∑ j ∈ Finset.Icc a b, grpSum j) / ((∑ j ∈ Finset.Icc a b, grpCard j : ℕ) : ℝ) →
      ∑ r ∈ Finset.Icc a b, (c * (grpCard r : ℝ) - grpSum r) ≤ 0 := fun a b hab hbm havg ↦ by
    have hden : (0 : ℝ) < ((∑ r ∈ Finset.Icc a b, grpCard r : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (hcard_pos a b hab hbm)
    rw [le_div_iff₀ hden, Nat.cast_sum] at havg
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_nonpos]; exact havg
  have h_a_star_le : ∀ b, a₀ ≤ b → b < m →
      ∑ r ∈ Finset.Icc a_star b, (c * (grpCard r : ℝ) - grpSum r) ≤ 0 := fun b hab hbm ↦
    h_le_avg a_star b (ha_star_le.trans hab) hbm (hv_ge.trans (ha_star_ub b hab hbm))
  rcases eq_or_lt_of_le ha_star_le with rfl | ha_star_lt
  · exact h_a_star_le k hak hk_lt
  · have ha₀_pos : 0 < a₀ := lt_of_le_of_lt (Nat.zero_le _) ha_star_lt
    have hpred_lt : a₀ - 1 < m := by omega
    have hu_pred_lt : u (a₀ - 1) < c := hu_pred ha₀_pos
    have hv_pred_lt : v (a₀ - 1) < c :=
      (huv_le (a₀ - 1) hpred_lt (lt_of_lt_of_le hu_pred_lt hc_le1)).trans_lt hu_pred_lt
    obtain ⟨b', _, hb'_lt, hb'_avg⟩ := hv_lower (a₀ - 1) hpred_lt a_star (by omega)
    have hb'_eq : b' = a₀ - 1 := by
      by_contra hne
      linarith [hv_ge.trans (ha_star_ub b' (by omega) hb'_lt), hb'_avg.trans_lt hv_pred_lt]
    rw [hb'_eq] at hb'_avg
    have h_strict :
        (0 : ℝ) < ∑ r ∈ Finset.Icc a_star (a₀ - 1), (c * (grpCard r : ℝ) - grpSum r) := by
      have hden : (0 : ℝ) < ((∑ r ∈ Finset.Icc a_star (a₀ - 1), grpCard r : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (hcard_pos a_star (a₀ - 1) (by omega) hpred_lt)
      have hlt := (div_lt_iff₀ hden).mp (hb'_avg.trans_lt hv_pred_lt)
      rw [Nat.cast_sum] at hlt; simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_pos]
      exact hlt
    have hsplit := sum_icc_split (fun r ↦ c * (grpCard r : ℝ) - grpSum r)
      (by omega : a_star ≤ a₀ - 1) (by omega : a₀ - 1 < k)
    rw [show a₀ - 1 + 1 = a₀ by omega] at hsplit; linarith [h_a_star_le k hak hk_lt]

private lemma kkt_block_suf_nonneg {m a₀ b₀ : ℕ} (ha₀_le_b₀ : a₀ ≤ b₀) (hb₀_lt : b₀ < m)
    (u v grpSum : ℕ → ℝ) (grpCard : ℕ → ℕ) (huv_le : ∀ r, r < m → u r < 1 → v r ≤ u r)
    (hvu_le : ∀ r, r < m → 0 < u r → u r ≤ v r)
    (hcard_pos : ∀ a b, a ≤ b → b < m → 0 < ∑ r ∈ Finset.Icc a b, grpCard r)
    (hv_upper : ∀ r, r < m → ∃ a ≤ r, ∀ b, r ≤ b → b < m →
      v r ≤ (∑ j ∈ Finset.Icc a b, grpSum j) / ((∑ j ∈ Finset.Icc a b, grpCard j : ℕ) : ℝ))
    (hv_lower : ∀ r, r < m → ∀ a, a ≤ r → ∃ b, r ≤ b ∧ b < m ∧
      (∑ j ∈ Finset.Icc a b, grpSum j) / ((∑ j ∈ Finset.Icc a b, grpCard j : ℕ) : ℝ) ≤ v r)
    {c : ℝ} (hc_nn : 0 ≤ c) (hc_lt1 : c < 1)
    (hu_on : ∀ r, a₀ ≤ r → r ≤ b₀ → u r = c) (hu_succ : b₀ + 1 < m → c < u (b₀ + 1)) :
    ∀ k, a₀ ≤ k → k ≤ b₀ → 0 ≤ ∑ r ∈ Finset.Icc k b₀, (c * (grpCard r : ℝ) - grpSum r) := by
  have h_avg_le : ∀ a b, a ≤ b → b < m →
      (∑ j ∈ Finset.Icc a b, grpSum j) / ((∑ j ∈ Finset.Icc a b, grpCard j : ℕ) : ℝ) ≤ c →
      0 ≤ ∑ r ∈ Finset.Icc a b, (c * (grpCard r : ℝ) - grpSum r) := fun a b hab hbm havg ↦ by
    have hden : (0 : ℝ) < ((∑ r ∈ Finset.Icc a b, grpCard r : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (hcard_pos a b hab hbm)
    rw [div_le_iff₀ hden, Nat.cast_sum] at havg
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_nonneg]; exact havg
  have hstep : ∀ k, a₀ ≤ k → k ≤ b₀ → ∃ b, k ≤ b ∧ b ≤ b₀ ∧
      0 ≤ ∑ r ∈ Finset.Icc k b, (c * (grpCard r : ℝ) - grpSum r) := by
    intro k hak hkb; have hk_lt : k < m := lt_of_le_of_lt hkb hb₀_lt
    have hvk_le : v k ≤ c := (hu_on k hak hkb) ▸ huv_le k hk_lt ((hu_on k hak hkb).symm ▸ hc_lt1)
    obtain ⟨b_star, hk_b_star, hb_star_lt, hb_star_avg⟩ := hv_lower k hk_lt k le_rfl
    have h_le_c := h_avg_le k b_star hk_b_star hb_star_lt (hb_star_avg.trans hvk_le)
    rcases le_or_gt b_star b₀ with hle | hlt
    · exact ⟨b_star, hk_b_star, hle, h_le_c⟩
    · have hb1_lt : b₀ + 1 < m := by omega
      have hc_lt_ub1 : c < u (b₀ + 1) := hu_succ hb1_lt
      have hc_lt_vb1 : c < v (b₀ + 1) :=
        hc_lt_ub1.trans_le (hvu_le (b₀ + 1) hb1_lt (lt_of_le_of_lt hc_nn hc_lt_ub1))
      obtain ⟨a_star, ha_star_le, ha_star_ub⟩ := hv_upper (b₀ + 1) hb1_lt
      have ha_b_star := hc_lt_vb1.trans_le (ha_star_ub b_star (by omega) hb_star_lt)
      have h_lt_neg : ∀ a, a ≤ b_star →
          c < (∑ j ∈ Finset.Icc a b_star, grpSum j) /
            ((∑ j ∈ Finset.Icc a b_star, grpCard j : ℕ) : ℝ) →
          ∑ r ∈ Finset.Icc a b_star, (c * (grpCard r : ℝ) - grpSum r) < 0 := fun a hab havg ↦ by
        have hden : (0 : ℝ) < ((∑ r ∈ Finset.Icc a b_star, grpCard r : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (hcard_pos a b_star hab hb_star_lt)
        rw [lt_div_iff₀ hden, Nat.cast_sum] at havg
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_neg]; exact havg
      have htail_neg : ∑ r ∈ Finset.Icc (b₀ + 1) b_star, (c * (grpCard r : ℝ) - grpSum r) < 0 := by
        rcases eq_or_lt_of_le ha_star_le with rfl | ha_lt_b1
        · exact h_lt_neg (b₀ + 1) (by omega) ha_b_star
        · have hvb0_le : v b₀ ≤ c :=
            (hu_on b₀ ha₀_le_b₀ le_rfl) ▸ huv_le b₀ hb₀_lt
              ((hu_on b₀ ha₀_le_b₀ le_rfl).symm ▸ hc_lt1)
          obtain ⟨b', _, hb'_lt, hb'_avg⟩ := hv_lower b₀ hb₀_lt a_star (by omega)
          have hb'_eq : b' = b₀ := by
            by_contra hne
            linarith [hc_lt_vb1.trans_le (ha_star_ub b' (by omega) hb'_lt), hb'_avg.trans hvb0_le]
          rw [hb'_eq] at hb'_avg
          have h_left_nn := h_avg_le a_star b₀ (by omega) hb₀_lt (hb'_avg.trans hvb0_le)
          have h_tot_neg := h_lt_neg a_star (by omega) ha_b_star
          have hsplit := sum_icc_split (fun r ↦ c * (grpCard r : ℝ) - grpSum r)
            (by omega : a_star ≤ b₀) hlt
          linarith
      have hsplit := sum_icc_split (fun r ↦ c * (grpCard r : ℝ) - grpSum r) hkb hlt
      exact ⟨b₀, hkb, le_rfl, by linarith⟩
  intro k hak hkb; obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hkb
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    obtain ⟨b, hkb', hbb₀, hsum_b⟩ := hstep k hak hkb
    rcases eq_or_lt_of_le hbb₀ with rfl | hb_lt
    · exact hsum_b
    · have ih_tail := ih (b₀ - (b + 1)) (by omega) (b + 1) (by omega) hb_lt (by omega)
      rw [sum_icc_split (fun r ↦ c * (grpCard r : ℝ) - grpSum r) hkb' hb_lt]
      exact add_nonneg hsum_b ih_tail

private lemma diracIsoLSE_inner_nonneg (N : ℕ) (X : Fin N → DomainInterval 0 1) (Y : Fin N → ℝ)
    {T : DomainInterval 0 1 → DomainInterval 0 1} (hT : Monotone T) :
    0 ≤ ∑ i : Fin N, ((diracIsoLSE N X Y (X i) : ℝ) - Y i) *
      ((T (X i) : ℝ) - (diracIsoLSE N X Y (X i) : ℝ)) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | _
  · simp
  let xs : Finset (DomainInterval 0 1) := Finset.univ.image X
  let m : ℕ := xs.card
  let e : Fin m ↪o DomainInterval 0 1 := xs.orderEmbOfFin rfl
  let G : Fin m → Finset (Fin N) := fun r ↦ Finset.univ.filter fun i : Fin N ↦ X i = e r
  have hG_ne : ∀ r : Fin m, (G r).Nonempty := fun r ↦ by
    rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem xs rfl r) with ⟨i, _, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hX_in_e : ∀ i : Fin N, ∃ r : Fin m, X i = e r := fun i ↦ by
    have hmem : X i ∈ (xs : Set (DomainInterval 0 1)) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [← Finset.range_orderEmbOfFin xs rfl] at hmem; rcases hmem with ⟨r, hr⟩; exact ⟨r, hr.symm⟩
  have hG_part : (Finset.univ : Finset (Fin N)) = Finset.univ.biUnion G := by
    ext i; simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
    rcases hX_in_e i with ⟨r, hr⟩; exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hr⟩⟩
  have hG_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) G := by
    intro r₁ _ r₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro i hi₁ hi₂
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hne (e.injective (hi₁.symm.trans hi₂))
  let u : ℕ → ℝ := fun r ↦ if hr : r < m then (diracIsoLSE N X Y (e ⟨r, hr⟩) : ℝ) else 0
  let v : ℕ → ℝ := fun r ↦ if hr : r < m then diracIsoLSERaw N X Y (e ⟨r, hr⟩) else 0
  let t : ℕ → ℝ := fun r ↦ if hr : r < m then (T (e ⟨r, hr⟩) : ℝ) else 0
  let grpSum : ℕ → ℝ := fun r ↦ if hr : r < m then ∑ i ∈ G ⟨r, hr⟩, Y i else 0
  let grpCard : ℕ → ℕ := fun r ↦ if hr : r < m then (G ⟨r, hr⟩).card else 0
  let d : ℕ → ℝ := fun r ↦ u r * (grpCard r : ℝ) - grpSum r
  have hu_mono : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ < m → u r₁ ≤ u r₂ := fun r₁ r₂ h₁₂ h₂ ↦ by
    simp only [u, lt_of_le_of_lt h₁₂ h₂, h₂, ↓reduceDIte]
    exact Subtype.coe_le_coe.mpr (monotone_diracIsoLSE N X Y (e.monotone (Fin.mk_le_mk.mpr h₁₂)))
  have ht_mono : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ < m → t r₁ ≤ t r₂ := fun r₁ r₂ h₁₂ h₂ ↦ by
    simp only [t, lt_of_le_of_lt h₁₂ h₂, h₂, ↓reduceDIte]
    exact Subtype.coe_le_coe.mpr (hT (e.monotone (Fin.mk_le_mk.mpr h₁₂)))
  have hu_mem : ∀ r, r < m → u r ∈ Set.Icc (0 : ℝ) 1 := fun r hr ↦ by
    simp only [u, hr, ↓reduceDIte]; exact (diracIsoLSE N X Y (e ⟨r, hr⟩)).2
  have ht_mem : ∀ r, r < m → t r ∈ Set.Icc (0 : ℝ) 1 := fun r hr ↦ by
    simp only [t, hr, ↓reduceDIte]; exact (T (e ⟨r, hr⟩)).2
  have huv_le : ∀ r, r < m → u r < 1 → v r ≤ u r := fun r hr hu1 ↦ by
    simp only [u, v, hr, ↓reduceDIte, diracIsoLSE, clamp01] at hu1 ⊢
    rcases le_or_gt 1 (diracIsoLSERaw N X Y (e ⟨r, hr⟩)) with hge | hlt
    · exfalso; have : max (0 : ℝ) (min 1 (diracIsoLSERaw N X Y (e ⟨r, hr⟩))) = 1 := by
        simp [min_eq_left hge]
      linarith
    · rw [min_eq_right hlt.le]; exact le_max_right 0 _
  have hvu_le : ∀ r, r < m → 0 < u r → u r ≤ v r := fun r hr hu0 ↦ by
    simp only [u, v, hr, ↓reduceDIte, diracIsoLSE, clamp01] at hu0 ⊢
    rcases le_or_gt (diracIsoLSERaw N X Y (e ⟨r, hr⟩)) 0 with hle | hgt
    · exfalso; have : max (0 : ℝ) (min 1 (diracIsoLSERaw N X Y (e ⟨r, hr⟩))) = 0 :=
        max_eq_left ((min_le_right 1 _).trans hle)
      linarith
    · rw [max_eq_right (le_min zero_le_one hgt.le)]; exact min_le_right 1 _
  have hsum_eq : ∑ i : Fin N, ((diracIsoLSE N X Y (X i) : ℝ) - Y i) *
      ((T (X i) : ℝ) - (diracIsoLSE N X Y (X i) : ℝ)) =
        ∑ r ∈ Finset.range m, d r * (t r - u r) := by
    rw [hG_part, Finset.sum_biUnion (fun r₁ _ r₂ _ h ↦ hG_disj (Finset.mem_univ _)
      (Finset.mem_univ _) h), ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr : r.1 < m := r.2
    have h1 : ∑ i ∈ G r, ((diracIsoLSE N X Y (X i) : ℝ) - Y i) *
        ((T (X i) : ℝ) - (diracIsoLSE N X Y (X i) : ℝ)) =
        (∑ i ∈ G r, (u r.1 - Y i)) * (t r.1 - u r.1) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2]; simp [u, t, hr]
    rw [h1]; congr 1
    simp only [d, grpSum, grpCard, hr, ↓reduceDIte, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul]; ring
  rw [hsum_eq]
  have hS_eq : ∀ (a b : ℕ) (hab : a ≤ b) (hbm : b < m),
      ∀ (i₀ : Fin N), X i₀ = e ⟨a, lt_of_le_of_lt hab hbm⟩ → ∀ (j₀ : Fin N), X j₀ = e ⟨b, hbm⟩ →
      isoAvg N X Y i₀ j₀ =
        (∑ r ∈ Finset.Icc a b, grpSum r) / ((∑ r ∈ Finset.Icc a b, grpCard r : ℕ) : ℝ) := by
    intro a b hab hbm i₀ hi₀ j₀ hj₀
    let S := Finset.univ.filter fun k : Fin N ↦ X i₀ ≤ X k ∧ X k ≤ X j₀
    have hS_part : S = (Finset.Icc a b).biUnion (fun r ↦ if hr : r < m then G ⟨r, hr⟩ else ∅) := by
      ext k; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_Icc]
      constructor
      · rintro ⟨hk1, hk2⟩; rcases hX_in_e k with ⟨r, hr⟩
        refine ⟨r.1, ⟨?_, ?_⟩, ?_⟩
        · rw [hi₀, hr] at hk1; exact e.le_iff_le.mp hk1
        · rw [hj₀, hr] at hk2; exact e.le_iff_le.mp hk2
        · simp [r.2, G, hr]
      · rintro ⟨r, ⟨har, hrb⟩, hkr⟩
        have hr : r < m := lt_of_le_of_lt hrb hbm
        simp only [hr, ↓reduceDIte, G, Finset.mem_filter, Finset.mem_univ, true_and] at hkr
        rw [hi₀, hj₀, hkr]; exact ⟨e.monotone har, e.monotone hrb⟩
    have hS_disj : Set.PairwiseDisjoint (Finset.Icc a b : Set ℕ)
        (fun r ↦ if hr : r < m then G ⟨r, hr⟩ else ∅) := fun r₁ hr₁ r₂ hr₂ hne ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂
      rw [Function.onFun, dite_eq_left_of_eq_true (eq_true (lt_of_le_of_lt hr₁.2 hbm)),
        dite_eq_left_of_eq_true (eq_true (lt_of_le_of_lt hr₂.2 hbm))]
      exact hG_disj (Finset.mem_univ _) (Finset.mem_univ _) (Fin.ne_of_val_ne hne)
    simp only [isoAvg]; change (∑ k ∈ S, Y k) / (S.card : ℝ) = _
    rw [hS_part, Finset.sum_biUnion hS_disj, Finset.card_biUnion hS_disj]; congr 1
    · exact Finset.sum_congr rfl fun r hr ↦ by
        simp [lt_of_le_of_lt (Finset.mem_Icc.mp hr).2 hbm, grpSum]
    · congr 1; exact Finset.sum_congr rfl fun r hr ↦ by
        simp [lt_of_le_of_lt (Finset.mem_Icc.mp hr).2 hbm, grpCard]
  have hcard_pos : ∀ a b, a ≤ b → b < m → 0 < ∑ r ∈ Finset.Icc a b, grpCard r := fun a b hab hbm ↦
    lt_of_lt_of_le (by simp [grpCard, lt_of_le_of_lt hab hbm, Finset.card_pos.mpr (hG_ne _)])
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))
  have hv_upper : ∀ r, r < m → ∃ a ≤ r, ∀ b, r ≤ b → b < m → v r ≤
      (∑ j ∈ Finset.Icc a b, grpSum j) / ((∑ j ∈ Finset.Icc a b, grpCard j : ℕ) : ℝ) := by
    intro r hr; obtain ⟨i₀, hi₀⟩ := hG_ne ⟨r, hr⟩; have hi₀_m := (Finset.mem_filter.mp hi₀).2
    let L := Finset.univ.filter fun i ↦ X i ≤ e ⟨r, hr⟩
    let R := Finset.univ.filter fun j ↦ e ⟨r, hr⟩ ≤ X j
    have hL : L.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_m.le⟩⟩
    have hR : R.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_m.ge⟩⟩
    obtain ⟨i_s, hi_sL, hi_s_eq⟩ := Finset.exists_mem_eq_sup' hL
      (fun i ↦ R.inf' hR fun j ↦ isoAvg N X Y i j)
    rcases hX_in_e i_s with ⟨a', ha'⟩
    have ha_le : a'.1 ≤ r := e.le_iff_le.mp (ha' ▸ (Finset.mem_filter.mp hi_sL).2)
    refine ⟨a'.1, ha_le, fun b hrb hbm ↦ ?_⟩
    obtain ⟨j₀, hj₀⟩ := hG_ne ⟨b, hbm⟩; have hj₀_m := (Finset.mem_filter.mp hj₀).2
    have hle : v r ≤ isoAvg N X Y i_s j₀ := by
      rw [show v r = L.sup' hL fun i ↦ R.inf' hR fun j ↦ isoAvg N X Y i j from by
        simp [v, hr, diracIsoLSERaw, L, R, hL, hR], hi_s_eq]
      exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hj₀_m ▸ e.monotone (Fin.mk_le_mk.mpr hrb)⟩)
    rwa [hS_eq a'.1 b (ha_le.trans hrb) hbm i_s ha' j₀ hj₀_m] at hle
  have hv_lower : ∀ r, r < m → ∀ a, a ≤ r → ∃ b, r ≤ b ∧ b < m ∧
      (∑ j ∈ Finset.Icc a b, grpSum j) / ((∑ j ∈ Finset.Icc a b, grpCard j : ℕ) : ℝ) ≤ v r := by
    intro r hr a har; obtain ⟨i_r, hi_r⟩ := hG_ne ⟨r, hr⟩
    have hi_r_m := (Finset.mem_filter.mp hi_r).2
    let L := Finset.univ.filter fun i ↦ X i ≤ e ⟨r, hr⟩
    let R := Finset.univ.filter fun j ↦ e ⟨r, hr⟩ ≤ X j
    have hL : L.Nonempty := ⟨i_r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_r_m.le⟩⟩
    have hR : R.Nonempty := ⟨i_r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_r_m.ge⟩⟩
    obtain ⟨i_a, hi_a⟩ := hG_ne ⟨a, lt_of_le_of_lt har hr⟩
    have hi_a_m := (Finset.mem_filter.mp hi_a).2
    obtain ⟨j_s, hj_sR, hj_s_eq⟩ := Finset.exists_mem_eq_inf' hR (fun j ↦ isoAvg N X Y i_a j)
    rcases hX_in_e j_s with ⟨b', hb'⟩
    have hrb : r ≤ b'.1 := e.le_iff_le.mp (hb' ▸ (Finset.mem_filter.mp hj_sR).2)
    refine ⟨b'.1, hrb, b'.2, ?_⟩
    have hle : isoAvg N X Y i_a j_s ≤ v r := by
      rw [show v r = L.sup' hL fun i ↦ R.inf' hR fun j ↦ isoAvg N X Y i j from by
        simp [v, hr, diracIsoLSERaw, L, R, hL, hR], ← hj_s_eq]
      exact Finset.le_sup' (fun i ↦ R.inf' hR fun j ↦ isoAvg N X Y i j)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hi_a_m ▸ e.monotone (Fin.mk_le_mk.mpr har)⟩)
    rwa [hS_eq a b'.1 (har.trans hrb) b'.2 i_a hi_a_m j_s hb'] at hle
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.range m).image u) (g := u)
    (fun r hr ↦ Finset.mem_image_of_mem _ hr)]
  refine Finset.sum_nonneg fun c hc ↦ ?_
  let B := (Finset.range m).filter fun r ↦ u r = c
  have hB_ne : B.Nonempty := by
    rcases Finset.mem_image.mp hc with ⟨r, hr, rfl⟩; exact ⟨r, Finset.mem_filter.mpr ⟨hr, rfl⟩⟩
  let a₀ : ℕ := B.min' hB_ne; let b₀ : ℕ := B.max' hB_ne
  have ha₀_mem := B.min'_mem hB_ne; have hb₀_mem := B.max'_mem hB_ne
  have ha₀_lt : a₀ < m := Finset.mem_range.mp (Finset.mem_filter.mp ha₀_mem).1
  have hb₀_lt : b₀ < m := Finset.mem_range.mp (Finset.mem_filter.mp hb₀_mem).1
  have ha₀_le_b₀ : a₀ ≤ b₀ := B.min'_le b₀ hb₀_mem
  have hu_a₀ : u a₀ = c := (Finset.mem_filter.mp ha₀_mem).2
  have hu_b₀ : u b₀ = c := (Finset.mem_filter.mp hb₀_mem).2
  have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := hu_a₀ ▸ hu_mem a₀ ha₀_lt
  have hB_eq : B = Finset.Icc a₀ b₀ := by
    ext r; simp only [B, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    refine ⟨fun ⟨hr, huc⟩ ↦
      ⟨B.min'_le r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, huc⟩),
       B.le_max' r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, huc⟩)⟩,
      fun ⟨har, hrb⟩ ↦ ⟨lt_of_le_of_lt hrb hb₀_lt,
        le_antisymm (hu_b₀ ▸ hu_mono r b₀ hrb hb₀_lt)
          (hu_a₀ ▸ hu_mono a₀ r har (lt_of_le_of_lt hrb hb₀_lt))⟩⟩
  have hu_on : ∀ r, a₀ ≤ r → r ≤ b₀ → u r = c := fun r har hrb ↦
    (Finset.mem_filter.mp (show r ∈ B from hB_eq.symm ▸ Finset.mem_Icc.mpr ⟨har, hrb⟩)).2
  have hd_on : ∀ r, a₀ ≤ r → r ≤ b₀ → d r = c * (grpCard r : ℝ) - grpSum r := fun r har hrb ↦ by
    simp [d, hu_on r har hrb]
  rw [show ∑ r ∈ B, d r * (t r - u r) = ∑ r ∈ Finset.Icc a₀ b₀, d r * (t r - c) by
    rw [hB_eq]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [hu_on r (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2]]
  have hu_pred : 0 < a₀ → u (a₀ - 1) < c := fun _ ↦ lt_of_le_of_ne
    (hu_a₀ ▸ hu_mono (a₀ - 1) a₀ (by omega) ha₀_lt) fun heq ↦ by
      have := B.min'_le (a₀ - 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩)
      omega
  have hu_succ : b₀ + 1 < m → c < u (b₀ + 1) := fun hb1 ↦ lt_of_le_of_ne
    (hu_b₀ ▸ hu_mono b₀ (b₀ + 1) (by omega) hb1) fun heq ↦ by
      have := B.le_max' (b₀ + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb1, heq.symm⟩)
      omega
  have hw_mono : ∀ r, a₀ ≤ r → r < b₀ → t r - c ≤ t (r + 1) - c := fun r _ hr2 ↦
    sub_le_sub_right (ht_mono r (r + 1) (Nat.le_succ r) (lt_of_le_of_lt hr2 hb₀_lt)) c
  have hd_congr : ∀ a b, a₀ ≤ a → a ≤ b → b ≤ b₀ →
      ∑ r ∈ Finset.Icc a b, d r = ∑ r ∈ Finset.Icc a b, (c * (grpCard r : ℝ) - grpSum r) :=
    fun a b ha _ hb ↦ Finset.sum_congr rfl fun r hr ↦
      hd_on r (ha.trans (Finset.mem_Icc.mp hr).1) ((Finset.mem_Icc.mp hr).2.trans hb)
  rcases eq_or_lt_of_le hc_mem.1 with rfl | hc_pos
  · exact abel_sum_suffix_nonneg a₀ b₀ ha₀_le_b₀ d (fun r ↦ t r - 0) hw_mono (fun k hak hkb ↦ by
      rw [hd_congr k b₀ hak hkb le_rfl]; exact kkt_block_suf_nonneg ha₀_le_b₀ hb₀_lt u v grpSum
        grpCard huv_le hvu_le hcard_pos hv_upper hv_lower le_rfl zero_lt_one hu_on hu_succ k hak
        hkb) (Or.inr (by simpa using (ht_mem a₀ ha₀_lt).1))
  · rcases eq_or_lt_of_le hc_mem.2 with rfl | hc_lt1
    · exact abel_sum_prefix_nonneg a₀ b₀ ha₀_le_b₀ d (fun r ↦ t r - 1) hw_mono (fun k hak hkb ↦ by
        rw [hd_congr a₀ k le_rfl hak hkb]; exact kkt_block_pre_nonpos ha₀_le_b₀ hb₀_lt u v grpSum
          grpCard huv_le hvu_le hcard_pos hv_upper hv_lower zero_lt_one le_rfl hu_a₀ hu_pred k hak
          hkb) (by linarith [(ht_mem b₀ hb₀_lt).2])
    · have hsuf : ∀ k, a₀ ≤ k → k ≤ b₀ → 0 ≤ ∑ r ∈ Finset.Icc k b₀, d r := fun k hak hkb ↦ by
        rw [hd_congr k b₀ hak hkb le_rfl]; exact kkt_block_suf_nonneg ha₀_le_b₀ hb₀_lt u v grpSum
          grpCard huv_le hvu_le hcard_pos hv_upper hv_lower hc_pos.le hc_lt1 hu_on hu_succ k hak hkb
      have hpre : ∀ k, a₀ ≤ k → k ≤ b₀ → ∑ r ∈ Finset.Icc a₀ k, d r ≤ 0 := fun k hak hkb ↦ by
        rw [hd_congr a₀ k le_rfl hak hkb]; exact kkt_block_pre_nonpos ha₀_le_b₀ hb₀_lt u v grpSum
          grpCard huv_le hvu_le hcard_pos hv_upper hv_lower hc_pos hc_lt1.le hu_a₀ hu_pred k hak hkb
      exact abel_sum_suffix_nonneg a₀ b₀ ha₀_le_b₀ d (fun r ↦ t r - c) hw_mono hsuf
        (Or.inl (le_antisymm (hpre b₀ ha₀_le_b₀ le_rfl) (hsuf a₀ le_rfl ha₀_le_b₀)))

/-- `diracIsoLSE N X Y` minimizes the classical isotonic least-squares objective
$\sum_{i=1}^N (T(X_i) - Y_i)^2$ over all monotone maps $T : [0, 1] \to [0, 1]$. -/
theorem diracIsoLSE_minimizes_sum_sq (N : ℕ) (X : Fin N → DomainInterval 0 1) (Y : Fin N → ℝ)
    {T : DomainInterval 0 1 → DomainInterval 0 1} (hT : Monotone T) :
    ∑ i : Fin N, ((diracIsoLSE N X Y (X i) : ℝ) - Y i) ^ 2 ≤
      ∑ i : Fin N, ((T (X i) : ℝ) - Y i) ^ 2 := by
  have hinner := diracIsoLSE_inner_nonneg N X Y hT
  have hdiff : ∑ i : Fin N, ((T (X i) : ℝ) - Y i) ^ 2 -
      ∑ i : Fin N, ((diracIsoLSE N X Y (X i) : ℝ) - Y i) ^ 2 =
      ∑ i : Fin N, ((T (X i) : ℝ) - (diracIsoLSE N X Y (X i) : ℝ)) ^ 2 +
        2 * ∑ i : Fin N, ((diracIsoLSE N X Y (X i) : ℝ) - Y i) *
          ((T (X i) : ℝ) - (diracIsoLSE N X Y (X i) : ℝ)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsq_nn : 0 ≤ ∑ i : Fin N, ((T (X i) : ℝ) - (diracIsoLSE N X Y (X i) : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- On Dirac observation pairs $\{(\delta_{X_i}, \delta_{Y_i})\}_{i=1}^N$, `diracIsoLSE N X Y` is
a Fréchet least-squares estimator (`IsFrechetLSEstimator`) for `unitIntervalUniform`. -/
theorem diracIsoLSE_isFrechetLSEstimator (N : ℕ) (X : Fin N → DomainInterval 0 1) (Y : Fin N → ℝ) :
    IsFrechetLSEstimator (Q := unitIntervalUniform)
      (fun i ↦ diracRegressor (X i)) (fun i ↦ diracResponse (Y i)) (diracIsoLSE N X Y) := by
  refine ⟨diracIsoLSE_mem_optimalTransportMapSet N X Y, fun {T} hT ↦ ?_⟩
  rw [frechetLeastSquaresObj_dirac, frechetLeastSquaresObj_dirac]
  exact mul_le_mul_of_nonneg_left (diracIsoLSE_minimizes_sum_sq N X Y hT.1) (by positivity)

end KKTOptimality

/-! ### 5. Dirac Unembedding and Measurable Fréchet Least-Squares Estimator -/

section DiracEstimator

/-- Recover a sample $(X_i, Y_i)_{i=1}^N \in ([0, 1] \times \mathbb{R})^N$ from
$(\mu_i, \nu_i)_{i=1}^N \in (\mathcal{W}_2([0, 1]) \times \mathcal{W}_2(\mathbb{R}))^N$ by
taking the clamped mean of $\mu_i$ and the mean of $\nu_i$. -/
@[expose] def diracUnembedSample (N : ℕ)
    (sample : Fin N → RegressorSpace 0 1 × ResponseSpace) :
    Fin N → DomainInterval 0 1 × ℝ :=
  fun i ↦
    (⟨max 0 (min 1 (∫ u : DomainInterval 0 1, (u : ℝ)
        ∂(((sample i).1 : ProbabilityMeasure (DomainInterval 0 1)) :
          Measure (DomainInterval 0 1)))),
      ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩⟩,
     ∫ y : ℝ, y ∂(((sample i).2 : ProbabilityMeasure ℝ) : Measure ℝ))

private lemma diracUnembedSample_apply (N : ℕ)
    (sample : Fin N → RegressorSpace 0 1 × ResponseSpace) (i : Fin N) :
    diracUnembedSample N sample i =
      (⟨max 0 (min 1 (∫ u : DomainInterval 0 1, (u : ℝ)
          ∂(((sample i).1 : ProbabilityMeasure (DomainInterval 0 1)) :
            Measure (DomainInterval 0 1)))),
        ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩⟩,
       ∫ y : ℝ, y ∂(((sample i).2 : ProbabilityMeasure ℝ) : Measure ℝ)) :=
  rfl

/-- `diracUnembedSample N` is measurable. -/
theorem measurable_diracUnembedSample (N : ℕ) : Measurable (diracUnembedSample N) := by
  have hm1 : Measurable fun μ : RegressorSpace 0 1 ↦ ∫ u : DomainInterval 0 1, (u : ℝ)
      ∂((μ : ProbabilityMeasure (DomainInterval 0 1)) : Measure (DomainInterval 0 1)) := by
    rw [show (fun μ : RegressorSpace 0 1 ↦ ∫ u : DomainInterval 0 1, (u : ℝ)
        ∂((μ : ProbabilityMeasure (DomainInterval 0 1)) : Measure (DomainInterval 0 1))) =
      fun μ : RegressorSpace 0 1 ↦ (∫⁻ u : DomainInterval 0 1, ENNReal.ofReal (u : ℝ)
        ∂((μ : ProbabilityMeasure (DomainInterval 0 1)) :
          Measure (DomainInterval 0 1))).toReal from funext fun _ ↦
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun u ↦ u.2.1)
        continuous_subtype_val.measurable.aestronglyMeasurable]
    exact ((Measure.measurable_lintegral continuous_subtype_val.measurable.ennreal_ofReal).comp
      (measurable_subtype_coe.comp
        TauCeti.WassersteinSpace.measurable_toProbabilityMeasure)).ennreal_toReal
  have h1 : Measurable fun μ : RegressorSpace 0 1 ↦
      (⟨max 0 (min 1 (∫ u : DomainInterval 0 1, (u : ℝ)
          ∂((μ : ProbabilityMeasure (DomainInterval 0 1)) : Measure (DomainInterval 0 1)))),
        ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩⟩ : DomainInterval 0 1) :=
    ((measurable_const.max (measurable_const.min hm1)).subtype_mk)
  have h2 : Measurable fun ν : ResponseSpace ↦
      ∫ y : ℝ, y ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ) := by
    have hm_int : (fun ν : ResponseSpace ↦ ∫ y : ℝ, y ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ)) =
        fun ν : ResponseSpace ↦
          (∫⁻ y : ℝ, ENNReal.ofReal (max y 0) ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ)).toReal -
          (∫⁻ y : ℝ, ENNReal.ofReal (max (-y) 0)
            ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ)).toReal := by
      ext ν; let m : Measure ℝ := ((ν : ProbabilityMeasure ℝ) : Measure ℝ)
      have hint_id : Integrable (fun y : ℝ ↦ y) m :=
        (TauCeti.HasFiniteMoment.memLp_id (TauCeti.WassersteinSpace.hasFiniteMoment ν)).integrable
          one_le_two
      have hint_part : ∀ c : ℝ, Integrable (fun y : ℝ ↦ max (c * y) 0) m := fun c ↦
        (hint_id.const_mul c).mono ((measurable_const.mul measurable_id).max
          measurable_const).aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ by
            rw [Real.norm_of_nonneg (le_max_right _ 0), Real.norm_eq_abs]
            exact max_le (le_abs_self _) (abs_nonneg _))
      have hint_pos : Integrable (fun y : ℝ ↦ max y 0) m := by
        simpa using hint_part 1
      have hint_neg : Integrable (fun y : ℝ ↦ max (-y) 0) m := by
        simpa using hint_part (-1)
      rw [show (fun y : ℝ ↦ y) = fun y : ℝ ↦ max y 0 - max (-y) 0 from funext fun y ↦ by
        rcases le_total y 0 with h | h
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring,
        integral_sub hint_pos hint_neg,
        integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y ↦ le_max_right y 0)
          (measurable_id.max measurable_const).aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y ↦ le_max_right (-y) 0)
          (measurable_id.neg.max measurable_const).aestronglyMeasurable]
    rw [hm_int]
    have hm_coe : Measurable fun ν : ResponseSpace ↦ ((ν : ProbabilityMeasure ℝ) : Measure ℝ) :=
      measurable_subtype_coe.comp TauCeti.WassersteinSpace.measurable_toProbabilityMeasure
    exact ((Measure.measurable_lintegral
        (measurable_id.max measurable_const).ennreal_ofReal).comp hm_coe).ennreal_toReal.sub
      ((Measure.measurable_lintegral
        (measurable_id.neg.max measurable_const).ennreal_ofReal).comp hm_coe).ennreal_toReal
  exact measurable_pi_iff.mpr fun i ↦ (h1.comp (measurable_fst.comp (measurable_pi_apply i))).prodMk
    (h2.comp (measurable_snd.comp (measurable_pi_apply i)))

private lemma diracSampleEmbed_apply (N : ℕ) (s : Fin N → DomainInterval 0 1 × ℝ) (i : Fin N) :
    diracSampleEmbed N s i = (diracRegressor (s i).1, diracResponse (s i).2) :=
  rfl

private lemma gaussianDiracOTLaw_regressorLaw (N : ℕ) :
    (gaussianDiracOTLaw N).regressorLaw = diracUniformRegressorLaw :=
  rfl

private lemma gaussianDiracOTLaw_sampleLaw (N : ℕ)
    (T₀ : optimalTransportMapSet 0 1 (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw)) :
    (gaussianDiracOTLaw N).sampleLaw T₀ =
      (isotonicSampleLaw N 1 T₀.1 (measurable_of_mem_optimalTransportMapSet T₀.2)).map
        (diracSampleEmbed N) :=
  rfl

/-- `diracUnembedSample N` is a left inverse to `diracSampleEmbed N`. -/
@[simp, grind =]
theorem diracUnembedSample_diracSampleEmbed (N : ℕ) (s : Fin N → DomainInterval 0 1 × ℝ) :
    diracUnembedSample N (diracSampleEmbed N s) = s := by
  funext i; apply Prod.ext
  · exact Subtype.ext (by simp only [diracUnembedSample_apply, diracSampleEmbed_apply,
      coe_diracRegressor, integral_dirac, min_eq_right (s i).1.2.2, max_eq_right (s i).1.2.1])
  · simp only [diracUnembedSample_apply, diracSampleEmbed_apply, coe_diracResponse, integral_dirac]

/-- Concrete Fréchet least-squares estimator on
$(\mathcal{W}_2([0, 1]) \times \mathcal{W}_2(\mathbb{R}))^N$: unembeds the sample via
`diracUnembedSample` and evaluates the closed-form isotonic estimator `diracIsoLSE`. -/
@[expose] def diracFrechetLSEstimator (N : ℕ)
    (sample : Fin N → RegressorSpace 0 1 × ResponseSpace) :
    DomainInterval 0 1 → DomainInterval 0 1 :=
  diracIsoLSE N (fun i ↦ (diracUnembedSample N sample i).1)
    (fun i ↦ (diracUnembedSample N sample i).2)

/-- On embedded Dirac samples `diracSampleEmbed N s`, `diracFrechetLSEstimator N` coincides with
`diracIsoLSE N`. -/
@[simp, grind =]
theorem diracFrechetLSEstimator_diracSampleEmbed (N : ℕ) (s : Fin N → DomainInterval 0 1 × ℝ) :
    diracFrechetLSEstimator N (diracSampleEmbed N s) =
      diracIsoLSE N (fun i ↦ (s i).1) (fun i ↦ (s i).2) := by
  dsimp only [diracFrechetLSEstimator]
  rw [diracUnembedSample_diracSampleEmbed]

/-- For every sample, `diracFrechetLSEstimator N sample` lies in the parameter class
$\mathcal{T}$ of `gaussianDiracOTLaw N`. -/
theorem diracFrechetLSEstimator_mem (N : ℕ)
    (sample : Fin N → RegressorSpace 0 1 × ResponseSpace) :
    diracFrechetLSEstimator N sample ∈
      optimalTransportMapSet 0 1 (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw) := by
  rw [gaussianDiracOTLaw_regressorLaw, avgRegressorMeasure_diracUniformRegressorLaw]
  exact diracIsoLSE_mem_optimalTransportMapSet _ _ _

/-- For every evaluation point $x \in [0, 1]$, `sample ↦ diracFrechetLSEstimator N sample x` is
measurable. -/
theorem diracFrechetLSEstimator_measurable (N : ℕ) (x : DomainInterval 0 1) :
    Measurable fun sample ↦ diracFrechetLSEstimator N sample x := by
  have h_eq : (fun sample ↦ diracFrechetLSEstimator N sample x) =
      (fun p : (Fin N → DomainInterval 0 1 × ℝ) × DomainInterval 0 1 ↦
        diracIsoLSE N (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) p.2) ∘
        fun sample ↦ (diracUnembedSample N sample, x) := rfl
  rw [h_eq]
  exact (measurable_diracIsoLSE_prod N).comp
    ((measurable_diracUnembedSample N).prodMk measurable_const)

private lemma measurable_integral_sq_sub_arbitrary {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (Q : Measure α) [IsProbabilityMeasure Q] (F : Ω → α → ℝ)
    (hF_meas : Measurable (Function.uncurry F)) (hF_bdd : ∀ ω x, |F ω x| ≤ 1)
    (g : α → ℝ) (hg_bdd : ∀ x, |g x| ≤ 1) :
    Measurable fun ω ↦ ∫ x, (F ω x - g x) ^ 2 ∂Q := by
  classical
  let 𝒮 : Set (Set α) := {E : Set α | MeasurableSet E ∧ AEStronglyMeasurable g (Q.restrict E)}
  let supQ : ℝ≥0∞ := ⨆ E ∈ 𝒮, Q E
  have hsup_le : supQ ≤ 1 := iSup₂_le fun _ _ ↦ prob_le_one
  have hseq_ex : ∀ n : ℕ, ∃ E ∈ 𝒮, supQ - 1 / ((n : ℝ≥0∞) + 1) ≤ Q E := fun n ↦ by
    rcases eq_zero_or_pos supQ with h0 | hpos
    · exact ⟨∅, ⟨MeasurableSet.empty, by simp⟩, by rw [h0, zero_tsub, measure_empty]⟩
    · have hpos_eps : (0 : ℝ≥0∞) < 1 / ((n : ℝ≥0∞) + 1) :=
        ENNReal.div_pos one_ne_zero (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n,
          ENNReal.one_ne_top⟩)
      obtain ⟨E, hE⟩ := lt_iSup_iff.mp
        (ENNReal.sub_lt_self (lt_of_le_of_lt hsup_le ENNReal.one_lt_top).ne hpos.ne' hpos_eps.ne')
      obtain ⟨hE𝒮, hE_lt⟩ := lt_iSup_iff.mp hE; exact ⟨E, hE𝒮, hE_lt.le⟩
  choose E_seq hE_seq hE_ge using hseq_ex
  let E_good : Set α := ⋃ n, E_seq n
  have hE_good_meas : MeasurableSet E_good := MeasurableSet.iUnion fun n ↦ (hE_seq n).1
  have hE_good_ae : AEStronglyMeasurable g (Q.restrict E_good) :=
    AEStronglyMeasurable.iUnion fun n ↦ (hE_seq n).2
  have hQ_good_eq : Q E_good = supQ := by
    refine le_antisymm (le_iSup₂ (f := fun E (_ : E ∈ 𝒮) ↦ Q E) E_good
      ⟨hE_good_meas, hE_good_ae⟩) ?_
    have ht0 : Tendsto (fun n : ℕ ↦ (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1)) atTop (𝓝 0) := by
      have hR : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
        ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (↑n + 1))
            atTop (𝓝 0))
      refine hR.congr fun n ↦ ?_
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
    have hsub : Tendsto (fun n : ℕ ↦ supQ - 1 / ((n : ℝ≥0∞) + 1)) atTop (𝓝 supQ) := by
      simpa only [tsub_zero] using ENNReal.Tendsto.sub tendsto_const_nhds ht0
        (Or.inr ENNReal.zero_ne_top)
    exact le_of_tendsto_of_tendsto hsub tendsto_const_nhds (Filter.Eventually.of_forall fun n ↦
      (hE_ge n).trans (measure_mono (Set.subset_iUnion E_seq n)))
  let E_bad : Set α := E_goodᶜ
  have hE_bad_meas : MeasurableSet E_bad := hE_good_meas.compl
  have hbad_zero : ∀ B : Set α, B ⊆ E_bad → MeasurableSet B →
      AEStronglyMeasurable g (Q.restrict B) → Q B = 0 := fun B hB_sub hB_meas hB_ae ↦ by
    have hU_mem : E_good ∪ B ∈ 𝒮 :=
      ⟨hE_good_meas.union hB_meas, aestronglyMeasurable_union_iff.mpr ⟨hE_good_ae, hB_ae⟩⟩
    have hle : Q E_good + Q B ≤ Q E_good := by
      rw [← measure_union (disjoint_compl_right.mono_right hB_sub) hB_meas, hQ_good_eq]
      exact le_iSup₂ (f := fun E (_ : E ∈ 𝒮) ↦ Q E) (E_good ∪ B) hU_mem
    exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left (measure_ne_top Q E_good)).mp
      (hle.trans_eq (add_zero _).symm))
  let Ω_good : Set Ω := {ω | AEStronglyMeasurable (fun x ↦ (F ω x - g x) ^ 2) Q}
  by_cases hΩ_ne : Ω_good.Nonempty
  · obtain ⟨ω₀, hω₀⟩ := hΩ_ne
    have ⟨g_good, hg_good_sm, hg_good_ae⟩ := hE_good_ae
    have hΩ_iff : ∀ ω : Ω, ω ∈ Ω_good ↔ F ω =ᵐ[Q.restrict E_bad] F ω₀ := fun ω ↦ by
      have hFω_meas : Measurable (F ω) := hF_meas.comp (measurable_const.prodMk measurable_id)
      have hFω₀_meas : Measurable (F ω₀) := hF_meas.comp (measurable_const.prodMk measurable_id)
      constructor
      · intro hω; let B : Set α := E_bad ∩ (fun x ↦ F ω x - F ω₀ x) ⁻¹' {0}ᶜ
        have hB_meas : MeasurableSet B :=
          hE_bad_meas.inter ((hFω_meas.sub hFω₀_meas) (measurableSet_singleton 0).compl)
        have h1 : AEStronglyMeasurable (fun x ↦ (F ω x - g x) ^ 2) (Q.restrict B) :=
          hω.mono_measure Measure.restrict_le_self
        have h2 : AEStronglyMeasurable (fun x ↦ (F ω₀ x - g x) ^ 2) (Q.restrict B) :=
          hω₀.mono_measure Measure.restrict_le_self
        have hB_ae : AEStronglyMeasurable g (Q.restrict B) :=
          ⟨fun x ↦ ((F ω x + F ω₀ x) - (h1.mk _ x - h2.mk _ x) / (F ω x - F ω₀ x)) / 2,
           (((hFω_meas.add hFω₀_meas).sub ((h1.stronglyMeasurable_mk.measurable.sub
             h2.stronglyMeasurable_mk.measurable).div (hFω_meas.sub hFω₀_meas))).div_const
               2).stronglyMeasurable,
           by
             filter_upwards [ae_restrict_mem hB_meas, h1.ae_eq_mk, h2.ae_eq_mk] with
               x hxB hx1 hx2
             rw [← hx1, ← hx2]; have hne : F ω x - F ω₀ x ≠ 0 := hxB.2; field_simp [hne]; ring⟩
        change ∀ᵐ x ∂(Q.restrict E_bad), F ω x = F ω₀ x
        rw [ae_iff, Measure.restrict_apply₀' hE_bad_meas.nullMeasurableSet, Set.inter_comm]
        have hz := hbad_zero B Set.inter_subset_left hB_meas hB_ae
        convert hz using 2; ext x; simp [B, sub_eq_zero]
      · intro hae
        have h_good : AEStronglyMeasurable (fun x ↦ (F ω x - g x) ^ 2) (Q.restrict E_good) :=
          (hFω_meas.aestronglyMeasurable.sub hE_good_ae).pow 2
        have h_bad : AEStronglyMeasurable (fun x ↦ (F ω x - g x) ^ 2) (Q.restrict E_bad) :=
          (hω₀.mono_measure Measure.restrict_le_self).congr
            (by filter_upwards [hae] with x hx; rw [hx])
        change AEStronglyMeasurable (fun x ↦ (F ω x - g x) ^ 2) Q
        rw [← Measure.restrict_add_restrict_compl (μ := Q) hE_good_meas]
        exact h_good.add_measure h_bad
    have hΩ_meas : MeasurableSet Ω_good := by
      have h_eq : Ω_good = {ω | ∫ x in E_bad, |F ω x - F ω₀ x| ∂Q = 0} := by
        ext ω
        change ω ∈ Ω_good ↔ ∫ x in E_bad, |F ω x - F ω₀ x| ∂Q = 0
        rw [hΩ_iff ω]
        have hint : Integrable (fun x ↦ |F ω x - F ω₀ x|) (Q.restrict E_bad) := Integrable.mono'
          (integrable_const (2 : ℝ)) (continuous_abs.measurable.comp
            ((hF_meas.comp (measurable_const.prodMk measurable_id)).sub
              (hF_meas.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
            have := abs_le.mp (hF_bdd ω x); have := abs_le.mp (hF_bdd ω₀ x)
            exact ⟨by linarith, by linarith⟩)
        rw [integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          hint]
        exact eventually_congr (Filter.Eventually.of_forall fun x ↦ by simp [sub_eq_zero])
      rw [h_eq]
      have hsm : StronglyMeasurable fun p : Ω × α ↦ |F p.1 p.2 - F ω₀ p.2| :=
        (continuous_abs.measurable.comp (hF_meas.sub (hF_meas.comp
          ((measurable_const (a := ω₀)).prodMk measurable_snd)))).stronglyMeasurable
      exact (hsm.integral_prod_right' (ν := Q.restrict E_bad)).measurable
        (measurableSet_singleton 0)
    have hsm_good : StronglyMeasurable fun p : Ω × α ↦ (F p.1 p.2 - g_good p.2) ^ 2 :=
      ((hF_meas.sub (hg_good_sm.measurable.comp measurable_snd)).pow_const 2).stronglyMeasurable
    have h_good_meas : Measurable fun ω ↦ ∫ x in E_good, (F ω x - g_good x) ^ 2 ∂Q :=
      (hsm_good.integral_prod_right' (ν := Q.restrict E_good)).measurable
    let C_bad : ℝ := ∫ x in E_bad, (F ω₀ x - g x) ^ 2 ∂Q
    rw [show (fun ω ↦ ∫ x, (F ω x - g x) ^ 2 ∂Q) =
        fun ω ↦ if ω ∈ Ω_good then (∫ x in E_good, (F ω x - g_good x) ^ 2 ∂Q) + C_bad else 0 from
      funext fun ω ↦ by
        by_cases hω : ω ∈ Ω_good
        · simp only [hω, ↓reduceIte]
          have hint : Integrable (fun x ↦ (F ω x - g x) ^ 2) Q := Integrable.mono'
            (integrable_const (4 : ℝ)) hω (Filter.Eventually.of_forall fun x ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              have := abs_le.mp (hF_bdd ω x); have := abs_le.mp (hg_bdd x); nlinarith)
          rw [← integral_add_compl hE_good_meas hint]; congr 1
          · exact integral_congr_ae (by filter_upwards [hg_good_ae] with x hx; rw [hx])
          · exact integral_congr_ae (by filter_upwards [(hΩ_iff ω).mp hω] with x hx; rw [hx])
        · simp only [hω, ↓reduceIte]
          rw [integral_undef]
          exact fun hint ↦ hω hint.aestronglyMeasurable]
    exact Measurable.ite hΩ_meas (h_good_meas.add measurable_const) measurable_const
  · rw [show (fun ω ↦ ∫ x, (F ω x - g x) ^ 2 ∂Q) = 0 from funext fun ω ↦ by
      rw [Pi.zero_apply, integral_undef]; exact fun hint ↦ hΩ_ne ⟨ω, hint.aestronglyMeasurable⟩]
    exact measurable_const

/-- For every target map $T_0 : [0, 1] \to [0, 1]$, the $L^2(Q)$ distance from
`diracFrechetLSEstimator N sample` to $T_0$ is measurable in `sample`. -/
theorem diracFrechetLSEstimator_l2_measurable (N : ℕ)
    (T₀ : DomainInterval 0 1 → DomainInterval 0 1) :
    Measurable fun sample ↦
      l2IntervalDist (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw)
        (diracFrechetLSEstimator N sample) T₀ := by
  rw [gaussianDiracOTLaw_regressorLaw, avgRegressorMeasure_diracUniformRegressorLaw]
  simp_rw [l2IntervalDist_def]
  have hF_meas : Measurable (Function.uncurry fun sample x ↦
      (diracFrechetLSEstimator N sample x : ℝ)) := by
    have h_eq : (Function.uncurry fun sample x ↦ (diracFrechetLSEstimator N sample x : ℝ)) =
        Subtype.val ∘ (fun p : (Fin N → DomainInterval 0 1 × ℝ) × DomainInterval 0 1 ↦
          diracIsoLSE N (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) p.2) ∘
          Prod.map (diracUnembedSample N) id := rfl
    rw [h_eq]
    exact continuous_subtype_val.measurable.comp ((measurable_diracIsoLSE_prod N).comp
      ((measurable_diracUnembedSample N).prodMap measurable_id))
  refine (measurable_integral_sq_sub_arbitrary unitIntervalUniform
    (fun sample x ↦ (diracFrechetLSEstimator N sample x : ℝ)) hF_meas ?_
    (fun x ↦ (T₀ x : ℝ)) ?_).sqrt
  · intro sample x; rw [abs_le]
    exact ⟨by linarith [(diracFrechetLSEstimator N sample x).2.1],
      by linarith [(diracFrechetLSEstimator N sample x).2.2]⟩
  · intro x; rw [abs_le]; exact ⟨by linarith [(T₀ x).2.1], by linarith [(T₀ x).2.2]⟩

/-- On embedded Dirac samples `diracSampleEmbed N s`, `diracFrechetLSEstimator N` is a Fréchet
least-squares estimator (`IsFrechetLSEstimator`). -/
theorem diracFrechetLSEstimator_isFrechetLSEstimator_dirac (N : ℕ)
    (s : Fin N → DomainInterval 0 1 × ℝ) :
    @IsFrechetLSEstimator 0 1 N
      (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw)
      (fun i ↦ (diracSampleEmbed N s i).1) (fun i ↦ (diracSampleEmbed N s i).2)
      (diracFrechetLSEstimator N (diracSampleEmbed N s)) := by
  rw [gaussianDiracOTLaw_regressorLaw, avgRegressorMeasure_diracUniformRegressorLaw,
    diracFrechetLSEstimator_diracSampleEmbed]
  exact diracIsoLSE_isFrechetLSEstimator N (fun i ↦ (s i).1) (fun i ↦ (s i).2)

/-- Under `(gaussianDiracOTLaw N).sampleLaw T₀`, `diracFrechetLSEstimator N sample` is a Fréchet
least-squares estimator almost surely. -/
theorem diracFrechetLSEstimator_ae_isFrechetLSEstimator (N : ℕ)
    (T₀ : optimalTransportMapSet 0 1 (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw)) :
    ∀ᵐ sample ∂((gaussianDiracOTLaw N).sampleLaw T₀),
      @IsFrechetLSEstimator 0 1 N
        (avgRegressorMeasure (gaussianDiracOTLaw N).regressorLaw)
        (fun i ↦ (sample i).1) (fun i ↦ (sample i).2)
        (diracFrechetLSEstimator N sample) := by
  have : BorelSpace (ProbabilityMeasure (DomainInterval 0 1)) :=
    ⟨MeasureTheory.ProbabilityMeasure.measurableSpace_eq_borel _⟩
  have : BorelSpace (ProbabilityMeasure ℝ) :=
    ⟨MeasureTheory.ProbabilityMeasure.measurableSpace_eq_borel _⟩
  let S : Set (Fin N → RegressorSpace 0 1 × ResponseSpace) :=
    {sample | diracSampleEmbed N (diracUnembedSample N sample) = sample}
  have hS_meas : MeasurableSet S := by
    rw [show S = ⋂ i : Fin N,
        ((fun sample : Fin N → RegressorSpace 0 1 × ResponseSpace ↦
          (TauCeti.WassersteinSpace.toProbabilityMeasure
            (diracSampleEmbed N (diracUnembedSample N sample) i).1,
           TauCeti.WassersteinSpace.toProbabilityMeasure (sample i).1)) ⁻¹'
          Set.diagonal (ProbabilityMeasure (DomainInterval 0 1))) ∩
        ((fun sample : Fin N → RegressorSpace 0 1 × ResponseSpace ↦
          (TauCeti.WassersteinSpace.toProbabilityMeasure
            (diracSampleEmbed N (diracUnembedSample N sample) i).2,
           TauCeti.WassersteinSpace.toProbabilityMeasure (sample i).2)) ⁻¹'
          Set.diagonal (ProbabilityMeasure ℝ)) from Set.ext fun sample ↦ by
      simp only [S, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_diagonal_iff, funext_iff, Prod.ext_iff, TauCeti.WassersteinSpace.ext_iff]]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.inter ?_ ?_
    · exact isClosed_diagonal.measurableSet.preimage
        ((TauCeti.WassersteinSpace.measurable_toProbabilityMeasure.comp (measurable_fst.comp
          ((measurable_pi_apply i).comp
            ((measurable_diracSampleEmbed N).comp (measurable_diracUnembedSample N))))).prodMk
          (TauCeti.WassersteinSpace.measurable_toProbabilityMeasure.comp
            (measurable_fst.comp (measurable_pi_apply i))))
    · exact isClosed_diagonal.measurableSet.preimage
        ((TauCeti.WassersteinSpace.measurable_toProbabilityMeasure.comp (measurable_snd.comp
          ((measurable_pi_apply i).comp
            ((measurable_diracSampleEmbed N).comp (measurable_diracUnembedSample N))))).prodMk
          (TauCeti.WassersteinSpace.measurable_toProbabilityMeasure.comp
            (measurable_snd.comp (measurable_pi_apply i))))
  have hS_ae : ∀ᵐ sample ∂((gaussianDiracOTLaw N).sampleLaw T₀), sample ∈ S := by
    rw [ae_iff, gaussianDiracOTLaw_sampleLaw]
    change (Measure.map (diracSampleEmbed N) (isotonicSampleLaw N 1 T₀.1
      (measurable_of_mem_optimalTransportMapSet T₀.2))) Sᶜ = 0
    rw [Measure.map_apply (measurable_diracSampleEmbed N) hS_meas.compl,
      show diracSampleEmbed N ⁻¹' Sᶜ = ∅ from
        Set.ext fun s ↦ by simp [S, diracUnembedSample_diracSampleEmbed],
      measure_empty]
  filter_upwards [hS_ae] with sample hsample
  have hsample' : diracSampleEmbed N (diracUnembedSample N sample) = sample := hsample
  have hfls := diracFrechetLSEstimator_isFrechetLSEstimator_dirac N (diracUnembedSample N sample)
  rw [hsample'] at hfls; exact hfls

end DiracEstimator

end Papers.arxiv_2206_01447
