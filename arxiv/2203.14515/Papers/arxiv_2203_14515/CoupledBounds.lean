module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqian Gong, Benedetto Piccoli, "A
   measure model for the spread of viral infections with mutations", arXiv:2203.14515,
   https://arxiv.org/abs/2203.14515. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_14515.CoupledUniqueness
public import Papers.arxiv_2203_14515.Defs
public import Papers.arxiv_2203_14515.GWassCompactness
public import Papers.arxiv_2203_14515.LatticeApprox

import PaperLib.MeasureTheory.OptimalTransport.UnbalancedTransport
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.OptimalTransport.Coupling

/-!
# Section 3 Uniform Bounds and Discrete Gronwall Stability for Euler-LAS

Formalizes repaired Lemma 3.6 (`lem_bound`) and the accompanying time-equicontinuity and discrete
Gronwall stability estimates for the Euler-LAS approximation scheme (`eulerLASStep`,
`eulerLASInterp`, `eulerLASCurve`) from Xiaoqian Gong and Benedetto Piccoli, *A measure model for
the spread of viral infections with mutations* (`arXiv:2203.14515`).

## Main declarations

- Section 1 (Generalized Wasserstein scaling and velocity pushforward bounds):
  `gWassDist_smul_ofReal`, `gWassDist_smul_ofReal_self_le`, `gWassDist_map_velQuantizer_add_le`.
- Section 2 (Euler-LAS representation, grid invariance, and discrete semigroup shift):
  `eulerLASInterp_snd_eq_map_add`, `eulerLASStep_succ_eq_interp`, `eulerLASInterp_zero_eq`,
  `spaceGridPoint_add_timeStep_smul_velGridPoint`, `eulerLASStep_support_subset_grid`,
  `spaceApprox_eulerLASStep_eq`, `eulerLASStep_add`.
- Section 3 (Repaired Lemma 3.6 uniform bounds):
  `lemma_3_6_eulerLAS_bounds`, `eulerLASCurve_uniform_bounds`.
- Section 4 (Equi-Lipschitz in time and discrete Gronwall stability):
  `eulerLASCurve_lipschitz_time`, `eulerLASCurve_stability`.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2203_14515

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

public section

noncomputable section

/-! ### 1. Generalized Wasserstein Scaling & Velocity Pushforward Bounds -/

private theorem ae_mem_support_sc {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] (μ : Measure X) : ∀ᵐ x ∂μ, x ∈ μ.support :=
  ae_iff.mpr μ.measure_compl_support

private theorem measure_finset_sum_apply {ι X : Type*} [MeasurableSpace X] (s : Finset ι)
    (μ : ι → Measure X) (A : Set X) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem measure_map_finset_sum {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Finset ι) (μ : ι → Measure X) {f : X → Y} (hf : Measurable f) :
    (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f := by
  ext A hA
  rw [Measure.map_apply hf hA, measure_finset_sum_apply, measure_finset_sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (Measure.map_apply hf hA).symm

private theorem isFiniteMeasure_ofReal_smul {X : Type*} [MeasurableSpace X] (c : ℝ)
    (μ : Measure X) [IsFiniteMeasure μ] : IsFiniteMeasure (ENNReal.ofReal c • μ) :=
  ⟨by rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)⟩

private theorem measure_map_mono {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} (h : μ ≤ ν) {f : X → Y} (hf : Measurable f) : μ.map f ≤ ν.map f :=
  Measure.le_iff.mpr fun s hs ↦ by
    rw [Measure.map_apply hf hs, Measure.map_apply hf hs]; exact h (f ⁻¹' s)

private theorem norm_add_smul_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) {τ : ℝ} (hτ : 0 ≤ τ) : ‖x + τ • v‖ ≤ ‖x‖ + τ * ‖v‖ := by
  simpa [norm_smul, Real.norm_of_nonneg hτ] using norm_add_le x (τ • v)

private theorem norm_velQuantizer_sub_le {n N : ℕ} (hN : 1 ≤ N) {v : Euc n}
    (hv : v ∈ Metric.ball 0 (N : ℝ)) : ‖velQuantizer N v - v‖ ≤ Real.sqrt n * velStep N := by
  obtain ⟨j, _, hvj⟩ := mem_iUnion₂.mp (ball_subset_biUnion_velCell hN hv)
  rw [velQuantizer_eq_of_mem hN hvj, norm_sub_rev]; exact norm_sub_velGridPoint_le hN hvj

private theorem support_finset_sum_dirac_subset {ι X : Type*} [TopologicalSpace X] [T1Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (s : Finset ι) (w : ι → ℝ≥0∞) (p : ι → X)
    {A : Set X} (hA : ∀ i ∈ s, w i ≠ 0 → p i ∈ A) :
    (∑ i ∈ s, w i • Measure.dirac (p i)).support ⊆ A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Measure.support_add]
    refine union_subset ?_ (ih fun i hi hw ↦ hA i (Finset.mem_insert_of_mem hi) hw)
    by_cases hw : w a = 0
    · simp [hw]
    · rw [Measure.support_smul_measure _ _ hw]; intro y hy
      have hy' : y = p a := by
        by_contra hne
        exact ((Measure.mem_support_iff_forall y).mp hy _
          (isClosed_singleton.isOpen_compl.mem_nhds hne)).ne'
          (by rw [Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet]; simp)
      exact hy' ▸ hA a (Finset.mem_insert_self a s) hw

/-- Positive real scaling identity for `gWassDist`. -/
theorem gWassDist_smul_ofReal {X : Type*} [MeasurableSpace X] [EDist X]
    {c : ℝ} (hc : 0 ≤ c) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    gWassDist (ENNReal.ofReal c • μ) (ENNReal.ofReal c • ν) = c * gWassDist μ ν := by
  rw [ENNReal.ofReal_eq_coe_nnreal hc]
  exact gWassDist_smul ⟨c, hc⟩ μ ν

/-- Scaling perturbation bound `W^g(c₁ μ, c₂ μ) ≤ |c₁ - c₂| · μ(univ)` for `c₁, c₂ ≥ 0`. -/
theorem gWassDist_smul_ofReal_self_le {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableEq X] {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (μ : Measure X) [IsFiniteMeasure μ] :
    gWassDist (ENNReal.ofReal c₁ • μ) (ENNReal.ofReal c₂ • μ) ≤ |c₁ - c₂| * μ.real univ := by
  have hle : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      gWassDist (ENNReal.ofReal a • μ) (ENNReal.ofReal b • μ) ≤ (b - a) * μ.real univ := by
    intro a b ha hab
    have hsum : ENNReal.ofReal b • μ = ENNReal.ofReal a • μ + ENNReal.ofReal (b - a) • μ := by
      rw [← add_smul, ← ENNReal.ofReal_add ha (sub_nonneg.mpr hab), add_sub_cancel]
    have := isFiniteMeasure_ofReal_smul a μ; have := isFiniteMeasure_ofReal_smul (b - a) μ
    have hadd := gWassDist_add_le (ENNReal.ofReal a • μ) 0
      (ENNReal.ofReal a • μ) (ENNReal.ofReal (b - a) • μ)
    rw [add_zero, ← hsum, gWassDist_self, zero_add, gWassDist_zero_left] at hadd
    simpa [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] using hadd
  rcases le_total c₁ c₂ with h12 | h21
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]; exact hle c₁ c₂ hc₁ h12
  · rw [gWassDist_comm continuous_edist.measurable, abs_of_nonneg (sub_nonneg.mpr h21)]
    exact hle c₂ c₁ hc₂ h21

/-- Pushforward stability of velocity-quantized measures under `Φ(x, v) = x + τ • v`, controlled
by `W^g` of base marginals, an upper bound `B` on `𝒲^g(V₁, V₂)`, and the velocity discretization
step `√n Δ_N^v`. -/
theorem gWassDist_map_velQuantizer_add_le {n N : ℕ} (hN : 1 ≤ N) {τ B : ℝ}
    (hτ : 0 ≤ τ) (hB : 0 ≤ B) {V₁ V₂ : Measure (TangentEuc n)} {μ₁ μ₂ : Measure (Euc n)}
    [IsFiniteMeasure V₁] [IsFiniteMeasure V₂]
    (hV₁_fst : V₁.fst = μ₁) (hV₂_fst : V₂.fst = μ₂)
    (hμ₁_grid : μ₁.support ⊆ spaceGridPoint N '' (spaceGridIndices n N : Set (Fin n → ℤ)))
    (hμ₂_grid : μ₂.support ⊆ spaceGridPoint N '' (spaceGridIndices n N : Set (Fin n → ℤ)))
    (hvel : ∀ p ∈ V₁.support ∪ V₂.support, p.2 ∈ Metric.ball 0 (N : ℝ))
    (hW : velocityGWassOp V₁ V₂ ≤ ENNReal.ofReal B) :
    gWassDist ((velApprox N V₁).map (fun p ↦ p.1 + τ • p.2))
        ((velApprox N V₂).map (fun p ↦ p.1 + τ • p.2)) ≤
      gWassDist μ₁ μ₂ + τ * B +
        τ * (Real.sqrt n * velStep N) * (μ₁.real univ + μ₂.real univ) := by
  have : IsFiniteMeasure μ₁ := hV₁_fst ▸ inferInstance
  have : IsFiniteMeasure μ₂ := hV₂_fst ▸ inferInstance
  let Φ : TangentEuc n → Euc n := fun p ↦ p.1 + τ • p.2
  let q : TangentEuc n → TangentEuc n := fun p ↦ (p.1, velQuantizer N p.2)
  let Φq : TangentEuc n → Euc n := fun p ↦ p.1 + τ • velQuantizer N p.2
  have hΦ : Measurable Φ := measurable_fst.add (measurable_snd.const_smul τ)
  have hq : Measurable q := measurable_fst.prodMk ((measurable_velQuantizer N).comp measurable_snd)
  have hΦq : Measurable Φq := hΦ.comp hq
  have hmap1 : (velApprox N V₁).map Φ = V₁.map Φq := by
    rw [velApprox_eq_map_velQuantizer hN (hV₁_fst.symm ▸ hμ₁_grid)
      fun p hp ↦ Metric.ball_subset_closedBall (hvel p (Or.inl hp)), Measure.map_map hΦ hq]; rfl
  have hmap2 : (velApprox N V₂).map Φ = V₂.map Φq := by
    rw [velApprox_eq_map_velQuantizer hN (hV₂_fst.symm ▸ hμ₂_grid)
      fun p hp ↦ Metric.ball_subset_closedBall (hvel p (Or.inr hp)), Measure.map_map hΦ hq]; rfl
  rw [hmap1, hmap2]
  have : IsFiniteMeasure (V₁.map Φq) := Measure.isFiniteMeasure_map V₁ Φq
  have : IsFiniteMeasure (V₂.map Φq) := Measure.isFiniteMeasure_map V₂ Φq
  have hV₁_u : V₁ univ = μ₁ univ := by rw [← hV₁_fst, Measure.fst_univ]
  have hV₂_u : V₂ univ = μ₂ univ := by rw [← hV₂_fst, Measure.fst_univ]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := ε / (τ + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hlt : velocityGWassOp V₁ V₂ < ENNReal.ofReal (B + δ) := by
    rw [ENNReal.ofReal_add hB hδ.le]
    exact lt_of_le_of_lt hW
      (ENNReal.lt_add_right ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hδ).ne')
  rw [velocityGWassOp_def] at hlt; simp only [iInf_lt_iff] at hlt
  obtain ⟨V₁', V₂', T, h1, h2, hT, hmin, hopt, hT_vel⟩ := hlt
  have : IsFiniteMeasure V₁' := isFiniteMeasure_of_le V₁ h1
  have : IsFiniteMeasure V₂' := isFiniteMeasure_of_le V₂ h2
  have hT_u1 : T univ = V₁' univ := by rw [← hT.fst_eq, Measure.fst_univ]
  have hT_u2 : T univ = V₂' univ := by rw [← hT.snd_eq, Measure.snd_univ]
  let ψ : TangentEuc n × TangentEuc n → Euc n × Euc n := fun r ↦ (Φq r.1, Φq r.2)
  have hψ : Measurable ψ := (hΦq.comp measurable_fst).prodMk (hΦq.comp measurable_snd)
  let π : Measure (Euc n × Euc n) := T.map ψ
  have hπ_sub : IsSubCoupling π (V₁.map Φq) (V₂.map Φq) := isSubCoupling_iff.mpr ⟨by
    rw [Measure.fst, Measure.map_map measurable_fst hψ]
    change T.map (Φq ∘ Prod.fst) ≤ V₁.map Φq
    rw [← Measure.map_map hΦq measurable_fst, ← Measure.fst, hT.fst_eq]
    exact measure_map_mono h1 hΦq, by
    rw [Measure.snd, Measure.map_map measurable_snd hψ]
    change T.map (Φq ∘ Prod.snd) ≤ V₂.map Φq
    rw [← Measure.map_map hΦq measurable_snd, ← Measure.snd, hT.snd_eq]
    exact measure_map_mono h2 hΦq⟩
  have hgw := genWassersteinEDist_le_of_isSubCoupling (a := 1) (b := 1) (p := 1) hπ_sub
  rw [one_mul, one_mul,
    eLpNorm_one_eq_lintegral_eNorm continuous_edist.measurable.aestronglyMeasurable] at hgw
  have hbase_lint : ∫⁻ r, edist r.1.1 r.2.1 ∂T = TauCeti.wassersteinEDist 1 V₁'.fst V₂'.fst := by
    rw [TauCeti.wassersteinEDist_one_eq_transportCost continuous_edist.measurable,
      ← hopt.lintegral_eq, lintegral_map continuous_edist.measurable measurable_projBasePair]
    exact lintegral_congr fun r ↦ by simp [projBasePair_apply]
  have hT_ae1 : ∀ᵐ r ∂T, r.1 ∈ V₁.support := ae_of_ae_map measurable_fst.aemeasurable
    (by rw [← Measure.fst, hT.fst_eq]
        exact (Measure.absolutelyContinuous_of_le h1).ae_le (ae_mem_support_sc V₁))
  have hT_ae2 : ∀ᵐ r ∂T, r.2 ∈ V₂.support := ae_of_ae_map measurable_snd.aemeasurable
    (by rw [← Measure.snd, hT.snd_eq]
        exact (Measure.absolutelyContinuous_of_le h2).ae_le (ae_mem_support_sc V₂))
  let err : ℝ := τ * (Real.sqrt n * velStep N)
  have herr_nn : 0 ≤ err := by dsimp only [err]; rw [velStep_def]; positivity
  have hm1 : Measurable fun r : TangentEuc n × TangentEuc n ↦ edist r.1.1 r.2.1 :=
    continuous_edist.measurable.comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hm2 : Measurable fun r : TangentEuc n × TangentEuc n ↦ edist r.1.2 r.2.2 :=
    continuous_edist.measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hm12 : Measurable fun r : TangentEuc n × TangentEuc n ↦
      edist r.1.1 r.2.1 + ENNReal.ofReal τ * edist r.1.2 r.2.2 := hm1.add (hm2.const_mul _)
  have hlint_π : ∫⁻ z, ‖edist z.1 z.2‖ₑ ∂π ≤
      TauCeti.wassersteinEDist 1 V₁'.fst V₂'.fst +
        ENNReal.ofReal (τ * (B + δ)) + ENNReal.ofReal err * (μ₁ univ + μ₂ univ) := by
    simp_rw [eNorm_eq_self]
    rw [lintegral_map continuous_edist.measurable hψ]
    have hpt : ∀ᵐ r ∂T, edist (Φq r.1) (Φq r.2) ≤
        edist r.1.1 r.2.1 + ENNReal.ofReal τ * edist r.1.2 r.2.2 +
          (ENNReal.ofReal err + ENNReal.ofReal err) := by
      filter_upwards [hT_ae1, hT_ae2] with r hr1 hr2
      have hq1 := norm_velQuantizer_sub_le hN (hvel r.1 (Or.inl hr1))
      have hq2 := norm_velQuantizer_sub_le hN (hvel r.2 (Or.inr hr2))
      have hnorm : ‖Φq r.1 - Φq r.2‖ ≤
          ‖r.1.1 - r.2.1‖ + τ * ‖r.1.2 - r.2.2‖ + (err + err) := by
        have hd : Φq r.1 - Φq r.2 = (r.1.1 - r.2.1) + (τ • (r.1.2 - r.2.2) +
            (τ • (velQuantizer N r.1.2 - r.1.2) - τ • (velQuantizer N r.2.2 - r.2.2))) := by
          dsimp only [Φq]; simp only [smul_sub]; abel
        rw [hd]
        have htri1 := norm_add_le (r.1.1 - r.2.1)
          (τ • (r.1.2 - r.2.2) +
            (τ • (velQuantizer N r.1.2 - r.1.2) - τ • (velQuantizer N r.2.2 - r.2.2)))
        have htri2 := norm_add_le (τ • (r.1.2 - r.2.2))
          (τ • (velQuantizer N r.1.2 - r.1.2) - τ • (velQuantizer N r.2.2 - r.2.2))
        have htri3 := norm_sub_le (τ • (velQuantizer N r.1.2 - r.1.2))
          (τ • (velQuantizer N r.2.2 - r.2.2))
        simp only [norm_smul, Real.norm_of_nonneg hτ] at htri2 htri3
        linarith [mul_le_mul_of_nonneg_left hq1 hτ, mul_le_mul_of_nonneg_left hq2 hτ]
      rw [edist_dist, dist_eq_norm]
      refine (ENNReal.ofReal_le_ofReal hnorm).trans ?_
      rw [ENNReal.ofReal_add (add_nonneg (norm_nonneg _) (mul_nonneg hτ (norm_nonneg _)))
          (add_nonneg herr_nn herr_nn),
        ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg hτ (norm_nonneg _)),
        ENNReal.ofReal_mul hτ, ENNReal.ofReal_add herr_nn herr_nn,
        ← dist_eq_norm r.1.1 r.2.1, ← edist_dist, ← dist_eq_norm r.1.2 r.2.2, ← edist_dist]
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_add_left hm12, lintegral_add_left hm1, lintegral_const_mul _ hm2,
      lintegral_const, hbase_lint]
    have hvel_bd : ENNReal.ofReal τ * ∫⁻ r, edist r.1.2 r.2.2 ∂T ≤
        ENNReal.ofReal (τ * (B + δ)) := by
      rw [ENNReal.ofReal_mul hτ]; exact mul_le_mul_right hT_vel.le _
    have herr_bd : (ENNReal.ofReal err + ENNReal.ofReal err) * T univ ≤
        ENNReal.ofReal err * (μ₁ univ + μ₂ univ) := by
      rw [add_mul, mul_add]
      exact add_le_add (mul_le_mul_right (by rw [hT_u1, ← hV₁_u]; exact h1 univ) _)
        (mul_le_mul_right (by rw [hT_u2, ← hV₂_u]; exact h2 univ) _)
    gcongr
  have hmin_eq := (isGWassMinimizer_iff.mp hmin).2.2.2
  rw [hV₁_fst, hV₂_fst] at hmin_eq
  have htotal : genWassersteinEDist 1 1 1 (V₁.map Φq) (V₂.map Φq) ≤
      genWassersteinEDist 1 1 1 μ₁ μ₂ + ENNReal.ofReal (τ * (B + δ)) +
        ENNReal.ofReal err * (μ₁ univ + μ₂ univ) := by
    have h1u : (V₁.map Φq) univ - π univ = μ₁ univ - V₁'.fst univ := by
      rw [Measure.map_apply hΦq MeasurableSet.univ, Measure.map_apply hψ MeasurableSet.univ,
        preimage_univ, preimage_univ, hV₁_u, hT_u1, Measure.fst_univ]
    have h2u : (V₂.map Φq) univ - π univ = μ₂ univ - V₂'.fst univ := by
      rw [Measure.map_apply hΦq MeasurableSet.univ, Measure.map_apply hψ MeasurableSet.univ,
        preimage_univ, preimage_univ, hV₂_u, hT_u2, Measure.fst_univ]
    rw [h1u, h2u] at hgw
    calc genWassersteinEDist 1 1 1 (V₁.map Φq) (V₂.map Φq)
        ≤ (μ₁ univ - V₁'.fst univ) + (μ₂ univ - V₂'.fst univ) +
            (TauCeti.wassersteinEDist 1 V₁'.fst V₂'.fst + ENNReal.ofReal (τ * (B + δ)) +
              ENNReal.ofReal err * (μ₁ univ + μ₂ univ)) :=
          hgw.trans (add_le_add le_rfl hlint_π)
      _ = ((μ₁ univ - V₁'.fst univ) + (μ₂ univ - V₂'.fst univ) +
            TauCeti.wassersteinEDist 1 V₁'.fst V₂'.fst) +
            ENNReal.ofReal (τ * (B + δ)) + ENNReal.ofReal err * (μ₁ univ + μ₂ univ) := by ring
      _ = _ := by rw [hmin_eq]
  have hnn_rhs : 0 ≤ gWassDist μ₁ μ₂ + τ * (B + δ) + err * (μ₁.real univ + μ₂.real univ) :=
    add_nonneg (add_nonneg (gWassDist_nonneg μ₁ μ₂) (mul_nonneg hτ (by linarith)))
      (mul_nonneg herr_nn (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
  have hreal_rhs : genWassersteinEDist 1 1 1 μ₁ μ₂ + ENNReal.ofReal (τ * (B + δ)) +
      ENNReal.ofReal err * (μ₁ univ + μ₂ univ) =
      ENNReal.ofReal (gWassDist μ₁ μ₂ + τ * (B + δ) + err * (μ₁.real univ + μ₂.real univ)) := by
    have h1 : ENNReal.ofReal (gWassDist μ₁ μ₂ + τ * (B + δ)) =
        genWassersteinEDist 1 1 1 μ₁ μ₂ + ENNReal.ofReal (τ * (B + δ)) := by
      rw [ENNReal.ofReal_add (gWassDist_nonneg μ₁ μ₂) (mul_nonneg hτ (by linarith)),
        ofReal_gWassDist μ₁ μ₂]
    have h2 : ENNReal.ofReal (err * (μ₁.real univ + μ₂.real univ)) =
        ENNReal.ofReal err * (μ₁ univ + μ₂ univ) := by
      rw [Measure.real, Measure.real, ENNReal.ofReal_mul herr_nn,
        ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top μ₁ univ),
        ENNReal.ofReal_toReal (measure_ne_top μ₂ univ)]
    rw [← h1, ← h2]
    exact (ENNReal.ofReal_add (add_nonneg (gWassDist_nonneg μ₁ μ₂) (mul_nonneg hτ (by linarith)))
      (mul_nonneg herr_nn (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))).symm
  rw [← ofReal_gWassDist (V₁.map Φq) (V₂.map Φq), hreal_rhs,
    ENNReal.ofReal_le_ofReal_iff hnn_rhs] at htotal
  have hτδ : τ * δ ≤ ε := by
    dsimp only [δ]; rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  dsimp only [err] at htotal; linarith

/-! ### 2. Euler-LAS Representation, Grid Invariance, and Discrete Semigroup Shift -/

/-- Measure representation of `eulerLASInterp` as pushforward of `velApprox` plus scaled
`spaceApprox` of the source term. -/
theorem eulerLASInterp_snd_eq_map_add {m n : ℕ} (N : ℕ)
    (g : Euc m → Measure (Euc n) → Euc m)
    (V : Measure (Euc n) → Measure (TangentEuc n))
    (s : Measure (Euc n) → Euc m → Measure (Euc n))
    (x₀ : Euc m) (μ₀ : Measure (Euc n)) (ℓ : ℕ) (τ : ℝ) :
    (eulerLASInterp N g V s x₀ μ₀ ℓ τ).2 =
      (velApprox N (V (eulerLASStep N g V s x₀ μ₀ ℓ).2)).map (fun p ↦ p.1 + τ • p.2) +
        ENNReal.ofReal τ •
          spaceApprox N (s (eulerLASStep N g V s x₀ μ₀ ℓ).2 (eulerLASStep N g V s x₀ μ₀ ℓ).1) := by
  have hf : Measurable fun p : TangentEuc n ↦ p.1 + τ • p.2 :=
    measurable_fst.add (measurable_snd.const_smul τ)
  rw [eulerLASInterp_def]; dsimp only; congr 1
  rw [velApprox_def, measure_map_finset_sum _ _ hf]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [measure_map_finset_sum _ _ hf]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf]

/-- One step of `eulerLASStep` equals `eulerLASInterp` evaluated at `τ = timeStep N`. -/
theorem eulerLASStep_succ_eq_interp {m n : ℕ} (N : ℕ)
    (g : Euc m → Measure (Euc n) → Euc m)
    (V : Measure (Euc n) → Measure (TangentEuc n))
    (s : Measure (Euc n) → Euc m → Measure (Euc n))
    (x₀ : Euc m) (μ₀ : Measure (Euc n)) (ℓ : ℕ) :
    eulerLASStep N g V s x₀ μ₀ (ℓ + 1) = eulerLASInterp N g V s x₀ μ₀ ℓ (timeStep N) := by
  rw [eulerLASStep_succ, eulerLASInterp_def]

/-- At `τ = 0`, `eulerLASInterp` recovers `eulerLASStep` whenever the measure is supported on
the spatial lattice and all velocities lie in `B(0, N)`. -/
theorem eulerLASInterp_zero_eq {m n N : ℕ} (hN : 1 ≤ N)
    {g : Euc m → Measure (Euc n) → Euc m}
    {V : Measure (Euc n) → Measure (TangentEuc n)}
    {s : Measure (Euc n) → Euc m → Measure (Euc n)}
    (hV : IsPVF V) (x₀ : Euc m) (μ₀ : Measure (Euc n)) (ℓ : ℕ)
    (hcf : IsCompactFiniteMeasure (eulerLASStep N g V s x₀ μ₀ ℓ).2)
    (hgrid : (eulerLASStep N g V s x₀ μ₀ ℓ).2.support ⊆
      spaceGridPoint N '' (spaceGridIndices n N : Set (Fin n → ℤ)))
    (hvel : ∀ p ∈ (V (eulerLASStep N g V s x₀ μ₀ ℓ).2).support, p.2 ∈ Metric.ball 0 (N : ℝ)) :
    eulerLASInterp N g V s x₀ μ₀ ℓ 0 = eulerLASStep N g V s x₀ μ₀ ℓ := by
  have hVf := (isPVF_iff.mp hV _ hcf).2
  apply Prod.ext
  · simp [eulerLASInterp_def]
  · rw [eulerLASInterp_snd_eq_map_add]
    simp only [zero_smul, add_zero, ENNReal.ofReal_zero]
    rw [show (fun p : TangentEuc n ↦ p.1) = Prod.fst from rfl, ← Measure.fst,
      velApprox_fst_eq hN (hVf.symm ▸ hgrid) hvel, hVf]

/-- Lattice closure identity: `x_i + Δ_N v_j = x_{i + j}`. -/
theorem spaceGridPoint_add_timeStep_smul_velGridPoint {n : ℕ} (N : ℕ) (i j : Fin n → ℤ) :
    spaceGridPoint N i + timeStep N • velGridPoint N j = spaceGridPoint N (i + j) := by
  ext r
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, spaceGridPoint_apply,
    velGridPoint_apply, timeStep_def, Pi.add_apply, Int.cast_add]
  ring

/-- Whenever `(eulerLASStep N g V s x₀ μ₀ ℓ).2` is supported in `closedBall 0 N`, its support lies
inside the finite spatial lattice `spaceGridPoint N '' spaceGridIndices n N`. -/
theorem eulerLASStep_support_subset_grid {m n N : ℕ} (hN : 1 ≤ N)
    {g : Euc m → Measure (Euc n) → Euc m}
    {V : Measure (Euc n) → Measure (TangentEuc n)}
    {s : Measure (Euc n) → Euc m → Measure (Euc n)}
    (x₀ : Euc m) (μ₀ : Measure (Euc n)) (ℓ : ℕ)
    (hball : (eulerLASStep N g V s x₀ μ₀ ℓ).2.support ⊆ Metric.closedBall 0 (N : ℝ)) :
    (eulerLASStep N g V s x₀ μ₀ ℓ).2.support ⊆
      spaceGridPoint N '' (spaceGridIndices n N : Set (Fin n → ℤ)) := by
  cases ℓ with
  | zero =>
    rw [eulerLASStep_zero, spaceApprox_def]
    exact support_finset_sum_dirac_subset _ _ _ fun i hi _ ↦ ⟨i, hi, rfl⟩
  | succ k =>
    intro x hx
    have hball_x : ‖x‖ ≤ (N : ℝ) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hball hx
    rw [eulerLASStep_succ] at hx; dsimp only at hx; rw [Measure.support_add] at hx
    rcases hx with hx1 | hx2
    · rw [← Finset.sum_product'] at hx1
      obtain ⟨i, j, rfl⟩ := support_finset_sum_dirac_subset _ _ _
        (A := {y | ∃ i j, y = spaceGridPoint N (i + j)})
        (fun ij _ _ ↦ ⟨ij.1, ij.2, spaceGridPoint_add_timeStep_smul_velGridPoint N ij.1 ij.2⟩) hx1
      refine ⟨i + j, mem_spaceGridIndices_iff.mpr fun r ↦ ?_, rfl⟩
      have hcoord : |((i + j) r : ℝ)| / ((N : ℝ) ^ 2) ≤ (N : ℝ) := by
        simpa [spaceGridPoint_apply] using (PiLp.norm_apply_le (spaceGridPoint N (i + j)) r).trans
          hball_x
      have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
      rw [div_le_iff₀ hN2] at hcoord
      exact ⟨by exact_mod_cast (by nlinarith [neg_le_of_abs_le hcoord] :
            -(N : ℝ) ^ 3 ≤ ((i + j) r : ℝ)),
        by exact_mod_cast (by nlinarith [le_of_abs_le hcoord] :
            ((i + j) r : ℝ) ≤ (N : ℝ) ^ 3)⟩
    · by_cases hc0 : ENNReal.ofReal (timeStep N) = 0
      · simp [hc0] at hx2
      · rw [Measure.support_smul_measure _ _ hc0, spaceApprox_def] at hx2
        exact support_finset_sum_dirac_subset _ _ _
          (A := spaceGridPoint N '' (spaceGridIndices n N : Set (Fin n → ℤ)))
          (fun i hi _ ↦ ⟨i, hi, rfl⟩) hx2

/-- Idempotence of `spaceApprox N` on `(eulerLASStep N g V s x₀ μ₀ ℓ).2` once supported in
`closedBall 0 N`. -/
theorem spaceApprox_eulerLASStep_eq {m n N : ℕ} (hN : 1 ≤ N)
    {g : Euc m → Measure (Euc n) → Euc m}
    {V : Measure (Euc n) → Measure (TangentEuc n)}
    {s : Measure (Euc n) → Euc m → Measure (Euc n)}
    (x₀ : Euc m) (μ₀ : Measure (Euc n)) (ℓ : ℕ)
    (hball : (eulerLASStep N g V s x₀ μ₀ ℓ).2.support ⊆ Metric.closedBall 0 (N : ℝ)) :
    spaceApprox N (eulerLASStep N g V s x₀ μ₀ ℓ).2 = (eulerLASStep N g V s x₀ μ₀ ℓ).2 :=
  spaceApprox_eq_self_of_support_subset_grid hN
    (eulerLASStep_support_subset_grid hN x₀ μ₀ ℓ hball)

/-- Discrete semigroup shift identity for `eulerLASStep` whenever `𝒜_N^x` fixes step `ℓ₁`. -/
theorem eulerLASStep_add {m n : ℕ} (N : ℕ)
    (g : Euc m → Measure (Euc n) → Euc m)
    (V : Measure (Euc n) → Measure (TangentEuc n))
    (s : Measure (Euc n) → Euc m → Measure (Euc n))
    (x₀ : Euc m) (μ₀ : Measure (Euc n)) (ℓ₁ ℓ₂ : ℕ)
    (hgrid : spaceApprox N (eulerLASStep N g V s x₀ μ₀ ℓ₁).2 =
      (eulerLASStep N g V s x₀ μ₀ ℓ₁).2) :
    eulerLASStep N g V s (eulerLASStep N g V s x₀ μ₀ ℓ₁).1
      (eulerLASStep N g V s x₀ μ₀ ℓ₁).2 ℓ₂ =
    eulerLASStep N g V s x₀ μ₀ (ℓ₁ + ℓ₂) := by
  induction ℓ₂ with
  | zero => rw [eulerLASStep_zero, Nat.add_zero, hgrid]
  | succ k ih => rw [eulerLASStep_succ, ih, ← Nat.add_assoc, ← eulerLASStep_succ]

/-! ### 3. Repaired Lemma 3.6 (`lem_bound`): Uniform Bounds for Euler-LAS -/

private theorem spaceApprox_univ_le {n : ℕ} (N : ℕ) (μ : Measure (Euc n)) :
    (spaceApprox N μ) univ ≤ μ univ := by
  rw [spaceApprox_def, measure_finset_sum_apply]
  have hsum : (∑ i ∈ spaceGridIndices n N, (μ (spaceCell N i) • Measure.dirac (spaceGridPoint N i))
      univ) = ∑ i ∈ spaceGridIndices n N, μ (spaceCell N i) :=
    Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hsum, ← measure_biUnion_finset (fun _ _ _ _ hne ↦ disjoint_spaceCell hne)
    (fun _ _ ↦ measurableSet_spaceCell N _)]
  exact measure_mono (subset_univ _)

private theorem velApprox_univ_le {n N : ℕ} (hN : 1 ≤ N) (Vμ : Measure (TangentEuc n)) :
    (velApprox N Vμ) univ ≤ Vμ univ := by
  rw [velApprox_def, measure_finset_sum_apply]
  have hsum : (∑ i ∈ spaceGridIndices n N,
      (∑ j ∈ velGridIndices n N, Vμ ({spaceGridPoint N i} ×ˢ velCell N j) •
        Measure.dirac (spaceGridPoint N i, velGridPoint N j)) univ) =
      ∑ i ∈ spaceGridIndices n N, ∑ j ∈ velGridIndices n N,
        Vμ ({spaceGridPoint N i} ×ˢ velCell N j) :=
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [measure_finset_sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hsum]
  have hinner : ∀ i ∈ spaceGridIndices n N,
      ∑ j ∈ velGridIndices n N, Vμ ({spaceGridPoint N i} ×ˢ velCell N j) =
      Vμ (⋃ j ∈ velGridIndices n N, ({spaceGridPoint N i} ×ˢ velCell N j)) := fun i _ ↦
    (measure_biUnion_finset (f := fun j ↦ {spaceGridPoint N i} ×ˢ velCell N j)
      (fun j₁ _ j₂ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        Set.disjoint_left.mp (disjoint_velCell hne) h1.2 h2.2)
      (fun j _ ↦ (measurableSet_singleton _).prod (measurableSet_velCell N j))).symm
  rw [Finset.sum_congr rfl hinner, ← measure_biUnion_finset
    (f := fun i ↦ ⋃ j ∈ velGridIndices n N, {spaceGridPoint N i} ×ˢ velCell N j)
    (fun i₁ _ i₂ _ hne ↦ Set.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [mem_iUnion, mem_prod, mem_singleton_iff] at h1 h2
      rcases h1 with ⟨_, _, hx1, _⟩; rcases h2 with ⟨_, _, hx2, _⟩
      exact hne (spaceGridPoint_injective hN (hx1.symm.trans hx2)))
    (fun i _ ↦ Finset.measurableSet_biUnion _ fun j _ ↦
      (measurableSet_singleton _).prod (measurableSet_velCell N j))]
  exact measure_mono (subset_univ _)

private theorem isCompactFiniteMeasure_velApprox {n : ℕ} (N : ℕ) {Vμ : Measure (TangentEuc n)}
    [IsFiniteMeasure Vμ] : IsCompactFiniteMeasure (velApprox N Vμ) := by
  rw [velApprox_def]
  exact isCompactFiniteMeasure_finset_sum _ fun _ _ ↦
    isCompactFiniteMeasure_finset_sum _ fun _ _ ↦
      isCompactFiniteMeasure_smul (isCompactFiniteMeasure_dirac _) (measure_ne_top Vμ _)

private theorem one_add_mul_pow_le_exp {a Δ : ℝ} (ha : 0 ≤ a) (hΔ : 0 ≤ Δ) (k : ℕ) :
    (1 + a * Δ) ^ k ≤ Real.exp (a * ((k : ℝ) * Δ)) :=
  calc (1 + a * Δ) ^ k
      ≤ (Real.exp (a * Δ)) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (a * Δ)]) k
    _ = Real.exp (a * ((k : ℝ) * Δ)) := by rw [← Real.exp_nat_mul]; ring_nf

private theorem ode_step_norm_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x v : E} {τ Cg M_tot χ : ℝ} (hτ : 0 ≤ τ) (hCg : 0 ≤ Cg) (hx : ‖x‖ ≤ χ)
    (hv : ‖v‖ ≤ Cg * (1 + ‖x‖ + M_tot)) :
    ‖x + τ • v‖ ≤ (1 + Cg * τ) * (χ + 1 + M_tot) - (1 + M_tot) := by
  have h1 := norm_add_smul_le x v hτ
  have h2 := mul_le_mul_of_nonneg_left hv hτ
  have h3 := mul_le_mul_of_nonneg_left (show ‖x‖ + 1 + M_tot ≤ χ + 1 + M_tot by linarith)
    (by positivity : (0 : ℝ) ≤ 1 + Cg * τ)
  linarith

private theorem eulerLASInterp_step_bounds {m n N : ℕ} (hN : 1 ≤ N)
    {g : Euc m → Measure (Euc n) → Euc m}
    {V : Measure (Euc n) → Measure (TangentEuc n)}
    {s : Measure (Euc n) → Euc m → Measure (Euc n)}
    (hPVF : IsPVF V) {C_V Rbar : ℝ} (hCV_pos : 0 < C_V)
    (hCV : ∀ μ, IsCompactFiniteMeasure μ → ∀ R ≥ (0 : ℝ),
      μ.support ⊆ Metric.closedBall 0 R → ∀ p ∈ (V μ).support, ‖p.2‖ ≤ C_V * (1 + R))
    (hRbar : ∀ μ x, IsCompactFiniteMeasure μ →
      IsCompactFiniteMeasure (s μ x) ∧ (s μ x).support ⊆ Metric.ball 0 Rbar ∧
        (s μ x).real univ ≤ Rbar)
    {x₀ : Euc m} {μ₀ : Measure (Euc n)} {ℓ : ℕ} {ρ τ : ℝ}
    (hρ : 0 < ρ) (hτ : 0 ≤ τ)
    (hRbar_le : Rbar + Real.sqrt n * spaceStep N ≤ ρ)
    (hcf : IsCompactFiniteMeasure (eulerLASStep N g V s x₀ μ₀ ℓ).2)
    (hsupp : (eulerLASStep N g V s x₀ μ₀ ℓ).2.support ⊆ Metric.ball 0 ρ) :
    IsCompactFiniteMeasure (eulerLASInterp N g V s x₀ μ₀ ℓ τ).2 ∧
    (eulerLASInterp N g V s x₀ μ₀ ℓ τ).2.real univ ≤
      (eulerLASStep N g V s x₀ μ₀ ℓ).2.real univ + Rbar * τ ∧
    (eulerLASInterp N g V s x₀ μ₀ ℓ τ).2.support ⊆
      Metric.ball 0 ((1 + (C_V + Real.sqrt n / (N : ℝ)) * τ) * (ρ + 1) - 1) := by
  set p := eulerLASStep N g V s x₀ μ₀ ℓ
  obtain ⟨hVp_cf, hVp_fst⟩ := isPVF_iff.mp hPVF p.2 hcf
  obtain ⟨hsp_cf, hsp_supp, hsp_mass⟩ := hRbar p.2 p.1 hcf
  have := hcf.isFiniteMeasure; have := hVp_cf.isFiniteMeasure; have := hsp_cf.isFiniteMeasure
  have hcf_int : IsCompactFiniteMeasure (eulerLASInterp N g V s x₀ μ₀ ℓ τ).2 := by
    rw [eulerLASInterp_def]; dsimp only
    exact isCompactFiniteMeasure_add
      (isCompactFiniteMeasure_finset_sum _ fun _ _ ↦
        isCompactFiniteMeasure_finset_sum _ fun _ _ ↦
          isCompactFiniteMeasure_smul (isCompactFiniteMeasure_dirac _) (measure_ne_top _ _))
      (isCompactFiniteMeasure_smul isCompactFiniteMeasure_spaceApprox ENNReal.ofReal_ne_top)
  have hmass_int : (eulerLASInterp N g V s x₀ μ₀ ℓ τ).2.real univ ≤ p.2.real univ + Rbar * τ := by
    rw [eulerLASInterp_snd_eq_map_add]
    have hΦ : Measurable fun q : TangentEuc n ↦ q.1 + τ • q.2 :=
      measurable_fst.add (measurable_snd.const_smul τ)
    have h1 : ((velApprox N (V p.2)).map (fun q ↦ q.1 + τ • q.2)) univ ≤ p.2 univ := by
      rw [Measure.map_apply hΦ MeasurableSet.univ, preimage_univ]
      exact (velApprox_univ_le hN (V p.2)).trans
        (le_of_eq ((Measure.fst_univ (ρ := V p.2)).symm.trans (congrArg (· univ) hVp_fst)))
    have h2 : (ENNReal.ofReal τ • spaceApprox N (s p.2 p.1)) univ ≤
        ENNReal.ofReal τ * (s p.2 p.1) univ := by
      rw [smul_apply, smul_eq_mul]; exact mul_le_mul_right (spaceApprox_univ_le N _) _
    have hsum : ((velApprox N (V p.2)).map (fun q ↦ q.1 + τ • q.2) +
        ENNReal.ofReal τ • spaceApprox N (s p.2 p.1)) univ ≤
        p.2 univ + ENNReal.ofReal τ * (s p.2 p.1) univ := by
      rw [add_apply]; exact add_le_add h1 h2
    have hne : p.2 univ + ENNReal.ofReal τ * (s p.2 p.1) univ ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩
    have hto := ENNReal.toReal_mono hne hsum
    rw [ENNReal.toReal_add (measure_ne_top _ _)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hτ] at hto
    simp only [Measure.real] at hsp_mass ⊢
    nlinarith [mul_le_mul_of_nonneg_left hsp_mass hτ]
  have hsupp_int : (eulerLASInterp N g V s x₀ μ₀ ℓ τ).2.support ⊆
      Metric.ball 0 ((1 + (C_V + Real.sqrt n / (N : ℝ)) * τ) * (ρ + 1) - 1) := by
    rw [eulerLASInterp_def]; dsimp only; rw [Measure.support_add]
    refine union_subset ?_ ?_
    · rw [← Finset.sum_product']
      refine support_finset_sum_dirac_subset _ _ _ fun ij _ hne ↦ ?_
      have ⟨⟨x, v⟩, ⟨hx, hv⟩, hp⟩ : (({spaceGridPoint N ij.1} ×ˢ velCell N ij.2) ∩
          (V p.2).support).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        exact hne (measure_mono_null (Set.subset_compl_iff_disjoint_right.mpr
          (Set.disjoint_iff_inter_eq_empty.mpr hemp)) (V p.2).measure_compl_support)
      rw [mem_singleton_iff] at hx
      have hx_norm : ‖x‖ < ρ := by
        simpa [Metric.mem_ball, dist_zero_right] using hsupp (hVp_fst ▸
          Measure.mem_support_map_of_continuousAt measurable_fst.aemeasurable
            continuous_fst.continuousAt hp)
      have hv_b : ‖v‖ ≤ C_V * (1 + ρ) :=
        hCV _ hcf ρ hρ.le (hsupp.trans Metric.ball_subset_closedBall) (x, v) hp
      have hvj_d : ‖velGridPoint N ij.2 - v‖ ≤ Real.sqrt n / (N : ℝ) := by
        rw [norm_sub_rev]
        simpa [velStep_def, div_eq_mul_inv] using norm_sub_velGridPoint_le hN hv
      have hvj_n : ‖velGridPoint N ij.2‖ ≤ (C_V + Real.sqrt n / (N : ℝ)) * (1 + ρ) := by
        have h1 : ‖velGridPoint N ij.2‖ ≤ ‖v‖ + ‖velGridPoint N ij.2 - v‖ := by
          simpa using norm_add_le v (velGridPoint N ij.2 - v)
        have h2 : Real.sqrt n / (N : ℝ) ≤ (Real.sqrt n / (N : ℝ)) * (1 + ρ) := by
          nlinarith [div_nonneg (Real.sqrt_nonneg n) (Nat.cast_nonneg N)]
        linarith
      rw [Metric.mem_ball, dist_zero_right, ← hx]
      calc ‖x + τ • velGridPoint N ij.2‖
          ≤ ‖x‖ + τ * ‖velGridPoint N ij.2‖ := norm_add_smul_le x _ hτ
        _ < ρ + τ * ((C_V + Real.sqrt n / (N : ℝ)) * (1 + ρ)) := by nlinarith
        _ = (1 + (C_V + Real.sqrt n / (N : ℝ)) * τ) * (ρ + 1) - 1 := by ring
    · by_cases hτ0 : ENNReal.ofReal τ = 0
      · simp [hτ0]
      · rw [Measure.support_smul_measure _ _ hτ0]
        refine (spaceApprox_support_subset_ball hN hsp_supp).trans (Metric.ball_subset_ball ?_)
        have hnonneg : 0 ≤ (C_V + Real.sqrt n / (N : ℝ)) * τ * (ρ + 1) := by positivity
        linarith
  exact ⟨hcf_int, hmass_int, hsupp_int⟩

/-- Repaired Lemma 3.6 (`lem_bound`): uniform bounds on compactness, spatial grid support, total
mass, exponential support radius, velocity support, ODE norm, and `W^g(·, 0)` for the Euler-LAS
scheme. -/
theorem lemma_3_6_eulerLAS_bounds {m n : ℕ}
    {g : Euc m → Measure (Euc n) → Euc m}
    {V : Measure (Euc n) → Measure (TangentEuc n)}
    {s : Measure (Euc n) → Euc m → Measure (Euc n)}
    (hA : ODEMDEAssumptions g V s) {Rbar T R M : ℝ}
    (hRbar_pos : 0 < Rbar)
    (hRbar : ∀ μ x, IsCompactFiniteMeasure μ →
      IsCompactFiniteMeasure (s μ x) ∧ (s μ x).support ⊆ Metric.ball 0 Rbar ∧
        (s μ x).real univ ≤ Rbar)
    (hT : 0 < T) (hR : 0 < R) (hM : 0 < M) :
    ∃ C_V > (0 : ℝ), ∃ R_tot > (0 : ℝ), ∃ M_tot > (0 : ℝ), ∃ X_tot > (0 : ℝ), ∃ N₀ : ℕ,
      1 ≤ N₀ ∧ R_tot ≤ (N₀ : ℝ) ∧ C_V * (1 + R_tot) + 1 ≤ (N₀ : ℝ) ∧
      ∀ N ≥ N₀, ∀ x₀ : Euc m, ∀ μ₀ : Measure (Euc n),
        IsCompactFiniteMeasure μ₀ → ‖x₀‖ ≤ M →
        μ₀.support ⊆ Metric.ball 0 R → μ₀.real univ ≤ M →
        ∀ ℓ : ℕ, (ℓ : ℝ) * timeStep N ≤ T → ∀ τ ∈ Icc 0 (timeStep N),
          IsCompactFiniteMeasure (eulerLASStep N g V s x₀ μ₀ ℓ).2 ∧
          IsCompactFiniteMeasure (eulerLASInterp N g V s x₀ μ₀ ℓ τ).2 ∧
          (eulerLASStep N g V s x₀ μ₀ ℓ).2.support ⊆
            spaceGridPoint N '' (spaceGridIndices n N : Set (Fin n → ℤ)) ∧
          (eulerLASInterp N g V s x₀ μ₀ ℓ τ).2.real univ ≤
            M + Rbar * ((ℓ : ℝ) * timeStep N + τ) ∧
          M + Rbar * ((ℓ : ℝ) * timeStep N + τ) ≤ M_tot ∧
          (eulerLASInterp N g V s x₀ μ₀ ℓ τ).2.support ⊆
            Metric.ball 0
              (Real.exp ((C_V + Real.sqrt n / (N : ℝ)) * ((ℓ : ℝ) * timeStep N + τ)) *
                (R + Real.sqrt n / ((N : ℝ) ^ 2) + Rbar + 1) - 1) ∧
          (eulerLASInterp N g V s x₀ μ₀ ℓ τ).2.support ⊆ Metric.ball 0 R_tot ∧
          (∀ p ∈ (V (eulerLASStep N g V s x₀ μ₀ ℓ).2).support, ‖p.2‖ ≤ C_V * (1 + R_tot)) ∧
          ‖(eulerLASInterp N g V s x₀ μ₀ ℓ τ).1‖ ≤ X_tot ∧
          gWassDist (eulerLASInterp N g V s x₀ μ₀ ℓ τ).2 0 ≤ M_tot := by
  obtain ⟨C_V, hCV_pos, hCV⟩ := isSupportSublinear_iff.mp hA.sublinear_V
  obtain ⟨Cg, hCg_pos, hCg⟩ := hA.growth_g
  let M_tot : ℝ := M + Rbar * (T + 1)
  let R_tot : ℝ := Real.exp ((C_V + Real.sqrt n) * (T + 1)) * (R + Real.sqrt n + Rbar + 1)
  let X_tot : ℝ := Real.exp (Cg * (T + 1)) * (M + 1 + M_tot)
  let N₀ : ℕ := max 1 (max (Nat.ceil R_tot) (Nat.ceil (C_V * (1 + R_tot) + 1)))
  have hMtot_pos : 0 < M_tot := by positivity
  have hRtot_pos : 0 < R_tot := by positivity
  have hXtot_pos : 0 < X_tot := by positivity
  have hN₀_1 : 1 ≤ N₀ := le_max_left _ _
  have hRtot_N₀ : R_tot ≤ (N₀ : ℝ) :=
    (Nat.le_ceil R_tot).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
  have hCV_N₀ : C_V * (1 + R_tot) + 1 ≤ (N₀ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨C_V, hCV_pos, R_tot, hRtot_pos, M_tot, hMtot_pos, X_tot, hXtot_pos, N₀,
    hN₀_1, hRtot_N₀, hCV_N₀, fun N hN x₀ μ₀ hμ₀ hx₀ hμ₀_supp hμ₀_mass ℓ hℓ τ hτ ↦ ?_⟩
  have hN1 : 1 ≤ N := hN₀_1.trans hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hΔ_pos : 0 < timeStep N := by rw [timeStep_def]; positivity
  have hΔ_le1 : timeStep N ≤ 1 := by rw [timeStep_def]; exact div_le_one_of_le₀ hN_ge1 (by linarith)
  let CN : ℝ := C_V + Real.sqrt n / (N : ℝ)
  let RN : ℝ := R + Real.sqrt n / ((N : ℝ) ^ 2) + Rbar
  let ρ : ℕ → ℝ := fun k ↦ (1 + CN * timeStep N) ^ k * (RN + 1) - 1
  let χ : ℕ → ℝ := fun k ↦ (1 + Cg * timeStep N) ^ k * (M + 1 + M_tot) - (1 + M_tot)
  have hCN_nn : 0 ≤ CN := by positivity
  have hRN_pos : 0 < RN := by positivity
  have hρ_ge_RN : ∀ k, RN ≤ ρ k := fun k ↦ by
    have h1 : (1 : ℝ) ≤ (1 + CN * timeStep N) ^ k :=
      one_le_pow₀ (by linarith [mul_nonneg hCN_nn hΔ_pos.le])
    dsimp only [ρ]; nlinarith
  have hρ_pos : ∀ k, 0 < ρ k := fun k ↦ hRN_pos.trans_le (hρ_ge_RN k)
  have hRbar_le_ρ : ∀ k, Rbar + Real.sqrt n * spaceStep N ≤ ρ k := fun k ↦
    (by dsimp only [RN]; rw [spaceStep_def]; ring_nf; linarith :
      Rbar + Real.sqrt n * spaceStep N ≤ RN).trans (hρ_ge_RN k)
  have hstep_ind : ∀ k : ℕ, (k : ℝ) * timeStep N ≤ T →
      IsCompactFiniteMeasure (eulerLASStep N g V s x₀ μ₀ k).2 ∧
      (eulerLASStep N g V s x₀ μ₀ k).2.real univ ≤ M + Rbar * ((k : ℝ) * timeStep N) ∧
      (eulerLASStep N g V s x₀ μ₀ k).2.support ⊆ Metric.ball 0 (ρ k) ∧
      ‖(eulerLASStep N g V s x₀ μ₀ k).1‖ ≤ χ k := by
    intro k
    induction k with
    | zero =>
      intro _; have := hμ₀.isFiniteMeasure; rw [eulerLASStep_zero]
      refine ⟨isCompactFiniteMeasure_spaceApprox, ?_, ?_, ?_⟩
      · simpa [Measure.real] using
          (ENNReal.toReal_mono (measure_ne_top μ₀ univ) (spaceApprox_univ_le N μ₀)).trans hμ₀_mass
      · refine (spaceApprox_support_subset_ball hN1 hμ₀_supp).trans (Metric.ball_subset_ball ?_)
        dsimp only [ρ, RN]; rw [spaceStep_def]; ring_nf; linarith
      · dsimp only [χ]; simpa using hx₀
    | succ k ih =>
      intro hk1
      have hk : (k : ℝ) * timeStep N ≤ T :=
        (by push_cast; nlinarith : (k : ℝ) * timeStep N ≤ ((k + 1 : ℕ) : ℝ) * timeStep N).trans hk1
      obtain ⟨hcf_k, hmass_k, hsupp_k, hx_k⟩ := ih hk
      have hst := eulerLASInterp_step_bounds hN1 hA.isPVF hCV_pos hCV hRbar (hρ_pos k) hΔ_pos.le
        (hRbar_le_ρ k) hcf_k hsupp_k
      rw [eulerLASStep_succ_eq_interp]
      refine ⟨hst.1, ?_, ?_, ?_⟩
      · calc (eulerLASInterp N g V s x₀ μ₀ k (timeStep N)).2.real univ
            ≤ (eulerLASStep N g V s x₀ μ₀ k).2.real univ + Rbar * timeStep N := hst.2.1
          _ ≤ M + Rbar * (((k + 1 : ℕ) : ℝ) * timeStep N) := by push_cast; linarith
      · exact hst.2.2.trans (Metric.ball_subset_ball (by dsimp only [ρ, CN]; ring_nf; exact le_rfl))
      · rw [eulerLASInterp_def]; dsimp only
        have hmk : (eulerLASStep N g V s x₀ μ₀ k).2.real univ ≤ M_tot := by
          dsimp only [M_tot]
          linarith only [hmass_k,
            mul_le_mul_of_nonneg_left (show (k : ℝ) * timeStep N ≤ T + 1 by linarith only [hk])
              hRbar_pos.le]
        have hgk : ‖g (eulerLASStep N g V s x₀ μ₀ k).1 (eulerLASStep N g V s x₀ μ₀ k).2‖ ≤
            Cg * (1 + ‖(eulerLASStep N g V s x₀ μ₀ k).1‖ + M_tot) :=
          (hCg (eulerLASStep N g V s x₀ μ₀ k).1 (eulerLASStep N g V s x₀ μ₀ k).2 hcf_k).trans
            (mul_le_mul_of_nonneg_left (by linarith only [hmk]) hCg_pos.le)
        exact (ode_step_norm_le hΔ_pos.le hCg_pos.le hx_k hgk).trans_eq (by dsimp only [χ]; ring)
  obtain ⟨hcf_ℓ, hmass_ℓ, hsupp_ℓ, hx_ℓ⟩ := hstep_ind ℓ hℓ
  have hint := eulerLASInterp_step_bounds hN1 hA.isPVF hCV_pos hCV hRbar (hρ_pos ℓ) hτ.1
    (hRbar_le_ρ ℓ) hcf_ℓ hsupp_ℓ
  have ht_le : (ℓ : ℝ) * timeStep N + τ ≤ T + 1 := by linarith only [hℓ, hτ.2, hΔ_le1]
  have hCN_le : CN ≤ C_V + Real.sqrt n := by
    dsimp only [CN]; linarith only [div_le_self (Real.sqrt_nonneg n) hN_ge1]
  have hRN_le : RN ≤ R + Real.sqrt n + Rbar := by
    dsimp only [RN]
    have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN_ge1
    linarith only [div_le_self (Real.sqrt_nonneg n) hN2]
  have hexp_prod : (1 + CN * τ) * (1 + CN * timeStep N) ^ ℓ ≤
      Real.exp (CN * ((ℓ : ℝ) * timeStep N + τ)) := by
    have h1 : 1 + CN * τ ≤ Real.exp (CN * τ) := by linarith only [Real.add_one_le_exp (CN * τ)]
    calc (1 + CN * τ) * (1 + CN * timeStep N) ^ ℓ
        ≤ Real.exp (CN * τ) * Real.exp (CN * ((ℓ : ℝ) * timeStep N)) :=
          mul_le_mul h1 (one_add_mul_pow_le_exp hCN_nn hΔ_pos.le ℓ)
            (pow_nonneg (add_nonneg zero_le_one (mul_nonneg hCN_nn hΔ_pos.le)) ℓ)
            (Real.exp_pos _).le
      _ = Real.exp (CN * ((ℓ : ℝ) * timeStep N + τ)) := by rw [← Real.exp_add]; ring_nf
  have hexp_bound : (1 + CN * τ) * (ρ ℓ + 1) - 1 ≤
      Real.exp (CN * ((ℓ : ℝ) * timeStep N + τ)) * (RN + 1) - 1 := by
    have hEq : (1 + CN * τ) * (ρ ℓ + 1) - 1 =
        ((1 + CN * τ) * (1 + CN * timeStep N) ^ ℓ) * (RN + 1) - 1 := by dsimp only [ρ]; ring
    rw [hEq]; linarith only [mul_le_mul_of_nonneg_right hexp_prod (by linarith only [hRN_pos] :
      (0 : ℝ) ≤ RN + 1)]
  have hexp_le_Rtot : Real.exp (CN * ((ℓ : ℝ) * timeStep N + τ)) * (RN + 1) - 1 ≤ R_tot := by
    have ht_nn : 0 ≤ (ℓ : ℝ) * timeStep N + τ :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg _) hΔ_pos.le) hτ.1
    have hCVn_nn : 0 ≤ C_V + Real.sqrt n := add_nonneg hCV_pos.le (Real.sqrt_nonneg n)
    have h1 := Real.exp_le_exp.mpr (mul_le_mul hCN_le ht_le ht_nn hCVn_nn)
    have h2 := mul_le_mul h1 (show RN + 1 ≤ R + Real.sqrt n + Rbar + 1 by linarith only [hRN_le])
      (by linarith only [hRN_pos]) (Real.exp_pos _).le
    dsimp only [R_tot]; linarith only [h2]
  have hρℓ_le_Rtot : ρ ℓ ≤ R_tot := by
    have hℓ_nn : 0 ≤ (ℓ : ℝ) * timeStep N := mul_nonneg (Nat.cast_nonneg _) hΔ_pos.le
    have hCVn_nn : 0 ≤ C_V + Real.sqrt n := add_nonneg hCV_pos.le (Real.sqrt_nonneg n)
    have h1 := (one_add_mul_pow_le_exp hCN_nn hΔ_pos.le ℓ).trans
      (Real.exp_le_exp.mpr (mul_le_mul hCN_le
        (show (ℓ : ℝ) * timeStep N ≤ T + 1 by linarith only [hℓ]) hℓ_nn hCVn_nn))
    have h2 := mul_le_mul h1 (show RN + 1 ≤ R + Real.sqrt n + Rbar + 1 by linarith only [hRN_le])
      (by linarith only [hRN_pos]) (Real.exp_pos _).le
    dsimp only [ρ, R_tot]; linarith only [h2]
  have hsupp_ℓ_Rtot : (eulerLASStep N g V s x₀ μ₀ ℓ).2.support ⊆ Metric.ball 0 R_tot :=
    hsupp_ℓ.trans (Metric.ball_subset_ball hρℓ_le_Rtot)
  have hgrid_ℓ := eulerLASStep_support_subset_grid hN1 x₀ μ₀ ℓ
    (hsupp_ℓ_Rtot.trans ((Metric.ball_subset_ball (hRtot_N₀.trans (Nat.cast_le.mpr hN))).trans
      Metric.ball_subset_closedBall))
  have hmass_int : (eulerLASInterp N g V s x₀ μ₀ ℓ τ).2.real univ ≤
      M + Rbar * ((ℓ : ℝ) * timeStep N + τ) := by linarith only [hint.2.1, hmass_ℓ]
  have hmass_tot : M + Rbar * ((ℓ : ℝ) * timeStep N + τ) ≤ M_tot := by
    dsimp only [M_tot]; linarith only [mul_le_mul_of_nonneg_left ht_le hRbar_pos.le]
  have hx_int : ‖(eulerLASInterp N g V s x₀ μ₀ ℓ τ).1‖ ≤ X_tot := by
    rw [eulerLASInterp_def]; dsimp only
    have hmℓ : (eulerLASStep N g V s x₀ μ₀ ℓ).2.real univ ≤ M_tot := by
      dsimp only [M_tot]
      linarith only [hmass_ℓ,
        mul_le_mul_of_nonneg_left (show (ℓ : ℝ) * timeStep N ≤ T + 1 by linarith only [hℓ])
          hRbar_pos.le]
    have hgℓ : ‖g (eulerLASStep N g V s x₀ μ₀ ℓ).1 (eulerLASStep N g V s x₀ μ₀ ℓ).2‖ ≤
        Cg * (1 + ‖(eulerLASStep N g V s x₀ μ₀ ℓ).1‖ + M_tot) :=
      (hCg (eulerLASStep N g V s x₀ μ₀ ℓ).1 (eulerLASStep N g V s x₀ μ₀ ℓ).2 hcf_ℓ).trans
        (mul_le_mul_of_nonneg_left (by linarith only [hmℓ]) hCg_pos.le)
    have h1 : 1 + Cg * τ ≤ Real.exp (Cg * τ) := by linarith only [Real.add_one_le_exp (Cg * τ)]
    have hprod : (1 + Cg * τ) * (1 + Cg * timeStep N) ^ ℓ ≤ Real.exp (Cg * (T + 1)) :=
      (mul_le_mul h1 (one_add_mul_pow_le_exp hCg_pos.le hΔ_pos.le ℓ)
        (pow_nonneg (add_nonneg zero_le_one (mul_nonneg hCg_pos.le hΔ_pos.le)) ℓ)
        (Real.exp_pos _).le).trans <| by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hlin : Cg * τ + Cg * ((ℓ : ℝ) * timeStep N) = Cg * ((ℓ : ℝ) * timeStep N + τ) := by
          ring
        rw [hlin]
        exact mul_le_mul_of_nonneg_left ht_le hCg_pos.le
    have hstep := ode_step_norm_le hτ.1 hCg_pos.le hx_ℓ hgℓ
    have hEq : (1 + Cg * τ) * (χ ℓ + 1 + M_tot) =
        ((1 + Cg * τ) * (1 + Cg * timeStep N) ^ ℓ) * (M + 1 + M_tot) := by dsimp only [χ]; ring
    have hX := mul_le_mul_of_nonneg_right hprod
      (show (0 : ℝ) ≤ M + 1 + M_tot by linarith only [hM, hMtot_pos])
    dsimp only [X_tot]; linarith only [hstep, hEq, hX, hMtot_pos]
  exact ⟨hcf_ℓ, hint.1, hgrid_ℓ, hmass_int, hmass_tot,
    hint.2.2.trans (Metric.ball_subset_ball hexp_bound),
    hint.2.2.trans (Metric.ball_subset_ball (hexp_bound.trans hexp_le_Rtot)),
    fun p hp ↦
      hCV _ hcf_ℓ R_tot hRtot_pos.le (hsupp_ℓ_Rtot.trans Metric.ball_subset_closedBall) p hp,
    hx_int, by rw [gWassDist_zero_right]; exact hmass_int.trans hmass_tot⟩

private theorem floor_mul_timeStep_mem {N : ℕ} (hN : 1 ≤ N) {t T : ℝ} (ht : t ∈ Icc 0 T) :
    (Nat.floor (t * (N : ℝ)) : ℝ) * timeStep N ≤ T ∧
    t - (Nat.floor (t * (N : ℝ)) : ℝ) * timeStep N ∈ Icc 0 (timeStep N) ∧
    (Nat.floor (t * (N : ℝ)) : ℝ) * timeStep N +
      (t - (Nat.floor (t * (N : ℝ)) : ℝ) * timeStep N) = t := by
  have hNr : (0 : ℝ) < (N : ℝ) := by positivity
  have h1 : (Nat.floor (t * (N : ℝ)) : ℝ) * timeStep N ≤ t := by
    rw [timeStep_def, mul_one_div, div_le_iff₀ hNr]; exact Nat.floor_le (mul_nonneg ht.1 hNr.le)
  have h2 : t < ((Nat.floor (t * (N : ℝ)) : ℝ) + 1) * timeStep N := by
    rw [timeStep_def, mul_one_div, lt_div_iff₀ hNr]; exact Nat.lt_floor_add_one (t * (N : ℝ))
  exact ⟨h1.trans ht.2, ⟨by linarith, by linarith⟩, by ring⟩

/-- Continuous-time corollary of Lemma 3.6 (`lem_bound`) for `eulerLASCurve` on `[0, T]`. -/
theorem eulerLASCurve_uniform_bounds {m n : ℕ}
    {g : Euc m → Measure (Euc n) → Euc m}
    {V : Measure (Euc n) → Measure (TangentEuc n)}
    {s : Measure (Euc n) → Euc m → Measure (Euc n)}
    (hA : ODEMDEAssumptions g V s) {Rbar T R M : ℝ}
    (hRbar_pos : 0 < Rbar)
    (hRbar : ∀ μ x, IsCompactFiniteMeasure μ →
      IsCompactFiniteMeasure (s μ x) ∧ (s μ x).support ⊆ Metric.ball 0 Rbar ∧
        (s μ x).real univ ≤ Rbar)
    (hT : 0 < T) (hR : 0 < R) (hM : 0 < M) :
    ∃ C_V > (0 : ℝ), ∃ R_tot > (0 : ℝ), ∃ M_tot > (0 : ℝ), ∃ X_tot > (0 : ℝ), ∃ N₀ : ℕ,
      1 ≤ N₀ ∧ R_tot ≤ (N₀ : ℝ) ∧ C_V * (1 + R_tot) + 1 ≤ (N₀ : ℝ) ∧
      ∀ N ≥ N₀, ∀ x₀ : Euc m, ∀ μ₀ : Measure (Euc n),
        IsCompactFiniteMeasure μ₀ → ‖x₀‖ ≤ M →
        μ₀.support ⊆ Metric.ball 0 R → μ₀.real univ ≤ M →
        ∀ t ∈ Icc 0 T,
          IsCompactFiniteMeasure (eulerLASCurve N g V s x₀ μ₀ t).2 ∧
          (eulerLASCurve N g V s x₀ μ₀ t).2.real univ ≤ M + Rbar * t ∧
          M + Rbar * t ≤ M_tot ∧
          (eulerLASCurve N g V s x₀ μ₀ t).2.support ⊆
            Metric.ball 0
              (Real.exp ((C_V + Real.sqrt n / (N : ℝ)) * t) *
                (R + Real.sqrt n / ((N : ℝ) ^ 2) + Rbar + 1) - 1) ∧
          (eulerLASCurve N g V s x₀ μ₀ t).2.support ⊆ Metric.ball 0 R_tot ∧
          ‖(eulerLASCurve N g V s x₀ μ₀ t).1‖ ≤ X_tot ∧
          gWassDist (eulerLASCurve N g V s x₀ μ₀ t).2 0 ≤ M_tot := by
  obtain ⟨C_V, hCV_pos, R_tot, hRtot_pos, M_tot, hMtot_pos, X_tot, hXtot_pos, N₀,
    hN₀_1, hRtot_N₀, hCV_N₀, hbd⟩ := lemma_3_6_eulerLAS_bounds hA hRbar_pos hRbar hT hR hM
  refine ⟨C_V, hCV_pos, R_tot, hRtot_pos, M_tot, hMtot_pos, X_tot, hXtot_pos, N₀,
    hN₀_1, hRtot_N₀, hCV_N₀, fun N hN x₀ μ₀ hμ₀ hx₀ hμ₀_supp hμ₀_mass t ht ↦ ?_⟩
  obtain ⟨hℓ, hτ, hsum⟩ := floor_mul_timeStep_mem (hN₀_1.trans hN) ht
  have h := hbd N hN x₀ μ₀ hμ₀ hx₀ hμ₀_supp hμ₀_mass _ hℓ _ hτ
  rw [eulerLASCurve_def]; rw [hsum] at h
  exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-! ### 4. Equi-Lipschitz in Time and Discrete Gronwall Stability -/

private theorem gWassDist_map_velApprox_time_le {n N : ℕ} (hN : 1 ≤ N)
    {Vμ : Measure (TangentEuc n)} [IsFiniteMeasure Vμ] {Mv : ℝ} (hMv : 0 ≤ Mv)
    (hfst : Vμ.fst.support ⊆ spaceGridPoint N '' (spaceGridIndices n N : Set (Fin n → ℤ)))
    (hvel_ball : ∀ p ∈ Vμ.support, p.2 ∈ Metric.ball 0 (N : ℝ))
    (hvel_bd : ∀ p ∈ Vμ.support, ‖p.2‖ ≤ Mv) (τ₁ τ₂ : ℝ) :
    gWassDist ((velApprox N Vμ).map (fun p ↦ p.1 + τ₁ • p.2))
        ((velApprox N Vμ).map (fun p ↦ p.1 + τ₂ • p.2)) ≤
      |τ₁ - τ₂| * (Mv + Real.sqrt n) * Vμ.real univ := by
  let q : TangentEuc n → TangentEuc n := fun p ↦ (p.1, velQuantizer N p.2)
  let Φ₁ : TangentEuc n → Euc n := fun p ↦ p.1 + τ₁ • velQuantizer N p.2
  let Φ₂ : TangentEuc n → Euc n := fun p ↦ p.1 + τ₂ • velQuantizer N p.2
  have hq : Measurable q := measurable_fst.prodMk ((measurable_velQuantizer N).comp measurable_snd)
  have hm1 : Measurable fun p : TangentEuc n ↦ p.1 + τ₁ • p.2 :=
    measurable_fst.add (measurable_snd.const_smul τ₁)
  have hm2 : Measurable fun p : TangentEuc n ↦ p.1 + τ₂ • p.2 :=
    measurable_fst.add (measurable_snd.const_smul τ₂)
  have hΦ₁ : Measurable Φ₁ := hm1.comp hq
  have hΦ₂ : Measurable Φ₂ := hm2.comp hq
  have hEq1 : (velApprox N Vμ).map (fun p ↦ p.1 + τ₁ • p.2) = Vμ.map Φ₁ := by
    rw [velApprox_eq_map_velQuantizer hN hfst
      fun p hp ↦ Metric.ball_subset_closedBall (hvel_ball p hp), Measure.map_map hm1 hq]; rfl
  have hEq2 : (velApprox N Vμ).map (fun p ↦ p.1 + τ₂ • p.2) = Vμ.map Φ₂ := by
    rw [velApprox_eq_map_velQuantizer hN hfst
      fun p hp ↦ Metric.ball_subset_closedBall (hvel_ball p hp), Measure.map_map hm2 hq]; rfl
  rw [hEq1, hEq2]
  have : IsFiniteMeasure (Vμ.map Φ₁) := Measure.isFiniteMeasure_map Vμ Φ₁
  have : IsFiniteMeasure (Vμ.map Φ₂) := Measure.isFiniteMeasure_map Vμ Φ₂
  let ψ : TangentEuc n → Euc n × Euc n := fun p ↦ (Φ₁ p, Φ₂ p)
  have hψ : Measurable ψ := hΦ₁.prodMk hΦ₂
  have hsub : IsSubCoupling (Vμ.map ψ) (Vμ.map Φ₁) (Vμ.map Φ₂) := isSubCoupling_iff.mpr ⟨by
    rw [Measure.fst, Measure.map_map measurable_fst hψ]; exact le_rfl, by
    rw [Measure.snd, Measure.map_map measurable_snd hψ]; exact le_rfl⟩
  have hgw := genWassersteinEDist_le_of_isSubCoupling (a := 1) (b := 1) (p := 1) hsub
  rw [one_mul, one_mul, Measure.map_apply hΦ₁ MeasurableSet.univ,
    Measure.map_apply hΦ₂ MeasurableSet.univ, Measure.map_apply hψ MeasurableSet.univ,
    preimage_univ, preimage_univ, preimage_univ, tsub_self, zero_add, zero_add,
    eLpNorm_one_eq_lintegral_eNorm continuous_edist.measurable.aestronglyMeasurable] at hgw
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hbound : ∫⁻ z, ‖edist z.1 z.2‖ₑ ∂(Vμ.map ψ) ≤
      ENNReal.ofReal (|τ₁ - τ₂| * (Mv + Real.sqrt n)) * Vμ univ := by
    simp_rw [eNorm_eq_self]; rw [lintegral_map continuous_edist.measurable hψ]
    refine (lintegral_mono_ae
      (g := fun _ ↦ ENNReal.ofReal (|τ₁ - τ₂| * (Mv + Real.sqrt n))) ?_).trans
      (by rw [lintegral_const])
    filter_upwards [ae_mem_support_sc Vμ] with p hp
    rw [edist_dist, dist_eq_norm, show Φ₁ p - Φ₂ p = (τ₁ - τ₂) • velQuantizer N p.2 by
        dsimp only [Φ₁, Φ₂]; rw [sub_smul]; abel, norm_smul, Real.norm_eq_abs]
    have hq_norm : ‖velQuantizer N p.2‖ ≤ Mv + Real.sqrt n := by
      have h1 : ‖velQuantizer N p.2‖ ≤ ‖velQuantizer N p.2 - p.2‖ + ‖p.2‖ := by
        simpa [sub_add_cancel] using norm_add_le (velQuantizer N p.2 - p.2) p.2
      have h2 := norm_velQuantizer_sub_le hN (hvel_ball p hp)
      rw [velStep_def, mul_one_div] at h2
      linarith [div_le_self (Real.sqrt_nonneg n) hN_ge1, hvel_bd p hp]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hq_norm (abs_nonneg _))
  have hle := hgw.trans hbound
  have hnn : 0 ≤ |τ₁ - τ₂| * (Mv + Real.sqrt n) := mul_nonneg (abs_nonneg _) (by positivity)
  rw [← ofReal_gWassDist (Vμ.map Φ₁) (Vμ.map Φ₂),
    ← ENNReal.ofReal_toReal (measure_ne_top Vμ univ), ← ENNReal.ofReal_mul hnn,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hnn ENNReal.toReal_nonneg)] at hle
  exact hle

/-- Uniform equi-Lipschitz continuity in time of `eulerLASCurve` on `[0, T]` with respect to
`stateDist`. -/
theorem eulerLASCurve_lipschitz_time {m n : ℕ}
    {g : Euc m → Measure (Euc n) → Euc m}
    {V : Measure (Euc n) → Measure (TangentEuc n)}
    {s : Measure (Euc n) → Euc m → Measure (Euc n)}
    (hA : ODEMDEAssumptions g V s) {T R M : ℝ} (hT : 0 < T) (hR : 0 < R) (hM : 0 < M) :
    ∃ L_t > (0 : ℝ), ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ N ≥ N₀, ∀ x₀ : Euc m, ∀ μ₀ : Measure (Euc n),
        IsCompactFiniteMeasure μ₀ → ‖x₀‖ ≤ M →
        μ₀.support ⊆ Metric.ball 0 R → μ₀.real univ ≤ M →
        ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
          stateDist (eulerLASCurve N g V s x₀ μ₀ t₁) (eulerLASCurve N g V s x₀ μ₀ t₂) ≤
            L_t * |t₁ - t₂| := by
  obtain ⟨Rbar, hRbar_pos, hRbar⟩ := hA.bound_s
  obtain ⟨Cg, hCg_pos, hCg⟩ := hA.growth_g
  obtain ⟨C_V, hCV_pos, R_tot, hRtot_pos, M_tot, hMtot_pos, X_tot, hXtot_pos, N₀,
    hN₀_1, _, hCV_N₀, hbd⟩ := lemma_3_6_eulerLAS_bounds hA hRbar_pos hRbar hT hR hM
  let Mv : ℝ := C_V * (1 + R_tot)
  let L_t : ℝ := Cg * (1 + X_tot + M_tot) + (Mv + Real.sqrt n) * M_tot + Rbar + 1
  refine ⟨L_t, by positivity, N₀, hN₀_1, fun N hN x₀ μ₀ hμ₀ hx₀ hμ₀_supp hμ₀_mass ↦ ?_⟩
  have hN1 : 1 ≤ N := hN₀_1.trans hN
  have hNr : (0 : ℝ) < (N : ℝ) := by positivity
  have hΔ_pos : 0 < timeStep N := by rw [timeStep_def]; positivity
  have hcell : ∀ ℓ : ℕ, (ℓ : ℝ) * timeStep N ≤ T →
      ∀ τ₁ ∈ Icc 0 (timeStep N), ∀ τ₂ ∈ Icc 0 (timeStep N),
        stateDist (eulerLASInterp N g V s x₀ μ₀ ℓ τ₁) (eulerLASInterp N g V s x₀ μ₀ ℓ τ₂) ≤
          L_t * |τ₁ - τ₂| := by
    intro ℓ hℓ τ₁ hτ₁ τ₂ hτ₂
    have h0 := hbd N hN x₀ μ₀ hμ₀ hx₀ hμ₀_supp hμ₀_mass ℓ hℓ 0 ⟨le_rfl, hΔ_pos.le⟩
    set p := eulerLASStep N g V s x₀ μ₀ ℓ
    have hvel_ball : ∀ q ∈ (V p.2).support, q.2 ∈ Metric.ball 0 (N : ℝ) := fun q hq ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [h0.2.2.2.2.2.2.2.1 q hq, hCV_N₀.trans (Nat.cast_le.mpr hN)]
    have hzero_eq := eulerLASInterp_zero_eq hN1 hA.isPVF x₀ μ₀ ℓ h0.1 h0.2.2.1 hvel_ball
    have hmass_p : p.2.real univ ≤ M_tot := by
      have := h0.2.2.2.1.trans h0.2.2.2.2.1; rwa [hzero_eq] at this
    have hx_p : ‖p.1‖ ≤ X_tot := by have := h0.2.2.2.2.2.2.2.2.1; rwa [hzero_eq] at this
    obtain ⟨hVp_cf, hVp_fst⟩ := isPVF_iff.mp hA.isPVF p.2 h0.1
    obtain ⟨hsp_cf, _, hsp_mass⟩ := hRbar p.2 p.1 h0.1
    have := h0.1.isFiniteMeasure; have := hVp_cf.isFiniteMeasure; have := hsp_cf.isFiniteMeasure
    have hODE : ‖(eulerLASInterp N g V s x₀ μ₀ ℓ τ₁).1 - (eulerLASInterp N g V s x₀ μ₀ ℓ τ₂).1‖ ≤
        (Cg * (1 + X_tot + M_tot)) * |τ₁ - τ₂| := by
      rw [eulerLASInterp_def, eulerLASInterp_def]; dsimp only
      rw [show (p.1 + τ₁ • g p.1 p.2) - (p.1 + τ₂ • g p.1 p.2) = (τ₁ - τ₂) • g p.1 p.2 by
        rw [sub_smul]; abel, norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((hCg p.1 p.2 h0.1).trans (mul_le_mul_of_nonneg_left (by linarith) hCg_pos.le))
        (abs_nonneg _)
    have hMDE : gWassDist (eulerLASInterp N g V s x₀ μ₀ ℓ τ₁).2
        (eulerLASInterp N g V s x₀ μ₀ ℓ τ₂).2 ≤
        ((Mv + Real.sqrt n) * M_tot + Rbar) * |τ₁ - τ₂| := by
      rw [eulerLASInterp_snd_eq_map_add, eulerLASInterp_snd_eq_map_add]
      have := (isCompactFiniteMeasure_velApprox N (Vμ := V p.2)).isFiniteMeasure
      have := (isCompactFiniteMeasure_spaceApprox (N := N) (μ := s p.2 p.1)).isFiniteMeasure
      have := Measure.isFiniteMeasure_map (velApprox N (V p.2))
        (fun q : TangentEuc n ↦ q.1 + τ₁ • q.2)
      have := Measure.isFiniteMeasure_map (velApprox N (V p.2))
        (fun q : TangentEuc n ↦ q.1 + τ₂ • q.2)
      have := isFiniteMeasure_ofReal_smul τ₁ (spaceApprox N (s p.2 p.1))
      have := isFiniteMeasure_ofReal_smul τ₂ (spaceApprox N (s p.2 p.1))
      have hadd := gWassDist_add_le
        ((velApprox N (V p.2)).map (fun q ↦ q.1 + τ₁ • q.2))
        (ENNReal.ofReal τ₁ • spaceApprox N (s p.2 p.1))
        ((velApprox N (V p.2)).map (fun q ↦ q.1 + τ₂ • q.2))
        (ENNReal.ofReal τ₂ • spaceApprox N (s p.2 p.1))
      have h1 := gWassDist_map_velApprox_time_le hN1 (by positivity : 0 ≤ Mv)
        (hVp_fst.symm ▸ h0.2.2.1) hvel_ball h0.2.2.2.2.2.2.2.1 τ₁ τ₂
      have hVp_mass : (V p.2).real univ = p.2.real univ := by
        rw [Measure.real, Measure.real,
          (Measure.fst_univ (ρ := V p.2)).symm.trans (congrArg (· univ) hVp_fst)]
      rw [hVp_mass] at h1
      have h2 := gWassDist_smul_ofReal_self_le hτ₁.1 hτ₂.1 (spaceApprox N (s p.2 p.1))
      have hsp_ap : (spaceApprox N (s p.2 p.1)).real univ ≤ Rbar :=
        (ENNReal.toReal_mono (measure_ne_top _ _) (spaceApprox_univ_le N _)).trans hsp_mass
      have h1' := mul_le_mul_of_nonneg_left hmass_p (mul_nonneg (abs_nonneg (τ₁ - τ₂))
        (by positivity : 0 ≤ Mv + Real.sqrt n))
      have h2' := mul_le_mul_of_nonneg_left hsp_ap (abs_nonneg (τ₁ - τ₂))
      linarith only [hadd, h1, h2, h1', h2']
    rw [stateDist_def]
    have hL := mul_le_mul_of_nonneg_right
      (by dsimp only [L_t]; linarith :
        Cg * (1 + X_tot + M_tot) + ((Mv + Real.sqrt n) * M_tot + Rbar) ≤ L_t) (abs_nonneg (τ₁ - τ₂))
    linarith only [hODE, hMDE, hL]
  have hgrid_eq : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * timeStep N ≤ T →
      eulerLASCurve N g V s x₀ μ₀ (((k + 1 : ℕ) : ℝ) * timeStep N) =
        eulerLASInterp N g V s x₀ μ₀ k (timeStep N) := by
    intro k hk1; rw [eulerLASCurve_def]
    have hmul : (((k + 1 : ℕ) : ℝ) * timeStep N) * (N : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      rw [timeStep_def]; field_simp [hNr.ne']
    rw [hmul, Nat.floor_natCast, sub_self, ← eulerLASStep_succ_eq_interp]
    have h0 := hbd N hN x₀ μ₀ hμ₀ hx₀ hμ₀_supp hμ₀_mass (k + 1) hk1 0 ⟨le_rfl, hΔ_pos.le⟩
    exact eulerLASInterp_zero_eq hN1 hA.isPVF x₀ μ₀ (k + 1) h0.1 h0.2.2.1 fun q hq ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [h0.2.2.2.2.2.2.2.1 q hq, hCV_N₀.trans (Nat.cast_le.mpr hN)]
  have hord : ∀ d : ℕ, ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b →
      Nat.floor (b * (N : ℝ)) - Nat.floor (a * (N : ℝ)) ≤ d →
      stateDist (eulerLASCurve N g V s x₀ μ₀ a) (eulerLASCurve N g V s x₀ μ₀ b) ≤
        L_t * (b - a) := by
    intro d
    induction d with
    | zero =>
      intro a ha b hb hab hd
      have hfl_eq : Nat.floor (a * (N : ℝ)) = Nat.floor (b * (N : ℝ)) :=
        le_antisymm (Nat.floor_mono (mul_le_mul_of_nonneg_right hab hNr.le)) (by omega)
      obtain ⟨hℓa, hτa, _⟩ := floor_mul_timeStep_mem hN1 ha
      obtain ⟨_, hτb, _⟩ := floor_mul_timeStep_mem hN1 hb
      rw [eulerLASCurve_def, eulerLASCurve_def, ← hfl_eq]
      have hc := hcell (Nat.floor (a * (N : ℝ))) hℓa _ hτa _ (hfl_eq ▸ hτb)
      have hdiff : |(a - (Nat.floor (a * (N : ℝ)) : ℝ) * timeStep N) -
          (b - (Nat.floor (a * (N : ℝ)) : ℝ) * timeStep N)| = b - a := by
        rw [show (a - (Nat.floor (a * (N : ℝ)) : ℝ) * timeStep N) -
            (b - (Nat.floor (a * (N : ℝ)) : ℝ) * timeStep N) = -(b - a) by ring,
          abs_neg, abs_of_nonneg (sub_nonneg.mpr hab)]
      rwa [hdiff] at hc
    | succ d ih =>
      intro a ha b hb hab hd
      by_cases hle : Nat.floor (b * (N : ℝ)) - Nat.floor (a * (N : ℝ)) ≤ d
      · exact ih a ha b hb hab hle
      · set k₁ := Nat.floor (a * (N : ℝ)); set k₂ := Nat.floor (b * (N : ℝ))
        have hk12 : k₁ + 1 ≤ k₂ := by omega
        set tmid : ℝ := ((k₁ + 1 : ℕ) : ℝ) * timeStep N
        have ha_le_mid : a ≤ tmid := by
          dsimp only [tmid]; rw [timeStep_def, mul_one_div, le_div_iff₀ hNr]; push_cast
          exact (Nat.lt_floor_add_one (a * (N : ℝ))).le
        have hmid_le_b : tmid ≤ b := by
          dsimp only [tmid]; rw [timeStep_def, mul_one_div, div_le_iff₀ hNr]
          exact (Nat.cast_le.mpr hk12).trans (Nat.floor_le (mul_nonneg hb.1 hNr.le))
        have hmid_mem : tmid ∈ Icc 0 T := ⟨ha.1.trans ha_le_mid, hmid_le_b.trans hb.2⟩
        have hfl_mid : Nat.floor (tmid * (N : ℝ)) = k₁ + 1 := by
          rw [show tmid * (N : ℝ) = ((k₁ + 1 : ℕ) : ℝ) by
            dsimp only [tmid]; rw [timeStep_def]; field_simp [hNr.ne'], Nat.floor_natCast]
        have h1 : stateDist (eulerLASCurve N g V s x₀ μ₀ a) (eulerLASCurve N g V s x₀ μ₀ tmid) ≤
            L_t * (tmid - a) := by
          obtain ⟨hℓa, hτa, _⟩ := floor_mul_timeStep_mem hN1 ha
          rw [eulerLASCurve_def, hgrid_eq k₁ hmid_mem.2]
          have hc := hcell k₁ hℓa _ hτa (timeStep N) ⟨hΔ_pos.le, le_rfl⟩
          have hdiff : |(a - (k₁ : ℝ) * timeStep N) - timeStep N| = tmid - a := by
            rw [show (a - (k₁ : ℝ) * timeStep N) - timeStep N = -(tmid - a) by
              dsimp only [tmid]; push_cast; ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr ha_le_mid)]
          rwa [hdiff] at hc
        have h2 := ih tmid hmid_mem b hb hmid_le_b (by rw [hfl_mid]; omega)
        have hcf_cur : ∀ t ∈ Icc 0 T, IsFiniteMeasure (eulerLASCurve N g V s x₀ μ₀ t).2 := by
          intro t ht; obtain ⟨hℓt, hτt, _⟩ := floor_mul_timeStep_mem hN1 ht
          rw [eulerLASCurve_def]
          exact (hbd N hN x₀ μ₀ hμ₀ hx₀ hμ₀_supp hμ₀_mass _ hℓt _ hτt).2.1.isFiniteMeasure
        have := hcf_cur a ha; have := hcf_cur tmid hmid_mem; have := hcf_cur b hb
        have htri := stateDist_triangle (eulerLASCurve N g V s x₀ μ₀ a)
          (eulerLASCurve N g V s x₀ μ₀ tmid) (eulerLASCurve N g V s x₀ μ₀ b)
        linarith only [h1, h2, htri]
  intro t₁ ht₁ t₂ ht₂
  rcases le_total t₁ t₂ with h12 | h21
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]; exact hord _ t₁ ht₁ t₂ ht₂ h12 le_rfl
  · rw [stateDist_comm, abs_of_nonneg (sub_nonneg.mpr h21)]; exact hord _ t₂ ht₂ t₁ ht₁ h21 le_rfl

private theorem discrete_gronwall {d : ℕ → ℝ} {a b : ℝ} (ha : 0 < a) :
    ∀ k : ℕ, (∀ j < k, d (j + 1) ≤ (1 + a) * d j + b) →
      d k ≤ (1 + a) ^ k * d 0 + ((1 + a) ^ k - 1) / a * b := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hstep
    have hk := ih fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)
    have hnext := hstep k (Nat.lt_succ_self k)
    have hmul := mul_le_mul_of_nonneg_left hk (by linarith : (0 : ℝ) ≤ 1 + a)
    have halg : (1 + a) * ((1 + a) ^ k * d 0 + ((1 + a) ^ k - 1) / a * b) + b =
        (1 + a) ^ (k + 1) * d 0 + ((1 + a) ^ (k + 1) - 1) / a * b := by
      field_simp [ha.ne']; ring
    linarith only [hmul, hnext, halg]

private theorem gWassDist_spaceApprox_pair_le {n N : ℕ} (hN : 1 ≤ N) {μ ν : Measure (Euc n)}
    {B : ℝ} (hμ : IsCompactFiniteMeasure μ) (hν : IsCompactFiniteMeasure ν)
    (hμ_ball : μ.support ⊆ Metric.ball 0 (N : ℝ)) (hν_ball : ν.support ⊆ Metric.ball 0 (N : ℝ))
    (hμ_mass : μ.real univ ≤ B) (hν_mass : ν.real univ ≤ B) :
    gWassDist (spaceApprox N μ) (spaceApprox N ν) ≤
      gWassDist μ ν + 2 * Real.sqrt n * B / (N : ℝ) := by
  have := hμ.isFiniteMeasure; have := hν.isFiniteMeasure
  have := (isCompactFiniteMeasure_spaceApprox (N := N) (μ := μ)).isFiniteMeasure
  have := (isCompactFiniteMeasure_spaceApprox (N := N) (μ := ν)).isFiniteMeasure
  have hNr : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsp : spaceStep N ≤ 1 / (N : ℝ) := by
    rw [spaceStep_def]; exact one_div_le_one_div_of_le hNr (by nlinarith)
  have h1 := gWassDist_spaceApprox_le hN hμ hμ_ball
  have h2 := gWassDist_spaceApprox_le hN hν hν_ball
  rw [gWassDist_comm continuous_edist.measurable] at h2
  have htri1 := gWassDist_triangle continuous_edist.measurable (spaceApprox N μ) μ (spaceApprox N ν)
  have htri2 := gWassDist_triangle continuous_edist.measurable μ ν (spaceApprox N ν)
  have h1' : Real.sqrt n * spaceStep N * μ.real univ ≤ Real.sqrt n * B / (N : ℝ) := by
    have := mul_le_mul (mul_le_mul_of_nonneg_left hsp (Real.sqrt_nonneg n))
      hμ_mass ENNReal.toReal_nonneg (by positivity)
    linarith [show Real.sqrt n * (1 / (N : ℝ)) * B = Real.sqrt n * B / (N : ℝ) by ring]
  have h2' : Real.sqrt n * spaceStep N * ν.real univ ≤ Real.sqrt n * B / (N : ℝ) := by
    have := mul_le_mul (mul_le_mul_of_nonneg_left hsp (Real.sqrt_nonneg n))
      hν_mass ENNReal.toReal_nonneg (by positivity)
    linarith [show Real.sqrt n * (1 / (N : ℝ)) * B = Real.sqrt n * B / (N : ℝ) by ring]
  have h2sum : Real.sqrt n * B / (N : ℝ) + Real.sqrt n * B / (N : ℝ) =
      2 * Real.sqrt n * B / (N : ℝ) := by ring
  linarith only [h1, h2, htri1, htri2, h1', h2', h2sum]

private theorem eulerLASInterp_stability_step {m n N : ℕ} (hN : 1 ≤ N)
    {g : Euc m → Measure (Euc n) → Euc m}
    {V : Measure (Euc n) → Measure (TangentEuc n)}
    {s : Measure (Euc n) → Euc m → Measure (Euc n)}
    (hPVF : IsPVF V) {x₀ y₀ : Euc m} {μ₀ ν₀ : Measure (Euc n)} {ℓ : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {L_g K_V M_s M_tot Rbar : ℝ} (hKV : 0 ≤ K_V)
    (hp_cf : IsCompactFiniteMeasure (eulerLASStep N g V s x₀ μ₀ ℓ).2)
    (hq_cf : IsCompactFiniteMeasure (eulerLASStep N g V s y₀ ν₀ ℓ).2)
    (hp_grid : (eulerLASStep N g V s x₀ μ₀ ℓ).2.support ⊆
      spaceGridPoint N '' (spaceGridIndices n N : Set (Fin n → ℤ)))
    (hq_grid : (eulerLASStep N g V s y₀ ν₀ ℓ).2.support ⊆
      spaceGridPoint N '' (spaceGridIndices n N : Set (Fin n → ℤ)))
    (hp_mass : (eulerLASStep N g V s x₀ μ₀ ℓ).2.real univ ≤ M_tot)
    (hq_mass : (eulerLASStep N g V s y₀ ν₀ ℓ).2.real univ ≤ M_tot)
    (hp_vel : ∀ r ∈ (V (eulerLASStep N g V s x₀ μ₀ ℓ).2).support, r.2 ∈ Metric.ball 0 (N : ℝ))
    (hq_vel : ∀ r ∈ (V (eulerLASStep N g V s y₀ ν₀ ℓ).2).support, r.2 ∈ Metric.ball 0 (N : ℝ))
    (hg_lip : ‖g (eulerLASStep N g V s x₀ μ₀ ℓ).1 (eulerLASStep N g V s x₀ μ₀ ℓ).2 -
      g (eulerLASStep N g V s y₀ ν₀ ℓ).1 (eulerLASStep N g V s y₀ ν₀ ℓ).2‖ ≤
      L_g * stateDist (eulerLASStep N g V s x₀ μ₀ ℓ) (eulerLASStep N g V s y₀ ν₀ ℓ))
    (hV_lip : velocityGWassOp (V (eulerLASStep N g V s x₀ μ₀ ℓ).2)
      (V (eulerLASStep N g V s y₀ ν₀ ℓ).2) ≤
      ENNReal.ofReal (K_V * gWassDist (eulerLASStep N g V s x₀ μ₀ ℓ).2
        (eulerLASStep N g V s y₀ ν₀ ℓ).2))
    (hs_lip : gWassDist (s (eulerLASStep N g V s x₀ μ₀ ℓ).2 (eulerLASStep N g V s x₀ μ₀ ℓ).1)
      (s (eulerLASStep N g V s y₀ ν₀ ℓ).2 (eulerLASStep N g V s y₀ ν₀ ℓ).1) ≤
      M_s * stateDist (eulerLASStep N g V s x₀ μ₀ ℓ) (eulerLASStep N g V s y₀ ν₀ ℓ))
    (hsp : IsCompactFiniteMeasure (s (eulerLASStep N g V s x₀ μ₀ ℓ).2
      (eulerLASStep N g V s x₀ μ₀ ℓ).1) ∧
      (s (eulerLASStep N g V s x₀ μ₀ ℓ).2 (eulerLASStep N g V s x₀ μ₀ ℓ).1).support ⊆
        Metric.ball 0 (N : ℝ) ∧
      (s (eulerLASStep N g V s x₀ μ₀ ℓ).2 (eulerLASStep N g V s x₀ μ₀ ℓ).1).real univ ≤ Rbar)
    (hsq : IsCompactFiniteMeasure (s (eulerLASStep N g V s y₀ ν₀ ℓ).2
      (eulerLASStep N g V s y₀ ν₀ ℓ).1) ∧
      (s (eulerLASStep N g V s y₀ ν₀ ℓ).2 (eulerLASStep N g V s y₀ ν₀ ℓ).1).support ⊆
        Metric.ball 0 (N : ℝ) ∧
      (s (eulerLASStep N g V s y₀ ν₀ ℓ).2 (eulerLASStep N g V s y₀ ν₀ ℓ).1).real univ ≤ Rbar) :
    stateDist (eulerLASInterp N g V s x₀ μ₀ ℓ τ) (eulerLASInterp N g V s y₀ ν₀ ℓ τ) ≤
      (1 + (L_g + K_V + M_s) * τ) *
        stateDist (eulerLASStep N g V s x₀ μ₀ ℓ) (eulerLASStep N g V s y₀ ν₀ ℓ) +
      τ * (2 * Real.sqrt n * (M_tot + Rbar) / (N : ℝ)) := by
  set p := eulerLASStep N g V s x₀ μ₀ ℓ
  set q := eulerLASStep N g V s y₀ ν₀ ℓ
  obtain ⟨hVp_cf, hVp_fst⟩ := isPVF_iff.mp hPVF p.2 hp_cf
  obtain ⟨hVq_cf, hVq_fst⟩ := isPVF_iff.mp hPVF q.2 hq_cf
  have := hp_cf.isFiniteMeasure; have := hq_cf.isFiniteMeasure
  have := hVp_cf.isFiniteMeasure; have := hVq_cf.isFiniteMeasure
  have := hsp.1.isFiniteMeasure; have := hsq.1.isFiniteMeasure
  have hNr : (0 : ℝ) < (N : ℝ) := by positivity
  have hODE : ‖(eulerLASInterp N g V s x₀ μ₀ ℓ τ).1 - (eulerLASInterp N g V s y₀ ν₀ ℓ τ).1‖ ≤
      ‖p.1 - q.1‖ + τ * L_g * stateDist p q := by
    rw [eulerLASInterp_def, eulerLASInterp_def]; dsimp only
    rw [show (p.1 + τ • g p.1 p.2) - (q.1 + τ • g q.1 q.2) =
      (p.1 - q.1) + τ • (g p.1 p.2 - g q.1 q.2) by rw [smul_sub]; abel]
    have htri := norm_add_smul_le (p.1 - q.1) (g p.1 p.2 - g q.1 q.2) hτ
    have hmul := mul_le_mul_of_nonneg_left hg_lip hτ
    linarith only [htri, hmul]
  have htrans := gWassDist_map_velQuantizer_add_le hN hτ
    (mul_nonneg hKV (gWassDist_nonneg p.2 q.2)) hVp_fst hVq_fst hp_grid hq_grid
    (fun r hr ↦ hr.elim (hp_vel r) (hq_vel r)) hV_lip
  have hsrc : gWassDist (ENNReal.ofReal τ • spaceApprox N (s p.2 p.1))
      (ENNReal.ofReal τ • spaceApprox N (s q.2 q.1)) ≤
      τ * M_s * stateDist p q + τ * (2 * Real.sqrt n * Rbar / (N : ℝ)) := by
    have := (isCompactFiniteMeasure_spaceApprox (N := N) (μ := s p.2 p.1)).isFiniteMeasure
    have := (isCompactFiniteMeasure_spaceApprox (N := N) (μ := s q.2 q.1)).isFiniteMeasure
    rw [gWassDist_smul_ofReal hτ]
    have hpair := gWassDist_spaceApprox_pair_le hN hsp.1 hsq.1 hsp.2.1 hsq.2.1 hsp.2.2 hsq.2.2
    have hcomb := mul_le_mul_of_nonneg_left (show gWassDist (spaceApprox N (s p.2 p.1))
      (spaceApprox N (s q.2 q.1)) ≤ M_s * stateDist p q + 2 * Real.sqrt n * Rbar / (N : ℝ) by
        linarith only [hpair, hs_lip]) hτ
    linarith only [hcomb]
  have hMDE : gWassDist (eulerLASInterp N g V s x₀ μ₀ ℓ τ).2
      (eulerLASInterp N g V s y₀ ν₀ ℓ τ).2 ≤
      gWassDist p.2 q.2 + τ * (K_V + M_s) * stateDist p q +
        τ * (2 * Real.sqrt n * (M_tot + Rbar) / (N : ℝ)) := by
    rw [eulerLASInterp_snd_eq_map_add, eulerLASInterp_snd_eq_map_add]
    have := (isCompactFiniteMeasure_velApprox N (Vμ := V p.2)).isFiniteMeasure
    have := (isCompactFiniteMeasure_velApprox N (Vμ := V q.2)).isFiniteMeasure
    have := (isCompactFiniteMeasure_spaceApprox (N := N) (μ := s p.2 p.1)).isFiniteMeasure
    have := (isCompactFiniteMeasure_spaceApprox (N := N) (μ := s q.2 q.1)).isFiniteMeasure
    have := Measure.isFiniteMeasure_map (velApprox N (V p.2)) (fun r : TangentEuc n ↦ r.1 + τ • r.2)
    have := Measure.isFiniteMeasure_map (velApprox N (V q.2)) (fun r : TangentEuc n ↦ r.1 + τ • r.2)
    have := isFiniteMeasure_ofReal_smul τ (spaceApprox N (s p.2 p.1))
    have := isFiniteMeasure_ofReal_smul τ (spaceApprox N (s q.2 q.1))
    have hadd := gWassDist_add_le
      ((velApprox N (V p.2)).map (fun r ↦ r.1 + τ • r.2))
      (ENNReal.ofReal τ • spaceApprox N (s p.2 p.1))
      ((velApprox N (V q.2)).map (fun r ↦ r.1 + τ • r.2))
      (ENNReal.ofReal τ • spaceApprox N (s q.2 q.1))
    have hKv_bd : τ * (K_V * gWassDist p.2 q.2) ≤ τ * K_V * stateDist p q := by
      have h1 : gWassDist p.2 q.2 ≤ stateDist p q := by
        rw [stateDist_def]; linarith only [norm_nonneg (p.1 - q.1)]
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hτ hKV)
      linarith only [h2]
    have herr_v : τ * (Real.sqrt n * velStep N) * (p.2.real univ + q.2.real univ) ≤
        τ * (2 * Real.sqrt n * M_tot / (N : ℝ)) := by
      rw [velStep_def]
      have h1 := mul_le_mul_of_nonneg_left (show p.2.real univ + q.2.real univ ≤ 2 * M_tot by
        linarith only [hp_mass, hq_mass])
        (mul_nonneg hτ (mul_nonneg (Real.sqrt_nonneg n) (one_div_nonneg.mpr hNr.le)))
      have h2 : τ * (Real.sqrt n * (1 / (N : ℝ))) * (2 * M_tot) =
          τ * (2 * Real.sqrt n * M_tot / (N : ℝ)) := by ring
      linarith only [h1, h2]
    have hE_eq : τ * (2 * Real.sqrt n * M_tot / (N : ℝ)) +
        τ * (2 * Real.sqrt n * Rbar / (N : ℝ)) =
        τ * (2 * Real.sqrt n * (M_tot + Rbar) / (N : ℝ)) := by ring
    linarith only [hadd, htrans, hsrc, hKv_bd, herr_v, hE_eq]
  have hsd : stateDist p q = ‖p.1 - q.1‖ + gWassDist p.2 q.2 := stateDist_def p q
  rw [stateDist_def]
  linarith only [hODE, hMDE, hsd]

/-- Discrete Gronwall spatial stability of `eulerLASCurve` with respect to initial data on
`[0, T]` with explicit `O(1 / N)` discretization error. -/
theorem eulerLASCurve_stability {m n : ℕ}
    {g : Euc m → Measure (Euc n) → Euc m}
    {V : Measure (Euc n) → Measure (TangentEuc n)}
    {s : Measure (Euc n) → Euc m → Measure (Euc n)}
    (hA : ODEMDEAssumptions g V s) {T R M : ℝ} (hT : 0 < T) (hR : 0 < R) (hM : 0 < M) :
    ∃ C_lip > (0 : ℝ), ∃ C_err > (0 : ℝ), ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ N ≥ N₀, ∀ x₀ y₀ : Euc m, ∀ μ₀ ν₀ : Measure (Euc n),
        IsCompactFiniteMeasure μ₀ → IsCompactFiniteMeasure ν₀ →
        ‖x₀‖ ≤ M → ‖y₀‖ ≤ M →
        μ₀.support ⊆ Metric.ball 0 R → ν₀.support ⊆ Metric.ball 0 R →
        μ₀.real univ ≤ M → ν₀.real univ ≤ M →
        ∀ t ∈ Icc 0 T,
          stateDist (eulerLASCurve N g V s x₀ μ₀ t) (eulerLASCurve N g V s y₀ ν₀ t) ≤
            Real.exp (C_lip * t) * stateDist (x₀, μ₀) (y₀, ν₀) + C_err / (N : ℝ) := by
  obtain ⟨Rbar, hRbar_pos, hRbar⟩ := hA.bound_s
  obtain ⟨C_V, _, R_tot, hRtot_pos, M_tot, hMtot_pos, X_tot, hXtot_pos, N₀_raw,
    hN₀_1, _, hCV_N₀, hbd⟩ := lemma_3_6_eulerLAS_bounds hA hRbar_pos hRbar hT hR hM
  let N₀ : ℕ := max N₀_raw (max (Nat.ceil R) (Nat.ceil Rbar))
  have hN₀_raw : N₀_raw ≤ N₀ := le_max_left _ _
  have hR_N₀ : R ≤ (N₀ : ℝ) :=
    (Nat.le_ceil R).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
  have hRbar_N₀ : Rbar ≤ (N₀ : ℝ) :=
    (Nat.le_ceil Rbar).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨L_g, hLg_pos, hLg⟩ := hA.lip_g (max X_tot R_tot) (hXtot_pos.trans_le (le_max_left _ _))
  obtain ⟨K_V, hKV_pos, hKV⟩ := hA.lip_V R_tot hRtot_pos
  obtain ⟨M_s, hMs_pos, hMs⟩ := hA.lip_s
  let C_lip : ℝ := L_g + K_V + M_s
  let E_step : ℝ := 2 * Real.sqrt n * (M_tot + Rbar)
  let C_err : ℝ := Real.exp (C_lip * T) * (2 * Real.sqrt n * M + E_step / C_lip) + 1
  have hClip_pos : 0 < C_lip := by positivity
  have hEstep_nn : 0 ≤ E_step := by positivity
  refine ⟨C_lip, hClip_pos, C_err, by positivity, N₀, hN₀_1.trans hN₀_raw,
    fun N hN x₀ y₀ μ₀ ν₀ hμ₀ hν₀ hx₀ hy₀ hμ₀_supp hν₀_supp hμ₀_mass hν₀_mass t ht ↦ ?_⟩
  have hN_raw : N₀_raw ≤ N := hN₀_raw.trans hN
  have hN1 : 1 ≤ N := hN₀_1.trans hN_raw
  have hNr : (0 : ℝ) < (N : ℝ) := by positivity
  have hΔ_pos : 0 < timeStep N := by rw [timeStep_def]; positivity
  have hone_step : ∀ ℓ : ℕ, (ℓ : ℝ) * timeStep N ≤ T → ∀ τ ∈ Icc 0 (timeStep N),
      stateDist (eulerLASInterp N g V s x₀ μ₀ ℓ τ) (eulerLASInterp N g V s y₀ ν₀ ℓ τ) ≤
        (1 + C_lip * τ) * stateDist (eulerLASStep N g V s x₀ μ₀ ℓ)
          (eulerLASStep N g V s y₀ ν₀ ℓ) + τ * (E_step / (N : ℝ)) := by
    intro ℓ hℓ τ hτ
    have hp0 := hbd N hN_raw x₀ μ₀ hμ₀ hx₀ hμ₀_supp hμ₀_mass ℓ hℓ 0 ⟨le_rfl, hΔ_pos.le⟩
    have hq0 := hbd N hN_raw y₀ ν₀ hν₀ hy₀ hν₀_supp hν₀_mass ℓ hℓ 0 ⟨le_rfl, hΔ_pos.le⟩
    have hp_vel : ∀ r ∈ (V (eulerLASStep N g V s x₀ μ₀ ℓ).2).support, r.2 ∈ Metric.ball 0 (N : ℝ) :=
      fun r hr ↦ by rw [Metric.mem_ball, dist_zero_right]
                    linarith only [hp0.2.2.2.2.2.2.2.1 r hr, hCV_N₀.trans (Nat.cast_le.mpr hN_raw)]
    have hq_vel : ∀ r ∈ (V (eulerLASStep N g V s y₀ ν₀ ℓ).2).support, r.2 ∈ Metric.ball 0 (N : ℝ) :=
      fun r hr ↦ by rw [Metric.mem_ball, dist_zero_right]
                    linarith only [hq0.2.2.2.2.2.2.2.1 r hr, hCV_N₀.trans (Nat.cast_le.mpr hN_raw)]
    have hp_z := eulerLASInterp_zero_eq hN1 hA.isPVF x₀ μ₀ ℓ hp0.1 hp0.2.2.1 hp_vel
    have hq_z := eulerLASInterp_zero_eq hN1 hA.isPVF y₀ ν₀ ℓ hq0.1 hq0.2.2.1 hq_vel
    have hp_mass : (eulerLASStep N g V s x₀ μ₀ ℓ).2.real univ ≤ M_tot := by
      have := hp0.2.2.2.1.trans hp0.2.2.2.2.1; rwa [hp_z] at this
    have hq_mass : (eulerLASStep N g V s y₀ ν₀ ℓ).2.real univ ≤ M_tot := by
      have := hq0.2.2.2.1.trans hq0.2.2.2.2.1; rwa [hq_z] at this
    have hp_supp : (eulerLASStep N g V s x₀ μ₀ ℓ).2.support ⊆ Metric.ball 0 R_tot := by
      have := hp0.2.2.2.2.2.2.1; rwa [hp_z] at this
    have hq_supp : (eulerLASStep N g V s y₀ ν₀ ℓ).2.support ⊆ Metric.ball 0 R_tot := by
      have := hq0.2.2.2.2.2.2.1; rwa [hq_z] at this
    have hp_x : ‖(eulerLASStep N g V s x₀ μ₀ ℓ).1‖ ≤ X_tot := by
      have := hp0.2.2.2.2.2.2.2.2.1; rwa [hp_z] at this
    have hq_x : ‖(eulerLASStep N g V s y₀ ν₀ ℓ).1‖ ≤ X_tot := by
      have := hq0.2.2.2.2.2.2.2.2.1; rwa [hq_z] at this
    have hsp := hRbar _ (eulerLASStep N g V s x₀ μ₀ ℓ).1 hp0.1
    have hsq := hRbar _ (eulerLASStep N g V s y₀ ν₀ ℓ).1 hq0.1
    have hRbar_N : Rbar ≤ (N : ℝ) := hRbar_N₀.trans (Nat.cast_le.mpr hN)
    exact eulerLASInterp_stability_step hN1 hA.isPVF hτ.1 hKV_pos.le hp0.1 hq0.1
      hp0.2.2.1 hq0.2.2.1 hp_mass hq_mass hp_vel hq_vel
      (by
        rw [stateDist_def]
        exact hLg _ _ _ _ hp0.1 hq0.1 (hp_x.trans (le_max_left _ _))
          (hq_x.trans (le_max_left _ _))
          (hp_supp.trans (Metric.ball_subset_ball (le_max_right _ _)))
          (hq_supp.trans (Metric.ball_subset_ball (le_max_right _ _))))
      (hKV _ _ hp0.1 hq0.1 hp_supp hq_supp)
      (by rw [stateDist_def]; exact hMs _ _ _ _ hp0.1 hq0.1)
      ⟨hsp.1, hsp.2.1.trans (Metric.ball_subset_ball hRbar_N), hsp.2.2⟩
      ⟨hsq.1, hsq.2.1.trans (Metric.ball_subset_ball hRbar_N), hsq.2.2⟩
  obtain ⟨hℓ, hτ, hsum⟩ := floor_mul_timeStep_mem hN1 ht
  set ℓ := Nat.floor (t * (N : ℝ)); set τ := t - (ℓ : ℝ) * timeStep N
  have hgron := discrete_gronwall (d := fun k ↦
      stateDist (eulerLASStep N g V s x₀ μ₀ k) (eulerLASStep N g V s y₀ ν₀ k))
    (a := C_lip * timeStep N) (b := timeStep N * (E_step / (N : ℝ))) (by positivity) ℓ fun j hj ↦ by
      rw [eulerLASStep_succ_eq_interp, eulerLASStep_succ_eq_interp]
      exact hone_step j
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) hΔ_pos.le).trans hℓ)
        (timeStep N) ⟨hΔ_pos.le, le_rfl⟩
  have hfinal := hone_step ℓ hℓ τ hτ
  have h0_dist : stateDist (eulerLASStep N g V s x₀ μ₀ 0) (eulerLASStep N g V s y₀ ν₀ 0) ≤
      stateDist (x₀, μ₀) (y₀, ν₀) + 2 * Real.sqrt n * M / (N : ℝ) := by
    rw [eulerLASStep_zero, eulerLASStep_zero, stateDist_def, stateDist_def]
    have hRN : R ≤ (N : ℝ) := hR_N₀.trans (Nat.cast_le.mpr hN)
    linarith only [gWassDist_spaceApprox_pair_le hN1 hμ₀ hν₀
      (hμ₀_supp.trans (Metric.ball_subset_ball hRN))
      (hν₀_supp.trans (Metric.ball_subset_ball hRN)) hμ₀_mass hν₀_mass]
  have hexp_t : (1 + C_lip * τ) * (1 + C_lip * timeStep N) ^ ℓ ≤ Real.exp (C_lip * t) := by
    have h1 : 1 + C_lip * τ ≤ Real.exp (C_lip * τ) := by linarith [Real.add_one_le_exp (C_lip * τ)]
    calc (1 + C_lip * τ) * (1 + C_lip * timeStep N) ^ ℓ
        ≤ Real.exp (C_lip * τ) * Real.exp (C_lip * ((ℓ : ℝ) * timeStep N)) :=
          mul_le_mul h1 (one_add_mul_pow_le_exp hClip_pos.le hΔ_pos.le ℓ)
            (by positivity) (Real.exp_pos _).le
      _ = Real.exp (C_lip * t) := by rw [← Real.exp_add, ← mul_add, add_comm, hsum]
  have hexp_T : Real.exp (C_lip * t) ≤ Real.exp (C_lip * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hClip_pos.le)
  rw [eulerLASCurve_def, eulerLASCurve_def]
  change stateDist (eulerLASInterp N g V s x₀ μ₀ ℓ τ) (eulerLASInterp N g V s y₀ ν₀ ℓ τ) ≤ _
  have hcomb : (1 + C_lip * τ) *
      ((1 + C_lip * timeStep N) ^ ℓ *
          stateDist (eulerLASStep N g V s x₀ μ₀ 0) (eulerLASStep N g V s y₀ ν₀ 0) +
        ((1 + C_lip * timeStep N) ^ ℓ - 1) / (C_lip * timeStep N) *
          (timeStep N * (E_step / (N : ℝ)))) + τ * (E_step / (N : ℝ)) =
      ((1 + C_lip * τ) * (1 + C_lip * timeStep N) ^ ℓ) *
        stateDist (eulerLASStep N g V s x₀ μ₀ 0) (eulerLASStep N g V s y₀ ν₀ 0) +
      (((1 + C_lip * τ) * (1 + C_lip * timeStep N) ^ ℓ - 1) * (E_step / C_lip)) / (N : ℝ) := by
    field_simp [hΔ_pos.ne', hClip_pos.ne', hNr.ne']; ring
  have hstep1 := mul_le_mul_of_nonneg_left hgron
    (add_nonneg zero_le_one (mul_nonneg hClip_pos.le hτ.1))
  have hstep2a := mul_le_mul hexp_t h0_dist (stateDist_nonneg _ _) (Real.exp_pos _).le
  rw [mul_add] at hstep2a
  have hstep2b : Real.exp (C_lip * t) * (2 * Real.sqrt n * M / (N : ℝ)) ≤
      Real.exp (C_lip * T) * (2 * Real.sqrt n * M) / (N : ℝ) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hexp_T (by positivity)) hNr.le
  have hstep3 : (((1 + C_lip * τ) * (1 + C_lip * timeStep N) ^ ℓ - 1) * (E_step / C_lip)) /
        (N : ℝ) ≤
      Real.exp (C_lip * T) * (E_step / C_lip) / (N : ℝ) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hexp_t, hexp_T])
        (div_nonneg hEstep_nn hClip_pos.le)) hNr.le
  have hstep4 : Real.exp (C_lip * T) * (2 * Real.sqrt n * M) / (N : ℝ) +
      Real.exp (C_lip * T) * (E_step / C_lip) / (N : ℝ) ≤ C_err / (N : ℝ) := by
    rw [← add_div]; refine div_le_div_of_nonneg_right ?_ hNr.le
    dsimp only [C_err]; linarith
  linarith only [hfinal, hstep1, hcomb, hstep2a, hstep2b, hstep3, hstep4]

end

end

end Papers.arxiv_2203_14515
