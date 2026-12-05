module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Álvarez-Vizoso, Carlos Beltrán,
   Diego Cuevas, Ignacio Santamarıa, Vit Tucek, Gunnar Peters, "Statistical characterization of
   the chordal product determinant of Grassmannian codes", arXiv:2210.02125 (v1),
   https://arxiv.org/abs/2210.02125. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02125.DensityRankThree
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Gilbert–Varshamov Lower Bound and Examples for Grassmannian Codes (`arXiv:2210.02125v1`)

This module formalizes Corollary 3, Examples 1 and 2 (Section 1.2,
lines 205–232 of `Gilbert.tex`), and the Section 4 proof of Corollary 3
(, lines 442–455 of `Gilbert.tex`) from:
* Javier Álvarez-Vizoso, Carlos Beltrán, Diego Cuevas, Ignacio Santamaría, Vít Tuček, and
  Gunnar Peters, *"Statistical characterization of the chordal product determinant of Grassmannian
  codes"*, `arXiv:2210.02125v1` (2022).

## Main Results

1. **Continuity, atomlessness, and strict monotonicity of $F_M(\delta; T)$ on $[0, 1]$**:
   * `nullSingletonClass_betaProductMeasure`, `support_betaProductMeasure`: for $1 \le M$ and
     $2M \le T$, the product-of-Beta law `betaProductMeasure M T` is atomless and has topological
     support $[0, 1]$.
   * `continuous_chordalProductCDF`, `strictMonoOn_chordalProductCDF`,
     `chordalProductCDF_zero`, `chordalProductCDF_one`, and
     `existsUnique_chordalProductCDF_eq_inv`: $F_M(\cdot; T)$ is continuous and strictly increasing
     on $[0, 1]$ with $F_M(0; T) = 0$ and $F_M(1; T) = 1$, so for every $K \ge 2$ the equation
     $F_M(\delta; T) = 1 / K$ has a unique solution $\delta \in [0, 1]$ (with $\delta \in (0, 1)$).
2. **Section 4 proof of the Gilbert–Varshamov bound and Corollary 3 (,
   unnumbered identity $F_M(\delta; T) = 1/K$ at `Gilbert.tex:208`, and `Gilbert.tex:210,
   444–454`)**:
   * `chordalProductClosedBall`, `measureReal_chordalProductClosedBall_eq_cdf`,
     `measureReal_iUnion_chordalProductClosedBall_le`,
     `exists_chordalProduct_gt_of_mul_cdf_lt_one`, and
     `exists_code_chordalProduct_gt_of_pred_mul_cdf_lt_one`: the Section 4 greedy volume-union
     bound.
   * `gilbertVarshamov_of_cdf_le_inv`, `gilbertVarshamov_of_cdf_eq_inv`,
     `gilbertVarshamov_existsUnique_delta_and_code`, `gilbertVarshamov_exists_card_ge_inv_cdf`,
     and `gilbertVarshamov_exists_card_gt_inv_cdf`: all formulations of Corollary 3.
3. **Examples 1 and 2 (Section 1.2, `Gilbert.tex:212–232`)**:
   * `example1_unique_delta_rank_one`, `chordalProduct_rank_one_eq_sq_sin_principalAngle`,
     `example1_exists_code_rank_one`, `example1_exists_code_rank_one_principalAngle`: rank-one
     projective line packing bound (Equation `(8)`, `Gilbert.tex:219`)
     $K > \delta^{-(T - 1)} = (\sin \theta)^{-2(T - 1)}$ in $\mathbb{G}r(1, \mathbb{C}^T)$.
   * `example2_chordalProductCDF2_ten`, `example2_logb_two_iff`, and
     `example2_existsUnique_delta_and_code_ten`: the $T = 10, M = 2, K = 2^9$ specialization
     (unnumbered displays at `Gilbert.tex:225, 229`)
     $\log_2\!\left(2016\,\delta^7\left(\frac{1}{7} - \frac{2\delta}{64} - \frac{\delta^2}{9} +
     \frac{\delta \log \delta}{4}\right)\right) = -9$ together with the proved bracket
     $4257 / 20000 < \delta < 4259 / 20000$ ($\delta \approx 0.2129$, `Gilbert.tex:231`).
-/

@[expose] public section

namespace Papers.arxiv_2210_02125

open MeasureTheory ProbabilityTheory Complex Matrix Real Set Filter Topology
open scoped ENNReal NNReal Real Interval
open TauCeti (finiteGrassmannian)
open TauCeti.finiteGrassmannian (basePlane chordalDist)
open TauCeti.Probability (ae_mem_Ioo_betaMeasure support_betaMeasure)

/-! ### 1. Atomlessness, Topological Support, and Strict Monotonicity of $F_M(\delta; T)$ -/

private noncomputable abbrev betaCoordMeasure (M T : ℕ) (j : Fin M) : Measure ℝ :=
  ProbabilityTheory.betaMeasure ((T - M - j.1 : ℕ) : ℝ) (M : ℝ)

private lemma isProbabilityMeasure_betaCoordMeasure {M T : ℕ} (h2M : 2 * M ≤ T) (j : Fin M) :
    IsProbabilityMeasure (betaCoordMeasure M T j) :=
  isProbabilityMeasureBeta
    (Nat.cast_pos.mpr (by have := j.2; omega))
    (Nat.cast_pos.mpr (by have := j.2; omega))

private lemma measurable_prod_fin (M : ℕ) :
    Measurable fun x : Fin M → ℝ ↦ ∏ j : Fin M, x j :=
  Finset.measurable_prod Finset.univ fun j _ ↦ measurable_pi_apply j

/-- Every Beta law `betaMeasure α β` is atomless (`NullSingletonClass`) because it is defined as
`volume.withDensity (betaPDF α β)`. -/
scoped instance instNullSingletonClassBetaMeasure (α β : ℝ) :
    NullSingletonClass (ProbabilityTheory.betaMeasure α β) := by
  constructor
  intro x
  rw [ProbabilityTheory.betaMeasure, withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_eq_zero.mpr (measure_singleton x), lintegral_zero_measure]

/-- For $1 \le M$ and $2M \le T$, the product-of-Beta measure `betaProductMeasure M T` is atomless
(`NullSingletonClass`). -/
theorem nullSingletonClass_betaProductMeasure {M T : ℕ} (hM : 1 ≤ M) (h2M : 2 * M ≤ T) :
    NullSingletonClass (betaProductMeasure M T) := by
  rcases M with _ | m
  · omega
  · constructor
    intro c
    let μ_j := betaCoordMeasure (m + 1) T
    have : ∀ j : Fin (m + 1), IsProbabilityMeasure (μ_j j) :=
      isProbabilityMeasure_betaCoordMeasure h2M
    have hprod_meas := measurable_prod_fin (m + 1)
    rw [betaProductMeasure_def, Measure.map_apply hprod_meas (measurableSet_singleton c)]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hmp := (measurePreserving_piFinSuccAbove μ_j 0).symm
    rw [← hmp.measure_preimage (hprod_meas (measurableSet_singleton c)).nullMeasurableSet]
    let μ_tail : Measure (Fin m → ℝ) := Measure.pi (fun i : Fin m ↦ μ_j i.succ)
    have hpre : e.symm ⁻¹' ((fun x : Fin (m + 1) → ℝ ↦ ∏ j : Fin (m + 1), x j) ⁻¹' {c}) =
        {p : ℝ × (Fin m → ℝ) | p.1 * (∏ i : Fin m, p.2 i) = c} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, e]
      rw [Fin.prod_univ_succ]
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hmeas_set : MeasurableSet {p : ℝ × (Fin m → ℝ) | p.1 * (∏ i : Fin m, p.2 i) = c} := by
      have hcont : Continuous (fun p : ℝ × (Fin m → ℝ) ↦ p.1 * (∏ i : Fin m, p.2 i)) := by
        fun_prop
      exact (isClosed_singleton.preimage hcont).measurableSet
    rw [hpre, Measure.prod_apply_symm hmeas_set]
    have hae_coord : ∀ i : Fin m, ∀ᵐ y : Fin m → ℝ ∂μ_tail,
        y i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦
      (measurePreserving_eval (fun k : Fin m ↦ μ_j k.succ) i).quasiMeasurePreserving.ae
        (ae_mem_Ioo_betaMeasure _ _)
    have hae_pos : ∀ᵐ y : Fin m → ℝ ∂μ_tail, 0 < ∏ i : Fin m, y i := by
      filter_upwards [ae_all_iff.mpr hae_coord] with y hy
      exact Finset.prod_pos fun i _ ↦ (hy i).1
    have hae_zero : ∀ᵐ y : Fin m → ℝ ∂μ_tail,
        μ_j 0 ((fun x₀ : ℝ ↦ (x₀, y)) ⁻¹'
          {p : ℝ × (Fin m → ℝ) | p.1 * (∏ i : Fin m, p.2 i) = c}) = 0 := by
      filter_upwards [hae_pos] with y hy
      have hfib : ((fun x₀ : ℝ ↦ (x₀, y)) ⁻¹'
          {p : ℝ × (Fin m → ℝ) | p.1 * (∏ i : Fin m, p.2 i) = c}) =
          {c / (∏ i : Fin m, y i)} := by
        ext x₀
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h ↦ eq_div_of_mul_eq hy.ne' h, fun h ↦ by rw [h, div_mul_cancel₀ _ hy.ne']⟩
      rw [hfib, measure_singleton]
    exact lintegral_eq_zero_of_ae_eq_zero hae_zero

/-- For $1 \le M$ and $2M \le T$, the topological support of `betaProductMeasure M T` is $[0, 1]$.
-/
theorem support_betaProductMeasure {M T : ℕ} (hM : 1 ≤ M) (h2M : 2 * M ≤ T) :
    (betaProductMeasure M T).support = Set.Icc (0 : ℝ) 1 := by
  let μ_j := betaCoordMeasure M T
  have : ∀ j : Fin M, IsProbabilityMeasure (μ_j j) :=
    isProbabilityMeasure_betaCoordMeasure h2M
  have hsupp_j : ∀ j : Fin M, (μ_j j).support = Set.Icc (0 : ℝ) 1 := fun j ↦
    support_betaMeasure
      (Nat.cast_pos.mpr (by have := j.2; omega))
      (Nat.cast_pos.mpr (by have := j.2; omega))
  apply Set.Subset.antisymm
  · intro y hy
    by_contra hnot
    rw [Measure.support_eq_forall_isOpen] at hy
    have hpos : 0 < (betaProductMeasure M T) (Set.Icc (0 : ℝ) 1)ᶜ :=
      hy (Set.Icc (0 : ℝ) 1)ᶜ hnot isClosed_Icc.isOpen_compl
    have hzero : (betaProductMeasure M T) (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
      (ae_iff.mp (ae_mem_Icc_betaProductMeasure h2M))
    exact hpos.ne' hzero
  · intro y hy
    rw [Measure.support_eq_forall_isOpen]
    intro U hyU hU
    let P : (Fin M → ℝ) → ℝ := fun x ↦ ∏ j : Fin M, x j
    have hP_cont : Continuous P := by fun_prop
    rw [betaProductMeasure_def, Measure.map_apply hP_cont.measurable hU.measurableSet]
    let j₀ : Fin M := ⟨0, hM⟩
    let z : Fin M → ℝ := fun j ↦ if j = j₀ then y else 1
    have hPz : P z = y := by
      dsimp [P, z]
      rw [Finset.prod_eq_single j₀]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact (h (Finset.mem_univ j₀)).elim
    have hz_mem : z ∈ P ⁻¹' U := by
      simp only [Set.mem_preimage, hPz, hyU]
    have hopen_pre : IsOpen (P ⁻¹' U) := hU.preimage hP_cont
    rw [isOpen_pi_iff] at hopen_pre
    obtain ⟨I, V, hV, hzV_sub⟩ := hopen_pre z hz_mem
    let W : Fin M → Set ℝ := fun j ↦ if j ∈ I then V j else Set.univ
    have hW_open : ∀ j : Fin M, IsOpen (W j) := fun j ↦ by
      dsimp [W]
      split_ifs with hj
      · exact (hV j hj).1
      · exact isOpen_univ
    have hzW : ∀ j : Fin M, z j ∈ W j := fun j ↦ by
      dsimp [W]
      split_ifs with hj
      · exact (hV j hj).2
      · trivial
    have hW_sub : Set.univ.pi W ⊆ P ⁻¹' U := by
      intro x hx
      apply hzV_sub
      intro j hj
      have hmem := hx j (Set.mem_univ j)
      dsimp [W] at hmem
      rwa [ite_eq_left (Finset.mem_coe.mp hj)] at hmem
    have hz_supp : ∀ j : Fin M, z j ∈ (μ_j j).support := fun j ↦ by
      rw [hsupp_j j]
      dsimp [z]
      split_ifs
      · exact hy
      · exact ⟨zero_le_one, le_rfl⟩
    have hW_pos : ∀ j : Fin M, 0 < μ_j j (W j) := fun j ↦ by
      have hmem := hz_supp j
      rw [Measure.support_eq_forall_isOpen] at hmem
      exact hmem (W j) (hzW j) (hW_open j)
    have hpi_ne : (Measure.pi μ_j) (Set.univ.pi W) ≠ 0 := by
      rw [Measure.pi_pi]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hW_pos j).ne'
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpi_ne) (measure_mono hW_sub)

/-- For $2M \le T$, `chordalProductCDF M T` coincides with
`ProbabilityTheory.cdf (betaProductMeasure M T)`. -/
theorem chordalProductCDF_eq_cdf {M T : ℕ} (h2M : 2 * M ≤ T) :
    chordalProductCDF M T = ProbabilityTheory.cdf (betaProductMeasure M T) := by
  have : IsProbabilityMeasure (betaProductMeasure M T) :=
    isProbabilityMeasure_betaProductMeasure h2M
  ext δ
  rw [ProbabilityTheory.cdf_eq_real, chordalProductCDF_def]

/-- For $1 \le M$ and $2M \le T$, `chordalProductCDF M T` is continuous on $\mathbb{R}$. -/
theorem continuous_chordalProductCDF {M T : ℕ} (hM : 1 ≤ M) (h2M : 2 * M ≤ T) :
    Continuous (chordalProductCDF M T) := by
  have : IsProbabilityMeasure (betaProductMeasure M T) :=
    isProbabilityMeasure_betaProductMeasure h2M
  have : NullSingletonClass (betaProductMeasure M T) :=
    nullSingletonClass_betaProductMeasure hM h2M
  rw [chordalProductCDF_eq_cdf h2M]
  exact MeasureTheory.Measure.continuous_cdf_of_noAtoms (betaProductMeasure M T)

/-- For $1 \le M$ and $2M \le T$, `chordalProductCDF M T` is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn_chordalProductCDF {M T : ℕ} (hM : 1 ≤ M) (h2M : 2 * M ≤ T) :
    StrictMonoOn (chordalProductCDF M T) (Set.Icc (0 : ℝ) 1) := by
  have : IsProbabilityMeasure (betaProductMeasure M T) :=
    isProbabilityMeasure_betaProductMeasure h2M
  rw [chordalProductCDF_eq_cdf h2M]
  exact MeasureTheory.Measure.strictMonoOn_cdf_of_subset_support (betaProductMeasure M T)
    ordConnected_Icc (by rw [support_betaProductMeasure hM h2M])

/-- For $1 \le M$ and $2M \le T$, `chordalProductCDF M T δ = 0` for all $\delta \le 0$. -/
theorem chordalProductCDF_eq_zero_of_nonpos {M T : ℕ} (hM : 1 ≤ M) (h2M : 2 * M ≤ T)
    {δ : ℝ} (hδ : δ ≤ 0) :
    chordalProductCDF M T δ = 0 := by
  have : IsProbabilityMeasure (betaProductMeasure M T) :=
    isProbabilityMeasure_betaProductMeasure h2M
  rw [chordalProductCDF_eq_cdf h2M]
  refine MeasureTheory.Measure.cdf_eq_zero_of_ae_lt (betaProductMeasure M T) ?_
  filter_upwards [ae_mem_Ioo_betaProductMeasure hM h2M] with y hy
  exact lt_of_le_of_lt hδ hy.1

@[simp]
theorem chordalProductCDF_zero {M T : ℕ} (hM : 1 ≤ M) (h2M : 2 * M ≤ T) :
    chordalProductCDF M T 0 = 0 :=
  chordalProductCDF_eq_zero_of_nonpos hM h2M le_rfl

/-- For $2M \le T$, `chordalProductCDF M T δ = 1` for all $\delta \ge 1$. -/
theorem chordalProductCDF_eq_one_of_one_le {M T : ℕ} (h2M : 2 * M ≤ T)
    {δ : ℝ} (hδ : 1 ≤ δ) :
    chordalProductCDF M T δ = 1 := by
  have : IsProbabilityMeasure (betaProductMeasure M T) :=
    isProbabilityMeasure_betaProductMeasure h2M
  rw [chordalProductCDF_eq_cdf h2M]
  refine MeasureTheory.Measure.cdf_eq_one_of_ae_le (betaProductMeasure M T) ?_
  filter_upwards [ae_mem_Icc_betaProductMeasure h2M] with y hy
  exact hy.2.trans hδ

@[simp]
theorem chordalProductCDF_one {M T : ℕ} (h2M : 2 * M ≤ T) :
    chordalProductCDF M T 1 = 1 :=
  chordalProductCDF_eq_one_of_one_le h2M le_rfl

/-- For $1 \le M$, $2M \le T$, and $\delta \in (0, 1)$, $0 < F_M(\delta; T) < 1$. -/
theorem chordalProductCDF_mem_Ioo {M T : ℕ} (hM : 1 ≤ M) (h2M : 2 * M ≤ T)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    chordalProductCDF M T δ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hmono := strictMonoOn_chordalProductCDF hM h2M
  constructor
  · rw [← chordalProductCDF_zero hM h2M]
    exact hmono ⟨le_rfl, zero_le_one⟩ ⟨hδ.1.le, hδ.2.le⟩ hδ.1
  · rw [← chordalProductCDF_one h2M]
    exact hmono ⟨hδ.1.le, hδ.2.le⟩ ⟨zero_le_one, le_rfl⟩ hδ.2

/-- For $1 \le M$, $2M \le T$, and any target probability $y \in [0, 1]$, there exists a unique
$\delta \in [0, 1]$ such that $F_M(\delta; T) = y$. -/
theorem existsUnique_chordalProductCDF_eq {M T : ℕ} (hM : 1 ≤ M) (h2M : 2 * M ≤ T)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∃! δ : ℝ, δ ∈ Set.Icc (0 : ℝ) 1 ∧ chordalProductCDF M T δ = y := by
  have hcont : ContinuousOn (chordalProductCDF M T) (Set.Icc (0 : ℝ) 1) :=
    (continuous_chordalProductCDF hM h2M).continuousOn
  have hmono := strictMonoOn_chordalProductCDF hM h2M
  have himg : Set.Icc (0 : ℝ) 1 ⊆ chordalProductCDF M T '' Set.Icc (0 : ℝ) 1 := by
    have h0 := chordalProductCDF_zero hM h2M
    have h1 := chordalProductCDF_one h2M
    simpa [h0, h1] using intermediate_value_Icc zero_le_one hcont
  obtain ⟨δ, hδ_mem, hδ_eq⟩ := himg hy
  refine ⟨δ, ⟨hδ_mem, hδ_eq⟩, fun δ' ⟨hδ'_mem, hδ'_eq⟩ ↦ ?_⟩
  exact hmono.injOn hδ'_mem hδ_mem (hδ'_eq.trans hδ_eq.symm)

/-- For $1 \le M$, $2M \le T$, and $K \ge 2$, the Gilbert–Varshamov equation
$F_M(\delta; T) = 1 / K$ has a unique solution $\delta \in [0, 1]$. -/
theorem existsUnique_chordalProductCDF_eq_inv {M T K : ℕ} (hM : 1 ≤ M) (h2M : 2 * M ≤ T)
    (hK : 2 ≤ K) :
    ∃! δ : ℝ, δ ∈ Set.Icc (0 : ℝ) 1 ∧ chordalProductCDF M T δ = 1 / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_gt_one : (1 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hy : 1 / (K : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hK_pos).mpr hK_gt_one.le⟩
  exact existsUnique_chordalProductCDF_eq hM h2M hy

/-! ### 2. Section 4 Proof of Corollary 3 (`Gilbert.tex:208, 210, 444–454`): Closed and Open
Chordal-Product Balls -/

/-- The chordal-product sublevel closed ball
$$\{W \in \mathbb{G}r(M, \mathbb{C}^T) \mid \mathrm{chordalProduct}(V_0, W) \le \delta\}$$
around $V_0 \in \mathbb{G}r(M, \mathbb{C}^T)$. -/
def chordalProductClosedBall {M T : ℕ} (V₀ : finiteGrassmannian ℂ M T) (δ : ℝ) :
    Set (finiteGrassmannian ℂ M T) :=
  {W : finiteGrassmannian ℂ M T | chordalProduct V₀ W ≤ δ}

/-- The chordal-product strict sublevel open ball
$$\{W \in \mathbb{G}r(M, \mathbb{C}^T) \mid \mathrm{chordalProduct}(V_0, W) < \delta\}$$
around $V_0 \in \mathbb{G}r(M, \mathbb{C}^T)$. -/
def chordalProductOpenBall {M T : ℕ} (V₀ : finiteGrassmannian ℂ M T) (δ : ℝ) :
    Set (finiteGrassmannian ℂ M T) :=
  {W : finiteGrassmannian ℂ M T | chordalProduct V₀ W < δ}

lemma measurableSet_chordalProductClosedBall {M T : ℕ} (V₀ : finiteGrassmannian ℂ M T) (δ : ℝ) :
    MeasurableSet (chordalProductClosedBall V₀ δ) :=
  (continuous_chordalProduct_right V₀).measurable measurableSet_Iic

lemma isOpen_chordalProductOpenBall {M T : ℕ} (V₀ : finiteGrassmannian ℂ M T) (δ : ℝ) :
    IsOpen (chordalProductOpenBall V₀ δ) :=
  isOpen_Iio.preimage (continuous_chordalProduct_right V₀)

lemma measurableSet_chordalProductOpenBall {M T : ℕ} (V₀ : finiteGrassmannian ℂ M T) (δ : ℝ) :
    MeasurableSet (chordalProductOpenBall V₀ δ) :=
  (isOpen_chordalProductOpenBall V₀ δ).measurableSet

/-- For any center $V_0 \in \mathbb{G}r(M, \mathbb{C}^T)$ with $2M \le T$, the normalized Haar
volume of `chordalProductClosedBall V₀ δ` is independent of $V_0$ and equals
$F_M(\delta; T) = \mathrm{chordalProductCDF}(M, T, \delta)$. -/
theorem measureReal_chordalProductClosedBall_eq_cdf {M T : ℕ} (h2M : 2 * M ≤ T)
    (V₀ : finiteGrassmannian ℂ M T) (δ : ℝ) :
    (grassmannianHaarProb (le_of_two_mul_le h2M)).real (chordalProductClosedBall V₀ δ) =
      chordalProductCDF M T δ :=
  measureReal_chordalProduct_le_eq_chordalProductCDF h2M V₀ δ

/-- By atomlessness of `betaProductMeasure M T`, the open ball `chordalProductOpenBall V₀ δ` has
the same Haar volume $F_M(\delta; T)$ as the closed ball `chordalProductClosedBall V₀ δ`. -/
theorem measureReal_chordalProductOpenBall_eq_cdf {M T : ℕ} (hM : 1 ≤ M) (h2M : 2 * M ≤ T)
    (V₀ : finiteGrassmannian ℂ M T) (δ : ℝ) :
    (grassmannianHaarProb (le_of_two_mul_le h2M)).real (chordalProductOpenBall V₀ δ) =
      chordalProductCDF M T δ := by
  have : NullSingletonClass (betaProductMeasure M T) :=
    nullSingletonClass_betaProductMeasure hM h2M
  have hpush := map_chordalProduct_grassmannianHaarProb_eq_betaProductMeasure h2M V₀
  have hpre : chordalProductOpenBall V₀ δ = chordalProduct V₀ ⁻¹' Set.Iio δ := rfl
  rw [hpre, Measure.real,
    ← Measure.map_apply (continuous_chordalProduct_right V₀).measurable measurableSet_Iio,
    hpush, measure_congr Iio_ae_eq_Iic, ← Measure.real, ← chordalProductCDF_def]

/-- **Union-Volume Bound**: for any $G$-point family
$X : \mathrm{Fin} G \to \mathbb{G}r(M, \mathbb{C}^T)$ with $2M \le T$,
$$\mu_{\mathrm{Gr}}\left(\bigcup_{i=1}^G \{A \in \mathbb{G}r(M, \mathbb{C}^T) \mid
  \mathrm{chordalProduct}(X_i, A) \le \delta\}\right) \le G \cdot F_M(\delta; T).$$ -/
theorem measureReal_iUnion_chordalProductClosedBall_le {M T G : ℕ} (h2M : 2 * M ≤ T)
    (X : Fin G → finiteGrassmannian ℂ M T) (δ : ℝ) :
    (grassmannianHaarProb (le_of_two_mul_le h2M)).real
        (⋃ i : Fin G, chordalProductClosedBall (X i) δ) ≤
      (G : ℝ) * chordalProductCDF M T δ := by
  have hunion : (⋃ i : Fin G, chordalProductClosedBall (X i) δ) =
      ⋃ i ∈ (Finset.univ : Finset (Fin G)), chordalProductClosedBall (X i) δ := by
    simp
  rw [hunion]
  calc (grassmannianHaarProb (le_of_two_mul_le h2M)).real
        (⋃ i ∈ (Finset.univ : Finset (Fin G)), chordalProductClosedBall (X i) δ)
      ≤ ∑ i ∈ (Finset.univ : Finset (Fin G)),
          (grassmannianHaarProb (le_of_two_mul_le h2M)).real (chordalProductClosedBall (X i) δ) :=
        MeasureTheory.measureReal_biUnion_finset_le Finset.univ
          (fun i ↦ chordalProductClosedBall (X i) δ)
    _ = ∑ _i ∈ (Finset.univ : Finset (Fin G)), chordalProductCDF M T δ := by
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        exact measureReal_chordalProductClosedBall_eq_cdf h2M (X i) δ
    _ = (G : ℝ) * chordalProductCDF M T δ := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- **Inductive Extension Step**: if $G \cdot F_M(\delta; T) < 1$ and $2M \le T$, then for any
$G$ subspaces $X_1, \dots, X_G \in \mathbb{G}r(M, \mathbb{C}^T)$, there exists
$A \in \mathbb{G}r(M, \mathbb{C}^T)$ such that $\mathrm{chordalProduct}(X_i, A) > \delta$
for all $i$. -/
theorem exists_chordalProduct_gt_of_mul_cdf_lt_one {M T G : ℕ} (h2M : 2 * M ≤ T)
    (X : Fin G → finiteGrassmannian ℂ M T) {δ : ℝ}
    (hG : (G : ℝ) * chordalProductCDF M T δ < 1) :
    ∃ A : finiteGrassmannian ℂ M T, ∀ i : Fin G, δ < chordalProduct (X i) A := by
  by_contra! h_all
  have huniv : Set.univ = ⋃ i : Fin G, chordalProductClosedBall (X i) δ := by
    ext A
    simp only [Set.mem_univ, Set.mem_iUnion, chordalProductClosedBall, Set.mem_ofPred_eq,
      true_iff]
    exact h_all A
  have h1 : (1 : ℝ) =
      (grassmannianHaarProb (le_of_two_mul_le h2M)).real
        (⋃ i : Fin G, chordalProductClosedBall (X i) δ) := by
    rw [← huniv, MeasureTheory.probReal_univ]
  have hle := measureReal_iUnion_chordalProductClosedBall_le h2M X δ
  linarith

/-- **Gilbert–Varshamov Greedy Code Existence**: if $2M \le T$ and $(K - 1) F_M(\delta; T) < 1$
(with natural subtraction $K - 1$), then there exists a Grassmannian code
$X : \mathrm{Fin} K \to \mathbb{G}r(M, \mathbb{C}^T)$ of cardinality $K$ such that
$\mathrm{chordalProduct}(X_i, X_j) > \delta$ for all $i \ne j$. -/
theorem exists_code_chordalProduct_gt_of_pred_mul_cdf_lt_one {M T : ℕ} (h2M : 2 * M ≤ T)
    {δ : ℝ} : ∀ (K : ℕ), ((K - 1 : ℕ) : ℝ) * chordalProductCDF M T δ < 1 →
      ∃ X : Fin K → finiteGrassmannian ℂ M T,
        ∀ i j : Fin K, i ≠ j → δ < chordalProduct (X i) (X j)
  | 0, _ => ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  | G + 1, hG => by
    have hcdf_nonneg : 0 ≤ chordalProductCDF M T δ := MeasureTheory.measureReal_nonneg
    have hG' : ((G - 1 : ℕ) : ℝ) * chordalProductCDF M T δ < 1 := by
      have hle : ((G - 1 : ℕ) : ℝ) ≤ (G : ℝ) := by
        exact_mod_cast Nat.sub_le G 1
      have hmul : ((G - 1 : ℕ) : ℝ) * chordalProductCDF M T δ ≤
          (G : ℝ) * chordalProductCDF M T δ :=
        mul_le_mul_of_nonneg_right hle hcdf_nonneg
      simpa using lt_of_le_of_lt hmul hG
    obtain ⟨X₀, hX₀⟩ := exists_code_chordalProduct_gt_of_pred_mul_cdf_lt_one h2M G hG'
    obtain ⟨A, hA⟩ := exists_chordalProduct_gt_of_mul_cdf_lt_one h2M X₀ (by simpa using hG)
    refine ⟨Fin.snoc X₀ A, fun i j hij ↦ ?_⟩
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact (hij rfl).elim
      | cast j₀ =>
        rw [Fin.snoc_last, Fin.snoc_castSucc, chordalProduct_comm]
        exact hA j₀
    | cast i₀ =>
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_castSucc, Fin.snoc_last]
        exact hA i₀
      | cast j₀ =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hX₀ i₀ j₀ (fun h ↦ hij (by rw [h]))

private lemma injective_and_disjoint_of_forall_pos_chordalProduct {M T K : ℕ} (hM : 1 ≤ M)
    {X : Fin K → finiteGrassmannian ℂ M T}
    (hpos : ∀ i j : Fin K, i ≠ j → 0 < chordalProduct (X i) (X j)) :
    Function.Injective X ∧
      ∀ i j : Fin K, i ≠ j → Disjoint (X i).toEuclidean (X j).toEuclidean := by
  refine ⟨fun i j hX ↦ by_contra fun hij ↦ ?_,
    fun i j hij ↦ (chordalProduct_pos_iff (X i) (X j)).mp (hpos i j hij)⟩
  have hlt := hpos i j hij
  rw [hX, chordalProduct_self_of_pos hM] at hlt
  exact lt_irrefl 0 hlt

/-- **Gilbert–Varshamov Lower Bound (CDF Inequality Form)**:
for $1 \le M$, $2M \le T$, any $K \ge 1$, and any $\delta \in \mathbb{R}$ satisfying
$F_M(\delta; T) \le 1 / K$, there exists an injective code
$X : \mathrm{Fin} K \to \mathbb{G}r(M, \mathbb{C}^T)$ of cardinality $K$ whose distinct codewords
have trivial intersections ($\mathrm{Disjoint}(X_i, X_j)$) and satisfy
$\det(I_M - X_i^H X_j X_j^H X_i) \ge \delta$ for all $i \ne j$. -/
theorem gilbertVarshamov_of_cdf_le_inv {M T K : ℕ} (hM : 1 ≤ M) (h2M : 2 * M ≤ T) (hK : 1 ≤ K)
    {δ : ℝ} (hδ : chordalProductCDF M T δ ≤ 1 / (K : ℝ)) :
    ∃ X : Fin K → finiteGrassmannian ℂ M T,
      Function.Injective X ∧
      ∀ i j : Fin K, i ≠ j →
        Disjoint (X i).toEuclidean (X j).toEuclidean ∧ δ ≤ chordalProduct (X i) (X j) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hpred : ((K - 1 : ℕ) : ℝ) < (K : ℝ) := by
    exact_mod_cast Nat.sub_lt hK Nat.one_pos
  have hδ₀ : chordalProductCDF M T (max δ 0) ≤ 1 / (K : ℝ) := by
    rcases le_or_gt δ 0 with hle | hgt
    · rw [max_eq_right hle, chordalProductCDF_zero hM h2M]
      exact (chordalProductCDF_eq_zero_of_nonpos hM h2M hle).symm.trans_le hδ
    · rwa [max_eq_left hgt.le]
  have hlt : ((K - 1 : ℕ) : ℝ) * chordalProductCDF M T (max δ 0) < 1 := by
    calc ((K - 1 : ℕ) : ℝ) * chordalProductCDF M T (max δ 0)
        ≤ ((K - 1 : ℕ) : ℝ) * (1 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hδ₀ (Nat.cast_nonneg _)
      _ = ((K - 1 : ℕ) : ℝ) / (K : ℝ) := mul_one_div _ _
      _ < 1 := (div_lt_one hK_pos).mpr hpred
  obtain ⟨X, hX⟩ := exists_code_chordalProduct_gt_of_pred_mul_cdf_lt_one h2M K hlt
  have hpos : ∀ i j : Fin K, i ≠ j → 0 < chordalProduct (X i) (X j) := fun i j hij ↦
    lt_of_le_of_lt (le_max_right δ 0) (hX i j hij)
  have ⟨hinj, hdisj⟩ := injective_and_disjoint_of_forall_pos_chordalProduct hM hpos
  exact ⟨X, hinj, fun i j hij ↦
    ⟨hdisj i j hij, (le_max_left δ 0).trans (hX i j hij).le⟩⟩

theorem gilbertVarshamov_of_cdf_eq_inv {M T K : ℕ} (hM : 1 ≤ M) (h2M : 2 * M ≤ T) (hK : 2 ≤ K)
    {δ : ℝ} (hδ : chordalProductCDF M T δ = 1 / (K : ℝ)) :
    ∃ X : Fin K → finiteGrassmannian ℂ M T,
      Function.Injective X ∧
      ∀ i j : Fin K, i ≠ j →
        Disjoint (X i).toEuclidean (X j).toEuclidean ∧ δ ≤ chordalProduct (X i) (X j) :=
  gilbertVarshamov_of_cdf_le_inv hM h2M (by omega) hδ.le

/-- **Gilbert–Varshamov Lower Bound (Unique $\delta$ and Code Existence)**:
for $1 \le M$, $2M \le T$, and any fixed $K \ge 2$, there exists a unique solution
$\delta \in [0, 1]$ to $F_M(\delta; T) = 1 / K$, and for this $\delta$ there exists an injective
code $X : \mathrm{Fin} K \to \mathbb{G}r(M, \mathbb{C}^T)$ of cardinality $K$ with pairwise
trivial intersections such that $\det(I_M - X_i^H X_j X_j^H X_i) \ge \delta$ for all $i \ne j$. -/
theorem gilbertVarshamov_existsUnique_delta_and_code {M T K : ℕ} (hM : 1 ≤ M) (h2M : 2 * M ≤ T)
    (hK : 2 ≤ K) :
    ∃! δ : ℝ, δ ∈ Set.Icc (0 : ℝ) 1 ∧ chordalProductCDF M T δ = 1 / (K : ℝ) ∧
      ∃ X : Fin K → finiteGrassmannian ℂ M T,
        Function.Injective X ∧
        ∀ i j : Fin K, i ≠ j →
          Disjoint (X i).toEuclidean (X j).toEuclidean ∧ δ ≤ chordalProduct (X i) (X j) := by
  obtain ⟨δ, ⟨hδ_mem, hδ_eq⟩, huniq⟩ := existsUnique_chordalProductCDF_eq_inv hM h2M hK
  refine ⟨δ, ⟨hδ_mem, hδ_eq, gilbertVarshamov_of_cdf_eq_inv hM h2M hK hδ_eq⟩, ?_⟩
  intro δ' ⟨hδ'_mem, hδ'_eq, _⟩
  exact huniq δ' ⟨hδ'_mem, hδ'_eq⟩

/-- **Gilbert–Varshamov Lower Bound (Cardinality Lower Bound)**:
for $1 \le M$, $2M \le T$, and any $\delta \in \mathbb{R}$ with $F_M(\delta; T) > 0$, there
exists an injective code of cardinality $K \ge 1 / F_M(\delta; T)$ in
$\mathbb{G}r(M, \mathbb{C}^T)$ with pairwise trivial intersections satisfying
$\det(I_M - X_i^H X_j X_j^H X_i) \ge \delta$ for all $i \ne j$. -/
theorem gilbertVarshamov_exists_card_ge_inv_cdf {M T : ℕ} (hM : 1 ≤ M) (h2M : 2 * M ≤ T)
    {δ : ℝ} (hF_pos : 0 < chordalProductCDF M T δ) :
    ∃ (K : ℕ) (X : Fin K → finiteGrassmannian ℂ M T),
      1 / chordalProductCDF M T δ ≤ (K : ℝ) ∧
        Function.Injective X ∧
        ∀ i j : Fin K, i ≠ j →
          Disjoint (X i).toEuclidean (X j).toEuclidean ∧ δ ≤ chordalProduct (X i) (X j) := by
  have hδ_pos : 0 < δ := by
    by_contra! hle
    have hz := chordalProductCDF_eq_zero_of_nonpos hM h2M hle
    linarith
  let K : ℕ := ⌈1 / chordalProductCDF M T δ⌉₊
  have hK_ge : 1 / chordalProductCDF M T δ ≤ (K : ℝ) := Nat.le_ceil _
  have hK_pos : 1 ≤ K := by
    have : 0 < 1 / chordalProductCDF M T δ := one_div_pos.mpr hF_pos
    exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr this)
  have hK_sub : ((K - 1 : ℕ) : ℝ) < 1 / chordalProductCDF M T δ := by
    rw [Nat.cast_sub hK_pos, Nat.cast_one]
    have hlt_add : (K : ℝ) < 1 / chordalProductCDF M T δ + 1 :=
      Nat.ceil_lt_add_one (one_div_nonneg.mpr hF_pos.le)
    linarith
  have hlt : ((K - 1 : ℕ) : ℝ) * chordalProductCDF M T δ < 1 :=
    (lt_div_iff₀ hF_pos).mp (by simpa [one_div] using hK_sub)
  obtain ⟨X, hX⟩ := exists_code_chordalProduct_gt_of_pred_mul_cdf_lt_one h2M K hlt
  have hpos : ∀ i j : Fin K, i ≠ j → 0 < chordalProduct (X i) (X j) := fun i j hij ↦
    lt_trans hδ_pos (hX i j hij)
  have ⟨hinj, hdisj⟩ := injective_and_disjoint_of_forall_pos_chordalProduct hM hpos
  exact ⟨K, X, hK_ge, hinj, fun i j hij ↦ ⟨hdisj i j hij, (hX i j hij).le⟩⟩

/-! ### 3. Overlapping Open Balls and Strict Lower Bound $K > 1 / F_M(\delta; T)$ -/

/-- Every nonempty open set in $\mathbb{G}r(M, \mathbb{C}^T)$ has strictly positive Haar measure
under `grassmannianHaarProb hMT`, by compactness of $\mathbb{G}r(M, \mathbb{C}^T)$ and transitive
unitary invariance of `grassmannianHaarProb hMT`. -/
theorem measureReal_pos_of_isOpen_nonempty {M T : ℕ} (hMT : M ≤ T)
    {U : Set (finiteGrassmannian ℂ M T)} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < (grassmannianHaarProb hMT).real U := by
  obtain ⟨x₀, hx₀⟩ := hne
  let V : Matrix.unitaryGroup (Fin T) ℂ → Set (finiteGrassmannian ℂ M T) :=
    fun g ↦ (fun y : finiteGrassmannian ℂ M T ↦ g • y) ⁻¹' U
  have hV_open : ∀ g, IsOpen (V g) := fun g ↦ hU.preimage (continuous_const_smul g)
  have hcover : Set.univ ⊆ ⋃ g : Matrix.unitaryGroup (Fin T) ℂ, V g := by
    intro y _
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Matrix.unitaryGroup (Fin T) ℂ) y x₀
    refine Set.mem_iUnion.mpr ⟨g, ?_⟩
    change g • y ∈ U
    rwa [hg]
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hV_open hcover
  have hV_meas : ∀ g, (grassmannianHaarProb hMT).real (V g) =
      (grassmannianHaarProb hMT).real U := fun g ↦ by
    unfold Measure.real V
    rw [(measurePreserving_unitary_smul_grassmannianHaarProb hMT g).measure_preimage
      hU.measurableSet.nullMeasurableSet]
  by_contra! hle
  have hzero : (grassmannianHaarProb hMT).real U = 0 :=
    le_antisymm hle MeasureTheory.measureReal_nonneg
  have huniv_le : (1 : ℝ) ≤ ∑ g ∈ s, (grassmannianHaarProb hMT).real (V g) := by
    calc (1 : ℝ) = (grassmannianHaarProb hMT).real Set.univ := MeasureTheory.probReal_univ.symm
      _ ≤ (grassmannianHaarProb hMT).real (⋃ g ∈ s, V g) :=
          MeasureTheory.measureReal_mono hs (measure_ne_top _ _)
      _ ≤ ∑ g ∈ s, (grassmannianHaarProb hMT).real (V g) :=
          MeasureTheory.measureReal_biUnion_finset_le s V
  have hsum_zero : ∑ g ∈ s, (grassmannianHaarProb hMT).real (V g) = 0 :=
    Finset.sum_eq_zero fun g _ ↦ by rw [hV_meas g, hzero]
  linarith

/-- Continuity of `affineChartGrassmannian hMT`. -/
lemma continuous_affineChartGrassmannian {M T : ℕ} (hMT : M ≤ T) :
    Continuous (affineChartGrassmannian hMT) := by
  refine TauCeti.finiteGrassmannian.continuous_frameSpan.comp (Continuous.subtype_mk ?_ _)
  refine continuous_pi fun j ↦ continuous_pi fun i ↦ ?_
  simp_rw [Matrix.col_apply, affineChartFrameMatrix_apply]
  cases (rowSplitEquiv T M hMT).symm i with
  | inl _ =>
    exact continuous_const
  | inr k =>
    exact (continuous_apply j).comp (continuous_apply k)

/-- For $1 \le M$, $2M \le T$, and $\delta \in (0, 1)$, there exist two subspaces
$X_0, X_1 \in \mathbb{G}r(M, \mathbb{C}^T)$ with
$\mathrm{chordalProduct}(X_0, X_1) \ge \delta$ whose open $\delta$-balls have nonempty
intersection (and hence strictly positive Haar measure intersection). -/
lemma exists_pair_chordalProduct_ge_and_openBall_inter_nonempty {M T : ℕ} (hM : 1 ≤ M)
    (h2M : 2 * M ≤ T) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ X₀ X₁ : finiteGrassmannian ℂ M T,
      δ ≤ chordalProduct X₀ X₁ ∧
        (chordalProductOpenBall X₀ δ ∩ chordalProductOpenBall X₁ δ).Nonempty := by
  let hMT : M ≤ T := le_of_two_mul_le h2M
  let X₀ : finiteGrassmannian ℂ M T := affineChartGrassmannian hMT 0
  have hcdf_lt : chordalProductCDF M T δ < 1 := (chordalProductCDF_mem_Ioo hM h2M hδ).2
  have hex_gt : ∃ A₂ : Matrix (Fin (T - M)) (Fin M) ℂ,
      δ < chordalProduct X₀ (affineChartGrassmannian hMT A₂) := by
    by_contra! hall
    have hprob : (grassmannianHaarProb hMT).real (chordalProductClosedBall X₀ δ) = 1 := by
      have hcompl_zero : (grassmannianHaarProb hMT) (chordalProductClosedBall X₀ δ)ᶜ = 0 := by
        rw [← map_affineChartGrassmannian_withDensity_eq_grassmannianHaarProb hMT,
          Measure.map_apply (continuous_affineChartGrassmannian hMT).measurable
            (measurableSet_chordalProductClosedBall X₀ δ).compl]
        have hempty : affineChartGrassmannian hMT ⁻¹' (chordalProductClosedBall X₀ δ)ᶜ = ∅ := by
          ext A
          simp only [Set.mem_preimage, Set.mem_compl_iff, chordalProductClosedBall,
            Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
          exact hall A
        rw [hempty, measure_empty]
      have hae : chordalProductClosedBall X₀ δ =ᵐ[grassmannianHaarProb hMT] Set.univ :=
        ae_eq_univ.mpr hcompl_zero
      rw [MeasureTheory.measureReal_congr hae, MeasureTheory.probReal_univ]
    rw [measureReal_chordalProductClosedBall_eq_cdf h2M X₀ δ] at hprob
    linarith
  obtain ⟨A₂, hA₂⟩ := hex_gt
  let γ : ℝ → finiteGrassmannian ℂ M T :=
    fun t ↦ affineChartGrassmannian hMT ((t : ℂ) • A₂)
  have hγ_cont : Continuous γ :=
    (continuous_affineChartGrassmannian hMT).comp
      (Complex.continuous_ofReal.smul continuous_const)
  let h : ℝ → ℝ := fun t ↦ chordalProduct X₀ (γ t)
  have hh_cont : Continuous h := (continuous_chordalProduct_right X₀).comp hγ_cont
  have hh0 : h 0 = 0 := by
    dsimp [h, γ]
    rw [zero_smul]
    exact chordalProduct_self_of_pos hM X₀
  have hh1 : δ < h 1 := by
    dsimp [h, γ]
    simpa using hA₂
  let S : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | δ ≤ h t}
  have hS_compact : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_Ici.preimage hh_cont)
  have hS_ne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, hh1.le⟩
  let t₁ : ℝ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_compact.sInf_mem hS_ne
  have ht₁_pos : 0 < t₁ := by
    refine lt_of_le_of_ne ht₁_mem.1.1 (fun h0 ↦ ?_)
    have hle0 : δ ≤ h t₁ := ht₁_mem.2
    rw [← h0, hh0] at hle0
    linarith [hδ.1]
  let X₁ : finiteGrassmannian ℂ M T := γ t₁
  have hX₀X₁ : δ ≤ chordalProduct X₀ X₁ := ht₁_mem.2
  have hX₁_cont : Continuous (fun t : ℝ ↦ chordalProduct X₁ (γ t)) :=
    (continuous_chordalProduct_right X₁).comp hγ_cont
  have hX₁_t₁ : chordalProduct X₁ (γ t₁) < δ := by
    change chordalProduct X₁ X₁ < δ
    rw [chordalProduct_self_of_pos hM X₁]
    exact hδ.1
  have hopen_X₁ : IsOpen {t : ℝ | chordalProduct X₁ (γ t) < δ} :=
    isOpen_Iio.preimage hX₁_cont
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp hopen_X₁ t₁ hX₁_t₁
  let t : ℝ := max 0 (t₁ - ε / 2)
  have ht_nonneg : 0 ≤ t := le_max_left 0 _
  have ht_lt_t₁ : t < t₁ := max_lt ht₁_pos (by linarith)
  have ht_le_one : t ≤ 1 := ht_lt_t₁.le.trans ht₁_mem.1.2
  have ht_notMem : t ∉ S := notMem_of_lt_csInf ht_lt_t₁ hS_compact.bddBelow
  have hht_lt : h t < δ := by
    by_contra! hge
    exact ht_notMem ⟨⟨ht_nonneg, ht_le_one⟩, hge⟩
  have ht_dist : dist t t₁ < ε := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt_t₁)]
    have : t₁ - ε / 2 ≤ t := le_max_right 0 _
    linarith
  have hX₁_t : chordalProduct X₁ (γ t) < δ := hε_ball ht_dist
  exact ⟨X₀, X₁, hX₀X₁, ⟨γ t, hht_lt, hX₁_t⟩⟩

/-- **Strict Gilbert–Varshamov Lower Bound ($K > 1 / F_M(\delta; T)$)**:
for $1 \le M$, $2M \le T$, and any $\delta \in (0, 1)$, there exists an injective code
$X : \mathrm{Fin} K \to \mathbb{G}r(M, \mathbb{C}^T)$ of cardinality $K > 1 / F_M(\delta; T)$
with pairwise trivial intersections such that $\det(I_M - X_i^H X_j X_j^H X_i) \ge \delta$ for
all $i \ne j$. -/
theorem gilbertVarshamov_exists_card_gt_inv_cdf {M T : ℕ} (hM : 1 ≤ M) (h2M : 2 * M ≤ T)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (K : ℕ) (X : Fin K → finiteGrassmannian ℂ M T),
      1 / chordalProductCDF M T δ < (K : ℝ) ∧
        Function.Injective X ∧
        ∀ i j : Fin K, i ≠ j →
          Disjoint (X i).toEuclidean (X j).toEuclidean ∧ δ ≤ chordalProduct (X i) (X j) := by
  let hMT : M ≤ T := le_of_two_mul_le h2M
  have hF_mem := chordalProductCDF_mem_Ioo hM h2M hδ
  have hF_pos : 0 < chordalProductCDF M T δ := hF_mem.1
  let N : ℕ := ⌊1 / chordalProductCDF M T δ⌋₊
  let K : ℕ := N + 1
  have hK_gt : 1 / chordalProductCDF M T δ < (K : ℝ) := by
    dsimp [K, N]
    push_cast
    exact Nat.lt_floor_add_one _
  have hN_le : (N : ℝ) ≤ 1 / chordalProductCDF M T δ :=
    Nat.floor_le (one_div_nonneg.mpr hF_pos.le)
  have hNF_le_one : (N : ℝ) * chordalProductCDF M T δ ≤ 1 :=
    (le_div_iff₀ hF_pos).mp hN_le
  obtain ⟨X₀, X₁, hX₀X₁, h_inter_ne⟩ :=
    exists_pair_chordalProduct_ge_and_openBall_inter_nonempty hM h2M hδ
  have h_inter_open : IsOpen (chordalProductOpenBall X₀ δ ∩ chordalProductOpenBall X₁ δ) :=
    (isOpen_chordalProductOpenBall X₀ δ).inter (isOpen_chordalProductOpenBall X₁ δ)
  have h_inter_pos : 0 < (grassmannianHaarProb hMT).real
      (chordalProductOpenBall X₀ δ ∩ chordalProductOpenBall X₁ δ) :=
    measureReal_pos_of_isOpen_nonempty hMT h_inter_open h_inter_ne
  have h_union_two : (grassmannianHaarProb hMT).real
      (chordalProductOpenBall X₀ δ ∪ chordalProductOpenBall X₁ δ) <
      2 * chordalProductCDF M T δ := by
    have hadd := MeasureTheory.measureReal_union_add_inter
      (μ := grassmannianHaarProb hMT)
      (s := chordalProductOpenBall X₀ δ)
      (t := chordalProductOpenBall X₁ δ)
      (measurableSet_chordalProductOpenBall X₁ δ)
    rw [measureReal_chordalProductOpenBall_eq_cdf hM h2M X₀ δ,
      measureReal_chordalProductOpenBall_eq_cdf hM h2M X₁ δ] at hadd
    linarith
  have hind : ∀ m : ℕ, m ≤ N →
      ∃ Y : Fin (m + 1) → finiteGrassmannian ℂ M T,
        (∀ i j : Fin (m + 1), i ≠ j → δ ≤ chordalProduct (Y i) (Y j)) ∧
        (1 ≤ m → (grassmannianHaarProb hMT).real
          (⋃ i : Fin (m + 1), chordalProductOpenBall (Y i) δ) <
          ((m + 1 : ℕ) : ℝ) * chordalProductCDF M T δ) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ ↦ X₀, fun i j hij ↦ ?_, fun h ↦ by omega⟩
      exact (hij (Fin.ext (by omega))).elim
    | succ m ih =>
      rcases eq_zero_or_pos m with rfl | hm_pos
      · intro _
        let Y₂ : Fin 2 → finiteGrassmannian ℂ M T := ![X₀, X₁]
        refine ⟨Y₂, ?_, ?_⟩
        · intro i j hij
          fin_cases i <;> fin_cases j
          · exact (hij rfl).elim
          · exact hX₀X₁
          · rw [chordalProduct_comm]; exact hX₀X₁
          · exact (hij rfl).elim
        · intro _
          have hunion_eq : (⋃ i : Fin 2, chordalProductOpenBall (Y₂ i) δ) =
              chordalProductOpenBall X₀ δ ∪ chordalProductOpenBall X₁ δ := by
            ext W
            simp [Fin.exists_fin_two, Y₂]
          rw [hunion_eq]
          simpa using h_union_two
      · intro hm_le
        obtain ⟨Y₀, hY₀_sep, hY₀_vol⟩ := ih (by omega)
        have hvol_lt : (grassmannianHaarProb hMT).real
            (⋃ i : Fin (m + 1), chordalProductOpenBall (Y₀ i) δ) < 1 := by
          have h1 := hY₀_vol hm_pos
          have h2 : ((m + 1 : ℕ) : ℝ) * chordalProductCDF M T δ ≤
              (N : ℝ) * chordalProductCDF M T δ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le) hF_pos.le
          exact lt_of_lt_of_le h1 (h2.trans hNF_le_one)
        have hex_A : ∃ A : finiteGrassmannian ℂ M T,
            ∀ i : Fin (m + 1), δ ≤ chordalProduct (Y₀ i) A := by
          by_contra! hall
          have huniv : Set.univ = ⋃ i : Fin (m + 1), chordalProductOpenBall (Y₀ i) δ := by
            ext A
            simp only [Set.mem_univ, Set.mem_iUnion, chordalProductOpenBall, Set.mem_ofPred_eq,
              true_iff]
            exact hall A
          have h1 : (1 : ℝ) = (grassmannianHaarProb hMT).real
              (⋃ i : Fin (m + 1), chordalProductOpenBall (Y₀ i) δ) := by
            rw [← huniv, MeasureTheory.probReal_univ]
          linarith
        obtain ⟨A, hA⟩ := hex_A
        refine ⟨Fin.snoc Y₀ A, ?_, ?_⟩
        · intro i j hij
          induction i using Fin.lastCases with
          | last =>
            induction j using Fin.lastCases with
            | last => exact (hij rfl).elim
            | cast j₀ =>
              rw [Fin.snoc_last, Fin.snoc_castSucc, chordalProduct_comm]
              exact hA j₀
          | cast i₀ =>
            induction j using Fin.lastCases with
            | last =>
              rw [Fin.snoc_castSucc, Fin.snoc_last]
              exact hA i₀
            | cast j₀ =>
              rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact hY₀_sep i₀ j₀ (fun h ↦ hij (by rw [h]))
        · intro _
          have hunion_snoc :
              (⋃ i : Fin (m + 2),
                chordalProductOpenBall
                  (Fin.snoc (α := fun _ ↦ finiteGrassmannian ℂ M T) Y₀ A i) δ) =
              (⋃ i : Fin (m + 1), chordalProductOpenBall (Y₀ i) δ) ∪
                chordalProductOpenBall A δ := by
            ext W
            simp only [Set.mem_iUnion, Set.mem_union]
            constructor
            · rintro ⟨i, hi⟩
              induction i using Fin.lastCases with
              | last => right; simpa [Fin.snoc_last] using hi
              | cast i₀ => left; exact ⟨i₀, by simpa [Fin.snoc_castSucc] using hi⟩
            · rintro (⟨i₀, hi₀⟩ | hA_mem)
              · exact ⟨i₀.castSucc, by simpa [Fin.snoc_castSucc] using hi₀⟩
              · exact ⟨Fin.last (m + 1), by simpa [Fin.snoc_last] using hA_mem⟩
          rw [hunion_snoc]
          calc (grassmannianHaarProb hMT).real
                ((⋃ i : Fin (m + 1), chordalProductOpenBall (Y₀ i) δ) ∪
                  chordalProductOpenBall A δ)
              ≤ (grassmannianHaarProb hMT).real
                  (⋃ i : Fin (m + 1), chordalProductOpenBall (Y₀ i) δ) +
                (grassmannianHaarProb hMT).real (chordalProductOpenBall A δ) :=
                MeasureTheory.measureReal_union_le _ _
            _ < ((m + 1 : ℕ) : ℝ) * chordalProductCDF M T δ + chordalProductCDF M T δ := by
                rw [measureReal_chordalProductOpenBall_eq_cdf hM h2M A δ]
                linarith [hY₀_vol hm_pos]
            _ = ((m + 1 + 1 : ℕ) : ℝ) * chordalProductCDF M T δ := by
                push_cast; ring
  obtain ⟨X, hX, _⟩ := hind N le_rfl
  have hpos : ∀ i j : Fin K, i ≠ j → 0 < chordalProduct (X i) (X j) := fun i j hij ↦
    lt_of_lt_of_le hδ.1 (hX i j hij)
  have ⟨hinj, hdisj⟩ := injective_and_disjoint_of_forall_pos_chordalProduct hM hpos
  exact ⟨K, X, hK_gt, hinj, fun i j hij ↦ ⟨hdisj i j hij, hX i j hij⟩⟩

/-! ### 4. Examples 1 and 2 (, Equation (8) at `Gilbert.tex:219`, and
unnumbered displays at `Gilbert.tex:225, 229`) -/

/-- **Rank-One Chordal Product Principal-Angle Identity**: for any two one-dimensional subspaces
$V, W \in \mathbb{G}r(1, \mathbb{C}^T)$, their unique principal angle
$\theta = \theta_0(V, W) \in [0, \pi / 2]$ satisfies
$\mathrm{chordalProduct}(V, W) = \sin^2 \theta = \mathrm{chordalDist}(V, W)^2$. -/
theorem chordalProduct_rank_one_eq_sq_sin_principalAngle {T : ℕ}
    (V W : finiteGrassmannian ℂ 1 T) :
    let θ : ℝ := V.toEuclidean.principalAngles W.toEuclidean 0
    θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) ∧
      chordalProduct V W = Real.sin θ ^ 2 ∧
      chordalProduct V W = (V.chordalDist W) ^ 2 := by
  refine ⟨⟨Submodule.principalAngles_nonneg _ _ 0,
      Submodule.principalAngles_le_pi_div_two _ _ 0⟩,
    ?_, chordalProduct_rank_one_eq_sq_chordalDist V W⟩
  rw [chordalProduct_eq_prod_sq_principalSines, Finset.prod_range_one,
    Submodule.sin_principalAngles]

/-- **Rank-One Gilbert–Varshamov Threshold Equivalence**: for $T \ge 2$, $K \in \mathbb{N}$,
and $\delta \in (0, 1]$, we have $F_1(\delta; T) = 1 / K$ if and only if
$\delta = (K^{-1})^{1 / (T - 1)}$ (where $0^{-r} = 0$ at $K = 0$). -/
theorem example1_unique_delta_rank_one {T K : ℕ} (hT : 2 ≤ T) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    chordalProductCDF 1 T δ = 1 / (K : ℝ) ↔ δ = ((K : ℝ)⁻¹) ^ (1 / ((T : ℝ) - 1)) := by
  have h2M : 2 * 1 ≤ T := by omega
  rw [chordalProductCDF_one_eq h2M ⟨hδ.1.le, hδ.2⟩, chordalProductCDF1_def]
  have hT1_pos : (0 : ℝ) < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hT1_cast : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
  have hpow_rpow : δ ^ (T - 1) = δ ^ ((T : ℝ) - 1) := by
    rw [← hT1_cast, Real.rpow_natCast]
  rw [hpow_rpow, one_div]
  have hK_inv_nonneg : (0 : ℝ) ≤ (K : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg K)
  constructor
  · intro h
    calc δ = (δ ^ ((T : ℝ) - 1)) ^ (1 / ((T : ℝ) - 1)) := by
          rw [← Real.rpow_mul hδ.1.le, mul_one_div_cancel hT1_pos.ne', Real.rpow_one]
      _ = ((K : ℝ)⁻¹) ^ (1 / ((T : ℝ) - 1)) := by rw [h]
  · intro h
    rw [h, ← Real.rpow_mul hK_inv_nonneg, one_div_mul_cancel hT1_pos.ne', Real.rpow_one]

/-- **Rank-One Projective Packing Bound (Chordal Product Form)**: for $T \ge 2$ and any
$\delta \in (0, 1)$, there exists an injective code
$X : \mathrm{Fin} K \to \mathbb{G}r(1, \mathbb{C}^T)$ of cardinality $K > \delta^{-(T - 1)}$
with pairwise trivial intersections such that the squared chordal distance
$\mathrm{chordalDist}(X_i, X_j)^2 = \mathrm{chordalProduct}(X_i, X_j) \ge \delta$ for all
$i \ne j$. -/
theorem example1_exists_code_rank_one {T : ℕ} (hT : 2 ≤ T) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (K : ℕ) (X : Fin K → finiteGrassmannian ℂ 1 T),
      δ ^ (-((T : ℝ) - 1)) < (K : ℝ) ∧
        Function.Injective X ∧
        ∀ i j : Fin K, i ≠ j →
          Disjoint (X i).toEuclidean (X j).toEuclidean ∧
          δ ≤ chordalProduct (X i) (X j) ∧
          chordalProduct (X i) (X j) = (X i).chordalDist (X j) ^ 2 := by
  have h2M : 2 * 1 ≤ T := by omega
  have hCDF : chordalProductCDF 1 T δ = δ ^ (T - 1) := by
    rw [chordalProductCDF_one_eq h2M ⟨hδ.1.le, hδ.2.le⟩, chordalProductCDF1_def]
  have hT1_cast : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
  have hrpow : δ ^ (-((T : ℝ) - 1)) = 1 / chordalProductCDF 1 T δ := by
    rw [hCDF, one_div, ← Real.rpow_natCast, hT1_cast, Real.rpow_neg hδ.1.le]
  obtain ⟨K, X, hK_gt, hinj, hX⟩ := gilbertVarshamov_exists_card_gt_inv_cdf le_rfl h2M hδ
  refine ⟨K, X, hrpow.symm ▸ hK_gt, hinj, fun i j hij ↦
    ⟨(hX i j hij).1, (hX i j hij).2, chordalProduct_rank_one_eq_sq_chordalDist (X i) (X j)⟩⟩

/-- **Rank-One Projective Packing Bound (Principal-Angle Form)**: for $T \ge 2$ and any target
principal angle $\theta \in (0, \pi / 2)$, there exists an injective code
$X : \mathrm{Fin} K \to \mathbb{G}r(1, \mathbb{C}^T)$ of cardinality
$K > (\sin \theta)^{-2(T - 1)}$ whose distinct codewords have pairwise trivial intersections,
chordal product at least $\sin^2 \theta$, and principal angle at least $\theta$. -/
theorem example1_exists_code_rank_one_principalAngle {T : ℕ} (hT : 2 ≤ T) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    ∃ (K : ℕ) (X : Fin K → finiteGrassmannian ℂ 1 T),
      (Real.sin θ) ^ (-(2 * ((T : ℝ) - 1))) < (K : ℝ) ∧
        Function.Injective X ∧
        ∀ i j : Fin K, i ≠ j →
          Disjoint (X i).toEuclidean (X j).toEuclidean ∧
          Real.sin θ ^ 2 ≤ chordalProduct (X i) (X j) ∧
          θ ≤ (X i).toEuclidean.principalAngles (X j).toEuclidean 0 ∧
          chordalProduct (X i) (X j) = (X i).chordalDist (X j) ^ 2 := by
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
  have hsin_lt_one : Real.sin θ < 1 := by
    rw [← Real.sin_pi_div_two]
    refine Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos, hθ.1], hθ.2.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ.2
  have hδ : Real.sin θ ^ 2 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sq_pos_of_pos hsin_pos, by nlinarith⟩
  obtain ⟨K, X, hK_gt, hinj, hX⟩ := example1_exists_code_rank_one hT hδ
  have hrpow : (Real.sin θ) ^ (-(2 * ((T : ℝ) - 1))) =
      (Real.sin θ ^ 2) ^ (-((T : ℝ) - 1)) := by
    have h2 : (Real.sin θ ^ 2) = (Real.sin θ) ^ (2 : ℝ) := by norm_cast
    rw [h2, ← Real.rpow_mul hsin_pos.le]
    congr 1
    ring
  refine ⟨K, X, hrpow.symm ▸ hK_gt, hinj, fun i j hij ↦ ?_⟩
  have hpair := hX i j hij
  have hangle := chordalProduct_rank_one_eq_sq_sin_principalAngle (X i) (X j)
  set α := (X i).toEuclidean.principalAngles (X j).toEuclidean 0
  have hsinα_nonneg : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hangle.1.1
    (hangle.1.2.trans (by linarith [Real.pi_pos]))
  have hsq_le : Real.sin θ ^ 2 ≤ Real.sin α ^ 2 := by
    rw [← hangle.2.1]; exact hpair.2.1
  have hsin_le : Real.sin θ ≤ Real.sin α := by nlinarith
  have hα_ge : θ ≤ α := by
    by_contra! hlt
    have hlt_sin : Real.sin α < Real.sin θ := Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos, hangle.1.1], hangle.1.2⟩
      ⟨by linarith [Real.pi_pos, hθ.1], hθ.2.le⟩ hlt
    linarith
  exact ⟨hpair.1, hpair.2.1, hα_ge, hpair.2.2⟩

/-- **Specialized CDF Formula ($T = 10, M = 2$)**: for $\delta \in \mathbb{R}$,
$$F_2(\delta; 10) = 2016\,\delta^7
  \left(\frac{1}{7} - \frac{2\delta}{64} - \frac{\delta^2}{9} +
    \frac{\delta \log \delta}{4}\right).$$ -/
theorem example2_chordalProductCDF2_ten (δ : ℝ) :
    chordalProductCDF2 10 δ =
      2016 * δ ^ 7 * (1 / 7 - 2 * δ / 64 - δ ^ 2 / 9 + δ * Real.log δ / 4) := by
  rw [chordalProductCDF2_def]
  ring

/-- **Binary-Logarithm Equation Equivalence ($T = 10, M = 2, K = 2^9$)**:
for $\delta \in (0, 1]$,
$$F_2(\delta; 10) = \frac{1}{2^9} \iff
  \log_2\!\left(2016\,\delta^7\left(\frac{1}{7} - \frac{2\delta}{64} - \frac{\delta^2}{9} +
    \frac{\delta \log \delta}{4}\right)\right) = -9.$$ -/
theorem example2_logb_two_iff {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    chordalProductCDF 2 10 δ = 1 / ((2 ^ 9 : ℕ) : ℝ) ↔
      Real.logb 2
        (2016 * δ ^ 7 * (1 / 7 - 2 * δ / 64 - δ ^ 2 / 9 + δ * Real.log δ / 4)) = -9 := by
  have h2M : 2 * 2 ≤ 10 := by omega
  have hcdf_eq : chordalProductCDF 2 10 δ =
      2016 * δ ^ 7 * (1 / 7 - 2 * δ / 64 - δ ^ 2 / 9 + δ * Real.log δ / 4) := by
    rw [chordalProductCDF_two_eq h2M ⟨hδ.1.le, hδ.2⟩, example2_chordalProductCDF2_ten δ]
  have hpos : 0 < 2016 * δ ^ 7 * (1 / 7 - 2 * δ / 64 - δ ^ 2 / 9 + δ * Real.log δ / 4) := by
    rw [← hcdf_eq]
    rcases eq_or_lt_of_le hδ.2 with rfl | hlt
    · rw [chordalProductCDF_one h2M]; exact zero_lt_one
    · exact (chordalProductCDF_mem_Ioo (by omega) h2M ⟨hδ.1, hlt⟩).1
  rw [hcdf_eq]
  have h29 : (1 : ℝ) / ((2 ^ 9 : ℕ) : ℝ) = (2 : ℝ) ^ (-9 : ℝ) := by
    norm_num
  have h2_ne_one : (2 : ℝ) ≠ 1 := by norm_num
  rw [h29]
  constructor
  · intro hy
    rw [hy, Real.logb_rpow zero_lt_two h2_ne_one]
  · intro hlog
    have hpow := congrArg (fun t : ℝ ↦ (2 : ℝ) ^ t) hlog
    rwa [Real.rpow_logb zero_lt_two h2_ne_one hpos] at hpow

private lemma example2_cdf_lower_lt :
    chordalProductCDF 2 10 (4257 / 20000 : ℝ) < 1 / ((2 ^ 9 : ℕ) : ℝ) := by
  let δ₁ : ℝ := 4257 / 20000
  let t₁ : ℝ := 7735 / 10000
  have h2M : 2 * 2 ≤ 10 := by omega
  have hδ₁_mem : δ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num [δ₁], by norm_num [δ₁]⟩
  rw [chordalProductCDF_two_eq h2M hδ₁_mem, example2_chordalProductCDF2_ten]
  have hexp_ub : Real.exp t₁ ≤ ∑ m ∈ Finset.range 6, t₁ ^ m / (m.factorial : ℝ) +
      t₁ ^ 6 * (6 + 1) / ((Nat.factorial 6 : ℝ) * 6) :=
    Real.exp_bound' (by norm_num [t₁]) (by norm_num [t₁]) (by omega)
  have hsum_sq : (∑ m ∈ Finset.range 6, t₁ ^ m / (m.factorial : ℝ) +
      t₁ ^ 6 * (6 + 1) / ((Nat.factorial 6 : ℝ) * 6)) ^ 2 < δ₁⁻¹ := by
    dsimp [δ₁, t₁]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.factorial]
  have hexp2 : Real.exp (2 * t₁) < δ₁⁻¹ := by
    have h2 : Real.exp (2 * t₁) = (Real.exp t₁) ^ 2 := by
      rw [two_mul, Real.exp_add, sq]
    have hexp_nn : 0 ≤ Real.exp t₁ := (Real.exp_pos t₁).le
    have hsq_le : (Real.exp t₁) ^ 2 ≤ (∑ m ∈ Finset.range 6, t₁ ^ m / (m.factorial : ℝ) +
        t₁ ^ 6 * (6 + 1) / ((Nat.factorial 6 : ℝ) * 6)) ^ 2 :=
      pow_le_pow_left₀ hexp_nn hexp_ub 2
    exact h2.trans_lt (hsq_le.trans_lt hsum_sq)
  have hδ₁_lt_exp : δ₁ < Real.exp (-(2 * t₁)) := by
    rw [Real.exp_neg]
    have h1 :=
      (inv_lt_inv₀ (by norm_num [δ₁] : (0 : ℝ) < δ₁⁻¹) (Real.exp_pos (2 * t₁))).mpr hexp2
    rwa [inv_inv] at h1
  have hlog_lt : Real.log δ₁ < -(2 * t₁) := by
    rw [← Real.log_exp (-(2 * t₁))]
    exact Real.log_lt_log (by norm_num [δ₁]) hδ₁_lt_exp
  have hval_lt : 2016 * δ₁ ^ 7 * (1 / 7 - 2 * δ₁ / 64 - δ₁ ^ 2 / 9 +
      δ₁ * (-(2 * t₁)) / 4) < 1 / ((2 ^ 9 : ℕ) : ℝ) := by
    dsimp [δ₁, t₁]
    norm_num
  have hstep : 2016 * δ₁ ^ 7 * (1 / 7 - 2 * δ₁ / 64 - δ₁ ^ 2 / 9 +
      δ₁ * Real.log δ₁ / 4) <
      2016 * δ₁ ^ 7 * (1 / 7 - 2 * δ₁ / 64 - δ₁ ^ 2 / 9 + δ₁ * (-(2 * t₁)) / 4) := by
    gcongr
  exact hstep.trans hval_lt

private lemma example2_cdf_upper_gt :
    1 / ((2 ^ 9 : ℕ) : ℝ) < chordalProductCDF 2 10 (4259 / 20000 : ℝ) := by
  let δ₂ : ℝ := 4259 / 20000
  let t₂ : ℝ := 7734 / 10000
  have h2M : 2 * 2 ≤ 10 := by omega
  have hδ₂_mem : δ₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num [δ₂], by norm_num [δ₂]⟩
  rw [chordalProductCDF_two_eq h2M hδ₂_mem, example2_chordalProductCDF2_ten]
  have hexp_lb : ∑ i ∈ Finset.range 7, t₂ ^ i / (i.factorial : ℝ) ≤ Real.exp t₂ :=
    Real.sum_le_exp_of_nonneg (by norm_num [t₂]) 7
  have hsum_sq : δ₂⁻¹ < (∑ i ∈ Finset.range 7, t₂ ^ i / (i.factorial : ℝ)) ^ 2 := by
    dsimp [δ₂, t₂]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.factorial]
  have hexp2 : δ₂⁻¹ < Real.exp (2 * t₂) := by
    have h2 : Real.exp (2 * t₂) = (Real.exp t₂) ^ 2 := by
      rw [two_mul, Real.exp_add, sq]
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range 7, t₂ ^ i / (i.factorial : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hsq_le : (∑ i ∈ Finset.range 7, t₂ ^ i / (i.factorial : ℝ)) ^ 2 ≤ (Real.exp t₂) ^ 2 :=
      pow_le_pow_left₀ hsum_nn hexp_lb 2
    exact hsum_sq.trans_le (hsq_le.trans_eq h2.symm)
  have hexp_lt_δ₂ : Real.exp (-(2 * t₂)) < δ₂ := by
    rw [Real.exp_neg]
    have h1 :=
      (inv_lt_inv₀ (Real.exp_pos (2 * t₂)) (by norm_num [δ₂] : (0 : ℝ) < δ₂⁻¹)).mpr hexp2
    rwa [inv_inv] at h1
  have hlt_log : -(2 * t₂) < Real.log δ₂ := by
    rw [← Real.log_exp (-(2 * t₂))]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt_δ₂
  have hval_gt : 1 / ((2 ^ 9 : ℕ) : ℝ) <
      2016 * δ₂ ^ 7 * (1 / 7 - 2 * δ₂ / 64 - δ₂ ^ 2 / 9 + δ₂ * (-(2 * t₂)) / 4) := by
    dsimp [δ₂, t₂]
    norm_num
  have hstep : 2016 * δ₂ ^ 7 * (1 / 7 - 2 * δ₂ / 64 - δ₂ ^ 2 / 9 + δ₂ * (-(2 * t₂)) / 4) <
      2016 * δ₂ ^ 7 * (1 / 7 - 2 * δ₂ / 64 - δ₂ ^ 2 / 9 + δ₂ * Real.log δ₂ / 4) := by
    gcongr
  exact hval_gt.trans hstep

/-- **Unique Threshold and Code Existence ($T = 10, M = 2, K = 2^9$)**:
there exists a unique $\delta \in (0, 1]$ satisfying
$$\log_2\!\left(2016\,\delta^7\left(\frac{1}{7} - \frac{2\delta}{64} - \frac{\delta^2}{9} +
  \frac{\delta \log \delta}{4}\right)\right) = -9,$$
this root satisfies $4257 / 20000 < \delta < 4259 / 20000$, and there exists an injective code
$X : \mathrm{Fin}(2^9) \to \mathbb{G}r(2, \mathbb{C}^{10})$ of cardinality $K = 2^9$ with
pairwise trivial intersections such that $\det(I_2 - X_i^H X_j X_j^H X_i) \ge \delta$ for all
$i \ne j$. -/
theorem example2_existsUnique_delta_and_code_ten :
    ∃! δ : ℝ, δ ∈ Set.Ioc (0 : ℝ) 1 ∧
      Real.logb 2
        (2016 * δ ^ 7 * (1 / 7 - 2 * δ / 64 - δ ^ 2 / 9 + δ * Real.log δ / 4)) = -9 ∧
      (4257 / 20000 : ℝ) < δ ∧ δ < (4259 / 20000 : ℝ) ∧
      ∃ X : Fin (2 ^ 9) → finiteGrassmannian ℂ 2 10,
        Function.Injective X ∧
        ∀ i j : Fin (2 ^ 9), i ≠ j →
          Disjoint (X i).toEuclidean (X j).toEuclidean ∧ δ ≤ chordalProduct (X i) (X j) := by
  have hM : 1 ≤ 2 := by omega
  have h2M : 2 * 2 ≤ 10 := by omega
  have hK : 2 ≤ 2 ^ 9 := by omega
  obtain ⟨δ, ⟨hδ_mem, hδ_eq, hcode⟩, huniq⟩ :=
    gilbertVarshamov_existsUnique_delta_and_code hM h2M hK
  have hδ_pos : 0 < δ := by
    refine lt_of_le_of_ne hδ_mem.1 (fun h0 ↦ ?_)
    rw [← h0, chordalProductCDF_zero hM h2M] at hδ_eq
    norm_num at hδ_eq
  have hmono := strictMonoOn_chordalProductCDF hM h2M
  have hδ_gt : (4257 / 20000 : ℝ) < δ := by
    by_contra! hle
    have hcdf_le := hmono.monotoneOn hδ_mem ⟨by norm_num, by norm_num⟩ hle
    have hlt := example2_cdf_lower_lt
    rw [hδ_eq] at hcdf_le
    linarith
  have hδ_lt : δ < (4259 / 20000 : ℝ) := by
    by_contra! hle
    have hcdf_le := hmono.monotoneOn ⟨by norm_num, by norm_num⟩ hδ_mem hle
    have hlt := example2_cdf_upper_gt
    rw [hδ_eq] at hcdf_le
    linarith
  have hδ_Ioc : δ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hδ_pos, hδ_mem.2⟩
  refine ⟨δ, ⟨hδ_Ioc, (example2_logb_two_iff hδ_Ioc).mp hδ_eq, hδ_gt, hδ_lt, hcode⟩, ?_⟩
  intro δ' ⟨hδ'_Ioc, hδ'_log, _, _, hcode'⟩
  exact huniq δ' ⟨⟨hδ'_Ioc.1.le, hδ'_Ioc.2⟩, (example2_logb_two_iff hδ'_Ioc).mpr hδ'_log, hcode'⟩

end Papers.arxiv_2210_02125
