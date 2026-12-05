module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Abdul Halim, Mohammad El Smaily,
   "Asymptotic regimes of an integro-difference equation with discontinuous kernel",
   arXiv:2207.12277 (v1), https://arxiv.org/abs/2207.12277. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12277.Defs

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Equicontinuity, Space $X$ Invariance, Monotonicity, and Comparison (`arXiv:2207.12277v1`)

This module formalizes Lemmas 1–6 and Corollary 2 of Omar Abdul Halim and Mohammad El Smaily,
*Asymptotic regimes of an integro-difference equation with discontinuous kernel*
(`arXiv:2207.12277v1`, `paper-Final.tex`): equicontinuity on
compact intervals, mapping properties and closedness of pointwise limits in the piecewise
continuous $L^2$ space $X$, monotonicity of iterates of $\mathcal{T}$, $L^2$ convergence of
pointwise convergent iterates, positivity and uniform positive lower bounds for nontrivial
stationary solutions, and the comparison and uniqueness principle for sub- and super-solutions.

## Main declarations

- **Lemma 3 (equicontinuity on compact sets)**:
  `Papers.arxiv_2207_12277.isUniformlyEquicontinuousOn_of_isPointwiseEquicontinuousOn`.
- **Lemma 4 (invariance and pointwise limit closure in $X$)**:
  `Papers.arxiv_2207_12277.continuousOn_ideOp_Ioo_sdiff_range`,
  `Papers.arxiv_2207_12277.memLp_ideOp`,
  `Papers.arxiv_2207_12277.memPiecewiseContinuousL2_ideOp`,
  `Papers.arxiv_2207_12277.memPiecewiseContinuousL2_ideOp_iterate`,
  `Papers.arxiv_2207_12277.stationarySolution_memPiecewiseContinuousL2`,
  `Papers.arxiv_2207_12277.memPiecewiseContinuousL2_of_tendsto_ideOp_iterate`.
- **Lemma 5 (monotonicity of iterates)**:
  `Papers.arxiv_2207_12277.ideOp_iterate_mono_on`,
  `Papers.arxiv_2207_12277.monotone_ideOp_iterate`,
  `Papers.arxiv_2207_12277.antitone_ideOp_iterate`.
- **Lemma 6 (stationary limit and $L^2$ convergence)**:
  `Papers.arxiv_2207_12277.isStationarySolution_of_tendsto_ideOp_iterate`,
  `Papers.arxiv_2207_12277.tendsto_eLpNorm_ideOp_iterate_of_tendsto`,
  `Papers.arxiv_2207_12277.tendsto_toLp_ideOp_iterate_of_tendsto`.
- **Lemma 1 (nonnegativity and positivity of stationary solutions)**:
  `Papers.arxiv_2207_12277.isNonneg_of_isStationarySolution`,
  `Papers.arxiv_2207_12277.exists_pos_le_of_isStationarySolution_of_ne_zero`,
  `Papers.arxiv_2207_12277.pos_of_isStationarySolution_of_ne_zero`.
- **Lemma 2 & Corollary 2 (sub- and super-solution comparison and uniqueness)**:
  `Papers.arxiv_2207_12277.le_of_ideOp_sub_super_aestronglyMeasurable`,
  `Papers.arxiv_2207_12277.le_of_ideOp_sub_super`,
  `Papers.arxiv_2207_12277.stationarySolution_eqOn_of_ne_zero_aestronglyMeasurable`,
  `Papers.arxiv_2207_12277.stationarySolution_eqOn_of_ne_zero`.

## Source correspondence

- :
  `Papers.arxiv_2207_12277.isUniformlyEquicontinuousOn_of_isPointwiseEquicontinuousOn`.
- :
  `Papers.arxiv_2207_12277.continuousOn_ideOp_Ioo_sdiff_range`,
  `Papers.arxiv_2207_12277.memLp_ideOp`,
  `Papers.arxiv_2207_12277.memPiecewiseContinuousL2_ideOp`,
  `Papers.arxiv_2207_12277.memPiecewiseContinuousL2_ideOp_iterate`,
  `Papers.arxiv_2207_12277.stationarySolution_memPiecewiseContinuousL2`,
  `Papers.arxiv_2207_12277.memPiecewiseContinuousL2_of_tendsto_ideOp_iterate`.
- :
  `Papers.arxiv_2207_12277.ideOp_iterate_mono_on`,
  `Papers.arxiv_2207_12277.monotone_ideOp_iterate`,
  `Papers.arxiv_2207_12277.antitone_ideOp_iterate`.
- :
  `Papers.arxiv_2207_12277.isStationarySolution_of_tendsto_ideOp_iterate`,
  `Papers.arxiv_2207_12277.tendsto_eLpNorm_ideOp_iterate_of_tendsto`,
  `Papers.arxiv_2207_12277.tendsto_toLp_ideOp_iterate_of_tendsto`.
- :
  `Papers.arxiv_2207_12277.isNonneg_of_isStationarySolution`,
  `Papers.arxiv_2207_12277.exists_pos_le_of_isStationarySolution_of_ne_zero`,
  `Papers.arxiv_2207_12277.pos_of_isStationarySolution_of_ne_zero`.
- :
  `Papers.arxiv_2207_12277.le_of_ideOp_sub_super_aestronglyMeasurable`,
  `Papers.arxiv_2207_12277.le_of_ideOp_sub_super`.
- :
  `Papers.arxiv_2207_12277.stationarySolution_eqOn_of_ne_zero_aestronglyMeasurable`,
  `Papers.arxiv_2207_12277.stationarySolution_eqOn_of_ne_zero`.

## Formalization Notes

- **Lemma 3**: the source assumes `{f_n}_n ⊂ C(J)`, which is unused
  in the compactness proof and omitted in
  `isUniformlyEquicontinuousOn_of_isPointwiseEquicontinuousOn`.
- **Lemma 4**: the source asserts without proof that continuity of `k(x, y)` on
  open rectangles extends continuously to closures `\overline{D × B_{ij}}` and applies
  `∫_{B_{ij}}` continuity without dominated convergence; formalized cleanly via dominated
  convergence for the integral `∫ |k(x, y) - k(x₀, y)| dy → 0` as `x → x₀`, and without needing
  to refine by `u₀`'s continuity subintervals.
- **Lemma 5**: implicitly requires `0 ≤ δ` (so `k ≥ 0`), `Monotone F`,
  and measurability/boundedness hypotheses for integrability.
- **Lemma 6**: in the `F(0) > 0` regime, `F` vanishes on `(-∞, 0)` and
  has a jump at `0`, so global continuity fails; `isStationarySolution_of_tendsto_ideOp_iterate`
  assumes `ContinuousOn F (Set.Ici 0)` together with `0 ≤ δ`, and the `L^2` dominated
  convergence argument runs from index `n ≥ 1` so arbitrary `AEStronglyMeasurable` initial
  data `u₀` are handled.
- **Lemma 2**: the source takes a supremum/infimum on open
  subintervals `A_{ij}` and claims attainment at an interior point `x_{ij} ∈ A_{ij}`, which
  fails in general on open intervals; formalized without attainment or `X`-membership via
  `sSup ((fun x ↦ v x / u x) '' Set.Ioo (-a) a)` and a `2 * a * Λ * M` dichotomy.
- **Corollary 2**: uniqueness holds on the domain `Set.Ioo (-a) a`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_12277

open Filter Function MeasureTheory Set
open scoped Topology Papers.arxiv_2207_12277

/-! ### Helper lemmas for kernel bounds and dominated convergence -/

section Helpers

private theorem abs_kernel_le_max {a δ Λ : ℝ} {k : ℝ → ℝ → ℝ}
    (hk : IsPiecewiseContinuousKernel a δ Λ k) {x y : ℝ}
    (hx : x ∈ Set.Ioo (-a) a) (hy : y ∈ Set.Ioo (-a) a) :
    |k x y| ≤ max |δ| |Λ| := by
  obtain ⟨hlo, hhi⟩ := hk.1 x hx y hy
  exact abs_le.mpr
    ⟨by linarith [neg_abs_le δ, le_max_left |δ| |Λ|],
     by linarith [le_abs_self Λ, le_max_right |δ| |Λ|]⟩

private theorem ae_continuousAt_kernel_of_mem_partitionInterval {a : ℝ} {k : ℝ → ℝ → ℝ}
    {n : ℕ} {pts : Fin n → ℝ} (ha : 0 < a) (hpts : StrictMono pts)
    (hmem : ∀ i, pts i ∈ Set.Ioo (-a) a)
    (hcont : ∀ i j : Fin (n + 1), ContinuousOn (fun p : ℝ × ℝ ↦ k p.1 p.2)
      (partitionInterval a pts i ×ˢ partitionInterval a pts j))
    {i₀ : Fin (n + 1)} {x₀ : ℝ} (hx₀ : x₀ ∈ partitionInterval a pts i₀) :
    ∀ᵐ y ∂(omegaMeasure a), ContinuousAt (fun x ↦ k x y) x₀ := by
  have hae_part : ∀ᵐ y ∂(omegaMeasure a), y ∈ ⋃ j, partitionInterval a pts j := by
    rw [iUnion_partitionInterval_eq ha hpts hmem]
    have hnot : ∀ᵐ y ∂(omegaMeasure a), y ∉ Set.range pts := by
      rw [ae_iff]
      convert omegaMeasure_range_eq_zero a pts
      simp
    exact (mem_Ioo_ae_omegaMeasure a).and hnot
  filter_upwards [hae_part] with y hy
  rcases Set.mem_iUnion.mp hy with ⟨j, hyj⟩
  have hopen : IsOpen (partitionInterval a pts i₀ ×ˢ partitionInterval a pts j) :=
    (isOpen_partitionInterval a pts i₀).prod (isOpen_partitionInterval a pts j)
  have hcat : ContinuousAt (fun p : ℝ × ℝ ↦ k p.1 p.2) (x₀, y) :=
    (hcont i₀ j).continuousAt (hopen.mem_nhds ⟨hx₀, hyj⟩)
  have hxy : ContinuousAt (fun x ↦ (x, y)) x₀ := continuousAt_id.prodMk continuousAt_const
  exact hcat.comp (f := fun x ↦ (x, y)) hxy

private theorem tendsto_integral_abs_kernel_sub {a δ Λ : ℝ} {k : ℝ → ℝ → ℝ}
    {n : ℕ} {pts : Fin n → ℝ} (ha : 0 < a) (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hpts : StrictMono pts) (hmem : ∀ i, pts i ∈ Set.Ioo (-a) a)
    (hcont : ∀ i j : Fin (n + 1), ContinuousOn (fun p : ℝ × ℝ ↦ k p.1 p.2)
      (partitionInterval a pts i ×ˢ partitionInterval a pts j))
    {i₀ : Fin (n + 1)} {x₀ : ℝ} (hx₀ : x₀ ∈ partitionInterval a pts i₀) :
    Tendsto (fun x ↦ ∫ y, |k x y - k x₀ y| ∂(omegaMeasure a)) (𝓝 x₀) (𝓝 0) := by
  have hx₀_Ioo : x₀ ∈ Set.Ioo (-a) a := partitionInterval_subset_Ioo hmem i₀ hx₀
  have hzero : (∫ _ : ℝ, (0 : ℝ) ∂(omegaMeasure a)) = 0 := integral_zero ℝ ℝ
  rw [← hzero]
  refine tendsto_integral_filter_of_norm_le_const (l := 𝓝 x₀) ?_ ?_ ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hx₀_Ioo] with x hx
    exact continuous_abs.comp_aestronglyMeasurable ((hk.2.1 x hx).sub (hk.2.1 x₀ hx₀_Ioo))
  · refine ⟨2 * max |δ| |Λ|, ?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds hx₀_Ioo] with x hx
    filter_upwards [mem_Ioo_ae_omegaMeasure a] with y hy
    rw [Real.norm_eq_abs, abs_abs]
    calc |k x y - k x₀ y| ≤ |k x y| + |k x₀ y| := abs_sub _ _
      _ ≤ max |δ| |Λ| + max |δ| |Λ| :=
          add_le_add (abs_kernel_le_max hk hx hy) (abs_kernel_le_max hk hx₀_Ioo hy)
      _ = 2 * max |δ| |Λ| := by ring
  · filter_upwards [ae_continuousAt_kernel_of_mem_partitionInterval ha hpts hmem hcont hx₀]
      with y hy
    have hsub : Tendsto (fun x ↦ |k x y - k x₀ y|) (𝓝 x₀) (𝓝 |k x₀ y - k x₀ y|) :=
      (hy.tendsto.sub tendsto_const_nhds).abs
    simpa only [sub_self, abs_zero] using hsub

private theorem integrable_apply_of_bounded {a M : ℝ} {F u : ℝ → ℝ}
    (hFm : Measurable F) (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M)
    (hu : AEStronglyMeasurable u (omegaMeasure a)) :
    Integrable (fun y ↦ F (u y)) (omegaMeasure a) := by
  refine Integrable.of_bound (hFm.comp_aemeasurable hu.aemeasurable).aestronglyMeasurable M ?_
  filter_upwards with y
  have hFy := hFb (u y)
  rw [Real.norm_eq_abs, abs_of_nonneg hFy.1]
  exact hFy.2

private theorem integral_pos_of_pos_on_Ioo {a : ℝ} {f : ℝ → ℝ} (ha : 0 < a)
    (hf_int : Integrable f (omegaMeasure a)) (hf_pos : ∀ x ∈ Set.Ioo (-a) a, 0 < f x) :
    0 < ∫ x, f x ∂(omegaMeasure a) := by
  have hf_nn : 0 ≤ᵐ[omegaMeasure a] f :=
    (mem_Ioo_ae_omegaMeasure a).mono fun x hx ↦ (hf_pos x hx).le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hf_nn) (fun h0 ↦ ?_)
  have hzero : f =ᵐ[omegaMeasure a] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hf_nn hf_int).mp h0.symm
  have hfalse : ∀ᵐ x ∂(omegaMeasure a), False := by
    filter_upwards [mem_Ioo_ae_omegaMeasure a, hzero] with x hx hx0
    exact (hf_pos x hx).ne' hx0
  have huniv : omegaMeasure a Set.univ = 0 := by
    simpa [ae_iff] using hfalse
  have hreal : (omegaMeasure a).real Set.univ = 0 := by
    rw [Measure.real_def, huniv, ENNReal.toReal_zero]
  exact (omegaMeasure_real_univ_pos ha).ne' hreal

end Helpers

/-! ### Lemma 3: Pointwise to uniform equicontinuity on compact sets -/

section Equicontinuity

/-- On a compact subset `J ⊆ ℝ`, every pointwise equicontinuous sequence of functions
`f : ℕ → ℝ → ℝ` (`IsPointwiseEquicontinuousOn f J`) is uniformly equicontinuous
(`IsUniformlyEquicontinuousOn f J`). -/
theorem isUniformlyEquicontinuousOn_of_isPointwiseEquicontinuousOn
    {f : ℕ → ℝ → ℝ} {J : Set ℝ} (hJ : IsCompact J)
    (hf : IsPointwiseEquicontinuousOn f J) :
    IsUniformlyEquicontinuousOn f J := by
  rw [isUniformlyEquicontinuousOn_iff]
  intro ε hε
  rw [isPointwiseEquicontinuousOn_iff] at hf
  classical
  let δ : ℝ → ℝ := fun z ↦
    if hz : z ∈ J then (hf (ε / 2) (half_pos hε) z hz).choose else 1
  have hδ_pos : ∀ z ∈ J, 0 < δ z := fun z hz ↦ by
    dsimp only [δ]; split_ifs
    exact (hf (ε / 2) (half_pos hε) z hz).choose_spec.1
  have hδ_spec : ∀ z ∈ J, ∀ n : ℕ, ∀ x ∈ J, |x - z| < δ z → |f n x - f n z| < ε / 2 :=
    fun z hz ↦ by
      dsimp only [δ]; split_ifs
      exact (hf (ε / 2) (half_pos hε) z hz).choose_spec.2
  have hcov : J ⊆ ⋃ z ∈ J, Metric.ball z (δ z / 2) := fun z hz ↦
    Set.mem_iUnion₂.mpr ⟨z, hz, Metric.mem_ball_self (half_pos (hδ_pos z hz))⟩
  obtain ⟨t, htJ, htfin, htcov⟩ := hJ.elim_finite_subcover_image
    (fun z _ ↦ Metric.isOpen_ball) hcov
  let s : Finset ℝ := htfin.toFinset
  have hsJ : ∀ z ∈ s, z ∈ J := fun z hz ↦ htJ (htfin.mem_toFinset.mp hz)
  have hscov : J ⊆ ⋃ z ∈ s, Metric.ball z (δ z / 2) := fun x hx ↦ by
    simpa only [s, htfin.mem_toFinset] using htcov hx
  rcases s.eq_empty_or_nonempty with hs_empty | hs
  · refine ⟨1, zero_lt_one, fun n x hx _ _ _ ↦ ?_⟩
    exfalso
    have hmem := hscov hx
    simp [hs_empty] at hmem
  · refine ⟨s.inf' hs (fun z ↦ δ z / 2), ?_, fun n x hx y hy hxy ↦ ?_⟩
    · exact (Finset.lt_inf'_iff hs).mpr fun z hz ↦ half_pos (hδ_pos z (hsJ z hz))
    · have hmem := hscov hx
      simp only [Set.mem_iUnion, exists_prop] at hmem
      rcases hmem with ⟨z, hzs, hxz⟩
      have hzJ : z ∈ J := hsJ z hzs
      rw [Metric.mem_ball, Real.dist_eq] at hxz
      have hinf_le : s.inf' hs (fun w ↦ δ w / 2) ≤ δ z / 2 := Finset.inf'_le _ hzs
      have hxz' : |x - z| < δ z := hxz.trans (half_lt_self (hδ_pos z hzJ))
      have hyz : |y - z| < δ z := by
        calc |y - z| ≤ |y - x| + |x - z| := abs_sub_le y x z
          _ = |x - y| + |x - z| := by rw [abs_sub_comm y x]
          _ < s.inf' hs (fun w ↦ δ w / 2) + δ z / 2 := add_lt_add hxy hxz
          _ ≤ δ z / 2 + δ z / 2 := by gcongr
          _ = δ z := add_halves _
      calc |f n x - f n y| ≤ |f n x - f n z| + |f n y - f n z| := by
            simpa only [abs_sub_comm (f n y) (f n z)] using abs_sub_le (f n x) (f n z) (f n y)
        _ < ε / 2 + ε / 2 := add_lt_add (hδ_spec z hzJ n x hx hxz') (hδ_spec z hzJ n y hy hyz)
        _ = ε := add_halves ε

end Equicontinuity

/-! ### Lemma 4: Mapping property $\mathcal{T}(X) \subseteq X$ and limit closure -/

section MappingAndSpaceX

/-- Under `0 < a`, `IsPiecewiseContinuousKernel a δ Λ k` with partition points `pts` (satisfying
`StrictMono pts`, `∀ i, pts i ∈ Set.Ioo (-a) a`, and rectangle continuity), `Measurable F`,
`∀ y, 0 ≤ F y ∧ F y ≤ M`, and `AEStronglyMeasurable u (omegaMeasure a)`, `ideOp a k F u` is
continuous on `Set.Ioo (-a) a \ Set.range pts`. -/
theorem continuousOn_ideOp_Ioo_sdiff_range {a δ Λ M : ℝ} {k : ℝ → ℝ → ℝ}
    {F u : ℝ → ℝ} {n : ℕ} {pts : Fin n → ℝ} (ha : 0 < a)
    (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hpts : StrictMono pts) (hmem : ∀ i, pts i ∈ Set.Ioo (-a) a)
    (hcont : ∀ i j : Fin (n + 1), ContinuousOn (fun p : ℝ × ℝ ↦ k p.1 p.2)
      (partitionInterval a pts i ×ˢ partitionInterval a pts j))
    (hFm : Measurable F) (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M)
    (hu : AEStronglyMeasurable u (omegaMeasure a)) :
    ContinuousOn (ideOp a k F u) (Set.Ioo (-a) a \ Set.range pts) := by
  intro x₀ hx₀
  rw [← iUnion_partitionInterval_eq ha hpts hmem, Set.mem_iUnion] at hx₀
  rcases hx₀ with ⟨i₀, hx₀i⟩
  have hcat : ContinuousAt (ideOp a k F u) x₀ := by
    simp_rw [ideOp_def]
    refine tendsto_integral_filter_of_norm_le_const (l := 𝓝 x₀) ?_ ?_ ?_
    · filter_upwards [isOpen_Ioo.mem_nhds (partitionInterval_subset_Ioo hmem i₀ hx₀i)] with x hx
      exact (integrable_kernel_mul_of_bounded hx hk hFm hFb hu).aestronglyMeasurable
    · refine ⟨max |δ| |Λ| * M, ?_⟩
      filter_upwards [isOpen_Ioo.mem_nhds (partitionInterval_subset_Ioo hmem i₀ hx₀i)] with x hx
      filter_upwards [mem_Ioo_ae_omegaMeasure a] with y hy
      have hFy := hFb (u y)
      have hF_abs : |F (u y)| ≤ M := abs_le.mpr ⟨by linarith [hFy.1, hFy.2], hFy.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_kernel_le_max hk hx hy) hF_abs (abs_nonneg _)
        (le_trans (abs_nonneg _) (le_max_left _ _))
    · filter_upwards [ae_continuousAt_kernel_of_mem_partitionInterval ha hpts hmem hcont hx₀i]
        with y hy
      exact hy.tendsto.mul tendsto_const_nhds
  exact hcat.continuousWithinAt

private theorem isPiecewiseContinuousOn_ideOp {a δ Λ M : ℝ} {k : ℝ → ℝ → ℝ}
    {F u : ℝ → ℝ} (ha : 0 < a) (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hFm : Measurable F) (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M)
    (hu : AEStronglyMeasurable u (omegaMeasure a)) :
    IsPiecewiseContinuousOn (Set.Ioo (-a) a) (ideOp a k F u) := by
  rcases hk.2.2 with ⟨n, pts, hpts, hmem, hcont⟩
  rw [isPiecewiseContinuousOn_iff]
  refine ⟨Finset.univ.image pts, ?_⟩
  simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
    continuousOn_ideOp_Ioo_sdiff_range ha hk hpts hmem hcont hFm hFb hu

private theorem norm_ideOp_le_max_bound {a δ Λ M : ℝ} {k : ℝ → ℝ → ℝ}
    {F u : ℝ → ℝ} {x : ℝ} (ha : 0 ≤ a) (hx : x ∈ Set.Ioo (-a) a)
    (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hFm : Measurable F) (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M)
    (hu : AEStronglyMeasurable u (omegaMeasure a)) :
    ‖ideOp a k F u x‖ ≤ 2 * a * (max |δ| |Λ| * M) := by
  rw [ideOp_apply]
  have hint := integrable_kernel_mul_of_bounded hx hk hFm hFb hu
  calc ‖∫ y, k x y * F (u y) ∂(omegaMeasure a)‖
      ≤ ∫ y, ‖k x y * F (u y)‖ ∂(omegaMeasure a) := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℝ, max |δ| |Λ| * M ∂(omegaMeasure a) := by
        refine integral_mono_ae hint.norm (integrable_const _) ?_
        filter_upwards [mem_Ioo_ae_omegaMeasure a] with y hy
        have hFy := hFb (u y)
        have hF_abs : |F (u y)| ≤ M := abs_le.mpr ⟨by linarith [hFy.1, hFy.2], hFy.2⟩
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_kernel_le_max hk hx hy) hF_abs (abs_nonneg _)
          (le_trans (abs_nonneg _) (le_max_left _ _))
    _ = 2 * a * (max |δ| |Λ| * M) := by
        rw [integral_const, smul_eq_mul, omegaMeasure_real_univ ha]

/-- Under `0 < a`, `IsPiecewiseContinuousKernel a δ Λ k`, `Measurable F`,
`∀ y, 0 ≤ F y ∧ F y ≤ M`, and `AEStronglyMeasurable u (omegaMeasure a)`, `ideOp a k F u` belongs
to `L²(omegaMeasure a)`. -/
theorem memLp_ideOp {a δ Λ M : ℝ} {k : ℝ → ℝ → ℝ} {F u : ℝ → ℝ}
    (ha : 0 < a) (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hFm : Measurable F) (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M)
    (hu : AEStronglyMeasurable u (omegaMeasure a)) :
    MemLp (ideOp a k F u) 2 (omegaMeasure a) := by
  have hpc := isPiecewiseContinuousOn_ideOp ha hk hFm hFb hu
  refine MemLp.of_bound hpc.aestronglyMeasurable_of_Ioo (2 * a * (max |δ| |Λ| * M)) ?_
  filter_upwards [mem_Ioo_ae_omegaMeasure a] with x hx
  exact norm_ideOp_le_max_bound ha.le hx hk hFm hFb hu

/-- Under `0 < a`, `IsPiecewiseContinuousKernel a δ Λ k`, `Measurable F`, and
`∀ y, 0 ≤ F y ∧ F y ≤ M`, `ideOp a k F` maps any `AEStronglyMeasurable` function `u` into
`MemPiecewiseContinuousL2 a`. -/
theorem memPiecewiseContinuousL2_ideOp {a δ Λ M : ℝ} {k : ℝ → ℝ → ℝ} {F u : ℝ → ℝ}
    (ha : 0 < a) (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hFm : Measurable F) (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M)
    (hu : AEStronglyMeasurable u (omegaMeasure a)) :
    MemPiecewiseContinuousL2 a (ideOp a k F u) :=
  ⟨memLp_ideOp ha hk hFm hFb hu, isPiecewiseContinuousOn_ideOp ha hk hFm hFb hu⟩

private theorem aestronglyMeasurable_ideOp_iterate {a δ Λ M : ℝ} {k : ℝ → ℝ → ℝ}
    {F u₀ : ℝ → ℝ} (ha : 0 < a) (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hFm : Measurable F) (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M)
    (hu₀ : AEStronglyMeasurable u₀ (omegaMeasure a)) :
    ∀ n : ℕ, AEStronglyMeasurable ((ideOp a k F)^[n] u₀) (omegaMeasure a)
  | 0 => hu₀
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      exact (memLp_ideOp ha hk hFm hFb
        (aestronglyMeasurable_ideOp_iterate ha hk hFm hFb hu₀ n)).aestronglyMeasurable

/-- Under `0 < a`, `IsPiecewiseContinuousKernel a δ Λ k`, `Measurable F`, and
`∀ y, 0 ≤ F y ∧ F y ≤ M`, if `MemPiecewiseContinuousL2 a u₀`, then
`MemPiecewiseContinuousL2 a ((ideOp a k F)^[n] u₀)` for every `n : ℕ`. -/
theorem memPiecewiseContinuousL2_ideOp_iterate {a δ Λ M : ℝ} {k : ℝ → ℝ → ℝ}
    {F u₀ : ℝ → ℝ} (ha : 0 < a) (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hFm : Measurable F) (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M)
    (hu₀ : MemPiecewiseContinuousL2 a u₀) :
    ∀ n : ℕ, MemPiecewiseContinuousL2 a ((ideOp a k F)^[n] u₀)
  | 0 => hu₀
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      exact memPiecewiseContinuousL2_ideOp ha hk hFm hFb
        (memPiecewiseContinuousL2_ideOp_iterate ha hk hFm hFb hu₀ n).aestronglyMeasurable

/-- Under `0 < a`, `IsPiecewiseContinuousKernel a δ Λ k`, `Measurable F`, and
`∀ y, 0 ≤ F y ∧ F y ≤ M`, every stationary solution `IsStationarySolution a k F w` satisfies
`MemPiecewiseContinuousL2 a w`. -/
theorem stationarySolution_memPiecewiseContinuousL2 {a δ Λ M : ℝ} {k : ℝ → ℝ → ℝ}
    {F w : ℝ → ℝ} (ha : 0 < a) (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hFm : Measurable F) (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M)
    (hw : IsStationarySolution a k F w) :
    MemPiecewiseContinuousL2 a w := by
  have hTw := memPiecewiseContinuousL2_ideOp ha hk hFm hFb hw.1
  refine ⟨hTw.1.ae_eq ((mem_Ioo_ae_omegaMeasure a).mono fun x hx ↦ (hw.2 hx).symm), ?_⟩
  rcases hTw.2 with ⟨S, hcont⟩
  refine ⟨S, hcont.congr fun x hx ↦ hw.2 hx.1⟩

/-- Under `0 < a`, `IsPiecewiseContinuousKernel a δ Λ k`, `Measurable F`,
`∀ y, 0 ≤ F y ∧ F y ≤ M`, and `MemPiecewiseContinuousL2 a u₀`, if the iterates
`(ideOp a k F)^[n] u₀` converge pointwise on `Set.Ioo (-a) a` to `w` and
`MemLp w 2 (omegaMeasure a)`, then `MemPiecewiseContinuousL2 a w`. -/
theorem memPiecewiseContinuousL2_of_tendsto_ideOp_iterate {a δ Λ M : ℝ} {k : ℝ → ℝ → ℝ}
    {F u₀ w : ℝ → ℝ} (ha : 0 < a) (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hFm : Measurable F) (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M)
    (hu₀ : MemPiecewiseContinuousL2 a u₀) (hw : MemLp w 2 (omegaMeasure a))
    (hlim : ∀ x ∈ Set.Ioo (-a) a,
      Tendsto (fun n ↦ (ideOp a k F)^[n] u₀ x) atTop (𝓝 (w x))) :
    MemPiecewiseContinuousL2 a w := by
  refine ⟨hw, ?_⟩
  rcases hk.2.2 with ⟨n, pts, hpts, hmem, hcont⟩
  rw [isPiecewiseContinuousOn_iff]
  refine ⟨Finset.univ.image pts, ?_⟩
  intro z hz
  have hz' : z ∈ Set.Ioo (-a) a \ Set.range pts := by
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hz
  rw [← iUnion_partitionInterval_eq ha hpts hmem, Set.mem_iUnion] at hz'
  rcases hz' with ⟨i₀, hzi₀⟩
  obtain ⟨r₀, hr₀, hball⟩ :=
    Metric.mem_nhds_iff.mp ((isOpen_partitionInterval a pts i₀).mem_nhds hzi₀)
  let r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  let D : Set ℝ := Metric.closedBall z r
  have hD_sub : D ⊆ partitionInterval a pts i₀ :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball
  let f : ℕ → ℝ → ℝ := fun m x ↦ (ideOp a k F)^[m + 1] u₀ x
  have hM : 0 ≤ M := (hFb 0).1.trans (hFb 0).2
  have hpeq : IsPointwiseEquicontinuousOn f D := by
    rw [isPointwiseEquicontinuousOn_iff]
    intro ε hε x₀ hx₀D
    have hx₀_part : x₀ ∈ partitionInterval a pts i₀ := hD_sub hx₀D
    have hx₀_Ioo : x₀ ∈ Set.Ioo (-a) a := partitionInterval_subset_Ioo hmem i₀ hx₀_part
    have htend := tendsto_integral_abs_kernel_sub ha hk hpts hmem hcont hx₀_part
    obtain ⟨δ', hδ', hball_int⟩ := Metric.tendsto_nhds_nhds.mp htend (ε / (M + 1)) (by positivity)
    refine ⟨δ', hδ', fun m x hxD hxx₀ ↦ ?_⟩
    have hx_Ioo : x ∈ Set.Ioo (-a) a := partitionInterval_subset_Ioo hmem i₀ (hD_sub hxD)
    have hum : AEStronglyMeasurable ((ideOp a k F)^[m] u₀) (omegaMeasure a) :=
      (memPiecewiseContinuousL2_ideOp_iterate ha hk hFm hFb hu₀ m).aestronglyMeasurable
    have hint_x := integrable_kernel_mul_of_bounded hx_Ioo hk hFm hFb hum
    have hint_x₀ := integrable_kernel_mul_of_bounded hx₀_Ioo hk hFm hFb hum
    have hint_diff : Integrable (fun y ↦ |k x y - k x₀ y|) (omegaMeasure a) :=
      Integrable.of_bound
        (continuous_abs.comp_aestronglyMeasurable ((hk.2.1 x hx_Ioo).sub (hk.2.1 x₀ hx₀_Ioo)))
        (2 * max |δ| |Λ|)
        ((mem_Ioo_ae_omegaMeasure a).mono fun y hy ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          calc |k x y - k x₀ y| ≤ |k x y| + |k x₀ y| := abs_sub _ _
            _ ≤ max |δ| |Λ| + max |δ| |Λ| :=
                add_le_add (abs_kernel_le_max hk hx_Ioo hy) (abs_kernel_le_max hk hx₀_Ioo hy)
            _ = 2 * max |δ| |Λ| := by ring)
    have h_int_nonneg : 0 ≤ ∫ y, |k x y - k x₀ y| ∂(omegaMeasure a) :=
      integral_nonneg fun _ ↦ abs_nonneg _
    have h_int_lt : ∫ y, |k x y - k x₀ y| ∂(omegaMeasure a) < ε / (M + 1) := by
      have hdist := hball_int (by simpa only [Real.dist_eq] using hxx₀)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg h_int_nonneg] at hdist
    calc |f m x - f m x₀|
        = |∫ y, (k x y - k x₀ y) * F ((ideOp a k F)^[m] u₀ y) ∂(omegaMeasure a)| := by
          simp only [f, Function.iterate_succ_apply', ideOp_apply, ← integral_sub hint_x hint_x₀,
            ← sub_mul]
      _ ≤ ∫ y, |(k x y - k x₀ y) * F ((ideOp a k F)^[m] u₀ y)| ∂(omegaMeasure a) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y, M * |k x y - k x₀ y| ∂(omegaMeasure a) := by
          refine integral_mono_ae ((hint_x.sub hint_x₀).congr
            (.of_forall fun _ ↦ by simp [sub_mul])).abs (hint_diff.const_mul M) ?_
          filter_upwards with y
          have hFy := hFb ((ideOp a k F)^[m] u₀ y)
          rw [abs_mul, abs_of_nonneg hFy.1, mul_comm]
          exact mul_le_mul_of_nonneg_right hFy.2 (abs_nonneg _)
      _ = M * ∫ y, |k x y - k x₀ y| ∂(omegaMeasure a) := integral_const_mul _ _
      _ ≤ (M + 1) * ∫ y, |k x y - k x₀ y| ∂(omegaMeasure a) :=
          mul_le_mul_of_nonneg_right (by linarith) h_int_nonneg
      _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left h_int_lt (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hueq : IsUniformlyEquicontinuousOn f D :=
    isUniformlyEquicontinuousOn_of_isPointwiseEquicontinuousOn (isCompact_closedBall z r) hpeq
  rw [isUniformlyEquicontinuousOn_iff] at hueq
  have hwD : ContinuousOn w D := by
    rw [Metric.continuousOn_iff]
    intro x₀ hx₀D ε hε
    obtain ⟨δ', hδ', hδ'_spec⟩ := hueq (ε / 3) (by positivity)
    refine ⟨δ', hδ', fun x hxD hxx₀ ↦ ?_⟩
    rw [Real.dist_eq] at hxx₀ ⊢
    have hfx : Tendsto (fun m ↦ f m x) atTop (𝓝 (w x)) :=
      (hlim x (partitionInterval_subset_Ioo hmem i₀ (hD_sub hxD))).comp (tendsto_add_atTop_nat 1)
    have hfx₀ : Tendsto (fun m ↦ f m x₀) atTop (𝓝 (w x₀)) :=
      (hlim x₀ (partitionInterval_subset_Ioo hmem i₀ (hD_sub hx₀D))).comp
        (tendsto_add_atTop_nat 1)
    have hev_x : ∀ᶠ m in atTop, |f m x - w x| < ε / 3 :=
      (Metric.tendsto_nhds.mp hfx (ε / 3) (by positivity)).mono fun m hm ↦ by
        simpa only [Real.dist_eq] using hm
    have hev_x₀ : ∀ᶠ m in atTop, |f m x₀ - w x₀| < ε / 3 :=
      (Metric.tendsto_nhds.mp hfx₀ (ε / 3) (by positivity)).mono fun m hm ↦ by
        simpa only [Real.dist_eq] using hm
    obtain ⟨m, hmx, hmx₀⟩ := (hev_x.and hev_x₀).exists
    have hm_diff := hδ'_spec m x hxD x₀ hx₀D hxx₀
    rw [abs_sub_comm (f m x) (w x)] at hmx
    linarith [abs_sub_le (w x) (f m x) (w x₀), abs_sub_le (f m x) (f m x₀) (w x₀)]
  have hzD_nhds : D ∈ 𝓝 z := Metric.closedBall_mem_nhds z hr
  exact (hwD.continuousAt hzD_nhds).continuousWithinAt

end MappingAndSpaceX

/-! ### Lemma 5: Monotonicity of iterates -/

section Monotonicity

/-- Under `0 < a`, `0 ≤ δ`, `IsPiecewiseContinuousKernel a δ Λ k`, `Measurable F`,
`∀ y, 0 ≤ F y ∧ F y ≤ M`, `Monotone F`, `AEStronglyMeasurable u₀ (omegaMeasure a)`, and
`AEStronglyMeasurable v₀ (omegaMeasure a)`, iterates of `ideOp a k F` preserve pointwise order
`u₀ x ≤ v₀ x` on `Set.Ioo (-a) a`. -/
theorem ideOp_iterate_mono_on {a δ Λ M : ℝ} {k : ℝ → ℝ → ℝ} {F u₀ v₀ : ℝ → ℝ}
    (ha : 0 < a) (hδ : 0 ≤ δ) (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hFm : Measurable F) (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M) (hF_mono : Monotone F)
    (hu₀ : AEStronglyMeasurable u₀ (omegaMeasure a))
    (hv₀ : AEStronglyMeasurable v₀ (omegaMeasure a))
    (huv : ∀ x ∈ Set.Ioo (-a) a, u₀ x ≤ v₀ x) :
    ∀ n : ℕ, ∀ x ∈ Set.Ioo (-a) a, (ideOp a k F)^[n] u₀ x ≤ (ideOp a k F)^[n] v₀ x
  | 0, x, hx => huv x hx
  | n + 1, x, hx => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hum := aestronglyMeasurable_ideOp_iterate ha hk hFm hFb hu₀ n
      have hvm := aestronglyMeasurable_ideOp_iterate ha hk hFm hFb hv₀ n
      exact ideOp_mono_on hx hδ hk hF_mono
        (integrable_kernel_mul_of_bounded hx hk hFm hFb hum)
        (integrable_kernel_mul_of_bounded hx hk hFm hFb hvm)
        (ideOp_iterate_mono_on ha hδ hk hFm hFb hF_mono hu₀ hv₀ huv n)

/-- Under `0 < a`, `0 ≤ δ`, `IsPiecewiseContinuousKernel a δ Λ k`, `Measurable F`,
`∀ y, 0 ≤ F y ∧ F y ≤ M`, `Monotone F`, and `AEStronglyMeasurable u₀ (omegaMeasure a)`, if
`u₀ ≤ ideOp a k F u₀` on `Set.Ioo (-a) a`, then `n ↦ (ideOp a k F)^[n] u₀ x` is monotone on `ℕ`
for every `x ∈ Set.Ioo (-a) a`. -/
theorem monotone_ideOp_iterate {a δ Λ M : ℝ} {k : ℝ → ℝ → ℝ} {F u₀ : ℝ → ℝ}
    (ha : 0 < a) (hδ : 0 ≤ δ) (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hFm : Measurable F) (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M) (hF_mono : Monotone F)
    (hu₀ : AEStronglyMeasurable u₀ (omegaMeasure a))
    (h01 : ∀ x ∈ Set.Ioo (-a) a, u₀ x ≤ ideOp a k F u₀ x) :
    ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Set.Ioo (-a) a,
      (ideOp a k F)^[m] u₀ x ≤ (ideOp a k F)^[n] u₀ x := by
  have hstep : ∀ j : ℕ, ∀ x ∈ Set.Ioo (-a) a,
      (ideOp a k F)^[j] u₀ x ≤ (ideOp a k F)^[j + 1] u₀ x := fun j x hx ↦ by
    rw [Function.iterate_succ_apply]
    exact ideOp_iterate_mono_on ha hδ hk hFm hFb hF_mono hu₀
      (aestronglyMeasurable_ideOp_iterate ha hk hFm hFb hu₀ 1) h01 j x hx
  intro m n hmn x hx
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hstep _ x hx)

/-- Under `0 < a`, `0 ≤ δ`, `IsPiecewiseContinuousKernel a δ Λ k`, `Measurable F`,
`∀ y, 0 ≤ F y ∧ F y ≤ M`, `Monotone F`, and `AEStronglyMeasurable u₀ (omegaMeasure a)`, if
`ideOp a k F u₀ ≤ u₀` on `Set.Ioo (-a) a`, then `n ↦ (ideOp a k F)^[n] u₀ x` is antitone on `ℕ`
for every `x ∈ Set.Ioo (-a) a`. -/
theorem antitone_ideOp_iterate {a δ Λ M : ℝ} {k : ℝ → ℝ → ℝ} {F u₀ : ℝ → ℝ}
    (ha : 0 < a) (hδ : 0 ≤ δ) (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hFm : Measurable F) (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M) (hF_mono : Monotone F)
    (hu₀ : AEStronglyMeasurable u₀ (omegaMeasure a))
    (h10 : ∀ x ∈ Set.Ioo (-a) a, ideOp a k F u₀ x ≤ u₀ x) :
    ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Set.Ioo (-a) a,
      (ideOp a k F)^[n] u₀ x ≤ (ideOp a k F)^[m] u₀ x := by
  have hstep : ∀ j : ℕ, ∀ x ∈ Set.Ioo (-a) a,
      (ideOp a k F)^[j + 1] u₀ x ≤ (ideOp a k F)^[j] u₀ x := fun j x hx ↦ by
    rw [Function.iterate_succ_apply]
    exact ideOp_iterate_mono_on ha hδ hk hFm hFb hF_mono
      (aestronglyMeasurable_ideOp_iterate ha hk hFm hFb hu₀ 1) hu₀ h10 j x hx
  intro m n hmn x hx
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact (hstep _ x hx).trans ih

end Monotonicity

/-! ### Lemma 6: Stationary limit and $L^2$ convergence -/

section L2Convergence

/-- Under `0 < a`, `0 ≤ δ`, `IsPiecewiseContinuousKernel a δ Λ k`, `ContinuousOn F (Set.Ici 0)`,
`Measurable F`, `∀ y, 0 ≤ F y ∧ F y ≤ M`, and `AEStronglyMeasurable u₀ (omegaMeasure a)`, any
pointwise limit `w` on `Set.Ioo (-a) a` of `(ideOp a k F)^[n] u₀` satisfies
`IsStationarySolution a k F w`. -/
theorem isStationarySolution_of_tendsto_ideOp_iterate {a δ Λ M : ℝ} {k : ℝ → ℝ → ℝ}
    {F u₀ w : ℝ → ℝ} (ha : 0 < a) (hδ : 0 ≤ δ)
    (hk : IsPiecewiseContinuousKernel a δ Λ k) (hFc : ContinuousOn F (Set.Ici 0))
    (hFm : Measurable F) (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M)
    (hu₀ : AEStronglyMeasurable u₀ (omegaMeasure a))
    (hlim : ∀ x ∈ Set.Ioo (-a) a,
      Tendsto (fun n ↦ (ideOp a k F)^[n] u₀ x) atTop (𝓝 (w x))) :
    IsStationarySolution a k F w := by
  have hw_meas : AEStronglyMeasurable w (omegaMeasure a) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (aestronglyMeasurable_ideOp_iterate ha hk hFm hFb hu₀)
      ((mem_Ioo_ae_omegaMeasure a).mono fun x hx ↦ hlim x hx)
  refine ⟨hw_meas, fun x hx ↦ ?_⟩
  have h_succ_nonneg : ∀ m : ℕ, ∀ y ∈ Set.Ioo (-a) a, 0 ≤ (ideOp a k F)^[m + 1] u₀ y :=
    fun m y hy ↦ by
      rw [Function.iterate_succ_apply']
      exact ideOp_nonneg hy hδ hk fun z ↦ (hFb z).1
  have hw_nonneg : ∀ y ∈ Set.Ioo (-a) a, 0 ≤ w y := fun y hy ↦
    ge_of_tendsto ((hlim y hy).comp (tendsto_add_atTop_nat 1))
      (Eventually.of_forall fun m ↦ h_succ_nonneg m y hy)
  have hlim_int : Tendsto (fun m ↦ (ideOp a k F)^[m + 2] u₀ x) atTop (𝓝 (ideOp a k F w x)) := by
    have heq : (fun m ↦ (ideOp a k F)^[m + 2] u₀ x) =
        fun m ↦ ∫ y, k x y * F ((ideOp a k F)^[m + 1] u₀ y) ∂(omegaMeasure a) := by
      funext m
      rw [Function.iterate_succ_apply', ideOp_apply]
    rw [heq, ideOp_apply]
    refine tendsto_integral_filter_of_norm_le_const (l := atTop) ?_ ?_ ?_
    · exact Eventually.of_forall fun m ↦
        (integrable_kernel_mul_of_bounded hx hk hFm hFb
          (aestronglyMeasurable_ideOp_iterate ha hk hFm hFb hu₀ (m + 1))).aestronglyMeasurable
    · refine ⟨max |δ| |Λ| * M, Eventually.of_forall fun m ↦ ?_⟩
      filter_upwards [mem_Ioo_ae_omegaMeasure a] with y hy
      have hFy := hFb ((ideOp a k F)^[m + 1] u₀ y)
      have hF_abs : |F ((ideOp a k F)^[m + 1] u₀ y)| ≤ M :=
        abs_le.mpr ⟨by linarith [hFy.1, hFy.2], hFy.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_kernel_le_max hk hx hy) hF_abs (abs_nonneg _)
        (le_trans (abs_nonneg _) (le_max_left _ _))
    · filter_upwards [mem_Ioo_ae_omegaMeasure a] with y hy
      have h_within : Tendsto (fun m ↦ (ideOp a k F)^[m + 1] u₀ y) atTop (𝓝[Set.Ici 0] (w y)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((hlim y hy).comp (tendsto_add_atTop_nat 1))
          (Eventually.of_forall fun m ↦ h_succ_nonneg m y hy)
      have hF_lim : Tendsto (fun m ↦ F ((ideOp a k F)^[m + 1] u₀ y)) atTop (𝓝 (F (w y))) :=
        (hFc (w y) (hw_nonneg y hy)).tendsto.comp h_within
      exact tendsto_const_nhds.mul hF_lim
  have hlim_w : Tendsto (fun m ↦ (ideOp a k F)^[m + 2] u₀ x) atTop (𝓝 (w x)) :=
    (hlim x hx).comp (tendsto_add_atTop_nat 2)
  exact tendsto_nhds_unique hlim_w hlim_int

/-- Under `0 < a`, `IsPiecewiseContinuousKernel a δ Λ k`, `Measurable F`,
`∀ y, 0 ≤ F y ∧ F y ≤ M`, and `AEStronglyMeasurable u₀ (omegaMeasure a)`, if
`(ideOp a k F)^[n] u₀` converges pointwise on `Set.Ioo (-a) a` to `w`, then
`eLpNorm (fun x ↦ (ideOp a k F)^[n] u₀ x - w x) 2 (omegaMeasure a)` converges to `0`. -/
theorem tendsto_eLpNorm_ideOp_iterate_of_tendsto {a δ Λ M : ℝ} {k : ℝ → ℝ → ℝ}
    {F u₀ w : ℝ → ℝ} (ha : 0 < a) (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hFm : Measurable F) (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M)
    (hu₀ : AEStronglyMeasurable u₀ (omegaMeasure a))
    (hlim : ∀ x ∈ Set.Ioo (-a) a,
      Tendsto (fun n ↦ (ideOp a k F)^[n] u₀ x) atTop (𝓝 (w x))) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ (ideOp a k F)^[n] u₀ x - w x) 2 (omegaMeasure a))
      atTop (𝓝 0) := by
  have hM : 0 ≤ M := (hFb 0).1.trans (hFb 0).2
  let B : ℝ := 2 * a * (max |δ| |Λ| * M)
  have hB : 0 ≤ B := by positivity
  have h_succ_bound : ∀ m : ℕ, ∀ x ∈ Set.Ioo (-a) a,
      ‖(ideOp a k F)^[m + 1] u₀ x‖ ≤ B := fun m x hx ↦ by
    rw [Function.iterate_succ_apply']
    exact norm_ideOp_le_max_bound ha.le hx hk hFm hFb
      (aestronglyMeasurable_ideOp_iterate ha hk hFm hFb hu₀ m)
  have hw_bound : ∀ x ∈ Set.Ioo (-a) a, ‖w x‖ ≤ B := fun x hx ↦
    le_of_tendsto ((hlim x hx).comp (tendsto_add_atTop_nat 1)).norm
      (Eventually.of_forall fun m ↦ h_succ_bound m x hx)
  let C : NNReal := (2 * B).toNNReal
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (l := atTop) (q := 2) (by norm_num)
    (Eventually.of_forall (aestronglyMeasurable_ideOp_iterate ha hk hFm hFb hu₀))
    (bound := fun _ ↦ (1 : ℝ)) (memLp_const (1 : ℝ)) (C := C) ?_ ?_
  · refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    cases n with
    | zero => omega
    | succ m =>
      filter_upwards [mem_Ioo_ae_omegaMeasure a] with x hx
      calc ‖(ideOp a k F)^[m + 1] u₀ x - w x‖ₑ
          ≤ ‖(ideOp a k F)^[m + 1] u₀ x‖ₑ + ‖w x‖ₑ := eNorm_sub_le
        _ ≤ ENNReal.ofReal B + ENNReal.ofReal B := by
            rw [← ofReal_norm, ← ofReal_norm]
            exact add_le_add (ENNReal.ofReal_le_ofReal (h_succ_bound m x hx))
              (ENNReal.ofReal_le_ofReal (hw_bound x hx))
        _ = ENNReal.ofReal (2 * B) := by rw [← ENNReal.ofReal_add hB hB, two_mul]
        _ = (C : ENNReal) * ‖(1 : ℝ)‖ₑ := by simp only [eNorm_one, mul_one]; rfl
  · exact (mem_Ioo_ae_omegaMeasure a).mono fun x hx ↦ hlim x hx

/-- Under `0 < a`, `IsPiecewiseContinuousKernel a δ Λ k`, `Measurable F`,
`∀ y, 0 ≤ F y ∧ F y ≤ M`, `∀ n, MemLp ((ideOp a k F)^[n] u₀) 2 (omegaMeasure a)`, and
`MemLp w 2 (omegaMeasure a)`, if `(ideOp a k F)^[n] u₀` converges pointwise on
`Set.Ioo (-a) a` to `w`, then `(hu_mem n).toLp ((ideOp a k F)^[n] u₀)` converges to
`hw_mem.toLp w` in `Lp ℝ 2 (omegaMeasure a)`. -/
theorem tendsto_toLp_ideOp_iterate_of_tendsto {a δ Λ M : ℝ} {k : ℝ → ℝ → ℝ}
    {F u₀ w : ℝ → ℝ} (ha : 0 < a) (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hFm : Measurable F) (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M)
    (hu_mem : ∀ n : ℕ, MemLp ((ideOp a k F)^[n] u₀) 2 (omegaMeasure a))
    (hw_mem : MemLp w 2 (omegaMeasure a))
    (hlim : ∀ x ∈ Set.Ioo (-a) a,
      Tendsto (fun n ↦ (ideOp a k F)^[n] u₀ x) atTop (𝓝 (w x))) :
    Tendsto (fun n ↦ (hu_mem n).toLp ((ideOp a k F)^[n] u₀)) atTop (𝓝 (hw_mem.toLp w)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : (fun n ↦ ‖(hu_mem n).toLp ((ideOp a k F)^[n] u₀) - hw_mem.toLp w‖) =
      fun n ↦ (eLpNorm (fun x ↦ (ideOp a k F)^[n] u₀ x - w x) 2 (omegaMeasure a)).toReal := by
    funext n
    rw [← MemLp.toLp_sub, Lp.norm_toLp]
    rfl
  rw [hnorm]
  have h0 : ENNReal.toReal 0 = 0 := ENNReal.toReal_zero
  rw [← h0]
  exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
    (tendsto_eLpNorm_ideOp_iterate_of_tendsto ha hk hFm hFb (hu_mem 0).aestronglyMeasurable hlim)

end L2Convergence

/-! ### Lemma 1: Nonnegativity and positivity of stationary solutions -/

section Positivity

/-- Whenever `0 ≤ δ`, `IsPiecewiseContinuousKernel a δ Λ k`, `∀ y, 0 ≤ F y`, and
`IsStationarySolution a k F w`, `0 ≤ w x` for every `x ∈ Set.Ioo (-a) a`. -/
theorem isNonneg_of_isStationarySolution {a δ Λ : ℝ} {k : ℝ → ℝ → ℝ} {F w : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hF : ∀ y, 0 ≤ F y) (hw : IsStationarySolution a k F w) :
    ∀ x ∈ Set.Ioo (-a) a, 0 ≤ w x := fun x hx ↦ by
  rw [hw.2 hx]
  exact ideOp_nonneg hx hδ hk hF

/-- Whenever `0 < a`, `0 < δ`, `IsPiecewiseContinuousKernel a δ Λ k`, `∀ y, 0 ≤ F y ∧ F y ≤ M`,
`IsSublinearGrowth F r₀`, and `IsStationarySolution a k F w` with `∃ z ∈ Set.Ioo (-a) a, w z ≠ 0`,
there exists `c > 0` such that `c ≤ w x` for every `x ∈ Set.Ioo (-a) a`. -/
theorem exists_pos_le_of_isStationarySolution_of_ne_zero {a δ Λ M r₀ : ℝ}
    {k : ℝ → ℝ → ℝ} {F w : ℝ → ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hk : IsPiecewiseContinuousKernel a δ Λ k) (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M)
    (hF₃ : IsSublinearGrowth F r₀) (hw : IsStationarySolution a k F w)
    (hne : ∃ z ∈ Set.Ioo (-a) a, w z ≠ 0) :
    ∃ c > 0, ∀ x ∈ Set.Ioo (-a) a, c ≤ w x := by
  have hFm : Measurable F := measurable_of_isSublinearGrowth hF₃
  have hF_mono : Monotone F := monotone_of_isSublinearGrowth hF₃
  have hw_nn : ∀ x ∈ Set.Ioo (-a) a, 0 ≤ w x :=
    isNonneg_of_isStationarySolution hδ.le hk (fun y ↦ (hFb y).1) hw
  have hIntFw : Integrable (fun y ↦ F (w y)) (omegaMeasure a) :=
    integrable_apply_of_bounded hFm hFb hw.1
  by_cases hF0 : 0 < F 0
  · refine ⟨2 * a * δ * F 0, by positivity, fun x hx ↦ ?_⟩
    rw [hw.2 hx, ideOp_apply]
    have hconst : 2 * a * δ * F 0 = ∫ _ : ℝ, δ * F 0 ∂(omegaMeasure a) := by
      rw [integral_const, smul_eq_mul, omegaMeasure_real_univ ha.le]
      ring
    rw [hconst]
    refine integral_mono_ae (integrable_const _)
      (integrable_kernel_mul_of_bounded hx hk hFm hFb hw.1) ?_
    filter_upwards [mem_Ioo_ae_omegaMeasure a] with y hy
    exact mul_le_mul (hk.1 x hx y hy).1.le (hF_mono (hw_nn y hy)) hF0.le
      (hδ.le.trans (hk.1 x hx y hy).1.le)
  · have hInt_pos : 0 < ∫ y, F (w y) ∂(omegaMeasure a) := by
      refine lt_of_le_of_ne (integral_nonneg fun y ↦ (hFb (w y)).1) (fun h0 ↦ ?_)
      have hzero : (fun y ↦ F (w y)) =ᵐ[omegaMeasure a] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun y ↦ (hFb (w y)).1) hIntFw).mp h0.symm
      obtain ⟨z, hz, hwz⟩ := hne
      apply hwz
      rw [hw.2 hz, ideOp_apply]
      calc ∫ y, k z y * F (w y) ∂(omegaMeasure a)
          = ∫ _ : ℝ, (0 : ℝ) ∂(omegaMeasure a) :=
            integral_congr_ae (hzero.mono fun y hy ↦ by
              dsimp only; simp only [Pi.zero_apply] at hy; rw [hy, mul_zero])
        _ = 0 := integral_zero ℝ ℝ
    refine ⟨δ * ∫ y, F (w y) ∂(omegaMeasure a), mul_pos hδ hInt_pos, fun x hx ↦ ?_⟩
    rw [hw.2 hx, ideOp_apply, ← integral_const_mul]
    refine integral_mono_ae (hIntFw.const_mul δ)
      (integrable_kernel_mul_of_bounded hx hk hFm hFb hw.1) ?_
    filter_upwards [mem_Ioo_ae_omegaMeasure a] with y hy
    exact mul_le_mul_of_nonneg_right (hk.1 x hx y hy).1.le (hFb (w y)).1

/-- Whenever `0 < a`, `0 < δ`, `IsPiecewiseContinuousKernel a δ Λ k`, `∀ y, 0 ≤ F y ∧ F y ≤ M`,
`IsSublinearGrowth F r₀`, and `IsStationarySolution a k F w` with `∃ z ∈ Set.Ioo (-a) a, w z ≠ 0`,
`0 < w x` for every `x ∈ Set.Ioo (-a) a`. -/
theorem pos_of_isStationarySolution_of_ne_zero {a δ Λ M r₀ : ℝ}
    {k : ℝ → ℝ → ℝ} {F w : ℝ → ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hk : IsPiecewiseContinuousKernel a δ Λ k) (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M)
    (hF₃ : IsSublinearGrowth F r₀) (hw : IsStationarySolution a k F w)
    (hne : ∃ z ∈ Set.Ioo (-a) a, w z ≠ 0) :
    ∀ x ∈ Set.Ioo (-a) a, 0 < w x := by
  obtain ⟨c, hc_pos, hc_le⟩ :=
    exists_pos_le_of_isStationarySolution_of_ne_zero ha hδ hk hFb hF₃ hw hne
  exact fun x hx ↦ hc_pos.trans_le (hc_le x hx)

end Positivity

/-! ### Lemma 2 & Corollary 2: Sub- and super-solution comparison and uniqueness -/

section ComparisonAndUniqueness

/-- Sub-solution and super-solution comparison for `AEStronglyMeasurable` functions: when `0 < a`,
`0 < δ`, `IsPiecewiseContinuousKernel a δ Λ k`, `∀ y, 0 ≤ F y ∧ F y ≤ M`, and
`IsSublinearGrowth F r₀`, if `u` and `v` are `AEStronglyMeasurable` with respect to `omegaMeasure a`
and satisfy `ideOp a k F u x ≤ u x`, `v x ≤ ideOp a k F v x`, and `0 < u x` for all
`x ∈ Set.Ioo (-a) a`, then `v x ≤ u x` for all `x ∈ Set.Ioo (-a) a`. -/
theorem le_of_ideOp_sub_super_aestronglyMeasurable {a δ Λ M r₀ : ℝ} {k : ℝ → ℝ → ℝ}
    {F u v : ℝ → ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hk : IsPiecewiseContinuousKernel a δ Λ k) (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M)
    (hF₃ : IsSublinearGrowth F r₀)
    (hu : AEStronglyMeasurable u (omegaMeasure a))
    (hv : AEStronglyMeasurable v (omegaMeasure a))
    (hu_super : ∀ x ∈ Set.Ioo (-a) a, ideOp a k F u x ≤ u x)
    (hv_sub : ∀ x ∈ Set.Ioo (-a) a, v x ≤ ideOp a k F v x)
    (hu_pos : ∀ x ∈ Set.Ioo (-a) a, 0 < u x) :
    ∀ x ∈ Set.Ioo (-a) a, v x ≤ u x := by
  have hFm : Measurable F := measurable_of_isSublinearGrowth hF₃
  have hF_mono : Monotone F := monotone_of_isSublinearGrowth hF₃
  have h0 : (0 : ℝ) ∈ Set.Ioo (-a) a := ⟨neg_lt_zero.mpr ha, ha⟩
  have hΛ : 0 < Λ := hδ.trans ((hk.1 0 h0 0 h0).1.trans_le (hk.1 0 h0 0 h0).2)
  have hM : 0 ≤ M := (hFb 0).1.trans (hFb 0).2
  have hIntFu : Integrable (fun y ↦ F (u y)) (omegaMeasure a) :=
    integrable_apply_of_bounded hFm hFb hu
  have hIntFu_pos : 0 < ∫ y, F (u y) ∂(omegaMeasure a) :=
    integral_pos_of_pos_on_Ioo ha hIntFu fun y hy ↦
      pos_of_pos_of_isSublinearGrowth hF₃ (hu_pos y hy)
  let c : ℝ := δ * ∫ y, F (u y) ∂(omegaMeasure a)
  have hc_pos : 0 < c := mul_pos hδ hIntFu_pos
  have hc_le : ∀ x ∈ Set.Ioo (-a) a, c ≤ u x := fun x hx ↦ by
    calc c = ∫ y, δ * F (u y) ∂(omegaMeasure a) := (integral_const_mul _ _).symm
      _ ≤ ∫ y, k x y * F (u y) ∂(omegaMeasure a) := by
          refine integral_mono_ae (hIntFu.const_mul δ)
            (integrable_kernel_mul_of_bounded hx hk hFm hFb hu) ?_
          filter_upwards [mem_Ioo_ae_omegaMeasure a] with y hy
          exact mul_le_mul_of_nonneg_right (hk.1 x hx y hy).1.le (hFb (u y)).1
      _ = ideOp a k F u x := (ideOp_apply a k F u x).symm
      _ ≤ u x := hu_super x hx
  have hv_le : ∀ x ∈ Set.Ioo (-a) a, v x ≤ 2 * a * Λ * M := fun x hx ↦
    (hv_sub x hx).trans (ideOp_le_bound ha.le hx hΛ.le hk hFb)
  let S : Set ℝ := (fun x ↦ v x / u x) '' Set.Ioo (-a) a
  have hS_ne : S.Nonempty := ⟨v 0 / u 0, 0, h0, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨(2 * a * Λ * M) / c, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine (div_le_iff₀ (hu_pos x hx)).mpr ?_
    calc v x ≤ 2 * a * Λ * M := hv_le x hx
      _ = ((2 * a * Λ * M) / c) * c := (div_mul_cancel₀ _ hc_pos.ne').symm
      _ ≤ ((2 * a * Λ * M) / c) * u x :=
          mul_le_mul_of_nonneg_left (hc_le x hx) (by positivity)
  let α₀ : ℝ := sSup S
  have hα₀_le : α₀ ≤ 1 := by
    by_contra hα₀_gt
    push Not at hα₀_gt
    have hv_le_αu : ∀ y ∈ Set.Ioo (-a) a, v y ≤ α₀ * u y := fun y hy ↦
      (div_le_iff₀ (hu_pos y hy)).mp (le_csSup hS_bdd ⟨y, hy, rfl⟩)
    let g : ℝ → ℝ := fun y ↦ α₀ * F (u y) - F (α₀ * u y)
    have hInt_g : Integrable g (omegaMeasure a) :=
      (hIntFu.const_mul α₀).sub (integrable_apply_of_bounded hFm hFb (hu.const_mul α₀))
    have hg_pos : ∀ y ∈ Set.Ioo (-a) a, 0 < g y := fun y hy ↦
      sub_pos.mpr (mul_apply_lt_apply_mul hF₃ hα₀_gt (hu_pos y hy))
    have hInt_g_pos : 0 < ∫ y, g y ∂(omegaMeasure a) :=
      integral_pos_of_pos_on_Ioo ha hInt_g hg_pos
    let η : ℝ := δ * ∫ y, g y ∂(omegaMeasure a)
    have hη_pos : 0 < η := mul_pos hδ hInt_g_pos
    have hη_le : ∀ x ∈ Set.Ioo (-a) a, η ≤ α₀ * u x - v x := fun x hx ↦ by
      have hint_ku := integrable_kernel_mul_of_bounded hx hk hFm hFb hu
      have hint_kv := integrable_kernel_mul_of_bounded hx hk hFm hFb hv
      calc η = ∫ y, δ * g y ∂(omegaMeasure a) := (integral_const_mul _ _).symm
        _ ≤ ∫ y, (α₀ * (k x y * F (u y)) - k x y * F (v y)) ∂(omegaMeasure a) := by
            refine integral_mono_ae (hInt_g.const_mul δ) ((hint_ku.const_mul α₀).sub hint_kv) ?_
            filter_upwards [mem_Ioo_ae_omegaMeasure a] with y hy
            have hFg : g y ≤ α₀ * F (u y) - F (v y) :=
              sub_le_sub_left (hF_mono (hv_le_αu y hy)) _
            calc δ * g y ≤ k x y * g y :=
                  mul_le_mul_of_nonneg_right (hk.1 x hx y hy).1.le (hg_pos y hy).le
              _ ≤ k x y * (α₀ * F (u y) - F (v y)) :=
                  mul_le_mul_of_nonneg_left hFg (hδ.le.trans (hk.1 x hx y hy).1.le)
              _ = α₀ * (k x y * F (u y)) - k x y * F (v y) := by ring
        _ = α₀ * ideOp a k F u x - ideOp a k F v x := by
            rw [integral_sub (hint_ku.const_mul α₀) hint_kv, integral_const_mul,
              ← ideOp_apply, ← ideOp_apply]
        _ ≤ α₀ * u x - v x :=
            sub_le_sub (mul_le_mul_of_nonneg_left (hu_super x hx) (zero_le_one.trans hα₀_gt.le))
              (hv_sub x hx)
    let B : ℝ := max 1 (2 * a * Λ * M)
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h_ratio_le : ∀ x ∈ Set.Ioo (-a) a, v x / u x ≤ max 1 (α₀ - η / B) := fun x hx ↦ by
      by_cases hu_big : 2 * a * Λ * M < u x
      · exact ((div_le_one (hu_pos x hx)).mpr ((hv_le x hx).trans hu_big.le)).trans
          (le_max_left _ _)
      · push Not at hu_big
        have hu_le_B : u x ≤ B := hu_big.trans (le_max_right _ _)
        have hv_sub_η : v x ≤ α₀ * u x - η := by linarith [hη_le x hx]
        have hdiv : v x / u x ≤ α₀ - η / u x := by
          rw [div_le_iff₀ (hu_pos x hx), sub_mul, div_mul_cancel₀ _ (hu_pos x hx).ne']
          exact hv_sub_η
        have hη_div : η / B ≤ η / u x :=
          div_le_div_of_nonneg_left hη_pos.le (hu_pos x hx) hu_le_B
        exact (hdiv.trans (sub_le_sub_left hη_div α₀)).trans (le_max_right _ _)
    have h_sup_le : α₀ ≤ max 1 (α₀ - η / B) := by
      refine csSup_le hS_ne ?_
      rintro _ ⟨x, hx, rfl⟩
      exact h_ratio_le x hx
    have h_lt_α₀ : max 1 (α₀ - η / B) < α₀ :=
      max_lt hα₀_gt (sub_lt_self α₀ (div_pos hη_pos hB_pos))
    exact h_lt_α₀.not_ge h_sup_le
  intro x hx
  exact (div_le_one (hu_pos x hx)).mp ((le_csSup hS_bdd ⟨x, hx, rfl⟩).trans hα₀_le)

/-- Sub-solution and super-solution comparison for functions satisfying
`MemPiecewiseContinuousL2 a`: when `0 < a`, `0 < δ`, `IsPiecewiseContinuousKernel a δ Λ k`,
`∀ y, 0 ≤ F y ∧ F y ≤ M`, and `IsSublinearGrowth F r₀`, if `MemPiecewiseContinuousL2 a u`,
`MemPiecewiseContinuousL2 a v`, `ideOp a k F u x ≤ u x`, `v x ≤ ideOp a k F v x`, and
`0 < u x` for all `x ∈ Set.Ioo (-a) a`, then `v x ≤ u x` for all `x ∈ Set.Ioo (-a) a`. -/
theorem le_of_ideOp_sub_super {a δ Λ M r₀ : ℝ} {k : ℝ → ℝ → ℝ}
    {F u v : ℝ → ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hk : IsPiecewiseContinuousKernel a δ Λ k) (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M)
    (hF₃ : IsSublinearGrowth F r₀)
    (hu : MemPiecewiseContinuousL2 a u) (hv : MemPiecewiseContinuousL2 a v)
    (hu_super : ∀ x ∈ Set.Ioo (-a) a, ideOp a k F u x ≤ u x)
    (hv_sub : ∀ x ∈ Set.Ioo (-a) a, v x ≤ ideOp a k F v x)
    (hu_pos : ∀ x ∈ Set.Ioo (-a) a, 0 < u x) :
    ∀ x ∈ Set.Ioo (-a) a, v x ≤ u x :=
  le_of_ideOp_sub_super_aestronglyMeasurable ha hδ hk hFb hF₃
    hu.aestronglyMeasurable hv.aestronglyMeasurable hu_super hv_sub hu_pos

/-- Uniqueness of nonzero stationary solutions among `AEStronglyMeasurable` functions: when
`0 < a`, `0 < δ`, `IsPiecewiseContinuousKernel a δ Λ k`, `∀ y, 0 ≤ F y ∧ F y ≤ M`, and
`IsSublinearGrowth F r₀`, any two stationary solutions `IsStationarySolution a k F u` and
`IsStationarySolution a k F v` that are each nonzero at some point of `Set.Ioo (-a) a` satisfy
`Set.EqOn u v (Set.Ioo (-a) a)`. -/
theorem stationarySolution_eqOn_of_ne_zero_aestronglyMeasurable {a δ Λ M r₀ : ℝ}
    {k : ℝ → ℝ → ℝ} {F u v : ℝ → ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hk : IsPiecewiseContinuousKernel a δ Λ k) (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M)
    (hF₃ : IsSublinearGrowth F r₀)
    (hu_stat : IsStationarySolution a k F u) (hv_stat : IsStationarySolution a k F v)
    (hu_ne : ∃ x ∈ Set.Ioo (-a) a, u x ≠ 0) (hv_ne : ∃ x ∈ Set.Ioo (-a) a, v x ≠ 0) :
    Set.EqOn u v (Set.Ioo (-a) a) := by
  have hu_pos := pos_of_isStationarySolution_of_ne_zero ha hδ hk hFb hF₃ hu_stat hu_ne
  have hv_pos := pos_of_isStationarySolution_of_ne_zero ha hδ hk hFb hF₃ hv_stat hv_ne
  have hvu := le_of_ideOp_sub_super_aestronglyMeasurable ha hδ hk hFb hF₃ hu_stat.1 hv_stat.1
    (fun x hx ↦ (hu_stat.2 hx).ge) (fun x hx ↦ (hv_stat.2 hx).le) hu_pos
  have huv := le_of_ideOp_sub_super_aestronglyMeasurable ha hδ hk hFb hF₃ hv_stat.1 hu_stat.1
    (fun x hx ↦ (hv_stat.2 hx).ge) (fun x hx ↦ (hu_stat.2 hx).le) hv_pos
  exact fun x hx ↦ le_antisymm (huv x hx) (hvu x hx)

/-- Uniqueness of nonzero stationary solutions satisfying `MemPiecewiseContinuousL2 a`: when
`0 < a`, `0 < δ`, `IsPiecewiseContinuousKernel a δ Λ k`, `∀ y, 0 ≤ F y ∧ F y ≤ M`,
`IsSublinearGrowth F r₀`, `MemPiecewiseContinuousL2 a u`, and `MemPiecewiseContinuousL2 a v`, if
both `u` and `v` satisfy `IsStationarySolution a k F` and each is nonzero at some point of
`Set.Ioo (-a) a`, then `Set.EqOn u v (Set.Ioo (-a) a)`. -/
theorem stationarySolution_eqOn_of_ne_zero {a δ Λ M r₀ : ℝ}
    {k : ℝ → ℝ → ℝ} {F u v : ℝ → ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hk : IsPiecewiseContinuousKernel a δ Λ k) (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M)
    (hF₃ : IsSublinearGrowth F r₀)
    (hu : MemPiecewiseContinuousL2 a u) (hv : MemPiecewiseContinuousL2 a v)
    (hu_stat : IsStationarySolution a k F u) (hv_stat : IsStationarySolution a k F v)
    (hu_ne : ∃ x ∈ Set.Ioo (-a) a, u x ≠ 0) (hv_ne : ∃ x ∈ Set.Ioo (-a) a, v x ≠ 0) :
    Set.EqOn u v (Set.Ioo (-a) a) := by
  have hu_pos := pos_of_isStationarySolution_of_ne_zero ha hδ hk hFb hF₃ hu_stat hu_ne
  have hv_pos := pos_of_isStationarySolution_of_ne_zero ha hδ hk hFb hF₃ hv_stat hv_ne
  have hvu := le_of_ideOp_sub_super ha hδ hk hFb hF₃ hu hv
    (fun x hx ↦ (hu_stat.2 hx).ge) (fun x hx ↦ (hv_stat.2 hx).le) hu_pos
  have huv := le_of_ideOp_sub_super ha hδ hk hFb hF₃ hv hu
    (fun x hx ↦ (hv_stat.2 hx).ge) (fun x hx ↦ (hu_stat.2 hx).le) hv_pos
  exact fun x hx ↦ le_antisymm (huv x hx) (hvu x hx)

end ComparisonAndUniqueness

end Papers.arxiv_2207_12277
