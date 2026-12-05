/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz H. Bauschke, Manish Krishan Lal,
   Xianfu Wang, "Projecting onto rectangular hyperbolic paraboloids in Hilbert space",
   arXiv:2206.04878, https://arxiv.org/abs/2206.04878, DOI:
   https://doi.org/10.23952/asvao.5.2023.2.04. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04878.Auxiliary
public import PaperLib.Optimization.VariationalAnalysis.ProjectionGraphicalLimit

/-!
# Graphical and Painlevé–Kuratowski Limits as $\alpha \to 0$

This module formalizes the set-convergence and graphical-limit results of Bauschke, Lal, and Wang
(*Projecting onto rectangular hyperbolic paraboloids in Hilbert space*, `arXiv:2206.04878`),
proved under standard Lean axioms:

- **Proposition 2.4 (`submitted.tex:931-992`)**: Painlevé–Kuratowski convergence
  $\widetilde{C}_\alpha \to \widetilde{C} \times \mathbb{R}$ and
  $C_\alpha \to C \times \mathbb{R}$ as $\alpha \to 0$ in nontrivial real inner product spaces,
  together with continuous-parameter $\limsup$ and $\liminf$ forms. (The proof in Lean supplies
  the factor of $2$ in $2\alpha\gamma$ matching the definition of $\widetilde{C}_\alpha$ in Cases
  2–3.)
- **Definition 2.5 and Fact 2.6 (`submitted.tex:995-1010`)**: specializations of pointwise
  graphical convergence (`VariationalAnalysis.isGraphicallyConvergent_iff_pointwise`) and
  Rockafellar–Wets Exercise 5.35 (`VariationalAnalysis.isGraphicallyConvergent_nearestPts_iff`) to
  `BetaSpace`.
- **Product Cross Projection (`submitted.tex:1820-1821`)**: `nearestPts_crossProdR_eq`,
  identifying $P_{S \times \mathbb{R}}$ on `BetaSpace X hβ` with $P_S \times \mathrm{Id}$.
- **Theorem 4.3 (`submitted.tex:1818-1826`)**: graphical convergence
  $P_{C_{\alpha_k}} \xrightarrow{g} P_{C \times \mathbb{R}} = P_C \times \mathrm{Id}$ and
  $P_{\widetilde{C}_{\alpha_k}} \xrightarrow{g} P_{\widetilde{C} \times \mathbb{R}} =
  P_{\widetilde{C}} \times \mathrm{Id}$ on $\mathbb{R}^n$ ($n \ge 1$) as $\alpha_k \to 0$.

## Source correspondence

- `submitted.tex:921-929`: the cross $C$ and standard cross $\widetilde{C}$.
- `submitted.tex:931-992`: Proposition 2.4.
- `submitted.tex:995-1010`: Definition 2.5 and Fact 2.6.
- `submitted.tex:1818-1826`: Theorem 4.3.
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2206_04878

/-! ### Private Coordinate Continuity and Algebraic Helpers -/

section Helpers

private lemma continuous_betaX {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} (hβ : 0 < β) : Continuous (fun z : BetaSpace X hβ ↦ z.x) := by
  have h : (fun z : BetaSpace X hβ ↦ z.x) = fun z ↦ (BetaSpace.toProdL2Iso X hβ z).fst :=
    funext fun z ↦ by simp [BetaSpace.toProdL2Iso_apply]
  rw [h]
  exact (WithLp.continuous_fst 2 _ _).comp (BetaSpace.toProdL2Iso X hβ).continuous

private lemma continuous_betaY {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} (hβ : 0 < β) : Continuous (fun z : BetaSpace X hβ ↦ z.y) := by
  have h : (fun z : BetaSpace X hβ ↦ z.y) =
      fun z ↦ (BetaSpace.toProdL2Iso X hβ z).snd.fst :=
    funext fun z ↦ by simp [BetaSpace.toProdL2Iso_apply]
  rw [h]
  exact (WithLp.continuous_fst 2 _ _).comp
    ((WithLp.continuous_snd 2 _ _).comp (BetaSpace.toProdL2Iso X hβ).continuous)

private lemma continuous_betaGamma {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} (hβ : 0 < β) : Continuous (fun z : BetaSpace X hβ ↦ z.γ) := by
  have h : (fun z : BetaSpace X hβ ↦ z.γ) =
      fun z ↦ β⁻¹ * (BetaSpace.toPairProdL2Iso X hβ z).snd :=
    funext fun z ↦ by simp [BetaSpace.toPairProdL2Iso_apply, hβ.ne']
  rw [h]
  exact continuous_const.mul
    ((WithLp.continuous_snd 2 _ _).comp (BetaSpace.toPairProdL2Iso X hβ).continuous)

private lemma stdHyperParaboloid_zero_eq {X : Type*} [NormedAddCommGroup X]
    {β : ℝ} (hβ : 0 < β) :
    stdHyperParaboloid X hβ 0 = crossProdR hβ (stdCrossSet X) := by
  ext z
  simp [mem_stdHyperParaboloid_iff, mem_crossProdR_iff, mem_stdCrossSet_iff]

private lemma hyperParaboloid_zero_eq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} (hβ : 0 < β) :
    hyperParaboloid X hβ 0 = crossProdR hβ (crossSet X) := by
  ext z
  simp [mem_hyperParaboloid_iff, mem_crossProdR_iff, mem_crossSet_iff]

private lemma sq_sqrt_sub_one_le {t : ℝ} (ht : 0 ≤ t) : (√t - 1) ^ 2 ≤ (t - 1) ^ 2 := by
  have h1 : 1 ≤ (√t + 1) ^ 2 := by nlinarith [Real.sqrt_nonneg t]
  have h2 : (√t - 1) ^ 2 * (√t + 1) ^ 2 = (t - 1) ^ 2 := by
    calc (√t - 1) ^ 2 * (√t + 1) ^ 2 = ((√t) ^ 2 - 1) ^ 2 := by ring
      _ = (t - 1) ^ 2 := by rw [Real.sq_sqrt ht]
  exact (le_mul_of_one_le_right (sq_nonneg _) h1).trans_eq h2

private lemma nontrivial_euclideanSpace (n : ℕ) [NeZero n] :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  refine ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v 0) h
  simp at h0

end Helpers

/-! ### Proposition 2.4: Painlevé–Kuratowski Set Convergence as $\alpha \to 0$ -/

section Proposition2_4

/-- Upper Painlevé–Kuratowski limit inclusion for $\widetilde{C}_\alpha$ as $\alpha \to 0$:
any limit point of points $z_i \in \widetilde{C}_{\alpha_i}$ along a nontrivial filter with
$\alpha_i \to 0$ lies in $\widetilde{C} \times \mathbb{R}$. -/
theorem stdHyperParaboloid_setLimit_limsup {X ι : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {β : ℝ} {hβ : 0 < β} {F : Filter ι} [F.NeBot]
    {α : ι → ℝ} {z : ι → BetaSpace X hβ} {z₀ : BetaSpace X hβ}
    (hα : Tendsto α F (𝓝 0)) (hz : Tendsto z F (𝓝 z₀))
    (hmem : ∀ᶠ i in F, z i ∈ stdHyperParaboloid X hβ (α i)) :
    z₀ ∈ crossProdR hβ (stdCrossSet X) := by
  have hlhs : Tendsto (fun i ↦ ‖(z i).x‖ ^ 2 - ‖(z i).y‖ ^ 2) F
      (𝓝 (‖z₀.x‖ ^ 2 - ‖z₀.y‖ ^ 2)) :=
    ((((continuous_betaX hβ).norm.pow 2).sub ((continuous_betaY hβ).norm.pow 2)).tendsto z₀).comp
      hz
  have hrhs : Tendsto (fun i ↦ 2 * α i * (z i).γ) F (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hα).mul
      (((continuous_betaGamma hβ).tendsto z₀).comp hz)
  have heq : (fun i ↦ ‖(z i).x‖ ^ 2 - ‖(z i).y‖ ^ 2) =ᶠ[F] fun i ↦ 2 * α i * (z i).γ :=
    hmem.mono fun i hi ↦ mem_stdHyperParaboloid_iff.mp hi
  have hzero : ‖z₀.x‖ ^ 2 - ‖z₀.y‖ ^ 2 = 0 := tendsto_nhds_unique (hlhs.congr' heq) hrhs
  exact mem_crossProdR_iff.mpr (mem_stdCrossSet_iff.mpr hzero)

/-- Upper Painlevé–Kuratowski limit inclusion for $C_\alpha$ as $\alpha \to 0$: any limit point of
points $z_i \in C_{\alpha_i}$ along a nontrivial filter with $\alpha_i \to 0$ lies in
$C \times \mathbb{R}$. -/
theorem hyperParaboloid_setLimit_limsup {X ι : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {β : ℝ} {hβ : 0 < β} {F : Filter ι} [F.NeBot]
    {α : ι → ℝ} {z : ι → BetaSpace X hβ} {z₀ : BetaSpace X hβ}
    (hα : Tendsto α F (𝓝 0)) (hz : Tendsto z F (𝓝 z₀))
    (hmem : ∀ᶠ i in F, z i ∈ hyperParaboloid X hβ (α i)) :
    z₀ ∈ crossProdR hβ (crossSet X) := by
  have hz' : Tendsto (fun i ↦ (rotOp X hβ).symm (z i)) F (𝓝 ((rotOp X hβ).symm z₀)) :=
    (rotOp X hβ).symm.continuous.continuousAt.tendsto.comp hz
  have hmem' : ∀ᶠ i in F, (rotOp X hβ).symm (z i) ∈ stdHyperParaboloid X hβ (α i) :=
    hmem.mono fun i hi ↦ by
      rw [← rotOp_symm_image_hyperParaboloid X hβ (α i)]
      exact Set.mem_image_of_mem _ hi
  have hw₀ := stdHyperParaboloid_setLimit_limsup hα hz' hmem'
  rw [← stdHyperParaboloid_zero_eq hβ] at hw₀
  rw [← hyperParaboloid_zero_eq hβ, ← rotOp_image_stdHyperParaboloid X hβ 0]
  exact ⟨(rotOp X hβ).symm z₀, hw₀, (rotOp X hβ).apply_symm_apply z₀⟩

/-- Lower Painlevé–Kuratowski limit inclusion for $\widetilde{C}_\alpha$ as $\alpha \to 0$: every
point $z_0 \in \widetilde{C} \times \mathbb{R}$ is arbitrarily well approximated by points of
$\widetilde{C}_\alpha$ for all $\alpha$ sufficiently close to $0$. -/
theorem stdHyperParaboloid_setLimit_liminf {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [Nontrivial X] {β : ℝ} {hβ : 0 < β} {z₀ : BetaSpace X hβ}
    (hz₀ : z₀ ∈ crossProdR hβ (stdCrossSet X)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ α in 𝓝 (0 : ℝ), ∃ z ∈ stdHyperParaboloid X hβ α, dist z z₀ < ε := by
  rw [mem_crossProdR_iff, mem_stdCrossSet_iff] at hz₀
  change ‖z₀.x‖ ^ 2 - ‖z₀.y‖ ^ 2 = 0 at hz₀
  by_cases hγ : z₀.γ = 0
  · refine Eventually.of_forall fun α ↦ ⟨z₀, ?_, by simpa using hε⟩
    simp [mem_stdHyperParaboloid_iff, hz₀, hγ]
  · by_cases hxy : z₀.x = 0 ∧ z₀.y = 0
    · obtain ⟨hx0, hy0⟩ := hxy
      obtain ⟨w, hw⟩ := exists_ne (0 : X)
      let e : X := ‖w‖⁻¹ • w
      have he_norm : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ (norm_pos_iff.mpr hw).ne']
      refine Metric.eventually_nhds_iff.mpr ⟨ε ^ 2 / (2 * |z₀.γ|), by positivity, fun α hα ↦ ?_⟩
      rw [Real.dist_eq, sub_zero] at hα
      have hbd : 2 * |α * z₀.γ| < ε ^ 2 := by
        have h1 : |α| * (2 * |z₀.γ|) < ε ^ 2 := (lt_div_iff₀ (by positivity)).mp hα
        rw [abs_mul]; linarith
      by_cases hsign : 0 ≤ α * z₀.γ
      · let z : BetaSpace X hβ := ⟨√(2 * (α * z₀.γ)) • e, 0, z₀.γ⟩
        refine ⟨z, ?_, ?_⟩
        · rw [mem_stdHyperParaboloid_iff]
          change ‖√(2 * (α * z₀.γ)) • e‖ ^ 2 - ‖(0 : X)‖ ^ 2 = 2 * α * z₀.γ
          rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), he_norm, mul_one,
            Real.sq_sqrt (by linarith), norm_zero, sq, mul_zero, sub_zero, mul_assoc]
        · rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le, BetaSpace.norm_sq_eq]
          simp only [BetaSpace.sub_x, BetaSpace.sub_y, BetaSpace.sub_γ, z, hx0, hy0, sub_zero,
            sub_self, norm_zero, abs_zero, zero_pow two_ne_zero, mul_zero, add_zero]
          rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), he_norm, mul_one,
            Real.sq_sqrt (by linarith)]
          simpa [abs_of_nonneg hsign] using hbd
      · have hneg : α * z₀.γ < 0 := lt_of_not_ge hsign
        let z : BetaSpace X hβ := ⟨0, √(-(2 * (α * z₀.γ))) • e, z₀.γ⟩
        refine ⟨z, ?_, ?_⟩
        · rw [mem_stdHyperParaboloid_iff]
          change ‖(0 : X)‖ ^ 2 - ‖√(-(2 * (α * z₀.γ))) • e‖ ^ 2 = 2 * α * z₀.γ
          rw [norm_zero, sq, mul_zero, zero_sub, norm_smul,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), he_norm, mul_one,
            Real.sq_sqrt (by linarith)]
          ring
        · rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le, BetaSpace.norm_sq_eq]
          simp only [BetaSpace.sub_x, BetaSpace.sub_y, BetaSpace.sub_γ, z, hx0, hy0, sub_zero,
            sub_self, norm_zero, abs_zero, zero_pow two_ne_zero, mul_zero, zero_add, add_zero]
          rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), he_norm, mul_one,
            Real.sq_sqrt (by linarith)]
          simpa [abs_of_neg hneg] using hbd
    · let S2 : ℝ := ‖z₀.x‖ ^ 2 + ‖z₀.y‖ ^ 2
      have hS2_pos : 0 < S2 := by
        by_contra hle
        have h0 : S2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
        have hx0 : ‖z₀.x‖ = 0 :=
          sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖z₀.x‖, sq_nonneg ‖z₀.y‖])
        have hy0 : ‖z₀.y‖ = 0 :=
          sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖z₀.x‖, sq_nonneg ‖z₀.y‖])
        exact hxy ⟨norm_eq_zero.mp hx0, norm_eq_zero.mp hy0⟩
      let δ : ℝ := min (ε * √S2 / (2 * |z₀.γ|)) (S2 / (2 * |z₀.γ|))
      refine Metric.eventually_nhds_iff.mpr
          ⟨δ, lt_min (by positivity) (by positivity), fun α hα ↦ ?_⟩
      rw [Real.dist_eq, sub_zero] at hα
      have hbd1 : |2 * α * z₀.γ| < ε * √S2 := by
        have h1 : |α| * (2 * |z₀.γ|) < ε * √S2 :=
          (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hα (min_le_left _ _))
        rw [abs_mul, abs_mul, abs_of_pos two_pos]; linarith
      have hbd2 : |2 * α * z₀.γ| < S2 := by
        have h2 : |α| * (2 * |z₀.γ|) < S2 :=
          (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hα (min_le_right _ _))
        rw [abs_mul, abs_mul, abs_of_pos two_pos]; linarith
      let lam : ℝ := 2 * α * z₀.γ / S2
      have hlam_abs : |lam| < 1 := by
        dsimp [lam]; rw [abs_div, abs_of_pos hS2_pos, div_lt_one hS2_pos]; exact hbd2
      have hlam_pos1 : 0 < 1 + lam := by linarith [(abs_lt.mp hlam_abs).1]
      have hlam_pos2 : 0 < 1 - lam := by linarith [(abs_lt.mp hlam_abs).2]
      let z : BetaSpace X hβ := ⟨√(1 + lam) • z₀.x, √(1 - lam) • z₀.y, z₀.γ⟩
      refine ⟨z, ?_, ?_⟩
      · rw [mem_stdHyperParaboloid_iff]
        change ‖√(1 + lam) • z₀.x‖ ^ 2 - ‖√(1 - lam) • z₀.y‖ ^ 2 = 2 * α * z₀.γ
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
          Real.sq_sqrt hlam_pos1.le, Real.sq_sqrt hlam_pos2.le]
        have hcomb : (1 + lam) * ‖z₀.x‖ ^ 2 - (1 - lam) * ‖z₀.y‖ ^ 2 =
            (‖z₀.x‖ ^ 2 - ‖z₀.y‖ ^ 2) + lam * S2 := by dsimp [S2]; ring
        rw [hcomb, hz₀, zero_add]
        exact div_mul_cancel₀ _ hS2_pos.ne'
      · rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le, BetaSpace.norm_sq_eq]
        simp only [BetaSpace.sub_x, BetaSpace.sub_y, BetaSpace.sub_γ, z, sub_self, abs_zero,
          zero_pow two_ne_zero, mul_zero, add_zero]
        have hsub1 : √(1 + lam) • z₀.x - z₀.x = (√(1 + lam) - 1) • z₀.x := by
          rw [sub_smul, one_smul]
        have hsub2 : √(1 - lam) • z₀.y - z₀.y = (√(1 - lam) - 1) • z₀.y := by
          rw [sub_smul, one_smul]
        rw [hsub1, hsub2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs]
        have hle1 : (√(1 + lam) - 1) ^ 2 ≤ lam ^ 2 := by
          simpa using sq_sqrt_sub_one_le hlam_pos1.le
        have hle2 : (√(1 - lam) - 1) ^ 2 ≤ lam ^ 2 := by
          simpa [show (1 - lam - 1) ^ 2 = lam ^ 2 by ring] using
            sq_sqrt_sub_one_le hlam_pos2.le
        have hnorm_le : (√(1 + lam) - 1) ^ 2 * ‖z₀.x‖ ^ 2 +
            (√(1 - lam) - 1) ^ 2 * ‖z₀.y‖ ^ 2 ≤ lam ^ 2 * S2 := by
          have h1 := mul_le_mul_of_nonneg_right hle1 (sq_nonneg ‖z₀.x‖)
          have h2 := mul_le_mul_of_nonneg_right hle2 (sq_nonneg ‖z₀.y‖)
          dsimp [S2]; linarith
        have hlam_sq : lam ^ 2 * S2 = (2 * α * z₀.γ) ^ 2 / S2 := by
          dsimp [lam]; field_simp [hS2_pos.ne']
        have hsq_lt : (2 * α * z₀.γ) ^ 2 < ε ^ 2 * S2 := by
          calc (2 * α * z₀.γ) ^ 2 = |2 * α * z₀.γ| ^ 2 := (sq_abs _).symm
            _ < (ε * √S2) ^ 2 := by gcongr
            _ = ε ^ 2 * S2 := by rw [mul_pow, Real.sq_sqrt hS2_pos.le]
        exact hnorm_le.trans_lt (hlam_sq ▸ (div_lt_iff₀ hS2_pos).mpr hsq_lt)

/-- Lower Painlevé–Kuratowski limit inclusion for $C_\alpha$ as $\alpha \to 0$: every point
$z_0 \in C \times \mathbb{R}$ is arbitrarily well approximated by points of $C_\alpha$ for all
$\alpha$ sufficiently close to $0$. -/
theorem hyperParaboloid_setLimit_liminf {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [Nontrivial X] {β : ℝ} {hβ : 0 < β} {z₀ : BetaSpace X hβ}
    (hz₀ : z₀ ∈ crossProdR hβ (crossSet X)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ α in 𝓝 (0 : ℝ), ∃ z ∈ hyperParaboloid X hβ α, dist z z₀ < ε := by
  have hw₀ : (rotOp X hβ).symm z₀ ∈ crossProdR hβ (stdCrossSet X) := by
    rw [← stdHyperParaboloid_zero_eq hβ, ← rotOp_symm_image_hyperParaboloid X hβ 0]
    exact Set.mem_image_of_mem _ (by rwa [hyperParaboloid_zero_eq hβ])
  refine (stdHyperParaboloid_setLimit_liminf hw₀ hε).mono fun α ⟨w, hw_mem, hw_dist⟩ ↦ ?_
  refine ⟨rotOp X hβ w, ?_, ?_⟩
  · rw [← rotOp_image_stdHyperParaboloid X hβ α]
    exact Set.mem_image_of_mem _ hw_mem
  · simpa only [(rotOp X hβ).apply_symm_apply z₀] using
      ((rotOp X hβ).dist_map w ((rotOp X hβ).symm z₀)).trans_lt hw_dist

/-- Painlevé–Kuratowski convergence $\widetilde{C}_{\alpha_k} \to \widetilde{C} \times \mathbb{R}$
for any sequence $\alpha_k \to 0$. -/
theorem isSetSeqConvergent_stdHyperParaboloid (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [Nontrivial X] {β : ℝ} (hβ : 0 < β) {α : ℕ → ℝ}
    (hα : Tendsto α atTop (𝓝 0)) :
    VariationalAnalysis.IsSetSeqConvergent (fun k ↦ stdHyperParaboloid X hβ (α k))
      (crossProdR hβ (stdCrossSet X)) := by
  rw [VariationalAnalysis.isSetSeqConvergent_iff]
  constructor
  · intro z₀ hz₀
    obtain ⟨φ, u, hφ, hu, huS⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hz₀
    exact stdHyperParaboloid_setLimit_limsup (hα.comp hφ.tendsto_atTop) hu
      (Eventually.of_forall huS)
  · intro z₀ hz₀
    rw [TopologicalSpace.mem_seqSetLiminf_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine (hα.eventually (stdHyperParaboloid_setLimit_liminf hz₀ hε)).mono
      fun k ⟨z, hz_mem, hdist⟩ ↦ ⟨z, hball (by simpa [Metric.mem_ball] using hdist), hz_mem⟩

/-- Painlevé–Kuratowski convergence $C_{\alpha_k} \to C \times \mathbb{R}$ for any sequence
$\alpha_k \to 0$. -/
theorem isSetSeqConvergent_hyperParaboloid (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [Nontrivial X] {β : ℝ} (hβ : 0 < β) {α : ℕ → ℝ}
    (hα : Tendsto α atTop (𝓝 0)) :
    VariationalAnalysis.IsSetSeqConvergent (fun k ↦ hyperParaboloid X hβ (α k))
      (crossProdR hβ (crossSet X)) := by
  have h1 : (fun k ↦ hyperParaboloid X hβ (α k)) =
      fun k ↦ rotOp X hβ '' stdHyperParaboloid X hβ (α k) :=
    funext fun k ↦ (rotOp_image_stdHyperParaboloid X hβ (α k)).symm
  have h2 : crossProdR hβ (crossSet X) =
      rotOp X hβ '' crossProdR hβ (stdCrossSet X) := by
    rw [← hyperParaboloid_zero_eq hβ, ← stdHyperParaboloid_zero_eq hβ,
      rotOp_image_stdHyperParaboloid]
  rw [h1, h2]
  exact (VariationalAnalysis.isSetSeqConvergent_image_linearIsometryEquiv (rotOp X hβ)).mpr
    (isSetSeqConvergent_stdHyperParaboloid X hβ hα)

end Proposition2_4

/-! ### Definition 2.5, Fact 2.6, and Product Cross Projection -/

section BridgesAndProductProjection

/-- Pointwise-sequence characterization of graphical convergence on `BetaSpace X hβ`. -/
theorem def2_5_graphicalConvergence_iff {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {β : ℝ} {hβ : 0 < β}
    {F : ℕ → BetaSpace X hβ → Set (BetaSpace X hβ)}
    {F₀ : BetaSpace X hβ → Set (BetaSpace X hβ)} :
    VariationalAnalysis.IsGraphicallyConvergent F F₀ ↔
      ∀ x : BetaSpace X hβ,
        (∀ u : ℕ → BetaSpace X hβ, Tendsto u atTop (𝓝 x) →
          TopologicalSpace.seqSetLimsup (fun k ↦ F k (u k)) ⊆ F₀ x) ∧
        F₀ x ⊆ ⋃ (u : ℕ → BetaSpace X hβ) (_ : Tendsto u atTop (𝓝 x)),
          TopologicalSpace.seqSetLiminf (fun k ↦ F k (u k)) :=
  VariationalAnalysis.isGraphicallyConvergent_iff_pointwise

/-- Characterization of graphical convergence of nearest-point projections onto sequences of
closed subsets of `BetaSpace (EuclideanSpace ℝ (Fin n)) hβ` via Painlevé–Kuratowski set
convergence. -/
theorem fact2_6_nearestPts_graphConv_iff {n : ℕ} {β : ℝ} {hβ : 0 < β}
    {S : ℕ → Set (BetaSpace (EuclideanSpace ℝ (Fin n)) hβ)}
    {S₀ : Set (BetaSpace (EuclideanSpace ℝ (Fin n)) hβ)}
    (hS : ∀ k, IsClosed (S k)) :
    VariationalAnalysis.IsGraphicallyConvergent
        (fun k ↦ VariationalAnalysis.nearestPts (S k))
        (VariationalAnalysis.nearestPts S₀) ↔
      VariationalAnalysis.IsSetSeqConvergent S S₀ :=
  VariationalAnalysis.isGraphicallyConvergent_nearestPts_iff hS

/-- Product splitting of the nearest-point projection onto `crossProdR hβ S`: the $\gamma$
coordinate is preserved identically while $(x, y)$ projects onto $S$. -/
theorem nearestPts_crossProdR_eq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} {hβ : 0 < β} (S : Set (WithLp 2 (X × X))) (z₀ : BetaSpace X hβ) :
    VariationalAnalysis.nearestPts (crossProdR hβ S) z₀ =
      {z : BetaSpace X hβ |
        WithLp.toLp 2 (z.x, z.y) ∈
            VariationalAnalysis.nearestPts S (WithLp.toLp 2 (z₀.x, z₀.y)) ∧
          z.γ = z₀.γ} := by
  have hpre : crossProdR hβ S =
      BetaSpace.toPairProdL2Iso X hβ ⁻¹'
        {w : WithLp 2 (WithLp 2 (X × X) × ℝ) | w.fst ∈ S} := by
    ext z
    simp [mem_crossProdR_iff, BetaSpace.toPairProdL2Iso_apply]
  rw [hpre, VariationalAnalysis.nearestPts_preimage_linearIsometryEquiv_prod_univ]
  ext z
  simp [BetaSpace.toPairProdL2Iso_apply, hβ.ne']

end BridgesAndProductProjection

/-! ### Theorem 4.3: Graphical Convergence of Projections as $\alpha_k \to 0$ -/

section Theorem4_3

/-- Graphical convergence $P_{C_{\alpha_k}} \xrightarrow{g} P_{C \times \mathbb{R}} =
P_C \times \mathrm{Id}$ on $\mathbb{R}^n$ ($n \ge 1$) for any sequence $\alpha_k \to 0$. -/
theorem hyperParaboloid_nearestPts_isGraphicallyConvergent (n : ℕ) [NeZero n] {β : ℝ}
    (hβ : 0 < β) {α : ℕ → ℝ} (hα : Tendsto α atTop (𝓝 0)) :
    VariationalAnalysis.IsGraphicallyConvergent
        (fun k ↦ VariationalAnalysis.nearestPts
          (hyperParaboloid (EuclideanSpace ℝ (Fin n)) hβ (α k)))
        (VariationalAnalysis.nearestPts
          (crossProdR hβ (crossSet (EuclideanSpace ℝ (Fin n))))) ∧
      ∀ z₀ : BetaSpace (EuclideanSpace ℝ (Fin n)) hβ,
        VariationalAnalysis.nearestPts
            (crossProdR hβ (crossSet (EuclideanSpace ℝ (Fin n)))) z₀ =
          {z | WithLp.toLp 2 (z.x, z.y) ∈
              VariationalAnalysis.nearestPts (crossSet (EuclideanSpace ℝ (Fin n)))
                (WithLp.toLp 2 (z₀.x, z₀.y)) ∧ z.γ = z₀.γ} := by
  have := nontrivial_euclideanSpace n
  refine ⟨(fact2_6_nearestPts_graphConv_iff
      (fun k ↦ isClosed_hyperParaboloid (EuclideanSpace ℝ (Fin n)) hβ (α k))).mpr
      (isSetSeqConvergent_hyperParaboloid (EuclideanSpace ℝ (Fin n)) hβ hα),
    fun z₀ ↦ nearestPts_crossProdR_eq (crossSet (EuclideanSpace ℝ (Fin n))) z₀⟩

/-- Graphical convergence $P_{\widetilde{C}_{\alpha_k}} \xrightarrow{g}
P_{\widetilde{C} \times \mathbb{R}} = P_{\widetilde{C}} \times \mathrm{Id}$ on $\mathbb{R}^n$
($n \ge 1$) for any sequence $\alpha_k \to 0$. -/
theorem stdHyperParaboloid_nearestPts_isGraphicallyConvergent (n : ℕ) [NeZero n] {β : ℝ}
    (hβ : 0 < β) {α : ℕ → ℝ} (hα : Tendsto α atTop (𝓝 0)) :
    VariationalAnalysis.IsGraphicallyConvergent
        (fun k ↦ VariationalAnalysis.nearestPts
          (stdHyperParaboloid (EuclideanSpace ℝ (Fin n)) hβ (α k)))
        (VariationalAnalysis.nearestPts
          (crossProdR hβ (stdCrossSet (EuclideanSpace ℝ (Fin n))))) ∧
      ∀ z₀ : BetaSpace (EuclideanSpace ℝ (Fin n)) hβ,
        VariationalAnalysis.nearestPts
            (crossProdR hβ (stdCrossSet (EuclideanSpace ℝ (Fin n)))) z₀ =
          {z | WithLp.toLp 2 (z.x, z.y) ∈
              VariationalAnalysis.nearestPts (stdCrossSet (EuclideanSpace ℝ (Fin n)))
                (WithLp.toLp 2 (z₀.x, z₀.y)) ∧ z.γ = z₀.γ} := by
  have := nontrivial_euclideanSpace n
  refine ⟨(fact2_6_nearestPts_graphConv_iff
      (fun k ↦ isClosed_stdHyperParaboloid (EuclideanSpace ℝ (Fin n)) hβ (α k))).mpr
      (isSetSeqConvergent_stdHyperParaboloid (EuclideanSpace ℝ (Fin n)) hβ hα),
    fun z₀ ↦ nearestPts_crossProdR_eq (stdCrossSet (EuclideanSpace ℝ (Fin n))) z₀⟩

end Theorem4_3

end Papers.arxiv_2206_04878
