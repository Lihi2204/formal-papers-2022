module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Konnov, "Primal-Dual Method for
   Optimization Problems with Changing Constraints", arXiv:2201.00334,
   https://arxiv.org/abs/2201.00334. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.ClusterPt
public import Papers.arxiv_2201_00334.SaddlePoint

import PaperLib.Analysis.FormalizedPaper.FejerMonotone
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primal-Dual Method for Optimization Problems with Changing Constraints

Formalizes the proximal subproblem theory, modified primal-dual method (PDM), three-point
descent inequality, and convergence theorems for changing constraints under standard Lean axioms.

## Main declarations

- Proximal subproblems: `IsProxMinOn`, `two_mul_sub_le_of_isProxMinOn`, `IsProxMinOn.unique`,
  `existsUnique_isProxMinOn_of_convexOn`, `existsUnique_isProxMinOn_lagrangian`,
  `starProjection_add_smul_sub_iff_isProxMinOn`.
- PDM iterates: `IsPDMSeq`, `pdmPair`, `pdmPrimal`, `pdmDualMid`, `pdmDual`,
  `existsUnique_isPDMSeq`, `IsPDMSeq.shift`.
- Descent inequalities: `two_mul_lam_inner_dualStep_eq`, `pdmPair_norm_sq_le_add_inner`,
  `pdmPair_norm_sq_le_add_submatCLM`, `pdmPair_norm_sq_step_le`.
- General convergence: `mem_saddlePointSet_of_subseq_eq`, `pdm_fejer_dissipation`,
  `pdm_convergence_of_nonempty_inter`, `pdm_convergence_of_nonempty_inter_eventually`.
- Basic-index and Slater convergence: `pdm_convergence_of_isBasicIndexSet`,
  `pdm_convergence_of_isBasicIndexSet_eventually`,
  `pdm_tendsto_of_isBasicIndexSet_of_subset_succ`,
  `pdm_tendsto_of_isBasicIndexSet_of_succ_subset`,
  `pdm_convergence_of_isBasicIndexSet_of_interior`, `pdm_convergence_of_isBasicIndexSet_of_eq_univ`.
- Unconstrained-inter convergence: `pdm_convergence_of_unconstrainedSolSet_inter`,
  `pdm_convergence_of_unconstrainedSolSet_inter_eventually`,
  `pdm_tendsto_of_unconstrainedSolSet_inter_of_subset_succ`,
  `pdm_tendsto_of_unconstrainedSolSet_inter_of_succ_subset`.
- Counterexample: `tangentDiskCenter`, `tangentDiskSet`, `tangentDiskObj`, `tangentDiskMat`,
  `exists_counterexample_unrepaired_thm_3_2`.

## Source correspondence

Formalizes Section 3 of `main.tex` (lines
299–585):
- Method (PDM) (lines 314–340): `IsPDMSeq`, `pdmPair`, `pdmPrimal`, `pdmDualMid`, `pdmDual`,
  `existsUnique_isPDMSeq`, `starProjection_add_smul_sub_iff_isProxMinOn`.
- Lemma (, `\eqref{eq:3.1}`): `IsProxMinOn`, `two_mul_sub_le_of_isProxMinOn`,
  `IsProxMinOn.unique`, `existsUnique_isProxMinOn_of_convexOn`,
  `existsUnique_isProxMinOn_lagrangian` (`two_mul_sub_le_of_isProxMinOn` omits unused closedness
  and finite-dimensionality hypotheses, holding in any real inner product space).
- Proposition (, `\eqref{eq:3.2}`): `two_mul_lam_inner_dualStep_eq`,
  `pdmPair_norm_sq_le_add_inner`, `pdmPair_norm_sq_le_add_submatCLM` (intermediate source lines
  `\eqref{eq:3.3}` and line 407 have a sign and iterate-index typo respectively, while
  `\eqref{eq:3.2}` holds as stated).
- Theorem (, `\eqref{eq:3.4}`–`\eqref{eq:3.12}`):
  `mem_saddlePointSet_of_subseq_eq` (using Step 4 minimality at `y k` rather than the source's
  `p k` typo on line 496), `pdm_fejer_dissipation`, `pdm_convergence_of_nonempty_inter`, and
  `pdm_convergence_of_nonempty_inter_eventually`.
- Theorem (, `\eqref{eq:3.13}`): repaired statements
  `pdm_convergence_of_isBasicIndexSet*`, monotone rules
  `pdm_tendsto_of_isBasicIndexSet_of_{subset_succ,succ_subset}`, and Slater corollaries
  `pdm_convergence_of_isBasicIndexSet_of_{interior,eq_univ}`.
- Theorem: `pdm_convergence_of_unconstrainedSolSet_inter*` and
  `pdm_tendsto_of_unconstrainedSolSet_inter_of_{subset_succ,succ_subset}`.

## Formalization Notes

In `main.tex`, Theorem  (lines 520–546) omits
nonemptiness of the full saddle-point set $W^*$, relying on lines 303–307 where Rockafellar
Corollary 28.2.2 was invoked without polyhedrality of $X$ or a Slater constraint qualification.
Under (A1)–(A2) and the stepsize condition alone, even when $I_k = L$ is nonempty and basic for
every $k$, $W^*$ can be empty and both parts (i) and (ii) fail, as shown by
`tangentDisk_fullSaddlePointSet_empty` and `exists_counterexample_unrepaired_thm_3_2`. Adding
`(fullSaddlePointSet X f A b).Nonempty` (or an interior Slater / `X = Set.univ` hypothesis)
repairs both parts.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2201_00334

open Filter Topology
open scoped InnerProductSpace Matrix

variable {l m n : ℕ}

/-! ### Proximal subproblems and the three-point inequality -/

section Proximal

/-- A point `v` is a proximal minimizer of `φ` on `U` centered at `u` with parameter `lam` if
`v ∈ U` and `v` minimizes `z ↦ φ z + (2 * lam)⁻¹ * ‖z - u‖ ^ 2` over `U`. -/
def IsProxMinOn {E : Type*} [NormedAddCommGroup E]
    (U : Set E) (φ : E → ℝ) (lam : ℝ) (u v : E) : Prop :=
  v ∈ U ∧ IsMinOn (fun z ↦ φ z + (2 * lam)⁻¹ * ‖z - u‖ ^ 2) U v

/-- Definition of `IsProxMinOn`. -/
theorem isProxMinOn_def {E : Type*} [NormedAddCommGroup E]
    (U : Set E) (φ : E → ℝ) (lam : ℝ) (u v : E) :
    IsProxMinOn U φ lam u v ↔
      v ∈ U ∧ IsMinOn (fun z ↦ φ z + (2 * lam)⁻¹ * ‖z - u‖ ^ 2) U v := Iff.rfl

/-- Characterization of `IsProxMinOn`. -/
@[simp, grind =]
theorem isProxMinOn_iff {E : Type*} [NormedAddCommGroup E]
    {U : Set E} {φ : E → ℝ} {lam : ℝ} {u v : E} :
    IsProxMinOn U φ lam u v ↔
      v ∈ U ∧ IsMinOn (fun z ↦ φ z + (2 * lam)⁻¹ * ‖z - u‖ ^ 2) U v := Iff.rfl

/-- Three-point inequality for a proximal minimizer of a convex function on a convex set in any
real inner product space. -/
theorem two_mul_sub_le_of_isProxMinOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set E} {φ : E → ℝ} {lam : ℝ} {u v z : E}
    (hU : Convex ℝ U) (hφ : ConvexOn ℝ U φ) (hlam : 0 < lam)
    (hv : IsProxMinOn U φ lam u v) (hz : z ∈ U) :
    2 * lam * (φ v - φ z) ≤ ‖z - u‖ ^ 2 - ‖z - v‖ ^ 2 - ‖v - u‖ ^ 2 := by
  have hdiff_lim :
      Tendsto (fun t : ℝ ↦
        φ z - φ v + lam⁻¹ * ⟪v - u, z - v⟫_ℝ + (2 * lam)⁻¹ * t * ‖z - v‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (φ z - φ v + lam⁻¹ * ⟪v - u, z - v⟫_ℝ)) := by
    have h0 : Tendsto (fun t : ℝ ↦
        φ z - φ v + lam⁻¹ * ⟪v - u, z - v⟫_ℝ + (2 * lam)⁻¹ * t * ‖z - v‖ ^ 2)
        (𝓝 (0 : ℝ))
        (𝓝 (φ z - φ v + lam⁻¹ * ⟪v - u, z - v⟫_ℝ + (2 * lam)⁻¹ * 0 * ‖z - v‖ ^ 2)) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.mul tendsto_id).mul tendsto_const_nhds)
    simpa using h0.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 ≤ φ z - φ v + lam⁻¹ * ⟪v - u, z - v⟫_ℝ + (2 * lam)⁻¹ * t * ‖z - v‖ ^ 2 := by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
    have ht0 : 0 < t := ht.1; have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    let w : E := (1 - t) • v + t • z
    have hmin : φ v + (2 * lam)⁻¹ * ‖v - u‖ ^ 2 ≤ φ w + (2 * lam)⁻¹ * ‖w - u‖ ^ 2 :=
      hv.2 (hU hv.1 hz h1t ht0.le (sub_add_cancel 1 t))
    have hφw : φ w ≤ (1 - t) * φ v + t * φ z := by
      simpa [w, smul_eq_mul] using hφ.2 hv.1 hz h1t ht0.le (sub_add_cancel 1 t)
    have hwu : w - u = (v - u) + t • (z - v) := by
      dsimp [w]; rw [sub_smul, one_smul, smul_sub]; abel
    have hnorm : ‖w - u‖ ^ 2 =
        ‖v - u‖ ^ 2 + 2 * t * ⟪v - u, z - v⟫_ℝ + t ^ 2 * ‖z - v‖ ^ 2 := by
      rw [hwu, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le]
      ring
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hcomb : t * (φ z - φ v + lam⁻¹ * ⟪v - u, z - v⟫_ℝ + (2 * lam)⁻¹ * t * ‖z - v‖ ^ 2) =
        ((1 - t) * φ v + t * φ z +
          (2 * lam)⁻¹ * (‖v - u‖ ^ 2 + 2 * t * ⟪v - u, z - v⟫_ℝ + t ^ 2 * ‖z - v‖ ^ 2)) -
        (φ v + (2 * lam)⁻¹ * ‖v - u‖ ^ 2) := by field_simp; ring
    have hmul_pos : 0 ≤ t * (φ z - φ v + lam⁻¹ * ⟪v - u, z - v⟫_ℝ +
        (2 * lam)⁻¹ * t * ‖z - v‖ ^ 2) := by
      rw [hcomb, ← hnorm]
      have hinv_pos : 0 ≤ (2 * lam)⁻¹ := by positivity
      linarith
    exact nonneg_of_mul_nonneg_right hmul_pos ht0
  have hinner_eq : 2 * ⟪v - u, z - v⟫_ℝ = ‖z - u‖ ^ 2 - ‖z - v‖ ^ 2 - ‖v - u‖ ^ 2 := by
    have hsq : ‖z - u‖ ^ 2 = ‖z - v‖ ^ 2 + 2 * ⟪z - v, v - u⟫_ℝ + ‖v - u‖ ^ 2 := by
      rw [show z - u = (z - v) + (v - u) by abel, norm_add_sq_real]
    rw [real_inner_comm] at hsq; linarith
  have hscaled := mul_nonneg (by linarith : 0 ≤ 2 * lam) (ge_of_tendsto hdiff_lim hev)
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hid : 2 * lam * (φ z - φ v + lam⁻¹ * ⟪v - u, z - v⟫_ℝ) =
      2 * lam * (φ z - φ v) + 2 * ⟪v - u, z - v⟫_ℝ := by field_simp
  rw [hid, hinner_eq] at hscaled; linarith

/-- Uniqueness of the proximal minimizer of a convex function on a convex set. -/
theorem IsProxMinOn.unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set E} {φ : E → ℝ} {lam : ℝ} {u v₁ v₂ : E}
    (hU : Convex ℝ U) (hφ : ConvexOn ℝ U φ) (hlam : 0 < lam)
    (hv₁ : IsProxMinOn U φ lam u v₁) (hv₂ : IsProxMinOn U φ lam u v₂) : v₁ = v₂ := by
  have h1 := two_mul_sub_le_of_isProxMinOn hU hφ hlam hv₁ hv₂.1
  have h2 := two_mul_sub_le_of_isProxMinOn hU hφ hlam hv₂ hv₁.1
  rw [norm_sub_rev v₂ v₁] at h1
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith) (sq_nonneg ‖v₁ - v₂‖))))

private lemma convexOn_affine_lower_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : E, φ 0 - 1 - ‖z‖ / r ≤ φ z := by
  have hcont : Continuous φ := continuousOn_univ.mp (hφ.continuousOn isOpen_univ)
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) 1 one_pos
  refine ⟨r / 2, half_pos hr_pos, fun z ↦ ?_⟩
  have hball : ∀ w : E, ‖w‖ ≤ r / 2 → φ 0 - 1 ≤ φ w := fun w hw ↦ by
    have hdist := hr (show dist w 0 < r by rw [dist_zero_right]; linarith)
    rw [Real.dist_eq] at hdist; linarith [neg_abs_le (φ w - φ 0)]
  by_cases hz : ‖z‖ ≤ r / 2
  · linarith [hball z hz, div_nonneg (norm_nonneg z) (half_pos hr_pos).le]
  · push Not at hz
    have hz_pos : 0 < ‖z‖ := (half_pos hr_pos).trans hz
    let t : ℝ := (r / 2) / ‖z‖
    have ht_pos : 0 < t := div_pos (half_pos hr_pos) hz_pos
    have hw_norm : ‖(1 - t) • (0 : E) + t • z‖ ≤ r / 2 := by
      simp only [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg ht_pos.le]
      rw [div_mul_cancel₀ _ hz_pos.ne']
    have hconv := hφ.2 (Set.mem_univ (0 : E)) (Set.mem_univ z)
      (sub_nonneg.mpr ((div_lt_one hz_pos).mpr hz).le) ht_pos.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hconv
    have hle : t * φ 0 - 1 ≤ t * φ z := by linarith [hball _ hw_norm]
    have hdiv := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ht_pos.le)
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have hinv_t : t⁻¹ = ‖z‖ / (r / 2) := by dsimp [t]; rw [inv_div]
    have hstep : φ 0 - ‖z‖ / (r / 2) ≤ φ z := by
      calc φ 0 - ‖z‖ / (r / 2) = t⁻¹ * (t * φ 0 - 1) := by rw [← hinv_t]; field_simp
        _ ≤ t⁻¹ * (t * φ z) := hdiv
        _ = φ z := by field_simp
    linarith

/-- Existence and uniqueness of the proximal minimizer of a globally convex function on a nonempty
closed convex set in a finite-dimensional real inner product space. -/
theorem existsUnique_isProxMinOn_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} {φ : E → ℝ} {lam : ℝ}
    (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U) (hU_closed : IsClosed U)
    (hφ : ConvexOn ℝ Set.univ φ) (hlam : 0 < lam) (u : E) :
    ∃! v, IsProxMinOn U φ lam u v := by
  have hcont : Continuous φ := continuousOn_univ.mp (hφ.continuousOn isOpen_univ)
  let μ : E → ℝ := fun z ↦ φ z + (2 * lam)⁻¹ * ‖z - u‖ ^ 2
  have hμ_cont : Continuous μ :=
    hcont.add (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  obtain ⟨z₀, hz₀⟩ := hU_ne; obtain ⟨r, hr_pos, hr⟩ := convexOn_affine_lower_bound hφ
  let A₀ : ℝ := (4 * lam)⁻¹; let B₀ : ℝ := r⁻¹
  let C₀ : ℝ := φ 0 - 1 - (2 * lam)⁻¹ * ‖u‖ ^ 2
  have hA₀ : 0 < A₀ := by positivity
  let R : ℝ := max ‖z₀‖ (max 1 ((B₀ + |C₀| + |μ z₀| + 1) / A₀))
  have hR_ge_z₀ : ‖z₀‖ ≤ R := le_max_left _ _
  have hR_ge_one : 1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR_ge_div : (B₀ + |C₀| + |μ z₀| + 1) / A₀ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  let K : Set E := U ∩ Metric.closedBall 0 R
  obtain ⟨v, hvK, hvMin⟩ := ((isCompact_closedBall (0 : E) R).inter_left hU_closed).exists_isMinOn
    ⟨z₀, hz₀, by simpa [Metric.mem_closedBall, dist_zero_right]⟩ hμ_cont.continuousOn
  have hv_prox : IsProxMinOn U φ lam u v := by
    refine ⟨hvK.1, fun z hzU ↦ ?_⟩
    by_cases hz_ball : ‖z‖ ≤ R
    · exact hvMin ⟨hzU, by simpa [Metric.mem_closedBall, dist_zero_right] using hz_ball⟩
    · push Not at hz_ball
      have hz_gt1 : 1 < ‖z‖ := lt_of_le_of_lt hR_ge_one hz_ball
      have hz_pos : 0 < ‖z‖ := lt_trans zero_lt_one hz_gt1
      have hnorm_zu : ‖z‖ ^ 2 / 2 - ‖u‖ ^ 2 ≤ ‖z - u‖ ^ 2 := by
        have htri : ‖z‖ ≤ ‖z - u‖ + ‖u‖ :=
          (show ‖z‖ = ‖(z - u) + u‖ by simp) ▸ norm_add_le (z - u) u
        nlinarith [norm_nonneg z, sq_nonneg (‖z - u‖ - ‖u‖)]
      have hμ_lb : A₀ * ‖z‖ ^ 2 - B₀ * ‖z‖ + C₀ ≤ μ z := by
        have h2 := mul_le_mul_of_nonneg_left hnorm_zu (by positivity : 0 ≤ (2 * lam)⁻¹)
        have hlam_ne : lam ≠ 0 := hlam.ne'
        have hid1 : A₀ * ‖z‖ ^ 2 + C₀ =
            φ 0 - 1 + (2 * lam)⁻¹ * (‖z‖ ^ 2 / 2 - ‖u‖ ^ 2) := by dsimp [A₀, C₀]; field_simp; ring
        have hid2 : B₀ * ‖z‖ = ‖z‖ / r := by dsimp [B₀]; rw [div_eq_mul_inv, mul_comm]
        dsimp [μ]; linarith [hr z]
      have hAz : B₀ + |C₀| + |μ z₀| + 1 < A₀ * ‖z‖ :=
        (div_lt_iff₀' hA₀).mp (lt_of_le_of_lt hR_ge_div hz_ball)
      have hAz2 : (B₀ + |C₀| + |μ z₀| + 1) * ‖z‖ < A₀ * ‖z‖ ^ 2 := by nlinarith
      have hC_lt : |C₀| + |μ z₀| + 1 < (|C₀| + |μ z₀| + 1) * ‖z‖ := by
        have hpos_sum : 0 < |C₀| + |μ z₀| + 1 := by positivity
        nlinarith
      have hμ_gt : μ z₀ < μ z := by
        have h1 : |μ z₀| < A₀ * ‖z‖ ^ 2 - B₀ * ‖z‖ - |C₀| := by linarith
        linarith [le_abs_self (μ z₀), neg_abs_le C₀]
      exact le_trans (hvMin ⟨hz₀, by simpa [Metric.mem_closedBall, dist_zero_right] using hR_ge_z₀⟩)
        hμ_gt.le
  exact ⟨v, hv_prox, fun v' hv' ↦
    hv'.unique hU_conv (hφ.subset (Set.subset_univ U) hU_conv) hlam hv_prox⟩

private lemma convexOn_lagrangian_primal {f : PrimalSpace m n → ℝ} (hA2 : AssumptionA2 f)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b p : DualSpace l n) :
    ConvexOn ℝ Set.univ (fun z ↦ lagrangian f A b z p) := by
  refine ⟨convex_univ, fun x _ y _ a₁ a₂ ha₁ ha₂ hab ↦ ?_⟩
  have hf := (assumptionA2_iff.mp hA2).2 (Set.mem_univ x) (Set.mem_univ y) ha₁ ha₂ hab
  simp only [lagrangian_def, smul_eq_mul, map_add, map_smul, inner_sub_right, inner_add_right,
    real_inner_smul_right] at hf ⊢
  have hpb : (a₁ + a₂) * ⟪p, b⟫_ℝ = ⟪p, b⟫_ℝ := by rw [hab, one_mul]
  linarith only [hf, hpb]

private lemma convexOn_neg_lagrangian_dual (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n) (x : PrimalSpace m n) :
    ConvexOn ℝ Set.univ (fun z ↦ -lagrangian f A b x z) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a₁ a₂ _ _ hab ↦ ?_⟩
  simp only [lagrangian_def, smul_eq_mul, inner_add_left, real_inner_smul_left]
  have hfx : (a₁ + a₂) * f x = f x := by rw [hab, one_mul]
  linarith only [hfx]

/-- Existence and uniqueness of the primal proximal minimizer of the Lagrangian on `X`. -/
theorem existsUnique_isProxMinOn_lagrangian {X : Set (PrimalSpace m n)} {f : PrimalSpace m n → ℝ}
    {A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ} {b : DualSpace l n}
    (hA1 : AssumptionA1 X f A b) (hA2 : AssumptionA2 f) {lam : ℝ} (hlam : 0 < lam)
    (u : PrimalSpace m n) (p : DualSpace l n) :
    ∃! v, IsProxMinOn X (fun z ↦ lagrangian f A b z p) lam u v :=
  existsUnique_isProxMinOn_of_convexOn hA1.set_nonempty hA1.convex hA1.isClosed
    (convexOn_lagrangian_primal hA2 A b p) hlam u

/-- Equivalence between orthogonal projection onto `dualSubspace n I` and dual proximal
minimization of `-lagrangian f A b x`. -/
theorem starProjection_add_smul_sub_iff_isProxMinOn {f : PrimalSpace m n → ℝ}
    {A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ} {b : DualSpace l n}
    {I : Finset (Fin l)} {lam : ℝ} (hlam : 0 < lam)
    (x : PrimalSpace m n) (y p : DualSpace l n) :
    p = (dualSubspace n I).starProjection (y + lam • (matCLM A x - b)) ↔
      IsProxMinOn (dualSubspace n I : Set (DualSpace l n))
        (fun z ↦ -lagrangian f A b x z) lam y p := by
  let K := dualSubspace n I; let r := matCLM A x - b; let u := y + lam • r
  let p₀ := K.starProjection u
  have hp₀_mem : p₀ ∈ K := K.starProjection_apply_mem u
  have hpythag : ∀ z ∈ K, ‖z - u‖ ^ 2 = ‖z - p₀‖ ^ 2 + ‖p₀ - u‖ ^ 2 := fun z hz ↦ by
    have horth := K.starProjection_inner_eq_zero u (z - p₀) (K.sub_mem hz hp₀_mem)
    have horth' : ⟪z - p₀, p₀ - u⟫_ℝ = 0 := by
      rw [real_inner_comm, ← neg_sub u p₀, inner_neg_left, horth, neg_zero]
    rw [show z - u = (z - p₀) + (p₀ - u) by abel, norm_add_sq_real, horth', mul_zero, add_zero]
  have hshift : ∀ z : DualSpace l n,
      -lagrangian f A b x z + (2 * lam)⁻¹ * ‖z - y‖ ^ 2 =
        (2 * lam)⁻¹ * ‖z - u‖ ^ 2 - (f x + ⟪y, r⟫_ℝ + (lam / 2) * ‖r‖ ^ 2) := fun z ↦ by
    have hnorm : ‖z - u‖ ^ 2 = ‖z - y‖ ^ 2 - 2 * lam * ⟪z - y, r⟫_ℝ + lam ^ 2 * ‖r‖ ^ 2 := by
      rw [show z - u = (z - y) - lam • r by dsimp [u]; abel, norm_sub_sq_real,
        real_inner_smul_right, norm_smul, Real.norm_of_nonneg hlam.le]; ring
    have hlam_ne : lam ≠ 0 := hlam.ne'
    rw [lagrangian_def]
    change -(f x + ⟪z, r⟫_ℝ) + (2 * lam)⁻¹ * ‖z - y‖ ^ 2 =
      (2 * lam)⁻¹ * ‖z - u‖ ^ 2 - (f x + ⟪y, r⟫_ℝ + (lam / 2) * ‖r‖ ^ 2)
    rw [hnorm, inner_sub_left z y r]; field_simp; ring
  constructor
  · rintro rfl; refine ⟨hp₀_mem, fun z hz ↦ ?_⟩
    change -lagrangian f A b x p₀ + (2 * lam)⁻¹ * ‖p₀ - y‖ ^ 2 ≤
      -lagrangian f A b x z + (2 * lam)⁻¹ * ‖z - y‖ ^ 2
    rw [hshift p₀, hshift z]
    have hle : ‖p₀ - u‖ ^ 2 ≤ ‖z - u‖ ^ 2 := by rw [hpythag z hz]; linarith [sq_nonneg ‖z - p₀‖]
    have hinv_pos : 0 ≤ (2 * lam)⁻¹ := by positivity
    linarith [mul_le_mul_of_nonneg_left hle hinv_pos]
  · rintro ⟨hp_mem, hp_min⟩
    have hle : -lagrangian f A b x p + (2 * lam)⁻¹ * ‖p - y‖ ^ 2 ≤
        -lagrangian f A b x p₀ + (2 * lam)⁻¹ * ‖p₀ - y‖ ^ 2 := hp_min hp₀_mem
    rw [hshift p, hshift p₀] at hle
    have hinv_pos : 0 < (2 * lam)⁻¹ := by positivity
    have hnorm_le : ‖p - u‖ ^ 2 ≤ ‖p₀ - u‖ ^ 2 := le_of_mul_le_mul_left (by linarith) hinv_pos
    rw [hpythag p hp_mem] at hnorm_le
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith) (sq_nonneg ‖p - p₀‖))))

end Proximal

/-! ### Primal-dual method (PDM) -/

section Method

/-- Predicate characterizing sequences `(x, p, y)` generated by the modified primal-dual method
with index sets `I` and stepsizes `lam`. -/
def IsPDMSeq (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n)
    (I : ℕ → Finset (Fin l)) (lam : ℕ → ℝ) (x : ℕ → PrimalSpace m n)
    (p y : ℕ → DualSpace l n) : Prop :=
  x 0 ∈ X ∧ y 0 ∈ dualSubspace n (I 0) ∧
    ∀ k : ℕ, 1 ≤ k →
      0 < lam k ∧
      p k = (dualSubspace n (I k)).starProjection (y (k - 1) + lam k • (matCLM A (x (k - 1)) - b)) ∧
      IsProxMinOn X (fun z ↦ lagrangian f A b z (p k)) (lam k) (x (k - 1)) (x k) ∧
      y k = (dualSubspace n (I k)).starProjection (y (k - 1) + lam k • (matCLM A (x k) - b))

/-- Definition of `IsPDMSeq`. -/
theorem isPDMSeq_def (X : Set (PrimalSpace m n)) (f : PrimalSpace m n → ℝ)
    (A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ) (b : DualSpace l n)
    (I : ℕ → Finset (Fin l)) (lam : ℕ → ℝ) (x : ℕ → PrimalSpace m n)
    (p y : ℕ → DualSpace l n) :
    IsPDMSeq X f A b I lam x p y ↔
      x 0 ∈ X ∧ y 0 ∈ dualSubspace n (I 0) ∧
        ∀ k : ℕ, 1 ≤ k →
          0 < lam k ∧
          p k = (dualSubspace n (I k)).starProjection
            (y (k - 1) + lam k • (matCLM A (x (k - 1)) - b)) ∧
          IsProxMinOn X (fun z ↦ lagrangian f A b z (p k)) (lam k) (x (k - 1)) (x k) ∧
          y k = (dualSubspace n (I k)).starProjection
            (y (k - 1) + lam k • (matCLM A (x k) - b)) := Iff.rfl

/-- Characterization of `IsPDMSeq`. -/
@[simp, grind =]
theorem isPDMSeq_iff {X : Set (PrimalSpace m n)} {f : PrimalSpace m n → ℝ}
    {A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ} {b : DualSpace l n}
    {I : ℕ → Finset (Fin l)} {lam : ℕ → ℝ} {x : ℕ → PrimalSpace m n}
    {p y : ℕ → DualSpace l n} :
    IsPDMSeq X f A b I lam x p y ↔
      x 0 ∈ X ∧ y 0 ∈ dualSubspace n (I 0) ∧
        ∀ k : ℕ, 1 ≤ k →
          0 < lam k ∧
          p k = (dualSubspace n (I k)).starProjection
            (y (k - 1) + lam k • (matCLM A (x (k - 1)) - b)) ∧
          IsProxMinOn X (fun z ↦ lagrangian f A b z (p k)) (lam k) (x (k - 1)) (x k) ∧
          y k = (dualSubspace n (I k)).starProjection
            (y (k - 1) + lam k • (matCLM A (x k) - b)) := Iff.rfl

variable {X : Set (PrimalSpace m n)} {f : PrimalSpace m n → ℝ}
  {A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ} {b : DualSpace l n}
  {I : ℕ → Finset (Fin l)} {lam : ℕ → ℝ} {x : ℕ → PrimalSpace m n}
  {p y : ℕ → DualSpace l n}

/-- Every primal iterate of a PDM sequence lies in `X`. -/
theorem IsPDMSeq.mem_X (h : IsPDMSeq X f A b I lam x p y) : ∀ k : ℕ, x k ∈ X
  | 0 => h.1
  | k' + 1 => (h.2.2 (k' + 1) (Nat.succ_pos k')).2.2.1.1

/-- Every dual iterate `y k` of a PDM sequence lies in `dualSubspace n (I k)`. -/
theorem IsPDMSeq.mem_dualSubspace (h : IsPDMSeq X f A b I lam x p y) :
    ∀ k : ℕ, y k ∈ dualSubspace n (I k)
  | 0 => h.2.1
  | k' + 1 => by
    rw [(h.2.2 (k' + 1) (Nat.succ_pos k')).2.2.2]
    exact (dualSubspace n (I (k' + 1))).starProjection_apply_mem _

/-- Every intermediate dual iterate `p k` (`1 ≤ k`) lies in `dualSubspace n (I k)`. -/
theorem IsPDMSeq.mem_dualSubspace_mid (h : IsPDMSeq X f A b I lam x p y) {k : ℕ} (hk : 1 ≤ k) :
    p k ∈ dualSubspace n (I k) := by
  rw [(h.2.2 k hk).2.1]; exact (dualSubspace n (I k)).starProjection_apply_mem _

/-- Positivity of stepsizes along a PDM sequence. -/
theorem IsPDMSeq.lam_pos (h : IsPDMSeq X f A b I lam x p y) {k : ℕ} (hk : 1 ≤ k) : 0 < lam k :=
  (h.2.2 k hk).1

/-- Projection formula for `p k` along a PDM sequence. -/
theorem IsPDMSeq.dualMid_eq (h : IsPDMSeq X f A b I lam x p y) {k : ℕ} (hk : 1 ≤ k) :
    p k = (dualSubspace n (I k)).starProjection (y (k - 1) + lam k • (matCLM A (x (k - 1)) - b)) :=
  (h.2.2 k hk).2.1

/-- Primal proximal minimization property along a PDM sequence. -/
theorem IsPDMSeq.primal_isProxMinOn (h : IsPDMSeq X f A b I lam x p y) {k : ℕ} (hk : 1 ≤ k) :
    IsProxMinOn X (fun z ↦ lagrangian f A b z (p k)) (lam k) (x (k - 1)) (x k) :=
  (h.2.2 k hk).2.2.1

/-- Projection formula for `y k` along a PDM sequence. -/
theorem IsPDMSeq.dual_eq (h : IsPDMSeq X f A b I lam x p y) {k : ℕ} (hk : 1 ≤ k) :
    y k = (dualSubspace n (I k)).starProjection (y (k - 1) + lam k • (matCLM A (x k) - b)) :=
  (h.2.2 k hk).2.2.2

/-- Proximal minimization property for `p k` along a PDM sequence. -/
theorem IsPDMSeq.dualMid_isProxMinOn (h : IsPDMSeq X f A b I lam x p y) {k : ℕ} (hk : 1 ≤ k) :
    IsProxMinOn (dualSubspace n (I k) : Set (DualSpace l n))
      (fun z ↦ -lagrangian f A b (x (k - 1)) z) (lam k) (y (k - 1)) (p k) :=
  (starProjection_add_smul_sub_iff_isProxMinOn (h.lam_pos hk) (x (k - 1)) (y (k - 1)) (p k)).mp
    (h.dualMid_eq hk)

/-- Proximal minimization property for `y k` along a PDM sequence. -/
theorem IsPDMSeq.dual_isProxMinOn (h : IsPDMSeq X f A b I lam x p y) {k : ℕ} (hk : 1 ≤ k) :
    IsProxMinOn (dualSubspace n (I k) : Set (DualSpace l n))
      (fun z ↦ -lagrangian f A b (x k) z) (lam k) (y (k - 1)) (y k) :=
  (starProjection_add_smul_sub_iff_isProxMinOn (h.lam_pos hk) (x k) (y (k - 1)) (y k)).mp
    (h.dual_eq hk)

/-- Shifting all sequences of a PDM trajectory by `k₀` preserves `IsPDMSeq`. -/
theorem IsPDMSeq.shift (h : IsPDMSeq X f A b I lam x p y) (k₀ : ℕ) :
    IsPDMSeq X f A b (fun k ↦ I (k + k₀)) (fun k ↦ lam (k + k₀))
      (fun k ↦ x (k + k₀)) (fun k ↦ p (k + k₀)) (fun k ↦ y (k + k₀)) := by
  refine ⟨h.mem_X (0 + k₀), h.mem_dualSubspace (0 + k₀), fun k hk ↦ ?_⟩
  simpa only [Nat.sub_add_comm hk] using h.2.2 (k + k₀) (le_trans hk (Nat.le_add_right k k₀))

/-- Combined primal-dual iterate pair `w^k = (x^k, y^k)` in `PrimalDualSpace m l n`. -/
def pdmPair (x : ℕ → PrimalSpace m n) (y : ℕ → DualSpace l n) (k : ℕ) :
    PrimalDualSpace m l n := WithLp.toLp 2 (x k, y k)

/-- Definition of `pdmPair`. -/
theorem pdmPair_def (x : ℕ → PrimalSpace m n) (y : ℕ → DualSpace l n) (k : ℕ) :
    pdmPair x y k = WithLp.toLp 2 (x k, y k) := rfl

/-- Underlying product pair of `pdmPair`. -/
@[simp, grind =] theorem pdmPair_ofLp (x : ℕ → PrimalSpace m n) (y : ℕ → DualSpace l n) (k : ℕ) :
    (pdmPair x y k).ofLp = (x k, y k) := rfl

/-- First coordinate of `pdmPair`. -/
@[simp] theorem pdmPair_fst (x : ℕ → PrimalSpace m n) (y : ℕ → DualSpace l n) (k : ℕ) :
    (pdmPair x y k).ofLp.1 = x k := rfl

/-- Second coordinate of `pdmPair`. -/
@[simp] theorem pdmPair_snd (x : ℕ → PrimalSpace m n) (y : ℕ → DualSpace l n) (k : ℕ) :
    (pdmPair x y k).ofLp.2 = y k := rfl

/-- Squared distance between `pdmPair x y k` and `w` splits into primal and dual parts. -/
theorem norm_sq_pdmPair_sub (x : ℕ → PrimalSpace m n) (y : ℕ → DualSpace l n) (k : ℕ)
    (w : PrimalDualSpace m l n) :
    ‖pdmPair x y k - w‖ ^ 2 = ‖x k - w.ofLp.1‖ ^ 2 + ‖y k - w.ofLp.2‖ ^ 2 := by
  simpa using norm_sq_primalDual_ofLp (pdmPair x y k - w)

/-- Convergence of `pdmPair x y` is equivalent to convergence of both components. -/
theorem tendsto_pdmPair_iff {x : ℕ → PrimalSpace m n} {y : ℕ → DualSpace l n}
    {w : PrimalDualSpace m l n} :
    Tendsto (pdmPair x y) atTop (𝓝 w) ↔
      Tendsto x atTop (𝓝 w.ofLp.1) ∧ Tendsto y atTop (𝓝 w.ofLp.2) := by
  have h1 : Tendsto (pdmPair x y) atTop (𝓝 w) ↔ Tendsto (fun k ↦ (x k, y k)) atTop (𝓝 w.ofLp) :=
    ⟨fun h ↦ (WithLp.prod_continuous_ofLp 2 (PrimalSpace m n)
        (DualSpace l n)).continuousAt.tendsto.comp h,
      fun h ↦ (WithLp.prod_continuous_toLp 2 (PrimalSpace m n)
        (DualSpace l n)).continuousAt.tendsto.comp h⟩
  rw [h1, Prod.tendsto_iff]

/-- Uniqueness of trajectories satisfying `IsPDMSeq` from given initial iterates `x 0` and `y 0`. -/
theorem isPDMSeq_unique (hX : Convex ℝ X) (hf : AssumptionA2 f)
    {x₁ x₂ : ℕ → PrimalSpace m n} {p₁ p₂ y₁ y₂ : ℕ → DualSpace l n}
    (h₁ : IsPDMSeq X f A b I lam x₁ p₁ y₁) (h₂ : IsPDMSeq X f A b I lam x₂ p₂ y₂)
    (hx₀ : x₁ 0 = x₂ 0) (hy₀ : y₁ 0 = y₂ 0) :
    x₁ = x₂ ∧ y₁ = y₂ ∧ ∀ k, 1 ≤ k → p₁ k = p₂ k := by
  have hxy : ∀ k : ℕ, x₁ k = x₂ k ∧ y₁ k = y₂ k := by
    intro k
    induction k with
    | zero => exact ⟨hx₀, hy₀⟩
    | succ k ih =>
      have hk : 1 ≤ k + 1 := Nat.succ_pos k
      have hp_eq : p₁ (k + 1) = p₂ (k + 1) := by
        rw [h₁.dualMid_eq hk, h₂.dualMid_eq hk, Nat.add_sub_cancel, ih.1, ih.2]
      have hx_eq : x₁ (k + 1) = x₂ (k + 1) := by
        have hprox₁ := h₁.primal_isProxMinOn hk
        rw [hp_eq, Nat.add_sub_cancel, ih.1] at hprox₁
        have hprox₂ := h₂.primal_isProxMinOn hk
        rw [Nat.add_sub_cancel] at hprox₂
        exact hprox₁.unique hX
          ((convexOn_lagrangian_primal hf A b (p₂ (k + 1))).subset (Set.subset_univ X) hX)
          (h₁.lam_pos hk) hprox₂
      exact ⟨hx_eq, by rw [h₁.dual_eq hk, h₂.dual_eq hk, Nat.add_sub_cancel, ih.2, hx_eq]⟩
  refine ⟨funext fun k ↦ (hxy k).1, funext fun k ↦ (hxy k).2, fun k hk ↦ ?_⟩
  rw [h₁.dualMid_eq hk, h₂.dualMid_eq hk, (hxy (k - 1)).1, (hxy (k - 1)).2]

/-- Recursive state pair `(x^k, y^k)` used to construct canonical PDM trajectories. -/
def pdmState (hA1 : AssumptionA1 X f A b) (hA2 : AssumptionA2 f)
    (I : ℕ → Finset (Fin l)) (lam : ℕ → ℝ) (hlam : ∀ k, 1 ≤ k → 0 < lam k)
    (x₀ : PrimalSpace m n) (y₀ : DualSpace l n) : ℕ → PrimalSpace m n × DualSpace l n
  | 0 => (x₀, y₀)
  | k + 1 =>
    let st := pdmState hA1 hA2 I lam hlam x₀ y₀ k
    let pk := (dualSubspace n (I (k + 1))).starProjection
      (st.2 + lam (k + 1) • (matCLM A st.1 - b))
    let xk := Classical.choose
      (existsUnique_isProxMinOn_lagrangian hA1 hA2 (hlam (k + 1) (Nat.succ_pos k)) st.1 pk).exists
    (xk, (dualSubspace n (I (k + 1))).starProjection (st.2 + lam (k + 1) • (matCLM A xk - b)))

/-- Canonical primal sequence generated by PDM from `(x₀, y₀)`. -/
def pdmPrimal (hA1 : AssumptionA1 X f A b) (hA2 : AssumptionA2 f)
    (I : ℕ → Finset (Fin l)) (lam : ℕ → ℝ) (hlam : ∀ k, 1 ≤ k → 0 < lam k)
    (x₀ : PrimalSpace m n) (y₀ : DualSpace l n) (k : ℕ) : PrimalSpace m n :=
  (pdmState hA1 hA2 I lam hlam x₀ y₀ k).1

/-- Canonical dual sequence generated by PDM from `(x₀, y₀)`. -/
def pdmDual (hA1 : AssumptionA1 X f A b) (hA2 : AssumptionA2 f)
    (I : ℕ → Finset (Fin l)) (lam : ℕ → ℝ) (hlam : ∀ k, 1 ≤ k → 0 < lam k)
    (x₀ : PrimalSpace m n) (y₀ : DualSpace l n) (k : ℕ) : DualSpace l n :=
  (pdmState hA1 hA2 I lam hlam x₀ y₀ k).2

/-- Canonical intermediate dual sequence `p^k` generated by PDM from `(x₀, y₀)` (`p^0 = y₀`). -/
def pdmDualMid (hA1 : AssumptionA1 X f A b) (hA2 : AssumptionA2 f)
    (I : ℕ → Finset (Fin l)) (lam : ℕ → ℝ) (hlam : ∀ k, 1 ≤ k → 0 < lam k)
    (x₀ : PrimalSpace m n) (y₀ : DualSpace l n) : ℕ → DualSpace l n
  | 0 => y₀
  | k + 1 =>
    (dualSubspace n (I (k + 1))).starProjection
      (pdmDual hA1 hA2 I lam hlam x₀ y₀ k +
        lam (k + 1) • (matCLM A (pdmPrimal hA1 hA2 I lam hlam x₀ y₀ k) - b))

/-- Initial value of `pdmPrimal`. -/
@[simp] theorem pdmPrimal_zero (hA1 : AssumptionA1 X f A b) (hA2 : AssumptionA2 f)
    (I : ℕ → Finset (Fin l)) (lam : ℕ → ℝ) (hlam : ∀ k, 1 ≤ k → 0 < lam k)
    (x₀ : PrimalSpace m n) (y₀ : DualSpace l n) : pdmPrimal hA1 hA2 I lam hlam x₀ y₀ 0 = x₀ := rfl

/-- Initial value of `pdmDual`. -/
@[simp] theorem pdmDual_zero (hA1 : AssumptionA1 X f A b) (hA2 : AssumptionA2 f)
    (I : ℕ → Finset (Fin l)) (lam : ℕ → ℝ) (hlam : ∀ k, 1 ≤ k → 0 < lam k)
    (x₀ : PrimalSpace m n) (y₀ : DualSpace l n) : pdmDual hA1 hA2 I lam hlam x₀ y₀ 0 = y₀ := rfl

/-- Initial value of `pdmDualMid`. -/
@[simp] theorem pdmDualMid_zero (hA1 : AssumptionA1 X f A b) (hA2 : AssumptionA2 f)
    (I : ℕ → Finset (Fin l)) (lam : ℕ → ℝ) (hlam : ∀ k, 1 ≤ k → 0 < lam k)
    (x₀ : PrimalSpace m n) (y₀ : DualSpace l n) :
    pdmDualMid hA1 hA2 I lam hlam x₀ y₀ 0 = y₀ := rfl

/-- The canonical PDM sequences satisfy `IsPDMSeq`. -/
theorem pdmPrimal_isPDMSeq (hA1 : AssumptionA1 X f A b) (hA2 : AssumptionA2 f)
    {I : ℕ → Finset (Fin l)} {lam : ℕ → ℝ} (hlam : ∀ k, 1 ≤ k → 0 < lam k)
    {x₀ : PrimalSpace m n} {y₀ : DualSpace l n}
    (hx₀ : x₀ ∈ X) (hy₀ : y₀ ∈ dualSubspace n (I 0)) :
    IsPDMSeq X f A b I lam (pdmPrimal hA1 hA2 I lam hlam x₀ y₀)
      (pdmDualMid hA1 hA2 I lam hlam x₀ y₀) (pdmDual hA1 hA2 I lam hlam x₀ y₀) := by
  refine ⟨hx₀, hy₀, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  refine ⟨hlam (m + 1) hk, rfl, Classical.choose_spec
    (existsUnique_isProxMinOn_lagrangian hA1 hA2 (hlam (m + 1) hk)
      (pdmPrimal hA1 hA2 I lam hlam x₀ y₀ m)
      (pdmDualMid hA1 hA2 I lam hlam x₀ y₀ (m + 1))).exists, rfl⟩

/-- Existence and uniqueness of a PDM trajectory from valid initial data `(x₀, y₀)`. -/
theorem existsUnique_isPDMSeq (hA1 : AssumptionA1 X f A b) (hA2 : AssumptionA2 f)
    {I : ℕ → Finset (Fin l)} {lam : ℕ → ℝ} (hlam : ∀ k, 1 ≤ k → 0 < lam k)
    {x₀ : PrimalSpace m n} {y₀ : DualSpace l n}
    (hx₀ : x₀ ∈ X) (hy₀ : y₀ ∈ dualSubspace n (I 0)) :
    ∃ (x : ℕ → PrimalSpace m n) (p y : ℕ → DualSpace l n),
      IsPDMSeq X f A b I lam x p y ∧ x 0 = x₀ ∧ p 0 = y₀ ∧ y 0 = y₀ ∧
      ∀ x' p' y', IsPDMSeq X f A b I lam x' p' y' → x' 0 = x₀ → y' 0 = y₀ →
        x' = x ∧ y' = y ∧ ∀ k, 1 ≤ k → p' k = p k :=
  ⟨pdmPrimal hA1 hA2 I lam hlam x₀ y₀, pdmDualMid hA1 hA2 I lam hlam x₀ y₀,
    pdmDual hA1 hA2 I lam hlam x₀ y₀, pdmPrimal_isPDMSeq hA1 hA2 hlam hx₀ hy₀, rfl, rfl, rfl,
    fun _ _ _ h' hx' hy' ↦ isPDMSeq_unique hA1.convex hA2 h'
      (pdmPrimal_isPDMSeq hA1 hA2 hlam hx₀ hy₀) hx' hy'⟩

end Method

/-! ### Three-point descent inequality -/

section Descent

variable {X : Set (PrimalSpace m n)} {f : PrimalSpace m n → ℝ}
  {A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ} {b : DualSpace l n}
  {I : ℕ → Finset (Fin l)} {lam : ℕ → ℝ} {x : ℕ → PrimalSpace m n}
  {p y : ℕ → DualSpace l n}

/-- Exact dual-step inner-product identity expressing the primal-dual coupling term in terms of
the active submatrix norm. -/
theorem two_mul_lam_inner_dualStep_eq (hPDM : IsPDMSeq X f A b I lam x p y)
    {k : ℕ} (hk : 1 ≤ k) :
    2 * lam k * ⟪y k - p k, matCLM A (x k - x (k - 1))⟫_ℝ =
      2 * lam k ^ 2 * ‖submatCLM A (I k) (x k - x (k - 1))‖ ^ 2 := by
  let P : DualSpace l n →L[ℝ] DualSpace l n := (dualSubspace n (I k)).starProjection
  have hyp : y k - p k = lam k • P (matCLM A (x k - x (k - 1))) := by
    rw [hPDM.dual_eq hk, hPDM.dualMid_eq hk]
    change P (y (k - 1) + lam k • (matCLM A (x k) - b)) -
      P (y (k - 1) + lam k • (matCLM A (x (k - 1)) - b)) = _
    rw [← map_sub, ← map_smul]; congr 1
    rw [add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right, ← map_sub]
  rw [hyp, real_inner_smul_left, inner_starProjection_self_eq_norm_sq,
    norm_starProjection_matCLM_eq_norm_submatCLM]
  ring

/-- One-step squared-norm bound for a PDM trajectory relative to any subproblem saddle point,
in inner-product form. -/
theorem pdmPair_norm_sq_le_add_inner (hA1 : AssumptionA1 X f A b) (hA2 : AssumptionA2 f)
    (hPDM : IsPDMSeq X f A b I lam x p y) {k : ℕ} (hk : 1 ≤ k)
    {wStar : PrimalDualSpace m l n} (hw : wStar ∈ saddlePointSet X f A b (I k)) :
    ‖pdmPair x y k - wStar‖ ^ 2 ≤
      ‖pdmPair x y (k - 1) - wStar‖ ^ 2 - ‖p k - y k‖ ^ 2 - ‖p k - y (k - 1)‖ ^ 2 -
        ‖x k - x (k - 1)‖ ^ 2 +
        2 * lam k * ⟪y k - p k, matCLM A (x k - x (k - 1))⟫_ℝ := by
  let xStar := wStar.ofLp.1; let yStar := wStar.ofLp.2
  obtain ⟨hxStar, hyStar, hmax, hmin⟩ := mem_saddlePointSet_iff.mp hw
  have hlam : 0 < lam k := hPDM.lam_pos hk
  have hprimal_prox := two_mul_sub_le_of_isProxMinOn hA1.convex
    ((convexOn_lagrangian_primal hA2 A b (p k)).subset (Set.subset_univ X) hA1.convex)
    hlam (hPDM.primal_isProxMinOn hk) hxStar
  have hsaddle_ineq := (hmax (p k) (hPDM.mem_dualSubspace_mid hk)).trans (hmin (x k) (hPDM.mem_X k))
  have hprimal_step : ‖x k - xStar‖ ^ 2 ≤
      ‖x (k - 1) - xStar‖ ^ 2 - ‖x k - x (k - 1)‖ ^ 2 +
        2 * lam k * ⟪yStar - p k, matCLM A (x k) - b⟫_ℝ := by
    have h1 : 2 * lam k * (lagrangian f A b (x k) (p k) - lagrangian f A b (x k) yStar) ≤
        ‖xStar - x (k - 1)‖ ^ 2 - ‖xStar - x k‖ ^ 2 - ‖x k - x (k - 1)‖ ^ 2 := by
      linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * lam k)
        (sub_nonpos.mpr hsaddle_ineq)]
    have hlag_diff : lagrangian f A b (x k) (p k) - lagrangian f A b (x k) yStar =
        -⟪yStar - p k, matCLM A (x k) - b⟫_ℝ := by simp only [lagrangian_def, inner_sub_left]; ring
    rw [hlag_diff, norm_sub_rev xStar (x (k - 1)), norm_sub_rev xStar (x k)] at h1; linarith
  have hdual_mid := two_mul_sub_le_of_isProxMinOn (dualSubspace n (I k)).convex
    ((convexOn_neg_lagrangian_dual f A b (x (k - 1))).subset
      (Set.subset_univ _) (dualSubspace n (I k)).convex)
    hlam (hPDM.dualMid_isProxMinOn hk) (hPDM.mem_dualSubspace k)
  have hdual_full := two_mul_sub_le_of_isProxMinOn (dualSubspace n (I k)).convex
    ((convexOn_neg_lagrangian_dual f A b (x k)).subset
      (Set.subset_univ _) (dualSubspace n (I k)).convex)
    hlam (hPDM.dual_isProxMinOn hk) hyStar
  have hdual_step : ‖y k - yStar‖ ^ 2 ≤
      ‖y (k - 1) - yStar‖ ^ 2 - ‖p k - y k‖ ^ 2 - ‖p k - y (k - 1)‖ ^ 2 -
        2 * lam k * (⟪yStar - y k, matCLM A (x k) - b⟫_ℝ +
          ⟪y k - p k, matCLM A (x (k - 1)) - b⟫_ℝ) := by
    have hlag1 : (-lagrangian f A b (x (k - 1)) (p k)) - (-lagrangian f A b (x (k - 1)) (y k)) =
        ⟪y k - p k, matCLM A (x (k - 1)) - b⟫_ℝ := by
      simp only [lagrangian_def, inner_sub_left]; ring
    have hlag2 : (-lagrangian f A b (x k) (y k)) - (-lagrangian f A b (x k) yStar) =
        ⟪yStar - y k, matCLM A (x k) - b⟫_ℝ := by simp only [lagrangian_def, inner_sub_left]; ring
    rw [hlag1, norm_sub_rev (y k) (p k)] at hdual_mid
    rw [hlag2, norm_sub_rev yStar (y (k - 1)), norm_sub_rev yStar (y k)] at hdual_full; linarith
  have hsplit_inner :
      2 * lam k * ⟪yStar - p k, matCLM A (x k) - b⟫_ℝ -
        2 * lam k * (⟪yStar - y k, matCLM A (x k) - b⟫_ℝ +
          ⟪y k - p k, matCLM A (x (k - 1)) - b⟫_ℝ) =
        2 * lam k * ⟪y k - p k, matCLM A (x k - x (k - 1))⟫_ℝ := by
    have h1 : ⟪yStar - p k, matCLM A (x k) - b⟫_ℝ - ⟪yStar - y k, matCLM A (x k) - b⟫_ℝ =
        ⟪y k - p k, matCLM A (x k) - b⟫_ℝ := by
      rw [← inner_sub_left, show (yStar - p k) - (yStar - y k) = y k - p k by abel]
    have h2 : ⟪y k - p k, matCLM A (x k) - b⟫_ℝ - ⟪y k - p k, matCLM A (x (k - 1)) - b⟫_ℝ =
        ⟪y k - p k, matCLM A (x k - x (k - 1))⟫_ℝ := by
      rw [← inner_sub_right, sub_sub_sub_cancel_right, ← map_sub]
    linear_combination 2 * lam k * (h1 + h2)
  rw [norm_sq_pdmPair_sub, norm_sq_pdmPair_sub]
  change ‖x k - xStar‖ ^ 2 + ‖y k - yStar‖ ^ 2 ≤
    ‖x (k - 1) - xStar‖ ^ 2 + ‖y (k - 1) - yStar‖ ^ 2 - ‖p k - y k‖ ^ 2 -
      ‖p k - y (k - 1)‖ ^ 2 - ‖x k - x (k - 1)‖ ^ 2 +
      2 * lam k * ⟪y k - p k, matCLM A (x k - x (k - 1))⟫_ℝ
  linarith

/-- One-step squared-norm bound for a PDM trajectory relative to any subproblem saddle point,
in terms of the active submatrix norm. -/
theorem pdmPair_norm_sq_le_add_submatCLM (hA1 : AssumptionA1 X f A b) (hA2 : AssumptionA2 f)
    (hPDM : IsPDMSeq X f A b I lam x p y) {k : ℕ} (hk : 1 ≤ k)
    {wStar : PrimalDualSpace m l n} (hw : wStar ∈ saddlePointSet X f A b (I k)) :
    ‖pdmPair x y k - wStar‖ ^ 2 ≤
      ‖pdmPair x y (k - 1) - wStar‖ ^ 2 - ‖p k - y k‖ ^ 2 - ‖p k - y (k - 1)‖ ^ 2 -
        ‖x k - x (k - 1)‖ ^ 2 +
        2 * lam k ^ 2 * ‖submatCLM A (I k) (x k - x (k - 1))‖ ^ 2 := by
  have h1 := pdmPair_norm_sq_le_add_inner hA1 hA2 hPDM hk hw
  rwa [two_mul_lam_inner_dualStep_eq hPDM hk] at h1

/-- Monotonicity descent inequality for a PDM trajectory under `StepsizeCond`. -/
theorem pdmPair_norm_sq_step_le (hA1 : AssumptionA1 X f A b) (hA2 : AssumptionA2 f)
    (hPDM : IsPDMSeq X f A b I lam x p y) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {k : ℕ} (hstep : StepsizeCond A (I (k + 1)) τ (lam (k + 1)))
    {wStar : PrimalDualSpace m l n} (hw : wStar ∈ saddlePointSet X f A b (I (k + 1))) :
    ‖pdmPair x y (k + 1) - wStar‖ ^ 2 ≤
      ‖pdmPair x y k - wStar‖ ^ 2 -
        (‖p (k + 1) - y (k + 1)‖ ^ 2 + ‖p (k + 1) - y k‖ ^ 2 + τ * ‖x (k + 1) - x k‖ ^ 2) := by
  have hdesc := pdmPair_norm_sq_le_add_submatCLM hA1 hA2 hPDM (Nat.succ_pos k) hw
  have hnorm := hstep.two_mul_sq_norm_le hτ0 hτ1 (x (k + 1) - x k)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hdesc
  linarith

end Descent

/-! ### General convergence properties -/

section Convergence

variable {X : Set (PrimalSpace m n)} {f : PrimalSpace m n → ℝ}
  {A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ} {b : DualSpace l n}
  {I : ℕ → Finset (Fin l)} {lam : ℕ → ℝ} {x : ℕ → PrimalSpace m n}
  {p y : ℕ → DualSpace l n}

private instance instProperSpacePrimalDualSpace : ProperSpace (PrimalDualSpace m l n) :=
  let _ : FiniteDimensional ℝ (PrimalDualSpace m l n) :=
    (WithLp.linearEquiv 2 ℝ (PrimalSpace m n × DualSpace l n)).symm.finiteDimensional
  FiniteDimensional.proper ℝ (PrimalDualSpace m l n)

private lemma tendsto_sub_one_atTop_of_strictMono {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (fun s ↦ φ s - 1) atTop atTop :=
  tendsto_atTop_atTop.mpr fun N ↦ by
    obtain ⟨S, hS⟩ := tendsto_atTop_atTop.mp hφ.tendsto_atTop (N + 1)
    exact ⟨S, fun s hs ↦ Nat.le_sub_of_add_le (hS s hs)⟩

private lemma tendsto_subseq_prev_of_diff {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} {φ : ℕ → ℕ} {uBar : E} (hφ : StrictMono φ) (hφ_ge : ∀ s, 1 ≤ φ s)
    (hu_lim : Tendsto (fun s ↦ u (φ s)) atTop (𝓝 uBar))
    (hdiff : Tendsto (fun k ↦ u (k + 1) - u k) atTop (𝓝 0)) :
    Tendsto (fun s ↦ u (φ s - 1)) atTop (𝓝 uBar) := by
  have hd : Tendsto (fun s ↦ u (φ s) - u (φ s - 1)) atTop (𝓝 0) :=
    (hdiff.comp (tendsto_sub_one_atTop_of_strictMono hφ)).congr fun s ↦ by
      rw [Function.comp_apply, Nat.sub_add_cancel (hφ_ge s)]
  simpa using hu_lim.sub hd

private lemma tendsto_abs_prox_err_zero {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} {φ : ℕ → ℕ} {z uBar : E} {τ : ℝ}
    (h1 : Tendsto (fun s ↦ u (φ s)) atTop (𝓝 uBar))
    (h0 : Tendsto (fun s ↦ u (φ s - 1)) atTop (𝓝 uBar)) :
    Tendsto (fun s ↦ |‖z - u (φ s - 1)‖ ^ 2 - ‖z - u (φ s)‖ ^ 2 -
      ‖u (φ s) - u (φ s - 1)‖ ^ 2| / (2 * τ)) atTop (𝓝 0) := by
  have hsq1 := ((tendsto_const_nhds (x := z)).sub h0).norm.pow 2
  have hsq2 := ((tendsto_const_nhds (x := z)).sub h1).norm.pow 2
  have hsq3 : Tendsto (fun s ↦ ‖u (φ s) - u (φ s - 1)‖ ^ 2) atTop (𝓝 0) := by
    simpa using (h1.sub h0).norm.pow 2
  have hnum : Tendsto (fun s ↦
      |‖z - u (φ s - 1)‖ ^ 2 - ‖z - u (φ s)‖ ^ 2 - ‖u (φ s) - u (φ s - 1)‖ ^ 2|)
      atTop (𝓝 0) := by simpa using ((hsq1.sub hsq2).sub hsq3).abs
  simpa using hnum.div_const (2 * τ)

private lemma div_two_mul_lam_le_abs_div {a lval τ : ℝ} (hτ : 0 < τ) (hl : τ ≤ lval) :
    a / (2 * lval) ≤ |a| / (2 * τ) :=
  (div_le_div_of_nonneg_right (le_abs_self a) (by linarith)).trans
    (div_le_div_of_nonneg_left (abs_nonneg a) (by positivity) (by linarith))

private lemma mapClusterPt_of_tendsto_strictMono {α : Type*} [TopologicalSpace α]
    {u : ℕ → α} {φ : ℕ → ℕ} {a : α} (hφ : StrictMono φ)
    (hlim : Tendsto (fun s ↦ u (φ s)) atTop (𝓝 a)) : MapClusterPt a atTop u := by
  change Tendsto (u ∘ φ) atTop (𝓝 a) at hlim
  have hle : Filter.map (u ∘ φ) atTop ≤ Filter.map u atTop := by
    rw [← Filter.map_map]; exact Filter.map_mono hφ.tendsto_atTop
  exact ClusterPt.mono (show ClusterPt a (Filter.map (u ∘ φ) atTop) from hlim.mapClusterPt) hle

private lemma mapClusterPt_add_iff {α : Type*} [TopologicalSpace α]
    (u : ℕ → α) (k' : ℕ) (w : α) :
    MapClusterPt w atTop (fun m ↦ u (m + k')) ↔ MapClusterPt w atTop u := by
  have hmap : Filter.map (fun m ↦ u (m + k')) atTop = Filter.map u atTop := by
    change Filter.map (u ∘ (· + k')) atTop = Filter.map u atTop
    rw [← Filter.map_map, map_add_atTop_eq_nat]
  simp only [MapClusterPt, hmap]

private lemma exists_strictMono_shift {α : Type*} {I : ℕ → α} {J₀ : α} (k' : ℕ)
    (h : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ s, I (φ s) = J₀) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ r, I (ψ r + k') = J₀ := by
  obtain ⟨φ, hφ, hφ_eq⟩ := h
  obtain ⟨s₀, hs₀⟩ := tendsto_atTop_atTop.mp hφ.tendsto_atTop k'
  refine ⟨fun r ↦ φ (r + s₀) - k', fun r₁ r₂ hr ↦ Nat.sub_lt_sub_right
    (hs₀ (r₁ + s₀) (Nat.le_add_left s₀ r₁)) (hφ (Nat.add_lt_add_right hr s₀)), fun r ↦ ?_⟩
  rw [Nat.sub_add_cancel (hs₀ (r + s₀) (Nat.le_add_left s₀ r))]; exact hφ_eq (r + s₀)

private lemma max_one_le_add {k' m : ℕ} (hm : 1 ≤ m) : max 1 k' ≤ m + k' :=
  max_le (le_trans hm (Nat.le_add_right m k')) (Nat.le_add_left k' m)

/-- Any cluster point of a PDM trajectory obtained along a subsequence with constant active index
set `J` is a saddle point for the subproblem indexed by `J`. -/
theorem mem_saddlePointSet_of_subseq_eq (hX_conv : Convex ℝ X) (hX_closed : IsClosed X)
    (hA2 : AssumptionA2 f) (hPDM : IsPDMSeq X f A b I lam x p y)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hφ_ge : ∀ s, 1 ≤ φ s)
    {J : Finset (Fin l)} (hI : ∀ s, I (φ s) = J) {wBar : PrimalDualSpace m l n}
    (hw : Tendsto (fun s ↦ pdmPair x y (φ s)) atTop (𝓝 wBar))
    (hp_sub : Tendsto (fun k ↦ p (k + 1) - y (k + 1)) atTop (𝓝 0))
    (hx_sub : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0))
    (hy_sub : Tendsto (fun k ↦ y (k + 1) - y k) atTop (𝓝 0))
    {τ : ℝ} (hτ : 0 < τ) (hlam : ∀ k, 1 ≤ k → τ ≤ lam k) :
    wBar ∈ saddlePointSet X f A b J := by
  have hx_lim : Tendsto (fun s ↦ x (φ s)) atTop (𝓝 wBar.ofLp.1) :=
    (WithLp.fstL 2 ℝ (PrimalSpace m n) (DualSpace l n)).continuous.continuousAt.tendsto.comp hw
  have hy_lim : Tendsto (fun s ↦ y (φ s)) atTop (𝓝 wBar.ofLp.2) :=
    (WithLp.sndL 2 ℝ (PrimalSpace m n) (DualSpace l n)).continuous.continuousAt.tendsto.comp hw
  have hx_prev_lim := tendsto_subseq_prev_of_diff hφ hφ_ge hx_lim hx_sub
  have hy_prev_lim := tendsto_subseq_prev_of_diff hφ hφ_ge hy_lim hy_sub
  have hp_lim : Tendsto (fun s ↦ p (φ s)) atTop (𝓝 wBar.ofLp.2) := by
    have hdiff : Tendsto (fun s ↦ p (φ s) - y (φ s)) atTop (𝓝 0) :=
      (hp_sub.comp (tendsto_sub_one_atTop_of_strictMono hφ)).congr fun s ↦ by
        rw [Function.comp_apply, Nat.sub_add_cancel (hφ_ge s)]
    simpa using hdiff.add hy_lim
  have hxBar_mem : wBar.ofLp.1 ∈ X :=
    hX_closed.mem_of_tendsto hx_lim (Eventually.of_forall fun s ↦ hPDM.mem_X (φ s))
  have hyBar_mem : wBar.ofLp.2 ∈ dualSubspace n J :=
    (dualSubspace n J).isClosed_of_finiteDimensional.mem_of_tendsto hy_lim
      (Eventually.of_forall fun s ↦ hI s ▸ hPDM.mem_dualSubspace (φ s))
  have hlag_lim : ∀ (u : ℕ → DualSpace l n) (uBar : DualSpace l n),
      Tendsto u atTop (𝓝 uBar) → Tendsto (fun s ↦ lagrangian f A b (x (φ s)) (u s)) atTop
        (𝓝 (lagrangian f A b wBar.ofLp.1 uBar)) := fun u uBar hu ↦
    (hA2.continuous.tendsto _).comp hx_lim |>.add
      (hu.inner (((matCLM A).continuous.tendsto _).comp hx_lim |>.sub tendsto_const_nhds))
  have hprimal_min : ∀ z ∈ X,
      lagrangian f A b wBar.ofLp.1 wBar.ofLp.2 ≤ lagrangian f A b z wBar.ofLp.2 := fun z hz ↦ by
    have hg_lim := tendsto_abs_prox_err_zero (z := z) (τ := τ) hx_lim hx_prev_lim
    have hcont_lag : Tendsto
        (fun s ↦ lagrangian f A b (x (φ s)) (p (φ s)) - lagrangian f A b z (p (φ s)))
        atTop (𝓝 (lagrangian f A b wBar.ofLp.1 wBar.ofLp.2 - lagrangian f A b z wBar.ofLp.2)) :=
      (hlag_lim (fun s ↦ p (φ s)) wBar.ofLp.2 hp_lim).sub
        ((tendsto_const_nhds (x := f z)).add
          (hp_lim.inner (tendsto_const_nhds (x := matCLM A z - b))))
    have hle : ∀ s,
        lagrangian f A b (x (φ s)) (p (φ s)) - lagrangian f A b z (p (φ s)) ≤
          |‖z - x (φ s - 1)‖ ^ 2 - ‖z - x (φ s)‖ ^ 2 - ‖x (φ s) - x (φ s - 1)‖ ^ 2| /
            (2 * τ) := fun s ↦ by
      have hk := hφ_ge s
      have hprox := two_mul_sub_le_of_isProxMinOn hX_conv
        ((convexOn_lagrangian_primal hA2 A b (p (φ s))).subset (Set.subset_univ X) hX_conv)
        (hPDM.lam_pos hk) (hPDM.primal_isProxMinOn hk) hz
      have h2lam_pos : 0 < 2 * lam (φ s) := by linarith [hPDM.lam_pos hk]
      have hdiv1 := div_le_div_of_nonneg_right hprox h2lam_pos.le
      rw [mul_div_cancel_left₀ _ h2lam_pos.ne'] at hdiv1
      exact hdiv1.trans (div_two_mul_lam_le_abs_div hτ (hlam (φ s) hk))
    linarith [le_of_tendsto_of_tendsto hcont_lag hg_lim (Eventually.of_forall hle)]
  have hdual_max : ∀ z ∈ dualSubspace n J,
      lagrangian f A b wBar.ofLp.1 z ≤ lagrangian f A b wBar.ofLp.1 wBar.ofLp.2 := fun z hz ↦ by
    have hg_lim := tendsto_abs_prox_err_zero (z := z) (τ := τ) hy_lim hy_prev_lim
    have hcont_dual : Tendsto
        (fun s ↦ lagrangian f A b (x (φ s)) z - lagrangian f A b (x (φ s)) (y (φ s)))
        atTop (𝓝 (lagrangian f A b wBar.ofLp.1 z - lagrangian f A b wBar.ofLp.1 wBar.ofLp.2)) :=
      (hlag_lim (fun _ ↦ z) z tendsto_const_nhds).sub
        (hlag_lim (fun s ↦ y (φ s)) wBar.ofLp.2 hy_lim)
    have hle : ∀ s,
        lagrangian f A b (x (φ s)) z - lagrangian f A b (x (φ s)) (y (φ s)) ≤
          |‖z - y (φ s - 1)‖ ^ 2 - ‖z - y (φ s)‖ ^ 2 - ‖y (φ s) - y (φ s - 1)‖ ^ 2| /
            (2 * τ) := fun s ↦ by
      have hk := hφ_ge s
      have hprox := two_mul_sub_le_of_isProxMinOn (dualSubspace n (I (φ s))).convex
        ((convexOn_neg_lagrangian_dual f A b (x (φ s))).subset
          (Set.subset_univ _) (dualSubspace n (I (φ s))).convex)
        (hPDM.lam_pos hk) (hPDM.dual_isProxMinOn hk) (hI s ▸ hz)
      have h2lam_pos : 0 < 2 * lam (φ s) := by linarith [hPDM.lam_pos hk]
      have hdiv1 := div_le_div_of_nonneg_right (show 2 * lam (φ s) *
          (lagrangian f A b (x (φ s)) z - lagrangian f A b (x (φ s)) (y (φ s))) ≤
          ‖z - y (φ s - 1)‖ ^ 2 - ‖z - y (φ s)‖ ^ 2 - ‖y (φ s) - y (φ s - 1)‖ ^ 2 by linarith)
        h2lam_pos.le
      rw [mul_div_cancel_left₀ _ h2lam_pos.ne'] at hdiv1
      exact hdiv1.trans (div_two_mul_lam_le_abs_div hτ (hlam (φ s) hk))
    linarith [le_of_tendsto_of_tendsto hcont_dual hg_lim (Eventually.of_forall hle)]
  exact mem_saddlePointSet_iff.mpr ⟨hxBar_mem, hyBar_mem, hdual_max, hprimal_min⟩

private lemma tendsto_zero_of_sq_le_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    (v : ℕ → E) {bseq : ℕ → ℝ} (hb_lim : Tendsto bseq atTop (𝓝 0))
    (hle : ∀ k, ‖v k‖ ^ 2 ≤ bseq k) :
    Tendsto v atTop (𝓝 0) ∧ Tendsto (fun k ↦ ‖v k‖) atTop (𝓝 0) := by
  have hsq_lim := squeeze_zero (fun k ↦ sq_nonneg ‖v k‖) hle hb_lim
  have hnorm_lim : Tendsto (fun k ↦ ‖v k‖) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim
  exact ⟨tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim, hnorm_lim⟩

/-- Quasi-Fejér dissipation, vanishing consecutive differences, distance convergence, and
boundedness along a PDM trajectory when a common saddle point exists for all `k ≥ 1`. -/
theorem pdm_fejer_dissipation (hA1 : AssumptionA1 X f A b) (hA2 : AssumptionA2 f)
    (hPDM : IsPDMSeq X f A b I lam x p y)
    {wStar : PrimalDualSpace m l n} (hw : wStar ∈ ⋂ k ∈ Set.Ici 1, saddlePointSet X f A b (I k))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hsteps : ∀ k, 1 ≤ k → StepsizeCond A (I k) τ (lam k)) :
    Summable (fun k ↦
        ‖p (k + 1) - y (k + 1)‖ ^ 2 + ‖p (k + 1) - y k‖ ^ 2 + τ * ‖x (k + 1) - x k‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖p (k + 1) - y (k + 1)‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖p (k + 1) - y k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖y (k + 1) - y k‖) atTop (𝓝 0) ∧
      (∃ σ ≥ 0, Tendsto (fun k ↦ ‖pdmPair x y k - wStar‖) atTop (𝓝 σ)) ∧
      Bornology.IsBounded (Set.range (pdmPair x y)) := by
  let u : ℕ → ℝ := fun k ↦ ‖pdmPair x y k - wStar‖ ^ 2
  let d : ℕ → ℝ := fun k ↦
    ‖p (k + 1) - y (k + 1)‖ ^ 2 + ‖p (k + 1) - y k‖ ^ 2 + τ * ‖x (k + 1) - x k‖ ^ 2
  have hrec : ∀ k, u (k + 1) ≤ u k - d k + 0 := fun k ↦ by
    simpa only [add_zero] using pdmPair_norm_sq_step_le hA1 hA2 hPDM hτ0.le hτ1.le
      (hsteps (k + 1) (Nat.succ_pos k)) (Set.mem_iInter₂.mp hw (k + 1) (Nat.succ_pos k))
  obtain ⟨hd_sum, hd_lim, L, -, hL_lim⟩ :=
    quasi_fejer_additive (u := u) (b := d) (ε := 0) (fun k ↦ sq_nonneg _) (fun k ↦ by positivity)
      (fun _ ↦ le_rfl) hrec summable_zero
  have hpy := tendsto_zero_of_sq_le_tendsto_zero (fun k ↦ p (k + 1) - y (k + 1)) hd_lim fun k ↦ by
    dsimp [d]
    linarith [sq_nonneg ‖p (k + 1) - y k‖, mul_nonneg hτ0.le (sq_nonneg ‖x (k + 1) - x k‖)]
  have hpy_prev := tendsto_zero_of_sq_le_tendsto_zero (fun k ↦ p (k + 1) - y k) hd_lim fun k ↦ by
    dsimp [d]
    linarith [sq_nonneg ‖p (k + 1) - y (k + 1)‖, mul_nonneg hτ0.le (sq_nonneg ‖x (k + 1) - x k‖)]
  have hx_diff := tendsto_zero_of_sq_le_tendsto_zero (fun k ↦ x (k + 1) - x k)
      (by simpa using hd_lim.div_const τ) fun k ↦ by
    have hle : τ * ‖x (k + 1) - x k‖ ^ 2 ≤ d k := by
      dsimp [d]; linarith [sq_nonneg ‖p (k + 1) - y (k + 1)‖, sq_nonneg ‖p (k + 1) - y k‖]
    have hdiv := div_le_div_of_nonneg_right hle hτ0.le; rwa [mul_div_cancel_left₀ _ hτ0.ne'] at hdiv
  have hy_diff_norm : Tendsto (fun k ↦ ‖y (k + 1) - y k‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      ((by simpa using hpy_prev.1.sub hpy.1 :
        Tendsto (fun k ↦ (p (k + 1) - y k) - (p (k + 1) - y (k + 1))) atTop (𝓝 0)).congr
          fun k ↦ by abel)
  have hσ_lim : Tendsto (fun k ↦ ‖pdmPair x y k - wStar‖) atTop (𝓝 (Real.sqrt L)) :=
    (Real.continuous_sqrt.continuousAt.tendsto.comp hL_lim).congr
      fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun k ↦ by
    have hd_nonneg : 0 ≤ d k := by positivity
    linarith [hrec k]
  have hbdd : Bornology.IsBounded (Set.range (pdmPair x y)) := by
    rw [Metric.isBounded_iff_subset_closedBall wStar]
    refine ⟨‖pdmPair x y 0 - wStar‖, ?_⟩; rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hu_anti (Nat.zero_le k))
  exact ⟨hd_sum, hpy.2, hpy_prev.2, hx_diff.2, hy_diff_norm,
    ⟨Real.sqrt L, Real.sqrt_nonneg L, hσ_lim⟩, hbdd⟩

/-- Any cluster point of a PDM trajectory (under the assumptions of general convergence) arises
from an infinitely repeated index set `J` and belongs to `saddlePointSet X f A b J`. -/
theorem pdm_mapClusterPt_exists_freq_eq (hA1 : AssumptionA1 X f A b) (hA2 : AssumptionA2 f)
    (hPDM : IsPDMSeq X f A b I lam x p y)
    (hW : (⋂ k ∈ Set.Ici 1, saddlePointSet X f A b (I k)).Nonempty)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hsteps : ∀ k, 1 ≤ k → StepsizeCond A (I k) τ (lam k))
    {wBar : PrimalDualSpace m l n} (hcl : MapClusterPt wBar atTop (pdmPair x y)) :
    ∃ J : Finset (Fin l), (∃ᶠ k in atTop, I k = J) ∧ wBar ∈ saddlePointSet X f A b J := by
  obtain ⟨wStar, hwStar⟩ := hW
  obtain ⟨-, hp_lim, -, hx_lim, hy_lim, -, -⟩ :=
    pdm_fejer_dissipation hA1 hA2 hPDM hwStar hτ0 hτ1 hsteps
  obtain ⟨ψ, hψ, hψ_lim⟩ := hcl.tendsto_subseq
  let ψ' : ℕ → ℕ := fun s ↦ ψ (s + 1)
  have hψ' : StrictMono ψ' := hψ.comp fun _ _ h ↦ Nat.add_lt_add_right h 1
  have hψ'_ge : ∀ s, 1 ≤ ψ' s := fun s ↦ lt_of_le_of_lt (Nat.zero_le _) (hψ (Nat.succ_pos s))
  obtain ⟨J, hJ_inf⟩ := Finite.exists_infinite_fiber (fun s ↦ I (ψ' s))
  obtain ⟨η, hη, hη_eq⟩ := extraction_of_frequently_atTop (frequently_atTop.mpr fun N ↦ by
    obtain ⟨s, hs_mem, hs_ge⟩ := (Set.infinite_coe_iff.mp hJ_inf).exists_gt N
    exact ⟨s, hs_ge.le, hs_mem⟩)
  let φ : ℕ → ℕ := fun r ↦ ψ' (η r)
  have hφ : StrictMono φ := hψ'.comp hη
  have hfreq_I : ∃ᶠ k in atTop, I k = J := frequently_atTop.mpr fun N ↦ by
    obtain ⟨r, hr⟩ := tendsto_atTop_atTop.mp hφ.tendsto_atTop N; exact ⟨φ r, hr r le_rfl, hη_eq r⟩
  exact ⟨J, hfreq_I, mem_saddlePointSet_of_subseq_eq hA1.convex hA1.isClosed hA2 hPDM hφ
    (fun r ↦ hψ'_ge (η r)) hη_eq ((hψ_lim.comp (tendsto_add_atTop_nat 1)).comp hη.tendsto_atTop)
    (tendsto_zero_iff_norm_tendsto_zero.mpr hp_lim)
    (tendsto_zero_iff_norm_tendsto_zero.mpr hx_lim)
    (tendsto_zero_iff_norm_tendsto_zero.mpr hy_lim) hτ0 (fun k hk ↦ (hsteps k hk).1)⟩

/-- General convergence of PDM when the subproblem saddle-point sets have nonempty intersection
for `k ≥ 1`: (i) cluster points exist, (ii) every cluster point is a saddle point for some
index set `J`, and (iii) any cluster point lying in the common saddle-point intersection is the
limit of the full sequence. -/
theorem pdm_convergence_of_nonempty_inter (hA1 : AssumptionA1 X f A b) (hA2 : AssumptionA2 f)
    (hPDM : IsPDMSeq X f A b I lam x p y)
    (hW : (⋂ k ∈ Set.Ici 1, saddlePointSet X f A b (I k)).Nonempty)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hsteps : ∀ k, 1 ≤ k → StepsizeCond A (I k) τ (lam k)) :
    (∃ wBar, MapClusterPt wBar atTop (pdmPair x y)) ∧
      (∀ wBar, MapClusterPt wBar atTop (pdmPair x y) →
        ∃ J : Finset (Fin l), wBar ∈ saddlePointSet X f A b J) ∧
      (∀ wBar, MapClusterPt wBar atTop (pdmPair x y) →
        wBar ∈ (⋂ k ∈ Set.Ici 1, saddlePointSet X f A b (I k)) →
        Tendsto (pdmPair x y) atTop (𝓝 wBar)) := by
  obtain ⟨wStar, hwStar⟩ := hW
  obtain ⟨-, -, -, -, -, -, hbdd⟩ := pdm_fejer_dissipation hA1 hA2 hPDM hwStar hτ0 hτ1 hsteps
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall wStar |>.mp hbdd
  obtain ⟨wBar, -, φ₀, hφ₀, hφ₀_lim⟩ :=
    (isCompact_closedBall wStar R).tendsto_subseq fun k ↦ hR (Set.mem_range_self k)
  refine ⟨⟨wBar, mapClusterPt_of_tendsto_strictMono hφ₀ hφ₀_lim⟩, fun w' hw' ↦ ?_,
    fun w' hw'_cl hw'_mem ↦ ?_⟩
  · obtain ⟨J, -, hmem⟩ :=
      pdm_mapClusterPt_exists_freq_eq hA1 hA2 hPDM ⟨wStar, hwStar⟩ hτ0 hτ1 hsteps hw'
    exact ⟨J, hmem⟩
  · obtain ⟨-, -, -, -, -, ⟨σ, -, hσ_lim⟩, -⟩ :=
      pdm_fejer_dissipation hA1 hA2 hPDM hw'_mem hτ0 hτ1 hsteps
    obtain ⟨ψ, hψ, hψ_lim⟩ := hw'_cl.tendsto_subseq
    have hψ_norm : Tendsto (fun s ↦ ‖pdmPair x y (ψ s) - w'‖) atTop (𝓝 0) := by
      simpa using (hψ_lim.sub (tendsto_const_nhds (x := w'))).norm
    have hσ0 : σ = 0 := tendsto_nhds_unique (hσ_lim.comp hψ.tendsto_atTop) hψ_norm
    rw [hσ0] at hσ_lim
    exact tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr hσ_lim)

/-- Eventual version (`k ≥ k'`) of general PDM convergence, derived by shifting the trajectory. -/
theorem pdm_convergence_of_nonempty_inter_eventually (hA1 : AssumptionA1 X f A b)
    (hA2 : AssumptionA2 f) (hPDM : IsPDMSeq X f A b I lam x p y) (k' : ℕ)
    (hW : (⋂ k ∈ Set.Ici (max 1 k'), saddlePointSet X f A b (I k)).Nonempty)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hsteps : ∀ k, max 1 k' ≤ k → StepsizeCond A (I k) τ (lam k)) :
    (∃ wBar, MapClusterPt wBar atTop (pdmPair x y)) ∧
      (∀ wBar, MapClusterPt wBar atTop (pdmPair x y) →
        ∃ J : Finset (Fin l), wBar ∈ saddlePointSet X f A b J) ∧
      (∀ wBar, MapClusterPt wBar atTop (pdmPair x y) →
        wBar ∈ (⋂ k ∈ Set.Ici (max 1 k'), saddlePointSet X f A b (I k)) →
        Tendsto (pdmPair x y) atTop (𝓝 wBar)) := by
  obtain ⟨wStar, hwStar⟩ := hW
  have hW_s : (⋂ m ∈ Set.Ici 1, saddlePointSet X f A b (I (m + k'))).Nonempty :=
    ⟨wStar, Set.mem_iInter₂.mpr fun m hm ↦ Set.mem_iInter₂.mp hwStar (m + k') (max_one_le_add hm)⟩
  obtain ⟨⟨wBar, hwBar⟩, hcl, hconv⟩ := pdm_convergence_of_nonempty_inter hA1 hA2 (hPDM.shift k')
    hW_s hτ0 hτ1 fun m hm ↦ hsteps (m + k') (max_one_le_add hm)
  have hcl_iff := mapClusterPt_add_iff (pdmPair x y) k'
  refine ⟨⟨wBar, (hcl_iff wBar).mp hwBar⟩, fun w hw ↦ hcl w ((hcl_iff w).mpr hw),
    fun w hw_cl hw_mem ↦ ?_⟩
  have hw_mem_s : w ∈ ⋂ m ∈ Set.Ici 1, saddlePointSet X f A b (I (m + k')) :=
    Set.mem_iInter₂.mpr fun m hm ↦ Set.mem_iInter₂.mp hw_mem (m + k') (max_one_le_add hm)
  exact (tendsto_add_atTop_iff_nat k').mp (hconv w ((hcl_iff w).mpr hw_cl) hw_mem_s)

end Convergence

/-! ### Basic-index convergence, monotone rules, and Slater corollaries -/

section BasicIndexConvergence

variable {X : Set (PrimalSpace m n)} {f : PrimalSpace m n → ℝ}
  {A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ} {b : DualSpace l n}
  {I : ℕ → Finset (Fin l)} {lam : ℕ → ℝ} {x : ℕ → PrimalSpace m n}
  {p y : ℕ → DualSpace l n}

/-- Repaired basic-index convergence theorem: assuming nonemptiness of `fullSaddlePointSet X f A b`,
if there is a basic index set `J₀` contained in `I k` for all `k ≥ 1`, then (i) cluster points exist
and every cluster point lies in `fullSaddlePointSet X f A b`, and (ii) if `I` equals `J₀` along a
strictly increasing subsequence, then the full sequence converges to a point of
`fullSaddlePointSet X f A b`. -/
theorem pdm_convergence_of_isBasicIndexSet (hA1 : AssumptionA1 X f A b) (hA2 : AssumptionA2 f)
    (hW : (fullSaddlePointSet X f A b).Nonempty)
    (hPDM : IsPDMSeq X f A b I lam x p y)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hsteps : ∀ k, 1 ≤ k → StepsizeCond A (I k) τ (lam k))
    {J₀ : Finset (Fin l)} (hJ₀ : IsBasicIndexSet A b J₀) (hsub : ∀ k, 1 ≤ k → J₀ ⊆ I k) :
    ((∃ wBar, MapClusterPt wBar atTop (pdmPair x y)) ∧
      (∀ wBar, MapClusterPt wBar atTop (pdmPair x y) → wBar ∈ fullSaddlePointSet X f A b)) ∧
    ((∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ s, I (φ s) = J₀) →
      ∃ wStar ∈ fullSaddlePointSet X f A b, Tendsto (pdmPair x y) atTop (𝓝 wStar)) := by
  obtain ⟨w₀, hw₀⟩ := saddlePointSet_nonempty_of_isBasicIndexSet hJ₀ hW
  have hW_inter : (⋂ k ∈ Set.Ici 1, saddlePointSet X f A b (I k)).Nonempty :=
    ⟨w₀, Set.mem_iInter₂.mpr fun k hk ↦
      saddlePointSet_subset_of_isBasicIndexSetWrt X f (hJ₀.isBasicIndexSetWrt (hsub k hk)) hw₀⟩
  obtain ⟨hex_cl, _, hconv⟩ :=
    pdm_convergence_of_nonempty_inter hA1 hA2 hPDM hW_inter hτ0 hτ1 hsteps
  have hpart1 : ∀ wBar, MapClusterPt wBar atTop (pdmPair x y) →
      wBar ∈ fullSaddlePointSet X f A b := fun wBar hcl ↦ by
    obtain ⟨J, hfreq, hw_J⟩ :=
      pdm_mapClusterPt_exists_freq_eq hA1 hA2 hPDM hW_inter hτ0 hτ1 hsteps hcl
    obtain ⟨k, hk_ge, hk_eq⟩ := (frequently_atTop.mp hfreq) 1
    exact saddlePointSet_subset_full_of_isBasicIndexSet X f
      (hJ₀.superset (hk_eq ▸ hsub k hk_ge)) hw_J
  refine ⟨⟨hex_cl, hpart1⟩, ?_⟩
  rintro ⟨φ, hφ, hφ_eq⟩
  obtain ⟨-, hp_lim, -, hx_lim, hy_lim, -, hbdd⟩ :=
    pdm_fejer_dissipation hA1 hA2 hPDM hW_inter.some_mem hτ0 hτ1 hsteps
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : PrimalDualSpace m l n) |>.mp hbdd
  obtain ⟨wStar, -, η, hη, hη_lim⟩ :=
    (isCompact_closedBall (0 : PrimalDualSpace m l n) R).tendsto_subseq fun s ↦
      hR (Set.mem_range_self (φ s))
  let ψ : ℕ → ℕ := fun r ↦ φ (η (r + 1))
  have hψ : StrictMono ψ := (hφ.comp hη).comp fun _ _ h ↦ Nat.add_lt_add_right h 1
  have hψ_ge : ∀ r, 1 ≤ ψ r :=
    fun r ↦ lt_of_le_of_lt (Nat.zero_le _) ((hφ.comp hη) (Nat.succ_pos r))
  have hψ_lim := hη_lim.comp (tendsto_add_atTop_nat 1)
  have hw_J₀ := mem_saddlePointSet_of_subseq_eq hA1.convex hA1.isClosed hA2 hPDM hψ hψ_ge
    (fun r ↦ hφ_eq (η (r + 1))) hψ_lim (tendsto_zero_iff_norm_tendsto_zero.mpr hp_lim)
    (tendsto_zero_iff_norm_tendsto_zero.mpr hx_lim)
    (tendsto_zero_iff_norm_tendsto_zero.mpr hy_lim) hτ0 (fun k hk ↦ (hsteps k hk).1)
  exact ⟨wStar, saddlePointSet_subset_full_of_isBasicIndexSet X f hJ₀ hw_J₀,
    hconv wStar (mapClusterPt_of_tendsto_strictMono hψ hψ_lim)
      (Set.mem_iInter₂.mpr fun k hk ↦
        saddlePointSet_subset_of_isBasicIndexSetWrt X f (hJ₀.isBasicIndexSetWrt (hsub k hk)) hw_J₀)⟩

/-- Eventual version (`k ≥ k'`) of repaired basic-index convergence. -/
theorem pdm_convergence_of_isBasicIndexSet_eventually (hA1 : AssumptionA1 X f A b)
    (hA2 : AssumptionA2 f) (hW : (fullSaddlePointSet X f A b).Nonempty)
    (hPDM : IsPDMSeq X f A b I lam x p y) (k' : ℕ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hsteps : ∀ k, max 1 k' ≤ k → StepsizeCond A (I k) τ (lam k))
    {J₀ : Finset (Fin l)} (hJ₀ : IsBasicIndexSet A b J₀)
    (hsub : ∀ k, max 1 k' ≤ k → J₀ ⊆ I k) :
    ((∃ wBar, MapClusterPt wBar atTop (pdmPair x y)) ∧
      (∀ wBar, MapClusterPt wBar atTop (pdmPair x y) → wBar ∈ fullSaddlePointSet X f A b)) ∧
    ((∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ s, I (φ s) = J₀) →
      ∃ wStar ∈ fullSaddlePointSet X f A b, Tendsto (pdmPair x y) atTop (𝓝 wStar)) := by
  obtain ⟨⟨⟨wBar, hwBar⟩, hpart1⟩, hpart2⟩ :=
    pdm_convergence_of_isBasicIndexSet hA1 hA2 hW (hPDM.shift k') hτ0 hτ1
      (fun m hm ↦ hsteps (m + k') (max_one_le_add hm)) hJ₀
      (fun m hm ↦ hsub (m + k') (max_one_le_add hm))
  have hcl_iff := mapClusterPt_add_iff (pdmPair x y) k'
  refine ⟨⟨⟨wBar, (hcl_iff wBar).mp hwBar⟩, fun w hw ↦ hpart1 w ((hcl_iff w).mpr hw)⟩, fun h ↦ ?_⟩
  obtain ⟨wStar, hwStar_mem, hwStar_lim⟩ := hpart2 (exists_strictMono_shift k' h)
  exact ⟨wStar, hwStar_mem, (tendsto_add_atTop_iff_nat k').mp hwStar_lim⟩

private lemma chain_of_succ {β : Type*} [Preorder β] {u : ℕ → β} {k' : ℕ}
    (hstep : ∀ k, k' ≤ k → u k ≤ u (k + 1)) {a b : ℕ} (ha : max 1 k' ≤ a) (hab : a ≤ b) :
    u a ≤ u b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    exact ih.trans (hstep (a + d) (le_trans (le_max_right 1 k')
      (le_trans ha (Nat.le_add_right a d))))

private lemma eventually_const_of_subset_succ {l : ℕ} {I : ℕ → Finset (Fin l)} {k' : ℕ}
    (hmono : ∀ k, k' ≤ k → I k ⊆ I (k + 1)) :
    ∃ k₁, max 1 k' ≤ k₁ ∧ ∀ k, k₁ ≤ k → I k = I k₁ := by
  classical
  let P : ℕ → Prop := fun c ↦ ∃ k ≥ max 1 k', l - (I k).card = c
  have hP : ∃ c, P c := ⟨l - (I (max 1 k')).card, max 1 k', le_rfl, rfl⟩
  obtain ⟨k₁, hk₁, hk₁_eq⟩ := Nat.find_spec hP
  refine ⟨k₁, hk₁, fun k hk ↦ ?_⟩
  have hmin := Nat.find_min' hP ⟨k, hk₁.trans hk, rfl⟩
  have hle_l : ∀ j, (I j).card ≤ l := fun j ↦ (I j).card_le_univ.trans_eq (Fintype.card_fin l)
  exact (Finset.eq_of_subset_of_card_le (chain_of_succ (u := I) hmono hk₁ hk)
    (by have h1 := hle_l k; have h2 := hle_l k₁; omega)).symm

private lemma eventually_const_of_succ_subset {l : ℕ} {I : ℕ → Finset (Fin l)} {k' : ℕ}
    (hanti : ∀ k, k' ≤ k → I (k + 1) ⊆ I k) :
    ∃ k₁, max 1 k' ≤ k₁ ∧ ∀ k, k₁ ≤ k → I k = I k₁ := by
  classical
  let P : ℕ → Prop := fun c ↦ ∃ k ≥ max 1 k', (I k).card = c
  have hP : ∃ c, P c := ⟨(I (max 1 k')).card, max 1 k', le_rfl, rfl⟩
  obtain ⟨k₁, hk₁, hk₁_eq⟩ := Nat.find_spec hP
  refine ⟨k₁, hk₁, fun k hk ↦ ?_⟩
  have hle : (I k₁).card ≤ (I k).card := by
    have := Nat.find_min' hP ⟨k, hk₁.trans hk, rfl⟩; omega
  exact Finset.eq_of_subset_of_card_le
    (chain_of_succ (u := fun j ↦ OrderDual.toDual (I j)) hanti hk₁ hk) hle

private lemma pdm_tendsto_of_eventually_const (hA1 : AssumptionA1 X f A b)
    (hA2 : AssumptionA2 f) (hW : (fullSaddlePointSet X f A b).Nonempty)
    (hPDM : IsPDMSeq X f A b I lam x p y) {k' k₁ : ℕ} {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hk₁ : max 1 k' ≤ k₁) (hconst : ∀ k, k₁ ≤ k → I k = I k₁)
    (hsteps : ∀ k, max 1 k' ≤ k → StepsizeCond A (I k) τ (lam k))
    (hJ₁ : IsBasicIndexSet A b (I k₁)) :
    ∃ wStar ∈ fullSaddlePointSet X f A b, Tendsto (pdmPair x y) atTop (𝓝 wStar) :=
  (pdm_convergence_of_isBasicIndexSet_eventually hA1 hA2 hW hPDM k₁ hτ0 hτ1
    (fun k hk ↦ hsteps k (hk₁.trans ((le_max_right 1 k₁).trans hk)))
    hJ₁ (fun k hk ↦ by rw [hconst k (le_trans (le_max_right 1 k₁) hk)])).2
    ⟨fun s ↦ s + k₁, fun _ _ h ↦ Nat.add_lt_add_right h k₁,
      fun s ↦ hconst (s + k₁) (Nat.le_add_left k₁ s)⟩

/-- Full convergence under the monotone increasing index-set rule `I k ⊆ I (k + 1)` (`k ≥ k'`)
when `fullSaddlePointSet` is nonempty and `J₀ ⊆ I k` for a basic index set `J₀`. -/
theorem pdm_tendsto_of_isBasicIndexSet_of_subset_succ (hA1 : AssumptionA1 X f A b)
    (hA2 : AssumptionA2 f) (hW : (fullSaddlePointSet X f A b).Nonempty)
    (hPDM : IsPDMSeq X f A b I lam x p y) (k' : ℕ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hsteps : ∀ k, max 1 k' ≤ k → StepsizeCond A (I k) τ (lam k))
    {J₀ : Finset (Fin l)} (hJ₀ : IsBasicIndexSet A b J₀)
    (hsub : ∀ k, max 1 k' ≤ k → J₀ ⊆ I k)
    (hmono : ∀ k, k' ≤ k → I k ⊆ I (k + 1)) :
    ∃ wStar ∈ fullSaddlePointSet X f A b, Tendsto (pdmPair x y) atTop (𝓝 wStar) := by
  obtain ⟨k₁, hk₁, hconst⟩ := eventually_const_of_subset_succ hmono
  exact pdm_tendsto_of_eventually_const hA1 hA2 hW hPDM hτ0 hτ1 hk₁ hconst hsteps
    (hJ₀.superset (hsub k₁ hk₁))

/-- Full convergence under the monotone decreasing index-set rule `I (k + 1) ⊆ I k` (`k ≥ k'`)
when `fullSaddlePointSet` is nonempty and `J₀ ⊆ I k` for a basic index set `J₀`. -/
theorem pdm_tendsto_of_isBasicIndexSet_of_succ_subset (hA1 : AssumptionA1 X f A b)
    (hA2 : AssumptionA2 f) (hW : (fullSaddlePointSet X f A b).Nonempty)
    (hPDM : IsPDMSeq X f A b I lam x p y) (k' : ℕ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hsteps : ∀ k, max 1 k' ≤ k → StepsizeCond A (I k) τ (lam k))
    {J₀ : Finset (Fin l)} (hJ₀ : IsBasicIndexSet A b J₀)
    (hsub : ∀ k, max 1 k' ≤ k → J₀ ⊆ I k)
    (hanti : ∀ k, k' ≤ k → I (k + 1) ⊆ I k) :
    ∃ wStar ∈ fullSaddlePointSet X f A b, Tendsto (pdmPair x y) atTop (𝓝 wStar) := by
  obtain ⟨k₁, hk₁, hconst⟩ := eventually_const_of_succ_subset hanti
  exact pdm_tendsto_of_eventually_const hA1 hA2 hW hPDM hτ0 hτ1 hk₁ hconst hsteps
    (hJ₀.superset (hsub k₁ hk₁))

/-- Slater interior corollary of basic-index PDM convergence. -/
theorem pdm_convergence_of_isBasicIndexSet_of_interior (hA1 : AssumptionA1 X f A b)
    (hA2 : AssumptionA2 f) (hslater : (interior X ∩ fullAffineSet A b).Nonempty)
    (hPDM : IsPDMSeq X f A b I lam x p y)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hsteps : ∀ k, 1 ≤ k → StepsizeCond A (I k) τ (lam k))
    {J₀ : Finset (Fin l)} (hJ₀ : IsBasicIndexSet A b J₀) (hsub : ∀ k, 1 ≤ k → J₀ ⊆ I k) :
    ((∃ wBar, MapClusterPt wBar atTop (pdmPair x y)) ∧
      (∀ wBar, MapClusterPt wBar atTop (pdmPair x y) → wBar ∈ fullSaddlePointSet X f A b)) ∧
    ((∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ s, I (φ s) = J₀) →
      ∃ wStar ∈ fullSaddlePointSet X f A b, Tendsto (pdmPair x y) atTop (𝓝 wStar)) :=
  pdm_convergence_of_isBasicIndexSet hA1 hA2
    (fullSaddlePointSet_nonempty_of_interior hA1 hA2 hslater) hPDM hτ0 hτ1 hsteps hJ₀ hsub

/-- Full-space corollary (`X = Set.univ`) of basic-index PDM convergence. -/
theorem pdm_convergence_of_isBasicIndexSet_of_eq_univ (hA1 : AssumptionA1 X f A b)
    (hA2 : AssumptionA2 f) (hX : X = Set.univ)
    (hPDM : IsPDMSeq X f A b I lam x p y)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hsteps : ∀ k, 1 ≤ k → StepsizeCond A (I k) τ (lam k))
    {J₀ : Finset (Fin l)} (hJ₀ : IsBasicIndexSet A b J₀) (hsub : ∀ k, 1 ≤ k → J₀ ⊆ I k) :
    ((∃ wBar, MapClusterPt wBar atTop (pdmPair x y)) ∧
      (∀ wBar, MapClusterPt wBar atTop (pdmPair x y) → wBar ∈ fullSaddlePointSet X f A b)) ∧
    ((∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ s, I (φ s) = J₀) →
      ∃ wStar ∈ fullSaddlePointSet X f A b, Tendsto (pdmPair x y) atTop (𝓝 wStar)) :=
  pdm_convergence_of_isBasicIndexSet hA1 hA2
    (fullSaddlePointSet_nonempty_of_eq_univ hA1 hA2 hX) hPDM hτ0 hτ1 hsteps hJ₀ hsub

end BasicIndexConvergence

/-! ### Unconditional convergence when unconstrained minimizers are feasible -/

section UnconstrainedInterConvergence

variable {X : Set (PrimalSpace m n)} {f : PrimalSpace m n → ℝ}
  {A : Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ} {b : DualSpace l n}
  {I : ℕ → Finset (Fin l)} {lam : ℕ → ℝ} {x : ℕ → PrimalSpace m n}
  {p y : ℕ → DualSpace l n}

private lemma fullSaddlePointSet_nonempty_of_unconstrainedSolSet_inter
    (hne : (unconstrainedSolSet X f ∩ fullAffineSet A b).Nonempty) :
    (fullSaddlePointSet X f A b).Nonempty :=
  let ⟨x₀, hx₀⟩ := hne
  ⟨WithLp.toLp 2 (x₀, 0), mem_saddlePointSet_zero_of_mem_unconstrainedSolSet_inter hx₀⟩

/-- Unconditional convergence of PDM when `F^* ∩ F_L` is nonempty: (i) cluster points exist,
(ii) if every `I k` (`k ≥ 1`) is basic, every cluster point belongs to `fullSaddlePointSet X f A b`,
and (iii) if a basic `J₀` satisfies `J₀ ⊆ I k` (`k ≥ 1`) and `I (φ s) = J₀` along a strictly
increasing subsequence, then the full sequence converges to a point of
`fullSaddlePointSet X f A b`. -/
theorem pdm_convergence_of_unconstrainedSolSet_inter (hA1 : AssumptionA1 X f A b)
    (hA2 : AssumptionA2 f) (hne : (unconstrainedSolSet X f ∩ fullAffineSet A b).Nonempty)
    (hPDM : IsPDMSeq X f A b I lam x p y)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hsteps : ∀ k, 1 ≤ k → StepsizeCond A (I k) τ (lam k)) :
    (∃ wBar, MapClusterPt wBar atTop (pdmPair x y)) ∧
      ((∀ k, 1 ≤ k → IsBasicIndexSet A b (I k)) →
        ∀ wBar, MapClusterPt wBar atTop (pdmPair x y) → wBar ∈ fullSaddlePointSet X f A b) ∧
      (∀ J₀ : Finset (Fin l), IsBasicIndexSet A b J₀ → (∀ k, 1 ≤ k → J₀ ⊆ I k) →
        (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ s, I (φ s) = J₀) →
        ∃ wStar ∈ fullSaddlePointSet X f A b, Tendsto (pdmPair x y) atTop (𝓝 wStar)) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hW_inter : (⋂ k ∈ Set.Ici 1, saddlePointSet X f A b (I k)).Nonempty :=
    ⟨WithLp.toLp 2 (x₀, 0), Set.mem_iInter₂.mpr fun k _ ↦
      mem_saddlePointSet_zero_of_mem_unconstrainedSolSet_inter
        ⟨hx₀.1, affineSet_subset_of_subset (Finset.subset_univ (I k)) hx₀.2⟩⟩
  have hW := fullSaddlePointSet_nonempty_of_unconstrainedSolSet_inter ⟨x₀, hx₀⟩
  obtain ⟨hex_cl, _, _⟩ := pdm_convergence_of_nonempty_inter hA1 hA2 hPDM hW_inter hτ0 hτ1 hsteps
  refine ⟨hex_cl, fun hbasic wBar hcl ↦ ?_, fun J₀ hJ₀ hsub hfreq ↦ ?_⟩
  · obtain ⟨J, hfreq, hw_J⟩ :=
      pdm_mapClusterPt_exists_freq_eq hA1 hA2 hPDM hW_inter hτ0 hτ1 hsteps hcl
    obtain ⟨k, hk_ge, hk_eq⟩ := (frequently_atTop.mp hfreq) 1
    exact saddlePointSet_subset_full_of_isBasicIndexSet X f (hk_eq ▸ hbasic k hk_ge) hw_J
  · exact (pdm_convergence_of_isBasicIndexSet hA1 hA2 hW hPDM hτ0 hτ1 hsteps hJ₀ hsub).2 hfreq

/-- Eventual version (`k ≥ k'`) of unconditional PDM convergence when `F^* ∩ F_L` is nonempty. -/
theorem pdm_convergence_of_unconstrainedSolSet_inter_eventually (hA1 : AssumptionA1 X f A b)
    (hA2 : AssumptionA2 f) (hne : (unconstrainedSolSet X f ∩ fullAffineSet A b).Nonempty)
    (hPDM : IsPDMSeq X f A b I lam x p y) (k' : ℕ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hsteps : ∀ k, max 1 k' ≤ k → StepsizeCond A (I k) τ (lam k)) :
    (∃ wBar, MapClusterPt wBar atTop (pdmPair x y)) ∧
      ((∀ k, max 1 k' ≤ k → IsBasicIndexSet A b (I k)) →
        ∀ wBar, MapClusterPt wBar atTop (pdmPair x y) → wBar ∈ fullSaddlePointSet X f A b) ∧
      (∀ J₀ : Finset (Fin l), IsBasicIndexSet A b J₀ → (∀ k, max 1 k' ≤ k → J₀ ⊆ I k) →
        (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ s, I (φ s) = J₀) →
        ∃ wStar ∈ fullSaddlePointSet X f A b, Tendsto (pdmPair x y) atTop (𝓝 wStar)) := by
  obtain ⟨⟨wBar, hwBar⟩, hpart2, hpart3⟩ :=
    pdm_convergence_of_unconstrainedSolSet_inter hA1 hA2 hne (hPDM.shift k') hτ0 hτ1
      fun m hm ↦ hsteps (m + k') (max_one_le_add hm)
  have hcl_iff := mapClusterPt_add_iff (pdmPair x y) k'
  refine ⟨⟨wBar, (hcl_iff wBar).mp hwBar⟩,
    fun hbasic w hw ↦ hpart2 (fun m hm ↦ hbasic (m + k') (max_one_le_add hm)) w
      ((hcl_iff w).mpr hw),
    fun J₀ hJ₀ hsub hfreq ↦ ?_⟩
  obtain ⟨wStar, hwStar_mem, hwStar_lim⟩ :=
    hpart3 J₀ hJ₀ (fun m hm ↦ hsub (m + k') (max_one_le_add hm)) (exists_strictMono_shift k' hfreq)
  exact ⟨wStar, hwStar_mem, (tendsto_add_atTop_iff_nat k').mp hwStar_lim⟩

/-- Full convergence under the monotone increasing index-set rule `I k ⊆ I (k + 1)` (`k ≥ k'`)
when `F^* ∩ F_L` is nonempty and `J₀ ⊆ I k` for a basic index set `J₀`. -/
theorem pdm_tendsto_of_unconstrainedSolSet_inter_of_subset_succ (hA1 : AssumptionA1 X f A b)
    (hA2 : AssumptionA2 f) (hne : (unconstrainedSolSet X f ∩ fullAffineSet A b).Nonempty)
    (hPDM : IsPDMSeq X f A b I lam x p y) (k' : ℕ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hsteps : ∀ k, max 1 k' ≤ k → StepsizeCond A (I k) τ (lam k))
    {J₀ : Finset (Fin l)} (hJ₀ : IsBasicIndexSet A b J₀)
    (hsub : ∀ k, max 1 k' ≤ k → J₀ ⊆ I k)
    (hmono : ∀ k, k' ≤ k → I k ⊆ I (k + 1)) :
    ∃ wStar ∈ fullSaddlePointSet X f A b, Tendsto (pdmPair x y) atTop (𝓝 wStar) :=
  pdm_tendsto_of_isBasicIndexSet_of_subset_succ hA1 hA2
    (fullSaddlePointSet_nonempty_of_unconstrainedSolSet_inter hne)
    hPDM k' hτ0 hτ1 hsteps hJ₀ hsub hmono

/-- Full convergence under the monotone decreasing index-set rule `I (k + 1) ⊆ I k` (`k ≥ k'`)
when `F^* ∩ F_L` is nonempty and every `I k` (`k ≥ max 1 k'`) is basic. -/
theorem pdm_tendsto_of_unconstrainedSolSet_inter_of_succ_subset (hA1 : AssumptionA1 X f A b)
    (hA2 : AssumptionA2 f) (hne : (unconstrainedSolSet X f ∩ fullAffineSet A b).Nonempty)
    (hPDM : IsPDMSeq X f A b I lam x p y) (k' : ℕ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hsteps : ∀ k, max 1 k' ≤ k → StepsizeCond A (I k) τ (lam k))
    (hbasic : ∀ k, max 1 k' ≤ k → IsBasicIndexSet A b (I k))
    (hanti : ∀ k, k' ≤ k → I (k + 1) ⊆ I k) :
    ∃ wStar ∈ fullSaddlePointSet X f A b, Tendsto (pdmPair x y) atTop (𝓝 wStar) := by
  obtain ⟨k₁, hk₁, hconst⟩ := eventually_const_of_succ_subset hanti
  exact pdm_tendsto_of_eventually_const hA1 hA2
    (fullSaddlePointSet_nonempty_of_unconstrainedSolSet_inter hne)
    hPDM hτ0 hτ1 hk₁ hconst hsteps (hbasic k₁ hk₁)

end UnconstrainedInterConvergence

/-! ### Counterexample to the literal un-repaired basic-index convergence statement -/

section Counterexample

/-- Center `(1, 0)` of the tangent closed unit disk in `PrimalSpace 2 1`. -/
def tangentDiskCenter : PrimalSpace 2 1 :=
  primalOfBlocks ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![0]]

/-- Closed unit disk around `(1, 0)` in `PrimalSpace 2 1`. -/
def tangentDiskSet : Set (PrimalSpace 2 1) :=
  Metric.closedBall tangentDiskCenter 1

/-- Linear objective `x ↦ x₁` on `PrimalSpace 2 1`. -/
def tangentDiskObj (x : PrimalSpace 2 1) : ℝ :=
  (primalBlock x 1).ofLp 0

/-- Single-row constraint matrix extracting the first coordinate `x₀`. -/
def tangentDiskMat : Matrix (Fin 1 × Fin 1) (Fin 2 × Fin 1) ℝ :=
  Matrix.of fun (_ : Fin 1 × Fin 1) (p : Fin 2 × Fin 1) ↦ if p.1 = 0 then (1 : ℝ) else 0

private lemma mem_tangentDiskSet_iff (x : PrimalSpace 2 1) :
    x ∈ tangentDiskSet ↔ (x.ofLp (0, 0) - 1) ^ 2 + (x.ofLp (1, 0)) ^ 2 ≤ 1 := by
  rw [tangentDiskSet, Metric.mem_closedBall, dist_eq_norm]
  have hsq : ‖x - tangentDiskCenter‖ ^ 2 = (x.ofLp (0, 0) - 1) ^ 2 + (x.ofLp (1, 0)) ^ 2 := by
    rw [norm_sq_primal_eq_sum_primalBlock, Fin.sum_univ_two, primalBlock_sub, primalBlock_sub]
    simp_rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one]
    simp [tangentDiskCenter, sq]
  exact ⟨fun h ↦ by
      have h1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr h; rwa [one_pow, hsq] at h1,
    fun h ↦ (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)⟩

private lemma matCLM_tangentDiskMat_apply (x : PrimalSpace 2 1) :
    (matCLM tangentDiskMat x).ofLp (0, 0) = x.ofLp (0, 0) := by
  rw [matCLM_apply_ofLp, Matrix.mulVec]
  simp only [tangentDiskMat, Matrix.of_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_one]
  norm_num

private lemma tangentDisk_feasible_eq_zero {x : PrimalSpace 2 1}
    (hx_disk : x ∈ tangentDiskSet) (hx_mat : matCLM tangentDiskMat x = 0) : x = 0 := by
  have hx_le := (mem_tangentDiskSet_iff x).mp hx_disk
  have hx0 : x.ofLp (0, 0) = 0 := by
    simpa [matCLM_tangentDiskMat_apply] using
      congr_arg (fun v : DualSpace 1 1 ↦ v.ofLp (0, 0)) hx_mat
  rw [hx0] at hx_le
  have hx1 : x.ofLp (1, 0) = 0 := by nlinarith
  ext ⟨i, c⟩; fin_cases c; fin_cases i
  · simpa using hx0
  · simpa using hx1

/-- The tangent-disk problem satisfies `AssumptionA1` with unique feasible point `0`. -/
theorem tangentDisk_assumptionA1 :
    AssumptionA1 tangentDiskSet tangentDiskObj tangentDiskMat (0 : DualSpace 1 1) := by
  have hzero_mem : (0 : PrimalSpace 2 1) ∈ fullFeasibleSet tangentDiskSet tangentDiskMat 0 := by
    refine ⟨(mem_tangentDiskSet_iff 0).mpr (by norm_num), ?_⟩
    ext ⟨i, c⟩; fin_cases i; fin_cases c; simp
  have hzero_sol : (0 : PrimalSpace 2 1) ∈
      fullSolSet tangentDiskSet tangentDiskObj tangentDiskMat 0 := by
    refine ⟨hzero_mem, fun x hx ↦ ?_⟩
    change x ∈ fullFeasibleSet tangentDiskSet tangentDiskMat 0 at hx
    rw [mem_fullFeasibleSet_iff] at hx
    change tangentDiskObj 0 ≤ tangentDiskObj x
    rw [tangentDisk_feasible_eq_zero hx.1 hx.2]
  exact ⟨⟨0, hzero_sol⟩, convex_closedBall tangentDiskCenter 1, Metric.isClosed_closedBall⟩

/-- The tangent-disk linear objective satisfies `AssumptionA2`. -/
theorem tangentDisk_assumptionA2 : AssumptionA2 tangentDiskObj :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [tangentDiskObj, smul_eq_mul]⟩

/-- The tangent-disk problem has empty full saddle-point set despite satisfying `(A1)–(A2)`. -/
theorem tangentDisk_fullSaddlePointSet_empty :
    fullSaddlePointSet tangentDiskSet tangentDiskObj tangentDiskMat (0 : DualSpace 1 1) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; rintro wStar hwStar
  obtain ⟨hx_mem, -, hx_eq, hmin⟩ :=
    isSaddlePointFor_iff_submatCLM_eq_and_le.mp (mem_fullSaddlePointSet_iff.mp hwStar)
  have hx_full : matCLM tangentDiskMat wStar.ofLp.1 = 0 := by
    rw [submatCLM_eq_subvec_matCLM, subvec_univ_eq_iff] at hx_eq; exact hx_eq
  have hw1_zero : wStar.ofLp.1 = 0 := tangentDisk_feasible_eq_zero hx_mem hx_full
  let c : ℝ := wStar.ofLp.2.ofLp (0, 0); let t : ℝ := min 1 (1 / (2 * (|c| + 1)))
  have ht_pos : 0 < t := lt_min one_pos (by positivity); have ht_le1 : t ≤ 1 := min_le_left 1 _
  let xt : PrimalSpace 2 1 := primalOfBlocks ![WithLp.toLp 2 ![t ^ 2], WithLp.toLp 2 ![-t]]
  have hxt_mem : xt ∈ tangentDiskSet := by
    rw [mem_tangentDiskSet_iff, show xt.ofLp (0, 0) = t ^ 2 by simp [xt],
      show xt.ofLp (1, 0) = -t by simp [xt]]
    have ht_sq : t ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg t]
  have hle := hmin xt hxt_mem
  have hlag0 : lagrangian tangentDiskObj tangentDiskMat 0 wStar.ofLp.1 wStar.ofLp.2 = 0 := by
    rw [lagrangian_def, hw1_zero]; simp [tangentDiskObj]
  have hinner : ⟪wStar.ofLp.2, matCLM tangentDiskMat xt - 0⟫_ℝ = c * t ^ 2 := by
    simp only [sub_zero, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fintype.sum_prod_type, Fin.sum_univ_one]
    rw [matCLM_tangentDiskMat_apply, show xt.ofLp (0, 0) = t ^ 2 by simp [xt]]
    change t ^ 2 * c = c * t ^ 2; ring
  have hlagt : lagrangian tangentDiskObj tangentDiskMat 0 xt wStar.ofLp.2 = -t + c * t ^ 2 := by
    rw [lagrangian_def, show tangentDiskObj xt = -t by simp [tangentDiskObj, xt], hinner]
  rw [hlag0, hlagt] at hle
  have hct_le : c * t ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self c) ht_pos.le
    have h2 := mul_le_mul_of_nonneg_left (min_le_right 1 (1 / (2 * (|c| + 1)))) (abs_nonneg c)
    have h3 : |c| * (1 / (2 * (|c| + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [abs_nonneg c]
    linarith
  nlinarith

/-- Stepsize verification on the tangent-disk example for `Finset.univ`, `τ = 1 / 4`,
and `lam = 1 / 4`. -/
theorem tangentDisk_stepsizeCond :
    StepsizeCond tangentDiskMat (Finset.univ : Finset (Fin 1)) (1 / 4) (1 / 4) := by
  refine ⟨le_rfl, ?_⟩
  have hop : ‖submatCLM tangentDiskMat (Finset.univ : Finset (Fin 1))‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [one_mul, submatCLM_eq_subvec_matCLM]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_subvec, Fin.sum_univ_one, norm_sq_primal_eq_sum_primalBlock, Fin.sum_univ_two]
    have h0 : ‖dualBlock (matCLM tangentDiskMat z) 0‖ ^ 2 = ‖primalBlock z 0‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_one, dualBlock_ofLp, primalBlock_ofLp, matCLM_tangentDiskMat_apply]
    rw [h0]; linarith [sq_nonneg ‖primalBlock z 1‖]
  have hmul : Real.sqrt 2 * ‖submatCLM tangentDiskMat Finset.univ‖ * (1 / 4 : ℝ) ≤
      Real.sqrt 2 * 1 * (1 / 4) := by gcongr
  refine hmul.trans ((sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_)
  have hsq : (Real.sqrt 2 * 1 * (1 / 4 : ℝ)) ^ 2 = 2 / 16 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [Real.sq_sqrt (by norm_num)]; linarith

/-- Explicit counterexample showing that the literal un-repaired basic-index convergence
statement fails without an extra constraint qualification or `fullSaddlePointSet.Nonempty`
hypothesis. -/
theorem exists_counterexample_unrepaired_thm_3_2 :
    ∃ (I : ℕ → Finset (Fin 1)) (lam : ℕ → ℝ) (τ : ℝ)
      (x : ℕ → PrimalSpace 2 1) (p y : ℕ → DualSpace 1 1),
      IsPDMSeq tangentDiskSet tangentDiskObj tangentDiskMat 0 I lam x p y ∧
      0 < τ ∧ τ < 1 ∧ (∀ k, 1 ≤ k → StepsizeCond tangentDiskMat (I k) τ (lam k)) ∧
      (∃ J₀ : Finset (Fin 1), J₀.Nonempty ∧ IsBasicIndexSet tangentDiskMat 0 J₀ ∧
        (∀ k, 1 ≤ k → J₀ ⊆ I k) ∧ (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ s, I (φ s) = J₀)) ∧
      ¬ ((∃ wBar, MapClusterPt wBar atTop (pdmPair x y)) ∧
          (∀ wBar, MapClusterPt wBar atTop (pdmPair x y) →
            wBar ∈ fullSaddlePointSet tangentDiskSet tangentDiskObj tangentDiskMat 0)) ∧
      ¬ (∃ wStar ∈ fullSaddlePointSet tangentDiskSet tangentDiskObj tangentDiskMat 0,
          Tendsto (pdmPair x y) atTop (𝓝 wStar)) := by
  let I : ℕ → Finset (Fin 1) := fun _ ↦ Finset.univ; let lam : ℕ → ℝ := fun _ ↦ 1 / 4
  have hx₀ : (0 : PrimalSpace 2 1) ∈ tangentDiskSet := (mem_tangentDiskSet_iff 0).mpr (by norm_num)
  have hy₀ : (0 : DualSpace 1 1) ∈ dualSubspace 1 (I 0) := (dualSubspace 1 (I 0)).zero_mem
  obtain ⟨x, p, y, hPDM, -, -, -, -⟩ :=
    existsUnique_isPDMSeq (I := I) (lam := lam) tangentDisk_assumptionA1 tangentDisk_assumptionA2
      (fun _ _ ↦ by norm_num) hx₀ hy₀
  refine ⟨I, lam, 1 / 4, x, p, y, hPDM, by norm_num, by norm_num,
    fun _ _ ↦ tangentDisk_stepsizeCond,
    ⟨Finset.univ, Finset.univ_nonempty, isBasicIndexSet_univ tangentDiskMat 0,
      fun _ _ ↦ Finset.Subset.rfl, ⟨id, strictMono_id, fun _ ↦ rfl⟩⟩,
    fun ⟨⟨wBar, hwBar⟩, hm⟩ ↦ (tangentDisk_fullSaddlePointSet_empty ▸ hm wBar hwBar).elim,
    fun ⟨wStar, hw, _⟩ ↦ (tangentDisk_fullSaddlePointSet_empty ▸ hw).elim⟩

end Counterexample

end Papers.arxiv_2201_00334

end

end
