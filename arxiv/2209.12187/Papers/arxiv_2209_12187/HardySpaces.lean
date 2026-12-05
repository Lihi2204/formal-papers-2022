module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Rong, "The dynamic behavior of
   conjugate multipliers on some reflexive Banach spaces of analytic functions",
   arXiv:2209.12187, https://arxiv.org/abs/2209.12187. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.HardyMultiplier
public import Papers.arxiv_2209_12187.Defs

/-!
# Disc Hardy Spaces $H^p(\mathbb{D})$ as Analytic Function Spaces and Multiplier Symbols

This module bridges the disc Hardy space `Complex.DiskHardySpace p` ($1 \le p < \infty$) with the
abstract `Papers.arxiv_2209_12187.IsAnalyticFunctionSpace` framework on the open unit disc
`Metric.ball (0 : ℂ) 1`, proves sequential and topological continuity of interior point-evaluation
functionals via the Cauchy radial-mean estimate, packages the bounded analytic multiplier property
and reflexivity for $1 < p < \infty$ on `Complex.DiskHardySpace p`, and proves properties of the
concrete nonconstant bounded analytic multiplier symbols defined in
`Papers.arxiv_2209_12187.DiskHardySpace` across all three geometric regimes relative to the unit
circle `Metric.sphere (0 : ℂ) 1`.

## Source correspondence

Formalizes Example 2.8 (lines 473–526) and the concrete multiplier symbols on $H^p(\mathbb{D})$
(Section 1, line 350) of Zhen Rong, *The dynamic behavior of conjugate multipliers on some
reflexive Banach spaces of analytic functions* (`arXiv:2209.12187v2`, 1 June 2023):
- Example 2.8, analytic Banach space setup (lines 474–476):
  `Papers.arxiv_2209_12187.DiskHardySpace.instIsAnalyticFunctionSpace`.
- Example 2.8, continuity of point evaluations via the Cauchy integral formula (lines 480–502):
  `Papers.arxiv_2209_12187.DiskHardySpace.tendsto_apply_of_tendsto`,
  `Papers.arxiv_2209_12187.DiskHardySpace.continuous_eval`,
  `Papers.arxiv_2209_12187.DiskHardySpace.pointEvalCLM_eq_evalCLM`.
- Example 2.8, bounded analytic multiplication operators and supremum norm bound (lines 504–510):
  `Papers.arxiv_2209_12187.DiskHardySpace.exists_mulOp_le_sSup`.
- Example 2.8, reflexivity of $H^p(\mathbb{D})$ for $1 < p < \infty$ (lines 512–525):
  `Papers.arxiv_2209_12187.DiskHardySpace.surjective_inclusionInDoubleDual`.
- Section 1 (line 350) & Example 2.8 concrete multiplier symbols across unit-circle regimes:
  `twoMulSymbol`, `addHalfSymbol`, `halfMulSymbol`, `addThreeSymbol`.
-/

public section

namespace Papers.arxiv_2209_12187.DiskHardySpace

open Filter Metric Set Topology

/-! ### Analytic Function Space Instance, Point Evaluations, Multipliers, and Reflexivity -/

/-- For `1 ≤ p`, the disc Hardy space `Complex.DiskHardySpace p` is an analytic function space on
the open unit disc `Metric.ball (0 : ℂ) 1`. -/
instance instIsAnalyticFunctionSpace (p : ℝ) [Fact (1 ≤ p)] :
    IsAnalyticFunctionSpace (Complex.DiskHardySpace p) (Metric.ball (0 : ℂ) 1) where
  differentiableOn := Complex.DiskHardySpace.differentiableOn
  add_apply f g {z} _ := Complex.DiskHardySpace.add_apply f g z
  smul_apply c f {z} _ := Complex.DiskHardySpace.smul_apply c f z
  ext_on _ _ h := Complex.DiskHardySpace.ext h

/-- If a sequence `u` in `Complex.DiskHardySpace p` (`1 ≤ p`) converges in norm to `f`, then for
every `z ∈ Metric.ball (0 : ℂ) 1` the point evaluations `u n z` converge to `f z`, proved via the
interior Cauchy radial-mean estimate on concentric radii `‖z‖ < r < R < 1`. -/
theorem tendsto_apply_of_tendsto {p : ℝ} [Fact (1 ≤ p)] {u : ℕ → Complex.DiskHardySpace p}
    {f : Complex.DiskHardySpace p} (hu : Tendsto u atTop (nhds f))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Tendsto (fun n ↦ u n z) atTop (nhds (f z)) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  let r : ℝ := (2 * ‖z‖ + 1) / 3
  let R : ℝ := (‖z‖ + 2) / 3
  have hzr : ‖z‖ < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r, R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hc_pos : 0 < (R - r) / R := div_pos (sub_pos.mpr hrR) hR_pos
  have hbound : ∀ n : ℕ, ‖u n z - f z‖ ≤ ‖u n - f‖ / ((R - r) / R) := fun n ↦ by
    have hcauchy := Complex.DiskHardySpace.sub_div_mul_norm_apply_le_norm (u n - f) hzr hrR hR1
    rw [Complex.DiskHardySpace.sub_apply] at hcauchy
    exact (le_div_iff₀' hc_pos).mpr hcauchy
  have hnorm_zero : Tendsto (fun n ↦ ‖u n - f‖ / ((R - r) / R)) atTop (nhds 0) := by
    simpa only [zero_div] using (tendsto_iff_norm_sub_tendsto_zero.mp hu).div_const ((R - r) / R)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) hbound hnorm_zero)

/-- For `1 ≤ p` and every interior point `z ∈ Metric.ball (0 : ℂ) 1`, point evaluation
`f ↦ f z` is continuous on `Complex.DiskHardySpace p`. -/
theorem continuous_eval (p : ℝ) [Fact (1 ≤ p)] {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Continuous (fun f : Complex.DiskHardySpace p ↦ f z) :=
  continuous_iff_seqContinuous.mpr fun _ _ hu ↦ tendsto_apply_of_tendsto hu hz

/-- On `Complex.DiskHardySpace p` (`1 ≤ p`), the abstract point-evaluation functional
`pointEvalCLM` at `z ∈ Metric.ball (0 : ℂ) 1` coincides with
`Complex.DiskHardySpace.evalCLM p z hz`. -/
theorem pointEvalCLM_eq_evalCLM (p : ℝ) [Fact (1 ≤ p)] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hc : Continuous (fun f : Complex.DiskHardySpace p ↦ f z)) :
    pointEvalCLM hz hc = Complex.DiskHardySpace.evalCLM p z hz :=
  ContinuousLinearMap.ext fun f ↦ by
    simp [pointEvalCLM_apply, Complex.DiskHardySpace.evalCLM_apply]

/-- Every bounded complex-differentiable function `ψ` on `Metric.ball (0 : ℂ) 1` defines a
continuous `ℂ`-linear multiplication operator `M` on `Complex.DiskHardySpace p` (`1 ≤ p`) acting
pointwise on `Metric.ball (0 : ℂ) 1` with operator norm bounded above by
`sSup ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1)`. -/
theorem exists_mulOp_le_sSup (p : ℝ) [Fact (1 ≤ p)] (ψ : ℂ → ℂ)
    (hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hψ_bdd : BddAbove ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1)) :
    ∃ M : Complex.DiskHardySpace p →L[ℂ] Complex.DiskHardySpace p,
      (∀ f : Complex.DiskHardySpace p, ∀ z ∈ Metric.ball (0 : ℂ) 1, M f z = ψ z * f z) ∧
        ‖M‖ ≤ sSup ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1) :=
  ⟨Complex.DiskHardySpace.mulOp p ψ hψ_diff hψ_bdd,
    fun f _ hz ↦ Complex.DiskHardySpace.mulOp_apply_of_mem hψ_diff hψ_bdd f hz,
    Complex.DiskHardySpace.norm_mulOp_le p ψ hψ_diff hψ_bdd⟩

/-- For `1 < p`, the canonical embedding of `Complex.DiskHardySpace p` into its continuous
double dual is surjective, so `Complex.DiskHardySpace p` is reflexive. -/
theorem surjective_inclusionInDoubleDual {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ (Complex.DiskHardySpace p)) :=
  Complex.DiskHardySpace.surjective_inclusionInDoubleDual hp

/-! ### Concrete Nonconstant Bounded Analytic Multiplier Symbols on the Unit Disc -/

private lemma half_mem_ball_zero_one : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  norm_num

private lemma bddAbove_image_norm_ball_of_le {φ : ℂ → ℂ} {B : ℝ}
    (hB : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖φ z‖ ≤ B) :
    BddAbove ((fun z ↦ ‖φ z‖) '' Metric.ball (0 : ℂ) 1) := by
  refine ⟨B, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hB z hz

private lemma not_exists_const_ball_of_apply_ne {φ : ℂ → ℂ} (h : φ 0 ≠ φ (1 / 2)) :
    ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = c := by
  rintro ⟨c, hc⟩
  exact h ((hc 0 (mem_ball_self zero_lt_one)).trans (hc (1 / 2) half_mem_ball_zero_one).symm)

/-- The symbol `twoMulSymbol` (`z ↦ 2 * z`) is complex-differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_twoMulSymbol :
    DifferentiableOn ℂ twoMulSymbol (Metric.ball (0 : ℂ) 1) := by
  rw [twoMulSymbol_def]
  exact (differentiable_id.const_mul 2).differentiableOn

/-- The modulus of `twoMulSymbol` (`z ↦ 2 * z`) is bounded above on `Metric.ball (0 : ℂ) 1`. -/
theorem bddAbove_twoMulSymbol :
    BddAbove ((fun z ↦ ‖twoMulSymbol z‖) '' Metric.ball (0 : ℂ) 1) :=
  bddAbove_image_norm_ball_of_le (B := 2) fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [twoMulSymbol_apply, norm_mul, Complex.norm_ofNat]
    linarith

/-- The symbol `twoMulSymbol` (`z ↦ 2 * z`) is nonconstant on `Metric.ball (0 : ℂ) 1`. -/
theorem not_exists_const_twoMulSymbol :
    ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, twoMulSymbol z = c :=
  not_exists_const_ball_of_apply_ne (by norm_num [twoMulSymbol_apply])

/-- The image of `Metric.ball (0 : ℂ) 1` under `twoMulSymbol` (`z ↦ 2 * z`) intersects the unit
circle `Metric.sphere (0 : ℂ) 1`. -/
theorem nonempty_image_twoMulSymbol_inter_sphere :
    (twoMulSymbol '' Metric.ball (0 : ℂ) 1 ∩ Metric.sphere (0 : ℂ) 1).Nonempty :=
  ⟨1, ⟨1 / 2, half_mem_ball_zero_one, by norm_num [twoMulSymbol_apply]⟩, by simp⟩

/-- The symbol `addHalfSymbol` (`z ↦ z + 1 / 2`) is complex-differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_addHalfSymbol :
    DifferentiableOn ℂ addHalfSymbol (Metric.ball (0 : ℂ) 1) := by
  rw [addHalfSymbol_def]
  exact (differentiable_id.add_const (1 / 2 : ℂ)).differentiableOn

/-- The modulus of `addHalfSymbol` (`z ↦ z + 1 / 2`) is bounded above on
`Metric.ball (0 : ℂ) 1`. -/
theorem bddAbove_addHalfSymbol :
    BddAbove ((fun z ↦ ‖addHalfSymbol z‖) '' Metric.ball (0 : ℂ) 1) :=
  bddAbove_image_norm_ball_of_le (B := 3 / 2) fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have htri : ‖z + (1 / 2 : ℂ)‖ ≤ ‖z‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le z (1 / 2 : ℂ)
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [addHalfSymbol_apply]
    linarith

/-- The symbol `addHalfSymbol` (`z ↦ z + 1 / 2`) is nonconstant on `Metric.ball (0 : ℂ) 1`. -/
theorem not_exists_const_addHalfSymbol :
    ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, addHalfSymbol z = c :=
  not_exists_const_ball_of_apply_ne (by norm_num [addHalfSymbol_apply])

/-- The image of `Metric.ball (0 : ℂ) 1` under `addHalfSymbol` (`z ↦ z + 1 / 2`) intersects the
unit circle `Metric.sphere (0 : ℂ) 1`. -/
theorem nonempty_image_addHalfSymbol_inter_sphere :
    (addHalfSymbol '' Metric.ball (0 : ℂ) 1 ∩ Metric.sphere (0 : ℂ) 1).Nonempty :=
  ⟨1, ⟨1 / 2, half_mem_ball_zero_one, by norm_num [addHalfSymbol_apply]⟩, by simp⟩

/-- The symbol `halfMulSymbol` (`z ↦ (1 / 2) * z`) is complex-differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_halfMulSymbol :
    DifferentiableOn ℂ halfMulSymbol (Metric.ball (0 : ℂ) 1) := by
  rw [halfMulSymbol_def]
  exact (differentiable_id.const_mul (1 / 2 : ℂ)).differentiableOn

/-- On `Metric.ball (0 : ℂ) 1`, `halfMulSymbol` (`z ↦ (1 / 2) * z`) has modulus strictly less than
`1`. -/
theorem norm_halfMulSymbol_lt_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖halfMulSymbol z‖ < 1 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [halfMulSymbol_apply, norm_mul, hhalf]
  linarith

/-- The modulus of `halfMulSymbol` (`z ↦ (1 / 2) * z`) is bounded above on
`Metric.ball (0 : ℂ) 1`. -/
theorem bddAbove_halfMulSymbol :
    BddAbove ((fun z ↦ ‖halfMulSymbol z‖) '' Metric.ball (0 : ℂ) 1) :=
  bddAbove_image_norm_ball_of_le (B := 1) fun _ hz ↦ (norm_halfMulSymbol_lt_one hz).le

/-- The symbol `halfMulSymbol` (`z ↦ (1 / 2) * z`) is nonconstant on `Metric.ball (0 : ℂ) 1`. -/
theorem not_exists_const_halfMulSymbol :
    ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, halfMulSymbol z = c :=
  not_exists_const_ball_of_apply_ne (by norm_num [halfMulSymbol_apply])

/-- The image of `Metric.ball (0 : ℂ) 1` under `halfMulSymbol` (`z ↦ (1 / 2) * z`) is disjoint from
the unit circle `Metric.sphere (0 : ℂ) 1`. -/
theorem not_nonempty_image_halfMulSymbol_inter_sphere :
    ¬ (halfMulSymbol '' Metric.ball (0 : ℂ) 1 ∩ Metric.sphere (0 : ℂ) 1).Nonempty := by
  rintro ⟨_, ⟨z, hz, rfl⟩, hw⟩
  exact (norm_halfMulSymbol_lt_one hz).ne (mem_sphere_zero_iff_norm.mp hw)

/-- The symbol `addThreeSymbol` (`z ↦ z + 3`) is complex-differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_addThreeSymbol :
    DifferentiableOn ℂ addThreeSymbol (Metric.ball (0 : ℂ) 1) := by
  rw [addThreeSymbol_def]
  exact (differentiable_id.add_const (3 : ℂ)).differentiableOn

/-- The modulus of `addThreeSymbol` (`z ↦ z + 3`) is bounded above on `Metric.ball (0 : ℂ) 1`. -/
theorem bddAbove_addThreeSymbol :
    BddAbove ((fun z ↦ ‖addThreeSymbol z‖) '' Metric.ball (0 : ℂ) 1) :=
  bddAbove_image_norm_ball_of_le (B := 4) fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have htri : ‖z + (3 : ℂ)‖ ≤ ‖z‖ + ‖(3 : ℂ)‖ := norm_add_le z (3 : ℂ)
    have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
    rw [addThreeSymbol_apply]
    linarith

/-- The symbol `addThreeSymbol` (`z ↦ z + 3`) is nonconstant on `Metric.ball (0 : ℂ) 1`. -/
theorem not_exists_const_addThreeSymbol :
    ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, addThreeSymbol z = c :=
  not_exists_const_ball_of_apply_ne (by norm_num [addThreeSymbol_apply])

/-- On `Metric.ball (0 : ℂ) 1`, `addThreeSymbol` (`z ↦ z + 3`) has modulus strictly greater than
`1`. -/
theorem one_lt_norm_addThreeSymbol {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 < ‖addThreeSymbol z‖ := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have htri : ‖(3 : ℂ)‖ - ‖-z‖ ≤ ‖(3 : ℂ) - (-z)‖ := norm_sub_norm_le (3 : ℂ) (-z)
  rw [norm_neg, sub_neg_eq_add, add_comm, ← addThreeSymbol_apply] at htri
  have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
  linarith

/-- The image of `Metric.ball (0 : ℂ) 1` under `addThreeSymbol` (`z ↦ z + 3`) is disjoint from the
unit circle `Metric.sphere (0 : ℂ) 1`. -/
theorem not_nonempty_image_addThreeSymbol_inter_sphere :
    ¬ (addThreeSymbol '' Metric.ball (0 : ℂ) 1 ∩ Metric.sphere (0 : ℂ) 1).Nonempty := by
  rintro ⟨_, ⟨z, hz, rfl⟩, hw⟩
  exact (one_lt_norm_addThreeSymbol hz).ne' (mem_sphere_zero_iff_norm.mp hw)

end Papers.arxiv_2209_12187.DiskHardySpace
