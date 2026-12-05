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

public import Papers.arxiv_2209_12187.ConjugateMultipliers
public import Papers.arxiv_2209_12187.HardySpaces

/-!
# Conjugate Multipliers on Disc Hardy Spaces $H^p(\mathbb{D})$

This module specializes the general dynamical characterization of conjugate multipliers to the
reflexive disc Hardy spaces `Complex.DiskHardySpace p` ($1 < p < \infty$) on the open unit disc
`Metric.ball (0 : ℂ) 1`, establishes concrete hypercyclic, topologically mixing, Devaney-chaotic,
and non-hypercyclic realizations across all unit-circle intersection regimes, and provides an
unconditional joint-hypothesis non-vacuity witness for the general characterization, under standard
Lean axioms.

## Source correspondence

Formalizes the dynamical characterization in Example 2.8 (`main.tex:527–528`) and the concrete
multiplier examples discussed in Section 1 (`main.tex:350`) and Example 2.8 of Zhen Rong,
*The dynamic behavior of conjugate multipliers on some reflexive Banach spaces of analytic
functions* (`arXiv:2209.12187v2`, 1 June 2023):
- Identification of `Complex.DiskHardySpace.mulOp` with `analyticMulCLM`:
  `Papers.arxiv_2209_12187.DiskHardySpace.mulOp_eq_analyticMulCLM`.
- Example 2.8 main characterization (`main.tex:527`):
  `Papers.arxiv_2209_12187.DiskHardySpace.tfae_precomp_mulOp`,
  `Papers.arxiv_2209_12187.DiskHardySpace.isHypercyclic_precomp_mulOp_iff`,
  `Papers.arxiv_2209_12187.DiskHardySpace.isTopologicallyMixing_precomp_mulOp_iff`,
  `Papers.arxiv_2209_12187.DiskHardySpace.isDevaneyChaotic_precomp_mulOp_iff`.
- Concrete positive realizations (`φ(𝔻) ∩ 𝕋 ≠ ∅`, `z ↦ 2 * z` and `z ↦ z + 1 / 2`) and negative
  realizations (`φ(𝔻) ⊆ 𝔻` via `z ↦ (1 / 2) * z`, and `φ(𝔻) ⊆ ℂ \ closedBall 0 1` via
  `z ↦ z + 3`) on `Complex.DiskHardySpace p` (`1 < p`) and `Complex.DiskHardySpace 3`.
- Joint-hypothesis non-vacuity witness for the general theorem:
  `exists_nontrivial_reflexive_analyticFunctionSpace_isHypercyclic_precomp`.
-/

public section

namespace Papers.arxiv_2209_12187.DiskHardySpace

open Filter Metric Set Topology

/-! ### Identification and Main Characterization on $H^p(\mathbb{D})$ -/

/-- On `Complex.DiskHardySpace p` (`1 ≤ p`), the concrete bounded analytic multiplication operator
`Complex.DiskHardySpace.mulOp p ψ hψ_diff hψ_bdd` coincides with the canonical operator
`analyticMulCLM (exists_mulOp_le_sSup p) hψ_diff hψ_bdd`. -/
theorem mulOp_eq_analyticMulCLM (p : ℝ) [Fact (1 ≤ p)] (ψ : ℂ → ℂ)
    (hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hψ_bdd : BddAbove ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1)) :
    Complex.DiskHardySpace.mulOp p ψ hψ_diff hψ_bdd =
      analyticMulCLM (exists_mulOp_le_sSup p) hψ_diff hψ_bdd :=
  eq_analyticMulCLM_of_forall_apply_eq_mul (exists_mulOp_le_sSup p) hψ_diff hψ_bdd
    fun f _ hz ↦ Complex.DiskHardySpace.mulOp_apply_of_mem hψ_diff hψ_bdd f hz

/-- For `1 < p` and any nonconstant bounded analytic function `φ` on `Metric.ball (0 : ℂ) 1`,
hypercyclicity, topological mixing, Devaney chaos of the conjugate multiplier
`ContinuousLinearMap.precomp ℂ (Complex.DiskHardySpace.mulOp p φ hφ_diff hφ_bdd)` on
`StrongDual ℂ (Complex.DiskHardySpace p)`, and nonemptiness of
`φ '' Metric.ball (0 : ℂ) 1 ∩ Metric.sphere (0 : ℂ) 1` are mutually equivalent. -/
theorem tfae_precomp_mulOp {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hφ_bdd : BddAbove ((fun z ↦ ‖φ z‖) '' Metric.ball (0 : ℂ) 1))
    (hφ_nonconst : ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = c) :
    List.TFAE
      [IsHypercyclic
          (ContinuousLinearMap.precomp ℂ
            (Complex.DiskHardySpace.mulOp p φ hφ_diff hφ_bdd) :
            StrongDual ℂ (Complex.DiskHardySpace p) →L[ℂ]
              StrongDual ℂ (Complex.DiskHardySpace p)),
        IsTopologicallyMixing
          ⇑(ContinuousLinearMap.precomp ℂ
            (Complex.DiskHardySpace.mulOp p φ hφ_diff hφ_bdd) :
            StrongDual ℂ (Complex.DiskHardySpace p) →L[ℂ]
              StrongDual ℂ (Complex.DiskHardySpace p)),
        IsDevaneyChaotic
          ⇑(ContinuousLinearMap.precomp ℂ
            (Complex.DiskHardySpace.mulOp p φ hφ_diff hφ_bdd) :
            StrongDual ℂ (Complex.DiskHardySpace p) →L[ℂ]
              StrongDual ℂ (Complex.DiskHardySpace p)),
        (φ '' Metric.ball (0 : ℂ) 1 ∩ Metric.sphere (0 : ℂ) 1).Nonempty] := by
  rw [mulOp_eq_analyticMulCLM p φ hφ_diff hφ_bdd]
  exact tfae_precomp_analyticMulCLM Metric.isOpen_ball
    ((convex_ball (0 : ℂ) 1).isConnected (Metric.nonempty_ball.mpr zero_lt_one))
    (surjective_inclusionInDoubleDual hp) (fun _ hz ↦ continuous_eval p hz)
    (exists_mulOp_le_sSup p) hφ_diff hφ_bdd hφ_nonconst

/-- Hypercyclicity characterization for conjugate multipliers on `Complex.DiskHardySpace p`
(`1 < p`). -/
theorem isHypercyclic_precomp_mulOp_iff {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hφ_bdd : BddAbove ((fun z ↦ ‖φ z‖) '' Metric.ball (0 : ℂ) 1))
    (hφ_nonconst : ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = c) :
    IsHypercyclic
        (ContinuousLinearMap.precomp ℂ
          (Complex.DiskHardySpace.mulOp p φ hφ_diff hφ_bdd) :
          StrongDual ℂ (Complex.DiskHardySpace p) →L[ℂ]
            StrongDual ℂ (Complex.DiskHardySpace p)) ↔
      (φ '' Metric.ball (0 : ℂ) 1 ∩ Metric.sphere (0 : ℂ) 1).Nonempty :=
  (tfae_precomp_mulOp hp hφ_diff hφ_bdd hφ_nonconst).out 1 4

/-- Topological mixing characterization for conjugate multipliers on `Complex.DiskHardySpace p`
(`1 < p`). -/
theorem isTopologicallyMixing_precomp_mulOp_iff {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hφ_bdd : BddAbove ((fun z ↦ ‖φ z‖) '' Metric.ball (0 : ℂ) 1))
    (hφ_nonconst : ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = c) :
    IsTopologicallyMixing
        ⇑(ContinuousLinearMap.precomp ℂ
          (Complex.DiskHardySpace.mulOp p φ hφ_diff hφ_bdd) :
          StrongDual ℂ (Complex.DiskHardySpace p) →L[ℂ]
            StrongDual ℂ (Complex.DiskHardySpace p)) ↔
      (φ '' Metric.ball (0 : ℂ) 1 ∩ Metric.sphere (0 : ℂ) 1).Nonempty :=
  (tfae_precomp_mulOp hp hφ_diff hφ_bdd hφ_nonconst).out 2 4

/-- Devaney chaos characterization for conjugate multipliers on `Complex.DiskHardySpace p`
(`1 < p`). -/
theorem isDevaneyChaotic_precomp_mulOp_iff {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hφ_bdd : BddAbove ((fun z ↦ ‖φ z‖) '' Metric.ball (0 : ℂ) 1))
    (hφ_nonconst : ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = c) :
    IsDevaneyChaotic
        ⇑(ContinuousLinearMap.precomp ℂ
          (Complex.DiskHardySpace.mulOp p φ hφ_diff hφ_bdd) :
          StrongDual ℂ (Complex.DiskHardySpace p) →L[ℂ]
            StrongDual ℂ (Complex.DiskHardySpace p)) ↔
      (φ '' Metric.ball (0 : ℂ) 1 ∩ Metric.sphere (0 : ℂ) 1).Nonempty :=
  (tfae_precomp_mulOp hp hφ_diff hφ_bdd hφ_nonconst).out 3 4

/-! ### Concrete Positive Realizations: `twoMulSymbol` (`z ↦ 2 * z`) -/

/-- For `1 < p`, the conjugate of multiplication by `twoMulSymbol` (`z ↦ 2 * z`) on
`Complex.DiskHardySpace p` is hypercyclic. -/
theorem isHypercyclic_precomp_mulOp_twoMulSymbol {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) :
    IsHypercyclic
      (ContinuousLinearMap.precomp ℂ
        (Complex.DiskHardySpace.mulOp p twoMulSymbol
          differentiableOn_twoMulSymbol bddAbove_twoMulSymbol) :
        StrongDual ℂ (Complex.DiskHardySpace p) →L[ℂ]
          StrongDual ℂ (Complex.DiskHardySpace p)) :=
  (isHypercyclic_precomp_mulOp_iff hp differentiableOn_twoMulSymbol
    bddAbove_twoMulSymbol not_exists_const_twoMulSymbol).2
    nonempty_image_twoMulSymbol_inter_sphere

/-- For `1 < p`, the conjugate of multiplication by `twoMulSymbol` (`z ↦ 2 * z`) on
`Complex.DiskHardySpace p` is topologically mixing. -/
theorem isTopologicallyMixing_precomp_mulOp_twoMulSymbol {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) :
    IsTopologicallyMixing
      ⇑(ContinuousLinearMap.precomp ℂ
        (Complex.DiskHardySpace.mulOp p twoMulSymbol
          differentiableOn_twoMulSymbol bddAbove_twoMulSymbol) :
        StrongDual ℂ (Complex.DiskHardySpace p) →L[ℂ]
          StrongDual ℂ (Complex.DiskHardySpace p)) :=
  (isTopologicallyMixing_precomp_mulOp_iff hp differentiableOn_twoMulSymbol
    bddAbove_twoMulSymbol not_exists_const_twoMulSymbol).2
    nonempty_image_twoMulSymbol_inter_sphere

/-- For `1 < p`, the conjugate of multiplication by `twoMulSymbol` (`z ↦ 2 * z`) on
`Complex.DiskHardySpace p` is Devaney chaotic. -/
theorem isDevaneyChaotic_precomp_mulOp_twoMulSymbol {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) :
    IsDevaneyChaotic
      ⇑(ContinuousLinearMap.precomp ℂ
        (Complex.DiskHardySpace.mulOp p twoMulSymbol
          differentiableOn_twoMulSymbol bddAbove_twoMulSymbol) :
        StrongDual ℂ (Complex.DiskHardySpace p) →L[ℂ]
          StrongDual ℂ (Complex.DiskHardySpace p)) :=
  (isDevaneyChaotic_precomp_mulOp_iff hp differentiableOn_twoMulSymbol
    bddAbove_twoMulSymbol not_exists_const_twoMulSymbol).2
    nonempty_image_twoMulSymbol_inter_sphere

/-- The conjugate of multiplication by `twoMulSymbol` (`z ↦ 2 * z`) on
`Complex.DiskHardySpace 3` is hypercyclic. -/
theorem isHypercyclic_precomp_mulOp_three_twoMulSymbol :
    IsHypercyclic
      (ContinuousLinearMap.precomp ℂ
        (Complex.DiskHardySpace.mulOp 3 twoMulSymbol
          differentiableOn_twoMulSymbol bddAbove_twoMulSymbol) :
        StrongDual ℂ (Complex.DiskHardySpace 3) →L[ℂ]
          StrongDual ℂ (Complex.DiskHardySpace 3)) :=
  isHypercyclic_precomp_mulOp_twoMulSymbol (p := 3) (by norm_num)

/-- The conjugate of multiplication by `twoMulSymbol` (`z ↦ 2 * z`) on
`Complex.DiskHardySpace 3` is topologically mixing. -/
theorem isTopologicallyMixing_precomp_mulOp_three_twoMulSymbol :
    IsTopologicallyMixing
      ⇑(ContinuousLinearMap.precomp ℂ
        (Complex.DiskHardySpace.mulOp 3 twoMulSymbol
          differentiableOn_twoMulSymbol bddAbove_twoMulSymbol) :
        StrongDual ℂ (Complex.DiskHardySpace 3) →L[ℂ]
          StrongDual ℂ (Complex.DiskHardySpace 3)) :=
  isTopologicallyMixing_precomp_mulOp_twoMulSymbol (p := 3) (by norm_num)

/-- The conjugate of multiplication by `twoMulSymbol` (`z ↦ 2 * z`) on
`Complex.DiskHardySpace 3` is Devaney chaotic. -/
theorem isDevaneyChaotic_precomp_mulOp_three_twoMulSymbol :
    IsDevaneyChaotic
      ⇑(ContinuousLinearMap.precomp ℂ
        (Complex.DiskHardySpace.mulOp 3 twoMulSymbol
          differentiableOn_twoMulSymbol bddAbove_twoMulSymbol) :
        StrongDual ℂ (Complex.DiskHardySpace 3) →L[ℂ]
          StrongDual ℂ (Complex.DiskHardySpace 3)) :=
  isDevaneyChaotic_precomp_mulOp_twoMulSymbol (p := 3) (by norm_num)

/-! ### Concrete Positive Realizations: `addHalfSymbol` (`z ↦ z + 1 / 2`) -/

/-- For `1 < p`, the conjugate of multiplication by `addHalfSymbol` (`z ↦ z + 1 / 2`) on
`Complex.DiskHardySpace p` is hypercyclic. -/
theorem isHypercyclic_precomp_mulOp_addHalfSymbol {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) :
    IsHypercyclic
      (ContinuousLinearMap.precomp ℂ
        (Complex.DiskHardySpace.mulOp p addHalfSymbol
          differentiableOn_addHalfSymbol bddAbove_addHalfSymbol) :
        StrongDual ℂ (Complex.DiskHardySpace p) →L[ℂ]
          StrongDual ℂ (Complex.DiskHardySpace p)) :=
  (isHypercyclic_precomp_mulOp_iff hp differentiableOn_addHalfSymbol
    bddAbove_addHalfSymbol not_exists_const_addHalfSymbol).2
    nonempty_image_addHalfSymbol_inter_sphere

/-- For `1 < p`, the conjugate of multiplication by `addHalfSymbol` (`z ↦ z + 1 / 2`) on
`Complex.DiskHardySpace p` is topologically mixing. -/
theorem isTopologicallyMixing_precomp_mulOp_addHalfSymbol {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) :
    IsTopologicallyMixing
      ⇑(ContinuousLinearMap.precomp ℂ
        (Complex.DiskHardySpace.mulOp p addHalfSymbol
          differentiableOn_addHalfSymbol bddAbove_addHalfSymbol) :
        StrongDual ℂ (Complex.DiskHardySpace p) →L[ℂ]
          StrongDual ℂ (Complex.DiskHardySpace p)) :=
  (isTopologicallyMixing_precomp_mulOp_iff hp differentiableOn_addHalfSymbol
    bddAbove_addHalfSymbol not_exists_const_addHalfSymbol).2
    nonempty_image_addHalfSymbol_inter_sphere

/-- For `1 < p`, the conjugate of multiplication by `addHalfSymbol` (`z ↦ z + 1 / 2`) on
`Complex.DiskHardySpace p` is Devaney chaotic. -/
theorem isDevaneyChaotic_precomp_mulOp_addHalfSymbol {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) :
    IsDevaneyChaotic
      ⇑(ContinuousLinearMap.precomp ℂ
        (Complex.DiskHardySpace.mulOp p addHalfSymbol
          differentiableOn_addHalfSymbol bddAbove_addHalfSymbol) :
        StrongDual ℂ (Complex.DiskHardySpace p) →L[ℂ]
          StrongDual ℂ (Complex.DiskHardySpace p)) :=
  (isDevaneyChaotic_precomp_mulOp_iff hp differentiableOn_addHalfSymbol
    bddAbove_addHalfSymbol not_exists_const_addHalfSymbol).2
    nonempty_image_addHalfSymbol_inter_sphere

/-- The conjugate of multiplication by `addHalfSymbol` (`z ↦ z + 1 / 2`) on
`Complex.DiskHardySpace 3` is hypercyclic. -/
theorem isHypercyclic_precomp_mulOp_three_addHalfSymbol :
    IsHypercyclic
      (ContinuousLinearMap.precomp ℂ
        (Complex.DiskHardySpace.mulOp 3 addHalfSymbol
          differentiableOn_addHalfSymbol bddAbove_addHalfSymbol) :
        StrongDual ℂ (Complex.DiskHardySpace 3) →L[ℂ]
          StrongDual ℂ (Complex.DiskHardySpace 3)) :=
  isHypercyclic_precomp_mulOp_addHalfSymbol (p := 3) (by norm_num)

/-- The conjugate of multiplication by `addHalfSymbol` (`z ↦ z + 1 / 2`) on
`Complex.DiskHardySpace 3` is topologically mixing. -/
theorem isTopologicallyMixing_precomp_mulOp_three_addHalfSymbol :
    IsTopologicallyMixing
      ⇑(ContinuousLinearMap.precomp ℂ
        (Complex.DiskHardySpace.mulOp 3 addHalfSymbol
          differentiableOn_addHalfSymbol bddAbove_addHalfSymbol) :
        StrongDual ℂ (Complex.DiskHardySpace 3) →L[ℂ]
          StrongDual ℂ (Complex.DiskHardySpace 3)) :=
  isTopologicallyMixing_precomp_mulOp_addHalfSymbol (p := 3) (by norm_num)

/-- The conjugate of multiplication by `addHalfSymbol` (`z ↦ z + 1 / 2`) on
`Complex.DiskHardySpace 3` is Devaney chaotic. -/
theorem isDevaneyChaotic_precomp_mulOp_three_addHalfSymbol :
    IsDevaneyChaotic
      ⇑(ContinuousLinearMap.precomp ℂ
        (Complex.DiskHardySpace.mulOp 3 addHalfSymbol
          differentiableOn_addHalfSymbol bddAbove_addHalfSymbol) :
        StrongDual ℂ (Complex.DiskHardySpace 3) →L[ℂ]
          StrongDual ℂ (Complex.DiskHardySpace 3)) :=
  isDevaneyChaotic_precomp_mulOp_addHalfSymbol (p := 3) (by norm_num)

/-! ### Concrete Negative Realizations: `halfMulSymbol` (`z ↦ (1 / 2) * z`) -/

/-- For `1 < p`, the conjugate of multiplication by `halfMulSymbol` (`z ↦ (1 / 2) * z`) on
`Complex.DiskHardySpace p` is not hypercyclic. -/
theorem not_isHypercyclic_precomp_mulOp_halfMulSymbol {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) :
    ¬ IsHypercyclic
      (ContinuousLinearMap.precomp ℂ
        (Complex.DiskHardySpace.mulOp p halfMulSymbol
          differentiableOn_halfMulSymbol bddAbove_halfMulSymbol) :
        StrongDual ℂ (Complex.DiskHardySpace p) →L[ℂ]
          StrongDual ℂ (Complex.DiskHardySpace p)) :=
  (isHypercyclic_precomp_mulOp_iff hp differentiableOn_halfMulSymbol
    bddAbove_halfMulSymbol not_exists_const_halfMulSymbol).not.2
    not_nonempty_image_halfMulSymbol_inter_sphere

/-- For `1 < p`, the conjugate of multiplication by `halfMulSymbol` (`z ↦ (1 / 2) * z`) on
`Complex.DiskHardySpace p` is not topologically mixing. -/
theorem not_isTopologicallyMixing_precomp_mulOp_halfMulSymbol {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) :
    ¬ IsTopologicallyMixing
      ⇑(ContinuousLinearMap.precomp ℂ
        (Complex.DiskHardySpace.mulOp p halfMulSymbol
          differentiableOn_halfMulSymbol bddAbove_halfMulSymbol) :
        StrongDual ℂ (Complex.DiskHardySpace p) →L[ℂ]
          StrongDual ℂ (Complex.DiskHardySpace p)) :=
  (isTopologicallyMixing_precomp_mulOp_iff hp differentiableOn_halfMulSymbol
    bddAbove_halfMulSymbol not_exists_const_halfMulSymbol).not.2
    not_nonempty_image_halfMulSymbol_inter_sphere

/-- For `1 < p`, the conjugate of multiplication by `halfMulSymbol` (`z ↦ (1 / 2) * z`) on
`Complex.DiskHardySpace p` is not Devaney chaotic. -/
theorem not_isDevaneyChaotic_precomp_mulOp_halfMulSymbol {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) :
    ¬ IsDevaneyChaotic
      ⇑(ContinuousLinearMap.precomp ℂ
        (Complex.DiskHardySpace.mulOp p halfMulSymbol
          differentiableOn_halfMulSymbol bddAbove_halfMulSymbol) :
        StrongDual ℂ (Complex.DiskHardySpace p) →L[ℂ]
          StrongDual ℂ (Complex.DiskHardySpace p)) :=
  (isDevaneyChaotic_precomp_mulOp_iff hp differentiableOn_halfMulSymbol
    bddAbove_halfMulSymbol not_exists_const_halfMulSymbol).not.2
    not_nonempty_image_halfMulSymbol_inter_sphere

/-- The conjugate of multiplication by `halfMulSymbol` (`z ↦ (1 / 2) * z`) on
`Complex.DiskHardySpace 3` is not hypercyclic. -/
theorem not_isHypercyclic_precomp_mulOp_three_halfMulSymbol :
    ¬ IsHypercyclic
      (ContinuousLinearMap.precomp ℂ
        (Complex.DiskHardySpace.mulOp 3 halfMulSymbol
          differentiableOn_halfMulSymbol bddAbove_halfMulSymbol) :
        StrongDual ℂ (Complex.DiskHardySpace 3) →L[ℂ]
          StrongDual ℂ (Complex.DiskHardySpace 3)) :=
  not_isHypercyclic_precomp_mulOp_halfMulSymbol (p := 3) (by norm_num)

/-- The conjugate of multiplication by `halfMulSymbol` (`z ↦ (1 / 2) * z`) on
`Complex.DiskHardySpace 3` is not topologically mixing. -/
theorem not_isTopologicallyMixing_precomp_mulOp_three_halfMulSymbol :
    ¬ IsTopologicallyMixing
      ⇑(ContinuousLinearMap.precomp ℂ
        (Complex.DiskHardySpace.mulOp 3 halfMulSymbol
          differentiableOn_halfMulSymbol bddAbove_halfMulSymbol) :
        StrongDual ℂ (Complex.DiskHardySpace 3) →L[ℂ]
          StrongDual ℂ (Complex.DiskHardySpace 3)) :=
  not_isTopologicallyMixing_precomp_mulOp_halfMulSymbol (p := 3) (by norm_num)

/-- The conjugate of multiplication by `halfMulSymbol` (`z ↦ (1 / 2) * z`) on
`Complex.DiskHardySpace 3` is not Devaney chaotic. -/
theorem not_isDevaneyChaotic_precomp_mulOp_three_halfMulSymbol :
    ¬ IsDevaneyChaotic
      ⇑(ContinuousLinearMap.precomp ℂ
        (Complex.DiskHardySpace.mulOp 3 halfMulSymbol
          differentiableOn_halfMulSymbol bddAbove_halfMulSymbol) :
        StrongDual ℂ (Complex.DiskHardySpace 3) →L[ℂ]
          StrongDual ℂ (Complex.DiskHardySpace 3)) :=
  not_isDevaneyChaotic_precomp_mulOp_halfMulSymbol (p := 3) (by norm_num)

/-! ### Concrete Negative Realizations: `addThreeSymbol` (`z ↦ z + 3`) -/

/-- For `1 < p`, the conjugate of multiplication by `addThreeSymbol` (`z ↦ z + 3`) on
`Complex.DiskHardySpace p` is not hypercyclic. -/
theorem not_isHypercyclic_precomp_mulOp_addThreeSymbol {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) :
    ¬ IsHypercyclic
      (ContinuousLinearMap.precomp ℂ
        (Complex.DiskHardySpace.mulOp p addThreeSymbol
          differentiableOn_addThreeSymbol bddAbove_addThreeSymbol) :
        StrongDual ℂ (Complex.DiskHardySpace p) →L[ℂ]
          StrongDual ℂ (Complex.DiskHardySpace p)) :=
  (isHypercyclic_precomp_mulOp_iff hp differentiableOn_addThreeSymbol
    bddAbove_addThreeSymbol not_exists_const_addThreeSymbol).not.2
    not_nonempty_image_addThreeSymbol_inter_sphere

/-- For `1 < p`, the conjugate of multiplication by `addThreeSymbol` (`z ↦ z + 3`) on
`Complex.DiskHardySpace p` is not topologically mixing. -/
theorem not_isTopologicallyMixing_precomp_mulOp_addThreeSymbol {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) :
    ¬ IsTopologicallyMixing
      ⇑(ContinuousLinearMap.precomp ℂ
        (Complex.DiskHardySpace.mulOp p addThreeSymbol
          differentiableOn_addThreeSymbol bddAbove_addThreeSymbol) :
        StrongDual ℂ (Complex.DiskHardySpace p) →L[ℂ]
          StrongDual ℂ (Complex.DiskHardySpace p)) :=
  (isTopologicallyMixing_precomp_mulOp_iff hp differentiableOn_addThreeSymbol
    bddAbove_addThreeSymbol not_exists_const_addThreeSymbol).not.2
    not_nonempty_image_addThreeSymbol_inter_sphere

/-- For `1 < p`, the conjugate of multiplication by `addThreeSymbol` (`z ↦ z + 3`) on
`Complex.DiskHardySpace p` is not Devaney chaotic. -/
theorem not_isDevaneyChaotic_precomp_mulOp_addThreeSymbol {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) :
    ¬ IsDevaneyChaotic
      ⇑(ContinuousLinearMap.precomp ℂ
        (Complex.DiskHardySpace.mulOp p addThreeSymbol
          differentiableOn_addThreeSymbol bddAbove_addThreeSymbol) :
        StrongDual ℂ (Complex.DiskHardySpace p) →L[ℂ]
          StrongDual ℂ (Complex.DiskHardySpace p)) :=
  (isDevaneyChaotic_precomp_mulOp_iff hp differentiableOn_addThreeSymbol
    bddAbove_addThreeSymbol not_exists_const_addThreeSymbol).not.2
    not_nonempty_image_addThreeSymbol_inter_sphere

/-- The conjugate of multiplication by `addThreeSymbol` (`z ↦ z + 3`) on
`Complex.DiskHardySpace 3` is not hypercyclic. -/
theorem not_isHypercyclic_precomp_mulOp_three_addThreeSymbol :
    ¬ IsHypercyclic
      (ContinuousLinearMap.precomp ℂ
        (Complex.DiskHardySpace.mulOp 3 addThreeSymbol
          differentiableOn_addThreeSymbol bddAbove_addThreeSymbol) :
        StrongDual ℂ (Complex.DiskHardySpace 3) →L[ℂ]
          StrongDual ℂ (Complex.DiskHardySpace 3)) :=
  not_isHypercyclic_precomp_mulOp_addThreeSymbol (p := 3) (by norm_num)

/-- The conjugate of multiplication by `addThreeSymbol` (`z ↦ z + 3`) on
`Complex.DiskHardySpace 3` is not topologically mixing. -/
theorem not_isTopologicallyMixing_precomp_mulOp_three_addThreeSymbol :
    ¬ IsTopologicallyMixing
      ⇑(ContinuousLinearMap.precomp ℂ
        (Complex.DiskHardySpace.mulOp 3 addThreeSymbol
          differentiableOn_addThreeSymbol bddAbove_addThreeSymbol) :
        StrongDual ℂ (Complex.DiskHardySpace 3) →L[ℂ]
          StrongDual ℂ (Complex.DiskHardySpace 3)) :=
  not_isTopologicallyMixing_precomp_mulOp_addThreeSymbol (p := 3) (by norm_num)

/-- The conjugate of multiplication by `addThreeSymbol` (`z ↦ z + 3`) on
`Complex.DiskHardySpace 3` is not Devaney chaotic. -/
theorem not_isDevaneyChaotic_precomp_mulOp_three_addThreeSymbol :
    ¬ IsDevaneyChaotic
      ⇑(ContinuousLinearMap.precomp ℂ
        (Complex.DiskHardySpace.mulOp 3 addThreeSymbol
          differentiableOn_addThreeSymbol bddAbove_addThreeSymbol) :
        StrongDual ℂ (Complex.DiskHardySpace 3) →L[ℂ]
          StrongDual ℂ (Complex.DiskHardySpace 3)) :=
  not_isDevaneyChaotic_precomp_mulOp_addThreeSymbol (p := 3) (by norm_num)

/-! ### Joint-Hypothesis Non-Vacuity Witness -/

/-- Unconditional joint-hypothesis non-vacuity witness for the dynamical characterization of
conjugate multipliers, inhabited by `Ω = Metric.ball (0 : ℂ) 1`, `X = Complex.DiskHardySpace 3`,
and `φ = twoMulSymbol`. -/
theorem exists_nontrivial_reflexive_analyticFunctionSpace_isHypercyclic_precomp :
    ∃ (Ω : Set ℂ) (_ : IsOpen Ω) (_ : IsConnected Ω)
      (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X)
      (_ : CompleteSpace X) (_ : Nontrivial X) (_ : FunLike X ℂ ℂ)
      (_ : IsAnalyticFunctionSpace X Ω)
      (_ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X))
      (_ : ∀ z ∈ Ω, Continuous (fun f : X ↦ f z))
      (hmul : ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ Ω → BddAbove ((fun z ↦ ‖ψ z‖) '' Ω) →
        ∃ M : X →L[ℂ] X, (∀ f : X, ∀ z ∈ Ω, M f z = ψ z * f z) ∧
          ‖M‖ ≤ sSup ((fun z ↦ ‖ψ z‖) '' Ω))
      (φ : ℂ → ℂ) (hφ_diff : DifferentiableOn ℂ φ Ω)
      (hφ_bdd : BddAbove ((fun z ↦ ‖φ z‖) '' Ω))
      (_ : ¬ ∃ c : ℂ, ∀ z ∈ Ω, φ z = c),
      IsHypercyclic
          (ContinuousLinearMap.precomp ℂ (analyticMulCLM hmul hφ_diff hφ_bdd) :
            StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∧
        IsTopologicallyMixing
          ⇑(ContinuousLinearMap.precomp ℂ (analyticMulCLM hmul hφ_diff hφ_bdd) :
            StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ∧
        IsDevaneyChaotic
          ⇑(ContinuousLinearMap.precomp ℂ (analyticMulCLM hmul hφ_diff hφ_bdd) :
            StrongDual ℂ X →L[ℂ] StrongDual ℂ X) := by
  refine ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball,
    (convex_ball (0 : ℂ) 1).isConnected (Metric.nonempty_ball.mpr zero_lt_one),
    Complex.DiskHardySpace 3, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, instIsAnalyticFunctionSpace 3,
    surjective_inclusionInDoubleDual (p := 3) (by norm_num),
    fun _ hz ↦ continuous_eval 3 hz, exists_mulOp_le_sSup 3, twoMulSymbol,
    differentiableOn_twoMulSymbol, bddAbove_twoMulSymbol, not_exists_const_twoMulSymbol, ?_⟩
  rw [← mulOp_eq_analyticMulCLM 3 twoMulSymbol differentiableOn_twoMulSymbol bddAbove_twoMulSymbol]
  exact ⟨isHypercyclic_precomp_mulOp_three_twoMulSymbol,
    isTopologicallyMixing_precomp_mulOp_three_twoMulSymbol,
    isDevaneyChaotic_precomp_mulOp_three_twoMulSymbol⟩

end Papers.arxiv_2209_12187.DiskHardySpace
