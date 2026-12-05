module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Khakimov, M. T. Makhammadaliev, U. A.
   Rozikov, "Gibbs measures for HC-model with a countable set of spin values on a Cayley tree",
   arXiv:2205.02025 (v1), https://arxiv.org/abs/2205.02025v1, DOI:
   https://doi.org/10.1007/s11040-023-09453-w. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2205_02025.BoundaryLawWeights

import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Finite-Volume Boundary-Law Distributions and Infinite-Volume Gibbs Measures

This module constructs the infinite-volume Gibbs measure $\mu_l$ on $\mathbb{Z}^V$ associated to
any normalisable normalized boundary law $l = \{l_{xy}\}_{\langle x, y \rangle \in L}$ of the
countable-spin hard-core model (`Section 2`, `Definition 1`, and `Remark 2(a)` of R. M. Khakimov,
M. T. Makhammadaliev, and U. A. Rozikov, *Gibbs measures for HC-model with a countable set of
spin values on a Cayley tree*, `arXiv:2205.02025v1`), proved under standard Lean axioms.

## Main declarations

* `ballBoundaryLawPMF`, `ballBoundaryLawPMF_apply`, `ballBoundaryLawMeasure`,
  `map_ballBoundaryLawMeasure_of_le`, `finsetBoundaryLawMeasure`,
  `isProjectiveMeasureFamily_finsetBoundaryLawMeasure`: finite-ball probability measures and
  projective consistency.
* `rootedBoundaryLawGibbsMeasure`, `finsetBoundaryLawMeasure_eq_of_root`,
  `rootedBoundaryLawGibbsMeasure_eq_of_root`, `boundaryLawGibbsMeasure`,
  `boundaryLawGibbsMeasure_eq_rooted`, `isProjectiveLimit_boundaryLawGibbsMeasure`,
  `boundaryLawGibbsMeasure_congr`: Kolmogorov projective limit construction via
  `MeasureTheory.projectiveLimitExtension` on `V → ℤ` and independence of the choice of root
  $x^0 \in V$.

## Source correspondence

* `RKhM-HardCore-grad-English.tex` (`arXiv:2205.02025v1`):
  * `Section 2`, `Remark 2(a)` (`lines 374–375`): `rootedBoundaryLawGibbsMeasure`,
    `boundaryLawGibbsMeasure`, `boundaryLawGibbsMeasure_eq_rooted`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_02025

open Filter Finset MeasureTheory SimpleGraph Topology
open scoped BigOperators ENNReal NNReal

section BoundaryLawGibbs

/-- Normalized finite-ball probability mass function $\mathbb{P}_{l, V_n}$ on $V_n \to \mathbb{Z}$.
-/
noncomputable def ballBoundaryLawPMF {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    (x₀ : V) (n : ℕ) : PMF (cayleyBallFinset hΓ.isTree x₀ n → ℤ) :=
  ⟨fun η ↦ ENNReal.ofReal (boundaryLawWeight Γ lam l (cayleyBallFinset hΓ.isTree x₀ n) η /
      ∑' η', boundaryLawWeight Γ lam l (cayleyBallFinset hΓ.isTree x₀ n) η'), by
    have hsp := summable_and_pos_boundaryLawWeight_ball hk hΓ hlam hBL hnorm_bl hnorm x₀ n
    set Z := ∑' η' : cayleyBallFinset hΓ.isTree x₀ n → ℤ,
      boundaryLawWeight Γ lam l (cayleyBallFinset hΓ.isTree x₀ n) η'
    have hsum_div : Summable (fun η ↦
        boundaryLawWeight Γ lam l (cayleyBallFinset hΓ.isTree x₀ n) η / Z) :=
      hsp.1.div_const Z
    have htsum_one : (∑' η,
        boundaryLawWeight Γ lam l (cayleyBallFinset hΓ.isTree x₀ n) η / Z) = 1 := by
      rw [tsum_div_const, div_self hsp.2.ne']
    have hnonneg : ∀ η,
        0 ≤ boundaryLawWeight Γ lam l (cayleyBallFinset hΓ.isTree x₀ n) η / Z := fun η ↦
      div_nonneg (boundaryLawWeight_nonneg Γ hlam hBL.1 _ η) hsp.2.le
    have htsum_enn : (∑' η, ENNReal.ofReal
        (boundaryLawWeight Γ lam l (cayleyBallFinset hΓ.isTree x₀ n) η / Z)) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum_div, htsum_one, ENNReal.ofReal_one]
    have hhas := CompleteLattice.summable.hasSum (f := fun η ↦ ENNReal.ofReal
      (boundaryLawWeight Γ lam l (cayleyBallFinset hΓ.isTree x₀ n) η / Z))
    rwa [htsum_enn] at hhas⟩

theorem ballBoundaryLawPMF_apply {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    (x₀ : V) (n : ℕ) (η : cayleyBallFinset hΓ.isTree x₀ n → ℤ) :
    ballBoundaryLawPMF hk hΓ hlam hBL hnorm_bl hnorm x₀ n η =
      ENNReal.ofReal (boundaryLawWeight Γ lam l (cayleyBallFinset hΓ.isTree x₀ n) η /
        ∑' η', boundaryLawWeight Γ lam l (cayleyBallFinset hΓ.isTree x₀ n) η') := rfl

/-- Finite-ball probability measure $\mu_{l, V_n}$ on $V_n \to \mathbb{Z}$. -/
noncomputable def ballBoundaryLawMeasure {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    (x₀ : V) (n : ℕ) : Measure (cayleyBallFinset hΓ.isTree x₀ n → ℤ) :=
  (ballBoundaryLawPMF hk hΓ hlam hBL hnorm_bl hnorm x₀ n).toMeasure

theorem ballBoundaryLawMeasure_def {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    (x₀ : V) (n : ℕ) :
    ballBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀ n =
      (ballBoundaryLawPMF hk hΓ hlam hBL hnorm_bl hnorm x₀ n).toMeasure := rfl

private lemma map_ballBoundaryLawMeasure_of_subball {V : Type*} [DecidableEq V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    (x₀ x₁ : V) (n N : ℕ) (hx₀ : x₀ ∈ cayleyBallFinset hΓ.isTree x₁ N)
    (hsub : cayleyBallFinset hΓ.isTree x₀ n ⊆ cayleyBallFinset hΓ.isTree x₁ N) :
    (ballBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₁ N).map
      (fun η (v : cayleyBallFinset hΓ.isTree x₀ n) ↦ η ⟨v.1, hsub v.2⟩) =
      ballBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀ n := by
  classical
  ext S _
  rw [Measure.map_apply Measurable.of_discrete .of_discrete]
  have hx₀_n : x₀ ∈ cayleyBallFinset hΓ.isTree x₀ n := by
    rw [mem_cayleyBallFinset_iff, dist_self]; exact Nat.zero_le n
  obtain ⟨C, hC_pos, _, htsum_eq⟩ :=
    boundaryLawWeight_peel_ancestorClosed hΓ.isTree hk hΓ.2 hlam hBL hnorm x₀ hx₀_n hsub
      (cayleyBallFinset_ancestorClosed hΓ.isTree x₀ x₀ n hx₀_n)
      (cayleyBallFinset_ancestorClosed hΓ.isTree x₀ x₁ N hx₀)
  have hsp_n := summable_and_pos_boundaryLawWeight_ball hk hΓ hlam hBL hnorm_bl hnorm x₀ n
  have hsp_N := summable_and_pos_boundaryLawWeight_ball hk hΓ hlam hBL hnorm_bl hnorm x₁ N
  let Zn := ∑' η, boundaryLawWeight Γ lam l (cayleyBallFinset hΓ.isTree x₀ n) η
  let ZN := ∑' η, boundaryLawWeight Γ lam l (cayleyBallFinset hΓ.isTree x₁ N) η
  have hZ_rel : ZN = C * Zn := by
    simpa [Zn, ZN] using htsum_eq (fun _ ↦ True) hsp_n.1
  let res : (cayleyBallFinset hΓ.isTree x₁ N → ℤ) → (cayleyBallFinset hΓ.isTree x₀ n → ℤ) :=
    fun η v ↦ η ⟨v.1, hsub v.2⟩
  let w1 : (cayleyBallFinset hΓ.isTree x₁ N → ℤ) → ℝ := fun η ↦
    if res η ∈ S then boundaryLawWeight Γ lam l (cayleyBallFinset hΓ.isTree x₁ N) η else 0
  let w0 : (cayleyBallFinset hΓ.isTree x₀ n → ℤ) → ℝ := fun η' ↦
    if η' ∈ S then boundaryLawWeight Γ lam l (cayleyBallFinset hΓ.isTree x₀ n) η' else 0
  have hw1_nn : ∀ η, 0 ≤ w1 η := fun η ↦ by
    dsimp [w1]; split_ifs
    · exact boundaryLawWeight_nonneg Γ hlam hBL.1 _ η
    · exact le_rfl
  have hw0_nn : ∀ η', 0 ≤ w0 η' := fun η' ↦ by
    dsimp [w0]; split_ifs
    · exact boundaryLawWeight_nonneg Γ hlam hBL.1 _ η'
    · exact le_rfl
  have hsum1 : Summable (fun η ↦ w1 η / ZN) :=
    (hsp_N.1.of_nonneg_of_le hw1_nn fun η ↦ by
      dsimp [w1]; split_ifs
      · exact le_rfl
      · exact boundaryLawWeight_nonneg Γ hlam hBL.1 _ η).div_const ZN
  have hsum0 : Summable (fun η' ↦ w0 η' / Zn) :=
    (hsp_n.1.of_nonneg_of_le hw0_nn fun η' ↦ by
      dsimp [w0]; split_ifs
      · exact le_rfl
      · exact boundaryLawWeight_nonneg Γ hlam hBL.1 _ η').div_const Zn
  rw [ballBoundaryLawMeasure_def, ballBoundaryLawMeasure_def,
    ← Measure.tsum_indicator_apply_singleton _ _ .of_discrete,
    ← Measure.tsum_indicator_apply_singleton _ _ .of_discrete]
  simp only [Set.indicator_apply, Set.mem_preimage, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton _), ballBoundaryLawPMF_apply]
  have hite1 : ∀ η, (if res η ∈ S then
        ENNReal.ofReal (boundaryLawWeight Γ lam l (cayleyBallFinset hΓ.isTree x₁ N) η / ZN)
      else 0) = ENNReal.ofReal (w1 η / ZN) := fun η ↦ by
    dsimp [w1]; split_ifs <;> simp
  have hite0 : ∀ η', (if η' ∈ S then
        ENNReal.ofReal (boundaryLawWeight Γ lam l (cayleyBallFinset hΓ.isTree x₀ n) η' / Zn)
      else 0) = ENNReal.ofReal (w0 η' / Zn) := fun η' ↦ by
    dsimp [w0]; split_ifs <;> simp
  rw [tsum_congr hite1, tsum_congr hite0]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun η ↦ div_nonneg (hw1_nn η) hsp_N.2.le) hsum1,
    ← ENNReal.ofReal_tsum_of_nonneg (fun η' ↦ div_nonneg (hw0_nn η') hsp_n.2.le) hsum0,
    tsum_div_const, tsum_div_const, htsum_eq (fun η' ↦ η' ∈ S) hsp_n.1]
  dsimp only [w0, ZN, Zn] at hZ_rel ⊢
  rw [hZ_rel, mul_div_mul_left _ _ hC_pos.ne']

theorem map_ballBoundaryLawMeasure_of_le {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    (x₀ : V) {n m : ℕ} (hnm : n ≤ m) :
    (ballBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀ m).map
      (fun η (v : cayleyBallFinset hΓ.isTree x₀ n) ↦
        η ⟨v.1, cayleyBallFinset_mono hΓ.isTree x₀ hnm v.2⟩) =
      ballBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀ n :=
  map_ballBoundaryLawMeasure_of_subball hk hΓ hlam hBL hnorm_bl hnorm x₀ x₀ n m
    (by rw [mem_cayleyBallFinset_iff, dist_self]; exact Nat.zero_le m)
    (cayleyBallFinset_mono hΓ.isTree x₀ hnm)

/-- Finite-marginal measure on `J → ℤ` induced by `ballBoundaryLawMeasure` on a containing ball. -/
noncomputable def finsetBoundaryLawMeasure {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    (x₀ : V) (J : Finset V) : Measure (J → ℤ) :=
  (ballBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀ (J.sup (Γ.dist x₀))).map
    (fun η (v : J) ↦ η ⟨v.1,
      (mem_cayleyBallFinset_iff hΓ.isTree x₀ v.1 _).mpr (Finset.le_sup v.2)⟩)

theorem finsetBoundaryLawMeasure_def {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    (x₀ : V) (J : Finset V) :
    finsetBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀ J =
      (ballBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀ (J.sup (Γ.dist x₀))).map
        (fun η (v : J) ↦ η ⟨v.1,
          (mem_cayleyBallFinset_iff hΓ.isTree x₀ v.1 _).mpr (Finset.le_sup v.2)⟩) := rfl

instance instIsProbabilityMeasureFinsetBoundaryLawMeasure {V : Type*} [DecidableEq V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    (x₀ : V) (J : Finset V) :
    IsProbabilityMeasure (finsetBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀ J) where
  measure_univ := by
    rw [finsetBoundaryLawMeasure_def, ballBoundaryLawMeasure_def,
      Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ, measure_univ]

theorem isProjectiveMeasureFamily_finsetBoundaryLawMeasure {V : Type*} [DecidableEq V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    (x₀ : V) :
    IsProjectiveMeasureFamily (α := fun _ : V ↦ ℤ)
      (finsetBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀) := by
  intro J I hIJ
  have hle : I.sup (Γ.dist x₀) ≤ J.sup (Γ.dist x₀) := Finset.sup_mono hIJ
  rw [finsetBoundaryLawMeasure_def, finsetBoundaryLawMeasure_def,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    ← map_ballBoundaryLawMeasure_of_le hk hΓ hlam hBL hnorm_bl hnorm x₀ hle,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  rfl

/-- Rooted infinite-volume Gibbs measure on `V → ℤ` obtained via Kolmogorov's projective extension
theorem from the ball boundary-law marginals centered at `x₀ : V`. -/
noncomputable def rootedBoundaryLawGibbsMeasure {V : Type*} [DecidableEq V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    (x₀ : V) : Measure (V → ℤ) :=
  MeasureTheory.projectiveLimitExtension (α := fun _ : V ↦ ℤ)
    (finsetBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀)
    (isProjectiveMeasureFamily_finsetBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀)

theorem rootedBoundaryLawGibbsMeasure_def {V : Type*} [DecidableEq V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    (x₀ : V) :
    rootedBoundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀ =
      MeasureTheory.projectiveLimitExtension (α := fun _ : V ↦ ℤ)
        (finsetBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀)
        (isProjectiveMeasureFamily_finsetBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀) :=
  rfl

instance instIsProbabilityMeasureRootedBoundaryLawGibbsMeasure {V : Type*} [DecidableEq V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    (x₀ : V) :
    IsProbabilityMeasure (rootedBoundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀) :=
  MeasureTheory.instIsProbabilityMeasureProjectiveLimit (α := fun _ : V ↦ ℤ)
    (finsetBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀)
    (isProjectiveMeasureFamily_finsetBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀)

theorem isProjectiveLimit_rootedBoundaryLawGibbsMeasure {V : Type*} [DecidableEq V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    (x₀ : V) :
    IsProjectiveLimit (rootedBoundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀)
      (finsetBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀) :=
  MeasureTheory.isProjectiveLimit_projectiveLimit_extension (α := fun _ : V ↦ ℤ)
    (finsetBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀)
    (isProjectiveMeasureFamily_finsetBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀)

/-- Finite-dimensional marginals of `finsetBoundaryLawMeasure` do not depend on the choice of
root `x₀` vs `x₁`. -/
theorem finsetBoundaryLawMeasure_eq_of_root {V : Type*} [DecidableEq V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    (x₀ x₁ : V) (J : Finset V) :
    finsetBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀ J =
      finsetBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₁ J := by
  let n₀ := J.sup (Γ.dist x₀)
  let n₁ := J.sup (Γ.dist x₁)
  let N := n₀ + n₁ + Γ.dist x₁ x₀
  have hx₀_N : x₀ ∈ cayleyBallFinset hΓ.isTree x₁ N := by
    rw [mem_cayleyBallFinset_iff]
    omega
  have hsub0 : cayleyBallFinset hΓ.isTree x₀ n₀ ⊆ cayleyBallFinset hΓ.isTree x₁ N := by
    intro u hu
    rw [mem_cayleyBallFinset_iff] at hu ⊢
    have htri : Γ.dist x₁ u ≤ Γ.dist x₁ x₀ + Γ.dist x₀ u := by
      calc Γ.dist x₁ u ≤
            ((hΓ.isTree.uniquePath x₁ x₀).append (hΓ.isTree.uniquePath x₀ u)).length :=
            SimpleGraph.dist_le _
        _ = Γ.dist x₁ x₀ + Γ.dist x₀ u := by
            rw [Walk.length_append, hΓ.isTree.uniquePath_length_eq_dist,
              hΓ.isTree.uniquePath_length_eq_dist]
    omega
  have hmap0 := map_ballBoundaryLawMeasure_of_subball hk hΓ hlam hBL hnorm_bl hnorm x₀ x₁ n₀ N
    hx₀_N hsub0
  have hmap1 := map_ballBoundaryLawMeasure_of_le hk hΓ hlam hBL hnorm_bl hnorm x₁
    (by omega : n₁ ≤ N)
  rw [finsetBoundaryLawMeasure_def, finsetBoundaryLawMeasure_def, ← hmap0, ← hmap1,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  rfl

/-- Root-independence of the projective limit measure: `rootedBoundaryLawGibbsMeasure` is the
same probability measure on `V → ℤ` for any two roots `x₀, x₁ : V`. -/
theorem rootedBoundaryLawGibbsMeasure_eq_of_root {V : Type*} [DecidableEq V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    (x₀ x₁ : V) :
    rootedBoundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀ =
      rootedBoundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl hnorm x₁ := by
  have hfin : finsetBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀ =
      finsetBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₁ := by
    funext J
    exact finsetBoundaryLawMeasure_eq_of_root hk hΓ hlam hBL hnorm_bl hnorm x₀ x₁ J
  rw [rootedBoundaryLawGibbsMeasure_def]
  refine MeasureTheory.projectiveLimit_eq_of_isProjectiveLimit (α := fun _ : V ↦ ℤ) _ ?_
  rw [← hfin]
  exact isProjectiveLimit_rootedBoundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀

/-- Root-independent infinite-volume Gibbs measure $\mu_l$ on `V → ℤ` associated to a
normalisable normalized boundary law $l$ on a Cayley tree $\Gamma^k$ (`Remark 2(a)`). -/
noncomputable def boundaryLawGibbsMeasure {V : Type*} [DecidableEq V] [Nonempty V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l) :
    Measure (V → ℤ) :=
  rootedBoundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl hnorm (Classical.arbitrary V)

theorem boundaryLawGibbsMeasure_def {V : Type*} [DecidableEq V] [Nonempty V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l) :
    boundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl hnorm =
      rootedBoundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl hnorm (Classical.arbitrary V) := rfl

instance instIsProbabilityMeasureBoundaryLawGibbsMeasure {V : Type*} [DecidableEq V]
    [Nonempty V] {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k)
    (hΓ : IsCayleyTree k Γ) {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l) :
    IsProbabilityMeasure (boundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl hnorm) :=
  instIsProbabilityMeasureRootedBoundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl hnorm
    (Classical.arbitrary V)

theorem boundaryLawGibbsMeasure_eq_rooted {V : Type*} [DecidableEq V] [Nonempty V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    (x₀ : V) :
    boundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl hnorm =
      rootedBoundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀ :=
  rootedBoundaryLawGibbsMeasure_eq_of_root hk hΓ hlam hBL hnorm_bl hnorm (Classical.arbitrary V) x₀

theorem isProjectiveLimit_boundaryLawGibbsMeasure {V : Type*} [DecidableEq V] [Nonempty V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    (x₀ : V) :
    IsProjectiveLimit (boundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl hnorm)
      (finsetBoundaryLawMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀) := by
  rw [boundaryLawGibbsMeasure_eq_rooted hk hΓ hlam hBL hnorm_bl hnorm x₀]
  exact isProjectiveLimit_rootedBoundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl hnorm x₀

/-- Congruence of `boundaryLawGibbsMeasure` under edge-wise equality of boundary laws. -/
theorem boundaryLawGibbsMeasure_congr {V : Type*} [DecidableEq V] [Nonempty V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l₁ l₂ : V → V → ℤ → ℝ}
    (hBL₁ : IsBoundaryLaw Γ lam l₁) (hnorm_bl₁ : IsNormalisableBoundaryLaw Γ lam l₁)
    (hnorm₁ : IsNormalizedBoundaryLaw Γ l₁)
    (hBL₂ : IsBoundaryLaw Γ lam l₂) (hnorm_bl₂ : IsNormalisableBoundaryLaw Γ lam l₂)
    (hnorm₂ : IsNormalizedBoundaryLaw Γ l₂)
    (heq : ∀ x y : V, Γ.Adj x y → ∀ i : ℤ, l₁ x y i = l₂ x y i) :
    boundaryLawGibbsMeasure hk hΓ hlam hBL₁ hnorm_bl₁ hnorm₁ =
      boundaryLawGibbsMeasure hk hΓ hlam hBL₂ hnorm_bl₂ hnorm₂ := by
  let x₀ := Classical.arbitrary V
  have hw_eq : ∀ (Λ : Finset V) (η : Λ → ℤ),
      boundaryLawWeight Γ lam l₁ Λ η = boundaryLawWeight Γ lam l₂ Λ η := by
    intro Λ η
    rw [boundaryLawWeight_def, boundaryLawWeight_def]
    congr 1
    refine Finset.prod_congr rfl fun u _ ↦ Finset.prod_congr rfl fun w hw ↦ ?_
    have hwu : Γ.Adj w u.1 := ((mem_neighborFinset Γ u.1 w).mp (Finset.mem_filter.mp hw).1).symm
    rw [boundaryEdgeFactor_def, boundaryEdgeFactor_def]
    exact tsum_congr fun j ↦ by rw [heq w u.1 hwu j]
  have hpmf_eq : ∀ n : ℕ,
      ballBoundaryLawPMF hk hΓ hlam hBL₁ hnorm_bl₁ hnorm₁ x₀ n =
        ballBoundaryLawPMF hk hΓ hlam hBL₂ hnorm_bl₂ hnorm₂ x₀ n := fun n ↦ by
    ext η
    rw [ballBoundaryLawPMF_apply, ballBoundaryLawPMF_apply]
    simp_rw [hw_eq]
  have hmeas_eq : ∀ n : ℕ,
      ballBoundaryLawMeasure hk hΓ hlam hBL₁ hnorm_bl₁ hnorm₁ x₀ n =
        ballBoundaryLawMeasure hk hΓ hlam hBL₂ hnorm_bl₂ hnorm₂ x₀ n := fun n ↦ by
    rw [ballBoundaryLawMeasure_def, ballBoundaryLawMeasure_def, hpmf_eq]
  have hfin_eq : finsetBoundaryLawMeasure hk hΓ hlam hBL₁ hnorm_bl₁ hnorm₁ x₀ =
      finsetBoundaryLawMeasure hk hΓ hlam hBL₂ hnorm_bl₂ hnorm₂ x₀ := by
    funext J
    rw [finsetBoundaryLawMeasure_def, finsetBoundaryLawMeasure_def, hmeas_eq]
  rw [boundaryLawGibbsMeasure_def, boundaryLawGibbsMeasure_def,
    rootedBoundaryLawGibbsMeasure_def]
  refine MeasureTheory.projectiveLimit_eq_of_isProjectiveLimit (α := fun _ : V ↦ ℤ) _ ?_
  rw [← hfin_eq]
  exact isProjectiveLimit_rootedBoundaryLawGibbsMeasure hk hΓ hlam hBL₁ hnorm_bl₁ hnorm₁ x₀

end BoundaryLawGibbs

end Papers.arxiv_2205_02025
