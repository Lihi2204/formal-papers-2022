module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bat-Od Battseren, "Quasi-Hermitian pair and
   co-amenability", arXiv:2211.06572, https://arxiv.org/abs/2211.06572. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06572.CosetCStarAlgebras
public import Papers.arxiv_2211_06572.PseudoFunction

import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.GroupTheory.Perm.Fin

/-!
# Characterization of Quasi-Hermitian Pairs

This module establishes the canonical isometric $*$-isomorphism between $PF^*_2(G:H)$ and the
reduced coset $C^*$-algebra $C^*_{\lambda_{G/H}}(G)$, proves the six-way characterization of
quasi-Hermitian pairs $(G, H)$, identifies $PF^*_1(G:H) \cong \ell^1(G:H) \cong PF^*_1(G/H : 1)$
for normal subgroups $H \trianglelefteq G$, and exhibits a nilpotent witness in $\mathbb{C}[S_3]$
showing that self-adjointness is necessary in the spectral-radius identity for $PF^*_p(G:H)$.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence

* Section 2.3 (`Quasi-Hermitian_pair.tex`, line 185): identification
  $PF^*_2(G:H) \cong C^*_{\lambda_{G/H}}(G)$.
* Section 3.1 (`Quasi-Hermitian_pair.tex`, lines 221–280): normal-subgroup reduction for
  `PF^*_1(G:H)` and the characterization theorem for quasi-Hermitian pairs.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2211_06572

open DiscreteConvolution

/-! ## Canonical Identification `PF^*_2(G:H) ≃⋆ₐ[ℂ] C^*_{λ_{G/H}}(G)` -/

section PFTwoEquiv

variable {G : Type*} [Group G]

/-- Membership of `2` in `[1, 2]`. -/
theorem two_mem_pfIcc : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := ⟨one_le_two, le_rfl⟩

private theorem pfTwoToBddOp_mem_closure (H : Subgroup G)
    (T : PseudoFunctionAlgebra G H 2 two_mem_pfIcc) :
    pfTwoToBddOp H two_mem_pfIcc T ∈ (lambdaTwoQuotStar G H).range.topologicalClosure := by
  let S : Set (L2Coset G H →L[ℂ] L2Coset G H) := (lambdaTwoQuotStar G H).range.topologicalClosure
  have hclosed : IsClosed (pfTwoToBddOp H two_mem_pfIcc ⁻¹' S) :=
    (StarSubalgebra.isClosed_topologicalClosure _).preimage
      (continuous_pfTwoToBddOp H two_mem_pfIcc)
  have hsub : Set.range (toPF H 2 two_mem_pfIcc) ⊆ pfTwoToBddOp H two_mem_pfIcc ⁻¹' S := by
    rintro _ ⟨a, rfl⟩
    change pfTwoToBddOp H two_mem_pfIcc (toPF H 2 two_mem_pfIcc a) ∈
      (lambdaTwoQuotStar G H).range.topologicalClosure
    rw [pfTwoToBddOp_toPF]
    exact StarSubalgebra.le_topologicalClosure _ ⟨a, rfl⟩
  exact hclosed.closure_subset_iff.mpr hsub
    (by rw [(denseRange_toPF H 2 two_mem_pfIcc).closure_eq]; trivial)

private def pfTwoToReducedHom (H : Subgroup G) :
    PseudoFunctionAlgebra G H 2 two_mem_pfIcc →⋆ₐ[ℂ] ReducedCosetCStarAlgebra G H where
  toFun T := ⟨pfTwoToBddOp H two_mem_pfIcc T, pfTwoToBddOp_mem_closure H T⟩
  map_one' := Subtype.ext (map_one (pfTwoToBddOp H two_mem_pfIcc))
  map_mul' T₁ T₂ := Subtype.ext (map_mul (pfTwoToBddOp H two_mem_pfIcc) T₁ T₂)
  map_zero' := Subtype.ext (map_zero (pfTwoToBddOp H two_mem_pfIcc))
  map_add' T₁ T₂ := Subtype.ext (map_add (pfTwoToBddOp H two_mem_pfIcc) T₁ T₂)
  commutes' c := Subtype.ext ((pfTwoToBddOp H two_mem_pfIcc).commutes c)
  map_star' T := Subtype.ext (map_star (pfTwoToBddOp H two_mem_pfIcc) T)

private theorem pfTwoToReducedHom_toPF (H : Subgroup G) (a : CosetL1Algebra G H) :
    pfTwoToReducedHom H (toPF H 2 two_mem_pfIcc a) = cosetL1ToReduced H a := by
  apply ReducedCosetCStarAlgebra.ext
  change pfTwoToBddOp H two_mem_pfIcc (toPF H 2 two_mem_pfIcc a) =
    ReducedCosetCStarAlgebra.subtype H (cosetL1ToReduced H a)
  rw [pfTwoToBddOp_toPF, subtype_cosetL1ToReduced]

private theorem norm_pfTwoToReducedHom (H : Subgroup G)
    (T : PseudoFunctionAlgebra G H 2 two_mem_pfIcc) :
    ‖pfTwoToReducedHom H T‖ = ‖T‖ := by
  rw [← ReducedCosetCStarAlgebra.norm_subtype]
  exact norm_pfTwoToBddOp H two_mem_pfIcc T

private theorem surjective_pfTwoToReducedHom (H : Subgroup G) :
    Function.Surjective (pfTwoToReducedHom H) := by
  have hiso : Isometry (pfTwoToReducedHom H) :=
    AddMonoidHomClass.isometry_of_norm (pfTwoToReducedHom H) (norm_pfTwoToReducedHom H)
  have hclosed : IsClosed (Set.range (pfTwoToReducedHom H)) :=
    hiso.isUniformInducing.isComplete_range.isClosed
  have hdense : DenseRange (pfTwoToReducedHom H) := by
    refine (denseRange_cosetL1ToReduced H).mono ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨toPF H 2 two_mem_pfIcc a, pfTwoToReducedHom_toPF H a⟩
  rw [← Set.range_eq_univ, ← hclosed.closure_eq, hdense.closure_eq]

/-- Canonical isometric unital $*$-isomorphism between $PF^*_2(G:H)$ and the reduced coset
$C^*$-algebra $C^*_{\lambda_{G/H}}(G)$. -/
def pfTwoEquivReducedCosetCStar (H : Subgroup G) :
    PseudoFunctionAlgebra G H 2 two_mem_pfIcc ≃⋆ₐ[ℂ] ReducedCosetCStarAlgebra G H :=
  StarAlgEquiv.ofBijective (pfTwoToReducedHom H)
    ⟨fun _ _ h ↦ (isometry_pfTwoToBddOp H two_mem_pfIcc).injective (congrArg Subtype.val h),
     surjective_pfTwoToReducedHom H⟩

/-- Action of `pfTwoEquivReducedCosetCStar` on `toPF`. -/
@[simp] theorem pfTwoEquivReducedCosetCStar_toPF (H : Subgroup G) (a : CosetL1Algebra G H) :
    pfTwoEquivReducedCosetCStar H (toPF H 2 two_mem_pfIcc a) = cosetL1ToReduced H a :=
  pfTwoToReducedHom_toPF H a

/-- Action of `pfTwoEquivReducedCosetCStar` on `groupAlgebraToPF`. -/
theorem pfTwoEquivReducedCosetCStar_groupAlgebraToPF (H : Subgroup G)
    (f : CStarAlgebra.GroupAlgebra G) :
    pfTwoEquivReducedCosetCStar H (groupAlgebraToPF H 2 two_mem_pfIcc f) =
      cosetL1ToReduced H (groupAlgebraToCosetL1 G H f) := by
  rw [groupAlgebraToPF_apply, pfTwoEquivReducedCosetCStar_toPF]

/-- `ReducedCosetCStarAlgebra.subtype` after `pfTwoEquivReducedCosetCStar` recovers
`pfTwoToBddOp`. -/
@[simp] theorem subtype_pfTwoEquivReducedCosetCStar (H : Subgroup G)
    (T : PseudoFunctionAlgebra G H 2 two_mem_pfIcc) :
    ReducedCosetCStarAlgebra.subtype H (pfTwoEquivReducedCosetCStar H T) =
      pfTwoToBddOp H two_mem_pfIcc T := by rfl

/-- `pfTwoEquivReducedCosetCStar` is an isometry. -/
theorem norm_pfTwoEquivReducedCosetCStar (H : Subgroup G)
    (T : PseudoFunctionAlgebra G H 2 two_mem_pfIcc) :
    ‖pfTwoEquivReducedCosetCStar H T‖ = ‖T‖ :=
  norm_pfTwoToReducedHom H T

/-- Canonical dense injective norm-decreasing $*$-homomorphism
$PF^*_p(G:H) \to C^*_{\lambda_{G/H}}(G)$ for $p \in [1, 2]$. -/
def pfToReduced (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2) :
    PseudoFunctionAlgebra G H p hp →⋆ₐ[ℂ] ReducedCosetCStarAlgebra G H :=
  (pfTwoEquivReducedCosetCStar H).toStarAlgHom.comp (pfMap H hp two_mem_pfIcc hp.2)

/-- Action of `pfToReduced` on `toPF`. -/
@[simp] theorem pfToReduced_toPF (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2)
    (a : CosetL1Algebra G H) :
    pfToReduced H p hp (toPF H p hp a) = cosetL1ToReduced H a := by
  simp [pfToReduced]

/-- Action of `pfToReduced` on `groupAlgebraToPF`. -/
theorem pfToReduced_groupAlgebraToPF (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2)
    (f : CStarAlgebra.GroupAlgebra G) :
    pfToReduced H p hp (groupAlgebraToPF H p hp f) =
      cosetL1ToReduced H (groupAlgebraToCosetL1 G H f) := by
  rw [groupAlgebraToPF_apply, pfToReduced_toPF]

/-- Continuity of `pfToReduced`. -/
theorem continuous_pfToReduced (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2) :
    Continuous (pfToReduced H p hp) := by
  have hcont2 : Continuous (pfTwoEquivReducedCosetCStar H) :=
    (AddMonoidHomClass.isometry_of_norm (pfTwoEquivReducedCosetCStar H)
      (norm_pfTwoEquivReducedCosetCStar H)).continuous
  exact hcont2.comp (continuous_pfMap H hp two_mem_pfIcc hp.2)

/-- `pfToReduced` is norm-decreasing. -/
theorem norm_pfToReduced_le (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2)
    (T : PseudoFunctionAlgebra G H p hp) :
    ‖pfToReduced H p hp T‖ ≤ ‖T‖ := by
  change ‖pfTwoEquivReducedCosetCStar H (pfMap H hp two_mem_pfIcc hp.2 T)‖ ≤ ‖T‖
  rw [norm_pfTwoEquivReducedCosetCStar]
  exact norm_pfMap_le H hp two_mem_pfIcc hp.2 T

/-- `pfToReduced` is injective. -/
theorem pfToReduced_injective (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2) :
    Function.Injective (pfToReduced H p hp) :=
  (pfTwoEquivReducedCosetCStar H).injective.comp (pfMap_injective H hp two_mem_pfIcc hp.2)

/-- `pfToReduced` has dense range. -/
theorem denseRange_pfToReduced (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2) :
    DenseRange (pfToReduced H p hp) := by
  refine (denseRange_cosetL1ToReduced H).mono ?_
  rintro _ ⟨a, rfl⟩
  exact ⟨toPF H p hp a, pfToReduced_toPF H p hp a⟩

/-- `(PF^*_p(G:H), C^*_{\lambda_{G/H}}(G))` is a nested pair of Banach $*$-algebras. -/
theorem isNestedPair_pfToReduced (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2) :
    IsNestedPair (pfToReduced H p hp) :=
  ⟨continuous_pfToReduced H p hp, pfToReduced_injective H p hp, denseRange_pfToReduced H p hp⟩

/-- `pfMap` sends `groupAlgebraToPF H p₁` to `groupAlgebraToPF H p₂`. -/
theorem pfMap_groupAlgebraToPF (H : Subgroup G) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc (1 : ℝ) 2)
    (hp₂ : p₂ ∈ Set.Icc (1 : ℝ) 2) (h₁₂ : p₁ ≤ p₂) (f : CStarAlgebra.GroupAlgebra G) :
    pfMap H hp₁ hp₂ h₁₂ (groupAlgebraToPF H p₁ hp₁ f) = groupAlgebraToPF H p₂ hp₂ f := by
  rw [groupAlgebraToPF_apply, groupAlgebraToPF_apply, pfMap_toPF]

end PFTwoEquiv

/-! ## Characterization of Quasi-Hermitian Pairs -/

section Characterization

variable {G : Type*} [Group G]

private lemma spectralRadius_algEquiv {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (e : A ≃ₐ[ℂ] B) (x : A) : spectralRadius ℂ (e x) = spectralRadius ℂ x := by
  simp only [spectralRadius, quasispectrum_eq_spectrum_union_zero, AlgEquiv.spectrum_eq]

private lemma spectralRadius_map_le {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (x : A) : spectralRadius ℂ (φ x) ≤ spectralRadius ℂ x := by
  rw [spectralRadius, spectralRadius]
  refine iSup₂_le fun z hz ↦ ?_
  rcases (quasispectrum_eq_spectrum_union_zero ℂ (φ x) ▸ hz) with hz | rfl
  · exact le_iSup₂_of_le z
      (spectrum_subset_quasispectrum ℂ x (AlgHom.spectrum_apply_subset φ x hz)) le_rfl
  · simp

private lemma spectrum_groupAlgebraToPF_antitone (H : Subgroup G) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Set.Icc (1 : ℝ) 2) (hp₂ : p₂ ∈ Set.Icc (1 : ℝ) 2) (h₁₂ : p₁ ≤ p₂)
    (f : CStarAlgebra.GroupAlgebra G) :
    spectrum ℂ (groupAlgebraToPF H p₂ hp₂ f) ⊆ spectrum ℂ (groupAlgebraToPF H p₁ hp₁ f) := by
  rw [← pfMap_groupAlgebraToPF H hp₁ hp₂ h₁₂ f]
  exact AlgHom.spectrum_apply_subset (pfMap H hp₁ hp₂ h₁₂).toAlgHom _

private lemma spectralRadius_groupAlgebraToPF_antitone (H : Subgroup G) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Set.Icc (1 : ℝ) 2) (hp₂ : p₂ ∈ Set.Icc (1 : ℝ) 2) (h₁₂ : p₁ ≤ p₂)
    (f : CStarAlgebra.GroupAlgebra G) :
    spectralRadius ℂ (groupAlgebraToPF H p₂ hp₂ f) ≤
      spectralRadius ℂ (groupAlgebraToPF H p₁ hp₁ f) := by
  rw [← pfMap_groupAlgebraToPF H hp₁ hp₂ h₁₂ f]
  exact spectralRadius_map_le (pfMap H hp₁ hp₂ h₁₂).toAlgHom _

private lemma spectrum_groupAlgebraToPF_two (H : Subgroup G) (f : CStarAlgebra.GroupAlgebra G) :
    spectrum ℂ (groupAlgebraToPF H 2 two_mem_pfIcc f) =
      spectrum ℂ (cosetL1ToReduced H (groupAlgebraToCosetL1 G H f)) := by
  rw [← pfTwoEquivReducedCosetCStar_groupAlgebraToPF H f]
  exact (AlgEquiv.spectrum_eq (pfTwoEquivReducedCosetCStar H).toAlgEquiv _).symm

private lemma spectralRadius_groupAlgebraToPF_two_of_isSelfAdjoint (H : Subgroup G)
    {f : CStarAlgebra.GroupAlgebra G} (hf : IsSelfAdjoint f) :
    spectralRadius ℂ (groupAlgebraToPF H 2 two_mem_pfIcc f) =
      ENNReal.ofReal ‖lambdaTwoQuotStar G H (groupAlgebraToCosetL1 G H f)‖ := by
  have hsa : IsSelfAdjoint (groupAlgebraToPF H 2 two_mem_pfIcc f) :=
    hf.map (groupAlgebraToPF H 2 two_mem_pfIcc)
  rw [hsa.spectralRadius_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
    groupAlgebraToPF_apply, norm_toPF, pfStarNorm_two_eq]

private lemma norm_lambdaLpQuot_congr {H : Subgroup G} {r₁ r₂ : ℝ≥0∞}
    [h₁ : Fact (1 ≤ r₁)] [h₂ : Fact (1 ≤ r₂)] (h : r₁ = r₂) (a : CosetL1Algebra G H) :
    ‖lambdaLpQuot G H r₁ a‖ = ‖lambdaLpQuot G H r₂ a‖ := by
  subst h; cases Subsingleton.elim h₁ h₂; rfl

private lemma support_groupAlgebra_mul_subset [DecidableEq G]
    (a b : CStarAlgebra.GroupAlgebra G) :
    (a * b).support ⊆ a.support * b.support :=
  MonoidAlgebra.support_coeff_mul_subset a b

private lemma card_support_groupAlgebra_pow_le (f : CStarAlgebra.GroupAlgebra G) (n : ℕ) :
    (f ^ n).support.card ≤ (max 1 f.support.card) ^ n := by
  classical
  induction n with
  | zero =>
      rw [pow_zero, pow_zero]
      change ((1 : MonoidAlgebra ℂ G).coeff).support.card ≤ 1
      exact (Finset.card_le_card MonoidAlgebra.support_coeff_one_subset).trans_eq
        (Finset.card_singleton 1)
  | succ k ih =>
      rw [pow_succ, pow_succ]
      calc (f ^ k * f).support.card
          ≤ ((f ^ k).support * f.support).card :=
            Finset.card_le_card (support_groupAlgebra_mul_subset (f ^ k) f)
        _ ≤ (f ^ k).support.card * f.support.card := Finset.card_mul_le
        _ ≤ (max 1 f.support.card) ^ k * max 1 f.support.card :=
            Nat.mul_le_mul ih (le_max_right _ _)

private lemma norm_lambdaLpHom_one_groupAlgebra_le (H : Subgroup G) [DecidableEq (G ⧸ H)]
    (h : CStarAlgebra.GroupAlgebra G) {M : ℝ} (hM : 0 ≤ M)
    (hpt : ∀ y : G,
      ‖lambdaLpHom G H 1 (groupAlgebraToL1 h) (lp.single 1 (y : G ⧸ H) 1)‖ ≤ M) :
    ‖lambdaLpHom G H 1 (groupAlgebraToL1 h)‖ ≤ M := by
  let L : LpCoset G H 1 →L[ℂ] LpCoset G H 1 := lambdaLpHom G H 1 (groupAlgebraToL1 h)
  refine ContinuousLinearMap.opNorm_le_bound L hM fun u ↦ ?_
  have hsum := lp.hasSum_single (by simp : (1 : ℝ≥0∞) ≠ ∞) u
  have husum : Summable fun q : G ⧸ H ↦ ‖u q‖ := by
    have h0 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
    simpa only [ENNReal.toReal_one, Real.rpow_one] using (memℓp_gen_iff h0).mp (lp.memℓp u)
  have hunorm : ‖u‖ = ∑' q : G ⧸ H, ‖u q‖ := by
    have h0 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
    rw [lp.norm_eq_tsum_rpow h0]
    simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
  refine le_of_tendsto ((L.continuous.norm.continuousAt.tendsto).comp hsum)
    (Filter.Eventually.of_forall fun s ↦ ?_)
  have hq_le : ∀ q : G ⧸ H, ‖L (lp.single 1 q (u q))‖ ≤ M * ‖u q‖ := fun q ↦ by
    refine QuotientGroup.induction_on q fun y ↦ ?_
    have hsmul : (lp.single 1 (y : G ⧸ H) (u (y : G ⧸ H)) : LpCoset G H 1) =
        u (y : G ⧸ H) • lp.single 1 (y : G ⧸ H) (1 : ℂ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, norm_smul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hpt y) (norm_nonneg _)
  calc ‖L (∑ q ∈ s, lp.single 1 q (u q))‖
      = ‖∑ q ∈ s, L (lp.single 1 q (u q))‖ := by rw [map_sum]
    _ ≤ ∑ q ∈ s, ‖L (lp.single 1 q (u q))‖ := norm_sum_le s _
    _ ≤ ∑ q ∈ s, M * ‖u q‖ := Finset.sum_le_sum fun q _ ↦ hq_le q
    _ ≤ ∑' q : G ⧸ H, M * ‖u q‖ :=
        (husum.mul_left M).sum_le_tsum s fun q _ ↦ mul_nonneg hM (norm_nonneg _)
    _ = M * ‖u‖ := by rw [tsum_mul_left, hunorm]

private lemma norm_lambdaLpHom_one_single_le_rpow_mul_pf (H : Subgroup G) (p : ℝ)
    (hp_ioo : p ∈ Set.Ioo (1 : ℝ) 2) (hp : p ∈ Set.Icc (1 : ℝ) 2) [DecidableEq (G ⧸ H)]
    (h : CStarAlgebra.GroupAlgebra G) (y : G) :
    ‖lambdaLpHom G H 1 (groupAlgebraToL1 h) (lp.single 1 (y : G ⧸ H) 1)‖ ≤
      (h.support.card : ℝ) ^ (1 - 1 / p) * ‖groupAlgebraToPF H p hp h‖ := by
  have : Fact (1 ≤ pfExp p) := ⟨one_le_pfExp hp⟩
  let v₁ : LpCoset G H 1 := lambdaLpHom G H 1 (groupAlgebraToL1 h) (lp.single 1 (y : G ⧸ H) 1)
  let vₚ : LpCoset G H (pfExp p) :=
    lambdaLpHom G H (pfExp p) (groupAlgebraToL1 h) (lp.single (pfExp p) (y : G ⧸ H) 1)
  have hv_eq : ∀ q : G ⧸ H, v₁ q = vₚ q := fun q ↦ QuotientGroup.induction_on q fun x ↦ by
    change (lambdaLpHom G H 1 (groupAlgebraToL1 h) (lp.single 1 (y : G ⧸ H) 1)) (x : G ⧸ H) =
      (lambdaLpHom G H (pfExp p) (groupAlgebraToL1 h)
        (lp.single (pfExp p) (y : G ⧸ H) 1)) (x : G ⧸ H)
    rw [lambdaLpHom_apply_single, lambdaLpHom_apply_single]
  let A : Finset (G ⧸ H) := h.support.image (fun g ↦ g • (y : G ⧸ H))
  have hv_supp : ∀ q : G ⧸ H, q ∉ A → v₁ q = 0 := fun q hq ↦ by
    refine QuotientGroup.induction_on q (fun x hxA ↦ ?_) hq
    change (lambdaLpHom G H 1 (groupAlgebraToL1 h) (lp.single 1 (y : G ⧸ H) 1)) (x : G ⧸ H) = 0
    rw [lambdaLpHom_apply_single]
    have hzero : ∀ k : H, (groupAlgebraToL1 h).ofConv (x * (k : G) * y⁻¹) = 0 := fun k ↦ by
      rw [ofConv_groupAlgebraToL1]
      by_contra hne
      have hmem : x * (k : G) * y⁻¹ ∈ h.support := Finsupp.mem_support_iff.mpr hne
      apply hxA
      refine Finset.mem_image.mpr ⟨x * (k : G) * y⁻¹, hmem, ?_⟩
      change (((x * (k : G) * y⁻¹) * y : G) : G ⧸ H) = (x : G ⧸ H)
      rw [mul_assoc, inv_mul_cancel, mul_one, QuotientGroup.eq]
      simp
    simp_rw [hzero, tsum_zero]
  have hv₁_norm : ‖v₁‖ = ∑ q ∈ A, ‖v₁ q‖ := by
    have h0 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
    rw [lp.norm_eq_tsum_rpow h0]
    simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
    exact tsum_eq_sum fun q hq ↦ by simp [hv_supp q hq]
  let q' : ℝ := Real.conjExponent p
  have hqp : q'.HolderConjugate p := (Real.HolderConjugate.conjExponent hp_ioo.1).symm
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := A) (f := fun _ ↦ (1 : ℝ))
    (g := fun q ↦ ‖v₁ q‖) hqp (fun _ _ ↦ zero_le_one) (fun _ _ ↦ norm_nonneg _)
  have hcard_le : (∑ q ∈ A, (1 : ℝ) ^ q') ^ (1 / q') ≤ (h.support.card : ℝ) ^ (1 - 1 / p) := by
    have hsum1 : ∑ _q ∈ A, (1 : ℝ) ^ q' = (A.card : ℝ) := by simp
    have hinv : 1 / q' = 1 - 1 / p := by
      simpa only [one_div] using hqp.symm.one_sub_inv.symm
    rw [hsum1, hinv]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr Finset.card_image_le)
      (sub_nonneg.mpr (div_le_self zero_le_one hp.1))
  have hp_nonneg : 0 ≤ p := zero_le_one.trans hp.1
  have hp_real : (pfExp p).toReal = p := ENNReal.toReal_ofReal hp_nonneg
  have hp0 : 0 < (pfExp p).toReal := by rw [hp_real]; exact zero_lt_one.trans hp_ioo.1
  have hsum_vp : Summable fun q : G ⧸ H ↦ ‖vₚ q‖ ^ p := by
    simpa only [hp_real] using (memℓp_gen_iff hp0).mp (lp.memℓp vₚ)
  have hvp_sum_le : (∑ q ∈ A, ‖v₁ q‖ ^ p) ^ (1 / p) ≤ ‖vₚ‖ := by
    have h1 : ∑ q ∈ A, ‖v₁ q‖ ^ p ≤ ∑' q : G ⧸ H, ‖vₚ q‖ ^ p := by
      simp_rw [hv_eq]
      exact hsum_vp.sum_le_tsum A fun q _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have h2 : (∑' q : G ⧸ H, ‖vₚ q‖ ^ p) ^ (1 / p) = ‖vₚ‖ := by
      rw [lp.norm_eq_tsum_rpow hp0, hp_real]
    exact (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) h1
      (one_div_nonneg.mpr hp_nonneg)).trans_eq h2
  have hvp_le : ‖vₚ‖ ≤ ‖groupAlgebraToPF H p hp h‖ := by
    have hδ : ‖(lp.single (pfExp p) (y : G ⧸ H) (1 : ℂ) : LpCoset G H (pfExp p))‖ = 1 := by
      simp [lp.norm_single (zero_lt_one.trans_le (one_le_pfExp hp))]
    calc ‖vₚ‖
        ≤ ‖lambdaLpHom G H (pfExp p) (groupAlgebraToL1 h)‖ *
            ‖(lp.single (pfExp p) (y : G ⧸ H) (1 : ℂ) : LpCoset G H (pfExp p))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖lambdaLpQuot G H (pfExp p) (groupAlgebraToCosetL1 G H h)‖ := by
          rw [hδ, mul_one, groupAlgebraToCosetL1_apply, lambdaLpQuot_cosetMap]
      _ ≤ pfStarNorm H p hp (groupAlgebraToCosetL1 G H h) := by
          have : Fact (1 ≤ pfConjExp p) := ⟨one_le_pfConjExp hp⟩
          rw [pfStarNorm_def]; exact le_max_left _ _
      _ = ‖groupAlgebraToPF H p hp h‖ := by
          rw [groupAlgebraToPF_apply, norm_toPF]
  calc ‖v₁‖ = ∑ q ∈ A, 1 * ‖v₁ q‖ := by simp only [one_mul, hv₁_norm]
    _ ≤ (∑ q ∈ A, (1 : ℝ) ^ q') ^ (1 / q') * (∑ q ∈ A, ‖v₁ q‖ ^ p) ^ (1 / p) := hholder
    _ ≤ (h.support.card : ℝ) ^ (1 - 1 / p) * ‖groupAlgebraToPF H p hp h‖ :=
        mul_le_mul hcard_le (hvp_sum_le.trans hvp_le)
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma norm_groupAlgebraToPF_one_pow_le (H : Subgroup G) {f : CStarAlgebra.GroupAlgebra G}
    (hf : IsSelfAdjoint f) (p : ℝ) (hp_ioo : p ∈ Set.Ioo (1 : ℝ) 2) (hp : p ∈ Set.Icc (1 : ℝ) 2)
    (n : ℕ) :
    ‖(groupAlgebraToPF H 1 one_mem_pfIcc f) ^ n‖ ≤
      ((max 1 f.support.card : ℕ) : ℝ) ^ ((n : ℝ) * (1 - 1 / p)) *
        ‖(groupAlgebraToPF H p hp f) ^ n‖ := by
  classical
  have : Fact (1 ≤ pfExp 1) := ⟨one_le_pfExp one_mem_pfIcc⟩
  have : Fact (1 ≤ pfConjExp 1) := ⟨one_le_pfConjExp one_mem_pfIcc⟩
  have hpow1 : (groupAlgebraToPF H 1 one_mem_pfIcc f) ^ n =
      groupAlgebraToPF H 1 one_mem_pfIcc (f ^ n) := (map_pow _ f n).symm
  have hpowp : (groupAlgebraToPF H p hp f) ^ n =
      groupAlgebraToPF H p hp (f ^ n) := (map_pow _ f n).symm
  have hfn_sa : IsSelfAdjoint (groupAlgebraToPF H 1 one_mem_pfIcc (f ^ n)) :=
    (hf.pow n).map _
  have hnorm1 : ‖groupAlgebraToPF H 1 one_mem_pfIcc (f ^ n)‖ =
      ‖lambdaLpHom G H 1 (groupAlgebraToL1 (f ^ n))‖ := by
    rw [norm_pf_eq_max, norm_pfToLambdaQ_eq_norm_pfToLambdaP_star, hfn_sa.star_eq, max_self,
      groupAlgebraToPF_apply, pfToLambdaP_toPF, norm_lambdaLpQuot_congr pfExp_one,
      groupAlgebraToCosetL1_apply, lambdaLpQuot_cosetMap]
  rw [hpow1, hpowp, hnorm1]
  set N : ℕ := max 1 f.support.card
  have h1p : 0 ≤ 1 - 1 / p := sub_nonneg.mpr (div_le_self zero_le_one hp.1)
  refine norm_lambdaLpHom_one_groupAlgebra_le H (f ^ n) (by positivity) fun y ↦ ?_
  have hcard : ((f ^ n).support.card : ℝ) ^ (1 - 1 / p) ≤
      (N : ℝ) ^ ((n : ℝ) * (1 - 1 / p)) := by
    have hle : ((f ^ n).support.card : ℝ) ≤ (N : ℝ) ^ n := by
      exact_mod_cast card_support_groupAlgebra_pow_le f n
    calc ((f ^ n).support.card : ℝ) ^ (1 - 1 / p)
        ≤ ((N : ℝ) ^ n) ^ (1 - 1 / p) := Real.rpow_le_rpow (Nat.cast_nonneg _) hle h1p
      _ = ((N : ℝ) ^ (n : ℝ)) ^ (1 - 1 / p) := by rw [Real.rpow_natCast]
      _ = (N : ℝ) ^ ((n : ℝ) * (1 - 1 / p)) :=
          (Real.rpow_mul (Nat.cast_nonneg _) _ _).symm
  exact (norm_lambdaLpHom_one_single_le_rpow_mul_pf H p hp_ioo hp (f ^ n) y).trans
    (mul_le_mul_of_nonneg_right hcard (norm_nonneg _))

private lemma spectralRadius_groupAlgebraToPF_one_le_of_isQuasiHermitianPair (H : Subgroup G)
    (hQH : IsQuasiHermitianPair G H) {f : CStarAlgebra.GroupAlgebra G} (hf : IsSelfAdjoint f) :
    spectralRadius ℂ (groupAlgebraToPF H 1 one_mem_pfIcc f) ≤
      ENNReal.ofReal ‖lambdaTwoQuotStar G H (groupAlgebraToCosetL1 G H f)‖ := by
  set N : ℕ := max 1 f.support.card
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hfixed : ∀ (p : ℝ) (hp_ioo : p ∈ Set.Ioo (1 : ℝ) 2),
      spectralRadius ℂ (groupAlgebraToPF H 1 one_mem_pfIcc f) ≤
        ENNReal.ofReal ((N : ℝ) ^ (1 - 1 / p)) *
          ENNReal.ofReal ‖lambdaTwoQuotStar G H (groupAlgebraToCosetL1 G H f)‖ := by
    intro p hp_ioo
    have hp : p ∈ Set.Icc (1 : ℝ) 2 := Set.Ioo_subset_Icc_self hp_ioo
    have hinterp := (isSpectralInterpolation_pseudoFunctionAlgebra H one_mem_pfIcc hp
      two_mem_pfIcc hp_ioo.1 hp_ioo.2).mono (le_top : pfGroupAlgebra H 1 one_mem_pfIcc ≤ ⊤)
    have hsp_p : spectralRadius ℂ (groupAlgebraToPF H p hp f) =
        ENNReal.ofReal ‖lambdaTwoQuotStar G H (groupAlgebraToCosetL1 G H f)‖ := by
      have h34 := spectralRadius_eq_of_isSpectralInterpolation hQH hinterp
        (groupAlgebraToPF H 1 one_mem_pfIcc f) ⟨f, rfl⟩ (hf.map _)
      rw [pfMap_groupAlgebraToPF, pfMap_groupAlgebraToPF] at h34
      exact h34.trans (spectralRadius_groupAlgebraToPF_two_of_isSelfAdjoint H hf)
    have hL := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius
      (groupAlgebraToPF H 1 one_mem_pfIcc f)
    have hR : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((N : ℝ) ^ (1 - 1 / p)) *
          ENNReal.ofReal (‖(groupAlgebraToPF H p hp f) ^ n‖ ^ (1 / (n : ℝ)))) atTop
        (𝓝 (ENNReal.ofReal ((N : ℝ) ^ (1 - 1 / p)) *
          spectralRadius ℂ (groupAlgebraToPF H p hp f))) :=
      ENNReal.Tendsto.const_mul
        (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (groupAlgebraToPF H p hp f))
        (Or.inr ENNReal.ofReal_ne_top)
    rw [hsp_p] at hR
    refine le_of_tendsto_of_tendsto hL hR (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hpow := norm_groupAlgebraToPF_one_pow_le H hf p hp_ioo hp n
    have hrpow : ‖(groupAlgebraToPF H 1 one_mem_pfIcc f) ^ n‖ ^ (1 / (n : ℝ)) ≤
        (N : ℝ) ^ (1 - 1 / p) * ‖(groupAlgebraToPF H p hp f) ^ n‖ ^ (1 / (n : ℝ)) := by
      calc ‖(groupAlgebraToPF H 1 one_mem_pfIcc f) ^ n‖ ^ (1 / (n : ℝ))
          ≤ ((N : ℝ) ^ ((n : ℝ) * (1 - 1 / p)) *
              ‖(groupAlgebraToPF H p hp f) ^ n‖) ^ (1 / (n : ℝ)) :=
            Real.rpow_le_rpow (norm_nonneg _) hpow (by positivity)
        _ = ((N : ℝ) ^ ((n : ℝ) * (1 - 1 / p))) ^ (1 / (n : ℝ)) *
              ‖(groupAlgebraToPF H p hp f) ^ n‖ ^ (1 / (n : ℝ)) :=
            Real.mul_rpow (Real.rpow_nonneg hN_pos.le _) (norm_nonneg _)
        _ = (N : ℝ) ^ (1 - 1 / p) * ‖(groupAlgebraToPF H p hp f) ^ n‖ ^ (1 / (n : ℝ)) := by
            have hexp : (n : ℝ) * (1 - 1 / p) * (1 / (n : ℝ)) = 1 - 1 / p := by
              field_simp [hn_pos.ne']
            rw [← Real.rpow_mul hN_pos.le, hexp]
    exact (ENNReal.ofReal_le_ofReal hrpow).trans_eq
      (ENNReal.ofReal_mul (Real.rpow_nonneg hN_pos.le _))
  let pk : ℕ → ℝ := fun k ↦ 1 + 1 / ((k : ℝ) + 2)
  have hpk_ioo : ∀ k : ℕ, pk k ∈ Set.Ioo (1 : ℝ) 2 := fun k ↦ by
    have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    constructor
    · linarith [one_div_pos.mpr (zero_lt_one.trans hk)]
    · linarith [(div_lt_one (zero_lt_one.trans hk)).mpr hk]
  have hadd : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hdiv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hadd
  have hpk_lim : Tendsto pk atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hdiv
  have hexp_lim : Tendsto (fun k : ℕ ↦ 1 - 1 / pk k) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ 1 / pk k) atTop (𝓝 (1 / (1 : ℝ))) :=
      tendsto_const_nhds.div hpk_lim one_ne_zero
    simpa only [div_one, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  have hrpow_lim : Tendsto (fun k : ℕ ↦ (N : ℝ) ^ (1 - 1 / pk k)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ ↦ (N : ℝ) ^ (1 - 1 / pk k)) atTop (𝓝 ((N : ℝ) ^ (0 : ℝ))) :=
      (Real.continuousAt_rpow ((N : ℝ), 0) (Or.inl hN_pos.ne')).tendsto.comp
        (tendsto_const_nhds.prodMk_nhds hexp_lim)
    simpa only [Real.rpow_zero] using h1
  have henn_lim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((N : ℝ) ^ (1 - 1 / pk k)) *
        ENNReal.ofReal ‖lambdaTwoQuotStar G H (groupAlgebraToCosetL1 G H f)‖) atTop
      (𝓝 (ENNReal.ofReal ‖lambdaTwoQuotStar G H (groupAlgebraToCosetL1 G H f)‖)) := by
    have h1 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((N : ℝ) ^ (1 - 1 / pk k))) atTop
        (𝓝 (ENNReal.ofReal 1)) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrpow_lim
    rw [ENNReal.ofReal_one] at h1
    simpa only [one_mul] using ENNReal.Tendsto.mul_const h1 (Or.inr ENNReal.ofReal_ne_top)
  exact ge_of_tendsto henn_lim (Filter.Eventually.of_forall fun k ↦ hfixed (pk k) (hpk_ioo k))

/-- Six-way characterization of quasi-Hermitian pairs `(G, H)`. -/
theorem tfae_quasiHermitianPair (H : Subgroup G) :
    List.TFAE [
      IsQuasiSymmetricPair G H,
      IsQuasiHermitianPair G H,
      ∀ f : CStarAlgebra.GroupAlgebra G, IsSelfAdjoint f →
        spectralRadius ℂ (groupAlgebraToPF H 1 one_mem_pfIcc f) =
          ENNReal.ofReal ‖lambdaTwoQuotStar G H (groupAlgebraToCosetL1 G H f)‖,
      ∀ f : CStarAlgebra.GroupAlgebra G, IsSelfAdjoint f →
        ∀ (p₁ : ℝ) (hp₁ : p₁ ∈ Set.Icc (1 : ℝ) 2)
          (p₂ : ℝ) (hp₂ : p₂ ∈ Set.Icc (1 : ℝ) 2),
          spectralRadius ℂ (groupAlgebraToPF H p₁ hp₁ f) =
            spectralRadius ℂ (groupAlgebraToPF H p₂ hp₂ f),
      ∀ f : CStarAlgebra.GroupAlgebra G,
        spectrum ℂ (groupAlgebraToPF H 1 one_mem_pfIcc f) =
          spectrum ℂ (cosetL1ToReduced H (groupAlgebraToCosetL1 G H f)),
      ∀ f : CStarAlgebra.GroupAlgebra G,
        ∀ (p₁ : ℝ) (hp₁ : p₁ ∈ Set.Icc (1 : ℝ) 2)
          (p₂ : ℝ) (hp₂ : p₂ ∈ Set.Icc (1 : ℝ) 2),
          spectrum ℂ (groupAlgebraToPF H p₁ hp₁ f) =
            spectrum ℂ (groupAlgebraToPF H p₂ hp₂ f)] := by
  tfae_have 1 → 2 := IsQuasiSymmetricPair.toIsQuasiHermitianPair
  tfae_have 2 → 3 := fun hQH f hf ↦ le_antisymm
    (spectralRadius_groupAlgebraToPF_one_le_of_isQuasiHermitianPair H hQH hf)
    ((spectralRadius_groupAlgebraToPF_two_of_isSelfAdjoint H hf).symm.trans_le
      (spectralRadius_groupAlgebraToPF_antitone H one_mem_pfIcc two_mem_pfIcc one_le_two f))
  tfae_have 3 → 4 := by
    intro h3 f hf p₁ hp₁ p₂ hp₂
    have hconst : ∀ (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2),
        spectralRadius ℂ (groupAlgebraToPF H p hp f) =
          ENNReal.ofReal ‖lambdaTwoQuotStar G H (groupAlgebraToCosetL1 G H f)‖ := fun p hp ↦
      le_antisymm
        ((spectralRadius_groupAlgebraToPF_antitone H one_mem_pfIcc hp hp.1 f).trans_eq (h3 f hf))
        ((spectralRadius_groupAlgebraToPF_two_of_isSelfAdjoint H hf).symm.trans_le
          (spectralRadius_groupAlgebraToPF_antitone H hp two_mem_pfIcc hp.2 f))
    rw [hconst p₁ hp₁, hconst p₂ hp₂]
  tfae_have 4 → 5 := by
    intro h4
    have hinv : HasInvariantSpectralRadius (pfToReduced H 1 one_mem_pfIcc)
        (pfGroupAlgebra H 1 one_mem_pfIcc) := by
      intro h hh hsa
      obtain ⟨f, rfl⟩ := hh
      change IsSelfAdjoint (groupAlgebraToPF H 1 one_mem_pfIcc f) at hsa
      change spectralRadius ℂ (groupAlgebraToPF H 1 one_mem_pfIcc f) =
        spectralRadius ℂ (pfToReduced H 1 one_mem_pfIcc (groupAlgebraToPF H 1 one_mem_pfIcc f))
      let fsa : CStarAlgebra.GroupAlgebra G := (2 : ℂ)⁻¹ • (f + star f)
      have hfsa_sa : IsSelfAdjoint fsa := by
        rw [IsSelfAdjoint]
        simp only [fsa, star_smul, star_add, star_star, add_comm (star f)]
        congr 1; simp
      have hfeq : groupAlgebraToPF H 1 one_mem_pfIcc fsa =
          groupAlgebraToPF H 1 one_mem_pfIcc f := by
        simp only [fsa, map_smul, map_add, StarHomClass.map_star, hsa.star_eq]
        rw [← two_smul ℂ (groupAlgebraToPF H 1 one_mem_pfIcc f), smul_smul,
          inv_mul_cancel₀ (by norm_num), one_smul]
      rw [← hfeq, pfToReduced_groupAlgebraToPF, ← pfTwoEquivReducedCosetCStar_groupAlgebraToPF]
      exact (h4 fsa hfsa_sa 1 one_mem_pfIcc 2 two_mem_pfIcc).trans
        (spectralRadius_algEquiv (pfTwoEquivReducedCosetCStar H).toAlgEquiv _).symm
    have hspec := isSpectralSubalgebra_of_hasInvariantSpectralRadius_of_isHermitian hinv
    intro f
    simpa only [pfToReduced_groupAlgebraToPF] using
      hspec (groupAlgebraToPF H 1 one_mem_pfIcc f) ⟨f, rfl⟩
  tfae_have 5 → 6 := by
    intro h5 f p₁ hp₁ p₂ hp₂
    have hconst : ∀ (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2),
        spectrum ℂ (groupAlgebraToPF H p hp f) =
          spectrum ℂ (cosetL1ToReduced H (groupAlgebraToCosetL1 G H f)) := fun p hp ↦ by
      refine Set.Subset.antisymm ?_ ?_
      · exact (spectrum_groupAlgebraToPF_antitone H one_mem_pfIcc hp hp.1 f).trans_eq (h5 f)
      · rw [← spectrum_groupAlgebraToPF_two H f]
        exact spectrum_groupAlgebraToPF_antitone H hp two_mem_pfIcc hp.2 f
    rw [hconst p₁ hp₁, hconst p₂ hp₂]
  tfae_have 6 → 1 := by
    intro h6 a ha z hz
    obtain ⟨f, rfl⟩ := ha
    change z ∈ spectrum ℂ
      (star (groupAlgebraToPF H 1 one_mem_pfIcc f) * groupAlgebraToPF H 1 one_mem_pfIcc f) at hz
    have heq := h6 (star f * f) 1 one_mem_pfIcc 2 two_mem_pfIcc
    rw [map_mul, StarHomClass.map_star, map_mul, StarHomClass.map_star] at heq
    rw [heq] at hz
    exact StarAlgebra.im_eq_zero_and_re_nonneg_of_mem_spectrum_star_mul_self
      (groupAlgebraToPF H 2 two_mem_pfIcc f) hz
  tfae_finish

/-- When `(G, H)` is quasi-Hermitian, `[\mathbb{C}G]` is a spectral subalgebra of `PF^*_1(G:H)`
along `pfToReduced H 1 one_mem_pfIcc`. -/
theorem IsQuasiHermitianPair.isSpectralSubalgebra_pfOne_to_reduced {H : Subgroup G}
    (h : IsQuasiHermitianPair G H) :
    IsSpectralSubalgebra (pfToReduced H 1 one_mem_pfIcc) (pfGroupAlgebra H 1 one_mem_pfIcc) := by
  have h5 : ∀ f : CStarAlgebra.GroupAlgebra G,
      spectrum ℂ (groupAlgebraToPF H 1 one_mem_pfIcc f) =
        spectrum ℂ (cosetL1ToReduced H (groupAlgebraToCosetL1 G H f)) :=
    ((tfae_quasiHermitianPair H).out 2 5 (by rfl) (by rfl)).mp h
  intro x hx
  obtain ⟨f, rfl⟩ := hx
  change spectrum ℂ (groupAlgebraToPF H 1 one_mem_pfIcc f) =
    spectrum ℂ (pfToReduced H 1 one_mem_pfIcc (groupAlgebraToPF H 1 one_mem_pfIcc f))
  simpa only [pfToReduced_groupAlgebraToPF] using h5 f

/-- When `(G, H)` is quasi-Hermitian, `[\mathbb{C}G]` has invariant spectral radius along
`pfToReduced H 1 one_mem_pfIcc`. -/
theorem IsQuasiHermitianPair.hasInvariantSpectralRadius_pfOne_to_reduced {H : Subgroup G}
    (h : IsQuasiHermitianPair G H) :
    HasInvariantSpectralRadius (pfToReduced H 1 one_mem_pfIcc)
      (pfGroupAlgebra H 1 one_mem_pfIcc) :=
  h.isSpectralSubalgebra_pfOne_to_reduced.hasInvariantSpectralRadius

end Characterization

/-! ## Normal-Subgroup Reduction for `PF^*_1(G:H)` -/

section NormalSubgroup

variable {G : Type*} [Group G]

private lemma mapDomain_quotientMk_ofConv_eq_tilde (H : Subgroup G) [H.Normal]
    (f : MonoidLpOneAlgebra ℂ G) (x : G) :
    (MonoidLpOneAlgebra.mapDomain (𝕜 := ℂ) (QuotientGroup.mk' H) f).ofConv (x : G ⧸ H) =
      tildeCosetSum H f (x : G ⧸ H) := by
  rw [MonoidLpOneAlgebra.ofConv_mapDomain_apply, tildeCosetSum_apply_mk]
  let e : H ≃ {g : G // QuotientGroup.mk' H g = (x : G ⧸ H)} :=
    ⟨fun h ↦ ⟨x * h, by simp [QuotientGroup.mk'_apply]⟩,
     fun g ↦ ⟨x⁻¹ * g.1, by simpa using Subgroup.inv_mem H (QuotientGroup.eq.mp g.2)⟩,
     fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩
  exact (e.tsum_eq fun g ↦ f.ofConv g.1).symm

/-- When $H$ is normal in $G$, the $PF^*_1$-norm on $\ell^1(G:H)$ coincides with the quotient
$\ell^1$-norm. -/
theorem pfStarNorm_one_eq_norm_of_normal (H : Subgroup G) [H.Normal] (a : CosetL1Algebra G H) :
    pfStarNorm H 1 one_mem_pfIcc a = ‖a‖ := by
  classical
  refine le_antisymm (pfStarNorm_le_norm H 1 one_mem_pfIcc a) ?_
  obtain ⟨f, rfl⟩ := cosetMap_surjective H a
  have hnorm_tilde : ‖cosetL1NormalAlgEquiv H (cosetMap G H f)‖ = ‖tildeCosetSum H f‖ := by
    rw [cosetL1NormalAlgEquiv_cosetMap, MonoidLpOneAlgebra.norm_def,
      lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal),
      lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
    exact tsum_congr fun q ↦ QuotientGroup.induction_on q fun x ↦ by
      rw [mapDomain_quotientMk_ofConv_eq_tilde]
  have hδ : ‖(lp.single 1 ((1 : G) : G ⧸ H) (1 : ℂ) : LpCoset G H 1)‖ = 1 := by simp
  have h1 : ‖cosetMap G H f‖ ≤ ‖lambdaLpQuot G H 1 (cosetMap G H f)‖ := by
    rw [← norm_cosetL1NormalAlgEquiv H (cosetMap G H f), hnorm_tilde,
      ← lambdaLpHom_one_single_one H f, ← lambdaLpQuot_cosetMap H 1 f]
    exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [hδ, mul_one])
  have : Fact (1 ≤ pfExp 1) := ⟨one_le_pfExp one_mem_pfIcc⟩
  have : Fact (1 ≤ pfConjExp 1) := ⟨one_le_pfConjExp one_mem_pfIcc⟩
  refine h1.trans ?_
  rw [norm_lambdaLpQuot_congr (r₁ := 1) (r₂ := pfExp 1) pfExp_one.symm (cosetMap G H f),
    pfStarNorm_def]
  exact le_max_left _ _

/-- When $H$ is normal in $G$, $\ell^1(G:H)$ is isometrically $*$-isomorphic to $PF^*_1(G:H)$. -/
def cosetL1EquivPFOneOfNormal (H : Subgroup G) [H.Normal] :
    CosetL1Algebra G H ≃⋆ₐ[ℂ] PseudoFunctionAlgebra G H 1 one_mem_pfIcc :=
  have hiso : Isometry (toPF H 1 one_mem_pfIcc) :=
    AddMonoidHomClass.isometry_of_norm (toPF H 1 one_mem_pfIcc) fun a ↦ by
      rw [norm_toPF, pfStarNorm_one_eq_norm_of_normal]
  have hclosed : IsClosed (Set.range (toPF H 1 one_mem_pfIcc)) :=
    hiso.isUniformInducing.isComplete_range.isClosed
  have hsurj : Function.Surjective (toPF H 1 one_mem_pfIcc) := by
    rw [← Set.range_eq_univ, ← hclosed.closure_eq, (denseRange_toPF H 1 one_mem_pfIcc).closure_eq]
  StarAlgEquiv.ofBijective (toPF H 1 one_mem_pfIcc) ⟨toPF_injective H 1 one_mem_pfIcc, hsurj⟩

/-- Evaluation of `cosetL1EquivPFOneOfNormal`. -/
@[simp] theorem cosetL1EquivPFOneOfNormal_apply (H : Subgroup G) [H.Normal]
    (a : CosetL1Algebra G H) :
    cosetL1EquivPFOneOfNormal H a = toPF H 1 one_mem_pfIcc a := by rfl

/-- `cosetL1EquivPFOneOfNormal` is an isometry. -/
theorem norm_cosetL1EquivPFOneOfNormal (H : Subgroup G) [H.Normal] (a : CosetL1Algebra G H) :
    ‖cosetL1EquivPFOneOfNormal H a‖ = ‖a‖ := by
  rw [cosetL1EquivPFOneOfNormal_apply, norm_toPF, pfStarNorm_one_eq_norm_of_normal]

/-- When $H$ is normal in $G$, $PF^*_1(G:H)$ is canonically $*$-isomorphic to $PF^*_1(G/H : 1)$. -/
def pfOneNormalEquiv (H : Subgroup G) [H.Normal] :
    PseudoFunctionAlgebra G H 1 one_mem_pfIcc ≃⋆ₐ[ℂ]
      PseudoFunctionAlgebra (G ⧸ H) ⊥ 1 one_mem_pfIcc :=
  ((cosetL1EquivPFOneOfNormal H).symm.trans (cosetL1NormalStarAlgEquiv H)).trans
    (cosetL1EquivPFOneOfNormal (⊥ : Subgroup (G ⧸ H)))

/-- Action of `pfOneNormalEquiv` on `toPF`. -/
@[simp] theorem pfOneNormalEquiv_toPF (H : Subgroup G) [H.Normal] (a : CosetL1Algebra G H) :
    pfOneNormalEquiv H (toPF H 1 one_mem_pfIcc a) =
      toPF (⊥ : Subgroup (G ⧸ H)) 1 one_mem_pfIcc (cosetL1NormalStarAlgEquiv H a) := by
  change cosetL1EquivPFOneOfNormal (⊥ : Subgroup (G ⧸ H))
      (cosetL1NormalStarAlgEquiv H ((cosetL1EquivPFOneOfNormal H).symm
        (cosetL1EquivPFOneOfNormal H a))) = _
  rw [StarAlgEquiv.symm_apply_apply]; rfl

/-- Action of `pfOneNormalEquiv` on group-algebra monomials. -/
theorem pfOneNormalEquiv_groupAlgebraToPF_single (H : Subgroup G) [H.Normal]
    (g : G) (c : ℂ) :
    pfOneNormalEquiv H
        (groupAlgebraToPF H 1 one_mem_pfIcc (CStarAlgebra.GroupAlgebra.single g c)) =
      groupAlgebraToPF (⊥ : Subgroup (G ⧸ H)) 1 one_mem_pfIcc
        (CStarAlgebra.GroupAlgebra.single (g : G ⧸ H) c) := by
  rw [groupAlgebraToPF_apply, groupAlgebraToPF_apply, groupAlgebraToCosetL1_apply,
    groupAlgebraToCosetL1_apply, pfOneNormalEquiv_toPF, groupAlgebraToL1_single,
    groupAlgebraToL1_single, cosetL1NormalStarAlgEquiv_cosetMap,
    MonoidLpOneAlgebra.mapDomain_single, QuotientGroup.mk'_apply]

/-- `pfOneNormalEquiv` maps `[\mathbb{C}G] \subseteq PF^*_1(G:H)` onto
`[\mathbb{C}(G/H)] \subseteq PF^*_1(G/H : 1)`. -/
theorem map_pfGroupAlgebra_pfOneNormalEquiv (H : Subgroup G) [H.Normal] :
    (pfGroupAlgebra H 1 one_mem_pfIcc).map (pfOneNormalEquiv H).toStarAlgHom =
      pfGroupAlgebra (⊥ : Subgroup (G ⧸ H)) 1 one_mem_pfIcc := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
    induction f using CStarAlgebra.GroupAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
        rw [map_add, map_add]
        exact add_mem hx hy
    | single_case g c =>
        change pfOneNormalEquiv H
          (groupAlgebraToPF H 1 one_mem_pfIcc (CStarAlgebra.GroupAlgebra.single g c)) ∈ _
        rw [pfOneNormalEquiv_groupAlgebraToPF_single]
        exact ⟨CStarAlgebra.GroupAlgebra.single (g : G ⧸ H) c, rfl⟩
  · rintro _ ⟨f', rfl⟩
    induction f' using CStarAlgebra.GroupAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
        rw [map_add]
        exact add_mem hx hy
    | single_case q c =>
        refine QuotientGroup.induction_on q fun g ↦ ?_
        refine ⟨groupAlgebraToPF H 1 one_mem_pfIcc (CStarAlgebra.GroupAlgebra.single g c),
          ⟨_, rfl⟩, ?_⟩
        exact pfOneNormalEquiv_groupAlgebraToPF_single H g c

/-- When $H$ is normal in $G$, the pair `(G, H)` is quasi-Hermitian if and only if the quotient
group `G ⧸ H` is quasi-Hermitian. -/
theorem isQuasiHermitianPair_iff_normal (H : Subgroup G) [H.Normal] :
    IsQuasiHermitianPair G H ↔ IsQuasiHermitianGroup (G ⧸ H) := by
  let e := pfOneNormalEquiv H
  have hmem : ∀ y, y ∈ pfGroupAlgebra (⊥ : Subgroup (G ⧸ H)) 1 one_mem_pfIcc ↔
      ∃ x ∈ pfGroupAlgebra H 1 one_mem_pfIcc, e x = y := fun y ↦ by
    rw [← map_pfGroupAlgebra_pfOneNormalEquiv H, StarSubalgebra.mem_map]
    rfl
  constructor
  · intro hQH y hy hsa z hz
    obtain ⟨x, hx, rfl⟩ := (hmem y).mp hy
    have hx_sa : IsSelfAdjoint x := by
      rw [← e.symm_apply_apply x]
      exact hsa.map e.symm
    have hz' : z ∈ spectrum ℂ x := by
      rwa [← AlgEquiv.spectrum_eq e.toAlgEquiv x]
    exact hQH x hx hx_sa z hz'
  · intro hQ h hh hsa z hz
    have heh : e h ∈ pfGroupAlgebra (⊥ : Subgroup (G ⧸ H)) 1 one_mem_pfIcc :=
      (hmem (e h)).mpr ⟨h, hh, rfl⟩
    have hz' : z ∈ spectrum ℂ (e h) := by
      change z ∈ spectrum ℂ (e.toAlgEquiv h)
      rwa [AlgEquiv.spectrum_eq e.toAlgEquiv h]
    exact hQ (e h) heh (hsa.map e) z hz'

end NormalSubgroup

/-! ## Counterexample on `Equiv.Perm (Fin 3)` Without Self-Adjointness -/

section Counterexample

private def permFinThreeNilpotent : CStarAlgebra.GroupAlgebra (Equiv.Perm (Fin 3)) :=
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  (1 - CStarAlgebra.GroupAlgebra.single σ 1) * CStarAlgebra.GroupAlgebra.single c 1 *
    (1 + CStarAlgebra.GroupAlgebra.single σ 1)

private lemma permFinThreeNilpotent_sq : permFinThreeNilpotent ^ 2 = 0 := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hσ2 : CStarAlgebra.GroupAlgebra.single σ (1 : ℂ) *
      CStarAlgebra.GroupAlgebra.single σ (1 : ℂ) = 1 := by
    rw [CStarAlgebra.GroupAlgebra.single_mul_single, Equiv.swap_mul_self, mul_one,
      ← CStarAlgebra.GroupAlgebra.one_def]
  have hzero : (1 + CStarAlgebra.GroupAlgebra.single σ (1 : ℂ)) *
      (1 - CStarAlgebra.GroupAlgebra.single σ (1 : ℂ)) = 0 := by
    calc (1 + CStarAlgebra.GroupAlgebra.single σ (1 : ℂ)) *
          (1 - CStarAlgebra.GroupAlgebra.single σ (1 : ℂ))
        = 1 - CStarAlgebra.GroupAlgebra.single σ 1 * CStarAlgebra.GroupAlgebra.single σ 1 := by
          noncomm_ring
      _ = 0 := by rw [hσ2, sub_self]
  rw [sq]
  change ((1 - CStarAlgebra.GroupAlgebra.single σ 1) * CStarAlgebra.GroupAlgebra.single c 1 *
      (1 + CStarAlgebra.GroupAlgebra.single σ 1)) *
    ((1 - CStarAlgebra.GroupAlgebra.single σ 1) * CStarAlgebra.GroupAlgebra.single c 1 *
      (1 + CStarAlgebra.GroupAlgebra.single σ 1)) = 0
  calc _ = ((1 - CStarAlgebra.GroupAlgebra.single σ 1) * CStarAlgebra.GroupAlgebra.single c 1) *
        ((1 + CStarAlgebra.GroupAlgebra.single σ 1) *
          (1 - CStarAlgebra.GroupAlgebra.single σ 1)) *
        (CStarAlgebra.GroupAlgebra.single c 1 *
          (1 + CStarAlgebra.GroupAlgebra.single σ 1)) := by noncomm_ring
    _ = 0 := by rw [hzero, mul_zero, zero_mul]

private lemma permFinThreeNilpotent_coeff_c :
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    permFinThreeNilpotent.coeff c = 1 := by
  dsimp only
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hexp : permFinThreeNilpotent =
      CStarAlgebra.GroupAlgebra.single c 1 +
        CStarAlgebra.GroupAlgebra.single (c * σ) 1 -
        CStarAlgebra.GroupAlgebra.single (σ * c) 1 -
        CStarAlgebra.GroupAlgebra.single (σ * c * σ) 1 := by
    change (1 - CStarAlgebra.GroupAlgebra.single σ 1) * CStarAlgebra.GroupAlgebra.single c 1 *
        (1 + CStarAlgebra.GroupAlgebra.single σ 1) = _
    calc (1 - CStarAlgebra.GroupAlgebra.single σ 1) * CStarAlgebra.GroupAlgebra.single c 1 *
          (1 + CStarAlgebra.GroupAlgebra.single σ 1)
        = CStarAlgebra.GroupAlgebra.single c 1 +
            CStarAlgebra.GroupAlgebra.single c 1 * CStarAlgebra.GroupAlgebra.single σ 1 -
            CStarAlgebra.GroupAlgebra.single σ 1 * CStarAlgebra.GroupAlgebra.single c 1 -
            CStarAlgebra.GroupAlgebra.single σ 1 * CStarAlgebra.GroupAlgebra.single c 1 *
              CStarAlgebra.GroupAlgebra.single σ 1 := by noncomm_ring
      _ = _ := by
          simp only [CStarAlgebra.GroupAlgebra.single_mul_single, mul_one]
  have h1 : c ≠ c * σ := by decide
  have h2 : c ≠ σ * c := by decide
  have h3 : c ≠ σ * c * σ := by decide
  have hsub (a b : CStarAlgebra.GroupAlgebra (Equiv.Perm (Fin 3))) (g : Equiv.Perm (Fin 3)) :
      (a - b).coeff g = a.coeff g - b.coeff g := by
    rw [sub_eq_add_neg, CStarAlgebra.GroupAlgebra.coeff_add, ← neg_one_smul ℂ b,
      CStarAlgebra.GroupAlgebra.coeff_smul, neg_one_mul, ← sub_eq_add_neg]
  rw [hexp, hsub, hsub, CStarAlgebra.GroupAlgebra.coeff_add,
    CStarAlgebra.GroupAlgebra.coeff_single_self,
    CStarAlgebra.GroupAlgebra.coeff_single_ne h1.symm,
    CStarAlgebra.GroupAlgebra.coeff_single_ne h2.symm,
    CStarAlgebra.GroupAlgebra.coeff_single_ne h3.symm]
  ring

private lemma spectralRadius_eq_zero_of_sq_eq_zero {A : Type*} [Ring A] [Algebra ℂ A]
    {x : A} (hx : x ^ 2 = 0) : spectralRadius ℂ x = 0 := by
  refine le_antisymm ?_ bot_le
  rw [spectralRadius]
  refine iSup₂_le fun z hz ↦ ?_
  rcases (quasispectrum_eq_spectrum_union_zero ℂ x ▸ hz) with hz | rfl
  · have hz2 : z ^ 2 ∈ spectrum ℂ (x ^ 2) := by
      simpa using spectrum.pow_mem_pow x 2 hz
    rw [hx] at hz2
    have hsub : spectrum ℂ (0 : A) ⊆ {0} := by
      intro w hw
      by_cases hnt : Nontrivial A
      · rwa [spectrum.zero_eq] at hw
      · rw [not_nontrivial_iff_subsingleton] at hnt
        simp [spectrum.of_subsingleton] at hw
    have hsq0 : z ^ 2 = 0 := Set.mem_singleton_iff.mp (hsub hz2)
    simp [sq_eq_zero_iff.mp hsq0]
  · simp

/-- On the finite noncommutative group `Equiv.Perm (Fin 3)` with trivial subgroup `⊥`, the pair
is quasi-Hermitian, yet there exists a nonzero nilpotent element in the group algebra whose
spectral radius in `PF^*_p` is `0` while its reduced `ℓ²` operator norm is strictly positive. -/
theorem perm_fin_three_proof_display_counterexample (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2) :
    IsQuasiHermitianPair (Equiv.Perm (Fin 3)) ⊥ ∧
      ∃ f : CStarAlgebra.GroupAlgebra (Equiv.Perm (Fin 3)),
        spectralRadius ℂ
            (groupAlgebraToPF (⊥ : Subgroup (Equiv.Perm (Fin 3))) p hp f) ≠
          ENNReal.ofReal
            ‖lambdaTwoQuotStar (Equiv.Perm (Fin 3)) ⊥
              (groupAlgebraToCosetL1 (Equiv.Perm (Fin 3)) ⊥ f)‖ := by
  refine ⟨isQuasiHermitianPair_of_finiteIndex (⊥ : Subgroup (Equiv.Perm (Fin 3))),
    permFinThreeNilpotent, ?_⟩
  have hsr : spectralRadius ℂ
      (groupAlgebraToPF (⊥ : Subgroup (Equiv.Perm (Fin 3))) p hp permFinThreeNilpotent) = 0 :=
    spectralRadius_eq_zero_of_sq_eq_zero (by
      rw [← map_pow, permFinThreeNilpotent_sq, map_zero])
  have hne : lambdaTwoQuotStar (Equiv.Perm (Fin 3)) ⊥
      (groupAlgebraToCosetL1 (Equiv.Perm (Fin 3)) ⊥ permFinThreeNilpotent) ≠ 0 := by
    intro h0
    rw [lambdaTwoQuotStar_apply, groupAlgebraToCosetL1_apply, lambdaLpQuot_cosetMap,
      lambdaLpHom_eq_zero_iff_mem_cosetKernelSubmodule, mem_cosetKernelSubmodule_iff] at h0
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hc := h0 c 1
    rw [tsum_eq_single (1 : (⊥ : Subgroup (Equiv.Perm (Fin 3))))
      fun h hne ↦ False.elim (hne (Subsingleton.elim _ 1))] at hc
    simp only [OneMemClass.coe_one, mul_one, ofConv_groupAlgebraToL1] at hc
    have hcoeff : permFinThreeNilpotent.coeff c = 1 := permFinThreeNilpotent_coeff_c
    rw [hc] at hcoeff
    exact zero_ne_one hcoeff
  rw [hsr]
  exact ne_of_lt (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hne))

end Counterexample

end Papers.arxiv_2211_06572

end
