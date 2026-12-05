/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, David A. Ross,
   "Continuity of the roots of a polynomial", arXiv:2206.13013 (v3),
   https://arxiv.org/abs/2206.13013. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Field.WithAbs
public import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic

import TauCeti.Data.Fintype.Fiber
import TauCeti.RingTheory.Polynomial.RootEnumeration
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Deformations, Ball Separation, and Alignment of Polynomial Roots

This module defines $\delta$-deformations of sequences and fixed-degree polynomials, proves the
pairwise-disjoint open-ball separation lemma, and develops $\varepsilon$-alignment of polynomials
along with its equivalence with `Multiset.Rel` matching and root-enumeration permutations under
ball separation.

## Main declarations

* `Papers.arxiv_2206_13013.IsSeqDeltaDeformation`,
  `Papers.arxiv_2206_13013.isSeqDeltaDeformation_def`,
  `Papers.arxiv_2206_13013.isSeqDeltaDeformation_iff`,
  `Papers.arxiv_2206_13013.isSeqDeltaDeformation_comm`,
  `Papers.arxiv_2206_13013.IsSeqDeltaDeformation.pos`,
  `Papers.arxiv_2206_13013.IsSeqDeltaDeformation.norm_sub_lt`,
  `Papers.arxiv_2206_13013.IsSeqDeltaDeformation.mono`,
  `Papers.arxiv_2206_13013.IsSeqDeltaDeformation.comp`: $\delta$-deformations of indexed
  sequences.
* `Papers.arxiv_2206_13013.IsPolyDeltaDeformation`,
  `Papers.arxiv_2206_13013.isPolyDeltaDeformation_def`,
  `Papers.arxiv_2206_13013.isPolyDeltaDeformation_iff`,
  `Papers.arxiv_2206_13013.isPolyDeltaDeformation_comm`,
  `Papers.arxiv_2206_13013.IsPolyDeltaDeformation.pos`,
  `Papers.arxiv_2206_13013.IsPolyDeltaDeformation.mono`,
  `Papers.arxiv_2206_13013.IsPolyDeltaDeformation.ne_zero_left`,
  `Papers.arxiv_2206_13013.IsPolyDeltaDeformation.ne_zero_right`,
  `Papers.arxiv_2206_13013.IsPolyDeltaDeformation.natDegree_left`,
  `Papers.arxiv_2206_13013.IsPolyDeltaDeformation.natDegree_right`,
  `Papers.arxiv_2206_13013.IsPolyDeltaDeformation.coeff_sub_norm_lt`,
  `Papers.arxiv_2206_13013.IsPolyDeltaDeformation.forall_coeff_sub_norm_lt`,
  `Papers.arxiv_2206_13013.IsPolyDeltaDeformation.C_mul`: $\delta$-deformations of degree-$n$
  polynomials.
* `Papers.arxiv_2206_13013.pairwiseDisjoint_ball_of_le_half_norm_sub`,
  `Papers.arxiv_2206_13013.pairwiseDisjoint_ball_of_le_half_min`,
  `Papers.arxiv_2206_13013.exists_eps_ball_separated`: pairwise disjointness of small open balls
  around separated centers and existence of a separating radius for the roots of any polynomial.
* `Papers.arxiv_2206_13013.IsEpsAligned`, `Papers.arxiv_2206_13013.isEpsAligned_def`,
  `Papers.arxiv_2206_13013.isEpsAligned_iff`, `Papers.arxiv_2206_13013.IsEpsAligned.pos`,
  `Papers.arxiv_2206_13013.IsEpsAligned.ne_zero_left`,
  `Papers.arxiv_2206_13013.IsEpsAligned.ne_zero_right`,
  `Papers.arxiv_2206_13013.IsEpsAligned.degree_eq`,
  `Papers.arxiv_2206_13013.IsEpsAligned.mono`, `Papers.arxiv_2206_13013.IsEpsAligned.refl`,
  `Papers.arxiv_2206_13013.IsEpsAligned.C_mul_left`,
  `Papers.arxiv_2206_13013.IsEpsAligned.C_mul_right`,
  `Papers.arxiv_2206_13013.isEpsAligned_C_mul_left_iff`,
  `Papers.arxiv_2206_13013.isEpsAligned_C_mul_right_iff`,
  `Papers.arxiv_2206_13013.countP_mem_ball_mul_X_sub_C`,
  `Papers.arxiv_2206_13013.isEpsAligned_iff_forall_countP_eq_of_separated`,
  `Papers.arxiv_2206_13013.IsEpsAligned.existsUnique_ball_of_mem_roots`,
  `Papers.arxiv_2206_13013.isEpsAligned_iff_rel_roots_of_separated`,
  `Papers.arxiv_2206_13013.IsEpsAligned.exists_perm_isSeqDeltaDeformation_of_separated`,
  `Papers.arxiv_2206_13013.exists_isRootEnumeration_of_degree_eq`: $\varepsilon$-alignment of
  polynomials, multiplicities in disjoint open balls, multiset relation equivalence, and
  root-enumeration matchings.
* `Papers.arxiv_2206_13013.isAlgClosed_withAbs`: algebraic closedness transfer along `WithAbs`.

## Source correspondence

* `main.tex` (`arXiv:2206.13013v3`, Section 1, lines 200–302):
  * $\delta$-deformation of sequences (lines 207–213):
    `Papers.arxiv_2206_13013.IsSeqDeltaDeformation`.
  * $\delta$-deformation of polynomials (lines 215–220):
    `Papers.arxiv_2206_13013.IsPolyDeltaDeformation`.
  *  and `\eqref{ContRoot:epsilon}` (lines 249–265):
    `Papers.arxiv_2206_13013.pairwiseDisjoint_ball_of_le_half_norm_sub` and
    `Papers.arxiv_2206_13013.pairwiseDisjoint_ball_of_le_half_min` (injectivity of `ζ` and
    `0 < ε` are omitted as hypotheses since `Metric.ball_disjoint_ball` needs only the
    half-distance bound).
  * $\varepsilon$-aligned polynomials (lines 276–279):
    `Papers.arxiv_2206_13013.IsEpsAligned`.
  * Disjoint-balls multiplicity equivalence (lines 281–288):
    `Papers.arxiv_2206_13013.isEpsAligned_iff_forall_countP_eq_of_separated` and
    `Papers.arxiv_2206_13013.IsEpsAligned.existsUnique_ball_of_mem_roots`.
  * Root-sequence matching up to permutation (lines 222–233):
    `Papers.arxiv_2206_13013.IsEpsAligned.exists_perm_isSeqDeltaDeformation_of_separated`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_13013

open Polynomial

/-! ### 1. Sequence delta-deformations -/

section SeqDeformation

/-- A sequence `b : I → K` is a `δ`-deformation of `a : I → K` when `0 < δ` and
`‖b i - a i‖ < δ` for all `i : I`. -/
def IsSeqDeltaDeformation {I K : Type*} [NormedField K] (δ : ℝ) (a b : I → K) : Prop :=
  0 < δ ∧ ∀ i : I, ‖b i - a i‖ < δ

/-- Unfolding lemma for `IsSeqDeltaDeformation`. -/
theorem isSeqDeltaDeformation_def {I K : Type*} [NormedField K]
    (δ : ℝ) (a b : I → K) :
    IsSeqDeltaDeformation δ a b ↔ 0 < δ ∧ ∀ i : I, ‖b i - a i‖ < δ :=
  Iff.rfl

/-- Characterization of `IsSeqDeltaDeformation`. -/
@[simp, grind =]
theorem isSeqDeltaDeformation_iff {I K : Type*} [NormedField K]
    {δ : ℝ} {a b : I → K} :
    IsSeqDeltaDeformation δ a b ↔ 0 < δ ∧ ∀ i : I, ‖b i - a i‖ < δ :=
  Iff.rfl

/-- `IsSeqDeltaDeformation` is symmetric in the two sequences. -/
theorem isSeqDeltaDeformation_comm {I K : Type*} [NormedField K]
    {δ : ℝ} {a b : I → K} :
    IsSeqDeltaDeformation δ a b ↔ IsSeqDeltaDeformation δ b a := by
  simp only [isSeqDeltaDeformation_iff, norm_sub_rev]

/-- The tolerance `δ` of a sequence `δ`-deformation is positive. -/
theorem IsSeqDeltaDeformation.pos {I K : Type*} [NormedField K]
    {δ : ℝ} {a b : I → K} (h : IsSeqDeltaDeformation δ a b) : 0 < δ :=
  h.1

/-- Pointwise norm bound from a sequence `δ`-deformation. -/
theorem IsSeqDeltaDeformation.norm_sub_lt {I K : Type*} [NormedField K]
    {δ : ℝ} {a b : I → K} (h : IsSeqDeltaDeformation δ a b) (i : I) :
    ‖b i - a i‖ < δ :=
  h.2 i

/-- Monotonicity of `IsSeqDeltaDeformation` in the tolerance `δ`. -/
theorem IsSeqDeltaDeformation.mono {I K : Type*} [NormedField K]
    {δ δ' : ℝ} {a b : I → K} (h : IsSeqDeltaDeformation δ a b) (hδ : δ ≤ δ') :
    IsSeqDeltaDeformation δ' a b :=
  ⟨lt_of_lt_of_le h.1 hδ, fun i ↦ lt_of_lt_of_le (h.2 i) hδ⟩

/-- Precomposition preserves sequence `δ`-deformations. -/
theorem IsSeqDeltaDeformation.comp {I J K : Type*} [NormedField K]
    {δ : ℝ} {a b : I → K} (h : IsSeqDeltaDeformation δ a b) (φ : J → I) :
    IsSeqDeltaDeformation δ (a ∘ φ) (b ∘ φ) :=
  ⟨h.1, fun j ↦ h.2 (φ j)⟩

end SeqDeformation

/-! ### 2. Polynomial delta-deformations -/

section PolyDeformation

/-- A polynomial `g : K[X]` is a `δ`-deformation of `f : K[X]` of degree `n` when both have
degree `(n : WithBot ℕ)` and their coefficient sequences on `Fin (n + 1)` form a sequence
`δ`-deformation. -/
def IsPolyDeltaDeformation {K : Type*} [NormedField K] (n : ℕ) (δ : ℝ) (f g : K[X]) : Prop :=
  f.degree = (n : WithBot ℕ) ∧ g.degree = (n : WithBot ℕ) ∧
    IsSeqDeltaDeformation δ (fun i : Fin (n + 1) ↦ f.coeff i) (fun i : Fin (n + 1) ↦ g.coeff i)

/-- Unfolding lemma for `IsPolyDeltaDeformation`. -/
theorem isPolyDeltaDeformation_def {K : Type*} [NormedField K]
    (n : ℕ) (δ : ℝ) (f g : K[X]) :
    IsPolyDeltaDeformation n δ f g ↔
      f.degree = (n : WithBot ℕ) ∧ g.degree = (n : WithBot ℕ) ∧
        IsSeqDeltaDeformation δ
          (fun i : Fin (n + 1) ↦ f.coeff i) (fun i : Fin (n + 1) ↦ g.coeff i) :=
  Iff.rfl

/-- Characterization of `IsPolyDeltaDeformation`. -/
@[simp, grind =]
theorem isPolyDeltaDeformation_iff {K : Type*} [NormedField K]
    {n : ℕ} {δ : ℝ} {f g : K[X]} :
    IsPolyDeltaDeformation n δ f g ↔
      f.degree = (n : WithBot ℕ) ∧ g.degree = (n : WithBot ℕ) ∧
        0 < δ ∧ ∀ i : Fin (n + 1), ‖g.coeff i - f.coeff i‖ < δ :=
  Iff.rfl

/-- `IsPolyDeltaDeformation` is symmetric in the two polynomials. -/
theorem isPolyDeltaDeformation_comm {K : Type*} [NormedField K]
    {n : ℕ} {δ : ℝ} {f g : K[X]} :
    IsPolyDeltaDeformation n δ f g ↔ IsPolyDeltaDeformation n δ g f := by
  simp only [isPolyDeltaDeformation_iff, norm_sub_rev]
  tauto

/-- The tolerance `δ` of a polynomial `δ`-deformation is positive. -/
theorem IsPolyDeltaDeformation.pos {K : Type*} [NormedField K]
    {n : ℕ} {δ : ℝ} {f g : K[X]} (h : IsPolyDeltaDeformation n δ f g) : 0 < δ :=
  h.2.2.pos

/-- Monotonicity of `IsPolyDeltaDeformation` in the tolerance `δ`. -/
theorem IsPolyDeltaDeformation.mono {K : Type*} [NormedField K]
    {n : ℕ} {δ δ' : ℝ} {f g : K[X]} (h : IsPolyDeltaDeformation n δ f g) (hδ : δ ≤ δ') :
    IsPolyDeltaDeformation n δ' f g :=
  ⟨h.1, h.2.1, h.2.2.mono hδ⟩

/-- The first polynomial in a polynomial `δ`-deformation is nonzero. -/
theorem IsPolyDeltaDeformation.ne_zero_left {K : Type*} [NormedField K]
    {n : ℕ} {δ : ℝ} {f g : K[X]} (h : IsPolyDeltaDeformation n δ f g) : f ≠ 0 :=
  ne_zero_of_coe_le_degree h.1.ge

/-- The second polynomial in a polynomial `δ`-deformation is nonzero. -/
theorem IsPolyDeltaDeformation.ne_zero_right {K : Type*} [NormedField K]
    {n : ℕ} {δ : ℝ} {f g : K[X]} (h : IsPolyDeltaDeformation n δ f g) : g ≠ 0 :=
  ne_zero_of_coe_le_degree h.2.1.ge

/-- The natural degree of the first polynomial in a degree-`n` `δ`-deformation is `n`. -/
theorem IsPolyDeltaDeformation.natDegree_left {K : Type*} [NormedField K]
    {n : ℕ} {δ : ℝ} {f g : K[X]} (h : IsPolyDeltaDeformation n δ f g) : f.natDegree = n :=
  natDegree_eq_of_degree_eq_some h.1

/-- The natural degree of the second polynomial in a degree-`n` `δ`-deformation is `n`. -/
theorem IsPolyDeltaDeformation.natDegree_right {K : Type*} [NormedField K]
    {n : ℕ} {δ : ℝ} {f g : K[X]} (h : IsPolyDeltaDeformation n δ f g) : g.natDegree = n :=
  natDegree_eq_of_degree_eq_some h.2.1

/-- Coefficient difference bound for `IsPolyDeltaDeformation` at indices `i ≤ n`. -/
theorem IsPolyDeltaDeformation.coeff_sub_norm_lt {K : Type*} [NormedField K]
    {n : ℕ} {δ : ℝ} {f g : K[X]} (h : IsPolyDeltaDeformation n δ f g)
    {i : ℕ} (hi : i ≤ n) : ‖g.coeff i - f.coeff i‖ < δ :=
  h.2.2.2 ⟨i, Nat.lt_succ_of_le hi⟩

/-- Coefficient difference bound for `IsPolyDeltaDeformation` at every natural index `i`. -/
theorem IsPolyDeltaDeformation.forall_coeff_sub_norm_lt {K : Type*} [NormedField K]
    {n : ℕ} {δ : ℝ} {f g : K[X]} (h : IsPolyDeltaDeformation n δ f g) (i : ℕ) :
    ‖g.coeff i - f.coeff i‖ < δ := by
  by_cases hi : i ≤ n
  · exact h.coeff_sub_norm_lt hi
  · have hgt : n < i := Nat.lt_of_not_le hi
    have hfi : f.coeff i = 0 :=
      coeff_eq_zero_of_degree_lt (h.1.trans_lt (WithBot.coe_lt_coe.mpr hgt))
    have hgi : g.coeff i = 0 :=
      coeff_eq_zero_of_degree_lt (h.2.1.trans_lt (WithBot.coe_lt_coe.mpr hgt))
    simpa [hfi, hgi] using h.pos

/-- Scaling both polynomials of a `δ`-deformation by a nonzero constant `c` gives a
`(‖c‖ * δ)`-deformation. -/
theorem IsPolyDeltaDeformation.C_mul {K : Type*} [NormedField K]
    {n : ℕ} {δ : ℝ} {f g : K[X]} (h : IsPolyDeltaDeformation n δ f g)
    {c : K} (hc : c ≠ 0) :
    IsPolyDeltaDeformation n (‖c‖ * δ) (C c * f) (C c * g) := by
  refine ⟨?_, ?_, mul_pos (norm_pos_iff.mpr hc) h.pos, fun i ↦ ?_⟩
  · rw [degree_C_mul hc, h.1]
  · rw [degree_C_mul hc, h.2.1]
  · dsimp only
    rw [coeff_C_mul, coeff_C_mul, ← mul_sub, norm_mul]
    exact mul_lt_mul_of_pos_left (h.2.2.2 i) (norm_pos_iff.mpr hc)

end PolyDeformation

/-! ### 3. Ball separation -/

section BallSeparation

open scoped Function

/-- Open balls of radius `ε` centered at points `ζ : ι → K` are pairwise disjoint whenever
`ε ≤ (1 / 2 : ℝ) * ‖ζ j - ζ k‖` for all `j ≠ k`. -/
theorem pairwiseDisjoint_ball_of_le_half_norm_sub {ι K : Type*} [SeminormedAddCommGroup K]
    {ζ : ι → K} {ε : ℝ}
    (hsep : ∀ j k, j ≠ k → ε ≤ (1 / 2 : ℝ) * ‖ζ j - ζ k‖) :
    Pairwise (Disjoint on fun j ↦ Metric.ball (ζ j) ε) := by
  intro j k hjk
  exact Metric.ball_disjoint_ball (by rw [dist_eq_norm]; linarith [hsep j k hjk])

/-- Open balls of radius `ε` around `l ≥ 2` points `ζ : Fin l → K` are pairwise disjoint
when `ε` is at most half the minimum pairwise distance `‖ζ p.1 - ζ p.2‖` over `p.1 < p.2`. -/
theorem pairwiseDisjoint_ball_of_le_half_min {K : Type*} [SeminormedAddCommGroup K]
    {l : ℕ} (hl : 2 ≤ l) {ζ : Fin l → K} {ε : ℝ}
    (hε_le : ε ≤ (1 / 2 : ℝ) *
      (Finset.univ.filter (fun p : Fin l × Fin l ↦ p.1 < p.2)).inf'
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_lt_one⟩⟩
        (fun p ↦ ‖ζ p.1 - ζ p.2‖)) :
    Pairwise (Disjoint on fun j ↦ Metric.ball (ζ j) ε) := by
  refine pairwiseDisjoint_ball_of_le_half_norm_sub fun j k hjk ↦ ?_
  have hle :
      (Finset.univ.filter (fun p : Fin l × Fin l ↦ p.1 < p.2)).inf'
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_lt_one⟩⟩
        (fun p ↦ ‖ζ p.1 - ζ p.2‖) ≤ ‖ζ j - ζ k‖ := by
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact Finset.inf'_le (fun p : Fin l × Fin l ↦ ‖ζ p.1 - ζ p.2‖)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, k), hlt⟩)
    · simpa [norm_sub_rev] using
        Finset.inf'_le (fun p : Fin l × Fin l ↦ ‖ζ p.1 - ζ p.2‖)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (k, j), hgt⟩)
  linarith

/-- Every polynomial over a normed field admits a radius `ε > 0` such that distinct roots are
separated by at least `2 * ε`. -/
theorem exists_eps_ball_separated {K : Type*} [NormedField K] (f : K[X]) :
    ∃ ε > 0, ∀ z ∈ f.roots, ∀ w ∈ f.roots, z ≠ w → 2 * ε ≤ ‖z - w‖ := by
  classical
  obtain ⟨ε, hε, -, hsep⟩ := TauCeti.exists_pos_closedBall_subset_and_lt_dist
    (T := f.roots.toFinset) (U := fun _ ↦ Set.univ) (fun _ _ ↦ Filter.univ_mem)
  refine ⟨ε, hε, fun z hz w hw hzw ↦ ?_⟩
  have hlt := hsep z (Multiset.mem_toFinset.mpr hz) w (Multiset.mem_toFinset.mpr hw) hzw
  rw [dist_eq_norm] at hlt
  exact hlt.le

end BallSeparation

/-! ### 4. Epsilon-aligned polynomials and matchings -/

section EpsAligned

/-- A polynomial `g` is `ε`-aligned to `f` when `0 < ε`, `f ≠ 0`, `g.degree = f.degree`, and
for every root `ζ` of `f`, the open ball `Metric.ball ζ ε` contains at least
`f.rootMultiplicity ζ` roots of `g`, counted with multiplicity. -/
def IsEpsAligned {K : Type*} [NormedField K] (ε : ℝ) (f g : K[X]) : Prop :=
  0 < ε ∧ f ≠ 0 ∧ g.degree = f.degree ∧
    ∀ ζ ∈ f.roots,
      f.rootMultiplicity ζ ≤
        @Multiset.countP K (· ∈ Metric.ball ζ ε) (fun _ ↦ Classical.propDecidable _) g.roots

/-- Unfolding lemma for `IsEpsAligned`. -/
theorem isEpsAligned_def {K : Type*} [NormedField K] (ε : ℝ) (f g : K[X]) :
    IsEpsAligned ε f g ↔
      0 < ε ∧ f ≠ 0 ∧ g.degree = f.degree ∧
        ∀ ζ ∈ f.roots,
          f.rootMultiplicity ζ ≤
            @Multiset.countP K (· ∈ Metric.ball ζ ε) (fun _ ↦ Classical.propDecidable _) g.roots :=
  Iff.rfl

/-- Characterization of `IsEpsAligned`. -/
theorem isEpsAligned_iff {K : Type*} [NormedField K] {ε : ℝ} {f g : K[X]} :
    IsEpsAligned ε f g ↔
      0 < ε ∧ f ≠ 0 ∧ g.degree = f.degree ∧
        ∀ ζ ∈ f.roots,
          f.rootMultiplicity ζ ≤
            @Multiset.countP K (· ∈ Metric.ball ζ ε) (fun _ ↦ Classical.propDecidable _) g.roots :=
  Iff.rfl

/-- The radius `ε` of an `ε`-alignment is positive. -/
theorem IsEpsAligned.pos {K : Type*} [NormedField K] {ε : ℝ} {f g : K[X]}
    (h : IsEpsAligned ε f g) : 0 < ε :=
  h.1

/-- The first polynomial in an `ε`-alignment is nonzero. -/
theorem IsEpsAligned.ne_zero_left {K : Type*} [NormedField K] {ε : ℝ} {f g : K[X]}
    (h : IsEpsAligned ε f g) : f ≠ 0 :=
  h.2.1

/-- The second polynomial in an `ε`-alignment is nonzero. -/
theorem IsEpsAligned.ne_zero_right {K : Type*} [NormedField K] {ε : ℝ} {f g : K[X]}
    (h : IsEpsAligned ε f g) : g ≠ 0 := by
  intro hg
  apply h.2.1
  rw [← degree_eq_bot, ← h.2.2.1, hg, degree_zero]

/-- Both polynomials in an `ε`-alignment have the same degree. -/
theorem IsEpsAligned.degree_eq {K : Type*} [NormedField K] {ε : ℝ} {f g : K[X]}
    (h : IsEpsAligned ε f g) : g.degree = f.degree :=
  h.2.2.1

private theorem countP_mono_pred {α : Type*} {p q : α → Prop}
    [DecidablePred p] [DecidablePred q] {s : Multiset α}
    (hpq : ∀ x ∈ s, p x → q x) :
    s.countP p ≤ s.countP q := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.countP_cons, Multiset.countP_cons]
    have ih' := ih fun x hx ↦ hpq x (Multiset.mem_cons_of_mem hx)
    split_ifs with hp hq
    · omega
    · exact absurd (hpq a (Multiset.mem_cons_self a s) hp) hq
    · omega
    · omega

/-- Monotonicity of `IsEpsAligned` in the radius `ε`. -/
theorem IsEpsAligned.mono {K : Type*} [NormedField K] {ε ε' : ℝ} {f g : K[X]}
    (h : IsEpsAligned ε f g) (hε : ε ≤ ε') : IsEpsAligned ε' f g := by
  refine ⟨lt_of_lt_of_le h.1 hε, h.2.1, h.2.2.1, fun ζ hζ ↦ ?_⟩
  refine (h.2.2.2 ζ hζ).trans ?_
  exact @countP_mono_pred K _ _ (fun _ ↦ Classical.propDecidable _)
    (fun _ ↦ Classical.propDecidable _) g.roots
    fun ω _ hω ↦ Metric.ball_subset_ball hε hω

/-- Every nonzero polynomial is `ε`-aligned to itself for any `ε > 0`. -/
theorem IsEpsAligned.refl {K : Type*} [NormedField K] {ε : ℝ} {f : K[X]}
    (hε : 0 < ε) (hf : f ≠ 0) : IsEpsAligned ε f f := by
  refine ⟨hε, hf, rfl, fun ζ _ ↦ ?_⟩
  classical
  rw [← count_roots]
  change f.roots.countP (ζ = ·) ≤
    @Multiset.countP K (· ∈ Metric.ball ζ ε) (fun _ ↦ Classical.propDecidable _) f.roots
  exact countP_mono_pred fun ω _ hω ↦ hω ▸ Metric.mem_ball_self hε

/-- Scaling the first polynomial by a nonzero constant preserves `ε`-alignment. -/
theorem isEpsAligned_C_mul_left_iff {K : Type*} [NormedField K] {ε : ℝ} {f g : K[X]}
    {c : K} (hc : c ≠ 0) :
    IsEpsAligned ε (C c * f) g ↔ IsEpsAligned ε f g := by
  simp only [isEpsAligned_iff, mul_ne_zero_iff, C_ne_zero.mpr hc, ne_eq, not_false_eq_true,
    true_and, degree_C_mul hc, roots_C_mul _ hc, rootMultiplicity_C_mul hc]

/-- Scaling the second polynomial by a nonzero constant preserves `ε`-alignment. -/
theorem isEpsAligned_C_mul_right_iff {K : Type*} [NormedField K] {ε : ℝ} {f g : K[X]}
    {c : K} (hc : c ≠ 0) :
    IsEpsAligned ε f (C c * g) ↔ IsEpsAligned ε f g := by
  simp only [isEpsAligned_iff, degree_C_mul hc, roots_C_mul _ hc]

/-- Scaling the first polynomial of an `ε`-aligned pair by a nonzero constant. -/
theorem IsEpsAligned.C_mul_left {K : Type*} [NormedField K] {ε : ℝ} {f g : K[X]}
    (h : IsEpsAligned ε f g) {c : K} (hc : c ≠ 0) :
    IsEpsAligned ε (C c * f) g :=
  (isEpsAligned_C_mul_left_iff hc).mpr h

/-- Scaling the second polynomial of an `ε`-aligned pair by a nonzero constant. -/
theorem IsEpsAligned.C_mul_right {K : Type*} [NormedField K] {ε : ℝ} {f g : K[X]}
    (h : IsEpsAligned ε f g) {c : K} (hc : c ≠ 0) :
    IsEpsAligned ε f (C c * g) :=
  (isEpsAligned_C_mul_right_iff hc).mpr h

/-- Dividing out a linear factor `X - C ω` adjusts the root count in `Metric.ball ζ ε` by `1`
if `ω ∈ Metric.ball ζ ε` and by `0` otherwise. -/
theorem countP_mem_ball_mul_X_sub_C {K : Type*} [NormedField K]
    {g gHat : K[X]} {ω ζ : K} {ε : ℝ} (hg : g ≠ 0) (hmul : g = (X - C ω) * gHat) :
    @Multiset.countP K (· ∈ Metric.ball ζ ε) (fun _ ↦ Classical.propDecidable _) g.roots =
      @Multiset.countP K (· ∈ Metric.ball ζ ε) (fun _ ↦ Classical.propDecidable _) gHat.roots +
        @ite ℕ (ω ∈ Metric.ball ζ ε) (Classical.propDecidable _) 1 0 := by
  have hgHat : gHat ≠ 0 := right_ne_zero_of_mul (hmul ▸ hg)
  rw [hmul, roots_mul (mul_ne_zero (X_sub_C_ne_zero ω) hgHat), roots_X_sub_C,
    Multiset.singleton_add]
  exact @Multiset.countP_cons K (· ∈ Metric.ball ζ ε)
    (fun _ ↦ Classical.propDecidable _) ω gHat.roots

private theorem sum_countP_mem_ball_le_card {K : Type*} [SeminormedAddCommGroup K]
    {ε : ℝ} (s : Finset K)
    (hdisj : ∀ z ∈ s, ∀ w ∈ s, z ≠ w → Disjoint (Metric.ball z ε) (Metric.ball w ε))
    (m : Multiset K) :
    ∑ ζ ∈ s, @Multiset.countP K (· ∈ Metric.ball ζ ε) (fun _ ↦ Classical.propDecidable _) m ≤
      m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp_rw [@Multiset.countP_cons K (· ∈ Metric.ball _ ε) (fun _ ↦ Classical.propDecidable _) a m,
      Finset.sum_add_distrib, Multiset.card_cons]
    have hle1 :
        ∑ ζ ∈ s, @ite ℕ (a ∈ Metric.ball ζ ε) (Classical.propDecidable _) 1 0 ≤ 1 := by
      classical
      calc
        ∑ ζ ∈ s, @ite ℕ (a ∈ Metric.ball ζ ε) (Classical.propDecidable _) 1 0
          = ∑ ζ ∈ s, if a ∈ Metric.ball ζ ε then 1 else 0 := by
            refine Finset.sum_congr rfl fun ζ _ ↦ ?_
            split_ifs <;> rfl
        _ = (s.filter fun ζ ↦ a ∈ Metric.ball ζ ε).card := (Finset.card_filter _ _).symm
        _ ≤ 1 := by
          refine Finset.card_le_one.mpr fun z hz w hw ↦ ?_
          rw [Finset.mem_filter] at hz hw
          by_contra hzw
          exact (Set.disjoint_left.mp (hdisj z hz.1 w hw.1 hzw)) hz.2 hw.2
    omega

private theorem ball_disjoint_of_two_mul_le_norm {K : Type*} [SeminormedAddCommGroup K]
    {ε : ℝ} {z w : K} (h : 2 * ε ≤ ‖z - w‖) :
    Disjoint (Metric.ball z ε) (Metric.ball w ε) :=
  Metric.ball_disjoint_ball (by rw [dist_eq_norm]; linarith)

private theorem forall_countP_eq_of_isEpsAligned {K : Type*} [NormedField K] [IsAlgClosed K]
    [DecidableEq K] {ε : ℝ} {f g : K[X]} (h : IsEpsAligned ε f g)
    (hsep : ∀ z ∈ f.roots, ∀ w ∈ f.roots, z ≠ w → 2 * ε ≤ ‖z - w‖) :
    (∀ ζ ∈ f.roots,
      @Multiset.countP K (· ∈ Metric.ball ζ ε) (fun _ ↦ Classical.propDecidable _) g.roots =
        f.rootMultiplicity ζ) ∧
    (∑ ζ ∈ f.roots.toFinset,
      @Multiset.countP K (· ∈ Metric.ball ζ ε) (fun _ ↦ Classical.propDecidable _) g.roots =
        g.roots.card) := by
  have hcard : f.roots.card = g.roots.card := by
    rw [← (IsAlgClosed.splits f).natDegree_eq_card_roots,
      ← (IsAlgClosed.splits g).natDegree_eq_card_roots,
      natDegree_eq_of_degree_eq h.2.2.1.symm]
  have hsum_f :
      ∑ ζ ∈ f.roots.toFinset, f.rootMultiplicity ζ = f.roots.card := by
    simp_rw [← count_roots]
    exact Multiset.sum_count_eq_card (fun _ hmem ↦ Multiset.mem_toFinset.mpr hmem)
  have hsum_g_le :
      ∑ ζ ∈ f.roots.toFinset,
        @Multiset.countP K (· ∈ Metric.ball ζ ε) (fun _ ↦ Classical.propDecidable _) g.roots ≤
          g.roots.card := by
    refine sum_countP_mem_ball_le_card f.roots.toFinset (fun z hz w hw hzw ↦ ?_) g.roots
    exact ball_disjoint_of_two_mul_le_norm
      (hsep z (Multiset.mem_toFinset.mp hz) w (Multiset.mem_toFinset.mp hw) hzw)
  have hle_sum :
      ∑ ζ ∈ f.roots.toFinset, f.rootMultiplicity ζ ≤
        ∑ ζ ∈ f.roots.toFinset,
          @Multiset.countP K (· ∈ Metric.ball ζ ε) (fun _ ↦ Classical.propDecidable _) g.roots :=
    Finset.sum_le_sum fun ζ hζ ↦ h.2.2.2 ζ (Multiset.mem_toFinset.mp hζ)
  have hsum_eq :
      ∑ ζ ∈ f.roots.toFinset,
        @Multiset.countP K (· ∈ Metric.ball ζ ε) (fun _ ↦ Classical.propDecidable _) g.roots =
          ∑ ζ ∈ f.roots.toFinset, f.rootMultiplicity ζ :=
    le_antisymm (hsum_g_le.trans (hsum_f.trans hcard).ge) hle_sum
  have h_eq := (Finset.sum_eq_sum_iff_of_le
    (fun ζ hζ ↦ h.2.2.2 ζ (Multiset.mem_toFinset.mp hζ))).mp hsum_eq.symm
  refine ⟨fun ζ hζ ↦ (h_eq ζ (Multiset.mem_toFinset.mpr hζ)).symm,
    hsum_eq.trans (hsum_f.trans hcard)⟩

/-- When the `ε`-balls around distinct roots of `f` are pairwise disjoint, `g` is `ε`-aligned
to `f` if and only if each such ball contains exactly `f.rootMultiplicity ζ` roots of `g`. -/
theorem isEpsAligned_iff_forall_countP_eq_of_separated {K : Type*} [NormedField K] [IsAlgClosed K]
    {ε : ℝ} {f g : K[X]} (hε : 0 < ε) (hf : f ≠ 0) (hdeg : g.degree = f.degree)
    (hsep : ∀ z ∈ f.roots, ∀ w ∈ f.roots, z ≠ w → 2 * ε ≤ ‖z - w‖) :
    IsEpsAligned ε f g ↔
      ∀ ζ ∈ f.roots,
        @Multiset.countP K (· ∈ Metric.ball ζ ε) (fun _ ↦ Classical.propDecidable _) g.roots =
          f.rootMultiplicity ζ := by
  classical
  refine ⟨fun h ↦ (forall_countP_eq_of_isEpsAligned h hsep).1,
    fun heq ↦ ⟨hε, hf, hdeg, fun ζ hζ ↦ (heq ζ hζ).ge⟩⟩

/-- When the `ε`-balls around distinct roots of `f` are pairwise disjoint and `g` is `ε`-aligned
to `f`, every root of `g` belongs to `Metric.ball ζ ε` for a unique `ζ ∈ f.roots`. -/
theorem IsEpsAligned.existsUnique_ball_of_mem_roots {K : Type*} [NormedField K] [IsAlgClosed K]
    {ε : ℝ} {f g : K[X]} (h : IsEpsAligned ε f g)
    (hsep : ∀ z ∈ f.roots, ∀ w ∈ f.roots, z ≠ w → 2 * ε ≤ ‖z - w‖)
    {ω : K} (hω : ω ∈ g.roots) :
    ∃! ζ, ζ ∈ f.roots ∧ ω ∈ Metric.ball ζ ε := by
  classical
  have hsum_eq :
      ∑ ζ ∈ f.roots.toFinset,
        @Multiset.countP K (· ∈ Metric.ball ζ ε) (fun _ ↦ Classical.propDecidable _) g.roots =
          g.roots.card :=
    (forall_countP_eq_of_isEpsAligned h hsep).2
  have hex : ∃ ζ ∈ f.roots.toFinset, ω ∈ Metric.ball ζ ε := by
    by_contra hnone
    push Not at hnone
    obtain ⟨m', hm'⟩ := Multiset.exists_cons_of_mem hω
    have hcount_eq : ∀ ζ ∈ f.roots.toFinset,
        @Multiset.countP K (· ∈ Metric.ball ζ ε) (fun _ ↦ Classical.propDecidable _) g.roots =
          @Multiset.countP K (· ∈ Metric.ball ζ ε) (fun _ ↦ Classical.propDecidable _) m' := by
      intro ζ hζ
      rw [hm']
      exact @Multiset.countP_cons_of_neg K (· ∈ Metric.ball ζ ε)
        (fun _ ↦ Classical.propDecidable _) ω m' (hnone ζ hζ)
    have hle :
        ∑ ζ ∈ f.roots.toFinset,
          @Multiset.countP K (· ∈ Metric.ball ζ ε) (fun _ ↦ Classical.propDecidable _) m' ≤
            m'.card := by
      refine sum_countP_mem_ball_le_card f.roots.toFinset (fun z hz w hw hzw ↦ ?_) m'
      exact ball_disjoint_of_two_mul_le_norm
        (hsep z (Multiset.mem_toFinset.mp hz) w (Multiset.mem_toFinset.mp hw) hzw)
    rw [← Finset.sum_congr rfl hcount_eq, hsum_eq, hm', Multiset.card_cons] at hle
    omega
  obtain ⟨ζ, hζ, hωζ⟩ := hex
  have hζ' : ζ ∈ f.roots := Multiset.mem_toFinset.mp hζ
  refine ⟨ζ, ⟨hζ', hωζ⟩, fun ζ' ⟨hζ'mem, hωζ'⟩ ↦ ?_⟩
  by_contra hne
  have hdisj := ball_disjoint_of_two_mul_le_norm (hsep ζ' hζ'mem ζ hζ' hne)
  exact Set.disjoint_left.mp hdisj hωζ' hωζ

/-- Under ball separation, `IsEpsAligned ε f g` is equivalent to `Multiset.Rel` for the distance
relation `‖z - w‖ < ε` on the root multisets. -/
theorem isEpsAligned_iff_rel_roots_of_separated {K : Type*} [NormedField K] [IsAlgClosed K]
    {ε : ℝ} {f g : K[X]} (hε : 0 < ε) (hf : f ≠ 0) (hdeg : g.degree = f.degree)
    (hsep : ∀ z ∈ f.roots, ∀ w ∈ f.roots, z ≠ w → 2 * ε ≤ ‖z - w‖) :
    IsEpsAligned ε f g ↔ f.roots.Rel (fun z w ↦ ‖z - w‖ < ε) g.roots := by
  classical
  rw [Polynomial.rel_roots_iff_countP_roots_mem_ball hsep]
  refine ⟨fun h ↦ ⟨fun ζ hζ ↦ ?_, fun ω hω ↦ ?_⟩, fun ⟨hcount, _⟩ ↦ ?_⟩
  · simpa using (isEpsAligned_iff_forall_countP_eq_of_separated hε hf hdeg hsep).mp h ζ hζ
  · obtain ⟨ζ, ⟨hζ, hωζ⟩, -⟩ := h.existsUnique_ball_of_mem_roots hsep hω
    exact ⟨ζ, hζ, by simpa [Metric.mem_ball, dist_eq_norm] using hωζ⟩
  · refine (isEpsAligned_iff_forall_countP_eq_of_separated hε hf hdeg hsep).mpr fun ζ hζ ↦ ?_
    simpa using hcount ζ hζ

/-- Any `ε`-aligned pair of degree-`n` polynomials with separated `f`-roots admits a permutation
of any given root enumerations `ζ` and `ω` making `ω ∘ σ` an `ε`-deformation of `ζ`. -/
theorem IsEpsAligned.exists_perm_isSeqDeltaDeformation_of_separated
    {K : Type*} [NormedField K] [IsAlgClosed K]
    {n : ℕ} {ε : ℝ} {f g : K[X]} (h : IsEpsAligned ε f g)
    (hfdeg : f.degree = (n : WithBot ℕ)) (hgdeg : g.degree = (n : WithBot ℕ))
    {ζ ω : Fin n → K}
    (hζ : f.roots = Finset.univ.val.map ζ) (hω : g.roots = Finset.univ.val.map ω)
    (hsep : ∀ z ∈ f.roots, ∀ w ∈ f.roots, z ≠ w → 2 * ε ≤ ‖z - w‖) :
    ∃ σ : Equiv.Perm (Fin n), IsSeqDeltaDeformation ε ζ (ω ∘ σ) := by
  have hrel : f.roots.Rel (fun z w ↦ ‖z - w‖ < ε) g.roots :=
    (isEpsAligned_iff_rel_roots_of_separated h.pos
      (ne_zero_of_coe_le_degree hfdeg.ge) (hgdeg.trans hfdeg.symm) hsep).mp h
  obtain ⟨m, a, b, hfa, hgb, hab⟩ := Multiset.rel_iff_exists_fin.mp hrel
  have hm : m = n := by
    have hcard := congrArg Multiset.card (hfa.symm.trans hζ)
    simpa using hcard
  subst hm
  obtain ⟨τ₁, hτ₁⟩ := Function.exists_perm_of_map_univ_eq (hζ.symm.trans hfa)
  obtain ⟨τ₂, hτ₂⟩ := Function.exists_perm_of_map_univ_eq (hgb.symm.trans hω)
  refine ⟨τ₂ * τ₁, h.pos, fun i ↦ ?_⟩
  have hτ₁i : a (τ₁ i) = ζ i := congrFun hτ₁ i
  have hτ₂i : ω (τ₂ (τ₁ i)) = b (τ₁ i) := congrFun hτ₂ (τ₁ i)
  rw [Function.comp_apply, Equiv.Perm.mul_apply, hτ₂i, ← hτ₁i, norm_sub_rev]
  exact hab (τ₁ i)

/-- Every polynomial of degree `(n : WithBot ℕ)` over an algebraically closed field admits a
root enumeration indexed by `Fin n`. -/
theorem exists_isRootEnumeration_of_degree_eq {K : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} {f : K[X]} (hf : f.degree = (n : WithBot ℕ)) :
    ∃ ζ : Fin n → K, f.roots = Finset.univ.val.map ζ := by
  have hdeg : (f.map (algebraMap K K)).natDegree = Fintype.card (Fin n) := by
    simpa using natDegree_eq_of_degree_eq_some hf
  obtain ⟨ζ, hζ⟩ := (Polynomial.exists_isRootEnumeration_iff_splits hdeg).mpr (IsAlgClosed.splits _)
  exact ⟨ζ, by simpa [Polynomial.isRootEnumeration_iff] using hζ⟩

/-- If `K` is algebraically closed and `v` is a real absolute value on `K`, then `WithAbs v`
is algebraically closed. -/
theorem isAlgClosed_withAbs {K : Type*} [Field K] [IsAlgClosed K]
    (v : AbsoluteValue K ℝ) : IsAlgClosed (WithAbs v) :=
  IsAlgClosed.of_ringEquiv K (WithAbs v) (WithAbs.equiv v).symm

end EpsAligned

end Papers.arxiv_2206_13013
