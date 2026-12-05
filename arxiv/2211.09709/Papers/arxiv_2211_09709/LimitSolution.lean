module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyeong Min Kim, "Toy model of particle
   scattering theory", arXiv:2211.09709 (v1), https://arxiv.org/abs/2211.09709. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09709.PerturbationApprox
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Contour.Residue.Theorem

/-!
# General Multiplicity Solution via Perturbation Limit (Section 6.2.1)

Formalization of Section 6.2.1 (*"Taking the limit of the approximation method"*, Eq. 6.3) of
Kyeong Min Kim, *"Toy model of particle scattering theory"*, `arXiv:2211.09709v1` (2022), deriving
the closed-form combinatorial solution for `scatteringWinProb` with arbitrary particle-speed
multiplicities by taking the `ε → 0⁺` limit of the Section 6.1 perturbation formula. All results
are proved under standard Lean axioms.

## Main declarations

- **Signed multiplicities and combination index set**: `combinedSignedMult`,
  `totalCollisionsMinusOne`, `totalCollisionsMinusOne_add_one`, `signedMultRange`, `HSet`.
- **Closed-form multiplicity formula and convergence**: `limitSolutionGroupTerm`,
  `limitSolutionRHS`, `tendsto_perturbedDistinctGroupTerm_eq_limitSolutionGroup`,
  `limitSolution_eq_scatteringWinProb`.
- **Distinct-speed specialization and concrete benchmarks**: `limitSolutionRHS_of_distinct_A`,
  `limitSolutionRHS_of_distinct`, `limitSolutionRHS_example_two_one`,
  `limitSolutionRHS_example_two_one_mixed`.

## Source correspondence

- Section 6.2.1, combined parameters $a_{m+j} = -b_j$, $x_{m+j} = -y_j$,
  $c = \sum_{k=1}^m x_k + \sum_{j=1}^n y_j - 1$, and $\mathcal{H}_{i,q}$: `unifiedSpeed`
  (imported from `ResidueApplications`), `combinedSignedMult`, `totalCollisionsMinusOne`,
  `signedMultRange`, `HSet`.
- Section 6.2.1, Eq. (6.3): `limitSolutionGroupTerm`, `limitSolutionRHS`,
  `tendsto_perturbedDistinctGroupTerm_eq_limitSolutionGroup`,
  `limitSolution_eq_scatteringWinProb`.
- Section 6.2.1, concluding remark reducing Eq. (6.3) to Eq. (5.3) in the distinct case:
  `limitSolutionRHS_of_distinct_A`, `limitSolutionRHS_of_distinct`.

## Formalization Notes

None (in Section 6.2.1, the display defining $c$ prints $\sum^{j=1}_{n} y_j$ for the standard
sum $\sum_{j=1}^{n} y_j$, formalized as `totalCollisionsMinusOne`).
-/

public section

open Complex Metric MeasureTheory Filter Topology
open scoped Real

namespace Papers.arxiv_2211_09709

noncomputable section

/-! ### Combined Multiplicity Arrays, `HSet`, and Closed-Form Multiplicity Formula -/

/-- Combined signed-multiplicity vector `(x_1, ..., x_m, -y_1, ..., -y_n)` of length `m + n`
assigning `+x_i` to type-`A` speed groups and `-y_j` to type-`B` speed groups. -/
def combinedSignedMult {m n : ℕ} (x : Fin m → ℕ) (y : Fin n → ℕ) : Fin (m + n) → ℤ :=
  Fin.addCases (fun i => (x i : ℤ)) (fun j => -(y j : ℤ))

/-- Definitional equation for `combinedSignedMult`. -/
theorem combinedSignedMult_def {m n : ℕ} (x : Fin m → ℕ) (y : Fin n → ℕ) :
    combinedSignedMult x y = Fin.addCases (fun i => (x i : ℤ)) (fun j => -(y j : ℤ)) := by
  ext k; simp [combinedSignedMult]

/-- Evaluation of `combinedSignedMult` on the first `m` indices (`+(x i)`). -/
@[simp]
theorem combinedSignedMult_castAdd {m n : ℕ} (x : Fin m → ℕ) (y : Fin n → ℕ) (i : Fin m) :
    combinedSignedMult x y (Fin.castAdd n i) = (x i : ℤ) := by
  simp [combinedSignedMult_def]

/-- Evaluation of `combinedSignedMult` on the last `n` indices (`-(y j)`). -/
@[simp]
theorem combinedSignedMult_natAdd {m n : ℕ} (x : Fin m → ℕ) (y : Fin n → ℕ) (j : Fin n) :
    combinedSignedMult x y (Fin.natAdd m j) = -(y j : ℤ) := by
  simp [combinedSignedMult_def]

/-- Total particle count minus one, `(∑ i, x i) + (∑ j, y j) - 1`. -/
def totalCollisionsMinusOne {m n : ℕ} (x : Fin m → ℕ) (y : Fin n → ℕ) : ℕ :=
  (∑ i : Fin m, x i) + (∑ j : Fin n, y j) - 1

/-- Definitional equation for `totalCollisionsMinusOne`. -/
theorem totalCollisionsMinusOne_def {m n : ℕ} (x : Fin m → ℕ) (y : Fin n → ℕ) :
    totalCollisionsMinusOne x y = (∑ i : Fin m, x i) + (∑ j : Fin n, y j) - 1 := by
  rw [totalCollisionsMinusOne]

/-- When `0 < m` and every type-`A` group has multiplicity at least `1`, adding `1` to
`totalCollisionsMinusOne x y` recovers the total particle count. -/
theorem totalCollisionsMinusOne_add_one {m n : ℕ} (hm : 0 < m)
    {x : Fin m → ℕ} (hx : ∀ i, 1 ≤ x i) (y : Fin n → ℕ) :
    totalCollisionsMinusOne x y + 1 = (∑ i : Fin m, x i) + (∑ j : Fin n, y j) := by
  rw [totalCollisionsMinusOne_def]
  have i₀ : Fin m := ⟨0, hm⟩
  have hx0 : 1 ≤ ∑ i : Fin m, x i :=
    (hx i₀).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀))
  omega

/-- Signed integer index range `{ s ∈ ℤ | 1 ≤ s ≤ z } ∪ { s ∈ ℤ | z ≤ s ≤ -1 }`. -/
def signedMultRange (z : ℤ) : Finset ℤ :=
  Finset.Icc 1 z ∪ Finset.Icc z (-1)

/-- Definitional equation for `signedMultRange`. -/
theorem signedMultRange_def (z : ℤ) :
    signedMultRange z = Finset.Icc 1 z ∪ Finset.Icc z (-1) := by
  rw [signedMultRange]

/-- Membership characterization for `signedMultRange`. -/
@[simp]
theorem mem_signedMultRange (z s : ℤ) :
    s ∈ signedMultRange z ↔ (1 ≤ s ∧ s ≤ z) ∨ (z ≤ s ∧ s ≤ -1) := by
  rw [signedMultRange_def, Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]

private lemma signedMultRange_natCast (N : ℕ) :
    signedMultRange (N : ℤ) = Finset.Icc (1 : ℤ) (N : ℤ) := by
  rw [signedMultRange_def]
  have h : Finset.Icc (N : ℤ) (-1) = ∅ := Finset.Icc_eq_empty (by omega)
  rw [h, Finset.union_empty]

private lemma signedMultRange_neg_natCast (N : ℕ) :
    signedMultRange (-(N : ℤ)) = Finset.Icc (-(N : ℤ)) (-1) := by
  rw [signedMultRange_def]
  have h : Finset.Icc (1 : ℤ) (-(N : ℤ)) = ∅ := Finset.Icc_eq_empty (by omega)
  rw [h, Finset.empty_union]

private lemma card_signedMultRange (z : ℤ) : (signedMultRange z).card = z.natAbs := by
  rcases Int.eq_nat_or_neg z with ⟨N, rfl | rfl⟩
  · rw [signedMultRange_natCast, Int.card_Icc]; simp
  · rw [signedMultRange_neg_natCast, Int.card_Icc]; omega

/-- Finite set of index triples `(k, q'', s)` with `k ≠ Fin.castAdd n i`, `1 ≤ q'' ≤ x i`,
`q'' ≠ q`, `(q'' : ℤ) ≠ s`, and `s ∈ signedMultRange (combinedSignedMult x y k)`. -/
def HSet {m n : ℕ} (x : Fin m → ℕ) (y : Fin n → ℕ) (i : Fin m) (q : ℕ) :
    Finset (Fin (m + n) × ℕ × ℤ) :=
  ((Finset.univ.erase (Fin.castAdd n i)) ×ˢ
    ((Finset.Icc 1 (x i)).erase q) ×ˢ
    Finset.Icc (-((Finset.univ.sup y : ℕ) : ℤ)) ((Finset.univ.sup x : ℕ) : ℤ)).filter
    fun p => (p.2.1 : ℤ) ≠ p.2.2 ∧ p.2.2 ∈ signedMultRange (combinedSignedMult x y p.1)

/-- Definitional equation for `HSet`. -/
theorem HSet_def {m n : ℕ} (x : Fin m → ℕ) (y : Fin n → ℕ) (i : Fin m) (q : ℕ) :
    HSet x y i q =
      ((Finset.univ.erase (Fin.castAdd n i)) ×ˢ
        ((Finset.Icc 1 (x i)).erase q) ×ˢ
        Finset.Icc (-((Finset.univ.sup y : ℕ) : ℤ)) ((Finset.univ.sup x : ℕ) : ℤ)).filter
        fun p => (p.2.1 : ℤ) ≠ p.2.2 ∧ p.2.2 ∈ signedMultRange (combinedSignedMult x y p.1) := by
  rw [HSet]

private lemma signedMultRange_subset_box {m n : ℕ} (x : Fin m → ℕ) (y : Fin n → ℕ)
    (k : Fin (m + n)) :
    signedMultRange (combinedSignedMult x y k) ⊆
      Finset.Icc (-((Finset.univ.sup y : ℕ) : ℤ)) ((Finset.univ.sup x : ℕ) : ℤ) := by
  intro s hs
  rw [Finset.mem_Icc]
  rw [mem_signedMultRange] at hs
  induction k using Fin.addCases with
  | left k' =>
      rw [combinedSignedMult_castAdd] at hs
      have hle : (x k' : ℤ) ≤ ((Finset.univ.sup x : ℕ) : ℤ) := by
        exact_mod_cast Finset.le_sup (f := x) (Finset.mem_univ k')
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  | right j =>
      rw [combinedSignedMult_natAdd] at hs
      have hle : (y j : ℤ) ≤ ((Finset.univ.sup y : ℕ) : ℤ) := by
        exact_mod_cast Finset.le_sup (f := y) (Finset.mem_univ j)
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- Membership characterization for `HSet x y i q`. -/
@[simp]
theorem mem_HSet {m n : ℕ} (x : Fin m → ℕ) (y : Fin n → ℕ) (i : Fin m) (q : ℕ)
    (p : Fin (m + n) × ℕ × ℤ) :
    p ∈ HSet x y i q ↔
      p.1 ≠ Fin.castAdd n i ∧
      (1 ≤ p.2.1 ∧ p.2.1 ≤ x i ∧ p.2.1 ≠ q ∧ (p.2.1 : ℤ) ≠ p.2.2) ∧
      ((1 ≤ p.2.2 ∧ p.2.2 ≤ combinedSignedMult x y p.1) ∨
        (combinedSignedMult x y p.1 ≤ p.2.2 ∧ p.2.2 ≤ -1)) := by
  rw [HSet_def, Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_erase,
    Finset.mem_erase, Finset.mem_Icc, Finset.mem_Icc, mem_signedMultRange]
  constructor
  · rintro ⟨⟨⟨hk, _⟩, ⟨hqne, hq1, hqx⟩, _⟩, hqs, hrange⟩
    exact ⟨hk, ⟨hq1, hqx, hqne, hqs⟩, hrange⟩
  · rintro ⟨hk, ⟨hq1, hqx, hqne, hqs⟩, hrange⟩
    have hmem : p.2.2 ∈ signedMultRange (combinedSignedMult x y p.1) :=
      (mem_signedMultRange _ _).mpr hrange
    have hbox := Finset.mem_Icc.mp (signedMultRange_subset_box x y p.1 hmem)
    exact ⟨⟨⟨hk, Finset.mem_univ _⟩, ⟨hqne, hq1, hqx⟩, hbox⟩, hqs, hrange⟩

/-- Contribution of the `i`-th type-`A` speed group to the closed-form general multiplicity
formula for `scatteringWinProb`. -/
def limitSolutionGroupTerm {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (i : Fin m) : ℝ :=
  (1 / (((x i - 1).factorial : ℝ) *
    ∏ k ∈ Finset.univ.erase (Fin.castAdd n i),
      (unifiedSpeed a b (Fin.castAdd n i) - unifiedSpeed a b k) ^
        (combinedSignedMult x y k).natAbs)) *
  ∑ q ∈ Finset.Icc 1 (x i),
    ∑ w ∈ Finset.range (x i),
      (Nat.choose (totalCollisionsMinusOne x y) w : ℝ) *
        (a i) ^ (totalCollisionsMinusOne x y - w) * (q : ℝ) ^ w *
        (-1 : ℝ) ^ (x i - q) * (Nat.choose (x i - 1) (q - 1) : ℝ) *
        ∑ S ∈ (HSet x y i q).powersetCard (x i - 1 - w),
          ∏ p ∈ S,
            ((p.2.1 : ℝ) - p.2.2) /
              (unifiedSpeed a b (Fin.castAdd n i) - unifiedSpeed a b p.1)

/-- Definitional equation for `limitSolutionGroupTerm`. -/
theorem limitSolutionGroupTerm_def {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (i : Fin m) :
    limitSolutionGroupTerm a x b y i =
      (1 / (((x i - 1).factorial : ℝ) *
        ∏ k ∈ Finset.univ.erase (Fin.castAdd n i),
          (unifiedSpeed a b (Fin.castAdd n i) - unifiedSpeed a b k) ^
            (combinedSignedMult x y k).natAbs)) *
      ∑ q ∈ Finset.Icc 1 (x i),
        ∑ w ∈ Finset.range (x i),
          (Nat.choose (totalCollisionsMinusOne x y) w : ℝ) *
            (a i) ^ (totalCollisionsMinusOne x y - w) * (q : ℝ) ^ w *
            (-1 : ℝ) ^ (x i - q) * (Nat.choose (x i - 1) (q - 1) : ℝ) *
            ∑ S ∈ (HSet x y i q).powersetCard (x i - 1 - w),
              ∏ p ∈ S,
                ((p.2.1 : ℝ) - p.2.2) /
                  (unifiedSpeed a b (Fin.castAdd n i) - unifiedSpeed a b p.1) := by
  rw [limitSolutionGroupTerm]

/-- Closed-form combinatorial expression for the type-`A` win probability with group speeds
`a`, `b` and multiplicities `x`, `y`, obtained as the `ε → 0⁺` limit of the perturbed distinct
formula. -/
def limitSolutionRHS {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) : ℝ :=
  ∑ i : Fin m,
    (1 / (((x i - 1).factorial : ℝ) *
      ∏ k ∈ Finset.univ.erase (Fin.castAdd n i),
        (unifiedSpeed a b (Fin.castAdd n i) - unifiedSpeed a b k) ^
          (combinedSignedMult x y k).natAbs)) *
    ∑ q ∈ Finset.Icc 1 (x i),
      ∑ w ∈ Finset.range (x i),
        (Nat.choose (totalCollisionsMinusOne x y) w : ℝ) *
          (a i) ^ (totalCollisionsMinusOne x y - w) * (q : ℝ) ^ w *
          (-1 : ℝ) ^ (x i - q) * (Nat.choose (x i - 1) (q - 1) : ℝ) *
          ∑ S ∈ (HSet x y i q).powersetCard (x i - 1 - w),
            ∏ p ∈ S,
              ((p.2.1 : ℝ) - p.2.2) /
                (unifiedSpeed a b (Fin.castAdd n i) - unifiedSpeed a b p.1)

/-- Definitional equation for `limitSolutionRHS`. -/
theorem limitSolutionRHS_def {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) :
    limitSolutionRHS a x b y =
      ∑ i : Fin m,
        (1 / (((x i - 1).factorial : ℝ) *
          ∏ k ∈ Finset.univ.erase (Fin.castAdd n i),
            (unifiedSpeed a b (Fin.castAdd n i) - unifiedSpeed a b k) ^
              (combinedSignedMult x y k).natAbs)) *
        ∑ q ∈ Finset.Icc 1 (x i),
          ∑ w ∈ Finset.range (x i),
            (Nat.choose (totalCollisionsMinusOne x y) w : ℝ) *
              (a i) ^ (totalCollisionsMinusOne x y - w) * (q : ℝ) ^ w *
              (-1 : ℝ) ^ (x i - q) * (Nat.choose (x i - 1) (q - 1) : ℝ) *
              ∑ S ∈ (HSet x y i q).powersetCard (x i - 1 - w),
                ∏ p ∈ S,
                  ((p.2.1 : ℝ) - p.2.2) /
                    (unifiedSpeed a b (Fin.castAdd n i) - unifiedSpeed a b p.1) := by
  rw [limitSolutionRHS]

/-- Decomposition of `limitSolutionRHS` as the sum of `limitSolutionGroupTerm` over `i : Fin m`. -/
theorem limitSolutionRHS_eq_sum_groupTerm {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) :
    limitSolutionRHS a x b y = ∑ i : Fin m, limitSolutionGroupTerm a x b y i := by
  rw [limitSolutionRHS_def]
  exact Finset.sum_congr rfl fun i _ => (limitSolutionGroupTerm_def a x b y i).symm

/-! ### Local Separating Contours and Convergence of Each Perturbed Speed-Group Term -/

private def localPoleRadius {m : ℕ} (a : Fin m → ℝ) (i : Fin m) : ℝ :=
  if h : (Finset.univ.erase i).Nonempty then
    (1 / 2) * min (a i)⁻¹ ((Finset.univ.erase i).inf' h fun k => |(a i)⁻¹ - (a k)⁻¹|)
  else
    (1 / 2) * (a i)⁻¹

private lemma localPoleRadius_pos {m : ℕ} {a : Fin m → ℝ}
    (ha : ∀ k, 0 < a k) (ha_inj : Function.Injective a) (i : Fin m) :
    0 < localPoleRadius a i := by
  rw [localPoleRadius]
  split_ifs with h
  · refine mul_pos (by norm_num) (lt_min (inv_pos.mpr (ha i)) ?_)
    obtain ⟨k₀, hk₀, hk₀_eq⟩ := Finset.exists_mem_eq_inf' h fun k => |(a i)⁻¹ - (a k)⁻¹|
    rw [hk₀_eq]
    have hik : i ≠ k₀ := (Finset.mem_erase.mp hk₀).1.symm
    exact abs_pos.mpr (sub_ne_zero.mpr (fun heq => hik (ha_inj (inv_injective heq))))
  · exact mul_pos (by norm_num) (inv_pos.mpr (ha i))

private lemma localPoleRadius_le_half_inv {m : ℕ} (a : Fin m → ℝ) (i : Fin m) :
    localPoleRadius a i ≤ (1 / 2) * (a i)⁻¹ := by
  rw [localPoleRadius]
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  · exact le_rfl

private lemma localPoleRadius_zero_notMem {m : ℕ} {a : Fin m → ℝ}
    (ha : ∀ k, 0 < a k) (i : Fin m) :
    (0 : ℂ) ∉ Metric.closedBall (a i : ℂ)⁻¹ (localPoleRadius a i) := by
  rw [Metric.mem_closedBall, not_le, dist_zero_left, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (ha i)]
  have h1 := localPoleRadius_le_half_inv a i
  have h2 : 0 < (a i)⁻¹ := inv_pos.mpr (ha i)
  linarith

private lemma localPoleRadius_otherA_notMem {m : ℕ} {a : Fin m → ℝ}
    (ha_inj : Function.Injective a) (i k : Fin m) (hki : k ≠ i) :
    (a k : ℂ)⁻¹ ∉ Metric.closedBall (a i : ℂ)⁻¹ (localPoleRadius a i) := by
  rw [Metric.mem_closedBall, not_le, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
    Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  have hne : (Finset.univ.erase i).Nonempty := ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
  have hr : localPoleRadius a i ≤ (1 / 2) * |(a i)⁻¹ - (a k)⁻¹| := by
    rw [localPoleRadius]
    split_ifs
    exact mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans
        (Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)))
      (by norm_num)
  have hpos : 0 < |(a i)⁻¹ - (a k)⁻¹| :=
    abs_pos.mpr (sub_ne_zero.mpr (fun h => hki (ha_inj (inv_injective h)).symm))
  linarith

private lemma localPoleRadius_negB_notMem {m : ℕ} {a : Fin m → ℝ} (ha : ∀ k, 0 < a k)
    (i : Fin m) {b' : ℝ} (hb' : 0 < b') :
    -(b' : ℂ)⁻¹ ∉ Metric.closedBall (a i : ℂ)⁻¹ (localPoleRadius a i) := by
  rw [Metric.mem_closedBall, not_le, ← Complex.ofReal_inv, ← Complex.ofReal_neg,
    ← Complex.ofReal_inv, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_neg (by linarith [inv_pos.mpr (ha i), inv_pos.mpr hb'])]
  have h1 := localPoleRadius_le_half_inv a i
  linarith [inv_pos.mpr (ha i), inv_pos.mpr hb']

private lemma meromorphicAt_fin_prod' {M : ℕ} (f : Fin M → ℂ → ℂ) (z₀ : ℂ)
    (hf : ∀ k, MeromorphicAt (f k) z₀) : MeromorphicAt (fun z => ∏ k, f k z) z₀ := by
  induction M with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact analyticAt_const.meromorphicAt
  | succ M ih => simp_rw [Fin.prod_univ_succ]; exact (hf 0).mul (ih _ fun k => hf k.succ)

private lemma analyticAt_fin_prod' {M : ℕ} (f : Fin M → ℂ → ℂ) (z₀ : ℂ)
    (hf : ∀ k, AnalyticAt ℂ (f k) z₀) : AnalyticAt ℂ (fun z => ∏ k, f k z) z₀ := by
  induction M with
  | zero => simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact analyticAt_const
  | succ M ih => simp_rw [Fin.prod_univ_succ]; exact (hf 0).mul (ih _ fun k => hf k.succ)

private lemma meromorphicOn_directIntegrandW' {M N : ℕ} (a : Fin M → ℝ) (b : Fin N → ℝ) :
    MeromorphicOn (directIntegrandW a b) Set.univ := by
  rw [show directIntegrandW a b = _ from funext (directIntegrandW_def a b)]
  intro w _
  refine ((meromorphicAt_fin_prod' _ w fun i => analyticAt_const.meromorphicAt.div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).meromorphicAt).mul
    (meromorphicAt_fin_prod' _ w fun j => analyticAt_const.meromorphicAt.div
      (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).meromorphicAt)).mul
    (analyticAt_const.meromorphicAt.div analyticAt_id.meromorphicAt)

private lemma eq_inv_of_one_sub_mul' {r : ℝ} {w : ℂ} (hr : (r : ℂ) ≠ 0) (h : 1 - r * w = 0) :
    w = (r : ℂ)⁻¹ := by
  have h1 : (r : ℂ) * w = 1 := by linear_combination -h
  rw [show w = (r : ℂ)⁻¹ * ((r : ℂ) * w) from by field_simp [hr], h1, mul_one]

private lemma eq_neg_inv_of_one_add_mul' {r : ℝ} {w : ℂ} (hr : (r : ℂ) ≠ 0) (h : 1 + r * w = 0) :
    w = -(r : ℂ)⁻¹ := by
  have h1 : (r : ℂ) * w = -1 := by linear_combination h
  rw [show w = (r : ℂ)⁻¹ * ((r : ℂ) * w) from by field_simp [hr], h1]; ring

private lemma analyticAt_directIntegrandW' {M N : ℕ} (a : Fin M → ℝ) (b : Fin N → ℝ) {w : ℂ}
    (hw0 : w ≠ 0) (ha : ∀ i, w ≠ (a i : ℂ)⁻¹) (hb : ∀ j, w ≠ -(b j : ℂ)⁻¹) :
    AnalyticAt ℂ (directIntegrandW a b) w := by
  rw [show directIntegrandW a b = _ from funext (directIntegrandW_def a b)]
  refine ((analyticAt_fin_prod' _ w fun i => ?_).mul
    (analyticAt_fin_prod' _ w fun j => ?_)).mul (analyticAt_const.div analyticAt_id hw0)
  · refine analyticAt_const.div (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) ?_
    intro heq
    by_cases hai : (a i : ℂ) = 0
    · simp [hai] at heq
    · exact ha i (eq_inv_of_one_sub_mul' hai heq)
  · refine analyticAt_const.div (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) ?_
    intro heq
    by_cases hbj : (b j : ℂ) = 0
    · simp [hbj] at heq
    · exact hb j (eq_neg_inv_of_one_add_mul' hbj heq)

private lemma sum_fin_eq_sum_Icc {N : ℕ} (f : ℕ → ℝ) :
    (∑ q : Fin N, f (q.1 + 1)) = ∑ q ∈ Finset.Icc 1 N, f q := by
  refine Finset.sum_bij (fun q _ => q.1 + 1)
    (fun q _ => Finset.mem_Icc.mpr ⟨Nat.succ_pos _, q.2⟩)
    (fun q₁ _ q₂ _ h => Fin.ext (Nat.succ.inj h))
    (fun q hq => by
      obtain ⟨hq1, hqN⟩ := Finset.mem_Icc.mp hq
      exact ⟨⟨q - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
    (fun _ _ => rfl)

private lemma continuousAt_perturbedSpeedA_inv {m : ℕ} {a : Fin m → ℝ} (x : Fin m → ℕ)
    (ha : ∀ k, 0 < a k) (p : (k : Fin m) × Fin (x k)) :
    ContinuousAt (fun ε : ℝ => (perturbedSpeedA a x ε p : ℂ)⁻¹) 0 := by
  have hne0 : (perturbedSpeedA a x 0 p : ℂ) ≠ 0 := by
    simpa [perturbedSpeedA_def] using Complex.ofReal_ne_zero.mpr (ha p.1).ne'
  have hlin : Continuous (fun ε : ℝ => (perturbedSpeedA a x ε p : ℂ)) := by
    simp only [perturbedSpeedA_def]
    exact Complex.continuous_ofReal.comp
      (continuous_const.add (continuous_const.mul continuous_id))
  exact hlin.continuousAt.inv₀ hne0

private lemma localCircle_perturbed_eq_groupTerm {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (ha : ∀ k, 0 < a k) (hb : ∀ j, 0 < b j)
    (ha_inj : Function.Injective a) (i : Fin m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ w in C((a i : ℂ)⁻¹, localPoleRadius a i),
          directIntegrandW (fun k => perturbedSpeedA a x ε (finSigmaFinEquiv.symm k))
            (fun l => perturbedSpeedB b y ε (finSigmaFinEquiv.symm l)) w =
      (perturbedDistinctGroupTerm a x b y i ε : ℂ) := by
  let r := localPoleRadius a i
  have hr_pos : 0 < r := localPoleRadius_pos ha ha_inj i
  have hA_in : ∀ q : Fin (x i), ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ),
      (perturbedSpeedA a x ε ⟨i, q⟩ : ℂ)⁻¹ ∈ Metric.ball (a i : ℂ)⁻¹ r := fun q => by
    have h0_eq : (perturbedSpeedA a x 0 ⟨i, q⟩ : ℂ)⁻¹ = (a i : ℂ)⁻¹ := by
      simp [perturbedSpeedA_apply]
    exact (continuousAt_perturbedSpeedA_inv x ha ⟨i, q⟩).eventually_mem
      (h0_eq ▸ Metric.ball_mem_nhds (a i : ℂ)⁻¹ hr_pos)
  have hA_out : ∀ k : Fin m, k ≠ i → ∀ s : Fin (x k), ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ),
      (perturbedSpeedA a x ε ⟨k, s⟩ : ℂ)⁻¹ ∉ Metric.closedBall (a i : ℂ)⁻¹ r := fun k hki s => by
    have h0_out : (perturbedSpeedA a x 0 ⟨k, s⟩ : ℂ)⁻¹ ∈ (Metric.closedBall (a i : ℂ)⁻¹ r)ᶜ := by
      simpa [perturbedSpeedA_apply] using localPoleRadius_otherA_notMem ha_inj i k hki
    exact (continuousAt_perturbedSpeedA_inv x ha ⟨k, s⟩).eventually_mem
      (Metric.isClosed_closedBall.isOpen_compl.mem_nhds h0_out)
  have hA_in_all : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ),
      ∀ q : Fin (x i), (perturbedSpeedA a x ε ⟨i, q⟩ : ℂ)⁻¹ ∈ Metric.ball (a i : ℂ)⁻¹ r := by
    simpa [Filter.eventually_all] using hA_in
  have hA_out_all : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), ∀ k : Fin m, k ≠ i → ∀ s : Fin (x k),
      (perturbedSpeedA a x ε ⟨k, s⟩ : ℂ)⁻¹ ∉ Metric.closedBall (a i : ℂ)⁻¹ r := by
    have h1 : ∀ k : Fin m, ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), k ≠ i → ∀ s : Fin (x k),
        (perturbedSpeedA a x ε ⟨k, s⟩ : ℂ)⁻¹ ∉ Metric.closedBall (a i : ℂ)⁻¹ r := fun k => by
      by_cases hki : k = i
      · exact Filter.Eventually.of_forall fun _ h => absurd hki h
      · have h3 : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), ∀ s : Fin (x k),
            (perturbedSpeedA a x ε ⟨k, s⟩ : ℂ)⁻¹ ∉ Metric.closedBall (a i : ℂ)⁻¹ r := by
          simpa [Filter.eventually_all] using hA_out k hki
        filter_upwards [h3] with ε hε _ s using hε s
    simpa [Filter.eventually_all] using h1
  obtain ⟨δinj, hδinj, hinj_fn⟩ := exists_pos_perturbedSpeed_injective x ha_inj
  have hε_pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < δinj :=
    eventually_nhdsWithin_iff.mpr
      (by filter_upwards [Iio_mem_nhds hδinj] with ε hε1 hε0; exact ⟨hε0, hε1⟩)
  filter_upwards [hε_pos, nhdsWithin_le_nhds hA_in_all, nhdsWithin_le_nhds hA_out_all]
    with ε ⟨hε0, hεδ⟩ hIn hOut
  let aε : Fin (∑ k : Fin m, x k) → ℝ := fun k => perturbedSpeedA a x ε (finSigmaFinEquiv.symm k)
  let bε : Fin (∑ j : Fin n, y j) → ℝ := fun l => perturbedSpeedB b y ε (finSigmaFinEquiv.symm l)
  have haε_pos : ∀ k, 0 < aε k := fun k => perturbedSpeedA_pos x ha hε0.le _
  have hbε_pos : ∀ l, 0 < bε l := fun l => perturbedSpeedB_pos y hb hε0.le _
  have haε_inj : Function.Injective aε := fun k₁ k₂ h =>
    finSigmaFinEquiv.symm.injective (hinj_fn hε0 hεδ h)
  let U : Finset ℂ := Finset.univ.image fun q : Fin (x i) =>
    (perturbedSpeedA a x ε ⟨i, q⟩ : ℂ)⁻¹
  have hU_ball : ∀ s ∈ U, s ∈ Metric.ball (a i : ℂ)⁻¹ r := fun s hs => by
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hs
    exact hIn q
  have hpoles : ∀ w ∈ Metric.closedBall (a i : ℂ)⁻¹ r,
      meromorphicOrderAt (directIntegrandW aε bε) w < 0 → w ∈ U := by
    intro w hw hneg
    by_contra hwU
    have hw0 : w ≠ 0 := by
      intro h0'; subst h0'; exact localPoleRadius_zero_notMem ha i hw
    have hwB : ∀ l, w ≠ -(bε l : ℂ)⁻¹ := by
      intro l heq; subst heq
      exact localPoleRadius_negB_notMem ha i (hbε_pos l) hw
    have hwA : ∀ k, w ≠ (aε k : ℂ)⁻¹ := by
      intro k heq
      obtain ⟨p, rfl⟩ := finSigmaFinEquiv.surjective k
      simp only [aε, Equiv.symm_apply_apply] at heq
      by_cases hpi : p.1 = i
      · obtain ⟨k', q'⟩ := p
        dsimp only at hpi heq
        subst hpi
        exact hwU (Finset.mem_image.mpr ⟨q', Finset.mem_univ _, heq.symm⟩)
      · exact hOut p.1 hpi p.2 (heq ▸ hw)
    exact absurd (analyticAt_directIntegrandW' aε bε hw0 hwA hwB).meromorphicOrderAt_nonneg
      (not_le.mpr hneg)
  have hint := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg hr_pos U
    (fun w _ => meromorphicOn_directIntegrandW' aε bε w (Set.mem_univ w)) hU_ball hpoles
  have hq_inj : ∀ q₁ ∈ (Finset.univ : Finset (Fin (x i))),
      ∀ q₂ ∈ (Finset.univ : Finset (Fin (x i))),
      (perturbedSpeedA a x ε ⟨i, q₁⟩ : ℂ)⁻¹ =
        (perturbedSpeedA a x ε ⟨i, q₂⟩ : ℂ)⁻¹ → q₁ = q₂ := by
    intro q₁ _ q₂ _ h
    have hp := hinj_fn hε0 hεδ (Complex.ofReal_injective (inv_injective h))
    exact eq_of_heq (Sigma.mk.inj hp).2
  have hsum_res : ∑ s ∈ U, TauCeti.Contour.residue (directIntegrandW aε bε) s =
      ∑ q : Fin (x i), TauCeti.Contour.residue (directIntegrandW aε bε)
        (aε (finSigmaFinEquiv ⟨i, q⟩) : ℂ)⁻¹ := by
    rw [Finset.sum_image hq_inj]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [aε]
  rw [hint, hsum_res]
  have hmul : -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      (2 * (Real.pi : ℂ) * Complex.I *
        ∑ q : Fin (x i), TauCeti.Contour.residue (directIntegrandW aε bε)
          (aε (finSigmaFinEquiv ⟨i, q⟩) : ℂ)⁻¹) =
      ∑ q : Fin (x i), -TauCeti.Contour.residue (directIntegrandW aε bε)
        (aε (finSigmaFinEquiv ⟨i, q⟩) : ℂ)⁻¹ := by
    rw [Finset.sum_neg_distrib]
    field_simp [Complex.two_pi_I_ne_zero]
  rw [hmul]
  have hq_eq : ∀ q : Fin (x i),
      -TauCeti.Contour.residue (directIntegrandW aε bε) (aε (finSigmaFinEquiv ⟨i, q⟩) : ℂ)⁻¹ =
        Complex.ofReal ((∏ u ∈ (Finset.Icc 1 (x i)).erase (q.1 + 1),
            (a i + ((q.1 + 1 : ℕ) : ℝ) * ε) / ((((q.1 + 1 : ℕ) : ℝ) - u) * ε)) *
          (∏ k ∈ Finset.univ.erase i, ∏ s ∈ Finset.Icc 1 (x k),
            (a i + ((q.1 + 1 : ℕ) : ℝ) * ε) /
              (a i - a k + (((q.1 + 1 : ℕ) : ℝ) - s) * ε)) *
          (∏ j : Fin n, ∏ r ∈ Finset.Icc 1 (y j),
            (a i + ((q.1 + 1 : ℕ) : ℝ) * ε) /
              (a i + b j + (((q.1 + 1 : ℕ) : ℝ) + r) * ε))) := by
    intro q
    rw [residue_directIntegrandW_of_distinct haε_inj haε_pos hbε_pos (finSigmaFinEquiv ⟨i, q⟩),
      neg_neg]
    have hreal := perturbedDistinctTerm_eq_sigma_prod a x b y ε i q
    have hcast := congrArg (Complex.ofReal : ℝ → ℂ) hreal
    simpa only [aε, bε, Equiv.symm_apply_apply, Complex.ofReal_mul, Complex.ofReal_prod,
      Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_natCast]
      using hcast
  simp_rw [hq_eq]
  rw [← Complex.ofReal_sum, perturbedDistinctGroupTerm_def]
  congr 1
  exact sum_fin_eq_sum_Icc fun q =>
    (∏ u ∈ (Finset.Icc 1 (x i)).erase q,
      (a i + (q : ℝ) * ε) / (((q : ℝ) - u) * ε)) *
    (∏ k ∈ Finset.univ.erase i, ∏ s ∈ Finset.Icc 1 (x k),
      (a i + (q : ℝ) * ε) / (a i - a k + ((q : ℝ) - s) * ε)) *
    (∏ j : Fin n, ∏ r ∈ Finset.Icc 1 (y j),
      (a i + (q : ℝ) * ε) / (a i + b j + ((q : ℝ) + r) * ε))

private lemma tendsto_perturbedDistinctGroupTerm {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (ha : ∀ k, 0 < a k) (hb : ∀ j, 0 < b j)
    (ha_inj : Function.Injective a) (i : Fin m) :
    ∃ L : ℝ, Tendsto (perturbedDistinctGroupTerm a x b y i) (𝓝[>] 0) (𝓝 L) := by
  let r := localPoleRadius a i
  have hr_pos : 0 < r := localPoleRadius_pos ha ha_inj i
  have h0_sp : (0 : ℂ) ∉ Metric.sphere (a i : ℂ)⁻¹ r := fun h =>
    localPoleRadius_zero_notMem ha i (Metric.sphere_subset_closedBall h)
  have ha_sp : ∀ k, (a k : ℂ)⁻¹ ∉ Metric.sphere (a i : ℂ)⁻¹ r := by
    intro k hk
    by_cases hki : k = i
    · subst hki
      rw [Metric.mem_sphere, dist_self] at hk
      linarith
    · exact localPoleRadius_otherA_notMem ha_inj i k hki (Metric.sphere_subset_closedBall hk)
  have hb_sp : ∀ j, -(b j : ℂ)⁻¹ ∉ Metric.sphere (a i : ℂ)⁻¹ r := fun j hj =>
    localPoleRadius_negB_notMem ha i (hb j) (Metric.sphere_subset_closedBall hj)
  have hlimC :=
    (tendsto_circleIntegral_perturbedIntegrandW a x b y ha hb hr_pos h0_sp ha_sp hb_sp).const_mul
      (-(1 / (2 * (Real.pi : ℂ) * Complex.I)))
  let I₀ : ℂ := -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
    ∮ w in C((a i : ℂ)⁻¹, r), multiplicityIntegrandW a x b y w
  have hlimC_within : Tendsto (fun ε : ℝ =>
      (perturbedDistinctGroupTerm a x b y i ε : ℂ)) (𝓝[>] 0) (𝓝 I₀) :=
    (hlimC.mono_left nhdsWithin_le_nhds).congr'
      (localCircle_perturbed_eq_groupTerm a x b y ha hb ha_inj i)
  refine ⟨I₀.re, ?_⟩
  have hre : Tendsto (fun ε : ℝ => ((perturbedDistinctGroupTerm a x b y i ε : ℂ)).re)
      (𝓝[>] 0) (𝓝 I₀.re) :=
    (Complex.continuous_re.continuousAt (x := I₀)).tendsto.comp hlimC_within
  simpa only [Complex.ofReal_re] using hre

/-! ### Polynomial Coefficient Extraction and Proof of the General Multiplicity Formula -/

private lemma prod_Icc_one_cast (N : ℕ) :
    (∏ u ∈ Finset.Icc 1 N, (u : ℝ)) = (N.factorial : ℝ) := by
  have h : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by ext; simp
  rw [h, ← Nat.cast_prod]
  exact congrArg Nat.cast (Finset.prod_Ico_id_eq_factorial N)

private lemma prod_sub_erase_Icc {N q : ℕ} (hq1 : 1 ≤ q) (hqN : q ≤ N) :
    (∏ u ∈ (Finset.Icc 1 N).erase q, ((q : ℝ) - u)) =
      (-1 : ℝ) ^ (N - q) * ((q - 1).factorial : ℝ) * ((N - q).factorial : ℝ) := by
  have hsplit : (Finset.Icc 1 N).erase q = Finset.Ico 1 q ∪ Finset.Ioc q N := by
    ext u
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Ico 1 q) (Finset.Ioc q N) :=
    Finset.disjoint_left.mpr fun u hu1 hu2 => by
      rw [Finset.mem_Ico] at hu1; rw [Finset.mem_Ioc] at hu2; omega
  rw [hsplit, Finset.prod_union hdisj]
  have hL : (∏ u ∈ Finset.Ico 1 q, ((q : ℝ) - u)) = ((q - 1).factorial : ℝ) := by
    have hbij : (∏ u ∈ Finset.Ico 1 q, ((q : ℝ) - u)) = ∏ v ∈ Finset.Icc 1 (q - 1), (v : ℝ) := by
      refine Finset.prod_bij (fun u _ => q - u)
        (fun u hu => by rw [Finset.mem_Ico] at hu; rw [Finset.mem_Icc]; omega)
        (fun u₁ hu₁ u₂ hu₂ h => by rw [Finset.mem_Ico] at hu₁ hu₂; omega)
        (fun v hv => by
          rw [Finset.mem_Icc] at hv
          exact ⟨q - v, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun u hu => by
          rw [Finset.mem_Ico] at hu
          rw [Nat.cast_sub hu.2.le])
    rw [hbij, prod_Icc_one_cast]
  have hR : (∏ u ∈ Finset.Ioc q N, ((q : ℝ) - u)) =
      (-1 : ℝ) ^ (N - q) * ((N - q).factorial : ℝ) := by
    have hneg : ∏ u ∈ Finset.Ioc q N, ((q : ℝ) - u) =
        ∏ u ∈ Finset.Ioc q N, (-1 : ℝ) * ((u : ℝ) - q) :=
      Finset.prod_congr rfl fun _ _ => by ring
    rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ioc]
    congr 1
    have hbij : (∏ u ∈ Finset.Ioc q N, ((u : ℝ) - q)) = ∏ v ∈ Finset.Icc 1 (N - q), (v : ℝ) := by
      refine Finset.prod_bij (fun u _ => u - q)
        (fun u hu => by rw [Finset.mem_Ioc] at hu; rw [Finset.mem_Icc]; omega)
        (fun u₁ hu₁ u₂ hu₂ h => by rw [Finset.mem_Ioc] at hu₁ hu₂; omega)
        (fun v hv => by
          rw [Finset.mem_Icc] at hv
          exact ⟨v + q, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun u hu => by
          rw [Finset.mem_Ioc] at hu
          rw [Nat.cast_sub hu.1.le])
    rw [hbij, prod_Icc_one_cast]
  rw [hL, hR]
  ring

private lemma inv_sign_mul_factorials_eq_choose {N q : ℕ} (hq1 : 1 ≤ q) (hqN : q ≤ N) :
    ((-1 : ℝ) ^ (N - q) * ((q - 1).factorial : ℝ) * ((N - q).factorial : ℝ))⁻¹ =
      (1 / ((N - 1).factorial : ℝ)) * (-1 : ℝ) ^ (N - q) *
        (Nat.choose (N - 1) (q - 1) : ℝ) := by
  have hle : q - 1 ≤ N - 1 := by omega
  have hsub : N - 1 - (q - 1) = N - q := by omega
  have hchoose : ((N - 1).choose (q - 1) : ℝ) * ((q - 1).factorial : ℝ) *
      ((N - q).factorial : ℝ) = ((N - 1).factorial : ℝ) := by
    rw [← hsub]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hfac_ne : ((N - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  refine inv_eq_of_mul_eq_one_right ?_
  calc
    ((-1 : ℝ) ^ (N - q) * ((q - 1).factorial : ℝ) * ((N - q).factorial : ℝ)) *
        ((1 / ((N - 1).factorial : ℝ)) * (-1 : ℝ) ^ (N - q) *
          (Nat.choose (N - 1) (q - 1) : ℝ))
      = ((-1 : ℝ) * (-1)) ^ (N - q) *
          ((((N - 1).choose (q - 1) : ℝ) * ((q - 1).factorial : ℝ) *
            ((N - q).factorial : ℝ)) / ((N - 1).factorial : ℝ)) := by
          rw [mul_pow]; ring
    _ = 1 := by rw [hchoose, div_self hfac_ne]; norm_num

private lemma polynomial_coeff_eq_of_tendsto_div_pow (P : Polynomial ℝ) (d : ℕ) (L : ℝ)
    (h : Tendsto (fun ε : ℝ => P.eval ε / ε ^ d) (𝓝[>] 0) (𝓝 L)) :
    P.coeff d = L := by
  have hneBot : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  induction d generalizing P with
  | zero =>
      simp only [pow_zero, div_one] at h
      have hev : Tendsto (fun ε : ℝ => P.eval ε) (𝓝[>] 0) (𝓝 (P.eval 0)) :=
        (P.continuous.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      rw [← Polynomial.coeff_zero_eq_eval_zero] at hev
      exact tendsto_nhds_unique hev h
  | succ d ih =>
      have h0 : Tendsto (fun ε : ℝ => P.eval ε) (𝓝[>] 0) (𝓝 0) := by
        have hpow0 : ContinuousAt (fun ε : ℝ => ε ^ (d + 1)) 0 :=
          (continuous_pow (d + 1)).continuousAt
        have hpow : Tendsto (fun ε : ℝ => ε ^ (d + 1)) (𝓝[>] 0) (𝓝 0) := by
          simpa [zero_pow (Nat.succ_ne_zero d)] using hpow0.tendsto.mono_left nhdsWithin_le_nhds
        have hmul := h.mul hpow
        rw [mul_zero] at hmul
        refine hmul.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hne : ε ^ (d + 1) ≠ 0 := pow_ne_zero _ hε.ne'
        exact div_mul_cancel₀ _ hne
      have heval0 : Tendsto (fun ε : ℝ => P.eval ε) (𝓝[>] 0) (𝓝 (P.coeff 0)) := by
        have hev : Tendsto (fun ε : ℝ => P.eval ε) (𝓝[>] 0) (𝓝 (P.eval 0)) :=
          (P.continuous.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        rwa [← Polynomial.coeff_zero_eq_eval_zero] at hev
      have hc0 : P.coeff 0 = 0 := tendsto_nhds_unique heval0 h0
      have hP : P = Polynomial.X * P.divX := by
        have h1 := Polynomial.X_mul_divX_add P
        rw [hc0, map_zero, add_zero] at h1
        exact h1.symm
      have hdiv : Tendsto (fun ε : ℝ => P.divX.eval ε / ε ^ d) (𝓝[>] 0) (𝓝 L) := by
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        conv_lhs => rw [hP]
        rw [Polynomial.eval_mul, Polynomial.eval_X, pow_succ', mul_div_mul_left _ _ hε.ne']
      have ih_res := ih P.divX hdiv
      rw [← ih_res, Polynomial.coeff_divX]

private lemma coeff_prod_one_add_mul_X {α : Type*} (H : Finset α) (g : α → ℝ) (z : ℕ) :
    (∏ p ∈ H, (1 + Polynomial.C (g p) * Polynomial.X)).coeff z =
      ∑ S ∈ H.powersetCard z, ∏ p ∈ S, g p := by
  classical
  induction H using Finset.induction_on generalizing z with
  | empty =>
      cases z with
      | zero => simp
      | succ z =>
          rw [Finset.prod_empty, Polynomial.coeff_one,
            Finset.powersetCard_eq_empty.mpr (by simp)]
          simp
  | insert a H ha ih =>
      cases z with
      | zero =>
          rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
          simp [Finset.powersetCard_zero]
      | succ z =>
          rw [Finset.prod_insert ha, Finset.powersetCard_succ_insert ha, Finset.sum_union]
          · have hmul : (1 + Polynomial.C (g a) * Polynomial.X) *
                ∏ p ∈ H, (1 + Polynomial.C (g p) * Polynomial.X) =
                (∏ p ∈ H, (1 + Polynomial.C (g p) * Polynomial.X)) +
                Polynomial.C (g a) * (Polynomial.X *
                  ∏ p ∈ H, (1 + Polynomial.C (g p) * Polynomial.X)) := by ring
            rw [hmul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
              ih (z + 1), ih z, Finset.sum_image]
            · rw [Finset.mul_sum]
              congr 1
              exact Finset.sum_congr rfl fun S hS =>
                (Finset.prod_insert fun hm => ha (Finset.mem_powersetCard.mp hS |>.1 hm)).symm
            · intro S₁ hS₁ S₂ hS₂ h
              have ha₁ : a ∉ S₁ := fun hm => ha (Finset.mem_powersetCard.mp hS₁ |>.1 hm)
              have ha₂ : a ∉ S₂ := fun hm => ha (Finset.mem_powersetCard.mp hS₂ |>.1 hm)
              simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using
                congrArg (fun T : Finset α => T.erase a) h
          · refine Finset.disjoint_left.mpr fun S h1 h2 => ?_
            have ha1 : a ∉ S := fun hm => ha (Finset.mem_powersetCard.mp h1 |>.1 hm)
            obtain ⟨T, _, hST⟩ := Finset.mem_image.mp h2
            rw [← hST] at ha1
            exact ha1 (Finset.mem_insert_self a T)

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Polynomial.eval_add, ih]

private lemma continuous_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (g : ι → ℝ)
    (l : Filter ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma coeff_C_add_C_mul_X_pow (a₀ q₀ : ℝ) (c w : ℕ) :
    ((Polynomial.C a₀ + Polynomial.C q₀ * Polynomial.X) ^ c).coeff w =
      (Nat.choose c w : ℝ) * a₀ ^ (c - w) * q₀ ^ w := by
  rw [add_comm, add_pow, coeff_finset_sum]
  have hterm : ∀ m ∈ Finset.range (c + 1),
      (((Polynomial.C q₀ * Polynomial.X) ^ m * (Polynomial.C a₀) ^ (c - m) *
        (c.choose m : Polynomial ℝ))).coeff w =
        if w = m then (Nat.choose c m : ℝ) * a₀ ^ (c - m) * q₀ ^ m else 0 := by
    intro m _
    have hpoly : (Polynomial.C q₀ * Polynomial.X) ^ m * (Polynomial.C a₀) ^ (c - m) *
        (c.choose m : Polynomial ℝ) =
        Polynomial.C ((Nat.choose c m : ℝ) * a₀ ^ (c - m) * q₀ ^ m) * Polynomial.X ^ m := by
      rw [mul_pow, ← Polynomial.C_eq_natCast]
      simp only [map_mul, map_pow]
      ring
    rw [hpoly, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs
    · rw [mul_one]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq (Finset.range (c + 1)) w]
  split_ifs with hw
  · rfl
  · rw [Finset.mem_range] at hw
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]

private lemma prod_erase_castAdd {m n : ℕ} (i : Fin m) (g : Fin (m + n) → ℝ) :
    (∏ k ∈ Finset.univ.erase (Fin.castAdd n i), g k) =
      (∏ k' ∈ Finset.univ.erase i, g (Fin.castAdd n k')) *
        (∏ j : Fin n, g (Fin.natAdd m j)) := by
  let F : Fin (m + n) → ℝ := fun k => if k = Fin.castAdd n i then 1 else g k
  have hself : F (Fin.castAdd n i) = 1 := ite_eq_left_iff.mpr fun h => absurd rfl h
  have hR : (∏ k ∈ Finset.univ.erase (Fin.castAdd n i), g k) = ∏ k : Fin (m + n), F k := by
    rw [← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ (Fin.castAdd n i)), hself, one_mul]
    exact Finset.prod_congr rfl fun k hk =>
      (ite_eq_right_iff.mpr fun h => absurd h (Finset.ne_of_mem_erase hk)).symm
  have hA : ∏ k' : Fin m, F (Fin.castAdd n k') =
      ∏ k' ∈ Finset.univ.erase i, g (Fin.castAdd n k') := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k' => F (Fin.castAdd n k')) (Finset.mem_univ i),
      hself, one_mul]
    refine Finset.prod_congr rfl fun k' hk' => ?_
    have hne : Fin.castAdd n k' ≠ Fin.castAdd n i := fun h =>
      Finset.ne_of_mem_erase hk' (Fin.ext (by simpa using congrArg Fin.val h))
    exact ite_eq_right_iff.mpr fun h => absurd h hne
  have hB : ∏ j : Fin n, F (Fin.natAdd m j) = ∏ j : Fin n, g (Fin.natAdd m j) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    have hne : Fin.natAdd m j ≠ Fin.castAdd n i := fun h => by
      have hv := congrArg Fin.val h; simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
    exact ite_eq_right_iff.mpr fun h => absurd h hne
  rw [hR, Fin.prod_univ_add F, hA, hB]

private lemma prod_other_groups_eq_unified {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (i : Fin m) (q : ℕ) (ε : ℝ) :
    (∏ k' ∈ Finset.univ.erase i, ∏ s ∈ Finset.Icc 1 (x k'),
        (a i + (q : ℝ) * ε) / (a i - a k' + ((q : ℝ) - s) * ε)) *
      (∏ j : Fin n, ∏ r ∈ Finset.Icc 1 (y j),
        (a i + (q : ℝ) * ε) / (a i + b j + ((q : ℝ) + r) * ε)) =
      ∏ k ∈ Finset.univ.erase (Fin.castAdd n i),
        ∏ s ∈ signedMultRange (combinedSignedMult x y k),
          (a i + (q : ℝ) * ε) /
            (unifiedSpeed a b (Fin.castAdd n i) - unifiedSpeed a b k +
              ((q : ℝ) - (s : ℝ)) * ε) := by
  rw [prod_erase_castAdd i]
  congr 1
  · refine Finset.prod_congr rfl fun k' _ => ?_
    simp only [unifiedSpeed_castAdd, combinedSignedMult_castAdd, signedMultRange_natCast]
    exact Finset.prod_bij (fun s _ => (s : ℤ))
      (fun s hs => by
        rw [Finset.mem_Icc] at hs ⊢; exact ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩)
      (fun _ _ _ _ h => Int.ofNat.inj h)
      (fun s hs => by
        rw [Finset.mem_Icc] at hs
        exact ⟨s.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ => by push_cast; rfl)
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp only [unifiedSpeed_castAdd, unifiedSpeed_natAdd, sub_neg_eq_add,
      combinedSignedMult_natAdd, signedMultRange_neg_natCast]
    exact Finset.prod_bij (fun r _ => -(r : ℤ))
      (fun r hr => by rw [Finset.mem_Icc] at hr ⊢; omega)
      (fun _ _ _ _ h => by omega)
      (fun s hs => by
        rw [Finset.mem_Icc] at hs
        exact ⟨s.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ => by push_cast; ring)

private lemma add_sum_natAbs_combinedSignedMult {m n : ℕ} (x : Fin m → ℕ) (y : Fin n → ℕ)
    (i : Fin m) (hxi : 1 ≤ x i) :
    (x i - 1) + ∑ k ∈ Finset.univ.erase (Fin.castAdd n i),
      (combinedSignedMult x y k).natAbs =
      totalCollisionsMinusOne x y := by
  have htot : ∑ k : Fin (m + n), (combinedSignedMult x y k).natAbs =
      (∑ k' : Fin m, x k') + (∑ j : Fin n, y j) := by
    rw [Fin.sum_univ_add]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by simp)
      (Finset.sum_congr rfl fun _ _ => by simp)
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun k : Fin (m + n) => (combinedSignedMult x y k).natAbs) (Finset.mem_univ (Fin.castAdd n i))
  simp only [combinedSignedMult_castAdd, Int.natAbs_natCast, htot] at hsplit
  rw [totalCollisionsMinusOne_def]; omega

private lemma unifiedSpeed_sub_ne_zero {m n : ℕ} {a : Fin m → ℝ} {b : Fin n → ℝ}
    (ha : ∀ k, 0 < a k) (hb : ∀ j, 0 < b j) (ha_inj : Function.Injective a)
    (i : Fin m) {k : Fin (m + n)} (hk : k ∈ Finset.univ.erase (Fin.castAdd n i)) :
    unifiedSpeed a b (Fin.castAdd n i) - unifiedSpeed a b k ≠ 0 := by
  have hne : k ≠ Fin.castAdd n i := Finset.ne_of_mem_erase hk
  induction k using Fin.addCases with
  | left k' =>
      rw [unifiedSpeed_castAdd, unifiedSpeed_castAdd]
      exact sub_ne_zero.mpr fun heq => hne (congrArg (Fin.castAdd n) (ha_inj heq.symm))
  | right j =>
      rw [unifiedSpeed_castAdd, unifiedSpeed_natAdd, sub_neg_eq_add]
      exact (add_pos (ha i) (hb j)).ne'

private lemma prod_other_q_eq_prod_HSet {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (i : Fin m) (q : ℕ) (ε : ℝ) :
    (∏ q'' ∈ (Finset.Icc 1 (x i)).erase q,
      ∏ k ∈ Finset.univ.erase (Fin.castAdd n i),
        ∏ s ∈ signedMultRange (combinedSignedMult x y k),
          (1 + ((q'' : ℝ) - (s : ℝ)) /
            (unifiedSpeed a b (Fin.castAdd n i) - unifiedSpeed a b k) * ε)) =
      ∏ p ∈ HSet x y i q,
        (1 + ((p.2.1 : ℝ) - p.2.2) /
          (unifiedSpeed a b (Fin.castAdd n i) - unifiedSpeed a b p.1) * ε) := by
  let Ks := Finset.univ.erase (Fin.castAdd n i)
  let Qs := (Finset.Icc 1 (x i)).erase q
  let BoxZ := Finset.Icc (-((Finset.univ.sup y : ℕ) : ℤ)) ((Finset.univ.sup x : ℕ) : ℤ)
  let FullSet := (Ks ×ˢ Qs ×ˢ BoxZ).filter fun p =>
    p.2.2 ∈ signedMultRange (combinedSignedMult x y p.1)
  let term : Fin (m + n) × ℕ × ℤ → ℝ := fun p =>
    1 + ((p.2.1 : ℝ) - p.2.2) /
      (unifiedSpeed a b (Fin.castAdd n i) - unifiedSpeed a b p.1) * ε
  have hsub : HSet x y i q ⊆ FullSet := fun p hp => by
    rw [HSet_def, Finset.mem_filter] at hp; exact Finset.mem_filter.mpr ⟨hp.1, hp.2.2⟩
  have hunit : ∀ p ∈ FullSet, p ∉ HSet x y i q → term p = 1 := fun p hp hnot => by
    rw [Finset.mem_filter] at hp; rw [HSet_def, Finset.mem_filter] at hnot
    have heq : (p.2.1 : ℤ) = p.2.2 := by by_contra hne; exact hnot ⟨hp.1, hne, hp.2⟩
    have heqR : (p.2.1 : ℝ) = (p.2.2 : ℝ) := by exact_mod_cast heq
    simp [term, heqR]
  change (∏ q'' ∈ Qs, ∏ k ∈ Ks,
      ∏ s ∈ signedMultRange (combinedSignedMult x y k), term (k, q'', s)) =
    ∏ p ∈ HSet x y i q, term p
  rw [Finset.prod_subset hsub hunit]
  symm; dsimp only [FullSet]; rw [Finset.prod_filter, Finset.prod_product]
  have dinner : ∀ k ∈ Ks,
      (∏ qs ∈ Qs ×ˢ BoxZ,
        if qs.2 ∈ signedMultRange (combinedSignedMult x y k) then term (k, qs) else 1) =
      ∏ q'' ∈ Qs, ∏ s ∈ signedMultRange (combinedSignedMult x y k), term (k, q'', s) := by
    intro k _; rw [Finset.prod_product]
    refine Finset.prod_congr rfl fun q'' _ => ?_
    rw [← Finset.prod_filter]
    have hfilt : BoxZ.filter (fun s => s ∈ signedMultRange (combinedSignedMult x y k)) =
        signedMultRange (combinedSignedMult x y k) := by
      ext s; simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hs => signedMultRange_subset_box x y k hs
    rw [hfilt]
  rw [Finset.prod_congr rfl dinner, Finset.prod_comm]

/-- For each type-`A` speed group `i` with `1 ≤ x i`, the `i`-th perturbed distinct-speed group
sum converges as `ε → 0⁺` to `limitSolutionGroupTerm a x b y i`. -/
theorem tendsto_perturbedDistinctGroupTerm_eq_limitSolutionGroup {m n : ℕ}
    (a : Fin m → ℝ) (x : Fin m → ℕ) (b : Fin n → ℝ) (y : Fin n → ℕ)
    (ha : ∀ k, 0 < a k) (hb : ∀ j, 0 < b j)
    (ha_inj : Function.Injective a) (i : Fin m) (hxi : 1 ≤ x i) :
    Tendsto (perturbedDistinctGroupTerm a x b y i) (𝓝[>] 0)
      (𝓝 (limitSolutionGroupTerm a x b y i)) := by
  obtain ⟨L, hL⟩ := tendsto_perturbedDistinctGroupTerm a x b y ha hb ha_inj i
  let i' : Fin (m + n) := Fin.castAdd n i
  let Ks : Finset (Fin (m + n)) := Finset.univ.erase i'
  let u : Fin (m + n) → ℝ := unifiedSpeed a b
  let x' : Fin (m + n) → ℤ := combinedSignedMult x y
  let c : ℕ := totalCollisionsMinusOne x y
  let B : ℝ := ∏ k ∈ Ks, (u i' - u k) ^ (x' k).natAbs
  have hB_ne : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k hk =>
    pow_ne_zero _ (unifiedSpeed_sub_ne_zero ha hb ha_inj i hk)
  have hfac_ne : ((x i - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  let Q : ℕ → ℝ → ℝ := fun q' ε =>
    ∏ k ∈ Ks, ∏ s ∈ signedMultRange (x' k),
      (1 + ((q' : ℝ) - (s : ℝ)) / (u i' - u k) * ε)
  let normDenom : ℝ → ℝ := fun ε => ∏ q' ∈ Finset.Icc 1 (x i), Q q' ε
  have hD0 : normDenom 0 = 1 := by simp [normDenom, Q]
  have hcont_Q : ∀ q', Continuous (Q q') := fun q' =>
    continuous_prod_finset Ks _ fun k _ =>
      continuous_prod_finset (signedMultRange (x' k)) _ fun s _ =>
        continuous_const.add (continuous_const.mul continuous_id)
  have hcont_D : Continuous normDenom :=
    continuous_prod_finset (Finset.Icc 1 (x i)) _ fun q' _ => hcont_Q q'
  have hD_lim : Tendsto normDenom (𝓝[>] 0) (𝓝 1) := by
    rw [← hD0]; exact (hcont_D.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hD_ne : ∀ᶠ ε : ℝ in 𝓝[>] 0, normDenom ε ≠ 0 :=
    nhdsWithin_le_nhds
      ((hcont_D.continuousAt (x := 0)).eventually_ne (by rw [hD0]; exact one_ne_zero))
  let P : Polynomial ℝ :=
    Polynomial.C (1 / (((x i - 1).factorial : ℝ) * B)) *
      ∑ q ∈ Finset.Icc 1 (x i),
        Polynomial.C ((-1 : ℝ) ^ (x i - q) * (Nat.choose (x i - 1) (q - 1) : ℝ)) *
          ((Polynomial.C (a i) + Polynomial.C (q : ℝ) * Polynomial.X) ^ c *
            ∏ p ∈ HSet x y i q,
              (1 + Polynomial.C (((p.2.1 : ℝ) - p.2.2) / (u i' - u p.1)) * Polynomial.X))
  have heq_poly : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      perturbedDistinctGroupTerm a x b y i ε * normDenom ε = P.eval ε / ε ^ (x i - 1) := by
    filter_upwards [self_mem_nhdsWithin, hD_ne] with ε (hε : 0 < ε) hDε
    have hε_pow_ne : ε ^ (x i - 1) ≠ 0 := pow_ne_zero _ hε.ne'
    have heval : P.eval ε =
        (1 / (((x i - 1).factorial : ℝ) * B)) *
          ∑ q ∈ Finset.Icc 1 (x i),
            ((-1 : ℝ) ^ (x i - q) * (Nat.choose (x i - 1) (q - 1) : ℝ)) *
              ((a i + (q : ℝ) * ε) ^ c *
                ∏ p ∈ HSet x y i q,
                  (1 + ((p.2.1 : ℝ) - p.2.2) / (u i' - u p.1) * ε)) := by
      simp only [P, Polynomial.eval_mul, Polynomial.eval_C, eval_finset_sum]
      exact congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ => by simp [Polynomial.eval_prod])
    symm
    rw [heval, perturbedDistinctGroupTerm_def, Finset.sum_mul, mul_div_assoc, Finset.sum_div,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hq1, hqx⟩ := Finset.mem_Icc.mp hq
    have hcard_er : ((Finset.Icc 1 (x i)).erase q).card = x i - 1 := by
      rw [Finset.card_erase_of_mem hq, Nat.card_Icc]; omega
    have hsame : (∏ u_idx ∈ (Finset.Icc 1 (x i)).erase q,
        (a i + (q : ℝ) * ε) / (((q : ℝ) - u_idx) * ε)) =
        (1 / ((x i - 1).factorial : ℝ)) * (-1 : ℝ) ^ (x i - q) *
          (Nat.choose (x i - 1) (q - 1) : ℝ) *
          ((a i + (q : ℝ) * ε) ^ (x i - 1) / ε ^ (x i - 1)) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, hcard_er, Finset.prod_mul_distrib,
        Finset.prod_const, hcard_er, prod_sub_erase_Icc hq1 hqx, div_eq_mul_inv, mul_inv,
        inv_sign_mul_factorials_eq_choose hq1 hqx]; ring
    have hother : (∏ k' ∈ Finset.univ.erase i, ∏ s ∈ Finset.Icc 1 (x k'),
          (a i + (q : ℝ) * ε) / (a i - a k' + ((q : ℝ) - s) * ε)) *
        (∏ j : Fin n, ∏ r ∈ Finset.Icc 1 (y j),
          (a i + (q : ℝ) * ε) / (a i + b j + ((q : ℝ) + r) * ε)) =
        (a i + (q : ℝ) * ε) ^ (∑ k ∈ Ks, (x' k).natAbs) / (B * Q q ε) := by
      rw [prod_other_groups_eq_unified]
      have hfac_k : ∀ k ∈ Ks,
          (∏ s ∈ signedMultRange (x' k),
            (a i + (q : ℝ) * ε) / (u i' - u k + ((q : ℝ) - (s : ℝ)) * ε)) =
          (a i + (q : ℝ) * ε) ^ (x' k).natAbs /
            ((u i' - u k) ^ (x' k).natAbs *
              ∏ s ∈ signedMultRange (x' k),
                (1 + ((q : ℝ) - (s : ℝ)) / (u i' - u k) * ε)) := fun k hk => by
        have hd : u i' - u k ≠ 0 := unifiedSpeed_sub_ne_zero ha hb ha_inj i hk
        rw [Finset.prod_div_distrib, Finset.prod_const, card_signedMultRange,
          Finset.prod_congr rfl fun (s : ℤ) _ => show u i' - u k + ((q : ℝ) - (s : ℝ)) * ε =
            (u i' - u k) * (1 + ((q : ℝ) - (s : ℝ)) / (u i' - u k) * ε) by field_simp [hd],
          Finset.prod_mul_distrib, Finset.prod_const, card_signedMultRange]
      rw [Finset.prod_congr rfl hfac_k, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
        Finset.prod_mul_distrib]
    have hD_split : normDenom ε =
        Q q ε * ∏ q'' ∈ (Finset.Icc 1 (x i)).erase q, Q q'' ε :=
      (Finset.mul_prod_erase (Finset.Icc 1 (x i)) (fun q' => Q q' ε) hq).symm
    have hQq_ne : Q q ε ≠ 0 := fun h0 => hDε (by rw [hD_split, h0, zero_mul])
    have hR_eq : (∏ q'' ∈ (Finset.Icc 1 (x i)).erase q, Q q'' ε) =
        ∏ p ∈ HSet x y i q, (1 + ((p.2.1 : ℝ) - p.2.2) / (u i' - u p.1) * ε) :=
      prod_other_q_eq_prod_HSet a x b y i q ε
    have hpow_c : (a i + (q : ℝ) * ε) ^ (x i - 1) *
        (a i + (q : ℝ) * ε) ^ (∑ k ∈ Ks, (x' k).natAbs) = (a i + (q : ℝ) * ε) ^ c := by
      rw [← pow_add, add_sum_natAbs_combinedSignedMult x y i hxi]
    rw [mul_assoc (_ : ℝ) (∏ k' ∈ Finset.univ.erase i, _) _, hsame, hother, hD_split, hR_eq]
    field_simp [hfac_ne, hB_ne, hQq_ne, hε_pow_ne]; rw [← hpow_c]; ring
  have hprod_lim : Tendsto
      (fun ε : ℝ => perturbedDistinctGroupTerm a x b y i ε * normDenom ε) (𝓝[>] 0) (𝓝 L) := by
    simpa using hL.mul hD_lim
  have hL_eq : P.coeff (x i - 1) = L :=
    polynomial_coeff_eq_of_tendsto_div_pow P (x i - 1) L (hprod_lim.congr' heq_poly)
  have hP_coeff : P.coeff (x i - 1) = limitSolutionGroupTerm a x b y i := by
    simp only [P]
    rw [Polynomial.coeff_C_mul, coeff_finset_sum, limitSolutionGroupTerm_def]
    congr 1; refine Finset.sum_congr rfl fun q _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul]
    have hant : (∑ uv ∈ Finset.antidiagonal (x i - 1),
        ((Polynomial.C (a i) + Polynomial.C (q : ℝ) * Polynomial.X) ^ c).coeff uv.1 *
          (∏ p ∈ HSet x y i q,
            (1 + Polynomial.C (((p.2.1 : ℝ) - p.2.2) / (u i' - u p.1)) *
              Polynomial.X)).coeff uv.2) =
        ∑ w ∈ Finset.range (x i),
          ((Polynomial.C (a i) + Polynomial.C (q : ℝ) * Polynomial.X) ^ c).coeff w *
            (∏ p ∈ HSet x y i q,
              (1 + Polynomial.C (((p.2.1 : ℝ) - p.2.2) / (u i' - u p.1)) *
                Polynomial.X)).coeff (x i - 1 - w) := by
      refine Finset.sum_bij (fun uv _ => uv.1)
        (fun uv huv => by rw [Finset.mem_antidiagonal] at huv; rw [Finset.mem_range]; omega)
        (fun uv₁ h₁ uv₂ h₂ heq => by
          rw [Finset.mem_antidiagonal] at h₁ h₂; exact Prod.ext heq (by omega))
        (fun w hw => by
          rw [Finset.mem_range] at hw
          exact ⟨(w, x i - 1 - w), Finset.mem_antidiagonal.mpr (by omega), rfl⟩)
        (fun uv huv => by
          rw [Finset.mem_antidiagonal] at huv; rw [show uv.2 = x i - 1 - uv.1 by omega])
    rw [hant, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [coeff_C_add_C_mul_X_pow, coeff_prod_one_add_mul_X]; ring
  rwa [← hL_eq, hP_coeff] at hL

/-- Closed-form general multiplicity theorem: for positive speeds with distinct type-`A` group
speeds and positive type-`A` multiplicities, `scatteringWinProb` equals `limitSolutionRHS`. -/
theorem limitSolution_eq_scatteringWinProb {m n : ℕ} (hm : 0 < m)
    (a : Fin m → ℝ) (x : Fin m → ℕ) (b : Fin n → ℝ) (y : Fin n → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (ha_inj : Function.Injective a) (hx : ∀ i, 1 ≤ x i) :
    scatteringWinProb (multiplicitySpeedList a x) (multiplicitySpeedList b y) =
      limitSolutionRHS a x b y := by
  rcases m with _ | m'
  · exact absurd hm (Nat.lt_irrefl 0)
  have hneBot : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hwin : Tendsto (perturbedWinProb a x b y) (𝓝[>] 0)
      (𝓝 (scatteringWinProb (multiplicitySpeedList a x) (multiplicitySpeedList b y))) :=
    (tendsto_perturbedWinProb a x b y ha hb).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hinj_fn⟩ := exists_pos_perturbedSpeed_injective x ha_inj
  have hev_eq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∑ i : Fin (m' + 1), perturbedDistinctGroupTerm a x b y i ε) =
        perturbedWinProb a x b y ε := by
    have hε_in : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < δ :=
      eventually_nhdsWithin_iff.mpr
        (by filter_upwards [Iio_mem_nhds hδ] with ε h1 h0; exact ⟨h0, h1⟩)
    filter_upwards [hε_in] with ε ⟨hε0, hεδ⟩
    rw [perturbedWinProb_eq_distinct a x b y ha hb hε0.le (hinj_fn hε0 hεδ),
      perturbedDistinctRHS_eq_sum_groupTerm]
  have hsum_lim : Tendsto
      (fun ε : ℝ => ∑ i : Fin (m' + 1), perturbedDistinctGroupTerm a x b y i ε)
      (𝓝[>] 0) (𝓝 (limitSolutionRHS a x b y)) := by
    rw [limitSolutionRHS_eq_sum_groupTerm]
    exact tendsto_sum_finset Finset.univ _ _ (𝓝[>] 0) fun i _ =>
      tendsto_perturbedDistinctGroupTerm_eq_limitSolutionGroup a x b y ha hb ha_inj i (hx i)
  exact tendsto_nhds_unique (hsum_lim.congr' hev_eq) hwin |>.symm

/-! ### Specialization to Distinct Speeds and Concrete Multiplicity Benchmarks -/

/-- When every type-`A` group has multiplicity `1`, `limitSolutionRHS a x b y` simplifies to the
distinct-`A` product formula with type-`B` multiplicities `y`. -/
theorem limitSolutionRHS_of_distinct_A {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (hx : ∀ i, x i = 1) :
    limitSolutionRHS a x b y =
      ∑ i : Fin m,
        (∏ k ∈ Finset.univ.erase i, a i / (a i - a k)) *
          (∏ j : Fin n, (a i / (a i + b j)) ^ y j) := by
  rw [limitSolutionRHS_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm1 : 1 ≤ m := Nat.succ_le_of_lt i.pos
  have hc : totalCollisionsMinusOne x y = (m - 1) + ∑ j : Fin n, y j := by
    rw [totalCollisionsMinusOne_def, Finset.sum_congr rfl fun k _ => hx k, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]; omega
  have hden : (∏ k ∈ Finset.univ.erase (Fin.castAdd n i),
      (unifiedSpeed a b (Fin.castAdd n i) - unifiedSpeed a b k) ^
        (combinedSignedMult x y k).natAbs) =
      (∏ k' ∈ Finset.univ.erase i, (a i - a k')) *
        (∏ j : Fin n, (a i + b j) ^ y j) := by
    rw [prod_erase_castAdd i]
    congr 1
    · exact Finset.prod_congr rfl fun k' _ => by simp [hx k']
    · exact Finset.prod_congr rfl fun j _ => by simp [sub_neg_eq_add]
  rw [hx i, hden, hc]
  simp only [Nat.sub_self, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
    Finset.Icc_self, Finset.sum_singleton, Finset.range_one, Nat.choose_zero_right, pow_zero,
    mul_one, Finset.powersetCard_zero, Finset.prod_empty]
  have hcardA : (Finset.univ.erase i).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hprodA : (∏ k' ∈ Finset.univ.erase i, a i / (a i - a k')) =
      (a i) ^ (m - 1) / ∏ k' ∈ Finset.univ.erase i, (a i - a k') := by
    rw [Finset.prod_div_distrib, Finset.prod_const, hcardA]
  have hprodB : (∏ j : Fin n, (a i / (a i + b j)) ^ y j) =
      (a i) ^ (∑ j : Fin n, y j) / ∏ j : Fin n, (a i + b j) ^ y j := by
    simp_rw [div_pow]; rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprodA, hprodB, pow_add]; ring

/-- When all type-`A` and type-`B` multiplicities equal `1`, `limitSolutionRHS a x b y` simplifies
to the distinct-speed sum of products. -/
theorem limitSolutionRHS_of_distinct {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (hx : ∀ i, x i = 1) (hy : ∀ j, y j = 1) :
    limitSolutionRHS a x b y =
      ∑ i : Fin m,
        (∏ k ∈ Finset.univ.erase i, a i / (a i - a k)) *
          (∏ j : Fin n, a i / (a i + b j)) := by
  rw [limitSolutionRHS_of_distinct_A a x b y hx]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_
  exact Finset.prod_congr rfl fun j _ => by rw [hy j, pow_one]

/-- Concrete benchmark for two type-`A` particles of speed `2` against one type-`B` particle of
speed `1`: `limitSolutionRHS ![2] ![2] ![1] ![1] = 8 / 9`. -/
theorem limitSolutionRHS_example_two_one :
    limitSolutionRHS (![2] : Fin 1 → ℝ) (![2] : Fin 1 → ℕ)
      (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℕ) = 8 / 9 := by
  rw [← limitSolution_eq_scatteringWinProb Nat.one_pos (![2]) (![2]) (![1]) (![1])
    (fun i => by fin_cases i; norm_num) (fun j => by fin_cases j; norm_num)
    (Function.injective_of_subsingleton _) (fun i => by fin_cases i; decide)]
  have hA : multiplicitySpeedList (![2] : Fin 1 → ℝ) (![2] : Fin 1 → ℕ) = [2, 2] := by
    rw [multiplicitySpeedList_def]; rfl
  have hB : multiplicitySpeedList (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℕ) = [1] := by
    rw [multiplicitySpeedList_def]; rfl
  rw [hA, hB]
  simp only [scatteringWinProb_cons_cons, scatteringWinProb_cons_nil, scatteringWinProb_nil_left]
  norm_num

/-- Concrete multi-group benchmark for `a = ![2, 1]` with multiplicities `x = ![2, 1]` against
`b = ![1]` with multiplicity `y = ![1]`: `limitSolutionRHS ![2, 1] ![2, 1] ![1] ![1] = 17 / 18`. -/
theorem limitSolutionRHS_example_two_one_mixed :
    limitSolutionRHS (![2, 1] : Fin 2 → ℝ) (![2, 1] : Fin 2 → ℕ)
      (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℕ) = 17 / 18 := by
  have hinj : Function.Injective (![2, 1] : Fin 2 → ℝ) := by
    intro i k h
    fin_cases i <;> fin_cases k <;> simp_all
  rw [← limitSolution_eq_scatteringWinProb (by decide) (![2, 1]) (![2, 1]) (![1]) (![1])
    (fun i => by fin_cases i <;> norm_num) (fun j => by fin_cases j; norm_num)
    hinj (fun i => by fin_cases i <;> decide)]
  have hA : multiplicitySpeedList (![2, 1] : Fin 2 → ℝ) (![2, 1] : Fin 2 → ℕ) = [2, 2, 1] := by
    rw [multiplicitySpeedList_def]; rfl
  have hB : multiplicitySpeedList (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℕ) = [1] := by
    rw [multiplicitySpeedList_def]; rfl
  rw [hA, hB]
  simp only [scatteringWinProb_cons_cons, scatteringWinProb_cons_nil, scatteringWinProb_nil_left]
  norm_num

end

end Papers.arxiv_2211_09709
