module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "Bertrand's paradox on a
   monitor", arXiv:2211.06749, https://arxiv.org/abs/2211.06749. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06749.GridBoxes

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Antipodal Subarc Index Intervals and Quadrant Trigonometric Sums

Formalization of the subarc mesh step $\gamma(k) = \pi / (6k)$, the antipodal subarc index
intervals $I_j, J_j, K_j, L, L'$ and their quadrant partitions and reflection symmetries, and the
asymptotic and exact evaluations of the trigonometric sums $S_1, S_2', S_2''$ from Section 3 of
Martin Klazar, "Bertrand's paradox on a monitor" (`arXiv:2211.06749v2`), in Lean with standard
axioms.

## Main declarations

* `subArcStep`, `subArcStep_def`, `arcBoxes_union_adjacent`,
  `biUnion_Icc_arcBoxes_subArcStep`: the angular mesh step $\gamma(k) = \pi / (6k)$ dividing the
  unit circle into $12k$ equal subarcs, together with union collapse of consecutive `arcBoxes`.
* `idxI₁`, `idxI₁_def`, `idxJ₁`, `idxJ₁_def`, `idxI₂`, `idxI₂_def`, `idxJ₂`, `idxJ₂_def`,
  `idxK₂`, `idxK₂_def`, `idxI₃`, `idxI₃_def`, `idxJ₃`, `idxJ₃_def`, `idxL`, `idxL_def`,
  `idxL'`, `idxL'_def`: integer index intervals partitioning the antipodal subarc family into
  single-quadrant blocks across the three first-quadrant regimes $i \in [1, k]$,
  $i \in [k+1, 2k]$, and $i \in [2k+1, 3k]$.
* `subArcReflectQ₁`, `subArcReflectQ₁_def`, `subArcReflectQ₁_eq_sub_add_one`,
  `subArcReflectQ₁_involutive`, `subArcReflectAntipodal`, `subArcReflectAntipodal_def`,
  `image_subArcReflectAntipodal_idxL`, `image_subArcReflectAntipodal_idxI₂`,
  `swapCoords_image_openCircleArc_subArcReflectQ₁`,
  `swapCoords_image_openCircleArc_subArcReflectAntipodal`: discrete reflection involutions
  $m \mapsto 3k + 1 - m$ and $m \mapsto 15k + 1 - m$ induced by $(x, y) \mapsto (y, x)$.
* `subArcBracket`, `subArcBracket_def`, `subArcBracket_Icc`, `trigSumS₁`, `trigSumS₁_def`,
  `trigSumS₂₁`, `trigSumS₂₁_def`, `trigSumS₂₂`, `trigSumS₂₂_def`: telescoping subarc brackets
  $[f]_I$ (handling empty boundary intervals cleanly) and quadrant trigonometric sums $S_1$,
  $S_2'$, and $S_2''$.
* `exists_abs_trigSumS₁_sub_le`, `trigSumS₁_sub_isBigO`, `exists_abs_trigSumS₂₁_sub_le`,
  `trigSumS₂₁_sub_isBigO`, `trigSumS₂₂_eq`, `exists_abs_combinedTrigSum_sub_le`,
  `combinedTrigSum_div_sixty_four`: closed-form $O(1/k)$ evaluations of $S_1$ and $S_2'$ via Abel
  summation, exact evaluation $S_2'' = 2(\sqrt{3} - 1)$, and the combined main constant for
  $\mathrm{Pr}_{\mathrm{Be},\Box} = \frac{1+\sqrt{3}}{8} - \frac{\pi(2-\sqrt{3})}{96}$.

## Source correspondence

* `main.tex`, Section 3, Proof of Theorem 3.1:
  * Lines 526–561: `subArcStep`, `idxI₁`, `idxJ₁`, `idxI₂`, `idxJ₂`, `idxK₂`, `idxI₃`, `idxJ₃`,
    `idxL`, `idxL'`, `idxL_eq_union_idxI₁_idxJ₁`, `idxL_eq_union_idxI₂_idxJ₂_idxK₂`,
    `idxL_eq_union_idxI₃_idxJ₃`, `biUnion_Icc_arcBoxes_subArcStep`.
  * Lines 634–648: `subArcReflectQ₁`, `subArcReflectAntipodal`,
    `image_subArcReflectAntipodal_idxL`, `image_subArcReflectAntipodal_idxI₂`,
    `swapCoords_image_openCircleArc_subArcReflectQ₁`,
    `swapCoords_image_openCircleArc_subArcReflectAntipodal`.
  * Lines 650–682:
    `subArcBracket`, `subArcBracket_Icc`, `trigSumS₁`, `trigSumS₂₁`, `trigSumS₂₂`.
  * Lines 685–764 (Step 4, ): `exists_abs_trigSumS₁_sub_le`,
    `trigSumS₁_sub_isBigO`.
  * Lines 767–804 (Step 5, ): `exists_abs_trigSumS₂₁_sub_le`,
    `trigSumS₂₁_sub_isBigO`.
  * Lines 807–813 (Step 6, ): `trigSumS₂₂_eq`.
  * Lines 816–827 (Step 7, ): `exists_abs_combinedTrigSum_sub_le`,
    `combinedTrigSum_sub_isBigO`, `combinedTrigSum_div_sixty_four`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Real Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2211_06749

/-! ### Subarc angular step and union of consecutive arc approximations -/

/-- The angular step $\gamma(k) = \pi / (6k)$ dividing the unit circle into $12k$ equal subarcs. -/
noncomputable def subArcStep (k : ℕ) : ℝ :=
  π / (6 * (k : ℝ))

/-- Definitional formula for `subArcStep`. -/
theorem subArcStep_def (k : ℕ) : subArcStep k = π / (6 * (k : ℝ)) := by rfl

/-- Positivity of `subArcStep k` for $k \ge 1$. -/
theorem subArcStep_pos {k : ℕ} (hk : 1 ≤ k) : 0 < subArcStep k := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [subArcStep_def]
  positivity

/-- Nonnegativity of `subArcStep k` for every $k \in \mathbb{N}$. -/
theorem subArcStep_nonneg (k : ℕ) : 0 ≤ subArcStep k := by
  rw [subArcStep_def]
  positivity

/-- Nonvanishing of `subArcStep k` for $k \ge 1$. -/
theorem subArcStep_ne_zero {k : ℕ} (hk : 1 ≤ k) : subArcStep k ≠ 0 :=
  (subArcStep_pos hk).ne'

/-- Scaling identity $(c \cdot k) \gamma(k) = c \pi / 6$ for $k \ge 1$. -/
theorem mul_natCast_mul_subArcStep {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    (c * (k : ℝ)) * subArcStep k = c * π / 6 := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [subArcStep_def]
  field_simp

/-- Evaluation $k \gamma(k) = \pi / 6$ for $k \ge 1$. -/
theorem natCast_mul_subArcStep {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * subArcStep k = π / 6 := by
  simpa using mul_natCast_mul_subArcStep hk 1

/-- Evaluation $(2k) \gamma(k) = \pi / 3$ for $k \ge 1$. -/
theorem two_mul_subArcStep {k : ℕ} (hk : 1 ≤ k) :
    ((2 * k : ℕ) : ℝ) * subArcStep k = π / 3 := by
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_natCast_mul_subArcStep hk]; ring

/-- Evaluation $(3k) \gamma(k) = \pi / 2$ for $k \ge 1$. -/
theorem three_mul_subArcStep {k : ℕ} (hk : 1 ≤ k) :
    ((3 * k : ℕ) : ℝ) * subArcStep k = π / 2 := by
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_natCast_mul_subArcStep hk]; ring

/-- Evaluation $(4k) \gamma(k) = 2\pi / 3$ for $k \ge 1$. -/
theorem four_mul_subArcStep {k : ℕ} (hk : 1 ≤ k) :
    ((4 * k : ℕ) : ℝ) * subArcStep k = 2 * π / 3 := by
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_natCast_mul_subArcStep hk]; ring

/-- Evaluation $(5k) \gamma(k) = 5\pi / 6$ for $k \ge 1$. -/
theorem five_mul_subArcStep {k : ℕ} (hk : 1 ≤ k) :
    ((5 * k : ℕ) : ℝ) * subArcStep k = 5 * π / 6 := by
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_natCast_mul_subArcStep hk]

/-- Evaluation $(6k) \gamma(k) = \pi$ for $k \ge 1$. -/
theorem six_mul_subArcStep {k : ℕ} (hk : 1 ≤ k) :
    ((6 * k : ℕ) : ℝ) * subArcStep k = π := by
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_natCast_mul_subArcStep hk]; ring

/-- Evaluation $(8k) \gamma(k) = 4\pi / 3$ for $k \ge 1$. -/
theorem eight_mul_subArcStep {k : ℕ} (hk : 1 ≤ k) :
    ((8 * k : ℕ) : ℝ) * subArcStep k = 4 * π / 3 := by
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_natCast_mul_subArcStep hk]; ring

/-- Evaluation $(9k) \gamma(k) = 3\pi / 2$ for $k \ge 1$. -/
theorem nine_mul_subArcStep {k : ℕ} (hk : 1 ≤ k) :
    ((9 * k : ℕ) : ℝ) * subArcStep k = 3 * π / 2 := by
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_natCast_mul_subArcStep hk]; ring

/-- Evaluation $(12k) \gamma(k) = 2\pi$ for $k \ge 1$. -/
theorem twelve_mul_subArcStep {k : ℕ} (hk : 1 ≤ k) :
    ((12 * k : ℕ) : ℝ) * subArcStep k = 2 * π := by
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_natCast_mul_subArcStep hk]; ring

/-- Evaluation $(15k) \gamma(k) = 5\pi / 2$ for $k \ge 1$. -/
theorem fifteen_mul_subArcStep {k : ℕ} (hk : 1 ≤ k) :
    ((15 * k : ℕ) : ℝ) * subArcStep k = 5 * π / 2 := by
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_natCast_mul_subArcStep hk]; ring

/-- Box approximations of adjacent open circular arcs merge across a shared endpoint when $n > 0$,
because open box interiors cannot meet an arc solely at its boundary point. -/
theorem arcBoxes_union_adjacent {n : ℕ} (hn : 0 < n) {α β δ : ℝ} (hαβ : α ≤ β) (hβδ : β ≤ δ) :
    arcBoxes n α β ∪ arcBoxes n β δ = arcBoxes n α δ := by
  apply Finset.Subset.antisymm
  · exact Finset.union_subset (arcBoxes_mono n le_rfl hβδ) (arcBoxes_mono n hαβ le_rfl)
  · intro B hB
    rw [Finset.mem_union, mem_arcBoxes_iff hn, mem_arcBoxes_iff hn, mem_boxApprox_iff,
      mem_boxApprox_iff, openCircleArc_def, openCircleArc_def]
    rw [mem_arcBoxes_iff hn, mem_boxApprox_iff, openCircleArc_def] at hB
    obtain ⟨hBg, p, hpB, t, ⟨htα, htδ⟩, rfl⟩ := hB
    rcases lt_trichotomy t β with htlt | rfl | htgt
    · exact Or.inl ⟨hBg, circlePoint t, hpB, t, ⟨htα, htlt⟩, rfl⟩
    · have hopen : IsOpen (circlePoint ⁻¹' interior B) :=
        isOpen_interior.preimage continuous_circlePoint
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen t hpB
      set η := min (ε / 2) ((t - α) / 2)
      have hη_pos : 0 < η := lt_min (half_pos hε) (half_pos (sub_pos.mpr htα))
      have ht'_mem : t - η ∈ circlePoint ⁻¹' interior B := by
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, show t - η - t = -η by ring, abs_neg,
          abs_of_pos hη_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      refine Or.inl ⟨hBg, circlePoint (t - η), ht'_mem, t - η, ⟨?_, by linarith⟩, rfl⟩
      linarith [min_le_right (ε / 2) ((t - α) / 2)]
    · exact Or.inr ⟨hBg, circlePoint t, hpB, t, ⟨htgt, htδ⟩, rfl⟩

/-- Union of subarc box approximations over an integer interval $[a, b]_{\mathbb{Z}}$ ($1 \le a$,
$a - 1 \le b$) collapses to the single arc box approximation $C_{(a-1)\gamma, b\gamma}(n)$,
including the empty boundary case $b = a - 1$. -/
theorem biUnion_Icc_arcBoxes_subArcStep {n k a b : ℕ} (hn : 0 < n)
    (ha : 1 ≤ a) (hab : a - 1 ≤ b) :
    (Finset.Icc a b).biUnion
      (fun m ↦ arcBoxes n (((m - 1 : ℕ) : ℝ) * subArcStep k) ((m : ℝ) * subArcStep k)) =
      arcBoxes n (((a - 1 : ℕ) : ℝ) * subArcStep k) ((b : ℝ) * subArcStep k) := by
  have hγ : 0 ≤ subArcStep k := subArcStep_nonneg k
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [Finset.Icc_eq_empty (by omega), Finset.biUnion_empty, arcBoxes_empty_of_ge n le_rfl]
  · clear hab
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = a + d := ⟨b - a, by omega⟩
    clear hlt
    induction d with
    | zero =>
      simp
    | succ d ih =>
      have hsplit : Finset.Icc a (a + (d + 1)) =
          Finset.Icc a (a + d) ∪ {a + d + 1} := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
      rw [hsplit, Finset.union_biUnion, Finset.singleton_biUnion, ih]
      have h1 : (((a - 1 : ℕ) : ℝ) * subArcStep k) ≤ ((a + d : ℕ) : ℝ) * subArcStep k :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hγ
      have h2 : (((a + d : ℕ) : ℝ) * subArcStep k) ≤ ((a + d + 1 : ℕ) : ℝ) * subArcStep k :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hγ
      have hpred : a + d + 1 - 1 = a + d := by omega
      have htop : a + (d + 1) = a + d + 1 := by omega
      rw [hpred, htop]
      exact arcBoxes_union_adjacent hn h1 h2

/-! ### Antipodal index intervals, quadrant partitions, and reflection symmetries -/

/-- Second-quadrant antipodal index block $I_1(i, k) = [4k + i + 1, 6k]_{\mathbb{Z}}$ for
$i \in [1, k]$. -/
def idxI₁ (i k : ℕ) : Finset ℕ := Finset.Icc (4 * k + i + 1) (6 * k)

/-- Definitional formula for `idxI₁`. -/
theorem idxI₁_def (i k : ℕ) : idxI₁ i k = Finset.Icc (4 * k + i + 1) (6 * k) := by rfl

/-- Membership characterization for `idxI₁`. -/
@[simp, grind =]
theorem mem_idxI₁_iff {i k m : ℕ} :
    m ∈ idxI₁ i k ↔ 4 * k + i + 1 ≤ m ∧ m ≤ 6 * k := Finset.mem_Icc

/-- Third-quadrant antipodal index block $J_1(i, k) = [6k + 1, 8k + i - 1]_{\mathbb{Z}}$ for
$i \in [1, k]$. -/
def idxJ₁ (i k : ℕ) : Finset ℕ := Finset.Icc (6 * k + 1) (8 * k + i - 1)

/-- Definitional formula for `idxJ₁`. -/
theorem idxJ₁_def (i k : ℕ) : idxJ₁ i k = Finset.Icc (6 * k + 1) (8 * k + i - 1) := by rfl

/-- Membership characterization for `idxJ₁`. -/
@[simp, grind =]
theorem mem_idxJ₁_iff {i k m : ℕ} :
    m ∈ idxJ₁ i k ↔ 6 * k + 1 ≤ m ∧ m ≤ 8 * k + i - 1 := Finset.mem_Icc

/-- Second-quadrant antipodal index block $I_2(i, k) = [4k + i + 1, 6k]_{\mathbb{Z}}$ for
$i \in [k + 1, 2k]$. -/
def idxI₂ (i k : ℕ) : Finset ℕ := Finset.Icc (4 * k + i + 1) (6 * k)

/-- Definitional formula for `idxI₂`. -/
theorem idxI₂_def (i k : ℕ) : idxI₂ i k = Finset.Icc (4 * k + i + 1) (6 * k) := by rfl

/-- Membership characterization for `idxI₂`. -/
@[simp, grind =]
theorem mem_idxI₂_iff {i k m : ℕ} :
    m ∈ idxI₂ i k ↔ 4 * k + i + 1 ≤ m ∧ m ≤ 6 * k := Finset.mem_Icc

/-- Full third-quadrant antipodal index block $J_2(k) = [6k + 1, 9k]_{\mathbb{Z}}$ for
$i \in [k + 1, 2k]$. -/
def idxJ₂ (k : ℕ) : Finset ℕ := Finset.Icc (6 * k + 1) (9 * k)

/-- Definitional formula for `idxJ₂`. -/
theorem idxJ₂_def (k : ℕ) : idxJ₂ k = Finset.Icc (6 * k + 1) (9 * k) := by rfl

/-- Membership characterization for `idxJ₂`. -/
@[simp, grind =]
theorem mem_idxJ₂_iff {k m : ℕ} :
    m ∈ idxJ₂ k ↔ 6 * k + 1 ≤ m ∧ m ≤ 9 * k := Finset.mem_Icc

/-- Fourth-quadrant antipodal index block $K_2(i, k) = [9k + 1, 8k + i - 1]_{\mathbb{Z}}$ for
$i \in [k + 1, 2k]$. -/
def idxK₂ (i k : ℕ) : Finset ℕ := Finset.Icc (9 * k + 1) (8 * k + i - 1)

/-- Definitional formula for `idxK₂`. -/
theorem idxK₂_def (i k : ℕ) : idxK₂ i k = Finset.Icc (9 * k + 1) (8 * k + i - 1) := by rfl

/-- Membership characterization for `idxK₂`. -/
@[simp, grind =]
theorem mem_idxK₂_iff {i k m : ℕ} :
    m ∈ idxK₂ i k ↔ 9 * k + 1 ≤ m ∧ m ≤ 8 * k + i - 1 := Finset.mem_Icc

/-- Third-quadrant antipodal index block $I_3(i, k) = [4k + i + 1, 9k]_{\mathbb{Z}}$ for
$i \in [2k + 1, 3k]$. -/
def idxI₃ (i k : ℕ) : Finset ℕ := Finset.Icc (4 * k + i + 1) (9 * k)

/-- Definitional formula for `idxI₃`. -/
theorem idxI₃_def (i k : ℕ) : idxI₃ i k = Finset.Icc (4 * k + i + 1) (9 * k) := by rfl

/-- Membership characterization for `idxI₃`. -/
@[simp, grind =]
theorem mem_idxI₃_iff {i k m : ℕ} :
    m ∈ idxI₃ i k ↔ 4 * k + i + 1 ≤ m ∧ m ≤ 9 * k := Finset.mem_Icc

/-- Fourth-quadrant antipodal index block $J_3(i, k) = [9k + 1, 8k + i - 1]_{\mathbb{Z}}$ for
$i \in [2k + 1, 3k]$. -/
def idxJ₃ (i k : ℕ) : Finset ℕ := Finset.Icc (9 * k + 1) (8 * k + i - 1)

/-- Definitional formula for `idxJ₃`. -/
theorem idxJ₃_def (i k : ℕ) : idxJ₃ i k = Finset.Icc (9 * k + 1) (8 * k + i - 1) := by rfl

/-- Membership characterization for `idxJ₃`. -/
@[simp, grind =]
theorem mem_idxJ₃_iff {i k m : ℕ} :
    m ∈ idxJ₃ i k ↔ 9 * k + 1 ≤ m ∧ m ≤ 8 * k + i - 1 := Finset.mem_Icc

/-- Inner antipodal index interval $L(i, k) = [4k + i + 1, 8k + i - 1]_{\mathbb{Z}}$. -/
def idxL (i k : ℕ) : Finset ℕ := Finset.Icc (4 * k + i + 1) (8 * k + i - 1)

/-- Definitional formula for `idxL`. -/
theorem idxL_def (i k : ℕ) : idxL i k = Finset.Icc (4 * k + i + 1) (8 * k + i - 1) := by rfl

/-- Membership characterization for `idxL`. -/
@[simp, grind =]
theorem mem_idxL_iff {i k m : ℕ} :
    m ∈ idxL i k ↔ 4 * k + i + 1 ≤ m ∧ m ≤ 8 * k + i - 1 := Finset.mem_Icc

/-- Outer antipodal index interval $L'(i, k) = [4k + i, 8k + i]_{\mathbb{Z}}$. -/
def idxL' (i k : ℕ) : Finset ℕ := Finset.Icc (4 * k + i) (8 * k + i)

/-- Definitional formula for `idxL'`. -/
theorem idxL'_def (i k : ℕ) : idxL' i k = Finset.Icc (4 * k + i) (8 * k + i) := by rfl

/-- Membership characterization for `idxL'`. -/
@[simp, grind =]
theorem mem_idxL'_iff {i k m : ℕ} :
    m ∈ idxL' i k ↔ 4 * k + i ≤ m ∧ m ≤ 8 * k + i := Finset.mem_Icc

private theorem Icc_union_Icc_succ {a b c : ℕ} (hab : a ≤ b + 1) (hbc : b ≤ c) :
    Finset.Icc a b ∪ Finset.Icc (b + 1) c = Finset.Icc a c := by
  ext m
  simp only [Finset.mem_union, Finset.mem_Icc]
  omega

private theorem disjoint_Icc_Icc_succ (a b c : ℕ) :
    Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) := by
  rw [Finset.disjoint_left]
  intro m hm1 hm2
  rw [Finset.mem_Icc] at hm1 hm2
  omega

/-- Endpoint ordering $4k + i \le 6k$ and $6k \le 8k + i - 1$ for $I_1(i, k)$ and $J_1(i, k)$ when
$1 \le k$ and $i \in [1, k]$. -/
theorem idxI₁_idxJ₁_bounds {i k : ℕ} (hk : 1 ≤ k) (hi : i ∈ Finset.Icc 1 k) :
    4 * k + i + 1 ≤ 6 * k ∧ 4 * k + i ≤ 6 * k ∧ 6 * k + 1 ≤ 8 * k + i - 1 ∧
      6 * k ≤ 8 * k + i - 1 := by
  rw [Finset.mem_Icc] at hi
  omega

/-- Partition $L(i, k) = I_1(i, k) \cup J_1(i, k)$ for $1 \le k$ and $i \in [1, k]$. -/
theorem idxL_eq_union_idxI₁_idxJ₁ {i k : ℕ} (hk : 1 ≤ k) (hi : i ∈ Finset.Icc 1 k) :
    idxL i k = idxI₁ i k ∪ idxJ₁ i k := by
  rw [Finset.mem_Icc] at hi
  exact (Icc_union_Icc_succ (by omega) (by omega)).symm

/-- Disjointness of $I_1(i, k)$ and $J_1(i, k)$. -/
theorem disjoint_idxI₁_idxJ₁ (i k : ℕ) : Disjoint (idxI₁ i k) (idxJ₁ i k) :=
  disjoint_Icc_Icc_succ _ _ _

/-- Quadrant containment of $I_1(i, k)$ inside the second-quadrant subarcs $[3k + 1, 6k]$. -/
theorem idxI₁_subset_Icc (i k : ℕ) : idxI₁ i k ⊆ Finset.Icc (3 * k + 1) (6 * k) := by
  intro m hm; rw [mem_idxI₁_iff] at hm; rw [Finset.mem_Icc]; omega

/-- Quadrant containment of $J_1(i, k)$ inside the third-quadrant subarcs $[6k + 1, 9k]$ for
$i \le k$. -/
theorem idxJ₁_subset_Icc {i k : ℕ} (hi : i ≤ k) : idxJ₁ i k ⊆ Finset.Icc (6 * k + 1) (9 * k) := by
  intro m hm; rw [mem_idxJ₁_iff] at hm; rw [Finset.mem_Icc]; omega

/-- Endpoint ordering $a - 1 \le b$ for $I_2(i, k)$, $J_2(k)$, and $K_2(i, k)$ when $1 \le k$ and
$i \in [k + 1, 2k]$ (including the empty boundary cases $i = 2k$ and $i = k + 1$). -/
theorem idxI₂_idxJ₂_idxK₂_bounds {i k : ℕ} (hk : 1 ≤ k) (hi : i ∈ Finset.Icc (k + 1) (2 * k)) :
    4 * k + i ≤ 6 * k ∧ 6 * k + 1 ≤ 9 * k ∧ 6 * k ≤ 9 * k ∧ 9 * k ≤ 8 * k + i - 1 := by
  rw [Finset.mem_Icc] at hi
  omega

/-- At the upper boundary $i = 2k$, $I_2(2k, k) = \emptyset$. -/
@[simp]
theorem idxI₂_two_mul_eq_empty (k : ℕ) : idxI₂ (2 * k) k = ∅ :=
  Finset.Icc_eq_empty (by omega)

/-- At the lower boundary $i = k + 1$, $K_2(k + 1, k) = \emptyset$. -/
@[simp]
theorem idxK₂_succ_eq_empty (k : ℕ) : idxK₂ (k + 1) k = ∅ :=
  Finset.Icc_eq_empty (by omega)

/-- Partition $L(i, k) = I_2(i, k) \cup J_2(k) \cup K_2(i, k)$ for $1 \le k$ and
$i \in [k + 1, 2k]$. -/
theorem idxL_eq_union_idxI₂_idxJ₂_idxK₂ {i k : ℕ} (hk : 1 ≤ k)
    (hi : i ∈ Finset.Icc (k + 1) (2 * k)) :
    idxL i k = idxI₂ i k ∪ idxJ₂ k ∪ idxK₂ i k := by
  rw [Finset.mem_Icc] at hi
  rw [idxI₂_def, idxJ₂_def, idxK₂_def, idxL_def,
    Icc_union_Icc_succ (by omega) (by omega), Icc_union_Icc_succ (by omega) (by omega)]

/-- Disjointness of $I_2(i, k)$ and $J_2(k)$. -/
theorem disjoint_idxI₂_idxJ₂ (i k : ℕ) : Disjoint (idxI₂ i k) (idxJ₂ k) :=
  disjoint_Icc_Icc_succ _ _ _

/-- Disjointness of $J_2(k)$ and $K_2(i, k)$. -/
theorem disjoint_idxJ₂_idxK₂ (i k : ℕ) : Disjoint (idxJ₂ k) (idxK₂ i k) :=
  disjoint_Icc_Icc_succ _ _ _

/-- Disjointness of $I_2(i, k)$ and $K_2(i, k)$. -/
theorem disjoint_idxI₂_idxK₂ (i k : ℕ) : Disjoint (idxI₂ i k) (idxK₂ i k) := by
  rw [Finset.disjoint_left]
  intro m hm1 hm2
  rw [mem_idxI₂_iff] at hm1; rw [mem_idxK₂_iff] at hm2
  omega

/-- Quadrant containment of $I_2(i, k)$ inside the second-quadrant subarcs $[3k + 1, 6k]$. -/
theorem idxI₂_subset_Icc (i k : ℕ) : idxI₂ i k ⊆ Finset.Icc (3 * k + 1) (6 * k) := by
  intro m hm; rw [mem_idxI₂_iff] at hm; rw [Finset.mem_Icc]; omega

/-- Quadrant containment of $K_2(i, k)$ inside the fourth-quadrant subarcs $[9k + 1, 12k]$ for
$i \le 4k$. -/
theorem idxK₂_subset_Icc {i k : ℕ} (hi : i ≤ 4 * k) :
    idxK₂ i k ⊆ Finset.Icc (9 * k + 1) (12 * k) := by
  intro m hm; rw [mem_idxK₂_iff] at hm; rw [Finset.mem_Icc]; omega

/-- Endpoint ordering $4k + i \le 9k$ and $9k \le 8k + i - 1$ for $I_3(i, k)$ and $J_3(i, k)$ when
$i \in [2k + 1, 3k]$. -/
theorem idxI₃_idxJ₃_bounds {i k : ℕ} (hi : i ∈ Finset.Icc (2 * k + 1) (3 * k)) :
    4 * k + i + 1 ≤ 9 * k ∧ 4 * k + i ≤ 9 * k ∧ 9 * k + 1 ≤ 8 * k + i - 1 ∧
      9 * k ≤ 8 * k + i - 1 := by
  rw [Finset.mem_Icc] at hi
  omega

/-- Partition $L(i, k) = I_3(i, k) \cup J_3(i, k)$ for $i \in [2k + 1, 3k]$. -/
theorem idxL_eq_union_idxI₃_idxJ₃ {i k : ℕ}
    (hi : i ∈ Finset.Icc (2 * k + 1) (3 * k)) :
    idxL i k = idxI₃ i k ∪ idxJ₃ i k := by
  rw [Finset.mem_Icc] at hi
  exact (Icc_union_Icc_succ (by omega) (by omega)).symm

/-- Disjointness of $I_3(i, k)$ and $J_3(i, k)$. -/
theorem disjoint_idxI₃_idxJ₃ (i k : ℕ) : Disjoint (idxI₃ i k) (idxJ₃ i k) :=
  disjoint_Icc_Icc_succ _ _ _

/-- Quadrant containment of $I_3(i, k)$ inside the third-quadrant subarcs $[6k + 1, 9k]$ when
$2k \le i$. -/
theorem idxI₃_subset_Icc {i k : ℕ} (hi : 2 * k ≤ i) :
    idxI₃ i k ⊆ Finset.Icc (6 * k + 1) (9 * k) := by
  intro m hm; rw [mem_idxI₃_iff] at hm; rw [Finset.mem_Icc]; omega

/-- Quadrant containment of $J_3(i, k)$ inside the fourth-quadrant subarcs $[9k + 1, 12k]$ when
$i \le 4k$. -/
theorem idxJ₃_subset_Icc {i k : ℕ} (hi : i ≤ 4 * k) :
    idxJ₃ i k ⊆ Finset.Icc (9 * k + 1) (12 * k) := by
  intro m hm; rw [mem_idxJ₃_iff] at hm; rw [Finset.mem_Icc]; omega

/-- Inclusion $L(i, k) \subseteq L'(i, k)$. -/
theorem idxL_subset_idxL' (i k : ℕ) : idxL i k ⊆ idxL' i k := by
  intro m hm; rw [mem_idxL_iff] at hm; rw [mem_idxL'_iff]; omega

/-- Set difference $L'(i, k) \setminus L(i, k) = \{4k + i, 8k + i\}$ for $k \ge 1$. -/
theorem idxL'_sdiff_idxL {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    idxL' i k \ idxL i k = {4 * k + i, 8 * k + i} := by
  ext m
  simp only [Finset.mem_sdiff, mem_idxL'_iff, mem_idxL_iff, Finset.mem_insert,
    Finset.mem_singleton]
  omega

/-- Containment $L(i, k) \subseteq [1, 12k]$ for $i \in [1, 3k]$. -/
theorem idxL_subset_Icc_twelve {i k : ℕ} (hi : i ∈ Finset.Icc 1 (3 * k)) :
    idxL i k ⊆ Finset.Icc 1 (12 * k) := by
  rw [Finset.mem_Icc] at hi
  intro m hm; rw [mem_idxL_iff] at hm; rw [Finset.mem_Icc]; omega

/-- Containment $L'(i, k) \subseteq [1, 12k]$ for $i \in [1, 3k]$. -/
theorem idxL'_subset_Icc_twelve {i k : ℕ} (hi : i ∈ Finset.Icc 1 (3 * k)) :
    idxL' i k ⊆ Finset.Icc 1 (12 * k) := by
  rw [Finset.mem_Icc] at hi
  intro m hm; rw [mem_idxL'_iff] at hm; rw [Finset.mem_Icc]; omega

/-- First-quadrant subarc index reflection $m \mapsto 3k + 1 - m$ induced by $\theta \mapsto
\pi/2 - \theta$ on $[1, 3k]$. -/
def subArcReflectQ₁ (k m : ℕ) : ℕ := 3 * k + 1 - m

/-- Definitional formula for `subArcReflectQ₁`. -/
theorem subArcReflectQ₁_def (k m : ℕ) : subArcReflectQ₁ k m = 3 * k + 1 - m := by rfl

/-- Agreement `subArcReflectQ₁ k i = 3 * k - i + 1` for $i \le 3k$. -/
theorem subArcReflectQ₁_eq_sub_add_one {k i : ℕ} (hi : i ≤ 3 * k) :
    subArcReflectQ₁ k i = 3 * k - i + 1 := by
  rw [subArcReflectQ₁_def]; omega

/-- Involution property of `subArcReflectQ₁ k` on $[1, 3k]$. -/
theorem subArcReflectQ₁_involutive {k m : ℕ} (hm : m ∈ Finset.Icc 1 (3 * k)) :
    subArcReflectQ₁ k (subArcReflectQ₁ k m) = m := by
  rw [Finset.mem_Icc] at hm; rw [subArcReflectQ₁_def, subArcReflectQ₁_def]; omega

/-- `subArcReflectQ₁ k` maps $[1, k]$ bijectively onto $[2k + 1, 3k]$. -/
theorem bijOn_subArcReflectQ₁_Icc_one (k : ℕ) :
    Set.BijOn (subArcReflectQ₁ k) (Finset.Icc 1 k) (Finset.Icc (2 * k + 1) (3 * k)) := by
  refine ⟨fun m hm ↦ ?_, fun m₁ hm₁ m₂ hm₂ h ↦ ?_, fun m hm ↦ ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_Icc, subArcReflectQ₁_def] at hm ⊢; omega
  · simp only [Finset.mem_coe, Finset.mem_Icc, subArcReflectQ₁_def] at hm₁ hm₂ h; omega
  · simp only [Finset.mem_coe, Finset.mem_Icc] at hm
    refine ⟨subArcReflectQ₁ k m, ?_, ?_⟩ <;>
      { simp only [Finset.mem_coe, Finset.mem_Icc, subArcReflectQ₁_def]; omega }

/-- Finset image of $[1, k]$ under `subArcReflectQ₁ k`. -/
theorem image_subArcReflectQ₁_Icc_one (k : ℕ) :
    (Finset.Icc 1 k).image (subArcReflectQ₁ k) = Finset.Icc (2 * k + 1) (3 * k) := by
  apply Finset.coe_inj.mp
  rw [Finset.coe_image]
  exact (bijOn_subArcReflectQ₁_Icc_one k).image_eq

/-- `subArcReflectQ₁ k` maps $[k + 1, 2k]$ bijectively onto itself. -/
theorem bijOn_subArcReflectQ₁_Icc_mid (k : ℕ) :
    Set.BijOn (subArcReflectQ₁ k) (Finset.Icc (k + 1) (2 * k))
      (Finset.Icc (k + 1) (2 * k)) := by
  refine ⟨fun m hm ↦ ?_, fun m₁ hm₁ m₂ hm₂ h ↦ ?_, fun m hm ↦ ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_Icc, subArcReflectQ₁_def] at hm ⊢; omega
  · simp only [Finset.mem_coe, Finset.mem_Icc, subArcReflectQ₁_def] at hm₁ hm₂ h; omega
  · simp only [Finset.mem_coe, Finset.mem_Icc] at hm
    refine ⟨subArcReflectQ₁ k m, ?_, ?_⟩ <;>
      { simp only [Finset.mem_coe, Finset.mem_Icc, subArcReflectQ₁_def]; omega }

/-- Finset image of $[k + 1, 2k]$ under `subArcReflectQ₁ k`. -/
theorem image_subArcReflectQ₁_Icc_mid (k : ℕ) :
    (Finset.Icc (k + 1) (2 * k)).image (subArcReflectQ₁ k) = Finset.Icc (k + 1) (2 * k) := by
  apply Finset.coe_inj.mp
  rw [Finset.coe_image]
  exact (bijOn_subArcReflectQ₁_Icc_mid k).image_eq

/-- Complementary-quadrant subarc index reflection $m \mapsto 15k + 1 - m$ induced by
$\theta \mapsto 5\pi/2 - \theta \equiv \pi/2 - \theta \pmod{2\pi}$ on $[3k + 1, 12k]$. -/
def subArcReflectAntipodal (k m : ℕ) : ℕ := 15 * k + 1 - m

/-- Definitional formula for `subArcReflectAntipodal`. -/
theorem subArcReflectAntipodal_def (k m : ℕ) : subArcReflectAntipodal k m = 15 * k + 1 - m := by rfl

/-- Involution property of `subArcReflectAntipodal k` on $[1, 15k]$. -/
theorem subArcReflectAntipodal_involutive {k m : ℕ} (hm : m ∈ Finset.Icc 1 (15 * k)) :
    subArcReflectAntipodal k (subArcReflectAntipodal k m) = m := by
  rw [Finset.mem_Icc] at hm; rw [subArcReflectAntipodal_def, subArcReflectAntipodal_def]; omega

/-- `subArcReflectAntipodal k` maps $L(i, k)$ bijectively onto $L(3k - i + 1, k)$ for
$i \in [1, 3k]$. -/
theorem bijOn_subArcReflectAntipodal_idxL {i k : ℕ}
    (hi : i ∈ Finset.Icc 1 (3 * k)) :
    Set.BijOn (subArcReflectAntipodal k) (idxL i k) (idxL (3 * k - i + 1) k) := by
  rw [Finset.mem_Icc] at hi
  refine ⟨fun m hm ↦ ?_, fun m₁ hm₁ m₂ hm₂ h ↦ ?_, fun m hm ↦ ?_⟩
  · simp only [Finset.mem_coe, mem_idxL_iff, subArcReflectAntipodal_def] at hm ⊢; omega
  · simp only [Finset.mem_coe, mem_idxL_iff, subArcReflectAntipodal_def] at hm₁ hm₂ h; omega
  · simp only [Finset.mem_coe, mem_idxL_iff] at hm
    refine ⟨subArcReflectAntipodal k m, ?_, ?_⟩ <;>
      { simp only [Finset.mem_coe, mem_idxL_iff, subArcReflectAntipodal_def]; omega }

/-- Finset image of $L(i, k)$ under `subArcReflectAntipodal k` equals $L(3k - i + 1, k)$ for
$i \in [1, 3k]$. -/
theorem image_subArcReflectAntipodal_idxL {i k : ℕ}
    (hi : i ∈ Finset.Icc 1 (3 * k)) :
    (idxL i k).image (subArcReflectAntipodal k) = idxL (3 * k - i + 1) k := by
  apply Finset.coe_inj.mp
  rw [Finset.coe_image]
  exact (bijOn_subArcReflectAntipodal_idxL hi).image_eq

/-- `subArcReflectAntipodal k` maps $I_2(i, k)$ bijectively onto $K_2(3k - i + 1, k)$ for
$i \in [k + 1, 2k]$ (including the empty boundary case $i = 2k$). -/
theorem bijOn_subArcReflectAntipodal_idxI₂ {i k : ℕ}
    (hi : i ∈ Finset.Icc (k + 1) (2 * k)) :
    Set.BijOn (subArcReflectAntipodal k) (idxI₂ i k) (idxK₂ (3 * k - i + 1) k) := by
  rw [Finset.mem_Icc] at hi
  refine ⟨fun m hm ↦ ?_, fun m₁ hm₁ m₂ hm₂ h ↦ ?_, fun m hm ↦ ?_⟩
  · simp only [Finset.mem_coe, mem_idxI₂_iff, mem_idxK₂_iff, subArcReflectAntipodal_def] at hm ⊢
    omega
  · simp only [Finset.mem_coe, mem_idxI₂_iff, subArcReflectAntipodal_def] at hm₁ hm₂ h; omega
  · simp only [Finset.mem_coe, mem_idxK₂_iff] at hm
    refine ⟨subArcReflectAntipodal k m, ?_, ?_⟩
    · simp only [Finset.mem_coe, mem_idxI₂_iff, subArcReflectAntipodal_def]; omega
    · simp only [subArcReflectAntipodal_def]; omega

/-- Finset image of $I_2(i, k)$ under `subArcReflectAntipodal k` equals $K_2(3k - i + 1, k)$ for
$i \in [k + 1, 2k]$. -/
theorem image_subArcReflectAntipodal_idxI₂ {i k : ℕ}
    (hi : i ∈ Finset.Icc (k + 1) (2 * k)) :
    (idxI₂ i k).image (subArcReflectAntipodal k) = idxK₂ (3 * k - i + 1) k := by
  apply Finset.coe_inj.mp
  rw [Finset.coe_image]
  exact (bijOn_subArcReflectAntipodal_idxI₂ hi).image_eq

/-- Coordinate swap $(x, y) \mapsto (y, x)$ maps the $m$-th subarc in the first quadrant
($m \in [1, 3k]$) onto the $(3k + 1 - m)$-th subarc. -/
theorem swapCoords_image_openCircleArc_subArcReflectQ₁ {k m : ℕ} (hk : 1 ≤ k)
    (hm : m ∈ Finset.Icc 1 (3 * k)) :
    swapCoords '' openCircleArc (((m - 1 : ℕ) : ℝ) * subArcStep k) ((m : ℝ) * subArcStep k) =
      openCircleArc (((subArcReflectQ₁ k m - 1 : ℕ) : ℝ) * subArcStep k)
        ((subArcReflectQ₁ k m : ℝ) * subArcStep k) := by
  rw [Finset.mem_Icc] at hm
  rw [swapCoords_image_openCircleArc]
  have h1 : π / 2 - (m : ℝ) * subArcStep k =
      ((subArcReflectQ₁ k m - 1 : ℕ) : ℝ) * subArcStep k := by
    have hnat : subArcReflectQ₁ k m - 1 = 3 * k - m := by rw [subArcReflectQ₁_def]; omega
    rw [hnat, Nat.cast_sub hm.2, ← three_mul_subArcStep hk, sub_mul]
  have h2 : π / 2 - ((m - 1 : ℕ) : ℝ) * subArcStep k =
      (subArcReflectQ₁ k m : ℝ) * subArcStep k := by
    have hnat : subArcReflectQ₁ k m = 3 * k - (m - 1) := by rw [subArcReflectQ₁_def]; omega
    rw [hnat, Nat.cast_sub (by omega : m - 1 ≤ 3 * k), ← three_mul_subArcStep hk, sub_mul]
  rw [h1, h2]

/-- Cardinality of `arcBoxes` is preserved under `subArcReflectQ₁ k` on $[1, 3k]$ when $n > 0$ and
$k \ge 1$. -/
theorem card_arcBoxes_subArcReflectQ₁ {n k m : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (hm : m ∈ Finset.Icc 1 (3 * k)) :
    (arcBoxes n (((subArcReflectQ₁ k m - 1 : ℕ) : ℝ) * subArcStep k)
      ((subArcReflectQ₁ k m : ℝ) * subArcStep k)).card =
      (arcBoxes n (((m - 1 : ℕ) : ℝ) * subArcStep k) ((m : ℝ) * subArcStep k)).card := by
  rw [Finset.mem_Icc] at hm
  have h1 : ((subArcReflectQ₁ k m - 1 : ℕ) : ℝ) * subArcStep k =
      π / 2 - (m : ℝ) * subArcStep k := by
    have hnat : subArcReflectQ₁ k m - 1 = 3 * k - m := by rw [subArcReflectQ₁_def]; omega
    rw [hnat, Nat.cast_sub hm.2, ← three_mul_subArcStep hk, sub_mul]
  have h2 : (subArcReflectQ₁ k m : ℝ) * subArcStep k =
      π / 2 - ((m - 1 : ℕ) : ℝ) * subArcStep k := by
    have hnat : subArcReflectQ₁ k m = 3 * k - (m - 1) := by rw [subArcReflectQ₁_def]; omega
    rw [hnat, Nat.cast_sub (by omega : m - 1 ≤ 3 * k), ← three_mul_subArcStep hk, sub_mul]
  rw [h1, h2, card_arcBoxes_pi_div_two_sub hn]

/-- Coordinate swap $(x, y) \mapsto (y, x)$ maps the $m$-th subarc in quadrants $2, 3, 4$
($m \in [3k + 1, 12k]$) onto the $(15k + 1 - m)$-th subarc. -/
theorem swapCoords_image_openCircleArc_subArcReflectAntipodal {k m : ℕ} (hk : 1 ≤ k)
    (hm : m ∈ Finset.Icc (3 * k + 1) (12 * k)) :
    swapCoords '' openCircleArc (((m - 1 : ℕ) : ℝ) * subArcStep k) ((m : ℝ) * subArcStep k) =
      openCircleArc (((subArcReflectAntipodal k m - 1 : ℕ) : ℝ) * subArcStep k)
        ((subArcReflectAntipodal k m : ℝ) * subArcStep k) := by
  rw [Finset.mem_Icc] at hm
  rw [swapCoords_image_openCircleArc, ← openCircleArc_add_two_pi_mul_int _ _ 1]
  have h5pi : π / 2 + 2 * π * ((1 : ℤ) : ℝ) = ((15 * k : ℕ) : ℝ) * subArcStep k := by
    rw [fifteen_mul_subArcStep hk]; push_cast; ring
  have h1 : π / 2 - (m : ℝ) * subArcStep k + 2 * π * ((1 : ℤ) : ℝ) =
      ((subArcReflectAntipodal k m - 1 : ℕ) : ℝ) * subArcStep k := by
    have hnat : subArcReflectAntipodal k m - 1 = 15 * k - m := by
      rw [subArcReflectAntipodal_def]; omega
    rw [hnat, Nat.cast_sub (by omega : m ≤ 15 * k), sub_mul, ← h5pi]; ring
  have h2 : π / 2 - ((m - 1 : ℕ) : ℝ) * subArcStep k + 2 * π * ((1 : ℤ) : ℝ) =
      (subArcReflectAntipodal k m : ℝ) * subArcStep k := by
    have hnat : subArcReflectAntipodal k m = 15 * k - (m - 1) := by
      rw [subArcReflectAntipodal_def]; omega
    rw [hnat, Nat.cast_sub (by omega : m - 1 ≤ 15 * k), sub_mul, ← h5pi]; ring
  rw [h1, h2]

/-- Cardinality of `arcBoxes` is preserved under `subArcReflectAntipodal k` on $[3k + 1, 12k]$ when
$n > 0$ and $k \ge 1$. -/
theorem card_arcBoxes_subArcReflectAntipodal {n k m : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (hm : m ∈ Finset.Icc (3 * k + 1) (12 * k)) :
    (arcBoxes n (((subArcReflectAntipodal k m - 1 : ℕ) : ℝ) * subArcStep k)
      ((subArcReflectAntipodal k m : ℝ) * subArcStep k)).card =
      (arcBoxes n (((m - 1 : ℕ) : ℝ) * subArcStep k) ((m : ℝ) * subArcStep k)).card := by
  rw [Finset.mem_Icc] at hm
  have h5pi : π / 2 + 2 * π * ((1 : ℤ) : ℝ) = ((15 * k : ℕ) : ℝ) * subArcStep k := by
    rw [fifteen_mul_subArcStep hk]; push_cast; ring
  have h1 : ((subArcReflectAntipodal k m - 1 : ℕ) : ℝ) * subArcStep k =
      (π / 2 - (m : ℝ) * subArcStep k) + 2 * π * ((1 : ℤ) : ℝ) := by
    have hnat : subArcReflectAntipodal k m - 1 = 15 * k - m := by
      rw [subArcReflectAntipodal_def]; omega
    rw [hnat, Nat.cast_sub (by omega : m ≤ 15 * k), sub_mul, ← h5pi]; ring
  have h2 : (subArcReflectAntipodal k m : ℝ) * subArcStep k =
      (π / 2 - ((m - 1 : ℕ) : ℝ) * subArcStep k) + 2 * π * ((1 : ℤ) : ℝ) := by
    have hnat : subArcReflectAntipodal k m = 15 * k - (m - 1) := by
      rw [subArcReflectAntipodal_def]; omega
    rw [hnat, Nat.cast_sub (by omega : m - 1 ≤ 15 * k), sub_mul, ← h5pi]; ring
  rw [h1, h2, arcBoxes_add_two_pi_mul_int, card_arcBoxes_pi_div_two_sub hn]

/-! ### Telescoping subarc brackets and trigonometric sums $S_1, S_2', S_2''$ -/

/-- Telescoping subarc bracket $[f]_I = \sum_{m \in I} (f(m\gamma) - f((m-1)\gamma))$ of a function
$f : \mathbb{R} \to \mathbb{R}$ over a finite set $I \subseteq \mathbb{N}$ at mesh step
$\gamma = \mathrm{subArcStep}(k)$. -/
noncomputable def subArcBracket (f : ℝ → ℝ) (I : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ m ∈ I, (f ((m : ℝ) * subArcStep k) - f (((m - 1 : ℕ) : ℝ) * subArcStep k))

/-- Definitional formula for `subArcBracket`. -/
theorem subArcBracket_def (f : ℝ → ℝ) (I : Finset ℕ) (k : ℕ) :
    subArcBracket f I k =
      ∑ m ∈ I, (f ((m : ℝ) * subArcStep k) - f (((m - 1 : ℕ) : ℝ) * subArcStep k)) := by rfl

/-- `subArcBracket` over the empty index set vanishes. -/
@[simp]
theorem subArcBracket_empty (f : ℝ → ℝ) (k : ℕ) : subArcBracket f ∅ k = 0 := by
  rw [subArcBracket_def, Finset.sum_empty]

/-- Additivity of `subArcBracket` across disjoint finite index sets. -/
theorem subArcBracket_union {f : ℝ → ℝ} {I J : Finset ℕ} (hIJ : Disjoint I J) (k : ℕ) :
    subArcBracket f (I ∪ J) k = subArcBracket f I k + subArcBracket f J k := by
  rw [subArcBracket_def, subArcBracket_def, subArcBracket_def, Finset.sum_union hIJ]

/-- Telescoping identity for `subArcBracket` on an integer interval $I = [a, b]_{\mathbb{Z}}$:
whenever $1 \le a$ and $a - 1 \le b$ (including the empty boundary case $b = a - 1$),
$[f]_{[a,b]_{\mathbb{Z}}} = f(b \gamma) - f((a - 1) \gamma)$. -/
theorem subArcBracket_Icc {f : ℝ → ℝ} {a b : ℕ} (ha : 1 ≤ a) (hab : a - 1 ≤ b) (k : ℕ) :
    subArcBracket f (Finset.Icc a b) k =
      f ((b : ℝ) * subArcStep k) - f (((a - 1 : ℕ) : ℝ) * subArcStep k) := by
  rw [subArcBracket_def]
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
  · clear hab
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = a + d := ⟨b - a, by omega⟩
    clear hlt
    induction d with
    | zero =>
      simp
    | succ d ih =>
      have htop : a + (d + 1) = (a + d) + 1 := by omega
      rw [htop, Finset.sum_Icc_succ_top (by omega : a ≤ a + d + 1), ih, Nat.add_sub_cancel]
      ring

private noncomputable def qTrig₁ (t : ℝ) : ℝ := Real.sin t - Real.cos t

/-- First quadrant trigonometric sum $S_1(k)$ over $i \in [1, k]$ pairing first-quadrant subarc
increments of $\sin t - \cos t$ with antipodal second- and third-quadrant brackets on $I_1(i, k)$
and $J_1(i, k)$. -/
noncomputable def trigSumS₁ (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 k,
    ((Real.sin ((i : ℝ) * subArcStep k) - Real.cos ((i : ℝ) * subArcStep k)) -
      (Real.sin (((i - 1 : ℕ) : ℝ) * subArcStep k) -
        Real.cos (((i - 1 : ℕ) : ℝ) * subArcStep k))) *
      (subArcBracket (fun t ↦ -Real.sin t - Real.cos t) (idxI₁ i k) k +
        subArcBracket (fun t ↦ -Real.sin t + Real.cos t) (idxJ₁ i k) k)

/-- Definitional formula for `trigSumS₁`. -/
theorem trigSumS₁_def (k : ℕ) :
    trigSumS₁ k = ∑ i ∈ Finset.Icc 1 k,
      ((Real.sin ((i : ℝ) * subArcStep k) - Real.cos ((i : ℝ) * subArcStep k)) -
        (Real.sin (((i - 1 : ℕ) : ℝ) * subArcStep k) -
          Real.cos (((i - 1 : ℕ) : ℝ) * subArcStep k))) *
        (subArcBracket (fun t ↦ -Real.sin t - Real.cos t) (idxI₁ i k) k +
          subArcBracket (fun t ↦ -Real.sin t + Real.cos t) (idxJ₁ i k) k) := by rfl

/-- Second-regime trigonometric sum $S_2'(k)$ over $i \in [k + 1, 2k]$ pairing first-quadrant subarc
increments of $\sin t - \cos t$ with the second-quadrant bracket on $I_2(i, k)$. -/
noncomputable def trigSumS₂₁ (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc (k + 1) (2 * k),
    ((Real.sin ((i : ℝ) * subArcStep k) - Real.cos ((i : ℝ) * subArcStep k)) -
      (Real.sin (((i - 1 : ℕ) : ℝ) * subArcStep k) -
        Real.cos (((i - 1 : ℕ) : ℝ) * subArcStep k))) *
      subArcBracket (fun t ↦ -Real.sin t - Real.cos t) (idxI₂ i k) k

/-- Definitional formula for `trigSumS₂₁`. -/
theorem trigSumS₂₁_def (k : ℕ) :
    trigSumS₂₁ k = ∑ i ∈ Finset.Icc (k + 1) (2 * k),
      ((Real.sin ((i : ℝ) * subArcStep k) - Real.cos ((i : ℝ) * subArcStep k)) -
        (Real.sin (((i - 1 : ℕ) : ℝ) * subArcStep k) -
          Real.cos (((i - 1 : ℕ) : ℝ) * subArcStep k))) *
        subArcBracket (fun t ↦ -Real.sin t - Real.cos t) (idxI₂ i k) k := by rfl

/-- Second-regime trigonometric sum $S_2''(k)$ over $i \in [k + 1, 2k]$ pairing first-quadrant
subarc increments of $\sin t - \cos t$ with the full third-quadrant bracket on $J_2(k)$. -/
noncomputable def trigSumS₂₂ (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc (k + 1) (2 * k),
    ((Real.sin ((i : ℝ) * subArcStep k) - Real.cos ((i : ℝ) * subArcStep k)) -
      (Real.sin (((i - 1 : ℕ) : ℝ) * subArcStep k) -
        Real.cos (((i - 1 : ℕ) : ℝ) * subArcStep k))) *
      subArcBracket (fun t ↦ -Real.sin t + Real.cos t) (idxJ₂ k) k

/-- Definitional formula for `trigSumS₂₂`. -/
theorem trigSumS₂₂_def (k : ℕ) :
    trigSumS₂₂ k = ∑ i ∈ Finset.Icc (k + 1) (2 * k),
      ((Real.sin ((i : ℝ) * subArcStep k) - Real.cos ((i : ℝ) * subArcStep k)) -
        (Real.sin (((i - 1 : ℕ) : ℝ) * subArcStep k) -
          Real.cos (((i - 1 : ℕ) : ℝ) * subArcStep k))) *
        subArcBracket (fun t ↦ -Real.sin t + Real.cos t) (idxJ₂ k) k := by rfl

/-- Explicit endpoint-difference formula for `trigSumS₁ k`. -/
theorem trigSumS₁_eq_endpoint_diff (k : ℕ) :
    trigSumS₁ k = ∑ i ∈ Finset.Icc 1 k,
      ((Real.sin ((i : ℝ) * subArcStep k) - Real.cos ((i : ℝ) * subArcStep k)) -
        (Real.sin (((i - 1 : ℕ) : ℝ) * subArcStep k) -
          Real.cos (((i - 1 : ℕ) : ℝ) * subArcStep k))) *
        (((-Real.sin (((6 * k : ℕ) : ℝ) * subArcStep k) -
            Real.cos (((6 * k : ℕ) : ℝ) * subArcStep k)) -
          (-Real.sin (((4 * k + i : ℕ) : ℝ) * subArcStep k) -
            Real.cos (((4 * k + i : ℕ) : ℝ) * subArcStep k))) +
         ((-Real.sin (((8 * k + i - 1 : ℕ) : ℝ) * subArcStep k) +
            Real.cos (((8 * k + i - 1 : ℕ) : ℝ) * subArcStep k)) -
          (-Real.sin (((6 * k : ℕ) : ℝ) * subArcStep k) +
            Real.cos (((6 * k : ℕ) : ℝ) * subArcStep k)))) := by
  rw [trigSumS₁_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hk : 1 ≤ k := by rw [Finset.mem_Icc] at hi; omega
  have hbds := idxI₁_idxJ₁_bounds hk hi
  rw [idxI₁_def, idxJ₁_def, subArcBracket_Icc (by omega) (by omega),
    subArcBracket_Icc (by omega) hbds.2.2.2]
  simp only [Nat.add_sub_cancel]

/-- Explicit endpoint-difference formula for `trigSumS₂₁ k`. -/
theorem trigSumS₂₁_eq_endpoint_diff (k : ℕ) :
    trigSumS₂₁ k = ∑ i ∈ Finset.Icc (k + 1) (2 * k),
      ((Real.sin ((i : ℝ) * subArcStep k) - Real.cos ((i : ℝ) * subArcStep k)) -
        (Real.sin (((i - 1 : ℕ) : ℝ) * subArcStep k) -
          Real.cos (((i - 1 : ℕ) : ℝ) * subArcStep k))) *
        ((-Real.sin (((6 * k : ℕ) : ℝ) * subArcStep k) -
            Real.cos (((6 * k : ℕ) : ℝ) * subArcStep k)) -
          (-Real.sin (((4 * k + i : ℕ) : ℝ) * subArcStep k) -
            Real.cos (((4 * k + i : ℕ) : ℝ) * subArcStep k))) := by
  rw [trigSumS₂₁_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hk : 1 ≤ k := by rw [Finset.mem_Icc] at hi; omega
  have hbds := idxI₂_idxJ₂_idxK₂_bounds hk hi
  rw [idxI₂_def, subArcBracket_Icc (by omega) (by omega), Nat.add_sub_cancel]

/-- Explicit endpoint-difference formula for `trigSumS₂₂ k`. -/
theorem trigSumS₂₂_eq_endpoint_diff (k : ℕ) :
    trigSumS₂₂ k = ∑ i ∈ Finset.Icc (k + 1) (2 * k),
      ((Real.sin ((i : ℝ) * subArcStep k) - Real.cos ((i : ℝ) * subArcStep k)) -
        (Real.sin (((i - 1 : ℕ) : ℝ) * subArcStep k) -
          Real.cos (((i - 1 : ℕ) : ℝ) * subArcStep k))) *
        ((-Real.sin (((9 * k : ℕ) : ℝ) * subArcStep k) +
            Real.cos (((9 * k : ℕ) : ℝ) * subArcStep k)) -
          (-Real.sin (((6 * k : ℕ) : ℝ) * subArcStep k) +
            Real.cos (((6 * k : ℕ) : ℝ) * subArcStep k))) := by
  rw [trigSumS₂₂_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hk : 1 ≤ k := by rw [Finset.mem_Icc] at hi; omega
  rw [idxJ₂_def, subArcBracket_Icc (by omega) (by omega), Nat.add_sub_cancel]

/-! ### Abel summation infrastructure and Lipschitz integral bounds -/

private theorem abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
  have h2 : |Real.cos ((x + y) / 2)| ≤ 1 := Real.abs_cos_le_one _
  have h3 : |(x - y) / 2| = |x - y| / 2 := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h3] at h1
  nlinarith [abs_nonneg (Real.sin ((x - y) / 2))]

private theorem abs_cos_sub_cos_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  rw [Real.cos_sub_cos, show -2 * Real.sin ((x + y) / 2) * Real.sin ((x - y) / 2) =
    -(2 * Real.sin ((x + y) / 2) * Real.sin ((x - y) / 2)) by ring, abs_neg, abs_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 : |Real.sin ((x + y) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
  have h3 : |(x - y) / 2| = |x - y| / 2 := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h3] at h2
  nlinarith [abs_nonneg (Real.sin ((x - y) / 2))]

private theorem abs_qTrig₁_sub_le (x y : ℝ) : |qTrig₁ x - qTrig₁ y| ≤ 2 * |x - y| := by
  dsimp [qTrig₁]
  calc |(Real.sin x - Real.cos x) - (Real.sin y - Real.cos y)|
      = |(Real.sin x - Real.sin y) - (Real.cos x - Real.cos y)| := by ring_nf
    _ ≤ |Real.sin x - Real.sin y| + |Real.cos x - Real.cos y| := abs_sub _ _
    _ ≤ |x - y| + |x - y| := add_le_add (abs_sin_sub_sin_le x y) (abs_cos_sub_cos_le x y)
    _ = 2 * |x - y| := by ring

private noncomputable def aSeq (k : ℕ) (i : ℕ) : ℝ :=
  qTrig₁ ((i : ℝ) * subArcStep k) - qTrig₁ (((i - 1 : ℕ) : ℝ) * subArcStep k)

private theorem seqPartialSum_aSeq (k : ℕ) (x : ℝ) :
    seqPartialSum (aSeq k) x = qTrig₁ ((⌊x⌋₊ : ℝ) * subArcStep k) + 1 := by
  rw [seqPartialSum_def]
  rcases Nat.eq_zero_or_pos ⌊x⌋₊ with h0 | hpos
  · rw [h0, Finset.Icc_eq_empty (by omega), Finset.sum_empty, Nat.cast_zero, zero_mul]
    simp [qTrig₁]
  · change subArcBracket qTrig₁ (Finset.Icc 1 ⌊x⌋₊) k = _
    rw [subArcBracket_Icc le_rfl (by omega : 1 - 1 ≤ ⌊x⌋₊)]
    simp [qTrig₁]

private theorem abs_aSeq_eq {k i : ℕ} (hk : 1 ≤ k) (hi : i ∈ Finset.Icc 1 (2 * k)) :
    |aSeq k i| = aSeq k i := by
  rw [Finset.mem_Icc] at hi
  apply abs_of_nonneg
  dsimp [aSeq, qTrig₁]
  have hγ : 0 < subArcStep k := subArcStep_pos hk
  have ha : 0 ≤ ((i - 1 : ℕ) : ℝ) * subArcStep k := by positivity
  have hab : ((i - 1 : ℕ) : ℝ) * subArcStep k ≤ (i : ℝ) * subArcStep k :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hγ.le
  have hb : (i : ℝ) * subArcStep k ≤ π / 2 := by
    calc (i : ℝ) * subArcStep k
        ≤ ((3 * k : ℕ) : ℝ) * subArcStep k :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hγ.le
      _ = π / 2 := three_mul_subArcStep hk
  have hsin : Real.sin (((i - 1 : ℕ) : ℝ) * subArcStep k) ≤ Real.sin ((i : ℝ) * subArcStep k) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hb hab
  have hcos : Real.cos ((i : ℝ) * subArcStep k) ≤ Real.cos (((i - 1 : ℕ) : ℝ) * subArcStep k) :=
    Real.cos_le_cos_of_nonneg_of_le_pi ha (by linarith [Real.pi_pos]) hab
  linarith

private theorem intervalIntegrable_qTrig₁_floor_mul (k : ℕ) {φ' : ℝ → ℝ} {l m : ℕ} (hlm : l ≤ m)
    (hφ' : ContinuousOn φ' (Icc (l : ℝ) m)) :
    IntervalIntegrable (fun t ↦ qTrig₁ ((⌊t⌋₊ : ℝ) * subArcStep k) * φ' t) volume (l : ℝ) m := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = l + d := ⟨m - l, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have hle : ((l + d : ℕ) : ℝ) ≤ ((l + (d + 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have hstep : IntervalIntegrable (fun t ↦ qTrig₁ ((⌊t⌋₊ : ℝ) * subArcStep k) * φ' t) volume
        ((l + d : ℕ) : ℝ) ((l + (d + 1) : ℕ) : ℝ) := by
      refine (((hφ'.mono (Icc_subset_Icc (Nat.cast_le.mpr (by omega))
        le_rfl)).intervalIntegrable_of_Icc hle).const_mul
          (qTrig₁ (((l + d : ℕ) : ℝ) * subArcStep k))).congr_ae ?_
      rw [Set.uIoc_of_le hle, ← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
      have hfl : ⌊t⌋₊ = l + d :=
        (Nat.floor_eq_iff (Nat.cast_nonneg (l + d) |>.trans ht.1.le)).mpr
          ⟨ht.1.le, by simpa [add_assoc] using ht.2⟩
      rw [hfl]
    exact (ih (by omega)
      (hφ'.mono (Icc_subset_Icc le_rfl (Nat.cast_le.mpr (by omega))))).trans hstep

private theorem sum_Ioc_aSeq_mul_eq (k : ℕ) {φ φ' : ℝ → ℝ} {l m : ℕ} (hlm : l ≤ m)
    (hφ : ∀ t ∈ Icc (l : ℝ) m, HasDerivAt φ (φ' t) t)
    (hφ' : ContinuousOn φ' (Icc (l : ℝ) m)) :
    ∑ i ∈ Finset.Ioc l m, aSeq k i * φ i =
      (qTrig₁ ((m : ℝ) * subArcStep k) * φ m - qTrig₁ ((l : ℝ) * subArcStep k) * φ l) -
        ∫ t in (l : ℝ)..m, qTrig₁ ((⌊t⌋₊ : ℝ) * subArcStep k) * φ' t := by
  rw [sum_Ioc_mul_eq_sub_integral_hasDerivAt (aSeq k) hlm hφ hφ']
  have hle : (l : ℝ) ≤ m := Nat.cast_le.mpr hlm
  have hint1 : IntervalIntegrable (fun t ↦ qTrig₁ ((⌊t⌋₊ : ℝ) * subArcStep k) * φ' t)
      volume (l : ℝ) m := intervalIntegrable_qTrig₁_floor_mul k hlm hφ'
  have hint2 : IntervalIntegrable φ' volume (l : ℝ) m := hφ'.intervalIntegrable_of_Icc hle
  have hint_ftc : ∫ t in (l : ℝ)..m, φ' t = φ m - φ l :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hφ t (by rwa [Set.uIcc_of_le hle] at ht)) hint2
  have hcongr : (∫ t in (l : ℝ)..m, seqPartialSum (aSeq k) t * φ' t) =
      (∫ t in (l : ℝ)..m, qTrig₁ ((⌊t⌋₊ : ℝ) * subArcStep k) * φ' t) + (φ m - φ l) := by
    have heq : (fun t ↦ seqPartialSum (aSeq k) t * φ' t) =
        fun t ↦ qTrig₁ ((⌊t⌋₊ : ℝ) * subArcStep k) * φ' t + φ' t := by
      ext t; rw [seqPartialSum_aSeq]; ring
    rw [heq, intervalIntegral.integral_add hint1 hint2, hint_ftc]
  rw [hcongr, seqPartialSum_aSeq, seqPartialSum_aSeq, Nat.floor_natCast, Nat.floor_natCast]
  ring

private theorem abs_step_integral_sub_smooth_le (k : ℕ) {φ' : ℝ → ℝ} {l m : ℕ} (hlm : l ≤ m)
    (hφ' : ContinuousOn φ' (Icc (l : ℝ) m)) {M : ℝ}
    (hbd : ∀ t ∈ Icc (l : ℝ) m, |φ' t| ≤ M * subArcStep k) :
    |(∫ t in (l : ℝ)..m, qTrig₁ ((⌊t⌋₊ : ℝ) * subArcStep k) * φ' t) -
      (∫ t in (l : ℝ)..m, qTrig₁ (t * subArcStep k) * φ' t)| ≤
        2 * M * subArcStep k ^ 2 * ((m : ℝ) - l) := by
  have hle : (l : ℝ) ≤ m := Nat.cast_le.mpr hlm
  have hγ : 0 ≤ subArcStep k := subArcStep_nonneg k
  have hint1 := intervalIntegrable_qTrig₁_floor_mul k hlm hφ'
  have hcont_q1 : Continuous (fun t : ℝ ↦ qTrig₁ (t * subArcStep k)) := by
    unfold qTrig₁; fun_prop
  have hint2 : IntervalIntegrable (fun t ↦ qTrig₁ (t * subArcStep k) * φ' t) volume (l : ℝ) m :=
    (hcont_q1.continuousOn.mul hφ').intervalIntegrable_of_Icc hle
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hp_bd : ∀ t ∈ Set.uIoc (l : ℝ) m,
      ‖qTrig₁ ((⌊t⌋₊ : ℝ) * subArcStep k) * φ' t - qTrig₁ (t * subArcStep k) * φ' t‖ ≤
        2 * M * subArcStep k ^ 2 := by
    intro t ht
    rw [Set.uIoc_of_le hle] at ht
    have ht0 : 0 ≤ t := (Nat.cast_nonneg l).trans ht.1.le
    have hfl_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have hlt_fl : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    have hdiff : |((⌊t⌋₊ : ℝ) * subArcStep k) - t * subArcStep k| ≤ subArcStep k := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hγ]
      have : |(⌊t⌋₊ : ℝ) - t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
    have hq := abs_qTrig₁_sub_le ((⌊t⌋₊ : ℝ) * subArcStep k) (t * subArcStep k)
    have hp := hbd t ⟨ht.1.le, ht.2⟩
    calc |qTrig₁ ((⌊t⌋₊ : ℝ) * subArcStep k) - qTrig₁ (t * subArcStep k)| * |φ' t|
        ≤ (2 * subArcStep k) * (M * subArcStep k) :=
          mul_le_mul (hq.trans (by linarith)) hp (abs_nonneg _) (mul_nonneg zero_le_two hγ)
      _ = 2 * M * subArcStep k ^ 2 := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hp_bd
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at hnorm

/-! ### Trigonometric antiderivatives and special-angle evaluations -/

private theorem sin_two_pi_div_three : Real.sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

private theorem cos_two_pi_div_three : Real.cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring

private theorem sin_five_pi_div_six : Real.sin (5 * π / 6) = 1 / 2 := by
  rw [show 5 * π / 6 = π - π / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]

private theorem cos_five_pi_div_six : Real.cos (5 * π / 6) = -√3 / 2 := by
  rw [show 5 * π / 6 = π - π / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]; ring

private theorem sin_four_pi_div_three : Real.sin (4 * π / 3) = -√3 / 2 := by
  rw [show 4 * π / 3 = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]; ring

private theorem cos_four_pi_div_three : Real.cos (4 * π / 3) = -1 / 2 := by
  rw [show 4 * π / 3 = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]; ring

private theorem sin_three_pi_div_two : Real.sin (3 * π / 2) = -1 := by
  rw [show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]

private theorem cos_three_pi_div_two : Real.cos (3 * π / 2) = 0 := by
  rw [show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]

private theorem sin_five_pi_div_three : Real.sin (5 * π / 3) = -√3 / 2 := by
  rw [show 5 * π / 3 = 2 * π - π / 3 by ring, Real.sin_two_pi_sub, Real.sin_pi_div_three]; ring

private theorem cos_five_pi_div_three : Real.cos (5 * π / 3) = 1 / 2 := by
  rw [show 5 * π / 3 = 2 * π - π / 3 by ring, Real.cos_two_pi_sub, Real.cos_pi_div_three]

private theorem sin_eight_pi_div_three : Real.sin (8 * π / 3) = √3 / 2 := by
  rw [show 8 * π / 3 = 2 * π / 3 + 2 * π by ring, Real.sin_add_two_pi, sin_two_pi_div_three]

private theorem cos_eight_pi_div_three : Real.cos (8 * π / 3) = -1 / 2 := by
  rw [show 8 * π / 3 = 2 * π / 3 + 2 * π by ring, Real.cos_add_two_pi, cos_two_pi_div_three]

private theorem sin_three_pi : Real.sin (3 * π) = 0 := by
  rw [show 3 * π = π + 2 * π by ring, Real.sin_add_two_pi, Real.sin_pi]

private theorem cos_three_pi : Real.cos (3 * π) = -1 := by
  rw [show 3 * π = π + 2 * π by ring, Real.cos_add_two_pi, Real.cos_pi]

private noncomputable def primQ₂ (u : ℝ) : ℝ :=
  u / 2 + Real.cos (2 * u) / 4 - √3 / 4 * Real.sin (2 * u)

private theorem hasDerivAt_primQ₂ (u : ℝ) :
    HasDerivAt primQ₂ (qTrig₁ (u - 2 * π / 3) * (Real.cos u - Real.sin u)) u := by
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by
    simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  have hd : HasDerivAt primQ₂
      (1 / 2 - Real.sin (2 * u) / 2 - √3 / 2 * Real.cos (2 * u)) u := by
    unfold primQ₂
    exact (((hasDerivAt_id u).div_const (2 : ℝ)).add
      (h2.cos.div_const (4 : ℝ)) |>.sub (h2.sin.const_mul (√3 / 4))).congr_deriv (by ring)
  refine hd.congr_deriv ?_
  dsimp [qTrig₁]
  rw [Real.sin_sub, Real.cos_sub, sin_two_pi_div_three, cos_two_pi_div_three,
    Real.sin_two_mul, Real.cos_two_mul']
  linear_combination (-(1 : ℝ) / 2) * Real.sin_sq_add_cos_sq u

private noncomputable def primQ₃ (u : ℝ) : ℝ :=
  √3 / 2 * u - √3 / 4 * Real.cos (2 * u) + Real.sin (2 * u) / 4

private theorem hasDerivAt_primQ₃ (u : ℝ) :
    HasDerivAt primQ₃ (qTrig₁ (u - 4 * π / 3) * (Real.cos u + Real.sin u)) u := by
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by
    simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  have hd : HasDerivAt primQ₃
      (√3 / 2 + √3 / 2 * Real.sin (2 * u) + Real.cos (2 * u) / 2) u := by
    unfold primQ₃
    exact (((hasDerivAt_id u).const_mul (√3 / 2)).sub
      (h2.cos.const_mul (√3 / 4)) |>.add (h2.sin.div_const (4 : ℝ))).congr_deriv (by ring)
  refine hd.congr_deriv ?_
  dsimp [qTrig₁]
  rw [Real.sin_sub, Real.cos_sub, sin_four_pi_div_three, cos_four_pi_div_three,
    Real.sin_two_mul, Real.cos_two_mul']
  linear_combination (-√3 / 2) * Real.sin_sq_add_cos_sq u

/-! ### Closed-form asymptotic evaluation of $S_1$ -/

private noncomputable def auxG₁ (k : ℕ) (t : ℝ) : ℝ :=
  Real.sin (2 * π / 3 + subArcStep k * t) + Real.cos (2 * π / 3 + subArcStep k * t) -
    Real.sin (4 * π / 3 + subArcStep k * t) + Real.cos (4 * π / 3 + subArcStep k * t)

private noncomputable def auxG₁' (k : ℕ) (t : ℝ) : ℝ :=
  subArcStep k * (Real.cos (2 * π / 3 + subArcStep k * t) -
    Real.sin (2 * π / 3 + subArcStep k * t) -
    Real.cos (4 * π / 3 + subArcStep k * t) -
    Real.sin (4 * π / 3 + subArcStep k * t))

private theorem hasDerivAt_auxG₁ (k : ℕ) (t : ℝ) :
    HasDerivAt (auxG₁ k) (auxG₁' k t) t := by
  unfold auxG₁ auxG₁'
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * π / 3 + subArcStep k * x) (subArcStep k) t := by
    simpa using ((hasDerivAt_id t).const_mul (subArcStep k)).const_add (2 * π / 3)
  have h2 : HasDerivAt (fun x : ℝ ↦ 4 * π / 3 + subArcStep k * x) (subArcStep k) t := by
    simpa using ((hasDerivAt_id t).const_mul (subArcStep k)).const_add (4 * π / 3)
  exact ((h1.sin.add h1.cos).sub h2.sin |>.add h2.cos).congr_deriv (by ring)

private theorem abs_auxG₁'_le (k : ℕ) (t : ℝ) : |auxG₁' k t| ≤ 4 * subArcStep k := by
  dsimp [auxG₁']
  rw [abs_mul, abs_of_nonneg (subArcStep_nonneg k)]
  have hbd : |Real.cos (2 * π / 3 + subArcStep k * t) -
      Real.sin (2 * π / 3 + subArcStep k * t) -
      Real.cos (4 * π / 3 + subArcStep k * t) -
      Real.sin (4 * π / 3 + subArcStep k * t)| ≤ 4 := by
    have c1 := abs_le.mp (Real.abs_cos_le_one (2 * π / 3 + subArcStep k * t))
    have s1 := abs_le.mp (Real.abs_sin_le_one (2 * π / 3 + subArcStep k * t))
    have c2 := abs_le.mp (Real.abs_cos_le_one (4 * π / 3 + subArcStep k * t))
    have s2 := abs_le.mp (Real.abs_sin_le_one (4 * π / 3 + subArcStep k * t))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith [subArcStep_nonneg k]

private theorem smooth_integral_auxG₁_eq {k : ℕ} (hk : 1 ≤ k) :
    ∫ t in (0 : ℝ)..k, qTrig₁ (t * subArcStep k) * auxG₁' k t =
      (1 + π / 3) / 4 - π * √3 / 12 := by
  set F : ℝ → ℝ := fun t ↦ primQ₂ (2 * π / 3 + subArcStep k * t) -
    primQ₃ (4 * π / 3 + subArcStep k * t)
  have hderiv : ∀ t, HasDerivAt F (qTrig₁ (t * subArcStep k) * auxG₁' k t) t := by
    intro t
    have hlin1 : HasDerivAt (fun x : ℝ ↦ 2 * π / 3 + subArcStep k * x) (subArcStep k) t := by
      simpa using ((hasDerivAt_id t).const_mul (subArcStep k)).const_add (2 * π / 3)
    have hlin2 : HasDerivAt (fun x : ℝ ↦ 4 * π / 3 + subArcStep k * x) (subArcStep k) t := by
      simpa using ((hasDerivAt_id t).const_mul (subArcStep k)).const_add (4 * π / 3)
    have hd := ((hasDerivAt_primQ₂ _).comp t hlin1).sub ((hasDerivAt_primQ₃ _).comp t hlin2)
    refine hd.congr_deriv ?_
    have heq1 : 2 * π / 3 + subArcStep k * t - 2 * π / 3 = t * subArcStep k := by ring
    have heq2 : 4 * π / 3 + subArcStep k * t - 4 * π / 3 = t * subArcStep k := by ring
    rw [heq1, heq2]; dsimp [auxG₁']; ring
  have hint : IntervalIntegrable (fun t ↦ qTrig₁ (t * subArcStep k) * auxG₁' k t) volume 0 k := by
    apply Continuous.intervalIntegrable
    unfold qTrig₁ auxG₁'; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint]
  have hkγ : subArcStep k * (k : ℝ) = π / 6 := by rw [mul_comm, natCast_mul_subArcStep hk]
  dsimp [F, primQ₂, primQ₃]
  rw [hkγ, mul_zero, add_zero, add_zero,
    show 2 * π / 3 + π / 6 = 5 * π / 6 by ring,
    show 4 * π / 3 + π / 6 = 3 * π / 2 by ring,
    show 2 * (5 * π / 6) = 5 * π / 3 by ring,
    show 2 * (3 * π / 2) = 3 * π by ring,
    show 2 * (2 * π / 3) = 4 * π / 3 by ring,
    show 2 * (4 * π / 3) = 8 * π / 3 by ring,
    cos_five_pi_div_three, sin_five_pi_div_three, cos_three_pi, sin_three_pi,
    cos_four_pi_div_three, sin_four_pi_div_three, cos_eight_pi_div_three, sin_eight_pi_div_three]
  ring

/-- Explicit $O(1/k)$ error bound for the first-quadrant trigonometric sum $S_1(k)$: there exists
$C > 0$ such that for all $k \ge 1$,
$|S_1(k) - (39 - 12\sqrt{3} + \pi(\sqrt{3} - 1)) / 12| \le C / k$. -/
theorem exists_abs_trigSumS₁_sub_le :
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k →
      |trigSumS₁ k - (39 - 12 * √3 + π * (√3 - 1)) / 12| ≤ C / (k : ℝ) := by
  refine ⟨π + π ^ 2 / 4, by positivity, fun k hk ↦ ?_⟩
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  -- Step 1: Rewrite trigSumS₁ using endpoint differences and approximate g(i) by auxG₁ k i.
  let gExact : ℕ → ℝ := fun i ↦
    ((-Real.sin (((6 * k : ℕ) : ℝ) * subArcStep k) -
        Real.cos (((6 * k : ℕ) : ℝ) * subArcStep k)) -
      (-Real.sin (((4 * k + i : ℕ) : ℝ) * subArcStep k) -
        Real.cos (((4 * k + i : ℕ) : ℝ) * subArcStep k))) +
     ((-Real.sin (((8 * k + i - 1 : ℕ) : ℝ) * subArcStep k) +
        Real.cos (((8 * k + i - 1 : ℕ) : ℝ) * subArcStep k)) -
      (-Real.sin (((6 * k : ℕ) : ℝ) * subArcStep k) +
        Real.cos (((6 * k : ℕ) : ℝ) * subArcStep k)))
  have hS1_eq : trigSumS₁ k = ∑ i ∈ Finset.Icc 1 k, aSeq k i * gExact i :=
    trigSumS₁_eq_endpoint_diff k
  have hg_diff : ∀ i ∈ Finset.Icc 1 k, |gExact i - (2 + auxG₁ k i)| ≤ 2 * subArcStep k := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    dsimp [gExact, auxG₁]
    have h6 : ((6 * k : ℕ) : ℝ) * subArcStep k = π := six_mul_subArcStep hk
    have h4 : ((4 * k + i : ℕ) : ℝ) * subArcStep k = 2 * π / 3 + subArcStep k * i := by
      rw [Nat.cast_add, add_mul, four_mul_subArcStep hk, mul_comm (i : ℝ)]
    have h8 : ((8 * k + i - 1 : ℕ) : ℝ) * subArcStep k =
        4 * π / 3 + subArcStep k * i - subArcStep k := by
      rw [Nat.cast_sub (by omega : 1 ≤ 8 * k + i), Nat.cast_add, Nat.cast_one, sub_mul, add_mul,
        eight_mul_subArcStep hk, one_mul, mul_comm (i : ℝ)]
    rw [h6, h4, h8, Real.sin_pi, Real.cos_pi]
    set θ := 4 * π / 3 + subArcStep k * i
    have hrew : ((-0 - -1 - (-Real.sin (2 * π / 3 + subArcStep k * i) -
          Real.cos (2 * π / 3 + subArcStep k * i))) +
        ((-Real.sin (θ - subArcStep k) + Real.cos (θ - subArcStep k)) - (-0 + -1))) -
        (2 + (Real.sin (2 * π / 3 + subArcStep k * i) + Real.cos (2 * π / 3 + subArcStep k * i) -
          Real.sin θ + Real.cos θ)) =
        (Real.sin θ - Real.sin (θ - subArcStep k)) +
          (Real.cos (θ - subArcStep k) - Real.cos θ) := by ring
    rw [hrew]
    calc |(Real.sin θ - Real.sin (θ - subArcStep k)) +
          (Real.cos (θ - subArcStep k) - Real.cos θ)|
        ≤ |Real.sin θ - Real.sin (θ - subArcStep k)| +
            |Real.cos (θ - subArcStep k) - Real.cos θ| := abs_add_le _ _
      _ ≤ |θ - (θ - subArcStep k)| + |(θ - subArcStep k) - θ| :=
          add_le_add (abs_sin_sub_sin_le _ _) (abs_cos_sub_cos_le _ _)
      _ = 2 * subArcStep k := by
          rw [show θ - (θ - subArcStep k) = subArcStep k by ring,
            show (θ - subArcStep k) - θ = -subArcStep k by ring, abs_neg,
            abs_of_nonneg (subArcStep_nonneg k)]; ring
  -- Step 2: Sum of aSeq k over [1, k] is (3 - √3)/2 ≤ 2.
  have hsum_aSeq : ∑ i ∈ Finset.Icc 1 k, aSeq k i = (3 - √3) / 2 := by
    change subArcBracket qTrig₁ (Finset.Icc 1 k) k = (3 - √3) / 2
    rw [subArcBracket_Icc le_rfl (by omega : 1 - 1 ≤ k), natCast_mul_subArcStep hk]
    simp only [qTrig₁, Nat.sub_self, Nat.cast_zero, zero_mul, Real.sin_zero, Real.cos_zero,
      Real.sin_pi_div_six, Real.cos_pi_div_six]
    ring
  have hshift_err : |trigSumS₁ k - ∑ i ∈ Finset.Icc 1 k, aSeq k i * (2 + auxG₁ k i)| ≤
      4 * subArcStep k := by
    rw [hS1_eq, ← Finset.sum_sub_distrib]
    calc |∑ i ∈ Finset.Icc 1 k, (aSeq k i * gExact i - aSeq k i * (2 + auxG₁ k i))|
        ≤ ∑ i ∈ Finset.Icc 1 k, |aSeq k i * gExact i - aSeq k i * (2 + auxG₁ k i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.Icc 1 k, aSeq k i * |gExact i - (2 + auxG₁ k i)| := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' := Finset.mem_Icc.mp hi
          rw [← mul_sub, abs_mul, abs_aSeq_eq hk (Finset.mem_Icc.mpr ⟨hi'.1, by omega⟩)]
      _ ≤ ∑ i ∈ Finset.Icc 1 k, aSeq k i * (2 * subArcStep k) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' := Finset.mem_Icc.mp hi
          have ha_nn : 0 ≤ aSeq k i := by
            rw [← abs_aSeq_eq hk (Finset.mem_Icc.mpr ⟨hi'.1, by omega⟩)]
            exact abs_nonneg _
          exact mul_le_mul_of_nonneg_left (hg_diff i hi) ha_nn
      _ = (∑ i ∈ Finset.Icc 1 k, aSeq k i) * (2 * subArcStep k) := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * (2 * subArcStep k) := by
          rw [hsum_aSeq]
          exact mul_le_mul_of_nonneg_right
            (by nlinarith [Real.sqrt_nonneg 3] : (3 - √3) / 2 ≤ 2)
            (mul_nonneg zero_le_two (subArcStep_nonneg k))
      _ = 4 * subArcStep k := by ring
  -- Step 3: Evaluate ∑ aSeq k i * (2 + auxG₁ k i) via Abel's summation formula.
  have hIoc_eq : Finset.Icc 1 k = Finset.Ioc 0 k := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hcont_G1' : Continuous (auxG₁' k) := by unfold auxG₁'; fun_prop
  have habel := sum_Ioc_aSeq_mul_eq k (Nat.zero_le k)
    (fun t _ ↦ hasDerivAt_auxG₁ k t) hcont_G1'.continuousOn
  have hbdy_G1 : 2 * (∑ i ∈ Finset.Icc 1 k, aSeq k i) +
      (qTrig₁ ((k : ℝ) * subArcStep k) * auxG₁ k k -
        qTrig₁ (((0 : ℕ) : ℝ) * subArcStep k) * auxG₁ k ((0 : ℕ) : ℝ)) = 7 / 2 - √3 := by
    rw [hsum_aSeq, natCast_mul_subArcStep hk, Nat.cast_zero]
    dsimp [qTrig₁, auxG₁]
    have hkγ : subArcStep k * (k : ℝ) = π / 6 := by rw [mul_comm, natCast_mul_subArcStep hk]
    rw [hkγ, zero_mul, mul_zero, add_zero, add_zero, Real.sin_zero, Real.cos_zero,
      Real.sin_pi_div_six, Real.cos_pi_div_six,
      show 2 * π / 3 + π / 6 = 5 * π / 6 by ring,
      show 4 * π / 3 + π / 6 = 3 * π / 2 by ring,
      sin_five_pi_div_six, cos_five_pi_div_six, sin_three_pi_div_two,
      cos_three_pi_div_two, sin_two_pi_div_three, cos_two_pi_div_three,
      sin_four_pi_div_three, cos_four_pi_div_three]
    linear_combination hsq3 / 4
  have hsum_decomp : ∑ i ∈ Finset.Icc 1 k, aSeq k i * (2 + auxG₁ k i) =
      (7 / 2 - √3) - ∫ t in (0 : ℝ)..k, qTrig₁ ((⌊t⌋₊ : ℝ) * subArcStep k) * auxG₁' k t := by
    have hlin : ∑ i ∈ Finset.Icc 1 k, aSeq k i * (2 + auxG₁ k i) =
        2 * (∑ i ∈ Finset.Icc 1 k, aSeq k i) + ∑ i ∈ Finset.Ioc 0 k, aSeq k i * auxG₁ k i := by
      rw [← hIoc_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlin, habel]; rw [Nat.cast_zero] at hbdy_G1; linarith [hbdy_G1]
  -- Step 4: Bound the step-vs-smooth integral error and combine with smooth_integral_auxG₁_eq.
  have hint_err := abs_step_integral_sub_smooth_le k (Nat.zero_le k) hcont_G1'.continuousOn
    (fun t _ ↦ abs_auxG₁'_le k t)
  rw [Nat.cast_zero, sub_zero, smooth_integral_auxG₁_eq hk] at hint_err
  have hmain_alg : (7 / 2 - √3) - ((1 + π / 3) / 4 - π * √3 / 12) =
      (39 - 12 * √3 + π * (√3 - 1)) / 12 := by ring
  have htot : |trigSumS₁ k - (39 - 12 * √3 + π * (√3 - 1)) / 12| ≤
      4 * subArcStep k + 2 * 4 * subArcStep k ^ 2 * (k : ℝ) := by
    calc |trigSumS₁ k - (39 - 12 * √3 + π * (√3 - 1)) / 12|
        ≤ |trigSumS₁ k - ∑ i ∈ Finset.Icc 1 k, aSeq k i * (2 + auxG₁ k i)| +
            |(∑ i ∈ Finset.Icc 1 k, aSeq k i * (2 + auxG₁ k i)) -
              (39 - 12 * √3 + π * (√3 - 1)) / 12| := abs_sub_le _ _ _
      _ ≤ 4 * subArcStep k + 2 * 4 * subArcStep k ^ 2 * (k : ℝ) := by
          refine add_le_add hshift_err ?_
          rw [hsum_decomp, ← hmain_alg,
            show (7 / 2 - √3 -
                ∫ t in (0 : ℝ)..k, qTrig₁ ((⌊t⌋₊ : ℝ) * subArcStep k) * auxG₁' k t) -
              (7 / 2 - √3 - ((1 + π / 3) / 4 - π * √3 / 12)) =
              -((∫ t in (0 : ℝ)..k, qTrig₁ ((⌊t⌋₊ : ℝ) * subArcStep k) * auxG₁' k t) -
                ((1 + π / 3) / 4 - π * √3 / 12)) by ring, abs_neg]
          exact hint_err
  calc |trigSumS₁ k - (39 - 12 * √3 + π * (√3 - 1)) / 12|
      ≤ 4 * subArcStep k + 2 * 4 * subArcStep k ^ 2 * (k : ℝ) := htot
    _ = (2 * π / 3 + 2 * π ^ 2 / 9) / (k : ℝ) := by
        rw [subArcStep_def]; field_simp [hkR.ne']; ring
    _ ≤ (π + π ^ 2 / 4) / (k : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hkR.le
        nlinarith [Real.pi_pos, sq_nonneg π]

/-- Asymptotic $O(1/k)$ evaluation of the first-quadrant trigonometric sum $S_1(k)$. -/
theorem trigSumS₁_sub_isBigO :
    (fun k : ℕ ↦ trigSumS₁ k - (39 - 12 * √3 + π * (√3 - 1)) / 12) =O[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ)) := by
  obtain ⟨C, _, hbd⟩ := exists_abs_trigSumS₁_sub_le
  refine Asymptotics.IsBigO.of_bound C (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  have hkR : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hkR, show C * (1 / (k : ℝ)) = C / (k : ℝ) by ring]
  exact hbd k hk

/-! ### Closed-form asymptotic evaluation of $S_2'$ -/

private noncomputable def auxH (k : ℕ) (t : ℝ) : ℝ :=
  Real.sin (2 * π / 3 + subArcStep k * t) + Real.cos (2 * π / 3 + subArcStep k * t)

private noncomputable def auxH' (k : ℕ) (t : ℝ) : ℝ :=
  subArcStep k * (Real.cos (2 * π / 3 + subArcStep k * t) -
    Real.sin (2 * π / 3 + subArcStep k * t))

private theorem hasDerivAt_auxH (k : ℕ) (t : ℝ) :
    HasDerivAt (auxH k) (auxH' k t) t := by
  unfold auxH auxH'
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * π / 3 + subArcStep k * x) (subArcStep k) t := by
    simpa using ((hasDerivAt_id t).const_mul (subArcStep k)).const_add (2 * π / 3)
  exact (h1.sin.add h1.cos).congr_deriv (by ring)

private theorem abs_auxH'_le (k : ℕ) (t : ℝ) : |auxH' k t| ≤ 2 * subArcStep k := by
  dsimp [auxH']
  rw [abs_mul, abs_of_nonneg (subArcStep_nonneg k)]
  have c1 := abs_le.mp (Real.abs_cos_le_one (2 * π / 3 + subArcStep k * t))
  have s1 := abs_le.mp (Real.abs_sin_le_one (2 * π / 3 + subArcStep k * t))
  have hbd : |Real.cos (2 * π / 3 + subArcStep k * t) -
      Real.sin (2 * π / 3 + subArcStep k * t)| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith [subArcStep_nonneg k]

private theorem smooth_integral_auxH_eq {k : ℕ} (hk : 1 ≤ k) :
    ∫ t in (k : ℝ)..((2 * k : ℕ) : ℝ), qTrig₁ (t * subArcStep k) * auxH' k t =
      π / 12 - 1 / 4 := by
  set F : ℝ → ℝ := fun t ↦ primQ₂ (2 * π / 3 + subArcStep k * t)
  have hderiv : ∀ t, HasDerivAt F (qTrig₁ (t * subArcStep k) * auxH' k t) t := by
    intro t
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * π / 3 + subArcStep k * x) (subArcStep k) t := by
      simpa using ((hasDerivAt_id t).const_mul (subArcStep k)).const_add (2 * π / 3)
    refine ((hasDerivAt_primQ₂ _).comp t hlin).congr_deriv ?_
    rw [show 2 * π / 3 + subArcStep k * t - 2 * π / 3 = t * subArcStep k by ring]
    dsimp [auxH']; ring
  have hint : IntervalIntegrable (fun t ↦ qTrig₁ (t * subArcStep k) * auxH' k t) volume
      (k : ℝ) ((2 * k : ℕ) : ℝ) := by
    apply Continuous.intervalIntegrable
    unfold qTrig₁ auxH'; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint]
  have hkγ : subArcStep k * (k : ℝ) = π / 6 := by rw [mul_comm, natCast_mul_subArcStep hk]
  have h2kγ : subArcStep k * ((2 * k : ℕ) : ℝ) = π / 3 := by rw [mul_comm, two_mul_subArcStep hk]
  dsimp [F, primQ₂]
  rw [hkγ, h2kγ,
    show 2 * π / 3 + π / 3 = π by ring,
    show 2 * π / 3 + π / 6 = 5 * π / 6 by ring,
    show 2 * (5 * π / 6) = 5 * π / 3 by ring,
    Real.cos_two_pi, Real.sin_two_pi, cos_five_pi_div_three, sin_five_pi_div_three]
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination -hsq3 / 8

/-- Explicit $O(1/k)$ error bound for the second-regime trigonometric sum $S_2'(k)$: there exists
$C > 0$ such that for all $k \ge 1$,
$|S_2'(k) - (\sqrt{3} - 5 / 4 - \pi / 12)| \le C / k$. -/
theorem exists_abs_trigSumS₂₁_sub_le :
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k →
      |trigSumS₂₁ k - (√3 - 5 / 4 - π / 12)| ≤ C / (k : ℝ) := by
  refine ⟨π ^ 2 / 8, by positivity, fun k hk ↦ ?_⟩
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsum_aSeq2 : ∑ i ∈ Finset.Icc (k + 1) (2 * k), aSeq k i = √3 - 1 := by
    change subArcBracket qTrig₁ (Finset.Icc (k + 1) (2 * k)) k = √3 - 1
    rw [subArcBracket_Icc (by omega) (by omega), Nat.add_sub_cancel,
      two_mul_subArcStep hk, natCast_mul_subArcStep hk]
    simp only [qTrig₁, Real.sin_pi_div_three, Real.cos_pi_div_three,
      Real.sin_pi_div_six, Real.cos_pi_div_six]
    ring
  have hS21_eq : trigSumS₂₁ k = ∑ i ∈ Finset.Icc (k + 1) (2 * k), aSeq k i * (1 + auxH k i) := by
    rw [trigSumS₂₁_eq_endpoint_diff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have h6 : ((6 * k : ℕ) : ℝ) * subArcStep k = π := six_mul_subArcStep hk
    have h4 : ((4 * k + i : ℕ) : ℝ) * subArcStep k = 2 * π / 3 + subArcStep k * i := by
      rw [Nat.cast_add, add_mul, four_mul_subArcStep hk, mul_comm (i : ℝ)]
    rw [h6, h4, Real.sin_pi, Real.cos_pi]; dsimp [auxH]; ring
  have hIoc_eq : Finset.Icc (k + 1) (2 * k) = Finset.Ioc k (2 * k) := by ext i; simp
  have hle_k : k ≤ 2 * k := by omega
  have hcont_H' : Continuous (auxH' k) := by unfold auxH'; fun_prop
  have habel := sum_Ioc_aSeq_mul_eq k hle_k (fun t _ ↦ hasDerivAt_auxH k t) hcont_H'.continuousOn
  have hbdy_H : (∑ i ∈ Finset.Icc (k + 1) (2 * k), aSeq k i) +
      (qTrig₁ (((2 * k : ℕ) : ℝ) * subArcStep k) * auxH k ((2 * k : ℕ) : ℝ) -
        qTrig₁ ((k : ℝ) * subArcStep k) * auxH k (k : ℝ)) = √3 - 3 / 2 := by
    rw [hsum_aSeq2, two_mul_subArcStep hk, natCast_mul_subArcStep hk]
    dsimp [qTrig₁, auxH]
    have hkγ : subArcStep k * (k : ℝ) = π / 6 := by rw [mul_comm, natCast_mul_subArcStep hk]
    have h2kγ : subArcStep k * ((2 * k : ℕ) : ℝ) = π / 3 := by rw [mul_comm, two_mul_subArcStep hk]
    rw [hkγ, h2kγ, Real.sin_pi_div_three, Real.cos_pi_div_three,
      Real.sin_pi_div_six, Real.cos_pi_div_six,
      show 2 * π / 3 + π / 3 = π by ring,
      show 2 * π / 3 + π / 6 = 5 * π / 6 by ring,
      Real.sin_pi, Real.cos_pi, sin_five_pi_div_six, cos_five_pi_div_six]
    linear_combination -hsq3 / 4
  have hsum_decomp : trigSumS₂₁ k = (√3 - 3 / 2) -
      ∫ t in (k : ℝ)..((2 * k : ℕ) : ℝ), qTrig₁ ((⌊t⌋₊ : ℝ) * subArcStep k) * auxH' k t := by
    have hlin : trigSumS₂₁ k = (∑ i ∈ Finset.Icc (k + 1) (2 * k), aSeq k i) +
        ∑ i ∈ Finset.Ioc k (2 * k), aSeq k i * auxH k i := by
      rw [hS21_eq, ← hIoc_eq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlin, habel]; linarith [hbdy_H]
  have hint_err := abs_step_integral_sub_smooth_le k hle_k hcont_H'.continuousOn
    (fun t _ ↦ abs_auxH'_le k t)
  have hdiff_k : ((2 * k : ℕ) : ℝ) - (k : ℝ) = (k : ℝ) := by push_cast; ring
  rw [smooth_integral_auxH_eq hk, hdiff_k] at hint_err
  rw [hsum_decomp,
    show (√3 - 3 / 2 -
        ∫ t in (k : ℝ)..((2 * k : ℕ) : ℝ), qTrig₁ ((⌊t⌋₊ : ℝ) * subArcStep k) * auxH' k t) -
      (√3 - 5 / 4 - π / 12) =
      -((∫ t in (k : ℝ)..((2 * k : ℕ) : ℝ), qTrig₁ ((⌊t⌋₊ : ℝ) * subArcStep k) * auxH' k t) -
        (π / 12 - 1 / 4)) by ring, abs_neg]
  calc |(∫ t in (k : ℝ)..((2 * k : ℕ) : ℝ), qTrig₁ ((⌊t⌋₊ : ℝ) * subArcStep k) * auxH' k t) -
        (π / 12 - 1 / 4)|
      ≤ 2 * 2 * subArcStep k ^ 2 * (k : ℝ) := hint_err
    _ = (π ^ 2 / 9) / (k : ℝ) := by rw [subArcStep_def]; field_simp [hkR.ne']; ring
    _ ≤ (π ^ 2 / 8) / (k : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hkR.le
        nlinarith [sq_nonneg π]

/-- Asymptotic $O(1/k)$ evaluation of the second-regime trigonometric sum $S_2'(k)$. -/
theorem trigSumS₂₁_sub_isBigO :
    (fun k : ℕ ↦ trigSumS₂₁ k - (√3 - 5 / 4 - π / 12)) =O[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ)) := by
  obtain ⟨C, _, hbd⟩ := exists_abs_trigSumS₂₁_sub_le
  refine Asymptotics.IsBigO.of_bound C (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  have hkR : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hkR, show C * (1 / (k : ℝ)) = C / (k : ℝ) by ring]
  exact hbd k hk

/-! ### Exact evaluation of $S_2''$ and combined main-constant identity -/

/-- Exact evaluation $S_2''(k) = 2(\sqrt{3} - 1)$ for every $k \ge 1$. -/
theorem trigSumS₂₂_eq {k : ℕ} (hk : 1 ≤ k) : trigSumS₂₂ k = 2 * (√3 - 1) := by
  rw [trigSumS₂₂_eq_endpoint_diff, ← Finset.sum_mul]
  have h1 : ∑ i ∈ Finset.Icc (k + 1) (2 * k),
      ((Real.sin ((i : ℝ) * subArcStep k) - Real.cos ((i : ℝ) * subArcStep k)) -
        (Real.sin (((i - 1 : ℕ) : ℝ) * subArcStep k) -
          Real.cos (((i - 1 : ℕ) : ℝ) * subArcStep k))) = √3 - 1 := by
    change subArcBracket qTrig₁ (Finset.Icc (k + 1) (2 * k)) k = √3 - 1
    rw [subArcBracket_Icc (by omega) (by omega), Nat.add_sub_cancel,
      two_mul_subArcStep hk, natCast_mul_subArcStep hk]
    simp only [qTrig₁, Real.sin_pi_div_three, Real.cos_pi_div_three,
      Real.sin_pi_div_six, Real.cos_pi_div_six]
    ring
  rw [h1, nine_mul_subArcStep hk, six_mul_subArcStep hk, sin_three_pi_div_two,
    cos_three_pi_div_two, Real.sin_pi, Real.cos_pi]
  ring

/-- Combined $O(1/k)$ approximation for the full four-quadrant trigonometric coefficient
$4(2 S_1(k) + 2 S_2'(k) + S_2''(k))$: there exists $C > 0$ such that for all $k \ge 1$,
$|4(2 S_1(k) + 2 S_2'(k) + S_2''(k)) - (24 + 24\sqrt{3} + \pi(2\sqrt{3} - 4)) / 3| \le C / k$. -/
theorem exists_abs_combinedTrigSum_sub_le :
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k →
      |4 * (2 * trigSumS₁ k + 2 * trigSumS₂₁ k + trigSumS₂₂ k) -
        (24 + 24 * √3 + π * (2 * √3 - 4)) / 3| ≤ C / (k : ℝ) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_abs_trigSumS₁_sub_le
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_abs_trigSumS₂₁_sub_le
  refine ⟨8 * C₁ + 8 * C₂, by positivity, fun k hk ↦ ?_⟩
  rw [trigSumS₂₂_eq hk]
  set e₁ := trigSumS₁ k - (39 - 12 * √3 + π * (√3 - 1)) / 12
  set e₂ := trigSumS₂₁ k - (√3 - 5 / 4 - π / 12)
  have halg : 4 * (2 * trigSumS₁ k + 2 * trigSumS₂₁ k + 2 * (√3 - 1)) -
      (24 + 24 * √3 + π * (2 * √3 - 4)) / 3 = 8 * e₁ + 8 * e₂ := by
    dsimp [e₁, e₂]; ring
  rw [halg]
  calc |8 * e₁ + 8 * e₂|
      ≤ |8 * e₁| + |8 * e₂| := abs_add_le _ _
    _ = 8 * |e₁| + 8 * |e₂| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
    _ ≤ 8 * (C₁ / (k : ℝ)) + 8 * (C₂ / (k : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hbd₁ k hk) (by norm_num))
          (mul_le_mul_of_nonneg_left (hbd₂ k hk) (by norm_num))
    _ = (8 * C₁ + 8 * C₂) / (k : ℝ) := by ring

/-- Asymptotic $O(1/k)$ evaluation of $4(2 S_1(k) + 2 S_2'(k) + S_2''(k))$. -/
theorem combinedTrigSum_sub_isBigO :
    (fun k : ℕ ↦ 4 * (2 * trigSumS₁ k + 2 * trigSumS₂₁ k + trigSumS₂₂ k) -
      (24 + 24 * √3 + π * (2 * √3 - 4)) / 3) =O[atTop] (fun k : ℕ ↦ 1 / (k : ℝ)) := by
  obtain ⟨C, _, hbd⟩ := exists_abs_combinedTrigSum_sub_le
  refine Asymptotics.IsBigO.of_bound C (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  have hkR : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hkR, show C * (1 / (k : ℝ)) = C / (k : ℝ) by ring]
  exact hbd k hk

/-- Normalization identity dividing the combined trigonometric constant by $64$ to yield the
limiting monitor Bertrand probability $\frac{1 + \sqrt{3}}{8} - \frac{\pi(2 - \sqrt{3})}{96}$. -/
theorem combinedTrigSum_div_sixty_four :
    (24 + 24 * √3 + π * (2 * √3 - 4)) / 3 / 64 = (1 + √3) / 8 - π * (2 - √3) / 96 := by
  ring

end Papers.arxiv_2211_06749
