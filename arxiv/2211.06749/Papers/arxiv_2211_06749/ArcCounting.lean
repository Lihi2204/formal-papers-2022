module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "Bertrand's paradox on a
   monitor", arXiv:2211.06749, https://arxiv.org/abs/2211.06749. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2211_06749.GridBoxes
public import TauCeti.NumberTheory.BinaryQuadraticForm.Basic

import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.DivisorSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

/-!
# Counterclockwise Entry Orientation and Exact Vertical, Horizontal, and Vertex Box Counts

Formalization of the entry-side classification ($C_{\mathrm{v}}(n)$, $C_{\mathrm{h}}(n)$,
$C_{\mathrm{e}}(n)$), uniqueness of counterclockwise circle entry points, and exact box counts
$|C_{\mathrm{v}}(n)| = |C_{\mathrm{h}}(n)| = 4n$ and $|C_{\mathrm{e}}(n)| = r_2(n^2)$ from
Section 2 (`main.tex`, lines 317–328, 394–404) of Martin Klazar,
"Bertrand's paradox on a monitor" (`arXiv:2211.06749v1`), under standard Lean axioms.

## Main declarations

* `verticalBoxSides`, `horizontalBoxSides`, `IsCircleEntryPoint`, `IsVerticalCircleBox`,
  `IsHorizontalCircleBox`, `verticalCircleBoxes`, `horizontalCircleBoxes`,
  `vertexEntryCircleBoxes`, `verticalArcBoxes`, `horizontalArcBoxes`: counterclockwise circle
  entry orientation, vertical/horizontal box classifications $C_{\mathrm{v}}(n)$,
  $C_{\mathrm{h}}(n)$, vertex-entry boxes $C_{\mathrm{e}}(n)$, and arc subsets
  $C_{\alpha,\beta,\mathrm{v}}(n)$, $C_{\alpha,\beta,\mathrm{h}}(n)$.
* `existsUnique_circleEntryPoint`, `verticalCircleBoxes_union_horizontalCircleBoxes`,
  `isExceptionalBox_of_mem_vertical_and_horizontal`, `card_verticalCircleBoxes`,
  `card_horizontalCircleBoxes`, `card_vertexEntryCircleBoxes_eq_reprCount`: uniqueness of
  counterclockwise entry on $C(n)$ and exact counts $|C_{\mathrm{v}}(n)| = |C_{\mathrm{h}}(n)| = 4n$
  and $|C_{\mathrm{e}}(n)| = r_2(n^2)$.

## Source correspondence

* `main.tex`, `arXiv:2211.06749v1`:
  * Lines 317–328, 394–404: `verticalBoxSides`, `horizontalBoxSides`, `IsCircleEntryPoint`,
    `IsVerticalCircleBox`, `IsHorizontalCircleBox`, `verticalCircleBoxes`,
    `horizontalCircleBoxes`, `vertexEntryCircleBoxes`, `verticalArcBoxes`, `horizontalArcBoxes`,
    `existsUnique_circleEntryPoint`, `verticalCircleBoxes_union_horizontalCircleBoxes`,
    `isExceptionalBox_of_mem_vertical_and_horizontal`, `card_verticalCircleBoxes`,
    `card_horizontalCircleBoxes`, `card_vertexEntryCircleBoxes_eq_reprCount`.

## Formalization Notes

None for the statements and proofs formalized here (`arXiv:2211.06749v1`, lines 317–328, 394–404).
-/

public section

open Filter MeasureTheory Metric Real Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2211_06749

/-! ### Counterclockwise entry points and vertical / horizontal box sides -/

/-- The union of the two vertical sides of `gridBox n i j`:
$\{p \in B_{i,j}(n) \mid p_0 = i/n \lor p_0 = (i+1)/n\}$. -/
def verticalBoxSides (n : ℕ) (i j : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ gridBox n i j | p 0 = (i : ℝ) / n ∨ p 0 = ((i : ℝ) + 1) / n}

/-- Definitional formula for `verticalBoxSides`. -/
theorem verticalBoxSides_def (n : ℕ) (i j : ℤ) :
    verticalBoxSides n i j =
      {p ∈ gridBox n i j | p 0 = (i : ℝ) / n ∨ p 0 = ((i : ℝ) + 1) / n} := by
  rfl

/-- Membership characterization for `verticalBoxSides`. -/
@[simp, grind =]
theorem mem_verticalBoxSides_iff {n : ℕ} {i j : ℤ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ verticalBoxSides n i j ↔
      p ∈ gridBox n i j ∧ (p 0 = (i : ℝ) / n ∨ p 0 = ((i : ℝ) + 1) / n) := by
  rfl

/-- The union of the two horizontal sides of `gridBox n i j`:
$\{p \in B_{i,j}(n) \mid p_1 = j/n \lor p_1 = (j+1)/n\}$. -/
def horizontalBoxSides (n : ℕ) (i j : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ gridBox n i j | p 1 = (j : ℝ) / n ∨ p 1 = ((j : ℝ) + 1) / n}

/-- Definitional formula for `horizontalBoxSides`. -/
theorem horizontalBoxSides_def (n : ℕ) (i j : ℤ) :
    horizontalBoxSides n i j =
      {p ∈ gridBox n i j | p 1 = (j : ℝ) / n ∨ p 1 = ((j : ℝ) + 1) / n} := by
  rfl

/-- Membership characterization for `horizontalBoxSides`. -/
@[simp, grind =]
theorem mem_horizontalBoxSides_iff {n : ℕ} {i j : ℤ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ horizontalBoxSides n i j ↔
      p ∈ gridBox n i j ∧ (p 1 = (j : ℝ) / n ∨ p 1 = ((j : ℝ) + 1) / n) := by
  rfl

/-- A point $p$ is a counterclockwise circle entry point of $B$ if there is $t_0 \in \mathbb{R}$
with `circlePoint t₀ = p`, $p \in B$, `circlePoint t ∉ B` immediately before $t_0$, and
`circlePoint t ∈ interior B` immediately after $t_0$. -/
def IsCircleEntryPoint (B : Set (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ t₀ : ℝ, circlePoint t₀ = p ∧ p ∈ B ∧
    (∀ᶠ t in 𝓝[<] t₀, circlePoint t ∉ B) ∧
    (∀ᶠ t in 𝓝[>] t₀, circlePoint t ∈ interior B)

/-- Definitional formula for `IsCircleEntryPoint`. -/
theorem isCircleEntryPoint_def (B : Set (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) :
    IsCircleEntryPoint B p ↔
      ∃ t₀ : ℝ, circlePoint t₀ = p ∧ p ∈ B ∧
        (∀ᶠ t in 𝓝[<] t₀, circlePoint t ∉ B) ∧
        (∀ᶠ t in 𝓝[>] t₀, circlePoint t ∈ interior B) := by
  rfl

private theorem tendsto_add_const_nhdsLT (t₀ c : ℝ) :
    Tendsto (fun t : ℝ ↦ t + c) (𝓝[<] t₀) (𝓝[<] (t₀ + c)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨((continuous_id.add continuous_const).tendsto t₀).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ ht ↦ add_lt_add_left ht c⟩

private theorem tendsto_add_const_nhdsGT (t₀ c : ℝ) :
    Tendsto (fun t : ℝ ↦ t + c) (𝓝[>] t₀) (𝓝[>] (t₀ + c)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨((continuous_id.add continuous_const).tendsto t₀).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ ht ↦ add_lt_add_left ht c⟩

private theorem tendsto_sub_const_nhdsLT (u c : ℝ) :
    Tendsto (fun t : ℝ ↦ t - c) (𝓝[<] u) (𝓝[<] (u - c)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨((continuous_id.sub continuous_const).tendsto u).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ ht ↦ sub_lt_sub_right ht c⟩

private theorem tendsto_sub_const_nhdsGT (u c : ℝ) :
    Tendsto (fun t : ℝ ↦ t - c) (𝓝[>] u) (𝓝[>] (u - c)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨((continuous_id.sub continuous_const).tendsto u).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ ht ↦ sub_lt_sub_right ht c⟩

private theorem mem_interior_rot90_image {B : Set (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} :
    rot90 p ∈ interior (rot90 '' B) ↔ p ∈ interior B := by
  have himg := rot90.toHomeomorph.image_interior B
  change rot90.toHomeomorph p ∈ interior (rot90.toHomeomorph '' B) ↔ p ∈ interior B
  rw [← himg]
  exact ⟨fun ⟨q, hq, hqp⟩ ↦ rot90.injective hqp ▸ hq, fun hp ↦ ⟨p, hp, rfl⟩⟩

/-- Action of `rot90` on `IsCircleEntryPoint`. -/
theorem isCircleEntryPoint_rot90_image {B : Set (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} :
    IsCircleEntryPoint (rot90 '' B) (rot90 p) ↔ IsCircleEntryPoint B p := by
  refine ⟨fun ⟨t₀, ht₀, hp, hpre, hpost⟩ ↦ ?_, fun ⟨t₀, ht₀, hp, hpre, hpost⟩ ↦ ?_⟩
  · refine ⟨t₀ - π / 2, rot90.injective (by rw [rot90_circlePoint, sub_add_cancel, ht₀]),
      by obtain ⟨q, hqB, hqp⟩ := hp; exact rot90.injective hqp ▸ hqB, ?_, ?_⟩
    · have hsub := tendsto_add_const_nhdsLT (t₀ - π / 2) (π / 2); rw [sub_add_cancel] at hsub
      exact (hsub.eventually hpre).mono
        fun t ht hmem ↦ ht ⟨circlePoint t, hmem, rot90_circlePoint t⟩
    · have hsub := tendsto_add_const_nhdsGT (t₀ - π / 2) (π / 2); rw [sub_add_cancel] at hsub
      exact (hsub.eventually hpost).mono fun t ht ↦
        mem_interior_rot90_image.mp ((rot90_circlePoint t).symm ▸ ht)
  · refine ⟨t₀ + π / 2, by rw [← rot90_circlePoint, ht₀], ⟨p, hp, rfl⟩, ?_, ?_⟩
    · have hsub := tendsto_sub_const_nhdsLT (t₀ + π / 2) (π / 2); rw [add_sub_cancel_right] at hsub
      refine (hsub.eventually hpre).mono fun t ht ⟨q, hqB, hqp⟩ ↦ ht ?_
      have hq : q = circlePoint (t - π / 2) :=
        rot90.injective (by rw [rot90_circlePoint, sub_add_cancel, hqp])
      exact hq ▸ hqB
    · have hsub := tendsto_sub_const_nhdsGT (t₀ + π / 2) (π / 2); rw [add_sub_cancel_right] at hsub
      refine (hsub.eventually hpost).mono fun t ht ↦ ?_
      rw [show circlePoint t = rot90 (circlePoint (t - π / 2)) by
        rw [rot90_circlePoint, sub_add_cancel]]
      exact mem_interior_rot90_image.mpr ht

/-- Action of `rot90` on `verticalBoxSides`. -/
theorem rot90_image_verticalBoxSides (n : ℕ) (i j : ℤ) :
    rot90 '' verticalBoxSides n i j = horizontalBoxSides n (-j - 1) i := by
  ext p
  refine ⟨fun ⟨q, hq, hp⟩ ↦ ?_, fun hp ↦ ⟨rot90.symm p, ?_, rot90.apply_symm_apply p⟩⟩
  · subst hp
    have hmem : rot90 q ∈ gridBox n (-j - 1) i := by
      rw [← rot90_image_gridBox]; exact ⟨q, hq.1, rfl⟩
    refine ⟨hmem, ?_⟩
    simp only [rot90_apply_one]
    exact hq.2
  · have hmem : rot90.symm p ∈ gridBox n i j := by
      have hp' : p ∈ rot90 '' gridBox n i j := (rot90_image_gridBox n i j).symm ▸ hp.1
      obtain ⟨q, hq, hqp⟩ := hp'
      rwa [← hqp, rot90.symm_apply_apply]
    refine ⟨hmem, ?_⟩
    simpa [rot90_symm_apply_zero] using hp.2

/-- Action of `rot90` on `horizontalBoxSides`. -/
theorem rot90_image_horizontalBoxSides (n : ℕ) (i j : ℤ) :
    rot90 '' horizontalBoxSides n i j = verticalBoxSides n (-j - 1) i := by
  ext p
  refine ⟨fun ⟨q, hq, hp⟩ ↦ ?_, fun hp ↦ ⟨rot90.symm p, ?_, rot90.apply_symm_apply p⟩⟩
  · subst hp
    have hmem : rot90 q ∈ gridBox n (-j - 1) i := by
      rw [← rot90_image_gridBox]; exact ⟨q, hq.1, rfl⟩
    refine ⟨hmem, ?_⟩
    rcases hq.2 with hj | hj
    · right; simp [rot90_apply_zero, hj]; ring
    · left; simp [rot90_apply_zero, hj]; ring
  · have hmem : rot90.symm p ∈ gridBox n i j := by
      have hp' : p ∈ rot90 '' gridBox n i j := (rot90_image_gridBox n i j).symm ▸ hp.1
      obtain ⟨q, hq, hqp⟩ := hp'
      rwa [← hqp, rot90.symm_apply_apply]
    refine ⟨hmem, ?_⟩
    rcases hp.2 with hi | hi
    · right; simp only [rot90_symm_apply_one, Int.cast_sub, Int.cast_neg, Int.cast_one] at hi ⊢
      rw [hi]; ring
    · left; simp only [rot90_symm_apply_one, Int.cast_sub, Int.cast_neg, Int.cast_one] at hi ⊢
      rw [hi]; ring

private theorem rot90_mem_unitCircle_iff (p : EuclideanSpace ℝ (Fin 2)) :
    rot90 p ∈ unitCircle ↔ p ∈ unitCircle := by
  simp only [mem_unitCircle_iff, rot90_apply_zero, rot90_apply_one, neg_sq, add_comm]

private theorem rot90_image_mem_circleBoxes {n : ℕ} (hn : 0 < n)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : B ∈ circleBoxes n) :
    rot90 '' B ∈ circleBoxes n := by
  rw [mem_circleBoxes_iff hn, mem_boxApprox_iff] at hB ⊢
  refine ⟨rot90_image_mem_gridBoxes hB.1, ?_⟩
  obtain ⟨p, hpB, hpC⟩ := hB.2
  exact ⟨rot90 p, mem_interior_rot90_image.mpr hpB, (rot90_mem_unitCircle_iff p).mpr hpC⟩

private theorem rot90_symm_image_mem_circleBoxes {n : ℕ} (hn : 0 < n)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : B ∈ circleBoxes n) :
    rot90.symm '' B ∈ circleBoxes n := by
  rw [mem_circleBoxes_iff hn, mem_boxApprox_iff] at hB
  obtain ⟨i, j, rfl⟩ := mem_gridBoxes_iff.mp hB.1
  have heq : rot90 '' gridBox n j (-i - 1) = gridBox n i j := by
    rw [rot90_image_gridBox]; congr 1; omega
  have himg : rot90.symm '' gridBox n i j = gridBox n j (-i - 1) := by
    rw [← heq, ← Set.image_comp]; ext x; simp
  rw [himg, mem_circleBoxes_iff hn, mem_boxApprox_iff]
  refine ⟨mem_gridBoxes_iff.mpr ⟨j, -i - 1, rfl⟩, ?_⟩
  obtain ⟨p, hpB, hpC⟩ := hB.2
  refine ⟨rot90.symm p, ?_, ?_⟩
  · rw [← mem_interior_rot90_image, heq, rot90.apply_symm_apply]; exact hpB
  · rwa [← rot90_mem_unitCircle_iff (rot90.symm p), rot90.apply_symm_apply]

private theorem minSq_firstQuad {i : ℤ} (hi : 0 ≤ i) :
    min (i ^ 2) ((i + 1) ^ 2) = i ^ 2 :=
  min_eq_left (by nlinarith)

private theorem maxSq_firstQuad {i : ℤ} (hi : 0 ≤ i) :
    max (i ^ 2) ((i + 1) ^ 2) = (i + 1) ^ 2 :=
  max_eq_right (by nlinarith)

private theorem firstQuad_box_bounds {n : ℕ} (hn : 1 ≤ n) {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hB : gridBox n i j ∈ circleBoxes n) :
    i ^ 2 + j ^ 2 < (n : ℤ) ^ 2 ∧ (n : ℤ) ^ 2 < (i + 1) ^ 2 + (j + 1) ^ 2 ∧
      i + 1 ≤ n ∧ j + 1 ≤ n := by
  have h := (gridBox_mem_circleBoxes_iff hn).mp hB
  rw [minSq_firstQuad hi, minSq_firstQuad hj, maxSq_firstQuad hi, maxSq_firstQuad hj] at h
  have hi_lt : i < n := by
    by_contra! hge
    have : (n : ℤ) ^ 2 ≤ i ^ 2 := by nlinarith [sq_nonneg j]
    linarith [sq_nonneg j]
  have hj_lt : j < n := by
    by_contra! hge
    have : (n : ℤ) ^ 2 ≤ j ^ 2 := by nlinarith [sq_nonneg i]
    linarith [sq_nonneg i]
  exact ⟨h.1, h.2, by omega, by omega⟩

private theorem firstQuad_entry_angle_exists {n : ℕ} (hn : 1 ≤ n) {i j : ℤ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hB : gridBox n i j ∈ circleBoxes n) :
    ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ π / 2 ∧
      t₁ = max (Real.arccos (((i : ℝ) + 1) / n)) (Real.arcsin ((j : ℝ) / n)) ∧
      t₂ = min (Real.arccos ((i : ℝ) / n)) (Real.arcsin (((j : ℝ) + 1) / n)) ∧
      (∀ t ∈ Ico 0 (2 * π),
        (circlePoint t ∈ interior (gridBox n i j) ↔ t ∈ Ioo t₁ t₂) ∧
        (circlePoint t ∈ gridBox n i j ↔ t ∈ Icc t₁ t₂)) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hlow, hhigh, hi1, hj1⟩ := firstQuad_box_bounds hn hi hj hB
  set x₀ : ℝ := (i : ℝ) / n
  set x₁ : ℝ := ((i : ℝ) + 1) / n
  set y₀ : ℝ := (j : ℝ) / n
  set y₁ : ℝ := ((j : ℝ) + 1) / n
  have hx₀_nn : 0 ≤ x₀ := div_nonneg (by exact_mod_cast hi) hnR.le
  have hx₁_le : x₁ ≤ 1 := (div_le_one hnR).mpr (by exact_mod_cast hi1)
  have hy₀_nn : 0 ≤ y₀ := div_nonneg (by exact_mod_cast hj) hnR.le
  have hy₁_le : y₁ ≤ 1 := (div_le_one hnR).mpr (by exact_mod_cast hj1)
  have hlowR : x₀ ^ 2 + y₀ ^ 2 < 1 := by
    rw [show x₀ ^ 2 + y₀ ^ 2 = ((i ^ 2 + j ^ 2 : ℤ) : ℝ) / (n : ℝ) ^ 2 by
      dsimp [x₀, y₀]; push_cast; ring]
    exact (div_lt_one (by positivity)).mpr (by exact_mod_cast hlow)
  have hhighR : 1 < x₁ ^ 2 + y₁ ^ 2 := by
    rw [show x₁ ^ 2 + y₁ ^ 2 = (((i + 1) ^ 2 + (j + 1) ^ 2 : ℤ) : ℝ) / (n : ℝ) ^ 2 by
      dsimp [x₁, y₁]; push_cast; ring]
    exact (one_lt_div (by positivity)).mpr (by exact_mod_cast hhigh)
  have hx₀_lt1 : x₀ < 1 := by
    by_contra! hle
    have : 1 ≤ x₀ ^ 2 := by nlinarith
    linarith [sq_nonneg y₀]
  have hy₀_lt1 : y₀ < 1 := by
    by_contra! hle
    have : 1 ≤ y₀ ^ 2 := by nlinarith
    linarith [sq_nonneg x₀]
  have hx₁_pos : 0 < x₁ := div_pos (by exact_mod_cast (by omega : 0 < i + 1)) hnR
  have hy₁_pos : 0 < y₁ := div_pos (by exact_mod_cast (by omega : 0 < j + 1)) hnR
  set a₁ : ℝ := Real.arccos x₁
  set a₂ : ℝ := Real.arcsin y₀
  set b₁ : ℝ := Real.arccos x₀
  set b₂ : ℝ := Real.arcsin y₁
  set t₁ : ℝ := max a₁ a₂
  set t₂ : ℝ := min b₁ b₂
  have ha₁_mem : a₁ ∈ Icc 0 (π / 2) :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr hx₁_pos.le⟩
  have ha₂_mem : a₂ ∈ Icc 0 (π / 2) :=
    ⟨Real.arcsin_nonneg.mpr hy₀_nn, Real.arcsin_le_pi_div_two _⟩
  have hb₁_mem : b₁ ∈ Icc 0 (π / 2) :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr hx₀_nn⟩
  have hb₂_mem : b₂ ∈ Icc 0 (π / 2) :=
    ⟨Real.arcsin_nonneg.mpr hy₁_pos.le, Real.arcsin_le_pi_div_two _⟩
  have ht₁_nn : 0 ≤ t₁ := le_max_of_le_left ha₁_mem.1
  have ht₂_le : t₂ ≤ π / 2 := min_le_of_left_le hb₁_mem.2
  have ha₁_lt_b₁ : a₁ < b₁ := Real.arccos_lt_arccos (by linarith) (by
    dsimp [x₀, x₁]; exact div_lt_div_of_pos_right (by linarith) hnR) hx₁_le
  have ha₂_lt_b₂ : a₂ < b₂ := Real.arcsin_lt_arcsin (by linarith) (by
    dsimp [y₀, y₁]; exact div_lt_div_of_pos_right (by linarith) hnR) hy₁_le
  have ha₁_lt_b₂ : a₁ < b₂ := by
    have hsin : Real.sin a₁ = √(1 - x₁ ^ 2) := Real.sin_arccos x₁
    have hy_gt : √(1 - x₁ ^ 2) < y₁ := by
      have hsq : 1 - x₁ ^ 2 < y₁ ^ 2 := by linarith
      rcases le_or_gt (1 - x₁ ^ 2) 0 with h0 | hpos
      · rw [Real.sqrt_eq_zero_of_nonpos h0]; exact hy₁_pos
      · exact (Real.sqrt_lt' hy₁_pos).mpr hsq
    have hlt_pi2 : a₁ < π / 2 := Real.arccos_lt_pi_div_two.mpr hx₁_pos
    exact (Real.lt_arcsin_iff_sin_lt'
      ⟨by linarith [ha₁_mem.1, Real.pi_pos], hlt_pi2⟩).mpr (hsin.symm ▸ hy_gt)
  have ha₂_lt_b₁ : a₂ < b₁ := by
    have hcos : Real.cos a₂ = √(1 - y₀ ^ 2) := Real.cos_arcsin y₀
    have hx_lt : x₀ < √(1 - y₀ ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
    have hlt_pi2 : a₂ < π / 2 := Real.arcsin_lt_pi_div_two.mpr hy₀_lt1
    have hcos_gt : Real.cos b₁ < Real.cos a₂ := by
      rwa [Real.cos_arccos (by linarith) hx₀_lt1.le, hcos]
    exact (Real.strictAntiOn_cos.lt_iff_gt
      ⟨hb₁_mem.1, hb₁_mem.2.trans (by linarith [Real.pi_pos])⟩
      ⟨ha₂_mem.1, hlt_pi2.le.trans (by linarith [Real.pi_pos])⟩).mp hcos_gt
  have ht₁_lt_t₂ : t₁ < t₂ := lt_min (max_lt ha₁_lt_b₁ ha₂_lt_b₁) (max_lt ha₁_lt_b₂ ha₂_lt_b₂)
  refine ⟨t₁, t₂, ht₁_nn, ht₁_lt_t₂, ht₂_le, rfl, rfl, fun t ht ↦ ?_⟩
  have hsin_neg_pi {t' : ℝ} (ht'1 : π < t') (ht'2 : t' < 2 * π) : Real.sin t' < 0 := by
    have h := Real.sin_neg_of_neg_of_neg_pi_lt (x := t' - 2 * π) (by linarith) (by linarith)
    rwa [show t' - 2 * π = t' + (-1 : ℤ) * (2 * π) by ring, Real.sin_add_int_mul_two_pi] at h
  have hcos_lt {t' : ℝ} (ht' : t' ∈ Ico 0 (2 * π)) (hx : 0 < Real.cos t') (hy : 0 < Real.sin t') :
      t' ∈ Ioo 0 (π / 2) := by
    have hle_pi : t' ≤ π := by
      by_contra! hgt
      linarith [hsin_neg_pi hgt ht'.2]
    have hlt_pi2 : t' < π / 2 := by
      by_contra! hge
      linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hge
        (hle_pi.trans (by linarith [Real.pi_pos]))]
    have hne0 : t' ≠ 0 := by rintro rfl; simp at hy
    exact ⟨lt_of_le_of_ne ht'.1 hne0.symm, hlt_pi2⟩
  have hcos_le {t' : ℝ} (ht' : t' ∈ Ico 0 (2 * π)) (hx : 0 ≤ Real.cos t') (hy : 0 ≤ Real.sin t') :
      t' ∈ Icc 0 (π / 2) := by
    have hle_pi : t' ≤ π := by
      by_contra! hgt
      linarith [hsin_neg_pi hgt ht'.2]
    have hle_pi2 : t' ≤ π / 2 := by
      by_contra! hgt
      linarith [Real.cos_neg_of_pi_div_two_lt_of_lt hgt (lt_of_le_of_lt hle_pi
        (by linarith [Real.pi_pos]))]
    exact ⟨ht'.1, hle_pi2⟩
  refine ⟨?_, ?_⟩
  · rw [mem_interior_gridBox_iff hn, circlePoint_apply_zero, circlePoint_apply_one]
    refine ⟨fun ⟨h0l, h0u, h1l, h1u⟩ ↦ ?_, fun ⟨ht1, ht2⟩ ↦ ?_⟩
    · have ht0 : t ∈ Ioo 0 (π / 2) :=
        hcos_lt ht (lt_of_le_of_lt hx₀_nn h0l) (lt_of_le_of_lt hy₀_nn h1l)
      have htIcc : t ∈ Icc 0 π := ⟨ht0.1.le, ht0.2.le.trans (by linarith [Real.pi_pos])⟩
      have ha1 : a₁ < t := by
        rw [← Real.arccos_cos htIcc.1 htIcc.2]
        exact Real.arccos_lt_arccos (Real.neg_one_le_cos t) h0u hx₁_le
      have ha2 : a₂ < t := by
        rw [← Real.arcsin_sin (by linarith [ht0.1, Real.pi_pos]) ht0.2.le]
        exact Real.arcsin_lt_arcsin (by linarith) h1l (Real.sin_le_one t)
      have hb1 : t < b₁ := by
        rw [← Real.arccos_cos htIcc.1 htIcc.2]
        exact Real.arccos_lt_arccos (by linarith) h0l (Real.cos_le_one t)
      have hb2 : t < b₂ := by
        rw [← Real.arcsin_sin (by linarith [ht0.1, Real.pi_pos]) ht0.2.le]
        exact Real.arcsin_lt_arcsin (Real.neg_one_le_sin t) h1u hy₁_le
      exact ⟨max_lt ha1 ha2, lt_min hb1 hb2⟩
    · have ht0 : t ∈ Ioo 0 (π / 2) := ⟨lt_of_le_of_lt ht₁_nn ht1, lt_of_lt_of_le ht2 ht₂_le⟩
      have htIcc : t ∈ Icc 0 π := ⟨ht0.1.le, ht0.2.le.trans (by linarith [Real.pi_pos])⟩
      have h0l : x₀ < Real.cos t := by
        have ht_b1 : t < b₁ := lt_of_lt_of_le ht2 (min_le_left _ _)
        rw [← Real.cos_arccos (by linarith) hx₀_lt1.le]
        exact Real.strictAntiOn_cos htIcc ⟨hb₁_mem.1, hb₁_mem.2.trans (by linarith [Real.pi_pos])⟩
          ht_b1
      have h0u : Real.cos t < x₁ := by
        have ha1_t : a₁ < t := lt_of_le_of_lt (le_max_left _ _) ht1
        rw [← Real.cos_arccos (by linarith) hx₁_le]
        exact Real.strictAntiOn_cos ⟨ha₁_mem.1, ha₁_mem.2.trans (by linarith [Real.pi_pos])⟩
          htIcc ha1_t
      have h1l : y₀ < Real.sin t := by
        have ha2_t : a₂ < t := lt_of_le_of_lt (le_max_right _ _) ht1
        rw [← Real.sin_arcsin (by linarith) hy₀_lt1.le]
        exact Real.strictMonoOn_sin ⟨by linarith [ha₂_mem.1, Real.pi_pos], ha₂_mem.2⟩
          ⟨by linarith [ht0.1, Real.pi_pos], ht0.2.le⟩ ha2_t
      have h1u : Real.sin t < y₁ := by
        have ht_b2 : t < b₂ := lt_of_lt_of_le ht2 (min_le_right _ _)
        rw [← Real.sin_arcsin (by linarith) hy₁_le]
        exact Real.strictMonoOn_sin ⟨by linarith [ht0.1, Real.pi_pos], ht0.2.le⟩
          ⟨by linarith [hb₂_mem.1, Real.pi_pos], hb₂_mem.2⟩ ht_b2
      exact ⟨h0l, h0u, h1l, h1u⟩
  · rw [mem_gridBox_iff, circlePoint_apply_zero, circlePoint_apply_one]
    refine ⟨fun ⟨h0l, h0u, h1l, h1u⟩ ↦ ?_, fun ⟨ht1, ht2⟩ ↦ ?_⟩
    · have ht0 : t ∈ Icc 0 (π / 2) :=
        hcos_le ht (hx₀_nn.trans h0l) (hy₀_nn.trans h1l)
      have htIcc : t ∈ Icc 0 π := ⟨ht0.1, ht0.2.trans (by linarith [Real.pi_pos])⟩
      have ha1 : a₁ ≤ t := by
        rw [← Real.arccos_cos htIcc.1 htIcc.2]
        exact Real.arccos_le_arccos h0u
      have ha2 : a₂ ≤ t := by
        rw [← Real.arcsin_sin (by linarith [ht0.1, Real.pi_pos]) ht0.2]
        exact Real.arcsin_le_arcsin h1l
      have hb1 : t ≤ b₁ := by
        rw [← Real.arccos_cos htIcc.1 htIcc.2]
        exact Real.arccos_le_arccos h0l
      have hb2 : t ≤ b₂ := by
        rw [← Real.arcsin_sin (by linarith [ht0.1, Real.pi_pos]) ht0.2]
        exact Real.arcsin_le_arcsin h1u
      exact ⟨max_le ha1 ha2, le_min hb1 hb2⟩
    · have ht0 : t ∈ Icc 0 (π / 2) := ⟨ht₁_nn.trans ht1, ht2.trans ht₂_le⟩
      have htIcc : t ∈ Icc 0 π := ⟨ht0.1, ht0.2.trans (by linarith [Real.pi_pos])⟩
      have h0l : x₀ ≤ Real.cos t := by
        have ht_b1 : t ≤ b₁ := ht2.trans (min_le_left _ _)
        rw [← Real.cos_arccos (by linarith) hx₀_lt1.le]
        exact Real.strictAntiOn_cos.antitoneOn htIcc
          ⟨hb₁_mem.1, hb₁_mem.2.trans (by linarith [Real.pi_pos])⟩ ht_b1
      have h0u : Real.cos t ≤ x₁ := by
        have ha1_t : a₁ ≤ t := (le_max_left _ _).trans ht1
        rw [← Real.cos_arccos (by linarith) hx₁_le]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨ha₁_mem.1, ha₁_mem.2.trans (by linarith [Real.pi_pos])⟩ htIcc ha1_t
      have h1l : y₀ ≤ Real.sin t := by
        have ha2_t : a₂ ≤ t := (le_max_right _ _).trans ht1
        rw [← Real.sin_arcsin (by linarith) hy₀_lt1.le]
        exact Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [ha₂_mem.1, Real.pi_pos], ha₂_mem.2⟩
          ⟨by linarith [ht0.1, Real.pi_pos], ht0.2⟩ ha2_t
      have h1u : Real.sin t ≤ y₁ := by
        have ht_b2 : t ≤ b₂ := ht2.trans (min_le_right _ _)
        rw [← Real.sin_arcsin (by linarith) hy₁_le]
        exact Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [ht0.1, Real.pi_pos], ht0.2⟩
          ⟨by linarith [hb₂_mem.1, Real.pi_pos], hb₂_mem.2⟩ ht_b2
      exact ⟨h0l, h0u, h1l, h1u⟩

private theorem isCircleEntryPoint_gridBox_firstQuad {n : ℕ} (hn : 1 ≤ n) {i j : ℤ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hB : gridBox n i j ∈ circleBoxes n) :
    let t₁ := max (Real.arccos (((i : ℝ) + 1) / n)) (Real.arcsin ((j : ℝ) / n))
    (∀ p, IsCircleEntryPoint (gridBox n i j) p ↔ p = circlePoint t₁) ∧
      (circlePoint t₁ ∈ verticalBoxSides n i j ↔
        Real.arcsin ((j : ℝ) / n) ≤ Real.arccos (((i : ℝ) + 1) / n)) ∧
      (circlePoint t₁ ∈ horizontalBoxSides n i j ↔
        Real.arccos (((i : ℝ) + 1) / n) ≤ Real.arcsin ((j : ℝ) / n)) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hlow, hhigh, hi1, hj1⟩ := firstQuad_box_bounds hn hi hj hB
  obtain ⟨t₁, t₂, ht₁_nn, ht₁_lt_t₂, ht₂_le, ht₁_eq, ht₂_eq, hmem⟩ :=
    firstQuad_entry_angle_exists hn hi hj hB
  dsimp only
  rw [← ht₁_eq]
  have ht₁_Ico : t₁ ∈ Ico 0 (2 * π) := ⟨ht₁_nn, by linarith [ht₁_lt_t₂, ht₂_le, Real.pi_pos]⟩
  have hpre : ∀ᶠ t in 𝓝[<] t₁, circlePoint t ∉ gridBox n i j := by
    have hIoo : Ioo (t₁ - π) t₁ ∈ 𝓝[<] t₁ :=
      Ioo_mem_nhdsLT (by linarith [Real.pi_pos])
    filter_upwards [hIoo] with t ht
    rcases le_or_gt 0 t with ht0 | ht0
    · have ht_Ico : t ∈ Ico 0 (2 * π) :=
        ⟨ht0, by linarith [ht.2, ht₁_Ico.2]⟩
      rw [(hmem t ht_Ico).2, mem_Icc, not_and_or]
      exact Or.inl (not_le.mpr ht.2)
    · have ht2_Ico : t + 2 * π ∈ Ico 0 (2 * π) := by
        refine ⟨by linarith [ht.1, ht₁_nn], by linarith⟩
      rw [show circlePoint t = circlePoint (t + 2 * π) by
        simpa using (circlePoint_add_two_pi_mul_int t 1).symm]
      rw [(hmem (t + 2 * π) ht2_Ico).2, mem_Icc, not_and_or]
      right; apply not_le.mpr
      have : t + 2 * π > π / 2 := by
        linarith [ht.1, ht₁_nn, Real.pi_pos]
      linarith [ht₂_le]
  have hpost : ∀ᶠ t in 𝓝[>] t₁, circlePoint t ∈ interior (gridBox n i j) := by
    have hIoo : Ioo t₁ t₂ ∈ 𝓝[>] t₁ := Ioo_mem_nhdsGT ht₁_lt_t₂
    filter_upwards [hIoo] with t ht
    have ht_Ico : t ∈ Ico 0 (2 * π) :=
      ⟨ht₁_nn.trans ht.1.le, by linarith [ht.2, ht₂_le, Real.pi_pos]⟩
    exact ((hmem t ht_Ico).1).mpr ht
  have hp_mem : circlePoint t₁ ∈ gridBox n i j :=
    ((hmem t₁ ht₁_Ico).2).mpr ⟨le_rfl, ht₁_lt_t₂.le⟩
  have huniq : ∀ p, IsCircleEntryPoint (gridBox n i j) p ↔ p = circlePoint t₁ := by
    refine fun p ↦ ⟨?_, fun hp ↦ hp ▸ ⟨t₁, rfl, hp_mem, hpre, hpost⟩⟩
    rintro ⟨t₀, rfl, ht₀_mem, ht₀_pre, ht₀_post⟩
    have ht₀_Ico_ex : ∃ k : ℤ, t₀ + 2 * π * k ∈ Ico 0 (2 * π) := by
      obtain ⟨θ, ⟨hθ1, hθ2⟩, _⟩ := existsUnique_angle_Ico_two_pi (circlePoint_mem_unitCircle t₀)
      obtain ⟨k, hk⟩ := circlePoint_eq_iff.mp hθ2.symm
      refine ⟨-k, ?_⟩
      have heq : t₀ + 2 * π * ((-k : ℤ) : ℝ) = θ := by push_cast; linarith
      rw [heq]; exact hθ1
    obtain ⟨k, hk⟩ := ht₀_Ico_ex
    set u := t₀ + 2 * π * k
    have hu_mem : circlePoint u ∈ gridBox n i j := by
      rwa [circlePoint_add_two_pi_mul_int]
    have hu_Icc : u ∈ Icc t₁ t₂ := ((hmem u hk).2).mp hu_mem
    have hshift : Tendsto (fun t : ℝ ↦ t - 2 * π * k) (𝓝[<] u) (𝓝[<] t₀) := by
      simpa [u] using tendsto_sub_const_nhdsLT u (2 * π * k)
    have hu_pre : ∀ᶠ t in 𝓝[<] u, circlePoint t ∉ gridBox n i j := by
      refine (hshift.eventually ht₀_pre).mono fun t ht hmem_t ↦ ht ?_
      have heq : circlePoint (t - 2 * π * k) = circlePoint t := by
        simpa [sub_add_cancel] using (circlePoint_add_two_pi_mul_int (t - 2 * π * k) k).symm
      rwa [heq]
    have hu_eq : u = t₁ := by
      by_contra hne
      have hu_gt : t₁ < u := lt_of_le_of_ne hu_Icc.1 (Ne.symm hne)
      obtain ⟨t, ht1, ht2⟩ := (hu_pre.and (Ioo_mem_nhdsLT hu_gt)).exists
      have ht_Ico : t ∈ Ico 0 (2 * π) :=
        ⟨ht₁_nn.trans ht2.1.le, by linarith [ht2.2, hu_Icc.2, ht₂_le, Real.pi_pos]⟩
      exact ht1 (((hmem t ht_Ico).2).mpr ⟨ht2.1.le, ht2.2.le.trans hu_Icc.2⟩)
    rw [show circlePoint t₀ = circlePoint u from (circlePoint_add_two_pi_mul_int t₀ k).symm, hu_eq]
  refine ⟨huniq, ?_, ?_⟩
  · have hcos1 : Real.cos t₁ = (((i : ℝ) + 1) / n) ↔
        Real.arcsin ((j : ℝ) / n) ≤ Real.arccos (((i : ℝ) + 1) / n) := by
      set a₁ := Real.arccos (((i : ℝ) + 1) / n)
      set a₂ := Real.arcsin ((j : ℝ) / n)
      have ha₁ : a₁ ∈ Icc 0 π := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      have hx₁_nn : (0 : ℝ) ≤ ((i : ℝ) + 1) / n :=
        div_nonneg (by exact_mod_cast (by omega : 0 ≤ i + 1)) hnR.le
      have hx₁ : (((i : ℝ) + 1) / n) ∈ Icc (-1 : ℝ) 1 :=
        ⟨by linarith, (div_le_one hnR).mpr (by exact_mod_cast hi1)⟩
      have hcos_a1 : Real.cos a₁ = ((i : ℝ) + 1) / n := Real.cos_arccos hx₁.1 hx₁.2
      rw [← hcos_a1]
      have ht1_Icc : t₁ ∈ Icc 0 π := ⟨ht₁_nn, by linarith [ht₁_lt_t₂, ht₂_le, Real.pi_pos]⟩
      rw [Real.strictAntiOn_cos.injOn.eq_iff ht1_Icc ha₁, ht₁_eq]
      exact max_eq_left_iff
    have hcos_lt : (i : ℝ) / n < Real.cos t₁ := by
      have ht_b1 : t₁ < Real.arccos ((i : ℝ) / n) :=
        lt_of_lt_of_le ht₁_lt_t₂ (ht₂_eq ▸ min_le_left _ _)
      have hiR_nn : (0 : ℝ) ≤ (i : ℝ) / n := div_nonneg (by exact_mod_cast hi) hnR.le
      have hx₀_lt1 : (i : ℝ) / n < 1 := by
        rw [div_lt_one hnR]
        have : i < n := by
          by_contra! hge; nlinarith [sq_nonneg j]
        exact_mod_cast this
      rw [← Real.cos_arccos (by linarith) hx₀_lt1.le]
      exact Real.strictAntiOn_cos
        ⟨ht₁_nn, by linarith [ht₁_lt_t₂, ht₂_le, Real.pi_pos]⟩
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ ht_b1
    simp only [mem_verticalBoxSides_iff, hp_mem, true_and, circlePoint_apply_zero]
    exact ⟨fun h ↦ h.elim (fun h' ↦ False.elim (by linarith)) hcos1.mp,
      fun h ↦ Or.inr (hcos1.mpr h)⟩
  · have hsin1 : Real.sin t₁ = (j : ℝ) / n ↔
        Real.arccos (((i : ℝ) + 1) / n) ≤ Real.arcsin ((j : ℝ) / n) := by
      set a₁ := Real.arccos (((i : ℝ) + 1) / n)
      set a₂ := Real.arcsin ((j : ℝ) / n)
      have ha₂ : a₂ ∈ Icc (-(π / 2)) (π / 2) :=
        ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
      have hjR_nn : (0 : ℝ) ≤ (j : ℝ) / n := div_nonneg (by exact_mod_cast hj) hnR.le
      have hy₀_lt1 : (j : ℝ) / n < 1 := by
        rw [div_lt_one hnR]
        have : j < n := by
          by_contra! hge; nlinarith [sq_nonneg i]
        exact_mod_cast this
      have hsin_a2 : Real.sin a₂ = (j : ℝ) / n := Real.sin_arcsin (by linarith) hy₀_lt1.le
      rw [← hsin_a2]
      have ht1_Icc : t₁ ∈ Icc (-(π / 2)) (π / 2) :=
        ⟨by linarith [ht₁_nn, Real.pi_pos], ht₁_lt_t₂.le.trans ht₂_le⟩
      rw [Real.strictMonoOn_sin.injOn.eq_iff ht1_Icc ha₂, ht₁_eq]
      exact max_eq_right_iff
    have hsin_lt : Real.sin t₁ < ((j : ℝ) + 1) / n := by
      have ht_b2 : t₁ < Real.arcsin (((j : ℝ) + 1) / n) :=
        lt_of_lt_of_le ht₁_lt_t₂ (ht₂_eq ▸ min_le_right _ _)
      have hy₁_nn : (0 : ℝ) ≤ ((j : ℝ) + 1) / n :=
        div_nonneg (by exact_mod_cast (by omega : 0 ≤ j + 1)) hnR.le
      have hy₁ : ((j : ℝ) + 1) / n ≤ 1 := (div_le_one hnR).mpr (by exact_mod_cast hj1)
      rw [← Real.sin_arcsin (by linarith) hy₁]
      exact Real.strictMonoOn_sin
        ⟨by linarith [ht₁_nn, Real.pi_pos], ht₁_lt_t₂.le.trans ht₂_le⟩
        ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩ ht_b2
    simp only [mem_horizontalBoxSides_iff, hp_mem, true_and, circlePoint_apply_one]
    exact ⟨fun h ↦ h.elim hsin1.mp (fun h' ↦ False.elim (by linarith)),
      fun h ↦ Or.inl (hsin1.mpr h)⟩

private theorem existsUnique_circleEntryPoint_quad {n : ℕ} (hn : 1 ≤ n)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : B ∈ circleBoxes n) :
    (∃! p, IsCircleEntryPoint B p) ∧
      ∀ i j : ℤ, B = gridBox n i j →
        ∀ p, IsCircleEntryPoint B p →
          p ∈ verticalBoxSides n i j ∪ horizontalBoxSides n i j := by
  suffices h : ∀ (q : ℕ), ∀ {B : Set (EuclideanSpace ℝ (Fin 2))}, B ∈ circleBoxes n →
      (∃ i j : ℤ, B = gridBox n i j ∧
        ((q = 0 ∧ 0 ≤ i ∧ 0 ≤ j) ∨ (q = 1 ∧ i ≤ -1 ∧ 0 ≤ j) ∨
         (q = 2 ∧ i ≤ -1 ∧ j ≤ -1) ∨ (q = 3 ∧ 0 ≤ i ∧ j ≤ -1))) →
      (∃! p, IsCircleEntryPoint B p) ∧
        ∀ i j : ℤ, B = gridBox n i j →
          ∀ p, IsCircleEntryPoint B p →
            p ∈ verticalBoxSides n i j ∪ horizontalBoxSides n i j by
    have hBg := (mem_circleBoxes_iff hn).mp hB
    rw [mem_boxApprox_iff] at hBg
    obtain ⟨i, j, rfl⟩ := mem_gridBoxes_iff.mp hBg.1
    rcases le_or_gt 0 i with hi | hi <;> rcases le_or_gt 0 j with hj | hj
    · exact h 0 hB ⟨i, j, rfl, Or.inl ⟨rfl, hi, hj⟩⟩
    · exact h 3 hB ⟨i, j, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, hi, by omega⟩))⟩
    · exact h 1 hB ⟨i, j, rfl, Or.inr (Or.inl ⟨rfl, by omega, hj⟩)⟩
    · exact h 2 hB ⟨i, j, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))⟩
  intro q
  induction q with
  | zero =>
    rintro B hB ⟨i, j, rfl, hq⟩
    rcases hq with ⟨_, hi, hj⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
    · obtain ⟨huniq, hv, hh⟩ := isCircleEntryPoint_gridBox_firstQuad hn hi hj hB
      refine ⟨⟨_, (huniq _).mpr rfl, fun p hp ↦ (huniq p).mp hp⟩, ?_⟩
      rintro i' j' heq p hp
      obtain ⟨rfl, rfl⟩ := (gridBox_inj hn).mp heq
      rw [(huniq p).mp hp]
      rcases le_total (Real.arcsin ((j : ℝ) / n))
          (Real.arccos (((i : ℝ) + 1) / n)) with hle | hle
      · exact Or.inl (hv.mpr hle)
      · exact Or.inr (hh.mpr hle)
    · omega
    · omega
    · omega
  | succ q ih =>
    rintro B hB ⟨i, j, rfl, hq⟩
    have hprev : rot90.symm '' gridBox n i j = gridBox n j (-i - 1) := by
      have heq : rot90 '' gridBox n j (-i - 1) = gridBox n i j := by
        rw [rot90_image_gridBox]; congr 1; omega
      rw [← heq, ← Set.image_comp]; ext x; simp
    have hB_prev : gridBox n j (-i - 1) ∈ circleBoxes n := by
      rw [← hprev]; exact rot90_symm_image_mem_circleBoxes hn hB
    have hquad_prev : (q = 0 ∧ 0 ≤ j ∧ 0 ≤ -i - 1) ∨
        (q = 1 ∧ j ≤ -1 ∧ 0 ≤ -i - 1) ∨
        (q = 2 ∧ j ≤ -1 ∧ -i - 1 ≤ -1) ∨
        (q = 3 ∧ 0 ≤ j ∧ -i - 1 ≤ -1) := by
      rcases hq with ⟨h0, _⟩ | ⟨h1, hi, hj⟩ | ⟨h2, hi, hj⟩ | ⟨h3, hi, hj⟩
      · omega
      · left; exact ⟨by omega, hj, by omega⟩
      · right; left; exact ⟨by omega, hj, by omega⟩
      · right; right; left; exact ⟨by omega, hj, by omega⟩
    obtain ⟨⟨p₀, hp₀, hp₀_u⟩, hp₀_side⟩ := ih hB_prev ⟨j, -i - 1, rfl, hquad_prev⟩
    have heq_img : rot90 '' gridBox n j (-i - 1) = gridBox n i j := by
      rw [rot90_image_gridBox]; congr 1; omega
    refine ⟨⟨rot90 p₀, ?_, fun p hp ↦ ?_⟩, ?_⟩
    · change IsCircleEntryPoint (gridBox n i j) (rot90 p₀)
      rw [← heq_img, isCircleEntryPoint_rot90_image]; exact hp₀
    · have hp' : IsCircleEntryPoint (gridBox n j (-i - 1)) (rot90.symm p) := by
        rw [← isCircleEntryPoint_rot90_image, heq_img, rot90.apply_symm_apply]; exact hp
      have := hp₀_u _ hp'
      rw [← this, rot90.apply_symm_apply]
    · rintro i' j' heq p hp
      obtain ⟨rfl, rfl⟩ := (gridBox_inj hn).mp heq
      have hp' : IsCircleEntryPoint (gridBox n j (-i - 1)) (rot90.symm p) := by
        rw [← isCircleEntryPoint_rot90_image, heq_img, rot90.apply_symm_apply]; exact hp
      have hside := hp₀_side j (-i - 1) rfl (rot90.symm p) hp'
      have hrot_v : rot90 '' verticalBoxSides n j (-i - 1) = horizontalBoxSides n i j := by
        rw [rot90_image_verticalBoxSides]; congr 1; omega
      have hrot_h : rot90 '' horizontalBoxSides n j (-i - 1) = verticalBoxSides n i j := by
        rw [rot90_image_horizontalBoxSides]; congr 1; omega
      rcases hside with hside | hside
      · right; rw [← hrot_v]; exact ⟨rot90.symm p, hside, rot90.apply_symm_apply p⟩
      · left; rw [← hrot_h]; exact ⟨rot90.symm p, hside, rot90.apply_symm_apply p⟩

/-- Every box $B \in C(n)$ ($n \ge 1$) has a unique counterclockwise circle entry point, and that
entry point lies on a vertical or horizontal side of $B$. -/
theorem existsUnique_circleEntryPoint {n : ℕ} (hn : 1 ≤ n)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : B ∈ circleBoxes n) :
    ∃! p, IsCircleEntryPoint B p :=
  (existsUnique_circleEntryPoint_quad hn hB).1

/-- A box $B \in C(n)$ is *vertical* if its unique counterclockwise circle entry point lies on one
of its two vertical sides. -/
def IsVerticalCircleBox (n : ℕ) (B : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  B ∈ circleBoxes n ∧ ∃ i j : ℤ, B = gridBox n i j ∧
    ∃ p, IsCircleEntryPoint B p ∧ p ∈ verticalBoxSides n i j

/-- Definitional formula for `IsVerticalCircleBox`. -/
theorem isVerticalCircleBox_def (n : ℕ) (B : Set (EuclideanSpace ℝ (Fin 2))) :
    IsVerticalCircleBox n B ↔ B ∈ circleBoxes n ∧ ∃ i j : ℤ, B = gridBox n i j ∧
      ∃ p, IsCircleEntryPoint B p ∧ p ∈ verticalBoxSides n i j := by rfl

/-- A box $B \in C(n)$ is *horizontal* if its unique counterclockwise circle entry point lies on
one of its two horizontal sides. -/
def IsHorizontalCircleBox (n : ℕ) (B : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  B ∈ circleBoxes n ∧ ∃ i j : ℤ, B = gridBox n i j ∧
    ∃ p, IsCircleEntryPoint B p ∧ p ∈ horizontalBoxSides n i j

/-- Definitional formula for `IsHorizontalCircleBox`. -/
theorem isHorizontalCircleBox_def (n : ℕ) (B : Set (EuclideanSpace ℝ (Fin 2))) :
    IsHorizontalCircleBox n B ↔ B ∈ circleBoxes n ∧ ∃ i j : ℤ, B = gridBox n i j ∧
      ∃ p, IsCircleEntryPoint B p ∧ p ∈ horizontalBoxSides n i j := by rfl

/-- The finite set $C_{\mathrm{v}}(n)$ of vertical boxes in $C(n)$. -/
noncomputable def verticalCircleBoxes (n : ℕ) : Finset (Set (EuclideanSpace ℝ (Fin 2))) := by
  classical exact (circleBoxes n).filter fun B ↦ IsVerticalCircleBox n B

/-- Definitional formula for `verticalCircleBoxes`. -/
theorem verticalCircleBoxes_def (n : ℕ) :
    verticalCircleBoxes n =
      by classical exact (circleBoxes n).filter fun B ↦ IsVerticalCircleBox n B := by rfl

/-- Membership characterization for `verticalCircleBoxes`. -/
@[simp, grind =]
theorem mem_verticalCircleBoxes_iff {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin 2))} :
    B ∈ verticalCircleBoxes n ↔ IsVerticalCircleBox n B := by
  classical simp only [verticalCircleBoxes, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h ↦ h.1

/-- The finite set $C_{\mathrm{h}}(n)$ of horizontal boxes in $C(n)$. -/
noncomputable def horizontalCircleBoxes (n : ℕ) : Finset (Set (EuclideanSpace ℝ (Fin 2))) := by
  classical exact (circleBoxes n).filter fun B ↦ IsHorizontalCircleBox n B

/-- Definitional formula for `horizontalCircleBoxes`. -/
theorem horizontalCircleBoxes_def (n : ℕ) :
    horizontalCircleBoxes n =
      by classical exact (circleBoxes n).filter fun B ↦ IsHorizontalCircleBox n B := by rfl

/-- Membership characterization for `horizontalCircleBoxes`. -/
@[simp, grind =]
theorem mem_horizontalCircleBoxes_iff {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin 2))} :
    B ∈ horizontalCircleBoxes n ↔ IsHorizontalCircleBox n B := by
  classical simp only [horizontalCircleBoxes, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h ↦ h.1

/-- The finite set $C_{\mathrm{e}}(n) = C_{\mathrm{v}}(n) \cap C_{\mathrm{h}}(n)$ of boxes in
$C(n)$ entered at a vertex. -/
noncomputable def vertexEntryCircleBoxes (n : ℕ) : Finset (Set (EuclideanSpace ℝ (Fin 2))) := by
  classical exact verticalCircleBoxes n ∩ horizontalCircleBoxes n

/-- Definitional formula for `vertexEntryCircleBoxes`. -/
theorem vertexEntryCircleBoxes_def (n : ℕ) :
    vertexEntryCircleBoxes n =
      by classical exact verticalCircleBoxes n ∩ horizontalCircleBoxes n := by rfl

/-- Membership characterization for `vertexEntryCircleBoxes`. -/
@[simp, grind =]
theorem mem_vertexEntryCircleBoxes_iff {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin 2))} :
    B ∈ vertexEntryCircleBoxes n ↔ B ∈ verticalCircleBoxes n ∧ B ∈ horizontalCircleBoxes n := by
  classical simp [vertexEntryCircleBoxes]

/-- The finite set $C_{\alpha,\beta,\mathrm{v}}(n)$ of vertical boxes in `arcBoxes n α β`. -/
noncomputable def verticalArcBoxes (n : ℕ) (α β : ℝ) :
    Finset (Set (EuclideanSpace ℝ (Fin 2))) := by
  classical exact arcBoxes n α β ∩ verticalCircleBoxes n

/-- Definitional formula for `verticalArcBoxes`. -/
theorem verticalArcBoxes_def (n : ℕ) (α β : ℝ) :
    verticalArcBoxes n α β =
      by classical exact arcBoxes n α β ∩ verticalCircleBoxes n := by rfl

/-- Membership characterization for `verticalArcBoxes`. -/
@[simp, grind =]
theorem mem_verticalArcBoxes_iff {n : ℕ} {α β : ℝ} {B : Set (EuclideanSpace ℝ (Fin 2))} :
    B ∈ verticalArcBoxes n α β ↔ B ∈ arcBoxes n α β ∧ B ∈ verticalCircleBoxes n := by
  classical simp [verticalArcBoxes]

/-- The finite set $C_{\alpha,\beta,\mathrm{h}}(n)$ of horizontal boxes in `arcBoxes n α β`. -/
noncomputable def horizontalArcBoxes (n : ℕ) (α β : ℝ) :
    Finset (Set (EuclideanSpace ℝ (Fin 2))) := by
  classical exact arcBoxes n α β ∩ horizontalCircleBoxes n

/-- Definitional formula for `horizontalArcBoxes`. -/
theorem horizontalArcBoxes_def (n : ℕ) (α β : ℝ) :
    horizontalArcBoxes n α β =
      by classical exact arcBoxes n α β ∩ horizontalCircleBoxes n := by rfl

/-- Membership characterization for `horizontalArcBoxes`. -/
@[simp, grind =]
theorem mem_horizontalArcBoxes_iff {n : ℕ} {α β : ℝ} {B : Set (EuclideanSpace ℝ (Fin 2))} :
    B ∈ horizontalArcBoxes n α β ↔ B ∈ arcBoxes n α β ∧ B ∈ horizontalCircleBoxes n := by
  classical simp [horizontalArcBoxes]

/-- Every box in $C(n)$ ($n \ge 1$) is vertical or horizontal: $C_{\mathrm{v}}(n) \cup
C_{\mathrm{h}}(n) = C(n)$. -/
theorem verticalCircleBoxes_union_horizontalCircleBoxes {n : ℕ} (hn : 1 ≤ n) :
    verticalCircleBoxes n ∪ horizontalCircleBoxes n = circleBoxes n := by
  classical
  ext B
  simp only [Finset.mem_union, mem_verticalCircleBoxes_iff, mem_horizontalCircleBoxes_iff]
  refine ⟨fun h ↦ by rcases h with h | h <;> exact h.1, fun hB ↦ ?_⟩
  have hBg := (mem_circleBoxes_iff hn).mp hB
  rw [mem_boxApprox_iff] at hBg
  obtain ⟨i, j, rfl⟩ := mem_gridBoxes_iff.mp hBg.1
  obtain ⟨p, hp, _⟩ := existsUnique_circleEntryPoint hn hB
  rcases (existsUnique_circleEntryPoint_quad hn hB).2 i j rfl p hp with hside | hside
  · exact Or.inl ⟨hB, i, j, rfl, p, hp, hside⟩
  · exact Or.inr ⟨hB, i, j, rfl, p, hp, hside⟩

/-- For $n \ge 1$, any box in $C(n)$ that is both vertical and horizontal is exceptional. -/
theorem isExceptionalBox_of_mem_vertical_and_horizontal {n : ℕ} (hn : 1 ≤ n)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hv : B ∈ verticalCircleBoxes n)
    (hh : B ∈ horizontalCircleBoxes n) : IsExceptionalBox n B := by
  rw [mem_verticalCircleBoxes_iff] at hv
  rw [mem_horizontalCircleBoxes_iff] at hh
  obtain ⟨hB, i, j, rfl, p, hp, hpv⟩ := hv
  obtain ⟨_, i', j', heq', q, hq, hqh⟩ := hh
  obtain ⟨rfl, rfl⟩ := (gridBox_inj hn).mp heq'
  obtain ⟨_, _, hu⟩ := existsUnique_circleEntryPoint hn hB
  have hpq : q = p := (hu q hq).trans (hu p hp).symm
  rw [hpq] at hqh
  obtain ⟨t₀, rfl, _, _, _⟩ := hp
  refine (isExceptionalBox_gridBox_iff hn).mpr ?_
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_eq {a b : ℤ} {x y : ℝ} (hx : x = (a : ℝ) / n) (hy : y = (b : ℝ) / n)
      (hxy : x ^ 2 + y ^ 2 = 1) : a ^ 2 + b ^ 2 = (n : ℤ) ^ 2 := by
    have ha : (a : ℝ) = n * x := by rw [hx]; field_simp [hnR.ne']
    have hb : (b : ℝ) = n * y := by rw [hy]; field_simp [hnR.ne']
    exact_mod_cast (show (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = (n : ℝ) ^ 2 by
      rw [ha, hb]; linear_combination (n : ℝ) ^ 2 * hxy)
  have ht0 := mem_unitCircle_iff.mp (circlePoint_mem_unitCircle t₀)
  rcases hpv.2 with hx | hx <;> rcases hqh.2 with hy | hy
  · exact Or.inl (hsq_eq hx hy ht0)
  · exact Or.inr (Or.inr (Or.inl (hsq_eq hx (by push_cast; exact hy) ht0)))
  · exact Or.inr (Or.inl (hsq_eq (by push_cast; exact hx) hy ht0))
  · exact Or.inr (Or.inr (Or.inr (hsq_eq (by push_cast; exact hx) (by push_cast; exact hy) ht0)))

/-- Action of `rot90` on `verticalCircleBoxes`: it maps $C_{\mathrm{v}}(n)$ bijectively to
$C_{\mathrm{h}}(n)$. -/
theorem rot90_image_verticalCircleBoxes {n : ℕ} (hn : 1 ≤ n) :
    (verticalCircleBoxes n).map ⟨fun B ↦ rot90 '' B, Set.image_injective.mpr rot90.injective⟩ =
      horizontalCircleBoxes n := by
  ext B
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_verticalCircleBoxes_iff,
    mem_horizontalCircleBoxes_iff, isVerticalCircleBox_def, isHorizontalCircleBox_def]
  refine ⟨fun ⟨A, ⟨hA, i, j, hAeq, p, hp, hpv⟩, hAB⟩ ↦ ?_,
    fun ⟨hB, i, j, hBeq, p, hp, hph⟩ ↦ ?_⟩
  · subst hAeq; subst hAB
    exact ⟨rot90_image_mem_circleBoxes hn hA, -j - 1, i, rot90_image_gridBox n i j, rot90 p,
      isCircleEntryPoint_rot90_image.mpr hp,
      (rot90_image_verticalBoxSides n i j) ▸ ⟨p, hpv, rfl⟩⟩
  · subst hBeq
    have hrot : rot90 '' gridBox n j (-i - 1) = gridBox n i j := by
      rw [rot90_image_gridBox]; congr 1; omega
    have hprev : rot90.symm '' gridBox n i j = gridBox n j (-i - 1) := by
      rw [← hrot, ← Set.image_comp]; ext x; simp
    refine ⟨gridBox n j (-i - 1), ⟨hprev ▸ rot90_symm_image_mem_circleBoxes hn hB,
      j, -i - 1, rfl, rot90.symm p, ?_, ?_⟩, hrot⟩
    · rw [← isCircleEntryPoint_rot90_image, hrot, rot90.apply_symm_apply]; exact hp
    · have hrotv : rot90 '' verticalBoxSides n j (-i - 1) = horizontalBoxSides n i j := by
        rw [rot90_image_verticalBoxSides]; congr 1; omega
      obtain ⟨q, hq, hqp⟩ := hrotv ▸ hph
      rwa [← hqp, rot90.symm_apply_apply]

/-- Action of `rot90` on `horizontalCircleBoxes`: it maps $C_{\mathrm{h}}(n)$ bijectively to
$C_{\mathrm{v}}(n)$. -/
theorem rot90_image_horizontalCircleBoxes {n : ℕ} (hn : 1 ≤ n) :
    (horizontalCircleBoxes n).map ⟨fun B ↦ rot90 '' B, Set.image_injective.mpr rot90.injective⟩ =
      verticalCircleBoxes n := by
  ext B
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_horizontalCircleBoxes_iff,
    mem_verticalCircleBoxes_iff, isHorizontalCircleBox_def, isVerticalCircleBox_def]
  refine ⟨fun ⟨A, ⟨hA, i, j, hAeq, p, hp, hph⟩, hAB⟩ ↦ ?_,
    fun ⟨hB, i, j, hBeq, p, hp, hpv⟩ ↦ ?_⟩
  · subst hAeq; subst hAB
    exact ⟨rot90_image_mem_circleBoxes hn hA, -j - 1, i, rot90_image_gridBox n i j, rot90 p,
      isCircleEntryPoint_rot90_image.mpr hp,
      (rot90_image_horizontalBoxSides n i j) ▸ ⟨p, hph, rfl⟩⟩
  · subst hBeq
    have hrot : rot90 '' gridBox n j (-i - 1) = gridBox n i j := by
      rw [rot90_image_gridBox]; congr 1; omega
    have hprev : rot90.symm '' gridBox n i j = gridBox n j (-i - 1) := by
      rw [← hrot, ← Set.image_comp]; ext x; simp
    refine ⟨gridBox n j (-i - 1), ⟨hprev ▸ rot90_symm_image_mem_circleBoxes hn hB,
      j, -i - 1, rfl, rot90.symm p, ?_, ?_⟩, hrot⟩
    · rw [← isCircleEntryPoint_rot90_image, hrot, rot90.apply_symm_apply]; exact hp
    · have hroth : rot90 '' horizontalBoxSides n j (-i - 1) = verticalBoxSides n i j := by
        rw [rot90_image_horizontalBoxSides]; congr 1; omega
      obtain ⟨q, hq, hqp⟩ := hroth ▸ hpv
      rwa [← hqp, rot90.symm_apply_apply]

/-! ### Exact counts of vertical, horizontal, and vertex-entry circle boxes -/

private theorem mem_verticalCircleBoxes_gridBox_iff {n : ℕ} (hn : 1 ≤ n) {i j : ℤ} :
    gridBox n i j ∈ verticalCircleBoxes n ↔
      gridBox n i j ∈ circleBoxes n ∧
        ∃ p, IsCircleEntryPoint (gridBox n i j) p ∧ p ∈ verticalBoxSides n i j := by
  rw [mem_verticalCircleBoxes_iff, isVerticalCircleBox_def]
  refine ⟨fun ⟨hB, i', j', heq, p, hp, hpv⟩ ↦ ?_,
    fun ⟨hB, p, hp, hpv⟩ ↦ ⟨hB, i, j, rfl, p, hp, hpv⟩⟩
  obtain ⟨rfl, rfl⟩ := (gridBox_inj hn).mp heq
  exact ⟨hB, p, hp, hpv⟩

private theorem mem_horizontalCircleBoxes_gridBox_iff {n : ℕ} (hn : 1 ≤ n) {i j : ℤ} :
    gridBox n i j ∈ horizontalCircleBoxes n ↔
      gridBox n i j ∈ circleBoxes n ∧
        ∃ p, IsCircleEntryPoint (gridBox n i j) p ∧ p ∈ horizontalBoxSides n i j := by
  rw [mem_horizontalCircleBoxes_iff, isHorizontalCircleBox_def]
  refine ⟨fun ⟨hB, i', j', heq, p, hp, hph⟩ ↦ ?_,
    fun ⟨hB, p, hp, hph⟩ ↦ ⟨hB, i, j, rfl, p, hp, hph⟩⟩
  obtain ⟨rfl, rfl⟩ := (gridBox_inj hn).mp heq
  exact ⟨hB, p, hp, hph⟩

private theorem mem_verticalCircleBoxes_firstQuad_iff {n : ℕ} (hn : 1 ≤ n) {i j : ℤ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) :
    gridBox n i j ∈ verticalCircleBoxes n ↔
      i ^ 2 + j ^ 2 < (n : ℤ) ^ 2 ∧ (n : ℤ) ^ 2 < (i + 1) ^ 2 + (j + 1) ^ 2 ∧
        (i + 1) ^ 2 + j ^ 2 ≤ (n : ℤ) ^ 2 := by
  rw [mem_verticalCircleBoxes_gridBox_iff hn]
  refine ⟨fun ⟨hB, p, hp, hpv⟩ ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  · obtain ⟨hlow, hhigh, hi1, _⟩ := firstQuad_box_bounds hn hi hj hB
    obtain ⟨huniq, hv, _⟩ := isCircleEntryPoint_gridBox_firstQuad hn hi hj hB
    rw [(huniq p).mp hp, hv] at hpv
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hjR_nn : (0 : ℝ) ≤ (j : ℝ) / n := div_nonneg (by exact_mod_cast hj) hnR.le
    have hy₀_lt1 : (j : ℝ) / n < 1 := by
      rw [div_lt_one hnR]
      exact_mod_cast (by by_contra! hge; nlinarith [sq_nonneg i] : j < n)
    have hx₁_nn : (0 : ℝ) ≤ ((i : ℝ) + 1) / n :=
      div_nonneg (by exact_mod_cast (by omega : 0 ≤ i + 1)) hnR.le
    have hx₁_le : ((i : ℝ) + 1) / n ≤ 1 := (div_le_one hnR).mpr (by exact_mod_cast hi1)
    have hcos_le := Real.strictAntiOn_cos.antitoneOn
      ⟨Real.arcsin_nonneg.mpr hjR_nn,
        (Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hpv
    rw [Real.cos_arccos (by linarith) hx₁_le, Real.cos_arcsin, ← Real.sqrt_sq hx₁_nn] at hcos_le
    have hrem_nn : 0 ≤ 1 - ((j : ℝ) / n) ^ 2 := by nlinarith
    have hsq : (((i : ℝ) + 1) / n) ^ 2 ≤ 1 - ((j : ℝ) / n) ^ 2 := by
      by_contra! hgt; linarith [Real.sqrt_lt_sqrt hrem_nn hgt]
    refine ⟨hlow, hhigh, ?_⟩
    rw [div_pow, div_pow] at hsq
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hsq hn2.le
    field_simp at hmul; exact_mod_cast (by linarith : ((i : ℝ) + 1) ^ 2 + (j : ℝ) ^ 2 ≤ n ^ 2)
  · have hB : gridBox n i j ∈ circleBoxes n :=
      (gridBox_mem_circleBoxes_iff hn).mpr (by
        rw [minSq_firstQuad hi, minSq_firstQuad hj, maxSq_firstQuad hi, maxSq_firstQuad hj]
        exact ⟨h1, h2⟩)
    obtain ⟨huniq, hv, _⟩ := isCircleEntryPoint_gridBox_firstQuad hn hi hj hB
    obtain ⟨_, _, hi1, _⟩ := firstQuad_box_bounds hn hi hj hB
    refine ⟨hB, _, (huniq _).mpr rfl, hv.mpr ?_⟩
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hjR_nn : (0 : ℝ) ≤ (j : ℝ) / n := div_nonneg (by exact_mod_cast hj) hnR.le
    have hx₁_nn : (0 : ℝ) ≤ ((i : ℝ) + 1) / n :=
      div_nonneg (by exact_mod_cast (by omega : 0 ≤ i + 1)) hnR.le
    have hcos_le : ((i : ℝ) + 1) / n ≤ √(1 - ((j : ℝ) / n) ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      have hmul : (((i : ℝ) + 1) ^ 2 + (j : ℝ) ^ 2) ≤ (n : ℝ) ^ 2 := by exact_mod_cast h3
      rw [div_pow, div_pow]; have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have := div_le_div_of_nonneg_right hmul hn2.le; rw [div_self hn2.ne', add_div] at this
      linarith
    have hcos_a : Real.cos (Real.arccos (((i : ℝ) + 1) / n)) = ((i : ℝ) + 1) / n :=
      Real.cos_arccos (by linarith) ((div_le_one hnR).mpr (by exact_mod_cast hi1))
    have hcos_s : Real.cos (Real.arcsin ((j : ℝ) / n)) = √(1 - ((j : ℝ) / n) ^ 2) :=
      Real.cos_arcsin _
    rw [← hcos_a, ← hcos_s] at hcos_le
    exact (Real.strictAntiOn_cos.le_iff_ge
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      ⟨Real.arcsin_nonneg.mpr hjR_nn,
        (Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])⟩).mp hcos_le

private theorem mem_horizontalCircleBoxes_firstQuad_iff {n : ℕ} (hn : 1 ≤ n) {i j : ℤ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) :
    gridBox n i j ∈ horizontalCircleBoxes n ↔
      i ^ 2 + j ^ 2 < (n : ℤ) ^ 2 ∧ (n : ℤ) ^ 2 < (i + 1) ^ 2 + (j + 1) ^ 2 ∧
        (n : ℤ) ^ 2 ≤ (i + 1) ^ 2 + j ^ 2 := by
  rw [mem_horizontalCircleBoxes_gridBox_iff hn]
  refine ⟨fun ⟨hB, p, hp, hph⟩ ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  · obtain ⟨hlow, hhigh, hi1, _⟩ := firstQuad_box_bounds hn hi hj hB
    obtain ⟨huniq, _, hh⟩ := isCircleEntryPoint_gridBox_firstQuad hn hi hj hB
    rw [(huniq p).mp hp, hh] at hph
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hjR_nn : (0 : ℝ) ≤ (j : ℝ) / n := div_nonneg (by exact_mod_cast hj) hnR.le
    have hx₁_nn : (0 : ℝ) ≤ ((i : ℝ) + 1) / n :=
      div_nonneg (by exact_mod_cast (by omega : 0 ≤ i + 1)) hnR.le
    have hx₁_le : ((i : ℝ) + 1) / n ≤ 1 := (div_le_one hnR).mpr (by exact_mod_cast hi1)
    have hcos_le := Real.strictAntiOn_cos.antitoneOn
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      ⟨Real.arcsin_nonneg.mpr hjR_nn,
        (Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])⟩ hph
    rw [Real.cos_arccos (by linarith) hx₁_le, Real.cos_arcsin, ← Real.sqrt_sq hx₁_nn] at hcos_le
    have hsq : 1 - ((j : ℝ) / n) ^ 2 ≤ (((i : ℝ) + 1) / n) ^ 2 := by
      rcases le_or_gt (1 - ((j : ℝ) / n) ^ 2) 0 with _ | _
      · linarith [sq_nonneg (((i : ℝ) + 1) / n)]
      · by_contra! hgt; linarith [Real.sqrt_lt_sqrt (sq_nonneg _) hgt]
    refine ⟨hlow, hhigh, ?_⟩
    rw [div_pow, div_pow] at hsq
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hsq hn2.le
    field_simp at hmul; exact_mod_cast (by linarith : (n : ℝ) ^ 2 ≤ ((i : ℝ) + 1) ^ 2 + j ^ 2)
  · have hB : gridBox n i j ∈ circleBoxes n :=
      (gridBox_mem_circleBoxes_iff hn).mpr (by
        rw [minSq_firstQuad hi, minSq_firstQuad hj, maxSq_firstQuad hi, maxSq_firstQuad hj]
        exact ⟨h1, h2⟩)
    obtain ⟨huniq, _, hh⟩ := isCircleEntryPoint_gridBox_firstQuad hn hi hj hB
    obtain ⟨_, _, hi1, _⟩ := firstQuad_box_bounds hn hi hj hB
    refine ⟨hB, _, (huniq _).mpr rfl, hh.mpr ?_⟩
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hjR_nn : (0 : ℝ) ≤ (j : ℝ) / n := div_nonneg (by exact_mod_cast hj) hnR.le
    have hx₁_nn : (0 : ℝ) ≤ ((i : ℝ) + 1) / n :=
      div_nonneg (by exact_mod_cast (by omega : 0 ≤ i + 1)) hnR.le
    have hcos_le : √(1 - ((j : ℝ) / n) ^ 2) ≤ ((i : ℝ) + 1) / n := by
      apply Real.sqrt_le_iff.mpr; refine ⟨hx₁_nn, ?_⟩
      have hmul : (n : ℝ) ^ 2 ≤ ((i : ℝ) + 1) ^ 2 + (j : ℝ) ^ 2 := by exact_mod_cast h3
      rw [div_pow, div_pow]; have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have := div_le_div_of_nonneg_right hmul hn2.le; rw [div_self hn2.ne', add_div] at this
      linarith
    have hcos_a : Real.cos (Real.arccos (((i : ℝ) + 1) / n)) = ((i : ℝ) + 1) / n :=
      Real.cos_arccos (by linarith) ((div_le_one hnR).mpr (by exact_mod_cast hi1))
    have hcos_s : Real.cos (Real.arcsin ((j : ℝ) / n)) = √(1 - ((j : ℝ) / n) ^ 2) :=
      Real.cos_arcsin _
    rw [← hcos_a, ← hcos_s] at hcos_le
    exact (Real.strictAntiOn_cos.le_iff_ge
      ⟨Real.arcsin_nonneg.mpr hjR_nn,
        (Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩).mp hcos_le

private theorem mem_verticalCircleBoxes_rot90_iff {n : ℕ} (hn : 1 ≤ n) (i j : ℤ) :
    gridBox n i j ∈ verticalCircleBoxes n ↔
      gridBox n j (-i - 1) ∈ horizontalCircleBoxes n := by
  have himg : rot90 '' gridBox n j (-i - 1) = gridBox n i j := by
    rw [rot90_image_gridBox]; congr 1; omega
  rw [← himg, ← rot90_image_horizontalCircleBoxes hn, Finset.mem_map]
  refine ⟨fun ⟨A, hA, hAe⟩ ↦ ?_, fun h ↦ ⟨_, h, rfl⟩⟩
  have heq : A = gridBox n j (-i - 1) := Set.image_injective.mpr rot90.injective hAe
  exact heq ▸ hA

private theorem mem_horizontalCircleBoxes_rot90_iff {n : ℕ} (hn : 1 ≤ n) (i j : ℤ) :
    gridBox n i j ∈ horizontalCircleBoxes n ↔
      gridBox n j (-i - 1) ∈ verticalCircleBoxes n := by
  have himg : rot90 '' gridBox n j (-i - 1) = gridBox n i j := by
    rw [rot90_image_gridBox]; congr 1; omega
  rw [← himg, ← rot90_image_verticalCircleBoxes hn, Finset.mem_map]
  refine ⟨fun ⟨A, hA, hAe⟩ ↦ ?_, fun h ↦ ⟨_, h, rfl⟩⟩
  have heq : A = gridBox n j (-i - 1) := Set.image_injective.mpr rot90.injective hAe
  exact heq ▸ hA

private theorem mem_verticalCircleBoxes_secondQuad_iff {n : ℕ} (hn : 1 ≤ n) {i j : ℤ}
    (hi : i ≤ -1) (hj : 0 ≤ j) :
    gridBox n i j ∈ verticalCircleBoxes n ↔
      (i + 1) ^ 2 + j ^ 2 < (n : ℤ) ^ 2 ∧ (n : ℤ) ^ 2 < i ^ 2 + (j + 1) ^ 2 ∧
        (n : ℤ) ^ 2 ≤ (i + 1) ^ 2 + (j + 1) ^ 2 := by
  rw [mem_verticalCircleBoxes_rot90_iff hn,
    mem_horizontalCircleBoxes_firstQuad_iff hn hj (by omega : 0 ≤ -i - 1)]
  have h1 : (-i - 1 : ℤ) ^ 2 = (i + 1) ^ 2 := by ring
  have h2 : (-i - 1 + 1 : ℤ) ^ 2 = i ^ 2 := by ring
  rw [h1, h2]
  constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

private theorem mem_verticalCircleBoxes_thirdQuad_iff {n : ℕ} (hn : 1 ≤ n) {i j : ℤ}
    (hi : i ≤ -1) (hj : j ≤ -1) :
    gridBox n i j ∈ verticalCircleBoxes n ↔
      (i + 1) ^ 2 + (j + 1) ^ 2 < (n : ℤ) ^ 2 ∧ (n : ℤ) ^ 2 < i ^ 2 + j ^ 2 ∧
        i ^ 2 + (j + 1) ^ 2 ≤ (n : ℤ) ^ 2 := by
  rw [mem_verticalCircleBoxes_rot90_iff hn, mem_horizontalCircleBoxes_rot90_iff hn,
    mem_verticalCircleBoxes_firstQuad_iff hn (by omega : 0 ≤ -i - 1) (by omega : 0 ≤ -j - 1)]
  have h1 : (-i - 1 : ℤ) ^ 2 = (i + 1) ^ 2 := by ring
  have h2 : (-i - 1 + 1 : ℤ) ^ 2 = i ^ 2 := by ring
  have h3 : (-j - 1 : ℤ) ^ 2 = (j + 1) ^ 2 := by ring
  have h4 : (-j - 1 + 1 : ℤ) ^ 2 = j ^ 2 := by ring
  rw [h1, h2, h3, h4]

private theorem mem_verticalCircleBoxes_fourthQuad_iff {n : ℕ} (hn : 1 ≤ n) {i j : ℤ}
    (hi : 0 ≤ i) (hj : j ≤ -1) :
    gridBox n i j ∈ verticalCircleBoxes n ↔
      i ^ 2 + (j + 1) ^ 2 < (n : ℤ) ^ 2 ∧ (n : ℤ) ^ 2 < (i + 1) ^ 2 + j ^ 2 ∧
        (n : ℤ) ^ 2 ≤ i ^ 2 + j ^ 2 := by
  rw [mem_verticalCircleBoxes_rot90_iff hn, mem_horizontalCircleBoxes_rot90_iff hn,
    mem_verticalCircleBoxes_rot90_iff hn, show -(-i - 1) - 1 = i by omega,
    mem_horizontalCircleBoxes_firstQuad_iff hn (by omega : 0 ≤ -j - 1) hi]
  have h1 : (-j - 1 : ℤ) ^ 2 = (j + 1) ^ 2 := by ring
  have h2 : (-j - 1 + 1 : ℤ) ^ 2 = j ^ 2 := by ring
  rw [h1, h2]
  constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

private theorem int_sqrt_bounds {m : ℤ} (hm : 0 ≤ m) :
    (Int.sqrt m) ^ 2 ≤ m ∧ m < (Int.sqrt m + 1) ^ 2 := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  change ((Nat.sqrt k : ℤ) ^ 2 ≤ (k : ℤ)) ∧ ((k : ℤ) < ((Nat.sqrt k : ℤ) + 1) ^ 2)
  exact ⟨by exact_mod_cast (by simpa [sq] using Nat.sqrt_le k),
    by exact_mod_cast (by simpa [sq] using Nat.lt_succ_sqrt k)⟩

private theorem upperVerticalIndex_unique {n : ℕ} (hn : 1 ≤ n) {i : ℤ}
    (hi_lo : -(n : ℤ) ≤ i) (hi_hi : i ≤ (n : ℤ) - 1) :
    ∃! j : ℤ, 0 ≤ j ∧ gridBox n i j ∈ verticalCircleBoxes n := by
  rcases le_or_gt 0 i with hi | hi
  · set j₀ : ℤ := Int.sqrt ((n : ℤ) ^ 2 - (i + 1) ^ 2)
    have hj₀_nn : 0 ≤ j₀ := Int.sqrt_nonneg _
    have ⟨hj₀_le, hj₀_lt⟩ := int_sqrt_bounds (by nlinarith : 0 ≤ (n : ℤ) ^ 2 - (i + 1) ^ 2)
    refine ⟨j₀, ⟨hj₀_nn, ?_⟩, fun j ⟨hj_nn, hjB⟩ ↦ ?_⟩
    · rw [mem_verticalCircleBoxes_firstQuad_iff hn hi hj₀_nn]
      exact ⟨by nlinarith, by linarith, by linarith⟩
    · rw [mem_verticalCircleBoxes_firstQuad_iff hn hi hj_nn] at hjB
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (j + 1) ^ 2 ≤ j₀ ^ 2 := by nlinarith
        linarith [hjB.2.1]
      · have : (j₀ + 1) ^ 2 ≤ j ^ 2 := by nlinarith
        linarith [hjB.2.2]
  · have hm_pos : 1 ≤ (n : ℤ) ^ 2 - (i + 1) ^ 2 := by nlinarith
    set j₀ : ℤ := Int.sqrt ((n : ℤ) ^ 2 - (i + 1) ^ 2 - 1)
    have hj₀_nn : 0 ≤ j₀ := Int.sqrt_nonneg _
    have ⟨hj₀_le, hj₀_lt⟩ := int_sqrt_bounds (by omega : 0 ≤ (n : ℤ) ^ 2 - (i + 1) ^ 2 - 1)
    refine ⟨j₀, ⟨hj₀_nn, ?_⟩, fun j ⟨hj_nn, hjB⟩ ↦ ?_⟩
    · rw [mem_verticalCircleBoxes_secondQuad_iff hn (by omega) hj₀_nn]
      exact ⟨by nlinarith, by nlinarith, by linarith⟩
    · rw [mem_verticalCircleBoxes_secondQuad_iff hn (by omega) hj_nn] at hjB
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (j + 1) ^ 2 ≤ j₀ ^ 2 := by nlinarith
        linarith [hjB.2.2]
      · have : (j₀ + 1) ^ 2 ≤ j ^ 2 := by nlinarith
        linarith [hjB.1]

private theorem lowerVerticalIndex_unique {n : ℕ} (hn : 1 ≤ n) {i : ℤ}
    (hi_lo : -(n : ℤ) ≤ i) (hi_hi : i ≤ (n : ℤ) - 1) :
    ∃! j : ℤ, j ≤ -1 ∧ gridBox n i j ∈ verticalCircleBoxes n := by
  rcases le_or_gt 0 i with hi | hi
  · have hm_pos : 1 ≤ (n : ℤ) ^ 2 - i ^ 2 := by nlinarith
    set k₀ : ℤ := Int.sqrt ((n : ℤ) ^ 2 - i ^ 2 - 1)
    have hk₀_nn : 0 ≤ k₀ := Int.sqrt_nonneg _
    have ⟨hk₀_le, hk₀_lt⟩ := int_sqrt_bounds (by omega : 0 ≤ (n : ℤ) ^ 2 - i ^ 2 - 1)
    refine ⟨-1 - k₀, ⟨by omega, ?_⟩, fun j ⟨hj_neg, hjB⟩ ↦ ?_⟩
    · rw [mem_verticalCircleBoxes_fourthQuad_iff hn hi (by omega)]
      have h1 : (-1 - k₀ + 1 : ℤ) ^ 2 = k₀ ^ 2 := by ring
      have h2 : (-1 - k₀ : ℤ) ^ 2 = (k₀ + 1) ^ 2 := by ring
      rw [h1, h2]; exact ⟨by linarith, by nlinarith, by linarith⟩
    · rw [mem_verticalCircleBoxes_fourthQuad_iff hn hi hj_neg] at hjB
      set k := -1 - j
      have h1 : (j + 1) ^ 2 = k ^ 2 := by dsimp [k]; ring
      have h2 : j ^ 2 = (k + 1) ^ 2 := by dsimp [k]; ring
      rw [h1, h2] at hjB
      have hk_eq : k = k₀ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (k + 1) ^ 2 ≤ k₀ ^ 2 := by nlinarith
          linarith [hjB.2.2]
        · have : (k₀ + 1) ^ 2 ≤ k ^ 2 := by nlinarith
          linarith [hjB.1]
      omega
  · have hm_nn : 0 ≤ (n : ℤ) ^ 2 - i ^ 2 := by nlinarith
    set k₀ : ℤ := Int.sqrt ((n : ℤ) ^ 2 - i ^ 2)
    have hk₀_nn : 0 ≤ k₀ := Int.sqrt_nonneg _
    have ⟨hk₀_le, hk₀_lt⟩ := int_sqrt_bounds hm_nn
    refine ⟨-1 - k₀, ⟨by omega, ?_⟩, fun j ⟨hj_neg, hjB⟩ ↦ ?_⟩
    · rw [mem_verticalCircleBoxes_thirdQuad_iff hn (by omega) (by omega)]
      have h1 : (-1 - k₀ + 1 : ℤ) ^ 2 = k₀ ^ 2 := by ring
      have h2 : (-1 - k₀ : ℤ) ^ 2 = (k₀ + 1) ^ 2 := by ring
      rw [h1, h2]; exact ⟨by nlinarith, by linarith, by linarith⟩
    · rw [mem_verticalCircleBoxes_thirdQuad_iff hn (by omega) hj_neg] at hjB
      set k := -1 - j
      have h1 : (j + 1) ^ 2 = k ^ 2 := by dsimp [k]; ring
      have h2 : j ^ 2 = (k + 1) ^ 2 := by dsimp [k]; ring
      rw [h1, h2] at hjB
      have hk_eq : k = k₀ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (k + 1) ^ 2 ≤ k₀ ^ 2 := by nlinarith
          linarith [hjB.2.1]
        · have : (k₀ + 1) ^ 2 ≤ k ^ 2 := by nlinarith
          linarith [hjB.2.2]
      omega

private theorem mem_Icc_of_mem_circleBoxes {n : ℕ} (hn : 1 ≤ n) {i j : ℤ}
    (hB : gridBox n i j ∈ circleBoxes n) :
    -(n : ℤ) ≤ i ∧ i ≤ (n : ℤ) - 1 ∧ -(n : ℤ) ≤ j ∧ j ≤ (n : ℤ) - 1 := by
  have h := (gridBox_mem_circleBoxes_iff hn).mp hB
  have hmin_i : min (i ^ 2) ((i + 1) ^ 2) < (n : ℤ) ^ 2 := by
    linarith [le_min (sq_nonneg j) (sq_nonneg (j + 1))]
  have hmin_j : min (j ^ 2) ((j + 1) ^ 2) < (n : ℤ) ^ 2 := by
    linarith [le_min (sq_nonneg i) (sq_nonneg (i + 1))]
  have hb (k : ℤ) (hk : min (k ^ 2) ((k + 1) ^ 2) < (n : ℤ) ^ 2) :
      -(n : ℤ) ≤ k ∧ k ≤ (n : ℤ) - 1 := by
    rcases le_or_gt 0 k with hk0 | hk0
    · rw [min_eq_left (by nlinarith)] at hk
      refine ⟨by omega, ?_⟩
      by_contra! hge; have : (n : ℤ) ≤ k := by omega
      nlinarith
    · rw [min_eq_right (by nlinarith)] at hk
      refine ⟨?_, by omega⟩
      by_contra! hlt; have : (n : ℤ) ≤ -(k + 1) := by omega
      nlinarith
  exact ⟨(hb i hmin_i).1, (hb i hmin_i).2, (hb j hmin_j).1, (hb j hmin_j).2⟩

/-- Exact cardinality $|C_{\mathrm{v}}(n)| = 4n$ for $n \ge 1$. -/
theorem card_verticalCircleBoxes {n : ℕ} (hn : 1 ≤ n) :
    (verticalCircleBoxes n).card = 4 * n := by
  classical
  let up := (verticalCircleBoxes n).filter fun B ↦ ∃ i j : ℤ, B = gridBox n i j ∧ 0 ≤ j
  let lo := (verticalCircleBoxes n).filter fun B ↦ ∃ i j : ℤ, B = gridBox n i j ∧ j ≤ -1
  have hpart : verticalCircleBoxes n = up ∪ lo := by
    ext B; simp only [Finset.mem_union, Finset.mem_filter, up, lo]
    refine ⟨fun hB ↦ ?_, fun h ↦ by rcases h with ⟨hB, _⟩ | ⟨hB, _⟩ <;> exact hB⟩
    have hBg := (mem_circleBoxes_iff hn).mp (mem_verticalCircleBoxes_iff.mp hB).1
    rw [mem_boxApprox_iff] at hBg
    obtain ⟨i, j, rfl⟩ := mem_gridBoxes_iff.mp hBg.1
    rcases le_or_gt 0 j with hj | hj
    · exact Or.inl ⟨hB, i, j, rfl, hj⟩
    · exact Or.inr ⟨hB, i, j, rfl, by omega⟩
  have hdisj : Disjoint up lo := by
    rw [Finset.disjoint_left]; rintro B h1 h2
    simp only [Finset.mem_filter, up, lo] at h1 h2
    obtain ⟨_, _, j₁, rfl, hj₁⟩ := h1; obtain ⟨_, _, j₂, heq, hj₂⟩ := h2
    obtain ⟨_, rfl⟩ := (gridBox_inj hn).mp heq; omega
  let idx := Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1)
  have hidx : idx.card = 2 * n := by dsimp [idx]; rw [Int.card_Icc]; omega
  let fB : Set (EuclideanSpace ℝ (Fin 2)) → ℤ := fun B ↦
    if h : ∃ i j : ℤ, B = gridBox n i j then h.choose else 0
  have hfB_eq (i j : ℤ) : fB (gridBox n i j) = i := by
    dsimp [fB]
    have hex : ∃ i' j' : ℤ, gridBox n i j = gridBox n i' j' := ⟨i, j, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    obtain ⟨j', hj'⟩ := hex.choose_spec
    exact ((gridBox_inj hn).mp hj').1.symm
  have hcard_half (Q : ℤ → Prop) [DecidablePred Q]
      (hU : ∀ i : ℤ, -(n : ℤ) ≤ i → i ≤ (n : ℤ) - 1 →
        ∃! j : ℤ, Q j ∧ gridBox n i j ∈ verticalCircleBoxes n) :
      ((verticalCircleBoxes n).filter fun B ↦ ∃ i j : ℤ, B = gridBox n i j ∧ Q j).card =
        2 * n := by
    let g : ℤ → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦
      if h : -(n : ℤ) ≤ i ∧ i ≤ (n : ℤ) - 1 then
        gridBox n i (hU i h.1 h.2).choose
      else ∅
    rw [← hidx]; refine Finset.card_nbij' fB g ?_ ?_ ?_ ?_
    · intro B hB
      simp only [Finset.mem_coe, Finset.mem_filter] at hB
      obtain ⟨hBv, i, j, rfl, _⟩ := hB; rw [hfB_eq]
      have hbd := mem_Icc_of_mem_circleBoxes hn (mem_verticalCircleBoxes_iff.mp hBv).1
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hbd.1, hbd.2.1⟩)
    · intro i hi
      have hi_mem := Finset.mem_Icc.mp (Finset.mem_coe.mp hi)
      dsimp [g]; rw [dite_eq_left_of_eq_true (eq_true hi_mem)]
      have hspec := (hU i hi_mem.1 hi_mem.2).choose_spec
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hspec.1.2, i, _, rfl, hspec.1.1⟩)
    · intro B hB
      simp only [Finset.mem_coe, Finset.mem_filter] at hB
      obtain ⟨hBv, i, j, rfl, hj⟩ := hB; rw [hfB_eq]
      have hbd := mem_Icc_of_mem_circleBoxes hn (mem_verticalCircleBoxes_iff.mp hBv).1
      have hi_mem : -(n : ℤ) ≤ i ∧ i ≤ (n : ℤ) - 1 := ⟨hbd.1, hbd.2.1⟩
      dsimp [g]; rw [dite_eq_left_of_eq_true (eq_true hi_mem)]
      rw [(hU i hi_mem.1 hi_mem.2).choose_spec.2 j ⟨hj, hBv⟩]
    · intro i hi
      have hi_mem := Finset.mem_Icc.mp (Finset.mem_coe.mp hi)
      dsimp [g]; rw [dite_eq_left_of_eq_true (eq_true hi_mem)]; exact hfB_eq i _
  have hup_card : up.card = 2 * n :=
    hcard_half (0 ≤ ·) (fun _ h1 h2 ↦ upperVerticalIndex_unique hn h1 h2)
  have hlo_card : lo.card = 2 * n :=
    hcard_half (· ≤ -1) (fun _ h1 h2 ↦ lowerVerticalIndex_unique hn h1 h2)
  rw [hpart, Finset.card_union_of_disjoint hdisj, hup_card, hlo_card]; ring

/-- Exact cardinality $|C_{\mathrm{h}}(n)| = 4n$ for $n \ge 1$. -/
theorem card_horizontalCircleBoxes {n : ℕ} (hn : 1 ≤ n) :
    (horizontalCircleBoxes n).card = 4 * n := by
  rw [← rot90_image_verticalCircleBoxes hn, Finset.card_map, card_verticalCircleBoxes hn]

private theorem lattice_circle_box_correspondence {n : ℕ} (hn : 1 ≤ n) {a b : ℤ}
    (hab : a ^ 2 + b ^ 2 = (n : ℤ) ^ 2) :
    ∃! B : Set (EuclideanSpace ℝ (Fin 2)),
      B ∈ vertexEntryCircleBoxes n ∧ IsCircleEntryPoint B !₂[(a : ℝ) / n, (b : ℝ) / n] := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hev : ∃ B ∈ vertexEntryCircleBoxes n,
      IsCircleEntryPoint B !₂[(a : ℝ) / n, (b : ℝ) / n] := by
    have hq1 {x y : ℤ} (hx : 0 < x) (hy : 0 ≤ y) (hxy : x ^ 2 + y ^ 2 = (n : ℤ) ^ 2) :
        gridBox n (x - 1) y ∈ vertexEntryCircleBoxes n ∧
          IsCircleEntryPoint (gridBox n (x - 1) y) !₂[(x : ℝ) / n, (y : ℝ) / n] := by
      have hi : 0 ≤ x - 1 := by omega
      have hlow : (x - 1) ^ 2 + y ^ 2 < (n : ℤ) ^ 2 := by nlinarith
      have hhigh : (n : ℤ) ^ 2 < x ^ 2 + (y + 1) ^ 2 := by nlinarith
      have hv : gridBox n (x - 1) y ∈ verticalCircleBoxes n :=
        (mem_verticalCircleBoxes_firstQuad_iff hn hi hy).mpr
          ⟨hlow, by simpa [sub_add_cancel] using hhigh, by simpa [sub_add_cancel] using hxy.le⟩
      have hh : gridBox n (x - 1) y ∈ horizontalCircleBoxes n :=
        (mem_horizontalCircleBoxes_firstQuad_iff hn hi hy).mpr
          ⟨hlow, by simpa [sub_add_cancel] using hhigh, by simpa [sub_add_cancel] using hxy.symm.le⟩
      refine ⟨mem_vertexEntryCircleBoxes_iff.mpr ⟨hv, hh⟩, ?_⟩
      have hB := (mem_verticalCircleBoxes_iff.mp hv).1
      obtain ⟨huniq, _, _⟩ := isCircleEntryPoint_gridBox_firstQuad hn hi hy hB
      rw [huniq]
      set t₁ := max (Real.arccos ((((x - 1 : ℤ) : ℝ) + 1) / n)) (Real.arcsin ((y : ℝ) / n))
      have hxy_eq : (((x - 1 : ℤ) : ℝ) + 1) / n = (x : ℝ) / n := by push_cast; ring
      have hx_nn : (0 : ℝ) ≤ (x : ℝ) / n := div_nonneg (by exact_mod_cast hx.le) hnR.le
      have hy_nn : (0 : ℝ) ≤ (y : ℝ) / n := div_nonneg (by exact_mod_cast hy) hnR.le
      have hle_x : (x : ℝ) / n ≤ 1 := (div_le_one hnR).mpr (by
        have : x ≤ n := by nlinarith [sq_nonneg y]
        exact_mod_cast this)
      have hle_y : (y : ℝ) / n ≤ 1 := (div_le_one hnR).mpr (by
        have : y ≤ n := by nlinarith [sq_nonneg x]
        exact_mod_cast this)
      have harc_eq : Real.arccos ((x : ℝ) / n) = Real.arcsin ((y : ℝ) / n) := by
        have hsin : Real.sin (Real.arccos ((x : ℝ) / n)) = (y : ℝ) / n := by
          rw [Real.sin_arccos, ← Real.sqrt_sq hy_nn]
          congr 1
          have hxyR : ((x : ℝ) / n) ^ 2 + ((y : ℝ) / n) ^ 2 = 1 := by
            rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]
            exact_mod_cast hxy
          linarith
        exact (Real.arcsin_eq_of_sin_eq hsin
          ⟨(Left.neg_nonpos_iff.mpr (div_nonneg Real.pi_pos.le (by norm_num))).trans
            (Real.arccos_nonneg _), Real.arccos_le_pi_div_two.mpr hx_nn⟩).symm
      have ht₁_eq : t₁ = Real.arccos ((x : ℝ) / n) := by
        dsimp [t₁]; rw [hxy_eq, ← harc_eq, max_self]
      have hpt : circlePoint t₁ = !₂[(x : ℝ) / n, (y : ℝ) / n] := by
        ext k; fin_cases k
        · change (circlePoint t₁) 0 = (x : ℝ) / n
          rw [circlePoint_apply_zero, ht₁_eq, Real.cos_arccos (by linarith) hle_x]
        · change (circlePoint t₁) 1 = (y : ℝ) / n
          rw [circlePoint_apply_one, ht₁_eq, harc_eq, Real.sin_arcsin (by linarith) hle_y]
      rw [← hpt]
    have hq_rot {B : Set (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 2)}
        (hBp : B ∈ vertexEntryCircleBoxes n ∧ IsCircleEntryPoint B p) :
        (rot90 '' B) ∈ vertexEntryCircleBoxes n ∧ IsCircleEntryPoint (rot90 '' B) (rot90 p) := by
      rw [mem_vertexEntryCircleBoxes_iff] at hBp ⊢
      have h1 : rot90 '' B ∈ horizontalCircleBoxes n := by
        rw [← rot90_image_verticalCircleBoxes hn, Finset.mem_map]; exact ⟨B, hBp.1.1, rfl⟩
      have h2 : rot90 '' B ∈ verticalCircleBoxes n := by
        rw [← rot90_image_horizontalCircleBoxes hn, Finset.mem_map]; exact ⟨B, hBp.1.2, rfl⟩
      exact ⟨⟨h2, h1⟩, isCircleEntryPoint_rot90_image.mpr hBp.2⟩
    have hnot00 : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h0; push Not at h0; rcases h0 with ⟨rfl, rfl⟩; nlinarith
    rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
    · have h1 := hq_rot (hq_rot (hq1 (by omega) (by omega : 0 ≤ -b)
        (by nlinarith : (-a) ^ 2 + (-b) ^ 2 = (n : ℤ) ^ 2)))
      refine ⟨_, h1.1, ?_⟩; convert h1.2 using 1
      ext k; fin_cases k <;> simp [rot90_apply_zero, rot90_apply_one, neg_div]
    · have h1 := hq_rot (hq_rot (hq1 (by omega) (le_refl 0)
        (by nlinarith : (-a) ^ 2 + 0 ^ 2 = (n : ℤ) ^ 2)))
      refine ⟨_, h1.1, ?_⟩; convert h1.2 using 1
      ext k; fin_cases k <;> simp [rot90_apply_zero, rot90_apply_one, neg_div]
    · have h1 := hq_rot (hq1 hb (by omega : 0 ≤ -a)
        (by nlinarith : b ^ 2 + (-a) ^ 2 = (n : ℤ) ^ 2))
      refine ⟨_, h1.1, ?_⟩; convert h1.2 using 1
      ext k; fin_cases k <;> simp [rot90_apply_zero, rot90_apply_one, neg_div]
    · have h1 := hq_rot (hq_rot (hq_rot (hq1 (by omega : 0 < -b) (le_refl 0)
        (by nlinarith : (-b) ^ 2 + 0 ^ 2 = (n : ℤ) ^ 2))))
      refine ⟨_, h1.1, ?_⟩; convert h1.2 using 1
      ext k; fin_cases k <;> simp [rot90_apply_zero, rot90_apply_one, neg_div]
    · exfalso; rcases hnot00 with h | h <;> exact h rfl
    · have h1 := hq_rot (hq1 hb (le_refl 0) (by nlinarith : b ^ 2 + 0 ^ 2 = (n : ℤ) ^ 2))
      refine ⟨_, h1.1, ?_⟩; convert h1.2 using 1
      ext k; fin_cases k <;> simp [rot90_apply_zero, rot90_apply_one]
    · have h1 := hq_rot (hq_rot (hq_rot (hq1 (by omega) ha.le
        (by nlinarith : (-b) ^ 2 + a ^ 2 = (n : ℤ) ^ 2))))
      refine ⟨_, h1.1, ?_⟩; convert h1.2 using 1
      ext k; fin_cases k <;> simp [rot90_apply_zero, rot90_apply_one, neg_div]
    · have h1 := hq1 ha (le_refl 0) hab; exact ⟨_, h1.1, h1.2⟩
    · have h1 := hq1 ha hb.le hab; exact ⟨_, h1.1, h1.2⟩
  obtain ⟨B₀, hB₀, hB₀p⟩ := hev
  refine ⟨B₀, ⟨hB₀, hB₀p⟩, fun B ⟨hB, hBp⟩ ↦ ?_⟩
  obtain ⟨t₀, ht₀, _, _, hpost⟩ := hBp
  obtain ⟨t₁, ht₁, _, _, hpost₀⟩ := hB₀p
  obtain ⟨k, hk⟩ := circlePoint_eq_iff.mp (ht₁.trans ht₀.symm)
  have hshift : Tendsto (fun t : ℝ ↦ t + 2 * π * k) (𝓝[>] t₀) (𝓝[>] t₁) := by
    rw [hk]
    exact tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_id.add continuous_const).tendsto t₀).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ ht ↦ add_lt_add_left ht _⟩
  have hpost₀' : ∀ᶠ t in 𝓝[>] t₀, circlePoint t ∈ interior B₀ := by
    refine (hshift.eventually hpost₀).mono fun t ht ↦ ?_
    rwa [circlePoint_add_two_pi_mul_int] at ht
  obtain ⟨t, htB, htB₀⟩ := (hpost.and hpost₀').exists
  have hBg := (mem_circleBoxes_iff hn).mp (mem_verticalCircleBoxes_iff.mp
    (mem_vertexEntryCircleBoxes_iff.mp hB).1).1
  rw [mem_boxApprox_iff] at hBg
  have hB₀g := (mem_circleBoxes_iff hn).mp (mem_verticalCircleBoxes_iff.mp
    (mem_vertexEntryCircleBoxes_iff.mp hB₀).1).1
  rw [mem_boxApprox_iff] at hB₀g
  by_contra hne
  exact (disjoint_interior_of_mem_gridBoxes hn hBg.1 hB₀g.1 hne).notMem_of_mem_left htB htB₀

private lemma round_gridCoord_eq {n : ℕ} (hn : 1 ≤ n) {a : ℤ} {x : ℝ}
    (hx : x = (a : ℝ) / n) : Int.floor ((n : ℝ) * x + 1 / 2) = a := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [hx, mul_div_cancel₀ _ hnR.ne']
  exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

private lemma round_gridCoord_succ_eq {n : ℕ} (hn : 1 ≤ n) {a : ℤ} {x : ℝ}
    (hx : x = ((a : ℝ) + 1) / n) : Int.floor ((n : ℝ) * x + 1 / 2) = a + 1 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [hx, mul_div_cancel₀ _ hnR.ne']
  exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- For $n \ge 1$, $|C_{\mathrm{e}}(n)| = r_2(n^2)$: the boxes in $C_{\mathrm{v}}(n) \cap
C_{\mathrm{h}}(n)$ bijectively correspond to integer solutions $(a, b) \in \mathbb{Z}^2$ of
$a^2 + b^2 = n^2$. -/
theorem card_vertexEntryCircleBoxes_eq_reprCount {n : ℕ} (hn : 1 ≤ n) :
    (vertexEntryCircleBoxes n).card =
      (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount (n ^ 2) := by
  classical
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [TauCeti.BinaryQuadraticForm.reprCount_def]
  have ha : 0 < (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).a := by decide
  have hD : (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).discrim < 0 := by
    norm_num [TauCeti.BinaryQuadraticForm.discrim_def, _root_.discrim]
  let toV : Set (EuclideanSpace ℝ (Fin 2)) → ℤ × ℤ := fun B ↦
    if h : B ∈ vertexEntryCircleBoxes n then
      let p := (existsUnique_circleEntryPoint hn (mem_verticalCircleBoxes_iff.mp
        (mem_vertexEntryCircleBoxes_iff.mp h).1).1).choose
      (Int.floor ((n : ℝ) * p 0 + 1 / 2), Int.floor ((n : ℝ) * p 1 + 1 / 2))
    else (0, 0)
  let fromV : ℤ × ℤ → Set (EuclideanSpace ℝ (Fin 2)) := fun v ↦
    if h : v.1 ^ 2 + v.2 ^ 2 = (n : ℤ) ^ 2 then
      (lattice_circle_box_correspondence hn h).choose
    else ∅
  have hentry_coords {B : Set (EuclideanSpace ℝ (Fin 2))} (hB' : B ∈ vertexEntryCircleBoxes n) :
      let hBc := (mem_verticalCircleBoxes_iff.mp (mem_vertexEntryCircleBoxes_iff.mp hB').1).1
      let p₀ := (existsUnique_circleEntryPoint hn hBc).choose
      let a := Int.floor ((n : ℝ) * p₀ 0 + 1 / 2)
      let b := Int.floor ((n : ℝ) * p₀ 1 + 1 / 2)
      p₀ = !₂[(a : ℝ) / n, (b : ℝ) / n] ∧ a ^ 2 + b ^ 2 = (n : ℤ) ^ 2 := by
    have hv := mem_verticalCircleBoxes_iff.mp (mem_vertexEntryCircleBoxes_iff.mp hB').1
    have hh := mem_horizontalCircleBoxes_iff.mp (mem_vertexEntryCircleBoxes_iff.mp hB').2
    obtain ⟨hBc, i, j, rfl, p, hp, hpv⟩ := hv
    obtain ⟨_, i', j', heq, q, hq, hqh⟩ := hh
    obtain ⟨rfl, rfl⟩ := (gridBox_inj hn).mp heq
    set p₀ := (existsUnique_circleEntryPoint hn hBc).choose
    have hp₀ := (existsUnique_circleEntryPoint hn hBc).choose_spec
    have hpp₀ : p = p₀ := hp₀.2 p hp
    have hqp₀ : q = p₀ := hp₀.2 q hq
    rw [hpp₀] at hpv; rw [hqp₀] at hqh
    have hp₀_C : p₀ ∈ unitCircle := by
      obtain ⟨t₀, ht₀, _, _, _⟩ := hp₀.1
      rw [← show circlePoint t₀ = p₀ from ht₀]; exact circlePoint_mem_unitCircle t₀
    have ha_eq : p₀ 0 = (Int.floor ((n : ℝ) * p₀ 0 + 1 / 2) : ℝ) / n := by
      rcases hpv.2 with hx | hx
      · rw [round_gridCoord_eq hn hx]; exact hx
      · rw [round_gridCoord_succ_eq hn hx]; push_cast; exact hx
    have hb_eq : p₀ 1 = (Int.floor ((n : ℝ) * p₀ 1 + 1 / 2) : ℝ) / n := by
      rcases hqh.2 with hy | hy
      · rw [round_gridCoord_eq hn hy]; exact hy
      · rw [round_gridCoord_succ_eq hn hy]; push_cast; exact hy
    have hC := mem_unitCircle_iff.mp hp₀_C
    rw [ha_eq, hb_eq, div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)] at hC
    exact ⟨by ext k; fin_cases k <;> [exact ha_eq; exact hb_eq], by exact_mod_cast hC⟩
  refine Finset.card_nbij' toV fromV ?_ ?_ ?_ ?_
  · intro B hB
    have hB' : B ∈ vertexEntryCircleBoxes n := Finset.mem_coe.mp hB
    dsimp [toV]; rw [dite_eq_left_of_eq_true (eq_true hB')]
    have ⟨_, hab⟩ := hentry_coords hB'
    rw [Finset.mem_coe, TauCeti.BinaryQuadraticForm.mem_reprShell_iff_of_posDef ha hD,
      TauCeti.BinaryQuadraticForm.eval_def]
    dsimp only; push_cast; linarith
  · intro v hv
    rw [Finset.mem_coe, TauCeti.BinaryQuadraticForm.mem_reprShell_iff_of_posDef ha hD,
      TauCeti.BinaryQuadraticForm.eval_def] at hv
    have hsq : v.1 ^ 2 + v.2 ^ 2 = (n : ℤ) ^ 2 := by
      dsimp only at hv; push_cast at hv; linarith
    dsimp [fromV]; rw [dite_eq_left_of_eq_true (eq_true hsq)]
    exact Finset.mem_coe.mpr (lattice_circle_box_correspondence hn hsq).choose_spec.1.1
  · intro B hB
    have hB' : B ∈ vertexEntryCircleBoxes n := Finset.mem_coe.mp hB
    dsimp [toV, fromV]; rw [dite_eq_left_of_eq_true (eq_true hB')]
    obtain ⟨hp₀_vec, hab⟩ := hentry_coords hB'
    rw [dite_eq_left_of_eq_true (eq_true hab)]
    have hBc := (mem_verticalCircleBoxes_iff.mp (mem_vertexEntryCircleBoxes_iff.mp hB').1).1
    exact ((lattice_circle_box_correspondence hn hab).choose_spec.2 B
      ⟨hB', hp₀_vec ▸ (existsUnique_circleEntryPoint hn hBc).choose_spec.1⟩).symm
  · intro v hv
    rw [Finset.mem_coe, TauCeti.BinaryQuadraticForm.mem_reprShell_iff_of_posDef ha hD,
      TauCeti.BinaryQuadraticForm.eval_def] at hv
    have hsq : v.1 ^ 2 + v.2 ^ 2 = (n : ℤ) ^ 2 := by
      dsimp only at hv; push_cast at hv; linarith
    dsimp [toV, fromV]; rw [dite_eq_left_of_eq_true (eq_true hsq)]
    have hB_spec := (lattice_circle_box_correspondence hn hsq).choose_spec.1
    rw [dite_eq_left_of_eq_true (eq_true hB_spec.1)]
    have hBc := (mem_verticalCircleBoxes_iff.mp (mem_vertexEntryCircleBoxes_iff.mp hB_spec.1).1).1
    have hp_eq : (existsUnique_circleEntryPoint hn hBc).choose =
        !₂[(v.1 : ℝ) / n, (v.2 : ℝ) / n] :=
      ((existsUnique_circleEntryPoint hn hBc).choose_spec.2 _ hB_spec.2).symm
    rw [hp_eq]
    ext
    · exact round_gridCoord_eq hn rfl
    · exact round_gridCoord_eq hn rfl

end Papers.arxiv_2211_06749
