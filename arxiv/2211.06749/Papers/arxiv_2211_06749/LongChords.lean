module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "Bertrand's paradox on a
   monitor", arXiv:2211.06749, https://arxiv.org/abs/2211.06749. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06749.AntipodalArcs
public import Papers.arxiv_2211_06749.CircleBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Long Physical Chords and Quadrant Subarc Approximation

Formalization of the first part of Section 3 (`main.tex`,
lines 468–608) of Martin Klazar, "Bertrand's paradox on a monitor" (`arXiv:2211.06749v2`), in
Lean under standard Lean axioms: the long physical chords $\mathrm{Ch}(n)$, their four-quadrant
symmetry $|\mathrm{Ch}(n)| = 4 |\mathrm{Ch}_{1\mathrm{q}}(n)|$ (`\eqref{DnaD1qn}`), and Step 1
approximating $|\mathrm{Ch}_{1\mathrm{q}}(n)|$ by subarc box-count products (`\eqref{intervals}`).

## Main declarations

* `IsLongPhysicalChord`, `isLongPhysicalChord_def`, `longChords`, `longChords_def`,
  `mem_longChords_iff`, `longChords_subset_discreteChords`, `longChordsQuadrant`,
  `longChordsQuadrant_def`, `mem_longChordsQuadrant_iff`, `card_longChordsQuadrant_eq`,
  `card_longChords_eq_four_mul`: long physical chords $\mathrm{Ch}(n)$, quadrant subsets
  $\mathrm{Ch}_{j\mathrm{q}}(n)$, and the four-fold symmetry identity `\eqref{DnaD1qn}`.
* `BasicStepAssumption`, `basicStepAssumption_def`, `subArcChordSet`, `subArcChordSet_def`,
  `exists_abs_card_longChordsQuadrant_sub_le`: the basic assumption $n > 6$, $1 \le k < n / 6$
  and the subarc product approximation `\eqref{intervals}`.

## Source correspondence

* `main.tex`, Section 3 (`arXiv:2211.06749v2`):
  * Lines 469–475: `IsLongPhysicalChord`, `longChords`, `longChords_subset_discreteChords`.
  * Lines 513–522: `longChordsQuadrant`, `card_longChordsQuadrant_eq`,
    `card_longChords_eq_four_mul`.
  * Lines 522–608 (Step 1, ): `BasicStepAssumption`, `subArcChordSet`,
    `exists_abs_card_longChordsQuadrant_sub_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Real Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2211_06749

/-! ### Long physical chords $\mathrm{Ch}(n)$ and quadrant symmetry (`\eqref{DnaD1qn}`) -/

/-- A pair $(B, B')$ of grid boxes is a *long physical chord* of $C(n)$ if $B, B' \in C(n)$ and
there exist $a \in B^o$ and $b \in (B')^o$ with $|ab| > \sqrt{3}$. -/
@[expose] def IsLongPhysicalChord (n : ℕ)
    (p : Set (EuclideanSpace ℝ (Fin 2)) × Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  p.1 ∈ circleBoxes n ∧ p.2 ∈ circleBoxes n ∧
    ∃ a ∈ interior p.1, ∃ b ∈ interior p.2, √3 < dist a b

/-- Definitional formula for `IsLongPhysicalChord`. -/
theorem isLongPhysicalChord_def (n : ℕ)
    (p : Set (EuclideanSpace ℝ (Fin 2)) × Set (EuclideanSpace ℝ (Fin 2))) :
    IsLongPhysicalChord n p ↔
      p.1 ∈ circleBoxes n ∧ p.2 ∈ circleBoxes n ∧
        ∃ a ∈ interior p.1, ∃ b ∈ interior p.2, √3 < dist a b := Iff.rfl

/-- The finite set $\mathrm{Ch}(n)$ of long physical chords in $C(n) \times C(n)$. -/
@[expose] noncomputable def longChords (n : ℕ) :
    Finset (Set (EuclideanSpace ℝ (Fin 2)) × Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact (circleBoxes n ×ˢ circleBoxes n).filter fun p ↦
    ∃ a ∈ interior p.1, ∃ b ∈ interior p.2, √3 < dist a b

/-- Definitional formula for `longChords`. -/
theorem longChords_def (n : ℕ) :
    longChords n = by
      classical
      exact (circleBoxes n ×ˢ circleBoxes n).filter fun p ↦
        ∃ a ∈ interior p.1, ∃ b ∈ interior p.2, √3 < dist a b := rfl

/-- Membership characterization for `longChords`. -/
@[simp, grind =]
theorem mem_longChords_iff {n : ℕ}
    {p : Set (EuclideanSpace ℝ (Fin 2)) × Set (EuclideanSpace ℝ (Fin 2))} :
    p ∈ longChords n ↔ IsLongPhysicalChord n p := by
  classical
  simp [longChords_def, IsLongPhysicalChord, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- Every long physical chord for $n \ge 1$ has distinct endpoints, so
$\mathrm{Ch}(n) \subseteq T(n)$. -/
theorem longChords_subset_discreteChords {n : ℕ} (hn : 1 ≤ n) :
    longChords n ⊆ discreteChords n := by
  intro p hp; rw [mem_longChords_iff] at hp; rw [mem_discreteChords_iff]
  refine ⟨hp.1, hp.2.1, fun heq ↦ ?_⟩
  obtain ⟨a, ha, b, hb, hdist⟩ := hp.2.2
  have hn0 : 0 < n := by omega
  obtain ⟨i, j, hB⟩ := mem_gridBoxes_iff.mp ((mem_boxApprox_iff.mp
    ((mem_circleBoxes_iff hn0).mp hp.1)).1)
  have hdiam : dist a b ≤ √2 / n := by
    rw [hB] at ha; rw [← heq, hB] at hb
    exact dist_le_sqrt_two_div_of_mem_gridBox hn0 (interior_subset ha) (interior_subset hb)
  have hsqrt : √2 < √3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hdiv : √2 / (n : ℝ) ≤ √2 := div_le_self (Real.sqrt_nonneg 2) (by exact_mod_cast hn)
  linarith

/-- The finite set $\mathrm{Ch}_{j\mathrm{q}}(n)$ of long physical chords
$(B, B') \in \mathrm{Ch}(n)$ whose first box $B$ lies in the $j$-th quadrant
$C_{(j-1)\pi/2,\, j\pi/2}(n)$. -/
@[expose] noncomputable def longChordsQuadrant (n j : ℕ) :
    Finset (Set (EuclideanSpace ℝ (Fin 2)) × Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact (longChords n).filter fun p ↦
    p.1 ∈ arcBoxes n (((j - 1 : ℕ) : ℝ) * (π / 2)) ((j : ℝ) * (π / 2))

/-- Definitional formula for `longChordsQuadrant`. -/
theorem longChordsQuadrant_def (n j : ℕ) :
    longChordsQuadrant n j = by
      classical
      exact (longChords n).filter fun p ↦
        p.1 ∈ arcBoxes n (((j - 1 : ℕ) : ℝ) * (π / 2)) ((j : ℝ) * (π / 2)) := rfl

/-- Membership characterization for `longChordsQuadrant`. -/
@[simp, grind =]
theorem mem_longChordsQuadrant_iff {n j : ℕ}
    {p : Set (EuclideanSpace ℝ (Fin 2)) × Set (EuclideanSpace ℝ (Fin 2))} :
    p ∈ longChordsQuadrant n j ↔
      IsLongPhysicalChord n p ∧
        p.1 ∈ arcBoxes n (((j - 1 : ℕ) : ℝ) * (π / 2)) ((j : ℝ) * (π / 2)) := by
  classical simp [longChordsQuadrant_def, mem_longChords_iff]

private theorem quadrant_sign_of_mem_arcBoxes {n j : ℕ} (hn : 1 ≤ n) (hj1 : 1 ≤ j) (hj4 : j ≤ 4)
    {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : B ∈ arcBoxes n (((j - 1 : ℕ) : ℝ) * (π / 2)) ((j : ℝ) * (π / 2))) :
    ∃ p ∈ interior B,
      (j = 1 ∧ 0 < p 0 ∧ 0 < p 1) ∨ (j = 2 ∧ p 0 < 0 ∧ 0 < p 1) ∨
      (j = 3 ∧ p 0 < 0 ∧ p 1 < 0) ∨ (j = 4 ∧ 0 < p 0 ∧ p 1 < 0) := by
  rw [mem_arcBoxes_iff hn, mem_boxApprox_iff, openCircleArc_def] at hB
  obtain ⟨_, _, hpB, t, ⟨ht1, ht2⟩, rfl⟩ := hB
  refine ⟨circlePoint t, hpB, ?_⟩
  rw [circlePoint_apply_zero, circlePoint_apply_one]
  have cos_neg (h1 : π / 2 < t) (h2 : t < 3 * π / 2) : Real.cos t < 0 := by
    have h := Real.sin_pos_of_pos_of_lt_pi (x := t - π / 2) (by linarith) (by linarith)
    rw [Real.sin_sub_pi_div_two] at h; linarith
  have sin_neg (h1 : π < t) (h2 : t < 2 * π) : Real.sin t < 0 := by
    have h := Real.sin_pos_of_pos_of_lt_pi (x := t - π) (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at h; linarith
  interval_cases j
  · simp only [Nat.sub_self, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul] at ht1 ht2
    exact Or.inl ⟨rfl, Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht2⟩,
      Real.sin_pos_of_pos_of_lt_pi ht1 (by linarith [Real.pi_pos])⟩
  · have ht1' : π / 2 < t := by push_cast at ht1; linarith
    have ht2' : t < π := by push_cast at ht2; linarith
    exact Or.inr (Or.inl ⟨rfl, cos_neg ht1' (by linarith [Real.pi_pos]),
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) ht2'⟩)
  · have ht1' : π < t := by push_cast at ht1; linarith
    have ht2' : t < 3 * π / 2 := by push_cast at ht2; linarith
    exact Or.inr (Or.inr (Or.inl ⟨rfl, cos_neg (by linarith [Real.pi_pos]) ht2',
      sin_neg ht1' (by linarith [Real.pi_pos])⟩))
  · have ht1' : 3 * π / 2 < t := by push_cast at ht1; linarith
    have ht2' : t < 2 * π := by push_cast at ht2; linarith
    have hcos : 0 < Real.cos t := by
      have h := Real.cos_pos_of_mem_Ioo (x := t - 2 * π) ⟨by linarith, by linarith⟩
      rwa [show t - 2 * π = t + (-1 : ℤ) * (2 * π) by ring, Real.cos_add_int_mul_two_pi] at h
    exact Or.inr (Or.inr (Or.inr ⟨rfl, hcos, sin_neg (by linarith [Real.pi_pos]) ht2'⟩))

private theorem same_quadrant_signs_of_mem_interior {n : ℕ} (hn : 1 ≤ n)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hBg : B ∈ gridBoxes n)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ interior B) (hq : q ∈ interior B) :
    ((0 < p 0 ↔ 0 < q 0) ∧ (p 0 < 0 ↔ q 0 < 0)) ∧
      ((0 < p 1 ↔ 0 < q 1) ∧ (p 1 < 0 ↔ q 1 < 0)) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨i, j, rfl⟩ := mem_gridBoxes_iff.mp hBg
  rw [mem_interior_gridBox_iff hn] at hp hq
  have pos_iff {z : ℤ} {u : ℝ} (hu1 : (z : ℝ) / n < u) (hu2 : u < ((z : ℝ) + 1) / n) :
      0 < u ↔ 0 ≤ z := by
    have h1 := (div_lt_iff₀ hnR).mp hu1; have h2 := (lt_div_iff₀ hnR).mp hu2
    refine ⟨fun h ↦ ?_, fun h ↦ (mul_pos_iff_of_pos_right hnR).mp (by
      have : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast h
      linarith)⟩
    have hmul : 0 < u * n := mul_pos h hnR
    have : (-1 : ℤ) < z := Int.cast_lt (R := ℝ).mp (by push_cast; linarith)
    omega
  have neg_iff {z : ℤ} {u : ℝ} (hu1 : (z : ℝ) / n < u) (hu2 : u < ((z : ℝ) + 1) / n) :
      u < 0 ↔ z < 0 := by
    have h1 := (div_lt_iff₀ hnR).mp hu1; have h2 := (lt_div_iff₀ hnR).mp hu2
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmul : u * n < 0 := mul_neg_of_neg_of_pos h hnR
      exact Int.cast_lt (R := ℝ).mp (by push_cast; linarith)
    · have hz1 : (z : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : z + 1 ≤ 0)
      have hdiv : ((z : ℝ) + 1) / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg hz1 hnR.le
      linarith
  exact ⟨⟨(pos_iff hp.1 hp.2.1).trans (pos_iff hq.1 hq.2.1).symm,
      (neg_iff hp.1 hp.2.1).trans (neg_iff hq.1 hq.2.1).symm⟩,
    ⟨(pos_iff hp.2.2.1 hp.2.2.2).trans (pos_iff hq.2.2.1 hq.2.2.2).symm,
      (neg_iff hp.2.2.1 hp.2.2.2).trans (neg_iff hq.2.2.1 hq.2.2.2).symm⟩⟩

/-- Distinct quadrants $j_1 \ne j_2$ in $\{1, 2, 3, 4\}$ have disjoint arc-box approximations.
-/
theorem disjoint_arcBoxes_quadrant {n j₁ j₂ : ℕ} (hn : 1 ≤ n)
    (hj₁1 : 1 ≤ j₁) (hj₁4 : j₁ ≤ 4) (hj₂1 : 1 ≤ j₂) (hj₂4 : j₂ ≤ 4) (hne : j₁ ≠ j₂) :
    Disjoint
      (arcBoxes n (((j₁ - 1 : ℕ) : ℝ) * (π / 2)) ((j₁ : ℝ) * (π / 2)))
      (arcBoxes n (((j₂ - 1 : ℕ) : ℝ) * (π / 2)) ((j₂ : ℝ) * (π / 2))) := by
  rw [Finset.disjoint_left]; intro B hB₁ hB₂
  have hBg : B ∈ gridBoxes n := (mem_boxApprox_iff.mp ((mem_arcBoxes_iff hn).mp hB₁)).1
  obtain ⟨p, hpB, hs₁⟩ := quadrant_sign_of_mem_arcBoxes hn hj₁1 hj₁4 hB₁
  obtain ⟨q, hqB, hs₂⟩ := quadrant_sign_of_mem_arcBoxes hn hj₂1 hj₂4 hB₂
  obtain ⟨⟨hx_pos, hx_neg⟩, ⟨hy_pos, hy_neg⟩⟩ := same_quadrant_signs_of_mem_interior hn hBg hpB hqB
  rcases hs₁ with ⟨rfl, hp0, hp1⟩ | ⟨rfl, hp0, hp1⟩ | ⟨rfl, hp0, hp1⟩ | ⟨rfl, hp0, hp1⟩ <;>
    rcases hs₂ with ⟨rfl, hq0, hq1⟩ | ⟨rfl, hq0, hq1⟩ | ⟨rfl, hq0, hq1⟩ | ⟨rfl, hq0, hq1⟩
  all_goals first
    | exact hne rfl
    | exact absurd (hx_pos.mp hp0) (not_lt.mpr hq0.le)
    | exact absurd (hx_neg.mp hp0) (not_lt.mpr hq0.le)
    | exact absurd (hy_pos.mp hp1) (not_lt.mpr hq1.le)
    | exact absurd (hy_neg.mp hp1) (not_lt.mpr hq1.le)

private theorem circleBoxes_eq_biUnion_quadrants {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Icc 1 4).biUnion
      (fun j ↦ arcBoxes n (((j - 1 : ℕ) : ℝ) * (π / 2)) ((j : ℝ) * (π / 2))) =
      circleBoxes n := by
  apply Finset.Subset.antisymm
  · rw [Finset.biUnion_subset]; intro j _; exact arcBoxes_subset_circleBoxes n _ _
  · intro B hB
    obtain ⟨hBg, p, hpB, hpC⟩ := mem_boxApprox_iff.mp ((mem_circleBoxes_iff hn).mp hB)
    obtain ⟨i, j, rfl⟩ := mem_gridBoxes_iff.mp hBg
    obtain ⟨hp0_ne, hp1_ne⟩ := coord_ne_zero_of_mem_interior_gridBox hn hpB
    obtain ⟨θ, ⟨⟨hθ0, hθ2⟩, hθp⟩, _⟩ := existsUnique_angle_Ico_two_pi hpC
    have hcos_ne : Real.cos θ ≠ 0 := by rwa [← hθp, circlePoint_apply_zero] at hp0_ne
    have hsin_ne : Real.sin θ ≠ 0 := by rwa [← hθp, circlePoint_apply_one] at hp1_ne
    have hne0 : θ ≠ 0 := fun h ↦ hsin_ne (by simp [h])
    have hne_pi2 : θ ≠ π / 2 := fun h ↦ hcos_ne (by simp [h])
    have hne_pi : θ ≠ π := fun h ↦ hsin_ne (by simp [h])
    have hne_3pi2 : θ ≠ 3 * π / 2 := fun h ↦ hcos_ne (by
      rw [h, show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi]; simp)
    have hmem (q : ℕ) (hq : θ ∈ Ioo (((q - 1 : ℕ) : ℝ) * (π / 2)) ((q : ℝ) * (π / 2))) :
        gridBox n i j ∈ arcBoxes n (((q - 1 : ℕ) : ℝ) * (π / 2)) ((q : ℝ) * (π / 2)) := by
      rw [mem_arcBoxes_iff hn, mem_boxApprox_iff]
      refine ⟨mem_gridBoxes_iff.mpr ⟨i, j, rfl⟩, p, hpB, ?_⟩
      rw [openCircleArc_def]; exact ⟨θ, hq, hθp⟩
    rw [Finset.mem_biUnion]
    by_cases h1 : θ < π / 2
    · refine ⟨1, by decide, hmem 1 ⟨?_, ?_⟩⟩
      · push_cast; linarith [lt_of_le_of_ne hθ0 hne0.symm]
      · push_cast; linarith
    · by_cases h2 : θ < π
      · refine ⟨2, by decide, hmem 2 ⟨?_, ?_⟩⟩
        · push_cast; linarith [lt_of_le_of_ne (not_lt.mp h1) hne_pi2.symm]
        · push_cast; linarith
      · by_cases h3 : θ < 3 * π / 2
        · refine ⟨3, by decide, hmem 3 ⟨?_, ?_⟩⟩
          · push_cast; linarith [lt_of_le_of_ne (not_lt.mp h2) hne_pi.symm]
          · push_cast; linarith
        · refine ⟨4, by decide, hmem 4 ⟨?_, ?_⟩⟩
          · push_cast; linarith [lt_of_le_of_ne (not_lt.mp h3) hne_3pi2.symm]
          · push_cast; linarith

private theorem rot90_mem_interior {p : EuclideanSpace ℝ (Fin 2)}
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hp : p ∈ interior B) :
    rot90 p ∈ interior (rot90 '' B) := by
  change rot90 p ∈ interior (rot90.toHomeomorph '' B)
  rw [← rot90.toHomeomorph.image_interior B]; exact ⟨p, hp, rfl⟩

private noncomputable def rot90PairEmb :
    (Set (EuclideanSpace ℝ (Fin 2)) × Set (EuclideanSpace ℝ (Fin 2))) ↪
      (Set (EuclideanSpace ℝ (Fin 2)) × Set (EuclideanSpace ℝ (Fin 2))) :=
  ⟨fun p ↦ (rot90 '' p.1, rot90 '' p.2), fun _ _ h ↦ Prod.ext
    (Set.image_injective.mpr rot90.injective (Prod.mk.inj h).1)
    (Set.image_injective.mpr rot90.injective (Prod.mk.inj h).2)⟩

private theorem rot90_image_mem_circleBoxes_of_mem {n : ℕ} (hn : 1 ≤ n)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : B ∈ circleBoxes n) :
    rot90 '' B ∈ circleBoxes n := by
  obtain ⟨hBg, p, hpB, hpC⟩ := mem_boxApprox_iff.mp ((mem_circleBoxes_iff hn).mp hB)
  rw [mem_circleBoxes_iff hn, mem_boxApprox_iff]
  refine ⟨rot90_image_mem_gridBoxes hBg, rot90 p, rot90_mem_interior hpB, ?_⟩
  rw [mem_unitCircle_iff] at hpC ⊢
  simp only [rot90_apply_zero, rot90_apply_one, neg_sq]; linarith

private theorem map_rot90PairEmb_longChordsQuadrant_subset {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) :
    (longChordsQuadrant n j).map rot90PairEmb ⊆ longChordsQuadrant n (j + 1) := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
  rw [mem_longChordsQuadrant_iff] at hp ⊢
  obtain ⟨⟨hp1, hp2, a, ha, b, hb, hdist⟩, hp_arc⟩ := hp
  dsimp only [rot90PairEmb]
  refine ⟨⟨rot90_image_mem_circleBoxes_of_mem hn hp1,
    rot90_image_mem_circleBoxes_of_mem hn hp2, rot90 a, rot90_mem_interior ha,
    rot90 b, rot90_mem_interior hb, by rwa [rot90.isometry.dist_eq]⟩, ?_⟩
  have hmem : rot90 '' p.1 ∈ arcBoxes n (((j - 1 : ℕ) : ℝ) * (π / 2) + π / 2)
      ((j : ℝ) * (π / 2) + π / 2) := by
    rw [← rot90_image_arcBoxes hn (((j - 1 : ℕ) : ℝ) * (π / 2)) ((j : ℝ) * (π / 2)),
      Finset.mem_map]
    exact ⟨p.1, hp_arc, rfl⟩
  rw [show j + 1 - 1 = j by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  convert hmem using 2; rw [Nat.cast_sub hj, Nat.cast_one]; ring

/-- For $n \ge 1$ and every quadrant $j \in \{1, 2, 3, 4\}$,
$|\mathrm{Ch}_{j\mathrm{q}}(n)| = |\mathrm{Ch}_{1\mathrm{q}}(n)|$. -/
theorem card_longChordsQuadrant_eq {n j : ℕ} (hn : 1 ≤ n) (hj : j ∈ Finset.Icc 1 4) :
    (longChordsQuadrant n j).card = (longChordsQuadrant n 1).card := by
  have step (m : ℕ) (hm : 1 ≤ m) :
      (longChordsQuadrant n m).card ≤ (longChordsQuadrant n (m + 1)).card :=
    (Finset.card_map _).symm.trans_le
      (Finset.card_le_card (map_rot90PairEmb_longChordsQuadrant_subset hn hm))
  have h51 : longChordsQuadrant n 5 = longChordsQuadrant n 1 := by
    ext p; simp only [mem_longChordsQuadrant_iff, and_congr_right_iff]; intro _
    rw [show (((5 - 1 : ℕ) : ℝ) * (π / 2)) = (((1 - 1 : ℕ) : ℝ) * (π / 2)) + 2 * π * (1 : ℤ) by
          norm_num; ring,
        show (((5 : ℕ) : ℝ) * (π / 2)) = (((1 : ℕ) : ℝ) * (π / 2)) + 2 * π * (1 : ℤ) by
          norm_num; ring,
        arcBoxes_add_two_pi_mul_int]
  have h12 := step 1 (by decide); have h23 := step 2 (by decide); have h34 := step 3 (by decide)
  have h41 : (longChordsQuadrant n 4).card ≤ (longChordsQuadrant n 1).card := by
    simpa [h51] using step 4 (by decide)
  simp only [Nat.reduceAdd] at h12 h23 h34
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hj4⟩; interval_cases j <;> omega

/-- Equation `\eqref{DnaD1qn}`: for every $n \ge 1$,
$|\mathrm{Ch}(n)| = 4 \cdot |\mathrm{Ch}_{1\mathrm{q}}(n)|$. -/
theorem card_longChords_eq_four_mul {n : ℕ} (hn : 1 ≤ n) :
    (longChords n).card = 4 * (longChordsQuadrant n 1).card := by
  have hunion : (Finset.Icc 1 4).biUnion (longChordsQuadrant n) = longChords n := by
    ext p; simp only [Finset.mem_biUnion, mem_longChordsQuadrant_iff, mem_longChords_iff]
    refine ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun hp ↦ ?_⟩
    have hp1 := hp.1; rw [← circleBoxes_eq_biUnion_quadrants hn, Finset.mem_biUnion] at hp1
    obtain ⟨j, hj, hpj⟩ := hp1; exact ⟨j, hj, hp, hpj⟩
  have hdisj :
      ((Finset.Icc 1 4 : Finset ℕ) : Set ℕ).PairwiseDisjoint (longChordsQuadrant n) := by
    intro j₁ hj₁ j₂ hj₂ hne
    change Disjoint _ _
    rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
    rw [Finset.disjoint_left]; intro p hp₁ hp₂
    rw [mem_longChordsQuadrant_iff] at hp₁ hp₂
    exact (Finset.disjoint_left.mp
      (disjoint_arcBoxes_quadrant hn hj₁.1 hj₁.2 hj₂.1 hj₂.2 hne)) hp₁.2 hp₂.2
  rw [← hunion, Finset.card_biUnion hdisj,
    Finset.sum_congr rfl fun j hj ↦ card_longChordsQuadrant_eq hn hj,
    Finset.sum_const, Nat.card_Icc]
  norm_num

/-! ### Step 1: Subarc product approximation `\eqref{intervals}` -/

/-- The *basic assumption on $n$ and $k$* from Section 3: $n > 6$, $1 \le k$, and $6k < n$. -/
@[expose] def BasicStepAssumption (n k : ℕ) : Prop :=
  6 < n ∧ 1 ≤ k ∧ 6 * k < n

/-- Definitional formula for `BasicStepAssumption`. -/
theorem basicStepAssumption_def (n k : ℕ) :
    BasicStepAssumption n k ↔ 6 < n ∧ 1 ≤ k ∧ 6 * k < n := Iff.rfl

/-- Product box set $C_i(n) \times C_{L(i,k)}(n)$ of guaranteed long chords for subarc $C_i$. -/
@[expose] noncomputable def subArcChordSet (n k i : ℕ) :
    Finset (Set (EuclideanSpace ℝ (Fin 2)) × Set (EuclideanSpace ℝ (Fin 2))) :=
  circleApproxBoxes n (subArc k i) ×ˢ circleApproxBoxes n (subArcSet k (idxL i k))

/-- Definitional formula for `subArcChordSet`. -/
theorem subArcChordSet_def (n k i : ℕ) :
    subArcChordSet n k i =
      circleApproxBoxes n (subArc k i) ×ˢ circleApproxBoxes n (subArcSet k (idxL i k)) := rfl

private theorem arcBoxes_quadrant_one_eq_biUnion {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    arcBoxes n 0 (π / 2) =
      (Finset.Icc 1 (3 * k)).biUnion (fun i ↦ circleApproxBoxes n (subArc k i)) := by
  have hn0 : 0 < n := by omega
  have h := biUnion_Icc_arcBoxes_subArcStep (k := k) (a := 1) (b := 3 * k) hn0 (by omega) (by omega)
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, three_mul_subArcStep hk] at h
  rw [← h]; refine Finset.biUnion_congr rfl fun i _ ↦ ?_
  rw [subArc_def, circleApproxBoxes_openCircleArc hn0]

private theorem subArcChordSet_subset_longChordsQuadrant {n k i : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hi : i ∈ Finset.Icc 1 (3 * k)) :
    subArcChordSet n k i ⊆ longChordsQuadrant n 1 := by
  have hn0 : 0 < n := by omega
  intro p hp; rw [subArcChordSet_def, Finset.mem_product] at hp
  rw [mem_longChordsQuadrant_iff, isLongPhysicalChord_def]
  have hp1_arc : p.1 ∈ arcBoxes n 0 (π / 2) := by
    rw [arcBoxes_quadrant_one_eq_biUnion hn hk, Finset.mem_biUnion]; exact ⟨i, hi, hp.1⟩
  have hp1_sub := (mem_circleApproxBoxes_iff hn0 (subArc_subset_unitCircle k i)).mp hp.1
  have hp2_inter : p.2 ∈ boxApprox n (antipodalInter (subArc k i)) := by
    have hp2' := hp.2; rw [← circleApproxBoxes_antipodalInter_subArc hn0 hk hi] at hp2'
    exact (mem_circleApproxBoxes_iff hn0 (antipodalInter_subset_unitCircle
      ((mem_boxApprox_iff.mp hp1_sub).2.mono inter_subset_right))).mp hp2'
  obtain ⟨_, a, haB, haArc⟩ := mem_boxApprox_iff.mp hp1_sub
  obtain ⟨_, b, hbB, hbInter⟩ := mem_boxApprox_iff.mp hp2_inter
  refine ⟨⟨arcBoxes_subset_circleBoxes n 0 (π / 2) hp1_arc,
      (mem_circleBoxes_iff hn0).mpr (boxApprox_mono
        (antipodalInter_subset_unitCircle ⟨a, haArc⟩) hp2_inter),
      a, haB, b, hbB, dist_gt_sqrt_three_of_mem_antipodalInter haArc hbInter⟩, ?_⟩
  simpa using hp1_arc

private theorem card_Icc_floor_ceil_le_seven (x : ℝ) :
    (Finset.Icc ⌊x - 3⌋ ⌈x + 2⌉).card ≤ 7 := by
  rw [Int.card_Icc]
  have h1 : (x - 3) - 1 < (⌊x - 3⌋ : ℝ) := by linarith [Int.lt_floor_add_one (x - 3)]
  have h2 : (⌈x + 2⌉ : ℝ) < (x + 2) + 1 := Int.ceil_lt_add_one (x + 2)
  have hlt : ((⌈x + 2⌉ + 1 - ⌊x - 3⌋ : ℤ) : ℝ) < ((8 : ℤ) : ℝ) := by
    rw [Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_ofNat]; linarith
  have := Int.cast_lt.mp hlt; omega

private theorem abs_coord_sub_le_dist (p q : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    |p k - q k| ≤ dist p q := by
  have hsq : |p k - q k| ^ 2 ≤ dist p q ^ 2 := by
    rw [sq_abs, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases k <;> simp only [PiLp.sub_apply, Fin.zero_eta, Fin.mk_one] <;>
      nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
  nlinarith [abs_nonneg (p k - q k), dist_nonneg (x := p) (y := q)]

private theorem card_finset_gridBoxes_near_point_le {n : ℕ} (hn : 0 < n)
    (c : EuclideanSpace ℝ (Fin 2)) {S : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hS : ∀ B ∈ S, B ∈ gridBoxes n ∧ ∃ p ∈ interior B, dist c p ≤ √2 / n) :
    S.card ≤ 49 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt2_lt : √2 < 2 := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < 2 ^ 2)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h
  set I₀ := Finset.Icc ⌊(n : ℝ) * c 0 - 3⌋ ⌈(n : ℝ) * c 0 + 2⌉
  set J₀ := Finset.Icc ⌊(n : ℝ) * c 1 - 3⌋ ⌈(n : ℝ) * c 1 + 2⌉
  have hsub : S ⊆ (I₀ ×ˢ J₀).image (fun p : ℤ × ℤ ↦ gridBox n p.1 p.2) := by
    intro B hB
    obtain ⟨hBg, p, hpB, hdist⟩ := hS B hB
    obtain ⟨a, b, rfl⟩ := mem_gridBoxes_iff.mp hBg
    rw [mem_interior_gridBox_iff hn] at hpB
    have hcoord (k : Fin 2) : |(n : ℝ) * p k - (n : ℝ) * c k| ≤ 2 := by
      rw [← mul_sub, abs_mul, abs_of_pos hnR]
      have hdist' : dist p c ≤ √2 / n := by rwa [dist_comm]
      have h2 := mul_le_mul_of_nonneg_left ((abs_coord_sub_le_dist p c k).trans hdist') hnR.le
      rw [mul_div_cancel₀ _ hnR.ne'] at h2; linarith
    obtain ⟨hx1, hx2⟩ := abs_sub_le_iff.mp (hcoord 0)
    obtain ⟨hy1, hy2⟩ := abs_sub_le_iff.mp (hcoord 1)
    have ha1 := (div_lt_iff₀ hnR).mp hpB.1; have ha2 := (lt_div_iff₀ hnR).mp hpB.2.1
    have hb1 := (div_lt_iff₀ hnR).mp hpB.2.2.1; have hb2 := (lt_div_iff₀ hnR).mp hpB.2.2.2
    have mem_box {z : ℤ} {u : ℝ} (h1 : u - 3 < z) (h2 : (z : ℝ) < u + 2) :
        z ∈ Finset.Icc ⌊u - 3⌋ ⌈u + 2⌉ := Finset.mem_Icc.mpr
      ⟨(Int.cast_lt.mp (lt_of_le_of_lt (Int.floor_le _) h1)).le,
       (Int.cast_lt.mp (lt_of_lt_of_le h2 (Int.le_ceil _))).le⟩
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
      ⟨mem_box (by linarith) (by linarith), mem_box (by linarith) (by linarith)⟩, rfl⟩
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans
    ((Finset.card_product I₀ J₀).le.trans ((Nat.mul_le_mul (card_Icc_floor_ceil_le_seven _)
      (card_Icc_floor_ceil_le_seven _)).trans (by norm_num)))

/-- Adjacent arc-box approximations of total angular span $\le \pi$ share at most $49$ grid boxes.
-/
theorem card_arcBoxes_adj_inter_le {n : ℕ} (hn : 0 < n) {α β γ : ℝ}
    (hspan : γ - α ≤ π) :
    (arcBoxes n α β ∩ arcBoxes n β γ).card ≤ 49 := by
  refine card_finset_gridBoxes_near_point_le hn (circlePoint β) ?_
  intro B hB
  rw [Finset.mem_inter, mem_arcBoxes_iff hn, mem_arcBoxes_iff hn,
    mem_boxApprox_iff, mem_boxApprox_iff] at hB
  obtain ⟨⟨hBg, p, hpB, hpArc⟩, ⟨_, q, hqB, hqArc⟩⟩ := hB
  obtain ⟨a, b, rfl⟩ := mem_gridBoxes_iff.mp hBg
  rw [openCircleArc_def] at hpArc hqArc
  obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := hpArc
  obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hqArc
  refine ⟨mem_gridBoxes_iff.mpr ⟨a, b, rfl⟩, circlePoint s, hpB, ?_⟩
  have h1 : dist (circlePoint β) (circlePoint s) ≤ dist (circlePoint t) (circlePoint s) := by
    rw [dist_circlePoint_eq, dist_circlePoint_eq,
      abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (div_pos (sub_pos.mpr hs2) zero_lt_two)
        (by linarith [Real.pi_pos])),
      abs_of_pos (Real.sin_pos_of_pos_of_lt_pi
        (div_pos (sub_pos.mpr (hs2.trans ht1)) zero_lt_two) (by linarith [Real.pi_pos]))]
    exact mul_le_mul_of_nonneg_left
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
        (by linarith)) zero_le_two
  exact h1.trans
    (dist_le_sqrt_two_div_of_mem_gridBox hn (interior_subset hqB) (interior_subset hpB))

/-- Box-approximation identity $C_{[a,b]_{\mathbb{Z}}}(n) = C_{(a-1)\gamma, b\gamma}(n)$ for
$1 \le a$ and $a - 1 \le b$. -/
theorem circleApproxBoxes_subArcSet_Icc {n k a b : ℕ} (hn : 0 < n) (ha : 1 ≤ a)
    (hab : a - 1 ≤ b) :
    circleApproxBoxes n (subArcSet k (Finset.Icc a b)) =
      arcBoxes n (((a - 1 : ℕ) : ℝ) * subArcStep k) ((b : ℝ) * subArcStep k) := by
  apply Finset.coe_inj.mp
  rw [coe_circleApproxBoxes hn (subArcSet_subset_unitCircle k _),
    boxApprox_subArcSet_eq_arcBoxes_Icc hn k ha hab, coe_arcBoxes hn]

private theorem subArc_inter_empty_of_add_two_le {n k i i' : ℕ}
    (hbasic : BasicStepAssumption n k) (hi1 : 1 ≤ i) (hgap : i + 2 ≤ i') (hi'3 : i' ≤ 3 * k) :
    circleApproxBoxes n (subArc k i) ∩ circleApproxBoxes n (subArc k i') = ∅ := by
  have hn6 : 6 < n := hbasic.1; have hk1 : 1 ≤ k := hbasic.2.1; have h6k : 6 * k < n := hbasic.2.2
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hγ_pos : 0 < subArcStep k := subArcStep_pos hk1
  rw [Finset.eq_empty_iff_forall_notMem]; intro B hB
  rw [Finset.mem_inter, mem_circleApproxBoxes_iff hn0 (subArc_subset_unitCircle k i),
    mem_circleApproxBoxes_iff hn0 (subArc_subset_unitCircle k i'),
    mem_boxApprox_iff, mem_boxApprox_iff] at hB
  obtain ⟨⟨hBg, p, hpB, hpArc⟩, ⟨_, q, hqB, hqArc⟩⟩ := hB
  obtain ⟨a, b, rfl⟩ := mem_gridBoxes_iff.mp hBg
  rw [subArc_def, openCircleArc_def] at hpArc hqArc
  obtain ⟨s, ⟨_, hs2⟩, rfl⟩ := hpArc; obtain ⟨t, ⟨ht1, _⟩, rfl⟩ := hqArc
  have hts_ge : subArcStep k ≤ t - s := by
    have hcast : ((i + 1 : ℕ) : ℝ) * subArcStep k ≤ ((i' - 1 : ℕ) : ℝ) * subArcStep k :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hγ_pos.le
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hcast
    linarith
  have hts_le : t - s ≤ π / 2 := by
    have ht_le := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi'3) hγ_pos.le
    rw [three_mul_subArcStep hk1] at ht_le
    have : 0 ≤ ((i - 1 : ℕ) : ℝ) * subArcStep k := by positivity
    linarith
  have hsin_ge : 1 / (n : ℝ) ≤ Real.sin ((t - s) / 2) := by
    have hstep_gt : π / (2 * (n : ℝ)) ≤ (t - s) / 2 := by
      have h6kn : 6 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 6 * k ≤ n)
      rw [subArcStep_def] at hts_ge
      have h1 := div_le_div_of_nonneg_left Real.pi_pos.le
        (by positivity : (0 : ℝ) < 2 * (6 * (k : ℝ)))
        (by linarith : 2 * (6 * (k : ℝ)) ≤ 2 * (n : ℝ))
      linarith [show π / (2 * (6 * (k : ℝ))) = (π / (6 * (k : ℝ))) / 2 by ring]
    have hmul := Real.mul_le_sin (by linarith : 0 ≤ (t - s) / 2) (by linarith)
    calc 1 / (n : ℝ) = 2 / π * (π / (2 * (n : ℝ))) := by field_simp [Real.pi_ne_zero, hnR.ne']
      _ ≤ 2 / π * ((t - s) / 2) := mul_le_mul_of_nonneg_left hstep_gt (by positivity)
      _ ≤ Real.sin ((t - s) / 2) := hmul
  have hdist_gt : √2 / n < dist (circlePoint s) (circlePoint t) := by
    rw [dist_circlePoint_eq, show (s - t) / 2 = -((t - s) / 2) by ring, Real.sin_neg, abs_neg,
      abs_of_pos (lt_of_lt_of_le (div_pos zero_lt_one hnR) hsin_ge)]
    have hsqrt2_lt : √2 < 2 := by
      have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < 2 ^ 2)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h
    have hdiv_lt : √2 / (n : ℝ) < 2 / (n : ℝ) := div_lt_div_of_pos_right hsqrt2_lt hnR
    linarith [show 2 / (n : ℝ) = 2 * (1 / (n : ℝ)) by ring]
  have hdist_le :=
    dist_le_sqrt_two_div_of_mem_gridBox hn0 (interior_subset hpB) (interior_subset hqB)
  linarith

private theorem card_circleApproxBoxes_subArc_adj_inter_le {n k i : ℕ}
    (hbasic : BasicStepAssumption n k) (hi1 : 1 ≤ i) :
    (circleApproxBoxes n (subArc k i) ∩ circleApproxBoxes n (subArc k (i + 1))).card ≤ 49 := by
  have hn6 : 6 < n := hbasic.1; have hk1 : 1 ≤ k := hbasic.2.1
  have hn0 : 0 < n := by omega
  rw [subArc_def, subArc_def, circleApproxBoxes_openCircleArc hn0,
    circleApproxBoxes_openCircleArc hn0, Nat.add_sub_cancel]
  refine card_arcBoxes_adj_inter_le hn0 ?_
  rw [show ((i + 1 : ℕ) : ℝ) * subArcStep k - ((i - 1 : ℕ) : ℝ) * subArcStep k =
    2 * subArcStep k by rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hi1, Nat.cast_one]; ring,
    subArcStep_def]
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hdiv : π / (6 * (k : ℝ)) ≤ π / 6 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  linarith [Real.pi_pos]

/-- Upper bound $|C_i(n)| \le 2(n / k) + 12$ on the number of grid boxes meeting subarc $C_i$. -/
theorem card_circleApproxBoxes_subArc_le {n k i : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ((circleApproxBoxes n (subArc k i)).card : ℝ) ≤ 2 * ((n : ℝ) / (k : ℝ)) + 12 := by
  have hn0 : 0 < n := by omega
  rw [subArc_def, circleApproxBoxes_openCircleArc hn0]
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · rw [arcBoxes_empty_of_ge n (by simp), Finset.card_empty, Nat.cast_zero]; positivity
  · have hspan : (i : ℝ) * subArcStep k - ((i - 1 : ℕ) : ℝ) * subArcStep k = subArcStep k := by
      rw [Nat.cast_sub hi1, Nat.cast_one]; ring
    have hspan2pi : subArcStep k ≤ 2 * π := by
      rw [subArcStep_def]; have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
    have hcard := card_arcBoxes_le_of_sub_le
      (α := ((i - 1 : ℕ) : ℝ) * subArcStep k) (β := (i : ℝ) * subArcStep k) hn
      (by linarith [subArcStep_nonneg k]) (by linarith)
    rw [hspan] at hcard
    have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h1 : π / (6 * (k : ℝ)) ≤ 1 / (k : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hkR]; nlinarith [Real.pi_le_four]
    have h2 : 2 * (π / (6 * (k : ℝ))) * (n : ℝ) ≤ 2 * (1 / (k : ℝ)) * (n : ℝ) := by gcongr
    have hγn : 2 * subArcStep k * (n : ℝ) ≤ 2 * ((n : ℝ) / (k : ℝ)) := by
      rw [subArcStep_def]
      linarith [show 2 * (1 / (k : ℝ)) * (n : ℝ) = 2 * ((n : ℝ) / (k : ℝ)) by ring]
    linarith

private theorem sum_subArcChordSet_le_card_longChordsQuadrant_add {n k : ℕ}
    (hbasic : BasicStepAssumption n k) :
    (∑ i ∈ Finset.Icc 1 (3 * k),
      ((circleApproxBoxes n (subArc k i)).card : ℝ) *
        ((circleApproxBoxes n (subArcSet k (idxL i k))).card : ℝ)) ≤
      ((longChordsQuadrant n 1).card : ℝ) + 1176 * (k : ℝ) * (n : ℝ) := by
  have hn6 : 6 < n := hbasic.1; have hk1 : 1 ≤ k := hbasic.2.1
  have hn1 : 1 ≤ n := by omega
  have hbi_sub : (Finset.Icc 1 (3 * k)).biUnion (subArcChordSet n k) ⊆ longChordsQuadrant n 1 :=
    Finset.biUnion_subset.mpr fun i hi ↦ subArcChordSet_subset_longChordsQuadrant hn1 hk1 hi
  have hstep_ind : ∀ m : ℕ, m ≤ 3 * k →
      ∑ i ∈ Finset.Icc 1 m, (subArcChordSet n k i).card ≤
        ((Finset.Icc 1 m).biUnion (subArcChordSet n k)).card + m * (49 * (8 * n)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.biUnion_insert]
      have hunion := Finset.card_union_add_card_inter
        (subArcChordSet n k (m + 1)) ((Finset.Icc 1 m).biUnion (subArcChordSet n k))
      have hinter_sub : subArcChordSet n k (m + 1) ∩
          (Finset.Icc 1 m).biUnion (subArcChordSet n k) ⊆
          if m = 0 then ∅ else subArcChordSet n k m ∩ subArcChordSet n k (m + 1) := by
        intro p hp; rw [Finset.mem_inter, Finset.mem_biUnion] at hp
        obtain ⟨hp_next, i, hi, hp_i⟩ := hp; rw [Finset.mem_Icc] at hi
        rw [ite_eq_right_iff.mpr fun hm0 ↦ absurd hm0 (by omega)]
        by_cases him : i = m
        · subst him; exact Finset.mem_inter.mpr ⟨hp_i, hp_next⟩
        · have h0 := subArc_inter_empty_of_add_two_le hbasic hi.1 (by omega) hm
          rw [subArcChordSet_def, Finset.mem_product] at hp_i hp_next
          exact absurd (Finset.mem_inter.mpr ⟨hp_i.1, hp_next.1⟩) (h0 ▸ Finset.notMem_empty _)
      have hinter_le : (subArcChordSet n k (m + 1) ∩
          (Finset.Icc 1 m).biUnion (subArcChordSet n k)).card ≤ 49 * (8 * n) := by
        refine (Finset.card_le_card hinter_sub).trans ?_
        split_ifs with hm0
        · simp
        · have hinter_eq : subArcChordSet n k m ∩ subArcChordSet n k (m + 1) =
              (circleApproxBoxes n (subArc k m) ∩ circleApproxBoxes n (subArc k (m + 1))) ×ˢ
              (circleApproxBoxes n (subArcSet k (idxL m k)) ∩
                circleApproxBoxes n (subArcSet k (idxL (m + 1) k))) := by
            ext p; simp [subArcChordSet_def, Finset.mem_inter, Finset.mem_product]; tauto
          rw [hinter_eq, Finset.card_product]
          have hsub : circleApproxBoxes n (subArcSet k (idxL m k)) ∩
              circleApproxBoxes n (subArcSet k (idxL (m + 1) k)) ⊆ circleBoxes n := by
            classical
            intro B hB
            have hB1 := (Finset.mem_inter.mp hB).1
            simp only [circleApproxBoxes_def, Finset.mem_filter] at hB1; exact hB1.1
          exact Nat.mul_le_mul (card_circleApproxBoxes_subArc_adj_inter_le hbasic (by omega))
            ((Finset.card_le_card hsub).trans (card_circleBoxes_lt_eight_mul hn1).le)
      have ih' := ih (by omega)
      have hmul_succ : (m + 1) * (49 * (8 * n)) = m * (49 * (8 * n)) + 49 * (8 * n) := by ring
      omega
  have hreal_tot : ((∑ i ∈ Finset.Icc 1 (3 * k), (subArcChordSet n k i).card : ℕ) : ℝ) ≤
      (((longChordsQuadrant n 1).card + (3 * k) * (49 * (8 * n)) : ℕ) : ℝ) := by
    exact_mod_cast (hstep_ind (3 * k) le_rfl).trans
      (Nat.add_le_add_right (Finset.card_le_card hbi_sub) _)
  rw [Nat.cast_sum] at hreal_tot
  simp only [subArcChordSet_def, Finset.card_product, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat] at hreal_tot
  linarith

private theorem card_longChordsQuadrant_le_sum_add {n k : ℕ}
    (hbasic : BasicStepAssumption n k) :
    ((longChordsQuadrant n 1).card : ℝ) ≤
      (∑ i ∈ Finset.Icc 1 (3 * k),
        ((circleApproxBoxes n (subArc k i)).card : ℝ) *
          ((circleApproxBoxes n (subArcSet k (idxL i k))).card : ℝ)) +
        5160 * ((n : ℝ) ^ 2 / (k : ℝ)) := by
  have hn6 : 6 < n := hbasic.1; have hk1 : 1 ≤ k := hbasic.2.1; have h6k : 6 * k < n := hbasic.2.2
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  set d : ℝ := √3 - 2 * √2 / (n : ℝ)
  set U : ℕ → Finset (Set (EuclideanSpace ℝ (Fin 2)) × Set (EuclideanSpace ℝ (Fin 2))) :=
    fun i ↦ circleApproxBoxes n (subArc k i) ×ˢ
      circleApproxBoxes n (antipodalUnionDist d (subArc k i))
  have hcov : longChordsQuadrant n 1 ⊆ (Finset.Icc 1 (3 * k)).biUnion U := by
    intro p hp; rw [mem_longChordsQuadrant_iff, isLongPhysicalChord_def] at hp
    obtain ⟨⟨_, hp2, a₀, ha₀, b₀, hb₀, hdist₀⟩, hp1_arc⟩ := hp
    have hp1_arc' : p.1 ∈ arcBoxes n 0 (π / 2) := by simpa using hp1_arc
    rw [arcBoxes_quadrant_one_eq_biUnion hn1 hk1, Finset.mem_biUnion] at hp1_arc'
    obtain ⟨i, hi, hp1_i⟩ := hp1_arc'; rw [Finset.mem_biUnion]
    refine ⟨i, hi, Finset.mem_product.mpr ⟨hp1_i, ?_⟩⟩
    have hp1_sub := (mem_circleApproxBoxes_iff hn0 (subArc_subset_unitCircle k i)).mp hp1_i
    have hp2_sub := (mem_circleBoxes_iff hn0).mp hp2
    obtain ⟨_, a, haB, haArc⟩ := mem_boxApprox_iff.mp hp1_sub
    obtain ⟨_, b, hbB, hbC⟩ := mem_boxApprox_iff.mp hp2_sub
    obtain ⟨i₁, j₁, hB1⟩ := mem_gridBoxes_iff.mp (mem_boxApprox_iff.mp hp1_sub).1
    obtain ⟨i₂, j₂, hB2⟩ := mem_gridBoxes_iff.mp (mem_boxApprox_iff.mp hp2_sub).1
    have da : dist a₀ a ≤ √2 / n := by
      rw [hB1] at ha₀ haB
      exact dist_le_sqrt_two_div_of_mem_gridBox hn0 (interior_subset ha₀) (interior_subset haB)
    have db : dist b b₀ ≤ √2 / n := by
      rw [hB2] at hbB hb₀
      exact dist_le_sqrt_two_div_of_mem_gridBox hn0 (interior_subset hbB) (interior_subset hb₀)
    have htri : dist a₀ b₀ ≤ dist a b + 2 * √2 / n := by
      have h1 := (dist_triangle a₀ b b₀).trans (add_le_add_left (dist_triangle a₀ a b) _)
      linarith [show √2 / (n : ℝ) + dist a b + √2 / (n : ℝ) = dist a b + 2 * √2 / (n : ℝ) by ring]
    rw [mem_circleApproxBoxes_iff hn0 (antipodalUnionDist_subset_unitCircle d _),
      mem_boxApprox_iff]
    exact ⟨mem_gridBoxes_iff.mpr ⟨i₂, j₂, hB2⟩, b, hbB,
      mem_antipodalUnionDist_of_dist_gt haArc hbC (by dsimp [d]; linarith)⟩
  have hcard_le : ((longChordsQuadrant n 1).card : ℝ) ≤
      ∑ i ∈ Finset.Icc 1 (3 * k), ((U i).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hterm_le : ∀ i ∈ Finset.Icc 1 (3 * k),
      ((U i).card : ℝ) ≤
        ((circleApproxBoxes n (subArc k i)).card : ℝ) *
          ((circleApproxBoxes n (subArcSet k (idxL i k))).card : ℝ) +
        1720 * ((n : ℝ) / (k : ℝ)) ^ 2 := by
    intro i hi; dsimp [U]; rw [Finset.card_product, Nat.cast_mul]
    set X := circleApproxBoxes n (antipodalUnionDist d (subArc k i)) \
      circleApproxBoxes n (antipodalUnion (subArc k i))
    have hsub_union : circleApproxBoxes n (antipodalUnionDist d (subArc k i)) ⊆
        X ∪ (circleApproxBoxes n (subArcSet k (idxL i k)) ∪
          (circleApproxBoxes n (subArc k (4 * k + i)) ∪
           circleApproxBoxes n (subArc k (8 * k + i)))) := by
      intro B hB
      by_cases hBu : B ∈ circleApproxBoxes n (antipodalUnion (subArc k i))
      · refine Finset.mem_union.mpr (Or.inr ?_)
        rw [circleApproxBoxes_antipodalUnion_subArc hn0 hk1 hi] at hBu
        have hBu' := (mem_circleApproxBoxes_iff hn0 (subArcSet_subset_unitCircle k _)).mp hBu
        rw [boxApprox_subArcSet, mem_iUnion] at hBu'; obtain ⟨m, hBm⟩ := hBu'
        rw [mem_iUnion] at hBm; obtain ⟨hmL', hBm⟩ := hBm
        have hm_split : m ∈ idxL i k ∨ m = 4 * k + i ∨ m = 8 * k + i := by
          by_cases hmL : m ∈ idxL i k
          · exact Or.inl hmL
          · right; have hdiff := Finset.mem_sdiff.mpr ⟨hmL', hmL⟩
            rwa [idxL'_sdiff_idxL hk1 i, Finset.mem_insert, Finset.mem_singleton] at hdiff
        rcases hm_split with hmL | rfl | rfl
        · refine Finset.mem_union.mpr (Or.inl ?_)
          rw [mem_circleApproxBoxes_iff hn0 (subArcSet_subset_unitCircle k _),
            boxApprox_subArcSet, mem_iUnion]
          exact ⟨m, mem_iUnion.mpr ⟨hmL, hBm⟩⟩
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl
            ((mem_circleApproxBoxes_iff hn0 (subArc_subset_unitCircle k _)).mpr hBm))))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr
            ((mem_circleApproxBoxes_iff hn0 (subArc_subset_unitCircle k _)).mpr hBm))))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hB, hBu⟩))
    have h1R : ((circleApproxBoxes n (antipodalUnionDist d (subArc k i))).card : ℝ) ≤
        (X.card : ℝ) + (((circleApproxBoxes n (subArcSet k (idxL i k))).card : ℝ) +
          (((circleApproxBoxes n (subArc k (4 * k + i))).card : ℝ) +
           ((circleApproxBoxes n (subArc k (8 * k + i))).card : ℝ))) := by
      exact_mod_cast (Finset.card_le_card hsub_union).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _))
    have hX : (X.card : ℝ) ≤ 1682 := by
      exact_mod_cast card_circleApproxBoxes_antipodalUnionDist_sdiff_le hn6 hk1 hi
    have hb1 := card_circleApproxBoxes_subArc_le (i := 4 * k + i) hn1 hk1
    have hb2 := card_circleApproxBoxes_subArc_le (i := 8 * k + i) hn1 hk1
    have hleft_bd := card_circleApproxBoxes_subArc_le (i := i) hn1 hk1
    have hleft_nn : (0 : ℝ) ≤ (circleApproxBoxes n (subArc k i)).card := Nat.cast_nonneg _
    have hnk_ge : (6 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hkR]; have : 6 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 6 * k ≤ n)
      linarith
    have hnk_sq : (1 : ℝ) ≤ ((n : ℝ) / (k : ℝ)) ^ 2 := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left (by linarith :
      ((circleApproxBoxes n (antipodalUnionDist d (subArc k i))).card : ℝ) ≤
        ((circleApproxBoxes n (subArcSet k (idxL i k))).card : ℝ) +
          (4 * ((n : ℝ) / (k : ℝ)) + 1706)) hleft_nn
    have h2 : ((circleApproxBoxes n (subArc k i)).card : ℝ) *
        (4 * ((n : ℝ) / (k : ℝ)) + 1706) ≤
        (2 * ((n : ℝ) / (k : ℝ)) + 12) * (4 * ((n : ℝ) / (k : ℝ)) + 1706) := by gcongr
    rw [mul_add] at h1; nlinarith
  have hsum_bound : ∑ i ∈ Finset.Icc 1 (3 * k), ((U i).card : ℝ) ≤
      (∑ i ∈ Finset.Icc 1 (3 * k),
        ((circleApproxBoxes n (subArc k i)).card : ℝ) *
          ((circleApproxBoxes n (subArcSet k (idxL i k))).card : ℝ)) +
      5160 * ((n : ℝ) ^ 2 / (k : ℝ)) := by
    refine (Finset.sum_le_sum hterm_le).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      show 3 * k + 1 - 1 = 3 * k by omega, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    congr 1; field_simp [hkR.ne']; ring
  linarith

/-- Step 1 approximation (`\eqref{intervals}`): there exist constants $C_1, C_2 > 0$ such that
for all $n, k \in \mathbb{N}$ satisfying `BasicStepAssumption n k`,
$\big||\mathrm{Ch}_{1\mathrm{q}}(n)| - \sum_{i=1}^{3k} |C_i(n)| |C_{L(i,k)}(n)|\big| \le
C_1 k n + C_2 n^2 / k$. -/
theorem exists_abs_card_longChordsQuadrant_sub_le :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n k : ℕ, BasicStepAssumption n k →
      |((longChordsQuadrant n 1).card : ℝ) -
        ∑ i ∈ Finset.Icc 1 (3 * k),
          ((circleApproxBoxes n (subArc k i)).card : ℝ) *
            ((circleApproxBoxes n (subArcSet k (idxL i k))).card : ℝ)| ≤
        C₁ * (k : ℝ) * (n : ℝ) + C₂ * ((n : ℝ) ^ 2 / (k : ℝ)) := by
  refine ⟨1176, 5160, by norm_num, by norm_num, fun n k hbasic ↦ ?_⟩
  have hn6 : 6 < n := hbasic.1; have hk1 : 1 ≤ k := hbasic.2.1
  have hnR : (0 : ℝ) < n := by positivity
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hlo := sum_subArcChordSet_le_card_longChordsQuadrant_add hbasic
  have hhi := card_longChordsQuadrant_le_sum_add hbasic
  rw [abs_le]
  refine ⟨by linarith [show 0 ≤ 5160 * ((n : ℝ) ^ 2 / (k : ℝ)) by positivity],
    by linarith [show 0 ≤ 1176 * (k : ℝ) * (n : ℝ) by positivity]⟩


end Papers.arxiv_2211_06749
