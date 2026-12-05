module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis, "Piercing families of
   convex sets in the plane that avoid a certain subfamily with lines", arXiv:2204.10490v1,
   https://arxiv.org/abs/2204.10490v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.KyFanEquilibrium
public import Papers.arxiv_2204_10490.CircleGeometry
public import Papers.arxiv_2204_10490.Defs

import Mathlib.Topology.Compactness.Compact

/-!
# KKM Chord Configurations and Open-Disk Regions

This module formalizes the simplex-parameterized unit-circle chords $\ell_j(x)$, the open regions
$R^i_x$ inside the open unit disk, openness of the KKM cover sets $A_i$, the quadrant containment
lemma (`extra_region`), the chord-avoiding covering lemma (`covers`), and the $C(k)$ separation
assembly from Section 3 of Daniel McGinnis, "Piercing families of convex sets in the plane that
avoid a certain subfamily with lines" (`arXiv:2204.10490v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_10490.cumSum`, `Papers.arxiv_2204_10490.pt`,
  `Papers.arxiv_2204_10490.chord`: cumulative simplex angles, boundary points $f_i(x)$ on the
  unit circle, and chords $\ell_j(x) = [f_j(x), f_{j+k-2}(x)]$.
- `Papers.arxiv_2204_10490.chordVal`, `Papers.arxiv_2204_10490.halfPos`,
  `Papers.arxiv_2204_10490.halfNeg`, `Papers.arxiv_2204_10490.region`,
  `Papers.arxiv_2204_10490.quadrantOne`: normalized signed chord functional, oriented open half
  disks, open regions $R^{I+1}_x$, and the first open quadrant $Q_1$.
- `Papers.arxiv_2204_10490.isOpen_region`,
  `Papers.arxiv_2204_10490.region_eq_empty_of_coord_eq_zero`,
  `Papers.arxiv_2204_10490.isOpen_setOf_exists_subset_region`: openness and boundary-face
  vanishing of the KKM cover sets.
- `Papers.arxiv_2204_10490.extra_region`: if every region $R^i_x$ is nonempty, some region
  $R^j_x$ ($1 \le j \le k - 3$) lies inside $Q_1$.
- `Papers.arxiv_2204_10490.covers`: any preconnected subset of the open unit disk missing all
  chords $\ell_j(x)$ lies inside some region $R^i_x$.
- `Papers.arxiv_2204_10490.isPiercedByLines_of_forall_inter_chord`,
  `Papers.arxiv_2204_10490.isCk_of_subset_regions`: chord-transversal bridge and assembly of a
  $C(k)$ configuration from nonempty sets in all $2(k - 2)$ regions.

## Source correspondence

- `main.tex:264-266`: `cumSum`, `pt`, `chord`, `chord_add_sub_two`.
- `main.tex:268`: `chordVal`, `halfPos`, `halfNeg`, `region`, `isOpen_region`,
  `region_subset_ball`, `region_of_ge_eq_inter_nondegenerate`.
- `main.tex:270-275`: `quadrantOne`, `extra_region`.
- `main.tex:277-290`: `covers`.
- `main.tex:292`: `region_eq_empty_of_coord_eq_zero`, `isOpen_setOf_subset_region`,
  `isOpen_setOf_exists_subset_region`, `isPiercedByLines_of_forall_inter_chord`.
- `main.tex:296-300`: `isCk_of_subset_regions`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_10490

open Metric Set
open scoped RealInnerProductSpace

/-! ### 1. Cumulative angles, unit-circle points, and chords -/

/-- Cumulative sum $\sum_{r < i} x_r$ of the first `i` coordinates of a vector
`x : Fin (2 * (k - 2)) → ℝ`. -/
def cumSum (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ) (i : ℕ) : ℝ :=
  ∑ r : Fin (2 * (k - 2)), if r.1 < i then x r else 0

/-- Definitional unfolding of `cumSum`. -/
lemma cumSum_def (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ) (i : ℕ) :
    cumSum k x i = ∑ r : Fin (2 * (k - 2)), if r.1 < i then x r else 0 := by
  rfl

/-- At index `0`, `cumSum` vanishes. -/
@[simp, grind =]
lemma cumSum_zero (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ) : cumSum k x 0 = 0 := by
  simp [cumSum]

/-- One-step recurrence for `cumSum` when `i < 2 * (k - 2)`. -/
lemma cumSum_succ {k : ℕ} (x : Fin (2 * (k - 2)) → ℝ) {i : ℕ} (hi : i < 2 * (k - 2)) :
    cumSum k x (i + 1) = cumSum k x i + x ⟨i, hi⟩ := by
  have hpt : ∀ r : Fin (2 * (k - 2)),
      (if r.1 < i + 1 then x r else 0) =
        (if r.1 < i then x r else 0) + (if r = ⟨i, hi⟩ then x r else 0) := fun r ↦ by
    rcases lt_trichotomy r.1 i with hlt | heq | hgt
    · have hlt' : r.1 < i + 1 := by omega
      have hne : r ≠ ⟨i, hi⟩ := fun h ↦ by
        have hv : r.1 = i := congrArg Fin.val h
        omega
      simp [hlt, hlt', hne]
    · have hr : r = ⟨i, hi⟩ := Fin.ext heq
      simp [hr]
    · have hnlt : ¬ r.1 < i := by omega
      have hnlt' : ¬ r.1 < i + 1 := by omega
      have hne : r ≠ ⟨i, hi⟩ := fun h ↦ by
        have hv : r.1 = i := congrArg Fin.val h
        omega
      simp [hnlt, hnlt', hne]
  rw [cumSum_def, cumSum_def]
  calc
    (∑ r : Fin (2 * (k - 2)), if r.1 < i + 1 then x r else 0) =
        ∑ r : Fin (2 * (k - 2)),
          ((if r.1 < i then x r else 0) + (if r = ⟨i, hi⟩ then x r else 0)) :=
      Finset.sum_congr rfl fun r _ ↦ hpt r
    _ = (∑ r : Fin (2 * (k - 2)), if r.1 < i then x r else 0) +
          ∑ r : Fin (2 * (k - 2)), if r = ⟨i, hi⟩ then x r else 0 :=
      Finset.sum_add_distrib
    _ = (∑ r : Fin (2 * (k - 2)), if r.1 < i then x r else 0) + x ⟨i, hi⟩ := by
      simp

/-- For `2 * (k - 2) ≤ i`, `cumSum k x i` equals the total coordinate sum `∑ r, x r`. -/
lemma cumSum_eq_sum_of_ge {k : ℕ} (x : Fin (2 * (k - 2)) → ℝ) {i : ℕ}
    (hi : 2 * (k - 2) ≤ i) : cumSum k x i = ∑ r, x r := by
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_lt_of_le r.isLt hi) h

/-- On `kkmSimplex (Fin (2 * (k - 2)))`, `cumSum k x (2 * (k - 2)) = 1`. -/
lemma cumSum_two_mul_eq_one {k : ℕ} {x : Fin (2 * (k - 2)) → ℝ}
    (hx : x ∈ kkmSimplex (Fin (2 * (k - 2)))) :
    cumSum k x (2 * (k - 2)) = 1 := by
  rw [cumSum_eq_sum_of_ge x le_rfl, (mem_kkmSimplex_iff.mp hx).2]

/-- On `kkmSimplex (Fin (2 * (k - 2)))`, `cumSum k x` is monotone in the index `i`. -/
lemma cumSum_mono {k : ℕ} {x : Fin (2 * (k - 2)) → ℝ}
    (hx : x ∈ kkmSimplex (Fin (2 * (k - 2)))) : Monotone (cumSum k x) := by
  have hnn := (mem_kkmSimplex_iff.mp hx).1
  intro i j hij
  refine Finset.sum_le_sum fun r _ ↦ ?_
  by_cases hri : r.1 < i
  · have hrj : r.1 < j := lt_of_lt_of_le hri hij
    simp [hri, hrj]
  · by_cases hrj : r.1 < j
    · simp [hri, hrj, hnn r]
    · simp [hri, hrj]

/-- On `kkmSimplex (Fin (2 * (k - 2)))`, all cumulative sums are nonnegative. -/
lemma cumSum_nonneg {k : ℕ} {x : Fin (2 * (k - 2)) → ℝ}
    (hx : x ∈ kkmSimplex (Fin (2 * (k - 2)))) (i : ℕ) : 0 ≤ cumSum k x i := by
  simpa using cumSum_mono hx (Nat.zero_le i)

/-- On `kkmSimplex (Fin (2 * (k - 2)))`, all cumulative sums are at most `1`. -/
lemma cumSum_le_one {k : ℕ} {x : Fin (2 * (k - 2)) → ℝ}
    (hx : x ∈ kkmSimplex (Fin (2 * (k - 2)))) (i : ℕ) : cumSum k x i ≤ 1 := by
  calc
    cumSum k x i ≤ cumSum k x (max i (2 * (k - 2))) := cumSum_mono hx (le_max_left _ _)
    _ = ∑ r, x r := cumSum_eq_sum_of_ge x (le_max_right _ _)
    _ = 1 := (mem_kkmSimplex_iff.mp hx).2

/-- If every coordinate of `x` is strictly positive, then `cumSum k x` is strictly increasing on
`{0, ..., 2 * (k - 2)}`. -/
lemma cumSum_lt_cumSum_of_pos {k : ℕ} {x : Fin (2 * (k - 2)) → ℝ}
    (hpos : ∀ r, 0 < x r) {i j : ℕ} (hij : i < j) (hj : j ≤ 2 * (k - 2)) :
    cumSum k x i < cumSum k x j := by
  have hi : i < 2 * (k - 2) := lt_of_lt_of_le hij hj
  have hmono : cumSum k x (i + 1) ≤ cumSum k x j := by
    refine Finset.sum_le_sum fun r _ ↦ ?_
    by_cases hr1 : r.1 < i + 1
    · have hr2 : r.1 < j := lt_of_lt_of_le hr1 hij
      simp [hr1, hr2]
    · by_cases hr2 : r.1 < j
      · simp [hr1, hr2, (hpos r).le]
      · simp [hr1, hr2]
  have hstep : cumSum k x i < cumSum k x (i + 1) := by
    rw [cumSum_succ x hi]
    linarith [hpos ⟨i, hi⟩]
  exact lt_of_lt_of_le hstep hmono

/-- Continuity of `x ↦ cumSum k x i` on `Fin (2 * (k - 2)) → ℝ`. -/
lemma continuous_cumSum (k : ℕ) (i : ℕ) :
    Continuous (fun x : Fin (2 * (k - 2)) → ℝ ↦ cumSum k x i) := by
  unfold cumSum
  refine continuous_finsetSum _ fun r _ ↦ ?_
  by_cases hr : r.1 < i
  · simpa [hr] using continuous_apply r
  · simpa [hr] using continuous_const

/-- The `i`-th boundary point $f_i(x) = (\cos(2\pi s_{i \bmod 2(k-2)}(x)),
\sin(2\pi s_{i \bmod 2(k-2)}(x)))$ on the unit circle, indexed modulo `2 * (k - 2)`. -/
noncomputable def pt (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ) (i : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  circlePt (cumSum k x (i % (2 * (k - 2))))

/-- Definitional unfolding of `pt`. -/
lemma pt_def (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ) (i : ℕ) :
    pt k x i = circlePt (cumSum k x (i % (2 * (k - 2)))) := by
  rfl

/-- Every point `pt k x i` lies on the unit sphere `Metric.sphere 0 1`. -/
lemma pt_mem_sphere (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ) (i : ℕ) :
    pt k x i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  circlePt_mem_sphere _

/-- Periodicity of `pt k x` modulo `2 * (k - 2)`. -/
@[simp, grind =]
lemma pt_add_period (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ) (i : ℕ) :
    pt k x (i + 2 * (k - 2)) = pt k x i := by
  simp [pt, Nat.add_mod_right]

/-- For `i < 2 * (k - 2)`, `pt k x i = circlePt (cumSum k x i)`. -/
lemma pt_eq_circlePt_of_lt {k : ℕ} (x : Fin (2 * (k - 2)) → ℝ) {i : ℕ}
    (hi : i < 2 * (k - 2)) : pt k x i = circlePt (cumSum k x i) := by
  rw [pt_def, Nat.mod_eq_of_lt hi]

/-- On `kkmSimplex (Fin (2 * (k - 2)))`, `pt k x i = circlePt (cumSum k x i)` holds for all
`0 ≤ i ≤ 2 * (k - 2)` (including the wrap-around endpoint `i = 2 * (k - 2)`). -/
lemma pt_eq_circlePt_of_le {k : ℕ} {x : Fin (2 * (k - 2)) → ℝ}
    (hx : x ∈ kkmSimplex (Fin (2 * (k - 2)))) {i : ℕ} (hi : i ≤ 2 * (k - 2)) :
    pt k x i = circlePt (cumSum k x i) := by
  rcases eq_or_lt_of_le hi with rfl | hlt
  · rw [pt_def, Nat.mod_self, cumSum_zero, cumSum_two_mul_eq_one hx]
    simpa using (circlePt_add_one 0).symm
  · exact pt_eq_circlePt_of_lt x hlt

/-- At index `0`, `pt k x 0 = circlePt 0`. -/
@[simp, grind =]
lemma pt_zero (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ) : pt k x 0 = circlePt 0 := by
  simp [pt]

/-- The `j`-th chord $\ell_j(x) = [f_j(x), f_{j + k - 2}(x)]$ of the unit disk. -/
noncomputable def chord (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ) (j : ℕ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ (pt k x j) (pt k x (j + (k - 2)))

/-- Definitional unfolding of `chord`. -/
lemma chord_def (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ) (j : ℕ) :
    chord k x j = segment ℝ (pt k x j) (pt k x (j + (k - 2))) := by
  rfl

/-- Half-period symmetry $\ell_{j + k - 2}(x) = \ell_j(x)$ of the chords. -/
@[simp, grind =]
lemma chord_add_sub_two (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ) (j : ℕ) :
    chord k x (j + (k - 2)) = chord k x j := by
  rw [chord_def, chord_def,
    show j + (k - 2) + (k - 2) = j + 2 * (k - 2) by omega,
    pt_add_period, segment_symm]

/-- Full-period symmetry $\ell_{j + 2(k - 2)}(x) = \ell_j(x)$ of the chords. -/
lemma chord_add_period (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ) (j : ℕ) :
    chord k x (j + 2 * (k - 2)) = chord k x j := by
  rw [show j + 2 * (k - 2) = j + (k - 2) + (k - 2) by omega, chord_add_sub_two, chord_add_sub_two]

/-- For `j < k - 2`, `chord k x j` is `segment ℝ (circlePt (cumSum k x j))
(circlePt (cumSum k x (j + (k - 2))))`. -/
lemma chord_eq_segment_circlePt {k : ℕ} (x : Fin (2 * (k - 2)) → ℝ) {j : ℕ} (hj : j < k - 2) :
    chord k x j =
      segment ℝ (circlePt (cumSum k x j)) (circlePt (cumSum k x (j + (k - 2)))) := by
  rw [chord_def, pt_eq_circlePt_of_lt x (by omega), pt_eq_circlePt_of_lt x (by omega)]

/-! ### 2. Normalized signed chord functional, open half-disks, and regions -/

/-- Normalized signed chord functional
$\cos(\pi(\beta - \alpha)) - \langle p, (\cos(\pi(\alpha + \beta)),
\sin(\pi(\alpha + \beta)))\rangle$ associated to the unit-circle arc from `α` to `β`. -/
noncomputable def chordVal (α β : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.cos (Real.pi * (β - α)) - ⟪p, circlePt ((α + β) / 2)⟫

/-- Definitional unfolding of `chordVal`. -/
lemma chordVal_def (α β : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    chordVal α β p = Real.cos (Real.pi * (β - α)) - ⟪p, circlePt ((α + β) / 2)⟫ := by
  rfl

/-- Exact trigonometric relation between `planarCross` and `chordVal`:
`planarCross (circlePt β - circlePt α) (p - circlePt α) = 2 * sin(π(β - α)) * chordVal α β p`. -/
theorem planarCross_eq_two_sin_mul_chordVal (α β : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.planarCross (circlePt β - circlePt α) (p - circlePt α) =
      2 * Real.sin (Real.pi * (β - α)) * chordVal α β p := by
  rw [EuclideanGeometry.planarCross_def, chordVal_def, inner_finTwo]
  simp only [PiLp.sub_apply, circlePt_zero_coord, circlePt_one_coord]
  have hmid : 2 * Real.pi * ((α + β) / 2) = Real.pi * (α + β) := by ring
  rw [hmid]
  have hα : 2 * Real.pi * α = Real.pi * (α + β) - Real.pi * (β - α) := by ring
  have hβ : 2 * Real.pi * β = Real.pi * (α + β) + Real.pi * (β - α) := by ring
  rw [hα, hβ, Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add]
  have htrig : Real.cos (Real.pi * (α + β)) ^ 2 + Real.sin (Real.pi * (α + β)) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  linear_combination 2 * Real.sin (Real.pi * (β - α)) * Real.cos (Real.pi * (β - α)) * htrig

/-- Joint continuity of `(α, β, p) ↦ chordVal α β p`. -/
lemma continuous_chordVal :
    Continuous (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦ chordVal q.1 q.2.1 q.2.2) := by
  have hcos : Continuous (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦
      Real.cos (Real.pi * (q.2.1 - q.1))) :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_snd.fst.sub continuous_fst))
  have hdir : Continuous (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦
      circlePt ((q.1 + q.2.1) / 2)) :=
    continuous_circlePt.comp ((continuous_fst.add continuous_snd.fst).div_const 2)
  exact hcos.sub (continuous_snd.snd.inner hdir)

/-- Affinity of `chordVal α β` under two-point affine combinations `r • p + s • q` (`r + s = 1`). -/
lemma chordVal_affineComb (α β : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) {r s : ℝ}
    (hrs : r + s = 1) :
    chordVal α β (r • p + s • q) = r * chordVal α β p + s * chordVal α β q := by
  have hr_eq : r = 1 - s := by linarith
  rw [hr_eq, chordVal_def, chordVal_def, chordVal_def, inner_add_left, real_inner_smul_left,
    real_inner_smul_left]
  ring

private lemma circlePt_add_half (t : ℝ) : circlePt (t + 1 / 2) = -circlePt t := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, circlePt_zero_coord, PiLp.neg_apply]
    rw [show 2 * Real.pi * (t + 1 / 2) = 2 * Real.pi * t + Real.pi by ring, Real.cos_add_pi]
  · simp only [Fin.mk_one, circlePt_one_coord, PiLp.neg_apply]
    rw [show 2 * Real.pi * (t + 1 / 2) = 2 * Real.pi * t + Real.pi by ring, Real.sin_add_pi]

/-- Passing to the complementary unit-circle arc `[β, α + 1]` negates `chordVal`. -/
lemma chordVal_compl (α β : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    chordVal β (α + 1) p = -chordVal α β p := by
  rw [chordVal_def, chordVal_def]
  have hcos : Real.cos (Real.pi * (α + 1 - β)) = -Real.cos (Real.pi * (β - α)) := by
    rw [show Real.pi * (α + 1 - β) = Real.pi - Real.pi * (β - α) by ring, Real.cos_pi_sub]
  have hpt : circlePt ((β + (α + 1)) / 2) = -circlePt ((α + β) / 2) := by
    rw [show (β + (α + 1)) / 2 = (α + β) / 2 + 1 / 2 by ring, circlePt_add_half]
  rw [hcos, hpt, inner_neg_right]
  ring

/-- Shifting both arc endpoints by `1` preserves `chordVal`. -/
@[simp, grind =]
lemma chordVal_add_one (α β : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    chordVal (α + 1) (β + 1) p = chordVal α β p := by
  have h1 := chordVal_compl β (α + 1) p
  have h2 := chordVal_compl α β p
  linarith

/-- For `0 < β - α < 1`, `chordVal α β p < 0` iff `p ∈ openRightHalf (circlePt α) (circlePt β)`. -/
lemma chordVal_lt_zero_iff_mem_openRightHalf {α β : ℝ} (h0 : 0 < β - α) (h1 : β - α < 1)
    {p : EuclideanSpace ℝ (Fin 2)} :
    chordVal α β p < 0 ↔ p ∈ openRightHalf (circlePt α) (circlePt β) := by
  rw [mem_openRightHalf_iff, planarCross_eq_two_sin_mul_chordVal]
  have hsin : 0 < 2 * Real.sin (Real.pi * (β - α)) := by
    have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos])
    positivity
  refine ⟨fun h ↦ mul_neg_of_pos_of_neg hsin h, fun h ↦ ?_⟩
  by_contra hge
  push Not at hge
  nlinarith [mul_nonneg hsin.le hge]

/-- For `0 < β - α < 1`, `0 < chordVal α β p` iff `p ∈ openLeftHalf (circlePt α) (circlePt β)`. -/
lemma chordVal_pos_iff_mem_openLeftHalf {α β : ℝ} (h0 : 0 < β - α) (h1 : β - α < 1)
    {p : EuclideanSpace ℝ (Fin 2)} :
    0 < chordVal α β p ↔ p ∈ openLeftHalf (circlePt α) (circlePt β) := by
  rw [mem_openLeftHalf_iff, planarCross_eq_two_sin_mul_chordVal]
  have hsin : 0 < 2 * Real.sin (Real.pi * (β - α)) := by
    have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos])
    positivity
  exact ⟨fun h ↦ mul_pos hsin h, fun h ↦ pos_of_mul_pos_right h hsin.le⟩

/-- For `0 < β - α < 1`, `chordVal α β p = 0` iff `p ∈ lineThrough (circlePt α) (circlePt β)`. -/
lemma chordVal_eq_zero_iff_mem_lineThrough {α β : ℝ} (h0 : 0 < β - α) (h1 : β - α < 1)
    {p : EuclideanSpace ℝ (Fin 2)} :
    chordVal α β p = 0 ↔ p ∈ lineThrough (circlePt α) (circlePt β) := by
  have hab : circlePt α ≠ circlePt β := fun h ↦ by
    have := (circlePt_eq_iff_of_sub_lt_one (by linarith) h1).mp h
    linarith
  rw [mem_lineThrough_iff_planarCross_eq_zero hab, planarCross_eq_two_sin_mul_chordVal]
  have hsin : 2 * Real.sin (Real.pi * (β - α)) ≠ 0 := by
    have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos])
    positivity
  exact ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ (mul_eq_zero.mp h).resolve_left hsin⟩

private lemma chordVal_self_pos_of_mem_ball (α : ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Metric.ball 0 1) : 0 < chordVal α α p := by
  rw [mem_ball_zero_iff] at hp
  rw [chordVal_def, sub_self, mul_zero, Real.cos_zero]
  have hle : ⟪p, circlePt ((α + α) / 2)⟫ ≤ ‖p‖ := by
    calc
      ⟪p, circlePt ((α + α) / 2)⟫ ≤ ‖p‖ * ‖circlePt ((α + α) / 2)‖ := real_inner_le_norm p _
      _ = ‖p‖ := by rw [norm_circlePt, mul_one]
  linarith

private lemma chordVal_add_one_neg_of_mem_ball (α : ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Metric.ball 0 1) : chordVal α (α + 1) p < 0 := by
  have h := chordVal_self_pos_of_mem_ball α hp
  have hc := chordVal_compl α α p
  linarith

/-- The open half-disk $\{p \in B(0, 1) \mid \mathrm{chordVal}(s_j(x), s_{j + k - 2}(x), p) < 0\}$
on the open-arc $(s_j(x), s_{j + k - 2}(x))$ side of $\ell_j(x)$. -/
noncomputable def halfPos (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ) (j : ℕ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ Metric.ball 0 1 | chordVal (cumSum k x j) (cumSum k x (j + (k - 2))) p < 0}

/-- Definitional unfolding of `halfPos`. -/
lemma halfPos_def (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ) (j : ℕ) :
    halfPos k x j =
      {p ∈ Metric.ball 0 1 | chordVal (cumSum k x j) (cumSum k x (j + (k - 2))) p < 0} := by
  rfl

/-- Membership characterization for `halfPos`. -/
@[simp, grind =]
lemma mem_halfPos_iff {k : ℕ} {x : Fin (2 * (k - 2)) → ℝ} {j : ℕ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ halfPos k x j ↔
      p ∈ Metric.ball 0 1 ∧ chordVal (cumSum k x j) (cumSum k x (j + (k - 2))) p < 0 := by
  rfl

/-- The open half-disk $\{p \in B(0, 1) \mid 0 < \mathrm{chordVal}(s_j(x), s_{j + k - 2}(x), p)\}$
on the complementary open-arc $(s_{j + k - 2}(x), s_j(x) + 1)$ side of $\ell_j(x)$. -/
noncomputable def halfNeg (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ) (j : ℕ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ Metric.ball 0 1 | 0 < chordVal (cumSum k x j) (cumSum k x (j + (k - 2))) p}

/-- Definitional unfolding of `halfNeg`. -/
lemma halfNeg_def (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ) (j : ℕ) :
    halfNeg k x j =
      {p ∈ Metric.ball 0 1 | 0 < chordVal (cumSum k x j) (cumSum k x (j + (k - 2))) p} := by
  rfl

/-- Membership characterization for `halfNeg`. -/
@[simp, grind =]
lemma mem_halfNeg_iff {k : ℕ} {x : Fin (2 * (k - 2)) → ℝ} {j : ℕ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ halfNeg k x j ↔
      p ∈ Metric.ball 0 1 ∧ 0 < chordVal (cumSum k x j) (cumSum k x (j + (k - 2))) p := by
  rfl

/-- `halfPos k x j` and `halfNeg k x j` are disjoint. -/
lemma disjoint_halfPos_halfNeg (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ) (j : ℕ) :
    Disjoint (halfPos k x j) (halfNeg k x j) :=
  Set.disjoint_left.mpr fun _ hp1 hp2 ↦ by linarith [hp1.2, hp2.2]

/-- `halfPos k x j` is convex. -/
lemma convex_halfPos (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ) (j : ℕ) :
    Convex ℝ (halfPos k x j) := by
  change Convex ℝ (Metric.ball 0 1 ∩ {p | chordVal (cumSum k x j) (cumSum k x (j + (k - 2))) p < 0})
  refine (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).inter ?_
  intro p hp q hq r s hr hs hrs
  change chordVal _ _ _ < 0 at hp hq ⊢
  rw [chordVal_affineComb _ _ p q hrs]
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · have hs1 : s = 1 := by linarith
    simpa [hs1] using hq
  · nlinarith [mul_neg_of_pos_of_neg hrpos hp, mul_nonpos_of_nonneg_of_nonpos hs hq.le]

/-- `halfNeg k x j` is convex. -/
lemma convex_halfNeg (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ) (j : ℕ) :
    Convex ℝ (halfNeg k x j) := by
  change Convex ℝ (Metric.ball 0 1 ∩ {p | 0 < chordVal (cumSum k x j) (cumSum k x (j + (k - 2))) p})
  refine (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).inter ?_
  intro p hp q hq r s hr hs hrs
  change 0 < chordVal _ _ _ at hp hq ⊢
  rw [chordVal_affineComb _ _ p q hrs]
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · have hs1 : s = 1 := by linarith
    simpa [hs1] using hq
  · nlinarith [mul_pos hrpos hp, mul_nonneg hs hq.le]

/-- `halfPos k x j` is open. -/
lemma isOpen_halfPos (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ) (j : ℕ) :
    IsOpen (halfPos k x j) :=
  isOpen_ball.inter <| isOpen_lt
    (continuous_chordVal.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    continuous_const

/-- `halfNeg k x j` is open. -/
lemma isOpen_halfNeg (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ) (j : ℕ) :
    IsOpen (halfNeg k x j) :=
  isOpen_ball.inter <| isOpen_lt continuous_const
    (continuous_chordVal.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))

/-- When the `j`-th chord (`j < k - 2`, `x ∈ kkmSimplex`) is non-degenerate, `halfPos k x j` is
`Metric.ball 0 1 ∩ openRightHalf (pt k x j) (pt k x (j + (k - 2)))`. -/
lemma halfPos_eq_ball_inter_openRightHalf {k : ℕ} {x : Fin (2 * (k - 2)) → ℝ}
    (hx : x ∈ kkmSimplex (Fin (2 * (k - 2)))) {j : ℕ} (hj : j < k - 2)
    (hne : pt k x j ≠ pt k x (j + (k - 2))) :
    halfPos k x j = Metric.ball 0 1 ∩ openRightHalf (pt k x j) (pt k x (j + (k - 2))) := by
  rw [pt_eq_circlePt_of_lt x (by omega), pt_eq_circlePt_of_lt x (by omega)] at hne ⊢
  have hle : cumSum k x j ≤ cumSum k x (j + (k - 2)) := cumSum_mono hx (by omega)
  have h0 : 0 ≤ cumSum k x j := cumSum_nonneg hx j
  have h1 : cumSum k x (j + (k - 2)) ≤ 1 := cumSum_le_one hx (j + (k - 2))
  have hpos : 0 < cumSum k x (j + (k - 2)) - cumSum k x j := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact absurd (congrArg circlePt heq) hne
    · linarith
  have hlt1 : cumSum k x (j + (k - 2)) - cumSum k x j < 1 := by
    rcases eq_or_lt_of_le (by linarith : cumSum k x (j + (k - 2)) - cumSum k x j ≤ 1) with heq | h
    · exfalso
      apply hne
      rw [show cumSum k x (j + (k - 2)) = cumSum k x j + 1 by linarith, circlePt_add_one]
    · exact h
  ext p
  simp [chordVal_lt_zero_iff_mem_openRightHalf hpos hlt1]

/-- When the `j`-th chord (`j < k - 2`, `x ∈ kkmSimplex`) is non-degenerate, `halfNeg k x j` is
`Metric.ball 0 1 ∩ openLeftHalf (pt k x j) (pt k x (j + (k - 2)))`. -/
lemma halfNeg_eq_ball_inter_openLeftHalf {k : ℕ} {x : Fin (2 * (k - 2)) → ℝ}
    (hx : x ∈ kkmSimplex (Fin (2 * (k - 2)))) {j : ℕ} (hj : j < k - 2)
    (hne : pt k x j ≠ pt k x (j + (k - 2))) :
    halfNeg k x j = Metric.ball 0 1 ∩ openLeftHalf (pt k x j) (pt k x (j + (k - 2))) := by
  rw [pt_eq_circlePt_of_lt x (by omega), pt_eq_circlePt_of_lt x (by omega)] at hne ⊢
  have hle : cumSum k x j ≤ cumSum k x (j + (k - 2)) := cumSum_mono hx (by omega)
  have h0 : 0 ≤ cumSum k x j := cumSum_nonneg hx j
  have h1 : cumSum k x (j + (k - 2)) ≤ 1 := cumSum_le_one hx (j + (k - 2))
  have hpos : 0 < cumSum k x (j + (k - 2)) - cumSum k x j := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact absurd (congrArg circlePt heq) hne
    · linarith
  have hlt1 : cumSum k x (j + (k - 2)) - cumSum k x j < 1 := by
    rcases eq_or_lt_of_le (by linarith : cumSum k x (j + (k - 2)) - cumSum k x j ≤ 1) with heq | h
    · exfalso
      apply hne
      rw [show cumSum k x (j + (k - 2)) = cumSum k x j + 1 by linarith, circlePt_add_one]
    · exact h
  ext p
  simp [chordVal_pos_iff_mem_openLeftHalf hpos hlt1]

/-- The open region $R^{I + 1}_x \subseteq B(0, 1)$ associated to `x` and `I : Fin (2 * (k - 2))`
(0-indexed, so `I.1 = 0` corresponds to $R^1_x$ and `I.1 = 2 * (k - 2) - 1` corresponds to
$R^{2(k - 2)}_x$). -/
noncomputable def region (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ)
    (I : Fin (2 * (k - 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  if I.1 < k - 3 then
    halfPos k x I.1 ∩ halfNeg k x (I.1 + 1)
  else
    Metric.ball 0 1 ∩
      {p | ∀ j : Fin (k - 2),
        if j.1 < I.1 - (k - 3) then p ∈ halfNeg k x j.1 else p ∈ halfPos k x j.1}

/-- Definitional unfolding of `region`. -/
lemma region_def (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ) (I : Fin (2 * (k - 2))) :
    region k x I =
      if I.1 < k - 3 then
        halfPos k x I.1 ∩ halfNeg k x (I.1 + 1)
      else
        Metric.ball 0 1 ∩
          {p | ∀ j : Fin (k - 2),
            if j.1 < I.1 - (k - 3) then p ∈ halfNeg k x j.1 else p ∈ halfPos k x j.1} := by
  rfl

/-- Formula for `region k x I` in the first range `I.1 < k - 3`. -/
lemma region_of_lt {k : ℕ} (x : Fin (2 * (k - 2)) → ℝ) {I : Fin (2 * (k - 2))}
    (hI : I.1 < k - 3) :
    region k x I = halfPos k x I.1 ∩ halfNeg k x (I.1 + 1) := by
  simp [region, hI]

/-- Formula for `region k x I` in the second range `k - 3 ≤ I.1`. -/
lemma region_of_ge {k : ℕ} (x : Fin (2 * (k - 2)) → ℝ) {I : Fin (2 * (k - 2))}
    (hI : k - 3 ≤ I.1) :
    region k x I =
      Metric.ball 0 1 ∩
        {p | ∀ j : Fin (k - 2),
          if j.1 < I.1 - (k - 3) then p ∈ halfNeg k x j.1 else p ∈ halfPos k x j.1} := by
  have hnlt : ¬ I.1 < k - 3 := not_lt.mpr hI
  simp [region, hnlt]

/-- Every region `region k x I` is contained in the open unit disk `Metric.ball 0 1`. -/
lemma region_subset_ball (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ) (I : Fin (2 * (k - 2))) :
    region k x I ⊆ Metric.ball 0 1 := by
  rw [region_def]
  split_ifs
  · exact fun _ hp ↦ hp.1.1
  · exact Set.inter_subset_left

/-- Every region `region k x I` is convex. -/
lemma convex_region (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ) (I : Fin (2 * (k - 2))) :
    Convex ℝ (region k x I) := by
  rw [region_def]
  split_ifs with hI
  · exact (convex_halfPos k x I.1).inter (convex_halfNeg k x (I.1 + 1))
  · have heq :
        {p | ∀ j : Fin (k - 2),
          if j.1 < I.1 - (k - 3) then p ∈ halfNeg k x j.1 else p ∈ halfPos k x j.1} =
        ⋂ j : Fin (k - 2),
          if j.1 < I.1 - (k - 3) then halfNeg k x j.1 else halfPos k x j.1 := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine forall_congr' fun j ↦ ?_
      split_ifs <;> rfl
    rw [heq]
    refine (convex_ball 0 1).inter (convex_iInter fun j ↦ ?_)
    split_ifs
    · exact convex_halfNeg k x j.1
    · exact convex_halfPos k x j.1

/-- Every region `region k x I` is open. -/
lemma isOpen_region (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ) (I : Fin (2 * (k - 2))) :
    IsOpen (region k x I) := by
  rw [region_def]
  split_ifs with hI
  · exact (isOpen_halfPos k x I.1).inter (isOpen_halfNeg k x (I.1 + 1))
  · have heq :
        {p | ∀ j : Fin (k - 2),
          if j.1 < I.1 - (k - 3) then p ∈ halfNeg k x j.1 else p ∈ halfPos k x j.1} =
        ⋂ j : Fin (k - 2),
          if j.1 < I.1 - (k - 3) then halfNeg k x j.1 else halfPos k x j.1 := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine forall_congr' fun j ↦ ?_
      split_ifs <;> rfl
    rw [heq]
    refine isOpen_ball.inter (isOpen_iInter_of_finite fun j ↦ ?_)
    split_ifs
    · exact isOpen_halfNeg k x j.1
    · exact isOpen_halfPos k x j.1

/-- Equivalence with the non-degenerate chord intersection formulation: when `x ∈ kkmSimplex`,
`k - 3 ≤ I.1`, and `0 < x I`, `region k x I` equals the intersection inside `Metric.ball 0 1` of
the oriented open half-planes bounded by those chords $\ell_j(x)$ (`j : Fin (k - 2)`) that are
non-degenerate segments (`pt k x j.1 ≠ pt k x (j.1 + (k - 2))`) and contain the open arc from
$f_I(x)$ to $f_{I+1}(x)$. -/
theorem region_of_ge_eq_inter_nondegenerate {k : ℕ} {x : Fin (2 * (k - 2)) → ℝ}
    (hx : x ∈ kkmSimplex (Fin (2 * (k - 2)))) {I : Fin (2 * (k - 2))}
    (hI : k - 3 ≤ I.1) (hxI : 0 < x I) :
    region k x I =
      Metric.ball 0 1 ∩
        ⋂ (j : Fin (k - 2)) (_ : pt k x j.1 ≠ pt k x (j.1 + (k - 2))),
          if j.1 < I.1 - (k - 3) then
            openLeftHalf (pt k x j.1) (pt k x (j.1 + (k - 2)))
          else
            openRightHalf (pt k x j.1) (pt k x (j.1 + (k - 2))) := by
  rw [region_of_ge x hI]
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
  refine and_congr_right fun hpB ↦ forall_congr' fun j ↦ ?_
  have hj_lt : j.1 < k - 2 := j.isLt
  have hsI_step : cumSum k x (I.1 + 1) = cumSum k x I.1 + x I := cumSum_succ x I.isLt
  by_cases hne : pt k x j.1 = pt k x (j.1 + (k - 2))
  · constructor
    · intro _ hcontra
      exact absurd hne hcontra
    · intro _
      rw [pt_eq_circlePt_of_lt x (by omega), pt_eq_circlePt_of_lt x (by omega)] at hne
      have hle : cumSum k x j.1 ≤ cumSum k x (j.1 + (k - 2)) := cumSum_mono hx (by omega)
      have hle1 : cumSum k x (j.1 + (k - 2)) - cumSum k x j.1 ≤ 1 := by
        linarith [cumSum_nonneg hx j.1, cumSum_le_one hx (j.1 + (k - 2))]
      have hdeg : cumSum k x j.1 = cumSum k x (j.1 + (k - 2)) ∨
          cumSum k x (j.1 + (k - 2)) - cumSum k x j.1 = 1 := by
        rcases eq_or_lt_of_le hle1 with h1 | hlt1
        · exact Or.inr h1
        · exact Or.inl ((circlePt_eq_iff_of_sub_lt_one hle hlt1).mp hne)
      split_ifs with hjcut
      · have hjI : j.1 + (k - 2) ≤ I.1 := by omega
        have hs_le : cumSum k x (j.1 + (k - 2)) ≤ cumSum k x I.1 := cumSum_mono hx hjI
        have hsI1_le : cumSum k x (I.1 + 1) ≤ 1 := cumSum_le_one hx (I.1 + 1)
        have hnot1 : cumSum k x (j.1 + (k - 2)) - cumSum k x j.1 < 1 := by
          linarith [cumSum_nonneg hx j.1]
        have heq := hdeg.resolve_right hnot1.ne
        rw [mem_halfNeg_iff, ← heq]
        exact ⟨hpB, chordVal_self_pos_of_mem_ball _ hpB⟩
      · have hjI : I.1 + 1 ≤ j.1 + (k - 2) := by omega
        have hj0 : j.1 ≤ I.1 := by omega
        have hs1 : cumSum k x j.1 ≤ cumSum k x I.1 := cumSum_mono hx hj0
        have hs2 : cumSum k x (I.1 + 1) ≤ cumSum k x (j.1 + (k - 2)) := cumSum_mono hx hjI
        have hpos : cumSum k x j.1 < cumSum k x (j.1 + (k - 2)) := by linarith
        have heq1 := hdeg.resolve_left hpos.ne
        rw [mem_halfPos_iff, show cumSum k x (j.1 + (k - 2)) = cumSum k x j.1 + 1 by linarith]
        exact ⟨hpB, chordVal_add_one_neg_of_mem_ball _ hpB⟩
  · constructor
    · intro hpj _
      split_ifs at hpj ⊢ with hjcut
      · rw [halfNeg_eq_ball_inter_openLeftHalf hx hj_lt hne] at hpj
        exact hpj.2
      · rw [halfPos_eq_ball_inter_openRightHalf hx hj_lt hne] at hpj
        exact hpj.2
    · intro hpj
      have hpj' := hpj hne
      split_ifs at hpj' ⊢ with hjcut
      · rw [halfNeg_eq_ball_inter_openLeftHalf hx hj_lt hne]
        exact ⟨hpB, hpj'⟩
      · rw [halfPos_eq_ball_inter_openRightHalf hx hj_lt hne]
        exact ⟨hpB, hpj'⟩

/-- The first open quadrant $Q_1 = \mathrm{halfPos}\,k\,x\,0 \cap \mathrm{halfNeg}\,k\,x\,(k - 3)$
inside the open unit disk bounded by $\ell_0(x)$ and $\ell_{k - 3}(x)$ and containing the open arc
from $f_0(x)$ to $f_{k - 3}(x)$. -/
noncomputable def quadrantOne (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  halfPos k x 0 ∩ halfNeg k x (k - 3)

/-- Definitional unfolding of `quadrantOne`. -/
lemma quadrantOne_def (k : ℕ) (x : Fin (2 * (k - 2)) → ℝ) :
    quadrantOne k x = halfPos k x 0 ∩ halfNeg k x (k - 3) := by
  rfl

/-- Membership characterization for `quadrantOne`. -/
@[simp, grind =]
lemma mem_quadrantOne_iff {k : ℕ} {x : Fin (2 * (k - 2)) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ quadrantOne k x ↔ p ∈ halfPos k x 0 ∧ p ∈ halfNeg k x (k - 3) := by
  rfl

/-! ### 3. Boundary-face vanishing and openness of KKM cover sets -/

private lemma exists_circlePt_Ico (α : ℝ) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ γ ∈ Set.Ico α (α + 1), circlePt γ = z := by
  obtain ⟨s, -, rfl⟩ := exists_circlePt_of_mem_sphere hz
  let n : ℤ := ⌊s - α⌋
  refine ⟨s - n, ⟨by linarith [Int.floor_le (s - α)],
    by linarith [Int.lt_floor_add_one (s - α)]⟩, ?_⟩
  simpa [sub_eq_add_neg] using circlePt_add_int s (-n)

private lemma ray_from_sphere_to_sphere {a p : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hp : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ t₀ : ℝ, 1 < t₀ ∧ z - a = t₀ • (p - a) := by
  rw [mem_sphere_zero_iff_norm] at ha
  rw [mem_ball_zero_iff] at hp
  let u : EuclideanSpace ℝ (Fin 2) := p - a
  have hu_ne : u ≠ 0 := by
    intro h0
    have hpa : p = a := sub_eq_zero.mp h0
    rw [hpa, ha] at hp
    exact lt_irrefl 1 hp
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  have hexp : ‖a + u‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, u⟫ + ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm u a]
    ring
  have hau_eq : a + u = p := by simp [u]
  have hp_sq : ‖p‖ ^ 2 < 1 := by nlinarith [norm_nonneg p]
  have hneg : ‖u‖ ^ 2 < -2 * ⟪a, u⟫ := by
    rw [hau_eq, ha] at hexp
    linarith
  let t₀ : ℝ := -2 * ⟪a, u⟫ / ‖u‖ ^ 2
  have ht₀_gt : 1 < t₀ := (one_lt_div hu_pos).mpr hneg
  let z : EuclideanSpace ℝ (Fin 2) := a + t₀ • u
  have hz_sq : ‖z‖ ^ 2 = 1 := by
    have hze : ‖z‖ ^ 2 = ‖a‖ ^ 2 + 2 * t₀ * ⟪a, u⟫ + t₀ ^ 2 * ‖u‖ ^ 2 := by
      dsimp [z]
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm u a]
      ring
    have ht_eq : t₀ * ‖u‖ ^ 2 = -2 * ⟪a, u⟫ := by
      dsimp [t₀]
      field_simp [hu_pos.ne']
    rw [hze, ha, show t₀ ^ 2 * ‖u‖ ^ 2 = t₀ * (t₀ * ‖u‖ ^ 2) by ring, ht_eq]
    ring
  have hz_sphere : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg z]
  exact ⟨z, hz_sphere, t₀, ht₀_gt, by simp [z, u]⟩

private lemma halfPosArc_mono_right {α β₁ β₂ : ℝ} (h1 : α ≤ β₁) (h2 : β₁ ≤ β₂)
    (h3 : β₂ ≤ α + 1) :
    {p ∈ Metric.ball 0 1 | chordVal α β₁ p < 0} ⊆
      {p ∈ Metric.ball 0 1 | chordVal α β₂ p < 0} := by
  intro p ⟨hpB, hp1⟩
  refine ⟨hpB, ?_⟩
  rcases eq_or_lt_of_le h1 with rfl | hαβ₁
  · linarith [chordVal_self_pos_of_mem_ball α hpB]
  · rcases eq_or_lt_of_le h3 with rfl | hβ₂α
    · exact chordVal_add_one_neg_of_mem_ball α hpB
    · have hlt1 : β₁ - α < 1 := by linarith
      have hlt2 : β₂ - α < 1 := by linarith
      rw [chordVal_lt_zero_iff_mem_openRightHalf (by linarith) hlt1] at hp1
      rw [chordVal_lt_zero_iff_mem_openRightHalf (by linarith) hlt2]
      obtain ⟨z, hzS, t₀, ht₀, hza⟩ := ray_from_sphere_to_sphere (circlePt_mem_sphere α) hpB
      have ht₀_pos : 0 < t₀ := by linarith
      have hz1 : z ∈ openRightHalf (circlePt α) (circlePt β₁) := by
        rw [mem_openRightHalf_iff, hza, EuclideanGeometry.planarCross_smul_right]
        exact mul_neg_of_pos_of_neg ht₀_pos (mem_openRightHalf_iff.mp hp1)
      obtain ⟨γ, ⟨hαγ, hγα1⟩, rfl⟩ := exists_circlePt_Ico α hzS
      have hγ_gt : α < γ := lt_of_le_of_ne hαγ fun h ↦ by
        subst h
        rw [mem_openRightHalf_iff, sub_self, EuclideanGeometry.planarCross_zero_right] at hz1
        exact lt_irrefl 0 hz1
      have hγ_lt : γ < β₁ := by
        rcases lt_trichotomy γ β₁ with hlt | rfl | hgt
        · exact hlt
        · exfalso
          have h0 : EuclideanGeometry.planarCross (circlePt γ - circlePt α)
              (circlePt γ - circlePt α) = 0 :=
            EuclideanGeometry.planarCross_self _
          exact (mem_openRightHalf_iff.mp hz1).ne h0
        · exfalso
          have hzL := circlePt_mem_openLeftHalf (by linarith) hlt1 hgt hγα1
          exact Set.disjoint_left.mp (disjoint_openLeftHalf_openRightHalf _ _) hzL hz1
      have hz2 : circlePt γ ∈ openRightHalf (circlePt α) (circlePt β₂) :=
        circlePt_mem_openRightHalf (by linarith) hlt2 hγ_gt (lt_of_lt_of_le hγ_lt h2)
      rw [mem_openRightHalf_iff] at hz2 ⊢
      rw [hza, EuclideanGeometry.planarCross_smul_right] at hz2
      by_contra hge
      push Not at hge
      nlinarith [mul_nonneg ht₀_pos.le hge]

private lemma disjoint_halfPosArc_adjacent {α β γ : ℝ} (hαβ : α ≤ β) (hβγ : β ≤ γ)
    (hγα : γ ≤ α + 1) :
    Disjoint {p ∈ Metric.ball 0 1 | chordVal α β p < 0}
      {p ∈ Metric.ball 0 1 | chordVal β γ p < 0} := by
  have hsub : {p ∈ Metric.ball 0 1 | chordVal β γ p < 0} ⊆
      {p ∈ Metric.ball 0 1 | chordVal β (α + 1) p < 0} :=
    halfPosArc_mono_right hβγ hγα (by linarith)
  refine Disjoint.mono_right hsub (Set.disjoint_left.mpr fun p hp1 hp2 ↦ ?_)
  have hc := chordVal_compl α β p
  linarith [hp1.2, hp2.2]

/-- If `x ∈ kkmSimplex (Fin (2 * (k - 2)))` (`5 ≤ k`) has `x I = 0`, then `region k x I = ∅`. -/
theorem region_eq_empty_of_coord_eq_zero {k : ℕ} (hk : 5 ≤ k) {x : Fin (2 * (k - 2)) → ℝ}
    (hx : x ∈ kkmSimplex (Fin (2 * (k - 2)))) {I : Fin (2 * (k - 2))} (hxI : x I = 0) :
    region k x I = ∅ := by
  have hs_eq : cumSum k x (I.1 + 1) = cumSum k x I.1 := by
    rw [cumSum_succ x I.isLt, hxI, add_zero]
  by_cases hI : I.1 < k - 3
  · rw [region_of_lt x hI, ← Set.disjoint_iff_inter_eq_empty]
    have h1 : halfNeg k x (I.1 + 1) =
        {p ∈ Metric.ball 0 1 |
          chordVal (cumSum k x (I.1 + 1 + (k - 2)) - 1) (cumSum k x I.1) p < 0} := by
      ext p
      simp only [mem_halfNeg_iff, Set.mem_sep_iff]
      refine and_congr_right fun _ ↦ ?_
      have heq_val :
          chordVal (cumSum k x (I.1 + 1 + (k - 2)) - 1) (cumSum k x I.1) p =
            -chordVal (cumSum k x (I.1 + 1)) (cumSum k x (I.1 + 1 + (k - 2))) p := by
        calc
          chordVal (cumSum k x (I.1 + 1 + (k - 2)) - 1) (cumSum k x I.1) p =
              chordVal (cumSum k x (I.1 + 1 + (k - 2)) - 1 + 1) (cumSum k x I.1 + 1) p :=
            (chordVal_add_one _ _ p).symm
          _ = chordVal (cumSum k x (I.1 + 1 + (k - 2))) (cumSum k x (I.1 + 1) + 1) p := by
            rw [sub_add_cancel, hs_eq]
          _ = -chordVal (cumSum k x (I.1 + 1)) (cumSum k x (I.1 + 1 + (k - 2))) p :=
            chordVal_compl _ _ p
      rw [heq_val]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [h1, halfPos_def]
    exact (disjoint_halfPosArc_adjacent
      (by linarith [cumSum_le_one hx (I.1 + 1 + (k - 2)), cumSum_nonneg hx I.1])
      (cumSum_mono hx (by omega))
      (by
        have hm : cumSum k x (I.1 + (k - 2)) ≤ cumSum k x (I.1 + 1 + (k - 2)) :=
          cumSum_mono hx (by omega)
        linarith)).symm
  · have hIge : k - 3 ≤ I.1 := not_lt.mp hI
    rw [region_of_ge x hIge, Set.eq_empty_iff_forall_notMem]
    rintro p ⟨-, hp⟩
    rcases eq_or_lt_of_le hIge with hIeq | hIgt
    · have hp0 : p ∈ halfPos k x 0 := by
        simpa [← hIeq] using hp ⟨0, by omega⟩
      have hpm : p ∈ halfPos k x (k - 3) := by
        simpa [← hIeq] using hp ⟨k - 3, by omega⟩
      have hs_m : cumSum k x (k - 2) = cumSum k x (k - 3) := by
        have hstep : k - 3 + 1 = k - 2 := by omega
        rw [← hstep, hIeq, hs_eq]
      have hp0' : p ∈ {q ∈ Metric.ball 0 1 |
          chordVal (cumSum k x 0) (cumSum k x (k - 3)) q < 0} := by
        obtain ⟨hpB, hval⟩ := mem_halfPos_iff.mp hp0
        rw [Nat.zero_add, hs_m] at hval
        exact ⟨hpB, hval⟩
      rw [halfPos_def] at hpm
      exact Set.disjoint_left.mp
        (disjoint_halfPosArc_adjacent
          (cumSum_mono hx (Nat.zero_le _))
          (cumSum_mono hx (by omega))
          (by rw [cumSum_zero]; linarith [cumSum_le_one hx (k - 3 + (k - 2))]))
        hp0' hpm
    · by_cases hlast : I.1 = 2 * (k - 2) - 1
      · have hp0 : p ∈ halfNeg k x 0 := by
          have hcut : 0 < I.1 - (k - 3) := by omega
          simpa [hcut] using hp ⟨0, by omega⟩
        have hpm : p ∈ halfNeg k x (k - 3) := by
          have hcut : k - 3 < I.1 - (k - 3) := by omega
          simpa [hcut] using hp ⟨k - 3, by omega⟩
        have hs_end : cumSum k x (k - 3 + (k - 2)) = 1 := by
          have hidx : k - 3 + (k - 2) = I.1 := by omega
          have hidx1 : I.1 + 1 = 2 * (k - 2) := by omega
          rw [hidx, ← hs_eq, hidx1, cumSum_two_mul_eq_one hx]
        have h0_eq : p ∈ {q ∈ Metric.ball 0 1 | chordVal (cumSum k x (k - 2)) 1 q < 0} := by
          obtain ⟨hpB, hval⟩ := mem_halfNeg_iff.mp hp0
          rw [cumSum_zero, Nat.zero_add] at hval
          have hc := chordVal_compl 0 (cumSum k x (k - 2)) p
          rw [zero_add] at hc
          exact ⟨hpB, by linarith⟩
        have hm_eq : p ∈ {q ∈ Metric.ball 0 1 | chordVal 1 (cumSum k x (k - 3) + 1) q < 0} := by
          obtain ⟨hpB, hval⟩ := mem_halfNeg_iff.mp hpm
          rw [hs_end] at hval
          have hc := chordVal_compl (cumSum k x (k - 3)) 1 p
          exact ⟨hpB, by linarith⟩
        exact Set.disjoint_left.mp
          (disjoint_halfPosArc_adjacent
            (cumSum_le_one hx (k - 2))
            (by linarith [cumSum_nonneg hx (k - 3)])
            (by linarith [cumSum_mono hx (show k - 3 ≤ k - 2 by omega)]))
          h0_eq hm_eq
      · let t : ℕ := I.1 - (k - 3)
        have ht_pos : 1 ≤ t := by omega
        have ht_lt : t < k - 2 := by omega
        have hpred : p ∈ halfNeg k x (t - 1) := by
          have hcut : t - 1 < I.1 - (k - 3) := by omega
          simpa [hcut] using hp ⟨t - 1, by omega⟩
        have hcurr : p ∈ halfPos k x t := by
          have hcut : ¬ t < I.1 - (k - 3) := by omega
          simpa [hcut] using hp ⟨t, ht_lt⟩
        have hs_t : cumSum k x (t + (k - 2)) = cumSum k x (t - 1 + (k - 2)) := by
          have h1 : t + (k - 2) = I.1 + 1 := by omega
          have h2 : t - 1 + (k - 2) = I.1 := by omega
          rw [h1, h2, hs_eq]
        have hpred_eq : p ∈ {q ∈ Metric.ball 0 1 |
            chordVal (cumSum k x (t + (k - 2))) (cumSum k x (t - 1) + 1) q < 0} := by
          obtain ⟨hpB, hval⟩ := mem_halfNeg_iff.mp hpred
          rw [← hs_t] at hval
          have hc := chordVal_compl (cumSum k x (t - 1)) (cumSum k x (t + (k - 2))) p
          exact ⟨hpB, by linarith⟩
        rw [halfPos_def] at hcurr
        exact Set.disjoint_left.mp
          (disjoint_halfPosArc_adjacent
            (cumSum_mono hx (by omega))
            (by
              rw [hs_t]
              linarith [cumSum_le_one hx (t - 1 + (k - 2)), cumSum_nonneg hx (t - 1)])
            (by linarith [cumSum_mono hx (show t - 1 ≤ t by omega)]))
          hcurr hpred_eq

private lemma isOpen_region_prod (k : ℕ) (I : Fin (2 * (k - 2))) :
    IsOpen {q : (Fin (2 * (k - 2)) → ℝ) × EuclideanSpace ℝ (Fin 2) |
      q.2 ∈ region k q.1 I} := by
  have hpos : ∀ j : ℕ, IsOpen {q : (Fin (2 * (k - 2)) → ℝ) × EuclideanSpace ℝ (Fin 2) |
      q.2 ∈ halfPos k q.1 j} := fun j ↦
    (isOpen_ball.preimage continuous_snd).inter <|
      isOpen_lt
        (continuous_chordVal.comp
          (((continuous_cumSum k j).comp continuous_fst).prodMk
            (((continuous_cumSum k (j + (k - 2))).comp continuous_fst).prodMk continuous_snd)))
        continuous_const
  have hneg : ∀ j : ℕ, IsOpen {q : (Fin (2 * (k - 2)) → ℝ) × EuclideanSpace ℝ (Fin 2) |
      q.2 ∈ halfNeg k q.1 j} := fun j ↦
    (isOpen_ball.preimage continuous_snd).inter <|
      isOpen_lt continuous_const
        (continuous_chordVal.comp
          (((continuous_cumSum k j).comp continuous_fst).prodMk
            (((continuous_cumSum k (j + (k - 2))).comp continuous_fst).prodMk continuous_snd)))
  by_cases hI : I.1 < k - 3
  · have heq : {q : (Fin (2 * (k - 2)) → ℝ) × EuclideanSpace ℝ (Fin 2) |
        q.2 ∈ region k q.1 I} =
        {q | q.2 ∈ halfPos k q.1 I.1} ∩ {q | q.2 ∈ halfNeg k q.1 (I.1 + 1)} := by
      ext q
      simp [region_of_lt q.1 hI]
    rw [heq]
    exact (hpos I.1).inter (hneg (I.1 + 1))
  · have hIge : k - 3 ≤ I.1 := not_lt.mp hI
    have heq : {q : (Fin (2 * (k - 2)) → ℝ) × EuclideanSpace ℝ (Fin 2) |
        q.2 ∈ region k q.1 I} =
        (Prod.snd ⁻¹' Metric.ball 0 1) ∩
          ⋂ j : Fin (k - 2),
            if j.1 < I.1 - (k - 3) then {q | q.2 ∈ halfNeg k q.1 j.1}
            else {q | q.2 ∈ halfPos k q.1 j.1} := by
      ext q
      simp only [region_of_ge q.1 hIge, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_iInter]
      refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
      split_ifs <;> rfl
    rw [heq]
    refine (isOpen_ball.preimage continuous_snd).inter (isOpen_iInter_of_finite fun j ↦ ?_)
    split_ifs
    · exact hneg j.1
    · exact hpos j.1

private lemma isOpen_setOf_forall_mem_of_isCompact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K) {U : Set (X × Y)} (hU : IsOpen U) :
    IsOpen {x : X | ∀ y ∈ K, (x, y) ∈ U} := by
  rw [isOpen_iff_mem_nhds]
  intro x₀ hx₀
  have hsub : ({x₀} : Set X) ×ˢ K ⊆ U := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hx' : x = x₀ := Set.mem_singleton_iff.mp hx
    subst hx'
    exact hx₀ y hy
  obtain ⟨V, W, hV, -, hx₀V, hKW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hK hU hsub
  exact Filter.mem_of_superset (hV.mem_nhds (hx₀V rfl)) fun x hx y hy ↦ hVW ⟨hx, hKW hy⟩

/-- For any compact planar set `F`, the set `{x | F ⊆ region k x I}` is open in
`Fin (2 * (k - 2)) → ℝ`. -/
lemma isOpen_setOf_subset_region {F : Set (EuclideanSpace ℝ (Fin 2))} (hF : IsCompact F)
    (k : ℕ) (I : Fin (2 * (k - 2))) :
    IsOpen {x : Fin (2 * (k - 2)) → ℝ | F ⊆ region k x I} :=
  isOpen_setOf_forall_mem_of_isCompact hF (isOpen_region_prod k I)

/-- For any family `ℱ` of compact planar sets, the KKM cover set
`{x | ∃ F ∈ ℱ, F ⊆ region k x I}` is open in `Fin (2 * (k - 2)) → ℝ`. -/
theorem isOpen_setOf_exists_subset_region {ℱ : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (hℱ : ∀ F ∈ ℱ, IsCompact F) (k : ℕ) (I : Fin (2 * (k - 2))) :
    IsOpen {x : Fin (2 * (k - 2)) → ℝ | ∃ F ∈ ℱ, F ⊆ region k x I} := by
  have heq : {x : Fin (2 * (k - 2)) → ℝ | ∃ F ∈ ℱ, F ⊆ region k x I} =
      ⋃ F ∈ ℱ, {x : Fin (2 * (k - 2)) → ℝ | F ⊆ region k x I} := by
    ext x
    simp
  rw [heq]
  exact isOpen_biUnion fun F hF ↦ isOpen_setOf_subset_region (hℱ F hF) k I

/-! ### 4. Quadrant containment (`extra_region`) and chord-avoiding cover (`covers`) -/

private lemma angle_between_of_circlePt_mem_openRightHalf {α β γ : ℝ} (h0 : 0 ≤ α) (hαβ : α < β)
    (hβ1 : β < 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hz : circlePt γ ∈ openRightHalf (circlePt α) (circlePt β)) :
    α < γ ∧ γ < β := by
  have hd0 : 0 < β - α := by linarith
  have hd1 : β - α < 1 := by linarith
  constructor
  · rcases lt_trichotomy α γ with hlt | rfl | hgt
    · exact hlt
    · exfalso
      rw [mem_openRightHalf_iff, sub_self, EuclideanGeometry.planarCross_zero_right] at hz
      exact lt_irrefl 0 hz
    · exfalso
      have hzL : circlePt (γ + 1) ∈ openLeftHalf (circlePt α) (circlePt β) :=
        circlePt_mem_openLeftHalf hd0 hd1 (by linarith) (by linarith)
      rw [circlePt_add_one] at hzL
      exact Set.disjoint_left.mp (disjoint_openLeftHalf_openRightHalf _ _) hzL hz
  · rcases lt_trichotomy γ β with hlt | rfl | hgt
    · exact hlt
    · exfalso
      have hself : EuclideanGeometry.planarCross (circlePt γ - circlePt α)
          (circlePt γ - circlePt α) = 0 :=
        EuclideanGeometry.planarCross_self _
      exact (mem_openRightHalf_iff.mp hz).ne hself
    · exfalso
      have hzL : circlePt γ ∈ openLeftHalf (circlePt α) (circlePt β) :=
        circlePt_mem_openLeftHalf hd0 hd1 hgt (by linarith)
      exact Set.disjoint_left.mp (disjoint_openLeftHalf_openRightHalf _ _) hzL hz

/-- If `5 ≤ k`, `x ∈ kkmSimplex (Fin (2 * (k - 2)))`, and every region `region k x I` is nonempty,
then there exists `j : Fin (k - 3)` such that `region k x ⟨j.1, _⟩ ⊆ quadrantOne k x`. -/
theorem extra_region {k : ℕ} (hk : 5 ≤ k) {x : Fin (2 * (k - 2)) → ℝ}
    (hx : x ∈ kkmSimplex (Fin (2 * (k - 2))))
    (hne : ∀ I : Fin (2 * (k - 2)), (region k x I).Nonempty) :
    ∃ j : Fin (k - 3), region k x ⟨j.1, by omega⟩ ⊆ quadrantOne k x := by
  classical
  have hx_pos : ∀ r : Fin (2 * (k - 2)), 0 < x r := fun r ↦ by
    rcases eq_or_lt_of_le ((mem_kkmSimplex_iff.mp hx).1 r) with h0 | hpos
    · exfalso
      have hemp := region_eq_empty_of_coord_eq_zero hk hx h0.symm
      exact (hne r).ne_empty hemp
    · exact hpos
  let s : ℕ → ℝ := cumSum k x
  have hs_lt : ∀ {i j : ℕ}, i < j → j ≤ 2 * (k - 2) → s i < s j :=
    fun hij hj ↦ cumSum_lt_cumSum_of_pos hx_pos hij hj
  have hs0 : s 0 = 0 := cumSum_zero k x
  have hs2m : s (2 * (k - 2)) = 1 := cumSum_two_mul_eq_one hx
  have hcyc1 : s 0 < s (k - 3) := hs_lt (by omega) (by omega)
  have hcyc2 : s (k - 3) < s (k - 2) := hs_lt (by omega) (by omega)
  have hcyc3 : s (k - 2) < s (k - 3 + (k - 2)) := hs_lt (by omega) (by omega)
  have hcyc4 : s (k - 3 + (k - 2)) < s 0 + 1 := by
    rw [hs0, zero_add, ← hs2m]
    exact hs_lt (by omega) le_rfl
  obtain ⟨O, ⟨hO_seg0, hO_segm⟩, hO_ball⟩ :=
    exists_mem_openSegment_inter_of_cyclic hcyc1 hcyc2 hcyc3 hcyc4
  have hO_line0 : O ∈ lineThrough (circlePt (s 0)) (circlePt (s (k - 2))) :=
    segment_subset_lineThrough _ _ (openSegment_subset_segment ℝ _ _ hO_seg0)
  have hO_linem : O ∈ lineThrough (circlePt (s (k - 3))) (circlePt (s (k - 3 + (k - 2)))) :=
    segment_subset_lineThrough _ _ (openSegment_subset_segment ℝ _ _ hO_segm)
  let c : ℕ → ℝ := fun u ↦ chordVal (s u) (s (u + (k - 2))) O
  have hc0_val : chordVal (s 0) (s (k - 2)) O = 0 :=
    (chordVal_eq_zero_iff_mem_lineThrough (by linarith) (by linarith)).mpr hO_line0
  have hc0 : c 0 = 0 := by
    dsimp [c]
    rwa [Nat.zero_add]
  have hcm : c (k - 3) = 0 :=
    (chordVal_eq_zero_iff_mem_lineThrough (by linarith) (by linarith)).mpr hO_linem
  let P : ℕ → Prop := fun u ↦ 1 ≤ u ∧ u ≤ k - 3 ∧ c u ≤ 0
  have hPex : ∃ u, P u := ⟨k - 3, by omega, le_rfl, hcm.le⟩
  let u₀ : ℕ := Nat.find hPex
  have hu₀ : P u₀ := Nat.find_spec hPex
  let j₀ : ℕ := u₀ - 1
  have hj₀_lt : j₀ < k - 3 := by omega
  have hj₀_succ : j₀ + 1 = u₀ := by omega
  have hcj₀_nonneg : 0 ≤ c j₀ := by
    rcases Nat.eq_zero_or_pos j₀ with h0 | hpos
    · rw [h0, hc0]
    · by_contra hlt
      push Not at hlt
      exact Nat.find_min hPex (by omega : j₀ < u₀) ⟨hpos, by omega, hlt.le⟩
  have hcj₁_nonpos : c (j₀ + 1) ≤ 0 := by
    rw [hj₀_succ]
    exact hu₀.2.2
  refine ⟨⟨j₀, hj₀_lt⟩, fun p hp ↦ ?_⟩
  rw [region_of_lt x hj₀_lt] at hp
  obtain ⟨hp_pos_mem, hp_neg_mem⟩ := hp
  obtain ⟨hpB, hp_pos⟩ := mem_halfPos_iff.mp hp_pos_mem
  obtain ⟨-, hp_neg⟩ := mem_halfNeg_iff.mp hp_neg_mem
  have hpO : p ≠ O := fun h ↦ by
    rw [h] at hp_pos
    change c j₀ < 0 at hp_pos
    linarith
  obtain ⟨z, hzS, lam, hlam0, hlam1, hp_comb⟩ := ray_to_sphere_of_mem_ball hO_ball hpB hpO
  obtain ⟨γ, ⟨hγ0, hγ1⟩, rfl⟩ := exists_circlePt_of_mem_sphere hzS
  have hz_j₀_val : chordVal (s j₀) (s (j₀ + (k - 2))) (circlePt γ) < 0 := by
    have hcomb := chordVal_affineComb (s j₀) (s (j₀ + (k - 2))) O (circlePt γ)
      (r := 1 - lam) (s := lam) (by ring)
    rw [← hp_comb] at hcomb
    have hterm : 0 ≤ (1 - lam) * c j₀ := mul_nonneg (by linarith) hcj₀_nonneg
    change chordVal (s j₀) (s (j₀ + (k - 2))) p < 0 at hp_pos
    have hmul : lam * chordVal (s j₀) (s (j₀ + (k - 2))) (circlePt γ) < 0 := by
      dsimp [c] at hterm
      linarith
    by_contra hge
    push Not at hge
    nlinarith [mul_nonneg hlam0.le hge]
  have hz_j₁_val : 0 < chordVal (s (j₀ + 1)) (s (j₀ + 1 + (k - 2))) (circlePt γ) := by
    have hcomb := chordVal_affineComb (s (j₀ + 1)) (s (j₀ + 1 + (k - 2))) O (circlePt γ)
      (r := 1 - lam) (s := lam) (by ring)
    rw [← hp_comb] at hcomb
    have hterm : (1 - lam) * c (j₀ + 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hcj₁_nonpos
    change 0 < chordVal (s (j₀ + 1)) (s (j₀ + 1 + (k - 2))) p at hp_neg
    have hmul : 0 < lam * chordVal (s (j₀ + 1)) (s (j₀ + 1 + (k - 2))) (circlePt γ) := by
      dsimp [c] at hterm
      linarith
    exact pos_of_mul_pos_right hmul hlam0.le
  have hs_j₀_0 : 0 ≤ s j₀ := cumSum_nonneg hx j₀
  have hs_j₀_lt : s j₀ < s (j₀ + (k - 2)) := hs_lt (by omega) (by omega)
  have hs_j₀_1 : s (j₀ + (k - 2)) < 1 := by
    rw [← hs2m]
    exact hs_lt (by omega) le_rfl
  have hz_j₀_right : circlePt γ ∈ openRightHalf (circlePt (s j₀)) (circlePt (s (j₀ + (k - 2)))) :=
    (chordVal_lt_zero_iff_mem_openRightHalf (by linarith) (by linarith)).mp hz_j₀_val
  obtain ⟨hγ_gt_j₀, hγ_lt_j₀m⟩ :=
    angle_between_of_circlePt_mem_openRightHalf hs_j₀_0 hs_j₀_lt hs_j₀_1 hγ0 hγ1 hz_j₀_right
  have hs_j₁_lt : s (j₀ + 1) < s (j₀ + 1 + (k - 2)) := hs_lt (by omega) (by omega)
  have hs_j₁_1 : s (j₀ + 1 + (k - 2)) < 1 := by
    rw [← hs2m]
    exact hs_lt (by omega) le_rfl
  have hz_j₁_left : circlePt γ ∈
      openLeftHalf (circlePt (s (j₀ + 1))) (circlePt (s (j₀ + 1 + (k - 2)))) :=
    (chordVal_pos_iff_mem_openLeftHalf
      (by linarith [cumSum_nonneg hx (j₀ + 1)])
      (by linarith [cumSum_nonneg hx (j₀ + 1)])).mp hz_j₁_val
  have hγ_lt_j₁ : γ < s (j₀ + 1) := by
    rcases lt_trichotomy γ (s (j₀ + 1)) with hlt | rfl | hgt
    · exact hlt
    · exfalso
      rw [mem_openLeftHalf_iff, sub_self, EuclideanGeometry.planarCross_zero_right] at hz_j₁_left
      exact lt_irrefl 0 hz_j₁_left
    · exfalso
      have hlt_m : γ < s (j₀ + 1 + (k - 2)) :=
        lt_trans hγ_lt_j₀m (hs_lt (by omega) (by omega))
      have hzR := circlePt_mem_openRightHalf
        (by linarith [cumSum_nonneg hx (j₀ + 1)])
        (by linarith [cumSum_nonneg hx (j₀ + 1)]) hgt hlt_m
      exact Set.disjoint_left.mp (disjoint_openLeftHalf_openRightHalf _ _) hz_j₁_left hzR
  have hγ_gt_0 : s 0 < γ := lt_of_le_of_lt (cumSum_mono hx (Nat.zero_le _)) hγ_gt_j₀
  have hγ_lt_km3 : γ < s (k - 3) := lt_of_lt_of_le hγ_lt_j₁ (cumSum_mono hx (by omega))
  have hz_0_val : chordVal (s 0) (s (k - 2)) (circlePt γ) < 0 :=
    (chordVal_lt_zero_iff_mem_openRightHalf (by linarith) (by linarith)).mpr
      (circlePt_mem_openRightHalf (by linarith) (by linarith) hγ_gt_0 (lt_trans hγ_lt_km3 hcyc2))
  have hz_m_val : 0 < chordVal (s (k - 3)) (s (k - 3 + (k - 2))) (circlePt γ) := by
    refine (chordVal_pos_iff_mem_openLeftHalf (by linarith) (by linarith)).mpr ?_
    rw [← circlePt_add_one γ]
    exact circlePt_mem_openLeftHalf (by linarith) (by linarith) (by linarith) (by linarith)
  rw [mem_quadrantOne_iff, mem_halfPos_iff, mem_halfNeg_iff]
  refine ⟨⟨hpB, ?_⟩, ⟨hpB, ?_⟩⟩
  · have hcomb := chordVal_affineComb (s 0) (s (k - 2)) O (circlePt γ)
      (r := 1 - lam) (s := lam) (by ring)
    rw [← hp_comb, hc0_val, mul_zero, zero_add] at hcomb
    rw [Nat.zero_add]
    change chordVal (s 0) (s (k - 2)) p < 0
    rw [hcomb]
    exact mul_neg_of_pos_of_neg hlam0 hz_0_val
  · have hcomb := chordVal_affineComb (s (k - 3)) (s (k - 3 + (k - 2))) O (circlePt γ)
      (r := 1 - lam) (s := lam) (by ring)
    have hcm_val : chordVal (s (k - 3)) (s (k - 3 + (k - 2))) O = 0 := hcm
    rw [← hp_comb, hcm_val, mul_zero, zero_add] at hcomb
    change 0 < chordVal (s (k - 3)) (s (k - 3 + (k - 2))) p
    rw [hcomb]
    exact mul_pos hlam0 hz_m_val

/-- Any preconnected subset `F ⊆ Metric.ball 0 1` disjoint from every chord `chord k x j.1`
(`j : Fin (k - 2)`) is contained in `region k x I` for some `I : Fin (2 * (k - 2))`. -/
theorem covers {k : ℕ} (hk : 5 ≤ k) {x : Fin (2 * (k - 2)) → ℝ}
    (hx : x ∈ kkmSimplex (Fin (2 * (k - 2))))
    {F : Set (EuclideanSpace ℝ (Fin 2))} (hFconn : IsPreconnected F)
    (hFB : F ⊆ Metric.ball 0 1)
    (hdisj : ∀ j : Fin (k - 2), Disjoint F (chord k x j.1)) :
    ∃ I : Fin (2 * (k - 2)), F ⊆ region k x I := by
  classical
  have hside : ∀ j : Fin (k - 2), F ⊆ halfPos k x j.1 ∨ F ⊆ halfNeg k x j.1 := fun j ↦ by
    have hj_lt : j.1 < k - 2 := j.isLt
    by_cases hne : pt k x j.1 = pt k x (j.1 + (k - 2))
    · rw [pt_eq_circlePt_of_lt x (by omega), pt_eq_circlePt_of_lt x (by omega)] at hne
      have hle : cumSum k x j.1 ≤ cumSum k x (j.1 + (k - 2)) := cumSum_mono hx (by omega)
      have hle1 : cumSum k x (j.1 + (k - 2)) - cumSum k x j.1 ≤ 1 := by
        linarith [cumSum_nonneg hx j.1, cumSum_le_one hx (j.1 + (k - 2))]
      rcases eq_or_lt_of_le hle1 with h1 | hlt1
      · left
        intro p hp
        rw [mem_halfPos_iff, show cumSum k x (j.1 + (k - 2)) = cumSum k x j.1 + 1 by linarith]
        exact ⟨hFB hp, chordVal_add_one_neg_of_mem_ball _ (hFB hp)⟩
      · right
        have heq := (circlePt_eq_iff_of_sub_lt_one hle hlt1).mp hne
        intro p hp
        rw [mem_halfNeg_iff, ← heq]
        exact ⟨hFB hp, chordVal_self_pos_of_mem_ball _ (hFB hp)⟩
    · have hconn := connected_subset_half_of_disjoint_segment
        (pt_mem_sphere k x j.1) (pt_mem_sphere k x (j.1 + (k - 2))) hne hFconn hFB (hdisj j)
      rcases hconn with hL | hR
      · right
        rw [halfNeg_eq_ball_inter_openLeftHalf hx hj_lt hne]
        exact Set.subset_inter hFB hL
      · left
        rw [halfPos_eq_ball_inter_openRightHalf hx hj_lt hne]
        exact Set.subset_inter hFB hR
  let P : ℕ → Prop := fun u ↦ F ⊆ halfPos k x u
  have hP_neg : ∀ j : Fin (k - 2), ¬ P j.1 → F ⊆ halfNeg k x j.1 :=
    fun j hnP ↦ (hside j).resolve_left hnP
  by_cases htrans : ∃ u : ℕ, u < k - 3 ∧ P u ∧ ¬ P (u + 1)
  · obtain ⟨u, hu_lt, hPu, hnPu1⟩ := htrans
    refine ⟨⟨u, by omega⟩, ?_⟩
    rw [region_of_lt x hu_lt]
    exact Set.subset_inter hPu (hP_neg ⟨u + 1, by omega⟩ hnPu1)
  · push Not at htrans
    have hP_mono : ∀ {u v : ℕ}, u ≤ v → v < k - 2 → P u → P v := by
      intro u v huv hv hPu
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
      induction d with
      | zero => exact hPu
      | succ d ih =>
        have hstep : P (u + d) := ih (by omega) (by omega)
        simpa [Nat.add_assoc] using htrans (u + d) (by omega) hstep
    by_cases hex_pos : ∃ u : ℕ, u < k - 2 ∧ P u
    · let u₀ : ℕ := Nat.find hex_pos
      obtain ⟨hu₀_lt, hu₀_pos⟩ := Nat.find_spec hex_pos
      refine ⟨⟨(k - 3) + u₀, by omega⟩, ?_⟩
      rw [region_of_ge x (by dsimp only; omega)]
      intro p hp
      refine ⟨hFB hp, fun j ↦ ?_⟩
      have hsub_eq : (⟨(k - 3) + u₀, by omega⟩ : Fin (2 * (k - 2))).1 - (k - 3) = u₀ := by
        dsimp only
        omega
      rw [hsub_eq]
      split_ifs with hj_lt
      · have hnPj : ¬ P j.1 := fun hPj ↦ Nat.find_min hex_pos hj_lt ⟨j.isLt, hPj⟩
        exact hP_neg j hnPj hp
      · exact hP_mono (not_lt.mp hj_lt) j.isLt hu₀_pos hp
    · push Not at hex_pos
      refine ⟨⟨2 * (k - 2) - 1, by omega⟩, ?_⟩
      rw [region_of_ge x (by dsimp only; omega)]
      intro p hp
      refine ⟨hFB hp, fun j ↦ ?_⟩
      have hcut : j.1 < (⟨2 * (k - 2) - 1, by omega⟩ : Fin (2 * (k - 2))).1 - (k - 3) := by
        dsimp only
        omega
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hcut hc]
      exact hP_neg j (hex_pos j.1 j.isLt) hp

/-! ### 5. Chord-transversal bridge and $C(k)$ assembly -/

/-- If every set `F ∈ ℱ` (`F ⊆ Metric.ball 0 1`) meets at least one chord `chord k x j.1`
(`j : Fin (k - 2)`), then `ℱ` is pierced by `k - 2` lines (`IsPiercedByLines (k - 2) ℱ`). -/
lemma isPiercedByLines_of_forall_inter_chord {k : ℕ}
    {x : Fin (2 * (k - 2)) → ℝ} {ℱ : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (hFB : ∀ F ∈ ℱ, F ⊆ Metric.ball 0 1)
    (hpierce : ∀ F ∈ ℱ, ∃ j : Fin (k - 2), (F ∩ chord k x j.1).Nonempty) :
    IsPiercedByLines (k - 2) ℱ := by
  classical
  rw [isPiercedByLines_iff]
  let L₀ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    lineThrough 0 (EuclideanSpace.single 0 1)
  have hL₀ : IsLine L₀ := isLine_lineThrough (by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp at this)
  let L : Fin (k - 2) → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := fun j ↦
    if pt k x j.1 = pt k x (j.1 + (k - 2)) then L₀
    else lineThrough (pt k x j.1) (pt k x (j.1 + (k - 2)))
  refine ⟨L, fun j ↦ ?_, fun F hF ↦ ?_⟩
  · dsimp [L]
    split_ifs with hdeg
    · exact hL₀
    · exact isLine_lineThrough hdeg
  · obtain ⟨j, p, hpF, hpC⟩ := hpierce F hF
    have hpB : p ∈ Metric.ball 0 1 := hFB F hF hpF
    have hndeg : pt k x j.1 ≠ pt k x (j.1 + (k - 2)) := by
      intro hdeg
      rw [chord_def, hdeg, segment_same, Set.mem_singleton_iff] at hpC
      have hpS : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        hpC ▸ pt_mem_sphere k x (j.1 + (k - 2))
      have hn1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.mp hpS
      have hnlt : ‖p‖ < 1 := mem_ball_zero_iff.mp hpB
      linarith
    refine ⟨j, p, hpF, ?_⟩
    dsimp [L]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hndeg]
    exact segment_subset_lineThrough _ _ hpC

/-- If `5 ≤ k`, `x ∈ kkmSimplex (Fin (2 * (k - 2)))`, and each region `region k x I` contains a
nonempty set `F I`, then `k` of the sets `F I` form a $C(k)$ configuration (`IsCk k G`). -/
theorem isCk_of_subset_regions {k : ℕ} (hk : 5 ≤ k) {x : Fin (2 * (k - 2)) → ℝ}
    (hx : x ∈ kkmSimplex (Fin (2 * (k - 2))))
    {F : Fin (2 * (k - 2)) → Set (EuclideanSpace ℝ (Fin 2))}
    (hFne : ∀ I, (F I).Nonempty) (hFsub : ∀ I, F I ⊆ region k x I) :
    ∃ G : Fin k → Set (EuclideanSpace ℝ (Fin 2)), (∀ r, ∃ I, G r = F I) ∧ IsCk k G := by
  have : NeZero k := ⟨by omega⟩
  have hRne : ∀ I : Fin (2 * (k - 2)), (region k x I).Nonempty :=
    fun I ↦ (hFne I).mono (hFsub I)
  obtain ⟨j₀, hj₀_sub⟩ := extra_region hk hx hRne
  let idx : Fin k → Fin (2 * (k - 2)) := fun r ↦
    if r.1 = 0 then ⟨j₀.1, by omega⟩ else ⟨(k - 3) + (r.1 - 1), by omega⟩
  let G : Fin k → Set (EuclideanSpace ℝ (Fin 2)) := fun r ↦ F (idx r)
  have hG0_pos : G 0 ⊆ halfPos k x 0 := by
    have hidx0 : idx 0 = ⟨j₀.1, by omega⟩ := by simp [idx]
    exact (hFsub (idx 0)).trans (hidx0 ▸ hj₀_sub.trans Set.inter_subset_left)
  have hG0_neg : G 0 ⊆ halfNeg k x (k - 3) := by
    have hidx0 : idx 0 = ⟨j₀.1, by omega⟩ := by simp [idx]
    exact (hFsub (idx 0)).trans (hidx0 ▸ hj₀_sub.trans Set.inter_subset_right)
  have hGr_pos : ∀ {r : Fin k} {j : ℕ} (hr : 1 ≤ r.1) (hj : j < k - 2),
      r.1 ≤ j + 1 → G r ⊆ halfPos k x j := by
    intro r j hr hj hrj
    have hr0 : r.1 ≠ 0 := by omega
    have hidx : idx r = ⟨(k - 3) + (r.1 - 1), by omega⟩ := by
      dsimp only [idx]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hr0
    refine (hFsub (idx r)).trans ?_
    rw [hidx, region_of_ge x (by dsimp only; omega)]
    intro p hp
    have hmem := hp.2 ⟨j, hj⟩
    have hcut : ¬ j < (⟨(k - 3) + (r.1 - 1), by omega⟩ : Fin (2 * (k - 2))).1 - (k - 3) := by
      dsimp only
      omega
    rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hcut] at hmem
  have hGr_neg : ∀ {r : Fin k} {j : ℕ} (hr : 1 ≤ r.1) (hj : j < k - 2),
      j + 2 ≤ r.1 → G r ⊆ halfNeg k x j := by
    intro r j hr hj hjr
    have hr0 : r.1 ≠ 0 := by omega
    have hidx : idx r = ⟨(k - 3) + (r.1 - 1), by omega⟩ := by
      dsimp only [idx]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hr0
    refine (hFsub (idx r)).trans ?_
    rw [hidx, region_of_ge x (by dsimp only; omega)]
    intro p hp
    have hmem := hp.2 ⟨j, hj⟩
    have hcut : j < (⟨(k - 3) + (r.1 - 1), by omega⟩ : Fin (2 * (k - 2))).1 - (k - 3) := by
      dsimp only
      omega
    rwa [ite_eq_left_iff.mpr fun h ↦ absurd hcut h] at hmem
  have hdisj_G : Pairwise (fun u v ↦ Disjoint (G u) (G v)) := by
    suffices hlt : ∀ {u v : Fin k}, u.1 < v.1 → Disjoint (G u) (G v) by
      intro u v huv
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with h | h
      · exact hlt h
      · exact (hlt h).symm
    intro u v huv
    rcases Nat.eq_zero_or_pos u.1 with hu0 | hupos
    · have hu_eq : u = 0 := Fin.ext hu0
      subst hu_eq
      by_cases hv1 : v.1 = 1
      · exact (disjoint_halfPos_halfNeg k x (k - 3)).symm.mono hG0_neg
          (hGr_pos (by omega) (by omega) (by omega))
      · exact (disjoint_halfPos_halfNeg k x 0).mono hG0_pos
          (hGr_neg (by omega) (by omega) (by omega))
    · exact (disjoint_halfPos_halfNeg k x (u.1 - 1)).mono
        (hGr_pos hupos (by omega) (by omega))
        (hGr_neg (by omega) (by omega) (by omega))
  have hinj : Function.Injective G := fun u v huv ↦ by
    by_contra hne
    obtain ⟨p, hp⟩ := hFne (idx u)
    exact Set.disjoint_left.mp (hdisj_G hne) hp (huv ▸ hp)
  refine ⟨G, fun r ↦ ⟨idx r, rfl⟩, (isCk_of_four_le_iff_add (by omega) G).mpr ⟨hinj, ?_⟩⟩
  suffices hord : ∀ {a b : Fin k}, a.1 < b.1 →
      Disjoint ({a, a + 1} : Finset (Fin k)) {b, b + 1} →
      Disjoint (convexHull ℝ (G a ∪ G (a + 1))) (convexHull ℝ (G b ∪ G (b + 1))) by
    intro a b hdisj
    have hab : a ≠ b := fun h ↦ by
      subst h
      exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a _)
        (Finset.mem_insert_self a _)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact hord hlt hdisj
    · exact (hord hgt hdisj.symm).symm
  intro a b hab_lt hdisj
  have ha_not_b1 : a ≠ b + 1 := fun h ↦
    Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
  have ha1_not_b : a + 1 ≠ b := fun h ↦
    Finset.disjoint_left.mp hdisj
      (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h.symm))
      (Finset.mem_insert_self b _)
  have hval_succ_of_lt : ∀ {u : Fin k}, u.1 < k - 1 → (u + 1).1 = u.1 + 1 := fun {u} hu ↦ by
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : u.1 + 1 < k)]
  have hval_succ_of_last : ∀ {u : Fin k}, u.1 = k - 1 → (u + 1).1 = 0 := fun {u} hu ↦ by
    simp [Fin.val_add, hu, show k - 1 + 1 = k by omega]
  rcases Nat.eq_zero_or_pos a.1 with ha0 | ha_pos
  · have ha_eq : a = 0 := Fin.ext ha0
    subst ha_eq
    have ha1_val : ((0 : Fin k) + 1).1 = 1 := hval_succ_of_lt (by omega)
    have hb_ne1 : b.1 ≠ 1 := fun h ↦ ha1_not_b (Fin.ext (by omega))
    have hb_lt_last : b.1 < k - 1 := by
      rcases eq_or_lt_of_le (by omega : b.1 ≤ k - 1) with hlast | hlt
      · exfalso
        exact ha_not_b1 (Fin.ext (hval_succ_of_last hlast).symm)
      · exact hlt
    have hb1_val : (b + 1).1 = b.1 + 1 := hval_succ_of_lt hb_lt_last
    exact disjoint_convexHull_union_of_opposite_halves
      (convex_halfPos k x 0) (convex_halfNeg k x 0) (disjoint_halfPos_halfNeg k x 0)
      hG0_pos
      (hGr_pos (by omega) (by omega) (by omega))
      (hGr_neg (by omega) (by omega) (by omega))
      (hGr_neg (by omega) (by omega) (by omega))
  · by_cases hb_last : b.1 = k - 1
    · have hb1_eq : b + 1 = 0 := Fin.ext (hval_succ_of_last hb_last)
      have ha_lt_km2 : a.1 < k - 2 := by
        rcases eq_or_lt_of_le (by omega : a.1 ≤ k - 2) with heq | hlt
        · exfalso
          have ha1_val := hval_succ_of_lt (by omega : a.1 < k - 1)
          exact ha1_not_b (Fin.ext (by omega))
        · exact hlt
      have ha1_val : (a + 1).1 = a.1 + 1 := hval_succ_of_lt (by omega)
      rw [hb1_eq]
      exact disjoint_convexHull_union_of_opposite_halves
        (convex_halfPos k x (k - 3)) (convex_halfNeg k x (k - 3))
        (disjoint_halfPos_halfNeg k x (k - 3))
        (hGr_pos ha_pos (by omega) (by omega))
        (hGr_pos (by omega) (by omega) (by omega))
        (hGr_neg (by omega) (by omega) (by omega))
        hG0_neg
    · have hb_le : b.1 ≤ k - 2 := by omega
      have ha1_val : (a + 1).1 = a.1 + 1 := hval_succ_of_lt (by omega)
      have hb1_val : (b + 1).1 = b.1 + 1 := hval_succ_of_lt (by omega)
      have hab_gap : a.1 + 2 ≤ b.1 := by
        by_contra hng
        exact ha1_not_b (Fin.ext (by omega))
      exact disjoint_convexHull_union_of_opposite_halves
        (convex_halfPos k x a.1) (convex_halfNeg k x a.1)
        (disjoint_halfPos_halfNeg k x a.1)
        (hGr_pos ha_pos (by omega) (by omega))
        (hGr_pos (by omega) (by omega) (by omega))
        (hGr_neg (by omega) (by omega) hab_gap)
        (hGr_neg (by omega) (by omega) (by omega))

/-- Non-vacuity witness for `extra_region` and `isCk_of_subset_regions`: for every `5 ≤ k`, the
uniform simplex point `x_I = 1 / (2 * (k - 2))` makes all `2 * (k - 2)` regions nonempty. -/
theorem exists_nonempty_regions {k : ℕ} (hk : 5 ≤ k) :
    ∃ x ∈ kkmSimplex (Fin (2 * (k - 2))), ∀ I : Fin (2 * (k - 2)), (region k x I).Nonempty := by
  set m : ℝ := (k : ℝ) - 2 with hm
  have hm3 : (3 : ℝ) ≤ m := by have : (5 : ℝ) ≤ k := Nat.cast_le.mpr hk; linarith
  have hk2 : ((k - 2 : ℕ) : ℝ) = m := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat, hm]
  let x : Fin (2 * (k - 2)) → ℝ := fun _ ↦ (1 : ℝ) / (2 * m)
  refine ⟨x, mem_kkmSimplex_iff.mpr ⟨fun _ ↦ div_nonneg zero_le_one (by linarith),
    by simp [x, Nat.cast_mul, hk2]; field_simp⟩, fun I ↦ ?_⟩
  have hcum : ∀ i ≤ 2 * (k - 2), cumSum k x i = (i : ℝ) / (2 * m) := fun i hi ↦ by
    induction i with | zero => simp | succ i ih =>
    rw [cumSum_succ x (by omega), ih (by omega)]; simp [x]; ring
  let p : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • circlePt ((I.1 + 1 / 2 : ℝ) / (2 * m))
  have hpB : p ∈ Metric.ball 0 1 := mem_ball_zero_iff.mpr <| by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_circlePt]; norm_num
  have hval : ∀ j < k - 2, chordVal (cumSum k x j) (cumSum k x (j + (k - 2))) p =
      -(1 / 2) * Real.cos (2 * Real.pi * (2 * ((I.1 : ℝ) - j) + 1 - m) / (4 * m)) := fun j hj ↦ by
    simp only [p, hcum j (by omega), hcum (j + (k - 2)) (by omega), chordVal_def, Nat.cast_add,
      hk2, real_inner_smul_left, inner_finTwo, circlePt_zero_coord, circlePt_one_coord]
    rw [show ((j : ℝ) + m) / (2 * m) - (j : ℝ) / (2 * m) = 1 / 2 by field_simp; ring,
      show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two, zero_sub,
      ← Real.cos_sub, neg_mul]
    congr 2; field_simp; ring
  have hcp : ∀ u : ℝ, -m < u → u < m → 0 < Real.cos (2 * Real.pi * u / (4 * m)) := fun u h1 h2 ↦
    Real.cos_pos_of_mem_Ioo ⟨(lt_div_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos]),
      (div_lt_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos])⟩
  have hcn : ∀ u : ℝ, m < u → u < 3 * m → Real.cos (2 * Real.pi * u / (4 * m)) < 0 := fun u h1 h2 ↦
    Real.cos_neg_of_pi_div_two_lt_of_lt
      ((lt_div_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos]))
      ((div_lt_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos]))
  have hpos : ∀ j < k - 2, j ≤ I.1 → I.1 < j + (k - 2) → p ∈ halfPos k x j :=
    fun j hj h1 h2 ↦ ⟨hpB, by
      have a1 : (j : ℝ) ≤ I.1 := Nat.cast_le.mpr h1
      have a2 := Nat.cast_le (α := ℝ).mpr h2; push_cast [hk2] at a2
      rw [hval j hj]; linarith [hcp (2 * ((I.1 : ℝ) - j) + 1 - m) (by linarith) (by linarith)]⟩
  have hneg : ∀ j < k - 2, I.1 < j ∨ j + (k - 2) ≤ I.1 → p ∈ halfNeg k x j :=
    fun j hj hord ↦ ⟨hpB, by
      rw [hval j hj]
      rcases hord with hIj | hjI
      · have a1 := Nat.cast_le (α := ℝ).mpr hIj; have a2 := Nat.cast_le (α := ℝ).mpr hj
        push_cast [hk2] at a1 a2
        rw [show 2 * Real.pi * (2 * ((I.1 : ℝ) - j) + 1 - m) / (4 * m) =
          -(2 * Real.pi * (-(2 * ((I.1 : ℝ) - j) + 1 - m)) / (4 * m)) by ring, Real.cos_neg]
        linarith [hcn (-(2 * ((I.1 : ℝ) - j) + 1 - m)) (by linarith) (by linarith)]
      · have a1 := Nat.cast_le (α := ℝ).mpr hjI; have a2 := Nat.cast_le (α := ℝ).mpr I.isLt
        push_cast [hk2] at a1 a2
        linarith [hcn (2 * ((I.1 : ℝ) - j) + 1 - m) (by linarith) (by linarith)]⟩
  refine ⟨p, ?_⟩; by_cases hI : I.1 < k - 3
  · exact (region_of_lt x hI).symm ▸
      ⟨hpos I.1 (by omega) le_rfl (by omega), hneg (I.1 + 1) (by omega) (Or.inl (by omega))⟩
  · exact (region_of_ge x (not_lt.mp hI)).symm ▸ ⟨hpB, fun j ↦ by
      split_ifs; · exact hneg j.1 j.isLt (Or.inr (by omega))
      exact hpos j.1 j.isLt (by omega) (by omega)⟩

end Papers.arxiv_2204_10490
