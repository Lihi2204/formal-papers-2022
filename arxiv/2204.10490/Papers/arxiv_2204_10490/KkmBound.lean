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

public import PaperLib.Topology.FixedPoint.ColorfulKKM
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2204_10490.Defs
public import Papers.arxiv_2204_10490.Regions

import Papers.arxiv_2204_10490.CircleGeometry

/-!
# Open KKM Theorem and the $k - 2$ Line-Piercing Bound on the Open Unit Disk

This module proves the open-cover Knaster–Kuratowski–Mazurkiewicz (KKM) theorem from Gale's
colorful KKM theorem, establishes the $k = 4$ quadrant witness construction on the open unit disk,
and derives the general $k - 2$ line-piercing upper bound for $C(k)$-free families of compact
convex sets inside `Metric.ball 0 1` (`4 ≤ k`) from Section 1 and Section 3 of Daniel McGinnis,
"Piercing families of convex sets in the plane that avoid a certain subfamily with lines"
(`arXiv:2204.10490v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_10490.basis_mem_simplicialFace_iff`,
  `Papers.arxiv_2204_10490.open_kkm_theorem`,
  `Papers.arxiv_2204_10490.open_kkm_theorem_simplex`: open-cover KKM theorems on
  `kkmSimplex (Fin n)`.
- `Papers.arxiv_2204_10490.region_four_eq_empty_of_coord_eq_zero`,
  `Papers.arxiv_2204_10490.covers_four`,
  `Papers.arxiv_2204_10490.isCk_four_of_subset_regions`,
  `Papers.arxiv_2204_10490.exists_quadrant_witnesses_of_not_isPiercedByLines_two_ball`:
  the $k = 4$ KKM open-disk quadrant witness construction and $C(4)$ extraction.
- `Papers.arxiv_2204_10490.isPiercedByLines_sub_two_of_isCkFree_ball`: the $(k - 2)$-line
  piercing upper bound for every $C(k)$-free family (`4 ≤ k`) of nonempty compact convex sets
  contained in `Metric.ball 0 1`.

## Source correspondence

- `main.tex:257-260`: `basis_mem_simplicialFace_iff`, `open_kkm_theorem`,
  `open_kkm_theorem_simplex`.
- `main.tex:154`: `region_four_eq_empty_of_coord_eq_zero`, `covers_four`,
  `isCk_four_of_subset_regions`, `exists_quadrant_witnesses_of_not_isPiercedByLines_two_ball`.
- `main.tex:154, 292-302`: `isPiercedByLines_sub_two_of_isCkFree_ball`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_10490

open Metric Set
open scoped RealInnerProductSpace

/-! ### 1. Open KKM Theorem -/

/-- A standard basis vector `Pi.single j 1` belongs to `simplicialFace ι I` iff `j ∈ I`. -/
lemma basis_mem_simplicialFace_iff {ι : Type*} [DecidableEq ι]
    {I : Set ι} {j : ι} :
    Pi.single j (1 : ℝ) ∈ simplicialFace ι I ↔ j ∈ I := by
  constructor
  · intro hj
    by_contra hjI
    let S : Set (ι → ℝ) := {y | y j = 0}
    have hS_conv : Convex ℝ S := fun u hu v hv a b _ _ _ ↦ by
      change a * u j + b * v j = 0
      change u j = 0 at hu
      change v j = 0 at hv
      rw [hu, hv, mul_zero, mul_zero, add_zero]
    have hsub : (fun i : ι ↦ Pi.single i (1 : ℝ)) '' I ⊆ S := by
      rintro _ ⟨i, hiI, rfl⟩
      exact Pi.single_eq_of_ne (fun hji ↦ hjI (by subst hji; exact hiI)) _
    have hmem : Pi.single j (1 : ℝ) ∈ S := convexHull_min hsub hS_conv hj
    simp [S] at hmem
  · exact single_mem_simplicialFace

/-- Open-cover KKM theorem in vertex-membership form on `kkmSimplex (Fin n)`: if open sets
`A 0, ..., A (n - 1)` cover every simplicial face `simplicialFace (Fin n) I` by the `A j` whose
vertices `Pi.single j 1` lie in that face, then `kkmSimplex (Fin n) ∩ ⋂ j, A j` is nonempty. -/
theorem open_kkm_theorem {n : ℕ} [NeZero n] {A : Fin n → Set (Fin n → ℝ)}
    (hopen : ∀ j, IsOpen (A j))
    (hcover : ∀ I : Set (Fin n),
      simplicialFace (Fin n) I ⊆
        ⋃ j ∈ {j : Fin n | Pi.single j (1 : ℝ) ∈ simplicialFace (Fin n) I}, A j) :
    (kkmSimplex (Fin n) ∩ ⋂ j, A j).Nonempty := by
  have hcover' : ∀ I : Set (Fin n), simplicialFace (Fin n) I ⊆ ⋃ j ∈ I, A j := fun I x hx ↦ by
    have hmem := hcover I hx
    rw [Set.mem_iUnion₂] at hmem ⊢
    rcases hmem with ⟨j, hj, hjA⟩
    exact ⟨j, basis_mem_simplicialFace_iff.mp hj, hjA⟩
  rw [Set.inter_comm]
  exact gale_kkm_open_of_colorful (fun j ↦ (hopen j).preimage continuous_subtype_val) hcover'

/-- Open-cover KKM theorem in index-set form on `kkmSimplex (Fin n)`. -/
theorem open_kkm_theorem_simplex {n : ℕ} [NeZero n] {A : Fin n → Set (Fin n → ℝ)}
    (hopen : ∀ j, IsOpen (A j))
    (hcover : ∀ I : Set (Fin n), simplicialFace (Fin n) I ⊆ ⋃ j ∈ I, A j) :
    (kkmSimplex (Fin n) ∩ ⋂ j, A j).Nonempty := by
  rw [Set.inter_comm]
  exact gale_kkm_open_of_colorful (fun j ↦ (hopen j).preimage continuous_subtype_val) hcover

/-! ### 2. The $k = 4$ quadrant upper bound on the open unit ball -/

private lemma chordVal_self_pos_of_ball (α : ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Metric.ball 0 1) : 0 < chordVal α α p := by
  rw [mem_ball_zero_iff] at hp
  rw [chordVal_def, sub_self, mul_zero, Real.cos_zero]
  have hle : ⟪p, circlePt ((α + α) / 2)⟫ ≤ ‖p‖ := by
    calc
      ⟪p, circlePt ((α + α) / 2)⟫ ≤ ‖p‖ * ‖circlePt ((α + α) / 2)‖ := real_inner_le_norm p _
      _ = ‖p‖ := by rw [norm_circlePt, mul_one]
  linarith

private lemma not_chordVal_neg_of_cyclic {α β γ : ℝ} (hαβ : α ≤ β) (hβγ : β ≤ γ)
    (hγα : γ ≤ α + 1) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Metric.ball 0 1)
    (h1 : chordVal α β p < 0) (h2 : chordVal β γ p < 0) : False := by
  rcases eq_or_lt_of_le hαβ with rfl | hαβ_lt
  · exact absurd h1 (not_lt.mpr (chordVal_self_pos_of_ball α hp).le)
  · rcases eq_or_lt_of_le hβγ with rfl | hβγ_lt
    · exact absurd h2 (not_lt.mpr (chordVal_self_pos_of_ball β hp).le)
    · rcases eq_or_lt_of_le hγα with rfl | hγα_lt
      · have hc := chordVal_compl α β p
        linarith
      · have hs1 : 0 < Real.sin (Real.pi * (β - α)) :=
          Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith))
            (by nlinarith [Real.pi_pos])
        have hs2 : 0 < Real.sin (Real.pi * (γ - β)) :=
          Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith))
            (by nlinarith [Real.pi_pos])
        have hs3 : 0 < Real.sin (Real.pi * (γ - α)) :=
          Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith))
            (by nlinarith [Real.pi_pos])
        have hdir :
            Real.sin (Real.pi * (γ - β)) • circlePt ((α + β) / 2) +
                Real.sin (Real.pi * (β - α)) • circlePt ((β + γ) / 2) =
              Real.sin (Real.pi * (γ - α)) • circlePt β := by
          have hsum : Real.pi * (γ - α) = Real.pi * (β - α) + Real.pi * (γ - β) := by ring
          have ha1 : 2 * Real.pi * ((α + β) / 2) = 2 * Real.pi * β - Real.pi * (β - α) := by
            ring
          have ha2 : 2 * Real.pi * ((β + γ) / 2) = 2 * Real.pi * β + Real.pi * (γ - β) := by
            ring
          ext i
          fin_cases i
          · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              circlePt_zero_coord]
            rw [ha1, ha2, hsum, Real.cos_sub, Real.cos_add, Real.sin_add]
            ring
          · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              circlePt_one_coord]
            rw [ha1, ha2, hsum, Real.sin_sub, Real.sin_add, Real.sin_add]
            ring
        have hcomb :
            Real.sin (Real.pi * (γ - β)) * chordVal α β p +
                Real.sin (Real.pi * (β - α)) * chordVal β γ p =
              Real.sin (Real.pi * (γ - α)) * (1 - ⟪p, circlePt β⟫) := by
          rw [chordVal_def, chordVal_def]
          have hcos :
              Real.sin (Real.pi * (γ - β)) * Real.cos (Real.pi * (β - α)) +
                  Real.sin (Real.pi * (β - α)) * Real.cos (Real.pi * (γ - β)) =
                Real.sin (Real.pi * (γ - α)) := by
            rw [show Real.pi * (γ - α) = Real.pi * (β - α) + Real.pi * (γ - β) by ring,
              Real.sin_add]
            ring
          have hin :
              Real.sin (Real.pi * (γ - β)) * ⟪p, circlePt ((α + β) / 2)⟫ +
                  Real.sin (Real.pi * (β - α)) * ⟪p, circlePt ((β + γ) / 2)⟫ =
                Real.sin (Real.pi * (γ - α)) * ⟪p, circlePt β⟫ := by
            calc
              Real.sin (Real.pi * (γ - β)) * ⟪p, circlePt ((α + β) / 2)⟫ +
                    Real.sin (Real.pi * (β - α)) * ⟪p, circlePt ((β + γ) / 2)⟫
                  = ⟪p, Real.sin (Real.pi * (γ - β)) • circlePt ((α + β) / 2) +
                      Real.sin (Real.pi * (β - α)) • circlePt ((β + γ) / 2)⟫ := by
                    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
              _ = ⟪p, Real.sin (Real.pi * (γ - α)) • circlePt β⟫ := by rw [hdir]
              _ = Real.sin (Real.pi * (γ - α)) * ⟪p, circlePt β⟫ :=
                  real_inner_smul_right _ _ _
          linear_combination hcos - hin
        have hp_lt : ⟪p, circlePt β⟫ < 1 := by
          rw [mem_ball_zero_iff] at hp
          have hle : ⟪p, circlePt β⟫ ≤ ‖p‖ := by
            calc
              ⟪p, circlePt β⟫ ≤ ‖p‖ * ‖circlePt β‖ := real_inner_le_norm p _
              _ = ‖p‖ := by rw [norm_circlePt, mul_one]
          linarith
        have hrhs : 0 < Real.sin (Real.pi * (γ - α)) * (1 - ⟪p, circlePt β⟫) :=
          mul_pos hs3 (by linarith)
        have hlhs :
            Real.sin (Real.pi * (γ - β)) * chordVal α β p +
              Real.sin (Real.pi * (β - α)) * chordVal β γ p < 0 := by
          nlinarith [mul_neg_of_pos_of_neg hs2 h1, mul_neg_of_pos_of_neg hs1 h2]
        linarith

private lemma region_four_zero (x : Fin (2 * (4 - 2)) → ℝ) :
    region 4 x 0 = halfPos 4 x 0 ∩ halfNeg 4 x 1 := by
  rw [region_of_lt x (by decide)]
  rfl

private lemma region_four_one (x : Fin (2 * (4 - 2)) → ℝ) :
    region 4 x 1 = halfPos 4 x 0 ∩ halfPos 4 x 1 := by
  rw [region_of_ge x (by decide)]
  ext p
  constructor
  · rintro ⟨_, hp⟩
    have h0 := hp 0
    have h1 := hp 1
    change (if (0 : ℕ) < 0 then p ∈ halfNeg 4 x 0 else p ∈ halfPos 4 x 0) at h0
    change (if (1 : ℕ) < 0 then p ∈ halfNeg 4 x 1 else p ∈ halfPos 4 x 1) at h1
    exact ⟨by simpa using h0, by simpa using h1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨(mem_halfPos_iff.mp h0).1, fun j ↦ ?_⟩
    fin_cases j
    · exact h0
    · exact h1

private lemma region_four_two (x : Fin (2 * (4 - 2)) → ℝ) :
    region 4 x 2 = halfNeg 4 x 0 ∩ halfPos 4 x 1 := by
  rw [region_of_ge x (by decide)]
  ext p
  constructor
  · rintro ⟨_, hp⟩
    have h0 := hp 0
    have h1 := hp 1
    change (if (0 : ℕ) < 1 then p ∈ halfNeg 4 x 0 else p ∈ halfPos 4 x 0) at h0
    change (if (1 : ℕ) < 1 then p ∈ halfNeg 4 x 1 else p ∈ halfPos 4 x 1) at h1
    exact ⟨by simpa using h0, by simpa using h1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨(mem_halfNeg_iff.mp h0).1, fun j ↦ ?_⟩
    fin_cases j
    · exact h0
    · exact h1

private lemma region_four_three (x : Fin (2 * (4 - 2)) → ℝ) :
    region 4 x 3 = halfNeg 4 x 0 ∩ halfNeg 4 x 1 := by
  rw [region_of_ge x (by decide)]
  ext p
  constructor
  · rintro ⟨_, hp⟩
    have h0 := hp 0
    have h1 := hp 1
    change (if (0 : ℕ) < 2 then p ∈ halfNeg 4 x 0 else p ∈ halfPos 4 x 0) at h0
    change (if (1 : ℕ) < 2 then p ∈ halfNeg 4 x 1 else p ∈ halfPos 4 x 1) at h1
    exact ⟨by simpa using h0, by simpa using h1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨(mem_halfNeg_iff.mp h0).1, fun j ↦ ?_⟩
    fin_cases j
    · exact h0
    · exact h1

/-- For `k = 4`, if `x ∈ kkmSimplex (Fin (2 * (4 - 2)))` has `x I = 0`, then
`region 4 x I = ∅`. -/
lemma region_four_eq_empty_of_coord_eq_zero {x : Fin (2 * (4 - 2)) → ℝ}
    (hx : x ∈ kkmSimplex (Fin (2 * (4 - 2)))) {I : Fin (2 * (4 - 2))} (hxI : x I = 0) :
    region 4 x I = ∅ := by
  have hs0 : cumSum 4 x 0 = 0 := cumSum_zero 4 x
  have hs4 : cumSum 4 x 4 = 1 := cumSum_two_mul_eq_one hx
  have hmono : Monotone (cumSum 4 x) := cumSum_mono hx
  have hnn : ∀ i, 0 ≤ cumSum 4 x i := cumSum_nonneg hx
  have hle1 : ∀ i, cumSum 4 x i ≤ 1 := cumSum_le_one hx
  have hs_eq : cumSum 4 x (I.1 + 1) = cumSum 4 x I.1 := by
    rw [cumSum_succ x I.isLt, hxI, add_zero]
  rw [Set.eq_empty_iff_forall_notMem]
  intro p hp
  fin_cases I
  · change cumSum 4 x 1 = cumSum 4 x 0 at hs_eq
    change p ∈ region 4 x 0 at hp
    rw [region_four_zero] at hp
    obtain ⟨hpB, hv0⟩ := mem_halfPos_iff.mp hp.1
    obtain ⟨-, hv1⟩ := mem_halfNeg_iff.mp hp.2
    rw [Nat.zero_add] at hv0
    rw [show (1 + (4 - 2) : ℕ) = 3 by rfl, hs_eq] at hv1
    have hv0' : chordVal (cumSum 4 x 0 + 1) (cumSum 4 x 2 + 1) p < 0 := by
      rwa [chordVal_add_one]
    have hv1' : chordVal (cumSum 4 x 3) (cumSum 4 x 0 + 1) p < 0 := by
      have hc := chordVal_compl (cumSum 4 x 0) (cumSum 4 x 3) p
      linarith
    exact not_chordVal_neg_of_cyclic
      (by linarith [hnn 0, hle1 3])
      (by linarith [hmono (by omega : 0 ≤ 2)])
      (by linarith [hmono (by omega : 2 ≤ 3)])
      hpB hv1' hv0'
  · change cumSum 4 x 2 = cumSum 4 x 1 at hs_eq
    change p ∈ region 4 x 1 at hp
    rw [region_four_one] at hp
    obtain ⟨hpB, hv0⟩ := mem_halfPos_iff.mp hp.1
    obtain ⟨-, hv1⟩ := mem_halfPos_iff.mp hp.2
    rw [Nat.zero_add, hs_eq] at hv0
    rw [show (1 + (4 - 2) : ℕ) = 3 by rfl] at hv1
    exact not_chordVal_neg_of_cyclic
      (hmono (by omega : 0 ≤ 1))
      (hmono (by omega : 1 ≤ 3))
      (by rw [hs0, zero_add]; exact hle1 3)
      hpB hv0 hv1
  · change cumSum 4 x 3 = cumSum 4 x 2 at hs_eq
    change p ∈ region 4 x 2 at hp
    rw [region_four_two] at hp
    obtain ⟨hpB, hv0⟩ := mem_halfNeg_iff.mp hp.1
    obtain ⟨-, hv1⟩ := mem_halfPos_iff.mp hp.2
    rw [Nat.zero_add] at hv0
    rw [show (1 + (4 - 2) : ℕ) = 3 by rfl, hs_eq] at hv1
    have hv0' : chordVal (cumSum 4 x 2) (cumSum 4 x 0 + 1) p < 0 := by
      have hc := chordVal_compl (cumSum 4 x 0) (cumSum 4 x 2) p
      linarith
    exact not_chordVal_neg_of_cyclic
      (hmono (by omega : 1 ≤ 2))
      (by linarith [hnn 0, hle1 2])
      (by linarith [hmono (by omega : 0 ≤ 1)])
      hpB hv1 hv0'
  · change cumSum 4 x 4 = cumSum 4 x 3 at hs_eq
    change p ∈ region 4 x 3 at hp
    rw [region_four_three] at hp
    obtain ⟨hpB, hv0⟩ := mem_halfNeg_iff.mp hp.1
    obtain ⟨-, hv1⟩ := mem_halfNeg_iff.mp hp.2
    rw [Nat.zero_add] at hv0
    rw [show (1 + (4 - 2) : ℕ) = 3 by rfl] at hv1
    have hs3 : cumSum 4 x 3 = cumSum 4 x 0 + 1 := by linarith
    have hv0' : chordVal (cumSum 4 x 2) (cumSum 4 x 0 + 1) p < 0 := by
      have hc := chordVal_compl (cumSum 4 x 0) (cumSum 4 x 2) p
      linarith
    have hv1' : chordVal (cumSum 4 x 0 + 1) (cumSum 4 x 1 + 1) p < 0 := by
      rw [hs3] at hv1
      have hc := chordVal_compl (cumSum 4 x 1) (cumSum 4 x 0 + 1) p
      linarith
    exact not_chordVal_neg_of_cyclic
      (by linarith [hnn 0, hle1 2])
      (by linarith [hmono (by omega : 0 ≤ 1)])
      (by linarith [hmono (by omega : 1 ≤ 2)])
      hpB hv0' hv1'

private lemma halfSide_of_disjoint_chord_four {x : Fin (2 * (4 - 2)) → ℝ}
    (hx : x ∈ kkmSimplex (Fin (2 * (4 - 2))))
    {F : Set (EuclideanSpace ℝ (Fin 2))} (hFconn : IsPreconnected F)
    (hFB : F ⊆ Metric.ball 0 1) {j : Fin (4 - 2)}
    (hdisj : Disjoint F (chord 4 x j.1)) :
    F ⊆ halfPos 4 x j.1 ∨ F ⊆ halfNeg 4 x j.1 := by
  have hj_lt : j.1 < 4 - 2 := j.isLt
  by_cases hne : pt 4 x j.1 = pt 4 x (j.1 + (4 - 2))
  · rw [pt_eq_circlePt_of_lt x (by omega), pt_eq_circlePt_of_lt x (by omega)] at hne
    have hle : cumSum 4 x j.1 ≤ cumSum 4 x (j.1 + (4 - 2)) := cumSum_mono hx (by omega)
    have hle1 : cumSum 4 x (j.1 + (4 - 2)) - cumSum 4 x j.1 ≤ 1 := by
      linarith [cumSum_nonneg hx j.1, cumSum_le_one hx (j.1 + (4 - 2))]
    rcases eq_or_lt_of_le hle1 with h1 | hlt1
    · left
      intro p hp
      rw [mem_halfPos_iff, show cumSum 4 x (j.1 + (4 - 2)) = cumSum 4 x j.1 + 1 by linarith]
      refine ⟨hFB hp, ?_⟩
      have hpos := chordVal_self_pos_of_ball (cumSum 4 x j.1) (hFB hp)
      have hc := chordVal_compl (cumSum 4 x j.1) (cumSum 4 x j.1) p
      linarith
    · right
      have heq := (circlePt_eq_iff_of_sub_lt_one hle hlt1).mp hne
      intro p hp
      rw [mem_halfNeg_iff, ← heq]
      exact ⟨hFB hp, chordVal_self_pos_of_ball _ (hFB hp)⟩
  · have hdisj' : Disjoint F (segment ℝ (pt 4 x j.1) (pt 4 x (j.1 + (4 - 2)))) := by
      rwa [← chord_def]
    have hconn := connected_subset_half_of_disjoint_segment
      (pt_mem_sphere 4 x j.1) (pt_mem_sphere 4 x (j.1 + (4 - 2))) hne hFconn hFB hdisj'
    rcases hconn with hL | hR
    · right
      rw [halfNeg_eq_ball_inter_openLeftHalf hx hj_lt hne]
      exact Set.subset_inter hFB hL
    · left
      rw [halfPos_eq_ball_inter_openRightHalf hx hj_lt hne]
      exact Set.subset_inter hFB hR

/-- For `k = 4`, any preconnected subset `F ⊆ Metric.ball 0 1` disjoint from both chords
`chord 4 x 0` and `chord 4 x 1` is contained in `region 4 x I` for some `I : Fin (2 * (4 - 2))`.
-/
lemma covers_four {x : Fin (2 * (4 - 2)) → ℝ} (hx : x ∈ kkmSimplex (Fin (2 * (4 - 2))))
    {F : Set (EuclideanSpace ℝ (Fin 2))} (hFconn : IsPreconnected F)
    (hFB : F ⊆ Metric.ball 0 1)
    (hdisj : ∀ j : Fin (4 - 2), Disjoint F (chord 4 x j.1)) :
    ∃ I : Fin (2 * (4 - 2)), F ⊆ region 4 x I := by
  rcases halfSide_of_disjoint_chord_four hx hFconn hFB (hdisj 0) with h0pos | h0neg <;>
    rcases halfSide_of_disjoint_chord_four hx hFconn hFB (hdisj 1) with h1pos | h1neg
  · exact ⟨1, by rw [region_four_one]; exact Set.subset_inter h0pos h1pos⟩
  · exact ⟨0, by rw [region_four_zero]; exact Set.subset_inter h0pos h1neg⟩
  · exact ⟨2, by rw [region_four_two]; exact Set.subset_inter h0neg h1pos⟩
  · exact ⟨3, by rw [region_four_three]; exact Set.subset_inter h0neg h1neg⟩

/-- For `k = 4`, if each of the four regions `region 4 x I` contains a nonempty set `F I`, then
`F` forms a `C(4)` configuration (`IsCk 4 F`). -/
lemma isCk_four_of_subset_regions {x : Fin (2 * (4 - 2)) → ℝ}
    {F : Fin (2 * (4 - 2)) → Set (EuclideanSpace ℝ (Fin 2))}
    (hFne : ∀ I, (F I).Nonempty) (hFsub : ∀ I, F I ⊆ region 4 x I) :
    IsCk 4 F := by
  have hF0_pos : F 0 ⊆ halfPos 4 x 0 :=
    (hFsub 0).trans (by rw [region_four_zero]; exact Set.inter_subset_left)
  have hF0_neg : F 0 ⊆ halfNeg 4 x 1 :=
    (hFsub 0).trans (by rw [region_four_zero]; exact Set.inter_subset_right)
  have hF1_pos0 : F 1 ⊆ halfPos 4 x 0 :=
    (hFsub 1).trans (by rw [region_four_one]; exact Set.inter_subset_left)
  have hF1_pos1 : F 1 ⊆ halfPos 4 x 1 :=
    (hFsub 1).trans (by rw [region_four_one]; exact Set.inter_subset_right)
  have hF2_neg0 : F 2 ⊆ halfNeg 4 x 0 :=
    (hFsub 2).trans (by rw [region_four_two]; exact Set.inter_subset_left)
  have hF2_pos1 : F 2 ⊆ halfPos 4 x 1 :=
    (hFsub 2).trans (by rw [region_four_two]; exact Set.inter_subset_right)
  have hF3_neg0 : F 3 ⊆ halfNeg 4 x 0 :=
    (hFsub 3).trans (by rw [region_four_three]; exact Set.inter_subset_left)
  have hF3_neg1 : F 3 ⊆ halfNeg 4 x 1 :=
    (hFsub 3).trans (by rw [region_four_three]; exact Set.inter_subset_right)
  have hdisj : Pairwise (fun i j : Fin (2 * (4 - 2)) ↦ Disjoint (F i) (F j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact (disjoint_halfPos_halfNeg 4 x 1).symm.mono hF0_neg hF1_pos1
      | exact (disjoint_halfPos_halfNeg 4 x 0).mono hF0_pos hF2_neg0
      | exact (disjoint_halfPos_halfNeg 4 x 0).mono hF0_pos hF3_neg0
      | exact (disjoint_halfPos_halfNeg 4 x 1).mono hF1_pos1 hF0_neg
      | exact (disjoint_halfPos_halfNeg 4 x 0).mono hF1_pos0 hF2_neg0
      | exact (disjoint_halfPos_halfNeg 4 x 0).mono hF1_pos0 hF3_neg0
      | exact (disjoint_halfPos_halfNeg 4 x 0).symm.mono hF2_neg0 hF0_pos
      | exact (disjoint_halfPos_halfNeg 4 x 0).symm.mono hF2_neg0 hF1_pos0
      | exact (disjoint_halfPos_halfNeg 4 x 1).mono hF2_pos1 hF3_neg1
      | exact (disjoint_halfPos_halfNeg 4 x 0).symm.mono hF3_neg0 hF0_pos
      | exact (disjoint_halfPos_halfNeg 4 x 0).symm.mono hF3_neg0 hF1_pos0
      | exact (disjoint_halfPos_halfNeg 4 x 1).symm.mono hF3_neg1 hF2_pos1
  have hinj : Function.Injective F := fun i j hij ↦ by
    by_contra hne
    obtain ⟨p, hp⟩ := hFne i
    exact Set.disjoint_left.mp (hdisj hne) hp (hij ▸ hp)
  have hcases : ∀ a b : Fin 4, Disjoint ({a, a + 1} : Finset (Fin 4)) {b, b + 1} →
      (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) := by
    decide
  refine (isCk_of_four_le_iff_add (by decide : 4 ≤ 4) F).mpr ⟨hinj, ?_⟩
  intro i j hdisj_idx
  rcases hcases i j hdisj_idx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact disjoint_convexHull_union_of_opposite_halves
      (convex_halfPos 4 x 0) (convex_halfNeg 4 x 0) (disjoint_halfPos_halfNeg 4 x 0)
      hF0_pos hF1_pos0 hF2_neg0 hF3_neg0
  · exact (disjoint_convexHull_union_of_opposite_halves
      (convex_halfPos 4 x 0) (convex_halfNeg 4 x 0) (disjoint_halfPos_halfNeg 4 x 0)
      hF0_pos hF1_pos0 hF2_neg0 hF3_neg0).symm
  · exact disjoint_convexHull_union_of_opposite_halves
      (convex_halfPos 4 x 1) (convex_halfNeg 4 x 1) (disjoint_halfPos_halfNeg 4 x 1)
      hF1_pos1 hF2_pos1 hF3_neg1 hF0_neg
  · exact (disjoint_convexHull_union_of_opposite_halves
      (convex_halfPos 4 x 1) (convex_halfNeg 4 x 1) (disjoint_halfPos_halfNeg 4 x 1)
      hF1_pos1 hF2_pos1 hF3_neg1 hF0_neg).symm

/-- If a family `ℱ` of nonempty compact convex subsets of `Metric.ball 0 1` cannot be pierced by
`2` lines, then there is a KKM simplex point `x` whose two chord lines are non-parallel and
intersect inside `Metric.ball 0 1`, and four sets `F 0, F 1, F 2, F 3 ∈ ℱ` lying in the four open
quadrant regions `region 4 x i` and forming a `C(4)` configuration. -/
theorem exists_quadrant_witnesses_of_not_isPiercedByLines_two_ball
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (hℱ : ∀ F ∈ ℱ, IsCompact F ∧ Convex ℝ F ∧ F.Nonempty ∧ F ⊆ Metric.ball 0 1)
    (hnot : ¬ IsPiercedByLines 2 ℱ) :
    ∃ (x : Fin (2 * (4 - 2)) → ℝ) (F : Fin 4 → Set (EuclideanSpace ℝ (Fin 2))),
      x ∈ kkmSimplex (Fin (2 * (4 - 2))) ∧
        (∀ i, F i ∈ ℱ) ∧
        (∀ i, F i ⊆ region 4 x i) ∧
        pt 4 x 0 ≠ pt 4 x 2 ∧
        pt 4 x 1 ≠ pt 4 x 3 ∧
        (lineThrough (pt 4 x 0) (pt 4 x 2)).direction ≠
          (lineThrough (pt 4 x 1) (pt 4 x 3)).direction ∧
        ((lineThrough (pt 4 x 0) (pt 4 x 2) : Set (EuclideanSpace ℝ (Fin 2))) ∩
          (lineThrough (pt 4 x 1) (pt 4 x 3) : Set (EuclideanSpace ℝ (Fin 2))) ∩
          Metric.ball 0 1).Nonempty ∧
        IsCk 4 F := by
  classical
  let A : Fin (2 * (4 - 2)) → Set (Fin (2 * (4 - 2)) → ℝ) :=
    fun I ↦ {x | ∃ F ∈ ℱ, F ⊆ region 4 x I}
  have hopen : ∀ I, IsOpen (A I) := fun I ↦
    isOpen_setOf_exists_subset_region (fun F hF ↦ (hℱ F hF).1) 4 I
  have hcover : ∀ I : Set (Fin (2 * (4 - 2))),
      simplicialFace (Fin (2 * (4 - 2))) I ⊆ ⋃ j ∈ I, A j := by
    intro I x hx_face
    have hx : x ∈ kkmSimplex (Fin (2 * (4 - 2))) :=
      simplicialFace_subset_kkmSimplex _ I hx_face
    have hnot_all : ¬ ∀ F ∈ ℱ, ∃ j : Fin (4 - 2), (F ∩ chord 4 x j.1).Nonempty := fun hp ↦
      hnot (isPiercedByLines_of_forall_inter_chord (fun F hF ↦ (hℱ F hF).2.2.2) hp)
    push Not at hnot_all
    obtain ⟨F₀, hF₀ℱ, hF₀_disj⟩ := hnot_all
    have hF₀_disj' : ∀ j : Fin (4 - 2), Disjoint F₀ (chord 4 x j.1) := fun j ↦
      Set.disjoint_iff_inter_eq_empty.mpr (hF₀_disj j)
    obtain ⟨J, hFJ⟩ := covers_four hx (hℱ F₀ hF₀ℱ).2.1.isPreconnected (hℱ F₀ hF₀ℱ).2.2.2 hF₀_disj'
    have hJI : J ∈ I := by
      by_contra hJnI
      have hxJ : x J = 0 := (mem_simplicialFace_iff.mp hx_face).2.2 J hJnI
      have hemp : region 4 x J = ∅ := region_four_eq_empty_of_coord_eq_zero hx hxJ
      rw [hemp, Set.subset_empty_iff] at hFJ
      exact (hℱ F₀ hF₀ℱ).2.2.1.ne_empty hFJ
    exact Set.mem_iUnion₂.mpr ⟨J, hJI, F₀, hF₀ℱ, hFJ⟩
  obtain ⟨x, hx, hxA⟩ := open_kkm_theorem_simplex hopen hcover
  simp only [Set.mem_iInter, A, Set.mem_ofPred_eq] at hxA
  choose F hFℱ hFsub using hxA
  have hFne : ∀ i, (F i).Nonempty := fun i ↦ (hℱ (F i) (hFℱ i)).2.2.1
  have hx_pos : ∀ i : Fin (2 * (4 - 2)), 0 < x i := fun i ↦ by
    rcases eq_or_lt_of_le ((mem_kkmSimplex_iff.mp hx).1 i) with h0 | hpos
    · exfalso
      have hemp := region_four_eq_empty_of_coord_eq_zero hx h0.symm
      exact (hFne i).ne_empty (Set.subset_empty_iff.mp ((hFsub i).trans hemp.subset))
    · exact hpos
  let s : ℕ → ℝ := cumSum 4 x
  have hs_lt : ∀ {a b : ℕ}, a < b → b ≤ 4 → s a < s b := fun hab hb ↦
    cumSum_lt_cumSum_of_pos hx_pos hab hb
  have hs0 : s 0 = 0 := cumSum_zero 4 x
  have hs4 : s 4 = 1 := cumSum_two_mul_eq_one hx
  have h01 : s 0 < s 1 := hs_lt (by omega) (by omega)
  have h12 : s 1 < s 2 := hs_lt (by omega) (by omega)
  have h23 : s 2 < s 3 := hs_lt (by omega) (by omega)
  have h34 : s 3 < s 0 + 1 := by rw [hs0, zero_add, ← hs4]; exact hs_lt (by omega) le_rfl
  have hpt0 : pt 4 x 0 = circlePt (s 0) := pt_eq_circlePt_of_lt x (by decide)
  have hpt1 : pt 4 x 1 = circlePt (s 1) := pt_eq_circlePt_of_lt x (by decide)
  have hpt2 : pt 4 x 2 = circlePt (s 2) := pt_eq_circlePt_of_lt x (by decide)
  have hpt3 : pt 4 x 3 = circlePt (s 3) := pt_eq_circlePt_of_lt x (by decide)
  have hne02 : pt 4 x 0 ≠ pt 4 x 2 := by
    rw [hpt0, hpt2]
    intro heq
    have := (circlePt_eq_iff_of_sub_lt_one (by linarith) (by linarith)).mp heq
    linarith
  have hne13 : pt 4 x 1 ≠ pt 4 x 3 := by
    rw [hpt1, hpt3]
    intro heq
    have := (circlePt_eq_iff_of_sub_lt_one (by linarith) (by linarith)).mp heq
    linarith
  obtain ⟨O, ⟨hO_seg0, hO_seg1⟩, hO_ball⟩ :=
    exists_mem_openSegment_inter_of_cyclic h01 h12 h23 h34
  have hO_line0 : O ∈ lineThrough (pt 4 x 0) (pt 4 x 2) := by
    rw [hpt0, hpt2]
    exact segment_subset_lineThrough _ _ (openSegment_subset_segment ℝ _ _ hO_seg0)
  have hO_line1 : O ∈ lineThrough (pt 4 x 1) (pt 4 x 3) := by
    rw [hpt1, hpt3]
    exact segment_subset_lineThrough _ _ (openSegment_subset_segment ℝ _ _ hO_seg1)
  have hdir_ne :
      (lineThrough (pt 4 x 0) (pt 4 x 2)).direction ≠
        (lineThrough (pt 4 x 1) (pt 4 x 3)).direction := by
    intro hdir
    have hpt1_vsub : pt 4 x 1 -ᵥ O ∈ (lineThrough (pt 4 x 1) (pt 4 x 3)).direction :=
      AffineSubspace.vsub_mem_direction (left_mem_lineThrough _ _) hO_line1
    rw [← hdir] at hpt1_vsub
    have hpt1_line0 : pt 4 x 1 ∈ lineThrough (pt 4 x 0) (pt 4 x 2) := by
      simpa using AffineSubspace.vadd_mem_of_mem_direction hpt1_vsub hO_line0
    rw [hpt0, hpt1, hpt2] at hpt1_line0
    have hcross0 :
        EuclideanGeometry.planarCross (circlePt (s 2) - circlePt (s 0))
          (circlePt (s 1) - circlePt (s 0)) = 0 :=
      (mem_lineThrough_iff_planarCross_eq_zero (by rwa [← hpt0, ← hpt2])).mp hpt1_line0
    have hright : circlePt (s 1) ∈ openRightHalf (circlePt (s 0)) (circlePt (s 2)) :=
      circlePt_mem_openRightHalf (by linarith) (by linarith) h01 h12
    rw [mem_openRightHalf_iff, hcross0] at hright
    exact lt_irrefl 0 hright
  exact ⟨x, F, hx, hFℱ, hFsub, hne02, hne13, hdir_ne, ⟨O, ⟨hO_line0, hO_line1⟩, hO_ball⟩,
    isCk_four_of_subset_regions hFne hFsub⟩

/-! ### 3. General open-disk $k - 2$ piercing upper bound (`4 ≤ k`) -/

/-- Any $C(k)$-free family (`4 ≤ k`) of nonempty compact convex sets inside `Metric.ball 0 1`
can be pierced by `k - 2` lines. -/
theorem isPiercedByLines_sub_two_of_isCkFree_ball {k : ℕ} (hk : 4 ≤ k)
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (hcomp : ∀ F ∈ ℱ, IsCompact F) (hconv : ∀ F ∈ ℱ, Convex ℝ F)
    (hne : ∀ F ∈ ℱ, F.Nonempty) (hball : ∀ F ∈ ℱ, F ⊆ Metric.ball 0 1)
    (hfree : IsCkFree k ℱ) : IsPiercedByLines (k - 2) ℱ := by
  classical
  rw [isCkFree_def] at hfree
  by_contra hnot
  rcases eq_or_lt_of_le hk with rfl | hk5
  · obtain ⟨_, F, _, hFℱ, _, _, _, _, _, hCk⟩ :=
      exists_quadrant_witnesses_of_not_isPiercedByLines_two_ball
        (fun F hF ↦ ⟨hcomp F hF, hconv F hF, hne F hF, hball F hF⟩) hnot
    exact hfree ⟨F, hFℱ, hCk⟩
  · have : NeZero (2 * (k - 2)) := ⟨by omega⟩
    let A : Fin (2 * (k - 2)) → Set (Fin (2 * (k - 2)) → ℝ) :=
      fun I ↦ {x | ∃ F ∈ ℱ, F ⊆ region k x I}
    have hopen : ∀ I, IsOpen (A I) := fun I ↦
      isOpen_setOf_exists_subset_region hcomp k I
    have hcover : ∀ I : Set (Fin (2 * (k - 2))),
        simplicialFace (Fin (2 * (k - 2))) I ⊆ ⋃ j ∈ I, A j := by
      intro I x hx_face
      have hx : x ∈ kkmSimplex (Fin (2 * (k - 2))) :=
        simplicialFace_subset_kkmSimplex _ I hx_face
      have hnot_all : ¬ ∀ F ∈ ℱ, ∃ j : Fin (k - 2), (F ∩ chord k x j.1).Nonempty := fun hp ↦
        hnot (isPiercedByLines_of_forall_inter_chord hball hp)
      push Not at hnot_all
      obtain ⟨F₀, hF₀ℱ, hF₀_disj⟩ := hnot_all
      have hF₀_disj' : ∀ j : Fin (k - 2), Disjoint F₀ (chord k x j.1) := fun j ↦
        Set.disjoint_iff_inter_eq_empty.mpr (hF₀_disj j)
      obtain ⟨J, hFJ⟩ := covers (by omega : 5 ≤ k) hx (hconv F₀ hF₀ℱ).isPreconnected
        (hball F₀ hF₀ℱ) hF₀_disj'
      have hJI : J ∈ I := by
        by_contra hJnI
        have hxJ : x J = 0 := (mem_simplicialFace_iff.mp hx_face).2.2 J hJnI
        have hemp : region k x J = ∅ :=
          region_eq_empty_of_coord_eq_zero (by omega : 5 ≤ k) hx hxJ
        rw [hemp, Set.subset_empty_iff] at hFJ
        exact (hne F₀ hF₀ℱ).ne_empty hFJ
      exact Set.mem_iUnion₂.mpr ⟨J, hJI, F₀, hF₀ℱ, hFJ⟩
    obtain ⟨x, hx, hxA⟩ := open_kkm_theorem_simplex hopen hcover
    simp only [Set.mem_iInter, A, Set.mem_ofPred_eq] at hxA
    choose F hFℱ hFsub using hxA
    obtain ⟨G, hG_idx, hCk⟩ :=
      isCk_of_subset_regions (by omega : 5 ≤ k) hx (fun I ↦ hne (F I) (hFℱ I)) hFsub
    have hGℱ : ∀ r, G r ∈ ℱ := fun r ↦ by
      obtain ⟨I, hI⟩ := hG_idx r
      exact hI ▸ hFℱ I
    exact hfree ⟨G, hGℱ, hCk⟩

end Papers.arxiv_2204_10490
