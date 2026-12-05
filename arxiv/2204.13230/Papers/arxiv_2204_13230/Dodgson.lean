module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Saari, "Connecting Arrow's Theorem,
   voting theory, and the traveling salesperson problem", arXiv:2204.13230,
   https://arxiv.org/abs/2204.13230. Original paper copyright (c) 2022 Donald Saari, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13230.VotingBorda

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dodgson's Method, Committee Projections, and $n = 4$ Full-Dimensionality

This module formalizes Dodgson's Euclidean projection method for single winners and $k$-candidate
committees on $\mathbb{R}_A^{\binom{n}{2}}$, and proves full 6-dimensionality, eight sign
orthants, and cyclic witnesses inside the $n = 4$ Condorcet cone (contrasting with the
3-dimensional strongly transitive subspace $\mathbb{ST}_A^4$), under standard Lean axioms.
Ratliff's paradoxes on Dodgson winners, Kemeny rankings, and Dodgson committees are formalized in
`RatliffWinner.lean` and `RatliffCommittee.lean`.

## Main declarations

* `Papers.arxiv_2204_13230.condorcetClosureCone`, `Papers.arxiv_2204_13230.committeeOpenCone`,
  `Papers.arxiv_2204_13230.committeeCone`, `Papers.arxiv_2204_13230.projCommitteePoint`,
  `Papers.arxiv_2204_13230.dodgsonCommitteeSqDist`, `Papers.arxiv_2204_13230.dodgsonSqDist`:
  Condorcet and committee cones, closed-form Euclidean projection onto `committeeCone`, squared
  Euclidean projection distances, and strict open-orthant approximation.
* `Papers.arxiv_2204_13230.IsDodgsonWinner`, `Papers.arxiv_2204_13230.IsUniqueDodgsonWinner`,
  `Papers.arxiv_2204_13230.IsDodgsonCommittee`,
  `Papers.arxiv_2204_13230.IsUniqueDodgsonCommittee`:
  Dodgson winners and generalized Dodgson committees of size $k$, with existence and equivalence
  for $k = 1$.
* `Papers.arxiv_2204_13230.condorcetCenter4`,
  `Papers.arxiv_2204_13230.ball_subset_condorcetWinner4`,
  `Papers.arxiv_2204_13230.finrank_span_condorcetWinner4`,
  `Papers.arxiv_2204_13230.condorcetOrthant4`,
  `Papers.arxiv_2204_13230.condorcetCyclicWitness4`:
  full 6-dimensionality of the $n = 4$ Condorcet region, its 8 sign orthants, and a concrete
  integer-realizable Condorcet-winner vector containing a strict cycle on $\{1, 2, 3\}$.

## Source correspondence

* Section 2 (`main.tex`, `arXiv:2204.13230`, lines 181–186):
  - Dodgson's Euclidean projection and generalized committees: `condorcetClosureCone`,
    `committeeOpenCone`, `committeeCone`, `projCommitteePoint`, `dodgsonCommitteeSqDist`,
    `dodgsonSqDist`, `IsDodgsonWinner`, `IsDodgsonCommittee`.
  - Full $6$-dimensionality and $n = 4$ Condorcet orthants with cyclic behavior:
    `condorcetCenter4`, `ball_subset_condorcetWinner4`, `finrank_span_condorcetWinner4`,
    `condorcetOrthant4`, `condorcetOrthant4_injective`, `condorcetCyclicWitness4`,
    `condorcetCyclicWitness4_spec`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2204_13230

/-! ### 1. Dodgson Cones, Euclidean Projections, Winners, and Generalized Committees -/

/-- Closed cone in $\mathbb{R}_A^{\binom{n}{2}}$ where alternative `j` has non-negative
pairwise margin against every other alternative. -/
def condorcetClosureCone {n : ℕ} (j : Fin n) : Set (AsymPairSpace n) :=
  {c | ∀ k : Fin n, k ≠ j → 0 ≤ asymEntry c j k}

@[simp, grind =]
theorem mem_condorcetClosureCone_iff {n : ℕ} {j : Fin n} {c : AsymPairSpace n} :
    c ∈ condorcetClosureCone j ↔ ∀ k : Fin n, k ≠ j → 0 ≤ asymEntry c j k := by rfl

/-- Open cone in $\mathbb{R}_A^{\binom{n}{2}}$ where every member of committee `S` strictly beats
every non-member in pairwise comparisons. -/
def committeeOpenCone {n : ℕ} (S : Finset (Fin n)) : Set (AsymPairSpace n) :=
  {c | ∀ i ∈ S, ∀ j ∉ S, 0 < asymEntry c i j}

@[simp, grind =]
theorem mem_committeeOpenCone_iff {n : ℕ} {S : Finset (Fin n)} {c : AsymPairSpace n} :
    c ∈ committeeOpenCone S ↔ ∀ i ∈ S, ∀ j ∉ S, 0 < asymEntry c i j := by rfl

/-- Closed cone in $\mathbb{R}_A^{\binom{n}{2}}$ where every member of committee `S` has
non-negative pairwise margin over every non-member. -/
def committeeCone {n : ℕ} (S : Finset (Fin n)) : Set (AsymPairSpace n) :=
  {c | ∀ i ∈ S, ∀ j ∉ S, 0 ≤ asymEntry c i j}

@[simp, grind =]
theorem mem_committeeCone_iff {n : ℕ} {S : Finset (Fin n)} {c : AsymPairSpace n} :
    c ∈ committeeCone S ↔ ∀ i ∈ S, ∀ j ∉ S, 0 ≤ asymEntry c i j := by rfl

theorem condorcetClosureCone_eq_committeeCone_singleton {n : ℕ} (j : Fin n) :
    condorcetClosureCone j = committeeCone {j} := by
  ext c; simp [ne_comm]

theorem committeeOpenCone_subset_committeeCone {n : ℕ} (S : Finset (Fin n)) :
    committeeOpenCone S ⊆ committeeCone S :=
  fun _ hc i hi j hj => le_of_lt (hc i hi j hj)

private def projCommitteeFun {n : ℕ} (d : AsymPairSpace n) (S : Finset (Fin n))
    (i j : Fin n) : ℝ :=
  if i ∈ S ∧ j ∉ S then max 0 (asymEntry d i j)
  else if j ∈ S ∧ i ∉ S then -max 0 (asymEntry d j i)
  else asymEntry d i j

private theorem projCommitteeFun_swap {n : ℕ} (d : AsymPairSpace n) (S : Finset (Fin n))
    (i j : Fin n) : projCommitteeFun d S j i = -projCommitteeFun d S i j := by
  dsimp only [projCommitteeFun]
  split_ifs <;> first | tauto | exact asymEntry_swap d i j | ring

/-- Nearest point in `committeeCone S` to `d` with respect to the Euclidean norm on
$\mathbb{R}_A^{\binom{n}{2}}$. -/
def projCommitteePoint {n : ℕ} (d : AsymPairSpace n) (S : Finset (Fin n)) : AsymPairSpace n :=
  ofSkewFun (projCommitteeFun d S) (projCommitteeFun_swap d S)

@[grind =]
theorem asymEntry_projCommitteePoint {n : ℕ} (d : AsymPairSpace n) (S : Finset (Fin n))
    (i j : Fin n) :
    asymEntry (projCommitteePoint d S) i j =
      if i ∈ S ∧ j ∉ S then max 0 (asymEntry d i j)
      else if j ∈ S ∧ i ∉ S then -max 0 (asymEntry d j i)
      else asymEntry d i j :=
  asymEntry_ofSkewFun _ _ i j

@[simp, grind =]
theorem asymEntry_projCommitteePoint_mem_not_mem {n : ℕ} (d : AsymPairSpace n)
    {S : Finset (Fin n)} {i j : Fin n} (hi : i ∈ S) (hj : j ∉ S) :
    asymEntry (projCommitteePoint d S) i j = max 0 (asymEntry d i j) := by
  rw [asymEntry_projCommitteePoint, ite_eq_left_iff.mpr fun h => False.elim (h ⟨hi, hj⟩)]

theorem projCommitteePoint_mem_committeeCone {n : ℕ} (d : AsymPairSpace n)
    (S : Finset (Fin n)) : projCommitteePoint d S ∈ committeeCone S := by
  intro i hi j hj
  rw [asymEntry_projCommitteePoint_mem_not_mem d hi hj]
  exact le_max_left 0 _

/-- Squared Euclidean distance from `d` to the committee cone `committeeCone S`, given by
$\sum_{i \in S} \sum_{j \notin S} \max(0, -d_{i, j})^2$. -/
def dodgsonCommitteeSqDist {n : ℕ} (d : AsymPairSpace n) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, (max 0 (-asymEntry d i j)) ^ 2

theorem dodgsonCommitteeSqDist_def {n : ℕ} (d : AsymPairSpace n) (S : Finset (Fin n)) :
    dodgsonCommitteeSqDist d S =
      ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, (max 0 (-asymEntry d i j)) ^ 2 := by rfl

theorem dodgsonCommitteeSqDist_nonneg {n : ℕ} (d : AsymPairSpace n) (S : Finset (Fin n)) :
    0 ≤ dodgsonCommitteeSqDist d S := by
  rw [dodgsonCommitteeSqDist_def]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem dodgsonCommitteeSqDist_eq_zero_iff {n : ℕ} (d : AsymPairSpace n) (S : Finset (Fin n)) :
    dodgsonCommitteeSqDist d S = 0 ↔ d ∈ committeeCone S := by
  rw [dodgsonCommitteeSqDist_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  constructor
  · intro h i hi j hj
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp (h i hi) j
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)
    linarith [le_max_right (0 : ℝ) (-asymEntry d i j), sq_eq_zero_iff.mp h0]
  · intro hc i hi
    refine Finset.sum_eq_zero fun j hj => ?_
    have hge : 0 ≤ asymEntry d i j := hc i hi j (Finset.mem_sdiff.mp hj).2
    rw [max_eq_left (by linarith : -asymEntry d i j ≤ 0), sq, mul_zero]

private theorem norm_sub_sq_split {n : ℕ} (d c : AsymPairSpace n) (S : Finset (Fin n)) :
    ‖d - c‖ ^ 2 =
      (∑ i ∈ S, ∑ j ∈ Finset.univ \ S, (asymEntry d i j - asymEntry c i j) ^ 2) +
        (1 / 2 : ℝ) *
          ((∑ i ∈ S, ∑ j ∈ S, (asymEntry d i j - asymEntry c i j) ^ 2) +
            (∑ i ∈ Finset.univ \ S, ∑ j ∈ Finset.univ \ S,
              (asymEntry d i j - asymEntry c i j) ^ 2)) := by
  have hnorm : ‖d - c‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (asymEntry d i j - asymEntry c i j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_asymPairSpace_eq_half_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [asymEntry_sub]; ring
  have hsplit : ∀ f : Fin n → ℝ,
      ∑ x : Fin n, f x = (∑ x ∈ S, f x) + ∑ x ∈ Finset.univ \ S, f x := fun f => by
    rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
  have hswap_sum :
      (∑ i ∈ Finset.univ \ S, ∑ j ∈ S, (asymEntry d i j - asymEntry c i j) ^ 2) =
        ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, (asymEntry d i j - asymEntry c i j) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [asymEntry_swap d j i, asymEntry_swap c j i]; ring
  rw [hnorm, hsplit (fun i => ∑ j : Fin n, (asymEntry d i j - asymEntry c i j) ^ 2)]
  simp_rw [hsplit (fun j => (asymEntry d _ j - asymEntry c _ j) ^ 2), Finset.sum_add_distrib]
  rw [hswap_sum]; ring

/-- `projCommitteePoint d S` achieves the exact squared Euclidean distance
`dodgsonCommitteeSqDist d S`. -/
theorem norm_sub_projCommitteePoint_sq {n : ℕ} (d : AsymPairSpace n) (S : Finset (Fin n)) :
    ‖d - projCommitteePoint d S‖ ^ 2 = dodgsonCommitteeSqDist d S := by
  rw [norm_sub_sq_split d (projCommitteePoint d S) S, dodgsonCommitteeSqDist_def]
  have h1 : ∀ i ∈ S, ∀ j ∈ S,
      (asymEntry d i j - asymEntry (projCommitteePoint d S) i j) ^ 2 = 0 := fun i hi j hj => by
    rw [asymEntry_projCommitteePoint, ite_eq_right_iff.mpr fun h => absurd hj h.2,
      ite_eq_right_iff.mpr fun h => absurd hi h.2, sub_self, sq, mul_zero]
  have h2 : ∀ i ∈ Finset.univ \ S, ∀ j ∈ Finset.univ \ S,
      (asymEntry d i j - asymEntry (projCommitteePoint d S) i j) ^ 2 = 0 := fun i hi j hj => by
    rw [asymEntry_projCommitteePoint,
      ite_eq_right_iff.mpr fun h => absurd h.1 (Finset.mem_sdiff.mp hi).2,
      ite_eq_right_iff.mpr fun h => absurd h.1 (Finset.mem_sdiff.mp hj).2, sub_self, sq, mul_zero]
  rw [Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => h1 i hi j hj,
    Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => h2 i hi j hj,
    add_zero, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [asymEntry_projCommitteePoint_mem_not_mem d hi (Finset.mem_sdiff.mp hj).2]
  rcases le_total 0 (asymEntry d i j) with hge | hle
  · rw [max_eq_right hge, max_eq_left (by linarith), sub_self]
  · rw [max_eq_left hle, max_eq_right (by linarith), sub_zero]; ring

/-- Every point `c ∈ committeeCone S` is at squared Euclidean distance at least
`dodgsonCommitteeSqDist d S` from `d`. -/
theorem dodgsonCommitteeSqDist_le_norm_sub_sq {n : ℕ} (d : AsymPairSpace n)
    {S : Finset (Fin n)} {c : AsymPairSpace n} (hc : c ∈ committeeCone S) :
    dodgsonCommitteeSqDist d S ≤ ‖d - c‖ ^ 2 := by
  rw [norm_sub_sq_split d c S, dodgsonCommitteeSqDist_def]
  have hextra : 0 ≤ (1 / 2 : ℝ) *
      ((∑ i ∈ S, ∑ j ∈ S, (asymEntry d i j - asymEntry c i j) ^ 2) +
        (∑ i ∈ Finset.univ \ S, ∑ j ∈ Finset.univ \ S,
          (asymEntry d i j - asymEntry c i j) ^ 2)) :=
    mul_nonneg (by norm_num) (add_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hmain : (∑ i ∈ S, ∑ j ∈ Finset.univ \ S, (max 0 (-asymEntry d i j)) ^ 2) ≤
      ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, (asymEntry d i j - asymEntry c i j) ^ 2 := by
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    have hc_ij : 0 ≤ asymEntry c i j := hc i hi j (Finset.mem_sdiff.mp hj).2
    rcases le_total 0 (asymEntry d i j) with hge | hle
    · rw [max_eq_left (by linarith : -asymEntry d i j ≤ 0), sq, zero_mul]
      exact sq_nonneg _
    · rw [max_eq_right (by linarith : 0 ≤ -asymEntry d i j)]
      nlinarith
  linarith

private def committeeStepVec {n : ℕ} (S : Finset (Fin n)) : AsymPairSpace n :=
  ofSkewFun (fun i j => if i ∈ S ∧ j ∉ S then 1 else if j ∈ S ∧ i ∉ S then -1 else 0)
    (fun i j => by by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj])

/-- Arbitrary-precision approximation of `dodgsonCommitteeSqDist d S` from inside the strict
open committee cone `committeeOpenCone S`. -/
theorem exists_mem_committeeOpenCone_norm_sub_sq_lt {n : ℕ} (d : AsymPairSpace n)
    (S : Finset (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c ∈ committeeOpenCone S, ‖d - c‖ ^ 2 < dodgsonCommitteeSqDist d S + ε := by
  let p := projCommitteePoint d S
  let u := committeeStepVec S
  let δ : ℝ := min 1 (ε / (4 * (‖d - p‖ * ‖u‖ + ‖u‖ ^ 2 + 1)))
  have hden : 0 < 4 * (‖d - p‖ * ‖u‖ + ‖u‖ ^ 2 + 1) := by
    have h1 := mul_nonneg (norm_nonneg (d - p)) (norm_nonneg u)
    have h2 := sq_nonneg ‖u‖
    linarith
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε hden)
  refine ⟨p + δ • u, fun i hi j hj => ?_, ?_⟩
  · have hu_ij : asymEntry u i j = 1 := by
      dsimp only [u, committeeStepVec]
      rw [asymEntry_ofSkewFun, ite_eq_left_iff.mpr fun h => False.elim (h ⟨hi, hj⟩)]
    rw [asymEntry_add, asymEntry_smul, asymEntry_projCommitteePoint_mem_not_mem d hi hj,
      hu_ij, mul_one]
    linarith [le_max_left (0 : ℝ) (asymEntry d i j)]
  · have htri : ‖d - (p + δ • u)‖ ≤ ‖d - p‖ + δ * ‖u‖ := by
      calc ‖d - (p + δ • u)‖ = ‖(d - p) - δ • u‖ := by abel_nf
        _ ≤ ‖d - p‖ + ‖δ • u‖ := norm_sub_le _ _
        _ = ‖d - p‖ + δ * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hnorm_p : ‖d - p‖ ^ 2 = dodgsonCommitteeSqDist d S := norm_sub_projCommitteePoint_sq d S
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_mul : δ * (2 * ‖d - p‖ * ‖u‖ + δ * ‖u‖ ^ 2) ≤
        δ * (2 * ‖d - p‖ * ‖u‖ + ‖u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖u‖]) (le_of_lt hδ_pos)
    have hbound : δ * (4 * (‖d - p‖ * ‖u‖ + ‖u‖ ^ 2 + 1)) ≤ ε :=
      (le_div_iff₀ hden).mp (min_le_right _ _)
    have h2 : 2 * ‖d - p‖ * ‖u‖ + ‖u‖ ^ 2 < 4 * (‖d - p‖ * ‖u‖ + ‖u‖ ^ 2 + 1) := by
      nlinarith [mul_nonneg (norm_nonneg (d - p)) (norm_nonneg u), sq_nonneg ‖u‖]
    have h3 : δ * (2 * ‖d - p‖ * ‖u‖ + ‖u‖ ^ 2) <
        δ * (4 * (‖d - p‖ * ‖u‖ + ‖u‖ ^ 2 + 1)) :=
      mul_lt_mul_of_pos_left h2 hδ_pos
    nlinarith [hsq, hnorm_p, hδ_mul, hbound, h3]

/-- Squared Euclidean distance from `d` to the Condorcet region for alternative `j`:
$\sum_{k \ne j} \max(0, -d_{j, k})^2$. -/
def dodgsonSqDist {n : ℕ} (d : AsymPairSpace n) (j : Fin n) : ℝ :=
  ∑ k ∈ Finset.univ.erase j, (max 0 (-asymEntry d j k)) ^ 2

theorem dodgsonSqDist_def {n : ℕ} (d : AsymPairSpace n) (j : Fin n) :
    dodgsonSqDist d j = ∑ k ∈ Finset.univ.erase j, (max 0 (-asymEntry d j k)) ^ 2 := by rfl

theorem dodgsonSqDist_eq_dodgsonCommitteeSqDist_singleton {n : ℕ} (d : AsymPairSpace n)
    (j : Fin n) : dodgsonSqDist d j = dodgsonCommitteeSqDist d {j} := by
  rw [dodgsonSqDist_def, dodgsonCommitteeSqDist_def, Finset.sum_singleton,
    Finset.sdiff_singleton_eq_erase]

theorem dodgsonSqDist_nonneg {n : ℕ} (d : AsymPairSpace n) (j : Fin n) :
    0 ≤ dodgsonSqDist d j := by
  rw [dodgsonSqDist_eq_dodgsonCommitteeSqDist_singleton]
  exact dodgsonCommitteeSqDist_nonneg d {j}

theorem dodgsonSqDist_eq_zero_iff {n : ℕ} (d : AsymPairSpace n) (j : Fin n) :
    dodgsonSqDist d j = 0 ↔ ∀ k : Fin n, k ≠ j → 0 ≤ asymEntry d j k := by
  rw [dodgsonSqDist_eq_dodgsonCommitteeSqDist_singleton, dodgsonCommitteeSqDist_eq_zero_iff,
    ← condorcetClosureCone_eq_committeeCone_singleton, mem_condorcetClosureCone_iff]

/-- A Condorcet winner has zero squared Euclidean distance to its Condorcet cone. -/
theorem dodgsonSqDist_eq_zero_of_isCondorcetWinner {n : ℕ} {d : AsymPairSpace n} {j : Fin n}
    (hj : IsCondorcetWinner d j) : dodgsonSqDist d j = 0 :=
  (dodgsonSqDist_eq_zero_iff d j).mpr fun k hk => le_of_lt ((isCondorcetWinner_def d j).mp hj k hk)

theorem dodgsonSqDist_le_norm_sub_sq {n : ℕ} (d : AsymPairSpace n) {j : Fin n}
    {c : AsymPairSpace n} (hc : c ∈ condorcetClosureCone j) :
    dodgsonSqDist d j ≤ ‖d - c‖ ^ 2 := by
  rw [dodgsonSqDist_eq_dodgsonCommitteeSqDist_singleton]
  rw [condorcetClosureCone_eq_committeeCone_singleton] at hc
  exact dodgsonCommitteeSqDist_le_norm_sub_sq d hc

theorem exists_mem_condorcetClosureCone_norm_sub_sq_eq {n : ℕ} (d : AsymPairSpace n)
    (j : Fin n) : ∃ c ∈ condorcetClosureCone j, ‖d - c‖ ^ 2 = dodgsonSqDist d j := by
  refine ⟨projCommitteePoint d {j}, ?_, ?_⟩
  · rw [condorcetClosureCone_eq_committeeCone_singleton]
    exact projCommitteePoint_mem_committeeCone d {j}
  · rw [dodgsonSqDist_eq_dodgsonCommitteeSqDist_singleton]
    exact norm_sub_projCommitteePoint_sq d {j}

theorem exists_isCondorcetWinner_norm_sub_sq_lt {n : ℕ} (d : AsymPairSpace n) (j : Fin n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : AsymPairSpace n, IsCondorcetWinner c j ∧ ‖d - c‖ ^ 2 < dodgsonSqDist d j + ε := by
  obtain ⟨c, hc, hlt⟩ := exists_mem_committeeOpenCone_norm_sub_sq_lt d {j} hε
  refine ⟨c, (isCondorcetWinner_def c j).mpr fun k hk =>
    hc j (Finset.mem_singleton_self j) k (Finset.notMem_singleton.mpr hk), ?_⟩
  rwa [dodgsonSqDist_eq_dodgsonCommitteeSqDist_singleton]

/-- Alternative `j` is a Dodgson winner for `d` if it minimizes `dodgsonSqDist d`. -/
def IsDodgsonWinner {n : ℕ} (d : AsymPairSpace n) (j : Fin n) : Prop :=
  ∀ k : Fin n, dodgsonSqDist d j ≤ dodgsonSqDist d k

theorem isDodgsonWinner_def {n : ℕ} (d : AsymPairSpace n) (j : Fin n) :
    IsDodgsonWinner d j ↔ ∀ k : Fin n, dodgsonSqDist d j ≤ dodgsonSqDist d k := by rfl

/-- Alternative `j` is the unique Dodgson winner for `d` if it strictly minimizes `dodgsonSqDist d`.
-/
def IsUniqueDodgsonWinner {n : ℕ} (d : AsymPairSpace n) (j : Fin n) : Prop :=
  ∀ k : Fin n, k ≠ j → dodgsonSqDist d j < dodgsonSqDist d k

theorem isUniqueDodgsonWinner_def {n : ℕ} (d : AsymPairSpace n) (j : Fin n) :
    IsUniqueDodgsonWinner d j ↔
      ∀ k : Fin n, k ≠ j → dodgsonSqDist d j < dodgsonSqDist d k := by rfl

theorem IsUniqueDodgsonWinner.isDodgsonWinner {n : ℕ} {d : AsymPairSpace n} {j : Fin n}
    (hj : IsUniqueDodgsonWinner d j) : IsDodgsonWinner d j := fun k => by
  by_cases hkj : k = j
  · subst hkj; exact le_rfl
  · exact le_of_lt (hj k hkj)

/-- Every Condorcet winner is the unique Dodgson winner. -/
theorem IsCondorcetWinner.isUniqueDodgsonWinner {n : ℕ} {d : AsymPairSpace n} {j : Fin n}
    (hj : IsCondorcetWinner d j) : IsUniqueDodgsonWinner d j := by
  intro k hkj
  rw [dodgsonSqDist_eq_zero_of_isCondorcetWinner hj, dodgsonSqDist_def]
  have hjmem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩
  have hpos : 0 < (max 0 (-asymEntry d k j)) ^ 2 := by
    have hjk := (isCondorcetWinner_def d j).mp hj k hkj
    have hkj_neg : asymEntry d k j < 0 := by rw [asymEntry_swap]; linarith
    rw [max_eq_right (by linarith : 0 ≤ -asymEntry d k j)]
    exact sq_pos_of_pos (by linarith)
  have hle : (max 0 (-asymEntry d k j)) ^ 2 ≤
      ∑ x ∈ Finset.univ.erase k, (max 0 (-asymEntry d k x)) ^ 2 :=
    Finset.single_le_sum (f := fun x => (max 0 (-asymEntry d k x)) ^ 2)
      (fun _ _ => sq_nonneg _) hjmem
  linarith

/-- Subset `S` of cardinality `k` is a generalized Dodgson committee if it minimizes
`dodgsonCommitteeSqDist d` among all size-`k` subsets. -/
def IsDodgsonCommittee {n : ℕ} (d : AsymPairSpace n) (k : ℕ) (S : Finset (Fin n)) : Prop :=
  S.card = k ∧
    ∀ T : Finset (Fin n), T.card = k → dodgsonCommitteeSqDist d S ≤ dodgsonCommitteeSqDist d T

theorem isDodgsonCommittee_def {n : ℕ} (d : AsymPairSpace n) (k : ℕ) (S : Finset (Fin n)) :
    IsDodgsonCommittee d k S ↔
      S.card = k ∧
        ∀ T : Finset (Fin n), T.card = k →
          dodgsonCommitteeSqDist d S ≤ dodgsonCommitteeSqDist d T := by rfl

/-- Subset `S` of cardinality `k` is the unique generalized Dodgson committee if it strictly
minimizes `dodgsonCommitteeSqDist d` among all size-`k` subsets. -/
def IsUniqueDodgsonCommittee {n : ℕ} (d : AsymPairSpace n) (k : ℕ) (S : Finset (Fin n)) :
    Prop :=
  S.card = k ∧
    ∀ T : Finset (Fin n), T.card = k → T ≠ S →
      dodgsonCommitteeSqDist d S < dodgsonCommitteeSqDist d T

theorem isUniqueDodgsonCommittee_def {n : ℕ} (d : AsymPairSpace n) (k : ℕ) (S : Finset (Fin n)) :
    IsUniqueDodgsonCommittee d k S ↔
      S.card = k ∧
        ∀ T : Finset (Fin n), T.card = k → T ≠ S →
          dodgsonCommitteeSqDist d S < dodgsonCommitteeSqDist d T := by rfl

theorem IsUniqueDodgsonCommittee.isDodgsonCommittee {n : ℕ} {d : AsymPairSpace n} {k : ℕ}
    {S : Finset (Fin n)} (hS : IsUniqueDodgsonCommittee d k S) : IsDodgsonCommittee d k S :=
  ⟨hS.1, fun T hT => by
    by_cases hTS : T = S
    · subst hTS; exact le_rfl
    · exact le_of_lt (hS.2 T hT hTS)⟩

/-- A single-candidate Dodgson committee coincides with a Dodgson winner. -/
theorem isDodgsonWinner_iff_isDodgsonCommittee_one {n : ℕ} (d : AsymPairSpace n) (j : Fin n) :
    IsDodgsonWinner d j ↔ IsDodgsonCommittee d 1 {j} := by
  refine ⟨fun hj => ⟨Finset.card_singleton j, fun T hT => ?_⟩, fun ⟨_, hS⟩ k => ?_⟩
  · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hT
    simpa [dodgsonSqDist_eq_dodgsonCommitteeSqDist_singleton] using hj k
  · simpa [dodgsonSqDist_eq_dodgsonCommitteeSqDist_singleton] using hS {k} (Finset.card_singleton k)

/-- A unique single-candidate Dodgson committee coincides with a unique Dodgson winner. -/
theorem isUniqueDodgsonWinner_iff_isUniqueDodgsonCommittee_one {n : ℕ} (d : AsymPairSpace n)
    (j : Fin n) : IsUniqueDodgsonWinner d j ↔ IsUniqueDodgsonCommittee d 1 {j} := by
  refine ⟨fun hj => ⟨Finset.card_singleton j, fun T hT hne => ?_⟩, fun ⟨_, hS⟩ k hne => ?_⟩
  · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hT
    have hkj : k ≠ j := fun h => hne (by subst h; rfl)
    simpa [dodgsonSqDist_eq_dodgsonCommitteeSqDist_singleton] using hj k hkj
  · have hsing : ({k} : Finset (Fin n)) ≠ {j} := fun h => hne (Finset.singleton_injective h)
    simpa [dodgsonSqDist_eq_dodgsonCommitteeSqDist_singleton] using
      hS {k} (Finset.card_singleton k) hsing

/-- Every `d ∈ AsymPairSpace n` with `1 ≤ n` admits at least one Dodgson winner. -/
theorem exists_isDodgsonWinner {n : ℕ} (hn : 1 ≤ n) (d : AsymPairSpace n) :
    ∃ j : Fin n, IsDodgsonWinner d j :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  Finite.exists_min (dodgsonSqDist d)

/-- Every `d ∈ AsymPairSpace n` admits a generalized Dodgson committee of size `k ≤ n`. -/
theorem exists_isDodgsonCommittee {n k : ℕ} (hk : k ≤ n) (d : AsymPairSpace n) :
    ∃ S : Finset (Fin n), IsDodgsonCommittee d k S := by
  have hne : Nonempty {S : Finset (Fin n) // S.card = k} := by
    have hle : k ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hk
    obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq hle
    exact ⟨⟨S, hS⟩⟩
  obtain ⟨⟨S, hS⟩, hmin⟩ := Finite.exists_min
    (fun X : {S : Finset (Fin n) // S.card = k} => dodgsonCommitteeSqDist d X.1)
  exact ⟨S, hS, fun T hT => hmin ⟨T, hT⟩⟩

/-! ### 2. Full $6$-Dimensionality and Cyclic Witness in the $n = 4$ Condorcet Cone -/

/-- Center vector in $\mathbb{R}_A^{\binom{4}{2}}$ where alternative `0` beats `1, 2, 3` by `1`
and all comparisons among `{1, 2, 3}` are `0`. -/
def condorcetCenter4 : AsymPairSpace 4 :=
  WithLp.toLp 2 fun p : OrderedPair 4 => if p.1.1 = 0 then 1 else 0

/-- The open unit Euclidean ball around `condorcetCenter4` lies inside the Condorcet-winner
cone for alternative `0`. -/
theorem ball_subset_condorcetWinner4 :
    Metric.ball condorcetCenter4 1 ⊆ {c : AsymPairSpace 4 | IsCondorcetWinner c 0} := by
  intro c hc
  rw [Set.mem_ofPred_eq, isCondorcetWinner_def]
  intro k hk
  have hdist : ‖c - condorcetCenter4‖ < 1 := Metric.mem_ball.mp hc
  have hkpos : (0 : Fin 4) < k := Fin.pos_iff_ne_zero.mpr hk
  let p : OrderedPair 4 := ⟨(0, k), hkpos⟩
  have hle : |(c - condorcetCenter4) p| ≤ ‖c - condorcetCenter4‖ :=
    PiLp.norm_apply_le (c - condorcetCenter4) p
  have hcent : condorcetCenter4 p = 1 := by simp [condorcetCenter4, p]
  have hsub : (c - condorcetCenter4) p = asymEntry c 0 k - 1 := by
    rw [PiLp.sub_apply, asymEntry_of_lt c hkpos, hcent]
  linarith [abs_lt.mp (lt_of_le_of_lt hle hdist)]

/-- The $n = 4$ Condorcet-winner cone spans the full ambient space
$\mathbb{R}_A^{\binom{4}{2}}$. -/
theorem span_condorcetWinner4_eq_top :
    Submodule.span ℝ {c : AsymPairSpace 4 | IsCondorcetWinner c 0} = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v
  let r : ℝ := 1 / (2 * (‖v‖ + 1))
  have hr_pos : 0 < r := div_pos zero_lt_one (by linarith [norm_nonneg v])
  have hball_c : condorcetCenter4 ∈ {c : AsymPairSpace 4 | IsCondorcetWinner c 0} :=
    ball_subset_condorcetWinner4 (Metric.mem_ball_self zero_lt_one)
  have hball_v : condorcetCenter4 + r • v ∈ {c : AsymPairSpace 4 | IsCondorcetWinner c 0} := by
    refine ball_subset_condorcetWinner4 ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (le_of_lt hr_pos)]
    have hlt : ‖v‖ < 2 * (‖v‖ + 1) := by linarith [norm_nonneg v]
    calc r * ‖v‖ = ‖v‖ / (2 * (‖v‖ + 1)) := by ring
      _ < 1 := (div_lt_one (by linarith [norm_nonneg v])).mpr hlt
  have hsub : r • v ∈ Submodule.span ℝ {c : AsymPairSpace 4 | IsCondorcetWinner c 0} := by
    simpa using Submodule.sub_mem _ (Submodule.subset_span hball_v) (Submodule.subset_span hball_c)
  have hmul : r⁻¹ • (r • v) ∈ Submodule.span ℝ {c : AsymPairSpace 4 | IsCondorcetWinner c 0} :=
    Submodule.smul_mem _ r⁻¹ hsub
  rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hr_pos), one_smul] at hmul

/-- The $n = 4$ Condorcet winner cone spans the full 6-dimensional space
$\mathbb{R}_A^{\binom{4}{2}}$, whereas $\mathbb{ST}_A^4$ has dimension $3$. -/
theorem finrank_span_condorcetWinner4 :
    Module.finrank ℝ (Submodule.span ℝ {c : AsymPairSpace 4 | IsCondorcetWinner c 0}) = 6 ∧
      Module.finrank ℝ (stronglyTransitiveSubspace 4) = 3 := by
  refine ⟨?_, ?_⟩
  · rw [span_condorcetWinner4_eq_top, finrank_top, finrank_asymPairSpace]; decide
  · rw [finrank_stronglyTransitiveSubspace (by decide)]

/-- The eight orthant representatives in $\mathbb{R}_A^{\binom{4}{2}}$ indexed by
`Bool × Bool × Bool` where candidate `0` is Condorcet winner. -/
def condorcetOrthant4 (b : Bool × Bool × Bool) : AsymPairSpace 4 :=
  WithLp.toLp 2 fun p : OrderedPair 4 =>
    if p.1.1 = 0 then 1
    else if p.1 = (1, 2) then if b.1 then 1 else -1
    else if p.1 = (1, 3) then if b.2.1 then 1 else -1
    else if b.2.2 then 1 else -1

/-- Every `condorcetOrthant4 b` has candidate `0` as its Condorcet winner. -/
theorem isCondorcetWinner_condorcetOrthant4 (b : Bool × Bool × Bool) :
    IsCondorcetWinner (condorcetOrthant4 b) 0 := by
  rw [isCondorcetWinner_def]
  intro k hk
  have hkpos : (0 : Fin 4) < k := Fin.pos_iff_ne_zero.mpr hk
  rw [asymEntry_of_lt _ hkpos]; simp [condorcetOrthant4]

private theorem asymEntry_condorcetOrthant4_pairs (b : Bool × Bool × Bool) :
    asymEntry (condorcetOrthant4 b) 1 2 = (if b.1 then 1 else -1) ∧
      asymEntry (condorcetOrthant4 b) 1 3 = (if b.2.1 then 1 else -1) ∧
      asymEntry (condorcetOrthant4 b) 2 3 = (if b.2.2 then 1 else -1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [asymEntry_of_lt _ (by decide)]; simp [condorcetOrthant4]
  · rw [asymEntry_of_lt _ (by decide)]; simp [condorcetOrthant4]
  · rw [asymEntry_of_lt _ (by decide)]; simp [condorcetOrthant4]

private theorem bool_eq_of_ite_one_neg_one {x y : Bool}
    (h : (if x then (1 : ℝ) else -1) = if y then 1 else -1) : x = y := by
  cases x <;> cases y <;> first | rfl | (exfalso; norm_num at h)

/-- The eight orthant representatives `condorcetOrthant4` are pairwise distinct. -/
theorem condorcetOrthant4_injective : Function.Injective condorcetOrthant4 := by
  rintro ⟨a₁, c₁, d₁⟩ ⟨a₂, c₂, d₂⟩ h
  have p₁ := asymEntry_condorcetOrthant4_pairs (a₁, c₁, d₁)
  have p₂ := asymEntry_condorcetOrthant4_pairs (a₂, c₂, d₂)
  have h12 : (if a₁ then (1 : ℝ) else -1) = if a₂ then 1 else -1 := by
    rw [← p₁.1, ← p₂.1, h]
  have h13 : (if c₁ then (1 : ℝ) else -1) = if c₂ then 1 else -1 := by
    rw [← p₁.2.1, ← p₂.2.1, h]
  have h23 : (if d₁ then (1 : ℝ) else -1) = if d₂ then 1 else -1 := by
    rw [← p₁.2.2, ← p₂.2.2, h]
  exact Prod.ext (bool_eq_of_ite_one_neg_one h12)
    (Prod.ext (bool_eq_of_ite_one_neg_one h13) (bool_eq_of_ite_one_neg_one h23))

/-- Explicit $n = 4$ Condorcet-winner vector with a strict cycle `1 ≻ 2 ≻ 3 ≻ 1` and non-zero
cyclic projection. -/
def condorcetCyclicWitness4 : AsymPairSpace 4 := condorcetOrthant4 (true, false, true)

/-- `condorcetCyclicWitness4` has Condorcet winner `0`, a strict `1 ≻ 2 ≻ 3 ≻ 1` cycle,
non-zero cyclic projection, and arises from a concrete voter profile. -/
theorem condorcetCyclicWitness4_spec :
    IsCondorcetWinner condorcetCyclicWitness4 0 ∧
      0 < asymEntry condorcetCyclicWitness4 1 2 ∧
      0 < asymEntry condorcetCyclicWitness4 2 3 ∧
      0 < asymEntry condorcetCyclicWitness4 3 1 ∧
      cyclicProj 4 condorcetCyclicWitness4 ≠ 0 ∧
      ∃ (N : ℕ) (P : Profile N 4), profilePairVec P = condorcetCyclicWitness4 := by
  obtain ⟨h12, h13, h23⟩ := asymEntry_condorcetOrthant4_pairs (true, false, true)
  change asymEntry condorcetCyclicWitness4 1 2 = 1 at h12
  change asymEntry condorcetCyclicWitness4 1 3 = -1 at h13
  change asymEntry condorcetCyclicWitness4 2 3 = 1 at h23
  refine ⟨isCondorcetWinner_condorcetOrthant4 _, by linarith, by linarith,
    by rw [asymEntry_swap, h13]; norm_num, ?_, ?_⟩
  · intro hcyc
    have hst := (isStronglyTransitive_def _).mp
      ((mem_stronglyTransitiveSubspace_iff _).mp (cyclicProj_eq_zero_iff.mp hcyc)) 1 2 3
    linarith
  · refine exists_profile_profilePairVec_eq_of_int condorcetCyclicWitness4 fun p => ?_
    by_cases h0 : p.1.1 = 0
    · exact ⟨1, by simp [condorcetCyclicWitness4, condorcetOrthant4, h0]⟩
    · by_cases h12' : p.1 = (1, 2)
      · exact ⟨1, by simp [condorcetCyclicWitness4, condorcetOrthant4, h12']⟩
      · by_cases h13' : p.1 = (1, 3)
        · exact ⟨-1, by simp [condorcetCyclicWitness4, condorcetOrthant4, h13']⟩
        · exact ⟨1, by simp [condorcetCyclicWitness4, condorcetOrthant4, h0, h12', h13']⟩

end Papers.arxiv_2204_13230
