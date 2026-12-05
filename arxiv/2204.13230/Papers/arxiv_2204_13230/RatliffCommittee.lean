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

public import Papers.arxiv_2204_13230.Dodgson

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ratliff's Paradox Part 2: Disjoint Dodgson Committees

This module formalizes Part 2 of Ratliff's theorem on the divergence between generalized Dodgson
committees of distinct sizes: for all $k \ge 2$ and $1 \le s < n - k$ with $k \ne s$, there
exists a concrete voter preference profile whose unique size-`s` Dodgson committee and unique
size-`k` Dodgson committee are disjoint (and in particular, for $s = 1$, the unique Dodgson
winner need not belong to the unique size-`k` Dodgson committee), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_13230.ratliffSetA`, `Papers.arxiv_2204_13230.ratliffSetB`,
  `Papers.arxiv_2204_13230.disjoint_ratliffSetA_ratliffSetB`,
  `Papers.arxiv_2204_13230.card_ratliffSetA`, `Papers.arxiv_2204_13230.card_ratliffSetB`:
  disjoint committee subsets $A = \{0, \dots, s - 1\}$ and $B = \{s, \dots, s + k - 1\}$ in
  `Fin n`.
* `Papers.arxiv_2204_13230.ratliffCommitteeVec`,
  `Papers.arxiv_2204_13230.exists_profile_ratliffCommitteeVec`:
  skew-symmetric integer pairwise difference vector witnessing disjoint unique Dodgson committees
  of sizes `s` and `k`, with McGarvey realizability.
* `Papers.arxiv_2204_13230.ratliff_committee_paradox`,
  `Papers.arxiv_2204_13230.ratliff_winner_not_mem_committee`:
  Part 2 of Ratliff's committee paradox for all $2 \le k$, $1 \le s < n - k$, $k \ne s$, and
  its $s = 1$ corollary showing that the unique Dodgson winner need not lie in the unique
  size-`k` Dodgson committee.

## Source correspondence

* Section 2 (`main.tex`, `arXiv:2204.13230`, ,
  Part 2, lines 198–205):
  `ratliffSetA`, `ratliffSetB`, `ratliffCommitteeVec`, `ratliff_committee_paradox`,
  `ratliff_winner_not_mem_committee`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2204_13230

/-! ### 1. Directed Cycle Cuts and Small/Large Committee Construction -/

private def finNext {m : ℕ} (a : Fin m) : Fin m :=
  ⟨(a.1 + 1) % m, Nat.mod_lt _ a.pos⟩

private theorem finNext_ne_of_three_le {m : ℕ} (hm : 3 ≤ m) (a b : Fin m)
    (h1 : finNext a = b) (h2 : finNext b = a) : False := by
  have hv1 : (a.1 + 1) % m = b.1 := congrArg Fin.val h1
  have hv2 : (b.1 + 1) % m = a.1 := congrArg Fin.val h2
  have ha_lt := a.2; have hb_lt := b.2
  by_cases ha : a.1 + 1 < m <;> by_cases hb : b.1 + 1 < m
  · rw [Nat.mod_eq_of_lt ha] at hv1; rw [Nat.mod_eq_of_lt hb] at hv2; omega
  · rw [Nat.mod_eq_of_lt ha] at hv1
    have hb' : b.1 = m - 1 := by omega
    rw [hb', Nat.sub_add_cancel (by omega), Nat.mod_self] at hv2; omega
  · rw [Nat.mod_eq_of_lt hb] at hv2
    have ha' : a.1 = m - 1 := by omega
    rw [ha', Nat.sub_add_cancel (by omega), Nat.mod_self] at hv1; omega
  · have ha' : a.1 = m - 1 := by omega
    have hb' : b.1 = m - 1 := by omega
    rw [ha', Nat.sub_add_cancel (by omega), Nat.mod_self] at hv1; omega

private theorem val_finNext_iterate {m : ℕ} (a : Fin m) (k : ℕ) :
    (finNext^[k] a).1 = (a.1 + k) % m := by
  induction k generalizing a with
  | zero => simp [Nat.mod_eq_of_lt a.2]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    change ((a.1 + 1) % m + k) % m = (a.1 + (k + 1)) % m
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, add_comm 1 k, ← add_assoc]

private def cycleDir {n : ℕ} (S : Finset (Fin n)) (W : ℤ) (i j : Fin n) : ℤ :=
  if hi : i ∈ S then
    if hj : j ∈ S then
      let e := S.orderIsoOfFin rfl
      if finNext (e.symm ⟨i, hi⟩) = e.symm ⟨j, hj⟩ then W else 0
    else 0
  else 0

private theorem cycleDir_cut {n : ℕ} {S T : Finset (Fin n)} (hS : 3 ≤ S.card) (W : ℤ)
    (hTS : (T ∩ S).Nonempty) (hST : (S \ T).Nonempty) :
    ∃ y ∈ T ∩ S, ∃ y' ∈ S \ T, cycleDir S W y y' - cycleDir S W y' y = -W := by
  let e := S.orderIsoOfFin rfl
  obtain ⟨y1, hy1⟩ := hTS; obtain ⟨y0, hy0⟩ := hST
  let idx1 := e.symm ⟨y1, (Finset.mem_inter.mp hy1).2⟩
  let idx0 := e.symm ⟨y0, (Finset.mem_sdiff.mp hy0).1⟩
  have hP1 : (e idx1 : Fin n) ∈ T := by simpa [idx1] using (Finset.mem_inter.mp hy1).1
  have hP0 : (e idx0 : Fin n) ∉ T := by simpa [idx0] using (Finset.mem_sdiff.mp hy0).2
  have hex : ∃ idx : Fin S.card, (e idx : Fin n) ∉ T ∧ (e (finNext idx) : Fin n) ∈ T := by
    by_contra hno
    push Not at hno
    have hstep : ∀ k : ℕ, (e (finNext^[k] idx0) : Fin n) ∉ T := fun k => by
      induction k with
      | zero => simpa using hP0
      | succ k ih => rw [Function.iterate_succ_apply']; exact hno _ ih
    have hk := hstep (idx1.1 + S.card - idx0.1)
    have hfin : finNext^[idx1.1 + S.card - idx0.1] idx0 = idx1 := by
      apply Fin.ext; rw [val_finNext_iterate]
      have h0 := idx0.2; have h1 := idx1.2
      rw [Nat.add_sub_cancel' (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt h1]
    rw [hfin] at hk; exact hk hP1
  obtain ⟨idx, hnot, hin⟩ := hex
  let y' : Fin n := (e idx : Fin n); let y : Fin n := (e (finNext idx) : Fin n)
  have hy'_mem : y' ∈ S := (e idx).2; have hy_mem : y ∈ S := (e (finNext idx)).2
  have he1 : (S.orderIsoOfFin rfl).symm ⟨y', hy'_mem⟩ = idx := e.symm_apply_apply idx
  have he2 : (S.orderIsoOfFin rfl).symm ⟨y, hy_mem⟩ = finNext idx :=
    e.symm_apply_apply (finNext idx)
  have hfw : cycleDir S W y' y = W := by
    simp only [cycleDir, hy'_mem, hy_mem, ↓reduceDIte, he1, he2, ↓reduceIte]
  have hne : finNext (finNext idx) ≠ idx := fun h =>
    finNext_ne_of_three_le hS idx (finNext idx) rfl h
  have hbw : cycleDir S W y y' = 0 := by
    simp only [cycleDir, hy_mem, hy'_mem, ↓reduceDIte, he1, he2, hne, ↓reduceIte]
  refine ⟨y, Finset.mem_inter.mpr ⟨hin, hy_mem⟩, y', Finset.mem_sdiff.mpr ⟨hy'_mem, hnot⟩, ?_⟩
  rw [hbw, hfw]; ring

private def smallLargeDir {n : ℕ} (X Y : Finset (Fin n)) (c₀ : Fin n) (i j : Fin n) : ℤ :=
  let W : ℤ := 100 * ((n : ℤ) + 1)
  let M : ℤ := 1000 * ((n : ℤ) + 1)
  let U := X ∪ Y ∪ {c₀}
  if i ∈ X ∧ j ∈ X then if 3 ≤ X.card then cycleDir X W i j else 0
  else if i ∈ Y ∧ j ∈ Y then cycleDir Y W i j
  else if i ∈ X ∧ j = c₀ then -1
  else if i ∈ Y ∧ j = c₀ then 2
  else if i ∈ U ∧ j ∉ U then M
  else 0

private def smallLargeInt {n : ℕ} (X Y : Finset (Fin n)) (c₀ : Fin n) (i j : Fin n) : ℤ :=
  smallLargeDir X Y c₀ i j - smallLargeDir X Y c₀ j i

private theorem smallLargeInt_swap {n : ℕ} (X Y : Finset (Fin n)) (c₀ i j : Fin n) :
    smallLargeInt X Y c₀ j i = -smallLargeInt X Y c₀ i j := by
  dsimp only [smallLargeInt]; ring

private theorem dodgsonCommitteeSqDist_smallLarge_X_Y {n : ℕ} {X Y : Finset (Fin n)}
    (hXY : Disjoint X Y) {c₀ : Fin n} (hcX : c₀ ∉ X) (hcY : c₀ ∉ Y) :
    let d := ofSkewFun (fun i j => (smallLargeInt X Y c₀ i j : ℝ))
      (fun i j => by exact_mod_cast smallLargeInt_swap X Y c₀ i j)
    dodgsonCommitteeSqDist d X = (X.card : ℝ) ∧ dodgsonCommitteeSqDist d Y = 0 := by
  intro d
  have hdisj : ∀ {a}, a ∈ X → a ∉ Y := fun ha hy => Finset.disjoint_left.mp hXY ha hy
  refine ⟨?_, ?_⟩
  · rw [dodgsonCommitteeSqDist_def]
    have hrow : ∀ i ∈ X, ∑ j ∈ Finset.univ \ X, (max 0 (-asymEntry d i j)) ^ 2 = 1 := by
      intro i hi
      have hc0_mem : c₀ ∈ Finset.univ \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c₀, hcX⟩
      have hic : i ≠ c₀ := fun h => hcX (h ▸ hi)
      rw [← Finset.add_sum_erase _ _ hc0_mem]
      have hother : ∑ j ∈ (Finset.univ \ X).erase c₀,
          (max 0 (-asymEntry d i j)) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjc : j ≠ c₀ := (Finset.mem_erase.mp hj).1
        have hjX : j ∉ X := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hj).2).2
        have hval : 0 ≤ asymEntry d i j := by
          have hiY : i ∉ Y := fun h => hdisj hi h
          by_cases hjY : j ∈ Y
          · have hz : smallLargeInt X Y c₀ i j = 0 := by
              dsimp only [smallLargeInt, smallLargeDir]
              simp [hi, hjX, hiY, hjY, hjc, hic]
            rw [asymEntry_ofSkewFun, hz]; norm_num
          · have hiU : i ∈ X ∪ Y ∪ {c₀} :=
              Finset.mem_union_left _ (Finset.mem_union_left _ hi)
            have hjU : j ∉ X ∪ Y ∪ {c₀} := by simp [hjX, hjY, hjc]
            have hz : smallLargeInt X Y c₀ i j = 1000 * ((n : ℤ) + 1) := by
              dsimp only [smallLargeInt, smallLargeDir]
              simp [hi, hjX, hjY, hjc, hic, hiY]
            rw [asymEntry_ofSkewFun, hz]; push_cast; linarith [show (0 : ℝ) ≤ n by positivity]
        rw [max_eq_left (by linarith), sq, mul_zero]
      have hlast : smallLargeInt X Y c₀ i c₀ = -1 := by
        dsimp only [smallLargeInt, smallLargeDir]
        have hiY : i ∉ Y := fun h => hdisj hi h
        simp [hi, hcX, hiY, hic]
      rw [hother, add_zero, asymEntry_ofSkewFun, hlast]
      norm_num
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_one]
  · rw [dodgsonCommitteeSqDist_def]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    have hjY : j ∉ Y := (Finset.mem_sdiff.mp hj).2
    have hval : 0 ≤ asymEntry d i j := by
      have hiX : i ∉ X := fun h => hdisj h hi
      have hic : i ≠ c₀ := fun h => hcY (h ▸ hi)
      by_cases hjX : j ∈ X
      · have hjc : j ≠ c₀ := fun h => hcX (h ▸ hjX)
        have hz : smallLargeInt X Y c₀ i j = 0 := by
          dsimp only [smallLargeInt, smallLargeDir]
          simp [hi, hjY, hiX, hjX, hic, hjc]
        rw [asymEntry_ofSkewFun, hz]; norm_num
      · by_cases hjc : j = c₀
        · have hz : smallLargeInt X Y c₀ i c₀ = 2 := by
            dsimp only [smallLargeInt, smallLargeDir]
            simp [hi, hiX, hcX, hcY, hic]
          rw [hjc, asymEntry_ofSkewFun, hz]; norm_num
        · have hz : smallLargeInt X Y c₀ i j = 1000 * ((n : ℤ) + 1) := by
            dsimp only [smallLargeInt, smallLargeDir]
            simp [hi, hjY, hiX, hjX, hjc, hic]
          rw [asymEntry_ofSkewFun, hz]; push_cast; linarith [show (0 : ℝ) ≤ n by positivity]
    rw [max_eq_left (by linarith), sq, mul_zero]

private theorem dodgsonCommitteeSqDist_single_pair_ge {n : ℕ} (d : AsymPairSpace n)
    {T : Finset (Fin n)} {i j : Fin n} (hi : i ∈ T) (hj : j ∉ T) {v : ℝ} (hv : 0 ≤ v)
    (hle : asymEntry d i j ≤ -v) : v ^ 2 ≤ dodgsonCommitteeSqDist d T := by
  rw [dodgsonCommitteeSqDist_def]
  have h1 : (max 0 (-asymEntry d i j)) ^ 2 ≤
      ∑ y ∈ Finset.univ \ T, (max 0 (-asymEntry d i y)) ^ 2 :=
    Finset.single_le_sum (f := fun y => (max 0 (-asymEntry d i y)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)
  have h2 : ∑ y ∈ Finset.univ \ T, (max 0 (-asymEntry d i y)) ^ 2 ≤
      ∑ x ∈ T, ∑ y ∈ Finset.univ \ T, (max 0 (-asymEntry d x y)) ^ 2 :=
    Finset.single_le_sum (f := fun x => ∑ y ∈ Finset.univ \ T, (max 0 (-asymEntry d x y)) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hi
  have h3 : v ^ 2 ≤ (max 0 (-asymEntry d i j)) ^ 2 := by
    rw [max_eq_right (by linarith : 0 ≤ -asymEntry d i j)]
    exact pow_le_pow_left₀ hv (by linarith) 2
  linarith

private theorem smallLarge_isUniqueDodgsonCommittee {n : ℕ} {X Y : Finset (Fin n)}
    (hXY : Disjoint X Y) {c₀ : Fin n} (hcX : c₀ ∉ X) (hcY : c₀ ∉ Y)
    (hY3 : 3 ≤ Y.card) (hXY_lt : X.card < Y.card) :
    let d := ofSkewFun (fun i j => (smallLargeInt X Y c₀ i j : ℝ))
      (fun i j => by exact_mod_cast smallLargeInt_swap X Y c₀ i j)
    IsUniqueDodgsonCommittee d X.card X ∧ IsUniqueDodgsonCommittee d Y.card Y := by
  intro d
  obtain ⟨hdX, hdY⟩ := dodgsonCommitteeSqDist_smallLarge_X_Y hXY hcX hcY
  have hdisj : ∀ {a}, a ∈ X → a ∉ Y := fun ha hy => Finset.disjoint_left.mp hXY ha hy
  let U : Finset (Fin n) := X ∪ Y ∪ {c₀}
  have hU_card : U.card = X.card + Y.card + 1 := by
    have hdisj2 : Disjoint (X ∪ Y) {c₀} := by simp [hcX, hcY]
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hXY,
      Finset.card_singleton]
  have hsplitY : ∀ T : Finset (Fin n), (T ∩ Y).Nonempty → (Y \ T).Nonempty →
      (100 * ((n : ℝ) + 1)) ^ 2 ≤ dodgsonCommitteeSqDist d T := by
    intro T hTY hYT
    obtain ⟨y, hy, y', hy', hcw⟩ := cycleDir_cut hY3 (100 * ((n : ℤ) + 1)) hTY hYT
    have hyT := (Finset.mem_inter.mp hy).1; have hyY := (Finset.mem_inter.mp hy).2
    have hy'Y := (Finset.mem_sdiff.mp hy').1; have hy'T := (Finset.mem_sdiff.mp hy').2
    have hval : asymEntry d y y' = -(100 * ((n : ℝ) + 1)) := by
      rw [asymEntry_ofSkewFun]
      dsimp only [smallLargeInt, smallLargeDir]
      have hyX : y ∉ X := fun h => hdisj h hyY
      have hy'X : y' ∉ X := fun h => hdisj h hy'Y
      simp only [hyX, hy'X, hyY, hy'Y, ↓reduceIte, and_self]
      exact_mod_cast hcw
    exact dodgsonCommitteeSqDist_single_pair_ge d hyT hy'T (by positivity) (le_of_eq hval)
  have houtside : ∀ T : Finset (Fin n), T.card < U.card → ¬ T ⊆ U →
      (1000 * ((n : ℝ) + 1)) ^ 2 ≤ dodgsonCommitteeSqDist d T := by
    intro T hTU hnot
    obtain ⟨c, hcT, hcU⟩ := Finset.not_subset.mp hnot
    have hsub_ne : (U \ T).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp; have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
    obtain ⟨u, hu⟩ := hsub_ne
    have huU := (Finset.mem_sdiff.mp hu).1; have huT := (Finset.mem_sdiff.mp hu).2
    have hval : asymEntry d c u = -(1000 * ((n : ℝ) + 1)) := by
      have hcX' : c ∉ X := fun h => hcU (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hcY' : c ∉ Y := fun h => hcU (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hcc : c ≠ c₀ := fun h => hcU (by simp [U, h])
      have huU' : u ∈ X ∪ Y ∪ {c₀} := huU
      have hcU' : c ∉ X ∪ Y ∪ {c₀} := hcU
      have hz : smallLargeInt X Y c₀ c u = -(1000 * ((n : ℤ) + 1)) := by
        dsimp only [smallLargeInt, smallLargeDir]
        simp only [hcX', hcY', hcc, hcU', huU', and_false, false_and, not_false_eq_true, and_true,
          ↓reduceIte]
        ring
      rw [asymEntry_ofSkewFun, hz]; push_cast; ring
    exact dodgsonCommitteeSqDist_single_pair_ge d hcT huT (by positivity) (le_of_eq hval)
  have hc0_loses_Y : ∀ T : Finset (Fin n), c₀ ∈ T → Disjoint T Y →
      4 * (Y.card : ℝ) ≤ dodgsonCommitteeSqDist d T := by
    intro T hc0T hTY_disj
    rw [dodgsonCommitteeSqDist_def]
    have hrow : ∑ y ∈ Y, (max 0 (-asymEntry d c₀ y)) ^ 2 = 4 * (Y.card : ℝ) := by
      have hterm : ∀ y ∈ Y, (max 0 (-asymEntry d c₀ y)) ^ 2 = 4 := fun y hy => by
        have hval : asymEntry d c₀ y = -2 := by
          have hyX : y ∉ X := fun h => hdisj h hy
          have hz : smallLargeInt X Y c₀ c₀ y = -2 := by
            dsimp only [smallLargeInt, smallLargeDir]
            simp [hcX, hcY, hy, hyX]
          rw [asymEntry_ofSkewFun, hz]; norm_num
        rw [hval]; norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
    have hsubY : Y ⊆ Finset.univ \ T := fun y hy =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, Finset.disjoint_right.mp hTY_disj hy⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsubY
      (f := fun y => (max 0 (-asymEntry d c₀ y)) ^ 2) (fun _ _ _ => sq_nonneg _)
    have h2 : ∑ y ∈ Finset.univ \ T, (max 0 (-asymEntry d c₀ y)) ^ 2 ≤
        ∑ x ∈ T, ∑ y ∈ Finset.univ \ T, (max 0 (-asymEntry d x y)) ^ 2 :=
      Finset.single_le_sum (f := fun x => ∑ y ∈ Finset.univ \ T, (max 0 (-asymEntry d x y)) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hc0T
    linarith
  have hXn : (X.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (Finset.card_le_univ X) (by simp)
  have hY3_real : (3 : ℝ) ≤ (Y.card : ℝ) := by exact_mod_cast hY3
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
  simp only [isUniqueDodgsonCommittee_def]
  refine ⟨⟨trivial, fun T hT hTX => ?_⟩, ⟨trivial, fun T hT hTY => ?_⟩⟩
  · rw [hdX]
    by_cases hTU : T ⊆ U
    · by_cases hTY_split : (T ∩ Y).Nonempty ∧ (Y \ T).Nonempty
      · have hW := hsplitY T hTY_split.1 hTY_split.2; nlinarith
      · have hTY_disj : Disjoint T Y := Finset.disjoint_left.mpr fun y hyT hyY => by
          have hsub : Y ⊆ T := by
            by_contra hns; obtain ⟨y', hy'Y, hy'T⟩ := Finset.not_subset.mp hns
            exact hTY_split ⟨⟨y, Finset.mem_inter.mpr ⟨hyT, hyY⟩⟩,
              ⟨y', Finset.mem_sdiff.mpr ⟨hy'Y, hy'T⟩⟩⟩
          have := Finset.card_le_card hsub; omega
        have hc0T : c₀ ∈ T := by
          by_contra hc0nT
          have hTX_sub : T ⊆ X := fun x hxT => by
            rcases Finset.mem_union.mp (hTU hxT) with hxXY | hxc
            · rcases Finset.mem_union.mp hxXY with hxX | hxY
              · exact hxX
              · exact False.elim (Finset.disjoint_left.mp hTY_disj hxT hxY)
            · exact False.elim (hc0nT (Finset.mem_singleton.mp hxc ▸ hxT))
          exact hTX (Finset.eq_of_subset_of_card_le hTX_sub (by omega))
        have hc4 := hc0_loses_Y T hc0T hTY_disj
        have hXltY : (X.card : ℝ) < (Y.card : ℝ) := by exact_mod_cast hXY_lt
        linarith
    · have hM := houtside T (by omega) hTU; nlinarith
  · rw [hdY]
    by_cases hTU : T ⊆ U
    · by_cases hTY_split : (T ∩ Y).Nonempty ∧ (Y \ T).Nonempty
      · have hW := hsplitY T hTY_split.1 hTY_split.2; nlinarith
      · have hTY_disj : Disjoint T Y := Finset.disjoint_left.mpr fun y hyT hyY => by
          have hsub : Y ⊆ T := by
            by_contra hns; obtain ⟨y', hy'Y, hy'T⟩ := Finset.not_subset.mp hns
            exact hTY_split ⟨⟨y, Finset.mem_inter.mpr ⟨hyT, hyY⟩⟩,
              ⟨y', Finset.mem_sdiff.mpr ⟨hy'Y, hy'T⟩⟩⟩
          exact hTY (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have hTXc : T ⊆ X ∪ {c₀} := fun x hxT => by
          rcases Finset.mem_union.mp (hTU hxT) with hxXY | hxc
          · rcases Finset.mem_union.mp hxXY with hxX | hxY
            · exact Finset.mem_union_left _ hxX
            · exact False.elim (Finset.disjoint_left.mp hTY_disj hxT hxY)
          · exact Finset.mem_union_right _ hxc
        have hcard_Xc : (X ∪ {c₀}).card ≤ X.card + 1 :=
          le_trans (Finset.card_union_le _ _) (by simp)
        have hT_eq : T = X ∪ {c₀} := Finset.eq_of_subset_of_card_le hTXc (by omega)
        have hc0T : c₀ ∈ T := by rw [hT_eq]; simp
        have hc4 := hc0_loses_Y T hc0T hTY_disj
        linarith
    · have hM := houtside T (by omega) hTU; nlinarith

/-! ### 2. Committee Subsets and Part 2 of Ratliff's Paradox -/

/-- First committee subset $A = \{0, \dots, s - 1\}$ in `Fin n`. -/
def ratliffSetA (n s : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => (i : ℕ) < s

@[simp, grind =]
theorem mem_ratliffSetA_iff {n s : ℕ} {i : Fin n} :
    i ∈ ratliffSetA n s ↔ (i : ℕ) < s := by
  simp [ratliffSetA]

/-- Second committee subset $B = \{s, \dots, s + k - 1\}$ in `Fin n`, disjoint from `A`. -/
def ratliffSetB (n s k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => s ≤ (i : ℕ) ∧ (i : ℕ) < s + k

@[simp, grind =]
theorem mem_ratliffSetB_iff {n s k : ℕ} {i : Fin n} :
    i ∈ ratliffSetB n s k ↔ s ≤ (i : ℕ) ∧ (i : ℕ) < s + k := by
  simp [ratliffSetB]

/-- `ratliffSetA n s` and `ratliffSetB n s k` are disjoint. -/
theorem disjoint_ratliffSetA_ratliffSetB (n k s : ℕ) :
    Disjoint (ratliffSetA n s) (ratliffSetB n s k) := by
  rw [Finset.disjoint_left]; intro i hiA hiB
  simp only [mem_ratliffSetA_iff, mem_ratliffSetB_iff] at hiA hiB; omega

/-- Cardinality of `ratliffSetA n s` equals `s` when `s ≤ n`. -/
theorem card_ratliffSetA {n s : ℕ} (hs : s ≤ n) : (ratliffSetA n s).card = s := by
  refine (Finset.card_bij (fun i hi => (⟨i.1, (mem_ratliffSetA_iff.mp hi)⟩ : Fin s))
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; exact hv))
    (fun y _ => ⟨⟨y.1, lt_of_lt_of_le y.2 hs⟩, mem_ratliffSetA_iff.mpr y.2, rfl⟩)).trans
    (by simp)

/-- Cardinality of `ratliffSetB n s k` equals `k` when `s + k ≤ n`. -/
theorem card_ratliffSetB {n s k : ℕ} (hsk : s + k ≤ n) : (ratliffSetB n s k).card = k := by
  refine (Finset.card_bij
    (fun i hi => (⟨i.1 - s, by have := mem_ratliffSetB_iff.mp hi; omega⟩ : Fin k))
    (fun _ _ => Finset.mem_univ _)
    (fun a ha b hb h => by
      have := mem_ratliffSetB_iff.mp ha; have := mem_ratliffSetB_iff.mp hb
      exact Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
    (fun y _ => ⟨⟨s + y.1, by have := y.2; omega⟩,
      mem_ratliffSetB_iff.mpr (by dsimp; have := y.2; omega),
      by ext; dsimp; omega⟩)).trans (by simp)

private def base4Int (a b : Fin 4) : ℤ :=
  if a = 0 ∧ b = 1 then -4 else if a = 1 ∧ b = 0 then 4
  else if a = 0 ∧ b = 2 then -2 else if a = 2 ∧ b = 0 then 2
  else if a = 0 ∧ b = 3 then 1 else if a = 3 ∧ b = 0 then -1
  else if a = 1 ∧ b = 2 then -5 else if a = 2 ∧ b = 1 then 5
  else if a = 1 ∧ b = 3 then 5 else if a = 3 ∧ b = 1 then -5
  else if a = 2 ∧ b = 3 then -5 else if a = 3 ∧ b = 2 then 5
  else 0

private def base4SqDist (S : Finset (Fin 4)) : ℤ :=
  ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, (max 0 (-base4Int i j)) ^ 2

private theorem base4Int_skew (a b : Fin 4) : base4Int b a = -base4Int a b := by
  fin_cases a <;> fin_cases b <;> decide

private theorem base4SqDist_one :
    ∀ S : Finset (Fin 4), S.card = 1 → S ≠ {0} → base4SqDist {0} < base4SqDist S := by
  decide

private theorem base4SqDist_two :
    ∀ S : Finset (Fin 4), S.card = 2 → S ≠ {1, 2} → base4SqDist {1, 2} < base4SqDist S := by
  decide

private def ratliffBase12Int {n : ℕ} (i j : Fin n) : ℤ :=
  let M : ℤ := 1000 * ((n : ℤ) + 1)
  if hi : i.1 < 4 then if hj : j.1 < 4 then base4Int ⟨i.1, hi⟩ ⟨j.1, hj⟩ else M
  else if j.1 < 4 then -M else 0

private theorem ratliffBase12Int_swap {n : ℕ} (i j : Fin n) :
    ratliffBase12Int j i = -ratliffBase12Int i j := by
  dsimp only [ratliffBase12Int]
  by_cases hi : i.1 < 4 <;> by_cases hj : j.1 < 4
  · simp only [hi, hj, ↓reduceDIte]; exact base4Int_skew _ _
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]

private def ratliffCommitteeInt (n k s : ℕ) (i j : Fin n) : ℤ :=
  if h : s + k < n then
    if s = 1 ∧ k = 2 then ratliffBase12Int i j
    else if s < k then smallLargeInt (ratliffSetA n s) (ratliffSetB n s k) ⟨s + k, h⟩ i j
    else smallLargeInt (ratliffSetB n s k) (ratliffSetA n s) ⟨s + k, h⟩ i j
  else 0

private theorem ratliffCommitteeInt_swap (n k s : ℕ) (i j : Fin n) :
    ratliffCommitteeInt n k s j i = -ratliffCommitteeInt n k s i j := by
  dsimp only [ratliffCommitteeInt]
  split_ifs
  · exact ratliffBase12Int_swap i j
  · exact smallLargeInt_swap _ _ _ i j
  · exact smallLargeInt_swap _ _ _ i j
  · exact neg_zero.symm

/-- Integer skew-symmetric pairwise vector witnessing Part 2 of Ratliff's committee paradox for
all $2 \le k$, $1 \le s < n - k$, $k \ne s$. -/
def ratliffCommitteeVec (n k s : ℕ) : AsymPairSpace n :=
  ofSkewFun (fun i j => (ratliffCommitteeInt n k s i j : ℝ))
    (fun i j => by exact_mod_cast ratliffCommitteeInt_swap n k s i j)

/-- Every `ratliffCommitteeVec n k s` is realized by a concrete voter profile. -/
theorem exists_profile_ratliffCommitteeVec (n k s : ℕ) :
    ∃ (N : ℕ) (P : Profile N n), profilePairVec P = ratliffCommitteeVec n k s :=
  exists_profile_profilePairVec_eq_of_int (ratliffCommitteeVec n k s) fun p =>
    ⟨ratliffCommitteeInt n k s p.1.1 p.1.2, by
      rw [← asymEntry_of_lt (ratliffCommitteeVec n k s) p.2]
      dsimp only [ratliffCommitteeVec]; rw [asymEntry_ofSkewFun]⟩

private theorem ratliffBase12_committees {n : ℕ} (hn : 4 ≤ n) :
    let d := ofSkewFun (fun i j : Fin n => (ratliffBase12Int i j : ℝ))
      (fun i j => by exact_mod_cast ratliffBase12Int_swap i j)
    IsUniqueDodgsonCommittee d 1 (ratliffSetA n 1) ∧
      IsUniqueDodgsonCommittee d 2 (ratliffSetB n 1 2) := by
  intro d
  let U4 : Finset (Fin n) := ratliffSetA n 4
  let ofFin4 : Fin 4 ↪ Fin n :=
    ⟨fun x => ⟨x.1, Nat.lt_of_lt_of_le x.2 hn⟩,
      fun a b h => Fin.ext (by have := congrArg Fin.val h; exact this)⟩
  let toFin4 (T : Finset (Fin n)) : Finset (Fin 4) :=
    Finset.univ.filter fun x : Fin 4 => ofFin4 x ∈ T
  have htoFin4_map : ∀ T : Finset (Fin n), T ⊆ U4 → (toFin4 T).map ofFin4 = T := fun T hTU => by
    ext y; simp only [toFin4, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hy => ?_⟩
    refine ⟨⟨y.1, mem_ratliffSetA_iff.mp (hTU hy)⟩, ?_, by ext; rfl⟩
    exact hy
  have htoFin4_card : ∀ T : Finset (Fin n), T ⊆ U4 → (toFin4 T).card = T.card := fun T hTU => by
    have hcard := congrArg Finset.card (htoFin4_map T hTU)
    rwa [Finset.card_map] at hcard
  have hsub_eq : ∀ T : Finset (Fin n), T ⊆ U4 →
      dodgsonCommitteeSqDist d T = (base4SqDist (toFin4 T) : ℝ) := fun T hTU => by
    have hT_map : T = (toFin4 T).map ofFin4 := (htoFin4_map T hTU).symm
    have hU4_map : U4 = Finset.univ.map ofFin4 := by
      ext y; simp only [U4, Finset.mem_map, mem_ratliffSetA_iff, Finset.mem_univ, true_and]
      exact ⟨fun hy => ⟨⟨y.1, hy⟩, by ext; rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩
    have hzero : ∀ i ∈ T, ∑ j ∈ Finset.univ \ T, (max 0 (-asymEntry d i j)) ^ 2 =
        ∑ j ∈ U4 \ T, (max 0 (-asymEntry d i j)) ^ 2 := fun i hi => by
      have hi4 : i.1 < 4 := mem_ratliffSetA_iff.mp (hTU hi)
      have hsub : U4 \ T ⊆ Finset.univ \ T := fun j hj =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, (Finset.mem_sdiff.mp hj).2⟩
      rw [← Finset.sum_sdiff hsub]
      have hrest : ∑ j ∈ (Finset.univ \ T) \ (U4 \ T), (max 0 (-asymEntry d i j)) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj4 : ¬ j.1 < 4 := fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_sdiff.mpr
          ⟨mem_ratliffSetA_iff.mpr h, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).2⟩)
        have hz : ratliffBase12Int i j = 1000 * ((n : ℤ) + 1) := by
          dsimp only [ratliffBase12Int]
          simp only [hi4, hj4, ↓reduceDIte]
        have hval : 0 ≤ asymEntry d i j := by
          rw [asymEntry_ofSkewFun, hz]; push_cast; linarith [show (0 : ℝ) ≤ n by positivity]
        rw [max_eq_left (by linarith), sq, mul_zero]
      rw [hrest, zero_add]
    rw [dodgsonCommitteeSqDist_def, Finset.sum_congr rfl hzero]
    conv_lhs => rw [hT_map, hU4_map, ← Finset.map_sdiff]
    simp only [Finset.sum_map]
    rw [base4SqDist]; push_cast
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have ha4 : (ofFin4 a).1 < 4 := a.2; have hb4 : (ofFin4 b).1 < 4 := b.2
    have hbase : ratliffBase12Int (ofFin4 a) (ofFin4 b) = base4Int a b := by
      dsimp only [ratliffBase12Int]
      simp only [ha4, hb4, ↓reduceDIte]
      rfl
    rw [asymEntry_ofSkewFun, hbase]
  have houtside : ∀ T : Finset (Fin n), T.card ≤ 2 → ¬ T ⊆ U4 →
      (1000 * ((n : ℝ) + 1)) ^ 2 ≤ dodgsonCommitteeSqDist d T := fun T hT2 hnot => by
    obtain ⟨c, hcT, hcU⟩ := Finset.not_subset.mp hnot
    have hc4 : ¬ c.1 < 4 := fun h => hcU (mem_ratliffSetA_iff.mpr h)
    have hU4_card : U4.card = 4 := card_ratliffSetA hn
    have hsub_ne : (U4 \ T).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
    obtain ⟨u, hu⟩ := hsub_ne
    have hu4 : u.1 < 4 := mem_ratliffSetA_iff.mp (Finset.mem_sdiff.mp hu).1
    have hz : ratliffBase12Int c u = -(1000 * ((n : ℤ) + 1)) := by
      dsimp only [ratliffBase12Int]
      simp only [hc4, hu4, ↓reduceDIte, ↓reduceIte]
    have hval : asymEntry d c u = -(1000 * ((n : ℝ) + 1)) := by
      rw [asymEntry_ofSkewFun, hz]; push_cast; ring
    exact dodgsonCommitteeSqDist_single_pair_ge d hcT (Finset.mem_sdiff.mp hu).2
      (by positivity) (le_of_eq hval)
  have hA_sub : ratliffSetA n 1 ⊆ U4 := fun x hx =>
    mem_ratliffSetA_iff.mpr (by have := mem_ratliffSetA_iff.mp hx; omega)
  have hB_sub : ratliffSetB n 1 2 ⊆ U4 := fun x hx =>
    mem_ratliffSetA_iff.mpr (by have := mem_ratliffSetB_iff.mp hx; omega)
  have htoA : toFin4 (ratliffSetA n 1) = {0} := by
    ext x
    simp only [toFin4, Finset.mem_filter, Finset.mem_univ, true_and, mem_ratliffSetA_iff,
      Finset.mem_singleton, Fin.ext_iff]
    change x.1 < 1 ↔ x.1 = 0
    omega
  have htoB : toFin4 (ratliffSetB n 1 2) = {1, 2} := by
    ext x
    simp only [toFin4, Finset.mem_filter, Finset.mem_univ, true_and, mem_ratliffSetB_iff,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    change (1 ≤ x.1 ∧ x.1 < 1 + 2) ↔ x.1 = 1 ∨ x.1 = 2
    omega
  have hsqA_lt : (base4SqDist {0} : ℝ) ≤ 20 := by
    have : base4SqDist {0} = 20 := by decide
    exact_mod_cast le_of_eq this
  have hsqB_lt : (base4SqDist {1, 2} : ℝ) ≤ 25 := by
    have : base4SqDist {1, 2} = 25 := by decide
    exact_mod_cast le_of_eq this
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simp only [isUniqueDodgsonCommittee_def]
  refine ⟨⟨card_ratliffSetA (by omega), fun T hT hTA => ?_⟩,
      ⟨card_ratliffSetB (by omega), fun T hT hTB => ?_⟩⟩
  · rw [hsub_eq _ hA_sub, htoA]
    by_cases hTU : T ⊆ U4
    · rw [hsub_eq _ hTU]
      have hne : toFin4 T ≠ {0} := fun h => hTA (by
        have h1 := congrArg (Finset.map ofFin4) h; rw [← htoA] at h1
        rwa [htoFin4_map T hTU, htoFin4_map (ratliffSetA n 1) hA_sub] at h1)
      exact_mod_cast base4SqDist_one (toFin4 T) ((htoFin4_card T hTU).trans hT) hne
    · have hM := houtside T (by omega) hTU; nlinarith
  · rw [hsub_eq _ hB_sub, htoB]
    by_cases hTU : T ⊆ U4
    · rw [hsub_eq _ hTU]
      have hne : toFin4 T ≠ {1, 2} := fun h => hTB (by
        have h1 := congrArg (Finset.map ofFin4) h; rw [← htoB] at h1
        rwa [htoFin4_map T hTU, htoFin4_map (ratliffSetB n 1 2) hB_sub] at h1)
      exact_mod_cast base4SqDist_two (toFin4 T) ((htoFin4_card T hTU).trans hT) hne
    · have hM := houtside T (by omega) hTU; nlinarith

/-- Part 2 of Ratliff's paradox: for all $k \ge 2$ and $1 \le s < n - k$ with $k \ne s$, there
exists a voter profile `P` over `n` candidates whose unique size-`s` Dodgson committee `A` and
unique size-`k` Dodgson committee `B` are disjoint. -/
theorem ratliff_committee_paradox {n k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) (hsnk : s < n - k)
    (hks : k ≠ s) :
    ∃ (N : ℕ) (P : Profile N n) (A B : Finset (Fin n)),
      Disjoint A B ∧
        IsUniqueDodgsonCommittee (profilePairVec P) s A ∧
        IsUniqueDodgsonCommittee (profilePairVec P) k B := by
  obtain ⟨N, P, hP⟩ := exists_profile_ratliffCommitteeVec n k s
  have hsk_lt : s + k < n := by omega
  refine ⟨N, P, ratliffSetA n s, ratliffSetB n s k, disjoint_ratliffSetA_ratliffSetB n k s, ?_⟩
  rw [hP]
  by_cases h12 : s = 1 ∧ k = 2
  · obtain ⟨hs1, hk2⟩ := h12; subst hs1 hk2
    have hvec : ratliffCommitteeVec n 2 1 =
        ofSkewFun (fun i j : Fin n => (ratliffBase12Int i j : ℝ))
          (fun i j => by exact_mod_cast ratliffBase12Int_swap i j) := by
      rw [ext_asymEntry]; intro i j
      dsimp only [ratliffCommitteeVec]; rw [asymEntry_ofSkewFun, asymEntry_ofSkewFun]
      dsimp only [ratliffCommitteeInt]
      simp only [hsk_lt, ↓reduceDIte, and_self, ↓reduceIte]
    rw [hvec]; exact ratliffBase12_committees (by omega)
  · have hcA : (⟨s + k, hsk_lt⟩ : Fin n) ∉ ratliffSetA n s := by simp
    have hcB : (⟨s + k, hsk_lt⟩ : Fin n) ∉ ratliffSetB n s k := by simp
    have hcardA := card_ratliffSetA (n := n) (s := s) (by omega)
    have hcardB := card_ratliffSetB (n := n) (s := s) (k := k) (by omega)
    by_cases hsk : s < k
    · have hk3 : 3 ≤ k := by omega
      have hvec : ratliffCommitteeVec n k s =
          ofSkewFun (fun i j => (smallLargeInt (ratliffSetA n s) (ratliffSetB n s k)
              ⟨s + k, hsk_lt⟩ i j : ℝ))
            (fun i j => by exact_mod_cast smallLargeInt_swap _ _ _ i j) := by
        rw [ext_asymEntry]; intro i j
        dsimp only [ratliffCommitteeVec]; rw [asymEntry_ofSkewFun, asymEntry_ofSkewFun]
        dsimp only [ratliffCommitteeInt]
        simp only [hsk_lt, h12, hsk, ↓reduceDIte, ↓reduceIte]
      rw [hvec]
      have hres := smallLarge_isUniqueDodgsonCommittee (disjoint_ratliffSetA_ratliffSetB n k s)
        hcA hcB (hcardB.symm ▸ hk3) (by rw [hcardA, hcardB]; exact hsk)
      rwa [hcardA, hcardB] at hres
    · have hs3 : 3 ≤ s := by omega
      have hvec : ratliffCommitteeVec n k s =
          ofSkewFun (fun i j => (smallLargeInt (ratliffSetB n s k) (ratliffSetA n s)
              ⟨s + k, hsk_lt⟩ i j : ℝ))
            (fun i j => by exact_mod_cast smallLargeInt_swap _ _ _ i j) := by
        rw [ext_asymEntry]; intro i j
        dsimp only [ratliffCommitteeVec]; rw [asymEntry_ofSkewFun, asymEntry_ofSkewFun]
        dsimp only [ratliffCommitteeInt]
        simp only [hsk_lt, h12, hsk, ↓reduceDIte, ↓reduceIte]
      rw [hvec]
      have hres := smallLarge_isUniqueDodgsonCommittee (disjoint_ratliffSetA_ratliffSetB n k s).symm
        hcB hcA (hcardA.symm ▸ hs3) (by rw [hcardA, hcardB]; omega)
      rw [hcardA, hcardB] at hres
      exact ⟨hres.2, hres.1⟩

/-- Specialization of Part 2 at $s = 1$: for any $k \ge 2$ and $n > k + 1$, the unique Dodgson
winner need not belong to the unique size-$k$ Dodgson committee. -/
theorem ratliff_winner_not_mem_committee {n k : ℕ} (hk : 2 ≤ k) (hn : k + 1 < n) :
    ∃ (N : ℕ) (P : Profile N n) (w : Fin n) (B : Finset (Fin n)),
      IsUniqueDodgsonWinner (profilePairVec P) w ∧
        IsUniqueDodgsonCommittee (profilePairVec P) k B ∧ w ∉ B := by
  obtain ⟨N, P, A, B, hdisj, hA, hB⟩ :=
    ratliff_committee_paradox (n := n) (k := k) (s := 1) hk le_rfl (by omega) (by omega)
  obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp ((isUniqueDodgsonCommittee_def _ _ _).mp hA).1
  exact ⟨N, P, w, B, (isUniqueDodgsonWinner_iff_isUniqueDodgsonCommittee_one _ w).mpr hA, hB,
    Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self w)⟩

end Papers.arxiv_2204_13230
