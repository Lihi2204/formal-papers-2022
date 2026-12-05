module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zengjing Chen, Huaijin Liang, Wei Wang,
   Xiaodong Yan, "Long bet will lose: demystifying seemingly fair gambling via two-armed
   Futurity bandit", arXiv:2212.11766 (v1), https://arxiv.org/abs/2212.11766. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11766.ProfitFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adjacent Block-Swap Difference and Coalescing Telescope

This module establishes the $A \leftrightarrow B$ arm-exchange symmetry of periodic Futurity
strategies, proves the adjacent block-swap profit difference formula for exchanging the final
$A$-block and final $B$-block of an alternating strategy $D(\boldsymbol{a}(h, r, s))$, and derives
the coalescing evaluation and telescoping decomposition across the intermediate strategies $D_k$
from $D_1 = A^r B^s$ up to $D_h = D$. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_11766.swapArm`,
  `Papers.arxiv_2212_11766.patternFuturityProb_map_swapArm`,
  `Papers.arxiv_2212_11766.patternCasinoProfit_map_swapArm`: arm-exchange involution
  $A \leftrightarrow B$ and invariance of $p^\circ_D$ and $R_D$ upon simultaneously swapping
  $(p_A, p_B) \mapsto (p_B, p_A)$.
* `Papers.arxiv_2212_11766.swappedLastPattern_count_armA`,
  `Papers.arxiv_2212_11766.swappedLastPattern_count_armB`,
  `Papers.arxiv_2212_11766.patternCasinoProfit_sub_swappedLast`: exact profit difference
  $R_D - R_{D'}$ when exchanging the final $A$-block and final $B$-block of
  `alternatingPattern h rRun sRun`.
* `Papers.arxiv_2212_11766.coalescedRun_pos`,
  `Papers.arxiv_2212_11766.coalescedRun_sum`,
  `Papers.arxiv_2212_11766.patternCasinoProfit_partiallyMergedPattern`,
  `Papers.arxiv_2212_11766.patternCasinoProfit_alternating_eq_twoBlock_add_sum_coalesced`:
  positivity and total-length preservation of `coalescedRun`, closed-form profit of each partially
  coalesced strategy $D_k$, and telescoping identity
  $R_D = R_{D_1} + \sum_{k=1}^{h-1} (R_{D_{k+1}} - R_{D_k})$.

## Source correspondence

* `arXiv:2212.11766v1`, Section "Method", subsection "How is the casino's asymptotic profit
  expectation calculated?" (, `reconstruction.tex:663-678`).

## Formalization Notes

* None in this module.
-/

public section

namespace Papers.arxiv_2212_11766

/-! ### Interval and list-counting helpers -/

private lemma sum_Icc_int_succ_top (f : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b + 1) :
    ∑ k ∈ Finset.Icc a (b + 1), f k = (∑ k ∈ Finset.Icc a b, f k) + f (b + 1) := by
  have hs : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hs, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]

private lemma prod_Icc_int_succ_top (f : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b + 1) :
    ∏ k ∈ Finset.Icc a (b + 1), f k = (∏ k ∈ Finset.Icc a b, f k) * f (b + 1) := by
  have hs : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hs, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), mul_comm]

private lemma sum_Icc_int_cons (f : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, f k = f a + ∑ k ∈ Finset.Icc (a + 1) b, f k := by
  have hs : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hs, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]

private lemma prod_Icc_int_cons (f : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∏ k ∈ Finset.Icc a b, f k = f a * ∏ k ∈ Finset.Icc (a + 1) b, f k := by
  have hs : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hs, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]

private lemma prod_range_int_eq_prod_Icc (b : ℤ → ℝ) (m : ℤ) (j : ℕ) :
    ∏ t ∈ Finset.range j, b (m + (t : ℤ)) = ∏ i ∈ Finset.Icc m (m + (j : ℤ) - 1), b i := by
  refine Finset.prod_nbij' (fun t : ℕ ↦ m + (t : ℤ)) (fun i : ℤ ↦ (i - m).toNat) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    have ht' := Finset.mem_range.mp ht
    simp only [Finset.mem_Icc]
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    simp only [Finset.mem_range]
    omega
  · intro _ _
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    omega
  · intro _ _
    rfl

private lemma count_flatMap_arm {α : Type*} (l : List α) (f : α → List Arm) (a : Arm) :
    (l.flatMap f).count a = (l.map fun x ↦ (f x).count a).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp [List.flatMap_cons, List.count_append, ih]

/-! ### Arm-exchange involution $A \leftrightarrow B$ -/

/-- Involution exchanging `Arm.armA` and `Arm.armB`. -/
def swapArm : Arm → Arm
  | .armA => .armB
  | .armB => .armA

@[simp]
theorem swapArm_armA : swapArm .armA = .armB := by rfl

@[simp]
theorem swapArm_armB : swapArm .armB = .armA := by rfl

@[simp]
theorem swapArm_swapArm (a : Arm) : swapArm (swapArm a) = a := by
  cases a <;> rfl

private lemma count_map_swapArm_armA (W : List Arm) :
    (W.map swapArm).count Arm.armA = W.count Arm.armB := by
  induction W with
  | nil => simp
  | cons hd tl ih => cases hd <;> simp [ih]

private lemma count_map_swapArm_armB (W : List Arm) :
    (W.map swapArm).count Arm.armB = W.count Arm.armA := by
  induction W with
  | nil => simp
  | cons hd tl ih => cases hd <;> simp [ih]

private lemma stepWinProb_map_swapArm {W : List Arm} (hW : W ≠ []) (pA pB : ℝ) (i : ℕ) :
    stepWinProb (W.map swapArm) pB pA i = stepWinProb W pA pB i := by
  have hWm : W.map swapArm ≠ [] := by simpa using hW
  rw [stepWinProb_def, stepWinProb_def, periodicArm_eq_getElem hWm, periodicArm_eq_getElem hW]
  simp only [List.length_map, List.getElem_map]
  cases W[(i - 1) % W.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hW)) <;> simp

/-- Exchanging `Arm.armA` and `Arm.armB` throughout a periodic pattern `W` while swapping
`pA` and `pB` preserves the asymptotic Futurity award probability `patternFuturityProb`. -/
theorem patternFuturityProb_map_swapArm (W : List Arm) (pA pB : ℝ) :
    patternFuturityProb (W.map swapArm) pB pA = patternFuturityProb W pA pB := by
  by_cases hW : W = []
  · subst hW; simp [patternFuturityProb_def]
  · rw [patternFuturityProb_def, patternFuturityProb_def]
    dsimp only
    rw [count_map_swapArm_armA, count_map_swapArm_armB,
      Nat.add_comm (W.count Arm.armB) (W.count Arm.armA),
      mul_comm ((1 - pB) ^ W.count Arm.armB) ((1 - pA) ^ W.count Arm.armA)]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [stepWinProb_map_swapArm hW]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [stepFailProb_def, stepFailProb_def, stepWinProb_map_swapArm hW]

/-- Exchanging `Arm.armA` and `Arm.armB` throughout a periodic pattern `W` while swapping
`pA` and `pB` preserves the casino's asymptotic profit expectation `patternCasinoProfit`. -/
theorem patternCasinoProfit_map_swapArm (W : List Arm) (pA pB : ℝ) :
    patternCasinoProfit (W.map swapArm) pB pA = patternCasinoProfit W pA pB := by
  rw [patternCasinoProfit_def, patternCasinoProfit_def]
  dsimp only
  rw [count_map_swapArm_armA, count_map_swapArm_armB,
    Nat.add_comm (W.count Arm.armB) (W.count Arm.armA), patternFuturityProb_map_swapArm]
  ring

/-! ### Adjacent block-swap profit difference (Lemma 3) -/

/-- Count of `Arm.armA` in `swappedLastPattern h rRun sRun` equals $\sum_{k=1}^h r_k$. -/
theorem swappedLastPattern_count_armA (h : ℕ) (rRun sRun : Fin h → ℕ) :
    (swappedLastPattern h rRun sRun).count Arm.armA = ∑ k, rRun k := by
  rw [swappedLastPattern_def, count_flatMap_arm]
  have hmap : ((List.finRange h).map fun k ↦
      (if k.1 + 1 < h then
        List.replicate (rRun k) Arm.armA ++ List.replicate (sRun k) Arm.armB
      else
        List.replicate (sRun k) Arm.armB ++ List.replicate (rRun k) Arm.armA).count Arm.armA) =
      (List.finRange h).map rRun := by
    refine List.map_congr_left fun k _ ↦ ?_
    split_ifs <;> simp [List.count_append, List.count_replicate]
  rw [hmap, ← Fin.sum_univ_def]

/-- Count of `Arm.armB` in `swappedLastPattern h rRun sRun` equals $\sum_{k=1}^h s_k$. -/
theorem swappedLastPattern_count_armB (h : ℕ) (rRun sRun : Fin h → ℕ) :
    (swappedLastPattern h rRun sRun).count Arm.armB = ∑ k, sRun k := by
  rw [swappedLastPattern_def, count_flatMap_arm]
  have hmap : ((List.finRange h).map fun k ↦
      (if k.1 + 1 < h then
        List.replicate (rRun k) Arm.armA ++ List.replicate (sRun k) Arm.armB
      else
        List.replicate (sRun k) Arm.armB ++ List.replicate (rRun k) Arm.armA).count Arm.armB) =
      (List.finRange h).map sRun := by
    refine List.map_congr_left fun k _ ↦ ?_
    split_ifs <;> simp [List.count_append, List.count_replicate]
  rw [hmap, ← Fin.sum_univ_def]

/-- Exchanging the final $A$-block and final $B$-block of `alternatingPattern h rRun sRun` changes
the casino's asymptotic profit expectation by
$2 S (1 - b_{2h - 1})(1 - b_{2h}) \left(\sum_{j=0}^{2h-3} (-1)^j \prod_{i=1}^j b_i +
\sum_{j=1}^{2h-2} (-1)^j \prod_{i=1}^j b_{2h - 1 - i}\right)$. -/
theorem patternCasinoProfit_sub_swappedLast {h : ℕ} (hh : 0 < h) {rRun sRun : Fin h → ℕ}
    (hr : ∀ k, 0 < rRun k) (hs : ∀ k, 0 < sRun k) {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    patternCasinoProfit (alternatingPattern h rRun sRun) pA pB -
        patternCasinoProfit (swappedLastPattern h rRun sRun) pA pB =
      2 * parameterFactorS (∑ k, rRun k) (∑ k, sRun k) pA pB *
        (1 - blockTerm h rRun sRun pA pB (2 * (h : ℤ) - 1)) *
        (1 - blockTerm h rRun sRun pA pB (2 * (h : ℤ))) *
        ((∑ j ∈ Finset.Icc (0 : ℤ) (2 * (h : ℤ) - 3),
            (-1 : ℝ) ^ j.toNat * ∏ i ∈ Finset.Icc (1 : ℤ) j, blockTerm h rRun sRun pA pB i) +
          (∑ j ∈ Finset.Icc (1 : ℤ) (2 * (h : ℤ) - 2),
            (-1 : ℝ) ^ j.toNat *
              ∏ i ∈ Finset.Icc (1 : ℤ) j, blockTerm h rRun sRun pA pB (2 * (h : ℤ) - 1 - i))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
  rcases m with _ | m₀
  · have hrot : swappedLastPattern 1 rRun sRun =
        (alternatingPattern 1 rRun sRun).rotate (rRun 0) := by
      rw [swappedLastPattern_def, alternatingPattern_def]
      have hfr : List.finRange 1 = [0] := rfl
      rw [hfr]
      simp only [Fin.val_zero, zero_add, lt_self_iff_false, ↓reduceIte, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      simpa using
        (List.rotate_append_length_eq (List.replicate (rRun 0) Arm.armA)
          (List.replicate (sRun 0) Arm.armB)).symm
    rw [hrot, patternCasinoProfit_rotate, sub_self]
    have hempty1 : Finset.Icc (0 : ℤ) (2 * ((0 + 1 : ℕ) : ℤ) - 3) = ∅ := by decide
    have hempty2 : Finset.Icc (1 : ℤ) (2 * ((0 + 1 : ℕ) : ℤ) - 2) = ∅ := by decide
    rw [hempty1, hempty2, Finset.sum_empty, Finset.sum_empty, add_zero, mul_zero]
  · let m := m₀ + 1
    have hm_pos : 0 < m := Nat.succ_pos m₀
    let h' := m + 1
    change patternCasinoProfit (alternatingPattern h' rRun sRun) pA pB -
        patternCasinoProfit (swappedLastPattern h' rRun sRun) pA pB = _
    let rRun₀ : Fin m → ℕ := fun k ↦ rRun k.castSucc
    let sRun' : Fin m → ℕ := fun k ↦
      if k = Fin.last m₀ then sRun k.castSucc + sRun (Fin.last m) else sRun k.castSucc
    let rRun' : Fin m → ℕ := fun k ↦
      if k = 0 then rRun (Fin.last m) + rRun₀ 0 else rRun₀ k
    have hr' : ∀ k, 0 < rRun' k := by
      intro k
      dsimp [rRun', rRun₀]
      split_ifs <;> [exact Nat.add_pos_left (hr _) _; exact hr _]
    have hs' : ∀ k, 0 < sRun' k := by
      intro k
      dsimp [sRun']
      split_ifs <;> [exact Nat.add_pos_left (hs _) _; exact hs _]
    have hswap_split : swappedLastPattern h' rRun sRun =
        alternatingPattern m rRun₀ sRun' ++ List.replicate (rRun (Fin.last m)) Arm.armA := by
      rw [swappedLastPattern_def, alternatingPattern_def]
      dsimp [h', m]
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton]
      have hlast_false : ¬ (Fin.last (m₀ + 1)).1 + 1 < m₀ + 1 + 1 := by simp [Fin.last]
      simp only [hlast_false, ↓reduceIte]
      have hinit_true : (((List.finRange (m₀ + 1)).map Fin.castSucc).flatMap fun k ↦
          if k.1 + 1 < m₀ + 1 + 1 then
            List.replicate (rRun k) Arm.armA ++ List.replicate (sRun k) Arm.armB
          else
            List.replicate (sRun k) Arm.armB ++ List.replicate (rRun k) Arm.armA) =
          (List.finRange (m₀ + 1)).flatMap fun k ↦
            List.replicate (rRun k.castSucc) Arm.armA ++
              List.replicate (sRun k.castSucc) Arm.armB := by
        rw [List.flatMap_map]
        refine List.flatMap_congr fun k _ ↦ ?_
        have hlt : k.castSucc.1 + 1 < m₀ + 1 + 1 := by simp [Fin.val_castSucc]; omega
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot
      rw [hinit_true, List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton,
        List.flatMap_append, List.flatMap_singleton]
      have hpre_eq : (((List.finRange m₀).map Fin.castSucc).flatMap fun k ↦
          List.replicate (rRun k.castSucc) Arm.armA ++
            List.replicate (sRun k.castSucc) Arm.armB) =
          ((List.finRange m₀).map Fin.castSucc).flatMap fun k ↦
            List.replicate (rRun₀ k) Arm.armA ++ List.replicate (sRun' k) Arm.armB := by
        rw [List.flatMap_map, List.flatMap_map]
        refine List.flatMap_congr fun k _ ↦ ?_
        have hne : k.castSucc ≠ Fin.last m₀ := fun heq ↦ by
          have := congrArg Fin.val heq
          simp [Fin.val_castSucc, Fin.last] at this
          omega
        simp [rRun₀, sRun', hne]
      rw [hpre_eq]
      dsimp only [rRun₀, sRun', m]
      simp only [↓reduceIte, List.replicate_add, List.append_assoc]
    have hfront_merge : List.replicate (rRun (Fin.last m)) Arm.armA ++
        alternatingPattern m rRun₀ sRun' = alternatingPattern m rRun' sRun' := by
      rw [alternatingPattern_def, alternatingPattern_def]
      dsimp [m]
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_cons]
      have htail : (((List.finRange m₀).map Fin.succ).flatMap fun k ↦
          List.replicate (rRun₀ k) Arm.armA ++ List.replicate (sRun' k) Arm.armB) =
          ((List.finRange m₀).map Fin.succ).flatMap fun k ↦
            List.replicate (rRun' k) Arm.armA ++ List.replicate (sRun' k) Arm.armB := by
        rw [List.flatMap_map, List.flatMap_map]
        refine List.flatMap_congr fun k _ ↦ ?_
        simp [rRun', Fin.succ_ne_zero]
      rw [htail]
      dsimp only [rRun', rRun₀, m]
      simp only [↓reduceIte, List.replicate_add, List.append_assoc]
    let rotLen := (alternatingPattern m rRun₀ sRun').length
    have hrot_eq : (swappedLastPattern h' rRun sRun).rotate rotLen =
        alternatingPattern m rRun' sRun' := by
      rw [hswap_split, List.rotate_append_length_eq, hfront_merge]
    have hr_sum_eq : ∑ k, rRun' k = ∑ k, rRun k := by
      rw [← alternatingPattern_count_armA m rRun' sRun', ← hrot_eq,
        (List.rotate_perm _ _).count_eq Arm.armA, swappedLastPattern_count_armA]
    have hs_sum_eq : ∑ k, sRun' k = ∑ k, sRun k := by
      rw [← alternatingPattern_count_armB m rRun' sRun', ← hrot_eq,
        (List.rotate_perm _ _).count_eq Arm.armB, swappedLastPattern_count_armB]
    rw [← patternCasinoProfit_rotate (swappedLastPattern h' rRun sRun) rotLen pA pB, hrot_eq,
      patternCasinoProfit_alternatingPattern hh hr hs hpA0 hpA1 hpB0 hpB1,
      patternCasinoProfit_alternatingPattern hm_pos hr' hs' hpA0 hpA1 hpB0 hpB1,
      hr_sum_eq, hs_sum_eq]
    let b := blockTerm h' rRun sRun pA pB
    let b' := blockTerm m rRun' sRun' pA pB
    let N : ℤ := 2 * (m : ℤ)
    have hN_ge : (2 : ℤ) ≤ N := by dsimp [N, m]; omega
    have h2h_eq : 2 * (h' : ℤ) = N + 2 := by dsimp [h', N]; ring
    have hb'1 : b' 1 = b (N + 1) * b 1 := by
      have h1 : b' 1 = (-1 : ℝ) ^ rRun' 0 * (1 - pA) ^ rRun' 0 := by
        simpa [b'] using blockTerm_odd m rRun' sRun' pA pB 0
      have h2 : b (N + 1) = (-1 : ℝ) ^ rRun (Fin.last m) * (1 - pA) ^ rRun (Fin.last m) := by
        simpa [b, N, Fin.last] using blockTerm_odd h' rRun sRun pA pB (Fin.last m)
      have h3 : b 1 = (-1 : ℝ) ^ rRun 0 * (1 - pA) ^ rRun 0 := by
        simpa [b] using blockTerm_odd h' rRun sRun pA pB 0
      rw [h1, h2, h3]
      dsimp [rRun', rRun₀]
      rw [pow_add, pow_add]
      ring
    have hb'N : b' N = b N * b (N + 2) := by
      have h1 : b' N = (-1 : ℝ) ^ sRun' (Fin.last m₀) * (1 - pB) ^ sRun' (Fin.last m₀) := by
        have hidx : N = 2 * (((Fin.last m₀).1 : ℤ) + 1) := by dsimp [N, m, Fin.last]
        dsimp only [b']
        rw [hidx, blockTerm_even]
      have h2 : b N =
          (-1 : ℝ) ^ sRun (Fin.last m₀).castSucc * (1 - pB) ^ sRun (Fin.last m₀).castSucc := by
        have hidx : N = 2 * (((Fin.last m₀).castSucc.1 : ℤ) + 1) := by dsimp [N, m, Fin.last]
        dsimp only [b]
        rw [hidx, blockTerm_even]
      have h3 : b (N + 2) = (-1 : ℝ) ^ sRun (Fin.last m) * (1 - pB) ^ sRun (Fin.last m) := by
        have hidx : N + 2 = 2 * (((Fin.last m).1 : ℤ) + 1) := by dsimp [N, Fin.last]; ring
        dsimp only [b]
        rw [hidx, blockTerm_even]
      rw [h1, h2, h3]
      dsimp [sRun']
      simp only [↓reduceIte, pow_add]
      ring
    have hb'_mid : ∀ i ∈ Finset.Icc (2 : ℤ) (N - 1), b' i = b i := by
      intro i hi
      simp only [Finset.mem_Icc] at hi
      let n : ℕ := (i - 1).toNat
      have hn_eq : (n : ℤ) = i - 1 := Int.toNat_of_nonneg (by omega)
      have hn_lt : n < 2 * m - 1 := by omega
      let k : Fin m := ⟨n / 2, by omega⟩
      dsimp only [b', b]
      by_cases hpar : n % 2 = 0
      · have hi_eq : i = 2 * (k.1 : ℤ) + 1 := by dsimp [k]; omega
        have hi_eq' : i = 2 * (k.castSucc.1 : ℤ) + 1 := by simp [Fin.val_castSucc, hi_eq]
        have hne0 : k ≠ 0 := by
          intro hk0
          have : k.1 = 0 := congrArg Fin.val hk0
          dsimp [k] at this
          omega
        conv_lhs => rw [hi_eq, blockTerm_odd]
        conv_rhs => rw [hi_eq', blockTerm_odd]
        simp [rRun', rRun₀, hne0]
      · have hi_eq : i = 2 * ((k.1 : ℤ) + 1) := by dsimp [k]; omega
        have hi_eq' : i = 2 * ((k.castSucc.1 : ℤ) + 1) := by simp [Fin.val_castSucc, hi_eq]
        have hne_last : k ≠ Fin.last m₀ := by
          intro hkl
          have : k.1 = m₀ := congrArg Fin.val hkl
          dsimp [k] at this
          omega
        conv_lhs => rw [hi_eq, blockTerm_even]
        conv_rhs => rw [hi_eq', blockTerm_even]
        simp [sRun', hne_last]
    set P := blockPeriodProd h' b
    have hP_eq : blockPeriodProd m b' = P := by
      dsimp only [P, b, b']
      rw [blockPeriodProd_blockTerm m, blockPeriodProd_blockTerm h', hr_sum_eq, hs_sum_eq]
    have hL_pos : 0 < (∑ k, rRun k) + ∑ k, sRun k := by
      have := hr 0
      have hle : rRun 0 ≤ ∑ k, rRun k :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
      omega
    have hP1 : 1 - P ≠ 0 := by
      dsimp only [P, b]
      rw [blockPeriodProd_blockTerm h']
      exact one_sub_signed_period_ne_zero hL_pos hpA0 hpA1 hpB0 hpB1
    let Y := blockPolyY h' b
    let Y' := blockPolyY m b'
    have hY_per : ∀ r : ℤ, Y (r + (N + 2)) = Y r := by
      intro r
      rw [← h2h_eq]
      exact blockPolyY_periodic (blockTerm_periodic h' rRun sRun pA pB) r
    have hY'_per : ∀ r : ℤ, Y' (r + N) = Y' r :=
      blockPolyY_periodic (blockTerm_periodic m rRun' sRun' pA pB)
    have hY_step : ∀ r : ℤ, Y r + b r * Y (r + 1) = 1 - P :=
      blockPolyY_step hh (blockTerm_periodic h' rRun sRun pA pB)
    have hY'_step : ∀ r : ℤ, Y' r + b' r * Y' (r + 1) = 1 - P := by
      intro r
      rw [← hP_eq]
      exact blockPolyY_step hm_pos (blockTerm_periodic m rRun' sRun' pA pB) r
    let Ytilde : ℤ → ℝ := fun r ↦
      if r = 1 then (1 - P) * (1 - b (N + 1)) + b (N + 1) * Y 1 else Y r
    let Δ : ℤ → ℝ := fun r ↦ Ytilde r - Y' r
    have hΔ_mid : ∀ r ∈ Finset.Icc (1 : ℤ) (N - 1), Δ r = -b' r * Δ (r + 1) := by
      intro r hr_mem
      simp only [Finset.mem_Icc] at hr_mem
      dsimp [Δ, Ytilde]
      have hr1_ne : r + 1 ≠ 1 := by omega
      simp only [hr1_ne, ↓reduceIte]
      by_cases hr_one : r = 1
      · subst hr_one
        simp only [↓reduceIte, hb'1]
        have hs1 := hY_step 1
        have hs1' := hY'_step 1
        rw [hb'1] at hs1'
        linear_combination b (N + 1) * hs1 - hs1'
      · simp only [hr_one, ↓reduceIte]
        have hbm : b' r = b r := hb'_mid r (Finset.mem_Icc.mpr ⟨by omega, hr_mem.2⟩)
        have hsr := hY_step r
        have hsr' := hY'_step r
        rw [hbm] at hsr' ⊢
        linarith
    have hΔ_iter : ∀ d : ℕ, (hd : (d : ℤ) ≤ N - 1) →
        Δ (N - (d : ℤ)) =
          (-1 : ℝ) ^ d * (∏ i ∈ Finset.Icc (N - (d : ℤ)) (N - 1), b' i) * Δ N := by
      intro d
      induction d with
      | zero =>
        intro _
        simp
      | succ d ih =>
        intro hd
        have hstep_r := hΔ_mid (N - ((d + 1 : ℕ) : ℤ)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hnext : N - ((d + 1 : ℕ) : ℤ) + 1 = N - (d : ℤ) := by push_cast; ring
        rw [hstep_r, hnext, ih (by omega)]
        have hprod_ins : b' (N - ((d + 1 : ℕ) : ℤ)) *
            (∏ i ∈ Finset.Icc (N - (d : ℤ)) (N - 1), b' i) =
            ∏ i ∈ Finset.Icc (N - ((d + 1 : ℕ) : ℤ)) (N - 1), b' i := by
          rw [prod_Icc_int_cons b' (by omega : N - ((d + 1 : ℕ) : ℤ) ≤ N - 1), hnext]
        rw [pow_succ]
        linear_combination -((-1 : ℝ) ^ d * Δ N) * hprod_ins
    have hΔN_wrap : Δ N + b' N * Δ 1 = -(1 - P) * b N * (1 - b (N + 1)) * (1 - b (N + 2)) := by
      have hYN := hY_step N
      have hYN1 := hY_step (N + 1)
      rw [show N + 1 + 1 = N + 2 by ring] at hYN1
      have hYN2 := hY_step (N + 2)
      have hYN3 : Y (N + 2 + 1) = Y 1 := by
        simpa [show N + 2 + 1 = 1 + (N + 2) by ring] using hY_per 1
      rw [hYN3] at hYN2
      have hY'N := hY'_step N
      have hY'N1 : Y' (N + 1) = Y' 1 := by
        simpa [show N + 1 = 1 + N by ring] using hY'_per 1
      rw [hY'N1] at hY'N
      have hN_ne1 : N ≠ 1 := by omega
      dsimp [Δ, Ytilde]
      simp only [hN_ne1, ↓reduceIte, hb'N]
      rw [hb'N] at hY'N
      linear_combination hYN - b N * hYN1 + b N * b (N + 1) * hYN2 - hY'N
    have hΔ1_rel : b' N * Δ 1 = -P * Δ N := by
      have hd1 := hΔ_iter (2 * m - 1) (by dsimp [N]; omega)
      have harg : N - ((2 * m - 1 : ℕ) : ℤ) = 1 := by dsimp [N]; omega
      rw [harg] at hd1
      have hodd_sign : (-1 : ℝ) ^ (2 * m - 1) = -1 := by
        rw [show 2 * m - 1 = 2 * m₀ + 1 by dsimp [m]; omega, pow_add, pow_mul, neg_one_sq]
        norm_num
      have hprod_full : (∏ i ∈ Finset.Icc (1 : ℤ) (N - 1), b' i) * b' N = P := by
        have htop := prod_Icc_int_succ_top b' (a := 1) (b := N - 1) (by omega)
        rw [show N - 1 + 1 = N by ring] at htop
        rw [← htop, ← blockPeriodProd_eq_prod_Icc m b', hP_eq]
      rw [hd1, hodd_sign]
      linear_combination -Δ N * hprod_full
    have hΔN_val : Δ N = -b N * (1 - b (N + 1)) * (1 - b (N + 2)) := by
      apply mul_left_cancel₀ hP1
      linear_combination hΔN_wrap - hΔ1_rel
    have hQ_diff : structureFactorQ h' rRun sRun pA pB - structureFactorQ m rRun' sRun' pA pB =
        (1 - b (N + 1)) * (1 - b (N + 2)) *
          ((∑ j ∈ Finset.Icc (0 : ℤ) (N - 1), (-1 : ℝ) ^ j.toNat * ∏ i ∈ Finset.Icc 1 j, b i) +
            (∑ j ∈ Finset.Icc (1 : ℤ) N,
              (-1 : ℝ) ^ j.toNat * ∏ i ∈ Finset.Icc 1 j, b (N + 1 - i))) := by
      rw [structureFactorQ_eq_sum_blockPolyY hh, structureFactorQ_eq_sum_blockPolyY hm_pos]
      change (∑ r ∈ Finset.Icc 1 (2 * (h' : ℤ)), Y r - (h' : ℝ) * (1 - P)) -
          (∑ r ∈ Finset.Icc 1 N, Y' r - (m : ℝ) * (1 - blockPeriodProd m b')) = _
      rw [h2h_eq, hP_eq]
      have hsumY_split : ∑ r ∈ Finset.Icc 1 (N + 2), Y r =
          (∑ r ∈ Finset.Icc 1 N, Ytilde r) + (Y 1 - Ytilde 1) + Y (N + 1) + Y (N + 2) := by
        rw [show N + 2 = (N + 1) + 1 by ring, sum_Icc_int_succ_top Y (by omega),
          sum_Icc_int_succ_top Y (by omega)]
        have h1_split : ∑ r ∈ Finset.Icc 1 N, Y r - ∑ r ∈ Finset.Icc 1 N, Ytilde r =
            Y 1 - Ytilde 1 := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 1]
          · intro r _ hne
            dsimp [Ytilde]
            simp only [hne, ↓reduceIte, sub_self]
          · intro hnot
            exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hnot
        linarith
      have htail_Y : (Y 1 - Ytilde 1) + Y (N + 1) + Y (N + 2) - (1 - P) =
          (1 - b (N + 1)) * (1 - b (N + 2)) * Y 1 := by
        have hYN1 := hY_step (N + 1)
        rw [show N + 1 + 1 = N + 2 by ring] at hYN1
        have hYN2 := hY_step (N + 2)
        have hYN3 : Y (N + 2 + 1) = Y 1 := by
          simpa [show N + 2 + 1 = 1 + (N + 2) by ring] using hY_per 1
        rw [hYN3] at hYN2
        dsimp [Ytilde]
        linear_combination hYN1 + (1 - b (N + 1)) * hYN2
      have hm_cast : (h' : ℝ) = (m : ℝ) + 1 := by dsimp [h']; push_cast; rfl
      have hstep1 : (∑ r ∈ Finset.Icc 1 (N + 2), Y r - (h' : ℝ) * (1 - P)) -
          (∑ r ∈ Finset.Icc 1 N, Y' r - (m : ℝ) * (1 - P)) =
          Δ 1 + (∑ r ∈ Finset.Icc 2 N, Δ r) + (1 - b (N + 1)) * (1 - b (N + 2)) * Y 1 := by
        have hΔ_sum : ∑ r ∈ Finset.Icc 1 N, Ytilde r - ∑ r ∈ Finset.Icc 1 N, Y' r =
            Δ 1 + ∑ r ∈ Finset.Icc 2 N, Δ r := by
          rw [← Finset.sum_sub_distrib, sum_Icc_int_cons Δ (by omega : (1 : ℤ) ≤ N),
            show (1 : ℤ) + 1 = 2 by rfl]
        rw [hsumY_split, hm_cast]
        linarith
      rw [hstep1]
      have hY1_expand : Y 1 =
          (∑ j ∈ Finset.Icc (0 : ℤ) (N - 1), (-1 : ℝ) ^ j.toNat * ∏ i ∈ Finset.Icc 1 j, b i) +
            (∏ i ∈ Finset.Icc 1 N, b i) - b (N + 1) * (∏ i ∈ Finset.Icc 1 N, b i) := by
        have hbij : Y 1 = ∑ j ∈ Finset.Icc (0 : ℤ) (N + 1),
            (-1 : ℝ) ^ j.toNat * ∏ i ∈ Finset.Icc 1 j, b i := by
          dsimp [Y]
          rw [blockPolyY_def]
          refine Finset.sum_nbij' (fun j : ℕ ↦ (j : ℤ)) Int.toNat ?_ ?_ ?_ ?_ ?_
          · intro j hj
            have hj' := Finset.mem_range.mp hj
            simp only [Finset.mem_Icc]
            dsimp [h', N] at hj' ⊢
            omega
          · intro j hj
            simp only [Finset.mem_Icc] at hj
            simp only [Finset.mem_range]
            dsimp [h', N] at hj ⊢
            omega
          · intro _ _; simp
          · intro j hj
            simp only [Finset.mem_Icc] at hj
            exact Int.toNat_of_nonneg hj.1
          · intro j _
            simp only [Int.toNat_natCast]
            rw [prod_range_int_eq_prod_Icc]
            exact congrArg ((-1 : ℝ) ^ j * ·)
              (congrArg (fun u ↦ ∏ i ∈ Finset.Icc 1 u, b i) (by ring))
        rw [hbij, sum_Icc_int_succ_top _ (by omega),
          show N = (N - 1) + 1 by ring, sum_Icc_int_succ_top _ (by omega)]
        rw [show (N - 1) + 1 = N by ring]
        have hN_sign : (-1 : ℝ) ^ N.toNat = 1 := by
          rw [show N.toNat = 2 * m by dsimp [N]; omega, pow_mul, neg_one_sq, one_pow]
        have hN1_sign : (-1 : ℝ) ^ (N + 1).toNat = -1 := by
          rw [show (N + 1).toNat = 2 * m + 1 by dsimp [N]; omega, pow_add, pow_mul, neg_one_sq]
          norm_num
        have hN1_prod : ∏ i ∈ Finset.Icc 1 (N + 1), b i =
            (∏ i ∈ Finset.Icc 1 N, b i) * b (N + 1) :=
          prod_Icc_int_succ_top b (by omega)
        rw [hN_sign, hN1_sign, hN1_prod]
        ring
      have hΔ1_val : Δ 1 =
          (1 - b (N + 1)) * (1 - b (N + 2)) * (b (N + 1) * ∏ i ∈ Finset.Icc 1 N, b i) := by
        have hd1 := hΔ_iter (2 * m - 1) (by dsimp [N]; omega)
        have harg : N - ((2 * m - 1 : ℕ) : ℤ) = 1 := by dsimp [N]; omega
        rw [harg] at hd1
        have hodd_sign : (-1 : ℝ) ^ (2 * m - 1) = -1 := by
          rw [show 2 * m - 1 = 2 * m₀ + 1 by dsimp [m]; omega, pow_add, pow_mul, neg_one_sq]
          norm_num
        have hp_split : ∏ i ∈ Finset.Icc (1 : ℤ) (N - 1), b' i =
            b (N + 1) * ∏ i ∈ Finset.Icc (1 : ℤ) (N - 1), b i := by
          rw [prod_Icc_int_cons b' (by omega : (1 : ℤ) ≤ N - 1),
            prod_Icc_int_cons b (by omega : (1 : ℤ) ≤ N - 1),
            show (1 : ℤ) + 1 = 2 by rfl, hb'1, mul_assoc]
          congr 2
          exact Finset.prod_congr rfl fun i hi ↦ hb'_mid i hi
        have hp_top : (∏ i ∈ Finset.Icc (1 : ℤ) (N - 1), b i) * b N =
            ∏ i ∈ Finset.Icc 1 N, b i := by
          have := prod_Icc_int_succ_top b (a := 1) (b := N - 1) (by omega)
          rw [show N - 1 + 1 = N by ring] at this
          exact this.symm
        rw [hd1, hodd_sign, hp_split, hΔN_val]
        linear_combination (1 - b (N + 1)) * (1 - b (N + 2)) * b (N + 1) * hp_top
      have hΔ_sum2 : (∑ r ∈ Finset.Icc 2 N, Δ r) +
          (1 - b (N + 1)) * (1 - b (N + 2)) * (∏ i ∈ Finset.Icc 1 N, b i) =
          (1 - b (N + 1)) * (1 - b (N + 2)) *
            ∑ j ∈ Finset.Icc (1 : ℤ) N,
              (-1 : ℝ) ^ j.toNat * ∏ i ∈ Finset.Icc 1 j, b (N + 1 - i) := by
        have hr_term : ∀ r ∈ Finset.Icc 2 N, Δ r =
            (1 - b (N + 1)) * (1 - b (N + 2)) *
              ((-1 : ℝ) ^ (N + 1 - r).toNat * ∏ i ∈ Finset.Icc r N, b i) := by
          intro r hr_mem
          simp only [Finset.mem_Icc] at hr_mem
          have hd := hΔ_iter (N - r).toNat (by omega)
          have hsub : N - ((N - r).toNat : ℤ) = r := by omega
          rw [hsub] at hd
          have hp_mid : ∏ i ∈ Finset.Icc r (N - 1), b' i = ∏ i ∈ Finset.Icc r (N - 1), b i :=
            Finset.prod_congr rfl fun i hi ↦ hb'_mid i
              (Finset.mem_Icc.mpr ⟨by simp only [Finset.mem_Icc] at hi; omega,
                (Finset.mem_Icc.mp hi).2⟩)
          have hp_top : (∏ i ∈ Finset.Icc r (N - 1), b i) * b N = ∏ i ∈ Finset.Icc r N, b i := by
            have := prod_Icc_int_succ_top b (a := r) (b := N - 1) (by omega)
            rw [show N - 1 + 1 = N by ring] at this
            exact this.symm
          have hsign : -(-1 : ℝ) ^ (N - r).toNat = (-1 : ℝ) ^ (N + 1 - r).toNat := by
            rw [show (N + 1 - r).toNat = (N - r).toNat + 1 by omega, pow_succ]
            ring
          rw [hd, hp_mid, hΔN_val]
          calc (-1 : ℝ) ^ (N - r).toNat * (∏ i ∈ Finset.Icc r (N - 1), b i) *
                (-b N * (1 - b (N + 1)) * (1 - b (N + 2)))
            _ = (1 - b (N + 1)) * (1 - b (N + 2)) * (-(-1 : ℝ) ^ (N - r).toNat) *
                ((∏ i ∈ Finset.Icc r (N - 1), b i) * b N) := by ring
            _ = (1 - b (N + 1)) * (1 - b (N + 2)) *
                ((-1 : ℝ) ^ (N + 1 - r).toNat * ∏ i ∈ Finset.Icc r N, b i) := by
                rw [hsign, hp_top]; ring
        rw [Finset.sum_congr rfl hr_term, ← Finset.mul_sum]
        have hN_sign : (-1 : ℝ) ^ N.toNat = 1 := by
          rw [show N.toNat = 2 * m by dsimp [N]; omega, pow_mul, neg_one_sq, one_pow]
        have hfull_r : (∑ r ∈ Finset.Icc 2 N,
            (-1 : ℝ) ^ (N + 1 - r).toNat * ∏ i ∈ Finset.Icc r N, b i) +
            ∏ i ∈ Finset.Icc 1 N, b i =
            ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (N + 1 - r).toNat * ∏ i ∈ Finset.Icc r N, b i := by
          rw [sum_Icc_int_cons
            (fun r ↦ (-1 : ℝ) ^ (N + 1 - r).toNat * ∏ i ∈ Finset.Icc r N, b i)
            (by omega : (1 : ℤ) ≤ N)]
          rw [show (1 : ℤ) + 1 = 2 by rfl, show N + 1 - 1 = N by ring, hN_sign, one_mul, add_comm]
        have hrev : (∑ r ∈ Finset.Icc 1 N,
            (-1 : ℝ) ^ (N + 1 - r).toNat * ∏ i ∈ Finset.Icc r N, b i) =
            ∑ j ∈ Finset.Icc (1 : ℤ) N,
              (-1 : ℝ) ^ j.toNat * ∏ i ∈ Finset.Icc 1 j, b (N + 1 - i) := by
          refine Finset.sum_nbij' (fun r ↦ N + 1 - r) (fun j ↦ N + 1 - j) ?_ ?_ ?_ ?_ ?_
          · intro r hr_m; simp only [Finset.mem_Icc] at hr_m ⊢; omega
          · intro j hj_m; simp only [Finset.mem_Icc] at hj_m ⊢; omega
          · intro _ _; ring
          · intro _ _; ring
          · intro r hr_m
            simp only [Finset.mem_Icc] at hr_m
            congr 1
            refine Finset.prod_nbij' (fun i ↦ N + 1 - i) (fun t ↦ N + 1 - t) ?_ ?_ ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
            · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
            · intro _ _; ring
            · intro _ _; ring
            · intro i _; exact congrArg b (by ring)
        rw [← mul_add, hfull_r, hrev]
      rw [hΔ1_val, hY1_expand]
      linear_combination hΔ_sum2
    have h1_idx : 2 * (((m₀ + 1).succ : ℕ) : ℤ) - 1 = N + 1 := by dsimp [N, m]; omega
    have h2_idx : 2 * (((m₀ + 1).succ : ℕ) : ℤ) = N + 2 := h2h_eq
    have h3_idx : 2 * (((m₀ + 1).succ : ℕ) : ℤ) - 3 = N - 1 := by dsimp [N, m]; omega
    have h4_idx : 2 * (((m₀ + 1).succ : ℕ) : ℤ) - 2 = N := by dsimp [N, m]; omega
    rw [h3_idx, h4_idx, h1_idx, h2_idx]
    change 2 * structureFactorQ h' rRun sRun pA pB *
          parameterFactorS (∑ k, rRun k) (∑ k, sRun k) pA pB -
        2 * structureFactorQ m rRun' sRun' pA pB *
          parameterFactorS (∑ k, rRun k) (∑ k, sRun k) pA pB =
      2 * parameterFactorS (∑ k, rRun k) (∑ k, sRun k) pA pB *
        (1 - b (N + 1)) * (1 - b (N + 2)) * _
    linear_combination 2 * parameterFactorS (∑ k, rRun k) (∑ k, sRun k) pA pB * hQ_diff

/-! ### Coalesced run lengths and telescoping decomposition across $D_k$ -/

/-- If every run length `run j` is positive and $k \le h$, then every `coalescedRun` entry is
positive. -/
theorem coalescedRun_pos {h k : ℕ} (hkh : k ≤ h) {run : Fin h → ℕ}
    (hpos : ∀ j, 0 < run j) (i : Fin k) :
    0 < coalescedRun h run k hkh i := by
  rw [coalescedRun_def]
  split_ifs with hlt
  · exact hpos _
  · have hi_mem : (⟨i.1, Nat.lt_of_lt_of_le i.2 hkh⟩ : Fin h) ∈
        Finset.univ.filter (fun j : Fin h ↦ k ≤ j.1 + 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    exact lt_of_lt_of_le (hpos _) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi_mem)

/-- For $1 \le k \le h$, the sum of `coalescedRun h run k hkh` equals the total sum
$\sum_j \mathrm{run}_j$. -/
theorem coalescedRun_sum {h k : ℕ} (hk1 : 1 ≤ k) (hkh : k ≤ h) (run : Fin h → ℕ) :
    ∑ i : Fin k, coalescedRun h run k hkh i = ∑ j : Fin h, run j := by
  have hcount : (partiallyMergedPattern h run (fun _ ↦ 0) k).count Arm.armA =
      ∑ i : Fin k, coalescedRun h run k hkh i := by
    rw [partiallyMergedPattern_eq_alternatingPattern hk1 hkh run (fun _ ↦ 0),
      alternatingPattern_count_armA]
  rw [← hcount, partiallyMergedPattern_def, List.count_append, List.count_append,
    List.count_replicate, List.count_replicate]
  simp only [beq_self_eq_true, ↓reduceIte, Finset.sum_const_zero, List.replicate_zero]
  rw [count_flatMap_arm]
  have hmap : (((List.finRange h).filter (fun j : Fin h ↦ decide (j.1 + 1 < k))).map fun j ↦
      (List.replicate (run j) Arm.armA ++ ([] : List Arm)).count Arm.armA) =
      ((List.finRange h).filter (fun j : Fin h ↦ decide (j.1 + 1 < k))).map run := by
    refine List.map_congr_left fun j _ ↦ ?_
    simp
  rw [hmap]
  have hsum_list :
      (((List.finRange h).filter (fun j : Fin h ↦ decide (j.1 + 1 < k))).map run).sum =
      ∑ j ∈ Finset.univ.filter (fun j : Fin h ↦ j.1 + 1 < k), run j := by
    rw [Finset.sum_filter, Fin.sum_univ_def]
    clear hcount hmap
    induction (List.finRange h) with
    | nil => simp
    | cons a tl ih =>
      by_cases ha : a.1 + 1 < k <;> simp [ha, ih]
  rw [hsum_list]
  have hpart : (∑ j ∈ Finset.univ.filter (fun j : Fin h ↦ j.1 + 1 < k), run j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin h ↦ k ≤ j.1 + 1), run j) =
      ∑ j : Fin h, run j := by
    rw [← Finset.sum_union]
    · refine congrArg (∑ j ∈ ·, run j) ?_
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      omega
  simpa using hpart

/-- Closed-form casino profit expectation for each intermediate coalesced pattern
`partiallyMergedPattern h rRun sRun k` ($1 \le k \le h$). -/
theorem patternCasinoProfit_partiallyMergedPattern {h k : ℕ} (hk1 : 1 ≤ k) (hkh : k ≤ h)
    {rRun sRun : Fin h → ℕ} (hr : ∀ j, 0 < rRun j) (hs : ∀ j, 0 < sRun j) {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    patternCasinoProfit (partiallyMergedPattern h rRun sRun k) pA pB =
      2 * structureFactorQ k (coalescedRun h rRun k hkh) (coalescedRun h sRun k hkh) pA pB *
        parameterFactorS (∑ j, rRun j) (∑ j, sRun j) pA pB := by
  rw [partiallyMergedPattern_eq_alternatingPattern hk1 hkh,
    patternCasinoProfit_alternatingPattern hk1 (coalescedRun_pos hkh hr) (coalescedRun_pos hkh hs)
      hpA0 hpA1 hpB0 hpB1,
    coalescedRun_sum hk1 hkh rRun, coalescedRun_sum hk1 hkh sRun]

/-- Telescoping decomposition of the casino's asymptotic profit expectation across the coalesced
patterns $D_k = \mathrm{partiallyMergedPattern}\ h\ rRun\ sRun\ k$:
$R_D = R_{D_1} + \sum_{k=1}^{h-1} (R_{D_{k+1}} - R_{D_k})$. -/
theorem patternCasinoProfit_alternating_eq_twoBlock_add_sum_coalesced {h : ℕ} (hh : 0 < h)
    (rRun sRun : Fin h → ℕ) (pA pB : ℝ) :
    patternCasinoProfit (alternatingPattern h rRun sRun) pA pB =
      patternCasinoProfit
        (List.replicate (∑ j : Fin h, rRun j) Arm.armA ++
          List.replicate (∑ j : Fin h, sRun j) Arm.armB) pA pB +
        ∑ k ∈ Finset.Ico 1 h,
          (patternCasinoProfit (partiallyMergedPattern h rRun sRun (k + 1)) pA pB -
            patternCasinoProfit (partiallyMergedPattern h rRun sRun k) pA pB) := by
  let f : ℕ → ℝ := fun k ↦ patternCasinoProfit (partiallyMergedPattern h rRun sRun k) pA pB
  have htel : ∑ k ∈ Finset.Ico 1 h, (f (k + 1) - f k) = f h - f 1 :=
    Finset.sum_Ico_sub f hh
  dsimp only [f] at htel
  rw [htel, partiallyMergedPattern_self h hh, partiallyMergedPattern_one h]
  ring

end Papers.arxiv_2212_11766
