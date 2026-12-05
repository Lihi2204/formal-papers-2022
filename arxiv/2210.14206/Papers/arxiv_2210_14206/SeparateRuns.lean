module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Elder, Pamela E. Harris, Zoe
   Markman, Izah Tahir, Amanda Verga, "On Flattened Parking Functions", arXiv:2210.14206,
   https://arxiv.org/abs/2210.14206. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Composition
public import Papers.arxiv_2210_14206.InsertionDefs
public import Papers.arxiv_2210_14206.PermSeparateRuns

/-!
# $\mathbf{1}_r$-Insertion Flattened Parking Functions with Leading Entries in Separate Runs

This module formalizes the $\mathbf{1}_r$-insertion separate-run enumerations from Section 6 of
Elder, Harris, Markman, Tahir, and Verga, *On Flattened Parking Functions* (`arXiv:2210.14206`),
building on `PermSeparateRuns`, under standard Lean axioms.

## Main declarations

* `mem_flatInsSepRunsDistinctOnes_succ`, `flatInsSepDistinctOnesCount_eq_flattenedPermSepCount`,
  `flatInsSepDistinctOnesCount_rec`, `flatInsSepDistinctOnesCount_rec_tsum`.
* `card_flatInsSepRuns_oneRunCount_eq`, `card_flatInsSepRuns_oneRunCount_eq_composition`,
  `flatInsSepSameOneCount_eq_flattenedPermSepCount`, `flatInsSepSameOneCount_rec`,
  `flatInsSepSameOneCount_rec_tsum`.
* `flatInsSepCount_eq_sum_composition`, `flatInsSepCount_rec`, `flatInsSepCount_rec_tsum`.
* Concrete witnesses: `flatInsSepSameOneCount_one_four_two_one`,
  `flatInsSepDistinctOnesCount_one_four_two_one`, `flatInsSepCount_one_four_two_one`,
  `flatInsSepSameOneCount_one_six_three_two`, `flatInsSepDistinctOnesCount_one_six_three_two`,
  `flatInsSepCount_one_six_three_two`.

## Source correspondence

* `main.tex`, Section 6 (`\label{sec:flattened_s_in_dif_runs}`,
  lines 1290–1365): `\label{thm:s_split_v1}` (lines 1299–1317), `\label{thm:s_split_v2}`
  (lines 1321–1339), and `\label{thm:s_split_all_ways}` (lines 1341–1365).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_14206

public section

/-! ### Distinct-run ones ($\mathbf{1}_r$-insertion recursion for $h^{(s + 1)}$) -/

private lemma exists_isRunStart_le_runIndex_eq {L : ℕ} {α : Type*} [LinearOrder α]
    (w : Fin L → α) (i : Fin L) : ∃ p ≤ i, IsRunStart w p ∧ runIndex w p = runIndex w i := by
  obtain ⟨m, hm⟩ := i; refine Nat.strongRecOn m (fun m ih hm ↦ ?_) hm
  by_cases hrs : IsRunStart w ⟨m, hm⟩
  · exact ⟨⟨m, hm⟩, le_rfl, hrs, rfl⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hrs (Or.inl h0)
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    let q : Fin L' := ⟨m - 1, by omega⟩
    have hq_succ : q.succ = ⟨m, hm⟩ := Fin.ext (by simp [q]; omega)
    have hstep := runIndex_succ w q
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (hq_succ ▸ h) hrs, hq_succ] at hstep
    obtain ⟨p, hpq, hp_rs, hp_ri⟩ := ih (m - 1) (Nat.sub_lt hm_pos Nat.one_pos) q.castSucc.isLt
    exact ⟨p, hpq.trans (Fin.le_def.mpr (by dsimp [q]; omega)), hp_rs, hp_ri.trans hstep.symm⟩

private lemma entry_bounds_oneMultiset {M r : ℕ} {w : Fin (M + (oneMultiset r).card) → ℕ}
    (hw : w ∈ insertionParkingFunctions M (oneMultiset r)) (i : Fin (M + (oneMultiset r).card)) :
    1 ≤ w i ∧ (M = 0 ∨ w i ≤ M) := by
  rcases Multiset.mem_add.mp ((mem_insertionParkingFunctions_iff_wordMultiset.mp hw) ▸
      mem_wordMultiset.mpr ⟨i, rfl⟩) with hIcc | hone
  · exact ⟨(Finset.mem_Icc.mp (Finset.mem_val.mp hIcc)).1,
      Or.inr (Finset.mem_Icc.mp (Finset.mem_val.mp hIcc)).2⟩
  · rw [mem_oneMultiset] at hone; rcases Nat.eq_zero_or_pos M with rfl | _
    · exact ⟨by omega, Or.inl rfl⟩
    · exact ⟨by omega, Or.inr (by omega)⟩

private lemma inj_of_two_le_wordMultiset_eq {M r L : ℕ} {w : Fin L → ℕ}
    (hms : wordMultiset w = (Finset.Icc 1 M).val + oneMultiset r) {i j : Fin L}
    (h2 : 2 ≤ w i) (heq : w i = w j) : i = j := by
  by_contra hne
  have hge : 2 ≤ (wordMultiset w).count (w i) := by
    rw [count_wordMultiset]; exact Finset.one_lt_card.mpr ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, rfl⟩, j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩, hne⟩
  have hle : (wordMultiset w).count (w i) ≤ 1 := by
    rw [hms, Multiset.count_add, count_oneMultiset, ite_eq_right_iff.mpr (by omega), add_zero]
    exact Multiset.nodup_iff_count_le_one.mp (Finset.Icc 1 M).nodup _
  omega

/-- For `s + 1 ≥ 1`, `w ∈ flatInsSepRunsDistinctOnes M r k (s + 1)` iff no two distinct positions
with entries `≤ s + 1` share a run. -/
theorem mem_flatInsSepRunsDistinctOnes_succ {M r k s : ℕ}
    {w : Fin (M + (oneMultiset r).card) → ℕ} :
    w ∈ flatInsSepRunsDistinctOnes M r k (s + 1) ↔ w ∈ flatInsertionPFOfRuns M (oneMultiset r) k ∧
      ∀ i j, w i ≤ s + 1 → w j ≤ s + 1 → i ≠ j → runIndex w i ≠ runIndex w j := by
  rw [mem_flatInsSepRunsDistinctOnes, mem_flatInsSepRuns]; constructor
  · rintro ⟨⟨hw_runs, hsep⟩, hones⟩; refine ⟨hw_runs, fun i j hi hj hij hri ↦ ?_⟩
    have heq := hsep i j hi hj hri
    have hw_ins := (mem_flatInsertionPFOfRuns.mp hw_runs).1
    have h1 := (entry_bounds_oneMultiset hw_ins i).1
    by_cases hw1 : w i = 1
    · exact hones i j hw1 (heq.symm.trans hw1) hij hri
    · exact hij (inj_of_two_le_wordMultiset_eq
        (mem_insertionParkingFunctions_iff_wordMultiset.mp hw_ins) (by omega) heq)
  · rintro ⟨hw_runs, hdistinct⟩
    exact ⟨⟨hw_runs, fun i j hi hj hri ↦ by
      by_contra hne; exact hdistinct i j hi hj (fun h ↦ hne (h ▸ rfl)) hri⟩,
      fun i j hi hj hij ↦ hdistinct i j (by omega) (by omega) hij⟩

private lemma wordMultiset_comp_cast {L₁ L₂ : ℕ} (h : L₁ = L₂) (w : Fin L₂ → ℕ) :
    wordMultiset (w ∘ Fin.cast h) = wordMultiset w := by subst h; rfl

private lemma oneRunCount_comp_cast {L₁ L₂ : ℕ} (h : L₁ = L₂) (w : Fin L₂ → ℕ) :
    oneRunCount (w ∘ Fin.cast h) = oneRunCount w := by subst h; rfl

private lemma count_Icc_succ (M v : ℕ) :
    ((Finset.Icc 1 (M + 1)).val).count v = if 1 ≤ v ∧ v ≤ M + 1 then 1 else 0 := by
  by_cases hv : 1 ≤ v ∧ v ≤ M + 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h,
      Multiset.count_eq_one_of_mem (Finset.Icc 1 (M + 1)).nodup (Finset.mem_Icc.mpr hv)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv, Multiset.count_eq_zero]
    exact fun hm ↦ hv (Finset.mem_Icc.mp (Finset.mem_val.mp hm))

private lemma bounds_of_wordMultiset_eq {M r L : ℕ} {w : Fin L → ℕ}
    (hms : wordMultiset w = (Finset.Icc 1 (M + 1)).val + oneMultiset r) (i : Fin L) :
    1 ≤ w i ∧ w i ≤ M + 1 := by
  rcases Multiset.mem_add.mp (hms ▸ mem_wordMultiset.mpr ⟨i, rfl⟩) with h1 | h2
  · exact Finset.mem_Icc.mp (Finset.mem_val.mp h1)
  · rw [mem_oneMultiset] at h2; omega

private lemma pos_of_wordMultiset_eq {M r L : ℕ} {w : Fin L → ℕ}
    (hms : wordMultiset w = (Finset.Icc 1 (M + 1)).val + oneMultiset r) (i : Fin L) :
    1 ≤ w i := (bounds_of_wordMultiset_eq hms i).1

private lemma card_ones_of_wordMultiset_eq {M r L : ℕ} {w : Fin L → ℕ}
    (hms : wordMultiset w = (Finset.Icc 1 (M + 1)).val + oneMultiset r) :
    (Finset.univ.filter fun i : Fin L ↦ w i = 1).card = r + 1 := by
  rw [← count_wordMultiset, hms, Multiset.count_add, count_Icc_succ, count_oneMultiset]; simp; omega

private lemma card_ones_of_mem_oneMultiset {M r : ℕ} {w : Fin ((M + 1) + (oneMultiset r).card) → ℕ}
    (hw : w ∈ insertionParkingFunctions (M + 1) (oneMultiset r)) :
    (Finset.univ.filter fun i ↦ w i = 1).card = r + 1 :=
  card_ones_of_wordMultiset_eq (mem_insertionParkingFunctions_iff_wordMultiset.mp hw)

private lemma sep_len (M r : ℕ) : M + r + 1 = (M + 1) + (oneMultiset r).card := by simp; omega

private def sepWordEmb (M r : ℕ) :
    (Fin ((M + 1) + (oneMultiset r).card) → ℕ) ↪ (Fin (M + r + 1) → ℕ) :=
  ⟨(· ∘ Fin.cast (sep_len M r)), fun _ _ heq ↦ funext fun i ↦ by
    simpa using congrFun heq (Fin.cast (sep_len M r).symm i)⟩

private def sepWordFinset (M r k s : ℕ) : Finset (Fin (M + r + 1) → ℕ) :=
  (flatInsSepRuns (M + 1) r k (s + 1)).map (sepWordEmb M r)

private lemma mem_sepWordFinset {M r k s : ℕ} {w : Fin (M + r + 1) → ℕ} :
    w ∈ sepWordFinset M r k s ↔ wordMultiset w = (Finset.Icc 1 (M + 1)).val + oneMultiset r ∧
      IsFlattened w ∧ runCount w = k ∧
      ∀ i j, w i ≤ s + 1 → w j ≤ s + 1 → runIndex w i = runIndex w j → w i = w j := by
  rw [sepWordFinset, Finset.mem_map]; constructor
  · rintro ⟨w₀, hw₀, rfl⟩
    change _ ∧ _ ∧ _ ∧ ∀ i j, (w₀ ∘ Fin.cast (sep_len M r)) i ≤ s + 1 → _
    obtain ⟨hw₀_runs, hsep⟩ := mem_flatInsSepRuns.mp hw₀
    obtain ⟨hw₀_ins, hflat, hrc⟩ := mem_flatInsertionPFOfRuns.mp hw₀_runs
    exact ⟨(wordMultiset_comp_cast _ w₀).trans
      (mem_insertionParkingFunctions_iff_wordMultiset.mp hw₀_ins),
      (isFlattened_comp_cast _ w₀).mpr hflat, (runCount_comp_cast _ w₀).trans hrc,
      fun i j hi hj hri ↦ hsep _ _ hi hj (by
        change runIndex (w₀ ∘ Fin.cast _) i = runIndex (w₀ ∘ Fin.cast _) j at hri
        simpa only [runIndex_comp_cast] using hri)⟩
  · rintro ⟨hms, hflat, hrc, hsep⟩
    exact ⟨w ∘ Fin.cast (sep_len M r).symm, mem_flatInsSepRuns.mpr ⟨mem_flatInsertionPFOfRuns.mpr
      ⟨mem_insertionParkingFunctions_iff_wordMultiset.mpr ((wordMultiset_comp_cast _ w).trans hms),
       (isFlattened_comp_cast _ w).mpr hflat, (runCount_comp_cast _ w).trans hrc⟩,
      fun i j hi hj hri ↦ hsep _ _ hi hj (by simpa [runIndex_comp_cast] using hri)⟩,
      funext fun i ↦ by change w (Fin.cast _ (Fin.cast _ i)) = w i; simp⟩

private def sepDistinctFinset (M r k s : ℕ) : Finset (Fin (M + r + 1) → ℕ) :=
  (flatInsSepRunsDistinctOnes (M + 1) r k (s + 1)).map (sepWordEmb M r)

private lemma mem_sepDistinctFinset {M r k s : ℕ} {w : Fin (M + r + 1) → ℕ} :
    w ∈ sepDistinctFinset M r k s ↔ w ∈ sepWordFinset M r k s ∧
      ∀ i j, w i = 1 → w j = 1 → i ≠ j → runIndex w i ≠ runIndex w j := by
  simp only [sepDistinctFinset, sepWordFinset, Finset.mem_map, flatInsSepRunsDistinctOnes_def,
    Finset.mem_filter]
  constructor
  · rintro ⟨w₀, ⟨hw₀, h1⟩, rfl⟩; refine ⟨⟨w₀, hw₀, rfl⟩, fun i j hi hj hij hri ↦ ?_⟩
    change runIndex (w₀ ∘ Fin.cast _) i = runIndex (w₀ ∘ Fin.cast _) j at hri
    rw [runIndex_comp_cast, runIndex_comp_cast] at hri
    exact h1 _ _ hi hj (fun h ↦ hij (Fin.cast_injective _ h)) hri
  · rintro ⟨⟨w₀, hw₀, rfl⟩, h1⟩; refine ⟨w₀, ⟨hw₀, fun i j hi hj hij hri ↦ ?_⟩, rfl⟩
    refine h1 (Fin.cast (sep_len M r).symm i) (Fin.cast (sep_len M r).symm j)
      (by change w₀ (Fin.cast _ (Fin.cast _ i)) = 1; simpa using hi)
      (by change w₀ (Fin.cast _ (Fin.cast _ j)) = 1; simpa using hj)
      (fun h ↦ hij (Fin.cast_injective _ h)) ?_
    change runIndex (w₀ ∘ Fin.cast _) _ = runIndex (w₀ ∘ Fin.cast _) _
    simpa only [runIndex_comp_cast, Fin.cast_cast, Fin.cast_eq_self] using hri

private def rankOnes {L : ℕ} (w : Fin L → ℕ) (i : Fin L) : ℕ :=
  (Finset.univ.filter fun t : Fin L ↦ w t = 1 ∧ t < i).card

private lemma rankOnes_lt_of_eq_one {M r : ℕ} {w : Fin (M + r + 1) → ℕ}
    (hms : wordMultiset w = (Finset.Icc 1 (M + 1)).val + oneMultiset r)
    {i : Fin (M + r + 1)} (hi : w i = 1) : rankOnes w i < r + 1 :=
  (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun t ht ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ t, (Finset.mem_filter.mp ht).2.1⟩, fun heq ↦ by
      have hm : i ∈ Finset.univ.filter fun t : Fin (M + r + 1) ↦ w t = 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [← heq] at hm; exact lt_irrefl i (Finset.mem_filter.mp hm).2.2⟩)).trans_eq
    (card_ones_of_wordMultiset_eq hms)

private lemma rankOnes_lt_of_lt {L : ℕ} {w : Fin L → ℕ} {i j : Fin L}
    (hi : w i = 1) (hij : i < j) : rankOnes w i < rankOnes w j :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun t ht ↦ by
    obtain ⟨_, ht1, hti⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht1, hti.trans hij⟩, fun heq ↦ by
      have hm : i ∈ Finset.univ.filter fun t : Fin L ↦ w t = 1 ∧ t < j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, hij⟩
      rw [← heq] at hm; exact lt_irrefl i (Finset.mem_filter.mp hm).2.2⟩)

private def distinctToPermVal (r : ℕ) {L : ℕ} (w : Fin L → ℕ) (i : Fin L) : ℕ :=
  if w i = 1 then rankOnes w i else (w i - 2) + (r + 1)

private noncomputable def distinctToPerm {M r : ℕ} (w : Fin (M + r + 1) → ℕ)
    (hms : wordMultiset w = (Finset.Icc 1 (M + 1)).val + oneMultiset r) :
    Equiv.Perm (Fin (M + r + 1)) :=
  let f : Fin (M + r + 1) → Fin (M + r + 1) := fun i ↦ ⟨distinctToPermVal r w i, by
    have := bounds_of_wordMultiset_eq hms i; dsimp [distinctToPermVal]; split_ifs with h1
    · exact (rankOnes_lt_of_eq_one hms h1).trans_le (by omega)
    · omega⟩
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun i j hij ↦ by
    have hv : distinctToPermVal r w i = distinctToPermVal r w j := congrArg Fin.val hij
    have := bounds_of_wordMultiset_eq hms i; have := bounds_of_wordMultiset_eq hms j
    dsimp [distinctToPermVal] at hv; split_ifs at hv with h1i h1j h1j
    · rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact False.elim ((rankOnes_lt_of_lt h1i hlt).ne hv)
      · rfl
      · exact False.elim ((rankOnes_lt_of_lt h1j hgt).ne hv.symm)
    · exact False.elim (by have := rankOnes_lt_of_eq_one hms h1i; omega)
    · exact False.elim (by have := rankOnes_lt_of_eq_one hms h1j; omega)
    · exact inj_of_two_le_wordMultiset_eq hms (by omega) (by omega))

private def distinctFromPerm (r : ℕ) {L : ℕ} (σ : Fin L → Fin L) (i : Fin L) : ℕ :=
  if (σ i).1 < r + 1 then 1 else ((σ i).1 - (r + 1)) + 2

private lemma distinctFromPerm_toPerm {M r : ℕ} {w : Fin (M + r + 1) → ℕ}
    (hms : wordMultiset w = (Finset.Icc 1 (M + 1)).val + oneMultiset r) :
    distinctFromPerm r (distinctToPerm w hms : Fin (M + r + 1) → Fin (M + r + 1)) = w := by
  funext i; have := bounds_of_wordMultiset_eq hms i
  change (if distinctToPermVal r w i < r + 1 then 1
    else (distinctToPermVal r w i - (r + 1)) + 2) = w i
  dsimp [distinctToPermVal]; split_ifs with h1
  · exact h1.symm
  · have := rankOnes_lt_of_eq_one hms h1; omega
  · omega
  · omega

/-- **Equivalence between `flatInsSepDistinctOnesCount` and `flattenedPermSepCount`**:
$h^{(s + 1)}(\mathbf{1}_r; M + 1, k) = f^{(s + r + 1)}(M + r + 1, k)$. -/
theorem flatInsSepDistinctOnesCount_eq_flattenedPermSepCount (r M k s : ℕ) :
    flatInsSepDistinctOnesCount r (M + 1) k (s + 1) =
      flattenedPermSepCount (M + r + 1) k (s + r + 1) := by
  rw [flatInsSepDistinctOnesCount_def, flattenedPermSepCount_def,
    ← Finset.card_map (sepWordEmb M r), ← sepDistinctFinset]
  refine Finset.card_bij
    (fun w hw ↦ distinctToPerm w (mem_sepWordFinset.mp (mem_sepDistinctFinset.mp hw).1).1)
    (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_) (fun σ hσ ↦ ?_)
  · obtain ⟨hw_word, hones⟩ := mem_sepDistinctFinset.mp hw
    obtain ⟨hms, hflat, hrc, hsep⟩ := mem_sepWordFinset.mp hw_word
    let σ := distinctToPerm w hms
    have hrs :
        ∀ idx, IsRunStart (σ : Fin (M + r + 1) → Fin (M + r + 1)) idx ↔ IsRunStart w idx := by
      intro idx; rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨j, rfl⟩
      · simp
      · rw [isRunStart_succ_iff, isRunStart_succ_iff, Fin.lt_def]
        change distinctToPermVal r w j.succ < distinctToPermVal r w j.castSucc ↔
          w j.succ < w j.castSucc
        have := bounds_of_wordMultiset_eq hms j.castSucc
        have := bounds_of_wordMultiset_eq hms j.succ
        dsimp [distinctToPermVal]; split_ifs with h1s h1c h1c
        · have hri := hones j.castSucc j.succ h1c h1s Fin.castSucc_lt_succ.ne
          have hstep := runIndex_succ w j
          have hrs_j : IsRunStart w j.succ := by
            by_contra hnr; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnr] at hstep
            exact hri hstep.symm
          rw [isRunStart_succ_iff] at hrs_j; omega
        · have := rankOnes_lt_of_eq_one hms h1s; constructor <;> intro <;> omega
        · have := rankOnes_lt_of_eq_one hms h1c; constructor <;> intro <;> omega
        · omega
    have hrfs : runStartFinset (σ : Fin (M + r + 1) → Fin (M + r + 1)) = runStartFinset w := by
      ext idx; simp [hrs]
    have hflat' : IsFlattened (σ : Fin (M + r + 1) → Fin (M + r + 1)) := fun a b ha hb hab ↦ by
      have hwab := hflat ((hrs a).mp ha) ((hrs b).mp hb) hab
      have := bounds_of_wordMultiset_eq hms a; have := bounds_of_wordMultiset_eq hms b
      change distinctToPermVal r w a ≤ distinctToPermVal r w b
      dsimp [distinctToPermVal]; split_ifs with h1a h1b h1b
      · exact Finset.card_le_card fun t ht ↦ by
          obtain ⟨_, ht1, hta⟩ := Finset.mem_filter.mp ht
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht1, lt_of_lt_of_le hta hab⟩
      · have := rankOnes_lt_of_eq_one hms h1a; omega
      · omega
      · omega
    refine mem_flattenedPermsSepRuns.mpr ⟨mem_flattenedPermsOfRuns.mpr
      ⟨hflat', by rw [runCount_def, hrfs, ← runCount_def, hrc]⟩, fun i j hi hj hij ↦ ?_⟩
    have hle_s : ∀ idx, (σ idx).1 < s + r + 1 → w idx ≤ s + 1 := fun idx hlt ↦ by
      change distinctToPermVal r w idx < s + r + 1 at hlt
      dsimp [distinctToPermVal] at hlt; split_ifs at hlt with h1 <;> omega
    rw [runIndex_def, runIndex_def, hrfs, ← runIndex_def, ← runIndex_def]; intro hri
    have heq_w := hsep i j (hle_s i hi) (hle_s j hj) hri
    have := bounds_of_wordMultiset_eq hms i
    by_cases h1i : w i = 1
    · exact hones i j h1i (heq_w.symm.trans h1i) hij hri
    · exact hij (inj_of_two_le_wordMultiset_eq hms (by omega) heq_w)
  · have h1 := distinctFromPerm_toPerm (mem_sepWordFinset.mp (mem_sepDistinctFinset.mp hw₁).1).1
    have h2 := distinctFromPerm_toPerm (mem_sepWordFinset.mp (mem_sepDistinctFinset.mp hw₂).1).1
    rw [← h1, ← h2, heq]
  · obtain ⟨hσ_runs, hsep_σ⟩ := mem_flattenedPermsSepRuns.mp hσ
    obtain ⟨hflat_σ, hrc_σ⟩ := mem_flattenedPermsOfRuns.mp hσ_runs
    let w : Fin (M + r + 1) → ℕ := distinctFromPerm r (σ : Fin (M + r + 1) → Fin (M + r + 1))
    have hrs_lt : ∀ i : Fin (M + r + 1),
        (σ i).1 < r + 1 → IsRunStart (σ : Fin (M + r + 1) → Fin (M + r + 1)) i := fun i hi ↦ by
      obtain ⟨p, hpi, hp_rs, hri⟩ := exists_isRunStart_le_runIndex_eq (σ : Fin _ → Fin _) i
      by_cases hpi_eq : p = i
      · exact hpi_eq ▸ hp_rs
      · have := Fin.le_def.mp (le_of_runIndex_eq hpi hri)
        exact False.elim (hsep_σ p i (by omega) (by omega) hpi_eq hri)
    have hcard_perm : ∀ (p : Fin (M + r + 1) → Prop) [DecidablePred p],
        (Finset.univ.filter fun i ↦ p (σ i)).card = (Finset.univ.filter p).card := fun p _ ↦
      Finset.card_bij (fun i _ ↦ σ i)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ σ.injective h) (fun y hy ↦ ⟨σ.symm y, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hy).2⟩, by simp⟩)
    have hcard_lt : ∀ m ≤ M + r + 1,
        (Finset.univ.filter fun y : Fin (M + r + 1) ↦ y.1 < m).card = m := fun m hm ↦
      (Finset.card_bij (fun (t : Fin m) _ ↦ ⟨t.1, Nat.lt_of_lt_of_le t.isLt hm⟩)
        (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (M + r + 1) → ℕ) h)) (fun y hy ↦
          ⟨⟨y.1, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)).symm.trans
        (by simp)
    have hw_pos : ∀ i, 1 ≤ w i := fun i ↦ by
      change 1 ≤ if (σ i).1 < r + 1 then 1 else ((σ i).1 - (r + 1)) + 2; split_ifs <;> omega
    have hms_w : wordMultiset w = (Finset.Icc 1 (M + 1)).val + oneMultiset r := by
      ext v; rw [count_wordMultiset, Multiset.count_add, count_Icc_succ, count_oneMultiset]
      rcases eq_or_ne v 0 with rfl | hv0
      · rw [Finset.filter_eq_empty_iff.mpr fun i _ h0 ↦ absurd h0 (Nat.ne_of_gt (hw_pos i))]; simp
      · rcases eq_or_ne v 1 with rfl | hv1
        · have heq : (Finset.univ.filter fun i ↦ w i = 1) =
              Finset.univ.filter fun i ↦ (σ i).1 < r + 1 := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w, distinctFromPerm]
            split_ifs <;> omega
          rw [heq, hcard_perm (fun y : Fin (M + r + 1) ↦ y.1 < r + 1), hcard_lt (r + 1) (by omega)]
          simp; omega
        · by_cases hv_le : v ≤ M + 1
          · have heq : (Finset.univ.filter fun i ↦ w i = v) =
                Finset.univ.filter fun i ↦ (σ i).1 = v + r - 1 := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w, distinctFromPerm]
              split_ifs <;> omega
            have hsing : (Finset.univ.filter fun y : Fin (M + r + 1) ↦ y.1 = v + r - 1) =
                {⟨v + r - 1, by omega⟩} := by ext y; simp [Fin.ext_iff]
            rw [heq, hcard_perm (fun y : Fin (M + r + 1) ↦ y.1 = v + r - 1), hsing,
              Finset.card_singleton, ite_eq_left_iff.mpr (by omega),
              ite_eq_right_iff.mpr (by omega)]
          · rw [Finset.filter_eq_empty_iff.mpr fun i _ ↦ by
              have := (σ i).isLt; dsimp [w, distinctFromPerm]; split_ifs <;> omega,
              Finset.card_empty, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    have hrs_w :
        ∀ idx, IsRunStart w idx ↔ IsRunStart (σ : Fin (M + r + 1) → Fin (M + r + 1)) idx := by
      intro idx; rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨j, rfl⟩
      · simp
      · rw [isRunStart_succ_iff, isRunStart_succ_iff, Fin.lt_def]
        dsimp [w, distinctFromPerm]; split_ifs with hs hc hc
        · exact False.elim (not_isRunStart_succ_of_isFlattened hflat_σ (hrs_lt j.castSucc hc)
            (hrs_lt j.succ hs))
        · constructor <;> intro <;> omega
        · constructor <;> intro <;> omega
        · omega
    have hrfs_w : runStartFinset w = runStartFinset (σ : Fin (M + r + 1) → Fin (M + r + 1)) := by
      ext idx; simp [hrs_w]
    have hflat_w : IsFlattened w := fun a b ha hb hab ↦ by
      have hle := Fin.le_def.mp (hflat_σ ((hrs_w a).mp ha) ((hrs_w b).mp hb) hab)
      dsimp [w, distinctFromPerm]; split_ifs <;> omega
    have hsep_w : ∀ i j, w i ≤ s + 1 → w j ≤ s + 1 → runIndex w i = runIndex w j → w i = w j := by
      intro i j hi hj hri; by_cases hij : i = j
      · rw [hij]
      · have hlt_σ : ∀ idx, w idx ≤ s + 1 → (σ idx).1 < s + r + 1 := fun idx hle ↦ by
          dsimp [w, distinctFromPerm] at hle; split_ifs at hle <;> omega
        rw [runIndex_def, runIndex_def, hrfs_w, ← runIndex_def, ← runIndex_def] at hri
        exact False.elim (hsep_σ i j (hlt_σ i hi) (hlt_σ j hj) hij hri)
    have hones_w : ∀ i j, w i = 1 → w j = 1 → i ≠ j → runIndex w i ≠ runIndex w j := by
      intro i j hi hj hij
      have hlt_σ : ∀ idx, w idx = 1 → (σ idx).1 < s + r + 1 := fun idx h1 ↦ by
        dsimp [w, distinctFromPerm] at h1; split_ifs at h1 <;> omega
      rw [runIndex_def, runIndex_def, hrfs_w, ← runIndex_def, ← runIndex_def]
      exact hsep_σ i j (hlt_σ i hi) (hlt_σ j hj) hij
    refine ⟨w, mem_sepDistinctFinset.mpr ⟨mem_sepWordFinset.mpr ⟨hms_w, hflat_w,
      by rw [runCount_def, hrfs_w, ← runCount_def, hrc_σ], hsep_w⟩, hones_w⟩,
      Equiv.ext fun i ↦ Fin.ext ?_⟩
    change distinctToPermVal r w i = (σ i).1; dsimp [distinctToPermVal]; split_ifs with h1
    · have hi_lt : (σ i).1 < r + 1 := by
        dsimp [w, distinctFromPerm] at h1; split_ifs at h1 with h <;> omega
      have hfilt : (Finset.univ.filter fun t : Fin (M + r + 1) ↦ w t = 1 ∧ t < i) =
          Finset.univ.filter fun t : Fin (M + r + 1) ↦ (σ t).1 < (σ i).1 := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have ht1 : w t = 1 ↔ (σ t).1 < r + 1 := by dsimp [w, distinctFromPerm]; split_ifs <;> omega
        constructor
        · rintro ⟨ht, hti⟩; exact lt_of_le_of_ne (Fin.le_def.mp (hflat_σ (hrs_lt t (ht1.mp ht))
            (hrs_lt i hi_lt) hti.le)) (fun heq ↦ hti.ne (σ.injective (Fin.ext heq)))
        · intro hlt; have htr : (σ t).1 < r + 1 := hlt.trans hi_lt
          refine ⟨ht1.mpr htr, lt_of_not_ge fun hit ↦ ?_⟩
          exact not_lt_of_ge (Fin.le_def.mp (hflat_σ (hrs_lt i hi_lt) (hrs_lt t htr) hit)) hlt
      change (Finset.univ.filter fun t : Fin (M + r + 1) ↦ w t = 1 ∧ t < i).card = (σ i).1
      rw [hfilt, hcard_perm (fun y : Fin (M + r + 1) ↦ y.1 < (σ i).1),
        hcard_lt (σ i).1 (by omega)]
    · dsimp [w, distinctFromPerm] at h1 ⊢; split_ifs at h1 ⊢ <;> omega

/-- **Recursion for $\mathbf{1}_r$-insertion flattened parking functions with leading entries and
all ones in pairwise distinct runs**:
$h^{(s + 1)}(\mathbf{1}_r; n + s + 1, k) = \sum_{v \in \mathrm{posTuplesLe}(s + r, n)}
\binom{n}{v_0, \dots, v_{s + r - 1}} f(n + 1 - \sum_j v_j, k - s - r)$. -/
theorem flatInsSepDistinctOnesCount_rec (r s k n : ℕ) :
    flatInsSepDistinctOnesCount r (n + s + 1) k (s + 1) =
      ∑ v ∈ posTuplesLe (s + r) n,
        fallingMultinomial n v * flattenedPermCount (n + 1 - ∑ j, v j) (k - s - r) := by
  rw [show n + s + 1 = (n + s) + 1 from rfl, flatInsSepDistinctOnesCount_eq_flattenedPermSepCount,
    show n + s + r + 1 = n + (s + r) + 1 by omega, show s + r + 1 = (s + r) + 1 from rfl,
    flattenedPermSepCount_rec (s + r) k n, Nat.sub_add_eq]

/-- Unrestricted `∑'` form of `flatInsSepDistinctOnesCount_rec` over all positive
`(s + r)`-tuples. -/
theorem flatInsSepDistinctOnesCount_rec_tsum (r s k n : ℕ) :
    flatInsSepDistinctOnesCount r (n + s + 1) k (s + 1) =
      ∑' v : {v : Fin (s + r) → ℕ // ∀ j, 1 ≤ v j},
        fallingMultinomial n v.1 * flattenedPermCount (n + 1 - ∑ j, v.1 j) (k - s - r) := by
  rw [tsum_fallingMultinomial_mul_eq_sum_posTuplesLe n
      (fun u ↦ flattenedPermCount (n + 1 - ∑ j, u j) (k - s - r)),
    flatInsSepDistinctOnesCount_rec]

/-! ### Word-surgery and fiber decomposition for $\mathbf{1}_r$-insertion separate runs -/

private lemma wordMultiset_insertAt {L : ℕ} (p : Fin (L + 1)) (x : ℕ) (u : Fin L → ℕ) :
    wordMultiset (insertAt p x u) = x ::ₘ wordMultiset u := by
  ext v; rw [count_wordMultiset, Multiset.count_cons, count_wordMultiset]
  by_cases hvx : v = x
  · subst hvx; rw [show (Finset.univ.filter fun i ↦ insertAt p v u i = v) = insert p
      ((Finset.univ.filter fun j ↦ u j = v).map (Fin.succAboveOrderEmb p).toEmbedding) by
        ext i; rcases Fin.eq_self_or_eq_succAbove p i with rfl | ⟨j, rfl⟩ <;>
          simp [Fin.succAbove_ne, Fin.succAbove_right_injective.eq_iff],
      Finset.card_insert_of_notMem (by simp [Fin.succAbove_ne]), Finset.card_map]; simp
  · rw [show (Finset.univ.filter fun i ↦ insertAt p x u i = v) =
        (Finset.univ.filter fun j ↦ u j = v).map (Fin.succAboveOrderEmb p).toEmbedding by
          ext i; rcases Fin.eq_self_or_eq_succAbove p i with rfl | ⟨j, rfl⟩ <;>
            simp [Ne.symm hvx, Fin.succAbove_ne, Fin.succAbove_right_injective.eq_iff],
      Finset.card_map, ite_eq_right_iff.mpr fun h ↦ absurd h hvx, add_zero]

private lemma runStartFinset_insertAt_succ_self {m : ℕ} {α : Type*} [LinearOrder α]
    (u : Fin (m + 1) → α) (q : Fin (m + 1)) :
    runStartFinset (insertAt q.succ (u q) u) =
      (runStartFinset u).map (Fin.succAboveOrderEmb q.succ).toEmbedding := by
  have hcs_eq := Fin.succAbove_of_castSucc_lt q.succ q Fin.castSucc_lt_succ
  ext i; simp only [mem_runStartFinset, Finset.mem_map, RelEmbedding.coe_toEmbedding,
    Fin.succAboveOrderEmb_apply]
  rcases Fin.eq_self_or_eq_succAbove q.succ i with rfl | ⟨j, rfl⟩
  · refine ⟨fun h ↦ ?_, fun ⟨a, _, ha⟩ ↦ False.elim (Fin.succAbove_ne q.succ a ha)⟩
    rw [isRunStart_succ_iff, insertAt_apply_same, ← hcs_eq, insertAt_apply_succAbove] at h
    exact False.elim (lt_irrefl (u q) h)
  · suffices IsRunStart (insertAt q.succ (u q) u) (q.succ.succAbove j) ↔ IsRunStart u j by
      rw [this]; exact ⟨(⟨j, ·, rfl⟩), fun ⟨a, ha, heq⟩ ↦ Fin.succAbove_right_injective heq ▸ ha⟩
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨t, rfl⟩
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos q)]; simp
    · by_cases hle : t.succ ≤ q
      · have hlt : t.succ.1 < q.succ.1 := by have := Fin.le_def.mp hle; simp at this ⊢; omega
        have hs := Fin.succAbove_of_castSucc_lt q.succ t.succ (Fin.lt_def.mpr hlt)
        have hc := Fin.succAbove_of_castSucc_lt q.succ t.castSucc
          (Fin.lt_def.mpr (Nat.lt_of_succ_lt hlt))
        rw [show t.succ.castSucc = t.castSucc.succ from Fin.ext rfl] at hs
        rw [hs, isRunStart_succ_iff, isRunStart_succ_iff, ← hs, ← hc,
          insertAt_apply_succAbove, insertAt_apply_succAbove]
      · have hle' : q.succ.1 ≤ t.succ.1 := by
          have := Fin.lt_def.mp (not_le.mp hle); simp at this ⊢; omega
        have hs := Fin.succAbove_of_le_castSucc q.succ t.succ (Fin.le_def.mpr hle')
        rw [hs, isRunStart_succ_iff, isRunStart_succ_iff, ← hs, insertAt_apply_succAbove]
        by_cases htk : t.1 = q.1
        · rw [show t.succ.castSucc = q.succ from Fin.ext (by simp [htk]), insertAt_apply_same,
            show t.castSucc = q from Fin.ext (by simp [htk])]
        · rw [show t.succ.castSucc = t.castSucc.succ from Fin.ext rfl,
            ← Fin.succAbove_of_le_castSucc q.succ t.castSucc
              (Fin.le_def.mpr (by simp at hle' ⊢; omega)), insertAt_apply_succAbove]

private lemma runIndex_insertAt_succ_self_succAbove {m : ℕ} {α : Type*} [LinearOrder α]
    (u : Fin (m + 1) → α) (q j : Fin (m + 1)) :
    runIndex (insertAt q.succ (u q) u) (q.succ.succAbove j) = runIndex u j := by
  have hfilter : (runStartFinset (insertAt q.succ (u q) u)).filter (· ≤ q.succ.succAbove j) =
      ((runStartFinset u).filter (· ≤ j)).map (Fin.succAboveOrderEmb q.succ).toEmbedding := by
    rw [runStartFinset_insertAt_succ_self]; ext i
    simp only [Finset.mem_filter, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Fin.succAboveOrderEmb_apply]; constructor
    · rintro ⟨⟨a, ha, rfl⟩, hle⟩
      exact ⟨a, ⟨ha, (Fin.strictMono_succAbove q.succ).le_iff_le.mp hle⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hle⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, (Fin.strictMono_succAbove q.succ).monotone hle⟩
  rw [runIndex_def, runIndex_def, hfilter, Finset.card_map]

private lemma exists_pair_insertAt_succ_self {m : ℕ} {α : Type*} [LinearOrder α]
    (u : Fin (m + 1) → α) (q : Fin (m + 1)) (i : Fin (m + 2)) :
    ∃ j : Fin (m + 1), insertAt q.succ (u q) u i = u j ∧
      runIndex (insertAt q.succ (u q) u) i = runIndex u j := by
  rcases Fin.eq_self_or_eq_succAbove q.succ i with rfl | ⟨j, rfl⟩
  · refine ⟨q, insertAt_apply_same _ _ _, ?_⟩
    have hnot : ¬ IsRunStart (insertAt q.succ (u q) u) q.succ := fun h ↦ by
      have hm := mem_runStartFinset.mpr h
      rw [runStartFinset_insertAt_succ_self, Finset.mem_map] at hm
      obtain ⟨a, _, ha⟩ := hm; exact Fin.succAbove_ne q.succ a ha
    rw [runIndex_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      (Fin.succAbove_of_castSucc_lt q.succ q Fin.castSucc_lt_succ).symm,
      runIndex_insertAt_succ_self_succAbove]
  · exact ⟨j, insertAt_apply_succAbove _ _ _ _, runIndex_insertAt_succ_self_succAbove u q j⟩

private lemma isFlattened_insertAt_succ_self {m : ℕ} {α : Type*} [LinearOrder α]
    (u : Fin (m + 1) → α) (q : Fin (m + 1)) :
    IsFlattened (insertAt q.succ (u q) u) ↔ IsFlattened u := by
  constructor
  · intro hflat a b ha hb hab
    have hmem : ∀ x, IsRunStart u x → IsRunStart (insertAt q.succ (u q) u) (q.succ.succAbove x) :=
      fun x hx ↦ mem_runStartFinset.mp (by
        rw [runStartFinset_insertAt_succ_self]
        exact Finset.mem_map.mpr ⟨x, mem_runStartFinset.mpr hx, rfl⟩)
    simpa only [insertAt_apply_succAbove] using hflat (hmem a ha) (hmem b hb)
      ((Fin.strictMono_succAbove q.succ).monotone hab)
  · intro hflat a b ha hb hab
    have ha' := mem_runStartFinset.mpr ha; have hb' := mem_runStartFinset.mpr hb
    rw [runStartFinset_insertAt_succ_self, Finset.mem_map] at ha' hb'
    obtain ⟨a₀, ha₀, rfl⟩ := ha'; obtain ⟨b₀, hb₀, rfl⟩ := hb'
    simpa only [Fin.succAboveOrderEmb_apply, RelEmbedding.coe_toEmbedding,
      insertAt_apply_succAbove] using hflat (mem_runStartFinset.mp ha₀)
      (mem_runStartFinset.mp hb₀) ((Fin.strictMono_succAbove q.succ).le_iff_le.mp hab)

private lemma oneRunIndices_insertAt_succ_self {m : ℕ} (u : Fin (m + 1) → ℕ) (q : Fin (m + 1)) :
    oneRunIndices (insertAt q.succ (u q) u) = oneRunIndices u := by
  ext a; simp only [mem_oneRunIndices]; refine ⟨fun ⟨i, hi1, hia⟩ ↦ ?_, fun ⟨j, hj1, hja⟩ ↦
    ⟨q.succ.succAbove j, (insertAt_apply_succAbove _ _ _ _).trans hj1,
      (runIndex_insertAt_succ_self_succAbove u q j).trans hja⟩⟩
  obtain ⟨j, hju, hjr⟩ := exists_pair_insertAt_succ_self u q i
  exact ⟨j, hju.symm.trans hi1, hjr.symm.trans hia⟩

private lemma wordMultiset_unshiftAbove_one_iff {M r L : ℕ} {w' : Fin L → ℕ}
    (hpos : ∀ i, 1 ≤ w' i) (hc2 : (Finset.univ.filter fun i ↦ w' i = 2).card = 1) :
    wordMultiset (unshiftAbove 1 ∘ w') = (Finset.Icc 1 (M + 1)).val + oneMultiset (r + 1) ↔
      wordMultiset w' = (Finset.Icc 1 (M + 2)).val + oneMultiset r := by
  have hunion : (Finset.univ.filter fun i ↦ (unshiftAbove 1 ∘ w') i = 1) =
      (Finset.univ.filter fun i ↦ w' i = 1) ∪ (Finset.univ.filter fun i ↦ w' i = 2) := by
    ext i; have := hpos i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Function.comp_apply, unshiftAbove_apply]; split_ifs <;> omega
  have hdisj : Disjoint (Finset.univ.filter fun i ↦ w' i = 1)
      (Finset.univ.filter fun i ↦ w' i = 2) := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hge2 : ∀ v ≥ 2, (Finset.univ.filter fun i ↦ (unshiftAbove 1 ∘ w') i = v) =
      Finset.univ.filter fun i ↦ w' i = v + 1 := fun v hv ↦ by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      unshiftAbove_apply]; split_ifs <;> omega
  simp only [Multiset.ext, count_wordMultiset, Multiset.count_add, count_Icc_succ,
    count_oneMultiset]
  constructor <;> intro h v
  · rcases eq_or_ne v 0 with rfl | hv0
    · rw [Finset.filter_eq_empty_iff.mpr fun i _ ↦ by have := hpos i; omega]; simp
    · rcases eq_or_ne v 1 with rfl | hv1
      · have h1 := h 1; rw [hunion, Finset.card_union_of_disjoint hdisj, hc2] at h1; simp at h1 ⊢
        omega
      · rcases eq_or_ne v 2 with rfl | hv2
        · rw [hc2]; simp
        · have hv_prev := h (v - 1)
          rw [hge2 (v - 1) (by omega), show v - 1 + 1 = v by omega] at hv_prev
          rw [hv_prev]; split_ifs <;> omega
  · rcases eq_or_ne v 0 with rfl | hv0
    · rw [Finset.filter_eq_empty_iff.mpr fun i _ ↦ by
        have := hpos i; simp only [Function.comp_apply, unshiftAbove_apply]; split_ifs <;> omega]
      simp
    · rcases eq_or_ne v 1 with rfl | hv1
      · rw [hunion, Finset.card_union_of_disjoint hdisj, h 1, hc2]; simp; omega
      · rw [hge2 v (by omega), h (v + 1)]; split_ifs <;> omega

/-- **Binomial fiber decomposition by `oneRunCount`**: the subset of
`flatInsSepRuns (M + 1) r k (s + 1)` with `oneRunCount w = m + 1` has cardinality
`r.choose m * flatInsSepDistinctOnesCount m (M + 1) k (s + 1)`. -/
theorem card_flatInsSepRuns_oneRunCount_eq (r m M k s : ℕ) :
    ((flatInsSepRuns (M + 1) r k (s + 1)).filter fun w ↦ oneRunCount w = m + 1).card =
      r.choose m * flatInsSepDistinctOnesCount m (M + 1) k (s + 1) := by
  have hcard_eq : ∀ r' m' M' s',
      ((flatInsSepRuns (M' + 1) r' k (s' + 1)).filter fun w ↦ oneRunCount w = m' + 1).card =
        ((sepWordFinset M' r' k s').filter fun w ↦ oneRunCount w = m' + 1).card := by
    intro r' m' M' s'; rw [sepWordFinset, Finset.filter_map, Finset.card_map]
    exact congrArg Finset.card (Finset.filter_congr fun w _ ↦ by
      change oneRunCount w = m' + 1 ↔ oneRunCount (w ∘ Fin.cast (sep_len M' r')) = m' + 1
      rw [oneRunCount_comp_cast])
  rw [hcard_eq]; induction r generalizing m M s with
  | zero =>
    have hone_rc : ∀ w ∈ sepWordFinset M 0 k s, oneRunCount w = 1 := fun w hw ↦ by
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp
        (card_ones_of_wordMultiset_eq (mem_sepWordFinset.mp hw).1)
      rw [oneRunCount_def, oneRunIndices_def, hi₀, Finset.image_singleton, Finset.card_singleton]
    have hdist_eq : flatInsSepDistinctOnesCount 0 (M + 1) k (s + 1) =
        (sepWordFinset M 0 k s).card := by
      simp only [sepWordFinset, Finset.card_map, flatInsSepDistinctOnesCount_def]
      congr 1; ext w; rw [mem_flatInsSepRunsDistinctOnes, and_iff_left_iff_imp]
      intro hw i j hi hj hij
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (card_ones_of_mem_oneMultiset
        (mem_flatInsertionPFOfRuns.mp (mem_flatInsSepRuns.mp hw).1).1)
      have hmem : ∀ t, w t = 1 → t = i₀ := fun t ht ↦
        Finset.mem_singleton.mp (hi₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)
      exact False.elim (hij ((hmem i hi).trans (hmem j hj).symm))
    rcases m with _ | m'
    · rw [Nat.choose_zero_right, one_mul, hdist_eq]
      exact congrArg Finset.card (Finset.filter_eq_self.mpr hone_rc)
    · rw [Nat.choose_zero_succ, zero_mul, Finset.card_eq_zero]
      exact Finset.filter_eq_empty_iff.mpr fun w hw ↦ by rw [hone_rc w hw]; omega
  | succ r ih =>
    let S (M' r' s' m' : ℕ) := (sepWordFinset M' r' k s').filter fun w ↦ oneRunCount w = m' + 1
    let P : (Fin (M + (r + 1) + 1) → ℕ) → Prop :=
      fun w ↦ ∀ i, w i = 1 → (∀ j, i < j → w j ≠ 1) → IsRunStart w i
    change (S M (r + 1) s m).card = _
    rw [(Finset.card_filter_add_card_filter_not (s := S M (r + 1) s m) P).symm]
    have hpiece_not : ((S M (r + 1) s m).filter (fun w ↦ ¬ P w)).card = (S M r s m).card := by
      have hne_u : ∀ u ∈ S M r s m, (Finset.univ.filter fun j ↦ u j = 1).Nonempty := fun u hu ↦
        Finset.card_pos.mp (by
          rw [card_ones_of_wordMultiset_eq (mem_sepWordFinset.mp (Finset.mem_filter.mp hu).1).1]
          omega)
      have hmax_ins : ∀ (u : Fin (M + r + 1) → ℕ) (hne) (q : Fin (M + r + 1)),
          q = (Finset.univ.filter fun j ↦ u j = 1).max' hne →
          insertAt q.succ 1 u q.succ = 1 ∧ ∀ i, q.succ < i → insertAt q.succ 1 u i ≠ 1 :=
        fun u hne q hq ↦ ⟨insertAt_apply_same _ _ _, fun i hqi ↦ by
          rcases Fin.eq_self_or_eq_succAbove q.succ i with rfl | ⟨t, rfl⟩
          · exact False.elim (lt_irrefl _ hqi)
          · rw [insertAt_apply_succAbove]; intro ht1
            have hle := hq ▸ Finset.le_max' _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht1⟩)
            rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by
              have := Fin.le_def.mp hle; simp at this ⊢; omega))] at hqi
            exact not_le_of_gt hqi (Fin.le_def.mpr (Nat.le_succ_of_le (Fin.le_def.mp hle)))⟩
      symm; refine Finset.card_bij
        (fun u hu ↦ insertAt ((Finset.univ.filter fun j ↦ u j = 1).max' (hne_u u hu)).succ 1 u)
        (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_) (fun w hw ↦ ?_)
      · obtain ⟨hu_sep, hu_orc⟩ := Finset.mem_filter.mp hu
        obtain ⟨hms_u, hflat_u, hrc_u, hsep_u⟩ := mem_sepWordFinset.mp hu_sep
        let q := (Finset.univ.filter fun j ↦ u j = 1).max' (hne_u u hu)
        have huq : u q = 1 := (Finset.mem_filter.mp (Finset.max'_mem _ (hne_u u hu))).2
        have hw_eq : insertAt q.succ 1 u = insertAt q.succ (u q) u :=
          congrArg (fun x ↦ insertAt q.succ x u) huq.symm
        have hsep_w : ∀ i₁ i₂, insertAt q.succ 1 u i₁ ≤ s + 1 → insertAt q.succ 1 u i₂ ≤ s + 1 →
            runIndex (insertAt q.succ 1 u) i₁ = runIndex (insertAt q.succ 1 u) i₂ →
            insertAt q.succ 1 u i₁ = insertAt q.succ 1 u i₂ := fun i₁ i₂ hi₁ hi₂ hri ↦ by
          rw [hw_eq] at hi₁ hi₂ hri ⊢
          obtain ⟨j₁, hj₁v, hj₁r⟩ := exists_pair_insertAt_succ_self u q i₁
          obtain ⟨j₂, hj₂v, hj₂r⟩ := exists_pair_insertAt_succ_self u q i₂
          rw [hj₁v, hj₂v]
          exact hsep_u j₁ j₂ (hj₁v ▸ hi₁) (hj₂v ▸ hi₂) (hj₁r.symm.trans (hri.trans hj₂r))
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_sepWordFinset.mpr
          ⟨by rw [wordMultiset_insertAt, hms_u, oneMultiset_succ, Multiset.add_cons],
           hw_eq ▸ (isFlattened_insertAt_succ_self u q).mpr hflat_u,
           by rw [hw_eq, runCount_def, runStartFinset_insertAt_succ_self, Finset.card_map,
             ← runCount_def, hrc_u], hsep_w⟩,
          by rw [hw_eq, oneRunCount_def, oneRunIndices_insertAt_succ_self, ← oneRunCount_def,
            hu_orc]⟩, fun hP ↦ ?_⟩
        obtain ⟨hq1, hqgt⟩ := hmax_ins u (hne_u u hu) q rfl
        have hm := mem_runStartFinset.mpr (hw_eq ▸ hP q.succ hq1 hqgt)
        rw [runStartFinset_insertAt_succ_self, Finset.mem_map] at hm
        obtain ⟨a, _, ha⟩ := hm; exact Fin.succAbove_ne q.succ a ha
      · let q₁ := (Finset.univ.filter fun j ↦ u₁ j = 1).max' (hne_u u₁ hu₁)
        let q₂ := (Finset.univ.filter fun j ↦ u₂ j = 1).max' (hne_u u₂ hu₂)
        change insertAt q₁.succ 1 u₁ = insertAt q₂.succ 1 u₂ at heq
        obtain ⟨h1_eq, h1_gt⟩ := hmax_ins u₁ (hne_u u₁ hu₁) q₁ rfl
        obtain ⟨h2_eq, h2_gt⟩ := hmax_ins u₂ (hne_u u₂ hu₂) q₂ rfl
        have hq12 : q₁ = q₂ := Fin.succ_inj.mp (le_antisymm
          (not_lt.mp fun hlt ↦ h2_gt q₁.succ hlt (heq ▸ h1_eq))
          (not_lt.mp fun hlt ↦ h1_gt q₂.succ hlt (heq.symm ▸ h2_eq)))
        rw [hq12] at heq; simpa only [removeAt_insertAt] using congrArg (removeAt q₂.succ) heq
      · obtain ⟨hw_S, hnotP⟩ := Finset.mem_filter.mp hw
        obtain ⟨hw_sep, hw_orc⟩ := Finset.mem_filter.mp hw_S
        obtain ⟨hms_w, hflat_w, hrc_w, hsep_w⟩ := mem_sepWordFinset.mp hw_sep
        have hne_w : (Finset.univ.filter fun i ↦ w i = 1).Nonempty :=
          Finset.card_pos.mp (by rw [card_ones_of_wordMultiset_eq hms_w]; omega)
        let p := (Finset.univ.filter fun i ↦ w i = 1).max' hne_w
        have hwp : w p = 1 := (Finset.mem_filter.mp (Finset.max'_mem _ hne_w)).2
        have hp_max : ∀ i, p < i → w i ≠ 1 := fun i hpi hi1 ↦
          not_le_of_gt hpi (Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi1⟩))
        have hnot_rs : ¬ IsRunStart w p := fun hrs ↦ hnotP fun i hi1 himax ↦
          (le_antisymm (Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi1⟩))
            (not_lt.mp fun hlt ↦ himax p hlt hwp)) ▸ hrs
        obtain ⟨q, hpq⟩ :=
          Fin.eq_succ_of_ne_zero (fun hp0 : p = 0 ↦ hnot_rs (hp0 ▸ isRunStart_zero w))
        rw [hpq] at hwp hp_max hnot_rs
        have hwq_cs : w q.castSucc = 1 := by
          have := not_lt.mp ((isRunStart_succ_iff w q).not.mp hnot_rs)
          have := pos_of_wordMultiset_eq hms_w q.castSucc; omega
        let u : Fin (M + r + 1) → ℕ := removeAt q.succ w
        have huq : u q = 1 := by
          simp only [u, removeAt_apply, Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ,
            hwq_cs]
        have hw_ins1 : insertAt q.succ 1 u = w := by
          simpa only [hwp] using insertAt_removeAt q.succ w
        have hw_ins : insertAt q.succ (u q) u = w :=
          (congrArg (fun x ↦ insertAt q.succ x u) huq).trans hw_ins1
        have hms_u : wordMultiset u = (Finset.Icc 1 (M + 1)).val + oneMultiset r :=
          (Multiset.cons_inj_right 1).mp (by
            rw [← wordMultiset_insertAt q.succ 1 u, hw_ins1, hms_w, oneMultiset_succ,
              Multiset.add_cons])
        have hsep_u : ∀ j₁ j₂, u j₁ ≤ s + 1 → u j₂ ≤ s + 1 →
            runIndex u j₁ = runIndex u j₂ → u j₁ = u j₂ := fun j₁ j₂ hj₁ hj₂ hri ↦ by
          have hv : ∀ j, w (q.succ.succAbove j) = u j := fun j ↦ by
            rw [← hw_ins, insertAt_apply_succAbove]
          have hr : ∀ j, runIndex w (q.succ.succAbove j) = runIndex u j := fun j ↦ by
            rw [← hw_ins, runIndex_insertAt_succ_self_succAbove]
          rw [← hv j₁, ← hv j₂]; exact hsep_w _ _ ((hv j₁).symm ▸ hj₁) ((hv j₂).symm ▸ hj₂)
            ((hr j₁).trans (hri.trans (hr j₂).symm))
        have hu_mem : u ∈ S M r s m := Finset.mem_filter.mpr ⟨mem_sepWordFinset.mpr
          ⟨hms_u, (isFlattened_insertAt_succ_self u q).mp (hw_ins.symm ▸ hflat_w),
           by rw [runCount_def, ← Finset.card_map (Fin.succAboveOrderEmb q.succ).toEmbedding,
             ← runStartFinset_insertAt_succ_self, hw_ins, ← runCount_def, hrc_w], hsep_u⟩,
          by rw [oneRunCount_def, ← oneRunIndices_insertAt_succ_self u q, hw_ins,
            ← oneRunCount_def, hw_orc]⟩
        refine ⟨u, hu_mem, ?_⟩
        have hq_max_u : (Finset.univ.filter fun j ↦ u j = 1).max' (hne_u u hu_mem) = q := by
          refine le_antisymm (Finset.max'_le _ _ q fun j hj ↦ not_lt.mp fun hqj ↦ ?_)
            (Finset.le_max' _ q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, huq⟩))
          have hsa : q.succ.succAbove j = j.succ := Fin.succAbove_of_le_castSucc _ _
            (Fin.le_def.mpr (by have := Fin.lt_def.mp hqj; simp at this ⊢; omega))
          exact hp_max j.succ (Fin.succ_lt_succ_iff.mpr hqj)
            (by rw [← hsa, ← hw_ins, insertAt_apply_succAbove, (Finset.mem_filter.mp hj).2])
        change insertAt ((Finset.univ.filter fun j ↦ u j = 1).max' (hne_u u hu_mem)).succ 1 u = w
        rw [hq_max_u, hw_ins1]
    rw [hpiece_not]; rcases m with _ | m'
    · have hemp : (S M (r + 1) s 0).filter P = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun w hw hP ↦ by
        obtain ⟨hw_sep, hw_orc⟩ := Finset.mem_filter.mp hw
        have hcard := card_ones_of_wordMultiset_eq (mem_sepWordFinset.mp hw_sep).1
        have hne : (Finset.univ.filter fun i ↦ w i = 1).Nonempty := Finset.card_pos.mp (by omega)
        let p := (Finset.univ.filter fun i ↦ w i = 1).max' hne
        have hwp : w p = 1 := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
        have hrs : IsRunStart w p := hP p hwp fun j hpj hj1 ↦
          not_le_of_gt hpj (Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1⟩))
        obtain ⟨i, hi_mem, hip_ne⟩ :=
          Finset.exists_mem_ne (show 1 < (Finset.univ.filter fun i ↦ w i = 1).card by omega) p
        have hip : i < p := lt_of_le_of_ne (Finset.le_max' _ i hi_mem) hip_ne
        have h2 : 1 < oneRunCount w := by
          rw [oneRunCount_def]; exact Finset.one_lt_card.mpr
            ⟨runIndex w i, mem_oneRunIndices.mpr ⟨i, (Finset.mem_filter.mp hi_mem).2, rfl⟩,
             runIndex w p, mem_oneRunIndices.mpr ⟨p, hwp, rfl⟩,
             fun hri ↦ (runIndex_eq_iff_of_le hip.le).mp hri p hip le_rfl hrs⟩
        omega
      rw [hemp, Finset.card_empty, zero_add, ih, Nat.choose_zero_right, Nat.choose_zero_right]
    · have hpiece_P :
          ((S M (r + 1) s (m' + 1)).filter P).card = (S (M + 1) r (s + 1) m').card := by
        have hlen₂ : M + (r + 1) + 1 = (M + 1) + r + 1 := by omega
        have hfwd : ∀ w' ∈ sepWordFinset (M + 1) r k (s + 1),
            (∃ p₂, w' p₂ = 2 ∧ (∀ i, w' i = 2 ↔ i = p₂) ∧ IsRunStart w' p₂ ∧
              ∀ i, w' i = 1 → i < p₂) ∧
            (∀ idx, IsRunStart (unshiftAbove 1 ∘ w') idx ↔ IsRunStart w' idx) ∧
            oneRunCount (unshiftAbove 1 ∘ w') = oneRunCount w' + 1 := fun w' hw' ↦ by
          obtain ⟨hms', hflat', _, hsep'⟩ := mem_sepWordFinset.mp hw'
          obtain ⟨p₂, hp₂⟩ := mem_wordMultiset.mp (hms'.symm ▸ Multiset.mem_add.mpr
            (Or.inl (Finset.mem_val.mpr (Finset.mem_Icc.mpr (show 1 ≤ 2 ∧ 2 ≤ M + 2 by omega)))))
          have hp₂_uniq : ∀ i, w' i = 2 ↔ i = p₂ := fun i ↦
            ⟨fun hi ↦ inj_of_two_le_wordMultiset_eq hms' (by omega) (hi.trans hp₂.symm), (· ▸ hp₂)⟩
          have hp₂_rs : IsRunStart w' p₂ := by
            obtain ⟨p, hpp₂, hp_rs, hri⟩ := exists_isRunStart_le_runIndex_eq w' p₂
            have := (le_of_runIndex_eq hpp₂ hri).trans_eq hp₂; have := pos_of_wordMultiset_eq hms' p
            have : w' p ≠ 1 := fun hp1 ↦ by have := hsep' p p₂ (by omega) (by omega) hri; omega
            exact (hp₂_uniq p).mp (by omega) ▸ hp_rs
          have hp₂_gt1 : ∀ i, w' i = 1 → i < p₂ := fun i hi1 ↦ by
            by_contra! hp₂i
            obtain ⟨q, hqi, hq_rs, hri_q⟩ := exists_isRunStart_le_runIndex_eq w' i
            have := le_antisymm ((le_of_runIndex_eq hqi hri_q).trans_eq hi1)
              (pos_of_wordMultiset_eq hms' q)
            by_cases hqp₂ : q < p₂
            · exact (runIndex_eq_iff_of_le hqi).mp hri_q p₂ hqp₂ hp₂i hp₂_rs
            · have := hflat' hp₂_rs hq_rs (not_lt.mp hqp₂); omega
          have hrs_iff : ∀ idx, IsRunStart (unshiftAbove 1 ∘ w') idx ↔ IsRunStart w' idx := by
            intro idx; rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨j, rfl⟩
            · simp
            · rw [isRunStart_succ_iff, isRunStart_succ_iff]
              simp only [Function.comp_apply, unshiftAbove_apply]
              have := pos_of_wordMultiset_eq hms' j.succ
              have := pos_of_wordMultiset_eq hms' j.castSucc
              by_cases h12 : w' j.castSucc = 1 ∧ w' j.succ = 2
              · have hnr : ¬ IsRunStart w' j.succ := by rw [isRunStart_succ_iff]; omega
                have hri_eq := runIndex_succ w' j
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnr] at hri_eq
                have := hsep' j.succ j.castSucc (by omega) (by omega) hri_eq; omega
              · by_cases h21 : w' j.castSucc = 2 ∧ w' j.succ = 1
                · have hlt := hp₂_gt1 j.succ h21.2
                  rw [← (hp₂_uniq j.castSucc).mp h21.1] at hlt
                  exact False.elim (not_lt_of_ge (Fin.castSucc_le_succ j) hlt)
                · split_ifs <;> omega
          have hrfs_u : runStartFinset (unshiftAbove 1 ∘ w') = runStartFinset w' := by
            ext idx; simp [hrs_iff]
          have hori : oneRunIndices (unshiftAbove 1 ∘ w') =
              insert (runIndex w' p₂) (oneRunIndices w') := by
            ext a; simp only [mem_oneRunIndices, Finset.mem_insert, Function.comp_apply,
              runIndex_def, hrfs_u]; constructor
            · rintro ⟨i, hi_un, rfl⟩
              have := pos_of_wordMultiset_eq hms' i; rw [unshiftAbove_apply] at hi_un
              rcases (show w' i = 1 ∨ w' i = 2 by split_ifs at hi_un <;> omega) with hi1 | hi2
              · exact Or.inr ⟨i, hi1, rfl⟩
              · exact Or.inl (congrArg (fun idx ↦ (Finset.filter (· ≤ idx) _).card)
                  ((hp₂_uniq i).mp hi2))
            · rintro (rfl | ⟨i, hi1, rfl⟩)
              · exact ⟨p₂, by rw [hp₂, unshiftAbove_apply]; simp, rfl⟩
              · exact ⟨i, by rw [hi1, unshiftAbove_apply]; simp, rfl⟩
          have hnot_mem : runIndex w' p₂ ∉ oneRunIndices w' := by
            rw [mem_oneRunIndices]; rintro ⟨i, hi1, hri⟩
            have := hsep' i p₂ (by omega) (by omega) hri; omega
          exact ⟨⟨p₂, hp₂, hp₂_uniq, hp₂_rs, hp₂_gt1⟩, hrs_iff, by
            rw [oneRunCount_def, oneRunCount_def, hori, Finset.card_insert_of_notMem hnot_mem]⟩
        symm; refine Finset.card_bij (fun w' _ ↦ (unshiftAbove 1 ∘ w') ∘ Fin.cast hlen₂)
          (fun w' hw' ↦ ?_) (fun w'₁ hw'₁ w'₂ hw'₂ heq ↦ ?_) (fun w hw ↦ ?_)
        · obtain ⟨hw'_sep, hw'_orc⟩ := Finset.mem_filter.mp hw'
          obtain ⟨⟨p₂, hp₂, hp₂_uniq, hp₂_rs, hp₂_gt1⟩, hrs_iff, horc_add⟩ := hfwd w' hw'_sep
          obtain ⟨hms', hflat', hrc', hsep'⟩ := mem_sepWordFinset.mp hw'_sep
          let w₁ : Fin ((M + 1) + r + 1) → ℕ := unshiftAbove 1 ∘ w'
          have hrfs₁ : runStartFinset w₁ = runStartFinset w' := by ext idx; simp [w₁, hrs_iff]
          have hc2' : (Finset.univ.filter fun i ↦ w' i = 2).card = 1 := by
            rw [show (Finset.univ.filter fun i ↦ w' i = 2) = {p₂} by ext i; simp [hp₂_uniq],
              Finset.card_singleton]
          have hsep₁ : ∀ i₁ i₂, w₁ i₁ ≤ s + 1 → w₁ i₂ ≤ s + 1 →
              runIndex w₁ i₁ = runIndex w₁ i₂ → w₁ i₁ = w₁ i₂ := fun i₁ i₂ hi₁ hi₂ hri ↦ by
            have hle' : ∀ idx, w₁ idx ≤ s + 1 → w' idx ≤ s + 2 := fun idx h ↦ by
              simp only [w₁, Function.comp_apply, unshiftAbove_apply] at h; split_ifs at h <;> omega
            rw [runIndex_def, runIndex_def, hrfs₁, ← runIndex_def, ← runIndex_def] at hri
            exact congrArg (unshiftAbove 1) (hsep' i₁ i₂ (hle' i₁ hi₁) (hle' i₂ hi₂) hri)
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_sepWordFinset.mpr
            ⟨(wordMultiset_comp_cast hlen₂ w₁).trans
               ((wordMultiset_unshiftAbove_one_iff (pos_of_wordMultiset_eq hms') hc2').mpr hms'),
             (isFlattened_comp_cast hlen₂ w₁).mpr fun a b ha hb hab ↦ by
               have := hflat' ((hrs_iff a).mp ha) ((hrs_iff b).mp hb) hab
               simp only [w₁, Function.comp_apply, unshiftAbove_apply]; split_ifs <;> omega,
             (runCount_comp_cast hlen₂ w₁).trans
               (by rw [runCount_def, hrfs₁, ← runCount_def, hrc']),
             fun a b ha hb hri ↦ hsep₁ _ _ ha hb (by simpa [runIndex_comp_cast] using hri)⟩,
            by rw [oneRunCount_comp_cast, horc_add, hw'_orc]⟩, fun i hi1 himax ↦ ?_⟩
          have hi_p₂ : Fin.cast hlen₂ i = p₂ := by
            have := pos_of_wordMultiset_eq hms' (Fin.cast hlen₂ i)
            change unshiftAbove 1 (w' (Fin.cast hlen₂ i)) = 1 at hi1; rw [unshiftAbove_apply] at hi1
            rcases (show w' (Fin.cast hlen₂ i) = 1 ∨ w' (Fin.cast hlen₂ i) = 2 by
                split_ifs at hi1 <;> omega) with hw1 | hw2
            · exact False.elim (himax (Fin.cast hlen₂.symm p₂)
                (by simpa [Fin.lt_def] using hp₂_gt1 _ hw1)
                (by change unshiftAbove 1 (w' _) = 1; simp [hp₂, unshiftAbove_apply]))
            · exact (hp₂_uniq _).mp hw2
          exact (isRunStart_comp_cast hlen₂ w₁ i).mpr (hi_p₂ ▸ (hrs_iff p₂).mpr hp₂_rs)
        · obtain ⟨⟨p₁, hp₁_2, hp₁_u, _, hp₁_gt⟩, _, _⟩ := hfwd w'₁ (Finset.mem_filter.mp hw'₁).1
          obtain ⟨⟨p₂, hp₂_2, hp₂_u, _, hp₂_gt⟩, _, _⟩ := hfwd w'₂ (Finset.mem_filter.mp hw'₂).1
          have heq₁ : ∀ idx, unshiftAbove 1 (w'₁ idx) = unshiftAbove 1 (w'₂ idx) := fun idx ↦ by
            simpa using congrFun heq (Fin.cast hlen₂.symm idx)
          have hms₁ := (mem_sepWordFinset.mp (Finset.mem_filter.mp hw'₁).1).1
          have hms₂ := (mem_sepWordFinset.mp (Finset.mem_filter.mp hw'₂).1).1
          have hmax_p : ∀ (u' : Fin ((M + 1) + r + 1) → ℕ), (∀ i, 1 ≤ u' i) →
              ∀ p, u' p = 2 → (∀ i, u' i = 2 ↔ i = p) → (∀ i, u' i = 1 → i < p) →
              unshiftAbove 1 (u' p) = 1 ∧ ∀ i, p < i → unshiftAbove 1 (u' i) ≠ 1 :=
            fun u' hpos p hp hu hgt ↦ ⟨by rw [hp, unshiftAbove_apply]; simp, fun i hpi hi1 ↦ by
              have := hpos i; rw [unshiftAbove_apply] at hi1
              rcases (show u' i = 1 ∨ u' i = 2 by split_ifs at hi1 <;> omega) with h1 | h2
              · exact not_lt_of_ge hpi.le (hgt i h1)
              · exact hpi.ne ((hu i).mp h2).symm⟩
          obtain ⟨hu1_eq, hu1_gt⟩ := hmax_p w'₁ (pos_of_wordMultiset_eq hms₁) p₁ hp₁_2 hp₁_u hp₁_gt
          obtain ⟨hu2_eq, hu2_gt⟩ := hmax_p w'₂ (pos_of_wordMultiset_eq hms₂) p₂ hp₂_2 hp₂_u hp₂_gt
          have hp_eq : p₁ = p₂ := le_antisymm
            (not_lt.mp fun hlt ↦ hu2_gt p₁ hlt ((heq₁ p₁).symm.trans hu1_eq))
            (not_lt.mp fun hlt ↦ hu1_gt p₂ hlt ((heq₁ p₂).trans hu2_eq))
          funext i; by_cases hip : i = p₁
          · rw [hip, hp₁_2, hp_eq, hp₂_2]
          · have hne1 : w'₁ i ≠ 2 := fun h ↦ hip ((hp₁_u i).mp h)
            have hne2 : w'₂ i ≠ 2 := fun h ↦ hip (hp_eq.symm ▸ (hp₂_u i).mp h)
            have := pos_of_wordMultiset_eq hms₁ i; have := pos_of_wordMultiset_eq hms₂ i
            have hi_eq := heq₁ i; simp only [unshiftAbove_apply] at hi_eq
            split_ifs at hi_eq <;> omega
        · obtain ⟨hw_S, hP⟩ := Finset.mem_filter.mp hw
          obtain ⟨hw_sep, hw_orc⟩ := Finset.mem_filter.mp hw_S
          obtain ⟨hms_w, hflat_w, hrc_w, hsep_w⟩ := mem_sepWordFinset.mp hw_sep
          let w₁ : Fin ((M + 1) + r + 1) → ℕ := w ∘ Fin.cast hlen₂.symm
          have hms₁ : wordMultiset w₁ = (Finset.Icc 1 (M + 1)).val + oneMultiset (r + 1) :=
            (wordMultiset_comp_cast hlen₂.symm w).trans hms_w
          have hne_w₁ : (Finset.univ.filter fun i ↦ w₁ i = 1).Nonempty :=
            Finset.card_pos.mp (by rw [card_ones_of_wordMultiset_eq hms₁]; omega)
          let p := (Finset.univ.filter fun i ↦ w₁ i = 1).max' hne_w₁
          have hwp : w₁ p = 1 := (Finset.mem_filter.mp (Finset.max'_mem _ hne_w₁)).2
          have hp_max : ∀ j, p < j → w₁ j ≠ 1 := fun j hpj hj1 ↦
            not_le_of_gt hpj (Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1⟩))
          have hw₁_pos : ∀ j, 1 ≤ w₁ j := pos_of_wordMultiset_eq hms₁
          have hrs_p : IsRunStart w₁ p := (isRunStart_comp_cast hlen₂.symm w p).mpr
            (hP (Fin.cast hlen₂.symm p) hwp fun j hpj hj1 ↦ hp_max (Fin.cast hlen₂ j)
              (by simpa [Fin.lt_def] using hpj) (by simpa [w₁] using hj1))
          let w' : Fin ((M + 1) + r + 1) → ℕ := fun i ↦ if i = p then 2 else shiftAbove 1 (w₁ i)
          have hunshift : unshiftAbove 1 ∘ w' = w₁ := funext fun i ↦ by
            have := hw₁_pos i; dsimp [w']; by_cases hip : i = p
            · subst hip; simp [hwp, unshiftAbove_apply]
            · simp only [hip, ↓reduceIte, unshiftAbove_apply, shiftAbove_apply]; split_ifs <;> omega
          have hrs_w' : ∀ idx, IsRunStart w' idx ↔ IsRunStart w₁ idx := fun idx ↦ by
            rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨j, rfl⟩
            · simp
            · rw [isRunStart_succ_iff, isRunStart_succ_iff]; dsimp [w']
              by_cases hsp : j.succ = p
              · have hne_cs : j.castSucc ≠ p := (hsp ▸ Fin.castSucc_lt_succ).ne
                have hlt_p := (isRunStart_succ_iff w₁ j).mp (hsp ▸ hrs_p); rw [hsp] at hlt_p
                simp only [hsp, ↓reduceIte, hne_cs, shiftAbove_apply]; split_ifs <;> omega
              · by_cases hcsp : j.castSucc = p
                · have := hw₁_pos j.succ; have := hp_max j.succ (hcsp ▸ Fin.castSucc_lt_succ)
                  simp only [hsp, ↓reduceIte, hcsp, shiftAbove_apply, hwp]; split_ifs <;> omega
                · simp only [hsp, hcsp, ↓reduceIte]; exact (shiftAbove_strictMono 1).lt_iff_lt
          have hrfs_w' : runStartFinset w' = runStartFinset w₁ := by ext idx; simp [hrs_w']
          have hflat_w' : IsFlattened w' := fun a b ha hb hab ↦ by
            have hle := ((isFlattened_comp_cast hlen₂.symm w).mpr hflat_w)
              ((hrs_w' a).mp ha) ((hrs_w' b).mp hb) hab
            dsimp [w']; by_cases hap : a = p <;> by_cases hbp : b = p
            · simp [hap, hbp]
            · subst hap; have := hw₁_pos b; have := hp_max b (lt_of_le_of_ne hab (Ne.symm hbp))
              simp only [↓reduceIte, hbp, shiftAbove_apply]; split_ifs <;> omega
            · subst hbp; have : w₁ a ≤ 1 := hle.trans_eq hwp
              simp only [hap, ↓reduceIte, shiftAbove_apply]; split_ifs <;> omega
            · simp only [hap, hbp, ↓reduceIte]; exact (shiftAbove_strictMono 1).monotone hle
          have hw'_pos : ∀ i, 1 ≤ w' i := fun i ↦ by
            have := hw₁_pos i; simp only [w', shiftAbove_apply]; split_ifs <;> omega
          have hc2_w' : (Finset.univ.filter fun i ↦ w' i = 2).card = 1 := by
            rw [show (Finset.univ.filter fun i ↦ w' i = 2) = {p} by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                w']; by_cases hip : i = p <;> simp [hip, shiftAbove_ne_succ 1 (w₁ i)],
              Finset.card_singleton]
          have hsep_w' : ∀ i₁ i₂, w' i₁ ≤ s + 2 → w' i₂ ≤ s + 2 →
              runIndex w' i₁ = runIndex w' i₂ → w' i₁ = w' i₂ := fun i₁ i₂ hi₁ hi₂ hri ↦ by
            have hle₁ : ∀ idx, w' idx ≤ s + 2 → w₁ idx ≤ s + 1 := fun idx h ↦ by
              rw [← hunshift]; simp only [Function.comp_apply, unshiftAbove_apply]
              split_ifs <;> omega
            have hri_eq : ∀ idx, runIndex w' idx = runIndex w₁ idx := fun idx ↦ by
              rw [runIndex_def, runIndex_def, hrfs_w']
            have hw₁_eq : w₁ i₁ = w₁ i₂ := hsep_w _ _ (hle₁ i₁ hi₁) (hle₁ i₂ hi₂) (by
              rw [← runIndex_comp_cast hlen₂.symm, ← runIndex_comp_cast hlen₂.symm]
              exact (hri_eq i₁).symm.trans (hri.trans (hri_eq i₂)))
            have hne_p : ∀ idx ≠ p, w₁ idx = 1 → runIndex w₁ idx ≠ runIndex w₁ p :=
              fun idx hne h1 hreq ↦ by
                have hlt := lt_of_le_of_ne
                  (Finset.le_max' _ idx (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, h1⟩)) hne
                exact (runIndex_eq_iff_of_le hlt.le).mp hreq p hlt le_rfl hrs_p
            dsimp [w']; by_cases h1p : i₁ = p <;> by_cases h2p : i₂ = p
            · simp [h1p, h2p]
            · exact False.elim (hne_p i₂ h2p (hw₁_eq.symm.trans (h1p ▸ hwp))
                ((hri_eq i₂).symm.trans (hri.symm.trans (h1p ▸ hri_eq i₁))))
            · exact False.elim (hne_p i₁ h1p (hw₁_eq.trans (h2p ▸ hwp))
                ((hri_eq i₁).symm.trans (hri.trans (h2p ▸ hri_eq i₂))))
            · simp [h1p, h2p, hw₁_eq]
          have hw'_sep := mem_sepWordFinset.mpr
            ⟨(wordMultiset_unshiftAbove_one_iff hw'_pos hc2_w').mp (hunshift.symm ▸ hms₁),
             hflat_w', by rw [runCount_def, hrfs_w', ← runCount_def, runCount_comp_cast, hrc_w],
             hsep_w'⟩
          have horc_w' : oneRunCount w' = m' + 1 := by
            have hadd := (hfwd w' hw'_sep).2.2
            rw [hunshift, oneRunCount_comp_cast, hw_orc] at hadd; omega
          exact ⟨w', Finset.mem_filter.mpr ⟨hw'_sep, horc_w'⟩,
            funext fun idx ↦ by rw [Function.comp_apply, hunshift]; simp [w₁]⟩
      rw [hpiece_P, ih, ih]
      have hd_eq : flatInsSepDistinctOnesCount m' (M + 2) k (s + 2) =
          flatInsSepDistinctOnesCount (m' + 1) (M + 1) k (s + 1) := by
        rw [flatInsSepDistinctOnesCount_eq_flattenedPermSepCount m' (M + 1) k (s + 1),
          flatInsSepDistinctOnesCount_eq_flattenedPermSepCount (m' + 1) M k s]
        congr 1 <;> omega
      rw [hd_eq, ← Nat.add_mul, ← Nat.choose_succ_succ]

/-- **Composition-count form of `card_flatInsSepRuns_oneRunCount_eq`**: the fiber with
`oneRunCount w = m + 1` has size `#{c : Composition (r + 1) | c.length = m + 1}` times
`flatInsSepDistinctOnesCount m (M + 1) k (s + 1)`. -/
theorem card_flatInsSepRuns_oneRunCount_eq_composition (r m M k s : ℕ) :
    ((flatInsSepRuns (M + 1) r k (s + 1)).filter fun w ↦ oneRunCount w = m + 1).card =
      (Finset.univ.filter fun c : Composition (r + 1) ↦ c.length = m + 1).card *
        flatInsSepDistinctOnesCount m (M + 1) k (s + 1) := by
  rw [card_flatInsSepRuns_oneRunCount_eq, Composition.card_filter_length_succ_eq_choose]

/-- **Equivalence between `flatInsSepSameOneCount` and `flattenedPermSepCount`**:
$g^{(s + 1)}(\mathbf{1}_r; M + 1, k) = f^{(s + 1)}(M + 1, k)$. -/
theorem flatInsSepSameOneCount_eq_flattenedPermSepCount (r M k s : ℕ) :
    flatInsSepSameOneCount r (M + 1) k (s + 1) = flattenedPermSepCount (M + 1) k (s + 1) := by
  have heq_f : flatInsSepRunsSameOne (M + 1) r k (s + 1) =
      (flatInsSepRuns (M + 1) r k (s + 1)).filter fun w ↦ oneRunCount w = 1 := by
    ext w; rw [mem_flatInsSepRunsSameOne, Finset.mem_filter]; refine and_congr_right fun hw ↦ ?_
    have hc := card_ones_of_mem_oneMultiset
      (mem_flatInsertionPFOfRuns.mp (mem_flatInsSepRuns.mp hw).1).1
    have hpos : 1 ≤ (oneRunIndices w).card := by
      rw [oneRunIndices_def]; exact Finset.card_pos.mpr
        ((Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (w · = 1)).card)).image _)
    rw [oneRunCount_def]
    refine ⟨fun hsame ↦ le_antisymm (Finset.card_le_one.mpr fun a ha b hb ↦ ?_) hpos,
      fun h1 i j hi hj ↦ Finset.card_le_one.mp h1.le _ (mem_oneRunIndices.mpr ⟨i, hi, rfl⟩)
        _ (mem_oneRunIndices.mpr ⟨j, hj, rfl⟩)⟩
    obtain ⟨i, hi, rfl⟩ := mem_oneRunIndices.mp ha; obtain ⟨j, hj, rfl⟩ := mem_oneRunIndices.mp hb
    exact hsame i j hi hj
  rw [flatInsSepSameOneCount_def, heq_f, card_flatInsSepRuns_oneRunCount_eq r 0 M k s,
    Nat.choose_zero_right, one_mul, flatInsSepDistinctOnesCount_eq_flattenedPermSepCount 0 M k s]

/-- **Recursion for $\mathbf{1}_r$-insertion flattened parking functions with leading entries in
separate runs and all ones in the same run**:
$g^{(s + 1)}(\mathbf{1}_r; n + s + 1, k) = \sum_{v \in \mathrm{posTuplesLe}(s, n)}
\binom{n}{v_0, \dots, v_{s - 1}} f(n + 1 - \sum_j v_j, k - s)$. -/
theorem flatInsSepSameOneCount_rec (r s k n : ℕ) :
    flatInsSepSameOneCount r (n + s + 1) k (s + 1) =
      ∑ v ∈ posTuplesLe s n,
        fallingMultinomial n v * flattenedPermCount (n + 1 - ∑ j, v j) (k - s) := by
  rw [show n + s + 1 = (n + s) + 1 from rfl, flatInsSepSameOneCount_eq_flattenedPermSepCount,
    flattenedPermSepCount_rec]

/-- Unrestricted `∑'` form of `flatInsSepSameOneCount_rec` over all positive `s`-tuples. -/
theorem flatInsSepSameOneCount_rec_tsum (r s k n : ℕ) :
    flatInsSepSameOneCount r (n + s + 1) k (s + 1) =
      ∑' v : {v : Fin s → ℕ // ∀ j, 1 ≤ v j},
        fallingMultinomial n v.1 * flattenedPermCount (n + 1 - ∑ j, v.1 j) (k - s) := by
  rw [tsum_fallingMultinomial_mul_eq_sum_posTuplesLe n
      (fun u ↦ flattenedPermCount (n + 1 - ∑ j, u j) (k - s)), flatInsSepSameOneCount_rec]

/-- Partitioning `flatInsSepCount` over `x = oneRunCount w ∈ [1, r + 1]` via compositions of
`r + 1` of length `x` and `flatInsSepDistinctOnesCount (x - 1)`. -/
theorem flatInsSepCount_eq_sum_composition (r M k s : ℕ) :
    flatInsSepCount r (M + 1) k (s + 1) = ∑ x ∈ Finset.Icc 1 (r + 1),
      (Finset.univ.filter fun c : Composition (r + 1) ↦ c.length = x).card *
        flatInsSepDistinctOnesCount (x - 1) (M + 1) k (s + 1) := by
  rw [flatInsSepCount_def, Finset.card_eq_sum_card_fiberwise (f := oneRunCount)
    (s := flatInsSepRuns (M + 1) r k (s + 1)) (t := Finset.Icc 1 (r + 1)) (fun w hw ↦ by
      have hc := card_ones_of_mem_oneMultiset
        (mem_flatInsertionPFOfRuns.mp (mem_flatInsSepRuns.mp hw).1).1
      rw [Finset.mem_coe, Finset.mem_Icc, oneRunCount_def, oneRunIndices_def]
      exact ⟨Finset.card_pos.mpr
        ((Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (w · = 1)).card)).image _),
        Finset.card_image_le.trans_eq hc⟩)]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr (Finset.mem_Icc.mp hx).1
  simpa using card_flatInsSepRuns_oneRunCount_eq_composition r m M k s

/-- **General recursion for $\mathbf{1}_r$-insertion flattened parking functions with the first
`s + 1` distinct integers in separate runs**:
$f^{(s + 1)}(\mathbf{1}_r; n + s + 1, k) = \sum_{x = 1}^{r + 1} \binom{r}{x - 1}
\sum_{v \in \mathrm{posTuplesLe}(s + x - 1, n)} \binom{n}{v}
f(n + 1 - \sum_j v_j, k - s - x + 1)$. -/
theorem flatInsSepCount_rec (r s k n : ℕ) :
    flatInsSepCount r (n + s + 1) k (s + 1) =
      ∑ x ∈ Finset.Icc 1 (r + 1), r.choose (x - 1) *
        ∑ v ∈ posTuplesLe (s + x - 1) n,
          fallingMultinomial n v * flattenedPermCount (n + 1 - ∑ j, v j) (k - (s + x - 1)) := by
  rw [show n + s + 1 = (n + s) + 1 from rfl, flatInsSepCount_eq_sum_composition]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr (Finset.mem_Icc.mp hx).1
  rw [Composition.card_filter_length_succ_eq_choose]
  have hrec := flatInsSepDistinctOnesCount_rec m s k n
  rw [show k - s - m = k - (s + m) by omega] at hrec; exact congrArg (r.choose m * ·) hrec

/-- Unrestricted `∑'` form of `flatInsSepCount_rec` over positive `(s + x - 1)`-tuples. -/
theorem flatInsSepCount_rec_tsum (r s k n : ℕ) :
    flatInsSepCount r (n + s + 1) k (s + 1) =
      ∑ x ∈ Finset.Icc 1 (r + 1), r.choose (x - 1) *
        ∑' v : {v : Fin (s + x - 1) → ℕ // ∀ j, 1 ≤ v j},
          fallingMultinomial n v.1 *
            flattenedPermCount (n + 1 - ∑ j, v.1 j) (k - (s + x - 1)) := by
  rw [flatInsSepCount_rec]
  exact Finset.sum_congr rfl fun x _ ↦ congrArg (r.choose (x - 1) * ·)
    (tsum_fallingMultinomial_mul_eq_sum_posTuplesLe n
      (fun u ↦ flattenedPermCount (n + 1 - ∑ j, u j) (k - (s + x - 1)))).symm

/-! ### Concrete non-vacuous witnesses -/

private lemma fpc_four_two : flattenedPermCount 4 2 = 4 := by
  rw [flattenedPermCount_rec_binom (n := 2) (k := 2) (by decide) le_rfl]
  simp [Finset.sum_Icc_succ_top, flattenedPermCount_succ_one]

/-- Concrete evaluation $g^{(1)}(\mathbf{1}_1; 4, 2) = 4$. -/
theorem flatInsSepSameOneCount_one_four_two_one : flatInsSepSameOneCount 1 4 2 1 = 4 := by
  rw [flatInsSepSameOneCount_eq_flattenedPermSepCount 1 3 2 0, flattenedPermSepCount_one,
    fpc_four_two]

/-- Concrete evaluation $h^{(1)}(\mathbf{1}_1; 4, 2) = 7$. -/
theorem flatInsSepDistinctOnesCount_one_four_two_one :
    flatInsSepDistinctOnesCount 1 4 2 1 = 7 := by
  rw [flatInsSepDistinctOnesCount_eq_flattenedPermSepCount 1 3 2 0,
    flattenedPermSepCount_five_two_two]

/-- Concrete evaluation $f^{(1)}(\mathbf{1}_1; 4, 2) = 11 = 4 + 7$. -/
theorem flatInsSepCount_one_four_two_one : flatInsSepCount 1 4 2 1 = 11 := by
  rw [flatInsSepCount_eq_sum_composition 1 3 2 0, Finset.sum_Icc_succ_top (by decide),
    Finset.Icc_self, Finset.sum_singleton,
    Composition.card_filter_length_eq_choose (by decide) le_rfl,
    Composition.card_filter_length_eq_choose (by decide) (by decide),
    flatInsSepDistinctOnesCount_one_four_two_one,
    flatInsSepDistinctOnesCount_eq_flattenedPermSepCount 0 3 2 0,
    flattenedPermSepCount_one, fpc_four_two]; decide

/-- Strict paper-regime witness (`1 ≤ s + r < k < n`): $g^{(2)}(\mathbf{1}_1; 6, 3) = 22$. -/
theorem flatInsSepSameOneCount_one_six_three_two : flatInsSepSameOneCount 1 6 3 2 = 22 := by
  rw [show (6 : ℕ) = 4 + 1 + 1 from rfl, flatInsSepSameOneCount_rec 1 1 3 4, sum_posTuplesLe_succ]
  simp only [posTuplesLe_zero, Finset.sum_singleton, fallingMultinomial_cons,
    fallingMultinomial_zero, mul_one, Fin.sum_cons, Fin.sum_univ_zero, Nat.add_zero]
  rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 4), Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    show (4 + 1 - 1 : ℕ) = 4 from rfl, show (4 + 1 - 2 : ℕ) = 3 from rfl,
    show (4 + 1 - 3 : ℕ) = 2 from rfl, show (4 + 1 - 4 : ℕ) = 1 from rfl, fpc_four_two,
    flattenedPermCount_three_two, flattenedPermCount_two_two,
    flattenedPermCount_eq_zero_of_lt (by decide : 1 < 2)]; decide

/-- Strict paper-regime witness (`1 ≤ s + r < k < n`): $h^{(2)}(\mathbf{1}_1; 6, 3) = 50$. -/
theorem flatInsSepDistinctOnesCount_one_six_three_two :
    flatInsSepDistinctOnesCount 1 6 3 2 = 50 := by
  rw [show (6 : ℕ) = 4 + 1 + 1 from rfl, flatInsSepDistinctOnesCount_rec 1 1 3 4,
    sum_posTuplesLe_succ]
  simp only [sum_posTuplesLe_succ, posTuplesLe_zero, Finset.sum_singleton,
    fallingMultinomial_cons, fallingMultinomial_zero, mul_one, Fin.sum_cons, Fin.sum_univ_zero,
    Nat.add_zero]
  have hsub : ∀ x ∈ Finset.Icc 1 4, ∑ y ∈ Finset.Icc 1 (4 - x),
      Nat.choose 4 x * (4 - x).choose y * flattenedPermCount (4 + 1 - (x + y)) (3 - 1 - 1) =
      ∑ y ∈ Finset.Icc 1 (4 - x), Nat.choose 4 x * (4 - x).choose y := fun x hx ↦
    Finset.sum_congr rfl fun y hy ↦ by
      have hx4 := (Finset.mem_Icc.mp hx).2; have hy4 := (Finset.mem_Icc.mp hy).2
      rw [show 4 + 1 - (x + y) = (4 - (x + y)) + 1 by omega, show 3 - 1 - 1 = 1 from rfl,
        flattenedPermCount_succ_one, mul_one]
  rw [Finset.sum_congr rfl hsub]; decide

/-- Strict paper-regime witness (`1 ≤ s + r < k < n`): $f^{(2)}(\mathbf{1}_1; 6, 3) = 72$. -/
theorem flatInsSepCount_one_six_three_two : flatInsSepCount 1 6 3 2 = 72 := by
  rw [flatInsSepCount_eq_sum_composition 1 5 3 1, Finset.sum_Icc_succ_top (by decide),
    Finset.Icc_self, Finset.sum_singleton,
    Composition.card_filter_length_eq_choose (by decide) le_rfl,
    Composition.card_filter_length_eq_choose (by decide) (by decide),
    flatInsSepDistinctOnesCount_one_six_three_two,
    flatInsSepDistinctOnesCount_eq_flattenedPermSepCount 0 5 3 1,
    ← flatInsSepSameOneCount_eq_flattenedPermSepCount 1 5 3 1,
    flatInsSepSameOneCount_one_six_three_two]; decide

end
end Papers.arxiv_2210_14206
