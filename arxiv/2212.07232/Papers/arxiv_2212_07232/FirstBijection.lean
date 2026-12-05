module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, Alan D. Sokal, "Classical
   continued fractions for some multivariate polynomials generalizing the Genocchi and median
   Genocchi numbers", arXiv:2212.07232, https://arxiv.org/abs/2212.07232, DOI:
   https://doi.org/10.1016/j.aam.2024.102756. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07232.FirstLabels
public import Papers.arxiv_2212_07232.InversionTable

/-!
# First Master Bijection and Value-Based Variant Bijection on D-Permutations

This module completes Step 3 of the first bijection (§6.3, ) and
Lemma 6.12 plus Step 3 of the alternative value-based bijection (§6.5, ) of Deb
and Sokal (`arXiv:2212.07232v1`) under standard Lean axioms.

## Main declarations and source correspondence
* **Rise/fall sets, prefix/suffix counts, cycle partitions, and Lemma 6.12 (`§6.3` L8034--8054,
  L8183--8187; `§6.5` , , L9881--9890, L10005--10054)**:
  `riseSet`, `fallSet`, `card_riseSet`, `card_fallSet`, `two_mul_card_rises_lt`,
  `two_mul_card_falls_lt`, `two_mul_card_rises_gt_evenIdx`, `riseSet_orderEmbOfFin_le`,
  `oddIdx_le_fallSet_orderEmbOfFin`, `evenPos_and_mem_riseSet_dpermAlmostDyck_iff`,
  `oddPos_and_mem_fallSet_dpermAlmostDyck_iff`, `evenPos_and_mem_fallSet_dpermAlmostDyck_iff`, and
  `mem_riseSet_dpermAlmostDyck_and_oddPos_iff`.
* **First bijection (`§6.3` Step 3, L8025--8250)**: `dpermEquivFirstLabeledAlmostDyck` and
  `dpermEquivFirstLabeledSchroder`, proving `σ ↦ (ω, ξ)` is a bijection via position-based
  inversion-table reconstruction and double counting of suffix rises and prefix falls.
* **Variant first bijection (`§6.5` Step 3, L9848--10135)**: `dpermEquivAltLabeledAlmostDyck` and
  `dpermEquivAltLabeledSchroder`, proving `σ ↦ (ω, \widehat{ξ})` is a bijection via value-based
  inversion-table reconstruction.

## Formalization Notes
None.
-/

namespace Papers.arxiv_2212_07232

open Combinatorics Equiv

public section

/-! ### Path rise/fall sets, prefix/suffix step counts, cycle partitions, and Lemma 6.12 -/

section RiseFallSets

/-- Set `F' = {i : ω_i = true}` of rise step indices of an almost-Dyck path `ω`. -/
def riseSet {n : ℕ} (ω : AlmostDyckPath n) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun i ↦ ω.1 i = true
theorem riseSet_def {n : ℕ} (ω : AlmostDyckPath n) :
    riseSet ω = Finset.univ.filter fun i ↦ ω.1 i = true := by rfl
@[simp] theorem mem_riseSet {n : ℕ} (ω : AlmostDyckPath n) (i : Fin (2 * n)) :
    i ∈ riseSet ω ↔ ω.1 i = true := by simp [riseSet_def]

/-- Set `G' = {i : ω_i = false}` of fall step indices of an almost-Dyck path `ω`. -/
def fallSet {n : ℕ} (ω : AlmostDyckPath n) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun i ↦ ω.1 i = false
theorem fallSet_def {n : ℕ} (ω : AlmostDyckPath n) :
    fallSet ω = Finset.univ.filter fun i ↦ ω.1 i = false := by rfl
@[simp] theorem mem_fallSet {n : ℕ} (ω : AlmostDyckPath n) (i : Fin (2 * n)) :
    i ∈ fallSet ω ↔ ω.1 i = false := by simp [fallSet_def]

/-- The fall-step set `fallSet ω` is the complement `(riseSet ω)ᶜ` in `Fin (2 * n)`. -/
theorem fallSet_eq_compl_riseSet {n : ℕ} (ω : AlmostDyckPath n) : fallSet ω = (riseSet ω)ᶜ := by
  ext i; simp

/-- The rise-step set `riseSet ω` and fall-step set `fallSet ω` are disjoint. -/
theorem disjoint_riseSet_fallSet {n : ℕ} (ω : AlmostDyckPath n) :
    Disjoint (riseSet ω) (fallSet ω) := by
  rw [fallSet_eq_compl_riseSet]; exact disjoint_compl_right

private theorem sum_almostDyckPath_eq_zero {n : ℕ} (ω : AlmostDyckPath n) :
    (∑ i : Fin (2 * n), if ω.1 i then (1 : ℤ) else -1) = 0 := by
  have h := ω.2.2; rw [almostDyckHeight_def] at h
  have huniv : (Finset.univ.filter fun i : Fin (2 * n) ↦ i.castSucc < Fin.last (2 * n)) =
      Finset.univ := by ext i; simp [Fin.castSucc_lt_last]
  rwa [huniv] at h

/-- Every almost-Dyck path of length `2n` has exactly `n` rise steps. -/
theorem card_riseSet {n : ℕ} (ω : AlmostDyckPath n) : (riseSet ω).card = n :=
  (card_filter_true_of_sum_ite_eq_zero (sum_almostDyckPath_eq_zero ω)).1

/-- Every almost-Dyck path of length `2n` has exactly `n` fall steps. -/
theorem card_fallSet {n : ℕ} (ω : AlmostDyckPath n) : (fallSet ω).card = n :=
  (card_filter_true_of_sum_ite_eq_zero (sum_almostDyckPath_eq_zero ω)).2

private theorem card_step_lt_succ {L : ℕ} (step : Fin L → Bool) (b : Bool) (j : Fin L) :
    (Finset.univ.filter fun i : Fin L ↦ i.castSucc < j.succ ∧ step i = b).card =
      (Finset.univ.filter fun i : Fin L ↦ i.castSucc < j.castSucc ∧ step i = b).card +
        if step j = b then 1 else 0 := by
  by_cases hb : step j = b
  · have hset : (Finset.univ.filter fun i : Fin L ↦ i.castSucc < j.succ ∧ step i = b) =
        insert j (Finset.univ.filter fun i : Fin L ↦ i.castSucc < j.castSucc ∧ step i = b) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      exact ⟨fun ⟨hle, hi⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hle).symm.imp (fun e ↦ Fin.ext e)
        fun hlt ↦ ⟨hlt, hi⟩, fun h ↦ h.elim (fun e ↦ ⟨by simp [e], e ▸ hb⟩)
        fun ⟨hlt, hi⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hi⟩⟩
    rw [hset, Finset.card_insert_of_notMem (by simp)]; simp [hb]
  · simp only [hb, ↓reduceIte, add_zero]; apply congrArg Finset.card; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_castSucc,
      Fin.val_succ]
    exact ⟨fun ⟨hle, hi⟩ ↦ ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp hle) fun e ↦ hb (Fin.ext e ▸ hi),
      hi⟩, fun ⟨hlt, hi⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hi⟩⟩

/-- Twice the number of rises among the first `k` steps of `ω` equals `k + h_k`. -/
theorem two_mul_card_rises_lt {n : ℕ} (ω : AlmostDyckPath n) (k : Fin (2 * n + 1)) :
    2 * ((Finset.univ.filter fun i : Fin (2 * n) ↦ i.castSucc < k ∧ ω.1 i = true).card : ℤ) =
      (k.val : ℤ) + almostDyckHeight ω.1 k := by
  induction k using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [card_step_lt_succ, almostDyckHeight_castSucc_succ, Fin.val_succ]
    simp only [Fin.val_castSucc] at ih
    cases ω.1 j <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_add,
      Nat.cast_one] at ih ⊢ <;> omega

/-- Twice the number of falls among the first `k` steps of `ω` equals `k - h_k`. -/
theorem two_mul_card_falls_lt {n : ℕ} (ω : AlmostDyckPath n) (k : Fin (2 * n + 1)) :
    2 * ((Finset.univ.filter fun i : Fin (2 * n) ↦ i.castSucc < k ∧ ω.1 i = false).card : ℤ) =
      (k.val : ℤ) - almostDyckHeight ω.1 k := by
  induction k using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [card_step_lt_succ, almostDyckHeight_castSucc_succ, Fin.val_succ]
    simp only [Fin.val_castSucc] at ih
    cases ω.1 j <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, add_zero,
      Nat.cast_add, Nat.cast_one] at ih ⊢ <;> omega

/-- Twice the number of rises strictly after `evenIdx k` equals `2 * (n - 1 - k.val) - h_{2k}`. -/
theorem two_mul_card_rises_gt_evenIdx {n : ℕ} (ω : AlmostDyckPath n) (k : Fin n) :
    2 * ((Finset.univ.filter fun i : Fin (2 * n) ↦ evenIdx k < i ∧ ω.1 i = true).card : ℤ) =
      2 * (n - 1 - k.val : ℤ) - almostDyckHeight ω.1 (evenIdx k).succ := by
  have hp := Finset.card_filter_add_card_filter_not (s := riseSet ω)
    (p := fun i : Fin (2 * n) ↦ i.castSucc < (evenIdx k).succ)
  have h1 : (riseSet ω).filter (fun i ↦ i.castSucc < (evenIdx k).succ) =
      Finset.univ.filter fun i ↦ i.castSucc < (evenIdx k).succ ∧ ω.1 i = true := by
    ext i; simp [and_comm]
  have h2 : (riseSet ω).filter (fun i ↦ ¬ i.castSucc < (evenIdx k).succ) =
      Finset.univ.filter fun i ↦ evenIdx k < i ∧ ω.1 i = true := by
    ext i; simp only [Finset.mem_filter, mem_riseSet, Finset.mem_univ, true_and, Fin.lt_def,
      Fin.val_castSucc, Fin.val_succ, not_lt]
    exact ⟨fun ⟨h, hl⟩ ↦ ⟨by omega, h⟩, fun ⟨hg, h⟩ ↦ ⟨h, by omega⟩⟩
  rw [h1, h2, card_riseSet ω] at hp
  have hlt := two_mul_card_rises_lt ω (evenIdx k).succ
  simp only [Fin.val_succ, val_evenIdx] at hlt; omega

private theorem almostDyckHeight_castSucc_nonneg_of_fall {n : ℕ} (ω : AlmostDyckPath n)
    (i : Fin (2 * n)) (hf : ω.1 i = false) : 0 ≤ almostDyckHeight ω.1 i.castSucc := by
  have hs := almostDyckHeight_castSucc_succ ω.1 i
  have hge := ω.2.1 i.succ
  rw [hf] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs; omega

private theorem almostDyckHeight_succ_nonneg_of_rise {n : ℕ} (ω : AlmostDyckPath n)
    {i : Fin (2 * n)} (hr : ω.1 i = true) : 0 ≤ almostDyckHeight ω.1 i.succ := by
  have hs := almostDyckHeight_castSucc_succ ω.1 i
  have hge := ω.2.1 i.castSucc
  rw [hr] at hs; simp only [↓reduceIte] at hs; omega

private theorem almostDyckHeight_le_val {n : ℕ} (ω : AlmostDyckPath n) (k : Fin (2 * n + 1)) :
    almostDyckHeight ω.1 k ≤ k.val := by
  have h := two_mul_card_falls_lt ω k; omega

private theorem almostDyckHeight_le_two_mul_sub {n : ℕ} (ω : AlmostDyckPath n)
    (k : Fin (2 * n + 1)) : almostDyckHeight ω.1 k ≤ 2 * (n : ℤ) - k.val := by
  have hsub : (Finset.univ.filter fun i : Fin (2 * n) ↦ i.castSucc < k ∧ ω.1 i = true).card ≤
      (riseSet ω).card := Finset.card_le_card fun i hi ↦
    (mem_riseSet ω i).mpr (Finset.mem_filter.mp hi).2.2
  have h := two_mul_card_rises_lt ω k; rw [card_riseSet] at hsub; omega

/-- For any rise step `x ∈ riseSet ω`, `2 * (rankInFinset (riseSet ω) x + 1) = x.val + 1 + h_x`. -/
theorem two_mul_rankInFinset_riseSet_add_one {n : ℕ} (ω : AlmostDyckPath n) {x : Fin (2 * n)}
    (hx : x ∈ riseSet ω) :
    2 * ((rankInFinset (riseSet ω) x : ℤ) + 1) = (x.val : ℤ) + 1 + almostDyckHeight ω.1 x.succ := by
  have h := two_mul_card_rises_lt ω x.succ
  rw [card_step_lt_succ, (mem_riseSet ω x).mp hx, Fin.val_succ] at h
  have hset : (Finset.univ.filter fun i : Fin (2 * n) ↦ i.castSucc < x.castSucc ∧ ω.1 i = true) =
      (riseSet ω).filter (· < x) := by
    ext i; simp [Fin.castSucc_lt_castSucc_iff, and_comm]
  rw [hset, ← rankInFinset_def] at h; simp only [↓reduceIte, Nat.cast_add, Nat.cast_one] at h
  omega

/-- For any fall step `x ∈ fallSet ω`, `2 * (rankInFinset (fallSet ω) x + 1) = x.val + 1 - h_x`. -/
theorem two_mul_rankInFinset_fallSet_add_one {n : ℕ} (ω : AlmostDyckPath n) {x : Fin (2 * n)}
    (hx : x ∈ fallSet ω) :
    2 * ((rankInFinset (fallSet ω) x : ℤ) + 1) = (x.val : ℤ) + 1 - almostDyckHeight ω.1 x.succ := by
  have h := two_mul_card_falls_lt ω x.succ
  rw [card_step_lt_succ, (mem_fallSet ω x).mp hx, Fin.val_succ] at h
  have hset : (Finset.univ.filter fun i : Fin (2 * n) ↦ i.castSucc < x.castSucc ∧ ω.1 i = false) =
      (fallSet ω).filter (· < x) := by
    ext i; simp [Fin.castSucc_lt_castSucc_iff, and_comm]
  rw [hset, ← rankInFinset_def] at h; simp only [↓reduceIte, Nat.cast_add, Nat.cast_one] at h
  omega

/-- The `j`-th rise index `f_j` of `ω` satisfies `f_j ≤ evenIdx j`. -/
theorem riseSet_orderEmbOfFin_le {n : ℕ} (ω : AlmostDyckPath n) (j : Fin n) :
    (riseSet ω).orderEmbOfFin (card_riseSet ω) j ≤ evenIdx j := by
  set f := (riseSet ω).orderEmbOfFin (card_riseSet ω) j
  have hf_mem : f ∈ riseSet ω := (riseSet ω).orderEmbOfFin_mem (card_riseSet ω) j
  have hrank := two_mul_rankInFinset_riseSet_add_one ω hf_mem
  rw [rankInFinset_orderEmbOfFin (card_riseSet ω) j] at hrank
  have hge := almostDyckHeight_succ_nonneg_of_rise ω ((mem_riseSet ω f).mp hf_mem)
  rw [Fin.le_def, val_evenIdx]; omega

/-- The `j`-th fall index `g_j` of `ω` satisfies `oddIdx j ≤ g_j`. -/
theorem oddIdx_le_fallSet_orderEmbOfFin {n : ℕ} (ω : AlmostDyckPath n) (j : Fin n) :
    oddIdx j ≤ (fallSet ω).orderEmbOfFin (card_fallSet ω) j := by
  set g := (fallSet ω).orderEmbOfFin (card_fallSet ω) j
  have hg_mem : g ∈ fallSet ω := (fallSet ω).orderEmbOfFin_mem (card_fallSet ω) j
  have hrank := two_mul_rankInFinset_fallSet_add_one ω hg_mem
  rw [rankInFinset_orderEmbOfFin (card_fallSet ω) j] at hrank
  have hge := ω.2.1 g.succ
  rw [Fin.le_def, val_oddIdx]; omega

/-- Step `i` belongs to `riseSet (dpermAlmostDyck σ)` iff `σ⁻¹(i)` is 1-based even. -/
theorem mem_riseSet_dpermAlmostDyck {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    i ∈ riseSet (dpermAlmostDyck σ) ↔ IsEvenPos (σ.1.symm i) := by
  rw [mem_riseSet]; exact dpermStep_eq_true_iff σ i

/-- Step `i` belongs to `fallSet (dpermAlmostDyck σ)` iff `σ⁻¹(i)` is 1-based odd. -/
theorem mem_fallSet_dpermAlmostDyck {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    i ∈ fallSet (dpermAlmostDyck σ) ↔ IsOddPos (σ.1.symm i) := by
  rw [mem_fallSet]; exact dpermStep_eq_false_iff σ i

/-- On `σ : DPerm n`, `F ∩ F'` consists precisely of cycle double falls and even fixed points. -/
theorem evenPos_and_mem_riseSet_dpermAlmostDyck_iff {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    (IsEvenPos i ∧ i ∈ riseSet (dpermAlmostDyck σ)) ↔
      IsCycleDoubleFall σ.1 i ∨ (σ.1 i = i ∧ IsEvenPos i) := by
  rw [mem_riseSet_dpermAlmostDyck, (dperm_parities_of_cycle_type σ.2 i).2.2.2]
  by_cases hfix : σ.1 i = i
  · simp [hfix, σ.1.symm_apply_eq.mpr hfix.symm]
  · simp [hfix, and_comm]

/-- On `σ : DPerm n`, `G ∩ G'` consists precisely of cycle double rises and odd fixed points. -/
theorem oddPos_and_mem_fallSet_dpermAlmostDyck_iff {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    (IsOddPos i ∧ i ∈ fallSet (dpermAlmostDyck σ)) ↔
      IsCycleDoubleRise σ.1 i ∨ (σ.1 i = i ∧ IsOddPos i) := by
  rw [mem_fallSet_dpermAlmostDyck, (dperm_parities_of_cycle_type σ.2 i).2.2.1]
  by_cases hfix : σ.1 i = i
  · simp [hfix, σ.1.symm_apply_eq.mpr hfix.symm]
  · simp [hfix, and_comm]

/-- On `σ : DPerm n`, `F ∩ G'` consists precisely of cycle peaks. -/
theorem evenPos_and_mem_fallSet_dpermAlmostDyck_iff {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    (IsEvenPos i ∧ i ∈ fallSet (dpermAlmostDyck σ)) ↔ IsCyclePeak σ.1 i := by
  rw [mem_fallSet_dpermAlmostDyck, (dperm_parities_of_cycle_type σ.2 i).1]
  exact ⟨fun ⟨he, ho⟩ ↦ ⟨fun hf ↦
    not_isOddPos_and_isEvenPos i ⟨(σ.1.symm_apply_eq.mpr hf.symm) ▸ ho, he⟩, ho, he⟩,
    fun ⟨_, ho, he⟩ ↦ ⟨he, ho⟩⟩

/-- On `σ : DPerm n`, `F' ∩ G` consists precisely of cycle valleys. -/
theorem mem_riseSet_dpermAlmostDyck_and_oddPos_iff {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    (i ∈ riseSet (dpermAlmostDyck σ) ∧ IsOddPos i) ↔ IsCycleValley σ.1 i := by
  rw [mem_riseSet_dpermAlmostDyck, (dperm_parities_of_cycle_type σ.2 i).2.1]
  exact ⟨fun ⟨he, ho⟩ ↦ ⟨fun hf ↦
    not_isOddPos_and_isEvenPos i ⟨ho, (σ.1.symm_apply_eq.mpr hf.symm) ▸ he⟩, he, ho⟩,
    And.right⟩

end RiseFallSets

/-! ### Extensionality and step-label helpers for `LabeledAlmostDyckPath` -/

private theorem mkFirstStepLabel_congr {h : ℤ} {b : Bool} {ξ₁ ξ₂ : ℕ} (hξ : ξ₁ = ξ₂)
    (hh : -1 ≤ h) (hb₁ : (ξ₁ : ℤ) ≤ if b then ceilHalf h else ceilHalf (h - 1))
    (hb₂ : (ξ₂ : ℤ) ≤ if b then ceilHalf h else ceilHalf (h - 1)) :
    mkFirstStepLabel h b ξ₁ hh hb₁ = mkFirstStepLabel h b ξ₂ hh hb₂ := by
  subst hξ; rfl

private theorem labeledAlmostDyckPath_ext {n : ℕ}
    {p q : LabeledAlmostDyckPath FirstRiseLabel FirstFallLabel n} (hω : p.1 = q.1)
    (hξ : ∀ i : Fin (2 * n), firstStepLabelVal (p.2 i) = firstStepLabelVal (q.2 i)) :
    p = q := by
  rcases p with ⟨ω₁, ξ₁⟩; rcases q with ⟨ω₂, ξ₂⟩; subst hω; congr 1; funext i
  have hh := ω₁.2.1 i.castSucc
  have hf := almostDyckHeight_castSucc_nonneg_of_fall ω₁ i
  exact (mkFirstStepLabel_firstStepLabelVal hh hf (ξ₁ i)).symm.trans
    ((mkFirstStepLabel_congr (hξ i) hh _ _).trans (mkFirstStepLabel_firstStepLabelVal hh hf (ξ₂ i)))

private theorem dpermAlmostDyck_eq_of_symm_iff {n : ℕ} (σ : DPerm n) (ω : AlmostDyckPath n)
    (hiff : ∀ i : Fin (2 * n), IsEvenPos (σ.1.symm i) ↔ i ∈ riseSet ω) :
    dpermAlmostDyck σ = ω := by
  apply Subtype.ext; funext i; change dpermStep σ i = ω.1 i
  rw [dpermStep_def, Bool.eq_iff_iff, decide_eq_true_eq, hiff i, mem_riseSet]

private def dpermEvenListing {n : ℕ} (σ : DPerm n) :
    FinsetListing (riseSet (dpermAlmostDyck σ)) n :=
  ⟨fun l ↦ σ.1 (evenIdx l), σ.1.injective.comp evenIdx_injective, fun l ↦
    (mem_riseSet_dpermAlmostDyck σ _).mpr (by rw [σ.1.symm_apply_apply]; exact isEvenPos_evenIdx l)⟩

private def dpermOddListing {n : ℕ} (σ : DPerm n) :
    FinsetListing (riseSet (dpermAlmostDyck σ))ᶜ n :=
  ⟨fun l ↦ σ.1 (oddIdx l), σ.1.injective.comp oddIdx_injective,
    fun l ↦ Finset.mem_compl.mpr fun hm ↦ not_isOddPos_and_isEvenPos (oddIdx l)
      ⟨isOddPos_oddIdx l, by
        have h := (mem_riseSet_dpermAlmostDyck σ _).mp hm; rwa [σ.1.symm_apply_apply] at h⟩⟩

private theorem card_add_one_le_of_image_subset {α β : Type*} {B : Finset α}
    {A : Finset β} {g : α → β} (hinj : Function.Injective g) {k : α} (hk : k ∉ B) (h0 : g k ∈ A)
    (hmem : ∀ l ∈ B, g l ∈ A) : B.card + 1 ≤ A.card := by
  classical
  have hsub : insert (g k) (B.image g) ⊆ A := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact h0
    · rcases Finset.mem_image.mp hx' with ⟨l, hl, rfl⟩; exact hmem l hl
  have hnot : g k ∉ B.image g := fun hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨l, hl, heq⟩; exact hk (hinj heq ▸ hl)
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj] at hc

private theorem two_mul_firstStepLabelVal_rise_le {n : ℕ}
    (p : LabeledAlmostDyckPath FirstRiseLabel FirstFallLabel n) {x : Fin (2 * n)}
    (hx : x ∈ riseSet p.1) :
    2 * (firstStepLabelVal (p.2 x) : ℤ) ≤ almostDyckHeight p.1.1 x.succ := by
  have hle := firstStepLabelVal_le (p.1.2.1 _) (almostDyckHeight_castSucc_nonneg_of_fall p.1 _)
    (p.2 x)
  generalize firstStepLabelVal (p.2 x) = v at hle ⊢
  have hs := almostDyckHeight_castSucc_succ p.1.1 x
  have hr := (mem_riseSet p.1 x).mp hx
  rw [hr] at hle hs; simp only [↓reduceIte, ceilHalf_def] at hle hs; omega

private theorem two_mul_firstStepLabelVal_fall_le {n : ℕ}
    (p : LabeledAlmostDyckPath FirstRiseLabel FirstFallLabel n) {x : Fin (2 * n)}
    (hx : x ∈ fallSet p.1) :
    2 * (firstStepLabelVal (p.2 x) : ℤ) ≤ almostDyckHeight p.1.1 x.succ + 1 := by
  have hle := firstStepLabelVal_le (p.1.2.1 _) (almostDyckHeight_castSucc_nonneg_of_fall p.1 _)
    (p.2 x)
  generalize firstStepLabelVal (p.2 x) = v at hle ⊢
  have hs := almostDyckHeight_castSucc_succ p.1.1 x
  have hf := (mem_fallSet p.1 x).mp hx
  rw [hf] at hle hs; simp only [Bool.false_eq_true, ↓reduceIte, ceilHalf_def] at hle hs; omega

/-! ### Section 6.3 Step 3: Position-based bijection `σ ↦ (ω, ξ)` -/

section FirstBijection

private theorem two_mul_firstStepLabelVal_evenIdx_le {n : ℕ}
    (p : LabeledAlmostDyckPath FirstRiseLabel FirstFallLabel n) (k : Fin n) :
    2 * (firstStepLabelVal (p.2 (evenIdx k)) : ℤ) ≤ almostDyckHeight p.1.1 (evenIdx k).succ := by
  by_cases hx : evenIdx k ∈ riseSet p.1
  · exact two_mul_firstStepLabelVal_rise_le p hx
  · obtain ⟨r, hr⟩ := (even_almostDyckHeight_succ_iff p.1.1 (evenIdx k)).mpr (isEvenPos_evenIdx k)
    have hf : evenIdx k ∈ fallSet p.1 := by
      rw [fallSet_eq_compl_riseSet]; exact Finset.mem_compl.mpr hx
    have hle := two_mul_firstStepLabelVal_fall_le p hf; omega

private theorem firstStepLabelVal_evenIdx_lt {n : ℕ}
    (p : LabeledAlmostDyckPath FirstRiseLabel FirstFallLabel n) (k : Fin n) :
    firstStepLabelVal (p.2 (evenIdx k)) < n - k.val := by
  have h1 := two_mul_firstStepLabelVal_evenIdx_le p k
  have h2 := almostDyckHeight_le_two_mul_sub p.1 (evenIdx k).succ
  simp only [Fin.val_succ, val_evenIdx] at h2; omega

private theorem two_mul_firstStepLabelVal_oddIdx_le {n : ℕ}
    (p : LabeledAlmostDyckPath FirstRiseLabel FirstFallLabel n) (k : Fin n) :
    2 * (firstStepLabelVal (p.2 (oddIdx k)) : ℤ) ≤ almostDyckHeight p.1.1 (oddIdx k).castSucc := by
  have hle := firstStepLabelVal_le (p.1.2.1 _)
    (almostDyckHeight_castSucc_nonneg_of_fall p.1 _) (p.2 (oddIdx k))
  generalize firstStepLabelVal (p.2 (oddIdx k)) = v at hle ⊢
  have hev : Even ((oddIdx k).castSucc).val := ⟨k.val, by simp; ring⟩
  obtain ⟨r, hr⟩ := (even_almostDyckHeight_iff p.1.1 (oddIdx k).castSucc).mpr hev
  rw [ceilHalf_def, ceilHalf_def] at hle
  by_cases hb : p.1.1 (oddIdx k) = true <;> simp only [hb, ↓reduceIte] at hle <;> omega

private theorem firstStepLabelVal_oddIdx_lt {n : ℕ}
    (p : LabeledAlmostDyckPath FirstRiseLabel FirstFallLabel n) (k : Fin n) :
    firstStepLabelVal (p.2 (oddIdx k)) < k.val + 1 := by
  have h1 := two_mul_firstStepLabelVal_oddIdx_le p k
  have h2 := almostDyckHeight_le_val p.1 (oddIdx k).castSucc
  simp only [Fin.val_castSucc, val_oddIdx] at h2; omega

private noncomputable def firstInvTablePair {n : ℕ}
    (p : LabeledAlmostDyckPath FirstRiseLabel FirstFallLabel n) : RLInvTable n × LRInvTable n :=
  (fun k ↦ ⟨firstStepLabelVal (p.2 (evenIdx k)), firstStepLabelVal_evenIdx_lt p k⟩,
   fun k ↦ ⟨firstStepLabelVal (p.2 (oddIdx k)), firstStepLabelVal_oddIdx_lt p k⟩)

private noncomputable def firstReconstructPermSub {n : ℕ}
    (p : LabeledAlmostDyckPath FirstRiseLabel FirstFallLabel n) :
    {σ : Perm (Fin (2 * n)) // ∀ i : Fin (2 * n), IsEvenPos (σ.symm i) ↔ i ∈ riseSet p.1} :=
  evenOddListingEquivPerm (riseSet p.1)
    (((listingEquivRLInvTable (card_riseSet p.1)).symm (firstInvTablePair p).1),
     ((listingEquivLRInvTable (card_compl_eq_of_card_eq (card_riseSet p.1))).symm
       (firstInvTablePair p).2))

private theorem firstReconstructPerm_even_le {n : ℕ}
    (p : LabeledAlmostDyckPath FirstRiseLabel FirstFallLabel n) (k : Fin n) :
    (firstReconstructPermSub p).1 (evenIdx k) ≤ evenIdx k := by
  set σ := (firstReconstructPermSub p).1
  have hσ_even : ∀ l, σ (evenIdx l) =
      ((listingEquivRLInvTable (card_riseSet p.1)).symm (firstInvTablePair p).1).1 l :=
    fun l ↦ evenOddListingEquivPerm_apply_evenIdx _ _ l
  have hrl : rlInvTable (fun l ↦ σ (evenIdx l)) k = firstStepLabelVal (p.2 (evenIdx k)) := by
    simp only [hσ_even]; exact rlInvTable_listingEquivRLInvTable_symm _ _ k
  by_contra hnot; push Not at hnot
  let A := Finset.univ.filter fun i : Fin (2 * n) ↦ evenIdx k < i ∧ p.1.1 i = true
  let B := (Finset.Ioi k).filter fun l : Fin n ↦ evenIdx k < σ (evenIdx l)
  let C := (Finset.Ioi k).filter fun l : Fin n ↦ ¬ evenIdx k < σ (evenIdx l)
  have hmemA : ∀ l : Fin n, evenIdx k < σ (evenIdx l) → σ (evenIdx l) ∈ A := fun l hl ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, (mem_riseSet p.1 _).mp
      (((firstReconstructPermSub p).2 (σ (evenIdx l))).mp (by
        change IsEvenPos (σ.symm (σ (evenIdx l)))
        rw [σ.symm_apply_apply]; exact isEvenPos_evenIdx l))⟩
  have hBA : B.card + 1 ≤ A.card := card_add_one_le_of_image_subset
    (σ.injective.comp evenIdx_injective) (by simp [B]) (hmemA k hnot)
    fun l hl ↦ hmemA l (Finset.mem_filter.mp hl).2
  have hBC : B.card + C.card = n - 1 - k.val :=
    (Finset.card_filter_add_card_filter_not _).trans (Fin.card_Ioi k)
  have hCle : C.card ≤ firstStepLabelVal (p.2 (evenIdx k)) := by
    rw [← hrl, rlInvTable_def]; refine Finset.card_le_card fun l hl ↦ ?_
    rcases Finset.mem_filter.mp hl with ⟨hkl, hle⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mp hkl,
      lt_of_le_of_lt (not_lt.mp hle) hnot⟩
  have h2A : 2 * (A.card : ℤ) =
      2 * (n - 1 - k.val : ℤ) - almostDyckHeight p.1.1 (evenIdx k).succ :=
    two_mul_card_rises_gt_evenIdx p.1 k
  have h2ξ := two_mul_firstStepLabelVal_evenIdx_le p k
  have := k.isLt; omega

private theorem firstReconstructPerm_odd_le {n : ℕ}
    (p : LabeledAlmostDyckPath FirstRiseLabel FirstFallLabel n) (k : Fin n) :
    oddIdx k ≤ (firstReconstructPermSub p).1 (oddIdx k) := by
  set σ := (firstReconstructPermSub p).1
  have hσ_odd : ∀ l, σ (oddIdx l) =
      ((listingEquivLRInvTable (card_compl_eq_of_card_eq (card_riseSet p.1))).symm
        (firstInvTablePair p).2).1 l :=
    fun l ↦ evenOddListingEquivPerm_apply_oddIdx _ _ l
  have hlr : lrInvTable (fun l ↦ σ (oddIdx l)) k = firstStepLabelVal (p.2 (oddIdx k)) := by
    simp only [hσ_odd]; exact lrInvTable_listingEquivLRInvTable_symm _ _ k
  by_contra hnot; push Not at hnot
  let A := Finset.univ.filter fun i : Fin (2 * n) ↦
    i.castSucc < (oddIdx k).castSucc ∧ p.1.1 i = false
  let B := (Finset.Iio k).filter fun l : Fin n ↦ σ (oddIdx l) < oddIdx k
  let C := (Finset.Iio k).filter fun l : Fin n ↦ ¬ σ (oddIdx l) < oddIdx k
  have hmemA : ∀ l : Fin n, σ (oddIdx l) < oddIdx k → σ (oddIdx l) ∈ A := fun l hl ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_castSucc_iff.mpr hl, ?_⟩
    by_contra htr; have hm : σ (oddIdx l) ∈ riseSet p.1 :=
      (mem_riseSet p.1 _).mpr (Bool.eq_true_of_not_eq_false htr)
    have he : IsEvenPos (σ.symm (σ (oddIdx l))) := ((firstReconstructPermSub p).2 _).mpr hm
    rw [σ.symm_apply_apply] at he
    exact not_isOddPos_and_isEvenPos (oddIdx l) ⟨isOddPos_oddIdx l, he⟩
  have hBA : B.card + 1 ≤ A.card := card_add_one_le_of_image_subset
    (σ.injective.comp oddIdx_injective) (by simp [B]) (hmemA k hnot)
    fun l hl ↦ hmemA l (Finset.mem_filter.mp hl).2
  have hBC : B.card + C.card = k.val :=
    (Finset.card_filter_add_card_filter_not _).trans (Fin.card_Iio k)
  have hCle : C.card ≤ firstStepLabelVal (p.2 (oddIdx k)) := by
    rw [← hlr, lrInvTable_def]; refine Finset.card_le_card fun l hl ↦ ?_
    rcases Finset.mem_filter.mp hl with ⟨hlk, hge⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Iio.mp hlk,
      lt_of_lt_of_le hnot (not_lt.mp hge)⟩
  have h2A : 2 * (A.card : ℤ) =
      (((oddIdx k).castSucc).val : ℤ) - almostDyckHeight p.1.1 (oddIdx k).castSucc :=
    two_mul_card_falls_lt p.1 (oddIdx k).castSucc
  simp only [Fin.val_castSucc, val_oddIdx] at h2A
  have h2ξ := two_mul_firstStepLabelVal_oddIdx_le p k; omega

private noncomputable def firstLabeledToDPerm {n : ℕ}
    (p : LabeledAlmostDyckPath FirstRiseLabel FirstFallLabel n) : DPerm n :=
  ⟨(firstReconstructPermSub p).1, by
    rw [isDPerm_def]; intro i; refine ⟨fun ho ↦ ?_, fun he ↦ ?_⟩
    · rw [← oddIdx_halfIdx_of_isOddPos ho]; exact firstReconstructPerm_odd_le p (halfIdx i)
    · rw [← evenIdx_halfIdx_of_isEvenPos he]; exact firstReconstructPerm_even_le p (halfIdx i)⟩

/-- Canonical first master bijection `σ ↦ (ω, ξ)` between `DPerm n` and
`(FirstRiseLabel, FirstFallLabel)`-labeled almost-Dyck paths of length `2n`. -/
noncomputable def dpermEquivFirstLabeledAlmostDyck (n : ℕ) :
    DPerm n ≃ LabeledAlmostDyckPath FirstRiseLabel FirstFallLabel n where
  toFun := dpermToFirstLabeled
  invFun := firstLabeledToDPerm
  left_inv σ := by
    apply Subtype.ext; apply Equiv.ext; intro i
    have hF := card_riseSet (dpermAlmostDyck σ)
    have hG := card_compl_eq_of_card_eq hF
    change (firstReconstructPermSub ⟨dpermAlmostDyck σ, dpermFirstStepLabel σ⟩).1 i = σ.1 i
    dsimp only [firstReconstructPermSub]
    rcases isOddPos_or_isEvenPos i with ho | he
    · rw [← oddIdx_halfIdx_of_isOddPos ho, evenOddListingEquivPerm_apply_oddIdx]
      have hq : listingEquivLRInvTable hG (dpermOddListing σ) =
          (firstInvTablePair ⟨dpermAlmostDyck σ, dpermFirstStepLabel σ⟩).2 :=
        funext fun k ↦ Fin.ext <| (val_listingEquivLRInvTable_apply hG _ k).trans <| by
          change lrInvTable (fun l ↦ σ.1 (oddIdx l)) k =
            firstStepLabelVal (dpermFirstStepLabel σ (oddIdx k))
          rw [firstStepLabelVal_dpermFirstStepLabel, firstLabel_oddIdx, lrInvTable_def]
      rw [← hq, (listingEquivLRInvTable hG).symm_apply_apply]; rfl
    · rw [← evenIdx_halfIdx_of_isEvenPos he, evenOddListingEquivPerm_apply_evenIdx]
      have hq : listingEquivRLInvTable hF (dpermEvenListing σ) =
          (firstInvTablePair ⟨dpermAlmostDyck σ, dpermFirstStepLabel σ⟩).1 :=
        funext fun k ↦ Fin.ext <| (val_listingEquivRLInvTable_apply hF _ k).trans <| by
          change rlInvTable (fun l ↦ σ.1 (evenIdx l)) k =
            firstStepLabelVal (dpermFirstStepLabel σ (evenIdx k))
          rw [firstStepLabelVal_dpermFirstStepLabel, firstLabel_evenIdx, rlInvTable_def]
      rw [← hq, (listingEquivRLInvTable hF).symm_apply_apply]; rfl
  right_inv p := by
    set σ := firstLabeledToDPerm p
    refine labeledAlmostDyckPath_ext (dpermAlmostDyck_eq_of_symm_iff σ p.1
      (firstReconstructPermSub p).2) fun i ↦ ?_
    change firstStepLabelVal (dpermFirstStepLabel σ i) = firstStepLabelVal (p.2 i)
    rw [firstStepLabelVal_dpermFirstStepLabel]
    rcases isOddPos_or_isEvenPos i with ho | he
    · rw [← oddIdx_halfIdx_of_isOddPos ho, firstLabel_oddIdx,
        ← lrInvTable_def (fun m ↦ σ.1 (oddIdx m))]
      have hσ_odd : (fun l ↦ σ.1 (oddIdx l)) =
          ((listingEquivLRInvTable (card_compl_eq_of_card_eq (card_riseSet p.1))).symm
            (firstInvTablePair p).2).1 :=
        funext fun l ↦ evenOddListingEquivPerm_apply_oddIdx _ _ l
      rw [hσ_odd, lrInvTable_listingEquivLRInvTable_symm]; rfl
    · rw [← evenIdx_halfIdx_of_isEvenPos he, firstLabel_evenIdx,
        ← rlInvTable_def (fun m ↦ σ.1 (evenIdx m))]
      have hσ_even : (fun l ↦ σ.1 (evenIdx l)) =
          ((listingEquivRLInvTable (card_riseSet p.1)).symm (firstInvTablePair p).1).1 :=
        funext fun l ↦ evenOddListingEquivPerm_apply_evenIdx _ _ l
      rw [hσ_even, rlInvTable_listingEquivRLInvTable_symm]; rfl

@[simp] theorem dpermEquivFirstLabeledAlmostDyck_apply {n : ℕ} (σ : DPerm n) :
    dpermEquivFirstLabeledAlmostDyck n σ = dpermToFirstLabeled σ := by rfl

/-- Canonical first master bijection between `DPerm n` and
`(FirstRiseLabel, FirstFallLabel, ZeroLevelLabel)`-labeled Schröder paths of length `2n`. -/
noncomputable def dpermEquivFirstLabeledSchroder (n : ℕ) :
    DPerm n ≃ LabeledSchroderPath FirstRiseLabel FirstFallLabel ZeroLevelLabel (2 * n) 0 0 :=
  (dpermEquivFirstLabeledAlmostDyck n).trans
    (labeledAlmostDyckEquivLabeledSchroder FirstRiseLabel FirstFallLabel n)

@[simp] theorem dpermEquivFirstLabeledSchroder_apply {n : ℕ} (σ : DPerm n) :
    dpermEquivFirstLabeledSchroder n σ =
      labeledAlmostDyckEquivLabeledSchroder FirstRiseLabel FirstFallLabel n
        (dpermToFirstLabeled σ) := by rfl

end FirstBijection

/-! ### Section 6.5 Step 3: Variant value-based bijection `σ ↦ (ω, \widehat{ξ})` -/

section AltBijection

private theorem altLabel_eq_valRLInvTable {n : ℕ} (σ : DPerm n) {x : Fin (2 * n)}
    (hx : IsEvenPos (σ.1.symm x)) : altLabel σ x = valRLInvTable (fun k ↦ σ.1 (evenIdx k)) x := by
  have hx_eq : σ.1 (evenIdx (halfIdx (σ.1.symm x))) = x := by
    rw [evenIdx_halfIdx_of_isEvenPos hx, σ.1.apply_symm_apply]
  conv_lhs => rw [← hx_eq]
  rw [altLabel_apply_evenIdx, ← rlInvTable_def (fun l ↦ σ.1 (evenIdx l)),
    ← valRLInvTable_apply_eq (x := fun l ↦ σ.1 (evenIdx l))
      (σ.1.injective.comp evenIdx_injective), hx_eq]

private theorem altLabel_eq_valLRInvTable {n : ℕ} (σ : DPerm n) {x : Fin (2 * n)}
    (hx : IsOddPos (σ.1.symm x)) : altLabel σ x = valLRInvTable (fun k ↦ σ.1 (oddIdx k)) x := by
  have hx_eq : σ.1 (oddIdx (halfIdx (σ.1.symm x))) = x := by
    rw [oddIdx_halfIdx_of_isOddPos hx, σ.1.apply_symm_apply]
  conv_lhs => rw [← hx_eq]
  rw [altLabel_apply_oddIdx, ← lrInvTable_def (fun l ↦ σ.1 (oddIdx l)),
    ← valLRInvTable_apply_eq (x := fun l ↦ σ.1 (oddIdx l))
      (σ.1.injective.comp oddIdx_injective), hx_eq]

private theorem firstStepLabelVal_riseOrderEmb_lt {n : ℕ}
    (p : LabeledAlmostDyckPath FirstRiseLabel FirstFallLabel n) (j : Fin n) :
    firstStepLabelVal (p.2 ((riseSet p.1).orderEmbOfFin (card_riseSet p.1) j)) < j.val + 1 := by
  set x := (riseSet p.1).orderEmbOfFin (card_riseSet p.1) j
  have hx : x ∈ riseSet p.1 := (riseSet p.1).orderEmbOfFin_mem (card_riseSet p.1) j
  have hrank := two_mul_rankInFinset_riseSet_add_one p.1 hx
  rw [rankInFinset_orderEmbOfFin (card_riseSet p.1) j] at hrank
  have h2ξ := two_mul_firstStepLabelVal_rise_le p hx; omega

private theorem firstStepLabelVal_complRiseOrderEmb_lt {n : ℕ}
    (p : LabeledAlmostDyckPath FirstRiseLabel FirstFallLabel n) (j : Fin n) :
    firstStepLabelVal (p.2 ((riseSet p.1)ᶜ.orderEmbOfFin
      (card_compl_eq_of_card_eq (card_riseSet p.1)) j)) < n - j.val := by
  have hcompl := (fallSet_eq_compl_riseSet p.1).symm
  set x := (riseSet p.1)ᶜ.orderEmbOfFin (card_compl_eq_of_card_eq (card_riseSet p.1)) j
  have hx : x ∈ fallSet p.1 := hcompl ▸ (riseSet p.1)ᶜ.orderEmbOfFin_mem _ j
  have hrank := two_mul_rankInFinset_fallSet_add_one p.1 hx
  have hr_eq : rankInFinset (fallSet p.1) x = j.val := by
    rw [fallSet_eq_compl_riseSet]
    exact rankInFinset_orderEmbOfFin (card_compl_eq_of_card_eq (card_riseSet p.1)) j
  rw [hr_eq] at hrank
  have h2ξ := two_mul_firstStepLabelVal_fall_le p hx
  have hlt := x.isLt; omega

private noncomputable def altInvTablePair {n : ℕ}
    (p : LabeledAlmostDyckPath FirstRiseLabel FirstFallLabel n) : LRInvTable n × RLInvTable n :=
  (fun j ↦ ⟨firstStepLabelVal (p.2 ((riseSet p.1).orderEmbOfFin (card_riseSet p.1) j)),
      firstStepLabelVal_riseOrderEmb_lt p j⟩,
   fun j ↦ ⟨firstStepLabelVal (p.2 ((riseSet p.1)ᶜ.orderEmbOfFin
      (card_compl_eq_of_card_eq (card_riseSet p.1)) j)),
      firstStepLabelVal_complRiseOrderEmb_lt p j⟩)

private noncomputable def altReconstructPermSub {n : ℕ}
    (p : LabeledAlmostDyckPath FirstRiseLabel FirstFallLabel n) :
    {σ : Perm (Fin (2 * n)) // ∀ i : Fin (2 * n), IsEvenPos (σ.symm i) ↔ i ∈ riseSet p.1} :=
  evenOddListingEquivPerm (riseSet p.1)
    (((listingEquivValRLInvTable (card_riseSet p.1)).symm (altInvTablePair p).1),
     ((listingEquivValLRInvTable (card_compl_eq_of_card_eq (card_riseSet p.1))).symm
       (altInvTablePair p).2))

private theorem valRLInvTable_altReconstruct_eq {n : ℕ}
    (p : LabeledAlmostDyckPath FirstRiseLabel FirstFallLabel n) {x : Fin (2 * n)}
    (hx : x ∈ riseSet p.1) :
    valRLInvTable (fun k : Fin n ↦ (altReconstructPermSub p).1 (evenIdx k)) x =
      firstStepLabelVal (p.2 x) := by
  have hσ_even : (fun k : Fin n ↦ (altReconstructPermSub p).1 (evenIdx k)) =
      ((listingEquivValRLInvTable (card_riseSet p.1)).symm (altInvTablePair p).1).1 :=
    funext fun k ↦ evenOddListingEquivPerm_apply_evenIdx _ _ k
  have hemb := orderEmbOfFin_rankInFinset (card_riseSet p.1) hx
  conv_lhs => rw [hσ_even, ← hemb]
  rw [valRLInvTable_listingEquivValRLInvTable_symm]
  exact congrArg (fun y ↦ firstStepLabelVal (p.2 y)) hemb

private theorem valLRInvTable_altReconstruct_eq {n : ℕ}
    (p : LabeledAlmostDyckPath FirstRiseLabel FirstFallLabel n) {x : Fin (2 * n)}
    (hx : x ∈ (riseSet p.1)ᶜ) :
    valLRInvTable (fun k : Fin n ↦ (altReconstructPermSub p).1 (oddIdx k)) x =
      firstStepLabelVal (p.2 x) := by
  have hcard := card_compl_eq_of_card_eq (card_riseSet p.1)
  have hσ_odd : (fun k : Fin n ↦ (altReconstructPermSub p).1 (oddIdx k)) =
      ((listingEquivValLRInvTable hcard).symm (altInvTablePair p).2).1 :=
    funext fun k ↦ evenOddListingEquivPerm_apply_oddIdx _ _ k
  have hemb := orderEmbOfFin_rankInFinset hcard hx
  conv_lhs => rw [hσ_odd, ← hemb]
  rw [valLRInvTable_listingEquivValLRInvTable_symm]
  exact congrArg (fun y ↦ firstStepLabelVal (p.2 y)) hemb

private theorem altReconstructPerm_even_le {n : ℕ}
    (p : LabeledAlmostDyckPath FirstRiseLabel FirstFallLabel n) (k : Fin n) :
    (altReconstructPermSub p).1 (evenIdx k) ≤ evenIdx k := by
  let xEven := (listingEquivValRLInvTable (card_riseSet p.1)).symm (altInvTablePair p).1
  have hσ_eq : ∀ l, (altReconstructPermSub p).1 (evenIdx l) = xEven.1 l :=
    fun l ↦ evenOddListingEquivPerm_apply_evenIdx _ _ l
  have hx : xEven.1 k ∈ riseSet p.1 := xEven.2.2 k
  have hrl_eq : rlInvTable xEven.1 k = firstStepLabelVal (p.2 (xEven.1 k)) := by
    rw [← valRLInvTable_apply_eq xEven.2.1 k]
    simpa [hσ_eq] using valRLInvTable_altReconstruct_eq p hx
  have hpig := rankInFinset_le_add_rlInvTable (card_riseSet p.1) xEven k
  rw [hrl_eq] at hpig
  have hrank := two_mul_rankInFinset_riseSet_add_one p.1 hx
  have h2ξ := two_mul_firstStepLabelVal_rise_le p hx
  rw [hσ_eq k, Fin.le_def, val_evenIdx]; omega

private theorem altReconstructPerm_odd_le {n : ℕ}
    (p : LabeledAlmostDyckPath FirstRiseLabel FirstFallLabel n) (k : Fin n) :
    oddIdx k ≤ (altReconstructPermSub p).1 (oddIdx k) := by
  let xOdd := (listingEquivValLRInvTable
    (card_compl_eq_of_card_eq (card_riseSet p.1))).symm (altInvTablePair p).2
  have hσ_eq : ∀ l, (altReconstructPermSub p).1 (oddIdx l) = xOdd.1 l :=
    fun l ↦ evenOddListingEquivPerm_apply_oddIdx _ _ l
  have hx_c : xOdd.1 k ∈ (riseSet p.1)ᶜ := xOdd.2.2 k
  have hx : xOdd.1 k ∈ fallSet p.1 := (fallSet_eq_compl_riseSet p.1).symm ▸ hx_c
  have hlr_eq : lrInvTable xOdd.1 k = firstStepLabelVal (p.2 (xOdd.1 k)) := by
    rw [← valLRInvTable_apply_eq xOdd.2.1 k]
    simpa [hσ_eq] using valLRInvTable_altReconstruct_eq p hx_c
  have hpig := le_rankInFinset_add_lrInvTable xOdd k
  have hrk : rankInFinset (riseSet p.1)ᶜ (xOdd.1 k) = rankInFinset (fallSet p.1) (xOdd.1 k) := by
    rw [fallSet_eq_compl_riseSet]
  rw [hlr_eq, hrk] at hpig
  have hrank := two_mul_rankInFinset_fallSet_add_one p.1 hx
  have h2ξ := two_mul_firstStepLabelVal_fall_le p hx
  rw [hσ_eq k, Fin.le_def, val_oddIdx]; omega

private noncomputable def altLabeledToDPerm {n : ℕ}
    (p : LabeledAlmostDyckPath FirstRiseLabel FirstFallLabel n) : DPerm n :=
  ⟨(altReconstructPermSub p).1, by
    rw [isDPerm_def]; intro i; refine ⟨fun ho ↦ ?_, fun he ↦ ?_⟩
    · rw [← oddIdx_halfIdx_of_isOddPos ho]; exact altReconstructPerm_odd_le p (halfIdx i)
    · rw [← evenIdx_halfIdx_of_isEvenPos he]; exact altReconstructPerm_even_le p (halfIdx i)⟩

/-- Canonical alternative master bijection `σ ↦ (ω, \widehat{ξ})` between `DPerm n` and
`(FirstRiseLabel, FirstFallLabel)`-labeled almost-Dyck paths of length `2n`. -/
noncomputable def dpermEquivAltLabeledAlmostDyck (n : ℕ) :
    DPerm n ≃ LabeledAlmostDyckPath FirstRiseLabel FirstFallLabel n where
  toFun := dpermToAltLabeled
  invFun := altLabeledToDPerm
  left_inv σ := by
    apply Subtype.ext; apply Equiv.ext; intro i
    have hF := card_riseSet (dpermAlmostDyck σ)
    have hG := card_compl_eq_of_card_eq hF
    change (altReconstructPermSub ⟨dpermAlmostDyck σ, dpermAltStepLabel σ⟩).1 i = σ.1 i
    dsimp only [altReconstructPermSub]
    rcases isOddPos_or_isEvenPos i with ho | he
    · rw [← oddIdx_halfIdx_of_isOddPos ho, evenOddListingEquivPerm_apply_oddIdx]
      have hq : listingEquivValLRInvTable hG (dpermOddListing σ) =
          (altInvTablePair ⟨dpermAlmostDyck σ, dpermAltStepLabel σ⟩).2 :=
        funext fun j ↦ Fin.ext <| (val_listingEquivValLRInvTable_apply hG _ j).trans <| by
          set x := (riseSet (dpermAlmostDyck σ))ᶜ.orderEmbOfFin hG j
          have hox : IsOddPos (σ.1.symm x) := by
            rw [← mem_fallSet_dpermAlmostDyck, fallSet_eq_compl_riseSet]
            exact (riseSet _)ᶜ.orderEmbOfFin_mem hG j
          exact (altLabel_eq_valLRInvTable σ hox).symm.trans
            (firstStepLabelVal_dpermAltStepLabel σ x).symm
      rw [← hq, (listingEquivValLRInvTable hG).symm_apply_apply]; rfl
    · rw [← evenIdx_halfIdx_of_isEvenPos he, evenOddListingEquivPerm_apply_evenIdx]
      have hq : listingEquivValRLInvTable hF (dpermEvenListing σ) =
          (altInvTablePair ⟨dpermAlmostDyck σ, dpermAltStepLabel σ⟩).1 :=
        funext fun j ↦ Fin.ext <| (val_listingEquivValRLInvTable_apply hF _ j).trans <| by
          set x := (riseSet (dpermAlmostDyck σ)).orderEmbOfFin hF j
          have hex : IsEvenPos (σ.1.symm x) := (mem_riseSet_dpermAlmostDyck σ x).mp
            ((riseSet _).orderEmbOfFin_mem hF j)
          exact (altLabel_eq_valRLInvTable σ hex).symm.trans
            (firstStepLabelVal_dpermAltStepLabel σ x).symm
      rw [← hq, (listingEquivValRLInvTable hF).symm_apply_apply]; rfl
  right_inv p := by
    set σ := altLabeledToDPerm p
    refine labeledAlmostDyckPath_ext (dpermAlmostDyck_eq_of_symm_iff σ p.1
      (altReconstructPermSub p).2) fun i ↦ ?_
    change firstStepLabelVal (dpermAltStepLabel σ i) = firstStepLabelVal (p.2 i)
    rw [firstStepLabelVal_dpermAltStepLabel]
    by_cases hi : i ∈ riseSet p.1
    · exact (altLabel_eq_valRLInvTable σ (((altReconstructPermSub p).2 i).mpr hi)).trans
        (valRLInvTable_altReconstruct_eq p hi)
    · have ho : IsOddPos (σ.1.symm i) := (not_isEvenPos_iff_isOddPos _).mp
        fun he ↦ hi (((altReconstructPermSub p).2 i).mp he)
      exact (altLabel_eq_valLRInvTable σ ho).trans
        (valLRInvTable_altReconstruct_eq p (Finset.mem_compl.mpr hi))

@[simp] theorem dpermEquivAltLabeledAlmostDyck_apply {n : ℕ} (σ : DPerm n) :
    dpermEquivAltLabeledAlmostDyck n σ = dpermToAltLabeled σ := by rfl

/-- Canonical alternative master bijection between `DPerm n` and
`(FirstRiseLabel, FirstFallLabel, ZeroLevelLabel)`-labeled Schröder paths of length `2n`. -/
noncomputable def dpermEquivAltLabeledSchroder (n : ℕ) :
    DPerm n ≃ LabeledSchroderPath FirstRiseLabel FirstFallLabel ZeroLevelLabel (2 * n) 0 0 :=
  (dpermEquivAltLabeledAlmostDyck n).trans
    (labeledAlmostDyckEquivLabeledSchroder FirstRiseLabel FirstFallLabel n)

@[simp] theorem dpermEquivAltLabeledSchroder_apply {n : ℕ} (σ : DPerm n) :
    dpermEquivAltLabeledSchroder n σ =
      labeledAlmostDyckEquivLabeledSchroder FirstRiseLabel FirstFallLabel n
        (dpermToAltLabeled σ) := by rfl

end AltBijection

end

end Papers.arxiv_2212_07232
