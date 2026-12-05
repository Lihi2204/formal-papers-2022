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

public import Papers.arxiv_2212_07232.AlmostDyck
public import Papers.arxiv_2212_07232.Polynomials

/-!
# Almost-Dyck Path Construction and Step Labels for D-Permutations

This module formalizes Subsections 6.1, 6.2, and the label lemmas of Subsection 6.5 of Deb and
Sokal (`arXiv:2212.07232v1`) under standard Lean axioms:
* **Step 1 (§6.1, Lemma 6.1)**: `dpermStep`, `freeTopSet`, `freeBotSet`, `freeTopCount`,
  `freeBotCount`, `permFreeMotzkinPath`, `dpermHeight_eq_freeTopCount`, `dpermHeight_succ_eq`,
  `freeTopCount_eq_toNat_dpermHeight`, `dpermAlmostDyck`, `dpermHeight_eq_neg_one_iff`, and
  `dpermHeight_excursion_iff`.
* **Step 2 (§6.2, Lemmas 6.2--6.6)**: `FirstRiseLabel`, `FirstFallLabel`, `firstLabel`, Lemmas
  6.2--6.6, `dpermToFirstLabeled`, and `lemma_record_even_counterexample` (in Lemma 6.6(d) for
  even `i`, `h_i = 0 ∧ ξ_i = 0` also holds when `s_i` is a fall `1 → 0`, e.g. `σ = (1, 2)` at
  `i = 2`; requiring `s_i` to be a rise gives the sharp equivalence `isRecord_even_iff`).
* **Alternative labels (§6.5, Lemmas 6.7--6.11)**: `altLabel`, `altLabel_eq_firstLabel_symm`,
  Lemmas 6.7--6.11, and `dpermToAltLabeled`.
-/

namespace Papers.arxiv_2212_07232

open Combinatorics Equiv

public section

/-! ### Combinatorial and arithmetic helpers -/

private theorem card_filter_perm {N : ℕ} (e : Perm (Fin N)) (P : Fin N → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j ↦ P (e j)).card = (Finset.univ.filter P).card := by
  rw [← Finset.card_map e.toEmbedding]
  exact congrArg Finset.card (Finset.ext fun x ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨j, hj, hje⟩ ↦ hje ▸ hj,
      fun hx ↦ ⟨e.symm x, by simpa using hx, e.apply_symm_apply x⟩⟩)

private theorem card_filter_split {α : Type*} [Fintype α] (P Q R : α → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (hiff : ∀ x, P x ↔ Q x ∨ R x) (hdisj : ∀ x, ¬ (Q x ∧ R x)) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card + (Finset.univ.filter R).card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun x _ hq hr ↦ hdisj x ⟨hq, hr⟩)]
  exact congrArg Finset.card (Finset.ext fun x ↦ by simp [hiff x])

private theorem card_split_upper {N : ℕ} (P : Fin N → Prop) [DecidablePred P] (f : Fin N → Fin N)
    {a b : Fin N} (hab : a ≤ b) (hne : ∀ j, P j → f j ≠ b) :
    (Finset.univ.filter fun j ↦ P j ∧ a < f j).card =
      (Finset.univ.filter fun j ↦ P j ∧ a < f j ∧ f j < b).card +
        (Finset.univ.filter fun j ↦ P j ∧ b < f j).card := by
  refine card_filter_split _ _ _ (fun j ↦ ⟨fun ⟨hp, ha⟩ ↦ ?_, fun h ↦ ?_⟩)
    fun _ ⟨h1, h2⟩ ↦ lt_asymm h1.2.2 h2.2
  · exact (lt_or_gt_of_ne (hne j hp)).elim (fun h ↦ Or.inl ⟨hp, ha, h⟩) fun h ↦ Or.inr ⟨hp, h⟩
  · exact h.elim (fun ⟨hp, ha, _⟩ ↦ ⟨hp, ha⟩) fun ⟨hp, hb⟩ ↦ ⟨hp, lt_of_le_of_lt hab hb⟩

private theorem card_split_lower {N : ℕ} (P : Fin N → Prop) [DecidablePred P] (f : Fin N → Fin N)
    {a b : Fin N} (hba : b ≤ a) (hne : ∀ j, P j → f j ≠ b) :
    (Finset.univ.filter fun j ↦ P j ∧ f j < a).card =
      (Finset.univ.filter fun j ↦ P j ∧ b < f j ∧ f j < a).card +
        (Finset.univ.filter fun j ↦ P j ∧ f j < b).card := by
  refine card_filter_split _ _ _ (fun j ↦ ⟨fun ⟨hp, ha⟩ ↦ ?_, fun h ↦ ?_⟩)
    fun _ ⟨h1, h2⟩ ↦ lt_asymm h1.2.1 h2.2
  · exact (lt_or_gt_of_ne (hne j hp)).elim (fun h ↦ Or.inr ⟨hp, h⟩) fun h ↦ Or.inl ⟨hp, h, ha⟩
  · exact h.elim (fun ⟨hp, _, ha⟩ ↦ ⟨hp, ha⟩) fun ⟨hp, hb⟩ ↦ ⟨hp, lt_of_lt_of_le hb hba⟩

private theorem eq_of_sub_eq_add_ite {c : ℤ} {ξ m : ℕ} {P : Prop} [Decidable P]
    (hcr : c - (ξ : ℤ) = (m : ℤ) + if P then 1 else 0) (hm : ¬ P → m = 0) :
    ¬ P ↔ (ξ : ℤ) = c := by
  by_cases hp : P
  · simp only [hp, not_true_eq_false, ↓reduceIte, false_iff] at hcr ⊢; omega
  · simp only [hp, not_false_eq_true, hm hp, Nat.cast_zero, ↓reduceIte, add_zero, true_iff]
      at hcr ⊢; omega

/-- Integer ceiling of half an integer, `⌈z / 2⌉ = (z + 1) / 2`. -/
@[expose] def ceilHalf (z : ℤ) : ℤ := (z + 1) / 2
theorem ceilHalf_def (z : ℤ) : ceilHalf z = (z + 1) / 2 := by rfl
@[simp] theorem ceilHalf_two_mul (k : ℤ) : ceilHalf (2 * k) = k := by rw [ceilHalf_def]; omega
@[simp] theorem ceilHalf_two_mul_sub_one (k : ℤ) : ceilHalf (2 * k - 1) = k := by
  rw [ceilHalf_def]; omega

theorem even_almostDyckHeight_iff {L : ℕ} (step : Fin L → Bool) (k : Fin (L + 1)) :
    Even (almostDyckHeight step k) ↔ Even k.val := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [almostDyckHeight_castSucc_succ]; simp only [Fin.val_castSucc] at ih
    simp only [Fin.val_succ, Int.even_iff, Nat.even_iff] at ih ⊢
    cases step i <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
@[simp] theorem even_almostDyckHeight_succ_iff {n : ℕ} (step : Fin (2 * n) → Bool)
    (i : Fin (2 * n)) : Even (almostDyckHeight step i.succ) ↔ IsEvenPos i := by
  rw [even_almostDyckHeight_iff, isEvenPos_iff, Fin.val_succ, Nat.even_add_one,
    Nat.not_even_iff_odd]
@[simp] theorem odd_almostDyckHeight_succ_iff {n : ℕ} (step : Fin (2 * n) → Bool)
    (i : Fin (2 * n)) : Odd (almostDyckHeight step i.succ) ↔ IsOddPos i := by
  rw [← Int.not_even_iff_odd, even_almostDyckHeight_succ_iff, not_isEvenPos_iff_isOddPos]

/-! ### Section 6.1 Step 1: Almost-Dyck path, free vertices, and Lemma 6.1 -/

/-- Step sequence `s_1, ..., s_{2n}` of `σ : DPerm n`: `true` (rise) iff `σ⁻¹(i)` is 1-based even.
-/
def dpermStep {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) : Bool := decide (IsEvenPos (σ.1.symm i))
theorem dpermStep_def {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    dpermStep σ i = decide (IsEvenPos (σ.1.symm i)) := by rfl
@[simp] theorem dpermStep_eq_true_iff {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    dpermStep σ i = true ↔ IsEvenPos (σ.1.symm i) := by simp [dpermStep_def]
@[simp] theorem dpermStep_eq_false_iff {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    dpermStep σ i = false ↔ IsOddPos (σ.1.symm i) := by
  rw [Bool.eq_false_iff, ne_eq, dpermStep_eq_true_iff, not_isEvenPos_iff_isOddPos]

private theorem isCycleValley_dperm_iff {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    IsCycleValley σ.1 i ↔ IsEvenPos (σ.1.symm i) ∧ IsOddPos i := by
  rw [(dperm_parities_of_cycle_type σ.2 i).2.1]
  exact ⟨And.right, fun ⟨he, ho⟩ ↦ ⟨fun hf ↦
    not_isOddPos_and_isEvenPos i ⟨ho, (σ.1.symm_apply_eq.mpr hf.symm) ▸ he⟩, he, ho⟩⟩
private theorem isCyclePeak_dperm_iff {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    IsCyclePeak σ.1 i ↔ IsOddPos (σ.1.symm i) ∧ IsEvenPos i := by
  rw [(dperm_parities_of_cycle_type σ.2 i).1]
  exact ⟨And.right, fun ⟨ho, he⟩ ↦ ⟨fun hf ↦
    not_isOddPos_and_isEvenPos i ⟨(σ.1.symm_apply_eq.mpr hf.symm) ▸ ho, he⟩, ho, he⟩⟩
private theorem lt_symm_iff_ne {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (hs : IsEvenPos (σ.1.symm i)) : i < σ.1.symm i ↔ σ.1 i ≠ i := by
  have hle : i ≤ σ.1.symm i := by simpa using ((isDPerm_def σ.1).mp σ.2 (σ.1.symm i)).2 hs
  exact ⟨fun h hf ↦ ne_of_gt h (σ.1.symm_apply_eq.mpr hf.symm),
    fun hne ↦ lt_of_le_of_ne hle fun heq ↦ hne (by simpa using congrArg σ.1 heq)⟩

/-- Free top-row vertex set `{j < k | σ(j) ≥ k}` in `Γ_k`. -/
def freeTopSet {N : ℕ} (σ : Perm (Fin N)) (k : Fin (N + 1)) : Finset (Fin N) :=
  Finset.univ.filter fun j : Fin N ↦ j.castSucc < k ∧ k ≤ (σ j).castSucc
/-- Free bottom-row vertex set `{j < k | σ⁻¹(j) ≥ k}` in `Γ_k`. -/
def freeBotSet {N : ℕ} (σ : Perm (Fin N)) (k : Fin (N + 1)) : Finset (Fin N) :=
  Finset.univ.filter fun j : Fin N ↦ j.castSucc < k ∧ k ≤ (σ.symm j).castSucc
/-- Count `f_k = #{j ≤ k : σ(j) > k}` of free top-row vertices in `Γ_k`. -/
def freeTopCount {N : ℕ} (σ : Perm (Fin N)) (k : Fin (N + 1)) : ℕ := (freeTopSet σ k).card
/-- Count `#{j ≤ k : σ⁻¹(j) > k}` of free bottom-row vertices in `Γ_k`. -/
def freeBotCount {N : ℕ} (σ : Perm (Fin N)) (k : Fin (N + 1)) : ℕ := (freeBotSet σ k).card
theorem freeTopSet_def {N : ℕ} (σ : Perm (Fin N)) (k : Fin (N + 1)) :
    freeTopSet σ k = Finset.univ.filter fun j : Fin N ↦ j.castSucc < k ∧ k ≤ (σ j).castSucc := by
  rfl
theorem freeBotSet_def {N : ℕ} (σ : Perm (Fin N)) (k : Fin (N + 1)) :
    freeBotSet σ k =
      Finset.univ.filter fun j : Fin N ↦ j.castSucc < k ∧ k ≤ (σ.symm j).castSucc := by rfl
theorem freeTopCount_def {N : ℕ} (σ : Perm (Fin N)) (k : Fin (N + 1)) :
    freeTopCount σ k =
      (Finset.univ.filter fun j : Fin N ↦ j.castSucc < k ∧ k ≤ (σ j).castSucc).card := by rfl
theorem freeBotCount_def {N : ℕ} (σ : Perm (Fin N)) (k : Fin (N + 1)) :
    freeBotCount σ k =
      (Finset.univ.filter fun j : Fin N ↦ j.castSucc < k ∧ k ≤ (σ.symm j).castSucc).card := by rfl
@[simp] theorem freeTopCount_zero {N : ℕ} (σ : Perm (Fin N)) : freeTopCount σ 0 = 0 := by
  simp [freeTopCount_def]
@[simp] theorem freeTopCount_last {N : ℕ} (σ : Perm (Fin N)) : freeTopCount σ (Fin.last N) = 0 := by
  rw [freeTopCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ ⟨_, h⟩; exact absurd (Fin.le_def.mp h) (by simp [Fin.val_last])

theorem freeTopCount_eq_freeBotCount {N : ℕ} (σ : Perm (Fin N)) (k : Fin (N + 1)) :
    freeTopCount σ k = freeBotCount σ k := by
  have hpart : ∀ τ : Perm (Fin N), (Finset.univ.filter fun j : Fin N ↦ j.castSucc < k).card =
      (Finset.univ.filter fun j : Fin N ↦ j.castSucc < k ∧ (τ j).castSucc < k).card +
        freeTopCount τ k := fun τ ↦ by
    rw [freeTopCount_def]
    exact card_filter_split _ _ _ (fun j ↦ ⟨fun hj ↦ (lt_or_ge (τ j).castSucc k).elim
      (fun h ↦ Or.inl ⟨hj, h⟩) fun h ↦ Or.inr ⟨hj, h⟩, fun h ↦ h.elim And.left And.left⟩)
      fun _ ⟨h1, h2⟩ ↦ not_le_of_gt h1.2 h2.2
  have hbij : (Finset.univ.filter fun j : Fin N ↦ j.castSucc < k ∧ (σ j).castSucc < k).card =
      (Finset.univ.filter fun j : Fin N ↦ j.castSucc < k ∧ (σ.symm j).castSucc < k).card := by
    rw [← card_filter_perm σ (fun x ↦ x.castSucc < k ∧ (σ.symm x).castSucc < k)]
    exact congrArg Finset.card (Finset.ext fun j ↦ by simp [and_comm])
  have h1 := hpart σ; have h2 := hpart σ.symm
  change freeTopCount σ k = freeTopCount σ.symm k; omega

private theorem freeTopCount_symm {N : ℕ} (σ : Perm (Fin N)) (k : Fin (N + 1)) :
    freeTopCount σ.symm k = freeTopCount σ k := (freeTopCount_eq_freeBotCount σ k).symm

theorem freeTopCount_succ {N : ℕ} (σ : Perm (Fin N)) (i : Fin N) :
    freeTopCount σ i.succ = (Finset.univ.filter fun j : Fin N ↦ j ≤ i ∧ i < σ j).card := by
  rw [freeTopCount_def]; refine congrArg Finset.card (Finset.ext fun j ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def,
    Fin.val_castSucc, Fin.val_succ]; omega

private theorem card_singleton_filter {N : ℕ} (x : Fin N) (Q : Fin N → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun j : Fin N ↦ j = x ∧ Q j).card = if Q x then 1 else 0 := by
  by_cases hq : Q x
  · have hs : (Finset.univ.filter fun j : Fin N ↦ j = x ∧ Q j) = {x} := Finset.ext fun j ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨And.left, fun h ↦ ⟨h, h ▸ hq⟩⟩
    simp [hs, hq]
  · simp only [hq, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro j _ ⟨rfl, hj⟩; exact hq hj

private theorem freeTopCount_succ_split {N : ℕ} (σ : Perm (Fin N)) (i : Fin N) :
    freeTopCount σ i.succ =
      (Finset.univ.filter fun j : Fin N ↦ j < i ∧ i < σ j).card + if i < σ i then 1 else 0 := by
  rw [freeTopCount_succ, card_filter_split _ (fun j ↦ j < i ∧ i < σ j) (fun j ↦ j = i ∧ i < σ j)
    (fun j ↦ ⟨fun ⟨hle, hgt⟩ ↦ (lt_or_eq_of_le hle).elim (fun h ↦ Or.inl ⟨h, hgt⟩)
      fun h ↦ Or.inr ⟨h, hgt⟩, fun h ↦ h.elim (fun ⟨hlt, hgt⟩ ↦ ⟨le_of_lt hlt, hgt⟩)
      fun ⟨heq, hgt⟩ ↦ ⟨heq ▸ le_rfl, hgt⟩⟩)
    (fun _ ⟨h1, h2⟩ ↦ ne_of_lt h1.1 h2.1), card_singleton_filter]

private theorem freeTopCount_castSucc_split {N : ℕ} (σ : Perm (Fin N)) (i : Fin N) :
    freeTopCount σ i.castSucc = (Finset.univ.filter fun j : Fin N ↦ j < i ∧ i < σ j).card +
      if σ.symm i < i then 1 else 0 := by
  rw [freeTopCount_def, show (Finset.univ.filter fun j : Fin N ↦ j.castSucc < i.castSucc ∧
      i.castSucc ≤ (σ j).castSucc) = Finset.univ.filter fun j : Fin N ↦ j < i ∧ i ≤ σ j by
        ext j; simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_le_castSucc_iff],
    card_filter_split _ (fun j ↦ j < i ∧ i < σ j) (fun j ↦ j = σ.symm i ∧ j < i)
      (fun j ↦ ⟨fun ⟨hlt, hle⟩ ↦ (lt_or_eq_of_le hle).elim (fun h ↦ Or.inl ⟨hlt, h⟩)
        fun h ↦ Or.inr ⟨σ.eq_symm_apply.mpr h.symm, hlt⟩, fun h ↦ h.elim
          (fun ⟨hlt, hgt⟩ ↦ ⟨hlt, le_of_lt hgt⟩) fun ⟨heq, hlt⟩ ↦ ⟨hlt, by simp [heq]⟩⟩)
      (fun _ ⟨h1, h2⟩ ↦ ne_of_gt h1.2 (by simp [h2.1])), card_singleton_filter]

theorem freeTopCount_succ_sub_castSucc {N : ℕ} (σ : Perm (Fin N)) (i : Fin N) :
    (freeTopCount σ i.succ : ℤ) - (freeTopCount σ i.castSucc : ℤ) =
      if IsCycleValley σ i then 1 else if IsCyclePeak σ i then -1 else 0 := by
  simp only [freeTopCount_succ_split, freeTopCount_castSucc_split, isCycleValley_iff,
    isCyclePeak_iff]
  by_cases h1 : i < σ i <;> by_cases h2 : σ.symm i < i
  · simp only [h1, h2, not_lt_of_gt h2, not_lt_of_gt h1, and_false, false_and, ↓reduceIte]; omega
  · have hs_gt : i < σ.symm i := lt_of_le_of_ne (not_lt.mp h2) fun heq ↦
      ne_of_lt h1 (by simpa using congrArg σ heq.symm)
    simp only [h1, h2, hs_gt, and_self, ↓reduceIte]; omega
  · have hi_lt : σ i < i := lt_of_le_of_ne (not_lt.mp h1) fun heq ↦
      ne_of_lt h2 (σ.symm_apply_eq.mpr heq.symm)
    simp only [h1, h2, hi_lt, not_lt_of_gt h2, and_self, ↓reduceIte]; omega
  · simp only [h1, h2, and_false, false_and, ↓reduceIte]; omega

private def motzkinOfStepHeight : ∀ {L j l : ℕ} (s : Fin L → MotzkinStep) (h : Fin (L + 1) → ℕ),
    h 0 = j → h (Fin.last L) = l →
    (∀ i : Fin L, (s i).nextHeight? (h i.castSucc) = some (h i.succ)) → MotzkinPath L j l
  | 0, j, _, _, h, h0, hlast, _ => (h0.symm.trans hlast) ▸ .nil j
  | _ + 1, _, _, s, h, h0, hlast, hnext =>
      .cons (s 0) (h0 ▸ hnext 0) (motzkinOfStepHeight (Fin.tail s) (fun k ↦ h k.succ) rfl
        (by simpa using hlast) fun i ↦ by
          change (s i.succ).nextHeight? (h i.castSucc.succ) = some (h i.succ.succ)
          rw [← Fin.castSucc_succ]; exact hnext i.succ)

private theorem motzkinOfStepHeight_height {L j l : ℕ} (s : Fin L → MotzkinStep)
    (h : Fin (L + 1) → ℕ) (h0 : h 0 = j) (hlast : h (Fin.last L) = l)
    (hnext : ∀ i : Fin L, (s i).nextHeight? (h i.castSucc) = some (h i.succ)) (k : Fin (L + 1)) :
    (motzkinOfStepHeight s h h0 hlast hnext).height k = h k := by
  induction L generalizing j with
  | zero =>
    have hk : k = 0 := Fin.ext (by omega); have hjl : j = l := h0.symm.trans hlast
    subst hk hjl; simp [motzkinOfStepHeight, h0]
  | succ L ih =>
    exact Fin.cases (by simp [motzkinOfStepHeight, h0])
      (fun m ↦ ih (Fin.tail s) (fun r ↦ h r.succ) rfl (by simpa using hlast) _ m) k

/-- Foata--Zeilberger Motzkin path of length `N` whose height sequence is `freeTopCount σ`. -/
def permFreeMotzkinPath {N : ℕ} (σ : Perm (Fin N)) : MotzkinPath N 0 0 :=
  motzkinOfStepHeight
    (fun i ↦ if IsCycleValley σ i then .up else if IsCyclePeak σ i then .down else .level)
    (freeTopCount σ) (freeTopCount_zero σ) (freeTopCount_last σ) fun i ↦ by
      have hdiff := freeTopCount_succ_sub_castSucc σ i; split_ifs at hdiff ⊢
      · rw [MotzkinStep.nextHeight?_up]; congr 1; omega
      · rw [MotzkinStep.nextHeight?_down, ite_eq_right_iff.mpr fun h0 ↦ by omega]; congr 1; omega
      · rw [MotzkinStep.nextHeight?_level]; congr 1; omega
@[simp] theorem permFreeMotzkinPath_height {N : ℕ} (σ : Perm (Fin N)) (k : Fin (N + 1)) :
    (permFreeMotzkinPath σ).height k = freeTopCount σ k := motzkinOfStepHeight_height _ _ _ _ _ k

/-- Height formula on `Fin (2 * n + 1)`: `h_k = 2 f_k` for even `k` and `2 f_k - 1` for odd `k`. -/
theorem dpermHeight_eq_freeTopCount {n : ℕ} (σ : DPerm n) (k : Fin (2 * n + 1)) :
    almostDyckHeight (dpermStep σ) k =
      if Even k.val then 2 * (freeTopCount σ.1 k : ℤ) else 2 * (freeTopCount σ.1 k : ℤ) - 1 := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [almostDyckHeight_castSucc_succ, ih]
    have hdiff := freeTopCount_succ_sub_castSucc σ.1 i
    simp only [isCycleValley_dperm_iff σ i, isCyclePeak_dperm_iff σ i,
      ← not_isEvenPos_iff_isOddPos] at hdiff
    have hp0 : Even i.val ↔ ¬ IsEvenPos i := by rw [← isOddPos_iff, not_isEvenPos_iff_isOddPos]
    have hp1 : Even i.succ.val ↔ IsEvenPos i := by rw [Fin.val_succ, Nat.even_add_one, hp0, not_not]
    simp only [Fin.val_castSucc, hp0, hp1, dpermStep_def, decide_eq_true_eq]
    by_cases hi : IsEvenPos i <;> by_cases hs : IsEvenPos (σ.1.symm i) <;>
      simp only [hi, hs, not_true_eq_false, not_false_eq_true, and_self, and_false, false_and,
        ↓reduceIte] at hdiff ⊢ <;> omega

theorem dpermHeight_succ_eq {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    almostDyckHeight (dpermStep σ) i.succ = if IsOddPos i then 2 * (freeTopCount σ.1 i.succ : ℤ) - 1
      else 2 * (freeTopCount σ.1 i.succ : ℤ) := by
  rw [dpermHeight_eq_freeTopCount]
  have hpar : Even i.succ.val ↔ ¬ IsOddPos i := by rw [Fin.val_succ, Nat.even_add_one, isOddPos_iff]
  simp only [hpar, ite_not]
theorem freeTopCount_eq_ceilHalf_dpermHeight {n : ℕ} (σ : DPerm n) (k : Fin (2 * n + 1)) :
    (freeTopCount σ.1 k : ℤ) = ceilHalf (almostDyckHeight (dpermStep σ) k) := by
  rw [dpermHeight_eq_freeTopCount, ceilHalf_def]; split_ifs <;> omega
theorem freeTopCount_eq_toNat_dpermHeight {n : ℕ} (σ : DPerm n) (k : Fin (2 * n + 1)) :
    freeTopCount σ.1 k = ((almostDyckHeight (dpermStep σ) k + 1) / 2).toNat := by
  have h := freeTopCount_eq_ceilHalf_dpermHeight σ k; rw [ceilHalf_def] at h; omega

theorem isAlmostDyck_dpermStep {n : ℕ} (σ : DPerm n) : IsAlmostDyck (dpermStep σ) := by
  rw [isAlmostDyck_def]
  refine ⟨fun k ↦ by rw [dpermHeight_eq_freeTopCount]; split_ifs <;> omega, ?_⟩
  rw [dpermHeight_eq_freeTopCount, freeTopCount_last]
  have hev : Even (Fin.last (2 * n)).val := ⟨n, by simp; ring⟩
  simp only [hev, ↓reduceIte, Nat.cast_zero, mul_zero]
/-- Canonical almost-Dyck path `ω ∈ AlmostDyckPath n` associated to `σ : DPerm n`. -/
@[expose] def dpermAlmostDyck {n : ℕ} (σ : DPerm n) : AlmostDyckPath n :=
  ⟨dpermStep σ, isAlmostDyck_dpermStep σ⟩

private theorem lt_apply_of_forall_le_apply {N : ℕ} (σ : Perm (Fin N)) (x : Fin N)
    (h : ∀ j ≤ x, σ j ≤ x) {j : Fin N} (hj : x < j) : x < σ j := by
  by_contra hnot; push Not at hnot
  let s : Finset (Fin N) := Finset.univ.filter (· ≤ x)
  have heq : s.map ⟨σ, σ.injective⟩ = s := Finset.eq_of_subset_of_card_le (fun y hy ↦ by
    simp only [s, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at hy ⊢; rcases hy with ⟨z, hz, rfl⟩; exact h z hz) (by simp)
  have hmem : σ j ∈ s.map ⟨σ, σ.injective⟩ := by rw [heq]; simp [s, hnot]
  simp only [s, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk] at hmem
  rcases hmem with ⟨z, hz, hzj⟩; exact not_le_of_gt hj (σ.injective hzj ▸ hz)

theorem dpermHeight_eq_neg_one_iff {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    almostDyckHeight (dpermStep σ) i.succ = -1 ↔ IsOddPos i ∧ IsRecordAntirecord σ.1 i := by
  rw [dpermHeight_succ_eq]; constructor
  · intro hh; have ho : IsOddPos i := by split_ifs at hh with h <;> [exact h; omega]
    simp only [ho, ↓reduceIte] at hh; have hf0 : freeTopCount σ.1 i.succ = 0 := by omega
    simp only [freeTopCount_succ, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
      Finset.mem_univ, forall_true_left, not_and, not_lt] at hf0
    obtain ⟨k, hk⟩ := (isOddPos_iff i).mp ho; have hkn : k < n := by omega
    have hi_eq : i = oddIdx ⟨k, hkn⟩ := Fin.ext (by simp [hk]; ring); rw [hi_eq] at hf0 ⊢
    refine ⟨isOddPos_oddIdx ⟨k, hkn⟩,
      ((dperm_recantirec_tfae σ ⟨k, hkn⟩).out 3 1 rfl rfl).mp ⟨hf0, fun j hj ↦ ?_⟩⟩
    have hσgt := lt_apply_of_forall_le_apply σ.1 (oddIdx ⟨k, hkn⟩) hf0 (j := j)
      (by simp only [Fin.le_def, Fin.lt_def, val_evenIdx, val_oddIdx] at hj ⊢; omega)
    simp only [Fin.le_def, Fin.lt_def, val_evenIdx, val_oddIdx] at hσgt ⊢; omega
  · rintro ⟨ho, hrar⟩; simp only [ho, ↓reduceIte]; rw [isRecordAntirecord_iff_mapsTo] at hrar
    have hf0 : freeTopCount σ.1 i.succ = 0 := by
      rw [freeTopCount_succ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro j _ ⟨hj, hgt⟩; exact (lt_or_eq_of_le hj).elim (fun hlt ↦ lt_asymm (hrar.1 j hlt) hgt)
        fun heq ↦ ne_of_gt hgt (heq ▸ hrar.2.1)
    omega

theorem dpermHeight_excursion_iff {n : ℕ} (σ : DPerm n) (k : Fin n) :
    (almostDyckHeight (dpermStep σ) (oddIdx k).castSucc = 0 ∧
      almostDyckHeight (dpermStep σ) (oddIdx k).succ = -1 ∧
      almostDyckHeight (dpermStep σ) (evenIdx k).succ = 0) ↔
      IsRecordAntirecord σ.1 (oddIdx k) := by
  refine ⟨fun ⟨_, hm1, _⟩ ↦ ((dpermHeight_eq_neg_one_iff σ (oddIdx k)).mp hm1).2, fun hrar ↦ ?_⟩
  have hm1 := (dpermHeight_eq_neg_one_iff σ (oddIdx k)).mpr ⟨isOddPos_oddIdx k, hrar⟩
  obtain ⟨_, hfo, hfe, _⟩ := ((dperm_recantirec_tfae σ k).out 1 4 rfl rfl).mp hrar
  have hs1 := almostDyckHeight_castSucc_succ (dpermStep σ) (oddIdx k)
  have hs2 := almostDyckHeight_castSucc_succ (dpermStep σ) (evenIdx k)
  have hst1 : dpermStep σ (oddIdx k) = false := by
    rw [dpermStep_eq_false_iff, σ.1.symm_apply_eq.mpr hfo.symm]; exact isOddPos_oddIdx k
  have hst2 : dpermStep σ (evenIdx k) = true := by
    rw [dpermStep_eq_true_iff, σ.1.symm_apply_eq.mpr hfe.symm]; exact isEvenPos_evenIdx k
  have hce : (evenIdx k).castSucc = (oddIdx k).succ := Fin.ext (by simp)
  rw [hm1, hst1] at hs1; rw [hce, hm1, hst2] at hs2
  simp only [Bool.false_eq_true, ↓reduceIte] at hs1 hs2; exact ⟨by omega, hm1, by omega⟩

/-! ### Section 6.2 Step 2: Label sets, first labels `ξ_i`, and Lemmas 6.2--6.6 -/

/-- Rise label set `𝒜_h = {0, ..., ⌈h / 2⌉}` (`Fin ((h + 1) / 2 + 1)`) for `h ≥ 0`. -/
@[expose] def FirstRiseLabel (h : ℕ) : Type := Fin ((h + 1) / 2 + 1)
/-- Fall label set `ℬ_h = {0, ..., ⌈(h - 1) / 2⌉}` for `h ≥ 1`, with `FirstFallLabel 0 = Fin 0`. -/
@[expose] def FirstFallLabel : ℕ → Type | 0 => Fin 0 | m + 1 => Fin ((m + 1) / 2 + 1)
instance instFintypeFirstRiseLabel (h : ℕ) : Fintype (FirstRiseLabel h) :=
  inferInstanceAs (Fintype (Fin ((h + 1) / 2 + 1)))
instance instFintypeFirstFallLabel : ∀ h, Fintype (FirstFallLabel h)
  | 0 => inferInstanceAs (Fintype (Fin 0))
  | m + 1 => inferInstanceAs (Fintype (Fin ((m + 1) / 2 + 1)))
@[simp] theorem card_firstRiseLabel (h : ℕ) : Fintype.card (FirstRiseLabel h) = (h + 1) / 2 + 1 :=
  Fintype.card_fin _
@[simp] theorem card_firstFallLabel_succ (m : ℕ) :
    Fintype.card (FirstFallLabel (m + 1)) = (m + 1) / 2 + 1 := Fintype.card_fin _

/-- Shifted-height constructor for `(FirstRiseLabel, FirstFallLabel)` step labels. -/
@[expose] def mkShiftedFirstStepLabel (ξ : ℕ) : ∀ (b : Bool) (m : ℕ),
    (if b then ξ < m / 2 + 1 else ξ < (m - 1) / 2 + 1) →
    ShiftedDyckStepLabel FirstRiseLabel FirstFallLabel m (if b then .up else .down)
  | true, 0, _ => PUnit.unit | true, k + 1, hξ => (⟨ξ, hξ⟩ : FirstRiseLabel k)
  | false, 0, _ => PUnit.unit | false, 1, _ => PUnit.unit
  | false, k + 2, hξ => (⟨ξ, hξ⟩ : FirstFallLabel (k + 1))
/-- Shifted-height numerical value of a `(FirstRiseLabel, FirstFallLabel)` step label. -/
@[expose] def shiftedFirstStepLabelVal : ∀ (b : Bool) (m : ℕ),
    ShiftedDyckStepLabel FirstRiseLabel FirstFallLabel m (if b then .up else .down) → ℕ
  | true, 0, _ => 0 | true, _ + 1, x => x.val
  | false, 0, _ => 0 | false, 1, _ => 0 | false, _ + 2, x => x.val

private theorem shiftedVal_mkShifted (ξ : ℕ) : ∀ (b : Bool) (m : ℕ)
    (hbnd : if b then ξ < m / 2 + 1 else ξ < (m - 1) / 2 + 1) (_hne : b = false → m ≠ 0),
    shiftedFirstStepLabelVal b m (mkShiftedFirstStepLabel ξ b m hbnd) = ξ
  | true, 0, hbnd, _ => by change 0 = ξ; simp only [↓reduceIte] at hbnd; omega
  | true, _ + 1, _, _ => rfl | false, 0, _, hne => absurd rfl (hne rfl)
  | false, 1, hbnd, _ => by change 0 = ξ; simp only [Bool.false_eq_true, ↓reduceIte] at hbnd; omega
  | false, _ + 2, _, _ => rfl
private theorem shiftedVal_lt : ∀ (b : Bool) (m : ℕ)
    (x : ShiftedDyckStepLabel FirstRiseLabel FirstFallLabel m (if b then .up else .down)),
    if b then shiftedFirstStepLabelVal b m x < m / 2 + 1
    else shiftedFirstStepLabelVal b m x < (m - 1) / 2 + 1
  | true, 0, _ => by simp [shiftedFirstStepLabelVal] | true, _ + 1, x => x.isLt
  | false, 0, _ => by simp [shiftedFirstStepLabelVal]
  | false, 1, _ => by simp [shiftedFirstStepLabelVal] | false, _ + 2, x => x.isLt
private theorem mkShifted_shiftedVal : ∀ (b : Bool) (m : ℕ)
    (x : ShiftedDyckStepLabel FirstRiseLabel FirstFallLabel m (if b then .up else .down))
    (hbnd : if b then shiftedFirstStepLabelVal b m x < m / 2 + 1
      else shiftedFirstStepLabelVal b m x < (m - 1) / 2 + 1),
    mkShiftedFirstStepLabel (shiftedFirstStepLabelVal b m x) b m hbnd = x
  | true, 0, x, _ => by cases x; rfl | true, _ + 1, _, _ => Fin.ext rfl
  | false, 0, x, _ => by cases x; rfl | false, 1, x, _ => by cases x; rfl
  | false, _ + 2, _, _ => Fin.ext rfl

/-- Constructor packaging `ξ : ℕ` with its height bound into `AlmostDyckStepLabel`. -/
@[expose] def mkFirstStepLabel (h : ℤ) (b : Bool) (ξ : ℕ) (hh : -1 ≤ h)
    (hξ : (ξ : ℤ) ≤ if b then ceilHalf h else ceilHalf (h - 1)) :
    AlmostDyckStepLabel FirstRiseLabel FirstFallLabel h b :=
  mkShiftedFirstStepLabel ξ b (h + 1).toNat (by
    rw [ceilHalf_def, ceilHalf_def] at hξ
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hξ ⊢ <;> omega)
/-- Numerical value `ξ : ℕ` of a step label in `AlmostDyckStepLabel` (`0` on excursion steps). -/
@[expose] def firstStepLabelVal {h : ℤ} {b : Bool}
    (x : AlmostDyckStepLabel FirstRiseLabel FirstFallLabel h b) : ℕ :=
  shiftedFirstStepLabelVal b (h + 1).toNat x
@[simp] theorem firstStepLabelVal_mkFirstStepLabel (h : ℤ) (b : Bool) (ξ : ℕ) (hh : -1 ≤ h)
    (hξ : (ξ : ℤ) ≤ if b then ceilHalf h else ceilHalf (h - 1)) :
    firstStepLabelVal (mkFirstStepLabel h b ξ hh hξ) = ξ :=
  shiftedVal_mkShifted ξ b (h + 1).toNat _ fun hbf hm ↦ by
    have := Int.toNat_eq_zero.mp hm
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, ceilHalf_def] at hξ; omega
theorem firstStepLabelVal_le {h : ℤ} {b : Bool} (hh : -1 ≤ h) (hfall : b = false → 0 ≤ h)
    (x : AlmostDyckStepLabel FirstRiseLabel FirstFallLabel h b) :
    (firstStepLabelVal x : ℤ) ≤ if b then ceilHalf h else ceilHalf (h - 1) := by
  have hlt := shiftedVal_lt b (h + 1).toNat x; simp only [firstStepLabelVal, ceilHalf_def]
  cases b <;> [have := hfall rfl; skip] <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt ⊢ <;> omega
@[simp] theorem mkFirstStepLabel_firstStepLabelVal {h : ℤ} {b : Bool} (hh : -1 ≤ h)
    (hfall : b = false → 0 ≤ h) (x : AlmostDyckStepLabel FirstRiseLabel FirstFallLabel h b) :
    mkFirstStepLabel h b (firstStepLabelVal x) hh (firstStepLabelVal_le hh hfall x) = x :=
  mkShifted_shiftedVal b (h + 1).toNat x _

/-- Step label `ξ_i` associated to `σ : DPerm n` and `i : Fin (2 * n)`. -/
def firstLabel {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) : ℕ :=
  if IsEvenPos i then (Finset.univ.filter fun j : Fin (2 * n) ↦ σ.1 j < σ.1 i ∧ i < j).card
  else (Finset.univ.filter fun j : Fin (2 * n) ↦ j < i ∧ σ.1 i < σ.1 j).card
theorem firstLabel_def {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    firstLabel σ i =
      if IsEvenPos i then (Finset.univ.filter fun j : Fin (2 * n) ↦ σ.1 j < σ.1 i ∧ i < j).card
      else (Finset.univ.filter fun j : Fin (2 * n) ↦ j < i ∧ σ.1 i < σ.1 j).card := by rfl
private theorem firstLabel_even {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)} (he : IsEvenPos i) :
    firstLabel σ i = (Finset.univ.filter fun j : Fin (2 * n) ↦ σ.1 j < σ.1 i ∧ i < j).card := by
  rw [firstLabel_def]; simp only [he, ↓reduceIte]
private theorem firstLabel_odd {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)} (ho : IsOddPos i) :
    firstLabel σ i = (Finset.univ.filter fun j : Fin (2 * n) ↦ j < i ∧ σ.1 i < σ.1 j).card := by
  rw [firstLabel_def]; simp only [(not_isEvenPos_iff_isOddPos i).mpr ho, ↓reduceIte]

theorem firstLabel_eq_def2_xi {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    firstLabel σ i = if IsEvenPos i then
        (Finset.univ.filter fun j : Fin (2 * n) ↦ σ.1 j < σ.1 i ∧ σ.1 i ≤ i ∧ i < j).card
      else (Finset.univ.filter fun j : Fin (2 * n) ↦ j < i ∧ i ≤ σ.1 i ∧ σ.1 i < σ.1 j).card := by
  rw [firstLabel_def]; split_ifs with he
  · exact congrArg Finset.card (Finset.ext fun j ↦ by simp [((isDPerm_def σ.1).mp σ.2 i).2 he])
  · exact congrArg Finset.card (Finset.ext fun j ↦ by
      simp [((isDPerm_def σ.1).mp σ.2 i).1 ((not_isEvenPos_iff_isOddPos i).mp he)])

theorem firstLabel_evenIdx {n : ℕ} (σ : DPerm n) (k : Fin n) :
    firstLabel σ (evenIdx k) =
      (Finset.univ.filter fun l : Fin n ↦ k < l ∧ σ.1 (evenIdx l) < σ.1 (evenIdx k)).card := by
  rw [firstLabel_even σ (isEvenPos_evenIdx k)]; symm
  refine Finset.card_bij (fun l _ ↦ evenIdx l) (fun l hl ↦ ?_) (fun l₁ _ l₂ _ h ↦ ?_) fun j hj ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, val_evenIdx] at hl ⊢
    exact ⟨hl.2, by omega⟩
  · have hv := congrArg Fin.val h; simp only [val_evenIdx] at hv; exact Fin.ext (by omega)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hj_lt := lt_trans
      (lt_of_lt_of_le hj.1 (((isDPerm_def σ.1).mp σ.2 (evenIdx k)).2 (isEvenPos_evenIdx k))) hj.2
    obtain ⟨m, hm⟩ := (isEvenPos_iff j).mp (isEvenPos_of_apply_lt σ.2 hj_lt)
    have hmn : m < n := by omega
    have hjeq : j = evenIdx ⟨m, hmn⟩ := Fin.ext (by simp [hm]); subst hjeq
    refine ⟨⟨m, hmn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hj.1⟩, rfl⟩
    simp only [Fin.lt_def, val_evenIdx] at hj ⊢; omega

theorem firstLabel_oddIdx {n : ℕ} (σ : DPerm n) (k : Fin n) :
    firstLabel σ (oddIdx k) =
      (Finset.univ.filter fun l : Fin n ↦ l < k ∧ σ.1 (oddIdx k) < σ.1 (oddIdx l)).card := by
  rw [firstLabel_odd σ (isOddPos_oddIdx k)]; symm
  refine Finset.card_bij (fun l _ ↦ oddIdx l) (fun l hl ↦ ?_) (fun l₁ _ l₂ _ h ↦ ?_) fun j hj ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, val_oddIdx] at hl ⊢
    exact ⟨by omega, hl.2⟩
  · have hv := congrArg Fin.val h; simp only [val_oddIdx] at hv; exact Fin.ext (by omega)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hj_lt := lt_trans hj.1
      (lt_of_le_of_lt (((isDPerm_def σ.1).mp σ.2 (oddIdx k)).1 (isOddPos_oddIdx k)) hj.2)
    obtain ⟨m, hm⟩ := (isOddPos_iff j).mp (isOddPos_of_lt_apply σ.2 hj_lt)
    have hmn : m < n := by omega
    have hjeq : j = oddIdx ⟨m, hmn⟩ := Fin.ext (by simp [hm]; ring); subst hjeq
    refine ⟨⟨m, hmn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hj.2⟩, rfl⟩
    simp only [Fin.lt_def, val_oddIdx] at hj ⊢; omega

/-- Nesting interpretation of `firstLabel`: `psnestAt` on fixed points, `lnestAt` on even non-fixed
points, and `unestAt` on odd non-fixed points. -/
theorem firstLabel_eq_nesting {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    firstLabel σ i = if σ.1 i = i then psnestAt σ.1 i
      else if IsEvenPos i then lnestAt σ.1 i else unestAt σ.1 i := by
  by_cases hfix : σ.1 i = i
  · simp only [hfix, ↓reduceIte]; rcases isOddPos_or_isEvenPos i with ho | he
    · rw [firstLabel_odd σ ho, psnestAt_def, hfix]
    · rw [firstLabel_even σ he, psnestAt_eq_card_gt_of_fixedPt σ.1 hfix, hfix]
      exact congrArg Finset.card (Finset.ext fun j ↦ by simp [and_comm])
  · simp only [hfix, ↓reduceIte]; split_ifs with he
    · rw [firstLabel_even σ he, lnestAt_def]
      have hlt := lt_of_le_of_ne (((isDPerm_def σ.1).mp σ.2 i).2 he) hfix
      exact congrArg Finset.card (Finset.ext fun j ↦ by simp [hlt, and_comm])
    · have ho := (not_isEvenPos_iff_isOddPos i).mp he; rw [firstLabel_odd σ ho, unestAt_def]
      have hlt := lt_of_le_of_ne (((isDPerm_def σ.1).mp σ.2 i).1 ho) (Ne.symm hfix)
      exact congrArg Finset.card (Finset.ext fun j ↦ by simp [hlt])

theorem firstLabel_eq_freeTopCount_of_fixedPt {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (hfix : σ.1 i = i) : firstLabel σ i = freeTopCount σ.1 i.succ := by
  rw [firstLabel_eq_nesting, freeTopCount_succ_split]; simp [hfix, psnestAt_def]

private theorem card_lt_gt_apply_odd {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)} (ho : IsOddPos i) :
    (Finset.univ.filter fun j : Fin (2 * n) ↦ j < i ∧ i < σ.1 j).card =
      ucrossAt σ.1 i + firstLabel σ i := by
  rw [ucrossAt_def, firstLabel_odd σ ho]
  exact card_split_upper (· < i) σ.1 (((isDPerm_def σ.1).mp σ.2 i).1 ho)
    fun _ hj h ↦ ne_of_lt hj (σ.1.injective h)

private theorem card_lt_gt_symm_even {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)} (he : IsEvenPos i) :
    (Finset.univ.filter fun k : Fin (2 * n) ↦ k < i ∧ i < σ.1.symm k).card =
      lcrossAt σ.1 i + firstLabel σ i := by
  rw [← card_filter_perm σ.1, lcrossAt_def, firstLabel_even σ he]
  refine (congrArg Finset.card (Finset.ext fun j ↦ by simp [and_comm])).trans
    ((card_split_lower (i < ·) σ.1 (((isDPerm_def σ.1).mp σ.2 i).2 he)
      fun _ hj h ↦ ne_of_gt hj (σ.1.injective h)).trans ?_)
  exact congrArg (_ + ·) (congrArg Finset.card (Finset.ext fun j ↦ by simp [and_comm]))

theorem firstLabel_crossing_rise_odd {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (hrise : dpermStep σ i = true) (ho : IsOddPos i) :
    ceilHalf (almostDyckHeight (dpermStep σ) i.succ - 1) - (firstLabel σ i : ℤ) =
      (ucrossAt σ.1 i : ℤ) := by
  have hv := (isCycleValley_dperm_iff σ i).mpr ⟨(dpermStep_eq_true_iff σ i).mp hrise, ho⟩
  have hh := dpermHeight_succ_eq σ i; have hf := freeTopCount_succ_split σ.1 i
  simp only [ho, (isCycleValley_iff σ.1 i).mp hv, ↓reduceIte] at hh hf
  rw [hh, ceilHalf_def, hf, card_lt_gt_apply_odd σ ho]; omega

theorem firstLabel_crossing_rise_even {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (hrise : dpermStep σ i = true) (he : IsEvenPos i) :
    ceilHalf (almostDyckHeight (dpermStep σ) i.succ - 1) - (firstLabel σ i : ℤ) =
      (lcrossAt σ.1 i : ℤ) + (if σ.1 i ≠ i then 1 else 0) ∧
    ceilHalf (almostDyckHeight (dpermStep σ) i.succ - 1) - (firstLabel σ i : ℤ) =
      (lcrossAt σ.1 i : ℤ) + (if IsCycleDoubleFall σ.1 i then 1 else 0) := by
  have hs_even := (dpermStep_eq_true_iff σ i).mp hrise
  have hh := dpermHeight_succ_eq σ i; have hf := freeTopCount_succ_split σ.1.symm i
  rw [freeTopCount_symm] at hf
  simp only [(not_isOddPos_iff_isEvenPos i).mpr he, ↓reduceIte, lt_symm_iff_ne σ hs_even] at hh hf
  have h1 : ceilHalf (almostDyckHeight (dpermStep σ) i.succ - 1) - (firstLabel σ i : ℤ) =
      (lcrossAt σ.1 i : ℤ) + if σ.1 i ≠ i then 1 else 0 := by
    rw [hh, ceilHalf_def, hf, card_lt_gt_symm_even σ he]; split_ifs <;> omega
  have hcdf : IsCycleDoubleFall σ.1 i ↔ σ.1 i ≠ i := by
    rw [(dperm_parities_of_cycle_type σ.2 i).2.2.2]; exact ⟨And.left, fun h ↦ ⟨h, hs_even, he⟩⟩
  exact ⟨h1, by simp only [hcdf, h1]⟩

theorem firstLabel_crossing_fall_odd {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (hfall : dpermStep σ i = false) (ho : IsOddPos i) :
    ceilHalf (almostDyckHeight (dpermStep σ) i.succ) - (firstLabel σ i : ℤ) =
      (ucrossAt σ.1 i : ℤ) + (if σ.1 i ≠ i then 1 else 0) ∧
    ceilHalf (almostDyckHeight (dpermStep σ) i.succ) - (firstLabel σ i : ℤ) =
      (ucrossAt σ.1 i : ℤ) + (if IsCycleDoubleRise σ.1 i then 1 else 0) := by
  have hs_odd := (dpermStep_eq_false_iff σ i).mp hfall
  have hlt_iff : i < σ.1 i ↔ σ.1 i ≠ i := ⟨fun h ↦ (ne_of_lt h).symm,
    fun hne ↦ lt_of_le_of_ne (((isDPerm_def σ.1).mp σ.2 i).1 ho) hne.symm⟩
  have hh := freeTopCount_eq_ceilHalf_dpermHeight σ i.succ
  have hf := freeTopCount_succ_split σ.1 i; simp only [hlt_iff] at hf
  have h1 : ceilHalf (almostDyckHeight (dpermStep σ) i.succ) - (firstLabel σ i : ℤ) =
      (ucrossAt σ.1 i : ℤ) + if σ.1 i ≠ i then 1 else 0 := by
    rw [← hh, hf, card_lt_gt_apply_odd σ ho]; split_ifs <;> omega
  have hcdr : IsCycleDoubleRise σ.1 i ↔ σ.1 i ≠ i := by
    rw [(dperm_parities_of_cycle_type σ.2 i).2.2.1]; exact ⟨And.left, fun h ↦ ⟨h, hs_odd, ho⟩⟩
  exact ⟨h1, by simp only [hcdr, h1]⟩

theorem firstLabel_crossing_fall_even {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (hfall : dpermStep σ i = false) (he : IsEvenPos i) :
    ceilHalf (almostDyckHeight (dpermStep σ) i.succ) - (firstLabel σ i : ℤ) =
      (lcrossAt σ.1 i : ℤ) := by
  have hs_odd := (dpermStep_eq_false_iff σ i).mp hfall
  have hle : σ.1.symm i ≤ i := by simpa using ((isDPerm_def σ.1).mp σ.2 (σ.1.symm i)).1 hs_odd
  have hh := freeTopCount_eq_ceilHalf_dpermHeight σ i.succ
  have hf := freeTopCount_succ_split σ.1.symm i; rw [freeTopCount_symm] at hf
  simp only [not_lt_of_ge hle, ↓reduceIte, add_zero] at hf
  rw [← hh, hf, card_lt_gt_symm_even σ he]; omega

private theorem step_ceil_eq {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    (dpermStep σ i = true → ceilHalf (almostDyckHeight (dpermStep σ) i.succ - 1) =
      ceilHalf (almostDyckHeight (dpermStep σ) i.castSucc)) ∧
    (dpermStep σ i = false → ceilHalf (almostDyckHeight (dpermStep σ) i.succ) =
      ceilHalf (almostDyckHeight (dpermStep σ) i.castSucc - 1)) := by
  have hs := almostDyckHeight_castSucc_succ (dpermStep σ) i
  refine ⟨fun hr ↦ ?_, fun hf ↦ ?_⟩
  · rw [hr] at hs; simp only [↓reduceIte] at hs; exact congrArg ceilHalf (by omega)
  · rw [hf] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
    exact congrArg ceilHalf (by omega)

private theorem zero_of_excursion {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)} {ξ : ℕ}
    (hr : dpermStep σ i = true → (ξ : ℤ) ≤ ceilHalf (almostDyckHeight (dpermStep σ) i.castSucc))
    (hf : dpermStep σ i = false →
      (ξ : ℤ) ≤ ceilHalf (almostDyckHeight (dpermStep σ) i.castSucc - 1))
    (hex : (dpermStep σ i = false ∧ almostDyckHeight (dpermStep σ) i.castSucc = 0) ∨
      (dpermStep σ i = true ∧ almostDyckHeight (dpermStep σ) i.castSucc = -1)) : ξ = 0 := by
  rcases hex with ⟨h1, h0⟩ | ⟨h1, hm1⟩
  · have hle := hf h1; rw [h0, ceilHalf_def] at hle; omega
  · have hle := hr h1; rw [hm1, ceilHalf_def] at hle; omega

theorem firstLabel_le_rise {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)} (hrise : dpermStep σ i = true) :
    (firstLabel σ i : ℤ) ≤ ceilHalf (almostDyckHeight (dpermStep σ) i.succ - 1) ∧
      ceilHalf (almostDyckHeight (dpermStep σ) i.succ - 1) =
        ceilHalf (almostDyckHeight (dpermStep σ) i.castSucc) := by
  refine ⟨?_, (step_ceil_eq σ i).1 hrise⟩; rcases isOddPos_or_isEvenPos i with ho | he
  · have h := firstLabel_crossing_rise_odd σ hrise ho; omega
  · have h := (firstLabel_crossing_rise_even σ hrise he).1; split_ifs at h <;> omega

theorem firstLabel_le_fall {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)} (hfall : dpermStep σ i = false) :
    (firstLabel σ i : ℤ) ≤ ceilHalf (almostDyckHeight (dpermStep σ) i.succ) ∧
      ceilHalf (almostDyckHeight (dpermStep σ) i.succ) =
        ceilHalf (almostDyckHeight (dpermStep σ) i.castSucc - 1) := by
  refine ⟨?_, (step_ceil_eq σ i).2 hfall⟩; rcases isOddPos_or_isEvenPos i with ho | he
  · have h := (firstLabel_crossing_fall_odd σ hfall ho).1; split_ifs at h <;> omega
  · have h := firstLabel_crossing_fall_even σ hfall he; omega

theorem firstLabel_eq_zero_of_excursion {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (hex : (dpermStep σ i = false ∧ almostDyckHeight (dpermStep σ) i.castSucc = 0) ∨
      (dpermStep σ i = true ∧ almostDyckHeight (dpermStep σ) i.castSucc = -1)) :
    firstLabel σ i = 0 :=
  zero_of_excursion σ (fun h ↦ (firstLabel_le_rise σ h).2 ▸ (firstLabel_le_rise σ h).1)
    (fun h ↦ (firstLabel_le_fall σ h).2 ▸ (firstLabel_le_fall σ h).1) hex

/-- Typed step label at step `i` of `dpermAlmostDyck σ` induced by `firstLabel σ i`. -/
@[expose] def dpermFirstStepLabel {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    AlmostDyckStepLabel FirstRiseLabel FirstFallLabel
      (almostDyckHeight (dpermStep σ) i.castSucc) (dpermStep σ i) :=
  mkFirstStepLabel _ _ (firstLabel σ i) ((isAlmostDyck_dpermStep σ).1 i.castSucc) (by
    cases hs : dpermStep σ i
    · obtain ⟨hle, heq⟩ := firstLabel_le_fall σ hs; simp [heq ▸ hle]
    · obtain ⟨hle, heq⟩ := firstLabel_le_rise σ hs; simp [heq ▸ hle])
@[simp] theorem firstStepLabelVal_dpermFirstStepLabel {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    firstStepLabelVal (dpermFirstStepLabel σ i) = firstLabel σ i :=
  firstStepLabelVal_mkFirstStepLabel _ _ _ _ _
/-- Map `σ ↦ (ω, ξ)` from `DPerm n` to `(FirstRiseLabel, FirstFallLabel)`-labeled almost-Dyck
paths. -/
@[expose] def dpermToFirstLabeled {n : ℕ} (σ : DPerm n) :
    LabeledAlmostDyckPath FirstRiseLabel FirstFallLabel n :=
  ⟨dpermAlmostDyck σ, dpermFirstStepLabel σ⟩

private theorem cycle_even_of_fix_iff {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)} {ξ : ℕ} {c : ℤ}
    (hrise : dpermStep σ i = true) (he : IsEvenPos i) (hfix : σ.1 i = i ↔ (ξ : ℤ) = c) :
    ((σ.1 i = i ∧ IsEvenPos i) ↔ (ξ : ℤ) = c) ∧ (IsCycleDoubleFall σ.1 i ↔ (ξ : ℤ) ≠ c) := by
  refine ⟨⟨fun ⟨hf, _⟩ ↦ hfix.mp hf, fun h ↦ ⟨hfix.mpr h, he⟩⟩, ?_⟩
  rw [(dperm_parities_of_cycle_type σ.2 i).2.2.2, ne_eq, hfix]
  exact ⟨And.left, fun h ↦ ⟨h, (dpermStep_eq_true_iff σ i).mp hrise, he⟩⟩
private theorem cycle_odd_of_fix_iff {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)} {ξ : ℕ} {c : ℤ}
    (hfall : dpermStep σ i = false) (ho : IsOddPos i) (hfix : σ.1 i = i ↔ (ξ : ℤ) = c) :
    ((σ.1 i = i ∧ IsOddPos i) ↔ (ξ : ℤ) = c) ∧ (IsCycleDoubleRise σ.1 i ↔ (ξ : ℤ) ≠ c) := by
  refine ⟨⟨fun ⟨hf, _⟩ ↦ hfix.mp hf, fun h ↦ ⟨hfix.mpr h, ho⟩⟩, ?_⟩
  rw [(dperm_parities_of_cycle_type σ.2 i).2.2.1, ne_eq, hfix]
  exact ⟨And.left, fun h ↦ ⟨h, (dpermStep_eq_false_iff σ i).mp hfall, ho⟩⟩

theorem firstLabel_cycle_rise_odd {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (hrise : dpermStep σ i = true) (hodd : Odd (almostDyckHeight (dpermStep σ) i.succ)) :
    IsCycleValley σ.1 i :=
  (isCycleValley_dperm_iff σ i).mpr ⟨(dpermStep_eq_true_iff σ i).mp hrise,
    (odd_almostDyckHeight_succ_iff _ i).mp hodd⟩

theorem firstLabel_cycle_rise_even {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (hrise : dpermStep σ i = true) (heven : Even (almostDyckHeight (dpermStep σ) i.succ)) :
    ((σ.1 i = i ∧ IsEvenPos i) ↔
      (firstLabel σ i : ℤ) = ceilHalf (almostDyckHeight (dpermStep σ) i.succ - 1)) ∧
    (IsCycleDoubleFall σ.1 i ↔
      (firstLabel σ i : ℤ) ≠ ceilHalf (almostDyckHeight (dpermStep σ) i.succ - 1)) := by
  have he := (even_almostDyckHeight_succ_iff _ i).mp heven
  refine cycle_even_of_fix_iff σ hrise he ?_
  simpa [not_not] using eq_of_sub_eq_add_ite (firstLabel_crossing_rise_even σ hrise he).1 fun h ↦ by
    rw [not_not] at h; rw [lcrossAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro l _ ⟨_, h1, h2⟩; exact lt_asymm (h ▸ h1) h2

theorem firstLabel_cycle_fall_odd {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (hfall : dpermStep σ i = false) (hodd : Odd (almostDyckHeight (dpermStep σ) i.succ)) :
    ((σ.1 i = i ∧ IsOddPos i) ↔
      (firstLabel σ i : ℤ) = ceilHalf (almostDyckHeight (dpermStep σ) i.succ)) ∧
    (IsCycleDoubleRise σ.1 i ↔
      (firstLabel σ i : ℤ) ≠ ceilHalf (almostDyckHeight (dpermStep σ) i.succ)) := by
  have ho := (odd_almostDyckHeight_succ_iff _ i).mp hodd
  refine cycle_odd_of_fix_iff σ hfall ho ?_
  simpa [not_not] using eq_of_sub_eq_add_ite (firstLabel_crossing_fall_odd σ hfall ho).1 fun h ↦ by
    rw [not_not] at h; rw [ucrossAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro j _ ⟨_, h1, h2⟩; exact lt_asymm h1 (h ▸ h2)

theorem firstLabel_cycle_fall_even {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (hfall : dpermStep σ i = false) (heven : Even (almostDyckHeight (dpermStep σ) i.succ)) :
    IsCyclePeak σ.1 i :=
  (isCyclePeak_dperm_iff σ i).mpr ⟨(dpermStep_eq_false_iff σ i).mp hfall,
    (even_almostDyckHeight_succ_iff _ i).mp heven⟩

theorem isRecord_odd_iff {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)} (ho : IsOddPos i) :
    IsRecord σ.1 i ↔ firstLabel σ i = 0 := by
  rw [isRecord_iff, firstLabel_odd σ ho, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h j _ ⟨hji, hgt⟩ ↦ lt_asymm (h j hji) hgt, fun h j hji ↦ ?_⟩
  by_contra hnot; exact h (Finset.mem_univ j)
    ⟨hji, lt_of_le_of_ne (not_lt.mp hnot) fun heq ↦ ne_of_lt hji (σ.1.injective heq.symm)⟩

theorem isAntirecord_odd_iff {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)} (ho : IsOddPos i) :
    IsAntirecord σ.1 i ↔ almostDyckHeight (dpermStep σ) i.succ = -1 ∧ firstLabel σ i = 0 := by
  refine ⟨fun har ↦ ?_, fun ⟨hm1, _⟩ ↦
    ((isRecordAntirecord_iff σ.1 i).mp ((dpermHeight_eq_neg_one_iff σ i).mp hm1).2).2⟩
  have hfix := le_antisymm (apply_le_of_isAntirecord σ.1 har) (((isDPerm_def σ.1).mp σ.2 i).1 ho)
  have hrar := (fixedPt_isNeither_or_isRecordAntirecord σ.1 hfix).resolve_left fun hnr ↦
    ((isNeitherRecordAntirecord_iff σ.1 i).mp hnr).2 har
  exact ⟨(dpermHeight_eq_neg_one_iff σ i).mpr ⟨ho, hrar⟩,
    (isRecord_odd_iff σ ho).mp ((isRecordAntirecord_iff σ.1 i).mp hrar).1⟩

theorem isAntirecord_even_iff {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)} (he : IsEvenPos i) :
    IsAntirecord σ.1 i ↔ firstLabel σ i = 0 := by
  rw [isAntirecord_iff, firstLabel_even σ he, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h j _ ⟨hlt, hij⟩ ↦ lt_asymm (h j hij) hlt, fun h j hij ↦ ?_⟩
  by_contra hnot; exact h (Finset.mem_univ j)
    ⟨lt_of_le_of_ne (not_lt.mp hnot) fun heq ↦ ne_of_gt hij (σ.1.injective heq), hij⟩

theorem isRecord_even_iff {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)} (he : IsEvenPos i) :
    (IsRecord σ.1 i ↔
      dpermStep σ i = true ∧ almostDyckHeight (dpermStep σ) i.succ = 0 ∧ firstLabel σ i = 0) ∧
    (IsRecord σ.1 i ↔ IsRecordAntirecord σ.1 i) ∧
    (IsRecord σ.1 i ↔ almostDyckHeight (dpermStep σ) i.castSucc = -1) ∧
    (IsRecord σ.1 i ↔ σ.1 i = i ∧ almostDyckHeight (dpermStep σ) i.succ = 0) := by
  obtain ⟨k, hk⟩ := (isEvenPos_iff i).mp he; have hkn : k < n := by omega
  have hi_eq : i = evenIdx ⟨k, hkn⟩ := Fin.ext (by simp [hk])
  have hce : (evenIdx ⟨k, hkn⟩).castSucc = (oddIdx ⟨k, hkn⟩).succ := Fin.ext (by simp)
  have hrar : IsRecord σ.1 i ↔ IsRecordAntirecord σ.1 i :=
    ⟨fun hr ↦ (fixedPt_isNeither_or_isRecordAntirecord σ.1
      (le_antisymm (((isDPerm_def σ.1).mp σ.2 i).2 he) (le_apply_of_isRecord σ.1 hr))).resolve_left
      fun hnr ↦ ((isNeitherRecordAntirecord_iff σ.1 i).mp hnr).1 hr,
      fun h ↦ ((isRecordAntirecord_iff σ.1 i).mp h).1⟩
  have hcast : IsRecordAntirecord σ.1 i ↔ almostDyckHeight (dpermStep σ) i.castSucc = -1 := by
    rw [hi_eq, hce, dpermHeight_eq_neg_one_iff, ← dperm_isRecordAntirecord_oddIdx_iff_evenIdx]
    exact ⟨fun h ↦ ⟨isOddPos_oddIdx _, h⟩, And.right⟩
  have hstep : almostDyckHeight (dpermStep σ) i.castSucc = -1 ↔
      dpermStep σ i = true ∧ almostDyckHeight (dpermStep σ) i.succ = 0 ∧ firstLabel σ i = 0 := by
    have hs := almostDyckHeight_castSucc_succ (dpermStep σ) i
    have hge := (isAlmostDyck_dpermStep σ).1 i.succ
    refine ⟨fun hm1 ↦ ?_,
      fun ⟨hr, h0, _⟩ ↦ by rw [h0, hr] at hs; simp only [↓reduceIte] at hs; omega⟩
    have hr : dpermStep σ i = true := by
      cases hb : dpermStep σ i <;> [skip; rfl]
      rw [hm1, hb] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs; omega
    have h0 : almostDyckHeight (dpermStep σ) i.succ = 0 := by
      rw [hm1, hr] at hs; simp only [↓reduceIte] at hs; omega
    exact ⟨hr, h0, firstLabel_eq_zero_of_excursion σ (Or.inr ⟨hr, hm1⟩)⟩
  have hfix : IsRecordAntirecord σ.1 i ↔ σ.1 i = i ∧ almostDyckHeight (dpermStep σ) i.succ = 0 := by
    refine ⟨fun h ↦ ⟨apply_eq_of_isRecordAntirecord σ.1 h, (hstep.mp (hcast.mp h)).2.1⟩,
      fun ⟨hf, h0⟩ ↦ ?_⟩
    have hr : dpermStep σ i = true := by
      rw [dpermStep_eq_true_iff, σ.1.symm_apply_eq.mpr hf.symm]; exact he
    have hs := almostDyckHeight_castSucc_succ (dpermStep σ) i
    rw [h0, hr] at hs; simp only [↓reduceIte] at hs; exact hcast.mpr (by omega)
  exact ⟨hrar.trans (hcast.trans hstep), hrar, hrar.trans hcast, hrar.trans hfix⟩

/-- Counterexample (`σ = (1, 2) ∈ DPerm 1`, `i = 2`) showing that for even `i`, `h_i = 0 ∧ ξ_i = 0`
alone does not imply `IsRecord σ.1 i` when `s_i` is a fall. -/
theorem lemma_record_even_counterexample :
    ∃ (σ : DPerm 1) (i : Fin (2 * 1)), IsEvenPos i ∧
      almostDyckHeight (dpermStep σ) i.succ = 0 ∧ firstLabel σ i = 0 ∧ ¬ IsRecord σ.1 i := by
  let σ : DPerm 1 := ⟨Equiv.swap 0 1, by rw [isDPerm_def]; intro j; fin_cases j <;> decide⟩
  refine ⟨σ, 1, by decide, (isAlmostDyck_dpermStep σ).2, by rw [firstLabel_def]; decide, ?_⟩
  rw [isRecord_iff]; push Not; exact ⟨0, by decide, by decide⟩

/-! ### Section 6.5: Alternative labels `\widehat{ξ}_i` and Lemmas 6.7--6.11 -/

/-- Alternative step label `\widehat{ξ}_i` associated to `σ : DPerm n` and `i : Fin (2 * n)`. -/
def altLabel {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) : ℕ :=
  if IsEvenPos (σ.1.symm i) then
    (Finset.univ.filter fun j : Fin (2 * n) ↦ j < i ∧ σ.1.symm i < σ.1.symm j).card
  else (Finset.univ.filter fun j : Fin (2 * n) ↦ σ.1.symm j < σ.1.symm i ∧ i < j).card
theorem altLabel_def {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    altLabel σ i = if IsEvenPos (σ.1.symm i) then
        (Finset.univ.filter fun j : Fin (2 * n) ↦ j < i ∧ σ.1.symm i < σ.1.symm j).card
      else
        (Finset.univ.filter fun j : Fin (2 * n) ↦ σ.1.symm j < σ.1.symm i ∧ i < j).card := by rfl

theorem altLabel_eq_def_xi_b {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    altLabel σ i = if IsEvenPos (σ.1.symm i) then
        (Finset.univ.filter fun j : Fin (2 * n) ↦
          j < i ∧ i ≤ σ.1.symm i ∧ σ.1.symm i < σ.1.symm j).card
      else (Finset.univ.filter fun j : Fin (2 * n) ↦
        σ.1.symm j < σ.1.symm i ∧ σ.1.symm i ≤ i ∧ i < j).card := by
  rw [altLabel_def]; split_ifs with he
  · have hle : i ≤ σ.1.symm i := by simpa using ((isDPerm_def σ.1).mp σ.2 (σ.1.symm i)).2 he
    exact congrArg Finset.card (Finset.ext fun j ↦ by simp [hle])
  · have ho := (not_isEvenPos_iff_isOddPos _).mp he
    have hle : σ.1.symm i ≤ i := by simpa using ((isDPerm_def σ.1).mp σ.2 (σ.1.symm i)).1 ho
    exact congrArg Finset.card (Finset.ext fun j ↦ by simp [hle])

/-- Comparison identity `\widehat{ξ}_i = ξ_{σ⁻¹(i)}` between `altLabel` and `firstLabel`. -/
theorem altLabel_eq_firstLabel_symm {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    altLabel σ i = firstLabel σ (σ.1.symm i) := by
  rw [altLabel_def, firstLabel_def]
  split_ifs <;> rw [← card_filter_perm σ.1] <;>
    exact congrArg Finset.card (Finset.ext fun m ↦ by simp)

theorem altLabel_apply_evenIdx {n : ℕ} (σ : DPerm n) (k : Fin n) :
    altLabel σ (σ.1 (evenIdx k)) =
      (Finset.univ.filter fun l : Fin n ↦ k < l ∧ σ.1 (evenIdx l) < σ.1 (evenIdx k)).card := by
  rw [altLabel_eq_firstLabel_symm, σ.1.symm_apply_apply, firstLabel_evenIdx]
theorem altLabel_apply_oddIdx {n : ℕ} (σ : DPerm n) (k : Fin n) :
    altLabel σ (σ.1 (oddIdx k)) =
      (Finset.univ.filter fun l : Fin n ↦ l < k ∧ σ.1 (oddIdx k) < σ.1 (oddIdx l)).card := by
  rw [altLabel_eq_firstLabel_symm, σ.1.symm_apply_apply, firstLabel_oddIdx]

theorem altLabel_eq_nesting' {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    altLabel σ i = if σ.1 i = i then psnestAt σ.1 i
      else if IsEvenPos (σ.1.symm i) then lnestAt' σ.1 i else unestAt' σ.1 i := by
  rw [altLabel_eq_firstLabel_symm, firstLabel_eq_nesting]; by_cases hfix : σ.1 i = i
  · simp [hfix, σ.1.symm_apply_eq.mpr hfix.symm]
  · have hne : i ≠ σ.1.symm i := fun h ↦ hfix (by simpa using congrArg σ.1 h); simp [hfix, hne]

theorem altLabel_crossing_rise {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (hrise : dpermStep σ i = true) :
    ceilHalf (almostDyckHeight (dpermStep σ) i.succ - 1) - (altLabel σ i : ℤ) =
      (lcrossAt' σ.1 i : ℤ) + (if IsEvenPos i ∧ σ.1 i ≠ i then 1 else 0) ∧
    ceilHalf (almostDyckHeight (dpermStep σ) i.succ - 1) - (altLabel σ i : ℤ) =
      (lcrossAt' σ.1 i : ℤ) + (if IsCycleDoubleFall σ.1 i then 1 else 0) := by
  have hs_even := (dpermStep_eq_true_iff σ i).mp hrise
  have hle : i ≤ σ.1.symm i := by simpa using ((isDPerm_def σ.1).mp σ.2 (σ.1.symm i)).2 hs_even
  have hpart : (Finset.univ.filter fun j : Fin (2 * n) ↦ j < i ∧ i < σ.1.symm j).card =
      lcrossAt' σ.1 i + altLabel σ i := by
    have hbij : lcrossAt' σ.1 i = (Finset.univ.filter fun j : Fin (2 * n) ↦
        j < i ∧ i < σ.1.symm j ∧ σ.1.symm j < σ.1.symm i).card := by
      rw [lcrossAt'_def, ← card_filter_perm σ.1.symm]
      exact congrArg Finset.card (Finset.ext fun j ↦ by simp [and_left_comm, and_comm])
    rw [hbij, altLabel_def]; simp only [hs_even, ↓reduceIte]
    exact card_split_upper (· < i) σ.1.symm hle fun _ hj h ↦ ne_of_lt hj (σ.1.symm.injective h)
  have hf := freeTopCount_succ_split σ.1.symm i; rw [freeTopCount_symm, hpart] at hf
  simp only [lt_symm_iff_ne σ hs_even] at hf; have hh := dpermHeight_succ_eq σ i
  have h1 : ceilHalf (almostDyckHeight (dpermStep σ) i.succ - 1) - (altLabel σ i : ℤ) =
      (lcrossAt' σ.1 i : ℤ) + if IsEvenPos i ∧ σ.1 i ≠ i then 1 else 0 := by
    rcases isOddPos_or_isEvenPos i with ho | he
    · have hne : σ.1 i ≠ i := fun hf' ↦
        not_isOddPos_and_isEvenPos i ⟨ho, (σ.1.symm_apply_eq.mpr hf'.symm) ▸ hs_even⟩
      simp only [ho, (not_isEvenPos_iff_isOddPos i).mpr ho, hne, ne_eq, not_false_eq_true,
        ↓reduceIte, false_and] at hh hf ⊢; rw [hh, ceilHalf_def, hf]; omega
    · simp only [(not_isOddPos_iff_isEvenPos i).mpr he, he, ↓reduceIte, true_and] at hh hf ⊢
      rw [hh, ceilHalf_def, hf]; split_ifs <;> omega
  have hcdf : IsCycleDoubleFall σ.1 i ↔ IsEvenPos i ∧ σ.1 i ≠ i := by
    rw [(dperm_parities_of_cycle_type σ.2 i).2.2.2]
    exact ⟨fun ⟨hne, _, he⟩ ↦ ⟨he, hne⟩, fun ⟨he, hne⟩ ↦ ⟨hne, hs_even, he⟩⟩
  exact ⟨h1, by simp only [hcdf, h1]⟩

theorem altLabel_crossing_fall {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (hfall : dpermStep σ i = false) :
    ceilHalf (almostDyckHeight (dpermStep σ) i.succ) - (altLabel σ i : ℤ) =
      (ucrossAt' σ.1 i : ℤ) + (if IsOddPos i ∧ σ.1 i ≠ i then 1 else 0) ∧
    ceilHalf (almostDyckHeight (dpermStep σ) i.succ) - (altLabel σ i : ℤ) =
      (ucrossAt' σ.1 i : ℤ) + (if IsCycleDoubleRise σ.1 i then 1 else 0) := by
  have hs_odd := (dpermStep_eq_false_iff σ i).mp hfall
  have hle : σ.1.symm i ≤ i := by simpa using ((isDPerm_def σ.1).mp σ.2 (σ.1.symm i)).1 hs_odd
  have hlt_iff : i < σ.1 i ↔ IsOddPos i ∧ σ.1 i ≠ i :=
    ⟨fun h ↦ ⟨isOddPos_of_lt_apply σ.2 h, (ne_of_lt h).symm⟩,
      fun ⟨ho, hne⟩ ↦ lt_of_le_of_ne (((isDPerm_def σ.1).mp σ.2 i).1 ho) hne.symm⟩
  have hpart : (Finset.univ.filter fun j : Fin (2 * n) ↦ j < i ∧ i < σ.1 j).card =
      ucrossAt' σ.1 i + altLabel σ i := by
    have halt : altLabel σ i =
        (Finset.univ.filter fun j : Fin (2 * n) ↦ i < σ.1 j ∧ j < σ.1.symm i).card := by
      rw [altLabel_def]; simp only [(not_isEvenPos_iff_isOddPos _).mpr hs_odd, ↓reduceIte]
      rw [← card_filter_perm σ.1]
      exact congrArg Finset.card (Finset.ext fun j ↦ by simp [and_comm])
    rw [ucrossAt'_def, halt]
    refine (congrArg Finset.card (Finset.ext fun j ↦ by simp [and_comm])).trans
      ((card_split_lower (i < σ.1 ·) id hle fun j hj h ↦ by subst h; simp at hj).trans ?_)
    exact congrArg (· + _)
      (congrArg Finset.card (Finset.ext fun j ↦ by simp [and_assoc, and_left_comm, and_comm]))
  have hh := freeTopCount_eq_ceilHalf_dpermHeight σ i.succ
  have hf := freeTopCount_succ_split σ.1 i; simp only [hlt_iff] at hf
  have h1 : ceilHalf (almostDyckHeight (dpermStep σ) i.succ) - (altLabel σ i : ℤ) =
      (ucrossAt' σ.1 i : ℤ) + if IsOddPos i ∧ σ.1 i ≠ i then 1 else 0 := by
    rw [← hh, hf, hpart]; split_ifs <;> omega
  have hcdr : IsCycleDoubleRise σ.1 i ↔ IsOddPos i ∧ σ.1 i ≠ i := by
    rw [(dperm_parities_of_cycle_type σ.2 i).2.2.1]
    exact ⟨fun ⟨hne, _, ho⟩ ↦ ⟨ho, hne⟩, fun ⟨ho, hne⟩ ↦ ⟨hne, hs_odd, ho⟩⟩
  exact ⟨h1, by simp only [hcdr, h1]⟩

theorem altLabel_le_rise {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)} (hrise : dpermStep σ i = true) :
    (altLabel σ i : ℤ) ≤ ceilHalf (almostDyckHeight (dpermStep σ) i.succ - 1) ∧
      ceilHalf (almostDyckHeight (dpermStep σ) i.succ - 1) =
        ceilHalf (almostDyckHeight (dpermStep σ) i.castSucc) := by
  have hcr := (altLabel_crossing_rise σ hrise).1
  exact ⟨by split_ifs at hcr <;> omega, (step_ceil_eq σ i).1 hrise⟩
theorem altLabel_le_fall {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)} (hfall : dpermStep σ i = false) :
    (altLabel σ i : ℤ) ≤ ceilHalf (almostDyckHeight (dpermStep σ) i.succ) ∧
      ceilHalf (almostDyckHeight (dpermStep σ) i.succ) =
        ceilHalf (almostDyckHeight (dpermStep σ) i.castSucc - 1) := by
  have hcr := (altLabel_crossing_fall σ hfall).1
  exact ⟨by split_ifs at hcr <;> omega, (step_ceil_eq σ i).2 hfall⟩
theorem altLabel_eq_zero_of_excursion {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (hex : (dpermStep σ i = false ∧ almostDyckHeight (dpermStep σ) i.castSucc = 0) ∨
      (dpermStep σ i = true ∧ almostDyckHeight (dpermStep σ) i.castSucc = -1)) :
    altLabel σ i = 0 :=
  zero_of_excursion σ (fun h ↦ (altLabel_le_rise σ h).2 ▸ (altLabel_le_rise σ h).1)
    (fun h ↦ (altLabel_le_fall σ h).2 ▸ (altLabel_le_fall σ h).1) hex

/-- Typed step label at step `i` of `dpermAlmostDyck σ` induced by `altLabel σ i`. -/
@[expose] def dpermAltStepLabel {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    AlmostDyckStepLabel FirstRiseLabel FirstFallLabel
      (almostDyckHeight (dpermStep σ) i.castSucc) (dpermStep σ i) :=
  mkFirstStepLabel _ _ (altLabel σ i) ((isAlmostDyck_dpermStep σ).1 i.castSucc) (by
    cases hs : dpermStep σ i
    · obtain ⟨hle, heq⟩ := altLabel_le_fall σ hs; simp [heq ▸ hle]
    · obtain ⟨hle, heq⟩ := altLabel_le_rise σ hs; simp [heq ▸ hle])
@[simp] theorem firstStepLabelVal_dpermAltStepLabel {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    firstStepLabelVal (dpermAltStepLabel σ i) = altLabel σ i :=
  firstStepLabelVal_mkFirstStepLabel _ _ _ _ _
/-- Map `σ ↦ (ω, \widehat{ξ})` from `DPerm n` to `(FirstRiseLabel, FirstFallLabel)`-labeled
almost-Dyck paths under the alternative labels. -/
@[expose] def dpermToAltLabeled {n : ℕ} (σ : DPerm n) :
    LabeledAlmostDyckPath FirstRiseLabel FirstFallLabel n :=
  ⟨dpermAlmostDyck σ, dpermAltStepLabel σ⟩

theorem altLabel_cycle_rise_odd {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (hrise : dpermStep σ i = true) (hodd : Odd (almostDyckHeight (dpermStep σ) i.succ)) :
    IsCycleValley σ.1 i := firstLabel_cycle_rise_odd σ hrise hodd
theorem altLabel_cycle_rise_even {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (hrise : dpermStep σ i = true) (heven : Even (almostDyckHeight (dpermStep σ) i.succ)) :
    ((σ.1 i = i ∧ IsEvenPos i) ↔
      (altLabel σ i : ℤ) = ceilHalf (almostDyckHeight (dpermStep σ) i.succ - 1)) ∧
    (IsCycleDoubleFall σ.1 i ↔
      (altLabel σ i : ℤ) ≠ ceilHalf (almostDyckHeight (dpermStep σ) i.succ - 1)) := by
  have he := (even_almostDyckHeight_succ_iff _ i).mp heven
  have hcr := (altLabel_crossing_rise σ hrise).1; simp only [he, true_and] at hcr
  refine cycle_even_of_fix_iff σ hrise he ?_
  simpa [not_not] using eq_of_sub_eq_add_ite hcr fun h ↦ by
    rw [not_not] at h; rw [lcrossAt'_def, σ.1.symm_apply_eq.mpr h.symm, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]; rintro k _ ⟨h1, h2, _⟩; exact lt_asymm h1 h2
theorem altLabel_cycle_fall_odd {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (hfall : dpermStep σ i = false) (hodd : Odd (almostDyckHeight (dpermStep σ) i.succ)) :
    ((σ.1 i = i ∧ IsOddPos i) ↔
      (altLabel σ i : ℤ) = ceilHalf (almostDyckHeight (dpermStep σ) i.succ)) ∧
    (IsCycleDoubleRise σ.1 i ↔
      (altLabel σ i : ℤ) ≠ ceilHalf (almostDyckHeight (dpermStep σ) i.succ)) := by
  have ho := (odd_almostDyckHeight_succ_iff _ i).mp hodd
  have hcr := (altLabel_crossing_fall σ hfall).1; simp only [ho, true_and] at hcr
  refine cycle_odd_of_fix_iff σ hfall ho ?_
  simpa [not_not] using eq_of_sub_eq_add_ite hcr fun h ↦ by
    rw [not_not] at h; rw [ucrossAt'_def, σ.1.symm_apply_eq.mpr h.symm, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]; rintro j _ ⟨h1, h2, _⟩; exact lt_asymm h1 h2
theorem altLabel_cycle_fall_even {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (hfall : dpermStep σ i = false) (heven : Even (almostDyckHeight (dpermStep σ) i.succ)) :
    IsCyclePeak σ.1 i := firstLabel_cycle_fall_even σ hfall heven

theorem isRecord_symm_odd_iff {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (ho : IsOddPos (σ.1.symm i)) : IsRecord σ.1 (σ.1.symm i) ↔ altLabel σ i = 0 := by
  rw [altLabel_eq_firstLabel_symm]; exact isRecord_odd_iff σ ho
theorem isAntirecord_symm_even_iff {n : ℕ} (σ : DPerm n) {i : Fin (2 * n)}
    (he : IsEvenPos (σ.1.symm i)) : IsAntirecord σ.1 (σ.1.symm i) ↔ altLabel σ i = 0 := by
  rw [altLabel_eq_firstLabel_symm]; exact isAntirecord_even_iff σ he

end

end Papers.arxiv_2212_07232
