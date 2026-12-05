module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Spahn, Doron Zeilberger, "Counting
   Permutations Where The Difference Between Entries Located $r$ Places Apart Can never be $s$
   (For any given positive integers $r$ and $s$)", arXiv:2211.02550,
   https://arxiv.org/abs/2211.02550. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02550.Defs

/-!
# Combinatorial Proof of Proposition 1 and Shared Permutation Bijections

This module formalizes the insertion/removal of the maximum entry (`insertMax`), the value
expansion/collapse bijection (`expandVal` / `collapsePerm`), and the resulting combinatorial proof
of Proposition 1 from `arXiv:2211.02550`:

- `countAvoidDiff_one_one_recurrence_aux`: $a_{1,1}(n) = (n - 1) a_{1,1}(n - 1) + b(n - 1)$
  for $n \ge 2$ via removing and inserting $n$.
- `countSingleUpViolation_eq`: $b(n) = (n - 1) a_{1,1}(n - 1)$ for $n \ge 1$ via the $f_i$
  value-expansion bijection.
- `prop1_a11_recurrence`: $a_{1,1}(n) = (n - 1) a_{1,1}(n - 1) + (n - 2) a_{1,1}(n - 2)$ for
  $n \ge 2$.

It also exports the violation-transfer lemmas for `insertMax` and `expandVal` / `collapsePerm`
reused in `Papers.arxiv_2211_02550.CombinatorialProofs`.

## Source correspondence

- `main.tex:419-430`: Proposition 1 (`countAvoidDiff_one_one_recurrence_aux`,
  `countSingleUpViolation_eq`, `prop1_a11_recurrence`).
-/

public section

namespace Papers.arxiv_2211_02550

/-! ### Base counts and `Fin` order/violation helpers -/

@[simp]
theorem countSingleUpViolation_zero : countSingleUpViolation 0 = 0 := by
  rw [countSingleUpViolation_def, singleUpViolationPerms_def]
  have hempty : (Finset.univ.filter fun π : Equiv.Perm (Fin 0) ↦
      (upViolations π).card = 1) = ∅ := by
    ext π; simp [upViolations_def]
  rw [hempty, Finset.card_empty]

@[simp]
theorem countSingleUpViolation_one : countSingleUpViolation 1 = 0 := by
  rw [countSingleUpViolation_def, singleUpViolationPerms_def]
  have hempty : (Finset.univ.filter fun π : Equiv.Perm (Fin 1) ↦
      (upViolations π).card = 1) = ∅ := by
    ext π; simp [upViolations_def]
  rw [hempty, Finset.card_empty]

private lemma int_sub_eq_one_iff (x y : ℕ) : (y : ℤ) - (x : ℤ) = 1 ↔ y = x + 1 := by omega

private lemma int_abs_sub_eq_one_iff (x y : ℕ) :
    |(y : ℤ) - (x : ℤ)| = 1 ↔ y = x + 1 ∨ x = y + 1 := by
  rcases abs_cases ((y : ℤ) - (x : ℤ)) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

theorem mem_upViolations_succ {m : ℕ} {π : Equiv.Perm (Fin (m + 1))} {i : Fin m} :
    i ∈ upViolations π ↔ (π i.succ : ℕ) = (π i.castSucc : ℕ) + 1 := by
  rw [mem_upViolations, int_sub_eq_one_iff]; rfl

theorem mem_absViolations_succ {m : ℕ} {π : Equiv.Perm (Fin (m + 1))} {i : Fin m} :
    i ∈ absViolations π ↔
      (π i.succ : ℕ) = (π i.castSucc : ℕ) + 1 ∨ (π i.castSucc : ℕ) = (π i.succ : ℕ) + 1 := by
  rw [mem_absViolations, int_abs_sub_eq_one_iff]; rfl

theorem mem_upViolations_val {m : ℕ} {π : Equiv.Perm (Fin m)} {i : Fin (m - 1)} :
    i ∈ upViolations π ↔ (π ⟨i.1 + 1, by omega⟩ : ℕ) = (π ⟨i.1, by omega⟩ : ℕ) + 1 := by
  rw [mem_upViolations, int_sub_eq_one_iff]

theorem mem_absViolations_val {m : ℕ} {π : Equiv.Perm (Fin m)} {i : Fin (m - 1)} :
    i ∈ absViolations π ↔
      (π ⟨i.1 + 1, by omega⟩ : ℕ) = (π ⟨i.1, by omega⟩ : ℕ) + 1 ∨
        (π ⟨i.1, by omega⟩ : ℕ) = (π ⟨i.1 + 1, by omega⟩ : ℕ) + 1 := by
  rw [mem_absViolations, int_abs_sub_eq_one_iff]

private lemma val_succAbove {m : ℕ} (k : Fin (m + 1)) (p : Fin m) :
    (k.succAbove p : ℕ) = if p.1 < k.1 then p.1 else p.1 + 1 := by
  simp only [Fin.succAbove, apply_ite Fin.val, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]

theorem predAbove_succ_succAbove {m : ℕ} (p q : Fin m) :
    p.predAbove (p.succ.succAbove q) = q := by
  by_cases h : q ≤ p
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr h),
      Fin.predAbove_castSucc_of_le _ _ h]
  · have hlt : p < q := Fin.not_le.mp h
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hlt),
      Fin.predAbove_succ_of_le _ _ (Fin.le_of_lt hlt)]

private lemma succAbove_eq_of_lt_val {m : ℕ} {k : Fin (m + 1)} {p : Fin m} (h : p.1 < k.1) :
    k.succAbove p = ⟨p.1, by omega⟩ := by
  ext; rw [val_succAbove]; exact ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim

private lemma succAbove_eq_of_le_val {m : ℕ} {k : Fin (m + 1)} {p : Fin m} (h : k.1 ≤ p.1) :
    k.succAbove p = ⟨p.1 + 1, by omega⟩ := by
  ext; rw [val_succAbove]; exact ite_eq_right_iff.mpr fun hlt ↦ by omega

/-! ### Insertion and removal of the maximum entry -/

/-- Insert the maximum value `Fin.last m` at position `k : Fin (m + 1)` into a permutation
`σ : Equiv.Perm (Fin m)`. -/
def insertMax {m : ℕ} (k : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) where
  toFun := k.insertNth (Fin.last m) (fun p ↦ (σ p).castSucc)
  invFun := (Fin.last m).insertNth k (fun v ↦ k.succAbove (σ.symm v))
  left_inv x := by
    refine k.succAboveCases ?_ ?_ x
    · simp
    · intro p
      have hcast : (σ p).castSucc = (Fin.last m).succAbove (σ p) :=
        (Fin.succAbove_last_apply (σ p)).symm
      simp only [Fin.insertNth_apply_succAbove]
      rw [hcast, Fin.insertNth_apply_succAbove, Equiv.symm_apply_apply]
  right_inv y := by
    refine (Fin.last m).succAboveCases ?_ ?_ y
    · simp
    · intro v
      have hcast : (Fin.last m).succAbove v = v.castSucc := Fin.succAbove_last_apply v
      have hinner := Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin (m + 1))
        (Fin.last m) k (fun v ↦ k.succAbove (σ.symm v)) v
      rw [hcast] at hinner
      rw [hcast, hinner, Fin.insertNth_apply_succAbove, Equiv.apply_symm_apply]

theorem insertMax_apply_self {m : ℕ} (k : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    insertMax k σ k = Fin.last m := by
  change k.insertNth (α := fun _ ↦ Fin (m + 1)) (Fin.last m) (fun p ↦ (σ p).castSucc) k =
    Fin.last m
  exact Fin.insertNth_apply_same _ _ _

theorem insertMax_apply_succAbove {m : ℕ} (k : Fin (m + 1)) (σ : Equiv.Perm (Fin m))
    (p : Fin m) : insertMax k σ (k.succAbove p) = (σ p).castSucc := by
  change k.insertNth (α := fun _ ↦ Fin (m + 1)) (Fin.last m) (fun p ↦ (σ p).castSucc)
    (k.succAbove p) = (σ p).castSucc
  exact Fin.insertNth_apply_succAbove _ _ _ _

theorem insertMax_bijective {m : ℕ} :
    Function.Bijective (fun p : Fin (m + 1) × Equiv.Perm (Fin m) ↦ insertMax p.1 p.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨k₁, σ₁⟩ ⟨k₂, σ₂⟩ h
    have h' : insertMax k₁ σ₁ = insertMax k₂ σ₂ := h
    have hk : k₁ = k₂ := by
      apply (insertMax k₂ σ₂).injective
      calc (insertMax k₂ σ₂) k₁ = (insertMax k₁ σ₁) k₁ := by rw [h']
        _ = Fin.last m := insertMax_apply_self k₁ σ₁
        _ = (insertMax k₂ σ₂) k₂ := (insertMax_apply_self k₂ σ₂).symm
    subst hk
    have hσ : σ₁ = σ₂ := by
      ext p : 1
      have hp := congrArg (fun π : Equiv.Perm (Fin (m + 1)) ↦ π (k₁.succAbove p)) h'
      simp only [insertMax_apply_succAbove] at hp
      exact Fin.castSucc_injective m hp
    rw [hσ]
  · simp [Fintype.card_perm, Nat.factorial_succ]

theorem insertMax_pair_eq {m : ℕ} (k : Fin (m + 1)) (σ : Equiv.Perm (Fin m))
    {i : Fin m} (hik : i.1 = k.1) :
    insertMax k σ i.castSucc = Fin.last m ∧ insertMax k σ i.succ = (σ i).castSucc := by
  have hk0 : i.castSucc = k := Fin.ext (by simp [hik])
  have hk1 : i.succ = k.succAbove i := (succAbove_eq_of_le_val (by simp [hik])).symm
  rw [hk0, hk1, insertMax_apply_self, insertMax_apply_succAbove]; exact ⟨rfl, rfl⟩

theorem insertMax_pair_succ_eq {m : ℕ} (k : Fin (m + 1)) (σ : Equiv.Perm (Fin m))
    {i : Fin m} (hik : i.1 + 1 = k.1) :
    insertMax k σ i.castSucc = (σ i).castSucc ∧ insertMax k σ i.succ = Fin.last m := by
  have hk0 : i.castSucc = k.succAbove i :=
    (succAbove_eq_of_lt_val (k := k) (p := i) (by omega)).symm
  have hk1 : i.succ = k := Fin.ext (by simp [hik])
  rw [hk0, hk1, insertMax_apply_self, insertMax_apply_succAbove]; exact ⟨rfl, rfl⟩

theorem insertMax_pair_lt {m : ℕ} (k : Fin (m + 1)) (σ : Equiv.Perm (Fin m))
    {i : Fin m} (hi : i.1 + 1 < k.1) :
    insertMax k σ i.castSucc = (σ i).castSucc ∧
      insertMax k σ i.succ = (σ ⟨i.1 + 1, by have := k.isLt; omega⟩).castSucc := by
  have hklt := k.isLt
  have hk0 : i.castSucc = k.succAbove i :=
    (succAbove_eq_of_lt_val (k := k) (p := i) (by omega)).symm
  have hk1 : i.succ = k.succAbove ⟨i.1 + 1, by omega⟩ :=
    (succAbove_eq_of_lt_val (k := k) (p := ⟨i.1 + 1, by omega⟩) hi).symm
  rw [hk0, hk1, insertMax_apply_succAbove, insertMax_apply_succAbove]; exact ⟨rfl, rfl⟩

theorem insertMax_pair_gt {m : ℕ} (k : Fin (m + 1)) (σ : Equiv.Perm (Fin m))
    {i : Fin m} (hi : k.1 < i.1) :
    insertMax k σ i.castSucc = (σ ⟨i.1 - 1, by omega⟩).castSucc ∧
      insertMax k σ i.succ = (σ i).castSucc := by
  have hk0 : i.castSucc = k.succAbove ⟨i.1 - 1, by omega⟩ := by
    rw [succAbove_eq_of_le_val (k := k) (p := ⟨i.1 - 1, by omega⟩)
      (by change k.1 ≤ i.1 - 1; omega)]
    exact Fin.ext (by simp only [Fin.val_castSucc]; omega)
  have hk1 : i.succ = k.succAbove i :=
    (succAbove_eq_of_le_val (k := k) (p := i) (by omega)).symm
  rw [hk0, hk1, insertMax_apply_succAbove, insertMax_apply_succAbove]; exact ⟨rfl, rfl⟩

private lemma mem_upViolations_insertMax_ne {m : ℕ} (k : Fin (m + 1)) (σ : Equiv.Perm (Fin m))
    {i : Fin m} {j : Fin (m - 1)} (hi0 : i.1 ≠ k.1) (hi1 : i.1 + 1 ≠ k.1)
    (hj : j.1 = if i.1 < k.1 then i.1 else i.1 - 1) :
    i ∈ upViolations (insertMax k σ) ↔ j ∈ upViolations σ := by
  rw [mem_upViolations_succ, mem_upViolations_val]
  rcases lt_or_gt_of_ne hi0 with hik | hik
  · have hlt : i.1 + 1 < k.1 := by omega
    obtain ⟨h0, h1⟩ := insertMax_pair_lt k σ hlt
    rw [h0, h1, Fin.val_castSucc, Fin.val_castSucc]
    have hj_eq : j.1 = i.1 := by split_ifs at hj <;> omega
    have h0' : (⟨j.1, by omega⟩ : Fin m) = i := Fin.ext hj_eq
    have h1' : (⟨j.1 + 1, by omega⟩ : Fin m) = ⟨i.1 + 1, by omega⟩ := Fin.ext (by simp [hj_eq])
    rw [h0', h1']
  · obtain ⟨h0, h1⟩ := insertMax_pair_gt k σ hik
    rw [h0, h1, Fin.val_castSucc, Fin.val_castSucc]
    have hj_eq : j.1 = i.1 - 1 := by split_ifs at hj <;> omega
    have h0' : (⟨j.1, by omega⟩ : Fin m) = ⟨i.1 - 1, by omega⟩ := Fin.ext hj_eq
    have h1' : (⟨j.1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by simp [hj_eq]; omega)
    rw [h0', h1']

private lemma mem_upViolations_insertMax_aux {m : ℕ} (hm : 1 ≤ m) (k : Fin (m + 1))
    (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    i ∈ upViolations (insertMax k σ) ↔
      (i = σ.symm ⟨m - 1, by omega⟩ ∧ k = (σ.symm ⟨m - 1, by omega⟩).succ) ∨
        ∃ j ∈ upViolations σ, j.1 + 1 ≠ k.1 ∧
          i.1 = if j.1 + 1 < k.1 then j.1 else j.1 + 1 := by
  set p := σ.symm ⟨m - 1, by omega⟩
  have hp_val : (σ p : ℕ) = m - 1 := congrArg Fin.val (σ.apply_symm_apply ⟨m - 1, by omega⟩)
  by_cases hi0 : i.1 = k.1
  · rw [mem_upViolations_succ]
    obtain ⟨h0, h1⟩ := insertMax_pair_eq k σ hi0
    rw [h0, h1, Fin.val_castSucc, Fin.val_last]
    have hlt := (σ i).isLt
    constructor
    · intro hi; omega
    · rintro (⟨_, rfl⟩ | ⟨j, _, _, hi_eq⟩)
      · rw [Fin.val_succ] at hi0; omega
      · split_ifs at hi_eq <;> omega
  · by_cases hi1 : i.1 + 1 = k.1
    · rw [mem_upViolations_succ]
      obtain ⟨h0, h1⟩ := insertMax_pair_succ_eq k σ hi1
      rw [h0, h1, Fin.val_castSucc, Fin.val_last]
      constructor
      · intro hi
        have hσi : (σ i : ℕ) = m - 1 := by omega
        have hip : i = p := by rw [← σ.symm_apply_apply i]; exact congrArg σ.symm (Fin.ext hσi)
        exact Or.inl ⟨hip, Fin.ext (by rw [← hi1, hip, Fin.val_succ])⟩
      · rintro (⟨rfl, _⟩ | ⟨j, _, _, hi_eq⟩)
        · rw [hp_val]; omega
        · split_ifs at hi_eq <;> omega
    · let j₀ : Fin (m - 1) := ⟨if i.1 < k.1 then i.1 else i.1 - 1, by
        have hilt := i.isLt; have hklt := k.isLt; split_ifs <;> omega⟩
      rw [mem_upViolations_insertMax_ne k σ hi0 hi1 (j := j₀) rfl]
      constructor
      · intro hj
        refine Or.inr ⟨j₀, hj, ?_, ?_⟩
        · dsimp only [j₀]; split_ifs <;> omega
        · dsimp only [j₀]; split_ifs <;> omega
      · rintro (⟨rfl, rfl⟩ | ⟨j, hj, hjk, hi_eq⟩)
        · rw [Fin.val_succ] at hi1; exact (hi1 rfl).elim
        · have hj_eq : j₀ = j := by
            ext; dsimp only [j₀]; split_ifs at hi_eq <;> split_ifs <;> omega
          rwa [hj_eq]

private lemma card_filter_upAvoid_insertMax {m : ℕ} (hm : 1 ≤ m) (σ : Equiv.Perm (Fin m)) :
    (Finset.univ.filter fun k : Fin (m + 1) ↦
        AvoidsDiff 1 1 (m + 1) (insertMax k σ)).card =
      if σ ∈ avoidDiffPerms 1 1 m then m
      else if σ ∈ singleUpViolationPerms m then 1 else 0 := by
  set p : Fin m := σ.symm ⟨m - 1, by omega⟩
  have hiff_k : ∀ k : Fin (m + 1),
      AvoidsDiff 1 1 (m + 1) (insertMax k σ) ↔
        k ≠ p.succ ∧ ∀ j ∈ upViolations σ, j.1 + 1 = k.1 := by
    intro k
    rw [avoidsDiff_one_one_iff_upViolations_empty, Finset.eq_empty_iff_forall_notMem]
    simp only [mem_upViolations_insertMax_aux hm k σ, not_or, not_exists, not_and]
    constructor
    · intro h
      refine ⟨fun hkp ↦ (h p).1 rfl hkp, fun j hj ↦ ?_⟩
      by_contra hne
      have hklt := k.isLt
      let i : Fin m := if hlt : j.1 + 1 < k.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩
      have hi_eq : i.1 = if j.1 + 1 < k.1 then j.1 else j.1 + 1 := by
        dsimp only [i]; split_ifs <;> rfl
      exact (h i).2 j hj hne hi_eq
    · rintro ⟨hkne, hkill⟩ i
      exact ⟨fun _ hkp ↦ hkne hkp, fun j hj hne _ ↦ hne (hkill j hj)⟩
  split_ifs with hA hB
  · have hno : upViolations σ = ∅ :=
      (avoidsDiff_one_one_iff_upViolations_empty σ).mp (mem_avoidDiffPerms.mp hA)
    have hfilt : (Finset.univ.filter fun k : Fin (m + 1) ↦
        AvoidsDiff 1 1 (m + 1) (insertMax k σ)) = Finset.univ.erase p.succ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        and_true, hiff_k k, hno, Finset.notMem_empty, IsEmpty.forall_iff, implies_true]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    omega
  · rcases Finset.card_eq_one.mp (mem_singleUpViolationPerms.mp hB) with ⟨j, hjset⟩
    have hj_mem : j ∈ upViolations σ := by rw [hjset]; exact Finset.mem_singleton_self j
    have hjv := mem_upViolations_val.mp hj_mem
    let k0 : Fin (m + 1) := ⟨j.1 + 1, by omega⟩
    have hk0_ne : k0 ≠ p.succ := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only [k0] at hval; rw [Fin.val_succ] at hval
      have hpj : (⟨j.1, by omega⟩ : Fin m) = p := Fin.ext (by dsimp only; omega)
      have hp_val : (σ p : ℕ) = m - 1 := congrArg Fin.val (σ.apply_symm_apply ⟨m - 1, by omega⟩)
      have hlt := (σ ⟨j.1 + 1, by omega⟩).isLt
      rw [hpj, hp_val] at hjv
      omega
    have hfilt : (Finset.univ.filter fun k : Fin (m + 1) ↦
        AvoidsDiff 1 1 (m + 1) (insertMax k σ)) = {k0} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hiff_k k,
        hjset, Finset.mem_singleton, forall_eq]
      constructor
      · rintro ⟨_, hjk⟩; exact Fin.ext hjk.symm
      · rintro rfl; exact ⟨hk0_ne, rfl⟩
    rw [hfilt, Finset.card_singleton]
  · have hge : 2 ≤ (upViolations σ).card := by
      have h0 : (upViolations σ).card ≠ 0 := fun hc ↦
        hA (mem_avoidDiffPerms.mpr ((avoidsDiff_one_one_iff_upViolations_empty σ).mpr
          (Finset.card_eq_zero.mp hc)))
      have h1 : (upViolations σ).card ≠ 1 := fun hc ↦ hB (mem_singleUpViolationPerms.mpr hc)
      omega
    obtain ⟨j1, hj1, j2, hj2, hjne⟩ := Finset.one_lt_card.mp (by omega : 1 < (upViolations σ).card)
    have hempty : (Finset.univ.filter fun k : Fin (m + 1) ↦
        AvoidsDiff 1 1 (m + 1) (insertMax k σ)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      rw [Finset.mem_filter, hiff_k k] at hk
      have h1 := hk.2.2 j1 hj1; have h2 := hk.2.2 j2 hj2
      exact hjne (Fin.ext (by omega))
    rw [hempty, Finset.card_empty]

/-- Auxiliary recurrence for `a_{1,1}(n)` obtained by removing/inserting the largest entry `n`:
`a_{1,1}(n) = (n - 1) * a_{1,1}(n - 1) + b(n - 1)` for `n ≥ 2`. -/
theorem countAvoidDiff_one_one_recurrence_aux (n : ℕ) (hn : 2 ≤ n) :
    countAvoidDiff 1 1 n =
      (n - 1) * countAvoidDiff 1 1 (n - 1) + countSingleUpViolation (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  simp only [Nat.add_sub_cancel, countAvoidDiff_def, countSingleUpViolation_def]
  rw [avoidDiffPerms_def]
  let e : Fin (m + 1) × Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin (m + 1)) :=
    Equiv.ofBijective _ (insertMax_bijective (m := m))
  have hcard :
      (Finset.univ.filter (AvoidsDiff 1 1 (m + 1))).card =
        (Finset.univ.filter fun p : Fin (m + 1) × Equiv.Perm (Fin m) ↦
          AvoidsDiff 1 1 (m + 1) (insertMax p.1 p.2)).card := by
    refine Finset.card_nbij' (fun π ↦ e.symm π) (fun p ↦ e p) ?_ ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      change AvoidsDiff 1 1 (m + 1) (e (e.symm π))
      rwa [e.apply_symm_apply]
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro π _; exact e.apply_symm_apply π
    · intro p _; exact e.symm_apply_apply p
  rw [hcard, Finset.card_filter, Fintype.sum_prod_type_right]
  have hsum :
      (∑ σ : Equiv.Perm (Fin m), ∑ k : Fin (m + 1),
          if AvoidsDiff 1 1 (m + 1) (insertMax k σ) then 1 else 0) =
        ∑ σ : Equiv.Perm (Fin m),
          (if σ ∈ avoidDiffPerms 1 1 m then m
            else if σ ∈ singleUpViolationPerms m then 1 else 0) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.card_filter, card_filter_upAvoid_insertMax hm σ]
  rw [hsum]
  have hdisj : Disjoint (avoidDiffPerms 1 1 m) (singleUpViolationPerms m) := by
    rw [Finset.disjoint_left]
    intro σ hA hB
    have h0 := (avoidsDiff_one_one_iff_upViolations_empty σ).mp (mem_avoidDiffPerms.mp hA)
    have h1 := mem_singleUpViolationPerms.mp hB
    rw [h0, Finset.card_empty] at h1; omega
  have hsplit : ∀ σ : Equiv.Perm (Fin m),
      (if σ ∈ avoidDiffPerms 1 1 m then m
        else if σ ∈ singleUpViolationPerms m then 1 else 0) =
      (if σ ∈ avoidDiffPerms 1 1 m then m else 0) +
        (if σ ∈ singleUpViolationPerms m then 1 else 0) := by
    intro σ
    by_cases hA : σ ∈ avoidDiffPerms 1 1 m
    · have hB : σ ∉ singleUpViolationPerms m := Finset.disjoint_left.mp hdisj hA
      simp [hA, hB]
    · simp [hA]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, smul_eq_mul]
  ring

/-! ### Value-expansion `f_i` and collapse bijection -/

private def expandValUp {m : ℕ} (i : Fin m) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  let p := σ.symm i
  { toFun := p.succ.insertNth (α := fun _ ↦ Fin (m + 1)) i.succ (fun q ↦ i.succ.succAbove (σ q))
    invFun := i.succ.insertNth (α := fun _ ↦ Fin (m + 1)) p.succ
      (fun v ↦ p.succ.succAbove (σ.symm v))
    left_inv x := by
      refine p.succ.succAboveCases ?_ ?_ x
      · simp
      · intro q; simp only [Fin.insertNth_apply_succAbove, Equiv.symm_apply_apply]
    right_inv y := by
      refine i.succ.succAboveCases ?_ ?_ y
      · simp
      · intro v; simp only [Fin.insertNth_apply_succAbove, Equiv.apply_symm_apply] }

/-- Expand value `i : Fin m` in `σ : Equiv.Perm (Fin m)` into `(i, i + 1)` (`down = false`) or
`(i + 1, i)` (`down = true`), shifting all values `> i` up by `1`. -/
def expandVal {m : ℕ} (i : Fin m) (down : Bool) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  if down then Equiv.swap i.castSucc i.succ * expandValUp i σ else expandValUp i σ

private lemma expandValUp_apply_castSucc {m : ℕ} (i : Fin m) (σ : Equiv.Perm (Fin m)) :
    expandValUp i σ (σ.symm i).castSucc = i.castSucc := by
  let p := σ.symm i
  have hcast : p.castSucc = p.succ.succAbove p :=
    (Fin.succAbove_of_castSucc_lt p.succ p Fin.castSucc_lt_succ).symm
  change p.succ.insertNth (α := fun _ ↦ Fin (m + 1)) i.succ
    (fun q ↦ i.succ.succAbove (σ q)) p.castSucc = i.castSucc
  rw [hcast, Fin.insertNth_apply_succAbove]
  change i.succ.succAbove (σ (σ.symm i)) = i.castSucc
  rw [Equiv.apply_symm_apply]
  exact Fin.succAbove_of_castSucc_lt i.succ i Fin.castSucc_lt_succ

private lemma expandValUp_apply_succ {m : ℕ} (i : Fin m) (σ : Equiv.Perm (Fin m)) :
    expandValUp i σ (σ.symm i).succ = i.succ := by
  change (σ.symm i).succ.insertNth (α := fun _ ↦ Fin (m + 1)) i.succ
    (fun q ↦ i.succ.succAbove (σ q)) (σ.symm i).succ = i.succ
  exact Fin.insertNth_apply_same _ _ _

private lemma expandValUp_apply_succAbove {m : ℕ} (i : Fin m) (σ : Equiv.Perm (Fin m))
    (q : Fin m) :
    expandValUp i σ ((σ.symm i).succ.succAbove q) = i.succ.succAbove (σ q) := by
  change (σ.symm i).succ.insertNth (α := fun _ ↦ Fin (m + 1)) i.succ
    (fun r ↦ i.succ.succAbove (σ r)) ((σ.symm i).succ.succAbove q) = i.succ.succAbove (σ q)
  exact Fin.insertNth_apply_succAbove _ _ _ _

theorem expandVal_apply_castSucc_self {m : ℕ} (i : Fin m) (down : Bool)
    (σ : Equiv.Perm (Fin m)) :
    expandVal i down σ (σ.symm i).castSucc = if down then i.succ else i.castSucc := by
  cases down
  · simp [expandVal, expandValUp_apply_castSucc]
  · simp [expandVal, Equiv.Perm.mul_apply, expandValUp_apply_castSucc]

theorem expandVal_apply_succ_self {m : ℕ} (i : Fin m) (down : Bool)
    (σ : Equiv.Perm (Fin m)) :
    expandVal i down σ (σ.symm i).succ = if down then i.castSucc else i.succ := by
  cases down
  · simp [expandVal, expandValUp_apply_succ]
  · simp [expandVal, Equiv.Perm.mul_apply, expandValUp_apply_succ]

theorem expandVal_apply_succAbove_ne {m : ℕ} (i : Fin m) (down : Bool)
    (σ : Equiv.Perm (Fin m)) {q : Fin m} (hq : q ≠ σ.symm i) :
    expandVal i down σ ((σ.symm i).succ.succAbove q) = i.succ.succAbove (σ q) := by
  have hσne : σ q ≠ i := fun h ↦ hq (by rw [← h, Equiv.symm_apply_apply])
  have hne_succ : i.succ.succAbove (σ q) ≠ i.succ := Fin.succAbove_ne i.succ (σ q)
  have hne_cast : i.succ.succAbove (σ q) ≠ i.castSucc := by
    have hci : i.succ.succAbove i = i.castSucc :=
      Fin.succAbove_of_castSucc_lt i.succ i Fin.castSucc_lt_succ
    intro h
    exact hσne (Fin.succAbove_right_injective (h.trans hci.symm))
  cases down
  · simp [expandVal, expandValUp_apply_succAbove]
  · simp only [expandVal, ↓reduceIte, Equiv.Perm.mul_apply, expandValUp_apply_succAbove]
    exact Equiv.swap_apply_of_ne_of_ne hne_cast hne_succ

/-- Minimum value of an adjacent violation pair `{π k.castSucc, π k.succ}`. -/
def collapseVal {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (k : Fin m) : Fin m :=
  ⟨min (min (π k.castSucc : ℕ) (π k.succ : ℕ)) (m - 1), by have hk := k.isLt; omega⟩

theorem collapseVal_def {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (k : Fin m) :
    collapseVal π k =
      ⟨min (min (π k.castSucc : ℕ) (π k.succ : ℕ)) (m - 1), by have hk := k.isLt; omega⟩ := by
  rfl

/-- Direction flag (`true` iff `π (k + 1) < π k`) at position `k : Fin m`. -/
def collapseDown {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (k : Fin m) : Bool :=
  decide ((π k.succ : ℕ) < (π k.castSucc : ℕ))

theorem collapseDown_def {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (k : Fin m) :
    collapseDown π k = decide ((π k.succ : ℕ) < (π k.castSucc : ℕ)) := by
  rfl

@[simp]
theorem collapseDown_eq_true_iff {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (k : Fin m) :
    collapseDown π k = true ↔ (π k.succ : ℕ) < (π k.castSucc : ℕ) := by
  simp [collapseDown]

@[simp]
theorem collapseDown_eq_false_iff {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (k : Fin m) :
    collapseDown π k = false ↔ (π k.castSucc : ℕ) ≤ (π k.succ : ℕ) := by
  simp [collapseDown]

lemma collapseVal_eq_min {m : ℕ} {π : Equiv.Perm (Fin (m + 1))} {k : Fin m}
    (hk : k ∈ absViolations π) :
    (collapseVal π k : ℕ) = min (π k.castSucc : ℕ) (π k.succ : ℕ) := by
  have h1 := mem_absViolations_succ.mp hk
  have ha := (π k.castSucc).isLt; have hb := (π k.succ).isLt
  simp only [collapseVal]; omega

private lemma collapse_pair_values {m : ℕ} {π : Equiv.Perm (Fin (m + 1))} {k : Fin m}
    (hk : k ∈ absViolations π) :
    let i := collapseVal π k
    let down := collapseDown π k
    let π' := if down then Equiv.swap i.castSucc i.succ * π else π
    π' k.castSucc = i.castSucc ∧ π' k.succ = i.succ := by
  have h1 := mem_absViolations_succ.mp hk
  have hi := collapseVal_eq_min hk
  dsimp only [collapseDown]
  split_ifs with hlt
  · have hlt' : (π k.succ : ℕ) < (π k.castSucc : ℕ) := decide_eq_true_eq.mp hlt
    have h0 : π k.castSucc = (collapseVal π k).succ := Fin.ext (by rw [Fin.val_succ, hi]; omega)
    have h2 : π k.succ = (collapseVal π k).castSucc :=
      Fin.ext (by rw [Fin.val_castSucc, hi]; omega)
    simp only [Equiv.Perm.mul_apply, h0, h2, Equiv.swap_apply_right, Equiv.swap_apply_left,
      and_self]
  · have hge : (π k.castSucc : ℕ) ≤ (π k.succ : ℕ) := by
      have := Bool.eq_false_of_ne_true hlt
      exact of_decide_eq_false this |> Nat.le_of_not_lt
    have h0 : π k.castSucc = (collapseVal π k).castSucc :=
      Fin.ext (by rw [Fin.val_castSucc, hi]; omega)
    have h2 : π k.succ = (collapseVal π k).succ := Fin.ext (by rw [Fin.val_succ, hi]; omega)
    exact ⟨h0, h2⟩

/-- Collapse an adjacent violation pair at `k ∈ absViolations π` in `π : Equiv.Perm (Fin (m + 1))`
into a permutation `Equiv.Perm (Fin m)`. -/
def collapsePerm {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (k : Fin m)
    (hk : k ∈ absViolations π) : Equiv.Perm (Fin m) :=
  let i := collapseVal π k
  let π' := if collapseDown π k then Equiv.swap i.castSucc i.succ * π else π
  { toFun q := i.predAbove (π' (k.succ.succAbove q))
    invFun v := k.predAbove (π'.symm (i.succ.succAbove v))
    left_inv q := by
      dsimp only
      have hp1 : π' k.succ = i.succ := (collapse_pair_values hk).2
      have hne : π' (k.succ.succAbove q) ≠ i.succ := by
        rw [← hp1]; exact fun h ↦ Fin.succAbove_ne k.succ q (π'.injective h)
      rw [Fin.succ_succAbove_predAbove hne, Equiv.symm_apply_apply, predAbove_succ_succAbove]
    right_inv v := by
      dsimp only
      have hp1 : π' k.succ = i.succ := (collapse_pair_values hk).2
      have hne : π'.symm (i.succ.succAbove v) ≠ k.succ := by
        intro h; have h1 := congrArg π' h; rw [Equiv.apply_symm_apply, hp1] at h1
        exact Fin.succAbove_ne i.succ v h1
      rw [Fin.succ_succAbove_predAbove hne, Equiv.apply_symm_apply, predAbove_succ_succAbove] }

theorem collapsePerm_symm_collapseVal {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (k : Fin m)
    (hk : k ∈ absViolations π) :
    (collapsePerm π k hk).symm (collapseVal π k) = k := by
  have h0 := (collapse_pair_values hk).1
  set i := collapseVal π k
  set π' := if collapseDown π k then Equiv.swap i.castSucc i.succ * π else π
  change k.predAbove (π'.symm (i.succ.succAbove i)) = k
  have hi_eq : i.succ.succAbove i = i.castSucc :=
    Fin.succAbove_of_castSucc_lt i.succ i Fin.castSucc_lt_succ
  rw [hi_eq, ← h0, Equiv.symm_apply_apply, Fin.predAbove_castSucc_self]

theorem expandVal_collapse_eq {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (k : Fin m)
    (hk : k ∈ absViolations π) :
    expandVal (collapseVal π k) (collapseDown π k) (collapsePerm π k hk) = π := by
  set i := collapseVal π k
  set down := collapseDown π k
  set σ := collapsePerm π k hk
  set π' := if down then Equiv.swap i.castSucc i.succ * π else π
  have hpair0 : π' k.castSucc = i.castSucc := (collapse_pair_values hk).1
  have hpair1 : π' k.succ = i.succ := (collapse_pair_values hk).2
  have hp : σ.symm i = k := collapsePerm_symm_collapseVal π k hk
  have hπ' : expandVal i down σ = (if down then Equiv.swap i.castSucc i.succ * π' else π') := by
    ext x : 1
    refine k.succ.succAboveCases ?_ ?_ x
    · rw [← hp, expandVal_apply_succ_self, hp]
      cases down
      · simp [hpair1]
      · simp [Equiv.Perm.mul_apply, hpair1, Equiv.swap_apply_right]
    · intro q
      by_cases hq : q = k
      · rw [hq]
        have hkc : k.succ.succAbove k = k.castSucc :=
          Fin.succAbove_of_castSucc_lt k.succ k Fin.castSucc_lt_succ
        rw [hkc, ← hp, expandVal_apply_castSucc_self, hp]
        cases down
        · simp [hpair0]
        · simp [Equiv.Perm.mul_apply, hpair0, Equiv.swap_apply_left]
      · have hq' : q ≠ σ.symm i := by rwa [hp]
        have hleft : expandVal i down σ (k.succ.succAbove q) = i.succ.succAbove (σ q) := by
          conv_lhs => rw [← hp]
          exact expandVal_apply_succAbove_ne i down σ hq'
        have hσq : σ q = i.predAbove (π' (k.succ.succAbove q)) := rfl
        have hne : π' (k.succ.succAbove q) ≠ i.succ := by
          rw [← hpair1]; exact fun h ↦ Fin.succAbove_ne k.succ q (π'.injective h)
        have hmid : i.succ.succAbove (σ q) = π' (k.succ.succAbove q) := by
          rw [hσq, Fin.succ_succAbove_predAbove hne]
        rw [hleft, hmid]
        cases hdown : down
        · simp
        · have hne0 : π' (k.succ.succAbove q) ≠ i.castSucc := by
            rw [← hpair0]
            intro h
            have h1 : k.succ.succAbove k = k.castSucc :=
              Fin.succAbove_of_castSucc_lt k.succ k Fin.castSucc_lt_succ
            rw [← h1] at h
            exact hq (Fin.succAbove_right_injective (π'.injective h))
          simp only [↓reduceIte, Equiv.Perm.mul_apply]
          exact (Equiv.swap_apply_of_ne_of_ne hne0 hne).symm
  rw [hπ']
  cases hdown : down
  · simp [π', hdown]
  · simp [π', hdown, ← mul_assoc, Equiv.swap_mul_self]

theorem mem_absViolations_expandVal_self {m : ℕ} (i : Fin m) (down : Bool)
    (σ : Equiv.Perm (Fin m)) : σ.symm i ∈ absViolations (expandVal i down σ) := by
  rw [mem_absViolations_succ, expandVal_apply_castSucc_self, expandVal_apply_succ_self]
  cases down <;> simp [Fin.val_succ]

theorem mem_upViolations_expandVal_self {m : ℕ} (i : Fin m) (σ : Equiv.Perm (Fin m)) :
    σ.symm i ∈ upViolations (expandVal i false σ) := by
  rw [mem_upViolations_succ, expandVal_apply_castSucc_self, expandVal_apply_succ_self]
  simp [Fin.val_succ]

theorem collapseVal_expandVal {m : ℕ} (i : Fin m) (down : Bool) (σ : Equiv.Perm (Fin m)) :
    collapseVal (expandVal i down σ) (σ.symm i) = i := by
  ext
  rw [collapseVal_eq_min (mem_absViolations_expandVal_self i down σ),
    expandVal_apply_castSucc_self, expandVal_apply_succ_self]
  cases down <;> simp [Fin.val_castSucc, Fin.val_succ]

theorem collapseDown_expandVal {m : ℕ} (i : Fin m) (down : Bool) (σ : Equiv.Perm (Fin m)) :
    collapseDown (expandVal i down σ) (σ.symm i) = down := by
  simp only [collapseDown, expandVal_apply_castSucc_self, expandVal_apply_succ_self]
  cases down <;> simp [Fin.val_succ]

theorem collapsePerm_expandVal {m : ℕ} (i : Fin m) (down : Bool) (σ : Equiv.Perm (Fin m)) :
    collapsePerm (expandVal i down σ) (σ.symm i) (mem_absViolations_expandVal_self i down σ) =
      σ := by
  let π := expandVal i down σ
  let k := σ.symm i
  ext q : 1
  change (collapseVal π k).predAbove
    ((if collapseDown π k then Equiv.swap (collapseVal π k).castSucc (collapseVal π k).succ * π
      else π) (k.succ.succAbove q)) = σ q
  rw [collapseVal_expandVal, collapseDown_expandVal]
  by_cases hq : q = k
  · subst hq
    have hkc : k.succ.succAbove k = k.castSucc :=
      Fin.succAbove_of_castSucc_lt k.succ k Fin.castSucc_lt_succ
    rw [hkc]
    have h0 := expandVal_apply_castSucc_self i down σ
    change π k.castSucc = if down then i.succ else i.castSucc at h0
    have hσk : σ k = i := σ.apply_symm_apply i
    cases down
    · simp only [Bool.false_eq_true, ↓reduceIte, h0, Fin.predAbove_castSucc_self, hσk]
    · simp only [↓reduceIte, Equiv.Perm.mul_apply, h0, Equiv.swap_apply_right,
        Fin.predAbove_castSucc_self, hσk]
  · have hq' := expandVal_apply_succAbove_ne i down σ hq
    change π (k.succ.succAbove q) = i.succ.succAbove (σ q) at hq'
    have hne_succ : i.succ.succAbove (σ q) ≠ i.succ := Fin.succAbove_ne i.succ (σ q)
    have hσne : σ q ≠ i := fun h ↦ hq (σ.injective (h.trans (σ.apply_symm_apply i).symm))
    have hne_cast : i.succ.succAbove (σ q) ≠ i.castSucc := by
      have hci : i.succ.succAbove i = i.castSucc :=
        Fin.succAbove_of_castSucc_lt i.succ i Fin.castSucc_lt_succ
      intro h; exact hσne (Fin.succAbove_right_injective (h.trans hci.symm))
    cases down
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hq', predAbove_succ_succAbove]
    · simp only [↓reduceIte, Equiv.Perm.mul_apply]
      rw [hq', Equiv.swap_apply_of_ne_of_ne hne_cast hne_succ, predAbove_succ_succAbove]

/-! ### Difference and violation transfer for `expandVal` -/

theorem expandVal_pair_lt {m : ℕ} (i : Fin m) (down : Bool) (σ : Equiv.Perm (Fin m))
    {x : Fin m} (hlt : x.1 + 1 < (σ.symm i).1) :
    expandVal i down σ x.castSucc = i.succ.succAbove (σ x) ∧
      expandVal i down σ x.succ =
        i.succ.succAbove (σ ⟨x.1 + 1, by have := (σ.symm i).isLt; omega⟩) := by
  have hk := (σ.symm i).isLt
  have hx0 : x.castSucc = (σ.symm i).succ.succAbove x :=
    (succAbove_eq_of_lt_val (k := (σ.symm i).succ) (p := x)
      (by change x.1 < (σ.symm i).1 + 1; omega)).symm
  have hx1 : x.succ = (σ.symm i).succ.succAbove ⟨x.1 + 1, by omega⟩ :=
    (succAbove_eq_of_lt_val (k := (σ.symm i).succ) (p := ⟨x.1 + 1, by omega⟩)
      (by change x.1 + 1 < (σ.symm i).1 + 1; omega)).symm
  have hne0 : x ≠ σ.symm i := fun h ↦ by subst h; omega
  have hne1 : (⟨x.1 + 1, by omega⟩ : Fin m) ≠ σ.symm i := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only at hv; omega
  rw [hx0, hx1, expandVal_apply_succAbove_ne i down σ hne0,
    expandVal_apply_succAbove_ne i down σ hne1]
  exact ⟨rfl, rfl⟩

theorem expandVal_pair_pred {m : ℕ} (i : Fin m) (down : Bool) (σ : Equiv.Perm (Fin m))
    {x : Fin m} (hx1 : x.1 + 1 = (σ.symm i).1) :
    expandVal i down σ x.castSucc = i.succ.succAbove (σ x) ∧
      expandVal i down σ x.succ = if down then i.succ else i.castSucc := by
  have hx0 : x.castSucc = (σ.symm i).succ.succAbove x :=
    (succAbove_eq_of_lt_val (k := (σ.symm i).succ) (p := x)
      (by change x.1 < (σ.symm i).1 + 1; omega)).symm
  have hx_eq : x.succ = (σ.symm i).castSucc := Fin.ext (by simp [hx1])
  have hne : x ≠ σ.symm i := fun h ↦ by subst h; omega
  rw [hx0, expandVal_apply_succAbove_ne i down σ hne, hx_eq, expandVal_apply_castSucc_self]
  exact ⟨rfl, rfl⟩

theorem expandVal_pair_succ {m : ℕ} (i : Fin m) (down : Bool) (σ : Equiv.Perm (Fin m))
    {x : Fin m} (hx1 : x.1 = (σ.symm i).1 + 1) :
    expandVal i down σ x.castSucc = (if down then i.castSucc else i.succ) ∧
      expandVal i down σ x.succ = i.succ.succAbove (σ x) := by
  have hx0 : x.castSucc = (σ.symm i).succ := Fin.ext (by simp [hx1])
  have hx1' : x.succ = (σ.symm i).succ.succAbove x :=
    (succAbove_eq_of_le_val (k := (σ.symm i).succ) (p := x)
      (by change (σ.symm i).1 + 1 ≤ x.1; omega)).symm
  have hne : x ≠ σ.symm i := fun h ↦ by subst h; omega
  rw [hx0, expandVal_apply_succ_self, hx1', expandVal_apply_succAbove_ne i down σ hne]
  exact ⟨rfl, rfl⟩

theorem expandVal_pair_gt {m : ℕ} (i : Fin m) (down : Bool) (σ : Equiv.Perm (Fin m))
    {x : Fin m} (hgt : (σ.symm i).1 + 1 < x.1) :
    expandVal i down σ x.castSucc = i.succ.succAbove (σ ⟨x.1 - 1, by omega⟩) ∧
      expandVal i down σ x.succ = i.succ.succAbove (σ x) := by
  have hx0 : x.castSucc = (σ.symm i).succ.succAbove ⟨x.1 - 1, by omega⟩ := by
    rw [succAbove_eq_of_le_val (k := (σ.symm i).succ) (p := ⟨x.1 - 1, by omega⟩)
      (by change (σ.symm i).1 + 1 ≤ x.1 - 1; omega)]
    exact Fin.ext (by simp only [Fin.val_castSucc]; omega)
  have hx1' : x.succ = (σ.symm i).succ.succAbove x :=
    (succAbove_eq_of_le_val (k := (σ.symm i).succ) (p := x)
      (by change (σ.symm i).1 + 1 ≤ x.1; omega)).symm
  have hne0 : (⟨x.1 - 1, by omega⟩ : Fin m) ≠ σ.symm i := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only at hv; omega
  have hne1 : x ≠ σ.symm i := fun h ↦ by subst h; omega
  rw [hx0, hx1', expandVal_apply_succAbove_ne i down σ hne0,
    expandVal_apply_succAbove_ne i down σ hne1]
  exact ⟨rfl, rfl⟩

theorem succAbove_succ_eq_iff {m : ℕ} (i a b : Fin m) (ha : a ≠ i) (hb : b ≠ i) :
    (i.succ.succAbove b : ℕ) = (i.succ.succAbove a : ℕ) + 1 ↔ b.1 = a.1 + 1 := by
  have ha' : a.1 ≠ i.1 := fun h ↦ ha (Fin.ext h)
  have hb' : b.1 ≠ i.1 := fun h ↦ hb (Fin.ext h)
  rw [val_succAbove, val_succAbove, Fin.val_succ]
  split_ifs <;> omega

private lemma mem_upViolations_expandVal_false_ne {m : ℕ} (i : Fin m) (σ : Equiv.Perm (Fin m))
    {x : Fin m} {j : Fin (m - 1)} (hx : x ≠ σ.symm i)
    (hj : j.1 = if x.1 < (σ.symm i).1 then x.1 else x.1 - 1) :
    x ∈ upViolations (expandVal i false σ) ↔ j ∈ upViolations σ := by
  set p := σ.symm i
  have hp_val : σ p = i := σ.apply_symm_apply i
  have hxne : x.1 ≠ p.1 := fun h ↦ hx (Fin.ext h)
  rw [mem_upViolations_succ, mem_upViolations_val]
  rcases lt_or_gt_of_ne hxne with hxp | hxp
  · have hj_eq : j.1 = x.1 := by split_ifs at hj <;> omega
    by_cases hx1 : x.1 + 1 = p.1
    · obtain ⟨h0, h1⟩ := expandVal_pair_pred i false σ hx1
      rw [h0, h1]
      simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_castSucc]
      have hne' : (σ x).1 ≠ i.1 := fun h ↦
        hx (by rw [← σ.symm_apply_apply x]; exact congrArg σ.symm (Fin.ext h))
      have hp_fin : (⟨j.1 + 1, by omega⟩ : Fin m) = p := Fin.ext (by simp [hj_eq, hx1])
      have hx_fin : (⟨j.1, by omega⟩ : Fin m) = x := Fin.ext (by simp [hj_eq])
      rw [hp_fin, hx_fin, hp_val, val_succAbove, Fin.val_succ]
      split_ifs <;> omega
    · have hlt : x.1 + 1 < p.1 := by omega
      obtain ⟨h0, h1⟩ := expandVal_pair_lt i false σ hlt
      rw [h0, h1]
      have hne0 : σ x ≠ i := fun h ↦ hx (σ.injective (h.trans hp_val.symm))
      have hne1 : σ ⟨x.1 + 1, by omega⟩ ≠ i := fun h ↦ by
        have hv := congrArg Fin.val (congrArg σ.symm h)
        rw [Equiv.symm_apply_apply] at hv; dsimp only at hv; omega
      rw [succAbove_succ_eq_iff i (σ x) (σ ⟨x.1 + 1, by omega⟩) hne0 hne1]
      have hx_fin : (⟨j.1, by omega⟩ : Fin m) = x := Fin.ext (by simp [hj_eq])
      have hx1_fin : (⟨j.1 + 1, by omega⟩ : Fin m) = ⟨x.1 + 1, by omega⟩ :=
        Fin.ext (by simp [hj_eq])
      rw [hx_fin, hx1_fin]
  · have hj_eq : j.1 = x.1 - 1 := by split_ifs at hj <;> omega
    by_cases hx1 : x.1 = p.1 + 1
    · obtain ⟨h0, h1⟩ := expandVal_pair_succ i false σ hx1
      rw [h0, h1]
      simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_succ]
      have hne' : (σ x).1 ≠ i.1 := fun h ↦
        hx (by rw [← σ.symm_apply_apply x]; exact congrArg σ.symm (Fin.ext h))
      have hp_fin : (⟨j.1, by omega⟩ : Fin m) = p := Fin.ext (by simp [hj_eq, hx1])
      have hx_fin : (⟨j.1 + 1, by omega⟩ : Fin m) = x := Fin.ext (by simp [hj_eq]; omega)
      rw [hp_fin, hx_fin, hp_val, val_succAbove, Fin.val_succ]
      split_ifs <;> omega
    · have hgt : p.1 + 1 < x.1 := by omega
      obtain ⟨h0, h1⟩ := expandVal_pair_gt i false σ hgt
      rw [h0, h1]
      have hne0 : σ ⟨x.1 - 1, by omega⟩ ≠ i := fun h ↦ by
        have hv := congrArg Fin.val (congrArg σ.symm h)
        rw [Equiv.symm_apply_apply] at hv; dsimp only at hv; omega
      have hne1 : σ x ≠ i := fun h ↦ hx (σ.injective (h.trans hp_val.symm))
      rw [succAbove_succ_eq_iff i (σ ⟨x.1 - 1, by omega⟩) (σ x) hne0 hne1]
      have hx0_fin : (⟨j.1, by omega⟩ : Fin m) = ⟨x.1 - 1, by omega⟩ :=
        Fin.ext (by simp [hj_eq])
      have hx1_fin : (⟨j.1 + 1, by omega⟩ : Fin m) = x := Fin.ext (by simp [hj_eq]; omega)
      rw [hx0_fin, hx1_fin]

theorem mem_upViolations_expandVal_false {m : ℕ} (i : Fin m) (σ : Equiv.Perm (Fin m))
    (x : Fin m) :
    x ∈ upViolations (expandVal i false σ) ↔
      x = σ.symm i ∨
        ∃ j ∈ upViolations σ,
          x.1 = if j.1 < (σ.symm i).1 then j.1 else j.1 + 1 := by
  by_cases hx : x = σ.symm i
  · subst hx; exact iff_of_true (mem_upViolations_expandVal_self i σ) (Or.inl rfl)
  · have hxne : x.1 ≠ (σ.symm i).1 := fun h ↦ hx (Fin.ext h)
    let j0 : Fin (m - 1) := ⟨if x.1 < (σ.symm i).1 then x.1 else x.1 - 1, by
      have hxlt := x.isLt; have hplt := (σ.symm i).isLt; split_ifs <;> omega⟩
    rw [mem_upViolations_expandVal_false_ne i σ hx (j := j0) rfl]
    constructor
    · intro hj
      refine Or.inr ⟨j0, hj, ?_⟩
      dsimp only [j0]; split_ifs <;> omega
    · rintro (rfl | ⟨j, hj, hx_eq⟩)
      · exact (hx rfl).elim
      · have hj_eq : j0 = j := by
          ext; dsimp only [j0]; split_ifs at hx_eq <;> split_ifs <;> omega
        rwa [hj_eq]

/-! ### Proposition 1: `b(n) = (n - 1) * a_{1,1}(n - 1)` and recurrence for `a_{1,1}(n)` -/

private lemma singleUp_expandVal_mem {m : ℕ} {i : Fin m} {σ : Equiv.Perm (Fin m)}
    (hσ : AvoidsDiff 1 1 m σ) :
    upViolations (expandVal i false σ) = {σ.symm i} := by
  have hno := (avoidsDiff_one_one_iff_upViolations_empty σ).mp hσ
  ext x; rw [mem_upViolations_expandVal_false, hno, Finset.mem_singleton]; simp

private lemma singleUp_collapse_avoids {m : ℕ} {π : Equiv.Perm (Fin (m + 1))} {k : Fin m}
    (hset : upViolations π = {k}) :
    let hk : k ∈ absViolations π := by
      have hup : k ∈ upViolations π := by rw [hset]; exact Finset.mem_singleton_self k
      exact mem_absViolations_succ.mpr (Or.inl (mem_upViolations_succ.mp hup))
    AvoidsDiff 1 1 m (collapsePerm π k hk) ∧
      collapseVal π k = ⟨(π k.castSucc : ℕ), by
        have hup := mem_upViolations_succ.mp (by rw [hset]; exact Finset.mem_singleton_self k)
        have _ := (π k.succ).isLt; omega⟩ ∧
      collapseDown π k = false := by
  have hk_up : k ∈ upViolations π := by rw [hset]; exact Finset.mem_singleton_self k
  have hup := mem_upViolations_succ.mp hk_up
  have hk_abs : k ∈ absViolations π := mem_absViolations_succ.mpr (Or.inl hup)
  have hb := (π k.succ).isLt
  let i' : Fin m := ⟨(π k.castSucc : ℕ), by omega⟩
  have hi_eq : collapseVal π k = i' := by
    ext; rw [collapseVal_eq_min hk_abs]; dsimp only [i']; omega
  have hdown_eq : collapseDown π k = false := by
    simp only [collapseDown, decide_eq_false_iff_not, not_lt]; omega
  have hπ_eq : expandVal i' false (collapsePerm π k hk_abs) = π := by
    rw [← hi_eq, ← hdown_eq]; exact expandVal_collapse_eq π k hk_abs
  refine ⟨?_, hi_eq, hdown_eq⟩
  rw [avoidsDiff_one_one_iff_upViolations_empty, Finset.eq_empty_iff_forall_notMem]
  intro j hj
  set σ' := collapsePerm π k hk_abs
  let x : Fin m := if j.1 < (σ'.symm i').1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩
  have hx_up : x ∈ upViolations π := by
    rw [← hπ_eq, mem_upViolations_expandVal_false]
    refine Or.inr ⟨j, hj, ?_⟩
    dsimp only [x]; split_ifs <;> rfl
  have hxk : x = k := by rw [hset, Finset.mem_singleton] at hx_up; exact hx_up
  have hσ'p : σ'.symm i' = k := by rw [← hi_eq]; exact collapsePerm_symm_collapseVal π k hk_abs
  have hx_val : x.1 = if j.1 < k.1 then j.1 else j.1 + 1 := by
    dsimp only [x]; rw [hσ'p]; split_ifs <;> rfl
  have hkx := congrArg Fin.val hxk
  rw [hx_val] at hkx
  split_ifs at hkx <;> omega

/-- Exact evaluation `b(n) = (n - 1) * a_{1,1}(n - 1)` for `n ≥ 1` via the `f_i` value-expansion
bijection `expandVal i false σ`. -/
theorem countSingleUpViolation_eq (n : ℕ) (hn : 1 ≤ n) :
    countSingleUpViolation n = (n - 1) * countAvoidDiff 1 1 (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_cases hm0 : m = 0
  · subst hm0; simp
  have hm : 1 ≤ m := by omega
  rw [Nat.add_sub_cancel, countSingleUpViolation_def, countAvoidDiff_def]
  have hprod : m * (avoidDiffPerms 1 1 m).card =
      ((Finset.univ : Finset (Fin m)) ×ˢ avoidDiffPerms 1 1 m).card := by
    rw [Finset.card_product, Finset.card_fin]
  rw [hprod]
  symm
  refine Finset.card_nbij'
    (fun p : Fin m × Equiv.Perm (Fin m) ↦ expandVal p.1 false p.2)
    (fun π : Equiv.Perm (Fin (m + 1)) ↦
      if h : (upViolations π).card = 1 then
        let k := (Finset.card_eq_one.mp h).choose
        (⟨(π k.castSucc : ℕ), by
          have hk := mem_upViolations_succ.mp (by
            rw [(Finset.card_eq_one.mp h).choose_spec]; exact Finset.mem_singleton_self k)
          have hb := (π k.succ).isLt; omega⟩,
          collapsePerm π k (mem_absViolations_succ.mpr (Or.inl (mem_upViolations_succ.mp (by
            rw [(Finset.card_eq_one.mp h).choose_spec]; exact Finset.mem_singleton_self k)))))
      else (⟨0, hm⟩, Equiv.refl _)) ?_ ?_ ?_ ?_
  · rintro ⟨i, σ⟩ hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
      mem_avoidDiffPerms] at hp
    simp only [Finset.mem_coe, mem_singleUpViolationPerms, singleUp_expandVal_mem hp,
      Finset.card_singleton]
  · intro π hπ
    simp only [Finset.mem_coe, mem_singleUpViolationPerms] at hπ
    simp only [hπ, ↓reduceDIte, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
      mem_avoidDiffPerms]
    exact (singleUp_collapse_avoids (Finset.card_eq_one.mp hπ).choose_spec).1
  · rintro ⟨i, σ⟩ hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
      mem_avoidDiffPerms] at hp
    have hset := singleUp_expandVal_mem (i := i) hp
    have hcard1 : (upViolations (expandVal i false σ)).card = 1 := by
      rw [hset, Finset.card_singleton]
    simp only [hcard1, ↓reduceDIte]
    set k := (Finset.card_eq_one.mp hcard1).choose
    have hk_eq : k = σ.symm i := by
      have : k ∈ upViolations (expandVal i false σ) := by
        rw [(Finset.card_eq_one.mp hcard1).choose_spec]; exact Finset.mem_singleton_self k
      rwa [hset, Finset.mem_singleton] at this
    refine Prod.ext (Fin.ext ?_) (Equiv.ext fun q ↦ ?_)
    · change ((expandVal i false σ) k.castSucc : ℕ) = i.1
      rw [hk_eq, expandVal_apply_castSucc_self]; simp [Fin.val_castSucc]
    · have hk_abs : k ∈ absViolations (expandVal i false σ) := by
        rw [hk_eq]; exact mem_absViolations_expandVal_self i false σ
      change (collapsePerm (expandVal i false σ) k hk_abs) q = σ q
      have hsub : collapsePerm (expandVal i false σ) k hk_abs =
          collapsePerm (expandVal i false σ) (σ.symm i)
            (mem_absViolations_expandVal_self i false σ) := by congr 1
      rw [hsub, collapsePerm_expandVal]
  · intro π hπ
    simp only [Finset.mem_coe, mem_singleUpViolationPerms] at hπ
    simp only [hπ, ↓reduceDIte]
    set k := (Finset.card_eq_one.mp hπ).choose
    have hspec := singleUp_collapse_avoids (Finset.card_eq_one.mp hπ).choose_spec
    rw [← hspec.2.1, ← hspec.2.2]
    exact expandVal_collapse_eq π k _

/-- Proposition 1 (`main.tex:419-430`): linear recurrence `a_{1,1}(n) = (n - 1) a_{1,1}(n - 1) +
(n - 2) a_{1,1}(n - 2)` for all `n ≥ 2`. -/
theorem prop1_a11_recurrence (n : ℕ) (hn : 2 ≤ n) :
    countAvoidDiff 1 1 n =
      (n - 1) * countAvoidDiff 1 1 (n - 1) + (n - 2) * countAvoidDiff 1 1 (n - 2) := by
  rw [countAvoidDiff_one_one_recurrence_aux n hn, countSingleUpViolation_eq (n - 1) (by omega)]
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsub]

end Papers.arxiv_2211_02550
