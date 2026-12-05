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

public import Papers.arxiv_2211_02550.Prop1Proof

/-!
# Combinatorial Recurrences for Proposition 2 (`b_{1,1}(n)`, `B(n)`, and `C(n)`)

This module formalizes the combinatorial parts of the proof of Proposition 2 from
`arXiv:2211.02550`:

- **Base counts**: boundary evaluations at $n = 0, 1$ for `countSingleAbsViolation`,
  `countLastPosAbsViolation`, and `countLastPairAbsViolation`.
- **Inverse correspondence for $C(n)$** (`countLastPosAbsViolation_eq_countLastPairAbsViolation`):
  inversion $\pi \mapsto \pi^{-1}$ maps permutations whose unique undirected violation sits at the
  final position pair $(n - 1, n)$ bijectively onto permutations whose unique undirected violation
  pairs the two largest values $\{n - 1, n\}$.
- **Lemmas 1 and 3** (`lemma1_abs_recurrence`, `lemma3_abs_recurrence`,
  `lemma3_abs_recurrence_pos`): insertion/removal of $n$ via `insertMax` yields the coupled
  recurrences linking $A(n)$, $B(n)$, and $C(n)$.

## Source correspondence

- `main.tex:435-465`: Auxiliary sets $A(n)$, $B(n)$, $C(n)$, the inversion bijection
  (`countLastPosAbsViolation_eq_countLastPairAbsViolation`), Lemma 1 (`lemma1_abs_recurrence`),
  and Lemma 3 (`lemma3_abs_recurrence`, `lemma3_abs_recurrence_pos`).
-/

public section

namespace Papers.arxiv_2211_02550

/-! ### Base counts and the inversion bijection for `C(n)` -/

@[simp]
theorem countSingleAbsViolation_zero : countSingleAbsViolation 0 = 0 := by
  rw [countSingleAbsViolation_def, singleAbsViolationPerms_def]
  have hempty : (Finset.univ.filter fun π : Equiv.Perm (Fin 0) ↦
      (absViolations π).card = 1) = ∅ := by ext π; simp [absViolations_def]
  rw [hempty, Finset.card_empty]

@[simp]
theorem countSingleAbsViolation_one : countSingleAbsViolation 1 = 0 := by
  rw [countSingleAbsViolation_def, singleAbsViolationPerms_def]
  have hempty : (Finset.univ.filter fun π : Equiv.Perm (Fin 1) ↦
      (absViolations π).card = 1) = ∅ := by ext π; simp [absViolations_def]
  rw [hempty, Finset.card_empty]

@[simp]
theorem countLastPosAbsViolation_zero : countLastPosAbsViolation 0 = 0 := by
  rw [countLastPosAbsViolation_def, lastPosAbsViolationPerms_def]; simp

@[simp]
theorem countLastPosAbsViolation_one : countLastPosAbsViolation 1 = 0 := by
  rw [countLastPosAbsViolation_def, lastPosAbsViolationPerms_def]; simp

@[simp]
theorem countLastPairAbsViolation_zero : countLastPairAbsViolation 0 = 0 := by
  rw [countLastPairAbsViolation_def, lastPairAbsViolationPerms_def]; simp [absViolations_def]

@[simp]
theorem countLastPairAbsViolation_one : countLastPairAbsViolation 1 = 0 := by
  rw [countLastPairAbsViolation_def, lastPairAbsViolationPerms_def]; simp [absViolations_def]

private def absPairMin {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin (n - 1)) : Fin (n - 1) :=
  ⟨min (min (π ⟨i.1, by omega⟩ : ℕ) (π ⟨i.1 + 1, by omega⟩ : ℕ)) (n - 2), by
    have hi := i.isLt; omega⟩

private lemma absPairMin_eq_min {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (hi : i ∈ absViolations π) :
    (absPairMin π i : ℕ) = min (π ⟨i.1, by omega⟩ : ℕ) (π ⟨i.1 + 1, by omega⟩ : ℕ) := by
  have h1 := mem_absViolations_val.mp hi
  have ha := (π ⟨i.1, by omega⟩).isLt
  have hb := (π ⟨i.1 + 1, by omega⟩).isLt
  simp only [absPairMin]; omega

private lemma absPairMin_inv_values {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (hi : i ∈ absViolations π) :
    let v := absPairMin π i
    (π⁻¹ ⟨v.1, by omega⟩ = ⟨i.1, by omega⟩ ∧
        π⁻¹ ⟨v.1 + 1, by omega⟩ = ⟨i.1 + 1, by omega⟩) ∨
      (π⁻¹ ⟨v.1, by omega⟩ = ⟨i.1 + 1, by omega⟩ ∧
        π⁻¹ ⟨v.1 + 1, by omega⟩ = ⟨i.1, by omega⟩) := by
  set v := absPairMin π i
  have hv := absPairMin_eq_min hi
  have h1 := mem_absViolations_val.mp hi
  have hmem :
      (π ⟨i.1, by omega⟩ : ℕ) = v.1 ∧ (π ⟨i.1 + 1, by omega⟩ : ℕ) = v.1 + 1 ∨
        (π ⟨i.1, by omega⟩ : ℕ) = v.1 + 1 ∧ (π ⟨i.1 + 1, by omega⟩ : ℕ) = v.1 := by omega
  rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine Or.inl ⟨?_, ?_⟩
    · have hfa : π ⟨i.1, by omega⟩ = ⟨v.1, by omega⟩ := Fin.ext ha
      rw [← hfa]; exact π.symm_apply_apply _
    · have hfb : π ⟨i.1 + 1, by omega⟩ = ⟨v.1 + 1, by omega⟩ := Fin.ext hb
      rw [← hfb]; exact π.symm_apply_apply _
  · refine Or.inr ⟨?_, ?_⟩
    · have hfb : π ⟨i.1 + 1, by omega⟩ = ⟨v.1, by omega⟩ := Fin.ext hb
      rw [← hfb]; exact π.symm_apply_apply _
    · have hfa : π ⟨i.1, by omega⟩ = ⟨v.1 + 1, by omega⟩ := Fin.ext ha
      rw [← hfa]; exact π.symm_apply_apply _

private lemma absPairMin_mem_inv {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (hi : i ∈ absViolations π) : absPairMin π i ∈ absViolations π⁻¹ := by
  rw [mem_absViolations_val]
  rcases absPairMin_inv_values hi with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    · rw [ha, hb]; dsimp only; omega

private lemma absPairMin_inv_absPairMin {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (hi : i ∈ absViolations π) : absPairMin π⁻¹ (absPairMin π i) = i := by
  have hv_mem := absPairMin_mem_inv hi
  ext; rw [absPairMin_eq_min hv_mem]
  rcases absPairMin_inv_values hi with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> · rw [ha, hb]; simp

private lemma card_absViolations_inv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (absViolations π⁻¹).card = (absViolations π).card := by
  symm
  refine Finset.card_nbij' (absPairMin π) (absPairMin π⁻¹) (fun _ hi ↦ absPairMin_mem_inv hi)
    (fun _ hv ↦ by simpa using absPairMin_mem_inv (π := π⁻¹) hv)
    (fun _ hi ↦ absPairMin_inv_absPairMin hi)
    (fun _ hv ↦ by simpa using absPairMin_inv_absPairMin (π := π⁻¹) hv)

private lemma mem_lastPos_iff_inv_mem_lastPair {n : ℕ} (π : Equiv.Perm (Fin n)) :
    π ∈ lastPosAbsViolationPerms n ↔ π⁻¹ ∈ lastPairAbsViolationPerms n := by
  rw [mem_lastPosAbsViolationPerms, mem_lastPairAbsViolationPerms]
  constructor
  · rintro ⟨hn, hset⟩
    have hcard : (absViolations π⁻¹).card = 1 := by
      rw [card_absViolations_inv, hset, Finset.card_singleton]
    let i₀ : Fin (n - 1) := ⟨n - 2, by omega⟩
    have hmem : i₀ ∈ absViolations π := by rw [hset]; exact Finset.mem_singleton_self i₀
    refine ⟨hcard, absPairMin π i₀, absPairMin_mem_inv hmem, ?_⟩
    rcases absPairMin_inv_values hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      · rw [ha, hb]; dsimp only [i₀]; omega
  · rintro ⟨hcard, v, hv_mem, hsum⟩
    have hn : 2 ≤ n := by have hvlt := v.isLt; omega
    refine ⟨hn, ?_⟩
    have hcardπ : (absViolations π).card = 1 := by rw [← card_absViolations_inv, hcard]
    have ha := (π⁻¹ ⟨v.1, by omega⟩).isLt
    have hb := (π⁻¹ ⟨v.1 + 1, by omega⟩).isLt
    have hne : (π⁻¹ ⟨v.1, by omega⟩ : ℕ) ≠ (π⁻¹ ⟨v.1 + 1, by omega⟩ : ℕ) := fun heq ↦ by
      have hfin : (⟨v.1, by omega⟩ : Fin n) = ⟨v.1 + 1, by omega⟩ := π⁻¹.injective (Fin.ext heq)
      have := congrArg Fin.val hfin; omega
    have hmin : min (π⁻¹ ⟨v.1, by omega⟩ : ℕ) (π⁻¹ ⟨v.1 + 1, by omega⟩ : ℕ) = n - 2 := by omega
    have hlast_mem : (⟨n - 2, by omega⟩ : Fin (n - 1)) ∈ absViolations π := by
      have hmem' := absPairMin_mem_inv (π := π⁻¹) hv_mem
      have heq : absPairMin π⁻¹ v = ⟨n - 2, by omega⟩ := by
        ext; rw [absPairMin_eq_min hv_mem, hmin]
      simpa [heq] using hmem'
    rcases Finset.card_eq_one.mp hcardπ with ⟨w, hw⟩
    have hw' : (⟨n - 2, by omega⟩ : Fin (n - 1)) = w :=
      Finset.mem_singleton.mp (hw ▸ hlast_mem)
    rw [hw, hw']

/-- Inverting permutations `π ↦ π⁻¹` shows that `C_pos(n)` (unique undirected violation at the
last adjacent position) and `C_pair(n)` (unique undirected violation between the two largest
values) have the same cardinality for every `n`. -/
theorem countLastPosAbsViolation_eq_countLastPairAbsViolation (n : ℕ) :
    countLastPosAbsViolation n = countLastPairAbsViolation n := by
  rw [countLastPosAbsViolation_def, countLastPairAbsViolation_def]
  refine Finset.card_nbij' (fun π ↦ π⁻¹) (fun π ↦ π⁻¹)
    (fun π hπ ↦ by simpa only [Finset.mem_coe] using (mem_lastPos_iff_inv_mem_lastPair π).mp hπ)
    (fun π hπ ↦ by
      simp only [Finset.mem_coe] at hπ ⊢
      rw [mem_lastPos_iff_inv_mem_lastPair, inv_inv]
      exact hπ)
    (fun _ _ ↦ inv_inv _) (fun _ _ ↦ inv_inv _)

/-! ### Undirected violation transfer under `insertMax` -/

private lemma mem_absViolations_insertMax_ne {m : ℕ} (k : Fin (m + 1)) (σ : Equiv.Perm (Fin m))
    {i : Fin m} {j : Fin (m - 1)} (hi0 : i.1 ≠ k.1) (hi1 : i.1 + 1 ≠ k.1)
    (hj : j.1 = if i.1 < k.1 then i.1 else i.1 - 1) :
    i ∈ absViolations (insertMax k σ) ↔ j ∈ absViolations σ := by
  rw [mem_absViolations_succ, mem_absViolations_val]
  rcases lt_or_gt_of_ne hi0 with hik | hik
  · obtain ⟨h0, h1⟩ := insertMax_pair_lt k σ (by omega : i.1 + 1 < k.1)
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

private lemma mem_absViolations_insertMax_aux {m : ℕ} (hm : 1 ≤ m) (k : Fin (m + 1))
    (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    i ∈ absViolations (insertMax k σ) ↔
      (i = σ.symm ⟨m - 1, by omega⟩ ∧
          (k = (σ.symm ⟨m - 1, by omega⟩).castSucc ∨
            k = (σ.symm ⟨m - 1, by omega⟩).succ)) ∨
        ∃ j ∈ absViolations σ, j.1 + 1 ≠ k.1 ∧
          i.1 = if j.1 + 1 < k.1 then j.1 else j.1 + 1 := by
  set p := σ.symm ⟨m - 1, by omega⟩
  have hp_val : (σ p : ℕ) = m - 1 := congrArg Fin.val (σ.apply_symm_apply ⟨m - 1, by omega⟩)
  by_cases hi0 : i.1 = k.1
  · rw [mem_absViolations_succ]
    obtain ⟨h0, h1⟩ := insertMax_pair_eq k σ hi0
    rw [h0, h1, Fin.val_castSucc, Fin.val_last]
    have hlt := (σ i).isLt
    constructor
    · intro hi
      have hσi : (σ i : ℕ) = m - 1 := by omega
      have hip : i = p := by rw [← σ.symm_apply_apply i]; exact congrArg σ.symm (Fin.ext hσi)
      exact Or.inl ⟨hip, Or.inl (Fin.ext (by rw [← hi0, hip, Fin.val_castSucc]))⟩
    · rintro (⟨rfl, _⟩ | ⟨j, _, _, hi_eq⟩)
      · rw [hp_val]; omega
      · split_ifs at hi_eq <;> omega
  · by_cases hi1 : i.1 + 1 = k.1
    · rw [mem_absViolations_succ]
      obtain ⟨h0, h1⟩ := insertMax_pair_succ_eq k σ hi1
      rw [h0, h1, Fin.val_castSucc, Fin.val_last]
      have hlt := (σ i).isLt
      constructor
      · intro hi
        have hσi : (σ i : ℕ) = m - 1 := by omega
        have hip : i = p := by rw [← σ.symm_apply_apply i]; exact congrArg σ.symm (Fin.ext hσi)
        exact Or.inl ⟨hip, Or.inr (Fin.ext (by rw [← hi1, hip, Fin.val_succ]))⟩
      · rintro (⟨rfl, _⟩ | ⟨j, _, _, hi_eq⟩)
        · rw [hp_val]; omega
        · split_ifs at hi_eq <;> omega
    · let j₀ : Fin (m - 1) := ⟨if i.1 < k.1 then i.1 else i.1 - 1, by
        have hilt := i.isLt; have hklt := k.isLt; split_ifs <;> omega⟩
      rw [mem_absViolations_insertMax_ne k σ hi0 hi1 (j := j₀) rfl]
      constructor
      · intro hj
        refine Or.inr ⟨j₀, hj, ?_, ?_⟩
        · dsimp only [j₀]; split_ifs <;> omega
        · dsimp only [j₀]; split_ifs <;> omega
      · rintro (⟨rfl, hk⟩ | ⟨j, hj, _, hi_eq⟩)
        · rcases hk with rfl | rfl
          · exact (hi0 (Fin.val_castSucc _)).elim
          · exact (hi1 (Fin.val_succ _)).elim
        · have hj_eq : j₀ = j := by
            ext; dsimp only [j₀]; split_ifs at hi_eq <;> split_ifs <;> omega
          rwa [hj_eq]

private lemma card_filter_insertMax {m : ℕ}
    (P : Equiv.Perm (Fin (m + 1)) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ σ : Equiv.Perm (Fin m),
        (Finset.univ.filter fun k : Fin (m + 1) ↦ P (insertMax k σ)).card := by
  let e := Equiv.ofBijective _ (insertMax_bijective (m := m))
  rw [Finset.card_filter,
    ← Fintype.sum_equiv e (fun p ↦ if P (insertMax p.1 p.2) then 1 else 0) _ (fun _ ↦ rfl),
    Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun σ _ ↦ (Finset.card_filter _ _).symm

/-! ### Lemmas 1 and 3: coupled recurrences for `A(n)`, `B(n)`, and `C(n)` -/

private lemma card_filter_absAvoid_insertMax {m : ℕ} (hm : 1 ≤ m) (σ : Equiv.Perm (Fin m)) :
    (Finset.univ.filter fun k : Fin (m + 1) ↦
        AvoidsAbsDiff 1 1 (m + 1) (insertMax k σ)).card =
      if σ ∈ avoidAbsDiffPerms 1 1 m then m - 1
      else if σ ∈ singleAbsViolationPerms m ∧ σ ∉ lastPairAbsViolationPerms m then 1 else 0 := by
  set p : Fin m := σ.symm ⟨m - 1, by omega⟩
  have hp_val : (σ p : ℕ) = m - 1 := congrArg Fin.val (σ.apply_symm_apply ⟨m - 1, by omega⟩)
  have hiff_k : ∀ k : Fin (m + 1),
      AvoidsAbsDiff 1 1 (m + 1) (insertMax k σ) ↔
        k ≠ p.castSucc ∧ k ≠ p.succ ∧ ∀ j ∈ absViolations σ, j.1 + 1 = k.1 := by
    intro k
    rw [avoidsAbsDiff_one_one_iff_absViolations_empty, Finset.eq_empty_iff_forall_notMem]
    simp only [mem_absViolations_insertMax_aux hm k σ, not_or, not_exists, not_and]
    constructor
    · intro h
      refine ⟨fun hkp ↦ ((h p).1 rfl).1 hkp, fun hkp ↦ ((h p).1 rfl).2 hkp, fun j hj ↦ ?_⟩
      by_contra hne
      have hklt := k.isLt
      let i : Fin m := if hlt : j.1 + 1 < k.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩
      have hi_eq : i.1 = if j.1 + 1 < k.1 then j.1 else j.1 + 1 := by
        dsimp only [i]; split_ifs <;> rfl
      exact (h i).2 j hj hne hi_eq
    · rintro ⟨hk0, hk1, hkill⟩ i
      exact ⟨fun _ ↦ ⟨hk0, hk1⟩, fun j hj hne _ ↦ hne (hkill j hj)⟩
  split_ifs with hA hB
  · have hno : absViolations σ = ∅ :=
      (avoidsAbsDiff_one_one_iff_absViolations_empty σ).mp (mem_avoidAbsDiffPerms.mp hA)
    have hne : p.castSucc ≠ p.succ := fun h ↦ by
      have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
    have hfilt : (Finset.univ.filter fun k : Fin (m + 1) ↦
        AvoidsAbsDiff 1 1 (m + 1) (insertMax k σ)) =
          (Finset.univ.erase p.castSucc).erase p.succ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        hiff_k k, hno, Finset.notMem_empty, IsEmpty.forall_iff, and_true]
      tauto
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    omega
  · rcases hB with ⟨hB1, hnotC⟩
    rcases Finset.card_eq_one.mp (mem_singleAbsViolationPerms.mp hB1) with ⟨j, hjset⟩
    have hj_mem : j ∈ absViolations σ := by rw [hjset]; exact Finset.mem_singleton_self j
    have hjv := mem_absViolations_val.mp hj_mem
    have hnot_sum : (σ ⟨j.1, by omega⟩ : ℕ) + (σ ⟨j.1 + 1, by omega⟩ : ℕ) ≠ 2 * m - 3 :=
      fun hsum ↦ hnotC (mem_lastPairAbsViolationPerms.mpr
        ⟨mem_singleAbsViolationPerms.mp hB1, ⟨j, hj_mem, hsum⟩⟩)
    let k0 : Fin (m + 1) := ⟨j.1 + 1, by omega⟩
    have hk0_ne0 : k0 ≠ p.castSucc := fun heq ↦ by
      have hval := congrArg Fin.val heq
      dsimp only [k0] at hval; rw [Fin.val_castSucc] at hval
      have hpj : (⟨j.1 + 1, by omega⟩ : Fin m) = p := Fin.ext hval
      have ha := (σ ⟨j.1, by omega⟩).isLt
      rw [hpj, hp_val] at hjv hnot_sum; omega
    have hk0_ne1 : k0 ≠ p.succ := fun heq ↦ by
      have hval := congrArg Fin.val heq
      dsimp only [k0] at hval; rw [Fin.val_succ] at hval
      have hpj : (⟨j.1, by omega⟩ : Fin m) = p := Fin.ext (Nat.succ.inj hval)
      have hb := (σ ⟨j.1 + 1, by omega⟩).isLt
      rw [hpj, hp_val] at hjv hnot_sum; omega
    have hfilt : (Finset.univ.filter fun k : Fin (m + 1) ↦
        AvoidsAbsDiff 1 1 (m + 1) (insertMax k σ)) = {k0} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hiff_k k,
        hjset, Finset.mem_singleton, forall_eq]
      exact ⟨fun ⟨_, _, hjk⟩ ↦ Fin.ext hjk.symm, by rintro rfl; exact ⟨hk0_ne0, hk0_ne1, rfl⟩⟩
    rw [hfilt, Finset.card_singleton]
  · have hempty : (Finset.univ.filter fun k : Fin (m + 1) ↦
        AvoidsAbsDiff 1 1 (m + 1) (insertMax k σ)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff_k k] at hk
      have h0 : (absViolations σ).card ≠ 0 := fun hc ↦
        hA (mem_avoidAbsDiffPerms.mpr ((avoidsAbsDiff_one_one_iff_absViolations_empty σ).mpr
          (Finset.card_eq_zero.mp hc)))
      by_cases h1 : (absViolations σ).card = 1
      · have hC : σ ∈ lastPairAbsViolationPerms m := by
          by_contra hnot; exact hB ⟨mem_singleAbsViolationPerms.mpr h1, hnot⟩
        rcases (mem_lastPairAbsViolationPerms.mp hC).2 with ⟨j, hj_mem, hsum⟩
        have ha := (σ ⟨j.1, by omega⟩).isLt; have hb := (σ ⟨j.1 + 1, by omega⟩).isLt
        have hjk : j.1 + 1 = k.1 := hk.2.2 j hj_mem
        rcases (by omega : (σ ⟨j.1, by omega⟩ : ℕ) = m - 1 ∨
            (σ ⟨j.1 + 1, by omega⟩ : ℕ) = m - 1) with h0m | h1m
        · have hpj : (⟨j.1, by omega⟩ : Fin m) = p := by
            rw [← σ.symm_apply_apply ⟨j.1, by omega⟩]; exact congrArg σ.symm (Fin.ext h0m)
          have hjp : j.1 = p.1 := congrArg Fin.val hpj
          exact hk.2.1 (Fin.ext (by rw [← hjk, hjp, Fin.val_succ]))
        · have hpj : (⟨j.1 + 1, by omega⟩ : Fin m) = p := by
            rw [← σ.symm_apply_apply ⟨j.1 + 1, by omega⟩]; exact congrArg σ.symm (Fin.ext h1m)
          have hjp : j.1 + 1 = p.1 := congrArg Fin.val hpj
          exact hk.1 (Fin.ext (by rw [← hjk, hjp, Fin.val_castSucc]))
      · obtain ⟨j1, hj1, j2, hj2, hjne⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (absViolations σ).card)
        have h1' := hk.2.2 j1 hj1; have h2' := hk.2.2 j2 hj2
        exact hjne (Fin.ext (by omega))
    rw [hempty, Finset.card_empty]

/-- Coupled recurrence linking `b_{1,1}(n)`, `B(n - 1)`, and `C(n - 1)` for `n ≥ 2`. -/
theorem lemma1_abs_recurrence (n : ℕ) (hn : 2 ≤ n) :
    (countAvoidAbsDiff 1 1 n : ℤ) =
      (n - 2 : ℤ) * countAvoidAbsDiff 1 1 (n - 1) + countSingleAbsViolation (n - 1) -
        countLastPosAbsViolation (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [countLastPosAbsViolation_eq_countLastPairAbsViolation]
  simp only [Nat.add_sub_cancel, countAvoidAbsDiff_def, countSingleAbsViolation_def,
    countLastPairAbsViolation_def]
  rw [avoidAbsDiffPerms_def, card_filter_insertMax (AvoidsAbsDiff 1 1 (m + 1))]
  have hsum :
      (∑ σ : Equiv.Perm (Fin m),
          (Finset.univ.filter fun k : Fin (m + 1) ↦
            AvoidsAbsDiff 1 1 (m + 1) (insertMax k σ)).card) =
        ∑ σ : Equiv.Perm (Fin m),
          (if σ ∈ avoidAbsDiffPerms 1 1 m then m - 1
            else if σ ∈ singleAbsViolationPerms m ∧ σ ∉ lastPairAbsViolationPerms m then 1
            else 0) :=
    Finset.sum_congr rfl fun σ _ ↦ card_filter_absAvoid_insertMax hm σ
  rw [hsum]
  have hsub : lastPairAbsViolationPerms m ⊆ singleAbsViolationPerms m := fun σ hC ↦
    mem_singleAbsViolationPerms.mpr (mem_lastPairAbsViolationPerms.mp hC).1
  have hdisj : Disjoint (avoidAbsDiffPerms 1 1 m)
      (singleAbsViolationPerms m \ lastPairAbsViolationPerms m) := by
    rw [Finset.disjoint_left]
    intro σ hA hBC
    have h0 := (avoidsAbsDiff_one_one_iff_absViolations_empty σ).mp (mem_avoidAbsDiffPerms.mp hA)
    have h1 := mem_singleAbsViolationPerms.mp (Finset.mem_sdiff.mp hBC).1
    rw [h0, Finset.card_empty] at h1; omega
  have hsplit : ∀ σ : Equiv.Perm (Fin m),
      (if σ ∈ avoidAbsDiffPerms 1 1 m then m - 1
        else if σ ∈ singleAbsViolationPerms m ∧ σ ∉ lastPairAbsViolationPerms m then 1 else 0) =
      (if σ ∈ avoidAbsDiffPerms 1 1 m then m - 1 else 0) +
        (if σ ∈ singleAbsViolationPerms m \ lastPairAbsViolationPerms m then 1 else 0) := by
    intro σ
    by_cases hA : σ ∈ avoidAbsDiffPerms 1 1 m
    · simp [hA, Finset.disjoint_left.mp hdisj hA]
    · simp [hA, Finset.mem_sdiff]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hsub]
  have hle : (lastPairAbsViolationPerms m).card ≤ (singleAbsViolationPerms m).card :=
    Finset.card_le_card hsub
  zify [hm, hle]
  ring

private lemma card_filter_lastPair_insertMax {m : ℕ} (hm : 1 ≤ m) (σ : Equiv.Perm (Fin m)) :
    (Finset.univ.filter fun k : Fin (m + 1) ↦
        insertMax k σ ∈ lastPairAbsViolationPerms (m + 1)).card =
      if σ ∈ avoidAbsDiffPerms 1 1 m then 2
      else if σ ∈ lastPairAbsViolationPerms m then 1 else 0 := by
  set p : Fin m := σ.symm ⟨m - 1, by omega⟩
  have hp_val : (σ p : ℕ) = m - 1 := congrArg Fin.val (σ.apply_symm_apply ⟨m - 1, by omega⟩)
  have hiff_k : ∀ k : Fin (m + 1),
      insertMax k σ ∈ lastPairAbsViolationPerms (m + 1) ↔
        (k = p.castSucc ∨ k = p.succ) ∧ ∀ j ∈ absViolations σ, j.1 + 1 = k.1 := by
    intro k
    rw [mem_lastPairAbsViolationPerms]
    constructor
    · rintro ⟨hcard, i, hi, hsum⟩
      have hlt_of_ne : ∀ x : Fin (m + 1), x ≠ k → (insertMax k σ x : ℕ) < m := fun x hxk ↦ by
        have hne' : insertMax k σ x ≠ Fin.last m := fun heq ↦
          hxk ((insertMax k σ).injective (heq.trans (insertMax_apply_self k σ).symm))
        have hlt := (insertMax k σ x).isLt
        have hne_val : (insertMax k σ x : ℕ) ≠ m := fun h ↦ hne' (Fin.ext h)
        omega
      have hmax : i.castSucc = k ∨ i.succ = k := by
        by_contra hne
        push Not at hne
        have hlt0 := hlt_of_ne i.castSucc hne.1
        have hlt1 := hlt_of_ne i.succ hne.2
        change (insertMax k σ i.castSucc : ℕ) + (insertMax k σ i.succ : ℕ) = 2 * (m + 1) - 3
          at hsum
        omega
      have hip_hk : i = p ∧ (k = p.castSucc ∨ k = p.succ) := by
        rcases (mem_absViolations_insertMax_aux hm k σ i).mp hi with h | ⟨j, _, _, hi_eq⟩
        · exact h
        · rcases hmax with h0 | h1
          · have : i.1 = k.1 := congrArg Fin.val h0; split_ifs at hi_eq <;> omega
          · have : i.1 + 1 = k.1 := congrArg Fin.val h1; split_ifs at hi_eq <;> omega
      refine ⟨hip_hk.2, fun j hj ↦ ?_⟩
      by_contra hne
      have hklt := k.isLt
      let i' : Fin m := if hlt : j.1 + 1 < k.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩
      have hi'_eq : i'.1 = if j.1 + 1 < k.1 then j.1 else j.1 + 1 := by
        dsimp only [i']; split_ifs <;> rfl
      have hi'_mem : i' ∈ absViolations (insertMax k σ) :=
        (mem_absViolations_insertMax_aux hm k σ i').mpr (Or.inr ⟨j, hj, hne, hi'_eq⟩)
      rcases Finset.card_eq_one.mp hcard with ⟨w, hw⟩
      have hii' : i' = i :=
        (Finset.mem_singleton.mp (hw ▸ hi'_mem)).trans (Finset.mem_singleton.mp (hw ▸ hi)).symm
      have hi'_val : i'.1 = p.1 := congrArg Fin.val (hip_hk.1 ▸ hii')
      rw [hi'_eq] at hi'_val
      rcases hip_hk.2 with h0 | h1
      · have hk_val : k.1 = p.1 := by rw [h0, Fin.val_castSucc]
        split_ifs at hi'_val <;> omega
      · have hk_val : k.1 = p.1 + 1 := by rw [h1, Fin.val_succ]
        split_ifs at hi'_val <;> omega
    · rintro ⟨hk, hkill⟩
      have hset : absViolations (insertMax k σ) = {p} := by
        ext i
        rw [mem_absViolations_insertMax_aux hm k σ i, Finset.mem_singleton]
        exact ⟨fun h ↦ h.elim (fun ⟨hp, _⟩ ↦ hp) (fun ⟨j, hj, hjk, _⟩ ↦ (hjk (hkill j hj)).elim),
          fun hp ↦ Or.inl ⟨hp, hk⟩⟩
      have hpmem : p ∈ absViolations (insertMax k σ) := by
        rw [hset]; exact Finset.mem_singleton_self p
      refine ⟨by rw [hset, Finset.card_singleton], p, hpmem, ?_⟩
      change (insertMax k σ p.castSucc : ℕ) + (insertMax k σ p.succ : ℕ) = 2 * (m + 1) - 3
      rcases hk with h0k | h1k
      · obtain ⟨h0, h1⟩ := insertMax_pair_eq k σ (i := p) (by rw [h0k, Fin.val_castSucc])
        rw [h0, h1, Fin.val_last, Fin.val_castSucc, hp_val]; omega
      · obtain ⟨h0, h1⟩ := insertMax_pair_succ_eq k σ (i := p) (by rw [h1k, Fin.val_succ])
        rw [h0, h1, Fin.val_last, Fin.val_castSucc, hp_val]; omega
  split_ifs with hA hC
  · have hno : absViolations σ = ∅ :=
      (avoidsAbsDiff_one_one_iff_absViolations_empty σ).mp (mem_avoidAbsDiffPerms.mp hA)
    have hne : p.castSucc ≠ p.succ := fun h ↦ by
      have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
    have hfilt : (Finset.univ.filter fun k : Fin (m + 1) ↦
        insertMax k σ ∈ lastPairAbsViolationPerms (m + 1)) = {p.castSucc, p.succ} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hiff_k k, hno, Finset.notMem_empty]
      tauto
    rw [hfilt, Finset.card_pair hne]
  · rcases mem_lastPairAbsViolationPerms.mp hC with ⟨hcard, j, hj_mem, hsum⟩
    have hjset : absViolations σ = {j} := by
      rcases Finset.card_eq_one.mp hcard with ⟨w, hw⟩
      have heq : j = w := Finset.mem_singleton.mp (hw ▸ hj_mem)
      rwa [← heq] at hw
    let k0 : Fin (m + 1) := ⟨j.1 + 1, by omega⟩
    have ha := (σ ⟨j.1, by omega⟩).isLt; have hb := (σ ⟨j.1 + 1, by omega⟩).isLt
    have hk0_mem : k0 = p.castSucc ∨ k0 = p.succ := by
      rcases (by omega : (σ ⟨j.1, by omega⟩ : ℕ) = m - 1 ∨
          (σ ⟨j.1 + 1, by omega⟩ : ℕ) = m - 1) with h0m | h1m
      · have hpj : (⟨j.1, by omega⟩ : Fin m) = p := by
          rw [← σ.symm_apply_apply ⟨j.1, by omega⟩]; exact congrArg σ.symm (Fin.ext h0m)
        have hjp : j.1 = p.1 := congrArg Fin.val hpj
        exact Or.inr (Fin.ext (by dsimp only [k0]; rw [hjp, Fin.val_succ]))
      · have hpj : (⟨j.1 + 1, by omega⟩ : Fin m) = p := by
          rw [← σ.symm_apply_apply ⟨j.1 + 1, by omega⟩]; exact congrArg σ.symm (Fin.ext h1m)
        have hjp : j.1 + 1 = p.1 := congrArg Fin.val hpj
        exact Or.inl (Fin.ext (by dsimp only [k0]; rw [hjp, Fin.val_castSucc]))
    have hfilt : (Finset.univ.filter fun k : Fin (m + 1) ↦
        insertMax k σ ∈ lastPairAbsViolationPerms (m + 1)) = {k0} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hiff_k k,
        hjset, Finset.mem_singleton, forall_eq]
      exact ⟨fun ⟨_, hjk⟩ ↦ Fin.ext hjk.symm, by rintro rfl; exact ⟨hk0_mem, rfl⟩⟩
    rw [hfilt, Finset.card_singleton]
  · have hempty : (Finset.univ.filter fun k : Fin (m + 1) ↦
        insertMax k σ ∈ lastPairAbsViolationPerms (m + 1)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff_k k] at hk
      have h0 : (absViolations σ).card ≠ 0 := fun hc ↦
        hA (mem_avoidAbsDiffPerms.mpr ((avoidsAbsDiff_one_one_iff_absViolations_empty σ).mpr
          (Finset.card_eq_zero.mp hc)))
      by_cases h1 : (absViolations σ).card = 1
      · rcases Finset.card_eq_one.mp h1 with ⟨j, hjset⟩
        have hj_mem : j ∈ absViolations σ := by rw [hjset]; exact Finset.mem_singleton_self j
        have hjv := mem_absViolations_val.mp hj_mem
        have hjk : j.1 + 1 = k.1 := hk.2 j hj_mem
        have hsum : (σ ⟨j.1, by omega⟩ : ℕ) + (σ ⟨j.1 + 1, by omega⟩ : ℕ) = 2 * m - 3 := by
          rcases hk.1 with h0k | h1k
          · have hpj : (⟨j.1 + 1, by omega⟩ : Fin m) = p :=
              Fin.ext (by dsimp only; rw [hjk, h0k, Fin.val_castSucc])
            have ha := (σ ⟨j.1, by omega⟩).isLt
            rw [hpj, hp_val] at hjv ⊢; omega
          · have hpj : (⟨j.1, by omega⟩ : Fin m) = p :=
              Fin.ext (Nat.succ.inj (hjk.trans ((congrArg Fin.val h1k).trans (Fin.val_succ p))))
            have hb := (σ ⟨j.1 + 1, by omega⟩).isLt
            rw [hpj, hp_val] at hjv ⊢; omega
        exact hC (mem_lastPairAbsViolationPerms.mpr ⟨h1, j, hj_mem, hsum⟩)
      · obtain ⟨j1, hj1, j2, hj2, hjne⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (absViolations σ).card)
        have h1' := hk.2 j1 hj1; have h2' := hk.2 j2 hj2
        exact hjne (Fin.ext (by omega))
    rw [hempty, Finset.card_empty]

/-- Coupled recurrence linking `C_pair(n)` to `A(n - 1)` and `C_pair(n - 1)` for `n ≥ 2`. -/
theorem lemma3_abs_recurrence (n : ℕ) (hn : 2 ≤ n) :
    countLastPairAbsViolation n =
      2 * countAvoidAbsDiff 1 1 (n - 1) + countLastPairAbsViolation (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  simp only [Nat.add_sub_cancel, countLastPairAbsViolation_def, countAvoidAbsDiff_def]
  have hfilt_eq :
      lastPairAbsViolationPerms (m + 1) =
        Finset.univ.filter (fun π ↦ π ∈ lastPairAbsViolationPerms (m + 1)) := by
    ext π; simp
  rw [hfilt_eq, card_filter_insertMax (fun π ↦ π ∈ lastPairAbsViolationPerms (m + 1))]
  have hsum :
      (∑ σ : Equiv.Perm (Fin m),
          (Finset.univ.filter fun k : Fin (m + 1) ↦
            insertMax k σ ∈ lastPairAbsViolationPerms (m + 1)).card) =
        ∑ σ : Equiv.Perm (Fin m),
          (if σ ∈ avoidAbsDiffPerms 1 1 m then 2
            else if σ ∈ lastPairAbsViolationPerms m then 1 else 0) :=
    Finset.sum_congr rfl fun σ _ ↦ card_filter_lastPair_insertMax hm σ
  rw [hsum]
  have hdisj : Disjoint (avoidAbsDiffPerms 1 1 m) (lastPairAbsViolationPerms m) := by
    rw [Finset.disjoint_left]
    intro σ hA hC
    have h0 := (avoidsAbsDiff_one_one_iff_absViolations_empty σ).mp (mem_avoidAbsDiffPerms.mp hA)
    have h1 := (mem_lastPairAbsViolationPerms.mp hC).1
    rw [h0, Finset.card_empty] at h1; omega
  have hsplit : ∀ σ : Equiv.Perm (Fin m),
      (if σ ∈ avoidAbsDiffPerms 1 1 m then 2
        else if σ ∈ lastPairAbsViolationPerms m then 1 else 0) =
      (if σ ∈ avoidAbsDiffPerms 1 1 m then 2 else 0) +
        (if σ ∈ lastPairAbsViolationPerms m then 1 else 0) := fun σ ↦ by
    by_cases hA : σ ∈ avoidAbsDiffPerms 1 1 m
    · simp [hA, Finset.disjoint_left.mp hdisj hA]
    · simp [hA]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, smul_eq_mul]
  ring

/-- Coupled recurrence linking `C_pos(n)` to `A(n - 1)` and `C_pos(n - 1)` for `n ≥ 2`. -/
theorem lemma3_abs_recurrence_pos (n : ℕ) (hn : 2 ≤ n) :
    countLastPosAbsViolation n =
      2 * countAvoidAbsDiff 1 1 (n - 1) + countLastPosAbsViolation (n - 1) := by
  rw [countLastPosAbsViolation_eq_countLastPairAbsViolation,
    countLastPosAbsViolation_eq_countLastPairAbsViolation]
  exact lemma3_abs_recurrence n hn

end Papers.arxiv_2211_02550
