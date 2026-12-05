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

public import Papers.arxiv_2212_07232.PermStats

/-!
# D-Permutations, Semiderangements, D-Cycles, Reversal Symmetry, and Lemma 3.2

This module formalizes the D-permutation carriers and structural theorems of Sections 1, 2.7, and
3.1 of Deb and Sokal (`arXiv:2212.07232v1`):

* `IsDPerm`, `DPerm n`, `DPermE n`, `DPermO n`, `DPermEO n`, `DCycle n`, `DPermPure n`: canonical
  subtype carriers over `Equiv.Perm (Fin (2 * n))`.
* `dperm_parities_of_cycle_type`: cycle classification on a
  D-permutation is determined for non-fixed points by the parities of `σ⁻¹(i)` and `i`.
* **Lemma 3.2** (`dperm_recantirec_tfae`, `dperm_isRecordAntirecord_oddIdx_iff_evenIdx`,
  `dperm_evenrar_eq_oddrar`, ): record-antirecords in a D-permutation
  occur exclusively in consecutive odd-even pairs `(2i - 1, 2i)`, implying the inclusion hierarchy
  `DCycle ⊆ DPermEO = DPermE ∩ DPermO ⊆ DPermE ∪ DPermO ⊆ DPermPure ⊆ DPerm` (eq. (3.1)).
* `dpermRev`, `dpermERevEquivO`: the reversal conjugation `σ ↦ R ∘ σ ∘ R` (`R(i) = 2n + 1 - i`) on
  `DPerm n` and its action on D-semiderangements.
* `dpermOddEquiv`, `antiDPermEvenEquiv`, `antiDPermOddEquiv` (§1 Remark, L921--937): canonical
  bijections reducing D-permutations of `[2n + 1]` and anti-D-permutations of `[2n + 2]` and
  `[2n + 1]` to `DPerm n`.
-/

namespace Papers.arxiv_2212_07232

open Equiv

public section

/-! ### D-permutations and anti-D-permutations -/

/-- A permutation `σ : Perm (Fin N)` is a **D-permutation** (§1, L860--863) if `i ≤ σ(i)` at every
odd 1-based position `i` and `σ(i) ≤ i` at every even 1-based position `i`. -/
def IsDPerm {N : ℕ} (σ : Perm (Fin N)) : Prop :=
  ∀ i : Fin N, (IsOddPos i → i ≤ σ i) ∧ (IsEvenPos i → σ i ≤ i)

theorem isDPerm_def {N : ℕ} (σ : Perm (Fin N)) :
    IsDPerm σ ↔ ∀ i : Fin N, (IsOddPos i → i ≤ σ i) ∧ (IsEvenPos i → σ i ≤ i) := by rfl

instance instDecidableIsDPerm {N : ℕ} (σ : Perm (Fin N)) : Decidable (IsDPerm σ) :=
  inferInstanceAs (Decidable (∀ i : Fin N, (IsOddPos i → i ≤ σ i) ∧ (IsEvenPos i → σ i ≤ i)))

/-- Equivalence between `IsDPerm` and absence of even excedances and odd anti-excedances
(L860--863), stated using `Perm.IsExcedanceAt` and `Perm.IsDeficiencyAt`. -/
theorem isDPerm_iff_no_even_exc_no_odd_def {N : ℕ} (σ : Perm (Fin N)) :
    IsDPerm σ ↔
      (∀ i : Fin N, IsEvenPos i → ¬ σ.IsExcedanceAt i) ∧
        (∀ i : Fin N, IsOddPos i → ¬ σ.IsDeficiencyAt i) := by
  simp only [isDPerm_def, Perm.isExcedanceAt_iff, Perm.isDeficiencyAt_iff, not_lt]
  exact ⟨fun h ↦ ⟨fun i he ↦ (h i).2 he, fun i ho ↦ (h i).1 ho⟩,
    fun ⟨he, ho⟩ i ↦ ⟨ho i, he i⟩⟩

/-- An **anti-D-permutation** (§1 Remark 2--3, L926--934): `σ(i) ≤ i` at odd 1-based positions and
`i ≤ σ(i)` at even 1-based positions. -/
def IsAntiDPerm {N : ℕ} (σ : Perm (Fin N)) : Prop :=
  ∀ i : Fin N, (IsOddPos i → σ i ≤ i) ∧ (IsEvenPos i → i ≤ σ i)

theorem isAntiDPerm_def {N : ℕ} (σ : Perm (Fin N)) :
    IsAntiDPerm σ ↔ ∀ i : Fin N, (IsOddPos i → σ i ≤ i) ∧ (IsEvenPos i → i ≤ σ i) := by rfl

instance instDecidableIsAntiDPerm {N : ℕ} (σ : Perm (Fin N)) : Decidable (IsAntiDPerm σ) :=
  inferInstanceAs (Decidable (∀ i : Fin N, (IsOddPos i → σ i ≤ i) ∧ (IsEvenPos i → i ≤ σ i)))

theorem isDPerm_one (N : ℕ) : IsDPerm (1 : Perm (Fin N)) :=
  fun _ ↦ ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

theorem isOddPos_of_lt_apply {N : ℕ} {σ : Perm (Fin N)} (hσ : IsDPerm σ) {i : Fin N}
    (hi : i < σ i) : IsOddPos i := by
  rcases isOddPos_or_isEvenPos i with ho | he
  · exact ho
  · exact absurd ((hσ i).2 he) (not_le.mpr hi)

theorem isEvenPos_of_apply_lt {N : ℕ} {σ : Perm (Fin N)} (hσ : IsDPerm σ) {i : Fin N}
    (hi : σ i < i) : IsEvenPos i := by
  rcases isOddPos_or_isEvenPos i with ho | he
  · exact absurd ((hσ i).1 ho) (not_le.mpr hi)
  · exact he

theorem isOddPos_symm_of_symm_lt {N : ℕ} {σ : Perm (Fin N)} (hσ : IsDPerm σ) {i : Fin N}
    (hi : σ.symm i < i) : IsOddPos (σ.symm i) :=
  isOddPos_of_lt_apply hσ (by simpa using hi)

theorem isEvenPos_symm_of_lt_symm {N : ℕ} {σ : Perm (Fin N)} (hσ : IsDPerm σ) {i : Fin N}
    (hi : i < σ.symm i) : IsEvenPos (σ.symm i) :=
  isEvenPos_of_apply_lt hσ (by simpa using hi)

/-- Equation (2.17) (, L1965--1975): in a D-permutation, the cycle type of a
non-fixed index `i` is completely determined by the 1-based parities of `σ⁻¹(i)` and `i`. -/
theorem dperm_parities_of_cycle_type {N : ℕ} {σ : Perm (Fin N)} (hσ : IsDPerm σ) (i : Fin N) :
    (IsCyclePeak σ i ↔ σ i ≠ i ∧ IsOddPos (σ.symm i) ∧ IsEvenPos i) ∧
    (IsCycleValley σ i ↔ σ i ≠ i ∧ IsEvenPos (σ.symm i) ∧ IsOddPos i) ∧
    (IsCycleDoubleRise σ i ↔ σ i ≠ i ∧ IsOddPos (σ.symm i) ∧ IsOddPos i) ∧
    (IsCycleDoubleFall σ i ↔ σ i ≠ i ∧ IsEvenPos (σ.symm i) ∧ IsEvenPos i) := by
  have hsymm_ne : σ.symm i ≠ i ↔ σ i ≠ i := by
    rw [ne_eq, Equiv.symm_apply_eq, eq_comm]
  simp only [isCyclePeak_iff, isCycleValley_iff, isCycleDoubleRise_iff, isCycleDoubleFall_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨h1, h2⟩
      exact ⟨ne_of_lt h2, isOddPos_symm_of_symm_lt hσ h1, isEvenPos_of_apply_lt hσ h2⟩
    · rintro ⟨hne, ho, he⟩
      have h1 : σ.symm i ≤ i := by simpa using (hσ (σ.symm i)).1 ho
      have h2 : σ i ≤ i := (hσ i).2 he
      exact ⟨lt_of_le_of_ne h1 (hsymm_ne.mpr hne), lt_of_le_of_ne h2 hne⟩
  · constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(ne_of_lt h2).symm, isEvenPos_symm_of_lt_symm hσ h1, isOddPos_of_lt_apply hσ h2⟩
    · rintro ⟨hne, he, ho⟩
      have h1 : i ≤ σ.symm i := by simpa using (hσ (σ.symm i)).2 he
      have h2 : i ≤ σ i := (hσ i).1 ho
      exact ⟨lt_of_le_of_ne h1 (hsymm_ne.mpr hne).symm, lt_of_le_of_ne h2 hne.symm⟩
  · constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(ne_of_lt h2).symm, isOddPos_symm_of_symm_lt hσ h1, isOddPos_of_lt_apply hσ h2⟩
    · rintro ⟨hne, ho1, ho2⟩
      have h1 : σ.symm i ≤ i := by simpa using (hσ (σ.symm i)).1 ho1
      have h2 : i ≤ σ i := (hσ i).1 ho2
      exact ⟨lt_of_le_of_ne h1 (hsymm_ne.mpr hne), lt_of_le_of_ne h2 hne.symm⟩
  · constructor
    · rintro ⟨h1, h2⟩
      exact ⟨ne_of_lt h2, isEvenPos_symm_of_lt_symm hσ h1, isEvenPos_of_apply_lt hσ h2⟩
    · rintro ⟨hne, he1, he2⟩
      have h1 : i ≤ σ.symm i := by simpa using (hσ (σ.symm i)).2 he1
      have h2 : σ i ≤ i := (hσ i).2 he2
      exact ⟨lt_of_le_of_ne h1 (hsymm_ne.mpr hne).symm, lt_of_le_of_ne h2 hne⟩

/-- Canonical carrier `DPerm n` (`\dperm_{2n}`) of D-permutations of `[2n]`. -/
abbrev DPerm (n : ℕ) : Type :=
  {σ : Perm (Fin (2 * n)) // IsDPerm σ}

/-- Predicate for an e-semiderangement (`\dperm^{\rm e}`): no fixed points at even 1-based
positions (§1, L864--870). -/
def IsESemiderangement {N : ℕ} (σ : Perm (Fin N)) : Prop :=
  ∀ i : Fin N, IsEvenPos i → σ i ≠ i

/-- Predicate for an o-semiderangement (`\dperm^{\rm o}`): no fixed points at odd 1-based
positions (§1, L864--870). -/
def IsOSemiderangement {N : ℕ} (σ : Perm (Fin N)) : Prop :=
  ∀ i : Fin N, IsOddPos i → σ i ≠ i

/-- Predicate for a derangement (`\dperm^{\rm eo}`): no fixed points anywhere (§1, L871--876). -/
def IsDerangementPerm {N : ℕ} (σ : Perm (Fin N)) : Prop :=
  ∀ i : Fin N, σ i ≠ i

/-- Predicate for a pure permutation (`\dperm^{\rm pure}`): no record-antirecord indices
(§3.1, L2769--2772). -/
def IsPurePerm {N : ℕ} (σ : Perm (Fin N)) : Prop :=
  ∀ i : Fin N, ¬ IsRecordAntirecord σ i

theorem isESemiderangement_def {N : ℕ} (σ : Perm (Fin N)) :
    IsESemiderangement σ ↔ ∀ i : Fin N, IsEvenPos i → σ i ≠ i := by rfl
theorem isOSemiderangement_def {N : ℕ} (σ : Perm (Fin N)) :
    IsOSemiderangement σ ↔ ∀ i : Fin N, IsOddPos i → σ i ≠ i := by rfl
theorem isDerangementPerm_def {N : ℕ} (σ : Perm (Fin N)) :
    IsDerangementPerm σ ↔ ∀ i : Fin N, σ i ≠ i := by rfl
theorem isPurePerm_def {N : ℕ} (σ : Perm (Fin N)) :
    IsPurePerm σ ↔ ∀ i : Fin N, ¬ IsRecordAntirecord σ i := by rfl

instance instDecidableIsESemiderangement {N : ℕ} (σ : Perm (Fin N)) :
    Decidable (IsESemiderangement σ) :=
  inferInstanceAs (Decidable (∀ i : Fin N, IsEvenPos i → σ i ≠ i))

instance instDecidableIsOSemiderangement {N : ℕ} (σ : Perm (Fin N)) :
    Decidable (IsOSemiderangement σ) :=
  inferInstanceAs (Decidable (∀ i : Fin N, IsOddPos i → σ i ≠ i))

instance instDecidableIsDerangementPerm {N : ℕ} (σ : Perm (Fin N)) :
    Decidable (IsDerangementPerm σ) :=
  inferInstanceAs (Decidable (∀ i : Fin N, σ i ≠ i))

instance instDecidableIsPurePerm {N : ℕ} (σ : Perm (Fin N)) : Decidable (IsPurePerm σ) :=
  inferInstanceAs (Decidable (∀ i : Fin N, ¬ IsRecordAntirecord σ i))

/-- Subclass `\dperm^{\rm e}_{2n}` of D-permutations with no even fixed points (§1, L864). -/
abbrev DPermE (n : ℕ) : Type := {σ : DPerm n // IsESemiderangement σ.1}
/-- Subclass `\dperm^{\rm o}_{2n}` of D-permutations with no odd fixed points (§1, L864). -/
abbrev DPermO (n : ℕ) : Type := {σ : DPerm n // IsOSemiderangement σ.1}
/-- Subclass `\dperm^{\rm eo}_{2n}` of derangement D-permutations (§1, L871). -/
abbrev DPermEO (n : ℕ) : Type := {σ : DPerm n // IsDerangementPerm σ.1}
/-- Subclass `\dcycle_{2n}` of D-cycles (`cyc(σ) = 1`, §1, L888). -/
abbrev DCycle (n : ℕ) : Type := {σ : DPerm n // cycCount σ.1 = 1}
/-- Subclass `\dperm^{\rm pure}_{2n}` of pure D-permutations (§3.1, L2769). -/
abbrev DPermPure (n : ℕ) : Type := {σ : DPerm n // IsPurePerm σ.1}

/-! ### Lemma 3.2 and the inclusion hierarchy (eq. (3.1)) -/

/-- **Lemma 3.2** (, L2745--2758): for `σ ∈ \dperm_{2n}` and
`i ∈ [n]` (`oddIdx i = 2i - 1`, `evenIdx i = 2i`), the four conditions
(a) `2i - 1` is a record-antirecord,
(b) `2i` is a record-antirecord,
(c) `σ` maps `{1, ..., 2i - 1}` and `{2i, ..., 2n}` into themselves, and
(d) `σ` maps `{1, ..., 2i - 2}`, `{2i - 1}`, `{2i}`, and `{2i + 1, ..., 2n}` into themselves
are all equivalent. -/
theorem dperm_recantirec_tfae {n : ℕ} (σ : DPerm n) (i : Fin n) :
    List.TFAE
      [IsRecordAntirecord σ.1 (oddIdx i),
       IsRecordAntirecord σ.1 (evenIdx i),
       (∀ j : Fin (2 * n), j ≤ oddIdx i → σ.1 j ≤ oddIdx i) ∧
         (∀ j : Fin (2 * n), evenIdx i ≤ j → evenIdx i ≤ σ.1 j),
       (∀ j : Fin (2 * n), j < oddIdx i → σ.1 j < oddIdx i) ∧
         σ.1 (oddIdx i) = oddIdx i ∧
         σ.1 (evenIdx i) = evenIdx i ∧
         (∀ j : Fin (2 * n), evenIdx i < j → evenIdx i < σ.1 j)] := by
  have hstep : ∀ j : Fin (2 * n), j ≤ oddIdx i ↔ j < evenIdx i := fun j ↦ by
    simp only [Fin.le_def, Fin.lt_def, val_oddIdx, val_evenIdx]; omega
  have hstep' : ∀ j : Fin (2 * n), oddIdx i < j ↔ evenIdx i ≤ j := fun j ↦ by
    simp only [Fin.le_def, Fin.lt_def, val_oddIdx, val_evenIdx]; omega
  tfae_have 1 → 3 := by
    rw [isRecordAntirecord_iff_mapsTo]
    rintro ⟨hlt, hfix, hgt⟩
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rcases lt_or_eq_of_le hj with h | rfl
      · exact le_of_lt (hlt j h)
      · exact le_of_eq hfix
    · exact (hstep' _).mp (hgt j ((hstep' j).mpr hj))
  tfae_have 2 → 3 := by
    rw [isRecordAntirecord_iff_mapsTo]
    rintro ⟨hlt, hfix, hgt⟩
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · exact (hstep _).mpr (hlt j ((hstep j).mp hj))
    · rcases lt_or_eq_of_le hj with h | rfl
      · exact le_of_lt (hgt j h)
      · exact le_of_eq hfix.symm
  tfae_have 3 → 4 := by
    rintro ⟨hleft, hright⟩
    have hfix_odd : σ.1 (oddIdx i) = oddIdx i :=
      le_antisymm (hleft (oddIdx i) le_rfl) ((σ.2 (oddIdx i)).1 (isOddPos_oddIdx i))
    have hfix_even : σ.1 (evenIdx i) = evenIdx i :=
      le_antisymm ((σ.2 (evenIdx i)).2 (isEvenPos_evenIdx i)) (hright (evenIdx i) le_rfl)
    refine ⟨fun j hj ↦ ?_, hfix_odd, hfix_even, fun j hj ↦ ?_⟩
    · exact lt_of_le_of_ne (hleft j (le_of_lt hj)) fun heq ↦
        ne_of_lt hj (σ.1.injective (heq.trans hfix_odd.symm))
    · exact lt_of_le_of_ne (hright j (le_of_lt hj)) fun heq ↦
        ne_of_lt hj (σ.1.injective (hfix_even.trans heq))
  tfae_have 4 → 1 := by
    rintro ⟨hlt, hfo, hfe, hgt⟩
    rw [isRecordAntirecord_iff_mapsTo]
    refine ⟨hlt, hfo, fun j hj ↦ ?_⟩
    have hj' : evenIdx i ≤ j := (hstep' j).mp hj
    rcases lt_or_eq_of_le hj' with hgt' | rfl
    · exact lt_trans (oddIdx_lt_evenIdx i) (hgt j hgt')
    · rw [hfe]; exact oddIdx_lt_evenIdx i
  tfae_have 4 → 2 := by
    rintro ⟨hlt, hfo, hfe, hgt⟩
    rw [isRecordAntirecord_iff_mapsTo]
    refine ⟨fun j hj ↦ ?_, hfe, hgt⟩
    have hj' : j ≤ oddIdx i := (hstep j).mpr hj
    rcases lt_or_eq_of_le hj' with hlt' | rfl
    · exact lt_trans (hlt j hlt') (oddIdx_lt_evenIdx i)
    · rw [hfo]; exact oddIdx_lt_evenIdx i
  tfae_finish

theorem dperm_isRecordAntirecord_oddIdx_iff_evenIdx {n : ℕ} (σ : DPerm n) (i : Fin n) :
    IsRecordAntirecord σ.1 (oddIdx i) ↔ IsRecordAntirecord σ.1 (evenIdx i) :=
  (dperm_recantirec_tfae σ i).out 1 2 rfl rfl

/-- In every `σ : DPerm n`, the number of even record-antirecords equals the number of odd
record-antirecords. -/
theorem dperm_evenrar_eq_oddrar {n : ℕ} (σ : DPerm n) :
    evenrar σ.1 = oddrar σ.1 := by
  rw [evenrar_def, oddrar_def]
  refine Finset.card_bij (fun x _ ↦ ⟨x.val - 1, by omega⟩) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isEvenPos_iff] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨k, hk⟩ := hx.2
    have hkn : k < n := by omega
    have hx_eq : x = evenIdx ⟨k, hkn⟩ := Fin.ext (by simp [hk])
    have hprev : (⟨x.val - 1, by omega⟩ : Fin (2 * n)) = oddIdx ⟨k, hkn⟩ :=
      Fin.ext (by simp [hk])
    rw [hprev]
    rw [hx_eq] at hx
    exact ⟨(dperm_isRecordAntirecord_oddIdx_iff_evenIdx σ ⟨k, hkn⟩).mpr hx.1,
      isOddPos_oddIdx ⟨k, hkn⟩⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isEvenPos_iff] at hx₁ hx₂
    obtain ⟨k₁, hk₁⟩ := hx₁.2
    obtain ⟨k₂, hk₂⟩ := hx₂.2
    have hval := congrArg Fin.val heq
    simp only at hval
    exact Fin.ext (by omega)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isOddPos_iff] at hy
    obtain ⟨k, hk⟩ := hy.2
    have hkn : k < n := by omega
    have hy_eq : y = oddIdx ⟨k, hkn⟩ := Fin.ext (by simp [hk]; ring)
    refine ⟨evenIdx ⟨k, hkn⟩, ?_, Fin.ext (by simp [hy_eq])⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hy_eq] at hy
    exact ⟨(dperm_isRecordAntirecord_oddIdx_iff_evenIdx σ ⟨k, hkn⟩).mp hy.1,
      isEvenPos_evenIdx ⟨k, hkn⟩⟩

/-- Inclusion hierarchy of eq. (3.1) (§3.1, L2776--2793). -/
theorem isDerangementPerm_iff_e_and_o {N : ℕ} (σ : Perm (Fin N)) :
    IsDerangementPerm σ ↔ IsESemiderangement σ ∧ IsOSemiderangement σ := by
  constructor
  · intro h
    exact ⟨fun i _ ↦ h i, fun i _ ↦ h i⟩
  · rintro ⟨he, ho⟩ i
    rcases isOddPos_or_isEvenPos i with h | h
    · exact ho i h
    · exact he i h

theorem isDerangementPerm_of_cycCount_eq_one {n : ℕ} {σ : Perm (Fin (2 * n))}
    (hcyc : cycCount σ = 1) : IsDerangementPerm σ := by
  rcases n with _ | n
  · intro i; exact i.elim0
  · intro i hfix
    rw [cycCount_def, fixCount_def] at hcyc
    by_cases h1 : σ = 1
    · subst h1
      have hf : (fixSet (1 : Perm (Fin (2 * (n + 1))))).card = 2 * (n + 1) := by
        have : fixSet (1 : Perm (Fin (2 * (n + 1)))) = Finset.univ := by ext x; simp
        rw [this, Finset.card_univ, Fintype.card_fin]
      omega
    · have hct_ne : σ.cycleType ≠ 0 := mt Perm.cycleType_eq_zero.mp h1
      have hct : 0 < σ.cycleType.card := Multiset.card_pos.mpr hct_ne
      have hfi : 0 < (fixSet σ).card :=
        Finset.card_pos.mpr ⟨i, (mem_fixSet σ i).mpr hfix⟩
      omega

theorem dperm_isPurePerm_of_isESemiderangement {n : ℕ} (σ : DPerm n)
    (he : IsESemiderangement σ.1) : IsPurePerm σ.1 := by
  intro x hrar
  rcases isOddPos_or_isEvenPos x with hx_odd | hx_even
  · obtain ⟨k, hk⟩ := (isOddPos_iff x).mp hx_odd
    have hkn : k < n := by omega
    have hx : x = oddIdx ⟨k, hkn⟩ := Fin.ext (by simp [hk]; ring)
    rw [hx, dperm_isRecordAntirecord_oddIdx_iff_evenIdx] at hrar
    exact he (evenIdx ⟨k, hkn⟩) (isEvenPos_evenIdx _) (apply_eq_of_isRecordAntirecord σ.1 hrar)
  · exact he x hx_even (apply_eq_of_isRecordAntirecord σ.1 hrar)

theorem dperm_isPurePerm_of_isOSemiderangement {n : ℕ} (σ : DPerm n)
    (ho : IsOSemiderangement σ.1) : IsPurePerm σ.1 := by
  intro x hrar
  rcases isOddPos_or_isEvenPos x with hx_odd | hx_even
  · exact ho x hx_odd (apply_eq_of_isRecordAntirecord σ.1 hrar)
  · obtain ⟨k, hk⟩ := (isEvenPos_iff x).mp hx_even
    have hkn : k < n := by omega
    have hx : x = evenIdx ⟨k, hkn⟩ := Fin.ext (by simp [hk])
    rw [hx, ← dperm_isRecordAntirecord_oddIdx_iff_evenIdx] at hrar
    exact ho (oddIdx ⟨k, hkn⟩) (isOddPos_oddIdx _) (apply_eq_of_isRecordAntirecord σ.1 hrar)

/-! ### Reversal involution `σ ↦ R ∘ σ ∘ R` (§1 Footnote 2 & §3.2) -/

/-- Reversal conjugation `σ ↦ R ∘ σ ∘ R` (`R(i) = 2n + 1 - i`, `Fin.revPerm`) on
`Perm (Fin (2 * n))` preserves `IsDPerm`. -/
theorem isDPerm_conj_revPerm {n : ℕ} {σ : Perm (Fin (2 * n))} (hσ : IsDPerm σ) :
    IsDPerm (Fin.revPerm * σ * Fin.revPerm) := by
  intro i
  simp only [Perm.mul_apply, Fin.revPerm_apply]
  constructor
  · intro ho
    have he : IsEvenPos i.rev := (isEvenPos_rev i).mpr ho
    simpa using Fin.rev_le_rev.mpr ((hσ i.rev).2 he)
  · intro he
    have ho : IsOddPos i.rev := (isOddPos_rev i).mpr he
    simpa using Fin.rev_le_rev.mpr ((hσ i.rev).1 ho)

/-- The reversal involution `dpermRev n : DPerm n ≃ DPerm n` (`σ ↦ R ∘ σ ∘ R`, L888--895). -/
def dpermRev (n : ℕ) : DPerm n ≃ DPerm n where
  toFun σ := ⟨Fin.revPerm * σ.1 * Fin.revPerm, isDPerm_conj_revPerm σ.2⟩
  invFun σ := ⟨Fin.revPerm * σ.1 * Fin.revPerm, isDPerm_conj_revPerm σ.2⟩
  left_inv σ := Subtype.ext (by ext i; simp)
  right_inv σ := Subtype.ext (by ext i; simp)

@[simp]
theorem dpermRev_apply_val {n : ℕ} (σ : DPerm n) (i : Fin (2 * n)) :
    (dpermRev n σ).1 i = (σ.1 i.rev).rev := by
  simp [dpermRev]

@[simp]
theorem dpermRev_symm {n : ℕ} : (dpermRev n).symm = dpermRev n := by rfl

/-- The reversal involution restricts to a bijection `DPermE n ≃ DPermO n` (§1 Footnote 2,
L891--895). -/
def dpermERevEquivO (n : ℕ) : DPermE n ≃ DPermO n where
  toFun σ := ⟨dpermRev n σ.1, fun i ho hfix ↦ by
    rw [dpermRev_apply_val, Fin.rev_eq_iff] at hfix
    exact σ.2 i.rev ((isEvenPos_rev i).mpr ho) hfix⟩
  invFun σ := ⟨dpermRev n σ.1, fun i he hfix ↦ by
    rw [dpermRev_apply_val, Fin.rev_eq_iff] at hfix
    exact σ.2 i.rev ((isOddPos_rev i).mpr he) hfix⟩
  left_inv σ := Subtype.ext ((dpermRev n).left_inv σ.1)
  right_inv σ := Subtype.ext ((dpermRev n).right_inv σ.1)

/-! ### Section 1 Remark (L921--937): Odd-length D-permutations and anti-D-permutations -/

/-- Permutations of `Fin (m + 1)` fixing `0` are canonically equivalent to `Perm (Fin m)` via
`Perm.decomposeFin`. -/
private def permFixZeroEquiv (m : ℕ) : {σ : Perm (Fin (m + 1)) // σ 0 = 0} ≃ Perm (Fin m) where
  toFun σ := (Perm.decomposeFin σ.1).2
  invFun τ := ⟨Perm.decomposeFin.symm (0, τ), Perm.decomposeFin_symm_apply_zero 0 τ⟩
  left_inv σ := by
    apply Subtype.ext
    dsimp only
    have h := Perm.decomposeFin.symm_apply_apply σ.1
    have hp : (Perm.decomposeFin σ.1).1 = 0 := by
      have h0 := congrArg (fun f : Perm (Fin (m + 1)) ↦ f 0) h
      rw [Perm.decomposeFin_symm_apply_zero, σ.2] at h0
      exact h0
    have hpair : (0, (Perm.decomposeFin σ.1).2) = Perm.decomposeFin σ.1 :=
      Prod.ext hp.symm rfl
    rw [hpair, h]
  right_inv τ := by
    dsimp only
    rw [Perm.decomposeFin.apply_symm_apply]

private theorem permFixZeroEquiv_symm_succ {m : ℕ} (τ : Perm (Fin m)) (j : Fin m) :
    ((permFixZeroEquiv m).symm τ).1 j.succ = (τ j).succ := by
  change (Perm.decomposeFin.symm (0, τ)) j.succ = (τ j).succ
  rw [Perm.decomposeFin_symm_apply_succ, swap_self, Equiv.refl_apply]

private theorem permFixZeroEquiv_apply_succ {m : ℕ}
    (σ : {σ : Perm (Fin (m + 1)) // σ 0 = 0}) (j : Fin m) :
    (permFixZeroEquiv m σ j).succ = σ.1 j.succ := by
  have h := congrArg (fun f : {σ : Perm (Fin (m + 1)) // σ 0 = 0} ↦ f.1 j.succ)
    ((permFixZeroEquiv m).symm_apply_apply σ)
  rwa [permFixZeroEquiv_symm_succ] at h

private def fixLastEquivFixZero (m : ℕ) :
    {σ : Perm (Fin (m + 1)) // σ (Fin.last m) = Fin.last m} ≃
      {σ : Perm (Fin (m + 1)) // σ 0 = 0} where
  toFun σ := ⟨Fin.revPerm * σ.1 * Fin.revPerm, by simp [Fin.rev_zero, σ.2]⟩
  invFun σ := ⟨Fin.revPerm * σ.1 * Fin.revPerm, by simp [Fin.rev_last, σ.2]⟩
  left_inv σ := Subtype.ext (by ext i; simp)
  right_inv σ := Subtype.ext (by ext i; simp)

private def permConjRevEquiv (m : ℕ) : Perm (Fin m) ≃ Perm (Fin m) where
  toFun τ := Fin.revPerm * τ * Fin.revPerm
  invFun τ := Fin.revPerm * τ * Fin.revPerm
  left_inv τ := by ext i; simp
  right_inv τ := by ext i; simp

/-- Permutations of `Fin (m + 1)` fixing `Fin.last m` are canonically equivalent to `Perm (Fin m)`
by conjugating `permFixZeroEquiv` with `Fin.revPerm`. -/
private def permFixLastEquiv (m : ℕ) :
    {σ : Perm (Fin (m + 1)) // σ (Fin.last m) = Fin.last m} ≃ Perm (Fin m) :=
  (fixLastEquivFixZero m).trans ((permFixZeroEquiv m).trans (permConjRevEquiv m))

private theorem permFixLastEquiv_symm_castSucc {m : ℕ} (τ : Perm (Fin m)) (j : Fin m) :
    ((permFixLastEquiv m).symm τ).1 j.castSucc = (τ j).castSucc := by
  simp only [permFixLastEquiv, Equiv.symm_trans_apply, fixLastEquivFixZero, permConjRevEquiv]
  simp only [Equiv.coe_fn_symm_mk, Perm.mul_apply, Fin.revPerm_apply, Fin.rev_castSucc]
  rw [permFixZeroEquiv_symm_succ]
  simp [Fin.rev_succ]

private theorem permFixLastEquiv_apply_castSucc {m : ℕ}
    (σ : {σ : Perm (Fin (m + 1)) // σ (Fin.last m) = Fin.last m}) (j : Fin m) :
    (permFixLastEquiv m σ j).castSucc = σ.1 j.castSucc := by
  have h := congrArg (fun f : {σ : Perm (Fin (m + 1)) // σ (Fin.last m) = Fin.last m} ↦
    f.1 j.castSucc) ((permFixLastEquiv m).symm_apply_apply σ)
  rwa [permFixLastEquiv_symm_castSucc] at h

/-- **Remark (1)** (§1, L924--925): in any D-permutation of `[2n + 1]`, `2n + 1` is a fixed point.
-/
theorem dperm_odd_fix_last {n : ℕ} {σ : Perm (Fin (2 * n + 1))} (hσ : IsDPerm σ) :
    σ (Fin.last (2 * n)) = Fin.last (2 * n) :=
  le_antisymm (Fin.le_last _)
    ((hσ (Fin.last (2 * n))).1 ((isOddPos_iff _).mpr ⟨n, by simp; ring⟩))

/-- **Remark (1)** (§1, L924--925): D-permutations of `[2n + 1]` are in canonical bijection with
`DPerm n`. -/
def dpermOddEquiv (n : ℕ) : {σ : Perm (Fin (2 * n + 1)) // IsDPerm σ} ≃ DPerm n where
  toFun σ := ⟨permFixLastEquiv (2 * n) ⟨σ.1, dperm_odd_fix_last σ.2⟩, fun j ↦ by
    have hj := σ.2 j.castSucc
    have hval := permFixLastEquiv_apply_castSucc ⟨σ.1, dperm_odd_fix_last σ.2⟩ j
    rw [← hval] at hj
    simpa only [isOddPos_iff, isEvenPos_iff, Fin.val_castSucc, Fin.castSucc_le_castSucc_iff]
      using hj⟩
  invFun τ := ⟨((permFixLastEquiv (2 * n)).symm τ.1).1, fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [((permFixLastEquiv (2 * n)).symm τ.1).2]
      exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    · rw [permFixLastEquiv_symm_castSucc]
      simpa only [isOddPos_iff, isEvenPos_iff, Fin.val_castSucc, Fin.castSucc_le_castSucc_iff]
        using τ.2 j⟩
  left_inv σ := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val
      ((permFixLastEquiv (2 * n)).symm_apply_apply ⟨σ.1, dperm_odd_fix_last σ.2⟩)
  right_inv τ := by
    apply Subtype.ext
    dsimp only
    exact (permFixLastEquiv (2 * n)).apply_symm_apply τ.1

/-- **Remark (3)** (§1, L931--934): in any anti-D-permutation of `[N + 1]`, `1` (`0 : Fin (N + 1)`)
is a fixed point. -/
theorem antiDPerm_fix_zero {N : ℕ} {σ : Perm (Fin (N + 1))} (hσ : IsAntiDPerm σ) : σ 0 = 0 :=
  le_antisymm ((hσ 0).1 ((isOddPos_iff 0).mpr ⟨0, rfl⟩)) (Fin.zero_le _)

/-- Deleting the fixed point `1` (`0 : Fin (N + 1)`) and shifting `{2, ..., N + 1}` to `{1, ..., N}`
identifies anti-D-permutations of `[N + 1]` with D-permutations of `[N]`. -/
def antiDPermEquivDPermPred (N : ℕ) :
    {σ : Perm (Fin (N + 1)) // IsAntiDPerm σ} ≃ {τ : Perm (Fin N) // IsDPerm τ} where
  toFun σ := ⟨permFixZeroEquiv N ⟨σ.1, antiDPerm_fix_zero σ.2⟩, fun j ↦ by
    have hj := σ.2 j.succ
    have hval := permFixZeroEquiv_apply_succ ⟨σ.1, antiDPerm_fix_zero σ.2⟩ j
    rw [← hval] at hj
    have hpar_o : IsOddPos j ↔ IsEvenPos j.succ := by
      simp [isOddPos_iff, isEvenPos_iff, Nat.even_iff, Nat.odd_iff]; omega
    have hpar_e : IsEvenPos j ↔ IsOddPos j.succ := by
      simp [isOddPos_iff, isEvenPos_iff, Nat.even_iff, Nat.odd_iff]; omega
    exact ⟨fun ho ↦ Fin.succ_le_succ_iff.mp (hj.2 (hpar_o.mp ho)),
      fun he ↦ Fin.succ_le_succ_iff.mp (hj.1 (hpar_e.mp he))⟩⟩
  invFun τ := ⟨((permFixZeroEquiv N).symm τ.1).1, fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [((permFixZeroEquiv N).symm τ.1).2]
      exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    · rw [permFixZeroEquiv_symm_succ]
      have hj := τ.2 j
      have hpar_o : IsOddPos j.succ ↔ IsEvenPos j := by
        simp [isOddPos_iff, isEvenPos_iff, Nat.even_iff, Nat.odd_iff]; omega
      have hpar_e : IsEvenPos j.succ ↔ IsOddPos j := by
        simp [isOddPos_iff, isEvenPos_iff, Nat.even_iff, Nat.odd_iff]; omega
      exact ⟨fun ho ↦ Fin.succ_le_succ_iff.mpr (hj.2 (hpar_o.mp ho)),
        fun he ↦ Fin.succ_le_succ_iff.mpr (hj.1 (hpar_e.mp he))⟩⟩
  left_inv σ := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val
      ((permFixZeroEquiv N).symm_apply_apply ⟨σ.1, antiDPerm_fix_zero σ.2⟩)
  right_inv τ := by
    apply Subtype.ext
    dsimp only
    exact (permFixZeroEquiv N).apply_symm_apply τ.1

/-- **Remark (3)** (§1, L931--934): anti-D-permutations of `[2n + 1]` are in canonical bijection
with `DPerm n`. -/
def antiDPermOddEquiv (n : ℕ) : {σ : Perm (Fin (2 * n + 1)) // IsAntiDPerm σ} ≃ DPerm n :=
  antiDPermEquivDPermPred (2 * n)

/-- **Remark (2)** (§1, L926--930): anti-D-permutations of `[2(n + 1)]` fix both `1` and `2n + 2`
and are in canonical bijection with `DPerm n`. -/
def antiDPermEvenEquiv (n : ℕ) :
    {σ : Perm (Fin (2 * (n + 1))) // IsAntiDPerm σ} ≃ DPerm n :=
  (antiDPermEquivDPermPred (2 * n + 1)).trans (dpermOddEquiv n)

end

end Papers.arxiv_2212_07232
