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

public import Papers.arxiv_2212_07232.SecondBijection

/-!
# Second Master T-Fraction, Cycle-Valley-Minimum Identities, and Remark 2

This module formalizes Subsection 4.3, the cycle-valley-minimum
identities of Subsection 4.1.3, the reversal lemmas for `dpermRev`, and Subsection 7.5 (Step 5,
Theorem 4.10 and Remark 2) of Deb and Sokal (`arXiv:2212.07232v1`) under standard Lean axioms:

* **Cycle-partition, reversal, and cycle-valley-minimum identities**:
  `fixCount_eq_evenfix_add_oddfix`, `cycCount_dpermRev`, `erecCount_dpermRev`,
  `cycCount_eq_minval_add_fix`, `minval_add_nminval_eq_cval`, `ereccval_add_nrcval_eq_cval`, and
  `minval_add_nminval_eq_ereccval_add_nrcval`.
* **§4.3 & §7.5 Second master T-fraction**: `secondMasterAlpha`, `secondMasterDelta`,
  `secondMasterPoly_tFraction` (**Theorem 4.10**, ), and the
  cycle-peak variant `secondMasterPolyVariant`, `secondMasterPolyVariant_tFraction`, and
  `secondMasterPolyVariant_eq_secondMasterPoly` (**§7.5 Remark 2**, L11910--11919).
-/

namespace Papers.arxiv_2212_07232

open Combinatorics Equiv PowerSeries

public section

/-! ### Cycle-partition, reversal, and cycle-valley-minimum identities -/

private theorem prod_six_cycle_sets {N : ℕ} {R : Type*} [CommMonoid R] (σ : Perm (Fin N))
    (g : Fin N → R) :
    (∏ i : Fin N, g i) =
      (∏ i ∈ cvalSet σ, g i) * (∏ i ∈ cpeakSet σ, g i) * (∏ i ∈ cdfallSet σ, g i) *
      (∏ i ∈ cdriseSet σ, g i) * (∏ i ∈ evenFixSet σ, g i) *
      (∏ i ∈ oddFixSet σ, g i) := by
  let S₁ := cvalSet σ ∪ cpeakSet σ
  let S₂ := S₁ ∪ cdfallSet σ
  let S₃ := S₂ ∪ cdriseSet σ
  let S₄ := S₃ ∪ evenFixSet σ
  have hd1 : Disjoint (cvalSet σ) (cpeakSet σ) := Finset.disjoint_left.mpr fun i h1 h2 ↦
    lt_asymm ((isCycleValley_iff σ i).mp ((mem_cvalSet σ i).mp h1)).2
      ((isCyclePeak_iff σ i).mp ((mem_cpeakSet σ i).mp h2)).2
  have hd2 : Disjoint S₁ (cdfallSet σ) := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    have hf := (isCycleDoubleFall_iff σ i).mp ((mem_cdfallSet σ i).mp h2)
    rcases Finset.mem_union.mp h1 with hv | hp
    · exact lt_asymm ((isCycleValley_iff σ i).mp ((mem_cvalSet σ i).mp hv)).2 hf.2
    · exact lt_asymm ((isCyclePeak_iff σ i).mp ((mem_cpeakSet σ i).mp hp)).1 hf.1
  have hd3 : Disjoint S₂ (cdriseSet σ) := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    have hr := (isCycleDoubleRise_iff σ i).mp ((mem_cdriseSet σ i).mp h2)
    rcases Finset.mem_union.mp h1 with h12 | hf
    · rcases Finset.mem_union.mp h12 with hv | hp
      · exact lt_asymm hr.1 ((isCycleValley_iff σ i).mp ((mem_cvalSet σ i).mp hv)).1
      · exact lt_asymm ((isCyclePeak_iff σ i).mp ((mem_cpeakSet σ i).mp hp)).2 hr.2
    · exact lt_asymm hr.1 ((isCycleDoubleFall_iff σ i).mp ((mem_cdfallSet σ i).mp hf)).1
  have hd4 : Disjoint S₃ (evenFixSet σ) := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    have hfix := ((mem_evenFixSet σ i).mp h2).1
    rcases Finset.mem_union.mp h1 with h123 | hr
    · rcases Finset.mem_union.mp h123 with h12 | hf
      · rcases Finset.mem_union.mp h12 with hv | hp
        · exact ne_of_gt ((isCycleValley_iff σ i).mp ((mem_cvalSet σ i).mp hv)).2 hfix
        · exact ne_of_lt ((isCyclePeak_iff σ i).mp ((mem_cpeakSet σ i).mp hp)).2 hfix
      · exact ne_of_lt ((isCycleDoubleFall_iff σ i).mp ((mem_cdfallSet σ i).mp hf)).2 hfix
    · exact ne_of_gt ((isCycleDoubleRise_iff σ i).mp ((mem_cdriseSet σ i).mp hr)).2 hfix
  have hd5 : Disjoint S₄ (oddFixSet σ) := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    obtain ⟨hfix, ho⟩ := (mem_oddFixSet σ i).mp h2
    rcases Finset.mem_union.mp h1 with h1234 | he
    · rcases Finset.mem_union.mp h1234 with h123 | hr
      · rcases Finset.mem_union.mp h123 with h12 | hf
        · rcases Finset.mem_union.mp h12 with hv | hp
          · exact ne_of_gt ((isCycleValley_iff σ i).mp ((mem_cvalSet σ i).mp hv)).2 hfix
          · exact ne_of_lt ((isCyclePeak_iff σ i).mp ((mem_cpeakSet σ i).mp hp)).2 hfix
        · exact ne_of_lt ((isCycleDoubleFall_iff σ i).mp ((mem_cdfallSet σ i).mp hf)).2 hfix
      · exact ne_of_gt ((isCycleDoubleRise_iff σ i).mp ((mem_cdriseSet σ i).mp hr)).2 hfix
    · exact not_isOddPos_and_isEvenPos i ⟨ho, ((mem_evenFixSet σ i).mp he).2⟩
  have huniv : (Finset.univ : Finset (Fin N)) = S₄ ∪ oddFixSet σ := by
    ext i
    simp only [S₄, S₃, S₂, S₁, Finset.mem_univ, Finset.mem_union, mem_cvalSet, mem_cpeakSet,
      mem_cdfallSet, mem_cdriseSet, mem_evenFixSet, mem_oddFixSet, isCycleValley_iff,
      isCyclePeak_iff, isCycleDoubleFall_iff, isCycleDoubleRise_iff, true_iff]
    rcases lt_trichotomy (σ i) i with hlt | heq | hgt
    · rcases lt_trichotomy (σ.symm i) i with hs1 | hs2 | hs3
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hs1, hlt⟩))))
      · exact absurd (by simpa using congrArg σ hs2 : i = σ i).symm (ne_of_lt hlt)
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hs3, hlt⟩)))
    · exact (isOddPos_or_isEvenPos i).elim (fun ho ↦ Or.inr ⟨heq, ho⟩)
        fun he ↦ Or.inl (Or.inr ⟨heq, he⟩)
    · rcases lt_trichotomy (σ.symm i) i with hs1 | hs2 | hs3
      · exact Or.inl (Or.inl (Or.inr ⟨hs1, hgt⟩))
      · exact absurd (by simpa using congrArg σ hs2 : i = σ i) (ne_of_lt hgt)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hs3, hgt⟩))))
  rw [huniv, Finset.prod_union hd5, Finset.prod_union hd4, Finset.prod_union hd3,
    Finset.prod_union hd2, Finset.prod_union hd1]

/-- Parity decomposition of fixed points: `fixCount σ = evenfix σ + oddfix σ`. -/
theorem fixCount_eq_evenfix_add_oddfix {N : ℕ} (σ : Perm (Fin N)) :
    fixCount σ = evenfix σ + oddfix σ := by
  rw [fixCount_def, evenfix_def, oddfix_def,
    ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i h1 h2 ↦
      not_isOddPos_and_isEvenPos i ⟨((mem_oddFixSet σ i).mp h2).2,
        ((mem_evenFixSet σ i).mp h1).2⟩)]
  refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
  simp only [Finset.mem_union, mem_fixSet, mem_evenFixSet, mem_oddFixSet]
  exact ⟨fun h ↦ (isOddPos_or_isEvenPos i).elim (fun ho ↦ Or.inr ⟨h, ho⟩)
    fun he ↦ Or.inl ⟨h, he⟩, fun h ↦ h.elim And.left And.left⟩

private theorem revPerm_inv_eq {N : ℕ} : (Fin.revPerm : Perm (Fin N))⁻¹ = Fin.revPerm :=
  inv_eq_of_mul_eq_one_right (Perm.ext fun i ↦ by simp)

private theorem cycCount_conj_revPerm {N : ℕ} (σ : Perm (Fin N)) :
    cycCount (Fin.revPerm * σ * Fin.revPerm) = cycCount σ := by
  rw [cycCount_def, cycCount_def]
  have hct : (Fin.revPerm * σ * Fin.revPerm).cycleType = σ.cycleType := by
    conv_lhs => rw [← revPerm_inv_eq]
    exact Perm.cycleType_conj
  have hfix : fixCount (Fin.revPerm * σ * Fin.revPerm) = fixCount σ := by
    rw [fixCount_def, fixCount_def]
    refine Finset.card_bij (fun i _ ↦ i.rev) (fun i hi ↦ ?_)
      (fun i₁ _ i₂ _ h ↦ Fin.rev_injective h) fun j hj ↦ ⟨j.rev, ?_, Fin.rev_rev j⟩
    · rw [mem_fixSet] at hi ⊢; simpa [Perm.mul_apply, Fin.rev_eq_iff] using hi
    · rw [mem_fixSet] at hj ⊢; simp [Perm.mul_apply, hj]
  rw [hct, hfix]

/-- Reversal conjugation `dpermRev` preserves total cycle count `cycCount`. -/
theorem cycCount_dpermRev {n : ℕ} (σ : DPerm n) :
    cycCount (dpermRev n σ).1 = cycCount σ.1 := by
  have h : (dpermRev n σ).1 = Fin.revPerm * σ.1 * Fin.revPerm :=
    Perm.ext fun i ↦ by simp [dpermRev_apply_val]
  rw [h]; exact cycCount_conj_revPerm σ.1

/-- Reversal conjugation `dpermRev` sends exclusive antirecords of `σ` to exclusive records of
`dpermRev n σ` (Appendix A, L12158--12160). -/
theorem erecCount_dpermRev {n : ℕ} (σ : DPerm n) :
    erecCount (dpermRev n σ).1 = earecCount σ.1 := by
  have hrec : ∀ i : Fin (2 * n),
      IsRecord (dpermRev n σ).1 i ↔ IsAntirecord σ.1 i.rev := fun i ↦ by
    rw [isRecord_iff, isAntirecord_iff]
    refine ⟨fun h k hk ↦ ?_, fun h j hj ↦ ?_⟩
    · have hj : k.rev < i := by simpa using Fin.rev_lt_rev.mpr hk
      simpa [dpermRev_apply_val, Fin.rev_lt_rev] using h k.rev hj
    · simpa [dpermRev_apply_val, Fin.rev_lt_rev] using h j.rev (Fin.rev_lt_rev.mpr hj)
  have harec : ∀ i : Fin (2 * n),
      IsAntirecord (dpermRev n σ).1 i ↔ IsRecord σ.1 i.rev := fun i ↦ by
    rw [isAntirecord_iff, isRecord_iff]
    refine ⟨fun h k hk ↦ ?_, fun h j hj ↦ ?_⟩
    · have hj : i < k.rev := by simpa using Fin.rev_lt_rev.mpr hk
      simpa [dpermRev_apply_val, Fin.rev_lt_rev] using h k.rev hj
    · simpa [dpermRev_apply_val, Fin.rev_lt_rev] using h j.rev (Fin.rev_lt_rev.mpr hj)
  rw [erecCount_def, earecCount_def]
  refine Finset.card_bij (fun i _ ↦ i.rev) (fun i hi ↦ ?_)
    (fun i₁ _ i₂ _ h ↦ Fin.rev_injective h) fun k hk ↦ ⟨k.rev, ?_, Fin.rev_rev k⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isExclRecord_iff,
      isExclAntirecord_iff] at hi ⊢
    exact ⟨(hrec i).mp hi.1, fun hr ↦ hi.2 ((harec i).mpr hr)⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isExclRecord_iff,
      isExclAntirecord_iff] at hk ⊢
    exact ⟨(hrec k.rev).mpr (by simpa using hk.1),
      fun ha ↦ hk.2 (by simpa using (harec k.rev).mp ha)⟩

/-- Cycle-valley-minimum decomposition `cyc(σ) = minval(σ) + evennrfix(σ) + oddnrfix(σ) +
evenrar(σ) + oddrar(σ)` (§4.1.3, L4569--4610). -/
theorem cycCount_eq_minval_add_fix {N : ℕ} (σ : Perm (Fin N)) :
    cycCount σ = minval σ + evennrfix σ + oddnrfix σ + evenrar σ + oddrar σ := by
  let τ : Perm (Fin N) := MulAut.conj Fin.revPerm σ
  have hτ_eq : τ = Fin.revPerm * σ * Fin.revPerm := by
    simp [τ, MulAut.conj_apply, revPerm_inv_eq]
  have hct_max : ∀ π : Perm (Fin N), π.cycleType.card = maxpeak π := fun π ↦ by
    have h1 := cycCount_eq_maxpeak_add_fix π
    have h2 := fixCount_eq_evenfix_add_oddfix π
    rw [cycCount_def] at h1; omega
  have hmax_min : maxpeak τ = minval σ := by
    classical
    rw [maxpeak_def, minval_def]
    have hiff : ∀ i : Fin N, IsCyclePeakMax τ i ↔ IsCycleValleyMin σ i.rev := fun i ↦ by
      have hτi : τ i = (σ i.rev).rev := by simp [hτ_eq, Perm.mul_apply]
      have hτs : τ.symm i = (σ.symm i.rev).rev := by
        apply τ.injective; rw [τ.apply_symm_apply, hτ_eq]; simp [Perm.mul_apply]
      have hsc : ∀ j : Fin N, τ.SameCycle i j ↔ σ.SameCycle i.rev j.rev := fun j ↦ by
        refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
        · have hpow := congrArg (fun f : Perm (Fin N) ↦ (f i).rev)
            (map_zpow (MulAut.conj Fin.revPerm) σ k)
          rw [hk] at hpow
          simpa [τ, MulAut.conj_apply, revPerm_inv_eq, Perm.mul_apply] using hpow
        · have hpow := congrArg (fun f : Perm (Fin N) ↦ f i)
            (map_zpow (MulAut.conj Fin.revPerm) σ k)
          simpa [τ, MulAut.conj_apply, revPerm_inv_eq, Perm.mul_apply, hk] using hpow.symm
      rw [isCyclePeakMax_iff, isCycleValleyMin_iff, isCyclePeak_iff, isCycleValley_iff, hτi, hτs]
      have hpv : ((σ.symm i.rev).rev < i ∧ (σ i.rev).rev < i) ↔
          (i.rev < σ.symm i.rev ∧ i.rev < σ i.rev) := by
        constructor <;> rintro ⟨h1, h2⟩ <;>
          exact ⟨by simpa using Fin.rev_lt_rev.mpr h1, by simpa using Fin.rev_lt_rev.mpr h2⟩
      rw [hpv]
      exact and_congr_right fun _ ↦ ⟨fun h k hk ↦ by
        simpa using Fin.rev_le_rev.mpr (h k.rev ((hsc k.rev).mpr (by simpa using hk))),
        fun h j hj ↦ by simpa using Fin.rev_le_rev.mpr (h j.rev ((hsc j).mp hj))⟩
    refine Finset.card_bij (fun i _ ↦ i.rev) (fun i hi ↦ ?_)
      (fun i₁ _ i₂ _ h ↦ Fin.rev_injective h) fun k hk ↦ ⟨k.rev, ?_, Fin.rev_rev k⟩
    · rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, (hiff i).mp hi.2⟩
    · rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_univ _, (hiff k.rev).mpr (by simpa using hk.2)⟩
  have hct : σ.cycleType.card = minval σ := by
    have hc : τ.cycleType = σ.cycleType := by dsimp only [τ]; exact Perm.cycleType_conj
    rw [← hc, hct_max τ, hmax_min]
  rw [cycCount_def, hct, fixCount_eq_evenfix_add_oddfix, evenfix_eq_add, oddfix_eq_add]
  omega

/-- Partition of cycle valleys into minima and non-minima: `minval(σ) + nminval(σ) = cval(σ)`. -/
theorem minval_add_nminval_eq_cval {N : ℕ} (σ : Perm (Fin N)) :
    minval σ + nminval σ = cval σ := by
  classical
  rw [minval_def, nminval_def, cval_def,
    ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun i _ h1 h2 ↦
      ((isCycleValleyNonMin_iff σ i).mp h2).2 ((isCycleValleyMin_iff σ i).mp h1).2)]
  refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_cvalSet,
    isCycleValleyMin_iff, isCycleValleyNonMin_iff]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hv ↦ by
    by_cases hm : ∀ j : Fin N, σ.SameCycle i j → i ≤ j
    · exact Or.inl ⟨hv, hm⟩
    · exact Or.inr ⟨hv, hm⟩⟩

/-- Partition of cycle valleys into exclusive records and non-records:
`ereccval(σ) + nrcval(σ) = cval(σ)`. -/
theorem ereccval_add_nrcval_eq_cval {N : ℕ} (σ : Perm (Fin N)) :
    ereccval σ + nrcval σ = cval σ := by
  rw [ereccval_def, nrcval_def, cval_def,
    ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun i _ h1 h2 ↦
      ((isNeitherRecordAntirecord_iff σ i).mp h2.1).1 ((isExclRecord_iff σ i).mp h1.1).1)]
  refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_cvalSet,
    isExclRecord_iff, isNeitherRecordAntirecord_iff]
  refine ⟨fun h ↦ h.elim And.right And.right, fun hv ↦ ?_⟩
  have hna : ¬ IsAntirecord σ i := fun ha ↦
    not_lt_of_ge (apply_le_of_isAntirecord σ ha) ((isCycleValley_iff σ i).mp hv).2
  by_cases hr : IsRecord σ i
  · exact Or.inl ⟨⟨hr, hna⟩, hv⟩
  · exact Or.inr ⟨⟨hr, hna⟩, hv⟩

theorem minval_add_nminval_eq_ereccval_add_nrcval {N : ℕ} (σ : Perm (Fin N)) :
    minval σ + nminval σ = ereccval σ + nrcval σ :=
  (minval_add_nminval_eq_cval σ).trans (ereccval_add_nrcval_eq_cval σ).symm

/-! ### Section 4.3 & Section 7.5: Second master T-fraction (Theorem 4.10) and Remark 2 -/

/-- Partial-numerator sequence `α_m` (`m ≥ 1`) for the second master T-fraction
(, §4.3, L5332--5345). -/
def secondMasterAlpha {R : Type*} [CommRing R] (a : ℕ → R) (b c d : ℕ → ℕ → R) (e f : ℕ → R)
    (lam : R) (m : ℕ) : R :=
  if m = 0 then 0
  else
    let k := (m - 1) / 2
    if Odd m then
      (lam + (k : R)) * a k * ∑ ξ ∈ Finset.range (k + 1), b (k - ξ) ξ
    else
      (lam * e (k + 1) + ∑ ξ ∈ Finset.range (k + 1), c (k - ξ) ξ) *
        (lam * f (k + 1) + ∑ ξ ∈ Finset.range (k + 1), d (k - ξ) ξ)

theorem secondMasterAlpha_def {R : Type*} [CommRing R] (a : ℕ → R) (b c d : ℕ → ℕ → R)
    (e f : ℕ → R) (lam : R) (m : ℕ) :
    secondMasterAlpha a b c d e f lam m =
      if m = 0 then 0
      else
        let k := (m - 1) / 2
        if Odd m then
          (lam + (k : R)) * a k * ∑ ξ ∈ Finset.range (k + 1), b (k - ξ) ξ
        else
          (lam * e (k + 1) + ∑ ξ ∈ Finset.range (k + 1), c (k - ξ) ξ) *
            (lam * f (k + 1) + ∑ ξ ∈ Finset.range (k + 1), d (k - ξ) ξ) := by rfl

@[simp]
theorem secondMasterAlpha_two_mul_add_one {R : Type*} [CommRing R] (a : ℕ → R)
    (b c d : ℕ → ℕ → R) (e f : ℕ → R) (lam : R) (k : ℕ) :
    secondMasterAlpha a b c d e f lam (2 * k + 1) =
      (lam + (k : R)) * a k * ∑ ξ ∈ Finset.range (k + 1), b (k - ξ) ξ := by
  rw [secondMasterAlpha_def]
  have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
  simp [ho]

@[simp]
theorem secondMasterAlpha_two_mul_add_two {R : Type*} [CommRing R] (a : ℕ → R)
    (b c d : ℕ → ℕ → R) (e f : ℕ → R) (lam : R) (k : ℕ) :
    secondMasterAlpha a b c d e f lam (2 * k + 2) =
      (lam * e (k + 1) + ∑ ξ ∈ Finset.range (k + 1), c (k - ξ) ξ) *
        (lam * f (k + 1) + ∑ ξ ∈ Finset.range (k + 1), d (k - ξ) ξ) := by
  rw [secondMasterAlpha_def, ite_eq_right (by omega)]
  have hno : ¬ Odd (2 * k + 2) := by rw [Nat.not_odd_iff_even]; exact ⟨k + 1, by omega⟩
  dsimp only
  rw [ite_eq_right hno, show (2 * k + 2 - 1) / 2 = k by omega]

/-- Partial-denominator sequence `δ_m` (`δ₁ = λ^2 e₀ f₀`, `δ_m = 0` for `m ≥ 2`) for second
master T-fraction. -/
def secondMasterDelta {R : Type*} [CommRing R] (e f : ℕ → R) (lam : R) (m : ℕ) : R :=
  if m = 1 then lam ^ 2 * e 0 * f 0 else 0

theorem secondMasterDelta_def {R : Type*} [CommRing R] (e f : ℕ → R) (lam : R) (m : ℕ) :
    secondMasterDelta e f lam m = if m = 1 then lam ^ 2 * e 0 * f 0 else 0 := by rfl

@[simp]
theorem secondMasterDelta_one {R : Type*} [CommRing R] (e f : ℕ → R) (lam : R) :
    secondMasterDelta e f lam 1 = lam ^ 2 * e 0 * f 0 := by simp [secondMasterDelta_def]

@[simp]
theorem secondMasterDelta_add_two {R : Type*} [CommRing R] (e f : ℕ → R) (lam : R) (k : ℕ) :
    secondMasterDelta e f lam (k + 2) = 0 := by
  rw [secondMasterDelta_def, ite_eq_right_iff.mpr (by omega)]

private def masterWtA {R : Type*} [CommRing R] (a : ℕ → R) (c : ℕ → ℕ → R) (e : ℕ → R)
    (lam : R)
    (m : ℕ) (x : SecondRiseLabel m) : R :=
  if Even m then a (m / 2)
  else
    let k := m / 2
    let ξ'' := (secondRiseEquiv m x).2.val
    if ξ'' = k + 1 then lam * e (k + 1) else c (k - ξ'') ξ''

private def masterWtBGen {R : Type*} [CommRing R] (d : ℕ → ℕ → R) (f : ℕ → R) (lam : R)
    (oddFn : ∀ k, SecondFallLabel (2 * k + 1) → R) : ∀ h, SecondFallLabel h → R
  | 0, y => y.elim0
  | m + 1, y =>
      if hev : Even (m + 1) then
        let k := m / 2
        let p := secondFallSuccEquiv m y
        if p.1.val = k + 1 then lam * f (k + 1) else d (k - p.1.val) p.1.val
      else
        have hm : 2 * (m / 2) + 1 = m + 1 := by
          rw [Nat.not_even_iff_odd] at hev
          rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · omega
          · exact absurd ⟨k + 1, by omega⟩ (Nat.not_even_iff_odd.mpr hev)
        oddFn (m / 2) (hm ▸ y)

private theorem masterWtBGen_two_mul_add_one {R : Type*} [CommRing R] (d : ℕ → ℕ → R)
    (f : ℕ → R) (lam : R) (oddFn : ∀ k, SecondFallLabel (2 * k + 1) → R)
    (k : ℕ) (y : SecondFallLabel (2 * k + 1)) :
    masterWtBGen d f lam oddFn (2 * k + 1) y = oddFn k y := by
  have hne : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
  simp only [masterWtBGen, hne, ↓reduceDIte]
  have aux : ∀ (m : ℕ) (hm : 2 * m + 1 = 2 * k + 1),
      oddFn m (hm ▸ y) = oddFn k y := by
    intro m hm
    obtain rfl : m = k := by omega
    rfl
  exact aux _ (by omega)

private theorem sum_range_ite_last {R : Type*} [AddCommMonoid R] (k : ℕ) (lastVal : R)
    (g : ℕ → R) :
    (∑ j ∈ Finset.range (k + 2), if j = k + 1 then lastVal else g j) =
      lastVal + ∑ ξ ∈ Finset.range (k + 1), g ξ := by
  rw [Finset.sum_range_succ, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), add_comm]
  congr 1
  exact Finset.sum_congr rfl fun ξ hξ ↦
    ite_eq_right (ne_of_lt (Finset.mem_range.mp hξ))

private theorem sum_range_ite_zero {R : Type*} [CommRing R] (k : ℕ) (lam : R) :
    (∑ i ∈ Finset.range (k + 1), if i = 0 then lam else (1 : R)) = lam + (k : R) := by
  rw [Finset.sum_range_succ', ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), add_comm]
  congr 1
  have h1 : (∑ x ∈ Finset.range k, if x + 1 = 0 then lam else (1 : R)) =
      ∑ _ ∈ Finset.range k, (1 : R) :=
    Finset.sum_congr rfl fun x _ ↦ ite_eq_right (Nat.succ_ne_zero x)
  rw [h1, Finset.sum_const, Finset.card_range, nsmul_one]

private theorem masterWtGen_alpha {R : Type*} [CommRing R] (a : ℕ → R)
    (b c d : ℕ → ℕ → R)
    (e f : ℕ → R) (lam : R) (oddFn : ∀ k, SecondFallLabel (2 * k + 1) → R)
    (hodd : ∀ k, (∑ y : SecondFallLabel (2 * k + 1), oddFn k y) =
      (lam + (k : R)) * ∑ ξ ∈ Finset.range (k + 1), b (k - ξ) ξ) (m : ℕ) :
    (∑ x : SecondRiseLabel m, masterWtA a c e lam m x) *
      (∑ y : SecondFallLabel (m + 1), masterWtBGen d f lam oddFn (m + 1) y) =
      secondMasterAlpha a b c d e f lam (m + 1) := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega, secondMasterAlpha_two_mul_add_one]
    have hA : (∑ x : SecondRiseLabel (2 * k), masterWtA a c e lam (2 * k) x) = a k := by
      rw [← (secondRiseEquiv (2 * k)).symm.sum_comp]
      simp [masterWtA]
    have hB : (∑ y : SecondFallLabel (2 * k + 1),
        masterWtBGen d f lam oddFn (2 * k + 1) y) =
        (lam + (k : R)) * ∑ ξ ∈ Finset.range (k + 1), b (k - ξ) ξ := by
      rw [Finset.sum_congr rfl fun y _ ↦ masterWtBGen_two_mul_add_one d f lam oddFn k y]
      exact hodd k
    rw [hA, hB]; ring
  · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, secondMasterAlpha_two_mul_add_two]
    have hno : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
    have hev : Even (2 * k + 2) := ⟨k + 1, by omega⟩
    have hev' : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
    have hA : (∑ x : SecondRiseLabel (2 * k + 1), masterWtA a c e lam (2 * k + 1) x) =
        lam * e (k + 1) + ∑ ξ ∈ Finset.range (k + 1), c (k - ξ) ξ := by
      rw [← (secondRiseEquiv (2 * k + 1)).symm.sum_comp]
      simp only [masterWtA, hno, ↓reduceIte, Equiv.apply_symm_apply,
        show (2 * k + 1) / 2 = k by omega]
      rw [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
      rw [Fin.sum_univ_eq_sum_range
        (fun ξ ↦ if ξ = k + 1 then lam * e (k + 1) else c (k - ξ) ξ)]
      rw [ite_eq_right hno, show (2 * k + 1 + 1) / 2 + 1 = k + 2 by omega]
      exact sum_range_ite_last k (lam * e (k + 1)) (fun ξ ↦ c (k - ξ) ξ)
    have hB : (∑ y : SecondFallLabel (2 * k + 2),
        masterWtBGen d f lam oddFn (2 * k + 2) y) =
        lam * f (k + 1) + ∑ ξ ∈ Finset.range (k + 1), d (k - ξ) ξ := by
      rw [← (secondFallSuccEquiv (2 * k + 1)).symm.sum_comp]
      simp only [masterWtBGen, hev, ↓reduceDIte, Equiv.apply_symm_apply,
        show (2 * k + 1) / 2 = k by omega]
      rw [Fintype.sum_prod_type]
      change (∑ x : Fin ((2 * k + 1 + 1) / 2 + 1),
          ∑ _y : Fin (if Even (2 * k + 1 + 1) then 1 else (2 * k + 1 + 1) / 2 + 1),
            if x.val = k + 1 then lam * f (k + 1) else d (k - x.val) x.val) = _
      rw [Finset.sum_comm]
      simp only [hev', ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
      rw [Fin.sum_univ_eq_sum_range
        (fun ξ ↦ if ξ = k + 1 then lam * f (k + 1) else d (k - ξ) ξ)]
      rw [show (2 * k + 1 + 1) / 2 + 1 = k + 2 by omega]
      exact sum_range_ite_last k (lam * f (k + 1)) (fun ξ ↦ d (k - ξ) ξ)
    rw [hA, hB]

private theorem master_nonpeak_stepWeight_eq {R : Type*} [CommRing R] (a : ℕ → R)
    (c d : ℕ → ℕ → R)
    (e f : ℕ → R) (lam : R) (oddFn : ∀ k, SecondFallLabel (2 * k + 1) → R) {n : ℕ}
    (σ : DPerm n) (q : LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n)
    (hq_path : q.1 = dpermAlmostDyck σ)
    (hq_val : ∀ i : Fin (2 * n),
      ¬ IsCyclePeak σ.1 i → secondStepLabelVal (q.2 i) = secondLabel σ i) :
    (∀ i ∈ cvalSet σ.1, almostDyckStepWeight (masterWtA a c e lam) (masterWtBGen d f lam oddFn)
      (lam * f 0) (lam * e 0) (almostDyckHeight q.1.1 i.castSucc) (q.1.1 i) (q.2 i) =
      a (ucrossAt σ.1 i + unestAt σ.1 i)) ∧
    (∀ i ∈ cdfallSet σ.1, almostDyckStepWeight (masterWtA a c e lam)
      (masterWtBGen d f lam oddFn)
      (lam * f 0) (lam * e 0) (almostDyckHeight q.1.1 i.castSucc) (q.1.1 i) (q.2 i) =
      c (lcrossAt σ.1 i) (lnestAt σ.1 i)) ∧
    (∀ i ∈ cdriseSet σ.1, almostDyckStepWeight (masterWtA a c e lam)
      (masterWtBGen d f lam oddFn)
      (lam * f 0) (lam * e 0) (almostDyckHeight q.1.1 i.castSucc) (q.1.1 i) (q.2 i) =
      d (ucrossAt' σ.1 i) (unestAt' σ.1 i)) ∧
    (∀ i ∈ evenFixSet σ.1, almostDyckStepWeight (masterWtA a c e lam)
      (masterWtBGen d f lam oddFn)
      (lam * f 0) (lam * e 0) (almostDyckHeight q.1.1 i.castSucc) (q.1.1 i) (q.2 i) =
      lam * e (psnestAt σ.1 i)) ∧
    (∀ i ∈ oddFixSet σ.1, almostDyckStepWeight (masterWtA a c e lam)
      (masterWtBGen d f lam oddFn)
      (lam * f 0) (lam * e 0) (almostDyckHeight q.1.1 i.castSucc) (q.1.1 i) (q.2 i) =
      lam * f (psnestAt σ.1 i)) := by
  have hq_step : q.1.1 = dpermStep σ := congrArg Subtype.val hq_path
  have hcast_even : ∀ (i : Fin (2 * n)) (k : ℕ), IsOddPos i →
      (almostDyckHeight (dpermStep σ) i.castSucc = 2 * (k : ℤ) ↔
        freeTopCount σ.1 i.castSucc = k) := fun i k ho ↦ by
    rw [dpermHeight_eq_freeTopCount]
    simp only [Fin.val_castSucc, (isOddPos_iff i).mp ho, ↓reduceIte]
    omega
  have hsucc_even : ∀ (i : Fin (2 * n)) (k : ℕ), IsEvenPos i →
      (almostDyckHeight (dpermStep σ) i.succ = 2 * (k : ℤ) ↔
        freeTopCount σ.1 i.succ = k) := fun i k he ↦ by
    rw [dpermHeight_succ_eq]
    simp only [(not_isOddPos_iff_isEvenPos i).mpr he, ↓reduceIte]
    omega
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hv := (mem_cvalSet σ.1 i).mp hi
    obtain ⟨_, hse, ho⟩ := ((dperm_parities_of_cycle_type σ.2 i).2.1).mp hv
    have hstep : dpermStep σ i = true := (dpermStep_eq_true_iff σ i).mpr hse
    let k := freeTopCount σ.1 i.castSucc
    have hh0 : almostDyckHeight (dpermStep σ) i.castSucc = 2 * (k : ℤ) :=
      (hcast_even i k ho).mpr rfl
    have hk_eq := (odd_secondLabel_stats σ ho hh0).2.2.1 hv
    have hstep' : q.1.1 i = true := by rw [hq_step, hstep]
    have htn : (almostDyckHeight q.1.1 i.castSucc + 1).toNat = 2 * k + 1 := by
      rw [hq_step]; omega
    rw [almostDyckStepWeight_of_rise _ _ _ _ htn hstep' (q.2 i)]
    simp [masterWtA, hk_eq]
  · have hf := (mem_cdfallSet σ.1 i).mp hi
    have hnp : ¬ IsCyclePeak σ.1 i := fun hp ↦
      lt_asymm ((isCyclePeak_iff σ.1 i).mp hp).1 ((isCycleDoubleFall_iff σ.1 i).mp hf).1
    obtain ⟨_, hse, he⟩ := ((dperm_parities_of_cycle_type σ.2 i).2.2.2).mp hf
    have hstep : dpermStep σ i = true := (dpermStep_eq_true_iff σ i).mpr hse
    let k₁ := freeTopCount σ.1 i.succ
    have hh1 : almostDyckHeight (dpermStep σ) i.succ = 2 * (k₁ : ℤ) :=
      (hsucc_even i k₁ he).mpr rfl
    have hev_st := even_secondLabel_stats σ he hh1
    have hln := hev_st.1 (Or.inr hf)
    obtain ⟨hle1, hlcr⟩ := hev_st.2.2.1 hf
    let k := k₁ - 1
    have hk₁ : k₁ = k + 1 := by omega
    have hh0 : almostDyckHeight (dpermStep σ) i.castSucc = 2 * (k : ℤ) + 1 := by
      have hs := almostDyckHeight_castSucc_succ (dpermStep σ) i
      rw [hh1, hstep] at hs; simp only [↓reduceIte] at hs; omega
    have hval := congrArg Prod.snd (hq_val i hnp)
    rw [secondLabel_def] at hval
    have hstep' : q.1.1 i = true := by rw [hq_step, hstep]
    have htn : (almostDyckHeight q.1.1 i.castSucc + 1).toNat = (2 * k + 1) + 1 := by
      rw [hq_step]; omega
    rw [almostDyckStepWeight_of_rise _ _ _ _ htn hstep' (q.2 i)]
    have hξ2 : (secondRiseEquiv (2 * k + 1) (almostDyckRiseCast htn hstep' (q.2 i))).2.val =
        secondLabel2 σ i :=
      (secondRiseEquiv_almostDyckRiseCast htn hstep' (q.2 i)).2.trans hval
    have hno : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
    simp only [masterWtA, hno, ↓reduceIte, show (2 * k + 1) / 2 = k by omega]
    rw [hξ2, hln, ite_eq_right (by omega : lnestAt σ.1 i ≠ k + 1),
      show k - lnestAt σ.1 i = lcrossAt σ.1 i by omega]
  · have hdr := (mem_cdriseSet σ.1 i).mp hi
    have hnp : ¬ IsCyclePeak σ.1 i := fun hp ↦
      lt_asymm ((isCyclePeak_iff σ.1 i).mp hp).2 ((isCycleDoubleRise_iff σ.1 i).mp hdr).2
    obtain ⟨_, hso, ho⟩ := ((dperm_parities_of_cycle_type σ.2 i).2.2.1).mp hdr
    have hstep : dpermStep σ i = false := (dpermStep_eq_false_iff σ i).mpr hso
    let k₀ := freeTopCount σ.1 i.castSucc
    have hh0 : almostDyckHeight (dpermStep σ) i.castSucc = 2 * (k₀ : ℤ) :=
      (hcast_even i k₀ ho).mpr rfl
    have hod_st := odd_secondLabel_stats σ ho hh0
    have hun := hod_st.1 hdr
    obtain ⟨hle1, hucr⟩ := hod_st.2.1 hdr
    let k := k₀ - 1
    have hk₀ : k₀ = k + 1 := by omega
    have hval := congrArg Prod.fst (hq_val i hnp)
    rw [secondLabel_def] at hval
    have hstep' : q.1.1 i = false := by rw [hq_step, hstep]
    have htn : (almostDyckHeight q.1.1 i.castSucc + 1).toNat = (2 * k + 1) + 2 := by
      rw [hq_step]; omega
    rw [almostDyckStepWeight_of_fall_add_two _ _ _ _ htn hstep' (q.2 i)]
    have hξ1 : (secondFallSuccEquiv (2 * k + 1) (almostDyckFallCast htn hstep' (q.2 i))).1.val =
        secondLabel1 σ i :=
      (secondFallSuccEquiv_almostDyckFallCast htn hstep' (q.2 i)).1.trans hval
    have hev : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
    simp only [masterWtBGen, hev, ↓reduceDIte, show (2 * k + 1) / 2 = k by omega]
    rw [hξ1, hun, ite_eq_right (by omega : unestAt' σ.1 i ≠ k + 1),
      show k - unestAt' σ.1 i = ucrossAt' σ.1 i by omega]
  · obtain ⟨hfix, he⟩ := (mem_evenFixSet σ.1 i).mp hi
    have hnp : ¬ IsCyclePeak σ.1 i := fun hp ↦
      ne_of_lt ((isCyclePeak_iff σ.1 i).mp hp).2 hfix
    have hse : IsEvenPos (σ.1.symm i) := (σ.1.symm_apply_eq.mpr hfix.symm).symm ▸ he
    have hstep : dpermStep σ i = true := (dpermStep_eq_true_iff σ i).mpr hse
    let k₁ := freeTopCount σ.1 i.succ
    have hh1 : almostDyckHeight (dpermStep σ) i.succ = 2 * (k₁ : ℤ) :=
      (hsucc_even i k₁ he).mpr rfl
    obtain ⟨hl2, hps⟩ := (even_secondLabel_stats σ he hh1).2.2.2.1 hfix
    have hh0 : almostDyckHeight (dpermStep σ) i.castSucc = 2 * (k₁ : ℤ) - 1 := by
      have hs := almostDyckHeight_castSucc_succ (dpermStep σ) i
      rw [hh1, hstep] at hs; simp only [↓reduceIte] at hs; omega
    rcases hk₁ : k₁ with _ | k
    · have htn : (almostDyckHeight q.1.1 i.castSucc + 1).toNat = 0 := by
        rw [hq_step, hh0, hk₁]; omega
      rw [almostDyckStepWeight_of_toNat_zero _ _ _ _ htn (q.2 i), ← hps, hk₁]
    · have hval := congrArg Prod.snd (hq_val i hnp)
      rw [secondLabel_def] at hval
      have hstep' : q.1.1 i = true := by rw [hq_step, hstep]
      have htn : (almostDyckHeight q.1.1 i.castSucc + 1).toNat = (2 * k + 1) + 1 := by
        rw [hq_step, hh0, hk₁]; omega
      rw [almostDyckStepWeight_of_rise _ _ _ _ htn hstep' (q.2 i)]
      have hξ2 : (secondRiseEquiv (2 * k + 1) (almostDyckRiseCast htn hstep' (q.2 i))).2.val =
          secondLabel2 σ i :=
        (secondRiseEquiv_almostDyckRiseCast htn hstep' (q.2 i)).2.trans hval
      have hno : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
      simp only [masterWtA, hno, ↓reduceIte, show (2 * k + 1) / 2 = k by omega, hξ2, hl2, hk₁,
        ← hps]
  · obtain ⟨hfix, ho⟩ := (mem_oddFixSet σ.1 i).mp hi
    have hnp : ¬ IsCyclePeak σ.1 i := fun hp ↦
      ne_of_lt ((isCyclePeak_iff σ.1 i).mp hp).2 hfix
    have hso : IsOddPos (σ.1.symm i) := (σ.1.symm_apply_eq.mpr hfix.symm).symm ▸ ho
    have hstep : dpermStep σ i = false := (dpermStep_eq_false_iff σ i).mpr hso
    let k₀ := freeTopCount σ.1 i.castSucc
    have hh0 : almostDyckHeight (dpermStep σ) i.castSucc = 2 * (k₀ : ℤ) :=
      (hcast_even i k₀ ho).mpr rfl
    obtain ⟨hl1, hps⟩ := (odd_secondLabel_stats σ ho hh0).2.2.2 hfix
    rcases hk₀ : k₀ with _ | k
    · have hstep' : q.1.1 i = false := by rw [hq_step, hstep]
      have htn : (almostDyckHeight q.1.1 i.castSucc + 1).toNat = 1 := by
        rw [hq_step, hh0, hk₀]; omega
      rw [almostDyckStepWeight_of_fall_one _ _ _ _ htn hstep' (q.2 i), ← hps, hk₀]
    · have hval := congrArg Prod.fst (hq_val i hnp)
      rw [secondLabel_def] at hval
      have hstep' : q.1.1 i = false := by rw [hq_step, hstep]
      have htn : (almostDyckHeight q.1.1 i.castSucc + 1).toNat = (2 * k + 1) + 2 := by
        rw [hq_step, hh0, hk₀]; omega
      rw [almostDyckStepWeight_of_fall_add_two _ _ _ _ htn hstep' (q.2 i)]
      have hξ1 : (secondFallSuccEquiv (2 * k + 1) (almostDyckFallCast htn hstep' (q.2 i))).1.val =
          secondLabel1 σ i :=
        (secondFallSuccEquiv_almostDyckFallCast htn hstep' (q.2 i)).1.trans hval
      have hev : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
      simp only [masterWtBGen, hev, ↓reduceDIte, show (2 * k + 1) / 2 = k by omega,
        hξ1, hl1, hk₀, ↓reduceIte, ← hps]

private theorem prod_cpeak_maxpeak {N : ℕ} {R : Type*} [CommRing R] (σ : Perm (Fin N)) (lam : R)
    [DecidablePred (IsCyclePeakMax σ)] (g : Fin N → R) :
    (∏ i ∈ cpeakSet σ, (if IsCyclePeakMax σ i then lam else 1) * g i) =
      lam ^ maxpeak σ * ∏ i ∈ cpeakSet σ, g i := by
  rw [Finset.prod_mul_distrib]
  congr 1
  have hsub : Finset.univ.filter (IsCyclePeakMax σ) ⊆ cpeakSet σ := fun i hi ↦
    (mem_cpeakSet σ i).mpr ((isCyclePeakMax_iff σ i).mp (Finset.mem_filter.mp hi).2).1
  rw [← Finset.prod_subset hsub (fun i _ hni ↦ by
    have hnot : ¬ IsCyclePeakMax σ i := fun hm ↦
      hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    exact ite_eq_right hnot)]
  have hconst : (∏ i ∈ Finset.univ.filter (IsCyclePeakMax σ),
      if IsCyclePeakMax σ i then lam else 1) =
      ∏ _ ∈ Finset.univ.filter (IsCyclePeakMax σ), lam :=
    Finset.prod_congr rfl fun i hi ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hi).2 h
  rw [hconst, Finset.prod_const, maxpeak_def]
  congr 2; ext i; simp

private theorem masterPolyGen_tFraction {R : Type*} [CommRing R] (a : ℕ → R)
    (b c d : ℕ → ℕ → R)
    (e f : ℕ → R) (lam : R) (oddFn : ∀ k, SecondFallLabel (2 * k + 1) → R)
    (hodd : ∀ k, (∑ y : SecondFallLabel (2 * k + 1), oddFn k y) =
      (lam + (k : R)) * ∑ ξ ∈ Finset.range (k + 1), b (k - ξ) ξ)
    (gauge : ∀ n, LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n ≃
      LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n)
    (peakStat : ∀ {n : ℕ}, DPerm n → Fin (2 * n) → R)
    [∀ n (σ : DPerm n), DecidablePred (IsCyclePeakMax σ.1)]
    (hpath : ∀ {n} (σ : DPerm n), (gauge n (dpermToSecondLabeled σ)).1 = dpermAlmostDyck σ)
    (hnp_val : ∀ {n} (σ : DPerm n) (i : Fin (2 * n)), ¬ IsCyclePeak σ.1 i →
      secondStepLabelVal ((gauge n (dpermToSecondLabeled σ)).2 i) = secondLabel σ i)
    (hpeak_wt : ∀ {n} (σ : DPerm n) (i : Fin (2 * n)), i ∈ cpeakSet σ.1 →
      almostDyckStepWeight (masterWtA a c e lam) (masterWtBGen d f lam oddFn)
        (lam * f 0) (lam * e 0)
        (almostDyckHeight (gauge n (dpermToSecondLabeled σ)).1.1 i.castSucc)
        ((gauge n (dpermToSecondLabeled σ)).1.1 i) ((gauge n (dpermToSecondLabeled σ)).2 i) =
      (if IsCyclePeakMax σ.1 i then lam else 1) * peakStat σ i) :
    (PowerSeries.mk fun n ↦ ∑ σ : DPerm n,
      lam ^ cycCount σ.1 *
      (∏ i ∈ cvalSet σ.1, a (ucrossAt σ.1 i + unestAt σ.1 i)) *
      (∏ i ∈ cpeakSet σ.1, peakStat σ i) *
      (∏ i ∈ cdfallSet σ.1, c (lcrossAt σ.1 i) (lnestAt σ.1 i)) *
      (∏ i ∈ cdriseSet σ.1, d (ucrossAt' σ.1 i) (unestAt' σ.1 i)) *
      (∏ i ∈ evenFixSet σ.1, e (psnestAt σ.1 i)) *
      (∏ i ∈ oddFixSet σ.1, f (psnestAt σ.1 i))) =
      tFraction (secondMasterAlpha a b c d e f lam) (secondMasterDelta e f lam) := by
  have hflaj := flajolet_labeled_almostDyck_tFraction SecondRiseLabel SecondFallLabel
    (masterWtA a c e lam) (masterWtBGen d f lam oddFn) (lam * f 0) (lam * e 0)
  have ht : tFraction
      (fun k ↦ (∑ x : SecondRiseLabel (k - 1), masterWtA a c e lam (k - 1) x) *
        (∑ y : SecondFallLabel k, masterWtBGen d f lam oddFn k y))
      (fun k ↦ if k = 1 then (lam * f 0) * (lam * e 0) else 0) =
      tFraction (secondMasterAlpha a b c d e f lam) (secondMasterDelta e f lam) :=
    tFraction_congr
      (fun m ↦ by rw [Nat.add_sub_cancel]; exact masterWtGen_alpha a b c d e f lam oddFn hodd m)
      fun m ↦ by
        rcases m with _ | m
        · simp [secondMasterDelta_def]; ring
        · simp
  rw [ht] at hflaj; rw [← hflaj]
  ext n; rw [coeff_mk, coeff_mk]
  rw [← ((dpermEquivSecondLabeledAlmostDyck n).trans (gauge n)).sum_comp]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Equiv.trans_apply, dpermEquivSecondLabeledAlmostDyck_apply]
  let q := gauge n (dpermToSecondLabeled σ)
  have hnp := master_nonpeak_stepWeight_eq a c d e f lam oddFn σ q (hpath σ) (hnp_val σ)
  rw [labeledAlmostDyckWeight_def, prod_six_cycle_sets σ.1]
  have hp_cval := Finset.prod_congr (s₁ := cvalSet σ.1) rfl hnp.1
  have hp_cdf := Finset.prod_congr (s₁ := cdfallSet σ.1) rfl hnp.2.1
  have hp_cdr := Finset.prod_congr (s₁ := cdriseSet σ.1) rfl hnp.2.2.1
  have hp_ef : (∏ i ∈ evenFixSet σ.1, almostDyckStepWeight (masterWtA a c e lam)
      (masterWtBGen d f lam oddFn) (lam * f 0) (lam * e 0)
      (almostDyckHeight q.1.1 i.castSucc) (q.1.1 i) (q.2 i)) =
      lam ^ evenfix σ.1 * ∏ i ∈ evenFixSet σ.1, e (psnestAt σ.1 i) := by
    rw [Finset.prod_congr rfl hnp.2.2.2.1, Finset.prod_mul_distrib, Finset.prod_const, evenfix_def]
  have hp_of : (∏ i ∈ oddFixSet σ.1, almostDyckStepWeight (masterWtA a c e lam)
      (masterWtBGen d f lam oddFn) (lam * f 0) (lam * e 0)
      (almostDyckHeight q.1.1 i.castSucc) (q.1.1 i) (q.2 i)) =
      lam ^ oddfix σ.1 * ∏ i ∈ oddFixSet σ.1, f (psnestAt σ.1 i) := by
    rw [Finset.prod_congr rfl hnp.2.2.2.2, Finset.prod_mul_distrib, Finset.prod_const, oddfix_def]
  have hp_cp : (∏ i ∈ cpeakSet σ.1, almostDyckStepWeight (masterWtA a c e lam)
      (masterWtBGen d f lam oddFn) (lam * f 0) (lam * e 0)
      (almostDyckHeight q.1.1 i.castSucc) (q.1.1 i) (q.2 i)) =
      lam ^ maxpeak σ.1 * ∏ i ∈ cpeakSet σ.1, peakStat σ i := by
    rw [← prod_cpeak_maxpeak]; exact Finset.prod_congr rfl (hpeak_wt σ)
  rw [hp_cval, hp_cp, hp_cdf, hp_cdr, hp_ef, hp_of, cycCount_eq_maxpeak_add_fix, pow_add, pow_add]
  ring

/-- **Theorem 4.10** (, §4.3 L5318--5347 & §7.5 L11684--11843):
*Second master T-fraction for D-permutations*. -/
theorem secondMasterPoly_tFraction {R : Type*} [CommRing R] (a : ℕ → R)
    (b c d : ℕ → ℕ → R)
    (e f : ℕ → R) (lam : R) :
    (PowerSeries.mk fun n ↦ secondMasterPoly a b c d e f lam n) =
      tFraction (secondMasterAlpha a b c d e f lam) (secondMasterDelta e f lam) := by
  classical
  let oddFn : ∀ k, SecondFallLabel (2 * k + 1) → R := fun k y ↦
    let p := secondFallSuccEquiv (2 * k) y
    (if p.1.val = 0 then lam else 1) * b (k - p.2.val) p.2.val
  have hodd : ∀ k, (∑ y : SecondFallLabel (2 * k + 1), oddFn k y) =
      (lam + (k : R)) * ∑ ξ ∈ Finset.range (k + 1), b (k - ξ) ξ := fun k ↦ by
    rw [← (secondFallSuccEquiv (2 * k)).symm.sum_comp, Fintype.sum_prod_type]
    simp only [oddFn, Equiv.apply_symm_apply, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j = 0 then lam else (1 : R)),
      Fin.sum_univ_eq_sum_range (fun ξ ↦ b (k - ξ) ξ)]
    have h1 : (2 * k + 1) / 2 + 1 = k + 1 := by omega
    have h2 : (if Even (2 * k + 1) then 1 else (2 * k + 1) / 2 + 1) = k + 1 := by
      rw [ite_eq_right (Nat.not_even_two_mul_add_one k)]; exact h1
    rw [h2, h1, sum_range_ite_zero]
  simpa only [secondMasterPoly_def] using
    masterPolyGen_tFraction a b c d e f lam oddFn hodd secondLabeledCycleGaugeEquiv
      (fun σ i ↦ b (lcrossAt σ.1 i) (lnestAt σ.1 i))
      (fun _ ↦ secondLabeledCycleGaugeEquiv_fst _)
      (fun σ i hnp ↦ secondLabeledCycleGaugeEquiv_val_of_not_peak σ hnp)
      (fun σ i hi ↦ by
        have hp := (mem_cpeakSet σ.1 i).mp hi
        obtain ⟨_, hso, he⟩ := ((dperm_parities_of_cycle_type σ.2 i).1).mp hp
        have hstep : dpermStep σ i = false := (dpermStep_eq_false_iff σ i).mpr hso
        let k := freeTopCount σ.1 i.succ
        have hh1 : almostDyckHeight (dpermStep σ) i.succ = 2 * (k : ℤ) := by
          rw [dpermHeight_succ_eq, ite_eq_right ((not_isOddPos_iff_isEvenPos i).mpr he)]
        have hh0 : almostDyckHeight (dpermStep σ) i.castSucc = 2 * (k : ℤ) + 1 := by
          have hs := almostDyckHeight_castSucc_succ (dpermStep σ) i
          rw [hh1, hstep] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs; omega
        have hev_st := even_secondLabel_stats σ he hh1
        have hln := hev_st.1 (Or.inl hp)
        have hlcr := (hev_st.2.1 hp).2
        obtain ⟨hq2, hq1⟩ := secondLabeledCycleGaugeEquiv_apply_peak σ hp
        let q := secondLabeledCycleGaugeEquiv _ (dpermToSecondLabeled σ)
        have hq_step : q.1.1 = dpermStep σ := by
          rw [secondLabeledCycleGaugeEquiv_fst, dpermToSecondLabeled_fst_val]
        have htn : (almostDyckHeight q.1.1 i.castSucc + 1).toNat = (2 * k) + 2 := by
          rw [hq_step]; omega
        have hstep' : q.1.1 i = false := by rw [hq_step, hstep]
        rw [almostDyckStepWeight_of_fall_add_two _ _ _ _ htn hstep' (q.2 i),
          masterWtBGen_two_mul_add_one]
        obtain ⟨hf1, hf2⟩ := secondFallSuccEquiv_almostDyckFallCast htn hstep' (q.2 i)
        dsimp only [oddFn]
        rw [hf1, hf2]
        simp only [q, hq1, hq2]; rw [hlcr, hln])

/-- Variant second master polynomial (§7.5 Remark 2, L11910--11919), weighting cycle peaks by
`b (ucrossAt' σ.1 i) (unestAt' σ.1 i)` instead of `b (lcrossAt σ.1 i) (lnestAt σ.1 i)`. -/
def secondMasterPolyVariant {R : Type*} [CommRing R] (a : ℕ → R) (b c d : ℕ → ℕ → R)
    (e f : ℕ → R)
    (lam : R) (n : ℕ) : R :=
  ∑ σ : DPerm n,
    lam ^ cycCount σ.1 *
    (∏ i ∈ cvalSet σ.1, a (ucrossAt σ.1 i + unestAt σ.1 i)) *
    (∏ i ∈ cpeakSet σ.1, b (ucrossAt' σ.1 i) (unestAt' σ.1 i)) *
    (∏ i ∈ cdfallSet σ.1, c (lcrossAt σ.1 i) (lnestAt σ.1 i)) *
    (∏ i ∈ cdriseSet σ.1, d (ucrossAt' σ.1 i) (unestAt' σ.1 i)) *
    (∏ i ∈ evenFixSet σ.1, e (psnestAt σ.1 i)) *
    (∏ i ∈ oddFixSet σ.1, f (psnestAt σ.1 i))

theorem secondMasterPolyVariant_def {R : Type*} [CommRing R] (a : ℕ → R)
    (b c d : ℕ → ℕ → R)
    (e f : ℕ → R) (lam : R) (n : ℕ) :
    secondMasterPolyVariant a b c d e f lam n =
      ∑ σ : DPerm n,
        lam ^ cycCount σ.1 *
        (∏ i ∈ cvalSet σ.1, a (ucrossAt σ.1 i + unestAt σ.1 i)) *
        (∏ i ∈ cpeakSet σ.1, b (ucrossAt' σ.1 i) (unestAt' σ.1 i)) *
        (∏ i ∈ cdfallSet σ.1, c (lcrossAt σ.1 i) (lnestAt σ.1 i)) *
        (∏ i ∈ cdriseSet σ.1, d (ucrossAt' σ.1 i) (unestAt' σ.1 i)) *
        (∏ i ∈ evenFixSet σ.1, e (psnestAt σ.1 i)) *
        (∏ i ∈ oddFixSet σ.1, f (psnestAt σ.1 i)) := by rfl

private theorem labeledAlmostDyck_ext {n : ℕ}
    {p₁ p₂ : LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n} (h1 : p₁.1 = p₂.1)
    (h2 : ∀ i : Fin (2 * n), secondStepLabelVal (p₁.2 i) = secondStepLabelVal (p₂.2 i)) :
    p₁ = p₂ := by
  rcases p₁ with ⟨ω, l₁⟩; rcases p₂ with ⟨ω', l₂⟩; cases h1
  refine Sigma.ext rfl (heq_of_eq (funext fun i ↦ ?_))
  have hge := ω.2.1 i.castSucc
  have hs := almostDyckHeight_castSucc_succ ω.1 i
  have hf : ω.1 i = false → 0 ≤ almostDyckHeight ω.1 i.castSucc := fun h ↦ by
    have := ω.2.1 i.succ; rw [h] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs; omega
  have hmk : ∀ (p q : ℕ × ℕ)
      (hp : SecondStepBound (almostDyckHeight ω.1 i.castSucc) (ω.1 i) p)
      (hq : SecondStepBound (almostDyckHeight ω.1 i.castSucc) (ω.1 i) q), p = q →
      mkSecondStepLabel _ _ p hge hp = mkSecondStepLabel _ _ q hge hq := fun _ _ _ _ heq ↦ by
    subst heq; rfl
  exact (mkSecondStepLabel_secondStepLabelVal hge hf (l₁ i)).symm.trans
    ((hmk _ _ _ _ (h2 i)).trans (mkSecondStepLabel_secondStepLabelVal hge hf (l₂ i)))

private noncomputable def variantSwapPair {n : ℕ} (st : DigraphState n) (i : Fin (2 * n))
    (hst : ValidDigraphState n i.val st) (b : Bool) (p : ℕ × ℕ) : ℕ × ℕ :=
  if b = false ∧ IsEvenPos i then
    if h : p.1 < st.topFree.card ∧ p.2 < st.topFree.card then
      (p.1, (Equiv.swap ((peakCloserFinEquiv st hst).symm ⟨p.1, h.1⟩)
        ⟨0, Nat.zero_lt_of_lt h.2⟩ ⟨p.2, h.2⟩).val)
    else p
  else p

private theorem variantSwapPair_congr {n : ℕ} {st₁ st₂ : DigraphState n} (i : Fin (2 * n))
    (h₁ : ValidDigraphState n i.val st₁) (h₂ : ValidDigraphState n i.val st₂)
    (heq : st₁ = st₂)
    (b : Bool) (p : ℕ × ℕ) :
    variantSwapPair st₁ i h₁ b p = variantSwapPair st₂ i h₂ b p := by
  subst heq; rfl

private theorem variantSwapPair_involutive {n : ℕ} (st : DigraphState n) (i : Fin (2 * n))
    (hst : ValidDigraphState n i.val st) (b : Bool) (p : ℕ × ℕ) :
    variantSwapPair st i hst b (variantSwapPair st i hst b p) = p := by
  simp only [variantSwapPair]
  by_cases hc : b = false ∧ IsEvenPos i
  · simp only [hc, and_self, ↓reduceIte]
    by_cases h : p.1 < st.topFree.card ∧ p.2 < st.topFree.card
    · simp only [h, and_self, ↓reduceDIte]
      have h' : p.1 < st.topFree.card ∧
          (Equiv.swap ((peakCloserFinEquiv st hst).symm ⟨p.1, h.1⟩)
            ⟨0, Nat.zero_lt_of_lt h.2⟩ ⟨p.2, h.2⟩).val < st.topFree.card :=
        ⟨h.1, Fin.is_lt _⟩
      simp only [h', and_self, ↓reduceDIte, Fin.eta, Equiv.swap_apply_self, Prod.mk.eta]
    · simp only [h, ↓reduceDIte]
  · simp only [hc, ↓reduceIte]

private theorem variantSwapPair_bound {n : ℕ} {st : DigraphState n} {i : Fin (2 * n)} {b : Bool}
    {h : ℤ} {p : ℕ × ℕ} (hst : ValidDigraphState n i.val st)
    (hh : h = if Even i.val then 2 * (st.topFree.card : ℤ) else 2 * (st.topFree.card : ℤ) - 1)
    (hfall : b = false → 0 ≤ h) (hp : SecondStepBound h b p) :
    SecondStepBound h b (variantSwapPair st i hst b p) := by
  simp only [variantSwapPair]
  by_cases hc : b = false ∧ IsEvenPos i
  · rcases hc with ⟨rfl, he⟩
    have hno : ¬ Even i.val := by
      rw [← isOddPos_iff]; exact (not_isOddPos_iff_isEvenPos i).mpr he
    have hno_h : ¬ Even (2 * (st.topFree.card : ℤ) - 1) := by rintro ⟨m, hm⟩; omega
    have h0 := hfall rfl
    simp only [secondStepBound_iff, Bool.false_eq_true, ↓reduceIte, ceilHalf_def, hh, hno,
      hno_h] at h0 hp ⊢
    have hbnd : p.1 < st.topFree.card ∧ p.2 < st.topFree.card := by omega
    simp only [he, and_self, ↓reduceIte, hbnd, ↓reduceDIte]
    have hlt2 := (Equiv.swap ((peakCloserFinEquiv st hst).symm ⟨p.1, hbnd.1⟩)
      ⟨0, Nat.zero_lt_of_lt hbnd.2⟩ ⟨p.2, hbnd.2⟩).isLt
    omega
  · simp only [hc, ↓reduceIte]; exact hp

private noncomputable def swapPeakSecondAt {n : ℕ} (i₀ : Fin (2 * n))
    (p : LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n) :
    LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n :=
  ⟨p.1, fun i ↦
    if i = i₀ then
      let hv := prefixDigraphState_valid p i.castSucc
      have hge1 := p.1.2.1 i.castSucc; have hs := almostDyckHeight_castSucc_succ p.1.1 i
      have hfall : p.1.1 i = false → 0 ≤ almostDyckHeight p.1.1 i.castSucc := fun hf ↦ by
        have := p.1.2.1 i.succ; rw [hf] at hs
        simp only [Bool.false_eq_true, ↓reduceIte] at hs; omega
      mkSecondStepLabel _ _
        (variantSwapPair _ i hv.1 (p.1.1 i) (secondStepLabelVal (p.2 i))) hge1
        (variantSwapPair_bound hv.1 (by simpa [Fin.val_castSucc] using hv.2) hfall
          (secondStepLabelVal_bound hge1 hfall (p.2 i)))
    else p.2 i⟩

private theorem swapPeakSecondAt_val {n : ℕ} (i₀ : Fin (2 * n))
    (p : LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n) (i : Fin (2 * n)) :
    secondStepLabelVal ((swapPeakSecondAt i₀ p).2 i) =
      if i = i₀ then
        variantSwapPair (prefixDigraphState p i.castSucc) i
          (prefixDigraphState_valid p i.castSucc).1 (p.1.1 i) (secondStepLabelVal (p.2 i))
      else secondStepLabelVal (p.2 i) := by
  dsimp only [swapPeakSecondAt]
  by_cases hi : i = i₀
  · simp only [hi, ↓reduceIte, secondStepLabelVal_mkSecondStepLabel]
  · simp only [hi, ↓reduceIte]

private theorem swapPeakSecondAt_involutive {n : ℕ} (i₀ : Fin (2 * n)) :
    Function.Involutive (swapPeakSecondAt i₀) := fun p ↦ by
  have hst : prefixDigraphState (swapPeakSecondAt i₀ p) i₀.castSucc =
      prefixDigraphState p i₀.castSucc :=
    prefixDigraphState_congr fun j hj ↦ ⟨rfl, by
      have hj_ne : j ≠ i₀ := ne_of_lt (Fin.castSucc_lt_castSucc_iff.mp hj)
      rw [swapPeakSecondAt_val, ite_eq_right hj_ne]⟩
  refine labeledAlmostDyck_ext rfl fun i ↦ ?_
  rw [swapPeakSecondAt_val]
  by_cases hi : i = i₀
  · subst hi
    rw [ite_eq_left rfl]
    change variantSwapPair (prefixDigraphState (swapPeakSecondAt i p) i.castSucc) i _
      (p.1.1 i) (secondStepLabelVal ((swapPeakSecondAt i p).2 i)) = _
    rw [swapPeakSecondAt_val, ite_eq_left rfl,
      variantSwapPair_congr i _ (prefixDigraphState_valid p i.castSucc).1 hst,
      variantSwapPair_involutive]
  · rw [ite_eq_right hi, swapPeakSecondAt_val, ite_eq_right hi]

private noncomputable def swapPeakSecondAtEquiv {n : ℕ} (i₀ : Fin (2 * n)) :
    LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n ≃
      LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n :=
  (swapPeakSecondAt_involutive i₀).toPerm (swapPeakSecondAt i₀)

private noncomputable def variantGaugeFrom (n : ℕ) :
    ℕ → LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n ≃
      LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n
  | 0 => Equiv.refl _
  | m + 1 =>
      (if hm : m < 2 * n then swapPeakSecondAtEquiv ⟨m, hm⟩ else Equiv.refl _).trans
        (variantGaugeFrom n m)

private theorem variantGaugeFrom_spec {n : ℕ} (m : ℕ) (hm_le : m ≤ 2 * n)
    (p : LabeledAlmostDyckPath SecondRiseLabel SecondFallLabel n) :
    (variantGaugeFrom n m p).1 = p.1 ∧
      ∀ i : Fin (2 * n), secondStepLabelVal ((variantGaugeFrom n m p).2 i) =
        if i.val < m then
          variantSwapPair (prefixDigraphState p i.castSucc) i
            (prefixDigraphState_valid p i.castSucc).1 (p.1.1 i) (secondStepLabelVal (p.2 i))
        else secondStepLabelVal (p.2 i) := by
  induction m generalizing p with
  | zero => simp [variantGaugeFrom]
  | succ m ih =>
    have hm : m < 2 * n := by omega
    let i₀ : Fin (2 * n) := ⟨m, hm⟩
    let p' := swapPeakSecondAt i₀ p
    have heq_apply : variantGaugeFrom n (m + 1) p = variantGaugeFrom n m p' := by
      simp [variantGaugeFrom, hm, swapPeakSecondAtEquiv, i₀, p']
    rw [heq_apply]
    obtain ⟨h1, h2⟩ := ih (by omega) p'
    refine ⟨h1, fun i ↦ ?_⟩
    rw [h2 i]
    have hp'_path : p'.1.1 = p.1.1 := rfl
    rcases lt_trichotomy i.val m with hlt | heq | hgt
    · have hlt' : i.val < m + 1 := by omega
      have hne : i ≠ i₀ := fun h ↦ absurd (congrArg Fin.val h) (by simp [i₀]; omega)
      have hst : prefixDigraphState p' i.castSucc = prefixDigraphState p i.castSucc :=
        prefixDigraphState_congr fun j hj ↦ ⟨rfl, by
          have hj_lt : j.val < i.val := Fin.castSucc_lt_castSucc_iff.mp hj
          have hj_ne : j ≠ i₀ := fun h ↦ absurd (congrArg Fin.val h) (by simp [i₀]; omega)
          rw [swapPeakSecondAt_val, ite_eq_right hj_ne]⟩
      simp only [hlt, hlt', ↓reduceIte, hp'_path]
      change variantSwapPair (prefixDigraphState p' i.castSucc) i _ (p.1.1 i)
        (secondStepLabelVal (p'.2 i)) = _
      rw [swapPeakSecondAt_val, ite_eq_right hne,
        variantSwapPair_congr i _ (prefixDigraphState_valid p i.castSucc).1 hst]
    · have hi_eq : i = i₀ := Fin.ext heq
      subst hi_eq
      have hnot : ¬ i₀.val < m := by simp [i₀]
      have hlt' : i₀.val < m + 1 := by simp [i₀]
      rw [ite_eq_right hnot, ite_eq_left hlt']
      change secondStepLabelVal ((swapPeakSecondAt i₀ p).2 i₀) = _
      rw [swapPeakSecondAt_val, ite_eq_left rfl]
    · have hn1 : ¬ i.val < m := by omega
      have hn2 : ¬ i.val < m + 1 := by omega
      have hne : i ≠ i₀ := fun h ↦ absurd (congrArg Fin.val h) (by simp [i₀]; omega)
      rw [ite_eq_right hn1, ite_eq_right hn2]
      change secondStepLabelVal ((swapPeakSecondAt i₀ p).2 i) = _
      rw [swapPeakSecondAt_val, ite_eq_right hne]

/-- **Section 7.5 Remark 2** (L11910--11919): the variant master polynomial
`secondMasterPolyVariant` has the exact same T-fraction as `secondMasterPoly`. -/
theorem secondMasterPolyVariant_tFraction {R : Type*} [CommRing R] (a : ℕ → R)
    (b c d : ℕ → ℕ → R) (e f : ℕ → R) (lam : R) :
    (PowerSeries.mk fun n ↦ secondMasterPolyVariant a b c d e f lam n) =
      tFraction (secondMasterAlpha a b c d e f lam) (secondMasterDelta e f lam) := by
  classical
  let oddFn : ∀ k, SecondFallLabel (2 * k + 1) → R := fun k y ↦
    let p := secondFallSuccEquiv (2 * k) y
    (if p.2.val = 0 then lam else 1) * b (k - p.1.val) p.1.val
  have hodd : ∀ k, (∑ y : SecondFallLabel (2 * k + 1), oddFn k y) =
      (lam + (k : R)) * ∑ ξ ∈ Finset.range (k + 1), b (k - ξ) ξ := fun k ↦ by
    rw [← (secondFallSuccEquiv (2 * k)).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [oddFn, Equiv.apply_symm_apply, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j = 0 then lam else (1 : R)),
      Fin.sum_univ_eq_sum_range (fun ξ ↦ b (k - ξ) ξ)]
    have h1 : (2 * k + 1) / 2 + 1 = k + 1 := by omega
    have h2 : (if Even (2 * k + 1) then 1 else (2 * k + 1) / 2 + 1) = k + 1 := by
      rw [ite_eq_right (Nat.not_even_two_mul_add_one k)]; exact h1
    rw [h2, h1, sum_range_ite_zero]
  simpa only [secondMasterPolyVariant_def] using
    masterPolyGen_tFraction a b c d e f lam oddFn hodd (fun n ↦ variantGaugeFrom n (2 * n))
      (fun σ i ↦ b (ucrossAt' σ.1 i) (unestAt' σ.1 i))
      (fun σ ↦ (variantGaugeFrom_spec (2 * _) le_rfl (dpermToSecondLabeled σ)).1)
      (fun σ i hnp ↦ by
        have hnc : ¬ (dpermStep σ i = false ∧ IsEvenPos i) := fun ⟨hf, he⟩ ↦ hnp (by
          rw [(dperm_parities_of_cycle_type σ.2 i).1]
          have hso := (dpermStep_eq_false_iff σ i).mp hf
          exact ⟨fun hfix ↦
            not_isOddPos_and_isEvenPos i ⟨(σ.1.symm_apply_eq.mpr hfix.symm) ▸ hso, he⟩,
            hso, he⟩)
        have hs := (variantGaugeFrom_spec (2 * _) le_rfl (dpermToSecondLabeled σ)).2 i
        have hval : secondStepLabelVal ((dpermToSecondLabeled σ).2 i) = secondLabel σ i :=
          secondStepLabelVal_dpermSecondStepLabel σ i
        simp only [i.isLt, ↓reduceIte, dpermToSecondLabeled_fst_val,
          variantSwapPair, hnc] at hs
        exact hs.trans hval)
      (@fun n σ i hi ↦ by
        have hp := (mem_cpeakSet σ.1 i).mp hi
        obtain ⟨_, hso, he⟩ := ((dperm_parities_of_cycle_type σ.2 i).1).mp hp
        have hstep : dpermStep σ i = false := (dpermStep_eq_false_iff σ i).mpr hso
        let k := freeTopCount σ.1 i.succ
        have hh1 : almostDyckHeight (dpermStep σ) i.succ = 2 * (k : ℤ) := by
          rw [dpermHeight_succ_eq, ite_eq_right ((not_isOddPos_iff_isEvenPos i).mpr he)]
        have hh0 : almostDyckHeight (dpermStep σ) i.castSucc = 2 * (k : ℤ) + 1 := by
          have hs := almostDyckHeight_castSucc_succ (dpermStep σ) i
          rw [hh1, hstep] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs; omega
        have hev_st := even_secondLabel_stats σ he hh1
        have hun := hev_st.2.2.2.2.1 hp
        have hucr := (hev_st.2.2.2.2.2 hp).2
        obtain ⟨h1, h2, hmax_iff⟩ := isCyclePeakMax_iff_peakCloserFinEquiv σ hp
        let q := variantGaugeFrom n (2 * n) (dpermToSecondLabeled σ)
        obtain ⟨hq_path, hq_spec⟩ :=
          variantGaugeFrom_spec (2 * n) le_rfl (dpermToSecondLabeled σ)
        have hspec := hq_spec i
        have hval : secondStepLabelVal ((dpermToSecondLabeled σ).2 i) = secondLabel σ i :=
          secondStepLabelVal_dpermSecondStepLabel σ i
        rw [hval, secondLabel_def] at hspec
        simp only [i.isLt, ↓reduceIte, dpermToSecondLabeled_fst_val, variantSwapPair, hstep, he,
          and_self] at hspec
        rw [dite_eq_left ⟨h1, h2⟩] at hspec
        have hq1 : (secondStepLabelVal (q.2 i)).1 = secondLabel1 σ i := congrArg Prod.fst hspec
        have hq2 : (secondStepLabelVal (q.2 i)).2 = 0 ↔ IsCyclePeakMax σ.1 i := by
          rw [congrArg Prod.snd hspec]
          change (Equiv.swap ((peakCloserFinEquiv _ _).symm ⟨secondLabel1 σ i, h1⟩)
            ⟨0, Nat.zero_lt_of_lt h2⟩ ⟨secondLabel2 σ i, h2⟩).val =
            (⟨0, Nat.zero_lt_of_lt h2⟩ : Fin _).val ↔ IsCyclePeakMax σ.1 i
          rw [← Fin.ext_iff, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right, Equiv.eq_symm_apply,
            eq_comm]
          exact hmax_iff.symm
        have hq_step : q.1.1 = dpermStep σ :=
          (congrArg Subtype.val hq_path).trans (dpermToSecondLabeled_fst_val σ)
        have htn : (almostDyckHeight q.1.1 i.castSucc + 1).toNat = (2 * k) + 2 := by
          rw [hq_step]; omega
        have hstep' : q.1.1 i = false := by rw [hq_step, hstep]
        rw [almostDyckStepWeight_of_fall_add_two _ _ _ _ htn hstep' (q.2 i),
          masterWtBGen_two_mul_add_one]
        obtain ⟨hf1, hf2⟩ := secondFallSuccEquiv_almostDyckFallCast htn hstep' (q.2 i)
        dsimp only [oddFn]
        rw [hf1, hf2]
        simp only [q, hq2, hq1]; rw [hucr, hun])

/-- Equality `secondMasterPolyVariant = secondMasterPoly` deduced from their common T-fraction
(§7.5 Remark 2, L11910--11919). -/
theorem secondMasterPolyVariant_eq_secondMasterPoly {R : Type*} [CommRing R] (a : ℕ → R)
    (b c d : ℕ → ℕ → R) (e f : ℕ → R) (lam : R) (n : ℕ) :
    secondMasterPolyVariant a b c d e f lam n = secondMasterPoly a b c d e f lam n := by
  have h := (secondMasterPolyVariant_tFraction a b c d e f lam).trans
    (secondMasterPoly_tFraction a b c d e f lam).symm
  simpa [coeff_mk] using congrArg (coeff n) h

end

end Papers.arxiv_2212_07232
