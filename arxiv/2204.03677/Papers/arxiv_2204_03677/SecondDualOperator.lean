module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Martin Vrabec, "Bispectrality
   of $AG_2$ Calogero-Moser-Sutherland system", arXiv:2204.03677 (v1),
   https://arxiv.org/abs/2204.03677, DOI: https://doi.org/10.1007/s11040-022-09440-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03677.SecondDualResidues
import all Papers.arxiv_2204_03677.MacdonaldRuijsenaars

/-!
# Second Dual Difference Operator $\mathcal{D}_2$: Off-Axiomatics and Ring Preservation

This module completes, under standard Lean axioms, Theorem 6.2 of
Feigin and Vrabec: the second dual difference operator `ag2SecondDualOp ω m` satisfies the
off-axiomatics condition `SatisfiesOffAxiomatics` on all reduced positive $AG_2$ roots, admits
global entire application `HasEntireApplication (ag2SecondDualOp ω m) p`, and preserves the
quasi-invariant ring `ag2QuasiInvariantSubring ω m`.

## Main declarations

* `satisfiesOffAxiomatics_ag2SecondCoeff_ag2Beta_zero`,
  `satisfiesOffAxiomatics_ag2SecondCoeff_ag2Alpha_zero`,
  `satisfiesOffAxiomatics_ag2SecondCoeff`: off-axiomatics condition across $\beta_1$, $\alpha_1$,
  and all reduced positive $G_2$ roots.
* `hasEntireApplication_ag2SecondDualOp`,
  `applyEntire_ag2SecondDualOp_mem_ag2QuasiInvariantSubring`: global entire extension and
  preservation of $\mathcal{R}^a_{AG_2}$ under `ag2SecondDualOp ω m` (Theorem 6.2).

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`),
Section 6 (, lines 1136–1206):

* Line 1205: `satisfiesOffAxiomatics_ag2SecondCoeff_ag2Beta_zero`,
  `satisfiesOffAxiomatics_ag2SecondCoeff_ag2Alpha_zero`, `satisfiesOffAxiomatics_ag2SecondCoeff`.
* Lines 1136–1138, 1205–1206: `hasEntireApplication_ag2SecondDualOp`,
  `applyEntire_ag2SecondDualOp_mem_ag2QuasiInvariantSubring`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_03677

/-! ### 3. Off-Axiomatics Hyperplane Conditions -/

section OffAxiomatics

private def noPoleLt (k₀ : Fin 6) (t₀ : ℕ) : List (Fin 6 × ℚ × ℚ) → Bool
  | [] => true
  | hd :: tl => (hd.1 != k₀ || decide (hd.2.1 < (t₀ : ℚ))) && noPoleLt k₀ t₀ tl

private lemma forall_of_noPoleLt {k₀ : Fin 6} {t₀ t : ℕ} (ht : t₀ ≤ t)
    {M : List (Fin 6 × ℚ × ℚ)} (h : noPoleLt k₀ t₀ M = true) :
    ∀ x ∈ M, x.1 ≠ k₀ ∨ x.2.1 ≠ (t : ℚ) := by
  induction M with
  | nil => simp
  | cons hd tl ih =>
    simp only [noPoleLt, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · rcases h.1 with hne | hlt
      · exact Or.inl hne
      · exact Or.inr (ne_of_lt (lt_of_lt_of_le hlt (Nat.cast_le.mpr ht)))
    · exact ih h.2 x hx

private lemma offAx_zero_of_list {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {α : Fin 2 → ℂ} {k₀ : Fin 6} (hk₀ : posRootVec ω k₀ = α)
    {t : ℕ} (t₀ : ℕ) (ht₀ : t₀ ≤ t) (κ : ℂ) {τ : Fin 2 → ℂ}
    (M : List (Fin 6 × ℚ × ℚ))
    (hτ : ag2SecondCoeff ω m τ = algebraMap ℂ (RatFuncn 2) κ * listProdRatFactor ω M)
    (hno : noPoleLt k₀ t₀ M = true)
    (hzero : ∃ r₀ : ℚ, (k₀, r₀, (t : ℚ)) ∈ M) :
    restrHyperplane α ((t : ℂ) * bilinPair α α) (ag2SecondCoeff ω m τ) = 0 := by
  subst hk₀
  exact restrHyperplane_ag2SecondCoeff_eq_zero_of_list hω hm k₀ t κ M hτ
    (forall_of_noPoleLt ht₀ hno) hzero

private lemma offAx_ag2Beta_bounds {m : ℕ} (hm : 1 ≤ m) {A : Finset ℕ}
    (hA : A = Finset.Icc 1 (3 * m) ∪ {3 * m + 2}) {t : ℕ} (ht : t ∈ A)
    {b : ℤ} (hb_ge : -4 ≤ b)
    (hns : ¬ MemSignedShifts A ((t : ℂ) + (b : ℂ)))
    (hne0 : (t : ℂ) + (b : ℂ) ≠ 0) :
    (1 ≤ t ∧ t ≤ 3 * m ∨ t = 3 * m + 2) ∧
      ((t : ℤ) + b = 3 * (m : ℤ) + 1 ∨ 3 * (m : ℤ) + 3 ≤ (t : ℤ) + b) := by
  subst hA
  simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at ht
  refine ⟨ht, ?_⟩
  have h1t : 1 ≤ t := by rcases ht with ⟨h1, _⟩ | rfl <;> omega
  set z : ℤ := (t : ℤ) + b
  have hz0 : z ≠ 0 := fun h0 ↦ hne0 (by exact_mod_cast h0)
  have hnot : ∀ u : ℕ, (1 ≤ u ∧ u ≤ 3 * m ∨ u = 3 * m + 2) → z ≠ (u : ℤ) ∧ z ≠ -(u : ℤ) := by
    intro u hu
    refine ⟨fun heq ↦ hns ⟨u, ?_, Or.inl (by exact_mod_cast heq)⟩,
            fun heq ↦ hns ⟨u, ?_, Or.inr (by exact_mod_cast heq)⟩⟩ <;>
      simpa only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]
  have hpos : 0 < z := by
    by_contra hle
    have hz_neg : z ≤ -1 := by omega
    have hu_mem : 1 ≤ z.natAbs ∧ z.natAbs ≤ 3 * m ∨ z.natAbs = 3 * m + 2 :=
      Or.inl ⟨by omega, by omega⟩
    exact (hnot z.natAbs hu_mem).2 (by omega)
  by_contra hbad
  have huz : 1 ≤ z.natAbs ∧ z.natAbs ≤ 3 * m ∨ z.natAbs = 3 * m + 2 := by omega
  exact (hnot z.natAbs huz).1 (by omega)

private lemma offAx_ag2Alpha_bounds {m : ℕ} (hm : 1 ≤ m) {A : Finset ℕ}
    (hA : A = Finset.Icc 1 m) {t : ℕ} (ht : t ∈ A)
    {b : ℤ} (hb_ge : -2 ≤ b)
    (hns : ¬ MemSignedShifts A ((t : ℂ) + (b : ℂ)))
    (hne0 : (t : ℂ) + (b : ℂ) ≠ 0) :
    (1 ≤ t ∧ t ≤ m) ∧ (m : ℤ) + 1 ≤ (t : ℤ) + b := by
  subst hA
  rw [Finset.mem_Icc] at ht
  refine ⟨ht, ?_⟩
  set z : ℤ := (t : ℤ) + b
  have hz0 : z ≠ 0 := fun h0 ↦ hne0 (by exact_mod_cast h0)
  have hnot : ∀ u : ℕ, (1 ≤ u ∧ u ≤ m) → z ≠ (u : ℤ) ∧ z ≠ -(u : ℤ) := by
    intro u hu
    refine ⟨fun heq ↦ hns ⟨u, Finset.mem_Icc.mpr hu, Or.inl (by exact_mod_cast heq)⟩,
            fun heq ↦ hns ⟨u, Finset.mem_Icc.mpr hu, Or.inr (by exact_mod_cast heq)⟩⟩
  have hpos : 0 < z := by
    by_contra hle
    exact (hnot 1 ⟨le_rfl, hm⟩).2 (by omega)
  by_contra hbad
  exact (hnot z.natAbs (by omega)).1 (by omega)

private lemma offAx_ag2Beta_zero_vacuous {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {τ : Fin 2 → ℂ} (hτ : τ ∈ twoAG2Shifts ω) (b : ℤ) (hb_ge : -4 ≤ b) (hb_le : b ≠ -1 ∧ b ≤ 0)
    (hcor : bilinPair τ (coroot ((2 : ℂ) • ag2Beta ω 0)) = (b : ℂ)) :
    SatisfiesOffAxiomaticsAt (twoAG2Shifts ω) (ag2Config ω hω m hm).axiomShifts
      (ag2SecondCoeff ω m) (ag2Beta ω 0) τ := by
  have hβ_red : ag2Beta ω 0 ∈ (ag2Config ω hω m hm).reducedPosRoots :=
    posRootVec_three ω ▸ posRootVec_mem_reducedPosRoots hω hm 3
  rw [satisfiesOffAxiomaticsAt_iff_of_singularityCond
    (satisfiesSingularityCond_ag2SecondCoeff hω m hm) hβ_red hτ]
  intro t ht hns hne0
  exfalso
  rw [hcor] at hns hne0
  obtain ⟨ht_b, hz_b⟩ := offAx_ag2Beta_bounds hm (ag2Config_axiomShifts_ag2Beta ω hω m hm 0)
    ht hb_ge hns hne0
  omega

private lemma offAx_ag2Alpha_zero_vacuous {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {τ : Fin 2 → ℂ} (hτ : τ ∈ twoAG2Shifts ω) (b : ℤ) (hb_ge : -2 ≤ b) (hb_le : b ≤ 0)
    (hcor : bilinPair τ (coroot ((2 : ℂ) • ag2Alpha ω 0)) = (b : ℂ)) :
    SatisfiesOffAxiomaticsAt (twoAG2Shifts ω) (ag2Config ω hω m hm).axiomShifts
      (ag2SecondCoeff ω m) (ag2Alpha ω 0) τ := by
  have hα_red : ag2Alpha ω 0 ∈ (ag2Config ω hω m hm).reducedPosRoots :=
    posRootVec_zero ω ▸ posRootVec_mem_reducedPosRoots hω hm 0
  rw [satisfiesOffAxiomaticsAt_iff_of_singularityCond
    (satisfiesSingularityCond_ag2SecondCoeff hω m hm) hα_red hτ]
  intro t ht hns hne0
  exfalso
  rw [hcor] at hns hne0
  obtain ⟨ht_b, hz_b⟩ := offAx_ag2Alpha_bounds hm (ag2Config_axiomShifts_ag2Alpha ω hω m hm 0)
    ht hb_ge hns hne0
  omega

private lemma offAx_ag2Beta_zero_list {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {τ : Fin 2 → ℂ} (hτ : τ ∈ twoAG2Shifts ω) (b : ℤ) (hb_ge : -4 ≤ b)
    (hcor : bilinPair τ (coroot ((2 : ℂ) • ag2Beta ω 0)) = (b : ℂ))
    (t₀ : ℕ) (κ : ℂ) (M : List (Fin 6 × ℚ × ℚ))
    (hcoeff : ag2SecondCoeff ω m τ = algebraMap ℂ (RatFuncn 2) κ * listProdRatFactor ω M)
    (hno : noPoleLt 3 t₀ M = true)
    (hzero : ∀ t : ℕ, (1 ≤ t ∧ t ≤ 3 * m ∨ t = 3 * m + 2) →
      ((t : ℤ) + b = 3 * (m : ℤ) + 1 ∨ 3 * (m : ℤ) + 3 ≤ (t : ℤ) + b) →
      t₀ ≤ t ∧ ∃ r₀ : ℚ, (3, r₀, (t : ℚ)) ∈ M) :
    SatisfiesOffAxiomaticsAt (twoAG2Shifts ω) (ag2Config ω hω m hm).axiomShifts
      (ag2SecondCoeff ω m) (ag2Beta ω 0) τ := by
  have hβ_red : ag2Beta ω 0 ∈ (ag2Config ω hω m hm).reducedPosRoots :=
    posRootVec_three ω ▸ posRootVec_mem_reducedPosRoots hω hm 3
  rw [satisfiesOffAxiomaticsAt_iff_of_singularityCond
    (satisfiesSingularityCond_ag2SecondCoeff hω m hm) hβ_red hτ]
  intro t ht hns hne0
  rw [hcor] at hns hne0
  obtain ⟨ht_b, hz_b⟩ := offAx_ag2Beta_bounds hm (ag2Config_axiomShifts_ag2Beta ω hω m hm 0)
    ht hb_ge hns hne0
  obtain ⟨ht₀, hz₀⟩ := hzero t ht_b hz_b
  exact Or.inl (offAx_zero_of_list hω hm (posRootVec_three ω) t₀ ht₀ κ M hcoeff hno hz₀)

private lemma offAx_ag2Alpha_zero_list {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {τ : Fin 2 → ℂ} (hτ : τ ∈ twoAG2Shifts ω) (b : ℤ) (hb_ge : -2 ≤ b)
    (hcor : bilinPair τ (coroot ((2 : ℂ) • ag2Alpha ω 0)) = (b : ℂ))
    (t₀ : ℕ) (κ : ℂ) (M : List (Fin 6 × ℚ × ℚ))
    (hcoeff : ag2SecondCoeff ω m τ = algebraMap ℂ (RatFuncn 2) κ * listProdRatFactor ω M)
    (hno : noPoleLt 0 t₀ M = true)
    (hzero : ∀ t : ℕ, (1 ≤ t ∧ t ≤ m) → (m : ℤ) + 1 ≤ (t : ℤ) + b →
      t₀ ≤ t ∧ ∃ r₀ : ℚ, (0, r₀, (t : ℚ)) ∈ M) :
    SatisfiesOffAxiomaticsAt (twoAG2Shifts ω) (ag2Config ω hω m hm).axiomShifts
      (ag2SecondCoeff ω m) (ag2Alpha ω 0) τ := by
  have hα_red : ag2Alpha ω 0 ∈ (ag2Config ω hω m hm).reducedPosRoots :=
    posRootVec_zero ω ▸ posRootVec_mem_reducedPosRoots hω hm 0
  rw [satisfiesOffAxiomaticsAt_iff_of_singularityCond
    (satisfiesSingularityCond_ag2SecondCoeff hω m hm) hα_red hτ]
  intro t ht hns hne0
  rw [hcor] at hns hne0
  obtain ⟨ht_b, hz_b⟩ := offAx_ag2Alpha_bounds hm (ag2Config_axiomShifts_ag2Alpha ω hω m hm 0)
    ht hb_ge hns hne0
  obtain ⟨ht₀, hz₀⟩ := hzero t ht_b hz_b
  exact Or.inl (offAx_zero_of_list hω hm (posRootVec_zero ω) t₀ ht₀ κ M hcoeff hno hz₀)

/-- Off-axiomatics condition for `ag2SecondCoeff ω m` along $\beta_1$. -/
theorem satisfiesOffAxiomatics_ag2SecondCoeff_ag2Beta_zero {ω : ℂ} (hω : ω ≠ 0) (m : ℕ)
    (hm : 1 ≤ m) :
    SatisfiesOffAxiomatics (twoAG2Shifts ω) (ag2Config ω hω m hm).axiomShifts
      (ag2SecondCoeff ω m) (ag2Beta ω 0) := by
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  let offAx := SatisfiesOffAxiomaticsAt (twoAG2Shifts ω) (ag2Config ω hω m hm).axiomShifts
    (ag2SecondCoeff ω m) (ag2Beta ω 0)
  let sα := orthoReflectEquiv (ag2Alpha ω 0) (bilinPair_ag2Alpha_self_ne_zero hω 0)
  have hsα_mem : sα ∈ weylGroup (ag2Config ω hω m hm) := sA0_mem_weylGroup hω hm
  have hsα_fix : sα (ag2Beta ω 0) = ag2Beta ω 0 := orthoReflect_ag2Alpha_zero_ag2Beta_zero ω
  have hsym : ∀ {τ}, τ ∈ twoAG2Shifts ω → offAx τ → offAx (sα τ) := fun hτ h ↦
    (satisfiesOffAxiomaticsAt_weylGroup_iff_of_fix (isWeylInvariantShifts_twoAG2Shifts hω m hm)
      (satisfiesSymmetryCond_ag2SecondCoeff hω m hm) hsα_mem hsα_fix hτ).mpr h
  have h_4b0 : offAx ((4 : ℂ) • ag2Beta ω 0) := by
    refine offAx_ag2Beta_zero_list hω hm (four_smul_ag2Beta_mem_twoAG2Shifts ω 0)
      4 (by norm_num) ?_ 1 (8 * ω ^ 2) (list4b0 m) (coeff_4b0_eq_listProd hω m)
      (by norm_num [noPoleLt, list4b0_def, bne_iff_ne, decide_eq_true_eq]) fun t ht_b hz_b ↦ ?_
    · rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Beta_self]
      field_simp [hsq]; norm_num
    · refine ⟨by rcases ht_b with ⟨h1, _⟩ | rfl <;> omega, ?_⟩
      rcases (by rcases ht_b with ⟨h1, h2⟩ | rfl <;> omega :
          (t : ℤ) = 3 * (m : ℤ) - 3 ∨ (t : ℤ) = 3 * (m : ℤ) - 1 ∨
          (t : ℤ) = 3 * (m : ℤ) ∨ (t : ℤ) = 3 * (m : ℤ) + 2) with h | h | h | h
      · have hq : (t : ℚ) = 3 * (m : ℚ) - 3 := by exact_mod_cast h
        exact ⟨-3, by simp [list4b0_def, hq]⟩
      · have hq : (t : ℚ) = 3 * (m : ℚ) - 1 := by exact_mod_cast h
        exact ⟨-1, by simp [list4b0_def, hq]⟩
      · have hq : (t : ℚ) = 3 * (m : ℚ) := by exact_mod_cast h
        exact ⟨-2, by simp [list4b0_def, hq]⟩
      · have hq : (t : ℚ) = 3 * (m : ℚ) + 2 := by exact_mod_cast h
        exact ⟨0, by simp [list4b0_def, hq]⟩
  have h_n4b0 : offAx (-((4 : ℂ) • ag2Beta ω 0)) :=
    offAx_ag2Beta_zero_vacuous hω hm (neg_four_smul_ag2Beta_mem_twoAG2Shifts ω 0)
      (-4) (by norm_num) (by norm_num) (by
        rw [bilinPair_coroot_two_smul, bilinPair_neg_left, bilinPair_smul_left,
          bilinPair_ag2Beta_self]
        field_simp [hsq]; norm_num)
  have h_4b1 : offAx ((4 : ℂ) • ag2Beta ω 1) := by
    refine offAx_ag2Beta_zero_list hω hm (four_smul_ag2Beta_mem_twoAG2Shifts ω 1)
      2 (by norm_num) ?_ 1 (8 * ω ^ 2) (applyRootPerm perm_wBA (list4b0 m))
      (coeff_four_smul_ag2Beta_one hω hm)
      (by norm_num [noPoleLt, applyRootPerm_def, list4b0_def, perm_wBA_def,
        bne_iff_ne, decide_eq_true_eq])
      fun t ht_b hz_b ↦ ?_
    · rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
        bilinPair_ag2Beta_zero_one, bilinPair_ag2Beta_self]
      field_simp [hsq]; norm_num
    · refine ⟨by rcases ht_b with ⟨h1, _⟩ | rfl <;> omega, ?_⟩
      rcases (by rcases ht_b with ⟨h1, h2⟩ | rfl <;> omega :
          (t : ℤ) = 3 * (m : ℤ) - 1 ∨ (t : ℤ) = 3 * (m : ℤ) + 2) with h | h
      · have hq : (t : ℚ) = 3 * (m : ℚ) - 1 := by exact_mod_cast h
        exact ⟨-1, by simp [applyRootPerm_def, list4b0_def, perm_wBA_def, hq]⟩
      · have hq : (t : ℚ) = 3 * (m : ℚ) + 2 := by exact_mod_cast h
        exact ⟨0, by simp [applyRootPerm_def, list4b0_def, perm_wBA_def, hq]⟩
  have h_n4b1 : offAx (-((4 : ℂ) • ag2Beta ω 1)) :=
    offAx_ag2Beta_zero_vacuous hω hm (neg_four_smul_ag2Beta_mem_twoAG2Shifts ω 1)
      (-2) (by norm_num) (by norm_num) (by
        rw [bilinPair_coroot_two_smul, bilinPair_neg_left, bilinPair_smul_left, bilinPair_comm,
          bilinPair_ag2Beta_zero_one, bilinPair_ag2Beta_self]
        field_simp [hsq]; norm_num)
  have h_2b0 : offAx ((2 : ℂ) • ag2Beta ω 0) := by
    refine offAx_ag2Beta_zero_list hω hm (two_smul_ag2Beta_mem_twoAG2Shifts ω 0)
      2 (by norm_num) ?_ 2 (9 * (m : ℂ) * (m + 1 : ℂ) * ω ^ 2) (list2b0 m)
      (coeff_2b0_eq_listProd hω m)
      (by norm_num [noPoleLt, list2b0_def, bne_iff_ne, decide_eq_true_eq]) fun t ht_b hz_b ↦ ?_
    · rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Beta_self]
      field_simp [hsq]; norm_num
    · refine ⟨by rcases ht_b with ⟨h1, _⟩ | rfl <;> omega, ?_⟩
      rcases (by rcases ht_b with ⟨h1, h2⟩ | rfl <;> omega :
          (t : ℤ) = 3 * (m : ℤ) - 1 ∨ (t : ℤ) = 3 * (m : ℤ) + 2) with h | h
      · have hq : (t : ℚ) = 3 * (m : ℚ) - 1 := by exact_mod_cast h
        exact ⟨-1, by simp [list2b0_def, hq]⟩
      · have hq : (t : ℚ) = 3 * (m : ℚ) + 2 := by exact_mod_cast h
        exact ⟨0, by simp [list2b0_def, hq]⟩
  have h_n2b0 : offAx (-((2 : ℂ) • ag2Beta ω 0)) :=
    offAx_ag2Beta_zero_vacuous hω hm (neg_two_smul_ag2Beta_mem_twoAG2Shifts ω 0)
      (-2) (by norm_num) (by norm_num) (by
        rw [bilinPair_coroot_two_smul, bilinPair_neg_left, bilinPair_smul_left,
          bilinPair_ag2Beta_self]
        field_simp [hsq]; norm_num)
  have h_2b1 : offAx ((2 : ℂ) • ag2Beta ω 1) := by
    refine offAx_ag2Beta_zero_list hω hm (two_smul_ag2Beta_mem_twoAG2Shifts ω 1)
      1 (by norm_num) ?_ 3 (9 * (m : ℂ) * (m + 1 : ℂ) * ω ^ 2) (applyRootPerm perm_wBA (list2b0 m))
      (coeff_two_smul_ag2Beta_one hω hm)
      (by norm_num [noPoleLt, applyRootPerm_def, list2b0_def, perm_wBA_def,
        bne_iff_ne, decide_eq_true_eq])
      fun t ht_b hz_b ↦ ?_
    · rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
        bilinPair_ag2Beta_zero_one, bilinPair_ag2Beta_self]
      field_simp [hsq]; norm_num
    · refine ⟨by rcases ht_b with ⟨h1, _⟩ | rfl <;> omega, ?_⟩
      rcases (by rcases ht_b with ⟨h1, h2⟩ | rfl <;> omega :
          (t : ℤ) = 3 * (m : ℤ) ∨ (t : ℤ) = 3 * (m : ℤ) + 2) with h | h
      · have hq : (t : ℚ) = 3 * (m : ℚ) := by exact_mod_cast h
        exact ⟨1, by simp [applyRootPerm_def, list2b0_def, perm_wBA_def, hq]⟩
      · have hq : (t : ℚ) = 3 * (m : ℚ) + 2 := by exact_mod_cast h
        exact ⟨0, by simp [applyRootPerm_def, list2b0_def, perm_wBA_def, hq]⟩
  have h_n2b1 : offAx (-((2 : ℂ) • ag2Beta ω 1)) := by
    refine offAx_ag2Beta_zero_list hω hm (neg_two_smul_ag2Beta_mem_twoAG2Shifts ω 1)
      (-1) (by norm_num) ?_ 5 (9 * (m : ℂ) * (m + 1 : ℂ) * ω ^ 2)
      (applyRootPerm perm_wAA (list2b0 m)) (coeff_neg_two_smul_ag2Beta_one hω hm)
      (by norm_num [noPoleLt, applyRootPerm_def, list2b0_def, perm_wAA_def,
        bne_iff_ne, decide_eq_true_eq])
      fun t ht_b hz_b ↦ ?_
    · rw [bilinPair_coroot_two_smul, bilinPair_neg_left, bilinPair_smul_left, bilinPair_comm,
        bilinPair_ag2Beta_zero_one, bilinPair_ag2Beta_self]
      field_simp [hsq]; norm_num
    · have ht_eq : (t : ℤ) = 3 * (m : ℤ) + 2 := by
        rcases ht_b with ⟨h1, h2⟩ | rfl <;> omega
      have hq : (t : ℚ) = 3 * (m : ℚ) + 2 := by exact_mod_cast ht_eq
      exact ⟨by omega, 2, by simp [applyRootPerm_def, list2b0_def, perm_wAA_def, hq]⟩
  have h_2a0 : offAx ((2 : ℂ) • ag2Alpha ω 0) :=
    offAx_ag2Beta_zero_vacuous hω hm (two_smul_ag2Alpha_mem_twoAG2Shifts ω 0)
      0 (by norm_num) (by norm_num) (by simp [bilinPair_coroot_two_smul])
  have h_n2a0 : offAx (-((2 : ℂ) • ag2Alpha ω 0)) :=
    offAx_ag2Beta_zero_vacuous hω hm (neg_two_smul_ag2Alpha_mem_twoAG2Shifts ω 0)
      0 (by norm_num) (by norm_num) (by simp [bilinPair_coroot_two_smul])
  have h_2a1 : offAx ((2 : ℂ) • ag2Alpha ω 1) :=
    offAx_ag2Beta_zero_vacuous hω hm (two_smul_ag2Alpha_mem_twoAG2Shifts ω 1)
      (-3) (by norm_num) (by norm_num) (by
        rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Alpha_one_ag2Beta_zero,
          bilinPair_ag2Beta_self]
        field_simp [hsq]; norm_num)
  have h_n2a1 : offAx (-((2 : ℂ) • ag2Alpha ω 1)) := by
    refine offAx_ag2Beta_zero_list hω hm (neg_two_smul_ag2Alpha_mem_twoAG2Shifts ω 1)
      3 (by norm_num) ?_ 1 ((m : ℂ) * (m + 1 : ℂ) * (3 * ω ^ 2))
      (applyRootPerm perm_wAA (list2a0 m)) (coeff_neg_two_smul_ag2Alpha_one hω hm)
      (by norm_num [noPoleLt, applyRootPerm_def, list2a0_def, perm_wAA_def,
        bne_iff_ne, decide_eq_true_eq])
      fun t ht_b hz_b ↦ ?_
    · rw [bilinPair_coroot_two_smul, bilinPair_neg_left, bilinPair_smul_left,
        bilinPair_ag2Alpha_one_ag2Beta_zero, bilinPair_ag2Beta_self]
      field_simp [hsq]; norm_num
    · refine ⟨by rcases ht_b with ⟨h1, _⟩ | rfl <;> omega, ?_⟩
      rcases (by rcases ht_b with ⟨h1, h2⟩ | rfl <;> omega :
          (t : ℤ) = 3 * (m : ℤ) - 2 ∨ (t : ℤ) = 3 * (m : ℤ) ∨ (t : ℤ) = 3 * (m : ℤ) + 2) with
        h | h | h
      · have hq : (t : ℚ) = 3 * (m : ℚ) - 2 := by exact_mod_cast h
        exact ⟨-2, by simp [applyRootPerm_def, list2a0_def, perm_wAA_def, hq]⟩
      · have hq : (t : ℚ) = 3 * (m : ℚ) := by exact_mod_cast h
        exact ⟨-1, by simp [applyRootPerm_def, list2a0_def, perm_wAA_def, hq]⟩
      · have hq : (t : ℚ) = 3 * (m : ℚ) + 2 := by exact_mod_cast h
        exact ⟨0, by simp [applyRootPerm_def, list2a0_def, perm_wAA_def, hq]⟩
  have h_n4b2 : offAx (-((4 : ℂ) • ag2Beta ω 2)) := by
    rw [show -((4 : ℂ) • ag2Beta ω 2) = sα ((4 : ℂ) • ag2Beta ω 1) by
      rw [orthoReflectEquiv_apply, orthoReflect_smul, orthoReflect_ag2Alpha_zero_ag2Beta_one hω,
        smul_neg]]
    exact hsym (four_smul_ag2Beta_mem_twoAG2Shifts ω 1) h_4b1
  have h_4b2 : offAx ((4 : ℂ) • ag2Beta ω 2) := by
    rw [show (4 : ℂ) • ag2Beta ω 2 = sα (-((4 : ℂ) • ag2Beta ω 1)) by
      rw [orthoReflectEquiv_apply, orthoReflect_neg, orthoReflect_smul,
        orthoReflect_ag2Alpha_zero_ag2Beta_one hω, smul_neg, neg_neg]]
    exact hsym (neg_four_smul_ag2Beta_mem_twoAG2Shifts ω 1) h_n4b1
  have h_n2b2 : offAx (-((2 : ℂ) • ag2Beta ω 2)) := by
    rw [show -((2 : ℂ) • ag2Beta ω 2) = sα ((2 : ℂ) • ag2Beta ω 1) by
      rw [orthoReflectEquiv_apply, orthoReflect_smul, orthoReflect_ag2Alpha_zero_ag2Beta_one hω,
        smul_neg]]
    exact hsym (two_smul_ag2Beta_mem_twoAG2Shifts ω 1) h_2b1
  have h_2b2 : offAx ((2 : ℂ) • ag2Beta ω 2) := by
    rw [show (2 : ℂ) • ag2Beta ω 2 = sα (-((2 : ℂ) • ag2Beta ω 1)) by
      rw [orthoReflectEquiv_apply, orthoReflect_neg, orthoReflect_smul,
        orthoReflect_ag2Alpha_zero_ag2Beta_one hω, smul_neg, neg_neg]]
    exact hsym (neg_two_smul_ag2Beta_mem_twoAG2Shifts ω 1) h_n2b1
  have h_n2a2 : offAx (-((2 : ℂ) • ag2Alpha ω 2)) := by
    rw [show -((2 : ℂ) • ag2Alpha ω 2) = sα ((2 : ℂ) • ag2Alpha ω 1) by
      rw [orthoReflectEquiv_apply, orthoReflect_smul, orthoReflect_ag2Alpha_zero_ag2Alpha_one hω,
        smul_neg]]
    exact hsym (two_smul_ag2Alpha_mem_twoAG2Shifts ω 1) h_2a1
  have h_2a2 : offAx ((2 : ℂ) • ag2Alpha ω 2) := by
    rw [show (2 : ℂ) • ag2Alpha ω 2 = sα (-((2 : ℂ) • ag2Alpha ω 1)) by
      rw [orthoReflectEquiv_apply, orthoReflect_neg, orthoReflect_smul,
        orthoReflect_ag2Alpha_zero_ag2Alpha_one hω, smul_neg, neg_neg]]
    exact hsym (neg_two_smul_ag2Alpha_mem_twoAG2Shifts ω 1) h_n2a1
  intro τ hτ
  rcases mem_twoAG2Shifts_cases hτ with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h_4b0
  · exact h_n4b0
  · exact h_4b1
  · exact h_n4b1
  · exact h_4b2
  · exact h_n4b2
  · exact h_2b0
  · exact h_n2b0
  · exact h_2b1
  · exact h_n2b1
  · exact h_2b2
  · exact h_n2b2
  · exact h_2a0
  · exact h_n2a0
  · exact h_2a1
  · exact h_n2a1
  · exact h_2a2
  · exact h_n2a2

/-- Off-axiomatics condition for `ag2SecondCoeff ω m` along $\alpha_1$. -/
theorem satisfiesOffAxiomatics_ag2SecondCoeff_ag2Alpha_zero {ω : ℂ} (hω : ω ≠ 0) (m : ℕ)
    (hm : 1 ≤ m) :
    SatisfiesOffAxiomatics (twoAG2Shifts ω) (ag2Config ω hω m hm).axiomShifts
      (ag2SecondCoeff ω m) (ag2Alpha ω 0) := by
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  let offAx := SatisfiesOffAxiomaticsAt (twoAG2Shifts ω) (ag2Config ω hω m hm).axiomShifts
    (ag2SecondCoeff ω m) (ag2Alpha ω 0)
  let sβ := orthoReflectEquiv (ag2Beta ω 0) (bilinPair_ag2Beta_self_ne_zero hω 0)
  have hsβ_mem : sβ ∈ weylGroup (ag2Config ω hω m hm) := sB0_mem_weylGroup hω hm
  have hsβ_fix : sβ (ag2Alpha ω 0) = ag2Alpha ω 0 := orthoReflect_ag2Beta_zero_ag2Alpha_zero ω
  have hsym : ∀ {τ}, τ ∈ twoAG2Shifts ω → offAx τ → offAx (sβ τ) := fun hτ h ↦
    (satisfiesOffAxiomaticsAt_weylGroup_iff_of_fix (isWeylInvariantShifts_twoAG2Shifts hω m hm)
      (satisfiesSymmetryCond_ag2SecondCoeff hω m hm) hsβ_mem hsβ_fix hτ).mpr h
  have h_4b0 : offAx ((4 : ℂ) • ag2Beta ω 0) :=
    offAx_ag2Alpha_zero_vacuous hω hm (four_smul_ag2Beta_mem_twoAG2Shifts ω 0)
      0 (by norm_num) (by norm_num) (by simp [bilinPair_coroot_two_smul])
  have h_4b1 : offAx ((4 : ℂ) • ag2Beta ω 1) := by
    refine offAx_ag2Alpha_zero_list hω hm (four_smul_ag2Beta_mem_twoAG2Shifts ω 1)
      2 (by norm_num) ?_ 1 (8 * ω ^ 2) (applyRootPerm perm_wBA (list4b0 m))
      (coeff_four_smul_ag2Beta_one hω hm)
      (by norm_num [noPoleLt, applyRootPerm_def, list4b0_def, perm_wBA_def,
        bne_iff_ne, decide_eq_true_eq])
      fun t ht_b hz_b ↦ ?_
    · rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
        bilinPair_ag2Alpha_zero_ag2Beta_one, bilinPair_ag2Alpha_self]
      field_simp [hsq]; norm_num
    · refine ⟨ht_b.1, ?_⟩
      rcases (by omega : (t : ℤ) = (m : ℤ) - 1 ∨ (t : ℤ) = (m : ℤ)) with h | h
      · have hq : (t : ℚ) = (m : ℚ) - 1 := by exact_mod_cast h
        exact ⟨-1, by simp [applyRootPerm_def, list4b0_def, perm_wBA_def, hq]⟩
      · have hq : (t : ℚ) = (m : ℚ) := by exact_mod_cast h
        exact ⟨0, by simp [applyRootPerm_def, list4b0_def, perm_wBA_def, hq]⟩
  have h_n4b1 : offAx (-((4 : ℂ) • ag2Beta ω 1)) :=
    offAx_ag2Alpha_zero_vacuous hω hm (neg_four_smul_ag2Beta_mem_twoAG2Shifts ω 1)
      (-2) (by norm_num) (by norm_num) (by
        rw [bilinPair_coroot_two_smul, bilinPair_neg_left, bilinPair_smul_left, bilinPair_comm,
          bilinPair_ag2Alpha_zero_ag2Beta_one, bilinPair_ag2Alpha_self]
        field_simp [hsq]; norm_num)
  have h_2b0 : offAx ((2 : ℂ) • ag2Beta ω 0) :=
    offAx_ag2Alpha_zero_vacuous hω hm (two_smul_ag2Beta_mem_twoAG2Shifts ω 0)
      0 (by norm_num) (by norm_num) (by simp [bilinPair_coroot_two_smul])
  have h_2b1 : offAx ((2 : ℂ) • ag2Beta ω 1) := by
    refine offAx_ag2Alpha_zero_list hω hm (two_smul_ag2Beta_mem_twoAG2Shifts ω 1)
      1 (by norm_num) ?_ 1 (9 * (m : ℂ) * (m + 1 : ℂ) * ω ^ 2) (applyRootPerm perm_wBA (list2b0 m))
      (coeff_two_smul_ag2Beta_one hω hm)
      (by norm_num [noPoleLt, applyRootPerm_def, list2b0_def, perm_wBA_def,
        bne_iff_ne, decide_eq_true_eq])
      fun t ht_b hz_b ↦ ?_
    · rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
        bilinPair_ag2Alpha_zero_ag2Beta_one, bilinPair_ag2Alpha_self]
      field_simp [hsq]; norm_num
    · have hq : (t : ℚ) = (m : ℚ) := by exact_mod_cast (by omega : (t : ℤ) = (m : ℤ))
      exact ⟨ht_b.1, 0, by simp [applyRootPerm_def, list2b0_def, perm_wBA_def, hq]⟩
  have h_n2b1 : offAx (-((2 : ℂ) • ag2Beta ω 1)) :=
    offAx_ag2Alpha_zero_vacuous hω hm (neg_two_smul_ag2Beta_mem_twoAG2Shifts ω 1)
      (-1) (by norm_num) (by norm_num) (by
        rw [bilinPair_coroot_two_smul, bilinPair_neg_left, bilinPair_smul_left, bilinPair_comm,
          bilinPair_ag2Alpha_zero_ag2Beta_one, bilinPair_ag2Alpha_self]
        field_simp [hsq]; norm_num)
  have h_2a0 : offAx ((2 : ℂ) • ag2Alpha ω 0) := by
    refine offAx_ag2Alpha_zero_list hω hm (two_smul_ag2Alpha_mem_twoAG2Shifts ω 0)
      2 (by norm_num) ?_ 1 ((m : ℂ) * (m + 1 : ℂ) * (3 * ω ^ 2)) (list2a0 m)
      (coeff_2a0_eq_listProd hω m)
      (by norm_num [noPoleLt, list2a0_def, bne_iff_ne, decide_eq_true_eq]) fun t ht_b hz_b ↦ ?_
    · rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Alpha_self]
      field_simp [hsq]; norm_num
    · refine ⟨ht_b.1, ?_⟩
      rcases (by omega : (t : ℤ) = (m : ℤ) - 1 ∨ (t : ℤ) = (m : ℤ)) with h | h
      · have hq : (t : ℚ) = (m : ℚ) - 1 := by exact_mod_cast h
        exact ⟨-1, by simp [list2a0_def, hq]⟩
      · have hq : (t : ℚ) = (m : ℚ) := by exact_mod_cast h
        exact ⟨0, by simp [list2a0_def, hq]⟩
  have h_n2a0 : offAx (-((2 : ℂ) • ag2Alpha ω 0)) :=
    offAx_ag2Alpha_zero_vacuous hω hm (neg_two_smul_ag2Alpha_mem_twoAG2Shifts ω 0)
      (-2) (by norm_num) (by norm_num) (by
        rw [bilinPair_coroot_two_smul, bilinPair_neg_left, bilinPair_smul_left,
          bilinPair_ag2Alpha_self]
        field_simp [hsq]; norm_num)
  have h_2a1 : offAx ((2 : ℂ) • ag2Alpha ω 1) := by
    refine offAx_ag2Alpha_zero_list hω hm (two_smul_ag2Alpha_mem_twoAG2Shifts ω 1)
      1 (by norm_num) ?_ 1 ((m : ℂ) * (m + 1 : ℂ) * (3 * ω ^ 2))
      (applyRootPerm perm_wBA (list2a0 m)) (coeff_two_smul_ag2Alpha_one hω hm)
      (by norm_num [noPoleLt, applyRootPerm_def, list2a0_def, perm_wBA_def,
        bne_iff_ne, decide_eq_true_eq])
      fun t ht_b hz_b ↦ ?_
    · rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
        bilinPair_ag2Alpha_zero_one, bilinPair_ag2Alpha_self]
      field_simp [hsq]; norm_num
    · have hq : (t : ℚ) = (m : ℚ) := by exact_mod_cast (by omega : (t : ℤ) = (m : ℤ))
      exact ⟨ht_b.1, 0, by simp [applyRootPerm_def, list2a0_def, perm_wBA_def, hq]⟩
  have h_n2a1 : offAx (-((2 : ℂ) • ag2Alpha ω 1)) :=
    offAx_ag2Alpha_zero_vacuous hω hm (neg_two_smul_ag2Alpha_mem_twoAG2Shifts ω 1)
      (-1) (by norm_num) (by norm_num) (by
        rw [bilinPair_coroot_two_smul, bilinPair_neg_left, bilinPair_smul_left, bilinPair_comm,
          bilinPair_ag2Alpha_zero_one, bilinPair_ag2Alpha_self]
        field_simp [hsq]; norm_num)
  have h_n4b0 : offAx (-((4 : ℂ) • ag2Beta ω 0)) := by
    rw [show -((4 : ℂ) • ag2Beta ω 0) = sβ ((4 : ℂ) • ag2Beta ω 0) by
      rw [orthoReflectEquiv_apply, orthoReflect_smul, orthoReflect_ag2Beta_zero_self hω, smul_neg]]
    exact hsym (four_smul_ag2Beta_mem_twoAG2Shifts ω 0) h_4b0
  have h_4b2 : offAx ((4 : ℂ) • ag2Beta ω 2) := by
    rw [show (4 : ℂ) • ag2Beta ω 2 = sβ ((4 : ℂ) • ag2Beta ω 1) by
      rw [orthoReflectEquiv_apply, orthoReflect_smul, orthoReflect_ag2Beta_zero_ag2Beta_one hω]]
    exact hsym (four_smul_ag2Beta_mem_twoAG2Shifts ω 1) h_4b1
  have h_n4b2 : offAx (-((4 : ℂ) • ag2Beta ω 2)) := by
    rw [show -((4 : ℂ) • ag2Beta ω 2) = sβ (-((4 : ℂ) • ag2Beta ω 1)) by
      rw [orthoReflectEquiv_apply, orthoReflect_neg, orthoReflect_smul,
        orthoReflect_ag2Beta_zero_ag2Beta_one hω]]
    exact hsym (neg_four_smul_ag2Beta_mem_twoAG2Shifts ω 1) h_n4b1
  have h_n2b0 : offAx (-((2 : ℂ) • ag2Beta ω 0)) := by
    rw [show -((2 : ℂ) • ag2Beta ω 0) = sβ ((2 : ℂ) • ag2Beta ω 0) by
      rw [orthoReflectEquiv_apply, orthoReflect_smul, orthoReflect_ag2Beta_zero_self hω, smul_neg]]
    exact hsym (two_smul_ag2Beta_mem_twoAG2Shifts ω 0) h_2b0
  have h_2b2 : offAx ((2 : ℂ) • ag2Beta ω 2) := by
    rw [show (2 : ℂ) • ag2Beta ω 2 = sβ ((2 : ℂ) • ag2Beta ω 1) by
      rw [orthoReflectEquiv_apply, orthoReflect_smul, orthoReflect_ag2Beta_zero_ag2Beta_one hω]]
    exact hsym (two_smul_ag2Beta_mem_twoAG2Shifts ω 1) h_2b1
  have h_n2b2 : offAx (-((2 : ℂ) • ag2Beta ω 2)) := by
    rw [show -((2 : ℂ) • ag2Beta ω 2) = sβ (-((2 : ℂ) • ag2Beta ω 1)) by
      rw [orthoReflectEquiv_apply, orthoReflect_neg, orthoReflect_smul,
        orthoReflect_ag2Beta_zero_ag2Beta_one hω]]
    exact hsym (neg_two_smul_ag2Beta_mem_twoAG2Shifts ω 1) h_n2b1
  have h_2a2 : offAx ((2 : ℂ) • ag2Alpha ω 2) := by
    rw [show (2 : ℂ) • ag2Alpha ω 2 = sβ ((2 : ℂ) • ag2Alpha ω 1) by
      rw [orthoReflectEquiv_apply, orthoReflect_smul, orthoReflect_ag2Beta_zero_ag2Alpha_one hω]]
    exact hsym (two_smul_ag2Alpha_mem_twoAG2Shifts ω 1) h_2a1
  have h_n2a2 : offAx (-((2 : ℂ) • ag2Alpha ω 2)) := by
    rw [show -((2 : ℂ) • ag2Alpha ω 2) = sβ (-((2 : ℂ) • ag2Alpha ω 1)) by
      rw [orthoReflectEquiv_apply, orthoReflect_neg, orthoReflect_smul,
        orthoReflect_ag2Beta_zero_ag2Alpha_one hω]]
    exact hsym (neg_two_smul_ag2Alpha_mem_twoAG2Shifts ω 1) h_n2a1
  intro τ hτ
  rcases mem_twoAG2Shifts_cases hτ with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h_4b0
  · exact h_n4b0
  · exact h_4b1
  · exact h_n4b1
  · exact h_4b2
  · exact h_n4b2
  · exact h_2b0
  · exact h_n2b0
  · exact h_2b1
  · exact h_n2b1
  · exact h_2b2
  · exact h_n2b2
  · exact h_2a0
  · exact h_n2a0
  · exact h_2a1
  · exact h_n2a1
  · exact h_2a2
  · exact h_n2a2

/-- Global off-axiomatics condition for `ag2SecondCoeff ω m` across all reduced positive roots
$\alpha \in R^r_+$. -/
theorem satisfiesOffAxiomatics_ag2SecondCoeff {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m)
    {α : Fin 2 → ℂ} (hα : α ∈ (ag2Config ω hω m hm).reducedPosRoots) :
    SatisfiesOffAxiomatics (twoAG2Shifts ω) (ag2Config ω hω m hm).axiomShifts
      (ag2SecondCoeff ω m) α := by
  have hα_orig := hα
  rw [ag2Config_reducedPosRoots, mem_g2PosRoots] at hα
  rcases hα with hL | hS
  · obtain ⟨j, rfl⟩ := mem_g2LongPosRoots.mp hL
    obtain ⟨w, hw, hw_eq⟩ := exists_weylGroup_ag2Alpha_zero hω m hm
      (mem_g2LongRoots.mpr ⟨j, Or.inl rfl⟩)
    have hα0_red : ag2Alpha ω 0 ∈ (ag2Config ω hω m hm).reducedPosRoots :=
      posRootVec_zero ω ▸ posRootVec_mem_reducedPosRoots hω hm 0
    have hres := satisfiesOffAxiomatics_weylGroup (isWeylInvariantShifts_twoAG2Shifts hω m hm)
      (isWeylInvariantAxiomatics_ag2Config hω m hm).2
      (satisfiesSymmetryCond_ag2SecondCoeff hω m hm)
      hα0_red (satisfiesOffAxiomatics_ag2SecondCoeff_ag2Alpha_zero hω m hm) hw
      (hw_eq.symm ▸ hα_orig)
    rwa [hw_eq] at hres
  · obtain ⟨j, rfl⟩ := mem_g2ShortPosRoots.mp hS
    obtain ⟨w, hw, hw_eq⟩ := exists_weylGroup_ag2Beta_zero hω m hm
      (mem_g2ShortRoots.mpr ⟨j, Or.inl rfl⟩)
    have hβ0_red : ag2Beta ω 0 ∈ (ag2Config ω hω m hm).reducedPosRoots :=
      posRootVec_three ω ▸ posRootVec_mem_reducedPosRoots hω hm 3
    have hres := satisfiesOffAxiomatics_weylGroup (isWeylInvariantShifts_twoAG2Shifts hω m hm)
      (isWeylInvariantAxiomatics_ag2Config hω m hm).2
      (satisfiesSymmetryCond_ag2SecondCoeff hω m hm)
      hβ0_red (satisfiesOffAxiomatics_ag2SecondCoeff_ag2Beta_zero hω m hm) hw
      (hw_eq.symm ▸ hα_orig)
    rwa [hw_eq] at hres

end OffAxiomatics

/-! ### 4. Entire Application and Quasi-Invariant Ring Preservation -/

section RingPreservation

/-- Global entire application of `ag2SecondDualOp ω m` on `ag2QuasiInvariantSubring ω m`. -/
theorem hasEntireApplication_ag2SecondDualOp {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m)
    {p : (Fin 2 → ℂ) → ℂ} (hp : p ∈ ag2QuasiInvariantSubring ω m) :
    HasEntireApplication (ag2SecondDualOp ω m) p := by
  rw [ag2SecondDualOp_def]
  rw [ag2QuasiInvariantSubring_eq ω hω m hm] at hp
  exact hasEntireApplication_diffOp_of_residueCond
    (isWeylInvariantShifts_twoAG2Shifts hω m hm).1
    (satisfiesSingularityCond_ag2SecondCoeff hω m hm)
    (satisfiesSymmetryCond_ag2SecondCoeff hω m hm)
    (fun _ hβ c _ ↦ satisfiesResidueCondAt_ag2SecondCoeff hω m hm hβ c) hp

/-- Quasi-invariant ring preservation: `ag2SecondDualOp ω m` preserves the quasi-invariant
analytic ring $\mathcal{R}^a_{AG_2}$. -/
theorem applyEntire_ag2SecondDualOp_mem_ag2QuasiInvariantSubring {ω : ℂ} (hω : ω ≠ 0) (m : ℕ)
    (hm : 1 ≤ m) {p : (Fin 2 → ℂ) → ℂ} (hp : p ∈ ag2QuasiInvariantSubring ω m) :
    applyEntire (ag2SecondDualOp ω m) p ∈ ag2QuasiInvariantSubring ω m := by
  rw [ag2SecondDualOp_def, ag2QuasiInvariantSubring_eq ω hω m hm]
  rw [ag2QuasiInvariantSubring_eq ω hω m hm] at hp
  exact (applyEntire_diffOp_mem_quasiInvariantAnalyticSubring
    (isWeylInvariantShifts_twoAG2Shifts hω m hm)
    (satisfiesSingularityCond_ag2SecondCoeff hω m hm)
    (satisfiesSymmetryCond_ag2SecondCoeff hω m hm)
    (fun _ hα c _ ↦ satisfiesResidueCondAt_ag2SecondCoeff hω m hm hα c)
    (fun _ hα ↦ satisfiesOffAxiomatics_ag2SecondCoeff hω m hm hα) hp).2

end RingPreservation

end Papers.arxiv_2204_03677
