module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Levin, "The near exact bin covering
   problem", arXiv:2202.10904, https://arxiv.org/abs/2202.10904, DOI:
   https://doi.org/10.1007/s00453-024-01224-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10904.Lingroup2Step1
public import Papers.arxiv_2202_10904.ConfigLP_I2

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 8: Configuration LP Packing from a Canonical $I_2$ Solution (`arXiv:2202.10904v1`, §5.1)

Formalizes the finite slice/selection combinatorics (`exists_top_subset`,
`exists_disjoint_slices`, `exists_disjoint_slices_finset`, `sum_le_sum_of_all_le`) and Step 2
($M$-replacement) completing Lemma 8 (`lingroup2`): transforming any canonical $I_2$ solution
satisfying `HasCertHalfI2` into a valid configuration packing `cfg` with reward at least
$(1 - 3\varepsilon)\mathrm{opt}_2 - 1$. All results are proved under standard Lean axioms.

## Main declarations

- `exists_top_subset`, `exists_disjoint_slices`, `exists_disjoint_slices_finset`: finite selection
  and disjoint slicing lemmas reused in both Lemma 8 and Lemma 7.
- `sum_le_sum_of_all_le`: equal-cardinality dominating sum bound.
- `lingroup2`: Lemma 8 (`GRBC_arxiv.tex`, ), yielding feasible configuration
  packings for the $I_2$ LP.

## Source correspondence

- `GRBC_arxiv.tex` (`arXiv:2202.10904v1`):
  Section 5.1, Lemma 8 (, lines 331–360).
-/

public section

namespace Papers.arxiv_2202_10904

section CombinatorialHelpers

/-- Selection of `q` elements from `S` maximizing `f : α → ℕ` relative to `S \ T`. -/
theorem exists_top_subset {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ) :
    ∀ q : ℕ, q ≤ S.card →
      ∃ T ⊆ S, T.card = q ∧ ∀ a ∈ T, ∀ b ∈ S \ T, f b ≤ f a := by
  intro q hq
  induction q with
  | zero => exact ⟨∅, Finset.empty_subset _, Finset.card_empty, fun _ ha ↦ by simp at ha⟩
  | succ q ih =>
    obtain ⟨T₀, hT0_sub, hT0_card, hT0_max⟩ := ih (Nat.le_of_succ_le hq)
    have hne : (S \ T₀).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hT0_sub]; omega
    obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image (S \ T₀) f hne
    have hm_S : m ∈ S := (Finset.mem_sdiff.mp hm_mem).1
    have hm_notT0 : m ∉ T₀ := (Finset.mem_sdiff.mp hm_mem).2
    refine ⟨insert m T₀, Finset.insert_subset_iff.mpr ⟨hm_S, hT0_sub⟩,
      by rw [Finset.card_insert_of_notMem hm_notT0, hT0_card], fun a ha b hb ↦ ?_⟩
    have hb_rest : b ∈ S \ T₀ := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hb).1,
      fun hb0 ↦ (Finset.mem_sdiff.mp hb).2 (Finset.mem_insert_of_mem hb0)⟩
    rcases Finset.mem_insert.mp ha with rfl | ha0
    · exact hm_max b hb_rest
    · exact hT0_max a ha0 b hb_rest

/-- Disjoint slicing of a finite pool into `b` pieces of requested sizes `w : Fin b → ℕ`. -/
theorem exists_disjoint_slices {α : Type*} :
    ∀ (b : ℕ) (w : Fin b → ℕ) (pool : Finset α),
      (∑ j : Fin b, w j) ≤ pool.card →
      ∃ piece : Fin b → Finset α,
        (∀ j, piece j ⊆ pool) ∧ (∀ j, (piece j).card = w j) ∧
        Pairwise fun j₁ j₂ ↦ Disjoint (piece j₁) (piece j₂)
  | 0, _, _, _ =>
    ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  | b + 1, w, pool, hw => by
    classical
    have h0 : w 0 ≤ pool.card :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin (b + 1)))).trans hw
    obtain ⟨p₀, hp0_sub, hp0_card⟩ := Finset.exists_subset_card_eq h0
    have hw' : (∑ j : Fin b, w j.succ) ≤ (pool \ p₀).card := by
      rw [Finset.card_sdiff_of_subset hp0_sub, hp0_card]
      rw [Fin.sum_univ_succ] at hw; omega
    obtain ⟨piece', hp'_sub, hp'_card, hp'_disj⟩ :=
      exists_disjoint_slices b (fun j ↦ w j.succ) (pool \ p₀) hw'
    refine ⟨Fin.cases p₀ piece', fun j ↦ ?_, fun j ↦ ?_, fun j₁ j₂ hne ↦ ?_⟩
    · refine Fin.cases hp0_sub (fun i ↦ (hp'_sub i).trans Finset.sdiff_subset) j
    · refine Fin.cases hp0_card (fun i ↦ hp'_card i) j
    · induction j₁ using Fin.cases with
      | zero =>
        induction j₂ using Fin.cases with
        | zero => exact absurd rfl hne
        | succ k => exact Finset.disjoint_of_subset_right (hp'_sub k) disjoint_sdiff_self_right
      | succ i =>
        induction j₂ using Fin.cases with
        | zero => exact Finset.disjoint_of_subset_left (hp'_sub i) Finset.sdiff_disjoint
        | succ k => exact hp'_disj (fun h ↦ hne (congrArg Fin.succ h))

/-- Disjoint slicing indexed by an arbitrary finset `A : Finset β`. -/
theorem exists_disjoint_slices_finset {α β : Type*}
    (A : Finset β) (w : β → ℕ) (pool : Finset α) (hw : (∑ a ∈ A, w a) ≤ pool.card) :
    ∃ piece : β → Finset α,
      (∀ a ∈ A, piece a ⊆ pool) ∧ (∀ a ∈ A, (piece a).card = w a) ∧
      (∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → Disjoint (piece a₁) (piece a₂)) := by
  classical
  have hw' : (∑ j : Fin A.card, w (A.equivFin.symm j).1) ≤ pool.card := by
    refine le_trans ?_ hw
    have hsum : (∑ j : Fin A.card, w (A.equivFin.symm j).1) = ∑ x : A, w x.1 :=
      Equiv.sum_comp A.equivFin.symm (fun x : A ↦ w x.1)
    rw [hsum, Finset.sum_coe_sort]
  obtain ⟨piece', hp'_sub, hp'_card, hp'_disj⟩ :=
    exists_disjoint_slices A.card (fun j ↦ w (A.equivFin.symm j).1) pool hw'
  let piece : β → Finset α := fun a ↦ if h : a ∈ A then piece' (A.equivFin ⟨a, h⟩) else ∅
  refine ⟨piece, fun a ha ↦ ?_, fun a ha ↦ ?_, fun a₁ ha1 a₂ ha2 hne ↦ ?_⟩
  · dsimp only [piece]; rw [dite_eq_left ha]; exact hp'_sub _
  · dsimp only [piece]; rw [dite_eq_left ha, hp'_card]; simp
  · dsimp only [piece]; rw [dite_eq_left ha1, dite_eq_left ha2]
    exact hp'_disj fun heq ↦ hne (by
      have := congrArg (fun j ↦ (A.equivFin.symm j).1) heq
      simpa using this)

/-- Equal-cardinality dominating sum bound: if `A.card = B.card` and every `f x ≤ f y`
across `(x ∈ A, y ∈ B)`, then `∑ x ∈ A, f x ≤ ∑ y ∈ B, f y`. -/
theorem sum_le_sum_of_all_le {α : Type*} (f : α → ℝ) (A B : Finset α)
    (hcard : A.card = B.card) (hle : ∀ x ∈ A, ∀ y ∈ B, f x ≤ f y) :
    (∑ x ∈ A, f x) ≤ ∑ y ∈ B, f y := by
  classical
  by_cases hA : A = ∅
  · have hB : B = ∅ := Finset.card_eq_zero.mp (hcard ▸ hA ▸ Finset.card_empty)
    simp [hA, hB]
  · obtain ⟨x₀, hx0, hmax⟩ := Finset.exists_max_image A f (Finset.nonempty_iff_ne_empty.mpr hA)
    have h1 : (∑ x ∈ A, f x) ≤ (A.card : ℝ) * f x₀ := by
      calc (∑ x ∈ A, f x) ≤ ∑ _x ∈ A, f x₀ := Finset.sum_le_sum fun x hx ↦ hmax x hx
        _ = (A.card : ℝ) * f x₀ := by simp
    have h2 : (B.card : ℝ) * f x₀ ≤ ∑ y ∈ B, f y := by
      calc (B.card : ℝ) * f x₀ = ∑ _y ∈ B, f x₀ := by simp
        _ ≤ ∑ y ∈ B, f y := Finset.sum_le_sum fun y hy ↦ hle x₀ hx0 y hy
    rw [← hcard] at h2; exact h1.trans h2

end CombinatorialHelpers

section Lemma8

private theorem step2_pool_card_ge_beta {α : Type*} [DecidableEq α] (invEps β : ℕ)
    (hepos : 0 < invEps) (hβpos : 0 < β) (keptNH : Finset α) (nL : ℕ) (f : α → ℕ)
    (hkept_le : keptNH.card ≤ β) (hL_card : nL = (β + 1) * invEps)
    (hsum_le : (∑ B ∈ keptNH, f B) ≤ nL)
    (dropNH : Finset α) (hdrop_sub : dropNH ⊆ keptNH)
    (hdrop_card : dropNH.card = Nat.ceil ((1 / (invEps : ℝ)) * (β : ℝ)))
    (hdrop_max : ∀ A ∈ dropNH, ∀ B ∈ keptNH \ dropNH, f B ≤ f A) :
    β ≤ nL - ∑ B ∈ keptNH \ dropNH, f B := by
  let keptSurv := keptNH \ dropNH
  let usedL := ∑ B ∈ keptSurv, f B
  let droppedL := ∑ B ∈ dropNH, f B
  have hused_add : usedL + droppedL = ∑ B ∈ keptNH, f B := by
    dsimp only [usedL, droppedL, keptSurv]
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hdrop_sub]
  have hused_le_L : usedL ≤ nL := (Nat.le_add_right usedL droppedL).trans (hused_add ▸ hsum_le)
  have hcross : dropNH.card * usedL ≤ keptSurv.card * droppedL := by
    have h1 : (∑ _A ∈ dropNH, ∑ B ∈ keptSurv, f B) ≤ ∑ A ∈ dropNH, ∑ _B ∈ keptSurv, f A :=
      Finset.sum_le_sum fun A hA ↦ Finset.sum_le_sum fun B hB ↦ hdrop_max A hA B hB
    simpa [usedL, droppedL, Finset.sum_const, nsmul_eq_mul, Finset.sum_mul, Finset.mul_sum,
      mul_comm] using h1
  have hsum_ac : dropNH.card + keptSurv.card = keptNH.card := by
    dsimp only [keptSurv]; rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset hdrop_sub]
  have ha_L : dropNH.card * nL ≤ (dropNH.card + keptSurv.card) * (nL - usedL) := by
    have hmul : (dropNH.card + keptSurv.card) * usedL ≤ keptSurv.card * nL := by
      have h2 : keptSurv.card * usedL + keptSurv.card * droppedL =
          keptSurv.card * (usedL + droppedL) := by ring
      nlinarith [hused_add ▸ hsum_le]
    have hdiff : (dropNH.card + keptSurv.card) * (nL - usedL) +
        (dropNH.card + keptSurv.card) * usedL = (dropNH.card + keptSurv.card) * nL := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hused_le_L]
    nlinarith
  have hceil_r : (1 / (invEps : ℝ)) * (β : ℝ) ≤ (dropNH.card : ℝ) := by
    rw [hdrop_card]; exact Nat.le_ceil _
  have hβ_L_r : ((β * (β + 1) : ℕ) : ℝ) ≤ ((dropNH.card * nL : ℕ) : ℝ) := by
    have hL_r : (nL : ℝ) = ((β : ℝ) + 1) * (invEps : ℝ) := by rw [hL_card]; push_cast; ring
    have he_ne : (invEps : ℝ) ≠ 0 := by positivity
    push_cast; rw [hL_r]
    calc (β : ℝ) * ((β : ℝ) + 1)
        = ((1 / (invEps : ℝ)) * (β : ℝ)) * (((β : ℝ) + 1) * (invEps : ℝ)) := by field_simp
      _ ≤ (dropNH.card : ℝ) * (((β : ℝ) + 1) * (invEps : ℝ)) :=
          mul_le_mul_of_nonneg_right hceil_r (by positivity)
  have hβ_L : β * (β + 1) ≤ dropNH.card * nL := by exact_mod_cast hβ_L_r
  have hfinal : β * (β + 1) ≤ β * (nL - usedL) :=
    hβ_L.trans (ha_L.trans (Nat.mul_le_mul_right _ (hsum_ac ▸ hkept_le)))
  exact Nat.le_of_lt (Nat.le_of_mul_le_mul_left hfinal hβpos)

private theorem exists_lingroup2_step2 {invEps k n : ℕ} (he : 12 ≤ invEps) (hk : 4 ≤ k)
    {s : Fin n → ℝ} (hs : IsValidSizes s) (cert : CertificateVec k)
    (hcert : ∀ ψ, (cert ψ).2 ≤ (hugeClassFinset k s ψ).card)
    (P : Finpartition (subproblemI2Set k s cert))
    (hP : HasCertHalfI2 k s cert P) (hcan : IsCanonicalI2Partition k s P) :
    let β := nonHugeGoodCountI2 k s P
    let u := fun ψ ↦ (cert ψ).2
    let s' := roundDownSizeI2 invEps k s u β
    let M := medFinset invEps k s β
    let S := smallFinset invEps k s β
    ∃ (keptSurv freeExtra : Finset (Finset (Fin n))) (finalBin : Finset (Fin n) → Finset (Fin n)),
      let surv2 := keptSurv ∪ freeExtra
      keptSurv.card ≤ β ∧
      Disjoint keptSurv freeExtra ∧
      (∀ B ∈ surv2, finalBin B ⊆ subproblemI2Set k s cert ∧
        1 ≤ binSize s' (finalBin B) ∧ binSize s' (finalBin B) < 1 + 3 / (k : ℝ) ∧
        finalBin B ∩ M = ∅) ∧
      (∀ B ∈ freeExtra, finalBin B ∩ S = ∅) ∧
      (∀ B ∈ keptSurv, finalBin B ∩ S = B ∩ S ∧
        (∀ B' ∈ P.parts, B' ≠ B → Disjoint (finalBin B ∩ S) (B' ∩ S))) ∧
      (∀ B₁ ∈ surv2, ∀ B₂ ∈ surv2, B₁ ≠ B₂ → Disjoint (finalBin B₁) (finalBin B₂)) ∧
      (1 - 3 * (1 / (invEps : ℝ))) * (rewardI2 k s P : ℝ) - 1 ≤ (surv2.card : ℝ) := by
  classical
  intro β u s' M S
  let L := largeFinset invEps k s β
  let δ : ℝ := 1 / (k : ℝ); let ε : ℝ := 1 / (invEps : ℝ)
  let U₂ := subproblemI2Set k s cert
  have hepos : 0 < invEps := by omega
  have hδpos : 0 < δ := by positivity
  have hs'_nn : ∀ j, 0 ≤ s' j := fun j ↦ (roundDownSizeI2_pos hs u β j).le
  obtain ⟨keptNH, freeExtra, mapBin, hkept_le, hkf_disj, hsurv1_sz, hfree_disj, hkept_pres,
    hsurv1_disj, hsurv1_card⟩ := lingroup2_step1 he hk hs cert hcert P hP hcan
  by_cases hM : M = ∅
  · refine ⟨keptNH, freeExtra, mapBin, hkept_le, hkf_disj, fun B hB ↦ ?_, fun B hB ↦ ?_,
      fun B hB ↦ ⟨(hkept_pres B hB).2.1, (hkept_pres B hB).2.2⟩, hsurv1_disj, ?_⟩
    · obtain ⟨hsub, h1, hhi, _⟩ := hsurv1_sz B hB
      exact ⟨hsub, h1, hhi, by simp [hM]⟩
    · have := (hfree_disj B hB).1
      ext j; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hjB hjS; have hj : j ∈ mapBin B ∩ (M ∪ S) :=
        Finset.mem_inter.mpr ⟨hjB, Finset.mem_union_right _ hjS⟩
      rw [this] at hj; simp at hj
    · have hR_nn : (0 : ℝ) ≤ rewardI2 k s P := Nat.cast_nonneg _
      have hε_nn : 0 ≤ ε := by positivity
      linarith [mul_nonneg hε_nn hR_nn]
  · have hM_ne : M.Nonempty := Finset.nonempty_iff_ne_empty.mpr hM
    have hM_card_le : M.card ≤ β := card_medFinset_le invEps k s β
    have hβpos : 0 < β := lt_of_lt_of_le (Finset.card_pos.mpr hM_ne) hM_card_le
    have hL_card : L.card = (β + 1) * invEps := card_largeFinset_of_medFinset_nonempty hM_ne
    let q := min keptNH.card (Nat.ceil (ε * (β : ℝ)))
    obtain ⟨dropNH, hdrop_sub, hdrop_card, hdrop_max⟩ :=
      exists_top_subset keptNH (fun B ↦ (mapBin B ∩ L).card) q (min_le_left _ _)
    let keptSurv := keptNH \ dropNH
    have hks_sub : keptSurv ⊆ keptNH := Finset.sdiff_subset
    have hks_disj : Disjoint keptSurv freeExtra := Finset.disjoint_of_subset_left hks_sub hkf_disj
    have hsum_kept_L : (∑ B ∈ keptNH, (mapBin B ∩ L).card) ≤ L.card := by
      have hpd : Set.PairwiseDisjoint (keptNH : Set (Finset (Fin n))) fun B ↦ mapBin B ∩ L :=
        fun B₁ h1 B₂ h2 hne ↦ Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
          (hsurv1_disj B₁ (Finset.mem_union_left _ h1) B₂ (Finset.mem_union_left _ h2) hne)
      rw [← Finset.card_biUnion (fun B₁ h1 B₂ h2 hne ↦ hpd h1 h2 hne)]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right)
    let poolL := L \ keptSurv.biUnion fun B ↦ mapBin B ∩ L
    have hpd_ks : Set.PairwiseDisjoint (keptSurv : Set (Finset (Fin n)))
        fun B ↦ mapBin B ∩ L := fun B₁ h1 B₂ h2 hne ↦ Disjoint.mono Finset.inter_subset_left
      Finset.inter_subset_left (hsurv1_disj B₁ (Finset.mem_union_left _ (hks_sub h1))
        B₂ (Finset.mem_union_left _ (hks_sub h2)) hne)
    have hbi_card : (keptSurv.biUnion fun B ↦ mapBin B ∩ L).card =
        ∑ B ∈ keptSurv, (mapBin B ∩ L).card :=
      Finset.card_biUnion (fun B₁ h1 B₂ h2 hne ↦ hpd_ks h1 h2 hne)
    have hpoolL_card : poolL.card = L.card - ∑ B ∈ keptSurv, (mapBin B ∩ L).card := by
      dsimp only [poolL]; rw [Finset.card_sdiff_of_subset
        (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right), hbi_card]
    have hneed_le : (∑ B ∈ keptSurv, (mapBin B ∩ M).card) ≤ poolL.card := by
      by_cases hq : keptNH.card ≤ Nat.ceil (ε * (β : ℝ))
      · have hdrop_all : dropNH = keptNH := Finset.eq_of_subset_of_card_le hdrop_sub (by
          dsimp only [q] at hdrop_card; rw [hdrop_card, min_eq_left hq])
        have hmt : keptSurv = ∅ := by dsimp only [keptSurv]; rw [hdrop_all, Finset.sdiff_self]
        simp [hmt]
      · have hq_eq : q = Nat.ceil (ε * (β : ℝ)) := min_eq_right (le_of_not_ge hq)
        have hpool_ge_β : β ≤ poolL.card := by
          rw [hpoolL_card]
          exact step2_pool_card_ge_beta invEps β hepos hβpos keptNH L.card
            (fun B ↦ (mapBin B ∩ L).card) hkept_le hL_card hsum_kept_L dropNH hdrop_sub
            (hdrop_card.trans hq_eq) hdrop_max
        have hsum_M : (∑ B ∈ keptSurv, (mapBin B ∩ M).card) ≤ M.card := by
          have hpdM : Set.PairwiseDisjoint (keptSurv : Set (Finset (Fin n)))
              fun B ↦ mapBin B ∩ M := fun B₁ h1 B₂ h2 hne ↦ Disjoint.mono Finset.inter_subset_left
            Finset.inter_subset_left (hsurv1_disj B₁ (Finset.mem_union_left _ (hks_sub h1))
              B₂ (Finset.mem_union_left _ (hks_sub h2)) hne)
          rw [← Finset.card_biUnion (fun B₁ h1 B₂ h2 hne ↦ hpdM h1 h2 hne)]
          exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right)
        exact hsum_M.trans (hM_card_le.trans hpool_ge_β)
    obtain ⟨slice, hslice_sub, hslice_card, hslice_disj⟩ :=
      exists_disjoint_slices_finset keptSurv (fun B ↦ (mapBin B ∩ M).card) poolL hneed_le
    have hL_sub_U : L ⊆ U₂ := (largeFinset_subset_nonHugeFinset invEps k s β).trans
      (nonHugeFinset_subset_subproblemI2Set k s cert)
    have hpoolL_sub_L : poolL ⊆ L := Finset.sdiff_subset
    have htrim_ks : ∀ B ∈ keptSurv,
        ∃ B' ⊆ (mapBin B \ M) ∪ slice B,
          B' \ L = ((mapBin B \ M) ∪ slice B) \ L ∧
          1 ≤ binSize s' B' ∧ binSize s' B' < 1 + 3 * δ := fun B hB ↦ by
      have hBnh := hks_sub hB; have hB1 := Finset.mem_union_left freeExtra hBnh
      obtain ⟨_, h1_mb, _, hrest_L⟩ := hsurv1_sz B hB1
      let B0 := (mapBin B \ M) ∪ slice B
      have hdisj_BM_sl : Disjoint (mapBin B \ M) (slice B) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 ↦
          (Finset.mem_sdiff.mp (hslice_sub B hB hx2)).2
            (Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_inter.mpr
              ⟨(Finset.mem_sdiff.mp hx1).1, hpoolL_sub_L (hslice_sub B hB hx2)⟩⟩)
      have hdisj_BM_M : Disjoint (mapBin B \ M) (mapBin B ∩ M) := Finset.disjoint_left.mpr
        fun x hx1 hx2 ↦ (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
      have hmb_eq : mapBin B = (mapBin B \ M) ∪ (mapBin B ∩ M) := by
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
      have hslice_ge : binSize s' (mapBin B ∩ M) ≤ binSize s' (slice B) := by
        simp only [binSize_def]
        refine sum_le_sum_of_all_le s' (mapBin B ∩ M) (slice B) (hslice_card B hB).symm
          fun m hm l hl ↦ ?_
        have hmM : m ∈ M := (Finset.mem_inter.mp hm).2
        have hlL : l ∈ L := hpoolL_sub_L (hslice_sub B hB hl)
        have hm_notH' : m ∉ groupedItemsI2 invEps k s u β := fun hmH' ↦
          Finset.disjoint_left.mp (disjoint_groupedItemsI2_med_small invEps k s u β) hmH'
            (Finset.mem_union_left S hmM)
        dsimp only [s']; rw [roundDownSizeI2_eq_self_of_not_mem hm_notH']
        exact med_le_roundDownSizeI2_large hmM hlL
      have hB0_ge1 : 1 ≤ binSize s' B0 := by
        dsimp only [B0]; rw [binSize_union_disjoint s' hdisj_BM_sl]
        have h1' := h1_mb; conv_lhs at h1' => skip
        rw [hmb_eq, binSize_union_disjoint s' hdisj_BM_M] at h1'; linarith
      have hB0_rest : B0 \ L ⊆ mapBin B \ L := fun x hx ↦ by
        obtain ⟨hx0, hxL⟩ := Finset.mem_sdiff.mp hx
        rcases Finset.mem_union.mp hx0 with hxBM | hxSl
        · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hxBM).1, hxL⟩
        · exact absurd (hpoolL_sub_L (hslice_sub B hB hxSl)) hxL
      have hB0_lt : binSize s' (B0 \ L) < 1 + 3 * δ := by
        have hlt := hrest_L; dsimp only [δ]; rw [mul_one_div]
        exact (binSize_mono hs'_nn hB0_rest).trans_lt hlt
      obtain ⟨B', hB'sub, hB'diff, hB'1, hB'hi⟩ := trimLargeItems s' B0 L (1 + 3 * δ) δ
        (fun j hj ↦ roundDownSizeI2_lt_of_mem_large (Finset.mem_inter.mp hj).2)
        (by rw [← binSize_def]; exact hB0_lt) (by simpa only [binSize_def] using hB0_ge1)
        (by linarith)
      rw [← binSize_def] at hB'1 hB'hi
      exact ⟨B', hB'sub, hB'diff, hB'1, hB'hi⟩
    let finalBin : Finset (Fin n) → Finset (Fin n) := fun B ↦
      if h : B ∈ keptSurv then (htrim_ks B h).choose else mapBin B
    have hfin_ks : ∀ {B}, B ∈ keptSurv →
        finalBin B ⊆ (mapBin B \ M) ∪ slice B ∧
        finalBin B \ L = ((mapBin B \ M) ∪ slice B) \ L ∧
        1 ≤ binSize s' (finalBin B) ∧ binSize s' (finalBin B) < 1 + 3 * δ := fun {B} hB ↦ by
      dsimp only [finalBin]; rw [dite_eq_left hB]; exact (htrim_ks B hB).choose_spec
    refine ⟨keptSurv, freeExtra, finalBin, hks_disj |> fun _ ↦ (Finset.card_le_card hks_sub).trans
        hkept_le, hks_disj, fun B hB ↦ ?_, fun B hB ↦ ?_, fun B hB ↦ ?_,
        fun B₁ h1 B₂ h2 hne ↦ ?_, ?_⟩
    · rcases Finset.mem_union.mp hB with hBks | hBf
      · obtain ⟨hsub, _, h1, hhi⟩ := hfin_ks hBks
        have hsubU : finalBin B ⊆ U₂ := hsub.trans (Finset.union_subset
          (Finset.sdiff_subset.trans (hsurv1_sz B (Finset.mem_union_left _ (hks_sub hBks))).1)
          ((hslice_sub B hBks).trans (hpoolL_sub_L.trans hL_sub_U)))
        have hnoM : finalBin B ∩ M = ∅ := by
          ext j; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro hj hjM
          rcases Finset.mem_union.mp (hsub hj) with hjBM | hjSl
          · exact (Finset.mem_sdiff.mp hjBM).2 hjM
          · exact Finset.disjoint_left.mp (disjoint_largeFinset_medFinset invEps k s β)
              (hpoolL_sub_L (hslice_sub B hBks hjSl)) hjM
        dsimp only [δ] at hhi; rw [mul_one_div] at hhi
        exact ⟨hsubU, h1, hhi, hnoM⟩
      · have hBnk : B ∉ keptSurv := fun h ↦ Finset.disjoint_left.mp hks_disj h hBf
        have hmap : finalBin B = mapBin B := by dsimp only [finalBin]; exact dite_eq_right hBnk
        obtain ⟨hsub, h1, hhi, _⟩ := hsurv1_sz B (Finset.mem_union_right _ hBf)
        have hnoM : mapBin B ∩ M = ∅ := by
          have := (hfree_disj B hBf).1
          ext j; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro hjB hjM; have hj : j ∈ mapBin B ∩ (M ∪ S) :=
            Finset.mem_inter.mpr ⟨hjB, Finset.mem_union_left _ hjM⟩
          rw [this] at hj; simp at hj
        rw [hmap]; exact ⟨hsub, h1, hhi, hnoM⟩
    · have hBnk : B ∉ keptSurv := fun h ↦ Finset.disjoint_left.mp hks_disj h hB
      have hmap : finalBin B = mapBin B := by dsimp only [finalBin]; exact dite_eq_right hBnk
      rw [hmap]; have := (hfree_disj B hB).1
      ext j; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hjB hjS; have hj : j ∈ mapBin B ∩ (M ∪ S) :=
        Finset.mem_inter.mpr ⟨hjB, Finset.mem_union_right _ hjS⟩
      rw [this] at hj; simp at hj
    · obtain ⟨_, hdiff, _, _⟩ := hfin_ks hB
      have hS_eq : finalBin B ∩ S = B ∩ S := by
        rw [← (hkept_pres B (hks_sub hB)).2.1]
        ext j; simp only [Finset.mem_inter]
        refine ⟨fun ⟨hjF, hjS⟩ ↦ ?_, fun ⟨hjM, hjS⟩ ↦ ?_⟩
        · have hj_notL : j ∉ L := fun hjL ↦ Finset.disjoint_left.mp
            (disjoint_largeFinset_smallFinset invEps k s β) hjL hjS
          have hj1 : j ∈ ((mapBin B \ M) ∪ slice B) \ L :=
            hdiff ▸ Finset.mem_sdiff.mpr ⟨hjF, hj_notL⟩
          rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hj1).1 with hjBM | hjSl
          · exact ⟨(Finset.mem_sdiff.mp hjBM).1, hjS⟩
          · exact absurd (hpoolL_sub_L (hslice_sub B hB hjSl)) hj_notL
        · have hj_notL : j ∉ L := fun hjL ↦ Finset.disjoint_left.mp
            (disjoint_largeFinset_smallFinset invEps k s β) hjL hjS
          have hj_notM : j ∉ M := fun hjM ↦ Finset.disjoint_left.mp
            (disjoint_medFinset_smallFinset invEps k s β) hjM hjS
          have hj1 : j ∈ ((mapBin B \ M) ∪ slice B) \ L := Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hjM, hj_notM⟩), hj_notL⟩
          exact ⟨(Finset.mem_sdiff.mp (hdiff.symm ▸ hj1)).1, hjS⟩
      refine ⟨hS_eq, fun B' hB' hne' ↦ ?_⟩
      rw [hS_eq, ← (hkept_pres B (hks_sub hB)).2.1]
      exact (hkept_pres B (hks_sub hB)).2.2 B' hB' hne'
    · have hsrc : ∀ B ∈ keptSurv ∪ freeExtra,
          finalBin B ⊆ mapBin B ∪ (if h : B ∈ keptSurv then slice B else ∅) := fun B hB ↦ by
        rcases Finset.mem_union.mp hB with hBks | hBf
        · dsimp only [finalBin]; rw [dite_eq_left hBks, dite_eq_left hBks]
          exact (htrim_ks B hBks).choose_spec.1.trans (Finset.union_subset
            (Finset.sdiff_subset.trans Finset.subset_union_left) Finset.subset_union_right)
        · have hBnk : B ∉ keptSurv := fun h ↦ Finset.disjoint_left.mp hks_disj h hBf
          dsimp only [finalBin]; rw [dite_eq_right hBnk, dite_eq_right hBnk]
          exact Finset.subset_union_left
      have hdisj_map_sl : ∀ B₁ ∈ keptSurv ∪ freeExtra, ∀ B₂ ∈ keptSurv,
          Disjoint (mapBin B₁) (slice B₂) := fun B₁ hB1 B₂ hB2 ↦
        Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
          have hx_pool := hslice_sub B₂ hB2 hx2
          rcases Finset.mem_union.mp hB1 with h1k | h1f
          · exact (Finset.mem_sdiff.mp hx_pool).2 (Finset.mem_biUnion.mpr
              ⟨B₁, h1k, Finset.mem_inter.mpr ⟨hx1, hpoolL_sub_L hx_pool⟩⟩)
          · have : x ∈ mapBin B₁ ∩ L := Finset.mem_inter.mpr ⟨hx1, hpoolL_sub_L hx_pool⟩
            rw [(hfree_disj B₁ h1f).2] at this; simp at this
      have h1u : B₁ ∈ keptNH ∪ freeExtra := by
        rcases Finset.mem_union.mp h1 with h | h
        · exact Finset.mem_union_left _ (hks_sub h)
        · exact Finset.mem_union_right _ h
      have h2u : B₂ ∈ keptNH ∪ freeExtra := by
        rcases Finset.mem_union.mp h2 with h | h
        · exact Finset.mem_union_left _ (hks_sub h)
        · exact Finset.mem_union_right _ h
      refine Disjoint.mono (hsrc B₁ h1) (hsrc B₂ h2) ?_
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
        ⟨hsurv1_disj B₁ h1u B₂ h2u hne, ?_⟩, Finset.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
      · by_cases h2k : B₂ ∈ keptSurv
        · rw [dite_eq_left h2k]; exact hdisj_map_sl B₁ h1 B₂ h2k
        · rw [dite_eq_right h2k]; exact Finset.disjoint_empty_right _
      · by_cases h1k : B₁ ∈ keptSurv
        · rw [dite_eq_left h1k]; exact (hdisj_map_sl B₂ h2 B₁ h1k).symm
        · rw [dite_eq_right h1k]; exact Finset.disjoint_empty_left _
      · by_cases h1k : B₁ ∈ keptSurv <;> by_cases h2k : B₂ ∈ keptSurv
        · rw [dite_eq_left h1k, dite_eq_left h2k]; exact hslice_disj B₁ h1k B₂ h2k hne
        · rw [dite_eq_right h2k]; exact Finset.disjoint_empty_right _
        · rw [dite_eq_right h1k]; exact Finset.disjoint_empty_left _
        · rw [dite_eq_right h1k]; exact Finset.disjoint_empty_left _
    · have hsurv1_eq :
          keptSurv.card + dropNH.card + freeExtra.card = (keptNH ∪ freeExtra).card := by
        rw [Finset.card_union_of_disjoint hkf_disj]
        have hks_add : keptSurv.card + dropNH.card = keptNH.card := by
          dsimp only [keptSurv]; rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
            Finset.sdiff_union_of_subset hdrop_sub]
        omega
      have hsurv2_eq : (keptSurv ∪ freeExtra).card = keptSurv.card + freeExtra.card :=
        Finset.card_union_of_disjoint hks_disj
      have hdrop_r : (dropNH.card : ℝ) ≤ ε * (β : ℝ) + 1 := by
        have hlt : (Nat.ceil (ε * (β : ℝ)) : ℝ) < ε * (β : ℝ) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hq_le : (q : ℝ) ≤ (Nat.ceil (ε * (β : ℝ)) : ℝ) := by exact_mod_cast min_le_right _ _
        dsimp only [q] at hdrop_card; rw [hdrop_card]; linarith
      have hβ_R : (β : ℝ) ≤ (rewardI2 k s P : ℝ) := by
        exact_mod_cast nonHugeGoodCountI2_le_rewardI2 k s P
      have hdrop_R : (dropNH.card : ℝ) ≤ ε * (rewardI2 k s P : ℝ) + 1 :=
        hdrop_r.trans (by nlinarith [show 0 ≤ ε by positivity])
      have hsurv_r : ((keptSurv ∪ freeExtra).card : ℝ) + (dropNH.card : ℝ) =
          ((keptNH ∪ freeExtra).card : ℝ) := by
        rw [hsurv2_eq]
        exact_mod_cast (by omega :
          keptSurv.card + freeExtra.card + dropNH.card = (keptNH ∪ freeExtra).card)
      dsimp only [ε] at hdrop_R ⊢; linarith

/-- **Lemma 8 (`lingroup2`, `GRBC_arxiv.tex` lines 331–360)**: any canonical $I_2$ solution `P`
satisfying `HasCertHalfI2` induces a feasible packing `cfg` of `BinConfigI2` configurations on the
rounded-down item types `(sTypeI2, nuI2)` whose objective is at least
`(1 - 3 * ε) * rewardI2 k s P - 1`. -/
theorem lingroup2 {invEps k n : ℕ} (he : 12 ≤ invEps) (hk : 4 ≤ k)
    {s : Fin n → ℝ} (hs : IsValidSizes s) (cert : CertificateVec k)
    (hcert : ∀ ψ, (cert ψ).2 ≤ (hugeClassFinset k s ψ).card)
    (P : Finpartition (subproblemI2Set k s cert))
    (hP : HasCertHalfI2 k s cert P) (hcan : IsCanonicalI2Partition k s P) :
    let β := nonHugeGoodCountI2 k s P
    let u := fun ψ ↦ (cert ψ).2
    let sType := sTypeI2 invEps k s u β
    let ν := nuI2 invEps k s u β
    let δ : ℝ := 1 / (k : ℝ)
    ∃ (b : ℕ) (cfg : Fin b → BinConfigI2 sType ν δ),
      (∀ i, (∑ j : Fin b, (cfg j).counts i) ≤ ν i) ∧
      (∑ j : Fin b, (cfg j).sandSpace) ≤ binSize s (smallFinset invEps k s β) ∧
      ((Finset.univ.filter fun j : Fin b ↦ (cfg j).useSand = true).card : ℝ) ≤ (β : ℝ) ∧
      (1 - 3 * (1 / (invEps : ℝ))) * (rewardI2 k s P : ℝ) - 1 ≤
        ∑ j : Fin b, lpRHS_I2 sType ν δ (cfg j) := by
  classical
  intro β u sType ν δ
  let s' := roundDownSizeI2 invEps k s u β
  let M := medFinset invEps k s β
  let S := smallFinset invEps k s β
  let H' := groupedItemsI2 invEps k s u β
  have hs'_nn : ∀ j, 0 ≤ s' j := fun j ↦ (roundDownSizeI2_pos hs u β j).le
  obtain ⟨keptSurv, freeExtra, finalBin, hks_le, hkf_disj, hsurv2_sz, hfree_noS, hkept_S,
    hsurv2_disj, hsurv2_card⟩ := exists_lingroup2_step2 he hk hs cert hcert P hP hcan
  let surv2 := keptSurv ∪ freeExtra
  have hsub_H' : ∀ B ∈ surv2, finalBin B \ S ⊆ H' := fun B hB x hx ↦ by
    obtain ⟨hxB, hxS⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hsubU, _, _, hnoM⟩ := hsurv2_sz B hB
    have hxU : x ∈ subproblemI2Set k s cert := hsubU hxB
    rw [← groupedItemsI2_union_med_small invEps k s cert β, Finset.mem_union] at hxU
    rcases hxU with hxHM | hxS'
    · rcases Finset.mem_union.mp hxHM with hxH' | hxM
      · exact hxH'
      · have : x ∈ finalBin B ∩ M := Finset.mem_inter.mpr ⟨hxB, hxM⟩
        rw [hnoM] at this; simp at this
    · exact absurd hxS' hxS
  let mkCfg : ∀ B ∈ surv2, BinConfigI2 sType ν δ := fun B hB ↦
    let B' := finalBin B
    let counts : Fin (distinctSizesI2 invEps k s u β).card → ℕ :=
      fun i ↦ ((B' \ S).filter fun j ↦ s' j = sType i).card
    have hsum_eq : itemSum sType counts = binSize s' (B' \ S) :=
      sum_card_filter_mul_sTypeI2_eq (hsub_H' B hB)
    have hlt_3δ : itemSum sType counts < 1 + 3 * δ := by
      rw [hsum_eq]
      exact (binSize_mono hs'_nn Finset.sdiff_subset).trans_lt (by
        have hhi := (hsurv2_sz B hB).2.2.1; dsimp only [δ]; rwa [mul_one_div])
    ⟨counts, decide (binSize s' (B' \ S) < 1),
      fun i ↦ card_filter_roundDownSizeI2_le_nuI2 (hsub_H' B hB) i,
      hlt_3δ, fun h ↦ hsum_eq ▸ of_decide_eq_true h⟩
  let eqv := surv2.equivFin
  let cfg : Fin surv2.card → BinConfigI2 sType ν δ := fun j ↦
    mkCfg (eqv.symm j).1 (eqv.symm j).2
  refine ⟨surv2.card, cfg, fun i ↦ ?_, ?_, ?_, ?_⟩
  · have hsum_s2 : (∑ j : Fin surv2.card, (cfg j).counts i) =
        ∑ B ∈ surv2, ((finalBin B \ S).filter fun x ↦ s' x = sType i).card := by
      rw [Equiv.sum_comp eqv.symm fun B : surv2 ↦
        ((finalBin B.1 \ S).filter fun x ↦ s' x = sType i).card,
        Finset.sum_coe_sort_eq_attach surv2,
        Finset.sum_attach surv2 fun B ↦ ((finalBin B \ S).filter fun x ↦ s' x = sType i).card]
    rw [hsum_s2]
    have hpd : Set.PairwiseDisjoint (surv2 : Set (Finset (Fin n)))
        fun B ↦ (finalBin B \ S).filter fun x ↦ s' x = sType i :=
      fun B₁ h1 B₂ h2 hne ↦ Disjoint.mono (Finset.filter_subset _ _ |>.trans Finset.sdiff_subset)
        (Finset.filter_subset _ _ |>.trans Finset.sdiff_subset) (hsurv2_disj B₁ h1 B₂ h2 hne)
    rw [← Finset.card_biUnion (fun B₁ h1 B₂ h2 hne ↦ hpd h1 h2 hne)]
    dsimp only [ν]; rw [nuI2_def]
    refine Finset.card_le_card (Finset.biUnion_subset.mpr fun B hB x hx ↦ ?_)
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hsub_H' B hB hx.1, hx.2⟩
  · have hsum_s2 : (∑ j : Fin surv2.card, (cfg j).sandSpace) =
        ∑ B : surv2, (mkCfg B.1 B.2).sandSpace :=
      Equiv.sum_comp eqv.symm fun B : surv2 ↦ (mkCfg B.1 B.2).sandSpace
    rw [hsum_s2, Finset.sum_coe_sort_eq_attach surv2]
    have hterm : ∀ B ∈ surv2, (B_mem : B ∈ surv2) →
        (mkCfg B B_mem).sandSpace ≤ binSize s (finalBin B ∩ S) := fun B _ hB ↦ by
      have hs'_S : binSize s' (finalBin B ∩ S) = binSize s (finalBin B ∩ S) := by
        simp only [binSize_def]
        refine Finset.sum_congr rfl fun x hx ↦ roundDownSizeI2_eq_self_of_not_mem fun hxH' ↦ ?_
        exact Finset.disjoint_left.mp (disjoint_groupedItemsI2_med_small invEps k s u β) hxH'
          (Finset.mem_union_right M (Finset.mem_inter.mp hx).2)
      by_cases hlt1 : binSize s' (finalBin B \ S) < 1
      · have htrue : (mkCfg B hB).useSand = true := decide_eq_true hlt1
        rw [(mkCfg B hB).sandSpace_of_true htrue]
        have hsum_eq : itemSum sType (mkCfg B hB).counts = binSize s' (finalBin B \ S) :=
          sum_card_filter_mul_sTypeI2_eq (hsub_H' B hB)
        have h1_B := (hsurv2_sz B hB).2.1
        have hdisj_sd : Disjoint (finalBin B \ S) (finalBin B ∩ S) :=
          Finset.disjoint_left.mpr fun x h1 h2 ↦
            (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
        have hsplit : binSize s' (finalBin B) =
            binSize s' (finalBin B \ S) + binSize s' (finalBin B ∩ S) := by
          rw [← binSize_union_disjoint s' hdisj_sd,
            show finalBin B \ S ∪ finalBin B ∩ S = finalBin B by
              ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto]
        linarith
      · have hfalse : (mkCfg B hB).useSand = false := decide_eq_false hlt1
        rw [(mkCfg B hB).sandSpace_of_false hfalse]
        exact binSize_nonneg (fun x ↦ (isValidSizes_iff.mp hs x).1.le) _
    have hpdS : Set.PairwiseDisjoint (surv2 : Set (Finset (Fin n))) fun B ↦ finalBin B ∩ S :=
      fun B₁ h1 B₂ h2 hne ↦ Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
        (hsurv2_disj B₁ h1 B₂ h2 hne)
    calc (∑ B ∈ surv2.attach, (mkCfg B.1 B.2).sandSpace)
        ≤ ∑ B ∈ surv2.attach, binSize s (finalBin B.1 ∩ S) :=
          Finset.sum_le_sum fun B _ ↦ hterm B.1 B.2 B.2
      _ = ∑ B ∈ surv2, binSize s (finalBin B ∩ S) :=
          Finset.sum_attach surv2 (fun B ↦ binSize s (finalBin B ∩ S))
      _ = binSize s (surv2.biUnion fun B ↦ finalBin B ∩ S) := by
          simp only [binSize_def]
          rw [← Finset.sum_biUnion (fun B₁ h1 B₂ h2 hne ↦ hpdS h1 h2 hne)]
      _ ≤ binSize s S := binSize_mono (fun x ↦ (isValidSizes_iff.mp hs x).1.le)
          (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right)
  · have himg : (Finset.univ.filter fun j : Fin surv2.card ↦ (cfg j).useSand = true).card ≤
        keptSurv.card := by
      have hmaps : Set.MapsTo (fun j : Fin surv2.card ↦ (eqv.symm j).1)
          (Finset.univ.filter fun j : Fin surv2.card ↦ (cfg j).useSand = true :
            Set (Fin surv2.card)) (keptSurv : Set (Finset (Fin n))) := fun j hj ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hj
        have hlt1 : binSize s' (finalBin (eqv.symm j).1 \ S) < 1 := of_decide_eq_true hj.2
        rcases Finset.mem_union.mp (eqv.symm j).2 with hks | hf
        · exact hks
        · exfalso
          have hS_emp : finalBin (eqv.symm j).1 ∩ S = ∅ := hfree_noS _ hf
          have hsub_eq : finalBin (eqv.symm j).1 \ S = finalBin (eqv.symm j).1 := by
            ext x; simp only [Finset.mem_sdiff]; exact ⟨(·.1), fun hx ↦ ⟨hx, fun hxS ↦ by
              have : x ∈ finalBin (eqv.symm j).1 ∩ S := Finset.mem_inter.mpr ⟨hx, hxS⟩
              rw [hS_emp] at this; simp at this⟩⟩
          rw [hsub_eq] at hlt1
          linarith [(hsurv2_sz _ (eqv.symm j).2).2.1]
      exact Finset.card_le_card_of_injOn (fun j ↦ (eqv.symm j).1) hmaps fun _ _ _ _ h ↦
        eqv.symm.injective (Subtype.ext h)
    exact_mod_cast himg.trans hks_le
  · have hunit : ∀ j : Fin surv2.card, lpRHS_I2 sType ν δ (cfg j) = 1 := fun j ↦ by
      refine lpRHS_I2_apply_of_isUnitReward (BinConfigI2.isUnitReward_iff.mpr ?_)
      by_cases hlt1 : binSize s' (finalBin (eqv.symm j).1 \ S) < 1
      · exact Or.inl (decide_eq_true hlt1)
      · refine Or.inr ?_
        rw [sum_card_filter_mul_sTypeI2_eq (hsub_H' _ (eqv.symm j).2)]
        exact not_lt.mp hlt1
    rw [Finset.sum_congr rfl fun j _ ↦ hunit j, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one]
    exact hsurv2_card

end Lemma8

end Papers.arxiv_2202_10904
