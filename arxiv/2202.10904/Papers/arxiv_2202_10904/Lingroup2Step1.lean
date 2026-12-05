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

public import Papers.arxiv_2202_10904.CanonicalI2

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 8 Step 1: Shifting Items of $\mathcal{H}'$ in Free Bins (`arXiv:2202.10904v1`, §5.1)

Formalizes the certificate sum bound (`hasCertHalfI2_sum_u_bound`) and Step 1 of Lemma 8
(`lingroup2_step1`), replacing rounded-down items of $\mathcal{H}' = L \cup \bigcup_\psi S(\psi, 2)$
in free good bins of a canonical $I_2$ partition by left-shifted representatives while bounding the
lost good bins by $2\varepsilon \cdot \mathrm{opt}_2$. All results are proved under standard Lean
axioms.

## Main declarations

- `lingroup2_step1`: Step 1 of Lemma 8 on canonical $I_2$ partitions.

## Source correspondence

- `GRBC_arxiv.tex` (`arXiv:2202.10904v1`):
  Section 5.1 (lines 339–354, Step 1 of Lemma 8 / ).
-/

public section

namespace Papers.arxiv_2202_10904

section Lemma8Step1

private theorem two_mul_inv_k_sq_lt_I2 {k : ℕ} (hk : 4 ≤ k) :
    (2 * k : ℝ) * (1 / (k : ℝ) ^ 3) < 1 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (2 * k : ℝ) * (1 / (k : ℝ) ^ 3) = 2 / (k : ℝ) ^ 2 := by field_simp
  have h2 : 2 / (k : ℝ) ^ 2 < 1 / (k : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hkpos]; nlinarith
  exact h1.symm ▸ h2

private theorem card_inter_huge_lt_two_mul_of_good {k n : ℕ} (hk : 4 ≤ k) {s : Fin n → ℝ}
    {B : Finset (Fin n)} (hB : IsGoodBinI2 (1 / (k : ℝ)) s B) (hs_nn : ∀ j, 0 ≤ s j) :
    (B ∩ hugeFinset k s).card < 2 * k := by
  have hkpos : 0 < k := by omega
  have hle : 3 / (k : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hkpos)]; exact_mod_cast (by omega : 3 ≤ k)
  have hsz : binSize s (B ∩ hugeFinset k s) < 1 + 3 / (k : ℝ) := by
    have hsub := binSize_mono hs_nn (Finset.inter_subset_left (s₁ := B) (s₂ := hugeFinset k s))
    have hhi := (isGoodBinI2_iff.mp hB).2; rw [mul_one_div] at hhi; linarith
  exact card_huge_lt_two_mul hkpos hle hsz fun j hj ↦
    isHuge_iff.mp (mem_hugeFinset_iff.mp (Finset.mem_inter.mp hj).2)

private theorem hasCertHalfI2_sum_u_bound {k n : ℕ} (hk : 4 ≤ k) {s : Fin n → ℝ}
    (hs : IsValidSizes s) (cert : CertificateVec k)
    {U : Finset (Fin n)} (P : Finpartition U) (hP : HasCertHalfI2 k s cert P) :
    (1 / (k : ℝ)) / 4 * (∑ ψ : Fin (hugeClassCount k), ((cert ψ).2 : ℝ)) ≤
      (rewardI2 k s P : ℝ) := by
  classical
  let G := P.parts.filter (IsGoodBinI2 (1 / (k : ℝ)) s)
  have hhalf : ∑ ψ : Fin (hugeClassCount k), (((cert ψ).2 : ℝ) / 2) ≤
      ∑ ψ : Fin (hugeClassCount k), ∑ B ∈ G, ((B ∩ hugeClassFinset k s ψ).card : ℝ) :=
    Finset.sum_le_sum fun ψ _ ↦ (hasCertHalfI2_iff k s cert P).mp hP ψ
  have hsumB : ∑ B ∈ G, ∑ ψ : Fin (hugeClassCount k), ((B ∩ hugeClassFinset k s ψ).card : ℝ) ≤
      (G.card : ℝ) * (2 * k : ℝ) := by
    calc ∑ B ∈ G, ∑ ψ : Fin (hugeClassCount k), ((B ∩ hugeClassFinset k s ψ).card : ℝ)
        ≤ ∑ B ∈ G, ((B ∩ hugeFinset k s).card : ℝ) := by
          refine Finset.sum_le_sum fun B _ ↦ ?_
          have hpd : Set.PairwiseDisjoint (Set.univ : Set (Fin (hugeClassCount k)))
              fun ψ ↦ B ∩ hugeClassFinset k s ψ := fun ψ₁ _ ψ₂ _ hne ↦
            Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
              (hugeClassFinset_pairwiseDisjoint k s (Set.mem_univ ψ₁) (Set.mem_univ ψ₂) hne)
          rw [← Nat.cast_sum, ← Finset.card_biUnion
            (fun ψ₁ _ ψ₂ _ hne ↦ hpd (Set.mem_univ ψ₁) (Set.mem_univ ψ₂) hne)]
          refine Nat.cast_le.mpr (Finset.card_le_card fun j hj ↦ ?_)
          obtain ⟨ψ, _, hjψ⟩ := Finset.mem_biUnion.mp hj
          rw [Finset.mem_inter] at hjψ ⊢
          exact ⟨hjψ.1, hugeClassFinset_subset_hugeFinset k s ψ hjψ.2⟩
      _ ≤ ∑ _B ∈ G, (2 * k : ℝ) := Finset.sum_le_sum fun B hB ↦ by
          exact_mod_cast (card_inter_huge_lt_two_mul_of_good hk (Finset.mem_filter.mp hB).2
            fun j ↦ (isValidSizes_iff.mp hs j).1.le).le
      _ = (G.card : ℝ) * (2 * k : ℝ) := by simp
  have hsum_u : (1 / 2 : ℝ) * ∑ ψ : Fin (hugeClassCount k), ((cert ψ).2 : ℝ) =
      ∑ ψ : Fin (hugeClassCount k), (((cert ψ).2 : ℝ) / 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_comm] at hsumB
  have hcomb : (1 / 2 : ℝ) * ∑ ψ : Fin (hugeClassCount k), ((cert ψ).2 : ℝ) ≤
      (G.card : ℝ) * (2 * k : ℝ) := hsum_u ▸ hhalf.trans hsumB
  have hk_r : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [rewardI2_eq_card_filter]
  have hdiv := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)))
  have hL : (1 / (2 * (k : ℝ))) * ((1 / 2 : ℝ) * ∑ ψ, ((cert ψ).2 : ℝ)) =
      (1 / (k : ℝ)) / 4 * ∑ ψ, ((cert ψ).2 : ℝ) := by ring
  have hR : (1 / (2 * (k : ℝ))) * ((G.card : ℝ) * (2 * k : ℝ)) = (G.card : ℝ) := by field_simp
  exact hL ▸ hR ▸ hdiv

private noncomputable def step1RepItem (invEps k : ℕ) (hepos : 0 < invEps) (hkpos : 0 < k)
    {n : ℕ} (s : Fin n → ℝ) (u : Fin (hugeClassCount k) → ℕ) (β : ℕ)
    (freeItems : Finset (Fin n)) (y : Fin n) : Option (Fin n) := by
  classical
  let K := linearGroupCount invEps k
  have hK : 0 < K := linearGroupCount_pos hepos hkpos
  exact match classOfI2 invEps k s u β y with
  | none => none
  | some c =>
    let L_c := classListI2 invEps k s u β c
    if L_c.length < K then if y ∈ freeItems then some y else none
    else shiftLeftItem (L_c.filter fun j ↦ decide (j ∈ freeItems))
      (groupSize L_c.length K ⟨0, hK⟩) y

private theorem step1RepItem_spec {invEps k n : ℕ} (hepos : 0 < invEps) (hk : 2 ≤ k)
    {s : Fin n → ℝ} (hs : IsValidSizes s) (u : Fin (hugeClassCount k) → ℕ) (β : ℕ)
    (freeItems : Finset (Fin n)) {y x : Fin n} (hyfree : y ∈ freeItems)
    (hrep : step1RepItem invEps k hepos (by omega) s u β freeItems y = some x) :
    x ∈ freeItems ∧ x ∈ groupedItemsI2 invEps k s u β ∧
      classOfI2 invEps k s u β x = classOfI2 invEps k s u β y ∧
      s y ≤ roundDownSizeI2 invEps k s u β x ∧
      (y ∈ largeFinset invEps k s β → x ∈ largeFinset invEps k s β) ∧
      (∀ ψ, y ∈ firstItems k s ψ (u ψ) →
        x ∈ firstItems k s ψ (u ψ) ∧
        roundDownSizeI2 invEps k s u β x - s y < 1 / (k : ℝ) ^ 3) := by
  classical
  have hkpos : 0 < k := by omega
  let K := linearGroupCount invEps k
  have hK : 0 < K := linearGroupCount_pos hepos hkpos
  dsimp only [step1RepItem] at hrep
  cases hcls : classOfI2 invEps k s u β y with
  | none => rw [hcls] at hrep; cases hrep
  | some c =>
    rw [hcls] at hrep; dsimp only at hrep
    have hy_cls := classOfI2_eq_some_iff.mp hcls
    have to_H' : ∀ {z c'}, z ∈ classListI2 invEps k s u β c' →
        z ∈ groupedItemsI2 invEps k s u β := fun {z c'} hz ↦ by
      cases c' with
      | inl u0 =>
        cases u0; exact mem_groupedItemsI2_iff.mpr (Or.inl (mem_classListI2_inl_iff.mp hz))
      | inr ψ =>
        exact mem_groupedItemsI2_iff.mpr (Or.inr ⟨ψ, mem_classListI2_inr_iff.mp hz⟩)
    by_cases hlen : (classListI2 invEps k s u β c).length < K
    · rw [ite_eq_left hlen, ite_eq_left hyfree, Option.some.injEq] at hrep; subst hrep
      have hs'y : roundDownSizeI2 invEps k s u β y = s y := by
        rw [roundDownSizeI2_eq_roundDownSizeList hcls, roundDownSizeList_eq_self_of_lt s hlen]
      refine ⟨hyfree, to_H' hy_cls, hcls, hs'y ▸ le_rfl, id, fun ψ hyF ↦ ⟨hyF, ?_⟩⟩
      rw [hs'y, sub_self]; positivity
    · rw [ite_eq_right hlen] at hrep
      have hKL : K ≤ (classListI2 invEps k s u β c).length := not_lt.mp hlen
      let L_sub := (classListI2 invEps k s u β c).filter fun j ↦ decide (j ∈ freeItems)
      have hnd : L_sub.Nodup := (nodup_classListI2 invEps k s u β c).filter _
      obtain ⟨j, _, hx_eq, _, _⟩ :=
        (shiftLeftItem_eq_some_iff hnd (groupSize (classListI2 invEps k s u β c).length K ⟨0, hK⟩)
          y x).mp hrep
      have hx_mem := List.mem_filter.mp (hx_eq ▸ List.getElem_mem j.2 : x ∈ L_sub)
      have hxfree : x ∈ freeItems := by simpa using hx_mem.2
      have hx_cls : classOfI2 invEps k s u β x = some c := classOfI2_eq_some_iff.mpr hx_mem.1
      have hle : s y ≤ roundDownSizeI2 invEps k s u β x := by
        rw [roundDownSizeI2_eq_roundDownSizeList hx_cls]
        exact le_roundDownSizeList_of_shiftLeftItem_antitone hK s
          (nodup_classListI2 invEps k s u β c) hKL
          (pairwise_antitone_classListI2 invEps k s u β c) List.filter_sublist le_rfl hrep
      refine ⟨hxfree, to_H' hx_mem.1, hx_cls, hle, fun hyL ↦ ?_, fun ψ hyF ↦ ?_⟩
      · have hc : c = .inl () := Option.some.inj (hcls.symm.trans
          (classOfI2_eq_some_iff.mpr (mem_classListI2_inl_iff.mpr hyL)))
        exact mem_classListI2_inl_iff.mp (hc ▸ hx_mem.1)
      · have hc : c = .inr ψ := Option.some.inj (hcls.symm.trans
          (classOfI2_eq_some_iff.mpr ((mem_classListI2_inr_iff (u := u)).mpr hyF)))
        have hxF : x ∈ firstItems k s ψ (u ψ) := mem_classListI2_inr_iff.mp (hc ▸ hx_mem.1)
        have hsx_le := roundDownSizeI2_le invEps k s u β x
        have hdiff := hugeClassFinset_size_diff_lt hk hs (firstItems_subset hxF)
          (firstItems_subset hyF)
        exact ⟨hxF, by linarith [(abs_lt.mp hdiff).2]⟩

private theorem step1RepItem_inj {invEps k n : ℕ} (hepos : 0 < invEps) (hk : 2 ≤ k)
    {s : Fin n → ℝ} (hs : IsValidSizes s) (u : Fin (hugeClassCount k) → ℕ) (β : ℕ)
    (freeItems : Finset (Fin n)) {y₁ y₂ x : Fin n}
    (hy1 : y₁ ∈ freeItems) (hy2 : y₂ ∈ freeItems)
    (hr1 : step1RepItem invEps k hepos (by omega) s u β freeItems y₁ = some x)
    (hr2 : step1RepItem invEps k hepos (by omega) s u β freeItems y₂ = some x) : y₁ = y₂ := by
  classical
  have hcls_eq := (step1RepItem_spec hepos hk hs u β freeItems hy1 hr1).2.2.1.symm.trans
    (step1RepItem_spec hepos hk hs u β freeItems hy2 hr2).2.2.1
  dsimp only [step1RepItem] at hr1 hr2
  cases hc1 : classOfI2 invEps k s u β y₁ with
  | none => rw [hc1] at hr1; cases hr1
  | some c =>
    have hc2 : classOfI2 invEps k s u β y₂ = some c := hcls_eq.symm.trans hc1
    rw [hc1] at hr1; rw [hc2] at hr2; dsimp only at hr1 hr2
    by_cases hlen : (classListI2 invEps k s u β c).length < linearGroupCount invEps k
    · rw [ite_eq_left hlen, ite_eq_left hy1, Option.some.injEq] at hr1
      rw [ite_eq_left hlen, ite_eq_left hy2, Option.some.injEq] at hr2; exact hr1.trans hr2.symm
    · rw [ite_eq_right hlen] at hr1 hr2
      exact shiftLeftItem_inj ((nodup_classListI2 invEps k s u β c).filter _) _ hr1 hr2

private theorem step1_lostL_bound {invEps k n : ℕ} (he : 12 ≤ invEps) (hk : 4 ≤ k)
    (s : Fin n → ℝ) (u : Fin (hugeClassCount k) → ℕ) (β : ℕ)
    (freeItems lostRepSet : Finset (Fin n)) (Gcard : ℕ) (hβG : β ≤ Gcard)
    (hlost_sub : ∀ y ∈ lostRepSet, y ∈ freeItems ∧
      step1RepItem invEps k (by omega) (by omega) s u β freeItems y = none) :
    ((lostRepSet ∩ largeFinset invEps k s β).card : ℝ) ≤
      (1 / (invEps : ℝ)) * (Gcard : ℝ) := by
  classical
  have hepos : 0 < invEps := by omega
  have hkpos : 0 < k := by omega
  let K := linearGroupCount invEps k; have hK : 0 < K := linearGroupCount_pos hepos hkpos
  let L := largeFinset invEps k s β
  have hlen_inl : (classListI2 invEps k s u β (.inl ())).length = L.card := by
    rw [classListI2_inl, ← List.toFinset_card_of_nodup (nodup_largeList invEps k s β),
      ← largeFinset_def]
  let L_sub := (classListI2 invEps k s u β (.inl ())).filter fun j ↦ decide (j ∈ freeItems)
  let G_shift := groupSize (classListI2 invEps k s u β (.inl ())).length K ⟨0, hK⟩
  by_cases hKL : K ≤ L.card
  · have hsubL : lostRepSet ∩ L ⊆
        L_sub.toFinset.filter fun y ↦ shiftLeftItem L_sub G_shift y = none := by
      intro y hy; rcases Finset.mem_inter.mp hy with ⟨hy_rep, hyL⟩
      obtain ⟨hy_free, hy_none⟩ := hlost_sub y hy_rep
      have hcls : classOfI2 invEps k s u β y = some (.inl ()) :=
        classOfI2_eq_some_iff.mpr (mem_classListI2_inl_iff.mpr hyL)
      dsimp only [step1RepItem] at hy_none; rw [hcls] at hy_none; dsimp only at hy_none
      rw [ite_eq_right (not_lt.mpr (hlen_inl ▸ hKL))] at hy_none
      rw [Finset.mem_filter, List.mem_toFinset]
      exact ⟨List.mem_filter.mpr ⟨mem_classListI2_inl_iff.mpr hyL, by simp [hy_free]⟩, hy_none⟩
    have hcardL : (lostRepSet ∩ L).card ≤ G_shift :=
      (Finset.card_le_card hsubL).trans (card_filter_shiftLeftItem_none_le _ _)
    have hL_le := card_largeFinset_le invEps k s β
    have hK_le_L : K ≤ (β + 1) * invEps := hKL.trans hL_le
    have h_invk : invEps * k ≤ β + 1 := by
      dsimp only [K] at hK_le_L; rw [linearGroupCount_def] at hK_le_L
      nlinarith [show 0 < invEps by omega]
    have hβ_ge : 47 ≤ β := by nlinarith [he, hk]
    have hGs_le : (G_shift : ℝ) ≤
        2 * (1 / (invEps : ℝ)) ^ 2 * (1 / (k : ℝ)) * (L.card : ℝ) := by
      dsimp only [G_shift]; rw [hlen_inl]
      exact groupSize_zero_le_two_mul_eps_sq_delta hepos hkpos hKL
    have hL_real : (L.card : ℝ) ≤ ((β + 1 : ℕ) : ℝ) * (invEps : ℝ) := by exact_mod_cast hL_le
    have he_ne : (invEps : ℝ) ≠ 0 := by positivity
    have hk_r : (4 : ℝ) ≤ k := by exact_mod_cast hk
    have h2δ : 2 * (1 / (k : ℝ)) ≤ 1 / 2 := by
      rw [show 2 * (1 / (k : ℝ)) = 2 / (k : ℝ) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hβ1 : ((β + 1 : ℕ) : ℝ) ≤ 2 * (β : ℝ) := by
      push_cast; linarith [show (1 : ℝ) ≤ β by exact_mod_cast (by omega : 1 ≤ β)]
    calc ((lostRepSet ∩ L).card : ℝ) ≤ (G_shift : ℝ) := by exact_mod_cast hcardL
      _ ≤ 2 * (1 / (invEps : ℝ)) ^ 2 * (1 / (k : ℝ)) * (L.card : ℝ) := hGs_le
      _ ≤ 2 * (1 / (invEps : ℝ)) ^ 2 * (1 / (k : ℝ)) * (((β + 1 : ℕ) : ℝ) * (invEps : ℝ)) :=
          mul_le_mul_of_nonneg_left hL_real (by positivity)
      _ = (2 * (1 / (k : ℝ))) * (1 / (invEps : ℝ)) * ((β + 1 : ℕ) : ℝ) := by field_simp
      _ ≤ (1 / 2 : ℝ) * (1 / (invEps : ℝ)) * (2 * (β : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2δ (by positivity))
            hβ1 (by positivity) (by positivity)
      _ = (1 / (invEps : ℝ)) * (β : ℝ) := by ring
      _ ≤ (1 / (invEps : ℝ)) * (Gcard : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hβG) (by positivity)
  · have hemp : lostRepSet ∩ L = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
      obtain ⟨hy_rep, hyL⟩ := Finset.mem_inter.mp hy
      obtain ⟨hy_free, hy_none⟩ := hlost_sub y hy_rep
      have hcls : classOfI2 invEps k s u β y = some (.inl ()) :=
        classOfI2_eq_some_iff.mpr (mem_classListI2_inl_iff.mpr hyL)
      dsimp only [step1RepItem] at hy_none; rw [hcls] at hy_none; dsimp only at hy_none
      rw [ite_eq_left (hlen_inl.symm ▸ not_le.mp hKL), ite_eq_left hy_free] at hy_none
      cases hy_none
    rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity

private theorem step1_lostH_bound {invEps k n : ℕ} (he : 12 ≤ invEps) (hk : 4 ≤ k)
    {s : Fin n → ℝ} (hs : IsValidSizes s) (cert : CertificateVec k)
    (hcert : ∀ ψ, (cert ψ).2 ≤ (hugeClassFinset k s ψ).card)
    {U : Finset (Fin n)} (P : Finpartition U) (hP : HasCertHalfI2 k s cert P)
    (β : ℕ) (freeItems lostRepSet : Finset (Fin n))
    (hlost_sub : ∀ y ∈ lostRepSet, y ∈ freeItems ∧
      y ∈ groupedItemsI2 invEps k s (fun ψ ↦ (cert ψ).2) β ∧
      step1RepItem invEps k (by omega) (by omega) s (fun ψ ↦ (cert ψ).2) β freeItems y = none) :
    ((lostRepSet \ largeFinset invEps k s β).card : ℝ) ≤
      (1 / (invEps : ℝ)) * (rewardI2 k s P : ℝ) := by
  classical
  have hkpos : 0 < k := by omega
  have hepos : 0 < invEps := by omega
  let u := fun ψ ↦ (cert ψ).2
  let K := linearGroupCount invEps k; have hK : 0 < K := linearGroupCount_pos hepos hkpos
  have hlen_inr : ∀ ψ, (classListI2 invEps k s u β (.inr ψ)).length = u ψ :=
    fun ψ ↦ length_classListI2_inr_of_le invEps k s u β (hcert ψ)
  let subL := fun ψ ↦ (classListI2 invEps k s u β (.inr ψ)).filter fun j ↦ decide (j ∈ freeItems)
  have hsubH : lostRepSet \ largeFinset invEps k s β ⊆ Finset.univ.biUnion fun ψ ↦
      if K ≤ u ψ then
        (subL ψ).toFinset.filter fun y ↦
          shiftLeftItem (subL ψ) (groupSize (classListI2 invEps k s u β (.inr ψ)).length K ⟨0, hK⟩)
            y = none
      else ∅ := by
    intro y hy; obtain ⟨hy_rep, hy_notL⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨hy_free, hy_H', hy_none⟩ := hlost_sub y hy_rep
    rcases mem_groupedItemsI2_iff.mp hy_H' with hyL | ⟨ψ, hψ⟩
    · exact absurd hyL hy_notL
    · have hcls : classOfI2 invEps k s u β y = some (.inr ψ) :=
        classOfI2_eq_some_iff.mpr ((mem_classListI2_inr_iff (u := u)).mpr hψ)
      have hge : K ≤ u ψ := by
        rw [← hlen_inr ψ]; by_contra hlt; rw [not_le] at hlt
        dsimp only [step1RepItem] at hy_none; rw [hcls] at hy_none; dsimp only at hy_none
        rw [ite_eq_left hlt, ite_eq_left hy_free] at hy_none; cases hy_none
      dsimp only [step1RepItem] at hy_none; rw [hcls] at hy_none; dsimp only at hy_none
      rw [ite_eq_right (not_lt.mpr (hlen_inr ψ ▸ hge))] at hy_none
      rw [Finset.mem_biUnion]; refine ⟨ψ, Finset.mem_univ ψ, ?_⟩
      rw [ite_eq_left hge, Finset.mem_filter, List.mem_toFinset]
      exact ⟨List.mem_filter.mpr ⟨(mem_classListI2_inr_iff (u := u)).mpr hψ, by simp [hy_free]⟩,
        hy_none⟩
  have h1 : (lostRepSet \ largeFinset invEps k s β).card ≤ ∑ ψ : Fin (hugeClassCount k),
      if K ≤ u ψ then groupSize (u ψ) K ⟨0, hK⟩ else 0 := by
    refine (Finset.card_le_card hsubH).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum fun ψ _ ↦ ?_
    split_ifs with hge
    · simpa [hlen_inr ψ] using card_filter_shiftLeftItem_none_le _ _
    · simp
  have h1r : ((lostRepSet \ largeFinset invEps k s β).card : ℝ) ≤ ∑ ψ : Fin (hugeClassCount k),
      if linearGroupCount invEps k ≤ u ψ then
        (groupSize (u ψ) (linearGroupCount invEps k)
          ⟨0, linearGroupCount_pos hepos hkpos⟩ : ℝ)
      else 0 := by exact_mod_cast h1
  exact h1r.trans (sum_groupSize_zero_le_eps_mul he hkpos Finset.univ u (Nat.cast_nonneg _)
    (hasCertHalfI2_sum_u_bound hk hs cert P hP))

/-- **Step 1 of Lemma 8 (`GRBC_arxiv.tex` lines 339–354)**: on any canonical partition `P`
satisfying `HasCertHalfI2`, shifting free items along `classListI2` (in `L` and each `S(ψ, 2)`)
produces disjoint rounded-down bins `surv1 = keptNH ∪ freeExtra` of size in `[1, 1 + 3δ)` (even
without `L`-items), preserving `M` and `S` in `keptNH`, excluding `M ∪ S ∪ L` from `freeExtra`,
and retaining `(1 - 2ε) * rewardI2 k s P ≤ surv1.card`. -/
theorem lingroup2_step1 {invEps k n : ℕ} (he : 12 ≤ invEps) (hk : 4 ≤ k)
    {s : Fin n → ℝ} (hs : IsValidSizes s) (cert : CertificateVec k)
    (hcert : ∀ ψ, (cert ψ).2 ≤ (hugeClassFinset k s ψ).card)
    (P : Finpartition (subproblemI2Set k s cert))
    (hP : HasCertHalfI2 k s cert P) (hcan : IsCanonicalI2Partition k s P) :
    let β := nonHugeGoodCountI2 k s P
    let u := fun ψ ↦ (cert ψ).2
    let s' := roundDownSizeI2 invEps k s u β
    let L := largeFinset invEps k s β
    let M := medFinset invEps k s β
    let S := smallFinset invEps k s β
    ∃ (keptNH freeExtra : Finset (Finset (Fin n))) (mapBin : Finset (Fin n) → Finset (Fin n)),
      let surv1 := keptNH ∪ freeExtra
      keptNH.card ≤ β ∧
      Disjoint keptNH freeExtra ∧
      (∀ B ∈ surv1, mapBin B ⊆ subproblemI2Set k s cert ∧
        1 ≤ binSize s' (mapBin B) ∧ binSize s' (mapBin B) < 1 + 3 / (k : ℝ) ∧
        binSize s' (mapBin B \ L) < 1 + 3 / (k : ℝ)) ∧
      (∀ B ∈ freeExtra, mapBin B ∩ (M ∪ S) = ∅ ∧ mapBin B ∩ L = ∅) ∧
      (∀ B ∈ keptNH, mapBin B ∩ M = B ∩ M ∧ mapBin B ∩ S = B ∩ S ∧
        (∀ B' ∈ P.parts, B' ≠ B → Disjoint (mapBin B ∩ S) (B' ∩ S))) ∧
      (∀ B₁ ∈ surv1, ∀ B₂ ∈ surv1, B₁ ≠ B₂ → Disjoint (mapBin B₁) (mapBin B₂)) ∧
      (1 - 2 * (1 / (invEps : ℝ))) * (rewardI2 k s P : ℝ) ≤ (surv1.card : ℝ) := by
  classical
  intro β u s' L M S
  let δ : ℝ := 1 / (k : ℝ); let ε : ℝ := 1 / (invEps : ℝ)
  let U₂ := subproblemI2Set k s cert; let X := nonHugeFinset k s
  let H' := groupedItemsI2 invEps k s u β
  have hkpos : 0 < k := by omega
  have hepos : 0 < invEps := by omega
  have hδpos : 0 < δ := by positivity
  have h2k_inv : (2 * k : ℝ) * (1 / (k : ℝ) ^ 3) < δ := two_mul_inv_k_sq_lt_I2 hk
  have hs'_nn : ∀ j, 0 ≤ s' j := fun j ↦ (roundDownSizeI2_pos hs u β j).le
  let G := P.parts.filter (IsGoodBinI2 δ s)
  let goodNH := P.parts.filter fun B ↦ IsGoodBinI2 δ s B ∧ (B ∩ X).Nonempty
  have hG_eq_rew : G.card = rewardI2 k s P := by
    rw [rewardI2_eq_card_filter]
  have hgoodNH_sub : goodNH ⊆ G := fun B hB ↦ by
    rw [Finset.mem_filter] at hB ⊢; exact ⟨hB.1, hB.2.1⟩
  let keptBins := G.filter fun B ↦ 1 + δ ≤ binSize s B
  let freeBins := G.filter fun B ↦ binSize s B < 1 + δ
  have hG_disj : Disjoint keptBins freeBins := Finset.disjoint_left.mpr fun B h1 h2 ↦ by
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hG_union : keptBins ∪ freeBins = G := by
    ext B; simp only [keptBins, freeBins, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim (·.1) (·.1), fun h ↦ by
      by_cases hle : 1 + δ ≤ binSize s B <;> [exact Or.inl ⟨h, hle⟩;
        exact Or.inr ⟨h, lt_of_not_ge hle⟩]⟩
  have hkept_pure : ∀ B ∈ keptBins, Disjoint B X := fun B hB ↦
    Finset.disjoint_left.mpr fun j hjB hjX ↦ by
      have hBG := (Finset.mem_filter.mp hB).1
      have hlt := ((isCanonicalI2Partition_iff k s P).mp hcan).1 B (Finset.mem_filter.mp hBG).1
        (Finset.mem_filter.mp hBG).2 ⟨j, Finset.mem_inter.mpr ⟨hjB, hjX⟩⟩
      linarith [(Finset.mem_filter.mp hB).2]
  let freeItems : Finset (Fin n) := freeBins.biUnion id
  have hfree_sub : freeItems ⊆ U₂ := Finset.biUnion_subset.mpr fun B hB ↦
    P.le (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1
  have hfree_part : ∀ x ∈ freeItems, P.part x ∈ freeBins := fun x hx ↦ by
    obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hx
    rwa [P.part_eq_of_mem (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1 hxB]
  let repItem := step1RepItem invEps k hepos hkpos s u β freeItems
  let fullFreeBins := freeBins.filter fun B ↦ ∀ y ∈ B ∩ H', (repItem y).isSome
  let repFn : Fin n → Fin n := fun y ↦ (repItem y).getD y
  have hrepFn_eq : ∀ {B}, B ∈ fullFreeBins → ∀ y ∈ B ∩ H', repItem y = some (repFn y) :=
    fun hB y hy ↦ by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((Finset.mem_filter.mp hB).2 y hy)
      dsimp only [repFn]; rw [hx]; rfl
  let rawFree : Finset (Fin n) → Finset (Fin n) := fun B ↦ (B ∩ H').image repFn ∪ (B \ H')
  have hraw_trim : ∀ B ∈ fullFreeBins, ∃ B' ⊆ rawFree B,
      B' \ L = rawFree B \ L ∧ 1 ≤ binSize s' B' ∧ binSize s' B' < 1 + 3 * δ ∧
        binSize s' (B' \ L) < 1 + 2 * δ := fun B hB ↦ by
    have hBfree := (Finset.mem_filter.mp hB).1; have hBG := (Finset.mem_filter.mp hBfree).1
    have hBgood := (Finset.mem_filter.mp hBG).2; have hBP := (Finset.mem_filter.mp hBG).1
    have hBlt : binSize s B < 1 + δ := (Finset.mem_filter.mp hBfree).2
    have hB_free : ∀ y ∈ B, y ∈ freeItems := fun y hy ↦ Finset.mem_biUnion.mpr ⟨B, hBfree, hy⟩
    have hinjOn : Set.InjOn repFn (↑(B ∩ H') : Set (Fin n)) := fun y₁ hy1 y₂ hy2 heq ↦ by
      have hy1' := Finset.mem_coe.mp hy1; have hy2' := Finset.mem_coe.mp hy2
      exact step1RepItem_inj hepos (by omega) hs u β freeItems
        (hB_free y₁ (Finset.mem_inter.mp hy1').1) (hB_free y₂ (Finset.mem_inter.mp hy2').1)
        (hrepFn_eq hB y₁ hy1') (heq ▸ hrepFn_eq hB y₂ hy2')
    have hdisj_img : Disjoint ((B ∩ H').image repFn) (B \ H') :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx1
        exact (Finset.mem_sdiff.mp hx2).2 (step1RepItem_spec hepos (by omega) hs u β freeItems
          (hB_free y (Finset.mem_inter.mp hy).1) (hrepFn_eq hB y hy)).2.1
    have hsum_diff : binSize s' (B \ H') = binSize s (B \ H') := by
      simp only [binSize_def]
      exact Finset.sum_congr rfl fun y hy ↦
        roundDownSizeI2_eq_self_of_not_mem (Finset.mem_sdiff.mp hy).2
    have hraw_1 : 1 ≤ binSize s' (rawFree B) := by
      dsimp only [rawFree]
      rw [binSize_union_disjoint s' hdisj_img, binSize_def, Finset.sum_image hinjOn]
      have h1 : binSize s (B ∩ H') ≤ ∑ y ∈ B ∩ H', s' (repFn y) := by
        rw [binSize_def]
        exact Finset.sum_le_sum fun y hy ↦ (step1RepItem_spec hepos (by omega) hs u β freeItems
          (hB_free y (Finset.mem_inter.mp hy).1) (hrepFn_eq hB y hy)).2.2.2.1
      have hB_eq : binSize s B = binSize s (B ∩ H') + binSize s (B \ H') := by
        rw [← binSize_union_disjoint s disjoint_inf_sdiff,
          show B ∩ H' ∪ B \ H' = B by ext j; simp]
      linarith [(isGoodBinI2_iff.mp hBgood).1]
    have hrest_lt : binSize s' (rawFree B \ L) < 1 + 2 * δ := by
      have hsub_rest : rawFree B \ L ⊆ ((B ∩ hugeFinset k s).image repFn) ∪ (B \ H') := by
        intro x hx; rcases Finset.mem_sdiff.mp hx with ⟨hx_raw, hxL⟩
        rcases Finset.mem_union.mp hx_raw with hx_img | hx_diff
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx_img
          have hyB := (Finset.mem_inter.mp hy).1
          have hy_notL : y ∉ L := fun hyL ↦ hxL
            ((step1RepItem_spec hepos (by omega) hs u β freeItems
              (hB_free y hyB) (hrepFn_eq hB y hy)).2.2.2.2.1 hyL)
          have hy_huge : y ∈ hugeFinset k s := by
            rcases mem_groupedItemsI2_iff.mp (Finset.mem_inter.mp hy).2 with hyL | ⟨ψ, hψ⟩
            · exact absurd hyL hy_notL
            · exact hugeClassFinset_subset_hugeFinset k s ψ (firstItems_subset hψ)
          exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨y, Finset.mem_inter.mpr ⟨hyB, hy_huge⟩, rfl⟩)
        · exact Finset.mem_union_right _ hx_diff
      have h_huge_sub : B ∩ hugeFinset k s ⊆ B ∩ H' := fun y hy ↦ by
        obtain ⟨hyB, hyH⟩ := Finset.mem_inter.mp hy
        rcases mem_subproblemI2Set_iff.mp (P.le hBP hyB) with hyX | ⟨ψ, hψ⟩
        · exact absurd (mem_hugeFinset_iff.mp hyH) (mem_nonHugeFinset_iff.mp hyX)
        · exact Finset.mem_inter.mpr ⟨hyB, mem_groupedItemsI2_iff.mpr (Or.inr ⟨ψ, hψ⟩)⟩
      have h_huge_lt : ∀ y ∈ B ∩ hugeFinset k s, s' (repFn y) < s y + 1 / (k : ℝ) ^ 3 :=
        fun y hy ↦ by
          obtain ⟨hyB, hyH⟩ := Finset.mem_inter.mp hy
          rcases mem_subproblemI2Set_iff.mp (P.le hBP hyB) with hyX | ⟨ψ, hψ⟩
          · exact absurd (mem_hugeFinset_iff.mp hyH) (mem_nonHugeFinset_iff.mp hyX)
          · linarith [((step1RepItem_spec hepos (by omega) hs u β freeItems
              (hB_free y hyB) (hrepFn_eq hB y (h_huge_sub hy))).2.2.2.2.2 ψ hψ).2]
      have hdisj_huge : Disjoint ((B ∩ hugeFinset k s).image repFn) (B \ H') :=
        Finset.disjoint_of_subset_left (Finset.image_subset_image h_huge_sub) hdisj_img
      have hsum_huge : binSize s' ((B ∩ hugeFinset k s).image repFn) ≤
          binSize s (B ∩ hugeFinset k s) + (2 * k : ℝ) * (1 / (k : ℝ) ^ 3) := by
        rw [binSize_def, binSize_def,
          Finset.sum_image (hinjOn.mono (by exact_mod_cast h_huge_sub))]
        have hsum_le : ∑ y ∈ B ∩ hugeFinset k s, s' (repFn y) ≤
            (∑ y ∈ B ∩ hugeFinset k s, s y) +
              ((B ∩ hugeFinset k s).card : ℝ) * (1 / (k : ℝ) ^ 3) := by
          calc ∑ y ∈ B ∩ hugeFinset k s, s' (repFn y)
              ≤ ∑ y ∈ B ∩ hugeFinset k s, (s y + 1 / (k : ℝ) ^ 3) :=
                Finset.sum_le_sum fun y hy ↦ (h_huge_lt y hy).le
            _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        have hcard_lt := card_inter_huge_lt_two_mul_of_good hk hBgood
          fun j ↦ (isValidSizes_iff.mp hs j).1.le
        have hcm : ((B ∩ hugeFinset k s).card : ℝ) * (1 / (k : ℝ) ^ 3) ≤
            (2 * k : ℝ) * (1 / (k : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_lt.le) (by positivity)
        linarith
      have hdisj_orig : Disjoint (B ∩ hugeFinset k s) (B \ H') := Finset.disjoint_left.mpr
        fun y hy1 hy2 ↦ (Finset.mem_sdiff.mp hy2).2 (Finset.mem_inter.mp (h_huge_sub hy1)).2
      have horig_le : binSize s (B ∩ hugeFinset k s) + binSize s (B \ H') ≤ binSize s B := by
        rw [← binSize_union_disjoint s hdisj_orig]
        exact binSize_mono (fun j ↦ (isValidSizes_iff.mp hs j).1.le)
          (Finset.union_subset Finset.inter_subset_left Finset.sdiff_subset)
      calc binSize s' (rawFree B \ L)
          ≤ binSize s' (((B ∩ hugeFinset k s).image repFn) ∪ (B \ H')) :=
            binSize_mono hs'_nn hsub_rest
        _ = binSize s' ((B ∩ hugeFinset k s).image repFn) + binSize s' (B \ H') :=
            binSize_union_disjoint s' hdisj_huge
        _ < binSize s (B ∩ hugeFinset k s) + δ + binSize s (B \ H') := by linarith
        _ ≤ binSize s B + δ := by linarith
        _ < 1 + 2 * δ := by linarith
    obtain ⟨B', hB'sub, hB'diff, hB'1, hB'hi⟩ := trimLargeItems s' (rawFree B) L (1 + 3 * δ) δ
      (fun j hj ↦ roundDownSizeI2_lt_of_mem_large (Finset.mem_inter.mp hj).2)
      (by rw [← binSize_def]; linarith) (by simpa only [binSize_def] using hraw_1) (by linarith)
    rw [← binSize_def] at hB'1 hB'hi
    exact ⟨B', hB'sub, hB'diff, hB'1, hB'hi, hB'diff ▸ hrest_lt⟩
  let trimFree : Finset (Fin n) → Finset (Fin n) := fun B ↦
    if h : B ∈ fullFreeBins then (hraw_trim B h).choose else B
  have htrimFree_spec : ∀ {B}, B ∈ fullFreeBins →
      trimFree B ⊆ rawFree B ∧ trimFree B \ L = rawFree B \ L ∧
        1 ≤ binSize s' (trimFree B) ∧ binSize s' (trimFree B) < 1 + 3 * δ ∧
        binSize s' (trimFree B \ L) < 1 + 2 * δ := fun {B} hB ↦ by
    dsimp only [trimFree]; rw [dite_eq_left hB]; exact (hraw_trim B hB).choose_spec
  let keptNH := fullFreeBins ∩ goodNH
  let freeExtra := keptBins ∪ (fullFreeBins \ goodNH)
  let mapBin : Finset (Fin n) → Finset (Fin n) := fun B ↦
    if B ∈ fullFreeBins then trimFree B else B
  have hsurv_eq : keptNH ∪ freeExtra = keptBins ∪ fullFreeBins := by
    ext B; simp only [keptNH, freeExtra, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hkf_disj : Disjoint keptNH freeExtra := Finset.disjoint_left.mpr fun B h1 h2 ↦ by
    rcases Finset.mem_inter.mp h1 with ⟨hBf, hBg⟩
    rcases Finset.mem_union.mp h2 with hBk | hBd
    · exact Finset.disjoint_left.mp hG_disj hBk (Finset.mem_filter.mp hBf).1
    · exact (Finset.mem_sdiff.mp hBd).2 hBg
  refine ⟨keptNH, freeExtra, mapBin, ?_, hkf_disj, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [β]; rw [nonHugeGoodCountI2_eq_card_filter]
    exact Finset.card_le_card Finset.inter_subset_right
  · intro B hB; rw [hsurv_eq] at hB
    rcases Finset.mem_union.mp hB with hBk | hBf
    · have hBnk : B ∉ fullFreeBins := fun h ↦
        Finset.disjoint_left.mp hG_disj hBk (Finset.mem_filter.mp h).1
      have hmap : mapBin B = B := by dsimp only [mapBin]; exact ite_eq_right hBnk
      have hBG := (Finset.mem_filter.mp hBk).1
      have hBP := (Finset.mem_filter.mp hBG).1; have hBgood := (Finset.mem_filter.mp hBG).2
      have hB_sub_F : ∀ j ∈ B, ∃ ψ, j ∈ firstItems k s ψ (u ψ) := fun j hj ↦ by
        rcases mem_subproblemI2Set_iff.mp (P.le hBP hj) with hjX | ⟨ψ, hψ⟩
        · exact absurd hjX (Finset.disjoint_left.mp (hkept_pure B hBk) hj)
        · exact ⟨ψ, hψ⟩
      have hcard_lt : B.card < 2 * k := by
        have heq : B ∩ hugeFinset k s = B := Finset.inter_eq_left.mpr fun j hj ↦ by
          obtain ⟨ψ, hψ⟩ := hB_sub_F j hj
          exact hugeClassFinset_subset_hugeFinset k s ψ (firstItems_subset hψ)
        simpa [heq] using card_inter_huge_lt_two_mul_of_good hk hBgood
          fun j ↦ (isValidSizes_iff.mp hs j).1.le
      have hdiff : binSize s B - binSize s' B ≤ (2 * k : ℝ) * (1 / (k : ℝ) ^ 3) := by
        simp only [binSize_def, ← Finset.sum_sub_distrib]
        calc ∑ j ∈ B, (s j - s' j)
            ≤ ∑ _j ∈ B, (1 / (k : ℝ) ^ 3) := Finset.sum_le_sum fun j hj ↦ by
              obtain ⟨ψ, hψ⟩ := hB_sub_F j hj
              exact (sub_roundDownSizeI2_lt_of_mem_firstItems (by omega) hs hψ).le
          _ = (B.card : ℝ) * (1 / (k : ℝ) ^ 3) := by simp
          _ ≤ (2 * k : ℝ) * (1 / (k : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_lt.le) (by positivity)
      have h1 : 1 ≤ binSize s' B := by linarith [(Finset.mem_filter.mp hBk).2]
      have hhi : binSize s' B < 1 + 3 * δ := by
        have hle : binSize s' B ≤ binSize s B := by
          simp only [binSize_def]
          exact Finset.sum_le_sum fun j _ ↦ roundDownSizeI2_le invEps k s u β j
        linarith [(isGoodBinI2_iff.mp hBgood).2]
      have hrest : binSize s' (B \ L) < 1 + 3 * δ :=
        (binSize_mono hs'_nn Finset.sdiff_subset).trans_lt hhi
      rw [hmap]; dsimp only [δ] at hhi hrest; rw [mul_one_div] at hhi hrest
      exact ⟨P.le hBP, h1, hhi, hrest⟩
    · have hBfree := (Finset.mem_filter.mp hBf).1
      have hBP := (Finset.mem_filter.mp (Finset.mem_filter.mp hBfree).1).1
      obtain ⟨hsub, _, h1, hhi, hrest⟩ := htrimFree_spec hBf
      have hmap : mapBin B = trimFree B := by dsimp only [mapBin]; exact ite_eq_left hBf
      have hsub_U : trimFree B ⊆ U₂ := hsub.trans (Finset.union_subset
        (Finset.image_subset_iff.mpr fun y hy ↦
          hfree_sub (step1RepItem_spec hepos (by omega) hs u β freeItems
            (Finset.mem_biUnion.mpr ⟨B, hBfree, (Finset.mem_inter.mp hy).1⟩)
            (hrepFn_eq hBf y hy)).1)
        (Finset.sdiff_subset.trans (P.le hBP)))
      have hrest3 : binSize s' (trimFree B \ L) < 1 + 3 * δ := by linarith
      rw [hmap]; dsimp only [δ] at hhi hrest3; rw [mul_one_div] at hhi hrest3
      exact ⟨hsub_U, h1, hhi, hrest3⟩
  · intro B hB
    have hdisj_MS_L : ∀ {B'}, Disjoint B' X → B' ∩ (M ∪ S) = ∅ ∧ B' ∩ L = ∅ := fun hdisjX ↦
      ⟨Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_right
        (Finset.union_subset (medFinset_subset_nonHugeFinset invEps k s β)
          (smallFinset_subset_nonHugeFinset invEps k s β)) hdisjX),
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_right
          (largeFinset_subset_nonHugeFinset invEps k s β) hdisjX)⟩
    rcases Finset.mem_union.mp hB with hBk | hBd
    · have hBnk : B ∉ fullFreeBins := fun h ↦
        Finset.disjoint_left.mp hG_disj hBk (Finset.mem_filter.mp h).1
      dsimp only [mapBin]; rw [ite_eq_right hBnk]; exact hdisj_MS_L (hkept_pure B hBk)
    · rcases Finset.mem_sdiff.mp hBd with ⟨hBf, hBnot⟩
      have hBfree := (Finset.mem_filter.mp hBf).1; have hBG := (Finset.mem_filter.mp hBfree).1
      have hdisjX : Disjoint B X := Finset.disjoint_left.mpr fun j hjB hjX ↦
        hBnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hBG).1,
          (Finset.mem_filter.mp hBG).2, ⟨j, Finset.mem_inter.mpr ⟨hjB, hjX⟩⟩⟩)
      dsimp only [mapBin]; rw [ite_eq_left hBf]
      refine hdisj_MS_L (Finset.disjoint_of_subset_left (htrimFree_spec hBf).1 ?_)
      rw [Finset.disjoint_left]; intro x hx hxX
      rcases Finset.mem_union.mp hx with hx_img | hx_diff
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx_img
        have hyB := (Finset.mem_inter.mp hy).1
        have hy_notL : y ∉ L := fun hyL ↦
          Finset.disjoint_left.mp hdisjX hyB (largeFinset_subset_nonHugeFinset invEps k s β hyL)
        rcases mem_groupedItemsI2_iff.mp (Finset.mem_inter.mp hy).2 with hyL | ⟨ψ, hψ⟩
        · exact absurd hyL hy_notL
        · have hxF := ((step1RepItem_spec hepos (by omega) hs u β freeItems
            (Finset.mem_biUnion.mpr ⟨B, hBfree, hyB⟩) (hrepFn_eq hBf y hy)).2.2.2.2.2 ψ hψ).1
          exact (mem_nonHugeFinset_iff.mp hxX)
            (mem_hugeClassFinset_iff.mp (firstItems_subset hxF)).1
      · exact Finset.disjoint_left.mp hdisjX (Finset.mem_sdiff.mp hx_diff).1 hxX
  · intro B hB; rcases Finset.mem_inter.mp hB with ⟨hBf, hBnh⟩
    have hBP := (Finset.mem_filter.mp hBnh).1
    dsimp only [mapBin]; rw [ite_eq_left hBf]
    obtain ⟨hsub, hdiff, _, _, _⟩ := htrimFree_spec hBf
    have hpres_MS : ∀ A : Finset (Fin n), A ⊆ M ∪ S → Disjoint L A → trimFree B ∩ A = B ∩ A := by
      intro A hAM hLA
      have hraw_A : rawFree B ∩ A = B ∩ A := by
        ext j; simp only [rawFree, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨h | h, hjA⟩
          · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
            have hjH' := (step1RepItem_spec hepos (by omega) hs u β freeItems
              (Finset.mem_biUnion.mpr ⟨B, (Finset.mem_filter.mp hBf).1,
                (Finset.mem_inter.mp hy).1⟩) (hrepFn_eq hBf y hy)).2.1
            exact absurd (hAM hjA)
              (Finset.disjoint_left.mp (disjoint_groupedItemsI2_med_small invEps k s u β) hjH')
          · exact ⟨h.1, hjA⟩
        · rintro ⟨hjB, hjA⟩; refine ⟨Or.inr ⟨hjB, fun hjH' ↦ ?_⟩, hjA⟩
          exact absurd (hAM hjA)
            (Finset.disjoint_left.mp (disjoint_groupedItemsI2_med_small invEps k s u β) hjH')
      ext j; refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
      · obtain ⟨hj', hjA⟩ := Finset.mem_inter.mp hj
        exact hraw_A ▸ Finset.mem_inter.mpr ⟨hsub hj', hjA⟩
      · have hj_notL : j ∉ L :=
          fun hjL ↦ Finset.disjoint_left.mp hLA hjL (Finset.mem_inter.mp hj).2
        have h1 : j ∈ rawFree B \ L :=
          Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (hraw_A ▸ hj)).1, hj_notL⟩
        exact Finset.mem_inter.mpr
          ⟨(Finset.mem_sdiff.mp (hdiff ▸ h1)).1, (Finset.mem_inter.mp hj).2⟩
    have htrim_M := hpres_MS M Finset.subset_union_left
      (disjoint_largeFinset_medFinset invEps k s β)
    have htrim_S := hpres_MS S Finset.subset_union_right
      (disjoint_largeFinset_smallFinset invEps k s β)
    refine ⟨htrim_M, htrim_S, fun B' hB'P hne ↦ ?_⟩
    rw [htrim_S]
    exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
      (P.disjoint hBP hB'P hne.symm)
  · intro B₁ hB1 B₂ hB2 hne; rw [hsurv_eq] at hB1 hB2
    have hB_part : ∀ B ∈ keptBins ∪ fullFreeBins, B ∈ P.parts := fun B hB ↦ by
      rcases Finset.mem_union.mp hB with hBk | hBf
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hBk).1).1
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hBf).1).1).1
    have hB1P := hB_part B₁ hB1; have hB2P := hB_part B₂ hB2
    have hPdisj : Disjoint B₁ B₂ := P.disjoint hB1P hB2P hne
    have hmem_src : ∀ B ∈ keptBins ∪ fullFreeBins, ∀ x ∈ mapBin B,
        (x ∈ B ∧ B ∈ keptBins) ∨
        (∃ hBf : B ∈ fullFreeBins, ∃ y ∈ B ∩ H', x = repFn y ∧ x ∈ freeItems ∧ x ∈ H') ∨
        (x ∈ B \ H' ∧ B ∈ fullFreeBins) := fun B hB x hx ↦ by
      rcases Finset.mem_union.mp hB with hBk | hBf
      · have hBnk : B ∉ fullFreeBins := fun h ↦
          Finset.disjoint_left.mp hG_disj hBk (Finset.mem_filter.mp h).1
        dsimp only [mapBin] at hx; rw [ite_eq_right hBnk] at hx; exact Or.inl ⟨hx, hBk⟩
      · dsimp only [mapBin] at hx; rw [ite_eq_left hBf] at hx
        rcases Finset.mem_union.mp ((htrimFree_spec hBf).1 hx) with hx_img | hx_diff
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx_img
          have hprop := step1RepItem_spec hepos (by omega) hs u β freeItems
            (Finset.mem_biUnion.mpr ⟨B, (Finset.mem_filter.mp hBf).1,
              (Finset.mem_inter.mp hy).1⟩) (hrepFn_eq hBf y hy)
          exact Or.inr (Or.inl ⟨hBf, y, hy, rfl, hprop.1, hprop.2.1⟩)
        · exact Or.inr (Or.inr ⟨hx_diff, hBf⟩)
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases hmem_src B₁ hB1 x hx1 with ⟨hxB1, h1k⟩ | ⟨h1f, y₁, hy1, hx1_eq, hxf1, hxH'1⟩ |
        ⟨hx1d, _⟩ <;>
      rcases hmem_src B₂ hB2 x hx2 with ⟨hxB2, h2k⟩ | ⟨h2f, y₂, hy2, hx2_eq, hxf2, hxH'2⟩ |
          ⟨hx2d, _⟩
    · exact Finset.disjoint_left.mp hPdisj hxB1 hxB2
    · have hpx := hfree_part x hxf2; rw [P.part_eq_of_mem hB1P hxB1] at hpx
      exact Finset.disjoint_left.mp hG_disj h1k hpx
    · exact Finset.disjoint_left.mp hPdisj hxB1 (Finset.mem_sdiff.mp hx2d).1
    · have hpx := hfree_part x hxf1; rw [P.part_eq_of_mem hB2P hxB2] at hpx
      exact Finset.disjoint_left.mp hG_disj h2k hpx
    · have hy_eq := step1RepItem_inj hepos (by omega) hs u β freeItems
        (Finset.mem_biUnion.mpr
          ⟨B₁, (Finset.mem_filter.mp h1f).1, (Finset.mem_inter.mp hy1).1⟩)
        (Finset.mem_biUnion.mpr
          ⟨B₂, (Finset.mem_filter.mp h2f).1, (Finset.mem_inter.mp hy2).1⟩)
        (hx1_eq ▸ hrepFn_eq h1f y₁ hy1) (hx2_eq ▸ hrepFn_eq h2f y₂ hy2)
      exact Finset.disjoint_left.mp hPdisj (Finset.mem_inter.mp hy1).1
        (hy_eq ▸ (Finset.mem_inter.mp hy2).1)
    · exact (Finset.mem_sdiff.mp hx2d).2 hxH'1
    · exact Finset.disjoint_left.mp hPdisj (Finset.mem_sdiff.mp hx1d).1 hxB2
    · exact (Finset.mem_sdiff.mp hx1d).2 hxH'2
    · exact Finset.disjoint_left.mp hPdisj
        (Finset.mem_sdiff.mp hx1d).1 (Finset.mem_sdiff.mp hx2d).1
  · have hkf_disj' : Disjoint keptBins fullFreeBins :=
      Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hG_disj
    let lostBins := freeBins \ fullFreeBins
    have hlost_eq : fullFreeBins.card + lostBins.card = freeBins.card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hlost_exists : ∀ B ∈ lostBins, ∃ y ∈ B ∩ H', repItem y = none := fun B hB ↦ by
      obtain ⟨hBfree, hBnot⟩ := Finset.mem_sdiff.mp hB
      rw [Finset.mem_filter, not_and] at hBnot
      have hnot := hBnot hBfree; push Not at hnot
      obtain ⟨y, hyB, hnone⟩ := hnot; exact ⟨y, hyB, Option.not_isSome_iff_eq_none.mp hnone⟩
    let lostRepSet := (freeItems ∩ H').filter fun y ↦ repItem y = none
    have hlost_le : lostBins.card ≤ lostRepSet.card := by
      by_cases hemp : lostBins = ∅
      · simp [hemp]
      · obtain ⟨B₀, hB0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        obtain ⟨y₀, _⟩ := hlost_exists B₀ hB0
        let pickLost : Finset (Fin n) → Fin n := fun B ↦
          if h : B ∈ lostBins then (hlost_exists B h).choose else y₀
        refine Finset.card_le_card_of_injOn pickLost (fun B hB ↦ ?_) (fun B₁ hB1 B₂ hB2 heq ↦ ?_)
        · rw [Finset.mem_coe] at hB; have hspec := (hlost_exists B hB).choose_spec
          have hpick : pickLost B = (hlost_exists B hB).choose := dite_eq_left hB
          have hyB := Finset.mem_inter.mp (hpick ▸ hspec.1)
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨B, (Finset.mem_sdiff.mp hB).1, hyB.1⟩, hyB.2⟩,
            hpick ▸ hspec.2⟩)
        · rw [Finset.mem_coe] at hB1 hB2
          have hpick1 : pickLost B₁ = (hlost_exists B₁ hB1).choose := by
            dsimp only [pickLost]; exact dite_eq_left hB1
          have hpick2 : pickLost B₂ = (hlost_exists B₂ hB2).choose := by
            dsimp only [pickLost]; exact dite_eq_left hB2
          have hy1 : pickLost B₁ ∈ B₁ := hpick1.symm ▸
            (Finset.mem_inter.mp (hlost_exists B₁ hB1).choose_spec.1).1
          have hy2 : pickLost B₁ ∈ B₂ := heq ▸ hpick2.symm ▸
            (Finset.mem_inter.mp (hlost_exists B₂ hB2).choose_spec.1).1
          exact (P.part_eq_of_mem (Finset.mem_filter.mp (Finset.mem_filter.mp
            (Finset.mem_sdiff.mp hB1).1).1).1 hy1).symm.trans (P.part_eq_of_mem
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hB2).1).1).1 hy2)
    have hlost_split : lostRepSet.card ≤ (lostRepSet ∩ L).card + (lostRepSet \ L).card := by
      rw [← Finset.card_union_of_disjoint disjoint_inf_sdiff,
        show lostRepSet ∩ L ∪ lostRepSet \ L = lostRepSet by ext j; simp]
    have hβG : β ≤ G.card := by
      dsimp only [β]; rw [nonHugeGoodCountI2_eq_card_filter]; exact Finset.card_le_card hgoodNH_sub
    have hlostL_bound := step1_lostL_bound he hk s u β freeItems lostRepSet G.card hβG
      fun y hy ↦ ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hy).1).1,
        (Finset.mem_filter.mp hy).2⟩
    have hlostH_bound := step1_lostH_bound he hk hs cert hcert P hP β freeItems lostRepSet
      fun y hy ↦ ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hy).1).1,
        (Finset.mem_inter.mp (Finset.mem_filter.mp hy).1).2, (Finset.mem_filter.mp hy).2⟩
    have hlost_eps : (lostBins.card : ℝ) ≤ 2 * ε * (G.card : ℝ) := by
      have h1 : (lostBins.card : ℝ) ≤
          ((lostRepSet ∩ L).card : ℝ) + ((lostRepSet \ L).card : ℝ) := by
        exact_mod_cast hlost_le.trans hlost_split
      dsimp only [ε]; rw [← hG_eq_rew] at hlostH_bound; linarith
    have hG_nat : keptBins.card + fullFreeBins.card + lostBins.card = G.card := by
      rw [← hG_union, Finset.card_union_of_disjoint hG_disj]; omega
    have hsurv_card : (keptNH ∪ freeExtra).card = keptBins.card + fullFreeBins.card := by
      rw [hsurv_eq, Finset.card_union_of_disjoint hkf_disj']
    have hG_real : ((keptNH ∪ freeExtra).card : ℝ) + (lostBins.card : ℝ) = (G.card : ℝ) := by
      rw [hsurv_card]; exact_mod_cast hG_nat
    rw [← hG_eq_rew]
    change (1 - 2 * ε) * (G.card : ℝ) ≤ ((keptNH ∪ freeExtra).card : ℝ)
    linarith

end Lemma8Step1

end Papers.arxiv_2202_10904
