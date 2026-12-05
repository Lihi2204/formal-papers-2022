module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Bitsch and Alexandru Constantinescu,
   "The first Cotangent Cohomology Module for Matroids", arXiv:2204.05777 (v1),
   https://arxiv.org/abs/2204.05777. Original paper copyright (c) 2022 William Bitsch and
   Alexandru Constantinescu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2204_05777.DiscreteMatroidsAndRank

/-!
# Reconstruction of Non-Discrete Matroids from `T^1`

Formalizes Lemma 5.4 and Theorem 5.5 of William Bitsch and Alexandru Constantinescu,
*The first Cotangent Cohomology Module for Matroids* (`arXiv:2204.05777v1`).

## Main results

- `IsMatroidComplex.eq_of_complexRank_eq_one_of_finrank_gradedFirstCotangent_eq`: **Lemma 5.4**,
  reconstructing rank-1 non-discrete matroids from degreewise dimensions of `T^1`.
- `IsMatroidComplex.eq_of_not_isAlgebraicallyRigid_of_finrank_gradedFirstCotangent_eq`:
  **Theorem 5.5**, reconstructing any non-discrete matroid from the graded dimensions of `T^1`.
-/

@[expose] public section

open MvPolynomial

namespace Papers.arxiv_2204_05777

/-! ### 3. Reconstruction of matroids from `T^1` (Lemma 5.4 and Theorem 5.5) -/

section Reconstruction

universe u

variable {ι : Type u} (K : Type u) [Field K]

private lemma card_le_one_of_complexRank_eq_one [Fintype ι]
    {M : LowerSet (Finset ι)} (hrk : complexRank M = 1) {F : Finset ι} (hF : F ∈ M) :
    F.card ≤ 1 :=
  (le_complexRank_of_mem hF).trans_eq hrk

private lemma mem_complexMinNonfaces_of_complexRank_eq_one [Fintype ι] [DecidableEq ι]
    {M : LowerSet (Finset ι)} (hM : IsMatroidComplex M) (hrk : complexRank M = 1)
    {C : Finset ι} :
    C ∈ complexMinNonfaces M ↔
      (∃ v : ι, ({v} : Finset ι) ∉ M ∧ C = {v}) ∨
        (∃ u v : ι, u ≠ v ∧ ({u} : Finset ι) ∈ M ∧ ({v} : Finset ι) ∈ M ∧ C = {u, v}) := by
  rw [mem_complexMinNonfaces_iff]
  refine ⟨fun ⟨hCnot, hsub⟩ ↦ ?_, ?_⟩
  · have hCne : C.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl; exact hCnot ((isMatroidComplex_def _).mp hM).1
    by_cases hC1 : C.card = 1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hC1
      exact Or.inl ⟨v, hCnot, rfl⟩
    · have hC2 : 2 ≤ C.card := by have := Finset.card_pos.mpr hCne; omega
      have hCle2 : C.card ≤ 2 := by
        obtain ⟨x, hx⟩ := hCne
        have herase_mem := hsub (Finset.erase_ssubset hx)
        have herase_le := card_le_one_of_complexRank_eq_one hrk herase_mem
        rw [Finset.card_erase_of_mem hx] at herase_le
        omega
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (by omega : C.card = 2)
      refine Or.inr ⟨u, v, huv, ?_, ?_, rfl⟩
      · exact hsub (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr
          (Finset.mem_insert_self u {v}), fun heq ↦ huv.symm (Finset.mem_singleton.mp
            ((Finset.ext_iff.mp heq v).mpr (Finset.mem_insert_of_mem
              (Finset.mem_singleton_self v))))⟩)
      · exact hsub (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)), fun heq ↦ huv
            (Finset.mem_singleton.mp ((Finset.ext_iff.mp heq u).mpr
              (Finset.mem_insert_self u {v})))⟩)
  · rintro (⟨v, hv, rfl⟩ | ⟨u, v, huv, hu, hv, rfl⟩)
    · refine ⟨hv, fun D hD ↦ ?_⟩
      rw [Finset.ssubset_singleton_iff] at hD; subst hD; exact ((isMatroidComplex_def _).mp hM).1
    · refine ⟨fun hmem ↦ ?_, fun D hD ↦ ?_⟩
      · have hle := card_le_one_of_complexRank_eq_one hrk hmem
        rw [Finset.card_pair huv] at hle; omega
      · have hDlt : D.card < 2 := by
          have := Finset.card_lt_card hD; rw [Finset.card_pair huv] at this; omega
        rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : D.card < 1 + 1) with h0 | h1
        · rw [Nat.lt_one_iff, Finset.card_eq_zero] at h0; subst h0
          exact ((isMatroidComplex_def _).mp hM).1
        · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp h1
          have hw := hD.subset (Finset.mem_singleton_self w)
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact hu
          · rw [Finset.mem_singleton.mp hw']; exact hv

private lemma finrank_neg_single_of_complexRank_eq_one [Fintype ι] [DecidableEq ι]
    {M : LowerSet (Finset ι)} [DecidablePred (· ∈ M)] (hM : IsMatroidComplex M)
    (hrk : complexRank M = 1) (v : ι) :
    Module.finrank K (gradedFirstCotangent K M (degVec 0 (Finsupp.single v 1))) =
      if ({v} : Finset ι) ∈ M then
        Nat.card {u : ι // u ≠ v ∧ ({u} : Finset ι) ∈ M} - 1
      else 0 := by
  classical
  have hM_empty : (∅ : Finset ι) ∈ M := ((isMatroidComplex_def _).mp hM).1
  have hdisj : Disjoint (0 : ι →₀ ℕ).support (Finsupp.single v 1).support := by simp
  have hb01 : ∀ j, Finsupp.single v (1 : ℕ) j ≤ 1 := fun j ↦ by
    rw [Finsupp.single_apply]; split_ifs <;> omega
  have hsupp_v : (Finsupp.single v (1 : ℕ)).support = {v} := by simp
  rw [(isMatroidComplex_iff_forall_finrank_gradedFirstCotangent K hM_empty).mp hM
    0 (Finsupp.single v 1) hdisj hb01,
    Finsupp.support_zero, hsupp_v, complexLink_empty, Finset.card_singleton]
  have hnot : ¬ ((∅ : Finset ι) ∉ M ∨ Finsupp.single v (1 : ℕ) = 0 ∨
      nDelRed {v} M ≠ ∅) := by
    push Not; exact ⟨hM_empty, by simp, nDelRed_singleton v M⟩
  rw [ite_eq_right hnot, ite_eq_left rfl]
  by_cases hv : ({v} : Finset ι) ∈ M
  · rw [ite_eq_left hv]
    let e : minNonfacesContaining M {v} ≃ {u : ι // u ≠ v ∧ ({u} : Finset ι) ∈ M} :=
      { toFun := fun C ↦
          let hC := (mem_complexMinNonfaces_of_complexRank_eq_one hM hrk).mp C.2.1
          have hvC : v ∈ C.1 := Finset.singleton_subset_iff.mp C.2.2
          have hnot1 : ¬ ∃ w : ι, ({w} : Finset ι) ∉ M ∧ C.1 = {w} := by
            rintro ⟨w, hw, hCw⟩
            rw [hCw, Finset.mem_singleton] at hvC
            exact hw (hvC ▸ hv)
          let h2 := hC.resolve_left hnot1
          have hex : ∃ u : ι, u ≠ v ∧ ({u} : Finset ι) ∈ M ∧ C.1 = {v, u} := by
            obtain ⟨a, b, hab, ha, hb, hCab⟩ := h2
            rw [hCab, Finset.mem_insert, Finset.mem_singleton] at hvC
            rcases hvC with rfl | rfl
            · exact ⟨b, hab.symm, hb, hCab⟩
            · exact ⟨a, hab, ha, hCab.trans (Finset.pair_comm a v)⟩
          ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2.1⟩
        invFun := fun u ↦ ⟨{v, u.1},
          (mem_complexMinNonfaces_of_complexRank_eq_one hM hrk).mpr
            (Or.inr ⟨v, u.1, u.2.1.symm, hv, u.2.2, rfl⟩),
          Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v {u.1})⟩
        left_inv := fun C ↦ by
          apply Subtype.ext
          dsimp only
          have hC := (mem_complexMinNonfaces_of_complexRank_eq_one hM hrk).mp C.2.1
          have hvC : v ∈ C.1 := Finset.singleton_subset_iff.mp C.2.2
          have hnot1 : ¬ ∃ w : ι, ({w} : Finset ι) ∉ M ∧ C.1 = {w} := by
            rintro ⟨w, hw, hCw⟩
            rw [hCw, Finset.mem_singleton] at hvC
            exact hw (hvC ▸ hv)
          have hex : ∃ u : ι, u ≠ v ∧ ({u} : Finset ι) ∈ M ∧ C.1 = {v, u} := by
            obtain ⟨a, b, hab, ha, hb, hCab⟩ := hC.resolve_left hnot1
            rw [hCab, Finset.mem_insert, Finset.mem_singleton] at hvC
            rcases hvC with rfl | rfl
            · exact ⟨b, hab.symm, hb, hCab⟩
            · exact ⟨a, hab, ha, hCab.trans (Finset.pair_comm a v)⟩
          exact (Classical.choose_spec hex).2.2.symm
        right_inv := fun u ↦ by
          apply Subtype.ext
          dsimp only
          have hC := (mem_complexMinNonfaces_of_complexRank_eq_one hM hrk).mp
            ((mem_complexMinNonfaces_of_complexRank_eq_one hM hrk).mpr
              (Or.inr ⟨v, u.1, u.2.1.symm, hv, u.2.2, rfl⟩))
          have hvC : v ∈ ({v, u.1} : Finset ι) := Finset.mem_insert_self v {u.1}
          have hnot1 : ¬ ∃ w : ι, ({w} : Finset ι) ∉ M ∧ ({v, u.1} : Finset ι) = {w} := by
            rintro ⟨w, hw, hCw⟩
            rw [hCw, Finset.mem_singleton] at hvC
            exact hw (hvC ▸ hv)
          have hex : ∃ w : ι, w ≠ v ∧ ({w} : Finset ι) ∈ M ∧ ({v, u.1} : Finset ι) = {v, w} := by
            obtain ⟨a, b, hab, ha, hb, hCab⟩ := hC.resolve_left hnot1
            rw [hCab, Finset.mem_insert, Finset.mem_singleton] at hvC
            rcases hvC with rfl | rfl
            · exact ⟨b, hab.symm, hb, hCab⟩
            · exact ⟨a, hab, ha, hCab.trans (Finset.pair_comm a v)⟩
          have hpair := (Classical.choose_spec hex).2.2
          have hne := (Classical.choose_spec hex).1
          have hmem : Classical.choose hex ∈ ({v, u.1} : Finset ι) := by
            conv_lhs => rw [hpair]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rcases Finset.mem_insert.mp hmem with h1 | h2
          · exact absurd h1 hne
          · exact Finset.mem_singleton.mp h2 }
    rw [Nat.card_congr e]
  · rw [ite_eq_right hv]
    have huniq : minNonfacesContaining M {v} = {{v}} := by
      ext C
      simp only [mem_minNonfacesContaining_iff]
      refine ⟨fun ⟨hCmin, hvC⟩ ↦ ?_, ?_⟩
      · rcases (mem_complexMinNonfaces_of_complexRank_eq_one hM hrk).mp hCmin with
          ⟨w, _, rfl⟩ | ⟨a, b, _, ha, hb, rfl⟩
        · rw [Finset.singleton_subset_iff, Finset.mem_singleton] at hvC; subst hvC; rfl
        · rw [Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton] at hvC
          rcases hvC with rfl | rfl
          · exact absurd ha hv
          · exact absurd hb hv
      · rintro rfl
        exact ⟨(mem_complexMinNonfaces_of_complexRank_eq_one hM hrk).mpr (Or.inl ⟨v, hv, rfl⟩),
          Finset.Subset.rfl⟩
    have hcard1 : Nat.card (minNonfacesContaining M {v}) = 1 := by
      rw [huniq]
      exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨⟨{v}, rfl⟩⟩⟩
    omega

private lemma mem_singleton_of_finrank_neg_pair_ne_zero [Finite ι] [DecidableEq ι]
    {M : LowerSet (Finset ι)} (hM : IsMatroidComplex M) {u v : ι} (huv : u ≠ v)
    (hne : Module.finrank K
      (gradedFirstCotangent K M (degVec 0 (Finsupp.single u 1 + Finsupp.single v 1))) ≠ 0) :
    ({u} : Finset ι) ∈ M ∧ ({v} : Finset ι) ∈ M := by
  have hM_empty : (∅ : Finset ι) ∈ M := ((isMatroidComplex_def _).mp hM).1
  let b : ι →₀ ℕ := Finsupp.single u 1 + Finsupp.single v 1
  have hdisj : Disjoint (0 : ι →₀ ℕ).support b.support := by simp
  have hb01 : ∀ j, b j ≤ 1 := fun j ↦ by
    simp only [b, Finsupp.add_apply]
    by_cases hju : j = u
    · rw [hju, Finsupp.single_eq_same, Finsupp.single_eq_of_ne huv]; decide
    · by_cases hjv : j = v
      · rw [hjv, Finsupp.single_eq_of_ne huv.symm, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne hju, Finsupp.single_eq_of_ne hjv]; decide
  rw [(isMatroidComplex_iff_forall_finrank_gradedFirstCotangent K hM_empty).mp hM
    0 b hdisj hb01, Finsupp.support_zero, complexLink_empty] at hne
  have hsupp_b : b.support = {u, v} := by
    ext j
    simp only [b, Finsupp.mem_support_iff, Finsupp.add_apply,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases hju : j = u
    · rw [hju, Finsupp.single_eq_same, Finsupp.single_eq_of_ne huv]
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ by decide⟩
    · by_cases hjv : j = v
      · rw [hjv, Finsupp.single_eq_of_ne huv.symm, Finsupp.single_eq_same]
        exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ by decide⟩
      · rw [Finsupp.single_eq_of_ne hju, Finsupp.single_eq_of_ne hjv]
        exact ⟨fun h ↦ absurd rfl h, fun h ↦ by rcases h with h1 | h2 <;> contradiction⟩
  rw [hsupp_b] at hne
  by_cases hcond : (∅ : Finset ι) ∉ M ∨ b = 0 ∨ nDelRed {u, v} M ≠ ∅
  · rw [ite_eq_left hcond] at hne; exact absurd rfl hne
  · rw [ite_eq_right hcond,
      ite_eq_right (by rw [Finset.card_pair huv]; omega)] at hne
    have hnonempty : Nonempty (minNonfacesContaining M {u, v}) :=
      (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hne)).1
    obtain ⟨C, hCmin, hsub⟩ := hnonempty
    have hu_ssub : ({u} : Finset ι) ⊂ C :=
      ssubset_of_subset_of_ne (Finset.singleton_subset_iff.mpr
        (hsub (Finset.mem_insert_self u {v}))) fun heq ↦
          huv.symm (Finset.mem_singleton.mp ((Finset.ext_iff.mp heq v).mpr
            (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))))
    have hv_ssub : ({v} : Finset ι) ⊂ C :=
      ssubset_of_subset_of_ne (Finset.singleton_subset_iff.mpr
        (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))) fun heq ↦
          huv (Finset.mem_singleton.mp ((Finset.ext_iff.mp heq u).mpr
            (hsub (Finset.mem_insert_self u {v}))))
    exact ⟨(mem_complexMinNonfaces_iff.mp hCmin).2 hu_ssub,
      (mem_complexMinNonfaces_iff.mp hCmin).2 hv_ssub⟩

private lemma finrank_neg_pair_eq_one_of_two_nonloops [Fintype ι] [DecidableEq ι]
    {M : LowerSet (Finset ι)} (hM : IsMatroidComplex M) (hrk : complexRank M = 1)
    {u v : ι} (huv : u ≠ v) (hu : ({u} : Finset ι) ∈ M) (hv : ({v} : Finset ι) ∈ M)
    (honly : ∀ w : ι, ({w} : Finset ι) ∈ M → w = u ∨ w = v) :
    Module.finrank K
      (gradedFirstCotangent K M (degVec 0 (Finsupp.single u 1 + Finsupp.single v 1))) = 1 := by
  have hM_empty : (∅ : Finset ι) ∈ M := ((isMatroidComplex_def _).mp hM).1
  let b : ι →₀ ℕ := Finsupp.single u 1 + Finsupp.single v 1
  have hdisj : Disjoint (0 : ι →₀ ℕ).support b.support := by simp
  have hb01 : ∀ j, b j ≤ 1 := fun j ↦ by
    simp only [b, Finsupp.add_apply]
    by_cases hju : j = u
    · rw [hju, Finsupp.single_eq_same, Finsupp.single_eq_of_ne huv]; decide
    · by_cases hjv : j = v
      · rw [hjv, Finsupp.single_eq_of_ne huv.symm, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne hju, Finsupp.single_eq_of_ne hjv]; decide
  have hsupp_b : b.support = {u, v} := by
    ext j
    simp only [b, Finsupp.mem_support_iff, Finsupp.add_apply,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases hju : j = u
    · rw [hju, Finsupp.single_eq_same, Finsupp.single_eq_of_ne huv]
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ by decide⟩
    · by_cases hjv : j = v
      · rw [hjv, Finsupp.single_eq_of_ne huv.symm, Finsupp.single_eq_same]
        exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ by decide⟩
      · rw [Finsupp.single_eq_of_ne hju, Finsupp.single_eq_of_ne hjv]
        exact ⟨fun h ↦ absurd rfl h, fun h ↦ by rcases h with h1 | h2 <;> contradiction⟩
  rw [(isMatroidComplex_iff_forall_finrank_gradedFirstCotangent K hM_empty).mp hM
    0 b hdisj hb01, Finsupp.support_zero, complexLink_empty, hsupp_b]
  have hred0 : nDelRed {u, v} M = ∅ := by
    rw [nDelRed_eq_empty_iff]
    intro C hCmin
    rcases (mem_complexMinNonfaces_of_complexRank_eq_one hM hrk).mp hCmin with
      ⟨w, hw, rfl⟩ | ⟨a, c, hac, ha, hc, rfl⟩
    · right
      rw [Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact hw hu
      · exact hw hv
    · left
      rcases honly a ha with ha_eq | ha_eq <;> rcases honly c hc with hc_eq | hc_eq
      · exact absurd (ha_eq.trans hc_eq.symm) hac
      · rw [ha_eq, hc_eq]
      · rw [ha_eq, hc_eq, Finset.pair_comm]
      · exact absurd (ha_eq.trans hc_eq.symm) hac
  have hnot : ¬ ((∅ : Finset ι) ∉ M ∨ b = 0 ∨ nDelRed {u, v} M ≠ ∅) := by
    push Not; refine ⟨hM_empty, fun hb0 ↦ ?_, hred0⟩
    have : ({u, v} : Finset ι) = ∅ := by rw [← hsupp_b, hb0, Finsupp.support_zero]
    simp at this
  rw [ite_eq_right hnot, ite_eq_right (by rw [Finset.card_pair huv]; omega),
    Nat.card_eq_one_iff_unique]
  have huv_mem : ({u, v} : Finset ι) ∈ minNonfacesContaining M {u, v} :=
    ⟨(mem_complexMinNonfaces_of_complexRank_eq_one hM hrk).mpr
      (Or.inr ⟨u, v, huv, hu, hv, rfl⟩), Finset.Subset.rfl⟩
  refine ⟨⟨fun C₁ C₂ ↦ Subtype.ext ?_⟩, ⟨⟨{u, v}, huv_mem⟩⟩⟩
  have hC_eq : ∀ C : minNonfacesContaining M {u, v}, C.1 = {u, v} := by
    intro C
    rcases (mem_complexMinNonfaces_of_complexRank_eq_one hM hrk).mp C.2.1 with
      ⟨w, hw, hCw⟩ | ⟨a, c, hac, ha, hc, hCa⟩
    · exfalso
      have huC : u ∈ C.1 := C.2.2 (Finset.mem_insert_self u {v})
      rw [hCw, Finset.mem_singleton] at huC
      exact hw (huC ▸ hu)
    · rcases honly a ha with ha_eq | ha_eq <;> rcases honly c hc with hc_eq | hc_eq
      · exact absurd (ha_eq.trans hc_eq.symm) hac
      · rw [hCa, ha_eq, hc_eq]
      · rw [hCa, ha_eq, hc_eq, Finset.pair_comm]
      · exact absurd (ha_eq.trans hc_eq.symm) hac
  exact (hC_eq C₁).trans (hC_eq C₂).symm

private lemma exists_two_of_natCard_eq_two {α : Type*} [Finite α] (h : Nat.card α = 2) :
    ∃ a b : α, a ≠ b ∧ ∀ x : α, x = a ∨ x = b := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨a⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card α)).1
  have hsplit : Nat.card α = Nat.card {x : α // x ≠ a} + 1 := by
    let e : α ≃ Option {x : α // x ≠ a} :=
      { toFun := fun x ↦ if hx : x = a then none else some ⟨x, hx⟩
        invFun := fun o ↦ match o with | none => a | some y => y.1
        left_inv := fun x ↦ by by_cases hx : x = a <;> simp [hx]
        right_inv := fun o ↦ by cases o with | none => simp | some y => simp [y.2] }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]
  have h1 : Nat.card {x : α // x ≠ a} = 1 := by omega
  obtain ⟨⟨b, hba⟩⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card {x : α // x ≠ a})).1
  have hsub : Subsingleton {x : α // x ≠ a} := by
    rw [Nat.card_eq_fintype_card] at h1
    exact Fintype.card_le_one_iff_subsingleton.mp (by omega)
  refine ⟨a, b, hba.symm, fun x ↦ ?_⟩
  by_cases hxa : x = a
  · exact Or.inl hxa
  · exact Or.inr (congrArg Subtype.val (hsub.elim ⟨x, hxa⟩ ⟨b, hba⟩))

/-- **Lemma 5.4 (, with non-rigidity `T^1(M) ≠ 0`)**:
Two non-discrete rank-1 matroid complexes `M₁, M₂` on `ι` whose multigraded first cotangent
cohomology modules have the same `K`-dimensions in all degrees are equal (`M₁ = M₂`). -/
theorem IsMatroidComplex.eq_of_complexRank_eq_one_of_finrank_gradedFirstCotangent_eq
    [Fintype ι] [DecidableEq ι] {M₁ M₂ : LowerSet (Finset ι)}
    (hM₁ : IsMatroidComplex M₁) (hM₂ : IsMatroidComplex M₂)
    (hrk₁ : complexRank M₁ = 1) (hrk₂ : complexRank M₂ = 1)
    (hnotrig₁ : ¬ IsAlgebraicallyRigid K M₁)
    (hdim : ∀ c : ι → ℤ,
      Module.finrank K (gradedFirstCotangent K M₁ c) =
        Module.finrank K (gradedFirstCotangent K M₂ c)) :
    M₁ = M₂ := by
  classical
  have hsing_iff : ∀ v : ι, ({v} : Finset ι) ∈ M₁ ↔ ({v} : Finset ι) ∈ M₂ := by
    have hge2 : ∀ {M : LowerSet (Finset ι)}, IsMatroidComplex M → complexRank M = 1 →
        ¬ IsAlgebraicallyRigid K M →
        2 ≤ Nat.card {w : ι // ({w} : Finset ι) ∈ M} := by
      intro M hM hrk hnotrig
      classical
      by_contra hlt
      apply hnotrig
      have h13 := (hM.isAlgebraicallyRigid_tfae K).out 1 3
      rw [h13]
      intro v
      by_cases hv : ({v} : Finset ι) ∈ M
      · right
        rw [isComplexColoop_iff_forall_insert_mem]
        intro F hF
        have hFle := card_le_one_of_complexRank_eq_one hrk hF
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hFle with h0 | h1
        · rw [Finset.card_eq_zero] at h0; subst h0; simpa using hv
        · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp h1
          have hle1 : Nat.card {z : ι // ({z} : Finset ι) ∈ M} ≤ 1 := by omega
          rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton] at hle1
          have hvw : v = w := congrArg Subtype.val
            ((hle1.elim ⟨v, hv⟩ ⟨w, hF⟩ : (⟨v, hv⟩ : {z : ι // ({z} : Finset ι) ∈ M}) = ⟨w, hF⟩))
          subst hvw; simpa using hv
      · left; rw [isComplexLoop_def]; exact hv
    have hge2_1 := hge2 hM₁ hrk₁ hnotrig₁
    have hnotrig₂ : ¬ IsAlgebraicallyRigid K M₂ := by
      intro hrig₂
      apply hnotrig₁
      rw [isAlgebraicallyRigid_iff_forall_graded] at hrig₂ ⊢
      intro c
      rw [subsingleton_gradedFirstCotangent_iff_finrank_eq_zero, hdim c,
        ← subsingleton_gradedFirstCotangent_iff_finrank_eq_zero]
      exact hrig₂ c
    have hge2_2 := hge2 hM₂ hrk₂ hnotrig₂
    by_cases hgt2 : 3 ≤ Nat.card {w : ι // ({w} : Finset ι) ∈ M₁}
    · intro v
      have hchar : ∀ {M : LowerSet (Finset ι)}, IsMatroidComplex M → complexRank M = 1 →
          3 ≤ Nat.card {w : ι // ({w} : Finset ι) ∈ M} →
          (({v} : Finset ι) ∈ M ↔
            Module.finrank K (gradedFirstCotangent K M (degVec 0 (Finsupp.single v 1))) ≠ 0) := by
        intro M hM hrk h3
        rw [finrank_neg_single_of_complexRank_eq_one K hM hrk v]
        by_cases hv : ({v} : Finset ι) ∈ M
        · rw [ite_eq_left hv]
          have hcard_split :
              Nat.card {w : ι // ({w} : Finset ι) ∈ M} =
                Nat.card {u : ι // u ≠ v ∧ ({u} : Finset ι) ∈ M} + 1 := by
            let e : {w : ι // ({w} : Finset ι) ∈ M} ≃
                Option {u : ι // u ≠ v ∧ ({u} : Finset ι) ∈ M} :=
              { toFun := fun w ↦ if h : w.1 = v then none else some ⟨w.1, h, w.2⟩
                invFun := fun o ↦ match o with
                  | none => ⟨v, hv⟩
                  | some u => ⟨u.1, u.2.2⟩
                left_inv := fun w ↦ by
                  dsimp only
                  split_ifs with h
                  · exact Subtype.ext h.symm
                  · rfl
                right_inv := fun o ↦ by
                  cases o with
                  | none => simp
                  | some u => simp [u.2.1] }
            rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option,
              Nat.card_eq_fintype_card]
          refine ⟨fun _ ↦ by omega, fun _ ↦ hv⟩
        · rw [ite_eq_right hv]; exact ⟨fun h ↦ absurd h hv, fun h ↦ absurd rfl h⟩
      have h3_2 : 3 ≤ Nat.card {w : ι // ({w} : Finset ι) ∈ M₂} := by
        by_contra hlt3
        have heq2 : Nat.card {w : ι // ({w} : Finset ι) ∈ M₂} = 2 := by omega
        obtain ⟨a, b, hab, hset⟩ := exists_two_of_natCard_eq_two heq2
        have hfin2 := finrank_neg_pair_eq_one_of_two_nonloops K hM₂ hrk₂
          (fun h ↦ hab (Subtype.ext h)) a.2 b.2 fun w hw ↦ by
            rcases hset ⟨w, hw⟩ with h1 | h2
            · exact Or.inl (congrArg Subtype.val h1)
            · exact Or.inr (congrArg Subtype.val h2)
        rw [← hdim] at hfin2
        have ⟨ha1, hb1⟩ := mem_singleton_of_finrank_neg_pair_ne_zero K hM₁
          (fun h ↦ hab (Subtype.ext h)) (by omega)
        have hcard_a : Nat.card {u : ι // u ≠ a.1 ∧ ({u} : Finset ι) ∈ M₁} ≥ 2 := by
          have hcard_split :
              Nat.card {w : ι // ({w} : Finset ι) ∈ M₁} =
                Nat.card {u : ι // u ≠ a.1 ∧ ({u} : Finset ι) ∈ M₁} + 1 := by
            let e : {w : ι // ({w} : Finset ι) ∈ M₁} ≃
                Option {u : ι // u ≠ a.1 ∧ ({u} : Finset ι) ∈ M₁} :=
              { toFun := fun w ↦ if h : w.1 = a.1 then none else some ⟨w.1, h, w.2⟩
                invFun := fun o ↦ match o with
                  | none => ⟨a.1, ha1⟩
                  | some u => ⟨u.1, u.2.2⟩
                left_inv := fun w ↦ by
                  dsimp only
                  split_ifs with h
                  · exact Subtype.ext h.symm
                  · rfl
                right_inv := fun o ↦ by
                  cases o with
                  | none => simp
                  | some u => simp [u.2.1] }
            rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option,
              Nat.card_eq_fintype_card]
          omega
        have hfin_a1 := finrank_neg_single_of_complexRank_eq_one K hM₁ hrk₁ a.1
        have hfin_a2 := finrank_neg_single_of_complexRank_eq_one K hM₂ hrk₂ a.1
        rw [ite_eq_left ha1] at hfin_a1
        rw [ite_eq_left a.2] at hfin_a2
        have hcard_a2 : Nat.card {u : ι // u ≠ a.1 ∧ ({u} : Finset ι) ∈ M₂} ≤ 1 := by
          have hcard_split :
              Nat.card {w : ι // ({w} : Finset ι) ∈ M₂} =
                Nat.card {u : ι // u ≠ a.1 ∧ ({u} : Finset ι) ∈ M₂} + 1 := by
            let e : {w : ι // ({w} : Finset ι) ∈ M₂} ≃
                Option {u : ι // u ≠ a.1 ∧ ({u} : Finset ι) ∈ M₂} :=
              { toFun := fun w ↦ if h : w.1 = a.1 then none else some ⟨w.1, h, w.2⟩
                invFun := fun o ↦ match o with
                  | none => ⟨a.1, a.2⟩
                  | some u => ⟨u.1, u.2.2⟩
                left_inv := fun w ↦ by
                  dsimp only
                  split_ifs with h
                  · exact Subtype.ext h.symm
                  · rfl
                right_inv := fun o ↦ by
                  cases o with
                  | none => simp
                  | some u => simp [u.2.1] }
            rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option,
              Nat.card_eq_fintype_card]
          omega
        have := hdim (degVec 0 (Finsupp.single a.1 1))
        omega
      rw [hchar hM₁ hrk₁ hgt2, hchar hM₂ hrk₂ h3_2, hdim]
    · have heq2_1 : Nat.card {w : ι // ({w} : Finset ι) ∈ M₁} = 2 := by omega
      obtain ⟨a, b, hab, hset⟩ := exists_two_of_natCard_eq_two heq2_1
      have hab_ne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
      have hfin1 := finrank_neg_pair_eq_one_of_two_nonloops K hM₁ hrk₁ hab_ne a.2 b.2 fun w hw ↦ by
        rcases hset ⟨w, hw⟩ with h1 | h2
        · exact Or.inl (congrArg Subtype.val h1)
        · exact Or.inr (congrArg Subtype.val h2)
      rw [hdim] at hfin1
      have ⟨ha2, hb2⟩ := mem_singleton_of_finrank_neg_pair_ne_zero K hM₂ hab_ne (by omega)
      intro v
      refine ⟨fun hv1 ↦ ?_, fun hv2 ↦ ?_⟩
      · rcases hset ⟨v, hv1⟩ with h1 | h2
        · have h1v : v = a.1 := congrArg Subtype.val h1
          rw [h1v]; exact ha2
        · have h2v : v = b.1 := congrArg Subtype.val h2
          rw [h2v]; exact hb2
      · by_contra hv1
        have hva : v ≠ a.1 := fun h ↦ hv1 (h ▸ a.2)
        have hcard_a2 : 2 ≤ Nat.card {u : ι // u ≠ a.1 ∧ ({u} : Finset ι) ∈ M₂} := by
          have hinj : Function.Injective (fun b0 : Bool ↦
              if b0 then (⟨b.1, hab_ne.symm, hb2⟩ : {u : ι // u ≠ a.1 ∧ ({u} : Finset ι) ∈ M₂})
              else ⟨v, hva, hv2⟩) := by
            intro x y hxy
            cases x <;> cases y
            · rfl
            · simp only [Bool.false_eq_true, ↓reduceIte, Subtype.mk.injEq] at hxy
              exact absurd hxy.symm (fun h ↦ hv1 (h ▸ b.2))
            · simp only [Bool.false_eq_true, ↓reduceIte, Subtype.mk.injEq] at hxy
              exact absurd hxy (fun h ↦ hv1 (h ▸ b.2))
            · rfl
          calc 2 = Fintype.card Bool := by simp
            _ ≤ Fintype.card {u : ι // u ≠ a.1 ∧ ({u} : Finset ι) ∈ M₂} :=
              Fintype.card_le_of_injective _ hinj
            _ = Nat.card {u : ι // u ≠ a.1 ∧ ({u} : Finset ι) ∈ M₂} :=
              (Nat.card_eq_fintype_card (α := {u : ι // u ≠ a.1 ∧ ({u} : Finset ι) ∈ M₂})).symm
        have hfin_a1 := finrank_neg_single_of_complexRank_eq_one K hM₁ hrk₁ a.1
        have hfin_a2 := finrank_neg_single_of_complexRank_eq_one K hM₂ hrk₂ a.1
        rw [ite_eq_left a.2] at hfin_a1
        rw [ite_eq_left ha2] at hfin_a2
        have hcard_a1 : Nat.card {u : ι // u ≠ a.1 ∧ ({u} : Finset ι) ∈ M₁} ≤ 1 := by
          have hcard_split :
              Nat.card {w : ι // ({w} : Finset ι) ∈ M₁} =
                Nat.card {u : ι // u ≠ a.1 ∧ ({u} : Finset ι) ∈ M₁} + 1 := by
            let e : {w : ι // ({w} : Finset ι) ∈ M₁} ≃
                Option {u : ι // u ≠ a.1 ∧ ({u} : Finset ι) ∈ M₁} :=
              { toFun := fun w ↦ if h : w.1 = a.1 then none else some ⟨w.1, h, w.2⟩
                invFun := fun o ↦ match o with
                  | none => ⟨a.1, a.2⟩
                  | some u => ⟨u.1, u.2.2⟩
                left_inv := fun w ↦ by
                  dsimp only
                  split_ifs with h
                  · exact Subtype.ext h.symm
                  · rfl
                right_inv := fun o ↦ by
                  cases o with
                  | none => simp
                  | some u => simp [u.2.1] }
            rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option,
              Nat.card_eq_fintype_card]
          omega
        have := hdim (degVec 0 (Finsupp.single a.1 1))
        omega
  ext F
  refine ⟨fun hF ↦ ?_, fun hF ↦ ?_⟩
  · have hFle := card_le_one_of_complexRank_eq_one hrk₁ hF
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hFle with h0 | h1
    · rw [Finset.card_eq_zero] at h0; subst h0; exact ((isMatroidComplex_def _).mp hM₂).1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1; exact (hsing_iff v).mp hF
  · have hFle := card_le_one_of_complexRank_eq_one hrk₂ hF
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hFle with h0 | h1
    · rw [Finset.card_eq_zero] at h0; subst h0; exact ((isMatroidComplex_def _).mp hM₁).1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1; exact (hsing_iff v).mpr hF

private lemma finrank_gradedFirstCotangent_complexLink_uncond [Finite ι] [DecidableEq ι]
    (Δ : LowerSet (Finset ι)) (F : Finset ι) {c₀ : ι → ℤ}
    (hc₀_disj : ∀ v ∈ F, c₀ v = 0) :
    Module.finrank K (gradedFirstCotangent K (complexLink Δ F) c₀) =
      Module.finrank K
        (gradedFirstCotangent K Δ (fun i ↦ c₀ i + (indicatorFinsupp F i : ℤ))) := by
  by_cases hF : F ∈ Δ
  · exact finrank_gradedFirstCotangent_complexLink K hF hc₀_disj
  · have hlink_bot : complexLink Δ F = ⊥ := by
      ext G
      simp only [SetLike.mem_coe, mem_complexLink_iff, LowerSet.notMem_bot, iff_false, not_and]
      intro _ hGF
      exact hF (Δ.lower Finset.subset_union_right hGF)
    have hrig_bot : Subsingleton (gradedFirstCotangent K (complexLink Δ F) c₀) :=
      (isAlgebraicallyRigid_iff_forall_graded K (complexLink Δ F)).mp
        (hlink_bot ▸ isAlgebraicallyRigid_bot K) c₀
    classical
    let c : ι → ℤ := fun i ↦ c₀ i + (indicatorFinsupp F i : ℤ)
    let a := posPart c
    let b := negPart c
    have hdisj : Disjoint a.support b.support := disjoint_support_posPart_negPart c
    have hdeg : degVec a b = c := degVec_posPart_negPart c
    have hF_sub : F ⊆ a.support := by
      intro v hvF
      rw [Finsupp.mem_support_iff, posPart_apply]
      have hcv : c v = 1 := by simp [c, hc₀_disj v hvF, indicatorFinsupp_apply, hvF]
      omega
    have ha_not : a.support ∉ Δ := fun ha ↦ hF (Δ.lower hF_sub ha)
    have hsub_rhs : Subsingleton (gradedFirstCotangent K Δ c) := by
      rw [← hdeg]
      exact subsingleton_gradedFirstCotangent_of_not_support_cond K Δ hdisj
        (fun h ↦ ha_not h.2.2.1)
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]

private lemma finrank_gradedFirstCotangent_complexLink_eq_of_finrank_eq
    [Finite ι] [DecidableEq ι] {Δ₁ Δ₂ : LowerSet (Finset ι)}
    (hdim : ∀ c : ι → ℤ,
      Module.finrank K (gradedFirstCotangent K Δ₁ c) =
        Module.finrank K (gradedFirstCotangent K Δ₂ c))
    (F : Finset ι) (c₀ : ι → ℤ) :
    Module.finrank K (gradedFirstCotangent K (complexLink Δ₁ F) c₀) =
      Module.finrank K (gradedFirstCotangent K (complexLink Δ₂ F) c₀) := by
  by_cases hc₀_disj : ∀ v ∈ F, c₀ v = 0
  · rw [finrank_gradedFirstCotangent_complexLink_uncond K Δ₁ F hc₀_disj,
      finrank_gradedFirstCotangent_complexLink_uncond K Δ₂ F hc₀_disj, hdim]
  · push Not at hc₀_disj
    obtain ⟨v, hvF, hcv⟩ := hc₀_disj
    classical
    have hvanish : ∀ Δ : LowerSet (Finset ι),
        Subsingleton (gradedFirstCotangent K (complexLink Δ F) c₀) := by
      intro Δ
      let a := posPart c₀
      let b := negPart c₀
      have hdisj : Disjoint a.support b.support := disjoint_support_posPart_negPart c₀
      have hdeg : degVec a b = c₀ := degVec_posPart_negPart c₀
      rw [← hdeg]
      refine subsingleton_gradedFirstCotangent_of_not_support_cond K (complexLink Δ F) hdisj ?_
      rintro ⟨_, _, ha_link, hb_link⟩
      by_cases hpos : 0 < c₀ v
      · have hva : v ∈ a.support := by rw [Finsupp.mem_support_iff, posPart_apply]; omega
        rw [mem_complexLink_iff] at ha_link
        exact Finset.disjoint_left.mp ha_link.1 hva hvF
      · have hneg : c₀ v < 0 := lt_of_le_of_ne (not_lt.mp hpos) hcv
        have hvb : v ∈ b.support := by rw [Finsupp.mem_support_iff, negPart_apply]; omega
        have hvbl := hb_link v hvb
        rw [mem_complexLink_iff, mem_complexLink_iff] at hvbl
        exact Finset.disjoint_left.mp hvbl.2.1
          (Finset.mem_union_left _ (Finset.mem_singleton_self v)) hvF
    have h1 := hvanish Δ₁
    have h2 := hvanish Δ₂
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]

private def complexSubtypeRestrict {α : Type*} (Δ : LowerSet (Finset α)) (W : Finset α) :
    LowerSet (Finset W) where
  carrier := {F : Finset W | F.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ Δ}
  lower' _ _ h hF := Δ.lower (Finset.map_subset_map.mpr h) hF

private lemma mem_complexSubtypeRestrict_iff {α : Type*} {Δ : LowerSet (Finset α)}
    {W : Finset α} {F : Finset W} :
    F ∈ complexSubtypeRestrict Δ W ↔ F.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ Δ := Iff.rfl

private lemma IsMatroidComplex.subtypeRestrict {α : Type*} [DecidableEq α]
    {M : LowerSet (Finset α)} (hM : IsMatroidComplex M) (W : Finset α) :
    IsMatroidComplex (complexSubtypeRestrict M W) := by
  have hM_def := (isMatroidComplex_def _).mp hM
  rw [isMatroidComplex_def]
  refine ⟨by simpa [mem_complexSubtypeRestrict_iff] using hM_def.1, ?_⟩
  intro I₁ I₂ hI₁ hI₂ hcard
  rw [mem_complexSubtypeRestrict_iff] at hI₁ hI₂
  have hcard' : (I₂.map ⟨Subtype.val, Subtype.val_injective⟩).card <
      (I₁.map ⟨Subtype.val, Subtype.val_injective⟩).card := by
    simpa using hcard
  obtain ⟨z, hz_sdiff, hins⟩ := hM_def.2 hI₁ hI₂ hcard'
  obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.mp hz_sdiff
  obtain ⟨x, hx1, rfl⟩ := Finset.mem_map.mp hz1
  refine ⟨x, Finset.mem_sdiff.mpr ⟨hx1, fun hx2 ↦ hz2 (Finset.mem_map.mpr ⟨x, hx2, rfl⟩)⟩, ?_⟩
  rw [mem_complexSubtypeRestrict_iff, Finset.map_insert]
  exact hins

private theorem eq_of_loopColoopFree_not_isAlgebraicallyRigid_of_finrank_eq
    [Finite ι] [DecidableEq ι] {M₁ M₂ : LowerSet (Finset ι)}
    (hM₁ : IsMatroidComplex M₁) (hM₂ : IsMatroidComplex M₂)
    (hnofree₁ : ∀ v : ι, ¬ IsComplexLoop M₁ v ∧ ¬ IsComplexColoop M₁ v)
    (hnofree₂ : ∀ v : ι, ¬ IsComplexLoop M₂ v ∧ ¬ IsComplexColoop M₂ v)
    (hnotrig₁ : ¬ IsAlgebraicallyRigid K M₁)
    (hdim : ∀ c : ι → ℤ,
      Module.finrank K (gradedFirstCotangent K M₁ c) =
        Module.finrank K (gradedFirstCotangent K M₂ c)) :
    M₁ = M₂ := by
  have : Fintype ι := Fintype.ofFinite ι
  have hnotrig₂ : ¬ IsAlgebraicallyRigid K M₂ := by
    intro hrig₂
    apply hnotrig₁
    rw [isAlgebraicallyRigid_iff_forall_graded] at hrig₂ ⊢
    intro c
    rw [subsingleton_gradedFirstCotangent_iff_finrank_eq_zero, hdim c,
      ← subsingleton_gradedFirstCotangent_iff_finrank_eq_zero]
    exact hrig₂ c
  have hlink_rig_iff : ∀ F : Finset ι,
      IsAlgebraicallyRigid K (complexLink M₁ F) ↔ IsAlgebraicallyRigid K (complexLink M₂ F) := by
    intro F
    rw [isAlgebraicallyRigid_iff_forall_graded, isAlgebraicallyRigid_iff_forall_graded]
    simp_rw [subsingleton_gradedFirstCotangent_iff_finrank_eq_zero,
      finrank_gradedFirstCotangent_complexLink_eq_of_finrank_eq K hdim F]
  have hrk_eq : complexRank M₁ = complexRank M₂ := by
    rw [hM₁.complexRank_eq_one_add_sSup K hnotrig₁, hM₂.complexRank_eq_one_add_sSup K hnotrig₂]
    simp_rw [hlink_rig_iff]
  have hrk1_pos : 1 ≤ complexRank M₁ := by
    by_contra h0
    have hrk0 : complexRank M₁ = 0 := by omega
    have hM₁_eq : M₁ = uniformComplex ι 0 := by
      ext F
      simp only [SetLike.mem_coe, mem_uniformComplex_iff, Nat.le_zero, Finset.card_eq_zero]
      refine ⟨fun hF ↦ ?_, fun hF ↦ hF ▸ ((isMatroidComplex_def _).mp hM₁).1⟩
      have hle := le_complexRank_of_mem hF
      rw [hrk0] at hle
      exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    exact hnotrig₁ (hM₁_eq ▸ isAlgebraicallyRigid_uniformComplex_zero K)
  rcases Nat.eq_or_lt_of_le hrk1_pos with hrk1 | hrk_gt1
  · exact hM₁.eq_of_complexRank_eq_one_of_finrank_gradedFirstCotangent_eq K hM₂
      hrk1.symm (hrk_eq.symm.trans hrk1.symm) hnotrig₁ hdim
  · have hnonbasis_iff : ∀ F : Finset ι,
        (F ∈ M₁ ∧ F ∉ complexFacets M₁) ↔ (F ∈ M₂ ∧ F ∉ complexFacets M₂) := by
      intro F
      refine ⟨fun ⟨hF₁, hnotfac₁⟩ ↦ ?_, fun ⟨hF₂, hnotfac₂⟩ ↦ ?_⟩
      · have hnotrigF₁ : ¬ IsAlgebraicallyRigid K (complexLink M₁ F) := by
          rwa [hM₁.isAlgebraicallyRigid_complexLink_iff_mem_complexFacets K
            (fun v ↦ (hnofree₁ v).2) hF₁]
        have hnotrigF₂ : ¬ IsAlgebraicallyRigid K (complexLink M₂ F) :=
          fun h ↦ hnotrigF₁ ((hlink_rig_iff F).mpr h)
        have hF₂ := (card_lt_complexRank_of_not_isAlgebraicallyRigid K hnotrigF₂).1
        refine ⟨hF₂, ?_⟩
        rwa [← hM₂.isAlgebraicallyRigid_complexLink_iff_mem_complexFacets K
          (fun v ↦ (hnofree₂ v).2) hF₂]
      · have hnotrigF₂ : ¬ IsAlgebraicallyRigid K (complexLink M₂ F) := by
          rwa [hM₂.isAlgebraicallyRigid_complexLink_iff_mem_complexFacets K
            (fun v ↦ (hnofree₂ v).2) hF₂]
        have hnotrigF₁ : ¬ IsAlgebraicallyRigid K (complexLink M₁ F) :=
          fun h ↦ hnotrigF₂ ((hlink_rig_iff F).mp h)
        have hF₁ := (card_lt_complexRank_of_not_isAlgebraicallyRigid K hnotrigF₁).1
        refine ⟨hF₁, ?_⟩
        rwa [← hM₁.isAlgebraicallyRigid_complexLink_iff_mem_complexFacets K
          (fun v ↦ (hnofree₁ v).2) hF₁]
    have hlink_rk1 : ∀ {M : LowerSet (Finset ι)}, IsMatroidComplex M →
        ∀ {F : Finset ι}, F ∈ M → F.card + 1 = complexRank M →
        complexRank (complexLink M F) = 1 := by
      intro M hM F hF hFcard
      have hM_def := (isMatroidComplex_def _).mp hM
      have hlink_def := (isMatroidComplex_def _).mp (hM.link hF)
      have hle1 : complexRank (complexLink M F) ≤ 1 := by
        obtain ⟨G, hGlink, hGcard⟩ := exists_mem_card_eq_complexRank hlink_def.1
        rw [mem_complexLink_iff] at hGlink
        have hle := le_complexRank_of_mem hGlink.2
        rw [Finset.card_union_of_disjoint hGlink.1] at hle
        omega
      have hge1 : 1 ≤ complexRank (complexLink M F) := by
        obtain ⟨B, hBM, hBcard⟩ := exists_mem_card_eq_complexRank hM_def.1
        obtain ⟨v, hv_sdiff, hins⟩ := hM_def.2 hBM hF (by omega : F.card < B.card)
        obtain ⟨_, hvF⟩ := Finset.mem_sdiff.mp hv_sdiff
        have hv_link : ({v} : Finset ι) ∈ complexLink M F := by
          rw [mem_complexLink_iff, Finset.singleton_union]
          exact ⟨Finset.disjoint_singleton_left.mpr hvF, hins⟩
        have hle := le_complexRank_of_mem hv_link
        rw [Finset.card_singleton] at hle
        exact hle
      omega
    have hsub_of_eq : ∀ {A B : LowerSet (Finset ι)}, IsMatroidComplex A → IsMatroidComplex B →
        (∀ v : ι, ¬ IsComplexColoop A v) →
        1 ≤ complexRank A →
        complexRank A = complexRank B →
        (∀ F : Finset ι, (F ∈ A ∧ F ∉ complexFacets A) ↔ (F ∈ B ∧ F ∉ complexFacets B)) →
        (∀ F : Finset ι, IsAlgebraicallyRigid K (complexLink A F) ↔
          IsAlgebraicallyRigid K (complexLink B F)) →
        (∀ (F : Finset ι) (c₀ : ι → ℤ),
          Module.finrank K (gradedFirstCotangent K (complexLink A F) c₀) =
            Module.finrank K (gradedFirstCotangent K (complexLink B F) c₀)) →
        A ≤ B := by
      intro A B hA hB hnocolA hrkA_pos hrkAB hnb hrig_link hdim_link G hGA
      by_cases hGfac : G ∈ complexFacets A
      · have hGcard : G.card = complexRank A := by
          obtain ⟨B₀, hB₀A, hB₀card⟩ :=
            exists_mem_card_eq_complexRank ((isMatroidComplex_def _).mp hA).1
          have hB₀fac : B₀ ∈ complexFacets A :=
            mem_complexFacets_iff.mpr ⟨hB₀A, fun H hHA hB₀H ↦
              Finset.eq_of_subset_of_card_le hB₀H
                ((le_complexRank_of_mem hHA).trans_eq hB₀card.symm)⟩
          exact (hA.card_eq_of_mem_complexFacets hGfac hB₀fac).trans hB₀card
        obtain ⟨x, hxG⟩ := Finset.card_pos.mp (by omega : 0 < G.card)
        let F := G.erase x
        have hFA : F ∈ A := A.lower (Finset.erase_subset x G) hGA
        have hF_not_fac : F ∉ complexFacets A := by
          intro hFfac
          have hFG : F = G := (mem_complexFacets_iff.mp hFfac).2 hGA (Finset.erase_subset x G)
          rw [← hFG] at hxG
          exact Finset.notMem_erase x G hxG
        have hFB : F ∈ B := ((hnb F).mp ⟨hFA, hF_not_fac⟩).1
        have hFcardA : F.card + 1 = complexRank A := by
          rw [Finset.card_erase_of_mem hxG]; omega
        have hnotrigFA : ¬ IsAlgebraicallyRigid K (complexLink A F) := by
          rwa [hA.isAlgebraicallyRigid_complexLink_iff_mem_complexFacets K hnocolA hFA]
        have hlink_eq : complexLink A F = complexLink B F :=
          (hA.link hFA).eq_of_complexRank_eq_one_of_finrank_gradedFirstCotangent_eq K (hB.link hFB)
            (hlink_rk1 hA hFA hFcardA) (hlink_rk1 hB hFB (hFcardA.trans hrkAB))
            hnotrigFA (hdim_link F)
        have hx_linkA : ({x} : Finset ι) ∈ complexLink A F := by
          rw [mem_complexLink_iff, Finset.singleton_union, Finset.insert_erase hxG]
          exact ⟨Finset.disjoint_singleton_left.mpr (Finset.notMem_erase x G), hGA⟩
        have hx_linkB : ({x} : Finset ι) ∈ complexLink B F := hlink_eq ▸ hx_linkA
        rw [mem_complexLink_iff, Finset.singleton_union, Finset.insert_erase hxG] at hx_linkB
        exact hx_linkB.2
      · exact ((hnb G).mp ⟨hGA, hGfac⟩).1
    exact le_antisymm
      (hsub_of_eq hM₁ hM₂ (fun v ↦ (hnofree₁ v).2) hrk1_pos hrk_eq hnonbasis_iff hlink_rig_iff
        (finrank_gradedFirstCotangent_complexLink_eq_of_finrank_eq K hdim))
      (hsub_of_eq hM₂ hM₁ (fun v ↦ (hnofree₂ v).2) (hrk_eq ▸ hrk1_pos) hrk_eq.symm
        (fun F ↦ (hnonbasis_iff F).symm) (fun F ↦ (hlink_rig_iff F).symm)
        (fun F c₀ ↦ (finrank_gradedFirstCotangent_complexLink_eq_of_finrank_eq K hdim F c₀).symm))

private lemma map_sumCompl_eq_complexSumJoin_of_loopColoopSplit
    [Fintype ι] [DecidableEq ι] {M : LowerSet (Finset ι)} (_hM : IsMatroidComplex M)
    (D : Finset ι) (hD : ∀ v ∈ D, IsComplexLoop M v ∨ IsComplexColoop M v) :
    let E := Finset.univ \ D
    let e : E ⊕ D ≃ ι :=
      (Equiv.sumComm E D).trans
        ((Equiv.sumCongr (Equiv.refl D) (Equiv.subtypeEquivRight fun x ↦ by simp [E])).trans
          (Equiv.Set.sumCompl (D : Set ι)))
    M.map (finsetMapOrderIso e.symm) =
      complexSumJoin (complexSubtypeRestrict M E) (complexSubtypeRestrict M D) := by
  intro E e
  ext F
  change F ∈ M.map (finsetMapOrderIso e.symm) ↔
    F ∈ complexSumJoin (complexSubtypeRestrict M E) (complexSubtypeRestrict M D)
  rw [LowerSet.mem_map, mem_complexSumJoin_iff, mem_complexSubtypeRestrict_iff,
    mem_complexSubtypeRestrict_iff]
  change (F.map e.toEmbedding) ∈ M ↔ _
  refine ⟨fun hFM ↦ ?_, fun ⟨h1M, h2M⟩ ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · have hsub : (F.preimage Sum.inl Sum.inl_injective.injOn).map
          ⟨Subtype.val, Subtype.val_injective⟩ ⊆ F.map e.toEmbedding := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
        exact Finset.mem_map.mpr ⟨Sum.inl x, Finset.mem_preimage.mp hx, rfl⟩
      exact M.lower hsub hFM
    · have hsub : (F.preimage Sum.inr Sum.inr_injective.injOn).map
          ⟨Subtype.val, Subtype.val_injective⟩ ⊆ F.map e.toEmbedding := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
        exact Finset.mem_map.mpr ⟨Sum.inr y, Finset.mem_preimage.mp hy, rfl⟩
      exact M.lower hsub hFM
  · have hsplit : F.map e.toEmbedding =
        (F.preimage Sum.inl Sum.inl_injective.injOn).map ⟨Subtype.val, Subtype.val_injective⟩ ∪
        (F.preimage Sum.inr Sum.inr_injective.injOn).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext z
      simp only [Finset.mem_map, Finset.mem_union, Finset.mem_preimage,
        Function.Embedding.coeFn_mk]
      refine ⟨?_, ?_⟩
      · rintro ⟨w, hwF, rfl⟩
        cases w with
        | inl a => exact Or.inl ⟨a, hwF, rfl⟩
        | inr b => exact Or.inr ⟨b, hwF, rfl⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
        · exact ⟨Sum.inl a, ha, rfl⟩
        · exact ⟨Sum.inr b, hb, rfl⟩
    rw [hsplit]
    have hcol_ins : ∀ S : Finset D, S.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ M →
        ∀ G ∈ M, G ∪ S.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ M := by
      intro S
      induction S using Finset.induction with
      | empty => intro _ G hG; simpa using hG
      | insert b s hb ih =>
        intro hSM G hG
        have hsM : s.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ M :=
          M.lower (Finset.map_subset_map.mpr (Finset.subset_insert b s)) hSM
        have hb_mem : b.1 ∈ (insert b s).map ⟨Subtype.val, Subtype.val_injective⟩ :=
          Finset.mem_map.mpr ⟨b, Finset.mem_insert_self b s, rfl⟩
        have hb_not_loop : ¬ IsComplexLoop M b.1 := by
          rw [isComplexLoop_def]
          intro hloop
          exact hloop (M.lower (Finset.singleton_subset_iff.mpr hb_mem) hSM)
        have hb_col : IsComplexColoop M b.1 := (hD b.1 b.2).resolve_left hb_not_loop
        have hstep := (isComplexColoop_iff_forall_insert_mem b.1).mp hb_col (ih hsM G hG)
        have heq_union : G ∪ (insert b s).map ⟨Subtype.val, Subtype.val_injective⟩ =
            insert b.1 (G ∪ s.map ⟨Subtype.val, Subtype.val_injective⟩) := by
          ext z; simp
        rwa [heq_union]
    exact hcol_ins (F.preimage Sum.inr Sum.inr_injective.injOn) h2M _ h1M

/-- **Theorem 5.5**: A matroid complex `M` is discrete
iff `T^1(M) = 0` (Corollary 5.2). When `M` is not discrete (`¬ IsAlgebraicallyRigid K M`), `M` is
uniquely determined by the `K`-dimensions of the multigraded components `T^1_c(M)` (`c : ι → ℤ`). -/
theorem IsMatroidComplex.eq_of_not_isAlgebraicallyRigid_of_finrank_gradedFirstCotangent_eq
    [Finite ι] [DecidableEq ι] {M₁ M₂ : LowerSet (Finset ι)}
    (hM₁ : IsMatroidComplex M₁) (hM₂ : IsMatroidComplex M₂)
    (hnotrig₁ : ¬ IsAlgebraicallyRigid K M₁)
    (hdim : ∀ c : ι → ℤ,
      Module.finrank K (gradedFirstCotangent K M₁ c) =
        Module.finrank K (gradedFirstCotangent K M₂ c)) :
    M₁ = M₂ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let D : Finset ι := {v : ι | IsComplexLoop M₁ v ∨ IsComplexColoop M₁ v}.toFinset
  have hD_iff : ∀ v : ι, v ∈ D ↔ IsComplexLoop M₁ v ∨ IsComplexColoop M₁ v := fun v ↦ by
    simp [D]
  have hD_iff₂ : ∀ v : ι, v ∈ D ↔ IsComplexLoop M₂ v ∨ IsComplexColoop M₂ v := by
    intro v
    have h12_1 := (hM₁.isComplexLoop_or_isComplexColoop_tfae K v).out 1 2
    have h12_2 := (hM₂.isComplexLoop_or_isComplexColoop_tfae K v).out 1 2
    rw [hD_iff v, h12_1, h12_2]
    simp_rw [subsingleton_gradedFirstCotangent_iff_finrank_eq_zero, hdim]
  let E := Finset.univ \ D
  let e : E ⊕ D ≃ ι :=
    (Equiv.sumComm E D).trans
      ((Equiv.sumCongr (Equiv.refl D) (Equiv.subtypeEquivRight fun x ↦ by simp [E])).trans
        (Equiv.Set.sumCompl (D : Set ι)))
  let M₁' := complexSubtypeRestrict M₁ E
  let U₁ := complexSubtypeRestrict M₁ D
  let M₂' := complexSubtypeRestrict M₂ E
  let U₂ := complexSubtypeRestrict M₂ D
  have hM₁'_mat : IsMatroidComplex M₁' := hM₁.subtypeRestrict E
  have hU₁_mat : IsMatroidComplex U₁ := hM₁.subtypeRestrict D
  have hM₂'_mat : IsMatroidComplex M₂' := hM₂.subtypeRestrict E
  have hU₂_mat : IsMatroidComplex U₂ := hM₂.subtypeRestrict D
  have hsplit₁ : M₁.map (finsetMapOrderIso e.symm) = complexSumJoin M₁' U₁ :=
    map_sumCompl_eq_complexSumJoin_of_loopColoopSplit hM₁ D fun v hv ↦ (hD_iff v).mp hv
  have hsplit₂ : M₂.map (finsetMapOrderIso e.symm) = complexSumJoin M₂' U₂ :=
    map_sumCompl_eq_complexSumJoin_of_loopColoopSplit hM₂ D fun v hv ↦ (hD_iff₂ v).mp hv
  have hreidx : ∀ (Δ : LowerSet (Finset ι)) (c : E ⊕ D → ℤ),
      Module.finrank K
        (gradedFirstCotangent K (Δ.map (finsetMapOrderIso e.symm)) c) =
      Module.finrank K (gradedFirstCotangent K Δ (fun i ↦ c (e.symm i))) := by
    intro Δ c
    let a := posPart c
    let b := negPart c
    have hdisj : Disjoint a.support b.support := disjoint_support_posPart_negPart c
    have hdeg : degVec a b = c := degVec_posPart_negPart c
    let a' : ι →₀ ℕ := a.embDomain e.toEmbedding
    let b' : ι →₀ ℕ := b.embDomain e.toEmbedding
    have hdisj' : Disjoint a'.support b'.support := by
      rw [Finset.disjoint_left]; intro z hza hzb
      simp only [a', b', Finsupp.support_embDomain, Finset.mem_map] at hza hzb
      obtain ⟨x, hx, rfl⟩ := hza
      obtain ⟨y, hy, hyx⟩ := hzb
      exact Finset.disjoint_left.mp hdisj hx (e.injective hyx ▸ hy)
    have hemb_apply : ∀ (f : E ⊕ D →₀ ℕ) (i : ι), (f.embDomain e.toEmbedding) i = f (e.symm i) := by
      intro f i
      rw [Finsupp.embDomain_apply e.toEmbedding f i]
      have hex : ∃ a, e.toEmbedding a = i := ⟨e.symm i, e.apply_symm_apply i⟩
      rw [dite_eq_left hex]
      exact congrArg f (e.injective (hex.choose_spec.trans (e.apply_symm_apply i).symm))
    have hdeg' : degVec a' b' = fun i ↦ c (e.symm i) := by
      ext i
      have hi := congrFun hdeg (e.symm i)
      simp only [degVec_apply] at hi ⊢
      rw [hemb_apply a i, hemb_apply b i]
      exact hi
    conv_lhs => rw [← hdeg]
    conv_rhs => rw [← hdeg']
    by_cases hb_ne : b = 0
    · have hb'_ne : b' = 0 := by simp [b', hb_ne]
      have hsub1 : Subsingleton (gradedFirstCotangent K
          (Δ.map (finsetMapOrderIso e.symm)) (degVec a b)) :=
        subsingleton_gradedFirstCotangent_of_not_support_cond K _ hdisj (fun h ↦ h.1 hb_ne)
      have hsub2 : Subsingleton (gradedFirstCotangent K Δ (degVec a' b')) :=
        subsingleton_gradedFirstCotangent_of_not_support_cond K _ hdisj' (fun h ↦ h.1 hb'_ne)
      rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]
    by_cases hb01 : ∀ z, b z ≤ 1
    · have hb'01 : ∀ i, b' i ≤ 1 := fun i ↦ by
        rw [hemb_apply b i]; exact hb01 _
      have hb'_ne : b' ≠ 0 := fun hb0 ↦ hb_ne <| Finsupp.ext fun z ↦ by
        have := DFunLike.congr_fun hb0 (e z)
        rw [hemb_apply b (e z), e.symm_apply_apply] at this
        exact this
      rw [finrank_gradedFirstCotangent_eq_card_components K _ hdisj hb_ne hb01,
        finrank_gradedFirstCotangent_eq_card_components K _ hdisj' hb'_ne hb'01]
      have ha'_supp : a'.support = a.support.map e.toEmbedding :=
        Finsupp.support_embDomain e.toEmbedding a
      have hb'_supp : b'.support = b.support.map e.toEmbedding :=
        Finsupp.support_embDomain e.toEmbedding b
      have hcard_b : b.support.card = b'.support.card := by rw [hb'_supp, Finset.card_map]
      rw [← hcard_b]
      let embF (F : Finset (E ⊕ D)) : Finset ι := F.map e.toEmbedding
      have hmem_link : ∀ F : Finset (E ⊕ D),
          F ∈ complexLink (Δ.map (finsetMapOrderIso e.symm)) a.support ↔
            embF F ∈ complexLink Δ a'.support := by
        intro F
        rw [mem_complexLink_iff, mem_complexLink_iff, LowerSet.mem_map]
        change Disjoint F a.support ∧ ((F ∪ a.support).map e.toEmbedding) ∈ Δ ↔
          Disjoint (F.map e.toEmbedding) (a.support.map e.toEmbedding) ∧
            (F.map e.toEmbedding) ∪ (a.support.map e.toEmbedding) ∈ Δ
        rw [Finset.disjoint_map, Finset.map_union]
      have hmem_nDel : ∀ F : Finset (E ⊕ D),
          F ∈ nDel b.support (complexLink (Δ.map (finsetMapOrderIso e.symm)) a.support) ↔
            embF F ∈ nDel b'.support (complexLink Δ a'.support) := by
        intro F
        rw [mem_nDel_iff, mem_nDel_iff, hmem_link, hb'_supp]
        refine and_congr_right fun _ ↦ ?_
        change Disjoint F b.support ∧
            ¬ (F ∪ b.support) ∈ complexLink (Δ.map (finsetMapOrderIso e.symm)) a.support ↔
          Disjoint (F.map e.toEmbedding) (b.support.map e.toEmbedding) ∧
            ¬ (F.map e.toEmbedding ∪ b.support.map e.toEmbedding) ∈ complexLink Δ a'.support
        rw [Finset.disjoint_map, ← Finset.map_union, hmem_link]
      have hmem_nDelRed : ∀ F : Finset (E ⊕ D),
          F ∈ nDelRed b.support (complexLink (Δ.map (finsetMapOrderIso e.symm)) a.support) ↔
            embF F ∈ nDelRed b'.support (complexLink Δ a'.support) := by
        intro F
        simp only [mem_nDelRed_iff, hmem_nDel]
        refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
        · rintro ⟨B', hB'sub, hB'not⟩
          refine ⟨B'.map e.toEmbedding, by rw [hb'_supp]; exact Finset.map_ssubset_map.mpr hB'sub,
            fun hmem ↦ hB'not ?_⟩
          rw [hmem_link]; change ((F ∪ B').map e.toEmbedding) ∈ complexLink Δ a'.support
          rwa [Finset.map_union]
        · rintro ⟨B'', hB''sub, hB''not⟩
          rw [hb'_supp] at hB''sub
          let B' := B''.preimage e.toEmbedding e.injective.injOn
          have hB'map : B'.map e.toEmbedding = B'' := by
            ext z; simp only [B', Finset.mem_map, Finset.mem_preimage]
            refine ⟨?_, fun hz ↦ ⟨e.symm z, by simpa using hz, e.apply_symm_apply z⟩⟩
            rintro ⟨w, hw, rfl⟩; exact hw
          refine ⟨B', Finset.map_ssubset_map.mp (hB'map.symm ▸ hB''sub), fun hmem ↦ hB''not ?_⟩
          rw [hmem_link] at hmem
          change ((F ∪ B').map e.toEmbedding) ∈ complexLink Δ a'.support at hmem
          rwa [Finset.map_union, hB'map] at hmem
      let eVert : ↥(nDel b.support (complexLink (Δ.map (finsetMapOrderIso e.symm)) a.support)) ≃
          ↥(nDel b'.support (complexLink Δ a'.support)) :=
        { toFun := fun F ↦ ⟨embF F.1, (hmem_nDel F.1).mp F.2⟩
          invFun := fun G ↦ ⟨G.1.preimage e.toEmbedding e.injective.injOn, by
            rw [hmem_nDel]
            have hmap : (G.1.preimage e.toEmbedding e.injective.injOn).map e.toEmbedding = G.1 := by
              ext z; simp only [Finset.mem_map, Finset.mem_preimage]
              refine ⟨?_, fun hz ↦ ⟨e.symm z, by simpa using hz, e.apply_symm_apply z⟩⟩
              rintro ⟨w, hw, rfl⟩; exact hw
            change (G.1.preimage e.toEmbedding e.injective.injOn).map e.toEmbedding ∈ _
            rw [hmap]
            exact G.2⟩
          left_inv := fun F ↦ Subtype.ext (by ext x; simp [embF])
          right_inv := fun G ↦ Subtype.ext (by
            ext z; simp only [embF, Finset.mem_map, Finset.mem_preimage]
            refine ⟨?_, fun hz ↦ ⟨e.symm z, by simpa using hz, e.apply_symm_apply z⟩⟩
            rintro ⟨w, hw, rfl⟩; exact hw) }
      let eIso : subsetGraph (nDel b.support
          (complexLink (Δ.map (finsetMapOrderIso e.symm)) a.support)) ≃g
          subsetGraph (nDel b'.support (complexLink Δ a'.support)) :=
        { toEquiv := eVert
          map_rel_iff' := by
            intro F₁ F₂
            simp only [subsetGraph_adj, eVert, Equiv.coe_fn_mk, embF, Finset.map_ssubset_map] }
      let eCC := eIso.connectedComponentEquiv
      split_ifs with hgt
      · refine Nat.card_congr
          { toFun := fun c ↦ ⟨eCC c.1, fun G hG ↦ ?_⟩
            invFun := fun c' ↦ ⟨eCC.symm c'.1, fun F hF ↦ ?_⟩
            left_inv := fun c ↦ Subtype.ext (eCC.symm_apply_apply c.1)
            right_inv := fun c' ↦ Subtype.ext (eCC.apply_symm_apply c'.1) }
        · have hF_supp : eIso.symm G ∈ c.1.supp := by
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hG ⊢
            have := congrArg eCC.symm hG
            simpa [eCC] using this
          intro hred
          have hred' : (eIso.symm G).1 ∈ nDelRed b.support
              (complexLink (Δ.map (finsetMapOrderIso e.symm)) a.support) := by
            rw [hmem_nDelRed]
            change (eIso (eIso.symm G)).1 ∈ _
            simpa using hred
          exact c.2 (eIso.symm G) hF_supp hred'
        · have hG_supp : eIso F ∈ c'.1.supp := by
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hF ⊢
            have := congrArg eCC hF
            rwa [SimpleGraph.Iso.connectedComponentEquiv_apply, Equiv.apply_symm_apply] at this
          intro hred; exact c'.2 (eIso F) hG_supp ((hmem_nDelRed F.1).mp hred)
      · rw [Nat.card_congr eCC]
    · have hsub1 : Subsingleton (gradedFirstCotangent K
          (Δ.map (finsetMapOrderIso e.symm)) (degVec a b)) :=
        subsingleton_gradedFirstCotangent_of_not_support_cond K _ hdisj (fun h ↦ hb01 h.2.1)
      have hb'01 : ¬ ∀ i, b' i ≤ 1 := fun h01 ↦ hb01 fun z ↦ by
        have := h01 (e z)
        rwa [hemb_apply b (e z), e.symm_apply_apply] at this
      have hsub2 : Subsingleton (gradedFirstCotangent K Δ (degVec a' b')) :=
        subsingleton_gradedFirstCotangent_of_not_support_cond K _ hdisj' (fun h ↦ hb'01 h.2.1)
      rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]
  have hdim_sum : ∀ c : E ⊕ D → ℤ,
      Module.finrank K (gradedFirstCotangent K (complexSumJoin M₁' U₁) c) =
        Module.finrank K (gradedFirstCotangent K (complexSumJoin M₂' U₂) c) := by
    intro c
    rw [← hsplit₁, ← hsplit₂, hreidx M₁ c, hreidx M₂ c, hdim]
  have hdim_M' : ∀ c' : E → ℤ,
      Module.finrank K (gradedFirstCotangent K M₁' c') =
        Module.finrank K (gradedFirstCotangent K M₂' c') := by
    intro c'
    let a₁ := posPart c'
    let b₁ := negPart c'
    have hdeg₁ : degVec a₁ b₁ = c' := degVec_posPart_negPart c'
    have h1 := finrank_gradedFirstCotangent_complexSumJoin_inl K (Δ₁ := M₁') (Δ₂ := U₁)
      a₁ b₁ (0 : D →₀ ℕ)
    have h2 := finrank_gradedFirstCotangent_complexSumJoin_inl K (Δ₁ := M₂') (Δ₂ := U₂)
      a₁ b₁ (0 : D →₀ ℕ)
    have h0U₁ : (0 : D →₀ ℕ).support ∈ U₁ := by
      simpa [mem_complexSubtypeRestrict_iff] using ((isMatroidComplex_def _).mp hU₁_mat).1
    have h0U₂ : (0 : D →₀ ℕ).support ∈ U₂ := by
      simpa [mem_complexSubtypeRestrict_iff] using ((isMatroidComplex_def _).mp hU₂_mat).1
    rw [ite_eq_left h0U₁, hdeg₁] at h1
    rw [ite_eq_left h0U₂, hdeg₁] at h2
    rw [← h1, ← h2, hdim_sum]
  have hnotrig_M₁' : ¬ IsAlgebraicallyRigid K M₁' := by
    intro hrig₁'
    apply hnotrig₁
    have hrig_sum : IsAlgebraicallyRigid K (complexSumJoin M₁' U₁) := by
      rw [isAlgebraicallyRigid_complexSumJoin_iff K ((isMatroidComplex_def _).mp hM₁'_mat).1
        ((isMatroidComplex_def _).mp hU₁_mat).1]
      refine ⟨hrig₁', ?_⟩
      have h13 := (hU₁_mat.isAlgebraicallyRigid_tfae K).out 1 3
      rw [h13]
      intro d
      rcases (hD_iff d.1).mp d.2 with hloop | hcol
      · left
        rw [isComplexLoop_def] at hloop ⊢
        intro hmem
        rw [mem_complexSubtypeRestrict_iff] at hmem
        exact hloop hmem
      · right
        rw [isComplexColoop_iff_forall_insert_mem]
        intro F hF
        rw [mem_complexSubtypeRestrict_iff] at hF ⊢
        rw [Finset.map_insert]
        exact (isComplexColoop_iff_forall_insert_mem d.1).mp hcol hF
    rw [← hsplit₁, isAlgebraicallyRigid_iff_forall_graded] at hrig_sum
    rw [isAlgebraicallyRigid_iff_forall_graded]
    intro c₀
    have hsub_c := hrig_sum (fun x ↦ c₀ (e x))
    rw [subsingleton_gradedFirstCotangent_iff_finrank_eq_zero, hreidx M₁] at hsub_c
    rw [subsingleton_gradedFirstCotangent_iff_finrank_eq_zero]
    have happ : (fun i ↦ c₀ (e (e.symm i))) = c₀ := by ext i; simp
    rwa [happ] at hsub_c
  obtain ⟨c₀, hc₀_ne⟩ : ∃ c₀ : E → ℤ,
      Module.finrank K (gradedFirstCotangent K M₁' c₀) ≠ 0 := by
    by_contra hall0
    push Not at hall0
    apply hnotrig_M₁'
    rw [isAlgebraicallyRigid_iff_forall_graded]
    intro c₀
    rw [subsingleton_gradedFirstCotangent_iff_finrank_eq_zero]
    exact hall0 c₀
  have hc₀_ne₂ : Module.finrank K (gradedFirstCotangent K M₂' c₀) ≠ 0 :=
    hdim_M' c₀ ▸ hc₀_ne
  have hU_eq : U₁ = U₂ := by
    have hsingU : ∀ d : D, ({d} : Finset D) ∈ U₁ ↔ ({d} : Finset D) ∈ U₂ := by
      intro d
      let a₁ := posPart c₀
      let b₁ := negPart c₀
      have hdeg₁ : degVec a₁ b₁ = c₀ := degVec_posPart_negPart c₀
      have h1 := finrank_gradedFirstCotangent_complexSumJoin_inl K (Δ₁ := M₁') (Δ₂ := U₁)
        a₁ b₁ (Finsupp.single d 1)
      have h2 := finrank_gradedFirstCotangent_complexSumJoin_inl K (Δ₁ := M₂') (Δ₂ := U₂)
        a₁ b₁ (Finsupp.single d 1)
      have hsupp_d : (Finsupp.single d (1 : ℕ)).support = {d} := by simp
      rw [hsupp_d, hdeg₁] at h1 h2
      have h12 := hdim_sum (degVec (a₁.embDomain Function.Embedding.inl +
        (Finsupp.single d (1 : ℕ)).embDomain Function.Embedding.inr)
        (b₁.embDomain Function.Embedding.inl))
      rw [h1, h2] at h12
      by_cases hd₁ : ({d} : Finset D) ∈ U₁ <;> by_cases hd₂ : ({d} : Finset D) ∈ U₂
      · exact ⟨fun _ ↦ hd₂, fun _ ↦ hd₁⟩
      · rw [ite_eq_left hd₁, ite_eq_right hd₂] at h12; exact absurd h12 hc₀_ne
      · rw [ite_eq_right hd₁, ite_eq_left hd₂] at h12; exact absurd h12.symm hc₀_ne₂
      · exact ⟨fun h ↦ absurd h hd₁, fun h ↦ absurd h hd₂⟩
    ext F
    simp only [U₁, U₂, SetLike.mem_coe, mem_complexSubtypeRestrict_iff]
    refine ⟨fun hFM₁ ↦ ?_, fun hFM₂ ↦ ?_⟩
    · have hcol_ins : ∀ S : Finset D, (∀ d ∈ S, ({d} : Finset D) ∈ U₁) →
          S.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ M₂ := by
        intro S
        induction S using Finset.induction with
        | empty => intro _; simpa using ((isMatroidComplex_def _).mp hM₂).1
        | insert d s hd ih =>
          intro hS
          have hdU₂ : ({d} : Finset D) ∈ U₂ :=
            (hsingU d).mp (hS d (Finset.mem_insert_self d s))
          have hd_not_loop₂ : ¬ IsComplexLoop M₂ d.1 := by
            rw [isComplexLoop_def]
            intro hloop
            rw [mem_complexSubtypeRestrict_iff, Finset.map_singleton] at hdU₂
            exact hloop hdU₂
          have hd_col₂ : IsComplexColoop M₂ d.1 := ((hD_iff₂ d.1).mp d.2).resolve_left hd_not_loop₂
          have hstep := (isComplexColoop_iff_forall_insert_mem d.1).mp hd_col₂
            (ih fun x hx ↦ hS x (Finset.mem_insert_of_mem hx))
          simpa using hstep
      have hF_sub : ∀ d ∈ F, ({d} : Finset D) ∈ U₁ := fun d hd ↦
        mem_complexSubtypeRestrict_iff.mpr
          (M₁.lower (Finset.singleton_subset_iff.mpr (Finset.mem_map.mpr ⟨d, hd, rfl⟩)) hFM₁)
      exact hcol_ins F hF_sub
    · have hcol_ins : ∀ S : Finset D, (∀ d ∈ S, ({d} : Finset D) ∈ U₂) →
          S.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ M₁ := by
        intro S
        induction S using Finset.induction with
        | empty => intro _; simpa using ((isMatroidComplex_def _).mp hM₁).1
        | insert d s hd ih =>
          intro hS
          have hdU₁ : ({d} : Finset D) ∈ U₁ :=
            (hsingU d).mpr (hS d (Finset.mem_insert_self d s))
          have hd_not_loop₁ : ¬ IsComplexLoop M₁ d.1 := by
            rw [isComplexLoop_def]
            intro hloop
            rw [mem_complexSubtypeRestrict_iff, Finset.map_singleton] at hdU₁
            exact hloop hdU₁
          have hd_col₁ : IsComplexColoop M₁ d.1 := ((hD_iff d.1).mp d.2).resolve_left hd_not_loop₁
          have hstep := (isComplexColoop_iff_forall_insert_mem d.1).mp hd_col₁
            (ih fun x hx ↦ hS x (Finset.mem_insert_of_mem hx))
          simpa using hstep
      have hF_sub : ∀ d ∈ F, ({d} : Finset D) ∈ U₂ := fun d hd ↦
        mem_complexSubtypeRestrict_iff.mpr
          (M₂.lower (Finset.singleton_subset_iff.mpr (Finset.mem_map.mpr ⟨d, hd, rfl⟩)) hFM₂)
      exact hcol_ins F hF_sub
  have hnofree₁' : ∀ x : E, ¬ IsComplexLoop M₁' x ∧ ¬ IsComplexColoop M₁' x := by
    intro x
    have hx_not_D : x.1 ∉ D := (Finset.mem_sdiff.mp x.2).2
    have hx_not_lc : ¬ (IsComplexLoop M₁ x.1 ∨ IsComplexColoop M₁ x.1) :=
      fun h ↦ hx_not_D ((hD_iff x.1).mpr h)
    push Not at hx_not_lc
    refine ⟨?_, fun hcol ↦ hx_not_lc.2 ?_⟩
    · rw [isComplexLoop_def]
      intro hloop
      exact hx_not_lc.1 (by
        rw [isComplexLoop_def]
        intro hmem
        apply hloop
        rw [mem_complexSubtypeRestrict_iff, Finset.map_singleton]
        exact hmem)
    · rw [isComplexColoop_iff_forall_insert_mem] at hcol ⊢
      intro F hF
      let embE : E ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
      let embD : D ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
      let F_E : Finset E := F.preimage embE Subtype.val_injective.injOn
      let F_D : Finset D := F.preimage embD Subtype.val_injective.injOn
      have hFE_mem : F_E ∈ M₁' := by
        rw [mem_complexSubtypeRestrict_iff]
        refine M₁.lower ?_ hF
        intro z hz; obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz; exact Finset.mem_preimage.mp hy
      have hFD_mem : F_D ∈ U₁ := by
        rw [mem_complexSubtypeRestrict_iff]
        refine M₁.lower ?_ hF
        intro z hz; obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz; exact Finset.mem_preimage.mp hy
      have hins_E : insert x F_E ∈ M₁' := hcol hFE_mem
      have hsum_mem : (insert x F_E).disjSum F_D ∈ complexSumJoin M₁' U₁ := by
        rw [mem_complexSumJoin_iff]
        refine ⟨?_, ?_⟩
        · have hpre : ((insert x F_E).disjSum F_D).preimage Sum.inl Sum.inl_injective.injOn =
              insert x F_E := by ext y; simp
          rwa [hpre]
        · have hpre : ((insert x F_E).disjSum F_D).preimage Sum.inr Sum.inr_injective.injOn =
              F_D := by ext y; simp
          rwa [hpre]
      rw [← hsplit₁, LowerSet.mem_map] at hsum_mem
      change ((insert x F_E).disjSum F_D).map e.toEmbedding ∈ M₁ at hsum_mem
      have hsub : insert x.1 F ⊆ ((insert x F_E).disjSum F_D).map e.toEmbedding := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzF
        · exact Finset.mem_map.mpr ⟨Sum.inl x, Finset.mem_disjSum.mpr
            (Or.inl ⟨x, Finset.mem_insert_self x F_E, rfl⟩), rfl⟩
        · by_cases hzD : z ∈ D
          · exact Finset.mem_map.mpr ⟨Sum.inr ⟨z, hzD⟩, Finset.mem_disjSum.mpr
              (Or.inr ⟨⟨z, hzD⟩, Finset.mem_preimage.mpr hzF, rfl⟩), rfl⟩
          · have hzE : z ∈ E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzD⟩
            exact Finset.mem_map.mpr ⟨Sum.inl ⟨z, hzE⟩, Finset.mem_disjSum.mpr
              (Or.inl ⟨⟨z, hzE⟩, Finset.mem_insert_of_mem (Finset.mem_preimage.mpr hzF), rfl⟩), rfl⟩
      exact M₁.lower hsub hsum_mem
  have hnofree₂' : ∀ x : E, ¬ IsComplexLoop M₂' x ∧ ¬ IsComplexColoop M₂' x := by
    intro x
    have hx_not_D : x.1 ∉ D := (Finset.mem_sdiff.mp x.2).2
    have hx_not_lc : ¬ (IsComplexLoop M₂ x.1 ∨ IsComplexColoop M₂ x.1) :=
      fun h ↦ hx_not_D ((hD_iff₂ x.1).mpr h)
    push Not at hx_not_lc
    refine ⟨?_, fun hcol ↦ hx_not_lc.2 ?_⟩
    · rw [isComplexLoop_def]
      intro hloop
      exact hx_not_lc.1 (by
        rw [isComplexLoop_def]
        intro hmem
        apply hloop
        rw [mem_complexSubtypeRestrict_iff, Finset.map_singleton]
        exact hmem)
    · rw [isComplexColoop_iff_forall_insert_mem] at hcol ⊢
      intro F hF
      let embE : E ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
      let embD : D ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
      let F_E : Finset E := F.preimage embE Subtype.val_injective.injOn
      let F_D : Finset D := F.preimage embD Subtype.val_injective.injOn
      have hFE_mem : F_E ∈ M₂' := by
        rw [mem_complexSubtypeRestrict_iff]
        refine M₂.lower ?_ hF
        intro z hz; obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz; exact Finset.mem_preimage.mp hy
      have hFD_mem : F_D ∈ U₂ := by
        rw [mem_complexSubtypeRestrict_iff]
        refine M₂.lower ?_ hF
        intro z hz; obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz; exact Finset.mem_preimage.mp hy
      have hins_E : insert x F_E ∈ M₂' := hcol hFE_mem
      have hsum_mem : (insert x F_E).disjSum F_D ∈ complexSumJoin M₂' U₂ := by
        rw [mem_complexSumJoin_iff]
        refine ⟨?_, ?_⟩
        · have hpre : ((insert x F_E).disjSum F_D).preimage Sum.inl Sum.inl_injective.injOn =
              insert x F_E := by ext y; simp
          rwa [hpre]
        · have hpre : ((insert x F_E).disjSum F_D).preimage Sum.inr Sum.inr_injective.injOn =
              F_D := by ext y; simp
          rwa [hpre]
      rw [← hsplit₂, LowerSet.mem_map] at hsum_mem
      change ((insert x F_E).disjSum F_D).map e.toEmbedding ∈ M₂ at hsum_mem
      have hsub : insert x.1 F ⊆ ((insert x F_E).disjSum F_D).map e.toEmbedding := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzF
        · exact Finset.mem_map.mpr ⟨Sum.inl x, Finset.mem_disjSum.mpr
            (Or.inl ⟨x, Finset.mem_insert_self x F_E, rfl⟩), rfl⟩
        · by_cases hzD : z ∈ D
          · exact Finset.mem_map.mpr ⟨Sum.inr ⟨z, hzD⟩, Finset.mem_disjSum.mpr
              (Or.inr ⟨⟨z, hzD⟩, Finset.mem_preimage.mpr hzF, rfl⟩), rfl⟩
          · have hzE : z ∈ E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzD⟩
            exact Finset.mem_map.mpr ⟨Sum.inl ⟨z, hzE⟩, Finset.mem_disjSum.mpr
              (Or.inl ⟨⟨z, hzE⟩, Finset.mem_insert_of_mem (Finset.mem_preimage.mpr hzF), rfl⟩), rfl⟩
      exact M₂.lower hsub hsum_mem
  have hM'_eq : M₁' = M₂' :=
    eq_of_loopColoopFree_not_isAlgebraicallyRigid_of_finrank_eq K hM₁'_mat hM₂'_mat
      hnofree₁' hnofree₂' hnotrig_M₁' hdim_M'
  have hmap_eq : M₁.map (finsetMapOrderIso e.symm) = M₂.map (finsetMapOrderIso e.symm) := by
    rw [hsplit₁, hsplit₂, hM'_eq, hU_eq]
  ext F
  have := Set.ext_iff.mp (congrArg SetLike.coe hmap_eq) (F.map e.symm.toEmbedding)
  simp only [SetLike.mem_coe, LowerSet.mem_map] at this
  change ((F.map e.symm.toEmbedding).map e.toEmbedding) ∈ M₁ ↔
    ((F.map e.symm.toEmbedding).map e.toEmbedding) ∈ M₂ at this
  have hback : (F.map e.symm.toEmbedding).map e.toEmbedding = F := by ext x; simp
  rwa [hback] at this

end Reconstruction

end Papers.arxiv_2204_05777
