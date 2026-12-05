module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Siddhiprada Bhoi, Paramapalli
   Udaya, Abhay Kumar Singh, "Construction of Multiple Constrained DNA Codes", arXiv:2211.16096
   (v1), https://arxiv.org/abs/2211.16096. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16096.Defs

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Homopolymer Deletion Map `f` and Disproofs of Lemma 6, Theorem 2, and Concatenation Remark

This module formalizes the positive homopolymer run-length bound for the homopolymer deletion map
`homopolymerDelete` on `SCode n`, verifies the Section 3.2 example (noting the printed typo),
and refutes Lemma 6, Theorem 2, and the Section 5 concatenation remark across all four natural
interpretations `IsHomopolymerDeletionVariant` of the map `f`.

## Main declarations

* `Papers.arxiv_2211_16096.no_homopolymerRun_five_homopolymerDelete`: every `homopolymerDelete x`
  for `x ∈ SCode n` has no homopolymer run of length `5`.
* `Papers.arxiv_2211_16096.section3_2_example_homopolymerDelete`: verification of the
  18-character prefix `ACCACCCTCCCTAAATAA` of `homopolymerDelete (phi ![4, 4, 0, 1, 7, 7])` (the
  printed 19-character `ACCACCCTCCCTAAATAAA` in Section 3.2 has a trailing extra `A`).
* `Papers.arxiv_2211_16096.lemma6_refuted_homopolymerDelete`,
  `Papers.arxiv_2211_16096.lemma6_refuted_stem_four`,
  `Papers.arxiv_2211_16096.lemma6_refuted_all_variants`: counterexamples in `SCode 4` (stem
  length `3`) and `SCode 13` (stem length `4`) refuting Lemma 6 for `homopolymerDelete` and all
  `IsHomopolymerDeletionVariant`.
* `Papers.arxiv_2211_16096.theorem2_refuted_card_collapse`,
  `Papers.arxiv_2211_16096.theorem2_refuted_lower_bound`,
  `Papers.arxiv_2211_16096.theorem2_refuted_upper_bound`,
  `Papers.arxiv_2211_16096.theorem2_refuted_revComp`,
  `Papers.arxiv_2211_16096.theorem2_standing_hypotheses_inhabited`: counterexamples retaining
  all standing hypotheses (`2 ≤ n`, `C.Nontrivial`, `2 ≤ phiMinDist C ≤ n`) refuting the size,
  lower/upper distance, and reverse-complement assertions of Theorem 2 across all variants.
* `Papers.arxiv_2211_16096.remark_concat_homopolymer_refuted`: witness in `SCode 10` whose image
  under every variant has no run of length `5` while its self-concatenation does.

## Source correspondence

* `DNA_Constraint_code.tex` (`arXiv:2211.16096v1`):
  Section 3.2 (`homopolymerDelete`, lines 194–195; Lemma 6, lines 196–198; Theorem 2, lines
  199–201) and Section 5 (concatenation Remark, line 239).
-/

public section

namespace Papers.arxiv_2211_16096

/-! ### Private structural helpers for `SCode`, `runStart`/`runEnd`, and variants -/

private theorem phi0_ne_G (a : ZMod 11) (j : Fin 3) : phi0 a j ≠ .G := by
  fin_cases a <;> fin_cases j <;> decide

private theorem phi0_two_ne_T (a : ZMod 11) : phi0 a 2 ≠ .T := by
  fin_cases a <;> decide

private theorem phi0_no_adj_T (a : ZMod 11) : ¬ (phi0 a 0 = .T ∧ phi0 a 1 = .T) := by
  fin_cases a <;> decide

private theorem scode_ne_G {n : ℕ} {x : Fin (3 * n) → Nucleotide} (hx : x ∈ SCode n)
    (k : Fin (3 * n)) : x k ≠ .G := by
  rw [mem_SCode_iff] at hx
  have hmem := hx ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩
  rw [mem_S_iff] at hmem
  obtain ⟨a, ha⟩ := hmem
  have hk_eq : k = ⟨3 * (k.1 / 3) + k.1 % 3, by omega⟩ := by ext; simp only; omega
  rw [hk_eq]
  have hblk := congr_fun ha ⟨k.1 % 3, Nat.mod_lt _ (by omega)⟩
  rw [blockEquiv_symm_apply] at hblk
  rw [← hblk]
  exact phi0_ne_G a ⟨k.1 % 3, Nat.mod_lt _ (by omega)⟩

private theorem scode_no_TT {n : ℕ} {x : Fin (3 * n) → Nucleotide} (hx : x ∈ SCode n)
    {m : ℕ} (hm : m + 1 < 3 * n) :
    ¬ (x ⟨m, by omega⟩ = .T ∧ x ⟨m + 1, hm⟩ = .T) := by
  rw [mem_SCode_iff] at hx
  have hmem := hx ⟨m / 3, Nat.div_lt_of_lt_mul (by omega)⟩
  rw [mem_S_iff] at hmem
  obtain ⟨a, ha⟩ := hmem
  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmod with hm0 | hm1 | hm2
  · have hm_eq : (⟨m, by omega⟩ : Fin (3 * n)) = ⟨3 * (m / 3) + 0, by omega⟩ := by
      ext; simp only; omega
    have hm1_eq : (⟨m + 1, hm⟩ : Fin (3 * n)) = ⟨3 * (m / 3) + 1, by omega⟩ := by
      ext; simp only; omega
    rw [hm_eq, hm1_eq]
    have h0 := congr_fun ha 0
    have h1 := congr_fun ha 1
    simp only [blockEquiv_symm_apply, Fin.val_zero, Fin.val_one] at h0 h1
    rw [← h0, ← h1]
    exact phi0_no_adj_T a
  · have hm1_eq : (⟨m + 1, hm⟩ : Fin (3 * n)) = ⟨3 * (m / 3) + 2, by omega⟩ := by
      ext; simp only; omega
    rw [hm1_eq]
    have h2 := congr_fun ha 2
    simp only [blockEquiv_symm_apply, Fin.val_two] at h2
    rw [← h2]
    exact fun hpair ↦ phi0_two_ne_T a hpair.2
  · have hm_eq : (⟨m, by omega⟩ : Fin (3 * n)) = ⟨3 * (m / 3) + 2, by omega⟩ := by
      ext; simp only; omega
    rw [hm_eq]
    have h2 := congr_fun ha 2
    simp only [blockEquiv_symm_apply, Fin.val_two] at h2
    rw [← h2]
    exact fun hpair ↦ phi0_two_ne_T a hpair.1

private theorem runStart_le_of_const {N : ℕ} (y : Fin N → Nucleotide) {a k : ℕ}
    (_hak : a ≤ k) (hk : k < N)
    (hconst : ∀ m, a ≤ m → m ≤ k → ∃ hm : m < N, y ⟨m, hm⟩ = y ⟨k, hk⟩) :
    runStart y k ≤ a := by
  by_contra hlt
  have hs := runStart_spec y hk
  have hs1 := hs.1
  rcases hs.2.2 with h0 | ⟨hp, hneq⟩
  · omega
  · obtain ⟨hm, heq⟩ := hconst (runStart y k - 1) (by omega) (by omega)
    have hfin : (⟨runStart y k - 1, hp⟩ : Fin N) = ⟨runStart y k - 1, hm⟩ := rfl
    rw [hfin] at hneq
    exact hneq heq

private theorem le_runEnd_of_const {N : ℕ} (y : Fin N → Nucleotide) {k b : ℕ}
    (hkb : k < b) (hbN : b ≤ N)
    (hconst : ∀ m, k ≤ m → m < b → ∃ hm : m < N, y ⟨m, hm⟩ = y ⟨k, by omega⟩) :
    b ≤ runEnd y k := by
  by_contra hlt
  have he := runEnd_spec y (k := k) (by omega)
  have he1 := he.1
  have he2 := he.2.1
  rcases he.2.2.1 with hN | ⟨hb', hneq⟩
  · omega
  · obtain ⟨hm, heq⟩ := hconst (runEnd y k) (by omega) (by omega)
    have hfin : (⟨runEnd y k, hb'⟩ : Fin N) = ⟨runEnd y k, hm⟩ := rfl
    rw [hfin] at hneq
    exact hneq heq

private theorem variant_eq_homopolymerDelete_of_runs {N : ℕ}
    {f : ∀ {M : ℕ}, (Fin M → Nucleotide) → (Fin M → Nucleotide)}
    (hf : IsHomopolymerDeletionVariant (@f))
    (y : Fin N → Nucleotide)
    (hruns : ∀ k : Fin N, maxRunLenAt y k.1 ≤ 3 ∨
      (5 ≤ maxRunLenAt y k.1 ∧ runStart y k.1 % 4 = 0)) :
    f y = homopolymerDelete y := by
  rw [isHomopolymerDeletionVariant_iff] at hf
  obtain ⟨thresh, isGlobal, hthresh, hf_eq⟩ := hf
  ext k
  rw [hf_eq y k, homopolymerDelete_apply]
  rcases hruns k with hsmall | ⟨hlarge, hdiv⟩
  · have ht1 : ¬ (thresh ≤ maxRunLenAt y k.1) := by omega
    have ht2 : ¬ (4 ≤ maxRunLenAt y k.1) := by omega
    simp [ht1, ht2]
  · have ht1 : thresh ≤ maxRunLenAt y k.1 := by omega
    have ht2 : 4 ≤ maxRunLenAt y k.1 := by omega
    have hs := (runStart_spec y k.2).1
    have hmod : (k.1 - runStart y k.1 + 1) % 4 = (k.1 + 1) % 4 := by omega
    cases isGlobal <;> simp [ht1, ht2, hmod]

private theorem run_interval_props {N : ℕ} (y : Fin N → Nucleotide) {a b : ℕ}
    (hab : a < b) (hbN : b ≤ N)
    (hconst : ∀ m (hm : m < N), a ≤ m → m < b → y ⟨m, hm⟩ = y ⟨a, by omega⟩)
    (hleft : a = 0 ∨ ∃ ha' : a - 1 < N, y ⟨a - 1, ha'⟩ ≠ y ⟨a, by omega⟩)
    (hright : b = N ∨ ∃ hb' : b < N, y ⟨b, hb'⟩ ≠ y ⟨a, by omega⟩)
    {k : ℕ} (hak : a ≤ k) (hkb : k < b) :
    runStart y k = a ∧ runEnd y k = b ∧ maxRunLenAt y k = b - a := by
  have hk_eq : y ⟨k, by omega⟩ = y ⟨a, by omega⟩ := hconst k (by omega) hak hkb
  refine run_bounds_eq y hak hkb hbN ?_ ?_ ?_
  · exact fun m hm ham hmb ↦ (hconst m hm ham hmb).trans hk_eq.symm
  · rcases hleft with rfl | ⟨ha', hneq⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨ha', fun heq ↦ hneq (heq.trans hk_eq)⟩
  · rcases hright with hN | ⟨hb', hneq⟩
    · exact Or.inl hN
    · exact Or.inr ⟨hb', fun heq ↦ hneq (heq.trans hk_eq)⟩

private theorem run_interval_of_eq {N : ℕ} (y u : Fin N → Nucleotide) (hy : ∀ k, y k = u k)
    {a b : ℕ} (hab : a < b) (hbN : b ≤ N)
    (hconst : ∀ m : Fin N, a ≤ m.1 → m.1 < b → u m = u ⟨a, by omega⟩)
    (hleft : a = 0 ∨ ∃ ha' : a - 1 < N, u ⟨a - 1, ha'⟩ ≠ u ⟨a, by omega⟩)
    (hright : b = N ∨ ∃ hb' : b < N, u ⟨b, hb'⟩ ≠ u ⟨a, by omega⟩)
    {k : ℕ} (hak : a ≤ k) (hkb : k < b) :
    runStart y k = a ∧ runEnd y k = b ∧ maxRunLenAt y k = b - a := by
  refine run_interval_props y hab hbN ?_ ?_ ?_ hak hkb
  · intro m hm ham hmb
    rw [hy ⟨m, hm⟩, hy ⟨a, by omega⟩]
    exact hconst ⟨m, hm⟩ ham hmb
  · rcases hleft with rfl | ⟨ha', hneq⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨ha', by rw [hy ⟨a - 1, ha'⟩, hy ⟨a, by omega⟩]; exact hneq⟩
  · rcases hright with hN | ⟨hb', hneq⟩
    · exact Or.inl hN
    · exact Or.inr ⟨hb', by rw [hy ⟨b, hb'⟩, hy ⟨a, by omega⟩]; exact hneq⟩

private theorem maxRunLenAt_le_three_of_no_run_four {N : ℕ} (y u : Fin N → Nucleotide)
    (hy : ∀ k, y k = u k)
    (hno4 : ∀ (i : Fin N) (hi : i.1 + 4 ≤ N), ∃ t : Fin 4, u ⟨i.1 + t.1, by omega⟩ ≠ u i) :
    ∀ k : Fin N, maxRunLenAt y k.1 ≤ 3 := by
  intro k
  by_contra hlt
  have hge : 4 ≤ maxRunLenAt y k.1 := by omega
  rw [maxRunLenAt_def] at hge
  have hs := runStart_spec y k.2
  have he := runEnd_spec y k.2
  have hs1 := hs.1
  have he2 := he.2.1
  have hrun4 : runStart y k.1 + 4 ≤ N := by omega
  obtain ⟨t, hne⟩ := hno4 ⟨runStart y k.1, by omega⟩ hrun4
  apply hne
  obtain ⟨hm_t, hyt⟩ := eq_of_mem_run y k.2 (m := runStart y k.1 + t.1) (by omega) (by omega)
  obtain ⟨hm_0, hy0⟩ := eq_of_mem_run y k.2 (m := runStart y k.1) le_rfl (by omega)
  have h1 := hy ⟨runStart y k.1 + t.1, hm_t⟩
  have h2 := hy ⟨runStart y k.1, hm_0⟩
  have hf1 : (⟨runStart y k.1 + t.1, by omega⟩ : Fin N) = ⟨runStart y k.1 + t.1, hm_t⟩ := rfl
  have hf2 : (⟨runStart y k.1, by omega⟩ : Fin N) = ⟨runStart y k.1, hm_0⟩ := rfl
  rw [hf1, hf2, ← h1, ← h2, hyt, hy0]

private theorem variant_eq_self_of_no_run_four {N : ℕ}
    {f : ∀ {M : ℕ}, (Fin M → Nucleotide) → (Fin M → Nucleotide)}
    (hf : IsHomopolymerDeletionVariant (@f))
    (y u : Fin N → Nucleotide) (hy : ∀ k, y k = u k)
    (hno4 : ∀ (i : Fin N) (hi : i.1 + 4 ≤ N), ∃ t : Fin 4, u ⟨i.1 + t.1, by omega⟩ ≠ u i) :
    f y = u := by
  have hle := maxRunLenAt_le_three_of_no_run_four y u hy hno4
  rw [variant_eq_homopolymerDelete_of_runs hf y fun k ↦ Or.inl (hle k)]
  ext k
  rw [homopolymerDelete_apply]
  have hlek := hle k
  have hnot4 : ¬ (4 ≤ maxRunLenAt y k.1) := by omega
  simp [hnot4, hy k]

private theorem variant_eq_on_const {N : ℕ}
    {f : ∀ {M : ℕ}, (Fin M → Nucleotide) → (Fin M → Nucleotide)}
    (hf : IsHomopolymerDeletionVariant (@f))
    (y : Fin N → Nucleotide) (c : Nucleotide) (hN : 5 ≤ N) (hy : ∀ k, y k = c) :
    f y = homopolymerDelete y ∧
      ∀ k : Fin N, f y k = if (k.1 + 1) % 4 = 0 then .T else c := by
  have hrun : ∀ k : Fin N, runStart y k.1 = 0 ∧ runEnd y k.1 = N ∧ maxRunLenAt y k.1 = N :=
    fun k ↦ run_interval_props y (a := 0) (b := N) (by omega) (by omega)
      (fun m hm _ _ ↦ (hy ⟨m, hm⟩).trans (hy ⟨0, by omega⟩).symm)
      (Or.inl rfl) (Or.inl rfl) (by omega) k.2
  have hfeq := variant_eq_homopolymerDelete_of_runs hf y fun k ↦
    Or.inr ⟨by rw [(hrun k).2.2]; omega, by rw [(hrun k).1]⟩
  refine ⟨hfeq, fun k ↦ ?_⟩
  rw [hfeq, homopolymerDelete_apply, (hrun k).2.2, hy k]
  have h4 : 4 ≤ N := by omega
  simp [h4]

private theorem hasSecondaryStructureStem_of_nested {n l i j : ℕ}
    {x : Fin n → Nucleotide} (_hl : 1 ≤ l) (hij : i + 2 * l ≤ j + 1) (hjn : j < n)
    (hpair : ∀ t (ht : t < l),
      Nucleotide.IsSecComp (x ⟨i + t, by omega⟩) (x ⟨j - t, by omega⟩)) :
    HasSecondaryStructureStem x l := by
  rw [hasSecondaryStructureStem_iff]
  let p : Fin l → Fin n × Fin n := fun t ↦ (⟨i + t.1, by omega⟩, ⟨j - t.1, by omega⟩)
  let P : ValidSecondaryStructure x :=
    { pairs := Finset.univ.image p
      ordered := by
        intro q hq
        rw [Finset.mem_image] at hq
        obtain ⟨t, _, rfl⟩ := hq
        change i + t.1 < j - t.1
        omega
      pairing := by
        intro q hq
        rw [Finset.mem_image] at hq
        obtain ⟨t, _, rfl⟩ := hq
        exact hpair t.1 t.2
      disjoint := by
        intro q₁ hq₁ q₂ hq₂ hne
        rw [Finset.mem_image] at hq₁ hq₂
        obtain ⟨t₁, _, rfl⟩ := hq₁
        obtain ⟨t₂, _, rfl⟩ := hq₂
        have htne : t₁.1 ≠ t₂.1 := fun heq ↦ hne (by ext <;> simp [p, heq])
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (intro heq; have hv := congr_arg Fin.val heq; dsimp only [p] at hv; omega)
      noncrossing := by
        intro q₁ hq₁ q₂ hq₂ hcross
        rw [Finset.mem_image] at hq₁ hq₂
        obtain ⟨t₁, _, rfl⟩ := hq₁
        obtain ⟨t₂, _, rfl⟩ := hq₂
        change i + t₁.1 < i + t₂.1 ∧ i + t₂.1 < j - t₁.1 ∧ j - t₁.1 < j - t₂.1 at hcross
        omega }
  refine ⟨P, ?_⟩
  rw [hasStemOfLength_iff]
  refine ⟨p, fun t ↦ Finset.mem_image_of_mem p (Finset.mem_univ t), fun t ht ↦ ?_⟩
  refine ⟨by simp only [p]; omega, Or.inl ?_⟩
  simp only [p]
  omega

private theorem phiDist_comm {n : ℕ} (x y : Fin n → ZMod 11) : phiDist x y = phiDist y x := by
  simp only [phiDist_def, phiCoordDist_def]
  exact Finset.sum_congr rfl fun i _ ↦ hammingDist_comm _ _

private theorem phiMinDist_pair {n : ℕ} {a b : Fin n → ZMod 11} (hab : a ≠ b) :
    phiMinDist ({a, b} : Set (Fin n → ZMod 11)) = phiDist a b := by
  rw [phiMinDist_def]
  have hset :
      {d | ∃ x ∈ ({a, b} : Set (Fin n → ZMod 11)),
        ∃ y ∈ ({a, b} : Set (Fin n → ZMod 11)), x ≠ y ∧ phiDist x y = d} =
        {phiDist a b} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      rcases hx with hxa | hxb <;> rcases hy with hya | hyb
      · exact absurd (hxa.trans hya.symm) hxy
      · rw [hxa, hyb]
      · rw [hxb, hya, phiDist_comm]
      · exact absurd (hxb.trans hyb.symm) hxy
    · intro hd
      rw [hd]
      exact ⟨a, Or.inl rfl, b, Or.inr rfl, hab, rfl⟩
  rw [hset, csInf_singleton]

private theorem card_pair_set {α : Type*} {a b : α} (hab : a ≠ b) :
    Nat.card ({a, b} : Set α) = 2 := by
  classical
  have hset : ({a, b} : Set α) = (({a, b} : Finset α) : Set α) := by simp
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair hab]

private theorem card_singleton_set {α : Type*} (a : α) : Nat.card ({a} : Set α) = 1 := by
  rw [Nat.card_coe_set_eq, Set.ncard_singleton]

private theorem hammingDist_eq_sum {N : ℕ} (u v : Fin N → Nucleotide) :
    hammingDist u v = ∑ i : Fin N, if u i = v i then 0 else 1 := by
  rw [hammingDist, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : u i = v i <;> simp [h]

private theorem no_const_run_five_of_ne_T {N i : ℕ} {x : Fin N → Nucleotide} {c : Nucleotide}
    (hc : c ≠ .T) (hin : i + 5 ≤ N)
    (hconst : ∀ t (ht : t < 5), homopolymerDelete x ⟨i + t, by omega⟩ = c) : False := by
  have hxc : ∀ t (ht : t < 5), x ⟨i + t, by omega⟩ = c := by
    intro t ht
    have hdt := hconst t ht
    rw [homopolymerDelete_apply] at hdt
    by_cases hcond : 4 ≤ maxRunLenAt x (i + t) ∧ (i + t + 1) % 4 = 0
    · simp only [hcond, and_self, ↓reduceIte] at hdt
      exact absurd hdt hc.symm
    · simp only [hcond, ↓reduceIte] at hdt
      exact hdt
  have hle : runStart x i ≤ i := runStart_le_of_const x le_rfl (by omega)
    fun m hm1 hm2 ↦ ⟨by omega, by congr 1; exact Fin.ext (by dsimp only; omega)⟩
  have hge : i + 5 ≤ runEnd x i := le_runEnd_of_const x (by omega) hin fun m hm1 hm2 ↦
    ⟨by omega, by
      have hm_eq : m = i + (m - i) := by omega
      have hfin1 : (⟨m, by omega⟩ : Fin N) = ⟨i + (m - i), by omega⟩ := by ext; exact hm_eq
      have hfin2 : (⟨i, by omega⟩ : Fin N) = ⟨i + 0, by omega⟩ := rfl
      rw [hfin1, hfin2, hxc (m - i) (by omega), hxc 0 (by omega)]⟩
  obtain ⟨t, ht4, hdiv⟩ : ∃ t : ℕ, t < 4 ∧ (i + t + 1) % 4 = 0 := ⟨3 - i % 4, by omega, by omega⟩
  have hit_in : runStart x i ≤ i + t ∧ i + t < runEnd x i := by omega
  have hlen : 4 ≤ maxRunLenAt x (i + t) := by
    rw [maxRunLenAt_def, runStart_eq_of_mem_run x (by omega) hit_in.1 hit_in.2,
      runEnd_eq_of_mem_run x (by omega) hit_in.1 hit_in.2]
    omega
  have hdt := hconst t (by omega)
  rw [homopolymerDelete_apply] at hdt
  simp only [hlen, hdiv, and_self, ↓reduceIte] at hdt
  exact hc hdt.symm

/-! ### Homopolymer run-length bound and Section 3.2 example -/

/-- For every `x ∈ SCode n`, `homopolymerDelete x` has no homopolymer run of length `5`. -/
theorem no_homopolymerRun_five_homopolymerDelete {n : ℕ} {x : Fin (3 * n) → Nucleotide}
    (hx : x ∈ SCode n) : ¬ HasHomopolymerRun (homopolymerDelete x) 5 := by
  rw [hasHomopolymerRun_def]
  rintro ⟨i, hin, hconst⟩
  have hnotG : homopolymerDelete x ⟨i, by omega⟩ ≠ .G := by
    rw [homopolymerDelete_apply]
    split_ifs
    · decide
    · exact scode_ne_G hx ⟨i, by omega⟩
  cases hc : homopolymerDelete x ⟨i, by omega⟩
  · exact no_const_run_five_of_ne_T (by decide) hin fun t ht ↦ (hconst t ht).trans hc
  · have hor : ∀ t (ht : t < 5), (i + t + 1) % 4 = 0 ∨ x ⟨i + t, by omega⟩ = .T := by
      intro t ht
      have hdt := hconst t ht
      rw [hc, homopolymerDelete_apply] at hdt
      split_ifs at hdt with hcond
      · exact Or.inl hcond.2
      · exact Or.inr hdt
    have hpair : ∃ (t : ℕ) (ht : t < 4),
        x ⟨i + t, by omega⟩ = .T ∧ x ⟨i + t + 1, by omega⟩ = .T := by
      have hm : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
      rcases hm with hm0 | hm1 | hm2 | hm3
      · exact ⟨0, by omega, (hor 0 (by omega)).resolve_left (by omega),
          (hor 1 (by omega)).resolve_left (by omega)⟩
      · exact ⟨0, by omega, (hor 0 (by omega)).resolve_left (by omega),
          (hor 1 (by omega)).resolve_left (by omega)⟩
      · exact ⟨2, by omega, (hor 2 (by omega)).resolve_left (by omega),
          (hor 3 (by omega)).resolve_left (by omega)⟩
      · exact ⟨1, by omega, (hor 1 (by omega)).resolve_left (by omega),
          (hor 2 (by omega)).resolve_left (by omega)⟩
    obtain ⟨t, ht4, ht1, ht2⟩ := hpair
    have hfin : (⟨i + t + 1, by omega⟩ : Fin (3 * n)) = ⟨(i + t) + 1, by omega⟩ := rfl
    rw [hfin] at ht2
    exact scode_no_TT hx (m := i + t) (by omega) ⟨ht1, ht2⟩
  · exact absurd hc hnotG
  · exact no_const_run_five_of_ne_T (by decide) hin fun t ht ↦ (hconst t ht).trans hc

private def ex32Seq : Fin 18 → Nucleotide :=
  ![.A, .C, .C, .A, .C, .C, .C, .C, .C, .C, .C, .A, .A, .A, .A, .A, .A, .A]

/-- Verification of the Section 3.2 example `ACCACCCCCCCAAAAAAA = phi ![4, 4, 0, 1, 7, 7]`:
`homopolymerDelete` produces the 18-character sequence `ACCACCCTCCCTAAATAA` (note that the printed
19-character `ACCACCCTCCCTAAATAAA` in the source contains an extra trailing `A`). -/
theorem section3_2_example_homopolymerDelete :
    let x := phi (![4, 4, 0, 1, 7, 7] : Fin 6 → ZMod 11)
    homopolymerDelete x =
      ![.A, .C, .C, .A, .C, .C, .C, .T, .C, .C, .C, .T, .A, .A, .A, .T, .A, .A] ∧
    ¬ HasHomopolymerRun (homopolymerDelete x) 5 := by
  let v : Fin 6 → ZMod 11 := ![4, 4, 0, 1, 7, 7]
  have hxval : ∀ k : Fin 18, phi v k = ex32Seq k := by
    intro k; rw [phi_apply_fin]; fin_cases k <;> decide
  have hx0 : homopolymerDelete (phi v) =
      ![.A, .C, .C, .A, .C, .C, .C, .T, .C, .C, .C, .T, .A, .A, .A, .T, .A, .A] := by
    ext k
    rcases k with ⟨kv, hkv⟩
    rw [homopolymerDelete_apply, hxval ⟨kv, hkv⟩]
    have hk : kv < 1 ∨ (1 ≤ kv ∧ kv < 3) ∨ kv = 3 ∨ (4 ≤ kv ∧ kv < 11) ∨
        11 ≤ kv := by omega
    rcases hk with hk0 | hk1 | hk3 | hk4 | hk11
    · rw [(run_interval_of_eq (phi v) ex32Seq hxval (a := 0) (b := 1) (by decide) (by decide)
        (by decide) (Or.inl rfl) (Or.inr ⟨by decide, by decide⟩) (by omega) hk0).2.2]
      interval_cases kv; decide +revert
    · rw [(run_interval_of_eq (phi v) ex32Seq hxval (a := 1) (b := 3) (by decide) (by decide)
        (by decide) (Or.inr ⟨by decide, by decide⟩) (Or.inr ⟨by decide, by decide⟩)
        hk1.1 hk1.2).2.2]
      have h1 := hk1.1; have h3 := hk1.2
      interval_cases kv <;> decide +revert
    · rw [(run_interval_of_eq (phi v) ex32Seq hxval (a := 3) (b := 4) (by decide) (by decide)
        (by decide) (Or.inr ⟨by decide, by decide⟩) (Or.inr ⟨by decide, by decide⟩)
        (k := kv) (by omega) (by omega)).2.2]
      subst hk3; decide +revert
    · rw [(run_interval_of_eq (phi v) ex32Seq hxval (a := 4) (b := 11) (by decide) (by decide)
        (by decide) (Or.inr ⟨by decide, by decide⟩) (Or.inr ⟨by decide, by decide⟩)
        hk4.1 hk4.2).2.2]
      have h4 := hk4.1; have h11 := hk4.2
      interval_cases kv <;> decide +revert
    · rw [(run_interval_of_eq (phi v) ex32Seq hxval (a := 11) (b := 18) (by decide) (by decide)
        (by decide) (Or.inr ⟨by decide, by decide⟩) (Or.inl rfl) hk11 hkv).2.2]
      have h18 : kv < 18 := hkv
      interval_cases kv <;> decide +revert
  exact ⟨hx0, no_homopolymerRun_five_homopolymerDelete (phi_mem_SCode v)⟩

/-! ### Lemma 6 Disproofs (`DNA_Constraint_code.tex:196-198`) -/

private def lemma6Seq : Fin 12 → Nucleotide :=
  ![.A, .A, .A, .A, .A, .A, .A, .A, .A, .T, .C, .A]

private def lemma6Word : Fin 4 → ZMod 11 := ![7, 7, 7, 10]

private theorem witness_lemma6_vals :
    (∀ k : Fin 12,
      homopolymerDelete (phi lemma6Word) k =
        (![.A, .A, .A, .T, .A, .A, .A, .T, .A, .T, .C, .A] : Fin 12 → Nucleotide) k) ∧
    (∀ k : Fin 12, maxRunLenAt (phi lemma6Word) k.1 ≤ 3 ∨
      (5 ≤ maxRunLenAt (phi lemma6Word) k.1 ∧ runStart (phi lemma6Word) k.1 % 4 = 0)) := by
  have hxval : ∀ k : Fin 12, phi lemma6Word k = lemma6Seq k := by
    intro k; rw [phi_apply_fin]; fin_cases k <;> decide
  have hr0 : ∀ k : Fin 12, k.1 < 9 →
      runStart (phi lemma6Word) k.1 = 0 ∧ maxRunLenAt (phi lemma6Word) k.1 = 9 := fun k hk ↦
    let r := run_interval_of_eq (phi lemma6Word) lemma6Seq hxval (a := 0) (b := 9) (by decide)
      (by decide) (by decide) (Or.inl rfl) (Or.inr ⟨by decide, by decide⟩) (by omega) hk
    ⟨r.1, r.2.2⟩
  have hr9 : maxRunLenAt (phi lemma6Word) 9 = 1 :=
    (run_interval_of_eq (phi lemma6Word) lemma6Seq hxval (a := 9) (b := 10) (by decide) (by decide)
      (by decide) (Or.inr ⟨by decide, by decide⟩) (Or.inr ⟨by decide, by decide⟩)
      le_rfl (by decide)).2.2
  have hr10 : maxRunLenAt (phi lemma6Word) 10 = 1 :=
    (run_interval_of_eq (phi lemma6Word) lemma6Seq hxval (a := 10) (b := 11) (by decide)
      (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩) (Or.inr ⟨by decide, by decide⟩)
      le_rfl (by decide)).2.2
  have hr11 : maxRunLenAt (phi lemma6Word) 11 = 1 :=
    (run_interval_of_eq (phi lemma6Word) lemma6Seq hxval (a := 11) (b := 12) (by decide)
      (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩) (Or.inl rfl)
      le_rfl (by decide)).2.2
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · rcases k with ⟨kv, hkv⟩
    rw [homopolymerDelete_apply, hxval ⟨kv, hkv⟩]
    rcases (by omega : kv < 9 ∨ kv = 9 ∨ kv = 10 ∨ kv = 11) with h9 | h9 | h10 | h11
    · rw [(hr0 ⟨kv, hkv⟩ h9).2]; interval_cases kv <;> decide +revert
    · subst h9; dsimp only; rw [hr9]; decide +revert
    · subst h10; dsimp only; rw [hr10]; decide +revert
    · subst h11; dsimp only; rw [hr11]; decide +revert
  · rcases (by omega : k.1 < 9 ∨ k.1 = 9 ∨ k.1 = 10 ∨ k.1 = 11) with h9 | h9 | h10 | h11
    · right; obtain ⟨hs, hl⟩ := hr0 k h9; omega
    · left; rw [h9, hr9]; omega
    · left; rw [h10, hr10]; omega
    · left; rw [h11, hr11]; omega

/-- Universal refutation of Lemma 6 across every `IsHomopolymerDeletionVariant`. -/
theorem lemma6_refuted_all_variants
    {f : ∀ {N : ℕ}, (Fin N → Nucleotide) → (Fin N → Nucleotide)}
    (hf : IsHomopolymerDeletionVariant (@f)) :
    ∃ x ∈ SCode 4, HasSecondaryStructureStem (f x) 3 := by
  have hfeq : f (phi lemma6Word) = homopolymerDelete (phi lemma6Word) :=
    variant_eq_homopolymerDelete_of_runs hf (phi lemma6Word) witness_lemma6_vals.2
  refine ⟨phi lemma6Word, phi_mem_SCode lemma6Word, ?_⟩
  rw [hfeq]
  have hvals := witness_lemma6_vals.1
  refine hasSecondaryStructureStem_of_nested (i := 2) (j := 9) (l := 3)
    (by omega) (by omega) (by omega) fun t ht ↦ ?_
  interval_cases t
  · rw [hvals ⟨2 + 0, by decide⟩, hvals ⟨9 - 0, by decide⟩]; decide
  · rw [hvals ⟨2 + 1, by decide⟩, hvals ⟨9 - 1, by decide⟩]; decide
  · rw [hvals ⟨2 + 2, by decide⟩, hvals ⟨9 - 2, by decide⟩]; decide

/-- Literal negation of Lemma 6 across every `IsHomopolymerDeletionVariant`: it is false that
every `x ∈ SCode n` has `f x` free from secondary structures of stem length `> 2`. -/
theorem lemma6_literal_refuted
    {f : ∀ {N : ℕ}, (Fin N → Nucleotide) → (Fin N → Nucleotide)}
    (hf : IsHomopolymerDeletionVariant (@f)) :
    ¬ (∀ (n : ℕ) (x : Fin (3 * n) → Nucleotide), x ∈ SCode n →
      ∀ m, 2 < m → ¬ HasSecondaryStructureStem (f x) m) :=
  fun h ↦ let ⟨x, hx, hs⟩ := lemma6_refuted_all_variants hf; h 4 x hx 3 (by omega) hs

/-- Refutation of Lemma 6 for `homopolymerDelete`: `phi ![7, 7, 7, 10] ∈ SCode 4` maps to
`AAATAAATATCA`, which admits a nested stem of length `3` via `(2, 9), (3, 8), (4, 7)`. -/
theorem lemma6_refuted_homopolymerDelete :
    ∃ x ∈ SCode 4, HasSecondaryStructureStem (homopolymerDelete x) 3 :=
  lemma6_refuted_all_variants homopolymerDelete_isVariant

/-- Refutation of Lemma 6 at stem length `4`: `phi ![7, 7, 7, 7, 10, 0, 0, 0, 7, 7, 7, 7, 10] ∈
SCode 13` maps under `homopolymerDelete` to a sequence with nested stem `(9,36), (10,35), (11,34),
(12,33)`. -/
theorem lemma6_refuted_stem_four :
    ∃ x ∈ SCode 13, HasSecondaryStructureStem (homopolymerDelete x) 4 := by
  let v : Fin 13 → ZMod 11 := ![7, 7, 7, 7, 10, 0, 0, 0, 7, 7, 7, 7, 10]
  have hx_lo : ∀ m (hm : m < 39), m < 12 → phi v ⟨m, hm⟩ = .A := by
    intro m hm hm12
    rw [phi_apply_fin]
    rcases (by omega : m / 3 = 0 ∨ m / 3 = 1 ∨ m / 3 = 2 ∨ m / 3 = 3) with hd | hd | hd | hd <;>
      rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with hr | hr | hr <;> simp [v, hd, hr]
  have hx_12 : phi v ⟨12, by decide⟩ = .T := by rw [phi_apply_fin]; decide
  have hx_13 : phi v ⟨13, by decide⟩ = .C := by rw [phi_apply_fin]; decide
  have hx_23 : phi v ⟨23, by decide⟩ = .C := by rw [phi_apply_fin]; decide
  have hx_mid : ∀ m (hm : m < 39), 24 ≤ m → m < 36 → phi v ⟨m, hm⟩ = .A := by
    intro m hm hm1 hm2
    rw [phi_apply_fin]
    rcases (by omega : m / 3 = 8 ∨ m / 3 = 9 ∨ m / 3 = 10 ∨ m / 3 = 11) with hd | hd | hd | hd <;>
      rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with hr | hr | hr <;> simp [v, hd, hr]
  have hx_36 : phi v ⟨36, by decide⟩ = .T := by rw [phi_apply_fin]; decide
  have hx_37 : phi v ⟨37, by decide⟩ = .C := by rw [phi_apply_fin]; decide
  have hr_lo : ∀ {k : ℕ} (hk : k < 12), maxRunLenAt (phi v) k = 12 := fun hk ↦
    (run_interval_props (phi v) (a := 0) (b := 12) (by decide) (by decide)
      (fun m hm _ hmb ↦ (hx_lo m hm hmb).trans (hx_lo 0 (by decide) (by decide)).symm)
      (Or.inl rfl)
      (Or.inr ⟨by decide, by rw [hx_12, hx_lo 0 (by decide) (by decide)]; decide⟩)
      (by omega) hk).2.2
  have hr_12 : maxRunLenAt (phi v) 12 = 1 :=
    (run_interval_props (phi v) (a := 12) (b := 13) (by decide) (by decide)
      (fun m hm h1 h2 ↦ by congr 1; exact Fin.ext (by dsimp only; omega))
      (Or.inr ⟨by decide, by rw [hx_12, hx_lo 11 (by decide) (by decide)]; decide⟩)
      (Or.inr ⟨by decide, by rw [hx_12, hx_13]; decide⟩) le_rfl (by decide)).2.2
  have hr_mid : ∀ {k : ℕ} (hk1 : 24 ≤ k) (hk2 : k < 36), maxRunLenAt (phi v) k = 12 :=
    fun hk1 hk2 ↦
      (run_interval_props (phi v) (a := 24) (b := 36) (by decide) (by decide)
        (fun m hm h1 h2 ↦
          (hx_mid m hm h1 h2).trans (hx_mid 24 (by decide) (by decide) (by decide)).symm)
        (Or.inr ⟨by decide, by rw [hx_23, hx_mid 24 (by decide) (by decide) (by decide)]; decide⟩)
        (Or.inr ⟨by decide, by rw [hx_36, hx_mid 24 (by decide) (by decide) (by decide)]; decide⟩)
        hk1 hk2).2.2
  have hr_36 : maxRunLenAt (phi v) 36 = 1 :=
    (run_interval_props (phi v) (a := 36) (b := 37) (by decide) (by decide)
      (fun m hm h1 h2 ↦ by congr 1; exact Fin.ext (by dsimp only; omega))
      (Or.inr ⟨by decide, by rw [hx_36, hx_mid 35 (by decide) (by decide) (by decide)]; decide⟩)
      (Or.inr ⟨by decide, by rw [hx_36, hx_37]; decide⟩) le_rfl (by decide)).2.2
  refine ⟨phi v, phi_mem_SCode v, ?_⟩
  refine hasSecondaryStructureStem_of_nested (i := 9) (j := 36) (l := 4)
    (by omega) (by omega) (by omega) fun t ht ↦ ?_
  interval_cases t
  · simp only [homopolymerDelete_apply, hr_lo (k := 9 + 0) (by decide), hr_36,
      hx_lo 9 (by decide) (by decide), hx_36]; decide
  · simp only [homopolymerDelete_apply, hr_lo (k := 9 + 1) (by decide),
      hr_mid (k := 36 - 1) (by decide) (by decide), hx_lo 10 (by decide) (by decide),
      hx_mid 35 (by decide) (by decide) (by decide)]; decide
  · simp only [homopolymerDelete_apply, hr_lo (k := 9 + 2) (by decide),
      hr_mid (k := 36 - 2) (by decide) (by decide), hx_lo 11 (by decide) (by decide),
      hx_mid 34 (by decide) (by decide) (by decide)]; decide
  · simp only [homopolymerDelete_apply, hr_12,
      hr_mid (k := 36 - 3) (by decide) (by decide), hx_12,
      hx_mid 33 (by decide) (by decide) (by decide)]; decide

/-! ### Theorem 2 Disproofs (`DNA_Constraint_code.tex:199-201`) -/

private def collapseSeq : Fin 18 → Nucleotide :=
  ![.C, .C, .C, .T, .C, .C, .C, .T, .C, .C, .C, .C, .C, .C, .C, .T, .C, .C]

private def collapseC0 : Fin 6 → ZMod 11 := 0

private def collapseC1 : Fin 6 → ZMod 11 := ![0, 8, 9, 0, 0, 8]

private theorem card_collapse_witness_runs :
    homopolymerDelete (phi collapseC0) = homopolymerDelete (phi collapseC1) ∧
    (∀ k : Fin 18, maxRunLenAt (phi collapseC0) k.1 ≤ 3 ∨
      (5 ≤ maxRunLenAt (phi collapseC0) k.1 ∧ runStart (phi collapseC0) k.1 % 4 = 0)) ∧
    (∀ k : Fin 18, maxRunLenAt (phi collapseC1) k.1 ≤ 3 ∨
      (5 ≤ maxRunLenAt (phi collapseC1) k.1 ∧ runStart (phi collapseC1) k.1 % 4 = 0)) := by
  have hx0_val : ∀ k : Fin 18, phi collapseC0 k = .C := by
    intro k; rw [phi_apply_fin]
    rcases (by omega : k.1 % 3 = 0 ∨ k.1 % 3 = 1 ∨ k.1 % 3 = 2) with hr | hr | hr <;>
      simp [collapseC0, hr]
  have hx1_val : ∀ k : Fin 18, phi collapseC1 k = collapseSeq k := by
    intro k; rw [phi_apply_fin]; fin_cases k <;> decide
  have hrun0 : ∀ k : Fin 18, runStart (phi collapseC0) k.1 = 0 ∧
      maxRunLenAt (phi collapseC0) k.1 = 18 := fun k ↦
    let r := run_interval_props (phi collapseC0) (a := 0) (b := 18) (by decide) (by decide)
      (fun m hm _ _ ↦ (hx0_val ⟨m, hm⟩).trans (hx0_val 0).symm)
      (Or.inl rfl) (Or.inl rfl) (by omega) k.2
    ⟨r.1, r.2.2⟩
  have hc1 : ∀ k : Fin 18,
      (maxRunLenAt (phi collapseC1) k.1 ≤ 3 ∨
        (5 ≤ maxRunLenAt (phi collapseC1) k.1 ∧ runStart (phi collapseC1) k.1 % 4 = 0)) ∧
      homopolymerDelete (phi collapseC1) k = if (k.1 + 1) % 4 = 0 then .T else .C := by
    intro k
    rcases k with ⟨kv, hkv⟩
    dsimp only
    rw [homopolymerDelete_apply, hx1_val ⟨kv, hkv⟩]
    have hk : kv < 3 ∨ kv = 3 ∨ (4 ≤ kv ∧ kv < 7) ∨ kv = 7 ∨
        (8 ≤ kv ∧ kv < 15) ∨ kv = 15 ∨ 16 ≤ kv := by omega
    rcases hk with h | h | h | h | h | h | h
    · have r := run_interval_of_eq (phi collapseC1) collapseSeq hx1_val (a := 0) (b := 3)
        (by decide) (by decide) (by decide) (Or.inl rfl) (Or.inr ⟨by decide, by decide⟩)
        (by omega) h
      refine ⟨Or.inl (by omega), ?_⟩
      rw [r.2.2]
      interval_cases kv <;> decide +revert
    · have r := run_interval_of_eq (phi collapseC1) collapseSeq hx1_val (a := 3) (b := 4)
        (by decide) (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩)
        (Or.inr ⟨by decide, by decide⟩) (k := kv) (by omega) (by omega)
      refine ⟨Or.inl (by omega), ?_⟩
      rw [r.2.2]; subst h; decide +revert
    · have r := run_interval_of_eq (phi collapseC1) collapseSeq hx1_val (a := 4) (b := 7)
        (by decide) (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩)
        (Or.inr ⟨by decide, by decide⟩) h.1 h.2
      refine ⟨Or.inl (by omega), ?_⟩
      rw [r.2.2]; have h4 := h.1; have h7 := h.2
      interval_cases kv <;> decide +revert
    · have r := run_interval_of_eq (phi collapseC1) collapseSeq hx1_val (a := 7) (b := 8)
        (by decide) (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩)
        (Or.inr ⟨by decide, by decide⟩) (k := kv) (by omega) (by omega)
      refine ⟨Or.inl (by omega), ?_⟩
      rw [r.2.2]; subst h; decide +revert
    · have r := run_interval_of_eq (phi collapseC1) collapseSeq hx1_val (a := 8) (b := 15)
        (by decide) (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩)
        (Or.inr ⟨by decide, by decide⟩) h.1 h.2
      refine ⟨Or.inr ⟨by omega, by omega⟩, ?_⟩
      rw [r.2.2]; have h8 := h.1; have h15 := h.2
      interval_cases kv <;> decide +revert
    · have r := run_interval_of_eq (phi collapseC1) collapseSeq hx1_val (a := 15) (b := 16)
        (by decide) (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩)
        (Or.inr ⟨by decide, by decide⟩) (k := kv) (by omega) (by omega)
      refine ⟨Or.inl (by omega), ?_⟩
      rw [r.2.2]; subst h; decide +revert
    · have r := run_interval_of_eq (phi collapseC1) collapseSeq hx1_val (a := 16) (b := 18)
        (by decide) (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩)
        (Or.inl rfl) h hkv
      refine ⟨Or.inl (by omega), ?_⟩
      rw [r.2.2]; have h18 : kv < 18 := hkv
      interval_cases kv <;> decide +revert
  refine ⟨?_, fun k ↦ Or.inr ⟨by rw [(hrun0 k).2]; omega, by rw [(hrun0 k).1]⟩,
    fun k ↦ (hc1 k).1⟩
  ext k
  rw [homopolymerDelete_apply, (hrun0 k).2, hx0_val k, (hc1 k).2]
  simp

/-- Refutation of the cardinality claim of Theorem 2 across all `IsHomopolymerDeletionVariant`:
at `n = 6` and `C = {0, ![0, 8, 9, 0, 0, 8]}`, `phiMinDist C = 3 ≤ 6`, `Nat.card C = 2`, yet
`f (phi 0) = f (phi c1)` so `Nat.card (f '' (phi '' C)) = 1 < 2`. -/
theorem theorem2_refuted_card_collapse
    {f : ∀ {N : ℕ}, (Fin N → Nucleotide) → (Fin N → Nucleotide)}
    (hf : IsHomopolymerDeletionVariant (@f)) :
    ∃ (n : ℕ) (C : Set (Fin n → ZMod 11)),
      2 ≤ n ∧ C.Nontrivial ∧ phiMinDist C = 3 ∧ phiMinDist C ≤ n ∧
      Nat.card (f '' (phi '' C)) < Nat.card C := by
  let C : Set (Fin 6 → ZMod 11) := {collapseC0, collapseC1}
  have hne : collapseC0 ≠ collapseC1 := by
    intro h
    have h1 := congr_fun h 1
    simp only [collapseC0, collapseC1, Pi.zero_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h1
    exact absurd h1 (by decide)
  have hdist : phiDist collapseC0 collapseC1 = 3 := by
    rw [phiDist_def, Fin.sum_univ_six]
    simp only [collapseC0, collapseC1, phiCoordDist_def, Pi.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    decide
  have hruns := card_collapse_witness_runs
  have hf0 := variant_eq_homopolymerDelete_of_runs hf (phi collapseC0) hruns.2.1
  have hf1 := variant_eq_homopolymerDelete_of_runs hf (phi collapseC1) hruns.2.2
  have hcoll : f (phi collapseC0) = f (phi collapseC1) := hf0.trans (hruns.1.trans hf1.symm)
  have him : f '' (phi '' C) = {f (phi collapseC0)} := by
    simp only [C, Set.image_pair, hcoll, Set.pair_eq_singleton]
  refine ⟨6, C, by omega,
    ⟨collapseC0, Set.mem_insert _ _, collapseC1, Set.mem_insert_of_mem _ rfl, hne⟩,
    (phiMinDist_pair hne).trans hdist, by rw [(phiMinDist_pair hne).trans hdist]; omega, ?_⟩
  rw [him, card_singleton_set, card_pair_set hne]
  omega

/-- Refutation of the lower distance bound of Theorem 2 across all `IsHomopolymerDeletionVariant`:
at `n = 2` and `C = {0, ![8, 8]}`, `phiMinDist C = 2`, `Nat.card (f '' (phi '' C)) = 2`, yet
`Set.hammingMinDist (f '' (phi '' C)) = 1 < 2 = (3 * 2 + 3) / 4`. -/
theorem theorem2_refuted_lower_bound
    {f : ∀ {N : ℕ}, (Fin N → Nucleotide) → (Fin N → Nucleotide)}
    (hf : IsHomopolymerDeletionVariant (@f)) :
    ∃ (n : ℕ) (C : Set (Fin n → ZMod 11)),
      2 ≤ n ∧ C.Nontrivial ∧ phiMinDist C = 2 ∧ phiMinDist C ≤ n ∧
      Nat.card (f '' (phi '' C)) = Nat.card C ∧
      Set.hammingMinDist (f '' (phi '' C)) < (3 * phiMinDist C + 3) / 4 := by
  let c0 : Fin 2 → ZMod 11 := 0
  let c1 : Fin 2 → ZMod 11 := ![8, 8]
  let C : Set (Fin 2 → ZMod 11) := {c0, c1}
  have hne : c0 ≠ c1 := by
    intro h
    have h0 := congr_fun h 0
    simp only [c0, c1, Pi.zero_apply, Matrix.cons_val_zero] at h0
    exact absurd h0 (by decide)
  have hdist : phiDist c0 c1 = 2 := by
    rw [phiDist_def, Fin.sum_univ_two]
    simp only [c0, c1, phiCoordDist_def, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    decide
  have hm : phiMinDist C = 2 := (phiMinDist_pair hne).trans hdist
  have hf0 : f (phi c0) = ![.C, .C, .C, .T, .C, .C] := by
    have hv := (variant_eq_on_const hf (phi c0) .C (by omega)
      fun k ↦ by rw [phi_apply_fin]; fin_cases k <;> decide).2
    ext k; rw [hv k]; fin_cases k <;> decide
  have hf1 : f (phi c1) = ![.T, .C, .C, .T, .C, .C] :=
    variant_eq_self_of_no_run_four hf (phi c1) ![.T, .C, .C, .T, .C, .C]
      (fun k ↦ by rw [phi_apply_fin]; fin_cases k <;> decide) (by decide)
  have hfne : f (phi c0) ≠ f (phi c1) := by
    intro h; have h0 := congr_fun h 0; rw [hf0, hf1] at h0; cases h0
  have hdH : hammingDist (f (phi c0)) (f (phi c1)) = 1 := by
    rw [hf0, hf1, hammingDist_eq_sum]; decide
  refine ⟨2, C, by omega, ⟨c0, Set.mem_insert _ _, c1, Set.mem_insert_of_mem _ rfl, hne⟩,
    hm, by omega, ?_, ?_⟩
  · simp only [C, Set.image_pair]; rw [card_pair_set hfne, card_pair_set hne]
  · simp only [C, Set.image_pair]; rw [Set.hammingMinDist_pair, hdH, hm]; omega

/-- Refutation of the upper distance bound of Theorem 2 across all `IsHomopolymerDeletionVariant`:
at `n = 4` and `C = {0, ![2, 1, 4, 2]}`, `phiMinDist C = 4`, `Nat.card (f '' (phi '' C)) = 2`,
yet `Set.hammingMinDist (f '' (phi '' C)) = 7 > 6 = (3 * 4 + 3 * 4 + 3) / 4`. -/
theorem theorem2_refuted_upper_bound
    {f : ∀ {N : ℕ}, (Fin N → Nucleotide) → (Fin N → Nucleotide)}
    (hf : IsHomopolymerDeletionVariant (@f)) :
    ∃ (n : ℕ) (C : Set (Fin n → ZMod 11)),
      2 ≤ n ∧ C.Nontrivial ∧ phiMinDist C = 4 ∧ phiMinDist C ≤ n ∧
      Nat.card (f '' (phi '' C)) = Nat.card C ∧
      (3 * n + 3 * phiMinDist C + 3) / 4 < Set.hammingMinDist (f '' (phi '' C)) := by
  let c0 : Fin 4 → ZMod 11 := 0
  let c1 : Fin 4 → ZMod 11 := ![2, 1, 4, 2]
  let C : Set (Fin 4 → ZMod 11) := {c0, c1}
  have hne : c0 ≠ c1 := by
    intro h
    have h0 := congr_fun h 0
    simp only [c0, c1, Pi.zero_apply, Matrix.cons_val_zero] at h0
    exact absurd h0 (by decide)
  have hdist : phiDist c0 c1 = 4 := by
    rw [phiDist_def, Fin.sum_univ_four]
    simp only [c0, c1, phiCoordDist_def, Pi.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    decide
  have hm : phiMinDist C = 4 := (phiMinDist_pair hne).trans hdist
  have hf0 : f (phi c0) = ![.C, .C, .C, .T, .C, .C, .C, .T, .C, .C, .C, .T] := by
    have hv := (variant_eq_on_const hf (phi c0) .C (by omega)
      fun k ↦ by rw [phi_apply_fin]; fin_cases k <;> decide).2
    ext k; rw [hv k]; fin_cases k <;> decide
  have hf1 : f (phi c1) = ![.C, .A, .C, .C, .C, .A, .A, .C, .C, .C, .A, .C] :=
    variant_eq_self_of_no_run_four hf (phi c1)
      ![.C, .A, .C, .C, .C, .A, .A, .C, .C, .C, .A, .C]
      (fun k ↦ by rw [phi_apply_fin]; fin_cases k <;> decide) (by decide)
  have hfne : f (phi c0) ≠ f (phi c1) := by
    intro h; have h1 := congr_fun h 1; rw [hf0, hf1] at h1; cases h1
  have hdH : hammingDist (f (phi c0)) (f (phi c1)) = 7 := by
    rw [hf0, hf1, hammingDist_eq_sum]; decide
  refine ⟨4, C, by omega, ⟨c0, Set.mem_insert _ _, c1, Set.mem_insert_of_mem _ rfl, hne⟩,
    hm, by omega, ?_, ?_⟩
  · simp only [C, Set.image_pair]; rw [card_pair_set hfne, card_pair_set hne]
  · simp only [C, Set.image_pair]; rw [Set.hammingMinDist_pair, hdH, hm]; omega

/-- Refutation of the reverse-complement claim of Theorem 2 across all
`IsHomopolymerDeletionVariant`: at `n = 4` and `C = {![7, 7, 7, 7], ![6, 5, 6, 3]}`,
`phiMinDist C = 4 ≤ 4`, `Set.hammingMinDist (f '' (phi '' C)) = 7`, while
`x := f (phi ![7, 7, 7, 7]) = AAATAAATAAAT` satisfies `x ≠ revCompSeq x` and
`hammingDist x (revCompSeq x) = 6 < 7`. -/
theorem theorem2_refuted_revComp
    {f : ∀ {N : ℕ}, (Fin N → Nucleotide) → (Fin N → Nucleotide)}
    (hf : IsHomopolymerDeletionVariant (@f)) :
    ∃ (n : ℕ) (C : Set (Fin n → ZMod 11)),
      2 ≤ n ∧ C.Nontrivial ∧ phiMinDist C = 4 ∧ phiMinDist C ≤ n ∧
      ¬ SatisfiesRevCompConstraint (f '' (phi '' C)) ∧
      ∃ x ∈ f '' (phi '' C),
        x ≠ revCompSeq x ∧ hammingDist x (revCompSeq x) < Set.hammingMinDist (f '' (phi '' C)) := by
  let c0 : Fin 4 → ZMod 11 := ![7, 7, 7, 7]
  let c1 : Fin 4 → ZMod 11 := ![6, 5, 6, 3]
  let C : Set (Fin 4 → ZMod 11) := {c0, c1}
  have hne : c0 ≠ c1 := by
    intro h
    have h0 := congr_fun h 0
    simp only [c0, c1, Matrix.cons_val_zero] at h0
    exact absurd h0 (by decide)
  have hdist : phiDist c0 c1 = 4 := by
    rw [phiDist_def, Fin.sum_univ_four]
    simp only [c0, c1, phiCoordDist_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    decide
  have hm : phiMinDist C = 4 := (phiMinDist_pair hne).trans hdist
  have hf0 : f (phi c0) = ![.A, .A, .A, .T, .A, .A, .A, .T, .A, .A, .A, .T] := by
    have hv := (variant_eq_on_const hf (phi c0) .A (by omega)
      fun k ↦ by rw [phi_apply_fin]; fin_cases k <;> decide).2
    ext k; rw [hv k]; fin_cases k <;> decide
  have hf1 : f (phi c1) = ![.A, .A, .C, .A, .C, .A, .A, .A, .C, .C, .A, .A] :=
    variant_eq_self_of_no_run_four hf (phi c1)
      ![.A, .A, .C, .A, .C, .A, .A, .A, .C, .C, .A, .A]
      (fun k ↦ by rw [phi_apply_fin]; fin_cases k <;> decide) (by decide)
  have hd_min : Set.hammingMinDist (f '' (phi '' C)) = 7 := by
    simp only [C, Set.image_pair]
    rw [Set.hammingMinDist_pair, hf0, hf1, hammingDist_eq_sum]
    decide
  have hrc : revCompSeq ![.A, .A, .A, .T, .A, .A, .A, .T, .A, .A, .A, .T] =
      ![.A, .T, .T, .T, .A, .T, .T, .T, .A, .T, .T, .T] := by
    ext k; rw [revCompSeq_apply]; fin_cases k <;> decide
  have hrc_ne : f (phi c0) ≠ revCompSeq (f (phi c0)) := by
    intro h; have h1 := congr_fun h 1; rw [hf0, hrc] at h1; cases h1
  have hrc_dist : hammingDist (f (phi c0)) (revCompSeq (f (phi c0))) = 6 := by
    rw [hf0, hrc, hammingDist_eq_sum]; decide
  have hx0_mem : f (phi c0) ∈ f '' (phi '' C) :=
    ⟨phi c0, ⟨c0, Set.mem_insert _ _, rfl⟩, rfl⟩
  refine ⟨4, C, by omega, ⟨c0, Set.mem_insert _ _, c1, Set.mem_insert_of_mem _ rfl, hne⟩,
    hm, by omega, ?_, f (phi c0), hx0_mem, hrc_ne, by omega⟩
  rw [satisfiesRevCompConstraint_iff]
  intro hsat
  have hle := hsat (f (phi c0)) hx0_mem (f (phi c0)) hx0_mem
  omega

/-- Non-vacuity witness showing that the standing hypotheses of Theorem 2 (`2 ≤ n`,
`C.Nontrivial`, `2 ≤ phiMinDist C`, and `phiMinDist C ≤ n`) are jointly inhabited. -/
theorem theorem2_standing_hypotheses_inhabited :
    ∃ (n : ℕ) (C : Set (Fin n → ZMod 11)),
      2 ≤ n ∧ C.Nontrivial ∧ 2 ≤ phiMinDist C ∧ phiMinDist C ≤ n := by
  obtain ⟨n, C, hn, hnt, hm, hmn, _⟩ := theorem2_refuted_upper_bound homopolymerDelete_isVariant
  exact ⟨n, C, hn, hnt, by omega, hmn⟩

/-! ### Concatenation Remark Disproof (`DNA_Constraint_code.tex:239`) -/

/-- Refutation of the Section 5 concatenation remark across all `IsHomopolymerDeletionVariant`:
`x := phi (0 : Fin 10 → ZMod 11) ∈ SCode 10` maps under `f` to a sequence with no homopolymer run
of length `5`, while `Fin.append (f x) (f x)` has a run of length `5` (`CCCCC`) across indices
`28..32`. -/
theorem remark_concat_homopolymer_refuted
    {f : ∀ {N : ℕ}, (Fin N → Nucleotide) → (Fin N → Nucleotide)}
    (hf : IsHomopolymerDeletionVariant (@f)) :
    ∃ x ∈ SCode 10,
      ¬ HasHomopolymerRun (f x) 5 ∧ HasHomopolymerRun (Fin.append (f x) (f x)) 5 := by
  let c0 : Fin 10 → ZMod 11 := 0
  have hx_val : ∀ k : Fin 30, phi c0 k = .C := by
    intro k; rw [phi_apply_fin]
    rcases (by omega : k.1 % 3 = 0 ∨ k.1 % 3 = 1 ∨ k.1 % 3 = 2) with hr | hr | hr <;> simp [c0, hr]
  obtain ⟨hfeq, hf_at⟩ := variant_eq_on_const hf (phi c0) .C (by omega) hx_val
  refine ⟨phi c0, phi_mem_SCode c0, ?_, ?_⟩
  · rw [hfeq]
    exact no_homopolymerRun_five_homopolymerDelete (phi_mem_SCode c0)
  rw [hasHomopolymerRun_def]
  refine ⟨28, by omega, fun t ht ↦ ?_⟩
  have h28 : Fin.append (f (phi c0)) (f (phi c0)) ⟨28, by decide⟩ = .C := by
    have hcast : (⟨28, by decide⟩ : Fin (3 * 10 + 3 * 10)) = Fin.castAdd 30 ⟨28, by decide⟩ := rfl
    rw [hcast, Fin.append_left, hf_at ⟨28, by decide⟩]
    decide +revert
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl | rfl | rfl
  · rfl
  · have hcast : (⟨28 + 1, by decide⟩ : Fin (3 * 10 + 3 * 10)) =
        Fin.castAdd 30 ⟨29, by decide⟩ := rfl
    rw [hcast, Fin.append_left, hf_at ⟨29, by decide⟩, h28]; decide +revert
  · have hcast : (⟨28 + 2, by decide⟩ : Fin (3 * 10 + 3 * 10)) =
        Fin.natAdd 30 ⟨0, by decide⟩ := rfl
    rw [hcast, Fin.append_right, hf_at ⟨0, by decide⟩, h28]; decide +revert
  · have hcast : (⟨28 + 3, by decide⟩ : Fin (3 * 10 + 3 * 10)) =
        Fin.natAdd 30 ⟨1, by decide⟩ := rfl
    rw [hcast, Fin.append_right, hf_at ⟨1, by decide⟩, h28]; decide +revert
  · have hcast : (⟨28 + 4, by decide⟩ : Fin (3 * 10 + 3 * 10)) =
        Fin.natAdd 30 ⟨2, by decide⟩ := rfl
    rw [hcast, Fin.append_right, hf_at ⟨2, by decide⟩, h28]; decide +revert

end Papers.arxiv_2211_16096
