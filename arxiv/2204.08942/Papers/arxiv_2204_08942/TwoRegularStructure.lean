/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishay Haviv, Michal Parnas, "The Binary
   Rank of Circulant Block Matrices", arXiv:2204.08942 (v2), https://arxiv.org/abs/2204.08942v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08942.CirculantBlocks

/-!
# Characterization of Two-Regular Zero-One Matrices

This module formalizes the single-block property (`Papers.arxiv_2204_08942.HasSingleBlock`) and
Breuer's structural characterization of finite nonempty `2`-regular `{0, 1}`-matrices: up to row
and column permutations, every such matrix is a `(2 ; n₁, ..., nₘ)` circulant block diagonal matrix
(`Papers.arxiv_2204_08942.circulantBlockDiag`) with `m ≥ 1` blocks of sizes `nᵢ ≥ 2`, and each
canonical `2`-regular circulant block `D_{n, n - 2}` (`n ≥ 2`) has a single block.

## Main declarations

- `Papers.arxiv_2204_08942.HasSingleBlock`: impossibility of permuting rows and columns of `M`
  into two nonempty square diagonal blocks `Matrix.fromBlocks B₁ 0 0 B₂`, with
  `Papers.arxiv_2204_08942.hasSingleBlock_def`,
  `Papers.arxiv_2204_08942.HasSingleBlock.submatrix_equiv`,
  `Papers.arxiv_2204_08942.hasSingleBlock_submatrix_equiv`, and
  `Papers.arxiv_2204_08942.hasSingleBlock_circulantZeros_sub_two`.
- `Papers.arxiv_2204_08942.exists_fin_submatrix_equiv_circulantBlockDiag_two`: every nonempty
  `d × d` `2`-regular `{0, 1}`-matrix (`1 ≠ 0`) is permutation-equivalent to
  `circulantBlockDiag R (fun _ ↦ 2) n` with `0 < m`, `∀ i, 2 ≤ n i`, and `∑ i, n i = d`.
- `Papers.arxiv_2204_08942.exists_submatrix_equiv_circulantBlockDiag_two`: general finite
  nonempty characterization of `2`-regular `{0, 1}`-matrices up to row and column equivalences.
- `Papers.arxiv_2204_08942.twoRegular_fin6_rat_witness`: concrete non-vacuity witness verifying
  `HasSingleBlock` on `circulantZeros ℚ 3 1` and the two-block `(3, 3)` decomposition on an
  asymmetrically permuted `6 × 6` `2`-regular matrix over `ℚ`.

## Source correspondence

- `circulant_block.tex` (`arXiv:2204.08942v2`):
  - Lemma 2.7 (`circulant_block.tex:404-423`): `Papers.arxiv_2204_08942.HasSingleBlock`,
    `Papers.arxiv_2204_08942.hasSingleBlock_circulantZeros_sub_two`,
    `Papers.arxiv_2204_08942.exists_fin_submatrix_equiv_circulantBlockDiag_two`,
    `Papers.arxiv_2204_08942.exists_submatrix_equiv_circulantBlockDiag_two`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_08942

open Matrix
open scoped BigOperators

/-! ### Single-block matrices and irreducibility of `2`-regular circulant blocks -/

section SingleBlock

/-- A matrix `M : Matrix α β R` has a single block if no row and column equivalences
`e₁ : Fin n₁ ⊕ Fin n₂ ≃ α`, `e₂ : Fin n₁ ⊕ Fin n₂ ≃ β` with `0 < n₁` and `0 < n₂` decompose `M`
into two square diagonal blocks `Matrix.fromBlocks B₁ 0 0 B₂` with zeros off the block diagonal. -/
@[nolint defsWithUnderscore]
def HasSingleBlock {α β R : Type*} [Zero R] (M : Matrix α β R) : Prop :=
  ¬ ∃ (n₁ n₂ : ℕ) (B₁ : Matrix (Fin n₁) (Fin n₁) R) (B₂ : Matrix (Fin n₂) (Fin n₂) R)
    (e₁ : Fin n₁ ⊕ Fin n₂ ≃ α) (e₂ : Fin n₁ ⊕ Fin n₂ ≃ β),
    0 < n₁ ∧ 0 < n₂ ∧ M.submatrix e₁ e₂ = Matrix.fromBlocks B₁ 0 0 B₂

theorem hasSingleBlock_def {α β R : Type*} [Zero R] (M : Matrix α β R) :
    HasSingleBlock M ↔
      ¬ ∃ (n₁ n₂ : ℕ) (B₁ : Matrix (Fin n₁) (Fin n₁) R) (B₂ : Matrix (Fin n₂) (Fin n₂) R)
        (e₁ : Fin n₁ ⊕ Fin n₂ ≃ α) (e₂ : Fin n₁ ⊕ Fin n₂ ≃ β),
        0 < n₁ ∧ 0 < n₂ ∧ M.submatrix e₁ e₂ = Matrix.fromBlocks B₁ 0 0 B₂ :=
  Iff.rfl

/-- The single-block property is preserved under reindexing rows and columns by equivalences. -/
theorem HasSingleBlock.submatrix_equiv {α β α' β' R : Type*} [Zero R]
    {M : Matrix α β R} (hM : HasSingleBlock M) (e₁ : α' ≃ α) (e₂ : β' ≃ β) :
    HasSingleBlock (M.submatrix e₁ e₂) := by
  rw [hasSingleBlock_def] at hM ⊢
  rintro ⟨n₁, n₂, B₁, B₂, f₁, f₂, hn₁, hn₂, hsub⟩
  refine hM ⟨n₁, n₂, B₁, B₂, f₁.trans e₁, f₂.trans e₂, hn₁, hn₂, ?_⟩
  simpa only [submatrix_submatrix, Equiv.coe_trans] using hsub

@[simp]
theorem hasSingleBlock_submatrix_equiv {α β α' β' R : Type*} [Zero R]
    (M : Matrix α β R) (e₁ : α' ≃ α) (e₂ : β' ≃ β) :
    HasSingleBlock (M.submatrix e₁ e₂) ↔ HasSingleBlock M :=
  ⟨fun h ↦ by
    have h' := h.submatrix_equiv e₁.symm e₂.symm
    simpa only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using h',
   fun h ↦ h.submatrix_equiv e₁ e₂⟩

/-- Every `2`-regular circulant `{0, 1}`-block `circulantZeros R n (n - 2)` with `2 ≤ n` and
`1 ≠ 0` in `R` has a single block. -/
theorem hasSingleBlock_circulantZeros_sub_two {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {n : ℕ} (hn : 2 ≤ n) :
    HasSingleBlock (circulantZeros R n (n - 2)) := by
  rw [hasSingleBlock_def]
  rintro ⟨n₁, n₂, B₁, B₂, e₁, e₂, hn₁, hn₂, hsub⟩
  have : NeZero n := ⟨by omega⟩
  have hD_diag : ∀ r : Fin n, circulantZeros R n (n - 2) r r = 1 := fun r ↦ by
    rw [circulantZeros_sub_apply R hn, sub_self, Fin.val_zero, ite_eq_left (by decide)]
  have hD_next : ∀ r : Fin n, circulantZeros R n (n - 2) r (r + 1) = 1 := fun r ↦ by
    have h1 : ((r + 1 - r : Fin n) : ℕ) < 2 := by
      rw [add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      decide
    rw [circulantZeros_sub_apply R hn, ite_eq_left h1]
  have h_inl_inr : ∀ (x : Fin n₁) (y : Fin n₂),
      circulantZeros R n (n - 2) (e₁ (Sum.inl x)) (e₂ (Sum.inr y)) = 0 := fun x y ↦ by
    have h := congrFun (congrFun hsub (Sum.inl x)) (Sum.inr y)
    rw [submatrix_apply, fromBlocks_apply₁₂] at h
    exact h
  have h_inr_inl : ∀ (y : Fin n₂) (x : Fin n₁),
      circulantZeros R n (n - 2) (e₁ (Sum.inr y)) (e₂ (Sum.inl x)) = 0 := fun y x ↦ by
    have h := congrFun (congrFun hsub (Sum.inr y)) (Sum.inl x)
    rw [submatrix_apply, fromBlocks_apply₂₁] at h
    exact h
  have hstep : ∀ r : Fin n,
      (∃ x : Fin n₁, e₁ (Sum.inl x) = r) → ∃ x' : Fin n₁, e₁ (Sum.inl x') = r + 1 := by
    rintro r ⟨x, hx⟩
    have hz_ex : ∃ z : Fin n₁, e₂ (Sum.inl z) = r + 1 := by
      rcases h2 : e₂.symm (r + 1) with z | y
      · exact ⟨z, by rw [← h2, e₂.apply_symm_apply]⟩
      · exfalso
        have hy : e₂ (Sum.inr y) = r + 1 := by rw [← h2, e₂.apply_symm_apply]
        have h0 := h_inl_inr x y
        rw [hx, hy, hD_next r] at h0
        exact one_ne_zero h0
    obtain ⟨z, hz⟩ := hz_ex
    rcases h1 : e₁.symm (r + 1) with x' | y
    · exact ⟨x', by rw [← h1, e₁.apply_symm_apply]⟩
    · exfalso
      have hy : e₁ (Sum.inr y) = r + 1 := by rw [← h1, e₁.apply_symm_apply]
      have h0 := h_inr_inl y z
      rw [hy, hz, hD_diag (r + 1)] at h0
      exact one_ne_zero h0
  let r₀ : Fin n := e₁ (Sum.inl ⟨0, hn₁⟩)
  have hreach : ∀ m : ℕ, ∃ x : Fin n₁, e₁ (Sum.inl x) = r₀ + m • (1 : Fin n) := by
    intro m
    induction m with
    | zero => simpa using ⟨⟨0, hn₁⟩, rfl⟩
    | succ m ih =>
      rw [succ_nsmul, ← add_assoc]
      exact hstep (r₀ + m • (1 : Fin n)) ih
  let s : Fin n := e₁ (Sum.inr ⟨0, hn₂⟩)
  obtain ⟨x, hx⟩ := hreach (s - r₀).1
  have hval_nsmul : ∀ m : ℕ, (m • (1 : Fin n)).1 = m % n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [succ_nsmul, Fin.val_add, ih, Fin.val_one', Nat.mod_add_mod,
        Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hnsmul : (s - r₀).1 • (1 : Fin n) = s - r₀ :=
    Fin.ext ((hval_nsmul (s - r₀).1).trans (Nat.mod_eq_of_lt (s - r₀).isLt))
  rw [hnsmul, add_sub_cancel] at hx
  exact Sum.inl_ne_inr (e₁.injective hx)

end SingleBlock

/-! ### Breuer's characterization of `2`-regular `{0, 1}`-matrices -/

section TwoRegularCharacterization

private lemma exists_row_ones_pair {α β R : Type*} [Zero R] [One R]
    {M : Matrix α β R} (hM : M.IsZeroOneRegular 2) (r : α) :
    ∃ c₀ c₁ : β, c₀ ≠ c₁ ∧ {c : β | M r c = 1} = {c₀, c₁} :=
  Set.ncard_eq_two.mp (hM.ncard_row r)

private lemma exists_other_col_one {α β R : Type*} [Zero R] [One R]
    {M : Matrix α β R} (hM : M.IsZeroOneRegular 2) {r : α} {c₀ : β} (h0 : M r c₀ = 1) :
    ∃ c₁ : β, c₁ ≠ c₀ ∧ {c : β | M r c = 1} = {c₀, c₁} := by
  obtain ⟨x, y, hxy, hset⟩ := exists_row_ones_pair hM r
  have hc₀ : c₀ ∈ ({x, y} : Set β) := hset ▸ h0
  rcases hc₀ with hcx | hcy
  · subst hcx
    exact ⟨y, hxy.symm, hset⟩
  · subst hcy
    exact ⟨x, hxy, hset.trans (Set.pair_comm x c₀)⟩

private lemma exists_other_row_one {α β R : Type*} [Zero R] [One R]
    {M : Matrix α β R} (hM : M.IsZeroOneRegular 2) {r₀ : α} {c : β} (h0 : M r₀ c = 1) :
    ∃ r₁ : α, r₁ ≠ r₀ ∧ {r : α | M r c = 1} = {r₀, r₁} :=
  exists_other_col_one hM.transpose h0

private lemma exists_alternating_walk {R : Type*} [Zero R] [One R]
    {d : ℕ} (hd : 2 ≤ d) {M : Matrix (Fin d) (Fin d) R} (hM : M.IsZeroOneRegular 2) :
    ∃ u v : ℕ → Fin d,
      (∀ k, v k ≠ v (k + 1)) ∧
      (∀ k, u (k + 1) ≠ u k) ∧
      (∀ k, {c : Fin d | M (u k) c = 1} = {v k, v (k + 1)}) ∧
      (∀ k, {r : Fin d | M r (v (k + 1)) = 1} = {u k, u (k + 1)}) := by
  let u₀ : Fin d := ⟨0, by omega⟩
  obtain ⟨v₀, v₁, hv01, hrow0⟩ := exists_row_ones_pair hM u₀
  let State :=
    {x : Fin d × Fin d × Fin d // x.2.1 ≠ x.2.2 ∧ {c : Fin d | M x.1 c = 1} = {x.2.1, x.2.2}}
  have hstep : ∀ s : State, ∃ u' v' : Fin d,
      u' ≠ s.1.1 ∧ {r : Fin d | M r s.1.2.2 = 1} = {s.1.1, u'} ∧
      s.1.2.2 ≠ v' ∧ {c : Fin d | M u' c = 1} = {s.1.2.2, v'} := by
    intro s
    have h1 : M s.1.1 s.1.2.2 = 1 := by
      change s.1.2.2 ∈ {c : Fin d | M s.1.1 c = 1}
      rw [s.2.2]
      exact Or.inr rfl
    obtain ⟨u', hu'_ne, hu'_eq⟩ := exists_other_row_one hM h1
    have h2 : M u' s.1.2.2 = 1 := by
      change u' ∈ {r : Fin d | M r s.1.2.2 = 1}
      rw [hu'_eq]
      exact Or.inr rfl
    obtain ⟨v', hv'_ne, hv'_eq⟩ := exists_other_col_one hM h2
    exact ⟨u', v', hu'_ne, hu'_eq, hv'_ne.symm, hv'_eq⟩
  choose uNext vNext huNext_ne huNext_col hvNext_ne hvNext_row using hstep
  let q : ℕ → State := fun k ↦ Nat.rec ⟨(u₀, v₀, v₁), hv01, hrow0⟩
    (fun _ s ↦ ⟨(uNext s, s.1.2.2, vNext s), hvNext_ne s, hvNext_row s⟩) k
  exact ⟨fun k ↦ (q k).1.1, fun k ↦ (q k).1.2.1, fun k ↦ (q k).2.1,
    fun k ↦ huNext_ne (q k), fun k ↦ (q k).2.2, fun k ↦ huNext_col (q k)⟩

private lemma fin_sub_val_lt_two_iff {t : ℕ} (ht2 : 2 ≤ t) [NeZero t] (i j : Fin t) :
    ((j - i : Fin t) : ℕ) < 2 ↔ j = i ∨ j = i + 1 := by
  constructor
  · intro hlt
    rcases (by omega : (j - i : Fin t).1 = 0 ∨ (j - i : Fin t).1 = 1) with h0 | h1
    · exact Or.inl (sub_eq_zero.mp (Fin.ext h0))
    · have h1_eq : j - i = 1 := Fin.ext (by rw [h1, Fin.val_one', Nat.mod_eq_of_lt ht2])
      exact Or.inr (by rw [eq_add_of_sub_eq h1_eq, add_comm])
  · rintro (rfl | rfl)
    · simp
    · rw [add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt ht2]
      decide

private lemma exists_cycle_embeddings {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {d : ℕ} (hd : 2 ≤ d) {M : Matrix (Fin d) (Fin d) R} (hM : M.IsZeroOneRegular 2) :
    ∃ (t : ℕ) (f₁ f₂ : Fin t ↪ Fin d),
      2 ≤ t ∧ t ≤ d ∧
      M.submatrix f₁ f₂ = circulantZeros R t (t - 2) ∧
      (∀ (k : Fin t) (c : Fin d), c ∉ Set.range f₂ → M (f₁ k) c = 0) ∧
      (∀ (r : Fin d) (k : Fin t), r ∉ Set.range f₁ → M r (f₂ k) = 0) := by
  classical
  obtain ⟨u, v, hv_ne, hu_ne, hrow_eq, hcol_eq⟩ := exists_alternating_walk hd hM
  have hlt_card : Fintype.card (Fin d) < Fintype.card (Fin (d + 1)) := by simp
  obtain ⟨i₀, j₀, hij₀, hvij₀⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (d + 1) ↦ v i.1) hlt_card
  have hex_bdd : ∃ m ≤ d, ∃ s < m, v m = v s := by
    rcases lt_trichotomy i₀.1 j₀.1 with hlt | heq | hgt
    · exact ⟨j₀.1, Nat.lt_succ_iff.mp j₀.isLt, i₀.1, hlt, hvij₀.symm⟩
    · exact absurd (Fin.ext heq) hij₀
    · exact ⟨i₀.1, Nat.lt_succ_iff.mp i₀.isLt, j₀.1, hgt, hvij₀⟩
  obtain ⟨m₀, hm₀_le, hm₀_spec⟩ := hex_bdd
  have hex : ∃ m, ∃ s < m, v m = v s := ⟨m₀, hm₀_spec⟩
  let t : ℕ := Nat.find hex
  have ht_spec : ∃ s < t, v t = v s := Nat.find_spec hex
  have ht_min : ∀ m < t, ∀ s < m, v m ≠ v s :=
    fun m hm s hs h ↦ Nat.find_min hex hm ⟨s, hs, h⟩
  have ht_le_d : t ≤ d := (Nat.find_min' hex hm₀_spec).trans hm₀_le
  have ht2 : 2 ≤ t := by
    obtain ⟨s, hst, hvts⟩ := ht_spec
    rcases t with _ | _ | t'
    · omega
    · have hs0 : s = 0 := by omega
      subst hs0
      exact absurd hvts.symm (hv_ne 0)
    · omega
  have hv_inj : ∀ ⦃a b : ℕ⦄, a < t → b < t → v a = v b → a = b := by
    intro a b ha hb hab
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact absurd hab.symm (ht_min b hb a hlt)
    · exact heq
    · exact absurd hab (ht_min a ha b hgt)
  have hu_lt : ∀ ⦃a b : ℕ⦄, a < b → b < t → u a ≠ u b := by
    intro a b hab hbt huab
    have hvb : v b ∈ ({v a, v (a + 1)} : Set (Fin d)) := by
      rw [← hrow_eq a, huab, hrow_eq b]
      exact Or.inl rfl
    rcases hvb with h1 | h2
    · exact ht_min b hbt a hab h1
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hab) with rfl | hlt
      · exact hu_ne a huab.symm
      · exact ht_min b hbt (a + 1) hlt h2
  have hu_inj : ∀ ⦃a b : ℕ⦄, a < t → b < t → u a = u b → a = b := by
    intro a b ha hb hab
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact absurd hab (hu_lt hlt hb)
    · exact heq
    · exact absurd hab.symm (hu_lt hgt ha)
  have hvt : v t = v 0 := by
    obtain ⟨s, hst, hvts⟩ := ht_spec
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · exact hvts
    · exfalso
      set t' : ℕ := t - 1
      have ht_eq : t' + 1 = t := by omega
      rcases eq_or_lt_of_le (show s ≤ t' by omega) with rfl | hslt
      · rw [← ht_eq] at hvts
        exact hv_ne t' hvts.symm
      · set m : ℕ := s - 1
        have hs_eq : m + 1 = s := by omega
        have h1 : M (u t') (v (m + 1)) = 1 := by
          rw [hs_eq, ← hvts]
          change v t ∈ {c : Fin d | M (u t') c = 1}
          rw [hrow_eq t', ht_eq]
          exact Or.inr rfl
        have hmem : u t' ∈ ({u m, u (m + 1)} : Set (Fin d)) := hcol_eq m ▸ h1
        rcases hmem with heq1 | heq2
        · have := hu_inj (by omega) (by omega) heq1
          omega
        · have := hu_inj (by omega) (by omega) heq2
          omega
  have hut : u t = u 0 := by
    set t' : ℕ := t - 1
    have ht_eq : t' + 1 = t := by omega
    have h0 : M (u 0) (v (t' + 1)) = 1 := by
      rw [ht_eq, hvt]
      change v 0 ∈ {c : Fin d | M (u 0) c = 1}
      rw [hrow_eq 0]
      exact Or.inl rfl
    have hmem : u 0 ∈ ({u t', u (t' + 1)} : Set (Fin d)) := hcol_eq t' ▸ h0
    rcases hmem with heq1 | heq2
    · exfalso
      have := hu_inj (by omega) (by omega) heq1
      omega
    · rw [← ht_eq]
      exact heq2.symm
  let f₁ : Fin t ↪ Fin d := ⟨fun k ↦ u k.1, fun i j h ↦ Fin.ext (hu_inj i.isLt j.isLt h)⟩
  let f₂ : Fin t ↪ Fin d := ⟨fun k ↦ v k.1, fun i j h ↦ Fin.ext (hv_inj i.isLt j.isLt h)⟩
  have : NeZero t := ⟨by omega⟩
  have hf₂_succ : ∀ k : Fin t, v (k.1 + 1) = f₂ (k + 1) := by
    intro k
    have hk_le : k.1 + 1 ≤ t := by omega
    rcases eq_or_lt_of_le hk_le with hkeq | hklt
    · have hk1 : k + 1 = 0 := by
        ext
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt ht2, hkeq, Nat.mod_self, Fin.val_zero]
      change v (k.1 + 1) = v (k + 1).1
      rw [hkeq, hk1, Fin.val_zero]
      exact hvt
    · have hk1 : (k + 1 : Fin t).1 = k.1 + 1 := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt ht2, Nat.mod_eq_of_lt hklt]
      change v (k.1 + 1) = v (k + 1).1
      rw [hk1]
  have hrow_f : ∀ k : Fin t, {c : Fin d | M (f₁ k) c = 1} = {f₂ k, f₂ (k + 1)} := by
    intro k
    change {c : Fin d | M (u k.1) c = 1} = {v k.1, f₂ (k + 1)}
    rw [← hf₂_succ k, hrow_eq k.1]
  refine ⟨t, f₁, f₂, ht2, ht_le_d, ?_, ?_, ?_⟩
  · ext i j
    rw [submatrix_apply, circulantZeros_sub_apply R ht2]
    by_cases hij : j = i ∨ j = i + 1
    · rw [ite_eq_left ((fin_sub_val_lt_two_iff ht2 i j).mpr hij)]
      change f₂ j ∈ {c : Fin d | M (f₁ i) c = 1}
      rw [hrow_f i]
      exact hij.imp (congrArg f₂) (congrArg f₂)
    · rw [ite_eq_right (fun h ↦ hij ((fin_sub_val_lt_two_iff ht2 i j).mp h))]
      refine (hM.isZeroOne.eq_zero_iff_ne_one _ _).mpr fun h1 ↦ hij ?_
      have hmem : f₂ j ∈ ({f₂ i, f₂ (i + 1)} : Set (Fin d)) := hrow_f i ▸ h1
      exact hmem.imp (fun h ↦ f₂.injective h) (fun h ↦ f₂.injective h)
  · intro k c hc_not
    refine (hM.isZeroOne.eq_zero_iff_ne_one _ _).mpr fun h1 ↦ ?_
    have hc : c ∈ ({f₂ k, f₂ (k + 1)} : Set (Fin d)) := hrow_f k ▸ h1
    rcases hc with rfl | rfl <;> exact hc_not ⟨_, rfl⟩
  · intro r k hr_not
    refine (hM.isZeroOne.eq_zero_iff_ne_one _ _).mpr fun h1 ↦ ?_
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hk_pos
    · set t' : ℕ := t - 1
      have ht_eq : t' + 1 = t := by omega
      have hfk : f₂ k = v (t' + 1) := by
        change v k.1 = v (t' + 1)
        rw [hk0, ht_eq, hvt]
      rw [hfk] at h1
      have hmem : r ∈ ({u t', u (t' + 1)} : Set (Fin d)) := hcol_eq t' ▸ h1
      rcases hmem with rfl | rfl
      · exact hr_not ⟨⟨t', by omega⟩, rfl⟩
      · rw [ht_eq, hut] at hr_not
        exact hr_not ⟨⟨0, by omega⟩, rfl⟩
    · set m : ℕ := k.1 - 1
      have hk_eq : m + 1 = k.1 := by omega
      have hfk : f₂ k = v (m + 1) := congrArg v hk_eq.symm
      rw [hfk] at h1
      have hmem : r ∈ ({u m, u (m + 1)} : Set (Fin d)) := hcol_eq m ▸ h1
      rcases hmem with rfl | rfl
      · exact hr_not ⟨⟨m, by omega⟩, rfl⟩
      · rw [hk_eq] at hr_not
        exact hr_not ⟨k, rfl⟩

private lemma exists_sum_equiv_of_embedding {t d : ℕ} (htd : t ≤ d) (f : Fin t ↪ Fin d) :
    ∃ e : Fin t ⊕ Fin (d - t) ≃ Fin d,
      (∀ k : Fin t, e (Sum.inl k) = f k) ∧
      (∀ x : Fin (d - t), e (Sum.inr x) ∉ Set.range f) := by
  let U : Finset (Fin d) := Finset.univ.image f
  let Uc : Finset (Fin d) := Uᶜ
  have hU_card : Uc.card = d - t := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ f.injective,
      Finset.card_fin]
  let φ : Fin (d - t) ≃ Uc := (Uc.equivFin.trans (finCongr hU_card)).symm
  let g : Fin t ⊕ Fin (d - t) → Fin d := Sum.elim f fun x ↦ (φ x).1
  have hg_inj : Function.Injective g := by
    rintro (i | x) (j | y) h <;> dsimp only [g, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (f.injective h)
    · exfalso
      exact (Finset.mem_compl.mp (φ y).2) (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
    · exfalso
      exact (Finset.mem_compl.mp (φ x).2) (h.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ j))
    · exact congrArg Sum.inr (φ.injective (Subtype.ext h))
  refine ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hg_inj, by simp [Nat.add_sub_of_le htd]⟩), fun k ↦ rfl, fun x ⟨k, hk⟩ ↦ ?_⟩
  change f k = (φ x).1 at hk
  exact (Finset.mem_compl.mp (φ x).2) (hk ▸ Finset.mem_image_of_mem f (Finset.mem_univ k))

private lemma exists_cycle_fromBlocks {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {d : ℕ} (hd : 2 ≤ d) {M : Matrix (Fin d) (Fin d) R} (hM : M.IsZeroOneRegular 2) :
    ∃ (t : ℕ) (M₂ : Matrix (Fin (d - t)) (Fin (d - t)) R)
      (e₁ e₂ : Fin t ⊕ Fin (d - t) ≃ Fin d),
      2 ≤ t ∧ t ≤ d ∧
      M.submatrix e₁ e₂ = Matrix.fromBlocks (circulantZeros R t (t - 2)) 0 0 M₂ := by
  obtain ⟨t, f₁, f₂, ht2, htd, hsub, hrow0, hcol0⟩ := exists_cycle_embeddings hd hM
  obtain ⟨e₁, he₁_inl, he₁_inr⟩ := exists_sum_equiv_of_embedding htd f₁
  obtain ⟨e₂, he₂_inl, he₂_inr⟩ := exists_sum_equiv_of_embedding htd f₂
  refine ⟨t, M.submatrix (fun x ↦ e₁ (Sum.inr x)) (fun y ↦ e₂ (Sum.inr y)),
    e₁, e₂, ht2, htd, ?_⟩
  ext (i | x) (j | y)
  · rw [submatrix_apply, he₁_inl, he₂_inl, fromBlocks_apply₁₁, ← hsub, submatrix_apply]
  · rw [submatrix_apply, he₁_inl, fromBlocks_apply₁₂]
    exact hrow0 i _ (he₂_inr y)
  · rw [submatrix_apply, he₂_inl, fromBlocks_apply₂₁]
    exact hcol0 _ j (he₁_inr x)
  · rfl

private lemma isZeroOneRegular_fromBlocks_snd {α₁ β₁ α₂ β₂ R : Type*}
    [Zero R] [One R] [NeZero (1 : R)]
    {B₁ : Matrix α₁ β₁ R} {B₂ : Matrix α₂ β₂ R} {k : ℕ}
    (h : (Matrix.fromBlocks B₁ 0 0 B₂).IsZeroOneRegular k) :
    B₂.IsZeroOneRegular k := by
  rw [isZeroOneRegular_def]
  refine ⟨fun x y ↦ h.isZeroOne (Sum.inr x) (Sum.inr y), fun x ↦ ?_, fun y ↦ ?_⟩
  · have hset : {y : β₁ ⊕ β₂ | Matrix.fromBlocks B₁ 0 0 B₂ (Sum.inr x) y = 1} =
        Sum.inr '' {y : β₂ | B₂ x y = 1} := by
      ext (y₁ | y₂)
      · simp [one_ne_zero.symm]
      · simp
    rw [← Set.ncard_image_of_injective _ Sum.inr_injective, ← hset]
    exact h.ncard_row (Sum.inr x)
  · have hset : {x : α₁ ⊕ α₂ | Matrix.fromBlocks B₁ 0 0 B₂ x (Sum.inr y) = 1} =
        Sum.inr '' {x : α₂ | B₂ x y = 1} := by
      ext (x₁ | x₂)
      · simp [one_ne_zero.symm]
      · simp
    rw [← Set.ncard_image_of_injective _ Sum.inr_injective, ← hset]
    exact h.ncard_col (Sum.inr y)

private lemma circulantZeros_cast {R : Type*} [Zero R] [One R] {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (k₁ k₂ : ℕ) (hk : k₁ = k₂) (r c : Fin n₁) :
    circulantZeros R n₂ k₂ (r.cast hn) (c.cast hn) = circulantZeros R n₁ k₁ r c := by
  subst hn; subst hk; rfl

private lemma exists_cons_circulantBlockDiag {R : Type*} [Zero R] [One R]
    (t : ℕ) {m' : ℕ} (n' : Fin m' → ℕ) :
    ∃ (n : Fin (m' + 1) → ℕ)
      (ψ : (Σ i : Fin (m' + 1), Fin (n i)) ≃ Fin t ⊕ Σ i : Fin m', Fin (n' i)),
      (2 ≤ t → (∀ j, 2 ≤ n' j) → ∀ i, 2 ≤ n i) ∧
      ∑ i, n i = t + ∑ j, n' j ∧
      (Matrix.fromBlocks (circulantZeros R t (t - 2)) 0 0
        (circulantBlockDiag R (fun _ ↦ 2) n')).submatrix ψ ψ =
        circulantBlockDiag R (fun _ ↦ 2) n := by
  let n : Fin (m' + 1) → ℕ := Fin.cons t n'
  have hn0 : n 0 = t := rfl
  have hns : ∀ j : Fin m', n j.succ = n' j := fun _ ↦ rfl
  have hn_pred : ∀ (i : Fin (m' + 1)) (hi : i ≠ 0), n i = n' (i.pred hi) := fun i hi ↦ by
    conv_lhs => rw [← Fin.succ_pred i hi]
    exact hns (i.pred hi)
  let ψ : (Σ i : Fin (m' + 1), Fin (n i)) ≃ Fin t ⊕ Σ i : Fin m', Fin (n' i) :=
    { toFun := fun ⟨i, r⟩ ↦
        if hi : i = 0 then Sum.inl (r.cast (hi ▸ hn0))
        else Sum.inr ⟨i.pred hi, r.cast (hn_pred i hi)⟩
      invFun := Sum.elim
        (fun r₀ ↦ ⟨0, r₀.cast hn0.symm⟩)
        (fun ⟨j, r'⟩ ↦ ⟨j.succ, r'.cast (hns j).symm⟩)
      left_inv := fun ⟨i, r⟩ ↦ by
        dsimp only
        by_cases hi : i = 0
        · subst hi
          rw [dite_eq_left rfl]
          exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
        · rw [dite_eq_right hi]
          refine Sigma.ext (Fin.succ_pred i hi) ?_
          exact (Fin.heq_ext_iff (congrArg n (Fin.succ_pred i hi))).mpr rfl
      right_inv := fun s ↦ by
        rcases s with r₀ | ⟨j, r'⟩
        · dsimp only [Sum.elim_inl]
          rw [dite_eq_left rfl]
          exact congrArg Sum.inl (Fin.ext rfl)
        · dsimp only [Sum.elim_inr]
          rw [dite_eq_right (Fin.succ_ne_zero j)]
          refine congrArg Sum.inr (Sigma.ext (Fin.pred_succ j (h := Fin.succ_ne_zero j)) ?_)
          exact (Fin.heq_ext_iff
            (congrArg n' (Fin.pred_succ j (h := Fin.succ_ne_zero j)))).mpr rfl }
  refine ⟨n, ψ, fun ht2 hn'2 i ↦ Fin.cases ht2 hn'2 i,
    by rw [Fin.sum_univ_succ]; simp [n, hn0, hns], ?_⟩
  ext ⟨i, r⟩ ⟨j, c⟩
  rw [submatrix_apply]
  have hψ0 : ∀ u : Fin (n 0), ψ ⟨0, u⟩ = Sum.inl (u.cast hn0) := fun u ↦ by
    dsimp only [ψ, Equiv.coe_fn_mk]
    rw [dite_eq_left rfl]
  have hψne : ∀ (k : Fin (m' + 1)) (hk : k ≠ 0) (u : Fin (n k)),
      ψ ⟨k, u⟩ = Sum.inr ⟨k.pred hk, u.cast (hn_pred k hk)⟩ := fun k hk u ↦ by
    dsimp only [ψ, Equiv.coe_fn_mk]
    rw [dite_eq_right hk]
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi; subst hj
    rw [circulantBlockDiag_apply_eq, hψ0 r, hψ0 c, fromBlocks_apply₁₁]
    exact circulantZeros_cast hn0 (n 0 - 2) (t - 2) (by rw [hn0]) r c
  · subst hi
    rw [circulantBlockDiag_apply_ne r c (Ne.symm hj), hψ0 r, hψne j hj c, fromBlocks_apply₁₂]
    rfl
  · subst hj
    rw [circulantBlockDiag_apply_ne r c hi, hψne i hi r, hψ0 c, fromBlocks_apply₂₁]
    rfl
  · rw [hψne i hi r, hψne j hj c, fromBlocks_apply₂₂]
    by_cases hij : i = j
    · subst hij
      rw [circulantBlockDiag_apply_eq, circulantBlockDiag_apply_eq]
      exact circulantZeros_cast (hn_pred i hi) (n i - 2) (n' (i.pred hi) - 2)
        (by rw [hn_pred i hi]) r c
    · have hpred_ne : i.pred hi ≠ j.pred hj := fun h ↦
        hij (by rw [← Fin.succ_pred i hi, ← Fin.succ_pred j hj, h])
      rw [circulantBlockDiag_apply_ne _ _ hpred_ne, circulantBlockDiag_apply_ne r c hij]

/-- **Breuer's characterization of `2`-regular `{0, 1}`-matrices (`Fin d` square form)**: when
`1 ≠ 0` in `R` and `0 < d`, every `2`-regular `{0, 1}`-matrix `M : Matrix (Fin d) (Fin d) R` is
equal, up to row and column equivalences `e₁, e₂ : (Σ i : Fin m, Fin (n i)) ≃ Fin d`, to a
`(2 ; n₁, ..., nₘ)` circulant block diagonal matrix with `0 < m`, `2 ≤ n i` for all `i`, and
`∑ i, n i = d`. -/
theorem exists_fin_submatrix_equiv_circulantBlockDiag_two
    {R : Type*} [Zero R] [One R] [NeZero (1 : R)] {d : ℕ} (hd : 0 < d)
    {M : Matrix (Fin d) (Fin d) R} (hM : M.IsZeroOneRegular 2) :
    ∃ (m : ℕ) (n : Fin m → ℕ) (e₁ e₂ : (Σ i : Fin m, Fin (n i)) ≃ Fin d),
      0 < m ∧ (∀ i, 2 ≤ n i) ∧ ∑ i : Fin m, n i = d ∧
        M.submatrix e₁ e₂ = circulantBlockDiag R (fun _ ↦ 2) n := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hd2 : 2 ≤ d := by simpa using hM.le_card_right
    obtain ⟨t, M₂, e₁, e₂, ht2, htd, hblocks⟩ := exists_cycle_fromBlocks hd2 hM
    rcases eq_or_lt_of_le htd with rfl | hlt
    · let n : Fin 1 → ℕ := fun _ ↦ t
      let σ : (Σ i : Fin 1, Fin (n i)) ≃ Fin t ⊕ Fin (t - t) :=
        { toFun := fun p ↦ Sum.inl p.2
          invFun := Sum.elim (fun x ↦ ⟨0, x⟩) (fun y ↦ (Nat.sub_self t ▸ y).elim0)
          left_inv := fun ⟨i, x⟩ ↦ by
            obtain rfl : i = 0 := Subsingleton.elim i 0
            rfl
          right_inv := fun s ↦ by
            rcases s with x | y
            · rfl
            · exact (Nat.sub_self t ▸ y).elim0 }
      refine ⟨1, n, σ.trans e₁, σ.trans e₂, Nat.one_pos, fun _ ↦ ht2, by simp [n], ?_⟩
      ext ⟨i, r⟩ ⟨j, c⟩
      obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : j = 0 := Subsingleton.elim j 0
      have hentry := congrFun (congrFun hblocks (Sum.inl r)) (Sum.inl c)
      rw [submatrix_apply, fromBlocks_apply₁₁] at hentry
      change M (e₁ (Sum.inl r)) (e₂ (Sum.inl c)) = circulantBlockDiag R (fun _ ↦ 2) n ⟨0, r⟩ ⟨0, c⟩
      rw [circulantBlockDiag_apply_eq]
      exact hentry
    · have hM_fb : (Matrix.fromBlocks (circulantZeros R t (t - 2)) 0 0 M₂).IsZeroOneRegular 2 :=
        hblocks ▸ (isZeroOneRegular_submatrix_equiv M e₁ e₂ 2).mpr hM
      have hM₂ : M₂.IsZeroOneRegular 2 := isZeroOneRegular_fromBlocks_snd hM_fb
      obtain ⟨m', n', f₁', f₂', _, hn'2, hsum', hM₂_eq⟩ :=
        ih (d - t) (by omega) (by omega) hM₂
      obtain ⟨n, ψ, hn2, hsum_n, hcons⟩ := exists_cons_circulantBlockDiag (R := R) t n'
      let g₁ := (Equiv.refl (Fin t)).sumCongr f₁'
      let g₂ := (Equiv.refl (Fin t)).sumCongr f₂'
      have hmid : (M.submatrix e₁ e₂).submatrix g₁ g₂ =
          Matrix.fromBlocks (circulantZeros R t (t - 2)) 0 0
            (circulantBlockDiag R (fun _ ↦ 2) n') := by
        rw [hblocks, ← hM₂_eq]
        ext (r₀ | r') (c₀ | c') <;> rfl
      refine ⟨m' + 1, n, (ψ.trans g₁).trans e₁, (ψ.trans g₂).trans e₂, Nat.succ_pos m',
        hn2 ht2 hn'2, by omega, ?_⟩
      calc M.submatrix ((ψ.trans g₁).trans e₁) ((ψ.trans g₂).trans e₂)
          = ((M.submatrix e₁ e₂).submatrix g₁ g₂).submatrix ψ ψ := rfl
        _ = circulantBlockDiag R (fun _ ↦ 2) n := by rw [hmid, hcons]

/-- **Breuer's characterization of `2`-regular `{0, 1}`-matrices**: when `1 ≠ 0` in `R` and `α` is
nonempty, every finite `2`-regular `{0, 1}`-matrix `M : Matrix α β R` is equal, up to row and
column equivalences `e₁ : (Σ i : Fin m, Fin (n i)) ≃ α` and `e₂ : (Σ i : Fin m, Fin (n i)) ≃ β`, to
a `(2 ; n₁, ..., nₘ)` circulant block diagonal matrix with `0 < m` and `2 ≤ n i` for all `i`. -/
theorem exists_submatrix_equiv_circulantBlockDiag_two
    {α β R : Type*} [Finite α] [Finite β] [Nonempty α] [Zero R] [One R] [NeZero (1 : R)]
    {M : Matrix α β R} (hM : M.IsZeroOneRegular 2) :
    ∃ (m : ℕ) (n : Fin m → ℕ) (e₁ : (Σ i : Fin m, Fin (n i)) ≃ α)
      (e₂ : (Σ i : Fin m, Fin (n i)) ≃ β),
      0 < m ∧ (∀ i, 2 ≤ n i) ∧
        M.submatrix e₁ e₂ = circulantBlockDiag R (fun _ ↦ 2) n := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  let d : ℕ := Fintype.card α
  have hd : 0 < d := Fintype.card_pos
  have hcard : Fintype.card β = d := (hM.card_eq_of_pos (by decide)).symm
  let φ₁ : Fin d ≃ α := (Fintype.equivFin α).symm
  let φ₂ : Fin d ≃ β := (Fintype.equivFinOfCardEq hcard).symm
  have hM' : (M.submatrix φ₁ φ₂).IsZeroOneRegular 2 :=
    (isZeroOneRegular_submatrix_equiv M φ₁ φ₂ 2).mpr hM
  obtain ⟨m, n, e₁', e₂', hm, hn2, _, hsub⟩ :=
    exists_fin_submatrix_equiv_circulantBlockDiag_two hd hM'
  refine ⟨m, n, e₁'.trans φ₁, e₂'.trans φ₂, hm, hn2, ?_⟩
  simpa only [submatrix_submatrix, Equiv.coe_trans] using hsub

end TwoRegularCharacterization

/-! ### Joint non-vacuity verification -/

section NonVacuity

private def paritySplitSixEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6 where
  toFun := Sum.elim (fun k ↦ ⟨2 * k.1, by omega⟩) (fun k ↦ ⟨2 * k.1 + 1, by omega⟩)
  invFun x := if x.1 % 2 = 0 then Sum.inl ⟨x.1 / 2, by omega⟩ else Sum.inr ⟨x.1 / 2, by omega⟩
  left_inv s := by
    rcases s with k | k <;> fin_cases k <;> rfl
  right_inv x := by
    fin_cases x <;> rfl

/-- Concrete non-vacuity witness over `ℚ`: `circulantZeros ℚ 3 1` has a single block, whereas the
asymmetrically permuted `6 × 6` `{0, 1}`-matrix `M` (`M i j = 1` iff `swap 0 1 j ∈ {i, i + 2}`) is
`2`-regular, does not have a single block, and every decomposition produced by
`exists_fin_submatrix_equiv_circulantBlockDiag_two` decomposes `M` into `m = 2` blocks of sizes
`(3, 3)`. -/
theorem twoRegular_fin6_rat_witness :
    let M : Matrix (Fin 6) (Fin 6) ℚ :=
      Matrix.of fun i j ↦ if Equiv.swap 0 1 j = i ∨ Equiv.swap 0 1 j = i + 2 then 1 else 0
    HasSingleBlock (circulantZeros ℚ 3 1) ∧
      M.IsZeroOneRegular 2 ∧
      ¬ HasSingleBlock M ∧
      ∃ (m : ℕ) (n : Fin m → ℕ) (e₁ e₂ : (Σ i : Fin m, Fin (n i)) ≃ Fin 6),
        0 < m ∧ m = 2 ∧ (∀ i, n i = 3) ∧ ∑ i : Fin m, n i = 6 ∧
          M.submatrix e₁ e₂ = circulantBlockDiag ℚ (fun _ ↦ 2) n := by
  intro M
  have hsingle3 : HasSingleBlock (circulantZeros ℚ 3 1) :=
    hasSingleBlock_circulantZeros_sub_two (R := ℚ) (n := 3) (by decide)
  let τ₁ : Fin 3 ⊕ Fin 3 ≃ Fin 6 := paritySplitSixEquiv
  let τ₂ : Fin 3 ⊕ Fin 3 ≃ Fin 6 := paritySplitSixEquiv.trans (Equiv.swap 0 1)
  have hM_blocks :
      M.submatrix τ₁ τ₂ =
        Matrix.fromBlocks (circulantZeros ℚ 3 1) 0 0 (circulantZeros ℚ 3 1) := by
    ext s₁ s₂
    rcases s₁ with i | i <;> rcases s₂ with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp only [M, τ₁, τ₂, paritySplitSixEquiv, submatrix_apply, of_apply,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        circulantZeros_apply, Equiv.coe_trans, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
        Function.comp_apply] <;>
      decide
  have hnot_single : ¬ HasSingleBlock M := by
    rw [hasSingleBlock_def]
    exact fun h ↦ h ⟨3, 3, circulantZeros ℚ 3 1, circulantZeros ℚ 3 1,
      τ₁, τ₂, by decide, by decide, hM_blocks⟩
  let σ : (Σ _ : Fin 2, Fin 3) ≃ Fin 3 ⊕ Fin 3 :=
    { toFun := fun p ↦ if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
      invFun := Sum.elim (fun k ↦ ⟨0, k⟩) (fun k ↦ ⟨1, k⟩)
      left_inv := fun ⟨b, k⟩ ↦ by fin_cases b <;> rfl
      right_inv := fun s ↦ by rcases s with k | k <;> rfl }
  have hM_diag :
      M.submatrix (σ.trans τ₁) (σ.trans τ₂) =
        circulantBlockDiag ℚ (fun _ : Fin 2 ↦ 2) (fun _ ↦ 3) := by
    ext ⟨b₁, i⟩ ⟨b₂, j⟩
    have h := congrFun (congrFun hM_blocks (σ ⟨b₁, i⟩)) (σ ⟨b₂, j⟩)
    fin_cases b₁ <;> fin_cases b₂ <;>
      simpa [σ, circulantBlockDiag_apply_eq, circulantBlockDiag_apply_ne] using h
  have hM_reg : M.IsZeroOneRegular 2 := by
    rw [← isZeroOneRegular_submatrix_equiv M (σ.trans τ₁) (σ.trans τ₂) 2, hM_diag]
    exact isZeroOneRegular_circulantBlockDiag_const (fun _ ↦ by decide)
  have hM_rank : M.rank = 6 := by
    rw [← rank_submatrix M (σ.trans τ₁) (σ.trans τ₂), hM_diag]
    have hne : ¬ (∑ _ : Fin 2, (3 : ℕ) = 2 ∧
        circulantBlockDiag ℚ (fun _ : Fin 2 ↦ 2) (fun _ ↦ 3) = Matrix.of fun _ _ ↦ 1) :=
      fun h ↦ absurd h.1 (by decide)
    have hval := (rank_circulantBlockDiag_two (K := ℚ) (n := fun _ : Fin 2 ↦ 3)
      (fun _ ↦ by decide) hne).2
    have hsum6 : ∑ _ : Fin 2, (3 : ℕ) = 6 := by decide
    have hev0 : (Finset.univ.filter fun _ : Fin 2 ↦ Even 3).card = 0 := by decide
    omega
  obtain ⟨m, n, e₁, e₂, hm, hn2, hsum, hsub⟩ :=
    exists_fin_submatrix_equiv_circulantBlockDiag_two (by decide) hM_reg
  have hrank_n : (circulantBlockDiag ℚ (fun _ ↦ 2) n).rank = 6 := by
    rw [← hsub, rank_submatrix, hM_rank]
  have hne_n : ¬ (∑ i : Fin m, n i = 2 ∧
      circulantBlockDiag ℚ (fun _ ↦ 2) n = Matrix.of fun _ _ ↦ 1) := by
    rw [hsum]
    exact fun h ↦ absurd h.1 (by decide)
  have hrank_formula := (rank_circulantBlockDiag_two (K := ℚ) hn2 hne_n).2
  rw [hrank_n, hsum] at hrank_formula
  have hev_zero : (Finset.univ.filter fun i : Fin m ↦ Even (n i)).card = 0 := by omega
  have hnot_even : ∀ i : Fin m, ¬ Even (n i) := by
    intro i hi
    have hmem : i ∈ Finset.univ.filter (fun j : Fin m ↦ Even (n j)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hpos : 0 < (Finset.univ.filter fun j : Fin m ↦ Even (n j)).card :=
      Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  have hn3_le : ∀ i : Fin m, 3 ≤ n i := by
    intro i
    have h2 := hn2 i
    have hne2 : n i ≠ 2 := fun h ↦ hnot_even i (h ▸ even_two)
    omega
  have hm_le : 3 * m ≤ 6 := by
    calc 3 * m = ∑ _ : Fin m, 3 := by simp [mul_comm]
      _ ≤ ∑ i : Fin m, n i := Finset.sum_le_sum fun i _ ↦ hn3_le i
      _ = 6 := hsum
  have hm_eq2 : m = 2 := by
    have hm_cand : m = 1 ∨ m = 2 := by omega
    rcases hm_cand with rfl | rfl
    · exfalso
      have hn0 : n 0 = 6 := by simpa using hsum
      exact hnot_even 0 (hn0 ▸ by decide)
    · rfl
  subst hm_eq2
  have hn_eq3 : ∀ i : Fin 2, n i = 3 := by
    have hsum2 : n ⟨0, by decide⟩ + n ⟨1, by decide⟩ = 6 := by
      simpa only [Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one] using hsum
    have h0 := hn3_le ⟨0, by decide⟩
    have h1 := hn3_le ⟨1, by decide⟩
    intro i
    fin_cases i <;> dsimp only <;> omega
  exact ⟨hsingle3, hM_reg, hnot_single, 2, n, e₁, e₂, hm, rfl, hn_eq3, hsum, hsub⟩

end NonVacuity

end Papers.arxiv_2204_08942
