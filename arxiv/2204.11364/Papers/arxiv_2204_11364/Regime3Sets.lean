module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wan, Xin Yao, Hua Sun, Mingyue Ji,
   Giuseppe Caire, "On the Information Theoretic Secure Aggregation With Uncoded Groupwise
   Keys", arXiv:2204.11364, https://arxiv.org/abs/2204.11364, DOI:
   https://doi.org/10.1109/tit.2024.3422087. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11364.Combinatorics
public import Papers.arxiv_2204_11364.Regime3Decodability

/-!
# Regime 3 Active Key Collections (`K - U + 1 < U < K - 1`)

Combinatorial construction, disjointness, and exact cardinality of the three active groupwise key
families $\mathcal{G}_1$, $\mathcal{G}_2$, $\mathcal{G}_3 \subseteq \binom{[K]}{K - U + 1}$ in
Regime 3 (`K - U + 1 < U` and `U < K - 1`) of `arXiv:2204.11364`, Section IV.C.

## Main declarations

- Subblock and pivot: `regime3Block2Init`, `regime3Pivot`, `regime3G2User_strictMono`.
- Family $\mathcal{G}_1$: `regime3G1Set`, `regime3G1`, `card_regime3G1`.
- Family $\mathcal{G}_2$: `regime3G2Set`, `regime3G2`, `card_regime3G2`.
- Family $\mathcal{G}_3$: `Regime3G3Pair`, `regime3G3Set`, `regime3G3`, `card_regime3G3`.
- Combined active collection: `disjoint_regime3G1_regime3G2`, `disjoint_regime3G1_regime3G3`,
  `disjoint_regime3G2_regime3G3`, `regime3ActiveV`, `neededKeyCount_regime3`,
  `card_regime3ActiveV`.

## Source correspondence

- `secure_aggregation_with_groupwise_keys_v7.tex`:
  - Section IV.C (`\label{sub:U>S U<K-1}`, lines 1346–1423): $\mathcal{G}_1$ (`regime3G1`,
    `\eqref{eq:length of G1}`), $\mathcal{G}_2$ (`regime3G2`, `\eqref{eq:length of G2}`),
    $\mathcal{G}_3$ (`regime3G3`, `\eqref{eq:length of G3}`), pairwise disjointness, and total
    active-key count $U + K(2U - K + 1)/2$ (`card_regime3ActiveV`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2204_11364

/-! ### 1. Middle Initial Block, Pivot, and Monotonicity of `regime3G2User` -/

section BlocksAndUsers

/-- Initial segment `[K - U, 2 * (K - U) - 1)` of `regime3Block2` (`[K - U + 1 : 2K - 2U - 1]`
in 1-based notation). -/
def regime3Block2Init (K U : ℕ) : Finset (Fin K) :=
  Finset.univ.filter fun k ↦ K - U ≤ k.1 ∧ k.1 < 2 * (K - U) - 1

/-- Unfolding formula for `regime3Block2Init`. -/
theorem regime3Block2Init_def (K U : ℕ) :
    regime3Block2Init K U = Finset.univ.filter fun k ↦ K - U ≤ k.1 ∧ k.1 < 2 * (K - U) - 1 := by
  rfl

@[simp, grind =]
theorem mem_regime3Block2Init {K U : ℕ} {k : Fin K} :
    k ∈ regime3Block2Init K U ↔ K - U ≤ k.1 ∧ k.1 < 2 * (K - U) - 1 := by
  simp [regime3Block2Init_def]

/-- `regime3Block2Init K U` is a subset of `regime3Block2 K U`. -/
theorem regime3Block2Init_subset_block2 (K U : ℕ) :
    regime3Block2Init K U ⊆ regime3Block2 K U := fun _ hk ↦ by
  have h := mem_regime3Block2Init.mp hk
  exact mem_regime3Block2.mpr ⟨h.1, by omega⟩

/-- Cardinality of `regime3Block2Init K U` equals `K - U - 1` when `2 * (K - U) ≤ K`. -/
theorem card_regime3Block2Init {K U : ℕ} (h2 : 2 * (K - U) ≤ K) :
    (regime3Block2Init K U).card = K - U - 1 :=
  (Finset.card_bij (fun (k : Fin K) (hk : k ∈ regime3Block2Init K U) ↦
      (⟨k.1 - (K - U), by have := mem_regime3Block2Init.mp hk; omega⟩ : Fin (K - U - 1)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ ha _ hb h ↦ by
      have := mem_regime3Block2Init.mp ha; have := mem_regime3Block2Init.mp hb
      have := Fin.mk.inj h; exact Fin.ext (by omega))
    (fun i _ ↦ ⟨⟨i.1 + (K - U), by have := i.isLt; omega⟩,
      mem_regime3Block2Init.mpr ⟨by dsimp; omega, by have := i.isLt; dsimp; omega⟩,
      Fin.ext (by dsimp; omega)⟩)).trans (Fintype.card_fin _)

/-- Pivot user `2 * (K - U) - 1` (`2K - 2U` in 1-based notation), present in every `\mathcal{G}_2`
set and absent from every `\mathcal{G}_3` set. -/
def regime3Pivot {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) : Fin K :=
  ⟨2 * (K - U) - 1, by omega⟩

/-- Unfolding formula for `regime3Pivot`. -/
theorem regime3Pivot_def {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) :
    regime3Pivot hU_gt hUK_lt = ⟨2 * (K - U) - 1, by omega⟩ := by
  rfl

/-- `regime3Pivot` belongs to `regime3Block2 K U`. -/
theorem regime3Pivot_mem_block2 {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) :
    regime3Pivot hU_gt hUK_lt ∈ regime3Block2 K U := by
  rw [mem_regime3Block2, regime3Pivot_def]; dsimp; omega

/-- `regime3Pivot` does not belong to `regime3Block2Init K U`. -/
theorem regime3Pivot_notMem_block2Init {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) :
    regime3Pivot hU_gt hUK_lt ∉ regime3Block2Init K U := by
  rw [mem_regime3Block2Init, regime3Pivot_def]; dsimp; omega

/-- `regime3G2User` is strictly monotone on `Fin U`. -/
theorem regime3G2User_strictMono {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) :
    StrictMono (regime3G2User hU_gt hUK_lt) := fun a b hab ↦ by
  simp only [regime3G2User_def, Fin.lt_def] at hab ⊢
  split_ifs <;> (dsimp; omega)

end BlocksAndUsers

/-! ### 2. Active Key Families `\mathcal{G}_1`, `\mathcal{G}_2`, `\mathcal{G}_3` -/

section KeyFamilies

/-- User subsets in `\mathcal{G}_1`: `Block1 ∪ {c + (K - U)}` for `c : Fin U`. -/
def regime3G1Set {K U : ℕ} (hUK_lt : U < K - 1) (c : Fin U) :
    GroupSubset K (K - U + 1) :=
  let j : Fin K := ⟨c.1 + (K - U), by have := c.isLt; omega⟩
  have hj : j ∉ regime3Block1 K U := by
    rw [mem_regime3Block1]; dsimp [j]; omega
  ⟨insert j (regime3Block1 K U), by
    rw [Finset.card_insert_of_notMem hj, card_regime3Block1 (by omega)]⟩

/-- Unfolding formula for `regime3G1Set`. -/
theorem regime3G1Set_def {K U : ℕ} (hUK_lt : U < K - 1) (c : Fin U) :
    (regime3G1Set hUK_lt c).1 =
      insert (⟨c.1 + (K - U), by have := c.isLt; omega⟩ : Fin K) (regime3Block1 K U) := by
  rfl

/-- Membership characterization for `regime3G1Set`. -/
@[simp] theorem mem_regime3G1Set_iff {K U : ℕ} (hUK_lt : U < K - 1) (c : Fin U) (k : Fin K) :
    k ∈ (regime3G1Set hUK_lt c).1 ↔ k.1 < K - U ∨ k.1 = c.1 + (K - U) := by
  rw [regime3G1Set_def, Finset.mem_insert, mem_regime3Block1, Fin.ext_iff]
  dsimp; tauto

/-- `regime3Block1 K U` is contained in every `regime3G1Set`. -/
theorem regime3Block1_subset_g1Set {K U : ℕ} (hUK_lt : U < K - 1) (c : Fin U) :
    regime3Block1 K U ⊆ (regime3G1Set hUK_lt c).1 := by
  rw [regime3G1Set_def]; exact Finset.subset_insert _ _

/-- `regime3G1Set` is injective in `c : Fin U`. -/
theorem regime3G1Set_injective {K U : ℕ} (hUK_lt : U < K - 1) :
    Function.Injective (regime3G1Set hUK_lt) := fun c₁ c₂ h ↦ by
  let j₁ : Fin K := ⟨c₁.1 + (K - U), by have := c₁.isLt; omega⟩
  have hj₁ : j₁ ∈ (regime3G1Set hUK_lt c₂).1 := by
    rw [← Subtype.ext_iff.mp h, regime3G1Set_def]; exact Finset.mem_insert_self _ _
  rw [regime3G1Set_def, Finset.mem_insert, mem_regime3Block1] at hj₁
  rcases hj₁ with hEq | hbad
  · exact Fin.ext (by have := congrArg Fin.val hEq; dsimp [j₁] at this; omega)
  · exact absurd hbad (by dsimp [j₁]; omega)

/-- Active key family `\mathcal{G}_1` (`U` subsets). -/
def regime3G1 {K U : ℕ} (hUK_lt : U < K - 1) : Finset (GroupSubset K (K - U + 1)) :=
  Finset.univ.image (regime3G1Set hUK_lt)

/-- Unfolding formula for `regime3G1`. -/
theorem regime3G1_def {K U : ℕ} (hUK_lt : U < K - 1) :
    regime3G1 hUK_lt = Finset.univ.image (regime3G1Set hUK_lt) := by
  rfl

/-- Cardinality of `\mathcal{G}_1` equals `U` (`\eqref{eq:length of G1}`). -/
theorem card_regime3G1 {K U : ℕ} (hUK_lt : U < K - 1) :
    (regime3G1 hUK_lt).card = U := by
  rw [regime3G1_def, Finset.card_image_of_injective _ (regime3G1Set_injective hUK_lt),
    Finset.card_univ, Fintype.card_fin]

/-- User subsets in `\mathcal{G}_2`: `Block2 ∪ {regime3G2User c}` for `c : Fin U`. -/
def regime3G2Set {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) (c : Fin U) :
    GroupSubset K (K - U + 1) :=
  ⟨insert (regime3G2User hU_gt hUK_lt c) (regime3Block2 K U), by
    rw [Finset.card_insert_of_notMem (notMem_regime3Block2_regime3G2User hU_gt hUK_lt c),
      card_regime3Block2 (by omega)]⟩

/-- Unfolding formula for `regime3G2Set`. -/
theorem regime3G2Set_def {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) (c : Fin U) :
    (regime3G2Set hU_gt hUK_lt c).1 =
      insert (regime3G2User hU_gt hUK_lt c) (regime3Block2 K U) := by
  rfl

/-- Membership characterization for `regime3G2Set`. -/
@[simp] theorem mem_regime3G2Set_iff {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1)
    (c : Fin U) (k : Fin K) :
    k ∈ (regime3G2Set hU_gt hUK_lt c).1 ↔
      k = regime3G2User hU_gt hUK_lt c ∨ (K - U ≤ k.1 ∧ k.1 < 2 * (K - U)) := by
  rw [regime3G2Set_def, Finset.mem_insert, mem_regime3Block2]

/-- `regime3Block2 K U` is contained in every `regime3G2Set`. -/
theorem regime3Block2_subset_g2Set {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1)
    (c : Fin U) :
    regime3Block2 K U ⊆ (regime3G2Set hU_gt hUK_lt c).1 := by
  rw [regime3G2Set_def]; exact Finset.subset_insert _ _

/-- `regime3G2Set` is injective in `c : Fin U`. -/
theorem regime3G2Set_injective {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) :
    Function.Injective (regime3G2Set hU_gt hUK_lt) := fun c₁ c₂ h ↦ by
  have hmem : regime3G2User hU_gt hUK_lt c₁ ∈ (regime3G2Set hU_gt hUK_lt c₂).1 := by
    rw [← Subtype.ext_iff.mp h, regime3G2Set_def]; exact Finset.mem_insert_self _ _
  rw [regime3G2Set_def, Finset.mem_insert] at hmem
  rcases hmem with hEq | hbad
  · exact regime3G2User_injective hU_gt hUK_lt hEq
  · exact absurd hbad (notMem_regime3Block2_regime3G2User hU_gt hUK_lt c₁)

/-- Active key family `\mathcal{G}_2` (`U` subsets). -/
def regime3G2 {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) :
    Finset (GroupSubset K (K - U + 1)) :=
  Finset.univ.image (regime3G2Set hU_gt hUK_lt)

/-- Unfolding formula for `regime3G2`. -/
theorem regime3G2_def {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) :
    regime3G2 hU_gt hUK_lt = Finset.univ.image (regime3G2Set hU_gt hUK_lt) := by
  rfl

/-- Cardinality of `\mathcal{G}_2` equals `U` (`\eqref{eq:length of G2}`). -/
theorem card_regime3G2 {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) :
    (regime3G2 hU_gt hUK_lt).card = U := by
  rw [regime3G2_def, Finset.card_image_of_injective _ (regime3G2Set_injective hU_gt hUK_lt),
    Finset.card_univ, Fintype.card_fin]

/-- Ordered pairs `(c₁, c₂) : Fin U × Fin U` with `c₁ < c₂` and `K - U ≤ c₂.1` indexing
`\mathcal{G}_3`. -/
abbrev Regime3G3Pair (K U : ℕ) : Type :=
  { p : Fin U × Fin U // p.1 < p.2 ∧ K - U ≤ p.2.1 }

/-- User subsets in `\mathcal{G}_3`: `Block2Init ∪ {regime3G2User p.1, regime3G2User p.2}`. -/
def regime3G3Set {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) (p : Regime3G3Pair K U) :
    GroupSubset K (K - U + 1) :=
  let u₁ := regime3G2User hU_gt hUK_lt p.1.1
  let u₂ := regime3G2User hU_gt hUK_lt p.1.2
  have hu₁_not_B : u₁ ∉ regime3Block2Init K U := fun h ↦
    notMem_regime3Block2_regime3G2User hU_gt hUK_lt p.1.1 (regime3Block2Init_subset_block2 K U h)
  have hu₂_not_B : u₂ ∉ regime3Block2Init K U := fun h ↦
    notMem_regime3Block2_regime3G2User hU_gt hUK_lt p.1.2 (regime3Block2Init_subset_block2 K U h)
  have hu_ne : u₁ ≠ u₂ := (regime3G2User_strictMono hU_gt hUK_lt p.2.1).ne
  ⟨insert u₁ (insert u₂ (regime3Block2Init K U)), by
    rw [Finset.card_insert_of_notMem (by simp [hu_ne, hu₁_not_B]),
      Finset.card_insert_of_notMem hu₂_not_B, card_regime3Block2Init (by omega)]
    omega⟩

/-- Unfolding formula for `regime3G3Set`. -/
theorem regime3G3Set_def {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1)
    (p : Regime3G3Pair K U) :
    (regime3G3Set hU_gt hUK_lt p).1 =
      insert (regime3G2User hU_gt hUK_lt p.1.1)
        (insert (regime3G2User hU_gt hUK_lt p.1.2) (regime3Block2Init K U)) := by
  rfl

/-- Membership characterization for `regime3G3Set`. -/
@[simp] theorem mem_regime3G3Set_iff {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1)
    (p : Regime3G3Pair K U) (k : Fin K) :
    k ∈ (regime3G3Set hU_gt hUK_lt p).1 ↔
      k = regime3G2User hU_gt hUK_lt p.1.1 ∨ k = regime3G2User hU_gt hUK_lt p.1.2 ∨
        (K - U ≤ k.1 ∧ k.1 < 2 * (K - U) - 1) := by
  rw [regime3G3Set_def, Finset.mem_insert, Finset.mem_insert, mem_regime3Block2Init]

/-- `regime3G3Set` is injective on `Regime3G3Pair K U`. -/
theorem regime3G3Set_injective {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) :
    Function.Injective (regime3G3Set hU_gt hUK_lt) := by
  intro p₁ p₂ hEq
  let f := regime3G2User hU_gt hUK_lt
  have hsub : (regime3G3Set hU_gt hUK_lt p₁).1 = (regime3G3Set hU_gt hUK_lt p₂).1 :=
    Subtype.ext_iff.mp hEq
  rw [regime3G3Set_def, regime3G3Set_def] at hsub
  have hmem_of : ∀ {x : Fin U} {c d : Fin U},
      f x ∈ insert (f c) (insert (f d) (regime3Block2Init K U)) → x = c ∨ x = d := by
    intro x c d hx
    rcases Finset.mem_insert.mp hx with h1 | hx2
    · exact Or.inl (regime3G2User_injective hU_gt hUK_lt h1)
    · rcases Finset.mem_insert.mp hx2 with h2 | hbad
      · exact Or.inr (regime3G2User_injective hU_gt hUK_lt h2)
      · exact absurd (regime3Block2Init_subset_block2 K U hbad)
          (notMem_regime3Block2_regime3G2User hU_gt hUK_lt x)
  have h1a : p₁.1.1 = p₂.1.1 ∨ p₁.1.1 = p₂.1.2 :=
    hmem_of (hsub ▸ Finset.mem_insert_self _ _)
  have h1b : p₁.1.2 = p₂.1.1 ∨ p₁.1.2 = p₂.1.2 :=
    hmem_of (hsub ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have h2a : p₂.1.1 = p₁.1.1 ∨ p₂.1.1 = p₁.1.2 :=
    hmem_of (hsub.symm ▸ Finset.mem_insert_self _ _)
  have ha : p₁.1.1 = p₂.1.1 := by
    rcases h1a with h | h
    · exact h
    · exfalso
      rcases h1b with h' | h'
      · exact (p₁.2.1.trans_eq h').not_gt (p₂.2.1.trans_eq h.symm)
      · exact p₁.2.1.ne (h.trans h'.symm)
  have hb : p₁.1.2 = p₂.1.2 := by
    rcases h1b with h' | h'
    · exact absurd (ha.trans h'.symm) p₁.2.1.ne
    · exact h'
  exact Subtype.ext (Prod.ext ha hb)

/-- Active key family `\mathcal{G}_3`. -/
def regime3G3 {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) :
    Finset (GroupSubset K (K - U + 1)) :=
  Finset.univ.image (regime3G3Set hU_gt hUK_lt)

/-- Unfolding formula for `regime3G3`. -/
theorem regime3G3_def {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) :
    regime3G3 hU_gt hUK_lt = Finset.univ.image (regime3G3Set hU_gt hUK_lt) := by
  rfl

private lemma card_ordered_pairs (n : ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card = Nat.choose n 2 := by
  have hbij : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card =
      ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_
    · intro p hp
      have hlt := (Finset.mem_filter.mp hp).2
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hlt.ne⟩
    · intro p₁ hp₁ p₂ hp₂ hEq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := hEq ▸ Finset.mem_insert_self _ _
      have hm2 : p₂.1 ∈ ({p₁.1, p₁.2} : Finset (Fin n)) := hEq.symm ▸ Finset.mem_insert_self _ _
      have hc1 : p₁.1 = p₂.1 := by
        rcases Finset.mem_insert.mp hm1 with h | h
        · exact h
        · rcases Finset.mem_insert.mp hm2 with h' | h'
          · exact h'.symm
          · exfalso; rw [Finset.mem_singleton] at h h'
            exact (h1.trans_eq h'.symm).not_gt (h2.trans_eq h.symm)
      have hn1 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp hn1 with h | h
      · exact absurd (hc1.trans h.symm) h1.ne
      · rw [Finset.mem_singleton] at h; exact Prod.ext hc1 h
    · intro s hs
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm y x⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact cardinality of `Regime3G3Pair K U`: `K * (2 * U - K + 1) / 2 - U`. -/
theorem card_regime3G3Pair {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) :
    Fintype.card (Regime3G3Pair K U) = K * (2 * U - K + 1) / 2 - U := by
  let S_all : Finset (Fin U × Fin U) := Finset.univ.filter fun p ↦ p.1 < p.2
  let S_lo : Finset (Fin U × Fin U) := Finset.univ.filter fun p ↦ p.1 < p.2 ∧ p.2.1 < K - U
  let S_hi : Finset (Fin U × Fin U) := Finset.univ.filter fun p ↦ p.1 < p.2 ∧ K - U ≤ p.2.1
  have hpart : S_lo ∪ S_hi = S_all := by
    ext p; simp only [S_lo, S_hi, S_all, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hlt : p.2.1 < K - U
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, by omega⟩
  have hdisj : Disjoint S_lo S_hi := Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ by omega
  have hhi_card : S_hi.card = Fintype.card (Regime3G3Pair K U) := by
    rw [Fintype.card_subtype]
  have hall_card : S_all.card = U * (U - 1) / 2 := by
    rw [card_ordered_pairs U, Nat.choose_two_right]
  have hlo_card : S_lo.card = (K - U) * (K - U - 1) / 2 := by
    rw [← Nat.choose_two_right, ← card_ordered_pairs (K - U)]
    refine Finset.card_bij (fun p hp ↦ (⟨p.1.1, by
        have h := (Finset.mem_filter.mp hp).2
        have hlt := Fin.lt_def.mp h.1
        omega⟩, ⟨p.2.1, (Finset.mem_filter.mp hp).2.2⟩)) ?_ ?_ ?_
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mp h.1⟩
    · intro p₁ hp₁ p₂ hp₂ hEq
      exact Prod.ext (Fin.ext (congrArg (fun x ↦ x.1.1) hEq))
        (Fin.ext (congrArg (fun x ↦ x.2.1) hEq))
    · intro q hq
      have hlt := (Finset.mem_filter.mp hq).2
      refine ⟨(⟨q.1.1, by have := q.1.isLt; omega⟩, ⟨q.2.1, by have := q.2.isLt; omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mp hlt, q.2.isLt⟩, rfl⟩
  have hsum : S_lo.card + S_hi.card = S_all.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart]
  obtain ⟨a, ha⟩ := even_iff_two_dvd.mp (Nat.even_mul_pred_self U)
  obtain ⟨b, hb⟩ := even_iff_two_dvd.mp (Nat.even_mul_pred_self (K - U))
  have ha_div : U * (U - 1) / 2 = a := by rw [ha, mul_comm 2 a, Nat.mul_div_cancel a (by decide)]
  have hb_div : (K - U) * (K - U - 1) / 2 = b := by
    rw [hb, mul_comm 2 b, Nat.mul_div_cancel b (by decide)]
  let d₁ : ℕ := K - U - 1; let r : ℕ := 2 * U - K
  have hK_eq : K = 2 * (d₁ + 1) + r := by dsimp [d₁, r]; omega
  have hU_eq : U = (d₁ + 1) + r := by dsimp [d₁, r]; omega
  have hU1_eq : U - 1 = d₁ + r := by dsimp [d₁, r]; omega
  have hKU_eq : K - U = d₁ + 1 := by dsimp [d₁]; omega
  have hKU1_eq : K - U - 1 = d₁ := rfl
  have h2U_eq : 2 * U - K = r := rfl
  have hid : K * (2 * U - K + 1) + (K - U) * (K - U - 1) = U * (U - 1) + 2 * U := by
    rw [hKU1_eq, hKU_eq, hU1_eq, h2U_eq, hK_eq, hU_eq]; ring
  have hba : b ≤ a := by rw [← ha_div, ← hb_div]; exact Nat.div_le_div_right (by nlinarith)
  have hC_eq : K * (2 * U - K + 1) = 2 * (a - b + U) := by
    have : K * (2 * U - K + 1) + 2 * b = 2 * a + 2 * U := by rw [← ha, ← hb]; exact hid
    omega
  have hC_div : K * (2 * U - K + 1) / 2 = a - b + U := by
    rw [hC_eq, mul_comm 2 _, Nat.mul_div_cancel _ (by decide)]
  omega

/-- Cardinality of `\mathcal{G}_3` equals `K * (2 * U - K + 1) / 2 - U`
(`\eqref{eq:length of G3}`). -/
theorem card_regime3G3 {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) :
    (regime3G3 hU_gt hUK_lt).card = K * (2 * U - K + 1) / 2 - U := by
  rw [regime3G3_def, Finset.card_image_of_injective _ (regime3G3Set_injective hU_gt hUK_lt),
    Finset.card_univ, card_regime3G3Pair hU_gt hUK_lt]

end KeyFamilies

/-! ### 3. Disjointness and Total Active Key Count -/

section ActiveUnion

private lemma card_inter_block1_le_one_of_mem_G2 {K U : ℕ} (hU_gt : K - U + 1 < U)
    (hUK_lt : U < K - 1) {V : GroupSubset K (K - U + 1)} (hV : V ∈ regime3G2 hU_gt hUK_lt) :
    (V.1 ∩ regime3Block1 K U).card ≤ 1 := by
  rcases Finset.mem_image.mp hV with ⟨c, _, rfl⟩
  have hsub : (regime3G2Set hU_gt hUK_lt c).1 ∩ regime3Block1 K U ⊆
      {regime3G2User hU_gt hUK_lt c} := fun x hx ↦ by
    rw [Finset.mem_inter, regime3G2Set_def, Finset.mem_insert] at hx
    rcases hx with ⟨rfl | hx2, hx1⟩
    · exact Finset.mem_singleton_self _
    · exact absurd hx1 ((Finset.disjoint_left.mp (disjoint_regime3Block1_regime3Block2 K U).symm)
        hx2)
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)

private lemma card_inter_block1_le_one_of_mem_G3 {K U : ℕ} (hU_gt : K - U + 1 < U)
    (hUK_lt : U < K - 1) {V : GroupSubset K (K - U + 1)} (hV : V ∈ regime3G3 hU_gt hUK_lt) :
    (V.1 ∩ regime3Block1 K U).card ≤ 1 := by
  rcases Finset.mem_image.mp hV with ⟨p, _, rfl⟩
  have hnot3 : regime3G2User hU_gt hUK_lt p.1.2 ∉ regime3Block1 K U := by
    rw [mem_regime3Block1, regime3G2User_def]
    have hge := p.2.2
    split_ifs <;> (dsimp; omega)
  have hdisj : Disjoint (regime3Block2Init K U) (regime3Block1 K U) :=
    ((disjoint_regime3Block1_regime3Block2 K U).symm).mono_left
      (regime3Block2Init_subset_block2 K U)
  have hsub : (regime3G3Set hU_gt hUK_lt p).1 ∩ regime3Block1 K U ⊆
      {regime3G2User hU_gt hUK_lt p.1.1} := fun x hx ↦ by
    rw [Finset.mem_inter, regime3G3Set_def, Finset.mem_insert, Finset.mem_insert] at hx
    rcases hx with ⟨rfl | rfl | hx2, hx1⟩
    · exact Finset.mem_singleton_self _
    · exact absurd hx1 hnot3
    · exact absurd hx1 (Finset.disjoint_left.mp hdisj hx2)
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)

/-- `\mathcal{G}_1` and `\mathcal{G}_2` are disjoint. -/
theorem disjoint_regime3G1_regime3G2 {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) :
    Disjoint (regime3G1 hUK_lt) (regime3G2 hU_gt hUK_lt) := by
  rw [Finset.disjoint_left]
  intro V h1 h2
  rcases Finset.mem_image.mp h1 with ⟨c, _, rfl⟩
  have hsub := Finset.inter_eq_right.mpr (regime3Block1_subset_g1Set hUK_lt c)
  have hle := card_inter_block1_le_one_of_mem_G2 hU_gt hUK_lt h2
  rw [hsub, card_regime3Block1 (by omega)] at hle; omega

/-- `\mathcal{G}_1` and `\mathcal{G}_3` are disjoint. -/
theorem disjoint_regime3G1_regime3G3 {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) :
    Disjoint (regime3G1 hUK_lt) (regime3G3 hU_gt hUK_lt) := by
  rw [Finset.disjoint_left]
  intro V h1 h3
  rcases Finset.mem_image.mp h1 with ⟨c, _, rfl⟩
  have hsub := Finset.inter_eq_right.mpr (regime3Block1_subset_g1Set hUK_lt c)
  have hle := card_inter_block1_le_one_of_mem_G3 hU_gt hUK_lt h3
  rw [hsub, card_regime3Block1 (by omega)] at hle; omega

/-- `\mathcal{G}_2` and `\mathcal{G}_3` are disjoint (separated by `regime3Pivot`). -/
theorem disjoint_regime3G2_regime3G3 {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) :
    Disjoint (regime3G2 hU_gt hUK_lt) (regime3G3 hU_gt hUK_lt) := by
  rw [Finset.disjoint_left]
  intro V h2 h3
  rcases Finset.mem_image.mp h2 with ⟨c, _, rfl⟩
  rcases Finset.mem_image.mp h3 with ⟨p, _, hp⟩
  have hmem : regime3Pivot hU_gt hUK_lt ∈ (regime3G2Set hU_gt hUK_lt c).1 :=
    regime3Block2_subset_g2Set hU_gt hUK_lt c (regime3Pivot_mem_block2 hU_gt hUK_lt)
  rw [← hp, regime3G3Set_def, Finset.mem_insert, Finset.mem_insert] at hmem
  rcases hmem with h | h | h
  · exact notMem_regime3Block2_regime3G2User hU_gt hUK_lt p.1.1
      (h ▸ regime3Pivot_mem_block2 hU_gt hUK_lt)
  · exact notMem_regime3Block2_regime3G2User hU_gt hUK_lt p.1.2
      (h ▸ regime3Pivot_mem_block2 hU_gt hUK_lt)
  · exact regime3Pivot_notMem_block2Init hU_gt hUK_lt h

/-- Combined active key collection `\mathcal{G}_1 ∪ \mathcal{G}_2 ∪ \mathcal{G}_3`. -/
def regime3ActiveV {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) :
    Finset (GroupSubset K (K - U + 1)) :=
  regime3G1 hUK_lt ∪ regime3G2 hU_gt hUK_lt ∪ regime3G3 hU_gt hUK_lt

/-- Unfolding formula for `regime3ActiveV`. -/
theorem regime3ActiveV_def {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) :
    regime3ActiveV hU_gt hUK_lt =
      regime3G1 hUK_lt ∪ regime3G2 hU_gt hUK_lt ∪ regime3G3 hU_gt hUK_lt := by
  rfl

/-- In Regime 3 (`K - U + 1 < U < K - 1`), `neededKeyCount K U = U + K * (2 * U - K + 1) / 2`. -/
theorem neededKeyCount_regime3 {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) :
    neededKeyCount K U = U + K * (2 * U - K + 1) / 2 := by
  rw [neededKeyCount_def]
  have h1 : U ≠ 1 := by omega
  have h2 : ¬ U ≤ K - U + 1 := by omega
  have h3 : U ≠ K - 1 := by omega
  simp [h1, h2, h3]

/-- Total active-key cardinality `|(G1 ∪ G2 ∪ G3)| = U + K * (2 * U - K + 1) / 2 =
neededKeyCount K U`. -/
theorem card_regime3ActiveV {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) :
    (regime3ActiveV hU_gt hUK_lt).card = neededKeyCount K U := by
  have hdisj12 := disjoint_regime3G1_regime3G2 hU_gt hUK_lt
  have hdisj123 : Disjoint (regime3G1 hUK_lt ∪ regime3G2 hU_gt hUK_lt) (regime3G3 hU_gt hUK_lt) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_regime3G1_regime3G3 hU_gt hUK_lt, disjoint_regime3G2_regime3G3 hU_gt hUK_lt⟩
  rw [regime3ActiveV_def, Finset.card_union_of_disjoint hdisj123,
    Finset.card_union_of_disjoint hdisj12, card_regime3G1 hUK_lt, card_regime3G2 hU_gt hUK_lt,
    card_regime3G3 hU_gt hUK_lt, neededKeyCount_regime3 hU_gt hUK_lt]
  have hgeU : U ≤ K * (2 * U - K + 1) / 2 := by
    have hmul : U * 2 ≤ K * (2 * U - K + 1) :=
      (by omega : U * 2 ≤ K * 3).trans (Nat.mul_le_mul_left K (by omega))
    exact (Nat.le_div_iff_mul_le (by decide)).mpr hmul
  omega

end ActiveUnion

end Papers.arxiv_2204_11364
