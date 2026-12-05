module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, Peter Pal Pach, "On sumsets of
   nonbases of maximum size", arXiv:2211.13678, https://arxiv.org/abs/2211.13678, DOI:
   https://doi.org/10.1016/j.ejc.2023.103835. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Papers.arxiv_2211_13678.CriticalNumbers
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# Two-Fold Sumsets in Finite Abelian Groups of Odd Order (Theorem 3.4)

This module formalizes the odd-order classification of two-fold sumsets of maximum-size
$2$-incomplete subsets from Section 3 (and Section 1) of Béla Bajnok and Péter Pál Pach,
*On sumsets of nonbases of maximum size* (`arXiv:2211.13678`):

- equivalence between the isomorphism-based exceptional list
  $G \cong \mathbb{Z}_3, \mathbb{Z}_5, \mathbb{Z}_3^2$ and the order/cyclicity characterization
  $|G| \in \{3, 5\}$ or ($|G| = 9$ and $G$ noncyclic);
- explicit modified-segment witnesses in $\mathbb{Z}_3^r$ ($r \ge 3$) and $\mathbb{Z}_5^r$
  ($r \ge 2$) achieving $|A| = (n - 1) / 2$ and $|2A| = n - 1$, lifted inductively across direct
  products with $\mathbb{Z}_{2q + 1}$;
- exclusion of $n - 1$ from $S(G, 2)$ for $\mathbb{Z}_3$, $\mathbb{Z}_5$, and $\mathbb{Z}_3^2$;
- the full odd-order spectrum classification under standard Lean axioms:
  $S(G, 2) = \{n - 2\}$ for $G \cong \mathbb{Z}_3, \mathbb{Z}_5, \mathbb{Z}_3^2$, and
  $S(G, 2) = \{n - 2, n - 1\}$ for all other finite abelian groups $G$ of odd order $n \ge 2$.

## Main declarations

- `Papers.arxiv_2211_13678.odd_exceptional_iff`: equivalence of the two characterizations of the
  three exceptional odd-order groups.
- `Papers.arxiv_2211_13678.lift_zmod_odd_two_sumset_erase`: inductive product-lifting lemma
  preserving $|B'| = ((2q + 1)|H| - 1)/2$ and $2B' = (\mathbb{Z}_{2q + 1} \times H) \setminus
  \{(2q, u)\}$.
- `Papers.arxiv_2211_13678.exists_elem_abelian_three_two_sumset_sub_one`,
  `Papers.arxiv_2211_13678.exists_elem_abelian_five_two_sumset_sub_one`: witnesses of size
  $(p^r - 1)/2$ with $2$-fold sumset of size $p^r - 1$ in $\mathbb{Z}_3^r$ ($r \ge 3$) and
  $\mathbb{Z}_5^r$ ($r \ge 2$).
- `Papers.arxiv_2211_13678.maxHIncompleteSumsetSizes_zmod_three`,
  `Papers.arxiv_2211_13678.maxHIncompleteSumsetSizes_zmod_five`,
  `Papers.arxiv_2211_13678.maxHIncompleteSumsetSizes_fin_two_zmod_three`: exact spectra
  $S(\mathbb{Z}_3, 2) = \{1\}$, $S(\mathbb{Z}_5, 2) = \{3\}$, and $S(\mathbb{Z}_3^2, 2) = \{7\}$.
- `Papers.arxiv_2211_13678.maxHIncompleteSumsetSizes_two_of_odd_exceptional`,
  `Papers.arxiv_2211_13678.maxHIncompleteSumsetSizes_two_of_odd_nonexceptional`,
  `Papers.arxiv_2211_13678.thm_h_eq_two_odd`: complete odd-order spectrum theorem for $S(G, 2)$.

## Source correspondence

- Section 1 (`arXiv:2211.13678`, lines 172–174): Theorem 1.1(2).
- Section 3 (`arXiv:2211.13678`, lines 345–357): Theorem 3.4.

## Formalization Notes

None.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2211_13678

/-! ### 1. Equivalence of the Exceptional Odd-Group Conditions -/

section OddExceptional

private def finOneAddEquiv (H : Type*) [AddCommGroup H] : (Fin 1 → H) ≃+ H where
  toFun f := f 0
  invFun x := fun _ ↦ x
  left_inv f := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private lemma isAddCyclic_of_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (hH : IsAddCyclic H) : IsAddCyclic G := by
  obtain ⟨y, hy⟩ := hH.exists_generator
  refine ⟨⟨e.symm y, fun x ↦ ?_⟩⟩
  obtain ⟨k, hk⟩ := hy (e x)
  dsimp only at hk
  exact ⟨k, e.injective (by rw [map_zsmul, e.apply_symm_apply, hk])⟩

private lemma not_isAddCyclic_fin_two_zmod_three : ¬ IsAddCyclic (Fin 2 → ZMod 3) := by
  intro hcyc
  have hexp_card : AddMonoid.exponent (Fin 2 → ZMod 3) = Nat.card (Fin 2 → ZMod 3) :=
    IsAddCyclic.exponent_eq_card
  have hcard : Nat.card (Fin 2 → ZMod 3) = 9 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]; rfl
  have hdvd : AddMonoid.exponent (Fin 2 → ZMod 3) ∣ 3 :=
    AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr
      (isElemAbelianPGroup_iff.mp (isElemAbelianPGroup_pi_zmod (by decide : Nat.Prime 3) 2)).2
  rw [hexp_card, hcard] at hdvd
  omega

/-- For any finite additive abelian group `G`, `G` is isomorphic to `ZMod 3`, `ZMod 5`, or
`Fin 2 → ZMod 3` if and only if `Fintype.card G = 3`, `Fintype.card G = 5`, or
`Fintype.card G = 9 ∧ ¬ IsAddCyclic G`. -/
theorem odd_exceptional_iff {G : Type*} [AddCommGroup G] [Fintype G] :
    (Nonempty (G ≃+ ZMod 3) ∨ Nonempty (G ≃+ ZMod 5) ∨
      Nonempty (G ≃+ (Fin 2 → ZMod 3))) ↔
    (Fintype.card G = 3 ∨ Fintype.card G = 5 ∨
      (Fintype.card G = 9 ∧ ¬ IsAddCyclic G)) := by
  constructor
  · rintro (h | h | h)
    · obtain ⟨e⟩ := h
      exact Or.inl (by rw [Fintype.card_congr e.toEquiv, ZMod.card])
    · obtain ⟨e⟩ := h
      exact Or.inr (Or.inl (by rw [Fintype.card_congr e.toEquiv, ZMod.card]))
    · obtain ⟨e⟩ := h
      refine Or.inr (Or.inr ⟨?_, fun hcyc ↦
        not_isAddCyclic_fin_two_zmod_three (isAddCyclic_of_addEquiv e.symm hcyc)⟩)
      rw [Fintype.card_congr e.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]; rfl
  · rintro (h3 | h5 | ⟨h9, hncyc⟩)
    · exact Or.inl (exists_addEquiv_zmod_of_card_prime (by decide : Nat.Prime 3) h3)
    · exact Or.inr (Or.inl (exists_addEquiv_zmod_of_card_prime (by decide : Nat.Prime 5) h5))
    · right; right
      have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨r, m, ⟨e⟩, hm_gt1, _, hm_prod, hm_last⟩ :=
        exists_invariantFactor_pi_zmod (G := G) (by omega)
      rw [h9] at hm_prod
      have hlast_dvd : m (Fin.last r) ∣ 9 :=
        hm_prod ▸ Finset.dvd_prod_of_mem m (Finset.mem_univ (Fin.last r))
      have hlast_le : m (Fin.last r) ≤ 9 := Nat.le_of_dvd (by omega) hlast_dvd
      have hlast_gt1 : 1 < m (Fin.last r) := hm_gt1 (Fin.last r)
      have hlast_mod : 9 % m (Fin.last r) = 0 := Nat.mod_eq_zero_of_dvd hlast_dvd
      have hlast_cases : m (Fin.last r) = 3 ∨ m (Fin.last r) = 9 := by
        rcases (show m (Fin.last r) = 2 ∨ m (Fin.last r) = 3 ∨ m (Fin.last r) = 4 ∨
            m (Fin.last r) = 5 ∨ m (Fin.last r) = 6 ∨ m (Fin.last r) = 7 ∨
            m (Fin.last r) = 8 ∨ m (Fin.last r) = 9 by omega) with
          h | h | h | h | h | h | h | h <;> (rw [h] at hlast_mod ⊢; omega)
      rcases hlast_cases with hlast3 | hlast9
      · have hexp3 : AddMonoid.exponent G = 3 := hm_last.symm.trans hlast3
        have helem : IsElemAbelianPGroup 3 G :=
          (isElemAbelianPGroup_nontrivial_iff_exponent_eq (by decide : Nat.Prime 3) G).mpr hexp3
        obtain ⟨_, s, ⟨e3⟩⟩ := (isElemAbelianPGroup_iff_exists_addEquiv G).mp helem
        have hs_pow : 3 ^ s = 9 := by
          have hc := Fintype.card_congr e3.toEquiv
          rw [h9, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hc
          exact hc.symm
        have hs2 : s = 2 := by
          rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ 3 ≤ s by omega) with rfl | rfl | rfl | hs3
          · omega
          · omega
          · rfl
          · have h27 : 3 ^ 3 ≤ 3 ^ s := Nat.pow_le_pow_right (by omega) hs3
            omega
        subst hs2
        exact ⟨e3⟩
      · exfalso
        have hr0 : r = 0 := by
          by_contra hr_ne
          have h0_ne_last : (0 : Fin (r + 1)) ≠ Fin.last r := by
            intro heq; have := congrArg Fin.val heq; simp at this; omega
          have hle := Finset.prod_le_prod_of_subset_of_one_le
            (Finset.subset_univ ({(0 : Fin (r + 1)), Fin.last r} : Finset (Fin (r + 1))))
            (fun k _ _ ↦ (hm_gt1 k).le)
          rw [Finset.prod_pair h0_ne_last, hm_prod, hlast9] at hle
          have := hm_gt1 0; omega
        subst hr0
        have : NeZero (m 0) := ⟨by have := hm_gt1 0; omega⟩
        refine hncyc ⟨⟨e.symm (fun _ ↦ 1), fun x ↦ ⟨((e x 0).val : ℤ), e.injective ?_⟩⟩⟩
        rw [map_zsmul, e.apply_symm_apply]
        ext k; fin_cases k
        change ((e x 0).val : ℤ) • (1 : ZMod (m 0)) = e x 0
        simp

end OddExceptional

/-! ### 2. Elementary Abelian $3$-Group ($r \ge 3$) and $5$-Group ($r \ge 2$) Constructions -/

section ElemAbelianConstructions

private def prodFinAddEquiv (M : Type*) [AddCommGroup M] (r : ℕ) :
    (M × (Fin r → M)) ≃+ (Fin (r + 1) → M) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i ↦ f i.succ)
  left_inv p := by ext <;> simp
  right_inv f := by ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
  map_add' _ _ := by ext j; exact Fin.cases rfl (fun _ ↦ rfl) j

private lemma map_univ_erase_equiv {G H : Type*} [Fintype G] [DecidableEq G]
    [Fintype H] [DecidableEq H] (e : G ≃ H) (u : G) :
    (Finset.univ.erase u).map e.toEmbedding = Finset.univ.erase (e u) := by
  ext y
  simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ fun h ↦ hx (e.injective h),
    fun hy ↦ ⟨e.symm y, fun hx ↦ hy (by rw [← e.apply_symm_apply y, hx]), e.apply_symm_apply y⟩⟩

private lemma card_filter_val_lt_zmod {n q : ℕ} [NeZero n] (hq : q ≤ n) :
    #(Finset.univ.filter fun x : ZMod n ↦ x.val < q) = q := by
  refine (Finset.card_bij (s := Finset.univ.filter fun x : ZMod n ↦ x.val < q)
    (t := Finset.range q) (fun x _ ↦ x.val)
    (fun x hx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
    (fun _ _ _ _ h ↦ ZMod.val_injective n h) ?_).trans (Finset.card_range q)
  intro k hk
  have hk_lt : k < q := Finset.mem_range.mp hk
  have hk_n : k < n := hk_lt.trans_le hq
  refine ⟨(k : ZMod n), ?_, ZMod.val_cast_of_lt hk_n⟩
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, by rw [ZMod.val_cast_of_lt hk_n]; exact hk_lt⟩

/-- Inductive lifting step across `ZMod (2 * q + 1) × H`: if `B ⊆ H` has size
`(|H| - 1) / 2` and `2 • B = univ.erase u` in a group `H` of odd order `|H| ≥ 3`, then
`B' = ({x | x.val < q} × univ) ∪ ({q} × B)` has size `((2 * q + 1) * |H| - 1) / 2` and
`2 • B' = univ.erase (2 * q, u)`. -/
theorem lift_zmod_odd_two_sumset_erase {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {q : ℕ} (hq : 1 ≤ q) (hodd : Odd (Fintype.card H)) (hH3 : 3 ≤ Fintype.card H)
    {B : Finset H} {u : H} (hB_card : #B = (Fintype.card H - 1) / 2)
    (h2B : 2 • B = Finset.univ.erase u) :
    let B' : Finset (ZMod (2 * q + 1) × H) :=
      ((Finset.univ.filter fun x : ZMod (2 * q + 1) ↦ x.val < q) ×ˢ Finset.univ) ∪
        ({(q : ZMod (2 * q + 1))} ×ˢ B)
    #B' = ((2 * q + 1) * Fintype.card H - 1) / 2 ∧
      2 • B' = Finset.univ.erase (((2 * q : ℕ) : ZMod (2 * q + 1)), u) := by
  intro B'
  have : NeZero (2 * q + 1) := ⟨by omega⟩
  have hq_lt : q < 2 * q + 1 := by omega
  have h2q_lt : 2 * q < 2 * q + 1 := by omega
  have hq_val : ((q : ZMod (2 * q + 1))).val = q := ZMod.val_cast_of_lt hq_lt
  have h2q_val : (((2 * q : ℕ) : ZMod (2 * q + 1))).val = 2 * q := ZMod.val_cast_of_lt h2q_lt
  have hmem_B' : ∀ p : ZMod (2 * q + 1) × H,
      p ∈ B' ↔ p.1.val < q ∨ (p.1 = (q : ZMod (2 * q + 1)) ∧ p.2 ∈ B) := by
    intro p
    simp only [B', Finset.mem_union, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and, and_true, Finset.mem_singleton]
  have hdisj : Disjoint
      ((Finset.univ.filter fun x : ZMod (2 * q + 1) ↦ x.val < q) ×ˢ (Finset.univ : Finset H))
      ({(q : ZMod (2 * q + 1))} ×ˢ B) := by
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    have h1 : p.1.val < q := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
    have h2 : p.1 = (q : ZMod (2 * q + 1)) :=
      Finset.mem_singleton.mp (Finset.mem_product.mp hp₂).1
    rw [h2, hq_val] at h1; omega
  have hcard_B' : #B' = ((2 * q + 1) * Fintype.card H - 1) / 2 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
      card_filter_val_lt_zmod hq_lt.le, Finset.card_univ, Finset.card_singleton, one_mul, hB_card]
    let m := (Fintype.card H - 1) / 2
    have hH_eq : Fintype.card H = 2 * m + 1 := by obtain ⟨t, ht⟩ := hodd; dsimp [m]; omega
    have hmul : (2 * q + 1) * (2 * m + 1) = 2 * (q * (2 * m + 1) + m) + 1 := by ring
    change q * Fintype.card H + m = ((2 * q + 1) * Fintype.card H - 1) / 2
    rw [hH_eq, hmul]; omega
  refine ⟨hcard_B', ?_⟩
  obtain ⟨h₀, hh₀⟩ : B.Nonempty := Finset.card_pos.mp (by omega)
  ext ⟨z, y⟩
  rw [two_nsmul, Finset.mem_erase]
  simp only [Finset.mem_univ, and_true, ne_eq, Prod.mk.injEq]
  constructor
  · intro hsum ⟨hz, hy⟩
    obtain ⟨p₁, hp₁, p₂, hp₂, hp_eq⟩ := Finset.mem_add.mp hsum
    have hp₁_le : p₁.1.val ≤ q := by
      rcases (hmem_B' p₁).mp hp₁ with h1 | ⟨h2, _⟩
      · omega
      · rw [h2, hq_val]
    have hp₂_le : p₂.1.val ≤ q := by
      rcases (hmem_B' p₂).mp hp₂ with h1 | ⟨h2, _⟩
      · omega
      · rw [h2, hq_val]
    have hz_eq : p₁.1 + p₂.1 = z := congrArg Prod.fst hp_eq
    have hy_eq : p₁.2 + p₂.2 = y := congrArg Prod.snd hp_eq
    have hval_le : z.val ≤ p₁.1.val + p₂.1.val := by
      rw [← hz_eq]; exact ZMod.val_add_le p₁.1 p₂.1
    rw [hz, h2q_val] at hval_le
    have hp₁_B : p₁.2 ∈ B := ((hmem_B' p₁).mp hp₁).resolve_left (by omega) |>.2
    have hp₂_B : p₂.2 ∈ B := ((hmem_B' p₂).mp hp₂).resolve_left (by omega) |>.2
    have hy_mem : y ∈ 2 • B := by
      rw [two_nsmul, ← hy_eq]; exact Finset.add_mem_add hp₁_B hp₂_B
    rw [h2B, hy] at hy_mem
    exact Finset.notMem_erase u _ hy_mem
  · intro hne
    have hz_lt : z.val < 2 * q + 1 := ZMod.val_lt z
    rcases (show z.val < q ∨ (q ≤ z.val ∧ z.val < 2 * q) ∨ z.val = 2 * q by omega) with
      hlt | ⟨hge, hlt2⟩ | heq2
    · refine Finset.mem_add.mpr ⟨(0, y),
        (hmem_B' _).mpr (Or.inl (by dsimp only; rw [ZMod.val_zero]; omega)),
        (z, 0), (hmem_B' _).mpr (Or.inl hlt), by ext <;> simp⟩
    · let a : ℕ := z.val - q
      have h1_mem : ((a : ZMod (2 * q + 1)), y - h₀) ∈ B' := by
        rw [hmem_B']; left; dsimp only
        rw [ZMod.val_cast_of_lt (by omega : a < 2 * q + 1)]; omega
      refine Finset.mem_add.mpr ⟨((a : ZMod (2 * q + 1)), y - h₀), h1_mem,
        ((q : ZMod (2 * q + 1)), h₀), (hmem_B' _).mpr (Or.inr ⟨rfl, hh₀⟩), ?_⟩
      ext
      · simp only [Prod.fst_add, ← Nat.cast_add]
        have haq : a + q = z.val := by omega
        rw [haq, ZMod.natCast_zmod_val]
      · exact sub_add_cancel y h₀
    · have hz_cast : z = ((2 * q : ℕ) : ZMod (2 * q + 1)) :=
        ZMod.val_injective (2 * q + 1) (heq2.trans h2q_val.symm)
      have hy_mem : y ∈ 2 • B := by
        rw [h2B]; exact Finset.mem_erase.mpr ⟨fun hyu ↦ hne ⟨hz_cast, hyu⟩, Finset.mem_univ y⟩
      rw [two_nsmul] at hy_mem
      obtain ⟨b₁, hb₁, b₂, hb₂, hsum_b⟩ := Finset.mem_add.mp hy_mem
      refine Finset.mem_add.mpr ⟨((q : ZMod (2 * q + 1)), b₁), (hmem_B' _).mpr (Or.inr ⟨rfl, hb₁⟩),
        ((q : ZMod (2 * q + 1)), b₂), (hmem_B' _).mpr (Or.inr ⟨rfl, hb₂⟩), ?_⟩
      ext
      · simp only [Prod.fst_add, hz_cast, ← Nat.cast_add]; congr 1; omega
      · exact hsum_b

private def prodThreeEquiv : (ZMod 3 × ZMod 3 × ZMod 3) ≃+ (Fin 3 → ZMod 3) where
  toFun t := ![t.1, t.2.1, t.2.2]
  invFun f := (f 0, f 1, f 2)
  left_inv t := by rcases t with ⟨a, b, c⟩; rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl

private def inBaseThree (t : ZMod 3 × ZMod 3 × ZMod 3) : Bool :=
  (decide (9 * t.1.val + 3 * t.2.1.val + t.2.2.val < 13) && decide (t ≠ (0, 2, 2))) ||
    decide (t = (2, 0, 0))

private lemma inBaseThree_spec :
    #(Finset.univ.filter fun t ↦ inBaseThree t = true) = 13 ∧
      ∀ t : ZMod 3 × ZMod 3 × ZMod 3,
        (∃ u, inBaseThree u = true ∧ inBaseThree (t - u) = true) ↔ t ≠ (2, 2, 2) := by
  decide

private lemma exists_fin_three_zmod_three_erase :
    ∃ A₀ : Finset (Fin 3 → ZMod 3),
      A₀ = ((piInitialSegment (n := fun _ : Fin 3 ↦ 3) (fun _ ↦ by decide) 13).erase ![0, 2, 2]) ∪
        {![2, 0, 0]} ∧
      #A₀ = 13 ∧ 2 • A₀ = Finset.univ.erase ![2, 2, 2] := by
  let raw := Finset.univ.filter fun t : ZMod 3 × ZMod 3 × ZMod 3 ↦ inBaseThree t = true
  have h2raw : 2 • raw = Finset.univ.erase (2, 2, 2) := by
    ext t
    simp only [two_nsmul, Finset.mem_add, raw, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true, ← inBaseThree_spec.2]
    exact ⟨fun ⟨u, hu, v, hv, huv⟩ ↦ ⟨u, hu, by rwa [← huv, add_sub_cancel_left]⟩,
      fun ⟨u, hu, htu⟩ ↦ ⟨u, hu, t - u, htu, add_sub_cancel u t⟩⟩
  refine ⟨raw.map prodThreeEquiv.toEmbedding, ?_, ?_, ?_⟩
  · ext f
    have hval : mixedRadixValue (fun _ : Fin 3 ↦ 3) f =
        9 * (f 0).val + 3 * (f 1).val + (f 2).val := by
      rw [mixedRadixValue_succ, mixedRadixValue_succ, mixedRadixValue_fin_one]
      have hp : (∏ _ : Fin 2, 3) = 9 := by decide
      have hp1 : (∏ _ : Fin 1, 3) = 3 := by decide
      change (f 0).val * (∏ _ : Fin 2, 3) + ((f 1).val * (∏ _ : Fin 1, 3) + (f 2).val) = _
      rw [hp, hp1]; ring
    simp only [raw, inBaseThree, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding,
      Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, mem_piInitialSegment_iff, hval]
    constructor
    · rintro ⟨⟨a, b, c⟩, (⟨hlt, hne⟩ | h200), rfl⟩
      · exact Or.inl ⟨fun hf ↦ hne (prodThreeEquiv.injective hf), hlt⟩
      · exact Or.inr (congrArg prodThreeEquiv h200)
    · rintro (⟨hne, hlt⟩ | rfl)
      · refine ⟨prodThreeEquiv.symm f, Or.inl ⟨hlt, fun ht ↦ hne ?_⟩,
          prodThreeEquiv.apply_symm_apply f⟩
        have hc := congrArg prodThreeEquiv ht
        rwa [prodThreeEquiv.apply_symm_apply] at hc
      · exact ⟨(2, 0, 0), Or.inr rfl, rfl⟩
  · rw [Finset.card_map, inBaseThree_spec.1]
  · rw [map_nsmul_addEquiv prodThreeEquiv 2 raw, h2raw,
      map_univ_erase_equiv prodThreeEquiv.toEquiv]
    rfl

private def prodTwoFiveEquiv : (ZMod 5 × ZMod 5) ≃+ (Fin 2 → ZMod 5) where
  toFun t := ![t.1, t.2]
  invFun f := (f 0, f 1)
  left_inv t := by rcases t with ⟨a, b⟩; rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl

private def inBaseFive (t : ZMod 5 × ZMod 5) : Bool :=
  (decide (5 * t.1.val + t.2.val < 12) && decide (t ≠ (1, 4))) || decide (t = (3, 0))

private lemma inBaseFive_spec :
    #(Finset.univ.filter fun t ↦ inBaseFive t = true) = 12 ∧
      ∀ t : ZMod 5 × ZMod 5,
        (∃ u, inBaseFive u = true ∧ inBaseFive (t - u) = true) ↔ t ≠ (4, 4) := by
  decide

private lemma exists_fin_two_zmod_five_erase :
    ∃ B₀ : Finset (Fin 2 → ZMod 5),
      B₀ = ((piInitialSegment (n := fun _ : Fin 2 ↦ 5) (fun _ ↦ by decide) 12).erase ![1, 4]) ∪
        {![3, 0]} ∧
      #B₀ = 12 ∧ 2 • B₀ = Finset.univ.erase ![4, 4] := by
  let raw := Finset.univ.filter fun t : ZMod 5 × ZMod 5 ↦ inBaseFive t = true
  have h2raw : 2 • raw = Finset.univ.erase (4, 4) := by
    ext t
    simp only [two_nsmul, Finset.mem_add, raw, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true, ← inBaseFive_spec.2]
    exact ⟨fun ⟨u, hu, v, hv, huv⟩ ↦ ⟨u, hu, by rwa [← huv, add_sub_cancel_left]⟩,
      fun ⟨u, hu, htu⟩ ↦ ⟨u, hu, t - u, htu, add_sub_cancel u t⟩⟩
  refine ⟨raw.map prodTwoFiveEquiv.toEmbedding, ?_, ?_, ?_⟩
  · ext f
    have hval : mixedRadixValue (fun _ : Fin 2 ↦ 5) f = 5 * (f 0).val + (f 1).val := by
      rw [mixedRadixValue_succ, mixedRadixValue_fin_one]
      have hp1 : (∏ _ : Fin 1, 5) = 5 := by decide
      change (f 0).val * (∏ _ : Fin 1, 5) + (f 1).val = _
      rw [hp1]; ring
    simp only [raw, inBaseFive, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding,
      Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, mem_piInitialSegment_iff, hval]
    constructor
    · rintro ⟨⟨a, b⟩, (⟨hlt, hne⟩ | h30), rfl⟩
      · exact Or.inl ⟨fun hf ↦ hne (prodTwoFiveEquiv.injective hf), hlt⟩
      · exact Or.inr (congrArg prodTwoFiveEquiv h30)
    · rintro (⟨hne, hlt⟩ | rfl)
      · refine ⟨prodTwoFiveEquiv.symm f, Or.inl ⟨hlt, fun ht ↦ hne ?_⟩,
          prodTwoFiveEquiv.apply_symm_apply f⟩
        have hc := congrArg prodTwoFiveEquiv ht
        rwa [prodTwoFiveEquiv.apply_symm_apply] at hc
      · exact ⟨(3, 0), Or.inr rfl, rfl⟩
  · rw [Finset.card_map, inBaseFive_spec.1]
  · rw [map_nsmul_addEquiv prodTwoFiveEquiv 2 raw, h2raw,
      map_univ_erase_equiv prodTwoFiveEquiv.toEquiv]
    rfl

private lemma exists_elem_abelian_odd_erase {q r₀ : ℕ} (hq : 1 ≤ q) (hr₀ : 1 ≤ r₀)
    (hbase : ∃ (A₀ : Finset (Fin r₀ → ZMod (2 * q + 1))) (u₀ : Fin r₀ → ZMod (2 * q + 1)),
      #A₀ = ((2 * q + 1) ^ r₀ - 1) / 2 ∧ 2 • A₀ = Finset.univ.erase u₀) :
    ∀ {r : ℕ}, r₀ ≤ r →
      ∃ (A : Finset (Fin r → ZMod (2 * q + 1))) (u : Fin r → ZMod (2 * q + 1)),
        #A = ((2 * q + 1) ^ r - 1) / 2 ∧ 2 • A = Finset.univ.erase u := by
  have : NeZero (2 * q + 1) := ⟨by omega⟩
  intro r hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction k with
  | zero => simpa using hbase
  | succ k ih =>
    obtain ⟨B, u, hB_card, h2B⟩ := ih (Nat.le_add_right r₀ k)
    let m := r₀ + k
    have hm1 : 1 ≤ m := by omega
    have hcard_H : Fintype.card (Fin m → ZMod (2 * q + 1)) = (2 * q + 1) ^ m := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hodd_H : Odd (Fintype.card (Fin m → ZMod (2 * q + 1))) := by
      rw [hcard_H]; exact Odd.pow ⟨q, rfl⟩
    have hH3 : 3 ≤ Fintype.card (Fin m → ZMod (2 * q + 1)) := by
      rw [hcard_H]
      calc 3 ≤ 2 * q + 1 := by omega
        _ = (2 * q + 1) ^ 1 := (pow_one _).symm
        _ ≤ (2 * q + 1) ^ m := Nat.pow_le_pow_right (by omega) hm1
    have hstep := lift_zmod_odd_two_sumset_erase hq hodd_H hH3 (by rwa [hcard_H]) h2B
    let e := prodFinAddEquiv (ZMod (2 * q + 1)) m
    let B' : Finset (ZMod (2 * q + 1) × (Fin m → ZMod (2 * q + 1))) :=
      ((Finset.univ.filter fun x : ZMod (2 * q + 1) ↦ x.val < q) ×ˢ Finset.univ) ∪
        ({(q : ZMod (2 * q + 1))} ×ˢ B)
    refine ⟨B'.map e.toEmbedding, e (((2 * q : ℕ) : ZMod (2 * q + 1)), u), ?_, ?_⟩
    · rw [Finset.card_map, hstep.1, hcard_H]
      have hpow : (2 * q + 1) * (2 * q + 1) ^ m = (2 * q + 1) ^ (r₀ + (k + 1)) := by
        change (2 * q + 1) * (2 * q + 1) ^ m = (2 * q + 1) ^ (m + 1)
        rw [pow_succ']
      rw [hpow]
    · rw [map_nsmul_addEquiv e 2 B', hstep.2, map_univ_erase_equiv e.toEquiv]
      rfl

/-- For every `r ≥ 3`, `Fin r → ZMod 3` contains a subset `A` of size `(3 ^ r - 1) / 2` whose
`2`-fold sumset `2 • A` has size `3 ^ r - 1`. -/
theorem exists_elem_abelian_three_two_sumset_sub_one {r : ℕ} (hr : 3 ≤ r) :
    ∃ A : Finset (Fin r → ZMod 3), #A = (3 ^ r - 1) / 2 ∧ #(2 • A) = 3 ^ r - 1 := by
  obtain ⟨A₀, _, hA₀_card, h2A₀⟩ := exists_fin_three_zmod_three_erase
  obtain ⟨A, u, hA_card, h2A⟩ := exists_elem_abelian_odd_erase (q := 1) (r₀ := 3)
    (le_refl 1) (by omega) ⟨A₀, ![2, 2, 2], hA₀_card, h2A₀⟩ hr
  refine ⟨A, hA_card, ?_⟩
  rw [h2A, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

/-- For every `r ≥ 2`, `Fin r → ZMod 5` contains a subset `A` of size `(5 ^ r - 1) / 2` whose
`2`-fold sumset `2 • A` has size `5 ^ r - 1`. -/
theorem exists_elem_abelian_five_two_sumset_sub_one {r : ℕ} (hr : 2 ≤ r) :
    ∃ A : Finset (Fin r → ZMod 5), #A = (5 ^ r - 1) / 2 ∧ #(2 • A) = 5 ^ r - 1 := by
  obtain ⟨B₀, _, hB₀_card, h2B₀⟩ := exists_fin_two_zmod_five_erase
  obtain ⟨A, u, hA_card, h2A⟩ := exists_elem_abelian_odd_erase (q := 2) (r₀ := 2)
    (by omega) (by omega) ⟨B₀, ![4, 4], hB₀_card, h2B₀⟩ hr
  refine ⟨A, hA_card, ?_⟩
  rw [h2A, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

end ElemAbelianConstructions

/-! ### 3. Odd-Order Bounds and Exclusion of $n - 1$ for Exceptional Groups -/

section ExceptionalSpectra

private lemma odd_maxHIncompleteSumsetSizes_two_bounds {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (hn3 : 3 ≤ Fintype.card G) :
    Fintype.card G - 2 ∈ maxHIncompleteSumsetSizes G 2 ∧
      maxHIncompleteSumsetSizes G 2 ⊆ {Fintype.card G - 2, Fintype.card G - 1} := by
  classical
  have hcrit : hCriticalNumber G 2 - 1 = (Fintype.card G - 1) / 2 := by
    rw [prop_two_critical G]; obtain ⟨t, ht⟩ := hodd; omega
  refine ⟨?_, ?_⟩
  · obtain ⟨A, hA_card, h2A_card⟩ := exists_odd_two_incomplete_n_sub_two hodd hn3
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hinc : IsHIncomplete 2 A := (isHIncomplete_iff_card_lt hAne).mpr (by omega)
    exact mem_maxHIncompleteSumsetSizes_iff.mpr ⟨A, hinc, hA_card.trans hcrit.symm, h2A_card⟩
  · intro m hm
    obtain ⟨A, hinc, hA_max, rfl⟩ := mem_maxHIncompleteSumsetSizes_iff.mp hm
    let H := AddAction.stabilizer G (2 • A)
    let K := (2 • A).addStabilizer
    let d := Fintype.card (G ⧸ H)
    let k₁ := #(A.image (QuotientAddGroup.mk' H))
    let k₂ := #((2 • A).image (QuotientAddGroup.mk' H))
    have hlem : A + K = A ∧ (2 • A) + K = 2 • A ∧ #A = k₁ * #K ∧ #(2 • A) = k₂ * #K ∧
        Fintype.card G = d * #K ∧ 2 * k₁ - 2 + 1 ≤ k₂ ∧ k₂ < d :=
      lemma_k2_ge (by omega : 1 ≤ 2) hinc hA_max
    rcases hlem with ⟨_, _, hcardA, hcard2A, hcardG, hk2_ge, hk2_lt⟩
    have hA_eq : #A = (Fintype.card G - 1) / 2 := hA_max.trans hcrit
    have hn_eq : Fintype.card G = 2 * #A + 1 := by obtain ⟨t, ht⟩ := hodd; omega
    have hK_eq1 : #K = 1 := by
      by_contra hK_ne1
      have hK_pos : 0 < #K := Nat.pos_of_mul_pos_left (by rw [← hcardA]; omega)
      have hK_ge2 : 2 ≤ #K := by omega
      have hdiff_mul : (d - 2 * k₁) * #K = 1 := by
        calc (d - 2 * k₁) * #K = d * #K - (2 * k₁) * #K := Nat.sub_mul d (2 * k₁) #K
          _ = Fintype.card G - 2 * #A := by rw [← hcardG, mul_assoc 2 k₁ #K, ← hcardA]
          _ = 1 := by omega
      have hd_sub_pos : 1 ≤ d - 2 * k₁ := by
        by_contra h0; have : d - 2 * k₁ = 0 := by omega
        rw [this, zero_mul] at hdiff_mul; omega
      have hge2 : 2 ≤ (d - 2 * k₁) * #K := by
        calc 2 = 1 * 2 := (one_mul 2).symm
          _ ≤ (d - 2 * k₁) * #K := Nat.mul_le_mul hd_sub_pos hK_ge2
      omega
    rw [hK_eq1, mul_one] at hcardA hcard2A hcardG
    rw [hcard2A]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

private lemma odd_maxHIncompleteSumsetSizes_two_eq_singleton {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (hodd : Odd (Fintype.card G)) (hn3 : 3 ≤ Fintype.card G)
    (hno : ∀ A : Finset G, #A = Fintype.card G / 2 → #(2 • A) ≠ Fintype.card G - 1) :
    maxHIncompleteSumsetSizes G 2 = {Fintype.card G - 2} := by
  obtain ⟨hmem, hsub⟩ := odd_maxHIncompleteSumsetSizes_two_bounds hodd hn3
  refine Finset.Subset.antisymm (fun m hm ↦ ?_) (Finset.singleton_subset_iff.mpr hmem)
  have hm_cases := hsub hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm_cases ⊢
  rcases hm_cases with rfl | rfl
  · rfl
  · obtain ⟨A, _, hA_card, h2A_card⟩ := mem_maxHIncompleteSumsetSizes_iff.mp hm
    rw [prop_two_critical] at hA_card
    exact absurd h2A_card (hno A hA_card)

/-- In `ZMod 3`, the sumset-size spectrum of maximum-size `2`-incomplete subsets is `{1}`. -/
theorem maxHIncompleteSumsetSizes_zmod_three :
    maxHIncompleteSumsetSizes (ZMod 3) 2 = {1} := by
  have h := odd_maxHIncompleteSumsetSizes_two_eq_singleton (G := ZMod 3)
    (by rw [ZMod.card]; exact ⟨1, rfl⟩) (by rw [ZMod.card]) fun A hA_card h2A_card ↦ by
      rw [ZMod.card] at hA_card h2A_card
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA_card
      rw [two_nsmul, Finset.singleton_add_singleton, Finset.card_singleton] at h2A_card
      omega
  simpa [ZMod.card] using h

/-- In `ZMod 5`, the sumset-size spectrum of maximum-size `2`-incomplete subsets is `{3}`. -/
theorem maxHIncompleteSumsetSizes_zmod_five :
    maxHIncompleteSumsetSizes (ZMod 5) 2 = {3} := by
  have h := odd_maxHIncompleteSumsetSizes_two_eq_singleton (G := ZMod 5)
    (by rw [ZMod.card]; exact ⟨2, rfl⟩) (by rw [ZMod.card]; omega) fun A hA_card h2A_card ↦ by
      rw [ZMod.card] at hA_card h2A_card
      obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp hA_card
      have hsub3 : (2 : ℕ) • ({a, b} : Finset (ZMod 5)) ⊆ {a + a, a + b, b + b} := by
        intro x hx
        rw [two_nsmul] at hx
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
        rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv]
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inl (add_comm b a))
        · exact Or.inr (Or.inr rfl)
      have hle3 : #((2 : ℕ) • ({a, b} : Finset (ZMod 5))) ≤ 3 :=
        (Finset.card_le_card hsub3).trans
          ((Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1))
      omega
  simpa [ZMod.card] using h

private def antipodalRep : Fin 4 → (Fin 2 → ZMod 3) :=
  ![![0, 1], ![1, 0], ![1, 1], ![1, 2]]

private lemma mem_antipodal_pairs {x : Fin 2 → ZMod 3} (hx : x ≠ 0) :
    ∃ i : Fin 4, x = antipodalRep i ∨ x = -antipodalRep i := by
  revert hx x
  decide

private lemma antipodal_choice_cards (ε : Fin 4 → Bool) :
    #(Finset.univ.image fun i : Fin 4 ↦ if ε i then antipodalRep i else -antipodalRep i) = 4 ∧
      #(2 • (Finset.univ.image fun i : Fin 4 ↦
        if ε i then antipodalRep i else -antipodalRep i)) ≠ 8 := by
  revert ε
  decide

/-- In `Fin 2 → ZMod 3`, the sumset-size spectrum of maximum-size `2`-incomplete subsets is
`{7}`. -/
theorem maxHIncompleteSumsetSizes_fin_two_zmod_three :
    maxHIncompleteSumsetSizes (Fin 2 → ZMod 3) 2 = {7} := by
  have hcard9 : Fintype.card (Fin 2 → ZMod 3) = 9 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; rfl
  have h := odd_maxHIncompleteSumsetSizes_two_eq_singleton (G := Fin 2 → ZMod 3)
    (by rw [hcard9]; exact ⟨4, rfl⟩) (by rw [hcard9]; omega) fun A hA_card h2A_card ↦ by
      rw [hcard9] at hA_card h2A_card
      have hnot_univ : 2 • A ≠ Finset.univ := fun huniv ↦ by
        rw [huniv, Finset.card_univ, hcard9] at h2A_card; omega
      obtain ⟨x, hx_not⟩ : ∃ x : Fin 2 → ZMod 3, x ∉ 2 • A := by
        by_contra hall; push Not at hall
        exact hnot_univ (Finset.eq_univ_iff_forall.mpr hall)
      let B : Finset (Fin 2 → ZMod 3) := x +ᵥ A
      have hB_card : #B = 4 := (Finset.card_vadd_finset x A).trans hA_card
      have h2B_card : #(2 • B) = 8 := (card_nsmul_vadd_finset 2 x A).trans h2A_card
      have h0_not_2B : (0 : Fin 2 → ZMod 3) ∉ 2 • B := by
        rw [nsmul_vadd_finset, Finset.mem_vadd_finset]
        rintro ⟨y, hy, hy_eq⟩
        change (2 : ℕ) • x + y = 0 at hy_eq
        have helem3 := isElemAbelianPGroup_pi_zmod (by decide : Nat.Prime 3) 2
        have h3x : (3 : ℕ) • x = 0 := (isElemAbelianPGroup_iff.mp helem3).2 x
        have hyx : y = x := by
          calc y = (3 : ℕ) • x + y := by rw [h3x, zero_add]
            _ = x + ((2 : ℕ) • x + y) := by rw [succ_nsmul' x 2, add_assoc]
            _ = x := by rw [hy_eq, add_zero]
        exact hx_not (hyx ▸ hy)
      have h0_not_B : (0 : Fin 2 → ZMod 3) ∉ B := fun h0B ↦
        h0_not_2B (by rw [two_nsmul]; exact Finset.mem_add.mpr ⟨0, h0B, 0, h0B, add_zero 0⟩)
      have hneg_not_B : ∀ v ∈ B, -v ∉ B := fun v hv hnv ↦
        h0_not_2B (by rw [two_nsmul]; exact Finset.mem_add.mpr ⟨v, hv, -v, hnv, add_neg_cancel v⟩)
      let ε : Fin 4 → Bool := fun i ↦ decide (antipodalRep i ∈ B)
      let C := Finset.univ.image fun i : Fin 4 ↦ if ε i then antipodalRep i else -antipodalRep i
      have hBC_sub : B ⊆ C := by
        intro v hv
        obtain ⟨i, hi⟩ := mem_antipodal_pairs (fun hv0 ↦ h0_not_B (hv0 ▸ hv))
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
        rcases hi with rfl | rfl
        · simp [ε, hv]
        · have hnot : antipodalRep i ∉ B := fun hp ↦ hneg_not_B (antipodalRep i) hp hv
          simp [ε, hnot]
      have hBC : B = C := Finset.eq_of_subset_of_card_le hBC_sub (by
        rw [(antipodal_choice_cards ε).1, hB_card])
      rw [hBC] at h2B_card
      exact (antipodal_choice_cards ε).2 h2B_card
  rwa [hcard9] at h

end ExceptionalSpectra

/-! ### 4. Complete Odd-Order Classification of $S(G, 2)$ -/

section OddClassification

/-- When `G` is isomorphic to `ZMod 3`, `ZMod 5`, or `Fin 2 → ZMod 3`, the sumset-size spectrum
`maxHIncompleteSumsetSizes G 2` equals `{Fintype.card G - 2}`. -/
theorem maxHIncompleteSumsetSizes_two_of_odd_exceptional {G : Type*} [AddCommGroup G] [Fintype G]
    (hex : Nonempty (G ≃+ ZMod 3) ∨ Nonempty (G ≃+ ZMod 5) ∨
      Nonempty (G ≃+ (Fin 2 → ZMod 3))) :
    maxHIncompleteSumsetSizes G 2 = {Fintype.card G - 2} := by
  rcases hex with h | h | h
  · obtain ⟨e⟩ := h
    rw [maxHIncompleteSumsetSizes_congr e 2, Fintype.card_congr e.toEquiv, ZMod.card,
      maxHIncompleteSumsetSizes_zmod_three]
  · obtain ⟨e⟩ := h
    rw [maxHIncompleteSumsetSizes_congr e 2, Fintype.card_congr e.toEquiv, ZMod.card,
      maxHIncompleteSumsetSizes_zmod_five]
  · obtain ⟨e⟩ := h
    have hc : Fintype.card (Fin 2 → ZMod 3) = 9 := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; rfl
    rw [maxHIncompleteSumsetSizes_congr e 2, Fintype.card_congr e.toEquiv, hc,
      maxHIncompleteSumsetSizes_fin_two_zmod_three]

/-- For every finite additive abelian group `G` of odd order `n ≥ 2` not isomorphic to `ZMod 3`,
`ZMod 5`, or `Fin 2 → ZMod 3`, `maxHIncompleteSumsetSizes G 2 = {n - 2, n - 1}`. -/
theorem maxHIncompleteSumsetSizes_two_of_odd_nonexceptional {G : Type*} [AddCommGroup G]
    [Fintype G] (hodd : Odd (Fintype.card G)) (hn2 : 2 ≤ Fintype.card G)
    (hnot : ¬ (Nonempty (G ≃+ ZMod 3) ∨ Nonempty (G ≃+ ZMod 5) ∨
      Nonempty (G ≃+ (Fin 2 → ZMod 3)))) :
    maxHIncompleteSumsetSizes G 2 = {Fintype.card G - 2, Fintype.card G - 1} := by
  classical
  have hn3 : 3 ≤ Fintype.card G := by obtain ⟨t, ht⟩ := hodd; omega
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨hmem_sub2, hsub⟩ := odd_maxHIncompleteSumsetSizes_two_bounds hodd hn3
  refine Finset.Subset.antisymm hsub ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact hmem_sub2
  · have hcrit : hCriticalNumber G 2 - 1 = (Fintype.card G - 1) / 2 := by
      rw [prop_two_critical G]; obtain ⟨t, ht⟩ := hodd; omega
    suffices hex_wit : ∃ A : Finset G,
        #A = (Fintype.card G - 1) / 2 ∧ #(2 • A) = Fintype.card G - 1 by
      obtain ⟨A, hA_card, h2A_card⟩ := hex_wit
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hinc : IsHIncomplete 2 A := (isHIncomplete_iff_card_lt hAne).mpr (by omega)
      exact mem_maxHIncompleteSumsetSizes_iff.mpr ⟨A, hinc, hA_card.trans hcrit.symm, h2A_card⟩
    obtain ⟨r, m, ⟨e⟩, hm_gt1, _, hm_prod, hm_last⟩ := exists_invariantFactor_pi_zmod hn2
    have hm_pos : ∀ i, 0 < m i := fun i ↦ (hm_gt1 i).pos
    have hm_odd : ∀ i : Fin (r + 1), Odd (m i) := fun i ↦
      hodd.of_dvd_nat (hm_prod ▸ Finset.dvd_prod_of_mem m (Finset.mem_univ i))
    have hm_ge3 : ∀ i : Fin (r + 1), 3 ≤ m i := fun i ↦ by
      obtain ⟨t, ht⟩ := hm_odd i; have := hm_gt1 i; omega
    by_cases h7 : 7 ≤ m (Fin.last r)
    · have hdvd_two : ∀ i : Fin (r + 1), 2 ∣ m i - 1 := fun i ↦ by
        obtain ⟨t, ht⟩ := hm_odd i; exact ⟨t, by omega⟩
      obtain ⟨_, hdigits⟩ := mixedRadixDigits_pred_div hm_pos (by omega : 1 ≤ 2) hdvd_two
      let M := (Fintype.card G - 1) / 2
      have hM_eq : ((∏ j : Fin (r + 1), m j) - 1) / 2 = M := by rw [hm_prod]
      have hM_lt : M < ∏ i : Fin (r + 1), m i := by rw [hm_prod]; dsimp [M]; omega
      have hq_bound : ∀ i : Fin (r + 1), 2 * mixedRadixDigits m M i < m i := by
        intro i
        rw [← hM_eq, hdigits i, Nat.mul_div_cancel' (hdvd_two i)]
        have := hm_pos i; omega
      have hq3 : 3 ≤ mixedRadixDigits m M (Fin.last r) := by
        rw [← hM_eq, hdigits (Fin.last r)]; omega
      have hprops := (prop_initial_segments hm_pos e hM_lt (by omega : 1 ≤ 2) hq_bound).2 hq3
      refine ⟨modifiedInitialSegment hm_pos e M, hprops.1, ?_⟩
      rw [hprops.2]; obtain ⟨t, ht⟩ := hodd; dsimp [M]; omega
    · have hlast_3_or_5 : m (Fin.last r) = 3 ∨ m (Fin.last r) = 5 := by
        obtain ⟨t, ht⟩ := hm_odd (Fin.last r); have := hm_ge3 (Fin.last r); omega
      rcases hlast_3_or_5 with hlast3 | hlast5
      · have hexp3 : AddMonoid.exponent G = 3 := hm_last.symm.trans hlast3
        have helem : IsElemAbelianPGroup 3 G :=
          (isElemAbelianPGroup_nontrivial_iff_exponent_eq (by decide : Nat.Prime 3) G).mpr hexp3
        obtain ⟨_, s, hs1, ⟨e3⟩⟩ := (isElemAbelianPGroup_nontrivial_iff G).mp helem
        have hs_ge3 : 3 ≤ s := by
          by_contra hs_lt3
          rcases (show s = 1 ∨ s = 2 by omega) with rfl | rfl
          · exact hnot (Or.inl ⟨e3.trans (finOneAddEquiv (ZMod 3))⟩)
          · exact hnot (Or.inr (Or.inr ⟨e3⟩))
        obtain ⟨B, hB_card, h2B_card⟩ := exists_elem_abelian_three_two_sumset_sub_one hs_ge3
        have hcard_s : Fintype.card G = 3 ^ s := by
          rw [Fintype.card_congr e3.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
        exact ⟨B.map e3.symm.toEmbedding, by rw [Finset.card_map, hB_card, hcard_s],
          by rw [map_nsmul_addEquiv e3.symm 2 B, Finset.card_map, h2B_card, hcard_s]⟩
      · have hexp5 : AddMonoid.exponent G = 5 := hm_last.symm.trans hlast5
        have helem : IsElemAbelianPGroup 5 G :=
          (isElemAbelianPGroup_nontrivial_iff_exponent_eq (by decide : Nat.Prime 5) G).mpr hexp5
        obtain ⟨_, s, hs1, ⟨e5⟩⟩ := (isElemAbelianPGroup_nontrivial_iff G).mp helem
        have hs_ge2 : 2 ≤ s := by
          by_contra hs_lt2; have hs_eq1 : s = 1 := by omega
          subst hs_eq1; exact hnot (Or.inr (Or.inl ⟨e5.trans (finOneAddEquiv (ZMod 5))⟩))
        obtain ⟨B, hB_card, h2B_card⟩ := exists_elem_abelian_five_two_sumset_sub_one hs_ge2
        have hcard_s : Fintype.card G = 5 ^ s := by
          rw [Fintype.card_congr e5.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
        exact ⟨B.map e5.symm.toEmbedding, by rw [Finset.card_map, hB_card, hcard_s],
          by rw [map_nsmul_addEquiv e5.symm 2 B, Finset.card_map, h2B_card, hcard_s]⟩

/-- Complete classification of `maxHIncompleteSumsetSizes G 2` for finite additive abelian groups
`G` of odd order `n ≥ 2`: if `G` is isomorphic to `ZMod 3`, `ZMod 5`, or `Fin 2 → ZMod 3`, then
`maxHIncompleteSumsetSizes G 2 = {n - 2}`; for all other `G` of odd order `n ≥ 2`,
`maxHIncompleteSumsetSizes G 2 = {n - 2, n - 1}`. -/
theorem thm_h_eq_two_odd (G : Type*) [AddCommGroup G] [Fintype G] :
    ((Nonempty (G ≃+ ZMod 3) ∨ Nonempty (G ≃+ ZMod 5) ∨
        Nonempty (G ≃+ (Fin 2 → ZMod 3))) →
      maxHIncompleteSumsetSizes G 2 = {Fintype.card G - 2}) ∧
    (Odd (Fintype.card G) → 2 ≤ Fintype.card G →
      ¬ (Nonempty (G ≃+ ZMod 3) ∨ Nonempty (G ≃+ ZMod 5) ∨
        Nonempty (G ≃+ (Fin 2 → ZMod 3))) →
      maxHIncompleteSumsetSizes G 2 = {Fintype.card G - 2, Fintype.card G - 1}) :=
  ⟨maxHIncompleteSumsetSizes_two_of_odd_exceptional,
    maxHIncompleteSumsetSizes_two_of_odd_nonexceptional⟩

end OddClassification

end Papers.arxiv_2211_13678
