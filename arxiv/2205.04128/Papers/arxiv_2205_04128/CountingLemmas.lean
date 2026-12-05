module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fang-Yu Ma, "A Note on Additive
   Complements", arXiv:2205.04128, https://arxiv.org/abs/2205.04128. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04128.AlternatingSums

/-!
# Counting Formulas and Linear Fractional Monotonicity (Section 3 of `arxiv-2205.04128`)

This module proves the first half of Section 3 of Fang-Yu Ma's *A Note on Additive Complements*
(`arXiv:2205.04128`):

1. **Lemma 3.1**: unique finite mixed-radix representation for positive integers.
2. **Exact Cantor counting formulas & Lemma 3.2**: exact formulas for `A(x)` and `B(x)` on
   finite even/odd radix expansions and interval complements, yielding
   `A(y_k) B(y_k) / y_k = 2 / (1 + D_{2k}^*)` and `A(z_k) B(z_k) / z_k = 2 / (1 + D_{2k+1}^*)`.
3. **Lemma 3.3**: monotonicity of linear fractional functions `(a₁ x + b₁) / (a₂ x + b₂)`.

## Main declarations

- `Papers.arxiv_2205_04128.IsAdmissibleRadix.existsUnique_finite_radix_repr`: Lemma 3.1.
- `Papers.arxiv_2205_04128.IsAdmissibleRadix.compA_natCount_eq`,
  `Papers.arxiv_2205_04128.IsAdmissibleRadix.compB_natCount_eq`: exact counts at even/odd
  mixed-radix expansions.
- `Papers.arxiv_2205_04128.IsAdmissibleRadix.compB_natCount_of_between`,
  `Papers.arxiv_2205_04128.IsAdmissibleRadix.compA_natCount_of_between`: exact complementary
  counts between consecutive `a_m`.
- `Papers.arxiv_2205_04128.IsAdmissibleRadix.ratioAB_seqY`,
  `Papers.arxiv_2205_04128.IsAdmissibleRadix.ratioAB_seqZ`: Lemma 3.2.
- `Papers.arxiv_2205_04128.linear_frac_int_le`: Lemma 3.3.

## Source correspondence

Corresponds to Lemmas 3.1–3.3 in `main.tex` (`arXiv:2205.04128`).

## Formalization Notes

None in this module (Lemmas 3.4 and 3.5 are handled in `ExtremalEven.lean` and
`ExtremalOdd.lean`).
-/

public section

namespace Papers.arxiv_2205_04128

/-! ### 1. Lemma 3.1: unique mixed-radix representation -/

section Lemma31

private lemma sum_finsupp_single_apply {ι : Type*} (s : Finset ι) (f g : ι → ℕ) (j : ℕ) :
    (∑ i ∈ s, Finsupp.single (f i) (g i)) j = ∑ i ∈ s, (Finsupp.single (f i) (g i)) j := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]

private lemma sum_finsupp_single_eval {ι : Type*} {b : ℕ → ℕ} (hb0 : b 0 = 1) (s : Finset ι)
    (f g : ι → ℕ) :
    Nat.mixedRadixEval (shiftRadix b) (∑ i ∈ s, Finsupp.single (f i) (g i)) =
      ∑ i ∈ s, g i * seqA b (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Nat.mixedRadixEval_def,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    have h1 : Nat.mixedRadixEval (shiftRadix b) (Finsupp.single (f a) (g a)) =
        g a * seqA b (f a) := by
      rw [Nat.mixedRadixEval_single, seqA_eq_mixedRadixProd hb0]
    rw [← Nat.mixedRadixEval_def, ← Nat.mixedRadixEval_def, h1, ih, Finset.sum_insert ha]

/-- Every positive integer `m` has a unique finite mixed-radix representation
`∑ j ≤ n, ε j * a_j` with `0 ≤ ε j ≤ b (j + 1) - 1` and `0 < ε n`. -/
theorem IsAdmissibleRadix.existsUnique_finite_radix_repr {b : ℕ → ℕ} (hb : IsAdmissibleRadix b)
    {m : ℕ} (hm : 0 < m) :
    (∃ (n : ℕ) (ε : ℕ → ℕ), (∀ j ≤ n, ε j ≤ b (j + 1) - 1) ∧ 0 < ε n ∧
        ∑ j ∈ Finset.range (n + 1), ε j * seqA b j = m) ∧
      (∀ (n₁ n₂ : ℕ) (ε₁ ε₂ : ℕ → ℕ),
        (∀ j ≤ n₁, ε₁ j ≤ b (j + 1) - 1) → 0 < ε₁ n₁ →
        ∑ j ∈ Finset.range (n₁ + 1), ε₁ j * seqA b j = m →
        (∀ j ≤ n₂, ε₂ j ≤ b (j + 1) - 1) → 0 < ε₂ n₂ →
        ∑ j ∈ Finset.range (n₂ + 1), ε₂ j * seqA b j = m →
        n₁ = n₂ ∧ ∀ j ≤ n₁, ε₁ j = ε₂ j) := by
  classical
  have hm_pos : ∀ i, 0 < shiftRadix b i := fun i ↦ Nat.zero_lt_of_lt (hb.two_le_shiftRadix i)
  constructor
  · obtain ⟨d, ⟨hd_lt, hd_eval⟩, _⟩ := Nat.existsUnique_mixedRadixEval hb.two_le_shiftRadix m
    have hsupp_ne : d.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hempty
      subst hempty
      simp only [Nat.mixedRadixEval_zero] at hd_eval
      omega
    let n : ℕ := d.support.max' hsupp_ne
    refine ⟨n, d, fun j _ ↦ ?_, ?_, ?_⟩
    · have hlt := hd_lt j; rw [shiftRadix_apply] at hlt; exact Nat.le_pred_of_lt hlt
    · exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.max'_mem d.support hsupp_ne))
    · have hsub : d.support ⊆ Finset.range (n + 1) := fun j hj ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' d.support j hj))
      rw [← hd_eval, Nat.mixedRadixEval_def,
        Finsupp.sum_of_support_subset d hsub (fun j c ↦ c * Nat.mixedRadixProd (shiftRadix b) j)
          (fun _ _ ↦ zero_mul _)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [seqA_eq_mixedRadixProd hb.zero_eq j]
  · intro n₁ n₂ ε₁ ε₂ hε₁_le hε₁_pos hsum₁ hε₂_le hε₂_pos hsum₂
    let mkD : ℕ → (ℕ → ℕ) → (ℕ →₀ ℕ) := fun n ε ↦
      ∑ j ∈ Finset.range (n + 1), Finsupp.single j (ε j)
    have hmkD_apply : ∀ n ε i, mkD n ε i = if i ≤ n then ε i else 0 := fun n ε i ↦ by
      dsimp only [mkD]
      rw [sum_finsupp_single_apply]
      split_ifs with hi
      · refine (Finset.sum_eq_single i (fun j _ hne ↦ by simp [hne])
          (fun hmem ↦ (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).elim)).trans ?_
        simp
      · exact Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_range] at hj
          simp [show j ≠ i by omega]
    have hd₁_lt : ∀ i, mkD n₁ ε₁ i < shiftRadix b i := fun i ↦ by
      rw [hmkD_apply]; split_ifs with hi
      · have hle := hε₁_le i hi
        have h2 := hb.two_le_shiftRadix i
        rw [shiftRadix_apply] at h2 ⊢; omega
      · exact hm_pos i
    have hd₂_lt : ∀ i, mkD n₂ ε₂ i < shiftRadix b i := fun i ↦ by
      rw [hmkD_apply]; split_ifs with hi
      · have hle := hε₂_le i hi
        have h2 := hb.two_le_shiftRadix i
        rw [shiftRadix_apply] at h2 ⊢; omega
      · exact hm_pos i
    have heq_d : mkD n₁ ε₁ = mkD n₂ ε₂ :=
      Nat.injOn_mixedRadixEval hb.two_le_shiftRadix hd₁_lt hd₂_lt (by
        dsimp only [mkD]
        rw [sum_finsupp_single_eval hb.zero_eq, sum_finsupp_single_eval hb.zero_eq, hsum₁, hsum₂])
    have hn₁₂ : n₁ ≤ n₂ := by
      by_contra hlt
      have h1 : mkD n₁ ε₁ n₁ = ε₁ n₁ := by rw [hmkD_apply]; simp
      have h2 : mkD n₂ ε₂ n₁ = 0 := by rw [hmkD_apply]; simp [show ¬ n₁ ≤ n₂ by omega]
      rw [heq_d] at h1; omega
    have hn₂₁ : n₂ ≤ n₁ := by
      by_contra hlt
      have h1 : mkD n₁ ε₁ n₂ = 0 := by rw [hmkD_apply]; simp [show ¬ n₂ ≤ n₁ by omega]
      have h2 : mkD n₂ ε₂ n₂ = ε₂ n₂ := by rw [hmkD_apply]; simp
      rw [heq_d] at h1; omega
    have hn : n₁ = n₂ := le_antisymm hn₁₂ hn₂₁
    refine ⟨hn, fun j hj ↦ ?_⟩
    have hcon := DFunLike.congr_fun heq_d j
    rw [hmkD_apply, hmkD_apply] at hcon
    split_ifs at hcon <;> try exact hcon
    omega

end Lemma31

/-! ### 2. Exact counting formulas and Lemma 3.2 -/

section ExactCounting

private def radixBox (c : ℕ → ℕ) (k : ℕ) : Finset (Fin (k + 1) → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.range (c (i : ℕ))

private lemma radixBox_card (c : ℕ → ℕ) (k : ℕ) :
    (radixBox c k).card = ∏ i ∈ Finset.range (k + 1), c i := by
  dsimp only [radixBox]
  rw [Fintype.card_piFinset]
  simp only [Finset.card_range]
  exact Fin.prod_univ_eq_prod_range c (k + 1)

private lemma radixBox_filter_card_eq (c v ε : ℕ → ℕ)
    (hstrict : ∀ k, ∑ i ∈ Finset.range k, (c i - 1) * v i < v k)
    (k : ℕ) (hc : ∀ j ≤ k, 1 ≤ c j) (hε : ∀ j ≤ k, ε j < c j) :
    ((radixBox c k).filter fun η ↦
        ∑ i : Fin (k + 1), η i * v (i : ℕ) ≤ ∑ j ∈ Finset.range (k + 1), ε j * v j).card =
      1 + ∑ j ∈ Finset.range (k + 1), ε j * ∏ i ∈ Finset.range j, c i := by
  classical
  induction k with
  | zero =>
    have hv0 : 0 < v 0 := by simpa using hstrict 0
    have hbij : ((radixBox c 0).filter fun η ↦
          ∑ i : Fin 1, η i * v (i : ℕ) ≤ ∑ j ∈ Finset.range 1, ε j * v j).card =
        (Finset.range (ε 0 + 1)).card := by
      refine Finset.card_bij (fun η _ ↦ η 0) ?_ ?_ ?_
      · intro η hη
        rw [Finset.mem_filter] at hη
        have hle : η 0 * v 0 ≤ ε 0 * v 0 := by simpa using hη.2
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_right hle hv0))
      · intro η₁ _ η₂ _ heq
        ext i; obtain rfl := Fin.fin_one_eq_zero i; exact heq
      · intro a ha
        rw [Finset.mem_range] at ha
        refine ⟨fun _ ↦ a, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
        · dsimp only [radixBox]; rw [Fintype.mem_piFinset]
          intro i; obtain rfl := Fin.fin_one_eq_zero i
          simp only [Fin.val_zero]
          exact Finset.mem_range.mpr (by have := hε 0 le_rfl; omega)
        · simpa using Nat.mul_le_mul_right (v 0) (Nat.lt_succ_iff.mp ha)
    rw [hbij, Finset.card_range]
    simp; omega
  | succ k ih =>
    have ih' := ih (fun j hj ↦ hc j (by omega)) (fun j hj ↦ hε j (by omega))
    have hη_sum_lt : ∀ η ∈ radixBox c k, ∑ i : Fin (k + 1), η i * v (i : ℕ) < v (k + 1) := by
      intro η hη
      calc ∑ i : Fin (k + 1), η i * v (i : ℕ)
          ≤ ∑ i : Fin (k + 1), (c (i : ℕ) - 1) * v (i : ℕ) :=
            Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _
              (Nat.le_pred_of_lt (Finset.mem_range.mp (Fintype.mem_piFinset.mp hη i)))
        _ = ∑ j ∈ Finset.range (k + 1), (c j - 1) * v j :=
            Fin.sum_univ_eq_sum_range (fun j ↦ (c j - 1) * v j) (k + 1)
        _ < v (k + 1) := hstrict (k + 1)
    have hε_lt : ∑ j ∈ Finset.range (k + 1), ε j * v j < v (k + 1) := by
      refine lt_of_le_of_lt (Finset.sum_le_sum fun j hj ↦ ?_) (hstrict (k + 1))
      rw [Finset.mem_range] at hj
      exact Nat.mul_le_mul_right (v j) (Nat.le_pred_of_lt (hε j (by omega)))
    let S₁ : Finset ((Fin (k + 1) → ℕ) × ℕ) :=
      radixBox c k ×ˢ Finset.range (ε (k + 1))
    let S₂ : Finset ((Fin (k + 1) → ℕ) × ℕ) :=
      ((radixBox c k).filter fun η ↦
          ∑ i : Fin (k + 1), η i * v (i : ℕ) ≤ ∑ j ∈ Finset.range (k + 1), ε j * v j) ×ˢ
        {ε (k + 1)}
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      rintro ⟨η, t⟩ h1 h2
      rw [Finset.mem_product, Finset.mem_range] at h1
      rw [Finset.mem_product, Finset.mem_singleton] at h2
      omega
    have hsplit_sum : ∀ η : Fin (k + 2) → ℕ,
        ∑ i : Fin (k + 2), η i * v (i : ℕ) =
          (∑ i : Fin (k + 1), Fin.init η i * v (i : ℕ)) +
            η (Fin.last (k + 1)) * v (k + 1) := fun η ↦ by
      rw [Fin.sum_univ_castSucc]; rfl
    have hcard_target : ((radixBox c (k + 1)).filter fun η ↦
          ∑ i : Fin (k + 2), η i * v (i : ℕ) ≤
            ∑ j ∈ Finset.range (k + 2), ε j * v j).card =
        (S₁ ∪ S₂).card := by
      refine Finset.card_bij (fun η _ ↦ (Fin.init η, η (Fin.last (k + 1)))) ?_ ?_ ?_
      · intro η hη
        rw [Finset.mem_filter] at hη
        rcases hη with ⟨hη_box, hη_le⟩
        have hη_mem : ∀ i : Fin (k + 2), η i < c (i : ℕ) := fun i ↦
          Finset.mem_range.mp (Fintype.mem_piFinset.mp hη_box i)
        have hinit_mem : Fin.init η ∈ radixBox c k := by
          dsimp only [radixBox]; rw [Fintype.mem_piFinset]
          intro i; exact Finset.mem_range.mpr (hη_mem i.castSucc)
        have hinit_lt := hη_sum_lt (Fin.init η) hinit_mem
        rw [hsplit_sum η, Finset.sum_range_succ] at hη_le
        have ht_le : η (Fin.last (k + 1)) ≤ ε (k + 1) := by
          by_contra hgt
          have h1 : (ε (k + 1) + 1) * v (k + 1) ≤ η (Fin.last (k + 1)) * v (k + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [add_mul, one_mul] at h1
          omega
        rw [Finset.mem_union]
        rcases Nat.lt_or_eq_of_le ht_le with hlt | heq
        · left; exact Finset.mem_product.mpr ⟨hinit_mem, Finset.mem_range.mpr hlt⟩
        · right; rw [heq] at hη_le
          refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hinit_mem, ?_⟩, ?_⟩
          · dsimp only; omega
          · exact Finset.mem_singleton.mpr heq
      · intro η₁ _ η₂ _ heq
        rcases Prod.ext_iff.mp heq with ⟨h1, h2⟩
        dsimp only at h1 h2
        rw [← Fin.snoc_init_self η₁, ← Fin.snoc_init_self η₂, h1, h2]
      · rintro ⟨η, t⟩ hp
        have hbox : Fin.snoc η t ∈ radixBox c (k + 1) := by
          dsimp only [radixBox]; rw [Fintype.mem_piFinset]
          intro i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · rw [Fin.snoc_last]; simp only [Fin.val_last]
            rcases Finset.mem_union.mp hp with h1 | h2
            · simp only [S₁, Finset.mem_product, Finset.mem_range] at h1
              exact Finset.mem_range.mpr (lt_trans h1.2 (hε (k + 1) le_rfl))
            · simp only [S₂, Finset.mem_product, Finset.mem_singleton] at h2
              rw [h2.2]; exact Finset.mem_range.mpr (hε (k + 1) le_rfl)
          · rw [Fin.snoc_castSucc]; simp only [Fin.val_castSucc]
            rcases Finset.mem_union.mp hp with h1 | h2
            · simp only [S₁, Finset.mem_product] at h1
              exact Fintype.mem_piFinset.mp h1.1 j
            · simp only [S₂, Finset.mem_product, Finset.mem_filter] at h2
              exact Fintype.mem_piFinset.mp h2.1.1 j
        refine ⟨Fin.snoc η t, Finset.mem_filter.mpr ⟨hbox, ?_⟩, ?_⟩
        · rw [hsplit_sum, Fin.init_snoc, Fin.snoc_last, Finset.sum_range_succ]
          rcases Finset.mem_union.mp hp with h1 | h2
          · simp only [S₁, Finset.mem_product, Finset.mem_range] at h1
            have hlt := hη_sum_lt η h1.1
            have hmul : (t + 1) * v (k + 1) ≤ ε (k + 1) * v (k + 1) :=
              Nat.mul_le_mul_right _ h1.2
            rw [add_mul, one_mul] at hmul
            omega
          · simp only [S₂, Finset.mem_product, Finset.mem_filter, Finset.mem_singleton] at h2
            rw [h2.2]; exact Nat.add_le_add_right h2.1.2 _
        · ext1 <;> simp [Fin.init_snoc, Fin.snoc_last]
    rw [hcard_target, Finset.card_union_of_disjoint hdisj]
    dsimp only [S₁, S₂]
    rw [Finset.card_product, Finset.card_range, radixBox_card,
      Finset.card_product, Finset.card_singleton, mul_one, ih',
      Finset.sum_range_succ (fun j ↦ ε j * ∏ i ∈ Finset.range j, c i) (k + 1)]
    ring

private lemma strict_parity_prefix_lt {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) (p : ℕ) (hp : p < 2)
    (k : ℕ) :
    ∑ i ∈ Finset.range k, (b (2 * i + 1 + p) - 1) * seqA b (2 * i + p) < seqA b (2 * k + p) := by
  let d : ℕ →₀ ℕ := ∑ i ∈ Finset.range k, Finsupp.single (2 * i + p) (b (2 * i + 1 + p) - 1)
  have hd_lt : ∀ j, d j < shiftRadix b j := fun j ↦ by
    dsimp only [d]; rw [sum_finsupp_single_apply]
    by_cases hj : j % 2 = p ∧ p ≤ j ∧ (j - p) / 2 < k
    · rcases hj with ⟨hmod, hpj, hlt⟩
      have hsub : (∑ i ∈ Finset.range k,
            Finsupp.single (2 * i + p) (b (2 * i + 1 + p) - 1) j) =
          b (j + 1) - 1 := by
        refine (Finset.sum_eq_single ((j - p) / 2) (fun i _ hne ↦ ?_) (fun hmem ↦ ?_)).trans ?_
        · simp [show 2 * i + p ≠ j by omega]
        · exact (hmem (Finset.mem_range.mpr hlt)).elim
        · simp [show 2 * ((j - p) / 2) + p = j by omega,
            show 2 * ((j - p) / 2) + 1 + p = j + 1 by omega]
      rw [hsub, shiftRadix_apply]
      have h2 := hb.two_le (show 1 ≤ j + 1 by omega); omega
    · have hz : (∑ i ∈ Finset.range k, Finsupp.single (2 * i + p) (b (2 * i + 1 + p) - 1) j) =
          0 := Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_range] at hi
        simp only [Finsupp.single_apply, ite_eq_right_iff]
        intro heq; exfalso; apply hj; exact ⟨by omega, by omega, by omega⟩
      rw [hz]; exact Nat.zero_lt_of_lt (hb.two_le_shiftRadix j)
  have hsupp : ∀ j ≥ 2 * k + p, d j = 0 := fun j hj ↦ by
    dsimp only [d]; rw [sum_finsupp_single_apply]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_range] at hi; simp [show 2 * i + p ≠ j by omega]
  have heval : Nat.mixedRadixEval (shiftRadix b) d =
      ∑ i ∈ Finset.range k, (b (2 * i + 1 + p) - 1) * seqA b (2 * i + p) := by
    dsimp only [d]; exact sum_finsupp_single_eval hb.zero_eq _ _ _
  rw [← heval, seqA_eq_mixedRadixProd hb.zero_eq]
  exact Nat.mixedRadixEval_lt_mixedRadixProd hd_lt hsupp
    fun i _ ↦ Nat.zero_lt_of_lt (hb.two_le_shiftRadix i)

private lemma seqA_le_mixedRadixEval {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) {d : ℕ →₀ ℕ}
    {i m : ℕ} (hm : m ≤ i) (hd : d i ≠ 0) :
    seqA b m ≤ Nat.mixedRadixEval (shiftRadix b) d := by
  have hpos : 1 ≤ d i := Nat.pos_of_ne_zero hd
  have hterm : d i * Nat.mixedRadixProd (shiftRadix b) i ≤
      Nat.mixedRadixEval (shiftRadix b) d := by
    rw [Nat.mixedRadixEval_def, Finsupp.sum]
    refine Finset.single_le_sum
      (f := fun r ↦ d r * Nat.mixedRadixProd (shiftRadix b) r)
      (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hd)
  have hmono : seqA b m ≤ seqA b i := hb.seqA_mono hm
  rw [seqA_eq_mixedRadixProd hb.zero_eq i] at hmono
  exact hmono.trans (le_trans (Nat.le_mul_of_pos_left _ hpos) hterm)

private lemma natCount_parity_aux {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) (p : ℕ) (hp : p < 2)
    (S : Set ℕ) (hS_iff : ∀ a, a ∈ S ↔ ∃ d : ℕ →₀ ℕ, (∀ i, d i < shiftRadix b i) ∧
      (∀ i, i % 2 ≠ p → d i = 0) ∧ Nat.mixedRadixEval (shiftRadix b) d = a)
    {k : ℕ} {ε : ℕ → ℕ} (hε : ∀ j ≤ k, ε j ≤ b (2 * j + 1 + p) - 1) :
    S.natCount (∑ j ∈ Finset.range (k + 1), ε j * seqA b (2 * j + p)) =
      1 + ∑ j ∈ Finset.range (k + 1), ε j * ∏ i ∈ Finset.range j, b (2 * i + 1 + p) := by
  classical
  let c : ℕ → ℕ := fun i ↦ b (2 * i + 1 + p)
  let v : ℕ → ℕ := fun i ↦ seqA b (2 * i + p)
  let x : ℕ := ∑ j ∈ Finset.range (k + 1), ε j * v j
  have hc_ge1 : ∀ j, 1 ≤ c j := fun j ↦ Nat.one_le_of_lt (hb.two_le (by omega))
  have hε_lt : ∀ j ≤ k, ε j < c j := fun j hj ↦ by
    have hle := hε j hj; have h2 := hb.two_le (show 1 ≤ 2 * j + 1 + p by omega)
    dsimp only [c]; omega
  have hx_lt : x < seqA b (2 * k + 1 + p) := by
    have hle : x ≤ ∑ j ∈ Finset.range (k + 1), (c j - 1) * v j :=
      Finset.sum_le_sum fun j hj ↦
        Nat.mul_le_mul_right _ (hε j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    have hlt_k : ∑ j ∈ Finset.range k, (c j - 1) * v j < seqA b (2 * k + p) :=
      strict_parity_prefix_lt hb p hp k
    dsimp only [c, v] at hle hlt_k
    rw [Finset.sum_range_succ] at hle
    rw [show 2 * k + 1 + p = (2 * k + p) + 1 by omega, seqA_succ]
    have h1 : 1 ≤ b (2 * k + 1 + p) := hc_ge1 k
    calc x ≤ (∑ j ∈ Finset.range k, (b (2 * j + 1 + p) - 1) * seqA b (2 * j + p)) +
          (b (2 * k + 1 + p) - 1) * seqA b (2 * k + p) := hle
      _ < seqA b (2 * k + p) + (b (2 * k + 1 + p) - 1) * seqA b (2 * k + p) := by omega
      _ = b (2 * k + 1 + p) * seqA b (2 * k + p) := by
        nth_rw 1 [← one_mul (seqA b (2 * k + p))]; rw [← add_mul, Nat.add_sub_of_le h1]
      _ = seqA b (2 * k + p) * b (2 * k + p + 1) := by
        rw [mul_comm, show 2 * k + 1 + p = 2 * k + p + 1 by omega]
  let mkF : (Fin (k + 1) → ℕ) → (ℕ →₀ ℕ) := fun η ↦
    ∑ i : Fin (k + 1), Finsupp.single (2 * (i : ℕ) + p) (η i)
  have hmkF_apply : ∀ η j,
      mkF η j = if h : j % 2 = p ∧ p ≤ j ∧ (j - p) / 2 < k + 1 then
        η ⟨(j - p) / 2, h.2.2⟩ else 0 := fun η j ↦ by
    dsimp only [mkF]; rw [sum_finsupp_single_apply]
    split_ifs with hj
    · refine (Finset.sum_eq_single ⟨(j - p) / 2, hj.2.2⟩ (fun i _ hne ↦ ?_) (by simp)).trans ?_
      · simp only [Finsupp.single_apply, ite_eq_right_iff]
        intro heq; exfalso; apply hne; ext1; dsimp only; omega
      · simp [show 2 * ((j - p) / 2) + p = j by omega]
    · exact Finset.sum_eq_zero fun i _ ↦ by
        simp only [Finsupp.single_apply, ite_eq_right_iff]
        intro heq; exfalso; apply hj; exact ⟨by omega, by omega, by have := i.isLt; omega⟩
  have hmkF_eval : ∀ η, Nat.mixedRadixEval (shiftRadix b) (mkF η) =
      ∑ i : Fin (k + 1), η i * v (i : ℕ) := fun η ↦ by
    dsimp only [mkF]; exact sum_finsupp_single_eval hb.zero_eq Finset.univ _ _
  have hmkF_lt : ∀ η ∈ radixBox c k, ∀ j, mkF η j < shiftRadix b j := fun η hη j ↦ by
    rw [hmkF_apply]; split_ifs with hj
    · have hlt := Finset.mem_range.mp (Fintype.mem_piFinset.mp hη ⟨(j - p) / 2, hj.2.2⟩)
      dsimp only [c] at hlt
      rw [shiftRadix_apply, show j + 1 = 2 * ((j - p) / 2) + 1 + p by omega]; exact hlt
    · exact Nat.zero_lt_of_lt (hb.two_le_shiftRadix j)
  let F : Finset (Fin (k + 1) → ℕ) :=
    (radixBox c k).filter fun η ↦ ∑ i : Fin (k + 1), η i * v (i : ℕ) ≤ x
  have hncard : (F : Set (Fin (k + 1) → ℕ)).ncard = (S ∩ Set.Iic x).ncard := by
    refine Set.ncard_congr (fun η _ ↦ ∑ i : Fin (k + 1), η i * v (i : ℕ)) ?_ ?_ ?_
    · intro η hη
      rw [Finset.mem_coe, Finset.mem_filter] at hη
      refine ⟨(hS_iff _).mpr ⟨mkF η, hmkF_lt η hη.1, fun j hj ↦ ?_, hmkF_eval η⟩, hη.2⟩
      rw [hmkF_apply]; split_ifs with hcond
      · exact (hj hcond.1).elim
      · rfl
    · intro η₁ η₂ hη₁ hη₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hη₁ hη₂
      have heq_eval : Nat.mixedRadixEval (shiftRadix b) (mkF η₁) =
          Nat.mixedRadixEval (shiftRadix b) (mkF η₂) := by
        rw [hmkF_eval, hmkF_eval]; exact heq
      have hd_eq := Nat.injOn_mixedRadixEval hb.two_le_shiftRadix
        (hmkF_lt η₁ hη₁.1) (hmkF_lt η₂ hη₂.1) heq_eval
      ext i
      have hi := DFunLike.congr_fun hd_eq (2 * (i : ℕ) + p)
      rw [hmkF_apply, hmkF_apply] at hi
      have hcond : (2 * (i : ℕ) + p) % 2 = p ∧ p ≤ 2 * (i : ℕ) + p ∧
          (2 * (i : ℕ) + p - p) / 2 < k + 1 := ⟨by omega, by omega, by have := i.isLt; omega⟩
      simp only [hcond] at hi
      have hidx : (⟨(2 * (i : ℕ) + p - p) / 2, hcond.2.2⟩ : Fin (k + 1)) = i :=
        Fin.ext (by dsimp only; omega)
      simpa [hidx] using hi
    · rintro a ⟨haS, hax⟩
      obtain ⟨d, hd_lt, hd_par, rfl⟩ := (hS_iff a).mp haS
      have hd_zero : ∀ j > k, d (2 * j + p) = 0 := fun j hj ↦ by
        by_contra hnz
        have hge := seqA_le_mixedRadixEval hb (m := 2 * k + 1 + p) (by omega) hnz
        have : Nat.mixedRadixEval (shiftRadix b) d ≤ x := hax
        omega
      let η : Fin (k + 1) → ℕ := fun i ↦ d (2 * (i : ℕ) + p)
      have hη_box : η ∈ radixBox c k := by
        dsimp only [radixBox]; rw [Fintype.mem_piFinset]
        intro i; dsimp only [η, c]
        have hlt := hd_lt (2 * (i : ℕ) + p)
        rw [shiftRadix_apply, show 2 * (i : ℕ) + p + 1 = 2 * (i : ℕ) + 1 + p by omega] at hlt
        exact Finset.mem_range.mpr hlt
      have hη_eval : ∑ i : Fin (k + 1), η i * v (i : ℕ) = Nat.mixedRadixEval (shiftRadix b) d := by
        rw [← hmkF_eval]
        congr 1
        ext j
        rw [hmkF_apply]; split_ifs with hj
        · dsimp only [η]; rw [show 2 * ((j - p) / 2) + p = j by omega]
        · by_cases hmod : j % 2 = p
          · have hge : k < (j - p) / 2 := by omega
            rw [show j = 2 * ((j - p) / 2) + p by omega]
            exact (hd_zero _ hge).symm
          · exact (hd_par j hmod).symm
      refine ⟨η, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hη_box, ?_⟩), hη_eval⟩
      rw [hη_eval]; exact hax
  rw [Set.natCount_def, ← hncard, Set.ncard_coe_finset]
  exact radixBox_filter_card_eq c v ε (strict_parity_prefix_lt hb p hp) k
    (fun j _ ↦ hc_ge1 j) hε_lt

/-- Exact count of `compA b` at `x = ∑ j ≤ k, ε j * a_{2j}` (`ε j ≤ b_{2j+1} - 1`). -/
theorem IsAdmissibleRadix.compA_natCount_eq {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) {k : ℕ}
    {ε : ℕ → ℕ} (hε : ∀ j ≤ k, ε j ≤ b (2 * j + 1) - 1) :
    (compA b).natCount (∑ j ∈ Finset.range (k + 1), ε j * seqA b (2 * j)) =
      1 + ∑ j ∈ Finset.range (k + 1), ε j * ∏ i ∈ Finset.range j, b (2 * i + 1) := by
  have hS : ∀ a, a ∈ compA b ↔ ∃ d : ℕ →₀ ℕ, (∀ i, d i < shiftRadix b i) ∧
      (∀ i, i % 2 ≠ 0 → d i = 0) ∧ Nat.mixedRadixEval (shiftRadix b) d = a := fun a ↦ by
    rw [compA_def, Set.mem_mixedRadixEvenSet_iff]
    constructor <;> rintro ⟨d, h1, h2, h3⟩
    · refine ⟨d, h1, fun i hi ↦ ?_, h3⟩
      rw [show i = 2 * (i / 2) + 1 by omega]; exact h2 (i / 2)
    · exact ⟨d, h1, fun i ↦ h2 (2 * i + 1) (by omega), h3⟩
  simpa using natCount_parity_aux hb 0 (by decide) (compA b) hS hε

/-- Exact count of `compB b` at `x = ∑ j ≤ k, ε j * a_{2j+1}` (`ε j ≤ b_{2j+2} - 1`). -/
theorem IsAdmissibleRadix.compB_natCount_eq {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) {k : ℕ}
    {ε : ℕ → ℕ} (hε : ∀ j ≤ k, ε j ≤ b (2 * j + 2) - 1) :
    (compB b).natCount (∑ j ∈ Finset.range (k + 1), ε j * seqA b (2 * j + 1)) =
      1 + ∑ j ∈ Finset.range (k + 1), ε j * ∏ i ∈ Finset.range j, b (2 * i + 2) := by
  have hS : ∀ a, a ∈ compB b ↔ ∃ d : ℕ →₀ ℕ, (∀ i, d i < shiftRadix b i) ∧
      (∀ i, i % 2 ≠ 1 → d i = 0) ∧ Nat.mixedRadixEval (shiftRadix b) d = a := fun a ↦ by
    rw [compB_def, Set.mem_mixedRadixOddSet_iff]
    constructor <;> rintro ⟨d, h1, h2, h3⟩
    · refine ⟨d, h1, fun i hi ↦ ?_, h3⟩
      rw [show i = 2 * (i / 2) by omega]; exact h2 (i / 2)
    · exact ⟨d, h1, fun i ↦ h2 (2 * i) (by omega), h3⟩
  simpa using natCount_parity_aux hb 1 (by decide) (compB b) hS hε

private lemma compB_natCount_of_between_lt {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) (k : ℕ) :
    Nat.mixedRadixOddPrefixMax (shiftRadix b) k < seqA b (2 * k) := by
  let d : ℕ →₀ ℕ := ∑ i ∈ Finset.range k, Finsupp.single (2 * i + 1) (b (2 * i + 2) - 1)
  have h1 : ∀ i, d i < shiftRadix b i := fun i ↦ by
    dsimp only [d]; rw [sum_finsupp_single_apply]
    by_cases hi : i % 2 = 1 ∧ (i - 1) / 2 < k
    · have hsub : (∑ r ∈ Finset.range k,
            Finsupp.single (2 * r + 1) (b (2 * r + 2) - 1) i) = b (i + 1) - 1 := by
        refine (Finset.sum_eq_single ((i - 1) / 2) (fun r _ hne ↦ ?_) (fun hm ↦ ?_)).trans ?_
        · simp [show 2 * r + 1 ≠ i by omega]
        · exact (hm (Finset.mem_range.mpr hi.2)).elim
        · simp [show 2 * ((i - 1) / 2) + 1 = i by omega,
            show 2 * ((i - 1) / 2) + 2 = i + 1 by omega]
      rw [hsub, shiftRadix_apply]; have h2 := hb.two_le (show 1 ≤ i + 1 by omega); omega
    · have hz : (∑ r ∈ Finset.range k,
            Finsupp.single (2 * r + 1) (b (2 * r + 2) - 1) i) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          rw [Finset.mem_range] at hr
          simp only [Finsupp.single_apply, ite_eq_right_iff]
          intro heq; exfalso; apply hi; exact ⟨by omega, by omega⟩
      rw [hz]; exact Nat.zero_lt_of_lt (hb.two_le_shiftRadix i)
  have h2 : ∀ i ≥ 2 * k, d i = 0 := fun i hi ↦ by
    dsimp only [d]; rw [sum_finsupp_single_apply]
    exact Finset.sum_eq_zero fun r hr ↦ by
      rw [Finset.mem_range] at hr; simp [show 2 * r + 1 ≠ i by omega]
  have h3 : Nat.mixedRadixEval (shiftRadix b) d = Nat.mixedRadixOddPrefixMax (shiftRadix b) k := by
    dsimp only [d]; rw [sum_finsupp_single_eval hb.zero_eq, Nat.mixedRadixOddPrefixMax_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [shiftRadix_apply, seqA_eq_mixedRadixProd hb.zero_eq]
  rw [← h3, seqA_eq_mixedRadixProd hb.zero_eq]
  exact Nat.mixedRadixEval_lt_mixedRadixProd h1 h2
    fun i _ ↦ Nat.zero_lt_of_lt (hb.two_le_shiftRadix i)

/-- Exact count of `compB b` on the interval `a_{2k} ≤ x < a_{2k+1}`. -/
theorem IsAdmissibleRadix.compB_natCount_of_between {b : ℕ → ℕ} (hb : IsAdmissibleRadix b)
    {k x : ℕ} (hlo : seqA b (2 * k) ≤ x) (hhi : x < seqA b (2 * k + 1)) :
    (compB b).natCount x = ∏ i ∈ Finset.range k, b (2 * i + 2) := by
  let P := Nat.mixedRadixOddPrefixMax (shiftRadix b) k
  have hP_le : P ≤ x := (compB_natCount_of_between_lt hb k).le.trans hlo
  have hdisj : Disjoint (compB b) (Set.Ioc P x) := by
    rw [Set.disjoint_left]
    rintro y hyB ⟨hyP, hyx⟩
    rw [compB_def, Set.mem_mixedRadixOddSet_iff] at hyB
    rcases hyB with ⟨d, hd_lt, hd_even, rfl⟩
    have hd_zero : ∀ j ≥ k, d (2 * j + 1) = 0 := fun j hj ↦ by
      by_contra hnz
      have hge := seqA_le_mixedRadixEval hb (m := 2 * k + 1) (by omega) hnz
      omega
    have hle_P : Nat.mixedRadixEval (shiftRadix b) d ≤ P := by
      have hsub : d.support ⊆ (Finset.range k).image (fun i ↦ 2 * i + 1) := by
        intro i hi
        rcases Nat.even_or_odd i with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exact False.elim ((Finsupp.mem_support_iff.mp hi) (by
            rw [show r + r = 2 * r by omega]; exact hd_even r))
        · by_cases hrk : r < k
          · exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hrk, rfl⟩
          · exact False.elim ((Finsupp.mem_support_iff.mp hi) (hd_zero r (by omega)))
      rw [Nat.mixedRadixEval_def, Finsupp.sum_of_support_subset d hsub
        (fun i c ↦ c * Nat.mixedRadixProd (shiftRadix b) i) (fun _ _ ↦ zero_mul _),
        Finset.sum_image (fun a _ c _ h ↦ by omega)]
      dsimp only [P]; rw [Nat.mixedRadixOddPrefixMax_def]
      exact Finset.sum_le_sum fun i _ ↦
        Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (hd_lt (2 * i + 1)))
    omega
  rw [Set.natCount_eq_of_disjoint_Ioc hP_le hdisj, compB_def]
  simpa [shiftRadix_apply] using Set.natCount_mixedRadixOddSet_prefixMax hb.two_le_shiftRadix k

/-- Exact count of `compA b` on the interval `a_{2k+1} ≤ x < a_{2k+2}`. -/
theorem IsAdmissibleRadix.compA_natCount_of_between {b : ℕ → ℕ} (hb : IsAdmissibleRadix b)
    {k x : ℕ} (hlo : seqA b (2 * k + 1) ≤ x) (hhi : x < seqA b (2 * k + 2)) :
    (compA b).natCount x = ∏ i ∈ Finset.range (k + 1), b (2 * i + 1) := by
  let P := Nat.mixedRadixEvenPrefixMax (shiftRadix b) (k + 1)
  have hP_lt : P < seqA b (2 * k + 1) := by
    dsimp only [P]; rw [Nat.mixedRadixEvenPrefixMax_def]
    have heq : ∑ i ∈ Finset.range (k + 1), (shiftRadix b (2 * i) - 1) *
          Nat.mixedRadixProd (shiftRadix b) (2 * i) =
        ∑ i ∈ Finset.range (k + 1), (b (2 * i + 1) - 1) * seqA b (2 * i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [shiftRadix_apply, seqA_eq_mixedRadixProd hb.zero_eq]
    rw [heq, Finset.sum_range_succ, seqA_succ b (2 * k)]
    have h1 := strict_parity_prefix_lt hb 0 (by decide) k
    simp only [add_zero] at h1
    have hc : 1 ≤ b (2 * k + 1) := Nat.one_le_of_lt (hb.two_le (by omega))
    calc (∑ i ∈ Finset.range k, (b (2 * i + 1) - 1) * seqA b (2 * i)) +
          (b (2 * k + 1) - 1) * seqA b (2 * k)
        < seqA b (2 * k) + (b (2 * k + 1) - 1) * seqA b (2 * k) := by omega
      _ = b (2 * k + 1) * seqA b (2 * k) := by
        nth_rw 1 [← one_mul (seqA b (2 * k))]; rw [← add_mul, Nat.add_sub_of_le hc]
      _ = seqA b (2 * k) * b (2 * k + 1) := mul_comm _ _
  have hP_le : P ≤ x := hP_lt.le.trans hlo
  have hdisj : Disjoint (compA b) (Set.Ioc P x) := by
    rw [Set.disjoint_left]
    rintro y hyA ⟨hyP, hyx⟩
    rw [compA_def, Set.mem_mixedRadixEvenSet_iff] at hyA
    rcases hyA with ⟨d, hd_lt, hd_odd, rfl⟩
    have hd_zero : ∀ j ≥ k + 1, d (2 * j) = 0 := fun j hj ↦ by
      by_contra hnz
      have hge := seqA_le_mixedRadixEval hb (m := 2 * k + 2) (by omega) hnz
      omega
    have hle_P : Nat.mixedRadixEval (shiftRadix b) d ≤ P := by
      have hsub : d.support ⊆ (Finset.range (k + 1)).image (2 * ·) := by
        intro i hi
        rcases Nat.even_or_odd i with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · by_cases hrk : r < k + 1
          · exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hrk, by omega⟩
          · rw [show r + r = 2 * r by omega] at hi
            exact False.elim ((Finsupp.mem_support_iff.mp hi) (hd_zero r (by omega)))
        · exact False.elim ((Finsupp.mem_support_iff.mp hi) (hd_odd r))
      rw [Nat.mixedRadixEval_def, Finsupp.sum_of_support_subset d hsub
        (fun i c ↦ c * Nat.mixedRadixProd (shiftRadix b) i) (fun _ _ ↦ zero_mul _),
        Finset.sum_image (fun a _ c _ h ↦ by omega)]
      dsimp only [P]; rw [Nat.mixedRadixEvenPrefixMax_def]
      exact Finset.sum_le_sum fun i _ ↦
        Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (hd_lt (2 * i)))
    omega
  rw [Set.natCount_eq_of_disjoint_Ioc hP_le hdisj, compA_def]
  simpa [shiftRadix_apply] using
    Set.natCount_mixedRadixEvenSet_prefixMax hb.two_le_shiftRadix (k + 1)

/-- Product identity for alternating radix products up to `2k`. -/
theorem prod_even_odd_shift {b : ℕ → ℕ} (hb0 : b 0 = 1) (k : ℕ) :
    (∏ i ∈ Finset.range k, b (2 * i + 1)) * (∏ i ∈ Finset.range k, b (2 * i + 2)) =
      seqA b (2 * k) := by
  induction k with
  | zero => simp [hb0]
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ,
      show 2 * (k + 1) = 2 * k + 2 by omega, seqA_succ, seqA_succ]
    calc (∏ i ∈ Finset.range k, b (2 * i + 1)) * b (2 * k + 1) *
          ((∏ i ∈ Finset.range k, b (2 * i + 2)) * b (2 * k + 2))
        = (∏ i ∈ Finset.range k, b (2 * i + 1)) * (∏ i ∈ Finset.range k, b (2 * i + 2)) *
            b (2 * k + 1) * b (2 * k + 2) := by ring
      _ = seqA b (2 * k) * b (2 * k + 1) * b (2 * k + 2) := by rw [ih]

/-- Product identity for alternating radix products up to `2k + 1`. -/
theorem prod_even_succ_odd_shift {b : ℕ → ℕ} (hb0 : b 0 = 1) (k : ℕ) :
    (∏ i ∈ Finset.range (k + 1), b (2 * i + 1)) * (∏ i ∈ Finset.range k, b (2 * i + 2)) =
      seqA b (2 * k + 1) := by
  rw [Finset.prod_range_succ, seqA_succ]
  calc (∏ i ∈ Finset.range k, b (2 * i + 1)) * b (2 * k + 1) *
        (∏ i ∈ Finset.range k, b (2 * i + 2))
      = (∏ i ∈ Finset.range k, b (2 * i + 1)) * (∏ i ∈ Finset.range k, b (2 * i + 2)) *
          b (2 * k + 1) := by ring
    _ = seqA b (2 * k) * b (2 * k + 1) := by rw [prod_even_odd_shift hb0 k]

/-- Telescoping product identity `1 + ∑ i < k, (c i - 1) * ∏ j < i, c j = ∏ i < k, c i`. -/
theorem one_add_sum_pred_mul_prod (c : ℕ → ℕ) (hc : ∀ i, 1 ≤ c i) (k : ℕ) :
    1 + ∑ i ∈ Finset.range k, (c i - 1) * ∏ j ∈ Finset.range i, c j =
      ∏ i ∈ Finset.range k, c i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, Finset.prod_range_succ]
    have hck := hc k
    calc (∏ i ∈ Finset.range k, c i) + (c k - 1) * ∏ j ∈ Finset.range k, c j
        = (1 + (c k - 1)) * ∏ j ∈ Finset.range k, c j := by ring
      _ = c k * ∏ j ∈ Finset.range k, c j := by rw [Nat.add_sub_of_le hck]
      _ = (∏ i ∈ Finset.range k, c i) * c k := mul_comm _ _

/-- Exact count of `compA b` at `seqY b k`. -/
theorem IsAdmissibleRadix.natCount_compA_seqY {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) (k : ℕ) :
    (compA b).natCount (seqY b k) = 2 * ∏ i ∈ Finset.range k, b (2 * i + 1) := by
  let ε : ℕ → ℕ := fun j ↦ if j < k then b (2 * j + 1) - 1 else 1
  have hε : ∀ j ≤ k, ε j ≤ b (2 * j + 1) - 1 := fun j _ ↦ by
    dsimp only [ε]; split_ifs
    · exact le_rfl
    · have h2 := hb.two_le (show 1 ≤ 2 * j + 1 by omega); omega
  have hy_eq : seqY b k = ∑ j ∈ Finset.range (k + 1), ε j * seqA b (2 * j) := by
    rw [seqY_def, Finset.sum_range_succ]
    have hk : ε k = 1 := by simp [ε]
    rw [hk, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    simp [ε, hj]
  rw [hy_eq, hb.compA_natCount_eq hε, Finset.sum_range_succ]
  have hk1 : ε k = 1 := by simp [ε]
  rw [hk1, one_mul, ← add_assoc]
  have hsub : ∑ j ∈ Finset.range k, ε j * ∏ i ∈ Finset.range j, b (2 * i + 1) =
      ∑ j ∈ Finset.range k, (b (2 * j + 1) - 1) * ∏ i ∈ Finset.range j, b (2 * i + 1) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Finset.mem_range] at hj; simp [ε, hj]
  rw [hsub, one_add_sum_pred_mul_prod (fun i ↦ b (2 * i + 1)) (fun i ↦ hb.pos _), two_mul]

/-- Exact count of `compB b` at `seqY b k`. -/
theorem IsAdmissibleRadix.natCount_compB_seqY {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) (k : ℕ) :
    (compB b).natCount (seqY b k) = ∏ i ∈ Finset.range k, b (2 * i + 2) :=
  hb.compB_natCount_of_between (seqA_le_seqY b k) (hb.seqY_lt k).2

/-- Exact count of `compA b` at `seqZ b k`. -/
theorem IsAdmissibleRadix.natCount_compA_seqZ {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) (k : ℕ) :
    (compA b).natCount (seqZ b k) = ∏ i ∈ Finset.range (k + 1), b (2 * i + 1) :=
  hb.compA_natCount_of_between (seqA_le_seqZ b k) (hb.seqZ_lt k).2

/-- Exact count of `compB b` at `seqZ b k`. -/
theorem IsAdmissibleRadix.natCount_compB_seqZ {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) (k : ℕ) :
    (compB b).natCount (seqZ b k) = 2 * ∏ i ∈ Finset.range k, b (2 * i + 2) := by
  let ε : ℕ → ℕ := fun j ↦ if j < k then b (2 * j + 2) - 1 else 1
  have hε : ∀ j ≤ k, ε j ≤ b (2 * j + 2) - 1 := fun j _ ↦ by
    dsimp only [ε]; split_ifs
    · exact le_rfl
    · have h2 := hb.two_le (show 1 ≤ 2 * j + 2 by omega); omega
  have hz_eq : seqZ b k = ∑ j ∈ Finset.range (k + 1), ε j * seqA b (2 * j + 1) := by
    rw [seqZ_def, Finset.sum_range_succ]
    have hk : ε k = 1 := by simp [ε]
    rw [hk, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    simp [ε, hj]
  rw [hz_eq, hb.compB_natCount_eq hε, Finset.sum_range_succ]
  have hk1 : ε k = 1 := by simp [ε]
  rw [hk1, one_mul, ← add_assoc]
  have hsub : ∑ j ∈ Finset.range k, ε j * ∏ i ∈ Finset.range j, b (2 * i + 2) =
      ∑ j ∈ Finset.range k, (b (2 * j + 2) - 1) * ∏ i ∈ Finset.range j, b (2 * i + 2) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Finset.mem_range] at hj; simp [ε, hj]
  rw [hsub, one_add_sum_pred_mul_prod (fun i ↦ b (2 * i + 2)) (fun i ↦ hb.pos _), two_mul]

/-- Exact even extremal ratio `A(y_k) B(y_k) / y_k = 2 / (1 + D_{2k}^*)`. -/
theorem IsAdmissibleRadix.ratioAB_seqY {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) (k : ℕ) :
    ratioAB (compA b) (compB b) (seqY b k : ℝ) = 2 / (1 + termDStar b (2 * k)) := by
  rw [ratioAB_natCast, hb.natCount_compA_seqY, hb.natCount_compB_seqY]
  have hprod : ((2 * ∏ i ∈ Finset.range k, b (2 * i + 1) : ℕ) : ℝ) *
        ((∏ i ∈ Finset.range k, b (2 * i + 2) : ℕ) : ℝ) =
      2 * (seqA b (2 * k) : ℝ) := by
    have hnat : 2 * (∏ i ∈ Finset.range k, b (2 * i + 1)) *
        (∏ i ∈ Finset.range k, b (2 * i + 2)) = 2 * seqA b (2 * k) := by
      rw [mul_assoc, prod_even_odd_shift hb.zero_eq k]
    exact_mod_cast hnat
  rw [hprod, ← hb.seqY_div_seqA k]
  have hAk_pos : (0 : ℝ) < (seqA b (2 * k) : ℝ) := Nat.cast_pos.mpr (hb.seqA_pos (2 * k))
  have hy_pos : (0 : ℝ) < (seqY b k : ℝ) := Nat.cast_pos.mpr (hb.seqY_pos k)
  field_simp [hAk_pos.ne', hy_pos.ne']

/-- Exact odd extremal ratio `A(z_k) B(z_k) / z_k = 2 / (1 + D_{2k+1}^*)`. -/
theorem IsAdmissibleRadix.ratioAB_seqZ {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) (k : ℕ) :
    ratioAB (compA b) (compB b) (seqZ b k : ℝ) = 2 / (1 + termDStar b (2 * k + 1)) := by
  rw [ratioAB_natCast, hb.natCount_compA_seqZ, hb.natCount_compB_seqZ]
  have hprod : ((∏ i ∈ Finset.range (k + 1), b (2 * i + 1) : ℕ) : ℝ) *
        ((2 * ∏ i ∈ Finset.range k, b (2 * i + 2) : ℕ) : ℝ) =
      2 * (seqA b (2 * k + 1) : ℝ) := by
    have hnat : (∏ i ∈ Finset.range (k + 1), b (2 * i + 1)) *
        (2 * ∏ i ∈ Finset.range k, b (2 * i + 2)) = 2 * seqA b (2 * k + 1) := by
      rw [mul_left_comm, prod_even_succ_odd_shift hb.zero_eq k]
    exact_mod_cast hnat
  rw [hprod, ← hb.seqZ_div_seqA k]
  have hAk_pos : (0 : ℝ) < (seqA b (2 * k + 1) : ℝ) := Nat.cast_pos.mpr (hb.seqA_pos (2 * k + 1))
  have hz_pos : (0 : ℝ) < (seqZ b k : ℝ) := Nat.cast_pos.mpr (hb.seqZ_pos k)
  field_simp [hAk_pos.ne', hz_pos.ne']

end ExactCounting

/-! ### 3. Lemma 3.3: monotonicity of linear fractional functions -/

section Lemma33

/-- Monotonicity of integer-coefficient linear fractional functions `(a₁ x + b₁) / (a₂ x + b₂)` on
`[0, u]`. -/
theorem linear_frac_int_le {a₁ a₂ b₁ b₂ u x : ℤ} (hdet : 0 ≤ a₁ * b₂ - a₂ * b₁)
    (hden : ∀ t : ℤ, 0 ≤ t → t ≤ u → 0 < a₂ * t + b₂) (hx0 : 0 ≤ x) (hxu : x ≤ u) :
    ((a₁ * x + b₁ : ℤ) : ℝ) / ((a₂ * x + b₂ : ℤ) : ℝ) ≤
      ((a₁ * u + b₁ : ℤ) : ℝ) / ((a₂ * u + b₂ : ℤ) : ℝ) := by
  have hden_x : (0 : ℝ) < (a₂ : ℝ) * (x : ℝ) + (b₂ : ℝ) := by exact_mod_cast hden x hx0 hxu
  have hden_u : (0 : ℝ) < (a₂ : ℝ) * (u : ℝ) + (b₂ : ℝ) := by
    exact_mod_cast hden u (hx0.trans hxu) le_rfl
  have hdet_r : (0 : ℝ) ≤ (a₁ : ℝ) * (b₂ : ℝ) - (a₂ : ℝ) * (b₁ : ℝ) := by exact_mod_cast hdet
  have hdiff : ((a₁ : ℝ) * (u : ℝ) + (b₁ : ℝ)) * ((a₂ : ℝ) * (x : ℝ) + (b₂ : ℝ)) -
      ((a₁ : ℝ) * (x : ℝ) + (b₁ : ℝ)) * ((a₂ : ℝ) * (u : ℝ) + (b₂ : ℝ)) =
      ((a₁ : ℝ) * (b₂ : ℝ) - (a₂ : ℝ) * (b₁ : ℝ)) * ((u : ℝ) - (x : ℝ)) := by ring
  have hux : (0 : ℝ) ≤ (u : ℝ) - (x : ℝ) := by exact_mod_cast sub_nonneg.mpr hxu
  push_cast
  rw [div_le_div_iff₀ hden_x hden_u]
  linarith [mul_nonneg hdet_r hux]

end Lemma33

end Papers.arxiv_2205_04128
