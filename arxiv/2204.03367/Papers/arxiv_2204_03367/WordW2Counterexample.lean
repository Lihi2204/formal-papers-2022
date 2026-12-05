module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Bera, "A matrix for counting paths in
   acyclic colored digraphs", arXiv:2204.03367 (v1), https://arxiv.org/abs/2204.03367, DOI:
   https://doi.org/10.1007/s00373-024-02785-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03367.Defs
public import Papers.arxiv_2204_03367.ColoredDigraph
public import Papers.arxiv_2204_03367.WordAlgebra
public import Papers.arxiv_2204_03367.WordW1Bridge

import Mathlib.Tactic

/-!
# Inclusion–Exclusion Term $W_2$ and Disjoint-Only Counterexample

This module evaluates the second inclusion–exclusion term $W_2$ (`pieTerm G 2`) of the
free-monoid word algebra (`Papers.arxiv_2204_03367.WordAlgebra`) and exhibits a concrete
counterexample to the disjoint-only formula in Section 3 of Sudip Bera, *A matrix for counting
paths in acyclic colored digraphs* (`arXiv:2204.03367`):

- **Closed-form $W_2$ evaluation**: Formalizes `disjointW2Sum` and `overlapW2Sum`, and proves
  `wordEvalHom_pieTerm_two` ($W_2 = \mathrm{disjointW2Sum} + \mathrm{overlapW2Sum}$).
- **Disjoint-only counterexample**: Verifies `disjointW2Sum_bot_fin3_eq_zero`,
  `wordEvalHom_pieTerm_two_bot_fin3`, and `disjointW2Sum_counterexample`.
-/

namespace Papers.arxiv_2204_03367

namespace ColoredDigraph

@[expose] public section

open Finset

section DisjointW2Counterexample

variable {V C : Type*}

/-- The disjoint-only $W_2$ sum over pairs of non-overlapping bad pairs, summing over vertex
quadruples `p < q < r < s` and colors `(i, j, ℓ, m)` with `IsBadPair G (p, i) (q, j)` and
`IsBadPair G (r, ℓ) (s, m)`. -/
noncomputable def disjointW2Sum {R : Type*} [Fintype V] [LinearOrder V] [Fintype C]
    [CommSemiring R] (G : ColoredDigraph V C) (x : V → C → R) : R :=
  ∑ q ∈ (Finset.univ.filter fun t : V × V × V × V ↦
      t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2),
    ∑ c ∈ (@Finset.filter (C × C × C × C) (fun c ↦
        IsBadPair G (q.1, c.1) (q.2.1, c.2.1) ∧
          IsBadPair G (q.2.2.1, c.2.2.1) (q.2.2.2, c.2.2.2))
        (Classical.decPred _) Finset.univ),
      (∏ g ∈ Finset.univ.filter (fun g ↦ g < q.1), (1 + ∑ a : C, x g a)) *
        (x q.1 c.1 * x q.2.1 c.2.1) *
        (∏ g ∈ Finset.univ.filter (fun g ↦ q.2.1 < g ∧ g < q.2.2.1), (1 + ∑ a : C, x g a)) *
        (x q.2.2.1 c.2.2.1 * x q.2.2.2 c.2.2.2) *
        (∏ g ∈ Finset.univ.filter (fun g ↦ q.2.2.2 < g), (1 + ∑ a : C, x g a))

/-- The overlapping $W_2$ sum over triples `t.1 < t.2.1 < t.2.2` and color triples
`(c.1, c.2.1, c.2.2)` forming two consecutive overlapping bad pairs
`((t.1, c.1), (t.2.1, c.2.1))` and `((t.2.1, c.2.1), (t.2.2, c.2.2))`. -/
noncomputable def overlapW2Sum {R : Type*} [Fintype V] [LinearOrder V] [Fintype C]
    [CommSemiring R] (G : ColoredDigraph V C) (x : V → C → R) : R :=
  ∑ t ∈ (Finset.univ.filter fun t : V × V × V ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2),
    ∑ c ∈ (@Finset.filter (C × C × C) (fun c ↦
        IsBadPair G (t.1, c.1) (t.2.1, c.2.1) ∧
          IsBadPair G (t.2.1, c.2.1) (t.2.2, c.2.2))
        (Classical.decPred _) Finset.univ),
      (∏ g ∈ Finset.univ.filter (fun g ↦ g < t.1), (1 + ∑ a : C, x g a)) *
        (x t.1 c.1 * x t.2.1 c.2.1 * x t.2.2 c.2.2) *
        (∏ g ∈ Finset.univ.filter (fun g ↦ t.2.2 < g), (1 + ∑ a : C, x g a))

private lemma sum_powersetCard_two {R : Type*} [AddCommMonoid R] (s : Finset ℕ) (a : R) :
    (∑ _I ∈ s.powersetCard 2, a) =
      (∑ _p ∈ (s ×ˢ s).filter (fun p ↦ p.1 + 1 < p.2), a) +
        (∑ _i ∈ s.filter (fun i ↦ i + 1 ∈ s), a) := by
  let P := (s ×ˢ s).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)
  have hpair : (∑ _I ∈ s.powersetCard 2, a) = ∑ _p ∈ P, a := by
    symm
    refine Finset.sum_bij (fun p _ ↦ ({p.1, p.2} : Finset ℕ))
      (fun p hp ↦ by
        simp only [P, Finset.mem_filter, Finset.mem_product] at hp
        exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr
          ⟨hp.1.1, Finset.singleton_subset_iff.mpr hp.1.2⟩, Finset.card_pair hp.2.ne⟩)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        simp only [P, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
        have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset ℕ) := by rw [← heq]; simp
        have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset ℕ) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        ext <;> omega)
      (fun I hI ↦ by
        rw [Finset.mem_powersetCard] at hI
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hI.2
        rcases lt_or_gt_of_ne huv with h | h
        · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨hI.1 (Finset.mem_insert_self u {v}),
             hI.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩, h⟩, rfl⟩
        · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨hI.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)),
             hI.1 (Finset.mem_insert_self u {v})⟩, h⟩, Finset.pair_comm v u⟩)
      (fun _ _ ↦ rfl)
  let P1 := (s ×ˢ s).filter (fun p : ℕ × ℕ ↦ p.1 + 1 < p.2)
  let P2 := (s ×ˢ s).filter (fun p : ℕ × ℕ ↦ p.2 = p.1 + 1)
  have hunion : P = P1 ∪ P2 := by
    ext ⟨u, v⟩
    have hlt : u < v ↔ u + 1 < v ∨ v = u + 1 := by omega
    simp only [P, P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    tauto
  have hdisj : Disjoint P1 P2 :=
    Finset.disjoint_filter.mpr fun ⟨u, v⟩ _ h1 h2 ↦ by dsimp only at h1 h2; omega
  have hov : (∑ _p ∈ P2, a) = ∑ _i ∈ s.filter (fun i ↦ i + 1 ∈ s), a := by
    symm
    refine Finset.sum_bij (fun i _ ↦ (i, i + 1))
      (fun i hi ↦ by
        rw [Finset.mem_filter] at hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi.1, hi.2⟩, rfl⟩)
      (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
      (fun ⟨i, j⟩ hij ↦ by
        simp only [P2, Finset.mem_filter, Finset.mem_product] at hij
        exact ⟨i, Finset.mem_filter.mpr ⟨hij.1.1, hij.2 ▸ hij.1.2⟩, Prod.ext rfl hij.2.symm⟩)
      (fun _ _ ↦ rfl)
  rw [hpair, hunion, Finset.sum_union hdisj, hov]

private lemma disjointW2Sum_eq_sum_sigma {R : Type*} [Fintype V] [LinearOrder V] [Fintype C]
    [CommRing R] (G : ColoredDigraph V C) (x : V → C → R) :
    (∑ q ∈ (niceWordsFinset V C).sigma (fun w ↦
        ((badPositions G w) ×ˢ (badPositions G w)).filter (fun ij ↦ ij.1 + 1 < ij.2)),
      (q.1.toList.map fun a ↦ x a.1 a.2).prod) = disjointW2Sum G x := by
  let T4 := Finset.univ.filter fun t : V × V × V × V ↦
    t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2
  let emb : V × V × V × V → Option V × Option V × Option V × Option V := fun t ↦
    (some t.1, some t.2.1, some t.2.2.1, some t.2.2.2)
  have hemb_inj : Function.Injective emb := by
    rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ h
    simp only [emb, Prod.mk.injEq, Option.some.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2))
  let key : (Σ _ : FreeMonoid (V × C), ℕ × ℕ) → Option V × Option V × Option V × Option V :=
    fun q ↦ ((q.1.toList[q.2.1]?).map Prod.fst, (q.1.toList[q.2.1 + 1]?).map Prod.fst,
      (q.1.toList[q.2.2]?).map Prod.fst, (q.1.toList[q.2.2 + 1]?).map Prod.fst)
  have hkey : ∀ {w : FreeMonoid (V × C)} {i j : ℕ} (hij : i + 1 < j)
      (hj : j + 1 < w.toList.length),
      key ⟨w, (i, j)⟩ =
        emb (w.toList[i].1, w.toList[i + 1].1, w.toList[j].1, w.toList[j + 1].1) :=
    fun hij hj ↦ by
      simp only [key, emb]
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj]; rfl
  have hmaps : ∀ q ∈ (niceWordsFinset V C).sigma (fun w ↦
      ((badPositions G w) ×ˢ (badPositions G w)).filter (fun ij ↦ ij.1 + 1 < ij.2)),
      key q ∈ T4.image emb := by
    intro ⟨w, ⟨i, j⟩⟩ hq
    rw [Finset.mem_sigma, mem_niceWordsFinset, Finset.mem_filter, Finset.mem_product,
      mem_badPositions, mem_badPositions] at hq; dsimp only at hq
    obtain ⟨hw, ⟨⟨_, hbad1⟩, ⟨hj, hbad2⟩⟩, hij⟩ := hq
    rw [hkey hij hj]
    refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isBadPair_iff.mp hbad1).1, ?_, (isBadPair_iff.mp hbad2).1⟩)
    have hpw := List.isChain_iff_pairwise.mp (isNiceWord_iff.mp hw)
    have h := (List.pairwise_iff_getElem.mp hpw) (i + 1) j
      (by rw [List.length_map]; omega) (by rw [List.length_map]; omega) hij
    simpa using h
  rw [(Finset.sum_fiberwise_of_maps_to hmaps _).symm,
    Finset.sum_image fun _ _ _ _ h ↦ hemb_inj h]
  refine Finset.sum_congr rfl fun ⟨p, q, r, s⟩ ht_mem ↦ ?_
  have hpq : p < q := (Finset.mem_filter.mp ht_mem).2.1
  have hqr : q < r := (Finset.mem_filter.mp ht_mem).2.2.1
  have hrs : r < s := (Finset.mem_filter.mp ht_mem).2.2.2
  let C4 := @Finset.filter (C × C × C × C) (fun c ↦
    IsBadPair G (p, c.1) (q, c.2.1) ∧ IsBadPair G (r, c.2.2.1) (s, c.2.2.2))
    (Classical.decPred _) Finset.univ
  let fixed : C × C × C × C → V → Option C := fun c ↦
    setOpt p c.1 (setOpt q c.2.1 (setOpt r c.2.2.1 (setOpt s c.2.2.2 fun _ ↦ none)))
  let gap : V → Prop := fun g ↦ (p < g ∧ g < q) ∨ (r < g ∧ g < s)
  have hdisj : ∀ c g a, fixed c g = some a → ¬ gap g := by
    rintro c g a hfa (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · simp [fixed, h1.ne', h2.ne, (h2.trans hqr).ne,
        (h2.trans (hqr.trans hrs)).ne] at hfa
    · simp [fixed, ((hpq.trans hqr).trans h1).ne', (hqr.trans h1).ne',
        h1.ne', h2.ne] at hfa
  have hprod : ∀ c : C × C × C × C,
      (∑ f ∈ Fintype.piFinset (constraintFinset (fixed c) gap),
        ∏ g : V, optWeight x g (f g)) =
      (∏ g ∈ Finset.univ.filter (fun g ↦ g < p), (1 + ∑ a : C, x g a)) *
        (x p c.1 * x q c.2.1) *
        (∏ g ∈ Finset.univ.filter (fun g ↦ q < g ∧ g < r), (1 + ∑ a : C, x g a)) *
        (x r c.2.2.1 * x s c.2.2.2) *
        (∏ g ∈ Finset.univ.filter (fun g ↦ s < g), (1 + ∑ a : C, x g a)) := by
    intro c
    rw [← Finset.prod_univ_sum, prod_univ_split_lt hpq, prod_filter_gt_split_lt hqr hrs,
      sum_constraintFinset_some x (fixed c) gap (g := p) (c := c.1) (by simp [fixed]),
      sum_constraintFinset_some x (fixed c) gap (g := q) (c := c.2.1)
        (by simp [fixed, hpq.ne']),
      sum_constraintFinset_some x (fixed c) gap (g := r) (c := c.2.2.1)
        (by simp [fixed, (hpq.trans hqr).ne', hqr.ne']),
      sum_constraintFinset_some x (fixed c) gap (g := s) (c := c.2.2.2)
        (by simp [fixed, ((hpq.trans hqr).trans hrs).ne', (hqr.trans hrs).ne', hrs.ne']),
      prod_constraintFinset_free x (fixed c) gap _
        (fun g hg ↦ by have h := (Finset.mem_filter.mp hg).2
                       simp [fixed, h.ne, (h.trans hpq).ne, (h.trans (hpq.trans hqr)).ne,
                         (h.trans ((hpq.trans hqr).trans hrs)).ne])
        (fun g hg hgap ↦ by
          have h := (Finset.mem_filter.mp hg).2
          rcases hgap with ⟨h', _⟩ | ⟨h', _⟩
          exacts [h.not_gt h', (h.trans (hpq.trans hqr)).not_gt h']),
      prod_constraintFinset_gap x (fixed c) gap _
        (fun g hg ↦ by have h := (Finset.mem_filter.mp hg).2
                       simp [fixed, h.1.ne', h.2.ne, (h.2.trans hqr).ne,
                         (h.2.trans (hqr.trans hrs)).ne])
        (fun _ hg ↦ Or.inl (Finset.mem_filter.mp hg).2),
      prod_constraintFinset_free x (fixed c) gap _
        (fun g hg ↦ by have h := (Finset.mem_filter.mp hg).2
                       simp [fixed, (hpq.trans h.1).ne', h.1.ne', h.2.ne,
                         (h.2.trans hrs).ne])
        (fun g hg hgap ↦ by
          have h := (Finset.mem_filter.mp hg).2
          rcases hgap with ⟨_, h'⟩ | ⟨h', _⟩
          exacts [h.1.not_gt h', h.2.not_gt h']),
      prod_constraintFinset_gap x (fixed c) gap _
        (fun g hg ↦ by have h := (Finset.mem_filter.mp hg).2
                       simp [fixed, ((hpq.trans hqr).trans h.1).ne',
                         (hqr.trans h.1).ne', h.1.ne', h.2.ne])
        (fun _ hg ↦ Or.inr (Finset.mem_filter.mp hg).2),
      prod_constraintFinset_free x (fixed c) gap _
        (fun g hg ↦ by have h := (Finset.mem_filter.mp hg).2
                       simp [fixed, (((hpq.trans hqr).trans hrs).trans h).ne',
                         ((hqr.trans hrs).trans h).ne', (hrs.trans h).ne', h.ne'])
        (fun g hg hgap ↦ by
          have h := (Finset.mem_filter.mp hg).2
          rcases hgap with ⟨_, h'⟩ | ⟨_, h'⟩
          exacts [((hqr.trans hrs).trans h).not_gt h', h.not_gt h'])]
    simp only [mul_one, mul_assoc]
  have hrhs :
      (∑ c ∈ C4,
        (∏ g ∈ Finset.univ.filter (fun g ↦ g < p), (1 + ∑ a : C, x g a)) *
          (x p c.1 * x q c.2.1) *
          (∏ g ∈ Finset.univ.filter (fun g ↦ q < g ∧ g < r), (1 + ∑ a : C, x g a)) *
          (x r c.2.2.1 * x s c.2.2.2) *
          (∏ g ∈ Finset.univ.filter (fun g ↦ s < g), (1 + ∑ a : C, x g a))) =
      ∑ cf ∈ C4.sigma (fun c ↦ Fintype.piFinset (constraintFinset (fixed c) gap)),
        ∏ g : V, optWeight x g (cf.2 g) := by
    rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun c _ ↦ (hprod c).symm
  rw [hrhs]
  refine sum_wordFiber_eq_sum_sigma x _ C4 fixed gap
    (fun u hu ↦
      have hmem := (Finset.mem_filter.mp hu).1
      have h1 : u.2.1 + 1 < u.1.toList.length :=
        (mem_badPositions.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).1).1).1
      have h2 : u.2.2 + 1 < u.1.toList.length :=
        (mem_badPositions.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).1).2).1
      (u.1.toList[u.2.1].2, u.1.toList[u.2.1 + 1].2,
        u.1.toList[u.2.2].2, u.1.toList[u.2.2 + 1].2))
    (fun f c ↦ (chooseConsecutivePos f (p, c.1) (q, c.2.1),
      chooseConsecutivePos f (r, c.2.2.1) (s, c.2.2.2))) ?_ ?_ ?_ ?_ ?_ ?_
  · intro u hu; exact mem_niceWordsFinset.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hu).1).1
  · rintro ⟨w, ⟨i, j⟩⟩ hu
    rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
      mem_badPositions, mem_badPositions] at hu; dsimp only at hu
    obtain ⟨⟨_, ⟨⟨_, hbad1⟩, ⟨hj, hbad2⟩⟩, hij⟩, hquad⟩ := hu
    have hq : w.toList[i].1 = p ∧ w.toList[i + 1].1 = q ∧
        w.toList[j].1 = r ∧ w.toList[j + 1].1 = s := by
      simpa [emb, hkey hij hj] using hquad
    simpa [C4, isBadPair_iff, hpq, hrs, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2] using
      And.intro (isBadPair_iff.mp hbad1).2 (isBadPair_iff.mp hbad2).2
  · rintro ⟨w, ⟨i, j⟩⟩ hu
    rw [Finset.mem_filter, Finset.mem_sigma, mem_niceWordsFinset, Finset.mem_filter,
      Finset.mem_product, mem_badPositions, mem_badPositions] at hu; dsimp only at hu ⊢
    obtain ⟨⟨hw, ⟨⟨hi, _⟩, ⟨hj, _⟩⟩, hij⟩, hquad⟩ := hu
    have hq : w.toList[i].1 = p ∧ w.toList[i + 1].1 = q ∧
        w.toList[j].1 = r ∧ w.toList[j + 1].1 = s := by
      simpa [emb, hkey hij hj] using hquad
    have hwo := wordOfOptionMap_optionMapOfWord hw
    have hc1 := (consecutive_toList_wordOfOptionMap_iff (optionMapOfWord w)
      (p, w.toList[i].2) (q, w.toList[i + 1].2)).mp
      ⟨i, by rw [hwo]; exact hi, by simp [hwo, ← hq.1], by simp [hwo, ← hq.2.1]⟩
    have hc2 := (consecutive_toList_wordOfOptionMap_iff (optionMapOfWord w)
      (r, w.toList[j].2) (s, w.toList[j + 1].2)).mp
      ⟨j, by rw [hwo]; exact hj, by simp [hwo, ← hq.2.2.1], by simp [hwo, ← hq.2.2.2]⟩
    refine (mem_piFinset_constraintFinset _ gap (hdisj _) _).mpr ⟨fun g a hfa ↦ ?_, ?_⟩
    · by_cases hgp : g = p
      · subst hgp; simp only [fixed, setOpt_self, Option.some.injEq] at hfa
        subst hfa; exact hc1.2.1
      · by_cases hgq : g = q
        · subst hgq; simp only [fixed, setOpt_of_ne hgp, setOpt_self, Option.some.injEq] at hfa
          subst hfa; exact hc1.2.2.1
        · by_cases hgr : g = r
          · subst hgr
            simp only [fixed, setOpt_of_ne hgp, setOpt_of_ne hgq, setOpt_self,
              Option.some.injEq] at hfa
            subst hfa; exact hc2.2.1
          · have hgs : g = s := by by_contra h; simp [fixed, hgp, hgq, hgr, h] at hfa
            subst hgs
            simp only [fixed, setOpt_of_ne hgp, setOpt_of_ne hgq, setOpt_of_ne hgr, setOpt_self,
              Option.some.injEq] at hfa
            subst hfa; exact hc2.2.2.1
    · rintro g (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hc1.2.2.2 g h1 h2
      · exact hc2.2.2.2 g h1 h2
  · rintro ⟨w₁, ⟨i₁, j₁⟩⟩ ⟨w₂, ⟨i₂, j₂⟩⟩ hu₁ hu₂ rfl
    rw [Finset.mem_filter, Finset.mem_sigma, mem_niceWordsFinset, Finset.mem_filter,
      Finset.mem_product, mem_badPositions, mem_badPositions] at hu₁ hu₂; dsimp only at hu₁ hu₂
    obtain ⟨⟨hw, ⟨⟨hi₁, _⟩, ⟨hj₁, _⟩⟩, hij₁⟩, hq₁⟩ := hu₁
    obtain ⟨⟨_, ⟨⟨hi₂, _⟩, ⟨hj₂, _⟩⟩, hij₂⟩, hq₂⟩ := hu₂
    have h1 : w₁.toList[i₁].1 = p ∧ w₁.toList[i₁ + 1].1 = q ∧
        w₁.toList[j₁].1 = r ∧ w₁.toList[j₁ + 1].1 = s := by
      simpa [emb, hkey hij₁ hj₁] using hq₁
    have h2 : w₁.toList[i₂].1 = p ∧ w₁.toList[i₂ + 1].1 = q ∧
        w₁.toList[j₂].1 = r ∧ w₁.toList[j₂ + 1].1 = s := by
      simpa [emb, hkey hij₂ hj₂] using hq₂
    have hwo := wordOfOptionMap_optionMapOfWord hw
    have hi : i₁ = i₂ := unique_getElem_fst_wordOfOptionMap (optionMapOfWord w₁)
      (by rw [hwo]; omega) (by rw [hwo]; omega) (by simp [hwo, h1.1, h2.1])
    have hj : j₁ = j₂ := unique_getElem_fst_wordOfOptionMap (optionMapOfWord w₁)
      (by rw [hwo]; omega) (by rw [hwo]; omega) (by simp [hwo, h1.2.2.1, h2.2.2.1])
    exact Prod.ext hi hj
  · rintro ⟨c₁, c₂, c₃, c₄⟩ f hc hf
    rw [mem_piFinset_constraintFinset _ gap (hdisj _)] at hf
    set i := chooseConsecutivePos f (p, c₁) (q, c₂)
    set j := chooseConsecutivePos f (r, c₃) (s, c₄)
    obtain ⟨hi, h1, h2⟩ := chooseConsecutivePos_spec (a := (p, c₁)) (b := (q, c₂)) hpq
      (hf.1 p c₁ (by simp [fixed])) (hf.1 q c₂ (by simp [fixed, hpq.ne']))
      (fun g h1' h2' ↦ hf.2 g (Or.inl ⟨h1', h2'⟩))
    obtain ⟨hj', h3', h4'⟩ := chooseConsecutivePos_spec (a := (r, c₃)) (b := (s, c₄)) hrs
      (hf.1 r c₃ (by simp [fixed, (hpq.trans hqr).ne', hqr.ne']))
      (hf.1 s c₄ (by simp [fixed, ((hpq.trans hqr).trans hrs).ne',
        (hqr.trans hrs).ne', hrs.ne']))
      (fun g h1' h2' ↦ hf.2 g (Or.inr ⟨h1', h2'⟩))
    have hj : j + 1 < (wordOfOptionMap f).toList.length := hj'
    have h3 : (wordOfOptionMap f).toList[j] = (r, c₃) := h3'
    have h4 : (wordOfOptionMap f).toList[j + 1] = (s, c₄) := h4'
    have hij : i + 1 < j := by
      have hpw := List.isChain_iff_pairwise.mp
        (isNiceWord_iff.mp (isNiceWord_wordOfOptionMap f))
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with hji | hji
      · have h3_eq : (wordOfOptionMap f).toList[i + 1]'(by omega) = (r, c₃) := by
          simp only [← hji]; exact h3
        exact hqr.ne (congrArg Prod.fst (h2.symm.trans h3_eq))
      · have hlt := (List.pairwise_iff_getElem.mp hpw) j (i + 1)
          (by rw [List.length_map]; omega) (by rw [List.length_map]; exact hi) hji
        simp only [List.getElem_map] at hlt
        rw [h2, h3] at hlt
        exact lt_irrefl _ (hqr.trans hlt)
    rw [Finset.mem_filter, Finset.mem_sigma, mem_niceWordsFinset, Finset.mem_filter,
      Finset.mem_product, mem_badPositions, mem_badPositions]
    have hbad12 : IsBadPair G (wordOfOptionMap f).toList[i]
        (wordOfOptionMap f).toList[i + 1] ∧
        IsBadPair G (wordOfOptionMap f).toList[j]
        (wordOfOptionMap f).toList[j + 1] := by rw [h1, h2, h3, h4]; simpa [C4] using hc
    exact ⟨⟨isNiceWord_wordOfOptionMap f, ⟨⟨hi, hbad12.1⟩, ⟨hj, hbad12.2⟩⟩, hij⟩,
      by rw [hkey hij hj, h1, h2, h3, h4]⟩
  · rintro ⟨c₁, c₂, c₃, c₄⟩ f hc hf
    rw [mem_piFinset_constraintFinset _ gap (hdisj _)] at hf
    obtain ⟨_, h1, h2⟩ := chooseConsecutivePos_spec (a := (p, c₁)) (b := (q, c₂)) hpq
      (hf.1 p c₁ (by simp [fixed])) (hf.1 q c₂ (by simp [fixed, hpq.ne']))
      (fun g h1' h2' ↦ hf.2 g (Or.inl ⟨h1', h2'⟩))
    obtain ⟨_, h3, h4⟩ := chooseConsecutivePos_spec (a := (r, c₃)) (b := (s, c₄)) hrs
      (hf.1 r c₃ (by simp [fixed, (hpq.trans hqr).ne', hqr.ne']))
      (hf.1 s c₄ (by simp [fixed, ((hpq.trans hqr).trans hrs).ne',
        (hqr.trans hrs).ne', hrs.ne']))
      (fun g h1' h2' ↦ hf.2 g (Or.inr ⟨h1', h2'⟩))
    simp [h1, h2, h3, h4]

private lemma overlapW2Sum_eq_sum_sigma {R : Type*} [Fintype V] [LinearOrder V] [Fintype C]
    [CommRing R] (G : ColoredDigraph V C) (x : V → C → R) :
    (∑ q ∈ (niceWordsFinset V C).sigma (fun w ↦
        (badPositions G w).filter (fun i ↦ i + 1 ∈ badPositions G w)),
      (q.1.toList.map fun a ↦ x a.1 a.2).prod) = overlapW2Sum G x := by
  let T3 := Finset.univ.filter fun t : V × V × V ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2
  let emb : V × V × V → Option V × Option V × Option V := fun t ↦ (some t.1, some t.2.1, some t.2.2)
  have hemb_inj : Function.Injective emb := by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h; simp only [emb, Prod.mk.injEq, Option.some.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  let key : (Σ _ : FreeMonoid (V × C), ℕ) → Option V × Option V × Option V := fun q ↦
    ((q.1.toList[q.2]?).map Prod.fst, (q.1.toList[q.2 + 1]?).map Prod.fst,
      (q.1.toList[q.2 + 2]?).map Prod.fst)
  have hkey : ∀ {w : FreeMonoid (V × C)} {i : ℕ} (hi : i + 2 < w.toList.length),
      key ⟨w, i⟩ = emb (w.toList[i].1, w.toList[i + 1].1, w.toList[i + 2].1) := fun hi ↦ by
    simp only [key, emb]
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem hi]; rfl
  have hmaps : ∀ q ∈ (niceWordsFinset V C).sigma (fun w ↦
      (badPositions G w).filter (fun i ↦ i + 1 ∈ badPositions G w)),
      key q ∈ T3.image emb := by
    intro ⟨w, i⟩ hq
    rw [Finset.mem_sigma, Finset.mem_filter, mem_badPositions, mem_badPositions] at hq
    dsimp only at hq
    obtain ⟨-, ⟨_, hbad1⟩, ⟨hi2, hbad2⟩⟩ := hq
    rw [hkey hi2]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (isBadPair_iff.mp hbad1).1, (isBadPair_iff.mp hbad2).1⟩)
  rw [(Finset.sum_fiberwise_of_maps_to hmaps _).symm,
    Finset.sum_image fun _ _ _ _ h ↦ hemb_inj h]
  refine Finset.sum_congr rfl fun ⟨p, q, s⟩ ht_mem ↦ ?_
  have hpq : p < q := (Finset.mem_filter.mp ht_mem).2.1
  have hqs : q < s := (Finset.mem_filter.mp ht_mem).2.2
  let C3 := @Finset.filter (C × C × C) (fun c ↦
    IsBadPair G (p, c.1) (q, c.2.1) ∧ IsBadPair G (q, c.2.1) (s, c.2.2))
    (Classical.decPred _) Finset.univ
  let fixed : C × C × C → V → Option C := fun c ↦
    setOpt p c.1 (setOpt q c.2.1 (setOpt s c.2.2 fun _ ↦ none))
  let gap : V → Prop := fun g ↦ (p < g ∧ g < q) ∨ (q < g ∧ g < s)
  have hdisj : ∀ c g a, fixed c g = some a → ¬ gap g := by
    rintro c g a hfa (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · simp [fixed, h1.ne', h2.ne, (h2.trans hqs).ne] at hfa
    · simp [fixed, (hpq.trans h1).ne', h1.ne', h2.ne] at hfa
  have hprod : ∀ c : C × C × C,
      (∑ f ∈ Fintype.piFinset (constraintFinset (fixed c) gap),
        ∏ g : V, optWeight x g (f g)) =
      (∏ g ∈ Finset.univ.filter (fun g ↦ g < p), (1 + ∑ a : C, x g a)) *
        (x p c.1 * x q c.2.1 * x s c.2.2) *
        (∏ g ∈ Finset.univ.filter (fun g ↦ s < g), (1 + ∑ a : C, x g a)) := by
    intro c
    rw [← Finset.prod_univ_sum, prod_univ_split_lt (hpq.trans hqs),
      sum_constraintFinset_some x (fixed c) gap (g := p) (c := c.1) (by simp [fixed]),
      sum_constraintFinset_some x (fixed c) gap (g := s) (c := c.2.2)
        (by simp [fixed, (hpq.trans hqs).ne', hqs.ne']),
      prod_constraintFinset_free x (fixed c) gap (Finset.univ.filter (fun g ↦ g < p))
        (fun g hg ↦ by have h := (Finset.mem_filter.mp hg).2
                       simp [fixed, h.ne, (h.trans hpq).ne, (h.trans (hpq.trans hqs)).ne])
        (fun g hg hgap ↦ by
          have h := (Finset.mem_filter.mp hg).2
          rcases hgap with ⟨h', _⟩ | ⟨h', _⟩
          exacts [h.not_gt h', (h.trans hpq).not_gt h']),
      prod_constraintFinset_free x (fixed c) gap (Finset.univ.filter (fun g ↦ s < g))
        (fun g hg ↦ by have h := (Finset.mem_filter.mp hg).2
                       simp [fixed, ((hpq.trans hqs).trans h).ne',
                         (hqs.trans h).ne', h.ne'])
        (fun g hg hgap ↦ by
          have h := (Finset.mem_filter.mp hg).2
          rcases hgap with ⟨_, h'⟩ | ⟨_, h'⟩
          exacts [(hqs.trans h).not_gt h', h.not_gt h'])]
    have hq_mem : q ∈ Finset.univ.filter (fun g ↦ p < g ∧ g < s) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq, hqs⟩
    rw [← Finset.mul_prod_erase _ _ hq_mem,
      sum_constraintFinset_some x (fixed c) gap (g := q) (c := c.2.1)
        (by simp [fixed, hpq.ne']),
      prod_constraintFinset_gap x (fixed c) gap _
        (fun g hg ↦ by
          obtain ⟨hgq, -, hpg, hgs⟩ := Finset.mem_erase.mp hg |>.imp_right Finset.mem_filter.mp
          simp [fixed, hpg.ne', hgq, hgs.ne])
        (fun g hg ↦ by
          obtain ⟨hgq, -, hpg, hgs⟩ := Finset.mem_erase.mp hg |>.imp_right Finset.mem_filter.mp
          rcases lt_or_gt_of_ne hgq with h | h
          exacts [Or.inl ⟨hpg, h⟩, Or.inr ⟨h, hgs⟩]),
      mul_one]
  have hrhs :
      (∑ c ∈ C3,
        (∏ g ∈ Finset.univ.filter (fun g ↦ g < p), (1 + ∑ a : C, x g a)) *
          (x p c.1 * x q c.2.1 * x s c.2.2) *
          (∏ g ∈ Finset.univ.filter (fun g ↦ s < g), (1 + ∑ a : C, x g a))) =
      ∑ cf ∈ C3.sigma (fun c ↦ Fintype.piFinset (constraintFinset (fixed c) gap)),
        ∏ g : V, optWeight x g (cf.2 g) := by
    rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun c _ ↦ (hprod c).symm
  rw [hrhs]
  refine sum_wordFiber_eq_sum_sigma x _ C3 fixed gap
    (fun u hu ↦
      have hmem := (Finset.mem_filter.mp hu).1
      have h1 : u.2 + 1 < u.1.toList.length :=
        (mem_badPositions.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).1).1
      have h2 : u.2 + 1 + 1 < u.1.toList.length :=
        (mem_badPositions.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).2).1
      (u.1.toList[u.2].2, u.1.toList[u.2 + 1].2, u.1.toList[u.2 + 2].2))
    (fun f c ↦ chooseConsecutivePos f (p, c.1) (q, c.2.1)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro u hu; exact mem_niceWordsFinset.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hu).1).1
  · rintro ⟨w, i⟩ hu
    rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_filter,
      mem_badPositions, mem_badPositions] at hu; dsimp only at hu
    obtain ⟨⟨_, ⟨_, hbad1⟩, ⟨hi2, hbad2⟩⟩, htrip⟩ := hu
    have ht : w.toList[i].1 = p ∧ w.toList[i + 1].1 = q ∧ w.toList[i + 2].1 = s := by
      simpa [emb, hkey hi2] using htrip
    simpa [C3, isBadPair_iff, hpq, hqs, ht.1, ht.2.1, ht.2.2] using
      And.intro (isBadPair_iff.mp hbad1).2 (isBadPair_iff.mp hbad2).2
  · rintro ⟨w, i⟩ hu
    rw [Finset.mem_filter, Finset.mem_sigma, mem_niceWordsFinset, Finset.mem_filter,
      mem_badPositions, mem_badPositions] at hu; dsimp only at hu ⊢
    obtain ⟨⟨hw, ⟨_, _⟩, ⟨hi2, _⟩⟩, htrip⟩ := hu
    have ht : w.toList[i].1 = p ∧ w.toList[i + 1].1 = q ∧ w.toList[i + 2].1 = s := by
      simpa [emb, hkey hi2] using htrip
    have hwo := wordOfOptionMap_optionMapOfWord hw
    have hc1 := (consecutive_toList_wordOfOptionMap_iff (optionMapOfWord w)
      (p, w.toList[i].2) (q, w.toList[i + 1].2)).mp
      ⟨i, by rw [hwo]; omega, by simp [hwo, ← ht.1], by simp [hwo, ← ht.2.1]⟩
    have hc2 := (consecutive_toList_wordOfOptionMap_iff (optionMapOfWord w)
      (q, w.toList[i + 1].2) (s, w.toList[i + 2].2)).mp
      ⟨i + 1, by rw [hwo]; exact hi2, by simp [hwo, ← ht.2.1], by simp [hwo, ← ht.2.2]⟩
    refine (mem_piFinset_constraintFinset _ gap (hdisj _) _).mpr ⟨fun g a hfa ↦ ?_, ?_⟩
    · by_cases hgp : g = p
      · subst hgp; simp only [fixed, setOpt_self, Option.some.injEq] at hfa
        subst hfa; exact hc1.2.1
      · by_cases hgq : g = q
        · subst hgq; simp only [fixed, setOpt_of_ne hgp, setOpt_self, Option.some.injEq] at hfa
          subst hfa; exact hc1.2.2.1
        · have hgs : g = s := by by_contra h; simp [fixed, hgp, hgq, h] at hfa
          subst hgs
          simp only [fixed, setOpt_of_ne hgp, setOpt_of_ne hgq, setOpt_self,
            Option.some.injEq] at hfa
          subst hfa; exact hc2.2.2.1
    · rintro g (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hc1.2.2.2 g h1 h2
      · exact hc2.2.2.2 g h1 h2
  · rintro ⟨w₁, i₁⟩ ⟨w₂, i₂⟩ hu₁ hu₂ rfl
    rw [Finset.mem_filter, Finset.mem_sigma, mem_niceWordsFinset, Finset.mem_filter,
      mem_badPositions, mem_badPositions] at hu₁ hu₂; dsimp only at hu₁ hu₂
    obtain ⟨⟨hw, _, ⟨hi₁, _⟩⟩, ht₁⟩ := hu₁
    obtain ⟨⟨_, _, ⟨hi₂, _⟩⟩, ht₂⟩ := hu₂
    have h1 : w₁.toList[i₁].1 = p := by simpa [emb, hkey hi₁] using congrArg Prod.fst ht₁
    have h2 : w₁.toList[i₂].1 = p := by simpa [emb, hkey hi₂] using congrArg Prod.fst ht₂
    have hwo := wordOfOptionMap_optionMapOfWord hw
    exact unique_getElem_fst_wordOfOptionMap (optionMapOfWord w₁)
      (by rw [hwo]; exact Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi₁))
      (by rw [hwo]; exact Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi₂))
      (by simp [hwo, h1, h2])
  · rintro ⟨c₁, c₂, c₃⟩ f hc hf
    rw [mem_piFinset_constraintFinset _ gap (hdisj _)] at hf
    set i := chooseConsecutivePos f (p, c₁) (q, c₂)
    set j := chooseConsecutivePos f (q, c₂) (s, c₃)
    obtain ⟨hi, h1, h2⟩ := chooseConsecutivePos_spec (a := (p, c₁)) (b := (q, c₂)) hpq
      (hf.1 p c₁ (by simp [fixed])) (hf.1 q c₂ (by simp [fixed, hpq.ne']))
      (fun g h1' h2' ↦ hf.2 g (Or.inl ⟨h1', h2'⟩))
    obtain ⟨hj', h2'', h3'⟩ := chooseConsecutivePos_spec (a := (q, c₂)) (b := (s, c₃)) hqs
      (hf.1 q c₂ (by simp [fixed, hpq.ne']))
      (hf.1 s c₃ (by simp [fixed, (hpq.trans hqs).ne', hqs.ne']))
      (fun g h1' h2' ↦ hf.2 g (Or.inr ⟨h1', h2'⟩))
    have hj : j + 1 < (wordOfOptionMap f).toList.length := hj'
    have h2' : (wordOfOptionMap f).toList[j] = (q, c₂) := h2''
    have h3 : (wordOfOptionMap f).toList[j + 1] = (s, c₃) := h3'
    have hij : i + 1 = j := unique_getElem_fst_wordOfOptionMap f hi (Nat.lt_of_succ_lt hj)
      (by rw [h2, h2'])
    have hj_eq : i + 1 + 1 < (wordOfOptionMap f).toList.length := hij ▸ hj
    have h3_eq : (wordOfOptionMap f).toList[i + 1 + 1]'hj_eq = (s, c₃) := by
      simp only [hij]; exact h3
    rw [Finset.mem_filter, Finset.mem_sigma, mem_niceWordsFinset, Finset.mem_filter,
      mem_badPositions, mem_badPositions]
    have hbad12 : IsBadPair G (wordOfOptionMap f).toList[i]
        (wordOfOptionMap f).toList[i + 1] ∧
        IsBadPair G (wordOfOptionMap f).toList[i + 1]
        (wordOfOptionMap f).toList[i + 2] := by rw [h1, h2, h3_eq]; simpa [C3] using hc
    exact ⟨⟨isNiceWord_wordOfOptionMap f, ⟨hi, hbad12.1⟩, ⟨hj_eq, hbad12.2⟩⟩,
      by rw [hkey hj_eq, h1, h2, h3_eq]⟩
  · rintro ⟨c₁, c₂, c₃⟩ f hc hf
    rw [mem_piFinset_constraintFinset _ gap (hdisj _)] at hf
    set i := chooseConsecutivePos f (p, c₁) (q, c₂)
    set j := chooseConsecutivePos f (q, c₂) (s, c₃)
    obtain ⟨hi, h1, h2⟩ := chooseConsecutivePos_spec (a := (p, c₁)) (b := (q, c₂)) hpq
      (hf.1 p c₁ (by simp [fixed])) (hf.1 q c₂ (by simp [fixed, hpq.ne']))
      (fun g h1' h2' ↦ hf.2 g (Or.inl ⟨h1', h2'⟩))
    obtain ⟨hj', h2'', h3'⟩ := chooseConsecutivePos_spec (a := (q, c₂)) (b := (s, c₃)) hqs
      (hf.1 q c₂ (by simp [fixed, hpq.ne']))
      (hf.1 s c₃ (by simp [fixed, (hpq.trans hqs).ne', hqs.ne']))
      (fun g h1' h2' ↦ hf.2 g (Or.inr ⟨h1', h2'⟩))
    have hj : j + 1 < (wordOfOptionMap f).toList.length := hj'
    have h2' : (wordOfOptionMap f).toList[j] = (q, c₂) := h2''
    have h3 : (wordOfOptionMap f).toList[j + 1] = (s, c₃) := h3'
    have hij : i + 1 = j := unique_getElem_fst_wordOfOptionMap f hi (Nat.lt_of_succ_lt hj)
      (by rw [h2, h2'])
    have h3_eq : (wordOfOptionMap f).toList[i + 2]'(by omega) = (s, c₃) := by
      simp only [show i + 2 = j + 1 by omega]; exact h3
    have h1_snd : (wordOfOptionMap f).toList[i].2 = c₁ := congrArg Prod.snd h1
    have h2_snd : (wordOfOptionMap f).toList[i + 1].2 = c₂ := congrArg Prod.snd h2
    have h3_snd : (wordOfOptionMap f).toList[i + 2].2 = c₃ := congrArg Prod.snd h3_eq
    change ((wordOfOptionMap f).toList[i].2, (wordOfOptionMap f).toList[i + 1].2,
      (wordOfOptionMap f).toList[i + 2].2) = (c₁, c₂, c₃)
    rw [h1_snd, h2_snd, h3_snd]

/-- Closed-form evaluation of $W_2$ (`pieTerm G 2`): summing over all 2-element subsets of
`badPositions G w` splits into disjoint bad-pair quadruples (`disjointW2Sum G x`) plus
consecutive overlapping bad-pair triples (`overlapW2Sum G x`). -/
theorem wordEvalHom_pieTerm_two {R : Type*} [Fintype V] [LinearOrder V] [Fintype C]
    [CommRing R] (G : ColoredDigraph V C) (x : V → C → R) :
    wordEvalHom x (pieTerm G 2) = disjointW2Sum G x + overlapW2Sum G x := by
  trans ((∑ w ∈ niceWordsFinset V C,
      ∑ _p ∈ ((badPositions G w) ×ˢ (badPositions G w)).filter (fun p ↦ p.1 + 1 < p.2),
        (w.toList.map fun a ↦ x a.1 a.2).prod) +
    (∑ w ∈ niceWordsFinset V C,
      ∑ _i ∈ (badPositions G w).filter (fun i ↦ i + 1 ∈ badPositions G w),
        (w.toList.map fun a ↦ x a.1 a.2).prod))
  · rw [pieTerm_def, map_sum]
    simp_rw [map_sum, wordEvalHom_single_one]
    simp_rw [sum_powersetCard_two, Finset.sum_add_distrib]
  · rw [← disjointW2Sum_eq_sum_sigma, ← overlapW2Sum_eq_sum_sigma,
      Finset.sum_sigma', Finset.sum_sigma']

/-- On `Fin 3`, no quadruple `p < q < r < s` exists, so `disjointW2Sum` vanishes identically on
`G₀ := (⊥ : ColoredDigraph (Fin 3) (Fin 1))`. -/
theorem disjointW2Sum_bot_fin3_eq_zero :
    disjointW2Sum (⊥ : ColoredDigraph (Fin 3) (Fin 1)) (fun _ _ ↦ (1 : ℤ)) = 0 := by
  have hempty : (Finset.univ.filter fun t : Fin 3 × Fin 3 × Fin 3 × Fin 3 ↦
      t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro ⟨p, q, r, s⟩ _ ⟨h1, h2, h3⟩
    omega
  simp [disjointW2Sum, hempty]

/-- On `G₀ := (⊥ : ColoredDigraph (Fin 3) (Fin 1))` with constant weight `1 : ℤ`, `pieTerm G₀ 2`
evaluates to `1` (contributed by the 3-letter word `x₀ x₁ x₂` with overlapping bad pairs
`(x₀, x₁)` and `(x₁, x₂)`). -/
theorem wordEvalHom_pieTerm_two_bot_fin3 :
    wordEvalHom (fun (_ : Fin 3) (_ : Fin 1) ↦ (1 : ℤ))
      (pieTerm (⊥ : ColoredDigraph (Fin 3) (Fin 1)) 2) = 1 := by
  let G₀ : ColoredDigraph (Fin 3) (Fin 1) := ⊥
  let x₀ : Fin 3 → Fin 1 → ℤ := fun _ _ ↦ 1
  rw [wordEvalHom_pieTerm_two, disjointW2Sum_bot_fin3_eq_zero, zero_add]
  change overlapW2Sum G₀ x₀ = 1
  have h3 : (Finset.univ.filter fun t : Fin 3 × Fin 3 × Fin 3 ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2) =
      {(0, 1, 2)} := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have hc : (@Finset.filter (Fin 1 × Fin 1 × Fin 1) (fun c ↦
      IsBadPair G₀ ((0 : Fin 3), c.1) (1, c.2.1) ∧
        IsBadPair G₀ ((1 : Fin 3), c.2.1) (2, c.2.2))
      (Classical.decPred _) Finset.univ) = {(0, 0, 0)} := by
    ext ⟨a, b, d⟩
    fin_cases a
    fin_cases b
    fin_cases d
    simp [G₀]
  have hgt : (Finset.univ.filter fun g : Fin 3 ↦ 2 < g) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro g _ hg
    omega
  rw [overlapW2Sum, h3, Finset.sum_singleton, hc, Finset.sum_singleton, hgt]
  simp [x₀]

private lemma wordEvalHom_bestWords_bot_fin3 :
    wordEvalHom (fun (_ : Fin 3) (_ : Fin 1) ↦ (1 : ℤ))
      (∑ w ∈ bestWordsFinset (⊥ : ColoredDigraph (Fin 3) (Fin 1)),
        MonoidAlgebra.single w (1 : ℤ)) = 4 := by
  let G₀ : ColoredDigraph (Fin 3) (Fin 1) := ⊥
  let x₀ : Fin 3 → Fin 1 → ℤ := fun _ _ ↦ 1
  have htop : G₀.IsTopologicallyOrdered := fun c _ _ hadj ↦ by
    rw [bot_ofColor] at hadj; exact False.elim hadj
  rw [eval_bestWords_eq_one_add_sum_pathWeight htop x₀]
  have hbij :
      ∑ p ∈ G₀.pathsFinset htop.isAcyclic, G₀.pathWeight x₀ p =
        ∑ u : Fin 3, G₀.pathWeight x₀ ⟨u, u, TauCeti.ArrowWalk.nil u⟩ := by
    symm
    refine Finset.sum_bij (fun u _ ↦ ⟨u, u, TauCeti.ArrowWalk.nil u⟩)
      (fun u _ ↦ G₀.mem_pathsFinset htop.isAcyclic _)
      (fun _ _ _ _ h ↦ (Sigma.mk.inj_iff.mp h).1) (fun ⟨u, _, q⟩ _ ↦ ?_) (fun _ _ ↦ rfl)
    cases q with
    | nil => exact ⟨u, Finset.mem_univ u, rfl⟩
    | cons _ e => exact False.elim (by simpa [G₀] using e.2.down)
  rw [hbij]; simp [G₀.pathWeight_nil x₀, x₀]

private lemma wordEvalHom_pieTerm_one_bot_fin3 :
    wordEvalHom (fun (_ : Fin 3) (_ : Fin 1) ↦ (1 : ℤ))
      (pieTerm (⊥ : ColoredDigraph (Fin 3) (Fin 1)) 1) = 5 := by
  let G₀ : ColoredDigraph (Fin 3) (Fin 1) := ⊥
  let x₀ : Fin 3 → Fin 1 → ℤ := fun _ _ ↦ 1
  rw [wordEvalHom_pieTerm_one]
  have hpairs : (Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 < p.2)) =
      {(0, 1), (0, 2), (1, 2)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    omega
  have hne0 : ((0 : Fin 3), (1 : Fin 3)) ∉ ({((0 : Fin 3), (2 : Fin 3)), (1, 2)} :
      Finset (Fin 3 × Fin 3)) := by decide
  have hne1 : ((0 : Fin 3), (2 : Fin 3)) ≠ ((1 : Fin 3), (2 : Fin 3)) := by decide
  rw [hpairs, Finset.sum_insert hne0, Finset.sum_pair hne1]
  have hprod : ∀ (r s : Fin 3),
      w1PairEval G₀ x₀ r s =
        (∏ _ ∈ Finset.univ.filter (fun g ↦ g < r), (2 : ℤ)) *
        (∏ _ ∈ Finset.univ.filter (fun g ↦ s < g), (2 : ℤ)) := fun r s ↦ by
    rw [w1PairEval_def]
    have hnot : ∀ i : Fin 1, ¬ (G₀.ofColor i).Adj r s := fun i h ↦ by simp [G₀] at h
    simp [x₀, hnot]
  rw [hprod 0 1, hprod 0 2, hprod 1 2]
  have h0lt : (Finset.univ.filter fun g : Fin 3 ↦ g < 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro g _ hg; omega
  have h1lt : (Finset.univ.filter fun g : Fin 3 ↦ g < 1) = {0} := by
    ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]; omega
  have h1gt : (Finset.univ.filter fun g : Fin 3 ↦ 1 < g) = {2} := by
    ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]; omega
  have h2gt : (Finset.univ.filter fun g : Fin 3 ↦ 2 < g) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro g _ hg; omega
  rw [h0lt, h1lt, h1gt, h2gt]
  norm_num

/-- Concrete counterexample showing that the disjoint-only $W_2$ formula omits overlapping bad
pairs: on the edgeless digraph `G₀ := (⊥ : ColoredDigraph (Fin 3) (Fin 1))` with constant weight
`1 : ℤ`, we have `W₀ = 8`, `W₁ = 5`, `W₂ = 1`, `S = 4`, and `disjointW2Sum = 0`, so
`W₀ - W₁ + disjointW2Sum = 3 ≠ 4 = S`, whereas `W₀ - W₁ + W₂ = 4 = S`. -/
theorem disjointW2Sum_counterexample :
    let G₀ : ColoredDigraph (Fin 3) (Fin 1) := ⊥
    let x₀ : Fin 3 → Fin 1 → ℤ := fun _ _ ↦ 1
    wordEvalHom x₀ (pieTerm G₀ 0) = 8 ∧
      wordEvalHom x₀ (pieTerm G₀ 1) = 5 ∧
      wordEvalHom x₀ (pieTerm G₀ 2) = 1 ∧
      disjointW2Sum G₀ x₀ = 0 ∧
      wordEvalHom x₀ (∑ w ∈ bestWordsFinset G₀, MonoidAlgebra.single w (1 : ℤ)) = 4 ∧
      wordEvalHom x₀ (pieTerm G₀ 0) - wordEvalHom x₀ (pieTerm G₀ 1) +
        disjointW2Sum G₀ x₀ = 3 ∧
      wordEvalHom x₀ (pieTerm G₀ 0) - wordEvalHom x₀ (pieTerm G₀ 1) +
        disjointW2Sum G₀ x₀ ≠
        wordEvalHom x₀ (∑ w ∈ bestWordsFinset G₀, MonoidAlgebra.single w (1 : ℤ)) := by
  intro G₀ x₀
  have h0 : wordEvalHom x₀ (pieTerm G₀ 0) = 8 := by
    rw [wordEvalHom_pieTerm_zero]
    simp [x₀]
  have h1 := wordEvalHom_pieTerm_one_bot_fin3
  have h2 := wordEvalHom_pieTerm_two_bot_fin3
  have hd := disjointW2Sum_bot_fin3_eq_zero
  have hs := wordEvalHom_bestWords_bot_fin3
  dsimp only [G₀, x₀] at h0 h1 h2 hd hs ⊢
  exact ⟨h0, h1, h2, hd, hs, by omega, by omega⟩

end DisjointW2Counterexample

end

end ColoredDigraph

end Papers.arxiv_2204_03367
