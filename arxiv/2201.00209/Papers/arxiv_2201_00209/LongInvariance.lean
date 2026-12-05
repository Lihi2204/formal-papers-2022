module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassily Olegovich Manturov, "Cobordism
   invariants for knots with two indices", arXiv:2201.00209, https://arxiv.org/abs/2201.00209.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_00209.WordConstruction

import Mathlib.Algebra.BigOperators.Fin

/-!
# Long-Knot Invariance of `w(D)` and `w_after(D)`

This module proves invariance of `wordWith`, `wordBefore` (`w(D)`), and `wordAfter` (`w_after(D)`)
under parity-respecting crossing relabellings and Reidemeister moves R1, R2, and R3 on long
virtual knots (Theorem 1 and Remark 2 of Manturov's *Cobordism invariants for knots with two
indices*, `arXiv:2201.00209`), together with the long-knot form of Remark 1 on odd-parity
obstructions.

## Main declarations

* `Papers.arxiv_2201_00209.wordWith_eq_of_isRelabelStep`, `wordWith_eq_of_isR1Step`,
  `wordWith_eq_of_isR2Step`, `wordWith_eq_of_isR3Step`: step invariance of `wordWith`.
* `Papers.arxiv_2201_00209.wordWith_eq_of_longIndexedStep` and
  `wordWith_eq_of_longIndexedEquiv`: invariance under parity-respecting long Reidemeister moves.
* `Papers.arxiv_2201_00209.wordBefore_eq_of_longIndexedEquiv` and
  `Papers.arxiv_2201_00209.wordAfter_eq_of_longIndexedEquiv`: long-knot invariance of `w(D)` and
  `w_after(D)`.
* `Papers.arxiv_2201_00209.not_longIndexedEquiv_empty_of_isParityOdd`: any `p`-odd long diagram
  (`p ≠ 0`) is non-trivial.

## Source correspondence

* Section 2, Remark 1 (long-knot odd-parity non-triviality):
  `not_longIndexedEquiv_empty_of_isParityOdd`.
* Section 2.1, Theorem 1: `wordBefore_eq_of_isRelabelStep`, `wordBefore_eq_of_isR1Step`,
  `wordBefore_eq_of_isR2Step`, `wordBefore_eq_of_isR3Step`, `wordBefore_eq_of_longIndexedEquiv`.
* Section 2.1, Remark 2: `wordAfter_eq_of_isRelabelStep`, `wordAfter_eq_of_isR1Step`,
  `wordAfter_eq_of_isR2Step`, `wordAfter_eq_of_isR3Step`, `wordAfter_eq_of_longIndexedEquiv`.
-/

public section

namespace Papers.arxiv_2201_00209

open TauCeti

/-! ### Private `Gen8` and `List.finRange` helpers -/

private lemma gen_mul_eq_flip_both {x y : Gen8} (hcap : x.isCapital = y.isCapital)
    (hdiff : (x ∈ ([.a, .a', .A, .A'] : List Gen8) ∧ y ∈ ([.b, .b', .B, .B'] : List Gen8)) ∨
      (x ∈ ([.b, .b', .B, .B'] : List Gen8) ∧ y ∈ ([.a, .a', .A, .A'] : List Gen8))) :
    gen x.flipPrime * gen y = gen y * gen x ∧ gen x * gen y.flipPrime = gen y * gen x := by
  constructor <;>
  · apply mulEquivDihedralProd.injective; rw [map_mul, map_mul]
    cases x <;> cases y <;>
      simp only [Gen8.isCapital_a, Gen8.isCapital_b, Gen8.isCapital_a', Gen8.isCapital_b',
        Gen8.isCapital_A, Gen8.isCapital_B, Gen8.isCapital_A', Gen8.isCapital_B',
        Gen8.flipPrime_a, Gen8.flipPrime_b, Gen8.flipPrime_a', Gen8.flipPrime_b',
        Gen8.flipPrime_A, Gen8.flipPrime_B, Gen8.flipPrime_A', Gen8.flipPrime_B',
        mulEquivDihedralProd_gen_a, mulEquivDihedralProd_gen_b, mulEquivDihedralProd_gen_a',
        mulEquivDihedralProd_gen_b', mulEquivDihedralProd_gen_A, mulEquivDihedralProd_gen_B,
        mulEquivDihedralProd_gen_A', mulEquivDihedralProd_gen_B'] at hcap hdiff ⊢
    all_goals first | exact absurd hcap (by decide) | exact absurd hdiff (by decide) | decide

private lemma list_eq_of_pairwise_lt {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hm => absurd ((hm b).mpr List.mem_cons_self) (by simp)
  | a :: _, [], _, _, hm => absurd ((hm a).mp List.mem_cons_self) (by simp)
  | a :: t₁, b :: t₂, hp₁, hp₂, hm => by
      have hab : a = b := by
        rcases List.mem_cons.mp ((hm a).mp List.mem_cons_self) with rfl | ha
        · rfl
        · rcases List.mem_cons.mp ((hm b).mpr List.mem_cons_self) with rfl | hb
          · rfl
          · exact absurd ((List.pairwise_cons.mp hp₁).1 b hb)
              (lt_asymm ((List.pairwise_cons.mp hp₂).1 a ha))
      subst hab; congr 1
      refine list_eq_of_pairwise_lt (List.pairwise_cons.mp hp₁).2 (List.pairwise_cons.mp hp₂).2
        fun x => ⟨fun hx => (List.mem_cons.mp ((hm x).mp (List.mem_cons_of_mem a hx))).resolve_left
          (ne_of_gt ((List.pairwise_cons.mp hp₁).1 x hx)),
          fun hx => (List.mem_cons.mp ((hm x).mpr (List.mem_cons_of_mem a hx))).resolve_left
            (ne_of_gt ((List.pairwise_cons.mp hp₂).1 x hx))⟩

private lemma prod_finRange_eq_of_strictMono {M m : ℕ} {G : Type*} [Monoid G]
    (vEmb : Fin m → Fin M) (hv : StrictMono vEmb) (g : Fin M → G) (f : Fin m → G)
    (hg_on : ∀ j : Fin m, g (vEmb j) = f j) (hg_off : ∀ i : Fin M, i ∉ Set.range vEmb → g i = 1) :
    ((List.finRange M).map g).prod = ((List.finRange m).map f).prod := by
  classical
  have hpw : ∀ N, (List.finRange N).Pairwise (· < ·) := fun N => by
    rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simpa using hij
  let P : Fin M → Bool := fun i => decide (i ∈ Set.range vEmb)
  have hfilter : (List.finRange M).filter P = (List.finRange m).map vEmb := by
    refine list_eq_of_pairwise_lt ((hpw M).filter P)
      ((hpw m).map vEmb fun _ _ h => hv h) fun x => ?_
    simp [P, List.mem_filter, List.mem_map, List.mem_finRange]
  have hfilt : ∀ l : List (Fin M), ((l.filter P).map g).prod = (l.map g).prod := fun l => by
    induction l with
    | nil => simp
    | cons a t ih =>
      cases hPa : P a
      · simp [hPa, hg_off a (by simpa [P] using hPa), ih]
      · simp [hPa, ih]
  calc ((List.finRange M).map g).prod = (((List.finRange M).filter P).map g).prod := (hfilt _).symm
    _ = (((List.finRange m).map vEmb).map g).prod := by rw [hfilter]
    _ = ((List.finRange m).map f).prod := by simp [List.map_map, Function.comp_def, hg_on]

private lemma prod_finRange_eq_of_adjacent_pair_eq {M : ℕ} {G : Type*} [Monoid G]
    {i j : Fin M} (hij : j.val = i.val + 1) (g g' : Fin M → G)
    (hrest : ∀ k : Fin M, k ≠ i → k ≠ j → g' k = g k) (hpair : g' i * g' j = g i * g j) :
    ((List.finRange M).map g').prod = ((List.finRange M).map g).prod := by
  let l₁ := (List.finRange M).take i.val; let l₂ := (List.finRange M).drop (i.val + 2)
  have hdrop1 : (List.finRange M).drop i.val = i :: (List.finRange M).drop (i.val + 1) := by
    rw [List.drop_eq_getElem_cons (by simp)]; congr 1; simp
  have hdrop2 : (List.finRange M).drop (i.val + 1) = j :: l₂ := by
    rw [List.drop_eq_getElem_cons (by simp [← hij, j.isLt])]; congr 1; exact Fin.ext (by simp [hij])
  have hsplit : List.finRange M = l₁ ++ i :: j :: l₂ := by
    rw [← List.take_append_drop i.val (List.finRange M), hdrop1, hdrop2]
  have hnodup : (l₁ ++ i :: j :: l₂).Nodup := hsplit ▸ List.nodup_finRange M
  have hm₁ : l₁.map g' = l₁.map g := List.map_congr_left fun k hk => by
    have h1 := (List.nodup_append.mp hnodup).2.2 k hk
    exact hrest k (h1 i List.mem_cons_self) (h1 j (List.mem_cons_of_mem i List.mem_cons_self))
  have hm₂ : l₂.map g' = l₂.map g := List.map_congr_left fun k hk => by
    have h3 := List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1
    have h4 := List.nodup_cons.mp h3.2
    exact hrest k (fun heq => h3.1 (heq ▸ List.mem_cons_of_mem j hk)) (fun heq => h4.1 (heq ▸ hk))
  rw [hsplit]
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, hm₁, hm₂,
    ← mul_assoc]
  rw [mul_assoc (l₁.map g).prod (g' i) (g' j), hpair, ← mul_assoc]

private lemma lt_iff_lt_of_val_eq_add_one {N : ℕ} {u v k : Fin N}
    (huv : v.val = u.val + 1) (hku : k ≠ u) (hkv : k ≠ v) : (k < u ↔ k < v) ∧ (u < k ↔ v < k) := by
  simp only [Fin.lt_def, ne_eq, Fin.ext_iff] at hku hkv ⊢; omega

/-! ### Invariance under long-knot Reidemeister moves -/

section LongInvariance

private lemma kinkVisit_inl_strictMono (n : ℕ) (k : Fin (2 * n + 1)) :
    StrictMono (fun j : Fin (2 * n) => BasedOrientedGaussCode.kinkVisitEquiv n k (.inl j)) := by
  intro a b hab
  simp only [Fin.lt_def, BasedOrientedGaussCode.kinkVisitEquiv_apply_inl_val] at hab ⊢
  split_ifs <;> omega

private lemma cCount_insertKink_inl {n : ℕ} (before : Bool) (D : IndexedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (s : ℤˣ) (j : Fin (2 * n)) :
    cCount before (D.insertKink k o s) (BasedOrientedGaussCode.kinkVisitEquiv n k (.inl j)) =
      cCount before D j := by
  let e := BasedOrientedGaussCode.kinkVisitEquiv n k
  have hmono := kinkVisit_inl_strictMono n k
  simp only [cCount_def, Finset.card_filter]; rw [← e.sum_comp, Fintype.sum_sum_type]
  have hzero : (∑ t : Fin 2, if (if before = true then e (.inr t) <
        (D.insertKink k o s).code.partner.val (e (.inl j))
      else (D.insertKink k o s).code.partner.val (e (.inl j)) < e (.inr t)) ∧
      (D.insertKink k o s).parity ((D.insertKink k o s).code.visit (e (.inr t))) = idxC ∧
      (D.insertKink k o s).code.over (e (.inr t)) =
        (D.insertKink k o s).code.over (e (.inl j)) then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun t _ => by simp [e, idxC_ne_zero.symm]
  rw [hzero, add_zero]; refine Finset.sum_congr rfl fun a _ => ?_
  simp only [IndexedGaussCode.code_insertKink, BasedOrientedGaussCode.partner_insertKink_inl,
    BasedOrientedGaussCode.over_insertKink_inl]
  cases before <;> simp [e, hmono.lt_iff_lt]

/-- A crossing relabelling step preserves `wordWith`. -/
theorem wordWith_eq_of_isRelabelStep {n : ℕ} (before : Bool) {D D' : IndexedGaussCode n}
    (h : IsRelabelStep D D') : wordWith before D' = wordWith before D := by
  rcases h with ⟨e, rfl⟩; exact wordWith_relabel before D e

/-- A first Reidemeister step preserves `wordWith`. -/
theorem wordWith_eq_of_isR1Step {n : ℕ} (before : Bool) {D : IndexedGaussCode n}
    {D' : IndexedGaussCode (n + 1)} (h : IsR1Step D D') :
    wordWith before D' = wordWith before D := by
  rcases h with ⟨k, o, s, rfl⟩; let e := BasedOrientedGaussCode.kinkVisitEquiv n k
  rw [wordWith_def, wordWith_def]
  refine prod_finRange_eq_of_strictMono (fun j => e (.inl j)) (kinkVisit_inl_strictMono n k)
    (letterWith before (D.insertKink k o s)) (letterWith before D)
    (fun j => letterWith_eq_of_eq (by simp [e]) (by simp [e]) (by rw [cCount_insertKink_inl]))
    fun i hi => by
      rcases hx : e.symm i with j | t
      · exact absurd ⟨j, ((Equiv.symm_apply_eq e).mp hx).symm⟩ hi
      · apply letterWith_of_parity_zero; rw [(Equiv.symm_apply_eq e).mp hx]; simp [e]

private lemma isR2Step_partner_vEmb {n : ℕ} {D : IndexedGaussCode n}
    {D' : IndexedGaussCode (n + 2)} {vEmb : Fin (2 * n) → Fin (2 * (n + 2))}
    (hvEmb : StrictMono vEmb)
    (hvisit : ∀ j : Fin (2 * n), D'.code.visit (vEmb j) = (D.code.visit j).castAdd 2)
    (j : Fin (2 * n)) : D'.code.partner.val (vEmb j) = vEmb (D.code.partner.val j) := by
  have heq : D'.code.visit (vEmb j) = D'.code.visit (vEmb (D.code.partner.val j)) := by
    rw [hvisit j, hvisit (D.code.partner.val j), D.code.visit_partner]
  rcases (D'.code.visit_eq_iff (vEmb j) (vEmb (D.code.partner.val j))).mp heq with h | h
  · exact absurd (hvEmb.injective h) (D.code.partner.apply_ne j)
  · exact h.symm

private lemma r2_sum_split {n : ℕ} {vEmb : Fin (2 * n) → Fin (2 * (n + 2))}
    {p₀ p₁ q₀ q₁ : Fin (2 * (n + 2))} (hvEmb : StrictMono vEmb)
    (hp01 : p₁.val = p₀.val + 1) (hq01 : q₁.val = q₀.val + 1)
    (hpq00 : p₀ ≠ q₀) (hpq01 : p₀ ≠ q₁) (hpq10 : p₁ ≠ q₀) (hpq11 : p₁ ≠ q₁)
    (hrange : ∀ i, i ∈ Set.range vEmb ↔ i ≠ p₀ ∧ i ≠ p₁ ∧ i ≠ q₀ ∧ i ≠ q₁)
    (g : Fin (2 * (n + 2)) → ℕ) :
    ∑ k : Fin (2 * (n + 2)), g k =
      (∑ j : Fin (2 * n), g (vEmb j)) + (g p₀ + g p₁ + g q₀ + g q₁) := by
  classical
  let s : Finset (Fin (2 * (n + 2))) := Finset.univ.image vEmb
  have hs_sum : ∑ k ∈ s, g k = ∑ j : Fin (2 * n), g (vEmb j) :=
    Finset.sum_image fun _ _ _ _ h => hvEmb.injective h
  have hp01_ne : p₀ ≠ p₁ := fun h => by have := congrArg Fin.val h; omega
  have hq01_ne : q₀ ≠ q₁ := fun h => by have := congrArg Fin.val h; omega
  have hsc : sᶜ = {p₀, p₁, q₀, q₁} := by
    ext k; simp only [s, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    have h := (hrange k).not; simp only [Set.mem_range, not_and, not_not] at h
    constructor
    · intro hk
      by_cases h1 : k = p₀; · left; exact h1
      by_cases h2 : k = p₁; · right; left; exact h2
      by_cases h3 : k = q₀; · right; right; left; exact h3
      right; right; right; exact h.mp hk h1 h2 h3
    · rintro (rfl | rfl | rfl | rfl) <;> intro ⟨j, hj⟩ <;>
        have hmem := (hrange _).mp ⟨j, hj⟩ <;> tauto
  rw [← Finset.sum_add_sum_compl s g, hs_sum, hsc,
    Finset.sum_insert (by simp [hp01_ne, hpq00, hpq01]), Finset.sum_insert (by simp [hpq10, hpq11]),
    Finset.sum_insert (by simp [hq01_ne]), Finset.sum_singleton]; omega

private lemma cCount_isR2Step_pair_eq {n : ℕ} (before : Bool) {D' : IndexedGaussCode (n + 2)}
    {u₀ u₁ v₀ v₁ : Fin (2 * (n + 2))} (hv01 : v₁.val = v₀.val + 1)
    (hu_over : D'.code.over u₀ = D'.code.over u₁)
    (hpart : (D'.code.partner.val u₀ = v₀ ∧ D'.code.partner.val u₁ = v₁) ∨
      (D'.code.partner.val u₀ = v₁ ∧ D'.code.partner.val u₁ = v₀))
    (hv0_ne : D'.parity (D'.code.visit v₀) ≠ idxC)
    (hv1_ne : D'.parity (D'.code.visit v₁) ≠ idxC) : cCount before D' u₀ = cCount before D' u₁ := by
  simp only [cCount_def, hu_over]; congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hord, hkC, hko⟩ <;> refine ⟨?_, hkC, hko⟩ <;>
    have hlt := lt_iff_lt_of_val_eq_add_one hv01
      (fun heq => hv0_ne (by rw [← heq, hkC])) (fun heq => hv1_ne (by rw [← heq, hkC]))
  · rcases hpart with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩ <;>
      (rw [hp0] at hord; rw [hp1]; cases before <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hord ⊢)
    · exact hlt.2.mp hord
    · exact hlt.1.mp hord
    · exact hlt.2.mpr hord
    · exact hlt.1.mpr hord
  · rcases hpart with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩ <;>
      (rw [hp1] at hord; rw [hp0]; cases before <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hord ⊢)
    · exact hlt.2.mpr hord
    · exact hlt.1.mpr hord
    · exact hlt.2.mp hord
    · exact hlt.1.mp hord

/-- A second Reidemeister step preserves `wordWith`. -/
theorem wordWith_eq_of_isR2Step {n : ℕ} (before : Bool) {D : IndexedGaussCode n}
    {D' : IndexedGaussCode (n + 2)} (h : IsR2Step D D') :
    wordWith before D' = wordWith before D := by
  rcases h with ⟨vEmb, p₀, p₁, q₀, q₁, hvEmb, hp01, hq01, hpq00, hpq01, hpq10, hpq11,
    hrange, hvisit, hover, _, hpar, hvp, hvq, hop, _, hpar_new⟩
  have hpart := isR2Step_partner_and_over hpq00 hpq01 hpq10 hpq11 hvp hvq hop
  have hq_over : D'.code.over q₀ = D'.code.over q₁ := by rw [hpart.2.1, hpart.2.2]
  have hpar_pq : ∀ k ∈ ({p₀, p₁, q₀, q₁} : Finset _),
      D'.parity (D'.code.visit k) = D'.parity (Fin.last n).castSucc := fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · rcases hvp with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1, hpar_new]
    · rcases hvp with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2, hpar_new]
    · rcases hvq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1, hpar_new]
    · rcases hvq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2, hpar_new]
  have hc_old : ∀ j : Fin (2 * n), letterWith before D' (vEmb j) = letterWith before D j := by
    intro j; have hpj := isR2Step_partner_vEmb hvEmb hvisit j
    have hne := (hrange _).mp ⟨D.code.partner.val j, hpj.symm⟩
    let g : Fin (2 * (n + 2)) → ℕ := fun k =>
      if (if before = true then k < D'.code.partner.val (vEmb j)
          else D'.code.partner.val (vEmb j) < k) ∧
        D'.parity (D'.code.visit k) = idxC ∧ D'.code.over k = D'.code.over (vEmb j) then 1 else 0
    have hgp : g p₀ = g p₁ := by
      have hlt := lt_iff_lt_of_val_eq_add_one hp01 hne.1 hne.2.1
      have hpp := (hpar_pq p₀ (by simp)).trans (hpar_pq p₁ (by simp)).symm
      simp only [g, hpp, hop]; cases before <;> simp [hlt.1, hlt.2]
    have hgq : g q₀ = g q₁ := by
      have hlt := lt_iff_lt_of_val_eq_add_one hq01 hne.2.2.1 hne.2.2.2
      have hpq := (hpar_pq q₀ (by simp)).trans (hpar_pq q₁ (by simp)).symm
      simp only [g, hpq, hq_over]; cases before <;> simp [hlt.1, hlt.2]
    have hold : (∑ k : Fin (2 * n), g (vEmb k)) = cCount before D j := by
      rw [cCount_def, Finset.card_filter]; refine Finset.sum_congr rfl fun k _ => ?_
      simp only [g, hpj, hvisit, hpar, hover]; cases before <;> simp [hvEmb.lt_iff_lt]
    have hcc : cCount before D' (vEmb j) % 2 = cCount before D j % 2 := by
      have hc1 : cCount before D' (vEmb j) = ∑ k, g k := by rw [cCount_def, Finset.card_filter]
      rw [hc1, r2_sum_split hvEmb hp01 hq01 hpq00 hpq01 hpq10 hpq11 hrange g, hold, hgp, hgq]; omega
    exact letterWith_eq_of_eq (by rw [hvisit, hpar]) (hover j) hcc
  have hout : ∀ i : Fin (2 * (n + 2)), i ∉ Set.range vEmb → i ∈ ({p₀, p₁, q₀, q₁} : Finset _) := by
    intro i hi; have h1 := (hrange i).not.mp hi
    simp only [not_and, not_not, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
    by_cases hp0 : i = p₀; · left; exact hp0
    by_cases hp1 : i = p₁; · right; left; exact hp1
    by_cases hq0 : i = q₀; · right; right; left; exact hq0
    right; right; right; exact h1 hp0 hp1 hq0
  rw [wordWith_def, wordWith_def]
  have hnt_step : (D'.parity (Fin.last n).castSucc = idxA ∨
      D'.parity (Fin.last n).castSucc = idxB) →
      ((List.finRange (2 * (n + 2))).map (letterWith before D')).prod =
        ((List.finRange (2 * n)).map (letterWith before D)).prod := fun hnt => by
    have hneC : D'.parity (Fin.last n).castSucc ≠ idxC := by
      rcases hnt with h | h <;> rw [h] <;> first | exact idxA_ne_idxC | exact idxB_ne_idxC
    have hpart_q : (D'.code.partner.val q₀ = p₀ ∧ D'.code.partner.val q₁ = p₁) ∨
        (D'.code.partner.val q₀ = p₁ ∧ D'.code.partner.val q₁ = p₀) := by
      rcases hpart.1 with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
      · exact Or.inl ⟨D'.code.partner.apply_eq_of_apply_eq hp0,
          D'.code.partner.apply_eq_of_apply_eq hp1⟩
      · exact Or.inr ⟨D'.code.partner.apply_eq_of_apply_eq hp1,
          D'.code.partner.apply_eq_of_apply_eq hp0⟩
    have hpair : ∀ {u₀ u₁ v₀ v₁ : Fin (2 * (n + 2))},
        u₀ ∈ ({p₀, p₁, q₀, q₁} : Finset _) → u₁ ∈ ({p₀, p₁, q₀, q₁} : Finset _) →
        v₀ ∈ ({p₀, p₁, q₀, q₁} : Finset _) → v₁ ∈ ({p₀, p₁, q₀, q₁} : Finset _) →
        v₁.val = v₀.val + 1 → D'.code.over u₀ = D'.code.over u₁ →
        ((D'.code.partner.val u₀ = v₀ ∧ D'.code.partner.val u₁ = v₁) ∨
          (D'.code.partner.val u₀ = v₁ ∧ D'.code.partner.val u₁ = v₀)) →
        letterWith before D' u₀ * letterWith before D' u₁ = 1 :=
      fun hu₀ hu₁ hv₀ hv₁ hv01 ho hp => by
        have hcc := cCount_isR2Step_pair_eq before hv01 ho hp
          (by rw [hpar_pq _ hv₀]; exact hneC) (by rw [hpar_pq _ hv₁]; exact hneC)
        rw [letterWith_eq_of_eq ((hpar_pq _ hu₀).trans (hpar_pq _ hu₁).symm) ho
          (congrArg (· % 2) hcc)]
        rcases hnt with hA | hB
        · rw [letterWith_of_parity_idxA before D' ((hpar_pq _ hu₁).trans hA), gen_mul_gen]
        · rw [letterWith_of_parity_idxB before D' ((hpar_pq _ hu₁).trans hB), gen_mul_gen]
    have hlet_p := hpair (by simp) (by simp) (by simp) (by simp) hq01 hop hpart.1
    have hlet_q := hpair (by simp) (by simp) (by simp) (by simp) hp01 hq_over hpart_q
    let g1 := fun k => if k = p₀ ∨ k = p₁ then 1 else letterWith before D' k
    let g2 := fun k => if k = q₀ ∨ k = q₁ then 1 else g1 k
    rw [(prod_finRange_eq_of_adjacent_pair_eq hp01 (letterWith before D') g1
        (fun k hk0 hk1 => by simp [g1, hk0, hk1]) (by simp [g1, hlet_p])).symm,
      (prod_finRange_eq_of_adjacent_pair_eq hq01 g1 g2 (fun k hk0 hk1 => by simp [g2, hk0, hk1])
        (by simp [g2, g1, hpq00.symm, hpq01.symm, hpq10.symm, hpq11.symm, hlet_q])).symm]
    refine prod_finRange_eq_of_strictMono vEmb hvEmb g2 (letterWith before D)
      (fun j => by have hj := (hrange (vEmb j)).mp ⟨j, rfl⟩
                   simp [g2, g1, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2, hc_old j])
      fun i hi => by
        rcases Finset.mem_insert.mp (hout i hi) with rfl | hi'
        · simp [g2, g1]
        rcases Finset.mem_insert.mp hi' with rfl | hi''
        · simp [g2, g1]
        rcases Finset.mem_insert.mp hi'' with rfl | hi'''
        · simp [g2]
        rw [Finset.mem_singleton.mp hi''']; simp [g2]
  rcases eq_zero_or_a_or_b_or_c (D'.parity (Fin.last n).castSucc) with h0 | ha | hb | hc
  · exact prod_finRange_eq_of_strictMono vEmb hvEmb _ _ hc_old fun i hi =>
      letterWith_of_parity_zero before D' ((hpar_pq i (hout i hi)).trans h0)
  · exact hnt_step (Or.inl ha)
  · exact hnt_step (Or.inr hb)
  · exact prod_finRange_eq_of_strictMono vEmb hvEmb _ _ hc_old fun i hi =>
      letterWith_of_parity_idxC before D' ((hpar_pq i (hout i hi)).trans hc)

private lemma r3_σ_sq {N : ℕ} {i₁ j₁ i₂ j₂ i₃ j₃ : Fin N}
    (h12a : i₁ ≠ i₂) (h12b : i₁ ≠ j₂) (h12c : j₁ ≠ i₂) (h12d : j₁ ≠ j₂)
    (h13a : i₁ ≠ i₃) (h13b : i₁ ≠ j₃) (h13c : j₁ ≠ i₃) (h13d : j₁ ≠ j₃)
    (h23a : i₂ ≠ i₃) (h23b : i₂ ≠ j₃) (h23c : j₂ ≠ i₃) (h23d : j₂ ≠ j₃) :
    let σ := Equiv.swap i₁ j₁ * Equiv.swap i₂ j₂ * Equiv.swap i₃ j₃
    σ i₁ = j₁ ∧ σ j₁ = i₁ ∧ σ i₂ = j₂ ∧ σ j₂ = i₂ ∧ σ i₃ = j₃ ∧ σ j₃ = i₃ ∧
    (∀ x, x ∉ ({i₁, j₁, i₂, j₂, i₃, j₃} : Finset _) → σ x = x) ∧ (∀ x, σ (σ x) = x) := by
  intro σ
  have hs1 : σ i₁ = j₁ := by
    simp [σ, Equiv.swap_apply_of_ne_of_ne h13a h13b, Equiv.swap_apply_of_ne_of_ne h12a h12b]
  have hs2 : σ j₁ = i₁ := by
    simp [σ, Equiv.swap_apply_of_ne_of_ne h13c h13d, Equiv.swap_apply_of_ne_of_ne h12c h12d]
  have hs3 : σ i₂ = j₂ := by
    simp [σ, Equiv.swap_apply_of_ne_of_ne h23a h23b,
      Equiv.swap_apply_of_ne_of_ne h12b.symm h12d.symm]
  have hs4 : σ j₂ = i₂ := by
    simp [σ, Equiv.swap_apply_of_ne_of_ne h23c h23d,
      Equiv.swap_apply_of_ne_of_ne h12a.symm h12c.symm]
  have hs5 : σ i₃ = j₃ := by
    simp [σ, Equiv.swap_apply_of_ne_of_ne h23b.symm h23d.symm,
      Equiv.swap_apply_of_ne_of_ne h13b.symm h13d.symm]
  have hs6 : σ j₃ = i₃ := by
    simp [σ, Equiv.swap_apply_of_ne_of_ne h23a.symm h23c.symm,
      Equiv.swap_apply_of_ne_of_ne h13a.symm h13c.symm]
  have hsfix : ∀ x, x ∉ ({i₁, j₁, i₂, j₂, i₃, j₃} : Finset _) → σ x = x := fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rcases hx with ⟨h1, h2, h3, h4, h5, h6⟩
    simp [σ, Equiv.swap_apply_of_ne_of_ne h5 h6, Equiv.swap_apply_of_ne_of_ne h3 h4,
      Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine ⟨hs1, hs2, hs3, hs4, hs5, hs6, hsfix, fun x => ?_⟩
  by_cases h1 : x = i₁; · rw [h1, hs1, hs2]
  by_cases h2 : x = j₁; · rw [h2, hs2, hs1]
  by_cases h3 : x = i₂; · rw [h3, hs3, hs4]
  by_cases h4 : x = j₂; · rw [h4, hs4, hs3]
  by_cases h5 : x = i₃; · rw [h5, hs5, hs6]
  by_cases h6 : x = j₃; · rw [h6, hs6, hs5]
  rw [hsfix x (by simp [h1, h2, h3, h4, h5, h6]), hsfix x (by simp [h1, h2, h3, h4, h5, h6])]

private lemma r3_partner_σ {n : ℕ} {D D' : IndexedGaussCode n}
    (σ : Equiv.Perm (Fin (2 * n))) (hσ_sq : ∀ x, σ (σ x) = x)
    (hvisit : D'.code.visit = D.code.visit ∘ σ) (x : Fin (2 * n)) :
    D'.code.partner.val x = σ (D.code.partner.val (σ x)) := by
  have heq : D'.code.visit x = D'.code.visit (σ (D.code.partner.val (σ x))) := by
    simp [hvisit, hσ_sq, D.code.visit_partner]
  rcases (D'.code.visit_eq_iff x _).mp heq with h | h
  · have h' := congrArg σ h; rw [hσ_sq] at h'; exact absurd h' (D.code.partner.apply_ne (σ x))
  · exact h.symm

private lemma r3_pair_lt_iff {N : ℕ} {a b u v w σw k σk : Fin N}
    (hab : b.val = a.val + 1) (huv : v.val = u.val + 1) (hw : w = u ∨ w = v) (hσw : σw = u ∨ σw = v)
    (hk : k = a ∨ k = b) (hσk : σk = a ∨ σk = b)
    (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) :
    (k < σw ↔ σk < w) ∧ (σw < k ↔ w < σk) := by
  have hau' := Fin.val_ne_of_ne hau; have hav' := Fin.val_ne_of_ne hav
  have hbu' := Fin.val_ne_of_ne hbu; have hbv' := Fin.val_ne_of_ne hbv
  rcases hw with hw | hw <;> rcases hσw with hσw | hσw <;>
    rcases hk with hk | hk <;> rcases hσk with hσk | hσk <;>
    (rw [hw, hσw, hk, hσk]; simp only [Fin.lt_def]
     constructor <;> (constructor <;> intro h <;> omega))

private lemma r3_σ_lt_iff {N : ℕ} (σ : Equiv.Perm (Fin N)) {i₁ j₁ i₂ j₂ i₃ j₃ u v w k : Fin N}
    (h12a : i₁ ≠ i₂) (h12b : i₁ ≠ j₂) (h12c : j₁ ≠ i₂) (h12d : j₁ ≠ j₂)
    (h13a : i₁ ≠ i₃) (h13b : i₁ ≠ j₃) (h13c : j₁ ≠ i₃) (h13d : j₁ ≠ j₃)
    (h23a : i₂ ≠ i₃) (h23b : i₂ ≠ j₃) (h23c : j₂ ≠ i₃) (h23d : j₂ ≠ j₃)
    (hσ1i : σ i₁ = j₁) (hσ1j : σ j₁ = i₁) (hσ2i : σ i₂ = j₂) (hσ2j : σ j₂ = i₂)
    (hσ3i : σ i₃ = j₃) (hσ3j : σ j₃ = i₃)
    (hσfix : ∀ x, x ∉ ({i₁, j₁, i₂, j₂, i₃, j₃} : Finset _) → σ x = x)
    (hj1 : j₁.val = i₁.val + 1) (hj2 : j₂.val = i₂.val + 1) (hj3 : j₃.val = i₃.val + 1)
    (huv_pair : (u = i₁ ∧ v = j₁) ∨ (u = i₂ ∧ v = j₂) ∨ (u = i₃ ∧ v = j₃))
    (hw : w = u ∨ w = v) (hku : k ≠ u) (hkv : k ≠ v) :
    (k < σ w ↔ σ k < w) ∧ (σ w < k ↔ w < σ k) := by
  have hσw : σ w = u ∨ σ w = v := by
    rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hw with rfl | rfl <;>
      simp [hσ1i, hσ1j, hσ2i, hσ2j, hσ3i, hσ3j]
  have huv_val : v.val = u.val + 1 := by
    rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hmp : ∀ {a b : Fin N}, (k = a ∨ k = b) → σ a = b → σ b = a → b.val = a.val + 1 →
      a ≠ u → a ≠ v → b ≠ u → b ≠ v → (k < σ w ↔ σ k < w) ∧ (σ w < k ↔ w < σ k) :=
    fun hk hσa hσb hab hau hav hbu hbv =>
      r3_pair_lt_iff hab huv_val hw hσw hk (by rcases hk with rfl | rfl <;> simp [hσa, hσb])
        hau hav hbu hbv
  by_cases hk1 : k = i₁ ∨ k = j₁
  · rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hk1 with rfl | rfl <;> first | exact absurd rfl hku | exact absurd rfl hkv
    · exact hmp hk1 hσ1i hσ1j hj1 h12a h12b h12c h12d
    · exact hmp hk1 hσ1i hσ1j hj1 h13a h13b h13c h13d
  by_cases hk2 : k = i₂ ∨ k = j₂
  · rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hmp hk2 hσ2i hσ2j hj2 h12a.symm h12c.symm h12b.symm h12d.symm
    · rcases hk2 with rfl | rfl <;> first | exact absurd rfl hku | exact absurd rfl hkv
    · exact hmp hk2 hσ2i hσ2j hj2 h23a h23b h23c h23d
  by_cases hk3 : k = i₃ ∨ k = j₃
  · rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hmp hk3 hσ3i hσ3j hj3 h13a.symm h13c.symm h13b.symm h13d.symm
    · exact hmp hk3 hσ3i hσ3j hj3 h23a.symm h23c.symm h23b.symm h23d.symm
    · rcases hk3 with rfl | rfl <;> first | exact absurd rfl hku | exact absurd rfl hkv
  · rw [hσfix k (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at *; tauto)]
    have hlt := lt_iff_lt_of_val_eq_add_one huv_val hku hkv
    rcases hw with hw' | hw' <;> rcases hσw with h1 | h1 <;> rw [h1, hw'] <;> simp [hlt.1, hlt.2]

private lemma r3_partner_not_mem {n : ℕ} {D : IndexedGaussCode n} {c₁₂ c₁₃ c₂₃ : Fin n}
    {i₁ j₁ i₂ j₂ i₃ j₃ : Fin (2 * n)}
    (h12a : i₁ ≠ i₂) (h12b : i₁ ≠ j₂) (h12c : j₁ ≠ i₂) (h12d : j₁ ≠ j₂)
    (h13a : i₁ ≠ i₃) (h13b : i₁ ≠ j₃) (h13c : j₁ ≠ i₃) (h13d : j₁ ≠ j₃)
    (h23a : i₂ ≠ i₃) (h23b : i₂ ≠ j₃) (h23c : j₂ ≠ i₃) (h23d : j₂ ≠ j₃)
    (hv1 : (D.code.visit i₁ = c₁₂ ∧ D.code.visit j₁ = c₁₃) ∨
      (D.code.visit i₁ = c₁₃ ∧ D.code.visit j₁ = c₁₂))
    (hv2 : (D.code.visit i₂ = c₁₂ ∧ D.code.visit j₂ = c₂₃) ∨
      (D.code.visit i₂ = c₂₃ ∧ D.code.visit j₂ = c₁₂))
    (hv3 : (D.code.visit i₃ = c₁₃ ∧ D.code.visit j₃ = c₂₃) ∨
      (D.code.visit i₃ = c₂₃ ∧ D.code.visit j₃ = c₁₃))
    {x : Fin (2 * n)} (hx : x ∉ ({i₁, j₁, i₂, j₂, i₃, j₃} : Finset _)) :
    D.code.partner.val x ∉ ({i₁, j₁, i₂, j₂, i₃, j₃} : Finset _) := by
  let S : Finset (Fin (2 * n)) := {i₁, j₁, i₂, j₂, i₃, j₃}
  have h2vis : ∀ {u₁ u₂ : Fin (2 * n)}, u₁ ≠ u₂ → u₁ ∈ S → u₂ ∈ S →
      D.code.visit u₁ = D.code.visit u₂ → D.code.visit x ≠ D.code.visit u₁ :=
    fun hne hu₁ hu₂ heq hxu =>
      (D.code.visit_eq_iff _ _).mp heq |>.elim (fun h => hne h.symm) fun hpart =>
        (D.code.visit_eq_iff _ x).mp hxu.symm |>.elim (fun h => hx (h ▸ hu₁))
          fun hxp => hx ((hxp.trans hpart.symm) ▸ hu₂)
  have hxvis : D.code.visit x ∉ ({c₁₂, c₁₃, c₂₃} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_, ?_⟩
    · rcases hv1 with ⟨h1, _⟩ | ⟨_, h1⟩ <;> rcases hv2 with ⟨h2, _⟩ | ⟨_, h2⟩ <;>
        exact h1 ▸ h2vis (by first | exact h12a | exact h12b | exact h12c | exact h12d)
          (by simp [S]) (by simp [S]) (h1.trans h2.symm)
    · rcases hv1 with ⟨_, h1⟩ | ⟨h1, _⟩ <;> rcases hv3 with ⟨h3, _⟩ | ⟨_, h3⟩ <;>
        exact h1 ▸ h2vis (by first | exact h13c | exact h13d | exact h13a | exact h13b)
          (by simp [S]) (by simp [S]) (h1.trans h3.symm)
    · rcases hv2 with ⟨_, h2⟩ | ⟨h2, _⟩ <;> rcases hv3 with ⟨_, h3⟩ | ⟨h3, _⟩ <;>
        exact h2 ▸ h2vis (by first | exact h23d | exact h23c | exact h23b | exact h23a)
          (by simp [S]) (by simp [S]) (h2.trans h3.symm)
  intro hp_mem; apply hxvis; rw [← D.code.visit_partner x]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem ⊢
  rcases hp_mem with h | h | h | h | h | h <;> rw [h]
  · rcases hv1 with ⟨ha, _⟩ | ⟨ha, _⟩ <;> simp [ha]
  · rcases hv1 with ⟨_, hb⟩ | ⟨_, hb⟩ <;> simp [hb]
  · rcases hv2 with ⟨ha, _⟩ | ⟨ha, _⟩ <;> simp [ha]
  · rcases hv2 with ⟨_, hb⟩ | ⟨_, hb⟩ <;> simp [hb]
  · rcases hv3 with ⟨ha, _⟩ | ⟨ha, _⟩ <;> simp [ha]
  · rcases hv3 with ⟨_, hb⟩ | ⟨_, hb⟩ <;> simp [hb]

private lemma r3_cCount_shift {n : ℕ} (before : Bool) {D D' : IndexedGaussCode n}
    {u' v' z : Fin (2 * n)} (σ : Equiv.Perm (Fin (2 * n)))
    (hσ_sq : ∀ x, σ (σ x) = x) (hσu'v' : σ u' = v' ∧ σ v' = u') (hu'v'_lt : u' < v')
    (hS_ne : ∀ k, k ≠ u' → k ≠ v' →
      (k < σ (D.code.partner.val z) ↔ σ k < D.code.partner.val z) ∧
      (σ (D.code.partner.val z) < k ↔ D.code.partner.val z < σ k))
    (hpar : D'.parity = D.parity) (hvis : ∀ x, D'.code.visit x = D.code.visit (σ x))
    (hover : ∀ x, D'.code.over x = D.code.over (σ x))
    (hpart : ∀ x, D'.code.partner.val x = σ (D.code.partner.val (σ x)))
    (hpw : D.code.partner.val z = u' ∨ D.code.partner.val z = v')
    (hz_ne : D.parity (D.code.visit z) ≠ idxC) :
    ((D.parity (D.code.visit (σ (D.code.partner.val z))) ≠ idxC ∨
      D.code.over (σ (D.code.partner.val z)) ≠ D.code.over z) →
      cCount before D' (σ z) = cCount before D z) ∧
    ((D.parity (D.code.visit (σ (D.code.partner.val z))) = idxC ∧
      D.code.over (σ (D.code.partner.val z)) = D.code.over z) →
      cCount before D' (σ z) % 2 ≠ cCount before D z % 2) := by
  let w := D.code.partner.val z
  have hw_ord_opp : (σ w < w) ↔ ¬ (w < σ w) := by
    rcases hpw with h | h <;> dsimp only [w] <;> rw [h]
    · rw [hσu'v'.1]
      exact ⟨fun h1 => absurd h1 (not_lt_of_gt hu'v'_lt), fun h1 => absurd hu'v'_lt h1⟩
    · rw [hσu'v'.2]; exact ⟨fun _ => not_lt_of_gt hu'v'_lt, fun _ => hu'v'_lt⟩
  have hw_neC : D.parity (D.code.visit w) ≠ idxC := by
    dsimp only [w]; rw [D.code.visit_partner]; exact hz_ne
  let f' : Fin (2 * n) → ℕ := fun k =>
    if (if before = true then k < D'.code.partner.val (σ z) else D'.code.partner.val (σ z) < k) ∧
      D'.parity (D'.code.visit k) = idxC ∧ D'.code.over k = D'.code.over (σ z) then 1 else 0
  let f : Fin (2 * n) → ℕ := fun k =>
    if (if before = true then k < w else w < k) ∧
      D.parity (D.code.visit k) = idxC ∧ D.code.over k = D.code.over z then 1 else 0
  have hsplit : ∀ g : Fin (2 * n) → ℕ,
      ∑ k : Fin (2 * n), g k = g w + g (σ w) + ∑ k ∈ (Finset.univ.erase u').erase v', g k :=
    fun g => by
      have hpair : g w + g (σ w) = g u' + g v' := by
        rcases hpw with h | h <;> dsimp only [w] <;> rw [h]
        · rw [hσu'v'.1]
        · rw [hσu'v'.2, add_comm]
      rw [hpair, add_assoc]; symm
      rw [add_left_comm, ← Finset.sum_erase_add _ g (Finset.mem_univ u'), add_comm (g v'),
        ← Finset.sum_erase_add _ g (Finset.mem_erase.mpr
          ⟨(ne_of_lt hu'v'_lt).symm, Finset.mem_univ _⟩)]
      omega
  have hrest_eq : ∑ k ∈ (Finset.univ.erase u').erase v', f' k =
      ∑ k ∈ (Finset.univ.erase u').erase v', f k := by
    refine Finset.sum_bij (fun k _ => σ k) ?_ (fun _ _ _ _ h => σ.injective h) ?_ ?_
    · intro k hk; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
      exact ⟨fun h => hk.2 (σ.injective (h.trans hσu'v'.1.symm)),
        fun h => hk.1 (σ.injective (h.trans hσu'v'.2.symm))⟩
    · intro k hk; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      refine ⟨σ k, ?_, hσ_sq k⟩; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => hk.2 (σ.injective (h.trans hσu'v'.1.symm)),
        fun h => hk.1 (σ.injective (h.trans hσu'v'.2.symm))⟩
    · intro k hk; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      have hord := hS_ne k hk.2 hk.1
      simp only [f', f, hpart (σ z), hσ_sq z, hpar, hvis, hover]
      change (if (if before = true then k < σ (D.code.partner.val z)
            else σ (D.code.partner.val z) < k) ∧
          D.parity (D.code.visit (σ k)) = idxC ∧ D.code.over (σ k) = D.code.over z then 1 else 0) =
        (if (if before = true then σ k < D.code.partner.val z
            else D.code.partner.val z < σ k) ∧
          D.parity (D.code.visit (σ k)) = idxC ∧ D.code.over (σ k) = D.code.over z then 1 else 0)
      cases before <;> simp only [Bool.false_eq_true, ↓reduceIte, hord.1, hord.2]
  have hf'_w : f' (σ w) = 0 := by simp only [f', hpar, hvis, hσ_sq w]; simp [hw_neC]
  have hf_w : f w = 0 := by simp [f, hw_neC]
  have hc1 : cCount before D' (σ z) = ∑ k, f' k := by rw [cCount_def, Finset.card_filter]
  have hc2 : cCount before D z = ∑ k, f k := by rw [cCount_def, Finset.card_filter]
  have hf'_val : f' w = if (if before = true then w < σ w else σ w < w) ∧
      D.parity (D.code.visit (σ w)) = idxC ∧ D.code.over (σ w) = D.code.over z then 1 else 0 := by
    simp only [f', hpart (σ z), hσ_sq z, hpar, hvis, hover]; rfl
  have hf_val : f (σ w) = if (if before = true then σ w < w else w < σ w) ∧
      D.parity (D.code.visit (σ w)) = idxC ∧ D.code.over (σ w) = D.code.over z then 1 else 0 := rfl
  constructor
  · rintro (hnoC | hnoO) <;>
    · rw [hc1, hc2, hsplit f', hsplit f, hrest_eq, hf'_w, hf_w, hf'_val, hf_val]
      dsimp only [w]; first | simp [hnoC] | simp [hnoO]
  · rintro ⟨hC, hO⟩
    rw [hc1, hc2, hsplit f', hsplit f, hrest_eq, hf'_w, hf_w, hf'_val, hf_val]
    have hC' : D.parity (D.code.visit (σ w)) = idxC := hC
    have hO' : D.code.over (σ w) = D.code.over z := hO
    simp only [hC', hO', and_true]
    by_cases hlt : w < σ w
    · have hn : ¬ (σ w < w) := fun h => hw_ord_opp.mp h hlt
      cases before <;> simp only [Bool.false_eq_true, ↓reduceIte, hlt, hn] <;> omega
    · have hy : σ w < w := hw_ord_opp.mpr hlt
      cases before <;> simp only [Bool.false_eq_true, ↓reduceIte, hlt, hy] <;> omega

private lemma r3_partner_lookup {n : ℕ} {D : IndexedGaussCode n} {a b : Fin (2 * n)}
    (hab : a ≠ b) (hvis : D.code.visit a = D.code.visit b) : D.code.partner.val a = b :=
  ((D.code.visit_eq_iff a b).mp hvis).resolve_left hab.symm |>.symm

private lemma r3_pair_pick {α : Type*} {N : ℕ} {v : Fin N → α} {i j : Fin N}
    (σ : Equiv.Perm (Fin N)) (hσi : σ i = j) (hσj : σ j = i) {c₁ c₂ : α}
    (hv : (v i = c₁ ∧ v j = c₂) ∨ (v i = c₂ ∧ v j = c₁)) :
    ∃ u₁ u₂, (u₁ = i ∧ u₂ = j ∨ u₁ = j ∧ u₂ = i) ∧
      v u₁ = c₁ ∧ v u₂ = c₂ ∧ σ u₁ = u₂ ∧ σ u₂ = u₁ :=
  hv.elim (fun ⟨h1, h2⟩ => ⟨i, j, Or.inl ⟨rfl, rfl⟩, h1, h2, hσi, hσj⟩)
    fun ⟨h1, h2⟩ => ⟨j, i, Or.inr ⟨rfl, rfl⟩, h2, h1, hσj, hσi⟩

/-- A third Reidemeister step preserves `wordWith`. -/
theorem wordWith_eq_of_isR3Step {n : ℕ} (before : Bool) {D D' : IndexedGaussCode n}
    (h : IsR3Step D D') : wordWith before D' = wordWith before D := by
  rcases h with ⟨c₁₂, c₁₃, c₂₃, i₁, j₁, i₂, j₂, i₃, j₃,
    _, _, _, hj1, hj2, hj3,
    h12a, h12b, h12c, h12d, h13a, h13b, h13c, h13d, h23a, h23b, h23c, h23d,
    hv1, ho1i, ho1j, hv2, ho2ia, ho2ib, ho2ja, ho2jb, hv3, ho3i, ho3j,
    hpar_sum, hpar, _, hvis, hover⟩
  let σ := Equiv.swap i₁ j₁ * Equiv.swap i₂ j₂ * Equiv.swap i₃ j₃
  obtain ⟨hσ1i, hσ1j, hσ2i, hσ2j, hσ3i, hσ3j, hσfix, hσ_sq⟩ :=
    r3_σ_sq h12a h12b h12c h12d h13a h13b h13c h13d h23a h23b h23c h23d
  have hvis_app : ∀ x, D'.code.visit x = D.code.visit (σ x) := fun x => congrFun hvis x
  have hover_app : ∀ x, D'.code.over x = D.code.over (σ x) := fun x => congrFun hover x
  have hpart_app : ∀ x, D'.code.partner.val x = σ (D.code.partner.val (σ x)) :=
    r3_partner_σ σ hσ_sq hvis
  have hout : ∀ x : Fin (2 * n), x ∉ ({i₁, j₁, i₂, j₂, i₃, j₃} : Finset _) →
      letterWith before D' x = letterWith before D x := fun x hx => by
    have hpx := r3_partner_not_mem h12a h12b h12c h12d h13a h13b h13c h13d
      h23a h23b h23c h23d hv1 hv2 hv3 hx
    have hσx := hσfix x hx; have hσpx := hσfix _ hpx
    have hcc : cCount before D' x = cCount before D x := by
      simp only [cCount_def, Finset.card_filter, hpar, hvis_app, hover_app]
      rw [hσx, ← Equiv.sum_comp σ _]; refine Finset.sum_congr rfl fun k _ => ?_
      have hk_ord : (σ k < D'.code.partner.val x ↔ k < D.code.partner.val x) ∧
          (D'.code.partner.val x < σ k ↔ D.code.partner.val x < k) := by
        rw [hpart_app x, hσx, hσpx]
        by_cases hkm : k ∈ ({i₁, j₁, i₂, j₂, i₃, j₃} : Finset _)
        · have hp : ∀ {u v : Fin (2 * n)}, v.val = u.val + 1 → (k = u ∨ k = v) →
              (σ k = u ∨ σ k = v) → D.code.partner.val x ≠ u → D.code.partner.val x ≠ v →
              (σ k < D.code.partner.val x ↔ k < D.code.partner.val x) ∧
                (D.code.partner.val x < σ k ↔ D.code.partner.val x < k) :=
            fun huv hk hσk hpu hpv => by
              have hlt := lt_iff_lt_of_val_eq_add_one huv hpu hpv
              rcases hk with rfl | rfl <;> rcases hσk with h1 | h1 <;> rw [h1] <;>
                simp [hlt.1, hlt.2]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hkm hpx; push Not at hpx
          rcases hkm with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hp hj1 (Or.inl rfl) (Or.inr hσ1i) hpx.1 hpx.2.1
          · exact hp hj1 (Or.inr rfl) (Or.inl hσ1j) hpx.1 hpx.2.1
          · exact hp hj2 (Or.inl rfl) (Or.inr hσ2i) hpx.2.2.1 hpx.2.2.2.1
          · exact hp hj2 (Or.inr rfl) (Or.inl hσ2j) hpx.2.2.1 hpx.2.2.2.1
          · exact hp hj3 (Or.inl rfl) (Or.inr hσ3i) hpx.2.2.2.2.1 hpx.2.2.2.2.2
          · exact hp hj3 (Or.inr rfl) (Or.inl hσ3j) hpx.2.2.2.2.1 hpx.2.2.2.2.2
        · rw [hσfix k hkm]; exact ⟨Iff.rfl, Iff.rfl⟩
      rw [hσ_sq k]; cases before <;> simp only [Bool.false_eq_true, ↓reduceIte, hk_ord.1, hk_ord.2]
    exact letterWith_eq_of_eq (by rw [hpar, hvis_app, hσx]) (by rw [hover_app, hσx])
      (congrArg (· % 2) hcc)
  have hfinish :
      (letterWith before D' i₁ * letterWith before D' j₁ =
        letterWith before D i₁ * letterWith before D j₁) →
      (letterWith before D' i₂ * letterWith before D' j₂ =
        letterWith before D i₂ * letterWith before D j₂) →
      (letterWith before D' i₃ * letterWith before D' j₃ =
        letterWith before D i₃ * letterWith before D j₃) →
      wordWith before D' = wordWith before D := fun hp1 hp2 hp3 => by
    let g1 := fun k => if k = i₁ ∨ k = j₁ then letterWith before D k else letterWith before D' k
    let g2 := fun k => if k = i₂ ∨ k = j₂ then letterWith before D k else g1 k
    let g3 := fun k => if k = i₃ ∨ k = j₃ then letterWith before D k else g2 k
    have hg3 : g3 = letterWith before D := funext fun k => by
      simp only [g3, g2, g1]
      split_ifs with h3 h2 h1 <;> first | rfl | exact hout k (by simp [h1, h2, h3])
    have e1 := prod_finRange_eq_of_adjacent_pair_eq hj1 (letterWith before D') g1
      (fun k hki hkj => by simp [g1, hki, hkj]) (by simp [g1, hp1])
    have e2 := prod_finRange_eq_of_adjacent_pair_eq hj2 g1 g2
      (fun k hki hkj => by simp [g2, hki, hkj])
      (by simp [g2, g1, h12a.symm, h12b.symm, h12c.symm, h12d.symm, hp2])
    have e3 := prod_finRange_eq_of_adjacent_pair_eq hj3 g2 g3
      (fun k hki hkj => by simp [g3, hki, hkj])
      (by simp [g3, g2, g1, h13a.symm, h13b.symm, h13c.symm, h13d.symm,
        h23a.symm, h23b.symm, h23c.symm, h23d.symm, hp3])
    rw [wordWith_def, wordWith_def, ← hg3, e3, e2, e1]
  have hmem_c : ∀ u ∈ ({i₁, j₁, i₂, j₂, i₃, j₃} : Finset _),
      D.code.visit u ∈ ({c₁₂, c₁₃, c₂₃} : Finset (Fin n)) := fun u hu => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hv1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
    · rcases hv1 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [h2]
    · rcases hv2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
    · rcases hv2 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [h2]
    · rcases hv3 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
    · rcases hv3 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [h2]
  have hσ_mem : ∀ u ∈ ({i₁, j₁, i₂, j₂, i₃, j₃} : Finset _),
      σ u ∈ ({i₁, j₁, i₂, j₂, i₃, j₃} : Finset _) := fun u hu => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (rw [hσ1i]; simp) | (rw [hσ1j]; simp) | (rw [hσ2i]; simp) | (rw [hσ2j]; simp) |
        (rw [hσ3i]; simp) | (rw [hσ3j]; simp)
  have hlet_of_sub : (∀ c ∈ ({c₁₂, c₁₃, c₂₃} : Finset (Fin n)),
      D.parity c = 0 ∨ D.parity c = idxC) → wordWith before D' = wordWith before D := fun h0C => by
    have h1 : ∀ u ∈ ({i₁, j₁, i₂, j₂, i₃, j₃} : Finset _),
        letterWith before D u = 1 ∧ letterWith before D' u = 1 := fun u hu => by
      refine ⟨(h0C _ (hmem_c u hu)).elim (letterWith_of_parity_zero before D)
        (letterWith_of_parity_idxC before D), ?_⟩
      rw [letterWith_def]
      rcases (show D'.parity (D'.code.visit u) = 0 ∨ D'.parity (D'.code.visit u) = idxC by
        rw [hpar, hvis_app]; exact h0C _ (hmem_c _ (hσ_mem u hu))) with h0p | hcp
      · simp [h0p]
      · simp [hcp]
    exact hfinish
      (by rw [(h1 i₁ (by simp)).1, (h1 j₁ (by simp)).1, (h1 i₁ (by simp)).2, (h1 j₁ (by simp)).2])
      (by rw [(h1 i₂ (by simp)).1, (h1 j₂ (by simp)).1, (h1 i₂ (by simp)).2, (h1 j₂ (by simp)).2])
      (by rw [(h1 i₃ (by simp)).1, (h1 j₃ (by simp)).1, (h1 i₃ (by simp)).2, (h1 j₃ (by simp)).2])
  have hnz :
      (((D.parity c₁₂ = 0 ∧ D.parity c₁₃ = D.parity c₂₃ ∧ D.parity c₁₃ ≠ 0) ∨
        (D.parity c₁₃ = 0 ∧ D.parity c₁₂ = D.parity c₂₃ ∧ D.parity c₁₂ ≠ 0) ∨
        (D.parity c₂₃ = 0 ∧ D.parity c₁₂ = D.parity c₁₃ ∧ D.parity c₁₂ ≠ 0)) ∨
        (D.parity c₁₂ ≠ 0 ∧ D.parity c₁₃ ≠ 0 ∧ D.parity c₂₃ ≠ 0 ∧
          D.parity c₁₂ ≠ D.parity c₁₃ ∧ D.parity c₁₂ ≠ D.parity c₂₃ ∧
          D.parity c₁₃ ≠ D.parity c₂₃)) →
      (((D.parity c₁₂ = 0 ∧ D.parity c₁₃ = D.parity c₂₃ ∧ D.parity c₁₃ ≠ 0) ∨
        (D.parity c₁₃ = 0 ∧ D.parity c₁₂ = D.parity c₂₃ ∧ D.parity c₁₂ ≠ 0) ∨
        (D.parity c₂₃ = 0 ∧ D.parity c₁₂ = D.parity c₁₃ ∧ D.parity c₁₂ ≠ 0)) →
        D.parity c₁₂ ≠ idxC ∧ D.parity c₁₃ ≠ idxC ∧ D.parity c₂₃ ≠ idxC) →
      (letterWith before D' i₁ * letterWith before D' j₁ =
        letterWith before D i₁ * letterWith before D j₁) ∧
      (letterWith before D' i₂ * letterWith before D' j₂ =
        letterWith before D i₂ * letterWith before D j₂) ∧
      (letterWith before D' i₃ * letterWith before D' j₃ =
        letterWith before D i₃ * letterWith before D j₃) := fun hII_or_III hnoC_in_II => by
    obtain ⟨v12_1, v13_1, ho1, hv1_1, hv1_2, hσv1_1, hσv1_2⟩ := r3_pair_pick σ hσ1i hσ1j hv1
    obtain ⟨v12_2, v23_2, ho2, hv2_1, hv2_2, hσv2_1, hσv2_2⟩ := r3_pair_pick σ hσ2i hσ2j hv2
    obtain ⟨v13_3, v23_3, ho3, hv3_1, hv3_2, hσv3_1, hσv3_2⟩ := r3_pair_pick σ hσ3i hσ3j hv3
    have hov1 : D.code.over v12_1 = true ∧ D.code.over v13_1 = true := by
      rcases ho1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by simp [ho1i, ho1j], by simp [ho1i, ho1j]⟩
    have hov2 : D.code.over v12_2 = false ∧ D.code.over v23_2 = true := by
      rcases ho2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ho2ia hv2_1, ho2jb hv2_2⟩
      · exact ⟨ho2ja hv2_1, ho2ib hv2_2⟩
    have hov3 : D.code.over v13_3 = false ∧ D.code.over v23_3 = false := by
      rcases ho3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by simp [ho3i, ho3j], by simp [ho3i, ho3j]⟩
    have hp_12 : D.code.partner.val v12_1 = v12_2 ∧ D.code.partner.val v12_2 = v12_1 := by
      have h := r3_partner_lookup (by rcases ho1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        rcases ho2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [h12a, h12b, h12c, h12d])
        (hv1_1.trans hv2_1.symm)
      exact ⟨h, D.code.partner.apply_eq_of_apply_eq h⟩
    have hp_13 : D.code.partner.val v13_1 = v13_3 ∧ D.code.partner.val v13_3 = v13_1 := by
      have h := r3_partner_lookup (by rcases ho1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        rcases ho3 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [h13a, h13b, h13c, h13d])
        (hv1_2.trans hv3_1.symm)
      exact ⟨h, D.code.partner.apply_eq_of_apply_eq h⟩
    have hp_23 : D.code.partner.val v23_2 = v23_3 ∧ D.code.partner.val v23_3 = v23_2 := by
      have h := r3_partner_lookup (by rcases ho2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        rcases ho3 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [h23a, h23b, h23c, h23d])
        (hv2_2.trans hv3_2.symm)
      exact ⟨h, D.code.partner.apply_eq_of_apply_eq h⟩
    have hm12_2 : v12_2 = i₂ ∨ v12_2 = j₂ := ho2.elim (fun h => Or.inl h.1) fun h => Or.inr h.1
    have hm23_2 : v23_2 = i₂ ∨ v23_2 = j₂ := ho2.elim (fun h => Or.inr h.2) fun h => Or.inl h.2
    have hm12_1 : v12_1 = i₁ ∨ v12_1 = j₁ := ho1.elim (fun h => Or.inl h.1) fun h => Or.inr h.1
    have hm13_1 : v13_1 = i₁ ∨ v13_1 = j₁ := ho1.elim (fun h => Or.inr h.2) fun h => Or.inl h.2
    have hm13_3 : v13_3 = i₃ ∨ v13_3 = j₃ := ho3.elim (fun h => Or.inl h.1) fun h => Or.inr h.1
    have hm23_3 : v23_3 = i₃ ∨ v23_3 = j₃ := ho3.elim (fun h => Or.inr h.2) fun h => Or.inl h.2
    have hshift := fun {u' v' z : Fin (2 * n)}
        (hu'v' : (u' = i₁ ∧ v' = j₁) ∨ (u' = i₂ ∧ v' = j₂) ∨ (u' = i₃ ∧ v' = j₃))
        (hpw : D.code.partner.val z = u' ∨ D.code.partner.val z = v')
        (hz_ne : D.parity (D.code.visit z) ≠ idxC) =>
      r3_cCount_shift before σ hσ_sq
        (by rcases hu'v' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          first | exact ⟨hσ1i, hσ1j⟩ | exact ⟨hσ2i, hσ2j⟩ | exact ⟨hσ3i, hσ3j⟩)
        (Fin.lt_def.mpr (by rcases hu'v' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega))
        (fun k hku hkv => r3_σ_lt_iff σ h12a h12b h12c h12d h13a h13b h13c h13d
          h23a h23b h23c h23d hσ1i hσ1j hσ2i hσ2j hσ3i hσ3j hσfix hj1 hj2 hj3 hu'v' hpw hku hkv)
        hpar hvis_app hover_app hpart_app hpw hz_ne
    have hkeep : ∀ {u' v' z : Fin (2 * n)},
        ((u' = i₁ ∧ v' = j₁) ∨ (u' = i₂ ∧ v' = j₂) ∨ (u' = i₃ ∧ v' = j₃)) →
        (D.code.partner.val z = u' ∨ D.code.partner.val z = v') → D.parity (D.code.visit z) ≠ idxC →
        (D.parity (D.code.visit (σ (D.code.partner.val z))) ≠ idxC ∨
          D.code.over (σ (D.code.partner.val z)) ≠ D.code.over z) →
        letterWith before D' (σ z) = letterWith before D z := fun hu'v' hpw hz_ne hcond =>
      letterWith_eq_of_eq (by rw [hpar, hvis_app, hσ_sq _]) (by rw [hover_app, hσ_sq _])
        (congrArg (· % 2) ((hshift hu'v' hpw hz_ne).1 hcond))
    have hflip : ∀ {u' v' z : Fin (2 * n)},
        ((u' = i₁ ∧ v' = j₁) ∨ (u' = i₂ ∧ v' = j₂) ∨ (u' = i₃ ∧ v' = j₃)) →
        (D.code.partner.val z = u' ∨ D.code.partner.val z = v') → D.parity (D.code.visit z) ≠ idxC →
        D.parity (D.code.visit (σ (D.code.partner.val z))) = idxC →
        D.code.over (σ (D.code.partner.val z)) = D.code.over z →
        ∀ {x : Gen8}, letterGenWith before D z = some x →
        letterWith before D' (σ z) = gen x.flipPrime := fun hu'v' hpw hz_ne hC hO _ hx =>
      letterWith_flipPrime_of_ne (by rw [hpar, hvis_app, hσ_sq _]) (by rw [hover_app, hσ_sq _])
        ((hshift hu'v' hpw hz_ne).2 ⟨hC, hO⟩) hx
    rcases hII_or_III with hII | ⟨hpa, hpb, hpc, hpab, hpac, hpbc⟩
    · obtain ⟨hn12, hn13, hn23⟩ := hnoC_in_II hII
      have hk12_1 : letterWith before D' v13_1 = letterWith before D v12_1 := by
        rw [← hσv1_1]; exact hkeep (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by rw [hp_12.1]; exact hm12_2)
          (by rw [hv1_1]; exact hn12) (Or.inl (by rw [hp_12.1, hσv2_1, hv2_2]; exact hn23))
      have hk13_1 : letterWith before D' v12_1 = letterWith before D v13_1 := by
        rw [← hσv1_2]; exact hkeep (Or.inr (Or.inr ⟨rfl, rfl⟩)) (by rw [hp_13.1]; exact hm13_3)
          (by rw [hv1_2]; exact hn13) (Or.inl (by rw [hp_13.1, hσv3_1, hv3_2]; exact hn23))
      have hk12_2 : letterWith before D' v23_2 = letterWith before D v12_2 := by
        rw [← hσv2_1]; exact hkeep (Or.inl ⟨rfl, rfl⟩) (by rw [hp_12.2]; exact hm12_1)
          (by rw [hv2_1]; exact hn12) (Or.inl (by rw [hp_12.2, hσv1_1, hv1_2]; exact hn13))
      have hk23_2 : letterWith before D' v12_2 = letterWith before D v23_2 := by
        rw [← hσv2_2]; exact hkeep (Or.inr (Or.inr ⟨rfl, rfl⟩)) (by rw [hp_23.1]; exact hm23_3)
          (by rw [hv2_2]; exact hn23) (Or.inl (by rw [hp_23.1, hσv3_2, hv3_1]; exact hn13))
      have hk13_3 : letterWith before D' v23_3 = letterWith before D v13_3 := by
        rw [← hσv3_1]; exact hkeep (Or.inl ⟨rfl, rfl⟩) (by rw [hp_13.2]; exact hm13_1)
          (by rw [hv3_1]; exact hn13) (Or.inl (by rw [hp_13.2, hσv1_2, hv1_1]; exact hn12))
      have hk23_3 : letterWith before D' v13_3 = letterWith before D v23_3 := by
        rw [← hσv3_2]; exact hkeep (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by rw [hp_23.2]; exact hm23_2)
          (by rw [hv3_2]; exact hn23) (Or.inl (by rw [hp_23.2, hσv2_2, hv2_1]; exact hn12))
      have hcomm : ∀ {a b : Fin (2 * n)},
          ((a = v12_1 ∧ b = v13_1) ∨ (a = v12_2 ∧ b = v23_2) ∨ (a = v13_3 ∧ b = v23_3)) →
          Commute (letterWith before D a) (letterWith before D b) := fun {a b} hab => by
        have hp : D.parity (D.code.visit a) = 0 ∨ D.parity (D.code.visit b) = 0 ∨
            D.parity (D.code.visit a) = D.parity (D.code.visit b) := by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hII with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;>
            simp [hv1_1, hv1_2, hv2_1, hv2_2, hv3_1, hv3_2, h1, h2]
        rcases hp with h0 | h0 | heq
        · rw [letterWith_of_parity_zero before D h0]; exact Commute.one_left _
        · rw [letterWith_of_parity_zero before D h0]; exact Commute.one_right _
        · exact letterWith_commute_of_parity_eq before D heq
      have hc1 := hcomm (Or.inl ⟨rfl, rfl⟩); have hc2 := hcomm (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have hc3 := hcomm (Or.inr (Or.inr ⟨rfl, rfl⟩))
      refine ⟨?_, ?_, ?_⟩
      · rcases ho1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hk13_1, hk12_1]; exact hc1.symm.eq
        · rw [hk12_1, hk13_1]; exact hc1.eq
      · rcases ho2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hk23_2, hk12_2]; exact hc2.symm.eq
        · rw [hk12_2, hk23_2]; exact hc2.eq
      · rcases ho3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hk23_3, hk13_3]; exact hc3.symm.eq
        · rw [hk13_3, hk23_3]; exact hc3.eq
    · have hne_ab : ∀ c : Fin n, D.parity c ≠ 0 → D.parity c ≠ idxC →
          D.parity c = idxA ∨ D.parity c = idxB := fun c h0 hC => by
        rcases eq_zero_or_a_or_b_or_c (D.parity c) with h | h | h | h
        · exact absurd h h0
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hC
      have hC_clean : ∀ {u v a b : Fin (2 * n)}, (a = u ∧ b = v ∨ a = v ∧ b = u) → σ b = a →
          D.parity (D.code.visit a) = idxC → letterWith before D' (σ b) = letterWith before D b →
          letterWith before D' u * letterWith before D' v =
            letterWith before D u * letterWith before D v := by
        intro u v a b hab hσb hCa hk; rw [hσb] at hk
        have ha1 := letterWith_of_parity_idxC before D hCa
        have ha2 := letterWith_of_parity_idxC before D' (by rw [hpar, hvis_app, hσb, hCa])
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha1, ha2, hk]
      have hab_flip : ∀ {u v zf zk : Fin (2 * n)},
          ((u = i₁ ∧ v = j₁) ∨ (u = i₃ ∧ v = j₃)) → (zf = u ∧ zk = v ∨ zf = v ∧ zk = u) →
          letterWith before D' (σ zk) = letterWith before D zk →
          (∀ x : Gen8, letterGenWith before D zf = some x →
            letterWith before D' (σ zf) = gen x.flipPrime) →
          (D.parity (D.code.visit zf) = idxA ∨ D.parity (D.code.visit zf) = idxB) →
          (D.parity (D.code.visit zk) = idxA ∨ D.parity (D.code.visit zk) = idxB) →
          D.parity (D.code.visit zf) ≠ D.parity (D.code.visit zk) →
          D.code.over zf = D.code.over zk →
          letterWith before D' u * letterWith before D' v =
            letterWith before D u * letterWith before D v := by
        intro u v zf zk huv hzk hk hf hpf hpk hne hov
        have hσuv : σ u = v ∧ σ v = u := by
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ⟨hσ1i, hσ1j⟩; exact ⟨hσ3i, hσ3j⟩]
        obtain ⟨xf, hxf_gen, hxf_let, hxfA, hxfB⟩ := letterGenWith_of_idxA_or_idxB before D hpf
        obtain ⟨xk, hxk_gen, hxk_let, hxkA, hxkB⟩ := letterGenWith_of_idxA_or_idxB before D hpk
        have hcap : xf.isCapital = xk.isCapital := by
          rw [letterGenWith_isCapital hxf_gen, letterGenWith_isCapital hxk_gen, hov]
        have hdiff : (xf ∈ ([.a, .a', .A, .A'] : List Gen8) ∧
            xk ∈ ([.b, .b', .B, .B'] : List Gen8)) ∨
            (xf ∈ ([.b, .b', .B, .B'] : List Gen8) ∧
            xk ∈ ([.a, .a', .A, .A'] : List Gen8)) := by
          rcases hpf with ha | hb <;> rcases hpk with ka | kb
          · exact absurd (ha.trans ka.symm) hne
          · exact Or.inl ⟨hxfA ha, hxkB kb⟩
          · exact Or.inr ⟨hxfB hb, hxkA ka⟩
          · exact absurd (hb.trans kb.symm) hne
        have h1 := (gen_mul_eq_flip_both hcap hdiff).1
        have h2 := (gen_mul_eq_flip_both hcap.symm (hdiff.imp And.symm And.symm).symm).2
        rcases hzk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hσuv.1] at hf; rw [hσuv.2] at hk; rw [hk, hf xf hxf_gen, hxf_let, hxk_let, h2]
        · rw [hσuv.2] at hf; rw [hσuv.1] at hk; rw [hk, hf xf hxf_gen, hxf_let, hxk_let, h1]
      have hC_which : D.parity c₁₂ = idxC ∨ D.parity c₁₃ = idxC ∨ D.parity c₂₃ = idxC := by
        have hmem : idxC ∈ ({D.parity c₁₂, D.parity c₁₃, D.parity c₂₃} : Finset _) := by
          rw [parity_triple_eq_abc hpa hpb hpc hpab hpac hpbc]; simp
        simpa [Finset.mem_insert, Finset.mem_singleton, eq_comm] using hmem
      rcases hC_which with hc12_C | hc13_C | hc23_C
      · have h13_neC : D.parity c₁₃ ≠ idxC := by rw [← hc12_C]; exact hpab.symm
        have h23_neC : D.parity c₂₃ ≠ idxC := by rw [← hc12_C]; exact hpac.symm
        refine ⟨?_, ?_, ?_⟩
        · exact hC_clean ho1 hσv1_2 (by rw [hv1_1, hc12_C])
            (hkeep (Or.inr (Or.inr ⟨rfl, rfl⟩)) (by rw [hp_13.1]; exact hm13_3)
              (by rw [hv1_2]; exact h13_neC)
              (Or.inl (by rw [hp_13.1, hσv3_1, hv3_2]; exact h23_neC)))
        · exact hC_clean ho2 hσv2_2 (by rw [hv2_1, hc12_C])
            (hkeep (Or.inr (Or.inr ⟨rfl, rfl⟩)) (by rw [hp_23.1]; exact hm23_3)
              (by rw [hv2_2]; exact h23_neC)
              (Or.inl (by rw [hp_23.1, hσv3_2, hv3_1]; exact h13_neC)))
        · exact hab_flip (Or.inr ⟨rfl, rfl⟩) (ho3.symm.imp And.symm And.symm)
            (hkeep (Or.inl ⟨rfl, rfl⟩) (by rw [hp_13.2]; exact hm13_1)
              (by rw [hv3_1]; exact h13_neC)
              (Or.inr (by rw [hp_13.2, hσv1_2, hov1.1, hov3.1]; decide)))
            (fun x hx => hflip (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by rw [hp_23.2]; exact hm23_2)
              (by rw [hv3_2]; exact h23_neC) (by rw [hp_23.2, hσv2_2, hv2_1, hc12_C])
              (by rw [hp_23.2, hσv2_2, hov2.1, hov3.2]) hx)
            ((hne_ab c₂₃ hpc h23_neC).imp (by rw [hv3_2]; exact ·) (by rw [hv3_2]; exact ·))
            ((hne_ab c₁₃ hpb h13_neC).imp (by rw [hv3_1]; exact ·) (by rw [hv3_1]; exact ·))
            (by rw [hv3_2, hv3_1]; exact hpbc.symm) (hov3.2.trans hov3.1.symm)
      · have h12_neC : D.parity c₁₂ ≠ idxC := by rw [← hc13_C]; exact hpab
        have h23_neC : D.parity c₂₃ ≠ idxC := by rw [← hc13_C]; exact hpbc.symm
        refine ⟨?_, ?_, ?_⟩
        · exact hC_clean (ho1.symm.imp And.symm And.symm) hσv1_1 (by rw [hv1_2, hc13_C])
            (hkeep (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by rw [hp_12.1]; exact hm12_2)
              (by rw [hv1_1]; exact h12_neC)
              (Or.inl (by rw [hp_12.1, hσv2_1, hv2_2]; exact h23_neC)))
        · have hk12_2 := hkeep (Or.inl ⟨rfl, rfl⟩) (by rw [hp_12.2]; exact hm12_1)
            (by rw [hv2_1]; exact h12_neC)
            (Or.inr (by rw [hp_12.2, hσv1_1, hov1.2, hov2.1]; decide))
          have hk23_2 := hkeep (Or.inr (Or.inr ⟨rfl, rfl⟩)) (by rw [hp_23.1]; exact hm23_3)
            (by rw [hv2_2]; exact h23_neC)
            (Or.inr (by rw [hp_23.1, hσv3_2, hov3.1, hov2.2]; decide))
          obtain ⟨x1, hx1_gen, hx1_let, _, _⟩ := letterGenWith_of_idxA_or_idxB before D
            ((hne_ab c₁₂ hpa h12_neC).imp (by rw [hv2_1]; exact ·) (by rw [hv2_1]; exact ·))
          obtain ⟨x2, hx2_gen, hx2_let, _, _⟩ := letterGenWith_of_idxA_or_idxB before D
            ((hne_ab c₂₃ hpc h23_neC).imp (by rw [hv2_2]; exact ·) (by rw [hv2_2]; exact ·))
          have hcomm := @commute_of_isCapital_ne x1 x2 (by
            rw [letterGenWith_isCapital hx1_gen, letterGenWith_isCapital hx2_gen, hov2.1, hov2.2]
            decide)
          rw [← hx1_let, ← hx2_let] at hcomm
          rcases ho2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hσ2i] at hk12_2; rw [hσ2j] at hk23_2; rw [hk12_2, hk23_2, hcomm.eq]
          · rw [hσ2j] at hk12_2; rw [hσ2i] at hk23_2; rw [hk12_2, hk23_2, hcomm.symm.eq]
        · exact hC_clean ho3 hσv3_2 (by rw [hv3_1, hc13_C])
            (hkeep (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by rw [hp_23.2]; exact hm23_2)
              (by rw [hv3_2]; exact h23_neC)
              (Or.inl (by rw [hp_23.2, hσv2_2, hv2_1]; exact h12_neC)))
      · have h12_neC : D.parity c₁₂ ≠ idxC := by rw [← hc23_C]; exact hpac
        have h13_neC : D.parity c₁₃ ≠ idxC := by rw [← hc23_C]; exact hpbc
        refine ⟨?_, ?_, ?_⟩
        · exact hab_flip (Or.inl ⟨rfl, rfl⟩) ho1
            (hkeep (Or.inr (Or.inr ⟨rfl, rfl⟩)) (by rw [hp_13.1]; exact hm13_3)
              (by rw [hv1_2]; exact h13_neC)
              (Or.inr (by rw [hp_13.1, hσv3_1, hov3.2, hov1.2]; decide)))
            (fun x hx => hflip (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by rw [hp_12.1]; exact hm12_2)
              (by rw [hv1_1]; exact h12_neC) (by rw [hp_12.1, hσv2_1, hv2_2, hc23_C])
              (by rw [hp_12.1, hσv2_1, hov2.2, hov1.1]) hx)
            ((hne_ab c₁₂ hpa h12_neC).imp (by rw [hv1_1]; exact ·) (by rw [hv1_1]; exact ·))
            ((hne_ab c₁₃ hpb h13_neC).imp (by rw [hv1_2]; exact ·) (by rw [hv1_2]; exact ·))
            (by rw [hv1_1, hv1_2]; exact hpab) (hov1.1.trans hov1.2.symm)
        · exact hC_clean (ho2.symm.imp And.symm And.symm) hσv2_1 (by rw [hv2_2, hc23_C])
            (hkeep (Or.inl ⟨rfl, rfl⟩) (by rw [hp_12.2]; exact hm12_1)
              (by rw [hv2_1]; exact h12_neC)
              (Or.inl (by rw [hp_12.2, hσv1_1, hv1_2]; exact h13_neC)))
        · exact hC_clean (ho3.symm.imp And.symm And.symm) hσv3_1 (by rw [hv3_2, hc23_C])
            (hkeep (Or.inl ⟨rfl, rfl⟩) (by rw [hp_13.2]; exact hm13_1)
              (by rw [hv3_1]; exact h13_neC)
              (Or.inl (by rw [hp_13.2, hσv1_2, hv1_1]; exact h12_neC)))
  rcases parity_add_add_eq_zero_cases hpar_sum with ⟨h0a, h0b, h0c⟩ | hII | hIII
  · exact hlet_of_sub fun c hc => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> simp [h0a, h0b, h0c]
  · by_cases hC_mem : D.parity c₁₂ = idxC ∨ D.parity c₁₃ = idxC ∨ D.parity c₂₃ = idxC
    · refine hlet_of_sub fun c hc => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hII with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rcases hC_mem with hC | hC | hC
      all_goals first
        | exact absurd (hC.symm.trans h1) idxC_ne_zero
        | (rcases hc with rfl | rfl | rfl <;> simp [h1, hC, h2, ← h2])
    · push Not at hC_mem
      obtain ⟨hp1, hp2, hp3⟩ := hnz (Or.inl hII) (fun _ => hC_mem)
      exact hfinish hp1 hp2 hp3
  · obtain ⟨hp1, hp2, hp3⟩ := hnz (Or.inr hIII) fun hII => by
      exfalso; rcases hII with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
      · exact hIII.1 h0
      · exact hIII.2.1 h0
      · exact hIII.2.2.1 h0
    exact hfinish hp1 hp2 hp3

/-- Every elementary long-knot Reidemeister step preserves `wordWith`. -/
theorem wordWith_eq_of_longIndexedStep (before : Bool) {x y : Σ n, IndexedGaussCode n}
    (h : LongIndexedStep x y) : wordWith before y.2 = wordWith before x.2 := by
  cases h with
  | relabel h => exact wordWith_eq_of_isRelabelStep before h
  | r1 h => exact wordWith_eq_of_isR1Step before h
  | r2 h => exact wordWith_eq_of_isR2Step before h
  | r3 h => exact wordWith_eq_of_isR3Step before h

/-- Parity-respecting Reidemeister equivalence on long diagrams preserves `wordWith`. -/
theorem wordWith_eq_of_longIndexedEquiv (before : Bool) {n m : ℕ}
    {D : IndexedGaussCode n} {D' : IndexedGaussCode m}
    (h : LongIndexedEquiv ⟨n, D⟩ ⟨m, D'⟩) : wordWith before D = wordWith before D' := by
  change Relation.EqvGen LongIndexedStep ⟨n, D⟩ ⟨m, D'⟩ at h
  have haux : ∀ {a b : Σ k, IndexedGaussCode k},
      Relation.EqvGen LongIndexedStep a b → wordWith before a.2 = wordWith before b.2 := by
    intro a b hab; induction hab with
    | rel _ _ hs => exact (wordWith_eq_of_longIndexedStep before hs).symm
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact haux h

/-- Relabelling crossings preserves `w(D)`. -/
theorem wordBefore_eq_of_isRelabelStep {n : ℕ} {D D' : IndexedGaussCode n}
    (h : IsRelabelStep D D') : wordBefore D' = wordBefore D := wordWith_eq_of_isRelabelStep true h

/-- A first Reidemeister move preserves `w(D)`. -/
theorem wordBefore_eq_of_isR1Step {n : ℕ} {D : IndexedGaussCode n} {D' : IndexedGaussCode (n + 1)}
    (h : IsR1Step D D') : wordBefore D' = wordBefore D := wordWith_eq_of_isR1Step true h

/-- A second Reidemeister move preserves `w(D)`. -/
theorem wordBefore_eq_of_isR2Step {n : ℕ} {D : IndexedGaussCode n} {D' : IndexedGaussCode (n + 2)}
    (h : IsR2Step D D') : wordBefore D' = wordBefore D := wordWith_eq_of_isR2Step true h

/-- A third Reidemeister move preserves `w(D)`. -/
theorem wordBefore_eq_of_isR3Step {n : ℕ} {D D' : IndexedGaussCode n}
    (h : IsR3Step D D') : wordBefore D' = wordBefore D := wordWith_eq_of_isR3Step true h

/-- Every elementary long-knot Reidemeister step preserves `w(D)`. -/
theorem wordBefore_eq_of_longIndexedStep {x y : Σ n, IndexedGaussCode n}
    (h : LongIndexedStep x y) : wordBefore y.2 = wordBefore x.2 :=
  wordWith_eq_of_longIndexedStep true h

/-- `w(D)` is an invariant of long virtual knots under parity-respecting Reidemeister equiv. -/
theorem wordBefore_eq_of_longIndexedEquiv {n m : ℕ} {D : IndexedGaussCode n}
    {D' : IndexedGaussCode m} (h : LongIndexedEquiv ⟨n, D⟩ ⟨m, D'⟩) :
    wordBefore D = wordBefore D' := wordWith_eq_of_longIndexedEquiv true h

/-- Relabelling crossings preserves `w_after(D)`. -/
theorem wordAfter_eq_of_isRelabelStep {n : ℕ} {D D' : IndexedGaussCode n}
    (h : IsRelabelStep D D') : wordAfter D' = wordAfter D := wordWith_eq_of_isRelabelStep false h

/-- A first Reidemeister move preserves `w_after(D)`. -/
theorem wordAfter_eq_of_isR1Step {n : ℕ} {D : IndexedGaussCode n} {D' : IndexedGaussCode (n + 1)}
    (h : IsR1Step D D') : wordAfter D' = wordAfter D := wordWith_eq_of_isR1Step false h

/-- A second Reidemeister move preserves `w_after(D)`. -/
theorem wordAfter_eq_of_isR2Step {n : ℕ} {D : IndexedGaussCode n} {D' : IndexedGaussCode (n + 2)}
    (h : IsR2Step D D') : wordAfter D' = wordAfter D := wordWith_eq_of_isR2Step false h

/-- A third Reidemeister move preserves `w_after(D)`. -/
theorem wordAfter_eq_of_isR3Step {n : ℕ} {D D' : IndexedGaussCode n}
    (h : IsR3Step D D') : wordAfter D' = wordAfter D := wordWith_eq_of_isR3Step false h

/-- Every elementary long-knot Reidemeister step preserves `w_after(D)`. -/
theorem wordAfter_eq_of_longIndexedStep {x y : Σ n, IndexedGaussCode n}
    (h : LongIndexedStep x y) : wordAfter y.2 = wordAfter x.2 :=
  wordWith_eq_of_longIndexedStep false h

/-- `w_after(D)` is an invariant of long virtual knots under parity-respecting Reidemeister
equivalence. -/
theorem wordAfter_eq_of_longIndexedEquiv {n m : ℕ} {D : IndexedGaussCode n}
    {D' : IndexedGaussCode m} (h : LongIndexedEquiv ⟨n, D⟩ ⟨m, D'⟩) :
    wordAfter D = wordAfter D' := wordWith_eq_of_longIndexedEquiv false h

/-- Any `p`-odd long diagram (with `p ≠ 0`) is not equivalent to the crossing-free unknot. -/
theorem not_longIndexedEquiv_empty_of_isParityOdd {n : ℕ} {D : IndexedGaussCode n}
    {p : ZMod 2 × ZMod 2} (hp : p ≠ 0) (hodd : D.IsParityOdd p) :
    ¬ LongIndexedEquiv ⟨n, D⟩ ⟨0, IndexedGaussCode.empty⟩ := by
  intro heq
  have hev : IndexedGaussCode.empty.IsParityEven p := by
    rw [IndexedGaussCode.isParityEven_def, IndexedGaussCode.parityCount_eq_sum]; simp
  exact (D.isParityOdd_iff_not_isParityEven p).mp hodd
    ((even_parityCount_of_longIndexedEquiv heq hp).mpr hev)

end LongInvariance

end Papers.arxiv_2201_00209
