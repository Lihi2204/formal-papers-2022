module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh S Thakur, "Fermat-Wilson
   Supercongruences, arithmetic derivatives and strange factorizations", arXiv:2211.01076 (v1),
   https://arxiv.org/abs/2211.01076v1, DOI: https://doi.org/10.5802/jtnb.1285. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01076.ExampleDegrees
public import Papers.arxiv_2211_01076.Factorizations
public import Papers.arxiv_2211_01076.FullFactorizationData

/-!
# Complete Prime Factorizations for Example 7.4(1) over `ZMod 3`

This module formalizes the complete prime factorizations in Example 7.4(1) of Dinesh S. Thakur,
*Fermat-Wilson Supercongruences, arithmetic derivatives and strange factorizations*, Journal de
Théorie des Nombres de Bordeaux (2024), `arXiv:2211.01076` (v1), `main.tex:443-445`:

1. **`neg_derivative_carlitzL_five_factorization`**: complete prime factorization of the
   degree-`360` polynomial `-derivative (carlitzL (ZMod 3) 5)` into `3` linear primes (each of
   multiplicity `4`), `3` quadratic primes, `15` degree-`6` primes with vanishing second derivative,
   `2` degree-`18` primes, `3` degree-`20` primes, `3` degree-`24` primes, and `3` degree-`28`
   primes.
2. **`carlitzL_five_add_one_factorization`**: complete prime factorization of the degree-`363`
   polynomial `carlitzL (ZMod 3) 5 + 1` into `3` degree-`6` primes with derivative `1` (each of
   multiplicity `2`), `3` degree-`14` primes, and `3` degree-`95` primes.
3. **`carlitzL_five_sub_one_factorization`**: complete prime factorization of the degree-`363`
   polynomial `carlitzL (ZMod 3) 5 - 1` into `3` degree-`6` primes with derivative `-1` (each of
   multiplicity `2`), `3` degree-`14` primes, and `3` degree-`95` primes, deduced via `X ↦ -X`.
4. **`fullFactorizationExamples_nonvacuity`**: concrete joint benchmark witnessing all three
   complete prime factorizations simultaneously.

## Main declarations

* `neg_derivative_carlitzL_five_factorization`
* `carlitzL_five_add_one_factorization`
* `carlitzL_five_sub_one_factorization`
* `fullFactorizationExamples_nonvacuity`
-/

public section

namespace Papers.arxiv_2211_01076

open Polynomial

/-! ### 1. Bracket Product Helpers -/

section BracketHelpers

private lemma neg_derivative_carlitzL_five_sum :
    -derivative (carlitzL (ZMod 3) 5) =
      bracketPoly (ZMod 3) 2 * bracketPoly (ZMod 3) 3 * bracketPoly (ZMod 3) 4 *
        bracketPoly (ZMod 3) 5 +
      bracketPoly (ZMod 3) 1 * bracketPoly (ZMod 3) 3 * bracketPoly (ZMod 3) 4 *
        bracketPoly (ZMod 3) 5 +
      bracketPoly (ZMod 3) 1 * bracketPoly (ZMod 3) 2 * bracketPoly (ZMod 3) 4 *
        bracketPoly (ZMod 3) 5 +
      bracketPoly (ZMod 3) 1 * bracketPoly (ZMod 3) 2 * bracketPoly (ZMod 3) 3 *
        bracketPoly (ZMod 3) 5 +
      bracketPoly (ZMod 3) 1 * bracketPoly (ZMod 3) 2 * bracketPoly (ZMod 3) 3 *
        bracketPoly (ZMod 3) 4 := by
  have hL5 : carlitzL (ZMod 3) 5 =
      bracketPoly (ZMod 3) 5 * (bracketPoly (ZMod 3) 4 * (bracketPoly (ZMod 3) 3 *
        (bracketPoly (ZMod 3) 2 * bracketPoly (ZMod 3) 1))) := by
    simp only [carlitzL_succ, carlitzL_zero, mul_one]
  rw [hL5, derivative_mul, derivative_mul, derivative_mul, derivative_mul,
    derivative_bracketPoly (ZMod 3) (by decide : 1 ≤ 5),
    derivative_bracketPoly (ZMod 3) (by decide : 1 ≤ 4),
    derivative_bracketPoly (ZMod 3) (by decide : 1 ≤ 3),
    derivative_bracketPoly (ZMod 3) (by decide : 1 ≤ 2),
    derivative_bracketPoly (ZMod 3) (by decide : 1 ≤ 1)]
  ring

private def brkProdN (ks : List ℕ) : ℕ × ℕ := prodN (ks.map (fun k ↦ (3 ^ k + 1, brkNat k)))

private lemma brkProdN_spec {ks : List ℕ} (hpos : ∀ k ∈ ks, 1 ≤ k)
    (hsum : (ks.map (fun k ↦ 3 ^ k + 1)).sum + 1 ≤ 512) :
    DigitsLe (brkProdN ks).1 2 (brkProdN ks).2 ∧
      (brkProdN ks).1 = (ks.map (fun k ↦ 3 ^ k + 1)).sum + 1 ∧
      polyOfNat (brkProdN ks).2 = (ks.map (bracketPoly (ZMod 3))).prod := by
  have hmem : ∀ x ∈ ks.map (fun k ↦ (3 ^ k + 1, brkNat k)), DigitsLe x.1 2 x.2 := by
    intro x hx; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx; exact (brkNat_spec (hpos k hk)).1
  have hsum' : ((ks.map (fun k ↦ (3 ^ k + 1, brkNat k))).map Prod.fst).sum + 1 ≤ 512 := by
    simpa [List.map_map, Function.comp_def] using hsum
  have hs := prodN_spec (ks.map (fun k ↦ (3 ^ k + 1, brkNat k))) hmem hsum'
  refine ⟨hs.1, by simpa [brkProdN, List.map_map, Function.comp_def] using hs.2.1, ?_⟩
  rw [brkProdN, hs.2.2, List.map_map]
  congr 1; apply List.map_congr_left
  intro k hk; exact (brkNat_spec (hpos k hk)).2

end BracketHelpers

/-! ### 2. Complete Factorization of `-derivative (carlitzL (ZMod 3) 5)` -/

section NegDerivL5

private def p1Nats : List ℕ := [packB [0, 1], packB [1, 1], packB [2, 1]]
private def p2Nats : List ℕ := orbit3 1 (packB [1, 0, 1])
private def p6NatsD : List ℕ :=
  orbit3 2 (packB f6aList) ++
  orbit3 2 (packB f6bList) ++ orbit3 2 (negOddTree 3 (packB f6bList)) ++
  orbit3 2 (packB f6cList) ++ orbit3 2 (negOddTree 3 (packB f6cList))
private def p18Nats : List ℕ := [certPolyNat certDeg18, negOddTree 5 (certPolyNat certDeg18)]
private def p20Nats : List ℕ := orbit3 3 (certPolyNat certDeg20)
private def p24Nats : List ℕ := orbit3 3 (certPolyNat certDeg24)
private def p28Nats : List ℕ := orbit3 4 (certPolyNat certDeg28)

private def negDerivL5Nat : ℕ × ℕ :=
  addN (addN (addN (addN (brkProdN [2, 3, 4, 5]) (brkProdN [1, 3, 4, 5]))
    (brkProdN [1, 2, 4, 5])) (brkProdN [1, 2, 3, 5])) (brkProdN [1, 2, 3, 4])

private lemma prod_map_pow_eq (l : List (ZMod 3)[X]) (n : ℕ) :
    (l.map (· ^ n)).prod = l.prod ^ n := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, mul_pow]

private def negDerivRhsNat : ℕ × ℕ :=
  let g1_0 := prodN (p1Nats.map (2, ·))
  let g1_2 := mulN g1_0 g1_0
  let g1 := mulN g1_2 g1_2
  let g2 := prodN (p2Nats.map (3, ·))
  let g6 := mulN (prodN ((p6NatsD.take 8).map (7, ·))) (prodN ((p6NatsD.drop 8).map (7, ·)))
  let g18 := prodN (p18Nats.map (19, ·))
  let g20 := prodN (p20Nats.map (21, ·))
  let g24 := prodN (p24Nats.map (25, ·))
  let g28 := prodN (p28Nats.map (29, ·))
  mulN (mulN (mulN g1 g2) (mulN g6 g18)) (mulN (mulN g20 g24) g28)

/-- **Example 7.4(1)**: complete prime factorization of `-derivative (carlitzL (ZMod 3) 5)`
(degree `360`) into `3` linear primes of multiplicity `4`, `3` quadratic primes, `15` degree-`6`
primes with vanishing second derivative, `2` degree-`18` primes, `3` degree-`20` primes, `3`
degree-`24` primes, and `3` degree-`28` primes. -/
theorem neg_derivative_carlitzL_five_factorization :
    ∃ (p1 p2 p6 p18 p20 p24 p28 : List (ZMod 3)[X]),
      p1.length = 3 ∧ p2.length = 3 ∧ p6.length = 15 ∧ p18.length = 2 ∧
      p20.length = 3 ∧ p24.length = 3 ∧ p28.length = 3 ∧
      p1.Nodup ∧ p2.Nodup ∧ p6.Nodup ∧ p18.Nodup ∧ p20.Nodup ∧ p24.Nodup ∧ p28.Nodup ∧
      (∀ f ∈ p1, f.Monic ∧ Irreducible f ∧ f.natDegree = 1) ∧
      (∀ f ∈ p2, f.Monic ∧ Irreducible f ∧ f.natDegree = 2) ∧
      (∀ f ∈ p6, f.Monic ∧ Irreducible f ∧ f.natDegree = 6 ∧ derivative (derivative f) = 0) ∧
      (∀ f ∈ p18, f.Monic ∧ Irreducible f ∧ f.natDegree = 18) ∧
      (∀ f ∈ p20, f.Monic ∧ Irreducible f ∧ f.natDegree = 20) ∧
      (∀ f ∈ p24, f.Monic ∧ Irreducible f ∧ f.natDegree = 24) ∧
      (∀ f ∈ p28, f.Monic ∧ Irreducible f ∧ f.natDegree = 28) ∧
      -derivative (carlitzL (ZMod 3) 5) =
        (p1.map (· ^ 4)).prod * p2.prod * p6.prod * p18.prod * p20.prod * p24.prod * p28.prod := by
  have hp1 : ∀ x ∈ p1Nats, DigitsLe 2 2 x ∧ (polyOfNat x).Monic ∧
      Irreducible (polyOfNat x) ∧ (polyOfNat x).natDegree = 1 := by
    intro x hx
    have hlin : ∀ c : ℕ, c < 3 → DigitsLe 2 2 (packB [c, 1]) ∧
        (polyOfNat (packB [c, 1])).Monic ∧ Irreducible (polyOfNat (packB [c, 1])) ∧
        (polyOfNat (packB [c, 1])).natDegree = 1 := fun c hc ↦ by
      obtain ⟨hd, hp⟩ := packB_spec [c, 1] fun y hy ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> omega
      have hpoly : polyOfNat (packB [c, 1]) = X - C (-(c : ZMod 3)) := by
        rw [hp]; simp; ring
      refine ⟨hd, hpoly ▸ monic_X_sub_C _, hpoly ▸ irreducible_X_sub_C _,
        hpoly ▸ natDegree_X_sub_C _⟩
    simp only [p1Nats, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact hlin _ (by decide)
  have hp2_0 : DigitsLe 3 2 (packB [1, 0, 1]) ∧ (polyOfNat (packB [1, 0, 1])).Monic ∧
      Irreducible (polyOfNat (packB [1, 0, 1])) ∧ (polyOfNat (packB [1, 0, 1])).natDegree = 2 := by
    obtain ⟨hd, hp⟩ := packB_spec [1, 0, 1] fun y hy ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> decide
    have hpoly : polyOfNat (packB [1, 0, 1]) = X ^ 2 + C 1 := by
      rw [hp]; simp; ring
    have hmon : (X ^ 2 + C (1 : ZMod 3)).Monic := monic_X_pow_add_C 1 (by decide)
    have hdeg : (X ^ 2 + C (1 : ZMod 3)).natDegree = 2 := natDegree_X_pow_add_C
    have hirr : Irreducible (X ^ 2 + C (1 : ZMod 3)) :=
      irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun r hr ↦ by
        simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at hr
        fin_cases r <;> exact absurd hr (by decide)
    exact ⟨hd, hpoly ▸ hmon, hpoly ▸ hirr, hpoly ▸ hdeg⟩
  have hp2 := orbit3_spec (k := 1) (d := 2) (by decide) (by decide) (by decide)
    hp2_0.1 hp2_0.2.1 hp2_0.2.2.1 hp2_0.2.2.2
  have h6a := f6a_spec; have h6b := f6b_spec; have h6c := f6c_spec
  have h6c_d2 : derivative (derivative (polyOfNat (packB f6cList))) = 0 := by
    rw [h6c.2.2.2.2, derivative_one]
  have h6b_neg := negOdd_even_spec (t := 3) (d := 6) (by decide) (by decide) (by decide)
    (by decide) ⟨3, rfl⟩ h6b.1 h6b.2.1 h6b.2.2.1 h6b.2.2.2.1
  have h6b_neg_d2 : derivative (derivative (polyOfNat (negOddTree 3 (packB f6bList)))) = 0 := by
    rw [h6b_neg.2.1, derivative_comp_neg_X, derivative_neg, derivative_comp_neg_X, neg_neg,
      h6b.2.2.2.2, zero_comp]
  have h6c_neg := negOdd_even_spec (t := 3) (d := 6) (by decide) (by decide) (by decide)
    (by decide) ⟨3, rfl⟩ h6c.1 h6c.2.1 h6c.2.2.1 h6c.2.2.2.1
  have h6c_neg_d2 : derivative (derivative (polyOfNat (negOddTree 3 (packB f6cList)))) = 0 := by
    rw [h6c_neg.2.1, derivative_comp_neg_X, derivative_neg, derivative_comp_neg_X, neg_neg,
      h6c_d2, zero_comp]
  have hp6 : ∀ x ∈ p6NatsD, DigitsLe 7 2 x ∧ (polyOfNat x).Monic ∧
      Irreducible (polyOfNat x) ∧ (polyOfNat x).natDegree = 6 ∧
      derivative (derivative (polyOfNat x)) = 0 := by
    intro x hx
    simp only [p6NatsD, List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · have h := orbit3_spec (k := 2) (d := 6) (by decide) (by decide) (by decide)
        h6a.1 h6a.2.1 h6a.2.2.1 h6a.2.2.2.1 x hx
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, orbit3_deriv2_zero (k := 2) (d := 6)
        (by decide) (by decide) (by decide) h6a.1 h6a.2.1 h6a.2.2.1 h6a.2.2.2.1 h6a.2.2.2.2 x hx⟩
    · have h := orbit3_spec (k := 2) (d := 6) (by decide) (by decide) (by decide)
        h6b.1 h6b.2.1 h6b.2.2.1 h6b.2.2.2.1 x hx
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, orbit3_deriv2_zero (k := 2) (d := 6)
        (by decide) (by decide) (by decide) h6b.1 h6b.2.1 h6b.2.2.1 h6b.2.2.2.1 h6b.2.2.2.2 x hx⟩
    · have h := orbit3_spec (k := 2) (d := 6) (by decide) (by decide) (by decide)
        h6b_neg.1 h6b_neg.2.2.1 h6b_neg.2.2.2.1 h6b_neg.2.2.2.2 x hx
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, orbit3_deriv2_zero (k := 2) (d := 6)
        (by decide) (by decide) (by decide) h6b_neg.1 h6b_neg.2.2.1 h6b_neg.2.2.2.1
        h6b_neg.2.2.2.2 h6b_neg_d2 x hx⟩
    · have h := orbit3_spec (k := 2) (d := 6) (by decide) (by decide) (by decide)
        h6c.1 h6c.2.1 h6c.2.2.1 h6c.2.2.2.1 x hx
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, orbit3_deriv2_zero (k := 2) (d := 6)
        (by decide) (by decide) (by decide) h6c.1 h6c.2.1 h6c.2.2.1 h6c.2.2.2.1 h6c_d2 x hx⟩
    · have h := orbit3_spec (k := 2) (d := 6) (by decide) (by decide) (by decide)
        h6c_neg.1 h6c_neg.2.2.1 h6c_neg.2.2.2.1 h6c_neg.2.2.2.2 x hx
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, orbit3_deriv2_zero (k := 2) (d := 6)
        (by decide) (by decide) (by decide) h6c_neg.1 h6c_neg.2.2.1 h6c_neg.2.2.2.1
        h6c_neg.2.2.2.2 h6c_neg_d2 x hx⟩
  have h18_0 := certDeg18_spec
  have h18_1 := negOdd_even_spec (t := 5) (d := 18) (by decide) (by decide) (by decide)
    (by decide) ⟨9, rfl⟩ h18_0.1 h18_0.2.1 h18_0.2.2.1 h18_0.2.2.2
  have hp18 : ∀ x ∈ p18Nats, DigitsLe 19 2 x ∧ (polyOfNat x).Monic ∧
      Irreducible (polyOfNat x) ∧ (polyOfNat x).natDegree = 18 := by
    intro x hx; simp only [p18Nats, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h18_0
    · exact ⟨h18_1.1, h18_1.2.2.1, h18_1.2.2.2.1, h18_1.2.2.2.2⟩
  have h20_0 := certDeg20_spec
  have hp20 := orbit3_spec (k := 3) (d := 20) (by decide) (by decide) (by decide)
    h20_0.1 h20_0.2.1 h20_0.2.2.1 h20_0.2.2.2
  have h24_0 := certDeg24_spec
  have hp24 := orbit3_spec (k := 3) (d := 24) (by decide) (by decide) (by decide)
    h24_0.1 h24_0.2.1 h24_0.2.2.1 h24_0.2.2.2
  have h28_0 := certDeg28_spec
  have hp28 := orbit3_spec (k := 4) (d := 28) (by decide) (by decide) (by decide)
    h28_0.1 h28_0.2.1 h28_0.2.2.1 h28_0.2.2.2
  refine ⟨p1Nats.map polyOfNat, p2Nats.map polyOfNat, p6NatsD.map polyOfNat, p18Nats.map polyOfNat,
    p20Nats.map polyOfNat, p24Nats.map polyOfNat, p28Nats.map polyOfNat,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    nodup_map_polyOfNat (fun x hx ↦ (hp1 x hx).1) (by decide),
    nodup_map_polyOfNat (fun x hx ↦ (hp2 x hx).1) (by decide),
    nodup_map_polyOfNat (fun x hx ↦ (hp6 x hx).1) (by decide),
    nodup_map_polyOfNat (fun x hx ↦ (hp18 x hx).1) (by decide),
    nodup_map_polyOfNat (fun x hx ↦ (hp20 x hx).1) (by decide),
    nodup_map_polyOfNat (fun x hx ↦ (hp24 x hx).1) (by decide),
    nodup_map_polyOfNat (fun x hx ↦ (hp28 x hx).1) (by decide),
    fun f hf ↦ by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf; exact (hp1 x hx).2,
    fun f hf ↦ by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf; exact (hp2 x hx).2,
    fun f hf ↦ by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf; exact (hp6 x hx).2,
    fun f hf ↦ by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf; exact (hp18 x hx).2,
    fun f hf ↦ by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf; exact (hp20 x hx).2,
    fun f hf ↦ by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf; exact (hp24 x hx).2,
    fun f hf ↦ by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf; exact (hp28 x hx).2, ?_⟩
  have ht1 := brkProdN_spec (ks := [2, 3, 4, 5]) (by decide) (by decide)
  have ht2 := brkProdN_spec (ks := [1, 3, 4, 5]) (by decide) (by decide)
  have ht3 := brkProdN_spec (ks := [1, 2, 4, 5]) (by decide) (by decide)
  have ht4 := brkProdN_spec (ks := [1, 2, 3, 5]) (by decide) (by decide)
  have ht5 := brkProdN_spec (ks := [1, 2, 3, 4]) (by decide) (by decide)
  have ha12 := addN_spec ht1.1 ht2.1 (by rw [ht1.2.1, ht2.2.1]; decide)
  have ha123 := addN_spec ha12.1 ht3.1
    (by simp only [addN_fst, ht1.2.1, ht2.2.1, ht3.2.1]; decide)
  have ha1234 := addN_spec ha123.1 ht4.1
    (by simp only [addN_fst, ht1.2.1, ht2.2.1, ht3.2.1, ht4.2.1]; decide)
  have ha_all := addN_spec ha1234.1 ht5.1
    (by simp only [addN_fst, ht1.2.1, ht2.2.1, ht3.2.1, ht4.2.1, ht5.2.1]; decide)
  have hlhs : polyOfNat negDerivL5Nat.2 = -derivative (carlitzL (ZMod 3) 5) := by
    rw [negDerivL5Nat, ha_all.2, ha1234.2, ha123.2, ha12.2, ht1.2.2, ht2.2.2, ht3.2.2, ht4.2.2,
      ht5.2.2, neg_derivative_carlitzL_five_sum]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    ring
  have hg1_0 := prodN_spec (p1Nats.map (2, ·))
    (fun x hx ↦ by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact (hp1 y hy).1) (by decide)
  have hg1_2 := mulN_spec hg1_0.1 hg1_0.1 (by rw [hg1_0.2.1]; decide)
  have hg1 := mulN_spec hg1_2.1 hg1_2.1 (by simp only [mulN_fst, hg1_0.2.1]; decide)
  have hg2 := prodN_spec (p2Nats.map (3, ·))
    (fun x hx ↦ by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact (hp2 y hy).1) (by decide)
  have hg6a := prodN_spec ((p6NatsD.take 8).map (7, ·))
    (fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact (hp6 y (List.mem_of_mem_take hy)).1)
    (by decide)
  have hg6b := prodN_spec ((p6NatsD.drop 8).map (7, ·))
    (fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact (hp6 y (List.mem_of_mem_drop hy)).1)
    (by decide)
  have hg6 := mulN_spec hg6a.1 hg6b.1 (by rw [hg6a.2.1, hg6b.2.1]; decide)
  have hg18 := prodN_spec (p18Nats.map (19, ·))
    (fun x hx ↦ by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact (hp18 y hy).1) (by decide)
  have hg20 := prodN_spec (p20Nats.map (21, ·))
    (fun x hx ↦ by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact (hp20 y hy).1) (by decide)
  have hg24 := prodN_spec (p24Nats.map (25, ·))
    (fun x hx ↦ by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact (hp24 y hy).1) (by decide)
  have hg28 := prodN_spec (p28Nats.map (29, ·))
    (fun x hx ↦ by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact (hp28 y hy).1) (by decide)
  have hm12 := mulN_spec hg1.1 hg2.1 (by simp only [mulN_fst, hg1_0.2.1, hg2.2.1]; decide)
  have hm618 := mulN_spec hg6.1 hg18.1
    (by simp only [mulN_fst, hg6a.2.1, hg6b.2.1, hg18.2.1]; decide)
  have hmL := mulN_spec hm12.1 hm618.1
    (by simp only [mulN_fst, hg1_0.2.1, hg2.2.1, hg6a.2.1, hg6b.2.1, hg18.2.1]; decide)
  have hm2024 := mulN_spec hg20.1 hg24.1 (by rw [hg20.2.1, hg24.2.1]; decide)
  have hmR := mulN_spec hm2024.1 hg28.1
    (by simp only [mulN_fst, hg20.2.1, hg24.2.1, hg28.2.1]; decide)
  have hmAll := mulN_spec hmL.1 hmR.1
    (by simp only [mulN_fst, hg1_0.2.1, hg2.2.1, hg6a.2.1, hg6b.2.1, hg18.2.1, hg20.2.1,
      hg24.2.1, hg28.2.1]; decide)
  have hrhs : polyOfNat negDerivRhsNat.2 =
      ((p1Nats.map polyOfNat).map (· ^ 4)).prod * (p2Nats.map polyOfNat).prod *
      (p6NatsD.map polyOfNat).prod * (p18Nats.map polyOfNat).prod *
      (p20Nats.map polyOfNat).prod * (p24Nats.map polyOfNat).prod *
      (p28Nats.map polyOfNat).prod := by
    have h6split : (p6NatsD.map polyOfNat).prod =
        ((p6NatsD.take 8).map polyOfNat).prod * ((p6NatsD.drop 8).map polyOfNat).prod := by
      rw [← List.prod_append, ← List.map_append, List.take_append_drop]
    rw [negDerivRhsNat, hmAll.2, hmL.2, hmR.2, hm12.2, hm618.2, hm2024.2, hg1.2, hg1_2.2,
      hg1_0.2.2, hg2.2.2, hg6.2, hg6a.2.2, hg6b.2.2, hg18.2.2, hg20.2.2, hg24.2.2, hg28.2.2,
      prod_map_pow_eq, h6split]
    simp only [List.map_map, Function.comp_def]
    ring
  have heq_nat : negDerivL5Nat.2 = negDerivRhsNat.2 := by decide
  rw [← hlhs, heq_nat, hrhs]

end NegDerivL5

/-! ### 3. Complete Factorizations of `carlitzL (ZMod 3) 5 ± 1` -/

section CarlitzL5PmOne

private def p6NatsPlus : List ℕ := orbit3 2 (packB f6cList)
private def p14NatsPlus : List ℕ := orbit3 3 (certPolyNat certDeg14)
private def p95NatsPlus : List ℕ := orbit3 5 (certPolyNat certDeg95)

private def carlitzL5AddOneNat : ℕ × ℕ := addN (brkProdN [1, 2, 3, 4, 5]) (1, 1)

private def addOneFactorsNat : List (ℕ × ℕ) :=
  (p6NatsPlus.map (7, ·)) ++ (p6NatsPlus.map (7, ·)) ++
  (p14NatsPlus.map (15, ·)) ++ (p95NatsPlus.map (96, ·))

/-- **Example 7.4(1)**: complete prime factorization of `carlitzL (ZMod 3) 5 + 1` (degree `363`)
into `3` degree-`6` primes with derivative `1` (each of multiplicity `2`), `3` degree-`14` primes,
and `3` degree-`95` primes. -/
theorem carlitzL_five_add_one_factorization :
    ∃ (p6 p14 p95 : List (ZMod 3)[X]),
      p6.length = 3 ∧ p14.length = 3 ∧ p95.length = 3 ∧
      p6.Nodup ∧ p14.Nodup ∧ p95.Nodup ∧
      (∀ f ∈ p6, f.Monic ∧ Irreducible f ∧ f.natDegree = 6 ∧ derivative f = 1) ∧
      (∀ f ∈ p14, f.Monic ∧ Irreducible f ∧ f.natDegree = 14) ∧
      (∀ f ∈ p95, f.Monic ∧ Irreducible f ∧ f.natDegree = 95) ∧
      carlitzL (ZMod 3) 5 + 1 = (p6.map (· ^ 2)).prod * p14.prod * p95.prod := by
  have h6c := f6c_spec
  have h6_1 := shift1_spec (k := 2) (d := 6) (by decide) (by decide) (by decide)
    h6c.1 h6c.2.1 h6c.2.2.1 h6c.2.2.2.1
  have h6_2 := shift1_spec (k := 2) (d := 6) (by decide) (by decide) (by decide)
    h6_1.1 h6_1.2.2.1 h6_1.2.2.2.1 h6_1.2.2.2.2
  have hp6 : ∀ x ∈ p6NatsPlus, DigitsLe 7 2 x ∧ (polyOfNat x).Monic ∧
      Irreducible (polyOfNat x) ∧ (polyOfNat x).natDegree = 6 ∧ derivative (polyOfNat x) = 1 := by
    intro x hx
    simp only [p6NatsPlus, orbit3_def, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact h6c
    · refine ⟨h6_1.1, h6_1.2.2.1, h6_1.2.2.2.1, h6_1.2.2.2.2, ?_⟩
      rw [h6_1.2.1, derivative_comp_X_add_one, h6c.2.2.2.2, one_comp]
    · refine ⟨h6_2.1, h6_2.2.2.1, h6_2.2.2.2.1, h6_2.2.2.2.2, ?_⟩
      rw [h6_2.2.1, derivative_comp_X_add_one, h6_1.2.1, derivative_comp_X_add_one,
        h6c.2.2.2.2, one_comp, one_comp]
  have h14 := certDeg14_spec
  have hp14 := orbit3_spec (k := 3) (d := 14) (by decide) (by decide) (by decide)
    h14.1 h14.2.1 h14.2.2.1 h14.2.2.2
  have h95 := certDeg95_spec
  have hp95 := orbit3_spec (k := 5) (d := 95) (by decide) (by decide) (by decide)
    h95.1 h95.2.1 h95.2.2.1 h95.2.2.2
  refine ⟨p6NatsPlus.map polyOfNat, p14NatsPlus.map polyOfNat, p95NatsPlus.map polyOfNat,
    by decide, by decide, by decide,
    nodup_map_polyOfNat (fun x hx ↦ (hp6 x hx).1) (by decide),
    nodup_map_polyOfNat (fun x hx ↦ (hp14 x hx).1) (by decide),
    nodup_map_polyOfNat (fun x hx ↦ (hp95 x hx).1) (by decide),
    fun f hf ↦ by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf; exact (hp6 x hx).2,
    fun f hf ↦ by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf; exact (hp14 x hx).2,
    fun f hf ↦ by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf; exact (hp95 x hx).2, ?_⟩
  have hL5_prod := brkProdN_spec (ks := [1, 2, 3, 4, 5]) (by decide) (by decide)
  have h1_d : DigitsLe 1 2 1 := (digitsLe_succ 0 2 1).mpr ⟨by decide, (digitsLe_zero _ _).mpr rfl⟩
  have hlhs_spec := addN_spec (b := (1, 1)) hL5_prod.1 h1_d (by rw [hL5_prod.2.1]; decide)
  have hlhs : polyOfNat carlitzL5AddOneNat.2 = carlitzL (ZMod 3) 5 + 1 := by
    rw [carlitzL5AddOneNat, hlhs_spec.2, hL5_prod.2.2, polyOfNat_one]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      carlitzL_succ, carlitzL_zero]
    ring
  have hfac_d : ∀ x ∈ addOneFactorsNat, DigitsLe x.1 2 x.2 := by
    intro x hx
    simp only [addOneFactorsNat, List.mem_append, List.mem_map] at hx
    rcases hx with ((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
    · exact (hp6 y hy).1
    · exact (hp6 y hy).1
    · exact (hp14 y hy).1
    · exact (hp95 y hy).1
  have hrhs_spec := prodN_spec addOneFactorsNat hfac_d (by decide)
  have heq_nat : carlitzL5AddOneNat.2 = (prodN addOneFactorsNat).2 := by decide
  have heq_poly := congrArg polyOfNat heq_nat
  rw [hlhs, hrhs_spec.2.2] at heq_poly
  rw [heq_poly, prod_map_pow_eq, sq]
  simp only [addOneFactorsNat, List.map_append, List.prod_append, List.map_map, Function.comp_def]

/-- **Example 7.4(1)**: complete prime factorization of `carlitzL (ZMod 3) 5 - 1` (degree `363`)
into `3` degree-`6` primes with derivative `-1` (each of multiplicity `2`), `3` degree-`14` primes,
and `3` degree-`95` primes, deduced from `carlitzL_five_add_one_factorization` via `X ↦ -X`. -/
theorem carlitzL_five_sub_one_factorization :
    ∃ (p6 p14 p95 : List (ZMod 3)[X]),
      p6.length = 3 ∧ p14.length = 3 ∧ p95.length = 3 ∧
      p6.Nodup ∧ p14.Nodup ∧ p95.Nodup ∧
      (∀ f ∈ p6, f.Monic ∧ Irreducible f ∧ f.natDegree = 6 ∧ derivative f = -1) ∧
      (∀ f ∈ p14, f.Monic ∧ Irreducible f ∧ f.natDegree = 14) ∧
      (∀ f ∈ p95, f.Monic ∧ Irreducible f ∧ f.natDegree = 95) ∧
      carlitzL (ZMod 3) 5 - 1 = (p6.map (· ^ 2)).prod * p14.prod * p95.prod := by
  obtain ⟨p6, p14, p95, hl6, hl14, hl95, hn6, hn14, hn95, hp6, hp14, hp95, heq⟩ :=
    carlitzL_five_add_one_factorization
  have hflip_inj : Function.Injective flipMonic := Function.LeftInverse.injective flipMonic_invol
  refine ⟨p6.map flipMonic, p14.map flipMonic, p95.map flipMonic,
    by simp [hl6], by simp [hl14], by simp [hl95],
    hn6.map hflip_inj, hn14.map hflip_inj, hn95.map hflip_inj, ?_, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    obtain ⟨hm, hi, hd, hder⟩ := hp6 g hg
    obtain ⟨hm', hi', hd'⟩ := flipMonic_props hm hi hd
    refine ⟨hm', hi', hd', ?_⟩
    rw [flipMonic_def, hd, show ((-1 : ZMod 3) ^ 6) = 1 from by decide, map_one, one_mul,
      derivative_comp_neg_X, hder, one_comp]
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    obtain ⟨hm, hi, hd⟩ := hp14 g hg
    exact flipMonic_props hm hi hd
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    obtain ⟨hm, hi, hd⟩ := hp95 g hg
    exact flipMonic_props hm hi hd
  · have hbrk_neg : ∀ k : ℕ, (bracketPoly (ZMod 3) k).comp (-X) = -bracketPoly (ZMod 3) k := by
      intro k
      have hodd : Odd (3 ^ k) := Odd.pow (by decide)
      rw [bracketPoly_def, Nat.card_zmod, sub_comp, X_pow_comp, X_comp, hodd.neg_pow]
      ring
    have hL5_neg : (carlitzL (ZMod 3) 5).comp (-X) = -carlitzL (ZMod 3) 5 := by
      simp only [carlitzL_succ, carlitzL_zero, mul_one, mul_comp, hbrk_neg]
      ring
    have hcomp_eq := congrArg (fun p ↦ p.comp (-X)) heq
    rw [add_comp, hL5_neg, one_comp, mul_comp, mul_comp] at hcomp_eq
    have hprod_comp : ∀ l : List (ZMod 3)[X],
        l.prod.comp (-X) = (l.map (fun p ↦ p.comp (-X))).prod := by
      intro l; induction l with
      | nil => simp
      | cons a t ih => simp [mul_comp, ih]
    have hp6_flip : ((p6.map flipMonic).map (· ^ 2)).prod = (p6.map (· ^ 2)).prod.comp (-X) := by
      rw [hprod_comp, List.map_map, List.map_map]
      congr 1; apply List.map_congr_left
      intro g hg
      have hd := (hp6 g hg).2.2.1
      simp only [Function.comp_def, flipMonic_def, hd, show ((-1 : ZMod 3) ^ 6) = 1 from by decide,
        map_one, one_mul, pow_comp]
    have hp14_flip : (p14.map flipMonic).prod = p14.prod.comp (-X) := by
      rw [hprod_comp]; congr 1; apply List.map_congr_left
      intro g hg
      have hd := (hp14 g hg).2.2
      simp only [flipMonic_def, hd, show ((-1 : ZMod 3) ^ 14) = 1 from by decide, map_one, one_mul]
    have hp95_flip : (p95.map flipMonic).prod = -(p95.prod.comp (-X)) := by
      rcases p95 with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hl95
      have ha := (hp95 a (by simp)).2.2
      have hb := (hp95 b (by simp)).2.2
      have hc := (hp95 c (by simp)).2.2
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        flipMonic_def, ha, hb, hc, show ((-1 : ZMod 3) ^ 95) = -1 from by decide,
        map_neg, map_one, neg_mul, one_mul, mul_comp]
      ring
    rw [hp6_flip, hp14_flip, hp95_flip]
    linear_combination -hcomp_eq

end CarlitzL5PmOne

/-! ### 4. Concrete Joint Non-Vacuity Benchmark -/

section Benchmark

/-- Joint non-vacuity benchmark witnessing all three complete prime factorizations of
Example 7.4(1) (`-derivative (carlitzL (ZMod 3) 5)` of degree `360`, and
`carlitzL (ZMod 3) 5 ± 1` of degree `363`). -/
theorem fullFactorizationExamples_nonvacuity :
    ((-derivative (carlitzL (ZMod 3) 5)).natDegree = 360 ∧
      ∃ (p1 p2 p6 p18 p20 p24 p28 : List (ZMod 3)[X]),
        p1.length = 3 ∧ p2.length = 3 ∧ p6.length = 15 ∧ p18.length = 2 ∧
        p20.length = 3 ∧ p24.length = 3 ∧ p28.length = 3 ∧
        (∀ f ∈ p6, f.Monic ∧ Irreducible f ∧ f.natDegree = 6 ∧ derivative (derivative f) = 0) ∧
        -derivative (carlitzL (ZMod 3) 5) =
          (p1.map (· ^ 4)).prod * p2.prod * p6.prod * p18.prod * p20.prod * p24.prod * p28.prod) ∧
    ((carlitzL (ZMod 3) 5 + 1).natDegree = 363 ∧
      ∃ (p6 p14 p95 : List (ZMod 3)[X]),
        p6.length = 3 ∧ p14.length = 3 ∧ p95.length = 3 ∧
        (∀ f ∈ p6, f.Monic ∧ Irreducible f ∧ f.natDegree = 6 ∧ derivative f = 1) ∧
        carlitzL (ZMod 3) 5 + 1 = (p6.map (· ^ 2)).prod * p14.prod * p95.prod) ∧
    ((carlitzL (ZMod 3) 5 - 1).natDegree = 363 ∧
      ∃ (p6 p14 p95 : List (ZMod 3)[X]),
        p6.length = 3 ∧ p14.length = 3 ∧ p95.length = 3 ∧
        (∀ f ∈ p6, f.Monic ∧ Irreducible f ∧ f.natDegree = 6 ∧ derivative f = -1) ∧
        carlitzL (ZMod 3) 5 - 1 = (p6.map (· ^ 2)).prod * p14.prod * p95.prod) := by
  obtain ⟨p1, p2, p6, p18, p20, p24, p28, hl1, hl2, hl6, hl18, hl20, hl24, hl28,
    _, _, _, _, _, _, _, _, _, hp6, _, _, _, _, heqD⟩ :=
    neg_derivative_carlitzL_five_factorization
  obtain ⟨q6, q14, q95, hql6, hql14, hql95, _, _, _, hqp6, _, _, heqP⟩ :=
    carlitzL_five_add_one_factorization
  obtain ⟨r6, r14, r95, hrl6, hrl14, hrl95, _, _, _, hrp6, _, _, heqM⟩ :=
    carlitzL_five_sub_one_factorization
  exact ⟨⟨natDegree_neg_derivative_carlitzL_five_zmod_three,
      p1, p2, p6, p18, p20, p24, p28, hl1, hl2, hl6, hl18, hl20, hl24, hl28, hp6, heqD⟩,
    ⟨by simpa only [C_1] using natDegree_carlitzL_five_add_C_zmod_three 1,
      q6, q14, q95, hql6, hql14, hql95, hqp6, heqP⟩,
    ⟨by simpa only [C_1] using natDegree_carlitzL_five_sub_C_zmod_three 1,
      r6, r14, r95, hrl6, hrl14, hrl95, hrp6, heqM⟩⟩

end Benchmark

end Papers.arxiv_2211_01076

end
