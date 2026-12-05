module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinbu Cheng and Zixiang Xu, "Local Rainbow Colorings for Various Graphs", arXiv:2207.07532,
https://arxiv.org/abs/2207.07532 (published in Electron. J. Combin., 2024,
https://doi.org/10.37236/11911). Original paper copyright (c) 2022-2024 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

/-!
# Local Rainbow Colorings: Counterexamples for Statement Discrepancies

This file records machine-checked counterexamples witnessing two kinds of statement discrepancies
in the source paper:

1. Without explicit upper bounds on the number of colors `k` in terms of `n` (such as
   `2 * k ^ 2 ≤ n`, `3 * k ≤ n`, or `2 * k ≤ n ^ 2`), an edge-injective coloring on `K_N` uses
   `k = N.choose 2 ≥ 6` colors with zero monochromatic pairs of distinct edges, refuting the
   unconstrained existential conclusions of the four preliminary counting statements.
2. Under all standing hypotheses of the `P_2 ⊔ K_2 ⊔ K_2` remark (with `k = (1 / 10) * n ^ (1/3)`,
   center `x`, monochromatic star leaf set `S`, distinct leaves `s, s' ∈ S`, and a large set `P`
   agreeing on `{x, s}` and `{x, s'}`), the colorings `f s` and `f s'` can still disagree on every
   edge of `K_n`, refuting the literal printed cross-coloring equality `f_s(e) = f_{s'}(e)`.

## Main declarations

* `Papers.arxiv_2207_07532.not_lemma_star_unbounded_k`: arbitrarily large `n` and `k ≥ 6` refuting
  the star counting conclusion when `2 * k ^ 2 ≤ n` is omitted.
* `Papers.arxiv_2207_07532.not_lemma_matching_unbounded_k`: arbitrarily large `n` and `k ≥ 6`
  refuting the matching counting conclusion when `3 * k ≤ n` is omitted.
* `Papers.arxiv_2207_07532.not_lemma_cliques_unbounded_k`: arbitrarily large `n` and `k ≥ 6`
  refuting the bipartite clique counting conclusion when `3 * k ≤ n` is omitted.
* `Papers.arxiv_2207_07532.not_lemma_kst_unbounded_k`: arbitrarily large `n` and `k ≥ 6` refuting
  the complete-subgraph counting conclusion when `2 * k ≤ n ^ 2` is omitted.
* `Papers.arxiv_2207_07532.not_remark_p2k2k2_cross_color_eq`: arbitrarily large `n` with
  `k = (1 / 10) * n ^ (1 / 3) ≥ 6` satisfying all preceding star-pigeonhole conditions while
  `f s e ≠ f s' e` for every edge `e` of `K_n`.

## Source correspondence

Supports the formalization notes for Section 2 (, Lemmas ,
, , and , lines 219–244) and
Remark  (lines 327–329) of Cheng and Xu,
*Local Rainbow Colorings for Various Graphs*, `arXiv:2207.07532`
(`main.tex`).

## Formalization Notes

In Section 2 (, lines 219–244), the four preliminary counting statements assume
only that `n` is sufficiently large and `k ≥ 6`, omitting explicit upper bounds on `k` in terms
of `n`; when `k` is allowed to grow as `N.choose 2`, injective edge-colorings refute all four
conclusions. In Remark  (line 328), applying pigeonhole to
`e ↦ (f_s(e), f_{s'}(e))` yields `f_s(e₁) = f_s(e₂)` and `f_{s'}(e₁) = f_{s'}(e₂)` rather than
the printed cross-coloring equality `f_s(e₁) = f_{s'}(e₁)` and `f_s(e₂) = f_{s'}(e₂)`.
-/

@[expose] public section

namespace Papers.arxiv_2207_07532

open SimpleGraph

section CountingCounterexamples

private lemma exists_edgeInjective_topEdgeLabeling (N : ℕ) (hN : 4 ≤ N) :
    ∃ (k : ℕ) (f : Fin N → TopEdgeLabeling (Fin N) (Fin k)),
      6 ≤ k ∧
      ∀ v (e₁ e₂ : (⊤ : SimpleGraph (Fin N)).edgeSet), f v e₁ = f v e₂ → e₁ = e₂ := by
  classical
  let e := Fintype.equivFin (⊤ : SimpleGraph (Fin N)).edgeSet
  refine ⟨Fintype.card (⊤ : SimpleGraph (Fin N)).edgeSet, fun _ x ↦ e x, ?_,
    fun _ _ _ h ↦ e.injective h⟩
  rw [card_edgeSet, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hchoose : Nat.choose 4 2 ≤ Nat.choose N 2 := Nat.choose_le_choose 2 hN
  exact le_trans (by decide : 6 ≤ Nat.choose 4 2) hchoose

private lemma sym2_eq_of_get_eq {N k : ℕ} {f : Fin N → TopEdgeLabeling (Fin N) (Fin k)}
    (hinj : ∀ v (e₁ e₂ : (⊤ : SimpleGraph (Fin N)).edgeSet), f v e₁ = f v e₂ → e₁ = e₂)
    {v a b c d : Fin N} {hab : a ≠ b} {hcd : c ≠ d}
    (heq : (f v).get a b hab = (f v).get c d hcd) :
    s(a, b) = s(c, d) := by
  rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq] at heq
  exact congrArg Subtype.val (hinj v _ _ heq)

/-- For every threshold `N₀`, there exist `n ≥ N₀`, `k ≥ 6`, and `n` `k`-colorings of `K_n`
refuting the existential conclusion of the star counting lemma when the upper bound `2 * k ^ 2 ≤ n`
is omitted. -/
theorem not_lemma_star_unbounded_k (N₀ : ℕ) :
    ∃ (n k : ℕ) (f : Fin n → TopEdgeLabeling (Fin n) (Fin k)),
      N₀ ≤ n ∧ 6 ≤ k ∧
      ¬ ∃ (x : Fin n) (S P : Finset (Fin n)),
        x ∉ S ∧
        P = Finset.univ \ insert x S ∧
        ((n : ℝ) - 1) / (k : ℝ) ≤ (S.card : ℝ) ∧
        (∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ (h₁ : x ≠ s₁) (h₂ : x ≠ s₂),
          (f x).get x s₁ h₁ = (f x).get x s₂ h₂) ∧
        (n : ℝ) ^ 3 / (24 * (k : ℝ) ^ 3) ≤
          (((S.offDiag ×ˢ P).filter fun q ↦
            ∃ (h₁ : x ≠ q.1.1) (h₂ : x ≠ q.1.2),
              (f q.2).get x q.1.1 h₁ = (f q.2).get x q.1.2 h₂).card : ℝ) := by
  let n : ℕ := max N₀ 4
  obtain ⟨k, f, hk, hinj⟩ := exists_edgeInjective_topEdgeLabeling n (le_max_right _ _)
  refine ⟨n, k, f, le_max_left _ _, hk, ?_⟩
  rintro ⟨x, S, P, _, _, _, _, htriples⟩
  have hempty : ((S.offDiag ×ˢ P).filter fun q ↦
      ∃ (h₁ : x ≠ q.1.1) (h₂ : x ≠ q.1.2),
        (f q.2).get x q.1.1 h₁ = (f q.2).get x q.1.2 h₂) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro q hq ⟨h₁, h₂, heq⟩
    have hss : q.1.1 ≠ q.1.2 := (Finset.mem_offDiag.mp (Finset.mem_product.mp hq).1).2.2
    have hsym := sym2_eq_of_get_eq hinj heq
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨_, h⟩ | ⟨h, _⟩
    · exact hss h
    · exact h₂ h
  rw [hempty, Finset.card_empty, Nat.cast_zero] at htriples
  have hn_pos : 0 < n := by omega
  have hk_pos : 0 < k := by omega
  have hpos : (0 : ℝ) < (n : ℝ) ^ 3 / (24 * (k : ℝ) ^ 3) := by positivity
  linarith

/-- For every threshold `N₀`, there exist `n ≥ N₀`, `k ≥ 6`, and `3 * n` `k`-colorings of
`K_{3n}` refuting the existential conclusion of the matching counting lemma when the upper bound
`3 * k ≤ n` is omitted. -/
theorem not_lemma_matching_unbounded_k (N₀ : ℕ) :
    ∃ (n k : ℕ) (f : Fin (3 * n) → TopEdgeLabeling (Fin (3 * n)) (Fin k)),
      N₀ ≤ n ∧ 6 ≤ k ∧
      ¬ ∃ (Y : Finset (Fin (3 * n))) (M : Fin n → Fin (3 * n) × Fin (3 * n)),
        Y.card = n ∧
        (∀ i : Fin n, (M i).1 ∉ Y ∧ (M i).2 ∉ Y ∧ (M i).1 ≠ (M i).2) ∧
        (∀ i j : Fin n, i ≠ j →
          (M i).1 ≠ (M j).1 ∧ (M i).1 ≠ (M j).2 ∧
          (M i).2 ≠ (M j).1 ∧ (M i).2 ≠ (M j).2) ∧
        (n : ℝ) ^ 3 / (3 * (k : ℝ)) ≤
          ((((Finset.univ : Finset (Fin n)).offDiag ×ˢ Y).filter fun q ↦
            ∃ (h₁ : (M q.1.1).1 ≠ (M q.1.1).2) (h₂ : (M q.1.2).1 ≠ (M q.1.2).2),
              (f q.2).get (M q.1.1).1 (M q.1.1).2 h₁ =
                (f q.2).get (M q.1.2).1 (M q.1.2).2 h₂).card : ℝ) := by
  let n : ℕ := max N₀ 2
  obtain ⟨k, f, hk, hinj⟩ := exists_edgeInjective_topEdgeLabeling (3 * n) (by omega)
  refine ⟨n, k, f, le_max_left _ _, hk, ?_⟩
  rintro ⟨Y, M, _, _, hM_disj, htriples⟩
  have hempty : (((Finset.univ : Finset (Fin n)).offDiag ×ˢ Y).filter fun q ↦
      ∃ (h₁ : (M q.1.1).1 ≠ (M q.1.1).2) (h₂ : (M q.1.2).1 ≠ (M q.1.2).2),
        (f q.2).get (M q.1.1).1 (M q.1.1).2 h₁ =
          (f q.2).get (M q.1.2).1 (M q.1.2).2 h₂) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro q hq ⟨h₁, h₂, heq⟩
    have hij : q.1.1 ≠ q.1.2 := (Finset.mem_offDiag.mp (Finset.mem_product.mp hq).1).2.2
    obtain ⟨h11, h12, _, _⟩ := hM_disj q.1.1 q.1.2 hij
    have hsym := sym2_eq_of_get_eq hinj heq
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h, _⟩ | ⟨h, _⟩
    · exact h11 h
    · exact h12 h
  rw [hempty, Finset.card_empty, Nat.cast_zero] at htriples
  have hn_pos : 0 < n := by omega
  have hk_pos : 0 < k := by omega
  have hpos : (0 : ℝ) < (n : ℝ) ^ 3 / (3 * (k : ℝ)) := by positivity
  linarith

/-- For every threshold `N₀`, there exist `n ≥ N₀`, `k ≥ 6`, and `2 * n` `k`-colorings of
`K_{2n}` refuting the existential conclusion of the bipartite clique counting lemma when the upper
bound `3 * k ≤ n` is omitted. -/
theorem not_lemma_cliques_unbounded_k (N₀ : ℕ) :
    ∃ (n k : ℕ) (f : Fin (2 * n) → TopEdgeLabeling (Fin (2 * n)) (Fin k)),
      N₀ ≤ n ∧ 6 ≤ k ∧
      ¬ ∃ A B : Finset (Fin (2 * n)),
        A.card = n ∧
        B.card = n ∧
        Disjoint A B ∧
        (n : ℝ) ^ 3 / (3 * (k : ℝ)) ≤
          (((A ×ˢ B.offDiag).filter fun q ↦
            ∃ (h₁ : q.1 ≠ q.2.1) (h₂ : q.1 ≠ q.2.2),
              (f q.1).get q.1 q.2.1 h₁ = (f q.1).get q.1 q.2.2 h₂).card : ℝ) := by
  let n : ℕ := max N₀ 2
  obtain ⟨k, f, hk, hinj⟩ := exists_edgeInjective_topEdgeLabeling (2 * n) (by omega)
  refine ⟨n, k, f, le_max_left _ _, hk, ?_⟩
  rintro ⟨A, B, _, _, _, htriples⟩
  have hempty : ((A ×ˢ B.offDiag).filter fun q ↦
      ∃ (h₁ : q.1 ≠ q.2.1) (h₂ : q.1 ≠ q.2.2),
        (f q.1).get q.1 q.2.1 h₁ = (f q.1).get q.1 q.2.2 h₂) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro q hq ⟨h₁, h₂, heq⟩
    have hbb : q.2.1 ≠ q.2.2 := (Finset.mem_offDiag.mp (Finset.mem_product.mp hq).2).2.2
    have hsym := sym2_eq_of_get_eq hinj heq
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨_, h⟩ | ⟨h, _⟩
    · exact hbb h
    · exact h₂ h
  rw [hempty, Finset.card_empty, Nat.cast_zero] at htriples
  have hn_pos : 0 < n := by omega
  have hk_pos : 0 < k := by omega
  have hpos : (0 : ℝ) < (n : ℝ) ^ 3 / (3 * (k : ℝ)) := by positivity
  linarith

/-- For every threshold `N₀`, there exist `n ≥ N₀`, `k ≥ 6`, and `3 * n` `k`-colorings of
`K_{3n}` refuting the existential conclusion of the complete-subgraph counting lemma when the upper
bound `2 * k ≤ n ^ 2` is omitted. -/
theorem not_lemma_kst_unbounded_k (N₀ : ℕ) :
    ∃ (n k : ℕ) (f : Fin (3 * n) → TopEdgeLabeling (Fin (3 * n)) (Fin k)),
      N₀ ≤ n ∧ 6 ≤ k ∧
      ¬ ∃ X L : Finset (Fin (3 * n)),
        X.card = n ∧
        L.card = 2 * n ∧
        Disjoint X L ∧
        (let E_L : Finset (⊤ : SimpleGraph (Fin (3 * n))).edgeSet :=
          Finset.univ.filter fun e ↦ ∀ v ∈ e.1, v ∈ L
        (n : ℝ) ^ 5 / (3 * (k : ℝ)) ≤
          (((X ×ˢ E_L.offDiag).filter fun q ↦ f q.1 q.2.1 = f q.1 q.2.2).card : ℝ)) := by
  let n : ℕ := max N₀ 2
  obtain ⟨k, f, hk, hinj⟩ := exists_edgeInjective_topEdgeLabeling (3 * n) (by omega)
  refine ⟨n, k, f, le_max_left _ _, hk, ?_⟩
  rintro ⟨X, L, _, _, _, htriples⟩
  dsimp only at htriples
  have hempty : ((X ×ˢ (Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin (3 * n))).edgeSet ↦
      ∀ v ∈ e.1, v ∈ L).offDiag).filter fun q ↦ f q.1 q.2.1 = f q.1 q.2.2) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro q hq heq
    have hne : q.2.1 ≠ q.2.2 := (Finset.mem_offDiag.mp (Finset.mem_product.mp hq).2).2.2
    exact hne (hinj q.1 q.2.1 q.2.2 heq)
  rw [hempty, Finset.card_empty, Nat.cast_zero] at htriples
  have hn_pos : 0 < n := by omega
  have hk_pos : 0 < k := by omega
  have hpos : (0 : ℝ) < (n : ℝ) ^ 5 / (3 * (k : ℝ)) := by positivity
  linarith

end CountingCounterexamples

section CrossColoringCounterexample

/-- For every threshold `N₀`, there exist `n ≥ N₀`, `k ≥ 6` with
`(k : ℝ) = (1 / 10 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)`, a coloring family `f`, a center `x`, a leaf
set `S` with `x ∉ S` and `((n : ℝ) - 1) / (k : ℝ) ≤ (S.card : ℝ)` whose `x`-incident edges are
monochromatic under `f x`, distinct `s, s' ∈ S`, and a vertex subset
`P ⊆ Finset.univ \ insert x S` of size at least `(n : ℝ) ^ ((2 : ℝ) / 3) / (24 * (1 / 10 : ℝ))`
such that `(f p).get x s = (f p).get x s'` for all `p ∈ P`, yet `f s e ≠ f s' e` for every edge
`e` of `K_n`. -/
theorem not_remark_p2k2k2_cross_color_eq (N₀ : ℕ) :
    ∃ (n k : ℕ) (f : Fin n → TopEdgeLabeling (Fin n) (Fin k))
      (x : Fin n) (S : Finset (Fin n)) (s s' : Fin n) (P : Finset (Fin n)),
      N₀ ≤ n ∧
      6 ≤ k ∧
      (k : ℝ) = (1 / 10 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) ∧
      x ∉ S ∧
      ((n : ℝ) - 1) / (k : ℝ) ≤ (S.card : ℝ) ∧
      s ∈ S ∧ s' ∈ S ∧ s ≠ s' ∧
      P ⊆ Finset.univ \ insert x S ∧
      (n : ℝ) ^ ((2 : ℝ) / 3) / (24 * (1 / 10 : ℝ)) ≤ (P.card : ℝ) ∧
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ (h₁ : x ≠ s₁) (h₂ : x ≠ s₂),
        (f x).get x s₁ h₁ = (f x).get x s₂ h₂) ∧
      (∀ p ∈ P, ∀ (h₁ : x ≠ s) (h₂ : x ≠ s'),
        (f p).get x s h₁ = (f p).get x s' h₂) ∧
      (∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet, f s e ≠ f s' e) := by
  classical
  let m : ℕ := N₀ + 1
  let n : ℕ := (60 * m) ^ 3
  let k : ℕ := 6 * m
  let q : ℕ := 36000 * m ^ 2
  have hm_pos : 1 ≤ m := Nat.succ_pos N₀
  have hn_eq_nat : n = 216000 * m ^ 3 := by dsimp [n]; ring
  have hq_lt_n : q + 1 ≤ n := by
    rw [hn_eq_nat]
    dsimp [q]
    nlinarith
  have hn_pos : 0 < n := by omega
  have hq_gt_one : 1 < q := by
    dsimp [q]
    nlinarith
  let x : Fin n := ⟨0, hn_pos⟩
  let emb : Fin q ↪ Fin n :=
    ⟨fun i ↦ ⟨i.1 + 1, by omega⟩, fun i j h ↦ Fin.ext (by
      have hval := congrArg Fin.val h
      dsimp only at hval
      omega)⟩
  let S : Finset (Fin n) := Finset.univ.image emb
  let s : Fin n := emb ⟨0, by omega⟩
  let s' : Fin n := emb ⟨1, hq_gt_one⟩
  let P : Finset (Fin n) := Finset.univ \ insert x S
  let f : Fin n → TopEdgeLabeling (Fin n) (Fin k) :=
    fun v _ ↦ if v = s' then ⟨1, by dsimp [k]; omega⟩ else ⟨0, by dsimp [k]; omega⟩
  have hxS : x ∉ S := by
    intro hx
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨i, hi⟩ := hx
    have hval : i.1 + 1 = 0 := congrArg Fin.val hi
    omega
  have hS_card : S.card = q := by
    rw [Finset.card_image_of_injective _ emb.injective, Finset.card_fin]
  have hs_mem : s ∈ S := Finset.mem_image_of_mem emb (Finset.mem_univ _)
  have hs'_mem : s' ∈ S := Finset.mem_image_of_mem emb (Finset.mem_univ _)
  have hss' : s ≠ s' := by
    intro h
    have h01 := emb.injective h
    have hval := congrArg Fin.val h01
    simp at hval
  have hm_le_cube : m ≤ m ^ 3 := Nat.le_self_pow (by decide) m
  have hN₀_le : N₀ ≤ n := by
    rw [hn_eq_nat]
    have hN₀_lt_m : N₀ < m := Nat.lt_succ_self N₀
    have hm_le_n : m ≤ 216000 * m ^ 3 := le_trans hm_le_cube (Nat.le_mul_of_pos_left _ (by decide))
    omega
  have hk_ge : 6 ≤ k := by dsimp [k]; omega
  have hk_eq : (k : ℝ) = (1 / 10 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have hn_r : (n : ℝ) = ((60 * m : ℕ) : ℝ) ^ (3 : ℕ) := by push_cast [n]; rfl
    rw [hn_r, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    have hk_r : (k : ℝ) = 6 * (m : ℝ) := by push_cast [k]; rfl
    rw [hk_r]
    ring
  have hS_ge : ((n : ℝ) - 1) / (k : ℝ) ≤ (S.card : ℝ) := by
    have hk_rpos : (0 : ℝ) < (k : ℝ) := by positivity
    rw [div_le_iff₀ hk_rpos, hS_card]
    have hmul : (n : ℝ) = (q : ℝ) * (k : ℝ) := by
      push_cast [hn_eq_nat, q, k]
      ring
    linarith
  have hP_ge : (n : ℝ) ^ ((2 : ℝ) / 3) / (24 * (1 / 10 : ℝ)) ≤ (P.card : ℝ) := by
    have hP_card : P.card = n - (q + 1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem hxS, hS_card]
    have hrpow : (n : ℝ) ^ ((2 : ℝ) / 3) = 3600 * (m : ℝ) ^ 2 := by
      have hn_r : (n : ℝ) = ((60 * m : ℕ) : ℝ) ^ (3 : ℕ) := by push_cast [n]; rfl
      rw [hn_r, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
      ring
    have hm2_pos : 1 ≤ m ^ 2 := Nat.pow_pos hm_pos
    have hm2_le_m3 : m ^ 2 ≤ m ^ 3 := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_right _ hm_pos
    have hnat_bound : 1500 * m ^ 2 + (q + 1) ≤ n := by
      rw [hn_eq_nat]
      dsimp [q]
      omega
    have hreal_bound : 1500 * (m : ℝ) ^ 2 ≤ (P.card : ℝ) := by
      have hle : 1500 * m ^ 2 ≤ P.card := by omega
      exact_mod_cast hle
    have hdiv : 3600 * (m : ℝ) ^ 2 / (24 * (1 / 10 : ℝ)) = 1500 * (m : ℝ) ^ 2 := by ring
    rw [hrpow, hdiv]
    exact hreal_bound
  have hfx_const : ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ (h₁ : x ≠ s₁) (h₂ : x ≠ s₂),
      (f x).get x s₁ h₁ = (f x).get x s₂ h₂ :=
    fun _ _ _ _ _ _ ↦ rfl
  have hfp_eq : ∀ p ∈ P, ∀ (h₁ : x ≠ s) (h₂ : x ≠ s'),
      (f p).get x s h₁ = (f p).get x s' h₂ :=
    fun _ _ _ _ ↦ rfl
  have hfs_ne : ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet, f s e ≠ f s' e := by
    intro e
    have hfs : f s e = ⟨0, by dsimp [k]; omega⟩ := by
      dsimp only [f]
      split_ifs with h
      · exact absurd h hss'
      · rfl
    have hfs' : f s' e = ⟨1, by dsimp [k]; omega⟩ := by
      dsimp only [f]
      split_ifs with h
      · rfl
      · exact absurd rfl h
    rw [hfs, hfs']
    intro h
    exact Nat.zero_ne_one (congrArg Fin.val h)
  exact ⟨n, k, f, x, S, s, s', P, hN₀_le, hk_ge, hk_eq, hxS, hS_ge, hs_mem, hs'_mem, hss',
    Finset.Subset.rfl, hP_ge, hfx_const, hfp_eq, hfs_ne⟩

end CrossColoringCounterexample

end Papers.arxiv_2207_07532
