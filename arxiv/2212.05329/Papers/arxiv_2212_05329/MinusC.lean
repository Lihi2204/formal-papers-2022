module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nayana Shibu Deepthi, "Super edge-magic
   total strength of some unicyclic graphs", arXiv:2212.05329, https://arxiv.org/abs/2212.05329v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_05329.Basic
public import Papers.arxiv_2212_05329.SwaminathanJeyanthi

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unicyclic Graphs with Removed Pendants at One Vertex ($G_{n,k,-c}$)

This module formalizes Section 3 of Nayana Shibu Deepthi,
*Super edge-magic total strength of some unicyclic graphs*, `arXiv:2212.05329`
(`main.tex`, lines 542–930), proving Theorem `\label{thm:k-c}` and
Examples 3–4 (`G_{5,4,-2}` and `G_{5,8,-6}`). All results are proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2212_05329`:

* `Papers.arxiv_2212_05329.kMinus`,
  `Papers.arxiv_2212_05329.kMinus_def`,
  `Papers.arxiv_2212_05329.unicyclicMinusGraph`,
  `Papers.arxiv_2212_05329.unicyclicMinusGraph_def`,
  `Papers.arxiv_2212_05329.sum_kMinus_eq`,
  `Papers.arxiv_2212_05329.card_vertex_unicyclicMinusGraph`,
  `Papers.arxiv_2212_05329.card_edgeFinset_unicyclicMinusGraph`,
  `Papers.arxiv_2212_05329.edgeSet_ncard_unicyclicMinusGraph`:
  the unicyclic graph family `G_{n,k,-c}`.
* `Papers.arxiv_2212_05329.antitone_kMinus`,
  `Papers.arxiv_2212_05329.le_magicConstant_of_isSuperEdgeMagicTotalWith_unicyclicMinusGraph`:
  lower bound on magic constants of `G_{n,k,-c}` (`\eqref{eq:lb_k-c}`).
* `Papers.arxiv_2212_05329.unicyclicMinusVertexLabeling`,
  `Papers.arxiv_2212_05329.unicyclicMinusVertexLabeling_def`,
  `Papers.arxiv_2212_05329.unicyclicMinusVertexLabeling_inl`,
  `Papers.arxiv_2212_05329.unicyclicMinusVertexLabeling_inr`,
  `Papers.arxiv_2212_05329.bijOn_unicyclicMinusVertexLabeling`,
  `Papers.arxiv_2212_05329.bijOn_edgeVertexSum_unicyclicMinusVertexLabeling`,
  `Papers.arxiv_2212_05329.unicyclicMinusLabeling`,
  `Papers.arxiv_2212_05329.unicyclicMinusLabeling_def`,
  `Papers.arxiv_2212_05329.unicyclicMinusLabeling_inl`,
  `Papers.arxiv_2212_05329.isSuperEdgeMagicTotalWith_unicyclicMinusLabeling`:
  the explicit super edge-magic total labeling `\eqref{eq:semG}` of `G_{n,k,-c}`.
* `Papers.arxiv_2212_05329.unicyclicMinusGraph_isSuperEdgeMagicTotal`,
  `Papers.arxiv_2212_05329.superEdgeMagicTotalStrength_unicyclicMinusGraph`:
  exact super edge-magic total strength `2 * n * (k + 1) - 2 * c + (n + 3) / 2`.
* `Papers.arxiv_2212_05329.superEdgeMagicTotalStrength_unicyclicMinusGraph_five_four_two`,
  `Papers.arxiv_2212_05329.superEdgeMagicTotalStrength_unicyclicMinusGraph_five_eight_six`:
  Examples 3 and 4 (`sm(G_{5,4,-2}) = 50` and `sm(G_{5,8,-6}) = 82`).

## Source correspondence

Corresponds to `main.tex`, Section 3 (`\label{sec:4}`,
lines 542–930):

* Definition of `G_{n,k,-c}` (lines 544–547): `Papers.arxiv_2212_05329.kMinus`,
  `Papers.arxiv_2212_05329.unicyclicMinusGraph`.
* Theorem `\label{thm:k-c}` (lines 673–737):
  `Papers.arxiv_2212_05329.unicyclicMinusGraph_isSuperEdgeMagicTotal`,
  `Papers.arxiv_2212_05329.superEdgeMagicTotalStrength_unicyclicMinusGraph`.
* Examples (lines 739–746):
  `Papers.arxiv_2212_05329.superEdgeMagicTotalStrength_unicyclicMinusGraph_five_four_two`,
  `Papers.arxiv_2212_05329.superEdgeMagicTotalStrength_unicyclicMinusGraph_five_eight_six`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_05329

open SimpleGraph

/-! ### 1. Definition and Combinatorics of `G_{n,k,-c}` -/

section MinusGraphDefs

/-- Pendant-count sequence for `G_{n,k,-c} := G(n; k, ..., k, k - c)`: assigns `k - c` pendants
to the last cycle vertex `⟨n - 1, _⟩` and `k` pendants to all earlier vertices. -/
def kMinus (n k c : ℕ) : Fin n → ℕ :=
  fun i ↦ if i.1 + 1 = n then k - c else k

lemma kMinus_def (n k c : ℕ) :
    kMinus n k c = fun i : Fin n ↦ if i.1 + 1 = n then k - c else k := by
  unfold kMinus; rfl

@[simp]
lemma kMinus_apply_last {n k c : ℕ} {i : Fin n} (hi : i.1 + 1 = n) :
    kMinus n k c i = k - c := by
  unfold kMinus; exact ite_eq_left hi

@[simp]
lemma kMinus_apply_ne {n k c : ℕ} {i : Fin n} (hi : i.1 + 1 ≠ n) :
    kMinus n k c i = k := by
  unfold kMinus; exact ite_eq_right hi

/-- The unicyclic graph `G_{n,k,-c} := G(n; k, ..., k, k - c)` on `n * (k + 1) - c` vertices. -/
abbrev unicyclicMinusGraph (n k c : ℕ) :
    SimpleGraph (Fin n ⊕ Σ i : Fin n, Fin (kMinus n k c i)) :=
  unicyclicPendantGraph n (kMinus n k c)

lemma unicyclicMinusGraph_def (n k c : ℕ) :
    unicyclicMinusGraph n k c = unicyclicPendantGraph n (kMinus n k c) := rfl

/-- Total number of attached pendant vertices in `G_{n,k,-c}` (`1 ≤ n`, `c ≤ k`). -/
theorem sum_kMinus_eq {n : ℕ} (hn : 1 ≤ n) {k c : ℕ} (hck : c ≤ k) :
    ∑ i : Fin n, kMinus n k c i = n * k - c := by
  have hsplit : ∀ i : Fin n, kMinus n k c i + (if i = ⟨n - 1, by omega⟩ then c else 0) = k := by
    intro i
    by_cases hi : i.1 + 1 = n
    · have hieq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [kMinus_apply_last hi, ite_eq_left hieq]; omega
    · have hine : i ≠ ⟨n - 1, by omega⟩ := fun h ↦ hi (by subst h; dsimp only; omega)
      rw [kMinus_apply_ne hi, ite_eq_right hine, add_zero]
  have hsum : ∑ i : Fin n, (kMinus n k c i + if i = ⟨n - 1, by omega⟩ then c else 0) =
      n * k := by
    simp_rw [hsplit, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)] at hsum
  omega

/-- Vertex cardinality (`Nat.card`) of `unicyclicMinusGraph n k c` (`1 ≤ n`, `c ≤ k`). -/
theorem card_vertex_unicyclicMinusGraph {n : ℕ} (hn : 1 ≤ n) {k c : ℕ} (hck : c ≤ k) :
    Nat.card (Fin n ⊕ Σ i : Fin n, Fin (kMinus n k c i)) = n * (k + 1) - c := by
  have hcnk : c ≤ n * k := le_trans hck (Nat.le_mul_of_pos_left k hn)
  have hmul : n * (k + 1) = n * k + n := by ring
  rw [natCard_vertex_unicyclicPendantGraph, sum_kMinus_eq hn hck, hmul]
  omega

/-- Edge cardinality (`edgeFinset.card`) of `unicyclicMinusGraph n k c` (`3 ≤ n`, `c ≤ k`). -/
theorem card_edgeFinset_unicyclicMinusGraph {n : ℕ} (hn : 3 ≤ n) {k c : ℕ} (hck : c ≤ k) :
    (unicyclicMinusGraph n k c).edgeFinset.card = n * (k + 1) - c := by
  have hcnk : c ≤ n * k := le_trans hck (Nat.le_mul_of_pos_left k (by omega))
  have hmul : n * (k + 1) = n * k + n := by ring
  rw [card_edgeFinset_unicyclicPendantGraph hn (kMinus n k c), sum_kMinus_eq (by omega) hck, hmul]
  omega

/-- Edge cardinality (`edgeSet.ncard`) of `unicyclicMinusGraph n k c` (`3 ≤ n`, `c ≤ k`). -/
theorem edgeSet_ncard_unicyclicMinusGraph {n : ℕ} (hn : 3 ≤ n) {k c : ℕ} (hck : c ≤ k) :
    (unicyclicMinusGraph n k c).edgeSet.ncard = n * (k + 1) - c := by
  have hcnk : c ≤ n * k := le_trans hck (Nat.le_mul_of_pos_left k (by omega))
  have hmul : n * (k + 1) = n * k + n := by ring
  rw [edgeSet_ncard_unicyclicPendantGraph hn (kMinus n k c), sum_kMinus_eq (by omega) hck, hmul]
  omega

end MinusGraphDefs

/-! ### 2. Lower Bound on Magic Constants (`\eqref{eq:lb_k-c}`) -/

section MinusLowerBound

private lemma two_mul_sum_fin_val_minus (n : ℕ) : 2 * ∑ j : Fin n, j.1 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_add, ih]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring

/-- `kMinus n k c` is antitone with respect to the identity permutation on `Fin n`. -/
theorem antitone_kMinus (n k c : ℕ) :
    Antitone (kMinus n k c ∘ Equiv.refl (Fin n)) := by
  intro i j hij
  dsimp only [Function.comp_apply, Equiv.refl_apply]
  by_cases hj : j.1 + 1 = n
  · rw [kMinus_apply_last hj]
    by_cases hi : i.1 + 1 = n
    · rw [kMinus_apply_last hi]
    · rw [kMinus_apply_ne hi]; omega
  · have hi : i.1 + 1 ≠ n := by
      have hle : i.1 ≤ j.1 := hij
      have hlt : j.1 + 1 < n := Nat.lt_of_le_of_ne j.isLt hj
      omega
    rw [kMinus_apply_ne hi, kMinus_apply_ne hj]

/-- Lower bound on magic constants of `unicyclicMinusGraph n k c`: for odd `n ≥ 3` and
`1 ≤ c ≤ k`, every super edge-magic total labeling has magic constant at least
`2 * n * (k + 1) - 2 * c + (n + 3) / 2`. -/
theorem le_magicConstant_of_isSuperEdgeMagicTotalWith_unicyclicMinusGraph
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) {k c : ℕ} (hc1 : 1 ≤ c) (hck : c ≤ k)
    {f : (Fin n ⊕ Σ i : Fin n, Fin (kMinus n k c i)) ⊕ (unicyclicMinusGraph n k c).edgeSet → ℕ}
    {c' : ℕ} (hf : (unicyclicMinusGraph n k c).IsSuperEdgeMagicTotalWith f c') :
    2 * n * (k + 1) - 2 * c + (n + 3) / 2 ≤ c' := by
  obtain ⟨s, rfl⟩ := hodd
  have hs : 1 ≤ s := by omega
  have hlb := le_magicConstant_of_isSuperEdgeMagicTotalWith_unicyclicPendantGraph
    hn (kMinus (2 * s + 1) k c) (antitone_kMinus (2 * s + 1) k c) hf
  have hsum_k : ∑ i : Fin (2 * s + 1), kMinus (2 * s + 1) k c i = (2 * s + 1) * k - c :=
    sum_kMinus_eq (by omega) hck
  let lst : Fin (2 * s + 1) := ⟨2 * s, by omega⟩
  have hterm : ∀ j : Fin (2 * s + 1),
      (j.1 : ℚ) * (kMinus (2 * s + 1) k c j : ℚ) =
        (j.1 : ℚ) * (k : ℚ) - (if j = lst then 2 * (s : ℚ) * (c : ℚ) else 0) := by
    intro j
    by_cases hj : j = lst
    · subst hj
      have hlst : lst.1 + 1 = 2 * s + 1 := rfl
      rw [ite_eq_left rfl, kMinus_apply_last hlst, Nat.cast_sub hck]
      dsimp only [lst]; push_cast; ring
    · have hjne : j.1 + 1 ≠ 2 * s + 1 :=
        fun h ↦ hj (Fin.ext (by dsimp only [lst]; omega))
      rw [ite_eq_right hj, kMinus_apply_ne hjne, sub_zero]
  have h2j : (∑ j : Fin (2 * s + 1), (j.1 : ℚ)) = (2 * s + 1 : ℚ) * (s : ℚ) := by
    have hnat := two_mul_sum_fin_val_minus (2 * s + 1)
    have hq : (2 : ℚ) * ∑ j : Fin (2 * s + 1), (j.1 : ℚ) =
        (2 * s + 1 : ℚ) * (2 * (s : ℚ)) := by
      calc (2 : ℚ) * ∑ j : Fin (2 * s + 1), (j.1 : ℚ)
          = ((2 * ∑ j : Fin (2 * s + 1), j.1 : ℕ) : ℚ) := by push_cast; rfl
        _ = (((2 * s + 1) * (2 * s) : ℕ) : ℚ) := by rw [hnat, Nat.add_sub_cancel]
        _ = (2 * s + 1 : ℚ) * (2 * (s : ℚ)) := by push_cast; rfl
    linarith
  have hsum_jk :
      ∑ j : Fin (2 * s + 1), (j.1 : ℚ) * (kMinus (2 * s + 1) k c j : ℚ) =
        (2 * s + 1 : ℚ) * (s : ℚ) * (k : ℚ) - 2 * (s : ℚ) * (c : ℚ) := by
    rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), Finset.sum_sub_distrib, ← Finset.sum_mul,
      h2j, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  have hnum_eq :
      ∑ j : Fin (2 * s + 1), (j.1 : ℚ) * (kMinus (2 * s + 1) k c (Equiv.refl _ j) : ℚ) +
          (2 * s + 1 : ℚ) * ((2 * s + 1 : ℚ) - 1) / 2 =
        (2 * s + 1 : ℚ) * (s : ℚ) * ((k : ℚ) + 1) - 2 * (s : ℚ) * (c : ℚ) := by
    simp only [Equiv.refl_apply]
    rw [hsum_jk]
    ring
  have hcnk : c ≤ (2 * s + 1) * k := le_trans hck (Nat.le_mul_of_pos_left k (by omega))
  have hmul : (2 * s + 1) * (k + 1) = (2 * s + 1) * k + (2 * s + 1) := by ring
  have hsub_eq : 2 * s + 1 + ((2 * s + 1) * k - c) = (2 * s + 1) * (k + 1) - c := by omega
  have hden_eq :
      ((2 * s + 1 + ∑ i : Fin (2 * s + 1), kMinus (2 * s + 1) k c i : ℕ) : ℚ) =
        (2 * s + 1 : ℚ) * ((k : ℚ) + 1) - (c : ℚ) := by
    rw [hsum_k, hsub_eq, Nat.cast_sub (by omega)]
    push_cast
    ring
  let q : ℚ := (2 * s + 1 : ℚ) * ((k : ℚ) + 1) - (c : ℚ)
  have hq_nat : 1 ≤ (2 * s + 1) * (k + 1) - c := by nlinarith
  have hq_pos : 0 < q := by
    have hq_le : c ≤ (2 * s + 1) * (k + 1) := by nlinarith
    have h1 : (1 : ℚ) ≤ ((2 * s + 1) * (k + 1) - c : ℕ) := by exact_mod_cast hq_nat
    rw [Nat.cast_sub hq_le] at h1
    push_cast at h1
    dsimp only [q]
    linarith
  have hbound_rat : (s + 1 : ℚ) * (c : ℚ) < (2 * s + 1 : ℚ) * ((k : ℚ) + 1) := by
    have hnat : (s + 1) * c < (2 * s + 1) * (k + 1) := by nlinarith
    exact_mod_cast hnat
  have hs_lt :
      (s : ℚ) - 1 <
        ((2 * s + 1 : ℚ) * (s : ℚ) * ((k : ℚ) + 1) - 2 * (s : ℚ) * (c : ℚ)) / q := by
    rw [lt_div_iff₀ hq_pos]
    dsimp only [q]
    linarith
  have hlb' : (2 : ℚ) * q + 2 + ((s : ℚ) - 1) < (c' : ℚ) := by
    push_cast at hlb
    have hden_rat :
        (2 * (s : ℚ) + 1 + ∑ i : Fin (2 * s + 1), (kMinus (2 * s + 1) k c i : ℚ)) = q := by
      simpa [q] using hden_eq
    have hnum_rat :
        ∑ j : Fin (2 * s + 1), (j.1 : ℚ) * (kMinus (2 * s + 1) k c (Equiv.refl _ j) : ℚ) +
            (2 * (s : ℚ) + 1) * ((2 * (s : ℚ) + 1) - 1) / 2 =
          (2 * (s : ℚ) + 1) * (s : ℚ) * ((k : ℚ) + 1) - 2 * (s : ℚ) * (c : ℚ) := by
      simpa using hnum_eq
    rw [hden_rat, hnum_rat] at hlb
    linarith
  have h2c : 2 * c ≤ 2 * (2 * s + 1) * (k + 1) := by nlinarith
  have hnat_lt : 2 * (2 * s + 1) * (k + 1) - 2 * c + s + 1 < c' := by
    have hq_sub :
        ((2 * (2 * s + 1) * (k + 1) - 2 * c + s + 1 : ℕ) : ℚ) < (c' : ℚ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub h2c]
      push_cast
      dsimp only [q] at hlb'
      linarith
    exact_mod_cast hq_sub
  have hdiv_s : (2 * s + 1 + 3) / 2 = s + 2 := by omega
  have hfinal :
      2 * (2 * s + 1) * (k + 1) - 2 * c + (2 * s + 1 + 3) / 2 =
        2 * (2 * s + 1) * (k + 1) - 2 * c + s + 2 := by
    rw [hdiv_s, add_assoc]
  rw [hfinal]
  omega

end MinusLowerBound

/-! ### 3. Explicit Super Edge-Magic Total Labeling (`\eqref{eq:semG}`) -/

section MinusUpperBound

private lemma bijOn_of_mapsTo_of_surjOn_minus {α : Type*} [Fintype α] {f : α → ℕ} {S : Finset ℕ}
    (hcard : Fintype.card α = S.card)
    (hmaps : ∀ x : α, f x ∈ S)
    (hsurj : ∀ m ∈ S, ∃ x : α, f x = m) :
    Set.BijOn f Set.univ (S : Set ℕ) := by
  have himg : Finset.univ.image f = S := by
    refine Finset.Subset.antisymm ?_ ?_
    · intro m hm; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hm; exact hmaps x
    · intro m hm
      obtain ⟨x, hx⟩ := hsurj m hm
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩
  have hinj : Set.InjOn f (Finset.univ : Finset α) :=
    Finset.card_image_iff.mp (by rw [himg, Finset.card_univ, hcard])
  exact ⟨fun x _ ↦ hmaps x, fun x₁ _ x₂ _ h ↦ hinj (Finset.mem_univ x₁) (Finset.mem_univ x₂) h,
    fun m hm ↦ let ⟨x, hx⟩ := hsurj m hm; ⟨x, Set.mem_univ x, hx⟩⟩

/-- Explicit vertex labeling for `G_{n,k,-c}` in 0-based indexing. -/
def unicyclicMinusVertexLabeling (n k c : ℕ) :
    (Fin n ⊕ Σ i : Fin n, Fin (kMinus n k c i)) → ℕ
  | Sum.inl i => if Even i.1 then i.1 / 2 + 1 else (n + i.1) / 2 + 1
  | Sum.inr ⟨i, j⟩ =>
    if i.1 < n - 1 then n * (k + 1) - c - (n - 1) * j.1 - i.1 else n + j.1 + 1

lemma unicyclicMinusVertexLabeling_def (n k c : ℕ) :
    unicyclicMinusVertexLabeling n k c = fun
      | Sum.inl i => if Even i.1 then i.1 / 2 + 1 else (n + i.1) / 2 + 1
      | Sum.inr ⟨i, j⟩ =>
        if i.1 < n - 1 then n * (k + 1) - c - (n - 1) * j.1 - i.1 else n + j.1 + 1 := by
  funext x; rcases x with i | ⟨i, j⟩ <;> simp only [unicyclicMinusVertexLabeling]

@[simp]
lemma unicyclicMinusVertexLabeling_inl (n k c : ℕ) (i : Fin n) :
    unicyclicMinusVertexLabeling n k c (Sum.inl i) =
      if Even i.1 then i.1 / 2 + 1 else (n + i.1) / 2 + 1 := by
  simp only [unicyclicMinusVertexLabeling]

@[simp]
lemma unicyclicMinusVertexLabeling_inr (n k c : ℕ) (p : Σ i : Fin n, Fin (kMinus n k c i)) :
    unicyclicMinusVertexLabeling n k c (Sum.inr p) =
      if p.1.1 < n - 1 then n * (k + 1) - c - (n - 1) * p.2.1 - p.1.1
      else n + p.2.1 + 1 := by
  simp only [unicyclicMinusVertexLabeling]

/-- For odd `n ≥ 3` and `c ≤ k`, `unicyclicMinusVertexLabeling n k c` bijects `V(G_{n,k,-c})`
onto `Set.Icc 1 (n * (k + 1) - c)`. -/
theorem bijOn_unicyclicMinusVertexLabeling
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) {k c : ℕ} (hck : c ≤ k) :
    Set.BijOn (unicyclicMinusVertexLabeling n k c) Set.univ (Set.Icc 1 (n * (k + 1) - c)) := by
  obtain ⟨s, rfl⟩ := hodd
  have hs : 1 ≤ s := by omega
  have hmul_tot : (2 * s + 1) * (k + 1) = 2 * s * k + (2 * s + 1 + k) := by ring
  have htot : (2 * s + 1) * (k + 1) - c = 2 * s * k + (2 * s + 1 + (k - c)) := by omega
  rw [← Finset.coe_Icc]
  refine bijOn_of_mapsTo_of_surjOn_minus ?_ ?_ ?_
  · rw [← Nat.card_eq_fintype_card, card_vertex_unicyclicMinusGraph (by omega) hck, Nat.card_Icc]
    omega
  · rintro (i | ⟨i, j⟩)
    · rw [Finset.mem_Icc, unicyclicMinusVertexLabeling_inl]
      have hi_lt := i.isLt
      by_cases hi : Even i.1
      · obtain ⟨r, hr⟩ := hi; rw [ite_eq_left ⟨r, hr⟩]; omega
      · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hi; rw [ite_eq_right hi]; omega
    · rw [Finset.mem_Icc, unicyclicMinusVertexLabeling_inr]
      dsimp only
      have hi_lt := i.isLt
      by_cases hi : i.1 < 2 * s + 1 - 1
      · have hi_ne : i.1 + 1 ≠ 2 * s + 1 := by omega
        have hj_lt : j.1 < k := Nat.lt_of_lt_of_eq j.isLt (kMinus_apply_ne hi_ne)
        rw [ite_eq_left hi, show 2 * s + 1 - 1 = 2 * s by omega]
        have hmul : 2 * s * j.1 + 2 * s ≤ 2 * s * k := by nlinarith
        omega
      · have hi_last : i.1 + 1 = 2 * s + 1 := by omega
        have hj_lt : j.1 < k - c := Nat.lt_of_lt_of_eq j.isLt (kMinus_apply_last hi_last)
        rw [ite_eq_right hi]; omega
  · intro x hx; rw [Finset.mem_Icc] at hx
    by_cases hx1 : x ≤ s + 1
    · let i : Fin (2 * s + 1) := ⟨2 * (x - 1), by omega⟩
      refine ⟨Sum.inl i, ?_⟩
      rw [unicyclicMinusVertexLabeling_inl, ite_eq_left ⟨x - 1, by simp [i]; ring⟩]
      simp only [i]; omega
    · by_cases hx2 : x ≤ 2 * s + 1
      · let i : Fin (2 * s + 1) := ⟨2 * (x - (s + 2)) + 1, by omega⟩
        refine ⟨Sum.inl i, ?_⟩
        rw [unicyclicMinusVertexLabeling_inl,
          ite_eq_right (Nat.not_even_iff_odd.mpr ⟨x - (s + 2), rfl⟩)]
        simp only [i]; omega
      · by_cases hx3 : x ≤ 2 * s + 1 + (k - c)
        · let i : Fin (2 * s + 1) := ⟨2 * s, by omega⟩
          have hj_lt : x - (2 * s + 2) < kMinus (2 * s + 1) k c i := by
            have hi_last : i.1 + 1 = 2 * s + 1 := rfl
            rw [kMinus_apply_last hi_last]
            omega
          let j : Fin (kMinus (2 * s + 1) k c i) := ⟨x - (2 * s + 2), hj_lt⟩
          refine ⟨Sum.inr ⟨i, j⟩, ?_⟩
          rw [unicyclicMinusVertexLabeling_inr]
          dsimp only
          rw [ite_eq_right (by dsimp only [i]; omega)]
          simp only [j]; omega
        · let t := (2 * s + 1) * (k + 1) - c - x
          have ht_lt : t < 2 * s * k := by omega
          have hj_lt_k : t / (2 * s) < k := Nat.div_lt_of_lt_mul ht_lt
          have hi_lt : t % (2 * s) < 2 * s := Nat.mod_lt t (by omega)
          let i : Fin (2 * s + 1) := ⟨t % (2 * s), by omega⟩
          have hj_lt : t / (2 * s) < kMinus (2 * s + 1) k c i := by
            rw [kMinus_apply_ne (by dsimp only [i]; omega)]; exact hj_lt_k
          let j : Fin (kMinus (2 * s + 1) k c i) := ⟨t / (2 * s), hj_lt⟩
          refine ⟨Sum.inr ⟨i, j⟩, ?_⟩
          rw [unicyclicMinusVertexLabeling_inr]
          dsimp only
          rw [ite_eq_left (by dsimp only [i]; omega), show 2 * s + 1 - 1 = 2 * s by omega]
          have hdivmod : 2 * s * (t / (2 * s)) + t % (2 * s) = t := Nat.div_add_mod t (2 * s)
          simp only [i, j]; omega

private lemma minus_edge_inl_last {s k c : ℕ} (hs : 1 ≤ s) (i : Fin (2 * s + 1))
    (hi : i.1 = 2 * s) :
    edgeVertexSum (unicyclicMinusVertexLabeling (2 * s + 1) k c)
        (unicyclicEdgeEquiv (by omega : 3 ≤ 2 * s + 1)
          (kMinus (2 * s + 1) k c) (Sum.inl i)).1 =
      s + 2 := by
  have hi_even : Even i.1 := ⟨s, by omega⟩
  have hi1_val : (i + 1).1 = 0 := by simp [Fin.val_add, hi]
  have hi1_even : Even (i + 1).1 := ⟨0, by omega⟩
  rw [edgeVertexSum_unicyclicEdgeEquiv_inl, unicyclicMinusVertexLabeling_inl,
    unicyclicMinusVertexLabeling_inl, ite_eq_left hi_even, ite_eq_left hi1_even, hi, hi1_val]
  omega

private lemma minus_edge_inl_lt {s k c : ℕ} (hs : 1 ≤ s) (i : Fin (2 * s + 1)) (hi : i.1 < 2 * s) :
    edgeVertexSum (unicyclicMinusVertexLabeling (2 * s + 1) k c)
        (unicyclicEdgeEquiv (by omega : 3 ≤ 2 * s + 1)
          (kMinus (2 * s + 1) k c) (Sum.inl i)).1 =
      s + 2 + (i.1 + 1) := by
  have hi1_val : (i + 1).1 = i.1 + 1 := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * s + 1),
      Nat.mod_eq_of_lt (by omega)]
  rw [edgeVertexSum_unicyclicEdgeEquiv_inl, unicyclicMinusVertexLabeling_inl,
    unicyclicMinusVertexLabeling_inl, hi1_val]
  by_cases he : Even i.1
  · obtain ⟨r, hir⟩ := he
    have ho : ¬Even (i.1 + 1) := Nat.not_even_iff_odd.mpr ⟨r, by omega⟩
    rw [ite_eq_left ⟨r, hir⟩, ite_eq_right ho]; omega
  · obtain ⟨r, hir⟩ := Nat.not_even_iff_odd.mp he
    have he1 : Even (i.1 + 1) := ⟨r + 1, by omega⟩
    rw [ite_eq_right he, ite_eq_left he1]; omega

private lemma minus_edge_inr_last {s k c : ℕ} (hs : 1 ≤ s) (i : Fin (2 * s + 1))
    (j : Fin (kMinus (2 * s + 1) k c i)) (hi : i.1 = 2 * s) :
    edgeVertexSum (unicyclicMinusVertexLabeling (2 * s + 1) k c)
        (unicyclicEdgeEquiv (by omega : 3 ≤ 2 * s + 1)
          (kMinus (2 * s + 1) k c) (Sum.inr ⟨i, j⟩)).1 =
      3 * s + 3 + j.1 := by
  have hi_even : Even i.1 := ⟨s, by omega⟩
  rw [edgeVertexSum_unicyclicEdgeEquiv_inr, unicyclicMinusVertexLabeling_inl,
    unicyclicMinusVertexLabeling_inr]
  dsimp only
  rw [ite_eq_left hi_even, ite_eq_right (show ¬(i.1 < 2 * s + 1 - 1) by omega), hi]
  omega

private def minusIdx (s i : ℕ) : ℕ :=
  if Even i then s - 1 - i / 2 else 2 * s - 1 - i / 2

private lemma minusIdx_lt {s i : ℕ} (hi : i < 2 * s) : minusIdx s i < 2 * s := by
  unfold minusIdx
  by_cases he : Even i
  · rw [ite_eq_left he]; omega
  · rw [ite_eq_right he]; omega

private lemma minusIdx_surj {s t : ℕ} (ht : t < 2 * s) :
    ∃ i < 2 * s, minusIdx s i = t := by
  by_cases hts : t < s
  · refine ⟨2 * (s - 1 - t), by omega, ?_⟩
    unfold minusIdx; rw [ite_eq_left ⟨s - 1 - t, by ring⟩]; omega
  · refine ⟨2 * (2 * s - 1 - t) + 1, by omega, ?_⟩
    unfold minusIdx; rw [ite_eq_right (Nat.not_even_iff_odd.mpr ⟨2 * s - 1 - t, rfl⟩)]; omega

private lemma minus_edge_inr_lt {s k c : ℕ} (hs : 1 ≤ s) (hck : c ≤ k) (i : Fin (2 * s + 1))
    (j : Fin (kMinus (2 * s + 1) k c i)) (hi : i.1 < 2 * s) :
    edgeVertexSum (unicyclicMinusVertexLabeling (2 * s + 1) k c)
        (unicyclicEdgeEquiv (by omega : 3 ≤ 2 * s + 1)
          (kMinus (2 * s + 1) k c) (Sum.inr ⟨i, j⟩)).1 =
      3 * s + 3 + (k - c) + 2 * s * (k - 1 - j.1) + minusIdx s i.1 := by
  have hj : j.1 < k := Nat.lt_of_lt_of_eq j.isLt (kMinus_apply_ne (by omega))
  have hmul : 2 * s * j.1 + i.1 < 2 * s * k := by nlinarith
  have htot : (2 * s + 1) * (k + 1) - c = 2 * s * k + (2 * s + 1 + (k - c)) := by
    have : c ≤ (2 * s + 1) * (k + 1) := by nlinarith
    have : (2 * s + 1) * (k + 1) = 2 * s * k + (2 * s + 1 + k) := by ring
    omega
  have hmul_id : 2 * s * (k - 1 - j.1) + 2 * s * j.1 = 2 * s * (k - 1) := by
    rw [← mul_add, show k - 1 - j.1 + j.1 = k - 1 by omega]
  have hbase : 3 * s + 3 + (k - c) + 2 * s * (k - 1) = 2 * s * k + s + (k - c) + 3 := by
    cases k with
    | zero => omega
    | succ k' => simp only [Nat.add_sub_cancel]; ring
  have hsub : (2 * s + 1) * (k + 1) - c - (2 * s) * j.1 - i.1 + (2 * s * j.1 + i.1) =
      (2 * s + 1) * (k + 1) - c := by omega
  rw [edgeVertexSum_unicyclicEdgeEquiv_inr, unicyclicMinusVertexLabeling_inl,
    unicyclicMinusVertexLabeling_inr, ite_eq_left (show i.1 < 2 * s + 1 - 1 by omega),
    show 2 * s + 1 - 1 = 2 * s by omega]
  apply Nat.add_right_cancel (m := 2 * s * j.1 + i.1)
  by_cases he : Even i.1
  · obtain ⟨r, hir⟩ := he
    have hi_eq : i.1 = 2 * (i.1 / 2) := by omega
    rw [ite_eq_left ⟨r, hir⟩]; unfold minusIdx; rw [ite_eq_left ⟨r, hir⟩]
    have hlhs : (i.1 / 2 + 1 + ((2 * s + 1) * (k + 1) - c - 2 * s * j.1 - i.1)) +
        (2 * s * j.1 + i.1) = i.1 / 2 + 1 + ((2 * s + 1) * (k + 1) - c) := by omega
    have hrhs : (3 * s + 3 + (k - c) + 2 * s * (k - 1 - j.1) + (s - 1 - i.1 / 2)) +
        (2 * s * j.1 + i.1) =
        (3 * s + 3 + (k - c) + 2 * s * (k - 1)) + (s - 1 - i.1 / 2) + i.1 := by
      linarith
    rw [hlhs, hrhs, hbase, htot]
    omega
  · obtain ⟨r, hir⟩ := Nat.not_even_iff_odd.mp he
    have hi_odd : (2 * s + 1 + i.1) / 2 = s + 1 + i.1 / 2 := by omega
    have hi_eq : i.1 = 2 * (i.1 / 2) + 1 := by omega
    rw [ite_eq_right he]; unfold minusIdx; rw [ite_eq_right he]
    have hlhs :
        ((2 * s + 1 + i.1) / 2 + 1 + ((2 * s + 1) * (k + 1) - c - 2 * s * j.1 - i.1)) +
          (2 * s * j.1 + i.1) =
          (2 * s + 1 + i.1) / 2 + 1 + ((2 * s + 1) * (k + 1) - c) := by omega
    have hrhs : (3 * s + 3 + (k - c) + 2 * s * (k - 1 - j.1) + (2 * s - 1 - i.1 / 2)) +
        (2 * s * j.1 + i.1) =
        (3 * s + 3 + (k - c) + 2 * s * (k - 1)) + (2 * s - 1 - i.1 / 2) + i.1 := by
      linarith
    rw [hlhs, hrhs, hbase, htot, hi_odd]
    omega

/-- For odd `n ≥ 3` and `c ≤ k`, the edge vertex sums of `unicyclicMinusVertexLabeling n k c`
biject `(unicyclicMinusGraph n k c).edgeSet` onto
`Set.Ico ((n + 3) / 2) ((n + 3) / 2 + (n * (k + 1) - c))`. -/
theorem bijOn_edgeVertexSum_unicyclicMinusVertexLabeling
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) {k c : ℕ} (hck : c ≤ k) :
    Set.BijOn
      (fun e : (unicyclicMinusGraph n k c).edgeSet ↦
        edgeVertexSum (unicyclicMinusVertexLabeling n k c) e.1)
      Set.univ
      (Set.Ico ((n + 3) / 2) ((n + 3) / 2 + (n * (k + 1) - c))) := by
  obtain ⟨s, rfl⟩ := hodd
  have hs : 1 ≤ s := by omega
  let eEquiv := unicyclicEdgeEquiv hn (kMinus (2 * s + 1) k c)
  let S₀ := s + 2
  have hS₀ : (2 * s + 1 + 3) / 2 = S₀ := by omega
  rw [hS₀]
  let g : (Fin (2 * s + 1) ⊕ Σ i : Fin (2 * s + 1), Fin (kMinus (2 * s + 1) k c i)) → ℕ :=
    fun x ↦ edgeVertexSum (unicyclicMinusVertexLabeling (2 * s + 1) k c) (eEquiv x).1
  have hmul_tot : (2 * s + 1) * (k + 1) = 2 * s * k + (2 * s + 1 + k) := by ring
  have htot_q : (2 * s + 1) * (k + 1) - c = 2 * s * k + (2 * s + 1 + (k - c)) := by omega
  have hg_bij : Set.BijOn g Set.univ (Set.Ico S₀ (S₀ + ((2 * s + 1) * (k + 1) - c))) := by
    rw [← Finset.coe_Ico]
    refine bijOn_of_mapsTo_of_surjOn_minus ?_ ?_ ?_
    · rw [← Nat.card_eq_fintype_card, card_vertex_unicyclicMinusGraph (by omega) hck, Nat.card_Ico]
      omega
    · rintro (i | ⟨i, j⟩)
      · rw [Finset.mem_Ico]; dsimp only [g, eEquiv]
        by_cases hi : i.1 = 2 * s
        · rw [minus_edge_inl_last hs i hi]; dsimp only [S₀]; omega
        · have hi' : i.1 < 2 * s := by have := i.isLt; omega
          rw [minus_edge_inl_lt hs i hi']
          dsimp only [S₀]; omega
      · rw [Finset.mem_Ico]; dsimp only [g, eEquiv]
        by_cases hi : i.1 = 2 * s
        · have hj : j.1 < k - c := Nat.lt_of_lt_of_eq j.isLt (kMinus_apply_last (by omega))
          rw [minus_edge_inr_last hs i j hi]; dsimp only [S₀]; omega
        · have hi' : i.1 < 2 * s := by have := i.isLt; omega
          have hj : j.1 < k := Nat.lt_of_lt_of_eq j.isLt (kMinus_apply_ne (by omega))
          have hidx := minusIdx_lt hi'
          have hmul : 2 * s * (k - 1 - j.1) ≤ 2 * s * (k - 1) := Nat.mul_le_mul_left _ (by omega)
          have htot : 3 * s + 3 + (k - c) + 2 * s * (k - 1) + 2 * s =
              S₀ + ((2 * s + 1) * (k + 1) - c) := by
            cases k with
            | zero => omega
            | succ k' => simp only [Nat.add_sub_cancel, S₀]; ring_nf at htot_q ⊢; omega
          rw [minus_edge_inr_lt hs hck i j hi']
          dsimp only [S₀] at htot ⊢; omega
    · intro m hm; rw [Finset.mem_Ico] at hm
      by_cases hm1 : m < S₀ + (2 * s + 1)
      · by_cases hm0 : m = S₀
        · refine ⟨Sum.inl ⟨2 * s, by omega⟩, ?_⟩
          dsimp only [g, eEquiv]; rw [minus_edge_inl_last hs ⟨2 * s, by omega⟩ rfl, hm0]
        · let i : Fin (2 * s + 1) := ⟨m - S₀ - 1, by omega⟩
          refine ⟨Sum.inl i, ?_⟩
          dsimp only [g, eEquiv]; rw [minus_edge_inl_lt hs i (by simp [i]; omega)]
          simp only [i]; dsimp only [S₀] at hm1 ⊢; omega
      · by_cases hm2 : m < 3 * s + 3 + (k - c)
        · let i : Fin (2 * s + 1) := ⟨2 * s, by omega⟩
          have hj_lt : m - (3 * s + 3) < kMinus (2 * s + 1) k c i := by
            have hi_last : i.1 + 1 = 2 * s + 1 := rfl
            rw [kMinus_apply_last hi_last]
            dsimp only [S₀] at hm1; omega
          let j : Fin (kMinus (2 * s + 1) k c i) := ⟨m - (3 * s + 3), hj_lt⟩
          refine ⟨Sum.inr ⟨i, j⟩, ?_⟩
          dsimp only [g, eEquiv]; rw [minus_edge_inr_last hs i j rfl]
          change 3 * s + 3 + (m - (3 * s + 3)) = m
          dsimp only [S₀] at hm1; omega
        · let t := m - (3 * s + 3 + (k - c))
          have hbound : 3 * s + 3 + (k - c) + 2 * s * k =
              S₀ + ((2 * s + 1) * (k + 1) - c) := by
            dsimp only [S₀]; omega
          have ht_lt : t < 2 * s * k := by omega
          have hk1 : 1 ≤ k := by
            by_contra hk0
            have hk_eq : k = 0 := by omega
            subst hk_eq; simp at ht_lt
          have hq_lt : t / (2 * s) < k := Nat.div_lt_of_lt_mul ht_lt
          obtain ⟨i_val, hi_lt, hidx⟩ := minusIdx_surj (Nat.mod_lt t (by omega : 0 < 2 * s))
          let i : Fin (2 * s + 1) := ⟨i_val, by omega⟩
          have hj_lt_k : k - 1 - t / (2 * s) < k := by
            rw [Nat.sub_sub, add_comm]
            exact Nat.sub_lt hk1 (Nat.le_add_left 1 (t / (2 * s)))
          have hj_lt : k - 1 - t / (2 * s) < kMinus (2 * s + 1) k c i := by
            rw [kMinus_apply_ne (by dsimp only [i]; omega)]; exact hj_lt_k
          let j : Fin (kMinus (2 * s + 1) k c i) := ⟨k - 1 - t / (2 * s), hj_lt⟩
          refine ⟨Sum.inr ⟨i, j⟩, ?_⟩
          dsimp only [g, eEquiv]
          rw [minus_edge_inr_lt hs hck i j (by dsimp only [i]; exact hi_lt)]
          change 3 * s + 3 + (k - c) + 2 * s * (k - 1 - j.1) + minusIdx s i_val = m
          rw [hidx]
          have hdivmod : 2 * s * (t / (2 * s)) + t % (2 * s) = t := Nat.div_add_mod t (2 * s)
          have hj_rev : k - 1 - (k - 1 - t / (2 * s)) = t / (2 * s) :=
            Nat.sub_sub_self (Nat.le_sub_one_of_lt hq_lt)
          have ht_eq : 3 * s + 3 + (k - c) + t = m := by omega
          dsimp only [j]
          rw [hj_rev]
          linarith
  have hcomp : (fun e : (unicyclicMinusGraph (2 * s + 1) k c).edgeSet ↦
      edgeVertexSum (unicyclicMinusVertexLabeling (2 * s + 1) k c) e.1) = g ∘ eEquiv.symm := by
    ext e; simp [g]
  rw [hcomp]
  exact hg_bij.comp eEquiv.symm.bijective.bijOn_univ

/-- Explicit super edge-magic total labeling of `unicyclicMinusGraph n k c`. -/
noncomputable def unicyclicMinusLabeling (n k c : ℕ) :
    (Fin n ⊕ Σ i : Fin n, Fin (kMinus n k c i)) ⊕ (unicyclicMinusGraph n k c).edgeSet → ℕ :=
  (unicyclicMinusGraph n k c).superEdgeMagicExtend
    (unicyclicMinusVertexLabeling n k c) ((n + 3) / 2)

lemma unicyclicMinusLabeling_def (n k c : ℕ) :
    unicyclicMinusLabeling n k c =
      (unicyclicMinusGraph n k c).superEdgeMagicExtend
        (unicyclicMinusVertexLabeling n k c) ((n + 3) / 2) := by
  unfold unicyclicMinusLabeling; rfl

@[simp]
lemma unicyclicMinusLabeling_inl (n k c : ℕ)
    (v : Fin n ⊕ Σ i : Fin n, Fin (kMinus n k c i)) :
    unicyclicMinusLabeling n k c (Sum.inl v) = unicyclicMinusVertexLabeling n k c v := by
  unfold unicyclicMinusLabeling; rfl

/-- For odd `n ≥ 3` and `c ≤ k`, `unicyclicMinusLabeling n k c` is a super edge-magic total
labeling of `unicyclicMinusGraph n k c` with magic constant `2 * n * (k + 1) - 2 * c + (n + 3) / 2`.
-/
theorem isSuperEdgeMagicTotalWith_unicyclicMinusLabeling
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) {k c : ℕ} (hck : c ≤ k) :
    (unicyclicMinusGraph n k c).IsSuperEdgeMagicTotalWith
      (unicyclicMinusLabeling n k c) (2 * n * (k + 1) - 2 * c + (n + 3) / 2) := by
  have hcnk : c ≤ n * (k + 1) := le_trans hck (by nlinarith)
  have hfV := bijOn_unicyclicMinusVertexLabeling hn hodd hck
  rw [← card_vertex_unicyclicMinusGraph (by omega) hck] at hfV
  have hbijE := bijOn_edgeVertexSum_unicyclicMinusVertexLabeling hn hodd hck
  rw [← edgeSet_ncard_unicyclicMinusGraph hn hck] at hbijE
  have hext := isSuperEdgeMagicTotalWith_superEdgeMagicExtend hfV hbijE
  have h2c : 2 * c ≤ 2 * n * (k + 1) := by nlinarith
  have hassoc : 2 * n * (k + 1) = 2 * (n * (k + 1)) := by ring
  have hc_eq :
      Nat.card (Fin n ⊕ Σ i : Fin n, Fin (kMinus n k c i)) +
          (unicyclicMinusGraph n k c).edgeSet.ncard + (n + 3) / 2 =
        2 * n * (k + 1) - 2 * c + (n + 3) / 2 := by
    rw [card_vertex_unicyclicMinusGraph (by omega) hck,
      edgeSet_ncard_unicyclicMinusGraph hn hck, hassoc]
    omega
  rwa [hc_eq] at hext

/-- Every unicyclic graph `unicyclicMinusGraph n k c` on an odd cycle `n ≥ 3` is super edge-magic
total. -/
theorem unicyclicMinusGraph_isSuperEdgeMagicTotal
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (k c : ℕ) :
    (unicyclicMinusGraph n k c).IsSuperEdgeMagicTotal :=
  unicyclicPendantGraph_isSuperEdgeMagicTotal hn hodd (kMinus n k c)

/-- Exact super edge-magic total strength of `G_{n,k,-c}`: for odd `n ≥ 3` and `1 ≤ c ≤ k`,
`sm(G_{n,k,-c}) = 2 * n * (k + 1) - 2 * c + (n + 3) / 2`. -/
theorem superEdgeMagicTotalStrength_unicyclicMinusGraph
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) {k c : ℕ} (hc1 : 1 ≤ c) (hck : c ≤ k) :
    (unicyclicMinusGraph n k c).superEdgeMagicTotalStrength =
      ((2 * n * (k + 1) - 2 * c + (n + 3) / 2 : ℕ) : ℕ∞) := by
  have hne := edgeSet_nonempty_unicyclicPendantGraph hn (kMinus n k c)
  refine le_antisymm
    (superEdgeMagicTotalStrength_le_of_isSuperEdgeMagicTotalWith hne
      (isSuperEdgeMagicTotalWith_unicyclicMinusLabeling hn hodd hck)) ?_
  rw [le_superEdgeMagicTotalStrength_iff]
  intro _ g c' hg
  exact Nat.cast_le.mpr
    (le_magicConstant_of_isSuperEdgeMagicTotalWith_unicyclicMinusGraph hn hodd hc1 hck hg)

end MinusUpperBound

/-! ### 4. Concrete Examples (`G_{5,4,-2}` and `G_{5,8,-6}`) -/

section MinusExamples

/-- Concrete strength evaluation `sm(G_{5,4,-2}) = 50`. -/
theorem superEdgeMagicTotalStrength_unicyclicMinusGraph_five_four_two :
    (unicyclicMinusGraph 5 4 2).superEdgeMagicTotalStrength = 50 := by
  have h := superEdgeMagicTotalStrength_unicyclicMinusGraph (n := 5) (k := 4) (c := 2)
    (by decide) ⟨2, rfl⟩ (by decide) (by decide)
  norm_num at h
  exact h

/-- Concrete strength evaluation `sm(G_{5,8,-6}) = 82`. -/
theorem superEdgeMagicTotalStrength_unicyclicMinusGraph_five_eight_six :
    (unicyclicMinusGraph 5 8 6).superEdgeMagicTotalStrength = 82 := by
  have h := superEdgeMagicTotalStrength_unicyclicMinusGraph (n := 5) (k := 8) (c := 6)
    (by decide) ⟨2, rfl⟩ (by decide) (by decide)
  norm_num at h
  exact h

end MinusExamples

end Papers.arxiv_2212_05329
