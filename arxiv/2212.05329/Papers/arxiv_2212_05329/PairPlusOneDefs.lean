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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4 Graph Definitions and Magic Constant Lower Bound for `G(n; k, r)`

This module formalizes the definition, basic combinatorics, index-reordering permutation, and magic
constant lower bound (`\eqref{eq:3}`) for the unicyclic graph family `G(n; k, r)` from Section 4
of Nayana Shibu Deepthi, *Super edge-magic total strength of some unicyclic
graphs*, `arXiv:2212.05329` (`main.tex`, lines 935–978). All
results are proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2212_05329`:

* `Papers.arxiv_2212_05329.kPair`,
  `Papers.arxiv_2212_05329.kPair_def`,
  `Papers.arxiv_2212_05329.kPair_apply_mem`,
  `Papers.arxiv_2212_05329.kPair_apply_not_mem`:
  pendant-count sequence for `G(n; k, r)` assigning `k + 1` pendants at 1-based positions `r`
  and `n - r` and `k` elsewhere.
* `Papers.arxiv_2212_05329.unicyclicPairGraph`,
  `Papers.arxiv_2212_05329.unicyclicPairGraph_def`:
  the unicyclic graph `G(n; k, r)` instantiated as `unicyclicPendantGraph n (kPair n k r)`.
* `Papers.arxiv_2212_05329.pair_indices_ne`,
  `Papers.arxiv_2212_05329.sum_kPair_eq`,
  `Papers.arxiv_2212_05329.card_vertex_unicyclicPairGraph`,
  `Papers.arxiv_2212_05329.card_edgeFinset_unicyclicPairGraph`,
  `Papers.arxiv_2212_05329.edgeSet_ncard_unicyclicPairGraph`:
  distinctness of the two `k + 1` pendant attachment indices and vertex/edge counts
  `n * (k + 1) + 2`.
* `Papers.arxiv_2212_05329.pairSwapPerm`,
  `Papers.arxiv_2212_05329.pairSwapPerm_def`,
  `Papers.arxiv_2212_05329.pairSwapPerm_zero`,
  `Papers.arxiv_2212_05329.pairSwapPerm_apply_zero`,
  `Papers.arxiv_2212_05329.pairSwapPerm_one`,
  `Papers.arxiv_2212_05329.pairSwapPerm_apply_one`,
  `Papers.arxiv_2212_05329.pairSwapPerm_apply_of_ne`,
  `Papers.arxiv_2212_05329.pairSwapPerm_symm_left`,
  `Papers.arxiv_2212_05329.pairSwapPerm_symm_right`:
  explicit permutation of `Fin n` mapping `0 ↦ u` and `1 ↦ v` for distinct `u, v : Fin n`.
* `Papers.arxiv_2212_05329.antitone_kPair_comp_perm`,
  `Papers.arxiv_2212_05329.le_magicConstant_of_isSuperEdgeMagicTotalWith_unicyclicPairGraph`:
  antitone reordering of `kPair n k r` and the lower bound
  `2 * n * (k + 1) + 4 + (n + 3) / 2 ≤ c'` (`\eqref{eq:3}`).

## Source correspondence

Corresponds to `main.tex`, Section 4:

* Definition of `G(n; k, r)` (lines 938–946): `kPair`, `unicyclicPairGraph`, `sum_kPair_eq`,
  `card_vertex_unicyclicPairGraph`, `card_edgeFinset_unicyclicPairGraph`,
  `edgeSet_ncard_unicyclicPairGraph`.
* Lower bound `\eqref{eq:3}` in the proof of Theorem `\label{thm:3}` (lines 955–978):
  `pairSwapPerm`, `antitone_kPair_comp_perm`,
  `le_magicConstant_of_isSuperEdgeMagicTotalWith_unicyclicPairGraph`.
-/

public section

namespace Papers.arxiv_2212_05329

open SimpleGraph

/-! ### 1. Definition and Combinatorics of `G(n; k, r)` -/

section PairGraphDefs

/-- Pendant-count sequence for `G(n; k, r)`: assigns `k + 1` pendants to the 1-based vertices `r`
and `n - r` (0-based `r - 1` and `n - r - 1`) and `k` pendants to all other cycle vertices. -/
def kPair (n k r : ℕ) : Fin n → ℕ :=
  fun i ↦ if i.1 + 1 = r ∨ i.1 + 1 = n - r then k + 1 else k

lemma kPair_def (n k r : ℕ) :
    kPair n k r = fun i : Fin n ↦ if i.1 + 1 = r ∨ i.1 + 1 = n - r then k + 1 else k := by
  funext i; simp only [kPair]

@[simp]
lemma kPair_apply_mem {n k r : ℕ} {i : Fin n} (hi : i.1 + 1 = r ∨ i.1 + 1 = n - r) :
    kPair n k r i = k + 1 :=
  ite_eq_left hi

@[simp]
lemma kPair_apply_not_mem {n k r : ℕ} {i : Fin n} (hi : ¬(i.1 + 1 = r ∨ i.1 + 1 = n - r)) :
    kPair n k r i = k :=
  ite_eq_right hi

/-- The unicyclic graph `G(n; k, r)` on `n * (k + 1) + 2` vertices. -/
abbrev unicyclicPairGraph (n k r : ℕ) :
    SimpleGraph (Fin n ⊕ Σ i : Fin n, Fin (kPair n k r i)) :=
  unicyclicPendantGraph n (kPair n k r)

lemma unicyclicPairGraph_def (n k r : ℕ) :
    unicyclicPairGraph n k r = unicyclicPendantGraph n (kPair n k r) := rfl

/-- For odd `n` and odd `1 ≤ r < n`, the 0-based indices `r - 1` and `n - r - 1` in `Fin n` are
distinct. -/
theorem pair_indices_ne {n r : ℕ} (hodd : Odd n) (hr_odd : Odd r)
    (hr1 : 1 ≤ r) (hrn : r < n) :
    (⟨r - 1, by omega⟩ : Fin n) ≠ ⟨n - r - 1, by omega⟩ := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only at hv
  obtain ⟨s, rfl⟩ := hodd
  obtain ⟨t, rfl⟩ := hr_odd
  omega

/-- Total number of attached pendant vertices in `G(n; k, r)` (`Odd n`, `Odd r`, `1 ≤ r < n`).
-/
theorem sum_kPair_eq {n : ℕ} (hodd : Odd n) {r : ℕ} (hr_odd : Odd r)
    (hr1 : 1 ≤ r) (hrn : r < n) (k : ℕ) :
    ∑ i : Fin n, kPair n k r i = n * k + 2 := by
  let u : Fin n := ⟨r - 1, by omega⟩
  let v : Fin n := ⟨n - r - 1, by omega⟩
  have hsplit : ∀ i : Fin n,
      kPair n k r i = k + (if i = u then 1 else 0) + (if i = v then 1 else 0) := by
    intro i
    have huv := pair_indices_ne hodd hr_odd hr1 hrn
    by_cases hiu : i = u
    · subst hiu
      rw [kPair_apply_mem (Or.inl (by dsimp only [u]; omega)), ite_eq_left rfl,
        ite_eq_right huv]
    · by_cases hiv : i = v
      · subst hiv
        rw [kPair_apply_mem (Or.inr (by dsimp only [v]; omega)), ite_eq_right (Ne.symm huv),
          ite_eq_left rfl]
      · have hnot : ¬(i.1 + 1 = r ∨ i.1 + 1 = n - r) := by
          rintro (h | h)
          · exact hiu (Fin.ext (by change i.1 = r - 1; omega))
          · exact hiv (Fin.ext (by change i.1 = n - r - 1; omega))
        rw [kPair_apply_not_mem hnot, ite_eq_right hiu, ite_eq_right hiv]
        omega
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

/-- Vertex cardinality (`Nat.card`) of `unicyclicPairGraph n k r`. -/
theorem card_vertex_unicyclicPairGraph {n : ℕ} (hodd : Odd n) {r : ℕ}
    (hr_odd : Odd r) (hr1 : 1 ≤ r) (hrn : r < n) (k : ℕ) :
    Nat.card (Fin n ⊕ Σ i : Fin n, Fin (kPair n k r i)) = n * (k + 1) + 2 := by
  rw [natCard_vertex_unicyclicPendantGraph, sum_kPair_eq hodd hr_odd hr1 hrn k]
  ring

/-- Edge cardinality (`edgeFinset.card`) of `unicyclicPairGraph n k r`. -/
theorem card_edgeFinset_unicyclicPairGraph {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) {r : ℕ}
    (hr_odd : Odd r) (hr1 : 1 ≤ r) (hrn : r < n) (k : ℕ) :
    (unicyclicPairGraph n k r).edgeFinset.card = n * (k + 1) + 2 := by
  rw [card_edgeFinset_unicyclicPendantGraph hn (kPair n k r), sum_kPair_eq hodd hr_odd hr1 hrn k]
  ring

/-- Edge cardinality (`edgeSet.ncard`) of `unicyclicPairGraph n k r`. -/
theorem edgeSet_ncard_unicyclicPairGraph {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) {r : ℕ}
    (hr_odd : Odd r) (hr1 : 1 ≤ r) (hrn : r < n) (k : ℕ) :
    (unicyclicPairGraph n k r).edgeSet.ncard = n * (k + 1) + 2 := by
  rw [edgeSet_ncard_unicyclicPendantGraph hn (kPair n k r), sum_kPair_eq hodd hr_odd hr1 hrn k]
  ring

end PairGraphDefs

/-! ### 2. Lower Bound on Magic Constants (`\eqref{eq:3}`) -/

section PairLowerBound

private lemma two_mul_sum_fin_val_pair (n : ℕ) : 2 * ∑ j : Fin n, j.1 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_add, ih]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring

/-- Permutation of `Fin n` sending `0 ↦ u` and `1 ↦ v` for distinct indices `u ≠ v`. -/
def pairSwapPerm {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) : Equiv.Perm (Fin n) :=
  let z₀ : Fin n := ⟨0, by omega⟩
  let z₁ : Fin n := ⟨1, by omega⟩
  let σ₁ := Equiv.swap z₀ u
  (Equiv.swap z₁ (σ₁ v)).trans σ₁

lemma pairSwapPerm_def {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    pairSwapPerm hn u v =
      (Equiv.swap (⟨1, by omega⟩ : Fin n) (Equiv.swap (⟨0, by omega⟩ : Fin n) u v)).trans
        (Equiv.swap (⟨0, by omega⟩ : Fin n) u) := by
  simp only [pairSwapPerm]

lemma pairSwapPerm_zero {n : ℕ} (hn : 3 ≤ n) {u v : Fin n} (huv : u ≠ v) :
    pairSwapPerm hn u v ⟨0, by omega⟩ = u := by
  let z₀ : Fin n := ⟨0, by omega⟩
  let z₁ : Fin n := ⟨1, by omega⟩
  let σ₁ := Equiv.swap z₀ u
  have hz : z₀ ≠ z₁ := by intro h; have := congrArg Fin.val h; dsimp [z₀, z₁] at this; omega
  have hσv : z₀ ≠ σ₁ v := by
    intro h
    have h1 : σ₁ z₀ = σ₁ (σ₁ v) := congrArg σ₁ h
    simp only [σ₁, Equiv.swap_apply_self, Equiv.swap_apply_left] at h1
    exact huv h1
  change σ₁ (Equiv.swap z₁ (σ₁ v) z₀) = u
  rw [Equiv.swap_apply_of_ne_of_ne hz hσv]
  exact Equiv.swap_apply_left z₀ u

@[simp]
lemma pairSwapPerm_apply_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) {u v : Fin n} (huv : u ≠ v) :
    pairSwapPerm hn u v 0 = u :=
  pairSwapPerm_zero hn huv

lemma pairSwapPerm_one {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    pairSwapPerm hn u v ⟨1, by omega⟩ = v := by
  let z₀ : Fin n := ⟨0, by omega⟩
  let z₁ : Fin n := ⟨1, by omega⟩
  let σ₁ := Equiv.swap z₀ u
  change σ₁ (Equiv.swap z₁ (σ₁ v) z₁) = v
  rw [Equiv.swap_apply_left]
  simp [σ₁]

@[simp]
lemma pairSwapPerm_apply_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u v : Fin n) :
    pairSwapPerm hn u v 1 = v := by
  have h1 : (1 : Fin n) = ⟨1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < n))
  rw [h1]
  exact pairSwapPerm_one hn u v

lemma pairSwapPerm_apply_of_ne {n : ℕ} (hn : 3 ≤ n) {u v j : Fin n}
    (hj0 : j ≠ ⟨0, by omega⟩) (hj1 : j ≠ ⟨1, by omega⟩) (hju : j ≠ u) (hjv : j ≠ v) :
    pairSwapPerm hn u v j = j := by
  let z₀ : Fin n := ⟨0, by omega⟩
  let z₁ : Fin n := ⟨1, by omega⟩
  let σ₁ := Equiv.swap z₀ u
  have hσj : σ₁ j = j := Equiv.swap_apply_of_ne_of_ne hj0 hju
  have hne : j ≠ σ₁ v := by
    intro h
    have h1 : σ₁ j = σ₁ (σ₁ v) := congrArg σ₁ h
    rw [hσj, Equiv.swap_apply_self] at h1
    exact hjv h1
  change σ₁ (Equiv.swap z₁ (σ₁ v) j) = j
  rw [Equiv.swap_apply_of_ne_of_ne hj1 hne, hσj]

@[simp]
lemma pairSwapPerm_symm_left {n : ℕ} (hn : 3 ≤ n) {u v : Fin n} (huv : u ≠ v) :
    (pairSwapPerm hn u v).symm u = ⟨0, by omega⟩ :=
  (pairSwapPerm hn u v).symm_apply_eq.mpr (pairSwapPerm_zero hn huv).symm

@[simp]
lemma pairSwapPerm_symm_right {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (pairSwapPerm hn u v).symm v = ⟨1, by omega⟩ :=
  (pairSwapPerm hn u v).symm_apply_eq.mpr (pairSwapPerm_one hn u v).symm

/-- Ordering `kPair n k r` descendingly via `pairSwapPerm`. -/
theorem antitone_kPair_comp_perm {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) {r : ℕ}
    (hr_odd : Odd r) (hr1 : 1 ≤ r) (hrn : r < n) (k : ℕ) :
    Antitone (kPair n k r ∘
      pairSwapPerm hn ⟨r - 1, by omega⟩ ⟨n - r - 1, by omega⟩) := by
  let u : Fin n := ⟨r - 1, by omega⟩
  let v : Fin n := ⟨n - r - 1, by omega⟩
  let z₀ : Fin n := ⟨0, by omega⟩
  let z₁ : Fin n := ⟨1, by omega⟩
  let σ := pairSwapPerm hn u v
  have huv : u ≠ v := pair_indices_ne hodd hr_odd hr1 hrn
  have h0 : σ z₀ = u := pairSwapPerm_zero hn huv
  have h1 : σ z₁ = v := pairSwapPerm_one hn u v
  have hval_lt : ∀ j : Fin n, 2 ≤ j.1 → kPair n k r (σ j) = k := by
    intro j hj
    have hj0 : j ≠ z₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [z₀] at this; omega
    have hj1 : j ≠ z₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [z₁] at this; omega
    have hne_u : σ j ≠ u := fun h ↦ hj0 (σ.injective (h.trans h0.symm))
    have hne_v : σ j ≠ v := fun h ↦ hj1 (σ.injective (h.trans h1.symm))
    apply kPair_apply_not_mem
    rintro (hr_eq | hnr_eq)
    · exact hne_u (Fin.ext (by change (σ j).1 = r - 1; omega))
    · exact hne_v (Fin.ext (by change (σ j).1 = n - r - 1; omega))
  intro i j hij
  dsimp only [Function.comp_apply]
  by_cases hi : i.1 < 2
  · have hi_mem : (σ i).1 + 1 = r ∨ (σ i).1 + 1 = n - r := by
      have hi01 : i = z₀ ∨ i = z₁ := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi0 | hi1
        · left; exact Fin.ext (by change i.1 = 0; omega)
        · right; exact Fin.ext (by change i.1 = 1; omega)
      rcases hi01 with rfl | rfl
      · left; rw [h0]; dsimp only [u]; omega
      · right; rw [h1]; dsimp only [v]; omega
    rw [kPair_apply_mem hi_mem]
    by_cases hj_mem : (σ j).1 + 1 = r ∨ (σ j).1 + 1 = n - r
    · rw [kPair_apply_mem hj_mem]
    · rw [kPair_apply_not_mem hj_mem]; omega
  · have hi2 : 2 ≤ i.1 := by omega
    have hj2 : 2 ≤ j.1 := le_trans hi2 hij
    rw [hval_lt i hi2, hval_lt j hj2]

/-- Lower bound on magic constants of `unicyclicPairGraph n k r`: for odd `n ≥ 3`, odd
`1 ≤ r < n`, and any `k : ℕ`, every super edge-magic total labeling has magic constant at least
`2 * n * (k + 1) + 4 + (n + 3) / 2`. -/
theorem le_magicConstant_of_isSuperEdgeMagicTotalWith_unicyclicPairGraph
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) {r : ℕ} (hr_odd : Odd r) (hr1 : 1 ≤ r) (hrn : r < n)
    (k : ℕ)
    {f : (Fin n ⊕ Σ i : Fin n, Fin (kPair n k r i)) ⊕ (unicyclicPairGraph n k r).edgeSet → ℕ}
    {c' : ℕ} (hf : (unicyclicPairGraph n k r).IsSuperEdgeMagicTotalWith f c') :
    2 * n * (k + 1) + 4 + (n + 3) / 2 ≤ c' := by
  have hanti := antitone_kPair_comp_perm hn hodd hr_odd hr1 hrn k
  obtain ⟨s, rfl⟩ := hodd
  have hs : 1 ≤ s := by omega
  let u : Fin (2 * s + 1) := ⟨r - 1, by omega⟩
  let v : Fin (2 * s + 1) := ⟨2 * s + 1 - r - 1, by omega⟩
  let z₀ : Fin (2 * s + 1) := ⟨0, by omega⟩
  let z₁ : Fin (2 * s + 1) := ⟨1, by omega⟩
  let σ := pairSwapPerm hn u v
  have huv : u ≠ v := pair_indices_ne ⟨s, rfl⟩ hr_odd hr1 hrn
  have h0 : σ z₀ = u := pairSwapPerm_zero hn huv
  have h1 : σ z₁ = v := pairSwapPerm_one hn u v
  have hlb := le_magicConstant_of_isSuperEdgeMagicTotalWith_unicyclicPendantGraph
    hn (kPair (2 * s + 1) k r) hanti hf
  have hz01 : z₀ ≠ z₁ := by intro h; have := congrArg Fin.val h; dsimp [z₀, z₁] at this; omega
  have hterm : ∀ j : Fin (2 * s + 1),
      (j.1 : ℚ) * (kPair (2 * s + 1) k r (σ j) : ℚ) =
        (j.1 : ℚ) * (k : ℚ) + (if j = z₁ then 1 else 0) := by
    intro j
    by_cases hj0 : j = z₀
    · subst hj0; rw [ite_eq_right hz01]; dsimp only [z₀]; simp
    · by_cases hj1 : j = z₁
      · subst hj1
        rw [ite_eq_left rfl, h1, kPair_apply_mem (Or.inr (by dsimp only [v]; omega))]
        dsimp only [z₁]; push_cast; ring
      · rw [ite_eq_right hj1]
        have hne_u : σ j ≠ u := fun h ↦ hj0 (σ.injective (h.trans h0.symm))
        have hne_v : σ j ≠ v := fun h ↦ hj1 (σ.injective (h.trans h1.symm))
        have hnot : ¬((σ j).1 + 1 = r ∨ (σ j).1 + 1 = 2 * s + 1 - r) := by
          rintro (h | h)
          · exact hne_u (Fin.ext (by change (σ j).1 = r - 1; omega))
          · exact hne_v (Fin.ext (by change (σ j).1 = 2 * s + 1 - r - 1; omega))
        rw [kPair_apply_not_mem hnot, add_zero]
  have h2j : (∑ j : Fin (2 * s + 1), (j.1 : ℚ)) = (2 * s + 1 : ℚ) * (s : ℚ) := by
    have hnat := two_mul_sum_fin_val_pair (2 * s + 1)
    have hq : (2 : ℚ) * ∑ j : Fin (2 * s + 1), (j.1 : ℚ) =
        (2 * s + 1 : ℚ) * (2 * (s : ℚ)) := by
      calc (2 : ℚ) * ∑ j : Fin (2 * s + 1), (j.1 : ℚ)
          = ((2 * ∑ j : Fin (2 * s + 1), j.1 : ℕ) : ℚ) := by push_cast; rfl
        _ = (((2 * s + 1) * (2 * s) : ℕ) : ℚ) := by rw [hnat, Nat.add_sub_cancel]
        _ = (2 * s + 1 : ℚ) * (2 * (s : ℚ)) := by push_cast; rfl
    linarith
  have hsum_k : ∑ i : Fin (2 * s + 1), kPair (2 * s + 1) k r i = (2 * s + 1) * k + 2 :=
    sum_kPair_eq ⟨s, rfl⟩ hr_odd hr1 hrn k
  have hnum_eq :
      ∑ j : Fin (2 * s + 1), (j.1 : ℚ) * (kPair (2 * s + 1) k r (σ j) : ℚ) +
          (2 * s + 1 : ℚ) * ((2 * s + 1 : ℚ) - 1) / 2 =
        (2 * s + 1 : ℚ) * (s : ℚ) * ((k : ℚ) + 1) + 1 := by
    rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), Finset.sum_add_distrib, ← Finset.sum_mul, h2j,
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    ring
  have hden_eq :
      ((2 * s + 1 + ∑ i : Fin (2 * s + 1), kPair (2 * s + 1) k r i : ℕ) : ℚ) =
        (2 * s + 1 : ℚ) * ((k : ℚ) + 1) + 2 := by
    rw [hsum_k]; push_cast; ring
  let q : ℚ := (2 * s + 1 : ℚ) * ((k : ℚ) + 1) + 2
  have hq_pos : 0 < q := by
    have : 0 < (2 * s + 1) * (k + 1) + 2 := by nlinarith
    dsimp only [q]
    exact_mod_cast this
  have hgap : (s : ℚ) - 1 < ((2 * s + 1 : ℚ) * (s : ℚ) * ((k : ℚ) + 1) + 1) / q := by
    rw [lt_div_iff₀ hq_pos]
    dsimp only [q]
    have hmul : (0 : ℚ) ≤ (2 * (s : ℚ) + 1) * (k : ℚ) := by positivity
    linarith
  have hlb' : (2 : ℚ) * q + 2 + ((s : ℚ) - 1) < (c' : ℚ) := by
    push_cast at hlb
    have hden_rat :
        (2 * (s : ℚ) + 1 + ∑ i : Fin (2 * s + 1), (kPair (2 * s + 1) k r i : ℚ)) = q := by
      simpa [q] using hden_eq
    have hnum_rat :
        ∑ j : Fin (2 * s + 1),
            (j.1 : ℚ) * (kPair (2 * s + 1) k r (pairSwapPerm hn u v j) : ℚ) +
          (2 * (s : ℚ) + 1) * ((2 * (s : ℚ) + 1) - 1) / 2 =
          (2 * (s : ℚ) + 1) * (s : ℚ) * ((k : ℚ) + 1) + 1 := by
      simpa [σ] using hnum_eq
    rw [hden_rat, hnum_rat] at hlb
    linarith
  have hnat_lt : 2 * ((2 * s + 1) * (k + 1) + 2) + s + 1 < c' := by
    have hq_sub :
        ((2 * ((2 * s + 1) * (k + 1) + 2) + s + 1 : ℕ) : ℚ) < (c' : ℚ) := by
      push_cast
      dsimp only [q] at hlb'
      linarith
    exact_mod_cast hq_sub
  have hdiv_s : (2 * s + 1 + 3) / 2 = s + 2 := by omega
  have hfinal :
      2 * (2 * s + 1) * (k + 1) + 4 + (2 * s + 1 + 3) / 2 =
        2 * ((2 * s + 1) * (k + 1) + 2) + s + 2 := by
    rw [hdiv_s]; ring
  rw [hfinal]
  omega

end PairLowerBound

end Papers.arxiv_2212_05329
