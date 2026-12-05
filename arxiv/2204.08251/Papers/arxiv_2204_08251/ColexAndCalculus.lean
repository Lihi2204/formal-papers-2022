module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Matteo Mazzamurro, "Extremal
   entropy for graphs with given size", arXiv:2204.08251, https://arxiv.org/abs/2204.08251.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08251.EntropyAndMajorization
public import PaperLib.Combinatorics.SimpleGraph.ThresholdGraph
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Colex Graphs, Adapted Colex Graphs, and Calculus Bounds

This module formalizes the colex graph `\C(m)`, the adapted colex graph `\C(m, k)`, their
isomorphism in the colex range, and the real-analytic estimates on `f(x) = x \log x` used to
compare degree-entropy sums across clique numbers.

## Main declarations

* `Papers.arxiv_2204_08251.colexCliqueOrder`, `Papers.arxiv_2204_08251.colexRem`,
  `Papers.arxiv_2204_08251.colexGraph`: the colex graph `\C(m)` with degree, edge-count,
  threshold, clique-number, and degree-entropy sum formulas, plus `colexGraph_31_witness`.
* `Papers.arxiv_2204_08251.adaptedColexGraph`, `Papers.arxiv_2204_08251.adaptedColexQuot`,
  `Papers.arxiv_2204_08251.adaptedColexRem`, `Papers.arxiv_2204_08251.adaptedColex`: the
  adapted colex graph `\C(m, k)` with unique parameter decomposition, degree, edge-count,
  threshold, clique-number, and degree-entropy sum formulas, plus `adaptedColexGraph_31_7_witness`.
* `Papers.arxiv_2204_08251.adaptedColex_iso_colexGraph`,
  `Papers.arxiv_2204_08251.degreeEntropySum_adaptedColex_eq_colexGraph`: graph isomorphism
  and degree-entropy sum equality between `\C(m, k)` and `\C(m)` for
  `\binom{k-1}{2} \le m < \binom{k+1}{2}`.
* `Papers.arxiv_2204_08251.entropyTerm_unit_diff_sub_gt_log`,
  `Papers.arxiv_2204_08251.entropyTerm_unit_diff_sub_lt_log`,
  `Papers.arxiv_2204_08251.entropyTerm_scaled_step_le`,
  `Papers.arxiv_2204_08251.entropyTerm_telescoping_ineq_strict`: calculus, scaling, and
  telescoping inequalities for `entropyTerm`.

## Source correspondence

* Section 1 (`arXiv:2204.08251`): definition of the colex graph `\C(m)` and Figure 1
  (, `\C(31)`).
* Section 3 (, `arXiv:2204.08251`): Definition 9 (`\C(m, k)`), Figure 2
  (, `\C(31, 7)`), and Remark 10.
* Section 4 (, `arXiv:2204.08251`): integral/mean-value, scaling,
  and telescoping calculus estimates for `f(x) = x \log x`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2204_08251

/-! ### 1. The colex graph `\C(m)` -/

section ColexGraph

private lemma choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma choose_two_twice (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [choose_two_succ, mul_add, ih]
    rcases k with _ | k'
    · simp
    · simp only [Nat.add_one_sub_one]
      ring

private lemma lt_add_two_choose_two (m : ℕ) : m < (m + 2).choose 2 := by
  induction m with
  | zero => decide
  | succ n ih =>
    rw [choose_two_succ]
    omega

private def colexCliqueOrderAux (m : ℕ) : ℕ → ℕ :=
  Nat.rec 1 (fun n rec ↦ if (n + 2).choose 2 ≤ m then n + 2 else rec)

private lemma one_le_colexCliqueOrderAux (m n : ℕ) : 1 ≤ colexCliqueOrderAux m n := by
  induction n with
  | zero => simp [colexCliqueOrderAux]
  | succ k ih =>
    change 1 ≤ if (k + 2).choose 2 ≤ m then k + 2 else colexCliqueOrderAux m k
    split_ifs <;> omega

private lemma choose_two_colexCliqueOrderAux_le (m n : ℕ) :
    (colexCliqueOrderAux m n).choose 2 ≤ m := by
  induction n with
  | zero => simp [colexCliqueOrderAux]
  | succ k ih =>
    change (if (k + 2).choose 2 ≤ m then k + 2 else colexCliqueOrderAux m k).choose 2 ≤ m
    split_ifs with h
    · exact h
    · exact ih

private lemma lt_choose_two_colexCliqueOrderAux_succ (m n : ℕ) (hm : m < (n + 2).choose 2) :
    m < (colexCliqueOrderAux m n + 1).choose 2 := by
  induction n with
  | zero =>
    simpa [colexCliqueOrderAux] using hm
  | succ k ih =>
    change m < ((if (k + 2).choose 2 ≤ m then k + 2 else colexCliqueOrderAux m k) + 1).choose 2
    split_ifs with h
    · exact hm
    · exact ih (by omega)

/-- The clique order `k ≥ 1` of the colex graph `\C(m)`, defined as the largest integer `k ≥ 1`
satisfying `\binom{k}{2} ≤ m`. -/
def colexCliqueOrder (m : ℕ) : ℕ :=
  Nat.rec 1 (fun n rec ↦ if (n + 2).choose 2 ≤ m then n + 2 else rec) m

/-- The remainder `ℓ = m - \binom{k}{2}` of the colex graph `\C(m)`. -/
def colexRem (m : ℕ) : ℕ :=
  m - (colexCliqueOrder m).choose 2

/-- The colex clique order satisfies `1 ≤ colexCliqueOrder m` for every `m : ℕ`. -/
theorem one_le_colexCliqueOrder (m : ℕ) : 1 ≤ colexCliqueOrder m :=
  one_le_colexCliqueOrderAux m m

/-- The colex clique order satisfies `\binom{k}{2} ≤ m`. -/
theorem choose_two_colexCliqueOrder_le (m : ℕ) : (colexCliqueOrder m).choose 2 ≤ m :=
  choose_two_colexCliqueOrderAux_le m m

/-- The colex clique order satisfies `m < \binom{k + 1}{2}`. -/
theorem lt_choose_two_colexCliqueOrder_succ (m : ℕ) : m < (colexCliqueOrder m + 1).choose 2 :=
  lt_choose_two_colexCliqueOrderAux_succ m m (lt_add_two_choose_two m)

/-- The colex remainder is strictly less than the colex clique order. -/
theorem colexRem_lt (m : ℕ) : colexRem m < colexCliqueOrder m := by
  have hle := choose_two_colexCliqueOrder_le m
  have hlt := lt_choose_two_colexCliqueOrder_succ m
  rw [choose_two_succ] at hlt
  rw [colexRem]
  omega

/-- Fundamental partition identity `\binom{k}{2} + ℓ = m` for the colex parameters. -/
theorem choose_two_add_colexRem (m : ℕ) : (colexCliqueOrder m).choose 2 + colexRem m = m := by
  rw [colexRem]
  exact Nat.add_sub_of_le (choose_two_colexCliqueOrder_le m)

/-- Uniqueness characterization of `colexCliqueOrder m` from the binomial bounds
`1 ≤ k`, `\binom{k}{2} ≤ m`, and `m < \binom{k + 1}{2}`. -/
theorem colexCliqueOrder_eq_of_bounds {m k : ℕ} (hk : 1 ≤ k) (h1 : k.choose 2 ≤ m)
    (h2 : m < (k + 1).choose 2) : colexCliqueOrder m = k := by
  have hc1 := choose_two_colexCliqueOrder_le m
  have hc2 := lt_choose_two_colexCliqueOrder_succ m
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (colexCliqueOrder m + 1).choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 hlt
    omega
  · have hle : (k + 1).choose 2 ≤ (colexCliqueOrder m).choose 2 := Nat.choose_le_choose 2 hgt
    have hk_pos : 0 < k := hk
    omega

/-- Uniqueness characterization of `colexRem m` from the binomial bounds. -/
theorem colexRem_eq_of_bounds {m k : ℕ} (hk : 1 ≤ k) (h1 : k.choose 2 ≤ m)
    (h2 : m < (k + 1).choose 2) : colexRem m = m - k.choose 2 := by
  rw [colexRem, colexCliqueOrder_eq_of_bounds hk h1 h2]

/-- The colex graph `\C(m)` with `m = \binom{k}{2} + ℓ` (`0 ≤ ℓ < k`), formed by joining a
clique `K_k` on `{0, ..., k - 1}` and (when `ℓ > 0`) one additional vertex `k` adjacent to
`{0, ..., ℓ - 1}`. -/
def colexGraph (m : ℕ) :
    SimpleGraph (Fin (colexCliqueOrder m + if colexRem m = 0 then 0 else 1)) where
  Adj u v := u ≠ v ∧
    ((u.val < colexCliqueOrder m ∧ v.val < colexCliqueOrder m) ∨
      (u.val = colexCliqueOrder m ∧ v.val < colexRem m) ∨
      (v.val = colexCliqueOrder m ∧ u.val < colexRem m))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `colexGraph m`. -/
instance instDecidableRelColexGraphAdj (m : ℕ) : DecidableRel (colexGraph m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧
    ((u.val < colexCliqueOrder m ∧ v.val < colexCliqueOrder m) ∨
      (u.val = colexCliqueOrder m ∧ v.val < colexRem m) ∨
      (v.val = colexCliqueOrder m ∧ u.val < colexRem m))))

/-- Unfolding identity for adjacency in `colexGraph m`. -/
theorem colexGraph_def (m : ℕ)
    (u v : Fin (colexCliqueOrder m + if colexRem m = 0 then 0 else 1)) :
    (colexGraph m).Adj u v ↔ u ≠ v ∧
      ((u.val < colexCliqueOrder m ∧ v.val < colexCliqueOrder m) ∨
        (u.val = colexCliqueOrder m ∧ v.val < colexRem m) ∨
        (v.val = colexCliqueOrder m ∧ u.val < colexRem m)) := Iff.rfl

/-- Adjacency characterization for `colexGraph m`. -/
@[simp, grind =]
theorem colexGraph_adj (m : ℕ)
    (u v : Fin (colexCliqueOrder m + if colexRem m = 0 then 0 else 1)) :
    (colexGraph m).Adj u v ↔ u ≠ v ∧
      ((u.val < colexCliqueOrder m ∧ v.val < colexCliqueOrder m) ∨
        (u.val = colexCliqueOrder m ∧ v.val < colexRem m) ∨
        (v.val = colexCliqueOrder m ∧ u.val < colexRem m)) := Iff.rfl

private lemma card_filter_fin_lt (k b : ℕ) (hb : b ≤ k) :
    #(Finset.univ.filter (fun i : Fin k ↦ i.val < b)) = b := by
  have himg : Finset.univ.filter (fun i : Fin k ↦ i.val < b) =
      Finset.univ.image (Fin.castLE hb) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_image]
    refine ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, ?_⟩
    rintro ⟨j, rfl⟩
    exact j.isLt
  rw [himg, card_image_of_injective _ (Fin.castLE_injective hb), card_univ, Fintype.card_fin]

private lemma card_filter_fin_not_lt (k b : ℕ) (hb : b ≤ k) :
    #(Finset.univ.filter (fun i : Fin k ↦ ¬ i.val < b)) = k - b := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    (p := fun i : Fin k ↦ i.val < b)
  rw [card_filter_fin_lt k b hb, card_univ, Fintype.card_fin] at h
  omega

private lemma card_filter_fin_ne (k : ℕ) (u : Fin k) :
    #(Finset.univ.filter (fun i : Fin k ↦ i ≠ u)) = k - 1 := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    (p := fun i : Fin k ↦ i ≠ u)
  have h1 : #(Finset.univ.filter (fun i : Fin k ↦ ¬ i ≠ u)) = 1 := by
    have heq : Finset.univ.filter (fun i : Fin k ↦ ¬ i ≠ u) = {u} := by
      ext i
      simp
    rw [heq, card_singleton]
  rw [h1, card_univ, Fintype.card_fin] at h
  omega

private lemma sum_fin_if_eq_zero {M : Type*} [AddCommMonoid M] {b : ℕ} (hb : b ≠ 0)
    (f : Fin (if b = 0 then 0 else 1) → M) :
    (∑ j, f j) = f ⟨0, by simp [hb]⟩ := by
  have h1 : (if b = 0 then 0 else 1) = 1 := ite_eq_right_iff.mpr fun h ↦ False.elim (hb h)
  let e : Fin 1 ≃ Fin (if b = 0 then 0 else 1) := finCongr h1.symm
  refine (Fintype.sum_equiv e (fun _ ↦ f ⟨0, by simp [hb]⟩) f fun j ↦ ?_).symm.trans (by simp)
  congr 1
  ext
  omega

/-- Vertex degrees in `colexGraph m`: the `ℓ` clique vertices adjacent to the extra vertex have
degree `k`, the remaining `k - ℓ` clique vertices have degree `k - 1`, and the extra vertex (when
`ℓ > 0`) has degree `ℓ`. -/
theorem degree_colexGraph (m : ℕ)
    (u : Fin (colexCliqueOrder m + if colexRem m = 0 then 0 else 1)) :
    (colexGraph m).degree u =
      if u.val < colexRem m then colexCliqueOrder m
      else if u.val < colexCliqueOrder m then colexCliqueOrder m - 1
      else colexRem m := by
  have hk1 : 1 ≤ colexCliqueOrder m := one_le_colexCliqueOrder m
  have hℓk : colexRem m < colexCliqueOrder m := colexRem_lt m
  have hnf : (colexGraph m).neighborFinset u = Finset.univ.filter ((colexGraph m).Adj u) := by
    ext v; simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_filter, Fin.sum_univ_add]
  have htail : (∑ j : Fin (if colexRem m = 0 then 0 else 1),
      if (colexGraph m).Adj u (Fin.natAdd (colexCliqueOrder m) j) then 1 else 0) =
      if u.val < colexRem m then 1 else 0 := by
    by_cases hℓ0 : colexRem m = 0
    · have hul_not : ¬ u.val < colexRem m := by omega
      simp only [hul_not, ↓reduceIte]
      exact Finset.sum_eq_zero fun j _ ↦ Fin.elim0 (by simpa [hℓ0] using j)
    · rw [sum_fin_if_eq_zero hℓ0]
      by_cases hul : u.val < colexRem m
      · have hne' : u.val ≠ colexCliqueOrder m := by omega
        simp [colexGraph_adj, Fin.ext_iff, hne', hul]
      · have hnot : ¬ (colexGraph m).Adj u
            (Fin.natAdd (colexCliqueOrder m) (⟨0, by split_ifs; omega⟩ :
              Fin (if colexRem m = 0 then 0 else 1))) := by
          rw [colexGraph_adj, Fin.val_natAdd]
          rintro ⟨_, hlt⟩
          exact False.elim (by dsimp at hlt; omega)
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hul h)]
  rw [htail]
  by_cases huk : u.val < colexCliqueOrder m
  · have hhead : (∑ i : Fin (colexCliqueOrder m),
        if (colexGraph m).Adj u (Fin.castAdd (if colexRem m = 0 then 0 else 1) i) then 1 else 0) =
        colexCliqueOrder m - 1 := by
      let u' : Fin (colexCliqueOrder m) := ⟨u.val, huk⟩
      have hne_iff : ∀ i : Fin (colexCliqueOrder m),
          (u ≠ Fin.castAdd (if colexRem m = 0 then 0 else 1) i) ↔ (i ≠ u') := fun i ↦
        ⟨fun h heq ↦ h (Fin.ext (by simpa [u'] using congrArg Fin.val heq.symm)),
         fun h heq ↦ h (Fin.ext (by simpa [u'] using congrArg Fin.val heq.symm))⟩
      have heq : ∀ i : Fin (colexCliqueOrder m),
          (if (colexGraph m).Adj u (Fin.castAdd (if colexRem m = 0 then 0 else 1) i)
            then 1 else 0) = if i ≠ u' then 1 else 0 := fun i ↦ by
        simp only [colexGraph_adj, Fin.val_castAdd, huk, i.isLt, and_self, true_or, and_true,
          hne_iff i]
      simp_rw [heq, ← Finset.card_filter]
      exact card_filter_fin_ne (colexCliqueOrder m) u'
    rw [hhead]
    by_cases hul : u.val < colexRem m
    · simp only [hul, ↓reduceIte]; omega
    · simp [hul, huk]
  · have huk_eq : u.val = colexCliqueOrder m := by
      have hu_lt := u.isLt; split_ifs at hu_lt <;> omega
    have hul_not : ¬ u.val < colexRem m := by omega
    have hhead : (∑ i : Fin (colexCliqueOrder m),
        if (colexGraph m).Adj u (Fin.castAdd (if colexRem m = 0 then 0 else 1) i) then 1 else 0) =
        colexRem m := by
      have hiff : ∀ i : Fin (colexCliqueOrder m),
          (colexGraph m).Adj u (Fin.castAdd (if colexRem m = 0 then 0 else 1) i) ↔
            i.val < colexRem m := fun i ↦ by
        have hne : u ≠ Fin.castAdd (if colexRem m = 0 then 0 else 1) i := fun h ↦ by
          have hv := congrArg Fin.val h
          simp only [Fin.val_castAdd] at hv
          omega
        have hnot2 : ¬ i.val = colexCliqueOrder m := by omega
        rw [colexGraph_adj, Fin.val_castAdd, huk_eq]
        simp [hne, hnot2]
      simp_rw [hiff, ← Finset.card_filter]
      exact card_filter_fin_lt (colexCliqueOrder m) (colexRem m) (le_of_lt hℓk)
    rw [hhead]
    simp [hul_not, huk]

private lemma sum_colex_vertices {M : Type*} [AddCommMonoid M] (m : ℕ) (g : ℕ → M) :
    (∑ u : Fin (colexCliqueOrder m + if colexRem m = 0 then 0 else 1),
        g ((colexGraph m).degree u)) =
      colexRem m • g (colexCliqueOrder m) +
        (colexCliqueOrder m - colexRem m) • g (colexCliqueOrder m - 1) +
        (if colexRem m = 0 then 0 else g (colexRem m)) := by
  have hℓk : colexRem m < colexCliqueOrder m := colexRem_lt m
  rw [Fin.sum_univ_add]
  have hhead : (∑ i : Fin (colexCliqueOrder m),
      g ((colexGraph m).degree (Fin.castAdd (if colexRem m = 0 then 0 else 1) i))) =
      colexRem m • g (colexCliqueOrder m) +
        (colexCliqueOrder m - colexRem m) • g (colexCliqueOrder m - 1) := by
    have hpt : ∀ i : Fin (colexCliqueOrder m),
        g ((colexGraph m).degree (Fin.castAdd (if colexRem m = 0 then 0 else 1) i)) =
          if i.val < colexRem m then g (colexCliqueOrder m) else g (colexCliqueOrder m - 1) :=
      fun i ↦ by
        rw [degree_colexGraph]
        simp only [Fin.val_castAdd]
        split_ifs with h1 h2 <;> [rfl; rfl; exact False.elim (h2 i.isLt)]
    simp_rw [hpt, Finset.sum_ite, Finset.sum_const,
      card_filter_fin_lt (colexCliqueOrder m) (colexRem m) (le_of_lt hℓk),
      card_filter_fin_not_lt (colexCliqueOrder m) (colexRem m) (le_of_lt hℓk)]
  have htail : (∑ j : Fin (if colexRem m = 0 then 0 else 1),
      g ((colexGraph m).degree (Fin.natAdd (colexCliqueOrder m) j))) =
      if colexRem m = 0 then 0 else g (colexRem m) := by
    split_ifs with hℓ0
    · exact Finset.sum_eq_zero fun j _ ↦ Fin.elim0 (by simpa [hℓ0] using j)
    · rw [sum_fin_if_eq_zero hℓ0, degree_colexGraph]
      have hnot1 : ¬ colexCliqueOrder m < colexRem m := by omega
      simp [hnot1]
  rw [hhead, htail]

/-- The colex graph `\C(m)` has `m` edges. -/
@[simp]
theorem card_edgeFinset_colexGraph (m : ℕ) : #(colexGraph m).edgeFinset = m := by
  have hk1 : 1 ≤ colexCliqueOrder m := one_le_colexCliqueOrder m
  have hℓk : colexRem m < colexCliqueOrder m := colexRem_lt m
  have hsum := (colexGraph m).sum_degrees_eq_twice_card_edges
  have hdeg := sum_colex_vertices m (fun x : ℕ ↦ x)
  have hcongr : (∑ v : Fin (colexCliqueOrder m + if colexRem m = 0 then 0 else 1),
      (colexGraph m).degree v) =
      (∑ u : Fin (colexCliqueOrder m + if colexRem m = 0 then 0 else 1),
        (fun x : ℕ ↦ x) ((colexGraph m).degree u)) := rfl
  rw [hcongr, hdeg] at hsum
  simp only [smul_eq_mul] at hsum
  have htail : (if colexRem m = 0 then 0 else colexRem m) = colexRem m := by
    split_ifs with h
    · simp [h]
    · rfl
  rw [htail] at hsum
  have hmul : colexRem m * colexCliqueOrder m +
      (colexCliqueOrder m - colexRem m) * (colexCliqueOrder m - 1) + colexRem m =
      colexCliqueOrder m * (colexCliqueOrder m - 1) + 2 * colexRem m := by
    zify [hk1, le_of_lt hℓk]
    ring
  rw [hmul, ← choose_two_twice (colexCliqueOrder m)] at hsum
  have hm : (colexCliqueOrder m).choose 2 + colexRem m = m := choose_two_add_colexRem m
  omega

/-- Exact formula for `degreeEntropySum (colexGraph m)`. -/
theorem degreeEntropySum_colexGraph (m : ℕ) :
    degreeEntropySum (colexGraph m) =
      (colexRem m : ℝ) * entropyTerm (colexCliqueOrder m) +
        ((colexCliqueOrder m - colexRem m : ℕ) : ℝ) * entropyTerm (colexCliqueOrder m - 1) +
        entropyTerm (colexRem m) := by
  have hk1 : 1 ≤ colexCliqueOrder m := one_le_colexCliqueOrder m
  rw [degreeEntropySum_eq_sum]
  change (∑ u : Fin (colexCliqueOrder m + if colexRem m = 0 then 0 else 1),
      (fun n : ℕ ↦ entropyTerm (n : ℝ)) ((colexGraph m).degree u)) = _
  rw [sum_colex_vertices m (fun n : ℕ ↦ entropyTerm (n : ℝ))]
  simp only [nsmul_eq_mul]
  have htail : (if colexRem m = 0 then (0 : ℝ) else entropyTerm (colexRem m)) =
      entropyTerm (colexRem m) := by
    split_ifs with h
    · simp [h]
    · rfl
  rw [htail, Nat.cast_sub hk1, Nat.cast_one]

private def colexWeight (m : ℕ)
    (u : Fin (colexCliqueOrder m + if colexRem m = 0 then 0 else 1)) : ℕ :=
  if u.val < colexRem m then 2 * colexCliqueOrder m
  else if u.val < colexCliqueOrder m then 2 * colexCliqueOrder m - 1
  else 0

private lemma colex_threshold_iff (k ℓ a b : ℕ) (hk : 1 ≤ k) (hℓ : ℓ < k)
    (ha : a < k + if ℓ = 0 then 0 else 1) (hb : b < k + if ℓ = 0 then 0 else 1) :
    ((a < k ∧ b < k) ∨ (a = k ∧ b < ℓ) ∨ (b = k ∧ a < ℓ)) ↔
      2 * k - 1 < (if a < ℓ then 2 * k else if a < k then 2 * k - 1 else 0) +
        (if b < ℓ then 2 * k else if b < k then 2 * k - 1 else 0) := by
  split_ifs at ha hb ⊢ <;> omega

private lemma colexGraph_eq_weightedThresholdGraph (m : ℕ) :
    colexGraph m =
      SimpleGraph.weightedThresholdGraph (colexWeight m) (2 * colexCliqueOrder m - 1) := by
  ext u v
  rw [colexGraph_adj, SimpleGraph.weightedThresholdGraph_adj]
  exact and_congr_right fun _ ↦ colex_threshold_iff (colexCliqueOrder m) (colexRem m) u.val v.val
    (one_le_colexCliqueOrder m) (colexRem_lt m) u.isLt v.isLt

/-- The colex graph `\C(m)` is a threshold graph for every `m : ℕ`. -/
theorem isThresholdGraph_colexGraph (m : ℕ) : (colexGraph m).IsThresholdGraph := by
  rw [colexGraph_eq_weightedThresholdGraph]
  exact SimpleGraph.isThresholdGraph_weightedThresholdGraph_nat _ _

/-- The clique number of the colex graph `\C(m)` equals `colexCliqueOrder m`. -/
theorem cliqueNum_colexGraph (m : ℕ) : (colexGraph m).cliqueNum = colexCliqueOrder m := by
  have hk1 : 1 ≤ colexCliqueOrder m := one_le_colexCliqueOrder m
  have hℓk : colexRem m < colexCliqueOrder m := colexRem_lt m
  rw [colexGraph_eq_weightedThresholdGraph]
  let r := if colexRem m = 0 then 0 else 1
  let S : Finset (Fin (colexCliqueOrder m + r)) := Finset.univ.image (Fin.castAdd r)
  have hS_card : S.card = colexCliqueOrder m := by
    rw [card_image_of_injective _ (Fin.castAdd_injective (colexCliqueOrder m) r),
      card_univ, Fintype.card_fin]
  have hS_clique : (SimpleGraph.weightedThresholdGraph (colexWeight m)
      (2 * colexCliqueOrder m - 1)).IsClique (S : Set (Fin (colexCliqueOrder m + r))) := by
    intro u hu v hv hne
    rw [SimpleGraph.weightedThresholdGraph_adj]
    refine ⟨hne, ?_⟩
    rw [mem_coe, mem_image] at hu hv
    rcases hu with ⟨iu, _, rfl⟩
    rcases hv with ⟨iv, _, rfl⟩
    have hiu := iu.isLt
    have hiv := iv.isLt
    dsimp [colexWeight]
    split_ifs <;> omega
  have hmem_k : ∀ u ∉ S, u.val = colexCliqueOrder m := fun u hu ↦ by
    have hu_lt := u.isLt
    have hnot : ¬ u.val < colexCliqueOrder m :=
      fun h ↦ hu (mem_image.mpr ⟨⟨u.val, h⟩, mem_univ _, Fin.ext (rfl : u.val = u.val)⟩)
    dsimp [r] at hu_lt
    split_ifs at hu_lt <;> omega
  have hI : ∀ u ∉ S, ∀ v ∉ S, u ≠ v →
      colexWeight m u + colexWeight m v ≤ 2 * colexCliqueOrder m - 1 := fun u hu v hv hne ↦
    False.elim (hne (Fin.ext ((hmem_k u hu).trans (hmem_k v hv).symm)))
  have hmax : ∀ u ∉ S, ∃ s ∈ S,
      colexWeight m u + colexWeight m s ≤ 2 * colexCliqueOrder m - 1 := by
    intro u hu
    let s₀ : Fin (colexCliqueOrder m) := ⟨colexCliqueOrder m - 1, by omega⟩
    refine ⟨Fin.castAdd r s₀, mem_image.mpr ⟨s₀, mem_univ _, rfl⟩, ?_⟩
    dsimp [colexWeight, s₀]
    rw [hmem_k u hu]
    split_ifs <;> omega
  rw [SimpleGraph.weightedThresholdGraph.cliqueNum_eq_card hS_clique hI hmax, hS_card]

/-- Concrete witness for the colex graph `\C(31)`: clique order `8`, remainder `3`, `31` edges,
and clique number `8`. -/
theorem colexGraph_31_witness :
    colexCliqueOrder 31 = 8 ∧ colexRem 31 = 3 ∧ #(colexGraph 31).edgeFinset = 31 ∧
      (colexGraph 31).cliqueNum = 8 := by
  have hk : colexCliqueOrder 31 = 8 :=
    colexCliqueOrder_eq_of_bounds (by decide) (by decide) (by decide)
  have hr : colexRem 31 = 3 := by
    rw [colexRem, hk]
    decide
  refine ⟨hk, hr, card_edgeFinset_colexGraph 31, ?_⟩
  rw [cliqueNum_colexGraph, hk]

end ColexGraph

/-! ### 2. The adapted colex graph `\C(m, k)` -/

section AdaptedColexGraph

/-- The adapted colex graph `\C(m, k)` with parameters `(k, a, b)`: a clique `K_{k-1}` whose
vertices are all joined to a stable set of size `a` and whose first `b` vertices are joined to
one additional vertex (present when `b > 0`). -/
def adaptedColexGraph (k a b : ℕ) :
    SimpleGraph (Fin (k - 1) ⊕ Fin a ⊕ Fin (if b = 0 then 0 else 1)) where
  Adj u v := match u, v with
    | .inl i, .inl j => i ≠ j
    | .inl _, .inr (.inl _) => True
    | .inr (.inl _), .inl _ => True
    | .inl i, .inr (.inr _) => i.val < b
    | .inr (.inr _), .inl i => i.val < b
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with i | x | y <;> rcases v with j | x' | y' <;> simp_all [ne_comm]⟩
  loopless := ⟨fun u h ↦ by
    rcases u with i | x | y <;> simp_all⟩

/-- Decidable adjacency instance for `adaptedColexGraph k a b`. -/
instance instDecidableRelAdaptedColexGraphAdj (k a b : ℕ) :
    DecidableRel (adaptedColexGraph k a b).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable (i ≠ j))
  | .inl _, .inr (.inl _) => isTrue trivial
  | .inr (.inl _), .inl _ => isTrue trivial
  | .inl i, .inr (.inr _) => inferInstanceAs (Decidable (i.val < b))
  | .inr (.inr _), .inl i => inferInstanceAs (Decidable (i.val < b))
  | .inr (.inl _), .inr (.inl _) => isFalse id
  | .inr (.inl _), .inr (.inr _) => isFalse id
  | .inr (.inr _), .inr (.inl _) => isFalse id
  | .inr (.inr _), .inr (.inr _) => isFalse id

/-- Unfolding identity for adjacency in `adaptedColexGraph k a b`. -/
theorem adaptedColexGraph_def (k a b : ℕ)
    (u v : Fin (k - 1) ⊕ Fin a ⊕ Fin (if b = 0 then 0 else 1)) :
    (adaptedColexGraph k a b).Adj u v ↔ match u, v with
      | .inl i, .inl j => i ≠ j
      | .inl _, .inr (.inl _) => True
      | .inr (.inl _), .inl _ => True
      | .inl i, .inr (.inr _) => i.val < b
      | .inr (.inr _), .inl i => i.val < b
      | _, _ => False := Iff.rfl

/-- Adjacency characterization for `adaptedColexGraph k a b`. -/
@[simp, grind =]
theorem adaptedColexGraph_adj (k a b : ℕ)
    (u v : Fin (k - 1) ⊕ Fin a ⊕ Fin (if b = 0 then 0 else 1)) :
    (adaptedColexGraph k a b).Adj u v ↔ match u, v with
      | .inl i, .inl j => i ≠ j
      | .inl _, .inr (.inl _) => True
      | .inr (.inl _), .inl _ => True
      | .inl i, .inr (.inr _) => i.val < b
      | .inr (.inr _), .inl i => i.val < b
      | _, _ => False := Iff.rfl

/-- The quotient parameter `a = ⌊(m - \binom{k-1}{2}) / (k - 1)⌋` in `\C(m, k)`. -/
def adaptedColexQuot (m k : ℕ) : ℕ :=
  (m - (k - 1).choose 2) / (k - 1)

/-- Unfolding identity for `adaptedColexQuot`. -/
theorem adaptedColexQuot_def (m k : ℕ) :
    adaptedColexQuot m k = (m - (k - 1).choose 2) / (k - 1) := rfl

/-- The remainder parameter `b = (m - \binom{k-1}{2}) mod (k - 1)` in `\C(m, k)`. -/
def adaptedColexRem (m k : ℕ) : ℕ :=
  (m - (k - 1).choose 2) % (k - 1)

/-- Unfolding identity for `adaptedColexRem`. -/
theorem adaptedColexRem_def (m k : ℕ) :
    adaptedColexRem m k = (m - (k - 1).choose 2) % (k - 1) := rfl

/-- The adapted colex graph `\C(m, k)` for `m` edges and clique parameter `k`. -/
def adaptedColex (m k : ℕ) :
    SimpleGraph (Fin (k - 1) ⊕ Fin (adaptedColexQuot m k) ⊕
      Fin (if adaptedColexRem m k = 0 then 0 else 1)) :=
  adaptedColexGraph k (adaptedColexQuot m k) (adaptedColexRem m k)

/-- Decidable adjacency instance for `adaptedColex m k`. -/
instance instDecidableRelAdaptedColexAdj (m k : ℕ) : DecidableRel (adaptedColex m k).Adj :=
  instDecidableRelAdaptedColexGraphAdj k (adaptedColexQuot m k) (adaptedColexRem m k)

/-- Unfolding identity for `adaptedColex m k`. -/
theorem adaptedColex_def (m k : ℕ) :
    adaptedColex m k = adaptedColexGraph k (adaptedColexQuot m k) (adaptedColexRem m k) := rfl

/-- Partition identity `\binom{k-1}{2} + a(k-1) + b = m` for `k ≥ 2` and `m ≥ \binom{k-1}{2}`. -/
theorem choose_two_add_adaptedColex_eq {m k : ℕ} (hk : 2 ≤ k) (hm : (k - 1).choose 2 ≤ m) :
    (k - 1).choose 2 + adaptedColexQuot m k * (k - 1) + adaptedColexRem m k = m := by
  have hk_pos : 0 < k - 1 := by omega
  have hdiv := Nat.div_add_mod (m - (k - 1).choose 2) (k - 1)
  rw [mul_comm] at hdiv
  rw [adaptedColexQuot, adaptedColexRem]
  omega

/-- Upper bound `adaptedColexRem m k ≤ k - 2` for `k ≥ 2`. -/
theorem adaptedColexRem_le {m k : ℕ} (hk : 2 ≤ k) : adaptedColexRem m k ≤ k - 2 := by
  have hlt : adaptedColexRem m k < k - 1 := Nat.mod_lt _ (by omega)
  omega

/-- Positivity `0 < adaptedColexQuot m k` when `k ≥ 2` and `m ≥ \binom{k}{2}`. -/
theorem adaptedColexQuot_pos_of_choose_le {m k : ℕ} (hk : 2 ≤ k) (hm : k.choose 2 ≤ m) :
    0 < adaptedColexQuot m k := by
  have hsub : k - 1 + 1 = k := by omega
  have hch : k.choose 2 = (k - 1).choose 2 + (k - 1) := by
    rw [← hsub, choose_two_succ]
    simp [hsub]
  rw [adaptedColexQuot]
  exact Nat.div_pos (by omega) (by omega)

/-- Uniqueness of the decomposition `m = \binom{k-1}{2} + a(k-1) + b` with `b ≤ k - 2`. -/
theorem adaptedColex_unique_decomp {m k a b : ℕ} (hk : 2 ≤ k) (hb : b ≤ k - 2)
    (hm : m = (k - 1).choose 2 + a * (k - 1) + b) :
    adaptedColexQuot m k = a ∧ adaptedColexRem m k = b := by
  have hsub : m - (k - 1).choose 2 = b + (k - 1) * a := by
    rw [hm, mul_comm a (k - 1)]
    omega
  have hb_lt : b < k - 1 := by omega
  rw [adaptedColexQuot, adaptedColexRem, hsub]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_div_left b a (by omega), Nat.div_eq_of_lt hb_lt, zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb_lt]

/-- Degree of a vertex in the `K_{k-1}` clique of `adaptedColexGraph k a b`. -/
theorem degree_adaptedColexGraph_inl (k a b : ℕ) (i : Fin (k - 1)) :
    (adaptedColexGraph k a b).degree (.inl i) =
      if i.val < b then k - 1 + a else k - 2 + a := by
  have hk2 : 2 ≤ k := by
    have := i.isLt
    omega
  have hnf : (adaptedColexGraph k a b).neighborFinset (.inl i) =
      Finset.univ.filter ((adaptedColexGraph k a b).Adj (.inl i)) := by
    ext v
    simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_filter,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : (∑ j : Fin (k - 1),
      if (adaptedColexGraph k a b).Adj (.inl i) (.inl j) then 1 else 0) = k - 2 := by
    have heq : ∀ j : Fin (k - 1),
        (if (adaptedColexGraph k a b).Adj (.inl i) (.inl j) then 1 else 0) =
          if j ≠ i then 1 else 0 := fun j ↦ by
      simp [adaptedColexGraph_adj, ne_comm]
    simp_rw [heq, ← Finset.card_filter]
    rw [card_filter_fin_ne (k - 1) i]
    omega
  have h2 : (∑ x : Fin a,
      if (adaptedColexGraph k a b).Adj (.inl i) (.inr (.inl x)) then 1 else 0) = a := by
    simp [adaptedColexGraph_adj]
  have h3 : (∑ y : Fin (if b = 0 then 0 else 1),
      if (adaptedColexGraph k a b).Adj (.inl i) (.inr (.inr y)) then 1 else 0) =
      if i.val < b then 1 else 0 := by
    by_cases hb0 : b = 0
    · have hnot : ¬ i.val < b := by omega
      simp only [hnot, ↓reduceIte]
      exact Finset.sum_eq_zero fun y _ ↦ Fin.elim0 (by simpa [hb0] using y)
    · rw [sum_fin_if_eq_zero hb0]
      simp [adaptedColexGraph_adj]
  rw [h1, h2, h3]
  split_ifs <;> omega

/-- Degree of a vertex in the stable set of size `a` of `adaptedColexGraph k a b`. -/
theorem degree_adaptedColexGraph_inr_inl (k a b : ℕ) (x : Fin a) :
    (adaptedColexGraph k a b).degree (.inr (.inl x)) = k - 1 := by
  have hnf : (adaptedColexGraph k a b).neighborFinset (.inr (.inl x)) =
      Finset.univ.filter ((adaptedColexGraph k a b).Adj (.inr (.inl x))) := by
    ext v; simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_filter,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [adaptedColexGraph_adj]

/-- Degree of the additional vertex in `adaptedColexGraph k a b` for `k ≥ 2` and `b ≤ k - 2`. -/
theorem degree_adaptedColexGraph_inr_inr (k a b : ℕ) (hk : 2 ≤ k) (hb : b ≤ k - 2)
    (y : Fin (if b = 0 then 0 else 1)) :
    (adaptedColexGraph k a b).degree (.inr (.inr y)) = b := by
  have hnf : (adaptedColexGraph k a b).neighborFinset (.inr (.inr y)) =
      Finset.univ.filter ((adaptedColexGraph k a b).Adj (.inr (.inr y))) := by
    ext v; simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_filter,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : (∑ i : Fin (k - 1),
      if (adaptedColexGraph k a b).Adj (.inr (.inr y)) (.inl i) then 1 else 0) = b := by
    have heq : ∀ i : Fin (k - 1),
        (if (adaptedColexGraph k a b).Adj (.inr (.inr y)) (.inl i) then 1 else 0) =
          if i.val < b then 1 else 0 := fun i ↦ by
      simp [adaptedColexGraph_adj]
    simp_rw [heq, ← Finset.card_filter]
    exact card_filter_fin_lt (k - 1) b (by omega)
  simp only [adaptedColexGraph_adj, ↓reduceIte, Finset.sum_const_zero, add_zero]
  exact h1

private lemma sum_adaptedColex_vertices {M : Type*} [AddCommMonoid M] (k a b : ℕ)
    (hk : 2 ≤ k) (hb : b ≤ k - 2) (g : ℕ → M) :
    (∑ u : Fin (k - 1) ⊕ Fin a ⊕ Fin (if b = 0 then 0 else 1),
        g ((adaptedColexGraph k a b).degree u)) =
      b • g (k - 1 + a) + (k - 1 - b) • g (k - 2 + a) + a • g (k - 1) +
        (if b = 0 then 0 else g b) := by
  have hbk : b ≤ k - 1 := by omega
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : (∑ i : Fin (k - 1), g ((adaptedColexGraph k a b).degree (.inl i))) =
      b • g (k - 1 + a) + (k - 1 - b) • g (k - 2 + a) := by
    have hpt : ∀ i : Fin (k - 1), g ((adaptedColexGraph k a b).degree (.inl i)) =
        if i.val < b then g (k - 1 + a) else g (k - 2 + a) := fun i ↦ by
      rw [degree_adaptedColexGraph_inl]
      split_ifs <;> rfl
    simp_rw [hpt, Finset.sum_ite, Finset.sum_const,
      card_filter_fin_lt (k - 1) b hbk, card_filter_fin_not_lt (k - 1) b hbk]
  have h2 : (∑ x : Fin a, g ((adaptedColexGraph k a b).degree (.inr (.inl x)))) =
      a • g (k - 1) := by
    simp [degree_adaptedColexGraph_inr_inl]
  have h3 : (∑ y : Fin (if b = 0 then 0 else 1),
      g ((adaptedColexGraph k a b).degree (.inr (.inr y)))) = if b = 0 then 0 else g b := by
    split_ifs with hb0
    · exact Finset.sum_eq_zero fun y _ ↦ Fin.elim0 (by simpa [hb0] using y)
    · rw [sum_fin_if_eq_zero hb0, degree_adaptedColexGraph_inr_inr k a b hk hb]
  rw [h1, h2, h3, ← add_assoc]

/-- Edge count of `adaptedColexGraph k a b` for `k ≥ 2` and `b ≤ k - 2`. -/
theorem card_edgeFinset_adaptedColexGraph (k a b : ℕ) (hk : 2 ≤ k) (hb : b ≤ k - 2) :
    #(adaptedColexGraph k a b).edgeFinset = (k - 1).choose 2 + a * (k - 1) + b := by
  have hsum := (adaptedColexGraph k a b).sum_degrees_eq_twice_card_edges
  have hdeg := sum_adaptedColex_vertices k a b hk hb (fun x : ℕ ↦ x)
  have hcongr : (∑ v : Fin (k - 1) ⊕ Fin a ⊕ Fin (if b = 0 then 0 else 1),
      (adaptedColexGraph k a b).degree v) =
      (∑ u : Fin (k - 1) ⊕ Fin a ⊕ Fin (if b = 0 then 0 else 1),
        (fun x : ℕ ↦ x) ((adaptedColexGraph k a b).degree u)) := rfl
  rw [hcongr, hdeg] at hsum
  simp only [smul_eq_mul] at hsum
  have htail : (if b = 0 then 0 else b) = b := by
    split_ifs with h
    · simp [h]
    · rfl
  rw [htail] at hsum
  have hsub : k - 1 - 1 = k - 2 := by omega
  have hmul : b * (k - 1 + a) + (k - 1 - b) * (k - 2 + a) + a * (k - 1) + b =
      (k - 1) * (k - 2) + 2 * (a * (k - 1) + b) := by
    have hk1 : 1 ≤ k := by omega
    have hbk : b ≤ k - 1 := by omega
    zify [hk, hk1, hbk]
    ring
  have hch := choose_two_twice (k - 1)
  rw [hsub] at hch
  omega

/-- Edge count of `adaptedColex m k` for `k ≥ 2` and `m ≥ \binom{k-1}{2}`. -/
@[simp]
theorem card_edgeFinset_adaptedColex {m k : ℕ} (hk : 2 ≤ k) (hm : (k - 1).choose 2 ≤ m) :
    #(adaptedColex m k).edgeFinset = m := by
  change #(adaptedColexGraph k (adaptedColexQuot m k) (adaptedColexRem m k)).edgeFinset = m
  rw [card_edgeFinset_adaptedColexGraph k _ _ hk (adaptedColexRem_le hk)]
  exact choose_two_add_adaptedColex_eq hk hm

private def adaptedColexWeight (k a b : ℕ) :
    (Fin (k - 1) ⊕ Fin a ⊕ Fin (if b = 0 then 0 else 1)) → ℕ
  | .inl i => if i.val < b then 2 * k + 4 else 2 * k + 3
  | .inr (.inl _) => 2
  | .inr (.inr _) => 1

private lemma adaptedColexGraph_eq_weightedThresholdGraph (k a b : ℕ) :
    adaptedColexGraph k a b =
      SimpleGraph.weightedThresholdGraph (adaptedColexWeight k a b) (2 * k + 4) := by
  ext u v
  rw [adaptedColexGraph_adj, SimpleGraph.weightedThresholdGraph_adj]
  rcases u with i | x | y <;> rcases v with j | x' | y' <;> simp [adaptedColexWeight] <;>
    split_ifs <;> omega

/-- The adapted colex graph `adaptedColexGraph k a b` is a threshold graph. -/
theorem isThresholdGraph_adaptedColexGraph (k a b : ℕ) :
    (adaptedColexGraph k a b).IsThresholdGraph := by
  rw [adaptedColexGraph_eq_weightedThresholdGraph]
  exact SimpleGraph.isThresholdGraph_weightedThresholdGraph_nat _ _

/-- The adapted colex graph `adaptedColex m k` is a threshold graph. -/
theorem isThresholdGraph_adaptedColex (m k : ℕ) : (adaptedColex m k).IsThresholdGraph :=
  isThresholdGraph_adaptedColexGraph k (adaptedColexQuot m k) (adaptedColexRem m k)

/-- Clique number of `adaptedColexGraph k a b` when `k ≥ 2`, `a > 0`, and `b ≤ k - 2`. -/
theorem cliqueNum_adaptedColexGraph_of_pos {k a b : ℕ} (hk : 2 ≤ k) (ha : 0 < a)
    (hb : b ≤ k - 2) : (adaptedColexGraph k a b).cliqueNum = k := by
  rw [adaptedColexGraph_eq_weightedThresholdGraph]
  let V := Fin (k - 1) ⊕ Fin a ⊕ Fin (if b = 0 then 0 else 1)
  let x₀ : V := Sum.inr (Sum.inl ⟨0, ha⟩)
  let S : Finset V := insert x₀ (Finset.univ.image Sum.inl)
  have hx₀_not : x₀ ∉ (Finset.univ.image Sum.inl : Finset V) := by simp [x₀]
  have hS_card : S.card = k := by
    rw [card_insert_of_notMem hx₀_not, card_image_of_injective _ Sum.inl_injective,
      card_univ, Fintype.card_fin]
    omega
  have hS_clique : (SimpleGraph.weightedThresholdGraph (adaptedColexWeight k a b)
      (2 * k + 4)).IsClique (S : Set V) := by
    intro u hu v hv hne
    rw [SimpleGraph.weightedThresholdGraph_adj]
    refine ⟨hne, ?_⟩
    rw [mem_coe, mem_insert, mem_image] at hu hv
    rcases hu with rfl | ⟨iu, _, rfl⟩ <;> rcases hv with rfl | ⟨iv, _, rfl⟩
    · exact False.elim (hne rfl)
    · dsimp [adaptedColexWeight, x₀]; split_ifs <;> omega
    · dsimp [adaptedColexWeight, x₀]; split_ifs <;> omega
    · dsimp [adaptedColexWeight]; split_ifs <;> omega
  have hinr : ∀ u ∉ S, ∃ z, u = Sum.inr z := fun u hu ↦ by
    rcases u with iu | x | y
    · exact False.elim (hu (mem_insert_of_mem (mem_image.mpr ⟨iu, mem_univ _, rfl⟩)))
    · exact ⟨.inl x, rfl⟩
    · exact ⟨.inr y, rfl⟩
  have hI : ∀ u ∉ S, ∀ v ∉ S, u ≠ v →
      adaptedColexWeight k a b u + adaptedColexWeight k a b v ≤ 2 * k + 4 := by
    intro u hu v hv _
    rcases hinr u hu with ⟨xu | yu, rfl⟩ <;> rcases hinr v hv with ⟨xv | yv, rfl⟩ <;>
      dsimp [adaptedColexWeight] <;> omega
  have hmax : ∀ u ∉ S, ∃ s ∈ S,
      adaptedColexWeight k a b u + adaptedColexWeight k a b s ≤ 2 * k + 4 := by
    intro u hu
    rcases u with iu | x | y
    · exact False.elim (hu (mem_insert_of_mem (mem_image.mpr ⟨iu, mem_univ _, rfl⟩)))
    · refine ⟨x₀, mem_insert_self _ _, ?_⟩
      dsimp [adaptedColexWeight, x₀]
      omega
    · let i₀ : Fin (k - 1) := ⟨k - 2, by omega⟩
      refine ⟨Sum.inl i₀, mem_insert_of_mem (mem_image.mpr ⟨i₀, mem_univ _, rfl⟩), ?_⟩
      dsimp [adaptedColexWeight, i₀]
      have hnot : ¬ k - 2 < b := by omega
      simp [hnot]
      omega
  rw [SimpleGraph.weightedThresholdGraph.cliqueNum_eq_card hS_clique hI hmax, hS_card]

/-- Clique number of `adaptedColex m k` for `k ≥ 2` and `m ≥ \binom{k}{2}`. -/
theorem cliqueNum_adaptedColex {m k : ℕ} (hk : 2 ≤ k) (hm : k.choose 2 ≤ m) :
    (adaptedColex m k).cliqueNum = k :=
  cliqueNum_adaptedColexGraph_of_pos hk (adaptedColexQuot_pos_of_choose_le hk hm)
    (adaptedColexRem_le hk)

/-- Exact formula for `degreeEntropySum (adaptedColexGraph k a b)` for `k ≥ 2` and `b ≤ k - 2`. -/
theorem degreeEntropySum_adaptedColexGraph (k a b : ℕ) (hk : 2 ≤ k) (hb : b ≤ k - 2) :
    degreeEntropySum (adaptedColexGraph k a b) =
      (b : ℝ) * entropyTerm ((k - 1 + a : ℕ) : ℝ) +
        ((k - 1 - b : ℕ) : ℝ) * entropyTerm ((k - 2 + a : ℕ) : ℝ) +
        (a : ℝ) * entropyTerm ((k - 1 : ℕ) : ℝ) +
        entropyTerm (b : ℝ) := by
  rw [degreeEntropySum_eq_sum]
  change (∑ u : Fin (k - 1) ⊕ Fin a ⊕ Fin (if b = 0 then 0 else 1),
      (fun n : ℕ ↦ entropyTerm (n : ℝ)) ((adaptedColexGraph k a b).degree u)) = _
  rw [sum_adaptedColex_vertices k a b hk hb (fun n : ℕ ↦ entropyTerm (n : ℝ))]
  simp only [nsmul_eq_mul]
  have htail : (if b = 0 then (0 : ℝ) else entropyTerm (b : ℝ)) = entropyTerm (b : ℝ) := by
    split_ifs with h
    · simp [h]
    · rfl
  rw [htail]

/-- Exact formula for `degreeEntropySum (adaptedColex m k)` for `k ≥ 2`. -/
theorem degreeEntropySum_adaptedColex (m k : ℕ) (hk : 2 ≤ k) :
    degreeEntropySum (adaptedColex m k) =
      (adaptedColexRem m k : ℝ) * entropyTerm ((k - 1 + adaptedColexQuot m k : ℕ) : ℝ) +
        ((k - 1 - adaptedColexRem m k : ℕ) : ℝ) *
          entropyTerm ((k - 2 + adaptedColexQuot m k : ℕ) : ℝ) +
        (adaptedColexQuot m k : ℝ) * entropyTerm ((k - 1 : ℕ) : ℝ) +
        entropyTerm (adaptedColexRem m k : ℝ) :=
  degreeEntropySum_adaptedColexGraph k (adaptedColexQuot m k) (adaptedColexRem m k) hk
    (adaptedColexRem_le hk)

/-- Concrete witness for `\C(31, 7)`: quotient `2`, remainder `4`, `31` edges, and clique
number `7`. -/
theorem adaptedColexGraph_31_7_witness :
    adaptedColexQuot 31 7 = 2 ∧ adaptedColexRem 31 7 = 4 ∧
      #(adaptedColex 31 7).edgeFinset = 31 ∧ (adaptedColex 31 7).cliqueNum = 7 := by
  have hq : adaptedColexQuot 31 7 = 2 := by decide
  have hr : adaptedColexRem 31 7 = 4 := by decide
  refine ⟨hq, hr, card_edgeFinset_adaptedColex (by decide) (by decide), ?_⟩
  exact cliqueNum_adaptedColex (by decide) (by decide)

end AdaptedColexGraph

/-! ### 3. Coincidence of `\C(m, k)` and `\C(m)` in the colex range -/

section ColexRangeCoincidence

private lemma adaptedColex_iso_colexGraph_params {m k : ℕ} (hk : 2 ≤ k)
    (h1 : (k - 1).choose 2 ≤ m) (h2 : m < (k + 1).choose 2) :
    (k - 1 ≤ colexCliqueOrder m) ∧
    (k - 1 + adaptedColexQuot m k ≤ colexCliqueOrder m + if colexRem m = 0 then 0 else 1) ∧
    (adaptedColexRem m k ≠ 0 →
      colexCliqueOrder m = k - 1 + adaptedColexQuot m k ∧ colexRem m = adaptedColexRem m k) ∧
    (∀ u : Fin (colexCliqueOrder m + if colexRem m = 0 then 0 else 1),
      ¬ u.val < k - 1 + adaptedColexQuot m k →
      adaptedColexRem m k ≠ 0 ∧ u.val = colexCliqueOrder m) ∧
    (∀ x : Fin (adaptedColexQuot m k),
      k - 1 + x.val < colexCliqueOrder m ∨
        (k - 1 + x.val = colexCliqueOrder m ∧ k - 1 ≤ colexRem m)) ∧
    (∀ x x' : Fin (adaptedColexQuot m k), x ≠ x' →
      ¬ (k - 1 + x.val < colexCliqueOrder m ∧ k - 1 + x'.val < colexCliqueOrder m) ∧
      ¬ (k - 1 + x.val = colexCliqueOrder m ∧ k - 1 + x'.val < colexRem m) ∧
      ¬ (k - 1 + x'.val = colexCliqueOrder m ∧ k - 1 + x.val < colexRem m)) ∧
    (∀ x : Fin (adaptedColexQuot m k), adaptedColexRem m k ≠ 0 →
      ¬ (k - 1 + x.val < colexRem m)) := by
  have hsub : k - 1 + 1 = k := by omega
  have hk_ch : k.choose 2 = (k - 1).choose 2 + (k - 1) := by
    rw [← hsub, choose_two_succ]; simp [hsub]
  have hk1_ch : (k + 1).choose 2 = k.choose 2 + k := choose_two_succ k
  have hr_le : (if colexRem m = 0 then 0 else 1) ≤ 1 := by split_ifs <;> omega
  by_cases hm_lt : m < k.choose 2
  · obtain ⟨hq0, hr_eq⟩ := adaptedColex_unique_decomp hk (by omega)
      (show m = (k - 1).choose 2 + 0 * (k - 1) + (m - (k - 1).choose 2) by omega)
    have hck := colexCliqueOrder_eq_of_bounds (by omega) h1 (by simpa [hsub] using hm_lt)
    have hcr := colexRem_eq_of_bounds (by omega) h1 (by simpa [hsub] using hm_lt)
    refine ⟨by omega, by omega, fun _ ↦ ⟨by omega, by omega⟩, fun u hu ↦ ?_,
      fun x ↦ False.elim (by have := x.isLt; omega),
      fun x _ _ ↦ False.elim (by have := x.isLt; omega),
      fun x _ ↦ False.elim (by have := x.isLt; omega)⟩
    have hu_lt := u.isLt
    have hne0 : colexRem m ≠ 0 := fun h0 ↦ by simp [hck, h0] at hu_lt; omega
    rw [hq0] at hu; omega
  · have hck := colexCliqueOrder_eq_of_bounds (by omega) (by omega) h2
    have hcr := colexRem_eq_of_bounds (by omega) (by omega) h2
    by_cases hm_top : m + 1 < (k + 1).choose 2
    · obtain ⟨hq1, hr_eq⟩ := adaptedColex_unique_decomp hk (by omega)
        (show m = (k - 1).choose 2 + 1 * (k - 1) + (m - k.choose 2) by omega)
      refine ⟨by omega, by omega, fun _ ↦ ⟨by omega, by omega⟩, fun u hu ↦ ?_,
        fun x ↦ Or.inl (by have := x.isLt; omega),
        fun x x' hne ↦ False.elim (hne (Fin.ext (by have := x.isLt; have := x'.isLt; omega))),
        fun x _ ↦ by have := x.isLt; omega⟩
      have hu_lt := u.isLt
      have hne0 : colexRem m ≠ 0 := fun h0 ↦ by simp [hck, h0] at hu_lt; omega
      rw [hq1] at hu; omega
    · obtain ⟨hq2, hr0⟩ := adaptedColex_unique_decomp hk (by omega)
        (show m = (k - 1).choose 2 + 2 * (k - 1) + 0 by omega)
      have h1r : (if colexRem m = 0 then 0 else 1) = 1 := by split_ifs <;> omega
      refine ⟨by omega, by rw [hq2, hck, h1r]; omega, fun hb0 ↦ False.elim (hb0 hr0),
        fun u hu ↦ ?_, fun x ↦ ?_, fun x x' hne ↦ ?_, fun _ hb0 ↦ False.elim (hb0 hr0)⟩
      · have hu_lt : u.val < k + 1 := lt_of_lt_of_eq u.isLt (by rw [hck, h1r])
        rw [hq2] at hu; omega
      · have := x.isLt
        rcases Nat.lt_or_eq_of_le (show x.val ≤ 1 by omega) with hx0 | hx1
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, by omega⟩
      · have := x.isLt; have := x'.isLt
        have hval : x.val ≠ x'.val := fun h ↦ hne (Fin.ext h)
        omega

/-- For `k ≥ 2` and `\binom{k-1}{2} ≤ m < \binom{k+1}{2}`, the adapted colex graph
`\C(m, k)` is isomorphic to the colex graph `\C(m)`. -/
theorem adaptedColex_iso_colexGraph {m k : ℕ} (hk : 2 ≤ k) (h1 : (k - 1).choose 2 ≤ m)
    (h2 : m < (k + 1).choose 2) : Nonempty (adaptedColex m k ≃g colexGraph m) := by
  obtain ⟨hk_le, ha_le, hb_eq, htail, h_clique, h_indep, h_extra⟩ :=
    adaptedColex_iso_colexGraph_params hk h1 h2
  let f : (Fin (k - 1) ⊕ Fin (adaptedColexQuot m k) ⊕
      Fin (if adaptedColexRem m k = 0 then 0 else 1)) →
      Fin (colexCliqueOrder m + if colexRem m = 0 then 0 else 1) := fun u ↦ match u with
    | .inl i => ⟨i.val, by omega⟩
    | .inr (.inl x) => ⟨k - 1 + x.val, by omega⟩
    | .inr (.inr y) => ⟨colexCliqueOrder m, by
        have hb0 : adaptedColexRem m k ≠ 0 := fun h0 ↦
          Fin.elim0 (by simpa [h0] using y)
        obtain ⟨_, hcr⟩ := hb_eq hb0
        have h1r : (if colexRem m = 0 then 0 else 1) = 1 := by split_ifs <;> omega
        omega⟩
  let g : Fin (colexCliqueOrder m + if colexRem m = 0 then 0 else 1) →
      (Fin (k - 1) ⊕ Fin (adaptedColexQuot m k) ⊕
        Fin (if adaptedColexRem m k = 0 then 0 else 1)) := fun u ↦
    if hu1 : u.val < k - 1 then .inl ⟨u.val, hu1⟩
    else if hu2 : u.val < k - 1 + adaptedColexQuot m k then
      .inr (.inl ⟨u.val - (k - 1), by omega⟩)
    else .inr (.inr ⟨0, by
      have hb0 := (htail u hu2).1
      split_ifs <;> omega⟩)
  refine ⟨{
    toFun := f
    invFun := g
    left_inv := fun u ↦ by
      rcases u with i | x | y
      · simp [f, g, i.isLt]
      · have hnot : ¬ k - 1 + x.val < k - 1 := by omega
        have hlt : k - 1 + x.val < k - 1 + adaptedColexQuot m k := by omega
        simp only [f, g, hnot, ↓reduceDIte, hlt]
        congr 2
        exact Fin.ext (Nat.add_sub_cancel_left (k - 1) x.val)
      · have hb0 : adaptedColexRem m k ≠ 0 := fun h0 ↦ Fin.elim0 (by simpa [h0] using y)
        obtain ⟨hck, _⟩ := hb_eq hb0
        have hnot1 : ¬ colexCliqueOrder m < k - 1 := by omega
        have hnot2 : ¬ colexCliqueOrder m < k - 1 + adaptedColexQuot m k := by omega
        have h1r : (if adaptedColexRem m k = 0 then 0 else 1) = 1 := by split_ifs <;> omega
        have hy_lt : y.val < 1 := lt_of_lt_of_eq y.isLt h1r
        simp only [f, g, hnot1, ↓reduceDIte, hnot2]
        congr 2
        exact Fin.ext (by dsimp; omega)
    right_inv := fun u ↦ by
      by_cases hu1 : u.val < k - 1
      · simp [f, g, hu1]
      · by_cases hu2 : u.val < k - 1 + adaptedColexQuot m k
        · simp only [f, g, hu1, ↓reduceDIte, hu2]
          exact Fin.ext (Nat.add_sub_cancel' (le_of_not_gt hu1))
        · have hueq := (htail u hu2).2
          simp only [f, g, hu1, ↓reduceDIte, hu2]
          exact Fin.ext hueq.symm
    map_rel_iff' := by
      have hadj_inl : ∀ (i : Fin (k - 1))
          (z : Fin (adaptedColexQuot m k) ⊕ Fin (if adaptedColexRem m k = 0 then 0 else 1)),
          (colexGraph m).Adj (f (.inl i)) (f (.inr z)) ↔
            (adaptedColex m k).Adj (.inl i) (.inr z) := by
        intro i z
        rcases z with x' | y'
        · simp only [f, adaptedColex, adaptedColexGraph_adj, colexGraph_adj]
          have hne : i.val ≠ k - 1 + x'.val := by omega
          have hi : i.val < colexCliqueOrder m := by omega
          rcases h_clique x' with h1' | ⟨h1', h2'⟩
          · simp [Fin.ext_iff, hne, hi, h1']
          · have hi' : i.val < colexRem m := by omega
            have hne' : i.val ≠ colexCliqueOrder m := by omega
            simp [Fin.ext_iff, hne', hi, h1', hi']
        · have hb0 : adaptedColexRem m k ≠ 0 := fun h0 ↦ Fin.elim0 (by simpa [h0] using y')
          obtain ⟨hck, hcr⟩ := hb_eq hb0
          simp only [f, adaptedColex, adaptedColexGraph_adj, colexGraph_adj]
          have hne : i.val ≠ colexCliqueOrder m := by omega
          have hi : i.val < colexCliqueOrder m := by omega
          simp [Fin.ext_iff, hne, hi, hcr]
      have hadj_inr : ∀ (x : Fin (adaptedColexQuot m k))
          (y' : Fin (if adaptedColexRem m k = 0 then 0 else 1)),
          (colexGraph m).Adj (f (.inr (.inl x))) (f (.inr (.inr y'))) ↔
            (adaptedColex m k).Adj (.inr (.inl x)) (.inr (.inr y')) := by
        intro x y'
        have hb0 : adaptedColexRem m k ≠ 0 := fun h0 ↦ Fin.elim0 (by simpa [h0] using y')
        obtain ⟨hck, hcr⟩ := hb_eq hb0
        have hnot := h_extra x hb0
        simp only [f, adaptedColex, adaptedColexGraph_adj, colexGraph_adj, iff_false]
        rintro ⟨_, h⟩
        rcases h with ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨_, h2'⟩ <;> omega
      intro u v
      rcases u with i | x | y <;> rcases v with j | x' | y'
      · simp only [f, adaptedColex, adaptedColexGraph_adj, colexGraph_adj]
        have hi : i.val < colexCliqueOrder m := by omega
        have hj : j.val < colexCliqueOrder m := by omega
        simp [Fin.ext_iff, hi, hj]
      · exact hadj_inl i (.inl x')
      · exact hadj_inl i (.inr y')
      · exact ((colexGraph m).adj_comm _ _).trans
          ((hadj_inl j (.inl x)).trans ((adaptedColex m k).adj_comm _ _))
      · simp only [f, adaptedColex, adaptedColexGraph_adj, colexGraph_adj, iff_false]
        rintro ⟨hne, h⟩
        have hxne : x ≠ x' := fun heq ↦ hne (by ext; simp [heq])
        obtain ⟨h1', h2', h3'⟩ := h_indep x x' hxne
        rcases h with h | h | h
        · exact h1' h
        · exact h2' h
        · exact h3' h
      · exact hadj_inr x y'
      · exact ((colexGraph m).adj_comm _ _).trans
          ((hadj_inl j (.inr y)).trans ((adaptedColex m k).adj_comm _ _))
      · exact ((colexGraph m).adj_comm _ _).trans
          ((hadj_inr x' y).trans ((adaptedColex m k).adj_comm _ _))
      · simp only [f, adaptedColex, adaptedColexGraph_adj, colexGraph_adj, iff_false]
        rintro ⟨hne, _⟩
        exact hne rfl
  }⟩

/-- Equality of degree-entropy sums `h(\C(m, k)) = h(\C(m))` for `k ≥ 2` and
`\binom{k-1}{2} ≤ m < \binom{k+1}{2}`. -/
theorem degreeEntropySum_adaptedColex_eq_colexGraph {m k : ℕ} (hk : 2 ≤ k)
    (h1 : (k - 1).choose 2 ≤ m) (h2 : m < (k + 1).choose 2) :
    degreeEntropySum (adaptedColex m k) = degreeEntropySum (colexGraph m) := by
  obtain ⟨e⟩ := adaptedColex_iso_colexGraph hk h1 h2
  exact degreeEntropySum_congr_iso e

end ColexRangeCoincidence

/-! ### 4. Calculus and convexity bounds for the large-clique comparison -/

section CalculusBounds

private lemma hasDerivAt_entropyTerm_const_add (a t : ℝ) (h : a + t ≠ 0) :
    HasDerivAt (fun z : ℝ ↦ entropyTerm (a + z)) (Real.log (a + t) + 1) t := by
  have hlin : HasDerivAt (fun z : ℝ ↦ a + z) 1 t := by
    simpa using (hasDerivAt_id t).const_add a
  have hderiv : HasDerivAt entropyTerm (Real.log (a + t) + 1) (a + t) := by
    have h0 := (hasDerivAt_id (a + t)).mul (Real.hasDerivAt_log h)
    have hval : 1 * Real.log (a + t) + (a + t) * (a + t)⁻¹ = Real.log (a + t) + 1 := by
      rw [one_mul, mul_inv_cancel₀ h]
    exact hval ▸ h0
  simpa only [Function.comp_def, mul_one] using hderiv.comp t hlin

private lemma exists_unit_diff_sub_eq {x y : ℝ} (hy : 0 ≤ y) (hyx : y < x) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      Real.log (x + c) - Real.log (y + c) =
        (entropyTerm (x + 1) - entropyTerm x) - (entropyTerm (y + 1) - entropyTerm y) := by
  let φ : ℝ → ℝ := fun t ↦ entropyTerm (x + t) - entropyTerm (y + t)
  have hcont : ContinuousOn φ (Set.Icc 0 1) :=
    ((Real.continuous_mul_log.comp (continuous_const.add continuous_id)).sub
      (Real.continuous_mul_log.comp (continuous_const.add continuous_id))).continuousOn
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt φ (Real.log (x + t) - Real.log (y + t)) t := fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    convert (hasDerivAt_entropyTerm_const_add x t (by linarith)).sub
      (hasDerivAt_entropyTerm_const_add y t (by linarith)) using 1
    ring
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope φ (fun t ↦ Real.log (x + t) - Real.log (y + t))
      zero_lt_one hcont hderiv
  refine ⟨c, hc, ?_⟩
  have hφ : (φ 1 - φ 0) / (1 - 0) =
      (entropyTerm (x + 1) - entropyTerm x) - (entropyTerm (y + 1) - entropyTerm y) := by
    simp only [φ, add_zero, sub_zero, div_one]
    ring
  linarith

/-- For real `0 ≤ y < x`, the unit-step difference `(f(x + 1) - f(x)) - (f(y + 1) - f(y))`
strictly exceeds `\log((x + 1) / (y + 1))`. -/
theorem entropyTerm_unit_diff_sub_gt_log {x y : ℝ} (hy : 0 ≤ y) (hyx : y < x) :
    Real.log ((x + 1) / (y + 1)) <
      (entropyTerm (x + 1) - entropyTerm x) - (entropyTerm (y + 1) - entropyTerm y) := by
  obtain ⟨c, ⟨hc0, hc1⟩, hc_eq⟩ := exists_unit_diff_sub_eq hy hyx
  have hdiv_lt : (x + 1) / (y + 1) < (x + c) / (y + c) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hlog_lt : Real.log ((x + 1) / (y + 1)) < Real.log ((x + c) / (y + c)) :=
    Real.log_lt_log (div_pos (by linarith) (by linarith)) hdiv_lt
  rw [Real.log_div (by linarith : x + c ≠ 0) (by linarith : y + c ≠ 0)] at hlog_lt
  linarith

/-- For real `0 < y < x`, the unit-step difference `(f(x + 1) - f(x)) - (f(y + 1) - f(y))`
is strictly less than `\log(x / y)`. -/
theorem entropyTerm_unit_diff_sub_lt_log {x y : ℝ} (hy : 0 < y) (hyx : y < x) :
    (entropyTerm (x + 1) - entropyTerm x) - (entropyTerm (y + 1) - entropyTerm y) <
      Real.log (x / y) := by
  obtain ⟨c, ⟨hc0, _⟩, hc_eq⟩ := exists_unit_diff_sub_eq hy.le hyx
  have hdiv_lt : (x + c) / (y + c) < x / y := by
    rw [div_lt_div_iff₀ (by linarith) hy]
    nlinarith
  have hlog_lt : Real.log ((x + c) / (y + c)) < Real.log (x / y) :=
    Real.log_lt_log (div_pos (by linarith) (by linarith)) hdiv_lt
  rw [Real.log_div (by linarith : x + c ≠ 0) (by linarith : y + c ≠ 0)] at hlog_lt
  linarith

private lemma entropyTerm_mul_pos {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    entropyTerm (r * x) = r * entropyTerm x + x * entropyTerm r := by
  simp only [entropyTerm_apply]
  rw [Real.log_mul hr.ne' hx.ne']
  ring

private lemma entropyTerm_scaled_step_eq {p q u : ℝ} (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) :
    p * (entropyTerm ((q / p) * u + q) - entropyTerm ((q / p) * u)) + q * entropyTerm p =
      q * (entropyTerm (u + p) - entropyTerm u) + p * entropyTerm q := by
  set r : ℝ := q / p
  have hr : 0 < r := div_pos hq hp
  have hpr : p * r = q := mul_div_cancel₀ q hp.ne'
  have hruq : r * u + q = r * (u + p) := by rw [mul_add, mul_comm r p, hpr]
  rw [hruq, entropyTerm_mul_pos hr (by linarith), entropyTerm_mul_pos hr hu]
  simp only [entropyTerm_apply]
  rw [Real.log_div hq.ne' hp.ne']
  calc p * (r * ((u + p) * Real.log (u + p)) + (u + p) * (r * (Real.log q - Real.log p)) -
          (r * (u * Real.log u) + u * (r * (Real.log q - Real.log p)))) +
        q * (p * Real.log p)
      = (p * r) * ((u + p) * Real.log (u + p) - u * Real.log u) +
          (p * r) * p * (Real.log q - Real.log p) + q * p * Real.log p := by ring
    _ = q * ((u + p) * Real.log (u + p) - u * Real.log u) + p * (q * Real.log q) := by
          rw [hpr]; ring

/-- Scaling comparison inequality for `entropyTerm`: for `0 < p, q, u, v` with
`v ≤ (q / p) * u`, `p * (f(v + q) - f(v)) + q * f(p) ≤ q * (f(u + p) - f(u)) + p * f(q)`. -/
theorem entropyTerm_scaled_step_le {p q u v : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hu : 0 < u) (hv : 0 < v) (hvu : v ≤ (q / p) * u) :
    p * (entropyTerm (v + q) - entropyTerm v) + q * entropyTerm p ≤
      q * (entropyTerm (u + p) - entropyTerm u) + p * entropyTerm q := by
  have hmono := (strictMonoOn_entropyTerm_add hq).monotoneOn hv.le
    (mul_nonneg (div_nonneg hq.le hp.le) hu.le) hvu
  have hid := entropyTerm_scaled_step_eq hp hq hu
  nlinarith

/-- Strict scaling comparison inequality for `entropyTerm`: for `0 < p, q, u, v` with
`v < (q / p) * u`, `p * (f(v + q) - f(v)) + q * f(p) < q * (f(u + p) - f(u)) + p * f(q)`. -/
theorem entropyTerm_scaled_step_lt {p q u v : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hu : 0 < u) (hv : 0 < v) (hvu : v < (q / p) * u) :
    p * (entropyTerm (v + q) - entropyTerm v) + q * entropyTerm p <
      q * (entropyTerm (u + p) - entropyTerm u) + p * entropyTerm q := by
  have hlt := strictMonoOn_entropyTerm_add hq hv.le
    (mul_nonneg (div_nonneg hq.le hp.le) hu.le) hvu
  have hid := entropyTerm_scaled_step_eq hp hq hu
  nlinarith

private lemma entropyTerm_unit_diff_gap_strictAnti {a x₁ x₂ : ℝ} (ha : 0 < a)
    (hx₁ : a ≤ x₁) (hx : x₁ < x₂) :
    (entropyTerm (x₂ + 1) - entropyTerm x₂) -
        (entropyTerm (x₂ + 1 - a) - entropyTerm (x₂ - a)) <
      (entropyTerm (x₁ + 1) - entropyTerm x₁) -
        (entropyTerm (x₁ + 1 - a) - entropyTerm (x₁ - a)) := by
  let ψ : ℝ → ℝ := fun t ↦
    (entropyTerm (x₁ + t) - entropyTerm (x₁ - a + t)) -
      (entropyTerm (x₂ + t) - entropyTerm (x₂ - a + t))
  have hcont : ContinuousOn ψ (Set.Icc 0 1) := by
    have h1 := Real.continuous_mul_log.comp
      (continuous_const.add continuous_id : Continuous (fun t : ℝ ↦ x₁ + t))
    have h2 := Real.continuous_mul_log.comp
      (continuous_const.add continuous_id : Continuous (fun t : ℝ ↦ x₁ - a + t))
    have h3 := Real.continuous_mul_log.comp
      (continuous_const.add continuous_id : Continuous (fun t : ℝ ↦ x₂ + t))
    have h4 := Real.continuous_mul_log.comp
      (continuous_const.add continuous_id : Continuous (fun t : ℝ ↦ x₂ - a + t))
    exact ((h1.sub h2).sub (h3.sub h4)).continuousOn
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt ψ ((Real.log (x₁ + t) - Real.log (x₁ - a + t)) -
        (Real.log (x₂ + t) - Real.log (x₂ - a + t))) t := fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    convert ((hasDerivAt_entropyTerm_const_add x₁ t (by linarith [ha, hx₁, ht0])).sub
      (hasDerivAt_entropyTerm_const_add (x₁ - a) t (by linarith [hx₁, ht0]))).sub
      ((hasDerivAt_entropyTerm_const_add x₂ t (by linarith [ha, hx₁, hx, ht0])).sub
        (hasDerivAt_entropyTerm_const_add (x₂ - a) t (by linarith [hx₁, hx, ht0]))) using 1
    ring
  obtain ⟨c, ⟨hc0, _⟩, hslope⟩ :=
    exists_hasDerivAt_eq_slope ψ
      (fun t ↦ (Real.log (x₁ + t) - Real.log (x₁ - a + t)) -
        (Real.log (x₂ + t) - Real.log (x₂ - a + t)))
      zero_lt_one hcont hderiv
  have hdiv_lt : (x₂ + c) / (x₂ - a + c) < (x₁ + c) / (x₁ - a + c) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hlog_lt : Real.log ((x₂ + c) / (x₂ - a + c)) < Real.log ((x₁ + c) / (x₁ - a + c)) :=
    Real.log_lt_log (div_pos (by linarith) (by linarith)) hdiv_lt
  rw [Real.log_div (by linarith : x₂ + c ≠ 0) (by linarith : x₂ - a + c ≠ 0),
    Real.log_div (by linarith : x₁ + c ≠ 0) (by linarith : x₁ - a + c ≠ 0)] at hlog_lt
  have hψ : (ψ 1 - ψ 0) / (1 - 0) =
      ((entropyTerm (x₁ + 1) - entropyTerm x₁) -
        (entropyTerm (x₁ + 1 - a) - entropyTerm (x₁ - a))) -
      ((entropyTerm (x₂ + 1) - entropyTerm x₂) -
        (entropyTerm (x₂ + 1 - a) - entropyTerm (x₂ - a))) := by
    simp only [ψ, add_zero, sub_zero, div_one]
    ring_nf
  linarith

private lemma nat_cast_sub_eq {p q r : ℕ} (hpq : q ≤ p) (h : p - q = r) :
    ((p : ℕ) : ℝ) - (q : ℝ) = ((r : ℕ) : ℝ) := by
  rw [← Nat.cast_sub hpq, h]

private lemma nat_cast_add_eq {p r : ℕ} (h : p + 1 = r) :
    ((p : ℕ) : ℝ) + 1 = ((r : ℕ) : ℝ) := by
  rw [← Nat.cast_one, ← Nat.cast_add, h]

/-- Strict telescoping inequality for `entropyTerm` when `k ≥ 3` and `0 < a ≤ k - 2`. -/
theorem entropyTerm_telescoping_ineq_strict {k a : ℕ} (hk : 3 ≤ k) (ha_pos : 0 < a)
    (ha : a ≤ k - 2) :
    (a : ℝ) * (entropyTerm ((k + a - 1 : ℕ) : ℝ) - entropyTerm ((k + a - 2 : ℕ) : ℝ) -
        entropyTerm ((k - 1 : ℕ) : ℝ) + entropyTerm ((k - 2 : ℕ) : ℝ)) <
      entropyTerm ((k - 2 + a : ℕ) : ℝ) + entropyTerm ((k - 2 - a : ℕ) : ℝ) -
        2 * entropyTerm ((k - 2 : ℕ) : ℝ) := by
  let lhs : ℝ :=
    entropyTerm ((k + a - 1 : ℕ) : ℝ) - entropyTerm ((k + a - 2 : ℕ) : ℝ) -
      entropyTerm ((k - 1 : ℕ) : ℝ) + entropyTerm ((k - 2 : ℕ) : ℝ)
  let F₁ : ℕ → ℝ := fun i ↦ entropyTerm ((k - 2 + i : ℕ) : ℝ)
  let F₂ : ℕ → ℝ := fun i ↦ entropyTerm ((k - 2 - a + i : ℕ) : ℝ)
  have hterm : ∀ i ∈ Finset.range a, lhs < (F₁ (i + 1) - F₁ i) - (F₂ (i + 1) - F₂ i) := by
    intro i hi
    have hi_lt : i < a := Finset.mem_range.mp hi
    have hgap := entropyTerm_unit_diff_gap_strictAnti (Nat.cast_pos.mpr ha_pos)
      (Nat.cast_le.mpr (by omega : a ≤ k - 2 + i))
      (Nat.cast_lt.mpr (by omega : k - 2 + i < k + a - 2))
    rw [nat_cast_add_eq (by omega : k - 2 + i + 1 = k - 2 + (i + 1)),
      nat_cast_sub_eq (by omega) (by omega : k - 2 + i - a = k - 2 - a + i),
      nat_cast_sub_eq (by omega) (by omega : k - 2 + (i + 1) - a = k - 2 - a + (i + 1)),
      nat_cast_add_eq (by omega : k + a - 2 + 1 = k + a - 1),
      nat_cast_sub_eq (by omega) (by omega : k + a - 2 - a = k - 2),
      nat_cast_sub_eq (by omega) (by omega : k + a - 1 - a = k - 1)] at hgap
    change lhs < (F₁ (i + 1) - F₁ i) - (F₂ (i + 1) - F₂ i)
    linarith
  have hsum := Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr ha_pos⟩ hterm
  have hsum_lhs : (∑ _i ∈ Finset.range a, lhs) = (a : ℝ) * lhs := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsum1 : ∑ i ∈ Finset.range a, (F₁ (i + 1) - F₁ i) = F₁ a - F₁ 0 :=
    Finset.sum_range_sub F₁ a
  have hsum2 : ∑ i ∈ Finset.range a, (F₂ (i + 1) - F₂ i) = F₂ a - F₂ 0 :=
    Finset.sum_range_sub F₂ a
  have hf2a : F₂ a = entropyTerm ((k - 2 : ℕ) : ℝ) := by
    dsimp [F₂]
    rw [Nat.sub_add_cancel ha]
  have hf10 : F₁ 0 = entropyTerm ((k - 2 : ℕ) : ℝ) := by
    dsimp [F₁]
  rw [hsum_lhs, Finset.sum_sub_distrib, hsum1, hsum2, hf2a, hf10] at hsum
  dsimp [F₁, F₂] at hsum
  have hrhs : entropyTerm ((k - 2 + a : ℕ) : ℝ) - entropyTerm ((k - 2 : ℕ) : ℝ) -
      (entropyTerm ((k - 2 : ℕ) : ℝ) - entropyTerm ((k - 2 - a : ℕ) : ℝ)) =
      entropyTerm ((k - 2 + a : ℕ) : ℝ) + entropyTerm ((k - 2 - a : ℕ) : ℝ) -
        2 * entropyTerm ((k - 2 : ℕ) : ℝ) := by
    ring
  exact lt_of_lt_of_eq hsum hrhs

/-- Non-strict telescoping inequality for `entropyTerm` when `k ≥ 3` and `a ≤ k - 2`. -/
theorem entropyTerm_telescoping_ineq {k a : ℕ} (hk : 3 ≤ k) (ha : a ≤ k - 2) :
    (a : ℝ) * (entropyTerm ((k + a - 1 : ℕ) : ℝ) - entropyTerm ((k + a - 2 : ℕ) : ℝ) -
        entropyTerm ((k - 1 : ℕ) : ℝ) + entropyTerm ((k - 2 : ℕ) : ℝ)) ≤
      entropyTerm ((k - 2 + a : ℕ) : ℝ) + entropyTerm ((k - 2 - a : ℕ) : ℝ) -
        2 * entropyTerm ((k - 2 : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · have h0 : (0 : ℝ) = entropyTerm ((k - 2 : ℕ) : ℝ) + entropyTerm ((k - 2 : ℕ) : ℝ) -
        2 * entropyTerm ((k - 2 : ℕ) : ℝ) := by
      ring
    simp only [CharP.cast_eq_zero, zero_mul, add_zero, Nat.sub_zero]
    exact h0.le
  · exact (entropyTerm_telescoping_ineq_strict hk ha_pos ha).le

/-- Ratio bound `(k - 2) / (k - 3) ≤ b / b'` for integers `k ≥ 4` and `1 ≤ b' < b ≤ k - 2`. -/
theorem nat_div_ge_of_lt_le {k b b' : ℕ} (hk : 4 ≤ k) (hb' : 1 ≤ b') (hbb' : b' < b)
    (hb : b ≤ k - 2) : ((k - 2 : ℕ) : ℝ) / ((k - 3 : ℕ) : ℝ) ≤ (b : ℝ) / (b' : ℝ) := by
  have hk3 : (0 : ℝ) < ((k - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb'_pos : (0 : ℝ) < (b' : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ hk3 hb'_pos]
  have hmul : (k - 2) * b' ≤ b * (k - 3) := by
    have h1 : (k - 2) * b' = (k - 3) * b' + b' := by
      zify [show 2 ≤ k by omega, show 3 ≤ k by omega]; ring
    have h2 : (b' + 1) * (k - 3) ≤ b * (k - 3) := Nat.mul_le_mul_right (k - 3) hbb'
    have h3 : (b' + 1) * (k - 3) = (k - 3) * b' + (k - 3) := by ring
    omega
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr hmul

/-- Ratio bound `(k - 1) / (k - 2) < (k - 2) / (k - 3)` for integers `k ≥ 4`. -/
theorem nat_succ_div_lt_self_div {k : ℕ} (hk : 4 ≤ k) :
    ((k - 1 : ℕ) : ℝ) / ((k - 2 : ℕ) : ℝ) < ((k - 2 : ℕ) : ℝ) / ((k - 3 : ℕ) : ℝ) := by
  have hk2 : (0 : ℝ) < ((k - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk3 : (0 : ℝ) < ((k - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_lt_div_iff₀ hk2 hk3]
  have hmul : (k - 1) * (k - 3) < (k - 2) * (k - 2) := by
    zify [show 1 ≤ k by omega, show 2 ≤ k by omega, show 3 ≤ k by omega]
    nlinarith [show (0 : ℤ) ≤ k by omega]
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  exact Nat.cast_lt.mpr hmul

end CalculusBounds

end Papers.arxiv_2204_08251
