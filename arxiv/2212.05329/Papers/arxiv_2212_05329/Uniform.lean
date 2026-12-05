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
# Uniform Unicyclic Pendant Graph Labeling and Strength

This module formalizes the uniform unicyclic pendant graph super edge-magic total labeling and
Corollary 4.1 (`\label{lem:uni_coro}`, together with the base labeling `f'` from Section 2) from
Nayana Shibu Deepthi, *Super edge-magic total strength of some unicyclic graphs*,
`arXiv:2212.05329` (`main.tex`, lines 142–145 and 293–326). All
results are proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2212_05329`:

* `Papers.arxiv_2212_05329.uniformUnicyclicVertexLabeling`,
  `Papers.arxiv_2212_05329.uniformUnicyclicVertexLabeling_def`,
  `Papers.arxiv_2212_05329.uniformUnicyclicVertexLabeling_inl`,
  `Papers.arxiv_2212_05329.uniformUnicyclicVertexLabeling_inr`:
  explicit vertex labeling of `unicyclicPendantGraph n (fun _ ↦ k)` on `{1, ..., n * (k + 1)}`.
* `Papers.arxiv_2212_05329.bijOn_uniformUnicyclicVertexLabeling`,
  `Papers.arxiv_2212_05329.bijOn_edgeVertexSum_uniformUnicyclicVertexLabeling`,
  `Papers.arxiv_2212_05329.isGreatest_edgeVertexSum_uniformUnicyclicVertexLabeling`:
  vertex bijection, consecutive edge vertex-sum bijection onto
  `[(n + 3) / 2, (n + 3) / 2 + n * (k + 1))`, and maximum edge vertex sum.
* `Papers.arxiv_2212_05329.uniformUnicyclicLabeling`,
  `Papers.arxiv_2212_05329.uniformUnicyclicLabeling_def`,
  `Papers.arxiv_2212_05329.uniformUnicyclicLabeling_inl`,
  `Papers.arxiv_2212_05329.isSuperEdgeMagicTotalWith_uniformUnicyclicLabeling`:
  super edge-magic total extension with magic constant `2 * n * (k + 1) + (n + 3) / 2`.
* `Papers.arxiv_2212_05329.superEdgeMagicTotalStrength_unicyclicPendantGraph_const`:
  exact super edge-magic total strength `sm(G(n; k, ..., k)) = 2 * n * (k + 1) + (n + 3) / 2`.

## Source correspondence

Corresponds to `main.tex`, Section 1, Corollary
`\label{lem:uni_coro}` (lines 142–145) and the `c = 0` base labeling `f'` in Section 2
(lines 293–326):
`Papers.arxiv_2212_05329.uniformUnicyclicVertexLabeling`,
`Papers.arxiv_2212_05329.bijOn_edgeVertexSum_uniformUnicyclicVertexLabeling`,
`Papers.arxiv_2212_05329.isGreatest_edgeVertexSum_uniformUnicyclicVertexLabeling`,
`Papers.arxiv_2212_05329.uniformUnicyclicLabeling`,
`Papers.arxiv_2212_05329.isSuperEdgeMagicTotalWith_uniformUnicyclicLabeling`, and
`Papers.arxiv_2212_05329.superEdgeMagicTotalStrength_unicyclicPendantGraph_const`.
-/

public section

namespace Papers.arxiv_2212_05329

open SimpleGraph

/-! ### Uniform Pendant Corollary -/

section UniformCorollary

private lemma bijOn_of_mapsTo_of_surjOn {α : Type*} [Fintype α] {f : α → ℕ} {S : Finset ℕ}
    (hcard : Fintype.card α = S.card)
    (hmaps : ∀ x : α, f x ∈ S)
    (hsurj : ∀ m ∈ S, ∃ x : α, f x = m) :
    Set.BijOn f Set.univ (S : Set ℕ) := by
  have himg : Finset.univ.image f = S := by
    refine Finset.Subset.antisymm ?_ ?_
    · intro m hm
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hm
      exact hmaps x
    · intro m hm
      obtain ⟨x, hx⟩ := hsurj m hm
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩
  have hinj : Set.InjOn f (Finset.univ : Finset α) := by
    refine Finset.card_image_iff.mp ?_
    rw [himg, Finset.card_univ, hcard]
  exact ⟨fun x _ ↦ hmaps x, fun x₁ _ x₂ _ h ↦ hinj (Finset.mem_univ x₁) (Finset.mem_univ x₂) h,
    fun m hm ↦ let ⟨x, hx⟩ := hsurj m hm; ⟨x, Set.mem_univ x, hx⟩⟩

private lemma two_mul_sum_fin_val (n : ℕ) : 2 * ∑ j : Fin n, j.1 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_add, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

/-- Base vertex labeling of the uniform unicyclic graph `G(n; k, ..., k)`, assigning `1, ..., n`
to the cycle and `n + 1, ..., n * (k + 1)` to the pendant vertices. -/
def uniformUnicyclicVertexLabeling (n k : ℕ) : (Fin n ⊕ Σ _ : Fin n, Fin k) → ℕ
  | Sum.inl i => if Even i.1 then i.1 / 2 + 1 else (n + i.1) / 2 + 1
  | Sum.inr ⟨i, j⟩ =>
    if i.1 < n - 1 then n * (k + 1) - (n - 1) * j.1 - i.1 else n + j.1 + 1

lemma uniformUnicyclicVertexLabeling_def (n k : ℕ) :
    uniformUnicyclicVertexLabeling n k = fun
      | Sum.inl i => if Even i.1 then i.1 / 2 + 1 else (n + i.1) / 2 + 1
      | Sum.inr ⟨i, j⟩ =>
        if i.1 < n - 1 then n * (k + 1) - (n - 1) * j.1 - i.1 else n + j.1 + 1 := by
  funext x; rcases x with i | ⟨i, j⟩ <;> simp only [uniformUnicyclicVertexLabeling]

@[simp]
lemma uniformUnicyclicVertexLabeling_inl (n k : ℕ) (i : Fin n) :
    uniformUnicyclicVertexLabeling n k (Sum.inl i) =
      if Even i.1 then i.1 / 2 + 1 else (n + i.1) / 2 + 1 := by
  simp only [uniformUnicyclicVertexLabeling]

@[simp]
lemma uniformUnicyclicVertexLabeling_inr (n k : ℕ) (p : Σ _ : Fin n, Fin k) :
    uniformUnicyclicVertexLabeling n k (Sum.inr p) =
      if p.1.1 < n - 1 then n * (k + 1) - (n - 1) * p.2.1 - p.1.1 else n + p.2.1 + 1 := by
  simp only [uniformUnicyclicVertexLabeling]

/-- For odd `n ≥ 3`, `uniformUnicyclicVertexLabeling n k` bijects the vertex set of
`unicyclicPendantGraph n (fun _ ↦ k)` onto `Set.Icc 1 (n * (k + 1))`. -/
theorem bijOn_uniformUnicyclicVertexLabeling {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (k : ℕ) :
    Set.BijOn (uniformUnicyclicVertexLabeling n k) Set.univ (Set.Icc 1 (n * (k + 1))) := by
  obtain ⟨s, rfl⟩ := hodd
  have hs : 1 ≤ s := by omega
  have hle_nk : 2 * s + 1 ≤ (2 * s + 1) * (k + 1) := by nlinarith
  rw [← Finset.coe_Icc]
  refine bijOn_of_mapsTo_of_surjOn ?_ ?_ ?_
  · rw [card_vertex_unicyclicPendantGraph, Nat.card_Icc]; simp; ring
  · rintro (i | ⟨i, j⟩)
    · rw [Finset.mem_Icc, uniformUnicyclicVertexLabeling_inl]
      have hi_lt := i.isLt
      by_cases hi : Even i.1
      · obtain ⟨r, hr⟩ := hi; rw [ite_eq_left ⟨r, hr⟩]; omega
      · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hi; rw [ite_eq_right hi]; omega
    · rw [Finset.mem_Icc, uniformUnicyclicVertexLabeling_inr]
      dsimp only
      have hi_lt := i.isLt; have hj_lt := j.isLt
      by_cases hi : i.1 < 2 * s + 1 - 1
      · rw [ite_eq_left hi, show 2 * s + 1 - 1 = 2 * s by omega]
        have hmul : 2 * s * (j.1 + 1) ≤ 2 * s * k := Nat.mul_le_mul_left _ (by omega)
        have hmul' : 2 * s * j.1 + 2 * s = 2 * s * (j.1 + 1) := by ring
        have htot : (2 * s + 1) * (k + 1) = 2 * s * k + (2 * s + 1 + k) := by ring
        omega
      · rw [ite_eq_right hi]
        have hle : 2 * s + 1 + k ≤ (2 * s + 1) * (k + 1) := by nlinarith
        omega
  · intro x hx; rw [Finset.mem_Icc] at hx
    by_cases hx1 : x ≤ s + 1
    · let i : Fin (2 * s + 1) := ⟨2 * (x - 1), by omega⟩
      refine ⟨Sum.inl i, ?_⟩
      rw [uniformUnicyclicVertexLabeling_inl, ite_eq_left ⟨x - 1, by simp [i]; ring⟩]
      simp only [i]; omega
    · by_cases hx2 : x ≤ 2 * s + 1
      · let i : Fin (2 * s + 1) := ⟨2 * (x - (s + 2)) + 1, by omega⟩
        refine ⟨Sum.inl i, ?_⟩
        rw [uniformUnicyclicVertexLabeling_inl,
          ite_eq_right (Nat.not_even_iff_odd.mpr ⟨x - (s + 2), rfl⟩)]
        simp only [i]; omega
      · by_cases hx3 : x ≤ 2 * s + 1 + k
        · let i : Fin (2 * s + 1) := ⟨2 * s, by omega⟩
          let j : Fin k := ⟨x - (2 * s + 2), by omega⟩
          refine ⟨Sum.inr ⟨i, j⟩, ?_⟩
          rw [uniformUnicyclicVertexLabeling_inr]
          dsimp only
          rw [ite_eq_right (by dsimp only [i]; omega)]
          simp only [j]; omega
        · let t := (2 * s + 1) * (k + 1) - x
          have htot : (2 * s + 1) * (k + 1) = 2 * s * k + (2 * s + 1 + k) := by ring
          have ht_lt : t < 2 * s * k := by omega
          have hj_lt : t / (2 * s) < k := Nat.div_lt_of_lt_mul ht_lt
          have hi_lt : t % (2 * s) < 2 * s := Nat.mod_lt t (by omega)
          let i : Fin (2 * s + 1) := ⟨t % (2 * s), by omega⟩
          let j : Fin k := ⟨t / (2 * s), hj_lt⟩
          refine ⟨Sum.inr ⟨i, j⟩, ?_⟩
          rw [uniformUnicyclicVertexLabeling_inr]
          dsimp only
          rw [ite_eq_left (by dsimp only [i]; omega), show 2 * s + 1 - 1 = 2 * s by omega]
          have hdivmod : 2 * s * (t / (2 * s)) + t % (2 * s) = t := Nat.div_add_mod t (2 * s)
          simp only [i, j]; omega

private lemma uniform_edge_inl_last {s : ℕ} (hs : 1 ≤ s) (k : ℕ) (i : Fin (2 * s + 1))
    (hi : i.1 = 2 * s) :
    edgeVertexSum (uniformUnicyclicVertexLabeling (2 * s + 1) k)
        (unicyclicEdgeEquiv (by omega : 3 ≤ 2 * s + 1) (fun _ ↦ k) (Sum.inl i)).1 =
      s + 2 := by
  have hi_even : Even i.1 := ⟨s, by omega⟩
  have hi1_val : (i + 1).1 = 0 := by simp [Fin.val_add, hi]
  have hi1_even : Even (i + 1).1 := ⟨0, by omega⟩
  rw [edgeVertexSum_unicyclicEdgeEquiv_inl, uniformUnicyclicVertexLabeling_inl,
    uniformUnicyclicVertexLabeling_inl, ite_eq_left hi_even, ite_eq_left hi1_even, hi, hi1_val]
  omega

private lemma uniform_edge_inl_lt {s : ℕ} (hs : 1 ≤ s) (k : ℕ) (i : Fin (2 * s + 1))
    (hi : i.1 < 2 * s) :
    edgeVertexSum (uniformUnicyclicVertexLabeling (2 * s + 1) k)
        (unicyclicEdgeEquiv (by omega : 3 ≤ 2 * s + 1) (fun _ ↦ k) (Sum.inl i)).1 =
      s + 2 + (i.1 + 1) := by
  have hi1_val : (i + 1).1 = i.1 + 1 := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * s + 1),
      Nat.mod_eq_of_lt (by omega)]
  rw [edgeVertexSum_unicyclicEdgeEquiv_inl, uniformUnicyclicVertexLabeling_inl,
    uniformUnicyclicVertexLabeling_inl, hi1_val]
  by_cases he : Even i.1
  · obtain ⟨r, hir⟩ := he
    have ho : ¬Even (i.1 + 1) := Nat.not_even_iff_odd.mpr ⟨r, by omega⟩
    rw [ite_eq_left ⟨r, hir⟩, ite_eq_right ho]; omega
  · obtain ⟨r, hir⟩ := Nat.not_even_iff_odd.mp he
    have he1 : Even (i.1 + 1) := ⟨r + 1, by omega⟩
    rw [ite_eq_right he, ite_eq_left he1]; omega

private lemma uniform_edge_inr_last {s : ℕ} (hs : 1 ≤ s) (k : ℕ) (i : Fin (2 * s + 1))
    (j : Fin k) (hi : i.1 = 2 * s) :
    edgeVertexSum (uniformUnicyclicVertexLabeling (2 * s + 1) k)
        (unicyclicEdgeEquiv (by omega : 3 ≤ 2 * s + 1) (fun _ ↦ k) (Sum.inr ⟨i, j⟩)).1 =
      3 * s + 3 + j.1 := by
  have hi_even : Even i.1 := ⟨s, by omega⟩
  rw [edgeVertexSum_unicyclicEdgeEquiv_inr, uniformUnicyclicVertexLabeling_inl,
    uniformUnicyclicVertexLabeling_inr]
  dsimp only
  rw [ite_eq_left hi_even, ite_eq_right (show ¬(i.1 < 2 * s + 1 - 1) by omega), hi]
  omega

private def uniformIdx (s i : ℕ) : ℕ :=
  if Even i then s - 1 - i / 2 else 2 * s - 1 - i / 2

private lemma uniformIdx_lt {s i : ℕ} (hi : i < 2 * s) : uniformIdx s i < 2 * s := by
  unfold uniformIdx
  by_cases he : Even i
  · rw [ite_eq_left he]; omega
  · rw [ite_eq_right he]; omega

private lemma uniformIdx_surj {s t : ℕ} (ht : t < 2 * s) :
    ∃ i < 2 * s, uniformIdx s i = t := by
  by_cases hts : t < s
  · refine ⟨2 * (s - 1 - t), by omega, ?_⟩
    unfold uniformIdx; rw [ite_eq_left ⟨s - 1 - t, by ring⟩]; omega
  · refine ⟨2 * (2 * s - 1 - t) + 1, by omega, ?_⟩
    unfold uniformIdx; rw [ite_eq_right (Nat.not_even_iff_odd.mpr ⟨2 * s - 1 - t, rfl⟩)]; omega

private lemma uniform_edge_inr_lt {s k : ℕ} (hs : 1 ≤ s) (i : Fin (2 * s + 1)) (j : Fin k)
    (hi : i.1 < 2 * s) :
    edgeVertexSum (uniformUnicyclicVertexLabeling (2 * s + 1) k)
        (unicyclicEdgeEquiv (by omega : 3 ≤ 2 * s + 1) (fun _ ↦ k) (Sum.inr ⟨i, j⟩)).1 =
      3 * s + 3 + k + 2 * s * (k - 1 - j.1) + uniformIdx s i.1 := by
  have hj := j.isLt
  have hmul : 2 * s * j.1 + i.1 < 2 * s * k := by nlinarith
  have htot : (2 * s + 1) * (k + 1) = 2 * s * k + (2 * s + 1 + k) := by ring
  have hmul_id : 2 * s * (k - 1 - j.1) + 2 * s * j.1 = 2 * s * (k - 1) := by
    rw [← mul_add, show k - 1 - j.1 + j.1 = k - 1 by omega]
  have hbase : 3 * s + 3 + k + 2 * s * (k - 1) = 2 * s * k + s + k + 3 := by
    cases k with
    | zero => exact Fin.elim0 j
    | succ k' => simp only [Nat.add_sub_cancel]; ring
  have hsub : (2 * s + 1) * (k + 1) - (2 * s) * j.1 - i.1 + (2 * s * j.1 + i.1) =
      (2 * s + 1) * (k + 1) := by omega
  rw [edgeVertexSum_unicyclicEdgeEquiv_inr, uniformUnicyclicVertexLabeling_inl,
    uniformUnicyclicVertexLabeling_inr, ite_eq_left (show i.1 < 2 * s + 1 - 1 by omega),
    show 2 * s + 1 - 1 = 2 * s by omega]
  apply Nat.add_right_cancel (m := 2 * s * j.1 + i.1)
  by_cases he : Even i.1
  · obtain ⟨r, hir⟩ := he
    have hi_eq : i.1 = 2 * (i.1 / 2) := by omega
    rw [ite_eq_left ⟨r, hir⟩]; unfold uniformIdx; rw [ite_eq_left ⟨r, hir⟩]
    have hlhs : (i.1 / 2 + 1 + ((2 * s + 1) * (k + 1) - 2 * s * j.1 - i.1)) +
        (2 * s * j.1 + i.1) = i.1 / 2 + 1 + (2 * s + 1) * (k + 1) := by omega
    have hrhs : (3 * s + 3 + k + 2 * s * (k - 1 - j.1) + (s - 1 - i.1 / 2)) +
        (2 * s * j.1 + i.1) =
        (3 * s + 3 + k + 2 * s * (k - 1)) + (s - 1 - i.1 / 2) + i.1 := by
      linarith
    rw [hlhs, hrhs, hbase, htot]
    omega
  · obtain ⟨r, hir⟩ := Nat.not_even_iff_odd.mp he
    have hi_odd : (2 * s + 1 + i.1) / 2 = s + 1 + i.1 / 2 := by omega
    have hi_eq : i.1 = 2 * (i.1 / 2) + 1 := by omega
    rw [ite_eq_right he]; unfold uniformIdx; rw [ite_eq_right he]
    have hlhs :
        ((2 * s + 1 + i.1) / 2 + 1 + ((2 * s + 1) * (k + 1) - 2 * s * j.1 - i.1)) +
          (2 * s * j.1 + i.1) = (2 * s + 1 + i.1) / 2 + 1 + (2 * s + 1) * (k + 1) := by
      omega
    have hrhs : (3 * s + 3 + k + 2 * s * (k - 1 - j.1) + (2 * s - 1 - i.1 / 2)) +
        (2 * s * j.1 + i.1) =
        (3 * s + 3 + k + 2 * s * (k - 1)) + (2 * s - 1 - i.1 / 2) + i.1 := by
      linarith
    rw [hlhs, hrhs, hbase, htot, hi_odd]
    omega

/-- For odd `n ≥ 3`, the edge vertex sums of `uniformUnicyclicVertexLabeling n k` biject
`(unicyclicPendantGraph n (fun _ ↦ k)).edgeSet` onto
`Set.Ico ((n + 3) / 2) ((n + 3) / 2 + n * (k + 1))`. -/
theorem bijOn_edgeVertexSum_uniformUnicyclicVertexLabeling
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (k : ℕ) :
    Set.BijOn
      (fun e : (unicyclicPendantGraph n (fun _ ↦ k)).edgeSet ↦
        edgeVertexSum (uniformUnicyclicVertexLabeling n k) e.1)
      Set.univ
      (Set.Ico ((n + 3) / 2) ((n + 3) / 2 + n * (k + 1))) := by
  obtain ⟨s, rfl⟩ := hodd
  have hs : 1 ≤ s := by omega
  let eEquiv := unicyclicEdgeEquiv hn (fun _ ↦ k)
  let S₀ := s + 2
  have hS₀ : (2 * s + 1 + 3) / 2 = S₀ := by omega
  rw [hS₀]
  let g : (Fin (2 * s + 1) ⊕ Σ _ : Fin (2 * s + 1), Fin k) → ℕ := fun x ↦
    edgeVertexSum (uniformUnicyclicVertexLabeling (2 * s + 1) k) (eEquiv x).1
  have hg_bij : Set.BijOn g Set.univ (Set.Ico S₀ (S₀ + (2 * s + 1) * (k + 1))) := by
    rw [← Finset.coe_Ico]
    refine bijOn_of_mapsTo_of_surjOn ?_ ?_ ?_
    · rw [card_vertex_unicyclicPendantGraph, Nat.card_Ico]; simp; ring
    · rintro (i | ⟨i, j⟩)
      · rw [Finset.mem_Ico]
        dsimp only [g, eEquiv]
        by_cases hi : i.1 = 2 * s
        · rw [uniform_edge_inl_last hs k i hi]
          dsimp only [S₀]
          exact ⟨le_rfl, by nlinarith⟩
        · have hi' : i.1 < 2 * s := by have := i.isLt; omega
          rw [uniform_edge_inl_lt hs k i hi']
          have hle : (2 * s + 1) ≤ (2 * s + 1) * (k + 1) := by nlinarith
          dsimp only [S₀]; omega
      · rw [Finset.mem_Ico]
        dsimp only [g, eEquiv]
        have hj := j.isLt
        by_cases hi : i.1 = 2 * s
        · rw [uniform_edge_inr_last hs k i j hi]
          have hle : 2 * s + 1 + k ≤ (2 * s + 1) * (k + 1) := by nlinarith
          dsimp only [S₀]; omega
        · have hi' : i.1 < 2 * s := by have := i.isLt; omega
          have hidx := uniformIdx_lt hi'
          have hmul : 2 * s * (k - 1 - j.1) ≤ 2 * s * (k - 1) := Nat.mul_le_mul_left _ (by omega)
          have htot : 3 * s + 3 + k + 2 * s * (k - 1) + 2 * s =
              S₀ + (2 * s + 1) * (k + 1) := by
            cases k with
            | zero => exact Fin.elim0 j
            | succ k' => simp only [Nat.add_sub_cancel, S₀]; ring
          rw [uniform_edge_inr_lt hs i j hi']
          dsimp only [S₀] at htot ⊢; omega
    · intro m hm; rw [Finset.mem_Ico] at hm
      by_cases hm1 : m < S₀ + (2 * s + 1)
      · by_cases hm0 : m = S₀
        · refine ⟨Sum.inl ⟨2 * s, by omega⟩, ?_⟩
          dsimp only [g, eEquiv]; rw [uniform_edge_inl_last hs k ⟨2 * s, by omega⟩ rfl, hm0]
        · let i : Fin (2 * s + 1) := ⟨m - S₀ - 1, by omega⟩
          refine ⟨Sum.inl i, ?_⟩
          dsimp only [g, eEquiv]; rw [uniform_edge_inl_lt hs k i (by simp [i]; omega)]
          simp only [i]; dsimp only [S₀] at hm1 ⊢; omega
      · by_cases hm2 : m < 3 * s + 3 + k
        · let i : Fin (2 * s + 1) := ⟨2 * s, by omega⟩
          let j : Fin k := ⟨m - (3 * s + 3), by omega⟩
          refine ⟨Sum.inr ⟨i, j⟩, ?_⟩
          dsimp only [g, eEquiv]; rw [uniform_edge_inr_last hs k i j rfl]
          simp only [j]; dsimp only [S₀] at hm1; omega
        · let t := m - (3 * s + 3 + k)
          have hbound : 3 * s + 3 + k + 2 * s * k = S₀ + (2 * s + 1) * (k + 1) := by
            simp only [S₀]; ring
          have ht_lt : t < 2 * s * k := by omega
          have hk1 : 1 ≤ k := by
            by_contra hk0
            have hk_eq : k = 0 := by omega
            subst hk_eq; simp at ht_lt
          have hq_lt : t / (2 * s) < k := Nat.div_lt_of_lt_mul ht_lt
          obtain ⟨i_val, hi_lt, hidx⟩ := uniformIdx_surj (Nat.mod_lt t (by omega : 0 < 2 * s))
          let i : Fin (2 * s + 1) := ⟨i_val, by omega⟩
          have hj_lt : k - 1 - t / (2 * s) < k := by
            rw [Nat.sub_sub, add_comm]
            exact Nat.sub_lt hk1 (Nat.le_add_left 1 (t / (2 * s)))
          let j : Fin k := ⟨k - 1 - t / (2 * s), hj_lt⟩
          refine ⟨Sum.inr ⟨i, j⟩, ?_⟩
          dsimp only [g, eEquiv]
          rw [uniform_edge_inr_lt hs i j (by dsimp only [i]; exact hi_lt)]
          change 3 * s + 3 + k + 2 * s * (k - 1 - j.1) + uniformIdx s i_val = m
          rw [hidx]
          have hdivmod : 2 * s * (t / (2 * s)) + t % (2 * s) = t := Nat.div_add_mod t (2 * s)
          have hj_rev : k - 1 - (k - 1 - t / (2 * s)) = t / (2 * s) :=
            Nat.sub_sub_self (Nat.le_sub_one_of_lt hq_lt)
          have ht_eq : 3 * s + 3 + k + t = m := by omega
          dsimp only [j]
          rw [hj_rev]
          linarith
  have hcomp : (fun e : (unicyclicPendantGraph (2 * s + 1) (fun _ ↦ k)).edgeSet ↦
      edgeVertexSum (uniformUnicyclicVertexLabeling (2 * s + 1) k) e.1) = g ∘ eEquiv.symm := by
    ext e; simp [g]
  rw [hcomp]
  exact hg_bij.comp eEquiv.symm.bijective.bijOn_univ

/-- For odd `n ≥ 3`, the maximum edge vertex sum under `uniformUnicyclicVertexLabeling n k` is
`n * (k + 1) + (n + 1) / 2`. -/
theorem isGreatest_edgeVertexSum_uniformUnicyclicVertexLabeling
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (k : ℕ) :
    IsGreatest
      (Set.range fun e : (unicyclicPendantGraph n (fun _ ↦ k)).edgeSet ↦
        edgeVertexSum (uniformUnicyclicVertexLabeling n k) e.1)
      (n * (k + 1) + (n + 1) / 2) := by
  obtain ⟨s, rfl⟩ := hodd
  have hbij := bijOn_edgeVertexSum_uniformUnicyclicVertexLabeling hn ⟨s, rfl⟩ k
  have hrange :
      (Set.range fun e : (unicyclicPendantGraph (2 * s + 1) (fun _ ↦ k)).edgeSet ↦
          edgeVertexSum (uniformUnicyclicVertexLabeling (2 * s + 1) k) e.1) =
        Set.Ico ((2 * s + 1 + 3) / 2) ((2 * s + 1 + 3) / 2 + (2 * s + 1) * (k + 1)) := by
    rw [← Set.image_univ]; exact hbij.image_eq
  rw [hrange]
  have hpos : 1 ≤ (2 * s + 1) * (k + 1) := by nlinarith
  have hmax :
      (2 * s + 1) * (k + 1) + (2 * s + 1 + 1) / 2 =
        (2 * s + 1 + 3) / 2 + (2 * s + 1) * (k + 1) - 1 := by omega
  refine ⟨?_, fun m hm ↦ ?_⟩
  · rw [Set.mem_Ico, hmax]; omega
  · rw [Set.mem_Ico] at hm; omega

/-- The super edge-magic total labeling of `unicyclicPendantGraph n (fun _ ↦ k)` extending
`uniformUnicyclicVertexLabeling n k`. -/
noncomputable def uniformUnicyclicLabeling (n k : ℕ) :
    (Fin n ⊕ Σ _ : Fin n, Fin k) ⊕ (unicyclicPendantGraph n (fun _ ↦ k)).edgeSet → ℕ :=
  (unicyclicPendantGraph n (fun _ ↦ k)).superEdgeMagicExtend
    (uniformUnicyclicVertexLabeling n k) ((n + 3) / 2)

lemma uniformUnicyclicLabeling_def (n k : ℕ) :
    uniformUnicyclicLabeling n k =
      (unicyclicPendantGraph n (fun _ ↦ k)).superEdgeMagicExtend
        (uniformUnicyclicVertexLabeling n k) ((n + 3) / 2) := by
  unfold uniformUnicyclicLabeling; rfl

@[simp]
lemma uniformUnicyclicLabeling_inl (n k : ℕ) (v : Fin n ⊕ Σ _ : Fin n, Fin k) :
    uniformUnicyclicLabeling n k (Sum.inl v) = uniformUnicyclicVertexLabeling n k v := by
  unfold uniformUnicyclicLabeling; rfl

/-- For odd `n ≥ 3`, `uniformUnicyclicLabeling n k` is a super edge-magic total labeling of
`unicyclicPendantGraph n (fun _ ↦ k)` with magic constant `2 * n * (k + 1) + (n + 3) / 2`. -/
theorem isSuperEdgeMagicTotalWith_uniformUnicyclicLabeling
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (k : ℕ) :
    (unicyclicPendantGraph n (fun _ ↦ k)).IsSuperEdgeMagicTotalWith
      (uniformUnicyclicLabeling n k) (2 * n * (k + 1) + (n + 3) / 2) := by
  have hfV := bijOn_uniformUnicyclicVertexLabeling hn hodd k
  have hsum : ∑ _i : Fin n, k = n * k := by simp
  have hnatV : Nat.card (Fin n ⊕ Σ _ : Fin n, Fin k) = n * (k + 1) := by
    rw [natCard_vertex_unicyclicPendantGraph, hsum]; ring
  have hncardE : (unicyclicPendantGraph n (fun _ ↦ k)).edgeSet.ncard = n * (k + 1) := by
    rw [edgeSet_ncard_unicyclicPendantGraph hn, hsum]; ring
  rw [← hnatV] at hfV
  have hbijE := bijOn_edgeVertexSum_uniformUnicyclicVertexLabeling hn hodd k
  rw [← hncardE] at hbijE
  have hext := isSuperEdgeMagicTotalWith_superEdgeMagicExtend hfV hbijE
  have hc_eq :
      Nat.card (Fin n ⊕ Σ _ : Fin n, Fin k) +
          (unicyclicPendantGraph n (fun _ ↦ k)).edgeSet.ncard + (n + 3) / 2 =
        2 * n * (k + 1) + (n + 3) / 2 := by
    rw [hnatV, hncardE]; ring
  rwa [hc_eq] at hext

/-- Exact super edge-magic total strength of the uniform unicyclic graph: for odd `n ≥ 3` and
uniform pendant count `k`, `sm(G(n; k, ..., k)) = 2 * n * (k + 1) + (n + 3) / 2`. -/
theorem superEdgeMagicTotalStrength_unicyclicPendantGraph_const
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (k : ℕ) :
    (unicyclicPendantGraph n (fun _ ↦ k)).superEdgeMagicTotalStrength =
      ((2 * n * (k + 1) + (n + 3) / 2 : ℕ) : ℕ∞) := by
  have hne := edgeSet_nonempty_unicyclicPendantGraph hn (fun _ ↦ k)
  refine le_antisymm
    (superEdgeMagicTotalStrength_le_of_isSuperEdgeMagicTotalWith hne
      (isSuperEdgeMagicTotalWith_uniformUnicyclicLabeling hn hodd k)) ?_
  rw [le_superEdgeMagicTotalStrength_iff]
  intro _ f c hf
  have hanti : Antitone ((fun _ : Fin n ↦ k) ∘ Equiv.refl (Fin n)) := fun _ _ _ ↦ le_rfl
  have hlb := le_magicConstant_of_isSuperEdgeMagicTotalWith_unicyclicPendantGraph
    hn (fun _ : Fin n ↦ k) hanti hf
  obtain ⟨s, rfl⟩ := hodd
  have h2j : 2 * ∑ j : Fin (2 * s + 1), j.1 = (2 * s + 1) * (2 * s) := by
    simpa using two_mul_sum_fin_val (2 * s + 1)
  have hsum_j_rat :
      (∑ j : Fin (2 * s + 1), (j.1 : ℚ) * (k : ℚ)) = (k : ℚ) * ((2 * s + 1 : ℚ) * s) := by
    have h1 : (∑ j : Fin (2 * s + 1), (j.1 : ℚ)) = (2 * s + 1 : ℚ) * s := by
      have hcast : (2 : ℚ) * ∑ j : Fin (2 * s + 1), (j.1 : ℚ) =
          (2 * s + 1 : ℚ) * (2 * s) := by
        calc (2 : ℚ) * ∑ j : Fin (2 * s + 1), (j.1 : ℚ)
            = ((2 * ∑ j : Fin (2 * s + 1), j.1 : ℕ) : ℚ) := by push_cast; rfl
          _ = (((2 * s + 1) * (2 * s) : ℕ) : ℚ) := by rw [h2j]
          _ = (2 * s + 1 : ℚ) * (2 * s) := by push_cast; rfl
      linarith
    rw [← Finset.sum_mul, h1, mul_comm]
  have hq_pos : (0 : ℚ) < ((2 * s + 1) * (k + 1) : ℕ) := by
    have : 1 ≤ (2 * s + 1) * (k + 1) := by nlinarith
    exact_mod_cast this
  have hdiv_eq :
      (∑ j : Fin (2 * s + 1), (j.1 : ℚ) * (k : ℚ) +
          (2 * s + 1 : ℚ) * ((2 * s + 1 : ℚ) - 1) / 2) /
          ((2 * s + 1 + ∑ _i : Fin (2 * s + 1), k : ℕ) : ℚ) = (s : ℚ) := by
    have hden : (2 * s + 1 + ∑ _i : Fin (2 * s + 1), k : ℕ) = (2 * s + 1) * (k + 1) := by
      simp; ring
    rw [hsum_j_rat, hden, div_eq_iff hq_pos.ne']
    push_cast
    ring
  have hlb' : ((2 * (2 * s + 1) * (k + 1) + (2 * s + 1 + 3) / 2 : ℕ) : ℚ) ≤ (c : ℚ) := by
    have hdiv : (2 * s + 1 + 3) / 2 = s + 2 := by omega
    have hsum_cast :
        (2 : ℚ) * ((2 * s + 1 : ℚ) + ∑ _i : Fin (2 * s + 1), (k : ℚ)) + 2 + (s : ℚ) =
          ((2 * (2 * s + 1) * (k + 1) + (2 * s + 1 + 3) / 2 : ℕ) : ℚ) := by
      rw [hdiv]
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      push_cast
      ring
    push_cast at hlb
    have hdiv_eq' :
        (∑ j : Fin (2 * s + 1), (j.1 : ℚ) * (k : ℚ) +
            (2 * s + 1 : ℚ) * ((2 * s + 1 : ℚ) - 1) / 2) /
            ((2 * s + 1 : ℚ) + ∑ _i : Fin (2 * s + 1), (k : ℚ)) = (s : ℚ) := by
      simpa using hdiv_eq
    rw [hdiv_eq'] at hlb
    linarith
  exact Nat.cast_le.mpr (by exact_mod_cast hlb')

end UniformCorollary

end Papers.arxiv_2212_05329
