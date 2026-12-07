module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyao Charles Adefokun, Opeoluwa Lawrence
   Ogundipe, Deborah Olayide Ajayi, "On the Maximum Induced Matching Number of a Stacked-book
   graph", arXiv:2209.10855, https://arxiv.org/abs/2209.10855. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10855.FiveStacks
public import Papers.arxiv_2209_10855.InitialResults
public import Papers.arxiv_2209_10855.SmallStacks

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# General Induced Matching Lower Bounds and Closing Conjectures for Stacked-Book Graphs

This module establishes the general lower bounds on the induced matching number
`im(G_{m,n}) = (stackedBookGraph m n).inducedMatchingNumber` for stacked-book graphs
`G_{m,n} = S_m □ P_n` from `arXiv:2209.10855v2` across all even `n ≥ 2` and all odd `n ≥ 3`,
records the `n = 1` boundary counterexample for the odd-`n` formula, and formalizes both closing
equality conjectures (`EvenStackedBookConjecture` and `OddStackedBookConjecture`) together with
their verified positive instances (`n ∈ {2, 4, 5}` and `m = 3`), general counterexamples for
`m ≥ 4` obtained from simultaneous induced matchings along the `m - 1` disjoint leaf paths, and
joint verification across the non-degenerate intended-domain family `m = 4`.

## Main declarations

- **General even-`n` lower bounds**:
  `Papers.arxiv_2209_10855.even_stackedBookGraph_inducedMatchingNumber_ge_mod_four_eq_two`,
  `Papers.arxiv_2209_10855.even_stackedBookGraph_inducedMatchingNumber_ge_mod_four_eq_zero`,
  `Papers.arxiv_2209_10855.even_stackedBookGraph_inducedMatchingNumber_ge`.
- **General odd-`n` lower bounds and `n = 1` boundary**:
  `Papers.arxiv_2209_10855.odd_lower_bound_n_eq_one_counterexample`,
  `Papers.arxiv_2209_10855.odd_stackedBookGraph_inducedMatchingNumber_ge_mod_four_eq_three`,
  `Papers.arxiv_2209_10855.odd_stackedBookGraph_inducedMatchingNumber_ge_mod_four_eq_one`,
  `Papers.arxiv_2209_10855.odd_stackedBookGraph_inducedMatchingNumber_ge`.
- **Closing conjectures, verified special cases, counterexamples, and intended-domain summary**:
  `Papers.arxiv_2209_10855.EvenStackedBookConjecture`,
  `Papers.arxiv_2209_10855.evenStackedBookConjecture_def`,
  `Papers.arxiv_2209_10855.evenStackedBookConjecture_iff`,
  `Papers.arxiv_2209_10855.OddStackedBookConjecture`,
  `Papers.arxiv_2209_10855.oddStackedBookConjecture_def`,
  `Papers.arxiv_2209_10855.oddStackedBookConjecture_iff`,
  `Papers.arxiv_2209_10855.evenStackedBook_eq_at_two`,
  `Papers.arxiv_2209_10855.evenStackedBook_eq_at_four`,
  `Papers.arxiv_2209_10855.evenStackedBook_eq_at_m_three`,
  `Papers.arxiv_2209_10855.oddStackedBook_eq_at_five`,
  `Papers.arxiv_2209_10855.oddStackedBook_eq_at_m_three`,
  `Papers.arxiv_2209_10855.leaf_paths_inducedMatchingNumber_ge`,
  `Papers.arxiv_2209_10855.not_evenStackedBookConjecture_mod_four_eq_zero`,
  `Papers.arxiv_2209_10855.not_evenStackedBookConjecture_mod_four_eq_two`,
  `Papers.arxiv_2209_10855.not_evenStackedBookConjecture`,
  `Papers.arxiv_2209_10855.not_oddStackedBookConjecture_mod_four_eq_three`,
  `Papers.arxiv_2209_10855.not_oddStackedBookConjecture_mod_four_eq_one`,
  `Papers.arxiv_2209_10855.not_oddStackedBookConjecture`,
  `Papers.arxiv_2209_10855.intended_domain_stackedBookGraph_four_summary`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2209.10855v2`), Section 3:
- Unlabeled even-`n` lower bound theorem (`main.tex:261-280`):
  `even_stackedBookGraph_inducedMatchingNumber_ge_mod_four_eq_two`,
  `even_stackedBookGraph_inducedMatchingNumber_ge_mod_four_eq_zero`,
  `even_stackedBookGraph_inducedMatchingNumber_ge`.
- Unlabeled odd-`n` lower bound theorem (`main.tex:281-297`):
  `odd_lower_bound_n_eq_one_counterexample`,
  `odd_stackedBookGraph_inducedMatchingNumber_ge_mod_four_eq_three`,
  `odd_stackedBookGraph_inducedMatchingNumber_ge_mod_four_eq_one`,
  `odd_stackedBookGraph_inducedMatchingNumber_ge`.
- Unlabeled closing conjectures (`main.tex:301-317` and `main.tex:318-334`):
  `EvenStackedBookConjecture`, `OddStackedBookConjecture`, `evenStackedBook_eq_at_two`,
  `evenStackedBook_eq_at_four`, `evenStackedBook_eq_at_m_three`, `oddStackedBook_eq_at_five`,
  `oddStackedBook_eq_at_m_three`, `leaf_paths_inducedMatchingNumber_ge`,
  `not_evenStackedBookConjecture`, `not_oddStackedBookConjecture`,
  `not_oddStackedBookConjecture_mod_four_eq_one`.

## Formalization Notes

In the unlabeled odd-`n` lower bound theorem (`main.tex:281-297`), the `n ≡ 1 (mod 4)` branch
writes `(m * n + 3 * m - 8) / 4` without excluding `n = 1`; at `n = 1` and `m = 4`,
`im(G_{4,1}) = im(S_4) = 1 < 2 = (4 + 12 - 8) / 4` (`odd_lower_bound_n_eq_one_counterexample`),
whereas the bound holds for all odd `n ≥ 3` (`odd_stackedBookGraph_inducedMatchingNumber_ge`). See
`README.md#formalization-notes`. In addition, the two closing equality conjectures
(`main.tex:301-334`) hold at `n ∈ {2, 4}` and across all `n` when `m = 3`, but are strictly
exceeded for larger `m` and `n` because the `m - 1` disjoint leaf paths carry `(m - 1)⌊(n + 1)/3⌋`
independent edges of slope `(m - 1) / 3 > m / 4` when `m ≥ 4` (already at `(m, n) = (4, 3)` for
odd `n` and `(m, n) = (4, 8)` for even `n`).
-/

public section

namespace Papers.arxiv_2209_10855

open SimpleGraph

/-! ### 1. Arithmetic, Separation, Buffer-Sum, and Leaf-Path Helpers -/

private lemma natCeil_div_four (a : ℕ) : ⌈(a : ℚ) / 4⌉₊ = (a + 3) / 4 := by
  have hle : a ≤ ⌈(a : ℚ) / 4⌉₊ * 4 := Nat.cast_le (α := ℚ).mp
    (by push_cast; exact (div_le_iff₀ (by norm_num)).mp (Nat.le_ceil ((a : ℚ) / 4)))
  refine le_antisymm (Nat.ceil_le.mpr ((div_le_iff₀ (by norm_num)).mpr ?_)) (by omega)
  exact_mod_cast (by omega : a ≤ (a + 3) / 4 * 4)

private lemma natFloor_div_four (a : ℕ) : ⌊(a : ℚ) / 4⌋₊ = a / 4 := by
  simpa using Rat.natFloor_natCast_div_natCast a 4

private lemma stackedBookGraph_sep {m n : ℕ} {u v : Fin m × Fin n}
    (h : (u.1 ≠ v.1 ∧ u.2 ≠ v.2) ∨
         (u.1 ≠ v.1 ∧ u.1.val ≠ 0 ∧ v.1.val ≠ 0) ∨
         (u.2.val + 2 ≤ v.2.val ∨ v.2.val + 2 ≤ u.2.val)) :
    u ≠ v ∧ ¬ (stackedBookGraph m n).Adj u v := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, hu0, hv0⟩ | hgap
  · exact ⟨fun hEq ↦ h1 (congrArg Prod.fst hEq), fun hadj ↦
      (stackedBookGraph_adj.mp hadj).elim (fun hc ↦ h2 hc.2) (fun hr ↦ h1 hr.2)⟩
  · exact ⟨fun hEq ↦ h1 (congrArg Prod.fst hEq), fun hadj ↦
      (stackedBookGraph_adj.mp hadj).elim (fun hc ↦ hc.1.2.elim hu0 hv0) (fun hr ↦ h1 hr.2)⟩
  · refine ⟨fun hEq ↦ ?_, fun hadj ↦ ?_⟩
    · have hc := congrArg (Fin.val ∘ Prod.snd) hEq
      dsimp at hc
      omega
    · rcases stackedBookGraph_adj.mp hadj with ⟨_, hcol⟩ | ⟨hstep, _⟩
      · have hc := congrArg Fin.val hcol
        omega
      · omega

private def stackedBookBufferSumEmb (m : ℕ) {a b n : ℕ} (h : a + 1 + b ≤ n) :
    stackedBookGraph m a ⊕g stackedBookGraph m b ↪g stackedBookGraph m n where
  toFun
    | Sum.inl x => (x.1, ⟨x.2.val, by omega⟩)
    | Sum.inr y => (y.1, ⟨a + 1 + y.2.val, by omega⟩)
  inj' u v hEq := by
    rcases u with x₁ | y₁ <;> rcases v with x₂ | y₂ <;>
      simp only [Prod.mk.injEq, Fin.ext_iff] at hEq
    · exact congrArg Sum.inl (Prod.ext (Fin.ext hEq.1) (Fin.ext hEq.2))
    · have := x₁.2.isLt; omega
    · have := x₂.2.isLt; omega
    · exact congrArg Sum.inr (Prod.ext (Fin.ext hEq.1) (Fin.ext (by omega)))
  map_rel_iff' {u v} := by
    rcases u with x₁ | y₁ <;> rcases v with x₂ | y₂
    · change (stackedBookGraph m n).Adj (x₁.1, ⟨x₁.2.val, _⟩) (x₂.1, ⟨x₂.2.val, _⟩) ↔ _
      simp only [SimpleGraph.sum_adj, stackedBookGraph_adj, Fin.ext_iff]
    · change (stackedBookGraph m n).Adj (x₁.1, ⟨x₁.2.val, _⟩) (y₂.1, ⟨a + 1 + y₂.2.val, _⟩) ↔ _
      simp only [SimpleGraph.sum_adj, iff_false, stackedBookGraph_adj, Fin.ext_iff]
      have := x₁.2.isLt; omega
    · change (stackedBookGraph m n).Adj (y₁.1, ⟨a + 1 + y₁.2.val, _⟩) (x₂.1, ⟨x₂.2.val, _⟩) ↔ _
      simp only [SimpleGraph.sum_adj, iff_false, stackedBookGraph_adj, Fin.ext_iff]
      have := x₂.2.isLt; omega
    · change (stackedBookGraph m n).Adj (y₁.1, ⟨a + 1 + y₁.2.val, _⟩)
        (y₂.1, ⟨a + 1 + y₂.2.val, _⟩) ↔ _
      simp only [SimpleGraph.sum_adj, stackedBookGraph_adj, Fin.ext_iff]
      refine ⟨?_, ?_⟩ <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
        first | exact Or.inl ⟨h1, by omega⟩ | exact Or.inr ⟨by omega, h2⟩

private lemma inducedMatchingNumber_add_le_of_buffer (m : ℕ) {a b n : ℕ} (h : a + 1 + b ≤ n) :
    (stackedBookGraph m a).inducedMatchingNumber +
      (stackedBookGraph m b).inducedMatchingNumber ≤
        (stackedBookGraph m n).inducedMatchingNumber := by
  rw [← SimpleGraph.inducedMatchingNumber_sum]
  exact (stackedBookBufferSumEmb m h).inducedMatchingNumber_le

private def leafUnionGraph (k n : ℕ) : SimpleGraph (Fin k × Fin n) :=
  (⊥ : SimpleGraph (Fin k)) □ SimpleGraph.pathGraph n

private def leafUnionEmb {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    leafUnionGraph (m - 1) n ↪g stackedBookGraph m n where
  toFun x := leafPathEmbedding n ⟨x.1.val + 1, by have := x.1.isLt; omega⟩ x.2
  inj' x y hEq := by
    simp only [leafPathEmbedding_apply, Prod.mk.injEq, Fin.ext_iff] at hEq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext hEq.2)
  map_rel_iff' {x y} := by
    change (stackedBookGraph m n).Adj
      (leafPathEmbedding n ⟨x.1.val + 1, _⟩ x.2)
      (leafPathEmbedding n ⟨y.1.val + 1, _⟩ y.2) ↔
      (leafUnionGraph (m - 1) n).Adj x y
    rw [leafPathEmbedding_apply, leafPathEmbedding_apply, stackedBookGraph_def,
      finStarGraph_eq_starGraph_of_pos hm, leafUnionGraph, SimpleGraph.boxProd_adj,
      SimpleGraph.boxProd_adj, SimpleGraph.starGraph_adj, SimpleGraph.bot_adj]
    simp only [Fin.ext_iff, false_and, false_or]
    constructor
    · rintro (⟨⟨_, h0⟩, _⟩ | ⟨hP, hr⟩)
      · omega
      · exact ⟨hP, by omega⟩
    · rintro ⟨hP, hr⟩
      exact Or.inr ⟨hP, by rw [hr]⟩

private def leafUnionSuccEquiv (k n : ℕ) : (Fin k × Fin n) ⊕ Fin n ≃ Fin (k + 1) × Fin n where
  toFun
    | Sum.inl (r, j) => (r.castSucc, j)
    | Sum.inr j => (Fin.last k, j)
  invFun x :=
    if h : x.1.val < k then Sum.inl (⟨x.1.val, h⟩, x.2) else Sum.inr x.2
  left_inv
    | Sum.inl (r, _) => by simp [r.isLt]
    | Sum.inr _ => by simp
  right_inv x := by
    rcases x with ⟨i, j⟩
    dsimp
    split_ifs with h
    · exact Prod.ext (Fin.ext rfl) rfl
    · have hi := i.isLt
      exact Prod.ext (Fin.ext (by dsimp [Fin.last]; omega)) rfl

private def leafUnionSuccIso (k n : ℕ) :
    (leafUnionGraph k n ⊕g SimpleGraph.pathGraph n) ≃g leafUnionGraph (k + 1) n where
  toEquiv := leafUnionSuccEquiv k n
  map_rel_iff' {u v} := by
    rcases u with ⟨r₁, j₁⟩ | j₁ <;> rcases v with ⟨r₂, j₂⟩ | j₂
    · change (leafUnionGraph (k + 1) n).Adj (r₁.castSucc, j₁) (r₂.castSucc, j₂) ↔ _
      simp [leafUnionGraph, SimpleGraph.boxProd_adj, Fin.ext_iff]
    · change (leafUnionGraph (k + 1) n).Adj (r₁.castSucc, j₁) (Fin.last k, j₂) ↔ _
      simp only [leafUnionGraph, SimpleGraph.boxProd_adj, SimpleGraph.bot_adj, false_and,
        false_or, SimpleGraph.sum_adj, iff_false, not_and]
      intro _ hEq
      have hr₁ := r₁.isLt
      have hval := congrArg Fin.val hEq
      dsimp [Fin.last] at hval
      omega
    · change (leafUnionGraph (k + 1) n).Adj (Fin.last k, j₁) (r₂.castSucc, j₂) ↔ _
      simp only [leafUnionGraph, SimpleGraph.boxProd_adj, SimpleGraph.bot_adj, false_and,
        false_or, SimpleGraph.sum_adj, iff_false, not_and]
      intro _ hEq
      have hr₂ := r₂.isLt
      have hval := congrArg Fin.val hEq
      dsimp [Fin.last] at hval
      omega
    · change (leafUnionGraph (k + 1) n).Adj (Fin.last k, j₁) (Fin.last k, j₂) ↔ _
      simp [leafUnionGraph, SimpleGraph.boxProd_adj]

private lemma inducedMatchingNumber_leafUnionGraph (k n : ℕ) :
    (leafUnionGraph k n).inducedMatchingNumber =
      k * (SimpleGraph.pathGraph n).inducedMatchingNumber := by
  induction k with
  | zero =>
    have hbot : leafUnionGraph 0 n = ⊥ :=
      SimpleGraph.ext (funext fun x ↦ Fin.elim0 x.1)
    rw [hbot, SimpleGraph.inducedMatchingNumber_bot, Nat.zero_mul]
  | succ k ih =>
    rw [← (leafUnionSuccIso k n).inducedMatchingNumber_eq,
      SimpleGraph.inducedMatchingNumber_sum, ih, Nat.succ_mul]

/-! ### 2. General Even-`n` Lower Bounds -/

private def modFourTwoEdge {m : ℕ} (hm : 1 ≤ m) (q : ℕ) :
    (Fin (m - 1) × Fin (q + 1)) ⊕ Fin q → Sym2 (Fin m × Fin (4 * q + 2))
  | Sum.inl (r, t) =>
    s((⟨r.val + 1, by have := r.isLt; omega⟩, ⟨4 * t.val, by omega⟩),
      (⟨r.val + 1, by have := r.isLt; omega⟩, ⟨4 * t.val + 1, by omega⟩))
  | Sum.inr t =>
    s((⟨0, hm⟩, ⟨4 * t.val + 2, by omega⟩),
      (⟨0, hm⟩, ⟨4 * t.val + 3, by omega⟩))

private lemma mem_modFourTwoEdge_inl {m : ℕ} (hm : 1 ≤ m) {q : ℕ}
    {r : Fin (m - 1)} {t : Fin (q + 1)} {u : Fin m × Fin (4 * q + 2)}
    (hu : u ∈ modFourTwoEdge hm q (Sum.inl (r, t))) :
    u.1.val = r.val + 1 ∧ (u.2.val = 4 * t.val ∨ u.2.val = 4 * t.val + 1) := by
  rcases Sym2.mem_iff.mp hu with rfl | rfl
  · exact ⟨rfl, Or.inl rfl⟩
  · exact ⟨rfl, Or.inr rfl⟩

private lemma mem_modFourTwoEdge_inr {m : ℕ} (hm : 1 ≤ m) {q : ℕ}
    {t : Fin q} {u : Fin m × Fin (4 * q + 2)}
    (hu : u ∈ modFourTwoEdge hm q (Sum.inr t)) :
    u.1.val = 0 ∧ (u.2.val = 4 * t.val + 2 ∨ u.2.val = 4 * t.val + 3) := by
  rcases Sym2.mem_iff.mp hu with rfl | rfl
  · exact ⟨rfl, Or.inl rfl⟩
  · exact ⟨rfl, Or.inr rfl⟩

private lemma modFourTwoEdge_sep {m : ℕ} (hm : 1 ≤ m) (q : ℕ)
    {x y : (Fin (m - 1) × Fin (q + 1)) ⊕ Fin q} (hxy : x ≠ y)
    {u v : Fin m × Fin (4 * q + 2)}
    (hu : u ∈ modFourTwoEdge hm q x) (hv : v ∈ modFourTwoEdge hm q y) :
    u ≠ v ∧ ¬ (stackedBookGraph m (4 * q + 2)).Adj u v := by
  rcases x with ⟨r₁, t₁⟩ | t₁ <;> rcases y with ⟨r₂, t₂⟩ | t₂
  · obtain ⟨hu1, hu2⟩ := mem_modFourTwoEdge_inl hm hu
    obtain ⟨hv1, hv2⟩ := mem_modFourTwoEdge_inl hm hv
    by_cases hr : r₁ = r₂
    · subst hr
      have ht : t₁.val ≠ t₂.val :=
        fun h ↦ hxy (congrArg Sum.inl (Prod.ext rfl (Fin.ext h)))
      exact stackedBookGraph_sep (Or.inr (Or.inr (by omega)))
    · have hr' : r₁.val ≠ r₂.val := fun h ↦ hr (Fin.ext h)
      exact stackedBookGraph_sep (Or.inr (Or.inl
        ⟨fun h ↦ by have := congrArg Fin.val h; omega, by omega, by omega⟩))
  · obtain ⟨hu1, hu2⟩ := mem_modFourTwoEdge_inl hm hu
    obtain ⟨hv1, hv2⟩ := mem_modFourTwoEdge_inr hm hv
    exact stackedBookGraph_sep (Or.inl
      ⟨fun h ↦ by have := congrArg Fin.val h; omega,
       fun h ↦ by have := congrArg Fin.val h; omega⟩)
  · obtain ⟨hu1, hu2⟩ := mem_modFourTwoEdge_inr hm hu
    obtain ⟨hv1, hv2⟩ := mem_modFourTwoEdge_inl hm hv
    exact stackedBookGraph_sep (Or.inl
      ⟨fun h ↦ by have := congrArg Fin.val h; omega,
       fun h ↦ by have := congrArg Fin.val h; omega⟩)
  · obtain ⟨_, hu2⟩ := mem_modFourTwoEdge_inr hm hu
    obtain ⟨_, hv2⟩ := mem_modFourTwoEdge_inr hm hv
    have ht : t₁.val ≠ t₂.val := fun h ↦ hxy (congrArg Sum.inr (Fin.ext h))
    exact stackedBookGraph_sep (Or.inr (Or.inr (by omega)))

/-- For `1 ≤ m` and `n ≡ 2 (mod 4)`, the stacked-book graph `stackedBookGraph m n` has induced
matching number at least `m * ⌈n / 4⌉₊ - 1`, witnessed by alternating `(m - 1)`-edge horizontal
leaf blocks with single central spine edges. -/
theorem even_stackedBookGraph_inducedMatchingNumber_ge_mod_four_eq_two {m n : ℕ}
    (hm : 1 ≤ m) (hmod : n % 4 = 2) :
    m * ⌈(n : ℚ) / 4⌉₊ - 1 ≤ (stackedBookGraph m n).inducedMatchingNumber := by
  obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 2 := ⟨n / 4, by omega⟩
  have hinj : Function.Injective (modFourTwoEdge hm q) := fun x y hEq ↦ by
    by_contra hne
    have hu : (modFourTwoEdge hm q x).out.1 ∈ modFourTwoEdge hm q x := Sym2.out_fst_mem _
    exact (modFourTwoEdge_sep hm q hne hu (hEq ▸ hu)).1 rfl
  have hM : (stackedBookGraph m (4 * q + 2)).IsInducedMatching (Set.range (modFourTwoEdge hm q)) :=
    SimpleGraph.isInducedMatching_iff.mpr
      ⟨by rintro _ ⟨⟨_, _⟩ | _, rfl⟩ <;> exact stackedBookGraph_adj.mpr (Or.inr ⟨Or.inl rfl, rfl⟩),
        by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne u hu v hv
           exact modFourTwoEdge_sep hm q (fun h ↦ hne (congrArg (modFourTwoEdge hm q) h)) hu hv⟩
  have hceil : ⌈((4 * q + 2 : ℕ) : ℚ) / 4⌉₊ = q + 1 := by
    rw [natCeil_div_four]; omega
  have hcard : (Set.range (modFourTwoEdge hm q)).ncard = m * (q + 1) - 1 := by
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_sum,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have hexp : (k + 1) * (q + 1) = k * (q + 1) + (q + 1) := by ring
    omega
  rw [hceil, ← hcard]
  exact hM.ncard_le_inducedMatchingNumber

private lemma even_mod_four_zero_of_ge_two {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hmod : n % 4 = 0) :
    m * n / 4 ≤ (stackedBookGraph m n).inducedMatchingNumber := by
  obtain ⟨q, rfl⟩ : ∃ q, n = 4 * (q + 1) := ⟨n / 4 - 1, by omega⟩
  have hbuf := inducedMatchingNumber_add_le_of_buffer m
    (a := 4 * q + 2) (b := 1) (n := 4 * (q + 1)) (by omega)
  have ha := even_stackedBookGraph_inducedMatchingNumber_ge_mod_four_eq_two
    (m := m) (n := 4 * q + 2) (by omega) (by omega)
  have hceil : ⌈((4 * q + 2 : ℕ) : ℚ) / 4⌉₊ = q + 1 := by
    rw [natCeil_div_four]; omega
  rw [hceil] at ha
  have hb : (stackedBookGraph m 1).inducedMatchingNumber = 1 :=
    (stackedBookOneIsoStar m).inducedMatchingNumber_eq.trans (inducedMatchingNumber_finStarGraph hm)
  have hdiv : m * (4 * (q + 1)) / 4 = m * (q + 1) := by
    rw [show m * (4 * (q + 1)) = m * (q + 1) * 4 by ring]
    exact Nat.mul_div_cancel _ (by decide)
  have hpos : 1 ≤ m * (q + 1) := Nat.mul_pos (by omega) (by omega)
  omega

/-- For `2 ≤ m` and `n ≡ 0 (mod 4)`, the stacked-book graph `stackedBookGraph m n` has induced
matching number at least `m * n / 4`. -/
theorem even_stackedBookGraph_inducedMatchingNumber_ge_mod_four_eq_zero {m n : ℕ}
    (hm : 2 ≤ m) (hmod : n % 4 = 0) :
    m * n / 4 ≤ (stackedBookGraph m n).inducedMatchingNumber := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · exact even_mod_four_zero_of_ge_two hm (by omega) hmod

/-- For `2 ≤ m` and every even `n ≥ 2`, the induced matching number of `stackedBookGraph m n` is
at least `m * ⌈n / 4⌉₊ - 1` when `n ≡ 2 (mod 4)` and at least `m * n / 4` when `n ≡ 0 (mod 4)`. -/
theorem even_stackedBookGraph_inducedMatchingNumber_ge {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (heven : Even n) :
    (if n % 4 = 2 then m * ⌈(n : ℚ) / 4⌉₊ - 1 else m * n / 4) ≤
      (stackedBookGraph m n).inducedMatchingNumber := by
  split_ifs with hmod
  · exact even_stackedBookGraph_inducedMatchingNumber_ge_mod_four_eq_two (by omega) hmod
  · have hmod0 : n % 4 = 0 := by
      rw [Nat.even_iff] at heven
      omega
    exact even_mod_four_zero_of_ge_two hm hn hmod0

/-! ### 3. General Odd-`n` Lower Bounds and `n = 1` Boundary -/

/-- At `(m, n) = (4, 1)`, `stackedBookGraph 4 1` is isomorphic to the four-vertex star `S_4` and
has induced matching number `1`, which is strictly less than `(4 * 1 + 3 * 4 - 8) / 4 = 2`. -/
theorem odd_lower_bound_n_eq_one_counterexample :
    (stackedBookGraph 4 1).inducedMatchingNumber = 1 ∧ 1 < (4 * 1 + 3 * 4 - 8) / 4 := by
  refine ⟨?_, by decide⟩
  rw [(stackedBookOneIsoStar 4).inducedMatchingNumber_eq]
  exact inducedMatchingNumber_finStarGraph (by decide)

/-- For `3 ≤ m` and `n ≡ 3 (mod 4)`, the stacked-book graph `stackedBookGraph m n` has induced
matching number at least `m * ⌊n / 4⌋₊ + 2`. -/
theorem odd_stackedBookGraph_inducedMatchingNumber_ge_mod_four_eq_three {m n : ℕ}
    (hm : 3 ≤ m) (hmod : n % 4 = 3) :
    m * ⌊(n : ℚ) / 4⌋₊ + 2 ≤ (stackedBookGraph m n).inducedMatchingNumber := by
  obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 3 := ⟨n / 4, by omega⟩
  have hslice := (columnSliceEmbedding m (k := 4 * q + 2) (n := 4 * q + 3) 0
    (by omega)).inducedMatchingNumber_le
  have heven := even_stackedBookGraph_inducedMatchingNumber_ge_mod_four_eq_two
    (m := m) (n := 4 * q + 2) (by omega) (by omega)
  have hceil : ⌈((4 * q + 2 : ℕ) : ℚ) / 4⌉₊ = q + 1 := by
    rw [natCeil_div_four]; omega
  have hfloor : ⌊((4 * q + 3 : ℕ) : ℚ) / 4⌋₊ = q := by
    rw [natFloor_div_four]; omega
  rw [hceil, mul_add, mul_one] at heven
  rw [hfloor]
  omega

/-- For `1 ≤ m` and `5 ≤ n` with `n ≡ 1 (mod 4)`, the stacked-book graph `stackedBookGraph m n`
has induced matching number at least `(m * n + 3 * m - 8) / 4`. -/
theorem odd_stackedBookGraph_inducedMatchingNumber_ge_mod_four_eq_one {m n : ℕ}
    (hm : 1 ≤ m) (hn : 5 ≤ n) (hmod : n % 4 = 1) :
    (m * n + 3 * m - 8) / 4 ≤ (stackedBookGraph m n).inducedMatchingNumber := by
  obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 5 := ⟨(n - 5) / 4, by omega⟩
  have hbuf := inducedMatchingNumber_add_le_of_buffer m
    (a := 2) (b := 4 * q + 2) (n := 4 * q + 5) (by omega)
  have ha : m - 1 ≤ (stackedBookGraph m 2).inducedMatchingNumber := by
    rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2
    · simp
    · rw [inducedMatchingNumber_stackedBookGraph_two hm2]
  have hb := even_stackedBookGraph_inducedMatchingNumber_ge_mod_four_eq_two
    (m := m) (n := 4 * q + 2) hm (by omega)
  have hceil : ⌈((4 * q + 2 : ℕ) : ℚ) / 4⌉₊ = q + 1 := by
    rw [natCeil_div_four]; omega
  rw [hceil] at hb
  have harith : (m * (4 * q + 5) + 3 * m - 8) / 4 = (m - 1) + (m * (q + 1) - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hmul : (k + 1) * (4 * q + 5) + 3 * (k + 1) - 8 = (k + ((k + 1) * (q + 1) - 1)) * 4 := by
      have hexp1 : (k + 1) * (4 * q + 5) + 3 * (k + 1) = (k * q + q + 2 * k) * 4 + 8 := by ring
      have hexp2 : (k + 1) * (q + 1) = k * q + q + k + 1 := by ring
      omega
    rw [hmul, Nat.mul_div_cancel _ (by decide)]
    omega
  omega

/-- For `3 ≤ m` and every odd `n ≥ 3`, the induced matching number of `stackedBookGraph m n` is at
least `m * ⌊n / 4⌋₊ + 2` when `n ≡ 3 (mod 4)` and at least `(m * n + 3 * m - 8) / 4` when
`n ≡ 1 (mod 4)`. -/
theorem odd_stackedBookGraph_inducedMatchingNumber_ge {m n : ℕ}
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hodd : Odd n) :
    (if n % 4 = 3 then m * ⌊(n : ℚ) / 4⌋₊ + 2 else (m * n + 3 * m - 8) / 4) ≤
      (stackedBookGraph m n).inducedMatchingNumber := by
  split_ifs with hmod
  · exact odd_stackedBookGraph_inducedMatchingNumber_ge_mod_four_eq_three hm hmod
  · have hmod1 : n % 4 = 1 := by
      rw [Nat.odd_iff] at hodd
      omega
    exact odd_stackedBookGraph_inducedMatchingNumber_ge_mod_four_eq_one (by omega) (by omega) hmod1

/-! ### 4. Closing Conjectures, Verified Special Cases, and General Disproofs -/

/-- Equality conjecture asserting that for all `3 ≤ m` and even `n ≥ 2`, the induced matching
number of `stackedBookGraph m n` coincides with the general even-`n` lower bound. -/
def EvenStackedBookConjecture : Prop :=
  ∀ m n : ℕ, 3 ≤ m → 2 ≤ n → Even n →
    (stackedBookGraph m n).inducedMatchingNumber =
      if n % 4 = 2 then m * ⌈(n : ℚ) / 4⌉₊ - 1 else m * n / 4

/-- Definitional expansion of `EvenStackedBookConjecture`. -/
lemma evenStackedBookConjecture_def :
    EvenStackedBookConjecture =
      (∀ m n : ℕ, 3 ≤ m → 2 ≤ n → Even n →
        (stackedBookGraph m n).inducedMatchingNumber =
          if n % 4 = 2 then m * ⌈(n : ℚ) / 4⌉₊ - 1 else m * n / 4) :=
  (rfl)

/-- Logical characterization of `EvenStackedBookConjecture`. -/
@[simp]
theorem evenStackedBookConjecture_iff :
    EvenStackedBookConjecture ↔
      ∀ m n : ℕ, 3 ≤ m → 2 ≤ n → Even n →
        (stackedBookGraph m n).inducedMatchingNumber =
          if n % 4 = 2 then m * ⌈(n : ℚ) / 4⌉₊ - 1 else m * n / 4 :=
  Iff.rfl

/-- Equality conjecture asserting that for all `3 ≤ m` and odd `n ≥ 3`, the induced matching
number of `stackedBookGraph m n` coincides with the general odd-`n` lower bound. -/
def OddStackedBookConjecture : Prop :=
  ∀ m n : ℕ, 3 ≤ m → 3 ≤ n → Odd n →
    (stackedBookGraph m n).inducedMatchingNumber =
      if n % 4 = 3 then m * ⌊(n : ℚ) / 4⌋₊ + 2 else (m * n + 3 * m - 8) / 4

/-- Definitional expansion of `OddStackedBookConjecture`. -/
lemma oddStackedBookConjecture_def :
    OddStackedBookConjecture =
      (∀ m n : ℕ, 3 ≤ m → 3 ≤ n → Odd n →
        (stackedBookGraph m n).inducedMatchingNumber =
          if n % 4 = 3 then m * ⌊(n : ℚ) / 4⌋₊ + 2 else (m * n + 3 * m - 8) / 4) :=
  (rfl)

/-- Logical characterization of `OddStackedBookConjecture`. -/
@[simp]
theorem oddStackedBookConjecture_iff :
    OddStackedBookConjecture ↔
      ∀ m n : ℕ, 3 ≤ m → 3 ≤ n → Odd n →
        (stackedBookGraph m n).inducedMatchingNumber =
          if n % 4 = 3 then m * ⌊(n : ℚ) / 4⌋₊ + 2 else (m * n + 3 * m - 8) / 4 :=
  Iff.rfl

/-- At `n = 2`, the even-`n` lower bound formula is exact for all `2 ≤ m`. -/
theorem evenStackedBook_eq_at_two {m : ℕ} (hm : 2 ≤ m) :
    (stackedBookGraph m 2).inducedMatchingNumber = m * ⌈(2 : ℚ) / 4⌉₊ - 1 := by
  rw [inducedMatchingNumber_stackedBookGraph_two hm]
  have hceil : ⌈(2 : ℚ) / 4⌉₊ = 1 := by simpa using natCeil_div_four 2
  rw [hceil, mul_one]

/-- At `n = 4`, the even-`n` lower bound formula is exact for all `2 ≤ m`. -/
theorem evenStackedBook_eq_at_four {m : ℕ} (hm : 2 ≤ m) :
    (stackedBookGraph m 4).inducedMatchingNumber = m * 4 / 4 := by
  rw [inducedMatchingNumber_stackedBookGraph_four hm]
  exact (Nat.mul_div_cancel m (by decide)).symm

/-- At `m = 3` (`G_{3,n} ≃g P_3 □ P_n`), the even-`n` formula holds with equality for every even
`n ≥ 2`. -/
theorem evenStackedBook_eq_at_m_three {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (stackedBookGraph 3 n).inducedMatchingNumber =
      if n % 4 = 2 then 3 * ⌈(n : ℚ) / 4⌉₊ - 1 else 3 * n / 4 := by
  rw [(stackedBookThreeIsoGrid n).inducedMatchingNumber_eq,
    inducedMatchingNumber_pathGraph_three_boxProd_nat (by omega)]
  split_ifs with hmod
  · rw [natCeil_div_four]
    omega
  · rw [Nat.even_iff] at heven
    omega

/-- At `n = 5`, the odd-`n` lower bound formula is exact for all `3 ≤ m`. -/
theorem oddStackedBook_eq_at_five {m : ℕ} (hm : 3 ≤ m) :
    (stackedBookGraph m 5).inducedMatchingNumber = (m * 5 + 3 * m - 8) / 4 := by
  rw [inducedMatchingNumber_stackedBookGraph_five hm]
  omega

/-- At `m = 3` (`G_{3,n} ≃g P_3 □ P_n`), the odd-`n` formula holds with equality for every odd
`n ≥ 3`. -/
theorem oddStackedBook_eq_at_m_three {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (stackedBookGraph 3 n).inducedMatchingNumber =
      if n % 4 = 3 then 3 * ⌊(n : ℚ) / 4⌋₊ + 2 else (3 * n + 3 * 3 - 8) / 4 := by
  rw [(stackedBookThreeIsoGrid n).inducedMatchingNumber_eq,
    inducedMatchingNumber_pathGraph_three_boxProd_nat (by omega)]
  split_ifs with hmod
  · rw [natFloor_div_four]
    omega
  · rw [Nat.odd_iff] at hodd
    omega

/-- Lifting a maximum induced matching of `pathGraph n` simultaneously along all `m - 1`
pairwise non-adjacent leaf paths of `stackedBookGraph m n` (`1 ≤ m`) yields at least
`(m - 1) * ((n + 1) / 3)` edges. -/
theorem leaf_paths_inducedMatchingNumber_ge {m n : ℕ} (hm : 1 ≤ m) :
    (m - 1) * ((n + 1) / 3) ≤ (stackedBookGraph m n).inducedMatchingNumber := by
  rw [← inducedMatchingNumber_pathGraph_nat, ← inducedMatchingNumber_leafUnionGraph]
  exact (leafUnionEmb hm n).inducedMatchingNumber_le

/-- At `(m, n) = (4, 8)` (`8 ≡ 0 (mod 4)`), the three disjoint leaf `P_8` paths carry at least
`9` independent edges, strictly exceeding `4 * 8 / 4 = 8`. -/
theorem not_evenStackedBookConjecture_mod_four_eq_zero :
    9 ≤ (stackedBookGraph 4 8).inducedMatchingNumber ∧ 4 * 8 / 4 = 8 :=
  ⟨by simpa using leaf_paths_inducedMatchingNumber_ge (m := 4) (n := 8) (by decide), by decide⟩

/-- At `(m, n) = (5, 14)` (`14 ≡ 2 (mod 4)`), the four disjoint leaf `P_{14}` paths carry at least
`20` independent edges, strictly exceeding `5 * ⌈14 / 4⌉₊ - 1 = 19`. -/
theorem not_evenStackedBookConjecture_mod_four_eq_two :
    20 ≤ (stackedBookGraph 5 14).inducedMatchingNumber ∧ 5 * ⌈(14 : ℚ) / 4⌉₊ - 1 = 19 :=
  ⟨by simpa using leaf_paths_inducedMatchingNumber_ge (m := 5) (n := 14) (by decide), by
    have hceil : ⌈(14 : ℚ) / 4⌉₊ = 4 := by simpa using natCeil_div_four 14
    rw [hceil]⟩

/-- Disproof of `EvenStackedBookConjecture`, witnessed at `(m, n) = (4, 8)`. -/
theorem not_evenStackedBookConjecture : ¬ EvenStackedBookConjecture := by
  intro hconj
  have h48 := hconj 4 8 (by decide) (by decide) (by decide)
  obtain ⟨hge, heq⟩ := not_evenStackedBookConjecture_mod_four_eq_zero
  simp only [show ¬ (8 % 4 = 2) by decide, ↓reduceIte, heq] at h48
  omega

/-- At `(m, n) = (4, 3)` (`3 ≡ 3 (mod 4)`), `stackedBookGraph 4 3` has induced matching number
`3`, strictly exceeding `4 * ⌊3 / 4⌋₊ + 2 = 2`. -/
theorem not_oddStackedBookConjecture_mod_four_eq_three :
    (stackedBookGraph 4 3).inducedMatchingNumber = 3 ∧ 4 * ⌊(3 : ℚ) / 4⌋₊ + 2 = 2 :=
  ⟨inducedMatchingNumber_stackedBookGraph_three (by decide), by norm_num⟩

/-- At `(m, n) = (6, 17)` (`17 ≡ 1 (mod 4)`), the five disjoint leaf `P_{17}` paths carry at least
`30` independent edges, strictly exceeding `(6 * 17 + 3 * 6 - 8) / 4 = 28`. -/
theorem not_oddStackedBookConjecture_mod_four_eq_one :
    30 ≤ (stackedBookGraph 6 17).inducedMatchingNumber ∧ (6 * 17 + 3 * 6 - 8) / 4 = 28 :=
  ⟨by simpa using leaf_paths_inducedMatchingNumber_ge (m := 6) (n := 17) (by decide), by decide⟩

/-- Disproof of `OddStackedBookConjecture`, witnessed at `(m, n) = (4, 3)`. -/
theorem not_oddStackedBookConjecture : ¬ OddStackedBookConjecture := by
  intro hconj
  have h43 := hconj 4 3 (by decide) (by decide) (by decide)
  obtain ⟨him, hrhs⟩ := not_oddStackedBookConjecture_mod_four_eq_three
  simp only [show 3 % 4 = 3 by decide, ↓reduceIte, Nat.cast_ofNat] at h43
  rw [him, hrhs] at h43
  omega

/-- Joint non-vacuity and intended-domain verification across the `m = 4` stacked-book family
`stackedBookGraph 4 n = finStarGraph 4 □ pathGraph n` (`S_4` with `3` leaves): exact induced
matching numbers at `n = 1, 2, 3, 4, 5` together with the general even-`n` and odd-`n` lower
bounds. -/
theorem intended_domain_stackedBookGraph_four_summary :
    (stackedBookGraph 4 1).inducedMatchingNumber = 1 ∧
    (stackedBookGraph 4 2).inducedMatchingNumber = 3 ∧
    (stackedBookGraph 4 3).inducedMatchingNumber = 3 ∧
    (stackedBookGraph 4 4).inducedMatchingNumber = 4 ∧
    (stackedBookGraph 4 5).inducedMatchingNumber = 6 ∧
    (∀ n : ℕ, 2 ≤ n → Even n →
      (if n % 4 = 2 then 4 * ⌈(n : ℚ) / 4⌉₊ - 1 else 4 * n / 4) ≤
        (stackedBookGraph 4 n).inducedMatchingNumber) ∧
    (∀ n : ℕ, 3 ≤ n → Odd n →
      (if n % 4 = 3 then 4 * ⌊(n : ℚ) / 4⌋₊ + 2 else (4 * n + 3 * 4 - 8) / 4) ≤
        (stackedBookGraph 4 n).inducedMatchingNumber) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(stackedBookOneIsoStar 4).inducedMatchingNumber_eq]
    exact inducedMatchingNumber_finStarGraph (by decide)
  · exact inducedMatchingNumber_stackedBookGraph_two (by decide)
  · exact inducedMatchingNumber_stackedBookGraph_three (by decide)
  · exact inducedMatchingNumber_stackedBookGraph_four (by decide)
  · exact inducedMatchingNumber_stackedBookGraph_five (by decide)
  · intro n hn heven
    exact even_stackedBookGraph_inducedMatchingNumber_ge (by decide) hn heven
  · intro n hn hodd
    exact odd_stackedBookGraph_inducedMatchingNumber_ge (by decide) hn hodd

end Papers.arxiv_2209_10855
