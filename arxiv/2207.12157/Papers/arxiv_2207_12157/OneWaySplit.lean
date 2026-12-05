module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Stefanie Gerke, Gregory
   Gutin, Anders Yeo, Yacong Zhou, "Results on the small quasi-kernel conjecture",
   arXiv:2207.12157, https://arxiv.org/abs/2207.12157, DOI:
   https://doi.org/10.1016/j.disc.2023.113435. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12157.Defs
public import PaperLib.Combinatorics.Digraph.TournamentSemidegree
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.Chebyshev

/-!
# Section 5: Quasi-Kernels in One-Way Split Digraphs (`arxiv-2207.12157`)

This module formalizes Section 5 of Ai–Gerke–Gutin–Yeo–Zhou,
*Results on the small quasi-kernel conjecture* (`arXiv:2207.12157v1`), strictly inside
`namespace Papers.arxiv_2207_12157`:

1. **Maximal in-neighborhood quasi-kernels in semicomplete digraphs (`cor:T`)**: any vertex
   whose open in-neighborhood is inclusion-maximal among all open in-neighborhoods of a
   semicomplete digraph `T` forms a singleton quasi-kernel `{v}` of `T`, and such a vertex
   always exists on any finite nonempty vertex type.
2. **Square-root quasi-kernel bound for sink-free one-way split digraphs (`thm:split`, Part 1)**:
   every finite sink-free one-way split digraph `D` of order `n` has a quasi-kernel `Q` of size
   at most `(n + 3) / 2 - Real.sqrt n` (and hence a small quasi-kernel of size at most `n / 2`).
3. **Infinite sharpness family (`thm:split`, Part 2)**: attaching `2 * k` pending sources into
   each vertex of `Digraph.rotationalTournament k` gives a finite sink-free one-way split digraph
   `oneWaySplitSharpDigraph k` of order `(2 * k + 1) ^ 2` for every `k ≥ 1` whose minimum
   quasi-kernel size equals `(n + 3) / 2 - Real.sqrt n = 2 * k ^ 2 + 1`.

## Main declarations

- `isQuasiKernel_singleton_of_maximal_inNeighborSet`,
  `isQuasiKernel_singleton_of_forall_inNeighborSet_subset`, `exists_maximal_inNeighborSet`,
  `exists_isQuasiKernel_singleton_of_isSemicomplete`
- `exists_quasiKernel_le_sqrt_bound_of_isOneWaySplit`,
  `exists_small_quasiKernel_of_isOneWaySplit`, `hasSmallQuasiKernel_of_isOneWaySplit`
- `oneWaySplitSharpDigraph`, `card_oneWaySplitSharpDigraph`,
  `isLoopless_oneWaySplitSharpDigraph`, `isSinkFree_oneWaySplitSharpDigraph`,
  `isOneWaySplit_oneWaySplitSharpDigraph`, `le_ncard_of_isQuasiKernel_oneWaySplitSharpDigraph`,
  `sqrt_bound_le_ncard_of_isQuasiKernel_oneWaySplitSharpDigraph`,
  `exists_quasiKernel_eq_sqrt_bound_oneWaySplitSharpDigraph`,
  `exists_infinite_oneWaySplit_sharp`

## Source correspondence

- `main.tex` (`arXiv:2207.12157v1`), Section 5
  (`main.tex:431-553`):
  - `cor:T` (`main.tex:445-450`): `isQuasiKernel_singleton_of_maximal_inNeighborSet`,
    `isQuasiKernel_singleton_of_forall_inNeighborSet_subset`, `exists_maximal_inNeighborSet`.
  - `thm:split`, Part 1 (`main.tex:459-536`):
    `exists_quasiKernel_le_sqrt_bound_of_isOneWaySplit`,
    `exists_small_quasiKernel_of_isOneWaySplit`, `hasSmallQuasiKernel_of_isOneWaySplit`.
  - `thm:split`, Part 2 (`main.tex:461,539-552`): `oneWaySplitSharpDigraph`,
    `card_oneWaySplitSharpDigraph`, `isSinkFree_oneWaySplitSharpDigraph`,
    `isOneWaySplit_oneWaySplitSharpDigraph`, `le_ncard_of_isQuasiKernel_oneWaySplitSharpDigraph`,
    `exists_quasiKernel_eq_sqrt_bound_oneWaySplitSharpDigraph`,
    `exists_infinite_oneWaySplit_sharp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_12157

open Finset Function

/-! ### 1. Singleton Quasi-Kernels in Semicomplete Digraphs (`cor:T`) -/

section SemicompleteQuasiKernels

/-- **Lemma (`cor:T`, `main.tex:445-450`)**: in a semicomplete digraph `T`, every vertex `v` whose
open in-neighborhood `T.inNeighborSet v` is inclusion-maximal among all open in-neighborhoods
forms a singleton quasi-kernel `{v}` of `T`. -/
theorem isQuasiKernel_singleton_of_maximal_inNeighborSet {V : Type*} {T : Digraph V}
    (hT : IsSemicomplete T) {v : V}
    (hv : Maximal (fun S : Set V ↦ ∃ u : V, S = T.inNeighborSet u) (T.inNeighborSet v)) :
    T.IsQuasiKernel {v} := by
  rw [Digraph.isQuasiKernel_iff_forall]
  refine ⟨hT.1.isIndepSet_singleton v, fun u ↦ ?_⟩
  rcases eq_or_ne u v with rfl | huv
  · exact .inl rfl
  · by_cases h_uv : T.Adj u v
    · exact .inr (.inl ⟨v, rfl, h_uv⟩)
    · have h_vu : T.Adj v u := (hT.2 huv).resolve_left h_uv
      have hnsub : ¬ T.inNeighborSet v ⊆ T.inNeighborSet u := by
        intro hsub
        have hback : T.inNeighborSet u ⊆ T.inNeighborSet v := hv.le_of_ge ⟨u, rfl⟩ hsub
        exact hT.1 v (hback h_vu)
      rw [Set.not_subset] at hnsub
      obtain ⟨w, hwv, hwu⟩ := hnsub
      have hw_ne_u : w ≠ u := fun heq ↦ h_uv (heq ▸ hwv)
      have h_uw : T.Adj u w := (hT.2 hw_ne_u.symm).resolve_right
        fun h ↦ hwu (Digraph.mem_inNeighborSet_iff.mpr h)
      exact .inr (.inr ⟨w, h_uw, v, rfl, hwv⟩)

/-- Forall-subset form of `isQuasiKernel_singleton_of_maximal_inNeighborSet`: if `T` is
semicomplete and `T.inNeighborSet v ⊆ T.inNeighborSet u → T.inNeighborSet u ⊆ T.inNeighborSet v`
for every `u : V`, then `{v}` is a quasi-kernel of `T`. -/
theorem isQuasiKernel_singleton_of_forall_inNeighborSet_subset {V : Type*} {T : Digraph V}
    (hT : IsSemicomplete T) {v : V}
    (hv : ∀ u : V, T.inNeighborSet v ⊆ T.inNeighborSet u →
      T.inNeighborSet u ⊆ T.inNeighborSet v) :
    T.IsQuasiKernel {v} := by
  refine isQuasiKernel_singleton_of_maximal_inNeighborSet hT ⟨⟨v, rfl⟩, ?_⟩
  rintro S ⟨u, rfl⟩ hsub
  exact hv u hsub

/-- Every digraph on a finite nonempty vertex type admits a vertex `v` whose open in-neighborhood
is inclusion-maximal among all open in-neighborhoods. -/
theorem exists_maximal_inNeighborSet {V : Type*} [Finite V] [Nonempty V] (T : Digraph V) :
    ∃ v : V, Maximal (fun S : Set V ↦ ∃ u : V, S = T.inNeighborSet u) (T.inNeighborSet v) := by
  cases nonempty_fintype V
  classical
  obtain ⟨v, -, hvmax⟩ := Finset.exists_max_image (Finset.univ : Finset V) T.inDegree
    Finset.univ_nonempty
  refine ⟨v, ⟨v, rfl⟩, ?_⟩
  rintro S ⟨u, rfl⟩ hsub
  have hle : T.inDegree u ≤ T.inDegree v := hvmax u (Finset.mem_univ u)
  rw [Digraph.inDegree_def, Digraph.inDegree_def] at hle
  have heq : T.inNeighborSet v = T.inNeighborSet u :=
    Set.eq_of_subset_of_ncard_le hsub hle (Set.toFinite _)
  exact heq.symm.subset

/-- Every finite nonempty semicomplete digraph admits a singleton quasi-kernel `{v}`. -/
theorem exists_isQuasiKernel_singleton_of_isSemicomplete {V : Type*} [Finite V] [Nonempty V]
    {T : Digraph V} (hT : IsSemicomplete T) : ∃ v : V, T.IsQuasiKernel {v} :=
  let ⟨v, hv⟩ := exists_maximal_inNeighborSet T
  ⟨v, isQuasiKernel_singleton_of_maximal_inNeighborSet hT hv⟩

end SemicompleteQuasiKernels

/-! ### 2. Square-Root Upper Bound for One-Way Split Digraphs (`thm:split`, Part 1) -/

section OneWaySplitUpperBound

private lemma real_one_le_sqrt_bound (n : ℕ) :
    (1 : ℝ) ≤ ((n : ℝ) + 3) / 2 - Real.sqrt (n : ℝ) := by
  have hsq : 0 ≤ (Real.sqrt (n : ℝ) - 1) ^ 2 := sq_nonneg _
  have hsqrt : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  nlinarith

private lemma real_sqrt_le_half_add_div (n y : ℕ) (hy : 0 < y) :
    Real.sqrt (n : ℝ) ≤ (y : ℝ) / 2 + (n : ℝ) / (2 * (y : ℝ)) := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy
  have hy_ne : (y : ℝ) ≠ 0 := hy_pos.ne'
  have hdiv_nonneg : 0 ≤ (n : ℝ) / (y : ℝ) := div_nonneg (Nat.cast_nonneg n) hy_pos.le
  have hsq : 0 ≤ (Real.sqrt (y : ℝ) - Real.sqrt ((n : ℝ) / (y : ℝ))) ^ 2 := sq_nonneg _
  have ha : Real.sqrt (y : ℝ) ^ 2 = (y : ℝ) := Real.sq_sqrt hy_pos.le
  have hb : Real.sqrt ((n : ℝ) / (y : ℝ)) ^ 2 = (n : ℝ) / (y : ℝ) := Real.sq_sqrt hdiv_nonneg
  have hab : Real.sqrt (y : ℝ) * Real.sqrt ((n : ℝ) / (y : ℝ)) = Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_mul hy_pos.le, mul_div_cancel₀ _ hy_ne]
  have hexp : (Real.sqrt (y : ℝ) - Real.sqrt ((n : ℝ) / (y : ℝ))) ^ 2 =
      (y : ℝ) - 2 * Real.sqrt (n : ℝ) + (n : ℝ) / (y : ℝ) := by
    rw [sub_sq, ha, hb, mul_assoc, hab]
  have hdiv2 : (n : ℝ) / (2 * (y : ℝ)) = ((n : ℝ) / (y : ℝ)) / 2 := by ring
  linarith

private lemma card_pair_ne_eq {α : Type*} [DecidableEq α] (S : Finset α) :
    #{p ∈ S ×ˢ S | p.1 ≠ p.2} = S.card * (S.card - 1) := by
  have hsplit : #{p ∈ S ×ˢ S | p.1 = p.2} + #{p ∈ S ×ˢ S | p.1 ≠ p.2} = (S ×ˢ S).card := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂ h₁)]
    congr 1; ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]; tauto
  have hdiag : #{p ∈ S ×ˢ S | p.1 = p.2} = S.card := by
    refine (Finset.card_bij (fun a _ ↦ (a, a))
      (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩)
      (fun _ _ _ _ h ↦ congrArg Prod.fst h) ?_).symm
    rintro ⟨a, b⟩ hmem
    rw [Finset.mem_filter, Finset.mem_product] at hmem
    exact ⟨a, hmem.1.1, Prod.ext rfl hmem.2⟩
  have hmul : S.card + S.card * (S.card - 1) = (S ×ˢ S).card := by
    rw [Finset.card_product]
    cases S.card with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring
  omega

private lemma two_mul_arcCount_lower_bound {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    {D : Digraph B} (hD : IsSemicomplete D) (v : A → B) :
    let H : Digraph A := ⟨fun x₁ x₂ ↦ x₁ ≠ x₂ ∧ (v x₁ = v x₂ ∨ D.Adj (v x₁) (v x₂))⟩
    Fintype.card A * (Fintype.card A - 1) +
        ∑ y : B, #{x : A | v x = y} * (#{x : A | v x = y} - 1) ≤
      2 * H.arcCount := by
  classical
  intro H
  let P : Finset (A × A) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hP_card : P.card = Fintype.card A * (Fintype.card A - 1) := by
    simpa [P, Finset.univ_product_univ] using card_pair_ne_eq (Finset.univ : Finset A)
  have hH_fwd : ∑ p ∈ P, (if H.Adj p.1 p.2 then 1 else 0) = H.arcCount := by
    rw [Digraph.arcCount_eq_card_filter, ← Finset.card_filter]
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
  have hH_bwd : ∑ p ∈ P, (if H.Adj p.2 p.1 then 1 else 0) = H.arcCount := by
    rw [← hH_fwd]
    refine Finset.sum_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.symm⟩)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.symm⟩,
        Prod.swap_swap p⟩)
      (fun _ _ ↦ rfl)
  have hR_sum : ∑ p ∈ P, (if v p.1 = v p.2 then 1 else 0) =
      ∑ y : B, #{x : A | v x = y} * (#{x : A | v x = y} - 1) := by
    rw [← Finset.card_filter]
    let R : B → Finset A := fun y ↦ Finset.univ.filter fun x ↦ v x = y
    have hfilt : P.filter (fun p ↦ v p.1 = v p.2) =
        (Finset.univ : Finset B).biUnion fun y ↦ (R y ×ˢ R y).filter fun p ↦ p.1 ≠ p.2 := by
      ext ⟨x₁, x₂⟩
      simp only [P, R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product]
      constructor
      · rintro ⟨hne, heq⟩
        exact ⟨v x₁, ⟨⟨rfl, heq.symm⟩, hne⟩⟩
      · rintro ⟨y, ⟨hx₁, hx₂⟩, hne⟩
        exact ⟨hne, hx₁.trans hx₂.symm⟩
    rw [hfilt, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      exact card_pair_ne_eq (R y)
    · intro y₁ _ y₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro ⟨x₁, x₂⟩ h₁ h₂
      simp only [R, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h₁ h₂
      exact hne (h₁.1.1.symm.trans h₂.1.1)
  have hpt : ∀ p ∈ P, 1 + (if v p.1 = v p.2 then 1 else 0) ≤
      (if H.Adj p.1 p.2 then 1 else 0) + (if H.Adj p.2 p.1 then 1 else 0) := by
    intro ⟨x₁, x₂⟩ hp
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_cases hv : v x₁ = v x₂
    · have h12 : H.Adj x₁ x₂ := ⟨hp, .inl hv⟩
      have h21 : H.Adj x₂ x₁ := ⟨hp.symm, .inl hv.symm⟩
      simp [hv, h12, h21]
    · rcases hD.2 hv with hadj | hadj
      · have h12 : H.Adj x₁ x₂ := ⟨hp, .inr hadj⟩
        simp only [hv, ↓reduceIte, h12]
        omega
      · have h21 : H.Adj x₂ x₁ := ⟨hp.symm, .inr hadj⟩
        simp only [hv, ↓reduceIte, h21]
        omega
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum
  rw [hP_card, hR_sum, hH_fwd, hH_bwd, ← two_mul] at hsum
  exact hsum

private lemma exists_inDegree_ge_of_arcCount_lower_bound {A B : Type*} [Fintype A] [Nonempty A]
    [Fintype B] [DecidableEq B] {H : Digraph A} (v : A → B)
    (hcard : Fintype.card A * (Fintype.card A - 1) +
        ∑ y : B, #{x : A | v x = y} * (#{x : A | v x = y} - 1) ≤ 2 * H.arcCount) :
    ∃ x : A, ((Fintype.card A : ℝ) - 1) / 2 +
        ((Fintype.card A : ℝ) / (Fintype.card B : ℝ) - 1) / 2 ≤ (H.inDegree x : ℝ) := by
  have : Nonempty B := ⟨v (Classical.arbitrary A)⟩
  have hA_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hB_pos : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hB_ne : (Fintype.card B : ℝ) ≠ 0 := hB_pos.ne'
  let r : B → ℝ := fun y ↦ (#{x : A | v x = y} : ℝ)
  have hr_sum : ∑ y : B, r y = (Fintype.card A : ℝ) := by
    have hnat : ∑ y : B, #{x : A | v x = y} = Fintype.card A := by
      simpa using (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset A))
        (t := (Finset.univ : Finset B)) (f := v) (fun x _ ↦ Finset.mem_univ (v x))).symm
    dsimp only [r]
    exact_mod_cast hnat
  have hcs_mul : (Fintype.card A : ℝ) ^ 2 ≤ (Fintype.card B : ℝ) * ∑ y : B, r y ^ 2 := by
    simpa [hr_sum] using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset B)) (f := r))
  have hcs : (Fintype.card A : ℝ) ^ 2 / (Fintype.card B : ℝ) ≤ ∑ y : B, r y ^ 2 :=
    (div_le_iff₀' hB_pos).mpr hcs_mul
  have hnat_mul_sub : ∀ c : ℕ, ((c * (c - 1) : ℕ) : ℝ) = (c : ℝ) * ((c : ℝ) - 1) := by
    intro c
    cases c with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
  have hcast : (Fintype.card A : ℝ) * ((Fintype.card A : ℝ) - 1) +
      ∑ y : B, (r y ^ 2 - r y) ≤ 2 * ∑ x : A, (H.inDegree x : ℝ) := by
    have hcast0 : ((Fintype.card A * (Fintype.card A - 1) +
        ∑ y : B, #{x : A | v x = y} * (#{x : A | v x = y} - 1) : ℕ) : ℝ) ≤
        ((2 * H.arcCount : ℕ) : ℝ) := by exact_mod_cast hcard
    rw [Nat.cast_add, Nat.cast_sum, hnat_mul_sub, Nat.cast_mul, Nat.cast_ofNat,
      ← H.sum_inDegree_eq_arcCount, Nat.cast_sum] at hcast0
    have hsum_eq' : ∑ y : B, ((#{x : A | v x = y} * (#{x : A | v x = y} - 1) : ℕ) : ℝ) =
        ∑ y : B, (r y ^ 2 - r y) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hnat_mul_sub]
      dsimp only [r]
      ring
    rw [hsum_eq'] at hcast0
    exact hcast0
  have hsum_eq : ∑ y : B, (r y ^ 2 - r y) = (∑ y : B, r y ^ 2) - (Fintype.card A : ℝ) := by
    rw [Finset.sum_sub_distrib, hr_sum]
  rw [hsum_eq] at hcast
  have hlower : (Fintype.card A : ℝ) * ((Fintype.card A : ℝ) - 1) +
      ((Fintype.card A : ℝ) ^ 2 / (Fintype.card B : ℝ) - (Fintype.card A : ℝ)) ≤
      2 * ∑ x : A, (H.inDegree x : ℝ) := by linarith
  by_contra! hlt
  have hsum_lt : ∑ x : A, (H.inDegree x : ℝ) <
      (Fintype.card A : ℝ) * (((Fintype.card A : ℝ) - 1) / 2 +
        ((Fintype.card A : ℝ) / (Fintype.card B : ℝ) - 1) / 2) := by
    have h := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := A))
      (fun x _ ↦ hlt x)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    exact h
  have halg : 2 * ((Fintype.card A : ℝ) * (((Fintype.card A : ℝ) - 1) / 2 +
      ((Fintype.card A : ℝ) / (Fintype.card B : ℝ) - 1) / 2)) =
      (Fintype.card A : ℝ) * ((Fintype.card A : ℝ) - 1) +
        ((Fintype.card A : ℝ) ^ 2 / (Fintype.card B : ℝ) - (Fintype.card A : ℝ)) := by
    field_simp
  linarith

/-- **Theorem (`thm:split`, Part 1, `main.tex:459-536`)**: every finite sink-free one-way split
digraph `D` of order `n` has a quasi-kernel `Q` of size at most `(n + 3) / 2 - √n`. -/
theorem exists_quasiKernel_le_sqrt_bound_of_isOneWaySplit {V : Type*} [Fintype V]
    {D : Digraph V} (hD_sf : D.IsSinkFree) (hD_split : IsOneWaySplit D) :
    ∃ Q : Set V, D.IsQuasiKernel Q ∧
      (Q.ncard : ℝ) ≤ ((Fintype.card V : ℝ) + 3) / 2 - Real.sqrt (Fintype.card V : ℝ) := by
  classical
  by_cases hem : IsEmpty V
  · refine ⟨∅, Digraph.isQuasiKernel_empty_iff.mpr hem, ?_⟩
    simp only [Set.ncard_empty, Nat.cast_zero, Fintype.card_eq_zero, zero_add, Real.sqrt_zero,
      sub_zero]
    norm_num
  · rw [not_isEmpty_iff] at hem
    obtain ⟨X, Y, hXY⟩ := hD_split
    have hD_loop : D.IsLoopless := hXY.isLoopless
    have hY_ne : Y.Nonempty := by
      obtain ⟨v₀⟩ := hem
      obtain ⟨w, hvw⟩ := (Digraph.isSinkFree_iff.mp hD_sf) v₀
      have hv₀_mem : v₀ ∈ X ∪ Y := hXY.2.1 ▸ Set.mem_univ v₀
      have hw_mem : w ∈ X ∪ Y := hXY.2.1 ▸ Set.mem_univ w
      rcases hw_mem with hwX | hwY
      · rcases hv₀_mem with hv₀X | hv₀Y
        · exact (hXY.2.2.1 hv₀X hwX hvw).elim
        · exact (hXY.2.2.2.2 hv₀Y hwX hvw).elim
      · exact ⟨w, hwY⟩
    by_cases hX_empty : X = ∅
    · have hY_univ : Y = Set.univ := by simpa [hX_empty] using hXY.2.1
      have hD_semi : IsSemicomplete D := by
        refine ⟨hD_loop, fun u v huv ↦ ?_⟩
        have huY : u ∈ Y := hY_univ ▸ Set.mem_univ u
        have hvY : v ∈ Y := hY_univ ▸ Set.mem_univ v
        have hne : (⟨u, huY⟩ : Y) ≠ ⟨v, hvY⟩ := fun h ↦ huv (congrArg Subtype.val h)
        simpa [Digraph.induce_adj] using hXY.2.2.2.1.2 hne
      obtain ⟨y, hy⟩ := exists_isQuasiKernel_singleton_of_isSemicomplete hD_semi
      refine ⟨{y}, hy, ?_⟩
      simpa [Set.ncard_singleton] using real_one_le_sqrt_bound (Fintype.card V)
    · have hX_ne : X.Nonempty := Set.nonempty_iff_ne_empty.mpr hX_empty
      have : Nonempty X := hX_ne.coe_sort
      have : Nonempty Y := hY_ne.coe_sort
      have hv_ex : ∀ x : X, ∃ y : Y, D.Adj x.1 y.1 := by
        intro x
        obtain ⟨w, hxw⟩ := (Digraph.isSinkFree_iff.mp hD_sf) x.1
        rcases (hXY.2.1 ▸ Set.mem_univ w : w ∈ X ∪ Y) with hwX | hwY
        · exact (hXY.2.2.1 x.2 hwX hxw).elim
        · exact ⟨⟨w, hwY⟩, hxw⟩
      let v : X → Y := fun x ↦ Classical.choose (hv_ex x)
      have hv_adj : ∀ x : X, D.Adj x.1 (v x).1 := fun x ↦ Classical.choose_spec (hv_ex x)
      let H : Digraph X :=
        ⟨fun x₁ x₂ ↦ x₁ ≠ x₂ ∧ (v x₁ = v x₂ ∨ (D.induce Y).Adj (v x₁) (v x₂))⟩
      have hH_loop : H.IsLoopless := fun x hx ↦ hx.1 rfl
      have hH_arc := two_mul_arcCount_lower_bound (A := X) (B := Y) hXY.2.2.2.1 v
      obtain ⟨x, hx_deg⟩ := exists_inDegree_ge_of_arcCount_lower_bound (H := H) v hH_arc
      let S_Y : Finset Y := Finset.univ.filter fun y' ↦
        ∀ z : Y, (z = v x ∨ D.Adj z.1 (v x).1) → (z = y' ∨ D.Adj z.1 y'.1)
      have hS_Y : S_Y.Nonempty := ⟨v x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hz ↦ hz⟩⟩
      obtain ⟨y, hy_mem, hy_max⟩ := Finset.exists_max_image S_Y
        (fun y' ↦ #{z : Y | D.Adj z.1 y'.1}) hS_Y
      have hy_S : ∀ z : Y, (z = v x ∨ D.Adj z.1 (v x).1) → (z = y ∨ D.Adj z.1 y.1) :=
        (Finset.mem_filter.mp hy_mem).2
      have hy_qk : (D.induce Y).IsQuasiKernel {y} := by
        refine isQuasiKernel_singleton_of_forall_inNeighborSet_subset hXY.2.2.2.1 fun u hsub ↦ ?_
        have hyu : y = u ∨ D.Adj y.1 u.1 := by
          by_cases heq : y = u
          · exact .inl heq
          · rcases hXY.2.2.2.1.2 heq with hyu | huy
            · exact .inr (Digraph.induce_adj.mp hyu)
            · exfalso
              have hu_in : u ∈ (D.induce Y).inNeighborSet u := hsub huy
              exact hD_loop u.1 (Digraph.induce_adj.mp hu_in)
        have hu_mem : u ∈ S_Y := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz ↦ ?_⟩
          rcases hy_S z hz with rfl | hzy
          · exact hyu
          · exact .inr (Digraph.induce_adj.mp (hsub (Digraph.induce_adj.mpr hzy)))
        have hcard_le : #{z : Y | D.Adj z.1 u.1} ≤ #{z : Y | D.Adj z.1 y.1} := hy_max u hu_mem
        have hsub_fin : (Finset.univ.filter fun z : Y ↦ D.Adj z.1 y.1) ⊆
            (Finset.univ.filter fun z : Y ↦ D.Adj z.1 u.1) := by
          intro z hz
          rw [Finset.mem_filter] at hz ⊢
          exact ⟨Finset.mem_univ _, Digraph.induce_adj.mp (hsub (Digraph.induce_adj.mpr hz.2))⟩
        have heq_fin := Finset.eq_of_subset_of_card_le hsub_fin hcard_le
        intro z hzu
        have hz_mem : z ∈ Finset.univ.filter fun z : Y ↦ D.Adj z.1 u.1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Digraph.induce_adj.mp hzu⟩
        rw [← heq_fin, Finset.mem_filter] at hz_mem
        exact Digraph.induce_adj.mpr hz_mem.2
      let Q : Set V :=
        {y.1} ∪ (X \ (D.closedInNeighborSet {y.1} ∪ D.twoStepInNeighborSet {y.1}))
      have hQ_qk : D.IsQuasiKernel Q := by
        rw [Digraph.isQuasiKernel_iff_forall]
        refine ⟨fun a ha b hb hab ↦ ?_, fun w ↦ ?_⟩
        · rcases ha with rfl | ⟨haX, haN⟩ <;> rcases hb with rfl | ⟨hbX, hbN⟩
          · exact hD_loop _ hab
          · exact hXY.2.2.2.2 y.2 hbX hab
          · exact haN (.inl (Digraph.mem_closedInNeighborSet_iff.mpr (.inr ⟨y.1, rfl, hab⟩)))
          · exact hXY.2.2.1 haX hbX hab
        · rcases (hXY.2.1 ▸ Set.mem_univ w : w ∈ X ∪ Y) with hwX | hwY
          · by_cases hwN : w ∈ D.closedInNeighborSet {y.1} ∪ D.twoStepInNeighborSet {y.1}
            · have hmem : w ∈ D.closedTwoStepInNeighborSet {y.1} := by
                simpa only [Digraph.closedTwoStepInNeighborSet_def] using hwN
              have hmemQ : w ∈ D.closedTwoStepInNeighborSet Q :=
                Digraph.closedTwoStepInNeighborSet_mono
                  (Set.singleton_subset_iff.mpr (show y.1 ∈ Q from .inl rfl)) hmem
              simpa only [Digraph.mem_closedTwoStepInNeighborSet_iff] using hmemQ
            · exact .inl (.inr ⟨hwX, hwN⟩)
          · rcases (Digraph.isQuasiKernel_iff_forall.mp hy_qk).2 ⟨w, hwY⟩ with
              hw_eq | ⟨q, hq, hwq⟩ | ⟨z, hwz, q, hq, hzq⟩
            · have heq : w = y.1 := congrArg Subtype.val hw_eq
              exact .inl (.inl heq)
            · rw [Set.mem_singleton_iff.mp hq] at hwq
              exact .inr (.inl ⟨y.1, .inl rfl, Digraph.induce_adj.mp hwq⟩)
            · rw [Set.mem_singleton_iff.mp hq] at hzq
              exact .inr (.inr ⟨z.1, Digraph.induce_adj.mp hwz, y.1, .inl rfl,
                Digraph.induce_adj.mp hzq⟩)
      refine ⟨Q, hQ_qk, ?_⟩
      have hclosed_y : ∀ u : X, u.1 ∈ D.closedTwoStepInNeighborSet {y.1} → u.1 ∉ Q := by
        intro u hu huQ
        rcases huQ with hu_eq | ⟨_, huN⟩
        · exact (Set.disjoint_left.mp hXY.1) u.2 (hu_eq ▸ y.2)
        · exact huN (by simpa only [Digraph.closedTwoStepInNeighborSet_def] using hu)
      have hx_not_Q : x.1 ∉ Q := by
        refine hclosed_y x (Digraph.mem_closedTwoStepInNeighborSet_iff.mpr ?_)
        rcases hy_S (v x) (.inl rfl) with hv_eq | hvy
        · exact .inr (.inl ⟨y.1, rfl, hv_eq ▸ hv_adj x⟩)
        · exact .inr (.inr ⟨(v x).1, hv_adj x, y.1, rfl, hvy⟩)
      have hin_not_Q : ∀ u ∈ H.inNeighborSet x, u.1 ∉ Q := by
        intro u hu
        refine hclosed_y u (Digraph.mem_closedTwoStepInNeighborSet_iff.mpr ?_)
        have hu_adj : H.Adj u x := hu
        have hvu : v u = v x ∨ D.Adj (v u).1 (v x).1 :=
          hu_adj.2.elim .inl fun hadj ↦ .inr (Digraph.induce_adj.mp hadj)
        rcases hy_S (v u) hvu with hv_eq | hvy
        · exact .inr (.inl ⟨y.1, rfl, hv_eq ▸ hv_adj u⟩)
        · exact .inr (.inr ⟨(v u).1, hv_adj u, y.1, rfl, hvy⟩)
      let B : Set V := Subtype.val '' insert x (H.inNeighborSet x)
      have hB_sub_X : B ⊆ X := by
        rintro _ ⟨u, _, rfl⟩
        exact u.2
      have hQ_sub : Q ⊆ insert y.1 (X \ B) := by
        intro q hq
        rcases hq with rfl | ⟨hqX, hqN⟩
        · exact Set.mem_insert _ _
        · refine Set.mem_insert_of_mem _ ⟨hqX, ?_⟩
          rintro ⟨u, hu, rfl⟩
          have huQ : u.1 ∈ Q := .inr ⟨hqX, hqN⟩
          rcases hu with rfl | hu_in
          · exact hx_not_Q huQ
          · exact hin_not_Q u hu_in huQ
      have hB_ncard : B.ncard = 1 + H.inDegree x := by
        rw [Set.ncard_image_of_injective _ Subtype.val_injective,
          Set.ncard_insert_of_notMem (hH_loop x), Digraph.inDegree_def, add_comm]
      have hB_le_X : B.ncard ≤ X.ncard := Set.ncard_le_ncard hB_sub_X (Set.toFinite X)
      have hX_ncard : X.ncard = Fintype.card X :=
        Nat.card_coe_set_eq X ▸ Nat.card_eq_fintype_card
      have hY_ncard : Y.ncard = Fintype.card Y :=
        Nat.card_coe_set_eq Y ▸ Nat.card_eq_fintype_card
      have hXY_card : Fintype.card X + Fintype.card Y = Fintype.card V := by
        rw [← hX_ncard, ← hY_ncard, ← Set.ncard_union_eq hXY.1 (Set.toFinite X) (Set.toFinite Y),
          hXY.2.1, Set.ncard_univ, Nat.card_eq_fintype_card]
      have hQ_ncard : Q.ncard ≤ 1 + (Fintype.card X - (1 + H.inDegree x)) := by
        calc
          Q.ncard ≤ (insert y.1 (X \ B)).ncard := Set.ncard_le_ncard hQ_sub (Set.toFinite _)
          _ ≤ (X \ B).ncard + 1 := Set.ncard_insert_le _ _
          _ = 1 + (X.ncard - B.ncard) := by rw [add_comm, Set.ncard_sdiff hB_sub_X]
          _ = 1 + (Fintype.card X - (1 + H.inDegree x)) := by rw [hX_ncard, hB_ncard]
      have hle_X : 1 + H.inDegree x ≤ Fintype.card X := by linarith [hB_ncard, hB_le_X, hX_ncard]
      have hQ_real : (Q.ncard : ℝ) ≤ 1 + ((Fintype.card X : ℝ) - (1 + (H.inDegree x : ℝ))) := by
        have h1 : (Q.ncard : ℝ) ≤ (1 + (Fintype.card X - (1 + H.inDegree x)) : ℕ) := by
          exact_mod_cast hQ_ncard
        rwa [Nat.cast_add, Nat.cast_one, Nat.cast_sub hle_X, Nat.cast_add, Nat.cast_one] at h1
      have hX_real : (Fintype.card X : ℝ) = (Fintype.card V : ℝ) - (Fintype.card Y : ℝ) := by
        have h1 : (Fintype.card X : ℝ) + (Fintype.card Y : ℝ) = (Fintype.card V : ℝ) := by
          exact_mod_cast hXY_card
        linarith
      have hY_ne0 : (Fintype.card Y : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
      have hsqrt_le :=
        real_sqrt_le_half_add_div (Fintype.card V) (Fintype.card Y) Fintype.card_pos
      have halg : 1 + ((Fintype.card X : ℝ) -
          (1 + (((Fintype.card X : ℝ) - 1) / 2 +
            ((Fintype.card X : ℝ) / (Fintype.card Y : ℝ) - 1) / 2))) =
          ((Fintype.card V : ℝ) + 3) / 2 -
            ((Fintype.card Y : ℝ) / 2 + (Fintype.card V : ℝ) / (2 * (Fintype.card Y : ℝ))) := by
        rw [hX_real]; field_simp; ring
      linarith

/-- Every finite sink-free one-way split digraph has a small quasi-kernel
(`IsSmallQuasiKernel`). -/
theorem exists_small_quasiKernel_of_isOneWaySplit {V : Type*} [Finite V] {D : Digraph V}
    (hD_sf : D.IsSinkFree) (hD_split : IsOneWaySplit D) :
    ∃ Q : Set V, IsSmallQuasiKernel D Q := by
  cases nonempty_fintype V
  by_cases h3 : 3 ≤ Fintype.card V
  · obtain ⟨Q, hQ, hcard⟩ := exists_quasiKernel_le_sqrt_bound_of_isOneWaySplit hD_sf hD_split
    have hsqrt : (3 : ℝ) / 2 ≤ Real.sqrt (Fintype.card V : ℝ) := by
      have h9 : (9 : ℝ) / 4 ≤ (Fintype.card V : ℝ) := by
        have h : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h3
        linarith
      have h32 : (3 : ℝ) / 2 = Real.sqrt ((9 : ℝ) / 4) := by
        rw [Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
          Real.sqrt_sq (by norm_num)]
      rw [h32]
      exact Real.sqrt_le_sqrt h9
    refine ⟨Q, (isSmallQuasiKernel_iff_real).mpr ⟨hQ, ?_⟩⟩
    rw [Nat.card_eq_fintype_card]; linarith
  · have hlt : Fintype.card V ≤ 2 := by omega
    rcases Nat.lt_trichotomy (Fintype.card V) 1 with h0 | h1 | _
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
      exact ⟨∅, Digraph.isQuasiKernel_empty_iff.mpr inferInstance, by simp⟩
    · exfalso
      have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v⟩ := ‹Nonempty V›
      obtain ⟨w, hvw⟩ := (Digraph.isSinkFree_iff.mp hD_sf) v
      rw [Subsingleton.elim w v] at hvw
      exact hD_split.isLoopless v hvw
    · have hcard2 : Fintype.card V = 2 := by omega
      obtain ⟨X, Y, hXY⟩ := hD_split
      have hX_empty : X = ∅ := by
        by_contra hne
        obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
        obtain ⟨y, hxy⟩ := (Digraph.isSinkFree_iff.mp hD_sf) x
        have hyX : y ∉ X := fun hy ↦ hXY.2.2.1 hx hy hxy
        have hyY : y ∈ Y := (hXY.2.1 ▸ Set.mem_univ y).resolve_left hyX
        obtain ⟨z, hyz⟩ := (Digraph.isSinkFree_iff.mp hD_sf) y
        have hz_ne_y : z ≠ y := fun heq ↦ hXY.isLoopless y (heq ▸ hyz)
        have hzX : z ∉ X := fun hz ↦ hXY.2.2.2.2 hyY hz hyz
        have hzY : z ∈ Y := (hXY.2.1 ▸ Set.mem_univ z).resolve_left hzX
        have hsub3 : ({x, y, z} : Set V).ncard = 3 := by
          have hx_ne_y : x ≠ y := fun heq ↦ hyX (heq ▸ hx)
          have hx_ne_z : x ≠ z := fun heq ↦ hzX (heq ▸ hx)
          rw [Set.ncard_insert_of_notMem (by simp [hx_ne_y, hx_ne_z]),
            Set.ncard_pair hz_ne_y.symm]
        have hle2 : ({x, y, z} : Set V).ncard ≤ Fintype.card V := by
          have h := Set.ncard_le_ncard (Set.subset_univ ({x, y, z} : Set V)) (Set.toFinite _)
          rwa [Set.ncard_univ, Nat.card_eq_fintype_card] at h
        omega
      have hY_univ : Y = Set.univ := by simpa [hX_empty] using hXY.2.1
      have hD_semi : IsSemicomplete D := by
        refine ⟨hXY.isLoopless, fun u v huv ↦ ?_⟩
        have huY : u ∈ Y := hY_univ ▸ Set.mem_univ u
        have hvY : v ∈ Y := hY_univ ▸ Set.mem_univ v
        have hne : (⟨u, huY⟩ : Y) ≠ ⟨v, hvY⟩ := fun h ↦ huv (congrArg Subtype.val h)
        simpa [Digraph.induce_adj] using hXY.2.2.2.1.2 hne
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨q, hq⟩ := exists_isQuasiKernel_singleton_of_isSemicomplete hD_semi
      refine ⟨{q}, hq, ?_⟩
      rw [Set.ncard_singleton, Nat.card_eq_fintype_card, hcard2]

/-- Every finite one-way split digraph satisfies `D.HasSmallQuasiKernel (1 / 2)`. -/
theorem hasSmallQuasiKernel_of_isOneWaySplit {V : Type*} [Finite V] {D : Digraph V}
    (hD_split : IsOneWaySplit D) : D.HasSmallQuasiKernel (1 / 2) := by
  cases nonempty_fintype V
  rw [Digraph.hasSmallQuasiKernel_iff]
  intro hD_sf
  obtain ⟨Q, hQ, hcard⟩ := exists_small_quasiKernel_of_isOneWaySplit hD_sf hD_split
  refine ⟨Q, hQ, ?_⟩
  rw [Nat.card_eq_fintype_card]
  have hr : (2 : ℝ) * (Q.ncard : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (Nat.card_eq_fintype_card (α := V) ▸ hcard)
  linarith

end OneWaySplitUpperBound

/-! ### 3. Infinite Sharpness Family (`thm:split`, Part 2) -/

section OneWaySplitSharpness

/-- The `(2 * k + 1) ^ 2`-vertex one-way split digraph `D_k` (`main.tex:539-542`), built from
the `k`-regular rotational tournament `Digraph.rotationalTournament k` on `Fin (2 * k + 1)` by
attaching `2 * k` pending sources into each vertex `v` of the tournament. -/
@[expose] def oneWaySplitSharpDigraph (k : ℕ) :
    Digraph (Fin (2 * k + 1) ⊕ (Fin (2 * k + 1) × Fin (2 * k))) where
  Adj a b := match a, b with
    | .inl u, .inl v => (Digraph.rotationalTournament k).Adj u v
    | .inr p, .inl w => p.1 = w
    | _, _ => False

/-- Definitional unfolding of `oneWaySplitSharpDigraph`. -/
lemma oneWaySplitSharpDigraph_def (k : ℕ) :
    oneWaySplitSharpDigraph k =
      ⟨fun a b ↦ match a, b with
        | .inl u, .inl v => (Digraph.rotationalTournament k).Adj u v
        | .inr p, .inl w => p.1 = w
        | _, _ => False⟩ := rfl

/-- Adjacency between two tournament vertices of `oneWaySplitSharpDigraph k`. -/
@[simp] theorem oneWaySplitSharpDigraph_adj_inl_inl (k : ℕ) (u v : Fin (2 * k + 1)) :
    (oneWaySplitSharpDigraph k).Adj (.inl u) (.inl v) ↔
      (Digraph.rotationalTournament k).Adj u v := .rfl

/-- Adjacency from a pending source `.inr p` to a tournament vertex `.inl w`. -/
@[simp] theorem oneWaySplitSharpDigraph_adj_inr_inl (k : ℕ)
    (p : Fin (2 * k + 1) × Fin (2 * k)) (w : Fin (2 * k + 1)) :
    (oneWaySplitSharpDigraph k).Adj (.inr p) (.inl w) ↔ p.1 = w := .rfl

/-- No arc leaves a tournament vertex `.inl u` to a pending source `.inr p`. -/
@[simp] theorem oneWaySplitSharpDigraph_adj_inl_inr (k : ℕ) (u : Fin (2 * k + 1))
    (p : Fin (2 * k + 1) × Fin (2 * k)) :
    ¬ (oneWaySplitSharpDigraph k).Adj (.inl u) (.inr p) := id

/-- No arc connects two pending sources `.inr p` and `.inr q`. -/
@[simp] theorem oneWaySplitSharpDigraph_adj_inr_inr (k : ℕ)
    (p q : Fin (2 * k + 1) × Fin (2 * k)) :
    ¬ (oneWaySplitSharpDigraph k).Adj (.inr p) (.inr q) := id

/-- The order of `oneWaySplitSharpDigraph k` is `(2 * k + 1) ^ 2`. -/
theorem card_oneWaySplitSharpDigraph (k : ℕ) :
    Fintype.card (Fin (2 * k + 1) ⊕ (Fin (2 * k + 1) × Fin (2 * k))) = (2 * k + 1) ^ 2 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

/-- `oneWaySplitSharpDigraph k` is loopless for every `k : ℕ`. -/
theorem isLoopless_oneWaySplitSharpDigraph (k : ℕ) : (oneWaySplitSharpDigraph k).IsLoopless := by
  rintro (u | p) h
  · exact (Digraph.isTournament_rotationalTournament k).isLoopless u h
  · exact oneWaySplitSharpDigraph_adj_inr_inr k p p h

/-- For every `k ≥ 1`, `oneWaySplitSharpDigraph k` is sink-free. -/
theorem isSinkFree_oneWaySplitSharpDigraph {k : ℕ} (hk : 1 ≤ k) :
    (oneWaySplitSharpDigraph k).IsSinkFree := by
  rw [Digraph.isSinkFree_iff]
  rintro (u | ⟨v, i⟩)
  · have hpos : 0 < (Digraph.rotationalTournament k).outDegree u := by
      rw [Digraph.outDegree_rotationalTournament]; omega
    obtain ⟨w, huw⟩ := Digraph.outDegree_pos_iff.mp hpos
    exact ⟨.inl w, (oneWaySplitSharpDigraph_adj_inl_inl k u w).mpr huw⟩
  · exact ⟨.inl v, (oneWaySplitSharpDigraph_adj_inr_inl k (v, i) v).mpr rfl⟩

/-- `oneWaySplitSharpDigraph k` is a one-way split digraph for every `k : ℕ`. -/
theorem isOneWaySplit_oneWaySplitSharpDigraph (k : ℕ) :
    IsOneWaySplit (oneWaySplitSharpDigraph k) := by
  let V := Fin (2 * k + 1) ⊕ (Fin (2 * k + 1) × Fin (2 * k))
  let X : Set V := Set.range Sum.inr
  let Y : Set V := Set.range Sum.inl
  refine ⟨X, Y, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨u, h⟩; cases h
  · ext (u | p) <;> simp only [Set.mem_union, Set.mem_univ, iff_true, X, Y, Set.mem_range]
    · exact .inr ⟨u, rfl⟩
    · exact .inl ⟨p, rfl⟩
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hpq
    exact oneWaySplitSharpDigraph_adj_inr_inr k p q hpq
  · refine ⟨(isLoopless_oneWaySplitSharpDigraph k).induce Y, ?_⟩
    rintro ⟨_, u, rfl⟩ ⟨_, v, rfl⟩ hne
    have huv : u ≠ v := fun h ↦ hne (congrArg (fun x ↦ (⟨.inl x, x, rfl⟩ : Y)) h)
    rcases (Digraph.isTournament_rotationalTournament k).adj_or_adj huv with hadj | hadj
    · exact .inl (Digraph.induce_adj.mpr ((oneWaySplitSharpDigraph_adj_inl_inl k u v).mpr hadj))
    · exact .inr (Digraph.induce_adj.mpr ((oneWaySplitSharpDigraph_adj_inl_inl k v u).mpr hadj))
  · rintro _ ⟨u, rfl⟩ _ ⟨p, rfl⟩ h
    exact oneWaySplitSharpDigraph_adj_inl_inr k u p h

/-- **Sharpness lower bound (`main.tex:544-545`)**: every quasi-kernel of
`oneWaySplitSharpDigraph k` has cardinality at least `2 * k ^ 2 + 1`. -/
theorem le_ncard_of_isQuasiKernel_oneWaySplitSharpDigraph (k : ℕ)
    {Q : Set (Fin (2 * k + 1) ⊕ (Fin (2 * k + 1) × Fin (2 * k)))}
    (hQ : (oneWaySplitSharpDigraph k).IsQuasiKernel Q) :
    2 * k ^ 2 + 1 ≤ Q.ncard := by
  classical
  have hQ_T : ∃ v : Fin (2 * k + 1), Sum.inl v ∈ Q := by
    let u₀ : Fin (2 * k + 1) := ⟨0, Nat.succ_pos _⟩
    rcases (Digraph.isQuasiKernel_iff_forall.mp hQ).2 (.inl u₀) with
      hu₀ | ⟨q, hqQ, huq⟩ | ⟨w, huw, q, hqQ, hwq⟩
    · exact ⟨u₀, hu₀⟩
    · rcases q with v | p
      · exact ⟨v, hqQ⟩
      · exact (oneWaySplitSharpDigraph_adj_inl_inr k u₀ p huq).elim
    · rcases w with w' | p
      · rcases q with v | p'
        · exact ⟨v, hqQ⟩
        · exact (oneWaySplitSharpDigraph_adj_inl_inr k w' p' hwq).elim
      · exact (oneWaySplitSharpDigraph_adj_inl_inr k u₀ p huw).elim
  obtain ⟨v, hvQ⟩ := hQ_T
  have hVx_sub : ∀ {x : Fin (2 * k + 1)}, (Digraph.rotationalTournament k).Adj v x →
      ∀ i : Fin (2 * k), Sum.inr (x, i) ∈ Q := by
    intro x hvx i
    rcases (Digraph.isQuasiKernel_iff_forall.mp hQ).2 (.inr (x, i)) with
      hxQ | ⟨q, hqQ, hxq⟩ | ⟨w, hxw, q, hqQ, hwq⟩
    · exact hxQ
    · rcases q with y | p
      · rw [oneWaySplitSharpDigraph_adj_inr_inl] at hxq; dsimp only at hxq; subst hxq
        exact (hQ.isIndepSet hvQ hqQ ((oneWaySplitSharpDigraph_adj_inl_inl k v x).mpr hvx)).elim
      · exact (oneWaySplitSharpDigraph_adj_inr_inr k (x, i) p hxq).elim
    · rcases w with y | p
      · rw [oneWaySplitSharpDigraph_adj_inr_inl] at hxw; dsimp only at hxw; subst hxw
        rcases q with z | p'
        · rw [oneWaySplitSharpDigraph_adj_inl_inl] at hwq
          have hzv : z = v := by
            by_contra hne
            rcases (Digraph.isTournament_rotationalTournament k).adj_or_adj hne with h1 | h2
            · exact hQ.isIndepSet hqQ hvQ ((oneWaySplitSharpDigraph_adj_inl_inl k z v).mpr h1)
            · exact hQ.isIndepSet hvQ hqQ ((oneWaySplitSharpDigraph_adj_inl_inl k v z).mpr h2)
          subst hzv
          exact
            ((Digraph.isTournament_rotationalTournament k).isOriented.not_adj_symm hvx hwq).elim
        · exact (oneWaySplitSharpDigraph_adj_inl_inr k x p' hwq).elim
      · exact (oneWaySplitSharpDigraph_adj_inr_inr k (x, i) p hxw).elim
  let Nv : Finset (Fin (2 * k + 1)) :=
    Finset.univ.filter fun x ↦ (Digraph.rotationalTournament k).Adj v x
  let S : Finset (Fin (2 * k + 1) ⊕ (Fin (2 * k + 1) × Fin (2 * k))) :=
    insert (.inl v) ((Nv ×ˢ (Finset.univ : Finset (Fin (2 * k)))).image Sum.inr)
  have hS_sub : (S : Set _) ⊆ Q := by
    intro a ha
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at ha
    rcases ha with rfl | ⟨⟨x, i⟩, hxi, rfl⟩
    · exact hvQ
    · rw [Finset.mem_product, Finset.mem_filter] at hxi; exact hVx_sub hxi.1.2 i
  have hS_card : S.card = 2 * k ^ 2 + 1 := by
    have hnot : Sum.inl v ∉ (Nv ×ˢ (Finset.univ : Finset (Fin (2 * k)))).image Sum.inr := by
      rw [Finset.mem_image]; rintro ⟨_, _, h⟩; cases h
    have hNv : Nv.card = k := by
      rw [← Digraph.outDegree_eq_card_filter, Digraph.outDegree_rotationalTournament]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ Sum.inr_injective,
      Finset.card_product, hNv, Finset.card_univ, Fintype.card_fin]
    ring
  have hle := Set.ncard_le_ncard hS_sub Q.toFinite
  rwa [Set.ncard_coe_finset, hS_card] at hle

/-- Real-valued lower bound `((n + 3) / 2 - √n) ≤ Q.ncard` for every quasi-kernel `Q` of
`oneWaySplitSharpDigraph k`. -/
theorem sqrt_bound_le_ncard_of_isQuasiKernel_oneWaySplitSharpDigraph (k : ℕ)
    {Q : Set (Fin (2 * k + 1) ⊕ (Fin (2 * k + 1) × Fin (2 * k)))}
    (hQ : (oneWaySplitSharpDigraph k).IsQuasiKernel Q) :
    ((Fintype.card (Fin (2 * k + 1) ⊕ (Fin (2 * k + 1) × Fin (2 * k))) : ℝ) + 3) / 2 -
        Real.sqrt (Fintype.card (Fin (2 * k + 1) ⊕ (Fin (2 * k + 1) × Fin (2 * k))) : ℝ) ≤
      (Q.ncard : ℝ) := by
  have hcard : (Fintype.card (Fin (2 * k + 1) ⊕ (Fin (2 * k + 1) × Fin (2 * k))) : ℝ) =
      ((2 * (k : ℝ) + 1) ^ 2) := by exact_mod_cast card_oneWaySplitSharpDigraph k
  have hsqrt : Real.sqrt ((2 * (k : ℝ) + 1) ^ 2) = 2 * (k : ℝ) + 1 :=
    Real.sqrt_sq (by positivity)
  have hle : (2 * (k : ℝ) ^ 2 + 1) ≤ (Q.ncard : ℝ) := by
    exact_mod_cast le_ncard_of_isQuasiKernel_oneWaySplitSharpDigraph k hQ
  rw [hcard, hsqrt]; linarith

/-- **Theorem (`thm:split`, Part 2, `main.tex:539-552`)**: for every `k ≥ 1`,
`oneWaySplitSharpDigraph k` admits a minimum-size quasi-kernel `Q` whose cardinality equals
`(n + 3) / 2 - √n`. -/
theorem exists_quasiKernel_eq_sqrt_bound_oneWaySplitSharpDigraph {k : ℕ} (hk : 1 ≤ k) :
    ∃ Q : Set (Fin (2 * k + 1) ⊕ (Fin (2 * k + 1) × Fin (2 * k))),
      (oneWaySplitSharpDigraph k).IsQuasiKernel Q ∧
        (Q.ncard : ℝ) =
          ((Fintype.card (Fin (2 * k + 1) ⊕ (Fin (2 * k + 1) × Fin (2 * k))) : ℝ) + 3) / 2 -
            Real.sqrt (Fintype.card (Fin (2 * k + 1) ⊕ (Fin (2 * k + 1) × Fin (2 * k))) : ℝ) ∧
        ∀ Q' : Set (Fin (2 * k + 1) ⊕ (Fin (2 * k + 1) × Fin (2 * k))),
          (oneWaySplitSharpDigraph k).IsQuasiKernel Q' → Q.ncard ≤ Q'.ncard := by
  obtain ⟨Q, hQ, hupper⟩ := exists_quasiKernel_le_sqrt_bound_of_isOneWaySplit
    (isSinkFree_oneWaySplitSharpDigraph hk) (isOneWaySplit_oneWaySplitSharpDigraph k)
  have hlower := sqrt_bound_le_ncard_of_isQuasiKernel_oneWaySplitSharpDigraph k hQ
  have heq : (Q.ncard : ℝ) =
      ((Fintype.card (Fin (2 * k + 1) ⊕ (Fin (2 * k + 1) × Fin (2 * k))) : ℝ) + 3) / 2 -
        Real.sqrt (Fintype.card (Fin (2 * k + 1) ⊕ (Fin (2 * k + 1) × Fin (2 * k))) : ℝ) :=
    le_antisymm hupper hlower
  refine ⟨Q, hQ, heq, fun Q' hQ' ↦ ?_⟩
  have hreal : (Q.ncard : ℝ) ≤ (Q'.ncard : ℝ) :=
    heq ▸ sqrt_bound_le_ncard_of_isQuasiKernel_oneWaySplitSharpDigraph k hQ'
  exact_mod_cast hreal

/-- For arbitrarily large `N : ℕ`, there exists a finite sink-free one-way split digraph `D` of
order at least `N` whose minimum quasi-kernel size equals `(n + 3) / 2 - √n`. -/
theorem exists_infinite_oneWaySplit_sharp :
    ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (D : Digraph V),
      N ≤ Fintype.card V ∧ D.IsSinkFree ∧ IsOneWaySplit D ∧
        ∃ Q : Set V, D.IsQuasiKernel Q ∧
          (Q.ncard : ℝ) = ((Fintype.card V : ℝ) + 3) / 2 - Real.sqrt (Fintype.card V : ℝ) ∧
          ∀ Q' : Set V, D.IsQuasiKernel Q' → Q.ncard ≤ Q'.ncard := by
  intro N
  let k : ℕ := max 1 N
  have hk : 1 ≤ k := le_max_left 1 N
  have hNk : N ≤ k := le_max_right 1 N
  refine ⟨Fin (2 * k + 1) ⊕ (Fin (2 * k + 1) × Fin (2 * k)), inferInstance,
    oneWaySplitSharpDigraph k, ?_, isSinkFree_oneWaySplitSharpDigraph hk,
    isOneWaySplit_oneWaySplitSharpDigraph k,
    exists_quasiKernel_eq_sqrt_bound_oneWaySplitSharpDigraph hk⟩
  rw [card_oneWaySplitSharpDigraph]; nlinarith

end OneWaySplitSharpness

end Papers.arxiv_2207_12157
