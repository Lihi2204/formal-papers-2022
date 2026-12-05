module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Schmidhuber, Seth Lloyd,
   "Complexity-Theoretic Limitations on Quantum Algorithms for Topological Data Analysis",
   arXiv:2209.14286, https://arxiv.org/abs/2209.14286, DOI:
   https://doi.org/10.1103/PRXQuantum.4.040349. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.SharpSAT
public import CslibFrontier.Computability.Complexity.Reduction.CountingTuring
public import Papers.arxiv_2209_14286.BettiHardness
import CslibFrontier.Computability.Complexity.CookLevin.Counting
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import Mathlib.Data.Finset.Card

/-!
# #P-Hardness of Clique-Dense Betti Number Computation (Section 3, Theorem 1(b))

Formalizes **Theorem 1(b)** of Schmidhuber and Lloyd, *Complexity-Theoretic Limitations on Quantum
Algorithms for Topological Data Analysis* (`arXiv:2209.14286`, `main.tex:309,339`): the **Betti**
problem remains `#P`-hard under polynomial-time counting Turing reductions when restricted to
clique-dense complexes satisfying `main.tex:309` (`IsCliqueDenseAt 2 0`, i.e., `ζ_k ≥ 1/2`).

Given a CNF formula `φ` with `N = 3n + s`, we form the disjoint union
`paddedSatCliqueGraph φ = satCliqueGraph φ ⊔ K_M` with `M = 2 (N + 1)^2`. Every query dimension
`k < N` satisfies `choose (N + M) (k + 1) ≤ 2 · choose M (k + 1) ≤ 2 · |S_k(Cl(G'))|`, while
`β_k(Cl(G')) = β_k(Cl(G)) + (if k = 0 then 1 else 0)`, allowing exact recovery of `#SAT(φ)`.

## Main definitions

* `Papers.arxiv_2209_14286.paddedSatCliqueGraph`: quadratically padded SAT clique graph.

## Main results

* `Papers.arxiv_2209_14286.isCliqueDenseAt_paddedSatCliqueGraph`: `ζ_k ≥ 1/2` for all
  `k < 3n + s`.
* `Papers.arxiv_2209_14286.bettiProblem_paddedSatCliqueGraph`: exact Betti shift formula.
* `Papers.arxiv_2209_14286.cliqueDenseBetti_countingTuringHard`: **Theorem 1(b)**
  (`main.tex:339`).
-/

public section

namespace Papers.arxiv_2209_14286

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-- Padded SAT clique graph `G'(φ) = G(φ) ⊔ K_M` with `N = 3n + s` and `M = 2 (N + 1)^2`.
Adding a disjoint complete graph of quadratic size shifts `β_0` by `+1`, preserves `β_k` for all
`k ≥ 1`, and guarantees clique density `ζ_k(G') ≥ 1/2` (`IsCliqueDenseAt 2 0`) for all `0 ≤ k < N`.
-/
def paddedSatCliqueGraph (φ : CNF ℕ) : Graph :=
  let N := 3 * φ.numVars + φ.length
  let M := 2 * (N + 1) * (N + 1)
  let padEdges :=
    (List.range M).flatMap fun i =>
      ((List.range M).filter fun j => decide (i ≠ j)).map fun j => (N + i, N + j)
  ⟨List.range (N + M), satCliqueEdges φ ++ padEdges⟩

/-- Vertex count of `paddedSatCliqueGraph φ`. -/
theorem card_vertices_paddedSatCliqueGraph (φ : CNF ℕ) :
    Fintype.card {v // v ∈ (paddedSatCliqueGraph φ).vertices} =
      (3 * φ.numVars + φ.length) +
        2 * (3 * φ.numVars + φ.length + 1) * (3 * φ.numVars + φ.length + 1) := by
  rw [Graph.card_vertexSubtype, paddedSatCliqueGraph,
    List.toFinset_card_of_nodup List.nodup_range, List.length_range]

/-- Elementary binomial ratio bound: for `M = 2 (N + 1)^2` and `r ≤ N`,
`choose (N + M) r ≤ 2 * choose M r`. -/
private theorem choose_add_le_two_mul_choose {N r : ℕ} (hr : r ≤ N) :
    Nat.choose (N + 2 * (N + 1) * (N + 1)) r ≤ 2 * Nat.choose (2 * (N + 1) * (N + 1)) r := by
  set M := 2 * (N + 1) * (N + 1)
  have hMN : N < M := by dsimp [M]; nlinarith
  have hstep : ∀ j ≤ N, Nat.choose (N + M) j * (M - N) ^ j ≤ Nat.choose M j * M ^ j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have h1 : (j + 1) * Nat.choose (N + M) (j + 1) = (N + M - j) * Nat.choose (N + M) j := by
        simpa [Nat.mul_comm] using Nat.choose_succ_right_eq (N + M) j
      have h2 : (j + 1) * Nat.choose M (j + 1) = (M - j) * Nat.choose M j := by
        simpa [Nat.mul_comm] using Nat.choose_succ_right_eq M j
      have hineq : (N + M - j) * (M - N) ≤ (M - j) * M := by
        zify [show j ≤ M by omega, show j ≤ N + M by omega, le_of_lt hMN]
        nlinarith
      have hmul :
          (j + 1) * (Nat.choose (N + M) (j + 1) * (M - N) ^ (j + 1)) ≤
            (j + 1) * (Nat.choose M (j + 1) * M ^ (j + 1)) := by
        calc (j + 1) * (Nat.choose (N + M) (j + 1) * (M - N) ^ (j + 1))
            = ((j + 1) * Nat.choose (N + M) (j + 1)) * ((M - N) * (M - N) ^ j) := by
              rw [pow_succ']; ring
          _ = ((N + M - j) * (M - N)) * (Nat.choose (N + M) j * (M - N) ^ j) := by
              rw [h1]; ring
          _ ≤ ((M - j) * M) * (Nat.choose M j * M ^ j) :=
              Nat.mul_le_mul hineq hprev
          _ = ((j + 1) * Nat.choose M (j + 1)) * (M * M ^ j) := by rw [h2]; ring
          _ = (j + 1) * (Nat.choose M (j + 1) * M ^ (j + 1)) := by rw [pow_succ']; ring
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos j)
  have hbern : M ^ r ≤ 2 * (M - N) ^ r := by
    have hM_pos : (0 : ℝ) < M := by positivity
    have hsub : (1 : ℝ) - (N : ℝ) / M = ((M - N : ℕ) : ℝ) / M := by
      rw [Nat.cast_sub (le_of_lt hMN)]
      field_simp
    have h1 : (1 : ℝ) - (r : ℝ) * ((N : ℝ) / M) ≤ (1 - (N : ℝ) / M) ^ r := by
      have hge : (-2 : ℝ) ≤ -((N : ℝ) / M) := by
        have : (N : ℝ) / M ≤ 1 := (div_le_one hM_pos).mpr (by exact_mod_cast le_of_lt hMN)
        linarith
      have hb := one_add_mul_le_pow hge r
      simpa [sub_eq_add_neg, mul_neg] using hb
    have h2 : (1 : ℝ) / 2 ≤ 1 - (r : ℝ) * ((N : ℝ) / M) := by
      have hle : (r : ℝ) * N ≤ (N : ℝ) * N := by
        have hrR : (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast hr
        nlinarith
      have hM_ge : (2 : ℝ) * (N * N) ≤ M := by
        have : 2 * (N * N) ≤ M := by dsimp [M]; nlinarith
        exact_mod_cast this
      have hdiv : (r : ℝ) * ((N : ℝ) / M) ≤ 1 / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ hM_pos]
        nlinarith
      linarith
    have h3 : (1 : ℝ) / 2 ≤ (((M - N : ℕ) : ℝ) / M) ^ r := by
      rw [← hsub]
      exact h2.trans h1
    rw [div_pow, le_div_iff₀ (pow_pos hM_pos r)] at h3
    have h4 : (M : ℝ) ^ r ≤ 2 * ((M - N : ℕ) : ℝ) ^ r := by linarith
    exact_mod_cast h4
  have hcomb : Nat.choose (N + M) r * M ^ r ≤ 2 * Nat.choose M r * M ^ r := by
    calc Nat.choose (N + M) r * M ^ r
        ≤ Nat.choose (N + M) r * (2 * (M - N) ^ r) := Nat.mul_le_mul_left _ hbern
      _ = 2 * (Nat.choose (N + M) r * (M - N) ^ r) := by ring
      _ ≤ 2 * (Nat.choose M r * M ^ r) := Nat.mul_le_mul_left 2 (hstep r hr)
      _ = 2 * Nat.choose M r * M ^ r := by ring
  exact Nat.le_of_mul_le_mul_right hcomb (pow_pos (by dsimp [M]; positivity) r)

private theorem paddedSatCliqueGraph_adj_iff (φ : CNF ℕ)
    (u v : {w // w ∈ (paddedSatCliqueGraph φ).vertices}) :
    (paddedSatCliqueGraph φ).induced.Adj u v ↔
      (∃ (hu : u.1 ∈ (satCliqueGraph φ).vertices) (hv : v.1 ∈ (satCliqueGraph φ).vertices),
        (satCliqueGraph φ).induced.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩) ∨
      (3 * φ.numVars + φ.length ≤ u.1 ∧ 3 * φ.numVars + φ.length ≤ v.1 ∧ u ≠ v) := by
  set N := 3 * φ.numVars + φ.length
  set M := 2 * (N + 1) * (N + 1)
  have huN : u.1 < N + M := List.mem_range.mp u.2
  have hvN : v.1 < N + M := List.mem_range.mp v.2
  have hmem_pad : ∀ a b : ℕ,
      (a, b) ∈ (List.range M).flatMap (fun i =>
        ((List.range M).filter fun j => decide (i ≠ j)).map fun j => (N + i, N + j)) ↔
      N ≤ a ∧ a < N + M ∧ N ≤ b ∧ b < N + M ∧ a ≠ b := by
    intro a b
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Prod.mk.injEq]
    constructor
    · rintro ⟨i, hi, j, ⟨hj, hij⟩, rfl, rfl⟩; omega
    · intro ⟨ha1, ha2, hb1, hb2, hab⟩
      exact ⟨a - N, by omega, b - N, ⟨by omega, by omega⟩, by omega, by omega⟩
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  simp only [paddedSatCliqueGraph, List.mem_append]
  rw [hmem_pad, hmem_pad]
  constructor
  · rintro ⟨hne, (h | h) | (h | h)⟩
    · have hlt := mem_satCliqueEdges_lt h
      exact Or.inl ⟨List.mem_range.mpr hlt.1, List.mem_range.mpr hlt.2,
        Graph.induced_adj.mpr (Graph.toSimpleGraph_adj.mpr ⟨hne, Or.inl h⟩)⟩
    · exact Or.inr ⟨h.1, h.2.2.1, fun h' => hne (congrArg Subtype.val h')⟩
    · have hlt := mem_satCliqueEdges_lt h
      exact Or.inl ⟨List.mem_range.mpr hlt.2, List.mem_range.mpr hlt.1,
        Graph.induced_adj.mpr (Graph.toSimpleGraph_adj.mpr ⟨hne, Or.inr h⟩)⟩
    · exact Or.inr ⟨h.2.2.1, h.1, fun h' => hne (congrArg Subtype.val h')⟩
  · rintro (⟨hu, hv, hadj⟩ | ⟨hu, hv, hne⟩)
    · rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hadj
      rcases hadj with ⟨hne, h | h⟩
      · exact ⟨hne, Or.inl (Or.inl h)⟩
      · exact ⟨hne, Or.inr (Or.inl h)⟩
    · refine ⟨fun h => hne (Subtype.ext h),
        Or.inl (Or.inr ⟨hu, huN, hv, hvN, fun h => hne (Subtype.ext h)⟩)⟩

/-- Every query `k < 3n + s` on `paddedSatCliqueGraph φ` is `(2, 0)`-clique-dense (`ζ_k ≥ 1/2`). -/
theorem isCliqueDenseAt_paddedSatCliqueGraph (φ : CNF ℕ) {k : ℕ}
    (hk : k < 3 * φ.numVars + φ.length) :
    IsCliqueDenseAt 2 0 (paddedSatCliqueGraph φ) k := by
  classical
  set N := 3 * φ.numVars + φ.length
  set M := 2 * (N + 1) * (N + 1)
  rw [isCliqueDenseAt_iff, card_vertices_paddedSatCliqueGraph]
  simp only [pow_zero, mul_one]
  let padVerts : Finset {v // v ∈ (paddedSatCliqueGraph φ).vertices} :=
    Finset.univ.filter fun v => N ≤ v.1
  have hpad_card : padVerts.card = M := by
    let f : Fin M ↪ {v // v ∈ (paddedSatCliqueGraph φ).vertices} :=
      ⟨fun i => ⟨N + i.1, List.mem_range.mpr (by dsimp [N, M]; omega)⟩,
        fun i j h => Fin.ext (by have := congrArg Subtype.val h; dsimp only at this; omega)⟩
    have hEq : padVerts = Finset.univ.map f := by
      ext x
      simp only [padVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hx
        have hlt : x.1 < N + M := List.mem_range.mp x.2
        refine ⟨⟨x.1 - N, by omega⟩, Subtype.ext ?_⟩
        change N + (x.1 - N) = x.1
        omega
      · rintro ⟨i, rfl⟩
        change N ≤ N + i.1
        omega
    rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hsub : padVerts.powersetCard (k + 1) ⊆
      kSimplices (cliqueComplex (paddedSatCliqueGraph φ).induced).toPreAbstractSimplicialComplex
        k := by
    intro s hs
    obtain ⟨hs_sub, hs_card⟩ := Finset.mem_powersetCard.mp hs
    refine mem_kSimplices_iff.mpr
      ⟨mem_cliqueComplex_iff.mpr ⟨Finset.card_pos.mp (by omega), ?_⟩, hs_card⟩
    intro x hx y hy hxy
    have hx' : N ≤ x.1 := (Finset.mem_filter.mp (hs_sub hx)).2
    have hy' : N ≤ y.1 := (Finset.mem_filter.mp (hs_sub hy)).2
    exact (paddedSatCliqueGraph_adj_iff φ x y).mpr (Or.inr ⟨hx', hy', hxy⟩)
  have hle : Nat.choose M (k + 1) ≤
      simplexCount (cliqueComplex (paddedSatCliqueGraph φ).induced).toPreAbstractSimplicialComplex
        k := by
    simpa [simplexCount_eq_card_kSimplices, Finset.card_powersetCard, hpad_card] using
      Finset.card_le_card hsub
  exact (choose_add_le_two_mul_choose (by omega : k + 1 ≤ N)).trans
    (Nat.mul_le_mul_left 2 hle)

/-- Polymorphic disjoint-union Betti splitting via a vertex equivalence `V ≃ V₁ ⊕ V₂`. -/
theorem simplicialBettiNumber_cliqueComplex_disjointSum {V V₁ V₂ : Type}
    [Finite V] [LinearOrder V] [Finite V₁] [LinearOrder V₁] [Finite V₂] [LinearOrder V₂]
    [Nonempty V₁] [Nonempty V₂]
    (G : SimpleGraph V) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (e : V ≃ V₁ ⊕ V₂)
    (hcut : ∀ u : V₁, ∀ v : V₂, ¬G.Adj (e.symm (Sum.inl u)) (e.symm (Sum.inr v)))
    (h1 : ∀ u v : V₁, G.Adj (e.symm (Sum.inl u)) (e.symm (Sum.inl v)) ↔ G₁.Adj u v)
    (h2 : ∀ u v : V₂, G.Adj (e.symm (Sum.inr u)) (e.symm (Sum.inr v)) ↔ G₂.Adj u v)
    (k : ℕ) :
    simplicialBettiNumber (cliqueComplex G) ℂ k =
      simplicialBettiNumber (cliqueComplex G₁) ℂ k +
        simplicialBettiNumber (cliqueComplex G₂) ℂ k := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite V₁
  let _ := Fintype.ofFinite V₂
  let S : Finset V := Finset.univ.filter fun v => (e v).isLeft
  have hS : S.Nonempty := by
    obtain ⟨u₀⟩ := ‹Nonempty V₁›
    exact ⟨e.symm (Sum.inl u₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  have hSc : Sᶜ.Nonempty := by
    obtain ⟨v₀⟩ := ‹Nonempty V₂›
    exact ⟨e.symm (Sum.inr v₀), Finset.mem_compl.mpr (by simp [S])⟩
  have hcutS : ∀ u ∈ S, ∀ v ∉ S, ¬G.Adj u v := by
    intro u hu v hv
    have huL := (Finset.mem_filter.mp hu).2
    have hvR : ¬(e v).isLeft := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    cases heu : e u with
    | inl u' =>
      cases hev : e v with
      | inl _ => simp [hev] at hvR
      | inr v' =>
        have h1' : u = e.symm (Sum.inl u') := by rw [← heu, Equiv.symm_apply_apply]
        have h2' : v = e.symm (Sum.inr v') := by rw [← hev, Equiv.symm_apply_apply]
        rw [h1', h2']
        exact hcut u' v'
    | inr _ => simp [heu] at huL
  rw [simplicialBettiNumber_cliqueComplex_disjointUnion G S hS hSc hcutS ℂ k]
  let e₁ : G.induce (S : Set V) ≃g G₁ :=
    { toFun := fun x => (e x.1).getLeft (Finset.mem_filter.mp x.2).2
      invFun := fun u =>
        ⟨e.symm (Sum.inl u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      left_inv := fun x => by
        apply Subtype.ext
        dsimp only
        have hxL := (Finset.mem_filter.mp x.2).2
        have hsum : Sum.inl ((e x.1).getLeft hxL) = e x.1 := by
          revert hxL; cases e x.1 <;> simp
        rw [hsum, Equiv.symm_apply_apply]
      right_inv := fun u => by simp
      map_rel_iff' := by
        intro x y
        have hxL := (Finset.mem_filter.mp x.2).2
        have hyL := (Finset.mem_filter.mp y.2).2
        cases hx : e x.1 with
        | inr _ => simp [hx] at hxL
        | inl u =>
          cases hy : e y.1 with
          | inr _ => simp [hy] at hyL
          | inl v =>
            have hxu : x.1 = e.symm (Sum.inl u) := by rw [← hx, Equiv.symm_apply_apply]
            have hyv : y.1 = e.symm (Sum.inl v) := by rw [← hy, Equiv.symm_apply_apply]
            have hu : (e x.1).getLeft hxL = u := by simp [hx]
            have hv : (e y.1).getLeft hyL = v := by simp [hy]
            change G₁.Adj ((e x.1).getLeft hxL) ((e y.1).getLeft hyL) ↔ G.Adj x.1 y.1
            rw [hu, hv, hxu, hyv, h1] }
  let e₂ : G.induce ((Sᶜ : Finset V) : Set V) ≃g G₂ :=
    { toFun := fun x => (e x.1).getRight (by
        have h := Finset.mem_compl.mp x.2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h
        cases he : e x.1 <;> simp [he] at h ⊢)
      invFun := fun v =>
        ⟨e.symm (Sum.inr v), Finset.mem_compl.mpr (by simp [S])⟩
      left_inv := fun x => by
        apply Subtype.ext
        dsimp only
        have hxR : (e x.1).isRight = true := by
          have h := Finset.mem_compl.mp x.2
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h
          cases he : e x.1 <;> simp [he] at h ⊢
        have hsum : Sum.inr ((e x.1).getRight hxR) = e x.1 := by
          revert hxR; cases e x.1 <;> simp
        rw [hsum, Equiv.symm_apply_apply]
      right_inv := fun v => by simp
      map_rel_iff' := by
        intro x y
        have hxR : (e x.1).isRight = true := by
          have h := Finset.mem_compl.mp x.2
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h
          cases he : e x.1 <;> simp [he] at h ⊢
        have hyR : (e y.1).isRight = true := by
          have h := Finset.mem_compl.mp y.2
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h
          cases he : e y.1 <;> simp [he] at h ⊢
        cases hx : e x.1 with
        | inl _ => simp [hx] at hxR
        | inr u =>
          cases hy : e y.1 with
          | inl _ => simp [hy] at hyR
          | inr v =>
            have hxu : x.1 = e.symm (Sum.inr u) := by rw [← hx, Equiv.symm_apply_apply]
            have hyv : y.1 = e.symm (Sum.inr v) := by rw [← hy, Equiv.symm_apply_apply]
            have hu : (e x.1).getRight hxR = u := by simp [hx]
            have hv : (e y.1).getRight hyR = v := by simp [hy]
            change G₂.Adj ((e x.1).getRight hxR) ((e y.1).getRight hyR) ↔ G.Adj x.1 y.1
            rw [hu, hv, hxu, hyv, h2] }
  rw [simplicialBettiNumber_congr_iso e₁ ℂ k, simplicialBettiNumber_congr_iso e₂ ℂ k]

/-- Exact Betti-number relation between `paddedSatCliqueGraph φ` and `satCliqueGraph φ`. -/
theorem bettiProblem_paddedSatCliqueGraph (φ : CNF ℕ) (k : ℕ) :
    bettiProblem (paddedSatCliqueGraph φ, k) =
      bettiProblem (satCliqueGraph φ, k) + if k = 0 then 1 else 0 := by
  set N := 3 * φ.numVars + φ.length
  set M := 2 * (N + 1) * (N + 1)
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hMne : Nonempty (Fin M) := ⟨⟨0, hMpos⟩⟩
  rw [bettiProblem_eq, bettiProblem_eq]
  by_cases hN : N = 0
  · have hleft0 : simplicialBettiNumber (cliqueComplex (satCliqueGraph φ).induced) ℂ k = 0 := by
      refine simplicialBettiNumber_eq_zero_of_card_le _ ℂ (by
        rw [card_vertices_satCliqueGraph]; omega)
    let eTop : (paddedSatCliqueGraph φ).induced ≃g (⊤ : SimpleGraph (Fin M)) :=
      { toFun := fun v => ⟨v.1, by have := List.mem_range.mp v.2; dsimp [N, M] at *; omega⟩
        invFun := fun i => ⟨i.1, List.mem_range.mpr (by dsimp [N, M] at *; omega)⟩
        left_inv := fun v => Subtype.ext rfl
        right_inv := fun i => Fin.ext rfl
        map_rel_iff' := by
          intro u v
          rw [paddedSatCliqueGraph_adj_iff]
          constructor
          · intro hne
            exact Or.inr ⟨by omega, by omega, fun h => hne (Fin.ext (congrArg Subtype.val h))⟩
          · rintro (⟨hu, _, _⟩ | ⟨_, _, hne⟩)
            · have := List.mem_range.mp hu; omega
            · exact fun h => hne (Subtype.ext (congrArg Fin.val h)) }
    rw [simplicialBettiNumber_congr_iso eTop ℂ k, simplicialBettiNumber_cliqueComplex_top,
      hleft0, zero_add]
  · have hV1ne : Nonempty {v // v ∈ (satCliqueGraph φ).vertices} :=
      ⟨⟨0, List.mem_range.mpr (by omega)⟩⟩
    let e : {v // v ∈ (paddedSatCliqueGraph φ).vertices} ≃
        {v // v ∈ (satCliqueGraph φ).vertices} ⊕ Fin M :=
      { toFun := fun v =>
          if h : v.1 < N then Sum.inl ⟨v.1, List.mem_range.mpr h⟩
          else Sum.inr ⟨v.1 - N, by have := List.mem_range.mp v.2; dsimp [N, M] at *; omega⟩
        invFun := fun s =>
          match s with
          | Sum.inl u =>
            ⟨u.1, List.mem_range.mpr (by have := List.mem_range.mp u.2; dsimp [N, M] at *; omega)⟩
          | Sum.inr i => ⟨N + i.1, List.mem_range.mpr (by dsimp [N, M]; omega)⟩
        left_inv := fun v => by
          by_cases h : v.1 < N
          · simp [h]
          · simp only [h, ↓reduceDIte]
            exact Subtype.ext (by change N + (v.1 - N) = v.1; omega)
        right_inv := fun s => by
          cases s with
          | inl u =>
            have hu : u.1 < N := List.mem_range.mp u.2
            simp [hu]
          | inr i =>
            have hge : ¬N + i.1 < N := by omega
            simp only [hge, ↓reduceDIte]
            exact congrArg Sum.inr (Fin.ext (by change N + i.1 - N = i.1; omega)) }
    have hsplit := simplicialBettiNumber_cliqueComplex_disjointSum (paddedSatCliqueGraph φ).induced
      (satCliqueGraph φ).induced
      (⊤ : SimpleGraph (Fin M)) e
      (fun u i hadj => by
        rcases (paddedSatCliqueGraph_adj_iff φ _ _).mp hadj with ⟨_, hv, _⟩ | ⟨hu, _, _⟩
        · have := List.mem_range.mp hv; dsimp [e] at this; omega
        · have := List.mem_range.mp u.2; dsimp [e] at hu; omega)
      (fun u v => by
        rw [paddedSatCliqueGraph_adj_iff]
        constructor
        · rintro (⟨_, _, h⟩ | ⟨hu, _, _⟩)
          · exact h
          · have := List.mem_range.mp u.2; dsimp [e] at hu; omega
        · intro h
          exact Or.inl ⟨u.2, v.2, h⟩)
      (fun i j => by
        rw [paddedSatCliqueGraph_adj_iff]
        constructor
        · rintro (⟨hu, _, _⟩ | ⟨_, _, hne⟩)
          · have := List.mem_range.mp hu; dsimp [e] at this; omega
          · exact fun h => hne (Subtype.ext (by dsimp [e]; rw [h]))
        · intro hne
          exact Or.inr ⟨by dsimp [e]; omega, by dsimp [e]; omega,
            fun h => hne (Fin.ext (by have := congrArg Subtype.val h; dsimp [e] at this; omega))⟩)
      k
    rw [hsplit, simplicialBettiNumber_cliqueComplex_top]

/-- `paddedSatCliqueGraph` is computable in polynomial time. -/
theorem computableInPolyTime_paddedSatCliqueGraph :
    ComputableInPolyTime paddedSatCliqueGraph encCNF encGraph := by
  have hn : ComputableInPolyTime (CNF.numVars (V := ℕ)) encCNF encUnary :=
    SAT.computableInPolyTime_numVars
  have hs : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary :=
    SAT.computableInPolyTime_length ComputableInPolyTime.id'
  have hN : ComputableInPolyTime (fun φ : CNF ℕ => 3 * φ.numVars + φ.length) encCNF encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hn) hs
  have hN1 : ComputableInPolyTime (fun φ : CNF ℕ => 3 * φ.numVars + φ.length + 1)
      encCNF encUnary :=
    ComputableInPolyTime.unary_add' hN (ComputableInPolyTime.const 1)
  have hM : ComputableInPolyTime
      (fun φ : CNF ℕ => 2 * (3 * φ.numVars + φ.length + 1) * (3 * φ.numVars + φ.length + 1))
      encCNF encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hN1) hN1
  have hverts :
      ComputableInPolyTime
        (fun φ : CNF ℕ =>
          List.range ((3 * φ.numVars + φ.length) +
            2 * (3 * φ.numVars + φ.length + 1) * (3 * φ.numVars + φ.length + 1)))
        encCNF (encList encNat) :=
    computableInPolyTime_range_bin (ComputableInPolyTime.unary_add' hN hM)
  have hsatE : ComputableInPolyTime satCliqueEdges encCNF (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.snd (encList encNat) (encList (encPair encNat encNat))).comp
      (computableInPolyTime_of_enc_eq computableInPolyTime_satCliqueGraph fun _ => rfl)
  have hpadE :
      ComputableInPolyTime
        (fun φ : CNF ℕ =>
          let N := 3 * φ.numVars + φ.length
          let M := 2 * (N + 1) * (N + 1)
          (List.range M).flatMap fun i =>
            ((List.range M).filter fun j => decide (i ≠ j)).map fun j => (N + i, N + j))
        encCNF (encList (encPair encNat encNat)) := by
    dsimp only
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hM) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.filterWithInput
        (ComputableInPolyTime.unary_range' (hM.comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.decide_ne
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _))) ?_
    have hN' :
        ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ => 3 * q.1.1.numVars + q.1.1.length)
          (encPair (encPair encCNF encUnary) encUnary) encUnary :=
      hN.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hi : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ => q.1.2)
        (encPair (encPair encCNF encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hj : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ => q.2)
        (encPair (encPair encCNF encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    exact (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' hN' hi)).prod
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' hN' hj))
  exact computableInPolyTime_of_enc_eq
    (hverts.prod (ComputableInPolyTime.listAppend' hsatE hpadE)) fun _ => rfl

private def combinePaddedBettiToSharpSAT (p : CNF ℕ × List ℕ) : ℕ :=
  let evenSum := ((p.2.zipIdx.filter fun q => decide (q.2 % 2 = 0)).map Prod.fst).sum
  let oddSum := ((p.2.zipIdx.filter fun q => decide (q.2 % 2 ≠ 0)).map Prod.fst).sum
  if p.2.length == 0 then 1
  else if p.1.numVars % 2 == 0 then (2 + oddSum) - evenSum
  else evenSum - (2 + oddSum)

private theorem computableInPolyTime_combinePaddedBettiToSharpSAT :
    ComputableInPolyTime combinePaddedBettiToSharpSAT (encPair encCNF (encList encNat)) encNat := by
  unfold combinePaddedBettiToSharpSAT
  have hLen : ComputableInPolyTime (fun p : CNF ℕ × List ℕ => p.2.length)
      (encPair encCNF (encList encNat)) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp (ComputableInPolyTime.snd _ _)
  have hEmpty :
      ComputableInPolyTime (fun p : CNF ℕ × List ℕ => p.2.length == 0)
        (encPair encCNF (encList encNat)) encBool :=
    ComputableInPolyTime.unary_beq hLen (ComputableInPolyTime.const 0)
  exact ComputableInPolyTime.ite hEmpty (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.ite computableInPolyTime_numVarsEven
      (ComputableInPolyTime.binary_sub'
        (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 2)
          computableInPolyTime_oddSum)
        computableInPolyTime_evenSum)
      (ComputableInPolyTime.binary_sub' computableInPolyTime_evenSum
        (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 2)
          computableInPolyTime_oddSum)))

/-- **Theorem 1(b)** (`main.tex:339`): **Betti** remains `#P`-hard when restricted to
`(2, 0)`-clique-dense complexes (`ζ_k ≥ 1/2`, satisfying `main.tex:309`). -/
theorem cliqueDenseBetti_countingTuringHard :
    CountingTuringHard (encCliqueDenseBettiInstance 2 0) (cliqueDenseBettiProblem 2 0) := by
  refine CookLevin.SharpSAT_sharpPHard.trans_countingTuring ?_
  let queries : CNF ℕ → List (CliqueDenseBettiInstance 2 0) := fun φ =>
    (List.range (3 * φ.numVars + φ.length)).attach.map fun k =>
      ⟨(paddedSatCliqueGraph φ, k.1),
        isCliqueDenseAt_paddedSatCliqueGraph φ (List.mem_range.mp k.2)⟩
  let bound : CNF ℕ → ℕ := fun φ =>
    (3 * φ.numVars + φ.length) +
      2 * (3 * φ.numVars + φ.length + 1) * (3 * φ.numVars + φ.length + 1) + 1
  have hN : ComputableInPolyTime (fun φ : CNF ℕ => 3 * φ.numVars + φ.length) encCNF encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3)
        SAT.computableInPolyTime_numVars)
      (SAT.computableInPolyTime_length ComputableInPolyTime.id')
  have hN1 : ComputableInPolyTime (fun φ : CNF ℕ => 3 * φ.numVars + φ.length + 1)
      encCNF encUnary :=
    ComputableInPolyTime.unary_add' hN (ComputableInPolyTime.const 1)
  have hM : ComputableInPolyTime
      (fun φ : CNF ℕ => 2 * (3 * φ.numVars + φ.length + 1) * (3 * φ.numVars + φ.length + 1))
      encCNF encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hN1) hN1
  have hqueries : ComputableInPolyTime queries encCNF
      (encList (encCliqueDenseBettiInstance 2 0)) := by
    have hplain :
        ComputableInPolyTime
          (fun φ : CNF ℕ =>
            (List.range (3 * φ.numVars + φ.length)).map fun k => (paddedSatCliqueGraph φ, k))
          encCNF (encList encBettiInstance) := by
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hN) ?_
      exact (computableInPolyTime_paddedSatCliqueGraph.comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
    refine computableInPolyTime_of_enc_eq hplain ?_
    intro φ
    rw [encList_eq_encList_bits_map (encCliqueDenseBettiInstance 2 0),
      encList_eq_encList_bits_map encBettiInstance]
    congr 1
    refine List.ext_getElem (by simp [queries]) fun i h1 h2 => ?_
    simp [queries, encCliqueDenseBettiInstance_eq]
  have hbound : ComputableInPolyTime bound encCNF encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hN hM)
      (ComputableInPolyTime.const 1)
  refine PolyTimeOracleProgram.of_batchNatBits queries bound combinePaddedBettiToSharpSAT
    hqueries hbound computableInPolyTime_combinePaddedBettiToSharpSAT ?_ ?_
  · intro φ b hb
    simp only [queries, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hb
    obtain ⟨k, _, rfl⟩ := hb
    have hsz := size_bettiProblem_le (paddedSatCliqueGraph φ) k
    rw [card_vertices_paddedSatCliqueGraph] at hsz
    exact hsz
  · intro φ
    set N := 3 * φ.numVars + φ.length
    have hmap : (queries φ).map (cliqueDenseBettiProblem 2 0) =
        (List.range N).map fun k => bettiProblem (paddedSatCliqueGraph φ, k) := by
      refine List.ext_getElem (by simp [queries, N]) fun i h1 h2 => ?_
      simp [queries, cliqueDenseBettiProblem_eq, N]
    rw [combinePaddedBettiToSharpSAT, hmap]
    by_cases hN0 : N = 0
    · have hn0 : φ.numVars = 0 := by omega
      have hs0 : φ.length = 0 := by omega
      have hhep := eulerChar_satCliqueGraph φ
      have h0 : eulerChar (cliqueComplex (satCliqueGraph φ).induced).toPreAbstractSimplicialComplex
          = 0 := by
        rw [eulerChar_eq_sum_simplexCount, card_vertices_satCliqueGraph,
          show 3 * φ.numVars + φ.length = 0 by omega]
        simp
      rw [h0, hn0, pow_zero, one_mul] at hhep
      simp only [hN0, List.range_zero, List.map_nil, List.length_nil, beq_self_eq_true, ↓reduceIte]
      omega
    · have hlen_ne : (((List.range N).map fun k => bettiProblem (paddedSatCliqueGraph φ, k)).length
          == 0) = false := by
        simp [hN0]
      simp only [hlen_ne, Bool.false_eq_true, ↓reduceIte]
      have halt := alternating_sum_eq_even_sub_odd N
        (fun k => bettiProblem (paddedSatCliqueGraph φ, k))
      have hsum_pad :
          ∑ k ∈ Finset.range N, (-1 : ℤ) ^ k * (bettiProblem (paddedSatCliqueGraph φ, k) : ℤ) =
            (∑ k ∈ Finset.range N, (-1 : ℤ) ^ k * (bettiProblem (satCliqueGraph φ, k) : ℤ)) +
              1 := by
        have hpt : ∀ k ∈ Finset.range N,
            (-1 : ℤ) ^ k * (bettiProblem (paddedSatCliqueGraph φ, k) : ℤ) =
              (-1 : ℤ) ^ k * (bettiProblem (satCliqueGraph φ, k) : ℤ) +
                if k = 0 then (1 : ℤ) else 0 := by
          intro k _
          rw [bettiProblem_paddedSatCliqueGraph]
          split_ifs with hk
          · subst hk; simp
          · simp
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp [Finset.mem_range.mpr (Nat.pos_of_ne_zero hN0)]
      have hep := euler_poincare (cliqueComplex (satCliqueGraph φ).induced) ℂ
      rw [card_vertices_satCliqueGraph, eulerChar_satCliqueGraph] at hep
      change (1 - (-1 : ℤ) ^ φ.numVars * (SharpSAT φ : ℤ)) =
        ∑ k ∈ Finset.range N, (-1 : ℤ) ^ k * (bettiProblem (satCliqueGraph φ, k) : ℤ) at hep
      rw [hsum_pad, ← hep] at halt
      rcases Nat.mod_two_eq_zero_or_one φ.numVars with h0 | h1
      · have hpow : (-1 : ℤ) ^ φ.numVars = 1 := by
          obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h0
          rw [hm, pow_mul, neg_one_sq, one_pow]
        simp only [h0, beq_self_eq_true, ↓reduceIte]
        rw [hpow, one_mul] at halt
        omega
      · have hpow : (-1 : ℤ) ^ φ.numVars = -1 := by
          rw [show φ.numVars = 2 * (φ.numVars / 2) + 1 by omega, pow_succ, pow_mul,
            neg_one_sq, one_pow]
          ring
        simp only [h1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        rw [hpow] at halt
        omega

end Papers.arxiv_2209_14286
