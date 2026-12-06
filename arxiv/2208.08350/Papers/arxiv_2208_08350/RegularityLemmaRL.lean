module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Łuczak, Joanna Polcyn, Zahra Rahimi,
   "On the restricted size Ramsey number for a pair of cycles", arXiv:2208.08350,
   https://arxiv.org/abs/2208.08350, DOI: https://doi.org/10.1016/j.disc.2024.113891. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2208_08350.Defs

import PaperLib.Combinatorics.Regularity.TwoColorSzemeredi
import Mathlib.Combinatorics.SimpleGraph.Clique
import Papers.arxiv_2208_08350.ReducedColoring
import Papers.arxiv_2208_08350.RegularityBridge
import Papers.arxiv_2208_08350.RegularityFacts

/-!
# Bipartite Monochromatic Pairs via Szemerédi Regularity

This module formalizes **Lemma 2.1** (`main.tex` lines 250–254 & Section 4 lines 587–626)
of Tomasz Łuczak, Joanna Polcyn, and Zahra Rahimi, *On the restricted size Ramsey number
for a pair of cycles* (`arXiv:2208.08350v1`):

For all sufficiently large `n`, any two-edge-colored `n`-fit graph `G` avoiding `cycleGraph n` in
color `0` and avoiding `cycleGraph k` (for odd `k ≤ n`) in color `1` admits disjoint vertex
subsets `V₁, V₂` of size at least `0.99 * n` between which all `G`-edges receive the same color.

The proof combines two-color Szemerédi regularity (`lemma_two_color_regularity`), the matching-path
bridge (`lemma_regularity_matching_paths_sharp`), small-odd-cycle embedding in triangles of uniform
pairs (`fact_odd_path_of_stronglyUniform`), the structural reduced-coloring lemmas
(`lemma_reducedColoring_bipartite_of_cliqueFree` and
`lemma_reducedColoring_bipartite_of_no_matching`), and bipartite pair lifting with at most one
edge-endpoint deletion.

## Main declarations

- `Papers.arxiv_2208_08350.lemma_regularity_bipartite_pairs`

## Source correspondence

- `main.tex` (`arXiv:2208.08350v1`):
  - Section 2, Lemma 2.1 (lines 250–254) and Section 4, Proof of Lemma 2.1
    (lines 587–626): `lemma_regularity_bipartite_pairs`.

## Formalization Notes

None in the lemma statement (`main.tex` lines 250–254); see `Papers/arxiv_2208_08350/README.md`
for the minor prose slip in `main.tex` line 623 ("red" for "blue").
-/

public section

namespace Papers.arxiv_2208_08350

open Finset SimpleGraph

/-! ### 1. Cycle-Closing, Palette, and Equipartition Size Helpers -/

section Helpers

private lemma cycleGraph_isContained_of_isPath_adj {V : Type*} {H : SimpleGraph V} {u v : V}
    {p : H.Walk u v} (hp : p.IsPath) (hadj : H.Adj v u) (hlen : 2 ≤ p.length) :
    cycleGraph (p.length + 1) ⊑ H := by
  have hcyc : (Walk.cons hadj p).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨hp, ?_⟩
    rcases p with _ | ⟨h₁, p₁⟩
    · simp at hlen
    · rcases p₁ with _ | ⟨h₂, q⟩
      · simp at hlen
      · rename_i x y
        let p_tail : H.Walk x v := Walk.cons h₂ q
        change s(v, u) ∉ (Walk.cons h₁ p_tail).edges
        rw [Walk.edges_cons, List.mem_cons]
        have hnodup := hp.support_nodup
        change (u :: p_tail.support).Nodup at hnodup
        rw [List.nodup_cons] at hnodup
        rintro (hhead | htail)
        · rw [Sym2.eq_iff] at hhead
          rcases hhead with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact H.ne_of_adj hadj rfl
          · have hnodup₂ := hnodup.2
            simp only [p_tail, Walk.support_cons, List.nodup_cons] at hnodup₂
            exact hnodup₂.1 q.end_mem_support
        · have he_swap : s(u, v) ∈ p_tail.edges := by rwa [Sym2.eq_swap]
          exact hnodup.1 (Walk.fst_mem_support_of_mem_edges p_tail he_swap)
  rw [cycleGraph_isContained_iff (by omega)]
  exact ⟨v, Walk.cons hadj p, hcyc, by simp⟩

private lemma cycleGraph_one_isContained_of_nonempty {V : Type*} [Nonempty V]
    (H : SimpleGraph V) : cycleGraph 1 ⊑ H := by
  refine ⟨⟨⟨fun _ ↦ Classical.arbitrary V, fun {x y} h ↦ ?_⟩,
    fun x y _ ↦ Subsingleton.elim x y⟩⟩
  rw [Subsingleton.elim x y] at h
  exact False.elim ((cycleGraph 1).irrefl h)

private lemma reducedColoring_adj_or {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2))
    (P : Finpartition (univ : Finset V)) (ε' : ℝ)
    (U W : P.parts) (h : (reducedGraph C P ε').Adj U W) :
    ((reducedColoring C P ε').labelGraph 0).Adj U W ∨
      ((reducedColoring C P ε').labelGraph 1).Adj U W := by
  rcases Fin.eq_zero_or_eq_succ ((reducedColoring C P ε').get U W h) with hc | ⟨j, hc⟩
  · exact .inl ((EdgeLabeling.labelGraph_adj _ _).mpr ⟨h, hc⟩)
  · rw [Subsingleton.elim j 0] at hc
    exact .inr ((EdgeLabeling.labelGraph_adj _ _).mpr ⟨h, hc⟩)

private lemma equipartition_part_sizes {S n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finpartition (univ : Finset V)}
    (hs_pos : 0 < #P.parts) (hs_ub : #P.parts ≤ S) (hn_S : S ≤ n)
    (hn_pow : (10 * S ^ 2) ^ 4 ≤ n) (hG : IsNFit n G) (hP : P.IsEquipartition) :
    (∀ U : P.parts, (n : ℝ) / S ≤ #U.1 ∧ 0 < #U.1) ∧
    (∀ U W' : P.parts, 10 * (n : ℝ) ^ (1.7 : ℝ) ≤ (#U.1 : ℝ) * (#W'.1 : ℝ)) := by
  have hs_r : (0 : ℝ) < #P.parts := Nat.cast_pos.mpr hs_pos
  have hS_pos : 0 < S := lt_of_lt_of_le hs_pos hs_ub
  have hS_r : (0 : ℝ) < S := Nat.cast_pos.mpr hS_pos
  have hn_r : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (lt_of_lt_of_le hS_pos hn_S)
  have hpart : ∀ U : P.parts, (n : ℝ) / S ≤ #U.1 ∧ 0 < #U.1 := fun U ↦ by
    have h1 := hP.average_le_card_part U.2
    rw [Finset.card_univ, hG.card_verts] at h1
    have hlt : 2 * n - 1 < #P.parts * ((2 * n - 1) / #P.parts + 1) := by
      have := Nat.div_add_mod (2 * n - 1) #P.parts
      have := Nat.mod_lt (2 * n - 1) hs_pos
      nlinarith
    have hle_mul : (2 * (n : ℝ)) ≤ (#P.parts : ℝ) * ((#U.1 : ℝ) + 1) := by
      exact_mod_cast (show 2 * n ≤ #P.parts * (#U.1 + 1) from
        (by omega : 2 * n ≤ #P.parts * ((2 * n - 1) / #P.parts + 1)).trans
          (Nat.mul_le_mul_left #P.parts (by omega)))
    have hU_lb : (2 * (n : ℝ)) / (#P.parts : ℝ) - 1 ≤ #U.1 := by
      linarith [(div_le_iff₀' hs_r).mpr hle_mul]
    have hs_le_S : (#P.parts : ℝ) ≤ S := by exact_mod_cast hs_ub
    have hS_le_n : (S : ℝ) ≤ n := by exact_mod_cast hn_S
    have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ n) hs_r hs_le_S
    have hns : 1 ≤ (n : ℝ) / S := (one_le_div hS_r).mpr hS_le_n
    have hlb : (n : ℝ) / S ≤ #U.1 := by
      have h2eq : (2 * (n : ℝ)) / (#P.parts : ℝ) = 2 * ((n : ℝ) / (#P.parts : ℝ)) := by ring
      linarith
    exact ⟨hlb, Nat.cast_pos (α := ℝ).mp (lt_of_lt_of_le (by positivity) hlb)⟩
  refine ⟨hpart, fun U W' ↦ ?_⟩
  have h10S2 : 10 * (S : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (10 * (S : ℝ) ^ 2) ^ 4 ≤ (n : ℝ) := by exact_mod_cast hn_pow
    have heq : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    by_contra! hlt
    linarith [pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 4 ≠ 0)]
  have hrpow : (n : ℝ) ^ (1.7 : ℝ) ≤ (n : ℝ) ^ (7 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn_r (by norm_num)
  have hsplit : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (7 / 4 : ℝ) = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  have hmain : 10 * (n : ℝ) ^ (1.7 : ℝ) ≤ ((n : ℝ) / S) * ((n : ℝ) / S) := by
    rw [show ((n : ℝ) / S) * ((n : ℝ) / S) = (n : ℝ) ^ 2 / (S : ℝ) ^ 2 by ring,
      le_div_iff₀ (by positivity : 0 < (S : ℝ) ^ 2),
      show 10 * (n : ℝ) ^ (1.7 : ℝ) * (S : ℝ) ^ 2 = (10 * (S : ℝ) ^ 2) * (n : ℝ) ^ (1.7 : ℝ) by
        ring]
    exact (mul_le_mul h10S2 hrpow (by positivity) (by positivity)).trans_eq hsplit
  exact hmain.trans (mul_le_mul (hpart U).1 (hpart W').1 (by positivity) (by positivity))

end Helpers

/-! ### 2. Excluding Non-Bipartite Matchings and Blue Triangles -/

section Obstructions

universe u

private lemma not_hasNonBipartiteMatching_of_cycleFree {ε' : ℝ} {S' n_match n m : ℕ}
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : G.EdgeLabeling (Fin 2)) (P : Finpartition (univ : Finset V)) (c : Fin 2)
    (hε'_pos : 0 < ε') (hε'_le : ε' ≤ 1 / 10 ^ 8)
    (hmatch : ∀ {a : ℝ}, 0 < a → a < 1 → ∀ {n : ℕ} {V : Type u} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj]
      (C : G.EdgeLabeling (Fin 2)) (P : Finpartition (univ : Finset V)) (c : Fin 2)
      (H : SimpleGraph P.parts), n_match ≤ n → IsNFit n G → P.IsEquipartition →
      1 / ε' ≤ (#P.parts : ℝ) → #P.parts ≤ S' → H ≤ (reducedColoring C P ε').labelGraph c →
      HasNonBipartiteMatching (a * #P.parts) H → ∃ W : Finset V,
        (∀ w ∈ W, ∃ U ∈ H.support, w ∈ U.1) ∧ (a - 2 * ε') * (2 * n) ≤ #W ∧
        (∃ u ∈ W, ∃ v ∈ W, u ≠ v ∧ (C.labelGraph c).Adj u v) ∧
        ∀ ⦃w w' : V⦄, w ∈ W → w' ∈ W → w ≠ w' →
          ∀ ⦃ℓ : ℕ⦄, 2 * #P.parts + 5 ≤ ℓ → (ℓ : ℝ) ≤ (a - 12 * ε') * (2 * n) →
          ∃ p : (C.labelGraph c).Walk w w', p.IsPath ∧ p.length = ℓ ∧
            ∀ z ∈ p.support, ∃ U ∈ H.support, z ∈ U.1)
    (hn : n_match ≤ n) (hG : IsNFit n G) (hP : P.IsEquipartition)
    (hs_lb : 1 / ε' ≤ (#P.parts : ℝ)) (hs_ub : #P.parts ≤ S') (hm_lb : 3 * #P.parts ≤ m)
    (hm_ub : m ≤ n) (hc_free : ¬(cycleGraph m ⊑ C.labelGraph c)) :
    ¬HasNonBipartiteMatching ((1 / 2 + 13 * (1 / 10 ^ 8 : ℝ)) * #P.parts)
      ((reducedColoring C P ε').labelGraph c) := by
  intro hM
  let a : ℝ := 1 / 2 + 13 * (1 / 10 ^ 8 : ℝ)
  have ha0 : 0 < a := by norm_num [a]
  have ha1 : a < 1 := by norm_num [a]
  obtain ⟨W, _, _, ⟨u, hu, v, hv, huv_ne, huv_adj⟩, hW_path⟩ :=
    hmatch ha0 ha1 C P c ((reducedColoring C P ε').labelGraph c) hn hG hP hs_lb hs_ub le_rfl hM
  have hs_100 : 100 ≤ #P.parts := by
    have h1 : (10 ^ 8 : ℝ) ≤ 1 / ε' := (le_div_iff₀ hε'_pos).mpr (by linarith)
    exact_mod_cast (by linarith : (100 : ℝ) ≤ #P.parts)
  have hm_len_lb : 2 * #P.parts + 5 ≤ m - 1 := by omega
  have hm_len_ub : ((m - 1 : ℕ) : ℝ) ≤ (a - 12 * ε') * (2 * n) := by
    have hm_r : ((m - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : m - 1 ≤ n)
    have hcoef : (1 / 2 : ℝ) ≤ a - 12 * ε' := by dsimp [a]; linarith
    calc ((m - 1 : ℕ) : ℝ) ≤ n := hm_r
      _ = (1 / 2 : ℝ) * (2 * n) := by ring
      _ ≤ (a - 12 * ε') * (2 * n) := by gcongr
  obtain ⟨p, hp, hplen, _⟩ := hW_path hu hv huv_ne hm_len_lb hm_len_ub
  have hcyc := cycleGraph_isContained_of_isPath_adj hp huv_adj.symm (by omega)
  rw [hplen, show m - 1 + 1 = m by omega] at hcyc
  exact hc_free hcyc

private lemma cliqueFree_three_of_cycleFree_odd {ε' : ℝ} {S' n_pair n k : ℕ}
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : G.EdgeLabeling (Fin 2)) (P : Finpartition (univ : Finset V))
    (hε'_pos : 0 < ε') (hε'_le : ε' ≤ 1 / 10 ^ 8)
    (hpair : ∀ {V' : Type u} [DecidableEq V'] (G' : SimpleGraph V') [DecidableRel G'.Adj]
      [G'.LocallyFinite] {V₁ V₂ : Finset V'},
      G'.IsStronglyUniform (2 * ε') V₁ V₂ → (1 / 6 : ℝ) ≤ (G'.edgeDensity V₁ V₂ : ℝ) →
      n_pair ≤ #V₁ → n_pair ≤ #V₂ → ∀ {v₁ v₂ : V'}, v₁ ∈ V₁ → v₂ ∈ V₂ →
      ∀ {k : ℕ}, Odd k → 3 ≤ k →
      (k : ℝ) ≤ 2 * (1 - 2 * (2 * ε') / (1 / 6 : ℝ)) * min #V₁ #V₂ →
      ∃ p : G'.Walk v₁ v₂, p.IsPath ∧ p.length = k ∧ ∀ z ∈ p.support, z ∈ V₁ ∪ V₂)
    (hG : IsNFit n G) (hn_S' : 14 * S' ^ 2 ≤ n) (hn_pair : 2 * S' * n_pair ≤ n)
    (hpart : ∀ U : P.parts, (n : ℝ) / S' ≤ #U.1 ∧ 0 < #U.1)
    (hprod : ∀ U W' : P.parts, 10 * (n : ℝ) ^ (1.7 : ℝ) ≤ (#U.1 : ℝ) * (#W'.1 : ℝ))
    (hk_odd : Odd k) (hk3 : 3 ≤ k) (hk_ub : k ≤ 7 * #P.parts) (hs_ub : #P.parts ≤ S')
    (hno₁ : ¬(cycleGraph k ⊑ C.labelGraph 1)) :
    ((reducedColoring C P ε').labelGraph 1).CliqueFree 3 := by
  classical
  let G_B := C.labelGraph 1
  by_contra hncf
  rw [CliqueFree] at hncf
  push Not at hncf
  obtain ⟨t, ht⟩ := hncf
  obtain ⟨U₁, U₂, U₃, h12, h13, h23, _⟩ := is3Clique_iff.mp ht
  have hdisj12 : Disjoint U₁.1 U₂.1 := P.disjoint U₁.2 U₂.2 (Subtype.coe_ne_coe.mpr h12.ne)
  have hdisj31 : Disjoint U₃.1 U₁.1 := P.disjoint U₃.2 U₁.2 (Subtype.coe_ne_coe.mpr h13.ne.symm)
  have hdisj32 : Disjoint U₃.1 U₂.1 := P.disjoint U₃.2 U₂.2 (Subtype.coe_ne_coe.mpr h23.ne.symm)
  have hu_of : ∀ {A B : P.parts}, ((reducedColoring C P ε').labelGraph 1).Adj A B →
      G_B.IsUniform ε' A.1 B.1 := fun hAB ↦ by
    have hABr := ((EdgeLabeling.labelGraph_adj _ _).mp hAB).1
    rw [reducedGraph_adj] at hABr
    exact hABr.2.2
  have hd_of : ∀ {A B : P.parts}, ((reducedColoring C P ε').labelGraph 1).Adj A B →
      (1 / 5 : ℝ) ≤ (G_B.edgeDensity A.1 B.1 : ℝ) :=
    fun hAB ↦ edgeDensity_ge_one_fifth_of_reducedColoring hG hAB (hprod _ _)
  have hε'_dens : ∀ {A B : P.parts}, ((reducedColoring C P ε').labelGraph 1).Adj A B →
      ε' < (G_B.edgeDensity A.1 B.1 : ℝ) / 100 := fun hAB ↦ by
    have hd := hd_of hAB; linarith
  obtain ⟨A₃, hA₃_sub, _, _, hA₃_gt, _, hA₃_deg, _, _, _⟩ :=
    exists_stronglyUniform_highDeg_subset G_B hε'_pos (hε'_dens h13.symm) hdisj31
      (hu_of h13.symm) rfl
  obtain ⟨B₃, hB₃_sub, _, _, hB₃_gt, _, hB₃_deg, _, _, _⟩ :=
    exists_stronglyUniform_highDeg_subset G_B hε'_pos (hε'_dens h23.symm) hdisj32
      (hu_of h23.symm) rfl
  have hAB₃_pos : 0 < #(A₃ ∩ B₃) := by
    have hU₃_pos : (0 : ℝ) < #U₃.1 := Nat.cast_pos.mpr (hpart U₃).2
    have hunion : (#(A₃ ∪ B₃) : ℝ) ≤ #U₃.1 :=
      Nat.cast_le.mpr (card_le_card (union_subset hA₃_sub hB₃_sub))
    have hinc : (#(A₃ ∪ B₃) : ℝ) + #(A₃ ∩ B₃) = #A₃ + #B₃ := by
      exact_mod_cast card_union_add_card_inter A₃ B₃
    have h34_A : (3 / 4 : ℝ) * #U₃.1 < #A₃ := by
      have : (3 / 4 : ℝ) ≤ 1 - ε' := by linarith
      nlinarith
    have h34_B : (3 / 4 : ℝ) * #U₃.1 < #B₃ := by
      have : (3 / 4 : ℝ) ≤ 1 - ε' := by linarith
      nlinarith
    exact Nat.cast_pos (α := ℝ).mp (by linarith)
  obtain ⟨w, hw⟩ := card_pos.mp hAB₃_pos
  rw [mem_inter] at hw
  obtain ⟨hwA₃, hwB₃⟩ := hw
  obtain ⟨W₁, hW₁_sub, W₂, hW₂_sub, hW₁_gt, hW₂_gt, _, _, hW_dens, hsu⟩ :=
    exists_stronglyUniform_highDeg_subset G_B hε'_pos (hε'_dens h12) hdisj12 (hu_of h12) rfl
  have hw_deg_W₁ : (1 / 5 - 2 * ε') * #U₁.1 ≤ #(G_B.neighborFinset w ∩ W₁) := by
    have hcov : G_B.neighborFinset w ∩ U₁.1 ⊆ (G_B.neighborFinset w ∩ W₁) ∪ (U₁.1 \ W₁) :=
      fun z hz ↦ by
        rw [mem_inter] at hz; rw [mem_union, mem_inter, mem_sdiff]
        by_cases hzW : z ∈ W₁; exacts [.inl ⟨hz.1, hzW⟩, .inr ⟨hz.2, hzW⟩]
    have hle_r : (#(G_B.neighborFinset w ∩ U₁.1) : ℝ) ≤
        #(G_B.neighborFinset w ∩ W₁) + #(U₁.1 \ W₁) := by
      exact_mod_cast (card_le_card hcov).trans (card_union_le _ _)
    have hsdiff_r : (#(U₁.1 \ W₁) : ℝ) + #W₁ = #U₁.1 := by
      exact_mod_cast card_sdiff_add_card_eq_card hW₁_sub
    have h1 := (mul_le_mul_of_nonneg_right (by linarith [hd_of h13.symm] :
      (1 / 5 - ε') ≤ (G_B.edgeDensity U₃.1 U₁.1 : ℝ) - ε')
      (Nat.cast_nonneg (α := ℝ) #U₁.1)).trans (hA₃_deg w hwA₃)
    linarith
  have hw_deg_W₂ : (1 / 5 - 2 * ε') * #U₂.1 ≤ #(G_B.neighborFinset w ∩ W₂) := by
    have hcov : G_B.neighborFinset w ∩ U₂.1 ⊆ (G_B.neighborFinset w ∩ W₂) ∪ (U₂.1 \ W₂) :=
      fun z hz ↦ by
        rw [mem_inter] at hz; rw [mem_union, mem_inter, mem_sdiff]
        by_cases hzW : z ∈ W₂; exacts [.inl ⟨hz.1, hzW⟩, .inr ⟨hz.2, hzW⟩]
    have hle_r : (#(G_B.neighborFinset w ∩ U₂.1) : ℝ) ≤
        #(G_B.neighborFinset w ∩ W₂) + #(U₂.1 \ W₂) := by
      exact_mod_cast (card_le_card hcov).trans (card_union_le _ _)
    have hsdiff_r : (#(U₂.1 \ W₂) : ℝ) + #W₂ = #U₂.1 := by
      exact_mod_cast card_sdiff_add_card_eq_card hW₂_sub
    have h1 := (mul_le_mul_of_nonneg_right (by linarith [hd_of h23.symm] :
      (1 / 5 - ε') ≤ (G_B.edgeDensity U₃.1 U₂.1 : ℝ) - ε')
      (Nat.cast_nonneg (α := ℝ) #U₂.1)).trans (hB₃_deg w hwB₃)
    linarith
  rcases eq_or_lt_of_le hk3 with rfl | hk3_lt
  · let N₁ := G_B.neighborFinset w ∩ W₁
    let N₂ := G_B.neighborFinset w ∩ W₂
    have hN₁_sub : N₁ ⊆ W₁ := inter_subset_right
    have hN₂_sub : N₂ ⊆ W₂ := inter_subset_right
    have hN₁_eps : (#W₁ : ℝ) * (2 * ε') ≤ #N₁ := by
      have hW₁_le : (#W₁ : ℝ) ≤ #U₁.1 := Nat.cast_le.mpr (card_le_card hW₁_sub)
      nlinarith [Nat.cast_nonneg (α := ℝ) #U₁.1]
    have hN₂_eps : (#W₂ : ℝ) * (2 * ε') ≤ #N₂ := by
      have hW₂_le : (#W₂ : ℝ) ≤ #U₂.1 := Nat.cast_le.mpr (card_le_card hW₂_sub)
      nlinarith [Nat.cast_nonneg (α := ℝ) #U₂.1]
    have habs := hsu.isUniform hN₁_sub hN₂_sub hN₁_eps hN₂_eps
    have hW_lb : (1 / 5 - ε' : ℝ) ≤ (G_B.edgeDensity W₁ W₂ : ℝ) := by
      linarith [(abs_sub_lt_iff.mp hW_dens).2, hd_of h12]
    have hN_pos : (0 : ℝ) < (G_B.edgeDensity N₁ N₂ : ℝ) := by
      linarith [(abs_sub_lt_iff.mp habs).2]
    have hne : (G_B.interedges N₁ N₂).Nonempty := by
      by_contra hem
      rw [not_nonempty_iff_eq_empty] at hem
      rw [edgeDensity_def, hem, card_empty] at hN_pos
      simp at hN_pos
    obtain ⟨⟨x, y⟩, hxy⟩ := hne
    rw [mem_interedges_iff] at hxy
    obtain ⟨hxN₁, hyN₂, hxy_adj⟩ := hxy
    have hwx : G_B.Adj w x := (mem_neighborFinset G_B w x).mp (mem_inter.mp hxN₁).1
    have hwy : G_B.Adj w y := (mem_neighborFinset G_B w y).mp (mem_inter.mp hyN₂).1
    have hxU₁ : x ∈ U₁.1 := hW₁_sub (mem_inter.mp hxN₁).2
    have hyU₂ : y ∈ U₂.1 := hW₂_sub (mem_inter.mp hyN₂).2
    have hwU₃ : w ∈ U₃.1 := hA₃_sub hwA₃
    let p : G_B.Walk w y := Walk.cons hwx (Walk.cons hxy_adj .nil)
    have hp : p.IsPath := by
      rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
      refine ⟨⟨Walk.IsPath.nil, fun h ↦ ?_⟩, fun h ↦ ?_⟩
      · rw [Walk.mem_support_nil_iff] at h
        rw [h] at hxU₁
        exact Finset.disjoint_left.mp hdisj12 hxU₁ hyU₂
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at h
        rcases h with rfl | rfl
        · exact Finset.disjoint_left.mp hdisj31 hwU₃ hxU₁
        · exact Finset.disjoint_left.mp hdisj32 hwU₃ hyU₂
    exact hno₁ (cycleGraph_isContained_of_isPath_adj hp hwy.symm (by simp [p]))
  · have hk5 : 5 ≤ k := by obtain ⟨m, rfl⟩ := hk_odd; omega
    have hw_W₁_pos : 0 < #(G_B.neighborFinset w ∩ W₁) := by
      have hU₁_pos : (0 : ℝ) < #U₁.1 := Nat.cast_pos.mpr (hpart U₁).2
      exact Nat.cast_pos (α := ℝ).mp ((mul_pos (by linarith) hU₁_pos).trans_le hw_deg_W₁)
    have hw_W₂_pos : 0 < #(G_B.neighborFinset w ∩ W₂) := by
      have hU₂_pos : (0 : ℝ) < #U₂.1 := Nat.cast_pos.mpr (hpart U₂).2
      exact Nat.cast_pos (α := ℝ).mp ((mul_pos (by linarith) hU₂_pos).trans_le hw_deg_W₂)
    obtain ⟨v₁, hv₁_mem⟩ := card_pos.mp hw_W₁_pos
    obtain ⟨v₂, hv₂_mem⟩ := card_pos.mp hw_W₂_pos
    rw [mem_inter, mem_neighborFinset] at hv₁_mem hv₂_mem
    have hS'_pos : (0 : ℝ) < S' := Nat.cast_pos.mpr (lt_of_lt_of_le (Finset.card_pos.mpr
      ⟨U₁.1, U₁.2⟩) hs_ub)
    have hn_pair_W : ∀ U : P.parts, ∀ W' : Finset V, (1 - ε') * #U.1 < #W' → n_pair ≤ #W' := by
      intro U W' hW'
      have h1 : (2 * S' * n_pair : ℝ) ≤ n := by exact_mod_cast hn_pair
      have h2 : (n_pair : ℝ) ≤ (1 - ε') * ((n : ℝ) / S') := by
        rw [mul_div_assoc', le_div_iff₀ hS'_pos]; nlinarith
      exact Nat.cast_le (α := ℝ).mp (h2.trans ((mul_le_mul_of_nonneg_left (hpart U).1
        (by linarith)).trans hW'.le))
    have hd_sixth : (1 / 6 : ℝ) ≤ (G_B.edgeDensity W₁ W₂ : ℝ) := by
      linarith [(abs_sub_lt_iff.mp hW_dens).2, hd_of h12]
    have hkub_r : ((k - 2 : ℕ) : ℝ) ≤
        2 * (1 - 2 * (2 * ε') / (1 / 6 : ℝ)) * min #W₁ #W₂ := by
      have h14 : (14 * (S' : ℝ) ^ 2 : ℝ) ≤ n := by exact_mod_cast hn_S'
      have h7S' : (7 * S' : ℝ) ≤ (n : ℝ) / (2 * S') := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hk_le : ((k - 2 : ℕ) : ℝ) ≤ 7 * S' := by
        exact_mod_cast (by omega : k - 2 ≤ 7 * S')
      have hW₁_ns : (1 - ε') * ((n : ℝ) / S') ≤ #W₁ :=
        (mul_le_mul_of_nonneg_left (hpart U₁).1 (by linarith)).trans hW₁_gt.le
      have hW₂_ns : (1 - ε') * ((n : ℝ) / S') ≤ #W₂ :=
        (mul_le_mul_of_nonneg_left (hpart U₂).1 (by linarith)).trans hW₂_gt.le
      rw [Nat.cast_min]
      have hmin_ns : (1 - ε') * ((n : ℝ) / S') ≤ min (#W₁ : ℝ) (#W₂ : ℝ) := le_min hW₁_ns hW₂_ns
      have hns_nn : (0 : ℝ) ≤ (n : ℝ) / S' := by positivity
      have hcoef : (1 / 2 : ℝ) ≤ 2 * (1 - 2 * (2 * ε') / (1 / 6 : ℝ)) * (1 - ε') := by nlinarith
      have h2_nn : (0 : ℝ) ≤ 2 * (1 - 2 * (2 * ε') / (1 / 6 : ℝ)) := by linarith
      have hmin_lb : (n : ℝ) / (2 * S') ≤
          2 * (1 - 2 * (2 * ε') / (1 / 6 : ℝ)) * min (#W₁ : ℝ) (#W₂ : ℝ) :=
        calc (n : ℝ) / (2 * S') = (1 / 2 : ℝ) * ((n : ℝ) / S') := by ring
          _ ≤ (2 * (1 - 2 * (2 * ε') / (1 / 6 : ℝ)) * (1 - ε')) * ((n : ℝ) / S') :=
              mul_le_mul_of_nonneg_right hcoef hns_nn
          _ = 2 * (1 - 2 * (2 * ε') / (1 / 6 : ℝ)) * ((1 - ε') * ((n : ℝ) / S')) := by ring
          _ ≤ 2 * (1 - 2 * (2 * ε') / (1 / 6 : ℝ)) * min (#W₁ : ℝ) (#W₂ : ℝ) :=
              mul_le_mul_of_nonneg_left hmin_ns h2_nn
      exact hk_le.trans (h7S'.trans hmin_lb)
    obtain ⟨p, hp, hplen, hpsupp⟩ := hpair G_B hsu hd_sixth
      (hn_pair_W U₁ W₁ hW₁_gt) (hn_pair_W U₂ W₂ hW₂_gt) hv₁_mem.2 hv₂_mem.2
      (by obtain ⟨m, rfl⟩ := hk_odd; exact ⟨m - 1, by omega⟩) (by omega) hkub_r
    have hw_not_p : w ∉ p.support := fun hw_in ↦ by
      rcases mem_union.mp (hpsupp w hw_in) with hw₁ | hw₂
      · exact Finset.disjoint_left.mp hdisj31 (hA₃_sub hwA₃) (hW₁_sub hw₁)
      · exact Finset.disjoint_left.mp hdisj32 (hA₃_sub hwA₃) (hW₂_sub hw₂)
    have hp' : (p.concat hv₂_mem.1.symm).IsPath := hp.concat hw_not_p hv₂_mem.1.symm
    have hcyc := cycleGraph_isContained_of_isPath_adj hp' hv₁_mem.1
      (by rw [Walk.length_concat]; omega)
    rw [Walk.length_concat, hplen, show k - 2 + 1 + 1 = k by omega] at hcyc
    exact hno₁ hcyc

end Obstructions

/-! ### 3. Main Theorem of Section 4 -/

section MainRL

private lemma disjoint_biUnion_parts {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (univ : Finset V)) {W₁ W₂ : Finset P.parts} (hdisj : Disjoint W₁ W₂)
    {z : V} {U₁ U₂ : P.parts} (hU₁ : U₁ ∈ W₁) (hU₂ : U₂ ∈ W₂) (hz₁ : z ∈ U₁.1) (hz₂ : z ∈ U₂.1) :
    False := by
  have hne : U₁ ≠ U₂ := fun h ↦ Finset.disjoint_left.mp hdisj hU₁ (h ▸ hU₂)
  exact Finset.disjoint_left.mp (P.disjoint U₁.2 U₂.2 (Subtype.coe_ne_coe.mpr hne)) hz₁ hz₂

private lemma not_two_disjoint_cross_edges_of_cycleFree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : G.EdgeLabeling (Fin 2)) (P : Finpartition (univ : Finset V))
    (c : Fin 2) {W₁ W₂ : Finset P.parts} (hW_disj : Disjoint W₁ W₂)
    {V₁' V₂' : Finset V} {m : ℕ} (hm_lb : 4 * #P.parts + 14 ≤ m)
    (hV₁'_path : ∀ ⦃w w' : V⦄, w ∈ V₁' → w' ∈ V₁' → w ≠ w' →
      ∀ ⦃ℓ : ℕ⦄, 2 * #P.parts + 5 ≤ ℓ → ℓ ≤ m / 2 →
      ∃ p : (C.labelGraph c).Walk w w', p.IsPath ∧ p.length = ℓ ∧
        ∀ z ∈ p.support, ∃ U ∈ W₁, z ∈ U.1)
    (hV₂'_path : ∀ ⦃w w' : V⦄, w ∈ V₂' → w' ∈ V₂' → w ≠ w' →
      ∀ ⦃ℓ : ℕ⦄, 2 * #P.parts + 5 ≤ ℓ → ℓ ≤ m / 2 →
      ∃ p : (C.labelGraph c).Walk w w', p.IsPath ∧ p.length = ℓ ∧
        ∀ z ∈ p.support, ∃ U ∈ W₂, z ∈ U.1)
    (hc_free : ¬(cycleGraph m ⊑ C.labelGraph c))
    (u₁ u₂ v₁ v₂ : V) (hu₁ : u₁ ∈ V₁') (hu₂ : u₂ ∈ V₁') (hv₁ : v₁ ∈ V₂') (hv₂ : v₂ ∈ V₂')
    (hu_ne : u₁ ≠ u₂) (hv_ne : v₁ ≠ v₂)
    (h1 : (C.labelGraph c).Adj u₁ v₁) (h2 : (C.labelGraph c).Adj u₂ v₂) : False := by
  let L₁ : ℕ := m / 2
  let L₂ : ℕ := m - m / 2 - 2
  obtain ⟨p₁, hp₁, hL₁, hp₁_sup⟩ :=
    hV₁'_path hu₁ hu₂ hu_ne (ℓ := L₁) (by dsimp only [L₁]; omega) le_rfl
  obtain ⟨p₂, hp₂, hL₂, hp₂_sup⟩ :=
    hV₂'_path hv₂ hv₁ hv_ne.symm (ℓ := L₂) (by dsimp only [L₂]; omega) (by dsimp only [L₂]; omega)
  have hdisj_sup : ∀ z ∈ p₁.support, z ∉ p₂.support := fun z hz₁ hz₂ ↦ by
    obtain ⟨U₁, hU₁, hzU₁⟩ := hp₁_sup z hz₁
    obtain ⟨U₂, hU₂, hzU₂⟩ := hp₂_sup z hz₂
    exact disjoint_biUnion_parts P hW_disj hU₁ hU₂ hzU₁ hzU₂
  let p_mid : (C.labelGraph c).Walk u₂ v₁ := Walk.cons h2 p₂
  have hp_mid : p_mid.IsPath :=
    (Walk.cons_isPath_iff h2 p₂).mpr ⟨hp₂, fun h ↦ hdisj_sup u₂ p₁.end_mem_support h⟩
  let q : (C.labelGraph c).Walk u₁ v₁ := p₁.append p_mid
  have hq : q.IsPath := by
    rw [Walk.isPath_append']
    refine ⟨hp₁.dropLast, hp_mid, fun z hz₁ hz₂ ↦ ?_⟩
    have hz₁' := List.mem_of_mem_dropLast hz₁
    simp only [p_mid, Walk.support_cons, List.mem_cons] at hz₂
    rcases hz₂ with rfl | hz₂'
    · have hnd := hp₁.support_nodup
      have hnil := Walk.not_nil_iff_lt_length.mpr (by omega : 0 < p₁.length)
      rw [← Walk.support_dropLast_concat hnil, Walk.support_dropLast hnil, List.nodup_append] at hnd
      exact hnd.2.2 _ hz₁ z (List.mem_singleton.mpr rfl) rfl
    · exact hdisj_sup z hz₁' hz₂'
  have hq_ge : 2 ≤ q.length := by
    simp only [q, p_mid, Walk.length_append, Walk.length_cons, hL₁, hL₂]; omega
  have hq_eq : q.length + 1 = m := by
    simp only [q, p_mid, Walk.length_append, Walk.length_cons, hL₁, hL₂]; omega
  have hcyc := cycleGraph_isContained_of_isPath_adj hq h1.symm hq_ge
  rw [hq_eq] at hcyc
  exact hc_free hcyc

universe uRL

/-- **Lemma 2.1** (`main.tex` lines 250–254 & Section 4 lines 587–626): there
exists `n₁ : ℕ` such that for every `n ≥ n₁`, every `n`-fit graph `G` on `V`, every two-coloring
`C : G.EdgeLabeling (Fin 2)`, and every odd `k ≤ n`, if `C.labelGraph 0` contains no copy of
`cycleGraph n` and `C.labelGraph 1` contains no copy of `cycleGraph k`, then there exist disjoint
subsets `V₁, V₂ : Finset V` with `#V₁, #V₂ ≥ 0.99 * n` and a color `c : Fin 2` such that all
`G`-edges between `V₁` and `V₂` receive color `c`. -/
theorem lemma_regularity_bipartite_pairs :
    ∃ n₁ : ℕ, ∀ ⦃n k : ℕ⦄ {V : Type uRL} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2)),
      n₁ ≤ n → IsNFit n G → Odd k → k ≤ n →
      ¬(cycleGraph n ⊑ C.labelGraph 0) → ¬(cycleGraph k ⊑ C.labelGraph 1) →
      ∃ V₁ V₂ : Finset V, Disjoint V₁ V₂ ∧ (0.99 : ℝ) * n ≤ #V₁ ∧ (0.99 : ℝ) * n ≤ #V₂ ∧
        ∃ c : Fin 2, ∀ ⦃u v : V⦄, u ∈ V₁ → v ∈ V₂ → G.Adj u v → (C.labelGraph c).Adj u v := by
  let ε : ℝ := 1 / 10 ^ 8
  have hε_pos : 0 < ε := by norm_num [ε]
  have hε_ub : ε ≤ 10⁻¹ ^ 5 := by norm_num [ε]
  have hsqrt_ε : √ε = 1 / 10 ^ 4 := by
    rw [show ε = (1 / 10 ^ 4 : ℝ) ^ 2 by norm_num [ε], Real.sqrt_sq (by norm_num)]
  obtain ⟨s₀, hs₀⟩ := lemma_reducedColoring_bipartite_of_no_matching hε_pos hε_ub
  let ε' : ℝ := min ε (1 / (max s₀ 1 : ℝ))
  have hε'_pos : 0 < ε' := lt_min hε_pos (div_pos one_pos (by positivity))
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_ub : ε' < 10⁻¹ ^ 5 := lt_of_le_of_lt hε'_le (by norm_num [ε])
  have hinv_s₀ : (s₀ : ℝ) ≤ 1 / ε' := by
    have hs_pos : (0 : ℝ) < max (s₀ : ℝ) 1 := by positivity
    calc (s₀ : ℝ) ≤ max (s₀ : ℝ) 1 := le_max_left _ _
      _ = 1 / (1 / max (s₀ : ℝ) 1) := by rw [one_div_one_div]
      _ ≤ 1 / ε' := one_div_le_one_div_of_le hε'_pos (min_le_right _ _)
  obtain ⟨S', hS'⟩ := lemma_two_color_regularity hε'_pos
  obtain ⟨n_match, hn_match⟩ := lemma_regularity_matching_paths_sharp.{uRL} hε'_pos hε'_ub S'
  obtain ⟨n_pair, hn_pair⟩ := fact_odd_path_of_stronglyUniform.{uRL} (ε := 2 * ε') (d₀ := 1 / 6)
    (by linarith) (by linarith)
  let n₁ : ℕ := max (⌈1 / ε'⌉₊ + 1)
    (max n_match (max ((10 * S' ^ 2) ^ 4) (max (14 * S' ^ 2) (max (2 * S' * n_pair) 1000))))
  refine ⟨n₁, fun {n k V} _ _ G _ C hn hG hk_odd hk_le hno₀ hno₁ ↦ ?_⟩
  have hn_ceil : ⌈1 / ε'⌉₊ + 1 ≤ n := (le_max_left _ _).trans hn
  have h1 := (le_max_right _ _).trans hn
  have hn_m : n_match ≤ n := (le_max_left _ _).trans h1
  have h2 := (le_max_right _ _).trans h1
  have hn_pow : (10 * S' ^ 2) ^ 4 ≤ n := (le_max_left _ _).trans h2
  have h3 := (le_max_right _ _).trans h2
  have hn_S2 : 14 * S' ^ 2 ≤ n := (le_max_left _ _).trans h3
  have h4 := (le_max_right _ _).trans h3
  have hn_p : 2 * S' * n_pair ≤ n := (le_max_left _ _).trans h4
  have hn_1000 : 1000 ≤ n := (le_max_right _ _).trans h4
  have hk3 : 3 ≤ k := by
    by_contra hk_lt
    have hk1 : k = 1 := by obtain ⟨m, rfl⟩ := hk_odd; omega
    subst hk1
    have : Nonempty V :=
      Fintype.card_pos_iff.mp (by rw [hG.card_verts]; have := hG.one_le; omega)
    exact hno₁ (cycleGraph_one_isContained_of_nonempty _)
  have hV_lb : ⌈1 / ε'⌉₊ ≤ Fintype.card V := by
    rw [hG.card_verts]; have := hG.one_le; omega
  obtain ⟨P, hP_eq, hs_lb, hs_ub, hU0, hU1⟩ := hS' G C hV_lb
  have hs_pos : 0 < #P.parts := Nat.cast_pos (α := ℝ).mp
    ((div_pos one_pos hε'_pos).trans_le hs_lb)
  have hs_100 : 10 ^ 8 ≤ #P.parts := by
    have h1 : (10 ^ 8 : ℝ) ≤ 1 / ε' := (le_div_iff₀ hε'_pos).mpr (by dsimp [ε] at hε'_le; linarith)
    exact_mod_cast h1.trans hs_lb
  have hn_S' : S' ≤ n := le_trans (by
    have hS'_pos : 1 ≤ S' := le_trans hs_pos hs_ub
    calc S' ≤ 14 * S' * S' := Nat.le_mul_of_pos_left S' (by positivity)
      _ = 14 * S' ^ 2 := by ring) hn_S2
  obtain ⟨hpart, hprod⟩ := equipartition_part_sizes hs_pos hs_ub hn_S' hn_pow hG hP_eq
  let K := reducedGraph C P ε'
  let R := (reducedColoring C P ε').labelGraph 0
  let B := (reducedColoring C P ε').labelGraph 1
  let hpart_KRB := reducedColoring_adj_or C P ε'
  have hK_eps' : IsAlmostComplete ε' K := isAlmostComplete_reducedGraph hε'_pos.le hU0 hU1
  have hK_eps : IsAlmostComplete ε K := by
    rw [isAlmostComplete_iff] at hK_eps' ⊢
    exact hK_eps'.trans (mul_le_mul_of_nonneg_right hε'_le (sq_nonneg _))
  have hs_s₀ : s₀ ≤ Fintype.card P.parts := by
    rw [Fintype.card_coe]; exact_mod_cast hinv_s₀.trans hs_lb
  have hs_sqrt : 1 / √ε ≤ Fintype.card P.parts := by
    rw [Fintype.card_coe, hsqrt_ε]
    have h2 : (10 ^ 8 : ℝ) ≤ #P.parts := by exact_mod_cast hs_100
    linarith
  have hn_s7 : 7 * #P.parts ≤ n := by
    have : 7 * #P.parts ≤ 14 * S' ^ 2 := by nlinarith
    exact this.trans hn_S2
  have hnoR : ¬HasNonBipartiteMatching ((1 / 2 + 13 * ε) * Fintype.card P.parts) R := by
    rw [Fintype.card_coe]
    exact not_hasNonBipartiteMatching_of_cycleFree C P 0 hε'_pos hε'_le
      (fun {a} ha0 ha1 {n V} _ _ {G} _ C P c H hn hG hP hs_lb hs_ub hH hM ↦
        hn_match ha0 ha1 C P c H hn hG hP hs_lb hs_ub hH hM)
      hn_m hG hP_eq hs_lb hs_ub (by omega : 3 * #P.parts ≤ n) le_rfl hno₀
  have hstruct : ∃ (c_bip c_dense : Fin 2) (m_forb : ℕ) (W₁ W₂ : Finset P.parts),
      c_bip ≠ c_dense ∧ 7 * #P.parts ≤ m_forb ∧ m_forb ≤ n ∧
      ¬(cycleGraph m_forb ⊑ C.labelGraph c_dense) ∧ Disjoint W₁ W₂ ∧
      (1 / 2 - 13 * √ε) * #P.parts ≤ #W₁ ∧ (1 / 2 - 13 * √ε) * #P.parts ≤ #W₂ ∧
      (∀ u ∈ W₁, ∀ v ∈ W₁, ¬((reducedColoring C P ε').labelGraph c_bip).Adj u v) ∧
      (∀ u ∈ W₂, ∀ v ∈ W₂, ¬((reducedColoring C P ε').labelGraph c_bip).Adj u v) := by
    by_cases hk7 : k ≤ 7 * #P.parts
    · have hB_cf : B.CliqueFree 3 :=
        cliqueFree_three_of_cycleFree_odd C P hε'_pos hε'_le
          (fun {V'} _ G' _ _ {V₁ V₂} hsu hd h1 h2 {v₁ v₂} hv₁ hv₂ {k} ho h3 hkub ↦
            hn_pair G' hsu hd h1 h2 hv₁ hv₂ ho h3 hkub)
          hG hn_S2 hn_p hpart hprod hk_odd hk3 hk7 hs_ub hno₁
      obtain ⟨W₁, W₂, hdisjW, hW₁_ge, hW₂_ge, hW₁_ind, hW₂_ind⟩ :=
        lemma_reducedColoring_bipartite_of_cliqueFree hε_pos hε_ub hs_sqrt hK_eps
          hpart_KRB (by simpa [R] using hnoR) hB_cf
      rw [Fintype.card_coe] at hW₁_ge hW₂_ge
      exact ⟨1, 0, n, W₁, W₂, by decide, hn_s7, le_rfl, hno₀, hdisjW,
        hW₁_ge, hW₂_ge, hW₁_ind, hW₂_ind⟩
    · push Not at hk7
      have hnoB : ¬HasNonBipartiteMatching ((1 / 2 + 13 * ε) * Fintype.card P.parts) B := by
        rw [Fintype.card_coe]
        exact not_hasNonBipartiteMatching_of_cycleFree C P 1 hε'_pos hε'_le
          (fun {a} ha0 ha1 {n V} _ _ {G} _ C P c H hn hG hP hs_lb hs_ub hH hM ↦
            hn_match ha0 ha1 C P c H hn hG hP hs_lb hs_ub hH hM)
          hn_m hG hP_eq hs_lb hs_ub (by omega : 3 * #P.parts ≤ k) hk_le hno₁
      obtain ⟨W₁, W₂, hdisjW, hW₁_ge, hW₂_ge, hcases⟩ :=
        hs₀ hs_s₀ hK_eps hpart_KRB hnoR hnoB
      rw [Fintype.card_coe] at hW₁_ge hW₂_ge
      have h4_13 : (1 / 2 - 13 * √ε) * #P.parts ≤ (1 / 2 - 4 * √ε) * #P.parts :=
        mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg ε]) (Nat.cast_nonneg _)
      rcases hcases with ⟨hR₁, hR₂⟩ | ⟨hB₁, hB₂⟩
      · exact ⟨0, 1, k, W₁, W₂, by decide, by omega, hk_le, hno₁, hdisjW,
          h4_13.trans hW₁_ge, h4_13.trans hW₂_ge, hR₁, hR₂⟩
      · exact ⟨1, 0, n, W₁, W₂, by decide, hn_s7, le_rfl, hno₀, hdisjW,
          h4_13.trans hW₁_ge, h4_13.trans hW₂_ge, hB₁, hB₂⟩
  obtain ⟨c_bip, c_dense, m_forb, W₁, W₂, hcd_ne, hm_lb, hm_ub, hm_free, hW_disj,
    hW₁_ge, hW₂_ge, hW₁_no, hW₂_no⟩ := hstruct
  let G_cd := (reducedColoring C P ε').labelGraph c_dense
  have lift_side : ∀ {W_s : Finset P.parts}, (1 / 2 - 13 * √ε) * #P.parts ≤ #W_s →
      (∀ u ∈ W_s, ∀ v ∈ W_s, ¬((reducedColoring C P ε').labelGraph c_bip).Adj u v) →
      ∃ V' : Finset V, (∀ w ∈ V', ∃ U ∈ W_s, w ∈ U.1) ∧ (0.996 : ℝ) * n ≤ #V' ∧
        ∀ ⦃w w' : V⦄, w ∈ V' → w' ∈ V' → w ≠ w' →
          ∀ ⦃ℓ : ℕ⦄, 2 * #P.parts + 5 ≤ ℓ → ℓ ≤ m_forb / 2 →
          ∃ p : (C.labelGraph c_dense).Walk w w', p.IsPath ∧ p.length = ℓ ∧
            ∀ z ∈ p.support, ∃ U ∈ W_s, z ∈ U.1 := fun {W_s} hWs_ge hWs_no ↦ by
    let H_s : SimpleGraph P.parts :=
      { Adj := fun U W' ↦ U ∈ W_s ∧ W' ∈ W_s ∧ G_cd.Adj U W'
        symm := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.symm⟩⟩
        loopless := ⟨fun _ ⟨_, _, h⟩ ↦ G_cd.irrefl h⟩ }
    have hH_le : H_s ≤ G_cd := fun _ _ h ↦ h.2.2
    have hH_supp : ∀ U ∈ H_s.support, U ∈ W_s := fun U ⟨W', hUW⟩ ↦ hUW.1
    have hWs_11 : 11 * √ε * Fintype.card P.parts ≤ #W_s := by
      rw [Fintype.card_coe]
      have h_le : 11 * √ε * #P.parts ≤ (1 / 2 - 13 * √ε) * #P.parts := by
        have h1 : 11 * √ε ≤ 1 / 2 - 13 * √ε := by rw [hsqrt_ε]; norm_num
        exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      exact h_le.trans hWs_ge
    have hmono : ∀ ⦃u v : P.parts⦄, u ∈ W_s → v ∈ W_s → K.Adj u v → H_s.Adj u v := by
      intro u v hu hv hKuv
      refine ⟨hu, hv, ?_⟩
      rcases hpart_KRB u v hKuv with h0 | h1
      · fin_cases c_dense
        · exact h0
        · have hc_eq : c_bip = 0 := by fin_cases c_bip <;> first | exact absurd rfl hcd_ne | rfl
          exact absurd h0 (hc_eq ▸ hWs_no u hu v hv)
      · fin_cases c_dense
        · have hc_eq : c_bip = 1 := by fin_cases c_bip <;> first | exact absurd rfl hcd_ne | rfl
          exact absurd h1 (hc_eq ▸ hWs_no u hu v hv)
        · exact h1
    have hM_raw := hasNonBipartiteMatching_of_almostComplete_monochromatic hε_pos hs_sqrt hK_eps
      hWs_11 hmono
    have ha_thresh : (0.4985 : ℝ) * #P.parts ≤ (#W_s : ℝ) - 2 * √ε * Fintype.card P.parts := by
      rw [Fintype.card_coe]
      have h1 : (0.4985 : ℝ) * #P.parts ≤ ((1 / 2 - 13 * √ε) - 2 * √ε) * #P.parts := by
        have h2 : (0.4985 : ℝ) ≤ (1 / 2 - 13 * √ε) - 2 * √ε := by rw [hsqrt_ε]; norm_num
        exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
      linarith
    have hM_sharp := hM_raw.mono_threshold ha_thresh
    obtain ⟨V', hV'_sup, hV'_card, _, hV'_path⟩ :=
      hn_match (a := 0.4985) (by norm_num) (by norm_num) C P c_dense H_s hn_m hG hP_eq
        hs_lb hs_ub hH_le hM_sharp
    refine ⟨V', fun w hw ↦ ?_, ?_, fun w w' hw hw' hww' ℓ hℓ_lb hℓ_ub ↦ ?_⟩
    · obtain ⟨U, hU, hwU⟩ := hV'_sup w hw
      exact ⟨U, hH_supp U hU, hwU⟩
    · have : (0.996 : ℝ) ≤ (0.4985 - 2 * ε') * 2 := by dsimp [ε] at hε'_le; linarith
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    · have hℓ_ub_r : (ℓ : ℝ) ≤ (0.4985 - 12 * ε') * (2 * n) := by
        have h1 : (ℓ : ℝ) ≤ (n : ℝ) / 2 := by
          have : 2 * ℓ ≤ n := by omega
          exact_mod_cast (by linarith [show (2 : ℝ) * ℓ ≤ n by exact_mod_cast this] :
            (ℓ : ℝ) ≤ (n : ℝ) / 2)
        have h2 : (1 / 4 : ℝ) ≤ 0.4985 - 12 * ε' := by dsimp [ε] at hε'_le; linarith
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith [show (n : ℝ) / 2 ≤ (0.4985 - 12 * ε') * (2 * n) by nlinarith]
      obtain ⟨p, hp, hplen, hpsup⟩ := hV'_path hw hw' hww' hℓ_lb hℓ_ub_r
      exact ⟨p, hp, hplen, fun z hz ↦ let ⟨U, hU, hzU⟩ := hpsup z hz; ⟨U, hH_supp U hU, hzU⟩⟩
  obtain ⟨V₁', hV₁'_sup, hV₁'_card, hV₁'_path⟩ := lift_side hW₁_ge hW₁_no
  obtain ⟨V₂', hV₂'_sup, hV₂'_card, hV₂'_path⟩ := lift_side hW₂_ge hW₂_no
  have hV'_disj : Disjoint V₁' V₂' := Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
    obtain ⟨U₁, hU₁, hzU₁⟩ := hV₁'_sup z hz₁
    obtain ⟨U₂, hU₂, hzU₂⟩ := hV₂'_sup z hz₂
    exact disjoint_biUnion_parts P hW_disj hU₁ hU₂ hzU₁ hzU₂
  have hm_4s14 : 4 * #P.parts + 14 ≤ m_forb := by omega
  have hno_two_disj : ¬∃ u₁ ∈ V₁', ∃ u₂ ∈ V₁', ∃ v₁ ∈ V₂', ∃ v₂ ∈ V₂',
      u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧ (C.labelGraph c_dense).Adj u₁ v₁ ∧ (C.labelGraph c_dense).Adj u₂ v₂ :=
    fun ⟨u₁, hu₁, u₂, hu₂, v₁, hv₁, v₂, hv₂, hu_ne, hv_ne, h1, h2⟩ ↦
      not_two_disjoint_cross_edges_of_cycleFree C P c_dense hW_disj hm_4s14
        hV₁'_path hV₂'_path hm_free u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂ hu_ne hv_ne h1 h2
  have htrim : ∃ V₁ V₂ : Finset V, V₁ ⊆ V₁' ∧ V₂ ⊆ V₂' ∧
      (#V₁' - 1 ≤ #V₁) ∧ (#V₂' - 1 ≤ #V₂) ∧
      ∀ ⦃u v : V⦄, u ∈ V₁ → v ∈ V₂ → ¬(C.labelGraph c_dense).Adj u v := by
    by_cases hex : ∃ u₀ ∈ V₁', ∃ v₀ ∈ V₂', (C.labelGraph c_dense).Adj u₀ v₀
    · obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := hex
      refine ⟨V₁'.erase u₀, V₂'.erase v₀, erase_subset _ _, erase_subset _ _,
        by rw [card_erase_of_mem hu₀], by rw [card_erase_of_mem hv₀], fun u v hu hv huv ↦ ?_⟩
      rw [mem_erase] at hu hv
      exact hno_two_disj ⟨u₀, hu₀, u, hu.2, v₀, hv₀, v, hv.2, hu.1.symm, hv.1.symm, huv₀, huv⟩
    · push Not at hex
      exact ⟨V₁', V₂', Subset.rfl, Subset.rfl, by omega, by omega, fun _ _ hu hv ↦ hex _ hu _ hv⟩
  obtain ⟨V₁, V₂, hV₁_sub, hV₂_sub, hV₁_lb, hV₂_lb, hno_dense⟩ := htrim
  have hV₁_099 : (0.99 : ℝ) * n ≤ #V₁ := by
    have h1 : (#V₁' : ℝ) ≤ #V₁ + 1 := by exact_mod_cast (by omega : #V₁' ≤ #V₁ + 1)
    have hn_r : (1000 : ℝ) ≤ n := by exact_mod_cast hn_1000
    linarith
  have hV₂_099 : (0.99 : ℝ) * n ≤ #V₂ := by
    have h1 : (#V₂' : ℝ) ≤ #V₂ + 1 := by exact_mod_cast (by omega : #V₂' ≤ #V₂ + 1)
    have hn_r : (1000 : ℝ) ≤ n := by exact_mod_cast hn_1000
    linarith
  refine ⟨V₁, V₂, hV'_disj.mono hV₁_sub hV₂_sub, hV₁_099, hV₂_099, c_bip, fun u v hu hv hadj ↦ ?_⟩
  refine (EdgeLabeling.labelGraph_adj u v).mpr ⟨hadj, ?_⟩
  have hnot_dense : C.get u v hadj ≠ c_dense := fun hcd ↦
    hno_dense hu hv ((EdgeLabeling.labelGraph_adj u v).mpr ⟨hadj, hcd⟩)
  rcases Fin.eq_zero_or_eq_succ (C.get u v hadj) with hcol | ⟨j, hcol⟩
  · fin_cases c_bip <;> fin_cases c_dense <;> first
      | exact absurd rfl hcd_ne | exact hcol | exact absurd hcol hnot_dense
  · rw [Subsingleton.elim j 0] at hcol
    fin_cases c_bip <;> fin_cases c_dense <;> first
      | exact absurd rfl hcd_ne | exact hcol | exact absurd hcol hnot_dense

end MainRL

end Papers.arxiv_2208_08350
