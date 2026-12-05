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

public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import PaperLib.Combinatorics.Ramsey.SizeRamsey
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2208_08350.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Papers.arxiv_2208_08350.FitGraph
import Papers.arxiv_2208_08350.RegularityLemmaRL
import Papers.arxiv_2208_08350.StructuredLongCycles
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Restricted Size Ramsey Number for a Pair of Cycles

This module completes the formalization of Section 2 and **Theorem 1.1** (,
`main.tex` lines 223–227 & Section 2 lines 241–274) of Tomasz Łuczak, Joanna Polcyn, and
Zahra Rahimi, *On the restricted size Ramsey number for a pair of cycles* (`arXiv:2208.08350v1`):

1. **Ramsey property of `n`-fit graphs (`isNFit_isEdgeRamsey₂_cycleGraph_odd`)**: combining
   `lemma_regularity_bipartite_pairs` and `lemma_structured_bipartite_cycles`, every `n`-fit
   graph (`n ≥ max n₁ n₂`) satisfies
   `G.IsEdgeRamsey₂ (cycleGraph n) (cycleGraph k)` for every odd `3 ≤ k ≤ n`.
2. **Ramsey number (`edgeRamseyNumber₂_cycleGraph_odd`,
   `not_isEdgeRamsey₂_fin_two_mul_sub_two_cycleGraph`)**: for `n ≥ n₀` and odd `3 ≤ k ≤ n`,
   `edgeRamseyNumber₂ (cycleGraph n) (cycleGraph k) = 2 * n - 1`, using the balanced bipartite
   coloring on `K_{2n - 2}` for the lower bound and `exists_isNFit` for the
   upper bound.
3. **Edge-count lower bound (`card_edgeFinset_ge_of_isEdgeRamsey₂_cycleGraph_odd`)**: every
   `(2n - 1)`-vertex graph `F` with `F.IsEdgeRamsey₂ (cycleGraph n) (cycleGraph k)` (`3 ≤ n`,
   odd `3 ≤ k`) has at least `⌈((n + 1) * (2n - 1)) / 2⌉₊` edges.
4. **Main theorem (`restrictedSizeRamseyNumber₂_cycleGraph_odd`,
   `restrictedSizeRamseyNumber₂_cycleGraph_odd_nat`)**: for all `n ≥ n₀` and odd `3 ≤ k ≤ n`,
   `restrictedSizeRamseyNumber₂ (cycleGraph n) (cycleGraph k) = ⌈((n + 1) * (2n - 1)) / 2⌉₊`,
   together with a joint non-vacuity witness (`exists_main_joint_witness`).

## Main declarations

- `Papers.arxiv_2208_08350.isNFit_isEdgeRamsey₂_cycleGraph_odd`
- `Papers.arxiv_2208_08350.not_isEdgeRamsey₂_fin_two_mul_sub_two_cycleGraph`
- `Papers.arxiv_2208_08350.edgeRamseyNumber₂_cycleGraph_odd`
- `Papers.arxiv_2208_08350.card_edgeFinset_ge_of_isEdgeRamsey₂_cycleGraph_odd`
- `Papers.arxiv_2208_08350.restrictedSizeRamseyNumber₂_cycleGraph_odd`
- `Papers.arxiv_2208_08350.restrictedSizeRamseyNumber₂_cycleGraph_odd_nat`
- `Papers.arxiv_2208_08350.exists_main_joint_witness`

## Source correspondence

- `main.tex` (`arXiv:2208.08350v1`):
  - Section 1, lines 220–221 & Theorem  (lines 223–227):
    `edgeRamseyNumber₂_cycleGraph_odd`, `restrictedSizeRamseyNumber₂_cycleGraph_odd`,
    `restrictedSizeRamseyNumber₂_cycleGraph_odd_nat`.
  - Section 2 (`Proof of Theorem~\ref{thm:main}`, lines 266–274):
    `isNFit_isEdgeRamsey₂_cycleGraph_odd`,
    `not_isEdgeRamsey₂_fin_two_mul_sub_two_cycleGraph`,
    `card_edgeFinset_ge_of_isEdgeRamsey₂_cycleGraph_odd`.

## Formalization Notes

None in this module (Theorem  and Section 2 match their formalized statements).
-/

public section

namespace Papers.arxiv_2208_08350

open Finset SimpleGraph

/-! ### 1. Connected-Component and Bipartite Cycle-Exclusion Helpers -/

section Helpers

private lemma mem_part_of_reachable {V : Type*} {H : SimpleGraph V} (P : V → Prop)
    (hP : ∀ ⦃u v : V⦄, H.Adj u v → (P u ↔ P v)) {x y : V} (hr : H.Reachable x y) :
    P x ↔ P y := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (hP hadj).trans ih

private lemma cycleGraph_image_subset_of_disconnected {V : Type*}
    {H : SimpleGraph V} {n : ℕ} (hn3 : 3 ≤ n) (P : V → Prop)
    (hP : ∀ ⦃u v : V⦄, H.Adj u v → (P u ↔ P v)) (f : Copy (cycleGraph n) H) :
    ∀ i : Fin n, P (f i) ↔ P (f ⟨0, by omega⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hconn : (cycleGraph (m + 3)).Connected := connected_cycleGraph_add_one
  intro i
  exact (mem_part_of_reachable P hP
    ((hconn ⟨0, by omega⟩ i).map f.toHom)).symm

private lemma not_cycleGraph_isContained_of_split {V : Type*}
    {H : SimpleGraph V} {n : ℕ} (hn3 : 3 ≤ n) (S : Finset V) (hS : #S < n)
    (hH_split : ∀ ⦃u v : V⦄, H.Adj u v → (u ∈ S ↔ v ∈ S))
    (hH_compl : ∀ f : Copy (cycleGraph n) H, (∀ i : Fin n, f i ∉ S) → False) :
    ¬(cycleGraph n ⊑ H) := by
  classical
  rintro ⟨f⟩
  have hall := cycleGraph_image_subset_of_disconnected hn3 (· ∈ S) hH_split f
  by_cases h0 : f ⟨0, by omega⟩ ∈ S
  · have hsub : univ.image f ⊆ S := fun y hy ↦ by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      exact (hall i).mpr h0
    have hcard : n ≤ #S := by
      have himg : #(univ.image f) = n :=
        (card_image_of_injective univ (f := fun i : Fin n ↦ f i)
          (fun _ _ h ↦ f.injective h)).trans (card_fin n)
      exact himg ▸ card_le_card hsub
    omega
  · exact hH_compl f fun i ↦ fun hi ↦ h0 ((hall i).mp hi)

private lemma not_cycleGraph_isContained_of_odd_bipartite {V : Type*} {H : SimpleGraph V}
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k) (p : V → Bool)
    (hbip : ∀ ⦃u v : V⦄, H.Adj u v → p u ≠ p v) : ¬(cycleGraph k ⊑ H) := by
  rintro ⟨g⟩
  let _ : NeZero k := ⟨by omega⟩
  let f : ℕ → Bool := fun t ↦ p (g ⟨t % k, Nat.mod_lt t (by omega)⟩)
  have hstep : ∀ t : ℕ, f (t + 1) = !(f t) := fun t ↦ by
    have hmod_succ : (⟨t % k, Nat.mod_lt t (by omega)⟩ : Fin k) + 1 =
        ⟨(t + 1) % k, Nat.mod_lt (t + 1) (by omega)⟩ := by
      ext
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k), Nat.mod_add_mod]
    have hadj : (cycleGraph k).Adj ⟨t % k, Nat.mod_lt t (by omega)⟩
        ⟨(t + 1) % k, Nat.mod_lt (t + 1) (by omega)⟩ := by
      rw [← hmod_succ]
      exact TauCeti.cycleGraph_adj_add_one hk3 ⟨t % k, Nat.mod_lt t (by omega)⟩
    have hne : f t ≠ f (t + 1) := hbip (g.toHom.map_adj hadj)
    cases h1 : f t <;> cases h2 : f (t + 1) <;> simp_all
  have hpar : ∀ t : ℕ, f t = if Even t then f 0 else !(f 0) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [hstep t, ih]
      by_cases ht : Even t
      · have hnt : ¬Even (t + 1) := Nat.not_even_iff_odd.mpr ht.add_one
        simp [ht, hnt]
      · have ht1 : Even (t + 1) := (Nat.not_even_iff_odd.mp ht).add_one
        simp [ht, ht1]
  have hfk : f k = f 0 := by simp [f, Nat.mod_self]
  have hk_not_even : ¬Even k := Nat.not_even_iff_odd.mpr hk_odd
  rw [hpar k] at hfk
  simp only [hk_not_even, ↓reduceIte] at hfk
  cases h0 : f 0 <;> simp [h0] at hfk

end Helpers

/-! ### 2. Ramsey Arrow Property of `n`-Fit Graphs & `K_{2n - 2}` Lower Bound -/

section RamseyNumber

universe uM

/-- Any `n`-fit graph (`n ≥ max n₁ n₂`) is two-color edge-Ramsey for `(cycleGraph n, cycleGraph k)`
for every odd `k` with `3 ≤ k ≤ n` (`main.tex`, Section 2, lines 266–268). -/
theorem isNFit_isEdgeRamsey₂_cycleGraph_odd :
    ∃ n₀ : ℕ, ∀ ⦃n k : ℕ⦄ {V : Type uM} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj],
      n₀ ≤ n → IsNFit n G → Odd k → 3 ≤ k → k ≤ n →
      G.IsEdgeRamsey₂ (cycleGraph n) (cycleGraph k) := by
  obtain ⟨n₁, hn₁⟩ := lemma_regularity_bipartite_pairs.{uM}
  obtain ⟨n₂, hn₂⟩ := lemma_structured_bipartite_cycles
  refine ⟨max n₁ n₂, fun {n k V} _ _ {G} _ hn hG hk_odd hk3 hk_le ↦ ?_⟩
  rw [isEdgeRamsey₂_iff]
  intro C
  by_contra hno
  have hno₀ : ¬(cycleGraph n ⊑ C.labelGraph 0) := fun h ↦ hno (.inl h)
  have hno₁ : ¬(cycleGraph k ⊑ C.labelGraph 1) := fun h ↦ hno (.inr h)
  obtain ⟨V₁, V₂, hdisj, hV₁, hV₂, c, hcross⟩ :=
    hn₁ G C ((le_max_left _ _).trans hn) hG hk_odd hk_le hno₀ hno₁
  obtain ⟨c', hc'⟩ :=
    hn₂ G C ((le_max_right _ _).trans hn) hG hdisj hV₁ hV₂ hcross
  fin_cases c'
  · exact hno₀ (hc' hG.three_le le_rfl)
  · exact hno₁ (hc' hk3 hk_le)

/-- Coloring the cross edges between two equal halves of `K_{2n - 2}` with color `1` and all
internal edges with color `0` shows `¬ (⊤ : SimpleGraph (Fin (2 * n - 2))).IsEdgeRamsey₂
(cycleGraph n) (cycleGraph k)` for every `3 ≤ n` and odd `3 ≤ k` (`main.tex`, line 221). -/
theorem not_isEdgeRamsey₂_fin_two_mul_sub_two_cycleGraph {n k : ℕ} (hn3 : 3 ≤ n)
    (hk_odd : Odd k) (hk3 : 3 ≤ k) :
    ¬ (⊤ : SimpleGraph (Fin (2 * n - 2))).IsEdgeRamsey₂ (cycleGraph n) (cycleGraph k) := by
  classical
  rw [isEdgeRamsey₂_iff]
  intro hall
  let V := Fin (2 * n - 2)
  let C : (⊤ : SimpleGraph V).EdgeLabeling (Fin 2) :=
    EdgeLabeling.mk
      (fun u v _ ↦ if (u.val < n - 1 ↔ v.val < n - 1) then 0 else 1)
      (fun u v _ ↦ by simp only [iff_comm])
  rcases hall C with h0 | h1
  · let A : Finset V := univ.filter fun x ↦ x.val < n - 1
    let B : Finset V := univ.filter fun x ↦ ¬(x.val < n - 1)
    have hA_card : #A = n - 1 := by
      let f : Fin (n - 1) ↪ V := ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
      have heq : A = univ.map f := by
        ext x
        simp only [A, mem_filter, mem_univ, true_and, mem_map]
        exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ by rw [← hi]; exact i.isLt⟩
      rw [heq, card_map, card_univ, Fintype.card_fin]
    have hB_card : #B = n - 1 := by
      have hsp : A ∪ B = univ := by
        ext x; by_cases hx : x.val < n - 1 <;> simp [A, B, hx]; omega
      have hdj : Disjoint A B := Finset.disjoint_left.mpr fun x h1 h2 ↦
        (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hun := card_union_of_disjoint hdj
      rw [hsp, card_univ, Fintype.card_fin, hA_card] at hun
      omega
    have hsplit : ∀ ⦃u v : V⦄, (C.labelGraph 0).Adj u v → (u ∈ A ↔ v ∈ A) := by
      intro u v huv
      obtain ⟨_, hC⟩ := (EdgeLabeling.labelGraph_adj u v).mp huv
      change C.get u v _ = 0 at hC
      rw [EdgeLabeling.get_mk] at hC
      simp only [A, mem_filter, mem_univ, true_and]
      split_ifs at hC with hiff
      · exact hiff
      · exact absurd hC one_ne_zero
    refine not_cycleGraph_isContained_of_split hn3 A (by omega) hsplit (fun f hnotA ↦ ?_) h0
    have hsub : univ.image f ⊆ B := fun y hy ↦ by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨mem_univ _, fun hlt ↦ hnotA i (mem_filter.mpr ⟨mem_univ _, hlt⟩)⟩
    have hcard : n ≤ #B := by
      have himg : #(univ.image f) = n :=
        (card_image_of_injective univ (f := fun i : Fin n ↦ f i)
          (fun _ _ h ↦ f.injective h)).trans (card_fin n)
      exact himg ▸ card_le_card hsub
    omega
  · refine not_cycleGraph_isContained_of_odd_bipartite hk_odd hk3
      (fun x : V ↦ decide (x.val < n - 1)) (fun u v huv ↦ ?_) h1
    obtain ⟨_, hC⟩ := (EdgeLabeling.labelGraph_adj u v).mp huv
    change C.get u v _ = 1 at hC
    rw [EdgeLabeling.get_mk] at hC
    split_ifs at hC with hiff
    · exact absurd hC zero_ne_one
    · intro hdec
      exact hiff (by simpa using congrArg (· = true) hdec)

private lemma main_ramsey_threshold_aux :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧
      (∀ ⦃n : ℕ⦄, n₀ ≤ n →
        ∃ (G : SimpleGraph (Fin (2 * n - 1))) (_ : DecidableRel G.Adj), IsNFit n G) ∧
      (∀ ⦃n k : ℕ⦄, n₀ ≤ n → Odd k → 3 ≤ k → k ≤ n →
        edgeRamseyNumber₂ (cycleGraph n) (cycleGraph k) = 2 * n - 1) := by
  obtain ⟨n_fit, hn_fit⟩ := exists_isNFit
  obtain ⟨n_ram, hn_ram⟩ := isNFit_isEdgeRamsey₂_cycleGraph_odd
  let n₀ : ℕ := max 3 (max n_fit n_ram)
  have hn₀_3 : 3 ≤ n₀ := le_max_left _ _
  have hn₀_fit : n_fit ≤ n₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hn₀_ram : n_ram ≤ n₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨n₀, hn₀_3, fun {n} hn ↦ hn_fit (hn₀_fit.trans hn),
    fun {n k} hn hk_odd hk3 hk_le ↦ ?_⟩
  obtain ⟨G, _, hG⟩ := hn_fit (hn₀_fit.trans hn)
  have hG_ram := hn_ram (hn₀_ram.trans hn) hG hk_odd hk3 hk_le
  have htop_ram :
      (⊤ : SimpleGraph (Fin (2 * n - 1))).IsEdgeRamsey₂ (cycleGraph n) (cycleGraph k) :=
    (Copy.ofLE G ⊤ le_top).isContained.isEdgeRamsey₂ hG_ram
  have hle : edgeRamseyNumber₂ (cycleGraph n) (cycleGraph k) ≤ 2 * n - 1 :=
    edgeRamseyNumber₂_le_iff.mpr htop_ram
  by_contra hne
  have hlt : edgeRamseyNumber₂ (cycleGraph n) (cycleGraph k) ≤ 2 * n - 2 := by omega
  have hcopy : (⊤ : SimpleGraph (Fin (edgeRamseyNumber₂ (cycleGraph n) (cycleGraph k)))) ⊑
      (⊤ : SimpleGraph (Fin (2 * n - 2))) :=
    isContained_top_iff.mpr (Function.Embedding.nonempty_of_card_le (by simpa using hlt))
  have htop2 := hcopy.isEdgeRamsey₂
    (isEdgeRamsey₂_top_edgeRamseyNumber₂ (cycleGraph n) (cycleGraph k))
  exact not_isEdgeRamsey₂_fin_two_mul_sub_two_cycleGraph (by omega) hk_odd hk3 htop2

/-- Exact two-color graph Ramsey number of `(cycleGraph n, cycleGraph k)` (`main.tex`, line 221):
there exists `n₀ : ℕ` such that `edgeRamseyNumber₂ (cycleGraph n) (cycleGraph k) = 2 * n - 1`
for all `n ≥ n₀` and odd `3 ≤ k ≤ n`. -/
theorem edgeRamseyNumber₂_cycleGraph_odd :
    ∃ n₀ : ℕ, ∀ ⦃n k : ℕ⦄, n₀ ≤ n → Odd k → 3 ≤ k → k ≤ n →
      edgeRamseyNumber₂ (cycleGraph n) (cycleGraph k) = 2 * n - 1 :=
  let ⟨n₀, _, _, hram⟩ := main_ramsey_threshold_aux
  ⟨n₀, hram⟩

end RamseyNumber

/-! ### 3. Edge Lower Bound and Main Restricted Size Ramsey Theorem -/

section RestrictedSizeRamsey

/-- Edge-count lower bound (`main.tex`, Section 2, lines 270–274): every finite graph `F` on
`2 * n - 1` vertices (`3 ≤ n`) satisfying `F.IsEdgeRamsey₂ (cycleGraph n) (cycleGraph k)` for an
odd `k ≥ 3` has at least `⌈((n + 1) * (2n - 1)) / 2⌉₊` edges. -/
theorem card_edgeFinset_ge_of_isEdgeRamsey₂_cycleGraph_odd {n k : ℕ} {V : Type*} [Fintype V]
    (hn3 : 3 ≤ n) (hk_odd : Odd k) (hk3 : 3 ≤ k) (hV : Fintype.card V = 2 * n - 1)
    (F : SimpleGraph V) [DecidableRel F.Adj]
    (hF : F.IsEdgeRamsey₂ (cycleGraph n) (cycleGraph k)) :
    ⌈((n + 1 : ℝ) * (2 * (n : ℝ) - 1)) / 2⌉₊ ≤ #F.edgeFinset := by
  classical
  let _ : NeZero n := ⟨by omega⟩
  rw [ceil_fitEdgeCount_eq (by omega)]
  by_contra! hlt
  have htwo : 2 * #F.edgeFinset < (2 * n - 1) * (n + 1) := by
    have hmul : (n + 1) * (2 * n - 1) = (2 * n - 1) * (n + 1) := mul_comm _ _
    omega
  have hex_v : ∃ v : V, F.degree v ≤ n := by
    by_contra! hall
    have hsum : ∑ _u : V, (n + 1) ≤ ∑ u : V, F.degree u := sum_le_sum fun u _ ↦ hall u
    rw [sum_const, card_univ, hV, smul_eq_mul, F.sum_degrees_eq_twice_card_edges] at hsum
    omega
  obtain ⟨v, hv⟩ := hex_v
  have hv_erase : #(univ.erase v) = 2 * n - 2 := by
    rw [card_erase_of_mem (mem_univ v), card_univ, hV]; omega
  have hV'_ex : ∃ V' : Finset V, #V' = n - 1 ∧ v ∉ V' ∧
      #(F.neighborFinset v \ V') ≤ 1 := by
    by_cases hdeg : F.degree v ≤ n - 1
    · have hsub : F.neighborFinset v ⊆ univ.erase v := fun u hu ↦
        mem_erase.mpr ⟨((mem_neighborFinset F v u).mp hu).ne.symm, mem_univ u⟩
      have hle : #(F.neighborFinset v) ≤ n - 1 := by rwa [card_neighborFinset_eq_degree]
      obtain ⟨V', hV'_sup, hV'_sub, hV'_card⟩ :=
        exists_subsuperset_card_eq hsub hle (by omega : n - 1 ≤ #(univ.erase v))
      refine ⟨V', hV'_card, fun hv_in ↦ (mem_erase.mp (hV'_sub hv_in)).1 rfl, ?_⟩
      rw [sdiff_eq_empty_iff_subset.mpr hV'_sup, card_empty]
      omega
    · have hdeg_eq : F.degree v = n := by omega
      have hpos : 0 < #(F.neighborFinset v) := by
        rw [card_neighborFinset_eq_degree]; omega
      obtain ⟨w₀, hw₀⟩ := card_pos.mp hpos
      refine ⟨(F.neighborFinset v).erase w₀, by
        rw [card_erase_of_mem hw₀, card_neighborFinset_eq_degree]; omega,
        fun hv_in ↦ (F.ne_of_adj ((mem_neighborFinset F v v).mp (erase_subset _ _ hv_in))) rfl, ?_⟩
      have hsub : F.neighborFinset v \ (F.neighborFinset v).erase w₀ ⊆ {w₀} := by
        intro u hu
        rw [mem_sdiff, mem_erase] at hu
        exact mem_singleton.mpr (by by_contra hne; exact hu.2 ⟨hne, hu.1⟩)
      exact (card_le_card hsub).trans (by rw [card_singleton])
  obtain ⟨V', hV'_card, hv_not_V', hv_miss⟩ := hV'_ex
  let V'' : Finset V := univ \ V'
  have hV''_card : #V'' = n := by
    have hsp := card_sdiff_add_card_eq_card (subset_univ V')
    rw [card_univ, hV, hV'_card] at hsp
    change #V'' + (n - 1) = 2 * n - 1 at hsp
    omega
  have hv_V'' : v ∈ V'' := mem_sdiff.mpr ⟨mem_univ v, hv_not_V'⟩
  let C : F.EdgeLabeling (Fin 2) :=
    EdgeLabeling.mk
      (fun u w _ ↦ if (u ∈ V' ↔ w ∈ V') then 0 else 1)
      (fun u w _ ↦ by simp only [iff_comm])
  rcases isEdgeRamsey₂_iff.mp hF C with h0 | h1
  · refine not_cycleGraph_isContained_of_split hn3 V' (by omega) (fun u w huw ↦ ?_)
      (fun f hf ↦ ?_) h0
    · obtain ⟨_, hC⟩ := (EdgeLabeling.labelGraph_adj u w).mp huw
      change C.get u w _ = 0 at hC
      rw [EdgeLabeling.get_mk] at hC
      split_ifs at hC with hiff
      · exact hiff
      · exact absurd hC one_ne_zero
    · have hsub : univ.image f ⊆ V'' := fun y hy ↦ by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hy
        exact mem_sdiff.mpr ⟨mem_univ _, hf i⟩
      have heq : univ.image f = V'' := by
        have himg : #(univ.image f) = n :=
          (card_image_of_injective univ (f := fun j : Fin n ↦ f j)
            (fun _ _ h ↦ f.injective h)).trans (card_fin n)
        exact eq_of_subset_of_card_le hsub (by omega)
      obtain ⟨i, _, hfi⟩ := mem_image.mp (heq.symm ▸ hv_V'')
      have hadj₁ : (cycleGraph n).Adj i (i + 1) := TauCeti.cycleGraph_adj_add_one hn3 i
      have hadj₂ : (cycleGraph n).Adj i (i - 1) := by
        simpa using (TauCeti.cycleGraph_adj_add_one hn3 (i - 1)).symm
      have hne_i : i + 1 ≠ i - 1 := by
        intro h
        have h2 : (1 + 1 : Fin n) = 0 := by
          calc (1 + 1 : Fin n) = (i + 1) - (i - 1) := by abel
            _ = 0 := by rw [h, sub_self]
        have hval := congrArg Fin.val h2
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt (by omega : 2 < n)] at hval
        change 2 = (0 : Fin n).val at hval
        simp only [Fin.val_zero] at hval
        omega
      have hp1 : f (i + 1) ∈ F.neighborFinset v \ V' := mem_sdiff.mpr
        ⟨(mem_neighborFinset F v _).mpr
          (hfi ▸ C.labelGraph_le (f.toHom.map_adj hadj₁)), hf (i + 1)⟩
      have hp2 : f (i - 1) ∈ F.neighborFinset v \ V' := mem_sdiff.mpr
        ⟨(mem_neighborFinset F v _).mpr
          (hfi ▸ C.labelGraph_le (f.toHom.map_adj hadj₂)), hf (i - 1)⟩
      have hpair_sub : {f (i + 1), f (i - 1)} ⊆ F.neighborFinset v \ V' := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz'
        · exact hp1
        · rw [mem_singleton.mp hz']; exact hp2
      have hpair_card : #{f (i + 1), f (i - 1)} = 2 :=
        card_pair (fun h ↦ hne_i (f.injective h))
      have hle2 := card_le_card hpair_sub
      rw [hpair_card] at hle2
      omega
  · refine not_cycleGraph_isContained_of_odd_bipartite hk_odd hk3 (fun x : V ↦ decide (x ∈ V'))
      (fun u w huw ↦ ?_) h1
    obtain ⟨_, hC⟩ := (EdgeLabeling.labelGraph_adj u w).mp huw
    change C.get u w _ = 1 at hC
    rw [EdgeLabeling.get_mk] at hC
    split_ifs at hC with hiff
    · exact absurd hC zero_ne_one
    · intro hdec
      exact hiff (by simpa using congrArg (· = true) hdec)

/-- **Theorem 1.1** (, `main.tex` lines 223–227): there exists `n₀ : ℕ` such that
for every `n ≥ n₀` and every odd `k` with `3 ≤ k ≤ n`,
`restrictedSizeRamseyNumber₂ (cycleGraph n) (cycleGraph k) = ⌈((n + 1) * (2n - 1)) / 2⌉₊`. -/
theorem restrictedSizeRamseyNumber₂_cycleGraph_odd :
    ∃ n₀ : ℕ, ∀ ⦃n k : ℕ⦄, n₀ ≤ n → Odd k → 3 ≤ k → k ≤ n →
      restrictedSizeRamseyNumber₂ (cycleGraph n) (cycleGraph k) =
        ⌈((n + 1 : ℝ) * (2 * (n : ℝ) - 1)) / 2⌉₊ := by
  obtain ⟨n₀, hn₀_3, hfit, hram⟩ := main_ramsey_threshold_aux
  obtain ⟨n₁, hn₁⟩ := isNFit_isEdgeRamsey₂_cycleGraph_odd
  refine ⟨max n₀ n₁, fun {n k} hn hk_odd hk3 hk_le ↦ ?_⟩
  have hn_0 : n₀ ≤ n := (le_max_left _ _).trans hn
  have hn_1 : n₁ ≤ n := (le_max_right _ _).trans hn
  obtain ⟨G, _, hG⟩ := hfit hn_0
  have hG_ram := hn₁ hn_1 hG hk_odd hk3 hk_le
  have hR_eq := hram hn_0 hk_odd hk3 hk_le
  apply le_antisymm
  · have hle := restrictedSizeRamseyNumber₂_le_card_edgeFinset
      (V := Fin (2 * n - 1)) (Fintype.card_fin (2 * n - 1) |>.trans hR_eq.symm) hG_ram
    rwa [hG.card_edges] at hle
  · classical
    obtain ⟨F, hF, hF_card⟩ :=
      exists_isEdgeRamsey₂_card_edgeFinset_eq_restrictedSizeRamseyNumber₂
        (cycleGraph n) (cycleGraph k)
    have hV_eq : Fintype.card (Fin (edgeRamseyNumber₂ (cycleGraph n) (cycleGraph k))) =
        2 * n - 1 := (Fintype.card_fin _).trans hR_eq
    have hge := card_edgeFinset_ge_of_isEdgeRamsey₂_cycleGraph_odd (by omega) hk_odd hk3 hV_eq F hF
    rwa [hF_card] at hge

/-- Natural-number division form of `restrictedSizeRamseyNumber₂_cycleGraph_odd`:
`restrictedSizeRamseyNumber₂ (cycleGraph n) (cycleGraph k) = ((n + 1) * (2 * n - 1) + 1) / 2`. -/
theorem restrictedSizeRamseyNumber₂_cycleGraph_odd_nat :
    ∃ n₀ : ℕ, ∀ ⦃n k : ℕ⦄, n₀ ≤ n → Odd k → 3 ≤ k → k ≤ n →
      restrictedSizeRamseyNumber₂ (cycleGraph n) (cycleGraph k) =
        ((n + 1) * (2 * n - 1) + 1) / 2 := by
  obtain ⟨n₀, hn₀⟩ := restrictedSizeRamseyNumber₂_cycleGraph_odd
  refine ⟨max n₀ 3, fun {n k} hn hk_odd hk3 hk_le ↦ ?_⟩
  have hn_0 : n₀ ≤ n := (le_max_left _ _).trans hn
  have hn_3 : 3 ≤ n := (le_max_right _ _).trans hn
  rw [hn₀ hn_0 hk_odd hk3 hk_le, ceil_fitEdgeCount_eq (by omega)]

/-- Joint intended-domain non-vacuity check: there exists `n ≥ 3` (with `k = 3`, `Odd 3`, `3 ≤ n`)
jointly witnessing an `n`-fit graph `G` on `Fin (2 * n - 1)`, `G.IsEdgeRamsey₂ (cycleGraph n)
(cycleGraph 3)`, `edgeRamseyNumber₂ (cycleGraph n) (cycleGraph 3) = 2 * n - 1`, and
`restrictedSizeRamseyNumber₂ (cycleGraph n) (cycleGraph 3) = ⌈((n + 1) * (2n - 1)) / 2⌉₊`. -/
theorem exists_main_joint_witness :
    ∃ n : ℕ, 3 ≤ n ∧ Odd 3 ∧ 3 ≤ 3 ∧ 3 ≤ n ∧
      (∃ (G : SimpleGraph (Fin (2 * n - 1))) (_ : DecidableRel G.Adj),
        IsNFit n G ∧ G.IsEdgeRamsey₂ (cycleGraph n) (cycleGraph 3)) ∧
      edgeRamseyNumber₂ (cycleGraph n) (cycleGraph 3) = 2 * n - 1 ∧
      restrictedSizeRamseyNumber₂ (cycleGraph n) (cycleGraph 3) =
        ⌈((n + 1 : ℝ) * (2 * (n : ℝ) - 1)) / 2⌉₊ := by
  obtain ⟨n₀, hn₀_3, hfit, hram⟩ := main_ramsey_threshold_aux
  obtain ⟨n₁, hn₁⟩ := isNFit_isEdgeRamsey₂_cycleGraph_odd
  obtain ⟨n₂, hn₂⟩ := restrictedSizeRamseyNumber₂_cycleGraph_odd
  let n : ℕ := max n₀ (max n₁ n₂)
  have hn_0 : n₀ ≤ n := le_max_left _ _
  have hn_1 : n₁ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn_2 : n₂ ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  have hn3 : 3 ≤ n := hn₀_3.trans hn_0
  obtain ⟨G, instG, hG⟩ := hfit hn_0
  have hk_odd : Odd 3 := ⟨1, rfl⟩
  exact ⟨n, hn3, hk_odd, le_rfl, hn3, ⟨G, instG, hG, hn₁ hn_1 hG hk_odd le_rfl hn3⟩,
    hram hn_0 hk_odd le_rfl hn3, hn₂ hn_2 hk_odd le_rfl hn3⟩

end RestrictedSizeRamsey

end Papers.arxiv_2208_08350
