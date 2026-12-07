module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dębski, Jarosław Grytczuk,
   Bartłomiej Pawlik, "Extensions and reductions of squarefree words", arXiv:2209.08507v1,
   https://arxiv.org/abs/2209.08507v1, DOI: https://doi.org/10.1016/j.disc.2023.113825. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Papers.arxiv_2209_08507.DyadicGraphs

import Papers.arxiv_2209_08507.Defs
import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
import PaperLib.Combinatorics.GraphMinor.GridForcing.MinorPacking
import PaperLib.Combinatorics.StructuralDecomposition.FourColor
import Mathlib.Data.Finset.Sort

/-!
# Oriented Dyadic Coloring Bounds and the Four-Color Dyadic Subword Theorem

This module formalizes Section 3 ("Final remarks") of Michał Dębski, Jarosław Grytczuk, and
Bartłomiej Pawlik, *"Extensions and reductions of square-free words"* (`arXiv:2209.08507v1`):

1. **Directed square-free colorings of $D^*$**: `IsDirectedDyadicSquareFreeColoring`,
   `HasDirectedDyadicSquareFreeColoring`, the upper bound $k \le 12$
   (`hasDirectedDyadicSquareFreeColoring_twelve`), and the lower bound $5 \le k$
   (`not_hasDirectedDyadicSquareFreeColoring_of_le_four`), proved under standard Lean axioms.
2. **Quaternary dyadic word family $\mathbb{D}_n$ and subwords $W_A$**: `dyadicFourColorWords`,
   `coloringEquivDyadicFourColorWords`, `subwordAlong`, and `subwordAlongFin`.
3. **Two-page parabolic planar drawing**: `isTopologicallyPlanar_sup_of_hasNoncrossingEdges`
   and `isWagnerPlanar_sup_of_hasNoncrossingEdges` for `G₁ ⊔ G₂`, under standard Lean axioms.
4. **Section 3 Theorem (Theorem 8)**: `exists_dyadicFourColorWord_subword` (holding for all
   `n, N` with `A ⊆ {1, ..., 2 ^ N + 1}` and `|A| = 2 ^ n + 1`, hence `0 ≤ n ≤ N`), deduced from
   two-page planarity and `PaperLib.FourColor.IsWagnerPlanar.colorable_four`.

## Main declarations

* `Papers.arxiv_2209_08507.IsDirectedDyadicSquareFreeColoring`,
  `Papers.arxiv_2209_08507.HasDirectedDyadicSquareFreeColoring`,
  `Papers.arxiv_2209_08507.hasDirectedDyadicSquareFreeColoring_twelve`,
  `Papers.arxiv_2209_08507.not_hasDirectedDyadicSquareFreeColoring_of_le_four`,
  `Papers.arxiv_2209_08507.five_le_of_hasDirectedDyadicSquareFreeColoring`.
* `Papers.arxiv_2209_08507.dyadicFourColorWords`,
  `Papers.arxiv_2209_08507.coloringEquivDyadicFourColorWords`,
  `Papers.arxiv_2209_08507.subwordAlong`, `Papers.arxiv_2209_08507.subwordAlongFin`.
* `Papers.arxiv_2209_08507.isTopologicallyPlanar_sup_of_hasNoncrossingEdges`,
  `Papers.arxiv_2209_08507.isWagnerPlanar_sup_of_hasNoncrossingEdges`.
* `Papers.arxiv_2209_08507.exists_dyadicFourColorWord_subword`.

## Source correspondence

Corresponds to `Jumping_Thue_18.09_arxiv.tex` (`arXiv:2209.08507v1`):
* Section 3, lines 335–339: $D^*$, `k ≤ 12` upper bound, and `5 ≤ k` lower bound.
* Section 3, lines 347–350: $\mathbb{D}_n$ (`dyadicFourColorWords`) and $W_A$ (`subwordAlong`).
* Section 3, lines 351–353 (Theorem): `exists_dyadicFourColorWord_subword`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_08507

section DirectedDyadic

private def walkOfAdjChain {V : Type*} {G : SimpleGraph V} :
    ∀ (u : V) (us : List V), List.IsChain G.Adj (u :: us) →
      Σ v : V, { p : G.Walk u v // p.support = u :: us }
  | u, [], _ => ⟨u, .nil, rfl⟩
  | u, w :: us, h =>
    have hadj : G.Adj u w := (List.isChain_cons_cons.mp h).1
    let ⟨v, p, hp⟩ := walkOfAdjChain w us (List.isChain_cons_cons.mp h).2
    ⟨v, .cons hadj p, by simp [hp]⟩

private lemma nodup_of_isChain_lt_val {vs : List DyadicUnit}
    (h : List.IsChain (fun u v : DyadicUnit ↦ u.1 < v.1) vs) : vs.Nodup :=
  List.nodup_iff_pairwise_ne.mpr
    (h.pairwise.imp fun {x y} (hlt : x.1 < y.1) (heq : x = y) ↦ lt_irrefl x.1 (heq ▸ hlt))

private lemma isChain_dyadicAdj_of_directed {vs : List DyadicUnit}
    (h : List.IsChain (fun u v : DyadicUnit ↦ u.1 < v.1 ∧ dyadicGraph.Adj u v) vs) :
    List.IsChain dyadicGraph.Adj vs ∧ List.IsChain (fun u v : DyadicUnit ↦ u.1 < v.1) vs :=
  ⟨h.imp fun _ _ huv ↦ huv.2, h.imp fun _ _ huv ↦ huv.1⟩

private lemma isChain_append_singleton {α : Type*} {R : α → α → Prop} {l : List α} {a b : α}
    (hl : List.IsChain R (l ++ [a])) (hab : R a b) :
    List.IsChain R (l ++ [a] ++ [b]) := by
  rw [List.append_assoc]
  induction l with
  | nil => exact List.isChain_cons_cons.mpr ⟨hab, List.isChain_singleton _⟩
  | cons x xs ih =>
    cases xs with
    | nil =>
      exact List.isChain_cons_cons.mpr
        ⟨(List.isChain_cons_cons.mp hl).1, List.isChain_cons_cons.mpr ⟨hab, .singleton _⟩⟩
    | cons y ys =>
      exact List.isChain_cons_cons.mpr
        ⟨(List.isChain_cons_cons.mp hl).1, ih (List.isChain_cons_cons.mp hl).2⟩

/-- A coloring `c : DyadicUnit → α` of the oriented dyadic graph $D^*$ (every edge of
`dyadicGraph` oriented toward the larger rational) is *directed square-free* if every strictly
increasing directed path carries a square-free color word. -/
def IsDirectedDyadicSquareFreeColoring {α : Type*} (c : DyadicUnit → α) : Prop :=
  ∀ vs : List DyadicUnit,
    List.IsChain (fun u v ↦ u.1 < v.1 ∧ dyadicGraph.Adj u v) vs → (vs.map c).IsSquareFree

/-- Definitional equation for `IsDirectedDyadicSquareFreeColoring`. -/
theorem isDirectedDyadicSquareFreeColoring_def {α : Type*} (c : DyadicUnit → α) :
    IsDirectedDyadicSquareFreeColoring c =
      (∀ vs : List DyadicUnit,
        List.IsChain (fun u v ↦ u.1 < v.1 ∧ dyadicGraph.Adj u v) vs →
          (vs.map c).IsSquareFree) := by
  rfl

@[simp, grind =]
theorem isDirectedDyadicSquareFreeColoring_iff {α : Type*} {c : DyadicUnit → α} :
    IsDirectedDyadicSquareFreeColoring c ↔
      ∀ vs : List DyadicUnit,
        List.IsChain (fun u v ↦ u.1 < v.1 ∧ dyadicGraph.Adj u v) vs →
          (vs.map c).IsSquareFree := by
  rfl

/-- Every square-free coloring of `dyadicGraph` is a directed square-free coloring of $D^*$. -/
theorem IsDirectedDyadicSquareFreeColoring.of_isSquareFreeColoring {α : Type*}
    {c : DyadicUnit → α} (hc : dyadicGraph.IsSquareFreeColoring c) :
    IsDirectedDyadicSquareFreeColoring c := by
  intro vs hchain
  cases vs with
  | nil => simp
  | cons u us =>
    obtain ⟨hadj, hlt⟩ := isChain_dyadicAdj_of_directed hchain
    obtain ⟨v, p, hp⟩ := walkOfAdjChain u us hadj
    have hp_path : p.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, hp]; exact nodup_of_isChain_lt_val hlt
    have hsf := SimpleGraph.isSquareFreeColoring_iff.mp hc p hp_path
    rwa [hp] at hsf

/-- There exists a directed square-free `k`-coloring of $D^*$. -/
def HasDirectedDyadicSquareFreeColoring (k : ℕ) : Prop :=
  ∃ c : DyadicUnit → Fin k, IsDirectedDyadicSquareFreeColoring c

/-- Definitional equation for `HasDirectedDyadicSquareFreeColoring`. -/
theorem hasDirectedDyadicSquareFreeColoring_def (k : ℕ) :
    HasDirectedDyadicSquareFreeColoring k =
      (∃ c : DyadicUnit → Fin k, IsDirectedDyadicSquareFreeColoring c) := by
  rfl

@[simp, grind =]
theorem hasDirectedDyadicSquareFreeColoring_iff {k : ℕ} :
    HasDirectedDyadicSquareFreeColoring k ↔
      ∃ c : DyadicUnit → Fin k, IsDirectedDyadicSquareFreeColoring c := by
  rfl

/-- Monotonicity of `HasDirectedDyadicSquareFreeColoring` in the number of colors. -/
theorem HasDirectedDyadicSquareFreeColoring.mono {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : HasDirectedDyadicSquareFreeColoring k₁) :
    HasDirectedDyadicSquareFreeColoring k₂ := by
  obtain ⟨c, hc⟩ := h
  refine ⟨Fin.castLE hle ∘ c, fun vs hvs ↦ ?_⟩
  rw [← List.map_map]
  exact (hc vs hvs).map_of_injective (Fin.castLE_injective hle)

/-- Upper bound $k \le 12$: $D^*$ admits a directed square-free `12`-coloring (under standard
Lean axioms). -/
theorem hasDirectedDyadicSquareFreeColoring_twelve :
    HasDirectedDyadicSquareFreeColoring 12 := by
  obtain ⟨c, hc⟩ := SimpleGraph.hasSquareFreeColoring_iff.mp
    dyadicGraph_hasSquareFreeColoring_twelve
  exact ⟨c, IsDirectedDyadicSquareFreeColoring.of_isSquareFreeColoring hc⟩

private lemma dyadicUnitVal_twice {m k : ℕ} (hk : k ≤ 2 ^ m) :
    dyadicUnitVal (m + 1) ⟨2 * k, by rw [pow_succ]; omega⟩ =
      dyadicUnitVal m ⟨k, Nat.lt_succ_of_le hk⟩ := by
  apply Subtype.ext; simp only [dyadicUnitVal_val]
  have h2m : (2 ^ m : ℚ) ≠ 0 := by positivity
  have h2m1 : (2 ^ (m + 1) : ℚ) ≠ 0 := by positivity
  rw [div_eq_div_iff h2m1 h2m, pow_succ]; push_cast; ring

private lemma dyadicUnit_step_directed {m : ℕ} (j : Fin (2 ^ m)) :
    let u := dyadicUnitVal m ⟨j.val, lt_trans j.isLt (Nat.lt_succ_self _)⟩
    let w := dyadicUnitVal (m + 1) ⟨2 * j.val + 1, by rw [pow_succ]; omega⟩
    let v := dyadicUnitVal m ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    (u.1 < w.1 ∧ dyadicGraph.Adj u w) ∧ (w.1 < v.1 ∧ dyadicGraph.Adj w v) := by
  intro u w v
  have h2m : (2 ^ m : ℚ) ≠ 0 := by positivity
  have h2m1 : (2 ^ (m + 1) : ℚ) ≠ 0 := by positivity
  have hu : u.1 = ((2 * j.val : ℕ) : ℚ) / (2 ^ (m + 1) : ℚ) := by
    simp only [u, dyadicUnitVal_val]; rw [div_eq_div_iff h2m h2m1, pow_succ]; push_cast; ring
  have hv : v.1 = ((2 * j.val + 2 : ℕ) : ℚ) / (2 ^ (m + 1) : ℚ) := by
    simp only [v, dyadicUnitVal_val]; rw [div_eq_div_iff h2m h2m1, pow_succ]; push_cast; ring
  have hw : w.1 = ((2 * j.val + 1 : ℕ) : ℚ) / (2 ^ (m + 1) : ℚ) := by
    simp [w, dyadicUnitVal_val]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hu, hw]; exact div_lt_div_of_pos_right (by norm_cast; omega) (by positivity)
  · rw [dyadicGraph_adj_iff]; exact ⟨m + 1, 2 * j.val, by omega, Or.inl ⟨hu, hw⟩⟩
  · rw [hw, hv]; exact div_lt_div_of_pos_right (by norm_cast; omega) (by positivity)
  · rw [dyadicGraph_adj_iff]
    exact ⟨m + 1, 2 * j.val + 1, by omega, Or.inl ⟨hw, by simpa [Nat.add_assoc] using hv⟩⟩

private lemma list_isSquareFree_length_le_three_of_subset {k : ℕ} {S : Finset (Fin k)}
    (hS : S.card ≤ 2) {l : List (Fin k)} (hl : l.IsSquareFree) (hlS : ∀ x ∈ l, x ∈ S) :
    l.length ≤ 3 := by
  let lSub : List {x : Fin k // x ∈ S} := l.pmap (fun x hx ↦ ⟨x, hx⟩) hlS
  have hmap : lSub.map Subtype.val = l := by simp [lSub, List.map_pmap]
  have hsf : lSub.IsSquareFree :=
    (List.isSquareFree_map_iff_of_injective Subtype.val_injective).mp (hmap ▸ hl)
  have hcard : Nat.card {x : Fin k // x ∈ S} ≤ 2 := by simpa using hS
  simpa [lSub] using hsf.length_le_three_of_card_le_two hcard

/-- Lower bound $5 \le k$: $D^*$ admits no directed square-free `k`-coloring for `k ≤ 4` (proved
directly via the `XY`-seam midpoint argument under standard Lean axioms). -/
theorem not_hasDirectedDyadicSquareFreeColoring_of_le_four {k : ℕ} (hk : k ≤ 4) :
    ¬ HasDirectedDyadicSquareFreeColoring k := by
  classical
  rintro ⟨c, hc⟩
  let u₀ : DyadicUnit := dyadicUnitVal 0 ⟨0, by decide⟩
  let v₀ : DyadicUnit := dyadicUnitVal 0 ⟨1, by decide⟩
  have hchain01 : List.IsChain (fun u v ↦ u.1 < v.1 ∧ dyadicGraph.Adj u v) [u₀, v₀] :=
    List.isChain_cons_cons.mpr ⟨⟨by simp [u₀, v₀, dyadicUnitVal_val],
      dyadicGraph_adj_iff.mpr ⟨0, 0, by decide,
        Or.inl ⟨by simp [u₀, dyadicUnitVal_val], by simp [v₀, dyadicUnitVal_val]⟩⟩⟩,
      List.isChain_singleton _⟩
  have hne01 : c u₀ ≠ c v₀ := List.isSquareFree_pair_iff.mp (hc [u₀, v₀] hchain01)
  have hA_exists :
      ∃ A : Finset (Fin k), A.card ≤ 2 ∧ Aᶜ.card ≤ 2 ∧ c u₀ ∈ A ∧ c v₀ ∈ Aᶜ := by
    by_cases hk3 : k ≤ 3
    · refine ⟨{c u₀}, by simp, ?_, Finset.mem_singleton_self _, ?_⟩
      · rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]; omega
      · simp [Finset.mem_compl, hne01.symm]
    · have hk4 : k = 4 := by omega
      have hcard_rest : (Finset.univ \ {c u₀, c v₀} : Finset (Fin k)).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
          Finset.card_pair hne01, Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ {c u₀, c v₀}).card)
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, not_or, true_and] at hz
      refine ⟨{c u₀, z}, Finset.card_le_two, ?_, by simp, ?_⟩
      · rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair (Ne.symm hz.1)]; omega
      · simp [Finset.mem_compl, hne01.symm, Ne.symm hz.2]
  obtain ⟨A, hA_card, hB_card, hu₀A, hv₀B⟩ := hA_exists
  let B : Finset (Fin k) := Aᶜ
  have hstep : ∀ m : ℕ, ∃ (j : Fin (2 ^ m)) (X₀ Y₀ : List DyadicUnit),
      let X := X₀ ++ [dyadicUnitVal m ⟨j.val, lt_trans j.isLt (Nat.lt_succ_self _)⟩]
      let Y := dyadicUnitVal m ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ :: Y₀
      List.IsChain (fun u v ↦ u.1 < v.1 ∧ dyadicGraph.Adj u v) X ∧
        List.IsChain (fun u v ↦ u.1 < v.1 ∧ dyadicGraph.Adj u v) Y ∧
        (∀ x ∈ X, c x ∈ A) ∧ (∀ y ∈ Y, c y ∈ B) ∧ X.length + Y.length = m + 2 := by
    intro m
    induction m with
    | zero =>
      refine ⟨⟨0, by decide⟩, [], [], .singleton _, .singleton _, ?_, ?_, by simp⟩
      · intro x hx; simp only [List.nil_append, List.mem_singleton] at hx; rw [hx]; exact hu₀A
      · intro y hy; simp only [List.mem_singleton] at hy; rw [hy]; exact hv₀B
    | succ m ih =>
      obtain ⟨j, X₀, Y₀, hXc, hYc, hXA, hYB, hlen⟩ := ih
      let w := dyadicUnitVal (m + 1) ⟨2 * j.val + 1, by rw [pow_succ]; omega⟩
      obtain ⟨huw, hwv⟩ := dyadicUnit_step_directed j
      have hv_eq : dyadicUnitVal (m + 1) ⟨2 * j.val + 2, by rw [pow_succ]; omega⟩ =
          dyadicUnitVal m ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := by
        simpa [Nat.mul_add] using dyadicUnitVal_twice (Nat.succ_le_of_lt j.isLt)
      have hu_eq : dyadicUnitVal (m + 1) ⟨2 * j.val, by rw [pow_succ]; omega⟩ =
          dyadicUnitVal m ⟨j.val, lt_trans j.isLt (Nat.lt_succ_self _)⟩ :=
        dyadicUnitVal_twice j.isLt.le
      by_cases hwA : c w ∈ A
      · refine ⟨⟨2 * j.val + 1, by rw [pow_succ]; omega⟩,
          X₀ ++ [dyadicUnitVal m ⟨j.val, lt_trans j.isLt (Nat.lt_succ_self _)⟩], Y₀,
          isChain_append_singleton hXc huw, ?_, ?_, ?_, ?_⟩
        · simpa only [hv_eq] using hYc
        · intro x hx
          rcases List.mem_append.mp hx with hx' | hx'
          · exact hXA x hx'
          · rw [List.mem_singleton.mp hx']; exact hwA
        · simpa only [hv_eq] using hYB
        · simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
      · refine ⟨⟨2 * j.val, by rw [pow_succ]; omega⟩,
          X₀, dyadicUnitVal m ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ :: Y₀,
          ?_, List.isChain_cons_cons.mpr ⟨hwv, hYc⟩, ?_, ?_, ?_⟩
        · simpa only [hu_eq] using hXc
        · simpa only [hu_eq] using hXA
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact Finset.mem_compl.mpr hwA
          · exact hYB y hy'
        · simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
  obtain ⟨j, X₀, Y₀, hXc, hYc, hXA, hYB, hlen⟩ := hstep 5
  let X := X₀ ++ [dyadicUnitVal 5 ⟨j.val, lt_trans j.isLt (Nat.lt_succ_self _)⟩]
  let Y := dyadicUnitVal 5 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ :: Y₀
  have hXle : X.length ≤ 3 := by
    simpa using list_isSquareFree_length_le_three_of_subset hA_card (hc X hXc) fun a ha ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; exact hXA x hx
  have hYle : Y.length ≤ 3 := by
    simpa using list_isSquareFree_length_le_three_of_subset hB_card (hc Y hYc) fun a ha ↦ by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha; exact hYB y hy
  change X.length + Y.length = 5 + 2 at hlen
  omega

/-- Every directed square-free `k`-coloring of $D^*$ uses at least `5` colors. -/
theorem five_le_of_hasDirectedDyadicSquareFreeColoring {k : ℕ}
    (hk : HasDirectedDyadicSquareFreeColoring k) : 5 ≤ k :=
  Nat.lt_of_not_ge fun hle ↦ not_hasDirectedDyadicSquareFreeColoring_of_le_four hle hk

end DirectedDyadic

section DyadicFourColorWords

/-- The set $\mathbb{D}_n$ of quaternary words of length $2^n + 1$ whose adjacent letters along
edges of `dyadicFiniteGraph n` are distinct (proper `4`-colorings of $D_n$ viewed as words). -/
def dyadicFourColorWords (n : ℕ) : Set (List (Fin 4)) :=
  {w | w.length = 2 ^ n + 1 ∧
    ∀ (u v : Fin (2 ^ n + 1)) (_ : u.val < w.length) (_ : v.val < w.length),
      (dyadicFiniteGraph n).Adj u v → w[u.val] ≠ w[v.val]}

/-- Definitional equation for `dyadicFourColorWords`. -/
theorem dyadicFourColorWords_def (n : ℕ) :
    dyadicFourColorWords n =
      {w | w.length = 2 ^ n + 1 ∧
        ∀ (u v : Fin (2 ^ n + 1)) (_ : u.val < w.length) (_ : v.val < w.length),
          (dyadicFiniteGraph n).Adj u v → w[u.val] ≠ w[v.val]} := by
  rfl

@[simp, grind =]
theorem mem_dyadicFourColorWords_iff {n : ℕ} {w : List (Fin 4)} :
    w ∈ dyadicFourColorWords n ↔
      w.length = 2 ^ n + 1 ∧
        ∀ (u v : Fin (2 ^ n + 1)) (_ : u.val < w.length) (_ : v.val < w.length),
          (dyadicFiniteGraph n).Adj u v → w[u.val] ≠ w[v.val] := by
  rfl

/-- `List.ofFn c` belongs to `dyadicFourColorWords n` iff `c` is a proper `4`-coloring of
`dyadicFiniteGraph n`. -/
theorem ofFn_mem_dyadicFourColorWords_iff {n : ℕ} {c : Fin (2 ^ n + 1) → Fin 4} :
    List.ofFn c ∈ dyadicFourColorWords n ↔
      ∀ {u v : Fin (2 ^ n + 1)}, (dyadicFiniteGraph n).Adj u v → c u ≠ c v := by
  rw [mem_dyadicFourColorWords_iff]
  constructor
  · intro ⟨_, h⟩ u v hadj
    have hu : u.val < (List.ofFn c).length := by rw [List.length_ofFn]; exact u.isLt
    have hv : v.val < (List.ofFn c).length := by rw [List.length_ofFn]; exact v.isLt
    simpa only [List.getElem_ofFn, Fin.eta] using h u v hu hv hadj
  · intro h
    refine ⟨List.length_ofFn, fun u v _ _ hadj ↦ ?_⟩
    simpa only [List.getElem_ofFn, Fin.eta] using h hadj

/-- Canonical equivalence between proper `4`-colorings of `dyadicFiniteGraph n` and
`dyadicFourColorWords n`. -/
def coloringEquivDyadicFourColorWords (n : ℕ) :
    (dyadicFiniteGraph n).Coloring (Fin 4) ≃ dyadicFourColorWords n where
  toFun c := ⟨List.ofFn c, ofFn_mem_dyadicFourColorWords_iff.mpr fun hadj ↦ c.valid hadj⟩
  invFun w := SimpleGraph.Coloring.mk
    (fun i ↦ w.1[i.val]'(by rw [(mem_dyadicFourColorWords_iff.mp w.2).1]; exact i.isLt))
    fun {u v} hadj ↦ (mem_dyadicFourColorWords_iff.mp w.2).2 u v
      (by rw [(mem_dyadicFourColorWords_iff.mp w.2).1]; exact u.isLt)
      (by rw [(mem_dyadicFourColorWords_iff.mp w.2).1]; exact v.isLt) hadj
  left_inv c := by ext i; simp only [List.getElem_ofFn, Fin.eta]; rfl
  right_inv w := by
    apply Subtype.ext
    refine List.ext_getElem
      (by rw [List.length_ofFn, (mem_dyadicFourColorWords_iff.mp w.2).1]) fun i _ _ ↦ ?_
    simp only [List.getElem_ofFn]; rfl

@[simp]
theorem coloringEquivDyadicFourColorWords_apply {n : ℕ}
    (c : (dyadicFiniteGraph n).Coloring (Fin 4)) :
    (coloringEquivDyadicFourColorWords n c : List (Fin 4)) = List.ofFn c := by
  rfl

@[simp]
theorem coloringEquivDyadicFourColorWords_symm_apply {n : ℕ} (w : dyadicFourColorWords n)
    (i : Fin (2 ^ n + 1)) :
    (coloringEquivDyadicFourColorWords n).symm w i =
      w.1[i.val]'(by rw [(mem_dyadicFourColorWords_iff.mp w.2).1]; exact i.isLt) := by
  rfl

private lemma filterMap_eq_map_of_forall {α β : Type*} (f : α → Option β) (g : α → β)
    {l : List α} (h : ∀ a ∈ l, f a = some (g a)) : l.filterMap f = l.map g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp [h a List.mem_cons_self, ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)]

/-- Subword $W_A$ of `w : List α` extracted at the `1`-based indices `A : Finset ℕ` in strictly
increasing order, ignoring any index outside `1 ≤ k ≤ w.length`. -/
def subwordAlong {α : Type*} (w : List α) (A : Finset ℕ) : List α :=
  (A.sort (· ≤ ·)).filterMap fun k ↦
    if h : 1 ≤ k ∧ k ≤ w.length then some (w[k - 1]'(by omega)) else none

/-- Definitional equation for `subwordAlong`. -/
theorem subwordAlong_def {α : Type*} (w : List α) (A : Finset ℕ) :
    subwordAlong w A = (A.sort (· ≤ ·)).filterMap (fun k ↦
      if h : 1 ≤ k ∧ k ≤ w.length then some (w[k - 1]'(by omega)) else none) := by
  rfl

@[simp]
theorem subwordAlong_empty {α : Type*} (w : List α) : subwordAlong w ∅ = [] := by
  simp [subwordAlong]

private lemma subwordAlong_eq_map {α : Type*} {w : List α} {A : Finset ℕ}
    (hA : ∀ k ∈ A, 1 ≤ k ∧ k ≤ w.length) :
    subwordAlong w A = (List.finRange A.card).map fun i : Fin A.card ↦
      have hi := hA _ (Finset.orderEmbOfFin_mem A rfl i)
      w[A.orderEmbOfFin rfl i - 1]'(by omega) := by
  rw [subwordAlong, ← Finset.listMap_orderEmbOfFin_finRange A rfl, List.filterMap_map]
  refine filterMap_eq_map_of_forall _ _ fun i _ ↦ ?_
  simp [hA _ (Finset.orderEmbOfFin_mem A rfl i)]

/-- When all indices in `A` lie within `1..w.length`, `subwordAlong w A` has length `A.card`. -/
theorem subwordAlong_length {α : Type*} {w : List α} {A : Finset ℕ}
    (hA : ∀ k ∈ A, 1 ≤ k ∧ k ≤ w.length) :
    (subwordAlong w A).length = A.card := by
  rw [subwordAlong_eq_map hA, List.length_map, List.length_finRange]

/-- Entry-by-entry formula for `subwordAlong w A` via `Finset.orderEmbOfFin`. -/
theorem subwordAlong_getElem {α : Type*} {w : List α} {A : Finset ℕ}
    (hA : ∀ k ∈ A, 1 ≤ k ∧ k ≤ w.length) (i : ℕ) (hi : i < (subwordAlong w A).length) :
    (subwordAlong w A)[i] =
      w[A.orderEmbOfFin rfl ⟨i, by rw [← subwordAlong_length hA]; exact hi⟩ - 1]'(by
        have hb := hA _ (Finset.orderEmbOfFin_mem A rfl
          ⟨i, by rw [← subwordAlong_length hA]; exact hi⟩)
        omega) := by
  have hi' : i < A.card := by rwa [← subwordAlong_length hA]
  simp_rw [subwordAlong_eq_map hA]; simp

/-- `subwordAlong (List.ofFn c) A` coincides with `List.ofFn` along the strictly monotone
enumeration `A.orderEmbOfFin hcard` shifted to `0`-based `Fin M` indices. -/
theorem subwordAlong_ofFn {α : Type*} {M m : ℕ} (c : Fin M → α) {A : Finset ℕ}
    (hcard : A.card = m) (hA1 : ∀ a ∈ A, 1 ≤ a) (hA2 : ∀ a ∈ A, a ≤ M) :
    subwordAlong (List.ofFn c) A =
      List.ofFn fun i : Fin m ↦
        c ⟨A.orderEmbOfFin hcard i - 1, by
          have hmem := Finset.orderEmbOfFin_mem A hcard i
          have h1 := hA1 _ hmem; have h2 := hA2 _ hmem; omega⟩ := by
  subst hcard
  have hA : ∀ k ∈ A, 1 ≤ k ∧ k ≤ (List.ofFn c).length := fun k hk ↦ by
    rw [List.length_ofFn]; exact ⟨hA1 k hk, hA2 k hk⟩
  refine List.ext_getElem (by rw [subwordAlong_length hA, List.length_ofFn]) fun i hi1 _ ↦ ?_
  rw [subwordAlong_getElem hA i hi1]; simp

/-- Zero-based finite-index subword of `w : List α` along `A : Finset (Fin M)` in increasing
order. -/
def subwordAlongFin {α : Type*} {M : ℕ} (w : List α) (A : Finset (Fin M)) : List α :=
  (A.sort (· ≤ ·)).filterMap fun k ↦ if h : k.val < w.length then some w[k.val] else none

/-- Definitional equation for `subwordAlongFin`. -/
theorem subwordAlongFin_def {α : Type*} {M : ℕ} (w : List α) (A : Finset (Fin M)) :
    subwordAlongFin w A =
      (A.sort (· ≤ ·)).filterMap
        (fun k ↦ if h : k.val < w.length then some w[k.val] else none) := by
  rfl

private lemma subwordAlongFin_eq_map {α : Type*} {M : ℕ} {w : List α} {A : Finset (Fin M)}
    (hA : ∀ k ∈ A, k.val < w.length) :
    subwordAlongFin w A = (List.finRange A.card).map fun i : Fin A.card ↦
      w[(A.orderEmbOfFin rfl i).val]'(hA _ (Finset.orderEmbOfFin_mem A rfl i)) := by
  rw [subwordAlongFin, ← Finset.listMap_orderEmbOfFin_finRange A rfl, List.filterMap_map]
  refine filterMap_eq_map_of_forall _ _ fun i _ ↦ ?_
  simp [hA _ (Finset.orderEmbOfFin_mem A rfl i)]

/-- Length of `subwordAlongFin w A` when all indices of `A` lie in `0..w.length - 1`. -/
theorem subwordAlongFin_length {α : Type*} {M : ℕ} {w : List α} {A : Finset (Fin M)}
    (hA : ∀ k ∈ A, k.val < w.length) :
    (subwordAlongFin w A).length = A.card := by
  rw [subwordAlongFin_eq_map hA, List.length_map, List.length_finRange]

/-- Entry-by-entry formula for `subwordAlongFin w A`. -/
theorem subwordAlongFin_getElem {α : Type*} {M : ℕ} {w : List α} {A : Finset (Fin M)}
    (hA : ∀ k ∈ A, k.val < w.length) (i : ℕ) (hi : i < (subwordAlongFin w A).length) :
    (subwordAlongFin w A)[i] =
      w[(A.orderEmbOfFin rfl ⟨i, by rw [← subwordAlongFin_length hA]; exact hi⟩).val]'(
        hA _ (Finset.orderEmbOfFin_mem A rfl
          ⟨i, by rw [← subwordAlongFin_length hA]; exact hi⟩)) := by
  have hi' : i < A.card := by rwa [← subwordAlongFin_length hA]
  simp_rw [subwordAlongFin_eq_map hA]; simp

end DyadicFourColorWords

section TwoPagePlanarDrawing

private noncomputable def pageArc (s a b : ℝ) : _root_.Path (a : ℂ) (b : ℂ) where
  toFun t := (((1 - (t : ℝ)) * a + (t : ℝ) * b : ℝ) : ℂ) +
    ((s * ((t : ℝ) * (1 - (t : ℝ)) * (b - a)) : ℝ) : ℂ) * Complex.I
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private lemma pageArc_re (s a b : ℝ) (t : unitInterval) :
    (pageArc s a b t).re = (1 - (t : ℝ)) * a + (t : ℝ) * b := by simp [pageArc]

private lemma pageArc_im (s a b : ℝ) (t : unitInterval) :
    (pageArc s a b t).im = s * ((t : ℝ) * (1 - (t : ℝ)) * (b - a)) := by simp [pageArc]

private lemma pageArc_injective {s a b : ℝ} (hab : a < b) :
    Function.Injective (pageArc s a b) := by
  intro t₁ t₂ h
  have hre := congrArg Complex.re h
  rw [pageArc_re, pageArc_re] at hre
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hmul : ((t₁ : ℝ) - (t₂ : ℝ)) * (b - a) = 0 := by linarith
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hba))

private lemma parabola_im_pos {a b : ℝ} (hab : a < b) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    0 < (t : ℝ) * (1 - (t : ℝ)) * (b - a) :=
  mul_pos (mul_pos (ht.1 : (0 : ℝ) < t) (sub_pos.mpr (ht.2 : (t : ℝ) < 1))) (sub_pos.mpr hab)

private lemma pageArc_im_eq_div {s a b : ℝ} (hab : a < b) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    let x := (pageArc s a b t).re
    a < x ∧ x < b ∧ (pageArc s a b t).im = s * ((x - a) * (b - x) / (b - a)) := by
  intro x
  have ht0 : (0 : ℝ) < t := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have hba : 0 < b - a := sub_pos.mpr hab
  have hx_eq : x = (1 - (t : ℝ)) * a + (t : ℝ) * b := pageArc_re s a b t
  have hxa : x - a = (t : ℝ) * (b - a) := by rw [hx_eq]; ring
  have hbx : b - x = (1 - (t : ℝ)) * (b - a) := by rw [hx_eq]; ring
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  rw [pageArc_im, hxa, hbx]
  field_simp

private lemma one_div_parabola {a b x : ℝ} (hax : a < x) (hxb : x < b) :
    (b - a) / ((x - a) * (b - x)) = 1 / (x - a) + 1 / (b - x) := by
  have hxa : x - a ≠ 0 := sub_ne_zero.mpr hax.ne'
  have hbx : b - x ≠ 0 := sub_ne_zero.mpr hxb.ne'
  field_simp; ring

private lemma pageArc_disjoint_Ioo_of_not_crossing {s a₁ b₁ a₂ b₂ : ℝ} (hs : s ≠ 0)
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) (hne : (a₁, b₁) ≠ (a₂, b₂))
    (hnc1 : ¬ (a₁ < a₂ ∧ a₂ < b₁ ∧ b₁ < b₂))
    (hnc2 : ¬ (a₂ < a₁ ∧ a₁ < b₂ ∧ b₂ < b₁)) :
    Disjoint (pageArc s a₁ b₁ '' Set.Ioo (0 : unitInterval) 1)
      (pageArc s a₂ b₂ '' Set.Ioo (0 : unitInterval) 1) := by
  refine Set.disjoint_left.mpr fun z ⟨t₁, ht₁, hz₁⟩ ⟨t₂, ht₂, hz₂⟩ ↦ ?_
  have hz : pageArc s a₁ b₁ t₁ = pageArc s a₂ b₂ t₂ := hz₁.trans hz₂.symm
  have hx_eq : (pageArc s a₁ b₁ t₁).re = (pageArc s a₂ b₂ t₂).re := congrArg Complex.re hz
  have hy_eq : (pageArc s a₁ b₁ t₁).im = (pageArc s a₂ b₂ t₂).im := congrArg Complex.im hz
  obtain ⟨ha₁x, hxb₁, hy₁⟩ := pageArc_im_eq_div (s := s) hab₁ ht₁
  obtain ⟨ha₂x, hxb₂, hy₂⟩ := pageArc_im_eq_div (s := s) hab₂ ht₂
  set x := (pageArc s a₁ b₁ t₁).re
  rw [← hx_eq] at ha₂x hxb₂ hy₂
  have hdiv : (x - a₁) * (b₁ - x) / (b₁ - a₁) = (x - a₂) * (b₂ - x) / (b₂ - a₂) :=
    mul_left_cancel₀ hs (hy₁.symm.trans (hy_eq.trans hy₂))
  have hrec : (b₁ - a₁) / ((x - a₁) * (b₁ - x)) = (b₂ - a₂) / ((x - a₂) * (b₂ - x)) := by
    rw [← one_div_div ((x - a₁) * (b₁ - x)) (b₁ - a₁),
      ← one_div_div ((x - a₂) * (b₂ - x)) (b₂ - a₂), hdiv]
  rw [one_div_parabola ha₁x hxb₁, one_div_parabola ha₂x hxb₂] at hrec
  have hcross1 : ¬ (a₁ < a₂ ∧ b₁ < b₂) := fun ⟨ha, hb⟩ ↦
    hnc1 ⟨ha, ha₂x.trans hxb₁, hb⟩
  have hcross2 : ¬ (a₂ < a₁ ∧ b₂ < b₁) := fun ⟨ha, hb⟩ ↦
    hnc2 ⟨ha, ha₁x.trans hxb₂, hb⟩
  rcases lt_trichotomy a₁ a₂ with ha | rfl | ha
  · have hb : b₂ ≤ b₁ := not_lt.mp fun h ↦ hcross1 ⟨ha, h⟩
    have h1 : 1 / (x - a₁) < 1 / (x - a₂) :=
      one_div_lt_one_div_of_lt (sub_pos.mpr ha₂x) (by linarith)
    have h2 : 1 / (b₁ - x) ≤ 1 / (b₂ - x) :=
      one_div_le_one_div_of_le (sub_pos.mpr hxb₂) (by linarith)
    linarith
  · rcases lt_trichotomy b₁ b₂ with hb | rfl | hb
    · have h2 : 1 / (b₂ - x) < 1 / (b₁ - x) :=
        one_div_lt_one_div_of_lt (sub_pos.mpr hxb₁) (by linarith)
      linarith
    · exact hne rfl
    · have h2 : 1 / (b₁ - x) < 1 / (b₂ - x) :=
        one_div_lt_one_div_of_lt (sub_pos.mpr hxb₂) (by linarith)
      linarith
  · have hb : b₁ ≤ b₂ := not_lt.mp fun h ↦ hcross2 ⟨ha, h⟩
    have h1 : 1 / (x - a₂) < 1 / (x - a₁) :=
      one_div_lt_one_div_of_lt (sub_pos.mpr ha₁x) (by linarith)
    have h2 : 1 / (b₂ - x) ≤ 1 / (b₁ - x) :=
      one_div_le_one_div_of_le (sub_pos.mpr hxb₁) (by linarith)
    linarith

private lemma path_symm_injective {x y : ℂ} {p : _root_.Path x y}
    (hp : Function.Injective p) : Function.Injective p.symm := fun _ _ h ↦
  unitInterval.symm_bijective.injective (hp h)

private lemma path_symm_image_Ioo {x y : ℂ} (p : _root_.Path x y) :
    p.symm '' Set.Ioo (0 : unitInterval) 1 = p '' Set.Ioo (0 : unitInterval) 1 := by
  ext z
  have hioo : ∀ {t : unitInterval}, t ∈ Set.Ioo (0 : unitInterval) 1 →
      unitInterval.symm t ∈ Set.Ioo (0 : unitInterval) 1 := fun {t} ⟨ht0, ht1⟩ ↦
    ⟨Subtype.mk_lt_mk.mpr (sub_pos.mpr (ht1 : (t : ℝ) < 1)),
     Subtype.mk_lt_mk.mpr (sub_lt_self 1 (ht0 : (0 : ℝ) < t))⟩
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨unitInterval.symm t, hioo ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨unitInterval.symm t, hioo ht, by simp [_root_.Path.symm_apply]⟩

private lemma path_range_symm {x y : ℂ} (p : _root_.Path x y) :
    Set.range p.symm = Set.range p := by
  ext z
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨unitInterval.symm t, ht⟩,
    fun ⟨t, ht⟩ ↦ ⟨unitInterval.symm t, by simpa [_root_.Path.symm_apply] using ht⟩⟩

private lemma min_max_pair_ne_of_sym2_ne {α : Type*} [LinearOrder α] {u₁ v₁ u₂ v₂ : α}
    (hne : s(u₁, v₁) ≠ s(u₂, v₂)) :
    (min u₁ v₁, max u₁ v₁) ≠ (min u₂ v₂, max u₂ v₂) := by
  intro heq; apply hne
  have hmin : min u₁ v₁ = min u₂ v₂ := congrArg Prod.fst heq
  have hmax : max u₁ v₁ = max u₂ v₂ := congrArg Prod.snd heq
  have hs : ∀ a b : α, s(a, b) = s(min a b, max a b) := fun a b ↦ by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab]
    · rw [min_eq_right hba, max_eq_left hba, Sym2.eq_swap]
  rw [hs u₁ v₁, hs u₂ v₂, hmin, hmax]

private lemma not_crossing_real_of_hasNoncrossingEdges {M : ℕ} {G : SimpleGraph (Fin M)}
    (hG : G.HasNoncrossingEdges) {u₁ v₁ u₂ v₂ : Fin M}
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) :
    ¬ (((min u₁ v₁).val : ℝ) < ((min u₂ v₂).val : ℝ) ∧
        ((min u₂ v₂).val : ℝ) < ((max u₁ v₁).val : ℝ) ∧
        ((max u₁ v₁).val : ℝ) < ((max u₂ v₂).val : ℝ)) := by
  rintro ⟨h12, h21, h12'⟩
  have hadj1 : G.Adj (min u₁ v₁) (max u₁ v₁) := by
    rcases le_total u₁ v₁ with h | h
    · rwa [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]; exact h₁.symm
  have hadj2 : G.Adj (min u₂ v₂) (max u₂ v₂) := by
    rcases le_total u₂ v₂ with h | h
    · rwa [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]; exact h₂.symm
  have hlt1 : min u₁ v₁ < min u₂ v₂ := Fin.lt_def.mpr (by exact_mod_cast h12)
  have hlt2 : min u₂ v₂ < max u₁ v₁ := Fin.lt_def.mpr (by exact_mod_cast h21)
  have hlt3 : max u₁ v₁ < max u₂ v₂ := Fin.lt_def.mpr (by exact_mod_cast h12')
  exact hG.not_adj_of_lt hlt1 hlt2 hlt3 hadj1 hadj2

/-- **Two-page parabolic planar drawing**: if two simple graphs `G₁, G₂ : SimpleGraph (Fin M)`
both have non-crossing edges, then `G₁ ⊔ G₂` is topologically planar (proved by placing vertices
along `ℝ ⊆ ℂ` and routing `G₁`-edges as upper parabolas and remaining `G₂`-edges as lower
parabolas, under standard Lean axioms). -/
theorem isTopologicallyPlanar_sup_of_hasNoncrossingEdges {M : ℕ}
    {G₁ G₂ : SimpleGraph (Fin M)}
    (h₁ : G₁.HasNoncrossingEdges) (h₂ : G₂.HasNoncrossingEdges) :
    (G₁ ⊔ G₂).IsTopologicallyPlanar := by
  classical
  let ν : Fin M → ℂ := fun k ↦ ((k.val : ℝ) : ℂ)
  have hν_inj : Function.Injective ν := fun u v heq ↦ by
    have hre : (u.val : ℝ) = (v.val : ℝ) := by simpa [ν] using congrArg Complex.re heq
    exact Fin.ext (Nat.cast_injective hre)
  let page (u v : Fin M) : ℝ := if G₁.Adj u v then 1 else -1
  have hpage_pos : ∀ {u v}, G₁.Adj u v → page u v = 1 := fun h ↦ by simp [page, h]
  have hpage_neg : ∀ {u v}, ¬ G₁.Adj u v → page u v = -1 := fun h ↦ by simp [page, h]
  have hpage_symm : ∀ u v : Fin M, page u v = page v u := fun u v ↦ by
    by_cases h : G₁.Adj u v
    · simp [page, h, h.symm]
    · have h' : ¬ G₁.Adj v u := fun hv ↦ h hv.symm
      simp [page, h, h']
  let γ : ∀ ⦃u v : Fin M⦄, (G₁ ⊔ G₂).Adj u v → _root_.Path (ν u) (ν v) := fun u v _ ↦
    if u < v then pageArc (page u v) (u.val : ℝ) (v.val : ℝ)
    else (pageArc (page u v) (v.val : ℝ) (u.val : ℝ)).symm
  have hlt_cast {a b : Fin M} (hab : a < b) : (a.val : ℝ) < (b.val : ℝ) :=
    Nat.cast_lt.mpr (Fin.lt_def.mp hab)
  have hlt_mm {a b : Fin M} (hne : a ≠ b) : ((min a b).val : ℝ) < ((max a b).val : ℝ) :=
    hlt_cast (min_lt_max.mpr hne)
  have hγ_inj : ∀ ⦃u v : Fin M⦄ (h : (G₁ ⊔ G₂).Adj u v), Function.Injective (γ h) := by
    intro u v h
    rcases lt_trichotomy u v with huv | rfl | hvu
    · simp only [γ, huv, ↓reduceIte]; exact pageArc_injective (hlt_cast huv)
    · exact (h.ne rfl).elim
    · simp only [γ, not_lt.mpr hvu.le, ↓reduceIte]
      exact path_symm_injective (pageArc_injective (hlt_cast hvu))
  have hγ_symm : ∀ ⦃u v : Fin M⦄ (h : (G₁ ⊔ G₂).Adj u v),
      Set.range (γ h.symm) = Set.range (γ h) := by
    intro u v h
    rcases lt_trichotomy u v with huv | rfl | hvu
    · have hnot : ¬ (v < u) := not_lt.mpr huv.le
      simp only [γ, huv, hnot, ↓reduceIte, hpage_symm v u]
      exact path_range_symm _
    · exact (h.ne rfl).elim
    · have hnot : ¬ (u < v) := not_lt.mpr hvu.le
      simp only [γ, hvu, hnot, ↓reduceIte, hpage_symm u v]
      exact (path_range_symm _).symm
  have hγ_ioo : ∀ ⦃u v : Fin M⦄ (h : (G₁ ⊔ G₂).Adj u v),
      γ h '' Set.Ioo (0 : unitInterval) 1 =
        pageArc (page u v) ((min u v).val : ℝ) ((max u v).val : ℝ) ''
          Set.Ioo (0 : unitInterval) 1 := by
    intro u v h
    rcases lt_trichotomy u v with huv | rfl | hvu
    · rw [min_eq_left huv.le, max_eq_right huv.le]; simp [γ, huv]
    · exact (h.ne rfl).elim
    · rw [min_eq_right hvu.le, max_eq_left hvu.le]
      simp only [γ, not_lt.mpr hvu.le, ↓reduceIte]; exact path_symm_image_Ioo _
  rw [SimpleGraph.isTopologicallyPlanar_iff]
  refine ⟨ν, γ, ?_⟩
  rw [SimpleGraph.isPlanarDrawing_iff]
  refine ⟨hν_inj, hγ_inj, hγ_symm, ?_, ?_⟩
  · intro u v h w hw
    rw [hγ_ioo h] at hw
    obtain ⟨t, ht, htz⟩ := hw
    have him : (pageArc (page u v) ((min u v).val : ℝ) ((max u v).val : ℝ) t).im = 0 := by
      rw [htz]; simp [ν]
    rw [pageArc_im] at him
    have hpos := parabola_im_pos (hlt_mm h.ne) ht
    by_cases hG1 : G₁.Adj u v
    · rw [hpage_pos hG1, one_mul] at him; exact hpos.ne' him
    · rw [hpage_neg hG1, neg_one_mul, neg_eq_zero] at him; exact hpos.ne' him
  · intro u₁ v₁ u₂ v₂ hadj₁ hadj₂ hne
    have hpair_ne : (((min u₁ v₁).val : ℝ), ((max u₁ v₁).val : ℝ)) ≠
        (((min u₂ v₂).val : ℝ), ((max u₂ v₂).val : ℝ)) := by
      intro heq; apply min_max_pair_ne_of_sym2_ne hne
      exact Prod.ext (Fin.ext (Nat.cast_injective (congrArg Prod.fst heq)))
        (Fin.ext (Nat.cast_injective (congrArg Prod.snd heq)))
    rw [hγ_ioo hadj₁, hγ_ioo hadj₂]
    by_cases hG1_1 : G₁.Adj u₁ v₁ <;> by_cases hG1_2 : G₁.Adj u₂ v₂
    · rw [hpage_pos hG1_1, hpage_pos hG1_2]
      exact pageArc_disjoint_Ioo_of_not_crossing one_ne_zero
        (hlt_mm hadj₁.ne) (hlt_mm hadj₂.ne) hpair_ne
        (not_crossing_real_of_hasNoncrossingEdges h₁ hG1_1 hG1_2)
        (not_crossing_real_of_hasNoncrossingEdges h₁ hG1_2 hG1_1)
    · refine Set.disjoint_left.mpr fun z ⟨t₁, ht₁, hz₁⟩ ⟨t₂, ht₂, hz₂⟩ ↦ ?_
      have him := congrArg Complex.im (hz₁.trans hz₂.symm)
      rw [pageArc_im, pageArc_im, hpage_pos hG1_1, hpage_neg hG1_2, one_mul, neg_one_mul] at him
      have ha := parabola_im_pos (hlt_mm hadj₁.ne) ht₁
      have hb := parabola_im_pos (hlt_mm hadj₂.ne) ht₂
      linarith
    · refine Set.disjoint_left.mpr fun z ⟨t₁, ht₁, hz₁⟩ ⟨t₂, ht₂, hz₂⟩ ↦ ?_
      have him := congrArg Complex.im (hz₁.trans hz₂.symm)
      rw [pageArc_im, pageArc_im, hpage_neg hG1_1, hpage_pos hG1_2, neg_one_mul, one_mul] at him
      have ha := parabola_im_pos (hlt_mm hadj₁.ne) ht₁
      have hb := parabola_im_pos (hlt_mm hadj₂.ne) ht₂
      linarith
    · rw [hpage_neg hG1_1, hpage_neg hG1_2]
      exact pageArc_disjoint_Ioo_of_not_crossing (by norm_num)
        (hlt_mm hadj₁.ne) (hlt_mm hadj₂.ne) hpair_ne
        (not_crossing_real_of_hasNoncrossingEdges h₂
          (hadj₁.resolve_left hG1_1) (hadj₂.resolve_left hG1_2))
        (not_crossing_real_of_hasNoncrossingEdges h₂
          (hadj₂.resolve_left hG1_2) (hadj₁.resolve_left hG1_1))

/-- The supremum `G₁ ⊔ G₂` of two non-crossing graphs on `Fin M` is Wagner-planar
(under standard Lean axioms). -/
theorem isWagnerPlanar_sup_of_hasNoncrossingEdges {M : ℕ}
    {G₁ G₂ : SimpleGraph (Fin M)}
    (h₁ : G₁.HasNoncrossingEdges) (h₂ : G₂.HasNoncrossingEdges) :
    (G₁ ⊔ G₂).IsWagnerPlanar :=
  (isTopologicallyPlanar_sup_of_hasNoncrossingEdges h₁ h₂).isWagnerPlanar

end TwoPagePlanarDrawing

section TheoremEight

private lemma dyadicFiniteGraph_map_hasNoncrossingEdges {n N : ℕ}
    (φ : Fin (2 ^ n + 1) ↪o Fin (2 ^ N + 1)) :
    ((dyadicFiniteGraph n).map φ.toEmbedding).HasNoncrossingEdges := by
  rw [SimpleGraph.hasNoncrossingEdges_iff]
  rintro ⟨x₁, x₂, x₃, x₄, h12, h23, h34, h13, h24⟩
  rw [SimpleGraph.map_adj] at h13 h24
  obtain ⟨u₁, v₁, hu₁v₁, rfl, rfl⟩ := h13
  obtain ⟨u₂, v₂, hu₂v₂, rfl, rfl⟩ := h24
  exact (dyadicFiniteGraph_hasNoncrossingEdges n).not_adj_of_lt
    (φ.lt_iff_lt.mp h12) (φ.lt_iff_lt.mp h23) (φ.lt_iff_lt.mp h34) hu₁v₁ hu₂v₂

/-- **Section 3 Theorem (Theorem 8)**: for any `n, N : ℕ` and any `1`-based index subset
`A ⊆ {1, ..., 2 ^ N + 1}` of cardinality `2 ^ n + 1` (which automatically forces `n ≤ N`), there
exists `W ∈ dyadicFourColorWords N` whose subword `subwordAlong W A` belongs to
`dyadicFourColorWords n` (proved via two-page planar drawing and
`PaperLib.FourColor.IsWagnerPlanar.colorable_four`). This strictly generalizes the `1 ≤ n ≤ N`
statement of the source paper. -/
theorem exists_dyadicFourColorWord_subword {n N : ℕ} (A : Finset ℕ)
    (hcard : A.card = 2 ^ n + 1) (hA1 : ∀ a ∈ A, 1 ≤ a) (hA2 : ∀ a ∈ A, a ≤ 2 ^ N + 1) :
    ∃ W ∈ dyadicFourColorWords N, subwordAlong W A ∈ dyadicFourColorWords n := by
  let f : Fin (2 ^ n + 1) → Fin (2 ^ N + 1) := fun i ↦
    ⟨A.orderEmbOfFin hcard i - 1, by
      have hmem := Finset.orderEmbOfFin_mem A hcard i
      have h1 := hA1 _ hmem; have h2 := hA2 _ hmem; omega⟩
  have hf_strict : StrictMono f := fun i j hij ↦ by
    have h1i := hA1 _ (Finset.orderEmbOfFin_mem A hcard i)
    have hlt := (A.orderEmbOfFin hcard).strictMono hij
    exact Fin.lt_def.mpr (by dsimp [f]; omega)
  let φ : Fin (2 ^ n + 1) ↪o Fin (2 ^ N + 1) := OrderEmbedding.ofStrictMono f hf_strict
  let G₁ := dyadicFiniteGraph N
  let G₂ := (dyadicFiniteGraph n).map φ.toEmbedding
  have hW : (G₁ ⊔ G₂).IsWagnerPlanar :=
    isWagnerPlanar_sup_of_hasNoncrossingEdges
      (dyadicFiniteGraph_hasNoncrossingEdges N)
      (dyadicFiniteGraph_map_hasNoncrossingEdges φ)
  obtain ⟨c⟩ := PaperLib.FourColor.IsWagnerPlanar.colorable_four hW
  refine ⟨List.ofFn c, ?_, ?_⟩
  · refine ofFn_mem_dyadicFourColorWords_iff.mpr fun {u v} hadj ↦ ?_
    exact c.valid ((le_sup_left : G₁ ≤ G₁ ⊔ G₂) hadj)
  · rw [subwordAlong_ofFn c hcard hA1 hA2, ofFn_mem_dyadicFourColorWords_iff]
    intro u v hadj
    exact c.valid ((le_sup_right : G₂ ≤ G₁ ⊔ G₂) (SimpleGraph.map_adj_apply.mpr hadj))

end TheoremEight

end Papers.arxiv_2209_08507
