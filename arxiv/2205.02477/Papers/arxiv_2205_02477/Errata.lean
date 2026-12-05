module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing Yao, Mingjun Zhang, Sihua Yang,
   Guoxing Wang, "New Techniques Based On Odd-Edge Total Colorings In Topological Cryptosystem",
   arXiv:2205.02477, https://arxiv.org/abs/2205.02477. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2205_02477.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Formalization Notes and Formal Counterexamples for `arXiv:2205.02477` (Part I)

Formalized counterexamples on canonical Mathlib `SimpleGraph` carriers (`cycleGraph 6`,
`pathGraph 4`, `pathGraph 2`, and `c6OrC4Graph` $C_6 \vee C_4$) witnessing mathematical
discrepancies in Sections 2.2, 3.9, and 4.1.3 of
`arXiv-odd-edge-4-magic-new.tex`. (See `ErrataRLA.lean` for
`Matching-3`/`Matching-4`, RLA-algorithms A–E, `Problem 4(i)`, `Remark 2(2)`, and `TCL-6`.)

## Main declarations

* **Five-way equivalence refutation (`thmc:5-equivalent-therems`, L1864–1875)**:
  * `(4) ⇏ (0)–(3)` on `cycleGraph 6`: `cycle6GracefulDiffColoring`,
    `cycleGraph_six_setOrderedOddEdgeGracefulDiffLabeling`,
    `cycleGraph_six_not_setOrderedOddGraceful`, `cycleGraph_six_not_setOrderedEdgeMagic`,
    `cycleGraph_six_not_setOrderedEdgeDifference`,
    `cycleGraph_six_not_setOrderedFelicitousDifference`, and
    `thmc_five_equivalent_counterexample_cycleGraph_six`.
  * `(3) ⇏ (0)–(2)` on $C_6 \vee C_4$ (`c6OrC4Graph`): `c6OrC4FelicitousDiffColoring`,
    `c6OrC4Graph_setOrderedOddEdgeFelicitousDiffLabeling`,
    `c6OrC4Graph_not_setOrderedOddGraceful`, `c6OrC4Graph_not_setOrderedEdgeMagic`,
    `c6OrC4Graph_not_setOrderedEdgeDifference`, and
    `thmc_five_equivalent_counterexample_c6OrC4Graph`.
* **Twin set-ordered coloring refutation (`them:twin-w-type-total-colorings`, L2097–2101)**:
  `path4TwinCounter`, `pathGraph_four_oddEdgeGracefulDiffColoring`,
  `pathGraph_four_twinCounter_not_setOrdered`, `pathGraph_four_twinCounter_not_twinSetOrdered`,
  and `pathGraph_four_twinCounter_shift_not_setOrdered`.
* **Condition `Sc-9` sign typo (`defn:perfect-total-labelings`, L606)**:
  `path2StronglyFelicitousWitness` and `pathGraph_two_stronglyFelicitousDiff_and_not_sc9_printed`.

## Source correspondence

* `thmc:5-equivalent-therems` (L1864–1875): claims equivalence of set-ordered odd-graceful (0),
  odd-edge edge-magic (1), edge-difference (2), felicitous-difference (3), and
  graceful-difference (4) total labelings on connected graphs.
* `them:twin-w-type-total-colorings` (L2097–2101): claims every odd-edge graceful-difference total
  coloring extends via `g*(w) = f*(w) + 1` to a twin set-ordered pair.
* `Sc-9` (L606): prints `|f(x) - f(y) - f(xy)| = c` instead of `|f(x) + f(y) - f(xy)| = c`.
-/

@[expose] public section

namespace Papers.arxiv_2205_02477

open SimpleGraph

/-! ### 1. Counterexample to `thmc:5-equivalent-therems` on `cycleGraph 6` -/

section CycleSixCounterexample

/-- Canonical first bipartite class `{0, 2, 4}` of `cycleGraph 6`. -/
def cycle6X : Set (Fin 6) := {0, 2, 4}

/-- Canonical second bipartite class `{1, 3, 5}` of `cycleGraph 6`. -/
def cycle6Y : Set (Fin 6) := {1, 3, 5}

/-- `cycleGraph 6` is connected. -/
theorem connected_cycle6 : (cycleGraph 6).Connected :=
  connected_cycleGraph_add_one

/-- `(cycle6X, cycle6Y)` is a full vertex bipartition of `cycleGraph 6`. -/
theorem isBipartitePartition_cycle6 :
    IsBipartitePartition (cycleGraph 6) cycle6X cycle6Y where
  bipartite :=
    { disjoint := Set.disjoint_left.mpr fun x hx hy ↦ by
        fin_cases x <;> simp_all [cycle6X, cycle6Y]
      mem_of_adj := fun u v huv ↦ by
        rw [cycleGraph_adj] at huv
        fin_cases u <;> fin_cases v <;>
          first | exact absurd huv (by decide) | simp [cycle6X, cycle6Y] }
  union_univ := by
    ext v
    fin_cases v <;> simp [cycle6X, cycle6Y]

/-- `cycleGraph 6` has exactly `6` edges. -/
theorem ncard_edgeSet_cycle6 : (cycleGraph 6).edgeSet.ncard = 6 := by
  rw [edgeSet_ncard_eq_card_edgeFinset]
  have hhand := (cycleGraph 6).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin 6, (cycleGraph 6).degree v = 2 :=
    fun v ↦ cycleGraph_degree_three_le (n := 3) (v := v)
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hhand
  omega

/-- Vertex labeling `![0, 10, 2, 8, 4, 6]` on `cycleGraph 6`. -/
def cycle6GracefulDiffVertex : Fin 6 → ℕ :=
  ![0, 10, 2, 8, 4, 6]

/-- Edge label lookup table for the graceful-difference labeling of `cycleGraph 6`. -/
def cycle6EdgeVal (u v : Fin 6) : ℕ :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 11
  else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 9
  else if (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then 5
  else if (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) then 3
  else if (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) then 1
  else 7

lemma cycle6EdgeVal_symm (u v : Fin 6) (_ : (cycleGraph 6).Adj u v) :
    cycle6EdgeVal v u = cycle6EdgeVal u v := by
  fin_cases u <;> fin_cases v <;> rfl

/-- Explicit set-ordered odd-edge graceful-difference total labeling of `cycleGraph 6` with
magic constant `k = 1`. -/
def cycle6GracefulDiffColoring : TotalColoring (cycleGraph 6) :=
  TotalColoring.mk' cycle6GracefulDiffVertex (fun u v _ ↦ cycle6EdgeVal u v) cycle6EdgeVal_symm

/-- `cycleGraph 6` admits a set-ordered odd-edge graceful-difference total labeling with
constant `1`. -/
theorem cycleGraph_six_setOrderedOddEdgeGracefulDiffLabeling :
    IsSetOrderedOddEdgeWMagicTotalLabeling .gracefulDifference
      (cycleGraph 6) cycle6X cycle6Y cycle6GracefulDiffColoring 1 := by
  refine ⟨⟨isBipartitePartition_cycle6, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro v
    rw [ncard_edgeSet_cycle6]
    fin_cases v <;> decide
  · rw [ncard_edgeSet_cycle6]
    ext n
    simp only [mem_oddInterval_iff]
    constructor
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.inductionOn with | _ u v =>
      have hadj : (cycleGraph 6).Adj u v := by simpa using he
      change cycle6GracefulDiffColoring.edgeVal u v hadj ∈ oddInterval 6
      rw [cycle6GracefulDiffColoring, TotalColoring.mk'_edgeVal, mem_oddInterval_iff]
      rw [cycleGraph_adj] at hadj
      fin_cases u <;> fin_cases v <;>
        first | exact absurd hadj (by decide) | decide
    · rintro ⟨⟨k, rfl⟩, hlt⟩
      have hk : k < 6 := by omega
      interval_cases k
      · exact ⟨⟨s(4, 5), by decide⟩, by decide⟩
      · exact ⟨⟨s(3, 4), by decide⟩, by decide⟩
      · exact ⟨⟨s(2, 3), by decide⟩, by decide⟩
      · exact ⟨⟨s(5, 0), by decide⟩, by decide⟩
      · exact ⟨⟨s(1, 2), by decide⟩, by decide⟩
      · exact ⟨⟨s(0, 1), by decide⟩, by decide⟩
  · intro u v huv
    simp only [cycle6GracefulDiffColoring, TotalColoring.mk'_vertex, TotalColoring.mk'_edgeVal,
      wMagicEq_gracefulDifference]
    rw [cycleGraph_adj] at huv
    fin_cases u <;> fin_cases v <;>
      first | exact absurd huv (by decide) | decide
  · intro x hx y hy
    fin_cases x <;> fin_cases y <;>
      simp_all [cycle6X, cycle6Y, cycle6GracefulDiffColoring, cycle6GracefulDiffVertex]
  · intro u v h
    fin_cases u <;> fin_cases v <;>
      simp_all [cycle6GracefulDiffColoring, cycle6GracefulDiffVertex]

private def cycle6Edges : Fin 6 → (cycleGraph 6).edgeSet
  | 0 => ⟨s(0, 1), by decide⟩
  | 1 => ⟨s(1, 2), by decide⟩
  | 2 => ⟨s(2, 3), by decide⟩
  | 3 => ⟨s(3, 4), by decide⟩
  | 4 => ⟨s(4, 5), by decide⟩
  | 5 => ⟨s(5, 0), by decide⟩

private lemma cycle6Edges_injective : Function.Injective cycle6Edges := by
  intro i j h
  have hval : (cycle6Edges i).1 = (cycle6Edges j).1 := congrArg Subtype.val h
  fin_cases i <;> fin_cases j <;> simp_all [cycle6Edges]

private lemma card_edgeSet_cycle6 : Fintype.card (cycleGraph 6).edgeSet = 6 := by
  rw [← edgeFinset_card, ← edgeSet_ncard_eq_card_edgeFinset, ncard_edgeSet_cycle6]

private lemma cycle6Edges_univ :
    (Finset.univ : Finset (cycleGraph 6).edgeSet) = Finset.univ.image cycle6Edges := by
  classical
  refine (Finset.eq_univ_of_card _ ?_).symm
  rw [Finset.card_image_of_injective _ cycle6Edges_injective, Finset.card_univ, Fintype.card_fin,
    card_edgeSet_cycle6]

private lemma cycle6_edgeRange_props (f : (cycleGraph 6).edgeSet → ℕ)
    (hr : Set.range f = oddInterval 6) :
    (∀ i : Fin 6, Odd (f (cycle6Edges i)) ∧ f (cycle6Edges i) < 12) ∧
      Function.Injective (fun i ↦ f (cycle6Edges i)) ∧
      (∀ n : ℕ, n ∈ oddInterval 6 → ∃ i : Fin 6, f (cycle6Edges i) = n) ∧
      f (cycle6Edges 0) + f (cycle6Edges 1) + f (cycle6Edges 2) +
        f (cycle6Edges 3) + f (cycle6Edges 4) + f (cycle6Edges 5) = 36 := by
  classical
  have hmem : ∀ i : Fin 6, Odd (f (cycle6Edges i)) ∧ f (cycle6Edges i) < 12 := fun i ↦ by
    have : f (cycle6Edges i) ∈ oddInterval 6 := hr ▸ Set.mem_range_self (cycle6Edges i)
    simpa using this
  have himg_eq : Finset.univ.image f = oddFinset 6 := by
    ext n
    rw [Finset.mem_image, mem_oddFinset_iff]
    constructor
    · rintro ⟨e, _, rfl⟩
      exact mem_oddInterval_iff.mp (hr ▸ Set.mem_range_self e)
    · intro hn
      have hn' : n ∈ Set.range f := hr.symm ▸ mem_oddInterval_iff.mpr hn
      obtain ⟨e, rfl⟩ := hn'
      exact ⟨e, Finset.mem_univ e, rfl⟩
  have hinj_f : Function.Injective f := by
    have hcard_img :
        (Finset.univ.image f).card = (Finset.univ : Finset (cycleGraph 6).edgeSet).card := by
      rw [himg_eq, card_oddFinset, Finset.card_univ, card_edgeSet_cycle6]
    exact fun a b hab ↦
      Finset.injOn_of_card_image_eq hcard_img (Finset.mem_univ a) (Finset.mem_univ b) hab
  have hbij : Function.Injective (fun i ↦ f (cycle6Edges i)) := hinj_f.comp cycle6Edges_injective
  have hsurj : ∀ n : ℕ, n ∈ oddInterval 6 → ∃ i : Fin 6, f (cycle6Edges i) = n := by
    intro n hn
    obtain ⟨e, rfl⟩ := hr ▸ hn
    have he : e ∈ Finset.univ.image cycle6Edges := cycle6Edges_univ ▸ Finset.mem_univ e
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact ⟨i, rfl⟩
  have hsum : f (cycle6Edges 0) + f (cycle6Edges 1) + f (cycle6Edges 2) +
      f (cycle6Edges 3) + f (cycle6Edges 4) + f (cycle6Edges 5) = 36 := by
    have hsum_e : ∑ e : (cycleGraph 6).edgeSet, f e = ∑ i : Fin 6, f (cycle6Edges i) := by
      conv_lhs => rw [cycle6Edges_univ]
      rw [Finset.sum_image (fun a _ b _ h ↦ cycle6Edges_injective h)]
    have hsum_n : ∑ e : (cycleGraph 6).edgeSet, f e = ∑ n ∈ oddFinset 6, n := by
      rw [← himg_eq, Finset.sum_image (fun a _ b _ h ↦ hinj_f h)]
    have hoddsum : ∑ n ∈ oddFinset 6, n = 36 := by decide
    have hfin6 : ∑ i : Fin 6, f (cycle6Edges i) =
        f (cycle6Edges 0) + f (cycle6Edges 1) + f (cycle6Edges 2) +
          f (cycle6Edges 3) + f (cycle6Edges 4) + f (cycle6Edges 5) := by
      simp [Fin.sum_univ_six, add_assoc]
    omega
  exact ⟨hmem, hbij, hsurj, hsum⟩

private lemma cycle6_setOrdered_alt_diff {X Y : Set (Fin 6)}
    (hb : IsBipartitePartition (cycleGraph 6) X Y) {v : Fin 6 → ℕ}
    (hso : IsSetOrdered X Y v) :
    Int.natAbs ((v 0 : ℤ) - v 1) + Int.natAbs ((v 2 : ℤ) - v 3) +
        Int.natAbs ((v 4 : ℤ) - v 5) =
      Int.natAbs ((v 1 : ℤ) - v 2) + Int.natAbs ((v 3 : ℤ) - v 4) +
        Int.natAbs ((v 5 : ℤ) - v 0) := by
  rcases hb.eq_or_swap_of_connected connected_cycle6 isBipartitePartition_cycle6 with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h01 : v 0 < v 1 := hso 0 (by simp [cycle6X]) 1 (by simp [cycle6Y])
    have h21 : v 2 < v 1 := hso 2 (by simp [cycle6X]) 1 (by simp [cycle6Y])
    have h23 : v 2 < v 3 := hso 2 (by simp [cycle6X]) 3 (by simp [cycle6Y])
    have h43 : v 4 < v 3 := hso 4 (by simp [cycle6X]) 3 (by simp [cycle6Y])
    have h45 : v 4 < v 5 := hso 4 (by simp [cycle6X]) 5 (by simp [cycle6Y])
    have h05 : v 0 < v 5 := hso 0 (by simp [cycle6X]) 5 (by simp [cycle6Y])
    omega
  · have h10 : v 1 < v 0 := hso 1 (by simp [cycle6Y]) 0 (by simp [cycle6X])
    have h12 : v 1 < v 2 := hso 1 (by simp [cycle6Y]) 2 (by simp [cycle6X])
    have h32 : v 3 < v 2 := hso 3 (by simp [cycle6Y]) 2 (by simp [cycle6X])
    have h34 : v 3 < v 4 := hso 3 (by simp [cycle6Y]) 4 (by simp [cycle6X])
    have h54 : v 5 < v 4 := hso 5 (by simp [cycle6Y]) 4 (by simp [cycle6X])
    have h50 : v 5 < v 0 := hso 5 (by simp [cycle6Y]) 0 (by simp [cycle6X])
    omega

/-- `cycleGraph 6` admits no set-ordered odd-graceful labeling for any bipartition `(X, Y)`. -/
theorem cycleGraph_six_not_setOrderedOddGraceful :
    ¬ ∃ X Y θ, IsSetOrderedOddGracefulLabeling (cycleGraph 6) X Y θ := by
  rintro ⟨X, Y, θ, hb, ⟨_, _, _, hr⟩, hso⟩
  rw [ncard_edgeSet_cycle6] at hr
  obtain ⟨hmem, _, _, hsum⟩ := cycle6_edgeRange_props (edgeDiffLabeling (cycleGraph 6) θ) hr
  have halt := cycle6_setOrdered_alt_diff hb hso
  have he0 : edgeDiffLabeling (cycleGraph 6) θ (cycle6Edges 0) =
      Int.natAbs ((θ 0 : ℤ) - θ 1) := rfl
  have he1 : edgeDiffLabeling (cycleGraph 6) θ (cycle6Edges 1) =
      Int.natAbs ((θ 1 : ℤ) - θ 2) := rfl
  have he2 : edgeDiffLabeling (cycleGraph 6) θ (cycle6Edges 2) =
      Int.natAbs ((θ 2 : ℤ) - θ 3) := rfl
  have he3 : edgeDiffLabeling (cycleGraph 6) θ (cycle6Edges 3) =
      Int.natAbs ((θ 3 : ℤ) - θ 4) := rfl
  have he4 : edgeDiffLabeling (cycleGraph 6) θ (cycle6Edges 4) =
      Int.natAbs ((θ 4 : ℤ) - θ 5) := rfl
  have he5 : edgeDiffLabeling (cycleGraph 6) θ (cycle6Edges 5) =
      Int.natAbs ((θ 5 : ℤ) - θ 0) := rfl
  obtain ⟨⟨a0, ha0⟩, _⟩ := hmem 0
  obtain ⟨⟨a2, ha2⟩, _⟩ := hmem 2
  obtain ⟨⟨a4, ha4⟩, _⟩ := hmem 4
  omega

/-- `cycleGraph 6` admits no odd-edge edge-magic total specification (and hence no set-ordered
odd-edge edge-magic total labeling). -/
theorem cycleGraph_six_not_oddEdgeMagicSpec :
    ¬ ∃ f k, IsOddEdgeWMagicTotalSpec .edgeMagic (cycleGraph 6) f k := by
  rintro ⟨f, k, _, hr, hmag⟩
  rw [ncard_edgeSet_cycle6] at hr
  obtain ⟨hmem, _, _, hsum⟩ := cycle6_edgeRange_props f.edge hr
  have h0 : f.vertex 0 + f.edge (cycle6Edges 0) + f.vertex 1 = k :=
    (hmag 0 1 (by decide)).2
  have h1 : f.vertex 1 + f.edge (cycle6Edges 1) + f.vertex 2 = k :=
    (hmag 1 2 (by decide)).2
  have h2 : f.vertex 2 + f.edge (cycle6Edges 2) + f.vertex 3 = k :=
    (hmag 2 3 (by decide)).2
  have h3 : f.vertex 3 + f.edge (cycle6Edges 3) + f.vertex 4 = k :=
    (hmag 3 4 (by decide)).2
  have h4 : f.vertex 4 + f.edge (cycle6Edges 4) + f.vertex 5 = k :=
    (hmag 4 5 (by decide)).2
  have h5 : f.vertex 5 + f.edge (cycle6Edges 5) + f.vertex 0 = k :=
    (hmag 5 0 (by decide)).2
  obtain ⟨⟨a0, ha0⟩, _⟩ := hmem 0
  obtain ⟨⟨a2, ha2⟩, _⟩ := hmem 2
  obtain ⟨⟨a4, ha4⟩, _⟩ := hmem 4
  omega

/-- `cycleGraph 6` admits no set-ordered odd-edge edge-magic total labeling. -/
theorem cycleGraph_six_not_setOrderedEdgeMagic :
    ¬ ∃ X Y f k, IsSetOrderedOddEdgeWMagicTotalLabeling .edgeMagic (cycleGraph 6) X Y f k := by
  rintro ⟨X, Y, f, k, ⟨_, hspec, _⟩, _⟩
  exact cycleGraph_six_not_oddEdgeMagicSpec ⟨f, k, hspec⟩

/-- `cycleGraph 6` admits no set-ordered odd-edge edge-difference total labeling. -/
theorem cycleGraph_six_not_setOrderedEdgeDifference :
    ¬ ∃ X Y f k,
      IsSetOrderedOddEdgeWMagicTotalLabeling .edgeDifference (cycleGraph 6) X Y f k := by
  rintro ⟨X, Y, f, k, ⟨hb, ⟨_, hr, hmag⟩, hso⟩, _⟩
  rw [ncard_edgeSet_cycle6] at hr
  obtain ⟨hmem, _, _, hsum⟩ := cycle6_edgeRange_props f.edge hr
  have halt := cycle6_setOrdered_alt_diff hb hso
  have h0 : f.edge (cycle6Edges 0) + Int.natAbs ((f.vertex 0 : ℤ) - f.vertex 1) = k :=
    (hmag 0 1 (by decide)).2
  have h1 : f.edge (cycle6Edges 1) + Int.natAbs ((f.vertex 1 : ℤ) - f.vertex 2) = k :=
    (hmag 1 2 (by decide)).2
  have h2 : f.edge (cycle6Edges 2) + Int.natAbs ((f.vertex 2 : ℤ) - f.vertex 3) = k :=
    (hmag 2 3 (by decide)).2
  have h3 : f.edge (cycle6Edges 3) + Int.natAbs ((f.vertex 3 : ℤ) - f.vertex 4) = k :=
    (hmag 3 4 (by decide)).2
  have h4 : f.edge (cycle6Edges 4) + Int.natAbs ((f.vertex 4 : ℤ) - f.vertex 5) = k :=
    (hmag 4 5 (by decide)).2
  have h5 : f.edge (cycle6Edges 5) + Int.natAbs ((f.vertex 5 : ℤ) - f.vertex 0) = k :=
    (hmag 5 0 (by decide)).2
  obtain ⟨⟨a0, ha0⟩, _⟩ := hmem 0
  obtain ⟨⟨a2, ha2⟩, _⟩ := hmem 2
  obtain ⟨⟨a4, ha4⟩, _⟩ := hmem 4
  omega

private lemma even_vertex_values_cycle6 (v : Fin 6 → ℕ)
    (hinj : Function.Injective v) (hbnd : ∀ i : Fin 6, v i < 12)
    (heven : ∀ i : Fin 6, v i % 2 = 0)
    (hord : (∀ x ∈ cycle6X, ∀ y ∈ cycle6Y, v x < v y) ∨
      (∀ y ∈ cycle6Y, ∀ x ∈ cycle6X, v y < v x)) :
    ∀ u w : Fin 6, (cycleGraph 6).Adj u w → 6 ≤ v u + v w ∧ v u + v w ≤ 14 ∧
      (v u + v w = 6 → (v u = 0 ∧ v w = 6) ∨ (v u = 6 ∧ v w = 0)) := by
  have hbox : ∀ (A B : Finset (Fin 6)), A.card = 3 → B.card = 3 →
      (∀ a ∈ A, ∀ b ∈ B, v a < v b) →
      (∀ a ∈ A, v a ≤ 4) ∧ (∀ b ∈ B, 6 ≤ v b) := by
    intro A B hA hB hAB
    have hlow : ∀ a ∈ A, v a ≤ 4 := by
      intro a ha
      by_contra hge
      have ha6 : 6 ≤ v a := by have := heven a; omega
      have hsub : B.image v ⊆ {8, 10} := by
        intro n hn
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hn
        have := hAB a ha b hb
        have := hbnd b
        have := heven b
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hc : (B.image v).card ≤ 2 := (Finset.card_le_card hsub).trans (by decide)
      rw [Finset.card_image_of_injective _ hinj, hB] at hc
      omega
    have hhigh : ∀ b ∈ B, 6 ≤ v b := by
      intro b hb
      by_contra hlt
      have hb4 : v b ≤ 4 := by have := heven b; omega
      have hsub : A.image v ⊆ {0, 2} := by
        intro n hn
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
        have := hAB a ha b hb
        have := heven a
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hc : (A.image v).card ≤ 2 := (Finset.card_le_card hsub).trans (by decide)
      rw [Finset.card_image_of_injective _ hinj, hA] at hc
      omega
    exact ⟨hlow, hhigh⟩
  have hXY : ((∀ x ∈ cycle6X, v x ≤ 4) ∧ (∀ y ∈ cycle6Y, 6 ≤ v y)) ∨
      ((∀ y ∈ cycle6Y, v y ≤ 4) ∧ (∀ x ∈ cycle6X, 6 ≤ v x)) := by
    let AX : Finset (Fin 6) := {0, 2, 4}
    let AY : Finset (Fin 6) := {1, 3, 5}
    have hAX : AX.card = 3 := by decide
    have hAY : AY.card = 3 := by decide
    rcases hord with h1 | h2
    · left
      have h := hbox AX AY hAX hAY
        (fun a ha b hb ↦ h1 a (by fin_cases a <;> simp_all [AX, cycle6X])
          b (by fin_cases b <;> simp_all [AY, cycle6Y]))
      exact ⟨fun x hx ↦ h.1 x (by fin_cases x <;> simp_all [AX, cycle6X]),
        fun y hy ↦ h.2 y (by fin_cases y <;> simp_all [AY, cycle6Y])⟩
    · right
      have h := hbox AY AX hAY hAX
        (fun b hb a ha ↦ h2 b (by fin_cases b <;> simp_all [AY, cycle6Y])
          a (by fin_cases a <;> simp_all [AX, cycle6X]))
      exact ⟨fun y hy ↦ h.1 y (by fin_cases y <;> simp_all [AY, cycle6Y]),
        fun x hx ↦ h.2 x (by fin_cases x <;> simp_all [AX, cycle6X])⟩
  intro u w huw
  have hbip : (u ∈ cycle6X ∧ w ∈ cycle6Y) ∨ (u ∈ cycle6Y ∧ w ∈ cycle6X) :=
    isBipartitePartition_cycle6.bipartite.mem_of_adj huw
  have hu_bnd := hbnd u
  have hw_bnd := hbnd w
  have hu_ev := heven u
  have hw_ev := heven w
  rcases hXY with ⟨hx4, hy6⟩ | ⟨hy4, hx6⟩ <;> rcases hbip with ⟨hu, hw⟩ | ⟨hu, hw⟩
  · have := hx4 u hu; have := hy6 w hw; omega
  · have := hy6 u hu; have := hx4 w hw; omega
  · have := hx6 u hu; have := hy4 w hw; omega
  · have := hy4 u hu; have := hx6 w hw; omega

private lemma odd_vertex_values_cycle6 (v : Fin 6 → ℕ)
    (hinj : Function.Injective v) (hbnd : ∀ i : Fin 6, v i < 12)
    (hodd : ∀ i : Fin 6, v i % 2 = 1)
    (hord : (∀ x ∈ cycle6X, ∀ y ∈ cycle6Y, v x < v y) ∨
      (∀ y ∈ cycle6Y, ∀ x ∈ cycle6X, v y < v x)) :
    ∀ u w : Fin 6, (cycleGraph 6).Adj u w → 8 ≤ v u + v w ∧ v u + v w ≤ 16 := by
  have hbox : ∀ (A B : Finset (Fin 6)), A.card = 3 → B.card = 3 →
      (∀ a ∈ A, ∀ b ∈ B, v a < v b) →
      (∀ a ∈ A, v a ≤ 5) ∧ (∀ b ∈ B, 7 ≤ v b) := by
    intro A B hA hB hAB
    have hlow : ∀ a ∈ A, v a ≤ 5 := by
      intro a ha
      by_contra hge
      have ha7 : 7 ≤ v a := by have := hodd a; omega
      have hsub : B.image v ⊆ {9, 11} := by
        intro n hn
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hn
        have := hAB a ha b hb
        have := hbnd b
        have := hodd b
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hc : (B.image v).card ≤ 2 := (Finset.card_le_card hsub).trans (by decide)
      rw [Finset.card_image_of_injective _ hinj, hB] at hc
      omega
    have hhigh : ∀ b ∈ B, 7 ≤ v b := by
      intro b hb
      by_contra hlt
      have hb5 : v b ≤ 5 := by have := hodd b; omega
      have hsub : A.image v ⊆ {1, 3} := by
        intro n hn
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
        have := hAB a ha b hb
        have := hodd a
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hc : (A.image v).card ≤ 2 := (Finset.card_le_card hsub).trans (by decide)
      rw [Finset.card_image_of_injective _ hinj, hA] at hc
      omega
    exact ⟨hlow, hhigh⟩
  have hXY : ((∀ x ∈ cycle6X, v x ≤ 5) ∧ (∀ y ∈ cycle6Y, 7 ≤ v y)) ∨
      ((∀ y ∈ cycle6Y, v y ≤ 5) ∧ (∀ x ∈ cycle6X, 7 ≤ v x)) := by
    let AX : Finset (Fin 6) := {0, 2, 4}
    let AY : Finset (Fin 6) := {1, 3, 5}
    have hAX : AX.card = 3 := by decide
    have hAY : AY.card = 3 := by decide
    rcases hord with h1 | h2
    · left
      have h := hbox AX AY hAX hAY
        (fun a ha b hb ↦ h1 a (by fin_cases a <;> simp_all [AX, cycle6X])
          b (by fin_cases b <;> simp_all [AY, cycle6Y]))
      exact ⟨fun x hx ↦ h.1 x (by fin_cases x <;> simp_all [AX, cycle6X]),
        fun y hy ↦ h.2 y (by fin_cases y <;> simp_all [AY, cycle6Y])⟩
    · right
      have h := hbox AY AX hAY hAX
        (fun b hb a ha ↦ h2 b (by fin_cases b <;> simp_all [AY, cycle6Y])
          a (by fin_cases a <;> simp_all [AX, cycle6X]))
      exact ⟨fun y hy ↦ h.1 y (by fin_cases y <;> simp_all [AY, cycle6Y]),
        fun x hx ↦ h.2 x (by fin_cases x <;> simp_all [AX, cycle6X])⟩
  intro u w huw
  have hbip : (u ∈ cycle6X ∧ w ∈ cycle6Y) ∨ (u ∈ cycle6Y ∧ w ∈ cycle6X) :=
    isBipartitePartition_cycle6.bipartite.mem_of_adj huw
  have hu_bnd := hbnd u
  have hw_bnd := hbnd w
  have hu_od := hodd u
  have hw_od := hodd w
  rcases hXY with ⟨hx5, hy7⟩ | ⟨hy5, hx7⟩ <;> rcases hbip with ⟨hu, hw⟩ | ⟨hu, hw⟩
  · have := hx5 u hu; have := hy7 w hw; omega
  · have := hy7 u hu; have := hx5 w hw; omega
  · have := hx7 u hu; have := hy5 w hw; omega
  · have := hy5 u hu; have := hx7 w hw; omega

private lemma cycle6Edges_endpoints (i : Fin 6) :
    ∃ (u w : Fin 6) (hadj : (cycleGraph 6).Adj u w),
      cycle6Edges i = ⟨s(u, w), hadj⟩ := by
  fin_cases i
  · exact ⟨0, 1, by decide, rfl⟩
  · exact ⟨1, 2, by decide, rfl⟩
  · exact ⟨2, 3, by decide, rfl⟩
  · exact ⟨3, 4, by decide, rfl⟩
  · exact ⟨4, 5, by decide, rfl⟩
  · exact ⟨5, 0, by decide, rfl⟩

private lemma abs_sub_sum_eq_signed (a b e k : ℕ)
    (h : Int.natAbs ((a + b : ℤ) - e) = k) :
    ∃ δ : ℤ, (a : ℤ) + b - e = (k : ℤ) - 2 * (k : ℤ) * δ := by
  by_cases hnonneg : 0 ≤ (a : ℤ) + b - e
  · exact ⟨0, by omega⟩
  · exact ⟨1, by omega⟩

private lemma cycle6_even_k_five {sa sb sc k : ℕ}
    (ha1 : 6 ≤ sa) (ha2 : sa ≤ 14) (hma : Int.natAbs ((sa : ℤ) - 1) = k)
    (hb1 : 6 ≤ sb) (hb2 : sb ≤ 14) (hmb : Int.natAbs ((sb : ℤ) - 11) = k)
    (hc1 : 6 ≤ sc) (hc2 : sc ≤ 14) (hmc : Int.natAbs ((sc : ℤ) - 9) = k) :
    k = 5 ∧ sa = 6 ∧ sb = 6 := by
  omega

private lemma cycle6_odd_absurd {sa sb sc k : ℕ}
    (ha1 : 8 ≤ sa) (ha2 : sa ≤ 16) (hma : Int.natAbs ((sa : ℤ) - 1) = k)
    (hb1 : 8 ≤ sb) (hb2 : sb ≤ 16) (hmb : Int.natAbs ((sb : ℤ) - 11) = k)
    (hc1 : 8 ≤ sc) (hc2 : sc ≤ 16) (hmc : Int.natAbs ((sc : ℤ) - 9) = k) : False := by
  omega

private lemma cycle6_parity_chain {v : Fin 6 → ℕ} {e0 e1 e2 e3 e4 k : ℕ}
    (hk : Odd k) (he0 : Odd e0) (he1 : Odd e1) (he2 : Odd e2) (he3 : Odd e3) (he4 : Odd e4)
    (h0 : Int.natAbs ((v 0 + v 1 : ℤ) - e0) = k)
    (h1 : Int.natAbs ((v 1 + v 2 : ℤ) - e1) = k)
    (h2 : Int.natAbs ((v 2 + v 3 : ℤ) - e2) = k)
    (h3 : Int.natAbs ((v 3 + v 4 : ℤ) - e3) = k)
    (h4 : Int.natAbs ((v 4 + v 5 : ℤ) - e4) = k) :
    ∀ i : Fin 6, v i % 2 = v 0 % 2 := by
  obtain ⟨mk, rfl⟩ := hk
  obtain ⟨m0, rfl⟩ := he0
  obtain ⟨m1, rfl⟩ := he1
  obtain ⟨m2, rfl⟩ := he2
  obtain ⟨m3, rfl⟩ := he3
  obtain ⟨m4, rfl⟩ := he4
  have h01 : v 1 % 2 = v 0 % 2 := by omega
  have h12 : v 2 % 2 = v 1 % 2 := by omega
  have h23 : v 3 % 2 = v 2 % 2 := by omega
  have h34 : v 4 % 2 = v 3 % 2 := by omega
  have h45 : v 5 % 2 = v 4 % 2 := by omega
  intro i
  fin_cases i
  · rfl
  · exact h01
  · exact h12.trans h01
  · exact h23.trans (h12.trans h01)
  · exact h34.trans (h23.trans (h12.trans h01))
  · exact h45.trans (h34.trans (h23.trans (h12.trans h01)))

/-- `cycleGraph 6` admits no set-ordered odd-edge felicitous-difference total labeling. -/
theorem cycleGraph_six_not_setOrderedFelicitousDifference :
    ¬ ∃ X Y f k,
      IsSetOrderedOddEdgeWMagicTotalLabeling .felicitousDifference (cycleGraph 6) X Y f k := by
  rintro ⟨X, Y, f, k, ⟨hb, ⟨hbnd, hr, hmag⟩, hso⟩, hinj⟩
  rw [ncard_edgeSet_cycle6] at hr hbnd
  have hbnd' : ∀ i : Fin 6, f.vertex i < 12 := fun i ↦ by simpa using hbnd i
  obtain ⟨hmem, _, hsurj, hsum⟩ := cycle6_edgeRange_props f.edge hr
  have h0 : Int.natAbs ((f.vertex 0 + f.vertex 1 : ℤ) - f.edge (cycle6Edges 0)) = k :=
    hmag 0 1 (by decide)
  have h1 : Int.natAbs ((f.vertex 1 + f.vertex 2 : ℤ) - f.edge (cycle6Edges 1)) = k :=
    hmag 1 2 (by decide)
  have h2 : Int.natAbs ((f.vertex 2 + f.vertex 3 : ℤ) - f.edge (cycle6Edges 2)) = k :=
    hmag 2 3 (by decide)
  have h3 : Int.natAbs ((f.vertex 3 + f.vertex 4 : ℤ) - f.edge (cycle6Edges 3)) = k :=
    hmag 3 4 (by decide)
  have h4 : Int.natAbs ((f.vertex 4 + f.vertex 5 : ℤ) - f.edge (cycle6Edges 4)) = k :=
    hmag 4 5 (by decide)
  have h5 : Int.natAbs ((f.vertex 5 + f.vertex 0 : ℤ) - f.edge (cycle6Edges 5)) = k :=
    hmag 5 0 (by decide)
  have hk_odd : Odd k := by
    obtain ⟨δ0, hδ0⟩ := abs_sub_sum_eq_signed _ _ _ k h0
    obtain ⟨δ1, hδ1⟩ := abs_sub_sum_eq_signed _ _ _ k h1
    obtain ⟨δ2, hδ2⟩ := abs_sub_sum_eq_signed _ _ _ k h2
    obtain ⟨δ3, hδ3⟩ := abs_sub_sum_eq_signed _ _ _ k h3
    obtain ⟨δ4, hδ4⟩ := abs_sub_sum_eq_signed _ _ _ k h4
    obtain ⟨δ5, hδ5⟩ := abs_sub_sum_eq_signed _ _ _ k h5
    obtain ⟨m0, hm0⟩ := (hmem 0).1
    obtain ⟨m2, hm2⟩ := (hmem 2).1
    obtain ⟨m4, hm4⟩ := (hmem 4).1
    have hmul : (k : ℤ) * (δ0 + δ2 + δ4 - δ1 - δ3 - δ5) =
        (f.edge (cycle6Edges 0) + f.edge (cycle6Edges 2) + f.edge (cycle6Edges 4) : ℤ) - 18 := by
      have hbal : ((f.vertex 0 : ℤ) + f.vertex 1 - f.edge (cycle6Edges 0)) +
          ((f.vertex 2 : ℤ) + f.vertex 3 - f.edge (cycle6Edges 2)) +
          ((f.vertex 4 : ℤ) + f.vertex 5 - f.edge (cycle6Edges 4)) -
          (((f.vertex 1 : ℤ) + f.vertex 2 - f.edge (cycle6Edges 1)) +
          ((f.vertex 3 : ℤ) + f.vertex 4 - f.edge (cycle6Edges 3)) +
          ((f.vertex 5 : ℤ) + f.vertex 0 - f.edge (cycle6Edges 5))) =
          (f.edge (cycle6Edges 1) + f.edge (cycle6Edges 3) + f.edge (cycle6Edges 5) : ℤ) -
          (f.edge (cycle6Edges 0) + f.edge (cycle6Edges 2) + f.edge (cycle6Edges 4) : ℤ) := by
        omega
      rw [hδ0, hδ1, hδ2, hδ3, hδ4, hδ5] at hbal
      have hsumZ : (f.edge (cycle6Edges 0) + f.edge (cycle6Edges 1) + f.edge (cycle6Edges 2) +
          f.edge (cycle6Edges 3) + f.edge (cycle6Edges 4) + f.edge (cycle6Edges 5) : ℤ) = 36 := by
        exact_mod_cast hsum
      linarith
    by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    obtain ⟨m, hm⟩ := hnot
    have heven_lhs : (k : ℤ) * (δ0 + δ2 + δ4 - δ1 - δ3 - δ5) =
        2 * ((m : ℤ) * (δ0 + δ2 + δ4 - δ1 - δ3 - δ5)) := by
      rw [hm]; push_cast; ring
    rw [heven_lhs] at hmul
    omega
  have hpar := cycle6_parity_chain hk_odd (hmem 0).1 (hmem 1).1 (hmem 2).1
    (hmem 3).1 (hmem 4).1 h0 h1 h2 h3 h4
  have hord : (∀ x ∈ cycle6X, ∀ y ∈ cycle6Y, f.vertex x < f.vertex y) ∨
      (∀ y ∈ cycle6Y, ∀ x ∈ cycle6X, f.vertex y < f.vertex x) := by
    rcases hb.eq_or_swap_of_connected connected_cycle6 isBipartitePartition_cycle6 with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hso
    · exact Or.inr fun y hy x hx ↦ hso y hy x hx
  have hedge_sum : ∀ i : Fin 6, ∃ (u w : Fin 6) (hadj : (cycleGraph 6).Adj u w),
      cycle6Edges i = ⟨s(u, w), hadj⟩ ∧
      Int.natAbs ((f.vertex u + f.vertex w : ℤ) - f.edge (cycle6Edges i)) = k := fun i ↦ by
    obtain ⟨u, w, hadj, heq⟩ := cycle6Edges_endpoints i
    refine ⟨u, w, hadj, heq, ?_⟩
    have hm := hmag u w hadj
    change Int.natAbs ((f.vertex u + f.vertex w : ℤ) - f.edge ⟨s(u, w), hadj⟩) = k at hm
    simpa [heq] using hm
  obtain ⟨ia, hia⟩ := hsurj 1 ⟨⟨0, rfl⟩, by decide⟩
  obtain ⟨ib, hib⟩ := hsurj 11 ⟨⟨5, rfl⟩, by decide⟩
  obtain ⟨ic, hic⟩ := hsurj 9 ⟨⟨4, rfl⟩, by decide⟩
  obtain ⟨ua, wa, hadja, hea, hma⟩ := hedge_sum ia
  obtain ⟨ub, wb, hadjb, heb, hmb⟩ := hedge_sum ib
  obtain ⟨uc, wc, hadjc, _, hmc⟩ := hedge_sum ic
  rw [hia] at hma
  rw [hib] at hmb
  rw [hic] at hmc
  by_cases hp0 : f.vertex 0 % 2 = 0
  · have hev : ∀ i : Fin 6, f.vertex i % 2 = 0 := fun i ↦ (hpar i).trans hp0
    have h614 := even_vertex_values_cycle6 f.vertex hinj hbnd' hev hord
    have ha_b := h614 ua wa hadja
    have hb_b := h614 ub wb hadjb
    have hc_b := h614 uc wc hadjc
    obtain ⟨_, hsa6, hsb6⟩ := cycle6_even_k_five ha_b.1 ha_b.2.1 (by exact_mod_cast hma)
      hb_b.1 hb_b.2.1 (by exact_mod_cast hmb) hc_b.1 hc_b.2.1 (by exact_mod_cast hmc)
    have hne_i : ia ≠ ib := fun heq ↦ by rw [heq, hib] at hia; omega
    have hne_e : cycle6Edges ia ≠ cycle6Edges ib :=
      fun heq ↦ hne_i (cycle6Edges_injective heq)
    obtain ⟨hua, hwa⟩ | ⟨hua, hwa⟩ := ha_b.2.2 hsa6 <;>
    obtain ⟨hub, hwb⟩ | ⟨hub, hwb⟩ := hb_b.2.2 hsb6
    · obtain rfl : ua = ub := hinj (hua.trans hub.symm)
      obtain rfl : wa = wb := hinj (hwa.trans hwb.symm)
      exact hne_e (hea.trans heb.symm)
    · obtain rfl : ua = wb := hinj (hua.trans hwb.symm)
      obtain rfl : wa = ub := hinj (hwa.trans hub.symm)
      exact hne_e (hea.trans (Subtype.ext (Sym2.eq_swap.trans (congrArg Subtype.val heb.symm))))
    · obtain rfl : ua = wb := hinj (hua.trans hwb.symm)
      obtain rfl : wa = ub := hinj (hwa.trans hub.symm)
      exact hne_e (hea.trans (Subtype.ext (Sym2.eq_swap.trans (congrArg Subtype.val heb.symm))))
    · obtain rfl : ua = ub := hinj (hua.trans hub.symm)
      obtain rfl : wa = wb := hinj (hwa.trans hwb.symm)
      exact hne_e (hea.trans heb.symm)
  · have hod : ∀ i : Fin 6, f.vertex i % 2 = 1 := fun i ↦ by
      have := hpar i; omega
    have h816 := odd_vertex_values_cycle6 f.vertex hinj hbnd' hod hord
    have ha_b := h816 ua wa hadja
    have hb_b := h816 ub wb hadjb
    have hc_b := h816 uc wc hadjc
    exact cycle6_odd_absurd ha_b.1 ha_b.2 (by exact_mod_cast hma)
      hb_b.1 hb_b.2 (by exact_mod_cast hmb) hc_b.1 hc_b.2 (by exact_mod_cast hmc)

/-- Combined counterexample on `cycleGraph 6`: `cycleGraph 6` is connected and bipartite and
admits a set-ordered odd-edge graceful-difference total labeling, yet admits no set-ordered
odd-graceful, edge-magic, edge-difference, or felicitous-difference total labeling. -/
theorem thmc_five_equivalent_counterexample_cycleGraph_six :
    (cycleGraph 6).Connected ∧
      (∃ X Y f k, IsSetOrderedOddEdgeWMagicTotalLabeling .gracefulDifference
        (cycleGraph 6) X Y f k) ∧
      (¬ ∃ X Y θ, IsSetOrderedOddGracefulLabeling (cycleGraph 6) X Y θ) ∧
      (¬ ∃ X Y f k, IsSetOrderedOddEdgeWMagicTotalLabeling .edgeMagic
        (cycleGraph 6) X Y f k) ∧
      (¬ ∃ X Y f k, IsSetOrderedOddEdgeWMagicTotalLabeling .edgeDifference
        (cycleGraph 6) X Y f k) ∧
      (¬ ∃ X Y f k, IsSetOrderedOddEdgeWMagicTotalLabeling .felicitousDifference
        (cycleGraph 6) X Y f k) :=
  ⟨connected_cycle6,
    ⟨cycle6X, cycle6Y, cycle6GracefulDiffColoring, 1,
      cycleGraph_six_setOrderedOddEdgeGracefulDiffLabeling⟩,
    cycleGraph_six_not_setOrderedOddGraceful,
    cycleGraph_six_not_setOrderedEdgeMagic,
    cycleGraph_six_not_setOrderedEdgeDifference,
    cycleGraph_six_not_setOrderedFelicitousDifference⟩

end CycleSixCounterexample

/-! ### 2. Counterexample to `them:twin-w-type-total-colorings` on `pathGraph 4` -/

section TwinCounterexample

/-- Canonical first bipartite class `{0, 2}` of `pathGraph 4`. -/
def path4X : Set (Fin 4) := {0, 2}

/-- Canonical second bipartite class `{1, 3}` of `pathGraph 4`. -/
def path4Y : Set (Fin 4) := {1, 3}

/-- `pathGraph 4` is connected. -/
theorem connected_path4 : (pathGraph 4).Connected :=
  (isTree_pathGraph.mpr (by decide : (4 : ℕ) ≠ 0)).connected

/-- `(path4X, path4Y)` is a full vertex bipartition of `pathGraph 4`. -/
theorem isBipartitePartition_path4 :
    IsBipartitePartition (pathGraph 4) path4X path4Y where
  bipartite :=
    { disjoint := Set.disjoint_left.mpr fun x hx hy ↦ by
        fin_cases x <;> simp_all [path4X, path4Y]
      mem_of_adj := fun u v huv ↦ by
        rw [pathGraph_adj] at huv
        fin_cases u <;> fin_cases v <;>
          first | exact absurd huv (by decide) | simp [path4X, path4Y] }
  union_univ := by
    ext v; fin_cases v <;> simp [path4X, path4Y]

/-- `pathGraph 4` has `3` edges. -/
theorem ncard_edgeSet_path4 : (pathGraph 4).edgeSet.ncard = 3 := by
  rw [edgeSet_ncard_eq_card_edgeFinset]
  have h := (isTree_pathGraph.mpr (by decide : (4 : ℕ) ≠ 0)).card_edgeFinset
  simpa using h

/-- Edge label lookup table on `pathGraph 4` assigning `0~1 ↦ 1`, `1~2 ↦ 5`, `2~3 ↦ 3`. -/
def path4TwinEdgeVal (u v : Fin 4) : ℕ :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 1
  else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 5
  else 3

lemma path4TwinEdgeVal_symm (u v : Fin 4) (_ : (pathGraph 4).Adj u v) :
    path4TwinEdgeVal v u = path4TwinEdgeVal u v := by
  fin_cases u <;> fin_cases v <;> rfl

/-- Non-set-ordered odd-edge graceful-difference total coloring on `pathGraph 4` (`0-1-2-3`)
with vertex colors `![2, 5, 2, 1]`, edge colors `1, 5, 3`, and magic constant `2`. -/
def path4TwinCounter : TotalColoring (pathGraph 4) :=
  TotalColoring.mk' ![2, 5, 2, 1] (fun u v _ ↦ path4TwinEdgeVal u v) path4TwinEdgeVal_symm

/-- `path4TwinCounter` is an odd-edge graceful-difference total coloring of `pathGraph 4` with
constant `2`. -/
theorem pathGraph_four_oddEdgeGracefulDiffColoring :
    IsOddEdgeWMagicTotalColoring .gracefulDifference (pathGraph 4) path4TwinCounter 2 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro v
    rw [ncard_edgeSet_path4]
    fin_cases v <;> decide
  · rw [ncard_edgeSet_path4]
    ext n
    simp only [mem_oddInterval_iff]
    constructor
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.inductionOn with | _ u v =>
      have hadj : (pathGraph 4).Adj u v := by simpa using he
      change path4TwinCounter.edgeVal u v hadj ∈ oddInterval 3
      rw [path4TwinCounter, TotalColoring.mk'_edgeVal, mem_oddInterval_iff]
      rw [pathGraph_adj] at hadj
      fin_cases u <;> fin_cases v <;>
        first | exact absurd hadj (by decide) | decide
    · rintro ⟨⟨k, rfl⟩, hlt⟩
      have hk : k < 3 := by omega
      interval_cases k
      · exact ⟨⟨s(0, 1), by decide⟩, by
          change path4TwinCounter.edgeVal 0 1 (by decide) = 1
          simp [path4TwinCounter, path4TwinEdgeVal]⟩
      · exact ⟨⟨s(2, 3), by decide⟩, by
          change path4TwinCounter.edgeVal 2 3 (by decide) = 3
          simp [path4TwinCounter, path4TwinEdgeVal]⟩
      · exact ⟨⟨s(1, 2), by decide⟩, by
          change path4TwinCounter.edgeVal 1 2 (by decide) = 5
          simp [path4TwinCounter, path4TwinEdgeVal]⟩
  · intro u v huv
    simp only [path4TwinCounter, TotalColoring.mk'_vertex, TotalColoring.mk'_edgeVal,
      wMagicEq_gracefulDifference]
    rw [pathGraph_adj] at huv
    fin_cases u <;> fin_cases v <;>
      first | exact absurd huv (by decide) | decide
  · intro h
    have h02 : (0 : Fin 4) = 2 := h rfl
    simp at h02

/-- `path4TwinCounter` is not set-ordered with respect to any bipartition `(X, Y)` of
`pathGraph 4`. -/
theorem pathGraph_four_twinCounter_not_setOrdered (X Y : Set (Fin 4))
    (hb : IsBipartitePartition (pathGraph 4) X Y) :
    ¬ IsSetOrdered X Y path4TwinCounter.vertex := by
  intro hso
  rcases hb.eq_or_swap_of_connected connected_path4 isBipartitePartition_path4 with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hlt := hso 0 (by simp [path4X]) 3 (by simp [path4Y])
    simp [path4TwinCounter] at hlt
  · have hlt := hso 1 (by simp [path4Y]) 0 (by simp [path4X])
    simp [path4TwinCounter] at hlt

/-- Consequently, `path4TwinCounter` cannot form the first component of any twin set-ordered
odd-edge graceful-difference total coloring `(f*, g*)`. -/
theorem pathGraph_four_twinCounter_not_twinSetOrdered (perfect : Bool)
    (XG YG : Set (Fin 4)) {W : Type*} (H : SimpleGraph W)
    (XH YH : Set W) (F' : TotalColoring H) (c : ℕ) :
    ¬ IsTwinOddEdgeWMagicTotalColoring true perfect .gracefulDifference
      (pathGraph 4) XG YG path4TwinCounter 2 H XH YH F' c := by
  rintro ⟨⟨_, _, hF, _⟩, _⟩
  exact pathGraph_four_twinCounter_not_setOrdered XG YG hF.1 hF.2.2

/-- Moreover, the shifted coloring `w ↦ f*(w) + 1` is also not set-ordered on `pathGraph 4`
under any bipartition. -/
theorem pathGraph_four_twinCounter_shift_not_setOrdered (X Y : Set (Fin 4))
    (hb : IsBipartitePartition (pathGraph 4) X Y) :
    ¬ IsSetOrdered X Y (fun v ↦ path4TwinCounter.vertex v + 1) := by
  intro hso
  rcases hb.eq_or_swap_of_connected connected_path4 isBipartitePartition_path4 with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hlt := hso 0 (by simp [path4X]) 3 (by simp [path4Y])
    simp [path4TwinCounter] at hlt
  · have hlt := hso 1 (by simp [path4Y]) 0 (by simp [path4X])
    simp [path4TwinCounter] at hlt

end TwinCounterexample

/-! ### 3. Counterexample to `(3) → (0)–(2)` in `thmc:5-equivalent-therems` on `C₆ ∨ C₄` -/

section C6OrC4Counterexample

/-- Boolean adjacency predicate for the `9`-vertex graph `C₆ ∨ C₄`. -/
def c6OrC4EdgeBool : Fin 9 → Fin 9 → Bool
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 | 3, 4 | 4, 3 | 4, 5 | 5, 4
  | 5, 0 | 0, 5 | 0, 6 | 6, 0 | 6, 7 | 7, 6 | 7, 8 | 8, 7 | 8, 0 | 0, 8 => true
  | _, _ => false

/-- The `9`-vertex, `10`-edge Eulerian connected bipartite graph `C₆ ∨ C₄` formed as the
one-point union of `C₆` (`0-1-2-3-4-5-0`) and `C₄` (`0-6-7-8-0`) at vertex `0`. -/
def c6OrC4Graph : SimpleGraph (Fin 9) where
  Adj u v := c6OrC4EdgeBool u v = true
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all [c6OrC4EdgeBool]⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all [c6OrC4EdgeBool]⟩

/-- Scoped decidable adjacency for `c6OrC4Graph`. -/
scoped instance instDecidableRelC6OrC4Adj : DecidableRel c6OrC4Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (c6OrC4EdgeBool u v = true))

/-- First bipartite class `{0, 2, 4, 7}` of `c6OrC4Graph`. -/
def c6OrC4X : Set (Fin 9) := {0, 2, 4, 7}

/-- Second bipartite class `{1, 3, 5, 6, 8}` of `c6OrC4Graph`. -/
def c6OrC4Y : Set (Fin 9) := {1, 3, 5, 6, 8}

/-- `c6OrC4Graph` is connected. -/
theorem connected_c6OrC4Graph : c6OrC4Graph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h01 : c6OrC4Graph.Adj 0 1 := by decide
  have h12 : c6OrC4Graph.Adj 1 2 := by decide
  have h23 : c6OrC4Graph.Adj 2 3 := by decide
  have h45 : c6OrC4Graph.Adj 4 5 := by decide
  have h50 : c6OrC4Graph.Adj 5 0 := by decide
  have h06 : c6OrC4Graph.Adj 0 6 := by decide
  have h67 : c6OrC4Graph.Adj 6 7 := by decide
  have h80 : c6OrC4Graph.Adj 8 0 := by decide
  have h0 : ∀ w : Fin 9, c6OrC4Graph.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact Reachable.refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.reachable.trans (h12.reachable.trans h23.reachable)
    · exact h50.symm.reachable.trans h45.symm.reachable
    · exact h50.symm.reachable
    · exact h06.reachable
    · exact h06.reachable.trans h67.reachable
    · exact h80.symm.reachable
  exact (h0 u).symm.trans (h0 v)

/-- `(c6OrC4X, c6OrC4Y)` is a full vertex bipartition of `c6OrC4Graph`. -/
theorem isBipartitePartition_c6OrC4Graph :
    IsBipartitePartition c6OrC4Graph c6OrC4X c6OrC4Y where
  bipartite :=
    { disjoint := Set.disjoint_left.mpr fun x hx hy ↦ by
        fin_cases x <;> simp_all [c6OrC4X, c6OrC4Y]
      mem_of_adj := fun u v huv ↦ by
        fin_cases u <;> fin_cases v <;>
          (try exact absurd huv (by decide)) <;>
          simp [c6OrC4X, c6OrC4Y] }
  union_univ := by
    ext v; fin_cases v <;> simp [c6OrC4X, c6OrC4Y]

private lemma c6OrC4Graph_degree_0 : c6OrC4Graph.degree 0 = 4 := by decide
private lemma c6OrC4Graph_degree_ne0 {v : Fin 9} (hv : v ≠ 0) : c6OrC4Graph.degree v = 2 := by
  fin_cases v <;> first | exact absurd rfl hv | decide

/-- `c6OrC4Graph` has `10` edges. -/
theorem ncard_edgeSet_c6OrC4Graph : c6OrC4Graph.edgeSet.ncard = 10 := by
  rw [edgeSet_ncard_eq_card_edgeFinset]
  have hhand := c6OrC4Graph.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fin 9, c6OrC4Graph.degree v = 20 := by decide
  omega

/-- Explicit enumeration of the `10` edges of `c6OrC4Graph`. -/
private def c6OrC4Edges : Fin 10 → c6OrC4Graph.edgeSet
  | 0 => ⟨s(0, 1), by decide⟩
  | 1 => ⟨s(1, 2), by decide⟩
  | 2 => ⟨s(2, 3), by decide⟩
  | 3 => ⟨s(3, 4), by decide⟩
  | 4 => ⟨s(4, 5), by decide⟩
  | 5 => ⟨s(5, 0), by decide⟩
  | 6 => ⟨s(0, 6), by decide⟩
  | 7 => ⟨s(6, 7), by decide⟩
  | 8 => ⟨s(7, 8), by decide⟩
  | 9 => ⟨s(8, 0), by decide⟩

private lemma c6OrC4Edges_injective : Function.Injective c6OrC4Edges := by
  intro i j h
  have hval : (c6OrC4Edges i).1 = (c6OrC4Edges j).1 := congrArg Subtype.val h
  fin_cases i <;> fin_cases j <;> simp_all [c6OrC4Edges]

private lemma card_edgeSet_c6OrC4Graph : Fintype.card c6OrC4Graph.edgeSet = 10 := by
  rw [← edgeFinset_card, ← edgeSet_ncard_eq_card_edgeFinset, ncard_edgeSet_c6OrC4Graph]

private lemma c6OrC4Edges_univ :
    (Finset.univ : Finset c6OrC4Graph.edgeSet) = Finset.univ.image c6OrC4Edges := by
  classical
  refine (Finset.eq_univ_of_card _ ?_).symm
  rw [Finset.card_image_of_injective _ c6OrC4Edges_injective, Finset.card_univ, Fintype.card_fin,
    card_edgeSet_c6OrC4Graph]

/-- Edge label lookup table for the set-ordered odd-edge felicitous-difference total labeling of
`c6OrC4Graph`. -/
def c6OrC4FelicitousEdgeVal (u v : Fin 9) : ℕ :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 1
  else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 5
  else if (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then 13
  else if (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) then 15
  else if (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) then 17
  else if (u = 5 ∧ v = 0) ∨ (u = 0 ∧ v = 5) then 11
  else if (u = 0 ∧ v = 6) ∨ (u = 6 ∧ v = 0) then 3
  else if (u = 6 ∧ v = 7) ∨ (u = 7 ∧ v = 6) then 19
  else if (u = 7 ∧ v = 8) ∨ (u = 8 ∧ v = 7) then 9
  else 7

lemma c6OrC4FelicitousEdgeVal_symm (u v : Fin 9) (_ : c6OrC4Graph.Adj u v) :
    c6OrC4FelicitousEdgeVal v u = c6OrC4FelicitousEdgeVal u v := by
  fin_cases u <;> fin_cases v <;> rfl

/-- Explicit set-ordered odd-edge felicitous-difference total labeling of `c6OrC4Graph` with
vertex values `![0, 8, 4, 16, 6, 18, 10, 2, 14]` and magic constant `k = 7`. -/
def c6OrC4FelicitousDiffColoring : TotalColoring c6OrC4Graph :=
  TotalColoring.mk' ![0, 8, 4, 16, 6, 18, 10, 2, 14]
    (fun u v _ ↦ c6OrC4FelicitousEdgeVal u v) c6OrC4FelicitousEdgeVal_symm

/-- `c6OrC4Graph` admits a set-ordered odd-edge felicitous-difference total labeling (`(3)`)
with magic constant `7`. -/
theorem c6OrC4Graph_setOrderedOddEdgeFelicitousDiffLabeling :
    IsSetOrderedOddEdgeWMagicTotalLabeling .felicitousDifference
      c6OrC4Graph c6OrC4X c6OrC4Y c6OrC4FelicitousDiffColoring 7 := by
  refine ⟨⟨isBipartitePartition_c6OrC4Graph, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro v
    rw [ncard_edgeSet_c6OrC4Graph]
    fin_cases v <;> decide
  · rw [ncard_edgeSet_c6OrC4Graph]
    ext n
    simp only [mem_oddInterval_iff]
    constructor
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.inductionOn with | _ u v =>
      have hadj : c6OrC4Graph.Adj u v := he
      change c6OrC4FelicitousDiffColoring.edgeVal u v hadj ∈ oddInterval 10
      rw [c6OrC4FelicitousDiffColoring, TotalColoring.mk'_edgeVal, mem_oddInterval_iff]
      fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | decide
    · rintro ⟨⟨k, rfl⟩, hlt⟩
      have hk : k < 10 := by omega
      interval_cases k
      · exact ⟨⟨s(0, 1), by decide⟩, by
          change c6OrC4FelicitousDiffColoring.edgeVal 0 1 (by decide) = 1; decide⟩
      · exact ⟨⟨s(0, 6), by decide⟩, by
          change c6OrC4FelicitousDiffColoring.edgeVal 0 6 (by decide) = 3; decide⟩
      · exact ⟨⟨s(1, 2), by decide⟩, by
          change c6OrC4FelicitousDiffColoring.edgeVal 1 2 (by decide) = 5; decide⟩
      · exact ⟨⟨s(8, 0), by decide⟩, by
          change c6OrC4FelicitousDiffColoring.edgeVal 8 0 (by decide) = 7; decide⟩
      · exact ⟨⟨s(7, 8), by decide⟩, by
          change c6OrC4FelicitousDiffColoring.edgeVal 7 8 (by decide) = 9; decide⟩
      · exact ⟨⟨s(5, 0), by decide⟩, by
          change c6OrC4FelicitousDiffColoring.edgeVal 5 0 (by decide) = 11; decide⟩
      · exact ⟨⟨s(2, 3), by decide⟩, by
          change c6OrC4FelicitousDiffColoring.edgeVal 2 3 (by decide) = 13; decide⟩
      · exact ⟨⟨s(3, 4), by decide⟩, by
          change c6OrC4FelicitousDiffColoring.edgeVal 3 4 (by decide) = 15; decide⟩
      · exact ⟨⟨s(4, 5), by decide⟩, by
          change c6OrC4FelicitousDiffColoring.edgeVal 4 5 (by decide) = 17; decide⟩
      · exact ⟨⟨s(6, 7), by decide⟩, by
          change c6OrC4FelicitousDiffColoring.edgeVal 6 7 (by decide) = 19; decide⟩
  · intro u v huv
    simp only [c6OrC4FelicitousDiffColoring, TotalColoring.mk'_vertex, TotalColoring.mk'_edgeVal,
      wMagicEq_felicitousDifference]
    fin_cases u <;> fin_cases v <;>
      first | exact absurd huv (by decide) | decide
  · intro x hx y hy
    fin_cases x <;> fin_cases y <;>
      simp_all [c6OrC4X, c6OrC4Y, c6OrC4FelicitousDiffColoring]
  · intro u v h
    fin_cases u <;> fin_cases v <;>
      simp_all [c6OrC4FelicitousDiffColoring]

private lemma sum_fin10 (g : Fin 10 → ℕ) :
    ∑ i : Fin 10, g i =
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_one]
  change g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 + g 9)))))))) = _
  omega

private lemma c6OrC4_edgeRange_props (f : c6OrC4Graph.edgeSet → ℕ)
    (hr : Set.range f = oddInterval 10) :
    (∀ i : Fin 10, Odd (f (c6OrC4Edges i)) ∧ f (c6OrC4Edges i) < 20) ∧
      (f (c6OrC4Edges 0) + f (c6OrC4Edges 1) + f (c6OrC4Edges 2) + f (c6OrC4Edges 3) +
          f (c6OrC4Edges 4) + f (c6OrC4Edges 5) + f (c6OrC4Edges 6) + f (c6OrC4Edges 7) +
          f (c6OrC4Edges 8) + f (c6OrC4Edges 9) = 100) := by
  classical
  have hmem : ∀ i : Fin 10, Odd (f (c6OrC4Edges i)) ∧ f (c6OrC4Edges i) < 20 := fun i ↦ by
    have : f (c6OrC4Edges i) ∈ oddInterval 10 := hr ▸ Set.mem_range_self (c6OrC4Edges i)
    simpa using this
  have himg_eq : Finset.univ.image f = oddFinset 10 := by
    ext n
    rw [Finset.mem_image, mem_oddFinset_iff]
    constructor
    · rintro ⟨e, _, rfl⟩
      exact mem_oddInterval_iff.mp (hr ▸ Set.mem_range_self e)
    · intro hn
      obtain ⟨e, rfl⟩ := hr.symm ▸ mem_oddInterval_iff.mpr hn
      exact ⟨e, Finset.mem_univ e, rfl⟩
  have hinj_f : Function.Injective f := by
    have hcard_img :
        (Finset.univ.image f).card = (Finset.univ : Finset c6OrC4Graph.edgeSet).card := by
      rw [himg_eq, card_oddFinset, Finset.card_univ, card_edgeSet_c6OrC4Graph]
    exact fun a b hab ↦
      Finset.injOn_of_card_image_eq hcard_img (Finset.mem_univ a) (Finset.mem_univ b) hab
  have hsum_e : ∑ e : c6OrC4Graph.edgeSet, f e = ∑ i : Fin 10, f (c6OrC4Edges i) := by
    conv_lhs => rw [c6OrC4Edges_univ]
    rw [Finset.sum_image (fun a _ b _ h ↦ c6OrC4Edges_injective h)]
  have hsum_n : ∑ e : c6OrC4Graph.edgeSet, f e = ∑ n ∈ oddFinset 10, n := by
    rw [← himg_eq, Finset.sum_image (fun a _ b _ h ↦ hinj_f h)]
  have hoddsum : ∑ n ∈ oddFinset 10, n = 100 := by decide
  have hsum10 : ∑ i : Fin 10, f (c6OrC4Edges i) = 100 :=
    hsum_e.symm.trans (hsum_n.trans hoddsum)
  rw [sum_fin10] at hsum10
  exact ⟨hmem, hsum10⟩

private lemma c6OrC4_eulerian_mod4_parity {v : Fin 9 → ℕ}
    (hodd0 : Odd (Int.natAbs ((v 0 : ℤ) - v 1)))
    (hodd1 : Odd (Int.natAbs ((v 1 : ℤ) - v 2)))
    (hodd2 : Odd (Int.natAbs ((v 2 : ℤ) - v 3)))
    (hodd3 : Odd (Int.natAbs ((v 3 : ℤ) - v 4)))
    (hodd4 : Odd (Int.natAbs ((v 4 : ℤ) - v 5)))
    (hodd6 : Odd (Int.natAbs ((v 0 : ℤ) - v 6)))
    (hodd7 : Odd (Int.natAbs ((v 6 : ℤ) - v 7)))
    (hodd8 : Odd (Int.natAbs ((v 7 : ℤ) - v 8)))
    {X Y : Set (Fin 9)} (hb : IsBipartitePartition c6OrC4Graph X Y)
    (hso : IsSetOrdered X Y v) :
    (Int.natAbs ((v 0 : ℤ) - v 1) + Int.natAbs ((v 1 : ℤ) - v 2) +
        Int.natAbs ((v 2 : ℤ) - v 3) + Int.natAbs ((v 3 : ℤ) - v 4) +
        Int.natAbs ((v 4 : ℤ) - v 5) + Int.natAbs ((v 5 : ℤ) - v 0) +
        Int.natAbs ((v 0 : ℤ) - v 6) + Int.natAbs ((v 6 : ℤ) - v 7) +
        Int.natAbs ((v 7 : ℤ) - v 8) + Int.natAbs ((v 8 : ℤ) - v 0)) % 4 = 2 := by
  have h01p : v 1 % 2 = (v 0 + 1) % 2 := by rcases hodd0 with ⟨m, hm⟩; omega
  have h12p : v 2 % 2 = v 0 % 2 := by rcases hodd1 with ⟨m, hm⟩; omega
  have h23p : v 3 % 2 = (v 0 + 1) % 2 := by rcases hodd2 with ⟨m, hm⟩; omega
  have h34p : v 4 % 2 = v 0 % 2 := by rcases hodd3 with ⟨m, hm⟩; omega
  have h45p : v 5 % 2 = (v 0 + 1) % 2 := by rcases hodd4 with ⟨m, hm⟩; omega
  have h06p : v 6 % 2 = (v 0 + 1) % 2 := by rcases hodd6 with ⟨m, hm⟩; omega
  have h67p : v 7 % 2 = v 0 % 2 := by rcases hodd7 with ⟨m, hm⟩; omega
  have h78p : v 8 % 2 = (v 0 + 1) % 2 := by rcases hodd8 with ⟨m, hm⟩; omega
  rcases hb.eq_or_swap_of_connected connected_c6OrC4Graph isBipartitePartition_c6OrC4Graph with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h01 : v 0 < v 1 := hso 0 (by simp [c6OrC4X]) 1 (by simp [c6OrC4Y])
    have h21 : v 2 < v 1 := hso 2 (by simp [c6OrC4X]) 1 (by simp [c6OrC4Y])
    have h23 : v 2 < v 3 := hso 2 (by simp [c6OrC4X]) 3 (by simp [c6OrC4Y])
    have h43 : v 4 < v 3 := hso 4 (by simp [c6OrC4X]) 3 (by simp [c6OrC4Y])
    have h45 : v 4 < v 5 := hso 4 (by simp [c6OrC4X]) 5 (by simp [c6OrC4Y])
    have h05 : v 0 < v 5 := hso 0 (by simp [c6OrC4X]) 5 (by simp [c6OrC4Y])
    have h06 : v 0 < v 6 := hso 0 (by simp [c6OrC4X]) 6 (by simp [c6OrC4Y])
    have h76 : v 7 < v 6 := hso 7 (by simp [c6OrC4X]) 6 (by simp [c6OrC4Y])
    have h78 : v 7 < v 8 := hso 7 (by simp [c6OrC4X]) 8 (by simp [c6OrC4Y])
    have h08 : v 0 < v 8 := hso 0 (by simp [c6OrC4X]) 8 (by simp [c6OrC4Y])
    have hsumZ : (Int.natAbs ((v 0 : ℤ) - v 1) + Int.natAbs ((v 1 : ℤ) - v 2) +
        Int.natAbs ((v 2 : ℤ) - v 3) + Int.natAbs ((v 3 : ℤ) - v 4) +
        Int.natAbs ((v 4 : ℤ) - v 5) + Int.natAbs ((v 5 : ℤ) - v 0) +
        Int.natAbs ((v 0 : ℤ) - v 6) + Int.natAbs ((v 6 : ℤ) - v 7) +
        Int.natAbs ((v 7 : ℤ) - v 8) + Int.natAbs ((v 8 : ℤ) - v 0) : ℤ) =
        2 * ((v 1 : ℤ) + v 3 + v 5 + v 6 + v 8) - (4 * (v 0 : ℤ) + 2 * (v 2 + v 4 + v 7)) := by
      omega
    omega
  · have h10 : v 1 < v 0 := hso 1 (by simp [c6OrC4Y]) 0 (by simp [c6OrC4X])
    have h12 : v 1 < v 2 := hso 1 (by simp [c6OrC4Y]) 2 (by simp [c6OrC4X])
    have h32 : v 3 < v 2 := hso 3 (by simp [c6OrC4Y]) 2 (by simp [c6OrC4X])
    have h34 : v 3 < v 4 := hso 3 (by simp [c6OrC4Y]) 4 (by simp [c6OrC4X])
    have h54 : v 5 < v 4 := hso 5 (by simp [c6OrC4Y]) 4 (by simp [c6OrC4X])
    have h50 : v 5 < v 0 := hso 5 (by simp [c6OrC4Y]) 0 (by simp [c6OrC4X])
    have h60 : v 6 < v 0 := hso 6 (by simp [c6OrC4Y]) 0 (by simp [c6OrC4X])
    have h67 : v 6 < v 7 := hso 6 (by simp [c6OrC4Y]) 7 (by simp [c6OrC4X])
    have h87 : v 8 < v 7 := hso 8 (by simp [c6OrC4Y]) 7 (by simp [c6OrC4X])
    have h80 : v 8 < v 0 := hso 8 (by simp [c6OrC4Y]) 0 (by simp [c6OrC4X])
    have hsumZ : (Int.natAbs ((v 0 : ℤ) - v 1) + Int.natAbs ((v 1 : ℤ) - v 2) +
        Int.natAbs ((v 2 : ℤ) - v 3) + Int.natAbs ((v 3 : ℤ) - v 4) +
        Int.natAbs ((v 4 : ℤ) - v 5) + Int.natAbs ((v 5 : ℤ) - v 0) +
        Int.natAbs ((v 0 : ℤ) - v 6) + Int.natAbs ((v 6 : ℤ) - v 7) +
        Int.natAbs ((v 7 : ℤ) - v 8) + Int.natAbs ((v 8 : ℤ) - v 0) : ℤ) =
        (4 * (v 0 : ℤ) + 2 * (v 2 + v 4 + v 7)) - 2 * ((v 1 : ℤ) + v 3 + v 5 + v 6 + v 8) := by
      omega
    omega

/-- `c6OrC4Graph` admits no set-ordered odd-graceful labeling `(0)` for any bipartition `(X, Y)`. -/
theorem c6OrC4Graph_not_setOrderedOddGraceful :
    ¬ ∃ X Y θ, IsSetOrderedOddGracefulLabeling c6OrC4Graph X Y θ := by
  rintro ⟨X, Y, θ, hb, ⟨_, _, _, hr⟩, hso⟩
  rw [ncard_edgeSet_c6OrC4Graph] at hr
  obtain ⟨hmem, hsum10⟩ := c6OrC4_edgeRange_props (edgeDiffLabeling c6OrC4Graph θ) hr
  have he (i : Fin 10) : Odd ((edgeDiffLabeling c6OrC4Graph θ) (c6OrC4Edges i)) := (hmem i).1
  have hmod := c6OrC4_eulerian_mod4_parity (he 0) (he 1) (he 2) (he 3) (he 4) (he 6)
    (he 7) (he 8) hb hso
  change Int.natAbs ((θ 0 : ℤ) - θ 1) + Int.natAbs ((θ 1 : ℤ) - θ 2) +
      Int.natAbs ((θ 2 : ℤ) - θ 3) + Int.natAbs ((θ 3 : ℤ) - θ 4) +
      Int.natAbs ((θ 4 : ℤ) - θ 5) + Int.natAbs ((θ 5 : ℤ) - θ 0) +
      Int.natAbs ((θ 0 : ℤ) - θ 6) + Int.natAbs ((θ 6 : ℤ) - θ 7) +
      Int.natAbs ((θ 7 : ℤ) - θ 8) + Int.natAbs ((θ 8 : ℤ) - θ 0) = 100 at hsum10
  omega

/-- `c6OrC4Graph` admits no odd-edge edge-magic total specification (and hence no set-ordered
odd-edge edge-magic total labeling `(1)`). -/
theorem c6OrC4Graph_not_oddEdgeMagicSpec :
    ¬ ∃ f k, IsOddEdgeWMagicTotalSpec .edgeMagic c6OrC4Graph f k := by
  rintro ⟨f, k, _, hr, hmag⟩
  rw [ncard_edgeSet_c6OrC4Graph] at hr
  obtain ⟨hmem, hsum10⟩ := c6OrC4_edgeRange_props f.edge hr
  have h0 : f.vertex 0 + f.edge (c6OrC4Edges 0) + f.vertex 1 = k := (hmag 0 1 (by decide)).2
  have h1 : f.vertex 1 + f.edge (c6OrC4Edges 1) + f.vertex 2 = k := (hmag 1 2 (by decide)).2
  have h2 : f.vertex 2 + f.edge (c6OrC4Edges 2) + f.vertex 3 = k := (hmag 2 3 (by decide)).2
  have h3 : f.vertex 3 + f.edge (c6OrC4Edges 3) + f.vertex 4 = k := (hmag 3 4 (by decide)).2
  have h4 : f.vertex 4 + f.edge (c6OrC4Edges 4) + f.vertex 5 = k := (hmag 4 5 (by decide)).2
  have h5 : f.vertex 5 + f.edge (c6OrC4Edges 5) + f.vertex 0 = k := (hmag 5 0 (by decide)).2
  have h6 : f.vertex 0 + f.edge (c6OrC4Edges 6) + f.vertex 6 = k := (hmag 0 6 (by decide)).2
  have h7 : f.vertex 6 + f.edge (c6OrC4Edges 7) + f.vertex 7 = k := (hmag 6 7 (by decide)).2
  have h8 : f.vertex 7 + f.edge (c6OrC4Edges 8) + f.vertex 8 = k := (hmag 7 8 (by decide)).2
  have h9 : f.vertex 8 + f.edge (c6OrC4Edges 9) + f.vertex 0 = k := (hmag 8 0 (by decide)).2
  have hev (i : Fin 10) : f.edge (c6OrC4Edges i) % 2 = 1 := Nat.odd_iff.mp (hmem i).1
  have hp0 := hev 0; have hp1 := hev 1; have hp2 := hev 2; have hp3 := hev 3
  have hp4 := hev 4; have hp6 := hev 6; have hp7 := hev 7; have hp8 := hev 8
  have hmod2 : 2 * (2 * f.vertex 0 + f.vertex 1 + f.vertex 2 + f.vertex 3 + f.vertex 4 +
      f.vertex 5 + f.vertex 6 + f.vertex 7 + f.vertex 8) + 100 = 10 * k := by omega
  have hpar1 : (k + f.vertex 1) % 2 = (f.vertex 0 + 1) % 2 := by omega
  have hpar2 : f.vertex 2 % 2 = f.vertex 0 % 2 := by omega
  have hpar3 : (k + f.vertex 3) % 2 = (f.vertex 0 + 1) % 2 := by omega
  have hpar4 : f.vertex 4 % 2 = f.vertex 0 % 2 := by omega
  have hpar5 : (k + f.vertex 5) % 2 = (f.vertex 0 + 1) % 2 := by omega
  have hpar6 : (k + f.vertex 6) % 2 = (f.vertex 0 + 1) % 2 := by omega
  have hpar7 : f.vertex 7 % 2 = f.vertex 0 % 2 := by omega
  have hpar8 : (k + f.vertex 8) % 2 = (f.vertex 0 + 1) % 2 := by omega
  omega

/-- `c6OrC4Graph` admits no set-ordered odd-edge edge-magic total labeling `(1)`. -/
theorem c6OrC4Graph_not_setOrderedEdgeMagic :
    ¬ ∃ X Y f k, IsSetOrderedOddEdgeWMagicTotalLabeling .edgeMagic c6OrC4Graph X Y f k := by
  rintro ⟨X, Y, f, k, ⟨_, hspec, _⟩, _⟩
  exact c6OrC4Graph_not_oddEdgeMagicSpec ⟨f, k, hspec⟩

/-- `c6OrC4Graph` admits no set-ordered odd-edge edge-difference total labeling `(2)`. -/
theorem c6OrC4Graph_not_setOrderedEdgeDifference :
    ¬ ∃ X Y f k,
      IsSetOrderedOddEdgeWMagicTotalLabeling .edgeDifference c6OrC4Graph X Y f k := by
  rintro ⟨X, Y, f, k, ⟨hb, ⟨hbnd, hr, hmag⟩, hso⟩, _⟩
  rw [ncard_edgeSet_c6OrC4Graph] at hbnd hr
  obtain ⟨hmem, hsum10⟩ := c6OrC4_edgeRange_props f.edge hr
  have h1mem : 1 ∈ Set.range f.edge := hr.symm ▸ ⟨⟨0, rfl⟩, by decide⟩
  have h19mem : 19 ∈ Set.range f.edge := hr.symm ▸ ⟨⟨9, rfl⟩, by decide⟩
  obtain ⟨⟨e1, he1⟩, hfe1⟩ := h1mem
  obtain ⟨⟨e19, he19⟩, hfe19⟩ := h19mem
  have hk_upper : k ≤ 20 := by
    induction e1 using Sym2.inductionOn with | _ u v =>
    have huv : c6OrC4Graph.Adj u v := he1
    have hEq := (hmag u v huv).2
    have hval : f.edgeVal u v huv = 1 := hfe1
    have hu := hbnd u; have hv := hbnd v
    omega
  have hk_lower : 20 ≤ k := by
    induction e19 using Sym2.inductionOn with | _ u v =>
    have huv : c6OrC4Graph.Adj u v := he19
    have hEq := (hmag u v huv).2
    have hval : f.edgeVal u v huv = 19 := hfe19
    have hne : f.vertex u ≠ f.vertex v := by
      rcases hb.bipartite.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact (hso u hu v hv).ne
      · exact (hso v hv u hu).ne'
    omega
  have hkeq : k = 20 := by omega
  subst hkeq
  have h0 : f.edge (c6OrC4Edges 0) + Int.natAbs ((f.vertex 0 : ℤ) - f.vertex 1) = 20 :=
    (hmag 0 1 (by decide)).2
  have h1 : f.edge (c6OrC4Edges 1) + Int.natAbs ((f.vertex 1 : ℤ) - f.vertex 2) = 20 :=
    (hmag 1 2 (by decide)).2
  have h2 : f.edge (c6OrC4Edges 2) + Int.natAbs ((f.vertex 2 : ℤ) - f.vertex 3) = 20 :=
    (hmag 2 3 (by decide)).2
  have h3 : f.edge (c6OrC4Edges 3) + Int.natAbs ((f.vertex 3 : ℤ) - f.vertex 4) = 20 :=
    (hmag 3 4 (by decide)).2
  have h4 : f.edge (c6OrC4Edges 4) + Int.natAbs ((f.vertex 4 : ℤ) - f.vertex 5) = 20 :=
    (hmag 4 5 (by decide)).2
  have h5 : f.edge (c6OrC4Edges 5) + Int.natAbs ((f.vertex 5 : ℤ) - f.vertex 0) = 20 :=
    (hmag 5 0 (by decide)).2
  have h6 : f.edge (c6OrC4Edges 6) + Int.natAbs ((f.vertex 0 : ℤ) - f.vertex 6) = 20 :=
    (hmag 0 6 (by decide)).2
  have h7 : f.edge (c6OrC4Edges 7) + Int.natAbs ((f.vertex 6 : ℤ) - f.vertex 7) = 20 :=
    (hmag 6 7 (by decide)).2
  have h8 : f.edge (c6OrC4Edges 8) + Int.natAbs ((f.vertex 7 : ℤ) - f.vertex 8) = 20 :=
    (hmag 7 8 (by decide)).2
  have h9 : f.edge (c6OrC4Edges 9) + Int.natAbs ((f.vertex 8 : ℤ) - f.vertex 0) = 20 :=
    (hmag 8 0 (by decide)).2
  have hpar_ed : ∀ i : Fin 10, (f.edge (c6OrC4Edges i)) % 2 = 1 := fun i ↦
    Nat.odd_iff.mp (hmem i).1
  have hp0 := hpar_ed 0; have hp1 := hpar_ed 1; have hp2 := hpar_ed 2; have hp3 := hpar_ed 3
  have hp4 := hpar_ed 4; have hp6 := hpar_ed 6; have hp7 := hpar_ed 7; have hp8 := hpar_ed 8
  have hmod := c6OrC4_eulerian_mod4_parity
    (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega))
    (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega))
    (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega))
    (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega)) hb hso
  omega

/-- Combined counterexample on `C₆ ∨ C₄`: `c6OrC4Graph` is connected and bipartite and admits
a set-ordered odd-edge felicitous-difference total labeling (`(3)`), yet admits no set-ordered
odd-graceful (`(0)`), odd-edge edge-magic (`(1)`), or odd-edge edge-difference (`(2)`) total
labeling, refuting `(3) → (0)–(2)` in `thmc:5-equivalent-therems`. -/
theorem thmc_five_equivalent_counterexample_c6OrC4Graph :
    c6OrC4Graph.Connected ∧
      (∃ X Y f k, IsSetOrderedOddEdgeWMagicTotalLabeling .felicitousDifference
        c6OrC4Graph X Y f k) ∧
      (¬ ∃ X Y θ, IsSetOrderedOddGracefulLabeling c6OrC4Graph X Y θ) ∧
      (¬ ∃ X Y f k, IsSetOrderedOddEdgeWMagicTotalLabeling .edgeMagic
        c6OrC4Graph X Y f k) ∧
      (¬ ∃ X Y f k, IsSetOrderedOddEdgeWMagicTotalLabeling .edgeDifference
        c6OrC4Graph X Y f k) :=
  ⟨connected_c6OrC4Graph,
    ⟨c6OrC4X, c6OrC4Y, c6OrC4FelicitousDiffColoring, 7,
      c6OrC4Graph_setOrderedOddEdgeFelicitousDiffLabeling⟩,
    c6OrC4Graph_not_setOrderedOddGraceful,
    c6OrC4Graph_not_setOrderedEdgeMagic,
    c6OrC4Graph_not_setOrderedEdgeDifference⟩

end C6OrC4Counterexample

/-! ### 4. Counterexample to Printed Condition `Sc-9` in `defn:perfect-total-labelings` (`L606`) -/

section Sc9Counterexample

/-- Canonical `![0, 1]` vertex / `1`-edge total labeling on `pathGraph 2` (`K_2`) with full
edge matching `(⊤ : (pathGraph 2).Subgraph)`. -/
def path2StronglyFelicitousWitness : TotalColoring (pathGraph 2) :=
  TotalColoring.mk' ![0, 1] (fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl)

/-- `path2StronglyFelicitousWitness` is a set-ordered strongly felicitous-difference total labeling
(`Sp-7`) under `(17*)` (`|f(x) + f(y) - f(xy)| = 0`), yet fails the printed `Sc-9` formula
`|f(x) - f(y) - f(xy)| = c` (`L606`) simultaneously for both edge orientations `(0, 1)` and
`(1, 0)` because `|0 - 1 - 1| = 2 ≠ 0 = |1 - 0 - 1|`. -/
theorem pathGraph_two_stronglyFelicitousDiff_and_not_sc9_printed :
    IsStronglyTotalLabeling false .felicitousDifference (pathGraph 2) path2X path2Y
      path2StronglyFelicitousWitness 0 1 ∧
    ¬ ∃ c : ℕ, ∀ u v (huv : (pathGraph 2).Adj u v),
      Int.natAbs ((path2StronglyFelicitousWitness.vertex u : ℤ) -
        path2StronglyFelicitousWitness.vertex v -
        path2StronglyFelicitousWitness.edgeVal u v huv) = c := by
  have hTree : (pathGraph 2).IsTree := isTree_pathGraph.mpr (by decide)
  have hq : (pathGraph 2).edgeSet.ncard = 1 := by
    rw [edgeSet_ncard_eq_card_edgeFinset]
    simpa using hTree.card_edgeFinset
  have hPart : IsBipartitePartition (pathGraph 2) path2X path2Y := by
    refine ⟨⟨Set.disjoint_left.mpr fun x hx hy ↦ ?_, fun u v huv ↦ ?_⟩, ?_⟩
    · simp only [mem_path2X_iff, mem_path2Y_iff] at hx hy; omega
    · rw [pathGraph_adj] at huv
      fin_cases u <;> fin_cases v <;> simp_all [mem_path2X_iff, mem_path2Y_iff]
    · ext v; fin_cases v <;> simp
  have hSpec : IsSetOrderedWMagicTotalLabeling .felicitousDifference (pathGraph 2)
      path2X path2Y path2StronglyFelicitousWitness 0 := by
    refine ⟨hPart, ⟨⟨fun v ↦ by rw [hq]; fin_cases v <;> decide, ?_, fun u v huv ↦ ?_⟩, ?_⟩, ?_⟩
    · rw [hq]; ext n; simp only [Set.mem_Icc]; constructor
      · rintro ⟨⟨e, he⟩, rfl⟩; induction e using Sym2.inductionOn with | _ u v =>
        change (1 : ℕ) ∈ Set.Icc 1 1; decide
      · rintro ⟨h1, h2⟩; obtain rfl : n = 1 := by omega
        exact ⟨⟨s(0, 1), by simp [pathGraph_adj]⟩, rfl⟩
    · rw [wMagicEq_felicitousDifference]
      have h01 : path2StronglyFelicitousWitness.edgeVal u v huv = 1 := rfl
      rw [h01, pathGraph_adj] at *
      fin_cases u <;> fin_cases v <;>
        first | exact absurd huv (by decide) | simp [path2StronglyFelicitousWitness]
    · intro u v huv; fin_cases u <;> fin_cases v <;> simp_all [path2StronglyFelicitousWitness]
    · intro x hx y hy
      simp only [mem_path2X_iff, mem_path2Y_iff] at hx hy; subst hx hy; decide
  refine ⟨⟨hTree, ?_, ⟨0, rfl⟩, ⟨⊤, ⟨?_, ?_⟩, fun u v huv ↦ ?_⟩⟩, ?_⟩
  · simpa using hSpec
  · intro v _
    fin_cases v
    · exact ⟨1, by simp [pathGraph_adj], fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩
    · exact ⟨0, by simp [pathGraph_adj], fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩
  · intro _; trivial
  · fin_cases u <;> fin_cases v <;> simp_all [pathGraph_adj, path2StronglyFelicitousWitness]
  · rintro ⟨c, hc⟩
    have h01 := hc 0 1 (by simp [pathGraph_adj])
    have h10 := hc 1 0 (by simp [pathGraph_adj])
    simp [path2StronglyFelicitousWitness] at h01 h10
    omega

end Sc9Counterexample

end Papers.arxiv_2205_02477
