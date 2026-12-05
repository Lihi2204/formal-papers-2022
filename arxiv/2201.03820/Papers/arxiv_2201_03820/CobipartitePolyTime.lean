module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, Saraswati Nanoti, "Eternal
   Vertex Cover on Bipartite and Co-Bipartite Graphs", arXiv:2201.03820,
   https://arxiv.org/abs/2201.03820. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import Papers.arxiv_2201_03820.Cobipartite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Finset.Card

/-!
# Polynomial-Time Algorithm for Eternal Vertex Cover on Co-Bipartite Graphs (Theorem 2)

This module proves **Theorem 2** of `arXiv:2201.03820` (`main.tex:438–439`, `1905–1907`, `3690`):
there is a polynomial-time algorithm deciding `EVC` on the class of co-bipartite graphs
(`cobipartiteEVC_mem_P : CobipartiteEVC ∈ P encEVC`).

The algorithm performs:
1. Polynomial-time 2-coloring of the complement graph `Gᶜ` via `|V|` iterations of
   `cobipColorStep` (maintaining disjoint `Nodup` sublists `(A, B)` of `G.distinctVertices`, so
   each iterate is a pair of `filter`s of `G.distinctVertices` with uniform linear encoding bound).
2. Clique verification on both sides `(A₀, B₀)` to recognize `IsCobipartite G.induced`.
3. Normalization `(A₀, B₀) ↦ (A, B)` enforcing `|A| ≤ |B|` and no global vertices in `A`.
4. Exact closed-form evaluation of `evc(G.induced)` matching `evc_cobipartite_eq`.

The module also provides concrete, unconditional non-degenerate witnesses verifying joint
non-vacuity of the main co-bipartite theorems (`cobipartite_nonvacuity_witness`).

## Main definitions

- `Papers.arxiv_2201_03820.cobipColorStep`: single polynomial-time propagation/seeding step of
  2-coloring `Gᶜ`.
- `Papers.arxiv_2201_03820.cobipColoring`: `|V|`-step 2-coloring of `Gᶜ`.
- `Papers.arxiv_2201_03820.cobipDeciderEVC`: polynomial-time decider for `CobipartiteEVC`.

## Main results

- `cobipartiteEVC_mem_P` (**Theorem 2**, `main.tex:438–439`, `1905–1907`):
  `CobipartiteEVC ∈ P encEVC`.
- `cobipartite_nonvacuity_witness`: explicit non-degenerate co-bipartite graphs with `p = 3, q = 4`
  realizing both `evc = mvc = 5` and `evc = mvc + 1 = 6`.
-/

namespace Papers.arxiv_2201_03820

public section

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section CobipartiteDecider

/-- Single step of polynomial-time 2-coloring on `Gᶜ`: if any uncolored vertex of
`G.distinctVertices` has a non-neighbor in `A` or `B`, propagate all forced opposite colors;
otherwise seed the first uncolored vertex into `A`. Every output component is a `List.filter` of
`G.distinctVertices`, guaranteeing a uniform linear encoding-length bound across all iterations. -/
def cobipColorStep (G : Graph) (st : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let V := G.distinctVertices
  let A := st.1
  let B := st.2
  let uncol := V.filter fun v =>
    !(A.any fun u => decide (u = v)) && !(B.any fun u => decide (u = v))
  let hasProp := uncol.any fun v =>
    (A.any fun a => !G.adjBool v a) || (B.any fun b => !G.adjBool v b)
  let seed := uncol.headD 0
  let hasUncol := !uncol.isEmpty
  let A' := V.filter fun v =>
    (A.any fun u => decide (u = v)) ||
    (!(B.any fun u => decide (u = v)) &&
      if hasProp then
        !(A.any fun a => !G.adjBool v a) && (B.any fun b => !G.adjBool v b)
      else
        hasUncol && decide (v = seed))
  let B' := V.filter fun v =>
    (B.any fun u => decide (u = v)) ||
    (!(A.any fun u => decide (u = v)) && hasProp && (A.any fun a => !G.adjBool v a))
  (A', B')

/-- `|V|`-step 2-coloring of the complement graph `Gᶜ`. -/
def cobipColoring (G : Graph) : List ℕ × List ℕ :=
  (cobipColorStep G)^[G.distinctVertices.length] ([], [])

/-- Executable clique test on a vertex list `L` in `G`. -/
private def isCliqueListBool (G : Graph) (L : List ℕ) : Bool :=
  L.all fun u => L.all fun v => decide (u = v) || G.adjBool u v

/-- Executable exact `evc` evaluation on a normalized cobipartition `(A, B)` of `G`. -/
def cobipEvcGivenNormalized (G : Graph) (A B : List ℕ) (k : ℕ) : Bool :=
  let p := A.length
  let q := B.length
  let aAct := (A.filter fun a => B.any fun b => G.adjBool a b).length
  let bNg := (B.filter fun b => A.any fun a => !G.adjBool a b).length
  if decide (p = 0) then
    decide (q - 1 ≤ k)
  else if decide (p = 1) then
    if decide (aAct = 1) then decide (p + q - 1 ≤ k) else decide (p + q - 2 ≤ k)
  else if decide (p = 2) then
    if decide (aAct = 1) || decide (bNg = 1) then decide (p + q - 1 ≤ k)
    else decide (p + q - 2 ≤ k)
  else
    if decide (bNg = 1) then decide (p + q - 1 ≤ k) else decide (p + q - 2 ≤ k)

/-- Normalize a clique bipartition `(A₀, B₀)` into `(A, B)` with `|A| ≤ |B|` and no global vertices
in `A`. -/
private def cobipNormalize (G : Graph) (st : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let A1 := if decide (st.1.length ≤ st.2.length) then st.1 else st.2
  let B1 := if decide (st.1.length ≤ st.2.length) then st.2 else st.1
  let A := A1.filter fun a => B1.any fun b => !G.adjBool a b
  let Ag := A1.filter fun a => B1.all fun b => G.adjBool a b
  (A, B1 ++ Ag)

/-- Inner decider taking a graph, its precomputed 2-coloring `(A₀, B₀)` of `Gᶜ`, and budget `k`. -/
private def cobipDeciderInner (p : (Graph × (List ℕ × List ℕ)) × ℕ) : Bool :=
  if isCliqueListBool p.1.1 p.1.2.1 && isCliqueListBool p.1.1 p.1.2.2 then
    cobipEvcGivenNormalized p.1.1 (cobipNormalize p.1.1 p.1.2).1 (cobipNormalize p.1.1 p.1.2).2 p.2
  else
    false

/-- Polynomial-time decider for `CobipartiteEVC` (**Theorem 2**, `arXiv:2201.03820`). -/
def cobipDeciderEVC (x : EVCInstance) : Bool :=
  cobipDeciderInner ((x.graph, cobipColoring x.graph), x.k)

section ColoringCorrectness

/-- Structural invariant on `(A, B)` maintained at every step of `cobipColorStep`. -/
private def ColorInv (G : Graph) (st : List ℕ × List ℕ) : Prop :=
  st.1.Nodup ∧ st.2.Nodup ∧
  (∀ v ∈ st.1, v ∈ G.distinctVertices) ∧
  (∀ v ∈ st.2, v ∈ G.distinctVertices) ∧
  (∀ v ∈ st.1, v ∉ st.2)

/-- Coloring-extension invariant: there exists a proper 2-coloring of `G.inducedᶜ` assigning color
`0` to `A` and color `1` to `B`. -/
private def ExtendsColoring (G : Graph) (st : List ℕ × List ℕ) : Prop :=
  ∃ c : G.inducedᶜ.Coloring (Fin 2),
    (∀ v ∈ st.1, ∀ hv : v ∈ G.vertices, c ⟨v, hv⟩ = 0) ∧
    (∀ v ∈ st.2, ∀ hv : v ∈ G.vertices, c ⟨v, hv⟩ = 1)

private theorem mem_any_eq_iff (L : List ℕ) (v : ℕ) :
    (L.any fun u => decide (u = v)) = true ↔ v ∈ L := by
  simp only [List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨u, hu, heq⟩ => heq ▸ hu, fun hv => ⟨v, hv, rfl⟩⟩

private theorem not_mem_any_eq_iff (L : List ℕ) (v : ℕ) :
    (!(L.any fun u => decide (u = v))) = true ↔ v ∉ L := by
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, mem_any_eq_iff]

private theorem cobipColorStep_preserves_inv (G : Graph) {st : List ℕ × List ℕ}
    (h : ColorInv G st) :
    ColorInv G (cobipColorStep G st) ∧
    (∀ v ∈ st.1, v ∈ (cobipColorStep G st).1) ∧
    (∀ v ∈ st.2, v ∈ (cobipColorStep G st).2) := by
  obtain ⟨hAnd, hBnd, hAsub, hBsub, hdisj⟩ := h
  unfold cobipColorStep
  dsimp only
  have hA'sub : ∀ v ∈ (cobipColorStep G st).1, v ∈ G.distinctVertices := fun v hv =>
    (List.mem_filter.1 hv).1
  have hB'sub : ∀ v ∈ (cobipColorStep G st).2, v ∈ G.distinctVertices := fun v hv =>
    (List.mem_filter.1 hv).1
  have hA_mono : ∀ v ∈ st.1, v ∈ (cobipColorStep G st).1 := fun v hv => by
    unfold cobipColorStep
    refine List.mem_filter.2 ⟨hAsub v hv, ?_⟩
    simp only [Bool.or_eq_true, mem_any_eq_iff]
    exact Or.inl hv
  have hB_mono : ∀ v ∈ st.2, v ∈ (cobipColorStep G st).2 := fun v hv => by
    unfold cobipColorStep
    refine List.mem_filter.2 ⟨hBsub v hv, ?_⟩
    simp only [Bool.or_eq_true, mem_any_eq_iff]
    exact Or.inl hv
  have hdisj' : ∀ v ∈ (cobipColorStep G st).1, v ∉ (cobipColorStep G st).2 := by
    intro v hvA' hvB'
    unfold cobipColorStep at hvA' hvB'
    have hAcond := (List.mem_filter.1 hvA').2
    have hBcond := (List.mem_filter.1 hvB').2
    simp only [Bool.or_eq_true, Bool.and_eq_true, mem_any_eq_iff, not_mem_any_eq_iff] at hAcond
    simp only [Bool.or_eq_true, Bool.and_eq_true, mem_any_eq_iff, not_mem_any_eq_iff] at hBcond
    rcases hAcond with hvA | ⟨hvnotB, hArest⟩
    · rcases hBcond with hvB | ⟨⟨hvnotA, -⟩, -⟩
      · exact hdisj v hvA hvB
      · exact hvnotA hvA
    · rcases hBcond with hvB | ⟨⟨-, hprop⟩, hAadj⟩
      · exact hvnotB hvB
      · simp only [hprop, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hArest
        rw [hAadj] at hArest
        exact Bool.noConfusion hArest.1
  exact ⟨⟨G.nodup_distinctVertices.filter _, G.nodup_distinctVertices.filter _,
      hA'sub, hB'sub, hdisj'⟩, hA_mono, hB_mono⟩

private theorem cobipColorStep_progress (G : Graph) {st : List ℕ × List ℕ}
    (h : ColorInv G st) (hlt : st.1.length + st.2.length < G.distinctVertices.length) :
    st.1.length + st.2.length + 1 ≤
      (cobipColorStep G st).1.length + (cobipColorStep G st).2.length := by
  classical
  obtain ⟨hAnd, hBnd, hAsub, hBsub, hdisj⟩ := h
  obtain ⟨⟨hA'nd, hB'nd, hA'sub, hB'sub, hdisj'⟩, hAmono, hBmono⟩ :=
    cobipColorStep_preserves_inv G ⟨hAnd, hBnd, hAsub, hBsub, hdisj⟩
  have hdisj_fin : Disjoint st.1.toFinset st.2.toFinset := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hdisj v (List.mem_toFinset.1 hv1) (List.mem_toFinset.1 hv2)
  have hdisj'_fin : Disjoint (cobipColorStep G st).1.toFinset (cobipColorStep G st).2.toFinset := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hdisj' v (List.mem_toFinset.1 hv1) (List.mem_toFinset.1 hv2)
  have hsub_union : st.1.toFinset ∪ st.2.toFinset ⊆ G.distinctVertices.toFinset := fun v hv => by
    rcases Finset.mem_union.1 hv with h1 | h2
    · exact List.mem_toFinset.2 (hAsub v (List.mem_toFinset.1 h1))
    · exact List.mem_toFinset.2 (hBsub v (List.mem_toFinset.1 h2))
  have hcard_lt : (st.1.toFinset ∪ st.2.toFinset).card < G.distinctVertices.toFinset.card := by
    rw [Finset.card_union_of_disjoint hdisj_fin, List.toFinset_card_of_nodup hAnd,
      List.toFinset_card_of_nodup hBnd, List.toFinset_card_of_nodup G.nodup_distinctVertices]
    exact hlt
  have hssub : st.1.toFinset ∪ st.2.toFinset ⊂ G.distinctVertices.toFinset :=
    Finset.ssubset_iff_subset_ne.2 ⟨hsub_union, fun heq => by rw [heq] at hcard_lt; omega⟩
  obtain ⟨v₀, hv₀V, hv₀not⟩ := Finset.exists_of_ssubset hssub
  have hv₀V' : v₀ ∈ G.distinctVertices := List.mem_toFinset.1 hv₀V
  have hv₀notA : v₀ ∉ st.1 := fun h1 => hv₀not (Finset.mem_union_left _ (List.mem_toFinset.2 h1))
  have hv₀notB : v₀ ∉ st.2 := fun h2 => hv₀not (Finset.mem_union_right _ (List.mem_toFinset.2 h2))
  set uncol := G.distinctVertices.filter fun v =>
    !(st.1.any fun u => decide (u = v)) && !(st.2.any fun u => decide (u = v))
  have hv₀_uncol : v₀ ∈ uncol := by
    refine List.mem_filter.2 ⟨hv₀V', ?_⟩
    simp only [Bool.and_eq_true, not_mem_any_eq_iff]
    exact ⟨hv₀notA, hv₀notB⟩
  have hnew : ∃ w, w ∉ st.1 ∧ w ∉ st.2 ∧
      (w ∈ (cobipColorStep G st).1 ∨ w ∈ (cobipColorStep G st).2) := by
    by_cases hp : (uncol.any fun v =>
        (st.1.any fun a => !G.adjBool v a) || (st.2.any fun b => !G.adjBool v b)) = true
    · obtain ⟨w, hw_uncol, hw_cond⟩ := List.any_eq_true.1 hp
      have hwV : w ∈ G.distinctVertices := (List.mem_filter.1 hw_uncol).1
      have hw_not := (List.mem_filter.1 hw_uncol).2
      simp only [Bool.and_eq_true, not_mem_any_eq_iff] at hw_not
      refine ⟨w, hw_not.1, hw_not.2, ?_⟩
      by_cases hAadj : (st.1.any fun a => !G.adjBool w a) = true
      · right
        unfold cobipColorStep
        refine List.mem_filter.2 ⟨hwV, ?_⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, not_mem_any_eq_iff]
        exact Or.inr ⟨⟨hw_not.1, hp⟩, hAadj⟩
      · left
        have hAfalse : (st.1.any fun a => !G.adjBool w a) = false :=
          Bool.eq_false_iff.2 hAadj
        have hBadj : (st.2.any fun b => !G.adjBool w b) = true := by
          rcases Bool.or_eq_true_iff.1 hw_cond with h1 | h2
          · exact absurd h1 hAadj
          · exact h2
        unfold cobipColorStep
        refine List.mem_filter.2 ⟨hwV, ?_⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, not_mem_any_eq_iff]
        refine Or.inr ⟨hw_not.2, ?_⟩
        change (if (uncol.any fun v =>
            (st.1.any fun a => !G.adjBool v a) || (st.2.any fun b => !G.adjBool v b)) then
            !(st.1.any fun a => !G.adjBool w a) && (st.2.any fun b => !G.adjBool w b)
          else !uncol.isEmpty && decide (w = uncol.headD 0)) = true
        rw [hp]
        simp [hAfalse, hBadj]
    · have hp_false : (uncol.any fun v =>
          (st.1.any fun a => !G.adjBool v a) || (st.2.any fun b => !G.adjBool v b)) = false :=
        Bool.eq_false_iff.2 hp
      cases hun : uncol with
      | nil => exact absurd (hun ▸ hv₀_uncol) (List.not_mem_nil)
      | cons hd tl =>
        have hhd_uncol : hd ∈ uncol := hun ▸ List.mem_cons_self
        have hhdV : hd ∈ G.distinctVertices := (List.mem_filter.1 hhd_uncol).1
        have hhd_not := (List.mem_filter.1 hhd_uncol).2
        simp only [Bool.and_eq_true, not_mem_any_eq_iff] at hhd_not
        refine ⟨hd, hhd_not.1, hhd_not.2, Or.inl ?_⟩
        unfold cobipColorStep
        refine List.mem_filter.2 ⟨hhdV, ?_⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, not_mem_any_eq_iff]
        refine Or.inr ⟨hhd_not.2, ?_⟩
        change (if (uncol.any fun v =>
            (st.1.any fun a => !G.adjBool v a) || (st.2.any fun b => !G.adjBool v b)) then
            !(st.1.any fun a => !G.adjBool hd a) && (st.2.any fun b => !G.adjBool hd b)
          else !uncol.isEmpty && decide (hd = uncol.headD 0)) = true
        rw [hp_false]
        simp [hun]
  obtain ⟨w, hwA, hwB, hw_in⟩ := hnew
  have hsub_step : insert w (st.1.toFinset ∪ st.2.toFinset) ⊆
      (cobipColorStep G st).1.toFinset ∪ (cobipColorStep G st).2.toFinset := by
    intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu'
    · rcases hw_in with h1 | h2
      · exact Finset.mem_union_left _ (List.mem_toFinset.2 h1)
      · exact Finset.mem_union_right _ (List.mem_toFinset.2 h2)
    · rcases Finset.mem_union.1 hu' with h1 | h2
      · exact Finset.mem_union_left _ (List.mem_toFinset.2 (hAmono u (List.mem_toFinset.1 h1)))
      · exact Finset.mem_union_right _ (List.mem_toFinset.2 (hBmono u (List.mem_toFinset.1 h2)))
  have hw_not_u : w ∉ st.1.toFinset ∪ st.2.toFinset := by
    simp only [Finset.mem_union, List.mem_toFinset, not_or]
    exact ⟨hwA, hwB⟩
  have hcard := Finset.card_le_card hsub_step
  rw [Finset.card_insert_of_notMem hw_not_u, Finset.card_union_of_disjoint hdisj_fin,
    Finset.card_union_of_disjoint hdisj'_fin, List.toFinset_card_of_nodup hAnd,
    List.toFinset_card_of_nodup hBnd, List.toFinset_card_of_nodup hA'nd,
    List.toFinset_card_of_nodup hB'nd] at hcard
  exact hcard

private theorem cobipColorStep_preserves_extends (G : Graph) {st : List ℕ × List ℕ}
    (hinv : ColorInv G st) (hext : ExtendsColoring G st) :
    ExtendsColoring G (cobipColorStep G st) := by
  classical
  obtain ⟨hAnd, hBnd, hAsub, hBsub, hdisj⟩ := hinv
  obtain ⟨c, hcA, hcB⟩ := hext
  set uncol := G.distinctVertices.filter fun v =>
    !(st.1.any fun u => decide (u = v)) && !(st.2.any fun u => decide (u = v))
  by_cases hp : (uncol.any fun v =>
      (st.1.any fun a => !G.adjBool v a) || (st.2.any fun b => !G.adjBool v b)) = true
  · refine ⟨c, fun v hvA' hvV => ?_, fun v hvB' hvV => ?_⟩
    · unfold cobipColorStep at hvA'
      have hcond := (List.mem_filter.1 hvA').2
      simp only [Bool.or_eq_true, Bool.and_eq_true, mem_any_eq_iff, not_mem_any_eq_iff] at hcond
      rcases hcond with hvA | ⟨hvnotB, hrest⟩
      · exact hcA v hvA hvV
      · change (if (uncol.any fun v =>
            (st.1.any fun a => !G.adjBool v a) || (st.2.any fun b => !G.adjBool v b)) then
            !(st.1.any fun a => !G.adjBool v a) && (st.2.any fun b => !G.adjBool v b)
          else !uncol.isEmpty && decide (v = uncol.headD 0)) = true at hrest
        rw [hp] at hrest
        simp only [↓reduceIte, Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true'] at hrest
        obtain ⟨b, hbB, hnotadj⟩ := hrest.2
        have hbV : b ∈ G.vertices := Graph.mem_distinctVertices.1 (hBsub b hbB)
        have hne : (⟨v, hvV⟩ : {u // u ∈ G.vertices}) ≠ ⟨b, hbV⟩ := fun heq => by
          have hvb : v = b := congrArg Subtype.val heq
          exact hvnotB (hvb ▸ hbB)
        have hnot : ¬G.induced.Adj ⟨v, hvV⟩ ⟨b, hbV⟩ :=
          (Graph.adjBool_eq_false_iff G v b).1 hnotadj
        have hcadj : G.inducedᶜ.Adj ⟨v, hvV⟩ ⟨b, hbV⟩ := ⟨hne, hnot⟩
        have hcv_ne : c ⟨v, hvV⟩ ≠ 1 := by
          rw [← hcB b hbB hbV]; exact c.valid hcadj
        match hvc : c ⟨v, hvV⟩ with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => exact absurd hvc hcv_ne
    · unfold cobipColorStep at hvB'
      have hcond := (List.mem_filter.1 hvB').2
      simp only [Bool.or_eq_true, Bool.and_eq_true, mem_any_eq_iff, not_mem_any_eq_iff] at hcond
      rcases hcond with hvB | ⟨⟨hvnotA, -⟩, hAadj⟩
      · exact hcB v hvB hvV
      · simp only [List.any_eq_true, Bool.not_eq_true'] at hAadj
        obtain ⟨a, haA, hnotadj⟩ := hAadj
        have haV : a ∈ G.vertices := Graph.mem_distinctVertices.1 (hAsub a haA)
        have hne : (⟨v, hvV⟩ : {u // u ∈ G.vertices}) ≠ ⟨a, haV⟩ := fun heq => by
          have hva : v = a := congrArg Subtype.val heq
          exact hvnotA (hva ▸ haA)
        have hnot : ¬G.induced.Adj ⟨v, hvV⟩ ⟨a, haV⟩ :=
          (Graph.adjBool_eq_false_iff G v a).1 hnotadj
        have hcadj : G.inducedᶜ.Adj ⟨v, hvV⟩ ⟨a, haV⟩ := ⟨hne, hnot⟩
        have hcv_ne : c ⟨v, hvV⟩ ≠ 0 := by
          rw [← hcA a haA haV]; exact c.valid hcadj
        match hvc : c ⟨v, hvV⟩ with
        | ⟨0, _⟩ => exact absurd hvc hcv_ne
        | ⟨1, _⟩ => rfl
  · have hp_false : (uncol.any fun v =>
        (st.1.any fun a => !G.adjBool v a) || (st.2.any fun b => !G.adjBool v b)) = false :=
      Bool.eq_false_iff.2 hp
    have hno_cross : ∀ u : {w // w ∈ G.vertices}, u.1 ∉ st.1 → u.1 ∉ st.2 →
        ∀ w : {z // z ∈ G.vertices}, (w.1 ∈ st.1 ∨ w.1 ∈ st.2) → ¬G.inducedᶜ.Adj u w := by
      intro u huA huB w hwAB hadj
      have hu_uncol : u.1 ∈ uncol := by
        refine List.mem_filter.2 ⟨Graph.mem_distinctVertices.2 u.2, ?_⟩
        simp only [Bool.and_eq_true, not_mem_any_eq_iff]
        exact ⟨huA, huB⟩
      have hfalse := List.any_eq_false.1 hp_false u.1 hu_uncol
      have hGnot : ¬G.induced.Adj u w := hadj.2
      have hbf : G.adjBool u.1 w.1 = false := (Graph.adjBool_eq_false_iff G u.1 w.1).2 hGnot
      rcases hwAB with hwA | hwB
      · have htrue : ((st.1.any fun a => !G.adjBool u.1 a) ||
            (st.2.any fun b => !G.adjBool u.1 b)) = true :=
          Bool.or_eq_true_iff.2 (Or.inl (List.any_eq_true.2 ⟨w.1, hwA, by simp [hbf]⟩))
        exact hfalse htrue
      · have htrue : ((st.1.any fun a => !G.adjBool u.1 a) ||
            (st.2.any fun b => !G.adjBool u.1 b)) = true :=
          Bool.or_eq_true_iff.2 (Or.inr (List.any_eq_true.2 ⟨w.1, hwB, by simp [hbf]⟩))
        exact hfalse htrue
    let flip (x : Fin 2) : Fin 2 := if x = 0 then 1 else 0
    have hflip_inj : ∀ x y : Fin 2, x ≠ y → flip x ≠ flip y := fun x y hxy => by
      match x, y with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hxy
      | ⟨0, _⟩, ⟨1, _⟩ => dsimp [flip]; decide
      | ⟨1, _⟩, ⟨0, _⟩ => dsimp [flip]; decide
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hxy
    let cFlip : G.inducedᶜ.Coloring (Fin 2) :=
      SimpleGraph.Coloring.mk
        (fun u => if u.1 ∉ st.1 ∧ u.1 ∉ st.2 then flip (c u) else c u)
        (fun {u w} hadj => by
          by_cases hu : u.1 ∉ st.1 ∧ u.1 ∉ st.2 <;> by_cases hw : w.1 ∉ st.1 ∧ w.1 ∉ st.2
          · simp only [hu, hw]; exact hflip_inj _ _ (c.valid hadj)
          · exfalso
            have hwAB : w.1 ∈ st.1 ∨ w.1 ∈ st.2 := by tauto
            exact hno_cross u hu.1 hu.2 w hwAB hadj
          · exfalso
            have huAB : u.1 ∈ st.1 ∨ u.1 ∈ st.2 := by tauto
            exact hno_cross w hw.1 hw.2 u huAB hadj.symm
          · simp only [hu, hw, ↓reduceIte]; exact c.valid hadj)
    cases hun : uncol with
    | nil =>
      refine ⟨c, fun v hvA' hvV => ?_, fun v hvB' hvV => ?_⟩
      · unfold cobipColorStep at hvA'
        have hcond := (List.mem_filter.1 hvA').2
        simp only [Bool.or_eq_true, Bool.and_eq_true, mem_any_eq_iff, not_mem_any_eq_iff] at hcond
        rcases hcond with hvA | ⟨-, hrest⟩
        · exact hcA v hvA hvV
        · change (if (uncol.any fun v =>
              (st.1.any fun a => !G.adjBool v a) || (st.2.any fun b => !G.adjBool v b)) then
              !(st.1.any fun a => !G.adjBool v a) && (st.2.any fun b => !G.adjBool v b)
            else !uncol.isEmpty && decide (v = uncol.headD 0)) = true at hrest
          rw [hp_false] at hrest
          simp [hun] at hrest
      · unfold cobipColorStep at hvB'
        have hcond := (List.mem_filter.1 hvB').2
        simp only [Bool.or_eq_true, Bool.and_eq_true, mem_any_eq_iff, not_mem_any_eq_iff] at hcond
        rcases hcond with hvB | ⟨⟨-, hprop⟩, -⟩
        · exact hcB v hvB hvV
        · exact absurd hprop hp
    | cons hd tl =>
      have hhd_uncol : hd ∈ uncol := hun ▸ List.mem_cons_self
      have hhdV : hd ∈ G.vertices := Graph.mem_distinctVertices.1 (List.mem_filter.1 hhd_uncol).1
      have hhd_not := (List.mem_filter.1 hhd_uncol).2
      simp only [Bool.and_eq_true, not_mem_any_eq_iff] at hhd_not
      let c' : G.inducedᶜ.Coloring (Fin 2) := if c ⟨hd, hhdV⟩ = 0 then c else cFlip
      have hc'A : ∀ v ∈ st.1, ∀ hv : v ∈ G.vertices, c' ⟨v, hv⟩ = 0 := fun v hvA hvV => by
        dsimp [c']; split_ifs
        · exact hcA v hvA hvV
        · change (if v ∉ st.1 ∧ v ∉ st.2 then flip (c ⟨v, hvV⟩) else c ⟨v, hvV⟩) = 0
          simp [hvA, hcA v hvA hvV]
      have hc'B : ∀ v ∈ st.2, ∀ hv : v ∈ G.vertices, c' ⟨v, hv⟩ = 1 := fun v hvB hvV => by
        dsimp [c']; split_ifs
        · exact hcB v hvB hvV
        · change (if v ∉ st.1 ∧ v ∉ st.2 then flip (c ⟨v, hvV⟩) else c ⟨v, hvV⟩) = 1
          simp [hvB, hcB v hvB hvV]
      have hc'_hd : c' ⟨hd, hhdV⟩ = 0 := by
        dsimp [c']; split_ifs with h0
        · exact h0
        · change (if hd ∉ st.1 ∧ hd ∉ st.2 then flip (c ⟨hd, hhdV⟩) else c ⟨hd, hhdV⟩) = 0
          simp only [hhd_not.1, hhd_not.2, not_false_eq_true, and_self, ↓reduceIte, flip, h0]
      refine ⟨c', fun v hvA' hvV => ?_, fun v hvB' hvV => ?_⟩
      · unfold cobipColorStep at hvA'
        have hcond := (List.mem_filter.1 hvA').2
        simp only [Bool.or_eq_true, Bool.and_eq_true, mem_any_eq_iff, not_mem_any_eq_iff] at hcond
        rcases hcond with hvA | ⟨-, hrest⟩
        · exact hc'A v hvA hvV
        · change (if (uncol.any fun v =>
              (st.1.any fun a => !G.adjBool v a) || (st.2.any fun b => !G.adjBool v b)) then
              !(st.1.any fun a => !G.adjBool v a) && (st.2.any fun b => !G.adjBool v b)
            else !uncol.isEmpty && decide (v = uncol.headD 0)) = true at hrest
          rw [hp_false] at hrest
          simp only [hun, List.isEmpty_cons, Bool.not_false, Bool.true_and, List.headD_cons,
            decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte] at hrest
          subst hrest
          exact hc'_hd
      · unfold cobipColorStep at hvB'
        have hcond := (List.mem_filter.1 hvB').2
        simp only [Bool.or_eq_true, Bool.and_eq_true, mem_any_eq_iff, not_mem_any_eq_iff] at hcond
        rcases hcond with hvB | ⟨⟨-, hprop⟩, -⟩
        · exact hc'B v hvB hvV
        · exact absurd hprop hp

private theorem cobipColoring_spec (G : Graph) :
    ColorInv G (cobipColoring G) ∧
    (∀ v ∈ G.distinctVertices, v ∈ (cobipColoring G).1 ∨ v ∈ (cobipColoring G).2) ∧
    (IsCobipartite G.induced → ExtendsColoring G (cobipColoring G)) := by
  classical
  have hinv_iter : ∀ i : ℕ, ColorInv G ((cobipColorStep G)^[i] ([], [])) ∧
      min i G.distinctVertices.length ≤
        ((cobipColorStep G)^[i] ([], [])).1.length +
        ((cobipColorStep G)^[i] ([], [])).2.length := by
    intro i
    induction i with
    | zero =>
      exact ⟨⟨List.nodup_nil, List.nodup_nil, by simp, by simp, by simp⟩, by simp⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hinv, hlen⟩ := ih
      have hpres := (cobipColorStep_preserves_inv G hinv).1
      refine ⟨hpres, ?_⟩
      by_cases hlt : ((cobipColorStep G)^[i] ([], [])).1.length +
          ((cobipColorStep G)^[i] ([], [])).2.length < G.distinctVertices.length
      · have hprog := cobipColorStep_progress G hinv hlt
        omega
      · have hmono1 := (cobipColorStep_preserves_inv G hinv).2.1
        have hmono2 := (cobipColorStep_preserves_inv G hinv).2.2
        have hle1 : ((cobipColorStep G)^[i] ([], [])).1.length ≤
            (cobipColorStep G ((cobipColorStep G)^[i] ([], []))).1.length := by
          rw [← List.toFinset_card_of_nodup hinv.1, ← List.toFinset_card_of_nodup hpres.1]
          exact Finset.card_le_card fun v hv =>
            List.mem_toFinset.2 (hmono1 v (List.mem_toFinset.1 hv))
        have hle2 : ((cobipColorStep G)^[i] ([], [])).2.length ≤
            (cobipColorStep G ((cobipColorStep G)^[i] ([], []))).2.length := by
          rw [← List.toFinset_card_of_nodup hinv.2.1, ← List.toFinset_card_of_nodup hpres.2.1]
          exact Finset.card_le_card fun v hv =>
            List.mem_toFinset.2 (hmono2 v (List.mem_toFinset.1 hv))
        omega
  obtain ⟨hinv, hlen⟩ := hinv_iter G.distinctVertices.length
  rw [min_self] at hlen
  change ColorInv G (cobipColoring G) at hinv
  change G.distinctVertices.length ≤ (cobipColoring G).1.length + (cobipColoring G).2.length at hlen
  have hcover : ∀ v ∈ G.distinctVertices, v ∈ (cobipColoring G).1 ∨ v ∈ (cobipColoring G).2 := by
    obtain ⟨hAnd, hBnd, hAsub, hBsub, hdisj⟩ := hinv
    have hdisj_fin : Disjoint (cobipColoring G).1.toFinset (cobipColoring G).2.toFinset := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact hdisj v (List.mem_toFinset.1 hv1) (List.mem_toFinset.1 hv2)
    have hsub : (cobipColoring G).1.toFinset ∪ (cobipColoring G).2.toFinset ⊆
        G.distinctVertices.toFinset := fun v hv => by
      rcases Finset.mem_union.1 hv with h1 | h2
      · exact List.mem_toFinset.2 (hAsub v (List.mem_toFinset.1 h1))
      · exact List.mem_toFinset.2 (hBsub v (List.mem_toFinset.1 h2))
    have hcard_ge : G.distinctVertices.toFinset.card ≤
        ((cobipColoring G).1.toFinset ∪ (cobipColoring G).2.toFinset).card := by
      rw [Finset.card_union_of_disjoint hdisj_fin, List.toFinset_card_of_nodup hAnd,
        List.toFinset_card_of_nodup hBnd, List.toFinset_card_of_nodup G.nodup_distinctVertices]
      exact hlen
    have heq := Finset.eq_of_subset_of_card_le hsub hcard_ge
    intro v hv
    have hv' : v ∈ (cobipColoring G).1.toFinset ∪ (cobipColoring G).2.toFinset :=
      heq.symm ▸ List.mem_toFinset.2 hv
    simpa [Finset.mem_union, List.mem_toFinset] using hv'
  have hext : IsCobipartite G.induced → ExtendsColoring G (cobipColoring G) := by
    intro hcob
    obtain ⟨A₀, B₀, hdisj₀, hunion₀, hA₀, hB₀⟩ := isCobipartite_iff_exists_cliques.1 hcob
    let c0 : G.inducedᶜ.Coloring (Fin 2) :=
      SimpleGraph.Coloring.mk (fun v => if v ∈ A₀ then (0 : Fin 2) else 1) (fun {u v} hadj => by
        have hu : u ∈ A₀ ∨ u ∈ B₀ := Set.mem_union _ _ _ |>.1 (hunion₀ ▸ Set.mem_univ u)
        have hv : v ∈ A₀ ∨ v ∈ B₀ := Set.mem_union _ _ _ |>.1 (hunion₀ ▸ Set.mem_univ v)
        by_cases huA : u ∈ A₀ <;> by_cases hvA : v ∈ A₀
        · exact absurd (hA₀ huA hvA hadj.1) hadj.2
        · simp [huA, hvA]
        · simp [huA, hvA]
        · exact absurd (hB₀ (hu.resolve_left huA) (hv.resolve_left hvA) hadj.1) hadj.2)
    have hstep : ∀ i : ℕ, ExtendsColoring G ((cobipColorStep G)^[i] ([], [])) := by
      intro i
      induction i with
      | zero => exact ⟨c0, by simp, by simp⟩
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact cobipColorStep_preserves_extends G (hinv_iter i).1 ih
    exact hstep G.distinctVertices.length
  exact ⟨hinv, hcover, hext⟩

private theorem isCliqueListBool_iff (G : Graph) {L : List ℕ}
    (hsub : ∀ v ∈ L, v ∈ G.distinctVertices) :
    isCliqueListBool G L = true ↔
      G.induced.IsClique
        ((Finset.univ.filter fun v : {u // u ∈ G.vertices} => v.1 ∈ L : Finset _) : Set _) := by
  simp only [isCliqueListBool, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Graph.adjBool_eq_true_iff]
  constructor
  · intro hall u hu v hv huv
    have huL : u.1 ∈ L := (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2
    have hvL : v.1 ∈ L := (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2
    rcases hall u.1 huL v.1 hvL with heq | hadj
    · exact absurd (Subtype.ext heq) huv
    · exact hadj
  · intro hcl u huL v hvL
    by_cases huv : u = v
    · exact Or.inl huv
    · right
      have huV := Graph.mem_distinctVertices.1 (hsub u huL)
      have hvV := Graph.mem_distinctVertices.1 (hsub v hvL)
      exact hcl (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, huL⟩))
        (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hvL⟩))
        (fun (h : (⟨u, huV⟩ : {w // w ∈ G.vertices}) = ⟨v, hvV⟩) => huv (congrArg Subtype.val h))

private theorem card_filter_list_eq {G : Graph} {L : List ℕ}
    (hnd : L.Nodup) (hsub : ∀ v ∈ L, v ∈ G.distinctVertices) :
    (Finset.univ.filter fun v : {u // u ∈ G.vertices} => v.1 ∈ L).card = L.length := by
  classical
  have himg : (Finset.univ.filter fun v : {u // u ∈ G.vertices} => v.1 ∈ L).image Subtype.val =
      L.toFinset := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    exact ⟨fun ⟨v, hvL, hvx⟩ => hvx ▸ hvL,
      fun hxL => ⟨⟨x, Graph.mem_distinctVertices.1 (hsub x hxL)⟩, hxL, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg,
    List.toFinset_card_of_nodup hnd]

/-- Correctness of `cobipDeciderEVC` for `CobipartiteEVC`. -/
theorem cobipDeciderEVC_eq_true_iff (x : EVCInstance) :
    x ∈ CobipartiteEVC ↔ cobipDeciderEVC x = true := by
  classical
  rw [mem_cobipartiteEVC_iff, mem_eternalVertexCover_iff]
  set G := x.graph
  obtain ⟨⟨hA0nd, hB0nd, hA0sub, hB0sub, h0disj⟩, h0cover, h0ext⟩ := cobipColoring_spec G
  set A0 := (cobipColoring G).1
  set B0 := (cobipColoring G).2
  have hcl_iff : (isCliqueListBool G A0 && isCliqueListBool G B0) = true ↔
      IsCobipartite G.induced := by
    rw [Bool.and_eq_true, isCliqueListBool_iff G hA0sub, isCliqueListBool_iff G hB0sub]
    constructor
    · rintro ⟨hA0cl, hB0cl⟩
      rw [isCobipartite_iff_exists_cliques]
      refine ⟨((Finset.univ.filter fun v : {u // u ∈ G.vertices} => v.1 ∈ A0 : Finset _) : Set _),
        ((Finset.univ.filter fun v : {u // u ∈ G.vertices} => v.1 ∈ B0 : Finset _) : Set _),
        ?_, ?_, hA0cl, hB0cl⟩
      · rw [Set.disjoint_left]
        intro v hvA hvB
        exact h0disj v.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hvA)).2
          (Finset.mem_filter.1 (Finset.mem_coe.1 hvB)).2
      · ext v
        simp only [Set.mem_union, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_univ, iff_true]
        exact h0cover v.1 (Graph.mem_distinctVertices.2 v.2)
    · intro hcob
      obtain ⟨c, hcA, hcB⟩ := h0ext hcob
      refine ⟨fun u hu v hv huv => ?_, fun u hu v hv huv => ?_⟩
      · by_contra hnot
        have hcadj : G.inducedᶜ.Adj u v := ⟨huv, hnot⟩
        exact c.valid hcadj
          ((hcA u.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2 u.2).trans
            (hcA v.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2 v.2).symm)
      · by_contra hnot
        have hcadj : G.inducedᶜ.Adj u v := ⟨huv, hnot⟩
        exact c.valid hcadj
          ((hcB u.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2 u.2).trans
            (hcB v.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2 v.2).symm)
  unfold cobipDeciderEVC cobipDeciderInner cobipNormalize
  change (IsCobipartite G.induced ∧ HasEternalVertexCover G.induced x.k) ↔
    (if (isCliqueListBool G A0 && isCliqueListBool G B0) = true then _ else false) = true
  by_cases hcl : (isCliqueListBool G A0 && isCliqueListBool G B0) = true
  · rw [ite_eq_left hcl]
    have hcob : IsCobipartite G.induced := hcl_iff.1 hcl
    simp only [hcob, true_and]
    have hA0cl : G.induced.IsClique
        ((Finset.univ.filter fun v : {u // u ∈ G.vertices} => v.1 ∈ A0 : Finset _) : Set _) :=
      (isCliqueListBool_iff G hA0sub).1 (Bool.and_eq_true_iff.1 hcl).1
    have hB0cl : G.induced.IsClique
        ((Finset.univ.filter fun v : {u // u ∈ G.vertices} => v.1 ∈ B0 : Finset _) : Set _) :=
      (isCliqueListBool_iff G hB0sub).1 (Bool.and_eq_true_iff.1 hcl).2
    set A1 := if decide (A0.length ≤ B0.length) then A0 else B0
    set B1 := if decide (A0.length ≤ B0.length) then B0 else A0
    have h1props : A1.Nodup ∧ B1.Nodup ∧
        (∀ v ∈ A1, v ∈ G.distinctVertices) ∧ (∀ v ∈ B1, v ∈ G.distinctVertices) ∧
        (∀ v ∈ A1, v ∉ B1) ∧ (∀ v ∈ G.distinctVertices, v ∈ A1 ∨ v ∈ B1) ∧
        A1.length ≤ B1.length ∧
        G.induced.IsClique
          ((Finset.univ.filter fun v : {u // u ∈ G.vertices} => v.1 ∈ A1 : Finset _) : Set _) ∧
        G.induced.IsClique
          ((Finset.univ.filter fun v : {u // u ∈ G.vertices} => v.1 ∈ B1 : Finset _) : Set _) := by
      by_cases hle : A0.length ≤ B0.length
      · simp only [A1, B1, decide_eq_true hle, ↓reduceIte]
        exact ⟨hA0nd, hB0nd, hA0sub, hB0sub, h0disj, h0cover, hle, hA0cl, hB0cl⟩
      · simp only [A1, B1, decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hB0nd, hA0nd, hB0sub, hA0sub, fun v hvB hvA => h0disj v hvA hvB,
          fun v hv => (h0cover v hv).symm, by omega, hB0cl, hA0cl⟩
    obtain ⟨hA1nd, hB1nd, hA1sub, hB1sub, h1disj, h1cover, h1le, hA1cl, hB1cl⟩ := h1props
    set A := A1.filter fun a => B1.any fun b => !G.adjBool a b
    set Ag := A1.filter fun a => B1.all fun b => G.adjBool a b
    set B := B1 ++ Ag
    have hAnd : A.Nodup := hA1nd.filter _
    have hAsub : ∀ v ∈ A, v ∈ G.distinctVertices := fun v hv => hA1sub v (List.mem_filter.1 hv).1
    have hBsub : ∀ v ∈ B, v ∈ G.distinctVertices := fun v hv => by
      rcases List.mem_append.1 hv with h1 | h2
      · exact hB1sub v h1
      · exact hA1sub v (List.mem_filter.1 h2).1
    have hBnd : B.Nodup := by
      refine List.nodup_append.2 ⟨hB1nd, hA1nd.filter _, fun x hxB1 y hyAg hxy => ?_⟩
      subst hxy
      exact h1disj x (List.mem_filter.1 hyAg).1 hxB1
    have hABdisj : ∀ v ∈ A, v ∉ B := fun v hvA hvB => by
      obtain ⟨hvA1, hng⟩ := List.mem_filter.1 hvA
      rcases List.mem_append.1 hvB with hvB1 | hvAg
      · exact h1disj v hvA1 hvB1
      · have hall := List.all_eq_true.1 (List.mem_filter.1 hvAg).2
        obtain ⟨b, hbB1, hnot⟩ := List.any_eq_true.1 hng
        rw [hall b hbB1] at hnot
        exact Bool.noConfusion hnot
    let Af : Finset {v // v ∈ G.vertices} := Finset.univ.filter fun v => v.1 ∈ A
    let Bf : Finset {v // v ∈ G.vertices} := Finset.univ.filter fun v => v.1 ∈ B
    have hAcard : Af.card = A.length := card_filter_list_eq hAnd hAsub
    have hBcard : Bf.card = B.length := card_filter_list_eq hBnd hBsub
    have hnorm : IsNormalizedCobipartition G.induced Af Bf := by
      rw [isNormalizedCobipartition_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro v hvA hvB
        exact hABdisj v.1 (Finset.mem_filter.1 hvA).2 (Finset.mem_filter.1 hvB).2
      · intro v
        rcases h1cover v.1 (Graph.mem_distinctVertices.2 v.2) with hvA1 | hvB1
        · by_cases hng : (B1.any fun b => !G.adjBool v.1 b) = true
          · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, List.mem_filter.2 ⟨hvA1, hng⟩⟩)
          · right
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, List.mem_append_right _ ?_⟩
            refine List.mem_filter.2 ⟨hvA1, List.all_eq_true.2 fun b hbB1 => ?_⟩
            by_contra hbf
            have hbf' : G.adjBool v.1 b = false := Bool.eq_false_iff.2 hbf
            exact hng (List.any_eq_true.2 ⟨b, hbB1, by simp [hbf']⟩)
        · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, List.mem_append_left _ hvB1⟩)
      · intro u hu v hv huv
        exact hA1cl (Finset.mem_coe.2 (Finset.mem_filter.2
          ⟨Finset.mem_univ _, (List.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2).1⟩))
          (Finset.mem_coe.2 (Finset.mem_filter.2
          ⟨Finset.mem_univ _, (List.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2).1⟩))
          huv
      · intro u hu v hv huv
        have huB := (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2
        have hvB := (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2
        rcases List.mem_append.1 huB with hu1 | hu2 <;>
          rcases List.mem_append.1 hvB with hv1 | hv2
        · exact hB1cl (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu1⟩))
            (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv1⟩)) huv
        · have hall := List.all_eq_true.1 (List.mem_filter.1 hv2).2
          exact ((Graph.adjBool_eq_true_iff G v.1 u.1).1 (hall u.1 hu1)).symm
        · have hall := List.all_eq_true.1 (List.mem_filter.1 hu2).2
          exact (Graph.adjBool_eq_true_iff G u.1 v.1).1 (hall v.1 hv1)
        · exact hA1cl (Finset.mem_coe.2 (Finset.mem_filter.2
            ⟨Finset.mem_univ _, (List.mem_filter.1 hu2).1⟩))
            (Finset.mem_coe.2 (Finset.mem_filter.2
            ⟨Finset.mem_univ _, (List.mem_filter.1 hv2).1⟩)) huv
      · rw [hAcard, hBcard]
        calc A.length ≤ A1.length := List.length_filter_le _ _
          _ ≤ B1.length := h1le
          _ ≤ (B1 ++ Ag).length := by simp
      · intro a ha
        obtain ⟨-, hng⟩ := List.mem_filter.1 (Finset.mem_filter.1 ha).2
        obtain ⟨b, hbB1, hbf⟩ := List.any_eq_true.1 hng
        have hbV : b ∈ G.vertices := Graph.mem_distinctVertices.1 (hB1sub b hbB1)
        refine ⟨⟨b, hbV⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, List.mem_append_left _ hbB1⟩,
          (Graph.adjBool_eq_false_iff G a.1 b).1 (by simpa using hbf)⟩
    have haAct_eq : (A.filter fun a => B.any fun b => G.adjBool a b).length =
        (Af.filter fun a => ∃ b ∈ Bf, G.induced.Adj a b).card := by
      have hnd' : (A.filter fun a => B.any fun b => G.adjBool a b).Nodup := hAnd.filter _
      have hsub' : ∀ v ∈ (A.filter fun a => B.any fun b => G.adjBool a b),
          v ∈ G.distinctVertices := fun v hv => hAsub v (List.mem_filter.1 hv).1
      rw [← card_filter_list_eq hnd' hsub']
      congr 1; ext v
      simp only [Af, Bf, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_filter,
        List.any_eq_true, Graph.adjBool_eq_true_iff]
      exact ⟨fun ⟨hvA, b, hbB, hadj⟩ =>
          ⟨hvA, ⟨b, Graph.mem_distinctVertices.1 (hBsub b hbB)⟩, hbB, hadj⟩,
        fun ⟨hvA, b, hbB, hadj⟩ => ⟨hvA, b.1, hbB, hadj⟩⟩
    have hbNg_eq : (B.filter fun b => A.any fun a => !G.adjBool a b).length =
        (Bf.filter fun b => ∃ a ∈ Af, ¬G.induced.Adj a b).card := by
      have hnd' : (B.filter fun b => A.any fun a => !G.adjBool a b).Nodup := hBnd.filter _
      have hsub' : ∀ v ∈ (B.filter fun b => A.any fun a => !G.adjBool a b),
          v ∈ G.distinctVertices := fun v hv => hBsub v (List.mem_filter.1 hv).1
      rw [← card_filter_list_eq hnd' hsub']
      congr 1; ext v
      simp only [Af, Bf, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_filter,
        List.any_eq_true, Bool.not_eq_true', Graph.adjBool_eq_false_iff]
      exact ⟨fun ⟨hvB, a, haA, hnot⟩ =>
          ⟨hvB, ⟨a, Graph.mem_distinctVertices.1 (hAsub a haA)⟩, haA, hnot⟩,
        fun ⟨hvB, a, haA, hnot⟩ => ⟨hvB, a.1, haA, hnot⟩⟩
    rw [← evc_le_iff, evc_cobipartite_eq hnorm]
    unfold cobipEvcGivenNormalized
    dsimp only
    rw [hAcard, hBcard, ← haAct_eq, ← hbNg_eq]
    generalize A.length = p
    generalize B.length = q
    generalize (A.filter fun a => B.any fun b => G.adjBool a b).length = aa
    generalize (B.filter fun b => A.any fun a => !G.adjBool a b).length = bn
    by_cases hp0 : p = 0
    · simp [hp0]
    · by_cases hp1 : p = 1
      · by_cases ha1 : aa = 1 <;> simp [hp1, ha1]
      · by_cases hp2 : p = 2
        · by_cases h12 : aa = 1 ∨ bn = 1
          · rcases h12 with h1 | h2
            · simp [hp2, h1]
            · simp [hp2, h2]
          · push Not at h12; simp [hp2, h12.1, h12.2]
        · by_cases hb1 : bn = 1 <;> simp [hp0, hp1, hp2, hb1]
  · rw [ite_eq_right hcl]
    simp only [Bool.false_eq_true, iff_false, not_and]
    intro hcob
    exact absurd (hcl_iff.2 hcob) hcl

end ColoringCorrectness

section PolyTimeProof

private theorem computableInPolyTime_memNat :
    ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.any fun u => decide (u = p.2))
      (encPair (encList encNat) encNat) encBool := by
  refine anyWithInput (fst (encList encNat) encNat) ?_
  have hv : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.1.2)
      (encPair (encPair (encList encNat) encNat) encNat) encNat :=
    (snd (encList encNat) encNat).comp' (fst (encPair (encList encNat) encNat) encNat)
  have hu : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.2)
      (encPair (encPair (encList encNat) encNat) encNat) encNat :=
    snd (encPair (encList encNat) encNat) encNat
  exact decide_eq' hu hv

private abbrev encQuadGraph : ((Graph × List ℕ) × ℕ) × ℕ ↪ List Bool :=
  encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat

private theorem computableInPolyTime_quad_adjBool :
    ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.1.1.adjBool q.1.2 q.2)
      encQuadGraph encBool := by
  have hG : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.1.1)
      encQuadGraph encGraph :=
    (fst encGraph (encList encNat)).comp'
      ((fst (encPair encGraph (encList encNat)) encNat).comp'
        (fst (encPair (encPair encGraph (encList encNat)) encNat) encNat))
  have hv : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.2)
      encQuadGraph encNat :=
    (snd (encPair encGraph (encList encNat)) encNat).comp'
      (fst (encPair (encPair encGraph (encList encNat)) encNat) encNat)
  have hu : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.2)
      encQuadGraph encNat :=
    snd (encPair (encPair encGraph (encList encNat)) encNat) encNat
  exact Graph.computableInPolyTime_adjBool_comp hG hv hu

private theorem computableInPolyTime_quad_adjBool_rev :
    ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.1.1.adjBool q.2 q.1.2)
      encQuadGraph encBool := by
  have hG : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.1.1)
      encQuadGraph encGraph :=
    (fst encGraph (encList encNat)).comp'
      ((fst (encPair encGraph (encList encNat)) encNat).comp'
        (fst (encPair (encPair encGraph (encList encNat)) encNat) encNat))
  have hv : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.2)
      encQuadGraph encNat :=
    (snd (encPair encGraph (encList encNat)) encNat).comp'
      (fst (encPair (encPair encGraph (encList encNat)) encNat) encNat)
  have hu : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.2)
      encQuadGraph encNat :=
    snd (encPair (encPair encGraph (encList encNat)) encNat) encNat
  exact Graph.computableInPolyTime_adjBool_comp hG hu hv

private theorem computableInPolyTime_hasNonNbr :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.2.any fun u => !p.1.1.adjBool p.2 u)
      (encPair (encPair encGraph (encList encNat)) encNat) encBool :=
  anyWithInput ((snd encGraph (encList encNat)).comp'
      (fst (encPair encGraph (encList encNat)) encNat))
    (bool_not.comp' computableInPolyTime_quad_adjBool)

private theorem computableInPolyTime_hasNonNbr_rev :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.2.any fun u => !p.1.1.adjBool u p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) encBool :=
  anyWithInput ((snd encGraph (encList encNat)).comp'
      (fst (encPair encGraph (encList encNat)) encNat))
    (bool_not.comp' computableInPolyTime_quad_adjBool_rev)

private theorem computableInPolyTime_hasNbr :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.2.any fun u => p.1.1.adjBool p.2 u)
      (encPair (encPair encGraph (encList encNat)) encNat) encBool :=
  anyWithInput ((snd encGraph (encList encNat)).comp'
      (fst (encPair encGraph (encList encNat)) encNat))
    computableInPolyTime_quad_adjBool

private theorem computableInPolyTime_allNbr :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.2.all fun u => p.1.1.adjBool p.2 u)
      (encPair (encPair encGraph (encList encNat)) encNat) encBool :=
  allWithInput ((snd encGraph (encList encNat)).comp'
      (fst (encPair encGraph (encList encNat)) encNat))
    computableInPolyTime_quad_adjBool

private abbrev encColState : List ℕ × List ℕ ↪ List Bool :=
  encPair (encList encNat) (encList encNat)

private theorem computableInPolyTime_cobipColorStep :
    ComputableInPolyTime (fun p : Graph × (List ℕ × List ℕ) => cobipColorStep p.1 p.2)
      (encPair encGraph encColState) encColState := by
  have hG : ComputableInPolyTime (fun p : Graph × (List ℕ × List ℕ) => p.1)
      (encPair encGraph encColState) encGraph := fst encGraph encColState
  have hV : ComputableInPolyTime (fun p : Graph × (List ℕ × List ℕ) => p.1.distinctVertices)
      (encPair encGraph encColState) (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp' hG
  have hA : ComputableInPolyTime (fun p : Graph × (List ℕ × List ℕ) => p.2.1)
      (encPair encGraph encColState) (encList encNat) :=
    (fst (encList encNat) (encList encNat)).comp' (snd encGraph encColState)
  have hB : ComputableInPolyTime (fun p : Graph × (List ℕ × List ℕ) => p.2.2)
      (encPair encGraph encColState) (encList encNat) :=
    (snd (encList encNat) (encList encNat)).comp' (snd encGraph encColState)
  have hUncol : ComputableInPolyTime
      (fun p : Graph × (List ℕ × List ℕ) =>
        p.1.distinctVertices.filter fun v =>
          !(p.2.1.any fun u => decide (u = v)) && !(p.2.2.any fun u => decide (u = v)))
      (encPair encGraph encColState) (encList encNat) := by
    refine filterWithInput hV ?_
    have hA1 := hA.comp' (fst (encPair encGraph encColState) encNat)
    have hB1 := hB.comp' (fst (encPair encGraph encColState) encNat)
    have hv := snd (encPair encGraph encColState) encNat
    exact bool_and.comp'
      ((bool_not.comp' (computableInPolyTime_memNat.comp' (hA1.prod hv))).prod
        (bool_not.comp' (computableInPolyTime_memNat.comp' (hB1.prod hv))))
  have hProp : ComputableInPolyTime
      (fun p : Graph × (List ℕ × List ℕ) =>
        (p.1.distinctVertices.filter fun v =>
          !(p.2.1.any fun u => decide (u = v)) && !(p.2.2.any fun u => decide (u = v))).any fun v =>
          (p.2.1.any fun a => !p.1.adjBool v a) || (p.2.2.any fun b => !p.1.adjBool v b))
      (encPair encGraph encColState) encBool := by
    refine anyWithInput hUncol ?_
    have hG1 := hG.comp' (fst (encPair encGraph encColState) encNat)
    have hA1 := hA.comp' (fst (encPair encGraph encColState) encNat)
    have hB1 := hB.comp' (fst (encPair encGraph encColState) encNat)
    have hv := snd (encPair encGraph encColState) encNat
    exact bool_or.comp'
      ((computableInPolyTime_hasNonNbr.comp' ((hG1.prod hA1).prod hv)).prod
        (computableInPolyTime_hasNonNbr.comp' ((hG1.prod hB1).prod hv)))
  have hSeed : ComputableInPolyTime
      (fun p : Graph × (List ℕ × List ℕ) =>
        (p.1.distinctVertices.filter fun v =>
          !(p.2.1.any fun u => decide (u = v)) && !(p.2.2.any fun u => decide (u = v))).headD 0)
      (encPair encGraph encColState) encNat :=
    (headD (encL := encList encNat) (0 : ℕ)).comp' hUncol
  have hHasUncol : ComputableInPolyTime
      (fun p : Graph × (List ℕ × List ℕ) =>
        !(p.1.distinctVertices.filter fun v =>
          !(p.2.1.any fun u => decide (u = v)) && !(p.2.2.any fun u => decide (u = v))).isEmpty)
      (encPair encGraph encColState) encBool :=
    bool_not.comp' ((listIsEmpty' encNat).comp' hUncol)
  have hA' : ComputableInPolyTime (fun p : Graph × (List ℕ × List ℕ) => (cobipColorStep p.1 p.2).1)
      (encPair encGraph encColState) (encList encNat) := by
    unfold cobipColorStep
    refine filterWithInput hV ?_
    have hG1 := hG.comp' (fst (encPair encGraph encColState) encNat)
    have hA1 := hA.comp' (fst (encPair encGraph encColState) encNat)
    have hB1 := hB.comp' (fst (encPair encGraph encColState) encNat)
    have hProp1 := hProp.comp' (fst (encPair encGraph encColState) encNat)
    have hSeed1 := hSeed.comp' (fst (encPair encGraph encColState) encNat)
    have hHas1 := hHasUncol.comp' (fst (encPair encGraph encColState) encNat)
    have hv := snd (encPair encGraph encColState) encNat
    exact bool_or.comp'
      ((computableInPolyTime_memNat.comp' (hA1.prod hv)).prod
        (bool_and.comp'
          ((bool_not.comp' (computableInPolyTime_memNat.comp' (hB1.prod hv))).prod
            (ite' hProp1
              (bool_and.comp'
                ((bool_not.comp'
                    (computableInPolyTime_hasNonNbr.comp' ((hG1.prod hA1).prod hv))).prod
                  (computableInPolyTime_hasNonNbr.comp' ((hG1.prod hB1).prod hv))))
              (bool_and.comp' (hHas1.prod (decide_eq' hv hSeed1)))))))
  have hB' : ComputableInPolyTime (fun p : Graph × (List ℕ × List ℕ) => (cobipColorStep p.1 p.2).2)
      (encPair encGraph encColState) (encList encNat) := by
    unfold cobipColorStep
    refine filterWithInput hV ?_
    have hG1 := hG.comp' (fst (encPair encGraph encColState) encNat)
    have hA1 := hA.comp' (fst (encPair encGraph encColState) encNat)
    have hB1 := hB.comp' (fst (encPair encGraph encColState) encNat)
    have hProp1 := hProp.comp' (fst (encPair encGraph encColState) encNat)
    have hv := snd (encPair encGraph encColState) encNat
    exact bool_or.comp'
      ((computableInPolyTime_memNat.comp' (hB1.prod hv)).prod
        (bool_and.comp'
          ((bool_and.comp'
              ((bool_not.comp' (computableInPolyTime_memNat.comp' (hA1.prod hv))).prod hProp1)).prod
            (computableInPolyTime_hasNonNbr.comp' ((hG1.prod hA1).prod hv)))))
  exact hA'.prod hB'

private theorem computableInPolyTime_cobipColoring :
    ComputableInPolyTime cobipColoring encGraph encColState := by
  unfold cobipColoring
  have hcount : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length)
      encGraph encUnary :=
    (length_list encNat).comp' Graph.computableInPolyTime_distinctVertices
  have hinit : ComputableInPolyTime (fun _ : Graph => (([] : List ℕ), ([] : List ℕ)))
      encGraph encColState := const ([], [])
  have hbound : PolyBounded (fun G : Graph => (encGraph G).length)
      (fun G => 3 * (encList encNat G.distinctVertices).length + 1) :=
    ((PolyBounded.const 3).mul Graph.computableInPolyTime_distinctVertices.polyBounded_length).add
      (PolyBounded.const 1)
  refine iterateWith id' hcount hinit computableInPolyTime_cobipColorStep hbound ?_
  intro G i _
  cases i with
  | zero =>
    simp [encColState]
  | succ i =>
    rw [Function.iterate_succ_apply']
    change (encPair (encList encNat) (encList encNat)
      (cobipColorStep G ((cobipColorStep G)^[i] ([], [])))).length ≤ _
    rw [length_encPair]
    dsimp only [cobipColorStep]
    calc 2 * (encList encNat _).length + 1 + (encList encNat _).length
        ≤ 2 * (encList encNat G.distinctVertices).length + 1 +
            (encList encNat G.distinctVertices).length :=
          Nat.add_le_add
            (Nat.add_le_add_right
              (Nat.mul_le_mul_left 2
                (ComputableInDegree.length_encList_filter_le encNat _ G.distinctVertices)) 1)
            (ComputableInDegree.length_encList_filter_le encNat _ G.distinctVertices)
      _ = 3 * (encList encNat G.distinctVertices).length + 1 := by omega

private theorem computableInPolyTime_isCliqueListBool :
    ComputableInPolyTime (fun p : Graph × List ℕ => isCliqueListBool p.1 p.2)
      (encPair encGraph (encList encNat)) encBool := by
  unfold isCliqueListBool
  refine allWithInput (snd encGraph (encList encNat))
    (allWithInput ((snd encGraph (encList encNat)).comp'
      (fst (encPair encGraph (encList encNat)) encNat)) ?_)
  have hu : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.2)
      encQuadGraph encNat :=
    (snd (encPair encGraph (encList encNat)) encNat).comp'
      (fst (encPair (encPair encGraph (encList encNat)) encNat) encNat)
  have hv : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.2)
      encQuadGraph encNat :=
    snd (encPair (encPair encGraph (encList encNat)) encNat) encNat
  exact bool_or.comp' ((decide_eq' hu hv).prod computableInPolyTime_quad_adjBool)

private theorem computableInPolyTime_cobipEvcGivenNormalized :
    ComputableInPolyTime
      (fun p : (Graph × (List ℕ × List ℕ)) × ℕ => cobipEvcGivenNormalized p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encGraph encColState) encNat) encBool := by
  have hG : ComputableInPolyTime (fun p : (Graph × (List ℕ × List ℕ)) × ℕ => p.1.1)
      (encPair (encPair encGraph encColState) encNat) encGraph :=
    (fst encGraph encColState).comp' (fst (encPair encGraph encColState) encNat)
  have hA : ComputableInPolyTime (fun p : (Graph × (List ℕ × List ℕ)) × ℕ => p.1.2.1)
      (encPair (encPair encGraph encColState) encNat) (encList encNat) :=
    (fst (encList encNat) (encList encNat)).comp'
      ((snd encGraph encColState).comp' (fst (encPair encGraph encColState) encNat))
  have hB : ComputableInPolyTime (fun p : (Graph × (List ℕ × List ℕ)) × ℕ => p.1.2.2)
      (encPair (encPair encGraph encColState) encNat) (encList encNat) :=
    (snd (encList encNat) (encList encNat)).comp'
      ((snd encGraph encColState).comp' (fst (encPair encGraph encColState) encNat))
  have hk : ComputableInPolyTime (fun p : (Graph × (List ℕ × List ℕ)) × ℕ => p.2)
      (encPair (encPair encGraph encColState) encNat) encNat :=
    snd (encPair encGraph encColState) encNat
  have hp : ComputableInPolyTime (fun p : (Graph × (List ℕ × List ℕ)) × ℕ => p.1.2.1.length)
      (encPair (encPair encGraph encColState) encNat) encUnary :=
    (length_list encNat).comp' hA
  have hq : ComputableInPolyTime (fun p : (Graph × (List ℕ × List ℕ)) × ℕ => p.1.2.2.length)
      (encPair (encPair encGraph encColState) encNat) encUnary :=
    (length_list encNat).comp' hB
  have haAct : ComputableInPolyTime
      (fun p : (Graph × (List ℕ × List ℕ)) × ℕ =>
        (p.1.2.1.filter fun a => p.1.2.2.any fun b => p.1.1.adjBool a b).length)
      (encPair (encPair encGraph encColState) encNat) encUnary := by
    refine (length_list encNat).comp' (filterWithInput hA ?_)
    have hG1 := hG.comp' (fst (encPair (encPair encGraph encColState) encNat) encNat)
    have hB1 := hB.comp' (fst (encPair (encPair encGraph encColState) encNat) encNat)
    have ha := snd (encPair (encPair encGraph encColState) encNat) encNat
    exact computableInPolyTime_hasNbr.comp' ((hG1.prod hB1).prod ha)
  have hbNg : ComputableInPolyTime
      (fun p : (Graph × (List ℕ × List ℕ)) × ℕ =>
        (p.1.2.2.filter fun b => p.1.2.1.any fun a => !p.1.1.adjBool a b).length)
      (encPair (encPair encGraph encColState) encNat) encUnary := by
    refine (length_list encNat).comp' (filterWithInput hB ?_)
    have hG1 := hG.comp' (fst (encPair (encPair encGraph encColState) encNat) encNat)
    have hA1 := hA.comp' (fst (encPair (encPair encGraph encColState) encNat) encNat)
    have hb := snd (encPair (encPair encGraph encColState) encNat) encNat
    exact computableInPolyTime_hasNonNbr_rev.comp' ((hG1.prod hA1).prod hb)
  have hpq : ComputableInPolyTime
      (fun p : (Graph × (List ℕ × List ℕ)) × ℕ => p.1.2.1.length + p.1.2.2.length)
      (encPair (encPair encGraph encColState) encNat) encUnary :=
    unary_add.comp' (hp.prod hq)
  have hsub1 : ComputableInPolyTime
      (fun p : (Graph × (List ℕ × List ℕ)) × ℕ =>
        decide (p.1.2.1.length + p.1.2.2.length - 1 ≤ p.2))
      (encPair (encPair encGraph encColState) encNat) encBool :=
    binary_le' (unary_to_binary.comp' (unary_sub.comp' (hpq.prod (const 1)))) hk
  have hsub2 : ComputableInPolyTime
      (fun p : (Graph × (List ℕ × List ℕ)) × ℕ =>
        decide (p.1.2.1.length + p.1.2.2.length - 2 ≤ p.2))
      (encPair (encPair encGraph encColState) encNat) encBool :=
    binary_le' (unary_to_binary.comp' (unary_sub.comp' (hpq.prod (const 2)))) hk
  have hqsub1 : ComputableInPolyTime
      (fun p : (Graph × (List ℕ × List ℕ)) × ℕ => decide (p.1.2.2.length - 1 ≤ p.2))
      (encPair (encPair encGraph encColState) encNat) encBool :=
    binary_le' (unary_to_binary.comp' (unary_sub.comp' (hq.prod (const 1)))) hk
  unfold cobipEvcGivenNormalized
  exact ite' (decide_eq' (unary_to_binary.comp' hp) (const 0)) hqsub1
    (ite' (decide_eq' (unary_to_binary.comp' hp) (const 1))
      (ite' (decide_eq' (unary_to_binary.comp' haAct) (const 1)) hsub1 hsub2)
      (ite' (decide_eq' (unary_to_binary.comp' hp) (const 2))
        (ite' (bool_or.comp'
            ((decide_eq' (unary_to_binary.comp' haAct) (const 1)).prod
              (decide_eq' (unary_to_binary.comp' hbNg) (const 1))))
          hsub1 hsub2)
        (ite' (decide_eq' (unary_to_binary.comp' hbNg) (const 1)) hsub1 hsub2)))

private theorem computableInPolyTime_cobipNormalize :
    ComputableInPolyTime (fun p : Graph × (List ℕ × List ℕ) => cobipNormalize p.1 p.2)
      (encPair encGraph encColState) encColState := by
  have hG : ComputableInPolyTime (fun p : Graph × (List ℕ × List ℕ) => p.1)
      (encPair encGraph encColState) encGraph := fst encGraph encColState
  have hA0 : ComputableInPolyTime (fun p : Graph × (List ℕ × List ℕ) => p.2.1)
      (encPair encGraph encColState) (encList encNat) :=
    (fst (encList encNat) (encList encNat)).comp' (snd encGraph encColState)
  have hB0 : ComputableInPolyTime (fun p : Graph × (List ℕ × List ℕ) => p.2.2)
      (encPair encGraph encColState) (encList encNat) :=
    (snd (encList encNat) (encList encNat)).comp' (snd encGraph encColState)
  have hLe : ComputableInPolyTime
      (fun p : Graph × (List ℕ × List ℕ) => decide (p.2.1.length ≤ p.2.2.length))
      (encPair encGraph encColState) encBool :=
    unary_le' ((length_list encNat).comp' hA0) ((length_list encNat).comp' hB0)
  have hA1 : ComputableInPolyTime
      (fun p : Graph × (List ℕ × List ℕ) =>
        if decide (p.2.1.length ≤ p.2.2.length) then p.2.1 else p.2.2)
      (encPair encGraph encColState) (encList encNat) := ite' hLe hA0 hB0
  have hB1 : ComputableInPolyTime
      (fun p : Graph × (List ℕ × List ℕ) =>
        if decide (p.2.1.length ≤ p.2.2.length) then p.2.2 else p.2.1)
      (encPair encGraph encColState) (encList encNat) := ite' hLe hB0 hA0
  have hA : ComputableInPolyTime
      (fun p : Graph × (List ℕ × List ℕ) =>
        (if decide (p.2.1.length ≤ p.2.2.length) then p.2.1 else p.2.2).filter fun a =>
          (if decide (p.2.1.length ≤ p.2.2.length) then p.2.2 else p.2.1).any fun b =>
            !p.1.adjBool a b)
      (encPair encGraph encColState) (encList encNat) := by
    refine filterWithInput hA1 ?_
    exact computableInPolyTime_hasNonNbr.comp'
      (((hG.comp' (fst (encPair encGraph encColState) encNat)).prod
          (hB1.comp' (fst (encPair encGraph encColState) encNat))).prod
        (snd (encPair encGraph encColState) encNat))
  have hAg : ComputableInPolyTime
      (fun p : Graph × (List ℕ × List ℕ) =>
        (if decide (p.2.1.length ≤ p.2.2.length) then p.2.1 else p.2.2).filter fun a =>
          (if decide (p.2.1.length ≤ p.2.2.length) then p.2.2 else p.2.1).all fun b =>
            p.1.adjBool a b)
      (encPair encGraph encColState) (encList encNat) := by
    refine filterWithInput hA1 ?_
    exact computableInPolyTime_allNbr.comp'
      (((hG.comp' (fst (encPair encGraph encColState) encNat)).prod
          (hB1.comp' (fst (encPair encGraph encColState) encNat))).prod
        (snd (encPair encGraph encColState) encNat))
  unfold cobipNormalize
  exact hA.prod ((listAppend encNat).comp' (hB1.prod hAg))

private theorem computableInPolyTime_cobipDeciderInner :
    ComputableInPolyTime cobipDeciderInner
      (encPair (encPair encGraph encColState) encNat) encBool := by
  have hG : ComputableInPolyTime (fun p : (Graph × (List ℕ × List ℕ)) × ℕ => p.1.1)
      (encPair (encPair encGraph encColState) encNat) encGraph :=
    (fst encGraph encColState).comp' (fst (encPair encGraph encColState) encNat)
  have hSt : ComputableInPolyTime (fun p : (Graph × (List ℕ × List ℕ)) × ℕ => p.1.2)
      (encPair (encPair encGraph encColState) encNat) encColState :=
    (snd encGraph encColState).comp' (fst (encPair encGraph encColState) encNat)
  have hA0 : ComputableInPolyTime (fun p : (Graph × (List ℕ × List ℕ)) × ℕ => p.1.2.1)
      (encPair (encPair encGraph encColState) encNat) (encList encNat) :=
    (fst (encList encNat) (encList encNat)).comp' hSt
  have hB0 : ComputableInPolyTime (fun p : (Graph × (List ℕ × List ℕ)) × ℕ => p.1.2.2)
      (encPair (encPair encGraph encColState) encNat) (encList encNat) :=
    (snd (encList encNat) (encList encNat)).comp' hSt
  have hk : ComputableInPolyTime (fun p : (Graph × (List ℕ × List ℕ)) × ℕ => p.2)
      (encPair (encPair encGraph encColState) encNat) encNat :=
    snd (encPair encGraph encColState) encNat
  have hCl : ComputableInPolyTime
      (fun p : (Graph × (List ℕ × List ℕ)) × ℕ =>
        isCliqueListBool p.1.1 p.1.2.1 && isCliqueListBool p.1.1 p.1.2.2)
      (encPair (encPair encGraph encColState) encNat) encBool :=
    bool_and.comp'
      ((computableInPolyTime_isCliqueListBool.comp' (hG.prod hA0)).prod
        (computableInPolyTime_isCliqueListBool.comp' (hG.prod hB0)))
  have hNorm : ComputableInPolyTime
      (fun p : (Graph × (List ℕ × List ℕ)) × ℕ => cobipNormalize p.1.1 p.1.2)
      (encPair (encPair encGraph encColState) encNat) encColState :=
    computableInPolyTime_cobipNormalize.comp' (fst (encPair encGraph encColState) encNat)
  unfold cobipDeciderInner
  exact ite' hCl
    (computableInPolyTime_cobipEvcGivenNormalized.comp' ((hG.prod hNorm).prod hk))
    (const false)

/-- `cobipDeciderEVC` runs in polynomial time. -/
theorem computableInPolyTime_cobipDeciderEVC :
    ComputableInPolyTime cobipDeciderEVC encEVC encBool := by
  have hG : ComputableInPolyTime (fun x : EVCInstance => x.graph) encEVC encGraph :=
    encEVC_graph_polyTime id'
  have hk : ComputableInPolyTime (fun x : EVCInstance => x.k) encEVC encNat :=
    encEVC_k_polyTime id'
  have hCol : ComputableInPolyTime (fun x : EVCInstance => cobipColoring x.graph)
      encEVC encColState :=
    computableInPolyTime_cobipColoring.comp' hG
  unfold cobipDeciderEVC
  exact computableInPolyTime_cobipDeciderInner.comp' ((hG.prod hCol).prod hk)

/-- **Theorem 2 (`arXiv:2201.03820`, `main.tex:438–439`, `1905–1907`, `3690`)**:
There is a polynomial-time algorithm for Eternal Vertex Cover (`EVC`) on the class of
co-bipartite graphs. -/
theorem cobipartiteEVC_mem_P : CobipartiteEVC ∈ P encEVC :=
  ⟨cobipDeciderEVC, computableInPolyTime_cobipDeciderEVC, cobipDeciderEVC_eq_true_iff⟩

end PolyTimeProof

section NonVacuityWitnesses

/-- Concrete non-degenerate co-bipartite graph on `Fin 7` (`p = 3, q = 4`, no cross-edges):
`A = {0, 1, 2}` and `B = {3, 4, 5, 6}` are disjoint cliques (`evc = mvc = 5`). -/
private def cobipWitnessTight : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Concrete non-degenerate co-bipartite graph on `Fin 7` (`p = 3, q = 4`, unique non-global vertex
`3 ∈ B`): `A = {0, 1, 2}` and `B = {3, 4, 5, 6}`, with `4, 5, 6` global (`evc = 6 ≠ mvc = 5`). -/
private def cobipWitnessGap : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧
    ((u.1 < 3 ∧ v.1 < 3) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1) ∨
      (u.1 < 3 ∧ 4 ≤ v.1) ∨ (4 ≤ u.1 ∧ v.1 < 3))
  symm := ⟨fun _ _ h => by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with h1 | h2 | h3 | h4
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inl h2.symm)
    · exact Or.inr (Or.inr (Or.inr h3.symm))
    · exact Or.inr (Or.inr (Or.inl h4.symm))⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Joint-hypothesis non-vacuity witness for Section 4**: there exist explicit non-degenerate
co-bipartite graphs on `7` vertices with normalized bipartitions `(A, B)` of sizes `p = 3, q = 4`
achieving both `evc = mvc = 5` and `evc = mvc + 1 = 6`. -/
theorem cobipartite_nonvacuity_witness :
    (∃ G : SimpleGraph (Fin 7), ∃ A B : Finset (Fin 7),
      IsCobipartite G ∧ IsNormalizedCobipartition G A B ∧
      A.card = 3 ∧ B.card = 4 ∧ mvc G = 5 ∧ evc G = 5) ∧
    (∃ G : SimpleGraph (Fin 7), ∃ A B : Finset (Fin 7),
      IsCobipartite G ∧ IsNormalizedCobipartition G A B ∧
      A.card = 3 ∧ B.card = 4 ∧ mvc G = 5 ∧ evc G = 6) := by
  let A : Finset (Fin 7) := Finset.univ.filter fun u => u.1 < 3
  let B : Finset (Fin 7) := Finset.univ.filter fun u => 3 ≤ u.1
  have hAcard : A.card = 3 := by decide
  have hBcard : B.card = 4 := by decide
  have hdisj : Disjoint A B := by decide
  have hunion : ∀ v : Fin 7, v ∈ A ∨ v ∈ B := fun v => by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have h0A : (0 : Fin 7) ∈ A := by decide
  have h3B : (3 : Fin 7) ∈ B := by decide
  have h4B : (4 : Fin 7) ∈ B := by decide
  have hnorm1 : IsNormalizedCobipartition cobipWitnessTight A B := by
    rw [isNormalizedCobipartition_iff]
    refine ⟨hdisj, hunion, ?_, ?_, by omega, ?_⟩
    · intro u hu v hv huv
      exact ⟨huv, Or.inl ⟨(Finset.mem_filter.1 hu).2, (Finset.mem_filter.1 hv).2⟩⟩
    · intro u hu v hv huv
      exact ⟨huv, Or.inr ⟨(Finset.mem_filter.1 hu).2, (Finset.mem_filter.1 hv).2⟩⟩
    · intro a ha
      refine ⟨(3 : Fin 7), h3B, fun hadj => ?_⟩
      have ha3 := (Finset.mem_filter.1 ha).2
      rcases hadj.2 with ⟨_, h⟩ | ⟨h, _⟩
      · simp at h
      · omega
  have hnorm2 : IsNormalizedCobipartition cobipWitnessGap A B := by
    rw [isNormalizedCobipartition_iff]
    refine ⟨hdisj, hunion, ?_, ?_, by omega, ?_⟩
    · intro u hu v hv huv
      exact ⟨huv, Or.inl ⟨(Finset.mem_filter.1 hu).2, (Finset.mem_filter.1 hv).2⟩⟩
    · intro u hu v hv huv
      exact ⟨huv, Or.inr (Or.inl ⟨(Finset.mem_filter.1 hu).2, (Finset.mem_filter.1 hv).2⟩)⟩
    · intro a ha
      refine ⟨(3 : Fin 7), h3B, fun hadj => ?_⟩
      have ha3 := (Finset.mem_filter.1 ha).2
      rcases hadj.2 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · simp at h
      · omega
      · simp at h
      · omega
  have hcob1 : IsCobipartite cobipWitnessTight := isCobipartite_iff_exists_cliques.2
    ⟨(A : Set _), (B : Set _), Finset.disjoint_coe.2 hdisj,
      by ext v; simp [hunion v],
      (isNormalizedCobipartition_iff.1 hnorm1).2.2.1,
      (isNormalizedCobipartition_iff.1 hnorm1).2.2.2.1⟩
  have hcob2 : IsCobipartite cobipWitnessGap := isCobipartite_iff_exists_cliques.2
    ⟨(A : Set _), (B : Set _), Finset.disjoint_coe.2 hdisj,
      by ext v; simp [hunion v],
      (isNormalizedCobipartition_iff.1 hnorm2).2.2.1,
      (isNormalizedCobipartition_iff.1 hnorm2).2.2.2.1⟩
  have ⟨hmvc1, hge1, hle1⟩ := claim_vc_cobipartite hnorm1 (by omega)
  have ⟨hmvc2, hge2, hle2⟩ := claim_vc_cobipartite hnorm2 (by omega)
  have hbig1 := lemma_cobipartite_big hnorm1 (by omega)
  have hbig2 := lemma_cobipartite_big hnorm2 (by omega)
  have hevc1 : evc cobipWitnessTight = 5 := by
    by_contra hne
    have hneq : evc cobipWitnessTight ≠ mvc cobipWitnessTight := by omega
    obtain ⟨b₁, -, huniq⟩ := hbig1.1 hneq
    have h3 : (3 : Fin 7) = b₁ :=
      huniq (3 : Fin 7) ⟨h3B, (0 : Fin 7), h0A, fun h => by
        rcases h.2 with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h⟩
    have h4 : (4 : Fin 7) = b₁ :=
      huniq (4 : Fin 7) ⟨h4B, (0 : Fin 7), h0A, fun h => by
        rcases h.2 with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h⟩
    exact absurd (h3.trans h4.symm) (by decide)
  have hevc2 : evc cobipWitnessGap = 6 := by
    have huniq : ∃! b, b ∈ B ∧ ∃ a ∈ A, ¬cobipWitnessGap.Adj a b := by
      refine ⟨(3 : Fin 7), ⟨h3B, (0 : Fin 7), h0A, fun h => by
        rcases h.2 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h⟩, ?_⟩
      rintro b ⟨hbB, a, haA, hnot⟩
      have hb3 := (Finset.mem_filter.1 hbB).2
      have ha3 := (Finset.mem_filter.1 haA).2
      apply Fin.ext
      by_contra hne
      have hb4 : 4 ≤ b.1 := by change b.1 ≠ 3 at hne; omega
      exact hnot ⟨fun h => by have := congrArg Fin.val h; omega,
        Or.inr (Or.inr (Or.inl ⟨ha3, hb4⟩))⟩
    have hneq := hbig2.2 huniq
    omega
  exact ⟨⟨cobipWitnessTight, A, B, hcob1, hnorm1, hAcard, hBcard, by omega, hevc1⟩,
    ⟨cobipWitnessGap, A, B, hcob2, hnorm2, hAcard, hBcard, by omega, hevc2⟩⟩

end NonVacuityWitnesses

end CobipartiteDecider

end

end Papers.arxiv_2201_03820
