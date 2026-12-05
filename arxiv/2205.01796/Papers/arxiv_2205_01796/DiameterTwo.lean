module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fran Herr, Legrand Jones, "Iterated Jump
   Graphs", arXiv:2205.01796, https://arxiv.org/abs/2205.01796. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01796.DissipatingGraphs
public import Papers.arxiv_2205_01796.UsefulGraphs
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Tactic.FinCases

/-!
# Classification of Diameter-2 Graphs Under Iterated Jump Graphs

This module formalizes Section 4.3 (`\ref{fig:dissipate_diam2}` and `\ref{Lemma: diam=2}`) of
Fran Herr and Legrand Jones II, *"Iterated Jump Graphs"* (`arXiv:2205.01796`), built on canonical
`SimpleGraph` carriers under standard Lean axioms.

## Main declarations

- `IsDissipatingDiam2`, `IsDissipatingDiam2_def`, `isDissipatingDiam2_iff`
- `IsDissipatingDiam2.dissipates`, `IsDissipatingDiam2.diam_eq_two`
- `diam_two_infinite_accumulates`, `diam_two_dissipates_classification`, `diam_two_dichotomy`

## Source correspondence

- `Paper.tex` (`arXiv:2205.01796`, Section 4.3):
  - Figure `\ref{fig:dissipate_diam2}`: `IsDissipatingDiam2`, `IsDissipatingDiam2.dissipates`,
    `IsDissipatingDiam2.diam_eq_two`.
  - Lemma `\ref{Lemma: diam=2}`: `diam_two_infinite_accumulates`,
    `diam_two_dissipates_classification`, `diam_two_dichotomy`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_01796

open SimpleGraph

public section

/-! ### 1. Diameter-2 Dissipating Families (`fig:dissipate_diam2`) -/

section Families

/-- Predicate characterizing graphs isomorphic to one of the six diameter-`2` dissipating
families in Figure `fig:dissipate_diam2`: `C_4`, `bowtieGraph`, `S_n` (`n ≥ 2`), `diamondGraph`,
`diagSquareLeaf`, or `triStarLeaves n` (`n ≥ 1`). -/
def IsDissipatingDiam2 {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g cycleGraph 4) ∨ Nonempty (G ≃g bowtieGraph) ∨
    (∃ n : ℕ, 2 ≤ n ∧ Nonempty (G ≃g starGraph (0 : Fin (n + 1)))) ∨
    Nonempty (G ≃g diamondGraph) ∨ Nonempty (G ≃g diagSquareLeaf) ∨
    (∃ n : ℕ, 1 ≤ n ∧ Nonempty (G ≃g triStarLeaves n))

lemma IsDissipatingDiam2_def {V : Type*} (G : SimpleGraph V) :
    IsDissipatingDiam2 G =
      (Nonempty (G ≃g cycleGraph 4) ∨ Nonempty (G ≃g bowtieGraph) ∨
        (∃ n : ℕ, 2 ≤ n ∧ Nonempty (G ≃g starGraph (0 : Fin (n + 1)))) ∨
        Nonempty (G ≃g diamondGraph) ∨ Nonempty (G ≃g diagSquareLeaf) ∨
        (∃ n : ℕ, 1 ≤ n ∧ Nonempty (G ≃g triStarLeaves n))) := by
  rfl

@[simp, grind =]
theorem isDissipatingDiam2_iff {V : Type*} (G : SimpleGraph V) :
    IsDissipatingDiam2 G ↔
      Nonempty (G ≃g cycleGraph 4) ∨ Nonempty (G ≃g bowtieGraph) ∨
        (∃ n : ℕ, 2 ≤ n ∧ Nonempty (G ≃g starGraph (0 : Fin (n + 1)))) ∨
        Nonempty (G ≃g diamondGraph) ∨ Nonempty (G ≃g diagSquareLeaf) ∨
        (∃ n : ℕ, 1 ≤ n ∧ Nonempty (G ≃g triStarLeaves n)) := by
  rfl

private lemma dissipates_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hH : Dissipates H) : Dissipates G :=
  (dissipationNumber_ne_top_iff G).mp <| by
    rw [Iso.dissipationNumber_eq e]; exact (dissipationNumber_ne_top_iff H).mpr hH

private lemma dissipates_of_iso_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ} (e : G ≃g H) (hk : dissipationNumber H = k) : Dissipates G :=
  dissipates_of_iso e (dissipates_of_dissipationNumber_le (le_of_eq hk))

private lemma iso_diam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.diam = H.diam :=
  congrArg ENat.toNat <| le_antisymm
    (ediam_le_of_edist_le fun u v ↦ by rw [← e.edist_eq u v]; exact edist_le_ediam)
    (ediam_le_of_edist_le fun u v ↦ by rw [← e.symm.edist_eq u v]; exact edist_le_ediam)

private lemma diam_eq_two_of_forall_edist_le_two {V : Type*} {G : SimpleGraph V}
    (hle : ∀ u v : V, G.edist u v ≤ 2) {a b : V} (hab : a ≠ b) (hnadj : ¬ G.Adj a b) :
    G.diam = 2 := by
  have hed : G.ediam = 2 := le_antisymm (ediam_le_of_edist_le hle) <| by
    refine le_trans ?_ (edist_le_ediam (G := G) (u := a) (v := b))
    by_contra! hlt
    rcases edist_le_one_iff_adj_or_eq.mp
      (Order.le_of_lt_add_one (by simpa [one_add_one_eq_two] using hlt)) with h | rfl
    exacts [hnadj h, hab rfl]
  rw [SimpleGraph.diam, hed]; rfl

private lemma diam_eq_two_of_isUniversal {V : Type*} {G : SimpleGraph V} {r : V}
    (hr : G.IsUniversal r) {a b : V} (hab : a ≠ b) (hnadj : ¬ G.Adj a b) : G.diam = 2 := by
  refine diam_eq_two_of_forall_edist_le_two (fun u v ↦ ?_) hab hnadj
  rcases eq_or_ne u v with rfl | huv; · simp
  rcases eq_or_ne u r with rfl | hur
  · exact le_of_eq_of_le (edist_eq_one_iff_adj.mpr (hr huv)) (by norm_num)
  rcases eq_or_ne v r with rfl | hvr
  · exact le_of_eq_of_le (edist_eq_one_iff_adj.mpr (hr huv.symm).symm) (by norm_num)
  exact le_trans (Walk.cons (hr hur.symm).symm (Walk.cons (hr hvr.symm) .nil)).edist_le (by simp)

/-- Every graph in `IsDissipatingDiam2` dissipates (`d(G) < ∞`). -/
theorem IsDissipatingDiam2.dissipates {V : Type*} {G : SimpleGraph V}
    (h : IsDissipatingDiam2 G) : Dissipates G := by
  rcases h with h | h | ⟨n, _, h⟩ | h | h | ⟨n, _, h⟩ <;> obtain ⟨e⟩ := h
  · exact dissipates_of_iso_eq e dissipationNumber_cycleGraph_four
  · exact dissipates_of_iso_eq e dissipationNumber_bowtieGraph
  · exact dissipates_of_iso e (dissipates_starGraph n)
  · exact dissipates_of_iso_eq e dissipationNumber_diamondGraph
  · exact dissipates_of_iso_eq e dissipationNumber_diagSquareLeaf
  · exact dissipates_of_iso e (dissipates_triStarLeaves n)

/-- Every graph in `IsDissipatingDiam2` has diameter `2`. -/
theorem IsDissipatingDiam2.diam_eq_two {V : Type*} {G : SimpleGraph V}
    (h : IsDissipatingDiam2 G) : G.diam = 2 := by
  rcases h with h | h | ⟨n, hn, h⟩ | h | h | ⟨n, hn, h⟩ <;> obtain ⟨e⟩ := h <;> rw [iso_diam_eq e]
  · refine diam_eq_two_of_forall_edist_le_two (fun u v ↦ ?_)
      (by decide : (0 : Fin 4) ≠ 2) (by decide)
    have h2 : ∀ a b : Fin 4, (cycleGraph 4).Adj a b ∨
        ∃ c : Fin 4, (cycleGraph 4).Adj a c ∧ (cycleGraph 4).Adj c b := by decide
    rcases h2 u v with h | ⟨c, h1, h2⟩
    exacts [le_of_eq_of_le (edist_eq_one_iff_adj.mpr h) (by norm_num),
      le_trans (Walk.cons h1 (Walk.cons h2 .nil)).edist_le (by simp)]
  · exact diam_eq_two_of_isUniversal (r := (2 : Fin 5))
      (fun v hv ↦ by fin_cases v <;> first | exact (hv rfl).elim | decide)
      (by decide : (0 : Fin 5) ≠ 3) (by decide)
  · exact diam_eq_two_of_isUniversal (r := (0 : Fin (n + 1))) isUniversal_starGraph_self
      (a := ⟨1, by omega⟩) (b := ⟨2, by omega⟩) (by simp [Fin.ext_iff])
      (by simp [starGraph_adj, Fin.ext_iff])
  · exact diam_eq_two_of_isUniversal (r := (1 : Fin 4))
      (fun v hv ↦ by fin_cases v <;> first | exact (hv rfl).elim | decide)
      (by decide : (0 : Fin 4) ≠ 3) (by decide)
  · exact diam_eq_two_of_isUniversal (r := (0 : Fin 5))
      (fun v hv ↦ by fin_cases v <;> first | exact (hv rfl).elim | decide)
      (by decide : (1 : Fin 5) ≠ 3) (by decide)
  · refine diam_eq_two_of_isUniversal (r := (0 : Fin (n + 3))) (fun v hv ↦ ⟨hv, ?_⟩)
      (a := ⟨1, by omega⟩) (b := ⟨3, by omega⟩) (by simp [Fin.ext_iff])
      (by simp [triStarLeaves_adj, Fin.ext_iff])
    by_cases hv3 : v.val < 3
    exacts [Or.inl ⟨by simp, hv3⟩, Or.inr (Or.inl ⟨rfl, by omega⟩)]

end Families

/-! ### 2. Diameter-2 Metric Helpers and Small Subgraph Embeddings -/

section Helpers

private local instance instDecidableRelK23 :
    DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj := fun a b ↦
  inferInstanceAs (Decidable (a.isLeft ∧ b.isRight ∨ a.isRight ∧ b.isLeft))

private lemma diam_two_facts {V : Type*} [Nonempty V] {G : SimpleGraph V} (hdiam : G.diam = 2) :
    G.Connected ∧ (∀ u v : V, G.edist u v ≤ 2) ∧ (∀ u v : V, G.dist u v ≤ 2) ∧
      ∃ a b r : V, a ≠ b ∧ ¬ G.Adj a b ∧ G.Adj a r ∧ G.Adj b r := by
  have hed_ne : G.ediam ≠ ⊤ := ediam_ne_top_of_diam_ne_zero (by rw [hdiam]; decide)
  have hed2 : G.ediam = 2 := by rw [← natCast_diam_eq_ediam_iff.mpr hed_ne, hdiam]; norm_num
  obtain ⟨a, b, hab⟩ := exists_edist_eq_ediam_of_ne_top hed_ne; rw [hed2] at hab
  obtain ⟨hne, hnadj, r, har, hbr⟩ := edist_eq_two_iff.mp hab
  exact ⟨connected_of_ediam_ne_top hed_ne, fun _ _ ↦ hed2 ▸ edist_le_ediam,
    fun _ _ ↦ hdiam ▸ dist_le_diam hed_ne, a, b, r, hne, hnadj, har, hbr⟩

private lemma common_neighbor_of_edist_le_two {V : Type*} {G : SimpleGraph V}
    (hle : ∀ u v : V, G.edist u v ≤ 2) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ∃ x : V, G.Adj u x ∧ G.Adj v x := by
  have hed : G.edist u v = 2 := le_antisymm (hle u v) <| by
    by_contra! hlt
    rcases edist_le_one_iff_adj_or_eq.mp
      (Order.le_of_lt_add_one (by simpa [one_add_one_eq_two] using hlt)) with h | rfl
    exacts [hnadj h, hne rfl]
  exact (edist_eq_two_iff.mp hed).2.2

private lemma inj_of_lt {k : ℕ} {V : Type*} {f : Fin k → V}
    (h : ∀ i j : Fin k, i < j → f i ≠ f j) : Function.Injective f := fun i j hij ↦ by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  exacts [absurd hij (h i j hlt), rfl, absurd hij.symm (h j i hgt)]

private lemma ie {V : Type*} {G : SimpleGraph V} {a b : V} {P : Prop} (h : G.Adj a b) (hp : P) :
    a ≠ b ∧ (G.Adj a b ↔ P) := ⟨h.ne, ⟨fun _ ↦ hp, fun _ ↦ h⟩⟩

private lemma inp {V : Type*} {G : SimpleGraph V} {a b : V} {P : Prop}
    (hne : a ≠ b) (h : ¬ G.Adj a b) (hp : ¬ P) : a ≠ b ∧ (G.Adj a b ↔ P) :=
  ⟨hne, ⟨fun hadj ↦ absurd hadj h, fun p ↦ absurd p hp⟩⟩

private lemma iso_of_fin {k : ℕ} {V : Type*} {G : SimpleGraph V} {H : SimpleGraph (Fin k)}
    (f : Fin k → V) (hsurj : ∀ u : V, ∃ i : Fin k, f i = u)
    (h : ∀ i j : Fin k, i < j → f i ≠ f j ∧ (G.Adj (f i) (f j) ↔ H.Adj i j)) :
    Nonempty (G ≃g H) := by
  refine ⟨(⟨Equiv.ofBijective f ⟨inj_of_lt fun i j hij ↦ (h i j hij).1, hsurj⟩,
    fun {i j} ↦ ?_⟩ : H ≃g G).symm⟩
  change G.Adj (f i) (f j) ↔ H.Adj i j
  rcases lt_trichotomy i j with hij | rfl | hji
  exacts [(h i j hij).2, by simp, by simpa only [adj_comm] using (h j i hji).2]

private lemma ep {V : Type*} {G : SimpleGraph V} {a b : V} {P : Prop} (h : G.Adj a b) :
    a ≠ b ∧ (P → G.Adj a b) := ⟨h.ne, fun _ ↦ h⟩

private lemma np {V : Type*} {G : SimpleGraph V} {a b : V} {P : Prop}
    (hne : a ≠ b) (hp : ¬ P) : a ≠ b ∧ (P → G.Adj a b) := ⟨hne, fun h ↦ absurd h hp⟩

private lemma copy_of_fin {k : ℕ} {H : SimpleGraph (Fin k)} {V : Type*} {G : SimpleGraph V}
    (f : Fin k → V) (h : ∀ i j : Fin k, i < j → f i ≠ f j ∧ (H.Adj i j → G.Adj (f i) (f j))) :
    H ⊑ G :=
  ⟨⟨⟨f, fun {i j} hadj ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    exacts [(h i j hij).2 hadj, (H.loopless.irrefl _ hadj).elim,
      ((h j i hji).2 hadj.symm).symm]⟩, inj_of_lt fun i j hij ↦ (h i j hij).1⟩⟩

private lemma inf_acc_c5 {V : Type*} {G : SimpleGraph V} (h : cycleGraph 5 ⊑ G) :
    dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) :=
  infinite_and_accumulates_of_isSnipped_cycleFive (IsContained.isSnippedSubgraph h)

private lemma inf_acc_k23 {V : Type*} {G : SimpleGraph V}
    (h : completeBipartiteGraph (Fin 2) (Fin 3) ⊑ G) :
    dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) :=
  infinite_and_accumulates_of_isSnipped_k23 (IsContained.isSnippedSubgraph h)

private lemma copy_c4 {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ : V}
    (h02 : v₀ ≠ v₂) (h13 : v₁ ≠ v₃)
    (e01 : G.Adj v₀ v₁) (e12 : G.Adj v₁ v₂) (e23 : G.Adj v₂ v₃) (e30 : G.Adj v₃ v₀) :
    cycleGraph 4 ⊑ G :=
  copy_of_fin ![v₀, v₁, v₂, v₃] fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
    all_goals dsimp; first
      | exact ep e01 | exact ep e12 | exact ep e23 | exact ep e30.symm
      | exact np h02 (by decide) | exact np h13 (by decide)

private lemma copy_c5 {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ : V}
    (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h24 : v₂ ≠ v₄)
    (e01 : G.Adj v₀ v₁) (e12 : G.Adj v₁ v₂) (e23 : G.Adj v₂ v₃)
    (e34 : G.Adj v₃ v₄) (e40 : G.Adj v₄ v₀) : cycleGraph 5 ⊑ G :=
  copy_of_fin ![v₀, v₁, v₂, v₃, v₄] fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
    all_goals dsimp; first
      | exact ep e01 | exact ep e12 | exact ep e23 | exact ep e34 | exact ep e40.symm
      | exact np h02 (by decide) | exact np h03 (by decide) | exact np h13 (by decide)
      | exact np h14 (by decide) | exact np h24 (by decide)

private lemma inf_acc_c6 {V : Type*} {G : SimpleGraph V} (v₀ v₁ v₂ v₃ v₄ v₅ : V)
    (hinj : ∀ i j : Fin 6, i < j → ![v₀, v₁, v₂, v₃, v₄, v₅] i ≠ ![v₀, v₁, v₂, v₃, v₄, v₅] j)
    (e01 : G.Adj v₀ v₁) (e12 : G.Adj v₁ v₂) (e23 : G.Adj v₂ v₃)
    (e34 : G.Adj v₃ v₄) (e45 : G.Adj v₄ v₅) (e50 : G.Adj v₅ v₀) :
    dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) :=
  infinite_and_accumulates_of_isSnipped_cycleGraph_of_le (n := 6) (by decide)
    (IsContained.isSnippedSubgraph (copy_of_fin ![v₀, v₁, v₂, v₃, v₄, v₅] fun i j hij ↦
      ⟨hinj i j hij, fun h ↦ by
        fin_cases i <;> fin_cases j <;> try (exfalso; revert hij h; decide)
        all_goals first
          | exact e01 | exact e12 | exact e23 | exact e34 | exact e45 | exact e50.symm⟩))

private lemma copy_k23 {V : Type*} {G : SimpleGraph V} {a₀ a₁ b₀ b₁ b₂ : V}
    (ha : a₀ ≠ a₁) (hb01 : b₀ ≠ b₁) (hb02 : b₀ ≠ b₂) (hb12 : b₁ ≠ b₂)
    (e00 : G.Adj a₀ b₀) (e01 : G.Adj a₀ b₁) (e02 : G.Adj a₀ b₂)
    (e10 : G.Adj a₁ b₀) (e11 : G.Adj a₁ b₁) (e12 : G.Adj a₁ b₂) :
    completeBipartiteGraph (Fin 2) (Fin 3) ⊑ G := by
  let idx : Fin 2 ⊕ Fin 3 → Fin 5
    | .inl i => ⟨i.1, by omega⟩ | .inr j => ⟨j.1 + 2, by omega⟩
  have hinj : Function.Injective ![a₀, a₁, b₀, b₁, b₂] := inj_of_lt fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
    all_goals dsimp; first
      | exact ha | exact e00.ne | exact e01.ne | exact e02.ne | exact e10.ne | exact e11.ne
      | exact e12.ne | exact hb01 | exact hb02 | exact hb12
  refine ⟨⟨⟨![a₀, a₁, b₀, b₁, b₂] ∘ idx, fun {x y} h ↦ ?_⟩, hinj.comp (by decide)⟩⟩
  rcases x with x | x <;> rcases y with y | y <;> fin_cases x <;> fin_cases y <;>
    try (exfalso; revert h; decide)
  all_goals first
    | exact e00 | exact e00.symm | exact e01 | exact e01.symm | exact e02 | exact e02.symm
    | exact e10 | exact e10.symm | exact e11 | exact e11.symm | exact e12 | exact e12.symm

private lemma inf_acc_graphIV {V : Type*} {G : SimpleGraph V} (u : Fin 4 → V) {w' : V}
    (hk4 : ∀ i j : Fin 4, i ≠ j → G.Adj (u i) (u j))
    (hw' : w' ∉ Set.range u) (hu0w : G.Adj (u 0) w') :
    dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) :=
  infinite_and_accumulates_of_isSnipped_graphIV (IsContained.isSnippedSubgraph
    (copy_of_fin ![u 0, u 1, u 2, u 3, w'] fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
      all_goals dsimp; first
        | exact ep (hk4 _ _ (by decide)) | exact ep hu0w
        | exact np (fun h ↦ hw' ⟨_, h⟩) (by decide)))

private lemma inf_acc_bugGraph {V : Type*} {G : SimpleGraph V} (u : Fin 4 → V) {x₁ x₂ : V}
    (hu : Function.Injective u) (u01 : G.Adj (u 0) (u 1)) (u12 : G.Adj (u 1) (u 2))
    (u23 : G.Adj (u 2) (u 3)) (u30 : G.Adj (u 3) (u 0))
    (hx₁ : x₁ ∉ Set.range u) (hx₂ : x₂ ∉ Set.range u) (hx₁₂ : x₁ ≠ x₂)
    (ux1 : G.Adj (u 0) x₁) (ux2 : G.Adj (u 0) x₂) :
    dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) :=
  infinite_and_accumulates_of_isSnipped_bugGraph (IsContained.isSnippedSubgraph
    (copy_of_fin ![u 0, u 1, u 2, u 3, x₁, x₂] fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
      all_goals dsimp; first
        | exact ep u01 | exact ep u12 | exact ep u23 | exact ep u30.symm
        | exact ep ux1 | exact ep ux2 | exact np (hu.ne (by decide)) (by decide)
        | exact np (fun h ↦ hx₁ ⟨_, h⟩) (by decide) | exact np (fun h ↦ hx₂ ⟨_, h⟩) (by decide)
        | exact np hx₁₂ (by decide)))

private lemma inf_acc_graphVIII {V : Type*} {G : SimpleGraph V} (t : Fin 3 → V) {y z w : V}
    (hk3 : ∀ i j : Fin 3, i ≠ j → G.Adj (t i) (t j))
    (hy : y ∉ Set.range t) (hz : z ∉ Set.range t) (hw : w ∉ Set.range t)
    (hwy : w ≠ y) (hwz : w ≠ z)
    (e0y : G.Adj (t 0) y) (e0z : G.Adj (t 0) z) (eyz : G.Adj y z) (e0w : G.Adj (t 0) w) :
    dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) :=
  infinite_and_accumulates_of_isSnipped_graphVIII (IsContained.isSnippedSubgraph
    (copy_of_fin ![t 0, t 1, t 2, y, z, w] fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
      all_goals dsimp; first
        | exact ep (hk3 _ _ (by decide)) | exact ep e0y | exact ep e0z | exact ep eyz
        | exact ep e0w | exact np (fun h ↦ hy ⟨_, h⟩) (by decide)
        | exact np (fun h ↦ hz ⟨_, h⟩) (by decide) | exact np (fun h ↦ hw ⟨_, h⟩) (by decide)
        | exact np hwy.symm (by decide) | exact np hwz.symm (by decide)))

end Helpers

/-! ### 3. Acyclic Diameter-2 Case (`G.IsAcyclic`) -/

section AcyclicCase

private lemma isPath_three {V : Type*} {G : SimpleGraph V} {u₁ u₂ u₃ u₄ : V}
    (e12 : G.Adj u₁ u₂) (e23 : G.Adj u₂ u₃) (e34 : G.Adj u₃ u₄)
    (h13 : u₁ ≠ u₃) (h14 : u₁ ≠ u₄) (h24 : u₂ ≠ u₄) :
    (Walk.cons e12 (Walk.cons e23 (Walk.cons e34 .nil))).IsPath := by
  rw [Walk.isPath_def]; simp [Walk.support_cons, e12.ne, h13, h14, e23.ne, h24, e34.ne]

private lemma diam2_acyclic {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hdiam : G.diam = 2) (hacyc : G.IsAcyclic) : IsDissipatingDiam2 G := by
  obtain ⟨hconn, hle, hdist, a, b, r, hab, _, har, hbr⟩ := diam_two_facts hdiam
  have htree : G.IsTree := ⟨hconn, hacyc⟩
  have hno3 : ∀ {u v : V} (p : G.Walk u v), p.IsPath → p.length = 3 → False :=
    fun {u v} p hp hl ↦ by
      obtain ⟨q, hq, hql⟩ := hconn.exists_path_of_dist u v
      have := hdist u v; rw [(htree.existsUnique_path u v).unique hq hp, hl] at hql; omega
  have huniv : G.IsUniversal r := fun v hrv ↦ by
    by_contra hnadj
    obtain ⟨x, hrx, hvx⟩ := common_neighbor_of_edist_le_two hle hrv hnadj
    by_cases hxa : x = a
    · subst hxa; exact hno3 _ (isPath_three hbr har.symm hvx.symm hab.symm
        (fun h ↦ hnadj (h ▸ hbr.symm)) hrv) rfl
    · exact hno3 _ (isPath_three har hrx hvx.symm (Ne.symm hxa)
        (fun h ↦ hnadj (h ▸ har.symm)) hrv) rfl
  have hstar : G = starGraph r :=
    eq_starGraph_of_isUniversal_of_cliqueFree_three huniv hacyc.cliqueFree_three
  let _ := Fintype.ofFinite V
  have h3 : 3 ≤ Fintype.card V := by
    simpa using Fintype.card_le_of_injective ![a, b, r] (inj_of_lt fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
      all_goals first | exact hab | exact har.ne | exact hbr.ne)
  let n := Fintype.card V - 1
  let e : V ≃ Fin (n + 1) :=
    let e₀ := (Fintype.equivFin V).trans (finCongr (by omega))
    e₀.trans (Equiv.swap (e₀ r) 0)
  have her : e r = 0 := by simp [e]
  refine Or.inr <| Or.inr <| Or.inl ⟨n, by omega,
    ⟨{ toEquiv := e, map_rel_iff' := fun {u v} ↦ ?_ }⟩⟩
  rw [hstar, starGraph_adj, starGraph_adj]
  have heu : e u = 0 ↔ u = r := by rw [← her]; exact e.apply_eq_iff_eq
  have hev : e v = 0 ↔ v = r := by rw [← her]; exact e.apply_eq_iff_eq
  simp [e.apply_eq_iff_eq, heu, hev]

end AcyclicCase

/-! ### 4. Graphs Containing `cycleGraph 4` -/

section CycleFourCase

private lemma diam2_c4_both_diag {V : Type*} {G : SimpleGraph V}
    (hle : ∀ u v : V, G.edist u v ≤ 2) {a₀ b₀ : V} (hne₀ : a₀ ≠ b₀) (hab : ¬ G.Adj a₀ b₀)
    (v : Fin 4 → V) (hk4 : ∀ i j : Fin 4, i ≠ j → G.Adj (v i) (v j)) :
    dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) := by
  obtain ⟨w, hw⟩ : ∃ w : V, w ∉ Set.range v := by
    by_contra! hall; obtain ⟨i, rfl⟩ := hall a₀; obtain ⟨j, rfl⟩ := hall b₀
    exact hab (hk4 i j fun h ↦ hne₀ (congrArg v h))
  by_cases hw0 : G.Adj (v 0) w; · exact inf_acc_graphIV v hk4 hw hw0
  obtain ⟨x, hv0x, hwx⟩ := common_neighbor_of_edist_le_two hle (fun h ↦ hw ⟨0, h⟩) hw0
  by_cases hx : x ∈ Set.range v
  · obtain ⟨i, rfl⟩ := hx; let σ : Fin 4 ≃ Fin 4 := Equiv.swap 0 i
    refine inf_acc_graphIV (v ∘ σ)
      (fun j k hjk ↦ hk4 _ _ (fun h ↦ hjk (σ.injective h))) (fun ⟨j, hj⟩ ↦ hw ⟨σ j, hj⟩) ?_
    change G.Adj (v (σ 0)) w; rw [Equiv.swap_apply_left]; exact hwx.symm
  · exact inf_acc_graphIV v hk4 hx hv0x

private lemma diam2_c4_no_diag_adj {V : Type*} {G : SimpleGraph V}
    (hle : ∀ u v : V, G.edist u v ≤ 2) (v : Fin 4 → V) (hv : Function.Injective v)
    (hcyc : ∀ i : Fin 4, G.Adj (v i) (v (i + 1))) (nd02 : ¬ G.Adj (v 0) (v 2))
    {w : V} (hw : w ∉ Set.range v) (hw0 : G.Adj w (v 0)) :
    dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) := by
  have e01 := hcyc 0; have e12 := hcyc 1; have e23 := hcyc 2; have e30 := hcyc 3
  have hwne : ∀ i : Fin 4, w ≠ v i := fun i h ↦ hw ⟨i, h.symm⟩
  by_cases hw1 : G.Adj w (v 1)
  · exact inf_acc_c5 (copy_c5 (hv.ne (by decide)) (hv.ne (by decide)) (hwne 2) (hwne 3)
      (hv.ne (by decide)) hw0.symm hw1 e12 e23 e30)
  by_cases hw3 : G.Adj w (v 3)
  · exact inf_acc_c5 (copy_c5 (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide))
      (hwne 1).symm (hwne 2).symm e01 e12 e23 hw3.symm hw0)
  by_cases hw2 : G.Adj w (v 2)
  · exact inf_acc_k23 (copy_k23 (hv.ne (by decide)) (hv.ne (by decide)) (hwne 1).symm
      (hwne 3).symm e01 e30.symm hw0.symm e12.symm e23 hw2.symm)
  obtain ⟨x, hwx, hv2x⟩ := common_neighbor_of_edist_le_two hle (hwne 2) hw2
  have hx : x ∉ Set.range v := by
    rintro ⟨i, rfl⟩; fin_cases i <;> first
      | exact nd02 hv2x.symm | exact hw1 hwx | exact G.loopless.irrefl _ hv2x | exact hw3 hwx
  exact inf_acc_c5 (copy_c5 (fun h ↦ hx ⟨0, h⟩) (hv.ne (by decide)) (hwne 2) (hwne 3)
    (fun h ↦ hx ⟨3, h.symm⟩) hw0.symm hwx hv2x.symm e23 e30)

private lemma diam2_c4_no_diag {V : Type*} {G : SimpleGraph V}
    (hle : ∀ u v : V, G.edist u v ≤ 2) (v : Fin 4 → V) (hv : Function.Injective v)
    (hcyc : ∀ i : Fin 4, G.Adj (v i) (v (i + 1)))
    (nd02 : ¬ G.Adj (v 0) (v 2)) (nd13 : ¬ G.Adj (v 1) (v 3)) :
    (dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5)) ∨
      (Dissipates G ∧ IsDissipatingDiam2 G) := by
  have e01 := hcyc 0; have e12 := hcyc 1; have e23 := hcyc 2; have e30 := hcyc 3
  by_cases hall : ∀ w : V, w ∈ Set.range v
  · right
    have his : IsDissipatingDiam2 G := Or.inl <| iso_of_fin v hall fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
      all_goals first
        | exact ie e01 (by decide) | exact ie e30.symm (by decide) | exact ie e12 (by decide)
        | exact ie e23 (by decide) | exact inp (hv.ne (by decide)) nd02 (by decide)
        | exact inp (hv.ne (by decide)) nd13 (by decide)
    exact ⟨his.dissipates, his⟩
  push Not at hall; obtain ⟨w, hw⟩ := hall; left
  have rot : ∀ k : Fin 4, ¬ G.Adj (v k) (v (k + 2)) → G.Adj w (v k) →
      dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) := fun k hnd hwk ↦
    diam2_c4_no_diag_adj hle (fun i ↦ v (i + k)) (hv.comp (add_left_injective k))
      (fun i ↦ by simpa only [add_right_comm] using hcyc (i + k))
      (by simpa only [zero_add, add_comm 2 k] using hnd)
      (fun ⟨i, hi⟩ ↦ hw ⟨i + k, hi⟩) (by simpa only [zero_add] using hwk)
  by_cases hw0 : G.Adj w (v 0); · exact rot 0 nd02 hw0
  by_cases hw1 : G.Adj w (v 1); · exact rot 1 nd13 hw1
  by_cases hw2 : G.Adj w (v 2); · exact rot 2 (fun h ↦ nd02 h.symm) hw2
  by_cases hw3 : G.Adj w (v 3); · exact rot 3 (fun h ↦ nd13 h.symm) hw3
  obtain ⟨x, hwx, hv0x⟩ := common_neighbor_of_edist_le_two hle (fun h ↦ hw ⟨0, h.symm⟩) hw0
  obtain ⟨y, hwy, hv2y⟩ := common_neighbor_of_edist_le_two hle (fun h ↦ hw ⟨2, h.symm⟩) hw2
  have hx : x ∉ Set.range v := by
    rintro ⟨i, rfl⟩; fin_cases i <;> first
      | exact G.loopless.irrefl _ hv0x | exact hw1 hwx | exact nd02 hv0x | exact hw3 hwx
  have hy : y ∉ Set.range v := by
    rintro ⟨i, rfl⟩; fin_cases i <;> first
      | exact nd02 hv2y.symm | exact hw1 hwy | exact G.loopless.irrefl _ hv2y | exact hw3 hwy
  by_cases hxy : x = y
  · subst hxy; exact inf_acc_k23 (copy_k23 (hv.ne (by decide)) (hv.ne (by decide))
      (fun h ↦ hx ⟨1, h⟩) (fun h ↦ hx ⟨3, h⟩) e01 e30.symm hv0x e12.symm e23 hv2y)
  · refine inf_acc_c6 (v 0) x w y (v 2) (v 1) (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
      all_goals dsimp; first
        | exact hv.ne (by decide) | exact fun h ↦ hw ⟨_, h⟩ | exact fun h ↦ hw ⟨_, h.symm⟩
        | exact fun h ↦ hx ⟨_, h⟩ | exact fun h ↦ hx ⟨_, h.symm⟩
        | exact fun h ↦ hy ⟨_, h⟩ | exact fun h ↦ hy ⟨_, h.symm⟩
        | exact hwx.ne.symm | exact hwy.ne | exact hxy)
      hv0x hwx.symm hwy hv2y.symm e12.symm e01.symm

private lemma diam2_c4_one_diag_iso_leaf {V : Type*} {G : SimpleGraph V}
    (v : Fin 4 → V) (hv : Function.Injective v)
    (hcyc : ∀ i : Fin 4, G.Adj (v i) (v (i + 1)))
    (d02 : G.Adj (v 0) (v 2)) (nd13 : ¬ G.Adj (v 1) (v 3))
    {w : V} (hw : w ∉ Set.range v) (hall : ∀ u : V, u ∈ Set.range v ∨ u = w)
    (ew0 : G.Adj w (v 0)) (nw1 : ¬ G.Adj w (v 1)) (nw2 : ¬ G.Adj w (v 2))
    (nw3 : ¬ G.Adj w (v 3)) : Dissipates G ∧ IsDissipatingDiam2 G := by
  have e01 := hcyc 0; have e12 := hcyc 1; have e23 := hcyc 2; have e30 := hcyc 3
  let f : Fin 5 → V := ![v 0, v 1, v 2, v 3, w]
  have his : IsDissipatingDiam2 G := Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <|
    iso_of_fin f (fun u ↦ by
      rcases hall u with ⟨i, rfl⟩ | rfl
      · fin_cases i; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
      · exact ⟨4, rfl⟩) fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
      all_goals dsimp [f]; first
        | exact ie e01 (by decide) | exact ie d02 (by decide) | exact ie e30.symm (by decide)
        | exact ie ew0.symm (by decide) | exact ie e12 (by decide) | exact ie e23 (by decide)
        | exact inp (hv.ne (by decide)) nd13 (by decide)
        | exact inp (fun h ↦ hw ⟨_, h⟩) (mt Adj.symm nw1) (by decide)
        | exact inp (fun h ↦ hw ⟨_, h⟩) (mt Adj.symm nw2) (by decide)
        | exact inp (fun h ↦ hw ⟨_, h⟩) (mt Adj.symm nw3) (by decide)
  exact ⟨his.dissipates, his⟩

private lemma diam2_c4_one_diag {V : Type*} {G : SimpleGraph V}
    (hle : ∀ u v : V, G.edist u v ≤ 2) (v : Fin 4 → V) (hv : Function.Injective v)
    (hcyc : ∀ i : Fin 4, G.Adj (v i) (v (i + 1)))
    (d02 : G.Adj (v 0) (v 2)) (nd13 : ¬ G.Adj (v 1) (v 3)) :
    (dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5)) ∨
      (Dissipates G ∧ IsDissipatingDiam2 G) := by
  have e01 := hcyc 0; have e12 := hcyc 1; have e23 := hcyc 2; have e30 := hcyc 3
  by_cases hall : ∀ w : V, w ∈ Set.range v
  · right
    let f : Fin 4 → V := v ∘ ![(1 : Fin 4), 0, 2, 3]
    have his : IsDissipatingDiam2 G := Or.inr <| Or.inr <| Or.inr <| Or.inl <|
      iso_of_fin f (fun u ↦ by
        obtain ⟨i, rfl⟩ := hall u; fin_cases i; exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩])
        fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
          all_goals dsimp [f]; first
            | exact ie e01.symm (by decide) | exact ie e12 (by decide) | exact ie d02 (by decide)
            | exact ie e30.symm (by decide) | exact ie e23 (by decide)
            | exact inp (hv.ne (by decide)) nd13 (by decide)
    exact ⟨his.dissipates, his⟩
  push Not at hall
  by_cases hmid : ∃ u : V, u ∉ Set.range v ∧ (G.Adj u (v 1) ∨ G.Adj u (v 3))
  · left
    have rotAdj : ∀ k : Fin 4, ¬ G.Adj (v k) (v (k + 2)) → ∀ u ∉ Set.range v, G.Adj u (v k) →
        dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) := fun k hnd u hu hwk ↦
      diam2_c4_no_diag_adj hle (fun i ↦ v (i + k)) (hv.comp (add_left_injective k))
        (fun i ↦ by simpa only [add_right_comm] using hcyc (i + k))
        (by simpa only [zero_add, add_comm 2 k] using hnd)
        (fun ⟨i, hi⟩ ↦ hu ⟨i + k, hi⟩) (by simpa only [zero_add] using hwk)
    rcases hmid with ⟨u, hu, hu1 | hu3⟩
    exacts [rotAdj 1 nd13 u hu hu1, rotAdj 3 (fun h ↦ nd13 h.symm) u hu hu3]
  push Not at hmid
  have hcov : ∀ u : V, u ∉ Set.range v → G.Adj u (v 0) ∨ G.Adj u (v 2) := fun u hu ↦ by
    obtain ⟨x, hux, hv1x⟩ := common_neighbor_of_edist_le_two hle
      (fun h ↦ hu ⟨1, h.symm⟩) (hmid u hu).1
    by_cases hx : x ∈ Set.range v
    · obtain ⟨i, rfl⟩ := hx; fin_cases i
      exacts [Or.inl hux, (G.loopless.irrefl _ hv1x).elim, Or.inr hux, (nd13 hv1x).elim]
    · exact ((hmid x hx).1 hv1x.symm).elim
  by_cases hboth : ∃ u : V, u ∉ Set.range v ∧ G.Adj u (v 0) ∧ G.Adj u (v 2)
  · left; obtain ⟨u, hu, hu0, hu2⟩ := hboth
    exact inf_acc_k23 (copy_k23 (hv.ne (by decide)) (hv.ne (by decide))
      (fun h ↦ hu ⟨1, h⟩) (fun h ↦ hu ⟨3, h⟩) e01 e30.symm hu0.symm e12.symm e23 hu2.symm)
  push Not at hboth
  by_cases htwo : ∃ w₁ w₂ : V, w₁ ∉ Set.range v ∧ w₂ ∉ Set.range v ∧ w₁ ≠ w₂
  · left; obtain ⟨w₁, w₂, hw₁, hw₂, hw₁₂⟩ := htwo
    have hc5 : ∀ {a b : V}, a ∉ Set.range v → b ∉ Set.range v →
        G.Adj (v 0) a → G.Adj a b → G.Adj b (v 2) →
        dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) :=
      fun ha hb e0a eab eb2 ↦ inf_acc_c5 (copy_c5 (fun h ↦ hb ⟨0, h⟩) (hv.ne (by decide))
        (fun h ↦ ha ⟨2, h.symm⟩) (fun h ↦ ha ⟨3, h.symm⟩) (fun h ↦ hb ⟨3, h.symm⟩)
        e0a eab eb2 e23 e30)
    have hopp : ∀ {u₁ u₂ : V}, u₁ ∉ Set.range v → u₂ ∉ Set.range v → u₁ ≠ u₂ →
        G.Adj u₁ (v 0) → ¬ G.Adj u₁ (v 2) → G.Adj u₂ (v 2) → ¬ G.Adj u₂ (v 0) →
        dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) := by
      intro u₁ u₂ hu₁ hu₂ hu₁₂ hu₁0 nu₁2 hu₂2 nu₂0
      by_cases hadj12 : G.Adj u₁ u₂; · exact hc5 hu₁ hu₂ hu₁0.symm hadj12 hu₂2
      obtain ⟨z, hz1, hz2⟩ := common_neighbor_of_edist_le_two hle hu₁₂ hadj12
      have hz : z ∉ Set.range v := by
        rintro ⟨i, rfl⟩; fin_cases i <;> first
          | exact nu₂0 hz2 | exact (hmid u₁ hu₁).1 hz1
          | exact nu₁2 hz1 | exact (hmid u₁ hu₁).2 hz1
      rcases hcov z hz with hz0 | hz2'
      exacts [hc5 hz hu₂ hz0.symm hz2.symm hu₂2, hc5 hu₁ hz hu₁0.symm hz1 hz2']
    rcases hcov w₁ hw₁ with hw₁0 | hw₁2 <;> rcases hcov w₂ hw₂ with hw₂0 | hw₂2
    · exact inf_acc_bugGraph v hv e01 e12 e23 e30 hw₁ hw₂ hw₁₂ hw₁0.symm hw₂0.symm
    · exact hopp hw₁ hw₂ hw₁₂ hw₁0 (hboth w₁ hw₁ hw₁0) hw₂2 (fun h ↦ hboth w₂ hw₂ h hw₂2)
    · exact hopp hw₂ hw₁ hw₁₂.symm hw₂0 (hboth w₂ hw₂ hw₂0) hw₁2 (fun h ↦ hboth w₁ hw₁ h hw₁2)
    · exact inf_acc_bugGraph (fun i ↦ v (i + 2)) (hv.comp (add_left_injective 2))
        e23 e30 e01 e12 (fun ⟨i, hi⟩ ↦ hw₁ ⟨i + 2, hi⟩) (fun ⟨i, hi⟩ ↦ hw₂ ⟨i + 2, hi⟩)
        hw₁₂ hw₁2.symm hw₂2.symm
  · right; push Not at htwo; obtain ⟨w, hw⟩ := hall
    have hw_all : ∀ u : V, u ∈ Set.range v ∨ u = w := fun u ↦
      by_cases Or.inl fun hu ↦ Or.inr (htwo u w hu hw)
    rcases hcov w hw with hw0 | hw2
    · exact diam2_c4_one_diag_iso_leaf v hv hcyc d02 nd13 hw hw_all
        hw0 (hmid w hw).1 (hboth w hw hw0) (hmid w hw).2
    · refine diam2_c4_one_diag_iso_leaf (fun i ↦ v (i + 2)) (hv.comp (add_left_injective 2))
        (fun i ↦ by simpa only [add_right_comm] using hcyc (i + 2))
        d02.symm (fun h ↦ nd13 h.symm) (fun ⟨i, hi⟩ ↦ hw ⟨i + 2, hi⟩)
        (fun u ↦ (hw_all u).imp (fun ⟨i, hi⟩ ↦ ⟨i - 2, by simp [hi]⟩) id)
        hw2 (hmid w hw).2 (fun h ↦ hboth w hw h hw2) (hmid w hw).1

private lemma diam2_with_c4 {V : Type*} {G : SimpleGraph V}
    (hle : ∀ u v : V, G.edist u v ≤ 2) {a₀ b₀ : V} (hne₀ : a₀ ≠ b₀) (hab : ¬ G.Adj a₀ b₀)
    (hc4 : cycleGraph 4 ⊑ G) :
    (dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5)) ∨
      (Dissipates G ∧ IsDissipatingDiam2 G) := by
  obtain ⟨f⟩ := hc4; let v : Fin 4 → V := fun i ↦ f i; have hv := f.injective
  have hcyc : ∀ i : Fin 4, G.Adj (v i) (v (i + 1)) := fun i ↦
    f.toHom.map_adj (by fin_cases i <;> decide)
  by_cases d02 : G.Adj (v 0) (v 2) <;> by_cases d13 : G.Adj (v 1) (v 3)
  · refine Or.inl (diam2_c4_both_diag hle hne₀ hab v fun i j hij ↦ ?_)
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij | exact hcyc 0 | exact d02 | exact (hcyc 3).symm
      | exact (hcyc 0).symm | exact hcyc 1 | exact d13 | exact d02.symm
      | exact (hcyc 1).symm | exact hcyc 2 | exact hcyc 3 | exact d13.symm | exact (hcyc 2).symm
  · exact diam2_c4_one_diag hle v hv hcyc d02 d13
  · refine diam2_c4_one_diag hle (fun i ↦ v (i + 1)) (hv.comp (add_left_injective 1))
      (fun i ↦ by simpa only [add_right_comm] using hcyc (i + 1)) d13 (fun h ↦ d02 h.symm)
  · exact diam2_c4_no_diag hle v hv hcyc d02 d13

end CycleFourCase

/-! ### 5. Graphs Containing `cycleGraph 3` Without `cycleGraph 4` or Longer Cycles -/

section CycleThreeCase

private lemma diam2_tri_unique_attach {V : Type*} {G : SimpleGraph V}
    (hle : ∀ u v : V, G.edist u v ≤ 2)
    (hno4 : ¬ (cycleGraph 4 ⊑ G)) (hno5 : ¬ (cycleGraph 5 ⊑ G))
    (t : Fin 3 → V) (ht : Function.Injective t)
    (hk3 : ∀ i j : Fin 3, i ≠ j → G.Adj (t i) (t j)) {x : V} (hx : x ∉ Set.range t) :
    ∃ i : Fin 3, G.Adj (t i) x ∧ ∀ j : Fin 3, j ≠ i → ¬ G.Adj (t j) x := by
  have hatMostOne : ∀ {u : V}, u ∉ Set.range t → ∀ {i j : Fin 3}, i ≠ j →
      ¬ (G.Adj (t i) u ∧ G.Adj (t j) u) := by
    intro u hu i j hij ⟨hiu, hju⟩
    have hk : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij | exact ⟨0, by decide, by decide⟩
        | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
    obtain ⟨k, hki, hkj⟩ := hk
    exact hno4 (copy_c4 (ht.ne hij) (fun h ↦ hu ⟨k, h.symm⟩) hiu hju.symm
      (hk3 j k hkj.symm) (hk3 k i hki))
  by_cases h0 : G.Adj (t 0) x; · exact ⟨0, h0, fun j hj h ↦ hatMostOne hx hj.symm ⟨h0, h⟩⟩
  by_cases h1 : G.Adj (t 1) x; · exact ⟨1, h1, fun j hj h ↦ hatMostOne hx hj.symm ⟨h1, h⟩⟩
  by_cases h2 : G.Adj (t 2) x; · exact ⟨2, h2, fun j hj h ↦ hatMostOne hx hj.symm ⟨h2, h⟩⟩
  obtain ⟨ya, haya, hxya⟩ := common_neighbor_of_edist_le_two hle (fun h ↦ hx ⟨0, h⟩) h0
  obtain ⟨yb, hbyb, hxyb⟩ := common_neighbor_of_edist_le_two hle (fun h ↦ hx ⟨1, h⟩) h1
  have hya : ya ∉ Set.range t := by rintro ⟨i, rfl⟩; fin_cases i <;>
    first | exact h0 hxya.symm | exact h1 hxya.symm | exact h2 hxya.symm
  have hyb : yb ∉ Set.range t := by rintro ⟨i, rfl⟩; fin_cases i <;>
    first | exact h0 hxyb.symm | exact h1 hxyb.symm | exact h2 hxyb.symm
  have hyab : ya ≠ yb := by
    rintro rfl; exact hatMostOne hya (by decide : (0 : Fin 3) ≠ 1) ⟨haya, hbyb⟩
  exact (hno5 (copy_c5 (fun h ↦ hx ⟨0, h⟩) (fun h ↦ hyb ⟨0, h⟩)
    hyab (fun h ↦ hya ⟨1, h.symm⟩) (fun h ↦ hx ⟨1, h.symm⟩)
    haya hxya.symm hxyb hbyb.symm (hk3 1 0 (by decide)))).elim

private lemma diam2_tri_no_cross {V : Type*} {G : SimpleGraph V}
    (hle : ∀ u v : V, G.edist u v ≤ 2)
    (hno4 : ¬ (cycleGraph 4 ⊑ G)) (hno5 : ¬ (cycleGraph 5 ⊑ G))
    (t : Fin 3 → V) (hk3 : ∀ i j : Fin 3, i ≠ j → G.Adj (t i) (t j))
    {x y : V} (hx : x ∉ Set.range t) (hy : y ∉ Set.range t) {i j : Fin 3} (hij : i ≠ j)
    (hix : G.Adj (t i) x) (hnix : ∀ k : Fin 3, k ≠ i → ¬ G.Adj (t k) x)
    (hjy : G.Adj (t j) y) (hnjy : ∀ k : Fin 3, k ≠ j → ¬ G.Adj (t k) y) : False := by
  have hxy_ne : x ≠ y := fun h ↦ hnjy i hij (h ▸ hix)
  by_cases hxy : G.Adj x y
  · exact hno4 (copy_c4 (fun h ↦ hy ⟨i, h⟩) (fun h ↦ hx ⟨j, h.symm⟩)
      hix hxy hjy.symm (hk3 j i hij.symm))
  obtain ⟨z, hxz, hyz⟩ := common_neighbor_of_edist_le_two hle hxy_ne hxy
  have hz : z ∉ Set.range t := by
    rintro ⟨k, rfl⟩; by_cases hki : k = i
    · subst hki; exact hnjy k hij hyz.symm
    · exact hnix k hki hxz.symm
  exact hno5 (copy_c5 (fun h ↦ hz ⟨i, h⟩) (fun h ↦ hy ⟨i, h⟩) hxy_ne
    (fun h ↦ hx ⟨j, h.symm⟩) (fun h ↦ hz ⟨j, h.symm⟩)
    hix hxz hyz.symm hjy.symm (hk3 j i hij.symm))

private lemma diam2_tri_anchored {V : Type*} [Finite V] {G : SimpleGraph V} (t : Fin 3 → V)
    (hk3 : ∀ i j : Fin 3, i ≠ j → G.Adj (t i) (t j)) (hex : ∃ x₀ : V, x₀ ∉ Set.range t)
    (hanc : ∀ x : V, x ∉ Set.range t → G.Adj (t 0) x ∧ ∀ i : Fin 3, i ≠ 0 → ¬ G.Adj (t i) x) :
    (dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5)) ∨
      (Dissipates G ∧ IsDissipatingDiam2 G) := by
  by_cases hedge : ∃ y z : V, y ∉ Set.range t ∧ z ∉ Set.range t ∧ G.Adj y z
  · obtain ⟨y, z, hy, hz, hyz⟩ := hedge
    by_cases hthird : ∃ w : V, w ∉ Set.range t ∧ w ≠ y ∧ w ≠ z
    · left; obtain ⟨w, hw, hwy, hwz⟩ := hthird
      exact inf_acc_graphVIII t hk3 hy hz hw hwy hwz
        (hanc y hy).1 (hanc z hz).1 hyz (hanc w hw).1
    · right; push Not at hthird
      let f : Fin 5 → V := ![t 1, t 2, t 0, y, z]
      have his : IsDissipatingDiam2 G := Or.inr <| Or.inl <| iso_of_fin f (fun u ↦ by
        by_cases hu : u ∈ Set.range t
        · obtain ⟨i, rfl⟩ := hu; fin_cases i; exacts [⟨2, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
        · by_cases huy : u = y; · exact ⟨3, huy.symm⟩
          exact ⟨4, (hthird u hu huy).symm⟩) fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
        all_goals dsimp [f]; first
          | exact ie (hk3 _ _ (by decide)) (by decide)
          | exact ie (hanc y hy).1 (by decide) | exact ie hyz (by decide)
          | exact ie (hanc z hz).1 (by decide)
          | exact inp (fun h ↦ hy ⟨_, h⟩) ((hanc y hy).2 _ (by decide)) (by decide)
          | exact inp (fun h ↦ hz ⟨_, h⟩) ((hanc z hz).2 _ (by decide)) (by decide)
      exact ⟨his.dissipates, his⟩
  · right; push Not at hedge; classical
    let R := {x : V // x ∉ Set.range t}; let _ := Fintype.ofFinite R; let n := Fintype.card R
    have hn : 1 ≤ n := by obtain ⟨x₀, hx₀⟩ := hex; exact Fintype.card_pos_iff.mpr ⟨⟨x₀, hx₀⟩⟩
    let eR : Fin n ≃ R := (Fintype.equivFin R).symm
    let toV : Fin (n + 3) → V := fun i ↦
      if h : i.val < 3 then t ⟨i.val, h⟩ else (eR ⟨i.val - 3, by omega⟩).1
    have hlt3 : ∀ (i : Fin (n + 3)) (hi : i.val < 3), toV i = t ⟨i.val, hi⟩ :=
      fun i hi ↦ by simp only [toV]; split_ifs; rfl
    have hge3 : ∀ (i : Fin (n + 3)) (hi : 3 ≤ i.val), toV i = (eR ⟨i.val - 3, by omega⟩).1 :=
      fun i hi ↦ by simp only [toV]; split_ifs <;> first | omega | rfl
    have hna : ∀ {i j : Fin (n + 3)}, i.val ≠ 0 → 3 ≤ j.val → ¬ (triStarLeaves n).Adj i j := by
      rintro i j hi0 hj3 ⟨_, ⟨_, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
      exacts [by omega, hi0 (Fin.val_zero _), by simp at hj3]
    have his : IsDissipatingDiam2 G := Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      ⟨n, hn, iso_of_fin toV
        (fun u ↦ by
          by_cases hu : u ∈ Set.range t
          · obtain ⟨i, rfl⟩ := hu; exact ⟨⟨i.val, by omega⟩, hlt3 ⟨i.val, by omega⟩ i.isLt⟩
          · let k := eR.symm ⟨u, hu⟩
            refine ⟨⟨k.val + 3, by omega⟩, ?_⟩; rw [hge3 _ (by dsimp; omega)]; simp [k])
        fun i j hij ↦ by
          have hv := Fin.val_strictMono hij
          by_cases hj3 : j.val < 3
          · rw [hlt3 i (by omega), hlt3 j hj3]
            exact ie (hk3 _ _ (Fin.ne_of_val_ne (by dsimp; omega)))
              ⟨hij.ne, Or.inl ⟨by omega, hj3⟩⟩
          · have hj' : 3 ≤ j.val := by omega
            have hmem := (eR ⟨j.val - 3, by omega⟩).2; rw [hge3 j hj']
            by_cases hi3 : i.val < 3
            · rw [hlt3 i hi3]
              by_cases hi0 : i.val = 0
              · rw [show (⟨i.val, hi3⟩ : Fin 3) = 0 from Fin.ext hi0]
                exact ie (hanc _ hmem).1 ⟨hij.ne, Or.inr (Or.inl ⟨Fin.ext hi0, hj'⟩)⟩
              · exact inp (fun h ↦ hmem ⟨_, h⟩) ((hanc _ hmem).2 _ (Fin.ne_of_val_ne hi0))
                  (hna hi0 hj')
            · rw [hge3 i (by omega)]
              refine inp (fun h ↦ ?_) (hedge _ _ (eR _).2 hmem) (hna (by omega) hj')
              have := congrArg Fin.val (eR.injective (Subtype.ext h)); dsimp at this; omega⟩
    exact ⟨his.dissipates, his⟩

private lemma diam2_with_c3 {V : Type*} [Finite V] {G : SimpleGraph V}
    (hle : ∀ u v : V, G.edist u v ≤ 2) {a₀ b₀ : V} (hne₀ : a₀ ≠ b₀) (hab : ¬ G.Adj a₀ b₀)
    (hno4 : ¬ (cycleGraph 4 ⊑ G)) (hno5 : ¬ (cycleGraph 5 ⊑ G)) (hc3 : cycleGraph 3 ⊑ G) :
    (dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5)) ∨
      (Dissipates G ∧ IsDissipatingDiam2 G) := by
  obtain ⟨f⟩ := hc3; let t : Fin 3 → V := fun i ↦ f i; have ht := f.injective
  have hk3 : ∀ i j : Fin 3, i ≠ j → G.Adj (t i) (t j) := fun i j hij ↦
    f.toHom.map_adj (by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : V, x₀ ∉ Set.range t := by
    by_contra! hall; obtain ⟨i, rfl⟩ := hall a₀; obtain ⟨j, rfl⟩ := hall b₀
    exact hab (hk3 i j fun h ↦ hne₀ (congrArg t h))
  obtain ⟨i, hix₀, hnix₀⟩ := diam2_tri_unique_attach hle hno4 hno5 t ht hk3 hx₀
  let t' : Fin 3 → V := fun k ↦ t (i + k)
  refine diam2_tri_anchored t' (fun j k hjk ↦ hk3 _ _ fun h ↦ hjk (add_right_injective i h))
    ⟨x₀, fun ⟨k, hk⟩ ↦ hx₀ ⟨i + k, hk⟩⟩ fun x hx ↦ ?_
  have hx' : x ∉ Set.range t := fun ⟨k, hk⟩ ↦ hx ⟨k - i, by simp [t', hk]⟩
  obtain ⟨j, hjx, hnjx⟩ := diam2_tri_unique_attach hle hno4 hno5 t ht hk3 hx'
  by_cases hji : j = i
  · rw [hji] at hjx hnjx
    exact ⟨by simpa [t'] using hjx, fun k hk ↦
      hnjx (i + k) (fun h ↦ hk (add_right_injective i (h.trans (add_zero i).symm)))⟩
  · exact (diam2_tri_no_cross hle hno4 hno5 t hk3 hx₀ hx' (Ne.symm hji)
      hix₀ hnix₀ hjx hnjx).elim

end CycleThreeCase

/-! ### 6. Diameter-2 Dichotomy and Classification (Lemma `\ref{Lemma: diam=2}`) -/

section MainTheorems

/-- Dichotomy for finite diameter-`2` simple graphs (Lemma `\ref{Lemma: diam=2}`): either
`d(G) = ⊤` and `G` accumulates `cycleGraph 5`, or `G` dissipates and belongs to
`IsDissipatingDiam2`. -/
theorem diam_two_dichotomy {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hdiam : G.diam = 2) :
    (dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5)) ∨
      (Dissipates G ∧ IsDissipatingDiam2 G) := by
  by_cases hacyc : G.IsAcyclic
  · have his := diam2_acyclic hdiam hacyc; exact Or.inr ⟨his.dissipates, his⟩
  by_cases h5 : ∃ n : ℕ, 5 ≤ n ∧ cycleGraph n ⊑ G
  · obtain ⟨n, hn, hc⟩ := h5
    exact Or.inl (infinite_and_accumulates_of_isSnipped_cycleGraph_of_le hn
      (IsContained.isSnippedSubgraph hc))
  obtain ⟨_, hle, _, a₀, b₀, _, hne₀, hab, _, _⟩ := diam_two_facts hdiam
  by_cases h4 : cycleGraph 4 ⊑ G
  · exact diam2_with_c4 hle hne₀ hab h4
  have hno5 : ¬ (cycleGraph 5 ⊑ G) := fun hc ↦ h5 ⟨5, le_refl 5, hc⟩
  have h3 : cycleGraph 3 ⊑ G := by
    rw [isAcyclic_iff_free_cycleGraph] at hacyc; push Not at hacyc
    obtain ⟨n, hn, hc⟩ := hacyc
    have hn3 : n = 3 := by
      by_contra hne3; by_cases hge5 : 5 ≤ n
      · exact h5 ⟨n, hge5, hc⟩
      · have : n = 4 := by omega
        exact h4 (this ▸ hc)
    exact hn3 ▸ hc
  exact diam2_with_c3 hle hne₀ hab h4 hno5 h3

/-- If a finite diameter-`2` simple graph has infinite dissipation number (`d(G) = ⊤`), then `G`
accumulates `cycleGraph 5`. -/
theorem diam_two_infinite_accumulates {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hdiam : G.diam = 2) (hinf : dissipationNumber G = ⊤) :
    Accumulates G (cycleGraph 5) := by
  rcases diam_two_dichotomy hdiam with ⟨_, hacc⟩ | ⟨hdiss, _⟩
  exacts [hacc, ((dissipationNumber_ne_top_iff G).mpr hdiss hinf).elim]

/-- Every finite diameter-`2` simple graph that dissipates belongs to `IsDissipatingDiam2`. -/
theorem diam_two_dissipates_classification {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hdiam : G.diam = 2) (hfin : Dissipates G) :
    IsDissipatingDiam2 G := by
  rcases diam_two_dichotomy hdiam with ⟨hinf, _⟩ | ⟨_, his⟩
  exacts [((dissipationNumber_ne_top_iff G).mpr hfin hinf).elim, his]

end MainTheorems

end

end Papers.arxiv_2205_01796
