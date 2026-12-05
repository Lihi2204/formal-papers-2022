module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, "First Order Logic on
   Pathwidth Revisited Again", arXiv:2210.09899, https://arxiv.org/abs/2210.09899, DOI:
   https://doi.org/10.46298/lmcs-22(2:26)2026. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09899.RankedBlocks

/-!
# Path-Decomposition Rewiring, FO Locality Preservation, and Identical Rings

This module formalizes Section 4.3 of Michael Lampis, *First Order Logic on Pathwidth Revisited
Again* (`arXiv:2210.09899`, `fopathwidth.tex:1154–1417`):

* The surgical bag-rewiring operation `rewireGraph` (,
  `fopathwidth.tex:1167–1178`) together with its region partition, edge characterization,
  locality of modified edges, and iterated `multiRewireGraph`.
* First-order preservation under rewiring at the centers of isomorphic `2L`-blocks
  (, `fopathwidth.tex:1216–1356`), proved in a unified section-local form
  that yields both the literal whole-graph lemma and iterated multi-rewiring inside a constant-
  higher-rank section.
* Identical-ring generation from rewirings inside block-isomorphic `R`-intervals
  (, `fopathwidth.tex:1369–1417`): both a 5-vertex counterexample
  `not_foundid_without_cut_separation` showing that `j₁ < j₂` alone allows a non-terminal in
  `X (s₁ + j₁) ∩ X (s₁ + j₂)` to retain an external edge (with joint hypothesis non-vacuity
  `foundid_counterexample_hypotheses`), and the sharp separation repair
  `areIdenticalSets_of_double_rewire` (requiring `j₁ + 2 * Δ ≤ j₂ + 1` where non-terminals appear
  in at most `Δ ≤ R` bags, which reduces to `j₁ < j₂` for `Δ = 1` and holds with margin `20 * L̂`
  in ), together with its multi-rewiring extension
  `areIdenticalSets_of_multiRewire`.
-/

public section

namespace Papers.arxiv_2210_09899

open PaperLib FirstOrder Language Cslib.Logic.FO

/-! ### Definition of the rewiring operation (,
  `fopathwidth.tex:1167–1178`) -/

section RewireDef

variable {V : Type*}

private lemma walk_eq_nil_or_concat {H : _root_.SimpleGraph V} {a z : V} (q : H.Walk a z) :
    q.length = 0 ∨ ∃ (y : V) (p : H.Walk a y) (hadj : H.Adj y z), q = p.concat hadj := by
  induction q with
  | nil => exact Or.inl rfl
  | @cons a b c hab q ih =>
    rcases ih with h0 | ⟨y, p, hyc, rfl⟩
    · cases q with
      | nil => exact Or.inr ⟨a, .nil, hab, rfl⟩
      | cons _ _ => simp at h0
    · exact Or.inr ⟨y, .cons hab p, hyc, rfl⟩

/-- Non-terminal vertices appearing strictly before `X s₁` and outside `X s₁`
(`X` in `fopathwidth.tex:1190–1192`). -/
@[expose]
def rewireLeftSet {k ℓ : ℕ} (T : Fin k → V) (X : Fin ℓ → Set V) (s₁ : Fin ℓ) : Set V :=
  {u : V | u ∈ nonterminalSet T ∧ u ∉ X s₁ ∧ ∃ j : Fin ℓ, j < s₁ ∧ u ∈ X j}

/-- Non-terminal vertices appearing strictly between `X s₁` and `X s₂` and outside `X s₁ ∪ X s₂`
(`Y` in `fopathwidth.tex:1172–1173, 1190–1192`). -/
@[expose]
def rewireMidSet {k ℓ : ℕ} (T : Fin k → V) (X : Fin ℓ → Set V) (s₁ s₂ : Fin ℓ) : Set V :=
  {u : V | u ∈ nonterminalSet T ∧ u ∉ X s₁ ∪ X s₂ ∧ ∃ j : Fin ℓ, s₁ < j ∧ j < s₂ ∧ u ∈ X j}

/-- Non-terminal vertices appearing strictly after `X s₂` and outside `X s₂`
(`Z` in `fopathwidth.tex:1176, 1190–1192`). -/
@[expose]
def rewireRightSet {k ℓ : ℕ} (T : Fin k → V) (X : Fin ℓ → Set V) (s₂ : Fin ℓ) : Set V :=
  {u : V | u ∈ nonterminalSet T ∧ u ∉ X s₂ ∧ ∃ j : Fin ℓ, s₂ < j ∧ u ∈ X j}

/-- Raw interior vertex set `Y` (before removing terminals) used in
(`fopathwidth.tex:1376–1380`). -/
@[expose]
def openIntervalOnlySet {ℓ : ℕ} (X : Fin ℓ → Set V) (s₁ s₂ : Fin ℓ) : Set V :=
  {u : V | u ∉ X s₁ ∪ X s₂ ∧ ∃ j : Fin ℓ, s₁ < j ∧ j < s₂ ∧ u ∈ X j}

/-- The extracted ring vertex set `(Y ∪ X s₂) \ T` produced by rewiring `(s₁, s₂)`
(, `fopathwidth.tex:1380–1381`). -/
@[expose]
def rewireRingSet {k ℓ : ℕ} (T : Fin k → V) (X : Fin ℓ → Set V) (s₁ s₂ : Fin ℓ) : Set V :=
  (openIntervalOnlySet X s₁ s₂ ∪ X s₂) \ terminalSet T

/-- Equality `rewireRingSet T X s₁ s₂ = rewireMidSet T X s₁ s₂ ∪ (X s₂ \ T)`. -/
theorem rewireRingSet_eq {k ℓ : ℕ} (T : Fin k → V) (X : Fin ℓ → Set V) (s₁ s₂ : Fin ℓ) :
    rewireRingSet T X s₁ s₂ = rewireMidSet T X s₁ s₂ ∪ (X s₂ \ terminalSet T) := by
  ext u
  simp only [rewireRingSet, openIntervalOnlySet, rewireMidSet, Set.mem_sdiff, Set.mem_union,
    Set.mem_ofPred_eq, mem_nonterminalSet_iff]
  by_cases hT : u ∈ terminalSet T <;> by_cases h2 : u ∈ X s₂ <;> simp [hT, h2]

/-- Directed deleted edge in rule (i) or (ii) of . -/
@[expose]
def rewireDelDir (G : _root_.SimpleGraph V) {k ℓ : ℕ} (T : Fin k → V) (X : Fin ℓ → Set V)
    (s₁ s₂ : Fin ℓ) (u v : V) : Prop :=
  (u ∈ rewireMidSet T X s₁ s₂ ∧ v ∈ X s₁ \ terminalSet T ∧ G.Adj u v) ∨
  (u ∈ rewireRightSet T X s₂ ∧ v ∈ X s₂ \ terminalSet T ∧ G.Adj u v)

/-- Directed added edge in rule (i) or (ii) of . -/
@[expose]
def rewireAddDir (G : _root_.SimpleGraph V) {k ℓ p : ℕ} (T : Fin k → V) (X : Fin ℓ → Set V)
    (ρ : V → Fin p) (s₁ s₂ : Fin ℓ) (u v' : V) : Prop :=
  (u ∈ rewireMidSet T X s₁ s₂ ∧ v' ∈ X s₂ ∧
    ∃ v ∈ X s₁ \ terminalSet T, ρ v = ρ v' ∧ G.Adj u v) ∨
  (u ∈ rewireRightSet T X s₂ ∧ v' ∈ X s₁ ∧
    ∃ v ∈ X s₂ \ terminalSet T, ρ v = ρ v' ∧ G.Adj u v)

/-- **Definition (, `fopathwidth.tex:1167–1178`)**: The simple graph
obtained from `G` by applying the rewiring operation on `(s₁, s₂)`:
(i) each edge between a non-terminal `u ∈ Y` and a non-terminal `v ∈ X s₁` is deleted and
replaced by `u v'` for `v' ∈ X s₂` with `ρ v = ρ v'` (if such `v'` exists);
(ii) each edge between a non-terminal `u ∈ Z` and a non-terminal `v ∈ X s₂` is deleted and
replaced by `u v'` for `v' ∈ X s₁` with `ρ v = ρ v'` (if such `v'` exists). -/
@[expose]
def rewireGraph (G : _root_.SimpleGraph V) {k ℓ p : ℕ} (T : Fin k → V) (X : Fin ℓ → Set V)
    (ρ : V → Fin p) (s₁ s₂ : Fin ℓ) : _root_.SimpleGraph V where
  Adj a b := a ≠ b ∧
    ((G.Adj a b ∧ ¬ rewireDelDir G T X s₁ s₂ a b ∧ ¬ rewireDelDir G T X s₁ s₂ b a) ∨
      rewireAddDir G T X ρ s₁ s₂ a b ∨ rewireAddDir G T X ρ s₁ s₂ b a)
  symm := ⟨fun _ _ h ↦ by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨hadj, hd1, hd2⟩ | ha1 | ha2
    · exact Or.inl ⟨hadj.symm, hd2, hd1⟩
    · exact Or.inr (Or.inr ha1)
    · exact Or.inr (Or.inl ha2)⟩
  loopless := ⟨fun a h ↦ h.1 rfl⟩

/-- Explicit adjacency characterization for `rewireGraph`. -/
theorem rewireGraph_adj (G : _root_.SimpleGraph V) {k ℓ p : ℕ} (T : Fin k → V) (X : Fin ℓ → Set V)
    (ρ : V → Fin p) (s₁ s₂ : Fin ℓ) (a b : V) :
    (rewireGraph G T X ρ s₁ s₂).Adj a b ↔ a ≠ b ∧
      ((G.Adj a b ∧ ¬ rewireDelDir G T X s₁ s₂ a b ∧ ¬ rewireDelDir G T X s₁ s₂ b a) ∨
        rewireAddDir G T X ρ s₁ s₂ a b ∨ rewireAddDir G T X ρ s₁ s₂ b a) := Iff.rfl

/-- Membership characterization for `rewireMidSet`. -/
theorem mem_rewireMidSet_iff {k ℓ : ℕ} {T : Fin k → V} {X : Fin ℓ → Set V} {s₁ s₂ : Fin ℓ}
    {u : V} : u ∈ rewireMidSet T X s₁ s₂ ↔
      u ∈ nonterminalSet T ∧ u ∉ X s₁ ∪ X s₂ ∧ ∃ j : Fin ℓ, s₁ < j ∧ j < s₂ ∧ u ∈ X j := Iff.rfl

/-- Membership characterization for `rewireRightSet`. -/
theorem mem_rewireRightSet_iff {k ℓ : ℕ} {T : Fin k → V} {X : Fin ℓ → Set V} {s₂ : Fin ℓ}
    {u : V} : u ∈ rewireRightSet T X s₂ ↔
      u ∈ nonterminalSet T ∧ u ∉ X s₂ ∧ ∃ j : Fin ℓ, s₂ < j ∧ u ∈ X j := Iff.rfl

/-- Membership characterization for `openIntervalOnlySet`. -/
theorem mem_openIntervalOnlySet_iff {ℓ : ℕ} {X : Fin ℓ → Set V} {s₁ s₂ : Fin ℓ} {u : V} :
    u ∈ openIntervalOnlySet X s₁ s₂ ↔
      u ∉ X s₁ ∪ X s₂ ∧ ∃ j : Fin ℓ, s₁ < j ∧ j < s₂ ∧ u ∈ X j := Iff.rfl

/-- Membership characterization for `rewireRingSet`. -/
theorem mem_rewireRingSet_iff {k ℓ : ℕ} {T : Fin k → V} {X : Fin ℓ → Set V} {s₁ s₂ : Fin ℓ}
    {u : V} : u ∈ rewireRingSet T X s₁ s₂ ↔
      (u ∈ openIntervalOnlySet X s₁ s₂ ∨ u ∈ X s₂) ∧ u ∉ terminalSet T := Iff.rfl

/-- Characterization of directed deleted edges `rewireDelDir`. -/
theorem rewireDelDir_iff {G : _root_.SimpleGraph V} {k ℓ : ℕ} {T : Fin k → V}
    {X : Fin ℓ → Set V} {s₁ s₂ : Fin ℓ} {u v : V} :
    rewireDelDir G T X s₁ s₂ u v ↔
      (u ∈ rewireMidSet T X s₁ s₂ ∧ v ∈ X s₁ \ terminalSet T ∧ G.Adj u v) ∨
      (u ∈ rewireRightSet T X s₂ ∧ v ∈ X s₂ \ terminalSet T ∧ G.Adj u v) := Iff.rfl

/-- Characterization of directed added edges `rewireAddDir`. -/
theorem rewireAddDir_iff {G : _root_.SimpleGraph V} {k ℓ p : ℕ} {T : Fin k → V}
    {X : Fin ℓ → Set V} {ρ : V → Fin p} {s₁ s₂ : Fin ℓ} {u v' : V} :
    rewireAddDir G T X ρ s₁ s₂ u v' ↔
      (u ∈ rewireMidSet T X s₁ s₂ ∧ v' ∈ X s₂ ∧
        ∃ v ∈ X s₁ \ terminalSet T, ρ v = ρ v' ∧ G.Adj u v) ∨
      (u ∈ rewireRightSet T X s₂ ∧ v' ∈ X s₁ ∧
        ∃ v ∈ X s₂ \ terminalSet T, ρ v = ρ v' ∧ G.Adj u v) := Iff.rfl

/-- Iterated rewiring along a list of bag-index pairs `[(p₁, q₁), (p₂, q₂), ...]`. -/
@[expose]
def multiRewireGraph (G : _root_.SimpleGraph V) {k ℓ p : ℕ} (T : Fin k → V)
    (X : Fin ℓ → Set V) (ρ : V → Fin p) (pairs : List (Fin ℓ × Fin ℓ)) :
    _root_.SimpleGraph V :=
  pairs.foldl (fun H pq ↦ rewireGraph H T X ρ pq.1 pq.2) G

/-- Rewiring along the empty list leaves `G` unchanged. -/
@[simp]
theorem multiRewireGraph_nil (G : _root_.SimpleGraph V) {k ℓ p : ℕ} (T : Fin k → V)
    (X : Fin ℓ → Set V) (ρ : V → Fin p) :
    multiRewireGraph G T X ρ [] = G := rfl

/-- Rewiring along `pq :: rest` rewires `pq` first and then applies `rest`. -/
@[simp]
theorem multiRewireGraph_cons (G : _root_.SimpleGraph V) {k ℓ p : ℕ} (T : Fin k → V)
    (X : Fin ℓ → Set V) (ρ : V → Fin p) (pq : Fin ℓ × Fin ℓ) (rest : List (Fin ℓ × Fin ℓ)) :
    multiRewireGraph G T X ρ (pq :: rest) =
      multiRewireGraph (rewireGraph G T X ρ pq.1 pq.2) T X ρ rest := rfl

/-- Iterated rewiring over a concatenated pair list composes sequentially. -/
theorem multiRewireGraph_append (G : _root_.SimpleGraph V) {k ℓ p : ℕ} (T : Fin k → V)
    (X : Fin ℓ → Set V) (ρ : V → Fin p) (ps₁ ps₂ : List (Fin ℓ × Fin ℓ)) :
    multiRewireGraph G T X ρ (ps₁ ++ ps₂) =
      multiRewireGraph (multiRewireGraph G T X ρ ps₁) T X ρ ps₂ :=
  List.foldl_append

/-! ### Structural properties of rewiring regions and edges -/

/-- Any `u ∈ rewireLeftSet T X s₁` belongs to no bag `≥ s₁`. -/
theorem rewireLeftSet_notMem_ge {G : _root_.SimpleGraph V} {k ℓ : ℕ} {T : Fin k → V}
    {X : Fin ℓ → Set V} (hPD : G.IsPathDecomposition X) {s₁ j : Fin ℓ} (hsj : s₁ ≤ j)
    {u : V} (hu : u ∈ rewireLeftSet T X s₁) : u ∉ X j := by
  obtain ⟨_, hnot, a, has, hua⟩ := hu
  exact notMem_of_lt_of_notMem hPD has hua hnot hsj

/-- Any `u ∈ rewireMidSet T X s₁ s₂` belongs only to bags strictly between `s₁` and `s₂`. -/
theorem rewireMidSet_bounds {G : _root_.SimpleGraph V} {k ℓ : ℕ} {T : Fin k → V}
    {X : Fin ℓ → Set V} (hPD : G.IsPathDecomposition X) {s₁ s₂ j : Fin ℓ}
    {u : V} (hu : u ∈ rewireMidSet T X s₁ s₂) (huj : u ∈ X j) : s₁ < j ∧ j < s₂ := by
  obtain ⟨_, hnot, a, h1, h2, hua⟩ := hu
  have hns1 : u ∉ X s₁ := fun h ↦ hnot (Or.inl h)
  have hns2 : u ∉ X s₂ := fun h ↦ hnot (Or.inr h)
  refine ⟨lt_of_not_ge fun hjs ↦ notMem_of_gt_of_notMem hPD h1 hua hns1 hjs huj,
    lt_of_not_ge fun hsj ↦ notMem_of_lt_of_notMem hPD h2 hua hns2 hsj huj⟩

/-- Any `u ∈ rewireRightSet T X s₂` belongs to no bag `≤ s₂`. -/
theorem rewireRightSet_notMem_le {G : _root_.SimpleGraph V} {k ℓ : ℕ} {T : Fin k → V}
    {X : Fin ℓ → Set V} (hPD : G.IsPathDecomposition X) {s₂ j : Fin ℓ} (hjs : j ≤ s₂)
    {u : V} (hu : u ∈ rewireRightSet T X s₂) : u ∉ X j := by
  obtain ⟨_, hnot, a, hsa, hua⟩ := hu
  exact notMem_of_gt_of_notMem hPD hsa hua hnot hjs

/-- Every non-terminal vertex falls into one of the five canonical regions determined by
`s₁ < s₂`. -/
theorem nonterminal_mem_regions {G : _root_.SimpleGraph V} {k ℓ : ℕ} {T : Fin k → V}
    {X : Fin ℓ → Set V} (hPD : G.IsPathDecomposition X) {s₁ s₂ : Fin ℓ} (hs : s₁ < s₂)
    {u : V} (hu : u ∈ nonterminalSet T) :
    u ∈ rewireLeftSet T X s₁ ∨ u ∈ X s₁ \ terminalSet T ∨ u ∈ rewireMidSet T X s₁ s₂ ∨
      u ∈ X s₂ \ terminalSet T ∨ u ∈ rewireRightSet T X s₂ := by
  have _ := hs
  by_cases h1 : u ∈ X s₁
  · exact Or.inr (Or.inl ⟨h1, hu⟩)
  by_cases h2 : u ∈ X s₂
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, hu⟩)))
  obtain ⟨j, huj⟩ := hPD.exists_mem_of_vertex u
  rcases lt_or_ge j s₁ with hj1 | hj1
  · exact Or.inl ⟨hu, h1, j, hj1, huj⟩
  have hj1' : s₁ < j := lt_of_le_of_ne hj1 fun heq ↦ h1 (heq ▸ huj)
  rcases lt_or_ge j s₂ with hj2 | hj2
  · exact Or.inr (Or.inr (Or.inl ⟨hu, fun h ↦ h.elim h1 h2, j, hj1', hj2, huj⟩))
  have hj2' : s₂ < j := lt_of_le_of_ne hj2 fun heq ↦ h2 (heq ▸ huj)
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hu, h2, j, hj2', huj⟩)))

/-- Predicate asserting that same-rank partners between `X s₁` and `X s₂` preserve non-terminal
status (automatically implied by any block isomorphism matching `X s₁` and `X s₂`). -/
@[expose]
def RankPreservesNonterminal {k ℓ p : ℕ} (T : Fin k → V) (X : Fin ℓ → Set V) (ρ : V → Fin p)
    (s₁ s₂ : Fin ℓ) : Prop :=
  (∀ v ∈ X s₁ \ terminalSet T, ∀ v' ∈ X s₂, ρ v = ρ v' → v' ∉ terminalSet T) ∧
  (∀ v ∈ X s₂ \ terminalSet T, ∀ v' ∈ X s₁, ρ v = ρ v' → v' ∉ terminalSet T)

/-- Block isomorphism matching `s₁` and `s₂` implies `RankPreservesNonterminal`. -/
theorem IsBlockIsomorphic.rankPreservesNonterminal {G : _root_.SimpleGraph V} {k ℓ p : ℕ}
    {T : Fin k → V} {X : Fin ℓ → Set V} {ρ : V → Fin p} (hR : IsRankedPathDecomp G X ρ)
    {a₁ b₁ a₂ b₂ d : ℕ} (h : IsBlockIsomorphic G T X ρ a₁ b₁ a₂ b₂) (hd : d ≤ b₁ - a₁) :
    RankPreservesNonterminal T X ρ
      ⟨a₁ + d, by obtain ⟨hp, _⟩ := h; have := hp.le_one; have := hp.lt_one; omega⟩
      ⟨a₂ + d, by
        obtain ⟨hp, _⟩ := h; have := hp.le_two; have := hp.lt_two; have := hp.span_eq; omega⟩ := by
  have hsymm := h.symm hR
  have hdir : ∀ {c₁ e₁ c₂ e₂ : ℕ} (hce : IsBlockIsomorphic G T X ρ c₁ e₁ c₂ e₂)
      (hd' : d ≤ e₁ - c₁) (v : V),
      v ∈ X ⟨c₁ + d, by
        obtain ⟨hp, _⟩ := hce; have := hp.le_one; have := hp.lt_one; omega⟩ \ terminalSet T →
      ∀ v' ∈ X ⟨c₂ + d, by
        obtain ⟨hp, _⟩ := hce
        have := hp.le_two; have := hp.lt_two; have := hp.span_eq; omega⟩,
      ρ v = ρ v' → v' ∉ terminalSet T := by
    rintro c₁ e₁ c₂ e₂ ⟨hp, iso, hiso, hT⟩ hd' v ⟨hvm, hvT⟩ v' hv'm hρ ⟨i, hi⟩
    obtain ⟨hfm, hfρ⟩ := canonicalBlockMap_mem_and_rank hR hp hd' hvm
    have hfv' : canonicalBlockMap X ρ hp v = v' := hR.bag_injOn _ hfm hv'm (hfρ.trans hρ)
    have hv_sub : v ∈ blockSubgraphSet T X c₁ e₁ :=
      Or.inr ⟨⟨c₁ + d, by have := hp.le_one; have := hp.lt_one; omega⟩,
        by dsimp; omega, by dsimp; have := hp.le_one; omega, hvm⟩
    have heq : iso ⟨v, hv_sub⟩ = iso (blockTerminals T X c₁ e₁ i) :=
      Subtype.ext ((hiso ⟨v, hv_sub⟩).trans (hfv'.trans (hi.symm.trans
        (congrArg Subtype.val (hT i)).symm)))
    exact hvT ⟨i, (congrArg Subtype.val (iso.injective heq)).symm⟩
  have hspan : b₁ - a₁ = b₂ - a₂ := by obtain ⟨hp, _⟩ := h; exact hp.span_eq
  exact ⟨hdir h hd, hdir hsymm (hspan ▸ hd)⟩

/-- Rewiring leaves all edges incident to any terminal unchanged (`fopathwidth.tex:1183–1184`). -/
theorem rewireGraph_adj_of_mem_terminalSet {G : _root_.SimpleGraph V} {k ℓ p : ℕ}
    {T : Fin k → V} {X : Fin ℓ → Set V} {ρ : V → Fin p} {s₁ s₂ : Fin ℓ}
    (hrnt : RankPreservesNonterminal T X ρ s₁ s₂) {a b : V} (ha : a ∈ terminalSet T) :
    (rewireGraph G T X ρ s₁ s₂).Adj a b ↔ G.Adj a b := by
  have hnd1 : ¬ rewireDelDir G T X s₁ s₂ a b := by
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h.1 ha
  have hnd2 : ¬ rewireDelDir G T X s₁ s₂ b a := by
    rintro (⟨_, h, _⟩ | ⟨_, h, _⟩) <;> exact h.2 ha
  have hna1 : ¬ rewireAddDir G T X ρ s₁ s₂ a b := by
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h.1 ha
  have hna2 : ¬ rewireAddDir G T X ρ s₁ s₂ b a := by
    rintro (⟨_, ha2, v, hv, hρ, _⟩ | ⟨_, ha1, v, hv, hρ, _⟩)
    · exact hrnt.1 v hv a ha2 hρ ha
    · exact hrnt.2 v hv a ha1 hρ ha
  simp only [rewireGraph, hnd1, hnd2, hna1, hna2, not_false_eq_true, and_true, or_false]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩

/-- If an edge between `a` and `b` differs between `H` and `rewireGraph H T X ρ s₁ s₂`, then both
`a` and `b` are non-terminals, and one belongs to `(X s₁ ∪ X s₂) \ T` while the other belongs to
`rewireMidSet T X s₁ s₂` (adjacent in `H` to `X s₁ \ T`) or `rewireRightSet T X s₂` (adjacent in
`H` to `X s₂ \ T`). -/
theorem rewireGraph_adj_eq_of_not_active {H : _root_.SimpleGraph V} {k ℓ p : ℕ}
    {T : Fin k → V} {X : Fin ℓ → Set V} {ρ : V → Fin p} {s₁ s₂ : Fin ℓ} {a b : V}
    (h1 : ¬ (a ∈ rewireMidSet T X s₁ s₂ ∧ b ∈ (X s₁ ∪ X s₂)))
    (h2 : ¬ (b ∈ rewireMidSet T X s₁ s₂ ∧ a ∈ (X s₁ ∪ X s₂)))
    (h3 : ¬ (a ∈ rewireRightSet T X s₂ ∧ b ∈ (X s₁ ∪ X s₂)))
    (h4 : ¬ (b ∈ rewireRightSet T X s₂ ∧ a ∈ (X s₁ ∪ X s₂))) :
    (rewireGraph H T X ρ s₁ s₂).Adj a b ↔ H.Adj a b := by
  have hnd1 : ¬ rewireDelDir H T X s₁ s₂ a b := by
    rintro (⟨ha, hb, _⟩ | ⟨ha, hb, _⟩)
    · exact h1 ⟨ha, Or.inl hb.1⟩
    · exact h3 ⟨ha, Or.inr hb.1⟩
  have hnd2 : ¬ rewireDelDir H T X s₁ s₂ b a := by
    rintro (⟨hb, ha, _⟩ | ⟨hb, ha, _⟩)
    · exact h2 ⟨hb, Or.inl ha.1⟩
    · exact h4 ⟨hb, Or.inr ha.1⟩
  have hna1 : ¬ rewireAddDir H T X ρ s₁ s₂ a b := by
    rintro (⟨ha, hb, _⟩ | ⟨ha, hb, _⟩)
    · exact h1 ⟨ha, Or.inr hb⟩
    · exact h3 ⟨ha, Or.inl hb⟩
  have hna2 : ¬ rewireAddDir H T X ρ s₁ s₂ b a := by
    rintro (⟨hb, ha, _⟩ | ⟨hb, ha, _⟩)
    · exact h2 ⟨hb, Or.inr ha⟩
    · exact h4 ⟨hb, Or.inl ha⟩
  simp only [rewireGraph, hnd1, hnd2, hna1, hna2, not_false_eq_true, and_true, or_false]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩

/-- Exact adjacency rules for `rewireGraph G T X ρ s₁ s₂` when `s₁ < s₂` and `X s₁, X s₂` share
no non-terminal vertices. -/
theorem rewireGraph_adj_mid_s1 {G : _root_.SimpleGraph V} {k ℓ p : ℕ} {T : Fin k → V}
    {X : Fin ℓ → Set V} (hPD : G.IsPathDecomposition X) {ρ : V → Fin p} {s₁ s₂ : Fin ℓ}
    (hdisj : Disjoint (X s₁ \ terminalSet T) (X s₂ \ terminalSet T))
    {u v : V} (hu : u ∈ rewireMidSet T X s₁ s₂) (hv : v ∈ X s₁ \ terminalSet T) :
    ¬ (rewireGraph G T X ρ s₁ s₂).Adj u v := by
  have hvs2 : v ∉ X s₂ := fun h ↦ Set.disjoint_left.mp hdisj hv ⟨h, hv.2⟩
  have hur : u ∉ rewireRightSet T X s₂ := fun hr ↦
    let ⟨_, _, j, _, hj2, huj⟩ := hu
    rewireRightSet_notMem_le hPD hj2.le hr huj
  have hvm : v ∉ rewireMidSet T X s₁ s₂ := fun hm ↦ hm.2.1 (Or.inl hv.1)
  have hvr : v ∉ rewireRightSet T X s₂ := fun hr ↦
    let ⟨_, _, j, hj1, hj2, _⟩ := hu
    rewireRightSet_notMem_le hPD (hj1.trans hj2).le hr hv.1
  rintro ⟨_, ⟨hadj, hd1, _⟩ | ha1 | ha2⟩
  · exact hd1 (Or.inl ⟨hu, hv, hadj⟩)
  · rcases ha1 with ⟨_, h2, _⟩ | ⟨hr, _⟩
    · exact hvs2 h2
    · exact hur hr
  · rcases ha2 with ⟨hm, _⟩ | ⟨hr, _⟩
    · exact hvm hm
    · exact hvr hr

/-- Adjacency between `rewireMidSet` and `X s₂ \ T` after rewiring `(s₁, s₂)`. -/
theorem rewireGraph_adj_mid_s2 {G : _root_.SimpleGraph V} {k ℓ p : ℕ} {T : Fin k → V}
    {X : Fin ℓ → Set V} (hPD : G.IsPathDecomposition X) {ρ : V → Fin p} {s₁ s₂ : Fin ℓ}
    (hs : s₁ < s₂) (hdisj : Disjoint (X s₁ \ terminalSet T) (X s₂ \ terminalSet T))
    {u v' : V} (hu : u ∈ rewireMidSet T X s₁ s₂) (hv' : v' ∈ X s₂ \ terminalSet T) :
    (rewireGraph G T X ρ s₁ s₂).Adj u v' ↔
      G.Adj u v' ∨ ∃ v ∈ X s₁ \ terminalSet T, ρ v = ρ v' ∧ G.Adj u v := by
  have hv's1 : v' ∉ X s₁ := fun h ↦ Set.disjoint_left.mp hdisj ⟨h, hv'.2⟩ hv'
  have hur : u ∉ rewireRightSet T X s₂ := fun hr ↦
    let ⟨_, _, j, _, hj2, huj⟩ := hu
    rewireRightSet_notMem_le hPD hj2.le hr huj
  have hv'm : v' ∉ rewireMidSet T X s₁ s₂ := fun hm ↦ hm.2.1 (Or.inr hv'.1)
  have hv'r : v' ∉ rewireRightSet T X s₂ := fun hr ↦ hr.2.1 hv'.1
  have huv_ne : u ≠ v' := fun heq ↦ hu.2.1 (Or.inr (heq ▸ hv'.1))
  have hnd1 : ¬ rewireDelDir G T X s₁ s₂ u v' :=
    fun h ↦ h.elim (fun h1 ↦ hv's1 h1.2.1.1) (fun h2 ↦ hur h2.1)
  have hnd2 : ¬ rewireDelDir G T X s₁ s₂ v' u :=
    fun h ↦ h.elim (fun h1 ↦ hv'm h1.1) (fun h2 ↦ hv'r h2.1)
  have hna2 : ¬ rewireAddDir G T X ρ s₁ s₂ v' u :=
    fun h ↦ h.elim (fun h1 ↦ hv'm h1.1) (fun h2 ↦ hv'r h2.1)
  have _ := hs
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨huv_ne, ?_⟩⟩
  · rcases h with ⟨ha, _, _⟩ | ha1 | ha2
    · exact Or.inl ha
    · exact Or.inr ((ha1.resolve_right fun hr ↦ hur hr.1).2.2)
    · exact absurd ha2 hna2
  · exact h.elim (fun ha ↦ Or.inl ⟨ha, hnd1, hnd2⟩)
      fun hex ↦ Or.inr (Or.inl (Or.inl ⟨hu, hv'.1, hex⟩))

/-- Rewiring `(s₁, s₂)` removes all edges between `rewireRightSet` and `X s₂ \ T`. -/
theorem rewireGraph_adj_right_s2 {G : _root_.SimpleGraph V} {k ℓ p : ℕ} {T : Fin k → V}
    {X : Fin ℓ → Set V} (hPD : G.IsPathDecomposition X) {ρ : V → Fin p} {s₁ s₂ : Fin ℓ}
    (hs : s₁ < s₂) (hdisj : Disjoint (X s₁ \ terminalSet T) (X s₂ \ terminalSet T))
    {u v : V} (hu : u ∈ rewireRightSet T X s₂) (hv : v ∈ X s₂ \ terminalSet T) :
    ¬ (rewireGraph G T X ρ s₁ s₂).Adj u v := by
  have hvs1 : v ∉ X s₁ := fun h ↦ Set.disjoint_left.mp hdisj ⟨h, hv.2⟩ hv
  have hum : u ∉ rewireMidSet T X s₁ s₂ := fun hm ↦
    let ⟨_, _, j, _, hj2, huj⟩ := hm
    rewireRightSet_notMem_le hPD hj2.le hu huj
  have hvm : v ∉ rewireMidSet T X s₁ s₂ := fun hm ↦ hm.2.1 (Or.inr hv.1)
  have hvr : v ∉ rewireRightSet T X s₂ := fun hr ↦ hr.2.1 hv.1
  have _ := hs
  rintro ⟨_, ⟨hadj, hd1, _⟩ | ha1 | ha2⟩
  · exact hd1 (Or.inr ⟨hu, hv, hadj⟩)
  · rcases ha1 with ⟨hm, _⟩ | ⟨_, h1, _⟩
    · exact hum hm
    · exact hvs1 h1
  · rcases ha2 with ⟨hm, _⟩ | ⟨hr, _⟩
    · exact hvm hm
    · exact hvr hr

/-- Adjacency between `rewireRightSet` and `X s₁ \ T` after rewiring `(s₁, s₂)`. -/
theorem rewireGraph_adj_right_s1 {G : _root_.SimpleGraph V} {k ℓ p : ℕ} {T : Fin k → V}
    {X : Fin ℓ → Set V} (hPD : G.IsPathDecomposition X) {ρ : V → Fin p} {s₁ s₂ : Fin ℓ}
    (hs : s₁ < s₂) (hdisj : Disjoint (X s₁ \ terminalSet T) (X s₂ \ terminalSet T))
    {u v' : V} (hu : u ∈ rewireRightSet T X s₂) (hv' : v' ∈ X s₁ \ terminalSet T) :
    (rewireGraph G T X ρ s₁ s₂).Adj u v' ↔
      ∃ v ∈ X s₂ \ terminalSet T, ρ v = ρ v' ∧ G.Adj u v := by
  have hv's2 : v' ∉ X s₂ := fun h ↦ Set.disjoint_left.mp hdisj hv' ⟨h, hv'.2⟩
  have hum : u ∉ rewireMidSet T X s₁ s₂ := fun hm ↦
    let ⟨_, _, j, _, hj2, huj⟩ := hm
    rewireRightSet_notMem_le hPD hj2.le hu huj
  have hv'm : v' ∉ rewireMidSet T X s₁ s₂ := fun hm ↦ hm.2.1 (Or.inl hv'.1)
  have hv'r : v' ∉ rewireRightSet T X s₂ := fun hr ↦
    rewireRightSet_notMem_le hPD hs.le hr hv'.1
  have hno_G : ¬ G.Adj u v' := by
    obtain ⟨_, hus2, j, hjs2, huj⟩ := hu
    exact fun hadj ↦ not_adj_of_separated_by_bag hPD hs hjs2 hv'.1 hv's2 huj hus2 hadj.symm
  have huv_ne : u ≠ v' := fun heq ↦ rewireRightSet_notMem_le hPD hs.le hu (heq ▸ hv'.1)
  have hna2 : ¬ rewireAddDir G T X ρ s₁ s₂ v' u :=
    fun h ↦ h.elim (fun h1 ↦ hv'm h1.1) (fun h2 ↦ hv'r h2.1)
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hex ↦ ⟨huv_ne, Or.inr (Or.inl (Or.inr ⟨hu, hv'.1, hex⟩))⟩⟩
  rcases h with ⟨ha, _, _⟩ | ha1 | ha2
  · exact absurd ha hno_G
  · exact (ha1.resolve_left fun hm ↦ hum hm.1).2.2
  · exact absurd ha2 hna2

end RewireDef

/-! ### Helper for ball isomorphisms from ambient local isomorphisms -/

section LocalBallIso

variable {V : Type*}

/-- If `f` induces a terminal-respecting isomorphism `H₁[U₁] ≃g H₂[U₂]` fixing `v ∉ T`, and every
radius-`r` non-terminal-internal ball around `v` in `H₁` (resp. `H₂`) lies in `U₁` (resp. `U₂`),
then `v` is `r`-similar to `v` between `H₁` and `H₂`. -/
theorem isRSimilar_of_local_iso {H₁ H₂ : _root_.SimpleGraph V} {k r : ℕ} {T : Fin k → V}
    {U₁ U₂ : Set V} {v : V} (hvT : v ∉ terminalSet T) (hv₁ : v ∈ U₁)
    (hT₁ : terminalSet T ⊆ U₁) (hT₂ : terminalSet T ⊆ U₂)
    (iso : H₁.induce U₁ ≃g H₂.induce U₂)
    (hisoT : ∀ i : Fin k, (iso ⟨T i, hT₁ ⟨i, rfl⟩⟩).val = T i)
    (hisov : (iso ⟨v, hv₁⟩).val = v)
    (hball₁ : nonterminalBallSet H₁ T r v ⊆ U₁)
    (hstep₂ : ∀ (m : ℕ), m < r → ∀ {y z : V} (hy : y ∈ U₂),
      y ∉ terminalSet T → z ∉ terminalSet T →
      (∃ w : H₁.Walk v (iso.symm ⟨y, hy⟩).val,
        w.length ≤ m ∧ ∀ x ∈ w.support, x ∉ terminalSet T) →
      H₂.Adj y z → z ∈ U₂) :
    IsRSimilar H₁ T H₂ T r v v := by
  have hnotT₁ {x : V} (hx : x ∈ U₁) (hxT : x ∉ terminalSet T) :
      (iso ⟨x, hx⟩).val ∉ terminalSet T := by
    rintro ⟨i, hi⟩
    have : iso ⟨x, hx⟩ = iso ⟨T i, hT₁ ⟨i, rfl⟩⟩ := Subtype.ext (hi.symm.trans (hisoT i).symm)
    exact hxT ⟨i, (congrArg Subtype.val (iso.injective this)).symm⟩
  have hnotT₂ {y : V} (hy : y ∈ U₂) (hyT : y ∉ terminalSet T) :
      (iso.symm ⟨y, hy⟩).val ∉ terminalSet T := by
    rintro ⟨i, hi⟩
    have : iso ⟨T i, hT₁ ⟨i, rfl⟩⟩ = ⟨y, hy⟩ := by
      have := congrArg iso (Subtype.ext hi.symm : iso.symm ⟨y, hy⟩ = ⟨T i, hT₁ ⟨i, rfl⟩⟩)
      exact this.symm.trans (iso.apply_symm_apply _)
    exact hyT ⟨i, (hisoT i).symm.trans (congrArg Subtype.val this)⟩
  have hwalk₁ : ∀ {x : V} (w : H₁.Walk v x),
      w.length ≤ r → (∀ a ∈ w.support, a ∉ terminalSet T) →
      ∃ (hx : x ∈ U₁) (w' : H₂.Walk v (iso ⟨x, hx⟩).val),
        w'.length = w.length ∧ ∀ b ∈ w'.support, b ∉ terminalSet T := by
    intro x w hwl hws
    have hsub : ∀ a ∈ w.support, a ∈ U₁ := fun a ha ↦ by
      have hint := (isNonterminalInternalWalk_iff_forall_support hvT
        (hws x w.end_mem_support) w).mpr hws
      obtain ⟨p, hpl, hp⟩ := exists_prefix_of_mem_support hint ha
      exact hball₁ (Or.inr ⟨p, hpl.trans hwl, hp⟩)
    have haux : ∀ {a b : V} (p : H₁.Walk a b) (hp : ∀ c ∈ p.support, c ∈ U₁)
        (hpT : ∀ c ∈ p.support, c ∉ terminalSet T),
        ∃ p' : H₂.Walk (iso ⟨a, hp a p.start_mem_support⟩).val
            (iso ⟨b, hp b p.end_mem_support⟩).val,
          p'.length = p.length ∧ ∀ d ∈ p'.support, d ∉ terminalSet T := by
      intro a b p hp hpT
      induction p with
      | @nil a =>
        exact ⟨.nil, rfl, fun d hd ↦ by
          simp only [_root_.SimpleGraph.Walk.support_nil, List.mem_singleton] at hd
          exact hd ▸ hnotT₁ _ (hpT a (by simp))⟩
      | @cons a c b hac p₁ ih =>
        have hp₁ : ∀ z ∈ p₁.support, z ∈ U₁ := fun z hz ↦ hp z (by simp [hz])
        have hpT₁ : ∀ z ∈ p₁.support, z ∉ terminalSet T := fun z hz ↦ hpT z (by simp [hz])
        obtain ⟨p₁', hlen', hsup'⟩ := ih hp₁ hpT₁
        have hadj' : H₂.Adj (iso ⟨a, hp a (by simp)⟩).val
            (iso ⟨c, hp₁ c p₁.start_mem_support⟩).val := iso.map_adj_iff.mpr hac
        refine ⟨.cons hadj' p₁', by simp [hlen'], fun d hd ↦ ?_⟩
        simp only [_root_.SimpleGraph.Walk.support_cons, List.mem_cons] at hd
        exact hd.elim (fun h ↦ h ▸ hnotT₁ _ (hpT a (by simp))) (hsup' d)
    obtain ⟨w', hlen', hsup'⟩ := haux w hsub hws
    refine ⟨hsub x w.end_mem_support, w'.copy hisov rfl, by simp [hlen'], fun b hb ↦
      hsup' b (by simpa using hb)⟩
  have hwalk₂ : ∀ (m : ℕ), m ≤ r → ∀ {y : V} (w : H₂.Walk v y),
      w.length = m → (∀ b ∈ w.support, b ∉ terminalSet T) →
      ∃ (hy : y ∈ U₂) (w₀ : H₁.Walk v (iso.symm ⟨y, hy⟩).val),
        w₀.length = m ∧ ∀ a ∈ w₀.support, a ∉ terminalSet T := by
    intro m
    induction m with
    | zero =>
      intro _ y w hwl _
      cases w with
      | nil =>
        have hv₂ : v ∈ U₂ := hisov ▸ (iso ⟨v, hv₁⟩).2
        have hsymm_v : (iso.symm ⟨v, hv₂⟩).val = v := by
          have : (⟨v, hv₂⟩ : U₂) = iso ⟨v, hv₁⟩ := Subtype.ext hisov.symm
          rw [this, iso.symm_apply_apply]
        exact ⟨hv₂, (_root_.SimpleGraph.Walk.nil (u := v)).copy rfl hsymm_v.symm,
          by simp, fun a ha ↦ by
            simp only [_root_.SimpleGraph.Walk.support_copy, _root_.SimpleGraph.Walk.support_nil,
              List.mem_singleton] at ha
            exact ha ▸ hvT⟩
      | cons _ _ => simp at hwl
    | succ m ih =>
      intro hmr y w hwl hws
      rcases walk_eq_nil_or_concat w with hnil | ⟨y₀, p, hadj, rfl⟩
      · cases w with | nil => simp at hwl | cons _ _ => simp at hnil
      simp only [_root_.SimpleGraph.Walk.length_concat] at hwl
      have hps : ∀ b ∈ p.support, b ∉ terminalSet T := fun b hb ↦
        hws b (by rw [_root_.SimpleGraph.Walk.support_concat]; exact List.mem_append_left _ hb)
      obtain ⟨hy₀, w₀, hw₀l, hw₀s⟩ := ih (by omega) p (by omega) hps
      have hy₀T : y₀ ∉ terminalSet T := hps y₀ p.end_mem_support
      have hyT : y ∉ terminalSet T := hws y (by simp [_root_.SimpleGraph.Walk.support_concat])
      have hy : y ∈ U₂ := hstep₂ m (by omega) hy₀ hy₀T hyT ⟨w₀, hw₀l.le, hw₀s⟩ hadj
      have hadj₀ : H₁.Adj (iso.symm ⟨y₀, hy₀⟩).val (iso.symm ⟨y, hy⟩).val :=
        iso.symm.map_adj_iff.mpr hadj
      refine ⟨hy, w₀.concat hadj₀, by simp [hw₀l], fun a ha ↦ ?_⟩
      rw [_root_.SimpleGraph.Walk.support_concat] at ha
      rcases List.mem_append.mp ha with ha₀ | hay
      · exact hw₀s a ha₀
      · simp only [List.mem_singleton] at hay
        exact hay ▸ hnotT₂ hy hyT
  have hball₂ : nonterminalBallSet H₂ T r v ⊆ U₂ := by
    intro y hy
    rcases (mem_nonterminalBallSet_of_notMem hvT).mp hy with hyT | ⟨w, hwl, hws⟩
    · exact hT₂ hyT
    · exact (hwalk₂ w.length hwl w rfl hws).1
  have hfwd : ∀ x : nonterminalBallSet H₁ T r v,
      (iso ⟨x.val, hball₁ x.2⟩).val ∈ nonterminalBallSet H₂ T r v := by
    intro x
    rcases (mem_nonterminalBallSet_of_notMem hvT).mp x.2 with ⟨i, hi⟩ | ⟨w, hwl, hws⟩
    · have hx_eq : (⟨x.val, hball₁ x.2⟩ : U₁) = ⟨T i, hT₁ ⟨i, rfl⟩⟩ := Subtype.ext hi.symm
      rw [hx_eq, hisoT i]; exact Or.inl ⟨i, rfl⟩
    · obtain ⟨_, w', hwl', hws'⟩ := hwalk₁ w hwl hws
      exact (mem_nonterminalBallSet_of_notMem hvT).mpr (Or.inr ⟨w', hwl'.trans_le hwl, hws'⟩)
  have hbwd : ∀ y : nonterminalBallSet H₂ T r v,
      (iso.symm ⟨y.val, hball₂ y.2⟩).val ∈ nonterminalBallSet H₁ T r v := by
    intro y
    rcases (mem_nonterminalBallSet_of_notMem hvT).mp y.2 with ⟨i, hi⟩ | ⟨w, hwl, hws⟩
    · have hy_eq : (⟨y.val, hball₂ y.2⟩ : U₂) = iso ⟨T i, hT₁ ⟨i, rfl⟩⟩ :=
        Subtype.ext (hi.symm.trans (hisoT i).symm)
      rw [hy_eq, iso.symm_apply_apply]; exact Or.inl ⟨i, rfl⟩
    · obtain ⟨_, w₀, hw₀l, hw₀s⟩ := hwalk₂ w.length hwl w rfl hws
      exact (mem_nonterminalBallSet_of_notMem hvT).mpr (Or.inr ⟨w₀, hw₀l.trans_le hwl, hw₀s⟩)
  refine ⟨{ toFun := fun x ↦ ⟨(iso ⟨x.val, hball₁ x.2⟩).val, hfwd x⟩
            invFun := fun y ↦ ⟨(iso.symm ⟨y.val, hball₂ y.2⟩).val, hbwd y⟩
            left_inv := fun x ↦ Subtype.ext (by
              dsimp only
              exact congrArg Subtype.val (iso.symm_apply_apply ⟨x.val, hball₁ x.2⟩))
            right_inv := fun y ↦ Subtype.ext (by
              dsimp only
              exact congrArg Subtype.val (iso.apply_symm_apply ⟨y.val, hball₂ y.2⟩))
            map_rel_iff' := fun {a b} ↦
              @_root_.SimpleGraph.Iso.map_adj_iff _ _ _ _ iso
                ⟨a.val, hball₁ a.2⟩ ⟨b.val, hball₁ b.2⟩ },
    fun i ↦ Subtype.ext (by
      change (iso ⟨(nonterminalBallTerminals H₁ T r v i).val, _⟩).val = _
      simp only [nonterminalBallTerminals_val]; exact hisoT i),
    Subtype.ext (by
      change (iso ⟨(nonterminalBallCenter H₁ T r v).val, _⟩).val = _
      simp only [nonterminalBallCenter_val]; exact hisov)⟩

end LocalBallIso

/-! ### Section-local and whole-graph  (`fopathwidth.tex:1216–1356`) -/

section RewirePreservesFO

variable {V : Type*}

/-- Section-local non-terminal-ball distance bound generalizing : if every
non-terminal appearing in `[a₃, a₄]` has bag count at most `Δ`, then for every non-terminal `v`
appearing in `X j` with `j` separated from any interior boundary of `[a₃, a₄]` by `r * Δ`, every
non-terminal `u ∈ B_r^G(v)` appears in some bag `j' ∈ [a₃, a₄]` within distance `r * Δ` of `j`. -/
theorem section_ball_subset_block {G : _root_.SimpleGraph V} {k ℓ : ℕ} {T : Fin k → V}
    {X : Fin ℓ → Set V} (hPD : G.IsPathDecomposition X)
    {a₃ a₄ Δ : ℕ} (ha₄ : a₄ < ℓ)
    (hΔ : ∀ w ∈ nonterminalSet T, (∃ j : Fin ℓ, a₃ ≤ j.val ∧ j.val ≤ a₄ ∧ w ∈ X j) →
      bagCount X w ≤ Δ)
    (r : ℕ) {v : V} (hvT : v ∈ nonterminalSet T) {j : Fin ℓ}
    (hj_lo : a₃ = 0 ∨ a₃ + r * Δ ≤ j.val)
    (hj_hi : a₄ + 1 = ℓ ∨ j.val + r * Δ ≤ a₄)
    (hvj : v ∈ X j)
    {u : V} (huT : u ∈ nonterminalSet T) (hub : u ∈ nonterminalBallSet G T r v) :
    ∃ j' : Fin ℓ, a₃ ≤ j'.val ∧ j'.val ≤ a₄ ∧
      j.val ≤ j'.val + r * Δ ∧ j'.val ≤ j.val + r * Δ ∧ u ∈ X j' := by
  have _ := ha₄
  obtain ⟨w, hwl, hws⟩ := ((mem_nonterminalBallSet_of_notMem hvT).mp hub).resolve_left huT
  induction r generalizing u with
  | zero =>
    cases w with
    | nil => exact ⟨j, by rcases hj_lo with rfl | h <;> omega,
        by rcases hj_hi with h | h <;> omega, by simp, by simp, hvj⟩
    | cons _ _ => simp at hwl
  | succ r ih =>
    have hr_step : r * Δ + Δ = (r + 1) * Δ := by ring
    rcases walk_eq_nil_or_concat w with h0 | ⟨y, p, hyu, rfl⟩
    · cases w with
      | nil => exact ⟨j, by rcases hj_lo with rfl | h <;> omega,
          by rcases hj_hi with h | h <;> omega, by omega, by omega, hvj⟩
      | cons _ _ => simp at h0
    simp only [_root_.SimpleGraph.Walk.length_concat] at hwl
    have hps : ∀ x ∈ p.support, x ∉ terminalSet T := fun x hx ↦
      hws x (by rw [_root_.SimpleGraph.Walk.support_concat]; exact List.mem_append_left _ hx)
    have hyT : y ∈ nonterminalSet T := hps y p.end_mem_support
    have hyb : y ∈ nonterminalBallSet G T r v :=
      (mem_nonterminalBallSet_of_notMem hvT).mpr (Or.inr ⟨p, by omega, hps⟩)
    obtain ⟨jy, hjy_a3, hjy_a4, hjy1, hjy2, hy_jy⟩ :=
      ih (hj_lo.imp id fun h ↦ by omega) (hj_hi.imp id fun h ↦ by omega)
        hyT hyb p (by omega) hps
    obtain ⟨b, hy_b, hu_b⟩ := hPD.exists_bag_of_adj hyu
    have hy_bc : bagCount X y ≤ Δ := hΔ y hyT ⟨jy, hjy_a3, hjy_a4, hy_jy⟩
    have hb_lo : jy.val < b.val + Δ := by
      rcases le_or_gt b jy with hle | hgt
      · have := span_le_bagCount hPD hle hy_b hy_jy; omega
      · have : jy.val < b.val := hgt; omega
    have hb_hi : b.val < jy.val + Δ := by
      rcases le_or_gt jy b with hle | hgt
      · have := span_le_bagCount hPD hle hy_jy hy_b; omega
      · have : b.val < jy.val := hgt; omega
    exact ⟨b, by rcases hj_lo with rfl | h <;> omega,
      by rcases hj_hi with h | h <;> omega, by omega, by omega, hu_b⟩

/-- Localization of modified edges: any edge whose status changes between `G` and
`rewireGraph G T X ρ s₁ s₂` inside a section `[a₃, a₄]` has both endpoints non-terminal with every
one of their bag occurrences lying in `[s₁ - 2 * Δ, s₂ + 2 * Δ]`. -/
theorem rewireGraph_adj_iff_of_outside_window {G : _root_.SimpleGraph V} {k ℓ p : ℕ}
    {T : Fin k → V} {X : Fin ℓ → Set V} {ρ : V → Fin p} (hR : IsRankedPathDecomp G X ρ)
    {a₃ a₄ Δ : ℕ} {s₁ s₂ : Fin ℓ} (ha₄ : a₄ < ℓ)
    (hleft : a₃ = 0 ∨ a₃ + Δ ≤ s₁.val)
    (hright : a₄ + 1 = ℓ ∨ s₂.val + Δ ≤ a₄)
    (hΔ : ∀ w ∈ nonterminalSet T, (∃ j : Fin ℓ, a₃ ≤ j.val ∧ j.val ≤ a₄ ∧ w ∈ X j) →
      bagCount X w ≤ Δ)
    (hs₁ : a₃ ≤ s₁.val) (hs : s₁ < s₂) (hs₂ : s₂.val ≤ a₄)
    (hrnt : RankPreservesNonterminal T X ρ s₁ s₂)
    {a b : V} (ha_far : a ∈ terminalSet T ∨
      ∃ ja : Fin ℓ, a ∈ X ja ∧ (ja.val + 2 * Δ ≤ s₁.val ∨ s₂.val + 2 * Δ ≤ ja.val)) :
    (rewireGraph G T X ρ s₁ s₂).Adj a b ↔ G.Adj a b := by
  have _ := ha₄
  have _ := hs
  rcases ha_far with haT | ⟨ja, haja, hja_far⟩
  · exact rewireGraph_adj_of_mem_terminalSet hrnt haT
  by_cases haT : a ∈ terminalSet T
  · exact rewireGraph_adj_of_mem_terminalSet hrnt haT
  by_cases hbT : b ∈ terminalSet T
  · rw [(rewireGraph G T X ρ s₁ s₂).adj_comm, G.adj_comm]
    exact rewireGraph_adj_of_mem_terminalSet hrnt hbT
  have hPD := hR.isPathDecomp
  have hspan_from_cut {w u : V} {sc : Fin ℓ} (hsc : s₁.val ≤ sc.val ∧ sc.val ≤ s₂.val)
      (hw : w ∈ X sc \ terminalSet T) (huT : u ∈ nonterminalSet T) (hadj : G.Adj u w)
      {ju : Fin ℓ} (huju : u ∈ X ju) :
      sc.val < ju.val + 2 * Δ ∧ ju.val < sc.val + 2 * Δ := by
    obtain ⟨c, huc, hwc⟩ := hPD.exists_bag_of_adj hadj
    have hwc_bc := hΔ w hw.2 ⟨sc, by omega, by omega, hw.1⟩
    have hc_dist : sc.val < c.val + Δ ∧ c.val < sc.val + Δ := by
      constructor
      · rcases le_or_gt c sc with hle | hgt
        · have := span_le_bagCount hPD hle hwc hw.1; omega
        · have : sc.val < c.val := hgt; omega
      · rcases le_or_gt sc c with hle | hgt
        · have := span_le_bagCount hPD hle hw.1 hwc; omega
        · have : c.val < sc.val := hgt; omega
    have hc_a3 : a₃ ≤ c.val := by rcases hleft with rfl | h <;> omega
    have hc_a4 : c.val ≤ a₄ := by rcases hright with h | h <;> omega
    have huc_bc := hΔ u huT ⟨c, hc_a3, hc_a4, huc⟩
    have hju_dist : c.val < ju.val + Δ ∧ ju.val < c.val + Δ := by
      constructor
      · rcases le_or_gt ju c with hle | hgt
        · have := span_le_bagCount hPD hle huju huc; omega
        · have : c.val < ju.val := hgt; omega
      · rcases le_or_gt c ju with hle | hgt
        · have := span_le_bagCount hPD hle huc huju; omega
        · have : ju.val < c.val := hgt; omega
    omega
  have han1 : a ∉ X s₁ := fun h ↦ by
    have hbc := hΔ a haT ⟨s₁, hs₁, by have : s₁.val < s₂.val := hs; omega, h⟩
    rcases le_or_gt ja s₁ with hle | hgt
    · have := span_le_bagCount hPD hle haja h; omega
    · have := span_le_bagCount hPD hgt.le h haja; omega
  have han2 : a ∉ X s₂ := fun h ↦ by
    have hbc := hΔ a haT ⟨s₂, by have : s₁.val < s₂.val := hs; omega, hs₂, h⟩
    rcases le_or_gt ja s₂ with hle | hgt
    · have := span_le_bagCount hPD hle haja h; omega
    · have := span_le_bagCount hPD hgt.le h haja; omega
  have hnd1 : ¬ rewireDelDir G T X s₁ s₂ a b := by
    rintro (⟨_, hb1, hadj⟩ | ⟨_, hb2, hadj⟩)
    · have := hspan_from_cut ⟨le_rfl, hs.le⟩ hb1 haT hadj haja
      omega
    · have := hspan_from_cut ⟨hs.le, le_rfl⟩ hb2 haT hadj haja
      omega
  have hnd2 : ¬ rewireDelDir G T X s₁ s₂ b a :=
    fun h ↦ h.elim (fun h1 ↦ han1 h1.2.1.1) (fun h2 ↦ han2 h2.2.1.1)
  have hna1 : ¬ rewireAddDir G T X ρ s₁ s₂ a b := by
    rintro (⟨_, _, w, hw1, _, hadj⟩ | ⟨_, _, w, hw2, _, hadj⟩)
    · have := hspan_from_cut ⟨le_rfl, hs.le⟩ hw1 haT hadj haja
      omega
    · have := hspan_from_cut ⟨hs.le, le_rfl⟩ hw2 haT hadj haja
      omega
  have hna2 : ¬ rewireAddDir G T X ρ s₁ s₂ b a :=
    fun h ↦ h.elim (fun h1 ↦ han2 h1.2.1) (fun h2 ↦ han1 h2.2.1)
  simp only [rewireGraph, hnd1, hnd2, hna1, hna2, not_false_eq_true, and_true, or_false]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩

end RewirePreservesFO

end Papers.arxiv_2210_09899
