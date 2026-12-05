module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Dubroff, António Girão, Eoin
   Hurley, Corrine Yap, "Tower Gaps in Multicolour Ramsey Numbers", arXiv:2202.14032 (v2),
   https://arxiv.org/abs/2202.14032, DOI: https://doi.org/10.1017/fms.2023.89. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.Hypergraph.Basic
public import PaperLib.Combinatorics.Hypergraph.Degeneracy
public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
public import PaperLib.Combinatorics.PermutationPattern.Defs
public import PaperLib.Analysis.SpecialFunctions.BinaryTower
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log

/-!
# Core Definitions for Dubroff–Girão–Hurley–Yap (`arXiv:2202.14032v2`)

Defines the shared objects used throughout the formalization of
"Tower Gaps in Multicolour Ramsey Numbers" (`v1` preprint titled
"New Stepping-Up Constructions for Multicoloured Hypergraphs"), reusing canonical
`PaperLib` carriers (`Real.binaryTower`, `TauCeti.UniformHypergraph.IsDegenerate`,
`Finset.hypergraphRamsey₂`, `IsOrderIsomorphic`):

* `rainbowRamsey` and `cliqueRainbowRamsey` — generalized hypergraph Ramsey numbers
  $r_k(G; q, p)$ and $r_k(t; q, p)$ on `TauCeti.UniformHypergraph`, together with
  $(t; q, p)$-rainbow colourings (`IsRainbow`) and the bridge to
  `Finset.hypergraphRamsey₂`.
* Sequence pattern predicates — `IsHomogeneous`, `IsMaxInduced`, `ContainsMaxInducedPattern`,
  `HasUniqueMax`, `IsSeparated`, `ContainsSeparatedPattern`, `HasLeftProperty`,
  `HasRightProperty`, `HasUniqueLocalMin`, `HasMaxInducedEH`, `numDistinctValues`.
* Binary vector `delta` and `deltaSeq` on `Fin (2 ^ m)` (identifying $\{0, 1\}^m$ with
  `Fin (2 ^ m)` via binary expansion so reverse-lexicographic order coincides with `<`).
* Generalized, balanced, and Conlon–Fox–Rödl hedgehogs (`generalizedHedgehog`,
  `balancedHedgehog`, `cfrHedgehog`) and `piercingNumber`.
-/

public section

namespace Papers.arxiv_2202_14032

open Finset

/-! ### Generalized Hypergraph Ramsey Numbers -/

/-- The finite set of colours spanned by the image of a `k`-uniform hypergraph `G`
under a vertex embedding `f : W ↪ Fin n` and an edge `q`-colouring `c`. -/
def colorSet {k n q : ℕ} {W : Type*} (G : TauCeti.UniformHypergraph k W)
    (c : {e : Finset (Fin n) // e.card = k} → Fin q) (f : W ↪ Fin n) : Finset (Fin q) :=
  G.edges.attach.image fun ⟨e, he⟩ => c ⟨e.map f, by rw [Finset.card_map]; exact G.edge_card e he⟩

/-- Membership characterization of `colorSet`. -/
@[simp]
lemma mem_colorSet_iff {k n q : ℕ} {W : Type*} {G : TauCeti.UniformHypergraph k W}
    {c : {e : Finset (Fin n) // e.card = k} → Fin q} {f : W ↪ Fin n} {col : Fin q} :
    col ∈ colorSet G c f ↔
      ∃ (e : Finset W) (he : e ∈ G.edges),
        c ⟨e.map f, by rw [Finset.card_map]; exact G.edge_card e he⟩ = col := by
  unfold colorSet
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]

/-- A copy `f` of `G` in `K_n^{(k)}` spans fewer than `p` colours under `c`. -/
def SpansFewColors {k n q : ℕ} {W : Type*} (G : TauCeti.UniformHypergraph k W)
    (c : {e : Finset (Fin n) // e.card = k} → Fin q) (f : W ↪ Fin n) (p : ℕ) : Prop :=
  (colorSet G c f).card < p

/-- Unfolding lemma for `SpansFewColors`. -/
lemma spansFewColors_iff {k n q : ℕ} {W : Type*} {G : TauCeti.UniformHypergraph k W}
    {c : {e : Finset (Fin n) // e.card = k} → Fin q} {f : W ↪ Fin n} {p : ℕ} :
    SpansFewColors G c f p ↔ (colorSet G c f).card < p := by rfl

/-- Every `q`-colouring of `K_n^{(k)}` contains a copy of `G` spanning fewer than `p` colours. -/
def IsRainbowRamsey (k : ℕ) {W : Type*} (G : TauCeti.UniformHypergraph k W)
    (q p n : ℕ) : Prop :=
  ∀ c : {e : Finset (Fin n) // e.card = k} → Fin q, ∃ f : W ↪ Fin n, SpansFewColors G c f p

/-- Unfolding lemma for `IsRainbowRamsey`. -/
lemma isRainbowRamsey_iff {k : ℕ} {W : Type*} {G : TauCeti.UniformHypergraph k W} {q p n : ℕ} :
    IsRainbowRamsey k G q p n ↔
      ∀ c : {e : Finset (Fin n) // e.card = k} → Fin q,
        ∃ f : W ↪ Fin n, SpansFewColors G c f p := by rfl

/-- The generalized hypergraph Ramsey number $r_k(G; q, p)$: the smallest integer `n`
such that every `q`-colouring of $K_n^{(k)}$ contains a copy of `G` spanning fewer than
`p` colours. -/
noncomputable def rainbowRamsey (k : ℕ) {W : Type*} (G : TauCeti.UniformHypergraph k W)
    (q p : ℕ) : ℕ :=
  sInf {n : ℕ | IsRainbowRamsey k G q p n}

/-- Definition lemma for `rainbowRamsey`. -/
lemma rainbowRamsey_def (k : ℕ) {W : Type*} (G : TauCeti.UniformHypergraph k W) (q p : ℕ) :
    rainbowRamsey k G q p = sInf {n : ℕ | IsRainbowRamsey k G q p n} := by rfl

/-- The clique generalized hypergraph Ramsey number $r_k(t; q, p) = r_k(K_t^{(k)}; q, p)$. -/
noncomputable def cliqueRainbowRamsey (k t q p : ℕ) : ℕ :=
  rainbowRamsey k (TauCeti.UniformHypergraph.complete k (Fin t)) q p

/-- Definition lemma for `cliqueRainbowRamsey`. -/
lemma cliqueRainbowRamsey_def (k t q p : ℕ) :
    cliqueRainbowRamsey k t q p =
      rainbowRamsey k (TauCeti.UniformHypergraph.complete k (Fin t)) q p := by rfl

/-- The set of colours appearing on `k`-subsets of `S` under colouring `c`. -/
def cliqueColorSet {k q n : ℕ} (c : {e : Finset (Fin n) // e.card = k} → Fin q)
    (S : Finset (Fin n)) : Finset (Fin q) :=
  (S.powersetCard k).attach.image fun ⟨e, he⟩ => c ⟨e, (Finset.mem_powersetCard.mp he).2⟩

/-- Membership characterization of `cliqueColorSet`. -/
@[simp]
lemma mem_cliqueColorSet_iff {k q n : ℕ} {c : {e : Finset (Fin n) // e.card = k} → Fin q}
    {S : Finset (Fin n)} {col : Fin q} :
    col ∈ cliqueColorSet c S ↔
      ∃ (e : Finset (Fin n)) (he : e.card = k), e ⊆ S ∧ c ⟨e, he⟩ = col := by
  unfold cliqueColorSet
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_powersetCard]
  exact ⟨fun ⟨e, ⟨hs, hc⟩, h⟩ => ⟨e, hc, hs, h⟩, fun ⟨e, hc, hs, h⟩ => ⟨e, ⟨hs, hc⟩, h⟩⟩

/-- A `q`-colouring `c` of $K_n^{(k)}$ is `(t; q, p)`-rainbow if every `t`-subset of vertices
spans at least `p` colours. -/
def IsRainbow (k t q p n : ℕ) (c : {e : Finset (Fin n) // e.card = k} → Fin q) : Prop :=
  ∀ S : Finset (Fin n), S.card = t → p ≤ (cliqueColorSet c S).card

/-- Unfolding lemma for `IsRainbow`. -/
lemma isRainbow_iff {k t q p n : ℕ} {c : {e : Finset (Fin n) // e.card = k} → Fin q} :
    IsRainbow k t q p n c ↔
      ∀ S : Finset (Fin n), S.card = t → p ≤ (cliqueColorSet c S).card := by rfl

/-- `IsRainbowRamsey` is upward-closed in `n`. -/
lemma isRainbowRamsey_mono_n {k : ℕ} {W : Type*} {G : TauCeti.UniformHypergraph k W}
    {q p n m : ℕ} (hnm : n ≤ m) (h : IsRainbowRamsey k G q p n) :
    IsRainbowRamsey k G q p m := by
  intro c
  let emb : Fin n ↪ Fin m := Fin.castLEEmb hnm
  let c' : {e : Finset (Fin n) // e.card = k} → Fin q :=
    fun e => c ⟨e.1.map emb, by rw [Finset.card_map]; exact e.2⟩
  obtain ⟨f, hf⟩ := h c'
  refine ⟨f.trans emb, ?_⟩
  rw [spansFewColors_iff] at hf ⊢
  have hEq : colorSet G c (f.trans emb) = colorSet G c' f := by
    ext col
    simp only [mem_colorSet_iff, c']
    constructor <;> rintro ⟨e, he, hcol⟩ <;> refine ⟨e, he, ?_⟩
    · convert hcol using 2
      ext x
      simp [Finset.mem_map, Function.Embedding.trans_apply]
    · convert hcol using 2
      ext x
      simp [Finset.mem_map, Function.Embedding.trans_apply]
  rwa [hEq]

/-- Existence of a finite generalized Ramsey number for any finite hypergraph `G` when `p ≥ 2`,
deduced from the classical hypergraph Ramsey theorem `Finset.exists_isHypergraphRamsey`. -/
lemma exists_isRainbowRamsey {k : ℕ} {W : Type*} [Finite W]
    (G : TauCeti.UniformHypergraph k W) (q : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    ∃ n : ℕ, IsRainbowRamsey k G q p n := by
  have := Fintype.ofFinite W
  obtain ⟨N, hN⟩ := Finset.exists_isHypergraphRamsey k (fun _ : Fin q => Fintype.card W)
  refine ⟨N, fun c => ?_⟩
  obtain ⟨col, S, hScard, hmono⟩ := Finset.isHypergraphRamsey_iff.mp hN c
  have hEqv : W ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hScard])
  let f : W ↪ Fin N :=
    ⟨fun w => (hEqv w).1, fun _ _ h => hEqv.injective (Subtype.ext h)⟩
  refine ⟨f, ?_⟩
  rw [spansFewColors_iff]
  have hsub : colorSet G c f ⊆ {col} := by
    intro col' hcol'
    rw [mem_colorSet_iff] at hcol'
    obtain ⟨e, he, rfl⟩ := hcol'
    rw [Finset.mem_singleton]
    exact Finset.isUniformMono_iff.mp hmono (e.map f) _ (fun x hx => by
      rw [Finset.mem_map] at hx
      obtain ⟨w, -, rfl⟩ := hx
      exact (hEqv w).2)
  calc (colorSet G c f).card ≤ ({col} : Finset (Fin q)).card := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton col
    _ < p := by omega

/-- `rainbowRamsey k G q p ≤ n ↔ IsRainbowRamsey k G q p n` whenever `p ≥ 2` and `W` is finite. -/
lemma rainbowRamsey_le_iff {k : ℕ} {W : Type*} [Finite W]
    {G : TauCeti.UniformHypergraph k W} {q p n : ℕ} (hp : 2 ≤ p) :
    rainbowRamsey k G q p ≤ n ↔ IsRainbowRamsey k G q p n := by
  constructor
  · intro hle
    have hne : {m : ℕ | IsRainbowRamsey k G q p m}.Nonempty := exists_isRainbowRamsey G q hp
    exact isRainbowRamsey_mono_n hle (Nat.sInf_mem hne)
  · intro h
    exact Nat.sInf_le h

/-- `n < rainbowRamsey k G q p` iff there exists a `q`-colouring of $K_n^{(k)}$ in which
every copy of `G` spans at least `p` colours. -/
lemma lt_rainbowRamsey_iff {k : ℕ} {W : Type*} [Finite W]
    {G : TauCeti.UniformHypergraph k W} {q p n : ℕ} (hp : 2 ≤ p) :
    n < rainbowRamsey k G q p ↔
      ∃ c : {e : Finset (Fin n) // e.card = k} → Fin q,
        ∀ f : W ↪ Fin n, p ≤ (colorSet G c f).card := by
  rw [← not_le, rainbowRamsey_le_iff hp, isRainbowRamsey_iff]
  push Not
  simp only [spansFewColors_iff, not_lt]

/-- `Fintype.card W ≤ rainbowRamsey k G q p` whenever `1 ≤ q` and `2 ≤ p`. -/
lemma card_le_rainbowRamsey {k : ℕ} {W : Type*} [Fintype W]
    (G : TauCeti.UniformHypergraph k W) {q p : ℕ} (hq : 1 ≤ q) (hp : 2 ≤ p) :
    Fintype.card W ≤ rainbowRamsey k G q p := by
  have hmem : IsRainbowRamsey k G q p (rainbowRamsey k G q p) :=
    (rainbowRamsey_le_iff hp).mp le_rfl
  let c0 : {e : Finset (Fin (rainbowRamsey k G q p)) // e.card = k} → Fin q :=
    fun _ => ⟨0, hq⟩
  obtain ⟨f, -⟩ := hmem c0
  simpa using Fintype.card_le_of_injective f f.injective

/-- For a complete hypergraph $K_t^{(k)}$, the colour set of an embedding `f : Fin t ↪ Fin n`
equals `cliqueColorSet c (Finset.univ.map f)`. -/
lemma colorSet_complete_eq {k t q n : ℕ}
    (c : {e : Finset (Fin n) // e.card = k} → Fin q) (f : Fin t ↪ Fin n) :
    colorSet (TauCeti.UniformHypergraph.complete k (Fin t)) c f =
      cliqueColorSet c (Finset.univ.map f) := by
  ext col
  simp only [mem_colorSet_iff, TauCeti.UniformHypergraph.mem_edges_complete,
    mem_cliqueColorSet_iff]
  constructor
  · rintro ⟨e, hecard, rfl⟩
    exact ⟨e.map f, by rw [Finset.card_map]; exact hecard,
      Finset.map_subset_map.mpr (Finset.subset_univ e), rfl⟩
  · rintro ⟨e', hecard, hsub, rfl⟩
    let e : Finset (Fin t) := Finset.univ.filter (fun x => f x ∈ e')
    have hmap : e.map f = e' := by
      ext y
      simp only [Finset.mem_map, e, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy
        have hy' := hsub hy
        rw [Finset.mem_map] at hy'
        obtain ⟨x, -, rfl⟩ := hy'
        exact ⟨x, hy, rfl⟩
    have hecard' : e.card = k := by
      rw [← Finset.card_map f, hmap, hecard]
    refine ⟨e, hecard', ?_⟩
    congr 1
    exact Subtype.ext hmap

/-- `n < cliqueRainbowRamsey k t q p` iff there exists a `(t; q, p)`-rainbow colouring of
$K_n^{(k)}$ (matching Section 3 of the paper). -/
lemma lt_cliqueRainbowRamsey_iff_exists_isRainbow {k t q p n : ℕ} (hp : 2 ≤ p) :
    n < cliqueRainbowRamsey k t q p ↔
      ∃ c : {e : Finset (Fin n) // e.card = k} → Fin q, IsRainbow k t q p n c := by
  rw [cliqueRainbowRamsey_def, lt_rainbowRamsey_iff hp]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun S hS => ?_⟩
    have hEqv : Fin t ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hS])
    let f : Fin t ↪ Fin n := ⟨fun i => (hEqv i).1, fun _ _ h => hEqv.injective (Subtype.ext h)⟩
    have hmap : Finset.univ.map f = S := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, f]
      constructor
      · rintro ⟨i, rfl⟩; exact (hEqv i).2
      · intro hx; exact ⟨hEqv.symm ⟨x, hx⟩, congrArg Subtype.val (hEqv.apply_symm_apply ⟨x, hx⟩)⟩
    have h := hc f
    rw [colorSet_complete_eq, hmap] at h
    exact h
  · rintro ⟨c, hc⟩
    refine ⟨c, fun f => ?_⟩
    rw [colorSet_complete_eq]
    exact hc (Finset.univ.map f) (by rw [Finset.card_map, Finset.card_fin])

/-- Bridge to upstream `Finset.hypergraphRamsey₂`: when `q = p = 2`,
`cliqueRainbowRamsey k t 2 2 = Finset.hypergraphRamsey₂ k t t`. -/
lemma cliqueRainbowRamsey_two_two_eq_hypergraphRamsey₂ (k t : ℕ) :
    cliqueRainbowRamsey k t 2 2 = Finset.hypergraphRamsey₂ k t t := by
  apply le_antisymm
  · rw [cliqueRainbowRamsey_def, rainbowRamsey_le_iff (by norm_num), isRainbowRamsey_iff]
    intro c
    have hR := Finset.isHypergraphRamsey₂_hypergraphRamsey₂ k t t
    rw [Finset.isHypergraphRamsey₂_iff] at hR
    rcases hR c with ⟨S, hS, hmono⟩ | ⟨S, hS, hmono⟩
    · have hEqv : Fin t ≃ S :=
        Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hS])
      let f : Fin t ↪ Fin (Finset.hypergraphRamsey₂ k t t) :=
        ⟨fun i => (hEqv i).1, fun _ _ h => hEqv.injective (Subtype.ext h)⟩
      refine ⟨f, ?_⟩
      rw [spansFewColors_iff]
      have hsub : colorSet (TauCeti.UniformHypergraph.complete k (Fin t)) c f ⊆ {0} := by
        intro col hcol
        rw [mem_colorSet_iff] at hcol
        obtain ⟨e, -, rfl⟩ := hcol
        rw [Finset.mem_singleton]
        exact Finset.isUniformMono_iff.mp hmono _ _ (fun x hx => by
          rw [Finset.mem_map] at hx; obtain ⟨w, -, rfl⟩ := hx; exact (hEqv w).2)
      calc (colorSet _ c f).card ≤ ({0} : Finset (Fin 2)).card := Finset.card_le_card hsub
        _ < 2 := by norm_num
    · have hEqv : Fin t ≃ S :=
        Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hS])
      let f : Fin t ↪ Fin (Finset.hypergraphRamsey₂ k t t) :=
        ⟨fun i => (hEqv i).1, fun _ _ h => hEqv.injective (Subtype.ext h)⟩
      refine ⟨f, ?_⟩
      rw [spansFewColors_iff]
      have hsub : colorSet (TauCeti.UniformHypergraph.complete k (Fin t)) c f ⊆ {1} := by
        intro col hcol
        rw [mem_colorSet_iff] at hcol
        obtain ⟨e, -, rfl⟩ := hcol
        rw [Finset.mem_singleton]
        exact Finset.isUniformMono_iff.mp hmono _ _ (fun x hx => by
          rw [Finset.mem_map] at hx; obtain ⟨w, -, rfl⟩ := hx; exact (hEqv w).2)
      calc (colorSet _ c f).card ≤ ({1} : Finset (Fin 2)).card := Finset.card_le_card hsub
        _ < 2 := by norm_num
  · rw [Finset.hypergraphRamsey₂_le_iff, Finset.isHypergraphRamsey₂_iff]
    intro c
    have hR : IsRainbowRamsey k (TauCeti.UniformHypergraph.complete k (Fin t)) 2 2
        (cliqueRainbowRamsey k t 2 2) := by
      rw [cliqueRainbowRamsey_def]
      exact (rainbowRamsey_le_iff (by norm_num)).mp le_rfl
    obtain ⟨f, hf⟩ := hR c
    rw [spansFewColors_iff, colorSet_complete_eq] at hf
    let S := Finset.univ.map f
    have hScard : S.card = t := by simp [S]
    let cols := cliqueColorSet c S
    have hcols_card : cols.card ≤ 1 := Nat.lt_succ_iff.mp hf
    by_cases hne : cols.Nonempty
    · obtain ⟨col, hcol⟩ := Finset.card_eq_one.mp (le_antisymm hcols_card hne.card_pos)
      have hmono : Finset.IsUniformMono k c col S := by
        rw [Finset.isUniformMono_iff]
        intro e hecard hesub
        have hmem : c ⟨e, hecard⟩ ∈ cols :=
          mem_cliqueColorSet_iff.mpr ⟨e, hecard, hesub, rfl⟩
        rw [hcol, Finset.mem_singleton] at hmem
        exact hmem
      fin_cases col
      · exact Or.inl ⟨S, hScard, hmono⟩
      · exact Or.inr ⟨S, hScard, hmono⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      left
      refine ⟨S, hScard, ?_⟩
      rw [Finset.isUniformMono_iff]
      intro e hecard hesub
      have hmem : c ⟨e, hecard⟩ ∈ cols :=
        mem_cliqueColorSet_iff.mpr ⟨e, hecard, hesub, rfl⟩
      rw [hne] at hmem
      exact (Finset.notMem_empty _ hmem).elim

/-- `cliqueRainbowRamsey` is monotone in `t`. -/
lemma cliqueRainbowRamsey_mono_t {k t₁ t₂ q p : ℕ} (hp : 2 ≤ p) (ht : t₁ ≤ t₂) :
    cliqueRainbowRamsey k t₁ q p ≤ cliqueRainbowRamsey k t₂ q p := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc⟩ := (lt_cliqueRainbowRamsey_iff_exists_isRainbow hp).mp hlt
  have hR : IsRainbowRamsey k (TauCeti.UniformHypergraph.complete k (Fin t₂)) q p
      (cliqueRainbowRamsey k t₂ q p) := by
    rw [cliqueRainbowRamsey_def]
    exact (rainbowRamsey_le_iff hp).mp le_rfl
  obtain ⟨f, hf⟩ := hR c
  rw [spansFewColors_iff, colorSet_complete_eq] at hf
  let S₂ := Finset.univ.map f
  have hS₂ : S₂.card = t₂ := by simp [S₂]
  obtain ⟨S₁, hsub, hS₁⟩ := Finset.exists_subset_card_eq (hS₂ ▸ ht)
  have hcS₁ := hc S₁ hS₁
  have himg : cliqueColorSet c S₁ ⊆ cliqueColorSet c S₂ := by
    intro col hcol
    rw [mem_cliqueColorSet_iff] at hcol ⊢
    obtain ⟨e, he, hes, rfl⟩ := hcol
    exact ⟨e, he, hes.trans hsub, rfl⟩
  have hcard_le : (cliqueColorSet c S₁).card ≤ (cliqueColorSet c S₂).card :=
    Finset.card_le_card himg
  change (cliqueColorSet c S₂).card < p at hf
  omega

/-- `cliqueRainbowRamsey` is monotone in `q`. -/
lemma cliqueRainbowRamsey_mono_q {k t q₁ q₂ p : ℕ} (hp : 2 ≤ p) (hq : q₁ ≤ q₂) :
    cliqueRainbowRamsey k t q₁ p ≤ cliqueRainbowRamsey k t q₂ p := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc⟩ := (lt_cliqueRainbowRamsey_iff_exists_isRainbow hp).mp hlt
  let c' : {e : Finset (Fin (cliqueRainbowRamsey k t q₂ p)) // e.card = k} → Fin q₂ :=
    fun e => Fin.castLE hq (c e)
  have hc' : IsRainbow k t q₂ p (cliqueRainbowRamsey k t q₂ p) c' := by
    intro S hS
    have h1 : p ≤ (cliqueColorSet c S).card := hc S hS
    have hcomp : cliqueColorSet c' S = (cliqueColorSet c S).image (Fin.castLE hq) := by
      ext col
      simp only [mem_cliqueColorSet_iff, Finset.mem_image, c']
      constructor
      · rintro ⟨e, he, hes, rfl⟩
        exact ⟨c ⟨e, he⟩, ⟨e, he, hes, rfl⟩, rfl⟩
      · rintro ⟨col₀, ⟨e, he, hes, rfl⟩, rfl⟩
        exact ⟨e, he, hes, rfl⟩
    rw [hcomp, Finset.card_image_of_injective _ (Fin.castLE_injective hq)]
    exact h1
  have hlt' : cliqueRainbowRamsey k t q₂ p < cliqueRainbowRamsey k t q₂ p :=
    (lt_cliqueRainbowRamsey_iff_exists_isRainbow hp).mpr ⟨c', hc'⟩
  omega

/-- `cliqueRainbowRamsey` is antitone in `p` (for `2 ≤ p₁ ≤ p₂`). -/
lemma cliqueRainbowRamsey_antitone_p {k t q p₁ p₂ : ℕ} (hp₁ : 2 ≤ p₁) (hp : p₁ ≤ p₂) :
    cliqueRainbowRamsey k t q p₂ ≤ cliqueRainbowRamsey k t q p₁ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc⟩ := (lt_cliqueRainbowRamsey_iff_exists_isRainbow (hp₁.trans hp)).mp hlt
  have hc' : IsRainbow k t q p₁ (cliqueRainbowRamsey k t q p₁) c :=
    fun S hS => le_trans hp (hc S hS)
  have hlt' : cliqueRainbowRamsey k t q p₁ < cliqueRainbowRamsey k t q p₁ :=
    (lt_cliqueRainbowRamsey_iff_exists_isRainbow hp₁).mpr ⟨c, hc'⟩
  omega

/-- Lifting uniformity by 1 at the cost of increasing clique size by 1:
$r_k(t; q, p) \le r_{k+1}(t + 1; q, p)$ for $p \ge 2$. -/
lemma cliqueRainbowRamsey_le_succ_k {k t q p : ℕ} (hp : 2 ≤ p) :
    cliqueRainbowRamsey k t q p ≤ cliqueRainbowRamsey (k + 1) (t + 1) q p := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc⟩ := (lt_cliqueRainbowRamsey_iff_exists_isRainbow hp).mp hlt
  let n := cliqueRainbowRamsey (k + 1) (t + 1) q p
  let c' : {e : Finset (Fin n) // e.card = k + 1} → Fin q := fun ⟨e, he⟩ =>
    have hne : e.Nonempty := Finset.card_pos.mp (by omega)
    c ⟨e.erase (e.max' hne), by
      rw [Finset.card_erase_of_mem (Finset.max'_mem e hne), he]
      omega⟩
  have hc' : IsRainbow (k + 1) (t + 1) q p n c' := by
    intro S hS
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hSne
    let S' := S.erase m
    have hS' : S'.card = t := by
      rw [Finset.card_erase_of_mem (Finset.max'_mem S hSne), hS]; omega
    have h1 := hc S' hS'
    have hsub : cliqueColorSet c S' ⊆ cliqueColorSet c' S := by
      intro col hcol
      rw [mem_cliqueColorSet_iff] at hcol ⊢
      obtain ⟨e, hecard, hesub, rfl⟩ := hcol
      have hm_not : m ∉ e := fun hm => (Finset.notMem_erase m S) (hesub hm)
      let e' := insert m e
      have he'card : e'.card = k + 1 := by
        rw [Finset.card_insert_of_notMem hm_not, hecard]
      have he'sub : e' ⊆ S := Finset.insert_subset (Finset.max'_mem S hSne)
        (hesub.trans (Finset.erase_subset m S))
      have he'ne : e'.Nonempty := Finset.insert_nonempty m e
      have hmax : e'.max' he'ne = m := by
        apply le_antisymm
        · exact Finset.max'_le _ _ _ (fun x hx => Finset.le_max' S x (he'sub hx))
        · exact Finset.le_max' e' m (Finset.mem_insert_self m e)
      refine ⟨e', he'card, he'sub, ?_⟩
      simp only [c', hmax, e', Finset.erase_insert hm_not]
    exact h1.trans (Finset.card_le_card hsub)
  have hlt' : n < n := (lt_cliqueRainbowRamsey_iff_exists_isRainbow hp).mpr ⟨c', hc'⟩
  omega

/-- Iterated uniformity lifting: for `k₁ ≤ k₂`, `r_{k₁}(t; q, p) ≤ r_{k₂}(t + (k₂ - k₁); q, p)`. -/
lemma cliqueRainbowRamsey_le_of_le_k {k₁ k₂ t q p : ℕ} (hk : k₁ ≤ k₂) (hp : 2 ≤ p) :
    cliqueRainbowRamsey k₁ t q p ≤ cliqueRainbowRamsey k₂ (t + (k₂ - k₁)) q p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  clear hk
  induction d with
  | zero => simp
  | succ d ih =>
    calc cliqueRainbowRamsey k₁ t q p
        ≤ cliqueRainbowRamsey (k₁ + d) (t + d) q p := ih
      _ ≤ cliqueRainbowRamsey (k₁ + d + 1) (t + d + 1) q p :=
          cliqueRainbowRamsey_le_succ_k hp

/-! ### Sequence Patterns, Max-Induced & Separated Subsequences -/

/-- A sequence is homogeneous if it is weakly increasing (`Monotone`) or
weakly decreasing (`Antitone`). -/
def IsHomogeneous {n : ℕ} {α : Type*} [LinearOrder α] (a : Fin n → α) : Prop :=
  Monotone a ∨ Antitone a

/-- Unfolding lemma for `IsHomogeneous`. -/
lemma isHomogeneous_iff {n : ℕ} {α : Type*} [LinearOrder α] {a : Fin n → α} :
    IsHomogeneous a ↔ Monotone a ∨ Antitone a := by rfl

/-- An increasing index subsequence `idx : Fin m ↪o Fin n` is *max-induced* in `a`
if for every consecutive pair `idx j, idx (j + 1)`, every element between them is
bounded above by `max (a (idx j)) (a (idx (j + 1)))`. -/
def IsMaxInduced {n m : ℕ} {α : Type*} [LinearOrder α]
    (a : Fin n → α) (idx : Fin m ↪o Fin n) : Prop :=
  ∀ (j : Fin m) (hj : j.val + 1 < m) (r : Fin n),
    idx j ≤ r → r ≤ idx ⟨j.val + 1, hj⟩ → a r ≤ max (a (idx j)) (a (idx ⟨j.val + 1, hj⟩))

/-- Unfolding lemma for `IsMaxInduced`. -/
lemma isMaxInduced_iff {n m : ℕ} {α : Type*} [LinearOrder α]
    {a : Fin n → α} {idx : Fin m ↪o Fin n} :
    IsMaxInduced a idx ↔
      ∀ (j : Fin m) (hj : j.val + 1 < m) (r : Fin n),
        idx j ≤ r → r ≤ idx ⟨j.val + 1, hj⟩ →
          a r ≤ max (a (idx j)) (a (idx ⟨j.val + 1, hj⟩)) := by rfl

/-- A sequence `a` contains `p` as a max-induced pattern if some max-induced subsequence
of `a` is order-isomorphic (`IsOrderIsomorphic`) to `p`. -/
def ContainsMaxInducedPattern {n m : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    (a : Fin n → α) (p : Fin m → β) : Prop :=
  ∃ idx : Fin m ↪o Fin n, IsMaxInduced a idx ∧ IsOrderIsomorphic (a ∘ idx) p

/-- Unfolding lemma for `ContainsMaxInducedPattern`. -/
lemma containsMaxInducedPattern_iff {n m : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {a : Fin n → α} {p : Fin m → β} :
    ContainsMaxInducedPattern a p ↔
      ∃ idx : Fin m ↪o Fin n, IsMaxInduced a idx ∧ IsOrderIsomorphic (a ∘ idx) p := by rfl

/-- A sequence has the *unique maximum property* if every nonempty interval `[l, r]`
attains its maximum at a unique index. -/
def HasUniqueMax {n : ℕ} {α : Type*} [LinearOrder α] (a : Fin n → α) : Prop :=
  ∀ l r : Fin n, l ≤ r →
    ∃! m : Fin n, l ≤ m ∧ m ≤ r ∧ ∀ j : Fin n, l ≤ j → j ≤ r → a j ≤ a m

/-- Unfolding lemma for `HasUniqueMax`. -/
lemma hasUniqueMax_iff {n : ℕ} {α : Type*} [LinearOrder α] {a : Fin n → α} :
    HasUniqueMax a ↔
      ∀ l r : Fin n, l ≤ r →
        ∃! m : Fin n, l ≤ m ∧ m ≤ r ∧ ∀ j : Fin n, l ≤ j → j ≤ r → a j ≤ a m := by rfl

/-- An increasing index subsequence `idx : Fin m ↪o Fin n` is *separated* if consecutive
indices differ by at least 2 (`idx j + 1 < idx (j + 1)`). -/
def IsSeparated {n m : ℕ} (idx : Fin m ↪o Fin n) : Prop :=
  ∀ (j : Fin m) (hj : j.val + 1 < m), (idx j).val + 1 < (idx ⟨j.val + 1, hj⟩).val

/-- Unfolding lemma for `IsSeparated`. -/
lemma isSeparated_iff {n m : ℕ} {idx : Fin m ↪o Fin n} :
    IsSeparated idx ↔
      ∀ (j : Fin m) (hj : j.val + 1 < m), (idx j).val + 1 < (idx ⟨j.val + 1, hj⟩).val := by rfl

/-- A sequence `a` contains `p` as a separated pattern if some separated subsequence of `a`
is order-isomorphic to `p`. -/
def ContainsSeparatedPattern {n m : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    (a : Fin n → α) (p : Fin m → β) : Prop :=
  ∃ idx : Fin m ↪o Fin n, IsSeparated idx ∧ IsOrderIsomorphic (a ∘ idx) p

/-- Unfolding lemma for `ContainsSeparatedPattern`. -/
lemma containsSeparatedPattern_iff {n m : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {a : Fin n → α} {p : Fin m → β} :
    ContainsSeparatedPattern a p ↔
      ∃ idx : Fin m ↪o Fin n, IsSeparated idx ∧ IsOrderIsomorphic (a ∘ idx) p := by rfl

/-- A pattern `p` has the *left property* if within every interval `[l, r]` with maximum at
`maxIdx`, every element to the left of `maxIdx` is `≥` every element to the right of `maxIdx`. -/
def HasLeftProperty {m : ℕ} {α : Type*} [LinearOrder α] (p : Fin m → α) : Prop :=
  ∀ (l r maxIdx : Fin m), l ≤ maxIdx → maxIdx ≤ r →
    (∀ k : Fin m, l ≤ k → k ≤ r → p k ≤ p maxIdx) →
    ∀ i j : Fin m, l ≤ i → i < maxIdx → maxIdx < j → j ≤ r → p j ≤ p i

/-- Unfolding lemma for `HasLeftProperty`. -/
lemma hasLeftProperty_iff {m : ℕ} {α : Type*} [LinearOrder α] {p : Fin m → α} :
    HasLeftProperty p ↔
      ∀ (l r maxIdx : Fin m), l ≤ maxIdx → maxIdx ≤ r →
        (∀ k : Fin m, l ≤ k → k ≤ r → p k ≤ p maxIdx) →
        ∀ i j : Fin m, l ≤ i → i < maxIdx → maxIdx < j → j ≤ r → p j ≤ p i := by rfl

/-- A pattern `p` has the *right property* if within every interval `[l, r]` with maximum at
`maxIdx`, every element to the left of `maxIdx` is `≤` every element to the right of `maxIdx`. -/
def HasRightProperty {m : ℕ} {α : Type*} [LinearOrder α] (p : Fin m → α) : Prop :=
  ∀ (l r maxIdx : Fin m), l ≤ maxIdx → maxIdx ≤ r →
    (∀ k : Fin m, l ≤ k → k ≤ r → p k ≤ p maxIdx) →
    ∀ i j : Fin m, l ≤ i → i < maxIdx → maxIdx < j → j ≤ r → p i ≤ p j

/-- Unfolding lemma for `HasRightProperty`. -/
lemma hasRightProperty_iff {m : ℕ} {α : Type*} [LinearOrder α] {p : Fin m → α} :
    HasRightProperty p ↔
      ∀ (l r maxIdx : Fin m), l ≤ maxIdx → maxIdx ≤ r →
        (∀ k : Fin m, l ≤ k → k ≤ r → p k ≤ p maxIdx) →
        ∀ i j : Fin m, l ≤ i → i < maxIdx → maxIdx < j → j ≤ r → p i ≤ p j := by rfl

/-- A permutation `p : Equiv.Perm (Fin m)` has a *unique local minimum* if it is decreasing up
to some index `idx` and increasing from `idx` onward (trivially true when `m = 0`). -/
def HasUniqueLocalMin {m : ℕ} (p : Equiv.Perm (Fin m)) : Prop :=
  m = 0 ∨ ∃ idx : Fin m,
    (∀ i j : Fin m, i ≤ j → j ≤ idx → p j ≤ p i) ∧
    (∀ i j : Fin m, idx ≤ i → i ≤ j → p i ≤ p j)

/-- Unfolding lemma for `HasUniqueLocalMin`. -/
lemma hasUniqueLocalMin_iff {m : ℕ} {p : Equiv.Perm (Fin m)} :
    HasUniqueLocalMin p ↔
      m = 0 ∨ ∃ idx : Fin m,
        (∀ i j : Fin m, i ≤ j → j ≤ idx → p j ≤ p i) ∧
        (∀ i j : Fin m, idx ≤ i → i ≤ j → p i ≤ p j) := by rfl

/-- A finite family `F` of patterns (represented as `Fin m → ℕ`) has the
*max-induced Erdős–Hajnal property* with exponent `c > 0` if every sequence `a` of length `n`
avoiding every pattern in `F` as a max-induced subsequence contains a max-induced homogeneous
subsequence of length at least `n ^ c`. -/
def HasMaxInducedEHWith (F : Finset (Σ m : ℕ, Fin m → ℕ)) (c : ℝ) : Prop :=
  0 < c ∧ ∀ (n : ℕ) (a : Fin n → ℕ),
    (∀ pat ∈ F, ¬ ContainsMaxInducedPattern a pat.2) →
    ∃ (m : ℕ) (idx : Fin m ↪o Fin n),
      IsMaxInduced a idx ∧ IsHomogeneous (a ∘ idx) ∧ (n : ℝ) ^ c ≤ (m : ℝ)

/-- A finite family `F` of patterns has the *max-induced Erdős–Hajnal property* if there exists
an exponent `c > 0` for which `HasMaxInducedEHWith F c` holds. -/
def HasMaxInducedEH (F : Finset (Σ m : ℕ, Fin m → ℕ)) : Prop :=
  ∃ c : ℝ, HasMaxInducedEHWith F c

/-- Unfolding lemma for `HasMaxInducedEHWith`. -/
lemma hasMaxInducedEHWith_iff {F : Finset (Σ m : ℕ, Fin m → ℕ)} {c : ℝ} :
    HasMaxInducedEHWith F c ↔
      0 < c ∧ ∀ (n : ℕ) (a : Fin n → ℕ),
        (∀ pat ∈ F, ¬ ContainsMaxInducedPattern a pat.2) →
        ∃ (m : ℕ) (idx : Fin m ↪o Fin n),
          IsMaxInduced a idx ∧ IsHomogeneous (a ∘ idx) ∧ (n : ℝ) ^ c ≤ (m : ℝ) := by rfl

/-- Unfolding lemma for `HasMaxInducedEH`. -/
lemma hasMaxInducedEH_iff {F : Finset (Σ m : ℕ, Fin m → ℕ)} :
    HasMaxInducedEH F ↔ ∃ c : ℝ, HasMaxInducedEHWith F c := by rfl

/-- Number of distinct values `‖a‖` appearing in a sequence `a : Fin n → α`. -/
def numDistinctValues {n : ℕ} {α : Type*} [DecidableEq α] (a : Fin n → α) : ℕ :=
  (Finset.univ.image a).card

/-- Definition lemma for `numDistinctValues`. -/
lemma numDistinctValues_def {n : ℕ} {α : Type*} [DecidableEq α] (a : Fin n → α) :
    numDistinctValues a = (Finset.univ.image a).card := by rfl

/-- Any sequence `a : Fin n → α` into a linear order is order-isomorphic to a `ℕ`-valued
sequence (via counting strictly smaller values). -/
lemma exists_nat_isOrderIsomorphic {n : ℕ} {α : Type*} [LinearOrder α] (a : Fin n → α) :
    ∃ b : Fin n → ℕ, IsOrderIsomorphic a b := by
  classical
  let b : Fin n → ℕ := fun i => (Finset.univ.filter fun j : Fin n => a j < a i).card
  refine ⟨b, ?_⟩
  rw [isOrderIsomorphic_def]
  intro i j
  constructor
  · intro hij
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun k hk => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.trans hij
    · have hi : i ∈ Finset.univ.filter (fun k : Fin n => a k < a j) := by
        simp [hij]
      rw [← heq] at hi
      simp at hi
  · intro hlt
    by_contra hge
    push Not at hge
    have hsub :
        (Finset.univ.filter fun k : Fin n => a k < a j) ⊆
        (Finset.univ.filter fun k : Fin n => a k < a i) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact lt_of_lt_of_le hk hge
    have hcard : b j ≤ b i := Finset.card_le_card hsub
    omega

/-! ### Binary Vectors and the $\delta$-Sequence -/

/-- The highest bit position where two distinct vectors `v, w : Fin (2 ^ m)` differ.
Under binary expansion `Fin (2 ^ m) ≃ ({0, 1}^m, rev-lex)`, standard `<` on `Fin (2 ^ m)`
coincides with `v (delta v w) < w (delta v w)`. -/
def delta {m : ℕ} (v w : Fin (2 ^ m)) (h : v ≠ w) : Fin m :=
  ⟨Nat.log 2 (v.val ^^^ w.val), by
    have hxor_ne : v.val ^^^ w.val ≠ 0 := by
      intro h0
      apply h
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (v.val ^^^ w.val).testBit i = false := by rw [h0]; simp
      rw [Nat.testBit_xor] at hi
      cases hv : v.val.testBit i <;> cases hw : w.val.testBit i <;> simp_all
    have hxor_lt : v.val ^^^ w.val < 2 ^ m := Nat.xor_lt_two_pow v.isLt w.isLt
    exact (Nat.log_lt_of_lt_pow hxor_ne hxor_lt)⟩

/-- Value formula for `delta`. -/
@[simp]
lemma delta_val {m : ℕ} (v w : Fin (2 ^ m)) (h : v ≠ w) :
    (delta v w h).val = Nat.log 2 (v.val ^^^ w.val) := by rfl

/-- The $\delta$-sequence $(\delta(v_0, v_1), \dots, \delta(v_{k-1}, v_k))$ associated to
a strictly increasing sequence of `k + 1` vertices in `Fin (2 ^ m)`. -/
def deltaSeq {m k : ℕ} (v : Fin (k + 1) ↪o Fin (2 ^ m)) : Fin k → Fin m :=
  fun i => delta (v i.castSucc) (v i.succ) (ne_of_lt (v.strictMono Fin.castSucc_lt_succ))

/-- Evaluation formula for `deltaSeq`. -/
@[simp]
lemma deltaSeq_apply {m k : ℕ} (v : Fin (k + 1) ↪o Fin (2 ^ m)) (i : Fin k) :
    deltaSeq v i =
      delta (v i.castSucc) (v i.succ) (ne_of_lt (v.strictMono Fin.castSucc_lt_succ)) := by rfl

/-! ### Generalized Hedgehogs, Piercing Number, and Degeneracy -/

/-- Vertex type of the generalized hedgehog $H_t^{(k)}(s)$: a body of `t` vertices together
with `k - s` private vertices for each `s`-subset of the body. -/
abbrev GeneralizedHedgehogVert (t k s : ℕ) : Type :=
  Fin t ⊕ ({X : Finset (Fin t) // X.card = s} × Fin (k - s))

/-- The canonical edge of $H_t^{(k)}(s)$ associated to an `s`-subset `X` of the body `Fin t`. -/
def hedgehogEdge (t k s : ℕ) (X : {X : Finset (Fin t) // X.card = s}) :
    Finset (GeneralizedHedgehogVert t k s) :=
  (X.1.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
    (Finset.univ.image fun j : Fin (k - s) => Sum.inr (X, j))

/-- Unfolding lemma for `hedgehogEdge`. -/
lemma hedgehogEdge_def (t k s : ℕ) (X : {X : Finset (Fin t) // X.card = s}) :
    hedgehogEdge t k s X =
      (X.1.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
        (Finset.univ.image fun j : Fin (k - s) => Sum.inr (X, j)) := by rfl

/-- Membership characterization of `hedgehogEdge`. -/
@[simp]
lemma mem_hedgehogEdge_iff {t k s : ℕ} {X : {X : Finset (Fin t) // X.card = s}}
    {x : GeneralizedHedgehogVert t k s} :
    x ∈ hedgehogEdge t k s X ↔
      (∃ i ∈ X.1, x = Sum.inl i) ∨ (∃ j : Fin (k - s), x = Sum.inr (X, j)) := by
  unfold hedgehogEdge
  simp [eq_comm]

/-- Cardinality of `hedgehogEdge` equals `k` when `s ≤ k`. -/
lemma card_hedgehogEdge {t k s : ℕ} (hsk : s ≤ k) (X : {X : Finset (Fin t) // X.card = s}) :
    (hedgehogEdge t k s X).card = k := by
  unfold hedgehogEdge
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_map, X.2, Finset.card_image_of_injective]
    · simp; omega
    · intro a b hab
      exact (Prod.mk.inj (Sum.inr.inj hab)).2
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_map] at hx1
    rw [Finset.mem_image] at hx2
    obtain ⟨_, _, rfl⟩ := hx1
    obtain ⟨_, _, h⟩ := hx2
    exact Sum.inl_ne_inr h.symm

/-- The generalized hedgehog $H_t^{(k)}(s)$ as a canonical `TauCeti.UniformHypergraph k`. -/
def generalizedHedgehog (t k s : ℕ) (hsk : s ≤ k) :
    TauCeti.UniformHypergraph k (GeneralizedHedgehogVert t k s) where
  edges := Finset.univ.image (hedgehogEdge t k s)
  edge_card := by
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨X, -, rfl⟩ := he
    exact card_hedgehogEdge hsk X

/-- Edge membership in `generalizedHedgehog`. -/
@[simp]
lemma mem_edges_generalizedHedgehog {t k s : ℕ} {hsk : s ≤ k}
    {e : Finset (GeneralizedHedgehogVert t k s)} :
    e ∈ (generalizedHedgehog t k s hsk).edges ↔
      ∃ X : {X : Finset (Fin t) // X.card = s}, hedgehogEdge t k s X = e := by
  unfold generalizedHedgehog
  simp

/-- The balanced `k`-uniform hedgehog $\hat{H}_t^{(k)} = H_t^{(k)}(\lceil k / 2 \rceil)$. -/
def balancedHedgehog (t k : ℕ) :
    TauCeti.UniformHypergraph k (GeneralizedHedgehogVert t k ((k + 1) / 2)) :=
  generalizedHedgehog t k ((k + 1) / 2) (by omega)

/-- Unfolding lemma for `balancedHedgehog`. -/
lemma balancedHedgehog_def (t k : ℕ) :
    balancedHedgehog t k = generalizedHedgehog t k ((k + 1) / 2) (by omega) := by rfl

/-- The Conlon–Fox–Rödl `k`-uniform hedgehog $H_t^{(k)} = H_t^{(k)}(k - 1)$. -/
def cfrHedgehog (t k : ℕ) :
    TauCeti.UniformHypergraph k (GeneralizedHedgehogVert t k (k - 1)) :=
  generalizedHedgehog t k (k - 1) (Nat.sub_le k 1)

/-- Unfolding lemma for `cfrHedgehog`. -/
lemma cfrHedgehog_def (t k : ℕ) :
    cfrHedgehog t k = generalizedHedgehog t k (k - 1) (Nat.sub_le k 1) := by rfl

/-- A set `X ⊆ V \ A` pierces `A` in `H` if `X` meets every edge of `H` containing `A`. -/
def IsPiercingSet {r : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (A X : Finset V) : Prop :=
  Disjoint X A ∧ ∀ e ∈ H.edges, A ⊆ e → (X ∩ e).Nonempty

/-- Unfolding lemma for `IsPiercingSet`. -/
lemma isPiercingSet_iff {r : ℕ} {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V} {A X : Finset V} :
    IsPiercingSet H A X ↔ Disjoint X A ∧ ∀ e ∈ H.edges, A ⊆ e → (X ∩ e).Nonempty := by rfl

/-- The *piercing number* $\tau_H(A)$ of a subset `A` of vertices of an `r`-uniform hypergraph `H`:
the minimum size of a set `X ⊆ V \ A` intersecting every edge of `H` containing `A`. -/
noncomputable def piercingNumber {r : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (A : Finset V) : ℕ :=
  sInf {m : ℕ | ∃ X : Finset V, X.card = m ∧ IsPiercingSet H A X}

/-- Unfolding lemma for `piercingNumber`. -/
lemma piercingNumber_def {r : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (A : Finset V) :
    piercingNumber H A =
      sInf {m : ℕ | ∃ X : Finset V, X.card = m ∧ IsPiercingSet H A X} := by rfl

/-- When `A.card < r`, `Finset.univ \ A` is a valid piercing set for `A` in `H`. -/
lemma isPiercingSet_sdiff_univ {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) {A : Finset V} (hA : A.card < r) :
    IsPiercingSet H A (Finset.univ \ A) := by
  refine ⟨Finset.sdiff_disjoint, fun e he hAe => ?_⟩
  have hlt : A.card < e.card := by rw [H.edge_card e he]; exact hA
  have hne : (e \ A).Nonempty := Finset.sdiff_nonempty.mpr (fun h => by
    have := Finset.card_le_card h; omega)
  obtain ⟨x, hx⟩ := hne
  rw [Finset.mem_sdiff] at hx
  exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx.2⟩, hx.1⟩⟩

/-- Existence of a minimum piercing set attaining `piercingNumber H A` when `A.card < r`. -/
lemma exists_min_isPiercingSet {r : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) {A : Finset V} (hA : A.card < r) :
    ∃ X : Finset V, X.card = piercingNumber H A ∧ IsPiercingSet H A X := by
  let U : Finset V := H.edges.biUnion id \ A
  have hU : IsPiercingSet H A U := by
    refine ⟨Finset.sdiff_disjoint, fun e he hAe => ?_⟩
    have hlt : A.card < e.card := by rw [H.edge_card e he]; exact hA
    have hne : (e \ A).Nonempty := Finset.sdiff_nonempty.mpr (fun h => by
      have := Finset.card_le_card h; omega)
    obtain ⟨x, hx⟩ := hne
    rw [Finset.mem_sdiff] at hx
    refine ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, hx.2⟩, hx.1⟩⟩
    exact Finset.mem_biUnion.mpr ⟨e, he, hx.1⟩
  have hne : {m : ℕ | ∃ X : Finset V, X.card = m ∧ IsPiercingSet H A X}.Nonempty :=
    ⟨U.card, U, rfl, hU⟩
  exact Nat.sInf_mem hne

/-- Any piercing set `X` of `A` has cardinality at least `piercingNumber H A`. -/
lemma piercingNumber_le_card {r : ℕ} {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V} {A X : Finset V} (hX : IsPiercingSet H A X) :
    piercingNumber H A ≤ X.card :=
  Nat.sInf_le ⟨X, rfl, hX⟩

end Papers.arxiv_2202_14032

end
