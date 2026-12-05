module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, "Odd Colorings of
   Sparse Graphs", arXiv:2201.01455, https://arxiv.org/abs/2201.01455. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.RootedGraph
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import PaperLib.Combinatorics.SimpleGraph.OddColoring
public import Mathlib.Combinatorics.SimpleGraph.Copy

import Mathlib.Tactic.Linarith

/-!
# Shared Definitions and Coloring-Extension Toolkit for Odd Colorings of Sparse Graphs

Shared paper-level definitions (`subdividedCompleteGraph`, `oddChromaticNumberSetOfMadLt`,
`HasMaxOddChromaticNumberOfMadLt`, `OddChromaticNumberMadLtUndefined`) and reusable partial-coloring
extension, reducible-configuration elimination (`0`-vertices, `1`-vertices, adjacent `2`-vertices,
and sequential degree-`2` vertex extension), and discharging-pigeonhole lemmas for
`arXiv:2201.01455` ("Odd Colorings of Sparse Graphs" by Daniel W. Cranston).

## Main declarations

- `Papers.«arxiv-2201.01455».subdividedCompleteGraph`: the `1`-subdivision $K_n^*$ of $K_n$.
- `Papers.«arxiv-2201.01455».oddChromaticNumberSetOfMadLt`,
  `Papers.«arxiv-2201.01455».HasMaxOddChromaticNumberOfMadLt`,
  `Papers.«arxiv-2201.01455».OddChromaticNumberMadLtUndefined`: extremal odd chromatic number
  $\chi_o(\mathcal{G}_\alpha)$ over graphs with $\mathrm{mad}(G) < \alpha$.
- `Papers.«arxiv-2201.01455».AdmitsOddColorOn`,
  `Papers.«arxiv-2201.01455».card_compl_singleton_lt`,
  `Papers.«arxiv-2201.01455».maxAverageDegree_le_of_isContained`,
  `Papers.«arxiv-2201.01455».oddColorable_of_induce_compl_singleton_deg_zero`,
  `Papers.«arxiv-2201.01455».oddColorable_of_induce_compl_singleton_deg_one`,
  `Papers.«arxiv-2201.01455».oddColorable_of_induce_compl_pair_adj_deg_two`,
  `Papers.«arxiv-2201.01455».oddColorable_of_extend_degTwo_list`: general partial odd-coloring
  extension lemmas used in Theorems 1, 2(a), 2(b) and their corollaries.
- `Papers.«arxiv-2201.01455».exists_le_of_sum_le_mul_card`: discharging pigeonhole helper.

## Source correspondence

Supports definitions in `draft.tex` (`arXiv:2201.01455v1`,
Sections 1-4) and the common reducible-configuration and sequential extension steps across
`\label{mad4thm}`, `\label{6color-thm}`, `\label{5color-thm}`, `\label{6color-cor}`, and
`\label{5color-cor}`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2201_01455

/-! ### 1. Core Paper Definitions: $K_n^*$ and $\chi_o(\mathcal{G}_\alpha)$ -/

section CoreDefs

/-- The `1`-subdivision $K_n^*$ of the complete graph $K_n$ on `Fin n`, formed by subdividing
each edge once via `SimpleGraph.oneSubdivision`. -/
def subdividedCompleteGraph (n : ℕ) :
    SimpleGraph (SimpleGraph.OneSubdivVertex (⊤ : SimpleGraph (Fin n))) :=
  (⊤ : SimpleGraph (Fin n)).oneSubdivision

lemma subdividedCompleteGraph_def (n : ℕ) :
    subdividedCompleteGraph n = (⊤ : SimpleGraph (Fin n)).oneSubdivision := by
  unfold subdividedCompleteGraph; rfl

/-- Decidability of adjacency in `subdividedCompleteGraph n`. -/
instance instDecidableRelSubdividedCompleteGraph (n : ℕ) :
    DecidableRel (subdividedCompleteGraph n).Adj := by
  rw [subdividedCompleteGraph_def]
  exact SimpleGraph.instDecidableRelOneSubdivision (⊤ : SimpleGraph (Fin n))

@[simp]
lemma subdividedCompleteGraph_adj_inl_inl (n : ℕ) (u v : Fin n) :
    ¬ (subdividedCompleteGraph n).Adj (.inl u) (.inl v) := by
  rw [subdividedCompleteGraph_def]; simp

@[simp]
lemma subdividedCompleteGraph_adj_inr_inr (n : ℕ)
    (e₁ e₂ : {e : Sym2 (Fin n) // e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet}) :
    ¬ (subdividedCompleteGraph n).Adj (.inr e₁) (.inr e₂) := by
  rw [subdividedCompleteGraph_def]; simp

@[simp]
lemma subdividedCompleteGraph_adj_inl_inr (n : ℕ) (v : Fin n)
    (e : {e : Sym2 (Fin n) // e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet}) :
    (subdividedCompleteGraph n).Adj (.inl v) (.inr e) ↔ v ∈ e.1 := by
  rw [subdividedCompleteGraph_def]; simp

@[simp]
lemma subdividedCompleteGraph_adj_inr_inl (n : ℕ)
    (e : {e : Sym2 (Fin n) // e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet}) (v : Fin n) :
    (subdividedCompleteGraph n).Adj (.inr e) (.inl v) ↔ v ∈ e.1 := by
  rw [subdividedCompleteGraph_def]; simp

/-- The set of odd chromatic numbers $\chi_o(G)$ achieved by finite simple graphs $G$ with
$\mathrm{mad}(G) < \alpha$. -/
def oddChromaticNumberSetOfMadLt (α : ℝ) : Set ℕ :=
  {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.maxAverageDegree < α ∧ G.oddChromaticNumber = k}

lemma oddChromaticNumberSetOfMadLt_def (α : ℝ) :
    oddChromaticNumberSetOfMadLt α =
      {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.maxAverageDegree < α ∧ G.oddChromaticNumber = k} := by
  unfold oddChromaticNumberSetOfMadLt; rfl

/-- Any finite simple graph `G` on an arbitrary vertex type `V : Type*` with
`G.maxAverageDegree < α` contributes `G.oddChromaticNumber` to
`oddChromaticNumberSetOfMadLt α`. -/
theorem oddChromaticNumber_mem_oddChromaticNumberSetOfMadLt {V : Type*} [Fintype V]
    {G : SimpleGraph V} {α : ℝ} (h : G.maxAverageDegree < α) :
    G.oddChromaticNumber ∈ oddChromaticNumberSetOfMadLt α := by
  rw [oddChromaticNumberSetOfMadLt_def]
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  let φ : G ≃g G' := SimpleGraph.Iso.map e G
  exact ⟨Fintype.card V, G', φ.maxAverageDegree_eq ▸ h, φ.oddChromaticNumber_eq.symm⟩

/-- $\chi_o(\mathcal{G}_\alpha) = k$: `k` is the maximum odd chromatic number among finite simple
graphs with maximum average degree strictly less than `α`. -/
def HasMaxOddChromaticNumberOfMadLt (α : ℝ) (k : ℕ) : Prop :=
  IsGreatest (oddChromaticNumberSetOfMadLt α) k

lemma hasMaxOddChromaticNumberOfMadLt_def (α : ℝ) (k : ℕ) :
    HasMaxOddChromaticNumberOfMadLt α k =
      IsGreatest (oddChromaticNumberSetOfMadLt α) k := by
  unfold HasMaxOddChromaticNumberOfMadLt; rfl

@[simp]
theorem hasMaxOddChromaticNumberOfMadLt_iff {α : ℝ} {k : ℕ} :
    HasMaxOddChromaticNumberOfMadLt α k ↔ IsGreatest (oddChromaticNumberSetOfMadLt α) k := by
  rw [hasMaxOddChromaticNumberOfMadLt_def]

/-- $\chi_o(\mathcal{G}_\alpha)$ is undefined: the set of odd chromatic numbers of finite graphs
with maximum average degree strictly less than `α` is unbounded above. -/
def OddChromaticNumberMadLtUndefined (α : ℝ) : Prop :=
  ¬ BddAbove (oddChromaticNumberSetOfMadLt α)

lemma oddChromaticNumberMadLtUndefined_def (α : ℝ) :
    OddChromaticNumberMadLtUndefined α = ¬ BddAbove (oddChromaticNumberSetOfMadLt α) := by
  unfold OddChromaticNumberMadLtUndefined; rfl

@[simp]
theorem oddChromaticNumberMadLtUndefined_iff {α : ℝ} :
    OddChromaticNumberMadLtUndefined α ↔ ¬ BddAbove (oddChromaticNumberSetOfMadLt α) := by
  rw [oddChromaticNumberMadLtUndefined_def]

end CoreDefs

/-! ### 2. Discharging Pigeonhole and Induced Subgraph Helpers -/

section Helpers

variable {V W : Type*}

/-- Discharging pigeonhole principle: if a real-valued final charge function `f` on a nonempty
finite type `V` has total sum at most `M * |V|`, then some vertex finishes with charge at most `M`.
-/
theorem exists_le_of_sum_le_mul_card [Fintype V] [Nonempty V] {f : V → ℝ} {M : ℝ}
    (hsum : (∑ v : V, f v) ≤ M * (Fintype.card V : ℝ)) : ∃ v : V, f v ≤ M := by
  by_contra hall
  push Not at hall
  have hgt : M * (Fintype.card V : ℝ) < ∑ v : V, f v := by
    calc M * (Fintype.card V : ℝ)
        = ∑ _v : V, M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ < ∑ v : V, f v := Finset.sum_lt_sum (fun v _ ↦ (hall v).le)
          ⟨Classical.arbitrary V, Finset.mem_univ _, hall _⟩
  linarith

/-- Deleting a nonempty finset `S` strictly reduces the cardinality of the vertex type. -/
theorem card_induce_compl_lt [Fintype V] {S : Finset V} (hS : S.Nonempty)
    [Fintype ↥((S : Set V)ᶜ)] :
    Fintype.card ↥((S : Set V)ᶜ) < Fintype.card V := by
  classical
  obtain ⟨v, hv⟩ := hS
  rw [← Set.toFinset_card, ← Finset.card_univ]
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ _, fun h ↦ by
      have hmem : v ∈ (Finset.univ : Finset V) := Finset.mem_univ v
      rw [← h, Set.mem_toFinset] at hmem
      exact hmem hv⟩)

/-- Deleting a single vertex strictly reduces the cardinality of the vertex type. -/
theorem card_compl_singleton_lt [Fintype V] (v : V) [Fintype ↥(({v} : Set V)ᶜ)] :
    Fintype.card ↥(({v} : Set V)ᶜ) < Fintype.card V :=
  Fintype.card_lt_of_injective_of_notMem (Subtype.val : ↥(({v} : Set V)ᶜ) → V)
    Subtype.coe_injective (b := v) (by simp)

/-- Subgraph containment avoidance is hereditary under induced subgraphs. -/
theorem free_induce_of_free {H : SimpleGraph W} {G : SimpleGraph V}
    (hfree : H.Free G) (S : Set V) : H.Free (G.induce S) :=
  fun hsub ↦ hfree (hsub.trans ⟨(SimpleGraph.Embedding.induce S).toCopy⟩)

/-- Maximum average degree is monotone under subgraph containment (`H.IsContained G`). -/
theorem maxAverageDegree_le_of_isContained [Fintype W] [Fintype V] {H : SimpleGraph W}
    {G : SimpleGraph V} (h : H.IsContained G) : H.maxAverageDegree ≤ G.maxAverageDegree := by
  obtain ⟨f⟩ := h
  let emb : (G.comap f.toEmbedding) ↪g G := ⟨f.toEmbedding, Iff.rfl⟩
  have hle : H ≤ G.comap f.toEmbedding := fun _ _ hadj ↦ f.toHom.map_rel hadj
  exact (SimpleGraph.maxAverageDegree_mono hle).trans
    (SimpleGraph.maxAverageDegree_le_of_embedding emb)

/-- If a finset of colors in `Fin k` has cardinality strictly less than `k`, there exists a color
in `Fin k` outside the finset. -/
theorem exists_color_notMem_finset {k : ℕ} (s : Finset (Fin k)) (hs : s.card < k) :
    ∃ α : Fin k, α ∉ s := by
  have hlt : s.card < (Finset.univ : Finset (Fin k)).card := by simpa using hs
  obtain ⟨α, _, hα⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨α, hα⟩

end Helpers

/-! ### 3. Partial Odd-Coloring Predicate on Vertex Subsets -/

section PartialOddColoring

variable {V C : Type*}

/-- Vertex `x` satisfies the odd-neighborhood condition restricted to `A : Finset V` under coloring
`c : V → C`: if `x` has at least one neighbor in `A`, then some color appears an odd number of
times on `G.neighborFinset x ∩ A`. -/
def AdmitsOddColorOn (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [DecidableEq C] (A : Finset V) (c : V → C) (x : V) : Prop :=
  (G.neighborFinset x ∩ A).Nonempty →
    ∃ α : C, Odd (SimpleGraph.colorClassSubFinset (G.neighborFinset x ∩ A) c α).card

lemma admitsOddColorOn_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [DecidableEq C] (A : Finset V) (c : V → C) (x : V) :
    AdmitsOddColorOn G A c x =
      ((G.neighborFinset x ∩ A).Nonempty →
        ∃ α : C, Odd (SimpleGraph.colorClassSubFinset (G.neighborFinset x ∩ A) c α).card) := by
  unfold AdmitsOddColorOn; rfl

theorem admitsOddColorOn_iff {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [DecidableEq C] {A : Finset V} {c : V → C} {x : V} :
    AdmitsOddColorOn G A c x ↔
      ((G.neighborFinset x ∩ A).Nonempty →
        ∃ α : C, Odd (SimpleGraph.colorClassSubFinset (G.neighborFinset x ∩ A) c α).card) := by
  rw [admitsOddColorOn_def]

@[simp]
theorem admitsOddColorOn_univ_iff {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [DecidableEq C] {c : V → C} {x : V} :
    AdmitsOddColorOn G Finset.univ c x ↔ G.AdmitsOddColorAt c x := by
  rw [admitsOddColorOn_def, G.admitsOddColorAt_iff, Finset.inter_univ,
    ← G.card_neighborFinset_eq_degree, ← Finset.card_pos]
  refine imp_congr_right fun _ ↦ exists_congr fun α ↦ ?_
  rw [G.hasOddColorAt_iff, G.colorClassNeighbors_eq_colorClassSubFinset]

/-- Extracting `AdmitsOddColorOn G A c x` from an odd coloring of `G.induce (A : Set V)` where `c`
agrees with the induced coloring on `A`. -/
theorem admitsOddColorOn_of_induce [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableEq C] {A : Finset V} {c : V → C} {φ : ↥(A : Set V) → C}
    (hφ : (G.induce (A : Set V)).IsOddColoring φ)
    (hagree : ∀ y (hy : y ∈ A), c y = φ ⟨y, hy⟩) {x : V} (hx : x ∈ A) :
    AdmitsOddColorOn G A c x := by
  rw [admitsOddColorOn_def]
  intro hne
  have hdeg_pos : 0 < (G.induce (A : Set V)).degree ⟨x, hx⟩ := by
    obtain ⟨w, hw⟩ := hne
    rw [Finset.mem_inter, G.mem_neighborFinset] at hw
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
    exact ⟨⟨w, hw.2⟩, ((G.induce (A : Set V)).mem_neighborFinset ⟨x, hx⟩ ⟨w, hw.2⟩).mpr hw.1⟩
  obtain ⟨α, hα⟩ := hφ.admitsOddColorAt ⟨x, hx⟩ hdeg_pos
  refine ⟨α, ?_⟩
  rw [SimpleGraph.hasOddColorAt_iff] at hα
  have hcard : (SimpleGraph.colorClassSubFinset (G.neighborFinset x ∩ A) c α).card =
      ((G.induce (A : Set V)).colorClassNeighbors φ ⟨x, hx⟩ α).card := by
    refine Finset.card_bij (fun y hy ↦ ⟨y, (Finset.mem_inter.mp
        (SimpleGraph.mem_colorClassSubFinset_iff.mp hy).1).2⟩)
      (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun ⟨y, hyA⟩ hy ↦ ?_)
    · obtain ⟨hy1, hyc⟩ := SimpleGraph.mem_colorClassSubFinset_iff.mp hy
      obtain ⟨hadj, hyA⟩ := Finset.mem_inter.mp hy1
      rw [SimpleGraph.mem_colorClassNeighbors_iff]
      exact ⟨(G.mem_neighborFinset x y).mp hadj, (hagree y hyA).symm.trans hyc⟩
    · rw [SimpleGraph.mem_colorClassNeighbors_iff] at hy
      refine ⟨y, SimpleGraph.mem_colorClassSubFinset_iff.mpr
        ⟨Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr hy.1, hyA⟩,
          (hagree y hyA).trans hy.2⟩, rfl⟩
  rwa [hcard]

/-- Updating `c` at `w ∉ A` preserves `AdmitsOddColorOn G A c x`. -/
theorem admitsOddColorOn_update_notMem [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableEq C] {A : Finset V} {c : V → C} {w : V} (hw : w ∉ A)
    (α : C) {x : V} (hx : AdmitsOddColorOn G A c x) :
    AdmitsOddColorOn G A (Function.update c w α) x := by
  rw [admitsOddColorOn_def] at hx ⊢
  intro hne
  obtain ⟨γ, hγ⟩ := hx hne
  refine ⟨γ, ?_⟩
  have heq : SimpleGraph.colorClassSubFinset (G.neighborFinset x ∩ A) (Function.update c w α) γ =
      SimpleGraph.colorClassSubFinset (G.neighborFinset x ∩ A) c γ := by
    ext u
    simp only [SimpleGraph.mem_colorClassSubFinset_iff, Finset.mem_inter]
    refine and_congr_right fun ⟨_, huA⟩ ↦ ?_
    rw [Function.update_of_ne (fun h ↦ by subst h; exact hw huA)]
  rwa [heq]

/-- If `w ∉ A` is NOT adjacent to `x`, inserting `w` into `A` and updating `c` at `w` preserves
`AdmitsOddColorOn`. -/
theorem admitsOddColorOn_insert_of_not_adj [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableEq C] {A : Finset V} {c : V → C} {w : V} (hw : w ∉ A)
    (α : C) {x : V} (hnadj : ¬ G.Adj x w) (hx : AdmitsOddColorOn G A c x) :
    AdmitsOddColorOn G (insert w A) (Function.update c w α) x := by
  have hinter : G.neighborFinset x ∩ insert w A = G.neighborFinset x ∩ A := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_insert, G.mem_neighborFinset]
    exact ⟨fun ⟨hadj, hu⟩ ↦ ⟨hadj, hu.resolve_left fun h ↦ hnadj (h ▸ hadj)⟩,
      fun ⟨hadj, hu⟩ ↦ ⟨hadj, Or.inr hu⟩⟩
  rw [admitsOddColorOn_def, hinter]
  exact admitsOddColorOn_iff.mp (admitsOddColorOn_update_notMem hw α hx)

/-- **Universal `AdmitsOddColorOn` neighbor repair lemma**: if `w ∉ A` is adjacent to `x`, and the
new color `α` for `w` avoids `SimpleGraph.oddColorWitness (G.neighborFinset x ∩ A) c d`, then `x`
satisfies `AdmitsOddColorOn G (insert w A) (Function.update c w α) x` regardless of whether `x`
previously admitted an odd color on `A`. -/
theorem admitsOddColorOn_insert_of_adj_ne_witness [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableEq C] {A : Finset V} {c : V → C} {w x : V} (hw : w ∉ A)
    (hxw : G.Adj x w) {α d : C}
    (hα : α ≠ SimpleGraph.oddColorWitness (G.neighborFinset x ∩ A) c d) :
    AdmitsOddColorOn G (insert w A) (Function.update c w α) x := by
  rw [admitsOddColorOn_def]
  intro _
  set s := G.neighborFinset x ∩ A
  have hw_not_s : w ∉ s := fun h ↦ hw (Finset.mem_inter.mp h).2
  have hinter : G.neighborFinset x ∩ insert w A = insert w s := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_insert, G.mem_neighborFinset, s]
    exact ⟨fun ⟨hadj, hu⟩ ↦ hu.elim Or.inl fun huA ↦ Or.inr ⟨hadj, huA⟩,
      fun hu ↦ hu.elim (fun h ↦ by subst h; exact ⟨hxw, Or.inl rfl⟩)
        fun ⟨hadj, huA⟩ ↦ ⟨hadj, Or.inr huA⟩⟩
  by_cases hex : ∃ γ : C, Odd (SimpleGraph.colorClassSubFinset s c γ).card
  · refine ⟨SimpleGraph.oddColorWitness s c d, ?_⟩
    have hsub : SimpleGraph.colorClassSubFinset (G.neighborFinset x ∩ insert w A)
        (Function.update c w α) (SimpleGraph.oddColorWitness s c d) =
        SimpleGraph.colorClassSubFinset s c (SimpleGraph.oddColorWitness s c d) := by
      ext u
      rw [hinter]
      simp only [SimpleGraph.mem_colorClassSubFinset_iff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hus, hcu⟩
        · simp only [Function.update_self] at hcu
          exact absurd hcu hα
        · have hu_ne : u ≠ w := fun h ↦ hw_not_s (h ▸ hus)
          rw [Function.update_of_ne hu_ne] at hcu
          exact ⟨hus, hcu⟩
      · rintro ⟨hus, hcu⟩
        have hu_ne : u ≠ w := fun h ↦ hw_not_s (h ▸ hus)
        exact ⟨Or.inr hus, by rw [Function.update_of_ne hu_ne]; exact hcu⟩
    rw [hsub]
    exact SimpleGraph.oddColorWitness_spec hex
  · push Not at hex
    refine ⟨α, ?_⟩
    have hsub : SimpleGraph.colorClassSubFinset (G.neighborFinset x ∩ insert w A)
        (Function.update c w α) α = insert w (SimpleGraph.colorClassSubFinset s c α) := by
      ext u
      rw [hinter]
      simp only [SimpleGraph.mem_colorClassSubFinset_iff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hus, hcu⟩
        · exact Or.inl rfl
        · have hu_ne : u ≠ w := fun h ↦ hw_not_s (h ▸ hus)
          rw [Function.update_of_ne hu_ne] at hcu
          exact Or.inr ⟨hus, hcu⟩
      · rintro (rfl | ⟨hus, hcu⟩)
        · exact ⟨Or.inl rfl, Function.update_self _ _ _⟩
        · have hu_ne : u ≠ w := fun h ↦ hw_not_s (h ▸ hus)
          exact ⟨Or.inr hus, by rw [Function.update_of_ne hu_ne]; exact hcu⟩
    have hw_not_sub : w ∉ SimpleGraph.colorClassSubFinset s c α := fun h ↦
      hw_not_s (SimpleGraph.mem_colorClassSubFinset_iff.mp h).1
    rw [hsub, Finset.card_insert_of_notMem hw_not_sub]
    exact (hex α).add_one

/-- Extracting a `Fin k` coloring from `AdmitsOddColorOn G Finset.univ` when every vertex is
either properly/oddly covered on `Finset.univ` or has odd degree. -/
theorem oddColorable_of_admitsOddColorOn_univ [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {c : V → Fin k}
    (hprop : ∀ u v : V, G.Adj u v → c u ≠ c v)
    (hodd : ∀ x : V, Odd (G.degree x) ∨ AdmitsOddColorOn G Finset.univ c x) :
    G.OddColorable k := by
  refine G.oddColorable_iff.mpr ⟨c, fun u v huv ↦ hprop u v huv, fun x hx ↦ ?_⟩
  rcases hodd x with hox | hax
  · exact G.admitsOddColorAt_of_odd_degree c hox hx
  · exact (admitsOddColorOn_univ_iff.mp hax) hx

/-- **Sequential extension along a list of degree-`2` vertices**: given `k ≥ 5`, a finset `A`, a
nodup list `L` disjoint from `A` covering `V \ A` whose vertices all have degree `2` with both
neighbors in `A`, and a coloring `c : V → Fin k` that is proper on `A`, separates the two
neighbors of every `w ∈ L`, and satisfies `Odd (G.degree x) ∨ AdmitsOddColorOn G A c x` for every
`x ∈ A` having no neighbor in `L`, we can extend `c` on `L` to an odd `k`-coloring of `G`. -/
theorem oddColorable_of_extend_degTwo_list [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 5 ≤ k) :
    ∀ (L : List V) (A : Finset V) (c : V → Fin k),
      L.Nodup →
      (∀ w ∈ L, w ∉ A) →
      (∀ v : V, v ∈ A ∨ v ∈ L) →
      (∀ w ∈ L, G.degree w = 2) →
      (∀ w ∈ L, ∀ u : V, G.Adj w u → u ∈ A) →
      (∀ u ∈ A, ∀ v ∈ A, G.Adj u v → c u ≠ c v) →
      (∀ w ∈ L, ∀ u v : V, G.Adj w u → G.Adj w v → u ≠ v → c u ≠ c v) →
      (∀ x ∈ A, (∀ w ∈ L, ¬ G.Adj x w) →
        Odd (G.degree x) ∨ AdmitsOddColorOn G A c x) →
      G.OddColorable k := by
  intro L
  induction L with
  | nil =>
    intro A c _ _ hcov _ _ hprop _ hodd
    have hA : A = Finset.univ := Finset.eq_univ_iff_forall.mpr fun v ↦
      (hcov v).resolve_right (List.not_mem_nil)
    subst hA
    exact oddColorable_of_admitsOddColorOn_univ
      (fun u v huv ↦ hprop u (Finset.mem_univ u) v (Finset.mem_univ v) huv)
      (fun x ↦ hodd x (Finset.mem_univ x) (fun _ hw ↦ absurd hw List.not_mem_nil))
  | cons w tail ih =>
    intro A c hnd hdisj hcov hdeg2 hnbrA hprop hsep hodd
    have hw_not_A : w ∉ A := hdisj w List.mem_cons_self
    have hdw : G.degree w = 2 := hdeg2 w List.mem_cons_self
    have hne_nbr : (G.neighborFinset w).Nonempty :=
      Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree, hdw]; omega)
    obtain ⟨u, hu_mem⟩ := hne_nbr
    have hwu : G.Adj w u := (G.mem_neighborFinset w u).mp hu_mem
    let v := G.otherNeighbor hdw hwu
    have hwv : G.Adj w v := G.otherNeighbor_adj hdw hwu
    have hvu_ne : v ≠ u := G.otherNeighbor_ne hdw hwu
    have huv_ne : u ≠ v := hvu_ne.symm
    have huA : u ∈ A := hnbrA w List.mem_cons_self u hwu
    have hvA : v ∈ A := hnbrA w List.mem_cons_self v hwv
    have hk_pos : 0 < k := by omega
    let d₀ : Fin k := ⟨0, hk_pos⟩
    let forb : Finset (Fin k) :=
      {c u, c v,
        SimpleGraph.oddColorWitness (G.neighborFinset u ∩ A) c d₀,
        SimpleGraph.oddColorWitness (G.neighborFinset v ∩ A) c d₀}
    have hforb_le : forb.card ≤ 4 := by
      refine (Finset.card_insert_le _ _).trans ?_
      refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
      exact Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))
    obtain ⟨β, hβ_not⟩ := exists_color_notMem_finset forb (lt_of_le_of_lt hforb_le hk)
    simp only [forb, Finset.mem_insert, Finset.mem_singleton, not_or] at hβ_not
    rcases hβ_not with ⟨hβu, hβv, hβwu, hβwv⟩
    let c' := Function.update c w β
    let A' := insert w A
    have hnd_tail : tail.Nodup := (List.nodup_cons.mp hnd).2
    have hw_not_tail : w ∉ tail := (List.nodup_cons.mp hnd).1
    have hdisj' : ∀ z ∈ tail, z ∉ A' := fun z hz hmem ↦ by
      rcases Finset.mem_insert.mp hmem with hzw | hzA
      · exact hw_not_tail (hzw ▸ hz)
      · exact hdisj z (List.mem_cons_of_mem w hz) hzA
    have hcov' : ∀ z : V, z ∈ A' ∨ z ∈ tail := fun z ↦ by
      rcases hcov z with hzA | hzL
      · exact Or.inl (Finset.mem_insert_of_mem hzA)
      · rcases List.mem_cons.mp hzL with hzw | hzt
        · exact Or.inl (hzw ▸ Finset.mem_insert_self w A)
        · exact Or.inr hzt
    have hnbrA' : ∀ z ∈ tail, ∀ y : V, G.Adj z y → y ∈ A' := fun z hz y hy ↦
      Finset.mem_insert_of_mem (hnbrA z (List.mem_cons_of_mem w hz) y hy)
    have hc'_of_A : ∀ y ∈ A, c' y = c y := fun y hy ↦ by
      dsimp only [c']
      rw [Function.update_of_ne (fun h ↦ by subst h; exact hw_not_A hy)]
    have hprop' : ∀ x ∈ A', ∀ y ∈ A', G.Adj x y → c' x ≠ c' y := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with hxw | hxA <;>
        rcases Finset.mem_insert.mp hy with hyw | hyA
      · exact absurd (hxw.trans hyw.symm) hxy.ne
      · have hy_uv : y = u ∨ y = v := by
          have hmem : y ∈ ({u, v} : Finset V) := by
            rw [← G.neighborFinset_eq_pair_otherNeighbor hdw hwu]
            exact (G.mem_neighborFinset w y).mpr (hxw ▸ hxy)
          simpa using hmem
        rw [hxw, show c' w = β from Function.update_self _ _ _, hc'_of_A y hyA]
        exact hy_uv.elim (fun h ↦ h ▸ hβu) (fun h ↦ h ▸ hβv)
      · have hx_uv : x = u ∨ x = v := by
          have hmem : x ∈ ({u, v} : Finset V) := by
            rw [← G.neighborFinset_eq_pair_otherNeighbor hdw hwu]
            exact (G.mem_neighborFinset w x).mpr (hyw ▸ hxy.symm)
          simpa using hmem
        rw [hyw, hc'_of_A x hxA, show c' w = β from Function.update_self _ _ _]
        exact hx_uv.elim (fun h ↦ by rw [h]; exact Ne.symm hβu)
          (fun h ↦ by rw [h]; exact Ne.symm hβv)
      · rw [hc'_of_A x hxA, hc'_of_A y hyA]
        exact hprop x hxA y hyA hxy
    have hsep' : ∀ z ∈ tail, ∀ a b : V, G.Adj z a → G.Adj z b → a ≠ b → c' a ≠ c' b := by
      intro z hz a b hza hzb hab
      have haA : a ∈ A := hnbrA z (List.mem_cons_of_mem w hz) a hza
      have hbA : b ∈ A := hnbrA z (List.mem_cons_of_mem w hz) b hzb
      rw [hc'_of_A a haA, hc'_of_A b hbA]
      exact hsep z (List.mem_cons_of_mem w hz) a b hza hzb hab
    have hodd' : ∀ x ∈ A', (∀ z ∈ tail, ¬ G.Adj x z) →
        Odd (G.degree x) ∨ AdmitsOddColorOn G A' c' x := by
      intro x hx hno_tail
      rcases Finset.mem_insert.mp hx with hxw | hxA
      · subst hxw
        refine Or.inr ?_
        rw [admitsOddColorOn_def]
        intro _
        have hcuv : c u ≠ c v := hsep x List.mem_cons_self u v hwu hwv huv_ne
        have hN : G.neighborFinset x ∩ A' = {u, v} := by
          rw [G.neighborFinset_eq_pair_otherNeighbor hdw hwu, Finset.inter_eq_left]
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          exact hy.elim (fun h ↦ Finset.mem_insert_of_mem (h ▸ huA))
            (fun h ↦ Finset.mem_insert_of_mem (h ▸ hvA))
        refine ⟨c u, ?_⟩
        have hfilt : SimpleGraph.colorClassSubFinset (G.neighborFinset x ∩ A') c' (c u) = {u} := by
          ext y
          rw [hN, SimpleGraph.mem_colorClassSubFinset_iff, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_singleton]
          refine ⟨fun ⟨hy, hyc⟩ ↦ hy.elim id fun hy_eq ↦ ?_, fun hy ↦ ?_⟩
          · rw [hy_eq, hc'_of_A v hvA] at hyc
            exact absurd hyc.symm hcuv
          · exact ⟨Or.inl hy, hy ▸ hc'_of_A u huA⟩
        rw [hfilt, Finset.card_singleton]
        exact odd_one
      · by_cases hxw : G.Adj x w
        · refine Or.inr ?_
          have hx_uv : x = u ∨ x = v := by
            have hmem : x ∈ ({u, v} : Finset V) := by
              rw [← G.neighborFinset_eq_pair_otherNeighbor hdw hwu]
              exact (G.mem_neighborFinset w x).mpr hxw.symm
            simpa using hmem
          rcases hx_uv with rfl | rfl
          · exact admitsOddColorOn_insert_of_adj_ne_witness hw_not_A hxw hβwu
          · exact admitsOddColorOn_insert_of_adj_ne_witness hw_not_A hxw hβwv
        · have hno_L : ∀ z ∈ w :: tail, ¬ G.Adj x z := fun z hz ↦ by
            rcases List.mem_cons.mp hz with hzw | hzt
            · exact hzw ▸ hxw
            · exact hno_tail z hzt
          rcases hodd x hxA hno_L with ho | ha
          · exact Or.inl ho
          · exact Or.inr (admitsOddColorOn_insert_of_not_adj hw_not_A β hxw ha)
    exact ih A' c' hnd_tail hdisj' hcov' (fun z hz ↦ hdeg2 z (List.mem_cons_of_mem w hz))
      hnbrA' hprop' hsep' hodd'

end PartialOddColoring

/-! ### 4. Small-Degree and Adjacent Degree-2 Reductions (`0`, `1`, and adjacent `2`-vertices) -/

section SmallDegreeReductions

variable {V : Type*}

/-- Deleting a degree-`0` vertex preserves `OddColorable k` when `1 ≤ k`. -/
theorem oddColorable_of_induce_compl_singleton_deg_zero [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) {v : V}
    (hv : G.degree v = 0) (hsub : (G.induce ({v}ᶜ : Set V)).OddColorable k) :
    G.OddColorable k := by
  classical
  obtain ⟨φ, hφ⟩ := SimpleGraph.oddColorable_iff.mp hsub
  let c : V → Fin k := fun x ↦ if hx : x = v then ⟨0, hk⟩ else φ ⟨x, hx⟩
  refine G.oddColorable_iff.mpr ⟨c, fun a b hab ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases ha : a = v
    · subst ha
      have hpos : 0 < G.degree a := by
        rw [← G.card_neighborFinset_eq_degree, Finset.card_pos]
        exact ⟨b, (G.mem_neighborFinset a b).mpr hab⟩
      omega
    · by_cases hb : b = v
      · subst hb
        have hpos : 0 < G.degree b := by
          rw [← G.card_neighborFinset_eq_degree, Finset.card_pos]
          exact ⟨a, (G.mem_neighborFinset b a).mpr hab.symm⟩
        omega
      · simp only [c, ha, hb, ↓reduceDIte]
        exact hφ.isProperColoring (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) hab
  · by_cases hxv : x = v
    · subst hxv; omega
    · have hdeg_pos : 0 < (G.induce ({v}ᶜ : Set V)).degree ⟨x, hxv⟩ := by
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (G.card_neighborFinset_eq_degree x ▸ hx)
        have hadj : G.Adj x u := (G.mem_neighborFinset x u).mp hu
        have huv : u ≠ v := fun heq ↦ by
          have hpos : 0 < G.degree v := by
            rw [← G.card_neighborFinset_eq_degree, Finset.card_pos]
            exact ⟨x, (G.mem_neighborFinset v x).mpr (heq ▸ hadj.symm)⟩
          omega
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
        exact ⟨⟨u, huv⟩, ((G.induce ({v}ᶜ : Set V)).mem_neighborFinset ⟨x, hxv⟩ ⟨u, huv⟩).mpr hadj⟩
      obtain ⟨α, hα⟩ := hφ.admitsOddColorAt ⟨x, hxv⟩ hdeg_pos
      refine ⟨α, ?_⟩
      rw [G.hasOddColorAt_iff]
      rw [SimpleGraph.hasOddColorAt_iff] at hα
      have hcard : (G.colorClassNeighbors c x α).card =
          ((G.induce ({v}ᶜ : Set V)).colorClassNeighbors φ ⟨x, hxv⟩ α).card := by
        refine Finset.card_bij (fun y hy ↦ ⟨y, fun heq ↦ by
            have hadj := (G.mem_colorClassNeighbors_iff.mp hy).1
            have hpos : 0 < G.degree v := by
              rw [← G.card_neighborFinset_eq_degree, Finset.card_pos]
              exact ⟨x, (G.mem_neighborFinset v x).mpr (heq ▸ hadj.symm)⟩
            omega⟩)
          (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun ⟨y, hy⟩ hy' ↦ ?_)
        · obtain ⟨hadj, hyc⟩ := G.mem_colorClassNeighbors_iff.mp hy
          have hyv : y ≠ v := fun heq ↦ by
            have hpos : 0 < G.degree v := by
              rw [← G.card_neighborFinset_eq_degree, Finset.card_pos]
              exact ⟨x, (G.mem_neighborFinset v x).mpr (heq ▸ hadj.symm)⟩
            omega
          have hyc' : φ ⟨y, hyv⟩ = α := by
            simpa only [c, hyv, ↓reduceDIte] using hyc
          exact SimpleGraph.mem_colorClassNeighbors_iff.mpr ⟨hadj, hyc'⟩
        · obtain ⟨hadj, hyc⟩ := SimpleGraph.mem_colorClassNeighbors_iff.mp hy'
          refine ⟨y, G.mem_colorClassNeighbors_iff.mpr ⟨hadj, ?_⟩, rfl⟩
          have hy_ne : y ≠ v := hy
          dsimp only [c]
          rw [dite_eq_right (fun h ↦ absurd h hy_ne)]
          exact hyc
      rwa [hcard]

/-- Deleting a degree-`1` vertex preserves `OddColorable k` when `3 ≤ k`. -/
theorem oddColorable_of_induce_compl_singleton_deg_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) {v : V}
    (hv : G.degree v = 1) (hsub : (G.induce ({v}ᶜ : Set V)).OddColorable k) :
    G.OddColorable k := by
  classical
  obtain ⟨φ, hφ⟩ := SimpleGraph.oddColorable_iff.mp hsub
  obtain ⟨w, hvw, hw_uniq⟩ := G.degree_eq_one_iff_existsUnique_adj.mp hv
  have hwv : w ≠ v := hvw.ne.symm
  let A : Finset V := Finset.univ.erase v
  let c0 : V → Fin k := fun x ↦ if hx : x = v then ⟨0, by omega⟩ else φ ⟨x, hx⟩
  have hc0_A : ∀ x (hx : x ∈ A), c0 x = φ ⟨x, (Finset.mem_erase.mp hx).1⟩ := fun x hx ↦ by
    simp only [c0, (Finset.mem_erase.mp hx).1, ↓reduceDIte]
  let d₀ : Fin k := ⟨0, by omega⟩
  let forb : Finset (Fin k) :=
    {c0 w, SimpleGraph.oddColorWitness (G.neighborFinset w ∩ A) c0 d₀}
  have hforb : forb.card < k := by
    have hle : forb.card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))
    omega
  obtain ⟨α, hα_not⟩ := exists_color_notMem_finset forb hforb
  simp only [forb, Finset.mem_insert, Finset.mem_singleton, not_or] at hα_not
  let c := Function.update c0 v α
  refine oddColorable_of_admitsOddColorOn_univ (c := c) ?_ ?_
  · intro a b hab
    by_cases ha : a = v
    · subst ha
      obtain rfl : b = w := hw_uniq b hab
      dsimp only [c]
      rw [Function.update_self, Function.update_of_ne hwv]
      exact hα_not.1
    · by_cases hb : b = v
      · subst hb
        obtain rfl : a = w := hw_uniq a hab.symm
        dsimp only [c]
        rw [Function.update_of_ne hwv, Function.update_self]
        exact Ne.symm hα_not.1
      · dsimp only [c]
        rw [Function.update_of_ne ha, Function.update_of_ne hb]
        simp only [c0, ha, hb, ↓reduceDIte]
        exact hφ.isProperColoring (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) hab
  · intro x
    by_cases hxv : x = v
    · subst hxv; exact Or.inl (by rw [hv]; exact odd_one)
    · refine Or.inr ?_
      have hxA : x ∈ A := Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩
      have hA_ins : insert v A = Finset.univ := Finset.insert_erase (Finset.mem_univ v)
      have hφ' : (G.induce (A : Set V)).IsOddColoring
          (fun y ↦ φ ⟨y.1, (Finset.mem_erase.mp y.2).1⟩) := by
        let e : (G.induce (A : Set V)) ≃g (G.induce ({v}ᶜ : Set V)) :=
          { toFun := fun y ↦ ⟨y.1, (Finset.mem_erase.mp y.2).1⟩
            invFun := fun y ↦ ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
        exact (e.isOddColoring_iff φ).mpr hφ
      have hadmA : AdmitsOddColorOn G A c0 x :=
        admitsOddColorOn_of_induce hφ' (fun y hy ↦ hc0_A y hy) hxA
      rw [← hA_ins]
      by_cases hadj_xv : G.Adj x v
      · obtain rfl : x = w := hw_uniq x hadj_xv.symm
        exact admitsOddColorOn_insert_of_adj_ne_witness (Finset.notMem_erase v Finset.univ)
          hadj_xv hα_not.2
      · exact admitsOddColorOn_insert_of_not_adj (Finset.notMem_erase v Finset.univ) α
          hadj_xv hadmA

/-- Deleting a pair of adjacent degree-`2` vertices preserves `OddColorable k` when `5 ≤ k`. -/
theorem oddColorable_of_induce_compl_pair_adj_deg_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 5 ≤ k) {v₁ v₂ : V}
    (hadj12 : G.Adj v₁ v₂) (hd1 : G.degree v₁ = 2) (hd2 : G.degree v₂ = 2)
    (hsub : (G.induce (({v₁, v₂} : Finset V) : Set V)ᶜ).OddColorable k) :
    G.OddColorable k := by
  obtain ⟨φ, hφ⟩ := SimpleGraph.oddColorable_iff.mp hsub
  have hv12_ne : v₁ ≠ v₂ := hadj12.ne
  let v₀ := G.otherNeighbor hd1 hadj12
  let v₃ := G.otherNeighbor hd2 hadj12.symm
  have hv10 : G.Adj v₁ v₀ := G.otherNeighbor_adj hd1 hadj12
  have hv0_ne_1 : v₀ ≠ v₁ := hv10.ne.symm
  have hv23 : G.Adj v₂ v₃ := G.otherNeighbor_adj hd2 hadj12.symm
  have hv3_ne_1 : v₃ ≠ v₁ := G.otherNeighbor_ne hd2 hadj12.symm
  have hv3_ne_2 : v₃ ≠ v₂ := hv23.ne.symm
  let S : Finset V := {v₁, v₂}
  let A₀ : Finset V := Sᶜ
  have hA₀_coe : (A₀ : Set V) = (({v₁, v₂} : Finset V) : Set V)ᶜ := by
    ext z; simp [A₀, S, and_comm]
  have hA₀_iff : ∀ z : V, z ∈ A₀ ↔ z ≠ v₁ ∧ z ≠ v₂ := fun z ↦ by
    simp [A₀, S]
  have hv3_A₀ : v₃ ∈ A₀ := (hA₀_iff v₃).mpr ⟨hv3_ne_1, hv3_ne_2⟩
  have hv1_not_A₀ : v₁ ∉ A₀ := by simp [A₀, S]
  let c0 : V → Fin k := fun x ↦
    if hx : x ∈ A₀ then φ ⟨x, hA₀_coe ▸ hx⟩ else ⟨0, by omega⟩
  have hc0_A₀ : ∀ x (hx : x ∈ A₀), c0 x = φ ⟨x, hA₀_coe ▸ hx⟩ := fun x hx ↦ by
    simp only [c0, hx, ↓reduceDIte]
  let d₀ : Fin k := ⟨0, by omega⟩
  let forb1 : Finset (Fin k) :=
    {c0 v₀, c0 v₃, SimpleGraph.oddColorWitness (G.neighborFinset v₀ ∩ A₀) c0 d₀}
  have hforb1 : forb1.card < k := by
    have hle : forb1.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    omega
  obtain ⟨α₁, hα1⟩ := exists_color_notMem_finset forb1 hforb1
  simp only [forb1, Finset.mem_insert, Finset.mem_singleton, not_or] at hα1
  let c1 := Function.update c0 v₁ α₁
  let A₁ : Finset V := insert v₁ A₀
  have hφ' : (G.induce (A₀ : Set V)).IsOddColoring
      (fun y ↦ φ ⟨y.1, hA₀_coe ▸ y.2⟩) := by
    let e : (G.induce (A₀ : Set V)) ≃g (G.induce (({v₁, v₂} : Finset V) : Set V)ᶜ) :=
      { toFun := fun y ↦ ⟨y.1, hA₀_coe ▸ y.2⟩
        invFun := fun y ↦ ⟨y.1, hA₀_coe.symm ▸ y.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    exact (e.isOddColoring_iff φ).mpr hφ
  have hprop_A₀ : ∀ x ∈ A₀, ∀ y ∈ A₀, G.Adj x y → c0 x ≠ c0 y := fun x hx y hy hxy ↦ by
    rw [hc0_A₀ x hx, hc0_A₀ y hy]
    exact hφ'.isProperColoring (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy
  have hprop_A₁ : ∀ x ∈ A₁, ∀ y ∈ A₁, G.Adj x y → c1 x ≠ c1 y := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with hxv | hxA₀ <;>
      rcases Finset.mem_insert.mp hy with hyv | hyA₀
    · exact absurd (hxv.trans hyv.symm) hxy.ne
    · have hy_eq : y = v₀ := by
        have hmem : y ∈ ({v₂, v₀} : Finset V) := by
          rw [← G.neighborFinset_eq_pair_otherNeighbor hd1 hadj12]
          exact (G.mem_neighborFinset v₁ y).mpr (hxv ▸ hxy)
        rcases Finset.mem_insert.mp hmem with rfl | hy'
        · exact absurd ((hA₀_iff y).mp hyA₀).2 (not_not.mpr rfl)
        · exact Finset.mem_singleton.mp hy'
      rw [hxv, hy_eq]
      dsimp only [c1]
      rw [Function.update_self, Function.update_of_ne hv0_ne_1]
      exact hα1.1
    · have hx_eq : x = v₀ := by
        have hmem : x ∈ ({v₂, v₀} : Finset V) := by
          rw [← G.neighborFinset_eq_pair_otherNeighbor hd1 hadj12]
          exact (G.mem_neighborFinset v₁ x).mpr (hyv ▸ hxy.symm)
        rcases Finset.mem_insert.mp hmem with rfl | hx'
        · exact absurd ((hA₀_iff x).mp hxA₀).2 (not_not.mpr rfl)
        · exact Finset.mem_singleton.mp hx'
      rw [hyv, hx_eq]
      dsimp only [c1]
      rw [Function.update_of_ne hv0_ne_1, Function.update_self]
      exact Ne.symm hα1.1
    · dsimp only [c1]
      rw [Function.update_of_ne (fun h ↦ by subst h; exact hv1_not_A₀ hxA₀),
        Function.update_of_ne (fun h ↦ by subst h; exact hv1_not_A₀ hyA₀)]
      exact hprop_A₀ x hxA₀ y hyA₀ hxy
  refine oddColorable_of_extend_degTwo_list hk [v₂] A₁ c1 (List.nodup_singleton v₂) ?_ ?_ ?_ ?_
    hprop_A₁ ?_ ?_
  · intro w hw; simp only [List.mem_singleton] at hw; subst hw; simp [A₁, A₀, S, hv12_ne.symm]
  · intro z
    by_cases hz : z ∈ A₀
    · exact Or.inl (Finset.mem_insert_of_mem hz)
    · have hzs : z ∈ S := by simpa [A₀] using hz
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hzs
      rcases hzs with rfl | rfl
      · exact Or.inl (Finset.mem_insert_self _ _)
      · exact Or.inr List.mem_cons_self
  · intro w hw; simp only [List.mem_singleton] at hw; exact hw ▸ hd2
  · intro w hw u hu
    simp only [List.mem_singleton] at hw; subst hw
    have hu_mem : u ∈ ({v₁, v₃} : Finset V) := by
      rw [← G.neighborFinset_eq_pair_otherNeighbor hd2 hadj12.symm]
      exact (G.mem_neighborFinset w u).mpr hu
    rcases Finset.mem_insert.mp hu_mem with rfl | hu'
    · exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.mp hu']; exact Finset.mem_insert_of_mem hv3_A₀
  · intro w hw a b hwa hwb hab
    simp only [List.mem_singleton] at hw; subst hw
    have ha_mem : a ∈ ({v₁, v₃} : Finset V) := by
      rw [← G.neighborFinset_eq_pair_otherNeighbor hd2 hadj12.symm]
      exact (G.mem_neighborFinset w a).mpr hwa
    have hb_mem : b ∈ ({v₁, v₃} : Finset V) := by
      rw [← G.neighborFinset_eq_pair_otherNeighbor hd2 hadj12.symm]
      exact (G.mem_neighborFinset w b).mpr hwb
    rcases Finset.mem_insert.mp ha_mem with ha_eq | ha' <;>
      rcases Finset.mem_insert.mp hb_mem with hb_eq | hb'
    · exact absurd (ha_eq.trans hb_eq.symm) hab
    · rw [ha_eq, Finset.mem_singleton.mp hb']
      dsimp only [c1]
      rw [Function.update_self, Function.update_of_ne hv3_ne_1]
      exact hα1.2.1
    · rw [Finset.mem_singleton.mp ha', hb_eq]
      dsimp only [c1]
      rw [Function.update_of_ne hv3_ne_1, Function.update_self]
      exact Ne.symm hα1.2.1
    · exact absurd ((Finset.mem_singleton.mp ha').trans (Finset.mem_singleton.mp hb').symm) hab
  · intro x hx hno
    have hnx2 : ¬ G.Adj x v₂ := hno v₂ List.mem_cons_self
    rcases Finset.mem_insert.mp hx with rfl | hxA₀
    · exact absurd hadj12 hnx2
    · have hadmA₀ : AdmitsOddColorOn G A₀ c0 x := admitsOddColorOn_of_induce hφ' (fun y hy ↦ by
        simp only [c0, hy, ↓reduceDIte]) hxA₀
      by_cases hxv1 : G.Adj x v₁
      · have hx_mem : x ∈ ({v₂, v₀} : Finset V) := by
          rw [← G.neighborFinset_eq_pair_otherNeighbor hd1 hadj12]
          exact (G.mem_neighborFinset v₁ x).mpr hxv1.symm
        rcases Finset.mem_insert.mp hx_mem with hx2 | hx'
        · rw [hx2] at hxA₀
          exact absurd ((hA₀_iff v₂).mp hxA₀).2 (not_not.mpr rfl)
        · rw [Finset.mem_singleton.mp hx']
          exact Or.inr (admitsOddColorOn_insert_of_adj_ne_witness hv1_not_A₀
            (Finset.mem_singleton.mp hx' ▸ hxv1) hα1.2.2)
      · exact Or.inr (admitsOddColorOn_insert_of_not_adj hv1_not_A₀ α₁ hxv1 hadmA₀)

end SmallDegreeReductions

end Papers.arxiv_2201_01455
