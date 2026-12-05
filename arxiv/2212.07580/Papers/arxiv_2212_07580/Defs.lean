module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cosmin Pohoata, Lisa Sauermann, and Dmitrii Zakharov, "Sharp bounds for rainbow matchings in
hypergraphs", arXiv:2212.07580, https://arxiv.org/abs/2212.07580. Original paper copyright (c)
2022–2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.PartiteMatching

/-!
# Rainbow Matchings in Uniform and `r`-Partite Hypergraphs: Core Definitions

Foundational definitions and extremal functions for the Aharoni–Berger rainbow matching problem
in `r`-uniform and `r`-partite `r`-uniform hypergraphs, modeled on `TauCeti.UniformHypergraph`
and `Hypergraph.IsPartite`.

## Main declarations

- `Papers.arxiv_2212_07580.IsSizedMatching`: predicate that `M : Finset (Finset V)` is a
  matching of size `t` in an `r`-uniform hypergraph `H`.
- `Papers.arxiv_2212_07580.HasRainbowMatching`: existence of a rainbow matching of size `t`
  across an indexed family `M : N → Finset (Finset V)` of matchings (allowing shared edges across
  distinct indices).
- `Papers.arxiv_2212_07580.IsPartiteUniform`: `r`-partiteness of a `TauCeti.UniformHypergraph`
  via `H.toHypergraph.IsPartite r`, with coloring (`isPartiteUniform_iff_exists_coloring`) and
  finset-partition (`isPartiteUniform_of_partition`) characterizations.
- `Papers.arxiv_2212_07580.AvoidsRainbowMatching`,
  `Papers.arxiv_2212_07580.PartiteAvoidsRainbowMatching`: existence of an `r`-uniform (resp.
  `r`-partite `r`-uniform) hypergraph on `Fin n` with `N` matchings of size `t` avoiding a rainbow
  matching of size `t`, together with universe-polymorphic characterizations `_iff.{u}` and
  monotonicity.
- `Papers.arxiv_2212_07580.rainbowMatchingEx`,
  `Papers.arxiv_2212_07580.partiteRainbowMatchingEx`: the extremal functions `F(r, t)` and
  `f(r, t)` defined via `sSup`, together with upper/lower bound, attained-maximum threshold, and
  comparison APIs.

## Source correspondence

- `main.tex` (Section 1, lines 72–86):
  - Matchings of size `t` and rainbow matchings of size `t`:
    `Papers.arxiv_2212_07580.IsSizedMatching`, `Papers.arxiv_2212_07580.HasRainbowMatching`.
  - `r`-partite `r`-uniform hypergraphs: `Papers.arxiv_2212_07580.IsPartiteUniform`.
  - Extremal functions $F(r, t)$ and $f(r, t)$, threshold APIs, and $f(r, t) \le F(r, t)$:
    `Papers.arxiv_2212_07580.AvoidsRainbowMatching`,
    `Papers.arxiv_2212_07580.PartiteAvoidsRainbowMatching`,
    `Papers.arxiv_2212_07580.rainbowMatchingEx`,
    `Papers.arxiv_2212_07580.partiteRainbowMatchingEx`,
    `Papers.arxiv_2212_07580.avoidsRainbowMatching_iff_le_of_bddAbove`,
    `Papers.arxiv_2212_07580.partiteAvoidsRainbowMatching_iff_le_of_bddAbove`,
    `Papers.arxiv_2212_07580.partiteRainbowMatchingEx_le_rainbowMatchingEx_of_bddAbove`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_07580

open TauCeti (UniformHypergraph)
open TauCeti.UniformHypergraph Finset

/-! ### Matchings of size `t` and rainbow matchings -/

section Matchings

variable {r : ℕ} {V : Type*}

/-- A finite set `M` of vertex finsets is a **matching of size `t`** in an `r`-uniform hypergraph
`H` if `M ⊆ H.edges`, the elements of `M` are pairwise disjoint, and `M.card = t`. -/
def IsSizedMatching (H : UniformHypergraph r V) (t : ℕ) (M : Finset (Finset V)) : Prop :=
  M ⊆ H.edges ∧ (M : Set (Finset V)).Pairwise Disjoint ∧ M.card = t

/-- Definitional unfolding of `Papers.arxiv_2212_07580.IsSizedMatching`. -/
lemma isSizedMatching_def (H : UniformHypergraph r V) (t : ℕ) (M : Finset (Finset V)) :
    IsSizedMatching H t M = (M ⊆ H.edges ∧ (M : Set (Finset V)).Pairwise Disjoint ∧ M.card = t) :=
  (rfl)

/-- Characterization of `Papers.arxiv_2212_07580.IsSizedMatching`. -/
@[simp, grind =]
lemma isSizedMatching_iff {H : UniformHypergraph r V} {t : ℕ} {M : Finset (Finset V)} :
    IsSizedMatching H t M ↔ M ⊆ H.edges ∧ (M : Set (Finset V)).Pairwise Disjoint ∧ M.card = t :=
  Iff.rfl

/-- Every edge of a sized matching is an edge of the ambient hypergraph. -/
lemma IsSizedMatching.subset_edges {H : UniformHypergraph r V} {t : ℕ} {M : Finset (Finset V)}
    (h : IsSizedMatching H t M) : M ⊆ H.edges :=
  h.1

/-- The edges in a sized matching are pairwise disjoint. -/
lemma IsSizedMatching.pairwise_disjoint {H : UniformHypergraph r V} {t : ℕ}
    {M : Finset (Finset V)} (h : IsSizedMatching H t M) :
    (M : Set (Finset V)).Pairwise Disjoint :=
  h.2.1

/-- A sized matching `IsSizedMatching H t M` has cardinality `t`. -/
lemma IsSizedMatching.card_eq {H : UniformHypergraph r V} {t : ℕ} {M : Finset (Finset V)}
    (h : IsSizedMatching H t M) : M.card = t :=
  h.2.2

/-- A family `M : N → Finset (Finset V)` admits a **rainbow matching of size `t`** if there exist
an injective index map `idx : Fin t → N` and pairwise disjoint edges `e k ∈ M (idx k)`. Distinct
matchings `M i` and `M j` are allowed to share edges; a shared edge may be selected from at most
one color `idx k` (unless it is empty). -/
def HasRainbowMatching {N V : Type*} (t : ℕ) (M : N → Finset (Finset V)) : Prop :=
  ∃ (idx : Fin t → N) (e : Fin t → Finset V),
    Function.Injective idx ∧ (∀ k, e k ∈ M (idx k)) ∧ Pairwise (fun a b ↦ Disjoint (e a) (e b))

/-- Definitional unfolding of `Papers.arxiv_2212_07580.HasRainbowMatching`. -/
lemma hasRainbowMatching_def {N V : Type*} (t : ℕ) (M : N → Finset (Finset V)) :
    HasRainbowMatching t M =
      (∃ (idx : Fin t → N) (e : Fin t → Finset V),
        Function.Injective idx ∧ (∀ k, e k ∈ M (idx k)) ∧
          Pairwise (fun a b ↦ Disjoint (e a) (e b))) :=
  (rfl)

/-- Characterization of `Papers.arxiv_2212_07580.HasRainbowMatching`. -/
@[simp, grind =]
lemma hasRainbowMatching_iff {N V : Type*} {t : ℕ} {M : N → Finset (Finset V)} :
    HasRainbowMatching t M ↔
      ∃ (idx : Fin t → N) (e : Fin t → Finset V),
        Function.Injective idx ∧ (∀ k, e k ∈ M (idx k)) ∧
          Pairwise (fun a b ↦ Disjoint (e a) (e b)) :=
  Iff.rfl

/-- Pulling back a family of matchings along an injective index map preserves the non-existence of
rainbow matchings (contrapositively, a rainbow matching in `M ∘ f` pushes forward to `M`). -/
lemma HasRainbowMatching.of_comp_injective {N N' V : Type*} {t : ℕ}
    {M : N → Finset (Finset V)} {f : N' → N} (hf : Function.Injective f)
    (h : HasRainbowMatching t (M ∘ f)) : HasRainbowMatching t M := by
  obtain ⟨idx, e, hidx, he, hdisj⟩ := h
  exact ⟨f ∘ idx, e, hf.comp hidx, he, hdisj⟩

/-- Reindexing the color set along an equivalence preserves `HasRainbowMatching`. -/
lemma hasRainbowMatching_comp_equiv {N N' V : Type*} (eN : N' ≃ N) (t : ℕ)
    (M : N → Finset (Finset V)) :
    HasRainbowMatching t (M ∘ eN) ↔ HasRainbowMatching t M := by
  constructor
  · exact HasRainbowMatching.of_comp_injective eN.injective
  · intro h
    obtain ⟨idx, e, hidx, he, hdisj⟩ := h
    refine ⟨eN.symm ∘ idx, e, eN.symm.injective.comp hidx, fun k ↦ ?_, hdisj⟩
    simpa using he k

/-- Pushing forward edges along a vertex embedding `f : V ↪ V'` preserves and reflects
`HasRainbowMatching`. -/
lemma hasRainbowMatching_map_embedding {N V V' : Type*} (f : V ↪ V') (t : ℕ)
    (M : N → Finset (Finset V)) :
    HasRainbowMatching t (fun i ↦ (M i).map (Finset.mapEmbedding f).toEmbedding) ↔
      HasRainbowMatching t M := by
  constructor
  · rintro ⟨idx, e', hidx, he', hdisj⟩
    have hex : ∀ k, ∃ g ∈ M (idx k), g.map f = e' k := fun k ↦ by
      simpa [Finset.mem_map] using he' k
    choose e he hmap using hex
    refine ⟨idx, e, hidx, he, fun a b hab ↦ ?_⟩
    dsimp only
    rw [← Finset.disjoint_map f, hmap a, hmap b]
    exact hdisj hab
  · rintro ⟨idx, e, hidx, he, hdisj⟩
    refine ⟨idx, fun k ↦ (e k).map f, hidx, fun k ↦ ?_, fun a b hab ↦ ?_⟩
    · exact Finset.mem_map.mpr ⟨e k, he k, rfl⟩
    · exact (Finset.disjoint_map f).mpr (hdisj hab)

/-- Relabeling vertices along a bijection `eV : V ≃ V'` preserves `HasRainbowMatching`. -/
lemma hasRainbowMatching_map_equiv {N V V' : Type*} (eV : V ≃ V') (t : ℕ)
    (M : N → Finset (Finset V)) :
    HasRainbowMatching t (fun i ↦ (M i).map (Finset.mapEmbedding eV.toEmbedding).toEmbedding) ↔
      HasRainbowMatching t M :=
  hasRainbowMatching_map_embedding eV.toEmbedding t M

/-- Simultaneous reindexing of colors `eN : N' ≃ N` and vertices `eV : V ≃ V'` preserves
`HasRainbowMatching`. -/
lemma hasRainbowMatching_congr_equiv {N N' V V' : Type*} (eN : N' ≃ N) (eV : V ≃ V') (t : ℕ)
    (M : N → Finset (Finset V)) :
    HasRainbowMatching t
        (fun i ↦ (M (eN i)).map (Finset.mapEmbedding eV.toEmbedding).toEmbedding) ↔
      HasRainbowMatching t M :=
  (hasRainbowMatching_map_equiv eV t (M ∘ eN)).trans (hasRainbowMatching_comp_equiv eN t M)

end Matchings

/-! ### `r`-Partite `r`-uniform hypergraphs -/

section Partite

variable {r : ℕ} {V : Type*}

/-- An `r`-uniform hypergraph `H` is **`r`-partite** if its bridge `H.toHypergraph` is `r`-partite
in the sense of `Hypergraph.IsPartite`. -/
def IsPartiteUniform (H : UniformHypergraph r V) : Prop :=
  H.toHypergraph.IsPartite r

/-- Definitional unfolding of `Papers.arxiv_2212_07580.IsPartiteUniform`. -/
lemma isPartiteUniform_def (H : UniformHypergraph r V) :
    IsPartiteUniform H = H.toHypergraph.IsPartite r :=
  (rfl)

/-- Coloring characterization of `IsPartiteUniform`: `H` is `r`-partite if and only if there
exists `c : V → Fin r` such that every hyperedge `e ∈ H.edges` contains a unique vertex of each
color `i : Fin r`. -/
theorem isPartiteUniform_iff_exists_coloring (H : UniformHypergraph r V) :
    IsPartiteUniform H ↔
      ∃ c : V → Fin r, ∀ e ∈ H.edges, ∀ i : Fin r, ∃! v ∈ e, c v = i := by
  rw [isPartiteUniform_def, Hypergraph.isPartite_iff_exists_coloring]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun v ↦ c ⟨v, H.toHypergraph_vertexSet ▸ Set.mem_univ v⟩, fun e he i ↦ ?_⟩
    obtain ⟨v, ⟨hve, hcv⟩, hvuniq⟩ := hc (e : Set V) (coe_mem_toHypergraph_edgeSet.mpr he) i
    refine ⟨v.1, ⟨hve, hcv⟩, fun w ⟨hwe, hcw⟩ ↦ ?_⟩
    exact congrArg Subtype.val
      (hvuniq ⟨w, H.toHypergraph_vertexSet ▸ Set.mem_univ w⟩ ⟨hwe, hcw⟩)
  · rintro ⟨c, hc⟩
    refine ⟨fun v ↦ c v.1, fun e he i ↦ ?_⟩
    rw [toHypergraph_edgeSet] at he
    obtain ⟨f, hf, rfl⟩ := he
    obtain ⟨v, ⟨hvf, hcv⟩, hvuniq⟩ := hc f hf i
    refine ⟨⟨v, H.toHypergraph_vertexSet ▸ Set.mem_univ v⟩, ⟨hvf, hcv⟩, fun w ⟨hwf, hcw⟩ ↦ ?_⟩
    exact Subtype.ext (hvuniq w.1 ⟨hwf, hcw⟩)

/-- An `r`-uniform hypergraph `H` with `0 < r` is `r`-partite whenever there exist `r` pairwise
disjoint finsets `P : Fin r → Finset V` such that every hyperedge `e ∈ H.edges` meets each part
`P i` in a unique vertex (which automatically covers all vertices of every edge). -/
theorem isPartiteUniform_of_partition (H : UniformHypergraph r V) (hr : 0 < r)
    (P : Fin r → Finset V) (hdisj : Pairwise (Function.onFun Disjoint P))
    (hedges : ∀ e ∈ H.edges, ∀ i : Fin r, ∃! v ∈ e, v ∈ P i) :
    IsPartiteUniform H := by
  classical
  rw [isPartiteUniform_iff_exists_coloring]
  let i₀ : Fin r := ⟨0, hr⟩
  let c : V → Fin r := fun v ↦
    if h : ∃ i : Fin r, v ∈ P i then h.choose else i₀
  have hc_mem : ∀ {v : V} {i : Fin r}, v ∈ P i → c v = i := by
    intro v i hvi
    have hex : ∃ j : Fin r, v ∈ P j := ⟨i, hvi⟩
    change (if h : ∃ j : Fin r, v ∈ P j then h.choose else i₀) = i
    simp only [hex, ↓reduceDIte]
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) hex.choose_spec hvi
  refine ⟨c, fun e he i ↦ ?_⟩
  obtain ⟨v, ⟨hve, hvP⟩, hvuniq⟩ := hedges e he i
  have hcover : ∀ w ∈ e, ∃ j : Fin r, w ∈ P j := by
    choose g hg _ using hedges e he
    have hginj : Function.Injective g := fun a b hab ↦ by
      by_contra hne
      have hgb := (hg b).2
      rw [← hab] at hgb
      exact Finset.disjoint_left.mp (hdisj hne) (hg a).2 hgb
    have himg : Finset.univ.image g = e := by
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
        exact (hg j).1
      · rw [Finset.card_image_of_injective _ hginj, Finset.card_fin, H.edge_card e he]
    intro w hwe
    rw [← himg, Finset.mem_image] at hwe
    obtain ⟨j, -, rfl⟩ := hwe
    exact ⟨j, (hg j).2⟩
  refine ⟨v, ⟨hve, hc_mem hvP⟩, fun w ⟨hwe, hcw⟩ ↦ ?_⟩
  obtain ⟨j, hwP⟩ := hcover w hwe
  have hj : j = i := (hc_mem hwP).symm.trans hcw
  exact hvuniq w ⟨hwe, hj ▸ hwP⟩

/-- The empty `r`-uniform hypergraph on an empty vertex type is `r`-partite for every `r`. -/
lemma isPartiteUniform_empty_of_isEmpty [IsEmpty V] : IsPartiteUniform (empty r V) := by
  rw [isPartiteUniform_iff_exists_coloring]
  exact ⟨isEmptyElim, fun _ he ↦ absurd he (by simp)⟩

/-- The empty `r`-uniform hypergraph on any vertex type is `r`-partite whenever `0 < r`. -/
lemma isPartiteUniform_empty_of_pos (hr : 0 < r) : IsPartiteUniform (empty r V) := by
  rw [isPartiteUniform_iff_exists_coloring]
  exact ⟨fun _ ↦ ⟨0, hr⟩, fun _ he ↦ absurd he (by simp)⟩

end Partite

/-! ### Avoidance predicates and universe-polymorphic characterizations -/

section Avoidance

/-- `AvoidsRainbowMatching r t N` asserts that there exist an `r`-uniform hypergraph `H` on a
finite vertex set `Fin n` and `N` matchings of size `t` in `H` admitting no rainbow matching of
size `t`. -/
def AvoidsRainbowMatching (r t N : ℕ) : Prop :=
  ∃ (n : ℕ) (H : UniformHypergraph r (Fin n)) (M : Fin N → Finset (Finset (Fin n))),
    (∀ i, IsSizedMatching H t (M i)) ∧ ¬ HasRainbowMatching t M

/-- Definitional unfolding of `Papers.arxiv_2212_07580.AvoidsRainbowMatching`. -/
lemma avoidsRainbowMatching_def (r t N : ℕ) :
    AvoidsRainbowMatching r t N =
      (∃ (n : ℕ) (H : UniformHypergraph r (Fin n)) (M : Fin N → Finset (Finset (Fin n))),
        (∀ i, IsSizedMatching H t (M i)) ∧ ¬ HasRainbowMatching t M) :=
  (rfl)

/-- `PartiteAvoidsRainbowMatching r t N` asserts that there exist an `r`-partite `r`-uniform
hypergraph `H` on a finite vertex set `Fin n` and `N` matchings of size `t` in `H` admitting no
rainbow matching of size `t`. -/
def PartiteAvoidsRainbowMatching (r t N : ℕ) : Prop :=
  ∃ (n : ℕ) (H : UniformHypergraph r (Fin n)) (M : Fin N → Finset (Finset (Fin n))),
    IsPartiteUniform H ∧ (∀ i, IsSizedMatching H t (M i)) ∧ ¬ HasRainbowMatching t M

/-- Definitional unfolding of `Papers.arxiv_2212_07580.PartiteAvoidsRainbowMatching`. -/
lemma partiteAvoidsRainbowMatching_def (r t N : ℕ) :
    PartiteAvoidsRainbowMatching r t N =
      (∃ (n : ℕ) (H : UniformHypergraph r (Fin n)) (M : Fin N → Finset (Finset (Fin n))),
        IsPartiteUniform H ∧ (∀ i, IsSizedMatching H t (M i)) ∧ ¬ HasRainbowMatching t M) :=
  (rfl)

/-- Every `r`-partite hypergraph avoiding a rainbow matching also witnesses
`AvoidsRainbowMatching`. -/
lemma PartiteAvoidsRainbowMatching.avoidsRainbowMatching {r t N : ℕ}
    (h : PartiteAvoidsRainbowMatching r t N) : AvoidsRainbowMatching r t N :=
  let ⟨n, H, M, _, hM, hno⟩ := h
  ⟨n, H, M, hM, hno⟩

private lemma map_preimage_emb {V : Type*} {n : ℕ} (emb : Fin n ↪ V) (S : Finset V)
    (hS : (S : Set V) ⊆ Set.range emb) {e : Finset V} (he : e ⊆ S) :
    (e.preimage emb emb.injective.injOn).map emb = e := by
  ext v
  simp only [Finset.mem_map, Finset.mem_preimage]
  refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩; exact hx
  · obtain ⟨x, rfl⟩ := hS (he hv)
    exact ⟨x, hv, rfl⟩

private lemma exists_fin_compress {r t N : ℕ} {V : Type*} (H : UniformHypergraph r V)
    (M : Fin N → Finset (Finset V)) (hM : ∀ i, IsSizedMatching H t (M i))
    (hno : ¬ HasRainbowMatching t M) :
    ∃ (n : ℕ) (emb : Fin n ↪ V) (H' : UniformHypergraph r (Fin n))
      (M' : Fin N → Finset (Finset (Fin n))),
      (∀ e' ∈ H'.edges, e'.map emb ∈ H.edges) ∧
      (∀ i, IsSizedMatching H' t (M' i)) ∧
      ¬ HasRainbowMatching t M' := by
  classical
  let E : Finset (Finset V) := Finset.univ.biUnion M
  let S : Finset V := E.biUnion id
  let eS : S ≃ Fin S.card := S.equivFin
  let emb : Fin S.card ↪ V := eS.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hSrange : (S : Set V) ⊆ Set.range emb := fun v hv ↦
    ⟨eS ⟨v, hv⟩, by simp [emb]⟩
  let toFin : Finset V → Finset (Fin S.card) := fun e ↦ e.preimage emb emb.injective.injOn
  have htoFin_map : ∀ {e : Finset V}, e ⊆ S → (toFin e).map emb = e := fun he ↦
    map_preimage_emb emb S hSrange he
  have hmem_E_sub_S : ∀ {e : Finset V}, e ∈ E → e ⊆ S := fun {e} he v hv ↦
    Finset.mem_biUnion.mpr ⟨e, he, hv⟩
  have hmem_M_sub_S : ∀ {i : Fin N} {e : Finset V}, e ∈ M i → e ⊆ S := fun {i} {e} he ↦
    hmem_E_sub_S (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, he⟩)
  let H' : UniformHypergraph r (Fin S.card) :=
    { edges := E.image toFin
      edge_card := fun e' he' ↦ by
        obtain ⟨e, heE, rfl⟩ := Finset.mem_image.mp he'
        obtain ⟨i, -, heMi⟩ := Finset.mem_biUnion.mp heE
        have heH : e ∈ H.edges := (hM i).1 heMi
        rw [← Finset.card_map emb, htoFin_map (hmem_E_sub_S heE), H.edge_card e heH] }
  let M' : Fin N → Finset (Finset (Fin S.card)) := fun i ↦ (M i).image toFin
  refine ⟨S.card, emb, H', M', ?_, ?_, ?_⟩
  · intro e' he'
    obtain ⟨e, heE, rfl⟩ := Finset.mem_image.mp he'
    obtain ⟨i, -, heMi⟩ := Finset.mem_biUnion.mp heE
    rw [htoFin_map (hmem_E_sub_S heE)]
    exact (hM i).1 heMi
  · intro i
    refine isSizedMatching_iff.mpr ⟨?_, ?_, ?_⟩
    · intro e' he'
      obtain ⟨e, heMi, rfl⟩ := Finset.mem_image.mp he'
      exact Finset.mem_image.mpr ⟨e, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, heMi⟩, rfl⟩
    · rintro e₁' he₁' e₂' he₂' hne
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp he₁'
      obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp he₂'
      have hene : e₁ ≠ e₂ := fun heq ↦ hne (by rw [heq])
      rw [← Finset.disjoint_map emb, htoFin_map (hmem_M_sub_S he₁),
        htoFin_map (hmem_M_sub_S he₂)]
      exact (hM i).2.1 he₁ he₂ hene
    · rw [Finset.card_image_of_injOn, (hM i).2.2]
      intro e₁ he₁ e₂ he₂ heq
      have hmap := congrArg (Finset.map emb) heq
      rwa [htoFin_map (hmem_M_sub_S he₁), htoFin_map (hmem_M_sub_S he₂)] at hmap
  · intro hrw
    apply hno
    obtain ⟨idx, e', hidx, he', hdisj⟩ := hrw
    refine ⟨idx, fun k ↦ (e' k).map emb, hidx, fun k ↦ ?_, fun a b hab ↦ ?_⟩
    · obtain ⟨e, heM, heq⟩ := Finset.mem_image.mp (he' k)
      dsimp only
      rw [← heq, htoFin_map (hmem_M_sub_S heM)]
      exact heM
    · exact (Finset.disjoint_map emb).mpr (hdisj hab)

/-- Universe-polymorphic characterization of `AvoidsRainbowMatching`: existence of a finite
witness on `Fin n` is equivalent to existence over an arbitrary universe `Type u`. -/
theorem avoidsRainbowMatching_iff.{u} {r t N : ℕ} :
    AvoidsRainbowMatching r t N ↔
      ∃ (V : Type u) (H : UniformHypergraph r V) (M : Fin N → Finset (Finset V)),
        (∀ i, IsSizedMatching H t (M i)) ∧ ¬ HasRainbowMatching t M := by
  constructor
  · rintro ⟨n, H, M, hM, hno⟩
    let eV : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let H' : UniformHypergraph r (ULift.{u} (Fin n)) :=
      { edges := H.edges.map (Finset.mapEmbedding eV.toEmbedding).toEmbedding
        edge_card := fun e he ↦ by
          obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
          simpa using H.edge_card f hf }
    let M' : Fin N → Finset (Finset (ULift.{u} (Fin n))) := fun i ↦
      (M i).map (Finset.mapEmbedding eV.toEmbedding).toEmbedding
    refine ⟨ULift.{u} (Fin n), H', M', fun i ↦ ?_, ?_⟩
    · refine isSizedMatching_iff.mpr ⟨?_, ?_, ?_⟩
      · intro e' he'
        obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp he'
        exact Finset.mem_map.mpr ⟨e, (hM i).1 he, rfl⟩
      · rintro e₁' he₁' e₂' he₂' hne
        obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_map.mp he₁'
        obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_map.mp he₂'
        have hene : e₁ ≠ e₂ := fun heq ↦ hne (by rw [heq])
        exact (Finset.disjoint_map eV.toEmbedding).mpr ((hM i).2.1 he₁ he₂ hene)
      · rw [Finset.card_map, (hM i).2.2]
    · rwa [hasRainbowMatching_map_equiv eV t M]
  · rintro ⟨V, H, M, hM, hno⟩
    obtain ⟨n, _, H', M', -, hM', hno'⟩ := exists_fin_compress H M hM hno
    exact ⟨n, H', M', hM', hno'⟩

/-- Universe-polymorphic characterization of `PartiteAvoidsRainbowMatching`: existence of a
finite `r`-partite witness on `Fin n` is equivalent to existence over an arbitrary universe
`Type u`. -/
theorem partiteAvoidsRainbowMatching_iff.{u} {r t N : ℕ} :
    PartiteAvoidsRainbowMatching r t N ↔
      ∃ (V : Type u) (H : UniformHypergraph r V) (M : Fin N → Finset (Finset V)),
        IsPartiteUniform H ∧ (∀ i, IsSizedMatching H t (M i)) ∧ ¬ HasRainbowMatching t M := by
  constructor
  · rintro ⟨n, H, M, hp, hM, hno⟩
    let eV : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let H' : UniformHypergraph r (ULift.{u} (Fin n)) :=
      { edges := H.edges.map (Finset.mapEmbedding eV.toEmbedding).toEmbedding
        edge_card := fun e he ↦ by
          obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
          simpa using H.edge_card f hf }
    let M' : Fin N → Finset (Finset (ULift.{u} (Fin n))) := fun i ↦
      (M i).map (Finset.mapEmbedding eV.toEmbedding).toEmbedding
    refine ⟨ULift.{u} (Fin n), H', M', ?_, fun i ↦ ?_, ?_⟩
    · rw [isPartiteUniform_iff_exists_coloring] at hp ⊢
      obtain ⟨c, hc⟩ := hp
      refine ⟨c ∘ eV.symm, fun e' he' i ↦ ?_⟩
      obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp he'
      obtain ⟨v, ⟨hve, hcv⟩, hvuniq⟩ := hc e he i
      refine ⟨eV v, ⟨Finset.mem_map.mpr ⟨v, hve, rfl⟩, by simpa [eV] using hcv⟩, ?_⟩
      rintro w ⟨hwmem, hcw⟩
      obtain ⟨u, hue, rfl⟩ := Finset.mem_map.mp hwmem
      have hcu : c u = i := by simpa [eV] using hcw
      rw [hvuniq u ⟨hue, hcu⟩]; rfl
    · refine isSizedMatching_iff.mpr ⟨?_, ?_, ?_⟩
      · intro e' he'
        obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp he'
        exact Finset.mem_map.mpr ⟨e, (hM i).1 he, rfl⟩
      · rintro e₁' he₁' e₂' he₂' hne
        obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_map.mp he₁'
        obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_map.mp he₂'
        have hene : e₁ ≠ e₂ := fun heq ↦ hne (by rw [heq])
        exact (Finset.disjoint_map eV.toEmbedding).mpr ((hM i).2.1 he₁ he₂ hene)
      · rw [Finset.card_map, (hM i).2.2]
    · rwa [hasRainbowMatching_map_equiv eV t M]
  · rintro ⟨V, H, M, hp, hM, hno⟩
    obtain ⟨n, emb, H', M', hsub, hM', hno'⟩ := exists_fin_compress H M hM hno
    refine ⟨n, H', M', ?_, hM', hno'⟩
    rw [isPartiteUniform_iff_exists_coloring] at hp ⊢
    obtain ⟨c, hc⟩ := hp
    refine ⟨c ∘ emb, fun e' he' i ↦ ?_⟩
    obtain ⟨v, ⟨hv_map, hcv⟩, hvuniq⟩ := hc (e'.map emb) (hsub e' he') i
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv_map
    refine ⟨x, ⟨hx, hcv⟩, fun y ⟨hy, hcy⟩ ↦ ?_⟩
    exact emb.injective (hvuniq (emb y) ⟨Finset.mem_map_of_mem emb hy, hcy⟩)

/-- Any `r`-uniform hypergraph `H` on an arbitrary vertex type `V` with `N` matchings of size `t`
avoiding a rainbow matching of size `t` witnesses `AvoidsRainbowMatching r t N`. -/
theorem avoidsRainbowMatching_of_exists {r t N : ℕ} {V : Type*}
    {H : UniformHypergraph r V} {M : Fin N → Finset (Finset V)}
    (hM : ∀ i, IsSizedMatching H t (M i)) (hno : ¬ HasRainbowMatching t M) :
    AvoidsRainbowMatching r t N :=
  avoidsRainbowMatching_iff.mpr ⟨V, H, M, hM, hno⟩

/-- Any `r`-partite `r`-uniform hypergraph `H` on an arbitrary vertex type `V` with `N` matchings
of size `t` avoiding a rainbow matching of size `t` witnesses
`PartiteAvoidsRainbowMatching r t N`. -/
theorem partiteAvoidsRainbowMatching_of_exists {r t N : ℕ} {V : Type*}
    {H : UniformHypergraph r V} {M : Fin N → Finset (Finset V)}
    (hp : IsPartiteUniform H) (hM : ∀ i, IsSizedMatching H t (M i))
    (hno : ¬ HasRainbowMatching t M) :
    PartiteAvoidsRainbowMatching r t N :=
  partiteAvoidsRainbowMatching_iff.mpr ⟨V, H, M, hp, hM, hno⟩

/-- Downward monotonicity of `AvoidsRainbowMatching` in the number of matchings `N`. -/
theorem AvoidsRainbowMatching.mono {r t N N' : ℕ} (h : AvoidsRainbowMatching r t N)
    (hle : N' ≤ N) : AvoidsRainbowMatching r t N' := by
  obtain ⟨n, H, M, hM, hno⟩ := h
  refine ⟨n, H, fun i ↦ M (Fin.castLE hle i), fun i ↦ hM (Fin.castLE hle i), fun hrw ↦ hno ?_⟩
  exact hrw.of_comp_injective (Fin.castLE_injective hle)

/-- Downward monotonicity of `PartiteAvoidsRainbowMatching` in the number of matchings `N`. -/
theorem PartiteAvoidsRainbowMatching.mono {r t N N' : ℕ}
    (h : PartiteAvoidsRainbowMatching r t N) (hle : N' ≤ N) :
    PartiteAvoidsRainbowMatching r t N' := by
  obtain ⟨n, H, M, hp, hM, hno⟩ := h
  refine ⟨n, H, fun i ↦ M (Fin.castLE hle i), hp, fun i ↦ hM (Fin.castLE hle i),
    fun hrw ↦ hno ?_⟩
  exact hrw.of_comp_injective (Fin.castLE_injective hle)

end Avoidance

/-! ### Extremal functions `F(r, t)` and `f(r, t)` -/

section Extremal

/-- The Aharoni–Berger extremal function `F(r, t)`: the supremum of all `N : ℕ` for which there
exists an `r`-uniform hypergraph with `N` matchings of size `t` admitting no rainbow matching of
size `t` (returning `0` if the set is empty or unbounded). -/
noncomputable def rainbowMatchingEx (r t : ℕ) : ℕ :=
  sSup {N : ℕ | AvoidsRainbowMatching r t N}

/-- Definitional unfolding of `Papers.arxiv_2212_07580.rainbowMatchingEx`. -/
lemma rainbowMatchingEx_def (r t : ℕ) :
    rainbowMatchingEx r t = sSup {N : ℕ | AvoidsRainbowMatching r t N} :=
  (rfl)

/-- The `r`-partite Aharoni–Berger extremal function `f(r, t)`: the supremum of all `N : ℕ` for
which there exists an `r`-partite `r`-uniform hypergraph with `N` matchings of size `t` admitting
no rainbow matching of size `t` (returning `0` if the set is empty or unbounded). -/
noncomputable def partiteRainbowMatchingEx (r t : ℕ) : ℕ :=
  sSup {N : ℕ | PartiteAvoidsRainbowMatching r t N}

/-- Definitional unfolding of `Papers.arxiv_2212_07580.partiteRainbowMatchingEx`. -/
lemma partiteRainbowMatchingEx_def (r t : ℕ) :
    partiteRainbowMatchingEx r t = sSup {N : ℕ | PartiteAvoidsRainbowMatching r t N} :=
  (rfl)

/-- Lower bound for `F(r, t)` given an avoidance witness at `N` and boundedness above. -/
theorem le_rainbowMatchingEx_of_bddAbove {r t N : ℕ} (h : AvoidsRainbowMatching r t N)
    (hbdd : BddAbove {M : ℕ | AvoidsRainbowMatching r t M}) :
    N ≤ rainbowMatchingEx r t :=
  le_csSup hbdd h

/-- Lower bound for `f(r, t)` given a partite avoidance witness at `N` and boundedness above. -/
theorem le_partiteRainbowMatchingEx_of_bddAbove {r t N : ℕ}
    (h : PartiteAvoidsRainbowMatching r t N)
    (hbdd : BddAbove {M : ℕ | PartiteAvoidsRainbowMatching r t M}) :
    N ≤ partiteRainbowMatchingEx r t :=
  le_csSup hbdd h

/-- Non-avoidance for all `N > B` implies boundedness above of
`{N | AvoidsRainbowMatching r t N}`. -/
theorem bddAbove_avoidsRainbowMatching_of_forall_not {r t B : ℕ}
    (h : ∀ N, B < N → ¬ AvoidsRainbowMatching r t N) :
    BddAbove {N : ℕ | AvoidsRainbowMatching r t N} :=
  ⟨B, fun N hN ↦ not_lt.mp fun hlt ↦ h N hlt hN⟩

/-- Non-avoidance for all `N > B` implies boundedness above of
`{N | PartiteAvoidsRainbowMatching r t N}`. -/
theorem bddAbove_partiteAvoidsRainbowMatching_of_forall_not {r t B : ℕ}
    (h : ∀ N, B < N → ¬ PartiteAvoidsRainbowMatching r t N) :
    BddAbove {N : ℕ | PartiteAvoidsRainbowMatching r t N} :=
  ⟨B, fun N hN ↦ not_lt.mp fun hlt ↦ h N hlt hN⟩

private lemma sSup_empty_nat : sSup (∅ : Set ℕ) = 0 := by
  classical
  rw [Nat.sSup_def ⟨0, fun _ h ↦ False.elim h⟩]
  exact Nat.eq_zero_of_le_zero (Nat.find_le fun _ h ↦ False.elim h)

/-- Upper bound `rainbowMatchingEx r t ≤ B` from non-avoidance for all `N > B`. -/
theorem rainbowMatchingEx_le_of_forall_not {r t B : ℕ}
    (h : ∀ N, B < N → ¬ AvoidsRainbowMatching r t N) :
    rainbowMatchingEx r t ≤ B := by
  by_cases hne : {N : ℕ | AvoidsRainbowMatching r t N}.Nonempty
  · exact csSup_le hne fun N hN ↦ not_lt.mp fun hlt ↦ h N hlt hN
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [rainbowMatchingEx_def, hne, sSup_empty_nat]
    exact Nat.zero_le B

/-- Upper bound `partiteRainbowMatchingEx r t ≤ B` from partite non-avoidance for all `N > B`. -/
theorem partiteRainbowMatchingEx_le_of_forall_not {r t B : ℕ}
    (h : ∀ N, B < N → ¬ PartiteAvoidsRainbowMatching r t N) :
    partiteRainbowMatchingEx r t ≤ B := by
  by_cases hne : {N : ℕ | PartiteAvoidsRainbowMatching r t N}.Nonempty
  · exact csSup_le hne fun N hN ↦ not_lt.mp fun hlt ↦ h N hlt hN
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [partiteRainbowMatchingEx_def, hne, sSup_empty_nat]
    exact Nat.zero_le B

/-- Upper bound `rainbowMatchingEx r t ≤ B` from non-avoidance at `B + 1`. -/
theorem rainbowMatchingEx_le_of_not_succ {r t B : ℕ}
    (h : ¬ AvoidsRainbowMatching r t (B + 1)) :
    rainbowMatchingEx r t ≤ B :=
  rainbowMatchingEx_le_of_forall_not fun _ hlt hN ↦ h (hN.mono hlt)

/-- Upper bound `partiteRainbowMatchingEx r t ≤ B` from partite non-avoidance at `B + 1`. -/
theorem partiteRainbowMatchingEx_le_of_not_succ {r t B : ℕ}
    (h : ¬ PartiteAvoidsRainbowMatching r t (B + 1)) :
    partiteRainbowMatchingEx r t ≤ B :=
  partiteRainbowMatchingEx_le_of_forall_not fun _ hlt hN ↦ h (hN.mono hlt)

/-- Monotonicity `f(r, t) ≤ F(r, t)` whenever `{N | AvoidsRainbowMatching r t N}` is bounded
above. -/
theorem partiteRainbowMatchingEx_le_rainbowMatchingEx_of_bddAbove {r t : ℕ}
    (hbdd : BddAbove {N : ℕ | AvoidsRainbowMatching r t N}) :
    partiteRainbowMatchingEx r t ≤ rainbowMatchingEx r t := by
  by_cases hne : {N : ℕ | PartiteAvoidsRainbowMatching r t N}.Nonempty
  · exact csSup_le_csSup hbdd hne fun _ hN ↦ hN.avoidsRainbowMatching
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [partiteRainbowMatchingEx_def, hne, sSup_empty_nat]
    exact Nat.zero_le _

/-- Non-vacuity of `AvoidsRainbowMatching` at `N = 0` for `1 ≤ t`, witnessed by the empty
hypergraph on `Fin 0` and the empty family of matchings. -/
theorem avoidsRainbowMatching_zero {r t : ℕ} (ht : 1 ≤ t) : AvoidsRainbowMatching r t 0 := by
  refine ⟨0, empty r (Fin 0), Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
  rintro ⟨idx, -⟩
  exact Fin.elim0 (idx ⟨0, ht⟩)

/-- Non-vacuity of `PartiteAvoidsRainbowMatching` at `N = 0` for `1 ≤ t`, witnessed by the
empty hypergraph on `Fin 0` and the empty family of matchings. -/
theorem partiteAvoidsRainbowMatching_zero {r t : ℕ} (ht : 1 ≤ t) :
    PartiteAvoidsRainbowMatching r t 0 := by
  refine ⟨0, empty r (Fin 0), Fin.elim0, isPartiteUniform_empty_of_isEmpty,
    fun i ↦ Fin.elim0 i, ?_⟩
  rintro ⟨idx, -⟩
  exact Fin.elim0 (idx ⟨0, ht⟩)

/-- For `1 ≤ t`, whenever `{N | AvoidsRainbowMatching r t N}` is bounded above, the supremum
`rainbowMatchingEx r t` is attained as an avoidance witness. -/
theorem avoidsRainbowMatching_rainbowMatchingEx_of_bddAbove {r t : ℕ} (ht : 1 ≤ t)
    (hbdd : BddAbove {N : ℕ | AvoidsRainbowMatching r t N}) :
    AvoidsRainbowMatching r t (rainbowMatchingEx r t) :=
  Nat.sSup_mem ⟨0, avoidsRainbowMatching_zero ht⟩ hbdd

/-- For `1 ≤ t`, whenever `{N | PartiteAvoidsRainbowMatching r t N}` is bounded above, the
supremum `partiteRainbowMatchingEx r t` is attained as a partite avoidance witness. -/
theorem partiteAvoidsRainbowMatching_partiteRainbowMatchingEx_of_bddAbove {r t : ℕ} (ht : 1 ≤ t)
    (hbdd : BddAbove {N : ℕ | PartiteAvoidsRainbowMatching r t N}) :
    PartiteAvoidsRainbowMatching r t (partiteRainbowMatchingEx r t) :=
  Nat.sSup_mem ⟨0, partiteAvoidsRainbowMatching_zero ht⟩ hbdd

/-- Threshold characterization of `F(r, t)` for `1 ≤ t`: under boundedness above, an
`r`-uniform hypergraph with `N` matchings of size `t` avoiding a rainbow matching of size `t`
exists if and only if `N ≤ rainbowMatchingEx r t`. -/
theorem avoidsRainbowMatching_iff_le_of_bddAbove {r t N : ℕ} (ht : 1 ≤ t)
    (hbdd : BddAbove {M : ℕ | AvoidsRainbowMatching r t M}) :
    AvoidsRainbowMatching r t N ↔ N ≤ rainbowMatchingEx r t :=
  ⟨fun hN ↦ le_rainbowMatchingEx_of_bddAbove hN hbdd,
    fun hle ↦ (avoidsRainbowMatching_rainbowMatchingEx_of_bddAbove ht hbdd).mono hle⟩

/-- Threshold characterization of `f(r, t)` for `1 ≤ t`: under boundedness above, an
`r`-partite `r`-uniform hypergraph with `N` matchings of size `t` avoiding a rainbow matching
of size `t` exists if and only if `N ≤ partiteRainbowMatchingEx r t`. -/
theorem partiteAvoidsRainbowMatching_iff_le_of_bddAbove {r t N : ℕ} (ht : 1 ≤ t)
    (hbdd : BddAbove {M : ℕ | PartiteAvoidsRainbowMatching r t M}) :
    PartiteAvoidsRainbowMatching r t N ↔ N ≤ partiteRainbowMatchingEx r t :=
  ⟨fun hN ↦ le_partiteRainbowMatchingEx_of_bddAbove hN hbdd,
    fun hle ↦ (partiteAvoidsRainbowMatching_partiteRainbowMatchingEx_of_bddAbove ht hbdd).mono hle⟩

end Extremal

end Papers.arxiv_2212_07580
