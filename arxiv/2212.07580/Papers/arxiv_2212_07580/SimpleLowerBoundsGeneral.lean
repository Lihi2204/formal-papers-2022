module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cosmin Pohoata, Lisa Sauermann, and Dmitrii Zakharov, "Sharp bounds for rainbow matchings in
hypergraphs", arXiv:2212.07580, https://arxiv.org/abs/2212.07580. Original paper copyright (c)
2022–2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Tactic.FinCases

/-!
# Simple Explicit Lower Bound Constructions for General Uniform Hypergraphs

Explicit matching families without rainbow matchings of size `t`, formalizing the simple
lower-bound construction for general `r`-uniform hypergraphs (`F(r, t)`), together with vertex
transport and vertex-lifting helpers for matchings avoiding rainbow matchings.

## Main declarations

- `Papers.arxiv_2212_07580.mapMatching`,
  `Papers.arxiv_2212_07580.mapMatching_def`,
  `Papers.arxiv_2212_07580.mem_mapMatching_iff`,
  `Papers.arxiv_2212_07580.card_mapMatching`,
  `Papers.arxiv_2212_07580.pairwise_disjoint_mapMatching`,
  `Papers.arxiv_2212_07580.no_rainbow_transport`,
  `Papers.arxiv_2212_07580.lift_matchings_avoiding_rainbow`: vertex-equivalence transport and
  `t`-vertex lifting lemmas preserving uniformity, matching size, pairwise disjointness, and
  rainbow-matching avoidance.
- `Papers.arxiv_2212_07580.exists_matchings_avoiding_rainbow_even`,
  `Papers.arxiv_2212_07580.exists_matchings_avoiding_rainbow_odd`,
  `Papers.arxiv_2212_07580.exists_matchings_avoiding_rainbow_simple`: explicit families of
  `\binom{(tr - 2)/2}{r - 1} \cdot 2^{r - 1}` (even `r \ge 2`) and
  `\binom{(tr - t - 2)/2}{r - 2} \cdot 2^{r - 2}` (odd `r \ge 3`) matchings of size `t` on
  `Fin (t * r)` with no rainbow matching of size `t`.

## Source correspondence

- `\label{subsect-simple-lower-bounds}` (`main.tex`):
  general-hypergraph lower-bound construction and lifting helpers.
- `\label{thm-F-lower-simple}`:
  `Papers.arxiv_2212_07580.exists_matchings_avoiding_rainbow_even`,
  `Papers.arxiv_2212_07580.exists_matchings_avoiding_rainbow_odd`,
  `Papers.arxiv_2212_07580.exists_matchings_avoiding_rainbow_simple`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_07580

open TauCeti.UniformHypergraph Finset

section Helpers

/-- Transport a finite matching across a vertex equivalence `φ : V ≃ W`. -/
def mapMatching {V W : Type*} (φ : V ≃ W) (M : Finset (Finset V)) : Finset (Finset W) :=
  M.map (Finset.mapEmbedding φ.toEmbedding).toEmbedding

/-- Definitional formula for `mapMatching`. -/
theorem mapMatching_def {V W : Type*} (φ : V ≃ W) (M : Finset (Finset V)) :
    mapMatching φ M = M.map (Finset.mapEmbedding φ.toEmbedding).toEmbedding := by rfl

/-- Membership characterization for `mapMatching`. -/
@[simp]
theorem mem_mapMatching_iff {V W : Type*}
    {φ : V ≃ W} {M : Finset (Finset V)} {e : Finset W} :
    e ∈ mapMatching φ M ↔ ∃ e' ∈ M, e'.map φ.toEmbedding = e := by
  simp [mapMatching]

/-- Cardinality preservation under `mapMatching`. -/
@[simp]
theorem card_mapMatching {V W : Type*} (φ : V ≃ W) (M : Finset (Finset V)) :
    (mapMatching φ M).card = M.card :=
  Finset.card_map _

private lemma disjoint_map_of_disjoint {V W : Type*} {φ : V ≃ W} {s₁ s₂ : Finset V}
    (h : Disjoint s₁ s₂) : Disjoint (s₁.map φ.toEmbedding) (s₂.map φ.toEmbedding) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_map.mp hw₁
  obtain ⟨v₂, hv₂, heq⟩ := Finset.mem_map.mp hw₂
  have hv : v₂ = v₁ := φ.injective heq
  subst hv
  exact Finset.disjoint_left.mp h hv₁ hv₂

/-- Pairwise disjointness is preserved by `mapMatching`. -/
theorem pairwise_disjoint_mapMatching {V W : Type*}
    {φ : V ≃ W} {M : Finset (Finset V)}
    (hdisj : (M : Set (Finset V)).Pairwise Disjoint) :
    (mapMatching φ M : Set (Finset W)).Pairwise Disjoint := by
  intro e₁ he₁ e₂ he₂ hne
  rw [Finset.mem_coe, mem_mapMatching_iff] at he₁ he₂
  obtain ⟨e₁', he₁', rfl⟩ := he₁
  obtain ⟨e₂', he₂', rfl⟩ := he₂
  have hne' : e₁' ≠ e₂' := fun h ↦ hne (by subst h; rfl)
  exact disjoint_map_of_disjoint (hdisj he₁' he₂' hne')

/-- Transporting a matching family across a vertex equivalence preserves rainbow-matching
avoidance. -/
theorem no_rainbow_transport {V W : Type*}
    {t N : ℕ} (φ : V ≃ W) {M : Fin N → Finset (Finset V)}
    (hno : ¬ ∃ (idx : Fin t → Fin N) (e : Fin t → Finset V),
      Function.Injective idx ∧ (∀ k, e k ∈ M (idx k)) ∧ Pairwise (Function.onFun Disjoint e)) :
    ¬ ∃ (idx : Fin t → Fin N) (e : Fin t → Finset W),
      Function.Injective idx ∧ (∀ k, e k ∈ mapMatching φ (M (idx k))) ∧
        Pairwise (Function.onFun Disjoint e) := by
  rintro ⟨idx, e, hinj, heM, hdisj⟩
  choose e' he' hmap using fun k ↦ mem_mapMatching_iff.mp (heM k)
  refine hno ⟨idx, e', hinj, he', fun k₁ k₂ hne ↦ ?_⟩
  have hd := hdisj hne
  rw [Function.onFun, ← hmap k₁, ← hmap k₂, Finset.disjoint_left] at hd
  rw [Function.onFun, Finset.disjoint_left]
  intro v hv₁ hv₂
  exact hd (Finset.mem_map.mpr ⟨v, hv₁, rfl⟩) (Finset.mem_map.mpr ⟨v, hv₂, rfl⟩)

/-- Lifting a family of `N` matchings of size `t` on `V` by attaching one distinct fresh vertex
from `Fin t` to each of the `t` edges in each matching increases edge cardinality by `1` while
preserving matching size, pairwise disjointness, and rainbow-matching avoidance. -/
theorem lift_matchings_avoiding_rainbow {V : Type*} [DecidableEq V]
    {r t N : ℕ} {M : Fin N → Finset (Finset V)}
    (hM : ∀ j, (∀ e ∈ M j, e.card = r) ∧ (M j).card = t ∧
      (M j : Set (Finset V)).Pairwise Disjoint)
    (hno : ¬ ∃ (idx : Fin t → Fin N) (e : Fin t → Finset V),
      Function.Injective idx ∧ (∀ k, e k ∈ M (idx k)) ∧ Pairwise (Function.onFun Disjoint e)) :
    ∃ M' : Fin N → Finset (Finset (V ⊕ Fin t)),
      (∀ j, (∀ e ∈ M' j, ∃ e' ∈ M j, ∃ k : Fin t,
          e = e'.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr k}) ∧
        (∀ e ∈ M' j, e.card = r + 1) ∧ (M' j).card = t ∧
        (M' j : Set (Finset (V ⊕ Fin t))).Pairwise Disjoint) ∧
      ¬ ∃ (idx : Fin t → Fin N) (e : Fin t → Finset (V ⊕ Fin t)),
        Function.Injective idx ∧ (∀ k, e k ∈ M' (idx k)) ∧
          Pairwise (Function.onFun Disjoint e) := by
  classical
  let enum : ∀ j : Fin N, Fin t ≃ (M j) := fun j ↦
    (Finset.equivFinOfCardEq (hM j).2.1).symm
  let liftEdge : ∀ j : Fin N, Fin t → Finset (V ⊕ Fin t) := fun j k ↦
    (enum j k).1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr k}
  have hlift_inj : ∀ j, Function.Injective (liftEdge j) := fun j k₁ k₂ heq ↦ by
    have hmem : Sum.inr k₁ ∈ liftEdge j k₂ := by
      rw [← heq]
      dsimp only [liftEdge]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    dsimp only [liftEdge] at hmem
    simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
      Finset.mem_singleton, reduceCtorEq, and_false, exists_false, false_or, Sum.inr.injEq] at hmem
    exact hmem
  refine ⟨fun j ↦ Finset.univ.image (liftEdge j), fun j ↦ ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp he
    exact ⟨(enum j k).1, (enum j k).2, k, rfl⟩
  · intro e he
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp he
    have hdisj : Disjoint ((enum j k).1.map ⟨Sum.inl, Sum.inl_injective⟩) {Sum.inr k} := by
      simp [Finset.disjoint_singleton_right]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_singleton,
      (hM j).1 _ (enum j k).2]
  · rw [Finset.card_image_of_injective _ (hlift_inj j), Finset.card_fin]
  · intro e₁ he₁ e₂ he₂ hne
    obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.mp he₂
    have hk : k₁ ≠ k₂ := fun h ↦ hne (by subst h; rfl)
    have hne_e : (enum j k₁).1 ≠ (enum j k₂).1 := fun h ↦
      hk ((enum j).injective (Subtype.ext h))
    have hd_e := (hM j).2.2 (enum j k₁).2 (enum j k₂).2 hne_e
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [liftEdge, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
      Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with ⟨v₁, hv₁, rfl⟩ | rfl
    · rcases hx₂ with ⟨v₂, hv₂, heq⟩ | heq
      · exact Finset.disjoint_left.mp hd_e hv₁ ((Sum.inl.inj heq) ▸ hv₂)
      · cases heq
    · rcases hx₂ with ⟨_, _, heq⟩ | heq
      · cases heq
      · exact hk (Sum.inr.inj heq)
  · rintro ⟨idx, e, hinj, heM', hdisj⟩
    have hpre : ∀ m : Fin t, ∃ k : Fin t, e m = liftEdge (idx m) k := fun m ↦ by
      obtain ⟨k, -, hk⟩ := Finset.mem_image.mp (heM' m)
      exact ⟨k, hk.symm⟩
    choose k hk using hpre
    refine hno ⟨idx, fun m ↦ (enum (idx m) (k m)).1, hinj, fun m ↦ (enum (idx m) (k m)).2, ?_⟩
    intro m₁ m₂ hm
    have hd := hdisj hm
    rw [Function.onFun, hk m₁, hk m₂] at hd
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    have hv₁' : Sum.inl v ∈ liftEdge (idx m₁) (k m₁) :=
      Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v, hv₁, rfl⟩)
    have hv₂' : Sum.inl v ∈ liftEdge (idx m₂) (k m₂) :=
      Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v, hv₂, rfl⟩)
    exact Finset.disjoint_left.mp hd hv₁' hv₂'

end Helpers

section GeneralHypergraphs

private abbrev evenVert (m : ℕ) : Type := (Fin m × Fin 2) ⊕ Fin 2

private def pairVert {m : ℕ} (i : Fin m) : Finset (evenVert m) :=
  {Sum.inl (i, 0), Sum.inl (i, 1)}

private lemma card_pairVert {m : ℕ} (i : Fin m) : (pairVert i).card = 2 := by
  rw [pairVert, Finset.card_pair]
  intro h
  have := (Prod.mk.injEq i 0 i 1).mp (Sum.inl.inj h)
  omega

private lemma disjoint_pairVert {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    Disjoint (pairVert i) (pairVert j) := by
  rw [pairVert, pairVert, Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;>
    exact hij (Prod.mk.inj (Sum.inl.inj h)).1

private abbrev evenIndex (m k : ℕ) : Type :=
  Σ A : { A : Finset (Fin m) // A.card = k }, (A.1 → Fin 2)

private lemma card_evenIndex (m k : ℕ) :
    Fintype.card (evenIndex m k) = Nat.choose m k * 2 ^ k := by
  rw [Fintype.card_sigma]
  have hterm : ∀ A : { A : Finset (Fin m) // A.card = k },
      Fintype.card (A.1 → Fin 2) = 2 ^ k := fun A ↦ by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, A.2]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hsub : Fintype.card { A : Finset (Fin m) // A.card = k } = Nat.choose m k := by
    have hpow : Fintype.card ((Finset.univ : Finset (Fin m)).powersetCard k) =
        Fintype.card { A : Finset (Fin m) // A.card = k } := by
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨A, hA⟩ ↦ ⟨A, (Finset.mem_powersetCard.mp hA).2⟩
          invFun := fun ⟨A, hA⟩ ↦ ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hA⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← hpow, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hsub]

private lemma card_evenVert_eq {r t : ℕ} (hr : 2 ≤ r) (hreven : Even r) (ht : 2 ≤ t) :
    Fintype.card (evenVert ((t * r - 2) / 2)) = t * r := by
  obtain ⟨q, hq⟩ := hreven
  have hq1 : 1 ≤ q := by omega
  have htr : t * r = 2 * (t * q) := by rw [hq, mul_add, two_mul]
  have htq : 1 ≤ t * q := Nat.mul_pos (by omega) hq1
  have hdiv : (t * r - 2) / 2 = t * q - 1 := by omega
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hdiv]
  omega

private lemma even_edge_construction {r t : ℕ} (hr : 2 ≤ r) (hreven : Even r) (ht : 2 ≤ t) :
    ∃ M : Fin (Nat.choose ((t * r - 2) / 2) (r - 1) * 2 ^ (r - 1)) →
      Finset (Finset (evenVert ((t * r - 2) / 2))),
      (∀ j, (∀ e ∈ M j, e.card = r) ∧ (M j).card = t ∧
        (M j : Set (Finset (evenVert ((t * r - 2) / 2)))).Pairwise Disjoint) ∧
      ¬ ∃ (idx : Fin t → Fin (Nat.choose ((t * r - 2) / 2) (r - 1) * 2 ^ (r - 1)))
          (e : Fin t → Finset (evenVert ((t * r - 2) / 2))),
          Function.Injective idx ∧ (∀ k, e k ∈ M (idx k)) ∧
            Pairwise (Function.onFun Disjoint e) := by
  classical
  obtain ⟨q, hq⟩ := hreven
  have hq1 : 1 ≤ q := by omega
  let m := (t * r - 2) / 2
  have hm_eq : m = t * q - 1 := by
    have : t * r = 2 * (t * q) := by rw [hq, mul_add, two_mul]
    omega
  have hcard_compl : ∀ A : Finset (Fin m), A.card = r - 1 →
      (Finset.univ \ A).card = (t - 2) * q := fun A hA ↦ by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
      hA, hm_eq]
    have : r = 2 * q := by omega
    rw [this]
    have h2q : 2 * q - 1 ≤ t * q - 1 := by
      have : 2 * q ≤ t * q := Nat.mul_le_mul_right q ht
      omega
    have : (t - 2) * q = t * q - 2 * q := Nat.mul_sub_right_distrib t 2 q
    omega
  let edge0 : evenIndex m (r - 1) → Finset (evenVert m) := fun ⟨A, c⟩ ↦
    (A.1.attach.image fun i ↦ Sum.inl (i.1, c i)) ∪ {Sum.inr 0}
  let edge1 : evenIndex m (r - 1) → Finset (evenVert m) := fun ⟨A, c⟩ ↦
    (A.1.attach.image fun i ↦ Sum.inl (i.1, 1 - c i)) ∪ {Sum.inr 1}
  let complEquiv : ∀ A : { A : Finset (Fin m) // A.card = r - 1 },
      Fin (t - 2) × Fin q ≃ ↑(Finset.univ \ A.1) := fun A ↦
    Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe,
        hcard_compl A.1 A.2])
  let edgeRest : ∀ A : { A : Finset (Fin m) // A.card = r - 1 },
      Fin (t - 2) → Finset (evenVert m) :=
    fun A k ↦ (Finset.univ : Finset (Fin q)).biUnion fun s ↦ pairVert (complEquiv A (k, s)).1
  let edgeList : evenIndex m (r - 1) → Fin t → Finset (evenVert m) := fun ⟨A, c⟩ k ↦
    if hk0 : k.1 = 0 then edge0 ⟨A, c⟩
    else if hk1 : k.1 = 1 then edge1 ⟨A, c⟩
    else edgeRest A ⟨k.1 - 2, by omega⟩
  have hcard_edge0 : ∀ X, (edge0 X).card = r := fun ⟨A, c⟩ ↦ by
    have hinj : Function.Injective (fun i : A.1 ↦ (Sum.inl (i.1, c i) : evenVert m)) :=
      fun i₁ i₂ h ↦ Subtype.ext (Prod.mk.inj (Sum.inl.inj h)).1
    dsimp only [edge0]
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hinj,
      Finset.card_attach, A.2, Finset.card_singleton]
    · omega
    · simp [Finset.disjoint_singleton_right]
  have hcard_edge1 : ∀ X, (edge1 X).card = r := fun ⟨A, c⟩ ↦ by
    have hinj : Function.Injective (fun i : A.1 ↦ (Sum.inl (i.1, 1 - c i) : evenVert m)) :=
      fun i₁ i₂ h ↦ Subtype.ext (Prod.mk.inj (Sum.inl.inj h)).1
    dsimp only [edge1]
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hinj,
      Finset.card_attach, A.2, Finset.card_singleton]
    · omega
    · simp [Finset.disjoint_singleton_right]
  have hcard_edgeRest : ∀ A k, (edgeRest A k).card = r := fun A k ↦ by
    dsimp only [edgeRest]
    rw [Finset.card_biUnion]
    · have hconst : ∀ s : Fin q, (pairVert (complEquiv A (k, s)).1).card = 2 :=
        fun s ↦ card_pairVert _
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    · intro s₁ _ s₂ _ hne
      apply disjoint_pairVert
      intro heq
      exact hne (Prod.mk.inj ((complEquiv A).injective (Subtype.ext heq))).2
  have hdisj_edge0_edge1 : ∀ X, Disjoint (edge0 X) (edge1 X) := fun ⟨A, c⟩ ↦ by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    simp only [edge0, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, Finset.mem_singleton] at hv0
    simp only [edge1, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, Finset.mem_singleton] at hv1
    rcases hv0 with ⟨i, hi, hp0⟩ | hp0
    · rcases hv1 with ⟨j, hj, hp1⟩ | hp1
      · rw [← hp0] at hp1
        obtain ⟨hij, hbit⟩ := Prod.mk.inj (Sum.inl.inj hp1)
        subst hij
        have hci : c ⟨j, hi⟩ = c ⟨j, hj⟩ := rfl
        rw [hci] at hbit
        generalize c ⟨j, hj⟩ = b at hbit
        fin_cases b <;> cases hbit
      · rw [← hp0] at hp1; cases hp1
    · rcases hv1 with ⟨_, _, hp1⟩ | hp1
      · rw [hp0] at hp1; cases hp1
      · rw [hp0] at hp1; cases hp1
  have hdisj_edge0_rest : ∀ X k, Disjoint (edge0 X) (edgeRest X.1 k) := fun ⟨A, c⟩ k ↦ by
    rw [Finset.disjoint_left]
    intro v hv0 hvr
    simp only [edge0, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, Finset.mem_singleton] at hv0
    simp only [edgeRest, Finset.mem_biUnion, Finset.mem_univ, true_and] at hvr
    obtain ⟨s, hs⟩ := hvr
    have hnot : (complEquiv A (k, s)).1 ∉ A.1 :=
      (Finset.mem_sdiff.mp (complEquiv A (k, s)).2).2
    rw [pairVert, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hv0 with ⟨i, hi, rfl⟩ | rfl
    · rcases hs with h | h <;> exact hnot ((Prod.mk.inj (Sum.inl.inj h)).1 ▸ hi)
    · rcases hs with h | h <;> cases h
  have hdisj_edge1_rest : ∀ X k, Disjoint (edge1 X) (edgeRest X.1 k) := fun ⟨A, c⟩ k ↦ by
    rw [Finset.disjoint_left]
    intro v hv1 hvr
    simp only [edge1, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, Finset.mem_singleton] at hv1
    simp only [edgeRest, Finset.mem_biUnion, Finset.mem_univ, true_and] at hvr
    obtain ⟨s, hs⟩ := hvr
    have hnot : (complEquiv A (k, s)).1 ∉ A.1 :=
      (Finset.mem_sdiff.mp (complEquiv A (k, s)).2).2
    rw [pairVert, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hv1 with ⟨i, hi, rfl⟩ | rfl
    · rcases hs with h | h <;> exact hnot ((Prod.mk.inj (Sum.inl.inj h)).1 ▸ hi)
    · rcases hs with h | h <;> cases h
  have hdisj_rest_rest : ∀ A {k₁ k₂ : Fin (t - 2)}, k₁ ≠ k₂ →
      Disjoint (edgeRest A k₁) (edgeRest A k₂) := fun A k₁ k₂ hk ↦ by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨s₁, _, hs₁⟩ := Finset.mem_biUnion.mp hv₁
    obtain ⟨s₂, _, hs₂⟩ := Finset.mem_biUnion.mp hv₂
    refine Finset.disjoint_left.mp (disjoint_pairVert ?_) hs₁ hs₂
    intro heq
    exact hk (Prod.mk.inj ((complEquiv A).injective (Subtype.ext heq))).1
  have hpairwise : ∀ X, Pairwise (Function.onFun Disjoint (edgeList X)) := fun ⟨A, c⟩ k₁ k₂ hne ↦ by
    rw [Function.onFun]
    dsimp only [edgeList]
    split_ifs with h10 h20 h21 h11 h30 h31
    · exact absurd (Fin.ext (h10.trans h20.symm)) hne
    · exact hdisj_edge0_edge1 ⟨A, c⟩
    · exact hdisj_edge0_rest ⟨A, c⟩ _
    · exact (hdisj_edge0_edge1 ⟨A, c⟩).symm
    · exact absurd (Fin.ext (h11.trans h31.symm)) hne
    · exact hdisj_edge1_rest ⟨A, c⟩ _
    · exact (hdisj_edge0_rest ⟨A, c⟩ _).symm
    · exact (hdisj_edge1_rest ⟨A, c⟩ _).symm
    · refine hdisj_rest_rest A ?_
      intro heq
      apply hne
      ext
      have := congrArg Fin.val heq
      dsimp only at this
      omega
  have hedgeList_inj : ∀ X, Function.Injective (edgeList X) := fun X k₁ k₂ heq ↦ by
    by_contra hne
    have hd := hpairwise X hne
    rw [Function.onFun, heq, Finset.disjoint_self_iff_empty] at hd
    have hcard : (edgeList X k₂).card = r := by
      dsimp only [edgeList]
      split_ifs
      · exact hcard_edge0 X
      · exact hcard_edge1 X
      · exact hcard_edgeRest X.1 _
    rw [hd, Finset.card_empty] at hcard
    omega
  let idxEquiv : Fin (Nat.choose m (r - 1) * 2 ^ (r - 1)) ≃ evenIndex m (r - 1) :=
    (Fintype.equivFinOfCardEq (card_evenIndex m (r - 1))).symm
  let M : Fin (Nat.choose m (r - 1) * 2 ^ (r - 1)) → Finset (Finset (evenVert m)) :=
    fun j ↦ Finset.univ.image (edgeList (idxEquiv j))
  refine ⟨M, fun j ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp he
    dsimp only [edgeList]
    split_ifs
    · exact hcard_edge0 _
    · exact hcard_edge1 _
    · exact hcard_edgeRest _ _
  · rw [Finset.card_image_of_injective _ (hedgeList_inj (idxEquiv j)), Finset.card_fin]
  · intro e₁ he₁ e₂ he₂ hne
    obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.mp he₂
    exact hpairwise (idxEquiv j) (fun hk ↦ hne (congrArg _ hk))
  · rintro ⟨idx, e, hinj, heM, hdisj⟩
    have hunion : Finset.univ.biUnion e = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_biUnion (fun a _ b _ hab ↦ hdisj hab)]
      have hcard_e : ∀ k, (e k).card = r := fun k ↦ by
        obtain ⟨u, -, hu⟩ := Finset.mem_image.mp (heM k)
        rw [← hu]
        dsimp only [edgeList]
        split_ifs
        · exact hcard_edge0 _
        · exact hcard_edge1 _
        · exact hcard_edgeRest _ _
      simp_rw [hcard_e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        card_evenVert_eq hr ⟨q, hq⟩ ht]
    have mem_edge0_of_inr0 : ∀ {X : evenIndex m (r - 1)} {f : Finset (evenVert m)},
        f ∈ Finset.univ.image (edgeList X) → Sum.inr 0 ∈ f → f = edge0 X := by
      intro X f hf h0
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hf
      dsimp only [edgeList] at h0 ⊢
      split_ifs at h0 ⊢
      · rfl
      · exfalso
        simp only [edge1, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at h0
        rcases h0 with ⟨_, _, h⟩ | h <;> cases h
      · exfalso
        obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp h0
        simp [pairVert] at h
    have mem_edge1_of_inr1 : ∀ {X : evenIndex m (r - 1)} {f : Finset (evenVert m)},
        f ∈ Finset.univ.image (edgeList X) → Sum.inr 1 ∈ f → f = edge1 X := by
      intro X f hf h1
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hf
      dsimp only [edgeList] at h1 ⊢
      split_ifs at h1 ⊢
      · exfalso
        simp only [edge0, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at h1
        rcases h1 with ⟨_, _, h⟩ | h <;> cases h
      · rfl
      · exfalso
        obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp h1
        simp [pairVert] at h
    have h0_mem : Sum.inr 0 ∈ Finset.univ.biUnion e := hunion ▸ Finset.mem_univ _
    obtain ⟨k₀, -, hk₀⟩ := Finset.mem_biUnion.mp h0_mem
    have hek₀ : e k₀ = edge0 (idxEquiv (idx k₀)) := mem_edge0_of_inr0 (heM k₀) hk₀
    have h1_mem : Sum.inr 1 ∈ Finset.univ.biUnion e := hunion ▸ Finset.mem_univ _
    obtain ⟨k₁, -, hk₁⟩ := Finset.mem_biUnion.mp h1_mem
    have hek₁ : e k₁ = edge1 (idxEquiv (idx k₁)) := mem_edge1_of_inr1 (heM k₁) hk₁
    have hk01 : k₀ ≠ k₁ := by
      intro h
      rw [← h, hek₀] at hk₁
      simp only [edge0, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hk₁
      rcases hk₁ with ⟨_, _, h'⟩ | h' <;> cases h'
    let X₀ := idxEquiv (idx k₀)
    let X₁ := idxEquiv (idx k₁)
    have hX_eq : X₀ = X₁ := by
      have hsub : ∀ i (hi : i ∈ X₀.1.1),
          Sum.inl (i, 1 - X₀.2 ⟨i, hi⟩) ∈ edge1 X₁ := fun i hi ↦ by
        let v : evenVert m := Sum.inl (i, 1 - X₀.2 ⟨i, hi⟩)
        have hv_mem : v ∈ Finset.univ.biUnion e := hunion ▸ Finset.mem_univ _
        obtain ⟨k, -, hvk⟩ := Finset.mem_biUnion.mp hv_mem
        obtain ⟨u, -, hu⟩ := Finset.mem_image.mp (heM k)
        have hu' : e k = edgeList (idxEquiv (idx k)) u := hu.symm
        dsimp only [edgeList] at hu'
        split_ifs at hu' with h0 h1
        · rw [hu'] at hvk
          have h0k : Sum.inr 0 ∈ e k := by rw [hu']; simp [edge0]
          have hkk0 : k = k₀ := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj hne) h0k hk₀
          subst hkk0
          simp only [edge0, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
            Subtype.exists, Finset.mem_singleton, v] at hvk
          rcases hvk with ⟨i', hi', hpair⟩ | hpair
          · obtain ⟨hii', hbit⟩ := Prod.mk.inj (Sum.inl.inj hpair)
            subst hii'
            have hci : X₀.2 ⟨i', hi'⟩ = X₀.2 ⟨i', hi⟩ := rfl
            rw [hci] at hbit
            generalize X₀.2 ⟨i', hi⟩ = b at hbit
            exfalso
            fin_cases b <;> cases hbit
          · cases hpair
        · rw [hu'] at hvk
          have h1k : Sum.inr 1 ∈ e k := by rw [hu']; simp [edge1]
          have hkk1 : k = k₁ := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj hne) h1k hk₁
          subst hkk1
          exact hvk
        · rw [hu'] at hvk
          simp only [edgeRest, Finset.mem_biUnion, Finset.mem_univ, true_and, v] at hvk
          obtain ⟨s, hs⟩ := hvk
          have hid : (complEquiv (idxEquiv (idx k)).1 (⟨u.1 - 2, by omega⟩, s)).1 = i := by
            rw [pairVert, Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with hs' | hs' <;> exact (Prod.mk.inj (Sum.inl.inj hs')).1.symm
          have hpartner_in_ek : Sum.inl (i, X₀.2 ⟨i, hi⟩) ∈ e k := by
            rw [hu']
            refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, ?_⟩
            rw [hid, pairVert, Finset.mem_insert, Finset.mem_singleton]
            generalize X₀.2 ⟨i, hi⟩ = b
            fin_cases b <;> simp
          have hpartner_in_ek0 : Sum.inl (i, X₀.2 ⟨i, hi⟩) ∈ e k₀ := by
            rw [hek₀]
            exact Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩)
          have hkk0 : k = k₀ := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj hne) hpartner_in_ek hpartner_in_ek0
          subst hkk0
          rw [hu'] at hk₀
          exfalso
          obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hk₀
          simp [pairVert] at h
      have hA_sub : X₀.1.1 ⊆ X₁.1.1 := fun i hi ↦ by
        have hmem := hsub i hi
        simp only [edge1, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists, Finset.mem_singleton] at hmem
        rcases hmem with ⟨j, hj, hpair⟩ | hpair
        · exact (Prod.mk.inj (Sum.inl.inj hpair)).1 ▸ hj
        · cases hpair
      have hA_eq : X₀.1.1 = X₁.1.1 := Finset.eq_of_subset_of_card_le hA_sub
        (by rw [X₀.1.2, X₁.1.2])
      rcases X₀ with ⟨⟨A₀, hA₀⟩, c₀⟩
      rcases X₁ with ⟨⟨A₁, hA₁⟩, c₁⟩
      dsimp only at hA_eq
      subst hA_eq
      congr 1
      funext ⟨i, hi⟩
      have hmem := hsub i hi
      simp only [edge1, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists, Finset.mem_singleton] at hmem
      rcases hmem with ⟨j, hj, hpair⟩ | hpair
      · obtain ⟨hij, hbit⟩ := Prod.mk.inj (Sum.inl.inj hpair)
        subst hij
        have hb : ∀ x y : Fin 2, 1 - y = 1 - x → x = y := by decide
        exact hb _ _ hbit
      · cases hpair
    exact hk01 (hinj (idxEquiv.injective hX_eq))

/-- Explicit lower-bound matching family for `F(r, t)` when `r ≥ 2` is even and `t ≥ 2`:
there exist `\binom{(tr - 2)/2}{r - 1} \cdot 2^{r - 1}` matchings of size `t` on `Fin (t * r)`
containing no rainbow matching of size `t`. -/
theorem exists_matchings_avoiding_rainbow_even {r t : ℕ}
    (hr : 2 ≤ r) (hreven : Even r) (ht : 2 ≤ t) :
    ∃ M : Fin (Nat.choose ((t * r - 2) / 2) (r - 1) * 2 ^ (r - 1)) →
      Finset (Finset (Fin (t * r))),
      (∀ j, M j ⊆ (TauCeti.UniformHypergraph.complete r (Fin (t * r))).edges ∧
        (M j).card = t ∧ (M j : Set (Finset (Fin (t * r)))).Pairwise Disjoint) ∧
      ¬ ∃ (idx : Fin t → Fin (Nat.choose ((t * r - 2) / 2) (r - 1) * 2 ^ (r - 1)))
          (e : Fin t → Finset (Fin (t * r))),
          Function.Injective idx ∧ (∀ k, e k ∈ M (idx k)) ∧
            Pairwise (Function.onFun Disjoint e) := by
  obtain ⟨M₀, hM₀, hno₀⟩ := even_edge_construction hr hreven ht
  let φ : evenVert ((t * r - 2) / 2) ≃ Fin (t * r) :=
    Fintype.equivFinOfCardEq (card_evenVert_eq hr hreven ht)
  refine ⟨fun j ↦ mapMatching φ (M₀ j), fun j ↦ ⟨?_, ?_, ?_⟩, no_rainbow_transport φ hno₀⟩
  · intro e he
    rw [TauCeti.UniformHypergraph.mem_edges_complete]
    obtain ⟨e', he', rfl⟩ := mem_mapMatching_iff.mp he
    rw [Finset.card_map]
    exact (hM₀ j).1 e' he'
  · rw [card_mapMatching]
    exact (hM₀ j).2.1
  · exact pairwise_disjoint_mapMatching (hM₀ j).2.2

/-- Explicit lower-bound matching family for `F(r, t)` when `r ≥ 3` is odd and `t ≥ 2`:
lifting the `(r - 1)`-uniform construction by `t` fresh vertices yields
`\binom{(tr - t - 2)/2}{r - 2} \cdot 2^{r - 2}` matchings of size `t` on `Fin (t * r)` containing
no rainbow matching of size `t`. -/
theorem exists_matchings_avoiding_rainbow_odd {r t : ℕ}
    (hr : 3 ≤ r) (hrodd : Odd r) (ht : 2 ≤ t) :
    ∃ M : Fin (Nat.choose ((t * r - t - 2) / 2) (r - 2) * 2 ^ (r - 2)) →
      Finset (Finset (Fin (t * r))),
      (∀ j, M j ⊆ (TauCeti.UniformHypergraph.complete r (Fin (t * r))).edges ∧
        (M j).card = t ∧ (M j : Set (Finset (Fin (t * r)))).Pairwise Disjoint) ∧
      ¬ ∃ (idx : Fin t → Fin (Nat.choose ((t * r - t - 2) / 2) (r - 2) * 2 ^ (r - 2)))
          (e : Fin t → Finset (Fin (t * r))),
          Function.Injective idx ∧ (∀ k, e k ∈ M (idx k)) ∧
            Pairwise (Function.onFun Disjoint e) := by
  have hr1 : 2 ≤ r - 1 := by omega
  have hr1_even : Even (r - 1) := by
    obtain ⟨k, rfl⟩ := hrodd
    exact ⟨k, by omega⟩
  obtain ⟨M₀, hM₀, hno₀⟩ := exists_matchings_avoiding_rainbow_even hr1 hr1_even ht
  have hM₀' : ∀ j, (∀ e ∈ M₀ j, e.card = r - 1) ∧ (M₀ j).card = t ∧
      (M₀ j : Set (Finset (Fin (t * (r - 1))))).Pairwise Disjoint := fun j ↦
    ⟨fun e he ↦ TauCeti.UniformHypergraph.mem_edges_complete.mp ((hM₀ j).1 he),
      (hM₀ j).2.1, (hM₀ j).2.2⟩
  obtain ⟨M₁, hM₁, hno₁⟩ := lift_matchings_avoiding_rainbow hM₀' hno₀
  have hcard : Fintype.card (Fin (t * (r - 1)) ⊕ Fin t) = t * r := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.mul_sub_left_distrib, mul_one]
    have htr : t ≤ t * r := Nat.le_mul_of_pos_right t (by omega)
    omega
  let φ : Fin (t * (r - 1)) ⊕ Fin t ≃ Fin (t * r) := Fintype.equivFinOfCardEq hcard
  have hN : Nat.choose ((t * r - t - 2) / 2) (r - 2) * 2 ^ (r - 2) =
      Nat.choose ((t * (r - 1) - 2) / 2) (r - 1 - 1) * 2 ^ (r - 1 - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    have : r - 1 - 1 = r - 2 := by omega
    rw [this]
  let idxN : Fin (Nat.choose ((t * r - t - 2) / 2) (r - 2) * 2 ^ (r - 2)) ≃
      Fin (Nat.choose ((t * (r - 1) - 2) / 2) (r - 1 - 1) * 2 ^ (r - 1 - 1)) := finCongr hN
  refine ⟨fun j ↦ mapMatching φ (M₁ (idxN j)), fun j ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · intro e he
    rw [TauCeti.UniformHypergraph.mem_edges_complete]
    obtain ⟨e', he', rfl⟩ := mem_mapMatching_iff.mp he
    rw [Finset.card_map, (hM₁ (idxN j)).2.1 e' he']
    omega
  · rw [card_mapMatching]
    exact (hM₁ (idxN j)).2.2.1
  · exact pairwise_disjoint_mapMatching (hM₁ (idxN j)).2.2.2
  · rintro ⟨idx, e, hinj, heM, hdisj⟩
    exact no_rainbow_transport φ hno₁
      ⟨idxN ∘ idx, e, idxN.injective.comp hinj, heM, hdisj⟩

/-- Explicit lower-bound matching family for `F(r, t)` for all `r ≥ 2` and `t ≥ 2`:
combines the even and odd constructions into a single existential family of matchings of size `t`
on `Fin (t * r)` avoiding rainbow matchings of size `t`. -/
theorem exists_matchings_avoiding_rainbow_simple {r t : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t) :
    let N := if Even r then Nat.choose ((t * r - 2) / 2) (r - 1) * 2 ^ (r - 1)
      else Nat.choose ((t * r - t - 2) / 2) (r - 2) * 2 ^ (r - 2)
    ∃ M : Fin N → Finset (Finset (Fin (t * r))),
      (∀ j, M j ⊆ (TauCeti.UniformHypergraph.complete r (Fin (t * r))).edges ∧
        (M j).card = t ∧ (M j : Set (Finset (Fin (t * r)))).Pairwise Disjoint) ∧
      ¬ ∃ (idx : Fin t → Fin N) (e : Fin t → Finset (Fin (t * r))),
          Function.Injective idx ∧ (∀ k, e k ∈ M (idx k)) ∧
            Pairwise (Function.onFun Disjoint e) := by
  dsimp only
  by_cases heven : Even r
  · have hN : (if Even r then Nat.choose ((t * r - 2) / 2) (r - 1) * 2 ^ (r - 1)
        else Nat.choose ((t * r - t - 2) / 2) (r - 2) * 2 ^ (r - 2)) =
        Nat.choose ((t * r - 2) / 2) (r - 1) * 2 ^ (r - 1) := by
      split_ifs
      rfl
    obtain ⟨M, hM, hno⟩ := exists_matchings_avoiding_rainbow_even hr heven ht
    let φ := finCongr hN
    refine ⟨fun j ↦ M (φ j), fun j ↦ hM (φ j), ?_⟩
    rintro ⟨idx, e, hinj, heM, hdisj⟩
    exact hno ⟨φ ∘ idx, e, φ.injective.comp hinj, heM, hdisj⟩
  · have hN : (if Even r then Nat.choose ((t * r - 2) / 2) (r - 1) * 2 ^ (r - 1)
        else Nat.choose ((t * r - t - 2) / 2) (r - 2) * 2 ^ (r - 2)) =
        Nat.choose ((t * r - t - 2) / 2) (r - 2) * 2 ^ (r - 2) := by
      split_ifs
      rfl
    have hrodd : Odd r := Nat.not_even_iff_odd.mp heven
    have hr3 : 3 ≤ r := by
      rcases hrodd with ⟨k, rfl⟩
      omega
    obtain ⟨M, hM, hno⟩ := exists_matchings_avoiding_rainbow_odd hr3 hrodd ht
    let φ := finCongr hN
    refine ⟨fun j ↦ M (φ j), fun j ↦ hM (φ j), ?_⟩
    rintro ⟨idx, e, hinj, heM, hdisj⟩
    exact hno ⟨φ ∘ idx, e, φ.injective.comp hinj, heM, hdisj⟩

end GeneralHypergraphs

end Papers.arxiv_2212_07580
