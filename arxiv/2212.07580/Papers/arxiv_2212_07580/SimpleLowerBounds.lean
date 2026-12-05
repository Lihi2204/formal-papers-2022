module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cosmin Pohoata, Lisa Sauermann, and Dmitrii Zakharov, "Sharp bounds for rainbow matchings in
hypergraphs", arXiv:2212.07580, https://arxiv.org/abs/2212.07580. Original paper copyright (c)
2022–2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.PartiteMatching
public import Mathlib.Analysis.Real.Sqrt

import Papers.arxiv_2212_07580.SimpleLowerBoundsGeneral

/-!
# Simple Explicit Lower Bound Constructions for `r`-Partite Hypergraphs

Explicit matching families without rainbow matchings of size `t`, formalizing the simple
construction for `r`-partite `r`-uniform hypergraphs (`f(r, t)`).

## Main declarations

- `Papers.arxiv_2212_07580.completePartite`,
  `Papers.arxiv_2212_07580.completePartite_edges`,
  `Papers.arxiv_2212_07580.mem_edges_completePartite`,
  `Papers.arxiv_2212_07580.isPartite_completePartite`: the complete `r`-partite `r`-uniform
  hypergraph on `Fin r × Fin t` with `r` parts of size `t`.
- `Papers.arxiv_2212_07580.exists_partite_matchings_avoiding_rainbow_odd`,
  `Papers.arxiv_2212_07580.exists_partite_matchings_avoiding_rainbow_even`,
  `Papers.arxiv_2212_07580.exists_partite_matchings_avoiding_rainbow_simple`: explicit families
  of `(t(t - 1))^{(r - 1)/2}` (odd `r \ge 3`) and `(t(t - 1))^{(r - 2)/2}` (even `r \ge 4`)
  matchings of size `t` in an `r`-partite `r`-uniform hypergraph on `Fin r × Fin t` with no
  rainbow matching of size `t`.
- `Papers.arxiv_2212_07580.sqrt_mul_pred_pow_of_odd`,
  `Papers.arxiv_2212_07580.sqrt_mul_pred_pow_of_even`: real square-root identities matching
  `\sqrt{t(t - 1)}^{r - 1}` and `\sqrt{t(t - 1)}^{r - 2}`.

## Source correspondence

- `\label{subsect-simple-lower-bounds}` (`main.tex`):
  `r`-partite hypergraph lower-bound construction.
- `\label{thm-f-lower-simple}`:
  `Papers.arxiv_2212_07580.exists_partite_matchings_avoiding_rainbow_odd`,
  `Papers.arxiv_2212_07580.exists_partite_matchings_avoiding_rainbow_even`,
  `Papers.arxiv_2212_07580.exists_partite_matchings_avoiding_rainbow_simple`,
  `Papers.arxiv_2212_07580.sqrt_mul_pred_pow_of_odd`,
  `Papers.arxiv_2212_07580.sqrt_mul_pred_pow_of_even`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_07580

open TauCeti.UniformHypergraph Finset

section PartiteHypergraphs

/-- The complete `r`-partite `r`-uniform hypergraph on `Fin r × Fin t`, whose edges are graphs of
choice functions `Fin r → Fin t`. -/
def completePartite (r t : ℕ) : TauCeti.UniformHypergraph r (Fin r × Fin t) where
  edges := (Finset.univ : Finset (Fin r → Fin t)).image
    fun f ↦ Finset.univ.image fun i ↦ (i, f i)
  edge_card e he := by
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp he
    have hinj : Function.Injective (fun i : Fin r ↦ (i, f i)) :=
      fun i₁ i₂ h ↦ (Prod.mk.inj h).1
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- Definitional formula for the edge finset of `completePartite r t`. -/
theorem completePartite_edges (r t : ℕ) :
    (completePartite r t).edges =
      (Finset.univ : Finset (Fin r → Fin t)).image
        fun f ↦ Finset.univ.image fun i ↦ (i, f i) := by rfl

/-- Membership characterization for edges of `completePartite r t`. -/
@[simp, grind =]
theorem mem_edges_completePartite {r t : ℕ} {e : Finset (Fin r × Fin t)} :
    e ∈ (completePartite r t).edges ↔
      ∃ f : Fin r → Fin t, (Finset.univ.image fun i ↦ (i, f i)) = e := by
  simp [completePartite]

/-- The complete `r`-partite hypergraph `completePartite r t` is `r`-partite in the sense of
`Hypergraph.IsPartite`. -/
theorem isPartite_completePartite (r t : ℕ) :
    (completePartite r t).toHypergraph.IsPartite r := by
  refine ⟨fun i ↦ {v : Fin r × Fin t | v.1 = i}, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro v hvi hvj
    exact hij (hvi.symm.trans hvj)
  · ext v
    simp only [TauCeti.UniformHypergraph.toHypergraph_vertexSet, Set.mem_iUnion,
      Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨v.1, rfl⟩
  · intro e he i
    rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at he
    obtain ⟨e', he', rfl⟩ := he
    obtain ⟨f, rfl⟩ := mem_edges_completePartite.mp he'
    refine ⟨(i, f i), ⟨?_, rfl⟩, ?_⟩
    · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · rintro ⟨j, u⟩ ⟨hju, hji⟩
      dsimp only at hji
      subst hji
      rw [Finset.mem_coe, Finset.mem_image] at hju
      obtain ⟨j', -, hj'⟩ := hju
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hj'
      rfl

private lemma card_sdiff_pair {t : ℕ} {x y : Fin t} (hxy : x ≠ y) :
    Fintype.card { u : Fin t // u ≠ x ∧ u ≠ y } = t - 2 := by
  have heq : Fintype.card { u : Fin t // u ≠ x ∧ u ≠ y } =
      (Finset.univ \ ({x, y} : Finset (Fin t))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨u, hu1, hu2⟩ ↦ ⟨u, by simp [hu1, hu2]⟩
        invFun := fun ⟨u, hu⟩ ↦ ⟨u, by
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, not_or, true_and] at hu
          exact hu⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_pair hxy]

private lemma card_ne_pair (t : ℕ) :
    Fintype.card { p : Fin t × Fin t // p.1 ≠ p.2 } = t * (t - 1) := by
  have hcongr : Fintype.card { p : Fin t × Fin t // p.1 ≠ p.2 } =
      Fintype.card (Σ a : Fin t, { b : Fin t // b ≠ a }) := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨⟨a, b⟩, hab⟩ ↦ ⟨a, ⟨b, hab.symm⟩⟩
        invFun := fun ⟨a, ⟨b, hba⟩⟩ ↦ ⟨⟨a, b⟩, hba.symm⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [hcongr, Fintype.card_sigma]
  have hterm : ∀ a : Fin t, Fintype.card { b : Fin t // b ≠ a } = t - 1 := fun a ↦ by
    have heq : Fintype.card { b : Fin t // b ≠ a } =
        (Finset.univ \ ({a} : Finset (Fin t))).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨u, hu⟩ ↦ ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u,
            fun h ↦ hu (Finset.mem_singleton.mp h)⟩⟩
          invFun := fun ⟨u, hu⟩ ↦ ⟨u, fun h ↦
            (Finset.mem_sdiff.mp hu).2 (Finset.mem_singleton.mpr h)⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_singleton]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma partite_odd_construction {r t : ℕ}
    (hr : 3 ≤ r) (hrodd : Odd r) (ht : 2 ≤ t) :
    ∃ M : Fin ((t * (t - 1)) ^ ((r - 1) / 2)) → Finset (Finset (Fin r × Fin t)),
      (∀ j, M j ⊆ (completePartite r t).edges ∧ (M j).card = t ∧
        (M j : Set (Finset (Fin r × Fin t))).Pairwise Disjoint) ∧
      ¬ ∃ (idx : Fin t → Fin ((t * (t - 1)) ^ ((r - 1) / 2)))
          (e : Fin t → Finset (Fin r × Fin t)),
          Function.Injective idx ∧ (∀ k, e k ∈ M (idx k)) ∧
            Pairwise (Function.onFun Disjoint e) := by
  classical
  let q := (r - 1) / 2
  have hq : 2 * q + 1 = r := by
    obtain ⟨k, rfl⟩ := hrodd
    omega
  let partEquiv : (Fin q × Fin 2) ⊕ Unit ≃ Fin r :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_unique, Fintype.card_fin]
      omega)
  let V := ((Fin q × Fin 2) ⊕ Unit) × Fin t
  let vertEquiv : V ≃ Fin r × Fin t := Equiv.prodCongr partEquiv (Equiv.refl (Fin t))
  let edgeOf : (((Fin q × Fin 2) ⊕ Unit) → Fin t) → Finset V :=
    fun f ↦ Finset.univ.image fun p ↦ (p, f p)
  let 𝒳 := Fin q → { p : Fin t × Fin t // p.1 ≠ p.2 }
  have hcard_𝒳 : Fintype.card 𝒳 = (t * (t - 1)) ^ q := by
    rw [Fintype.card_fun, Fintype.card_fin, card_ne_pair]
  let a₁ : Fin t := ⟨0, by omega⟩
  let a₂ : Fin t := ⟨1, by omega⟩
  have ha12 : a₁ ≠ a₂ := by
    intro h
    have hval := congrArg Fin.val h
    dsimp [a₁, a₂] at hval
    omega
  let restLast : Fin (t - 2) ≃ { u : Fin t // u ≠ a₁ ∧ u ≠ a₂ } :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_sdiff_pair ha12])
  let restPair : ∀ p : { p : Fin t × Fin t // p.1 ≠ p.2 },
      Fin (t - 2) ≃ { u : Fin t // u ≠ p.1.1 ∧ u ≠ p.1.2 } := fun p ↦
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_sdiff_pair p.2])
  let f₀ : 𝒳 → ((Fin q × Fin 2) ⊕ Unit) → Fin t := fun X p ↦ match p with
    | Sum.inl (k, 0) => (X k).1.1
    | Sum.inl (k, 1) => (X k).1.2
    | Sum.inr () => a₁
  let f₁ : 𝒳 → ((Fin q × Fin 2) ⊕ Unit) → Fin t := fun X p ↦ match p with
    | Sum.inl (k, 0) => (X k).1.2
    | Sum.inl (k, 1) => (X k).1.1
    | Sum.inr () => a₂
  let fRest : 𝒳 → Fin (t - 2) → ((Fin q × Fin 2) ⊕ Unit) → Fin t := fun X b p ↦ match p with
    | Sum.inl (k, _) => (restPair (X k) b).1
    | Sum.inr () => (restLast b).1
  let fnOf : 𝒳 → Fin t → ((Fin q × Fin 2) ⊕ Unit) → Fin t := fun X m ↦
    if hm0 : m.1 = 0 then f₀ X
    else if hm1 : m.1 = 1 then f₁ X
    else fRest X ⟨m.1 - 2, by omega⟩
  let edgeList : 𝒳 → Fin t → Finset V := fun X m ↦ edgeOf (fnOf X m)
  have hfn_ne : ∀ X {m₁ m₂ : Fin t}, m₁ ≠ m₂ → ∀ p, fnOf X m₁ p ≠ fnOf X m₂ p := by
    intro X m₁ m₂ hm p
    have hf01 : ∀ p, f₀ X p ≠ f₁ X p := fun p ↦ by
      rcases p with ⟨k, b⟩ | ⟨⟩
      · fin_cases b
        · exact (X k).2
        · exact (X k).2.symm
      · exact ha12
    have hf0r : ∀ b p, f₀ X p ≠ fRest X b p := fun b p ↦ by
      rcases p with ⟨k, s⟩ | ⟨⟩
      · fin_cases s
        · exact (restPair (X k) b).2.1.symm
        · exact (restPair (X k) b).2.2.symm
      · exact (restLast b).2.1.symm
    have hf1r : ∀ b p, f₁ X p ≠ fRest X b p := fun b p ↦ by
      rcases p with ⟨k, s⟩ | ⟨⟩
      · fin_cases s
        · exact (restPair (X k) b).2.2.symm
        · exact (restPair (X k) b).2.1.symm
      · exact (restLast b).2.2.symm
    have hfrr : ∀ {b₁ b₂ : Fin (t - 2)}, b₁ ≠ b₂ → ∀ p, fRest X b₁ p ≠ fRest X b₂ p :=
      fun hb p ↦ by
        rcases p with ⟨k, _⟩ | ⟨⟩
        · exact fun h ↦ hb ((restPair (X k)).injective (Subtype.ext h))
        · exact fun h ↦ hb (restLast.injective (Subtype.ext h))
    dsimp only [fnOf]
    by_cases h10 : m₁.1 = 0 <;> by_cases h20 : m₂.1 = 0
    · exact absurd (Fin.ext (h10.trans h20.symm)) hm
    · by_cases h21 : m₂.1 = 1
      · simp [h10, h21, hf01 p]
      · simp [h10, h20, h21, hf0r _ p]
    · by_cases h11 : m₁.1 = 1
      · simp [h11, h20, (hf01 p).symm]
      · simp [h10, h11, h20, (hf0r _ p).symm]
    · by_cases h11 : m₁.1 = 1 <;> by_cases h21 : m₂.1 = 1
      · exact absurd (Fin.ext (h11.trans h21.symm)) hm
      · simp [h11, h20, h21, hf1r _ p]
      · simp [h10, h11, h21, (hf1r _ p).symm]
      · simp only [h10, h11, h20, h21, ↓reduceDIte]
        refine hfrr ?_ p
        intro heq
        apply hm
        ext
        have := congrArg Fin.val heq
        dsimp only at this
        omega
  have hedge_disj : ∀ X {m₁ m₂ : Fin t}, m₁ ≠ m₂ → Disjoint (edgeList X m₁) (edgeList X m₂) :=
    fun X m₁ m₂ hm ↦ by
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      obtain ⟨p₁, -, hp₁⟩ := Finset.mem_image.mp hv₁
      obtain ⟨p₂, -, hp₂⟩ := Finset.mem_image.mp hv₂
      rw [← hp₁] at hp₂
      obtain ⟨rfl, hval⟩ := Prod.mk.inj hp₂
      exact hfn_ne X hm p₂ hval.symm
  have hedge_card : ∀ f, (edgeOf f).card = r := fun f ↦ by
    have hinj : Function.Injective (fun p : (Fin q × Fin 2) ⊕ Unit ↦ (p, f p)) :=
      fun p₁ p₂ h ↦ (Prod.mk.inj h).1
    dsimp only [edgeOf]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_unique]
    omega
  have hedgeList_inj : ∀ X, Function.Injective (edgeList X) := fun X m₁ m₂ heq ↦ by
    by_contra hm
    have hd := hedge_disj X hm
    rw [heq, Finset.disjoint_self_iff_empty] at hd
    have hcard : (edgeList X m₂).card = r := hedge_card (fnOf X m₂)
    rw [hd, Finset.card_empty] at hcard
    omega
  let idxEquiv : Fin ((t * (t - 1)) ^ q) ≃ 𝒳 := (Fintype.equivFinOfCardEq hcard_𝒳).symm
  let M₀ : Fin ((t * (t - 1)) ^ q) → Finset (Finset V) :=
    fun j ↦ Finset.univ.image (edgeList (idxEquiv j))
  have hM₀_no : ¬ ∃ (idx : Fin t → Fin ((t * (t - 1)) ^ q)) (e : Fin t → Finset V),
      Function.Injective idx ∧ (∀ k, e k ∈ M₀ (idx k)) ∧
        Pairwise (Function.onFun Disjoint e) := by
    rintro ⟨idx, e, hinj, heM, hdisj⟩
    have hunion : Finset.univ.biUnion e = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_biUnion (fun a _ b _ hab ↦ hdisj hab)]
      have hcard_e : ∀ k, (e k).card = r := fun k ↦ by
        obtain ⟨u, -, hu⟩ := Finset.mem_image.mp (heM k)
        rw [← hu]
        exact hedge_card _
      simp_rw [hcard_e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_unique, Fintype.card_fin]
      rw [← hq]
      ring
    have hlast_mem : ∀ {X : 𝒳} {u : Fin t} {f : Finset V},
        f ∈ Finset.univ.image (edgeList X) → (Sum.inr (), u) ∈ f →
          ∃ m : Fin t, f = edgeList X m ∧ fnOf X m (Sum.inr ()) = u := by
      intro X u f hf hu
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hf
      refine ⟨m, rfl, ?_⟩
      obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hu
      obtain ⟨rfl, hval⟩ := Prod.mk.inj hp
      exact hval
    have ha1_edge : ∀ {X : 𝒳} {f : Finset V},
        f ∈ Finset.univ.image (edgeList X) → (Sum.inr (), a₁) ∈ f → f = edgeOf (f₀ X) := by
      intro X f hf hmem
      obtain ⟨m, rfl, hval⟩ := hlast_mem hf hmem
      dsimp only [edgeList, fnOf] at hval ⊢
      split_ifs at hval ⊢ with h0 h1
      · rfl
      · exfalso
        dsimp only [f₁] at hval
        exact ha12.symm hval
      · exfalso
        dsimp only [fRest] at hval
        exact (restLast ⟨m.1 - 2, by omega⟩).2.1 hval
    have ha2_edge : ∀ {X : 𝒳} {f : Finset V},
        f ∈ Finset.univ.image (edgeList X) → (Sum.inr (), a₂) ∈ f → f = edgeOf (f₁ X) := by
      intro X f hf hmem
      obtain ⟨m, rfl, hval⟩ := hlast_mem hf hmem
      dsimp only [edgeList, fnOf] at hval ⊢
      split_ifs at hval ⊢ with h0 h1
      · exfalso
        dsimp only [f₀] at hval
        exact ha12 hval
      · rfl
      · exfalso
        dsimp only [fRest] at hval
        exact (restLast ⟨m.1 - 2, by omega⟩).2.2 hval
    obtain ⟨m₀, -, hm₀⟩ := Finset.mem_biUnion.mp (hunion ▸ Finset.mem_univ (Sum.inr (), a₁))
    have hem₀ : e m₀ = edgeOf (f₀ (idxEquiv (idx m₀))) := ha1_edge (heM m₀) hm₀
    obtain ⟨m₁, -, hm₁⟩ := Finset.mem_biUnion.mp (hunion ▸ Finset.mem_univ (Sum.inr (), a₂))
    have hem₁ : e m₁ = edgeOf (f₁ (idxEquiv (idx m₁))) := ha2_edge (heM m₁) hm₁
    have hm01 : m₀ ≠ m₁ := by
      intro h
      rw [← h, hem₀] at hm₁
      obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hm₁
      obtain ⟨rfl, hval⟩ := Prod.mk.inj hp
      exact ha12 hval
    let X₀ := idxEquiv (idx m₀)
    let X₁ := idxEquiv (idx m₁)
    have hX_eq : X₀ = X₁ := by
      have hcoord : ∀ (k : Fin q) (s : Fin 2),
          f₀ X₀ (Sum.inl (k, s)) = f₁ X₁ (Sum.inl (k, 1 - s)) := fun k s ↦ by
        let target : V := (Sum.inl (k, 1 - s), f₀ X₀ (Sum.inl (k, s)))
        obtain ⟨m, -, htm⟩ := Finset.mem_biUnion.mp (hunion ▸ Finset.mem_univ target)
        obtain ⟨u, -, hu⟩ := Finset.mem_image.mp (heM m)
        have hu' : e m = edgeList (idxEquiv (idx m)) u := hu.symm
        dsimp only [edgeList, fnOf] at hu'
        split_ifs at hu' with h0 h1
        · have hm_eq : m = m₀ := by
            by_contra hne
            have hmem0 : (Sum.inr (), a₁) ∈ e m := by
              rw [hu']
              exact Finset.mem_image.mpr ⟨Sum.inr (), Finset.mem_univ _, rfl⟩
            exact Finset.disjoint_left.mp (hdisj hne) hmem0 hm₀
          subst hm_eq
          rw [hem₀] at htm
          obtain ⟨p, -, hp⟩ := Finset.mem_image.mp htm
          obtain ⟨hp1, hp2⟩ := Prod.mk.inj hp
          rw [hp1] at hp2
          exfalso
          fin_cases s
          · exact (X₀ k).2 hp2.symm
          · exact (X₀ k).2 hp2
        · have hm_eq : m = m₁ := by
            by_contra hne
            have hmem1 : (Sum.inr (), a₂) ∈ e m := by
              rw [hu']
              exact Finset.mem_image.mpr ⟨Sum.inr (), Finset.mem_univ _, rfl⟩
            exact Finset.disjoint_left.mp (hdisj hne) hmem1 hm₁
          subst hm_eq
          rw [hem₁] at htm
          obtain ⟨p, -, hp⟩ := Finset.mem_image.mp htm
          obtain ⟨hp1, hp2⟩ := Prod.mk.inj hp
          rw [hp1] at hp2
          exact hp2.symm
        · have hpartner : (Sum.inl (k, s), f₀ X₀ (Sum.inl (k, s))) ∈ e m := by
            rw [hu'] at htm ⊢
            obtain ⟨p, -, hp⟩ := Finset.mem_image.mp htm
            obtain ⟨hp1, hp2⟩ := Prod.mk.inj hp
            rw [hp1] at hp2
            refine Finset.mem_image.mpr ⟨Sum.inl (k, s), Finset.mem_univ _, ?_⟩
            dsimp only [fRest]
            exact Prod.ext rfl hp2
          have hpartner₀ : (Sum.inl (k, s), f₀ X₀ (Sum.inl (k, s))) ∈ e m₀ := by
            rw [hem₀]
            exact Finset.mem_image.mpr ⟨Sum.inl (k, s), Finset.mem_univ _, rfl⟩
          have hm_eq : m = m₀ := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj hne) hpartner hpartner₀
          subst hm_eq
          rw [hu'] at hm₀
          obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hm₀
          obtain ⟨rfl, hval⟩ := Prod.mk.inj hp
          exact absurd hval (restLast ⟨u.1 - 2, by omega⟩).2.1
      funext k
      apply Subtype.ext
      apply Prod.ext
      · have h0 := hcoord k 0
        rw [show (1 : Fin 2) - 0 = 1 from by decide] at h0
        dsimp only [f₀, f₁] at h0
        exact h0
      · have h1 := hcoord k 1
        rw [show (1 : Fin 2) - 1 = 0 from by decide] at h1
        dsimp only [f₀, f₁] at h1
        exact h1
    exact hm01 (hinj (idxEquiv.injective hX_eq))
  refine ⟨fun j ↦ mapMatching vertEquiv (M₀ j), fun j ↦ ⟨?_, ?_, ?_⟩,
    no_rainbow_transport vertEquiv hM₀_no⟩
  · intro e he
    obtain ⟨e', he', rfl⟩ := mem_mapMatching_iff.mp he
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp he'
    rw [mem_edges_completePartite]
    refine ⟨fun i ↦ fnOf (idxEquiv j) m (partEquiv.symm i), ?_⟩
    ext ⟨i, u⟩
    dsimp only [edgeList, edgeOf]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨i', hi'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi'
      refine ⟨(partEquiv.symm i', fnOf (idxEquiv j) m (partEquiv.symm i')),
        ⟨partEquiv.symm i', rfl⟩, ?_⟩
      exact Prod.ext (partEquiv.apply_symm_apply i') rfl
    · rintro ⟨⟨p, v⟩, ⟨p', hp'⟩, hv⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp'
      dsimp only [vertEquiv, Equiv.prodCongr_apply, Equiv.refl_apply] at hv
      obtain ⟨hp_eq, rfl⟩ := Prod.mk.inj hv
      subst hp_eq
      exact ⟨partEquiv p', by simp⟩
  · rw [card_mapMatching]
    have hinj_j := hedgeList_inj (idxEquiv j)
    rw [Finset.card_image_of_injective _ hinj_j, Finset.card_fin]
  · refine pairwise_disjoint_mapMatching ?_
    intro e₁ he₁ e₂ he₂ hne
    obtain ⟨m₁, -, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨m₂, -, rfl⟩ := Finset.mem_image.mp he₂
    exact hedge_disj (idxEquiv j) (fun hm ↦ hne (congrArg _ hm))

/-- Explicit lower-bound matching family for `f(r, t)` when `r ≥ 3` is odd and `t ≥ 2`:
there exist `(t(t - 1))^{(r - 1)/2}` matchings of size `t` in an `r`-partite `r`-uniform
hypergraph on `Fin r × Fin t` containing no rainbow matching of size `t`. -/
theorem exists_partite_matchings_avoiding_rainbow_odd {r t : ℕ}
    (hr : 3 ≤ r) (hrodd : Odd r) (ht : 2 ≤ t) :
    ∃ H : TauCeti.UniformHypergraph r (Fin r × Fin t),
      H.toHypergraph.IsPartite r ∧
      ∃ M : Fin ((t * (t - 1)) ^ ((r - 1) / 2)) → Finset (Finset (Fin r × Fin t)),
        (∀ j, M j ⊆ H.edges ∧ (M j).card = t ∧
          (M j : Set (Finset (Fin r × Fin t))).Pairwise Disjoint) ∧
        ¬ ∃ (idx : Fin t → Fin ((t * (t - 1)) ^ ((r - 1) / 2)))
            (e : Fin t → Finset (Fin r × Fin t)),
            Function.Injective idx ∧ (∀ k, e k ∈ M (idx k)) ∧
              Pairwise (Function.onFun Disjoint e) :=
  ⟨completePartite r t, isPartite_completePartite r t, partite_odd_construction hr hrodd ht⟩

/-- Explicit lower-bound matching family for `f(r, t)` when `r ≥ 4` is even and `t ≥ 2`:
lifting the `(r - 1)`-partite construction by one additional part of size `t` yields
`(t(t - 1))^{(r - 2)/2}` matchings of size `t` in an `r`-partite `r`-uniform hypergraph on
`Fin r × Fin t` containing no rainbow matching of size `t`. -/
theorem exists_partite_matchings_avoiding_rainbow_even {r t : ℕ}
    (hr : 4 ≤ r) (hreven : Even r) (ht : 2 ≤ t) :
    ∃ H : TauCeti.UniformHypergraph r (Fin r × Fin t),
      H.toHypergraph.IsPartite r ∧
      ∃ M : Fin ((t * (t - 1)) ^ ((r - 2) / 2)) → Finset (Finset (Fin r × Fin t)),
        (∀ j, M j ⊆ H.edges ∧ (M j).card = t ∧
          (M j : Set (Finset (Fin r × Fin t))).Pairwise Disjoint) ∧
        ¬ ∃ (idx : Fin t → Fin ((t * (t - 1)) ^ ((r - 2) / 2)))
            (e : Fin t → Finset (Fin r × Fin t)),
            Function.Injective idx ∧ (∀ k, e k ∈ M (idx k)) ∧
              Pairwise (Function.onFun Disjoint e) := by
  have hr1 : 3 ≤ r - 1 := by omega
  have hr1_odd : Odd (r - 1) := by
    obtain ⟨k, rfl⟩ := hreven
    exact ⟨k - 1, by omega⟩
  obtain ⟨M₀, hM₀, hno₀⟩ := partite_odd_construction hr1 hr1_odd ht
  have hM₀' : ∀ j, (∀ e ∈ M₀ j, e.card = r - 1) ∧ (M₀ j).card = t ∧
      (M₀ j : Set (Finset (Fin (r - 1) × Fin t))).Pairwise Disjoint := fun j ↦
    ⟨fun e he ↦ (completePartite (r - 1) t).edge_card e ((hM₀ j).1 he), (hM₀ j).2.1, (hM₀ j).2.2⟩
  obtain ⟨M₁, hM₁, hno₁⟩ := lift_matchings_avoiding_rainbow hM₀' hno₀
  let φ : (Fin (r - 1) × Fin t) ⊕ Fin t ≃ Fin r × Fin t :=
    { toFun := fun v ↦ match v with
        | Sum.inl (i, u) => (⟨i.1, by omega⟩, u)
        | Sum.inr u => (⟨r - 1, by omega⟩, u)
      invFun := fun (i, u) ↦
        if hi : i.1 < r - 1 then Sum.inl (⟨i.1, hi⟩, u) else Sum.inr u
      left_inv := fun v ↦ by
        rcases v with ⟨i, u⟩ | u
        · simp [i.2]
        · simp
      right_inv := fun ⟨i, u⟩ ↦ by
        by_cases hi : i.1 < r - 1
        · simp [hi]
        · have hi_eq : i.1 = r - 1 := by omega
          simp [Fin.ext_iff, hi_eq] }
  have hN : (r - 2) / 2 = ((r - 1) - 1) / 2 := by omega
  let idxN : Fin ((t * (t - 1)) ^ ((r - 2) / 2)) ≃
      Fin ((t * (t - 1)) ^ (((r - 1) - 1) / 2)) := finCongr (by rw [hN])
  refine ⟨completePartite r t, isPartite_completePartite r t,
    fun j ↦ mapMatching φ (M₁ (idxN j)), fun j ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨e', he', rfl⟩ := mem_mapMatching_iff.mp he
    obtain ⟨e₀, he₀, k, rfl⟩ := (hM₁ (idxN j)).1 e' he'
    obtain ⟨f, rfl⟩ := mem_edges_completePartite.mp ((hM₀ (idxN j)).1 he₀)
    rw [mem_edges_completePartite]
    refine ⟨fun i ↦ if hi : i.1 < r - 1 then f ⟨i.1, hi⟩ else k, ?_⟩
    ext ⟨i, u⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨i', hi'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi'
      by_cases hi : i'.1 < r - 1
      · refine ⟨Sum.inl (⟨i'.1, hi⟩, f ⟨i'.1, hi⟩),
          Or.inl ⟨(⟨i'.1, hi⟩, f ⟨i'.1, hi⟩), ⟨⟨i'.1, hi⟩, rfl⟩, rfl⟩, ?_⟩
        simp [φ, hi]
      · refine ⟨Sum.inr k, Or.inr rfl, ?_⟩
        have hi_eq : i'.1 = r - 1 := by omega
        simp [φ, Fin.ext_iff, hi_eq]
    · rintro ⟨v, hv, hv_eq⟩
      rcases hv with ⟨i'', ⟨a, rfl⟩, rfl⟩ | rfl
      · dsimp only [φ] at hv_eq
        obtain ⟨hi_eq, rfl⟩ := Prod.mk.inj hv_eq
        refine ⟨⟨a.1, by omega⟩, Prod.ext hi_eq ?_⟩
        simp [a.2]
      · dsimp only [φ] at hv_eq
        obtain ⟨hi_eq, rfl⟩ := Prod.mk.inj hv_eq
        refine ⟨⟨r - 1, by omega⟩, Prod.ext hi_eq ?_⟩
        simp
  · rw [card_mapMatching]
    exact (hM₁ (idxN j)).2.2.1
  · exact pairwise_disjoint_mapMatching (hM₁ (idxN j)).2.2.2
  · rintro ⟨idx, e, hinj, heM, hdisj⟩
    exact no_rainbow_transport φ hno₁
      ⟨idxN ∘ idx, e, idxN.injective.comp hinj, heM, hdisj⟩

/-- Explicit lower-bound matching family for `f(r, t)` for all `r ≥ 3` and `t ≥ 2`:
combines the odd and even constructions into a single existential family of matchings of size `t`
in an `r`-partite `r`-uniform hypergraph on `Fin r × Fin t` avoiding rainbow matchings of
size `t`. -/
theorem exists_partite_matchings_avoiding_rainbow_simple {r t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t) :
    let N := if Odd r then (t * (t - 1)) ^ ((r - 1) / 2) else (t * (t - 1)) ^ ((r - 2) / 2)
    ∃ H : TauCeti.UniformHypergraph r (Fin r × Fin t),
      H.toHypergraph.IsPartite r ∧
      ∃ M : Fin N → Finset (Finset (Fin r × Fin t)),
        (∀ j, M j ⊆ H.edges ∧ (M j).card = t ∧
          (M j : Set (Finset (Fin r × Fin t))).Pairwise Disjoint) ∧
        ¬ ∃ (idx : Fin t → Fin N) (e : Fin t → Finset (Fin r × Fin t)),
            Function.Injective idx ∧ (∀ k, e k ∈ M (idx k)) ∧
              Pairwise (Function.onFun Disjoint e) := by
  dsimp only
  by_cases hrodd : Odd r
  · have hN : (if Odd r then (t * (t - 1)) ^ ((r - 1) / 2)
        else (t * (t - 1)) ^ ((r - 2) / 2)) = (t * (t - 1)) ^ ((r - 1) / 2) := by
      split_ifs
      rfl
    obtain ⟨H, hH, M, hM, hno⟩ := exists_partite_matchings_avoiding_rainbow_odd hr hrodd ht
    let φ := finCongr hN
    refine ⟨H, hH, fun j ↦ M (φ j), fun j ↦ hM (φ j), ?_⟩
    rintro ⟨idx, e, hinj, heM, hdisj⟩
    exact hno ⟨φ ∘ idx, e, φ.injective.comp hinj, heM, hdisj⟩
  · have hN : (if Odd r then (t * (t - 1)) ^ ((r - 1) / 2)
        else (t * (t - 1)) ^ ((r - 2) / 2)) = (t * (t - 1)) ^ ((r - 2) / 2) := by
      split_ifs
      rfl
    have hreven : Even r := Nat.not_odd_iff_even.mp hrodd
    have hr4 : 4 ≤ r := by
      rcases hreven with ⟨k, rfl⟩
      omega
    obtain ⟨H, hH, M, hM, hno⟩ := exists_partite_matchings_avoiding_rainbow_even hr4 hreven ht
    let φ := finCongr hN
    refine ⟨H, hH, fun j ↦ M (φ j), fun j ↦ hM (φ j), ?_⟩
    rintro ⟨idx, e, hinj, heM, hdisj⟩
    exact hno ⟨φ ∘ idx, e, φ.injective.comp hinj, heM, hdisj⟩

/-- Real square-root identity for odd `r`:
`\sqrt{t(t - 1)}^{r - 1} = (t(t - 1))^{(r - 1)/2}` whenever `Odd r` and `1 ≤ t`. -/
theorem sqrt_mul_pred_pow_of_odd {r t : ℕ} (hrodd : Odd r) (ht : 1 ≤ t) :
    Real.sqrt ((t : ℝ) * ((t : ℝ) - 1)) ^ (r - 1) =
      (((t * (t - 1)) ^ ((r - 1) / 2) : ℕ) : ℝ) := by
  obtain ⟨k, rfl⟩ := hrodd
  have h1 : 2 * k + 1 - 1 = 2 * k := by omega
  rw [h1]
  have h2 : (2 * k) / 2 = k := by omega
  rw [h2, pow_mul, Real.sq_sqrt (by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    nlinarith)]
  push_cast [Nat.cast_sub ht]
  rfl

/-- Real square-root identity for even `r`:
`\sqrt{t(t - 1)}^{r - 2} = (t(t - 1))^{(r - 2)/2}` whenever `Even r` and `1 ≤ t`. -/
theorem sqrt_mul_pred_pow_of_even {r t : ℕ} (hreven : Even r) (ht : 1 ≤ t) :
    Real.sqrt ((t : ℝ) * ((t : ℝ) - 1)) ^ (r - 2) =
      (((t * (t - 1)) ^ ((r - 2) / 2) : ℕ) : ℝ) := by
  obtain ⟨k, rfl⟩ := hreven
  have h1 : k + k - 2 = 2 * (k - 1) := by omega
  rw [h1]
  have h2 : (2 * (k - 1)) / 2 = k - 1 := by omega
  rw [h2, pow_mul, Real.sq_sqrt (by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    nlinarith)]
  push_cast [Nat.cast_sub ht]
  rfl

end PartiteHypergraphs

end Papers.arxiv_2212_07580
