module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holly Carter, N. Bradley Fox, "Odd Prime
   Graph Labelings", arXiv:2208.08488, https://arxiv.org/abs/2208.08488. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.Forest
public import Papers.arxiv_2208_08488.Defs

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Odd Prime Labelings of Caterpillars of Maximum Degree at Most 5

This module formalizes the degree-bounded caterpillar theorem in Section 4 (*Trees*,
) of Holly Carter and N. Bradley Fox, *Odd Prime Graph Labelings*
(`arXiv:2208.08488v1`), on top of the canonical `SimpleGraph.IsCaterpillar` carrier from
`PaperLib.Combinatorics.GrundyDomination.Forest` under standard Lean axioms, supporting
`SimpleGraph.AllTreesOddPrimeConjecture`.

## Main declarations

* `Papers.arxiv_2208_08488.isOddPrime_of_isCaterpillar_of_degree_le_five`:
  proof that every finite locally finite caterpillar `G` whose vertices all have degree at most
  `5` is odd prime.
* `Papers.arxiv_2208_08488.isOddPrime_of_isCaterpillar_of_maxDegree_le_five`:
  corollary in terms of `G.maxDegree ≤ 5`.

## Source correspondence

* Section 4 (, caterpillars of maximum degree at most `5`):
  `isOddPrime_of_isCaterpillar_of_degree_le_five`,
  `isOddPrime_of_isCaterpillar_of_maxDegree_le_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_08488

open SimpleGraph

/-! ### Private spine parameterization of finite caterpillars -/

section CaterpillarParameterization

private def catGraph {r : ℕ} (p : Fin r → ℕ) :
    SimpleGraph (Fin r ⊕ (Σ i : Fin r, Fin (p i))) where
  Adj
    | .inl i, .inl j => (pathGraph r).Adj i j
    | .inl i, .inr x => i = x.1
    | .inr x, .inl j => x.1 = j
    | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _ => fun h ↦ h.symm
    | .inl _, .inr _ => fun h ↦ h.symm
    | .inr _, .inl _ => fun h ↦ h.symm
    | .inr _, .inr _ => fun h ↦ h
  loopless.irrefl
    | .inl i => (pathGraph r).loopless.irrefl i
    | .inr _ => False.elim

@[simp]
private lemma catGraph_adj_inl_inl {r : ℕ} {p : Fin r → ℕ} {i j : Fin r} :
    (catGraph p).Adj (.inl i) (.inl j) ↔ (pathGraph r).Adj i j := Iff.rfl

@[simp]
private lemma catGraph_adj_inl_inr {r : ℕ} {p : Fin r → ℕ} {i : Fin r}
    {x : Σ j : Fin r, Fin (p j)} :
    (catGraph p).Adj (.inl i) (.inr x) ↔ i = x.1 := Iff.rfl

@[simp]
private lemma catGraph_adj_inr_inl {r : ℕ} {p : Fin r → ℕ} {x : Σ i : Fin r, Fin (p i)}
    {j : Fin r} :
    (catGraph p).Adj (.inr x) (.inl j) ↔ x.1 = j := Iff.rfl

@[simp]
private lemma catGraph_adj_inr_inr {r : ℕ} {p : Fin r → ℕ} {x y : Σ i : Fin r, Fin (p i)} :
    (catGraph p).Adj (.inr x) (.inr y) ↔ False := Iff.rfl

private instance instDecidableRelCatGraphAdj {r : ℕ} (p : Fin r → ℕ) :
    DecidableRel (catGraph p).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable ((pathGraph r).Adj i j))
  | .inl i, .inr x => inferInstanceAs (Decidable (i = x.1))
  | .inr x, .inl j => inferInstanceAs (Decidable (x.1 = j))
  | .inr _, .inr _ => isFalse False.elim

private lemma card_catGraph_vertex {r : ℕ} (p : Fin r → ℕ) :
    Fintype.card (Fin r ⊕ (Σ i : Fin r, Fin (p i))) = r + ∑ i : Fin r, p i := by
  simp

private lemma degree_catGraph_inl {r : ℕ} (p : Fin r → ℕ) (i : Fin r) :
    (catGraph p).degree (.inl i) = (pathGraph r).degree i + p i := by
  classical
  have hdisj : Disjoint
      (((pathGraph r).neighborFinset i).image Sum.inl)
      (Finset.univ.image fun k : Fin (p i) ↦
        (Sum.inr ⟨i, k⟩ : Fin r ⊕ Σ j : Fin r, Fin (p j))) := by
    rw [Finset.disjoint_left]
    rintro x hx hy
    rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨_, _, h⟩
    cases h
  have hset : (catGraph p).neighborFinset (.inl i) =
      (((pathGraph r).neighborFinset i).image Sum.inl) ∪
        (Finset.univ.image fun k : Fin (p i) ↦ Sum.inr ⟨i, k⟩) := by
    ext x
    simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    rcases x with j | ⟨j, k⟩
    · simp only [catGraph_adj_inl_inl, Sum.inl.injEq, reduceCtorEq, exists_false, or_false]
      exact ⟨fun h ↦ ⟨j, h, rfl⟩, fun ⟨j', hj', heq⟩ ↦ heq ▸ hj'⟩
    · simp only [catGraph_adj_inl_inr, reduceCtorEq, and_false, exists_false, false_or,
        Sum.inr.injEq]
      refine ⟨fun (h : i = j) ↦ ?_, fun ⟨k', hk'⟩ ↦ congrArg Sigma.fst hk'⟩
      subst h
      exact ⟨k, rfl⟩
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ (fun a b h ↦ by
      cases h
      rfl),
    card_neighborFinset_eq_degree, Finset.card_univ, Fintype.card_fin]

private lemma degree_catGraph_inl_of_endpoint {r : ℕ} (p : Fin r → ℕ) (hr : 2 ≤ r)
    {i : Fin r} (hi : i.val = 0 ∨ i.val + 1 = r) :
    (catGraph p).degree (.inl i) = p i + 1 := by
  rw [degree_catGraph_inl]
  have hdeg : (pathGraph r).degree i = 1 := by
    rw [← card_neighborFinset_eq_degree]
    rcases hi with h0 | hl
    · have hset : (pathGraph r).neighborFinset i = {⟨1, by omega⟩} := by
        ext j
        simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hset, Finset.card_singleton]
    · have hset : (pathGraph r).neighborFinset i = {⟨r - 2, by omega⟩} := by
        ext j
        simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hset, Finset.card_singleton]
  omega

private lemma degree_catGraph_inl_of_interior {r : ℕ} (p : Fin r → ℕ)
    {i : Fin r} (hi0 : 0 < i.val) (hir : i.val + 1 < r) :
    (catGraph p).degree (.inl i) = p i + 2 := by
  rw [degree_catGraph_inl]
  have hdeg : (pathGraph r).degree i = 2 := by
    rw [← card_neighborFinset_eq_degree]
    have hset : (pathGraph r).neighborFinset i =
        {⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
      ext j
      simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
        Fin.ext_iff]
      omega
    have hne : (⟨i.val - 1, by omega⟩ : Fin r) ≠ ⟨i.val + 1, by omega⟩ := by
      intro h
      have := congrArg Fin.val h
      dsimp only at this
      omega
    rw [hset, Finset.card_pair hne]
  omega

private lemma exists_iso_catGraph_of_card_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsCaterpillar) (hle : Fintype.card V ≤ 2) :
    ∃ (r : ℕ) (p : Fin r → ℕ), Nonempty (G ≃g catGraph p) := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.isTree.connected.nonempty
  rcases (by omega : Fintype.card V = 1 ∨ Fintype.card V = 2) with h1 | h2
  · have hss : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let v₀ : V := hG.isTree.connected.nonempty.some
    refine ⟨1, fun _ ↦ 0, ⟨{
      toFun := fun _ ↦ .inl 0
      invFun := fun | .inl _ => v₀ | .inr ⟨_, k⟩ => k.elim0
      left_inv := fun v ↦ Subsingleton.elim v₀ v
      right_inv := fun
        | .inl i => congrArg Sum.inl (Subsingleton.elim 0 i)
        | .inr ⟨_, k⟩ => k.elim0
      map_rel_iff' := fun {a b} ↦ by
        rw [Subsingleton.elim a b]
        simp }⟩⟩
  · let e₂ : V ≃ Fin 2 := Fintype.equivFinOfCardEq h2
    have hval1 : ∀ {z : V}, e₂ z ≠ 0 → e₂ z = 1 := fun {z} hz ↦ Fin.ext (by
      have := (e₂ z).isLt
      have : (e₂ z).val ≠ 0 := fun h ↦ hz (Fin.ext h)
      omega)
    have hadj01 : G.Adj (e₂.symm 0) (e₂.symm 1) := by
      have hreach01 : G.Reachable (e₂.symm 0) (e₂.symm 1) :=
        hG.isTree.connected.preconnected (e₂.symm 0) (e₂.symm 1)
      have hstep : ∀ {u w : V}, G.Walk u w → u ≠ w → ∃ x : V, G.Adj u x := by
        intro u w p hne
        cases p with
        | nil => exact absurd rfl hne
        | cons hx _ => exact ⟨_, hx⟩
      obtain ⟨x, hx⟩ := hstep hreach01.some fun h ↦ by
        have : (0 : Fin 2) = 1 := e₂.symm.injective h
        omega
      have hne0 : e₂ x ≠ 0 := fun h ↦
        G.ne_of_adj hx (e₂.injective (by simpa using h.symm))
      have hxeq : x = e₂.symm 1 := e₂.injective (by simp [hval1 hne0])
      rwa [← hxeq]
    refine ⟨1, fun _ ↦ 1, ⟨{
      toFun := fun v ↦ if e₂ v = 0 then .inl 0 else .inr ⟨0, ⟨0, Nat.one_pos⟩⟩
      invFun := fun | .inl _ => e₂.symm 0 | .inr _ => e₂.symm 1
      left_inv := fun v ↦ by
        by_cases h0 : e₂ v = 0
        · simp only [h0, ↓reduceIte]; exact e₂.injective (by simp [h0])
        · simp only [h0, ↓reduceIte]; exact e₂.injective (by simp [hval1 h0])
      right_inv := fun
        | .inl i => by simp [Subsingleton.elim i 0]
        | .inr ⟨i, k⟩ => by simp [Subsingleton.elim i 0, Subsingleton.elim k ⟨0, Nat.one_pos⟩]
      map_rel_iff' := fun {a b} ↦ by
        by_cases ha : e₂ a = 0 <;> by_cases hb : e₂ b = 0
        · obtain rfl : a = b := e₂.injective (ha.trans hb.symm); simp
        · obtain rfl : a = e₂.symm 0 := e₂.injective (by simp [ha])
          obtain rfl : b = e₂.symm 1 := e₂.injective (by simp [hval1 hb])
          simp [hadj01]
        · obtain rfl : b = e₂.symm 0 := e₂.injective (by simp [hb])
          obtain rfl : a = e₂.symm 1 := e₂.injective (by simp [hval1 ha])
          simp [hadj01.symm]
        · obtain rfl : a = b := e₂.injective ((hval1 ha).trans (hval1 hb).symm); simp }⟩⟩

private lemma exists_iso_catGraph_of_isCaterpillar {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsCaterpillar) :
    ∃ (r : ℕ) (p : Fin r → ℕ), Nonempty (G ≃g catGraph p) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_cases hcard3 : 3 ≤ Fintype.card V
  · let spine : Set V := {v | (G.neighborSet v).Nontrivial}
    have hnonleaf_adj : ∀ {v w : V}, G.Adj v w → ¬ (G.neighborSet w).Nontrivial →
        (G.neighborSet v).Nontrivial := by
      intro v w hvw hw
      rw [Set.not_nontrivial_iff] at hw
      by_contra hv
      rw [Set.not_nontrivial_iff] at hv
      have hall : ∀ x : V, x = v ∨ x = w := by
        intro x
        obtain ⟨p⟩ := hG.isTree.connected.preconnected v x
        suffices ∀ {a b : V} (q : G.Walk a b), a ∈ ({v, w} : Set V) → b ∈ ({v, w} : Set V) from
          this p (Or.inl rfl)
        intro a b q ha
        induction q with
        | nil => exact ha
        | @cons _ _ _ hab _ ih =>
          refine ih ?_
          rcases ha with rfl | rfl
          · exact Or.inr (hv hab hvw)
          · exact Or.inl (hw hab hvw.symm)
      have hcard_le : Fintype.card V ≤ 2 := by
        calc Fintype.card V ≤ ({v, w} : Finset V).card :=
              Finset.card_le_card fun x _ ↦ by
                rcases hall x with rfl | rfl <;> simp
          _ ≤ 2 := Finset.card_le_two
      omega
    have hex_spine : spine.Nonempty := by
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v, w, hvw⟩ := exists_pair_ne V
      obtain ⟨p⟩ := hG.isTree.connected.preconnected v w
      cases p with
      | nil => exact absurd rfl hvw
      | @cons _ u _ hvu _ =>
        by_cases hu : (G.neighborSet u).Nontrivial
        · exact ⟨u, hu⟩
        · exact ⟨v, hnonleaf_adj hvu hu⟩
    have : Nonempty spine := hex_spine.to_subtype
    have hpre : (G.induce spine).Preconnected :=
      hG.isTree.connected.preconnected.induce_of_degree_eq_one fun v hv ↦ by
        simpa [spine, Set.not_nontrivial_iff] using hv
    have hspine_tree : (G.induce spine).IsTree :=
      ⟨⟨hpre⟩, hG.isTree.isAcyclic.induce spine⟩
    have hspine_deg : ∀ v : spine, (G.induce spine).degree v ≤ 2 := fun v ↦ by
      by_contra hgt
      push Not at hgt
      obtain ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp
        (by simpa [card_neighborFinset_eq_degree] using hgt :
          2 < ((G.induce spine).neighborFinset v).card)
      rw [mem_neighborFinset] at hu₁ hu₂ hu₃
      have h := ((isCaterpillarForest_iff G).mp hG.isCaterpillarForest).2
        v.1 u₁.1 u₂.1 u₃.1 hu₁ hu₂ hu₃ u₁.2 u₂.2 u₃.2
      exact h.elim (h12 ∘ Subtype.ext) fun h' ↦ h'.elim (h13 ∘ Subtype.ext) (h23 ∘ Subtype.ext)
    obtain ⟨φ⟩ := hspine_tree.nonempty_iso_pathGraph_of_degree_le_two hspine_deg
    let r : ℕ := Fintype.card spine
    let L : Fin r → Type _ := fun i ↦ {w : V // G.Adj (φ.symm i).1 w ∧ w ∉ spine}
    let p : Fin r → ℕ := fun i ↦ Fintype.card (L i)
    let ψ : ∀ i : Fin r, L i ≃ Fin (p i) := fun i ↦ Fintype.equivFin (L i)
    let F : Fin r ⊕ (Σ i : Fin r, Fin (p i)) → V
      | .inl i => (φ.symm i).1
      | .inr ⟨i, k⟩ => ((ψ i).symm k).1
    have hw_uniq : ∀ {w : V}, w ∉ spine → ∃! u : V, G.Adj w u := fun {w} hw ↦ by
      have hsub : (G.neighborSet w).Subsingleton := Set.not_nontrivial_iff.mp hw
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u, hu⟩ := exists_ne w
      obtain ⟨p⟩ := hG.isTree.connected.preconnected w u
      cases p with
      | nil => exact absurd rfl hu
      | @cons _ x _ hwx _ => exact ⟨x, hwx, fun y hy ↦ hsub hy hwx⟩
    have hinj : Function.Injective F := by
      rintro (i₁ | ⟨i₁, k₁⟩) (i₂ | ⟨i₂, k₂⟩) heq
      · exact congrArg Sum.inl (φ.symm.injective (Subtype.ext heq))
      · dsimp only [F] at heq
        exact False.elim (((ψ i₂).symm k₂).2.2 (heq ▸ (φ.symm i₁).2))
      · dsimp only [F] at heq
        exact False.elim (((ψ i₁).symm k₁).2.2 (heq.symm ▸ (φ.symm i₂).2))
      · dsimp only [F] at heq
        have h1 := ((ψ i₁).symm k₁).2
        have h2 := ((ψ i₂).symm k₂).2
        obtain ⟨_, _, huniq⟩ := hw_uniq h1.2
        have hadj1 : G.Adj ((ψ i₁).symm k₁).1 (φ.symm i₁).1 := h1.1.symm
        have hadj2 : G.Adj ((ψ i₁).symm k₁).1 (φ.symm i₂).1 := by
          rw [heq]; exact h2.1.symm
        have hsp : (φ.symm i₁).1 = (φ.symm i₂).1 :=
          (huniq _ hadj1).trans (huniq _ hadj2).symm
        obtain rfl : i₁ = i₂ := φ.symm.injective (Subtype.ext hsp)
        obtain rfl : k₁ = k₂ := (ψ i₁).symm.injective (Subtype.ext heq)
        rfl
    have hsurj : Function.Surjective F := fun w ↦ by
      by_cases hw : w ∈ spine
      · exact ⟨.inl (φ ⟨w, hw⟩), by simp [F]⟩
      · obtain ⟨u, hwu, _⟩ := hw_uniq hw
        have hu : u ∈ spine := hnonleaf_adj hwu.symm hw
        let i : Fin r := φ ⟨u, hu⟩
        have hφi : (φ.symm i).1 = u := congrArg Subtype.val (φ.symm_apply_apply ⟨u, hu⟩)
        have hmem : G.Adj (φ.symm i).1 w ∧ w ∉ spine := ⟨hφi ▸ hwu.symm, hw⟩
        exact ⟨.inr ⟨i, ψ i ⟨w, hmem⟩⟩, by simp [F]⟩
    refine ⟨r, p, ⟨({ toEquiv := Equiv.ofBijective F ⟨hinj, hsurj⟩, map_rel_iff' := ?_ } :
      catGraph p ≃g G).symm⟩⟩
    intro x y
    change G.Adj (F x) (F y) ↔ (catGraph p).Adj x y
    rcases x with i | ⟨i, k⟩ <;> rcases y with j | ⟨j, l⟩
    · exact φ.symm.map_adj_iff
    · simp only [F, catGraph_adj_inl_inr]
      have hw := ((ψ j).symm l).2
      obtain ⟨_, _, huniq⟩ := hw_uniq hw.2
      exact ⟨fun hadj ↦ φ.symm.injective (Subtype.ext ((huniq _ hadj.symm).trans
        (huniq _ hw.1.symm).symm)), fun h ↦ h ▸ hw.1⟩
    · simp only [F, catGraph_adj_inr_inl]
      have hw := ((ψ i).symm k).2
      obtain ⟨_, _, huniq⟩ := hw_uniq hw.2
      exact ⟨fun hadj ↦ φ.symm.injective (Subtype.ext ((huniq _ hw.1.symm).trans
        (huniq _ hadj).symm)), fun h ↦ h ▸ hw.1.symm⟩
    · simp only [F, catGraph_adj_inr_inr, iff_false]
      intro hadj
      have h1 := ((ψ i).symm k).2
      have h2 := ((ψ j).symm l).2
      exact h2.2 (hnonleaf_adj hadj.symm h1.2)
  · exact exists_iso_catGraph_of_card_le_two hG (by omega)

end CaterpillarParameterization

/-! ### Spine reversal, endpoint leaf peeling, and degree-at-most-5 labeling -/

section BoundedDegreeCaterpillars

private def catRevIso {r : ℕ} (p : Fin r → ℕ) :
    catGraph (p ∘ Fin.rev) ≃g catGraph p where
  toFun
    | .inl i => .inl i.rev
    | .inr ⟨i, k⟩ => .inr ⟨i.rev, k⟩
  invFun
    | .inl i => .inl i.rev
    | .inr ⟨i, k⟩ => .inr ⟨i.rev, Fin.cast (by simp) k⟩
  left_inv
    | .inl i => by simp
    | .inr ⟨i, k⟩ => by
      refine congrArg Sum.inr (Sigma.ext (Fin.rev_rev i) ?_)
      exact (Fin.heq_ext_iff (by simp)).mpr rfl
  right_inv
    | .inl i => by simp
    | .inr ⟨i, k⟩ => by
      refine congrArg Sum.inr (Sigma.ext (Fin.rev_rev i) ?_)
      exact (Fin.heq_ext_iff (by simp)).mpr rfl
  map_rel_iff' {u v} := by
    rcases u with i | ⟨i, k⟩ <;> rcases v with j | ⟨j, l⟩
    · change (pathGraph r).Adj i.rev j.rev ↔ (pathGraph r).Adj i j
      rw [pathGraph_adj, pathGraph_adj, Fin.val_rev, Fin.val_rev]
      have := i.isLt
      have := j.isLt
      omega
    · simp [Fin.rev_inj]
    · simp [Fin.rev_inj]
    · simp

private def catPeelLeftSeq {r : ℕ} (p : Fin (r + 1) → ℕ) : Fin (r + 2) → ℕ :=
  Fin.cases 0 (fun j ↦ if j = 0 then p 0 - 1 else p j)

@[simp]
private lemma catPeelLeftSeq_zero {r : ℕ} (p : Fin (r + 1) → ℕ) :
    catPeelLeftSeq p 0 = 0 := by rfl

@[simp]
private lemma catPeelLeftSeq_succ {r : ℕ} (p : Fin (r + 1) → ℕ) (j : Fin (r + 1)) :
    catPeelLeftSeq p j.succ = if j = 0 then p 0 - 1 else p j := by rfl

private def catPeelLeftMap {r : ℕ} (p : Fin (r + 1) → ℕ) (h0 : 1 ≤ p 0) :
    Fin (r + 2) ⊕ (Σ i : Fin (r + 2), Fin (catPeelLeftSeq p i)) →
      Fin (r + 1) ⊕ (Σ j : Fin (r + 1), Fin (p j))
  | .inl i => Fin.cases (.inr ⟨0, ⟨p 0 - 1, by omega⟩⟩) (fun j ↦ .inl j) i
  | .inr ⟨i, k⟩ =>
    Fin.cases (fun k₀ : Fin (catPeelLeftSeq p 0) ↦ k₀.elim0)
      (fun (j : Fin (r + 1)) (kj : Fin (catPeelLeftSeq p j.succ)) ↦
        if hj : j = 0 then
          .inr ⟨0, ⟨kj.val, by
            have hkj := kj.isLt
            simp only [catPeelLeftSeq_succ, hj, ↓reduceIte] at hkj
            omega⟩⟩
        else
          .inr ⟨j, Fin.cast (by simp [catPeelLeftSeq_succ, hj]) kj⟩)
      i k

private lemma catPeelLeftMap_inr_succ {r : ℕ} (p : Fin (r + 1) → ℕ) (h0 : 1 ≤ p 0)
    (j : Fin (r + 1)) (k : Fin (catPeelLeftSeq p j.succ)) :
    ∃ x : Σ m : Fin (r + 1), Fin (p m),
      catPeelLeftMap p h0 (.inr ⟨j.succ, k⟩) = .inr x ∧ x.1 = j ∧ x.2.val = k.val := by
  by_cases hj : j = 0
  · subst hj
    exact ⟨⟨0, _⟩, rfl, rfl, rfl⟩
  · refine ⟨⟨j, Fin.cast (by simp [catPeelLeftSeq_succ, hj]) k⟩, ?_, rfl, rfl⟩
    simp [catPeelLeftMap, hj]

private lemma catPeelLeftMap_inl_ne_inr {r : ℕ} {p : Fin (r + 1) → ℕ} (h0 : 1 ≤ p 0)
    (i₁ i₂ : Fin (r + 2)) (k₂ : Fin (catPeelLeftSeq p i₂)) :
    catPeelLeftMap p h0 (.inl i₁) ≠ catPeelLeftMap p h0 (.inr ⟨i₂, k₂⟩) := by
  intro heq
  revert heq k₂
  refine Fin.cases ?_ (fun j₁ ↦ ?_) i₁ <;>
    refine Fin.cases (fun k₂ ↦ k₂.elim0) (fun j₂ k₂ heq ↦ ?_) i₂
  · obtain ⟨⟨ym, yk⟩, hy, hyj, hyk⟩ := catPeelLeftMap_inr_succ p h0 j₂ k₂
    rw [hy] at heq
    simp only [catPeelLeftMap, Fin.cases_zero, Sum.inr.injEq] at heq
    dsimp only at hyj hyk
    obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.mp heq
    obtain rfl : j₂ = 0 := hyj.symm
    have hk₂ := k₂.isLt
    simp only [catPeelLeftSeq_succ, ↓reduceIte] at hk₂
    have hval : p 0 - 1 = yk.val := congrArg Fin.val (eq_of_heq hh)
    omega
  · obtain ⟨_, hy, _, _⟩ := catPeelLeftMap_inr_succ p h0 j₂ k₂
    rw [hy] at heq
    simp [catPeelLeftMap] at heq

private lemma catPeelLeftMap_injective {r : ℕ} (p : Fin (r + 1) → ℕ) (h0 : 1 ≤ p 0) :
    Function.Injective (catPeelLeftMap p h0) := by
  rintro (i₁ | ⟨i₁, k₁⟩) (i₂ | ⟨i₂, k₂⟩) heq
  · revert heq
    refine Fin.cases ?_ (fun j₁ ↦ ?_) i₁ <;> refine Fin.cases ?_ (fun j₂ ↦ ?_) i₂
    · intro _; rfl
    · intro h; simp [catPeelLeftMap] at h
    · intro h; simp [catPeelLeftMap] at h
    · intro h
      simp only [catPeelLeftMap, Fin.cases_succ, Sum.inl.injEq] at h
      exact congrArg Sum.inl (congrArg Fin.succ h)
  · exact False.elim (catPeelLeftMap_inl_ne_inr h0 i₁ i₂ k₂ heq)
  · exact False.elim (catPeelLeftMap_inl_ne_inr h0 i₂ i₁ k₁ heq.symm)
  · revert heq k₁ k₂
    refine Fin.cases (fun k₁ ↦ k₁.elim0) (fun j₁ k₁ ↦ ?_) i₁
    refine Fin.cases (fun k₂ ↦ k₂.elim0) (fun j₂ k₂ heq ↦ ?_) i₂
    obtain ⟨x, hx, hxj, hxk⟩ := catPeelLeftMap_inr_succ p h0 j₁ k₁
    obtain ⟨y, hy, hyj, hyk⟩ := catPeelLeftMap_inr_succ p h0 j₂ k₂
    rw [hx, hy, Sum.inr.injEq] at heq
    subst heq
    obtain rfl : j₁ = j₂ := hxj.symm.trans hyj
    obtain rfl : k₁ = k₂ := Fin.ext (hxk.symm.trans hyk)
    rfl

private lemma catPeelLeftMap_adj_inl_inr {r : ℕ} {p : Fin (r + 1) → ℕ} (h0 : 1 ≤ p 0)
    (i₁ i₂ : Fin (r + 2)) (k₂ : Fin (catPeelLeftSeq p i₂)) :
    (catGraph p).Adj (catPeelLeftMap p h0 (.inl i₁))
        (catPeelLeftMap p h0 (.inr ⟨i₂, k₂⟩)) ↔
      (catGraph (catPeelLeftSeq p)).Adj (.inl i₁) (.inr ⟨i₂, k₂⟩) := by
  revert k₂
  refine Fin.cases (fun k₂ ↦ k₂.elim0) (fun j₂ k₂ ↦ ?_) i₂
  obtain ⟨y, hy, rfl, _⟩ := catPeelLeftMap_inr_succ p h0 j₂ k₂
  rw [hy]
  refine Fin.cases ?_ (fun j₁ ↦ ?_) i₁
  · simp [catPeelLeftMap, (Fin.succ_ne_zero y.1).symm]
  · simp [catPeelLeftMap, Fin.succ_inj]

private noncomputable def catPeelLeftIso {r : ℕ} (p : Fin (r + 1) → ℕ) (h0 : 1 ≤ p 0) :
    catGraph (catPeelLeftSeq p) ≃g catGraph p := by
  have hcard :
      Fintype.card (Fin (r + 2) ⊕ (Σ i : Fin (r + 2), Fin (catPeelLeftSeq p i))) =
        Fintype.card (Fin (r + 1) ⊕ (Σ j : Fin (r + 1), Fin (p j))) := by
    rw [card_catGraph_vertex, card_catGraph_vertex, Fin.sum_univ_succ]
    simp only [catPeelLeftSeq_zero, catPeelLeftSeq_succ, zero_add]
    rw [Fin.sum_univ_succ (f := fun j : Fin (r + 1) ↦ if j = 0 then p 0 - 1 else p j),
      Fin.sum_univ_succ (f := p)]
    have hrest : (∑ i : Fin r, if i.succ = 0 then p 0 - 1 else p i.succ) =
        ∑ i : Fin r, p i.succ :=
      Finset.sum_congr rfl fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ (Fin.succ_ne_zero i h).elim
    simp only [↓reduceIte, hrest]
    omega
  have hbij : Function.Bijective (catPeelLeftMap p h0) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨catPeelLeftMap_injective p h0, hcard⟩
  refine { toEquiv := Equiv.ofBijective (catPeelLeftMap p h0) hbij, map_rel_iff' := ?_ }
  intro u v
  change (catGraph p).Adj (catPeelLeftMap p h0 u) (catPeelLeftMap p h0 v) ↔
    (catGraph (catPeelLeftSeq p)).Adj u v
  rcases u with i₁ | ⟨i₁, k₁⟩ <;> rcases v with i₂ | ⟨i₂, k₂⟩
  · refine Fin.cases ?_ (fun j₁ ↦ ?_) i₁ <;> refine Fin.cases ?_ (fun j₂ ↦ ?_) i₂
    · simp [catPeelLeftMap]
    · simp only [catPeelLeftMap, Fin.cases_zero, Fin.cases_succ, catGraph_adj_inr_inl,
        catGraph_adj_inl_inl, pathGraph_adj, Fin.val_zero, Fin.val_succ, Fin.ext_iff]
      omega
    · simp only [catPeelLeftMap, Fin.cases_zero, Fin.cases_succ, catGraph_adj_inl_inr,
        catGraph_adj_inl_inl, pathGraph_adj, Fin.val_zero, Fin.val_succ, Fin.ext_iff]
      omega
    · simp only [catPeelLeftMap, Fin.cases_succ, catGraph_adj_inl_inl, pathGraph_adj,
        Fin.val_succ]
      omega
  · exact catPeelLeftMap_adj_inl_inr h0 i₁ i₂ k₂
  · simpa only [SimpleGraph.adj_comm] using catPeelLeftMap_adj_inl_inr h0 i₂ i₁ k₁
  · revert k₁ k₂
    refine Fin.cases (fun k₁ ↦ k₁.elim0) (fun j₁ k₁ ↦ ?_) i₁
    refine Fin.cases (fun k₂ ↦ k₂.elim0) (fun j₂ k₂ ↦ ?_) i₂
    obtain ⟨_, hx, _, _⟩ := catPeelLeftMap_inr_succ p h0 j₁ k₁
    obtain ⟨_, hy, _, _⟩ := catPeelLeftMap_inr_succ p h0 j₂ k₂
    rw [hx, hy]
    simp

private def catSpineOffset (m c : ℕ) : ℕ :=
  if c = 0 then 0
  else if c = 1 then
    if m % 3 ≠ 0 then 0 else 1
  else
    if m % 3 ≠ 0 ∧ m % 5 ≠ 0 then 0
    else if (m + 2) % 3 ≠ 0 ∧ (m + 2) % 5 ≠ 0 then 1
    else 2

private lemma catSpineOffset_le (m c : ℕ) : catSpineOffset m c ≤ c := by
  dsimp only [catSpineOffset]; split_ifs <;> omega

private lemma catSpineOffset_le_two (m c : ℕ) : catSpineOffset m c ≤ 2 := by
  dsimp only [catSpineOffset]; split_ifs <;> omega

private lemma catSpineOffset_mod_three (m : ℕ) {c : ℕ} (hc : 1 ≤ c) :
    (m + 2 * catSpineOffset m c) % 3 ≠ 0 := by
  dsimp only [catSpineOffset]; split_ifs <;> omega

private lemma catSpineOffset_mod_five (m : ℕ) {c : ℕ} (hc : 2 ≤ c) :
    (m + 2 * catSpineOffset m c) % 5 ≠ 0 := by
  dsimp only [catSpineOffset]; split_ifs <;> omega

private lemma nat_coprime_add_two_mul_of_odd {x d : ℕ} (hx : Odd x)
    (hd1 : 1 ≤ d) (hd6 : d ≤ 6)
    (h3 : 3 ∣ d → x % 3 ≠ 0 ∨ (x + 2 * d) % 3 ≠ 0)
    (h5 : 5 ∣ d → x % 5 ≠ 0 ∨ (x + 2 * d) % 5 ≠ 0) :
    Nat.Coprime x (x + 2 * d) := by
  by_contra hnc
  rw [Nat.Coprime] at hnc
  let g := Nat.gcd x (x + 2 * d)
  have hp : g.minFac.Prime := Nat.minFac_prime hnc
  have hx_dvd : g.minFac ∣ x := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left _ _)
  have hy_dvd : g.minFac ∣ x + 2 * d := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right _ _)
  have h2d : g.minFac ∣ 2 * d := (Nat.dvd_add_right hx_dvd).mp hy_dvd
  have hp2 : g.minFac ≠ 2 := fun h2 ↦ by
    rw [h2] at hx_dvd; rcases hx with ⟨k, rfl⟩; rcases hx_dvd with ⟨q, hq⟩; omega
  have hp_ge3 : 3 ≤ g.minFac := by have := hp.two_le; omega
  have hd_dvd : g.minFac ∣ d := (hp.dvd_mul.mp h2d).resolve_left fun hd2 ↦ by
    have := Nat.le_of_dvd (by omega) hd2; omega
  have hp_le6 : g.minFac ≤ 6 := (Nat.le_of_dvd hd1 hd_dvd).trans hd6
  have hp4 : g.minFac ≠ 4 := fun h4 ↦ absurd (h4 ▸ hp) (by decide)
  have hp6 : g.minFac ≠ 6 := fun h6 ↦ absurd (h6 ▸ hp) (by decide)
  rcases (by omega : g.minFac = 3 ∨ g.minFac = 5) with hp3 | hp5
  · rw [hp3] at hx_dvd hy_dvd hd_dvd
    rcases h3 hd_dvd with h | h <;> [rcases hx_dvd with ⟨q, hq⟩; rcases hy_dvd with ⟨q, hq⟩] <;>
      omega
  · rw [hp5] at hx_dvd hy_dvd hd_dvd
    rcases h5 hd_dvd with h | h <;> [rcases hx_dvd with ⟨q, hq⟩; rcases hy_dvd with ⟨q, hq⟩] <;>
      omega

private def catBlockStart {n : ℕ} (q : Fin n → ℕ) (i : Fin n) : ℕ :=
  ∑ j ∈ Finset.Iio i, (1 + q j)

private lemma catBlockStart_succ {s : ℕ} (q : Fin (s + 1) → ℕ) (i : Fin s) :
    catBlockStart q i.succ = catBlockStart q i.castSucc + (1 + q i.castSucc) := by
  dsimp only [catBlockStart]
  have hset : Finset.Iio i.succ = insert i.castSucc (Finset.Iio i.castSucc) := by
    ext j
    simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, Fin.val_succ,
      Fin.val_castSucc]
    omega
  rw [hset, Finset.sum_insert (by simp), add_comm]

private lemma catBlockStart_add_le {n : ℕ} (q : Fin n → ℕ) {i₁ i₂ : Fin n} (h : i₁ < i₂) :
    catBlockStart q i₁ + (1 + q i₁) ≤ catBlockStart q i₂ := by
  dsimp only [catBlockStart]
  have hle : ∑ j ∈ insert i₁ (Finset.Iio i₁), (1 + q j) ≤ ∑ j ∈ Finset.Iio i₂, (1 + q j) := by
    refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact Finset.mem_Iio.mpr h
    · exact Finset.mem_Iio.mpr ((Finset.mem_Iio.mp hj').trans h)
  rw [Finset.sum_insert (by simp)] at hle
  omega

private lemma catBlockStart_add_le_sum {n : ℕ} (q : Fin n → ℕ) (i : Fin n) :
    catBlockStart q i + (1 + q i) ≤ n + ∑ j : Fin n, q j := by
  dsimp only [catBlockStart]
  have hle : ∑ j ∈ insert i (Finset.Iio i), (1 + q j) ≤ ∑ j : Fin n, (1 + q j) :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have huniv : ∑ j : Fin n, (1 + q j) = n + ∑ j : Fin n, q j := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  rw [Finset.sum_insert (by simp), huniv] at hle
  omega

private def catVertexRank {n : ℕ} (q : Fin n → ℕ) :
    Fin n ⊕ (Σ i : Fin n, Fin (q i)) → ℕ
  | .inl i =>
    let M := catBlockStart q i
    M + catSpineOffset (2 * M + 1) (q i)
  | .inr ⟨i, k⟩ =>
    let M := catBlockStart q i
    let t₀ := catSpineOffset (2 * M + 1) (q i)
    M + if k.val < t₀ then k.val else k.val + 1

private lemma catVertexRank_spine_coprime {s : ℕ} {q : Fin (s + 2) → ℕ}
    (hq : ∀ i, q i ≤ 3) (k : Fin (s + 1)) :
    Nat.Coprime (2 * catVertexRank q (.inl k.castSucc) + 1)
      (2 * catVertexRank q (.inl k.succ) + 1) := by
  let M₁ := catBlockStart q k.castSucc; let m₁ := 2 * M₁ + 1; let c₁ := q k.castSucc
  let t₁ := catSpineOffset m₁ c₁
  let M₂ := catBlockStart q k.succ; let m₂ := 2 * M₂ + 1; let c₂ := q k.succ
  let t₂ := catSpineOffset m₂ c₂
  have hM₂ : M₂ = M₁ + (1 + c₁) := catBlockStart_succ q k
  have hc₁ : c₁ ≤ 3 := hq k.castSucc; have hc₂ : c₂ ≤ 3 := hq k.succ
  have ht₁ : t₁ ≤ c₁ := catSpineOffset_le m₁ c₁
  have ht₂_2 : t₂ ≤ 2 := catSpineOffset_le_two m₂ c₂
  have ht₂_c : t₂ ≤ c₂ := catSpineOffset_le m₂ c₂
  let d := 1 + c₁ + t₂ - t₁
  have hx_eq : 2 * catVertexRank q (.inl k.castSucc) + 1 = m₁ + 2 * t₁ := by
    change 2 * (M₁ + t₁) + 1 = m₁ + 2 * t₁; dsimp only [m₁]; omega
  have hy_eq : 2 * catVertexRank q (.inl k.succ) + 1 = (m₁ + 2 * t₁) + 2 * d := by
    change 2 * (M₂ + t₂) + 1 = (m₁ + 2 * t₁) + 2 * d; dsimp only [m₁, d]; omega
  rw [hx_eq, hy_eq]
  refine nat_coprime_add_two_mul_of_odd ⟨M₁ + t₁, by dsimp only [m₁]; omega⟩
    (by omega) (by omega) ?_ ?_
  · intro hd3
    by_cases hc₁0 : 1 ≤ c₁
    · exact Or.inl (catSpineOffset_mod_three m₁ hc₁0)
    · by_cases hc₂0 : 1 ≤ c₂
      · right; rw [show (m₁ + 2 * t₁) + 2 * d = m₂ + 2 * t₂ by dsimp only [m₁, m₂, d]; omega]
        exact catSpineOffset_mod_three m₂ hc₂0
      · have : t₁ = 0 := by omega
        have : t₂ = 0 := by omega
        have : d = 1 := by omega
        rcases hd3 with ⟨q3, hq3⟩; omega
  · intro hd5
    by_cases hc₁2 : 2 ≤ c₁
    · exact Or.inl (catSpineOffset_mod_five m₁ hc₁2)
    · by_cases hc₂2 : 2 ≤ c₂
      · right; rw [show (m₁ + 2 * t₁) + 2 * d = m₂ + 2 * t₂ by dsimp only [m₁, m₂, d]; omega]
        exact catSpineOffset_mod_five m₂ hc₂2
      · have : d ≤ 3 := by omega
        rcases hd5 with ⟨q5, hq5⟩; omega

private lemma catVertexRank_leaf_coprime {s : ℕ} {q : Fin (s + 2) → ℕ}
    (hq : ∀ i, q i ≤ 3) (i : Fin (s + 2)) (k : Fin (q i)) :
    Nat.Coprime (2 * catVertexRank q (.inl i) + 1)
      (2 * catVertexRank q (.inr ⟨i, k⟩) + 1) := by
  let M := catBlockStart q i; let m := 2 * M + 1; let c := q i
  let t₀ := catSpineOffset m c; let t := if k.val < t₀ then k.val else k.val + 1
  have hc : c ≤ 3 := hq i; have hk : k.val < c := k.isLt
  have ht₀_2 : t₀ ≤ 2 := catSpineOffset_le_two m c
  have ht_c : t ≤ c := by dsimp only [t]; split_ifs <;> omega
  have hne : t ≠ t₀ := by dsimp only [t]; split_ifs <;> omega
  have hx_eq : 2 * catVertexRank q (.inl i) + 1 = m + 2 * t₀ := by
    change 2 * (M + t₀) + 1 = m + 2 * t₀; dsimp only [m]; omega
  have hy_eq : 2 * catVertexRank q (.inr ⟨i, k⟩) + 1 = m + 2 * t := by
    change 2 * (M + t) + 1 = m + 2 * t; dsimp only [m]; omega
  rw [hx_eq, hy_eq]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let d := t₀ - t
    rw [show m + 2 * t₀ = (m + 2 * t) + 2 * d by dsimp only [m, d]; omega]
    exact (nat_coprime_add_two_mul_of_odd ⟨M + t, by dsimp only [m]; omega⟩ (by omega) (by omega)
      (fun ⟨q3, hq3⟩ ↦ by omega) (fun ⟨q5, hq5⟩ ↦ by omega)).symm
  · let d := t - t₀
    rw [show m + 2 * t = (m + 2 * t₀) + 2 * d by dsimp only [m, d]; omega]
    refine nat_coprime_add_two_mul_of_odd ⟨M + t₀, by dsimp only [m]; omega⟩
      (by omega) (by omega) ?_ (fun ⟨q5, hq5⟩ ↦ by omega)
    intro _; exact Or.inl (catSpineOffset_mod_three m (by omega))

private lemma isOddPrime_catGraph_of_le_three {s : ℕ} {q : Fin (s + 2) → ℕ}
    (hq : ∀ i, q i ≤ 3) : (catGraph q).IsOddPrime := by
  refine isOddPrime_of_index (catVertexRank q) ?_ ?_ ?_
  · have hbounds : ∀ u : Fin (s + 2) ⊕ (Σ i : Fin (s + 2), Fin (q i)),
        catBlockStart q (Sum.elim id Sigma.fst u) ≤ catVertexRank q u ∧
          catVertexRank q u <
            catBlockStart q (Sum.elim id Sigma.fst u) +
              (1 + q (Sum.elim id Sigma.fst u)) := by
      rintro (i | ⟨i, k⟩)
      · dsimp only [Sum.elim_inl, id_eq, catVertexRank]
        have := catSpineOffset_le (2 * catBlockStart q i + 1) (q i); omega
      · dsimp only [Sum.elim_inr, catVertexRank]
        have := k.isLt; split_ifs <;> omega
    intro u v heq
    have hu := hbounds u; have hv := hbounds v
    have hi : Sum.elim id Sigma.fst u = Sum.elim id Sigma.fst v := by
      rcases lt_trichotomy (Sum.elim id Sigma.fst u) (Sum.elim id Sigma.fst v) with
        hlt | heqi | hgt
      · have := catBlockStart_add_le q hlt; omega
      · exact heqi
      · have := catBlockStart_add_le q hgt; omega
    rcases u with i₁ | ⟨i₁, k₁⟩ <;> rcases v with i₂ | ⟨i₂, k₂⟩
    · exact congrArg Sum.inl hi
    · obtain rfl : i₁ = i₂ := hi; dsimp only [catVertexRank] at heq; split_ifs at heq <;> omega
    · obtain rfl : i₁ = i₂ := hi; dsimp only [catVertexRank] at heq; split_ifs at heq <;> omega
    · obtain rfl : i₁ = i₂ := hi; dsimp only [catVertexRank] at heq
      congr 2; exact Fin.ext (by split_ifs at heq <;> omega)
  · intro u
    rw [card_catGraph_vertex]
    rcases u with i | ⟨i, k⟩
    · dsimp only [catVertexRank]
      have := catSpineOffset_le (2 * catBlockStart q i + 1) (q i)
      have := catBlockStart_add_le_sum q i; omega
    · dsimp only [catVertexRank]
      have := k.isLt; have := catBlockStart_add_le_sum q i; split_ifs <;> omega
  · rintro (i | ⟨i, k⟩) (j | ⟨j, l⟩) hadj
    · rw [catGraph_adj_inl_inl, pathGraph_adj] at hadj
      rcases hadj with hij | hji
      · let m : Fin (s + 1) := ⟨i.val, by have := j.isLt; omega⟩
        rw [show i = m.castSucc from Fin.ext rfl, show j = m.succ from Fin.ext hij.symm]
        exact catVertexRank_spine_coprime hq m
      · let m : Fin (s + 1) := ⟨j.val, by have := i.isLt; omega⟩
        rw [show j = m.castSucc from Fin.ext rfl, show i = m.succ from Fin.ext hji.symm]
        exact (catVertexRank_spine_coprime hq m).symm
    · rw [catGraph_adj_inl_inr] at hadj; dsimp only at hadj; subst hadj
      exact catVertexRank_leaf_coprime hq i l
    · rw [catGraph_adj_inr_inl] at hadj; dsimp only at hadj; subst hadj
      exact (catVertexRank_leaf_coprime hq i k).symm
    · exact False.elim hadj

private lemma exists_iso_le_three_of_peelLeft {s : ℕ} (p : Fin (s + 2) → ℕ)
    (h0 : p 0 ≤ 4) (hint : ∀ i : Fin (s + 2), 0 < i.val → i.val + 1 < s + 2 → p i ≤ 3) :
    ∃ (s' : ℕ) (p' : Fin (s' + 2) → ℕ),
      p' 0 = 0 ∧
      p' (Fin.last (s' + 1)) = p (Fin.last (s + 1)) ∧
      (∀ i : Fin (s' + 2), 0 < i.val → i.val + 1 < s' + 2 → p' i ≤ 3) ∧
      Nonempty (catGraph p' ≃g catGraph p) := by
  by_cases hp0 : 1 ≤ p 0
  · refine ⟨s + 1, catPeelLeftSeq p, catPeelLeftSeq_zero p, ?_, ?_, ⟨catPeelLeftIso p hp0⟩⟩
    · have hne : (Fin.last (s + 1) : Fin (s + 2)) ≠ 0 := Fin.ext_iff.not.mpr (by simp)
      change catPeelLeftSeq p (Fin.last (s + 1)).succ = p (Fin.last (s + 1))
      simp only [catPeelLeftSeq_succ, hne, ↓reduceIte]
    · intro i hi0 hir
      refine Fin.cases (fun h ↦ by simp at h) (fun j _ hir' ↦ ?_) i hi0 hir
      simp only [catPeelLeftSeq_succ]
      by_cases hj : j = 0
      · subst hj; simp; omega
      · simp only [hj, ↓reduceIte]
        have hj0 : 0 < j.val := by have : j.val ≠ 0 := fun h ↦ hj (Fin.ext h); omega
        simp only [Fin.val_succ] at hir'; exact hint j hj0 (by omega)
  · refine ⟨s, p, by omega, rfl, hint, ⟨Iso.refl⟩⟩

private lemma isOddPrime_catGraph_of_degree_le_five {r : ℕ} {p : Fin r → ℕ}
    (hdeg : ∀ v, (catGraph p).degree v ≤ 5) :
    (catGraph p).IsOddPrime := by
  match r with
  | 0 =>
    have : IsEmpty (Fin 0 ⊕ (Σ i : Fin 0, Fin (p i))) :=
      ⟨fun | .inl i => i.elim0 | .inr ⟨i, _⟩ => i.elim0⟩
    exact isOddPrime_iff.mpr ⟨isEmptyElim, isOddPrimeLabeling_iff.mpr
      ⟨fun a ↦ isEmptyElim a, fun a ↦ isEmptyElim a, fun a ↦ isEmptyElim a⟩⟩
  | 1 =>
    refine isOddPrime_of_index (fun | .inl _ => 0 | .inr x => x.2.val + 1) ?_ ?_ ?_
    · rintro (i₁ | ⟨i₁, k₁⟩) (i₂ | ⟨i₂, k₂⟩) h
      · exact congrArg Sum.inl (Subsingleton.elim i₁ i₂)
      · dsimp only at h; omega
      · dsimp only at h; omega
      · obtain rfl : i₁ = i₂ := Subsingleton.elim i₁ i₂
        dsimp only at h; exact congrArg Sum.inr (congrArg (Sigma.mk i₁) (Fin.ext (by omega)))
    · intro v
      rw [card_catGraph_vertex, Fin.sum_univ_one]
      rcases v with _ | ⟨i, k⟩
      · dsimp only; omega
      · obtain rfl : i = 0 := Subsingleton.elim i 0; have := k.isLt; dsimp only; omega
    · rintro (i₁ | ⟨i₁, k₁⟩) (i₂ | ⟨i₂, k₂⟩) hadj
      · rw [catGraph_adj_inl_inl, pathGraph_adj] at hadj
        obtain rfl : i₁ = i₂ := Subsingleton.elim i₁ i₂; omega
      · exact Nat.coprime_one_left _
      · exact Nat.coprime_one_right _
      · exact False.elim hadj
  | s + 2 =>
    have hp0 : p 0 ≤ 4 := by
      have h := hdeg (.inl 0)
      rw [degree_catGraph_inl_of_endpoint p (by omega) (Or.inl rfl)] at h; omega
    have hplast : p (Fin.last (s + 1)) ≤ 4 := by
      have h := hdeg (.inl (Fin.last (s + 1)))
      rw [degree_catGraph_inl_of_endpoint p (by omega) (Or.inr (by simp))] at h; omega
    have hpint : ∀ i : Fin (s + 2), 0 < i.val → i.val + 1 < s + 2 → p i ≤ 3 :=
      fun i hi0 hir ↦ by
        have h := hdeg (.inl i)
        rw [degree_catGraph_inl_of_interior p hi0 hir] at h; omega
    obtain ⟨s₁, p₁, hp₁0, hp₁last, hp₁int, ⟨e₁⟩⟩ :=
      exists_iso_le_three_of_peelLeft p hp0 hpint
    let p₁rev : Fin (s₁ + 2) → ℕ := p₁ ∘ Fin.rev
    have hrev0 : p₁rev 0 ≤ 4 := by
      change p₁ (Fin.rev 0) ≤ 4; rw [Fin.rev_zero, hp₁last]; exact hplast
    have hrevlast : p₁rev (Fin.last (s₁ + 1)) = 0 := by
      change p₁ (Fin.rev (Fin.last (s₁ + 1))) = 0; rw [Fin.rev_last]; exact hp₁0
    have hrevint : ∀ i : Fin (s₁ + 2), 0 < i.val → i.val + 1 < s₁ + 2 → p₁rev i ≤ 3 :=
      fun i hi0 hir ↦ hp₁int i.rev (by rw [Fin.val_rev]; omega) (by rw [Fin.val_rev]; omega)
    obtain ⟨s₂, q, hq0, hqlast, hqint, ⟨e₂⟩⟩ :=
      exists_iso_le_three_of_peelLeft p₁rev hrev0 hrevint
    have hq3 : ∀ i : Fin (s₂ + 2), q i ≤ 3 := fun i ↦ by
      by_cases hi0 : i.val = 0
      · rw [show i = 0 from Fin.ext hi0, hq0]; omega
      · by_cases hil : i.val + 1 = s₂ + 2
        · rw [show i = Fin.last (s₂ + 1) from Fin.ext (by dsimp; omega), hqlast, hrevlast]; omega
        · exact hqint i (by omega) (by have := i.isLt; omega)
    exact e₁.isOddPrime_iff.mp ((catRevIso p₁).isOddPrime_iff.mp
      (e₂.isOddPrime_iff.mp (isOddPrime_catGraph_of_le_three hq3)))

/-- Every finite locally finite caterpillar whose vertices all have degree at most `5` is odd
prime. -/
theorem isOddPrime_of_isCaterpillar_of_degree_le_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsCaterpillar)
    (hdeg : ∀ v, G.degree v ≤ 5) : G.IsOddPrime := by
  obtain ⟨_, p, ⟨e⟩⟩ := exists_iso_catGraph_of_isCaterpillar hG
  refine e.isOddPrime_iff.mpr (isOddPrime_catGraph_of_degree_le_five fun v ↦ ?_)
  rw [← e.symm.degree_eq v]
  exact hdeg (e.symm v)

/-- Every finite caterpillar with maximum degree `G.maxDegree ≤ 5` is odd prime. -/
theorem isOddPrime_of_isCaterpillar_of_maxDegree_le_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsCaterpillar)
    (hmax : G.maxDegree ≤ 5) : G.IsOddPrime :=
  isOddPrime_of_isCaterpillar_of_degree_le_five hG fun v ↦ (G.degree_le_maxDegree v).trans hmax

end BoundedDegreeCaterpillars

end Papers.arxiv_2208_08488
