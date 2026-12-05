module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Chudnovsky, Paul Seymour, "Proof of a
   conjecture of Plummer and Zha", arXiv:2201.11505, https://arxiv.org/abs/2201.11505, DOI:
   https://doi.org/10.1002/jgt.22926. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11505.Decomp

import PaperLib.Combinatorics.SimpleGraph.DistanceLayerColoring

/-!
# Three-Colorability of Pentagraphs (`mainthm`)

Formalization of Theorem `mainthm` (Plummer–Zha conjecture: every pentagraph is $3$-colorable)
from Maria Chudnovsky and Paul Seymour, *Proof of a conjecture of Plummer and Zha*
(`arXiv:2201.11505`, `main.tex` lines 80–82 & 141–210), deduced from `IsPentagraph.decomp` for
finite graphs and extended to arbitrary vertex types via De Bruijn–Erdős compactness
(`SimpleGraph.colorable_iff_forall_finite_induce`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2201_11505.IsPentagraph.colorable_three_of_finite`
- `Papers.arxiv_2201_11505.IsPentagraph.colorable_three`
- `Papers.arxiv_2201_11505.IsPentagraph.chromaticNumber_le_three`

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2201_11505

open SimpleGraph

/-! ### 1. Coloring Permutation, Kempe Swap, Parity, and Gluing Helpers -/

section ColoringHelpers

private lemma natCard_induce_lt_of_notMem {V : Type*} [Finite V] {S : Set V} {x : V}
    (hx : x ∉ S) : Nat.card ↥S < Nat.card V := by
  rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
  exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun h ↦ hx (h ▸ Set.mem_univ x))
    Set.finite_univ

private def map_coloring {V α β : Type*} {G : SimpleGraph V} (c : G.Coloring α)
    (e : α ≃ β) : G.Coloring β :=
  Coloring.mk (fun v ↦ e (c v)) fun hadj ↦ e.injective.ne (c.valid hadj)

private lemma exists_equiv_fin3_eq_zero_one {a b : Fin 3} (hab : a ≠ b) :
    ∃ σ : Fin 3 ≃ Fin 3, σ a = 0 ∧ σ b = 1 := by
  let e₁ := Equiv.swap a (0 : Fin 3)
  have hb0 : e₁ b ≠ 0 := by
    intro h
    have heq : e₁ b = e₁ a := h.trans (Equiv.swap_apply_left a 0).symm
    exact hab (e₁.injective heq).symm
  let e₂ := Equiv.swap (e₁ b) (1 : Fin 3)
  refine ⟨e₁.trans e₂, ?_, ?_⟩
  · change e₂ (e₁ a) = 0
    rw [Equiv.swap_apply_left a 0]
    exact Equiv.swap_apply_of_ne_of_ne hb0.symm (by decide)
  · exact Equiv.swap_apply_left (e₁ b) 1

private lemma exists_kempeSwap {V : Type*} {G : SimpleGraph V} (c : G.Coloring (Fin 3))
    {a b : Fin 3} (hab : a ≠ b)
    (C : (G.induce {u : V | c u = a ∨ c u = b}).ConnectedComponent) :
    ∃ c' : G.Coloring (Fin 3),
      (∀ u (hu : c u = a ∨ c u = b), ⟨u, hu⟩ ∈ C.supp →
        c' u = if c u = a then b else a) ∧
      (∀ u, (∀ hu : c u = a ∨ c u = b, ⟨u, hu⟩ ∉ C.supp) → c' u = c u) := by
  classical
  let swap : Fin 3 → Fin 3 := fun x ↦ if x = a then b else if x = b then a else x
  let inC : V → Prop := fun u ↦ ∃ hu : c u = a ∨ c u = b, ⟨u, hu⟩ ∈ C.supp
  let col : V → Fin 3 := fun u ↦ if inC u then swap (c u) else c u
  have hswap_ab : ∀ x, (x = a ∨ x = b) → (swap x = a ∨ swap x = b) := by
    rintro x (rfl | rfl)
    · simp [swap]
    · simp [swap, hab.symm]
  have hswap_inj : ∀ x y, (x = a ∨ x = b) → (y = a ∨ y = b) → x ≠ y → swap x ≠ swap y := by
    rintro x y (rfl | rfl) (rfl | rfl) hne <;> simp [swap, hab, hab.symm] at hne ⊢
  refine ⟨Coloring.mk col fun {u w} hadj ↦ ?_, ?_, ?_⟩
  · have hne : c u ≠ c w := c.valid hadj
    by_cases hu : inC u <;> by_cases hw : inC w
    · have ⟨hu_ab, _⟩ := hu
      have ⟨hw_ab, _⟩ := hw
      simpa [col, hu, hw] using hswap_inj (c u) (c w) hu_ab hw_ab hne
    · have ⟨hu_ab, hu_supp⟩ := hu
      simp only [col, hu, hw, ↓reduceIte]
      intro heq
      have hcw : c w = a ∨ c w = b := heq ▸ hswap_ab (c u) hu_ab
      exact hw ⟨hcw, C.mem_supp_of_adj_mem_supp hu_supp (hadj : (G.induce _).Adj ⟨u, _⟩ ⟨w, _⟩)⟩
    · have ⟨hw_ab, hw_supp⟩ := hw
      simp only [col, hu, hw, ↓reduceIte]
      intro heq
      have hcu : c u = a ∨ c u = b := heq.symm ▸ hswap_ab (c w) hw_ab
      exact hu ⟨hcu, C.mem_supp_of_adj_mem_supp hw_supp
        (hadj.symm : (G.induce _).Adj ⟨w, _⟩ ⟨u, _⟩)⟩
    · simpa [col, hu, hw] using hne
  · intro u hu hsupp
    have hcu : inC u := ⟨hu, hsupp⟩
    change col u = if c u = a then b else a
    simp only [col, hcu, ↓reduceIte, swap]
    rcases hu with h1 | h2
    · simp [h1]
    · simp [h2, hab.symm]
  · intro u hnot
    have hcu : ¬ inC u := fun ⟨hu, hsupp⟩ ↦ hnot hu hsupp
    change col u = c u
    simp [col, hcu]

private lemma coloring_parity_of_walk {V : Type*} {G : SimpleGraph V} {S : Set V}
    (c : (G.induce S).Coloring (Fin 3)) {a b : Fin 3} (hab : a ≠ b)
    {u v : V} (w : G.Walk u v)
    (hw : ∀ z ∈ w.support, ∃ hz : z ∈ S, c ⟨z, hz⟩ = a ∨ c ⟨z, hz⟩ = b) :
    ∀ (hu : u ∈ S) (hv : v ∈ S), Even w.length ↔ c ⟨u, hu⟩ = c ⟨v, hv⟩ := by
  induction w with
  | nil => intro hu hv; simp
  | @cons x y z hadj q ih =>
    intro hx hz
    obtain ⟨hy, hy_ab⟩ := hw y (List.mem_cons_of_mem _ q.start_mem_support)
    obtain ⟨hx', hx_ab⟩ := hw x (List.mem_cons_self)
    obtain ⟨hz', hz_ab⟩ := hw z (List.mem_cons_of_mem _ q.end_mem_support)
    have hxy : c ⟨x, hx⟩ ≠ c ⟨y, hy⟩ := c.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hadj
    have ih' := ih (fun w hw' ↦ hw w (List.mem_cons_of_mem _ hw')) hy hz
    rw [Walk.length_cons, Nat.even_add_one, ih']
    rcases hx_ab with h1 | h1 <;> rcases hy_ab with h2 | h2 <;> rcases hz_ab with h3 | h3 <;>
      simp [h1, h2, h3, hab, hab.symm] at hxy ⊢

private lemma colorable_three_of_two_pieces {V : Type*} {G : SimpleGraph V}
    {S₁ S₂ X : Set V} (hcov : S₁ ∪ S₂ = Xᶜ) (hanti : IsAnticomplete G S₁ S₂)
    (c₁ : (G.induce (S₁ ∪ X)).Coloring (Fin 3))
    (c₂ : (G.induce (S₂ ∪ X)).Coloring (Fin 3))
    (hagree : ∀ x (hx : x ∈ X), c₁ ⟨x, Or.inr hx⟩ = c₂ ⟨x, Or.inr hx⟩) :
    G.Colorable 3 := by
  classical
  have hS₂_mem : ∀ {w : V}, w ∉ S₁ ∪ X → w ∈ S₂ ∪ X := fun {w} hw ↦ by
    have hwX : w ∉ X := fun h ↦ hw (Or.inr h)
    have hwS₁ : w ∉ S₁ := fun h ↦ hw (Or.inl h)
    have hwc : w ∈ S₁ ∪ S₂ := hcov.symm ▸ hwX
    exact Or.inl (hwc.resolve_left hwS₁)
  let col : V → Fin 3 := fun w ↦
    if hw : w ∈ S₁ ∪ X then c₁ ⟨w, hw⟩ else c₂ ⟨w, hS₂_mem hw⟩
  refine ⟨Coloring.mk col fun {u w} hadj ↦ ?_⟩
  by_cases hu : u ∈ S₁ ∪ X <;> by_cases hw : w ∈ S₁ ∪ X
  · simp only [col, dite_eq_left hu, dite_eq_left hw]
    exact c₁.valid (v := ⟨u, hu⟩) (w := ⟨w, hw⟩) hadj
  · have hwS₂ : w ∈ S₂ := (hS₂_mem hw).resolve_right (fun h ↦ hw (Or.inr h))
    have huX : u ∈ X := hu.resolve_left fun huS₁ ↦
      (isAnticomplete_iff.mp hanti).2 huS₁ hwS₂ hadj
    simp only [col, dite_eq_left hu, dite_eq_right hw]
    rw [show (⟨u, hu⟩ : ↥(S₁ ∪ X)) = ⟨u, Or.inr huX⟩ from rfl, hagree u huX]
    exact c₂.valid (v := ⟨u, Or.inr huX⟩) (w := ⟨w, hS₂_mem hw⟩) hadj
  · have huS₂ : u ∈ S₂ := (hS₂_mem hu).resolve_right (fun h ↦ hu (Or.inr h))
    have hwX : w ∈ X := hw.resolve_left fun hwS₁ ↦
      (isAnticomplete_iff.mp hanti).2 hwS₁ huS₂ hadj.symm
    simp only [col, dite_eq_right hu, dite_eq_left hw]
    rw [show (⟨w, hw⟩ : ↥(S₁ ∪ X)) = ⟨w, Or.inr hwX⟩ from rfl, hagree w hwX]
    exact c₂.valid (v := ⟨u, hS₂_mem hu⟩) (w := ⟨w, Or.inr hwX⟩) hadj
  · simp only [col, dite_eq_right hu, dite_eq_right hw]
    exact c₂.valid (v := ⟨u, hS₂_mem hu⟩) (w := ⟨w, hS₂_mem hw⟩) hadj

private lemma colorable_three_of_components_coloring {V : Type*} {G : SimpleGraph V}
    (X : Set V) (hXne : Xᶜ.Nonempty) (c₀ : X → Fin 3)
    (hcomp : ∀ A : (G.induce Xᶜ).ConnectedComponent,
      ∃ c : (G.induce (Subtype.val '' A.supp ∪ X)).Coloring (Fin 3),
        ∀ x (hx : x ∈ X), c ⟨x, Or.inr hx⟩ = c₀ ⟨x, hx⟩) :
    G.Colorable 3 := by
  classical
  let cA : ∀ A : (G.induce Xᶜ).ConnectedComponent,
      (G.induce (Subtype.val '' A.supp ∪ X)).Coloring (Fin 3) := fun A ↦ (hcomp A).choose
  have hcA : ∀ A x (hx : x ∈ X), cA A ⟨x, Or.inr hx⟩ = c₀ ⟨x, hx⟩ :=
    fun A x hx ↦ (hcomp A).choose_spec x hx
  have hcast : ∀ {B₁ B₂ : (G.induce Xᶜ).ConnectedComponent} (_ : B₁ = B₂)
      {z : V} (h1 : z ∈ Subtype.val '' B₁.supp ∪ X) (h2 : z ∈ Subtype.val '' B₂.supp ∪ X),
      cA B₁ ⟨z, h1⟩ = cA B₂ ⟨z, h2⟩ := by rintro B _ rfl z h1 h2; rfl
  obtain ⟨a₀, ha₀⟩ := hXne
  let A₀ := (G.induce Xᶜ).connectedComponentMk ⟨a₀, ha₀⟩
  let col : V → Fin 3 := fun w ↦
    if hw : w ∈ X then c₀ ⟨w, hw⟩
    else let A := (G.induce Xᶜ).connectedComponentMk ⟨w, hw⟩
      cA A ⟨w, Or.inl ⟨⟨w, hw⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩⟩
  refine ⟨Coloring.mk col fun {u w} hadj ↦ ?_⟩
  by_cases hu : u ∈ X <;> by_cases hw : w ∈ X
  · simp only [col, dite_eq_left hu, dite_eq_left hw]
    rw [← hcA A₀ u hu, ← hcA A₀ w hw]
    exact (cA A₀).valid (v := ⟨u, Or.inr hu⟩) (w := ⟨w, Or.inr hw⟩) hadj
  · let A := (G.induce Xᶜ).connectedComponentMk ⟨w, hw⟩
    simp only [col, dite_eq_left hu, dite_eq_right hw]
    rw [← hcA A u hu]
    exact (cA A).valid (v := ⟨u, Or.inr hu⟩)
      (w := ⟨w, Or.inl ⟨⟨w, hw⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩⟩) hadj
  · let A := (G.induce Xᶜ).connectedComponentMk ⟨u, hu⟩
    simp only [col, dite_eq_right hu, dite_eq_left hw]
    rw [← hcA A w hw]
    exact (cA A).valid
      (v := ⟨u, Or.inl ⟨⟨u, hu⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩⟩)
      (w := ⟨w, Or.inr hw⟩) hadj
  · let Au := (G.induce Xᶜ).connectedComponentMk ⟨u, hu⟩
    let Aw := (G.induce Xᶜ).connectedComponentMk ⟨w, hw⟩
    have hAeq : Aw = Au := (ConnectedComponent.sound
      (Adj.reachable (G := G.induce Xᶜ) (u := ⟨u, hu⟩) (v := ⟨w, hw⟩) hadj)).symm
    have hw_mem : ⟨w, hw⟩ ∈ Au.supp := by
      rw [ConnectedComponent.mem_supp_iff]; exact hAeq
    simp only [col, dite_eq_right hu, dite_eq_right hw]
    have hval := hcast hAeq (z := w)
      (Or.inl ⟨⟨w, hw⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩)
      (Or.inl ⟨⟨w, hw⟩, hw_mem, rfl⟩)
    change cA Au _ ≠ cA Aw _
    rw [hval]
    exact (cA Au).valid
      (v := ⟨u, Or.inl ⟨⟨u, hu⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩⟩)
      (w := ⟨w, Or.inl ⟨⟨w, hw⟩, hw_mem, rfl⟩⟩) hadj

end ColoringHelpers

/-! ### 2. Conditional Main Theorem (`mainthm` from `decompthm`) -/

section MainDecompColoring

private lemma p3Cutset_extract_path {V : Type*} {G : SimpleGraph V} (hG : IsPentagraph G)
    {v₁ v₂ v₃ : V} (hne13 : v₁ ≠ v₃) (hv₁₂ : G.Adj v₁ v₂) (hv₂₃ : G.Adj v₂ v₃)
    (hn13 : ¬ G.Adj v₁ v₃) {S : Set V} (hv₂_notS : v₂ ∉ S)
    (c : (G.induce (S ∪ {v₁, v₂, v₃})).Coloring (Fin 3))
    (hc₁ : c ⟨v₁, Or.inr (Set.mem_insert _ _)⟩ = 0)
    (hc₂ : c ⟨v₂, Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ = 1)
    (hc₃ : c ⟨v₃, Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))⟩ = 0 ∨
      c ⟨v₃, Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))⟩ = 2)
    (hreach : ((G.induce (S ∪ {v₁, v₂, v₃})).induce
        {u : ↥(S ∪ {v₁, v₂, v₃}) | c u = 0 ∨ c u = 2}).Reachable
      ⟨⟨v₁, Or.inr (Set.mem_insert _ _)⟩, Or.inl hc₁⟩
      ⟨⟨v₃, Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))⟩, hc₃⟩) :
    ∃ P : G.Walk v₁ v₃, IsInducedPath P ∧ 3 ≤ P.length ∧ interiorVerts P ⊆ S ∧
      (Even P.length ↔
        c ⟨v₃, Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))⟩ = 0) := by
  obtain ⟨q⟩ := hreach
  let f : (G.induce (S ∪ {v₁, v₂, v₃})).induce
      {u : ↥(S ∪ {v₁, v₂, v₃}) | c u = 0 ∨ c u = 2} →g G :=
    (Embedding.induce _).toHom.comp (Embedding.induce _).toHom
  let w : G.Walk v₁ v₃ := q.map f
  have hw_supp : w.support = q.support.map f := Walk.support_map f q
  have hw_col : ∀ z ∈ w.support, ∃ hz : z ∈ S ∪ {v₁, v₂, v₃}, c ⟨z, hz⟩ = 0 ∨ c ⟨z, hz⟩ = 2 := by
    intro z hz
    rw [hw_supp, List.mem_map] at hz
    rcases hz with ⟨⟨⟨z', hz'⟩, hcz'⟩, _, rfl⟩
    exact ⟨hz', hcz'⟩
  obtain ⟨P, hP, _, hPsupp, _⟩ := exists_isInducedPath_of_walk w
  have hP_col : ∀ z ∈ P.support, ∃ hz : z ∈ S ∪ {v₁, v₂, v₃}, c ⟨z, hz⟩ = 0 ∨ c ⟨z, hz⟩ = 2 :=
    fun z hz ↦ hw_col z (hPsupp hz)
  have hPint : interiorVerts P ⊆ S := by
    intro z hz
    obtain ⟨hzS, hcz⟩ := hP_col z (mem_support_of_mem_interiorVerts hz)
    have hne := (mem_interiorVerts_iff_of_isPath (isInducedPath_iff.mp hP).1).mp hz
    have hzv₂ : z ≠ v₂ := by
      intro hz2
      rw [show (⟨z, hzS⟩ : ↥(S ∪ _)) =
          ⟨v₂, Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ from Subtype.ext hz2, hc₂]
        at hcz
      rcases hcz with h | h <;> simp at h
    rcases hzS with hzS | hx
    · exact hzS
    · rcases (by simpa using hx : z = v₁ ∨ z = v₂ ∨ z = v₃) with rfl | rfl | rfl
      · exact absurd rfl hne.2.1
      · exact absurd rfl hzv₂
      · exact absurd rfl hne.2.2
  have hP2 := two_le_length_of_isInducedPath_of_not_adj P hne13 hn13
  have hP3 : 3 ≤ P.length := by
    by_contra! hlt
    obtain ⟨a, ha_int, hv₁a, hav₃⟩ := interiorVerts_length_two (by omega : P.length = 2)
    have haS : a ∈ S := hPint (ha_int ▸ Set.mem_singleton a)
    exact hv₂_notS (hG.eq_of_two_commonNeighbors hne13 hv₁₂.symm hv₂₃ hv₁a.symm hav₃ ▸ haS)
  have heven := coloring_parity_of_walk c (by decide : (0 : Fin 3) ≠ 2) P hP_col
    (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  rw [hc₁] at heven
  exact ⟨P, hP, hP3, hPint, by simpa [eq_comm] using heven⟩

private lemma colorable_three_of_p3Cutset {V : Type*} {G : SimpleGraph V} (hG : IsPentagraph G)
    (hcut : HasP3Cutset G)
    (ih : ∀ S : Set V, (∃ z : V, z ∉ S) → (G.induce S).Colorable 3) :
    G.Colorable 3 := by
  obtain ⟨v₁, v₂, v₃, hne13, h12, h23, hn13, hdisc⟩ := hasP3Cutset_iff_exists_triple.mp hcut
  let X : Set V := {v₁, v₂, v₃}
  obtain ⟨A₁, A₂, _, ⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, hdisj₁, hdisj₂, hdisj₁₂, hanti⟩ :=
    exists_two_components_of_not_preconnected hdisc
  let S₁ : Set V := Subtype.val '' A₁.supp
  let S₂ : Set V := Xᶜ \ S₁
  have hcov : S₁ ∪ S₂ = Xᶜ := by
    ext z; simp only [S₂, Set.mem_union, Set.mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun hz ↦ Set.disjoint_left.mp hdisj₁ hz) And.left,
      fun h ↦ (em (z ∈ S₁)).elim Or.inl fun hn ↦ Or.inr ⟨h, hn⟩⟩
  have ha₂S₂ : a₂ ∈ S₂ :=
    ⟨Set.disjoint_left.mp hdisj₂ ha₂, fun ha₂S₁ ↦ Set.disjoint_left.mp hdisj₁₂ ha₂S₁ ha₂⟩
  have ha₁_not : a₁ ∉ S₂ ∪ X := fun h ↦
    h.elim (fun h' ↦ h'.2 ha₁) (Set.disjoint_left.mp hdisj₁ ha₁)
  have ha₂_not : a₂ ∉ S₁ ∪ X := by
    rintro (h | h)
    · exact ha₂S₂.2 h
    · exact Set.disjoint_left.mp hdisj₂ ha₂ h
  obtain ⟨c₁₀⟩ := ih (S₁ ∪ X) ⟨a₂, ha₂_not⟩
  obtain ⟨c₂₀⟩ := ih (S₂ ∪ X) ⟨a₁, ha₁_not⟩
  have hv₁ : v₁ ∈ X := Set.mem_insert _ _
  have hv₂ : v₂ ∈ X := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hv₃ : v₃ ∈ X := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
  obtain ⟨σ₁, hσ₁₁, hσ₁₂⟩ := exists_equiv_fin3_eq_zero_one
    (c₁₀.valid (v := ⟨v₁, Or.inr hv₁⟩) (w := ⟨v₂, Or.inr hv₂⟩) h12)
  obtain ⟨σ₂, hσ₂₁, hσ₂₂⟩ := exists_equiv_fin3_eq_zero_one
    (c₂₀.valid (v := ⟨v₁, Or.inr hv₁⟩) (w := ⟨v₂, Or.inr hv₂⟩) h12)
  let c₁ := map_coloring c₁₀ σ₁
  let c₂ := map_coloring c₂₀ σ₂
  have hc₁₁ : c₁ ⟨v₁, Or.inr hv₁⟩ = 0 := hσ₁₁
  have hc₁₂ : c₁ ⟨v₂, Or.inr hv₂⟩ = 1 := hσ₁₂
  have hc₂₁ : c₂ ⟨v₁, Or.inr hv₁⟩ = 0 := hσ₂₁
  have hc₂₂ : c₂ ⟨v₂, Or.inr hv₂⟩ = 1 := hσ₂₂
  have hc₁₃_ne : c₁ ⟨v₃, Or.inr hv₃⟩ ≠ 1 := by
    rw [← hc₁₂]
    exact (c₁.valid (v := ⟨v₂, Or.inr hv₂⟩) (w := ⟨v₃, Or.inr hv₃⟩) h23).symm
  have hc₂₃_ne : c₂ ⟨v₃, Or.inr hv₃⟩ ≠ 1 := by
    rw [← hc₂₂]
    exact (c₂.valid (v := ⟨v₂, Or.inr hv₂⟩) (w := ⟨v₃, Or.inr hv₃⟩) h23).symm
  have hc₁₃_02 : c₁ ⟨v₃, Or.inr hv₃⟩ = 0 ∨ c₁ ⟨v₃, Or.inr hv₃⟩ = 2 := by
    have hlt := (c₁ ⟨v₃, Or.inr hv₃⟩).isLt
    have hne := Fin.val_ne_of_ne hc₁₃_ne
    simp only [Fin.ext_iff]
    omega
  have hc₂₃_02 : c₂ ⟨v₃, Or.inr hv₃⟩ = 0 ∨ c₂ ⟨v₃, Or.inr hv₃⟩ = 2 := by
    have hlt := (c₂ ⟨v₃, Or.inr hv₃⟩).isLt
    have hne := Fin.val_ne_of_ne hc₂₃_ne
    simp only [Fin.ext_iff]
    omega
  have agree_glue : ∀ (d₁ : (G.induce (S₁ ∪ X)).Coloring (Fin 3))
      (d₂ : (G.induce (S₂ ∪ X)).Coloring (Fin 3)),
      d₁ ⟨v₁, Or.inr hv₁⟩ = d₂ ⟨v₁, Or.inr hv₁⟩ →
      d₁ ⟨v₂, Or.inr hv₂⟩ = d₂ ⟨v₂, Or.inr hv₂⟩ →
      d₁ ⟨v₃, Or.inr hv₃⟩ = d₂ ⟨v₃, Or.inr hv₃⟩ → G.Colorable 3 := by
    intro d₁ d₂ e1 e2 e3
    refine colorable_three_of_two_pieces hcov hanti d₁ d₂ fun x hx ↦ ?_
    rcases (by simpa [X] using hx : x = v₁ ∨ x = v₂ ∨ x = v₃) with rfl | rfl | rfl <;> assumption
  by_cases h3eq : c₁ ⟨v₃, Or.inr hv₃⟩ = c₂ ⟨v₃, Or.inr hv₃⟩
  · exact agree_glue c₁ c₂ (hc₁₁.trans hc₂₁.symm) (hc₁₂.trans hc₂₂.symm) h3eq
  · let H₁ := (G.induce (S₁ ∪ X)).induce {u : ↥(S₁ ∪ X) | c₁ u = 0 ∨ c₁ u = 2}
    let H₂ := (G.induce (S₂ ∪ X)).induce {u : ↥(S₂ ∪ X) | c₂ u = 0 ∨ c₂ u = 2}
    by_cases hr₁ : H₁.Reachable ⟨⟨v₁, Or.inr hv₁⟩, Or.inl hc₁₁⟩ ⟨⟨v₃, Or.inr hv₃⟩, hc₁₃_02⟩
    · by_cases hr₂ : H₂.Reachable ⟨⟨v₁, Or.inr hv₁⟩, Or.inl hc₂₁⟩ ⟨⟨v₃, Or.inr hv₃⟩, hc₂₃_02⟩
      · obtain ⟨P₁, hP₁, hP₁3, hP₁int, hP₁ev⟩ :=
          p3Cutset_extract_path hG hne13 h12 h23 hn13
            (fun h ↦ Set.disjoint_left.mp hdisj₁ h hv₂) c₁ hc₁₁ hc₁₂ hc₁₃_02 hr₁
        obtain ⟨P₂, hP₂, hP₂3, hP₂int, hP₂ev⟩ :=
          p3Cutset_extract_path hG hne13 h12 h23 hn13
            (S := S₂) (fun h ↦ h.1 hv₂) c₂ hc₂₁ hc₂₂ hc₂₃_02 hr₂
        have hodd : Odd (P₁.length + P₂.length) := by
          rw [← Nat.not_even_iff_odd, Nat.even_add, hP₁ev, hP₂ev]
          rcases hc₁₃_02 with h1 | h1 <;> rcases hc₂₃_02 with h2 | h2
          · exact absurd (h1.trans h2.symm) h3eq
          · simp [h1, h2]
          · simp [h1, h2]
          · exact absurd (h1.trans h2.symm) h3eq
        have h5 := hG.length_add_eq_five_of_odd hP₁ hP₂ (by omega) (by omega) hodd
          (hanti.mono hP₁int hP₂int)
        omega
      · obtain ⟨c₂', hc₂'_in, hc₂'_out⟩ :=
          exists_kempeSwap c₂ (by decide : (0 : Fin 3) ≠ 2)
            (H₂.connectedComponentMk ⟨⟨v₃, Or.inr hv₃⟩, hc₂₃_02⟩)
        have hv₁_out : ∀ hu : c₂ ⟨v₁, Or.inr hv₁⟩ = 0 ∨ c₂ ⟨v₁, Or.inr hv₁⟩ = 2,
            ⟨⟨v₁, Or.inr hv₁⟩, hu⟩ ∉
              (H₂.connectedComponentMk ⟨⟨v₃, Or.inr hv₃⟩, hc₂₃_02⟩).supp := by
          intro hu hmem
          rw [ConnectedComponent.mem_supp_iff] at hmem
          exact hr₂ (ConnectedComponent.exact hmem)
        have hv₂_out : ∀ hu : c₂ ⟨v₂, Or.inr hv₂⟩ = 0 ∨ c₂ ⟨v₂, Or.inr hv₂⟩ = 2,
            ⟨⟨v₂, Or.inr hv₂⟩, hu⟩ ∉
              (H₂.connectedComponentMk ⟨⟨v₃, Or.inr hv₃⟩, hc₂₃_02⟩).supp := by
          intro hu; rw [hc₂₂] at hu; rcases hu with h | h <;> simp at h
        have hc₂'₃ : c₂' ⟨v₃, Or.inr hv₃⟩ = c₁ ⟨v₃, Or.inr hv₃⟩ := by
          rw [hc₂'_in _ hc₂₃_02 ConnectedComponent.connectedComponentMk_mem]
          rcases hc₁₃_02 with h1 | h1 <;> rcases hc₂₃_02 with h2 | h2
          · exact absurd (h1.trans h2.symm) h3eq
          · simp [h1, h2]
          · simp [h1, h2]
          · exact absurd (h1.trans h2.symm) h3eq
        exact agree_glue c₁ c₂' (hc₁₁.trans (hc₂'_out _ hv₁_out |>.trans hc₂₁).symm)
          (hc₁₂.trans (hc₂'_out _ hv₂_out |>.trans hc₂₂).symm) hc₂'₃.symm
    · obtain ⟨c₁', hc₁'_in, hc₁'_out⟩ :=
        exists_kempeSwap c₁ (by decide : (0 : Fin 3) ≠ 2)
          (H₁.connectedComponentMk ⟨⟨v₃, Or.inr hv₃⟩, hc₁₃_02⟩)
      have hv₁_out : ∀ hu : c₁ ⟨v₁, Or.inr hv₁⟩ = 0 ∨ c₁ ⟨v₁, Or.inr hv₁⟩ = 2,
          ⟨⟨v₁, Or.inr hv₁⟩, hu⟩ ∉
            (H₁.connectedComponentMk ⟨⟨v₃, Or.inr hv₃⟩, hc₁₃_02⟩).supp := by
        intro hu hmem
        rw [ConnectedComponent.mem_supp_iff] at hmem
        exact hr₁ (ConnectedComponent.exact hmem)
      have hv₂_out : ∀ hu : c₁ ⟨v₂, Or.inr hv₂⟩ = 0 ∨ c₁ ⟨v₂, Or.inr hv₂⟩ = 2,
          ⟨⟨v₂, Or.inr hv₂⟩, hu⟩ ∉
            (H₁.connectedComponentMk ⟨⟨v₃, Or.inr hv₃⟩, hc₁₃_02⟩).supp := by
        intro hu; rw [hc₁₂] at hu; rcases hu with h | h <;> simp at h
      have hc₁'₃ : c₁' ⟨v₃, Or.inr hv₃⟩ = c₂ ⟨v₃, Or.inr hv₃⟩ := by
        rw [hc₁'_in _ hc₁₃_02 ConnectedComponent.connectedComponentMk_mem]
        rcases hc₁₃_02 with h1 | h1 <;> rcases hc₂₃_02 with h2 | h2
        · exact absurd (h1.trans h2.symm) h3eq
        · simp [h1, h2]
        · simp [h1, h2]
        · exact absurd (h1.trans h2.symm) h3eq
      exact agree_glue c₁' c₂ ((hc₁'_out _ hv₁_out |>.trans hc₁₁).trans hc₂₁.symm)
        ((hc₁'_out _ hv₂_out |>.trans hc₁₂).trans hc₂₂.symm) hc₁'₃

private lemma reachable_induce_supp {V : Type*} {G : SimpleGraph V} {S : Set V}
    (A : (G.induce S).ConnectedComponent) {a b : V}
    (ha : a ∈ Subtype.val '' A.supp) (hb : b ∈ Subtype.val '' A.supp) :
    (G.induce (Subtype.val '' A.supp)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  rcases ha with ⟨a', ha', rfl⟩
  rcases hb with ⟨b', hb', rfl⟩
  have hr : (G.induce S).Reachable a' b' := by
    rw [ConnectedComponent.mem_supp_iff] at ha' hb'
    exact ConnectedComponent.exact (ha'.trans hb'.symm)
  obtain ⟨q⟩ := hr
  have aux : ∀ {u v : ↥S} (w : (G.induce S).Walk u v), u ∈ A.supp →
      ∃ hu : u.1 ∈ Subtype.val '' A.supp, ∃ hv : v.1 ∈ Subtype.val '' A.supp,
        (G.induce (Subtype.val '' A.supp)).Reachable ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
    intro u v w hu
    induction w with
    | @nil u => exact ⟨⟨u, hu, rfl⟩, ⟨u, hu, rfl⟩, Reachable.refl _⟩
    | @cons x y z hadj _ ih =>
      have hy : y ∈ A.supp := A.mem_supp_of_adj_mem_supp hu hadj
      obtain ⟨hy', hz', hrz⟩ := ih hy
      exact ⟨⟨x, hu, rfl⟩, hz',
        (Adj.reachable (G := G.induce (Subtype.val '' A.supp))
          (u := ⟨x.1, ⟨x, hu, rfl⟩⟩) (v := ⟨y.1, hy'⟩) hadj).trans hrz⟩
  obtain ⟨_, _, hres⟩ := aux q ha'
  exact hres

private lemma other_component_exists {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hdisc : ¬ (G.induce S).Preconnected) (A : (G.induce S).ConnectedComponent) :
    ∃ A' : (G.induce S).ConnectedComponent, A' ≠ A := by
  rcases (by simpa [SimpleGraph.Preconnected] using hdisc :
    ∃ u₁ u₂ : ↥S, ¬ (G.induce S).Reachable u₁ u₂) with ⟨u₁, u₂, hnreach⟩
  let C₁ := (G.induce S).connectedComponentMk u₁
  let C₂ := (G.induce S).connectedComponentMk u₂
  have hne : C₁ ≠ C₂ := fun h ↦ hnreach (ConnectedComponent.exact h)
  by_cases h1 : C₁ = A
  · exact ⟨C₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
  · exact ⟨C₁, h1⟩

private lemma colorable_three_of_parityStarCutset {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsPentagraph G) (hcut : HasStrongParityStarCutset G)
    (ih : ∀ S : Set V, (∃ z : V, z ∉ S) → (G.induce S).Colorable 3) :
    G.Colorable 3 := by
  classical
  have hpar := hcut.hasParityStarCutset
  let L : Set ℕ := {n : ℕ | ∃ X : Set V, IsParityStarCutset G X ∧ X.ncard = n}
  have hL : L.Nonempty := by
    obtain ⟨X, hX⟩ := hasParityStarCutset_iff.mp hpar
    exact ⟨X.ncard, X, hX, rfl⟩
  obtain ⟨X, hX, hXlen⟩ := Nat.sInf_mem hL
  have hmin : ∀ Y : Set V, IsParityStarCutset G Y → X.ncard ≤ Y.ncard := fun Y hY ↦
    hXlen.symm ▸ Nat.sInf_le ⟨Y, hY, rfl⟩
  obtain ⟨hdisc, v, hv, hstar, A₁, hA₁⟩ := isParityStarCutset_iff.mp hX
  have hthree_len : ∀ {y z : V}, y ∈ X \ {v} → z ∈ X \ {v} → y ≠ z →
      ¬ G.Adj y z ∧ ∀ p : G.Walk y z, IsInducedPath p → interiorVerts p ⊆ Xᶜ → 3 ≤ p.length := by
    intro y z hy hz hyz
    have hnadj := hG.not_adj_of_commonNeighbor (hstar y hy.1 hy.2).symm (hstar z hz.1 hz.2)
    refine ⟨hnadj, fun p hp hpint ↦ ?_⟩
    have hp2 := two_le_length_of_isInducedPath_of_not_adj p hyz hnadj
    by_contra! hlt
    obtain ⟨a, ha_int, hya, haz⟩ := interiorVerts_length_two (by omega : p.length = 2)
    have haX : a ∈ Xᶜ := hpint (ha_int ▸ Set.mem_singleton a)
    exact haX (hG.eq_of_two_commonNeighbors hyz (hstar y hy.1 hy.2)
      (hstar z hz.1 hz.2) hya.symm haz ▸ hv)
  have hclaim1_ne : ∀ (A : (G.induce Xᶜ).ConnectedComponent), A ≠ A₁ →
      ∀ {y z : V}, y ∈ X \ {v} → z ∈ X \ {v} → y ≠ z →
        ∀ p : G.Walk y z, IsInducedPath p → interiorVerts p ⊆ Subtype.val '' A.supp →
          Even p.length ∧ 4 ≤ p.length := by
    intro A hneA y z hy hz hyz p hp hpint
    obtain ⟨P₁, hP₁, hP₁ev, hP₁int⟩ := hA₁ y hy z hz hyz
    obtain ⟨_, hlen3⟩ := hthree_len hy hz hyz
    have hsub₁ := (isAnticomplete_connectedComponent_compl A₁).1
    have hsubA := (isAnticomplete_connectedComponent_compl A).1
    have hP₁3 : 3 ≤ P₁.length := hlen3 P₁ hP₁ (hP₁int.trans hsub₁)
    have hp3 : 3 ≤ p.length := hlen3 p hp (hpint.trans hsubA)
    have hA_diff : Subtype.val '' A.supp ⊆ Xᶜ \ Subtype.val '' A₁.supp := by
      rintro w ⟨u, hu, rfl⟩
      refine ⟨u.2, ?_⟩
      rintro ⟨u', hu', heq⟩
      have hu'eq : u' = u := Subtype.ext heq
      subst hu'eq
      exact hneA ((ConnectedComponent.mem_supp_iff A u').mp hu |>.symm.trans
        ((ConnectedComponent.mem_supp_iff A₁ u').mp hu'))
    have hanti : IsAnticomplete G (interiorVerts P₁) (interiorVerts p) :=
      ((isAnticomplete_connectedComponent_compl A₁).2).mono hP₁int (hpint.trans hA_diff)
    have hev_sum := hG.even_length_add_of_isInducedPath hP₁ hp (by omega) (by omega)
      (by omega) hanti
    have hev_p : Even p.length := by
      obtain ⟨k₁, hk₁⟩ := hP₁ev; obtain ⟨k, hk⟩ := hev_sum; exact ⟨k - k₁, by omega⟩
    exact ⟨hev_p, by obtain ⟨k, hk⟩ := hev_p; omega⟩
  have hnbr : ∀ (A : (G.induce Xᶜ).ConnectedComponent), A ≠ A₁ →
      ∀ y ∈ X \ {v}, ∃ a ∈ Subtype.val '' A.supp, G.Adj y a := by
    intro A hneA y hy
    by_contra! hno
    let Y : Set V := X \ {y}
    have hY_cut : IsParityStarCutset G Y := by
      rw [isParityStarCutset_iff]
      obtain ⟨a₀, ha₀⟩ := A.nonempty_supp
      obtain ⟨a₁, ha₁⟩ := A₁.nonempty_supp
      have ha₀Y : a₀.1 ∈ Yᶜ := fun h ↦ a₀.2 h.1
      have ha₁Y : a₁.1 ∈ Yᶜ := fun h ↦ a₁.2 h.1
      have hdiscY : ¬ (G.induce Yᶜ).Preconnected := by
        intro hpre
        obtain ⟨q⟩ := hpre ⟨a₀.1, ha₀Y⟩ ⟨a₁.1, ha₁Y⟩
        have hstay : ∀ {u w : ↥Yᶜ} (r : (G.induce Yᶜ).Walk u w),
            u.1 ∈ Subtype.val '' A.supp → w.1 ∈ Subtype.val '' A.supp := by
          intro u w r hu
          induction r with
          | nil => exact hu
          | @cons b c _ hbc _ ih =>
            rcases hu with ⟨b', hb', hbeq⟩
            have hbc' : G.Adj b'.1 c.1 := hbeq ▸ hbc
            have hc_not_y : c.1 ≠ y := fun hcy ↦
              hno b'.1 ⟨b', hb', rfl⟩ (hcy ▸ hbc'.symm)
            have hcX : c.1 ∈ Xᶜ := fun h ↦ c.2 ⟨h, hc_not_y⟩
            exact ih ⟨⟨c.1, hcX⟩, A.mem_supp_of_adj_mem_supp hb' hbc', rfl⟩
        rcases hstay q ⟨a₀, ha₀, rfl⟩ with ⟨a', ha', heq⟩
        exact hneA ((ConnectedComponent.mem_supp_iff A a').mp ha' |>.symm.trans
          ((ConnectedComponent.mem_supp_iff A₁ a').mp (Subtype.ext heq ▸ ha₁)))
      let B := (G.induce Yᶜ).connectedComponentMk ⟨a₁.1, ha₁Y⟩
      have hvY : v ∈ Y := ⟨hv, fun h ↦ hy.2 (Set.mem_singleton_iff.mp h).symm⟩
      refine ⟨hdiscY, v, hvY, fun w hw hne ↦ hstar w hw.1 hne, B, fun w hw z hz hwz ↦ ?_⟩
      obtain ⟨p, hp, hpev, hpint⟩ := hA₁ w ⟨hw.1.1, hw.2⟩ z ⟨hz.1.1, hz.2⟩ hwz
      refine ⟨p, hp, hpev, hpint.trans ?_⟩
      rintro u ⟨u', hu', rfl⟩
      have huY : u'.1 ∈ Yᶜ := fun h ↦ u'.2 h.1
      refine ⟨⟨u'.1, huY⟩, ?_, rfl⟩
      rw [ConnectedComponent.mem_supp_iff]
      rw [ConnectedComponent.mem_supp_iff] at hu' ha₁
      obtain ⟨r⟩ := ConnectedComponent.exact (ha₁.trans hu'.symm)
      let φ : G.induce Xᶜ →g G.induce Yᶜ :=
        { toFun := fun s ↦ ⟨s.1, fun h ↦ s.2 h.1⟩
          map_rel' := id }
      exact (ConnectedComponent.sound (r.map φ).reachable).symm
    have hle := hmin Y hY_cut
    have hlt : Y.ncard < X.ncard :=
      Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr hy.1) (Set.toFinite X)
    omega
  have hclaim1 : ∀ (A : (G.induce Xᶜ).ConnectedComponent) {y z : V},
      y ∈ X \ {v} → z ∈ X \ {v} → y ≠ z →
        ∀ p : G.Walk y z, IsInducedPath p → interiorVerts p ⊆ Subtype.val '' A.supp →
          Even p.length ∧ 4 ≤ p.length := by
    intro A y z hy hz hyz p hp hpint
    by_cases hA : A = A₁
    · rcases hA with rfl
      obtain ⟨A₂, hne₂⟩ := other_component_exists hdisc A
      obtain ⟨by₂, hby₂, h_y_b⟩ := hnbr A₂ hne₂ y hy
      obtain ⟨bz₂, hbz₂, h_z_b⟩ := hnbr A₂ hne₂ z hz
      obtain ⟨hnadj, hlen3⟩ := hthree_len hy hz hyz
      have hreach₂ := reachable_induce_supp A₂ hby₂ hbz₂
      obtain ⟨P₂, hP₂, _, hP₂int⟩ := exists_isInducedPath_interior_subset (Subtype.val '' A₂.supp)
        hyz hnadj hby₂ hbz₂ h_y_b h_z_b.symm hreach₂
      obtain ⟨hP₂ev, hP₂4⟩ := hclaim1_ne A₂ hne₂ hy hz hyz P₂ hP₂ hP₂int
      have hp3 : 3 ≤ p.length :=
        hlen3 p hp (hpint.trans (isAnticomplete_connectedComponent_compl A).1)
      have hA₂_diff : Subtype.val '' A₂.supp ⊆ Xᶜ \ Subtype.val '' A.supp := by
        rintro w ⟨u, hu, rfl⟩
        refine ⟨u.2, ?_⟩
        rintro ⟨u', hu', heq⟩
        have hu'eq : u' = u := Subtype.ext heq
        subst hu'eq
        exact hne₂ ((ConnectedComponent.mem_supp_iff A₂ u').mp hu |>.symm.trans
          ((ConnectedComponent.mem_supp_iff A u').mp hu'))
      have hanti : IsAnticomplete G (interiorVerts P₂) (interiorVerts p) :=
        ((isAnticomplete_connectedComponent_compl A).2).symm.mono (hP₂int.trans hA₂_diff) hpint
      have hev_sum := hG.even_length_add_of_isInducedPath hP₂ hp (by omega) (by omega)
        (by omega) hanti
      have hev_p : Even p.length := by
        obtain ⟨k₂, hk₂⟩ := hP₂ev; obtain ⟨k, hk⟩ := hev_sum; exact ⟨k - k₂, by omega⟩
      exact ⟨hev_p, by obtain ⟨k, hk⟩ := hev_p; omega⟩
    · exact hclaim1_ne A hA hy hz hyz p hp hpint
  have hclaim2 : ∀ A : (G.induce Xᶜ).ConnectedComponent,
      ∃ c : (G.induce (Subtype.val '' A.supp ∪ X)).Coloring (Fin 3),
        c ⟨v, Or.inr hv⟩ = 0 ∧ ∀ x (hx : x ∈ X \ {v}), c ⟨x, Or.inr hx.1⟩ = 1 := by
    intro A
    let V_A : Set V := Subtype.val '' A.supp ∪ X
    obtain ⟨A', hneA'⟩ := other_component_exists hdisc A
    obtain ⟨a', ha'⟩ := A'.nonempty_supp
    have ha'_not : a'.1 ∉ V_A := by
      rintro (⟨u, hu, heq⟩ | hX')
      · exact hneA' ((ConnectedComponent.mem_supp_iff A' a').mp ha' |>.symm.trans
          ((ConnectedComponent.mem_supp_iff A a').mp (Subtype.ext heq ▸ hu)))
      · exact a'.2 hX'
    obtain ⟨c₀⟩ := ih V_A ⟨a'.1, ha'_not⟩
    let M : Set ℕ := {n : ℕ | ∃ c : (G.induce V_A).Coloring (Fin 3),
      c ⟨v, Or.inr hv⟩ = 0 ∧
        ({x : V | ∃ hx : x ∈ X \ {v}, c ⟨x, Or.inr hx.1⟩ = 2}).ncard = n}
    have hM : M.Nonempty := by
      let c₁ := map_coloring c₀ (Equiv.swap (c₀ ⟨v, Or.inr hv⟩) 0)
      exact ⟨_, c₁, Equiv.swap_apply_left (c₀ ⟨v, Or.inr hv⟩) 0, rfl⟩
    obtain ⟨c, hcv, hX2_eq⟩ := Nat.sInf_mem hM
    have hc_min : ∀ c' : (G.induce V_A).Coloring (Fin 3), c' ⟨v, Or.inr hv⟩ = 0 →
        ({x : V | ∃ hx : x ∈ X \ {v}, c ⟨x, Or.inr hx.1⟩ = 2}).ncard ≤
          ({x : V | ∃ hx : x ∈ X \ {v}, c' ⟨x, Or.inr hx.1⟩ = 2}).ncard := fun c' hc' ↦
      hX2_eq.symm ▸ Nat.sInf_le ⟨c', hc', rfl⟩
    let X₁ : Set V := {x : V | ∃ hx : x ∈ X \ {v}, c ⟨x, Or.inr hx.1⟩ = 1}
    let X₂ : Set V := {x : V | ∃ hx : x ∈ X \ {v}, c ⟨x, Or.inr hx.1⟩ = 2}
    have hX'_12 : ∀ {x : V} (hx : x ∈ X \ {v}),
        c ⟨x, Or.inr hx.1⟩ = 1 ∨ c ⟨x, Or.inr hx.1⟩ = 2 := by
      intro x hx
      have hne0 : c ⟨x, Or.inr hx.1⟩ ≠ 0 := by
        rw [← hcv]
        exact (c.valid (v := ⟨v, Or.inr hv⟩) (w := ⟨x, Or.inr hx.1⟩)
          (hstar x hx.1 hx.2)).symm
      have hlt := (c ⟨x, Or.inr hx.1⟩).isLt
      have hne := Fin.val_ne_of_ne hne0
      simp only [Fin.ext_iff]
      omega
    have hX2_empty : X₂ = ∅ := by
      by_contra hne_empty
      obtain ⟨x₂, hx₂⟩ := Set.nonempty_iff_ne_empty.mpr hne_empty
      rcases hx₂ with ⟨hx₂', hcx₂⟩
      let H := (G.induce V_A).induce {u : ↥V_A | c u = 1 ∨ c u = 2}
      let C := H.connectedComponentMk ⟨⟨x₂, Or.inr hx₂'.1⟩, Or.inr hcx₂⟩
      have hex_x1 : ∃ (x₁ : V) (hx₁ : x₁ ∈ X \ {v}) (hc₁ : c ⟨x₁, Or.inr hx₁.1⟩ = 1),
          H.Reachable ⟨⟨x₁, Or.inr hx₁.1⟩, Or.inl hc₁⟩
            ⟨⟨x₂, Or.inr hx₂'.1⟩, Or.inr hcx₂⟩ := by
        by_contra! hno_x1
        obtain ⟨c', hc'_in, hc'_out⟩ := exists_kempeSwap c (by decide : (1 : Fin 3) ≠ 2) C
        have hcv' : c' ⟨v, Or.inr hv⟩ = 0 := by
          refine (hc'_out _ fun hu ↦ ?_).trans hcv
          rw [hcv] at hu; rcases hu with h | h <;> simp at h
        have hsub : {x : V | ∃ hx : x ∈ X \ {v}, c' ⟨x, Or.inr hx.1⟩ = 2} ⊂ X₂ := by
          refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · rintro x ⟨hx, hcx'⟩
            refine ⟨hx, ?_⟩
            by_cases hmem : ∃ hu : c ⟨x, Or.inr hx.1⟩ = 1 ∨ c ⟨x, Or.inr hx.1⟩ = 2,
                ⟨⟨x, Or.inr hx.1⟩, hu⟩ ∈ C.supp
            · rcases hmem with ⟨hu, hsupp⟩
              have h_reach : H.Reachable ⟨⟨x, Or.inr hx.1⟩, hu⟩
                  ⟨⟨x₂, Or.inr hx₂'.1⟩, Or.inr hcx₂⟩ :=
                ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff C _).mp hsupp)
              exfalso
              rcases hu with hu1 | hu2
              · exact hno_x1 x hx hu1 h_reach
              · rw [hc'_in _ (Or.inr hu2) hsupp, hu2] at hcx'
                simp at hcx'
            · push Not at hmem
              rwa [hc'_out _ hmem] at hcx'
          · intro heq
            have hx₂_in : x₂ ∈ {x : V | ∃ hx : x ∈ X \ {v}, c' ⟨x, Or.inr hx.1⟩ = 2} :=
              heq ▸ ⟨hx₂', hcx₂⟩
            rcases hx₂_in with ⟨hx₂'', hcx₂'⟩
            have h1 := hc'_in ⟨x₂, Or.inr hx₂'.1⟩ (Or.inr hcx₂)
              ConnectedComponent.connectedComponentMk_mem
            rw [hcx₂] at h1
            simp [h1] at hcx₂'
        have hlt := Set.ncard_lt_ncard hsub (Set.toFinite X₂)
        have hle : X₂.ncard ≤
            ({x : V | ∃ hx : x ∈ X \ {v}, c' ⟨x, Or.inr hx.1⟩ = 2}).ncard := hc_min c' hcv'
        omega
      rcases hex_x1 with ⟨x₁, hx₁', hcx₁, hreach⟩
      obtain ⟨q⟩ := hreach
      let f : H →g G := (Embedding.induce _).toHom.comp (Embedding.induce _).toHom
      let w₀ : G.Walk x₁ x₂ := q.map f
      have hw₀_supp : w₀.support = q.support.map f := Walk.support_map f q
      have hw₀ : ∀ z ∈ w₀.support, ∃ hz : z ∈ V_A, c ⟨z, hz⟩ = 1 ∨ c ⟨z, hz⟩ = 2 := by
        intro z hz; rw [hw₀_supp, List.mem_map] at hz
        rcases hz with ⟨⟨⟨z', hz'⟩, hcz'⟩, _, rfl⟩; exact ⟨hz', hcz'⟩
      let L_w : Set ℕ := {n : ℕ | ∃ (y₁ y₂ : V) (w : G.Walk y₁ y₂), y₁ ∈ X₁ ∧ y₂ ∈ X₂ ∧
        (∀ z ∈ w.support, ∃ hz : z ∈ V_A, c ⟨z, hz⟩ = 1 ∨ c ⟨z, hz⟩ = 2) ∧ w.length = n}
      have hL_w : L_w.Nonempty := ⟨w₀.length, x₁, x₂, w₀, ⟨hx₁', hcx₁⟩, ⟨hx₂', hcx₂⟩, hw₀, rfl⟩
      obtain ⟨y₁, y₂, w, hy₁, hy₂, hw_supp, hw_len⟩ := Nat.sInf_mem hL_w
      have hw_min : ∀ (y₁' y₂' : V) (w' : G.Walk y₁' y₂'), y₁' ∈ X₁ → y₂' ∈ X₂ →
          (∀ z ∈ w'.support, ∃ hz : z ∈ V_A, c ⟨z, hz⟩ = 1 ∨ c ⟨z, hz⟩ = 2) →
            w.length ≤ w'.length := fun y₁' y₂' w' hy₁' hy₂' hw' ↦
        hw_len.symm ▸ Nat.sInf_le ⟨y₁', y₂', w', hy₁', hy₂', hw', rfl⟩
      obtain ⟨p, hp, hplen, hpsupp, _⟩ := exists_isInducedPath_of_walk w
      have hp_supp : ∀ z ∈ p.support, ∃ hz : z ∈ V_A, c ⟨z, hz⟩ = 1 ∨ c ⟨z, hz⟩ = 2 :=
        fun z hz ↦ hw_supp z (hpsupp hz)
      have hp_int : interiorVerts p ⊆ Subtype.val '' A.supp := by
        classical
        intro z hz
        obtain ⟨hzV, hcz⟩ := hp_supp z (mem_support_of_mem_interiorVerts hz)
        rcases hzV with hzA | hzX
        · exact hzA
        · have hzv : z ≠ v := by
            intro hzv
            rw [show (⟨z, Or.inr hzX⟩ : ↥V_A) = ⟨v, Or.inr hv⟩ from Subtype.ext hzv, hcv] at hcz
            rcases hcz with h | h <;> simp at h
          have hzX' : z ∈ X \ {v} := ⟨hzX, hzv⟩
          obtain ⟨hzp, hzy₁, hzy₂⟩ :=
            (mem_interiorVerts_iff_of_isPath (isInducedPath_iff.mp hp).1).mp hz
          let q₁ := p.takeUntil z hzp
          let q₂ := p.dropUntil z hzp
          have hsum : q₁.length + q₂.length = p.length := by
            rw [← Walk.length_append, p.take_spec hzp]
          have hq₁pos : 1 ≤ q₁.length := by
            by_contra! h0
            exact hzy₁ (Walk.eq_of_length_eq_zero (by omega : q₁.length = 0)).symm
          have hq₂pos : 1 ≤ q₂.length := by
            by_contra! h0
            exact hzy₂ (Walk.eq_of_length_eq_zero (by omega : q₂.length = 0))
          rcases hcz with hcz1 | hcz2
          · have hq₂_supp : ∀ u ∈ q₂.support,
                ∃ hu : u ∈ V_A, c ⟨u, hu⟩ = 1 ∨ c ⟨u, hu⟩ = 2 := fun u hu ↦
              hp_supp u (Walk.support_dropUntil_subset_support p hzp hu)
            have hle := hw_min z y₂ q₂ ⟨hzX', hcz1⟩ hy₂ hq₂_supp
            omega
          · have hq₁_supp : ∀ u ∈ q₁.support,
                ∃ hu : u ∈ V_A, c ⟨u, hu⟩ = 1 ∨ c ⟨u, hu⟩ = 2 := fun u hu ↦
              hp_supp u (Walk.support_takeUntil_subset_support p hzp hu)
            have hle := hw_min y₁ z q₁ hy₁ ⟨hzX', hcz2⟩ hq₁_supp
            omega
      rcases hy₁ with ⟨hy₁', hcy₁⟩
      rcases hy₂ with ⟨hy₂', hcy₂⟩
      have hne12 : y₁ ≠ y₂ := by
        rintro rfl
        have : (1 : Fin 3) = 2 := hcy₁.symm.trans hcy₂
        simp at this
      have hev_p := coloring_parity_of_walk c (by decide : (1 : Fin 3) ≠ 2) p hp_supp
        (Or.inr hy₁'.1) (Or.inr hy₂'.1)
      have hodd_p : Odd p.length := by
        rw [← Nat.not_even_iff_odd, hev_p, hcy₁, hcy₂]; decide
      obtain ⟨hev_p, _⟩ := hclaim1 A hy₁' hy₂' hne12 p hp hp_int
      exact (Nat.not_odd_iff_even.mpr hev_p) hodd_p
    refine ⟨c, hcv, fun x hx ↦ ?_⟩
    rcases hX'_12 hx with h1 | h2
    · exact h1
    · exfalso
      have hx2 : x ∈ X₂ := ⟨hx, h2⟩
      rw [hX2_empty] at hx2
      exact hx2
  obtain ⟨a₁, _⟩ := A₁.nonempty_supp
  have hXne : Xᶜ.Nonempty := ⟨a₁.1, a₁.2⟩
  exact colorable_three_of_components_coloring X hXne
    (fun ⟨x, _⟩ ↦ if x = v then 0 else 1) fun A ↦ by
      obtain ⟨c, hcv, hcX⟩ := hclaim2 A
      refine ⟨c, fun x hx ↦ ?_⟩
      by_cases hxv : x = v
      · subst hxv; simpa using hcv
      · simpa [hxv] using hcX x ⟨hx, hxv⟩

/-- **Theorem `mainthm` (finite case)** (`arXiv:2201.11505`, lines 80–82 & 141–210):
Every finite pentagraph is $3$-colorable, proved by strong induction on `Nat.card V` from
`IsPentagraph.decomp`. -/
theorem IsPentagraph.colorable_three_of_finite {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsPentagraph G) : G.Colorable 3 := by
  have hind : ∀ n : ℕ, ∀ {W : Type _} [Finite W] (H : SimpleGraph W),
      Nat.card W = n → IsPentagraph H → H.Colorable 3 := by
    intro n
    induction n using Nat.strong_induction_on with | ind n ih =>
    intro W _ H hW hH
    have ih_sub : ∀ S : Set W, (∃ z : W, z ∉ S) → (H.induce S).Colorable 3 := by
      intro S ⟨z, hz⟩
      exact ih (Nat.card ↥S) (hW ▸ natCard_induce_lt_of_notMem hz) (H.induce S) rfl
        (hH.induce S)
    rcases hH.decomp with hbip | ⟨⟨e⟩⟩ | ⟨w, hw⟩ | hp3 | hstar
    · exact hbip.mono (by decide)
    · exact colorable_three_petersenGraph.of_hom e.toHom
    · exact colorable_three_of_ncard_neighborSet_le_two hw (ih_sub {w}ᶜ ⟨w, by simp⟩)
    · exact colorable_three_of_p3Cutset hH hp3 ih_sub
    · exact colorable_three_of_parityStarCutset hH hstar ih_sub
  exact hind (Nat.card V) G rfl hG

/-- **Theorem `mainthm` (general case)** (`arXiv:2201.11505`, lines 80–82 & 141–210):
Every pentagraph (on an arbitrary, possibly infinite vertex type) is $3$-colorable, extending the
finite theorem via De Bruijn–Erdős compactness (`SimpleGraph.colorable_iff_forall_finite_induce`).
-/
theorem IsPentagraph.colorable_three {V : Type*} {G : SimpleGraph V} (hG : IsPentagraph G) :
    G.Colorable 3 := by
  rw [SimpleGraph.colorable_iff_forall_finite_induce]
  intro S hS
  have : Finite ↥S := hS.to_subtype
  exact (hG.induce S).colorable_three_of_finite

/-- Every pentagraph has chromatic number at most $3$. -/
theorem IsPentagraph.chromaticNumber_le_three {V : Type*} {G : SimpleGraph V}
    (hG : IsPentagraph G) : G.chromaticNumber ≤ 3 :=
  hG.colorable_three.chromaticNumber_le

end MainDecompColoring

end Papers.arxiv_2201_11505
