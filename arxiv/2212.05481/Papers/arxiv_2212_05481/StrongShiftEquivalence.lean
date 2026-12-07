module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Aguyar Brix, Pete Gautam, "On strong
   shift equivalence for row-finite graphs and C*-algebras", arXiv:2212.05481v1,
   https://arxiv.org/abs/2212.05481, DOI: https://doi.org/10.2140/involve.2024.17.293. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GraphCStarAlgebra.Universal

/-!
# Strong Shift Equivalence of Row-Finite Graphs

Formalizes Definition 3.1 and Example 3.3 (lines 172–255) of
`main.tex` (`arXiv:2212.05481v1`):

1. **Elementary strong shift equivalence (`IsElementarySSEVia`, `AreElementarySSE`) and strong
   shift equivalence (`AreStrongShiftEquivalent`)** (Definition 3.1),
   including reflexivity, symmetry, and equivalence-relation structure on row-finite graphs.
2. **Concrete bipartite SSE witness with sources** (Example 3.3, lines 192–255), showing that
   the 4-vertex graph $E_1$ and 5-vertex graph $E_2$ (both possessing source vertices) are
   elementary strong shift equivalent via the 9-vertex bipartite graph $E_3$.

## Main declarations

- `LengthTwoPath`, `lengthTwoPathOfEdges`, `exists_edges_of_length_eq_two`: length-2 path API.
- `IsElementarySSEVia`, `isElementarySSEVia_def`, `AreElementarySSE`, `areElementarySSE_def`,
  `AreStrongShiftEquivalent`, `areStrongShiftEquivalent_def`, `IsElementarySSEVia.symm`,
  `AreElementarySSE.symm`, `IsElementarySSEVia.refl`, `AreElementarySSE.refl`,
  `AreStrongShiftEquivalent.equivalence`.
- `example32E₁`, `example32E₂`, `example32E₃`, `example32_isElementarySSEVia`: Example 3.3.

## Source correspondence

- `main.tex` (`arXiv:2212.05481v1`):
  - Definition 3.1 (lines 172–183): `IsElementarySSEVia`, `AreElementarySSE`,
    `AreStrongShiftEquivalent`.
  - Remark 3.2 (lines 185–190): relation to Bates–Pask–Raeburn–Szymański (prose remark).
  - Example 3.3 (lines 192–255): `example32E₁`, `example32E₂`, `example32E₃`,
    `example32_isElementarySSEVia`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05481

open DirectedGraph CStarAlgebra Filter Topology
open scoped CStarAlgebra ComplexOrder ComplexStarModule

universe u

/-! ### 1. Length-2 Paths and Elementary Strong Shift Equivalence -/

section Definitions

/-- The subtype $E_3^2(A, B)$ of finite paths in $E_3$ of length $2$ with source in $A$ and
range in $B$. -/
@[expose] def LengthTwoPath (E₃ : DirectedGraph.{u}) (A B : Set E₃.Vertex) : Type u :=
  {p : E₃.Path // p.length = 2 ∧ p.source ∈ A ∧ p.range ∈ B}

/-- Construct a finite path $\eta_2 \eta_1$ of length $2$ from two composable edges
$s(\eta_2) = r(\eta_1)$. -/
@[expose] def lengthTwoPathOfEdges {E₃ : DirectedGraph.{u}} (η₂ η₁ : E₃.Edge)
    (h : E₃.source η₂ = E₃.range η₁) : E₃.Path :=
  Path.cons η₂ (Path.single η₁) (h.trans (Path.range_single η₁).symm)

lemma lengthTwoPathOfEdges_def {E₃ : DirectedGraph.{u}} (η₂ η₁ : E₃.Edge)
    (h : E₃.source η₂ = E₃.range η₁) :
    lengthTwoPathOfEdges η₂ η₁ h =
      Path.cons η₂ (Path.single η₁) (h.trans (Path.range_single η₁).symm) := rfl

@[simp, grind =]
lemma lengthTwoPathOfEdges_length {E₃ : DirectedGraph.{u}} (η₂ η₁ : E₃.Edge)
    (h : E₃.source η₂ = E₃.range η₁) :
    (lengthTwoPathOfEdges η₂ η₁ h).length = 2 := by
  rw [lengthTwoPathOfEdges_def, Path.length_cons, Path.length_single]

@[simp, grind =]
lemma lengthTwoPathOfEdges_range {E₃ : DirectedGraph.{u}} (η₂ η₁ : E₃.Edge)
    (h : E₃.source η₂ = E₃.range η₁) :
    (lengthTwoPathOfEdges η₂ η₁ h).range = E₃.range η₂ := rfl

@[simp, grind =]
lemma lengthTwoPathOfEdges_source {E₃ : DirectedGraph.{u}} (η₂ η₁ : E₃.Edge)
    (h : E₃.source η₂ = E₃.range η₁) :
    (lengthTwoPathOfEdges η₂ η₁ h).source = E₃.source η₁ := rfl

@[simp, grind =]
lemma toList_lengthTwoPathOfEdges {E₃ : DirectedGraph.{u}} (η₂ η₁ : E₃.Edge)
    (h : E₃.source η₂ = E₃.range η₁) :
    (lengthTwoPathOfEdges η₂ η₁ h).toList = [η₂, η₁] := by
  rw [lengthTwoPathOfEdges_def, Path.toList_cons]
  rfl

lemma pathElem_lengthTwoPathOfEdges {E₃ : DirectedGraph.{u}} (η₂ η₁ : E₃.Edge)
    (h : E₃.source η₂ = E₃.range η₁) :
    E₃.pathElem (lengthTwoPathOfEdges η₂ η₁ h) = E₃.s η₂ * E₃.s η₁ := by
  rw [lengthTwoPathOfEdges_def, pathElem_cons, pathElem_single]

lemma weight_lengthTwoPathOfEdges {E₃ : DirectedGraph.{u}} (f : E₃.Edge → ℤ)
    (η₂ η₁ : E₃.Edge) (h : E₃.source η₂ = E₃.range η₁) :
    (lengthTwoPathOfEdges η₂ η₁ h).weight f = f η₂ + f η₁ := by
  rw [lengthTwoPathOfEdges_def, Path.weight_cons, Path.weight_single]

/-- Every path $p \in E_3^*$ of length $2$ decomposes uniquely as $\eta_2 \eta_1$ with
$s(\eta_2) = r(\eta_1)$. -/
theorem exists_edges_of_length_eq_two {E₃ : DirectedGraph.{u}} {p : E₃.Path}
    (hp : p.length = 2) :
    ∃ (η₂ η₁ : E₃.Edge) (h : E₃.source η₂ = E₃.range η₁),
      p = lengthTwoPathOfEdges η₂ η₁ h := by
  cases p using Path.inductionOn with
  | vertex _ => simp at hp
  | cons η₂ p₁ h₂ =>
    cases p₁ using Path.inductionOn with
    | vertex _ => simp at hp
    | cons η₁ p₀ h₁ =>
      cases p₀ using Path.inductionOn with
      | vertex v =>
        have hv : E₃.source η₁ = v := h₁
        subst hv
        refine ⟨η₂, η₁, h₂, ?_⟩
        apply Path.eq_iff_range_eq_and_toList_eq.mpr
        exact ⟨rfl, rfl⟩
      | cons _ _ _ => simp at hp

lemma lengthTwoPathOfEdges_injective {E₃ : DirectedGraph.{u}}
    {η₂ η₁ η₂' η₁' : E₃.Edge} {h : E₃.source η₂ = E₃.range η₁}
    {h' : E₃.source η₂' = E₃.range η₁'}
    (heq : lengthTwoPathOfEdges η₂ η₁ h = lengthTwoPathOfEdges η₂' η₁' h') :
    η₂ = η₂' ∧ η₁ = η₁' := by
  have hlist := (Path.eq_iff_range_eq_and_toList_eq.mp heq).2
  simp only [toList_lengthTwoPathOfEdges, List.cons.injEq, and_true] at hlist
  exact hlist

/-- Row-finite directed graphs $E_1$ and $E_2$ are *elementary strong shift equivalent via $E_3$*
if $E_3$ is row-finite, $E_3^0 \simeq E_1^0 \oplus E_2^0$, every edge of $E_3$ connects $E_1^0$ and
$E_2^0$ in one direction or the other, there exist source- and range-preserving bijections
$\theta_1 : E_1^1 \simeq E_3^2(E_1^0, E_1^0)$ and $\theta_2 : E_2^1 \simeq E_3^2(E_2^0, E_2^0)$,
and every source vertex $v \in E_3^0$ has a unique outgoing edge $\eta$ with
$r_3^{-1}(r_3(\eta)) = \{\eta\}$. -/
@[expose] def IsElementarySSEVia (E₁ E₂ E₃ : DirectedGraph.{u}) : Prop :=
  E₁.IsRowFinite ∧ E₂.IsRowFinite ∧ E₃.IsRowFinite ∧
  ∃ (vEquiv : E₁.Vertex ⊕ E₂.Vertex ≃ E₃.Vertex),
    (∀ e : E₃.Edge,
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inl) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inr)) ∨
      (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inr) ∧
        E₃.range e ∈ Set.range (vEquiv ∘ Sum.inl))) ∧
    (∃ θ₁ : E₁.Edge ≃
        LengthTwoPath E₃ (Set.range (vEquiv ∘ Sum.inl)) (Set.range (vEquiv ∘ Sum.inl)),
      ∀ e : E₁.Edge,
        (θ₁ e).1.source = vEquiv (.inl (E₁.source e)) ∧
        (θ₁ e).1.range = vEquiv (.inl (E₁.range e))) ∧
    (∃ θ₂ : E₂.Edge ≃
        LengthTwoPath E₃ (Set.range (vEquiv ∘ Sum.inr)) (Set.range (vEquiv ∘ Sum.inr)),
      ∀ e : E₂.Edge,
        (θ₂ e).1.source = vEquiv (.inr (E₂.source e)) ∧
        (θ₂ e).1.range = vEquiv (.inr (E₂.range e))) ∧
    (∀ v : E₃.Vertex, E₃.IsSource v →
      ∃ η : E₃.Edge, E₃.outEdges v = {η} ∧ E₃.inEdges (E₃.range η) = {η})

/-- Definitional unfolding of `IsElementarySSEVia`. -/
theorem isElementarySSEVia_def (E₁ E₂ E₃ : DirectedGraph.{u}) :
    IsElementarySSEVia E₁ E₂ E₃ ↔
      E₁.IsRowFinite ∧ E₂.IsRowFinite ∧ E₃.IsRowFinite ∧
      ∃ (vEquiv : E₁.Vertex ⊕ E₂.Vertex ≃ E₃.Vertex),
        (∀ e : E₃.Edge,
          (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inl) ∧
            E₃.range e ∈ Set.range (vEquiv ∘ Sum.inr)) ∨
          (E₃.source e ∈ Set.range (vEquiv ∘ Sum.inr) ∧
            E₃.range e ∈ Set.range (vEquiv ∘ Sum.inl))) ∧
        (∃ θ₁ : E₁.Edge ≃
            LengthTwoPath E₃ (Set.range (vEquiv ∘ Sum.inl)) (Set.range (vEquiv ∘ Sum.inl)),
          ∀ e : E₁.Edge,
            (θ₁ e).1.source = vEquiv (.inl (E₁.source e)) ∧
            (θ₁ e).1.range = vEquiv (.inl (E₁.range e))) ∧
        (∃ θ₂ : E₂.Edge ≃
            LengthTwoPath E₃ (Set.range (vEquiv ∘ Sum.inr)) (Set.range (vEquiv ∘ Sum.inr)),
          ∀ e : E₂.Edge,
            (θ₂ e).1.source = vEquiv (.inr (E₂.source e)) ∧
            (θ₂ e).1.range = vEquiv (.inr (E₂.range e))) ∧
        (∀ v : E₃.Vertex, E₃.IsSource v →
          ∃ η : E₃.Edge, E₃.outEdges v = {η} ∧ E₃.inEdges (E₃.range η) = {η}) :=
  Iff.rfl

/-- Row-finite directed graphs $E_1$ and $E_2$ are *elementary strong shift equivalent* if there
exists a row-finite graph $E_3$ witnessing `IsElementarySSEVia E₁ E₂ E₃`. -/
@[expose] def AreElementarySSE (E₁ E₂ : DirectedGraph.{u}) : Prop :=
  ∃ E₃ : DirectedGraph.{u}, IsElementarySSEVia E₁ E₂ E₃

/-- Definitional unfolding of `AreElementarySSE`. -/
theorem areElementarySSE_def (E₁ E₂ : DirectedGraph.{u}) :
    AreElementarySSE E₁ E₂ ↔ ∃ E₃ : DirectedGraph.{u}, IsElementarySSEVia E₁ E₂ E₃ :=
  Iff.rfl

/-- *Strong shift equivalence* (`AreStrongShiftEquivalent`) is the equivalence relation on
directed graphs generated by elementary strong shift equivalence. -/
@[expose] def AreStrongShiftEquivalent (E₁ E₂ : DirectedGraph.{u}) : Prop :=
  Relation.EqvGen AreElementarySSE E₁ E₂

/-- Definitional unfolding of `AreStrongShiftEquivalent`. -/
theorem areStrongShiftEquivalent_def (E₁ E₂ : DirectedGraph.{u}) :
    AreStrongShiftEquivalent E₁ E₂ ↔ Relation.EqvGen AreElementarySSE E₁ E₂ :=
  Iff.rfl

/-- Symmetry of `IsElementarySSEVia` by swapping the two parts of $E_3^0$. -/
@[symm]
theorem IsElementarySSEVia.symm {E₁ E₂ E₃ : DirectedGraph.{u}}
    (h : IsElementarySSEVia E₁ E₂ E₃) : IsElementarySSEVia E₂ E₁ E₃ := by
  rcases h with ⟨hE₁, hE₂, hE₃, vEquiv, hbip, ⟨θ₁, hθ₁⟩, ⟨θ₂, hθ₂⟩, hsrc⟩
  let vEquiv' : E₂.Vertex ⊕ E₁.Vertex ≃ E₃.Vertex :=
    (Equiv.sumComm E₂.Vertex E₁.Vertex).trans vEquiv
  have hr₁ : Set.range (vEquiv' ∘ Sum.inl) = Set.range (vEquiv ∘ Sum.inr) := by
    ext x; simp [vEquiv']
  have hr₂ : Set.range (vEquiv' ∘ Sum.inr) = Set.range (vEquiv ∘ Sum.inl) := by
    ext x; simp [vEquiv']
  refine ⟨hE₂, hE₁, hE₃, vEquiv', ?_, ?_, ?_, hsrc⟩
  · intro e
    rw [hr₁, hr₂]
    exact (hbip e).symm
  · let cast₁ : LengthTwoPath E₃ (Set.range (vEquiv ∘ Sum.inr)) (Set.range (vEquiv ∘ Sum.inr)) ≃
        LengthTwoPath E₃ (Set.range (vEquiv' ∘ Sum.inl)) (Set.range (vEquiv' ∘ Sum.inl)) :=
      { toFun := fun p ↦ ⟨p.1, p.2.1, Set.mem_of_mem_of_subset p.2.2.1 hr₁.symm.subset,
          Set.mem_of_mem_of_subset p.2.2.2 hr₁.symm.subset⟩
        invFun := fun p ↦ ⟨p.1, p.2.1, Set.mem_of_mem_of_subset p.2.2.1 hr₁.subset,
          Set.mem_of_mem_of_subset p.2.2.2 hr₁.subset⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact ⟨θ₂.trans cast₁, fun e ↦ hθ₂ e⟩
  · let cast₂ : LengthTwoPath E₃ (Set.range (vEquiv ∘ Sum.inl)) (Set.range (vEquiv ∘ Sum.inl)) ≃
        LengthTwoPath E₃ (Set.range (vEquiv' ∘ Sum.inr)) (Set.range (vEquiv' ∘ Sum.inr)) :=
      { toFun := fun p ↦ ⟨p.1, p.2.1, Set.mem_of_mem_of_subset p.2.2.1 hr₂.symm.subset,
          Set.mem_of_mem_of_subset p.2.2.2 hr₂.symm.subset⟩
        invFun := fun p ↦ ⟨p.1, p.2.1, Set.mem_of_mem_of_subset p.2.2.1 hr₂.subset,
          Set.mem_of_mem_of_subset p.2.2.2 hr₂.subset⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact ⟨θ₁.trans cast₂, fun e ↦ hθ₁ e⟩

/-- Symmetry of `AreElementarySSE`. -/
@[symm]
theorem AreElementarySSE.symm {E₁ E₂ : DirectedGraph.{u}}
    (h : AreElementarySSE E₁ E₂) : AreElementarySSE E₂ E₁ :=
  let ⟨E₃, h₃⟩ := h; ⟨E₃, h₃.symm⟩

/-- The canonical bipartite doubling graph witnessing elementary strong shift equivalence
$E \sim_{\mathrm{SSE}} E$. -/
@[expose] def reflBipartiteGraph (E : DirectedGraph.{u}) : DirectedGraph.{u} where
  Vertex := E.Vertex ⊕ E.Vertex
  Edge := E.Vertex ⊕ E.Edge
  source := Sum.elim Sum.inl (fun e ↦ Sum.inr (E.source e))
  range := Sum.elim Sum.inr (fun e ↦ Sum.inl (E.range e))

private lemma reflBipartiteGraph_isRowFinite {E : DirectedGraph.{u}} (hE : E.IsRowFinite) :
    (reflBipartiteGraph E).IsRowFinite := by
  intro w
  cases w with
  | inl v =>
    refine ((hE v).image Sum.inr).subset ?_
    rintro (u | e) he
    · cases he
    · exact ⟨e, Sum.inl.inj he, rfl⟩
  | inr v =>
    refine (Set.finite_singleton (Sum.inl v)).subset ?_
    rintro (u | e) he
    · have hu : u = v := Sum.inr.inj he
      subst hu
      exact Set.mem_singleton (Sum.inl u)
    · cases he

/-- Every row-finite directed graph is elementary strong shift equivalent to itself. -/
theorem IsElementarySSEVia.refl {E : DirectedGraph.{u}} (hE : E.IsRowFinite) :
    IsElementarySSEVia E E (reflBipartiteGraph E) := by
  refine ⟨hE, hE, reflBipartiteGraph_isRowFinite hE, Equiv.refl _, ?_, ?_, ?_, ?_⟩
  · rintro (v | e)
    · exact Or.inl ⟨⟨v, rfl⟩, ⟨v, rfl⟩⟩
    · exact Or.inr ⟨⟨E.source e, rfl⟩, ⟨E.range e, rfl⟩⟩
  · refine ⟨
      { toFun := fun e ↦ ⟨lengthTwoPathOfEdges (.inr e) (.inl (E.source e)) rfl,
          lengthTwoPathOfEdges_length _ _ _, ⟨E.source e, rfl⟩, ⟨E.range e, rfl⟩⟩
        invFun := fun p ↦
          match hmatch : p.1.toList with
          | .inr e :: _ => e
          | .inl _ :: _ | [] => by
            exfalso
            obtain ⟨η₂, η₁, hη, hp⟩ := exists_edges_of_length_eq_two p.2.1
            rw [hp, toList_lengthTwoPathOfEdges] at hmatch
            cases η₂ with
            | inl _ =>
              rcases p.2.2.2 with ⟨_, hw⟩
              rw [hp] at hw
              cases hw
            | inr _ => cases hmatch
        left_inv := fun _ ↦ rfl
        right_inv := fun p ↦ by
          rcases p with ⟨p, hp_len, hp_src, hp_rng⟩
          obtain ⟨η₂, η₁, hη, rfl⟩ := exists_edges_of_length_eq_two hp_len
          apply Subtype.ext
          rcases η₂ with v | e
          · exfalso; rcases hp_rng with ⟨_, hw⟩; cases hw
          · rcases η₁ with v | e'
            · have hv : E.source e = v := Sum.inr.inj hη
              subst hv
              rfl
            · cases hη },
      fun _ ↦ ⟨rfl, rfl⟩⟩
  · refine ⟨
      { toFun := fun e ↦ ⟨lengthTwoPathOfEdges (.inl (E.range e)) (.inr e) rfl,
          lengthTwoPathOfEdges_length _ _ _, ⟨E.source e, rfl⟩, ⟨E.range e, rfl⟩⟩
        invFun := fun p ↦
          match hmatch : p.1.toList with
          | [_, .inr e] => e
          | [] | [_] | [_, .inl _] | _ :: _ :: _ :: _ => by
            exfalso
            obtain ⟨η₂, η₁, hη, hp⟩ := exists_edges_of_length_eq_two p.2.1
            rw [hp, toList_lengthTwoPathOfEdges] at hmatch
            cases η₁ with
            | inl _ =>
              rcases p.2.2.1 with ⟨_, hw⟩
              rw [hp] at hw
              cases hw
            | inr _ => cases hmatch
        left_inv := fun _ ↦ rfl
        right_inv := fun p ↦ by
          rcases p with ⟨p, hp_len, hp_src, hp_rng⟩
          obtain ⟨η₂, η₁, hη, rfl⟩ := exists_edges_of_length_eq_two hp_len
          apply Subtype.ext
          rcases η₁ with v | e
          · exfalso; rcases hp_src with ⟨_, hw⟩; cases hw
          · rcases η₂ with v | e'
            · have hv : v = E.range e := Sum.inl.inj hη
              subst hv
              rfl
            · cases hη },
      fun _ ↦ ⟨rfl, rfl⟩⟩
  · rintro (v | v) hv
    · refine ⟨.inl v, ?_, ?_⟩
      · ext (u | e)
        · change (reflBipartiteGraph E).source (.inl u) = .inl v ↔
            (Sum.inl u : E.Vertex ⊕ E.Edge) = .inl v
          simp [reflBipartiteGraph]
        · change (reflBipartiteGraph E).source (.inr e) = .inl v ↔
            (Sum.inr e : E.Vertex ⊕ E.Edge) = .inl v
          simp [reflBipartiteGraph]
      · ext (u | e)
        · change (reflBipartiteGraph E).range (.inl u) = .inr v ↔
            (Sum.inl u : E.Vertex ⊕ E.Edge) = .inl v
          simp [reflBipartiteGraph]
        · change (reflBipartiteGraph E).range (.inr e) = .inr v ↔
            (Sum.inr e : E.Vertex ⊕ E.Edge) = .inl v
          simp [reflBipartiteGraph]
    · exfalso
      exact (isSource_iff.mp hv) (.inl v) rfl

/-- Reflexivity of `AreElementarySSE` on row-finite graphs. -/
theorem AreElementarySSE.refl {E : DirectedGraph.{u}} (hE : E.IsRowFinite) :
    AreElementarySSE E E :=
  ⟨reflBipartiteGraph E, IsElementarySSEVia.refl hE⟩

/-- Reflexivity of `AreStrongShiftEquivalent`. -/
@[refl]
theorem AreStrongShiftEquivalent.refl (E : DirectedGraph.{u}) :
    AreStrongShiftEquivalent E E :=
  Relation.EqvGen.refl E

/-- Symmetry of `AreStrongShiftEquivalent`. -/
@[symm]
theorem AreStrongShiftEquivalent.symm {E₁ E₂ : DirectedGraph.{u}}
    (h : AreStrongShiftEquivalent E₁ E₂) : AreStrongShiftEquivalent E₂ E₁ :=
  Relation.EqvGen.symm _ _ h

/-- Transitivity of `AreStrongShiftEquivalent`. -/
theorem AreStrongShiftEquivalent.trans {E₁ E₂ E₃ : DirectedGraph.{u}}
    (h₁₂ : AreStrongShiftEquivalent E₁ E₂) (h₂₃ : AreStrongShiftEquivalent E₂ E₃) :
    AreStrongShiftEquivalent E₁ E₃ :=
  Relation.EqvGen.trans _ _ _ h₁₂ h₂₃

/-- `AreStrongShiftEquivalent` is an equivalence relation on directed graphs. -/
theorem AreStrongShiftEquivalent.equivalence :
    Equivalence (AreStrongShiftEquivalent.{u}) :=
  ⟨AreStrongShiftEquivalent.refl, AreStrongShiftEquivalent.symm, AreStrongShiftEquivalent.trans⟩

end Definitions

/-! ### 2. Example 3.3: Elementary SSE Between Graphs with Sources -/

section Example32

/-- The 4-vertex directed graph $E_1$ from Example 3.3 (`w=0`, `x=1`, `y=2`, `z=3`, with edges
`e : w → x`, `f : x → y`, `g : x → z`), having source vertex `w = 0`. -/
abbrev example32E₁ : DirectedGraph.{0} where
  Vertex := Fin 4
  Edge := Fin 3
  source := ![0, 1, 1]
  range := ![1, 2, 3]

/-- The 5-vertex directed graph $E_2$ from Example 3.3 (`w̄=0`, `x̄¹=1`, `x̄²=2`, `ȳ=3`, `z̄=4`,
with edges `ē¹ : w̄ → x̄¹`, `ē² : w̄ → x̄²`, `f̄ : x̄¹ → ȳ`, `ḡ : x̄² → z̄`), having source vertex
`w̄ = 0`. -/
abbrev example32E₂ : DirectedGraph.{0} where
  Vertex := Fin 5
  Edge := Fin 4
  source := ![0, 0, 1, 2]
  range := ![1, 2, 3, 4]

/-- The 9-vertex bipartite directed graph $E_3$ witnessing elementary strong shift equivalence
between `example32E₁` and `example32E₂` in Example 3.3. -/
abbrev example32E₃ : DirectedGraph.{0} where
  Vertex := Fin 4 ⊕ Fin 5
  Edge := Fin 5 ⊕ Fin 3
  source := Sum.elim (fun i ↦ .inl (![0, 1, 1, 2, 3] i)) (fun j ↦ .inr (![0, 1, 2] j))
  range := Sum.elim (fun i ↦ .inr (![0, 1, 2, 3, 4] i)) (fun j ↦ .inl (![1, 2, 3] j))

/-- **Example 3.3**: `example32E₁` and `example32E₂` both have source vertices (`0`) and are
elementary strong shift equivalent via `example32E₃`. -/
theorem example32_isElementarySSEVia :
    IsElementarySSEVia example32E₁ example32E₂ example32E₃ ∧
      example32E₁.IsSource 0 ∧ example32E₂.IsSource 0 := by
  refine ⟨⟨isRowFinite_of_finite, isRowFinite_of_finite, isRowFinite_of_finite,
    Equiv.refl _, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro (i | j)
    · exact Or.inl ⟨⟨![0, 1, 1, 2, 3] i, rfl⟩, ⟨![0, 1, 2, 3, 4] i, rfl⟩⟩
    · exact Or.inr ⟨⟨![0, 1, 2] j, rfl⟩, ⟨![1, 2, 3] j, rfl⟩⟩
  · let toPath₁ (e : Fin 3) :
        LengthTwoPath example32E₃ (Set.range Sum.inl) (Set.range Sum.inl) :=
      match e with
      | ⟨0, _⟩ => ⟨lengthTwoPathOfEdges (.inr 0) (.inl 0) rfl,
          lengthTwoPathOfEdges_length _ _ _, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
      | ⟨1, _⟩ => ⟨lengthTwoPathOfEdges (.inr 1) (.inl 1) rfl,
          lengthTwoPathOfEdges_length _ _ _, ⟨1, rfl⟩, ⟨2, rfl⟩⟩
      | ⟨2, _⟩ => ⟨lengthTwoPathOfEdges (.inr 2) (.inl 2) rfl,
          lengthTwoPathOfEdges_length _ _ _, ⟨1, rfl⟩, ⟨3, rfl⟩⟩
    refine ⟨
      { toFun := toPath₁
        invFun := fun p ↦
          match p.1.toList with
          | .inr j :: _ => j
          | _ => 0
        left_inv := fun e ↦ by fin_cases e <;> rfl
        right_inv := fun p ↦ by
          obtain ⟨η₂, η₁, hη, hp⟩ := exists_edges_of_length_eq_two p.2.1
          apply Subtype.ext
          simp only [hp, toList_lengthTwoPathOfEdges]
          cases η₂ with
          | inl i₂ =>
            exfalso; obtain ⟨v, hv⟩ := p.2.2.2
            rw [hp, lengthTwoPathOfEdges_range] at hv
            simp [example32E₃] at hv
          | inr j₂ =>
            cases η₁ with
            | inl i₁ =>
              fin_cases j₂ <;> fin_cases i₁ <;> dsimp only at * <;>
                simp [example32E₃] at hη <;> rfl
            | inr j₁ => simp [example32E₃] at hη },
      fun e ↦ by fin_cases e <;> exact ⟨rfl, rfl⟩⟩
  · let toPath₂ (e : Fin 4) :
        LengthTwoPath example32E₃ (Set.range Sum.inr) (Set.range Sum.inr) :=
      match e with
      | ⟨0, _⟩ => ⟨lengthTwoPathOfEdges (.inl 1) (.inr 0) rfl,
          lengthTwoPathOfEdges_length _ _ _, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
      | ⟨1, _⟩ => ⟨lengthTwoPathOfEdges (.inl 2) (.inr 0) rfl,
          lengthTwoPathOfEdges_length _ _ _, ⟨0, rfl⟩, ⟨2, rfl⟩⟩
      | ⟨2, _⟩ => ⟨lengthTwoPathOfEdges (.inl 3) (.inr 1) rfl,
          lengthTwoPathOfEdges_length _ _ _, ⟨1, rfl⟩, ⟨3, rfl⟩⟩
      | ⟨3, _⟩ => ⟨lengthTwoPathOfEdges (.inl 4) (.inr 2) rfl,
          lengthTwoPathOfEdges_length _ _ _, ⟨2, rfl⟩, ⟨4, rfl⟩⟩
    refine ⟨
      { toFun := toPath₂
        invFun := fun p ↦
          match p.1.toList with
          | .inl i :: _ => ⟨i.1 - 1, by omega⟩
          | _ => 0
        left_inv := fun e ↦ by fin_cases e <;> rfl
        right_inv := fun p ↦ by
          obtain ⟨η₂, η₁, hη, hp⟩ := exists_edges_of_length_eq_two p.2.1
          apply Subtype.ext
          simp only [hp, toList_lengthTwoPathOfEdges]
          cases η₂ with
          | inl i₂ =>
            cases η₁ with
            | inl i₁ => simp [example32E₃] at hη
            | inr j₁ =>
              fin_cases i₂ <;> fin_cases j₁ <;> dsimp only at * <;>
                simp [example32E₃] at hη <;> rfl
          | inr j₂ =>
            exfalso; obtain ⟨v, hv⟩ := p.2.2.2
            rw [hp, lengthTwoPathOfEdges_range] at hv
            simp [example32E₃] at hv },
      fun e ↦ by fin_cases e <;> exact ⟨rfl, rfl⟩⟩
  · rintro (v | v) hv
    · fin_cases v
      · refine ⟨.inl 0, ?_, ?_⟩
        · ext (i | j)
          · fin_cases i <;> simp [outEdges_def]
          · fin_cases j <;> simp [outEdges_def]
        · ext (i | j)
          · fin_cases i <;> simp [inEdges_def]
          · fin_cases j <;> simp [inEdges_def]
      · exfalso; exact (isSource_iff.mp hv) (.inr 0) rfl
      · exfalso; exact (isSource_iff.mp hv) (.inr 1) rfl
      · exfalso; exact (isSource_iff.mp hv) (.inr 2) rfl
    · fin_cases v
      · exfalso; exact (isSource_iff.mp hv) (.inl 0) rfl
      · exfalso; exact (isSource_iff.mp hv) (.inl 1) rfl
      · exfalso; exact (isSource_iff.mp hv) (.inl 2) rfl
      · exfalso; exact (isSource_iff.mp hv) (.inl 3) rfl
      · exfalso; exact (isSource_iff.mp hv) (.inl 4) rfl
  · rw [isSource_iff]; intro e; fin_cases e <;> decide
  · rw [isSource_iff]; intro e; fin_cases e <;> decide

end Example32

end Papers.arxiv_2212_05481
