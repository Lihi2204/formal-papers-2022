module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sushovan Majhi, Carola Wenk, "Distance
   Measures for Geometric Graphs", arXiv:2209.12869, https://arxiv.org/abs/2209.12869. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12869.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# Geometric Graph Distance (GGD)

This module formalizes Section 2.2 of Sushovan Majhi and Carola Wenk,
*Distance Measures for Geometric Graphs* (`arXiv:2209.12869`,
`main.tex`):

- **Definition 7 (`def:pi`, `main.tex:545-551`)**: `InexactMatching` and its relation
  characterization `InexactMatching.toRel_spec`.
- **Definition 8 (`eqn:split-ggd`, `main.tex:574-588`)**: `InexactMatching.cost`.
- **Definition 9 (`def:ggd`, `main.tex:590-594`)**: `ggd` and attainment
  `exists_matching_cost_eq_ggd`.
- **Lemma 4 (`lem:vol`, `main.tex:598-665`)**: `matchingCost_ge_vol_diff`.
- **Proposition 2 (`prop:vol`, `main.tex:668-684`)**: `ggd_bounds_vol`.
- **Proposition 3 (`prop:ggd-metric`, `main.tex:688-735`)**: `ggd_nonneg`, `ggd_self`,
  `ggd_eq_zero_iff`, `ggd_symm`, `ggd_triangle`, and `ggdMetricSpace`.
-/

public section

namespace Papers.arxiv_2209_12869

/-! ### Inexact matchings and GGD (Definitions 7–9) -/

/-- **Definition 7 (Inexact Matching)** (`def:pi`, `main.tex:545-563`): a partial bijection between
the vertex sets `V^G` and `V^H`, represented via `π : V^G → V^H ∪ {ε_V}` and
`π⁻¹ : V^H → V^G ∪ {ε_V}` satisfying `π(u) = v ↔ π⁻¹(v) = u`. -/
@[ext]
structure InexactMatching {d : ℕ} (G H : GeometricGraph d) where
  /-- Forward vertex matching map `π : V^G → V^H ∪ {ε_V}`. -/
  toFun : G.vertices → Option H.vertices
  /-- Inverse vertex matching map `π⁻¹ : V^H → V^G ∪ {ε_V}`. -/
  invFun : H.vertices → Option G.vertices
  /-- Consistency between forward and inverse maps. -/
  map_iff : ∀ u v, toFun u = some v ↔ invFun v = some u

/-- The relation `π ⊆ (V^G ∪ {ε_V}) × (V^H ∪ {ε_V})` corresponding to an inexact matching
(`def:pi`, `main.tex:547-550`). -/
def InexactMatching.toRel {d : ℕ} {G H : GeometricGraph d} (π : InexactMatching G H) :
    Set (Option G.vertices × Option H.vertices) :=
  { p | match p with
        | (some u, v) => π.toFun u = v
        | (none, some v) => π.invFun v = none
        | (none, none) => False }

/-- The relation `π.toRel` satisfies the defining uniqueness conditions of Definition 7
(`def:pi`, `main.tex:548-550`). -/
theorem InexactMatching.toRel_spec {d : ℕ} {G H : GeometricGraph d} (π : InexactMatching G H) :
    (∀ u : G.vertices, ∃! v : Option H.vertices, (some u, v) ∈ π.toRel) ∧
    (∀ v : H.vertices, ∃! u : Option G.vertices, (u, some v) ∈ π.toRel) := by
  refine ⟨fun u ↦ ⟨π.toFun u, rfl, fun v hv ↦ hv.symm⟩, fun v ↦ ?_⟩
  cases h : π.invFun v with
  | none =>
    refine ⟨none, h, fun u hu ↦ ?_⟩
    cases u with
    | none => rfl
    | some u =>
      have := (π.map_iff u v).mp hu
      rw [h] at this
      exact absurd this (by simp)
  | some u =>
    refine ⟨some u, (π.map_iff u v).mpr h, fun u' hu' ↦ ?_⟩
    cases u' with
    | none =>
      rw [InexactMatching.toRel] at hu'
      simp only [Set.mem_ofPred_eq] at hu'
      rw [h] at hu'
      exact absurd hu' (by simp)
    | some u' =>
      have h' := (π.map_iff u' v).mp hu'
      rw [h] at h'
      exact congrArg some (Option.some.inj h'.symm)

/-- The trivial inexact matching `π₀` mapping every vertex of `G` and `H` to `ε_V`
(`main.tex:681-682`). -/
def InexactMatching.empty {d : ℕ} (G H : GeometricGraph d) : InexactMatching G H where
  toFun _ := none
  invFun _ := none
  map_iff _ _ := by simp

/-- The inverse matching `π⁻¹ ∈ Π(H, G)` of `π ∈ Π(G, H)`. -/
def InexactMatching.symm {d : ℕ} {G H : GeometricGraph d} (π : InexactMatching G H) :
    InexactMatching H G where
  toFun := π.invFun
  invFun := π.toFun
  map_iff v u := (π.map_iff u v).symm

/-- Taking the inverse matching is an involution. -/
@[simp]
theorem InexactMatching.symm_symm {d : ℕ} {G H : GeometricGraph d} (π : InexactMatching G H) :
    π.symm.symm = π := by rfl

/-- The identity matching on a geometric graph `G`. -/
def InexactMatching.refl {d : ℕ} (G : GeometricGraph d) : InexactMatching G G where
  toFun u := some u
  invFun u := some u
  map_iff u v := by simp [eq_comm]

/-- Composition of inexact matchings (`main.tex:713-726`). -/
def InexactMatching.comp {d : ℕ} {G H I : GeometricGraph d}
    (π₂ : InexactMatching H I) (π₁ : InexactMatching G H) : InexactMatching G I where
  toFun u := (π₁.toFun u).bind π₂.toFun
  invFun w := (π₂.invFun w).bind π₁.invFun
  map_iff u w := by
    cases h₁ : π₁.toFun u with
    | none =>
      simp only [Option.bind_none, reduceCtorEq, false_iff]
      intro h₂
      cases h₂' : π₂.invFun w with
      | none => simp [h₂'] at h₂
      | some v =>
        simp only [h₂', Option.bind_some] at h₂
        have := (π₁.map_iff u v).mpr h₂
        rw [h₁] at this
        exact absurd this (by simp)
    | some v =>
      simp only [Option.bind_some]
      constructor
      · intro h₂
        have hv : π₂.invFun w = some v := (π₂.map_iff v w).mp h₂
        rw [hv, Option.bind_some]
        exact (π₁.map_iff u v).mp h₁
      · intro h
        cases h₂' : π₂.invFun w with
        | none => simp [h₂'] at h
        | some v' =>
          simp only [h₂', Option.bind_some] at h
          have hv' : π₁.toFun u = some v' := (π₁.map_iff u v').mpr h
          rw [h₁] at hv'
          have hvv' : v = v' := Option.some.inj hv'
          subst hvv'
          exact (π₂.map_iff v w).mpr h₂'

/-- There are finitely many inexact matchings between any two geometric graphs (`main.tex:916`). -/
instance instFiniteInexactMatching {d : ℕ} (G H : GeometricGraph d) :
    Finite (InexactMatching G H) :=
  Finite.of_injective (fun π : InexactMatching G H ↦ (π.toFun, π.invFun)) fun π₁ π₂ h ↦ by
    ext u : 2
    · exact congrFun (congrArg Prod.fst h) u
    · exact congrFun (congrArg Prod.snd h) u

/-- The space of inexact matchings between any two geometric graphs is nonempty. -/
instance instNonemptyInexactMatching {d : ℕ} (G H : GeometricGraph d) :
    Nonempty (InexactMatching G H) :=
  ⟨InexactMatching.empty G H⟩

/-- Forward vertex matching evaluated on ambient points `Point d`. -/
noncomputable def InexactMatching.mapPt {d : ℕ} {G H : GeometricGraph d}
    (π : InexactMatching G H) (u : Point d) : Option (Point d) :=
  by classical exact
    if hu : u ∈ G.vertices then (π.toFun ⟨u, hu⟩).map Subtype.val else none

/-- Inverse vertex matching evaluated on ambient points `Point d`. -/
noncomputable def InexactMatching.invPt {d : ℕ} {G H : GeometricGraph d}
    (π : InexactMatching G H) (v : Point d) : Option (Point d) :=
  π.symm.mapPt v

/-- `mapPt` on the empty matching is always `none`. -/
@[simp]
theorem InexactMatching.mapPt_empty {d : ℕ} (G H : GeometricGraph d) (u : Point d) :
    (InexactMatching.empty G H).mapPt u = none := by
  classical simp [InexactMatching.mapPt, InexactMatching.empty]

/-- `invPt` on the empty matching is always `none`. -/
@[simp]
theorem InexactMatching.invPt_empty {d : ℕ} (G H : GeometricGraph d) (v : Point d) :
    (InexactMatching.empty G H).invPt v = none := by
  classical simp [InexactMatching.invPt, InexactMatching.mapPt, InexactMatching.symm,
    InexactMatching.empty]

/-- `mapPt` on `refl` fixes every vertex of `G`. -/
theorem InexactMatching.mapPt_refl_of_mem {d : ℕ} {G : GeometricGraph d} {u : Point d}
    (hu : u ∈ G.vertices) : (InexactMatching.refl G).mapPt u = some u := by
  classical simp [InexactMatching.mapPt, InexactMatching.refl, hu]

/-- `mapPt` agrees with `toFun` on vertices of `G`. -/
theorem InexactMatching.mapPt_eq_some_iff {d : ℕ} {G H : GeometricGraph d}
    (π : InexactMatching G H) {u v : Point d} :
    π.mapPt u = some v ↔
      ∃ (hu : u ∈ G.vertices) (hv : v ∈ H.vertices), π.toFun ⟨u, hu⟩ = some ⟨v, hv⟩ := by
  classical
  simp only [InexactMatching.mapPt]
  split_ifs with hu
  · constructor
    · intro h
      rcases Option.map_eq_some_iff.mp h with ⟨⟨v', hv'⟩, hfun, rfl⟩
      exact ⟨hu, hv', hfun⟩
    · rintro ⟨_, hv, hfun⟩
      exact Option.map_eq_some_iff.mpr ⟨⟨v, hv⟩, hfun, rfl⟩
  · constructor
    · intro h; exact absurd h (by simp)
    · rintro ⟨hu', _⟩; exact absurd hu' hu

/-- Any target point of `mapPt` belongs to `H.vertices`. -/
theorem InexactMatching.mem_vertices_of_mapPt_eq_some {d : ℕ} {G H : GeometricGraph d}
    (π : InexactMatching G H) {u v : Point d} (h : π.mapPt u = some v) : v ∈ H.vertices :=
  (π.mapPt_eq_some_iff.mp h).2.1

/-- `mapPt` and `invPt` are inverses on matched points. -/
theorem InexactMatching.mapPt_eq_some_iff_invPt {d : ℕ} {G H : GeometricGraph d}
    (π : InexactMatching G H) {u v : Point d} :
    π.mapPt u = some v ↔ π.invPt v = some u := by
  rw [InexactMatching.mapPt_eq_some_iff, InexactMatching.invPt, InexactMatching.mapPt_eq_some_iff]
  constructor
  · rintro ⟨hu, hv, h⟩
    exact ⟨hv, hu, (π.map_iff ⟨u, hu⟩ ⟨v, hv⟩).mp h⟩
  · rintro ⟨hv, hu, h⟩
    exact ⟨hu, hv, (π.map_iff ⟨u, hu⟩ ⟨v, hv⟩).mpr h⟩

/-- `mapPt` of `π.symm` is `π.invPt`. -/
@[simp]
theorem InexactMatching.mapPt_symm {d : ℕ} {G H : GeometricGraph d}
    (π : InexactMatching G H) (v : Point d) : π.symm.mapPt v = π.invPt v := by rfl

/-- `invPt` of `π.symm` is `π.mapPt`. -/
@[simp]
theorem InexactMatching.invPt_symm {d : ℕ} {G H : GeometricGraph d}
    (π : InexactMatching G H) (u : Point d) : π.symm.invPt u = π.mapPt u := by rfl

/-- `mapPt` is injective on matched vertices. -/
theorem InexactMatching.mapPt_injective {d : ℕ} {G H : GeometricGraph d}
    (π : InexactMatching G H) {u₁ u₂ v : Point d}
    (h₁ : π.mapPt u₁ = some v) (h₂ : π.mapPt u₂ = some v) : u₁ = u₂ := by
  rw [π.mapPt_eq_some_iff_invPt] at h₁ h₂
  rw [h₁] at h₂
  exact Option.some.inj h₂

/-- `mapPt` of a composition `π₂.comp π₁`. -/
theorem InexactMatching.mapPt_comp_eq_some_iff {d : ℕ} {G H I : GeometricGraph d}
    (π₂ : InexactMatching H I) (π₁ : InexactMatching G H) {u w : Point d} :
    (π₂.comp π₁).mapPt u = some w ↔ ∃ v, π₁.mapPt u = some v ∧ π₂.mapPt v = some w := by
  rw [InexactMatching.mapPt_eq_some_iff]
  constructor
  · rintro ⟨hu, hw, h⟩
    simp only [InexactMatching.comp, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨v, hv⟩, h₁, h₂⟩
    exact ⟨v, π₁.mapPt_eq_some_iff.mpr ⟨hu, hv, h₁⟩, π₂.mapPt_eq_some_iff.mpr ⟨hv, hw, h₂⟩⟩
  · rintro ⟨v, h₁, h₂⟩
    rcases π₁.mapPt_eq_some_iff.mp h₁ with ⟨hu, hv, hf₁⟩
    rcases π₂.mapPt_eq_some_iff.mp h₂ with ⟨_, hw, hf₂⟩
    refine ⟨hu, hw, ?_⟩
    simp [InexactMatching.comp, hf₁, hf₂]

private noncomputable def mapEdgeAux {d : ℕ} {G H : GeometricGraph d}
    (π : InexactMatching G H) (a b : Point d) : Option (Sym2 (Point d)) :=
  match π.mapPt a, π.mapPt b with
  | some a', some b' =>
      @ite _ (s(a', b') ∈ H.edges) (Classical.propDecidable _) (some s(a', b')) none
  | _, _ => none

private theorem mapEdgeAux_comm {d : ℕ} {G H : GeometricGraph d}
    (π : InexactMatching G H) (a b : Point d) :
    mapEdgeAux π a b = mapEdgeAux π b a := by
  unfold mapEdgeAux
  cases π.mapPt a <;> cases π.mapPt b
  · rfl
  · rfl
  · rfl
  · rename_i a' b'
    by_cases h : s(a', b') ∈ H.edges
    · simp [h, Sym2.eq_swap]
    · simp [h, Sym2.eq_swap]

/-- Forward edge matching `π(e) ∈ E^H ∪ {ε_E}` (`main.tex:561-570`): an edge `e = {u₁, u₂} ∈ E^G`
maps to `{π(u₁), π(u₂)}` if both endpoints are matched and `{π(u₁), π(u₂)} ∈ E^H`, and to
`none` (`ε_E`) otherwise. -/
noncomputable def InexactMatching.mapEdge {d : ℕ} {G H : GeometricGraph d}
    (π : InexactMatching G H) (e : Sym2 (Point d)) : Option (Sym2 (Point d)) :=
  Sym2.lift ⟨mapEdgeAux π, mapEdgeAux_comm π⟩ e

/-- Inverse edge matching `π⁻¹(f) ∈ E^G ∪ {ε_E}`. -/
noncomputable def InexactMatching.invEdge {d : ℕ} {G H : GeometricGraph d}
    (π : InexactMatching G H) (f : Sym2 (Point d)) : Option (Sym2 (Point d)) :=
  π.symm.mapEdge f

/-- `mapEdge` of `π.symm` is `π.invEdge`. -/
@[simp]
theorem InexactMatching.mapEdge_symm {d : ℕ} {G H : GeometricGraph d}
    (π : InexactMatching G H) (f : Sym2 (Point d)) : π.symm.mapEdge f = π.invEdge f := by rfl

/-- `invEdge` of `π.symm` is `π.mapEdge`. -/
@[simp]
theorem InexactMatching.invEdge_symm {d : ℕ} {G H : GeometricGraph d}
    (π : InexactMatching G H) (e : Sym2 (Point d)) : π.symm.invEdge e = π.mapEdge e := by rfl

/-- `mapEdge` evaluated on `s(a, b)` equals `some f` iff endpoints map to endpoints of `f ∈ E^H`. -/
theorem InexactMatching.mapEdge_mk_eq_some_iff {d : ℕ} {G H : GeometricGraph d}
    (π : InexactMatching G H) {a b : Point d} {f : Sym2 (Point d)} :
    π.mapEdge s(a, b) = some f ↔
      ∃ a' b', π.mapPt a = some a' ∧ π.mapPt b = some b' ∧ s(a', b') ∈ H.edges ∧
        s(a', b') = f := by
  change mapEdgeAux π a b = some f ↔ _
  unfold mapEdgeAux
  cases ha : π.mapPt a <;> cases hb : π.mapPt b
  · simp
  · simp
  · simp
  · rename_i a' b'
    simp only
    split_ifs with hab
    · constructor
      · intro h; exact ⟨a', b', rfl, rfl, hab, Option.some.inj h⟩
      · rintro ⟨_, _, h1, h2, _, h3⟩
        rw [Option.some.inj h1, Option.some.inj h2, h3]
    · constructor
      · intro h; exact absurd h (by simp)
      · rintro ⟨_, _, h1, h2, hmem, _⟩
        rw [← Option.some.inj h1, ← Option.some.inj h2] at hmem
        exact absurd hmem hab

/-- `mapEdge` on `refl` fixes every edge of `G`. -/
theorem InexactMatching.mapEdge_refl_of_mem {d : ℕ} {G : GeometricGraph d}
    {e : Sym2 (Point d)} (he : e ∈ G.edges) : (InexactMatching.refl G).mapEdge e = some e := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [InexactMatching.mapEdge_mk_eq_some_iff]
    exact ⟨a, b,
      InexactMatching.mapPt_refl_of_mem (G.edges_mem_vertices _ he a (by simp)),
      InexactMatching.mapPt_refl_of_mem (G.edges_mem_vertices _ he b (by simp)),
      he, rfl⟩

/-- `mapEdge` on the empty matching is always `none`. -/
@[simp]
theorem InexactMatching.mapEdge_empty {d : ℕ} (G H : GeometricGraph d) (e : Sym2 (Point d)) :
    (InexactMatching.empty G H).mapEdge e = none := by
  induction e using Sym2.ind with
  | _ a b =>
    cases h : (InexactMatching.empty G H).mapEdge s(a, b) with
    | none => rfl
    | some f =>
      rcases (InexactMatching.empty G H).mapEdge_mk_eq_some_iff.mp h with ⟨_, _, ha, _⟩
      simp at ha

/-- `invEdge` on the empty matching is always `none`. -/
@[simp]
theorem InexactMatching.invEdge_empty {d : ℕ} (G H : GeometricGraph d) (f : Sym2 (Point d)) :
    (InexactMatching.empty G H).invEdge f = none := by
  induction f using Sym2.ind with
  | _ a b =>
    cases h : (InexactMatching.empty G H).invEdge s(a, b) with
    | none => rfl
    | some e =>
      rcases (InexactMatching.empty G H).symm.mapEdge_mk_eq_some_iff.mp h with ⟨_, _, ha, _⟩
      simp [InexactMatching.mapPt_symm] at ha

/-- `mapEdge` and `invEdge` establish a partial bijection between `G.edges` and `H.edges`. -/
theorem InexactMatching.mapEdge_eq_some_iff_invEdge {d : ℕ} {G H : GeometricGraph d}
    (π : InexactMatching G H) {e f : Sym2 (Point d)} (he : e ∈ G.edges) (hf : f ∈ H.edges) :
    π.mapEdge e = some f ↔ π.invEdge f = some e := by
  induction e using Sym2.ind with
  | _ a b =>
    induction f using Sym2.ind with
    | _ c e' =>
      rw [InexactMatching.invEdge, π.mapEdge_mk_eq_some_iff, π.symm.mapEdge_mk_eq_some_iff]
      constructor
      · rintro ⟨a', b', ha, hb, _, hseq⟩
        have ha' : π.symm.mapPt a' = some a := π.mapPt_eq_some_iff_invPt.mp ha
        have hb' : π.symm.mapPt b' = some b := π.mapPt_eq_some_iff_invPt.mp hb
        rcases Sym2.eq_iff.mp hseq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨a, b, ha', hb', he, rfl⟩
        · exact ⟨b, a, hb', ha', by rwa [Sym2.eq_swap], Sym2.eq_swap⟩
      · rintro ⟨c', d', hc, hd, _, hseq⟩
        have hc' : π.mapPt c' = some c := π.mapPt_eq_some_iff_invPt.mpr hc
        have hd' : π.mapPt d' = some e' := π.mapPt_eq_some_iff_invPt.mpr hd
        rcases Sym2.eq_iff.mp hseq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨c, e', hc', hd', hf, rfl⟩
        · exact ⟨e', c, hd', hc', by rwa [Sym2.eq_swap], Sym2.eq_swap⟩

/-- Any image edge of `π.mapEdge` lies in `H.edges`. -/
theorem InexactMatching.mem_edges_of_mapEdge_eq_some {d : ℕ} {G H : GeometricGraph d}
    (π : InexactMatching G H) {e f : Sym2 (Point d)} (h : π.mapEdge e = some f) :
    f ∈ H.edges := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases π.mapEdge_mk_eq_some_iff.mp h with ⟨_, _, _, _, hmem, rfl⟩
    exact hmem

/-- `mapEdge` is injective on matched edges of `G`. -/
theorem InexactMatching.mapEdge_injective {d : ℕ} {G H : GeometricGraph d}
    (π : InexactMatching G H) {e₁ e₂ f : Sym2 (Point d)}
    (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges)
    (h₁ : π.mapEdge e₁ = some f) (h₂ : π.mapEdge e₂ = some f) : e₁ = e₂ := by
  have hf : f ∈ H.edges := π.mem_edges_of_mapEdge_eq_some h₁
  have hi₁ := (π.mapEdge_eq_some_iff_invEdge he₁ hf).mp h₁
  have hi₂ := (π.mapEdge_eq_some_iff_invEdge he₂ hf).mp h₂
  rw [hi₁] at hi₂
  exact Option.some.inj hi₂

/-- **Definition 8 (Cost of a Matching)** (`eqn:split-ggd`, `main.tex:574-588`):
the four-term cost of an inexact matching `π ∈ Π(G, H)`. -/
noncomputable def InexactMatching.cost {d : ℕ} (C_V C_E : ℝ) {G H : GeometricGraph d}
    (π : InexactMatching G H) : ℝ :=
  (∑ u ∈ G.vertices.filter (fun u ↦ (π.mapPt u).isSome),
      C_V * optDist (some u) (π.mapPt u)) +
  (∑ e ∈ G.edges.filter (fun e ↦ (π.mapEdge e).isSome),
      C_E * |edgeLen e - optEdgeLen (π.mapEdge e)|) +
  (∑ e ∈ G.edges.filter (fun e ↦ (π.mapEdge e).isNone),
      C_E * edgeLen e) +
  (∑ f ∈ H.edges.filter (fun f ↦ (π.invEdge f).isNone),
      C_E * edgeLen f)

/-- Unified sum expansion of `InexactMatching.cost` over `G.vertices`, `G.edges`, and `H.edges`. -/
theorem InexactMatching.cost_eq_sums {d : ℕ} (C_V C_E : ℝ) {G H : GeometricGraph d}
    (π : InexactMatching G H) :
    π.cost C_V C_E =
      (∑ u ∈ G.vertices, C_V * optDist (some u) (π.mapPt u)) +
      (∑ e ∈ G.edges,
        match π.mapEdge e with
        | some f => C_E * |edgeLen e - edgeLen f|
        | none => C_E * edgeLen e) +
      (∑ f ∈ H.edges,
        match π.invEdge f with
        | some _ => 0
        | none => C_E * edgeLen f) := by
  unfold InexactMatching.cost
  have h1 :
      (∑ u ∈ G.vertices.filter (fun u ↦ (π.mapPt u).isSome),
          C_V * optDist (some u) (π.mapPt u)) =
      ∑ u ∈ G.vertices, C_V * optDist (some u) (π.mapPt u) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rcases Option.eq_none_or_eq_some (π.mapPt u) with h | ⟨v, h⟩ <;> simp [h]
  have h23 :
      (∑ e ∈ G.edges.filter (fun e ↦ (π.mapEdge e).isSome),
          C_E * |edgeLen e - optEdgeLen (π.mapEdge e)|) +
      (∑ e ∈ G.edges.filter (fun e ↦ (π.mapEdge e).isNone),
          C_E * edgeLen e) =
      ∑ e ∈ G.edges,
        match π.mapEdge e with
        | some f => C_E * |edgeLen e - edgeLen f|
        | none => C_E * edgeLen e := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rcases Option.eq_none_or_eq_some (π.mapEdge e) with h | ⟨f, h⟩ <;> simp [h]
  have h4 :
      (∑ f ∈ H.edges.filter (fun f ↦ (π.invEdge f).isNone),
          C_E * edgeLen f) =
      ∑ f ∈ H.edges,
        match π.invEdge f with
        | some _ => 0
        | none => C_E * edgeLen f := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rcases Option.eq_none_or_eq_some (π.invEdge f) with h | ⟨e, h⟩ <;> simp [h]
  linarith

/-- Every matching has nonnegative cost when `0 ≤ C_V` and `0 ≤ C_E`. -/
theorem InexactMatching.cost_nonneg {d : ℕ} {C_V C_E : ℝ} (hCV : 0 ≤ C_V) (hCE : 0 ≤ C_E)
    {G H : GeometricGraph d} (π : InexactMatching G H) : 0 ≤ π.cost C_V C_E := by
  unfold InexactMatching.cost
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
  · exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg hCV (optDist_nonneg _ _)
  · exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg hCE (abs_nonneg _)
  · exact Finset.sum_nonneg fun e _ ↦ mul_nonneg hCE (edgeLen_nonneg e)
  · exact Finset.sum_nonneg fun f _ ↦ mul_nonneg hCE (edgeLen_nonneg f)

/-- Cost of the trivial empty matching `π₀` is `C_E * (Vol(G) + Vol(H))` (`main.tex:683`). -/
theorem InexactMatching.cost_empty {d : ℕ} (C_V C_E : ℝ) (G H : GeometricGraph d) :
    (InexactMatching.empty G H).cost C_V C_E = C_E * (G.volume + H.volume) := by
  rw [InexactMatching.cost_eq_sums]
  simp only [InexactMatching.mapPt_empty, optDist_none_right, mul_zero, Finset.sum_const_zero,
    zero_add, InexactMatching.mapEdge_empty, InexactMatching.invEdge_empty]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, GeometricGraph.volume_eq_sum,
    GeometricGraph.volume_eq_sum]

/-- Cost of the identity matching is zero. -/
theorem InexactMatching.cost_refl {d : ℕ} (C_V C_E : ℝ) (G : GeometricGraph d) :
    (InexactMatching.refl G).cost C_V C_E = 0 := by
  rw [InexactMatching.cost_eq_sums]
  have h1 : ∑ u ∈ G.vertices, C_V * optDist (some u) ((InexactMatching.refl G).mapPt u) = 0 :=
    Finset.sum_eq_zero fun u hu ↦ by simp [InexactMatching.mapPt_refl_of_mem hu]
  have h2 : ∑ e ∈ G.edges,
      (match (InexactMatching.refl G).mapEdge e with
      | some f => C_E * |edgeLen e - edgeLen f|
      | none => C_E * edgeLen e) = 0 :=
    Finset.sum_eq_zero fun e he ↦ by simp [InexactMatching.mapEdge_refl_of_mem he]
  have h3 : ∑ f ∈ G.edges,
      (match (InexactMatching.refl G).invEdge f with
      | some _ => (0 : ℝ)
      | none => C_E * edgeLen f) = 0 :=
    Finset.sum_eq_zero fun f hf ↦ by
      have : (InexactMatching.refl G).invEdge f = some f :=
        InexactMatching.mapEdge_refl_of_mem hf
      simp [this]
  rw [h1, h2, h3]
  ring

/-- The inverse matching `π⁻¹` has the exact same cost as `π` (`main.tex:706-708`). -/
theorem InexactMatching.cost_symm {d : ℕ} (C_V C_E : ℝ) {G H : GeometricGraph d}
    (π : InexactMatching G H) : π.symm.cost C_V C_E = π.cost C_V C_E := by
  unfold InexactMatching.cost
  have hv :
      (∑ v ∈ H.vertices.filter (fun v ↦ (π.symm.mapPt v).isSome),
          C_V * optDist (some v) (π.symm.mapPt v)) =
      ∑ u ∈ G.vertices.filter (fun u ↦ (π.mapPt u).isSome),
          C_V * optDist (some u) (π.mapPt u) := by
    refine Finset.sum_bij
      (fun v hv ↦ (π.symm.mapPt v).get (Finset.mem_filter.mp hv).2) ?_ ?_ ?_ ?_
    · intro v hv
      have hs := (Finset.mem_filter.mp hv).2
      rcases Option.isSome_iff_exists.mp hs with ⟨u, hu⟩
      have hget : (π.symm.mapPt v).get hs = u := by simp [hu]
      have hfwd : π.mapPt u = some v := π.mapPt_eq_some_iff_invPt.mpr hu
      rw [hget]
      exact Finset.mem_filter.mpr ⟨(π.mapPt_eq_some_iff.mp hfwd).1, by simp [hfwd]⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hv₁).2 with ⟨u₁, hu₁⟩
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hv₂).2 with ⟨u₂, hu₂⟩
      have h1 : (π.symm.mapPt v₁).get (Finset.mem_filter.mp hv₁).2 = u₁ := by simp [hu₁]
      have h2 : (π.symm.mapPt v₂).get (Finset.mem_filter.mp hv₂).2 = u₂ := by simp [hu₂]
      rw [h1, h2] at heq
      have hf1 := π.mapPt_eq_some_iff_invPt.mpr hu₁
      have hf2 := π.mapPt_eq_some_iff_invPt.mpr hu₂
      rw [heq] at hf1
      exact Option.some.inj (hf1.symm.trans hf2)
    · intro u hu
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hu).2 with ⟨v, hv⟩
      have hinv : π.symm.mapPt v = some u := π.mapPt_eq_some_iff_invPt.mp hv
      refine ⟨v, Finset.mem_filter.mpr ⟨π.mem_vertices_of_mapPt_eq_some hv, by simp [hinv]⟩, ?_⟩
      simp [hinv]
    · intro v hv
      have hs := (Finset.mem_filter.mp hv).2
      rcases Option.isSome_iff_exists.mp hs with ⟨u, hu⟩
      have hget : (π.symm.mapPt v).get hs = u := by simp [hu]
      have hfwd : π.mapPt u = some v := π.mapPt_eq_some_iff_invPt.mpr hu
      rw [hget, hu, hfwd, optDist_some_some, optDist_some_some, dist_comm]
  have he :
      (∑ f ∈ H.edges.filter (fun f ↦ (π.symm.mapEdge f).isSome),
          C_E * |edgeLen f - optEdgeLen (π.symm.mapEdge f)|) =
      ∑ e ∈ G.edges.filter (fun e ↦ (π.mapEdge e).isSome),
          C_E * |edgeLen e - optEdgeLen (π.mapEdge e)| := by
    refine Finset.sum_bij
      (fun f hf ↦ (π.symm.mapEdge f).get (Finset.mem_filter.mp hf).2) ?_ ?_ ?_ ?_
    · intro f hf
      have hfH := (Finset.mem_filter.mp hf).1
      have hs := (Finset.mem_filter.mp hf).2
      rcases Option.isSome_iff_exists.mp hs with ⟨e, he'⟩
      have hget : (π.symm.mapEdge f).get hs = e := by simp [he']
      have heG := π.symm.mem_edges_of_mapEdge_eq_some he'
      have hfwd := (π.mapEdge_eq_some_iff_invEdge heG hfH).mpr he'
      rw [hget]
      exact Finset.mem_filter.mpr ⟨heG, by simp [hfwd]⟩
    · intro f₁ hf₁ f₂ hf₂ heq
      have hf₁H := (Finset.mem_filter.mp hf₁).1
      have hf₂H := (Finset.mem_filter.mp hf₂).1
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hf₁).2 with ⟨e₁, he₁⟩
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hf₂).2 with ⟨e₂, he₂⟩
      have h1 : (π.symm.mapEdge f₁).get (Finset.mem_filter.mp hf₁).2 = e₁ := by simp [he₁]
      have h2 : (π.symm.mapEdge f₂).get (Finset.mem_filter.mp hf₂).2 = e₂ := by simp [he₂]
      rw [h1, h2] at heq
      have he₁G := π.symm.mem_edges_of_mapEdge_eq_some he₁
      have he₂G := π.symm.mem_edges_of_mapEdge_eq_some he₂
      have hf1 := (π.mapEdge_eq_some_iff_invEdge he₁G hf₁H).mpr he₁
      have hf2 := (π.mapEdge_eq_some_iff_invEdge he₂G hf₂H).mpr he₂
      rw [heq] at hf1
      exact Option.some.inj (hf1.symm.trans hf2)
    · intro e he
      have heG := (Finset.mem_filter.mp he).1
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp he).2 with ⟨f, hf⟩
      have hfH := π.mem_edges_of_mapEdge_eq_some hf
      have hinv : π.symm.mapEdge f = some e := (π.mapEdge_eq_some_iff_invEdge heG hfH).mp hf
      exact ⟨f, Finset.mem_filter.mpr ⟨hfH, by simp [hinv]⟩, by simp [hinv]⟩
    · intro f hf
      have hfH := (Finset.mem_filter.mp hf).1
      have hs := (Finset.mem_filter.mp hf).2
      rcases Option.isSome_iff_exists.mp hs with ⟨e, he'⟩
      have hget : (π.symm.mapEdge f).get hs = e := by simp [he']
      have heG := π.symm.mem_edges_of_mapEdge_eq_some he'
      have hfwd := (π.mapEdge_eq_some_iff_invEdge heG hfH).mpr he'
      rw [hget, he', hfwd, optEdgeLen_some, optEdgeLen_some, abs_sub_comm]
  rw [hv, he]
  simp only [InexactMatching.mapEdge_symm, InexactMatching.invEdge_symm]
  linarith

/-- **Definition 9 (Geometric Graph Distance, GGD)** (`def:ggd`, `main.tex:590-594`):
the minimum cost of an inexact matching between `G` and `H`. -/
noncomputable def ggd {d : ℕ} (C_V C_E : ℝ) (G H : GeometricGraph d) : ℝ :=
  sInf (Set.range fun π : InexactMatching G H ↦ π.cost C_V C_E)

/-- `ggd(G, H)` is bounded above by the cost of any inexact matching `π ∈ Π(G, H)`. -/
theorem ggd_le_cost {d : ℕ} (C_V C_E : ℝ) {G H : GeometricGraph d}
    (π : InexactMatching G H) : ggd C_V C_E G H ≤ π.cost C_V C_E := by
  apply csInf_le
  · exact (Set.finite_range _).bddBelow
  · exact ⟨π, rfl⟩

/-- The minimum `ggd(G, H)` is always attained by some inexact matching `π ∈ Π(G, H)`
(`def:ggd`, `main.tex:593`). -/
theorem exists_matching_cost_eq_ggd {d : ℕ} (C_V C_E : ℝ) (G H : GeometricGraph d) :
    ∃ π : InexactMatching G H, π.cost C_V C_E = ggd C_V C_E G H := by
  obtain ⟨π₀, hmin⟩ := Finite.exists_min (fun π : InexactMatching G H ↦ π.cost C_V C_E)
  refine ⟨π₀, le_antisymm ?_ (ggd_le_cost C_V C_E π₀)⟩
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨π, rfl⟩
  exact hmin π

/-- `ggd(G, H) ≤ c` iff there exists an inexact matching of cost at most `c`. -/
theorem ggd_le_iff {d : ℕ} {C_V C_E : ℝ} {G H : GeometricGraph d} {c : ℝ} :
    ggd C_V C_E G H ≤ c ↔ ∃ π : InexactMatching G H, π.cost C_V C_E ≤ c := by
  constructor
  · intro h
    obtain ⟨π, hπ⟩ := exists_matching_cost_eq_ggd C_V C_E G H
    exact ⟨π, hπ.le.trans h⟩
  · rintro ⟨π, hπ⟩
    exact (ggd_le_cost C_V C_E π).trans hπ

/-! ### Volume lower bound and polynomial-time bounds (Lemma 4, Proposition 2) -/

/-- **Lemma 4** (`lem:vol`, `main.tex:598-665`): lower bound on the cost of any inexact matching
in terms of the vertex translation sum, `C_E |Vol(G) - Vol(H)|`, and twice the smaller deleted
edge cost. -/
theorem matchingCost_ge_vol_diff {d : ℕ} {C_V C_E : ℝ} (hCE : 0 ≤ C_E)
    {G H : GeometricGraph d} (π : InexactMatching G H) :
    (∑ u ∈ G.vertices, C_V * optDist (some u) (π.mapPt u)) +
    C_E * |G.volume - H.volume| +
    2 * min
      (∑ e ∈ G.edges.filter (fun e ↦ (π.mapEdge e).isNone), C_E * edgeLen e)
      (∑ f ∈ H.edges.filter (fun f ↦ (π.invEdge f).isNone), C_E * edgeLen f)
    ≤ π.cost C_V C_E := by
  let M_G := G.edges.filter (fun e ↦ (π.mapEdge e).isSome)
  let D_G := G.edges.filter (fun e ↦ (π.mapEdge e).isNone)
  let M_H := H.edges.filter (fun f ↦ (π.invEdge f).isSome)
  let D_H := H.edges.filter (fun f ↦ (π.invEdge f).isNone)
  have hmatched : ∑ e ∈ M_G, optEdgeLen (π.mapEdge e) = ∑ f ∈ M_H, edgeLen f := by
    refine Finset.sum_bij (fun e he ↦ (π.mapEdge e).get (Finset.mem_filter.mp he).2) ?_ ?_ ?_ ?_
    · intro e he
      have heG := (Finset.mem_filter.mp he).1
      have hs := (Finset.mem_filter.mp he).2
      rcases Option.isSome_iff_exists.mp hs with ⟨f, hf⟩
      have hget : (π.mapEdge e).get hs = f := by simp [hf]
      have hfH := π.mem_edges_of_mapEdge_eq_some hf
      have hinv := (π.mapEdge_eq_some_iff_invEdge heG hfH).mp hf
      rw [hget]
      exact Finset.mem_filter.mpr ⟨hfH, by simp [hinv]⟩
    · intro e₁ he₁ e₂ he₂ heq
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp he₁).2 with ⟨f₁, hf₁⟩
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp he₂).2 with ⟨f₂, hf₂⟩
      have h1 : (π.mapEdge e₁).get (Finset.mem_filter.mp he₁).2 = f₁ := by simp [hf₁]
      have h2 : (π.mapEdge e₂).get (Finset.mem_filter.mp he₂).2 = f₂ := by simp [hf₂]
      rw [h1, h2] at heq
      exact π.mapEdge_injective (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1
        hf₁ (heq ▸ hf₂)
    · intro f hf
      have hfH := (Finset.mem_filter.mp hf).1
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hf).2 with ⟨e, he⟩
      have heG := π.symm.mem_edges_of_mapEdge_eq_some he
      have hfwd := (π.mapEdge_eq_some_iff_invEdge heG hfH).mpr he
      exact ⟨e, Finset.mem_filter.mpr ⟨heG, by simp [hfwd]⟩, by simp [hfwd]⟩
    · intro e he
      have hs := (Finset.mem_filter.mp he).2
      rcases Option.isSome_iff_exists.mp hs with ⟨f, hf⟩
      have hget : (π.mapEdge e).get hs = f := by simp [hf]
      rw [hget, hf, optEdgeLen_some]
  have hvolG : G.volume = (∑ e ∈ M_G, edgeLen e) + (∑ e ∈ D_G, edgeLen e) := by
    rw [GeometricGraph.volume_eq_sum]
    have hsplit := Finset.sum_filter_add_sum_filter_not G.edges (fun e ↦ (π.mapEdge e).isSome)
      (fun e ↦ edgeLen e)
    rw [← hsplit]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext e; simp [D_G]
  have hvolH : H.volume = (∑ f ∈ M_H, edgeLen f) + (∑ f ∈ D_H, edgeLen f) := by
    rw [GeometricGraph.volume_eq_sum]
    have hsplit := Finset.sum_filter_add_sum_filter_not H.edges (fun f ↦ (π.invEdge f).isSome)
      (fun f ↦ edgeLen f)
    rw [← hsplit]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext f; simp [D_H]
  have htri1 :
      |(∑ e ∈ M_G, edgeLen e) - (∑ e ∈ M_G, optEdgeLen (π.mapEdge e))| ≤
      ∑ e ∈ M_G, |edgeLen e - optEdgeLen (π.mapEdge e)| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  set sG := ∑ e ∈ D_G, edgeLen e
  set sH := ∑ f ∈ D_H, edgeLen f
  have hvol_diff :
      |G.volume - H.volume| ≤
        (∑ e ∈ M_G, |edgeLen e - optEdgeLen (π.mapEdge e)|) + |sG - sH| := by
    have hrew : G.volume - H.volume =
        ((∑ e ∈ M_G, edgeLen e) - (∑ e ∈ M_G, optEdgeLen (π.mapEdge e))) + (sG - sH) := by
      rw [hvolG, hvolH, hmatched]
      ring
    rw [hrew]
    exact (abs_add_le _ _).trans (add_le_add htri1 le_rfl)
  have hmin_id : |sG - sH| + 2 * min sG sH = sG + sH := by
    rcases le_total sG sH with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  have hV :
      (∑ u ∈ G.vertices.filter (fun u ↦ (π.mapPt u).isSome),
        C_V * optDist (some u) (π.mapPt u)) =
      ∑ u ∈ G.vertices, C_V * optDist (some u) (π.mapPt u) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rcases Option.eq_none_or_eq_some (π.mapPt u) with h | ⟨v, h⟩ <;> simp [h]
  have hcost :
      π.cost C_V C_E =
        (∑ u ∈ G.vertices, C_V * optDist (some u) (π.mapPt u)) +
        C_E * (∑ e ∈ M_G, |edgeLen e - optEdgeLen (π.mapEdge e)|) +
        C_E * sG + C_E * sH := by
    unfold InexactMatching.cost
    rw [hV]
    change _ + (∑ e ∈ M_G, C_E * |edgeLen e - optEdgeLen (π.mapEdge e)|) +
      (∑ e ∈ D_G, C_E * edgeLen e) + (∑ f ∈ D_H, C_E * edgeLen f) = _
    rw [← Finset.mul_sum M_G, ← Finset.mul_sum D_G, ← Finset.mul_sum D_H]
  have hmin_mul :
      min (∑ e ∈ D_G, C_E * edgeLen e) (∑ f ∈ D_H, C_E * edgeLen f) = C_E * min sG sH := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_min_of_nonneg _ _ hCE]
  rw [hcost, hmin_mul]
  have hmul := mul_le_mul_of_nonneg_left hvol_diff hCE
  linarith [mul_add C_E (∑ e ∈ M_G, |edgeLen e - optEdgeLen (π.mapEdge e)|) |sG - sH|,
    congrArg (C_E * ·) hmin_id]

/-- **Proposition 2 (Bounding the GGD)** (`prop:vol`, `main.tex:668-684`):
`C_E |Vol(G) - Vol(H)| ≤ GGD(G, H) ≤ C_E (Vol(G) + Vol(H))`. -/
theorem ggd_bounds_vol {d : ℕ} {C_V C_E : ℝ} (hCV : 0 ≤ C_V) (hCE : 0 ≤ C_E)
    (G H : GeometricGraph d) :
    C_E * |G.volume - H.volume| ≤ ggd C_V C_E G H ∧
    ggd C_V C_E G H ≤ C_E * (G.volume + H.volume) := by
  constructor
  · obtain ⟨π, hπ⟩ := exists_matching_cost_eq_ggd C_V C_E G H
    rw [← hπ]
    have hlem := matchingCost_ge_vol_diff (C_V := C_V) hCE π
    have hv : 0 ≤ ∑ u ∈ G.vertices, C_V * optDist (some u) (π.mapPt u) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg hCV (optDist_nonneg _ _)
    have hmin : 0 ≤ min
        (∑ e ∈ G.edges.filter (fun e ↦ (π.mapEdge e).isNone), C_E * edgeLen e)
        (∑ f ∈ H.edges.filter (fun f ↦ (π.invEdge f).isNone), C_E * edgeLen f) :=
      le_min (Finset.sum_nonneg fun e _ ↦ mul_nonneg hCE (edgeLen_nonneg e))
        (Finset.sum_nonneg fun f _ ↦ mul_nonneg hCE (edgeLen_nonneg f))
    linarith
  · calc ggd C_V C_E G H ≤ (InexactMatching.empty G H).cost C_V C_E :=
          ggd_le_cost C_V C_E _
      _ = C_E * (G.volume + H.volume) := InexactMatching.cost_empty C_V C_E G H

/-! ### Metric properties of GGD (Proposition 3) -/

/-- GGD is nonnegative (`prop:ggd-metric`, `main.tex:693-695`). -/
theorem ggd_nonneg {d : ℕ} {C_V C_E : ℝ} (hCV : 0 ≤ C_V) (hCE : 0 ≤ C_E)
    (G H : GeometricGraph d) : 0 ≤ ggd C_V C_E G H := by
  obtain ⟨π, hπ⟩ := exists_matching_cost_eq_ggd C_V C_E G H
  rw [← hπ]
  exact π.cost_nonneg hCV hCE

/-- GGD from a geometric graph to itself is zero. -/
theorem ggd_self {d : ℕ} {C_V C_E : ℝ} (hCV : 0 ≤ C_V) (hCE : 0 ≤ C_E)
    (G : GeometricGraph d) : ggd C_V C_E G G = 0 := by
  apply le_antisymm
  · calc ggd C_V C_E G G ≤ (InexactMatching.refl G).cost C_V C_E := ggd_le_cost C_V C_E _
      _ = 0 := InexactMatching.cost_refl C_V C_E G
  · exact ggd_nonneg hCV hCE G G

/-- GGD is symmetric (`prop:ggd-metric`, `main.tex:706-708`). -/
theorem ggd_symm {d : ℕ} (C_V C_E : ℝ) (G H : GeometricGraph d) :
    ggd C_V C_E G H = ggd C_V C_E H G := by
  apply le_antisymm
  · obtain ⟨π, hπ⟩ := exists_matching_cost_eq_ggd C_V C_E H G
    calc ggd C_V C_E G H ≤ π.symm.cost C_V C_E := ggd_le_cost C_V C_E π.symm
      _ = π.cost C_V C_E := π.cost_symm C_V C_E
      _ = ggd C_V C_E H G := hπ
  · obtain ⟨π, hπ⟩ := exists_matching_cost_eq_ggd C_V C_E G H
    calc ggd C_V C_E H G ≤ π.symm.cost C_V C_E := ggd_le_cost C_V C_E π.symm
      _ = π.cost C_V C_E := π.cost_symm C_V C_E
      _ = ggd C_V C_E G H := hπ

private theorem mapEdge_comp_of_mapEdge_some {d : ℕ} {G H I : GeometricGraph d}
    (π₂ : InexactMatching H I) (π₁ : InexactMatching G H) {e f : Sym2 (Point d)}
    (h₁ : π₁.mapEdge e = some f) : (π₂.comp π₁).mapEdge e = π₂.mapEdge f := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases π₁.mapEdge_mk_eq_some_iff.mp h₁ with ⟨a', b', ha, hb, _, rfl⟩
    cases h₂ : π₂.mapEdge s(a', b') with
    | some g =>
      rw [InexactMatching.mapEdge_mk_eq_some_iff] at h₂ ⊢
      rcases h₂ with ⟨a'', b'', ha', hb', hmem, rfl⟩
      exact ⟨a'', b'',
        (π₂.mapPt_comp_eq_some_iff π₁).mpr ⟨a', ha, ha'⟩,
        (π₂.mapPt_comp_eq_some_iff π₁).mpr ⟨b', hb, hb'⟩,
        hmem, rfl⟩
    | none =>
      cases h₃ : (π₂.comp π₁).mapEdge s(a, b) with
      | none => rfl
      | some g =>
        rcases (π₂.comp π₁).mapEdge_mk_eq_some_iff.mp h₃ with ⟨a'', b'', ha'', hb'', hmem, rfl⟩
        rcases (π₂.mapPt_comp_eq_some_iff π₁).mp ha'' with ⟨a₁, ha₁, ha₁'⟩
        rcases (π₂.mapPt_comp_eq_some_iff π₁).mp hb'' with ⟨b₁, hb₁, hb₁'⟩
        rw [ha] at ha₁; rw [hb] at hb₁
        cases Option.some.inj ha₁; cases Option.some.inj hb₁
        have : π₂.mapEdge s(a', b') = some s(a'', b'') :=
          π₂.mapEdge_mk_eq_some_iff.mpr ⟨a'', b'', ha₁', hb₁', hmem, rfl⟩
        rw [h₂] at this
        exact absurd this (by simp)

private theorem invEdge_eq_none_of_comp_some_and_first_none {d : ℕ} {G H I : GeometricGraph d}
    (π₂ : InexactMatching H I) (π₁ : InexactMatching G H) {e g : Sym2 (Point d)}
    (h₁ : π₁.mapEdge e = none) (hcomp : (π₂.comp π₁).mapEdge e = some g) :
    π₂.invEdge g = none := by
  cases h₂ : π₂.invEdge g with
  | none => rfl
  | some f =>
    exfalso
    have hgI : g ∈ I.edges := (π₂.comp π₁).mem_edges_of_mapEdge_eq_some hcomp
    have hfH : f ∈ H.edges := π₂.symm.mem_edges_of_mapEdge_eq_some h₂
    have h₂' : π₂.mapEdge f = some g := (π₂.mapEdge_eq_some_iff_invEdge hfH hgI).mpr h₂
    induction e using Sym2.ind with
    | _ a b =>
      rcases (π₂.comp π₁).mapEdge_mk_eq_some_iff.mp hcomp with ⟨a'', b'', ha'', hb'', _, rfl⟩
      rcases (π₂.mapPt_comp_eq_some_iff π₁).mp ha'' with ⟨a', ha, ha'⟩
      rcases (π₂.mapPt_comp_eq_some_iff π₁).mp hb'' with ⟨b', hb, hb'⟩
      induction f using Sym2.ind with
      | _ c d' =>
        rcases π₂.mapEdge_mk_eq_some_iff.mp h₂' with ⟨c', e', hc, hd, _, hseq⟩
        have hfeq : s(c, d') = s(a', b') := by
          rcases Sym2.eq_iff.mp hseq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [π₂.mapPt_injective hc ha', π₂.mapPt_injective hd hb']
          · rw [π₂.mapPt_injective hc hb', π₂.mapPt_injective hd ha', Sym2.eq_swap]
        rw [hfeq] at hfH
        have hmap : π₁.mapEdge s(a, b) = some s(a', b') :=
          π₁.mapEdge_mk_eq_some_iff.mpr ⟨a', b', ha, hb, hfH, rfl⟩
        rw [h₁] at hmap
        exact absurd hmap (by simp)

/-- Subadditivity of matching cost under composition (`main.tex:727-728`). -/
theorem InexactMatching.cost_comp_le {d : ℕ} {C_V C_E : ℝ} (hCV : 0 ≤ C_V) (hCE : 0 ≤ C_E)
    {G H I : GeometricGraph d} (π₂ : InexactMatching H I) (π₁ : InexactMatching G H) :
    (π₂.comp π₁).cost C_V C_E ≤ π₁.cost C_V C_E + π₂.cost C_V C_E := by
  classical
  rw [InexactMatching.cost_eq_sums, InexactMatching.cost_eq_sums, InexactMatching.cost_eq_sums]
  -- 1. Vertex translation bound.
  have hV :
      ∑ u ∈ G.vertices, C_V * optDist (some u) ((π₂.comp π₁).mapPt u) ≤
        (∑ u ∈ G.vertices, C_V * optDist (some u) (π₁.mapPt u)) +
        (∑ v ∈ H.vertices, C_V * optDist (some v) (π₂.mapPt v)) := by
    have hstep :
        ∑ u ∈ G.vertices, C_V * optDist (some u) ((π₂.comp π₁).mapPt u) ≤
        ∑ u ∈ G.vertices,
          (C_V * optDist (some u) (π₁.mapPt u) +
            match π₁.mapPt u with
            | some v => C_V * optDist (some v) (π₂.mapPt v)
            | none => 0) := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      cases hc : (π₂.comp π₁).mapPt u with
      | none =>
        simp only [optDist_none_right, mul_zero]
        refine add_nonneg (mul_nonneg hCV (optDist_nonneg _ _)) ?_
        cases π₁.mapPt u with
        | none => simp
        | some v => exact mul_nonneg hCV (optDist_nonneg _ _)
      | some w =>
        rcases (π₂.mapPt_comp_eq_some_iff π₁).mp hc with ⟨v, h₁, h₂⟩
        simp only [h₁, h₂, optDist_some_some]
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (dist_triangle u v w) hCV
    refine hstep.trans ?_
    rw [Finset.sum_add_distrib]
    gcongr
    let M := G.vertices.filter (fun u ↦ (π₁.mapPt u).isSome)
    let fH : Point d → Point d := fun u ↦ (π₁.mapPt u).getD 0
    have hsub : M.image fH ⊆ H.vertices := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hu).2 with ⟨v', hv'⟩
      have hfH : fH u = v' := by simp [fH, hv']
      rw [hfH]
      exact π₁.mem_vertices_of_mapPt_eq_some hv'
    have hinj : Set.InjOn fH M := by
      intro u₁ hu₁ u₂ hu₂ heq
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hu₁).2 with ⟨v₁, hv₁⟩
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hu₂).2 with ⟨v₂, hv₂⟩
      have h1 : fH u₁ = v₁ := by simp [fH, hv₁]
      have h2 : fH u₂ = v₂ := by simp [fH, hv₂]
      rw [h1, h2] at heq
      exact π₁.mapPt_injective hv₁ (heq ▸ hv₂)
    have hrew :
        (∑ u ∈ G.vertices,
          match π₁.mapPt u with
          | some v => C_V * optDist (some v) (π₂.mapPt v)
          | none => 0) =
        ∑ v ∈ M.image fH, C_V * optDist (some v) (π₂.mapPt v) := by
      rw [Finset.sum_image hinj, ← Finset.sum_filter_add_sum_filter_not G.vertices
        (fun u ↦ (π₁.mapPt u).isSome)]
      have hzero :
          ∑ u ∈ G.vertices with ¬(π₁.mapPt u).isSome = true,
            (match π₁.mapPt u with
            | some v => C_V * optDist (some v) (π₂.mapPt v)
            | none => 0) = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by
          have hnone : π₁.mapPt u = none := Option.not_isSome_iff_eq_none.mp
            (by simpa using (Finset.mem_filter.mp hu).2)
          simp [hnone]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hu).2 with ⟨v, hv⟩
      simp [fH, hv]
    rw [hrew]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ ↦
      mul_nonneg hCV (optDist_nonneg _ _)
  -- 2. Edge cost bound.
  let eCost₁ (e : Sym2 (Point d)) : ℝ :=
    match π₁.mapEdge e with
    | some f => C_E * |edgeLen e - edgeLen f|
    | none => C_E * edgeLen e
  let eCost₂ (f : Sym2 (Point d)) : ℝ :=
    match π₂.mapEdge f with
    | some g => C_E * |edgeLen f - edgeLen g|
    | none => C_E * edgeLen f
  let dCost₁ (f : Sym2 (Point d)) : ℝ :=
    match π₁.invEdge f with
    | some _ => 0
    | none => C_E * edgeLen f
  let dCost₂ (g : Sym2 (Point d)) : ℝ :=
    match π₂.invEdge g with
    | some _ => 0
    | none => C_E * edgeLen g
  let eCostC (e : Sym2 (Point d)) : ℝ :=
    match (π₂.comp π₁).mapEdge e with
    | some g => C_E * |edgeLen e - edgeLen g|
    | none => C_E * edgeLen e
  let dCostC (g : Sym2 (Point d)) : ℝ :=
    match (π₂.comp π₁).invEdge g with
    | some _ => 0
    | none => C_E * edgeLen g
  have hEG :
      ∑ e ∈ G.edges, eCostC e ≤
        (∑ e ∈ G.edges, eCost₁ e) +
        (∑ e ∈ G.edges, match π₁.mapEdge e with | some f => eCost₂ f | none => 0) +
        (∑ e ∈ G.edges,
          match π₁.mapEdge e, (π₂.comp π₁).mapEdge e with
          | none, some g => C_E * edgeLen g
          | _, _ => 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    cases h₁ : π₁.mapEdge e with
    | some f =>
      have hcomp := mapEdge_comp_of_mapEdge_some π₂ π₁ h₁
      simp only [eCostC, eCost₁, eCost₂, h₁, hcomp, add_zero]
      cases h₂ : π₂.mapEdge f with
      | some g =>
        simp only
        have htri : |edgeLen e - edgeLen g| ≤
            |edgeLen e - edgeLen f| + |edgeLen f - edgeLen g| := by
          simpa [sub_add_sub_cancel] using abs_add_le (edgeLen e - edgeLen f)
            (edgeLen f - edgeLen g)
        nlinarith
      | none =>
        simp only
        have htri : edgeLen e ≤ |edgeLen e - edgeLen f| + edgeLen f := by
          have := abs_sub_le (edgeLen e) (edgeLen f) 0
          simp only [sub_zero, abs_of_nonneg (edgeLen_nonneg e),
            abs_of_nonneg (edgeLen_nonneg f)] at this
          exact this
        nlinarith
    | none =>
      simp only [eCostC, eCost₁, h₁, add_zero]
      cases hcomp : (π₂.comp π₁).mapEdge e with
      | none => simp
      | some g =>
        simp only
        have htri : |edgeLen e - edgeLen g| ≤ edgeLen e + edgeLen g := by
          have := abs_sub (edgeLen e) (edgeLen g)
          rwa [abs_of_nonneg (edgeLen_nonneg e), abs_of_nonneg (edgeLen_nonneg g)] at this
        nlinarith
  have hH_matched :
      (∑ e ∈ G.edges, match π₁.mapEdge e with | some f => eCost₂ f | none => 0) =
      ∑ f ∈ H.edges.filter (fun f ↦ (π₁.invEdge f).isSome), eCost₂ f := by
    rw [← Finset.sum_filter_add_sum_filter_not G.edges (fun e ↦ (π₁.mapEdge e).isSome)]
    have hzero : ∑ e ∈ G.edges with ¬(π₁.mapEdge e).isSome = true,
        (match π₁.mapEdge e with | some f => eCost₂ f | none => 0) = 0 :=
      Finset.sum_eq_zero fun e he ↦ by
        have hnone : π₁.mapEdge e = none := Option.not_isSome_iff_eq_none.mp
          (by simpa using (Finset.mem_filter.mp he).2)
        simp [hnone]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun e he ↦ (π₁.mapEdge e).get (Finset.mem_filter.mp he).2) ?_ ?_ ?_ ?_
    · intro e he
      have heG := (Finset.mem_filter.mp he).1
      have hs := (Finset.mem_filter.mp he).2
      rcases Option.isSome_iff_exists.mp hs with ⟨f, hf⟩
      have hget : (π₁.mapEdge e).get hs = f := by simp [hf]
      have hfH := π₁.mem_edges_of_mapEdge_eq_some hf
      have hinv := (π₁.mapEdge_eq_some_iff_invEdge heG hfH).mp hf
      rw [hget]
      exact Finset.mem_filter.mpr ⟨hfH, by simp [hinv]⟩
    · intro e₁ he₁ e₂ he₂ heq
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp he₁).2 with ⟨f₁, hf₁⟩
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp he₂).2 with ⟨f₂, hf₂⟩
      have h1 : (π₁.mapEdge e₁).get (Finset.mem_filter.mp he₁).2 = f₁ := by simp [hf₁]
      have h2 : (π₁.mapEdge e₂).get (Finset.mem_filter.mp he₂).2 = f₂ := by simp [hf₂]
      rw [h1, h2] at heq
      exact π₁.mapEdge_injective (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1
        hf₁ (heq ▸ hf₂)
    · intro f hf
      have hfH := (Finset.mem_filter.mp hf).1
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hf).2 with ⟨e, he⟩
      have heG := π₁.symm.mem_edges_of_mapEdge_eq_some he
      have hfwd := (π₁.mapEdge_eq_some_iff_invEdge heG hfH).mpr he
      exact ⟨e, Finset.mem_filter.mpr ⟨heG, by simp [hfwd]⟩, by simp [hfwd]⟩
    · intro e he
      have hs := (Finset.mem_filter.mp he).2
      rcases Option.isSome_iff_exists.mp hs with ⟨f, hf⟩
      have hget : (π₁.mapEdge e).get hs = f := by simp [hf]
      rw [hget, hf]
  have hI_case4 :
      (∑ e ∈ G.edges,
        match π₁.mapEdge e, (π₂.comp π₁).mapEdge e with
        | none, some g => C_E * edgeLen g
        | _, _ => 0) ≤
      ∑ g ∈ I.edges.filter (fun g ↦ ((π₂.comp π₁).invEdge g).isSome), dCost₂ g := by
    let S4 := G.edges.filter fun e ↦ (π₁.mapEdge e).isNone && ((π₂.comp π₁).mapEdge e).isSome
    rw [← Finset.sum_filter_add_sum_filter_not G.edges
      (fun e ↦ (π₁.mapEdge e).isNone && ((π₂.comp π₁).mapEdge e).isSome)]
    have hzero : ∑ e ∈ G.edges with ¬((π₁.mapEdge e).isNone && ((π₂.comp π₁).mapEdge e).isSome),
        (match π₁.mapEdge e, (π₂.comp π₁).mapEdge e with
        | none, some g => C_E * edgeLen g
        | _, _ => 0) = 0 :=
      Finset.sum_eq_zero fun e he ↦ by
        have hnot := (Finset.mem_filter.mp he).2
        cases h₁ : π₁.mapEdge e <;> cases hc : (π₂.comp π₁).mapEdge e <;> simp_all
    rw [hzero, add_zero]
    let fI : Sym2 (Point d) → Sym2 (Point d) := fun e ↦ ((π₂.comp π₁).mapEdge e).getD s(0, 0)
    have hsub : S4.image fI ⊆ I.edges.filter (fun g ↦ ((π₂.comp π₁).invEdge g).isSome) := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨e, he, rfl⟩
      have heG := (Finset.mem_filter.mp he).1
      have hs : ((π₂.comp π₁).mapEdge e).isSome = true :=
        (Bool.and_eq_true _ _).mp (Finset.mem_filter.mp he).2 |>.2
      rcases Option.isSome_iff_exists.mp hs with ⟨g', hg'⟩
      have hfI : fI e = g' := by simp [fI, hg']
      have hgI := (π₂.comp π₁).mem_edges_of_mapEdge_eq_some hg'
      have hi := ((π₂.comp π₁).mapEdge_eq_some_iff_invEdge heG hgI).mp hg'
      rw [hfI]
      exact Finset.mem_filter.mpr ⟨hgI, by simp [hi]⟩
    have hinj : Set.InjOn fI S4 := by
      intro e₁ he₁ e₂ he₂ heq
      have hs₁ := ((Bool.and_eq_true _ _).mp (Finset.mem_filter.mp he₁).2).2
      have hs₂ := ((Bool.and_eq_true _ _).mp (Finset.mem_filter.mp he₂).2).2
      rcases Option.isSome_iff_exists.mp hs₁ with ⟨g₁, hg₁⟩
      rcases Option.isSome_iff_exists.mp hs₂ with ⟨g₂, hg₂⟩
      have h1 : fI e₁ = g₁ := by simp [fI, hg₁]
      have h2 : fI e₂ = g₂ := by simp [fI, hg₂]
      rw [h1, h2] at heq
      exact (π₂.comp π₁).mapEdge_injective (Finset.mem_filter.mp he₁).1
        (Finset.mem_filter.mp he₂).1 hg₁ (heq ▸ hg₂)
    have hrew :
        (∑ e ∈ S4, match π₁.mapEdge e, (π₂.comp π₁).mapEdge e with
          | none, some g => C_E * edgeLen g
          | _, _ => 0) =
        ∑ g ∈ S4.image fI, dCost₂ g := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hand := (Bool.and_eq_true _ _).mp (Finset.mem_filter.mp he).2
      have h1 : π₁.mapEdge e = none := Option.isNone_iff_eq_none.mp hand.1
      rcases Option.isSome_iff_exists.mp hand.2 with ⟨g', hg'⟩
      have hfI : fI e = g' := by simp [fI, hg']
      have h2none := invEdge_eq_none_of_comp_some_and_first_none π₂ π₁ h1 hg'
      rw [h1, hg', hfI]
      simp [dCost₂, h2none]
    rw [hrew]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun g _ _ ↦ ?_
    simp only [dCost₂]
    cases π₂.invEdge g with
    | some _ => exact le_refl 0
    | none => exact mul_nonneg hCE (edgeLen_nonneg g)
  have hEI :
      ∑ g ∈ I.edges, dCostC g ≤
        (∑ g ∈ I.edges.filter (fun g ↦ !((π₂.comp π₁).invEdge g).isSome), dCost₂ g) +
        (∑ f ∈ H.edges.filter (fun f ↦ !(π₁.invEdge f).isSome), (eCost₂ f + dCost₁ f)) := by
    rw [← Finset.sum_filter_add_sum_filter_not I.edges
      (fun g ↦ ((π₂.comp π₁).invEdge g).isSome)]
    have hzero : ∑ g ∈ I.edges.filter (fun g ↦ ((π₂.comp π₁).invEdge g).isSome), dCostC g = 0 :=
      Finset.sum_eq_zero fun g hg ↦ by
        rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hg).2 with ⟨e, he⟩
        simp [dCostC, he]
    rw [hzero, zero_add]
    let U := I.edges.filter (fun g ↦ !((π₂.comp π₁).invEdge g).isSome)
    have hUeq : I.edges.filter (fun g ↦ ¬((π₂.comp π₁).invEdge g).isSome = true) = U := by
      ext g; simp [U]
    rw [hUeq]
    have hsplitU :
        ∑ g ∈ U, dCostC g ≤
        (∑ g ∈ U, dCost₂ g) +
        (∑ g ∈ U, match π₂.invEdge g with | some f => eCost₂ f + dCost₁ f | none => 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun g hg ↦ ?_
      have hgnone : (π₂.comp π₁).invEdge g = none :=
        Option.not_isSome_iff_eq_none.mp (by simpa using (Finset.mem_filter.mp hg).2)
      have hgI : g ∈ I.edges := (Finset.mem_filter.mp hg).1
      simp only [dCostC, dCost₂, hgnone]
      cases h₂ : π₂.invEdge g with
      | none => simp
      | some f =>
        have hfH : f ∈ H.edges := π₂.symm.mem_edges_of_mapEdge_eq_some h₂
        have h₂' : π₂.mapEdge f = some g := (π₂.mapEdge_eq_some_iff_invEdge hfH hgI).mpr h₂
        have hfnone : π₁.invEdge f = none := by
          cases h₁ : π₁.invEdge f with
          | none => rfl
          | some e =>
            exfalso
            have heG := π₁.symm.mem_edges_of_mapEdge_eq_some h₁
            have h₁' := (π₁.mapEdge_eq_some_iff_invEdge heG hfH).mpr h₁
            have hcomp := mapEdge_comp_of_mapEdge_some π₂ π₁ h₁'
            rw [h₂'] at hcomp
            have hi := ((π₂.comp π₁).mapEdge_eq_some_iff_invEdge heG hgI).mp hcomp
            rw [hgnone] at hi
            exact absurd hi (by simp)
        simp only [eCost₂, dCost₁, h₂', hfnone, zero_add]
        have htri : edgeLen g ≤ |edgeLen f - edgeLen g| + edgeLen f := by
          have := abs_sub_le (edgeLen g) (edgeLen f) 0
          simp only [sub_zero, abs_of_nonneg (edgeLen_nonneg g),
            abs_of_nonneg (edgeLen_nonneg f)] at this
          rwa [abs_sub_comm] at this
        nlinarith
    refine hsplitU.trans ?_
    gcongr
    let U2 := U.filter (fun g ↦ (π₂.invEdge g).isSome)
    rw [← Finset.sum_filter_add_sum_filter_not U (fun g ↦ (π₂.invEdge g).isSome)]
    have hzero2 : ∑ g ∈ U with ¬(π₂.invEdge g).isSome = true,
        (match π₂.invEdge g with | some f => eCost₂ f + dCost₁ f | none => 0) = 0 :=
      Finset.sum_eq_zero fun g hg ↦ by
        have hnone := Option.not_isSome_iff_eq_none.mp (by simpa using (Finset.mem_filter.mp hg).2)
        simp [hnone]
    rw [hzero2, add_zero]
    let fH : Sym2 (Point d) → Sym2 (Point d) := fun g ↦ (π₂.invEdge g).getD s(0, 0)
    have hsub : U2.image fH ⊆ H.edges.filter (fun f ↦ !(π₁.invEdge f).isSome) := by
      intro f hf
      rcases Finset.mem_image.mp hf with ⟨g, hg, rfl⟩
      have hgU := (Finset.mem_filter.mp hg).1
      have hgI := (Finset.mem_filter.mp hgU).1
      have hgnone : (π₂.comp π₁).invEdge g = none :=
        Option.not_isSome_iff_eq_none.mp (by simpa using (Finset.mem_filter.mp hgU).2)
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hg).2 with ⟨f', hf'⟩
      have hfH' : fH g = f' := by simp [fH, hf']
      have hfH := π₂.symm.mem_edges_of_mapEdge_eq_some hf'
      have h₂' := (π₂.mapEdge_eq_some_iff_invEdge hfH hgI).mpr hf'
      have hfnone : π₁.invEdge f' = none := by
        cases h₁ : π₁.invEdge f' with
        | none => rfl
        | some e =>
          exfalso
          have heG := π₁.symm.mem_edges_of_mapEdge_eq_some h₁
          have h₁' := (π₁.mapEdge_eq_some_iff_invEdge heG hfH).mpr h₁
          have hcomp := mapEdge_comp_of_mapEdge_some π₂ π₁ h₁'
          rw [h₂'] at hcomp
          have hi := ((π₂.comp π₁).mapEdge_eq_some_iff_invEdge heG hgI).mp hcomp
          rw [hgnone] at hi
          exact absurd hi (by simp)
      rw [hfH']
      exact Finset.mem_filter.mpr ⟨hfH, by simp [hfnone]⟩
    have hinj : Set.InjOn fH U2 := by
      intro g₁ hg₁ g₂ hg₂ heq
      have hg₁I := (Finset.mem_filter.mp (Finset.mem_filter.mp hg₁).1).1
      have hg₂I := (Finset.mem_filter.mp (Finset.mem_filter.mp hg₂).1).1
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hg₁).2 with ⟨f₁, hf₁⟩
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hg₂).2 with ⟨f₂, hf₂⟩
      have h1 : fH g₁ = f₁ := by simp [fH, hf₁]
      have h2 : fH g₂ = f₂ := by simp [fH, hf₂]
      rw [h1, h2] at heq
      exact π₂.symm.mapEdge_injective hg₁I hg₂I hf₁ (heq ▸ hf₂)
    have hrew :
        (∑ g ∈ U2, match π₂.invEdge g with | some f => eCost₂ f + dCost₁ f | none => 0) =
        ∑ f ∈ U2.image fH, (eCost₂ f + dCost₁ f) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hg).2 with ⟨f', hf'⟩
      have hfH' : fH g = f' := by simp [fH, hf']
      rw [hfH', hf']
    rw [hrew]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun f _ _ ↦ add_nonneg ?_ ?_
    · simp only [eCost₂]
      cases π₂.mapEdge f with
      | some g => exact mul_nonneg hCE (abs_nonneg _)
      | none => exact mul_nonneg hCE (edgeLen_nonneg f)
    · simp only [dCost₁]
      cases π₁.invEdge f with
      | some _ => exact le_refl 0
      | none => exact mul_nonneg hCE (edgeLen_nonneg f)
  have hH_comb :
      (∑ f ∈ H.edges.filter (fun f ↦ (π₁.invEdge f).isSome), eCost₂ f) +
      (∑ f ∈ H.edges.filter (fun f ↦ !(π₁.invEdge f).isSome), (eCost₂ f + dCost₁ f)) =
      (∑ f ∈ H.edges, eCost₂ f) + (∑ f ∈ H.edges, dCost₁ f) := by
    rw [Finset.sum_add_distrib]
    have hHeq : H.edges.filter (fun f ↦ !(π₁.invEdge f).isSome) =
        H.edges.filter (fun f ↦ ¬(π₁.invEdge f).isSome = true) := by
      ext f; simp
    rw [hHeq]
    have hH1 := Finset.sum_filter_add_sum_filter_not H.edges
      (fun f ↦ (π₁.invEdge f).isSome = true) eCost₂
    have hH2 := Finset.sum_filter_add_sum_filter_not H.edges
      (fun f ↦ (π₁.invEdge f).isSome = true) dCost₁
    have hzero : ∑ f ∈ H.edges with (π₁.invEdge f).isSome = true, dCost₁ f = 0 :=
      Finset.sum_eq_zero fun f hf ↦ by
        rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hf).2 with ⟨e, he⟩
        simp [dCost₁, he]
    linarith
  have hI_comb :
      (∑ g ∈ I.edges.filter (fun g ↦ ((π₂.comp π₁).invEdge g).isSome), dCost₂ g) +
      (∑ g ∈ I.edges.filter (fun g ↦ !((π₂.comp π₁).invEdge g).isSome), dCost₂ g) =
      ∑ g ∈ I.edges, dCost₂ g := by
    have hIeq : I.edges.filter (fun g ↦ !((π₂.comp π₁).invEdge g).isSome) =
        I.edges.filter (fun g ↦ ¬((π₂.comp π₁).invEdge g).isSome = true) := by
      ext g; simp
    rw [hIeq]
    exact Finset.sum_filter_add_sum_filter_not I.edges
      (fun g ↦ ((π₂.comp π₁).invEdge g).isSome = true) dCost₂
  change _ + (∑ e ∈ G.edges, eCostC e) + (∑ g ∈ I.edges, dCostC g) ≤
    (_ + (∑ e ∈ G.edges, eCost₁ e) + (∑ f ∈ H.edges, dCost₁ f)) +
    (_ + (∑ f ∈ H.edges, eCost₂ f) + (∑ g ∈ I.edges, dCost₂ g))
  linarith

/-- Triangle inequality for GGD (`prop:ggd-metric`, `main.tex:710-735`). -/
theorem ggd_triangle {d : ℕ} {C_V C_E : ℝ} (hCV : 0 ≤ C_V) (hCE : 0 ≤ C_E)
    (G H I : GeometricGraph d) :
    ggd C_V C_E G I ≤ ggd C_V C_E G H + ggd C_V C_E H I := by
  obtain ⟨π₁, h₁⟩ := exists_matching_cost_eq_ggd C_V C_E G H
  obtain ⟨π₂, h₂⟩ := exists_matching_cost_eq_ggd C_V C_E H I
  calc ggd C_V C_E G I ≤ (π₂.comp π₁).cost C_V C_E := ggd_le_cost C_V C_E _
    _ ≤ π₁.cost C_V C_E + π₂.cost C_V C_E := π₂.cost_comp_le hCV hCE π₁
    _ = ggd C_V C_E G H + ggd C_V C_E H I := by rw [h₁, h₂]

/-- Separability of GGD on `𝒢₀(ℝ^d)` (`prop:ggd-metric`, `main.tex:697-704`):
if `GGD(G, H) = 0` for graphs without isolated vertices and `C_V, C_E > 0`, then `G = H`. -/
theorem ggd_eq_zero_iff {d : ℕ} {C_V C_E : ℝ} (hCV : 0 < C_V) (hCE : 0 < C_E)
    (G H : GeometricGraphNoIsolated d) :
    ggd C_V C_E G.toGeometricGraph H.toGeometricGraph = 0 ↔ G = H := by
  constructor
  · intro hzero
    obtain ⟨π, hπ⟩ := exists_matching_cost_eq_ggd C_V C_E G.toGeometricGraph H.toGeometricGraph
    rw [hzero] at hπ
    rw [InexactMatching.cost_eq_sums] at hπ
    have hV_nn : 0 ≤ ∑ u ∈ G.vertices, C_V * optDist (some u) (π.mapPt u) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg hCV.le (optDist_nonneg _ _)
    have hEG_nn : 0 ≤ ∑ e ∈ G.edges,
        match π.mapEdge e with
        | some f => C_E * |edgeLen e - edgeLen f|
        | none => C_E * edgeLen e :=
      Finset.sum_nonneg fun e _ ↦ by
        cases π.mapEdge e with
        | some f => exact mul_nonneg hCE.le (abs_nonneg _)
        | none => exact mul_nonneg hCE.le (edgeLen_nonneg e)
    have hEH_nn : 0 ≤ ∑ f ∈ H.edges,
        match π.invEdge f with
        | some _ => (0 : ℝ)
        | none => C_E * edgeLen f :=
      Finset.sum_nonneg fun f _ ↦ by
        cases π.invEdge f with
        | some _ => exact le_refl 0
        | none => exact mul_nonneg hCE.le (edgeLen_nonneg f)
    have hV0 : ∑ u ∈ G.vertices, C_V * optDist (some u) (π.mapPt u) = 0 := by linarith
    have hEG0 : ∑ e ∈ G.edges,
        (match π.mapEdge e with
        | some f => C_E * |edgeLen e - edgeLen f|
        | none => C_E * edgeLen e) = 0 := by linarith
    have hEH0 : ∑ f ∈ H.edges,
        (match π.invEdge f with
        | some _ => (0 : ℝ)
        | none => C_E * edgeLen f) = 0 := by linarith
    have hG_edges_matched : ∀ e ∈ G.edges, ∃ f, π.mapEdge e = some f := by
      intro e he
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦ by
        cases π.mapEdge e' with
        | some f => exact mul_nonneg hCE.le (abs_nonneg _)
        | none => exact mul_nonneg hCE.le (edgeLen_nonneg e')).mp hEG0 e he
      cases hme : π.mapEdge e with
      | some f => exact ⟨f, rfl⟩
      | none =>
        simp only [hme] at hterm
        have hpos : 0 < C_E * edgeLen e :=
          mul_pos hCE (edgeLen_pos_iff.mpr (G.loopless e he))
        linarith
    have hH_edges_matched : ∀ f ∈ H.edges, ∃ e, π.invEdge f = some e := by
      intro f hf
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun f' _ ↦ by
        cases π.invEdge f' with
        | some _ => exact le_refl 0
        | none => exact mul_nonneg hCE.le (edgeLen_nonneg f')).mp hEH0 f hf
      cases hmf : π.invEdge f with
      | some e => exact ⟨e, rfl⟩
      | none =>
        simp only [hmf] at hterm
        have hpos : 0 < C_E * edgeLen f :=
          mul_pos hCE (edgeLen_pos_iff.mpr (H.loopless f hf))
        linarith
    have hfixG : ∀ u ∈ G.vertices, π.mapPt u = some u := by
      intro u hu
      obtain ⟨e, he, hue⟩ := G.noIsolated u hu
      obtain ⟨f, hme⟩ := hG_edges_matched e he
      have hu_matched : ∃ v, π.mapPt u = some v := by
        induction e using Sym2.ind with
        | _ a b =>
          rcases π.mapEdge_mk_eq_some_iff.mp hme with ⟨a', b', ha, hb, _, _⟩
          rcases Sym2.mem_iff.mp hue with rfl | rfl
          · exact ⟨a', ha⟩
          · exact ⟨b', hb⟩
      obtain ⟨v, hmv⟩ := hu_matched
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun u' _ ↦
        mul_nonneg hCV.le (optDist_nonneg _ _)).mp hV0 u hu
      simp only [hmv, optDist_some_some, mul_eq_zero] at hterm
      have hdist : dist u v = 0 := hterm.resolve_left hCV.ne'
      have huv : u = v := dist_eq_zero.mp hdist
      rwa [← huv] at hmv
    have hfixH : ∀ v ∈ H.vertices, π.invPt v = some v := by
      intro v hv
      obtain ⟨f, hf, hvf⟩ := H.noIsolated v hv
      obtain ⟨e, hmf⟩ := hH_edges_matched f hf
      have hv_matched : ∃ u, π.invPt v = some u := by
        induction f using Sym2.ind with
        | _ a b =>
          rcases π.symm.mapEdge_mk_eq_some_iff.mp hmf with ⟨a', b', ha, hb, _, _⟩
          rcases Sym2.mem_iff.mp hvf with rfl | rfl
          · exact ⟨a', ha⟩
          · exact ⟨b', hb⟩
      obtain ⟨u, hmu⟩ := hv_matched
      have huG : u ∈ G.vertices := (π.mapPt_eq_some_iff.mp (π.mapPt_eq_some_iff_invPt.mpr hmu)).1
      have hfu := hfixG u huG
      have huv : u = v := Option.some.inj (hfu.symm.trans (π.mapPt_eq_some_iff_invPt.mpr hmu))
      rwa [huv] at hmu
    ext x
    · constructor
      · intro hx; exact π.mem_vertices_of_mapPt_eq_some (hfixG x hx)
      · intro hx; exact (π.mapPt_eq_some_iff.mp (π.mapPt_eq_some_iff_invPt.mpr (hfixH x hx))).1
    · constructor
      · intro hx
        obtain ⟨f, hme⟩ := hG_edges_matched x hx
        induction x using Sym2.ind with
        | _ a b =>
          rcases π.mapEdge_mk_eq_some_iff.mp hme with ⟨a', b', ha, hb, hmem, _⟩
          have ha' := hfixG a (G.edges_mem_vertices _ hx a (by simp))
          have hb' := hfixG b (G.edges_mem_vertices _ hx b (by simp))
          rw [Option.some.inj (ha'.symm.trans ha), Option.some.inj (hb'.symm.trans hb)]
          exact hmem
      · intro hx
        obtain ⟨e, hme⟩ := hH_edges_matched x hx
        induction x using Sym2.ind with
        | _ a b =>
          rcases π.symm.mapEdge_mk_eq_some_iff.mp hme with ⟨a', b', ha, hb, hmem, _⟩
          have ha' := hfixH a (H.edges_mem_vertices _ hx a (by simp))
          have hb' := hfixH b (H.edges_mem_vertices _ hx b (by simp))
          rw [Option.some.inj (ha'.symm.trans ha), Option.some.inj (hb'.symm.trans hb)]
          exact hmem
  · rintro rfl
    exact ggd_self hCV.le hCE.le G.toGeometricGraph

/-- **Proposition 3 (`GGD` is a Metric)** (`prop:ggd-metric`, `main.tex:688-735`):
for any positive constants `C_V, C_E > 0`, `ggd C_V C_E` defines a `MetricSpace` on `𝒢₀(ℝ^d)`. -/
@[instance_reducible]
noncomputable def ggdMetricSpace {d : ℕ} {C_V C_E : ℝ} (hCV : 0 < C_V) (hCE : 0 < C_E) :
    MetricSpace (GeometricGraphNoIsolated d) where
  dist G H := ggd C_V C_E G.toGeometricGraph H.toGeometricGraph
  dist_self G := ggd_self hCV.le hCE.le G.toGeometricGraph
  dist_comm G H := ggd_symm C_V C_E G.toGeometricGraph H.toGeometricGraph
  dist_triangle G H I :=
    ggd_triangle hCV.le hCE.le G.toGeometricGraph H.toGeometricGraph I.toGeometricGraph
  eq_of_dist_eq_zero {G H} h := (ggd_eq_zero_iff hCV hCE G H).mp h

end Papers.arxiv_2209_12869
