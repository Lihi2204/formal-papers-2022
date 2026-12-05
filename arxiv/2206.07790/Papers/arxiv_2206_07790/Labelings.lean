module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Kötters, Stefan E. Schmidt, "Orbital
   Semilattices", arXiv:2206.07790 (v1), https://arxiv.org/abs/2206.07790v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07790.Defs
public import Papers.arxiv_2206_07790.PartialTrans
public import Papers.arxiv_2206_07790.Table
import Papers.arxiv_2206_07790.Derived
import Papers.arxiv_2206_07790.Foldings

/-!
# Labelings and Quasi-Labelings of Orbital Semilattices

Formalization of Section 5 ("Labelings": 5.1 Tuple Labelings and 5.2 Quasi-Labelings) of
Jens Kötters and Stefan E. Schmidt, *Orbital Semilattices* (`arXiv:2206.07790v1`), proved under
standard Lean axioms.

A quasi-labeling of an orbital semilattice `V` over a nonempty set `G` is a map
`α : NamedTuple G → V` satisfying axioms (L1)–(L3); a tuple labeling additionally satisfies the
diagonal separation axiom (L4). Every tuple labeling onto `V \ {⊥}` induces an injective orbital
semilattice homomorphism `TupleLabeling.extentHom : OrbitalHom V (Table G)`. Conversely, every
quasi-labeling induces a congruence `QuasiLabeling.setoid` on `G` such that the descended map
`QuasiLabeling.quotientLabeling` on `Quotient α.setoid` is a tuple labeling with the same range.

## Main declarations

* `QuasiLabeling`: structure axiomatizing quasi-labelings ((L1)–(L3)), with `FunLike` and
  simplification API.
* `TupleLabeling`: structure extending `QuasiLabeling` with the diagonal axiom (L4).
* `TupleLabeling.extent`, `TupleLabeling.extentHom`, `TupleLabeling.extentHom_injective`:
  extent map into `Table G` and proof that it is an injective orbital semilattice homomorphism.
* `QuasiLabeling.rel`, `QuasiLabeling.apply_eq_of_rel`, `QuasiLabeling.apply_ofFin_eq_of_rel`,
  `QuasiLabeling.setoid`, `QuasiLabeling.quotientLabeling`, `QuasiLabeling.range_quotientLabeling`:
  induced equivalence relation, exchange property, and quotient tuple labeling.

## Source correspondence

* `arxiv.tex` Section 5.1 (Definition "Tuple Labeling", `\label{lax1}`–`\label{lax4}`):
  `TupleLabeling`.
* `arxiv.tex` Section 5.1 (Definition `\label{extalpha0}`): `TupleLabeling.extent`.
* `arxiv.tex` Section 5.1 (Theorem `\label{embedding0}`): `TupleLabeling.extentHom`,
  `TupleLabeling.extentHom_injective`.
* `arxiv.tex` Section 5.2 (Definition "Quasi-Labeling"): `QuasiLabeling`.
* `arxiv.tex` Section 5.2 (Theorem `\label{labeling0}`): `QuasiLabeling.rel`,
  `QuasiLabeling.rel_iff_of_ne`,
  `QuasiLabeling.apply_eq_of_rel`, `QuasiLabeling.setoid`, `QuasiLabeling.quotientLabeling`,
  `QuasiLabeling.quotientLabeling_map_mk`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_07790

open NamedTuple

/-! ### Quasi-labelings -/

/-- A quasi-labeling of an orbital semilattice `V` over a nonempty set `G`: a function
`NamedTuple G → V` preserving domains, right multiplication by finite partial transformations,
and extensions along partial identities. -/
@[ext]
structure QuasiLabeling (V G : Type*) [OrbitalSemilattice V] [Nonempty G] where
  /-- The underlying map `NamedTuple G → V`. -/
  toFun : NamedTuple G → V
  /-- Domain preservation: $\mathrm{dom}(\alpha(t)) = \mathrm{def}(t)$. -/
  dom_apply' : ∀ t : NamedTuple G, OrbitalSemilattice.dom (toFun t) = t.dom
  /-- Equivariance under right composition: $\alpha(t \circ \lambda) = \alpha(t) \cdot \lambda$. -/
  map_comp' : ∀ (t : NamedTuple G) (f : NamedTuple ℕ),
    toFun (t.comp f) = OrbitalSemilattice.rmul (toFun t) f
  /-- Extension property along partial identities. -/
  extend_le' : ∀ (t : NamedTuple G) (v : V),
    t.dom ⊆ OrbitalSemilattice.dom v →
    toFun t ≤ OrbitalSemilattice.rmul v (NamedTuple.partialId t.domFinset) →
    ∃ t' : NamedTuple G, t'.dom = OrbitalSemilattice.dom v ∧ t ≤ t' ∧ toFun t' ≤ v

namespace QuasiLabeling

variable {V G : Type*} [OrbitalSemilattice V] [Nonempty G]

instance instFunLike : FunLike (QuasiLabeling V G) (NamedTuple G) V where
  coe := QuasiLabeling.toFun
  coe_injective _ _ h := QuasiLabeling.ext h

@[simp]
theorem coe_mk (f : NamedTuple G → V) (hdom hcomp hext) :
    ⇑(QuasiLabeling.mk f hdom hcomp hext) = f := by rfl

/-- Domain preservation for a quasi-labeling. -/
@[simp]
theorem dom_apply (α : QuasiLabeling V G) (t : NamedTuple G) :
    OrbitalSemilattice.dom (α t) = t.dom := α.dom_apply' t

/-- Right-composition equivariance for a quasi-labeling. -/
@[simp]
theorem map_comp (α : QuasiLabeling V G) (t : NamedTuple G) (f : NamedTuple ℕ) :
    α (t.comp f) = OrbitalSemilattice.rmul (α t) f := α.map_comp' t f

/-- Extension property along partial identities for a quasi-labeling. -/
theorem extend_le (α : QuasiLabeling V G) {t : NamedTuple G} {v : V}
    (hdom : t.dom ⊆ OrbitalSemilattice.dom v)
    (hle : α t ≤ OrbitalSemilattice.rmul v (NamedTuple.partialId t.domFinset)) :
    ∃ t' : NamedTuple G, t'.dom = OrbitalSemilattice.dom v ∧ t ≤ t' ∧ α t' ≤ v :=
  α.extend_le' t v hdom hle

/-- Every image of a quasi-labeling is nonzero because its domain is finite. -/
@[simp]
theorem apply_ne_bot (α : QuasiLabeling V G) (t : NamedTuple G) : α t ≠ ⊥ := by
  rw [OrbitalSemilattice.ne_bot_iff_dom_finite, α.dom_apply, NamedTuple.dom_def]
  exact t.dom_finite

/-- Every quasi-labeling maps the empty named tuple to the top element. -/
@[simp]
theorem apply_empty (α : QuasiLabeling V G) : α NamedTuple.empty = ⊤ := by
  rw [OrbitalSemilattice.eq_top_iff_dom_empty, α.dom_apply, NamedTuple.dom_empty]

end QuasiLabeling

/-! ### Tuple labelings and their extents -/

/-- A tuple labeling of an orbital semilattice `V` over a nonempty set `G`: a quasi-labeling
satisfying the diagonal separation condition $\alpha(t) \leq d_{z_1 z_2} \Rightarrow
t(z_1) = t(z_2)$. -/
@[ext]
structure TupleLabeling (V G : Type*) [OrbitalSemilattice V] [Nonempty G]
    extends QuasiLabeling V G where
  /-- Diagonal separation: $\alpha(t) \leq d_{z_1 z_2} \Rightarrow t(z_1) = t(z_2)$. -/
  eq_of_le_diag' : ∀ (t : NamedTuple G) (z₁ z₂ : ℕ),
    toQuasiLabeling t ≤ OrbitalSemilattice.diag z₁ z₂ → t.toPFun z₁ = t.toPFun z₂

namespace TupleLabeling

variable {V G : Type*} [OrbitalSemilattice V] [Nonempty G]

instance instFunLike : FunLike (TupleLabeling V G) (NamedTuple G) V where
  coe α := α.toQuasiLabeling
  coe_injective _ _ h := TupleLabeling.ext h

@[simp]
theorem coe_toQuasiLabeling (α : TupleLabeling V G) (t : NamedTuple G) :
    α.toQuasiLabeling t = α t := by rfl

/-- Domain preservation for a tuple labeling. -/
@[simp]
theorem dom_apply (α : TupleLabeling V G) (t : NamedTuple G) :
    OrbitalSemilattice.dom (α t) = t.dom := α.toQuasiLabeling.dom_apply t

/-- Right-composition equivariance for a tuple labeling. -/
@[simp]
theorem map_comp (α : TupleLabeling V G) (t : NamedTuple G) (f : NamedTuple ℕ) :
    α (t.comp f) = OrbitalSemilattice.rmul (α t) f := α.toQuasiLabeling.map_comp t f

/-- Extension property along partial identities for a tuple labeling. -/
theorem extend_le (α : TupleLabeling V G) {t : NamedTuple G} {v : V}
    (hdom : t.dom ⊆ OrbitalSemilattice.dom v)
    (hle : α t ≤ OrbitalSemilattice.rmul v (NamedTuple.partialId t.domFinset)) :
    ∃ t' : NamedTuple G, t'.dom = OrbitalSemilattice.dom v ∧ t ≤ t' ∧ α t' ≤ v :=
  α.toQuasiLabeling.extend_le hdom hle

/-- Diagonal separation for a tuple labeling. -/
theorem eq_of_le_diag (α : TupleLabeling V G) {t : NamedTuple G} {z₁ z₂ : ℕ}
    (h : α t ≤ OrbitalSemilattice.diag z₁ z₂) : t.toPFun z₁ = t.toPFun z₂ :=
  α.eq_of_le_diag' t z₁ z₂ h

/-- Every image of a tuple labeling is nonzero. -/
@[simp]
theorem apply_ne_bot (α : TupleLabeling V G) (t : NamedTuple G) : α t ≠ ⊥ :=
  α.toQuasiLabeling.apply_ne_bot t

/-- Every tuple labeling maps the empty named tuple to the top element. -/
@[simp]
theorem apply_empty (α : TupleLabeling V G) : α NamedTuple.empty = ⊤ :=
  α.toQuasiLabeling.apply_empty

/-- The $\alpha$-extent of an element $u \in V$: the table of all named tuples $t$ satisfying
$\alpha(t) \leq u$ and $\mathrm{dom}(\alpha(t)) = \mathrm{dom}(u)$. -/
def extent (α : TupleLabeling V G) (u : V) : Table G where
  tuples :=
    {t : NamedTuple G | α t ≤ u ∧ OrbitalSemilattice.dom (α t) = OrbitalSemilattice.dom u}
  uniform := by
    rintro t₁ ⟨_, h₁⟩ t₂ ⟨_, h₂⟩
    rw [α.dom_apply] at h₁ h₂
    exact h₁.trans h₂.symm

@[simp]
theorem mem_extent_iff (α : TupleLabeling V G) {u : V} {t : NamedTuple G} :
    t ∈ α.extent u ↔ α t ≤ u ∧ t.dom = OrbitalSemilattice.dom u := by
  change α t ≤ u ∧ OrbitalSemilattice.dom (α t) = OrbitalSemilattice.dom u ↔ _
  rw [α.dom_apply]

/-- The extent of the bottom element is the empty table. -/
@[simp]
theorem extent_bot (α : TupleLabeling V G) : α.extent ⊥ = ⊥ := by
  rw [Table.bot_def, Table.eq_empty_iff]
  exact fun t ht ↦ α.apply_ne_bot t (le_bot_iff.1 ((α.mem_extent_iff).1 ht).1)

/-- The extent of the top element is the unit table. -/
@[simp]
theorem extent_top (α : TupleLabeling V G) : α.extent ⊤ = ⊤ := by
  apply Table.ext_mem
  intro t
  rw [α.mem_extent_iff, OrbitalSemilattice.dom_top, Table.mem_top,
    NamedTuple.eq_empty_iff_dom_empty]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_top, h⟩⟩

/-! ### Embedding of an orbital semilattice via a tuple labeling -/

private theorem le_of_extent_eq (α : TupleLabeling V G) (hsurj : Set.range α = {v : V | v ≠ ⊥})
    {u v : V} (heq : α.extent u = α.extent v) : u ≤ v := by
  by_cases hu : u = ⊥
  · exact hu ▸ bot_le
  · obtain ⟨t, rfl⟩ : u ∈ Set.range α := by rw [hsurj]; exact hu
    have ht : t ∈ α.extent (α t) := (α.mem_extent_iff).2 ⟨le_rfl, (α.dom_apply t).symm⟩
    rw [heq, α.mem_extent_iff] at ht
    exact ht.1

/-- Injectivity of the extent map for a tuple labeling onto `V \ {⊥}`. -/
theorem extent_injective (α : TupleLabeling V G) (hsurj : Set.range α = {v : V | v ≠ ⊥}) :
    Function.Injective α.extent := fun _ _ h ↦
  le_antisymm (α.le_of_extent_eq hsurj h) (α.le_of_extent_eq hsurj h.symm)

/-- The schema of the extent of any element equals its domain. -/
theorem schema_extent (α : TupleLabeling V G) (hsurj : Set.range α = {v : V | v ≠ ⊥}) (u : V) :
    (α.extent u).schema = OrbitalSemilattice.dom u := by
  by_cases hne : (α.extent u).tuples.Nonempty
  · obtain ⟨t, ht⟩ := hne
    rw [Table.schema_eq_dom_of_mem ht]
    exact ((α.mem_extent_iff).1 ht).2
  · have hemp : α.extent u = α.extent ⊥ := by
      rw [α.extent_bot, Table.bot_def, Table.eq_empty_iff]
      exact fun t ht ↦ hne ⟨t, ht⟩
    rw [α.extent_injective hsurj hemp, α.extent_bot, Table.schema_bot, OrbitalSemilattice.dom_bot]

/-- The extent map preserves finite meets (natural joins of tables). -/
theorem extent_inf (α : TupleLabeling V G) (hsurj : Set.range α = {v : V | v ≠ ⊥}) (u v : V) :
    α.extent (u ⊓ v) = α.extent u ⊓ α.extent v := by
  by_cases hu : u = ⊥
  · subst hu; simp
  by_cases hv : v = ⊥
  · subst hv; simp
  apply Table.ext_mem
  intro t
  rw [α.mem_extent_iff, Table.mem_inf_iff, α.schema_extent hsurj u, α.schema_extent hsurj v,
    α.mem_extent_iff, α.mem_extent_iff]
  have hres_u : t.restrict (OrbitalSemilattice.dom u) =
      t.comp (partialId (OrbitalSemilattice.domFinset u hu)) := by
    rw [comp_partialId_eq_restrict, OrbitalSemilattice.coe_domFinset]
  have hres_v : t.restrict (OrbitalSemilattice.dom v) =
      t.comp (partialId (OrbitalSemilattice.domFinset v hv)) := by
    rw [comp_partialId_eq_restrict, OrbitalSemilattice.coe_domFinset]
  constructor
  · rintro ⟨hle, htdom⟩
    have huv : u ⊓ v ≠ ⊥ := fun hbot ↦ α.apply_ne_bot t (le_bot_iff.1 (hbot ▸ hle))
    rw [OrbitalSemilattice.dom_inf huv] at htdom
    refine ⟨htdom, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [hres_u, α.map_comp, ← OrbitalSemilattice.le_iff_rmul_partialId_domFinset hu]
      exact hle.trans inf_le_left
    · rw [dom_restrict, htdom, Set.union_inter_cancel_left]
    · rw [hres_v, α.map_comp, ← OrbitalSemilattice.le_iff_rmul_partialId_domFinset hv]
      exact hle.trans inf_le_right
    · rw [dom_restrict, htdom, Set.union_inter_cancel_right]
  · rintro ⟨htdom, ⟨hle_u, _⟩, ⟨hle_v, _⟩⟩
    rw [hres_u, α.map_comp, ← OrbitalSemilattice.le_iff_rmul_partialId_domFinset hu] at hle_u
    rw [hres_v, α.map_comp, ← OrbitalSemilattice.le_iff_rmul_partialId_domFinset hv] at hle_v
    have hle : α t ≤ u ⊓ v := le_inf hle_u hle_v
    have huv : u ⊓ v ≠ ⊥ := fun hbot ↦ α.apply_ne_bot t (le_bot_iff.1 (hbot ▸ hle))
    exact ⟨hle, by rw [htdom, OrbitalSemilattice.dom_inf huv]⟩

private theorem rmul_extent_subset (α : TupleLabeling V G) (v : V) (g : NamedTuple ℕ)
    {s : NamedTuple G} (hs : s ∈ (α.extent v).rmul g) :
    s ∈ α.extent (OrbitalSemilattice.rmul v g) := by
  obtain ⟨t, ht, rfl⟩ := Table.mem_rmul_iff.1 hs
  obtain ⟨hle, htdom⟩ := (α.mem_extent_iff).1 ht
  have hv : v ≠ ⊥ := fun hbot ↦ α.apply_ne_bot t (le_bot_iff.1 (hbot ▸ hle))
  rw [α.mem_extent_iff, α.map_comp, dom_comp, htdom, OrbitalSemilattice.dom_rmul g hv]
  exact ⟨OrbitalSemilattice.rmul_mono g hle, rfl⟩

private theorem extent_rmul_partialId (α : TupleLabeling V G) {u : V} (hu : u ≠ ⊥)
    {X : Finset ℕ} (hX : (X : Set ℕ) ⊆ OrbitalSemilattice.dom u) :
    α.extent (OrbitalSemilattice.rmul u (partialId X)) = (α.extent u).rmul (partialId X) := by
  apply Table.ext_mem
  intro t
  refine ⟨fun ht ↦ ?_, α.rmul_extent_subset u (partialId X)⟩
  obtain ⟨hle, htdom⟩ := (α.mem_extent_iff).1 ht
  rw [OrbitalSemilattice.dom_rmul _ hu, preimage_partialId, Set.inter_eq_left.2 hX] at htdom
  have htX : t.domFinset = X := by ext z; rw [NamedTuple.mem_domFinset, htdom, Finset.mem_coe]
  obtain ⟨t', ht'_dom, hle_t, ht'_le⟩ := α.extend_le (htdom.symm ▸ hX) (htX.symm ▸ hle)
  exact Table.mem_rmul_iff.2 ⟨t', (α.mem_extent_iff).2 ⟨ht'_le, ht'_dom⟩,
    htX ▸ (NamedTuple.le_iff_comp_partialId.1 hle_t).symm⟩

private theorem extent_rmul_bijection (α : TupleLabeling V G) {v : V} (hv : v ≠ ⊥)
    {X : Finset ℕ} {ξ : NamedTuple ℕ} (hξ_inj : ξ.Injective) (hξ_ran : ξ.ran = (X : Set ℕ))
    (hv_dom : OrbitalSemilattice.dom v = (X : Set ℕ)) :
    α.extent (OrbitalSemilattice.rmul v ξ) = (α.extent v).rmul ξ := by
  apply Table.ext_mem
  intro t
  refine ⟨fun ht ↦ ?_, α.rmul_extent_subset v ξ⟩
  obtain ⟨hle, htdom⟩ := (α.mem_extent_iff).1 ht
  rw [OrbitalSemilattice.dom_rmul ξ hv, hv_dom, ← hξ_ran, preimage_ran] at htdom
  have hran_v : (ξ.ranFinset : Set ℕ) = OrbitalSemilattice.dom v := by
    rw [coe_ranFinset, hξ_ran, hv_dom]
  have ht'_mem : t.comp ξ.rightInvTrans ∈ α.extent v := by
    rw [α.mem_extent_iff]
    refine ⟨?_, ?_⟩
    · calc
        α (t.comp ξ.rightInvTrans)
            = OrbitalSemilattice.rmul (α t) ξ.rightInvTrans := α.map_comp t ξ.rightInvTrans
        _ ≤ OrbitalSemilattice.rmul (OrbitalSemilattice.rmul v ξ) ξ.rightInvTrans :=
              OrbitalSemilattice.rmul_mono ξ.rightInvTrans hle
        _ = OrbitalSemilattice.rmul v (partialId ξ.ranFinset) := by
              rw [OrbitalSemilattice.rmul_comp, comp_rightInvTrans]
        _ = v := OrbitalSemilattice.rmul_partialId_dom hran_v
    · rw [dom_comp, htdom, ← ran_rightInvTrans_of_injective hξ_inj, preimage_ran,
        dom_rightInvTrans, hξ_ran, hv_dom]
  refine Table.mem_rmul_iff.2 ⟨t.comp ξ.rightInvTrans, ht'_mem, ?_⟩
  rw [comp_assoc, rightInvTrans_comp_of_injective hξ_inj, comp_partialId_eq_restrict,
    NamedTuple.coe_domFinset, ← htdom, restrict_dom]

private theorem extent_rmul_folding (α : TupleLabeling V G) {w : V} (hw : w ≠ ⊥)
    {Y : Finset ℕ} {δ : NamedTuple ℕ} (hδ_fold : δ.IsFolding) (hδ_ran : δ.ran = (Y : Set ℕ))
    (hw_dom : OrbitalSemilattice.dom w = (Y : Set ℕ)) :
    α.extent (OrbitalSemilattice.rmul w δ) = (α.extent w).rmul δ := by
  have hδ_ranFinset : δ.ranFinset = Y := by ext z; rw [mem_ranFinset, hδ_ran, Finset.mem_coe]
  have hδ_comp_Y : δ.comp (partialId Y) = partialId Y :=
    hδ_ranFinset ▸ (isFolding_iff_comp_partialId_ran δ).1 hδ_fold
  have hY_sub : (Y : Set ℕ) ⊆ δ.dom := hδ_ran ▸ ran_subset_dom_of_isFolding hδ_fold
  apply Table.ext_mem
  intro t
  refine ⟨fun ht ↦ ?_, α.rmul_extent_subset w δ⟩
  obtain ⟨hle, htdom⟩ := (α.mem_extent_iff).1 ht
  rw [OrbitalSemilattice.dom_rmul δ hw, hw_dom, ← hδ_ran, preimage_ran] at htdom
  have ht'_mem : t.comp (partialId Y) ∈ α.extent w := by
    rw [α.mem_extent_iff]
    refine ⟨?_, ?_⟩
    · calc
        α (t.comp (partialId Y))
            = OrbitalSemilattice.rmul (α t) (partialId Y) := α.map_comp t (partialId Y)
        _ ≤ OrbitalSemilattice.rmul (OrbitalSemilattice.rmul w δ) (partialId Y) :=
              OrbitalSemilattice.rmul_mono (partialId Y) hle
        _ = OrbitalSemilattice.rmul w (partialId Y) := by
              rw [OrbitalSemilattice.rmul_comp, hδ_comp_Y]
        _ = w := OrbitalSemilattice.rmul_partialId_dom hw_dom.symm
    · rw [dom_comp, preimage_partialId, htdom, Set.inter_eq_left.2 hY_sub, hw_dom]
  have hle_fold : α t ≤ OrbitalSemilattice.foldingDiag V δ :=
    hle.trans (OrbitalSemilattice.rmul_le_foldingDiag hδ_fold (by rw [hδ_ran, hw_dom]))
  have ht_comp : t = t.comp δ := by
    apply NamedTuple.ext_mem
    intro z g
    rw [mem_toPFun_comp]
    constructor
    · intro hg
      obtain ⟨y, hy⟩ := NamedTuple.mem_dom_iff.1 (htdom ▸ NamedTuple.mem_dom_iff.2 ⟨g, hg⟩)
      exact ⟨y, hy, α.eq_of_le_diag (hle_fold.trans (OrbitalSemilattice.foldingDiag_le hy)) ▸ hg⟩
    · rintro ⟨y, hy, hgy⟩
      exact (α.eq_of_le_diag (hle_fold.trans (OrbitalSemilattice.foldingDiag_le hy))).symm ▸ hgy
  refine Table.mem_rmul_iff.2 ⟨t.comp (partialId Y), ht'_mem, ?_⟩
  rw [comp_assoc, partialId_comp_eq_astrict, ← hδ_ran,
    astrict_eq_self_of_ran_subset Set.Subset.rfl]
  exact ht_comp

/-- The extent map preserves right multiplication by finite partial transformations. -/
theorem extent_rmul (α : TupleLabeling V G) (hsurj : Set.range α = {v : V | v ≠ ⊥})
    (u : V) (f : NamedTuple ℕ) :
    α.extent (OrbitalSemilattice.rmul u f) = (α.extent u).rmul f := by
  by_cases hu : u = ⊥
  · subst hu; rw [OrbitalSemilattice.bot_rmul, α.extent_bot, Table.bot_rmul]
  · suffices hmain : ∀ g : NamedTuple ℕ, g.ran ⊆ OrbitalSemilattice.dom u →
        α.extent (OrbitalSemilattice.rmul u g) = (α.extent u).rmul g by
      have htab : (α.extent u).rmul f =
          (α.extent u).rmul (f.astrict (OrbitalSemilattice.dom u)) := by
        simpa [α.schema_extent hsurj u] using OrbitalSemilattice.rmul_astrict_dom (α.extent u) f
      rw [OrbitalSemilattice.rmul_astrict_dom u f, htab]
      exact hmain (f.astrict (OrbitalSemilattice.dom u))
        (by rw [ran_astrict]; exact Set.inter_subset_right)
    intro g hg
    obtain ⟨Y, X, δ, ξ, hδ_fold, _, hδ_ran, hξ_inj, hξ_dom, hξ_ran, hX_sub, hg_eq⟩ :=
      NamedTuple.decomposition_lemma g hg
    have hv_ne := OrbitalSemilattice.rmul_ne_bot hu (partialId X)
    have hv_dom : OrbitalSemilattice.dom (OrbitalSemilattice.rmul u (partialId X)) =
        (X : Set ℕ) := by
      rw [OrbitalSemilattice.dom_rmul _ hu, preimage_partialId, Set.inter_eq_left.2 hX_sub]
    have hw_ne := OrbitalSemilattice.rmul_ne_bot hv_ne ξ
    have hw_dom : OrbitalSemilattice.dom
        (OrbitalSemilattice.rmul (OrbitalSemilattice.rmul u (partialId X)) ξ) = (Y : Set ℕ) := by
      rw [OrbitalSemilattice.dom_rmul ξ hv_ne, hv_dom, ← hξ_ran, preimage_ran, hξ_dom]
    have hfactor1 := α.extent_rmul_partialId hu hX_sub
    have hfactor2 := α.extent_rmul_bijection hv_ne hξ_inj hξ_ran hv_dom
    have hfactor3 := α.extent_rmul_folding hw_ne hδ_fold hδ_ran hw_dom
    calc
      α.extent (OrbitalSemilattice.rmul u g)
          = α.extent (OrbitalSemilattice.rmul
              (OrbitalSemilattice.rmul (OrbitalSemilattice.rmul u (partialId X)) ξ) δ) := by
            rw [hg_eq, ← OrbitalSemilattice.rmul_comp, ← OrbitalSemilattice.rmul_comp]
      _ = (((α.extent u).rmul (partialId X)).rmul ξ).rmul δ := by rw [hfactor3, hfactor2, hfactor1]
      _ = (α.extent u).rmul g := by rw [Table.rmul_comp, Table.rmul_comp, ← comp_assoc, ← hg_eq]

/-- The extent map preserves diagonal elements. -/
theorem extent_diag (α : TupleLabeling V G) (hsurj : Set.range α = {v : V | v ≠ ⊥})
    (x y : ℕ) : α.extent (OrbitalSemilattice.diag x y) = Table.diag G x y := by
  have hdiag_self : α.extent (OrbitalSemilattice.diag x x) = Table.diag G x x := by
    apply Table.ext_mem
    intro t
    rw [α.mem_extent_iff, OrbitalSemilattice.dom_diag_self, Table.mem_diag_self_iff]
    refine ⟨fun h ↦ h.2, fun htdom ↦ ⟨?_, htdom⟩⟩
    rw [← OrbitalSemilattice.mem_dom_iff, α.dom_apply, htdom]
    exact Set.mem_singleton x
  calc
    α.extent (OrbitalSemilattice.diag x y)
        = (α.extent (OrbitalSemilattice.diag x x)).rmul (constPair x y) := by
          rw [OrbitalSemilattice.diag_eq_rmul, α.extent_rmul hsurj]
    _ = Table.diag G x y := by rw [hdiag_self, ← Table.diag_eq_rmul]

/-- The orbital semilattice homomorphism induced by a tuple labeling onto `V \ {⊥}`. -/
def extentHom (α : TupleLabeling V G) (hsurj : Set.range α = {v : V | v ≠ ⊥}) :
    OrbitalHom V (Table G) where
  toFun := α.extent
  map_inf' u v := α.extent_inf hsurj u v
  map_bot' := α.extent_bot
  map_top' := α.extent_top
  map_rmul' u f := α.extent_rmul hsurj u f
  map_diag' x y := α.extent_diag hsurj x y
  map_dom' u := α.schema_extent hsurj u

@[simp]
theorem extentHom_apply (α : TupleLabeling V G) (hsurj : Set.range α = {v : V | v ≠ ⊥}) (u : V) :
    α.extentHom hsurj u = α.extent u := by rfl

/-- The extent homomorphism induced by a tuple labeling onto `V \ {⊥}` is injective. -/
theorem extentHom_injective (α : TupleLabeling V G) (hsurj : Set.range α = {v : V | v ≠ ⊥}) :
    Function.Injective (α.extentHom hsurj) :=
  α.extent_injective hsurj

end TupleLabeling

/-! ### Quotient tuple labeling of a quasi-labeling -/

private theorem pair_comp_pair {G : Type*} {y₁ y₂ z₁ z₂ : ℕ}
    (hy : y₁ ≠ y₂) (hz : z₁ ≠ z₂) (g h : G) :
    (pair y₁ y₂ g h).comp (pair z₁ z₂ y₁ y₂) = pair z₁ z₂ g h := by
  apply NamedTuple.ext_mem
  intro x a
  simp only [mem_toPFun_comp, mem_toPFun_pair hy, mem_toPFun_pair hz]
  constructor
  · rintro ⟨w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨hw, rfl⟩ | ⟨hw, rfl⟩⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact (hy hw).elim
    · exact (hy hw.symm).elim
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨y₁, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨y₂, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩

private theorem comp_partialId_pair {G : Type*} {t : NamedTuple G} {z₁ z₂ : ℕ} {g₁ g₂ : G}
    (hz : z₁ ≠ z₂) (h₁ : g₁ ∈ t.toPFun z₁) (h₂ : g₂ ∈ t.toPFun z₂) :
    t.comp (partialId {z₁, z₂}) = pair z₁ z₂ g₁ g₂ := by
  apply NamedTuple.ext_mem
  intro x a
  rw [mem_toPFun_comp, mem_toPFun_pair hz]
  constructor
  · rintro ⟨y, hy, ha⟩
    rw [mem_toPFun_partialId, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with ⟨rfl | rfl, rfl⟩
    · exact Or.inl ⟨rfl, NamedTuple.mem_unique h₁ ha⟩
    · exact Or.inr ⟨rfl, NamedTuple.mem_unique h₂ ha⟩
  · rintro (⟨hx, rfl⟩ | ⟨hx, rfl⟩)
    · subst hx
      exact ⟨x, (mem_toPFun_partialId _ _ _).2 ⟨Finset.mem_insert_self x {z₂}, rfl⟩, h₁⟩
    · subst hx
      exact ⟨x, (mem_toPFun_partialId _ _ _).2
        ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self x), rfl⟩, h₂⟩

namespace QuasiLabeling

variable {V G : Type*} [OrbitalSemilattice V] [Nonempty G]

/-- The binary relation $g \sim h \iff \alpha(\langle 0:g, 1:h \rangle) \leq d_{01}$ induced on
`G` by a quasi-labeling. -/
def rel (α : QuasiLabeling V G) (g h : G) : Prop :=
  α (NamedTuple.pair 0 1 g h) ≤ OrbitalSemilattice.diag 0 1

/-- Unfolding lemma for `QuasiLabeling.rel`. -/
theorem rel_iff (α : QuasiLabeling V G) {g h : G} :
    α.rel g h ↔ α (NamedTuple.pair 0 1 g h) ≤ OrbitalSemilattice.diag 0 1 := by rfl

private theorem le_diag_pair_of_ne (α : QuasiLabeling V G) {y₁ y₂ z₁ z₂ : ℕ}
    (hy : y₁ ≠ y₂) (hz : z₁ ≠ z₂) {g h : G}
    (hle : α (pair y₁ y₂ g h) ≤ OrbitalSemilattice.diag y₁ y₂) :
    α (pair z₁ z₂ g h) ≤ OrbitalSemilattice.diag z₁ z₂ := by
  calc
    α (pair z₁ z₂ g h) = OrbitalSemilattice.rmul (α (pair y₁ y₂ g h)) (pair z₁ z₂ y₁ y₂) := by
      rw [← α.map_comp, pair_comp_pair hy hz]
    _ ≤ OrbitalSemilattice.rmul (OrbitalSemilattice.diag y₁ y₂) (pair z₁ z₂ y₁ y₂) :=
      OrbitalSemilattice.rmul_mono _ hle
    _ = OrbitalSemilattice.diag z₁ z₂ := OrbitalSemilattice.diag_rmul_pair hz

/-- Any pair of distinct variables characterizes `QuasiLabeling.rel`. -/
theorem rel_iff_of_ne (α : QuasiLabeling V G) {z₁ z₂ : ℕ} (hz : z₁ ≠ z₂) {g h : G} :
    α.rel g h ↔ α (NamedTuple.pair z₁ z₂ g h) ≤ OrbitalSemilattice.diag z₁ z₂ :=
  ⟨α.le_diag_pair_of_ne (by decide) hz, α.le_diag_pair_of_ne hz (by decide)⟩

/-- Reflexivity of `QuasiLabeling.rel`. -/
theorem rel_refl (α : QuasiLabeling V G) (g : G) : α.rel g g := by
  have hcomp : (single 0 g).comp (constPair 0 1) = pair 0 1 g g := by
    apply NamedTuple.ext_mem
    intro x a
    simp only [mem_toPFun_comp, mem_toPFun_constPair, mem_toPFun_single,
      mem_toPFun_pair (by decide : (0 : ℕ) ≠ 1)]
    constructor
    · rintro ⟨_, ⟨rfl | rfl, rfl⟩, _, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨0, ⟨Or.inl rfl, rfl⟩, rfl, rfl⟩
      · exact ⟨0, ⟨Or.inr rfl, rfl⟩, rfl, rfl⟩
  have hsingle : α (single 0 g) ≤ OrbitalSemilattice.diag 0 0 := by
    rw [← OrbitalSemilattice.mem_dom_iff, α.dom_apply, dom_single]; exact Set.mem_singleton 0
  rw [rel_iff]
  calc
    α (pair 0 1 g g) = OrbitalSemilattice.rmul (α (single 0 g)) (constPair 0 1) := by
      rw [← hcomp, α.map_comp]
    _ ≤ OrbitalSemilattice.rmul (OrbitalSemilattice.diag 0 0) (constPair 0 1) :=
      OrbitalSemilattice.rmul_mono _ hsingle
    _ = OrbitalSemilattice.diag 0 1 := (OrbitalSemilattice.diag_eq_rmul 0 1).symm

/-- Symmetry of `QuasiLabeling.rel`. -/
theorem rel_symm (α : QuasiLabeling V G) {g h : G} (hrel : α.rel g h) : α.rel h g := by
  have hswap : pair 0 1 h g = pair 1 0 g h := by
    apply NamedTuple.ext_mem
    intro x a
    simp only [mem_toPFun_pair (by decide : (0 : ℕ) ≠ 1),
      mem_toPFun_pair (by decide : (1 : ℕ) ≠ 0), or_comm]
  rw [rel_iff, hswap, OrbitalSemilattice.diag_symm 0 1]
  exact (α.rel_iff_of_ne (by decide : (1 : ℕ) ≠ 0)).1 hrel

/-- Exchange property: two named tuples with the same domain whose coordinatewise values are
related by `α.rel` have the same image under `α`. -/
theorem apply_eq_of_rel (α : QuasiLabeling V G) {s t : NamedTuple G}
    (hdom : s.dom = t.dom)
    (hrel : ∀ x g h, g ∈ s.toPFun x → h ∈ t.toPFun x → α.rel g h) :
    α s = α t := by
  let X : Finset ℕ := s.domFinset
  have hX_s : (X : Set ℕ) = s.dom := NamedTuple.coe_domFinset s
  have hX_t : (X : Set ℕ) = t.dom := hX_s.trans hdom
  obtain ⟨Y, ξ, hdisj, hξ_inj, hξ_dom, hξ_ran⟩ := NamedTuple.exists_disjoint_bijection X
  have hdisj_XY : ∀ {x : ℕ}, x ∈ X → x ∉ Y := fun hx hy ↦ Finset.disjoint_left.1 hdisj hx hy
  have hξ_Y : ∀ {a b}, b ∈ ξ.toPFun a → a ∈ Y := fun h ↦ by
    rw [← Finset.mem_coe, ← hξ_dom]; exact NamedTuple.mem_dom_iff.2 ⟨_, h⟩
  have hξ_X : ∀ {a b}, b ∈ ξ.toPFun a → b ∈ X := fun h ↦ by
    rw [← Finset.mem_coe, ← hξ_ran]; exact mem_ran_iff.2 ⟨_, h⟩
  have hs_X : ∀ {a g}, g ∈ s.toPFun a → a ∈ X := fun {a g} h ↦
    (NamedTuple.mem_domFinset s a).2 (NamedTuple.mem_dom_iff.2 ⟨g, h⟩)
  have hcompat_s : ∀ x g₁ g₂, g₁ ∈ s.toPFun x → g₂ ∈ (t.comp ξ).toPFun x → g₁ = g₂ := by
    intro x g₁ g₂ h₁ h₂
    obtain ⟨y, hy, _⟩ := (mem_toPFun_comp t ξ x g₂).1 h₂
    exact (hdisj_XY (hs_X h₁) (hξ_Y hy)).elim
  have hcompat_δ : ∀ x y₁ y₂, y₁ ∈ (partialId X).toPFun x → y₂ ∈ ξ.toPFun x → y₁ = y₂ :=
    fun _ _ _ h₁ h₂ ↦ (hdisj_XY ((mem_toPFun_partialId _ _ _).1 h₁).1 (hξ_Y h₂)).elim
  have hcompat_τ : ∀ x y₁ y₂, y₁ ∈ ξ.rightInvTrans.toPFun x → y₂ ∈ ξ.toPFun x → y₁ = y₂ := by
    intro x y₁ y₂ h₁ h₂
    have hxX :=
      hξ_X ((mem_rightInv_iff_of_injective hξ_inj).1 ((mem_toPFun_rightInvTrans _ _ _).1 h₁))
    exact (hdisj_XY hxX (hξ_Y h₂)).elim
  let s' : NamedTuple G := unionLeft s (t.comp ξ)
  let δ : NamedTuple ℕ := unionLeft (partialId X) ξ
  let τ : NamedTuple ℕ := unionLeft ξ.rightInvTrans ξ
  have hs'_dom : s'.dom = (X : Set ℕ) ∪ (Y : Set ℕ) := by
    rw [dom_unionLeft, dom_comp, ← hX_t, ← hξ_ran, preimage_ran, hξ_dom, ← hX_s, hξ_ran]
  have hδ_dom : δ.dom = (X : Set ℕ) ∪ (Y : Set ℕ) := by rw [dom_unionLeft, dom_partialId, hξ_dom]
  have hδ_fold : δ.IsFolding := by
    rw [isFolding_iff]
    apply NamedTuple.ext_mem
    intro z w
    simp only [mem_toPFun_comp, δ, mem_toPFun_unionLeft hcompat_δ, mem_toPFun_partialId]
    constructor
    · rintro ⟨_, ⟨hzX, rfl⟩ | huξ, ⟨_, rfl⟩ | hwu⟩
      · exact Or.inl ⟨hzX, rfl⟩
      · exact (hdisj_XY hzX (hξ_Y hwu)).elim
      · exact Or.inr huξ
      · exact (hdisj_XY (hξ_X huξ) (hξ_Y hwu)).elim
    · rintro (⟨hzX, rfl⟩ | hwξ)
      · exact ⟨z, Or.inl ⟨hzX, rfl⟩, Or.inl ⟨hzX, rfl⟩⟩
      · exact ⟨w, Or.inr hwξ, Or.inl ⟨hξ_X hwξ, rfl⟩⟩
  have hδτ : δ.comp τ = δ := by
    apply NamedTuple.ext_mem
    intro z w
    simp only [mem_toPFun_comp, δ, τ, mem_toPFun_unionLeft hcompat_δ,
      mem_toPFun_unionLeft hcompat_τ, mem_toPFun_partialId, mem_toPFun_rightInvTrans,
      mem_rightInv_iff_of_injective hξ_inj]
    constructor
    · rintro ⟨_, hzu | huz, ⟨huX, rfl⟩ | hwu⟩
      · exact (hdisj_XY huX (hξ_Y hzu)).elim
      · obtain rfl := NamedTuple.mem_unique hzu hwu
        exact Or.inl ⟨hξ_X hzu, rfl⟩
      · exact Or.inr huz
      · exact (hdisj_XY (hξ_X huz) (hξ_Y hwu)).elim
    · rintro (⟨hzX, rfl⟩ | hwξ)
      · obtain ⟨u, hzu⟩ := mem_ran_iff.1 (show z ∈ ξ.ran from hξ_ran.symm ▸ hzX)
        exact ⟨u, Or.inl hzu, Or.inr hzu⟩
      · exact ⟨w, Or.inr hwξ, Or.inl ⟨hξ_X hwξ, rfl⟩⟩
  have hs'_X : s'.comp (partialId X) = s := by
    apply NamedTuple.ext_mem
    intro z g
    simp only [mem_toPFun_comp, mem_toPFun_partialId, s', mem_toPFun_unionLeft hcompat_s]
    constructor
    · rintro ⟨_, ⟨hzX, rfl⟩, hs_g | ⟨_, hw, _⟩⟩
      · exact hs_g
      · exact (hdisj_XY hzX (hξ_Y hw)).elim
    · exact fun hg ↦ ⟨z, ⟨hs_X hg, rfl⟩, Or.inl hg⟩
  have hs'τX : (s'.comp τ).comp (partialId X) = t := by
    apply NamedTuple.ext_mem
    intro z g
    simp only [mem_toPFun_comp, mem_toPFun_partialId, s', τ,
      mem_toPFun_unionLeft hcompat_s, mem_toPFun_unionLeft hcompat_τ,
      mem_toPFun_rightInvTrans, mem_rightInv_iff_of_injective hξ_inj]
    constructor
    · rintro ⟨_, ⟨hzX, rfl⟩, _, hzv | hvz, hsv | ⟨_, hwv, hgw⟩⟩
      · exact (hdisj_XY (hs_X hsv) (hξ_Y hzv)).elim
      · exact NamedTuple.mem_unique hzv hwv ▸ hgw
      · exact (hdisj_XY hzX (hξ_Y hvz)).elim
      · exact (hdisj_XY hzX (hξ_Y hvz)).elim
    · intro hg
      have hzX : z ∈ X := by rw [← Finset.mem_coe, hX_t]; exact NamedTuple.mem_dom_iff.2 ⟨g, hg⟩
      obtain ⟨v, hzv⟩ := mem_ran_iff.1 (show z ∈ ξ.ran from hξ_ran.symm ▸ hzX)
      exact ⟨z, ⟨hzX, rfl⟩, v, Or.inl hzv, Or.inr ⟨z, hzv, hg⟩⟩
  have hle_fold : α s' ≤ OrbitalSemilattice.foldingDiag V δ := by
    rw [OrbitalSemilattice.le_foldingDiag_iff]
    intro z w hzw
    dsimp only [δ] at hzw
    rw [mem_toPFun_unionLeft hcompat_δ, mem_toPFun_partialId] at hzw
    rcases hzw with ⟨hzX, rfl⟩ | hwξ
    · rw [← OrbitalSemilattice.mem_dom_iff, α.dom_apply, hs'_dom]
      exact Or.inl hzX
    · have hzY := hξ_Y hwξ
      have hwX := hξ_X hwξ
      have hzw_ne : z ≠ w := fun h ↦ hdisj_XY hwX (h ▸ hzY)
      obtain ⟨gs, hgs⟩ := NamedTuple.mem_dom_iff.1 (show w ∈ s.dom from hX_s ▸ hwX)
      obtain ⟨gt, hgt⟩ := NamedTuple.mem_dom_iff.1 (show w ∈ t.dom from hX_t ▸ hwX)
      have hs'_z : gt ∈ s'.toPFun z :=
        (mem_toPFun_unionLeft hcompat_s).2 (Or.inr ((mem_toPFun_comp t ξ z gt).2 ⟨w, hwξ, hgt⟩))
      have hs'_w : gs ∈ s'.toPFun w := (mem_toPFun_unionLeft hcompat_s).2 (Or.inl hgs)
      calc
        α s' ≤ OrbitalSemilattice.rmul (α s') (partialId {z, w}) :=
          OrbitalSemilattice.le_rmul_partialId (α s') {z, w}
        _ = α (pair z w gt gs) := by rw [← α.map_comp, comp_partialId_pair hzw_ne hs'_z hs'_w]
        _ ≤ OrbitalSemilattice.diag z w :=
          (α.rel_iff_of_ne hzw_ne).1 (α.rel_symm (hrel w gs gt hgs hgt))
  have habs : α s' = OrbitalSemilattice.rmul (α s') δ :=
    OrbitalSemilattice.eq_rmul_of_le_foldingDiag hδ_fold (by rw [α.dom_apply, hδ_dom, hs'_dom])
      hle_fold
  calc
    α s = OrbitalSemilattice.rmul (α s') (partialId X) := by rw [← hs'_X, α.map_comp]
    _ = OrbitalSemilattice.rmul (OrbitalSemilattice.rmul (α s') (δ.comp τ)) (partialId X) := by
          rw [hδτ, ← habs]
    _ = OrbitalSemilattice.rmul (OrbitalSemilattice.rmul (α s') τ) (partialId X) := by
          rw [← OrbitalSemilattice.rmul_comp, ← habs]
    _ = α t := by rw [← α.map_comp, ← α.map_comp, hs'τX]

/-- Exchange property for `Fin`-indexed tuples `NamedTuple.ofFin`. -/
theorem apply_ofFin_eq_of_rel (α : QuasiLabeling V G) {n : ℕ} {g h : Fin n → G}
    (hrel : ∀ i : Fin n, α.rel (g i) (h i)) :
    α (NamedTuple.ofFin g) = α (NamedTuple.ofFin h) := by
  refine α.apply_eq_of_rel (by simp) ?_
  intro x a b ha hb
  rw [mem_toPFun_ofFin] at ha hb
  obtain ⟨hx, rfl⟩ := ha
  obtain ⟨_, rfl⟩ := hb
  exact hrel ⟨x, hx⟩

/-- Transitivity of `QuasiLabeling.rel`. -/
theorem rel_trans (α : QuasiLabeling V G) {g₁ g₂ g₃ : G}
    (h₁₂ : α.rel g₁ g₂) (h₂₃ : α.rel g₂ g₃) : α.rel g₁ g₃ := by
  have heq : α (pair 0 1 g₁ g₃) = α (pair 0 1 g₁ g₂) := by
    refine α.apply_eq_of_rel (by simp) ?_
    intro x a b ha hb
    rw [mem_toPFun_pair (by decide : (0 : ℕ) ≠ 1)] at ha hb
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb with ⟨h0, rfl⟩ | ⟨h1, rfl⟩
    · exact α.rel_refl g₁
    · exact absurd h1 (by decide)
    · exact absurd h0 (by decide)
    · exact α.rel_symm h₂₃
  rw [rel_iff, heq]
  exact h₁₂

/-- The equivalence relation (`Setoid`) on `G` induced by a quasi-labeling. -/
def setoid (α : QuasiLabeling V G) : Setoid G where
  r := α.rel
  iseqv := ⟨α.rel_refl, fun h ↦ α.rel_symm h, fun h₁ h₂ ↦ α.rel_trans h₁ h₂⟩

/-- Characterizing the equivalence relation of `QuasiLabeling.setoid`. -/
theorem setoid_r (α : QuasiLabeling V G) (g h : G) : α.setoid.r g h ↔ α.rel g h := by rfl

/-- Nonemptiness of the quotient type `Quotient α.setoid`. -/
theorem nonempty_quotient (α : QuasiLabeling V G) : Nonempty (Quotient α.setoid) :=
  Nonempty.map (Quotient.mk α.setoid) inferInstance

private theorem map_out_map_mk (α : QuasiLabeling V G) (s : NamedTuple (Quotient α.setoid)) :
    (s.map Quotient.out).map (Quotient.mk α.setoid) = s := by
  apply NamedTuple.ext_mem
  intro x c
  simp only [mem_toPFun_map]
  exact ⟨fun ⟨_, ⟨c', hc', rfl⟩, h⟩ ↦ (Quotient.out_eq c' ▸ h) ▸ hc',
    fun hc ↦ ⟨c.out, ⟨c, hc, rfl⟩, Quotient.out_eq c⟩⟩

private theorem apply_map_mk_map_out (α : QuasiLabeling V G) (t : NamedTuple G) :
    α ((t.map (Quotient.mk α.setoid)).map Quotient.out) = α t := by
  refine α.apply_eq_of_rel (by simp) ?_
  intro x g₁ g₂ h₁ h₂
  obtain ⟨c, hc, rfl⟩ := (mem_toPFun_map _ _ _ _).1 h₁
  obtain ⟨g, hg, rfl⟩ := (mem_toPFun_map _ _ _ _).1 hc
  obtain rfl := NamedTuple.mem_unique hg h₂
  exact Quotient.exact (Quotient.out_eq (Quotient.mk α.setoid g))

/-- The tuple labeling on `Quotient α.setoid` induced by a quasi-labeling `α`. -/
noncomputable def quotientLabeling (α : QuasiLabeling V G) :
    @TupleLabeling V (Quotient α.setoid) _ α.nonempty_quotient := by
  have : Nonempty (Quotient α.setoid) := α.nonempty_quotient
  refine
    { toFun := fun s ↦ α (s.map Quotient.out)
      dom_apply' := fun s ↦ by rw [α.dom_apply, dom_map]
      map_comp' := fun s f ↦ by
        have hcomp : (s.comp f).map Quotient.out =
            (((s.map Quotient.out).comp f).map (Quotient.mk α.setoid)).map Quotient.out := by
          rw [← NamedTuple.map_comp (Quotient.mk α.setoid), α.map_out_map_mk]
        rw [hcomp, α.apply_map_mk_map_out, α.map_comp]
      extend_le' := fun s v hdom hle ↦ by
        let t : NamedTuple G := s.map Quotient.out
        have ht_dom : t.dom ⊆ OrbitalSemilattice.dom v := by simpa [t] using hdom
        have ht_le : α t ≤ OrbitalSemilattice.rmul v (partialId t.domFinset) := by
          simpa [t] using hle
        obtain ⟨t', ht'_dom, hle_t, ht'_le⟩ := α.extend_le ht_dom ht_le
        refine ⟨t'.map (Quotient.mk α.setoid), by rw [dom_map, ht'_dom], ?_, ?_⟩
        · intro x c hc
          rw [← α.map_out_map_mk s, mem_toPFun_map] at hc
          obtain ⟨g, hg, rfl⟩ := hc
          exact (mem_toPFun_map _ _ _ _).2 ⟨g, hle_t x g hg, rfl⟩
        · simpa only [α.apply_map_mk_map_out] using ht'_le
      eq_of_le_diag' := fun s z₁ z₂ hle ↦ by
        by_cases hz : z₁ = z₂
        · rw [hz]
        · set t : NamedTuple G := s.map Quotient.out
          have hle_t : α t ≤ OrbitalSemilattice.diag z₁ z₂ := hle
          have hsub : ({z₁, z₂} : Set ℕ) ⊆ t.dom := by
            rw [← α.dom_apply t, ← OrbitalSemilattice.dom_diag (V := V) z₁ z₂]
            exact OrbitalSemilattice.dom_anti hle_t
          obtain ⟨g₁, hg₁⟩ := NamedTuple.mem_dom_iff.1 (hsub (Set.mem_insert z₁ {z₂}))
          obtain ⟨g₂, hg₂⟩ := NamedTuple.mem_dom_iff.1 (hsub (Set.mem_insert_of_mem z₁ rfl))
          have hdom_diag : (({z₁, z₂} : Finset ℕ) : Set ℕ) =
              OrbitalSemilattice.dom (OrbitalSemilattice.diag z₁ z₂ : V) := by
            rw [OrbitalSemilattice.dom_diag, Finset.coe_insert, Finset.coe_singleton]
          have hpair_le : α (pair z₁ z₂ g₁ g₂) ≤ OrbitalSemilattice.diag z₁ z₂ := by
            rw [← comp_partialId_pair hz hg₁ hg₂, α.map_comp]
            exact (OrbitalSemilattice.le_iff_rmul_partialId hdom_diag).1 hle_t
          have hqeq : Quotient.mk α.setoid g₁ = Quotient.mk α.setoid g₂ :=
            Quotient.sound ((α.rel_iff_of_ne hz).2 hpair_le)
          have hs_eq : t.map (Quotient.mk α.setoid) = s := α.map_out_map_mk s
          rw [← hs_eq]
          apply Part.ext
          intro c
          rw [mem_toPFun_map, mem_toPFun_map]
          constructor
          · rintro ⟨g, hg, rfl⟩
            exact ⟨g₂, hg₂, NamedTuple.mem_unique hg₁ hg ▸ hqeq.symm⟩
          · rintro ⟨g, hg, rfl⟩
            exact ⟨g₁, hg₁, NamedTuple.mem_unique hg₂ hg ▸ hqeq⟩ }

private theorem quotientLabeling_apply (α : QuasiLabeling V G)
    (s : NamedTuple (Quotient α.setoid)) :
    α.quotientLabeling s = α (s.map Quotient.out) := by rfl

/-- The quotient tuple labeling agrees with `α` on projections of tuples from `G`. -/
@[simp]
theorem quotientLabeling_map_mk (α : QuasiLabeling V G) (t : NamedTuple G) :
    α.quotientLabeling (t.map (Quotient.mk α.setoid)) = α t := by
  rw [α.quotientLabeling_apply]
  exact α.apply_map_mk_map_out t

/-- The quotient tuple labeling has the same range as the original quasi-labeling. -/
theorem range_quotientLabeling (α : QuasiLabeling V G) :
    Set.range α.quotientLabeling = Set.range α := by
  ext v
  simp only [Set.mem_range]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s.map Quotient.out, (α.quotientLabeling_apply s).symm.trans hs⟩,
    fun ⟨t, ht⟩ ↦ ⟨t.map (Quotient.mk α.setoid), (α.quotientLabeling_map_mk t).trans ht⟩⟩

end QuasiLabeling

end Papers.arxiv_2206_07790
