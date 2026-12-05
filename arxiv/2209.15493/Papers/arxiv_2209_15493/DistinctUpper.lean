module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ido Goorevitch, Ron Holzman, "Rainbow
   triangles in families of triangles", arXiv:2209.15493, https://arxiv.org/abs/2209.15493.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15493.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper Bound for Distinct Rainbow-Triangle-Free Families (Theorem 2.1)

Formalization of Section 2 (Theorem 2.1) of Goorevitch and Holzman, *Rainbow triangles in families
of triangles* (`arXiv:2209.15493`, `main.tex:106-168`), proving
that every rainbow-triangle-free family `𝒯` of distinct triangles on `n` vertices satisfies
`|𝒯| ≤ n^2 / 8` (in integer form, `8 * 𝒯.card ≤ (Fintype.card V) ^ 2`).

## Main declarations

* `Papers.arxiv_2209_15493.edgesInB`: edges of `unionGraph 𝒯` spanned inside `B`.
* `Papers.arxiv_2209_15493.betaEdge`, `Papers.arxiv_2209_15493.betaDeg`: edge assignment
  `β : 𝒯 → E(B)` preferring shared edges and its fiber cardinality `d(e)`.
* `Papers.arxiv_2209_15493.sum_sum_betaDeg_eq`: double-counting identity `(1)`.
* `Papers.arxiv_2209_15493.pickedVertex`, `Papers.arxiv_2209_15493.indepSetFor`: the
  independent set `I^b` of size `∑_{e ∈ E(B), b ∈ e} d(e)`, with `card_indepSetFor` and
  `isIndepSet_indepSetFor`.
* `Papers.arxiv_2209_15493.sum_betaDeg_le_card_A`,
  `Papers.arxiv_2209_15493.two_mul_card_le_mul`: inequalities `(2)` and `(3)`.
* `Papers.arxiv_2209_15493.eight_mul_card_le_sq`,
  `Papers.arxiv_2209_15493.card_le_sq_div_eight`: Theorem 2.1.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2209.15493`, Section 2):
* `main.tex:112-118`: `edgesInB`, `exists_edge_in_B_of_mem`, `betaEdge`, `betaDeg`.
* `main.tex:120-123` (Equation `(1)`): `sum_sum_betaDeg_eq`.
* `main.tex:125-136` (Equations `(2)`–`(3)` & Theorem 2.1): `sum_betaDeg_le_card_A`,
  `two_mul_card_le_mul`, `eight_mul_card_le_sq`, `card_le_sq_div_eight`.
* `main.tex:139-167` & Figure 2 (`theorem_2_1.png`):
  `pickedVertex`, `indepSetFor`, `not_mem_triangleEdgeSet_of_pickedVertex`,
  `card_indepSetFor`, `isIndepSet_indepSetFor`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_15493

open Finset

/-! ### Edges in `B` and the edge assignment `β` -/

/-- The set `E(B)` of edges of `unionGraph 𝒯` whose endpoints both lie in `B`. -/
noncomputable def edgesInB {V : Type*} (𝒯 : Finset (Finset V)) (B : Finset V) :
    Finset (Sym2 V) := by
  classical
  exact B.sym2.filter (fun e ↦ ¬ e.IsDiag ∧ ∃ t ∈ 𝒯, e ∈ triangleEdgeSet t)

@[simp]
theorem mem_edgesInB_iff {V : Type*} {𝒯 : Finset (Finset V)} {B : Finset V} {e : Sym2 V} :
    e ∈ edgesInB 𝒯 B ↔ (∀ x ∈ e, x ∈ B) ∧ ¬ e.IsDiag ∧ ∃ t ∈ 𝒯, ∀ x ∈ e, x ∈ t := by
  classical
  unfold edgesInB
  simp only [Finset.mem_filter, Finset.mem_sym2_iff, mem_triangleEdgeSet_iff]
  constructor
  · rintro ⟨hB, hnd, t, ht, _, htv⟩
    exact ⟨hB, hnd, t, ht, htv⟩
  · rintro ⟨hB, hnd, t, ht, htv⟩
    exact ⟨hB, hnd, t, ht, hnd, htv⟩

theorem mem_edgesInB_iff_triangleEdgeSet {V : Type*} {𝒯 : Finset (Finset V)} {B : Finset V}
    {e : Sym2 V} :
    e ∈ edgesInB 𝒯 B ↔ e ∈ B.sym2 ∧ ¬ e.IsDiag ∧ ∃ t ∈ 𝒯, e ∈ triangleEdgeSet t := by
  simp only [mem_edgesInB_iff, Finset.mem_sym2_iff, mem_triangleEdgeSet_iff]
  constructor
  · rintro ⟨hB, hnd, t, ht, htv⟩
    exact ⟨hB, hnd, t, ht, hnd, htv⟩
  · rintro ⟨hB, hnd, t, ht, _, htv⟩
    exact ⟨hB, hnd, t, ht, htv⟩

theorem mk_mem_edgesInB_iff {V : Type*} {𝒯 : Finset (Finset V)} {B : Finset V} {u v : V} :
    s(u, v) ∈ edgesInB 𝒯 B ↔ u ∈ B ∧ v ∈ B ∧ u ≠ v ∧ ∃ t ∈ 𝒯, u ∈ t ∧ v ∈ t := by
  simp only [mem_edgesInB_iff, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
    Sym2.mk_isDiag_iff]
  tauto

/-- When `A` is independent in `unionGraph 𝒯` and `A, B` cover `V`, every triangle `t ∈ 𝒯` has
at least one edge in `edgesInB 𝒯 B`. -/
theorem exists_edge_in_B_of_mem {V : Type*} {𝒯 : Finset (Finset V)} {A B : Finset V}
    (h𝒯 : IsTriangleFamily 𝒯) (hA : (unionGraph 𝒯).IsIndepSet (A : Set V))
    (hcov : ∀ x : V, x ∈ A ∨ x ∈ B) {t : Finset V} (ht : t ∈ 𝒯) :
    ∃ e ∈ edgesInB 𝒯 B, e ∈ triangleEdgeSet t := by
  classical
  have hcard := (card_inter_le_one_and_two_le_card_sdiff hA ht
    ((isTriangleFamily_iff 𝒯).mp h𝒯 t ht)).2
  have hlt : 1 < (t \ A).card := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hlt
  rw [Finset.mem_sdiff] at hu hv
  have huB : u ∈ B := (hcov u).resolve_left hu.2
  have hvB : v ∈ B := (hcov v).resolve_left hv.2
  refine ⟨s(u, v), ?_, ?_⟩
  · exact mk_mem_edgesInB_iff.mpr ⟨huB, hvB, huv, t, ht, hu.1, hv.1⟩
  · exact mk_mem_triangleEdgeSet_iff.mpr ⟨huv, hu.1, hv.1⟩

/-- The edge assignment `β : 𝒯 → E(B)`. For each `t ∈ 𝒯` possessing an edge in `E(B)`,
`betaEdge 𝒯 B t` chooses an edge of `t` in `E(B)` that is shared with another triangle in `𝒯`
if such an edge exists, and otherwise an arbitrary edge of `t` in `E(B)`. -/
noncomputable def betaEdge {V : Type*} (𝒯 : Finset (Finset V)) (B : Finset V)
    (t : Finset V) : Option (Sym2 V) := by
  classical
  exact if _ht : t ∈ 𝒯 then
    if hE : ∃ e ∈ edgesInB 𝒯 B, e ∈ triangleEdgeSet t then
      if hS : ∃ e ∈ edgesInB 𝒯 B,
          e ∈ triangleEdgeSet t ∧ ∃ t' ∈ 𝒯, t' ≠ t ∧ e ∈ triangleEdgeSet t' then
        some (Classical.choose hS)
      else
        some (Classical.choose hE)
    else
      none
  else
    none

/-- Any edge returned by `betaEdge 𝒯 B t` belongs to `edgesInB 𝒯 B` and `triangleEdgeSet t`,
and forces `t ∈ 𝒯`. -/
theorem betaEdge_mem_edgesInB {V : Type*} {𝒯 : Finset (Finset V)} {B : Finset V}
    {t : Finset V} {e : Sym2 V} (h : betaEdge 𝒯 B t = some e) :
    t ∈ 𝒯 ∧ e ∈ edgesInB 𝒯 B ∧ e ∈ triangleEdgeSet t := by
  classical
  unfold betaEdge at h
  by_cases ht : t ∈ 𝒯
  · by_cases hE : ∃ e ∈ edgesInB 𝒯 B, e ∈ triangleEdgeSet t
    · by_cases hS : ∃ e ∈ edgesInB 𝒯 B,
          e ∈ triangleEdgeSet t ∧ ∃ t' ∈ 𝒯, t' ≠ t ∧ e ∈ triangleEdgeSet t'
      · simp only [ht, ↓reduceDIte, hE, hS, Option.some.injEq] at h
        subst h
        have hs := Classical.choose_spec hS
        exact ⟨ht, hs.1, hs.2.1⟩
      · simp only [ht, ↓reduceDIte, hE, hS, Option.some.injEq] at h
        subst h
        have he := Classical.choose_spec hE
        exact ⟨ht, he.1, he.2⟩
    · simp only [ht, ↓reduceDIte, hE] at h
      cases h
  · simp only [ht, ↓reduceDIte] at h
    cases h

/-- When `A` is independent in `unionGraph 𝒯` and `A, B` cover `V`, `betaEdge 𝒯 B t` returns
`some e` for every `t ∈ 𝒯`. -/
theorem betaEdge_eq_some_of_mem {V : Type*} {𝒯 : Finset (Finset V)} {A B : Finset V}
    (h𝒯 : IsTriangleFamily 𝒯) (hA : (unionGraph 𝒯).IsIndepSet (A : Set V))
    (hcov : ∀ x : V, x ∈ A ∨ x ∈ B) {t : Finset V} (ht : t ∈ 𝒯) :
    ∃ e, betaEdge 𝒯 B t = some e ∧ e ∈ edgesInB 𝒯 B ∧ e ∈ triangleEdgeSet t := by
  classical
  have hE : ∃ e ∈ edgesInB 𝒯 B, e ∈ triangleEdgeSet t :=
    exists_edge_in_B_of_mem h𝒯 hA hcov ht
  unfold betaEdge
  by_cases hS : ∃ e ∈ edgesInB 𝒯 B,
      e ∈ triangleEdgeSet t ∧ ∃ t' ∈ 𝒯, t' ≠ t ∧ e ∈ triangleEdgeSet t'
  · simp only [ht, ↓reduceDIte, hE, hS]
    have hs := Classical.choose_spec hS
    exact ⟨_, rfl, hs.1, hs.2.1⟩
  · simp only [ht, ↓reduceDIte, hE, hS]
    have he := Classical.choose_spec hE
    exact ⟨_, rfl, he.1, he.2⟩

/-- In a rainbow-triangle-free family, if `t` and a distinct `t'` share an edge `e ∈ edgesInB 𝒯 B`,
then `betaEdge 𝒯 B t = some e`. -/
theorem betaEdge_eq_of_shared {V : Type*} {𝒯 : Finset (Finset V)} (h𝒯 : IsTriangleFamily 𝒯)
    (hfree : IsRainbowTriangleFree 𝒯) {B : Finset V} {t t' : Finset V} (ht : t ∈ 𝒯)
    (ht' : t' ∈ 𝒯) (hne : t' ≠ t) {e : Sym2 V} (heB : e ∈ edgesInB 𝒯 B)
    (het : e ∈ triangleEdgeSet t) (het' : e ∈ triangleEdgeSet t') :
    betaEdge 𝒯 B t = some e := by
  classical
  have hE : ∃ e ∈ edgesInB 𝒯 B, e ∈ triangleEdgeSet t := ⟨e, heB, het⟩
  have hS : ∃ e ∈ edgesInB 𝒯 B,
      e ∈ triangleEdgeSet t ∧ ∃ t'' ∈ 𝒯, t'' ≠ t ∧ e ∈ triangleEdgeSet t'' :=
    ⟨e, heB, het, t', ht', hne, het'⟩
  unfold betaEdge
  simp only [ht, ↓reduceDIte, hE, hS]
  have hs := Classical.choose_spec hS
  obtain ⟨t'', ht'', hne'', het''⟩ := hs.2.2
  congr 1
  exact eq_of_shared_edges h𝒯 hfree ht ht'' ht' hne'' hne hs.2.1 het het'' het'

/-- The degree `d(e) := |β⁻¹(e)|` of an edge `e` under the assignment `betaEdge 𝒯 B`. -/
noncomputable def betaDeg {V : Type*} (𝒯 : Finset (Finset V)) (B : Finset V)
    (e : Sym2 V) : ℕ := by
  classical
  exact (𝒯.filter (fun t ↦ betaEdge 𝒯 B t = some e)).card

/-- Filter cardinality characterization of `betaDeg` with an explicit `[DecidableEq V]`. -/
theorem betaDeg_eq_card_filter {V : Type*} [DecidableEq V] (𝒯 : Finset (Finset V))
    (B : Finset V) (e : Sym2 V) :
    betaDeg 𝒯 B e = (𝒯.filter (fun t ↦ betaEdge 𝒯 B t = some e)).card := by
  classical
  unfold betaDeg
  congr 1
  ext t
  simp only [Finset.mem_filter]

/-- Double-counting identity `∑ b ∈ B, ∑ e ∈ E(B), [b ∈ e] d(e) = 2 |𝒯|`. -/
theorem sum_sum_betaDeg_eq {V : Type*} [DecidableEq V] {𝒯 : Finset (Finset V)}
    {A B : Finset V} (h𝒯 : IsTriangleFamily 𝒯)
    (hA : (unionGraph 𝒯).IsIndepSet (A : Set V))
    (hcov : ∀ x : V, x ∈ A ∨ x ∈ B) :
    ∑ b ∈ B, ∑ e ∈ (edgesInB 𝒯 B).filter (fun e ↦ b ∈ e), betaDeg 𝒯 B e = 2 * 𝒯.card := by
  classical
  have hswap :
      ∑ b ∈ B, ∑ e ∈ (edgesInB 𝒯 B).filter (fun e ↦ b ∈ e), betaDeg 𝒯 B e =
        ∑ e ∈ edgesInB 𝒯 B, ∑ b ∈ B, (if b ∈ e then betaDeg 𝒯 B e else 0) := by
    calc
      ∑ b ∈ B, ∑ e ∈ (edgesInB 𝒯 B).filter (fun e ↦ b ∈ e), betaDeg 𝒯 B e
          = ∑ b ∈ B, ∑ e ∈ edgesInB 𝒯 B, (if b ∈ e then betaDeg 𝒯 B e else 0) := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.sum_filter]
      _ = ∑ e ∈ edgesInB 𝒯 B, ∑ b ∈ B, (if b ∈ e then betaDeg 𝒯 B e else 0) :=
          Finset.sum_comm
  have hedge : ∀ e ∈ edgesInB 𝒯 B,
      ∑ b ∈ B, (if b ∈ e then betaDeg 𝒯 B e else 0) = 2 * betaDeg 𝒯 B e := by
    intro e he
    rw [mem_edgesInB_iff] at he
    rcases he with ⟨heB, hnd, _⟩
    induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
    have huB : u ∈ B := heB u (by simp)
    have hvB : v ∈ B := heB v (by simp)
    have hfilt : B.filter (fun b ↦ b ∈ s(u, v)) = {u, v} := by
      ext b
      simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.card_pair huv, smul_eq_mul]
  have hsum_deg : ∑ e ∈ edgesInB 𝒯 B, betaDeg 𝒯 B e = 𝒯.card := by
    calc
      ∑ e ∈ edgesInB 𝒯 B, betaDeg 𝒯 B e
          = ∑ e ∈ edgesInB 𝒯 B, ∑ t ∈ 𝒯, (if betaEdge 𝒯 B t = some e then 1 else 0) := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [betaDeg_eq_card_filter, Finset.card_filter]
      _ = ∑ t ∈ 𝒯, ∑ e ∈ edgesInB 𝒯 B, (if betaEdge 𝒯 B t = some e then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ _t ∈ 𝒯, 1 := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          obtain ⟨e₀, he₀, he₀B, _⟩ := betaEdge_eq_some_of_mem h𝒯 hA hcov ht
          have hite : ∀ e : Sym2 V,
              (if betaEdge 𝒯 B t = some e then (1 : ℕ) else 0) =
                (if e₀ = e then 1 else 0) := fun e ↦ by
            simp only [he₀, Option.some.injEq]
          simp_rw [hite]
          simp [he₀B]
      _ = 𝒯.card := by simp
  calc
    ∑ b ∈ B, ∑ e ∈ (edgesInB 𝒯 B).filter (fun e ↦ b ∈ e), betaDeg 𝒯 B e
        = ∑ e ∈ edgesInB 𝒯 B, ∑ b ∈ B, (if b ∈ e then betaDeg 𝒯 B e else 0) := hswap
    _ = ∑ e ∈ edgesInB 𝒯 B, 2 * betaDeg 𝒯 B e := Finset.sum_congr rfl hedge
    _ = 2 * ∑ e ∈ edgesInB 𝒯 B, betaDeg 𝒯 B e := (Finset.mul_sum ..).symm
    _ = 2 * 𝒯.card := by rw [hsum_deg]

/-! ### Construction of the independent set `I^b` -/

/-- The vertex contributed by triangle `t` to `indepSetFor 𝒯 B b`:
* if `betaEdge 𝒯 B t = some e` with `e ∈ edgesInB 𝒯 B` and `b ∈ e`:
  - if `betaDeg 𝒯 B e = 1`, pick the other vertex of `e` distinct from `b`;
  - otherwise, pick a vertex of `t` outside `e`;
* otherwise, `none`. -/
noncomputable def pickedVertex {V : Type*} (𝒯 : Finset (Finset V)) (B : Finset V) (b : V)
    (t : Finset V) : Option V := by
  classical
  exact match betaEdge 𝒯 B t with
  | none => none
  | some e =>
    if he : e ∈ edgesInB 𝒯 B ∧ b ∈ e then
      if betaDeg 𝒯 B e = 1 then
        some (Sym2.Mem.other he.2)
      else if hv : ∃ v ∈ t, v ∉ e then
        some (Classical.choose hv)
      else
        none
    else
      none

/-- The set `I^b` of vertices contributed by triangles assigned to edges in `E(B)` incident to
`b`. -/
noncomputable def indepSetFor {V : Type*} (𝒯 : Finset (Finset V)) (B : Finset V) (b : V) :
    Finset V := by
  classical
  exact 𝒯.biUnion (fun t ↦ (pickedVertex 𝒯 B b t).toFinset)

/-- If `b` is not an endpoint of `betaEdge 𝒯 B t`, then `t` contributes `none` to
`indepSetFor 𝒯 B b`. -/
theorem pickedVertex_eq_none_of_not_mem_betaEdge {V : Type*} {𝒯 : Finset (Finset V)}
    {B : Finset V} {b : V} {t : Finset V} {e : Sym2 V}
    (hbeta : betaEdge 𝒯 B t = some e) (hb : b ∉ e) :
    pickedVertex 𝒯 B b t = none := by
  classical
  unfold pickedVertex
  rw [hbeta]
  dsimp only
  have hne : ¬ (e ∈ edgesInB 𝒯 B ∧ b ∈ e) := fun h ↦ hb h.2
  simp only [hne, ↓reduceDIte]

/-- Properties of a vertex `v` contributed by `t` to `indepSetFor 𝒯 B b`. -/
theorem pickedVertex_spec {V : Type*} {𝒯 : Finset (Finset V)} {B : Finset V} {b v : V}
    {t : Finset V} (hv : pickedVertex 𝒯 B b t = some v) :
    ∃ e ∈ edgesInB 𝒯 B, betaEdge 𝒯 B t = some e ∧ b ∈ e ∧ v ∈ t ∧ v ≠ b ∧
      s(b, v) ∈ triangleEdgeSet t := by
  classical
  obtain ⟨e, hbeta⟩ : ∃ e, betaEdge 𝒯 B t = some e := by
    unfold pickedVertex at hv
    cases h : betaEdge 𝒯 B t
    · simp [h] at hv
    · exact ⟨_, rfl⟩
  unfold pickedVertex at hv
  rw [hbeta] at hv
  dsimp only at hv
  by_cases he : e ∈ edgesInB 𝒯 B ∧ b ∈ e
  · simp only [he, and_self, ↓reduceDIte] at hv
    by_cases hdeg : betaDeg 𝒯 B e = 1
    · simp only [hdeg, ↓reduceIte, Option.some.injEq] at hv
      subst hv
      obtain ⟨_, _, het⟩ := betaEdge_mem_edgesInB hbeta
      rw [mem_triangleEdgeSet_iff] at het
      have hvm : Sym2.Mem.other he.2 ∈ e := Sym2.other_mem he.2
      have hvn : Sym2.Mem.other he.2 ≠ b := Sym2.other_ne het.1 he.2
      have hvt : Sym2.Mem.other he.2 ∈ t := het.2 _ hvm
      have hbt : b ∈ t := het.2 b he.2
      exact ⟨e, he.1, hbeta, he.2, hvt, hvn,
        mk_mem_triangleEdgeSet_iff.mpr ⟨hvn.symm, hbt, hvt⟩⟩
    · simp only [hdeg, ↓reduceIte] at hv
      by_cases hex : ∃ v ∈ t, v ∉ e
      · simp only [hex, ↓reduceDIte, Option.some.injEq] at hv
        subst hv
        obtain ⟨_, _, het⟩ := betaEdge_mem_edgesInB hbeta
        rw [mem_triangleEdgeSet_iff] at het
        have hspec := Classical.choose_spec hex
        have hvn : Classical.choose hex ≠ b := fun heq ↦ hspec.2 (heq ▸ he.2)
        have hbt : b ∈ t := het.2 b he.2
        exact ⟨e, he.1, hbeta, he.2, hspec.1, hvn,
          mk_mem_triangleEdgeSet_iff.mpr ⟨hvn.symm, hbt, hspec.1⟩⟩
      · simp only [hex, ↓reduceDIte] at hv
        cases hv
  · simp only [he, ↓reduceDIte] at hv
    cases hv

private lemma pickedVertex_isSome_of_betaEdge {V : Type*} {𝒯 : Finset (Finset V)}
    (h𝒯 : IsTriangleFamily 𝒯) {B : Finset V} {b : V} {t : Finset V} (ht : t ∈ 𝒯)
    {e : Sym2 V} (hbeta : betaEdge 𝒯 B t = some e) (heB : e ∈ edgesInB 𝒯 B) (hbe : b ∈ e) :
    ∃ v, pickedVertex 𝒯 B b t = some v := by
  classical
  have hex : ∃ v ∈ t, v ∉ e := by
    obtain ⟨_, _, het⟩ := betaEdge_mem_edgesInB hbeta
    induction e using Sym2.ind with | _ x y =>
    rw [mk_mem_triangleEdgeSet_iff] at het
    by_contra! hall
    have hsub : t ⊆ ({x, y} : Finset V) := fun v hv ↦ by
      simpa [Sym2.mem_iff] using hall v hv
    have hle := Finset.card_le_card hsub
    have hcard_t : t.card = 3 := (isTriangleFamily_iff 𝒯).mp h𝒯 t ht
    have hcard_xy : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  have he : e ∈ edgesInB 𝒯 B ∧ b ∈ e := ⟨heB, hbe⟩
  unfold pickedVertex
  rw [hbeta]
  dsimp only
  simp only [he, and_self, ↓reduceDIte]
  by_cases hdeg : betaDeg 𝒯 B e = 1
  · simp only [hdeg, ↓reduceIte]
    exact ⟨_, rfl⟩
  · simp only [hdeg, ↓reduceIte, hex, ↓reduceDIte]
    exact ⟨_, rfl⟩

/-- Key unified exclusion lemma: if triangle `t` contributes `v` to `I^b`, then no other triangle
`t' ∈ 𝒯` (`t' ≠ t`) contains the edge `{b, v}`. -/
theorem not_mem_triangleEdgeSet_of_pickedVertex {V : Type*} {𝒯 : Finset (Finset V)}
    (h𝒯 : IsTriangleFamily 𝒯) (hfree : IsRainbowTriangleFree 𝒯) {B : Finset V} {b v : V}
    {t t' : Finset V} (ht : t ∈ 𝒯) (hv : pickedVertex 𝒯 B b t = some v)
    (ht' : t' ∈ 𝒯) (hne : t' ≠ t) :
    s(b, v) ∉ triangleEdgeSet t' := by
  classical
  intro hbv_t'
  obtain ⟨e, heB, hbeta, hbe, _, _, hbv_t⟩ := pickedVertex_spec hv
  obtain ⟨_, _, het⟩ := betaEdge_mem_edgesInB hbeta
  have he : e ∈ edgesInB 𝒯 B ∧ b ∈ e := ⟨heB, hbe⟩
  by_cases hdeg : betaDeg 𝒯 B e = 1
  · have hv_eq : v = Sym2.Mem.other hbe := by
      unfold pickedVertex at hv
      rw [hbeta] at hv
      dsimp only at hv
      simp only [he, and_self, ↓reduceDIte, hdeg, ↓reduceIte, Option.some.injEq] at hv
      exact hv.symm
    have he_eq : s(b, v) = e := by rw [hv_eq, Sym2.other_spec hbe]
    have het' : e ∈ triangleEdgeSet t' := he_eq ▸ hbv_t'
    have hbeta' : betaEdge 𝒯 B t' = some e :=
      betaEdge_eq_of_shared h𝒯 hfree ht' ht hne.symm heB het' het
    have hsub :
        ({t, t'} : Finset (Finset V)) ⊆ 𝒯.filter (fun s ↦ betaEdge 𝒯 B s = some e) := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      simp only [Finset.mem_filter]
      rcases hs with rfl | rfl
      · exact ⟨ht, hbeta⟩
      · exact ⟨ht', hbeta'⟩
    have hle : 2 ≤ betaDeg 𝒯 B e := by
      rw [betaDeg_eq_card_filter]
      calc 2 = ({t, t'} : Finset (Finset V)).card := (Finset.card_pair hne.symm).symm
        _ ≤ _ := Finset.card_le_card hsub
    omega
  · have hv_not_e : v ∉ e := by
      unfold pickedVertex at hv
      rw [hbeta] at hv
      dsimp only at hv
      simp only [he, and_self, ↓reduceDIte, hdeg, ↓reduceIte] at hv
      by_cases hex : ∃ v ∈ t, v ∉ e
      · simp only [hex, ↓reduceDIte, Option.some.injEq] at hv
        rw [← hv]
        exact (Classical.choose_spec hex).2
      · simp only [hex, ↓reduceDIte] at hv
        cases hv
    have ht_mem : t ∈ 𝒯.filter (fun s ↦ betaEdge 𝒯 B s = some e) :=
      Finset.mem_filter.mpr ⟨ht, hbeta⟩
    have hpos : 0 < (𝒯.filter (fun s ↦ betaEdge 𝒯 B s = some e)).card :=
      Finset.card_pos.mpr ⟨t, ht_mem⟩
    have hgt : 1 < (𝒯.filter (fun s ↦ betaEdge 𝒯 B s = some e)).card := by
      rw [betaDeg_eq_card_filter] at hdeg
      omega
    obtain ⟨s₁, hs₁, s₂, hs₂, hs₁₂⟩ := Finset.one_lt_card.mp hgt
    have ht₂_ex : ∃ t₂ ∈ 𝒯.filter (fun s ↦ betaEdge 𝒯 B s = some e), t₂ ≠ t := by
      by_cases h1 : s₁ = t
      · exact ⟨s₂, hs₂, fun h ↦ hs₁₂ (h1.trans h.symm)⟩
      · exact ⟨s₁, hs₁, h1⟩
    obtain ⟨t₂, ht₂_mem, hnt₂⟩ := ht₂_ex
    rw [Finset.mem_filter] at ht₂_mem
    obtain ⟨_, _, het₂⟩ := betaEdge_mem_edgesInB ht₂_mem.2
    have he_eq : e = s(b, v) :=
      eq_of_shared_edges h𝒯 hfree ht ht₂_mem.1 ht' hnt₂ hne het hbv_t het₂ hbv_t'
    exact hv_not_e (he_eq ▸ Sym2.mem_mk_right b v)

private lemma pickedVertex_injOn {V : Type*} {𝒯 : Finset (Finset V)}
    (h𝒯 : IsTriangleFamily 𝒯) (hfree : IsRainbowTriangleFree 𝒯) {B : Finset V} {b v : V}
    {t₁ t₂ : Finset V} (ht₁ : t₁ ∈ 𝒯) (ht₂ : t₂ ∈ 𝒯)
    (hv₁ : pickedVertex 𝒯 B b t₁ = some v) (hv₂ : pickedVertex 𝒯 B b t₂ = some v) :
    t₁ = t₂ := by
  by_contra hne
  obtain ⟨_, _, _, _, _, _, hbv₂⟩ := pickedVertex_spec hv₂
  exact not_mem_triangleEdgeSet_of_pickedVertex h𝒯 hfree ht₁ hv₁ ht₂ (Ne.symm hne) hbv₂

@[simp]
theorem mem_indepSetFor_iff {V : Type*} {𝒯 : Finset (Finset V)} {B : Finset V} {b v : V} :
    v ∈ indepSetFor 𝒯 B b ↔ ∃ t ∈ 𝒯, pickedVertex 𝒯 B b t = some v := by
  classical
  unfold indepSetFor
  simp only [Finset.mem_biUnion, Option.mem_toFinset, Option.mem_def]

/-- In a rainbow-triangle-free family, the vertices contributed to `indepSetFor 𝒯 B b` are
distinct, so `#(indepSetFor 𝒯 B b) = ∑ e ∈ (edgesInB 𝒯 B).filter (b ∈ ·), betaDeg 𝒯 B e`. -/
theorem card_indepSetFor {V : Type*} [DecidableEq V] {𝒯 : Finset (Finset V)}
    (h𝒯 : IsTriangleFamily 𝒯) (hfree : IsRainbowTriangleFree 𝒯) (B : Finset V) (b : V) :
    (indepSetFor 𝒯 B b).card =
      ∑ e ∈ (edgesInB 𝒯 B).filter (fun e ↦ b ∈ e), betaDeg 𝒯 B e := by
  classical
  let E_b : Finset (Sym2 V) := (edgesInB 𝒯 B).filter (fun e ↦ b ∈ e)
  let S : Finset (Finset V) := 𝒯.filter (fun t ↦ (pickedVertex 𝒯 B b t).isSome)
  have hS_card : (indepSetFor 𝒯 B b).card = S.card := by
    have hindep_eq : indepSetFor 𝒯 B b = S.biUnion (fun t ↦ (pickedVertex 𝒯 B b t).toFinset) := by
      ext v
      simp only [mem_indepSetFor_iff, Finset.mem_biUnion, Finset.mem_filter,
        Option.mem_toFinset, Option.mem_def, S]
      constructor
      · rintro ⟨t, ht, hv⟩
        exact ⟨t, ⟨ht, by simp [hv]⟩, hv⟩
      · rintro ⟨t, ⟨ht, _⟩, hv⟩
        exact ⟨t, ht, hv⟩
    rw [hindep_eq, Finset.card_biUnion]
    · calc
        ∑ t ∈ S, (pickedVertex 𝒯 B b t).toFinset.card
            = ∑ _t ∈ S, 1 := by
              refine Finset.sum_congr rfl fun t ht ↦ ?_
              have hsome : (pickedVertex 𝒯 B b t).isSome = true := (Finset.mem_filter.mp ht).2
              rcases Option.isSome_iff_exists.mp hsome with ⟨v, hv⟩
              simp [hv]
        _ = S.card := by simp
    · intro t₁ ht₁ t₂ ht₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      rw [Option.mem_toFinset, Option.mem_def] at hv₁ hv₂
      exact hne (pickedVertex_injOn h𝒯 hfree (Finset.mem_filter.mp ht₁).1
        (Finset.mem_filter.mp ht₂).1 hv₁ hv₂)
  have hS_eq : S = E_b.biUnion (fun e ↦ 𝒯.filter (fun t ↦ betaEdge 𝒯 B t = some e)) := by
    ext t
    simp only [S, E_b, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨ht, hsome⟩
      rcases Option.isSome_iff_exists.mp hsome with ⟨v, hv⟩
      obtain ⟨e, heB, hbeta, hbe, _, _, _⟩ := pickedVertex_spec hv
      exact ⟨e, ⟨heB, hbe⟩, ht, hbeta⟩
    · rintro ⟨e, ⟨heB, hbe⟩, ht, hbeta⟩
      obtain ⟨v, hv⟩ := pickedVertex_isSome_of_betaEdge h𝒯 ht hbeta heB hbe
      exact ⟨ht, by simp [hv]⟩
  rw [hS_card, hS_eq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [betaDeg_eq_card_filter]
  · intro e₁ _ e₂ _ he₁₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    rw [Finset.mem_filter] at ht₁ ht₂
    have hopt : some e₁ = some e₂ := ht₁.2.symm.trans ht₂.2
    exact he₁₂ (Option.some.inj hopt)

/-- The set `indepSetFor 𝒯 B b` is independent in `unionGraph 𝒯`. -/
theorem isIndepSet_indepSetFor {V : Type*} {𝒯 : Finset (Finset V)}
    (h𝒯 : IsTriangleFamily 𝒯) (hfree : IsRainbowTriangleFree 𝒯) (B : Finset V) (b : V) :
    (unionGraph 𝒯).IsIndepSet (indepSetFor 𝒯 B b : Set V) := by
  classical
  intro v₁ hv₁ v₂ hv₂ hv₁₂ hadj
  rw [Finset.mem_coe, mem_indepSetFor_iff] at hv₁ hv₂
  obtain ⟨t₁, ht₁, hpick₁⟩ := hv₁
  obtain ⟨t₂, ht₂, hpick₂⟩ := hv₂
  obtain ⟨_, _, _, _, hv₁_t₁, hv₁b, hbv₁⟩ := pickedVertex_spec hpick₁
  obtain ⟨_, _, _, _, hv₂_t₂, hv₂b, hbv₂⟩ := pickedVertex_spec hpick₂
  have ht₁₂ : t₁ ≠ t₂ := fun heq ↦
    hv₁₂ (Option.some.inj (hpick₁.symm.trans (heq ▸ hpick₂)))
  rw [unionGraph_adj] at hadj
  obtain ⟨_, t, ht, hv₁t, hv₂t⟩ := hadj
  have ht_t₁ : t ≠ t₁ := by
    intro heq
    have hv₂_t₁ : v₂ ∈ t₁ := heq ▸ hv₂t
    have hbv₂_t₁ : s(b, v₂) ∈ triangleEdgeSet t₁ :=
      mk_mem_triangleEdgeSet_iff.mpr ⟨hv₂b.symm, (mk_mem_triangleEdgeSet_iff.mp hbv₁).2.1, hv₂_t₁⟩
    exact not_mem_triangleEdgeSet_of_pickedVertex h𝒯 hfree ht₂ hpick₂ ht₁ ht₁₂ hbv₂_t₁
  have ht_t₂ : t ≠ t₂ := by
    intro heq
    have hv₁_t₂ : v₁ ∈ t₂ := heq ▸ hv₁t
    have hbv₁_t₂ : s(b, v₁) ∈ triangleEdgeSet t₂ :=
      mk_mem_triangleEdgeSet_iff.mpr ⟨hv₁b.symm, (mk_mem_triangleEdgeSet_iff.mp hbv₂).2.1, hv₁_t₂⟩
    exact not_mem_triangleEdgeSet_of_pickedVertex h𝒯 hfree ht₁ hpick₁ ht₂ ht₁₂.symm hbv₁_t₂
  have hb_t₁ : b ∈ t₁ := (mk_mem_triangleEdgeSet_iff.mp hbv₁).2.1
  have hb_t₂ : b ∈ t₂ := (mk_mem_triangleEdgeSet_iff.mp hbv₂).2.1
  have hrt : HasRainbowTriangle 𝒯 := by
    rw [hasRainbowTriangle_def]
    exact ⟨b, v₁, v₂, hv₁b.symm, hv₂b.symm, hv₁₂,
      t₁, ht₁, t₂, ht₂, t, ht, ht₁₂, ht_t₁.symm, ht_t₂.symm,
      hb_t₁, hv₁_t₁, hb_t₂, hv₂_t₂, hv₁t, hv₂t⟩
  exact (isRainbowTriangleFree_iff 𝒯).mp hfree hrt

/-! ### Degree-sum bounds and upper bound for distinct triangles -/

/-- For each `b : V`, the number of triangles assigned to edges in `E(B)` incident to `b` is at
most the cardinality of a maximum independent set `A`. -/
theorem sum_betaDeg_le_card_A {V : Type*} [Finite V] [DecidableEq V]
    {𝒯 : Finset (Finset V)} {A : Finset V} (h𝒯 : IsTriangleFamily 𝒯)
    (hfree : IsRainbowTriangleFree 𝒯) (hA : (unionGraph 𝒯).IsMaximumIndepSet A)
    (B : Finset V) (b : V) :
    ∑ e ∈ (edgesInB 𝒯 B).filter (fun e ↦ b ∈ e), betaDeg 𝒯 B e ≤ A.card := by
  rw [← card_indepSetFor h𝒯 hfree B b]
  exact hA.maximum (indepSetFor 𝒯 B b) (isIndepSet_indepSetFor h𝒯 hfree B b)

/-- Product upper bound `2 * |𝒯| ≤ |B| * |A|` for a maximum independent set `A` and
complementary cover `B`. -/
theorem two_mul_card_le_mul {V : Type*} [Finite V] {𝒯 : Finset (Finset V)} {A B : Finset V}
    (h𝒯 : IsTriangleFamily 𝒯) (hfree : IsRainbowTriangleFree 𝒯)
    (hA : (unionGraph 𝒯).IsMaximumIndepSet A)
    (hcov : ∀ x : V, x ∈ A ∨ x ∈ B) :
    2 * 𝒯.card ≤ B.card * A.card := by
  classical
  calc
    2 * 𝒯.card
        = ∑ b ∈ B, ∑ e ∈ (edgesInB 𝒯 B).filter (fun e ↦ b ∈ e), betaDeg 𝒯 B e :=
          (sum_sum_betaDeg_eq h𝒯 hA.isIndepSet hcov).symm
    _ ≤ ∑ _b ∈ B, A.card :=
        Finset.sum_le_sum fun b _ ↦ sum_betaDeg_le_card_A h𝒯 hfree hA B b
    _ = B.card * A.card := by rw [Finset.sum_const, smul_eq_mul]

/-- Integer upper bound: every rainbow-triangle-free family `𝒯` of distinct triangles on `n`
vertices satisfies `8 * |𝒯| ≤ n^2`. -/
theorem eight_mul_card_le_sq {V : Type*} [Fintype V] {𝒯 : Finset (Finset V)}
    (h𝒯 : IsTriangleFamily 𝒯) (hfree : IsRainbowTriangleFree 𝒯) :
    8 * 𝒯.card ≤ (Fintype.card V) ^ 2 := by
  classical
  obtain ⟨A, hA⟩ := (unionGraph 𝒯).maximumIndepSet_exists
  let B : Finset V := Finset.univ \ A
  have hAB : Disjoint A B := disjoint_sdiff_self_right
  have hcov : ∀ x : V, x ∈ A ∨ x ∈ B := fun x ↦ by
    by_cases hx : x ∈ A
    · exact Or.inl hx
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
  have h2 := two_mul_card_le_mul h𝒯 hfree hA hcov
  have hcard : A.card + B.card = Fintype.card V := by
    have hunion : A ∪ B = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      exact hcov x
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hAB]
  have hsq : 4 * (B.card * A.card) ≤ (Fintype.card V) ^ 2 := by
    rw [← hcard]
    zify
    nlinarith [sq_nonneg ((A.card : ℤ) - B.card)]
  omega

/-- Real upper bound: every rainbow-triangle-free family `𝒯` of distinct triangles on `n`
vertices satisfies `|𝒯| ≤ n^2 / 8`. -/
theorem card_le_sq_div_eight {V : Type*} [Fintype V] {𝒯 : Finset (Finset V)}
    (h𝒯 : IsTriangleFamily 𝒯) (hfree : IsRainbowTriangleFree 𝒯) :
    (𝒯.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 8 := by
  have h := eight_mul_card_le_sq h𝒯 hfree
  have hR : (8 : ℝ) * (𝒯.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by exact_mod_cast h
  linarith

end Papers.arxiv_2209_15493
