module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gordon F. Royle, Cheryl E. Praeger, S. P.
   Glasby, Saul D. Freedman, Alice Devillers, "Tournaments and Even Graphs are Equinumerous",
   arXiv:2204.01947, https://arxiv.org/abs/2204.01947, DOI:
   https://doi.org/10.1007/s10801-022-01197-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01947.GraphAction

/-!
# Sense Reversal, Andersson's Orientation Independence, and Odd and Even Graphs

This module formalizes edge sense reversal, Andersson's orientation-independence theorem, odd and
even simple graphs, isomorphism and permutation transport, and edge inversions from Royle, Praeger,
Glasby, Freedman, and Devillers, *Tournaments and Even Graphs are Equinumerous*
(`tournaments-arxiv.tex`, Sections 1 & 4), inside
`Papers.arxiv_2204_01947`:

1. **Sense reversal (`ReversesEdge`, `reversedEdgeCount`)**: characterization of whether a
   permutation `g : Equiv.Perm V` reverses the orientation of an edge `s(u, v)` with respect to
   a digraph `D`, and the count `Papers.arxiv_2204_01947.reversedEdgeCount` guarded by
   `[Finite V]`.
2. **Andersson's orientation-independence theorem**: via a `ℤˣ`-valued orientation-agreement
   involution over `X.edgeSet`, `(-1 : ℤˣ) ^ reversedEdgeCount X D g` and the parity
   `Odd (reversedEdgeCount X D g)` are independent of the choice of orientation `D` of `X`
   whenever `g • X = X` (`Papers.arxiv_2204_01947.prod_revSign_eq_of_isOrientationOf`,
   `Papers.arxiv_2204_01947.odd_reversedEdgeCount_iff_of_isOrientationOf`).
3. **Odd automorphisms, odd graphs, and even graphs**:
   `Papers.arxiv_2204_01947.IsOddAut`, `Papers.arxiv_2204_01947.IsOddGraph`, and
   `Papers.arxiv_2204_01947.IsEvenGraph`, with orientation-independence equivalences,
   graph-isomorphism transport (`Papers.arxiv_2204_01947.iso_isOddAut_iff`,
   `Papers.arxiv_2204_01947.iso_isOddGraph_iff`,
   `Papers.arxiv_2204_01947.iso_isEvenGraph_iff`), and permutation-action invariance
   (`Papers.arxiv_2204_01947.perm_smul_isOddGraph_iff`,
   `Papers.arxiv_2204_01947.perm_smul_isEvenGraph_iff`).
4. **Inversions and linear-order bridge**: `Papers.arxiv_2204_01947.IsInversion` and
   `Papers.arxiv_2204_01947.inversionEdgeCount` for `[LinearOrder V]`, bridging to
   `Digraph.ofLinearOrder` (`Papers.arxiv_2204_01947.isOrientationOf_ofLinearOrder_inf`,
   `Papers.arxiv_2204_01947.reversedEdgeCount_ofLinearOrder_inf`) and stabilizer elements
   (`Papers.arxiv_2204_01947.isOddAut_stabilizer_iff_odd_inversionEdgeCount`).

## Main declarations

- `Papers.arxiv_2204_01947.ReversesEdge`, `Papers.arxiv_2204_01947.reversedEdgeCount`
- `Papers.arxiv_2204_01947.revSign`, `Papers.arxiv_2204_01947.graphEdgeSetEquiv`,
  `Papers.arxiv_2204_01947.prod_revSign_eq_neg_one_pow`,
  `Papers.arxiv_2204_01947.units_neg_one_pow_eq_neg_one_iff`
- `Papers.arxiv_2204_01947.prod_revSign_eq_of_isOrientationOf`,
  `Papers.arxiv_2204_01947.odd_reversedEdgeCount_iff_of_isOrientationOf`,
  `Papers.arxiv_2204_01947.perm_smul_eq_self_of_iso`
- `Papers.arxiv_2204_01947.IsOddAut`, `Papers.arxiv_2204_01947.IsOddGraph`,
  `Papers.arxiv_2204_01947.IsEvenGraph`, `Papers.arxiv_2204_01947.iso_isOddAut_iff`,
  `Papers.arxiv_2204_01947.iso_isOddGraph_iff`, `Papers.arxiv_2204_01947.iso_isEvenGraph_iff`
- `Papers.arxiv_2204_01947.IsInversion`, `Papers.arxiv_2204_01947.inversionEdgeCount`,
  `Papers.arxiv_2204_01947.isOrientationOf_ofLinearOrder_inf`,
  `Papers.arxiv_2204_01947.reversedEdgeCount_ofLinearOrder_inf`,
  `Papers.arxiv_2204_01947.isOddAut_iff_odd_inversionEdgeCount`,
  `Papers.arxiv_2204_01947.isOddAut_stabilizer_iff_odd_inversionEdgeCount`

## Source correspondence

- `tournaments-arxiv.tex` (`arXiv:2204.01947`), Sections 1 & 4:
  - Section 1 (`\section{Introduction}`): `Papers.arxiv_2204_01947.ReversesEdge`,
    `Papers.arxiv_2204_01947.reversedEdgeCount`, Andersson's theorem
    (`Papers.arxiv_2204_01947.prod_revSign_eq_of_isOrientationOf`,
    `Papers.arxiv_2204_01947.odd_reversedEdgeCount_iff_of_isOrientationOf`),
    `Papers.arxiv_2204_01947.IsOddAut`, `Papers.arxiv_2204_01947.IsOddGraph`, and
    `Papers.arxiv_2204_01947.IsEvenGraph`.
  - Section 4: `Papers.arxiv_2204_01947.IsInversion`,
    `Papers.arxiv_2204_01947.inversionEdgeCount`,
    `Papers.arxiv_2204_01947.isOddAut_iff_odd_inversionEdgeCount`, and
    `Papers.arxiv_2204_01947.isOddAut_stabilizer_iff_odd_inversionEdgeCount`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_01947

open Finset
open scoped Papers.arxiv_2204_01947

/-! ### 1. Sense Reversal -/

section SenseReversal

variable {V : Type*}

/-- An unordered pair `s(u, v)` has its sense reversed by `g : Equiv.Perm V` with respect to
`D : Digraph V` when `D` directs `{u, v}` from one endpoint to the other and directs `{g u, g v}`
in the opposite direction. -/
def ReversesEdge (D : Digraph V) (g : Equiv.Perm V) : Sym2 V → Prop :=
  Sym2.lift
    ⟨fun u v ↦ (D.Adj u v ∧ D.Adj (g v) (g u)) ∨ (D.Adj v u ∧ D.Adj (g u) (g v)),
      fun _ _ ↦ propext or_comm⟩

/-- Definitional unfolding of `ReversesEdge`. -/
lemma reversesEdge_def (D : Digraph V) (g : Equiv.Perm V) :
    ReversesEdge D g =
      Sym2.lift
        ⟨fun u v ↦ (D.Adj u v ∧ D.Adj (g v) (g u)) ∨ (D.Adj v u ∧ D.Adj (g u) (g v)),
          fun _ _ ↦ propext or_comm⟩ := by
  rfl

/-- Evaluation of `ReversesEdge` on an unordered pair `s(u, v)`. -/
@[scoped simp, scoped grind =]
theorem reversesEdge_mk (D : Digraph V) (g : Equiv.Perm V) (u v : V) :
    ReversesEdge D g s(u, v) ↔
      (D.Adj u v ∧ D.Adj (g v) (g u)) ∨ (D.Adj v u ∧ D.Adj (g u) (g v)) := by
  rfl

/-- Over an orientation `D` of `X`, if `D` directs `{u, v}` from `u` to `v`, then `g` reverses
the sense of `s(u, v)` if and only if `D` directs `{g u, g v}` from `g v` to `g u`. -/
theorem reversesEdge_of_isOrientationOf_adj {X : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf X) {g : Equiv.Perm V} {u v : V} (huv : D.Adj u v) :
    ReversesEdge D g s(u, v) ↔ D.Adj (g v) (g u) := by
  rw [reversesEdge_mk]
  have hnot : ¬ D.Adj v u := hD.isOriented.not_adj_symm huv
  exact ⟨fun h ↦ h.elim (fun h' ↦ h'.2) (fun h' ↦ (hnot h'.1).elim), fun hgv ↦ .inl ⟨huv, hgv⟩⟩

/-- When `g` preserves `X` (`g • X = X`) and `D` is an orientation of `X` directing `u` to `v`,
`g` reverses `s(u, v)` if and only if `D` does not direct `g u` to `g v`. -/
theorem reversesEdge_iff_not_adj_of_isOrientationOf {X : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf X) {g : Equiv.Perm V} (hg : g • X = X) {u v : V} (huv : D.Adj u v) :
    ReversesEdge D g s(u, v) ↔ ¬ D.Adj (g u) (g v) := by
  rw [reversesEdge_of_isOrientationOf_adj hD huv]
  have hXguv : X.Adj (g u) (g v) := by
    rw [← hg, graph_perm_smul_adj_apply]
    exact hD.adj_of_adj huv
  exact ⟨fun hvu huv' ↦ hD.isOriented.not_adj_symm huv' hvu,
    fun hnot ↦ (hD.adj_or_adj_of_adj hXguv).resolve_left hnot⟩

/-- The number of edges of `X` whose sense with respect to `D` is reversed by `g`, guarded by
`[Finite V]`. -/
noncomputable def reversedEdgeCount [Finite V] (X : SimpleGraph V) (D : Digraph V)
    (g : Equiv.Perm V) : ℕ :=
  @Fintype.card {e : X.edgeSet // ReversesEdge D g e.1} (Fintype.ofFinite _)

/-- Definitional `Nat.card` characterization of `reversedEdgeCount`. -/
lemma reversedEdgeCount_def [Finite V] (X : SimpleGraph V) (D : Digraph V) (g : Equiv.Perm V) :
    reversedEdgeCount X D g = Nat.card {e : X.edgeSet // ReversesEdge D g e.1} := by
  let _ : Fintype {e : X.edgeSet // ReversesEdge D g e.1} := Fintype.ofFinite _
  exact (Nat.card_eq_fintype_card (α := {e : X.edgeSet // ReversesEdge D g e.1})).symm

/-- On a graph with `Fintype X.edgeSet` and decidable sense reversal, `reversedEdgeCount` equals
the cardinality of the filtered `Finset` of reversed edges. -/
theorem reversedEdgeCount_eq_card_filter [Finite V] (X : SimpleGraph V) (D : Digraph V)
    (g : Equiv.Perm V) [Fintype X.edgeSet] [DecidablePred (ReversesEdge D g)] :
    reversedEdgeCount X D g = #{e : X.edgeSet | ReversesEdge D g e.1} := by
  rw [reversedEdgeCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

end SenseReversal

/-! ### 2. Andersson's Orientation-Independence Theorem -/

section Andersson

variable {V : Type*}

private lemma units_sq_eq_one (u : ℤˣ) : u * u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- `(-1 : ℤˣ) ^ k = -1` if and only if `k` is odd. -/
theorem units_neg_one_pow_eq_neg_one_iff (k : ℕ) : (-1 : ℤˣ) ^ k = -1 ↔ Odd k := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hneven : ¬ Odd (m + m) := by
      rw [Nat.not_odd_iff_even, ← two_mul]
      exact even_two_mul m
    rw [iff_false_right hneven, ← two_mul, pow_mul]
    simp [show ((-1 : ℤˣ) ^ 2) = 1 by decide]
  · simp [pow_add, pow_mul, show ((-1 : ℤˣ) ^ 2) = 1 by decide]

/-- Unit sign (`-1` if `g` reverses `e` with respect to `D`, `1` otherwise). -/
noncomputable def revSign (D : Digraph V) (g : Equiv.Perm V) (e : Sym2 V) : ℤˣ := by
  classical exact if ReversesEdge D g e then -1 else 1

/-- Evaluating `revSign D g e` yields `-1` when `g` reverses `e` and `1` otherwise. -/
@[scoped simp]
theorem revSign_apply (D : Digraph V) (g : Equiv.Perm V) (e : Sym2 V)
    [Decidable (ReversesEdge D g e)] :
    revSign D g e = if ReversesEdge D g e then -1 else 1 := by
  classical
  dsimp only [revSign]
  split_ifs <;> rfl

private noncomputable def agreeSign (D₁ D₂ : Digraph V) (e : Sym2 V) : ℤˣ := by
  classical
  exact if Sym2.lift
      ⟨fun u v ↦ (D₁.Adj u v ∧ D₂.Adj u v) ∨ (D₁.Adj v u ∧ D₂.Adj v u),
        fun _ _ ↦ propext or_comm⟩ e
    then 1 else -1

private lemma revSign_mul_agreeSign_aux {X : SimpleGraph V} {D₁ D₂ : Digraph V}
    (h₁ : D₁.IsOrientationOf X) (h₂ : D₂.IsOrientationOf X) {g : Equiv.Perm V}
    (hg : g • X = X) {u v : V} (h1uv : D₁.Adj u v) :
    revSign D₁ g s(u, v) * revSign D₂ g s(u, v) =
      agreeSign D₁ D₂ s(u, v) * agreeSign D₁ D₂ s(g u, g v) := by
  classical
  have h1n : ¬ D₁.Adj v u := h₁.isOriented.not_adj_symm h1uv
  have hXuv : X.Adj u v := h₁.adj_of_adj h1uv
  have hXguv : X.Adj (g u) (g v) := by
    rw [← hg, graph_perm_smul_adj_apply]
    exact hXuv
  have h2or : D₂.Adj u v ∨ D₂.Adj v u := h₂.adj_or_adj_of_adj hXuv
  have h1gor : D₁.Adj (g u) (g v) ∨ D₁.Adj (g v) (g u) := h₁.adj_or_adj_of_adj hXguv
  have h2gor : D₂.Adj (g u) (g v) ∨ D₂.Adj (g v) (g u) := h₂.adj_or_adj_of_adj hXguv
  simp only [revSign_apply, agreeSign, reversesEdge_mk, Sym2.lift_mk]
  rcases h2or with h2uv | h2vu <;>
    rcases h1gor with h1guv | h1gvu <;>
    rcases h2gor with h2guv | h2gvu
  · have := h₁.isOriented.not_adj_symm h1guv
    have := h₂.isOriented.not_adj_symm h2uv
    have := h₂.isOriented.not_adj_symm h2guv
    simp [*]
  · have := h₁.isOriented.not_adj_symm h1guv
    have := h₂.isOriented.not_adj_symm h2uv
    have := h₂.isOriented.not_adj_symm h2gvu
    simp [*]
  · have := h₁.isOriented.not_adj_symm h1gvu
    have := h₂.isOriented.not_adj_symm h2uv
    have := h₂.isOriented.not_adj_symm h2guv
    simp [*]
  · have := h₁.isOriented.not_adj_symm h1gvu
    have := h₂.isOriented.not_adj_symm h2uv
    have := h₂.isOriented.not_adj_symm h2gvu
    simp [*]
  · have := h₁.isOriented.not_adj_symm h1guv
    have := h₂.isOriented.not_adj_symm h2vu
    have := h₂.isOriented.not_adj_symm h2guv
    simp [*]
  · have := h₁.isOriented.not_adj_symm h1guv
    have := h₂.isOriented.not_adj_symm h2vu
    have := h₂.isOriented.not_adj_symm h2gvu
    simp [*]
  · have := h₁.isOriented.not_adj_symm h1gvu
    have := h₂.isOriented.not_adj_symm h2vu
    have := h₂.isOriented.not_adj_symm h2guv
    simp [*]
  · have := h₁.isOriented.not_adj_symm h1gvu
    have := h₂.isOriented.not_adj_symm h2vu
    have := h₂.isOriented.not_adj_symm h2gvu
    simp [*]

private lemma revSign_mul_revSign {X : SimpleGraph V} {D₁ D₂ : Digraph V}
    (h₁ : D₁.IsOrientationOf X) (h₂ : D₂.IsOrientationOf X) {g : Equiv.Perm V}
    (hg : g • X = X) (e : X.edgeSet) :
    revSign D₁ g e.1 * revSign D₂ g e.1 =
      agreeSign D₁ D₂ e.1 * agreeSign D₁ D₂ (e.1.map ⇑g) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hX : X.Adj u v := (X.mem_edgeSet).mp he
    rcases h₁.adj_or_adj_of_adj hX with huv | hvu
    · simpa [Sym2.map_mk] using revSign_mul_agreeSign_aux h₁ h₂ hg huv
    · change revSign D₁ g s(u, v) * revSign D₂ g s(u, v) =
        agreeSign D₁ D₂ s(u, v) * agreeSign D₁ D₂ (s(u, v).map ⇑g)
      rw [Sym2.eq_swap (a := u) (b := v), Sym2.map_mk]
      exact revSign_mul_agreeSign_aux h₁ h₂ hg hvu

/-- Bijection on `X.edgeSet` induced by a vertex permutation `g` satisfying `g • X = X`. -/
def graphEdgeSetEquiv (X : SimpleGraph V) (g : Equiv.Perm V) (hg : g • X = X) :
    X.edgeSet ≃ X.edgeSet where
  toFun e := ⟨e.1.map ⇑g, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [Sym2.map_mk, SimpleGraph.mem_edgeSet, ← hg, graph_perm_smul_adj_apply]
      exact (X.mem_edgeSet).mp he⟩
  invFun e := ⟨e.1.map ⇑g⁻¹, by
    have he : e.1 ∈ (g • X).edgeSet := hg.symm ▸ e.2
    exact (mem_edgeSet_perm_smul g X e.1).mp he⟩
  left_inv e := Subtype.ext (by simp [Sym2.map_map])
  right_inv e := Subtype.ext (by simp [Sym2.map_map])

/-- Applying `graphEdgeSetEquiv X g hg` maps the underlying edge by `Sym2.map ⇑g`. -/
@[scoped simp]
theorem graphEdgeSetEquiv_apply (X : SimpleGraph V) (g : Equiv.Perm V) (hg : g • X = X)
    (e : X.edgeSet) :
    (graphEdgeSetEquiv X g hg e).1 = e.1.map ⇑g := by
  rfl

/-- Product of `revSign D g e.1` over `e : X.edgeSet` equals `(-1 : ℤˣ) ^ reversedEdgeCount X D g`.
-/
theorem prod_revSign_eq_neg_one_pow [Finite V] (X : SimpleGraph V) (D : Digraph V)
    (g : Equiv.Perm V) [Fintype X.edgeSet] :
    ∏ e : X.edgeSet, revSign D g e.1 = (-1 : ℤˣ) ^ reversedEdgeCount X D g := by
  classical
  have hcongr :
      (∏ e : X.edgeSet, revSign D g e.1) =
        ∏ e : X.edgeSet, if ReversesEdge D g e.1 then (-1 : ℤˣ) else 1 := by
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    simp only [revSign_apply]
  rw [hcongr, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    reversedEdgeCount_eq_card_filter]

/-- **Andersson's orientation-independence theorem (unit sign form)**: for any two orientations
`D₁` and `D₂` of `X` and any vertex permutation `g` preserving `X`, the parity signs
`(-1 : ℤˣ) ^ reversedEdgeCount X D₁ g` and `(-1 : ℤˣ) ^ reversedEdgeCount X D₂ g` coincide. -/
theorem prod_revSign_eq_of_isOrientationOf [Finite V] {X : SimpleGraph V} {D₁ D₂ : Digraph V}
    (h₁ : D₁.IsOrientationOf X) (h₂ : D₂.IsOrientationOf X) {g : Equiv.Perm V}
    (hg : g • X = X) :
    (-1 : ℤˣ) ^ reversedEdgeCount X D₁ g = (-1 : ℤˣ) ^ reversedEdgeCount X D₂ g := by
  classical
  let _ : Fintype X.edgeSet := Fintype.ofFinite _
  rw [← prod_revSign_eq_neg_one_pow X D₁ g, ← prod_revSign_eq_neg_one_pow X D₂ g]
  have hprod :
      (∏ e : X.edgeSet, revSign D₁ g e.1) * (∏ e : X.edgeSet, revSign D₂ g e.1) =
        (∏ e : X.edgeSet, agreeSign D₁ D₂ e.1) *
          (∏ e : X.edgeSet, agreeSign D₁ D₂ (e.1.map ⇑g)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ ↦ revSign_mul_revSign h₁ h₂ hg e
  have heq :
      (∏ e : X.edgeSet, agreeSign D₁ D₂ (e.1.map ⇑g)) =
        ∏ e : X.edgeSet, agreeSign D₁ D₂ e.1 :=
    Fintype.prod_equiv (graphEdgeSetEquiv X g hg)
      (fun e ↦ agreeSign D₁ D₂ (e.1.map ⇑g)) (fun e ↦ agreeSign D₁ D₂ e.1) fun _ ↦ rfl
  rw [heq, units_sq_eq_one] at hprod
  calc
    ∏ e : X.edgeSet, revSign D₁ g e.1
        = (∏ e : X.edgeSet, revSign D₁ g e.1) *
            ((∏ e : X.edgeSet, revSign D₂ g e.1) * (∏ e : X.edgeSet, revSign D₂ g e.1)) := by
          rw [units_sq_eq_one, mul_one]
    _ = ((∏ e : X.edgeSet, revSign D₁ g e.1) * (∏ e : X.edgeSet, revSign D₂ g e.1)) *
          (∏ e : X.edgeSet, revSign D₂ g e.1) := by rw [mul_assoc]
    _ = ∏ e : X.edgeSet, revSign D₂ g e.1 := by rw [hprod, one_mul]

/-- **Andersson's orientation-independence theorem (parity form)**: for any two orientations
`D₁` and `D₂` of `X` and any vertex permutation `g` preserving `X`, `g` reverses an odd number of
edges with respect to `D₁` if and only if it reverses an odd number of edges with respect to `D₂`.
-/
theorem odd_reversedEdgeCount_iff_of_isOrientationOf [Finite V] {X : SimpleGraph V}
    {D₁ D₂ : Digraph V} (h₁ : D₁.IsOrientationOf X) (h₂ : D₂.IsOrientationOf X)
    {g : Equiv.Perm V} (hg : g • X = X) :
    Odd (reversedEdgeCount X D₁ g) ↔ Odd (reversedEdgeCount X D₂ g) := by
  rw [← units_neg_one_pow_eq_neg_one_iff, ← units_neg_one_pow_eq_neg_one_iff,
    prod_revSign_eq_of_isOrientationOf h₁ h₂ hg]

/-- Any graph automorphism `φ : X ≃g X` induces a permutation fixing `X` under the left
permutation action. -/
theorem perm_smul_eq_self_of_iso {X : SimpleGraph V} (φ : X ≃g X) : φ.toEquiv • X = X := by
  ext u v
  rw [graph_perm_smul_adj, Equiv.Perm.coe_inv]
  exact (φ.map_rel_iff (a := φ.symm u) (b := φ.symm v)).symm.trans
    (by simp only [RelIso.apply_symm_apply])

end Andersson

/-! ### 3. Odd Automorphisms, Odd Graphs, and Even Graphs -/

section OddAndEvenGraphs

variable {V : Type*}

/-- An automorphism `φ : X ≃g X` of a finite graph `X` is odd if there exists an orientation `D`
of `X` for which `φ` reverses an odd number of edges. -/
def IsOddAut [Finite V] (X : SimpleGraph V) (φ : X ≃g X) : Prop :=
  ∃ D : Digraph V, D.IsOrientationOf X ∧ Odd (reversedEdgeCount X D φ.toEquiv)

/-- Definitional unfolding of `IsOddAut`. -/
lemma isOddAut_def [Finite V] (X : SimpleGraph V) (φ : X ≃g X) :
    IsOddAut X φ = ∃ D : Digraph V, D.IsOrientationOf X ∧
      Odd (reversedEdgeCount X D φ.toEquiv) := by
  rfl

/-- Characterization of `IsOddAut`. -/
theorem isOddAut_iff [Finite V] {X : SimpleGraph V} {φ : X ≃g X} :
    IsOddAut X φ ↔
      ∃ D : Digraph V, D.IsOrientationOf X ∧ Odd (reversedEdgeCount X D φ.toEquiv) := by
  rfl

/-- An automorphism `φ : X ≃g X` is odd if and only if `φ` reverses an odd number of edges in
every orientation of `X`. -/
theorem isOddAut_iff_forall [Finite V] {X : SimpleGraph V} {φ : X ≃g X} :
    IsOddAut X φ ↔
      ∀ D : Digraph V, D.IsOrientationOf X → Odd (reversedEdgeCount X D φ.toEquiv) := by
  constructor
  · rintro ⟨D₀, hD₀, hodd⟩ D hD
    exact (odd_reversedEdgeCount_iff_of_isOrientationOf hD₀ hD
      (perm_smul_eq_self_of_iso φ)).mp hodd
  · intro h
    obtain ⟨D₀, hD₀⟩ := X.exists_isOrientationOf
    exact ⟨D₀, hD₀, h D₀ hD₀⟩

/-- For any fixed orientation `D` of `X`, `φ` is an odd automorphism if and only if `φ` reverses
an odd number of edges with respect to `D`. -/
theorem isOddAut_iff_of_isOrientationOf [Finite V] {X : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf X) (φ : X ≃g X) :
    IsOddAut X φ ↔ Odd (reversedEdgeCount X D φ.toEquiv) :=
  ⟨fun h ↦ isOddAut_iff_forall.mp h D hD, fun h ↦ ⟨D, hD, h⟩⟩

/-- A finite simple graph `X` is an odd graph if it admits at least one odd automorphism. -/
def IsOddGraph [Finite V] (X : SimpleGraph V) : Prop :=
  ∃ φ : X ≃g X, IsOddAut X φ

/-- A finite simple graph `X` is an even graph if it is not an odd graph (no automorphism reverses
an odd number of edges). -/
def IsEvenGraph [Finite V] (X : SimpleGraph V) : Prop :=
  ¬ IsOddGraph X

/-- Definitional unfolding of `IsOddGraph`. -/
lemma isOddGraph_def [Finite V] (X : SimpleGraph V) :
    IsOddGraph X = ∃ φ : X ≃g X, IsOddAut X φ := by
  rfl

/-- Characterization of `IsOddGraph`. -/
theorem isOddGraph_iff [Finite V] {X : SimpleGraph V} :
    IsOddGraph X ↔ ∃ φ : X ≃g X, IsOddAut X φ := by
  rfl

/-- Definitional unfolding of `IsEvenGraph`. -/
lemma isEvenGraph_def [Finite V] (X : SimpleGraph V) :
    IsEvenGraph X = ¬ IsOddGraph X := by
  rfl

/-- Characterization of `IsEvenGraph`. -/
theorem isEvenGraph_iff [Finite V] {X : SimpleGraph V} :
    IsEvenGraph X ↔ ¬ IsOddGraph X := by
  rfl

/-- Negation of `IsOddGraph` coincides with `IsEvenGraph`. -/
theorem not_isOddGraph_iff [Finite V] {X : SimpleGraph V} :
    ¬ IsOddGraph X ↔ IsEvenGraph X := by
  rfl

/-- Negation of `IsEvenGraph` coincides with `IsOddGraph`. -/
theorem not_isEvenGraph_iff [Finite V] {X : SimpleGraph V} :
    ¬ IsEvenGraph X ↔ IsOddGraph X :=
  not_not

private def pushOrientation {W : Type*} {X : SimpleGraph V} {Y : SimpleGraph W}
    (ψ : X ≃g Y) (D : Digraph V) : Digraph W where
  Adj u v := D.Adj (ψ.symm u) (ψ.symm v)

private lemma pushOrientation_isOrientationOf {W : Type*} {X : SimpleGraph V} {Y : SimpleGraph W}
    (ψ : X ≃g Y) {D : Digraph V} (hD : D.IsOrientationOf X) :
    (pushOrientation ψ D).IsOrientationOf Y := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  constructor
  · ext u v
    simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
    exact fun huv hvu ↦ hD.isOriented.not_adj_symm huv hvu
  · ext u v
    simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj]
    refine ⟨fun h ↦ ?_, fun huv ↦ ?_⟩
    · rcases h with huv | hvu
      · exact (ψ.symm.map_rel_iff).mp (hD.adj_of_adj huv)
      · exact ((ψ.symm.map_rel_iff).mp (hD.adj_of_adj hvu)).symm
    · exact hD.adj_or_adj_of_adj ((ψ.symm.map_rel_iff).mpr huv)

/-- Graph isomorphisms preserve and reflect oddness of conjugated automorphisms. -/
theorem iso_isOddAut_iff {W : Type*} [Finite V] [Finite W] {X : SimpleGraph V}
    {Y : SimpleGraph W} (ψ : X ≃g Y) (φ : X ≃g X) :
    IsOddAut Y ((ψ.symm.trans φ).trans ψ) ↔ IsOddAut X φ := by
  obtain ⟨D, hD⟩ := X.exists_isOrientationOf
  let D' := pushOrientation ψ D
  have hD' : D'.IsOrientationOf Y := pushOrientation_isOrientationOf ψ hD
  rw [isOddAut_iff_of_isOrientationOf hD φ, isOddAut_iff_of_isOrientationOf hD' _]
  have hcard :
      reversedEdgeCount Y D' ((ψ.symm.trans φ).trans ψ).toEquiv =
        reversedEdgeCount X D φ.toEquiv := by
    rw [reversedEdgeCount_def, reversedEdgeCount_def]
    refine Nat.card_congr ?_
    refine
      { toFun := fun e ↦ ⟨⟨e.1.1.map ⇑ψ.symm, ?_⟩, ?_⟩
        invFun := fun e ↦ ⟨⟨e.1.1.map ⇑ψ, ?_⟩, ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · rcases e with ⟨⟨e, he⟩, _⟩
      induction e using Sym2.ind with
      | _ u v => exact (X.mem_edgeSet).mpr ((ψ.symm.map_rel_iff).mpr ((Y.mem_edgeSet).mp he))
    · rcases e with ⟨⟨e, he⟩, hrev⟩
      induction e using Sym2.ind with
      | _ u v =>
        simpa [D', pushOrientation, RelIso.trans_apply] using hrev
    · rcases e with ⟨⟨e, he⟩, _⟩
      induction e using Sym2.ind with
      | _ u v => exact (Y.mem_edgeSet).mpr ((ψ.map_rel_iff).mpr ((X.mem_edgeSet).mp he))
    · rcases e with ⟨⟨e, he⟩, hrev⟩
      induction e using Sym2.ind with
      | _ u v =>
        simpa [D', pushOrientation, RelIso.trans_apply] using hrev
    · intro ⟨⟨e, he⟩, _⟩
      exact Subtype.ext (Subtype.ext (by simp [Sym2.map_map]))
    · intro ⟨⟨e, he⟩, _⟩
      exact Subtype.ext (Subtype.ext (by simp [Sym2.map_map]))
  rw [hcard]

/-- Graph isomorphisms preserve and reflect `IsOddGraph`. -/
theorem iso_isOddGraph_iff {W : Type*} [Finite V] [Finite W] {X : SimpleGraph V}
    {Y : SimpleGraph W} (ψ : X ≃g Y) :
    IsOddGraph X ↔ IsOddGraph Y := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨(ψ.symm.trans φ).trans ψ, (iso_isOddAut_iff ψ φ).mpr hφ⟩
  · rintro ⟨χ, hχ⟩
    refine ⟨(ψ.trans χ).trans ψ.symm, ?_⟩
    have hconj : (ψ.symm.trans ((ψ.trans χ).trans ψ.symm)).trans ψ = χ := by
      ext v
      simp [RelIso.trans_apply]
    rwa [← (iso_isOddAut_iff ψ ((ψ.trans χ).trans ψ.symm)), hconj]

/-- Graph isomorphisms preserve and reflect `IsEvenGraph`. -/
theorem iso_isEvenGraph_iff {W : Type*} [Finite V] [Finite W] {X : SimpleGraph V}
    {Y : SimpleGraph W} (ψ : X ≃g Y) :
    IsEvenGraph X ↔ IsEvenGraph Y :=
  not_congr (iso_isOddGraph_iff ψ)

/-- The left permutation action preserves and reflects `IsOddGraph`. -/
@[scoped simp]
theorem perm_smul_isOddGraph_iff [Finite V] (g : Equiv.Perm V) (X : SimpleGraph V) :
    IsOddGraph (g • X) ↔ IsOddGraph X :=
  (iso_isOddGraph_iff (graphPermSmulIso g X)).symm

/-- The left permutation action preserves and reflects `IsEvenGraph`. -/
@[scoped simp]
theorem perm_smul_isEvenGraph_iff [Finite V] (g : Equiv.Perm V) (X : SimpleGraph V) :
    IsEvenGraph (g • X) ↔ IsEvenGraph X :=
  (iso_isEvenGraph_iff (graphPermSmulIso g X)).symm

end OddAndEvenGraphs

/-! ### 4. Inversions and Linear-Order Bridge -/

section Inversions

variable {V : Type*}

/-- An unordered pair `{u, v}` is an inversion of a permutation `g : Equiv.Perm V` on a linearly
ordered vertex type `V` if `u < v` and `g v < g u` (or symmetrically `v < u` and `g u < g v`). -/
def IsInversion [LinearOrder V] (g : Equiv.Perm V) : Sym2 V → Prop :=
  Sym2.lift
    ⟨fun u v ↦ (u < v ∧ g v < g u) ∨ (v < u ∧ g u < g v),
      fun _ _ ↦ propext or_comm⟩

/-- Definitional unfolding of `IsInversion`. -/
lemma isInversion_def [LinearOrder V] (g : Equiv.Perm V) :
    IsInversion g =
      Sym2.lift
        ⟨fun u v ↦ (u < v ∧ g v < g u) ∨ (v < u ∧ g u < g v),
          fun _ _ ↦ propext or_comm⟩ := by
  rfl

/-- Evaluation of `IsInversion` on an unordered pair `s(u, v)`. -/
@[scoped simp, scoped grind =]
theorem isInversion_mk [LinearOrder V] (g : Equiv.Perm V) (u v : V) :
    IsInversion g s(u, v) ↔ (u < v ∧ g v < g u) ∨ (v < u ∧ g u < g v) := by
  rfl

/-- An unordered pair is an inversion of `g` if and only if `g` reverses its sense with respect to
the strict-order digraph `Digraph.ofLinearOrder l`. -/
theorem isInversion_iff_reversesEdge_ofLinearOrder [l : LinearOrder V]
    (g : Equiv.Perm V) (e : Sym2 V) :
    IsInversion g e ↔ ReversesEdge (Digraph.ofLinearOrder l) g e := by
  induction e using Sym2.ind with
  | _ u v => simp [Digraph.ofLinearOrder_adj]

/-- The number of edges of `X` that are inversions of `g` under a linear order on `V`. -/
noncomputable def inversionEdgeCount [Finite V] [LinearOrder V] (X : SimpleGraph V)
    (g : Equiv.Perm V) : ℕ :=
  @Fintype.card {e : X.edgeSet // IsInversion g e.1} (Fintype.ofFinite _)

/-- Definitional `Nat.card` characterization of `inversionEdgeCount`. -/
lemma inversionEdgeCount_def [Finite V] [LinearOrder V] (X : SimpleGraph V)
    (g : Equiv.Perm V) :
    inversionEdgeCount X g = Nat.card {e : X.edgeSet // IsInversion g e.1} := by
  let _ : Fintype {e : X.edgeSet // IsInversion g e.1} := Fintype.ofFinite _
  exact (Nat.card_eq_fintype_card (α := {e : X.edgeSet // IsInversion g e.1})).symm

/-- `inversionEdgeCount X g` equals `reversedEdgeCount X (Digraph.ofLinearOrder l) g`. -/
theorem inversionEdgeCount_eq_reversedEdgeCount_ofLinearOrder [Finite V] [l : LinearOrder V]
    (X : SimpleGraph V) (g : Equiv.Perm V) :
    inversionEdgeCount X g = reversedEdgeCount X (Digraph.ofLinearOrder l) g := by
  rw [inversionEdgeCount_def, reversedEdgeCount_def]
  exact Nat.card_congr
    (Equiv.subtypeEquivRight fun e ↦ isInversion_iff_reversesEdge_ofLinearOrder g e.1)

/-- Restricting the strict-order digraph `Digraph.ofLinearOrder l` to `X` yields an orientation
of `X`. -/
theorem isOrientationOf_ofLinearOrder_inf (l : LinearOrder V) (X : SimpleGraph V) :
    (Digraph.ofLinearOrder l ⊓ X.toDigraph).IsOrientationOf X := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  constructor
  · ext u v
    simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.ofLinearOrder_adj,
      SimpleGraph.toDigraph_adj, Digraph.bot_adj, iff_false, not_and]
    rintro ⟨huv, _⟩ hvu _
    exact @lt_asymm V l.toPreorder u v huv hvu
  · ext u v
    simp only [Digraph.sup_adj, Digraph.reverse_adj, Digraph.inf_adj, Digraph.ofLinearOrder_adj,
      SimpleGraph.toDigraph_adj]
    refine ⟨fun h ↦ h.elim (fun ⟨_, h⟩ ↦ h) (fun ⟨_, h⟩ ↦ h.symm), fun huv ↦ ?_⟩
    rcases @lt_or_gt_of_ne V l u v huv.ne with hlt | hgt
    · exact .inl ⟨hlt, huv⟩
    · exact .inr ⟨hgt, huv.symm⟩

/-- Over an orientation induced by a linear order `l` on `X`, the reversed edge count of a
permutation `g` fixing `X` equals its reversed edge count in `Digraph.ofLinearOrder l`. -/
theorem reversedEdgeCount_ofLinearOrder_inf [Finite V] (l : LinearOrder V)
    {X : SimpleGraph V} {g : Equiv.Perm V} (hg : g • X = X) :
    reversedEdgeCount X (Digraph.ofLinearOrder l ⊓ X.toDigraph) g =
      reversedEdgeCount X (Digraph.ofLinearOrder l) g := by
  rw [reversedEdgeCount_def, reversedEdgeCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun e ↦ ?_)
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : X.Adj u v := (X.mem_edgeSet).mp he
    have hvu : X.Adj v u := huv.symm
    have hguv : X.Adj (g u) (g v) := by rw [← hg, graph_perm_smul_adj_apply]; exact huv
    have hgvu : X.Adj (g v) (g u) := hguv.symm
    simp [reversesEdge_mk, Digraph.inf_adj, Digraph.ofLinearOrder_adj, SimpleGraph.toDigraph_adj,
      huv, hvu, hguv, hgvu]

/-- Over a linearly ordered finite vertex type `V`, an automorphism `φ : X ≃g X` is odd if and
only if it has an odd number of edge inversions. -/
theorem isOddAut_iff_odd_inversionEdgeCount [Finite V] [l : LinearOrder V]
    {X : SimpleGraph V} (φ : X ≃g X) :
    IsOddAut X φ ↔ Odd (inversionEdgeCount X φ.toEquiv) := by
  rw [isOddAut_iff_of_isOrientationOf (isOrientationOf_ofLinearOrder_inf l X) φ,
    reversedEdgeCount_ofLinearOrder_inf l (perm_smul_eq_self_of_iso φ),
    inversionEdgeCount_eq_reversedEdgeCount_ofLinearOrder]

/-- Stabilizer form of `isOddAut_iff_odd_inversionEdgeCount`: a stabilizer element
`g ∈ stabilizer (Perm V) X` induces an odd automorphism of `X` if and only if
`Odd (inversionEdgeCount X g.1)`. -/
theorem isOddAut_stabilizer_iff_odd_inversionEdgeCount [Finite V] [LinearOrder V]
    (X : SimpleGraph V) (g : MulAction.stabilizer (Equiv.Perm V) X) :
    IsOddAut X (stabilizerEquivGraphIso X g) ↔ Odd (inversionEdgeCount X g.1) := by
  rw [isOddAut_iff_odd_inversionEdgeCount, stabilizerEquivGraphIso_def]

end Inversions

end Papers.arxiv_2204_01947
