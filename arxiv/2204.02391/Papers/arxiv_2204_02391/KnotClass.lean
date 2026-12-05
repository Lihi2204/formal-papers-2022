module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dave Witte Morris,
   "Hamiltonicity after reversing the directed edges at a vertex of a Cartesian product",
   arXiv:2204.02391 (v1), https://arxiv.org/abs/2204.02391v1.
   Original paper copyright (c) 2022 Dave Witte Morris, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2204_02391.TorusDefs
import Mathlib.Tactic.Ring

/-!
# Travel Directions, Knot Classes, and Cycle-Cover Hamiltonicity (`arXiv:2204.02391v1`)

Develops vertex travel directions (`travelsRight`, `travelsUp`), step counts, knot classes
(`knotClass`), Curran–Witte's single-cycle gcd criterion
(`hasDirectedHamiltonCycle_iff_gcd_knotClass_eq_one`), and Gallian's theorem
(`not_hasDirectedHamiltonCycle_torus_of_coprime`). All decls live in `Papers.arxiv_2204_02391`.

## Source correspondence
- Def. 4.2 (`\label{TravelDefn}`, `HCPushedVertex.tex:506–508`): `travelsRight`, `travelsUp`,
  `travelRightCount`, `travelUpCount`, and cycle-cover travel dichotomy.
- Curran–Witte Prop. 4.12(a) (`\label{CycleIffGcd}`, `HCPushedVertex.tex:677–682`): `knotClass`,
  `dvd_cycleRightSteps`, `dvd_cycleUpSteps`, `gcd_knotClass_eq_one_of_isDirectedCycle`,
  `knotClass_eq_of_disjoint`, `hasDirectedHamiltonCycle_iff_gcd_knotClass_eq_one`.
- Gallian Thm. 28.1 (`HCPushedVertex.tex:174`): `not_hasDirectedHamiltonCycle_torus_of_coprime`.

## Formalization Notes
None.
-/

public section
open Finset Function

namespace Papers.arxiv_2204_02391

/-! ### Travel predicates and counts on induced subdigraphs of `torus m n` -/

private lemma swap_symm_val {m n : ℕ} {S : Set (Fin m × Fin n)} {T : Set (Fin n × Fin m)}
    (e : S ≃ T) (he : ∀ v : S, (e v).1 = v.1.swap) (w : T) : (e.symm w).1 = w.1.swap := by
  have h1 := he (e.symm w); rw [e.apply_symm_apply] at h1; rw [h1, Prod.swap_swap]

private lemma outDeg_adj_unique {V : Type*} [Fintype V] {H : Digraph V}
    (h1 : ∀ v, H.outDegree v = 1) {v w₁ w₂ : V} (hw₁ : H.Adj v w₁) (hw₂ : H.Adj v w₂) :
    w₁ = w₂ := by
  by_contra hne; classical
  have hcard : 2 ≤ H.outDegree v := (card_pair hne).symm.trans_le <| by
    rw [Digraph.outDegree_eq_card_filter]; exact card_le_card fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hw <;> simp_all
  rw [h1 v] at hcard; omega

private lemma inDeg_adj_unique {V : Type*} [Fintype V] {H : Digraph V}
    (h1 : ∀ v, H.inDegree v = 1) {u₁ u₂ w : V} (hu₁ : H.Adj u₁ w) (hu₂ : H.Adj u₂ w) :
    u₁ = u₂ :=
  outDeg_adj_unique (fun v ↦ (Digraph.outDegree_reverse H v).trans (h1 v)) hu₁ hu₂

section Travel
variable {m n : ℕ} [NeZero m] [NeZero n]
section TravelPreds
variable {S : Set (Fin m × Fin n)}

/-- Vertex `v` of `H : Digraph S` travels right (by `(1, 0)`). -/
def travelsRight (H : Digraph S) (v : S) : Prop :=
  ∃ hv : v.1 + (1, 0) ∈ S, H.Adj v ⟨v.1 + (1, 0), hv⟩
/-- Definitional unfolding of `travelsRight`. -/
lemma travelsRight_def (H : Digraph S) (v : S) :
    travelsRight H v = (∃ hv : v.1 + (1, 0) ∈ S, H.Adj v ⟨v.1 + (1, 0), hv⟩) := (rfl)
/-- Characterization of `travelsRight`. -/
@[simp, grind =] theorem travelsRight_iff (H : Digraph S) (v : S) :
    travelsRight H v ↔ ∃ hv : v.1 + (1, 0) ∈ S, H.Adj v ⟨v.1 + (1, 0), hv⟩ := .rfl

/-- Vertex `v` of `H : Digraph S` travels up (by `(0, 1)`). -/
def travelsUp (H : Digraph S) (v : S) : Prop :=
  ∃ hv : v.1 + (0, 1) ∈ S, H.Adj v ⟨v.1 + (0, 1), hv⟩
/-- Definitional unfolding of `travelsUp`. -/
lemma travelsUp_def (H : Digraph S) (v : S) :
    travelsUp H v = (∃ hv : v.1 + (0, 1) ∈ S, H.Adj v ⟨v.1 + (0, 1), hv⟩) := (rfl)
/-- Characterization of `travelsUp`. -/
@[simp, grind =] theorem travelsUp_iff (H : Digraph S) (v : S) :
    travelsUp H v ↔ ∃ hv : v.1 + (0, 1) ∈ S, H.Adj v ⟨v.1 + (0, 1), hv⟩ := .rfl

/-- If `v` travels right in `H`, then `v.1 + (1, 0) ∈ S`. -/
theorem travelsRight.mem {H : Digraph S} {v : S} (h : travelsRight H v) : v.1 + (1, 0) ∈ S := h.1
/-- If `v` travels right in `H`, then `H.Adj v ⟨v.1 + (1, 0), h.mem⟩`. -/
theorem travelsRight.adj {H : Digraph S} {v : S} (h : travelsRight H v) :
    H.Adj v ⟨v.1 + (1, 0), h.mem⟩ := h.2
/-- When `v.1 + (1, 0) ∈ S`, `travelsRight H v` holds iff `H.Adj v ⟨v.1 + (1, 0), hv⟩`. -/
theorem travelsRight_iff_adj {H : Digraph S} {v : S} (hv : v.1 + (1, 0) ∈ S) :
    travelsRight H v ↔ H.Adj v ⟨v.1 + (1, 0), hv⟩ := ⟨fun h ↦ h.adj, fun h ↦ ⟨hv, h⟩⟩

/-- If `v` travels up in `H`, then `v.1 + (0, 1) ∈ S`. -/
theorem travelsUp.mem {H : Digraph S} {v : S} (h : travelsUp H v) : v.1 + (0, 1) ∈ S := h.1
/-- If `v` travels up in `H`, then `H.Adj v ⟨v.1 + (0, 1), h.mem⟩`. -/
theorem travelsUp.adj {H : Digraph S} {v : S} (h : travelsUp H v) :
    H.Adj v ⟨v.1 + (0, 1), h.mem⟩ := h.2
/-- When `v.1 + (0, 1) ∈ S`, `travelsUp H v` holds iff `H.Adj v ⟨v.1 + (0, 1), hv⟩`. -/
theorem travelsUp_iff_adj {H : Digraph S} {v : S} (hv : v.1 + (0, 1) ∈ S) :
    travelsUp H v ↔ H.Adj v ⟨v.1 + (0, 1), hv⟩ := ⟨fun h ↦ h.adj, fun h ↦ ⟨hv, h⟩⟩

/-- Decidability of `travelsRight H`. -/
instance instDecidablePredTravelsRight [DecidablePred (· ∈ S)] (H : Digraph S)
    [DecidableRel H.Adj] : DecidablePred (travelsRight H) := fun v ↦
  if hv : v.1 + (1, 0) ∈ S then decidable_of_iff _ (travelsRight_iff_adj hv).symm
  else isFalse fun h ↦ hv h.mem
/-- Decidability of `travelsUp H`. -/
instance instDecidablePredTravelsUp [DecidablePred (· ∈ S)] (H : Digraph S)
    [DecidableRel H.Adj] : DecidablePred (travelsUp H) := fun v ↦
  if hv : v.1 + (0, 1) ∈ S then decidable_of_iff _ (travelsUp_iff_adj hv).symm
  else isFalse fun h ↦ hv h.mem

/-- The number of vertices of `H : Digraph S` that travel right. -/
noncomputable def travelRightCount [Fintype S] (H : Digraph S) : ℕ := by
  classical exact #{v : S | travelsRight H v}
/-- Definitional `Set.ncard` characterization of `travelRightCount`. -/
lemma travelRightCount_def [Fintype S] (H : Digraph S) :
    travelRightCount H = ({v : S | travelsRight H v} : Set S).ncard := by
  classical rw [travelRightCount, ← Set.ncard_coe_finset]; congr 1; ext; simp
/-- Under a decidable `travelsRight H` predicate, `travelRightCount H` is the filter count. -/
theorem travelRightCount_eq_card_filter [Fintype S] (H : Digraph S)
    [DecidablePred (travelsRight H)] : travelRightCount H = #{v : S | travelsRight H v} := by
  rw [travelRightCount]; congr

/-- The number of vertices of `H : Digraph S` that travel up. -/
noncomputable def travelUpCount [Fintype S] (H : Digraph S) : ℕ := by
  classical exact #{v : S | travelsUp H v}
/-- Definitional `Set.ncard` characterization of `travelUpCount`. -/
lemma travelUpCount_def [Fintype S] (H : Digraph S) :
    travelUpCount H = ({v : S | travelsUp H v} : Set S).ncard := by
  classical rw [travelUpCount, ← Set.ncard_coe_finset]; congr 1; ext; simp
/-- Under a decidable `travelsUp H` predicate, `travelUpCount H` is the filter count. -/
theorem travelUpCount_eq_card_filter [Fintype S] (H : Digraph S)
    [DecidablePred (travelsUp H)] : travelUpCount H = #{v : S | travelsUp H v} := by
  rw [travelUpCount]; congr

/-- In a cycle cover `H` of `(torus m n).induce S` (`2 ≤ m`), no vertex travels right and up. -/
theorem not_travelsRight_and_travelsUp (hm : 2 ≤ m) {H : Digraph S}
    (hH : ((torus m n).induce S).IsVertexDisjointCycleCover H) (v : S) :
    ¬ (travelsRight H v ∧ travelsUp H v) := by
  have : Fintype S := Fintype.ofFinite S; rintro ⟨hR, hU⟩
  exact add_right_ne_add_up hm v.1
    (congrArg Subtype.val (outDeg_adj_unique hH.outDegree_eq_one hR.adj hU.adj))

/-- Every vertex in a cycle cover `H` of `(torus m n).induce S` (`2 ≤ m`) travels either
exclusively right or exclusively up. -/
theorem travelsRight_or_travelsUp (hm : 2 ≤ m) {H : Digraph S}
    (hH : ((torus m n).induce S).IsVertexDisjointCycleCover H) (v : S) :
    (travelsRight H v ∧ ¬ travelsUp H v) ∨ (travelsUp H v ∧ ¬ travelsRight H v) := by
  have : Fintype S := Fintype.ofFinite S
  obtain ⟨w, hw⟩ := Digraph.outDegree_pos_iff.mp (by rw [hH.outDegree_eq_one v]; decide)
  rcases (torus_adj_iff_add v.1 w.1).mp (Digraph.induce_adj.mp (hH.le hw)) with hR | hU
  · have hvR : travelsRight H v :=
      ⟨hR ▸ w.2, (Subtype.ext hR.symm : (⟨v.1 + (1, 0), hR ▸ w.2⟩ : S) = w).symm ▸ hw⟩
    exact .inl ⟨hvR, fun hvU ↦ not_travelsRight_and_travelsUp hm hH v ⟨hvR, hvU⟩⟩
  · have hvU : travelsUp H v :=
      ⟨hU ▸ w.2, (Subtype.ext hU.symm : (⟨v.1 + (0, 1), hU ▸ w.2⟩ : S) = w).symm ▸ hw⟩
    exact .inr ⟨hvU, fun hvR ↦ not_travelsRight_and_travelsUp hm hH v ⟨hvR, hvU⟩⟩

/-- In a cycle cover of `(torus m n).induce S` (`2 ≤ m`), `travelsUp H v ↔ ¬ travelsRight H v`. -/
theorem travelsUp_iff_not_travelsRight (hm : 2 ≤ m) {H : Digraph S}
    (hH : ((torus m n).induce S).IsVertexDisjointCycleCover H) (v : S) :
    travelsUp H v ↔ ¬ travelsRight H v :=
  (travelsRight_or_travelsUp hm hH v).elim
    (fun h ↦ iff_of_false h.2 (not_not.mpr h.1)) (fun h ↦ iff_of_true h.1 h.2)

/-- In a cycle cover of `(torus m n).induce S` (`2 ≤ m`), `travelsRight H v ↔ ¬ travelsUp H v`. -/
theorem travelsRight_iff_not_travelsUp (hm : 2 ≤ m) {H : Digraph S}
    (hH : ((torus m n).induce S).IsVertexDisjointCycleCover H) (v : S) :
    travelsRight H v ↔ ¬ travelsUp H v := by rw [travelsUp_iff_not_travelsRight hm hH v, not_not]

/-- In a cycle cover of `(torus m n).induce S` (`2 ≤ m`), the right- and up-traveling vertex
counts sum to `Fintype.card S`. -/
theorem travelRightCount_add_travelUpCount (hm : 2 ≤ m) [Fintype S] {H : Digraph S}
    (hH : ((torus m n).induce S).IsVertexDisjointCycleCover H) :
    travelRightCount H + travelUpCount H = Fintype.card S := by
  classical
  rw [travelRightCount_eq_card_filter, travelUpCount_eq_card_filter,
    show univ.filter (travelsUp H) = univ.filter (fun v ↦ ¬ travelsRight H v) from
      filter_congr fun v _ ↦ travelsUp_iff_not_travelsRight hm hH v]
  exact card_filter_add_card_filter_not (travelsRight H)
end TravelPreds

/-- Transport of `travelsRight` across an equivalence `e : S ≃ T` swapping coordinates. -/
theorem travelsRight_swap_iff {S : Set (Fin m × Fin n)} {T : Set (Fin n × Fin m)} (e : S ≃ T)
    (he : ∀ v : S, (e v).1 = v.1.swap) {H : Digraph S} {H' : Digraph T}
    (hH : ∀ u v : S, H.Adj u v ↔ H'.Adj (e u) (e v)) (v : S) :
    travelsRight H' (e v) ↔ travelsUp H v := by
  have hsw : (e v).1 + (1, 0) = (v.1 + (0, 1)).swap := by rw [he v]; ext <;> simp
  have hmem (hv : v.1 + (0, 1) ∈ S) (hv' : (e v).1 + (1, 0) ∈ T) :
      e ⟨v.1 + (0, 1), hv⟩ = ⟨(e v).1 + (1, 0), hv'⟩ := Subtype.ext ((he _).trans hsw.symm)
  exact ⟨fun ⟨hv', hadj'⟩ ↦ by
      have hv : v.1 + (0, 1) ∈ S := by
        simpa [swap_symm_val e he, hsw] using (e.symm ⟨(e v).1 + (1, 0), hv'⟩).2
      exact ⟨hv, (hH _ _).mpr (hmem hv hv' ▸ hadj')⟩,
    fun ⟨hv, hadj⟩ ↦ ⟨hsw ▸ he ⟨v.1 + (0, 1), hv⟩ ▸ (e _).2,
      hmem hv (hsw ▸ he ⟨v.1 + (0, 1), hv⟩ ▸ (e _).2) ▸ (hH _ _).mp hadj⟩⟩

/-- Transport of `travelsUp` across an equivalence `e : S ≃ T` swapping coordinates. -/
theorem travelsUp_swap_iff {S : Set (Fin m × Fin n)} {T : Set (Fin n × Fin m)} (e : S ≃ T)
    (he : ∀ v : S, (e v).1 = v.1.swap) {H : Digraph S} {H' : Digraph T}
    (hH : ∀ u v : S, H.Adj u v ↔ H'.Adj (e u) (e v)) (v : S) :
    travelsUp H' (e v) ↔ travelsRight H v := by
  simpa using (travelsRight_swap_iff e.symm (swap_symm_val e he)
    (fun x y ↦ by simpa using (hH (e.symm x) (e.symm y)).symm) (e v)).symm

/-- Swapping coordinates along `e : S ≃ T` turns `travelUpCount H` into `travelRightCount H'`. -/
theorem travelRightCount_swap {S : Set (Fin m × Fin n)} {T : Set (Fin n × Fin m)} [Fintype S]
    [Fintype T] (e : S ≃ T) (he : ∀ v : S, (e v).1 = v.1.swap) {H : Digraph S}
    {H' : Digraph T} (hH : ∀ u v : S, H.Adj u v ↔ H'.Adj (e u) (e v)) :
    travelRightCount H' = travelUpCount H := by
  classical
  rw [travelRightCount_eq_card_filter, travelUpCount_eq_card_filter]
  refine card_bij (fun w _ ↦ e.symm w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ e.symm.injective h)
    fun v hv ↦ ⟨e v, mem_filter.mpr ⟨mem_univ _,
      (travelsRight_swap_iff e he hH v).mpr (mem_filter.mp hv).2⟩, e.symm_apply_apply v⟩
  simp only [mem_filter, mem_univ, true_and] at hw ⊢
  rwa [← travelsRight_swap_iff e he hH (e.symm w), e.apply_symm_apply]

/-- Swapping coordinates along `e : S ≃ T` turns `travelRightCount H` into `travelUpCount H'`. -/
theorem travelUpCount_swap {S : Set (Fin m × Fin n)} {T : Set (Fin n × Fin m)} [Fintype S]
    [Fintype T] (e : S ≃ T) (he : ∀ v : S, (e v).1 = v.1.swap) {H : Digraph S}
    {H' : Digraph T} (hH : ∀ u v : S, H.Adj u v ↔ H'.Adj (e u) (e v)) :
    travelUpCount H' = travelRightCount H :=
  (travelRightCount_swap e.symm (swap_symm_val e he)
    (fun x y ↦ by simpa using (hH (e.symm x) (e.symm y)).symm)).symm
end Travel

section TravelComm
variable {m n a b : ℕ} [NeZero m] [NeZero n]
  {H : Digraph ↥((rectSet m n a b)ᶜ)} {H' : Digraph ↥((rectSet n m b a)ᶜ)}

/-- `puncturedTorusCommIso` sends up-traveling vertices to right-traveling vertices. -/
theorem travelsRight_puncturedTorusCommIso_iff (hH : ∀ u v, H.Adj u v ↔
    H'.Adj (puncturedTorusCommIso m n a b u) (puncturedTorusCommIso m n a b v))
    (v : ↥((rectSet m n a b)ᶜ)) :
    travelsRight H' (puncturedTorusCommIso m n a b v) ↔ travelsUp H v :=
  travelsRight_swap_iff _ (puncturedTorusCommIso_apply_val m n a b) hH v

/-- `puncturedTorusCommIso` sends right-traveling vertices to up-traveling vertices. -/
theorem travelsUp_puncturedTorusCommIso_iff (hH : ∀ u v, H.Adj u v ↔
    H'.Adj (puncturedTorusCommIso m n a b u) (puncturedTorusCommIso m n a b v))
    (v : ↥((rectSet m n a b)ᶜ)) :
    travelsUp H' (puncturedTorusCommIso m n a b v) ↔ travelsRight H v :=
  travelsUp_swap_iff _ (puncturedTorusCommIso_apply_val m n a b) hH v

/-- `puncturedTorusCommIso` swaps `travelRightCount` and `travelUpCount`. -/
theorem travelRightCount_puncturedTorusCommIso (hH : ∀ u v, H.Adj u v ↔
    H'.Adj (puncturedTorusCommIso m n a b u) (puncturedTorusCommIso m n a b v)) :
    travelRightCount H' = travelUpCount H :=
  travelRightCount_swap _ (puncturedTorusCommIso_apply_val m n a b) hH

/-- `puncturedTorusCommIso` swaps `travelUpCount` and `travelRightCount`. -/
theorem travelUpCount_puncturedTorusCommIso (hH : ∀ u v, H.Adj u v ↔
    H'.Adj (puncturedTorusCommIso m n a b u) (puncturedTorusCommIso m n a b v)) :
    travelUpCount H' = travelRightCount H :=
  travelUpCount_swap _ (puncturedTorusCommIso_apply_val m n a b) hH
end TravelComm

/-! ### Cycle steps, knot classes, and universal-cover anti-diagonal theory -/

/-- Every directed cycle in `torus m n` (`2 ≤ m, 2 ≤ n`) has length at least `2`. -/
theorem two_le_length_of_isDirectedCycle_torus {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {C : List (Fin m × Fin n)} (hC : (torus m n).IsDirectedCycle C) : 2 ≤ C.length :=
  hC.two_le_length_of_isLoopless (isLoopless_torus hm hn)

private lemma emod_toNat_lt {k : ℕ} (hk : 0 < k) (t : ℤ) : (t % (k : ℤ)).toNat < k := by
  have hL : (0 : ℤ) < k := Int.natCast_pos.mpr hk
  have := Int.emod_lt_of_pos t hL; have := Int.emod_nonneg t hL.ne'; omega

private lemma sum_zsmul_right {ι G : Type*} [AddCommGroup G] (s : Finset ι) (f : ι → ℤ) (x : G) :
    (∑ i ∈ s, f i) • x = ∑ i ∈ s, f i • x := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, add_zsmul, ih, sum_insert ha]

private lemma isDirectedCycle_adj_mod {V : Type*} {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) (i : ℕ) :
    D.Adj (C[i % C.length]'(Nat.mod_lt _ hC.isDirectedPath.length_pos))
      (C[(i + 1) % C.length]'(Nat.mod_lt _ hC.isDirectedPath.length_pos)) := by
  have hpos := hC.isDirectedPath.length_pos
  have hmod : (i + 1) % C.length = (i % C.length + 1) % C.length := (Nat.mod_add_mod ..).symm
  by_cases hlt : i % C.length + 1 < C.length
  · simpa [hmod.trans (Nat.mod_eq_of_lt hlt)] using
      List.isChain_iff_getElem.mp hC.isChain (i % C.length) hlt
  · have hlast : i % C.length = C.length - 1 := by have := Nat.mod_lt i hpos; omega
    simpa [hlast, hmod, Nat.sub_add_cancel hpos, ← List.getLast_eq_getElem hC.ne_nil,
      ← List.head_eq_getElem_zero hC.ne_nil] using hC.adj_getLast_head

private lemma abs_sub_le_one_of_steps {a₀ a₁ b₀ b₁ : ℤ}
    (ha : a₁ - a₀ = 0 ∨ a₁ - a₀ = 1) (hb : b₁ - b₀ = 0 ∨ b₁ - b₀ = 1) :
    |(a₁ - b₁) - (a₀ - b₀)| ≤ 1 := by
  rw [show (a₁ - b₁) - (a₀ - b₀) = (a₁ - a₀) - (b₁ - b₀) by ring]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> decide

private def baseSum {m n : ℕ} {C : List (Fin m × Fin n)} (hpos : 0 < C.length) : ℤ :=
  ((C[0]'hpos).1.val : ℤ) + ((C[0]'hpos).2.val : ℤ)

private lemma mul_nat_zsmul_one_eq_zero {k : ℕ} [NeZero k] (a : ℕ) :
    ((k * a : ℕ) : ℤ) • (1 : Fin k) = 0 :=
  ((zsmul_one_eq_iff _ 0).mpr (Int.modEq_zero_iff_dvd.mpr ⟨(a : ℤ), by push_cast; rfl⟩)).trans
    (zero_zsmul 1)

/-- Discrete Intermediate Value Theorem on `ℤ`: a function with unit-bounded steps that never
vanishes maintains a constant strict sign everywhere. -/
theorem discrete_ivt_int {f : ℤ → ℤ} (hstep : ∀ s : ℤ, |f (s + 1) - f s| ≤ 1)
    (hne : ∀ s : ℤ, f s ≠ 0) : (∀ s : ℤ, 0 < f s) ∨ (∀ s : ℤ, f s < 0) := by
  have h1 (s : ℤ) : 0 < f s ↔ 0 < f (s + 1) := by
    have := abs_le.mp (hstep s); have := hne s; have := hne (s + 1); omega
  have hnat (s : ℤ) (k : ℕ) : 0 < f s ↔ 0 < f (s + k) := by
    induction k with | zero => simp | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]; exact ih.trans (h1 _)
  have hall (s : ℤ) : 0 < f s ↔ 0 < f 0 := by
    by_cases hs : 0 ≤ s
    · lift s to ℕ using hs; simpa using (hnat 0 s).symm
    · exact (hnat s (-s).toNat).trans (by rw [show s + ((-s).toNat : ℤ) = 0 by omega])
  exact (lt_or_gt_of_ne (hne 0)).elim
    (fun _ ↦ .inr fun s ↦ by have := (hall s).mp; have := hne s; omega)
    (fun hp ↦ .inl fun s ↦ (hall s).mpr hp)

section UniversalCover
variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Step vector in `ℤ × ℤ` along index `i` of a cycle `C` in `torus m n`. -/
def stepVec (C : List (Fin m × Fin n)) (i : ℕ) : ℤ × ℤ :=
  if h : 0 < C.length then
    if C[(i + 1) % C.length]'(Nat.mod_lt _ h) = C[i % C.length]'(Nat.mod_lt _ h) + (1, 0)
    then (1, 0) else (0, 1)
  else (0, 0)
/-- Definitional unfolding of `stepVec`. -/
lemma stepVec_def (C : List (Fin m × Fin n)) (i : ℕ) : stepVec C i =
    if h : 0 < C.length then
      if C[(i + 1) % C.length]'(Nat.mod_lt _ h) = C[i % C.length]'(Nat.mod_lt _ h) + (1, 0)
      then (1, 0) else (0, 1)
    else (0, 0) := (rfl)

/-- Every step vector along a directed cycle in `torus m n` is either `(1, 0)` or `(0, 1)`. -/
theorem stepVec_eq_right_or_up {C : List (Fin m × Fin n)} (hC : (torus m n).IsDirectedCycle C)
    (i : ℕ) : stepVec C i = (1, 0) ∨ stepVec C i = (0, 1) := by
  simp only [stepVec, hC.isDirectedPath.length_pos, ↓reduceDIte]; split_ifs <;> simp

private lemma stepVec_nonneg (C : List (Fin m × Fin n)) (i : ℕ) :
    0 ≤ (stepVec C i).1 ∧ 0 ≤ (stepVec C i).2 := by simp only [stepVec]; split_ifs <;> omega

private lemma stepVec_smul {C : List (Fin m × Fin n)} (hC : (torus m n).IsDirectedCycle C)
    (i : ℕ) :
    (stepVec C i).1 • (1 : Fin m) =
      (C[(i + 1) % C.length]'(Nat.mod_lt _ hC.isDirectedPath.length_pos)).1 -
        (C[i % C.length]'(Nat.mod_lt _ hC.isDirectedPath.length_pos)).1 ∧
    (stepVec C i).2 • (1 : Fin n) =
      (C[(i + 1) % C.length]'(Nat.mod_lt _ hC.isDirectedPath.length_pos)).2 -
        (C[i % C.length]'(Nat.mod_lt _ hC.isDirectedPath.length_pos)).2 := by
  have hadj := (torus_adj_iff_add _ _).mp (isDirectedCycle_adj_mod hC i)
  simp only [stepVec, hC.isDirectedPath.length_pos, ↓reduceDIte]
  split_ifs with hR
  · rcases Prod.ext_iff.mp hR with ⟨h1, h2⟩; simp [h1, h2]
  · rcases Prod.ext_iff.mp (hadj.resolve_left hR) with ⟨h1, h2⟩; simp [h1, h2]

/-- Total number of `(1, 0)`-steps along a cycle `C` in `torus m n`. -/
def cycleRightSteps (C : List (Fin m × Fin n)) : ℕ :=
  ∑ i ∈ range C.length, (stepVec C i).1.toNat
/-- Definitional unfolding of `cycleRightSteps`. -/
lemma cycleRightSteps_def (C : List (Fin m × Fin n)) :
    cycleRightSteps C = ∑ i ∈ range C.length, (stepVec C i).1.toNat := (rfl)

/-- Total number of `(0, 1)`-steps along a cycle `C` in `torus m n`. -/
def cycleUpSteps (C : List (Fin m × Fin n)) : ℕ :=
  ∑ i ∈ range C.length, (stepVec C i).2.toNat
/-- Definitional unfolding of `cycleUpSteps`. -/
lemma cycleUpSteps_def (C : List (Fin m × Fin n)) :
    cycleUpSteps C = ∑ i ∈ range C.length, (stepVec C i).2.toNat := (rfl)

/-- Integer sum identity for `cycleRightSteps`. -/
theorem natCast_cycleRightSteps (C : List (Fin m × Fin n)) :
    (cycleRightSteps C : ℤ) = ∑ i ∈ range C.length, (stepVec C i).1 := by
  rw [cycleRightSteps_def, Nat.cast_sum]; exact sum_congr rfl fun i _ ↦
    Int.toNat_of_nonneg (stepVec_nonneg C i).1

/-- Integer sum identity for `cycleUpSteps`. -/
theorem natCast_cycleUpSteps (C : List (Fin m × Fin n)) :
    (cycleUpSteps C : ℤ) = ∑ i ∈ range C.length, (stepVec C i).2 := by
  rw [cycleUpSteps_def, Nat.cast_sum]; exact sum_congr rfl fun i _ ↦
    Int.toNat_of_nonneg (stepVec_nonneg C i).2

/-- For any directed cycle `C` in `torus m n`, `cycleRightSteps C + cycleUpSteps C = C.length`. -/
theorem cycleRightSteps_add_cycleUpSteps {C : List (Fin m × Fin n)}
    (hC : (torus m n).IsDirectedCycle C) : cycleRightSteps C + cycleUpSteps C = C.length := by
  zify; rw [natCast_cycleRightSteps, natCast_cycleUpSteps, ← sum_add_distrib]
  refine (sum_congr rfl fun i _ ↦ show (stepVec C i).1 + (stepVec C i).2 = 1 from by
    rcases stepVec_eq_right_or_up hC i with h | h <;> simp [h]).trans (by simp)

/-- The number of `(1, 0)`-steps along a directed cycle in `torus m n` is divisible by `m`. -/
theorem dvd_cycleRightSteps {C : List (Fin m × Fin n)} (hC : (torus m n).IsDirectedCycle C) :
    m ∣ cycleRightSteps C := by
  let f : ℕ → Fin m := fun i ↦ (C[i % C.length]'(Nat.mod_lt _ hC.isDirectedPath.length_pos)).1
  have hsmul : (cycleRightSteps C : ℤ) • (1 : Fin m) = (0 : ℤ) • (1 : Fin m) := by
    rw [natCast_cycleRightSteps, sum_zsmul_right,
      sum_congr rfl fun i _ ↦ (stepVec_smul hC i).1, sum_range_sub f C.length]; simp [f]
  exact Int.natCast_dvd_natCast.mp (by simpa using ((zsmul_one_eq_iff _ _).mp hsmul).symm.dvd)

/-- The number of `(0, 1)`-steps along a directed cycle in `torus m n` is divisible by `n`. -/
theorem dvd_cycleUpSteps {C : List (Fin m × Fin n)} (hC : (torus m n).IsDirectedCycle C) :
    n ∣ cycleUpSteps C := by
  let g : ℕ → Fin n := fun i ↦ (C[i % C.length]'(Nat.mod_lt _ hC.isDirectedPath.length_pos)).2
  have hsmul : (cycleUpSteps C : ℤ) • (1 : Fin n) = (0 : ℤ) • (1 : Fin n) := by
    rw [natCast_cycleUpSteps, sum_zsmul_right,
      sum_congr rfl fun i _ ↦ (stepVec_smul hC i).2, sum_range_sub g C.length]; simp [g]
  exact Int.natCast_dvd_natCast.mp (by simpa using ((zsmul_one_eq_iff _ _).mp hsmul).symm.dvd)

/-- Non-recursive universal-cover staircase lift `ℤ → ℤ × ℤ` of a cycle `C` in `torus m n`. -/
def staircase (C : List (Fin m × Fin n)) (t : ℤ) : ℤ × ℤ :=
  if h : 0 < C.length then
    (((C[0]'h).1.val : ℤ), ((C[0]'h).2.val : ℤ)) +
      (t / (C.length : ℤ)) • ((cycleRightSteps C : ℤ), (cycleUpSteps C : ℤ)) +
      ∑ i ∈ range (t % (C.length : ℤ)).toNat, stepVec C i
  else (0, 0)
/-- Definitional unfolding of `staircase`. -/
lemma staircase_def (C : List (Fin m × Fin n)) (t : ℤ) : staircase C t =
    if h : 0 < C.length then
      (((C[0]'h).1.val : ℤ), ((C[0]'h).2.val : ℤ)) +
        (t / (C.length : ℤ)) • ((cycleRightSteps C : ℤ), (cycleUpSteps C : ℤ)) +
        ∑ i ∈ range (t % (C.length : ℤ)).toNat, stepVec C i
    else (0, 0) := (rfl)

/-- Anti-diagonal re-indexing `s ↦ (staircase C (s - x₀ - y₀)).1` of the staircase of `C`. -/
def antiDiagX (C : List (Fin m × Fin n)) (s : ℤ) : ℤ :=
  if h : 0 < C.length then
    (staircase C (s - (((C[0]'h).1.val : ℤ) + ((C[0]'h).2.val : ℤ)))).1
  else 0
/-- Definitional unfolding of `antiDiagX`. -/
lemma antiDiagX_def (C : List (Fin m × Fin n)) (s : ℤ) : antiDiagX C s =
    if h : 0 < C.length then
      (staircase C (s - (((C[0]'h).1.val : ℤ) + ((C[0]'h).2.val : ℤ)))).1
    else 0 := (rfl)

private lemma antiDiagX_eq_staircase {C : List (Fin m × Fin n)}
    (hC : (torus m n).IsDirectedCycle C) (s : ℤ) :
    antiDiagX C s = (staircase C (s - baseSum hC.isDirectedPath.length_pos)).1 := by
  simp [antiDiagX_def, hC.isDirectedPath.length_pos, baseSum]

private lemma staircase_add_mul_length {C : List (Fin m × Fin n)}
    (hC : (torus m n).IsDirectedCycle C) (t k : ℤ) :
    staircase C (t + k * (C.length : ℤ)) =
      staircase C t + (k * (cycleRightSteps C : ℤ), k * (cycleUpSteps C : ℤ)) := by
  simp only [staircase_def, hC.isDirectedPath.length_pos, ↓reduceDIte, Int.add_mul_ediv_right _ _
    (Int.ofNat_ne_zero.mpr hC.isDirectedPath.length_pos.ne'), Int.add_mul_emod_self_right, add_smul]
  ext <;> simp <;> ring

private lemma staircase_succ {C : List (Fin m × Fin n)} (hC : (torus m n).IsDirectedCycle C)
    (t : ℤ) : staircase C (t + 1) = staircase C t + stepVec C (t % (C.length : ℤ)).toNat := by
  have hpos := hC.isDirectedPath.length_pos; have hLpos : (0 : ℤ) < C.length := by positivity
  set r := (t % (C.length : ℤ)).toNat; have hlt := emod_toNat_lt hpos t
  have hr : (r : ℤ) = t % C.length := Int.toNat_of_nonneg (Int.emod_nonneg t hLpos.ne')
  have hdiv := Int.ediv_mul_add_emod t C.length; simp only [staircase_def, hpos, ↓reduceDIte]
  by_cases hlast : r + 1 < C.length
  · rw [show t + 1 = ((r + 1 : ℕ) : ℤ) + (t / C.length) * C.length by push_cast; omega,
      Int.add_mul_ediv_right _ _ hLpos.ne', Int.ediv_eq_zero_of_lt (by positivity) (by omega),
      zero_add, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by omega),
      Int.toNat_natCast, sum_range_succ]; ext <;> simp <;> ring
  · have hsum : (∑ i ∈ range r, stepVec C i) + stepVec C r =
        ((cycleRightSteps C : ℤ), (cycleUpSteps C : ℤ)) := by
      rw [← sum_range_succ, show r + 1 = C.length by omega]
      ext <;> simp [Prod.fst_sum, Prod.snd_sum, natCast_cycleRightSteps, natCast_cycleUpSteps]
    rw [show t + 1 = (t / C.length + 1) * C.length by
        linarith [show (r : ℤ) + 1 = C.length by omega],
      Int.mul_ediv_cancel _ hLpos.ne', Int.mul_emod_left]
    simp only [Int.toNat_zero, range_zero, sum_empty, add_zero, add_smul, one_smul, ← hsum]
    ext <;> simp <;> ring

private lemma staircase_fst_add_snd {C : List (Fin m × Fin n)}
    (hC : (torus m n).IsDirectedCycle C) (t : ℤ) :
    (staircase C t).1 + (staircase C t).2 = baseSum hC.isDirectedPath.length_pos + t := by
  have hLpos : (0 : ℤ) < C.length := Int.natCast_pos.mpr hC.isDirectedPath.length_pos
  set r := (t % (C.length : ℤ)).toNat
  have hsum : (∑ i ∈ range r, (stepVec C i).1) + ∑ i ∈ range r, (stepVec C i).2 = (r : ℤ) := by
    rw [← sum_add_distrib]
    exact (sum_congr rfl fun i _ ↦ show (stepVec C i).1 + (stepVec C i).2 = 1 from by
      rcases stepVec_eq_right_or_up hC i with h | h <;> simp [h]).trans (by simp)
  have hRU : (cycleRightSteps C : ℤ) + cycleUpSteps C = C.length := by
    exact_mod_cast cycleRightSteps_add_cycleUpSteps hC
  have hmul : (t / C.length) * cycleRightSteps C + (t / C.length) * cycleUpSteps C =
      (t / C.length) * C.length := by rw [← mul_add, hRU]
  simp only [staircase_def, hC.isDirectedPath.length_pos, ↓reduceDIte, baseSum, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sum, Prod.snd_sum, smul_eq_mul]
  linarith [Int.ediv_mul_add_emod t C.length, Int.toNat_of_nonneg (Int.emod_nonneg t hLpos.ne')]

/-- Unit step of `antiDiagX C` lies in `{0, 1}`. -/
theorem antiDiagX_succ_sub_mem {C : List (Fin m × Fin n)} (hC : (torus m n).IsDirectedCycle C)
    (s : ℤ) :
    antiDiagX C (s + 1) - antiDiagX C s = 0 ∨ antiDiagX C (s + 1) - antiDiagX C s = 1 := by
  set t := s - baseSum hC.isDirectedPath.length_pos
  rw [antiDiagX_eq_staircase hC (s + 1), antiDiagX_eq_staircase hC s,
    show s + 1 - baseSum hC.isDirectedPath.length_pos = t + 1 by ring,
    staircase_succ hC t, Prod.fst_add, add_sub_cancel_left]
  rcases stepVec_eq_right_or_up hC (t % (C.length : ℤ)).toNat with h | h <;> simp [h]

/-- Periodicity of `antiDiagX C` by integer multiples of `C.length`. -/
theorem antiDiagX_add_mul_length {C : List (Fin m × Fin n)} (hC : (torus m n).IsDirectedCycle C)
    (s k : ℤ) :
    antiDiagX C (s + k * (C.length : ℤ)) = antiDiagX C s + k * (cycleRightSteps C : ℤ) := by
  set t := s - baseSum hC.isDirectedPath.length_pos
  rw [antiDiagX_eq_staircase hC _, antiDiagX_eq_staircase hC s,
    show s + k * (C.length : ℤ) - baseSum hC.isDirectedPath.length_pos = t + k * C.length by ring,
    staircase_add_mul_length hC t k]; rfl
end UniversalCover

private def torusProj (m n : ℕ) [NeZero m] [NeZero n] (p : ℤ × ℤ) : Fin m × Fin n :=
  (p.1 • (1 : Fin m), p.2 • (1 : Fin n))

/-- The knot class `(cycleRightSteps C / m, cycleUpSteps C / n)` of a cycle `C` in `torus m n`. -/
def knotClass (m n : ℕ) [NeZero m] [NeZero n] (C : List (Fin m × Fin n)) : ℕ × ℕ :=
  (cycleRightSteps C / m, cycleUpSteps C / n)
/-- Definitional unfolding of `knotClass`. -/
lemma knotClass_def (m n : ℕ) [NeZero m] [NeZero n] (C : List (Fin m × Fin n)) :
    knotClass m n C = (cycleRightSteps C / m, cycleUpSteps C / n) := (rfl)
/-- First coordinate of `knotClass m n C`. -/
@[simp, grind =] theorem knotClass_fst (m n : ℕ) [NeZero m] [NeZero n]
    (C : List (Fin m × Fin n)) : (knotClass m n C).1 = cycleRightSteps C / m := (rfl)
/-- Second coordinate of `knotClass m n C`. -/
@[simp, grind =] theorem knotClass_snd (m n : ℕ) [NeZero m] [NeZero n]
    (C : List (Fin m × Fin n)) : (knotClass m n C).2 = cycleUpSteps C / n := (rfl)

section UniversalCoverProps
variable {m n : ℕ} [NeZero m] [NeZero n]

private lemma torusProj_staircase {C : List (Fin m × Fin n)} (hC : (torus m n).IsDirectedCycle C)
    (t : ℤ) :
    torusProj m n (staircase C t) =
      C[(t % (C.length : ℤ)).toNat]'(emod_toNat_lt hC.isDirectedPath.length_pos t) := by
  have hpos := hC.isDirectedPath.length_pos; set r := (t % (C.length : ℤ)).toNat
  obtain ⟨a, ha⟩ := dvd_cycleRightSteps hC; obtain ⟨b, hb⟩ := dvd_cycleUpSteps hC
  simp only [torusProj, staircase_def, hpos, ↓reduceDIte, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_sum, Prod.snd_sum, smul_eq_mul, add_zsmul, mul_zsmul,
    ha ▸ mul_nat_zsmul_one_eq_zero a, hb ▸ mul_nat_zsmul_one_eq_zero b, smul_zero, add_zero,
    sum_zsmul_right]
  let f (i : ℕ) : Fin m := (C[i % C.length]'(Nat.mod_lt _ hpos)).1
  let g (i : ℕ) : Fin n := (C[i % C.length]'(Nat.mod_lt _ hpos)).2
  have h1 := (sum_congr rfl fun i _ ↦ (stepVec_smul hC i).1).trans (sum_range_sub f r)
  have h2 := (sum_congr rfl fun i _ ↦ (stepVec_smul hC i).2).trans (sum_range_sub g r)
  exact Prod.ext (by simp [h1, f, Nat.mod_eq_of_lt (emod_toNat_lt hpos t), r])
    (by simp [h2, g, Nat.mod_eq_of_lt (emod_toNat_lt hpos t), r])

private lemma antiDiagX_proj_eq {C : List (Fin m × Fin n)} (hC : (torus m n).IsDirectedCycle C)
    (s : ℤ) : torusProj m n (antiDiagX C s, s - antiDiagX C s) =
      C[((s - baseSum hC.isDirectedPath.length_pos) % (C.length : ℤ)).toNat]'(
        emod_toNat_lt hC.isDirectedPath.length_pos _) := by
  have hanti := antiDiagX_eq_staircase hC s
  have hsum := staircase_fst_add_snd hC (s - baseSum hC.isDirectedPath.length_pos)
  exact (congrArg (torusProj m n) (Prod.ext hanti (by rw [hanti]; linarith))).trans
    (torusProj_staircase hC _)

private lemma mul_knotClass_eq {C : List (Fin m × Fin n)} (hC : (torus m n).IsDirectedCycle C) :
    cycleRightSteps C = m * (knotClass m n C).1 ∧ cycleUpSteps C = n * (knotClass m n C).2 :=
  ⟨(Nat.mul_div_cancel' (dvd_cycleRightSteps hC)).symm,
    (Nat.mul_div_cancel' (dvd_cycleUpSteps hC)).symm⟩

private lemma torusProj_add_mul (a b : ℕ) (p : ℤ × ℤ) :
    torusProj m n (p.1 + (m * a : ℤ), p.2 + (n * b : ℤ)) = torusProj m n p := by
  have h1 : (m * a : ℤ) • (1 : Fin m) = 0 := by exact_mod_cast mul_nat_zsmul_one_eq_zero a (k := m)
  have h2 : (n * b : ℤ) • (1 : Fin n) = 0 := by exact_mod_cast mul_nat_zsmul_one_eq_zero b (k := n)
  simp [torusProj, add_zsmul, h1, h2]

/-- Every simple directed cycle `C` in `torus m n` (`2 ≤ m, 2 ≤ n`) has coprime knot class:
`Nat.gcd (knotClass m n C).1 (knotClass m n C).2 = 1`. -/
theorem gcd_knotClass_eq_one_of_isDirectedCycle (hm : 2 ≤ m) (hn : 2 ≤ n)
    {C : List (Fin m × Fin n)} (hC : (torus m n).IsDirectedCycle C) :
    Nat.gcd (knotClass m n C).1 (knotClass m n C).2 = 1 := by
  set a := (knotClass m n C).1; set b := (knotClass m n C).2; set d := Nat.gcd a b
  have hL_eq : C.length = m * a + n * b := by
    rw [← cycleRightSteps_add_cycleUpSteps hC, (mul_knotClass_eq hC).1, (mul_knotClass_eq hC).2]
  have hd_pos : 0 < d := by
    by_contra h; simp only [not_lt, Nat.le_zero, d, Nat.gcd_eq_zero_iff] at h
    rw [h.1, h.2] at hL_eq; linarith [two_le_length_of_isDirectedCycle_torus hm hn hC]
  by_contra hd_ne
  obtain ⟨a₀, ha₀⟩ := Nat.gcd_dvd_left a b; obtain ⟨b₀, hb₀⟩ := Nat.gcd_dvd_right a b
  set L₀ : ℕ := m * a₀ + n * b₀
  have hL_mul : C.length = d * L₀ := by
    rw [hL_eq, show a = d * a₀ from ha₀, show b = d * b₀ from hb₀]; dsimp [L₀]; ring
  have hL₀_pos : 0 < L₀ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hL_mul; linarith [two_le_length_of_isDirectedCycle_torus hm hn hC]
  let h : ℤ → ℤ := fun s ↦ antiDiagX C (s - L₀) + (m * a₀ : ℤ) - antiDiagX C s
  have hne (s : ℤ) (hs : h s = 0) : False := by
    have h1 := torusProj_add_mul (m := m) (n := n) a₀ b₀
      (antiDiagX C (s - L₀), s - L₀ - antiDiagX C (s - L₀))
    rw [show antiDiagX C (s - L₀) + m * a₀ = antiDiagX C s by simp only [h] at hs; omega,
      show s - L₀ - antiDiagX C (s - L₀) + n * b₀ = s - antiDiagX C s by
        simp only [h, L₀] at hs ⊢; push_cast at *; linarith,
      antiDiagX_proj_eq hC s, antiDiagX_proj_eq hC (s - L₀)] at h1
    have hpos := hC.isDirectedPath.length_pos; have hLpos : (0 : ℤ) < C.length := by positivity
    have hmod := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hC.nodup) h1.symm :
      (⟨_, emod_toNat_lt hpos _⟩ : Fin C.length) = ⟨_, emod_toNat_lt hpos _⟩)
    dsimp only at hmod
    have hmeq : (s - L₀ - baseSum hpos) % C.length = (s - baseSum hpos) % C.length := by
      have := Int.emod_nonneg (s - L₀ - baseSum hpos) hLpos.ne'
      have := Int.emod_nonneg (s - baseSum hpos) hLpos.ne'; omega
    have hd := Nat.le_of_dvd hL₀_pos (Int.natCast_dvd_natCast.mp (by
      simpa [sub_sub_sub_cancel_right] using Int.ModEq.dvd hmeq))
    rw [hL_mul] at hd; nlinarith [show 2 ≤ d by omega]
  have hstep (s : ℤ) : |h (s + 1) - h s| ≤ 1 := (show h (s + 1) - h s =
      (antiDiagX C (s - L₀ + 1) - antiDiagX C (s + 1)) -
        (antiDiagX C (s - L₀) - antiDiagX C s) by simp only [h]; ring) ▸
    abs_sub_le_one_of_steps (antiDiagX_succ_sub_mem hC (s - L₀)) (antiDiagX_succ_sub_mem hC s)
  have hsum_zero : ∑ k ∈ range d, h (-((k : ℤ) * L₀)) = 0 := by
    have hs (k : ℕ) : h (-((k : ℤ) * L₀)) =
        (antiDiagX C (-(((k + 1 : ℕ) : ℤ) * L₀)) - antiDiagX C (-((k : ℤ) * L₀))) + m * a₀ := by
      simp only [h, Nat.cast_succ, show -(((k : ℤ) + 1) * L₀) = -((k : ℤ) * L₀) - L₀ by ring]; ring
    rw [sum_congr rfl (fun k _ ↦ hs k), sum_add_distrib,
      sum_range_sub (fun k : ℕ ↦ antiDiagX C (-((k : ℤ) * L₀))) d,
      show -((d : ℤ) * L₀) = 0 + (-1) * C.length by rw [hL_mul]; push_cast; ring,
      antiDiagX_add_mul_length hC 0 (-1), sum_const, card_range, nsmul_eq_mul,
      (mul_knotClass_eq hC).1, show (knotClass m n C).1 = d * a₀ from ha₀,
      Nat.cast_zero, zero_mul, neg_zero]; push_cast; ring
  rcases discrete_ivt_int hstep hne with hp | hn
  · linarith [sum_pos (s := range d) (fun k _ ↦ hp (-((k : ℤ) * L₀))) ⟨0, mem_range.mpr hd_pos⟩]
  · linarith [sum_neg (s := range d) (fun k _ ↦ hn (-((k : ℤ) * L₀))) ⟨0, mem_range.mpr hd_pos⟩]

/-- Any two vertex-disjoint directed cycles in `torus m n` (`2 ≤ m, 2 ≤ n`) have the same knot
class. -/
theorem knotClass_eq_of_disjoint (hm : 2 ≤ m) (hn : 2 ≤ n) {C₁ C₂ : List (Fin m × Fin n)}
    (hC₁ : (torus m n).IsDirectedCycle C₁) (hC₂ : (torus m n).IsDirectedCycle C₂)
    (hdisj : List.Disjoint C₁ C₂) : knotClass m n C₁ = knotClass m n C₂ := by
  let h : ℤ → ℤ := fun s ↦ antiDiagX C₁ s - antiDiagX C₂ s
  have hne (s : ℤ) (hs : h s = 0) : False :=
    hdisj (antiDiagX_proj_eq hC₁ s ▸ List.getElem_mem _)
      ((show antiDiagX C₁ s = antiDiagX C₂ s by simp only [h] at hs; omega) ▸
        antiDiagX_proj_eq hC₂ s ▸ List.getElem_mem _)
  have hstep (s : ℤ) : |h (s + 1) - h s| ≤ 1 :=
    abs_sub_le_one_of_steps (antiDiagX_succ_sub_mem hC₁ s) (antiDiagX_succ_sub_mem hC₂ s)
  have hslope : (C₂.length : ℤ) * cycleRightSteps C₁ = (C₁.length : ℤ) * cycleRightSteps C₂ := by
    set Δ : ℤ := (C₂.length : ℤ) * cycleRightSteps C₁ - (C₁.length : ℤ) * cycleRightSteps C₂
    have heval (t : ℤ) : h (t * (C₁.length * C₂.length)) = h 0 + t * Δ := by
      rw [show h (t * (C₁.length * C₂.length)) = antiDiagX C₁ (0 + (t * C₂.length) * C₁.length) -
          antiDiagX C₂ (0 + (t * C₁.length) * C₂.length) by simp only [h]; congr 2 <;> ring,
        antiDiagX_add_mul_length hC₁ 0 _, antiDiagX_add_mul_length hC₂ 0 _]; simp only [h, Δ]; ring
    by_contra hΔ; have hΔsq : 1 ≤ Δ * Δ := by nlinarith [sq_pos_iff.mpr (sub_ne_zero.mpr hΔ)]
    rcases discrete_ivt_int hstep hne with hp | hn
    · have h1 := heval (-((|h 0| + 1) * Δ)) ▸ hp _
      nlinarith [le_abs_self (h 0), abs_nonneg (h 0)]
    · have h1 := heval ((|h 0| + 1) * Δ) ▸ hn _
      nlinarith [neg_abs_le (h 0), abs_nonneg (h 0)]
  have hsn := Int.ofNat.inj hslope
  rw [← cycleRightSteps_add_cycleUpSteps hC₁, ← cycleRightSteps_add_cycleUpSteps hC₂,
    (mul_knotClass_eq hC₁).1, (mul_knotClass_eq hC₁).2,
    (mul_knotClass_eq hC₂).1, (mul_knotClass_eq hC₂).2] at hsn
  have hab : (knotClass m n C₁).1 * (knotClass m n C₂).2 =
      (knotClass m n C₂).1 * (knotClass m n C₁).2 :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < m * n) (by linarith)
  have hc₁ := Nat.coprime_iff_gcd_eq_one.mpr (gcd_knotClass_eq_one_of_isDirectedCycle hm hn hC₁)
  have hc₂ := Nat.coprime_iff_gcd_eq_one.mpr (gcd_knotClass_eq_one_of_isDirectedCycle hm hn hC₂)
  exact Prod.ext
    (Nat.dvd_antisymm (hc₁.dvd_of_dvd_mul_right ⟨_, hab.symm⟩) (hc₂.dvd_of_dvd_mul_right ⟨_, hab⟩))
    (Nat.dvd_antisymm (hc₁.symm.dvd_of_dvd_mul_left ⟨_, by rw [hab, mul_comm]⟩)
      (hc₂.symm.dvd_of_dvd_mul_left ⟨_, by rw [← hab, mul_comm]⟩))
end UniversalCoverProps

/-! ### Cycle-cover travel counts, single-cycle gcd criterion, and Gallian's theorem -/

private lemma card_filter_flatten_of_pairwise_disjoint {V : Type*} [DecidableEq V]
    {Cs : List (List V)} (hdisj : Cs.Pairwise List.Disjoint) (P : V → Prop) [DecidablePred P] :
    (Cs.flatten.toFinset.filter P).card = (Cs.map fun C ↦ (C.toFinset.filter P).card).sum := by
  induction Cs with | nil => simp | cons C rest ih =>
    obtain ⟨hCrest, hrest⟩ := List.pairwise_cons.mp hdisj
    rw [show (C :: rest).flatten.toFinset.filter P = C.toFinset.filter P ∪
          rest.flatten.toFinset.filter P by ext v; simp [or_and_right],
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun v hvC hvR ↦ by
        simp only [mem_filter, List.mem_toFinset, List.mem_flatten] at hvC hvR
        exact let ⟨C', hC', hvC'⟩ := hvR.1; hCrest C' hC' hvC.1 hvC'),
      List.map_cons, List.sum_cons, ih hrest]

private lemma card_filter_list_eq_range {V : Type*} [DecidableEq V] {C : List V} (hnd : C.Nodup)
    (P : V → Prop) [DecidablePred P] (Q : ℕ → Prop) [DecidablePred Q]
    (hPQ : ∀ (i : ℕ) (hi : i < C.length), P (C[i]'hi) ↔ Q i) :
    (C.toFinset.filter P).card = ((range C.length).filter Q).card := by
  refine Finset.card_bij (fun v _ ↦ C.idxOf v) (fun v hv ↦ ?_) (fun u hu v hv h ↦ ?_)
    fun i hi ↦ ?_
  · simp only [mem_filter, List.mem_toFinset, mem_range] at hv ⊢
    have hlt := List.idxOf_lt_length_of_mem hv.1
    exact ⟨hlt, (hPQ _ hlt).mp (by simpa [List.getElem_idxOf hlt] using hv.2)⟩
  · simp only [mem_filter, List.mem_toFinset] at hu hv
    rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hu.1),
      ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hv.1)]; congr 1
  · simp only [mem_filter, mem_range] at hi
    exact ⟨C[i]'hi.1, by simp [List.getElem_mem hi.1, (hPQ i hi.1).mpr hi.2],
      hnd.idxOf_getElem i hi.1⟩

private lemma list_map_sum_eq_length_mul {α : Type*} : ∀ (L : List α) (f : α → ℕ) (c : ℕ),
    (∀ x ∈ L, f x = c) → (L.map f).sum = L.length * c
  | [], _, _, _ => by simp
  | x :: xs, f, c, h => by
    simp [h x (List.mem_cons_self ..), list_map_sum_eq_length_mul xs f c
      (fun y hy ↦ h y (List.mem_cons_of_mem _ hy)), Nat.succ_mul, add_comm]

section CycleCoverKnotClass
variable {m n : ℕ} [NeZero m] [NeZero n]

private lemma card_filter_cycle_steps (hm : 2 ≤ m) {S : Set (Fin m × Fin n)} {H : Digraph S}
    {Cs : List (List S)} (hH : ((torus m n).induce S).IsVertexDisjointCycleCover H)
    (hcyc : ∀ C ∈ Cs, ((torus m n).induce S).IsDirectedCycle C)
    (hH_eq : H = Digraph.ofCycleList Cs) {C : List S} (hC : C ∈ Cs)
    [DecidablePred (travelsRight H)] [DecidablePred (travelsUp H)] :
    (C.toFinset.filter (travelsRight H)).card = cycleRightSteps (C.map Subtype.val) ∧
    (C.toFinset.filter (travelsUp H)).card = cycleUpSteps (C.map Subtype.val) := by
  have : Fintype S := Fintype.ofFinite S
  have hCcyc := hcyc C hC; have hpos := hCcyc.isDirectedPath.length_pos
  let C' := C.map Subtype.val; have hC'cyc : (torus m n).IsDirectedCycle C' := hCcyc.map_subtypeVal
  have hR_iff (i : ℕ) (hi : i < C.length) : travelsRight H (C[i]'hi) ↔ (stepVec C' i).1 = 1 := by
    have hadj : H.Adj (C[i]'hi) (C[(i + 1) % C.length]'(Nat.mod_lt _ hpos)) :=
      (hH_eq ▸ Digraph.ofCycleList_adj ..).mpr
        ⟨C, hC, Digraph.cycleArc_iff.mpr ⟨hCcyc.ne_nil, ⟨i, hi⟩, rfl, rfl⟩⟩
    rw [show travelsRight H (C[i]'hi) ↔
          (C[(i + 1) % C.length]'(Nat.mod_lt _ hpos)).1 = (C[i]'hi).1 + (1, 0) from
        ⟨fun ⟨_, h⟩ ↦ (congrArg Subtype.val (outDeg_adj_unique hH.outDegree_eq_one h hadj)).symm,
          fun h ↦ ⟨h ▸ (C[(i + 1) % C.length]'(Nat.mod_lt _ hpos)).2,
            (Subtype.ext h : C[(i + 1) % C.length]'(Nat.mod_lt _ hpos) = ⟨_, _⟩) ▸ hadj⟩⟩,
      stepVec_def]
    simp only [C', List.length_map, List.getElem_map, Nat.mod_eq_of_lt hi]
    split_ifs <;> simp_all
  have hR : (C.toFinset.filter (travelsRight H)).card = cycleRightSteps C' := by
    rw [card_filter_list_eq_range hCcyc.nodup _ _ hR_iff, cycleRightSteps_def, List.length_map,
      card_filter]
    exact sum_congr rfl fun i _ ↦ by rcases stepVec_eq_right_or_up hC'cyc i with h | h <;> simp [h]
  have htot : (C.toFinset.filter (travelsRight H)).card +
      (C.toFinset.filter (travelsUp H)).card = cycleRightSteps C' + cycleUpSteps C' := by
    rw [show C.toFinset.filter (travelsUp H) = C.toFinset.filter (fun v ↦ ¬ travelsRight H v) from
        filter_congr fun v _ ↦ travelsUp_iff_not_travelsRight hm hH v,
      card_filter_add_card_filter_not, List.toFinset_card_of_nodup hCcyc.nodup,
      cycleRightSteps_add_cycleUpSteps hC'cyc, List.length_map]
  exact ⟨hR, by dsimp only [C'] at hR htot; omega⟩

private lemma travelCounts_eq_sum_cycles (hm : 2 ≤ m) {S : Set (Fin m × Fin n)} [Fintype S]
    {H : Digraph S} {Cs : List (List S)}
    (hH : ((torus m n).induce S).IsVertexDisjointCycleCover H)
    (hcyc : ∀ C ∈ Cs, ((torus m n).induce S).IsDirectedCycle C)
    (hdisj : Cs.Pairwise List.Disjoint) (hspan : ∀ v : S, v ∈ Cs.flatten)
    (hH_eq : H = Digraph.ofCycleList Cs) :
    travelRightCount H = (Cs.map fun C ↦ cycleRightSteps (C.map Subtype.val)).sum ∧
    travelUpCount H = (Cs.map fun C ↦ cycleUpSteps (C.map Subtype.val)).sum := by
  classical
  rw [travelRightCount_eq_card_filter, travelUpCount_eq_card_filter,
    show univ = Cs.flatten.toFinset from by ext v; simp [hspan v],
    card_filter_flatten_of_pairwise_disjoint hdisj,
    card_filter_flatten_of_pairwise_disjoint hdisj]
  have hcs (C : List S) (hC : C ∈ Cs) := card_filter_cycle_steps hm hH hcyc hH_eq hC
  exact ⟨congrArg List.sum (List.map_congr_left fun C hC ↦ (hcs C hC).1),
    congrArg List.sum (List.map_congr_left fun C hC ↦ (hcs C hC).2)⟩

/-- In any cycle cover `H` of `(torus m n).induce S` (`2 ≤ m`), `m ∣ travelRightCount H`. -/
theorem dvd_travelRightCount (hm : 2 ≤ m) {S : Set (Fin m × Fin n)} [Fintype S] {H : Digraph S}
    (hH : ((torus m n).induce S).IsVertexDisjointCycleCover H) : m ∣ travelRightCount H := by
  obtain ⟨_, Cs, hcyc, hdisj, hspan, hHeq⟩ := Digraph.isVertexDisjointCycleCover_iff.mp hH
  exact (travelCounts_eq_sum_cycles hm hH hcyc hdisj hspan hHeq).1 ▸ List.dvd_sum fun _ hx ↦
    let ⟨C, hC, h⟩ := List.mem_map.mp hx; h ▸ dvd_cycleRightSteps (hcyc C hC).map_subtypeVal

/-- In any cycle cover `H` of `(torus m n).induce S` (`2 ≤ m`), `n ∣ travelUpCount H`. -/
theorem dvd_travelUpCount (hm : 2 ≤ m) {S : Set (Fin m × Fin n)} [Fintype S] {H : Digraph S}
    (hH : ((torus m n).induce S).IsVertexDisjointCycleCover H) : n ∣ travelUpCount H := by
  obtain ⟨_, Cs, hcyc, hdisj, hspan, hHeq⟩ := Digraph.isVertexDisjointCycleCover_iff.mp hH
  exact (travelCounts_eq_sum_cycles hm hH hcyc hdisj hspan hHeq).2 ▸ List.dvd_sum fun _ hx ↦
    let ⟨C, hC, h⟩ := List.mem_map.mp hx; h ▸ dvd_cycleUpSteps (hcyc C hC).map_subtypeVal

/-- Single-cycle gcd criterion (Curran–Witte): for `2 ≤ m, 2 ≤ n`, nonempty
`S : Set (Fin m × Fin n)`, and any cycle cover `H` of `(torus m n).induce S`, `H` has a directed
Hamilton cycle if and only if `Nat.gcd (travelRightCount H / m) (travelUpCount H / n) = 1`. -/
theorem hasDirectedHamiltonCycle_iff_gcd_knotClass_eq_one (hm : 2 ≤ m) (hn : 2 ≤ n)
    {S : Set (Fin m × Fin n)} [Fintype S] (hS : S.Nonempty) {H : Digraph S}
    (hH : ((torus m n).induce S).IsVertexDisjointCycleCover H) :
    H.HasDirectedHamiltonCycle ↔ Nat.gcd (travelRightCount H / m) (travelUpCount H / n) = 1 := by
  obtain ⟨_, Cs, hcyc, hdisj, hspan, hHeq⟩ := Digraph.isVertexDisjointCycleCover_iff.mp hH
  cases Cs with
  | nil => exact absurd (hspan ⟨hS.some, hS.some_mem⟩) (by simp)
  | cons C₀ rest =>
    have hC₀ : C₀ ∈ C₀ :: rest := List.mem_cons_self ..
    have hC₀_cyc := (hcyc C₀ hC₀).map_subtypeVal; have hdisj_cons := List.pairwise_cons.mp hdisj
    set k := knotClass m n (C₀.map Subtype.val)
    have hall_knot (C : List S) (hC : C ∈ C₀ :: rest) :
        knotClass m n (C.map Subtype.val) = k :=
      (List.mem_cons.mp hC).elim (fun h ↦ h ▸ rfl) fun hCr ↦
        knotClass_eq_of_disjoint hm hn (hcyc C hC).map_subtypeVal hC₀_cyc fun x hx1 hx2 ↦ by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx1; obtain ⟨v, hv, he⟩ := List.mem_map.mp hx2
          exact hdisj_cons.1 C hCr hv (Subtype.ext he ▸ hu)
    have hsum := travelCounts_eq_sum_cycles hm hH hcyc hdisj hspan hHeq
    have hR_div : travelRightCount H / m = (C₀ :: rest).length * k.1 := by
      rw [hsum.1, list_map_sum_eq_length_mul _ _ (m * k.1) fun C hC ↦
          by rw [(mul_knotClass_eq (hcyc C hC).map_subtypeVal).1, hall_knot C hC],
        mul_left_comm, Nat.mul_div_right _ (by omega)]
    have hU_div : travelUpCount H / n = (C₀ :: rest).length * k.2 := by
      rw [hsum.2, list_map_sum_eq_length_mul _ _ (n * k.2) fun C hC ↦
          by rw [(mul_knotClass_eq (hcyc C hC).map_subtypeVal).2, hall_knot C hC],
        mul_left_comm, Nat.mul_div_right _ (by omega)]
    rw [hR_div, hU_div, Nat.gcd_mul_left,
      gcd_knotClass_eq_one_of_isDirectedCycle hm hn hC₀_cyc, mul_one]
    refine ⟨fun hham ↦ ?_, fun hlen1 ↦ ?_⟩
    · by_contra hlen; cases rest with | nil => simp at hlen | cons C₁ rest' =>
      have hclosed {x y : S} (hxy : Relation.ReflTransGen H.Adj x y) (hx : x ∈ C₀) : y ∈ C₀ := by
        induction hxy with | refl => exact hx | @tail _ _ _ hbc ih =>
          obtain ⟨C', hC', harc⟩ := (hHeq ▸ Digraph.ofCycleList_adj ..).mp hbc
          obtain ⟨_, _, rfl, rfl⟩ := Digraph.cycleArc_iff.mp harc
          exact (List.mem_cons.mp hC').elim (fun h ↦ h ▸ List.getElem_mem _)
            fun h ↦ (hdisj_cons.1 C' h ih (List.getElem_mem _)).elim
      have hC₁ : C₁ ∈ C₀ :: C₁ :: rest' := List.mem_cons_of_mem _ (List.mem_cons_self ..)
      exact hdisj_cons.1 C₁ (List.mem_cons_self ..) (hclosed ((Digraph.isStronglyConnected_iff.mp
        hham.isStronglyConnected) (C₀[0]'((hcyc C₀ hC₀).isDirectedPath.length_pos))
        (C₁[0]'((hcyc C₁ hC₁).isDirectedPath.length_pos)))
        (List.getElem_mem _)) (List.getElem_mem _)
    · obtain rfl : rest = [] := List.length_eq_zero_iff.mp (by simpa using hlen1)
      have hC₀i := hcyc C₀ hC₀; have hne := hC₀i.ne_nil; have hpos := hC₀i.isDirectedPath.length_pos
      have harc (i : ℕ) (hi : i < C₀.length) :
          H.Adj (C₀[i]'hi) (C₀[(i + 1) % C₀.length]'(Nat.mod_lt _ hpos)) :=
        (hHeq ▸ Digraph.ofCycleList_adj ..).mpr
          ⟨C₀, List.mem_singleton_self _, Digraph.cycleArc_iff.mpr ⟨hne, ⟨i, hi⟩, rfl, rfl⟩⟩
      exact Digraph.IsDirectedCycle.hasDirectedHamiltonCycle_of_length_eq_card ⟨hne, hC₀i.nodup,
        List.isChain_iff_getElem.mpr fun i hi ↦
          by simpa [Nat.mod_eq_of_lt hi] using harc i (Nat.lt_of_succ_lt hi),
        by have hlast := harc (C₀.length - 1) (Nat.sub_lt hpos Nat.zero_lt_one)
           simp only [Nat.sub_add_cancel hpos, Nat.mod_self] at hlast
           simpa [List.getLast_eq_getElem hne, List.head_eq_getElem_zero hne] using hlast⟩
        (by rw [← List.toFinset_card_of_nodup hC₀i.nodup,
          show C₀.toFinset = univ from by ext v; simpa using hspan v, card_univ])

private lemma exists_nsmul_one_neg_one_eq (hcop : m.Coprime n) (p : Fin m × Fin n) :
    ∃ k : ℕ, k • ((1 : Fin m), (-1 : Fin n)) = p := by
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hcop p.1.val (-p.2).val
  rw [Nat.ModEq] at hk1 hk2
  exact ⟨k, by
    rw [nsmul_one_neg_one]; exact Prod.ext
      (Fin.ext (by rw [nsmul_one_val, hk1, Nat.mod_eq_of_lt p.1.isLt]))
      (neg_eq_iff_eq_neg.mpr (Fin.ext (by rw [nsmul_one_val, hk2, Nat.mod_eq_of_lt (-p.2).isLt])))⟩

end CycleCoverKnotClass

section Gallian

/-- Gallian's non-Hamiltonicity theorem for coprime directed tori: for `2 ≤ m`, `2 ≤ n`, and
`m.Coprime n`, `torus m n` has no directed Hamilton cycle. -/
theorem not_hasDirectedHamiltonCycle_torus_of_coprime {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hcop : m.Coprime n) : ¬ (torus m n).HasDirectedHamiltonCycle := by
  have : NeZero m := ⟨by omega⟩; have : NeZero n := ⟨by omega⟩; intro hham
  let iso : (torus m n).Iso ((torus m n).induce Set.univ) :=
    ⟨⟨fun p ↦ ⟨p, Set.mem_univ p⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩,
      Digraph.induce_adj⟩
  obtain ⟨H, hH, hH_ham⟩ :=
    Digraph.hasDirectedHamiltonCycle_iff_exists_isVertexDisjointCycleCover.mp
      (iso.hasDirectedHamiltonCycle_iff.mp hham)
  have hgcd := (hasDirectedHamiltonCycle_iff_gcd_knotClass_eq_one hm hn
    ⟨(0, 0), Set.mem_univ _⟩ hH).mp hH_ham
  let shift (v : ↥(Set.univ : Set (Fin m × Fin n))) : ↥(Set.univ : Set (Fin m × Fin n)) :=
    ⟨v.1 + (1, -1), Set.mem_univ _⟩
  have hw (v : _) : (⟨(shift v).1 + (0, 1), Set.mem_univ _⟩ : ↥(Set.univ : Set _)) =
      ⟨v.1 + (1, 0), Set.mem_univ _⟩ := Subtype.ext (by ext <;> simp [shift])
  have hstepR (v : _) (hR : travelsRight H v) : travelsRight H (shift v) := by
    rw [travelsRight_iff_not_travelsUp hm hH]; intro hU
    have hv1 := congrArg Fin.val (add_eq_left.mp (Prod.ext_iff.mp (congrArg Subtype.val
      (inDeg_adj_unique hH.inDegree_eq_one hR.adj (hw v ▸ hU.adj)))).1.symm)
    rw [Fin.val_one' m, Fin.val_zero, Nat.mod_eq_of_lt hm] at hv1; omega
  have hstepU (v : _) (hU : travelsUp H v) : travelsUp H (shift v) := by
    obtain ⟨u, hu⟩ := Digraph.inDegree_pos_iff.mp
      (by rw [hH.inDegree_eq_one ⟨v.1 + (1, 0), Set.mem_univ _⟩]; decide)
    rcases (torus_adj_iff_add u.1 (v.1 + (1, 0))).mp (Digraph.induce_adj.mp (hH.le hu)) with h | h
    · exact ((travelsUp_iff_not_travelsRight hm hH v).mp hU ((travelsRight_iff_adj
        (Set.mem_univ _)).mpr ((Subtype.ext (add_right_cancel h) : v = u) ▸ hu))).elim
    · exact (travelsUp_iff_adj (Set.mem_univ _)).mpr (hw v ▸ ((Subtype.ext (add_right_cancel
        (h.symm.trans (congrArg Subtype.val (hw v)).symm))) ▸ hu))
  have hprop {P : ↥(Set.univ : Set (Fin m × Fin n)) → Prop} (hs : ∀ v, P v → P (shift v))
      (h0 : P ⟨(0, 0), Set.mem_univ _⟩) (v : _) : P v := by
    have hk : ∀ k : ℕ, P ⟨k • ((1 : Fin m), (-1 : Fin n)), Set.mem_univ _⟩ :=
      Nat.rec (by simpa [Prod.zero_eq_mk] using h0) fun k ih ↦ by
        simpa [shift, add_smul, add_comm] using hs _ ih
    obtain ⟨k, hpk⟩ := exists_nsmul_one_neg_one_eq hcop v.1; simpa [hpk] using hk k
  classical
  have htot : travelRightCount H + travelUpCount H = m * n := by
    simpa [Fintype.card_prod] using travelRightCount_add_travelUpCount hm hH
  rcases travelsRight_or_travelsUp hm hH ⟨(0, 0), Set.mem_univ _⟩ with ⟨hR0, _⟩ | ⟨hU0, _⟩
  · have hU0 : travelUpCount H = 0 := (travelUpCount_eq_card_filter H).trans (card_eq_zero.mpr
      (filter_eq_empty_iff.mpr fun v _ hU ↦
        (travelsUp_iff_not_travelsRight hm hH v).mp hU (hprop hstepR hR0 v)))
    simp [hU0] at htot; simp [htot, hU0, Nat.mul_div_cancel_left _ (NeZero.pos m)] at hgcd; omega
  · have hR0 : travelRightCount H = 0 := (travelRightCount_eq_card_filter H).trans (card_eq_zero.mpr
      (filter_eq_empty_iff.mpr fun v _ hR ↦
        (travelsRight_iff_not_travelsUp hm hH v).mp hR (hprop hstepU hU0 v)))
    simp [hR0] at htot; simp [htot, hR0, Nat.mul_div_cancel _ (NeZero.pos n)] at hgcd; omega

/-- Positive non-vacuity witness showing the coprimality hypothesis in
`not_hasDirectedHamiltonCycle_torus_of_coprime` is essential: `torus 2 2` is Hamiltonian. -/
theorem hasDirectedHamiltonCycle_torus_two_two : (torus 2 2).HasDirectedHamiltonCycle := by
  let C : List (Fin 2 × Fin 2) := [(0, 0), (1, 0), (1, 1), (0, 1)]
  have hC : (torus 2 2).IsDirectedCycle C :=
    ⟨by decide, by decide, by simp [C, torus_adj, Digraph.directedCycle_adj],
      by simp [C, torus_adj, Digraph.directedCycle_adj]⟩
  exact hC.hasDirectedHamiltonCycle_of_length_eq_card (by simp [C])

end Gallian

end Papers.arxiv_2204_02391
