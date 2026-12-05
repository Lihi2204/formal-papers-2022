module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Scott Dahlgren, Zachary Gershkoff,
   Leslie Hogben, Sara Motlaghian, Derek Young, "Inverse eigenvalue and related problems for
   hollow matrices described by graphs", arXiv:2202.02633 (v1),
   https://arxiv.org/abs/2202.02633, DOI: https://doi.org/10.13001/ela.2022.6941. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2202_02633.Defs
public import PaperLib.Combinatorics.FailedZeroForcing.Products

import PaperLib.Combinatorics.SimpleGraph.Spectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Matrix.HoffmanWielandt

/-!
# Generalized Cycles, Harary's Formula, Maximum Hollow Rank, and Simple Eigenvalues

Formalizes generalized cycles, Harary's formula (`\label{eq:gencyc}`), Theorem 1.1
(`\label{maxrank}`, `MR₀(G) = maxGeneralizedCycleOrder G`), Example 1.2 (`\label{ex:no-hstrong}`,
`G ∘ K₁` vs `K_{1, n-1}`), Lemma 2.17 (`\label{l:simpcycl}`), Proposition 2.18
(`\label{p:allsimp}`), and Corollary 2.19 (`\label{c:maxdistevals}`) from
`main.tex` (`arXiv:2202.02633v1`, lines 234--258 and 413--438).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.02633v1`), Section 1
(`lines 234--258`) and Subsection 2.3 (`lines 413--438`).
-/

public section

namespace Papers.arxiv_2202_02633

open Finset Matrix Polynomial SimpleGraph

/-! ### 1. Generalized Cycles and Component Structure -/

/-- A subgraph `C` of `G` is a **generalized cycle** if its vertex set is finite, every vertex
in `C` has degree `1` or `2` in `C`, and adjacent vertices in `C` have equal degree in `C`
(so each connected component of `C` is either an edge $K_2$ or a cycle $C_m$ with $m \ge 3$). -/
def IsGeneralizedCycle {V : Type*} (G : SimpleGraph V) (C : G.Subgraph) : Prop :=
  C.verts.Finite ∧ (∀ v ∈ C.verts, (C.neighborSet v).ncard = 1 ∨ (C.neighborSet v).ncard = 2) ∧
    (∀ ⦃v w⦄, C.Adj v w → (C.neighborSet v).ncard = (C.neighborSet w).ncard)
theorem isGeneralizedCycle_def {V : Type*} (G : SimpleGraph V) (C : G.Subgraph) :
    IsGeneralizedCycle G C ↔ C.verts.Finite ∧
      (∀ v ∈ C.verts, (C.neighborSet v).ncard = 1 ∨ (C.neighborSet v).ncard = 2) ∧
      (∀ ⦃v w⦄, C.Adj v w → (C.neighborSet v).ncard = (C.neighborSet w).ncard) := by rfl
theorem isGeneralizedCycle_iff_of_finite {V : Type*} [Finite V] {G : SimpleGraph V}
    {C : G.Subgraph} : IsGeneralizedCycle G C ↔
      (∀ v ∈ C.verts, (C.neighborSet v).ncard = 1 ∨ (C.neighborSet v).ncard = 2) ∧
        (∀ ⦃v w⦄, C.Adj v w → (C.neighborSet v).ncard = (C.neighborSet w).ncard) :=
  (isGeneralizedCycle_def G C).trans (and_iff_right (Set.toFinite C.verts))
theorem IsGeneralizedCycle.finite {V : Type*} {G : SimpleGraph V} {C : G.Subgraph}
    (hC : IsGeneralizedCycle G C) : C.verts.Finite := ((isGeneralizedCycle_def G C).mp hC).1
theorem IsGeneralizedCycle.ncard_eq_one_or_two {V : Type*} {G : SimpleGraph V} {C : G.Subgraph}
    (hC : IsGeneralizedCycle G C) {v : V} (hv : v ∈ C.verts) :
    (C.neighborSet v).ncard = 1 ∨ (C.neighborSet v).ncard = 2 :=
  ((isGeneralizedCycle_def G C).mp hC).2.1 v hv
theorem IsGeneralizedCycle.ncard_eq_of_adj {V : Type*} {G : SimpleGraph V} {C : G.Subgraph}
    (hC : IsGeneralizedCycle G C) {v w : V} (h : C.Adj v w) :
    (C.neighborSet v).ncard = (C.neighborSet w).ncard :=
  ((isGeneralizedCycle_def G C).mp hC).2.2 h
theorem isGeneralizedCycle_bot {V : Type*} (G : SimpleGraph V) :
    IsGeneralizedCycle G (⊥ : G.Subgraph) :=
  (isGeneralizedCycle_def G ⊥).mpr ⟨Set.finite_empty, fun _ h ↦ h.elim, fun _ _ h ↦ h.elim⟩

/-- The order (number of vertices) of a generalized cycle `C`. -/
noncomputable def generalizedCycleOrder {V : Type*} {G : SimpleGraph V} (C : G.Subgraph) : ℕ :=
  C.verts.ncard
theorem generalizedCycleOrder_def {V : Type*} {G : SimpleGraph V} (C : G.Subgraph) :
    generalizedCycleOrder C = C.verts.ncard := by rfl
@[simp] theorem generalizedCycleOrder_bot {V : Type*} (G : SimpleGraph V) :
    generalizedCycleOrder (⊥ : G.Subgraph) = 0 := by rw [generalizedCycleOrder_def]; simp

/-- The **maximum generalized cycle order** of a finite graph `G`. -/
noncomputable def maxGeneralizedCycleOrder {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup { k : ℕ | ∃ C : G.Subgraph, IsGeneralizedCycle G C ∧ generalizedCycleOrder C = k }
theorem maxGeneralizedCycleOrder_def {V : Type*} (G : SimpleGraph V) :
    maxGeneralizedCycleOrder G = sSup { k : ℕ | ∃ C : G.Subgraph, IsGeneralizedCycle G C ∧
      generalizedCycleOrder C = k } := by rfl

private lemma generalizedCycleOrder_le_card_aux {V : Type*} [Fintype V] {G : SimpleGraph V}
    (C : G.Subgraph) : generalizedCycleOrder C ≤ Fintype.card V := generalizedCycleOrder_def C ▸
  (Set.ncard_le_ncard (Set.subset_univ C.verts) Set.finite_univ).trans_eq (by simp)
theorem generalizedCycleOrder_le_maxGeneralizedCycleOrder {V : Type*} [Finite V]
    {G : SimpleGraph V} {C : G.Subgraph} (hC : IsGeneralizedCycle G C) :
    generalizedCycleOrder C ≤ maxGeneralizedCycleOrder G := by
  let _ : Fintype V := Fintype.ofFinite V
  exact maxGeneralizedCycleOrder_def G ▸ le_csSup
    ⟨Fintype.card V, fun _ ⟨C', _, h⟩ ↦ h ▸ generalizedCycleOrder_le_card_aux C'⟩ ⟨C, hC, rfl⟩
theorem maxGeneralizedCycleOrder_le_iff {V : Type*} [Finite V] {G : SimpleGraph V} {r : ℕ} :
    maxGeneralizedCycleOrder G ≤ r ↔
      ∀ C : G.Subgraph, IsGeneralizedCycle G C → generalizedCycleOrder C ≤ r :=
  maxGeneralizedCycleOrder_def G ▸ ⟨fun h _ hC ↦
      (generalizedCycleOrder_le_maxGeneralizedCycleOrder hC).trans h,
    fun h ↦ csSup_le ⟨0, ⊥, isGeneralizedCycle_bot G, generalizedCycleOrder_bot G⟩
      fun _ ⟨C, hC, hk⟩ ↦ hk ▸ h C hC⟩
theorem exists_isGeneralizedCycle_order_eq {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ C : G.Subgraph, IsGeneralizedCycle G C ∧
      generalizedCycleOrder C = maxGeneralizedCycleOrder G := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨C, hC, h⟩ := Nat.sSup_mem
    (s := { k : ℕ | ∃ C : G.Subgraph, IsGeneralizedCycle G C ∧ generalizedCycleOrder C = k })
    ⟨0, ⊥, isGeneralizedCycle_bot G, generalizedCycleOrder_bot G⟩
    ⟨Fintype.card V, fun _ ⟨C, _, h⟩ ↦ h ▸ generalizedCycleOrder_le_card_aux C⟩
  exact ⟨C, hC, h.trans (maxGeneralizedCycleOrder_def G).symm⟩
theorem maxGeneralizedCycleOrder_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxGeneralizedCycleOrder G ≤ Fintype.card V :=
  maxGeneralizedCycleOrder_le_iff.mpr fun C _ ↦ generalizedCycleOrder_le_card_aux C

/-- The number `nc(C)` of cycle components (of order at least `3`) in a generalized cycle `C`. -/
noncomputable def nc {V : Type*} {G : SimpleGraph V} (C : G.Subgraph) : ℕ :=
  ({ K : C.coe.ConnectedComponent | 2 < K.supp.ncard }).ncard
theorem nc_def {V : Type*} {G : SimpleGraph V} (C : G.Subgraph) :
    nc C = ({ K : C.coe.ConnectedComponent | 2 < K.supp.ncard }).ncard := by rfl

/-- The number `nev(C)` of even-order components (edges and even cycles) in `C`. -/
noncomputable def nev {V : Type*} {G : SimpleGraph V} (C : G.Subgraph) : ℕ :=
  ({ K : C.coe.ConnectedComponent | Even K.supp.ncard }).ncard
theorem nev_def {V : Type*} {G : SimpleGraph V} (C : G.Subgraph) :
    nev C = ({ K : C.coe.ConnectedComponent | Even K.supp.ncard }).ncard := by rfl

private lemma ncard_component_neighborSet {V : Type*} {G : SimpleGraph V} (C : G.Subgraph)
    (K : C.coe.ConnectedComponent) (x : K.supp) :
    (K.toSimpleGraph.neighborSet x).ncard = (C.neighborSet x.1.1).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.trans ⟨fun y ↦ ⟨y.1.1, y.2⟩, fun y ↦
    ⟨⟨y.1, (K.mem_supp_congr_adj y.2).mp x.2⟩, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    (C.coeNeighborSetEquiv x.1))
private lemma ncard_neighborSet_eq_of_reachable {V : Type*} {G : SimpleGraph V} {C : G.Subgraph}
    (hC : IsGeneralizedCycle G C) {u v : C.verts} (h : C.coe.Reachable u v) :
    (C.neighborSet u.1).ncard = (C.neighborSet v.1).ncard := by
  obtain ⟨p⟩ := h
  induction p with | nil => rfl | cons h _ ih => exact (hC.ncard_eq_of_adj h).trans ih
private def sigmaSuppEquiv {W : Type*} (H : SimpleGraph W) :
    (Σ K : H.ConnectedComponent, K.supp) ≃ W where
  toFun p := p.2.1; invFun x := ⟨H.connectedComponentMk x, ⟨x, rfl⟩⟩; right_inv _ := rfl
  left_inv := fun ⟨_, ⟨_, h⟩⟩ ↦ by cases (ConnectedComponent.mem_supp_iff _ _).mp h; rfl

private lemma connected_deg_one_iso {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : H.Connected) (hdeg : ∀ v : W, (H.neighborSet v).ncard = 1) :
    Nonempty (H ≃g (⊤ : SimpleGraph (Fin 2))) := by
  classical
  let v₀ : W := hH.nonempty.some; obtain ⟨v₁, hv₁⟩ := Set.ncard_eq_one.mp (hdeg v₀)
  have hadj₀ : H.Adj v₀ v₁ := by rw [← SimpleGraph.mem_neighborSet, hv₁]; rfl
  have hv₀ : H.neighborSet v₁ = {v₀} := (Set.eq_of_subset_of_ncard_le
    (Set.singleton_subset_iff.mpr hadj₀.symm) (by simp [hdeg v₁]) (Set.toFinite _)).symm
  have hwalk : ∀ {a b : W}, H.Walk a b → a = v₀ ∨ a = v₁ → b = v₀ ∨ b = v₁ := fun q ↦ by
    induction q with | nil => exact id | cons hxy _ ih =>
      rintro (rfl | rfl)
      · exact ih (Or.inr <| by simpa [hv₁] using (H.mem_neighborSet _ _).mpr hxy)
      · exact ih (Or.inl <| by simpa [hv₀] using (H.mem_neighborSet _ _).mpr hxy)
  refine ⟨SimpleGraph.Iso.symm ⟨Equiv.ofBijective ![v₀, v₁] ⟨fun a b hab ↦ ?_, fun w ↦ ?_⟩, ?_⟩⟩
  · fin_cases a <;> fin_cases b <;> first
      | rfl | exact absurd hab (H.ne_of_adj hadj₀) | exact absurd hab.symm (H.ne_of_adj hadj₀)
  · rcases hwalk (hH v₀ w).some (Or.inl rfl) with rfl | rfl <;>
      [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  · intro a b; fin_cases a <;> fin_cases b <;> first | (simp; done) |
      exact iff_of_true (by first | exact hadj₀ | exact hadj₀.symm) (by simp)

private lemma cycleGraph_neighborSet_ncard {m : ℕ} (hm : 3 ≤ m) (v : Fin m) :
    ((cycleGraph m).neighborSet v).ncard = 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; simp [SimpleGraph.cycleGraph_degree_three_le]

private lemma connected_deg_two_iso {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : H.Connected) (hdeg : ∀ v : W, (H.neighborSet v).ncard = 2) :
    ∃ m : ℕ, 3 ≤ m ∧ Nonempty (H ≃g cycleGraph m) := by
  classical
  let _ := Fintype.ofFinite W; have hcyc : H.IsCycles := fun v _ ↦ hdeg v
  have hsupp : (H.connectedComponentMk hH.nonempty.some).supp = Set.univ := Set.eq_univ_of_forall
    fun w ↦ ConnectedComponent.eq.mpr (hH.preconnected w _)
  obtain ⟨p, hp, hpv⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := H.connectedComponentMk hH.nonempty.some) (by rw [hsupp]; trivial)
    (Set.nonempty_of_ncard_ne_zero (by rw [hdeg hH.nonempty.some]; omega))
  have hm3 : 3 ≤ p.length := hp.three_le_length
  obtain ⟨f⟩ := (cycleGraph_isContained_iff (by omega : 2 < p.length)).mpr ⟨_, p, hp, rfl⟩
  have hle : Fintype.card W ≤ p.length := (Finset.card_le_card (t := p.support.tail.toFinset)
    fun w _ ↦ List.mem_toFinset.mpr <| by
      have hw : w ∈ p.support := p.mem_verts_toSubgraph.mp (by rw [hpv, hsupp]; trivial)
      cases p with | nil => exact absurd hp.not_nil (by simp) | cons _ q =>
        exact (List.mem_cons.mp hw).elim (· ▸ q.end_mem_support) id).trans
    ((List.toFinset_card_le _).trans (by simp))
  have hcard : Fintype.card (Fin p.length) = Fintype.card W := (Fintype.card_fin _).trans <|
    le_antisymm (by simpa using Fintype.card_le_of_injective f f.injective) hle
  let e := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard⟩)
  refine ⟨p.length, hm3, ⟨SimpleGraph.Iso.symm ⟨e, fun {i j} ↦ ⟨fun hadj ↦ ?_, f.toHom.map_adj⟩⟩⟩⟩
  have hinj : Function.Injective (f : Fin p.length → W) := fun _ _ h ↦ f.injective h
  have heq : f '' (cycleGraph p.length).neighborSet i = H.neighborSet (f i) :=
    Set.eq_of_subset_of_ncard_le (fun _ ⟨k, hk, hkj⟩ ↦ hkj ▸ f.toHom.map_adj hk)
      (by rw [Set.ncard_image_of_injective _ hinj,
        cycleGraph_neighborSet_ncard hm3 i, hdeg (f i)]) (Set.toFinite _)
  obtain ⟨k, hk, hkj⟩ : f j ∈ f '' (cycleGraph p.length).neighborSet i := heq ▸ hadj
  rwa [f.injective hkj] at hk

private lemma isGeneralizedCycle_component_iso {V : Type*} {G : SimpleGraph V} {C : G.Subgraph}
    (hC : IsGeneralizedCycle G C) (K : C.coe.ConnectedComponent) :
    (K.supp.ncard = 2 ∧ Nonempty (K.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 2)))) ∨
      (3 ≤ K.supp.ncard ∧ ∃ m : ℕ, 3 ≤ m ∧ K.supp.ncard = m ∧
        Nonempty (K.toSimpleGraph ≃g cycleGraph m)) := by
  have : Finite C.verts := hC.finite.to_subtype; have : Finite K.supp := inferInstance
  obtain ⟨x₀, hx₀⟩ := K.nonempty_supp
  have hdeg : ∀ x : K.supp, (K.toSimpleGraph.neighborSet x).ncard = (C.neighborSet x₀.1).ncard :=
    fun x ↦ (ncard_component_neighborSet C K x).trans
      (ncard_neighborSet_eq_of_reachable hC (ConnectedComponent.eq.mp (x.2.trans hx₀.symm)))
  rcases hC.ncard_eq_one_or_two x₀.2 with h1 | h2
  · obtain ⟨e⟩ := connected_deg_one_iso K.connected_toSimpleGraph fun x ↦ (hdeg x).trans h1
    exact Or.inl
      ⟨by rw [← Nat.card_coe_set_eq]; exact (Nat.card_congr e.toEquiv).trans (by simp), ⟨e⟩⟩
  · obtain ⟨m, hm3, ⟨e⟩⟩ :=
      connected_deg_two_iso K.connected_toSimpleGraph fun x ↦ (hdeg x).trans h2
    have hcard : K.supp.ncard = m :=
      (Nat.card_coe_set_eq _).symm.trans ((Nat.card_congr e.toEquiv).trans (by simp))
    exact Or.inr ⟨hcard ▸ hm3, m, hm3, hcard, ⟨e⟩⟩

/-! ### 2. Permutation Orientations and Harary's Principal Minor Formula -/

/-- A permutation `τ` on `W` is an **orientation** of a simple graph `H : SimpleGraph W` if `H`
and `{ {u, τ u} }` have the same edges: `H.Adj u v ↔ τ u = v ∨ τ v = u`. -/
def IsGraphOrientation {W : Type*} (H : SimpleGraph W) (τ : Equiv.Perm W) : Prop :=
  ∀ u v : W, H.Adj u v ↔ τ u = v ∨ τ v = u
theorem isGraphOrientation_def {W : Type*} (H : SimpleGraph W) (τ : Equiv.Perm W) :
    IsGraphOrientation H τ ↔ ∀ u v : W, H.Adj u v ↔ τ u = v ∨ τ v = u := by rfl

/-- An orientation of a subgraph `C : G.Subgraph` is an orientation of `C.coe`. -/
def IsOrientation {V : Type*} {G : SimpleGraph V} (C : G.Subgraph) (σ : Equiv.Perm C.verts) :
    Prop := IsGraphOrientation C.coe σ
theorem isOrientation_def {V : Type*} {G : SimpleGraph V} (C : G.Subgraph)
    (σ : Equiv.Perm C.verts) :
    IsOrientation C σ ↔ ∀ u v : C.verts, C.coe.Adj u v ↔ σ u = v ∨ σ v = u := by rfl

private lemma isGraphOrientation_inv_iff {W : Type*} {H : SimpleGraph W} {τ : Equiv.Perm W} :
    IsGraphOrientation H τ⁻¹ ↔ IsGraphOrientation H τ := forall₂_congr fun _ _ ↦ by
  simp only [Equiv.Perm.inv_eq_iff_eq]
  exact iff_congr Iff.rfl ⟨fun h ↦ h.symm.imp Eq.symm Eq.symm, fun h ↦ h.symm.imp Eq.symm Eq.symm⟩
private lemma isGraphOrientation_congr {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) (τ : Equiv.Perm W₁) :
    IsGraphOrientation H₂ (e.toEquiv.permCongr τ) ↔ IsGraphOrientation H₁ τ :=
  (e.toEquiv.forall_congr fun u ↦ e.toEquiv.forall_congr fun v ↦ by
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
    change (H₁.Adj u v ↔ _) ↔ (H₂.Adj (e u) (e v) ↔ _); rw [e.map_adj_iff]).symm
private lemma isGraphOrientation_top_fin2_iff (τ : Equiv.Perm (Fin 2)) :
    IsGraphOrientation (⊤ : SimpleGraph (Fin 2)) τ ↔ τ = Equiv.swap 0 1 := by
  refine ⟨fun h ↦ Equiv.ext fun x ↦ ?_,
    fun h u v ↦ by subst h; fin_cases u <;> fin_cases v <;> decide⟩
  have hdiag : ∀ y, τ y ≠ y := fun y hy ↦ SimpleGraph.irrefl _ ((h y y).mpr (Or.inl hy))
  have hfin : ∀ y : Fin 2, y = 0 ∨ y = 1 := by decide
  fin_cases x <;> [rcases hfin (τ 0) with h0 | h0; rcases hfin (τ 1) with h1 | h1] <;>
    simp_all [hdiag 0, hdiag 1]

private def cycleRotPerm (k : ℕ) : Equiv.Perm (Fin (k + 3)) := Equiv.addRight (1 : Fin (k + 3))
private lemma cycleRotPerm_isGraphOrientation (k : ℕ) :
    IsGraphOrientation (cycleGraph (k + 3)) (cycleRotPerm k) := fun u v ↦ by
  rw [cycleGraph_adj]; simp only [cycleRotPerm, Equiv.coe_addRight]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr ((add_comm v 1).trans (eq_add_of_sub_eq h1).symm))
      (fun h1 ↦ Or.inl ((add_comm u 1).trans (eq_add_of_sub_eq h1).symm)),
    by rintro (rfl | rfl) <;> [right; left] <;> rw [add_sub_cancel_left]⟩

private lemma cycleRotPerm_sign (k : ℕ) :
    Equiv.Perm.sign (cycleRotPerm k) = -(-1 : ℤˣ) ^ (k + 3) := by
  have hpow : ∀ t : ℕ, ((cycleRotPerm k) ^ t) (0 : Fin (k + 3)) =
      ⟨t % (k + 3), Nat.mod_lt _ (by omega)⟩ := fun t ↦ by
    induction t with | zero => rfl | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]; ext
      simp [cycleRotPerm, Fin.val_add, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k + 3)]
  have hcyc : (cycleRotPerm k).IsCycle :=
    (Equiv.Perm.isCycle_iff_sameCycle (x := (0 : Fin (k + 3))) (by simp [cycleRotPerm])).mpr
      fun {y} ↦ ⟨fun _ hy ↦ by simp [cycleRotPerm] at hy, fun _ ↦ ⟨(y.1 : ℤ), by
        rw [zpow_natCast, hpow]; exact Fin.ext (Nat.mod_eq_of_lt y.2)⟩⟩
  rw [hcyc.sign, show (cycleRotPerm k).support = Finset.univ by ext; simp [cycleRotPerm],
    Finset.card_univ, Fintype.card_fin]

private lemma isGraphOrientation_cycleGraph_iff (k : ℕ) (τ : Equiv.Perm (Fin (k + 3))) :
    IsGraphOrientation (cycleGraph (k + 3)) τ ↔ τ = cycleRotPerm k ∨ τ = (cycleRotPerm k)⁻¹ := by
  have h2ne0 : (1 : Fin (k + 3)) + 1 ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < k + 3)] at hv
  have hfwd : ∀ τ' : Equiv.Perm (Fin (k + 3)), IsGraphOrientation (cycleGraph (k + 3)) τ' →
      τ' 0 = 1 → τ' = cycleRotPerm k := fun τ' h h01 ↦ Equiv.ext fun x ↦ by
    suffices ∀ t : ℕ, (ht : t < k + 3) → τ' ⟨t, ht⟩ = ⟨t, ht⟩ + 1 from this x.1 x.2
    intro t ht; induction t with | zero => simpa using h01 | succ t ih =>
      rw [show (⟨t + 1, ht⟩ : Fin (k + 3)) = ⟨t, by omega⟩ + 1 from Fin.ext <| by
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k + 3), Nat.mod_eq_of_lt ht]]
      refine ((h _ _).mp (by
        rw [← mem_neighborSet, cycleGraph_neighborSet]; right; rfl)).resolve_right fun h' ↦ ?_
      have h2 := congrArg (· - ⟨t, by omega⟩) (τ'.injective (h'.trans (ih (by omega)).symm))
      exact h2ne0 (by rwa [add_assoc, add_sub_cancel_left, sub_self] at h2)
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (· ▸ cycleRotPerm_isGraphOrientation k)
    (· ▸ isGraphOrientation_inv_iff.mpr (cycleRotPerm_isGraphOrientation k))⟩
  have hm : τ 0 ∈ (cycleGraph (k + 3)).neighborSet 0 := (h 0 (τ 0)).mpr (Or.inl rfl)
  rw [SimpleGraph.cycleGraph_neighborSet] at hm
  rcases (by simpa [or_comm] using hm : τ 0 = 1 ∨ τ 0 = -1) with h01 | h0n1
  · exact Or.inl (hfwd τ h h01)
  · have h10 : τ 1 = 0 := ((h 0 1).mp (by
        rw [← mem_neighborSet, cycleGraph_neighborSet]; right; rfl)).resolve_left fun h0' ↦
      h2ne0 <| by have := congrArg (· + 1) (h0'.symm.trans h0n1); rwa [neg_add_cancel] at this
    exact Or.inr <| inv_injective ((hfwd τ⁻¹ (isGraphOrientation_inv_iff.mpr h)
      (Equiv.Perm.inv_eq_iff_eq.mpr h10.symm)).trans (inv_inv _).symm)

private lemma cycleRotPerm_ne_inv (k : ℕ) : cycleRotPerm k ≠ (cycleRotPerm k)⁻¹ := fun h ↦ by
  have hv := congrArg Fin.val ((congrArg (· + 1)
    (by simpa [cycleRotPerm] using congrArg (· 0) h : (1 : Fin (k + 3)) = -1)).trans
    (neg_add_cancel 1))
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < k + 3)] at hv

/-- Every permutation `σ : Perm S` supported on `G` determines a generalized cycle
`subgraphOfPerm G S σ hσ` of `G` on vertex set `S`. -/
def subgraphOfPerm {V : Type*} (G : SimpleGraph V) (S : Finset V) (σ : Equiv.Perm S)
    (hσ : ∀ x : S, G.Adj x.1 (σ x).1) : G.Subgraph where
  verts := (S : Set V)
  Adj u v := ∃ (hu : u ∈ S) (hv : v ∈ S), σ ⟨u, hu⟩ = ⟨v, hv⟩ ∨ σ ⟨v, hv⟩ = ⟨u, hu⟩
  adj_sub := by
    rintro u v ⟨hu, hv, h | h⟩
    · rw [← show (σ ⟨u, hu⟩).1 = v from congrArg Subtype.val h]; exact hσ ⟨u, hu⟩
    · rw [← show (σ ⟨v, hv⟩).1 = u from congrArg Subtype.val h]; exact (hσ ⟨v, hv⟩).symm
  edge_vert := fun ⟨hu, _⟩ ↦ hu; symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩
@[simp] theorem subgraphOfPerm_verts {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (σ : Equiv.Perm S) (hσ : ∀ x : S, G.Adj x.1 (σ x).1) :
    (subgraphOfPerm G S σ hσ).verts = (S : Set V) := by rfl
theorem subgraphOfPerm_adj {V : Type*} {G : SimpleGraph V} {S : Finset V} {σ : Equiv.Perm S}
    (hσ : ∀ x : S, G.Adj x.1 (σ x).1) {u v : V} :
    (subgraphOfPerm G S σ hσ).Adj u v ↔
      ∃ (hu : u ∈ S) (hv : v ∈ S), σ ⟨u, hu⟩ = ⟨v, hv⟩ ∨ σ ⟨v, hv⟩ = ⟨u, hu⟩ := by rfl

private lemma neighborSet_subgraphOfPerm {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {σ : Equiv.Perm S} (hσ : ∀ x : S, G.Adj x.1 (σ x).1) {u : V} (hu : u ∈ S) :
    (subgraphOfPerm G S σ hσ).neighborSet u = {(σ ⟨u, hu⟩).1, (σ⁻¹ ⟨u, hu⟩).1} := by
  ext w; simp only [Subgraph.mem_neighborSet, subgraphOfPerm_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.elim (fun h1 ↦ Or.inl (congrArg Subtype.val h1.symm))
      (fun h1 ↦ Or.inr (congrArg (fun z : S ↦ z.1) (Equiv.Perm.eq_inv_iff_eq.mpr h1))),
    by rintro (rfl | rfl) <;> [exact ⟨hu, (σ ⟨u, hu⟩).2, Or.inl rfl⟩;
        exact ⟨hu, (σ⁻¹ ⟨u, hu⟩).2, Or.inr (by simp)⟩]⟩

theorem isGeneralizedCycle_subgraphOfPerm {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {σ : Equiv.Perm S} (hσ : ∀ x : S, G.Adj x.1 (σ x).1) :
    IsGeneralizedCycle G (subgraphOfPerm G S σ hσ) := by
  classical
  have hcard : ∀ {u : V} (hu : u ∈ S), ((subgraphOfPerm G S σ hσ).neighborSet u).ncard =
      if σ (σ ⟨u, hu⟩) = ⟨u, hu⟩ then 1 else 2 := fun {u} hu ↦ by
    rw [neighborSet_subgraphOfPerm hσ hu]; split_ifs with h2
    · rw [congrArg Subtype.val (Equiv.Perm.eq_inv_iff_eq.mpr h2), Set.pair_eq_singleton,
        Set.ncard_singleton]
    · exact Set.ncard_pair fun heq ↦ h2 (Equiv.Perm.eq_inv_iff_eq.mp (Subtype.ext heq))
  have hadj_iff : ∀ {a b : S}, σ a = b → (σ (σ a) = a ↔ σ (σ b) = b) := fun {a b} h ↦ by
    rw [← h]; exact ⟨fun h' ↦ by rw [h'], fun h' ↦ σ.injective (by simpa using h')⟩
  refine (isGeneralizedCycle_def _ _).mpr ⟨S.finite_toSet, fun u hu ↦ ?_, fun u v hadj ↦ ?_⟩
  · rw [subgraphOfPerm_verts] at hu; rw [hcard hu]; split_ifs <;> [left; right] <;> rfl
  · obtain ⟨hu, hv, huv | huv⟩ := (subgraphOfPerm_adj hσ).mp hadj <;> rw [hcard hu, hcard hv]
    · simp [hadj_iff huv]
    · simp [← hadj_iff huv]

private lemma orientation_mem_supp_iff {V : Type*} {G : SimpleGraph V} {C : G.Subgraph}
    {σ : Equiv.Perm C.verts} (hσ : IsOrientation C σ) (K : C.coe.ConnectedComponent)
    (x : C.verts) : σ x ∈ K.supp ↔ x ∈ K.supp :=
  K.mem_supp_congr_adj ((hσ x (σ x)).mpr (Or.inl rfl)).symm
private lemma orientation_iff_forall_component {V : Type*} {G : SimpleGraph V} (C : G.Subgraph)
    (σ : Equiv.Perm C.verts) : IsOrientation C σ ↔
      (∀ (K : C.coe.ConnectedComponent) (x : C.verts), σ x ∈ K.supp ↔ x ∈ K.supp) ∧
        ∀ (K : C.coe.ConnectedComponent) (hK : ∀ x : C.verts, σ x ∈ K.supp ↔ x ∈ K.supp),
          IsGraphOrientation K.toSimpleGraph (σ.subtypePerm hK) := by
  refine ⟨fun hσ ↦ ⟨orientation_mem_supp_iff hσ, fun K _ u v ↦ ?_⟩, fun ⟨hstab, hcomp⟩ u v ↦ ?_⟩
  · simp only [ConnectedComponent.toSimpleGraph, SimpleGraph.induce_adj,
      Equiv.Perm.subtypePerm_apply, Subtype.ext_iff]
    exact (hσ u.1 v.1).trans (by simp [Subtype.ext_iff])
  · refine ⟨fun hadj ↦ ?_, fun h ↦ h.elim
        (fun h1 ↦ h1 ▸ (hcomp (C.coe.connectedComponentMk u) (hstab _) ⟨u, rfl⟩
          ⟨σ u, (hstab _ _).mpr rfl⟩).mpr (Or.inl rfl))
        (fun h1 ↦ h1 ▸ (hcomp (C.coe.connectedComponentMk v) (hstab _)
          ⟨σ v, (hstab _ _).mpr rfl⟩ ⟨v, rfl⟩).mpr (Or.inr rfl))⟩
    have hiff := hcomp (C.coe.connectedComponentMk u) (hstab _) ⟨u, rfl⟩ ⟨v,
      (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.sound hadj.reachable).symm⟩
    simpa [ConnectedComponent.toSimpleGraph, Equiv.Perm.subtypePerm_apply, Subtype.ext_iff] using
      hiff.mp hadj

private lemma sign_perm_of_stab {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [Fintype H.ConnectedComponent] (σ : Equiv.Perm W)
    (hstab : ∀ (K : H.ConnectedComponent) (x : W), σ x ∈ K.supp ↔ x ∈ K.supp) :
    Equiv.Perm.sign σ = ∏ K : H.ConnectedComponent,
      let _ : Fintype K.supp := Fintype.ofFinite K.supp
      let _ : DecidableEq K.supp := Classical.decEq K.supp
      Equiv.Perm.sign (σ.subtypePerm (hstab K)) := by
  classical
  let f : H.ConnectedComponent → Equiv.Perm W :=
    fun K ↦ Equiv.Perm.ofSubtype (σ.subtypePerm (hstab K))
  have hc : ((Finset.univ : Finset H.ConnectedComponent) : Set H.ConnectedComponent).Pairwise
      (fun a b ↦ Commute (f a) (f b)) := fun K₁ _ K₂ _ hne ↦ Equiv.Perm.Disjoint.commute fun x ↦
    if h1 : x ∈ K₁.supp then Or.inr (Equiv.Perm.ofSubtype_apply_of_not_mem _ fun h2 ↦
      hne (ConnectedComponent.eq_of_common_vertex h1 h2))
    else Or.inl (Equiv.Perm.ofSubtype_apply_of_not_mem _ h1)
  have hprod : ∀ (s : Finset H.ConnectedComponent) (hs : (s : Set H.ConnectedComponent).Pairwise
      (fun a b ↦ Commute (f a) (f b))) (x : W),
      (s.noncommProd f hs) x = if H.connectedComponentMk x ∈ s then σ x else x := fun s hs x ↦ by
    induction s using Finset.induction with | empty => simp | @insert K s hKs ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hKs, Equiv.Perm.mul_apply,
        ih (hs.mono (Finset.subset_insert K s))]
      by_cases hxK : H.connectedComponentMk x = K
      · simp only [Finset.mem_insert, hxK, hKs, ↓reduceIte, or_false]
        exact Equiv.Perm.ofSubtype_apply_of_mem _ ((ConnectedComponent.mem_supp_iff _ _).mpr hxK)
      · have hnot : x ∉ K.supp := fun hm ↦ hxK ((ConnectedComponent.mem_supp_iff _ _).mp hm)
        rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ (by
          by_cases hxs : H.connectedComponentMk x ∈ s <;> simp [hxs, hstab K x, hnot])]
        simp [Finset.mem_insert, hxK]
  conv_lhs => rw [show σ = Finset.univ.noncommProd f hc from Equiv.ext fun x ↦ by
    simp [hprod Finset.univ hc x]]
  rw [Finset.map_noncommProd, Finset.noncommProd_eq_prod]
  exact Finset.prod_congr rfl fun K _ ↦ by
    convert Equiv.Perm.sign_ofSubtype (σ.subtypePerm (hstab K))

private noncomputable def orientationsEquiv {V : Type*} {G : SimpleGraph V} (C : G.Subgraph) :
    { σ : Equiv.Perm C.verts // IsOrientation C σ } ≃
      ∀ K : C.coe.ConnectedComponent,
        { τ : Equiv.Perm K.supp // IsGraphOrientation K.toSimpleGraph τ } where
  toFun σ K := ⟨σ.1.subtypePerm (orientation_mem_supp_iff σ.2 K),
    ((orientation_iff_forall_component C σ.1).mp σ.2).2 K _⟩
  invFun f := by
    classical
    let σ' : Equiv.Perm C.verts :=
      (sigmaSuppEquiv C.coe).permCongr (Equiv.sigmaCongrRight fun K ↦ (f K).1)
    refine ⟨σ', (orientation_iff_forall_component C σ').mpr ⟨fun K x ↦ ?_, fun K hK ↦ ?_⟩⟩
    · have hmem := ((f (C.coe.connectedComponentMk x)).1 ⟨x, rfl⟩).2
      exact ⟨fun h1 ↦ (ConnectedComponent.mem_supp_iff _ _).mpr
        (ConnectedComponent.eq_of_common_vertex h1 hmem).symm,
        fun h1 ↦ (ConnectedComponent.mem_supp_iff _ _).mp h1 ▸ hmem⟩
    · rw [show σ'.subtypePerm hK = (f K).1 from Equiv.ext fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        cases (ConnectedComponent.mem_supp_iff _ _).mp hx; rfl]
      exact (f K).2
  left_inv _ := Subtype.ext (Equiv.ext fun _ ↦ rfl)
  right_inv _ := funext fun K ↦ Subtype.ext (Equiv.ext fun ⟨x, hx⟩ ↦ Subtype.ext <| by
    cases (ConnectedComponent.mem_supp_iff _ _).mp hx; rfl)
private def orientationIsoEquiv {W₁ W₂ : Type*} (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂)
    (e : H₁ ≃g H₂) : { τ : Equiv.Perm W₁ // IsGraphOrientation H₁ τ } ≃
      { τ : Equiv.Perm W₂ // IsGraphOrientation H₂ τ } where
  toFun τ := ⟨e.toEquiv.permCongr τ.1, (isGraphOrientation_congr e τ.1).mpr τ.2⟩
  invFun τ := ⟨e.toEquiv.symm.permCongr τ.1, (isGraphOrientation_congr e.symm τ.1).mpr τ.2⟩
  left_inv _ := Subtype.ext (Equiv.ext fun _ ↦ by
    simp only [Equiv.permCongr_apply]; erw [e.symm_apply_apply, e.symm_apply_apply])
  right_inv _ := Subtype.ext (Equiv.ext fun _ ↦ by
    simp only [Equiv.permCongr_apply]; erw [e.apply_symm_apply, e.apply_symm_apply])

private lemma component_orientation_card_and_sign {V : Type*} {G : SimpleGraph V} {C : G.Subgraph}
    (hC : IsGeneralizedCycle G C) (K : C.coe.ConnectedComponent) :
    (Nat.card { τ : Equiv.Perm K.supp // IsGraphOrientation K.toSimpleGraph τ } =
      if 2 < K.supp.ncard then 2 else 1) ∧
    (∀ τ : Equiv.Perm K.supp, IsGraphOrientation K.toSimpleGraph τ →
      let _ : Finite C.verts := hC.finite.to_subtype; let _ : Finite K.supp := Subtype.finite
      let _ : Fintype K.supp := Fintype.ofFinite K.supp
      let _ : DecidableEq K.supp := Classical.decEq K.supp
      Equiv.Perm.sign τ = if Even K.supp.ncard then -1 else 1) := by
  classical
  have : Finite C.verts := hC.finite.to_subtype; have : Finite K.supp := Subtype.finite
  let _ := Fintype.ofFinite K.supp
  rcases isGeneralizedCycle_component_iso hC K with ⟨hk2, ⟨e⟩⟩ | ⟨_, m, hm3, hkm, ⟨e⟩⟩
  · have : Unique { τ : Equiv.Perm (Fin 2) // IsGraphOrientation (⊤ : SimpleGraph (Fin 2)) τ } :=
      ⟨⟨Equiv.swap 0 1, (isGraphOrientation_top_fin2_iff _).mpr rfl⟩,
        fun τ ↦ Subtype.ext ((isGraphOrientation_top_fin2_iff τ.1).mp τ.2)⟩
    refine ⟨by rw [ite_eq_right_iff.mpr (by omega)]
               exact (Nat.card_congr (orientationIsoEquiv _ _ e)).trans Nat.card_unique,
      fun τ hτ ↦ by
        dsimp only; rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hk2 ▸ by decide) hn]
        convert (Equiv.Perm.sign_permCongr e.toEquiv τ).symm.trans <| by
          rw [(isGraphOrientation_top_fin2_iff _).mp ((isGraphOrientation_congr e _).mpr hτ),
            Equiv.Perm.sign_swap (by decide)]⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm3
    have hrot := cycleRotPerm_isGraphOrientation k
    let heqv : { τ : Equiv.Perm (Fin (k + 3)) //
        IsGraphOrientation (cycleGraph (k + 3)) τ } ≃ Bool :=
      ⟨fun τ ↦ decide (τ.1 = cycleRotPerm k),
        fun b ↦ if b then ⟨cycleRotPerm k, hrot⟩ else
          ⟨(cycleRotPerm k)⁻¹, isGraphOrientation_inv_iff.mpr hrot⟩,
        fun τ ↦ by rcases (isGraphOrientation_cycleGraph_iff k τ.1).mp τ.2 with h | h <;>
          exact Subtype.ext (by simp [h, (cycleRotPerm_ne_inv k).symm]),
        fun b ↦ by cases b <;> simp [(cycleRotPerm_ne_inv k).symm]⟩
    refine ⟨by rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
               exact (Nat.card_congr ((orientationIsoEquiv _ _ e).trans heqv)).trans
                 (by rw [Nat.card_eq_fintype_card, Fintype.card_bool]),
      fun τ hτ ↦ by
        dsimp only
        have h2 : Equiv.Perm.sign (e.toEquiv.permCongr τ) = -(-1 : ℤˣ) ^ (k + 3) :=
          ((isGraphOrientation_cycleGraph_iff k _).mp
            ((isGraphOrientation_congr e _).mpr hτ)).elim (· ▸ cycleRotPerm_sign k) fun h ↦ by
              rw [h, Equiv.Perm.sign_inv]; exact cycleRotPerm_sign k
        have hsgn : Equiv.Perm.sign (e.toEquiv.permCongr τ) =
            if Even K.supp.ncard then -1 else 1 := by
          rw [h2, hkm]; rcases Nat.even_or_odd (k + 3) with hev | hod
          · simp [hev, hev.neg_one_pow]
          · simp [Nat.not_even_iff_odd.mpr hod, hod.neg_one_pow]
        convert (Equiv.Perm.sign_permCongr e.toEquiv τ).symm.trans hsgn⟩

theorem card_orientations {V : Type*} {G : SimpleGraph V} {C : G.Subgraph}
    (hC : IsGeneralizedCycle G C) :
    let _ : Finite C.verts := hC.finite.to_subtype
    let _ : Fintype C.verts := Fintype.ofFinite C.verts
    Nat.card { σ : Equiv.Perm C.verts // IsOrientation C σ } = 2 ^ nc C := by
  classical
  dsimp only; have : Finite C.verts := hC.finite.to_subtype; let _ := Fintype.ofFinite C.verts
  rw [Nat.card_congr (orientationsEquiv C), Nat.card_pi]
  simp_rw [fun K ↦ (component_orientation_card_and_sign hC K).1, Finset.prod_ite,
    Finset.prod_const_one, mul_one, Finset.prod_const, nc_def, Set.ncard_eq_toFinset_card']
  congr 2; ext K; simp

theorem sign_orientation {V : Type*} {G : SimpleGraph V} {C : G.Subgraph}
    (hC : IsGeneralizedCycle G C) {σ : Equiv.Perm C.verts} (hσ : IsOrientation C σ) :
    let _ : Finite C.verts := hC.finite.to_subtype
    let _ : Fintype C.verts := Fintype.ofFinite C.verts
    let _ : DecidableEq C.verts := Classical.decEq C.verts
    Equiv.Perm.sign σ = (-1 : ℤˣ) ^ nev C := by
  classical
  dsimp only; have : Finite C.verts := hC.finite.to_subtype
  let _ := Fintype.ofFinite C.verts; let _ := Classical.decEq C.verts
  have hstab := orientation_mem_supp_iff hσ; rw [sign_perm_of_stab σ hstab]
  simp_rw [fun K : C.coe.ConnectedComponent ↦ show (let _ := Fintype.ofFinite K.supp
      let _ := Classical.decEq K.supp; Equiv.Perm.sign (σ.subtypePerm (hstab K))) =
        if Even K.supp.ncard then -1 else 1 from by
    convert (component_orientation_card_and_sign hC K).2 (σ.subtypePerm (hstab K))
      (((orientation_iff_forall_component C σ).mp hσ).2 K (hstab K))]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, nev_def,
    Set.ncard_eq_toFinset_card']
  congr 2; ext K; simp

private lemma prod_orientation_eq_of_isSymm {V R : Type*} [CommRing R] {G : SimpleGraph V}
    {C : G.Subgraph} (hC : IsGeneralizedCycle G C) [Fintype C.verts] {A : Matrix V V R}
    (hA : A.IsSymm) {σ₁ σ₂ : Equiv.Perm C.verts} (hσ₁ : IsOrientation C σ₁)
    (hσ₂ : IsOrientation C σ₂) :
    ∏ v : C.verts, A v.1 (σ₁ v).1 = ∏ v : C.verts, A v.1 (σ₂ v).1 := by
  classical
  have hsplit : ∀ q : { σ : Equiv.Perm C.verts // IsOrientation C σ },
      ∏ v : C.verts, A v.1 (q.1 v).1 = ∏ K : C.coe.ConnectedComponent,
        ∏ x : K.supp, A x.1.1 (((orientationsEquiv C q K).1) x).1.1 := fun q ↦ by
    rw [← Equiv.prod_comp (sigmaSuppEquiv C.coe), Fintype.prod_sigma]; rfl
  rw [hsplit ⟨σ₁, hσ₁⟩, hsplit ⟨σ₂, hσ₂⟩]; refine Finset.prod_congr rfl fun K _ ↦ ?_
  let f₁ := (orientationsEquiv C ⟨σ₁, hσ₁⟩) K; let f₂ := (orientationsEquiv C ⟨σ₂, hσ₂⟩) K
  change ∏ x : K.supp, A x.1.1 (f₁.1 x).1.1 = ∏ x : K.supp, A x.1.1 (f₂.1 x).1.1
  rcases isGeneralizedCycle_component_iso hC K with ⟨_, ⟨iso⟩⟩ | ⟨_, m, hm3, _, ⟨iso⟩⟩
  · have he : ∀ f : { τ : Equiv.Perm K.supp // IsGraphOrientation K.toSimpleGraph τ },
        iso.toEquiv.permCongr f.1 = Equiv.swap 0 1 := fun f ↦
      (isGraphOrientation_top_fin2_iff _).mp ((isGraphOrientation_congr iso f.1).mpr f.2)
    rw [iso.toEquiv.permCongr.injective ((he f₁).trans (he f₂).symm)]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm3
    have hinv : ∀ τ : Equiv.Perm K.supp,
        ∏ x : K.supp, A x.1.1 (τ⁻¹ x).1.1 = ∏ x : K.supp, A x.1.1 (τ x).1.1 := fun τ ↦ by
      rw [← Equiv.prod_comp τ]; exact Finset.prod_congr rfl fun x _ ↦ by
        change A (τ x).1.1 (τ.symm (τ x)).1.1 = _; rw [τ.symm_apply_apply, hA.apply]
    have hnorm : ∀ f : { τ : Equiv.Perm K.supp // IsGraphOrientation K.toSimpleGraph τ },
        ∏ x : K.supp, A x.1.1 (f.1 x).1.1 =
          ∏ x : K.supp, A x.1.1 (iso.toEquiv.symm.permCongr (cycleRotPerm k) x).1.1 := fun f ↦ by
      rcases (isGraphOrientation_cycleGraph_iff k _).mp
          ((isGraphOrientation_congr iso f.1).mpr f.2) with h | h
      · rw [show f.1 = iso.toEquiv.symm.permCongr (cycleRotPerm k) from
          iso.toEquiv.permCongr.injective (by rw [h]; ext x; simp [Equiv.permCongr_apply])]
      · rw [← hinv f.1, show f.1⁻¹ = iso.toEquiv.symm.permCongr (cycleRotPerm k) from
          iso.toEquiv.permCongr.injective (by
            rw [show iso.toEquiv.permCongr f.1⁻¹ = (iso.toEquiv.permCongr f.1)⁻¹ from
              Equiv.ext fun _ ↦ rfl, h]
            ext x; simp [Equiv.permCongr_apply])]
    exact (hnorm f₁).trans (hnorm f₂).symm

/-- The sum $S_k(A)$ of all order-`k` principal minors of a finite matrix `A`. -/
noncomputable def sumPrincipalMinors {V R : Type*} [Fintype V] [CommRing R]
    (A : Matrix V V R) (k : ℕ) : R :=
  let _ : DecidableEq V := Classical.decEq V
  ∑ s ∈ Finset.univ.powersetCard k, (A.submatrix (Subtype.val : s → V) Subtype.val).det
theorem sumPrincipalMinors_def {V R : Type*} [Fintype V] [CommRing R] (A : Matrix V V R) (k : ℕ) :
    sumPrincipalMinors A k = let _ : DecidableEq V := Classical.decEq V
      ∑ s ∈ Finset.univ.powersetCard k, (A.submatrix (Subtype.val : s → V) Subtype.val).det :=
  by rfl

theorem sumPrincipalMinors_card_eq_det {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) : sumPrincipalMinors A (Fintype.card V) = A.det := by
  rw [sumPrincipalMinors_def]
  have hdec : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _; dsimp only
  rw [hdec, Finset.sum_eq_single Finset.univ (fun s hs hne ↦ absurd
      (Finset.eq_univ_of_card s (Finset.mem_powersetCard.mp hs).2) hne)
    (fun h ↦ absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_univ⟩) h)]
  convert Matrix.det_submatrix_equiv_self
    ⟨Subtype.val, fun v ↦ ⟨v, Finset.mem_univ v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ A

/-- The finite set of generalized cycles of `G` of order `k`. -/
noncomputable def genCyclesOfOrder {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Finset G.Subgraph :=
  let _ : Finite G.Subgraph := Finite.of_injective (fun C : G.Subgraph ↦ (C.verts, C.Adj))
    fun C₁ C₂ h ↦ by
      cases C₁; cases C₂; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
  (Set.toFinite
    { C : G.Subgraph | IsGeneralizedCycle G C ∧ generalizedCycleOrder C = k }).toFinset
theorem mem_genCyclesOfOrder_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {C : G.Subgraph} :
    C ∈ genCyclesOfOrder G k ↔ IsGeneralizedCycle G C ∧ generalizedCycleOrder C = k := by
  rw [genCyclesOfOrder, Set.Finite.mem_toFinset]; rfl

/-- A canonical orientation of any generalized cycle `C`, used in Harary's formula. -/
noncomputable def repOrientation {V : Type*} {G : SimpleGraph V} {C : G.Subgraph}
    (hC : IsGeneralizedCycle G C) : Equiv.Perm C.verts :=
  let _ : Finite C.verts := hC.finite.to_subtype; let _ : Fintype C.verts := Fintype.ofFinite _
  (@Nonempty.some { σ : Equiv.Perm C.verts // IsOrientation C σ }
    (Nat.card_pos_iff.mp (by rw [card_orientations hC]; positivity)).1).1
theorem isOrientation_repOrientation {V : Type*} {G : SimpleGraph V} {C : G.Subgraph}
    (hC : IsGeneralizedCycle G C) : IsOrientation C (repOrientation hC) :=
  let _ : Finite C.verts := hC.finite.to_subtype; let _ : Fintype C.verts := Fintype.ofFinite _
  (@Nonempty.some { σ : Equiv.Perm C.verts // IsOrientation C σ }
    (Nat.card_pos_iff.mp (by rw [card_orientations hC]; positivity)).1).2

private def subgraphOfPermEquiv {V : Type*} (G : SimpleGraph V) (s : Finset V) (σ : Equiv.Perm s)
    (hσ : ∀ x : s, G.Adj x.1 (σ x).1) : s ≃ (subgraphOfPerm G s σ hσ).verts :=
  ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
private lemma permP_ext {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {p₁ p₂ : Σ s : { s : Finset V // s.card = k },
      { σ : Equiv.Perm s.1 // ∀ x : s.1, G.Adj x.1 (σ x).1 }} (hs : p₁.1.1 = p₂.1.1)
    (hpt : ∀ v h₁ h₂, (p₁.2.1 ⟨v, h₁⟩).1 = (p₂.2.1 ⟨v, h₂⟩).1) : p₁ = p₂ := by
  rcases p₁ with ⟨⟨s₁, _⟩, ⟨σ₁, _⟩⟩; rcases p₂ with ⟨⟨s₂, _⟩, ⟨σ₂, _⟩⟩; dsimp at hs; subst hs
  congr 1; exact Subtype.ext (Equiv.ext fun ⟨v, hv⟩ ↦ Subtype.ext (hpt v hv hv))
private lemma permQ_ext {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {q₁ q₂ : Σ C : { C : G.Subgraph // C ∈ genCyclesOfOrder G k },
      { σ : Equiv.Perm C.1.verts // IsOrientation C.1 σ }} (hC : q₁.1.1 = q₂.1.1)
    (hpt : ∀ v h₁ h₂, (q₁.2.1 ⟨v, h₁⟩).1 = (q₂.2.1 ⟨v, h₂⟩).1) : q₁ = q₂ := by
  rcases q₁ with ⟨⟨C₁, _⟩, ⟨σ₁, _⟩⟩; rcases q₂ with ⟨⟨C₂, _⟩, ⟨σ₂, _⟩⟩; dsimp at hC; subst hC
  congr 1; exact Subtype.ext (Equiv.ext fun ⟨v, hv⟩ ↦ Subtype.ext (hpt v hv hv))

private noncomputable def permSubgraphEquiv {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (Σ s : { s : Finset V // s.card = k },
      { σ : Equiv.Perm s.1 // ∀ x : s.1, G.Adj x.1 (σ x).1 }) ≃
    (Σ C : { C : G.Subgraph // C ∈ genCyclesOfOrder G k },
      { σ : Equiv.Perm C.1.verts // IsOrientation C.1 σ }) where
  toFun := fun ⟨⟨s, hs⟩, ⟨σ, hσ⟩⟩ ↦
    let C := subgraphOfPerm G s σ hσ; let e := subgraphOfPermEquiv G s σ hσ
    ⟨⟨C, mem_genCyclesOfOrder_iff.mpr ⟨isGeneralizedCycle_subgraphOfPerm hσ, by
      rw [generalizedCycleOrder_def, subgraphOfPerm_verts, Set.ncard_coe_finset]; exact hs⟩⟩,
      ⟨e.permCongr σ, fun u v ↦ by
        change C.Adj u.1 v.1 ↔ e (σ (e.symm u)) = v ∨ e (σ (e.symm v)) = u
        rw [subgraphOfPerm_adj hσ]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.imp (fun h1 ↦ Subtype.ext (congrArg Subtype.val h1))
            (fun h1 ↦ Subtype.ext (congrArg Subtype.val h1)),
          by rintro (rfl | rfl) <;> [exact ⟨u.2, (σ (e.symm u)).2, Or.inl rfl⟩;
            exact ⟨(σ (e.symm v)).2, v.2, Or.inr rfl⟩]⟩⟩⟩
  invFun := fun ⟨⟨C, hCmem⟩, ⟨σ, hσ⟩⟩ ↦
    let _ := Classical.propDecidable; let s := C.verts.toFinset
    let e : s ≃ C.verts := ⟨fun x ↦ ⟨x.1, Set.mem_toFinset.mp x.2⟩,
      fun x ↦ ⟨x.1, Set.mem_toFinset.mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    ⟨⟨s, by rw [← Set.ncard_coe_finset, Set.coe_toFinset, ← generalizedCycleOrder_def,
        (mem_genCyclesOfOrder_iff.mp hCmem).2]⟩,
      ⟨e.symm.permCongr σ, fun x ↦ C.adj_sub ((hσ (e x) (σ (e x))).mpr (Or.inl rfl))⟩⟩
  left_inv := fun ⟨⟨s, _⟩, ⟨σ, _⟩⟩ ↦ permP_ext (by simp) fun _ _ _ ↦ by simp [subgraphOfPermEquiv]
  right_inv := fun ⟨⟨C, _⟩, ⟨σ, hσ⟩⟩ ↦ permQ_ext (Subgraph.ext (by simp) <| funext₂ fun u w ↦
    propext <| by
      simp only [subgraphOfPerm_adj, Set.mem_toFinset]
      exact ⟨fun ⟨hu, hw, h⟩ ↦ (hσ ⟨u, hu⟩ ⟨w, hw⟩).mpr (h.imp
          (fun h1 ↦ Subtype.ext (by simpa using congrArg Subtype.val h1))
          (fun h1 ↦ Subtype.ext (by simpa using congrArg Subtype.val h1))),
        fun hadj ↦ ⟨C.edge_vert hadj, C.edge_vert hadj.symm,
          ((hσ ⟨u, C.edge_vert hadj⟩ ⟨w, C.edge_vert hadj.symm⟩).mp hadj).imp
            (fun h1 ↦ Subtype.ext (by simpa using congrArg Subtype.val h1))
            (fun h1 ↦ Subtype.ext (by simpa using congrArg Subtype.val h1))⟩⟩)
    fun _ _ _ ↦ by simp [subgraphOfPermEquiv]

/-- **Harary's formula (`eq:gencyc`)**: for any hollow symmetric matrix `A` supported on `G`,
the sum $S_k(A)$ of all order-`k` principal minors equals the signed weighted sum over
generalized cycles of order `k`. -/
theorem sumPrincipalMinors_eq_sum_generalizedCycles {V R : Type*} [Fintype V] [CommRing R]
    {G : SimpleGraph V} {A : Matrix V V R} (hSymm : A.IsSymm) (hHol : IsHollow A)
    (hSupp : ∀ i j, i ≠ j → A i j ≠ 0 → G.Adj i j) (k : ℕ) :
    sumPrincipalMinors A k =
      ∑ C ∈ (genCyclesOfOrder G k).attach,
        let hC : IsGeneralizedCycle G C.1 := (mem_genCyclesOfOrder_iff.mp C.2).1
        let _ : Finite C.1.verts := hC.finite.to_subtype
        let _ : Fintype C.1.verts := Fintype.ofFinite C.1.verts
        (-1 : R) ^ nev C.1 * (2 : R) ^ nc C.1 *
          ∏ v : C.1.verts, A v.1 (repOrientation hC v).1 := by
  classical
  rw [sumPrincipalMinors_def]
  have hdet_sub : ∀ s : Finset V, (A.submatrix (Subtype.val : s → V) Subtype.val).det =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm s ↦ ∀ x : s, G.Adj x.1 (σ x).1),
        (Equiv.Perm.sign σ : R) * ∏ x : s, A x.1 (σ x).1 := fun s ↦ by
    rw [Matrix.det_apply', ← Finset.sum_subset (Finset.filter_subset
        (fun σ : Equiv.Perm s ↦ ∀ x : s, G.Adj x.1 (σ x).1) Finset.univ)]
    · exact Finset.sum_congr rfl fun σ _ ↦ congrArg _
        (Finset.prod_congr rfl fun x _ ↦ by simp [hSymm.apply (σ x).1 x.1])
    · intro σ _ hσ
      obtain ⟨x, hx⟩ := not_forall.mp fun hf ↦ hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
      rw [Finset.prod_eq_zero (Finset.mem_univ x) (by simpa using (if heq : (σ x).1 = x.1 then
        heq ▸ isHollow_iff.mp hHol x.1 else
          not_ne_iff.mp fun hne ↦ hx (hSupp _ _ heq hne).symm : A (σ x).1 x.1 = 0)), mul_zero]
  simp_rw [hdet_sub]; let P := Σ s : { s : Finset V // s.card = k },
    { σ : Equiv.Perm s.1 // ∀ x : s.1, G.Adj x.1 (σ x).1 }
  let Q := Σ C : { C : G.Subgraph // C ∈ genCyclesOfOrder G k },
    { σ : Equiv.Perm C.1.verts // IsOrientation C.1 σ }
  let valP : P → R := fun p ↦ (Equiv.Perm.sign p.2.1 : R) * ∏ x : p.1.1, A x.1 (p.2.1 x).1
  let valQ : Q → R := fun q ↦ (Equiv.Perm.sign q.2.1 : R) * ∏ x : q.1.1.verts, A x.1 (q.2.1 x).1
  rw [show ∑ s ∈ (let _ := Classical.decEq V; Finset.univ.powersetCard k),
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm s ↦ ∀ x : s, G.Adj x.1 (σ x).1),
        (Equiv.Perm.sign σ : R) * ∏ x : s, A x.1 (σ x).1 = ∑ p : P, valP p from by
    dsimp only; rw [Finset.sum_subtype (Finset.univ.powersetCard k) (fun s ↦
      Finset.mem_powersetCard.trans (and_iff_right (Finset.subset_univ _))), Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_subtype _
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) _]
  refine (Fintype.sum_equiv (permSubgraphEquiv G k) valP valQ
    fun ⟨⟨s, hs⟩, ⟨σ, hσ⟩⟩ ↦ ?_).trans ?_
  · dsimp only [valP, valQ, permSubgraphEquiv, Equiv.coe_fn_mk]
    let e := subgraphOfPermEquiv G s σ hσ
    let _ := Fintype.ofFinite (subgraphOfPerm G s σ hσ).verts
    let _ := Classical.decEq s; let _ := Classical.decEq (subgraphOfPerm G s σ hσ).verts
    congr 1
    · refine congrArg (fun u : ℤˣ ↦ (u : R)) ?_; convert (Equiv.Perm.sign_permCongr e σ).symm
    · convert Fintype.prod_equiv e (fun x : s ↦ A x.1 (σ x).1)
        (fun x : (subgraphOfPerm G s σ hσ).verts ↦ A x.1 ((e.permCongr σ) x).1)
        fun _ ↦ by simp [e, subgraphOfPermEquiv]
  · rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun C _ ↦ ?_
    have hC : IsGeneralizedCycle G C.1 := (mem_genCyclesOfOrder_iff.mp C.2).1
    rw [Finset.sum_congr rfl (g := fun _ ↦ (-1 : R) ^ nev C.1 *
        ∏ v : C.1.verts, A v.1 (repOrientation hC v).1) fun ⟨σ, hσ⟩ _ ↦ by
      dsimp only [valQ]; convert congrArg₂ (· * ·) (by
        rw [(by convert sign_orientation hC hσ : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ nev C.1)]
        push_cast; rfl : ((Equiv.Perm.sign σ : ℤˣ) : R) = (-1 : R) ^ nev C.1)
        (by convert prod_orientation_eq_of_isSymm hC hSymm hσ (isOrientation_repOrientation hC) :
          (∏ x : C.1.verts, A x.1 (σ x).1) =
            ∏ v : C.1.verts, A v.1 (repOrientation hC v).1),
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, card_orientations hC,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    convert (by ring : (2 : R) ^ nc C.1 * ((-1 : R) ^ nev C.1 * ∏ v : C.1.verts,
      A v.1 (repOrientation hC v).1) = (-1 : R) ^ nev C.1 * (2 : R) ^ nc C.1 *
      ∏ v : C.1.verts, A v.1 (repOrientation hC v).1)

theorem det_eq_sum_generalizedCycles {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {G : SimpleGraph V} {A : Matrix V V R} (hSymm : A.IsSymm) (hHol : IsHollow A)
    (hSupp : ∀ i j, i ≠ j → A i j ≠ 0 → G.Adj i j) :
    A.det = ∑ C ∈ (genCyclesOfOrder G (Fintype.card V)).attach,
      let hC : IsGeneralizedCycle G C.1 := (mem_genCyclesOfOrder_iff.mp C.2).1
      let _ : Finite C.1.verts := hC.finite.to_subtype
      let _ : Fintype C.1.verts := Fintype.ofFinite C.1.verts
      (-1 : R) ^ nev C.1 * (2 : R) ^ nc C.1 *
        ∏ v : C.1.verts, A v.1 (repOrientation hC v).1 := by
  rw [← sumPrincipalMinors_card_eq_det A]
  exact sumPrincipalMinors_eq_sum_generalizedCycles hSymm hHol hSupp (Fintype.card V)

private lemma charpoly_factor_zero_mul {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) :
    ∃ P : ℝ[X], P.eval 0 ≠ 0 ∧ A.charpoly = X ^ eigenvalueMultiplicity A 0 * P := by
  let m₀ := eigenvalueMultiplicity A 0; let rest := (symmSpectrum A).filter (· ≠ 0)
  have hsplit : symmSpectrum A = Multiset.replicate m₀ 0 + rest := by
    ext x; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
    by_cases hx : x = 0 <;> simp [m₀, eigenvalueMultiplicity_def, hx, eq_comm]
  have hchar : A.charpoly = ((symmSpectrum A).map fun μ ↦ X - C μ).prod := by
    rw [symmSpectrum_eq_charpoly_roots]
    exact (isHermitian_of_isSymm hA).splits_charpoly.eq_prod_roots_of_monic A.charpoly_monic
  refine ⟨(rest.map fun μ ↦ X - C μ).prod, ?_,
    by rw [hchar, hsplit, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate]; simp [m₀]⟩
  rw [Polynomial.eval_multiset_prod]; refine Multiset.prod_ne_zero fun hp ↦ ?_
  obtain ⟨_, hp1, hp2⟩ := Multiset.mem_map.mp hp; obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hp1
  exact (Multiset.mem_filter.mp hμ).2 (by simpa using hp2)

theorem rank_le_of_no_gt_generalizedCycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    {r : ℕ} (hno : ∀ C : G.Subgraph, IsGeneralizedCycle G C → generalizedCycleOrder C ≤ r)
    {A : Matrix V V ℝ} (hSymm : A.IsSymm) (hHol : IsHollow A)
    (hSupp : ∀ i j, i ≠ j → A i j ≠ 0 → G.Adj i j) : A.rank ≤ r := by
  classical
  by_contra hlt; push Not at hlt
  have hcoeff0 : A.charpoly.coeff (Fintype.card V - A.rank) = 0 := by
    rw [Matrix.charpoly_coeff_eq_sum_minors A A.rank A.rank_le_card_width]
    change (-1 : ℝ) ^ A.rank * sumPrincipalMinors A A.rank = 0
    rw [sumPrincipalMinors_eq_sum_generalizedCycles hSymm hHol hSupp A.rank,
      Finset.sum_eq_zero fun C _ ↦ absurd (mem_genCyclesOfOrder_iff.mp C.2).2 <|
        Nat.ne_of_lt ((hno C.1 (mem_genCyclesOfOrder_iff.mp C.2).1).trans_lt hlt), mul_zero]
  obtain ⟨P, hP0, hchar⟩ := charpoly_factor_zero_mul hSymm
  rw [hchar, eigenvalueMultiplicity_zero hSymm, Polynomial.coeff_X_pow_mul'] at hcoeff0
  exact hP0 (Polynomial.coeff_zero_eq_eval_zero P ▸ by simpa using hcoeff0)

theorem rank_ge_of_unique_generalizedCycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    {r : ℕ} (C₀ : G.Subgraph) (hC₀ : IsGeneralizedCycle G C₀)
    (hord : generalizedCycleOrder C₀ = r)
    (huniq : ∀ C : G.Subgraph, IsGeneralizedCycle G C → generalizedCycleOrder C = r → C = C₀)
    {A : Matrix V V ℝ} (hA : A ∈ hollowSymmPattern G ℝ) : r ≤ A.rank := by
  classical
  obtain ⟨⟨hSymm, hSupp⟩, hHol⟩ := (mem_hollowSymmPattern_iff.mp hA).imp_left
    (mem_symmPattern_iff G ℝ).mp
  by_contra hlt; push Not at hlt; have hS_ne : sumPrincipalMinors A r ≠ 0 := by
    rw [sumPrincipalMinors_eq_sum_generalizedCycles hSymm hHol
      (fun i j hij hne ↦ (hSupp i j hij).mp hne) r,
      show (genCyclesOfOrder G r).attach = {⟨C₀, mem_genCyclesOfOrder_iff.mpr ⟨hC₀, hord⟩⟩} from
        Finset.ext fun ⟨C, hCm⟩ ↦ by
          simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
          exact huniq C (mem_genCyclesOfOrder_iff.mp hCm).1
            (mem_genCyclesOfOrder_iff.mp hCm).2, Finset.sum_singleton]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ (by norm_num))) ?_
    have : Finite C₀.verts := hC₀.finite.to_subtype; let _ := Fintype.ofFinite C₀.verts
    rw [Finset.prod_ne_zero_iff]; intro v _
    have hadj := C₀.adj_sub (((isOrientation_repOrientation hC₀) v _).mpr (Or.inl rfl))
    exact (hSupp _ _ hadj.ne).mpr hadj
  have hcoeff_ne : A.charpoly.coeff (Fintype.card V - r) ≠ 0 := by
    rw [Matrix.charpoly_coeff_eq_sum_minors A r (hord ▸ generalizedCycleOrder_le_card_aux C₀)]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hS_ne
  obtain ⟨P, _, hchar⟩ := charpoly_factor_zero_mul hSymm
  rw [hchar, Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr fun h ↦ absurd h <| not_le_of_gt
    (by rw [eigenvalueMultiplicity_zero hSymm]; have := A.rank_le_card_width
        have := hord ▸ generalizedCycleOrder_le_card_aux C₀; omega)] at hcoeff_ne
  exact hcoeff_ne rfl

theorem minHollowRank_le_of_no_gt_generalizedCycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    {r : ℕ} (hno : ∀ C : G.Subgraph, IsGeneralizedCycle G C → generalizedCycleOrder C ≤ r) :
    minHollowRank G ≤ r := by
  obtain ⟨A, hA, hrank⟩ := exists_mem_hollowSymmPattern_rank_eq_minHollowRank G
  obtain ⟨⟨hSymm, hSupp⟩, hHol⟩ := (mem_hollowSymmPattern_iff.mp hA).imp_left
    (mem_symmPattern_iff G ℝ).mp
  exact hrank ▸ rank_le_of_no_gt_generalizedCycle hno hSymm hHol
    (fun i j hij hne ↦ (hSupp i j hij).mp hne)

theorem minHollowRank_eq_of_unique_generalizedCycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    {r : ℕ} (hno : ∀ C : G.Subgraph, IsGeneralizedCycle G C → generalizedCycleOrder C ≤ r)
    (C₀ : G.Subgraph) (hC₀ : IsGeneralizedCycle G C₀) (hord : generalizedCycleOrder C₀ = r)
    (huniq : ∀ C : G.Subgraph, IsGeneralizedCycle G C → generalizedCycleOrder C = r → C = C₀) :
    minHollowRank G = r :=
  le_antisymm (minHollowRank_le_of_no_gt_generalizedCycle hno)
    (le_minHollowRank_iff.mpr fun _ hA ↦ rank_ge_of_unique_generalizedCycle C₀ hC₀ hord huniq hA)

/-! ### 3. Maximum Hollow Rank Upper Bound and Example 1.2 (`G ∘ K₁` vs `K_{1, n-1}`) -/

/-- Upper bound in **Theorem 1.1 (`\label{maxrank}`)**: $\mathrm{MR}_0(G)$ does not exceed the
maximum order of a generalized cycle of `G`. -/
theorem maxHollowRank_le_maxGeneralizedCycleOrder {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxHollowRank G ≤ maxGeneralizedCycleOrder G := by
  rw [maxHollowRank_le_iff]; intro A hA
  obtain ⟨⟨hSymm, hSupp⟩, hHol⟩ := (mem_hollowSymmPattern_iff.mp hA).imp_left
    (mem_symmPattern_iff G ℝ).mp
  exact rank_le_of_no_gt_generalizedCycle
    (fun _ ↦ generalizedCycleOrder_le_maxGeneralizedCycleOrder)
    hSymm hHol fun i j hij hne ↦ (hSupp i j hij).mp hne

/-- The spanning matching of pendant edges in `G ∘ K₁` (`G.corona (⊤ : SimpleGraph (Fin 1))`). -/
def coronaPerfectMatching {V : Type*} (G : SimpleGraph V) :
    (G.corona (⊤ : SimpleGraph (Fin 1))).Subgraph where
  verts := Set.univ
  Adj x y := match x, y with
    | .inl u, .inr p => u = p.1 | .inr p, .inl u => p.1 = u | _, _ => False
  adj_sub := by rintro (u | p) (v | q) h <;> [exact h.elim; exact h; exact h; exact h.elim]
  edge_vert := fun _ ↦ trivial
  symm := ⟨by
    rintro (u | p) (v | q) h <;> [exact h.elim; exact h.symm; exact h.symm; exact h.elim]⟩
@[simp] theorem coronaPerfectMatching_verts {V : Type*} (G : SimpleGraph V) :
    (coronaPerfectMatching G).verts = Set.univ := by rfl
theorem coronaPerfectMatching_adj_def {V : Type*} (G : SimpleGraph V) (x y : V ⊕ (V × Fin 1)) :
    (coronaPerfectMatching G).Adj x y ↔ match x, y with
      | .inl u, .inr p => u = p.1 | .inr p, .inl u => p.1 = u | _, _ => False := by rfl

private lemma coronaPerfectMatching_unique {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsGeneralizedCycle (G.corona (⊤ : SimpleGraph (Fin 1))) (coronaPerfectMatching G) ∧
      generalizedCycleOrder (coronaPerfectMatching G) = 2 * Fintype.card V ∧
      ∀ C : (G.corona (⊤ : SimpleGraph (Fin 1))).Subgraph,
        IsGeneralizedCycle (G.corona (⊤ : SimpleGraph (Fin 1))) C →
        generalizedCycleOrder C = 2 * Fintype.card V → C = coronaPerfectMatching G := by
  have hcardV : Fintype.card (V ⊕ (V × Fin 1)) = 2 * Fintype.card V := by simp [two_mul]
  have hdeg1 : ∀ x, ((coronaPerfectMatching G).neighborSet x).ncard = 1 := by
    rintro (u | ⟨u, w⟩)
    · rw [show (coronaPerfectMatching G).neighborSet (Sum.inl u) = {Sum.inr (u, 0)} by
        ext (v | ⟨v, z⟩) <;> simp [Subgraph.mem_neighborSet, coronaPerfectMatching_adj_def,
          Fin.eq_zero, eq_comm], Set.ncard_singleton]
    · rw [show (coronaPerfectMatching G).neighborSet (Sum.inr (u, w)) = {Sum.inl u} by
        ext (v | ⟨v, z⟩) <;> simp [Subgraph.mem_neighborSet, coronaPerfectMatching_adj_def,
          eq_comm], Set.ncard_singleton]
  refine ⟨isGeneralizedCycle_iff_of_finite.mpr
      ⟨fun v _ ↦ Or.inl (hdeg1 v), fun u v _ ↦ (hdeg1 u).trans (hdeg1 v).symm⟩,
    by rw [generalizedCycleOrder_def, coronaPerfectMatching_verts, Set.ncard_univ,
      Nat.card_eq_fintype_card, hcardV], fun C hC hCord ↦ ?_⟩
  have hverts : C.verts = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, hcardV, ← generalizedCycleOrder_def, hCord])
    Set.finite_univ
  have hnbr_inr : ∀ p : V × Fin 1, C.neighborSet (Sum.inr p) = {Sum.inl p.1} := fun p ↦ by
    have hsub : C.neighborSet (Sum.inr p) ⊆ {Sum.inl p.1} := fun w hw ↦ by
      have hadj := (SimpleGraph.mem_neighborSet _ _ _).mpr (C.adj_sub hw)
      rw [neighborSet_corona_inr] at hadj; exact hadj.elim id fun ⟨_, hq, _⟩ ↦
        False.elim ((⊤ : SimpleGraph (Fin 1)).ne_of_adj hq.2 (Subsingleton.elim _ _))
    obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (s := C.neighborSet (Sum.inr p))
      (by rcases hC.ncard_eq_one_or_two (hverts ▸ Set.mem_univ (Sum.inr p)) with h | h <;> omega)
    exact hsub.antisymm (Set.singleton_subset_iff.mpr ((hsub hw : w = Sum.inl p.1) ▸ hw))
  have hnbr_inl : ∀ u : V, C.neighborSet (Sum.inl u) = {Sum.inr (u, 0)} := fun u ↦ by
    have hadj : C.Adj (Sum.inr (u, 0)) (Sum.inl u) :=
      (C.mem_neighborSet _ _).mp (hnbr_inr (u, 0) ▸ Set.mem_singleton _)
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp
      (by rw [← hC.ncard_eq_of_adj hadj, hnbr_inr, Set.ncard_singleton])
    have hm : Sum.inr (u, 0) ∈ C.neighborSet (Sum.inl u) := hadj.symm
    rw [hw, Set.mem_singleton_iff] at hm; rwa [← hm] at hw
  ext x y; · simp [hverts]
  · rcases x with u | p <;> rcases y with v | q <;> simp [← C.mem_neighborSet, hnbr_inl,
      hnbr_inr, coronaPerfectMatching_adj_def, Prod.ext_iff, Fin.eq_zero, eq_comm]

private lemma maxHollowNullity_eq_of_const {V : Type*} [Fintype V] (G : SimpleGraph V) (c : ℕ)
    (hc : ∀ A ∈ hollowSymmPattern G ℝ, eigenvalueMultiplicity A 0 = c) :
    maxHollowNullity G = c := by
  rw [maxHollowNullity_eq_sSup_eigenvalueMultiplicity_zero]
  obtain ⟨A₀, hA₀⟩ := nonempty_hollowSymmPattern G ℝ
  exact le_antisymm (csSup_le ⟨c, A₀, hA₀, hc A₀ hA₀⟩ fun _ ⟨_, hA, h⟩ ↦ h ▸ (hc _ hA).le)
    (le_csSup ⟨c, fun _ ⟨_, hA, h⟩ ↦ h ▸ (hc _ hA).le⟩ ⟨A₀, hA₀, hc _ hA₀⟩)

/-- **Example 1.2 (`\label{ex:no-hstrong}`)**: for every finite graph `G`, every
`B ∈ hollowSymmPattern (G ∘ K₁) ℝ` is invertible (`eigenvalueMultiplicity B 0 = 0`). -/
theorem corona_top_fin1_eigenvalueMultiplicity_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    {B : Matrix (V ⊕ (V × Fin 1)) (V ⊕ (V × Fin 1)) ℝ}
    (hB : B ∈ hollowSymmPattern (G.corona (⊤ : SimpleGraph (Fin 1))) ℝ) :
    eigenvalueMultiplicity B 0 = 0 := by
  obtain ⟨hgc, hord, huniq⟩ := coronaPerfectMatching_unique G
  have := rank_ge_of_unique_generalizedCycle (coronaPerfectMatching G) hgc hord huniq hB
  rw [eigenvalueMultiplicity_zero (mem_hollowSymmPattern_iff.mp hB).1.1, show Fintype.card
    (V ⊕ (V × Fin 1)) = 2 * Fintype.card V by simp [two_mul]]; omega

/-- **Example 1.2 (`\label{ex:no-hstrong}`)**: $\mathrm{M}_0(G \circ K_1) = 0$. -/
theorem corona_top_fin1_maxHollowNullity {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxHollowNullity (G.corona (⊤ : SimpleGraph (Fin 1))) = 0 :=
  maxHollowNullity_eq_of_const _ 0 fun _ hB ↦ corona_top_fin1_eigenvalueMultiplicity_zero G hB

/-- **Example 1.2 (`\label{ex:no-hstrong}`)**: for `n ≥ 2`, every
`A ∈ hollowSymmPattern K_{1, n-1} ℝ` has `eigenvalueMultiplicity A 0 = n - 2`. -/
theorem completeBipartiteGraph_one_eigenvalueMultiplicity_zero {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin 1 ⊕ Fin (n - 1)) (Fin 1 ⊕ Fin (n - 1)) ℝ}
    (hA : A ∈ hollowSymmPattern (completeBipartiteGraph (Fin 1) (Fin (n - 1))) ℝ) :
    eigenvalueMultiplicity A 0 = n - 2 := by
  have hno : ∀ C : (completeBipartiteGraph (Fin 1) (Fin (n - 1))).Subgraph,
      IsGeneralizedCycle (completeBipartiteGraph (Fin 1) (Fin (n - 1))) C →
      generalizedCycleOrder C ≤ 2 := fun C hC ↦ by
    rw [generalizedCycleOrder_def]; rcases Set.eq_empty_or_nonempty C.verts with hem | ⟨v₀, hv₀⟩
    · simp [hem]
    have hinr : ∀ j : Fin (n - 1), C.neighborSet (Sum.inr j) ⊆ {Sum.inl 0} := fun j y ↦ y.rec
      (fun a _ ↦ by simp [Fin.eq_zero a])
      fun _ hy ↦ absurd (C.adj_sub hy) (by simp [completeBipartiteGraph_adj])
    have hne_nz : ∀ {x}, x ∈ C.verts → (C.neighborSet x).Nonempty := fun {x} hx ↦
      Set.nonempty_of_ncard_ne_zero (by rcases hC.ncard_eq_one_or_two hx with h | h <;> omega)
    obtain ⟨w₀, hw₀⟩ := hne_nz hv₀
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (n - 1), C.Adj (Sum.inl 0) (Sum.inr j₀) := by
      have hadj := C.adj_sub hw₀
      rcases v₀ with a | j <;> rcases w₀ with b | k <;> simp [completeBipartiteGraph_adj] at hadj
      · exact ⟨k, Fin.eq_zero a ▸ hw₀⟩
      · exact ⟨j, Fin.eq_zero b ▸ hw₀.symm⟩
    have hnbr0 : C.neighborSet (Sum.inl 0) = {Sum.inr j₀} := by
      obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp ((hC.ncard_eq_of_adj hj₀).trans <|
        by rw [(hinr j₀).antisymm (Set.singleton_subset_iff.mpr hj₀.symm), Set.ncard_singleton])
      have hm : Sum.inr j₀ ∈ C.neighborSet (Sum.inl 0) := hj₀
      rw [hz, Set.mem_singleton_iff] at hm; rwa [← hm] at hz
    refine (Set.ncard_le_ncard (fun x hx ↦ ?_) (Set.toFinite _)).trans
      ((Set.ncard_insert_le (Sum.inl 0) {Sum.inr j₀}).trans (by rw [Set.ncard_singleton]))
    rcases x with a | j; · exact Or.inl (by simp [Fin.eq_zero a])
    · obtain ⟨y, hy⟩ := hne_nz hx; exact Or.inr (Set.mem_singleton_iff.mp <|
        hnbr0 ▸ (Set.mem_singleton_iff.mp (hinr j hy) ▸ hy).symm)
  obtain ⟨⟨hSymm, hSupp⟩, hHol⟩ := (mem_hollowSymmPattern_iff.mp hA).imp_left
    (mem_symmPattern_iff _ ℝ).mp
  have hle := rank_le_of_no_gt_generalizedCycle hno hSymm hHol
    fun i j hij hne ↦ (hSupp i j hij).mp hne
  have hge : 2 ≤ A.rank := by
    let f : Fin 2 → Fin 1 ⊕ Fin (n - 1) := ![Sum.inl 0, Sum.inr ⟨0, by omega⟩]
    have hdet : (A.submatrix f f).det ≠ 0 := by
      rw [Matrix.det_fin_two]; simp only [Matrix.submatrix_apply, f, Matrix.cons_val_zero,
        Matrix.cons_val_one, isHollow_iff.mp hHol, zero_mul, zero_sub,
        hSymm.apply (Sum.inl 0) (Sum.inr ⟨0, by omega⟩)]
      exact neg_ne_zero.mpr (mul_self_ne_zero.mpr <|
        (hSupp _ _ (by simp)).mpr (by simp [completeBipartiteGraph_adj]))
    exact (by simpa using Matrix.rank_of_det_ne_zero hdet : (A.submatrix f f).rank = 2) ▸
      Matrix.rank_submatrix_le A f f
  rw [eigenvalueMultiplicity_zero hSymm, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

/-- **Example 1.2 (`\label{ex:no-hstrong}`)**: for `n ≥ 2`, $\mathrm{M}_0(K_{1, n-1}) = n - 2$. -/
theorem completeBipartiteGraph_one_maxHollowNullity {n : ℕ} (hn : 2 ≤ n) :
    maxHollowNullity (completeBipartiteGraph (Fin 1) (Fin (n - 1))) = n - 2 :=
  maxHollowNullity_eq_of_const _ (n - 2) fun _ hA ↦
    completeBipartiteGraph_one_eigenvalueMultiplicity_zero hn hA

/-! ### 4. Simple Nonzero Eigenvalues, Full Theorem 1.1, and Corollary 2.19 -/

open scoped Matrix.Norms.Frobenius in
private lemma exists_perturb_inj_nz {V : Type*} [Fintype V] [DecidableEq V]
    {A₀ H : Matrix V V ℝ} (hA₀ : A₀.IsSymm) (hH : H.IsSymm)
    (I J : Finset (Fin (Fintype.card V)))
    (hInj : Set.InjOn (isHermitian_of_isSymm hA₀).eigenvalues₀ I)
    (hNz : ∀ i ∈ J, (isHermitian_of_isSymm hA₀).eigenvalues₀ i ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧
      Set.InjOn (isHermitian_of_isSymm (hA₀.add (hH.smul ε))).eigenvalues₀ I ∧
      ∀ i ∈ J, (isHermitian_of_isSymm (hA₀.add (hH.smul ε))).eigenvalues₀ i ≠ 0 := by
  let ev₀ := (isHermitian_of_isSymm hA₀).eigenvalues₀
  let S : Finset ℝ := insert 1 (((I ×ˢ I).filter (fun p ↦ p.1 ≠ p.2)).image
    (fun p ↦ |ev₀ p.1 - ev₀ p.2| / 2) ∪ J.image (fun j ↦ |ev₀ j|))
  let δ := S.min' (Finset.insert_nonempty _ _)
  have hδ : 0 < δ := (Finset.lt_min'_iff S _).mpr fun x hx ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product] at hx
    rcases hx with rfl | ⟨⟨i, j⟩, ⟨⟨hi, hj⟩, hne⟩, rfl⟩ | ⟨j, hj, rfl⟩
    · exact one_pos
    · exact div_pos (abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hne (hInj hi hj h))) two_pos
    · exact abs_pos.mpr (hNz j hj)
  let ε := δ / (‖H‖ + 1); have hε : 0 < ε := div_pos hδ (by positivity)
  let hB : (A₀ + ε • H).IsSymm := hA₀.add (hH.smul ε)
  have hpert : ∀ i, |(isHermitian_of_isSymm hB).eigenvalues₀ i - ev₀ i| < δ := fun i ↦ by
    have hsq := (Finset.single_le_sum (f := fun j ↦ ((isHermitian_of_isSymm hB).eigenvalues₀ j -
      ev₀ j) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
      (Matrix.IsHermitian.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq
        (isHermitian_of_isSymm hB) (isHermitian_of_isSymm hA₀))
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε] at hsq
    exact (abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))).trans_lt
      (by dsimp only [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith)
  refine ⟨ε, hε, fun i hi j hj heq ↦ by_contra fun hne ↦ ?_, fun j hj h0 ↦ ?_⟩
  · have := Finset.min'_le S _ <| Finset.mem_insert_of_mem <| Finset.mem_union_left _ <|
      Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hne⟩,
        rfl⟩
    have := abs_lt.mp (hpert i); have := abs_lt.mp (hpert j)
    rcases abs_cases (ev₀ i - ev₀ j) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · have hpi := hpert j; rw [h0, zero_sub, abs_neg] at hpi
    linarith [Finset.min'_le S _ <| Finset.mem_insert_of_mem <|
      Finset.mem_union_right _ <| Finset.mem_image.mpr ⟨j, hj, rfl⟩]

private lemma nodup_symmSpectrum_of_orderedMultiplicityList_replicate {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} {n : ℕ} (h : orderedMultiplicityList A = List.replicate n 1) :
    (symmSpectrum A).Nodup := by
  rw [Multiset.nodup_iff_count_le_one]; intro μ; by_cases hμ : μ ∈ symmSpectrum A
  · have hm : eigenvalueMultiplicity A μ ∈ orderedMultiplicityList A :=
      orderedMultiplicityList_def A ▸ List.mem_map_of_mem (mem_distinctEigenvalues_iff.mpr hμ)
    rw [h, List.mem_replicate] at hm; rw [← eigenvalueMultiplicity_def, hm.2]
  · rw [Multiset.count_eq_zero.mpr hμ]; exact Nat.zero_le _
private lemma orderedMultiplicityList_eq_replicate_of_nodup {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (hnodup : (symmSpectrum A).Nodup) :
    orderedMultiplicityList A = List.replicate (Fintype.card V) 1 := by
  rw [List.eq_replicate_iff]
  refine ⟨by rw [length_orderedMultiplicityList, distinctEigenvalueCount_def,
    Multiset.toFinset_card_of_nodup hnodup, card_symmSpectrum hA], fun k hk ↦ ?_⟩
  rw [orderedMultiplicityList_def, List.mem_map] at hk; obtain ⟨μ, hμ, rfl⟩ := hk
  rw [eigenvalueMultiplicity_def]
  exact le_antisymm ((Multiset.nodup_iff_count_le_one.mp hnodup) μ)
    (Multiset.count_pos.mpr (mem_distinctEigenvalues_iff.mp hμ))

private lemma eq_top_of_isGeneralizedCycle_cycleGraph_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    {C : (cycleGraph n).Subgraph} (hC : IsGeneralizedCycle (cycleGraph n) C)
    (hCord : generalizedCycleOrder C = n) : C = ⊤ := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hverts : C.verts = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, ← generalizedCycleOrder_def,
      hCord]) Set.finite_univ
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin n, (C.neighborSet v₀).ncard = 2 := by
    by_contra hnone; push Not at hnone; let _ := Fintype.ofFinite C.verts
    have hsum : ∑ _ : C.verts, 1 = 2 * C.coe.edgeFinset.card := by
      refine Eq.trans (Finset.sum_congr rfl fun v _ ↦ ?_) C.coe.sum_degrees_eq_twice_card_edges
      have hd (inst : Fintype (C.coe.neighborSet v)) :
          @SimpleGraph.degree _ C.coe v inst = 1 := by
        rw [← @SimpleGraph.card_neighborSet_eq_degree _ C.coe v inst, ← Nat.card_eq_fintype_card,
          Nat.card_congr (C.coeNeighborSetEquiv v), Nat.card_coe_set_eq,
          (hC.ncard_eq_one_or_two v.2).resolve_right (hnone v.1)]
      exact (hd _).symm
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, ← generalizedCycleOrder_def, hCord] at hsum
    exact absurd (hsum ▸ even_two_mul _) (Nat.not_even_iff_odd.mpr hodd)
  have hstep : ∀ v : Fin n, (C.neighborSet v).ncard = 2 →
      C.neighborSet v = (cycleGraph n).neighborSet v ∧
        ∀ w, (cycleGraph n).Adj v w → (C.neighborSet w).ncard = 2 := fun v hv ↦ by
    have heq : C.neighborSet v = (cycleGraph n).neighborSet v := Set.eq_of_subset_of_ncard_le
      (fun _ hw ↦ C.adj_sub hw) (by rw [hv, cycleGraph_neighborSet_ncard hn v]) (Set.toFinite _)
    exact ⟨heq, fun w hw ↦ by
      rw [← hC.ncard_eq_of_adj (show C.Adj v w by rw [← C.mem_neighborSet, heq]; exact hw), hv]⟩
  have hwalk : ∀ t : ℕ, (C.neighborSet (v₀ + ⟨t % n, Nat.mod_lt _ (by omega)⟩)).ncard = 2 := by
    intro t; induction t with | zero => simpa using hv₀ | succ t ih =>
      refine (hstep _ ih).2 _ ((cycleGraph_adj' (n := n)).mpr (Or.inr ?_))
      rw [show (⟨(t + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨t % n, Nat.mod_lt _ (by omega)⟩
        + 1 from Fin.ext (by simp [Fin.val_add, Nat.add_mod]), ← add_assoc, add_sub_cancel_left,
        Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  ext u w; · simp [hverts]
  · have hu : (C.neighborSet u).ncard = 2 := by
      simpa [show (⟨(u - v₀).1 % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = u - v₀ from
        Fin.ext (Nat.mod_eq_of_lt (u - v₀).2)] using hwalk (u - v₀).1
    exact ⟨fun h ↦ C.adj_sub h, fun h ↦ by rw [← C.mem_neighborSet, (hstep u hu).1]; exact h⟩

/-- **Lemma 2.17 (`\label{l:simpcycl}`)**: for every `n ≥ 3`, `cycleGraph n` admits a hollow
symmetric matrix whose ordered multiplicity list is `(1, 1, ..., 1)` with all eigenvalues
nonzero. -/
theorem exists_hollowSymmPattern_cycleGraph_simple_nonzero {n : ℕ} (hn : 3 ≤ n) :
    ∃ A ∈ hollowSymmPattern (cycleGraph n) ℝ,
      orderedMultiplicityList A = List.replicate n 1 ∧ 0 ∉ symmSpectrum A := by
  classical
  let A₀ : Matrix (Fin n) (Fin n) ℝ := (pathGraph n).adjMatrix ℝ
  obtain ⟨⟨hA₀_symm, _⟩, hA₀_hol⟩ :=
    mem_hollowSymmPattern_iff.mp (adjMatrix_mem_hollowSymmPattern (pathGraph n) ℝ)
  let H : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    if (cycleGraph n).Adj i j ∧ ¬ (pathGraph n).Adj i j then 1 else 0
  have hH_symm : H.IsSymm := by ext i j; simp [H, (cycleGraph n).adj_comm, (pathGraph n).adj_comm]
  have hH_hol : IsHollow H := isHollow_iff.mpr fun i ↦ by simp [H]
  let ev₀ := (isHermitian_of_isSymm hA₀_symm).eigenvalues₀
  have : NeZero (Fintype.card (Fin n)) := ⟨by rw [Fintype.card_fin]; omega⟩
  have hanti₀ : StrictAnti ev₀ := fun i j hij ↦ by
    have heq : ∀ k : Fin (Fintype.card (Fin n)),
        ev₀ k = pathAdjEigenvalue n (Fin.cast (Fintype.card_fin n) k) := fun k ↦ by
      have h1 := adjEigenvalues_pathGraph_eq_pathAdjEigenvalue n (Fin.cast (Fintype.card_fin n) k)
      rwa [adjEigenvalues_def, show Fin.cast (Fintype.card_fin n).symm
        (Fin.cast (Fintype.card_fin n) k) = k by ext; simp] at h1
    rw [heq i, heq j]; exact pathAdjEigenvalue_strictAnti n hij
  have heven_nz : Even n → ∀ i : Fin (Fintype.card (Fin n)), ev₀ i ≠ 0 := fun ⟨m, hm⟩ i h0 ↦ by
    have hp : ∀ k : ℕ, ((pathGraph (2 * k)).signedAdjCharpoly ℝ).eval 0 = (-1 : ℝ) ^ k :=
      fun k ↦ by induction k with
        | zero => rw [Nat.mul_zero, signedAdjCharpoly_pathGraph_zero, eval_one, pow_zero]
        | succ k ih => rw [show 2 * (k + 1) = 2 * k + 2 by ring,
          signedAdjCharpoly_pathGraph_add_two]; simp [ih, pow_succ]
    have hev0 := eval_signedAdjCharpoly_adjEigenvalues (pathGraph n)
      (Fin.cast (Fintype.card_fin n).symm (Fin.cast (Fintype.card_fin n) i))
    rw [show (pathGraph n).adjEigenvalues _ = 0 by simpa [adjEigenvalues_def] using h0,
      show n = 2 * m by omega, hp m] at hev0; exact pow_ne_zero m (by norm_num) hev0
  let J : Finset (Fin (Fintype.card (Fin n))) := if Even n then Finset.univ else ∅
  obtain ⟨ε, hε, hinj, hnz⟩ := exists_perturb_inj_nz hA₀_symm hH_symm Finset.univ J
    (fun _ _ _ _ h ↦ hanti₀.injective h)
    fun i hi ↦ if hev : Even n then heven_nz hev i else by simp [J, hev] at hi
  let A : Matrix (Fin n) (Fin n) ℝ := A₀ + ε • H
  have hA_pat : A ∈ hollowSymmPattern (cycleGraph n) ℝ := by
    rw [mem_hollowSymmPattern_iff, mem_symmPattern_iff]
    refine ⟨⟨hA₀_symm.add (hH_symm.smul ε), fun i j hij ↦ ?_⟩, hA₀_hol.add (hH_hol.smul ε)⟩
    simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, A₀, H, Matrix.of_apply,
      SimpleGraph.adjMatrix_apply]
    by_cases hadj : (cycleGraph n).Adj i j
    · by_cases hpadj : (pathGraph n).Adj i j <;> simp [hadj, hpadj, hε.ne']
    · have hnp : ¬ (pathGraph n).Adj i j := fun hp ↦ hadj (pathGraph_le_cycleGraph hp)
      simp [hadj, hnp]
  have hA_symm := (mem_hollowSymmPattern_iff.mp hA_pat).1.1
  have hnodup : (symmSpectrum A).Nodup := symmSpectrum_eq_map_eigenvalues₀ hA_symm ▸
    (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).mpr hinj
  have h0_not : 0 ∉ symmSpectrum A := by
    by_cases hev : Even n
    · rw [symmSpectrum_eq_map_eigenvalues₀ hA_symm, Multiset.mem_map]; rintro ⟨i, _, hi⟩
      exact hnz i (by simp [J, hev]) hi
    · have hd : ∀ v : Fin n, ((⊤ : (cycleGraph n).Subgraph).neighborSet v).ncard = 2 := fun v ↦ by
        rw [show (⊤ : (cycleGraph n).Subgraph).neighborSet v = (cycleGraph n).neighborSet v by
          ext; simp]; exact cycleGraph_neighborSet_ncard hn v
      have := rank_ge_of_unique_generalizedCycle (⊤ : (cycleGraph n).Subgraph)
        (isGeneralizedCycle_iff_of_finite.mpr ⟨fun v _ ↦ Or.inr (hd v),
          fun x y _ ↦ (hd x).trans (hd y).symm⟩) (by rw [generalizedCycleOrder_def]; simp)
        (fun C hC hCord ↦ eq_top_of_isGeneralizedCycle_cycleGraph_odd hn
          (Nat.not_even_iff_odd.mp hev) hC hCord) hA_pat
      rw [← eigenvalueMultiplicity_eq_zero_iff, eigenvalueMultiplicity_zero hA_symm,
        Fintype.card_fin]; omega
  refine ⟨A, hA_pat, ?_, h0_not⟩
  simpa [Fintype.card_fin] using orderedMultiplicityList_eq_replicate_of_nodup hA_symm hnodup

private lemma symmSpectrum_blockDiagonal' {k : ℕ} {m : Fin k → Type*}
    [∀ i, Fintype (m i)] (B : ∀ i, Matrix (m i) (m i) ℝ) :
    symmSpectrum (Matrix.blockDiagonal' B) = Finset.univ.val.bind fun i ↦ symmSpectrum (B i) := by
  classical
  have hchar : (Matrix.blockDiagonal' B).charpoly = ∏ i : Fin k, (B i).charpoly := by
    have hcm : (Matrix.blockDiagonal' B).charmatrix =
        Matrix.blockDiagonal' fun i ↦ (B i).charmatrix := by
      ext ⟨i, x⟩ ⟨j, y⟩; by_cases hij : i = j
      · subst hij; by_cases hxy : x = y <;> simp [hxy]
      · simp [Matrix.blockDiagonal'_apply_ne, hij]
    rw [Matrix.charpoly, hcm, Matrix.BlockTriangular.det_fintype
      (Matrix.blockTriangular_blockDiagonal' _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    let e : { p : Σ j : Fin k, m j // p.1 = i } ≃ m i :=
      ⟨fun ⟨⟨_, x⟩, h⟩ ↦ h ▸ x, fun x ↦ ⟨⟨i, x⟩, rfl⟩, fun ⟨⟨_, _⟩, rfl⟩ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Matrix.det_reindex_self e]; congr 1; ext x y
    simp [Matrix.reindex_apply, Matrix.toSquareBlock_def, e]
  rw [symmSpectrum_eq_charpoly_roots, hchar, Polynomial.roots_prod _ Finset.univ
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Matrix.charpoly_monic (B i)).ne_zero)]
  simp_rw [symmSpectrum_eq_charpoly_roots]
private lemma symmSpectrum_top_fin2_adjMatrix :
    symmSpectrum ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) = {(1 : ℝ), -1} := by
  classical
  let M := (⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ
  have hchar : M.charpoly = (X - C 1) * (X - C (-1)) := by
    rw [Matrix.charpoly, Matrix.det_fin_two, show M.charmatrix 0 0 = X by simp [M],
      show M.charmatrix 1 1 = X by simp [M], show M.charmatrix 0 1 = -1 by simp [M],
      show M.charmatrix 1 0 = -1 by simp [M]]; simp only [map_one, map_neg]; ring
  rw [symmSpectrum_eq_charpoly_roots, hchar, Polynomial.roots_mul (mul_ne_zero
    (X_sub_C_ne_zero 1) (X_sub_C_ne_zero (-1))), roots_X_sub_C, roots_X_sub_C]; rfl

private lemma exists_hollowSymmPattern_simple_nonzero_of_maxGenCycleOrder {V : Type*}
    [Fintype V] (G : SimpleGraph V) :
    ∃ A ∈ hollowSymmPattern G ℝ,
      A.rank = maxGeneralizedCycleOrder G ∧ ((symmSpectrum A).filter (· ≠ 0)).Nodup := by
  classical
  have hrk_eq : ∀ {M : Matrix V V ℝ} (hM : M.IsSymm), M.rank = (Finset.univ.filter fun i ↦
      (isHermitian_of_isSymm hM).eigenvalues₀ i ≠ 0).card := fun hM ↦ by rw [
    rank_eq_countP_symmSpectrum_ne_zero hM, symmSpectrum_eq_map_eigenvalues₀ hM,
    Multiset.countP_eq_card_filter, Multiset.filter_map, Multiset.card_map]; rfl
  set r := maxGeneralizedCycleOrder G; rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · have hGbot : G = ⊥ := by
      ext u v; refine ⟨fun h ↦ False.elim ?_, fun h ↦ h.elim⟩
      have hle := generalizedCycleOrder_le_maxGeneralizedCycleOrder
        (isGeneralizedCycle_subgraphOfPerm (S := {u, v})
          (σ := Equiv.swap ⟨u, by simp⟩ ⟨v, by simp⟩) fun ⟨x, hx⟩ ↦
            (Finset.mem_insert.mp hx).elim (fun h1 ↦ by subst h1; simpa using h) fun h1 ↦ by
              obtain rfl := Finset.mem_singleton.mp h1
              simpa [Subtype.ext_iff, G.ne_of_adj h, (G.ne_of_adj h).symm] using h.symm)
      rw [generalizedCycleOrder_def, subgraphOfPerm_verts, Set.ncard_coe_finset,
        Finset.card_pair (G.ne_of_adj h)] at hle; omega
    exact hGbot ▸ ⟨0, (mem_hollowSymmPattern_bot_iff ℝ).mpr rfl, by simp [hr0], by
      rw [symmSpectrum_zero, Multiset.filter_eq_nil.mpr fun _ h ↦ by
        simpa using Multiset.eq_of_mem_replicate h]; exact Multiset.nodup_zero⟩
  obtain ⟨C, hC, hCord⟩ := exists_isGeneralizedCycle_order_eq G
  have hcomp_mat : ∀ K : C.coe.ConnectedComponent, ∃ B : Matrix K.supp K.supp ℝ,
      B ∈ hollowSymmPattern K.toSimpleGraph ℝ ∧ (symmSpectrum B).Nodup ∧
        0 ∉ symmSpectrum B := fun K ↦ by
    rcases isGeneralizedCycle_component_iso hC K with ⟨_, ⟨e⟩⟩ | ⟨_, m, hm3, _, ⟨e⟩⟩
    · refine ⟨((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ).submatrix e.toEquiv e.toEquiv,
        (reindex_mem_hollowSymmPattern_iff ℝ e.symm).mpr (adjMatrix_mem_hollowSymmPattern _ ℝ),
        ?_, by rw [symmSpectrum_submatrix_equiv, symmSpectrum_top_fin2_adjMatrix]; norm_num⟩
      rw [symmSpectrum_submatrix_equiv, symmSpectrum_top_fin2_adjMatrix, Multiset.insert_eq_cons]
      exact Multiset.nodup_cons.mpr ⟨by norm_num, Multiset.nodup_singleton _⟩
    · obtain ⟨M, hM, homl, _⟩ := exists_hollowSymmPattern_cycleGraph_simple_nonzero hm3
      exact ⟨M.submatrix e.toEquiv e.toEquiv, (reindex_mem_hollowSymmPattern_iff ℝ e.symm).mpr hM,
        by rw [symmSpectrum_submatrix_equiv]
           exact nodup_symmSpectrum_of_orderedMultiplicityList_replicate homl,
        by rwa [symmSpectrum_submatrix_equiv]⟩
  choose B₀ hB₀_pat hB₀_nodup hB₀_nz using hcomp_mat
  let k := Fintype.card C.coe.ConnectedComponent
  let eComp : Fin k ≃ C.coe.ConnectedComponent := (Fintype.equivFin _).symm
  have hk_pos : 0 < k := Fintype.card_pos_iff.mpr <| by
    obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero
      (by rw [← generalizedCycleOrder_def, hCord]; omega)
    exact ⟨C.coe.connectedComponentMk ⟨v, hv⟩⟩
  let S_vals : Finset ℝ := (Finset.univ : Finset (Fin k)).biUnion fun i ↦
    (symmSpectrum (B₀ (eComp i))).toFinset.image abs
  have hS_ne : S_vals.Nonempty := by
    let c₀ := eComp ⟨0, hk_pos⟩; have hne : 0 < (symmSpectrum (B₀ c₀)).card := by
      rw [show (symmSpectrum (B₀ c₀)).card = Fintype.card c₀.supp by
        convert card_symmSpectrum (mem_hollowSymmPattern_iff.mp (hB₀_pat c₀)).1.1]
      exact @Fintype.card_pos _ _ c₀.nonempty_supp.to_subtype
    obtain ⟨μ, hμ⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hne)
    exact ⟨|μ|, Finset.mem_biUnion.mpr ⟨⟨0, hk_pos⟩, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨μ, Multiset.mem_toFinset.mpr hμ, rfl⟩⟩⟩
  let m_min := S_vals.min' hS_ne; let α := (S_vals.max' hS_ne + 1) / m_min
  have hm_pos : 0 < m_min := (Finset.lt_min'_iff S_vals hS_ne).mpr fun x hx ↦ by
    obtain ⟨i, _, hx'⟩ := Finset.mem_biUnion.mp hx; obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp hx'
    exact abs_pos.mpr fun h0 ↦ hB₀_nz (eComp i) (h0 ▸ Multiset.mem_toFinset.mp hμ)
  have hα1 : 1 < α := (one_lt_div hm_pos).mpr (by linarith [Finset.min'_le_max' S_vals hS_ne])
  have hα_pos : 0 < α := one_pos.trans hα1
  let Bs : ∀ i : Fin k, Matrix (eComp i).supp (eComp i).supp ℝ :=
    fun i ↦ (α ^ i.1) • B₀ (eComp i)
  have hBs_pat : ∀ i, Bs i ∈ hollowSymmPattern (eComp i).toSimpleGraph ℝ := fun i ↦
    smul_mem_hollowSymmPattern _ ℝ (pow_pos hα_pos _).ne' (hB₀_pat (eComp i))
  have hBs_symm : ∀ i, (Bs i).IsSymm := fun i ↦ (mem_hollowSymmPattern_iff.mp (hBs_pat i)).1.1
  let A_blk := Matrix.blockDiagonal' Bs
  let eVerts : (Σ i : Fin k, (eComp i).supp) ≃ C.verts := ⟨fun ⟨_, x⟩ ↦ x.1, fun x ↦
    ⟨eComp.symm (C.coe.connectedComponentMk x), ⟨x, by rw [eComp.apply_symm_apply]; rfl⟩⟩,
    fun ⟨i, ⟨x, hx⟩⟩ ↦ by
      have hi := eComp.symm_apply_eq.mpr ((ConnectedComponent.mem_supp_iff _ _).mp hx)
      subst hi; rfl, fun _ ↦ rfl⟩
  let e₀ := (eVerts.sumCongr (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ C.verts))
  let A₀ : Matrix V V ℝ := (Matrix.fromBlocks A_blk 0 0 0).reindex e₀ e₀
  have hA_blk_symm : A_blk.IsSymm := by
    ext ⟨i, x⟩ ⟨j, y⟩; rw [Matrix.transpose_apply]; rcases eq_or_ne i j with rfl | hij
    · simp [A_blk, (hBs_symm i).apply x y]
    · simp [A_blk, Matrix.blockDiagonal'_apply_ne, hij, hij.symm]
  have hA₀_symm : A₀.IsSymm := Matrix.IsSymm.submatrix (by
    have hfrom : (Matrix.fromBlocks A_blk (0 : Matrix (Σ i : Fin k, (eComp i).supp)
        { x : V // ¬ x ∈ C.verts } ℝ) 0 0).IsSymm := by
      ext (i | i) (j | j) <;> [exact hA_blk_symm.apply i j; simp; simp; rfl]
    exact hfrom) e₀.symm
  have hA₀_hol : IsHollow A₀ := IsHollow.reindex (IsHollow.fromBlocks (isHollow_iff.mpr
    fun ⟨i, y⟩ ↦ by simp [A_blk, isHollow_iff.mp (mem_hollowSymmPattern_iff.mp (hBs_pat i)).2 y])
    0 0 IsHollow.zero) _
  have hA₀_adj : ∀ u v : V, u ≠ v → (A₀ u v ≠ 0 ↔ C.Adj u v) := fun u v huv ↦ by
    have h_inl : ∀ {w} (hw : w ∈ C.verts), e₀.symm w = Sum.inl (eVerts.symm ⟨w, hw⟩) :=
      fun hw ↦ e₀.symm_apply_eq.mpr (by simp [e₀])
    have h_inr : ∀ {w} (hw : w ∉ C.verts), e₀.symm w = Sum.inr ⟨w, hw⟩ :=
      fun hw ↦ e₀.symm_apply_eq.mpr rfl
    by_cases hu : u ∈ C.verts; swap
    · exact ⟨fun h ↦ False.elim (h (by by_cases hv : v ∈ C.verts <;>
        simp [A₀, Matrix.reindex_apply, h_inr hu, *])), fun h ↦ absurd (C.edge_vert h) hu⟩
    by_cases hv : v ∈ C.verts; swap
    · exact ⟨fun h ↦ False.elim (h (by simp [A₀, Matrix.reindex_apply, h_inl hu, h_inr hv])),
        fun h ↦ absurd (C.edge_vert h.symm) hv⟩
    rw [show A₀ u v = A_blk (eVerts.symm ⟨u, hu⟩) (eVerts.symm ⟨v, hv⟩) by
      simp [A₀, Matrix.reindex_apply, h_inl hu, h_inl hv]]
    rcases hxi : eVerts.symm ⟨u, hu⟩ with ⟨ci, x⟩; rcases hxj : eVerts.symm ⟨v, hv⟩ with ⟨cj, y⟩
    have hx_eq : x.1.1 = u := congrArg (fun p : Σ i, _ ↦ p.2.1.1) hxi.symm
    have hy_eq : y.1.1 = v := congrArg (fun p : Σ i, _ ↦ p.2.1.1) hxj.symm
    rcases eq_or_ne ci cj with rfl | hij
    · dsimp only [A_blk]; rw [Matrix.blockDiagonal'_apply_eq, ← hx_eq, ← hy_eq]
      exact ((mem_symmPattern_iff _ ℝ).mp (mem_hollowSymmPattern_iff.mp (hBs_pat ci)).1).2
        x y fun h ↦ huv (by rw [← hx_eq, ← hy_eq, h])
    · dsimp only [A_blk]; rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij]
      exact ⟨fun h ↦ False.elim (h rfl), fun hadj ↦ False.elim (hij <|
        (congrArg Sigma.fst hxi.symm).trans ((congrArg eComp.symm (ConnectedComponent.sound
          (SimpleGraph.Adj.reachable (show C.coe.Adj ⟨u, hu⟩ ⟨v, hv⟩ from hadj)))).trans
          (congrArg Sigma.fst hxj)))⟩
  have hsp_A₀ : symmSpectrum A₀ = (Finset.univ.val.bind fun i : Fin k ↦ symmSpectrum (Bs i)) +
      Multiset.replicate (Fintype.card { x : V // ¬ x ∈ C.verts }) 0 := by
    rw [symmSpectrum_reindex, symmSpectrum_fromBlocks_zero, symmSpectrum_zero,
      symmSpectrum_blockDiagonal']
  have hsp_Bs : ∀ i : Fin k, symmSpectrum (Bs i) = (symmSpectrum (B₀ (eComp i))).map
      (α ^ i.1 * ·) := fun i ↦ by
    convert symmSpectrum_smul (mem_hollowSymmPattern_iff.mp (hB₀_pat (eComp i))).1.1 _
  have hdisj : ∀ {a b : Fin k}, a < b → ∀ x ∈ symmSpectrum (B₀ (eComp a)),
      ∀ y ∈ symmSpectrum (B₀ (eComp b)), α ^ a.1 * x ≠ α ^ b.1 * y :=
    fun {a b} hab x hx y hy h ↦ by
      have hmem (i z) (hz : z ∈ symmSpectrum (B₀ (eComp i))) : |z| ∈ S_vals :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨z, Multiset.mem_toFinset.mpr hz, rfl⟩⟩
      have habs := congrArg abs h
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hα_pos _), abs_of_pos (pow_pos hα_pos _)] at habs
      have h1 : α ^ a.1 * |x| < α ^ a.1 * (α * m_min) := mul_lt_mul_of_pos_left
        (by rw [div_mul_cancel₀ _ hm_pos.ne']; linarith [Finset.le_max' S_vals _ (hmem a x hx)])
        (pow_pos hα_pos _)
      have h2 : α ^ (a.1 + 1) * m_min ≤ α ^ b.1 * |y| := mul_le_mul (pow_le_pow_right₀ hα1.le hab)
        (Finset.min'_le S_vals _ (hmem b y hy)) hm_pos.le (pow_nonneg hα_pos.le _)
      rw [pow_succ] at h2; linarith
  have hsp_Bs_nodup : ((Finset.univ.val.bind fun i : Fin k ↦ symmSpectrum (Bs i))).Nodup :=
    Multiset.nodup_bind.mpr ⟨fun i _ ↦ hsp_Bs i ▸ (hB₀_nodup _).map
        (mul_right_injective₀ (pow_pos hα_pos _).ne'),
      (Finset.univ : Finset (Fin k)).nodup.pairwise fun i _ j _ hij ↦
        Multiset.disjoint_left.mpr fun {μ} hμi hμj ↦ by
          dsimp only at hμi hμj; obtain ⟨μ₁, hμ₁, rfl⟩ := Multiset.mem_map.mp (hsp_Bs i ▸ hμi)
          obtain ⟨μ₂, hμ₂, hμeq⟩ := Multiset.mem_map.mp (hsp_Bs j ▸ hμj)
          exact (lt_or_gt_of_ne hij).elim (fun h ↦ hdisj h μ₁ hμ₁ μ₂ hμ₂ hμeq.symm)
            (fun h ↦ hdisj h μ₂ hμ₂ μ₁ hμ₁ hμeq)⟩
  have hsp_Bs_nz : ∀ μ ∈ Finset.univ.val.bind fun i : Fin k ↦ symmSpectrum (Bs i), μ ≠ 0 := by
    intro μ hμ; obtain ⟨i, _, hi⟩ := Multiset.mem_bind.mp hμ
    obtain ⟨μ₁, hμ₁, rfl⟩ := Multiset.mem_map.mp (hsp_Bs i ▸ hi)
    exact mul_ne_zero (pow_ne_zero _ hα_pos.ne') fun h0 ↦ hB₀_nz _ (h0 ▸ hμ₁)
  have hsp_Bs_card : (Finset.univ.val.bind fun i : Fin k ↦ symmSpectrum (Bs i)).card = r := by
    rw [Multiset.card_bind]; simp_rw [Function.comp_apply, card_symmSpectrum (hBs_symm _)]
    rw [show (Finset.univ.val.map fun i : Fin k ↦ Fintype.card (eComp i).supp).sum =
        Fintype.card C.verts from by rw [← Finset.sum_eq_multiset_sum, ← Fintype.card_sigma]
                                     exact Fintype.card_congr eVerts,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← generalizedCycleOrder_def, hCord]
  let ev₀ := (isHermitian_of_isSymm hA₀_symm).eigenvalues₀
  let I_nz : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ ev₀ i ≠ 0
  have hrep0 : ∀ n, Multiset.filter (· ≠ (0 : ℝ)) (Multiset.replicate n 0) = 0 := fun _ ↦
    Multiset.filter_eq_nil.mpr fun _ h ↦ by simp [Multiset.eq_of_mem_replicate h]
  have hInz_card : I_nz.card = r := by
    rw [← hrk_eq hA₀_symm, rank_eq_countP_symmSpectrum_ne_zero hA₀_symm, hsp_A₀,
      Multiset.countP_add, Multiset.countP_eq_card_filter, Multiset.filter_eq_self.mpr hsp_Bs_nz,
      hsp_Bs_card, Multiset.countP_eq_card_filter, hrep0, Multiset.card_zero, add_zero]
  have hInz_inj : Set.InjOn ev₀ I_nz := (Multiset.nodup_map_iff_inj_on I_nz.nodup).mp <| by
    rw [show I_nz.val.map ev₀ = (symmSpectrum A₀).filter (· ≠ 0) from by
      rw [symmSpectrum_eq_map_eigenvalues₀ hA₀_symm, Multiset.filter_map]; rfl, hsp_A₀,
      Multiset.filter_add, Multiset.filter_eq_self.mpr hsp_Bs_nz, hrep0, add_zero]
    exact hsp_Bs_nodup
  let H : Matrix V V ℝ := Matrix.of fun u v ↦ if G.Adj u v ∧ ¬ C.Adj u v then 1 else 0
  have hH_symm : H.IsSymm := by ext u v; simp [H, G.adj_comm, C.adj_comm]
  obtain ⟨ε, hε, hev_inj, hev_nz⟩ := exists_perturb_inj_nz hA₀_symm hH_symm I_nz I_nz hInz_inj
    fun i hi ↦ (Finset.mem_filter.mp hi).2
  let A := A₀ + ε • H; have hA_pat : A ∈ hollowSymmPattern G ℝ := by
    rw [mem_hollowSymmPattern_iff, mem_symmPattern_iff]
    refine ⟨⟨hA₀_symm.add (hH_symm.smul ε), fun u v huv ↦ ?_⟩,
      hA₀_hol.add ((isHollow_iff.mpr fun u ↦ by simp [H]).smul ε)⟩
    simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, H, Matrix.of_apply]
    by_cases hG : G.Adj u v
    · by_cases hCuv : C.Adj u v
      · simp [hG, hCuv, (hA₀_adj u v huv).mpr hCuv]
      · simp [hG, hCuv, not_ne_iff.mp (mt (hA₀_adj u v huv).mp hCuv), hε.ne']
    · simp [hG, (mt C.adj_sub hG : ¬ C.Adj u v),
        not_ne_iff.mp (mt (hA₀_adj u v huv).mp (mt C.adj_sub hG))]
  have hA_symm := (mem_hollowSymmPattern_iff.mp hA_pat).1.1
  let ev := (isHermitian_of_isSymm hA_symm).eigenvalues₀
  have hfilt_eq : Finset.univ.filter (fun i ↦ ev i ≠ 0) = I_nz := (Finset.eq_of_subset_of_card_le
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev_nz i hi⟩) (by
      rw [hInz_card, ← hrk_eq hA_symm]; exact rank_le_of_no_gt_generalizedCycle
        (fun _ hc ↦ generalizedCycleOrder_le_maxGeneralizedCycleOrder hc) hA_symm
        (mem_hollowSymmPattern_iff.mp hA_pat).2 fun i j hij hne ↦
          ((mem_symmPattern_iff G ℝ).mp (mem_hollowSymmPattern_iff.mp hA_pat).1).2
            i j hij |>.mp hne)).symm
  refine ⟨A, hA_pat, by rw [hrk_eq hA_symm, hfilt_eq, hInz_card], ?_⟩
  rw [symmSpectrum_eq_map_eigenvalues₀ hA_symm, Multiset.filter_map, show
    Finset.univ.val.filter ((· ≠ (0 : ℝ)) ∘ ev) = I_nz.val from by
      simpa [Finset.filter_val, Function.comp_def] using congrArg Finset.val hfilt_eq]
  exact (Multiset.nodup_map_iff_inj_on I_nz.nodup).mpr hev_inj

private lemma nodup_of_filter_ne_zero_nodup {V : Type*} [Fintype V] {A : Matrix V V ℝ}
    (hm0 : eigenvalueMultiplicity A 0 ≤ 1) (hnodup : ((symmSpectrum A).filter (· ≠ 0)).Nodup) :
    (symmSpectrum A).Nodup := Multiset.nodup_iff_count_le_one.mpr fun μ ↦
  if h0 : μ = 0 then by rwa [h0, ← eigenvalueMultiplicity_def]
  else by rw [← Multiset.count_filter_of_pos (p := (· ≠ 0)) h0]
          exact Multiset.nodup_iff_count_le_one.mp hnodup μ

/-- **Theorem 1.1 (`\label{maxrank}`)**: $\mathrm{MR}_0(G)$ equals the maximum order of a
generalized cycle of `G`. -/
theorem maxHollowRank_eq_maxGeneralizedCycleOrder {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxHollowRank G = maxGeneralizedCycleOrder G := by
  obtain ⟨_, hA, hr, _⟩ := exists_hollowSymmPattern_simple_nonzero_of_maxGenCycleOrder G
  exact le_antisymm (maxHollowRank_le_maxGeneralizedCycleOrder G) (hr ▸ rank_le_maxHollowRank hA)

/-- **Proposition 2.18 (`\label{p:allsimp}`)**: every finite graph `G` admits a hollow symmetric
matrix having $\mathrm{MR}_0(G)$ simple nonzero eigenvalues. -/
theorem exists_hollowSymmPattern_simple_nonzero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ A ∈ hollowSymmPattern G ℝ,
      ((symmSpectrum A).filter (· ≠ 0)).card = maxHollowRank G ∧
        ((symmSpectrum A).filter (· ≠ 0)).Nodup := by
  obtain ⟨A, hA, hr, hn⟩ := exists_hollowSymmPattern_simple_nonzero_of_maxGenCycleOrder G
  exact ⟨A, hA, by rw [← Multiset.countP_eq_card_filter, ← rank_eq_countP_symmSpectrum_ne_zero
    (mem_hollowSymmPattern_iff.mp hA).1.1, hr, maxHollowRank_eq_maxGeneralizedCycleOrder], hn⟩

/-- **Proposition 2.18 (`\label{p:allsimp}`, second part)**: if $|V(G)| - 1 \le \mathrm{MR}_0(G)$,
then `G` admits a hollow symmetric matrix whose ordered multiplicity list is `(1, 1, ..., 1)`. -/
theorem exists_hollowSymmPattern_all_one_of_card_sub_one_le_maxHollowRank {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hle : Fintype.card V - 1 ≤ maxHollowRank G) :
    ∃ A ∈ hollowSymmPattern G ℝ,
      orderedMultiplicityList A = List.replicate (Fintype.card V) 1 := by
  obtain ⟨A, hA, hc, hn⟩ := exists_hollowSymmPattern_simple_nonzero G
  have hS := (mem_hollowSymmPattern_iff.mp hA).1.1
  exact ⟨A, hA, orderedMultiplicityList_eq_replicate_of_nodup hS <| nodup_of_filter_ne_zero_nodup
    (by rw [eigenvalueMultiplicity_zero hS, rank_eq_countP_symmSpectrum_ne_zero hS,
      Multiset.countP_eq_card_filter, hc]; omega) hn⟩

/-- Upper bound in **Corollary 2.19 (`\label{c:maxdistevals}`)**: every
`A ∈ hollowSymmPattern G ℝ` has at most $\min(\mathrm{MR}_0(G) + 1, |V(G)|)$ distinct
eigenvalues. -/
theorem distinctEigenvalueCount_le_min_maxHollowRank_add_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : A ∈ hollowSymmPattern G ℝ) :
    distinctEigenvalueCount A ≤ min (maxHollowRank G + 1) (Fintype.card V) := by
  have hS := (mem_hollowSymmPattern_iff.mp hA).1.1
  refine le_min ?_ (distinctEigenvalueCount_le_card hS); rw [distinctEigenvalueCount_def]
  refine (Finset.card_le_card (t := insert 0 ((symmSpectrum A).filter (· ≠ 0)).toFinset)
    fun μ hμ ↦ if h0 : μ = 0 then h0 ▸ Finset.mem_insert_self _ _ else Finset.mem_insert_of_mem
      (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mp hμ, h0⟩))).trans ((Finset.card_insert_le _ _).trans <|
    (Nat.add_le_add_right (Multiset.toFinset_card_le _) 1).trans <| by
      rw [← Multiset.countP_eq_card_filter, ← rank_eq_countP_symmSpectrum_ne_zero hS]
      exact Nat.add_le_add_right (rank_le_maxHollowRank hA) 1)

/-- Existence of a maximizer in **Corollary 2.19 (`\label{c:maxdistevals}`)**: there exists
`A ∈ hollowSymmPattern G ℝ` with `distinctEigenvalueCount A = min (maxHollowRank G + 1) |V|`. -/
theorem exists_mem_hollowSymmPattern_distinctEigenvalueCount_eq_min {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    ∃ A ∈ hollowSymmPattern G ℝ,
      distinctEigenvalueCount A = min (maxHollowRank G + 1) (Fintype.card V) := by
  obtain ⟨A, hA, hc, hn⟩ := exists_hollowSymmPattern_simple_nonzero G
  have hS := (mem_hollowSymmPattern_iff.mp hA).1.1; have hr : A.rank = maxHollowRank G := by
    rw [rank_eq_countP_symmSpectrum_ne_zero hS, Multiset.countP_eq_card_filter, hc]
  refine ⟨A, hA, ?_⟩; rcases (maxHollowRank_le_card G).eq_or_lt with heq | hlt
  · rw [distinctEigenvalueCount_def, Multiset.toFinset_card_of_nodup
      (nodup_of_filter_ne_zero_nodup (by rw [eigenvalueMultiplicity_zero hS, hr, heq]; omega) hn),
      card_symmSpectrum hS, heq]; omega
  · have h0 : (0 : ℝ) ∈ symmSpectrum A := by
      rw [← eigenvalueMultiplicity_pos_iff, eigenvalueMultiplicity_zero hS, hr]; omega
    rw [distinctEigenvalueCount_def, show (symmSpectrum A).toFinset =
        insert 0 ((symmSpectrum A).filter (· ≠ 0)).toFinset from Finset.ext fun μ ↦ by
      simp only [Multiset.mem_toFinset, Finset.mem_insert, Multiset.mem_filter]
      exact ⟨fun h ↦ if h' : μ = 0 then Or.inl h' else Or.inr ⟨h, h'⟩,
        fun h ↦ h.elim (· ▸ h0) (·.1)⟩,
      Finset.card_insert_of_notMem (by simp), Multiset.toFinset_card_of_nodup hn, hc]; omega

/-- **Corollary 2.19 (`\label{c:maxdistevals}`)**: the maximum number of distinct eigenvalues of
a matrix in $\mathcal{S}_0(G)$ is $\min(\mathrm{MR}_0(G) + 1, |V(G)|)$. -/
theorem sSup_distinctEigenvalueCount_eq_min_maxHollowRank_add_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    sSup { k : ℕ | ∃ A ∈ hollowSymmPattern G ℝ, distinctEigenvalueCount A = k } =
      min (maxHollowRank G + 1) (Fintype.card V) := by
  obtain ⟨A₀, hA₀, hk₀⟩ := exists_mem_hollowSymmPattern_distinctEigenvalueCount_eq_min G
  exact le_antisymm (csSup_le ⟨_, A₀, hA₀, hk₀⟩ fun _ ⟨_, hA, h⟩ ↦
      h ▸ distinctEigenvalueCount_le_min_maxHollowRank_add_one hA)
    (le_csSup ⟨Fintype.card V, fun _ ⟨_, hA, h⟩ ↦
      h ▸ distinctEigenvalueCount_le_card (mem_hollowSymmPattern_iff.mp hA).1.1⟩ ⟨A₀, hA₀, hk₀⟩)

end Papers.arxiv_2202_02633
