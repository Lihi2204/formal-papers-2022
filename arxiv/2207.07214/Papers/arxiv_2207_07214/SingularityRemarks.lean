module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Xiong, Gui-Xian Tian, Shu-Yu Cui, "More
   on minors of Hermitian (quasi-)Laplacian matrix of the second kind for mixed graphs",
   arXiv:2207.07214, https://arxiv.org/abs/2207.07214. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07214.PrincipalMinors

/-!
# Singularity Remarks for `L(M_G)` and `Q(M_G)` (Section 2, Line 391)

Formalizes the spanning unicyclic extension lemma for cycles in a finite connected mixed graph and
derives the two singularity characterization remarks at line 391 of `arXiv:2207.07214`:

1. `det L(X) = 0` iff every cycle of `X` belongs to `Φ₄`.
2. `det Q(X) = 0` iff every cycle of `X` belongs to `Ψ₄`.

## Main declarations

- `exists_spanning_unicyclic_of_cycle`
- `det_hermitianLapSecond_eq_zero_iff_forall_cycle_phi4`
- `det_hermitianQuasiLapSecond_eq_zero_iff_forall_cycle_psi4`

## Source correspondence

- `Hermitian__quasi-_Laplacian_matrix_of_the_second_kind.tex`:
  - Singularity remarks (line 391): `det_hermitianLapSecond_eq_zero_iff_forall_cycle_phi4`,
    `det_hermitianQuasiLapSecond_eq_zero_iff_forall_cycle_psi4`.

## Formalization Notes

None for the results in this module; the connectedness hypothesis reflects the paper's standing
assumption (Section 1, line 48).
-/

public section

open Finset SimpleGraph
open scoped BigOperators Matrix

namespace Papers.arxiv_2207_07214

section SingularityRemarks

variable {V : Type*}

private lemma path_edges_idxOf_step [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (q : G.Walk u v) (hnodup : q.support.Nodup) {x y : V} (he : s(x, y) ∈ q.edges) :
    x ∈ q.support ∧ y ∈ q.support ∧
      (q.support.idxOf x + 1 = q.support.idxOf y ∨ q.support.idxOf y + 1 = q.support.idxOf x) := by
  induction q with
  | nil => simp at he
  | @cons a b c hadj r ih =>
    rw [Walk.support_cons] at hnodup
    have ⟨ha_not, hr_nodup⟩ := List.nodup_cons.mp hnodup
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with heq | hr
    · rw [Sym2.eq_iff] at heq
      have hb_mem : b ∈ r.support := Walk.start_mem_support r
      have hb_ne : b ≠ a := fun hba ↦ ha_not (hba ▸ hb_mem)
      have hidx_a : (a :: r.support).idxOf a = 0 := List.idxOf_cons_self
      have hidx_b : (a :: r.support).idxOf b = 1 := by
        rw [List.idxOf_cons_ne _ hb_ne.symm]
        cases r with
        | nil => simp
        | cons _ _ => simp
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ hb_mem, Or.inl ?_⟩
        rw [Walk.support_cons, hidx_a, hidx_b]
      · refine ⟨List.mem_cons_of_mem _ hb_mem, List.mem_cons_self, Or.inr ?_⟩
        rw [Walk.support_cons, hidx_a, hidx_b]
    · obtain ⟨hx, hy, hstep⟩ := ih hr_nodup hr
      have hx_ne : x ≠ a := fun hxa ↦ ha_not (hxa ▸ hx)
      have hy_ne : y ≠ a := fun hya ↦ ha_not (hya ▸ hy)
      rw [Walk.support_cons]
      refine ⟨List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy, ?_⟩
      rw [List.idxOf_cons_ne _ hx_ne.symm, List.idxOf_cons_ne _ hy_ne.symm]
      omega

private lemma path_fromEdgeSet_isAcyclic [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (q : G.Walk u v) (hq : q.IsPath) :
    (SimpleGraph.fromEdgeSet (q.edges.toFinset : Set (Sym2 V))).IsAcyclic := by
  intro w r hr
  let P := SimpleGraph.fromEdgeSet (q.edges.toFinset : Set (Sym2 V))
  have hadj_mem : ∀ {x y : V}, P.Adj x y → s(x, y) ∈ q.edges := fun h ↦ by
    simpa [P, SimpleGraph.fromEdgeSet_adj] using h.1
  let S : Finset V := r.support.toFinset
  have hSne : S.Nonempty := ⟨w, List.mem_toFinset.mpr (Walk.start_mem_support r)⟩
  obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image S (fun x ↦ q.support.idxOf x) hSne
  have hm : m ∈ r.support := List.mem_toFinset.mp hmS
  let r' := r.rotate m hm
  have hr' : r'.IsCycle := hr.rotate hm
  have h1 : P.Adj m r'.snd := r'.adj_snd hr'.not_nil
  have h2 : P.Adj m r'.penultimate := (r'.adj_penultimate hr'.not_nil).symm
  obtain ⟨_, hsnd_q, hstep1⟩ := path_edges_idxOf_step q hq.support_nodup (hadj_mem h1)
  obtain ⟨_, hpen_q, hstep2⟩ := path_edges_idxOf_step q hq.support_nodup (hadj_mem h2)
  have hsnd_S : r'.snd ∈ S := by
    rw [List.mem_toFinset]
    have hsnd_eq : r'.snd = r'.getVert 1 := by cases r' <;> rfl
    have hmem : r'.snd ∈ r'.support := hsnd_eq ▸ Walk.getVert_mem_support r' 1
    exact (Walk.mem_support_rotate_iff r m hm).mp hmem
  have hpen_S : r'.penultimate ∈ S := by
    rw [List.mem_toFinset]
    have hmem : r'.penultimate ∈ r'.support :=
      List.mem_of_mem_dropLast (r'.penultimate_mem_dropLast_support hr'.not_nil)
    exact (Walk.mem_support_rotate_iff r m hm).mp hmem
  have hle1 : q.support.idxOf r'.snd ≤ q.support.idxOf m := hmax _ hsnd_S
  have hle2 : q.support.idxOf r'.penultimate ≤ q.support.idxOf m := hmax _ hpen_S
  have hidx_eq : q.support.idxOf r'.snd = q.support.idxOf r'.penultimate := by omega
  have heq : r'.snd = r'.penultimate := by
    have hlt1 : q.support.idxOf r'.snd < q.support.length := List.idxOf_lt_length_of_mem hsnd_q
    have hlt2 : q.support.idxOf r'.penultimate < q.support.length :=
      List.idxOf_lt_length_of_mem hpen_q
    have hget1 : q.support[q.support.idxOf r'.snd]'hlt1 = r'.snd := List.getElem_idxOf hlt1
    have hget2 : q.support[q.support.idxOf r'.penultimate]'hlt2 = r'.penultimate :=
      List.getElem_idxOf hlt2
    rw [← hget1, ← hget2]
    congr 1
  exact hr'.snd_ne_penultimate heq

/-- Any cycle `p` in a finite connected mixed graph `X` extends to a spanning unicyclic subgraph
`edgeSubgraph X E₁` (`E₁ ⊆ E(X)`) containing every edge of `p`. -/
theorem exists_spanning_unicyclic_of_cycle [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (hconn : X.underlyingGraph.Connected)
    {v₀ : V} (p : X.underlyingGraph.Walk v₀ v₀) (hp : p.IsCycle) :
    ∃ E₁ ⊆ X.underlyingGraph.edgeFinset,
      (by classical exact (edgeSubgraph X E₁).IsUnicyclic) ∧
      ∀ e ∈ p.edges, e ∈ E₁ := by
  classical
  cases p with
  | nil => exact absurd Walk.Nil.nil hp.not_nil
  | @cons _ w _ hadj0 q =>
    have hq_path : q.IsPath := by
      have hsup : (Walk.cons hadj0 q).support.tail = q.support := by
        simp [Walk.support_cons]
      have hnodup_q : q.support.Nodup := hsup ▸ hp.support_nodup
      have hq_trail : q.IsTrail := ⟨(List.nodup_cons.mp hp.edges_nodup).2⟩
      exact ⟨hq_trail, hnodup_q⟩
    let P := SimpleGraph.fromEdgeSet (q.edges.toFinset : Set (Sym2 V))
    have hPle : P ≤ X.underlyingGraph := fun x y h ↦ by
      rw [SimpleGraph.fromEdgeSet_adj] at h
      have hmem : s(x, y) ∈ q.edges := List.mem_toFinset.mp h.1
      exact X.underlyingGraph.mem_edgeSet.mp (Walk.edges_subset_edgeSet q hmem)
    have hPac : P.IsAcyclic := path_fromEdgeSet_isAcyclic q hq_path
    obtain ⟨T, hPT, hTle, hT⟩ := hconn.exists_isTree_le_of_le_of_isAcyclic hPle hPac
    have hnotT : ¬ T.Adj v₀ w := by
      intro hTw
      have hqT : ∀ e ∈ q.edges, e ∈ T.edgeSet := fun e he ↦ by
        induction e using Sym2.ind with
        | _ a b =>
          have hab : X.underlyingGraph.Adj a b :=
            X.underlyingGraph.mem_edgeSet.mp (Walk.edges_subset_edgeSet q he)
          exact hPT ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨List.mem_toFinset.mpr he, hab.ne⟩)
      let qT : T.Walk w v₀ := q.transfer T (fun e he ↦ hqT e he)
      let pT : T.Walk v₀ v₀ := Walk.cons hTw qT
      have hpT_cyc : pT.IsCycle := by
        have hsupp : pT.support = (Walk.cons hadj0 q).support := by
          simp [pT, qT, Walk.support_transfer]
        have hedges : pT.edges = (Walk.cons hadj0 q).edges := by
          simp [pT, qT, Walk.edges_transfer]
        exact ⟨⟨⟨hedges ▸ hp.edges_nodup⟩, by simp [pT]⟩, hsupp ▸ hp.support_nodup⟩
      exact hT.isAcyclic pT hpT_cyc
    let E₁ : Finset (Sym2 V) := insert s(v₀, w) T.edgeFinset
    have hsub : E₁ ⊆ X.underlyingGraph.edgeFinset := by
      intro e he
      rw [Finset.mem_insert] at he
      rcases he with rfl | heT
      · exact SimpleGraph.mem_edgeFinset.mpr hadj0
      · exact SimpleGraph.mem_edgeFinset.mpr
          (SimpleGraph.edgeSet_mono hTle (SimpleGraph.mem_edgeFinset.mp heT))
    have hT_le_E₁ : T ≤ edgeSubgraph X E₁ := fun a b hab ↦ by
      rw [edgeSubgraph_adj]
      exact ⟨hTle hab, Finset.mem_insert_of_mem (SimpleGraph.mem_edgeFinset.mpr hab)⟩
    have hconn_E₁ : (edgeSubgraph X E₁).Connected := hT.1.mono hT_le_E₁
    have hnot_mem : s(v₀, w) ∉ T.edgeFinset := fun hm ↦ hnotT (SimpleGraph.mem_edgeFinset.mp hm)
    have hcard_E₁ : (edgeSubgraph X E₁).edgeFinset.card = Fintype.card V := by
      rw [edgeFinset_edgeSubgraph X hsub, Finset.card_insert_of_notMem hnot_mem]
      have hTcard := hT.card_edgeFinset
      omega
    refine ⟨E₁, hsub, ⟨hconn_E₁, hcard_E₁⟩, fun e he ↦ ?_⟩
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | heq
    · exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rw [SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ a b =>
        have hab : X.underlyingGraph.Adj a b :=
          X.underlyingGraph.mem_edgeSet.mp (Walk.edges_subset_edgeSet q heq)
        exact hPT ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨List.mem_toFinset.mpr heq, hab.ne⟩)

private lemma det_eq_submatrix_univ {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℂ) :
    M.det = (M.submatrix (Subtype.val : {x : α // x ∈ (Finset.univ : Finset α)} → α)
      Subtype.val).det := by
  let e : {x : α // x ∈ (Finset.univ : Finset α)} ≃ α := Equiv.subtypeUnivEquiv Finset.mem_univ
  rw [← Matrix.det_submatrix_equiv_self e M]
  rfl

private lemma isUnicyclicComp_of_spanning [Fintype V] (X : MixedGraph V)
    (E₁ : Finset (Sym2 V)) [DecidableRel (edgeSubgraph X E₁).Adj]
    (huni : (edgeSubgraph X E₁).IsUnicyclic)
    (c : (edgeSubgraph X E₁).ConnectedComponent) :
    IsUnicyclicComp X Finset.univ E₁ c := by
  classical
  rw [isUnicyclicComp_iff]
  have hall : ∀ v : V, v ∈ c.supp := fun v ↦ by
    obtain ⟨u, hu⟩ := c.exists_rep
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff c v).mpr
      ((SimpleGraph.ConnectedComponent.sound (huni.1 v u)).trans hu)
  let e : c.supp ≃ V :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, hall v⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcardV : Fintype.card c.supp = Fintype.card V := Fintype.card_congr e
  have hcardE : (compGraph X E₁ c).edgeFinset.card = (edgeSubgraph X E₁).edgeFinset.card := by
    refine Finset.card_bij (fun a _ ↦ Sym2.map Subtype.val a) ?_ ?_ ?_
    · intro a ha
      rw [SimpleGraph.mem_edgeFinset] at ha ⊢
      induction a using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet, compGraph_adj] at ha
        exact ha
    · intro a₁ _ a₂ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro a ha
      rw [SimpleGraph.mem_edgeFinset] at ha
      induction a using Sym2.ind with
      | _ u v =>
        refine ⟨s(⟨u, hall u⟩, ⟨v, hall v⟩), SimpleGraph.mem_edgeFinset.mpr ?_, rfl⟩
        rw [SimpleGraph.mem_edgeSet, compGraph_adj]
        exact ha
  refine ⟨⟨compGraph_connected X E₁ c, ?_⟩, fun _ ↦ Finset.mem_univ _⟩
  rw [hcardE, hcardV, huni.2]

private lemma sum_pos_of_nonempty {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hne : s.Nonempty) (hpos : ∀ i ∈ s, 0 < f i) :
    (∑ i ∈ s, (f i : ℂ)) ≠ 0 := by
  have hnat : 0 < ∑ i ∈ s, f i := by
    obtain ⟨i₀, hi₀⟩ := hne
    calc 0 < f i₀ := hpos i₀ hi₀
      _ ≤ ∑ i ∈ s, f i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi₀
  have hcast : (∑ i ∈ s, (f i : ℂ)) = ((∑ i ∈ s, f i : ℕ) : ℂ) := by push_cast; rfl
  rw [hcast]
  exact Nat.cast_ne_zero.mpr (by omega)

private def liftWalkToComp {V : Type*} (X : MixedGraph V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent)
    (hall : ∀ x : V, x ∈ c.supp) :
    ∀ {a b : V} (q : X.underlyingGraph.Walk a b),
      (∀ e ∈ q.edges, e ∈ E₁) → (compGraph X E₁ c).Walk ⟨a, hall a⟩ ⟨b, hall b⟩
  | _, _, .nil, _ => .nil
  | _, _, .cons h q, hq =>
    .cons ((compGraph_adj X E₁ c _ _).mpr ((edgeSubgraph_adj X E₁ _ _).mpr
      ⟨h, hq _ List.mem_cons_self⟩))
      (liftWalkToComp X E₁ c hall q fun e he ↦ hq e (List.mem_cons_of_mem _ he))

private lemma liftWalkToComp_map {V : Type*} (X : MixedGraph V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent) (hall : ∀ x : V, x ∈ c.supp)
    {a b : V} (q : X.underlyingGraph.Walk a b) (hq : ∀ e ∈ q.edges, e ∈ E₁) :
    (liftWalkToComp X E₁ c hall q hq).map (compHom X E₁ c) = q := by
  induction q with
  | nil => rfl
  | cons _ _ ih =>
    simp only [liftWalkToComp, Walk.map_cons]
    congr 1
    exact ih _

private lemma isCycle_of_map_isCycle {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {ι : H →g G} {u : W} {q : H.Walk u u} (hq : (q.map ι).IsCycle) : q.IsCycle := by
  have h1 : q.edges.Nodup := by
    have hmap : (q.map ι).edges = q.edges.map (Sym2.map ι) := Walk.edges_map ι q
    exact List.Nodup.of_map (Sym2.map ι) (hmap ▸ hq.edges_nodup)
  have h2 : q ≠ .nil := fun hnil ↦ by
    rw [hnil] at hq
    exact hq.not_nil (by simp)
  have h3 : q.support.tail.Nodup := by
    have hmap : (q.map ι).support.tail = q.support.tail.map ι := by
      rw [Walk.support_map, List.map_tail]
    exact List.Nodup.of_map ι (hmap ▸ hq.support_nodup)
  exact ⟨⟨⟨h1⟩, h2⟩, h3⟩

/-- **Singularity Remark for `L(M_G)`** (Section 2, line 391): for a finite connected mixed graph
`X`, `det L(X) = 0` if and only if every cycle of `X` belongs to `Φ₄`. -/
theorem det_hermitianLapSecond_eq_zero_iff_forall_cycle_phi4 [Fintype V] [DecidableEq V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (hconn : X.underlyingGraph.Connected) :
    (hermitianLapSecond X).det = 0 ↔
      ∀ (v : V) (p : X.underlyingGraph.Walk v v), p.IsCycle → walkPhiClass X p = .phi4 := by
  classical
  rw [det_eq_submatrix_univ, det_hermitianLapSecond_principalMinor X Finset.univ]
  constructor
  · intro hdet v p hp
    by_contra hne4
    obtain ⟨E₁, hsub, huni, hedges⟩ := exists_spanning_unicyclic_of_cycle X hconn p hp
    have hSI : IsSubstructureI X Finset.univ E₁ := by
      rw [isSubstructureI_iff]
      refine ⟨hsub, fun c ↦ Or.inr ⟨isUnicyclicComp_of_spanning X E₁ huni c, fun u q hq hq4 ↦ ?_⟩⟩
      have hall : ∀ x : V, x ∈ c.supp := fun x ↦ by
        obtain ⟨y, hy⟩ := c.exists_rep
        exact (SimpleGraph.ConnectedComponent.mem_supp_iff c x).mpr
          ((SimpleGraph.ConnectedComponent.sound (huni.1 x y)).trans hy)
      let pc : (compGraph X E₁ c).Walk ⟨v, hall v⟩ ⟨v, hall v⟩ :=
        liftWalkToComp X E₁ c hall p hedges
      have hmap_pc : pc.map (compHom X E₁ c) = p := liftWalkToComp_map X E₁ c hall p hedges
      have hpc_cyc : pc.IsCycle := isCycle_of_map_isCycle (hmap_pc ▸ hp)
      have huni_c := ((isUnicyclicComp_iff X Finset.univ E₁ c).mp
        (isUnicyclicComp_of_spanning X E₁ huni c)).1
      have hcl_eq := (unicyclic_cycle_class_unique X huni_c (compHom X E₁ c)
        (compHom_injective X E₁ c) pc q hpc_cyc hq).1
      rw [hmap_pc, ← walkPhiClass_compWalkMap, hq4] at hcl_eq
      exact hne4 hcl_eq
    have hne : (substructureIFinset X Finset.univ).Nonempty :=
      ⟨E₁, (mem_substructureIFinset X Finset.univ E₁).mpr hSI⟩
    have hnz := sum_pos_of_nonempty (substructureIFinset X Finset.univ)
      (fun E ↦ 3 ^ countPhiComps X Finset.univ E .phi2 * 4 ^ countPhiComps X Finset.univ E .phi3)
      hne (fun _ _ ↦ Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _))
    have hcast :
        (∑ E ∈ substructureIFinset X Finset.univ,
          ((3 : ℂ) ^ countPhiComps X Finset.univ E .phi2 *
            (4 : ℂ) ^ countPhiComps X Finset.univ E .phi3)) =
        ∑ E ∈ substructureIFinset X Finset.univ,
          ((3 ^ countPhiComps X Finset.univ E .phi2 *
            4 ^ countPhiComps X Finset.univ E .phi3 : ℕ) : ℂ) := by
      refine Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl
    rw [hcast] at hdet
    exact hnz hdet
  · intro hall
    have hempty : substructureIFinset X Finset.univ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro E₁ hE₁
      rw [mem_substructureIFinset, isSubstructureI_iff] at hE₁
      obtain ⟨v₀⟩ := hconn.nonempty
      let c := (edgeSubgraph X E₁).connectedComponentMk v₀
      rcases hE₁.2 c with htree | ⟨huni, hno4⟩
      · rw [isRootlessTreeComp_iff] at htree
        obtain ⟨_, r, hrnot, _⟩ := htree
        exact hrnot (Finset.mem_univ _)
      · have huni' := (isUnicyclicComp_iff X Finset.univ E₁ c).mp huni
        have hnotac := huni'.1.not_isAcyclic
        unfold SimpleGraph.IsAcyclic at hnotac
        push Not at hnotac
        obtain ⟨u, q, hq⟩ := hnotac
        have hq_map : (compWalkMap X E₁ c q).IsCycle := by
          rw [compWalkMap_def]
          exact hq.map (compHom_injective X E₁ c)
        exact hno4 u q hq (hall _ _ hq_map)
    rw [hempty, Finset.sum_empty]

/-- **Singularity Remark for `Q(M_G)`** (Section 2, line 391): for a finite connected mixed graph
`X`, `det Q(X) = 0` if and only if every cycle of `X` belongs to `Ψ₄`. -/
theorem det_hermitianQuasiLapSecond_eq_zero_iff_forall_cycle_psi4 [Fintype V] [DecidableEq V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (hconn : X.underlyingGraph.Connected) :
    (hermitianQuasiLapSecond X).det = 0 ↔
      ∀ (v : V) (p : X.underlyingGraph.Walk v v), p.IsCycle → walkPsiClass X p = .psi4 := by
  classical
  rw [det_eq_submatrix_univ, det_hermitianQuasiLapSecond_principalMinor X Finset.univ]
  constructor
  · intro hdet v p hp
    by_contra hne4
    obtain ⟨E₁, hsub, huni, hedges⟩ := exists_spanning_unicyclic_of_cycle X hconn p hp
    have hSII : IsSubstructureII X Finset.univ E₁ := by
      rw [isSubstructureII_iff]
      refine ⟨hsub, fun c ↦ Or.inr ⟨isUnicyclicComp_of_spanning X E₁ huni c, fun u q hq hq4 ↦ ?_⟩⟩
      have hall : ∀ x : V, x ∈ c.supp := fun x ↦ by
        obtain ⟨y, hy⟩ := c.exists_rep
        exact (SimpleGraph.ConnectedComponent.mem_supp_iff c x).mpr
          ((SimpleGraph.ConnectedComponent.sound (huni.1 x y)).trans hy)
      let pc : (compGraph X E₁ c).Walk ⟨v, hall v⟩ ⟨v, hall v⟩ :=
        liftWalkToComp X E₁ c hall p hedges
      have hmap_pc : pc.map (compHom X E₁ c) = p := liftWalkToComp_map X E₁ c hall p hedges
      have hpc_cyc : pc.IsCycle := isCycle_of_map_isCycle (hmap_pc ▸ hp)
      have huni_c := ((isUnicyclicComp_iff X Finset.univ E₁ c).mp
        (isUnicyclicComp_of_spanning X E₁ huni c)).1
      have hcl_eq := (unicyclic_cycle_class_unique X huni_c (compHom X E₁ c)
        (compHom_injective X E₁ c) pc q hpc_cyc hq).2
      rw [hmap_pc, ← walkPsiClass_compWalkMap, hq4] at hcl_eq
      exact hne4 hcl_eq
    have hne : (substructureIIFinset X Finset.univ).Nonempty :=
      ⟨E₁, (mem_substructureIIFinset X Finset.univ E₁).mpr hSII⟩
    have hnz := sum_pos_of_nonempty (substructureIIFinset X Finset.univ)
      (fun E ↦ 3 ^ countPsiComps X Finset.univ E .psi2 * 4 ^ countPsiComps X Finset.univ E .psi3)
      hne (fun _ _ ↦ Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _))
    have hcast :
        (∑ E ∈ substructureIIFinset X Finset.univ,
          ((3 : ℂ) ^ countPsiComps X Finset.univ E .psi2 *
            (4 : ℂ) ^ countPsiComps X Finset.univ E .psi3)) =
        ∑ E ∈ substructureIIFinset X Finset.univ,
          ((3 ^ countPsiComps X Finset.univ E .psi2 *
            4 ^ countPsiComps X Finset.univ E .psi3 : ℕ) : ℂ) := by
      refine Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl
    rw [hcast] at hdet
    exact hnz hdet
  · intro hall
    have hempty : substructureIIFinset X Finset.univ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro E₁ hE₁
      rw [mem_substructureIIFinset, isSubstructureII_iff] at hE₁
      obtain ⟨v₀⟩ := hconn.nonempty
      let c := (edgeSubgraph X E₁).connectedComponentMk v₀
      rcases hE₁.2 c with htree | ⟨huni, hno4⟩
      · rw [isRootlessTreeComp_iff] at htree
        obtain ⟨_, r, hrnot, _⟩ := htree
        exact hrnot (Finset.mem_univ _)
      · have huni' := (isUnicyclicComp_iff X Finset.univ E₁ c).mp huni
        have hnotac := huni'.1.not_isAcyclic
        unfold SimpleGraph.IsAcyclic at hnotac
        push Not at hnotac
        obtain ⟨u, q, hq⟩ := hnotac
        have hq_map : (compWalkMap X E₁ c q).IsCycle := by
          rw [compWalkMap_def]
          exact hq.map (compHom_injective X E₁ c)
        exact hno4 u q hq (hall _ _ hq_map)
    rw [hempty, Finset.sum_empty]

end SingularityRemarks

end Papers.arxiv_2207_07214
