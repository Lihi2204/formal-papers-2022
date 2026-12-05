module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijia Chen, Jörg Flum, Mingjun Liu, and
   Zhiyang Xun, "On Algorithms Based on Finitely Many Homomorphism Counts", lipics-mfcs-2022-32,
   DOI: https://doi.org/10.4230/LIPIcs.MFCS.2022.32. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Papers.lipics_mfcs_2022_32.Defs
public import Papers.lipics_mfcs_2022_32.FirstOrder
public import Papers.lipics_mfcs_2022_32.HighGirth
public import Papers.lipics_mfcs_2022_32.MorphismEquiv
public import Papers.lipics_mfcs_2022_32.PlanarHelpers
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Nat.Choose.Sum

/-!
# Negative Results for Non-Adaptive Left Query Algorithms (Sections 5 and 6)

Formalization of Sections 5 and 6 of Chen, Flum, Liu, and Xun (MFCS 2022):
- **Lemma 5.1**: reduction from arbitrary `hom` algorithms to `emb` algorithms using only
  connected pattern graphs.
- **Theorem 5.2**: neither the class `P` of planar graphs nor the class `C(3-col)` of
  3-colorable graphs admits a query algorithm (proved unconditionally via `K₅` subdivisions in
  `PlanarHelpers` and Erdős's high-girth non-3-colorable graphs in `HighGirth`).
- **Theorem 6.1**: the FO-definable class `C(∀ x ∃ y E x y)` of graphs without isolated vertices
  has no query algorithm (proved unconditionally via an explicit binomial combination of cliques).
-/

public section

namespace Papers.lipics_mfcs_2022_32

open SimpleGraph FirstOrder FirstOrder.Language

section Lemma51

/-- Connected-component factorization of `homCount`: `hom(F, G)` equals the product of
`hom(C, G)` over all connected components `C` of `F` (multi-component form of Eq. (1)). -/
theorem homCount_eq_prod_connectedComponent {V W : Type*} [Finite V] [Finite W]
    (F : SimpleGraph V) (G : SimpleGraph W) :
    homCount F G =
      ∏ᶠ c : F.ConnectedComponent,
        homCount (F.induce { v : V | F.connectedComponentMk v = c }) G := by
  classical
  have : Finite F.ConnectedComponent :=
    Finite.of_surjective F.connectedComponentMk Quot.mk_surjective
  have : Fintype F.ConnectedComponent := Fintype.ofFinite _
  have : ∀ c : F.ConnectedComponent,
      Finite (F.induce { v : V | F.connectedComponentMk v = c } →g G) := fun _ ↦ finite_hom _ _
  have e : (F →g G) ≃
      ∀ c : F.ConnectedComponent,
        (F.induce { v : V | F.connectedComponentMk v = c } →g G) :=
    { toFun := fun f c ↦
        { toFun := fun v ↦ f v.1
          map_rel' := fun h ↦ f.map_rel h }
      invFun := fun g ↦
        { toFun := fun v ↦ g (F.connectedComponentMk v) ⟨v, rfl⟩
          map_rel' := by
            intro u v huv
            have hcc : F.connectedComponentMk u = F.connectedComponentMk v :=
              ConnectedComponent.eq.mpr huv.reachable
            have hcast : ∀ {c₁ c₂ : F.ConnectedComponent} (h : c₁ = c₂) (x : V)
                (hx : F.connectedComponentMk x = c₁),
                g c₁ ⟨x, hx⟩ = g c₂ ⟨x, hx.trans h⟩ := by
              rintro c₁ _ rfl x hx; rfl
            rw [hcast hcc.symm v rfl]
            exact (g (F.connectedComponentMk u)).map_rel huv }
      left_inv := fun _ ↦ by ext v; rfl
      right_inv := fun g ↦ by
        funext c; ext ⟨v, hv⟩
        dsimp only
        have hcast : ∀ {c₁ c₂ : F.ConnectedComponent} (h : c₁ = c₂) (x : V)
            (hx : F.connectedComponentMk x = c₁),
            g c₁ ⟨x, hx⟩ = g c₂ ⟨x, hx.trans h⟩ := by
          rintro c₁ _ rfl x hx; rfl
        exact hcast hv v rfl }
  rw [finprod_eq_prod_of_fintype, homCount_eq_card_hom, Nat.card_congr e, Nat.card_pi]
  rfl

/-- Every connected component induced subgraph is connected. -/
theorem connected_induce_connectedComponent {V : Type*} (F : SimpleGraph V)
    (c : F.ConnectedComponent) :
    (F.induce { v : V | F.connectedComponentMk v = c }).Connected := by
  obtain ⟨v₀, hv₀⟩ := Quot.exists_rep c
  have hv₀' : F.connectedComponentMk v₀ = c := hv₀
  have : Nonempty ↑{ v : V | F.connectedComponentMk v = c } := ⟨⟨v₀, hv₀'⟩⟩
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
  have hreach : F.Reachable a b := ConnectedComponent.eq.mp (ha.trans hb.symm)
  obtain ⟨p⟩ := hreach
  have hmem : ∀ x ∈ p.support, F.connectedComponentMk x = c := by
    intro x hx
    exact (ConnectedComponent.eq.mpr (p.reachable_of_mem_support hx p.start_mem_support)).trans ha
  exact ⟨Walk.induce { v : V | F.connectedComponentMk v = c } p hmem⟩

/-- **Lemma 5.1**: if for every finite set `K'` of connected graphs there exist `G ∈ C` and
`H ∉ C` agreeing on `emb(F', ·)` for all `F' ∈ K'`, then `C` has no `hom` query algorithm. -/
theorem lemma_5_1 {C : FinGraph → Prop}
    (h : ∀ K' : Finset FinGraph, (∀ F' ∈ K', F'.graph.Connected) →
      ∃ G H : FinGraph, C G ∧ ¬ C H ∧
        ∀ F' ∈ K', embCount F'.graph G.graph = embCount F'.graph H.graph) :
    ¬ HasHomAlgorithm C := by
  classical
  intro hAlg
  rw [hasHomAlgorithm_iff_pairwise] at hAlg
  obtain ⟨k, _, F, hpair⟩ := hAlg
  let m : ℕ := Finset.univ.sup fun i : Fin k ↦ (F i).n
  let K' : Finset FinGraph := (allFinGraphsLe m).filter fun F' ↦ F'.graph.Connected
  obtain ⟨G, H, hCG, hCH, hemb⟩ := h K' (fun F' hF' ↦ (Finset.mem_filter.mp hF').2)
  have hhom : ∀ i : Fin k, homCount (F i).graph G.graph = homCount (F i).graph H.graph := by
    intro i
    rw [homCount_eq_prod_connectedComponent (F i).graph G.graph,
      homCount_eq_prod_connectedComponent (F i).graph H.graph]
    refine finprod_congr fun c ↦ ?_
    have hconn := connected_induce_connectedComponent (F i).graph c
    have hne : Nonempty { v : Fin (F i).n | (F i).graph.connectedComponentMk v = c } :=
      hconn.nonempty
    let Fc : FinGraph :=
      FinGraph.ofSimpleGraph ((F i).graph.induce { v | (F i).graph.connectedComponentMk v = c })
    have hFcIso :=
      FinGraph.isoOfSimpleGraph ((F i).graph.induce { v | (F i).graph.connectedComponentMk v = c })
    rw [← homCount_congr hFcIso Iso.refl, ← homCount_congr hFcIso Iso.refl]
    have hFcConn : Fc.graph.Connected := hFcIso.connected_iff.mpr hconn
    have hFcLe : Fc.n ≤ m := by
      have h1 : Fc.n ≤ (F i).n := by
        rw [FinGraph.ofSimpleGraph_n]
        simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
          (Subtype.val :
            ↑{ v : Fin (F i).n | (F i).graph.connectedComponentMk v = c } → Fin (F i).n)
          Subtype.val_injective
      exact le_trans h1 (Finset.le_sup (f := fun j : Fin k ↦ (F j).n) (Finset.mem_univ i))
    refine homCount_eq_of_forall_connected_embCount_eq hFcConn fun F' hF'conn hF'le ↦ ?_
    exact hemb F' (Finset.mem_filter.mpr ⟨mem_allFinGraphsLe.mpr (le_trans hF'le hFcLe), hF'conn⟩)
  exact hCH ((hpair G H hhom).mp hCG)

end Lemma51

section AbstractInductiveNegativeCriterion

private lemma iso_of_copy_of_card_eq_of_edgeCount_eq {F₁ F₂ : FinGraph}
    (c : F₁.graph.Copy F₂.graph) (hn : F₁.n = F₂.n) (he : F₁.edgeCount = F₂.edgeCount) :
    F₁.Iso F₂ := by
  classical
  have hbij : Function.Bijective c :=
    (Fintype.bijective_iff_injective_and_card c).mpr ⟨c.injective, by simpa using hn⟩
  let eqv : Fin F₁.n ≃ Fin F₂.n := Equiv.ofBijective c hbij
  let fEdge : F₁.graph.edgeSet → F₂.graph.edgeSet := fun e ↦
    ⟨Sym2.map eqv e.1, by
      rcases e with ⟨e, he1⟩
      induction e using Sym2.ind with
      | _ u v => exact c.toHom.map_rel he1⟩
  have hfinj : Function.Injective fEdge := by
    intro e₁ e₂ h12
    apply Subtype.ext
    have hval : Sym2.map eqv e₁.1 = Sym2.map eqv e₂.1 := congrArg Subtype.val h12
    have hmap := congrArg (Sym2.map eqv.symm) hval
    rw [Sym2.map_map, Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id] at hmap
    exact hmap
  have hcardE : Fintype.card F₁.graph.edgeSet = Fintype.card F₂.graph.edgeSet := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← FinGraph.edgeCount_eq_card_edgeSet, ← FinGraph.edgeCount_eq_card_edgeSet]
    exact he
  have hfsurj : Function.Surjective fEdge :=
    ((Fintype.bijective_iff_injective_and_card fEdge).mpr ⟨hfinj, hcardE⟩).2
  rw [FinGraph.iso_iff]
  refine ⟨{ toEquiv := eqv, map_rel_iff' := ?_ }⟩
  intro u v
  constructor
  · intro hadj
    obtain ⟨⟨e, he1⟩, hfe⟩ := hfsurj ⟨s(eqv u, eqv v), hadj⟩
    have hval : Sym2.map eqv e = s(eqv u, eqv v) := congrArg Subtype.val hfe
    have hmap := congrArg (Sym2.map eqv.symm) hval
    rw [Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id] at hmap
    change e = s(eqv.symm (eqv u), eqv.symm (eqv v)) at hmap
    simp only [Equiv.symm_apply_apply] at hmap
    rw [hmap] at he1
    exact he1
  · intro hadj
    exact c.toHom.map_rel hadj

private lemma exists_iso_dedup (K : Finset FinGraph) :
    ∃ S : Finset FinGraph, S ⊆ K ∧
      (∀ F ∈ S, ∀ F' ∈ S, F.Iso F' → F = F') ∧
      (∀ F ∈ K, ∃ F' ∈ S, F.Iso F') := by
  classical
  induction K using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩
  | @insert a K ha ih =>
    obtain ⟨S, hSK, hpair, hcov⟩ := ih
    by_cases hex : ∃ F' ∈ S, a.Iso F'
    · refine ⟨S, Finset.Subset.trans hSK (Finset.subset_insert a K), hpair, fun F hF ↦ ?_⟩
      rcases Finset.mem_insert.mp hF with rfl | hFK
      · exact hex
      · exact hcov F hFK
    · refine ⟨insert a S, Finset.insert_subset_insert a hSK, ?_, fun F hF ↦ ?_⟩
      · intro F hF F' hF' hiso
        rcases Finset.mem_insert.mp hF with rfl | hFS <;>
          rcases Finset.mem_insert.mp hF' with rfl | hF'S
        · rfl
        · exact False.elim (hex ⟨F', hF'S, hiso⟩)
        · exact False.elim (hex ⟨F, hFS, hiso.symm⟩)
        · exact hpair F hFS F' hF'S hiso
      · rcases Finset.mem_insert.mp hF with rfl | hFK
        · exact ⟨F, Finset.mem_insert_self F S, FinGraph.Iso.refl F⟩
        · obtain ⟨F', hF'S, hiso⟩ := hcov F hFK
          exact ⟨F', Finset.mem_insert_of_mem hF'S, hiso⟩

private lemma mulCopy_mem_of_disjUnion_closed {C : FinGraph → Prop}
    (hiso : IsIsoClosed C)
    (hdisj : ∀ G H : FinGraph, C G → C H → C (G.disjUnion H))
    {G : FinGraph} (hCG : C G) (ℓ : ℕ) (hℓ : 0 < ℓ) :
    C (G.mulCopy ℓ hℓ) := by
  induction ℓ with
  | zero => exact False.elim (Nat.lt_irrefl 0 hℓ)
  | succ k ih =>
    cases k with
    | zero =>
      have e : (G.mulCopy 1 (Nat.zero_lt_one)).graph ≃g G.graph :=
        (FinGraph.isoMulCopy 1 Nat.zero_lt_one G).trans
          { toEquiv := Equiv.uniqueProd (Fin G.n) (Fin 1)
            map_rel_iff' := by
              intro a b
              simp only [disjointCopy_adj, Equiv.uniqueProd_apply]
              exact ⟨fun h ↦ ⟨Subsingleton.elim _ _, h⟩, fun h ↦ h.2⟩ }
      exact (hiso.iff_of_iso (FinGraph.iso_iff.mpr ⟨e⟩)).mpr hCG
    | succ m =>
      have hm : 0 < m + 1 := Nat.succ_pos m
      have hCprev : C (G.mulCopy (m + 1) hm) := ih hm
      have hU : C ((G.mulCopy (m + 1) hm).disjUnion G) := hdisj _ _ hCprev hCG
      have e1 : (G.mulCopy (m + 2) (Nat.succ_pos _)).graph ≃g
          disjointCopy (m + 2) G.graph := FinGraph.isoMulCopy (m + 2) _ G
      have e2 : ((G.mulCopy (m + 1) hm).disjUnion G).graph ≃g
          disjointCopy (m + 1) G.graph ⊕g G.graph :=
        (FinGraph.isoDisjUnion _ _).trans (Iso.sumCongr (FinGraph.isoMulCopy (m + 1) hm G) Iso.refl)
      have e3 : disjointCopy (m + 2) G.graph ≃g disjointCopy (m + 1) G.graph ⊕g G.graph :=
        { toEquiv :=
            { toFun := fun ⟨i, u⟩ ↦ Fin.lastCases (Sum.inr u) (fun i' ↦ Sum.inl (i', u)) i
              invFun := Sum.elim (fun ⟨i', u⟩ ↦ (i'.castSucc, u)) (fun u ↦ (Fin.last (m + 1), u))
              left_inv := fun ⟨i, u⟩ ↦ by
                refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> simp
              right_inv := by
                rintro (⟨i', u⟩ | u) <;> simp }
          map_rel_iff' := by
            intro ⟨i, u⟩ ⟨j, v⟩
            dsimp only
            refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
            · simp [disjointCopy_adj]
            · simp [disjointCopy_adj, (Fin.castSucc_ne_last j').symm]
            · simp [disjointCopy_adj, Fin.castSucc_ne_last i']
            · simp [disjointCopy_adj] }
      exact (hiso.iff_of_iso (FinGraph.iso_iff.mpr ⟨(e1.trans e3).trans e2.symm⟩)).mpr hU

/-- Abstract inductive criterion underlying Theorem 5.2 (Section 5): any isomorphism-closed,
`Copy`-downward-closed, disjoint-union-closed graph class containing `K₁` and possessing for every
`m` a non-member whose `≤ m`-vertex subgraphs all belong to the class admits no `hom` algorithm. -/
theorem no_homAlgorithm_of_disjointUnion_copy_downward {C : FinGraph → Prop}
    (hiso : IsIsoClosed C)
    (hK1 : C (FinGraph.complete 1 Nat.zero_lt_one))
    (hdisj : ∀ G H : FinGraph, C G → C H → C (G.disjUnion H))
    (hcopy : ∀ F G : FinGraph, Nonempty (F.graph.Copy G.graph) → C G → C F)
    (hhigh : ∀ m : ℕ, ∃ H : FinGraph, ¬ C H ∧
      ∀ F : FinGraph, F.n ≤ m → Nonempty (F.graph.Copy H.graph) → C F) :
    ¬ HasHomAlgorithm C := by
  classical
  have hkey : ∀ n : ℕ, ∀ S : Finset FinGraph, S.card = n →
      (∀ F ∈ S, F.graph.Connected) →
      (∀ F ∈ S, ∀ F' ∈ S, F.Iso F' → F = F') →
      ∃ G H : FinGraph, C G ∧ ¬ C H ∧
        ∀ F ∈ S, embCount F.graph G.graph = embCount F.graph H.graph := by
    intro n
    induction n with
    | zero =>
      intro S hSc _ _
      obtain ⟨H, hCH, _⟩ := hhigh 0
      refine ⟨FinGraph.complete 1 Nat.zero_lt_one, H, hK1, hCH, fun F hF ↦ ?_⟩
      exact False.elim (Finset.notMem_empty F (Finset.card_eq_zero.mp hSc ▸ hF))
    | succ k ih =>
      intro S hSc hconn hnodup
      by_cases hmem : ∃ F ∈ S, C F
      · let SC : Finset FinGraph := S.filter C
        have hSCne : SC.Nonempty := by
          obtain ⟨F, hFS, hCF⟩ := hmem
          exact ⟨F, Finset.mem_filter.mpr ⟨hFS, hCF⟩⟩
        let score : FinGraph → ℕ := fun F ↦ F.n * (F.n * F.n + 1) + F.edgeCount
        obtain ⟨F, hFSC, hFmin⟩ := SC.exists_min_image score hSCne
        have hFS : F ∈ S := (Finset.mem_filter.mp hFSC).1
        have hCF : C F := (Finset.mem_filter.mp hFSC).2
        have hFconn : F.graph.Connected := hconn F hFS
        let S' : Finset FinGraph := S.erase F
        have hS'c : S'.card = k := by
          rw [Finset.card_erase_of_mem hFS, hSc]; omega
        obtain ⟨G₀, H₀, hCG₀, hCH₀, hemb₀⟩ := ih S' hS'c
          (fun F' hF' ↦ hconn F' (Finset.mem_of_mem_erase hF'))
          (fun F₁ h1 F₂ h2 ↦ hnodup F₁ (Finset.mem_of_mem_erase h1) F₂
            (Finset.mem_of_mem_erase h2))
        have hzero : ∀ F' ∈ S', embCount F'.graph F.graph = 0 := by
          intro F' hF'
          have hF'S : F' ∈ S := Finset.mem_of_mem_erase hF'
          have hF'ne : F' ≠ F := (Finset.mem_erase.mp hF').1
          rw [embCount_eq_zero_iff]
          refine ⟨fun c ↦ hF'ne ?_⟩
          have hCF' : C F' := hcopy F' F ⟨c⟩ hCF
          have hF'SC : F' ∈ SC := Finset.mem_filter.mpr ⟨hF'S, hCF'⟩
          have hle_score : score F ≤ score F' := hFmin F' hF'SC
          have hnle : F'.n ≤ F.n := by
            simpa using Fintype.card_le_of_injective c c.injective
          have he_le : F'.edgeCount ≤ F.edgeCount := by
            rw [FinGraph.edgeCount_eq_card_edgeSet, FinGraph.edgeCount_eq_card_edgeSet]
            refine Nat.card_le_card_of_injective
              (fun e : F'.graph.edgeSet ↦
                (⟨Sym2.map c e.1, by
                  rcases e with ⟨e, he1⟩
                  induction e using Sym2.ind with
                  | _ u v => exact c.toHom.map_rel he1⟩ : F.graph.edgeSet)) ?_
            intro e₁ e₂ h12
            apply Subtype.ext
            exact Sym2.map.injective c.injective (congrArg Subtype.val h12)
          have hed_ub : F'.edgeCount ≤ F'.n * F'.n := by
            rw [FinGraph.edgeCount_eq_card_edgeSet, Nat.card_eq_fintype_card]
            have h1 : Fintype.card F'.graph.edgeSet ≤ Fintype.card (Fin F'.n × Fin F'.n) := by
              refine Fintype.card_le_of_injective
                (fun e : F'.graph.edgeSet ↦ (Quot.out e.1)) ?_
              intro e₁ e₂ h12
              apply Subtype.ext
              have hq : Quot.mk (Sym2.Rel (Fin F'.n)) (Quot.out e₁.1) =
                  Quot.mk (Sym2.Rel (Fin F'.n)) (Quot.out e₂.1) :=
                congrArg (Quot.mk (Sym2.Rel (Fin F'.n))) h12
              rwa [Quot.out_eq, Quot.out_eq] at hq
            simpa using h1
          have hneq : F'.n = F.n := by
            by_contra hne
            have hlt : F'.n + 1 ≤ F.n := by omega
            have h1 : F'.n * (F'.n * F'.n + 1) + F'.edgeCount < F.n * (F.n * F.n + 1) := by
              have hsq : F'.n * F'.n ≤ F.n * F.n := Nat.mul_le_mul hnle hnle
              nlinarith
            dsimp only [score] at hle_score
            omega
          have heeq : F'.edgeCount = F.edgeCount := by
            dsimp only [score] at hle_score
            rw [hneq] at hle_score
            omega
          exact hnodup F' hF'S F hFS (iso_of_copy_of_card_eq_of_edgeCount_eq c hneq heeq)
        have hautPos : 0 < autCount F.graph := autCount_pos F.graph
        have hFF : embCount F.graph F.graph = autCount F.graph := embCount_self F.graph
        have hmul_copy : ∀ (G : FinGraph) (ℓ : ℕ) (hℓ : 0 < ℓ) (X : FinGraph),
            X.graph.Connected →
            embCount X.graph (G.mulCopy ℓ hℓ).graph = ℓ * embCount X.graph G.graph := by
          intro G ℓ hℓ X hXc
          rw [embCount_congr Iso.refl (FinGraph.isoMulCopy ℓ hℓ G)]
          exact embCount_disjointCopy_right_of_connected hXc ℓ G.graph
        have hdisj_emb : ∀ (G₁ G₂ X : FinGraph), X.graph.Connected →
            embCount X.graph (G₁.disjUnion G₂).graph =
              embCount X.graph G₁.graph + embCount X.graph G₂.graph := by
          intro G₁ G₂ X hXc
          rw [embCount_congr Iso.refl (FinGraph.isoDisjUnion G₁ G₂)]
          exact embCount_sum_right_of_connected hXc G₁.graph G₂.graph
        have hmulCopy_notC : ∀ (H : FinGraph) (ℓ : ℕ) (hℓ : 0 < ℓ),
            ¬ C H → ¬ C (H.mulCopy ℓ hℓ) := by
          intro H ℓ hℓ hnotC hCm
          apply hnotC
          refine hcopy H (H.mulCopy ℓ hℓ) ⟨?_⟩ hCm
          have c0 : H.graph.Copy (disjointCopy ℓ H.graph) :=
            { toHom :=
                { toFun := fun v ↦ (⟨0, hℓ⟩, v)
                  map_rel' := fun h ↦ disjointCopy_adj.mpr ⟨rfl, h⟩ }
              injective' := fun _ _ h ↦ congrArg Prod.snd h }
          exact (FinGraph.isoMulCopy ℓ hℓ H).symm.toCopy.comp c0
        have hdisj_left_notC : ∀ (G₁ G₂ : FinGraph), ¬ C G₁ → ¬ C (G₁.disjUnion G₂) := by
          intro G₁ G₂ hnotC hCd
          apply hnotC
          refine hcopy G₁ (G₁.disjUnion G₂) ⟨?_⟩ hCd
          have c0 : G₁.graph.Copy (G₁.graph ⊕g G₂.graph) :=
            { toHom :=
                { toFun := Sum.inl
                  map_rel' := fun h ↦ by simpa using h }
              injective' := Sum.inl_injective }
          exact (FinGraph.isoDisjUnion G₁ G₂).symm.toCopy.comp c0
        set a := embCount F.graph G₀.graph
        set b := embCount F.graph H₀.graph
        rcases lt_trichotomy a b with hab | hab | hab
        · have hba : 0 < b - a := Nat.sub_pos_of_lt hab
          let G := (G₀.mulCopy (autCount F.graph) hautPos).disjUnion (F.mulCopy (b - a) hba)
          let H := H₀.mulCopy (autCount F.graph) hautPos
          refine ⟨G, H,
            hdisj _ _ (mulCopy_mem_of_disjUnion_closed hiso hdisj hCG₀ _ hautPos)
              (mulCopy_mem_of_disjUnion_closed hiso hdisj hCF _ hba),
            hmulCopy_notC H₀ _ hautPos hCH₀, ?_⟩
          intro X hXS
          by_cases hXF : X = F
          · rcases hXF with rfl
            rw [hdisj_emb _ _ _ hFconn, hmul_copy _ _ _ _ hFconn, hmul_copy _ _ _ _ hFconn,
              hmul_copy _ _ _ _ hFconn, hFF]
            change autCount X.graph * a + (b - a) * autCount X.graph = autCount X.graph * b
            have : a + (b - a) = b := Nat.add_sub_cancel' (Nat.le_of_lt hab)
            nlinarith
          · have hXS' : X ∈ S' := Finset.mem_erase.mpr ⟨hXF, hXS⟩
            have hXc : X.graph.Connected := hconn X hXS
            rw [hdisj_emb _ _ _ hXc, hmul_copy _ _ _ _ hXc, hmul_copy _ _ _ _ hXc,
              hmul_copy _ _ _ _ hXc, hzero X hXS', mul_zero, add_zero, hemb₀ X hXS']
        · refine ⟨G₀, H₀, hCG₀, hCH₀, fun X hXS ↦ ?_⟩
          by_cases hXF : X = F
          · rcases hXF with rfl; exact hab
          · exact hemb₀ X (Finset.mem_erase.mpr ⟨hXF, hXS⟩)
        · have hab' : 0 < a - b := Nat.sub_pos_of_lt hab
          let G := G₀.mulCopy (autCount F.graph) hautPos
          let H := (H₀.mulCopy (autCount F.graph) hautPos).disjUnion (F.mulCopy (a - b) hab')
          refine ⟨G, H,
            mulCopy_mem_of_disjUnion_closed hiso hdisj hCG₀ _ hautPos,
            hdisj_left_notC _ _ (hmulCopy_notC H₀ _ hautPos hCH₀), ?_⟩
          intro X hXS
          by_cases hXF : X = F
          · rcases hXF with rfl
            rw [hdisj_emb _ _ _ hFconn, hmul_copy _ _ _ _ hFconn, hmul_copy _ _ _ _ hFconn,
              hmul_copy _ _ _ _ hFconn, hFF]
            change autCount X.graph * a = autCount X.graph * b + (a - b) * autCount X.graph
            have : b + (a - b) = a := Nat.add_sub_cancel' (Nat.le_of_lt hab)
            nlinarith
          · have hXS' : X ∈ S' := Finset.mem_erase.mpr ⟨hXF, hXS⟩
            have hXc : X.graph.Connected := hconn X hXS
            rw [hdisj_emb _ _ _ hXc, hmul_copy _ _ _ _ hXc, hmul_copy _ _ _ _ hXc,
              hmul_copy _ _ _ _ hXc, hzero X hXS', mul_zero, add_zero, hemb₀ X hXS']
      · let m := S.sup FinGraph.n
        obtain ⟨H, hCH, hHsub⟩ := hhigh m
        refine ⟨FinGraph.complete 1 Nat.zero_lt_one, H, hK1, hCH, fun F hFS ↦ ?_⟩
        have hnotCF : ¬ C F := fun hCF ↦ hmem ⟨F, hFS, hCF⟩
        have h1 : embCount F.graph (FinGraph.complete 1 Nat.zero_lt_one).graph = 0 := by
          rw [embCount_eq_zero_iff]
          exact ⟨fun c ↦ hnotCF (hcopy F _ ⟨c⟩ hK1)⟩
        have h2 : embCount F.graph H.graph = 0 := by
          rw [embCount_eq_zero_iff]
          exact ⟨fun c ↦ hnotCF (hHsub F (Finset.le_sup (f := FinGraph.n) hFS) ⟨c⟩)⟩
        rw [h1, h2]
  refine lemma_5_1 fun K' hK'conn ↦ ?_
  obtain ⟨S, hSK', hnodup, hcov⟩ := exists_iso_dedup K'
  obtain ⟨G, H, hCG, hCH, hemb⟩ := hkey S.card S rfl
    (fun F hF ↦ hK'conn F (hSK' hF)) hnodup
  refine ⟨G, H, hCG, hCH, fun F hFK' ↦ ?_⟩
  obtain ⟨F', hF'S, hisoF⟩ := hcov F hFK'
  obtain ⟨e⟩ := FinGraph.iso_iff.mp hisoF
  rw [embCount_congr e Iso.refl, embCount_congr e Iso.refl]
  exact hemb F' hF'S

end AbstractInductiveNegativeCriterion

section Theorem52

/-- **Theorem 5.2 (Planarity)**: the class `P` of planar graphs has no `hom` query algorithm. -/
theorem theorem_5_2_planar : ¬ HasHomAlgorithm planarClass := by
  refine no_homAlgorithm_of_disjointUnion_copy_downward ?_ ?_ ?_ ?_
    exists_nonplanar_with_planar_small_subgraphs
  · rw [isIsoClosed_iff]
    intro G H hiso
    obtain ⟨e⟩ := FinGraph.iso_iff.mp hiso
    simp only [planarClass_iff]
    exact e.isTopologicallyPlanar_iff
  · rw [planarClass_iff]
    exact isTopologicallyPlanar_of_isAcyclic (by
      intro u p hp
      have hlen := hp.three_le_length
      have hcard : p.support.tail.length ≤ 1 := by
        have h := List.Nodup.length_le_card hp.support_nodup
        rw [Fintype.card_fin] at h
        exact h
      rw [List.length_tail, Walk.length_support] at hcard
      omega)
  · intro G H hG hH
    rw [planarClass_iff] at hG hH ⊢
    exact (FinGraph.isoDisjUnion G H).isTopologicallyPlanar_iff.mpr
      (isTopologicallyPlanar_sum hG hH)
  · intro F G ⟨c⟩ hG
    rw [planarClass_iff] at hG ⊢
    exact c.isTopologicallyPlanar hG

/-- **Theorem 5.2 (3-Colorability)**: the class `C(3-col)` of 3-colorable graphs has no `hom`
query algorithm. -/
theorem theorem_5_2_threeColorable : ¬ HasHomAlgorithm threeColorableClass := by
  refine no_homAlgorithm_of_disjointUnion_copy_downward ?_ ?_ ?_ ?_
    exists_highGirth_not_threeColorable
  · rw [isIsoClosed_iff]
    intro G H hiso
    obtain ⟨e⟩ := FinGraph.iso_iff.mp hiso
    simp only [threeColorableClass_iff]
    exact ⟨fun ⟨c⟩ ↦ ⟨c.comp e.symm.toHom⟩, fun ⟨c⟩ ↦ ⟨c.comp e.toHom⟩⟩
  · rw [threeColorableClass_iff]
    exact ⟨{ toFun := fun _ ↦ 0, map_rel' := fun h ↦ False.elim (h (Subsingleton.elim _ _)) }⟩
  · intro G H hG hH
    rw [threeColorableClass_iff] at hG hH ⊢
    obtain ⟨cG⟩ := hG
    obtain ⟨cH⟩ := hH
    let cSum : (G.graph ⊕g H.graph).Coloring (Fin 3) :=
      { toFun := Sum.elim cG cH
        map_rel' := by
          rintro (a | a) (b | b) h
          · exact cG.valid h
          · exact False.elim (by simp at h)
          · exact False.elim (by simp at h)
          · exact cH.valid h }
    exact ⟨cSum.comp (FinGraph.isoDisjUnion G H).toHom⟩
  · intro F G ⟨c⟩ hG
    rw [threeColorableClass_iff] at hG ⊢
    obtain ⟨col⟩ := hG
    exact ⟨col.comp c.toHom⟩

/-- **Theorem 5.2**: neither planar graphs `P` nor 3-colorable graphs `C(3-col)` admit a query
algorithm. -/
theorem theorem_5_2 : ¬ HasHomAlgorithm planarClass ∧ ¬ HasHomAlgorithm threeColorableClass :=
  ⟨theorem_5_2_planar, theorem_5_2_threeColorable⟩

end Theorem52

section Theorem61IsolatedVertices

/-- The FO sentence `∀ x ∃ y E x y` defining graphs with no isolated vertices (Section 6). -/
noncomputable def noIsolatedSentence : Language.graph.Sentence :=
  ((adjAtom 0 1).ex).all

/-- `noIsolatedClass` is precisely `C(∀ x ∃ y E x y)`. -/
theorem foClass_noIsolatedSentence : noIsolatedClass = foClass noIsolatedSentence := by
  funext G
  apply propext
  let := G.graph.structure
  rw [noIsolatedClass_iff, foClass_iff]
  unfold noIsolatedSentence
  change _ ↔ @BoundedFormula.Realize _ (Fin G.n) G.graph.structure Empty 0
    ((adjAtom 0 1).ex).all default default
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, SimpleGraph.IsIsolated,
    not_forall, not_not]
  refine forall_congr' fun u ↦ exists_congr fun v ↦ ?_
  have h0 : Fin.snoc (α := fun _ : Fin 2 ↦ Fin G.n)
      (Fin.snoc (α := fun _ : Fin 1 ↦ Fin G.n) default u) v 0 = u := by
    simp [Fin.snoc]
  have h1 : Fin.snoc (α := fun _ : Fin 2 ↦ Fin G.n)
      (Fin.snoc (α := fun _ : Fin 1 ↦ Fin G.n) default u) v 1 = v := by
    simp [Fin.snoc]
  change G.graph.Adj u v ↔
    G.graph.Adj (Fin.snoc (α := fun _ : Fin 2 ↦ Fin G.n)
      (Fin.snoc (α := fun _ : Fin 1 ↦ Fin G.n) default u) v 0)
      (Fin.snoc (α := fun _ : Fin 2 ↦ Fin G.n)
        (Fin.snoc (α := fun _ : Fin 1 ↦ Fin G.n) default u) v 1)
  rw [h0, h1]

private lemma descFactorial_mul_factorial (n d : ℕ) (h : d ≤ n) :
    Nat.descFactorial n d * Nat.factorial (n - d) = Nat.factorial n := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hd : d ≤ n := Nat.le_of_succ_le h
    have hsub : n - d = (n - (d + 1)) + 1 := by omega
    rw [Nat.descFactorial_succ]
    calc (n - d) * Nat.descFactorial n d * Nat.factorial (n - (d + 1))
        = Nat.descFactorial n d * ((n - (d + 1) + 1) * Nat.factorial (n - (d + 1))) := by
          rw [← hsub]; ring
      _ = Nat.descFactorial n d * Nat.factorial (n - d) := by
          rw [hsub, Nat.factorial_succ]
      _ = Nat.factorial n := ih hd

private lemma choose_mul_descFactorial_eq (M n d : ℕ) (hdn : d ≤ n) (hnM : n ≤ M) :
    Nat.choose M n * Nat.descFactorial n d =
      Nat.descFactorial M d * Nat.choose (M - d) (n - d) := by
  have h1 : Nat.choose M n * (Nat.factorial n * Nat.factorial (M - n)) = Nat.factorial M := by
    rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hnM]
  have h2 : Nat.descFactorial n d * Nat.factorial (n - d) = Nat.factorial n :=
    descFactorial_mul_factorial n d hdn
  have h3 : Nat.descFactorial M d * Nat.factorial (M - d) = Nat.factorial M :=
    descFactorial_mul_factorial M d (le_trans hdn hnM)
  have h4 : Nat.choose (M - d) (n - d) * (Nat.factorial (n - d) * Nat.factorial (M - n)) =
      Nat.factorial (M - d) := by
    have hsub : M - d - (n - d) = M - n := by omega
    rw [← hsub, ← mul_assoc,
      Nat.choose_mul_factorial_mul_factorial (Nat.sub_le_sub_right hnM d)]
  have hpos : 0 < Nat.factorial (n - d) * Nat.factorial (M - n) :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc (Nat.choose M n * Nat.descFactorial n d) * (Nat.factorial (n - d) * Nat.factorial (M - n))
      = Nat.choose M n * ((Nat.descFactorial n d * Nat.factorial (n - d)) *
          Nat.factorial (M - n)) := by ring
    _ = Nat.choose M n * (Nat.factorial n * Nat.factorial (M - n)) := by rw [h2]
    _ = Nat.factorial M := h1
    _ = Nat.descFactorial M d * Nat.factorial (M - d) := h3.symm
    _ = Nat.descFactorial M d * (Nat.choose (M - d) (n - d) *
          (Nat.factorial (n - d) * Nat.factorial (M - n))) := by rw [h4]
    _ = (Nat.descFactorial M d * Nat.choose (M - d) (n - d)) *
          (Nat.factorial (n - d) * Nat.factorial (M - n)) := by ring

private lemma sum_even_eq_sum_odd_choose_descFactorial (M d : ℕ) (hdM : d < M) :
    ∑ n ∈ (Finset.range (M + 1)).filter Even, Nat.choose M n * Nat.descFactorial n d =
      ∑ n ∈ (Finset.range (M + 1)).filter Odd, Nat.choose M n * Nat.descFactorial n d := by
  have halt : ∑ n ∈ Finset.range (M + 1),
      (-1 : ℤ) ^ n * ((Nat.choose M n * Nat.descFactorial n d : ℕ) : ℤ) = 0 := by
    have hfilt : ∑ n ∈ Finset.range (M + 1),
        (-1 : ℤ) ^ n * ((Nat.choose M n * Nat.descFactorial n d : ℕ) : ℤ) =
        ∑ n ∈ (Finset.range (M + 1)).filter (d ≤ ·),
          (-1 : ℤ) ^ n * ((Nat.choose M n * Nat.descFactorial n d : ℕ) : ℤ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs with h
      · rfl
      · have h0 : Nat.descFactorial n d = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        simp [h0]
    have hbij : ∑ n ∈ (Finset.range (M + 1)).filter (d ≤ ·),
        (-1 : ℤ) ^ n * ((Nat.choose M n * Nat.descFactorial n d : ℕ) : ℤ) =
        ∑ j ∈ Finset.range (M - d + 1),
          ((-1 : ℤ) ^ d * (Nat.descFactorial M d : ℤ)) *
            ((-1 : ℤ) ^ j * (Nat.choose (M - d) j : ℤ)) := by
      refine Finset.sum_nbij' (fun n ↦ n - d) (fun j ↦ d + j) ?_ ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
      · intro n hn
        have := (Finset.mem_filter.mp hn).2; omega
      · intro j _; omega
      · intro n hn
        have h1 := Finset.mem_filter.mp hn
        have hnM : n ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1.1)
        have hdn : d ≤ n := h1.2
        have hpow : (-1 : ℤ) ^ n = (-1 : ℤ) ^ d * (-1 : ℤ) ^ (n - d) := by
          rw [← pow_add, Nat.add_sub_of_le hdn]
        have hch := choose_mul_descFactorial_eq M n d hdn hnM
        rw [hpow, hch]
        push_cast
        ring
    have hbinom : ∑ j ∈ Finset.range (M - d + 1),
        (-1 : ℤ) ^ j * (Nat.choose (M - d) j : ℤ) = 0 := by
      have hpow := add_pow (-1 : ℤ) 1 (M - d)
      have hzero : ((-1 : ℤ) + 1) ^ (M - d) = 0 := by
        rw [neg_add_cancel, zero_pow (by omega : M - d ≠ 0)]
      rw [hzero] at hpow
      simpa [mul_one, one_pow] using hpow.symm
    rw [hfilt, hbij, ← Finset.mul_sum, hbinom, mul_zero]
  have hpart : (∑ n ∈ (Finset.range (M + 1)).filter Even,
        ((Nat.choose M n * Nat.descFactorial n d : ℕ) : ℤ)) -
      (∑ n ∈ (Finset.range (M + 1)).filter Odd,
        ((Nat.choose M n * Nat.descFactorial n d : ℕ) : ℤ)) = 0 := by
    have hdisj : Disjoint ((Finset.range (M + 1)).filter Even)
        ((Finset.range (M + 1)).filter Odd) :=
      Finset.disjoint_filter.mpr fun n _ he ho ↦ (Nat.not_even_iff_odd.mpr ho) he
    have hunion : (Finset.range (M + 1)).filter Even ∪ (Finset.range (M + 1)).filter Odd =
        Finset.range (M + 1) := by
      ext n
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ by
        rcases Nat.even_or_odd n with he | ho
        · exact Or.inl ⟨h, he⟩
        · exact Or.inr ⟨h, ho⟩⟩
    rw [← hunion, Finset.sum_union hdisj] at halt
    have heven : ∑ n ∈ (Finset.range (M + 1)).filter Even,
        (-1 : ℤ) ^ n * ((Nat.choose M n * Nat.descFactorial n d : ℕ) : ℤ) =
        ∑ n ∈ (Finset.range (M + 1)).filter Even,
          ((Nat.choose M n * Nat.descFactorial n d : ℕ) : ℤ) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [(Finset.mem_filter.mp hn).2.neg_one_pow, one_mul]
    have hodd : ∑ n ∈ (Finset.range (M + 1)).filter Odd,
        (-1 : ℤ) ^ n * ((Nat.choose M n * Nat.descFactorial n d : ℕ) : ℤ) =
        - ∑ n ∈ (Finset.range (M + 1)).filter Odd,
          ((Nat.choose M n * Nat.descFactorial n d : ℕ) : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [(Finset.mem_filter.mp hn).2.neg_one_pow, neg_one_mul]
    rw [heven, hodd] at halt
    linarith
  have heqZ : ((∑ n ∈ (Finset.range (M + 1)).filter Even,
        Nat.choose M n * Nat.descFactorial n d : ℕ) : ℤ) =
      ((∑ n ∈ (Finset.range (M + 1)).filter Odd,
        Nat.choose M n * Nat.descFactorial n d : ℕ) : ℤ) := by
    push_cast at hpart ⊢
    linarith
  exact Int.ofNat.inj heqZ

private def cliqueUnionGraph (s : Finset ℕ) (mult : ℕ → ℕ) :
    SimpleGraph (Σ n : s, Fin (mult n.1) × Fin n.1) where
  Adj a b := a.1 = b.1 ∧ a.2.1.val = b.2.1.val ∧ a.2.2.val ≠ b.2.2.val
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2.2 rfl⟩

private lemma embCount_cliqueUnionGraph_of_connected {V : Type*} [Fintype V]
    {F : SimpleGraph V} (hF : F.Connected) (s : Finset ℕ) (mult : ℕ → ℕ) :
    embCount F (cliqueUnionGraph s mult) =
      ∑ n ∈ s, mult n * Nat.descFactorial n (Fintype.card V) := by
  classical
  obtain ⟨v₀⟩ := hF.nonempty
  have hval_cast : ∀ {n₁ n₂ : s} (h : n₁ = n₂) (x : Fin n₁.1),
      (h ▸ x : Fin n₂.1).val = x.val := by
    rintro _ _ rfl x; rfl
  have e : F.Copy (cliqueUnionGraph s mult) ≃
      Σ n : s, Σ _ : Fin (mult n.1), F.Copy (completeGraph (Fin n.1)) :=
    { toFun := fun f ↦
        have hconst : ∀ v : V, (f v).1 = (f v₀).1 ∧ (f v).2.1.val = (f v₀).2.1.val := fun v ↦ by
          obtain ⟨p⟩ := hF v₀ v
          induction p with
          | nil => exact ⟨rfl, rfl⟩
          | @cons a b c hab _ ih =>
            have h1 := f.toHom.map_rel hab
            exact ⟨ih.1.trans h1.1.symm, ih.2.trans h1.2.1.symm⟩
        ⟨(f v₀).1, (f v₀).2.1,
          { toHom :=
              { toFun := fun v ↦ (hconst v).1 ▸ (f v).2.2
                map_rel' := fun {u w} huw ↦ by
                  have h1 := f.toHom.map_rel huw
                  have h2 := h1.2.2
                  intro heq
                  have hval := congrArg Fin.val heq
                  rw [hval_cast, hval_cast] at hval
                  exact h2 hval }
            injective' := fun u w huw ↦ f.injective (by
              have hval : (f u).2.2.val = (f w).2.2.val := by
                have h1 := congrArg Fin.val huw
                change ((hconst u).1 ▸ (f u).2.2 : Fin (f v₀).1.1).val =
                  ((hconst w).1 ▸ (f w).2.2 : Fin (f v₀).1.1).val at h1
                rwa [hval_cast, hval_cast] at h1
              have hu := hconst u; have hw := hconst w
              rcases hfu : f u with ⟨nu, mu, xu⟩
              rcases hfw : f w with ⟨nw, mw, xw⟩
              rw [hfu] at hu hval; rw [hfw] at hw hval
              have hn : nu = nw := hu.1.trans hw.1.symm
              apply Sigma.ext hn
              subst hn
              exact heq_of_eq (Prod.ext (Fin.ext (hu.2.trans hw.2.symm)) (Fin.ext hval))) }⟩
      invFun := fun ⟨n, i, g⟩ ↦
        { toHom :=
            { toFun := fun v ↦ ⟨n, i, g v⟩
              map_rel' := fun huw ↦ ⟨rfl, rfl, fun h ↦ g.toHom.map_rel huw (Fin.ext h)⟩ }
          injective' := fun u w huw ↦ g.injective (by
            have := eq_of_heq (Sigma.mk.inj huw).2
            exact congrArg Prod.snd this) }
      left_inv := fun f ↦ by
        apply Copy.ext
        intro v
        have hconst : ∀ w : V, (f w).1 = (f v₀).1 ∧ (f w).2.1.val = (f v₀).2.1.val := fun w ↦ by
          obtain ⟨p⟩ := hF v₀ w
          induction p with
          | nil => exact ⟨rfl, rfl⟩
          | @cons a b c hab _ ih =>
            have h1 := f.toHom.map_rel hab
            exact ⟨ih.1.trans h1.1.symm, ih.2.trans h1.2.1.symm⟩
        rcases hconst v with ⟨h1, h2⟩
        change (⟨(f v₀).1, (f v₀).2.1, _⟩ : Σ n : s, Fin (mult n.1) × Fin n.1) = f v
        rcases hfv : f v with ⟨nv, mv, xv⟩
        rw [hfv] at h1 h2
        dsimp only at h1 h2
        refine Sigma.ext h1.symm ?_
        subst h1
        refine heq_of_eq (Prod.ext (Fin.ext h2.symm) (Fin.ext ?_))
        change (((hconst v).1 ▸ (f v).2.2 : Fin (f v₀).1.1).val) = xv.val
        rw [hval_cast, hfv]
      right_inv := fun ⟨n, i, g⟩ ↦ by
        refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
        ext v; rfl }
  rw [embCount_eq_card_copy, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  rw [← Finset.sum_attach s (fun n ↦ mult n * Nat.descFactorial n (Fintype.card V))]
  rw [Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Nat.card_eq_fintype_card]
  exact congrArg (mult n.1 * ·) (embCount_complete_right F n.1)

/-- **Theorem 6.1**: the class `C(∀ x ∃ y E x y)` of graphs without isolated vertices has no
query algorithm. -/
theorem theorem_6_1 : ¬ HasHomAlgorithm noIsolatedClass := by
  classical
  refine lemma_5_1 fun K' hK'conn ↦ ?_
  let D : ℕ := max 1 (K'.sup FinGraph.n)
  let M : ℕ := D + 1
  have hM2 : 2 ≤ M := by omega
  let sEven : Finset ℕ := (Finset.range (M + 1)).filter fun n ↦ Even n ∧ 2 ≤ n
  let sOdd : Finset ℕ := (Finset.range (M + 1)).filter fun n ↦ Odd n ∧ 1 ≤ n
  have h2even : 2 ∈ sEven :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨1, rfl⟩, le_refl 2⟩
  have h1odd : 1 ∈ sOdd :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨0, rfl⟩, le_refl 1⟩
  have hChoose2 : 0 < Nat.choose M 2 := Nat.choose_pos hM2
  have hChoose1 : 0 < Nat.choose M 1 := Nat.choose_pos (by omega)
  have hneEven : Nonempty (Σ n : sEven, Fin (Nat.choose M n.1) × Fin n.1) :=
    ⟨⟨⟨2, h2even⟩, ⟨0, hChoose2⟩, ⟨0, Nat.zero_lt_two⟩⟩⟩
  have hneOdd : Nonempty (Σ n : sOdd, Fin (Nat.choose M n.1) × Fin n.1) :=
    ⟨⟨⟨1, h1odd⟩, ⟨0, hChoose1⟩, ⟨0, Nat.zero_lt_one⟩⟩⟩
  let G := FinGraph.ofSimpleGraph (cliqueUnionGraph sEven (Nat.choose M))
  let H := FinGraph.ofSimpleGraph (cliqueUnionGraph sOdd (Nat.choose M))
  have eG := FinGraph.isoOfSimpleGraph (cliqueUnionGraph sEven (Nat.choose M))
  have eH := FinGraph.isoOfSimpleGraph (cliqueUnionGraph sOdd (Nat.choose M))
  refine ⟨G, H, ?_, ?_, ?_⟩
  · rw [noIsolatedClass_iff]
    intro v hiso
    rcases hev : eG v with ⟨⟨n, hn⟩, i, x⟩
    have hn2 : 2 ≤ n := (Finset.mem_filter.mp hn).2.2
    let y : Fin n := ⟨(x.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hxy : x.val ≠ y.val := by
      intro hv
      have hxlt : x.val < n := x.isLt
      have hv' : x.val = (x.val + 1) % n := hv
      by_cases h1 : x.val + 1 < n
      · rw [Nat.mod_eq_of_lt h1] at hv'; omega
      · have h2 : x.val + 1 = n := by omega
        rw [h2, Nat.mod_self] at hv'; omega
    have hadj : (cliqueUnionGraph sEven (Nat.choose M)).Adj
        ⟨⟨n, hn⟩, i, x⟩ ⟨⟨n, hn⟩, i, y⟩ := ⟨rfl, rfl, hxy⟩
    have hadjG : G.graph.Adj v (eG.symm ⟨⟨n, hn⟩, i, y⟩) := by
      rw [← eG.map_rel_iff, hev, eG.apply_symm_apply]
      exact hadj
    exact hiso _ hadjG
  · rw [noIsolatedClass_iff]
    intro hall
    let u0 : Σ n : sOdd, Fin (Nat.choose M n.1) × Fin n.1 :=
      ⟨⟨1, h1odd⟩, ⟨0, hChoose1⟩, ⟨0, Nat.zero_lt_one⟩⟩
    apply hall (eH.symm u0)
    intro w hadj
    have hadj' : (cliqueUnionGraph sOdd (Nat.choose M)).Adj u0 (eH w) := by
      have := eH.map_rel_iff.mpr hadj
      simpa using this
    rcases hew : eH w with ⟨⟨n', hn'⟩, i', x'⟩
    rw [hew] at hadj'
    rcases hadj' with ⟨hn1, _, hne⟩
    have hn1' : (1 : ℕ) = n' := congrArg Subtype.val hn1
    subst hn1'
    have hx'lt : x'.val < 1 := x'.isLt
    exact hne (by dsimp only [u0]; omega)
  · intro F hFK'
    have hFconn : F.graph.Connected := hK'conn F hFK'
    have hFM : F.n < M := lt_of_le_of_lt
      (le_trans (Finset.le_sup (f := FinGraph.n) hFK') (le_max_right 1 _)) (Nat.lt_succ_self D)
    rw [embCount_congr Iso.refl eG, embCount_congr Iso.refl eH,
      embCount_cliqueUnionGraph_of_connected hFconn,
      embCount_cliqueUnionGraph_of_connected hFconn, Fintype.card_fin]
    have hEven_eq : ∑ n ∈ sEven, Nat.choose M n * Nat.descFactorial n F.n =
        ∑ n ∈ (Finset.range (M + 1)).filter Even, Nat.choose M n * Nat.descFactorial n F.n := by
      refine Finset.sum_subset (fun n hn ↦ by
        have := Finset.mem_filter.mp hn
        exact Finset.mem_filter.mpr ⟨this.1, this.2.1⟩) ?_
      intro n hn hnot
      have hfilt := Finset.mem_filter.mp hn
      have hn0 : n = 0 := by
        by_contra hne
        rcases hfilt.2 with ⟨k, hk⟩
        have h2 : 2 ≤ n := by omega
        exact hnot (Finset.mem_filter.mpr ⟨hfilt.1, hfilt.2, h2⟩)
      subst hn0
      have h0 : Nat.descFactorial 0 F.n = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr F.hn
      rw [h0, mul_zero]
    have hOdd_eq : ∑ n ∈ sOdd, Nat.choose M n * Nat.descFactorial n F.n =
        ∑ n ∈ (Finset.range (M + 1)).filter Odd, Nat.choose M n * Nat.descFactorial n F.n := by
      refine Finset.sum_subset (fun n hn ↦ by
        have := Finset.mem_filter.mp hn
        exact Finset.mem_filter.mpr ⟨this.1, this.2.1⟩) ?_
      intro n hn hnot
      have hfilt := Finset.mem_filter.mp hn
      rcases hfilt.2 with ⟨k, hk⟩
      have h1 : 1 ≤ n := by omega
      exact False.elim (hnot (Finset.mem_filter.mpr ⟨hfilt.1, hfilt.2, h1⟩))
    rw [hEven_eq, hOdd_eq]
    exact sum_even_eq_sum_odd_choose_descFactorial M F.n hFM

/-- **Theorem 6.1 (FO sentence form)**: `C(∀ x ∃ y E x y)` has no query algorithm. -/
theorem theorem_6_1_fo : ¬ HasHomAlgorithm (foClass noIsolatedSentence) := by
  rw [← foClass_noIsolatedSentence]
  exact theorem_6_1

end Theorem61IsolatedVertices

end Papers.lipics_mfcs_2022_32
