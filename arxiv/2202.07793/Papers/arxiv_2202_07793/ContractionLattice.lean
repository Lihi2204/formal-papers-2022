module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisao Tamaki, "Heuristic computation of
   exact treewidth", arXiv:2202.07793, https://arxiv.org/abs/2202.07793. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07793.AlmostCliqueDecomp
public import Papers.arxiv_2202_07793.TriangulationPMC

/-!
# Contraction Lattice, Critical Fills, and Overall Certification (`arXiv:2202.07793`)

This module formalizes the lower-bound contraction-lattice theory and overall exact-certification
theorems from Sections 2, 4, and 5 of Hisao Tamaki, *Heuristic computation of exact treewidth*
(`arXiv:2202.07793`, `main.tex:361-370, 565-788`):

## Main results

* **Forest contraction minors and lattice order** (`main.tex:361-370, 580-608`):
  `isMinor_contractForest`, `treewidth_contractForest_le`, `isMinor_contractForest_of_le`,
  `treewidth_contractForest_anti`, `isMinor_latticeGraph_of_subset`, `treewidth_latticeGraph_mono`,
  `contractForest_bot_iso`, `latticeGraph_edgeSet_iso`, `treewidth_latticeGraph_edgeSet`,
  `contractionSetoid_antitone_iff_subset_of_isAcyclic`, `contractionSetoid_injOn_of_isAcyclic`,
  `exists_minimalLifted_of_lt`, and `isCovered_empty_of_lt`.
* **Proposition 2 (, `main.tex:650-664`)**: `proposition_critical` — if a
  fill `e = {u, v}` of `G` is critical for `F ≤ G` and `H_A` is unlifted, then `e` is critical for
  `F \ A`.
* **Observations 1 & 2 on `ncs_k(A, e)` (`main.tex:666-685`)**: `ncs_pos_of_isUnlifted`,
  `ncs_eq_zero_of_isLifted`, and `ncs_pos_iff_isUnlifted`.
* **Soundness of `\BreakFill`, `\Lift`, and the sharp min-cut criterion (`main.tex:694-738`)**:
  `breakFill_terminates_lifted`, `isCriticalFill_of_lift_step`,
  `hasTreewidthLe_addFill_iff_of_minCut_gt`, and `treewidth_gt_of_minCut_gt_of_addFill_gt`.
* **Section 5 overall exact certification (`main.tex:750-788`)**:
  `overall_minor_certificate`, `overall_lower_bound_le_treewidth`,
  `overall_treewidth_le_upper_bound`, and `overall_exact_treewidth_of_bounds_eq`.
-/

public section

namespace Papers.arxiv_2202_07793

open SimpleGraph

/-! ### 1. Forest Contractions, Minor Monotonicity, and Lattice Structure -/

section ForestContractions

variable {V : Type*}

/-- Every spanning subgraph `F ≤ G` yields a connected vertex partition `F.reachableSetoid` of `G`
(Section 2, `main.tex:362-367`). -/
theorem isConnectedSetoid_reachableSetoid_of_le {G F : SimpleGraph V} (hFG : F ≤ G) :
    IsConnectedSetoid G F.reachableSetoid := by
  intro v₀
  rw [connected_iff]
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨v₀, .refl _⟩⟩⟩
  have hreach : F.Reachable x y := hx.trans hy.symm
  obtain ⟨p⟩ := hreach
  have hmem : ∀ w ∈ (p.map (Hom.ofLE hFG)).support, F.reachableSetoid.r w v₀ := by
    intro w hw
    rw [Walk.support_map] at hw
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
    exact (Walk.reachable_of_mem_support p.start_mem_support hz).symm.trans hx
  exact ⟨(p.map (Hom.ofLE hFG)).induce _ hmem⟩

/-- If `F ≤ G`, the contraction `G / F` is a minor of `G` (Section 2, `main.tex:368-370`). -/
theorem isMinor_contractForest {G F : SimpleGraph V} (hFG : F ≤ G) :
    IsMinor (contractForest G F) G := by
  rw [contractForest_eq_quotientGraph]
  exact (isConnectedSetoid_reachableSetoid_of_le hFG).isMinor_quotientGraph

/-- If `F ≤ G` on a finite vertex type, then `tw(G / F) ≤ tw(G)` (Section 2,
`main.tex:369-370`). -/
theorem treewidth_contractForest_le [Finite V] {G F : SimpleGraph V} (hFG : F ≤ G) :
    (contractForest G F).treewidth ≤ G.treewidth :=
  (isMinor_contractForest hFG).treewidth_le

/-- If `F₁ ≤ F₂ ≤ G`, then `G / F₂` is a contraction (hence a minor) of `G / F₁` (Section 4.1 &
4.3, `main.tex:585-588, 660-662`). -/
theorem isMinor_contractForest_of_le {G F₁ F₂ : SimpleGraph V}
    (hF₁₂ : F₁ ≤ F₂) (hF₂G : F₂ ≤ G) :
    IsMinor (contractForest G F₂) (contractForest G F₁) := by
  let π : Quotient F₁.reachableSetoid → Quotient F₂.reachableSetoid :=
    Quotient.lift (contractProjF F₂) fun _ _ h ↦ contractProjF_eq_iff.mpr (h.mono hF₁₂)
  have hπ_mk : ∀ v : V, π (contractProjF F₁ v) = contractProjF F₂ v := fun v ↦ by
    rw [contractProjF_eq_mk]; rfl
  have hπ_surj : Function.Surjective π := fun q ↦ by
    obtain ⟨v, rfl⟩ := Quotient.exists_rep q
    exact ⟨contractProjF F₁ v, by rw [hπ_mk, contractProjF_eq_mk]⟩
  let R : Setoid (Quotient F₁.reachableSetoid) := Setoid.ker π
  have hconn : IsConnectedSetoid (contractForest G F₁) R := by
    intro c₀
    obtain ⟨v₀, rfl⟩ := Quotient.exists_rep c₀
    rw [connected_iff]
    refine ⟨fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ?_, ⟨⟨Quotient.mk F₁.reachableSetoid v₀, rfl⟩⟩⟩
    obtain ⟨u₁, rfl⟩ := Quotient.exists_rep c₁
    obtain ⟨u₂, rfl⟩ := Quotient.exists_rep c₂
    have hπ₁ : contractProjF F₂ u₁ = contractProjF F₂ v₀ := hc₁
    have hπ₂ : contractProjF F₂ u₂ = contractProjF F₂ v₀ := hc₂
    have hreach : F₂.Reachable u₁ u₂ :=
      contractProjF_eq_iff.mp (hπ₁.trans hπ₂.symm)
    obtain ⟨p⟩ := hreach
    have hwalk : ∀ {a b : V} (w : F₂.Walk a b),
        (ha : R.r (contractProjF F₁ a) (Quotient.mk F₁.reachableSetoid v₀)) →
        (hb : R.r (contractProjF F₁ b) (Quotient.mk F₁.reachableSetoid v₀)) →
        ((contractForest G F₁).induce {c | R.r c (Quotient.mk F₁.reachableSetoid v₀)}).Reachable
          ⟨contractProjF F₁ a, ha⟩ ⟨contractProjF F₁ b, hb⟩ := by
      intro a b w
      induction w with
      | nil => intro _ _; exact .refl _
      | @cons x y z hxy q ih =>
        intro hx hz
        have hy : R.r (contractProjF F₁ y) (Quotient.mk F₁.reachableSetoid v₀) := by
          change π (contractProjF F₁ y) = π (Quotient.mk F₁.reachableSetoid v₀)
          rw [hπ_mk]
          exact (contractProjF_eq_iff.mpr hxy.symm.reachable).trans (by simpa [hπ_mk] using hx)
        classical
        by_cases heq : contractProjF F₁ x = contractProjF F₁ y
        · have hsub : (⟨contractProjF F₁ x, hx⟩ :
              {c | R.r c (Quotient.mk F₁.reachableSetoid v₀)}) =
              ⟨contractProjF F₁ y, hy⟩ := Subtype.ext heq
          rw [hsub]
          exact ih hy hz
        · have hadj : (contractForest G F₁).Adj (contractProjF F₁ x) (contractProjF F₁ y) :=
            contractForest_adj_iff.mpr ⟨heq, x, y, hF₂G hxy, rfl, rfl⟩
          exact (Adj.reachable (show ((contractForest G F₁).induce _).Adj
            ⟨contractProjF F₁ x, hx⟩ ⟨contractProjF F₁ y, hy⟩ from hadj)).trans (ih hy hz)
    have hc₁' : R.r (contractProjF F₁ u₁) (Quotient.mk F₁.reachableSetoid v₀) := by
      rw [contractProjF_eq_mk]; exact hc₁
    have hc₂' : R.r (contractProjF F₁ u₂) (Quotient.mk F₁.reachableSetoid v₀) := by
      rw [contractProjF_eq_mk]; exact hc₂
    simpa [contractProjF_eq_mk] using hwalk p hc₁' hc₂'
  let eqv : Quotient R ≃ Quotient F₂.reachableSetoid :=
    Setoid.quotientKerEquivOfSurjective π hπ_surj
  let iso : (contractForest G F₁).quotientGraph R ≃g contractForest G F₂ :=
    { toEquiv := eqv
      map_rel_iff' := fun {q₁ q₂} ↦ by
        obtain ⟨c₁, rfl⟩ := Quotient.exists_rep q₁
        obtain ⟨c₂, rfl⟩ := Quotient.exists_rep q₂
        change (contractForest G F₂).Adj (π c₁) (π c₂) ↔
          ((contractForest G F₁).quotientGraph R).Adj (Quotient.mk R c₁) (Quotient.mk R c₂)
        constructor
        · intro hadj
          obtain ⟨hne, x, y, hxy, hx, hy⟩ := contractForest_adj_iff.mp hadj
          refine ⟨fun hq ↦ hne (Quotient.exact hq), contractProjF F₁ x, contractProjF F₁ y, ?_,
            Quotient.sound ((hπ_mk x).trans hx), Quotient.sound ((hπ_mk y).trans hy)⟩
          refine contractForest_adj_iff.mpr ⟨fun heq ↦ hne ?_, x, y, hxy, rfl, rfl⟩
          exact hx.symm.trans ((hπ_mk x).symm.trans ((congrArg π heq).trans ((hπ_mk y).trans hy)))
        · rintro ⟨hne, a, b, hab, ha, hb⟩
          obtain ⟨_, x, y, hxy, rfl, rfl⟩ := contractForest_adj_iff.mp hab
          have ha' : contractProjF F₂ x = π c₁ := (hπ_mk x).symm.trans (Quotient.exact ha)
          have hb' : contractProjF F₂ y = π c₂ := (hπ_mk y).symm.trans (Quotient.exact hb)
          refine contractForest_adj_iff.mpr
            ⟨fun h ↦ hne (Quotient.sound h), x, y, hxy, ha', hb'⟩ }
  exact iso.isMinor_congr_left.mp hconn.isMinor_quotientGraph

/-- Antitonicity of treewidth under contracting more edges: if `F₁ ≤ F₂ ≤ G`, then
`tw(G / F₂) ≤ tw(G / F₁)` (Section 4.3, `main.tex:660-662`). -/
theorem treewidth_contractForest_anti [Finite V] {G F₁ F₂ : SimpleGraph V}
    (hF₁₂ : F₁ ≤ F₂) (hF₂G : F₂ ≤ G) :
    (contractForest G F₂).treewidth ≤ (contractForest G F₁).treewidth :=
  (isMinor_contractForest_of_le hF₁₂ hF₂G).treewidth_le

/-- Monotonicity in the contraction lattice: if `F ≤ G` and `A ⊆ B`, then `H_A` is a minor of
`H_B` (Section 4.1, `main.tex:585-588`). -/
theorem isMinor_latticeGraph_of_subset {G F : SimpleGraph V} {A B : Set (Sym2 V)}
    (hFG : F ≤ G) (hAB : A ⊆ B) :
    IsMinor (latticeGraph G F A) (latticeGraph G F B) :=
  isMinor_contractForest_of_le (deleteEdges_anti hAB) ((F.deleteEdges_le A).trans hFG)

/-- Treewidth monotonicity in the contraction lattice: if `F ≤ G` and `A ⊆ B`, then
`tw(H_A) ≤ tw(H_B)` (Section 4.1, `main.tex:585-588`). -/
theorem treewidth_latticeGraph_mono [Finite V] {G F : SimpleGraph V} {A B : Set (Sym2 V)}
    (hFG : F ≤ G) (hAB : A ⊆ B) :
    (latticeGraph G F A).treewidth ≤ (latticeGraph G F B).treewidth :=
  (isMinor_latticeGraph_of_subset hFG hAB).treewidth_le

/-- Contracting the empty forest `⊥` leaves `G` isomorphic to itself: `G / ⊥ ≃g G`. -/
noncomputable def contractForest_bot_iso (G : SimpleGraph V) :
    contractForest G ⊥ ≃g G where
  toEquiv :=
    { toFun := Quotient.lift id fun _ _ h ↦ by
        obtain ⟨p⟩ := h
        cases p with
        | nil => rfl
        | cons hadj _ => exact False.elim hadj
      invFun := contractProjF ⊥
      left_inv := fun q ↦ by
        obtain ⟨v, rfl⟩ := Quotient.exists_rep q
        rw [contractProjF_eq_mk]; rfl
      right_inv := fun v ↦ by rw [contractProjF_eq_mk]; rfl }
  map_rel_iff' := fun {q₁ q₂} ↦ by
    obtain ⟨u, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨v, rfl⟩ := Quotient.exists_rep q₂
    change G.Adj u v ↔
      (contractForest G ⊥).Adj (Quotient.mk (⊥ : SimpleGraph V).reachableSetoid u)
        (Quotient.mk (⊥ : SimpleGraph V).reachableSetoid v)
    constructor
    · intro huv
      refine contractForest_adj_iff.mpr ⟨fun heq ↦ huv.ne ?_, u, v, huv,
        contractProjF_eq_mk ⊥ u, contractProjF_eq_mk ⊥ v⟩
      obtain ⟨p⟩ := Quotient.exact heq
      cases p with
      | nil => rfl
      | cons hadj _ => exact False.elim hadj
    · intro hadj
      obtain ⟨_, x, y, hxy, hx, hy⟩ := contractForest_adj_iff.mp hadj
      have hxu : x = u := by
        obtain ⟨p⟩ := Quotient.exact ((contractProjF_eq_mk ⊥ x).symm.trans hx)
        cases p with | nil => rfl | cons h _ => exact False.elim h
      have hyv : y = v := by
        obtain ⟨p⟩ := Quotient.exact ((contractProjF_eq_mk ⊥ y).symm.trans hy)
        cases p with | nil => rfl | cons h _ => exact False.elim h
      exact hxu ▸ hyv ▸ hxy

/-- The top element `H_{E(F)} = G / (F \ E(F))` of the contraction lattice is isomorphic to `G`
(Section 4.1, `main.tex:588`). -/
noncomputable def latticeGraph_edgeSet_iso (G F : SimpleGraph V) :
    latticeGraph G F F.edgeSet ≃g G := by
  have hbot : F.deleteEdges F.edgeSet = ⊥ := by
    ext u v
    simp
  exact Eq.mpr (congrArg (fun H : SimpleGraph V ↦ contractForest G H ≃g G) hbot)
    (contractForest_bot_iso G)

/-- The top element `H_{E(F)}` of the contraction lattice has treewidth `G.treewidth`
(Section 4.1, `main.tex:588`). -/
theorem treewidth_latticeGraph_edgeSet [Finite V] (G F : SimpleGraph V) :
    (latticeGraph G F F.edgeSet).treewidth = G.treewidth :=
  (latticeGraph_edgeSet_iso G F).treewidth_eq

/-- The bottom element `H_∅ = G / (F \ ∅)` of the contraction lattice has treewidth
`(contractForest G F).treewidth` (Section 4.1, `main.tex:588`). -/
theorem treewidth_latticeGraph_empty [Finite V] (G F : SimpleGraph V) :
    (latticeGraph G F ∅).treewidth = (contractForest G F).treewidth := by
  have hEq : F.deleteEdges ∅ = F := deleteEdges_empty
  exact congrArg (fun H : SimpleGraph V ↦ (contractForest G H).treewidth) hEq

/-- **Contraction lattice order-isomorphism (`main.tex:585-588`)**: when `F` is a forest
(`F.IsAcyclic`), the vertex-partition map `A ↦ (F \ A).reachableSetoid` reverses inclusion
faithfully on `2^{E(F)}`: `(F \ B).reachableSetoid ≤ (F \ A).reachableSetoid ↔ A ⊆ B`. -/
theorem contractionSetoid_antitone_iff_subset_of_isAcyclic {F : SimpleGraph V}
    (hF : F.IsAcyclic) {A B : Set (Sym2 V)} (hA : A ⊆ F.edgeSet) :
    (F.deleteEdges B).reachableSetoid ≤ (F.deleteEdges A).reachableSetoid ↔ A ⊆ B := by
  constructor
  · intro hle e heA
    by_contra heB
    induction e using Sym2.ind with
    | _ u v =>
      have huvF : F.Adj u v := hA heA
      have hbridge : F.IsBridge s(u, v) := (isAcyclic_iff_forall_adj_isBridge.mp hF) huvF
      have hreachB : (F.deleteEdges B).Reachable u v :=
        Adj.reachable (deleteEdges_adj.mpr ⟨huvF, heB⟩)
      have hreachA : (F.deleteEdges A).Reachable u v := hle hreachB
      have hreach1 : (F.deleteEdges {s(u, v)}).Reachable u v :=
        hreachA.mono (deleteEdges_anti (Set.singleton_subset_iff.mpr heA))
      exact (isBridge_iff.mp hbridge) hreach1
  · intro hAB _ _ hreach
    exact hreach.mono (deleteEdges_anti hAB)

/-- For a forest `F`, distinct edge subsets `A, B ⊆ E(F)` induce distinct connected-component
partitions of `V` (Section 4.1, `main.tex:585-588`). -/
theorem contractionSetoid_injOn_of_isAcyclic {F : SimpleGraph V} (hF : F.IsAcyclic) :
    Set.InjOn (fun A : Set (Sym2 V) ↦ (F.deleteEdges A).reachableSetoid)
      {A | A ⊆ F.edgeSet} := by
  intro A hA B hB hEq
  exact Set.Subset.antisymm
    ((contractionSetoid_antitone_iff_subset_of_isAcyclic hF hA).mp hEq.ge)
    ((contractionSetoid_antitone_iff_subset_of_isAcyclic hF hB).mp hEq.le)

/-- `H_{E(F)}` is lifted if and only if `tw(G / F) < tw(G)`. -/
theorem isLifted_edgeSet_iff [Finite V] {G F : SimpleGraph V} :
    IsLifted G F F.edgeSet ↔ (contractForest G F).treewidth < G.treewidth := by
  rw [isLifted_iff, treewidth_latticeGraph_edgeSet]

/-- `H_∅` is always unlifted. -/
theorem isUnlifted_empty [Finite V] (G F : SimpleGraph V) : IsUnlifted G F ∅ := by
  rw [isUnlifted_iff, treewidth_latticeGraph_empty]

/-- Upward closure of lifted elements in `Λ(G, F)` when `F ≤ G`. -/
theorem IsLifted.mono [Finite V] {G F : SimpleGraph V} {A B : Set (Sym2 V)}
    (hFG : F ≤ G) (hA : IsLifted G F A) (hAB : A ⊆ B) : IsLifted G F B :=
  isLifted_iff.mpr (lt_of_lt_of_le (isLifted_iff.mp hA) (treewidth_latticeGraph_mono hFG hAB))

/-- Downward closure of unlifted elements in `Λ(G, F)` when `F ≤ G`. -/
theorem IsUnlifted.anti [Finite V] {G F : SimpleGraph V} {A B : Set (Sym2 V)}
    (hFG : F ≤ G) (hB : IsUnlifted G F B) (hAB : A ⊆ B) : IsUnlifted G F A :=
  isUnlifted_iff.mpr ((treewidth_latticeGraph_mono hFG hAB).trans (isUnlifted_iff.mp hB))

/-- Every lifted element `A ⊆ E(F)` in a finite graph contains a minimal lifted element
`B ∈ ML(G, F)` (Section 4.1, `main.tex:597-602`). -/
theorem exists_minimalLifted_subset [Finite V] {G F : SimpleGraph V} {A : Set (Sym2 V)}
    (hAsub : A ⊆ F.edgeSet) (hAlift : IsLifted G F A) :
    ∃ B ∈ minimalLifted G F, B ⊆ A := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let P : ℕ → Prop := fun n ↦
    ∃ B : Set (Sym2 V), B ⊆ A ∧ IsLifted G F B ∧ B.ncard = n
  have hPne : ∃ n, P n := ⟨A.ncard, A, le_rfl, hAlift, rfl⟩
  let n₀ := Nat.find hPne
  obtain ⟨B, hBA, hBlift, hBcard⟩ := Nat.find_spec hPne
  refine ⟨B, mem_minimalLifted_iff.mpr ⟨⟨hBA.trans hAsub, hBlift⟩, fun B' ⟨_, hB'lift⟩ hB'B ↦ ?_⟩,
    hBA⟩
  have hge : n₀ ≤ B'.ncard := Nat.find_min' hPne ⟨B', hB'B.trans hBA, hB'lift, rfl⟩
  have heq : B' = B := Set.eq_of_subset_of_ncard_le hB'B (hBcard ▸ hge) (Set.toFinite B)
  exact heq.ge

/-- If `tw(G / F) < tw(G)`, then `ML(G, F)` is nonempty and every element of `ML(G, F)` is nonempty
(Section 4.1, `main.tex:582-583, 597-607`). -/
theorem exists_minimalLifted_of_lt [Finite V] {G F : SimpleGraph V}
    (hlt : (contractForest G F).treewidth < G.treewidth) :
    ∃ B ∈ minimalLifted G F, B.Nonempty := by
  obtain ⟨B, hBmem, -⟩ := exists_minimalLifted_subset le_rfl (isLifted_edgeSet_iff.mpr hlt)
  refine ⟨B, hBmem, Set.nonempty_iff_ne_empty.mpr fun hBeq ↦ ?_⟩
  have hunl := isUnlifted_iff.mp (isUnlifted_empty G F)
  have hlift := isLifted_iff.mp (hBeq ▸ (mem_minimalLifted_iff.mp hBmem).prop.2)
  omega

/-- If `tw(G / F) < tw(G)`, then the bottom element `H_∅` is covered (`H_∅ ∈ COV(G, F)`)
(Section 4.1, `main.tex:606-607`). -/
theorem isCovered_empty_of_lt [Finite V] {G F : SimpleGraph V}
    (hlt : (contractForest G F).treewidth < G.treewidth) :
    IsCovered G F ∅ := by
  obtain ⟨B, hBmem, hBne⟩ := exists_minimalLifted_of_lt hlt
  exact isCovered_iff.mpr ⟨Set.empty_subset _, isUnlifted_empty G F,
    B, hBmem, Set.empty_ssubset.mpr hBne⟩

end ForestContractions

/-! ### 2. Proposition 2 (`prop:critical`) and Observations 1 & 2 on `ncs` -/

section CriticalFillsAndNCS

variable {V : Type*}

/-- Exact commutation of forest contraction and fill-edge addition:
`(G + {u, v}) / F = (G / F) + {u_F, v_F}`. -/
theorem contractForest_addFill_eq (G F : SimpleGraph V) (u v : V) :
    contractForest (addFill G u v) F =
      addFill (contractForest G F) (contractProjF F u) (contractProjF F v) := by
  ext c₁ c₂
  rw [contractForest_adj_iff, addFill_adj_iff, contractForest_adj_iff]
  constructor
  · rintro ⟨hne, x, y, hxy, rfl, rfl⟩
    rcases addFill_adj_iff.mp hxy with hG | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
    · exact Or.inl ⟨hne, x, y, hG, rfl, rfl⟩
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hne⟩
  · rintro (⟨hne, x, y, hxy, hx, hy⟩ | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hne⟩)
    · exact ⟨hne, x, y, le_addFill G u v hxy, hx, hy⟩
    · have huv : u ≠ v := fun heq ↦ hne (congrArg (contractProjF F) heq)
      exact ⟨hne, u, v, adj_addFill_self G huv, rfl, rfl⟩
    · have hvu : v ≠ u := fun heq ↦ hne (congrArg (contractProjF F) heq)
      exact ⟨hne, v, u, (adj_addFill_self G hvu.symm).symm, rfl, rfl⟩

/-- **Proposition 2 (, Section 4.3, `main.tex:650-664`)**:
if `F ≤ G`, a fill `e = {u, v}` of `G` is critical for `F`, and `H_A = G / (F \ A)` is unlifted,
then `e` is critical for `F \ A`. -/
theorem proposition_critical [Finite V] {G F : SimpleGraph V} {u v : V} {A : Set (Sym2 V)}
    (hFG : F ≤ G) (hcrit : IsCriticalFill G F u v) (hunl : IsUnlifted G F A) :
    IsCriticalFill G (F.deleteEdges A) u v := by
  obtain ⟨hfill, hlt⟩ := isCriticalFill_iff.mp hcrit
  have hle₁ : (latticeGraph G F A).treewidth ≤ (contractForest G F).treewidth :=
    isUnlifted_iff.mp hunl
  have hle₂ : (contractForest (addFill G u v) F).treewidth ≤
      (contractForest (addFill G u v) (F.deleteEdges A)).treewidth :=
    treewidth_contractForest_anti (F.deleteEdges_le A) (hFG.trans (le_addFill G u v))
  exact isCriticalFill_iff.mpr ⟨hfill, lt_of_le_of_lt hle₁ (lt_of_lt_of_le hlt hle₂)⟩

/-- Helper lemma: along any simple path `p : T.Walk i j` in a tree `T` with `i ∈ F` and `j ∉ F`,
there exists a directed edge `T.Adj a b` on `p` with `a ∈ F`, `b ∉ F`, and `j ∈ treeSide T b a`. -/
private lemma exists_edge_exit_of_isPath {I : Type*} {T : SimpleGraph I}
    {F : Set I} {i j : I} {p : T.Walk i j} (hp : p.IsPath) (hi : i ∈ F) (hj : j ∉ F) :
    ∃ a b : I, T.Adj a b ∧ a ∈ F ∧ b ∉ F ∧ j ∈ treeSide T b a := by
  induction p with
  | nil => exact (hj hi).elim
  | @cons x y z hxy q ih =>
    classical
    have hqpath : q.IsPath := hp.of_cons
    by_cases hy : y ∈ F
    · exact ih hqpath hy hj
    · refine ⟨x, y, hxy, hi, hy, mem_treeSide_iff.mpr ?_⟩
      have hxnot : x ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
      have hq_edges : ∀ e ∈ q.edges, e ∈ (T.deleteEdges {s(y, x)}).edgeSet := by
        intro e he
        rw [edgeSet_deleteEdges]
        refine ⟨q.edges_subset_edgeSet he, fun hmem ↦ ?_⟩
        rw [Set.mem_singleton_iff] at hmem
        exact hxnot (Walk.snd_mem_support_of_mem_edges q (hmem ▸ he))
      exact ⟨q.transfer _ hq_edges⟩

/-- **Observation 1 (Section 4.3, `main.tex:674-681`)**: if `F ≤ G`, `e = {u, v}` is critical for
`F`, and `H_A` is unlifted, then `ncs_k(A, e) > 0` where `k = tw(G / F)`. -/
theorem ncs_pos_of_isUnlifted [Finite V] {G F : SimpleGraph V} {u v : V} {A : Set (Sym2 V)}
    (hFG : F ≤ G) (hcrit : IsCriticalFill G F u v) (hunl : IsUnlifted G F A) :
    0 < ncs G F A u v (contractForest G F).treewidth := by
  classical
  let k : ℕ := (contractForest G F).treewidth
  let F' : SimpleGraph V := F.deleteEdges A
  let H_A : SimpleGraph (Quotient F'.reachableSetoid) := latticeGraph G F A
  let uA : Quotient F'.reachableSetoid := contractProjF F' u
  let vA : Quotient F'.reachableSetoid := contractProjF F' v
  have hcritA : IsCriticalFill G F' u v := proposition_critical hFG hcrit hunl
  have hHA_eq_k : H_A.treewidth = k :=
    le_antisymm (isUnlifted_iff.mp hunl) (treewidth_contractForest_anti (F.deleteEdges_le A) hFG)
  have hadd_gt : k < (addFill H_A uA vA).treewidth := by
    have hlt := (isCriticalFill_iff.mp hcritA).2
    rw [contractForest_addFill_eq, hHA_eq_k] at hlt
    exact hlt
  have huv_ne : uA ≠ vA := fun heq ↦ by
    have hEq : addFill H_A uA vA = H_A := by
      ext x y
      rw [addFill_adj_iff]
      simp only [heq, or_self, or_iff_left_iff_imp]
      rintro ⟨⟨rfl, rfl⟩, hne⟩
      exact (hne rfl).elim
    rw [hEq, hHA_eq_k] at hadd_gt
    exact lt_irrefl k hadd_gt
  obtain ⟨Hhat, hHhat_min, hHhat_tw⟩ := exists_isMinimalTriangulation_treewidth_eq H_A
  have hHhat_k : Hhat.treewidth = k := hHhat_tw.trans hHA_eq_k
  have hnadj : ¬ Hhat.Adj uA vA := fun hadj ↦ by
    have hle : addFill H_A uA vA ≤ Hhat := fun x y hxy ↦ by
      rcases addFill_adj_iff.mp hxy with h | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
      · exact hHhat_min.le h
      · exact hadj
      · exact hadj.symm
    have htw_le : (addFill H_A uA vA).treewidth ≤ k :=
      hHhat_k ▸ (IsMinor.of_le hle).treewidth_le
    omega
  obtain ⟨n, T, bag, hJT⟩ := hHhat_min.isChordal.exists_isJunctionTree
  have hTD : H_A.IsTreeDecomposition T bag := hJT.isTreeDecomposition.anti hHhat_min.le
  have hHhat_has : Hhat.HasTreewidthLe k := treewidth_le_iff.mp hHhat_k.le
  have hTDw : H_A.IsTreeDecompositionOfWidthLe T bag k := ⟨hTD, fun t ↦ ⟨Set.toFinite _, by
    have hcl : Hhat.IsClique ((Set.toFinite (bag t)).toFinset : Set _) := by
      simpa [Set.Finite.coe_toFinset] using hJT.bag_isClique t
    have hcard := hHhat_has.card_le_of_isClique hcl
    rwa [Set.ncard_eq_toFinset_card (bag t) (Set.toFinite _)]⟩⟩
  have hdisj_fib : ∀ t : Fin n, ¬ (uA ∈ bag t ∧ vA ∈ bag t) := fun t ⟨hu, hv⟩ ↦
    hnadj (hJT.bag_isClique t hu hv huv_ne)
  obtain ⟨i, hi⟩ := hTD.exists_mem_of_vertex uA
  obtain ⟨j, hj⟩ := hTD.exists_mem_of_vertex vA
  have hjnot : j ∉ {t : Fin n | uA ∈ bag t} := fun hju ↦ hdisj_fib j ⟨hju, hj⟩
  obtain ⟨p, hp, -⟩ := hTD.isTree.existsUnique_path i j
  obtain ⟨a, b, hab, ha_u, hb_nu, hj_side⟩ :=
    exists_edge_exit_of_isPath hp hi hjnot
  let S : Set (Quotient F'.reachableSetoid) := bag a ∩ bag b
  have hminS : IsMinimalSep H_A S :=
    isMinimalSep_of_isMinimalTriangulation hHhat_min
      (isMinimalSep_adhesion_of_isJunctionTree hJT hab)
  have hsafeS : IsSafeSeparatorForWidth H_A S k :=
    isSafeSeparatorForWidth_iff.mpr ⟨n, T, bag, hTDw, isInducedSeparator_iff.mpr ⟨a, b, hab, rfl⟩⟩
  have huA_notS : uA ∉ S := fun h ↦ hb_nu h.2
  have hvA_notS : vA ∉ S := fun h ↦ hdisj_fib a ⟨ha_u, h.1⟩
  have hcrossS : CrossesFill G F A u v S := crossesFill_iff.mpr <|
    isVertexSep_inter_of_adj hTD hab
      ⟨Set.mem_biUnion (self_mem_treeSide T a b) ha_u, huA_notS⟩
      ⟨Set.mem_biUnion hj_side hj, hvA_notS⟩
  exact ncs_pos_iff.mpr ⟨S, mem_crossingSafeMinSeps_iff.mpr ⟨hminS, hsafeS, hcrossS⟩⟩

/-- **Observation 2 (Section 4.3, `main.tex:682-685`)**: if `H_A` is lifted, then
`ncs_k(A, e) = 0` where `k = tw(G / F)`. -/
theorem ncs_eq_zero_of_isLifted [Finite V] {G F : SimpleGraph V} {u v : V} {A : Set (Sym2 V)}
    (hlift : IsLifted G F A) :
    ncs G F A u v (contractForest G F).treewidth = 0 := by
  rw [ncs_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
  intro S hS
  have hsafe : IsSafeSeparatorForWidth (latticeGraph G F A) S (contractForest G F).treewidth :=
    (mem_crossingSafeMinSeps_iff.mp hS).2.1
  have hle : (latticeGraph G F A).treewidth ≤ (contractForest G F).treewidth :=
    treewidth_le_iff.mpr hsafe.hasTreewidthLe
  exact absurd (isLifted_iff.mp hlift) (Nat.not_lt.mpr hle)

/-- Combined characterization from Observations 1 & 2 (`main.tex:673-685`): when `F ≤ G` and
`e = {u, v}` is critical for `F`, `ncs_k(A, e) > 0 ↔ IsUnlifted G F A`. -/
theorem ncs_pos_iff_isUnlifted [Finite V] {G F : SimpleGraph V} {u v : V} {A : Set (Sym2 V)}
    (hFG : F ≤ G) (hcrit : IsCriticalFill G F u v) :
    0 < ncs G F A u v (contractForest G F).treewidth ↔ IsUnlifted G F A := by
  constructor
  · intro hpos
    by_contra hnot
    have hlift : IsLifted G F A :=
      isLifted_iff.mpr (Nat.lt_of_not_ge fun hle ↦ hnot (isUnlifted_iff.mpr hle))
    have hzero := ncs_eq_zero_of_isLifted (u := u) (v := v) hlift
    omega
  · exact ncs_pos_of_isUnlifted hFG hcrit

end CriticalFillsAndNCS

/-! ### 3. Soundness of `\BreakFill`, `\Lift`, and the Sharp Min-Cut Criterion -/

section AlgorithmicSoundness

variable {V : Type*}

/-- **Theoretical termination and correctness of `\BreakFill` (Section 4.3, `main.tex:694-707`)**:
on a finite graph with `tw(G / F) < tw(G)`, any sequence `step : ℕ → Set (Sym2 V)` of subsets of
`E(F)` starting at `∅` that strictly enlarges `step n` whenever `H_{step n}` is unlifted reaches a
lifted element `H_{step m}` in at most `|E(F)|` steps. -/
theorem breakFill_terminates_lifted [Finite V] {G F : SimpleGraph V}
    (hlt : (contractForest G F).treewidth < G.treewidth)
    (step : ℕ → Set (Sym2 V))
    (hsub : ∀ n, step n ⊆ F.edgeSet)
    (hinc : ∀ n, IsUnlifted G F (step n) → step n ⊂ step (n + 1)) :
    ∃ m ≤ F.edgeSet.ncard, step m ⊆ F.edgeSet ∧ IsLifted G F (step m) := by
  by_contra hnone
  push Not at hnone
  have hall_unl : ∀ n ≤ F.edgeSet.ncard, IsUnlifted G F (step n) := fun n hn ↦
    isUnlifted_iff.mpr (Nat.le_of_not_lt fun hlt' ↦ hnone n hn (hsub n) (isLifted_iff.mpr hlt'))
  have hcard_ge : ∀ n ≤ F.edgeSet.ncard, n ≤ (step n).ncard := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hssub : step m ⊂ step (m + 1) := hinc m (hall_unl m (by omega))
      have hlt_card : (step m).ncard < (step (m + 1)).ncard :=
        Set.ncard_lt_ncard hssub (Set.toFinite _)
      have ihm := ih (by omega)
      omega
  have htop_card : F.edgeSet.ncard ≤ (step F.edgeSet.ncard).ncard :=
    hcard_ge F.edgeSet.ncard le_rfl
  have htop_eq : step F.edgeSet.ncard = F.edgeSet :=
    Set.eq_of_subset_of_ncard_le (hsub _) htop_card (Set.toFinite _)
  have htop_lift : IsLifted G F (step F.edgeSet.ncard) :=
    htop_eq.symm ▸ isLifted_edgeSet_iff.mpr hlt
  have htop_unl := isUnlifted_iff.mp (hall_unl F.edgeSet.ncard le_rfl)
  exact absurd (isLifted_iff.mp htop_lift) (Nat.not_lt.mpr htop_unl)

/-- **Step 2 criticality invariant of `\Lift` (Section 4.4, `main.tex:721-724`)**: if `e = {u, v}`
is a fill of `G`, `F₁` lifts `G + e` above `tw((G + e) / F)`, and `F₁` does not lift `G` above
`tw(G / F)`, then `e` is critical for `F₁`. -/
theorem isCriticalFill_of_lift_step [Finite V] {G F F₁ : SimpleGraph V} {u v : V}
    (hfill : IsFill G u v)
    (hF₁_lifted_fill :
      (contractForest (addFill G u v) F).treewidth <
        (contractForest (addFill G u v) F₁).treewidth)
    (hF₁_not_lifted : ¬ (contractForest G F).treewidth < (contractForest G F₁).treewidth) :
    IsCriticalFill G F₁ u v := by
  have hmono : (contractForest G F).treewidth ≤ (contractForest (addFill G u v) F).treewidth :=
    (IsMinor.of_le (contractForest_mono_left (le_addFill G u v))).treewidth_le
  have hle : (contractForest G F₁).treewidth ≤ (contractForest G F).treewidth :=
    Nat.not_lt.mp hF₁_not_lifted
  exact isCriticalFill_iff.mpr ⟨hfill, lt_of_le_of_lt (hle.trans hmono) hF₁_lifted_fill⟩

/-- **Sharp min-cut criterion (Section 4.4, `main.tex:736-738`)**: if every `u`–`v` vertex separator
in a graph `H` has cardinality strictly greater than `k` (i.e. `k < S.ncard`, so no separator of
cardinality at most `k` separates `u` and `v`), then adding the edge `{u, v}` does not change
whether `H` has treewidth at most `k`: `H.HasTreewidthLe k ↔ (addFill H u v).HasTreewidthLe k`. -/
theorem hasTreewidthLe_addFill_iff_of_minCut_gt {H : SimpleGraph V} {u v : V} {k : ℕ}
    (hcut : ∀ S : Set V, H.IsVertexSep u v S → S.Finite → k < S.ncard) :
    H.HasTreewidthLe k ↔ (addFill H u v).HasTreewidthLe k := by
  constructor
  · intro hH
    obtain ⟨n, T, X, hTD, hbags⟩ := hasTreewidthLe_iff.mp hH
    have hex_joint : ∃ t : Fin n, u ∈ X t ∧ v ∈ X t := by
      by_contra hdisj
      push Not at hdisj
      obtain ⟨i, hi⟩ := hTD.exists_mem_of_vertex u
      obtain ⟨j, hj⟩ := hTD.exists_mem_of_vertex v
      have hjnot : j ∉ {t : Fin n | u ∈ X t} := fun hju ↦ hdisj j hju hj
      obtain ⟨p, hp, -⟩ := hTD.isTree.existsUnique_path i j
      obtain ⟨a, b, hab, ha_u, hb_nu, hj_side⟩ :=
        exists_edge_exit_of_isPath hp hi hjnot
      let S : Set V := X a ∩ X b
      have hu_notS : u ∉ S := fun h ↦ hb_nu h.2
      have hv_notS : v ∉ S := fun h ↦ hdisj a ha_u h.1
      have hsep : H.IsVertexSep u v S :=
        isVertexSep_inter_of_adj hTD hab
          ⟨Set.mem_biUnion (self_mem_treeSide T a b) ha_u, hu_notS⟩
          ⟨Set.mem_biUnion hj_side hj, hv_notS⟩
      have hSfin : S.Finite := (hbags a).1.subset Set.inter_subset_left
      have hS_ssub : S ⊂ X a := lt_of_le_of_ne Set.inter_subset_left fun heq ↦ hu_notS (heq ▸ ha_u)
      have hS_lt : S.ncard < (X a).ncard := Set.ncard_lt_ncard hS_ssub (hbags a).1
      have hcutS : k < S.ncard := hcut S hsep hSfin
      have hbag_le : (X a).ncard ≤ k + 1 := (hbags a).2
      omega
    refine hasTreewidthLe_iff.mpr ⟨n, T, X, ⟨hTD.isTree, hTD.iUnion_eq_univ, ?_,
      hTD.preconnected_fiber⟩, hbags⟩
    intro x y hxy
    rcases addFill_adj_iff.mp hxy with hHxy | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
    · exact hTD.exists_bag_of_adj hHxy
    · exact hex_joint
    · obtain ⟨t, hu, hv⟩ := hex_joint
      exact ⟨t, hv, hu⟩
  · exact fun h ↦ h.anti (le_addFill H u v)

/-- **Sharp lower-bound consequence of the min-cut criterion (`main.tex:736-738`)**: on a finite
graph `H`, if every `u`–`v` vertex separator has cardinality strictly greater than `k` and
`k < (addFill H u v).treewidth`, then `k < H.treewidth` (in particular, applied to
`H = H_∅ = G / F₁` with `k = tw(G / F)` and `e = {u, v}` lifting `G + e`, `H_∅` is already lifted:
`k < tw(H_∅)`). -/
theorem treewidth_gt_of_minCut_gt_of_addFill_gt [Finite V] {H : SimpleGraph V} {u v : V} {k : ℕ}
    (hcut : ∀ S : Set V, H.IsVertexSep u v S → k < S.ncard)
    (hadd : k < (addFill H u v).treewidth) :
    k < H.treewidth := by
  by_contra hle
  have hHhas : H.HasTreewidthLe k := treewidth_le_iff.mp (Nat.not_lt.mp hle)
  have haddHas : (addFill H u v).HasTreewidthLe k :=
    (hasTreewidthLe_addFill_iff_of_minCut_gt fun S hsep _ ↦ hcut S hsep).mp hHhas
  exact absurd hadd (Nat.not_lt.mpr (treewidth_le_iff.mpr haddHas))

end AlgorithmicSoundness

/-! ### 4. Section 5 Overall Algorithm Certification -/

section OverallCertification

variable {V I : Type*}

/-- **Minor certificate for the Section 5 lower-bound algorithm (`main.tex:766-771`)**: given an
almost-clique separator decomposition `(T, A)` of `G`, any bag `iStar`, and any forest
`F ≤ torso G (A iStar)`, the contracted torso `G_{iStar} / F` is a minor of `G`. -/
theorem overall_minor_certificate {G : SimpleGraph V} {T : SimpleGraph I} {A : I → Set V}
    (hACS : IsAlmostCliqueSepDecomp G T A) (iStar : I)
    {F : SimpleGraph (A iStar)} (hF : F ≤ torso G (A iStar)) :
    IsMinor (contractForest (torso G (A iStar)) F) G :=
  (isMinor_contractForest hF).trans (torso_isMinor_of_isAlmostCliqueSepDecomp hACS iStar)

/-- **Soundness of the Section 5 lower bound (`main.tex:768-771`)**: for any almost-clique
separator decomposition `(T, A)` of a finite graph `G`, any bag `iStar`, and any forest
`F ≤ torso G (A iStar)`, `tw(G_{iStar} / F) ≤ tw(G)`. -/
theorem overall_lower_bound_le_treewidth [Finite V] {G : SimpleGraph V} {T : SimpleGraph I}
    {A : I → Set V} (hACS : IsAlmostCliqueSepDecomp G T A) (iStar : I)
    {F : SimpleGraph (A iStar)} (hF : F ≤ torso G (A iStar)) :
    (contractForest (torso G (A iStar)) F).treewidth ≤ G.treewidth :=
  (overall_minor_certificate hACS iStar hF).treewidth_le

/-- **Soundness of the Section 5 upper bound (`main.tex:772-783`)**: given an almost-clique
separator decomposition `(T, A)` of `G` and per-torso solutions `B i` with
`tw_{B i}(G_i) ≤ ub` for every node `i`, combining the per-torso tree-decompositions yields a
tree-decomposition of `G` of width at most `ub`, certifying `tw(G) ≤ ub`. -/
theorem overall_treewidth_le_upper_bound [Finite V] [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {A : I → Set V} (hACS : IsAlmostCliqueSepDecomp G T A)
    (B : ∀ i : I, Set (Set (A i))) {ub : ℕ}
    (hB : ∀ i : I, treewidthWRT (torso G (A i)) (B i) ≤ ub) :
    G.HasTreewidthLe ub ∧ G.treewidth ≤ ub := by
  let _ : Fintype I := Fintype.ofFinite I
  have hle : G.treewidth ≤ ub := by
    rw [treewidth_eq_sup_torso_of_isAlmostCliqueSepDecomp hACS]
    refine Finset.sup_le fun i _ ↦ ?_
    exact treewidth_le_iff.mpr (treewidthWRT_le_coe_iff.mp (hB i)).hasTreewidthLe
  exact ⟨treewidth_le_iff.mp hle, hle⟩

/-- **Exact treewidth certification when lower and upper bounds match (Section 5,
`main.tex:784-787`)**: when `lb = tw(G_{iStar} / F)` matches an upper bound `ub` certified by
solutions `B i` on every torso `G_i` of an almost-clique separator decomposition `(T, A)`,
`tw(G) = lb = ub`, witnessed by both the minor `G_{iStar} / F` and a width-`ub` tree-decomposition
of `G`. -/
theorem overall_exact_treewidth_of_bounds_eq [Finite V] [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {A : I → Set V} (hACS : IsAlmostCliqueSepDecomp G T A) (iStar : I)
    {F : SimpleGraph (A iStar)} (hF : F ≤ torso G (A iStar))
    (B : ∀ i : I, Set (Set (A i))) {ub : ℕ}
    (hB : ∀ i : I, treewidthWRT (torso G (A i)) (B i) ≤ ub)
    (hmatch : (contractForest (torso G (A iStar)) F).treewidth = ub) :
    G.treewidth = ub ∧ IsMinor (contractForest (torso G (A iStar)) F) G ∧
      G.HasTreewidthLe ub := by
  have hlb : ub ≤ G.treewidth := hmatch ▸ overall_lower_bound_le_treewidth hACS iStar hF
  obtain ⟨hGhas, hub⟩ := overall_treewidth_le_upper_bound hACS B hB
  exact ⟨le_antisymm hub hlb, overall_minor_certificate hACS iStar hF, hGhas⟩

end OverallCertification

end Papers.arxiv_2202_07793
