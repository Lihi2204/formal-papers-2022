module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Ó Conghaile, "Cohomology in Constraint
   Satisfaction and Structure Isomorphism", lipics-mfcs-2022-75, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.75. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_75.CFI
public import PaperLib.ModelTheory.FiniteModelTheory.RankLogicGame
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Strict Separation of `≡_2^ℤ` from `≡_k`, `C^k`, and `FPC` (Section 5.2)

Companion separation and non-vacuity module to `Papers.«lipics-mfcs-2022-75».CFI` for Section 5.2
of Adam Ó Conghaile, *Cohomology in Constraint Satisfaction and Structure Isomorphism*
(LIPIcs MFCS 2022, Article 75, `doi:10.4230/LIPIcs.MFCS.2022.75`).

## Main results

* `Papers.«lipics-mfcs-2022-75».cfiStruct_kWLEquiv_complete`: on `K_{2k+4}` over any `ZMod q`
  (`q ≥ 1`), `CFI_q(K_{2k+4}, 0) ≡_k CFI_q(K_{2k+4}, Pi.single e₀ 1)`.
* `Papers.«lipics-mfcs-2022-75».exists_cfiStruct_kWLEquiv_not_cohomKWLEquiv`: for every `k : ℕ`
  and `q ≥ 2`, strict separation of cohomological `2`-WL (`≡_2^ℤ`) from `k`-WL (`≡_k`) and all
  `C^k` counting sentences (`Cslib.Logic.FO.FiniteVariable.CountingFormula`).
* `Papers.«lipics-mfcs-2022-75».cfiStruct_fpc_equiv_two`,
  `Papers.«lipics-mfcs-2022-75».exists_cfiStruct_fpc_equiv_not_cohomKWLEquiv`, and
  `Papers.«lipics-mfcs-2022-75».cfiProperty_not_fpc_definable` (Theorem 10, Cai–Fürer–Immerman):
  no `FPC` sentence over `cfiTypedSig` can express `HasCFIProperty` on `ℤ_2`-CFI structures,
  while `≡_2^ℤ` separates them.
* `Papers.«lipics-mfcs-2022-75».theorem12_nonvacuous`: non-degenerate positive joint non-vacuity
  witness for Fact 9 and Theorem 12 on `K_3` over `ZMod 4`.
-/

public section

universe w

open FirstOrder Language

namespace Papers.lipics_mfcs_2022_75

section CFISeparation

private def cfiElemSupp {V : Type w} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} : CFIVertex G q → Finset V
  | .vertex v _ _ => {v}
  | .edge e _ => {e.1.1, e.1.2}

private theorem card_cfiElemSupp_le_two {V : Type w} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} (x : CFIVertex G q) :
    (cfiElemSupp x).card ≤ 2 := by
  cases x with
  | vertex _ _ _ => simp [cfiElemSupp]
  | edge _ _ => exact Finset.card_le_two

private theorem completeGraph_connected (m : ℕ) (hm : 0 < m) :
    (⊤ : SimpleGraph (Fin m)).Connected := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv
    exact SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable huv

/-- Local twist-transport isomorphism on a complete graph `G = ⊤` from `Pi.single eNew 1` to
`Pi.single eStar 1` that shifts along either `eStar.1.1` (`useHi = false`) or `eStar.1.2`
(`useHi = true`) through `eNew.1.1`, leaving all untouched vertices and edges pointwise fixed. -/
private def completeTwistTransport {m q : ℕ}
    (eNew eStar : CFIEdge (⊤ : SimpleGraph (Fin m)))
    (hdisj1 : eNew.1.1 ≠ eStar.1.1) (hdisj2 : eNew.1.1 ≠ eStar.1.2)
    (useHi : Bool) :
    let G := (⊤ : SimpleGraph (Fin m))
    CFIStruct G (Pi.single eNew (1 : ZMod q)) ≃[cfiLanguage]
      CFIStruct G (Pi.single eStar (1 : ZMod q)) := by
  classical
  let G := (⊤ : SimpleGraph (Fin m))
  let w₁ : Fin m := eNew.1.1
  let anchor : Fin m := if useHi then eStar.1.2 else eStar.1.1
  have hw_ne_anchor : w₁ ≠ anchor := by
    dsimp only [w₁, anchor]
    cases useHi <;> simp [hdisj1, hdisj2]
  have hadj : G.Adj w₁ anchor := hw_ne_anchor
  let bShift : ∀ v : Fin m, { e : CFIEdge G // e ∈ incidentEdges G v } → ZMod q := fun v e ↦
    singleLoShift eNew 1 v e -
      (if v = anchor ∧ e.1 = eStar then (1 : ZMod q) else 0) -
      stepShift w₁ anchor hadj 1 v e
  have hb_sum : ∀ v : Fin m, ∑ e, bShift v e = 0 := by
    intro v
    dsimp only [bShift]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_singleLoShift_vertex,
      sum_stepShift_vertex]
    have hstar_sum :
        (∑ e : { e : CFIEdge G // e ∈ incidentEdges G v },
          if v = anchor ∧ e.1 = eStar then (1 : ZMod q) else 0) =
          if v = anchor then (1 : ZMod q) else 0 := by
      by_cases hva : v = anchor
      · subst v
        have hmem : eStar ∈ incidentEdges G anchor := by
          dsimp only [anchor]
          cases useHi
          · exact mem_incidentEdges_lo eStar
          · exact mem_incidentEdges_hi eStar
        rw [Finset.sum_eq_single ⟨eStar, hmem⟩]
        · simp
        · intro e _ hne
          have hne1 : e.1 ≠ eStar := fun h ↦ hne (Subtype.ext h)
          simp [hne1]
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
      · simp [hva]
    rw [hstar_sum]
    change (if v = w₁ then (1 : ZMod q) else 0) - (if v = anchor then 1 else 0) -
      ((if v = w₁ then 1 else 0) - (if v = anchor then 1 else 0)) = 0
    exact sub_self _
  have hedge_sum : ∀ e : CFIEdge G,
      bShift e.1.1 ⟨e, mem_incidentEdges_lo e⟩ +
        bShift e.1.2 ⟨e, mem_incidentEdges_hi e⟩ =
        Pi.single (M := fun _ ↦ ZMod q) eNew 1 e -
          Pi.single (M := fun _ ↦ ZMod q) eStar 1 e := by
    intro e
    dsimp only [bShift]
    have hrearr : ∀ a₁ a₂ a₃ b₁ b₂ b₃ : ZMod q,
        (a₁ - a₂ - a₃) + (b₁ - b₂ - b₃) = (a₁ + b₁) - (a₂ + b₂) - (a₃ + b₃) := by
      intro a₁ a₂ a₃ b₁ b₂ b₃
      simp only [sub_eq_add_neg, neg_add]
      ac_rfl
    rw [hrearr, edge_sum_singleLoShift, edge_sum_stepShift, sub_zero]
    have hstar_edge :
        (if e.1.1 = anchor ∧ e = eStar then (1 : ZMod q) else 0) +
          (if e.1.2 = anchor ∧ e = eStar then (1 : ZMod q) else 0) =
          Pi.single (M := fun _ ↦ ZMod q) eStar 1 e := by
      by_cases he : e = eStar
      · subst he
        simp only [Pi.single_eq_same, and_true]
        dsimp only [anchor]
        cases useHi
        · simp [ne_of_gt e.2.1]
        · simp [ne_of_lt e.2.1]
      · simp [he]
    rw [hstar_edge]
    by_cases he : e = eNew
    · subst he
      simp
    · simp [he]
  let dShift : CFIEdge G → ZMod q := fun e ↦ -bShift e.1.2 ⟨e, mem_incidentEdges_hi e⟩
  refine cfiShiftIso bShift hb_sum dShift ?_ ?_
  · intro e
    have he := hedge_sum e
    dsimp only [dShift]
    have h1 : bShift e.1.1 ⟨e, mem_incidentEdges_lo e⟩ +
          Pi.single (M := fun _ ↦ ZMod q) eStar 1 e =
        Pi.single (M := fun _ ↦ ZMod q) eNew 1 e - bShift e.1.2 ⟨e, mem_incidentEdges_hi e⟩ := by
      have h2 : bShift e.1.1 ⟨e, mem_incidentEdges_lo e⟩ +
          bShift e.1.2 ⟨e, mem_incidentEdges_hi e⟩ +
          Pi.single (M := fun _ ↦ ZMod q) eStar 1 e =
          Pi.single (M := fun _ ↦ ZMod q) eNew 1 e := by
        rw [he, sub_add_cancel]
      exact eq_sub_of_add_eq (by rwa [add_right_comm] at h2)
    rw [sub_eq_add_neg] at h1
    exact h1
  · intro e
    exact add_neg_cancel _

/-- On any vertex `v ∉ {eNew.1.1, anchor}`, `completeTwistTransport` fixes every element of the
vertex block `v`. -/
private theorem completeTwistTransport_vertex_eq {m q : ℕ}
    (eNew eStar : CFIEdge (⊤ : SimpleGraph (Fin m)))
    (hdisj1 : eNew.1.1 ≠ eStar.1.1) (hdisj2 : eNew.1.1 ≠ eStar.1.2)
    (useHi : Bool) (v : Fin m)
    (hv1 : v ≠ eNew.1.1)
    (hv2 : v ≠ if useHi then eStar.1.2 else eStar.1.1)
    (a : { e : CFIEdge (⊤ : SimpleGraph (Fin m)) //
      e ∈ incidentEdges (⊤ : SimpleGraph (Fin m)) v } → ZMod q)
    (ha : ∑ e, a e = 0) :
    (completeTwistTransport (q := q) eNew eStar hdisj1 hdisj2 useHi
      ⟨.vertex v a ha⟩).val = .vertex v a ha := by
  unfold completeTwistTransport
  rw [cfiShiftIso_vertex]
  congr 1
  funext e
  rw [singleLoShift_eq_zero_of_ne_lo eNew 1 v e hv1,
    stepShift_eq_zero_of_ne_endpoints _ _ _ 1 v e hv1 hv2]
  simp [hv2]

/-- On any edge `e` avoiding `eNew.1.1` (and with `e ≠ eStar` if `useHi = true`),
`completeTwistTransport` fixes every element `.edge e c` (in particular, when `useHi = false`,
it fixes `.edge e c` for EVERY edge `e` avoiding `eNew.1.1`, including `e = eStar`). -/
private theorem completeTwistTransport_edge_eq {m q : ℕ}
    (eNew eStar : CFIEdge (⊤ : SimpleGraph (Fin m)))
    (hdisj1 : eNew.1.1 ≠ eStar.1.1) (hdisj2 : eNew.1.1 ≠ eStar.1.2)
    (useHi : Bool) (e : CFIEdge (⊤ : SimpleGraph (Fin m))) (c : ZMod q)
    (he1 : e.1.1 ≠ eNew.1.1) (he2 : e.1.2 ≠ eNew.1.1)
    (heStar : useHi = true → e ≠ eStar) :
    (completeTwistTransport (q := q) eNew eStar hdisj1 hdisj2 useHi
      ⟨.edge e c⟩).val = .edge e c := by
  unfold completeTwistTransport
  rw [cfiShiftIso_edge]
  dsimp only
  congr 1
  have hne_link : e ≠ mkCFIEdge (G := (⊤ : SimpleGraph (Fin m))) eNew.1.1
      (if useHi then eStar.1.2 else eStar.1.1)
      (by cases useHi <;> simp [hdisj1, hdisj2]) := by
    intro hEq
    have hmem : eNew.1.1 = e.1.1 ∨ eNew.1.1 = e.1.2 := by
      have hend := mkCFIEdge_endpoints (G := (⊤ : SimpleGraph (Fin m))) eNew.1.1
        (if useHi then eStar.1.2 else eStar.1.1)
        (by cases useHi <;> simp [hdisj1, hdisj2])
      rw [← hEq] at hend
      rcases hend with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1.symm
      · exact Or.inr h2.symm
    exact hmem.elim he1.symm he2.symm
  have hmid : ¬ (e.1.2 = (if useHi then eStar.1.2 else eStar.1.1) ∧ e = eStar) := by
    rintro ⟨hhi, rfl⟩
    cases h : useHi
    · rw [h] at hhi
      exact ne_of_gt e.2.1 hhi
    · exact heStar h rfl
  rw [singleLoShift_eq_zero_of_ne_lo eNew 1 e.1.2 ⟨e, mem_incidentEdges_hi e⟩ he2,
    stepShift_eq_zero_of_ne_edge _ _ _ 1 e.1.2 ⟨e, mem_incidentEdges_hi e⟩ hne_link]
  simp [hmid]

/-- When `eStar` avoids `cfiElemSupp x` for all `x ∈ U`, any `cfiLanguage`-isomorphism
`φ : CFIStruct G (Pi.single eStar 1) ≃ CFIStruct G h` restricts to a `PartialIso` from
`CFIStruct G 0` to `CFIStruct G h` on `U`. -/
private def partialIsoOfAvoidEdge {V : Type w} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} {h : CFIEdge G → ZMod q}
    {eStar : CFIEdge G} {U : Set (CFIStruct G (fun _ ↦ (0 : ZMod q)))}
    (φ : CFIStruct G (Pi.single eStar (1 : ZMod q)) ≃[cfiLanguage] CFIStruct G h)
    (havoid : ∀ x ∈ U, eStar.1.1 ∉ cfiElemSupp x.val ∧ eStar.1.2 ∉ cfiElemSupp x.val) :
    PartialIso cfiLanguage (CFIStruct G (fun _ ↦ (0 : ZMod q))) (CFIStruct G h) U where
  toFun x := φ ⟨x.1.val⟩
  inj' x y hxy := by
    have h1 : (⟨x.1.val⟩ : CFIStruct G (Pi.single eStar (1 : ZMod q))) = ⟨y.1.val⟩ :=
      φ.injective hxy
    have h2 : x.1.val = y.1.val :=
      congrArg (CFIStruct.val (g := Pi.single eStar (1 : ZMod q))) h1
    exact Subtype.ext (CFIStruct.ext h2)
  map_rel' {n} R x hx := by
    match n, R with
    | 0, R | 1, R | _ + 3, R => exact PEmpty.elim R
    | 2, .preord =>
      have h1 := (φ.map_rel (n := 2) CFIRel.preord (fun i ↦ ⟨(x i).1.val⟩)).2
      simpa [cfiStruct_relMap_preord] using h1 (by simpa [cfiStruct_relMap_preord] using hx)
    | 2, .cyc =>
      have h1 := (φ.map_rel (n := 2) CFIRel.cyc (fun i ↦ ⟨(x i).1.val⟩)).2
      simpa [cfiStruct_relMap_cyc] using h1 (by simpa [cfiStruct_relMap_cyc] using hx)
    | 2, .inc =>
      have h1 := (φ.map_rel (n := 2) CFIRel.inc (fun i ↦ ⟨(x i).1.val⟩)).2
      rw [cfiStruct_relMap_inc] at hx ⊢
      have hsrc : cfiInc (Pi.single eStar (1 : ZMod q)) (x 0).1.val (x 1).1.val := by
        rcases (cfiInc_iff _ _ _).1 hx with ⟨v, a, ha, e, c, hv, he, hcase⟩
        have hne : e ≠ eStar := by
          intro hEq
          have hmem : eStar.1.1 ∈ cfiElemSupp (x 1).1.val := by
            rw [he, hEq]; simp [cfiElemSupp]
          exact (havoid (x 1).1 (x 1).2).1 hmem
        refine (cfiInc_iff _ _ _).2 ⟨v, a, ha, e, c, hv, he, ?_⟩
        simpa [Pi.single_eq_of_ne hne] using hcase
      have htgt := h1 (by simpa [cfiStruct_relMap_inc] using hsrc)
      simpa [cfiStruct_relMap_inc] using htgt
  map_rel_rev' {n} R x hx := by
    match n, R with
    | 0, R | 1, R | _ + 3, R => exact PEmpty.elim R
    | 2, .preord =>
      have h1 := (φ.map_rel (n := 2) CFIRel.preord (fun i ↦ ⟨(x i).1.val⟩)).1
      simpa [cfiStruct_relMap_preord] using h1 (by simpa [cfiStruct_relMap_preord] using hx)
    | 2, .cyc =>
      have h1 := (φ.map_rel (n := 2) CFIRel.cyc (fun i ↦ ⟨(x i).1.val⟩)).1
      simpa [cfiStruct_relMap_cyc] using h1 (by simpa [cfiStruct_relMap_cyc] using hx)
    | 2, .inc =>
      have h1 := (φ.map_rel (n := 2) CFIRel.inc (fun i ↦ ⟨(x i).1.val⟩)).1
      have hsrc : cfiInc (Pi.single eStar (1 : ZMod q)) (x 0).1.val (x 1).1.val := by
        have ht := h1 (by simpa [cfiStruct_relMap_inc] using hx)
        simpa [cfiStruct_relMap_inc] using ht
      rw [cfiStruct_relMap_inc]
      rcases (cfiInc_iff _ _ _).1 hsrc with ⟨v, a, ha, e, c, hv, he, hcase⟩
      have hne : e ≠ eStar := by
        intro hEq
        have hmem : eStar.1.1 ∈ cfiElemSupp (x 1).1.val := by
          rw [he, hEq]; simp [cfiElemSupp]
        exact (havoid (x 1).1 (x 1).2).1 hmem
      refine (cfiInc_iff _ _ _).2 ⟨v, a, ha, e, c, hv, he, ?_⟩
      simpa [Pi.single_eq_of_ne hne] using hcase

/-- On the complete graph `K_{2k+4}` over `ZMod q` (`[NeZero q]`), `CFI_q(K_{2k+4}, 0)` and
`CFI_q(K_{2k+4}, Pi.single e₀ 1)` are `k`-Weisfeiler–Leman equivalent (`≡_k`). -/
theorem cfiStruct_kWLEquiv_complete (k : ℕ) {q : ℕ} [NeZero q]
    (e₀ : CFIEdge (⊤ : SimpleGraph (Fin (2 * k + 4)))) :
    let G := (⊤ : SimpleGraph (Fin (2 * k + 4)))
    KWLEquiv cfiLanguage k (CFIStruct G (fun _ ↦ (0 : ZMod q)))
      (CFIStruct G (Pi.single e₀ (1 : ZMod q))) := by
  classical
  let m := 2 * k + 4
  let G := (⊤ : SimpleGraph (Fin m))
  let h0 : CFIEdge G → ZMod q := fun _ ↦ 0
  let h1 : CFIEdge G → ZMod q := Pi.single e₀ 1
  let S : Subpresheaf (localIsoPresheaf cfiLanguage (CFIStruct G h0) (CFIStruct G h1) k) :=
    { sections := fun U ↦
        { s | ∃ (eStar : CFIEdge G)
            (φ : CFIStruct G (Pi.single eStar (1 : ZMod q)) ≃[cfiLanguage] CFIStruct G h1),
            (∀ x ∈ U.carrier, eStar.1.1 ∉ cfiElemSupp x.val ∧ eStar.1.2 ∉ cfiElemSupp x.val) ∧
            ∀ x : U.carrier, (s : PartialIso cfiLanguage (CFIStruct G h0) (CFIStruct G h1)
              U.carrier).toFun x = φ ⟨x.1.val⟩ }
      down_closed := fun {U' U} h {s} hs ↦ by
        rcases hs with ⟨eStar, φ, havoid, heq⟩
        let s₀ : PartialIso cfiLanguage (CFIStruct G h0) (CFIStruct G h1) U.carrier := s
        refine ⟨eStar, φ, fun x hx ↦ havoid x (SubsetsLE.le_iff.1 h hx), fun x ↦ ?_⟩
        change (s₀.restrict (SubsetsLE.le_iff.1 h)) x = φ ⟨x.1.val⟩
        exact (PartialIso.restrict_apply (SubsetsLE.le_iff.1 h) s₀ x).trans
          (heq ⟨x.1, SubsetsLE.le_iff.1 h x.2⟩) }
  refine kWLEquiv_iff.2 ⟨S, ?_, ?_⟩
  · let sEmpty : PartialIso cfiLanguage (CFIStruct G h0) (CFIStruct G h1)
        (SubsetsLE.empty : SubsetsLE (CFIStruct G h0) k).carrier :=
      partialIsoOfAvoidEdge (FirstOrder.Language.Equiv.refl cfiLanguage (CFIStruct G h1))
        fun _ hx ↦ (SubsetsLE.not_mem_empty hx).elim
    refine Subpresheaf.nonempty_iff.2 ⟨SubsetsLE.empty, sEmpty, e₀,
      FirstOrder.Language.Equiv.refl cfiLanguage (CFIStruct G h1),
      fun _ hx ↦ (SubsetsLE.not_mem_empty hx).elim, fun _ ↦ rfl⟩
  · intro U s hs
    let s₀ : PartialIso cfiLanguage (CFIStruct G h0) (CFIStruct G h1) U.carrier := s
    rcases hs with ⟨eStar, φ, havoid, heq⟩
    change BijForth S s₀
    rw [bijForth_iff]
    intro hU
    let b : CFIStruct G h0 ≃ CFIStruct G h1 :=
      { toFun := fun x ↦ φ ⟨x.val⟩
        invFun := fun y ↦ ⟨(φ.symm y).val⟩
        left_inv := fun ⟨x⟩ ↦ by
          dsimp only
          rw [φ.symm_apply_apply]
        right_inv := fun y ↦ φ.apply_symm_apply y }
    refine ⟨b, fun a ↦ ?_⟩
    let U' := U.insert a hU
    let Ufin : Finset (CFIStruct G h0) := U'.finite.toFinset
    let forbid : Finset (Fin m) :=
      Ufin.biUnion (fun x ↦ cfiElemSupp x.val) ∪ {eStar.1.1, eStar.1.2}
    have hcard_forbid : forbid.card + 2 ≤ Fintype.card (Fin m) := by
      have hUcard : Ufin.card = U'.carrier.ncard := by
        rw [← Set.ncard_coe_finset Ufin]
        congr 1
        ext x
        simp [Ufin]
      have h1 : (Ufin.biUnion fun x ↦ cfiElemSupp x.val).card ≤
          ∑ x ∈ Ufin, (cfiElemSupp x.val).card := Finset.card_biUnion_le
      have h2 : (∑ x ∈ Ufin, (cfiElemSupp x.val).card) ≤ ∑ _ ∈ Ufin, 2 :=
        Finset.sum_le_sum fun x _ ↦ card_cfiElemSupp_le_two x.val
      have h3 : (Ufin.biUnion fun x ↦ cfiElemSupp x.val).card ≤ 2 * k := by
        calc
          (Ufin.biUnion fun x ↦ cfiElemSupp x.val).card ≤ ∑ _ ∈ Ufin, 2 := h1.trans h2
          _ = Ufin.card * 2 := by simp
          _ = U'.carrier.ncard * 2 := by rw [hUcard]
          _ ≤ k * 2 := Nat.mul_le_mul_right 2 U'.ncard_le
          _ = 2 * k := Nat.mul_comm k 2
      have h4 : forbid.card ≤ 2 * k + 2 :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add h3 Finset.card_le_two)
      rw [Fintype.card_fin]
      omega
    have hcompl_card : 2 ≤ (Finset.univ \ forbid).card := by
      have hsub : forbid ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub, Finset.card_univ]
      omega
    rcases Finset.one_lt_card.1 (lt_of_lt_of_le (by decide : 1 < 2) hcompl_card) with
      ⟨u₁, hu₁, u₂, hu₂, hne12⟩
    have hu₁_not : u₁ ∉ forbid := (Finset.mem_sdiff.1 hu₁).2
    have hu₂_not : u₂ ∉ forbid := (Finset.mem_sdiff.1 hu₂).2
    let eNew : CFIEdge G := mkCFIEdge u₁ u₂ hne12
    have heNew_not : eNew.1.1 ∉ forbid ∧ eNew.1.2 ∉ forbid := by
      rcases mkCFIEdge_endpoints (G := G) u₁ u₂ hne12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1.symm ▸ hu₁_not, h2.symm ▸ hu₂_not⟩
      · exact ⟨h1.symm ▸ hu₂_not, h2.symm ▸ hu₁_not⟩
    have havoid_new : ∀ x ∈ U'.carrier,
        eNew.1.1 ∉ cfiElemSupp x.val ∧ eNew.1.2 ∉ cfiElemSupp x.val := by
      intro x hx
      refine ⟨fun hm ↦ heNew_not.1 (Finset.mem_union_left _
          (Finset.mem_biUnion.2 ⟨x, U'.finite.mem_toFinset.2 hx, hm⟩)),
        fun hm ↦ heNew_not.2 (Finset.mem_union_left _
          (Finset.mem_biUnion.2 ⟨x, U'.finite.mem_toFinset.2 hx, hm⟩))⟩
    have hdisj1 : eNew.1.1 ≠ eStar.1.1 := fun h ↦
      heNew_not.1 (Finset.mem_union_right _ (by simp [h]))
    have hdisj2 : eNew.1.1 ≠ eStar.1.2 := fun h ↦
      heNew_not.1 (Finset.mem_union_right _ (by simp [h]))
    let useHi : Bool := decide (cfiBlock a.val = Sum.inl eStar.1.1)
    let ψ : CFIStruct G (Pi.single eNew (1 : ZMod q)) ≃[cfiLanguage]
        CFIStruct G (Pi.single eStar (1 : ZMod q)) :=
      completeTwistTransport eNew eStar hdisj1 hdisj2 useHi
    let φ' : CFIStruct G (Pi.single eNew (1 : ZMod q)) ≃[cfiLanguage] CFIStruct G h1 :=
      φ.comp ψ
    let s' : PartialIso cfiLanguage (CFIStruct G h0) (CFIStruct G h1) U'.carrier :=
      partialIsoOfAvoidEdge φ' havoid_new
    have hψ_fix_U : ∀ x : U.carrier, (ψ ⟨x.1.val⟩).val = x.1.val := by
      intro x
      have hxU' : x.1 ∈ U'.carrier := U.le_insert a hU x.2
      have hne_new : eNew.1.1 ∉ cfiElemSupp x.1.val := (havoid_new x.1 hxU').1
      have hne_star1 : eStar.1.1 ∉ cfiElemSupp x.1.val := (havoid x.1 x.2).1
      have hne_star2 : eStar.1.2 ∉ cfiElemSupp x.1.val := (havoid x.1 x.2).2
      cases hx : x.1.val with
      | vertex v av hav =>
        rw [hx] at hne_new hne_star1 hne_star2
        simp only [cfiElemSupp, Finset.mem_singleton] at hne_new hne_star1 hne_star2
        exact completeTwistTransport_vertex_eq eNew eStar hdisj1 hdisj2 useHi v
          (Ne.symm hne_new) (by cases useHi <;> simp [Ne.symm hne_star1, Ne.symm hne_star2]) av hav
      | edge e c =>
        rw [hx] at hne_new hne_star1 hne_star2
        simp only [cfiElemSupp, Finset.mem_insert, Finset.mem_singleton, not_or]
          at hne_new hne_star1 hne_star2
        exact completeTwistTransport_edge_eq eNew eStar hdisj1 hdisj2 useHi e c
          (Ne.symm hne_new.1) (Ne.symm hne_new.2)
          (fun _ hEq ↦ hne_star1.1 (congrArg (fun e' ↦ e'.1.1) hEq.symm))
    have hψ_fix_a : (ψ ⟨a.val⟩).val = a.val := by
      have haU' : a ∈ U'.carrier := U.mem_insert_self a hU
      have hne_new : eNew.1.1 ∉ cfiElemSupp a.val := (havoid_new a haU').1
      cases ha : a.val with
      | vertex v av hav =>
        rw [ha] at hne_new
        simp only [cfiElemSupp, Finset.mem_singleton] at hne_new
        have huse : useHi = decide (v = eStar.1.1) := by
          dsimp only [useHi]
          rw [ha, cfiBlock_vertex]
          simp
        have hv2 : v ≠ if useHi then eStar.1.2 else eStar.1.1 := by
          rw [huse]
          by_cases hv : v = eStar.1.1
          · subst hv; simp [ne_of_lt eStar.2.1]
          · simp [hv]
        exact completeTwistTransport_vertex_eq eNew eStar hdisj1 hdisj2 useHi v
          (Ne.symm hne_new) hv2 av hav
      | edge e c =>
        rw [ha] at hne_new
        simp only [cfiElemSupp, Finset.mem_insert, Finset.mem_singleton, not_or] at hne_new
        have huse : useHi = false := by
          dsimp only [useHi]
          rw [ha, cfiBlock_edge]
          simp
        exact completeTwistTransport_edge_eq eNew eStar hdisj1 hdisj2 useHi e c
          (Ne.symm hne_new.1) (Ne.symm hne_new.2)
          (fun htrue ↦ by rw [huse] at htrue; exact Bool.noConfusion htrue)
    refine ⟨s', ⟨eNew, φ', havoid_new, fun _ ↦ rfl⟩, ?_, ?_⟩
    · apply DFunLike.ext
      intro x
      rw [PartialIso.restrict_apply]
      change φ (ψ ⟨x.1.val⟩) = s₀ x
      have hpsi : ψ ⟨x.1.val⟩ = ⟨x.1.val⟩ := CFIStruct.ext (hψ_fix_U x)
      rw [hpsi]
      exact (heq x).symm
    · change φ (ψ ⟨a.val⟩) = φ ⟨a.val⟩
      exact congrArg φ (CFIStruct.ext hψ_fix_a)

end CFISeparation

/-- Strict separation of cohomological `2`-WL equivalence (`≡_2^ℤ`) from `k`-WL equivalence (`≡_k`)
and `k`-variable counting logic `C^k` (Section 5.2): for every `k : ℕ` and every modulus `q ≥ 2`,
there exist connected ordered CFI structures `CFI_q(K_{2k+4}, g)` and `CFI_q(K_{2k+4}, h)` that are
`k`-WL equivalent and indistinguishable by all `C^k` sentences
(`Cslib.Logic.FO.FiniteVariable.CountingFormula`), yet differ on the CFI property
(`HasCFIProperty g ∧ ¬ HasCFIProperty h`), are non-isomorphic, and are separated by cohomological
`2`-WL (`¬ (A ≡_2^ℤ B)`). -/
theorem exists_cfiStruct_kWLEquiv_not_cohomKWLEquiv (k : ℕ) {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    ∃ (V : Type) (_ : Fintype V) (_ : LinearOrder V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (g h : CFIEdge G → ZMod q),
      G.Connected ∧
      HasCFIProperty g ∧ ¬ HasCFIProperty h ∧
      KWLEquiv cfiLanguage k (CFIStruct G g) (CFIStruct G h) ∧
      (∀ (φ : Cslib.Logic.FO.FiniteVariable.CountingFormula cfiLanguage k),
        φ.freeVars = ∅ →
        ∀ (a₀ : Fin k → CFIStruct G g) (b₀ : Fin k → CFIStruct G h),
          φ.Realize a₀ ↔ φ.Realize b₀) ∧
      ¬ CohomKWLEquiv cfiLanguage 2 (CFIStruct G g) (CFIStruct G h) ∧
      ¬ Nonempty (CFIStruct G g ≃[cfiLanguage] CFIStruct G h) := by
  classical
  let m := 2 * k + 4
  let G : SimpleGraph (Fin m) := ⊤
  let e₀ : CFIEdge G :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp, by simp [G, SimpleGraph.top_adj]⟩
  let g : CFIEdge G → ZMod q := fun _ ↦ 0
  let h : CFIEdge G → ZMod q := Pi.single e₀ 1
  have hconn : G.Connected := completeGraph_connected m (by omega)
  have hg : HasCFIProperty g := by
    rw [hasCFIProperty_iff]
    exact Finset.sum_const_zero
  have hsum_h : (∑ e : CFIEdge G, h e) = 1 := by
    dsimp only [h]
    rw [Finset.sum_eq_single e₀]
    · exact Pi.single_eq_same e₀ 1
    · intro e _ hne
      exact Pi.single_eq_of_ne hne 1
    · intro hnot
      exact (hnot (Finset.mem_univ e₀)).elim
  have h10 : (1 : ZMod q) ≠ 0 := by
    have _ : Fact (1 < q) := ⟨by omega⟩
    exact one_ne_zero
  have hh : ¬ HasCFIProperty h := by
    rw [hasCFIProperty_iff, hsum_h]
    exact h10
  have hwl : KWLEquiv cfiLanguage k (CFIStruct G g) (CFIStruct G h) :=
    cfiStruct_kWLEquiv_complete k e₀
  have hck : ∀ (φ : Cslib.Logic.FO.FiniteVariable.CountingFormula cfiLanguage k),
      φ.freeVars = ∅ →
      ∀ (a₀ : Fin k → CFIStruct G g) (b₀ : Fin k → CFIStruct G h),
        φ.Realize a₀ ↔ φ.Realize b₀ :=
    fun _ hφ a₀ b₀ ↦ hwl.realize_countingFormula_iff hφ a₀ b₀
  have hnot_iso : ¬ Nonempty (CFIStruct G g ≃[cfiLanguage] CFIStruct G h) := by
    rw [nonempty_equiv_cfiStruct_iff_sum_eq hconn g h]
    intro heq
    apply h10
    rw [← hsum_h, ← heq]
    exact hasCFIProperty_iff.1 hg
  have hnot_cohom : ¬ CohomKWLEquiv cfiLanguage 2 (CFIStruct G g) (CFIStruct G h) := by
    rw [cohomKWLEquiv_cfiStruct_iff_iso le_rfl g h]
    exact hnot_iso
  exact ⟨Fin m, inferInstance, inferInstance, G, inferInstance, g, h,
    hconn, hg, hh, hwl, hck, hnot_cohom, hnot_iso⟩

/-- Positive non-degenerate joint non-vacuity witness for Fact 9 and Theorem 12: on the connected
complete graph `K_3` over `ZMod 4` with two distinct zero-sum edge labelings `g = 0` and
`h` summing to `0` (`1 + 1 + 2 = 0` in `ZMod 4`), `CFI_4(K_3, g)` and `CFI_4(K_3, h)` are
isomorphic, cohomologically `2`-WL equivalent, and both satisfy `HasCFIProperty`. -/
theorem theorem12_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : LinearOrder V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (g h : CFIEdge G → ZMod 4),
      G.Connected ∧ g ≠ h ∧
      HasCFIProperty g ∧ HasCFIProperty h ∧
      CohomKWLEquiv cfiLanguage 2 (CFIStruct G g) (CFIStruct G h) ∧
      Nonempty (CFIStruct G g ≃[cfiLanguage] CFIStruct G h) := by
  let G : SimpleGraph (Fin 3) := ⊤
  let e01 : CFIEdge G := ⟨(0, 1), by decide, by decide⟩
  let e02 : CFIEdge G := ⟨(0, 2), by decide, by decide⟩
  let e12 : CFIEdge G := ⟨(1, 2), by decide, by decide⟩
  let g : CFIEdge G → ZMod 4 := fun _ ↦ 0
  let h : CFIEdge G → ZMod 4 := fun e ↦ if e = e01 then 1 else if e = e02 then 1 else 2
  have hconn : G.Connected := completeGraph_connected 3 (by decide)
  have hne : g ≠ h := by
    intro heq
    have hval := congrFun heq e01
    simp only [g, h, ↓reduceIte] at hval
    exact absurd hval (by decide)
  have hg : HasCFIProperty g := by
    rw [hasCFIProperty_iff]
    exact Finset.sum_const_zero
  have hedges : (Finset.univ : Finset (CFIEdge G)) = {e01, e02, e12} := by
    ext ⟨⟨u, v⟩, hlt, _⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      Prod.mk.injEq, true_iff, e01, e02, e12]
    fin_cases u <;> fin_cases v <;> simp_all
  have hh : HasCFIProperty h := by
    rw [hasCFIProperty_iff, hedges]
    have h1 : e01 ∉ ({e02, e12} : Finset (CFIEdge G)) := by decide
    have h2 : e02 ≠ e12 := by decide
    rw [Finset.sum_insert h1, Finset.sum_pair h2]
    decide
  have hiso : Nonempty (CFIStruct G g ≃[cfiLanguage] CFIStruct G h) :=
    (nonempty_equiv_cfiStruct_iff_sum_eq hconn g h).2
      ((hasCFIProperty_iff.1 hg).trans (hasCFIProperty_iff.1 hh).symm)
  exact ⟨Fin 3, inferInstance, inferInstance, G, inferInstance, g, h,
    hconn, hne, hg, hh, (cohomKWLEquiv_cfiStruct_iff_iso le_rfl g h).2 hiso, hiso⟩

/-! ### Theorems 10–11 & Section 5.2 Corollary: Inexpressibility in FPC and Rank Logic -/

/-- Two-sorted typed signature corresponding to the arity-`2` CFI signature `cfiLanguage`. -/
@[reducible, expose]
def cfiTypedSig : PaperLib.FiniteModelTheory.TypedSignature where
  Rel := CFIRel
  fintypeRel := Fintype.ofEquiv (Fin 3)
    { toFun := fun i ↦ match i.1 with | 0 => .preord | 1 => .cyc | _ => .inc
      invFun := fun | .preord => 0 | .cyc => 1 | .inc => 2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun r ↦ by cases r <;> rfl }
  arity _ := (2, 0)

/-- View a finite `ℤ_q`-CFI structure `CFIStruct G g` as a `TwoSortedStructure cfiTypedSig`. -/
@[expose]
noncomputable def CFIStruct.toTwoSorted {V : Type w} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} [NeZero q]
    (g : CFIEdge G → ZMod q) :
    PaperLib.FiniteModelTheory.TwoSortedStructure.{w} cfiTypedSig where
  A := CFIStruct G g
  fintypeA := inferInstance
  decidableEqA := Classical.decEq _
  relMap
    | .preord => { p | cfiPreord (p.1 0).val (p.1 1).val }
    | .cyc => { p | cfiCyc (p.1 0).val (p.1 1).val }
    | .inc => { p | cfiInc g (p.1 0).val (p.1 1).val }

section FPCInvariance

open PaperLib

private structure FPCGameInvariant {sig : FiniteModelTheory.TypedSignature}
    (S₁ S₂ : FiniteModelTheory.TwoSortedStructure.{w} sig) (K : ℕ) where
  card_eq : Fintype.card S₁.A = Fintype.card S₂.A
  relSet : ∀ {k : ℕ}, k ≤ K → Set ((Fin k → S₁.A) × (Fin k → S₂.A))
  reindex : ∀ {k₁ k₂ : ℕ} (h₁ : k₁ ≤ K) (h₂ : k₂ ≤ K) (g : Fin k₁ → Fin k₂)
      {u : Fin k₂ → S₁.A} {v : Fin k₂ → S₂.A},
      (u, v) ∈ relSet h₂ → (u ∘ g, v ∘ g) ∈ relSet h₁
  eq_iff : ∀ {k : ℕ} (hk : k ≤ K) {u : Fin k → S₁.A} {v : Fin k → S₂.A},
      (u, v) ∈ relSet hk → ∀ i j : Fin k, u i = u j ↔ v i = v j
  rel_iff : ∀ {k : ℕ} (hk : k ≤ K) {u : Fin k → S₁.A} {v : Fin k → S₂.A},
      (u, v) ∈ relSet hk → ∀ (r : sig.Rel) (aE : Fin (sig.arity r).1 → Fin k)
        (vN : Fin (sig.arity r).2 → FiniteModelTheory.NumSort S₁.A),
      (u ∘ aE, vN) ∈ S₁.relMap r ↔
        (v ∘ aE, Fin.cast (congrArg (· + 1) card_eq) ∘ vN) ∈ S₂.relMap r
  bij_ext : ∀ {k : ℕ} (hk : k + 1 ≤ K) {u : Fin k → S₁.A} {v : Fin k → S₂.A},
      (u, v) ∈ relSet (Nat.le_of_succ_le hk) →
      ∃ f : S₁.A ≃ S₂.A, ∀ a : S₁.A, (Fin.cons a u, Fin.cons (f a) v) ∈ relSet hk

private def FPCGameInvariant.RelEnvCompat {sig : FiniteModelTheory.TypedSignature}
    {S₁ S₂ : FiniteModelTheory.TwoSortedStructure.{w} sig} {K : ℕ}
    (I : FPCGameInvariant S₁ S₂ K) {Γ : List (ℕ × ℕ)} {k : ℕ}
    (u : Fin k → S₁.A) (v : Fin k → S₂.A)
    (ρ₁ : FiniteModelTheory.RelEnv Γ S₁.A)
    (ρ₂ : FiniteModelTheory.RelEnv Γ S₂.A) : Prop :=
  ∀ {ar : ℕ × ℕ} (r : FiniteModelTheory.RelVar Γ ar)
    {k' : ℕ} (hk' : k' ≤ K) (u' : Fin k' → S₁.A) (v' : Fin k' → S₂.A),
    (u', v') ∈ I.relSet hk' →
    ∀ (g₀ : Fin k → Fin k'), u' ∘ g₀ = u → v' ∘ g₀ = v →
    ∀ (g : Fin ar.1 → Fin k') (ns : Fin ar.2 → FiniteModelTheory.NumSort S₁.A),
      (u' ∘ g, ns) ∈ ρ₁ r ↔
        (v' ∘ g, Fin.cast (congrArg (· + 1) I.card_eq) ∘ ns) ∈ ρ₂ r

private theorem FPCGameInvariant.relEnvCompat_empty {sig : FiniteModelTheory.TypedSignature}
    {S₁ S₂ : FiniteModelTheory.TwoSortedStructure.{w} sig} {K : ℕ}
    (I : FPCGameInvariant S₁ S₂ K) {k : ℕ} (u : Fin k → S₁.A) (v : Fin k → S₂.A) :
    I.RelEnvCompat (Γ := []) u v
      FiniteModelTheory.RelEnv.empty FiniteModelTheory.RelEnv.empty := by
  intro _ r
  nomatch r

private theorem FPCGameInvariant.RelEnvCompat.comp {sig : FiniteModelTheory.TypedSignature}
    {S₁ S₂ : FiniteModelTheory.TwoSortedStructure.{w} sig} {K : ℕ}
    {I : FPCGameInvariant S₁ S₂ K} {Γ : List (ℕ × ℕ)} {k k₁ : ℕ}
    {u : Fin k → S₁.A} {v : Fin k → S₂.A} {u₁ : Fin k₁ → S₁.A} {v₁ : Fin k₁ → S₂.A}
    {ρ₁ : FiniteModelTheory.RelEnv Γ S₁.A} {ρ₂ : FiniteModelTheory.RelEnv Γ S₂.A}
    (hcompat : I.RelEnvCompat u v ρ₁ ρ₂)
    (g₀ : Fin k → Fin k₁) (hu : u₁ ∘ g₀ = u) (hv : v₁ ∘ g₀ = v) :
    I.RelEnvCompat u₁ v₁ ρ₁ ρ₂ := by
  intro ar r k' hk' u' v' hrel g' hu' hv' g ns
  exact hcompat r hk' u' v' hrel (g' ∘ g₀)
    (by rw [← Function.comp_assoc, hu', hu])
    (by rw [← Function.comp_assoc, hv', hv]) g ns

private theorem FPCGameInvariant.realize_iff {sig : FiniteModelTheory.TypedSignature}
    {S₁ S₂ : FiniteModelTheory.TwoSortedStructure.{w} sig} {K : ℕ}
    (I : FPCGameInvariant S₁ S₂ K) {Γ : List (ℕ × ℕ)} {α β : Type}
    (φ : FiniteModelTheory.Formula sig .fpc Γ α β) :
    ∀ {k : ℕ} (hk : k + (FiniteModelTheory.Formula.ofFPC (ext := .fpRk) φ).elemVarDepth ≤ K)
      (idx : α → Fin k) {u : Fin k → S₁.A} {v : Fin k → S₂.A},
      (u, v) ∈ I.relSet (by omega) →
      ∀ {ρ₁ : FiniteModelTheory.RelEnv Γ S₁.A} {ρ₂ : FiniteModelTheory.RelEnv Γ S₂.A},
        I.RelEnvCompat u v ρ₁ ρ₂ →
        ∀ (vN : β → FiniteModelTheory.NumSort S₁.A),
          φ.Realize S₁ ρ₁ (u ∘ idx) vN ↔
            φ.Realize S₂ ρ₂ (v ∘ idx)
              (Fin.cast (congrArg (· + 1) I.card_eq) ∘ vN) := by
  induction φ with
  | eqE x y =>
    intro k hk idx u v huv _ _ _ _
    exact I.eq_iff (by omega) huv (idx x) (idx y)
  | eqN x y =>
    intro _ _ _ _ _ _ _ _ _ vN
    simp only [FiniteModelTheory.Formula.realize_eqN, Function.comp_apply, Fin.cast_inj]
  | leN x y =>
    intro _ _ _ _ _ _ _ _ _ vN
    simp only [FiniteModelTheory.Formula.realize_leN, Function.comp_apply,
      Fin.le_def, Fin.val_cast]
  | rel r aE aN =>
    intro k hk idx u v huv _ _ _ vN
    simpa only [FiniteModelTheory.Formula.realize_rel, Function.comp_assoc] using
      I.rel_iff (by omega) huv r (idx ∘ aE) (vN ∘ aN)
  | relVar r aE aN =>
    intro k hk idx u v huv ρ₁ ρ₂ hρ vN
    simpa only [FiniteModelTheory.Formula.realize_relVar, Function.comp_assoc] using
      hρ r (by omega) u v huv id rfl rfl (idx ∘ aE) (vN ∘ aN)
  | neg φ ih =>
    intro k hk idx u v huv ρ₁ ρ₂ hρ vN
    exact not_congr (ih hk idx huv hρ vN)
  | conj φ ψ ih₁ ih₂ =>
    intro k hk idx u v huv ρ₁ ρ₂ hρ vN
    have h1 : k + (FiniteModelTheory.Formula.ofFPC (ext := .fpRk) φ).elemVarDepth ≤ K := by
      simp only [FiniteModelTheory.Formula.ofFPC,
        FiniteModelTheory.Formula.elemVarDepth] at hk
      omega
    have h2 : k + (FiniteModelTheory.Formula.ofFPC (ext := .fpRk) ψ).elemVarDepth ≤ K := by
      simp only [FiniteModelTheory.Formula.ofFPC,
        FiniteModelTheory.Formula.elemVarDepth] at hk
      omega
    exact and_congr (ih₁ h1 idx huv hρ vN) (ih₂ h2 idx huv hρ vN)
  | exE φ ih =>
    intro k hk idx u v huv ρ₁ ρ₂ hρ vN
    have hk' :
        k + 1 + (FiniteModelTheory.Formula.ofFPC (ext := .fpRk) φ).elemVarDepth ≤ K := by
      simp only [FiniteModelTheory.Formula.ofFPC,
        FiniteModelTheory.Formula.elemVarDepth] at hk
      omega
    obtain ⟨f, hf⟩ := I.bij_ext (by omega : k + 1 ≤ K) huv
    let idx' : Option _ → Fin (k + 1) := fun x ↦ Option.elim x 0 (fun a ↦ (idx a).succ)
    have hcomp_u : ∀ a : S₁.A, Fin.cons a u ∘ idx' = fun x ↦ Option.elim x a (u ∘ idx) :=
      fun a ↦ by funext x; cases x <;> rfl
    have hcomp_v :
        ∀ a : S₁.A, Fin.cons (f a) v ∘ idx' = fun x ↦ Option.elim x (f a) (v ∘ idx) :=
      fun a ↦ by funext x; cases x <;> rfl
    simp only [FiniteModelTheory.Formula.realize_exE]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨f a, ?_⟩
      have hρ' : I.RelEnvCompat (Fin.cons a u) (Fin.cons (f a) v) ρ₁ ρ₂ :=
        hρ.comp Fin.succ rfl rfl
      have hiff := ih hk' idx' (hf a) hρ' vN
      rw [hcomp_u a, hcomp_v a] at hiff
      exact hiff.mp ha
    · rintro ⟨b, hb⟩
      refine ⟨f.symm b, ?_⟩
      have hρ' : I.RelEnvCompat (Fin.cons (f.symm b) u) (Fin.cons (f (f.symm b)) v) ρ₁ ρ₂ :=
        hρ.comp Fin.succ rfl rfl
      have hiff := ih hk' idx' (hf (f.symm b)) hρ' vN
      rw [hcomp_u, hcomp_v, f.apply_symm_apply] at hiff
      exact hiff.mpr hb
  | exN φ ih =>
    intro k hk idx u v huv ρ₁ ρ₂ hρ vN
    simp only [FiniteModelTheory.Formula.realize_exN]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨Fin.cast (congrArg (· + 1) I.card_eq) m, ?_⟩
      have hsub :
          Fin.cast (congrArg (· + 1) I.card_eq) ∘ (fun x ↦ Option.elim x m vN) =
            fun x ↦ Option.elim x (Fin.cast (congrArg (· + 1) I.card_eq) m)
              (Fin.cast (congrArg (· + 1) I.card_eq) ∘ vN) := by
        funext x; cases x <;> rfl
      rw [← hsub]
      exact (ih hk idx huv hρ _).mp hm
    · rintro ⟨m, hm⟩
      refine ⟨Fin.cast (congrArg (· + 1) I.card_eq.symm) m, ?_⟩
      have hsub :
          Fin.cast (congrArg (· + 1) I.card_eq) ∘
              (fun x ↦ Option.elim x (Fin.cast (congrArg (· + 1) I.card_eq.symm) m) vN) =
            fun x ↦ Option.elim x m (Fin.cast (congrArg (· + 1) I.card_eq) ∘ vN) := by
        funext x; cases x <;> simp
      rw [← hsub] at hm
      exact (ih hk idx huv hρ _).mpr hm
  | count φ μ ih =>
    intro k hk idx u v huv ρ₁ ρ₂ hρ vN
    have hk' :
        k + 1 + (FiniteModelTheory.Formula.ofFPC (ext := .fpRk) φ).elemVarDepth ≤ K := by
      simp only [FiniteModelTheory.Formula.ofFPC,
        FiniteModelTheory.Formula.elemVarDepth] at hk
      omega
    obtain ⟨f, hf⟩ := I.bij_ext (by omega : k + 1 ≤ K) huv
    let idx' : Option _ → Fin (k + 1) := fun x ↦ Option.elim x 0 (fun a ↦ (idx a).succ)
    have hcomp_u : ∀ a : S₁.A, Fin.cons a u ∘ idx' = fun x ↦ Option.elim x a (u ∘ idx) :=
      fun a ↦ by funext x; cases x <;> rfl
    have hcomp_v :
        ∀ a : S₁.A, Fin.cons (f a) v ∘ idx' = fun x ↦ Option.elim x (f a) (v ∘ idx) :=
      fun a ↦ by funext x; cases x <;> rfl
    simp only [FiniteModelTheory.Formula.realize_count, Function.comp_apply, Fin.val_cast]
    have heqv :
        {a : S₁.A // φ.Realize S₁ ρ₁ (fun x ↦ Option.elim x a (u ∘ idx)) vN} ≃
          {b : S₂.A // φ.Realize S₂ ρ₂ (fun x ↦ Option.elim x b (v ∘ idx))
            (Fin.cast (congrArg (· + 1) I.card_eq) ∘ vN)} :=
      Equiv.subtypeEquiv f fun a ↦ by
        have hρ' : I.RelEnvCompat (Fin.cons a u) (Fin.cons (f a) v) ρ₁ ρ₂ :=
          hρ.comp Fin.succ rfl rfl
        have hiff := ih hk' idx' (hf a) hρ' vN
        rwa [hcomp_u a, hcomp_v a] at hiff
    rw [Nat.card_congr heqv]
  | ifp e n body aE aN ih =>
    intro k hk idx u v huv ρ₁ ρ₂ hρ vN
    have hk' :
        k + e + (FiniteModelTheory.Formula.ofFPC (ext := .fpRk) body).elemVarDepth ≤ K := by
      simp only [FiniteModelTheory.Formula.ofFPC,
        FiniteModelTheory.Formula.elemVarDepth] at hk
      omega
    let F₁ : Set (FiniteModelTheory.Tuple S₁.A (e, n)) →
        Set (FiniteModelTheory.Tuple S₁.A (e, n)) :=
      fun R ↦ {t | body.Realize S₁ (FiniteModelTheory.RelEnv.cons R ρ₁)
        (Sum.elim (u ∘ idx) t.1) (Sum.elim vN t.2)}
    let F₂ : Set (FiniteModelTheory.Tuple S₂.A (e, n)) →
        Set (FiniteModelTheory.Tuple S₂.A (e, n)) :=
      fun R ↦ {t | body.Realize S₂ (FiniteModelTheory.RelEnv.cons R ρ₂)
        (Sum.elim (v ∘ idx) t.1)
        (Sum.elim (Fin.cast (congrArg (· + 1) I.card_eq) ∘ vN) t.2)}
    let idx' : _ ⊕ Fin e → Fin (k + e) :=
      Sum.elim (fun a ↦ Fin.castAdd e (idx a)) (Fin.natAdd k)
    have hiter : ∀ t : ℕ,
        I.RelEnvCompat u v
          (FiniteModelTheory.RelEnv.cons ((FiniteModelTheory.ifpStep F₁)^[t] ∅) ρ₁)
          (FiniteModelTheory.RelEnv.cons ((FiniteModelTheory.ifpStep F₂)^[t] ∅) ρ₂) := by
      intro t
      induction t with
      | zero =>
        intro ar r k' hk_k' u' v' hrel g₀ hu' hv' g ns
        cases r with
        | here =>
          simp only [Function.iterate_zero_apply, FiniteModelTheory.RelEnv.cons_here,
            Set.mem_empty_iff_false]
        | there r' =>
          simp only [FiniteModelTheory.RelEnv.cons_there]
          exact hρ r' hk_k' u' v' hrel g₀ hu' hv' g ns
      | succ t iht =>
        intro ar r k' hk_k' u' v' hrel g₀ hu' hv' g ns
        cases r with
        | here =>
          simp only [FiniteModelTheory.RelEnv.cons_here, Function.iterate_succ_apply',
            FiniteModelTheory.ifpStep_eq_union, Set.mem_union]
          refine or_congr (iht .here hk_k' u' v' hrel g₀ hu' hv' g ns) ?_
          simp only [F₁, F₂, Set.mem_ofPred_eq]
          let gcomb : Fin (k + e) → Fin k' := Fin.addCases g₀ g
          have hrel_ke : (Fin.append u (u' ∘ g), Fin.append v (v' ∘ g)) ∈
              I.relSet (by omega : k + e ≤ K) := by
            have h1 : Fin.append u (u' ∘ g) = u' ∘ gcomb := by
              funext z
              refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) z
              · simp [gcomb, Fin.append_left, ← hu']
              · simp [gcomb, Fin.append_right]
            have h2 : Fin.append v (v' ∘ g) = v' ∘ gcomb := by
              funext z
              refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) z
              · simp [gcomb, Fin.append_left, ← hv']
              · simp [gcomb, Fin.append_right]
            rw [h1, h2]
            exact I.reindex (by omega) hk_k' gcomb hrel
          have hcompat_ke :
              I.RelEnvCompat (Fin.append u (u' ∘ g)) (Fin.append v (v' ∘ g))
                (FiniteModelTheory.RelEnv.cons ((FiniteModelTheory.ifpStep F₁)^[t] ∅) ρ₁)
                (FiniteModelTheory.RelEnv.cons ((FiniteModelTheory.ifpStep F₂)^[t] ∅) ρ₂) :=
            iht.comp (Fin.castAdd e)
              (by funext i; simp [Fin.append_left]) (by funext i; simp [Fin.append_left])
          have hiff := ih hk' idx' hrel_ke hcompat_ke (Sum.elim vN ns)
          have hE1 : Fin.append u (u' ∘ g) ∘ idx' = Sum.elim (u ∘ idx) (u' ∘ g) := by
            funext z; cases z <;> simp [idx', Fin.append_left, Fin.append_right]
          have hE2 : Fin.append v (v' ∘ g) ∘ idx' = Sum.elim (v ∘ idx) (v' ∘ g) := by
            funext z; cases z <;> simp [idx', Fin.append_left, Fin.append_right]
          have hN : Fin.cast (congrArg (· + 1) I.card_eq) ∘ Sum.elim vN ns =
              Sum.elim (Fin.cast (congrArg (· + 1) I.card_eq) ∘ vN)
                (Fin.cast (congrArg (· + 1) I.card_eq) ∘ ns) := by
            funext z; cases z <;> rfl
          rwa [hE1, hE2, hN] at hiff
        | there r' =>
          simp only [FiniteModelTheory.RelEnv.cons_there]
          exact hρ r' hk_k' u' v' hrel g₀ hu' hv' g ns
    have hcardT :
        Fintype.card (FiniteModelTheory.Tuple S₁.A (e, n)) =
          Fintype.card (FiniteModelTheory.Tuple S₂.A (e, n)) := by
      rw [FiniteModelTheory.card_tuple, FiniteModelTheory.card_tuple, I.card_eq]
    simp only [FiniteModelTheory.Formula.realize_ifp,
      FiniteModelTheory.ifpOf_eq_iterate, ← hcardT]
    have hstep := hiter (Fintype.card (FiniteModelTheory.Tuple S₁.A (e, n))) .here
      (by omega) u v huv id rfl rfl (idx ∘ aE) (vN ∘ aN)
    simpa only [FiniteModelTheory.RelEnv.cons_here, Function.comp_assoc] using hstep
  | ord h _ _ _ _ _ _ => exact nomatch h
  | rk h _ _ _ _ _ _ _ _ => exact nomatch h

private theorem cfiStruct_relMap_twoSorted {V : Type w} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} [NeZero q] (g : CFIEdge G → ZMod q)
    (r : CFIRel) (xs : Fin 2 → CFIStruct G g)
    (ns : Fin 0 → FiniteModelTheory.NumSort (CFIStruct G g)) :
    (xs, ns) ∈ (CFIStruct.toTwoSorted G g).relMap r ↔
      Structure.RelMap (L := cfiLanguage) (n := 2) r xs := by
  cases r <;> rfl

private theorem cfiStruct_card_eq {V : Type w} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} [NeZero q]
    (g h : CFIEdge G → ZMod q) :
    Fintype.card (CFIStruct.toTwoSorted G g).A =
      Fintype.card (CFIStruct.toTwoSorted G h).A := by
  refine Fintype.card_congr
    { toFun := fun x ↦ ⟨x.val⟩
      invFun := fun x ↦ ⟨x.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private noncomputable def fpcInvariantOfKWLEquiv {V : Type w} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} [NeZero q]
    {g h : CFIEdge G → ZMod q} {K : ℕ}
    (_hwl : KWLEquiv cfiLanguage K (CFIStruct G g) (CFIStruct G h)) :
    FPCGameInvariant (CFIStruct.toTwoSorted G g) (CFIStruct.toTwoSorted G h) K where
  card_eq := cfiStruct_card_eq g h
  relSet {k} _ :=
    { p | ∃ (U : SubsetsLE (CFIStruct G g) K)
        (s : (wlFixpoint cfiLanguage (CFIStruct G g) (CFIStruct G h) K).sections U)
        (hu : ∀ i, p.1 i ∈ U.carrier),
        ∀ i, p.2 i =
          (wlFixpoint cfiLanguage (CFIStruct G g) (CFIStruct G h) K).isoVal s ⟨p.1 i, hu i⟩ }
  reindex _ _ fn _ _ h := by
    rcases h with ⟨U, s, hu, hv⟩
    exact ⟨U, s, fun i ↦ hu (fn i), fun i ↦ hv (fn i)⟩
  eq_iff {k} _ {u v} h i j := by
    rcases h with ⟨U, s, hu, hv⟩
    dsimp only at hu hv
    rw [hv i, hv j]
    constructor
    · intro heq
      congr 1
      exact Subtype.ext heq
    · intro heq
      have hinj :=
        ((wlFixpoint cfiLanguage (CFIStruct G g) (CFIStruct G h) K).isoVal s).injective heq
      exact congrArg Subtype.val hinj
  rel_iff {k} _ {u v} h r aE vN := by
    rcases h with ⟨U, s, hu, hv⟩
    dsimp only at hu hv
    let u₀ : Fin k → CFIStruct G g := u
    let v₀ : Fin k → CFIStruct G h := v
    have hlhs := cfiStruct_relMap_twoSorted g r (u₀ ∘ aE) vN
    have hrhs := cfiStruct_relMap_twoSorted h r (v₀ ∘ aE)
      (Fin.cast (congrArg (· + 1) (cfiStruct_card_eq g h)) ∘ vN)
    have hmap :=
      ((wlFixpoint cfiLanguage (CFIStruct G g) (CFIStruct G h) K).isoVal s).map_rel_iff
        (n := 2) r (fun i ↦ ⟨u₀ (aE i), hu (aE i)⟩)
    have h1 : (fun i ↦
        (wlFixpoint cfiLanguage (CFIStruct G g) (CFIStruct G h) K).isoVal s
          ⟨u₀ (aE i), hu (aE i)⟩) = (fun i ↦ v₀ (aE i)) := by
      funext i
      exact (hv (aE i)).symm
    have hmid : Structure.RelMap (L := cfiLanguage) (n := 2) r (fun i ↦ u₀ (aE i)) ↔
        Structure.RelMap (L := cfiLanguage) (n := 2) r (fun i ↦ v₀ (aE i)) := by
      simpa [u₀, v₀, h1] using hmap.symm
    exact hlhs.trans (hmid.trans hrhs.symm)
  bij_ext {k} hk {u v} h := by
    rcases h with ⟨U, s, hu, hv⟩
    dsimp only at hu hv
    let u₀ : Fin k → CFIStruct G g := u
    let v₀ : Fin k → CFIStruct G h := v
    let W := wlFixpoint cfiLanguage (CFIStruct G g) (CFIStruct G h) K
    let U₀ : SubsetsLE (CFIStruct G g) K := SubsetsLE.ofTuple u₀ (Nat.le_of_succ_le hk)
    have hU₀ : U₀ ≤ U := by
      intro x hx
      dsimp only [U₀] at hx
      rw [SubsetsLE.carrier_ofTuple] at hx
      rcases Set.mem_range.1 hx with ⟨i, rfl⟩
      exact hu i
    let s₀ : W.sections U₀ := W.restrictMap hU₀ s
    have hlt : U₀.carrier.ncard < K := by
      calc U₀.carrier.ncard
          = (Set.range u₀).ncard := by dsimp only [U₀]; rw [SubsetsLE.carrier_ofTuple]
        _ = (u₀ '' Set.univ).ncard := by rw [Set.image_univ]
        _ ≤ (Set.univ : Set (Fin k)).ncard := Set.ncard_image_le Set.finite_univ
        _ = k := by simp
        _ < K := hk
    rcases bijForth_iff.1 (wlFixpoint_bijForth U₀ (W.isoVal s₀) (W.isoVal_mem s₀)) hlt
        with ⟨f, hf⟩
    refine ⟨f, fun a ↦ ?_⟩
    rcases hf a with ⟨s', hs', hres, hfa⟩
    refine ⟨U₀.insert a hlt, ⟨s', hs'⟩, fun i ↦ ?_, fun i ↦ ?_⟩
    · refine Fin.cases (U₀.mem_insert_self a hlt) (fun j ↦ ?_) i
      exact U₀.mem_insert_of_mem a hlt (SubsetsLE.mem_ofTuple u₀ (Nat.le_of_succ_le hk) j)
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact hfa.symm
      · have hres_j := congrFun (congrArg DFunLike.coe hres)
          ⟨u₀ j, SubsetsLE.mem_ofTuple u₀ (Nat.le_of_succ_le hk) j⟩
        rw [PartialIso.restrict_apply] at hres_j
        have hs₀_j : (W.isoVal s₀) ⟨u₀ j, SubsetsLE.mem_ofTuple u₀ (Nat.le_of_succ_le hk) j⟩ =
            (W.isoVal s) ⟨u₀ j, hu j⟩ := by
          rw [Subpresheaf.isoVal_restrictMap, PartialIso.restrict_apply]
        exact (hv j).trans (hs₀_j.symm.trans hres_j.symm)

theorem fpc_realize_iff_of_kWLEquiv {V : Type w} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} [NeZero q]
    {g h : CFIEdge G → ZMod q} {K : ℕ}
    (hwl : KWLEquiv cfiLanguage K (CFIStruct G g) (CFIStruct G h))
    (φ : FiniteModelTheory.Formula cfiTypedSig .fpc [] Empty Empty)
    (hφ : (FiniteModelTheory.Formula.ofFPC (ext := .fpRk) φ).elemVarDepth ≤ K) :
    φ.Realize (CFIStruct.toTwoSorted G g) FiniteModelTheory.RelEnv.empty Empty.elim Empty.elim ↔
      φ.Realize (CFIStruct.toTwoSorted G h)
        FiniteModelTheory.RelEnv.empty Empty.elim Empty.elim := by
  let I := fpcInvariantOfKWLEquiv hwl
  have hne := kWLEquiv_iff_wlFixpoint_nonempty.1 hwl
  rcases Subpresheaf.nonempty_iff.1 hne with ⟨U, s, hs⟩
  have hrel0 : (Fin.elim0, Fin.elim0) ∈ I.relSet (Nat.zero_le K) :=
    ⟨U, ⟨s, hs⟩, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  have hiff := I.realize_iff φ (by simpa using hφ) Empty.elim hrel0
    (I.relEnvCompat_empty Fin.elim0 Fin.elim0) Empty.elim
  have h1 : (Fin.elim0 ∘ Empty.elim : Empty → (CFIStruct.toTwoSorted G g).A) = Empty.elim :=
    funext fun x ↦ Empty.elim x
  have h2 : (Fin.elim0 ∘ Empty.elim : Empty → (CFIStruct.toTwoSorted G h).A) = Empty.elim :=
    funext fun x ↦ Empty.elim x
  have h3 : (Fin.cast (congrArg (· + 1) I.card_eq) ∘ Empty.elim :
      Empty → FiniteModelTheory.NumSort (CFIStruct.toTwoSorted G h).A) = Empty.elim :=
    funext fun x ↦ Empty.elim x
  rw [h1, h2, h3] at hiff
  exact hiff

end FPCInvariance

/-- **Theorem 10 (Cai–Fürer–Immerman, FPC indistinguishability over `ℤ_2`)**: for every `FPC`
sentence `φ` over `cfiTypedSig`, taking `K` to be its element-variable depth, `CFI_2(K_{2K+4}, 0)`
and `CFI_2(K_{2K+4}, Pi.single e₀ 1)` cannot be distinguished by `φ`. -/
theorem cfiStruct_fpc_equiv_two
    (φ : PaperLib.FiniteModelTheory.Formula cfiTypedSig .fpc [] Empty Empty) :
    let K := (PaperLib.FiniteModelTheory.Formula.ofFPC (ext := .fpRk) φ).elemVarDepth
    let G : SimpleGraph (Fin (2 * K + 4)) := ⊤
    let e₀ : CFIEdge G :=
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp, by simp [G, SimpleGraph.top_adj]⟩
    φ.Realize (CFIStruct.toTwoSorted G (fun _ ↦ (0 : ZMod 2)))
      PaperLib.FiniteModelTheory.RelEnv.empty Empty.elim Empty.elim ↔
      φ.Realize (CFIStruct.toTwoSorted G (Pi.single e₀ (1 : ZMod 2)))
        PaperLib.FiniteModelTheory.RelEnv.empty Empty.elim Empty.elim := by
  intro K G e₀
  exact fpc_realize_iff_of_kWLEquiv (cfiStruct_kWLEquiv_complete K e₀) φ le_rfl

/-- **Theorem 10 & Separation over `ℤ_2`**: for every `FPC` sentence `φ` over `cfiTypedSig`,
there exist a connected ordered graph `G` and labelings `g, h : CFIEdge G → ZMod 2` such that
`HasCFIProperty g`, `¬ HasCFIProperty h`, `φ` agrees on `CFI_2(G, g)` and `CFI_2(G, h)`, yet
cohomological `2`-WL separates them (`¬ (CFI_2(G, g) ≡_2^ℤ CFI_2(G, h))`). -/
theorem exists_cfiStruct_fpc_equiv_not_cohomKWLEquiv
    (φ : PaperLib.FiniteModelTheory.Formula cfiTypedSig .fpc [] Empty Empty) :
    ∃ (V : Type) (_ : Fintype V) (_ : LinearOrder V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (g h : CFIEdge G → ZMod 2),
      G.Connected ∧
      HasCFIProperty g ∧ ¬ HasCFIProperty h ∧
      (φ.Realize (CFIStruct.toTwoSorted G g)
        PaperLib.FiniteModelTheory.RelEnv.empty Empty.elim Empty.elim ↔
       φ.Realize (CFIStruct.toTwoSorted G h)
        PaperLib.FiniteModelTheory.RelEnv.empty Empty.elim Empty.elim) ∧
      ¬ CohomKWLEquiv cfiLanguage 2 (CFIStruct G g) (CFIStruct G h) ∧
      ¬ Nonempty (CFIStruct G g ≃[cfiLanguage] CFIStruct G h) := by
  classical
  let K := (PaperLib.FiniteModelTheory.Formula.ofFPC (ext := .fpRk) φ).elemVarDepth
  let m := 2 * K + 4
  let G : SimpleGraph (Fin m) := ⊤
  let e₀ : CFIEdge G :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp, by simp [G, SimpleGraph.top_adj]⟩
  let g : CFIEdge G → ZMod 2 := fun _ ↦ 0
  let h : CFIEdge G → ZMod 2 := Pi.single e₀ 1
  have hconn : G.Connected := completeGraph_connected m (by omega)
  have hg : HasCFIProperty g := by rw [hasCFIProperty_iff]; exact Finset.sum_const_zero
  have hsum_h : (∑ e : CFIEdge G, h e) = 1 := by
    dsimp only [h]
    rw [Finset.sum_eq_single e₀]
    · exact Pi.single_eq_same e₀ 1
    · intro e _ hne; exact Pi.single_eq_of_ne hne 1
    · intro hnot; exact (hnot (Finset.mem_univ e₀)).elim
  have hh : ¬ HasCFIProperty h := by
    rw [hasCFIProperty_iff, hsum_h]
    decide
  have hfpc :
      φ.Realize (CFIStruct.toTwoSorted G g)
        PaperLib.FiniteModelTheory.RelEnv.empty Empty.elim Empty.elim ↔
      φ.Realize (CFIStruct.toTwoSorted G h)
        PaperLib.FiniteModelTheory.RelEnv.empty Empty.elim Empty.elim :=
    cfiStruct_fpc_equiv_two φ
  have hnot_iso : ¬ Nonempty (CFIStruct G g ≃[cfiLanguage] CFIStruct G h) := by
    rw [nonempty_equiv_cfiStruct_iff_sum_eq hconn g h]
    intro heq
    have h01 : (0 : ZMod 2) = 1 := (hasCFIProperty_iff.1 hg).symm.trans (heq.trans hsum_h)
    exact absurd h01 (by decide)
  have hnot_cohom : ¬ CohomKWLEquiv cfiLanguage 2 (CFIStruct G g) (CFIStruct G h) := by
    rw [cohomKWLEquiv_cfiStruct_iff_iso le_rfl g h]
    exact hnot_iso
  exact ⟨Fin m, inferInstance, inferInstance, G, inferInstance, g, h,
    hconn, hg, hh, hfpc, hnot_cohom, hnot_iso⟩

/-- **Theorem 10 (Cai–Fürer–Immerman)**: no `FPC` sentence over `cfiTypedSig` defines
`HasCFIProperty` on `ℤ_2`-CFI structures over connected ordered graphs. -/
theorem cfiProperty_not_fpc_definable :
    ¬ ∃ φ : PaperLib.FiniteModelTheory.Formula cfiTypedSig .fpc [] Empty Empty,
      ∀ (V : Type) [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → ∀ g : CFIEdge G → ZMod 2,
          HasCFIProperty g ↔
            φ.Realize (CFIStruct.toTwoSorted G g)
              PaperLib.FiniteModelTheory.RelEnv.empty Empty.elim Empty.elim := by
  rintro ⟨φ, hφ⟩
  rcases exists_cfiStruct_fpc_equiv_not_cohomKWLEquiv φ with
    ⟨V, _, _, G, _, g, h, hconn, hg, hh, hiff, _⟩
  exact hh ((hφ V G hconn h).2 (hiff.1 ((hφ V G hconn g).1 hg)))


attribute [nolint defsWithUnderscore] CFIStruct.toTwoSorted cfiTypedSig

end Papers.lipics_mfcs_2022_75
