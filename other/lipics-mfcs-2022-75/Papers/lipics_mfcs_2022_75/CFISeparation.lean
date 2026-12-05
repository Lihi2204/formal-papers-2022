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
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Strict Separation of `≡_2^ℤ` from `≡_k` and `C^k` on CFI Structures (Section 5.2)

Companion separation and non-vacuity module to `Papers.«lipics-mfcs-2022-75».CFI` for Section 5.2
of Adam Ó Conghaile, *Cohomology in Constraint Satisfaction and Structure Isomorphism*
(LIPIcs MFCS 2022, Article 75, `doi:10.4230/LIPIcs.MFCS.2022.75`).

## Main results

* `Papers.«lipics-mfcs-2022-75».cfiStruct_kWLEquiv_complete`: on `K_{2k+4}` over any `ZMod q`
  (`q ≥ 1`), `CFI_q(K_{2k+4}, 0) ≡_k CFI_q(K_{2k+4}, Pi.single e₀ 1)`.
* `Papers.«lipics-mfcs-2022-75».exists_cfiStruct_kWLEquiv_not_cohomKWLEquiv`: for every `k : ℕ`
  and `q ≥ 2`, strict separation of cohomological `2`-WL (`≡_2^ℤ`) from `k`-WL (`≡_k`) and all
  `C^k` counting sentences (`Cslib.Logic.FO.FiniteVariable.CountingFormula`).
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

end Papers.lipics_mfcs_2022_75
