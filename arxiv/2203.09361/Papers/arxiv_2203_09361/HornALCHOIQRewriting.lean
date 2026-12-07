module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Jörg Hoffmann, Alisa
   Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz, "Expressivity of Planning with
   Horn Description Logic Ontologies (Technical Report)", arXiv:2203.09361,
   https://arxiv.org/abs/2203.09361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09361.HornALCHOIQRewritingS3
public import Papers.arxiv_2203_09361.HornALCHOIQRewritingBitSize
public import Papers.arxiv_2203_09361.HornALCHOIQCompleteAPI
public import Papers.arxiv_2203_09361.GenericCompilation

/-!
# Theorem 2 (Horn-ALCHOIQ Datalog¬-Rewritability) and Combined Compilation

This module establishes **Theorem 2** (`hornALCHOIQ_ucq_poly_datalogNeg_rewritable`),
and combines Theorem 1 and Theorem 2 to yield exact-plan-size compilation for
Horn-$\mathcal{ALCHOIQ}$ eKABs (`hornALCHOIQEKABDomainRewriting`).
-/

namespace Papers.arxiv_2203_09361

public section

open Turing.MultiTapeTM

/-! ### Theorem 2: Polynomial-Size Datalog¬-Rewriting for Horn-ALCHOIQ UCQs -/

/-- Explicit stratified Datalog¬ rewriting for a normal-form Horn-$\mathcal{ALCHOIQ}$ TBox `T`
and UCQ `uq` (`thm:alchoiq-rewriting`). -/
noncomputable def hornALCHOIQRewriting (T : HornALCHOIQTBox) (hwf : T.WellFormed)
    (uq : UCQ) (freeVars : List ℕ) (sigList : List PredSym)
    (hqSig : uq.OverTBox T)
    (hqFree : ∀ cq ∈ uq, ∀ v, Term.var v ∈ cq.terms → v ∉ cq.exVars → v ∈ freeVars) :
    DatalogNegRewriting sigList.toFinset T.toTBox uq freeVars where
  prog := hornALCHOIQProg T uq freeVars sigList
  strat := hornALCHOIQStrat T uq freeVars sigList
  ansPred := pAns (rewFreshId T sigList) freeVars.length
  arity_eq := rfl
  correct := by
    intro s θ hsig hθ
    let O_dom := s.adom ∪ (hornALCHOIQProg T uq freeVars sigList).consts
    have hO_sub : s.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts) ⊆ O_dom :=
      Finset.union_subset Finset.subset_union_left
        ((hornALCHOIQProg_consts_superset T uq freeVars sigList).trans
          Finset.subset_union_right)
    let O := s.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts)
    have hneO : O.Nonempty := ⟨0, Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (by decide)))⟩
    have hTO : T.nominals ⊆ O := fun x hx => Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have hqO : uq.consts ⊆ O := fun x hx => Finset.mem_union_right _ (Finset.mem_union_right _ hx)
    have hθO : ∀ cq ∈ uq, ∀ v, Term.var v ∈ cq.terms → v ∉ cq.exVars → θ v ∈ O :=
      fun cq hcq v hv hnex => Finset.mem_union_left _ (hθ v (hqFree cq hcq v hv hnex))
    rw [entailsUCQ_iff_ucqMatchCO T hwf s O θ uq hneO Finset.subset_union_left hTO hqO hqSig hθO]
    exact (evalStrata_4_pAns_iff T hwf uq freeVars sigList s hsig hqSig hqFree O_dom θ
      hO_sub hθ).symm

/-- Bit-length-bounded stratified Datalog¬ rewriting program for Horn-$\mathcal{ALCHOIQ}$,
replacing `sigList`-dependent arity seeding rules with `extraSeedRules`. -/
@[expose]
noncomputable def hornALCHOIQProgFast (T : HornALCHOIQTBox) (uq : UCQ) (freeVars : List ℕ)
    (sigList : List PredSym) : DatalogProgram :=
  hornALCHOIQProg T uq freeVars [⟨sigMaxId sigList, 0⟩] ++
    extraSeedRules T (rewFreshId T sigList)

theorem hornALCHOIQProgFast_def (T : HornALCHOIQTBox) (uq : UCQ) (freeVars : List ℕ)
    (sigList : List PredSym) :
    hornALCHOIQProgFast T uq freeVars sigList =
      hornALCHOIQProg T uq freeVars [⟨sigMaxId sigList, 0⟩] ++
        extraSeedRules T (rewFreshId T sigList) := rfl

/-- 5-stratum stratification of `hornALCHOIQProgFast`. -/
@[expose]
def hornALCHOIQStratFast (T : HornALCHOIQTBox) (uq : UCQ) (freeVars : List ℕ)
    (sigList : List PredSym) : Stratification (hornALCHOIQProgFast T uq freeVars sigList) where
  numStrata := 5
  stratum := hornALCHOIQStratumFun (rewFreshId T sigList)
  head_lt r hr := by
    simp only [hornALCHOIQProgFast, List.mem_append] at hr
    rcases hr with hr | hr
    · have hlt := (hornALCHOIQStrat T uq freeVars [⟨sigMaxId sigList, 0⟩]).head_lt r hr
      rwa [hornALCHOIQStrat_stratum, rewFreshId_sigMax] at hlt
    · simp only [extraSeedRules_def, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;>
        simp [pActive_def, pNamed_def, hornALCHOIQStratumFun_rewPred, catStratum_def]
  pos_le r hr l hl hpos := by
    simp only [hornALCHOIQProgFast, List.mem_append] at hr
    rcases hr with hr | hr
    · have hle := (hornALCHOIQStrat T uq freeVars [⟨sigMaxId sigList, 0⟩]).pos_le r hr l hl hpos
      rwa [hornALCHOIQStrat_stratum, rewFreshId_sigMax] at hle
    · simp only [extraSeedRules_def, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> cases hl
  neg_lt r hr l hl hneg := by
    simp only [hornALCHOIQProgFast, List.mem_append] at hr
    rcases hr with hr | hr
    · have hlt := (hornALCHOIQStrat T uq freeVars [⟨sigMaxId sigList, 0⟩]).neg_lt r hr l hl hneg
      rwa [hornALCHOIQStrat_stratum, rewFreshId_sigMax] at hlt
    · simp only [extraSeedRules_def, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> cases hl

private def hornALCHOIQCoreRule (T : HornALCHOIQTBox) (uq : UCQ) (freeVars : List ℕ)
    (f : ℕ) (r : DatalogRule) : Prop :=
  let m := T.concepts.length
  let k := T.roles.length
  let constList : List ℕ := [0, 1, 2] ++ T.nominals.toList ++ uq.consts.toList
  r ∈ primHelperRules f m k ∨
  r ∈ (constList.flatMap fun c =>
    [⟨⟨pActive f m, indVec (.const c) m⟩, []⟩,
     ⟨⟨pNamed f m, indVec (.const c) m⟩, []⟩]) ∨
  r ∈ satCoreRules T f ∨
  r ∈ satAxiomRules T f ∨
  r ∈ stratum1Rules T f ∨
  r ∈ ((List.finRange uq.length).flatMap fun qIdx =>
    cqFiltRules T f qIdx.val (uq.get qIdx)) ∨
  r ∈ ansRules T uq freeVars f

private theorem mem_hornALCHOIQProg_iff (T : HornALCHOIQTBox) (uq : UCQ)
    (freeVars : List ℕ) (sList : List PredSym) (r : DatalogRule) :
    r ∈ hornALCHOIQProg T uq freeVars sList ↔
      hornALCHOIQCoreRule T uq freeVars (rewFreshId T sList) r ∨
      ∃ p ∈ sList, ∃ pos < p.arity,
        r = ⟨⟨pActive (rewFreshId T sList) T.concepts.length,
              indVec (.var pos) T.concepts.length⟩, [posLit p (vBlock 0 p.arity)]⟩ ∨
        r = ⟨⟨pNamed (rewFreshId T sList) T.concepts.length,
              indVec (.var pos) T.concepts.length⟩, [posLit p (vBlock 0 p.arity)]⟩ := by
  rw [hornALCHOIQProg_def]
  simp only [hornALCHOIQCoreRule, indSeedRules_def, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro hr
    rcases hr with ((((((h1 | (h2 | ⟨p, hp, pos, hpos, h3⟩)) | h4) | h5) | h6) | h7) | h8)
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (Or.inl h2))
    · exact Or.inr ⟨p, hp, pos, hpos, h3⟩
    · exact Or.inl (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h5))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h8))))))
  · intro hr
    rcases hr with (h1 | h2 | h4 | h5 | h6 | h7 | h8) | ⟨p, hp, pos, hpos, h3⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h2))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h4))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h5)))
    · exact Or.inl (Or.inl (Or.inr h6))
    · exact Or.inl (Or.inr h7)
    · exact Or.inr h8
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨p, hp, pos, hpos, h3⟩))))))

private theorem hornALCHOIQCoreRule_preds {T : HornALCHOIQTBox} {uq : UCQ}
    {freeVars : List ℕ} {f : ℕ} {r : DatalogRule}
    (hr : hornALCHOIQCoreRule T uq freeVars f r) :
    f ≤ r.head.pred.id ∧
    ∀ l ∈ r.body,
      f ≤ l.atom.pred.id ∨
      (hornALCHOIQStratumFun f r.head.pred = 0 ∧
        (l.atom.pred.arity = 1 ∨ l.atom.pred.arity = 2) ∧ l.pos = true) := by
  rcases hr with hr | hr | hr | hr | hr | hr | hr
  · -- primHelperRules
    simp only [primHelperRules_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hr
    rcases hr with (((rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
      (rfl | ⟨_, _, rfl⟩)
    all_goals refine ⟨rewPred_id_ge _ _ _ _, fun l hl => ?_⟩
    all_goals try cases hl
    · rw [bitGuards_def, List.mem_map] at hl; obtain ⟨_, _, rfl⟩ := hl
      exact Or.inl (rewPred_id_ge _ _ _ _)
    · simp only [List.mem_append, bitGuards_def, List.mem_map] at hl
      rcases hl with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
        exact Or.inl (rewPred_id_ge _ _ _ _)
  · -- constRules
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hr
    obtain ⟨_, _, rfl | rfl⟩ := hr <;> exact ⟨rewPred_id_ge _ _ _ _, fun _ hl => by cases hl⟩
  · -- satCoreRules
    simp only [satCoreRules_def, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with ((((((((((⟨ic, _, rfl⟩ | ⟨jr, _, rfl⟩) | ⟨jr, _, rfl⟩) | ⟨jr, _, rfl⟩) |
      (rfl | rfl)) | ⟨jr, _, ic, _, rfl⟩) | (rfl | rfl | rfl)) | ⟨ic, _, rfl⟩) |
      ⟨jr, _, rfl⟩) | ⟨jr, _, rfl⟩) | (rfl | rfl))
    · refine ⟨rewPred_id_ge _ _ _ _, fun l hl => ?_⟩
      simp only [List.mem_singleton] at hl; subst hl
      exact Or.inr ⟨by simp [pConcept_def, hornALCHOIQStratumFun_rewPred, catStratum_def],
        Or.inl rfl, rfl⟩
    · refine ⟨rewPred_id_ge _ _ _ _, fun l hl => ?_⟩
      simp only [List.mem_singleton] at hl; subst hl
      exact Or.inr ⟨by simp [pRole_def, hornALCHOIQStratumFun_rewPred, catStratum_def],
        Or.inr rfl, rfl⟩
    all_goals refine ⟨rewPred_id_ge _ _ _ _, fun l hl => ?_⟩
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    all_goals rcases hl with rfl | rfl <;> exact Or.inl (rewPred_id_ge _ _ _ _)
  · -- satAxiomRules
    simp only [satAxiomRules_def, List.mem_flatMap] at hr
    obtain ⟨ax, _, hr⟩ := hr
    cases ax with
    | conj lhs rhs =>
      cases rhs with
      | some d =>
        dsimp only at hr; split at hr
        · simp at hr
        · simp only [List.mem_singleton] at hr; subst hr
          refine ⟨rewPred_id_ge _ _ _ _, fun l hl => ?_⟩
          simp only [List.mem_cons, List.mem_filterMap, Option.map_eq_some_iff] at hl
          rcases hl with rfl | ⟨_, _, _, _, rfl⟩ <;> exact Or.inl (rewPred_id_ge _ _ _ _)
      | none =>
        simp only [List.mem_singleton] at hr; subst hr
        refine ⟨rewPred_id_ge _ _ _ _, fun l hl => ?_⟩
        simp only [List.mem_cons, List.mem_filterMap, Option.map_eq_some_iff] at hl
        rcases hl with rfl | ⟨_, _, _, _, rfl⟩ <;> exact Or.inl (rewPred_id_ge _ _ _ _)
    | exR c r0 d =>
      dsimp only at hr; split at hr
      · simp only [List.mem_singleton] at hr; subst hr
        refine ⟨rewPred_id_ge _ _ _ _, fun l hl => ?_⟩
        simp only [List.mem_singleton] at hl; subst hl; exact Or.inl (rewPred_id_ge _ _ _ _)
      · simp at hr
    | exL r0 c d =>
      dsimp only at hr; split at hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> refine ⟨rewPred_id_ge _ _ _ _, fun l hl => ?_⟩ <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
          (rcases hl with rfl | rfl <;> exact Or.inl (rewPred_id_ge _ _ _ _))
      · simp at hr
    | func c r0 d =>
      dsimp only at hr; split at hr
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map] at hr
        rcases hr with ((((rfl | rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) |
          ⟨_, _, rfl⟩)
        all_goals refine ⟨rewPred_id_ge _ _ _ _, fun l hl => ?_⟩
        all_goals simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          maxLits_def, List.mem_map] at hl
        · rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl (rewPred_id_ge _ _ _ _)
        · rcases hl with ((rfl | rfl | rfl | rfl | rfl) | ⟨⟨⟨_, _⟩, _⟩, _, rfl⟩) |
            ⟨⟨⟨_, _⟩, _⟩, _, rfl⟩ <;> exact Or.inl (rewPred_id_ge _ _ _ _)
        · rcases hl with (rfl | rfl | rfl | rfl | rfl) | ⟨⟨⟨_, _⟩, _⟩, _, rfl⟩ <;>
            exact Or.inl (rewPred_id_ge _ _ _ _)
        · rcases hl with rfl | rfl | rfl | rfl <;> exact Or.inl (rewPred_id_ge _ _ _ _)
        · rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl (rewPred_id_ge _ _ _ _)
        · rcases hl with rfl | rfl | rfl | rfl | rfl <;> exact Or.inl (rewPred_id_ge _ _ _ _)
        · rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl (rewPred_id_ge _ _ _ _)
        · rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl (rewPred_id_ge _ _ _ _)
      · simp at hr
    | nomR c a =>
      dsimp only at hr; split at hr
      · simp at hr
      · simp only [List.mem_singleton] at hr; subst hr
        refine ⟨rewPred_id_ge _ _ _ _, fun l hl => ?_⟩
        simp only [List.mem_singleton] at hl; subst hl; exact Or.inl (rewPred_id_ge _ _ _ _)
    | roleSub _ _ => simp at hr
    | nomL a c =>
      dsimp only at hr; split at hr
      · simp at hr
      · simp only [List.mem_singleton] at hr; subst hr
        exact ⟨rewPred_id_ge _ _ _ _, fun _ hl => by cases hl⟩
  · -- stratum1Rules
    simp only [stratum1Rules_def, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_map] at hr
    rcases hr with (((((⟨jr, _, (rfl | rfl | rfl) | ⟨r0, _, rfl | rfl | rfl | rfl⟩⟩ | rfl) |
      ⟨r0, _, rfl⟩) | ⟨ic, _, rfl | ⟨r0, _, rfl⟩⟩) | ⟨jr, _, rfl | rfl⟩) | (rfl | rfl))
    all_goals refine ⟨rewPred_id_ge _ _ _ _, fun l hl => ?_⟩
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    all_goals rcases hl with rfl | rfl | rfl | rfl | rfl <;> exact Or.inl (rewPred_id_ge _ _ _ _)
  · -- cqFiltRules
    simp only [List.mem_flatMap] at hr
    obtain ⟨qIdx, _, hr⟩ := hr
    simp only [cqFiltRules_def, List.mem_append, List.mem_singleton, List.mem_flatMap,
      List.mem_map] at hr
    rcases hr with (((((((((((((rfl | ⟨a, _, hax⟩) | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) |
      ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) |
      ⟨_, _, _, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) |
      ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) |
      ⟨_, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, _, _, rfl⟩)
    · refine ⟨rewPred_id_ge _ _ _ _, fun l hl => ?_⟩
      simp only [List.mem_append, List.mem_map, List.mem_filterMap] at hl
      rcases hl with ⟨_, _, rfl⟩ | ⟨a, _, ha⟩
      · exact Or.inl (rewPred_id_ge _ _ _ _)
      · cases a with
        | top _ => cases ha
        | bot _ => cases ha; exact Or.inl (rewPred_id_ge _ _ _ _)
        | concept c t =>
          dsimp only at ha
          cases h1 : (uq.get qIdx).terms.finIdxOf? t <;> cases h2 : T.cIdx c <;>
            simp only [h1, h2] at ha <;> cases ha
          exact Or.inl (rewPred_id_ge _ _ _ _)
        | role r0 t₁ t₂ =>
          dsimp only at ha
          cases h1 : (uq.get qIdx).terms.finIdxOf? t₁ <;>
            cases h2 : (uq.get qIdx).terms.finIdxOf? t₂ <;> cases h3 : T.rIdx r0 <;>
            simp only [h1, h2, h3] at ha <;> cases ha
          exact Or.inl (rewPred_id_ge _ _ _ _)
    · cases a with
      | top _ | bot _ | concept _ _ => simp at hax
      | role r0 t₁ t₂ =>
        dsimp only at hax; split at hax
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hax
          rcases hax with rfl | rfl <;> refine ⟨rewPred_id_ge _ _ _ _, fun l hl => ?_⟩ <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
            (rcases hl with rfl | rfl | rfl <;> exact Or.inl (rewPred_id_ge _ _ _ _))
        · simp at hax
    all_goals refine ⟨rewPred_id_ge _ _ _ _, fun l hl => ?_⟩
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    all_goals rcases hl with rfl | rfl | rfl | rfl | rfl <;> exact Or.inl (rewPred_id_ge _ _ _ _)
  · -- ansRules
    simp only [ansRules_def, List.mem_cons, List.mem_map] at hr
    rcases hr with rfl | ⟨_, _, rfl⟩
    · refine ⟨rewPred_id_ge _ _ _ _, fun l hl => ?_⟩
      simp only [List.mem_cons, List.mem_map] at hl
      rcases hl with rfl | ⟨_, _, rfl⟩ <;> exact Or.inl (rewPred_id_ge _ _ _ _)
    · refine ⟨rewPred_id_ge _ _ _ _, fun l hl => ?_⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hl
      rcases hl with (rfl | rfl) | ⟨_, _, rfl⟩ <;> exact Or.inl (rewPred_id_ge _ _ _ _)

private theorem arity3_not_mem_tbox_preds (T : HornALCHOIQTBox) :
    ⟨0, 3⟩ ∉ T.toTBox.preds := by
  have hmem : ∀ {p : PredSym} {φs : List FOFormula},
      p ∈ φs.foldr (fun φ acc => φ.preds ∪ acc) ∅ ↔ ∃ φ ∈ φs, p ∈ φ.preds := by
    intro p φs
    induction φs with
    | nil => simp
    | cons hd tl ih => simp [Finset.mem_union, ih]
  intro h
  simp only [HornALCHOIQTBox.toTBox_def, TBox.preds_def, hmem, List.mem_append, List.mem_map] at h
  obtain ⟨φ, (⟨ax, _, rfl⟩ | ⟨r, _, rfl⟩), hφ⟩ := h
  · cases ax with
    | conj lhs rhs =>
      have hbig : ∀ l : List ℕ, ⟨0, 3⟩ ∉ (FOFormula.bigAnd
          (l.map fun c => FOFormula.atom ⟨conceptPred c, [.var 0]⟩)).preds := by
        intro l
        induction l with
        | nil => simp [FOFormula.bigAnd_def, FOFormula.preds_eq1]
        | cons c tl ih =>
          simp only [List.map_cons, FOFormula.bigAnd_def, List.foldr_cons, FOFormula.preds_eq6,
            FOFormula.preds_eq3, Finset.mem_union, Finset.mem_singleton, not_or]
          exact ⟨by intro heq; simp [conceptPred_def] at heq, ih⟩
      cases rhs with
      | none =>
        simp only [HornALCHOIQAxiom.toFO_eq2, FOFormula.imp_def, FOFormula.preds_eq9,
          FOFormula.preds_eq7, FOFormula.preds_eq5, FOFormula.preds_eq2,
          Finset.mem_union, Finset.notMem_empty, or_false] at hφ
        exact hbig lhs hφ
      | some d =>
        simp only [HornALCHOIQAxiom.toFO_eq1, FOFormula.imp_def, FOFormula.preds_eq9,
          FOFormula.preds_eq7, FOFormula.preds_eq5, FOFormula.preds_eq3,
          Finset.mem_union, Finset.mem_singleton] at hφ
        rcases hφ with h1 | h2
        · exact hbig lhs h1
        · simp [conceptPred_def] at h2
    | exR c r0 d =>
      simp only [HornALCHOIQAxiom.toFO_eq3, FOFormula.imp_def, FOFormula.preds_eq9,
        FOFormula.preds_eq8, FOFormula.preds_eq7, FOFormula.preds_eq6, FOFormula.preds_eq5,
        FOFormula.preds_eq3, Finset.mem_union, Finset.mem_singleton] at hφ
      rcases hφ with h1 | h1 | h1 <;> simp [conceptPred_def, rolePred_def] at h1
    | exL r0 c d =>
      simp only [HornALCHOIQAxiom.toFO_eq4, FOFormula.imp_def, FOFormula.preds_eq9,
        FOFormula.preds_eq7, FOFormula.preds_eq6, FOFormula.preds_eq5, FOFormula.preds_eq3,
        Finset.mem_union, Finset.mem_singleton] at hφ
      rcases hφ with (h1 | h1) | h1 <;> simp [conceptPred_def, rolePred_def] at h1
    | func c r0 d =>
      simp only [HornALCHOIQAxiom.toFO_eq5, FOFormula.imp_def, FOFormula.preds_eq9,
        FOFormula.preds_eq7, FOFormula.preds_eq6, FOFormula.preds_eq5, FOFormula.preds_eq4,
        FOFormula.preds_eq3, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty,
        or_false] at hφ
      rcases hφ with h1 | h1 | h1 | h1 | h1 <;> simp [conceptPred_def, rolePred_def] at h1
    | nomR c a =>
      simp only [HornALCHOIQAxiom.toFO_eq6, FOFormula.imp_def, FOFormula.preds_eq9,
        FOFormula.preds_eq7, FOFormula.preds_eq5, FOFormula.preds_eq4, FOFormula.preds_eq3,
        Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false] at hφ
      simp [conceptPred_def] at hφ
    | roleSub r0 s0 =>
      simp only [HornALCHOIQAxiom.toFO_eq7, FOFormula.imp_def, FOFormula.preds_eq9,
        FOFormula.preds_eq7, FOFormula.preds_eq5, FOFormula.preds_eq3,
        Finset.mem_union, Finset.mem_singleton] at hφ
      rcases hφ with h1 | h1 <;> simp [rolePred_def] at h1
    | nomL a c =>
      simp only [HornALCHOIQAxiom.toFO_eq8, FOFormula.preds_eq3, Finset.mem_singleton] at hφ
      simp [conceptPred_def] at hφ
  · simp only [invRoleFO_def, FOFormula.imp_def, FOFormula.preds_eq9, FOFormula.preds_eq7,
      FOFormula.preds_eq5, FOFormula.preds_eq3, Finset.mem_union, Finset.mem_singleton] at hφ
    rcases hφ with h1 | h1 <;> simp [rolePred_def] at h1

private theorem arity3_not_mem_ucq_preds (uq : UCQ) : ⟨0, 3⟩ ∉ uq.preds := by
  intro h
  rw [UCQ.preds_def] at h
  have h1 : ∀ {qs : List CQ} {p : PredSym},
      p ∈ qs.foldr (fun cq acc => cq.preds ∪ acc) ∅ → ∃ cq ∈ qs, p ∈ cq.preds := by
    intro qs p hp
    induction qs with
    | nil => simp at hp
    | cons hd tl ih =>
      simp only [List.foldr_cons, Finset.mem_union] at hp
      rcases hp with hhd | htl
      · exact ⟨hd, List.mem_cons_self, hhd⟩
      · obtain ⟨cq, hcq, hcqp⟩ := ih htl; exact ⟨cq, List.mem_cons_of_mem _ hcq, hcqp⟩
  obtain ⟨cq, _, hcq⟩ := h1 h
  rw [CQ.preds_def] at hcq
  have h2 : ∀ {as : List CQAtom} {p : PredSym},
      p ∈ as.foldr (fun a acc => a.preds ∪ acc) ∅ → ∃ a ∈ as, p ∈ a.preds := by
    intro as p hp
    induction as with
    | nil => simp at hp
    | cons hd tl ih =>
      simp only [List.foldr_cons, Finset.mem_union] at hp
      rcases hp with hhd | htl
      · exact ⟨hd, List.mem_cons_self, hhd⟩
      · obtain ⟨a, ha, hap⟩ := ih htl; exact ⟨a, List.mem_cons_of_mem _ ha, hap⟩
  obtain ⟨a, _, ha⟩ := h2 hcq
  cases a <;> simp [CQAtom.preds_eq1, CQAtom.preds_eq2, CQAtom.preds_eq3, CQAtom.preds_eq4,
    conceptPred_def, rolePred_def] at ha

private theorem evalStrata_pAns_fast_iff (T : HornALCHOIQTBox) (hwf : T.WellFormed)
    (uq : UCQ) (freeVars : List ℕ) (sigList : List PredSym) (s : State)
    (hsig : StateOverSig s sigList.toFinset) (hqSig : uq.OverTBox T)
    (hqFree : ∀ cq ∈ uq, ∀ v, Term.var v ∈ cq.terms → v ∉ cq.exVars → v ∈ freeVars)
    (θ : ℕ → ℕ) (hθ : ∀ v ∈ freeVars, θ v ∈ s.adom) :
    let R := hornALCHOIQProgFast T uq freeVars sigList
    let strat := hornALCHOIQStratFast T uq freeVars sigList
    ⟨pAns (rewFreshId T sigList) freeVars.length, freeVars.map θ⟩ ∈ R.herbrandModel strat s ↔
    EntailsUCQ s T.toTBox θ uq := by
  intro R strat
  set f := rewFreshId T sigList
  set m := T.concepts.length
  set O_dom := s.adom ∪ R.consts
  let sig_ext : List PredSym := ⟨0, 3⟩ :: sigList
  let R_ext := hornALCHOIQProg T uq freeVars sig_ext
  let strat_ext := hornALCHOIQStrat T uq freeVars sig_ext
  let extra : State := O_dom.toList.map (fun x => ⟨⟨0, 3⟩, [x, x, x]⟩)
  let s_ext : State := s ++ extra
  have hf_max : rewFreshId T [⟨sigMaxId sigList, 0⟩] = f := rewFreshId_sigMax T sigList
  have hf_ext : rewFreshId T sig_ext = f := by simp [sig_ext, rewFreshId_def, f]
  have hsig_ext : StateOverSig s_ext sig_ext.toFinset := by
    intro a ha
    simp only [s_ext, extra, List.mem_append, List.mem_map, Finset.mem_toList] at ha
    rcases ha with ha | ⟨x, _, rfl⟩
    · refine ⟨?_, (hsig a ha).2⟩
      simp only [sig_ext, List.toFinset_cons, Finset.mem_insert]
      exact Or.inr (hsig a ha).1
    · refine ⟨?_, rfl⟩
      simp [sig_ext]
  have hlt_f_of_mem_sig : ∀ {p : PredSym}, p ∈ sigList → p.id < f := by
    have hle_fn : ∀ {p : PredSym} (l : List PredSym),
        p ∈ l → p.id ≤ l.foldr (fun q acc => max q.id acc) 0 := by
      intro p l hp
      induction l with
      | nil => cases hp
      | cons hd tl ih =>
        rcases List.mem_cons.mp hp with rfl | htl
        · exact le_max_left _ _
        · exact (ih htl).trans (le_max_right _ _)
    intro p hp
    have hle := hle_fn sigList hp
    dsimp only [f, rewFreshId_def]; omega
  have hlt_f_zero : 0 < f := by dsimp only [f, rewFreshId_def]; omega
  let str := hornALCHOIQStratumFun f
  have hstr_fast : strat.stratum = str := rfl
  have hstr_ext : strat_ext.stratum = str := by
    rw [hornALCHOIQStrat_stratum, hf_ext]
  have hr_fast_core : ∀ {r : DatalogRule}, r ∈ R →
      hornALCHOIQCoreRule T uq freeVars f r ∨ r ∈ extraSeedRules T f := by
    intro r hr
    simp only [R, hornALCHOIQProgFast, List.mem_append] at hr
    rcases hr with hr | hr
    · rw [mem_hornALCHOIQProg_iff, hf_max] at hr
      rcases hr with hc | ⟨p, hp, pos, hpos, _⟩
      · exact Or.inl hc
      · simp only [List.mem_singleton] at hp; subst hp; simp at hpos
    · exact Or.inr hr
  have hcore_to_fast : ∀ {r : DatalogRule},
      hornALCHOIQCoreRule T uq freeVars f r → r ∈ R := by
    intro r hc
    simp only [R, hornALCHOIQProgFast, List.mem_append]
    left; rw [mem_hornALCHOIQProg_iff, hf_max]; exact Or.inl hc
  have hcore_to_ext : ∀ {r : DatalogRule},
      hornALCHOIQCoreRule T uq freeVars f r → r ∈ R_ext := by
    intro r hc
    dsimp only [R_ext]
    rw [mem_hornALCHOIQProg_iff, hf_ext]; exact Or.inl hc
  have hs_ext_adom : ∀ x, x ∈ s_ext.adom → x ∈ O_dom := by
    have hex_fn : ∀ {x : ℕ} (st : State), x ∈ st.adom → ∃ a ∈ st, x ∈ a.args := by
      intro x st hx
      rw [State.adom_def] at hx
      induction st with
      | nil => simp at hx
      | cons a tl ih =>
        simp only [List.foldr_cons, Finset.mem_union, List.mem_toFinset] at hx
        rcases hx with hax | htl
        · exact ⟨a, List.mem_cons_self, hax⟩
        · obtain ⟨b, hb, hbx⟩ := ih htl; exact ⟨b, List.mem_cons_of_mem _ hb, hbx⟩
    intro x hx
    obtain ⟨a, ha, hax⟩ := hex_fn s_ext hx
    simp only [s_ext, extra, List.mem_append, List.mem_map, Finset.mem_toList] at ha
    rcases ha with hs | ⟨y, hy, rfl⟩
    · exact Finset.mem_union_left _ (mem_adom_of_mem_state hs hax)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl | rfl <;> exact hy
  have hO_sub : s.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts) ⊆ O_dom := by
    refine Finset.union_subset Finset.subset_union_left ?_
    refine (hornALCHOIQProg_consts_superset T uq freeVars [⟨sigMaxId sigList, 0⟩]).trans ?_
    refine Finset.Subset.trans ?_ Finset.subset_union_right
    intro c hc
    dsimp only [R, hornALCHOIQProgFast]
    simp only [DatalogProgram.consts_def] at hc ⊢
    generalize hornALCHOIQProg T uq freeVars [⟨sigMaxId sigList, 0⟩] = p1 at hc ⊢
    induction p1 with
    | nil => simp at hc
    | cons r tl ih =>
      simp only [List.cons_append, List.foldr_cons, Finset.mem_union] at hc ⊢
      rcases hc with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (ih h2)
  have h0O : 0 ∈ O_dom := hO_sub (Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (by decide))))
  have h0_equiv : ∀ g : GroundAtom, f ≤ g.pred.id →
      (g ∈ R.evalStrata str O_dom { a | a ∈ s } 1 ↔
       g ∈ R_ext.evalStrata str O_dom { a | a ∈ s_ext } 1) := by
    intro g hg_id
    let Mf1 := R.evalStrata str O_dom { a | a ∈ s } 1
    let Me1 := R_ext.evalStrata str O_dom { a | a ∈ s_ext } 1
    constructor
    · intro hgf
      let S1 : Set GroundAtom :=
        { a | (f ≤ a.pred.id ∧ a ∈ Me1) ∨ (a.pred.id < f ∧ a ∈ s) }
      have hsub : Mf1 ⊆ S1 := by
        change OrderHom.lfp (stratumStep R str 0 O_dom { a | a ∈ s }) ⊆ S1
        apply OrderHom.lfp_le
        rintro a (ha_s | ⟨r, hr, hstr, σ, hσO, hholds, rfl⟩)
        · exact Or.inr ⟨state_pred_id_lt hsig ha_s, ha_s⟩
        · rcases hr_fast_core hr with hcore | hex
          · have hcp := hornALCHOIQCoreRule_preds hcore
            refine Or.inl ⟨hcp.1, ?_⟩
            have hfix : stratumStep R_ext str 0 O_dom { a | a ∈ s_ext } Me1 = Me1 :=
              OrderHom.map_lfp _
            rw [← hfix]
            refine Or.inr ⟨r, hcore_to_ext hcore, hstr, σ, hσO, fun l hl => ?_, rfl⟩
            have hh := hholds l hl
            dsimp only [Literal.holdsAt_def] at hh ⊢
            rcases hcp.2 l hl with hid | ⟨_, har, hpos⟩
            · cases hp : l.pos <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at hh ⊢
              · intro hsex
                apply hh
                simp only [s_ext, extra, List.mem_append, List.mem_map, Finset.mem_toList] at hsex
                rcases hsex with hs | ⟨y, _, heq⟩
                · exact hs
                · have hpeq := congrArg (fun a : GroundAtom => a.pred.id) heq
                  dsimp only [Atom.ground_def] at hpeq
                  omega
              · rcases hh with ⟨_, hme⟩ | ⟨hlt, _⟩
                · exact hme
                · dsimp only [Atom.ground_def] at hlt; exfalso; omega
            · simp only [hpos, ↓reduceIte] at hh ⊢
              rcases hh with ⟨_, hme⟩ | ⟨_, hs⟩
              · exact hme
              · exact base_subset_evalStrata _ _ _ _ 1 (List.mem_append_left extra hs)
          · simp only [extraSeedRules_def, List.mem_cons, List.not_mem_nil, or_false] at hex
            have hfix : stratumStep R_ext str 0 O_dom { a | a ∈ s_ext } Me1 = Me1 :=
              OrderHom.map_lfp _
            have hseed_fwd : ∀ pr : PredSym, f ≤ pr.id → str pr = 0 →
                (⟨⟨pr, indVec (.var 0) T.concepts.length⟩,
                  [posLit ⟨0, 3⟩ (vBlock 0 3)]⟩ : DatalogRule) ∈ R_ext →
                r = ⟨⟨pr, indVec (.var 0) T.concepts.length⟩, []⟩ →
                r.head.ground σ ∈ S1 := by
              rintro pr hpr_ge hpr_str hr'_mem rfl
              have h0v : 0 ∈ (⟨⟨pr, indVec (.var 0) T.concepts.length⟩,
                  []⟩ : DatalogRule).vars := by
                simp [DatalogRule.vars_def, Atom.vars_def, indVec_def, Term.vars_eq1]
              have hxO : σ 0 ∈ O_dom := hσO 0 h0v
              refine Or.inl ⟨hpr_ge, ?_⟩
              rw [← hfix]
              let r' : DatalogRule :=
                ⟨⟨pr, indVec (.var 0) T.concepts.length⟩, [posLit ⟨0, 3⟩ (vBlock 0 3)]⟩
              have hr'_head : r'.head.ground (fun _ => σ 0) =
                  (⟨⟨pr, indVec (.var 0) T.concepts.length⟩,
                    []⟩ : DatalogRule).head.ground σ := by
                simp only [r', Atom.ground_def, indVec_def, List.map_append, List.map_cons,
                  List.map_nil, List.map_replicate, Term.eval_eq1, Term.eval_eq2]
              rw [← hr'_head]
              refine Or.inr ⟨r', hr'_mem, hpr_str, fun _ => σ 0, fun _ _ => hxO, fun l hl => ?_,
                rfl⟩
              simp only [r', List.mem_singleton] at hl; subst hl
              simp only [Literal.holdsAt_def, posLit_def, ↓reduceIte, Atom.ground_def]
              apply base_subset_evalStrata _ _ _ _ 1
              simp only [Set.mem_ofPred, s_ext, extra, List.mem_append, List.mem_map,
                Finset.mem_toList]
              refine Or.inr ⟨σ 0, hxO, ?_⟩
              simp [vBlock_def, List.range_succ, Term.eval_eq1]
            rcases hex with h1 | h2
            · exact hseed_fwd (pActive f T.concepts.length) (rewPred_id_ge _ _ _ _)
                (by simp [str, pActive_def, hornALCHOIQStratumFun_rewPred, catStratum_def])
                (by
                  dsimp only [R_ext]; rw [mem_hornALCHOIQProg_iff, hf_ext]; right
                  exact ⟨⟨0, 3⟩, by simp [sig_ext], 0, by decide, Or.inl rfl⟩) h1
            · exact hseed_fwd (pNamed f T.concepts.length) (rewPred_id_ge _ _ _ _)
                (by simp [str, pNamed_def, hornALCHOIQStratumFun_rewPred, catStratum_def])
                (by
                  dsimp only [R_ext]; rw [mem_hornALCHOIQProg_iff, hf_ext]; right
                  exact ⟨⟨0, 3⟩, by simp [sig_ext], 0, by decide, Or.inr rfl⟩) h2
      rcases hsub hgf with ⟨_, hme⟩ | ⟨hlt, _⟩
      · exact hme
      · exfalso; omega
    · intro hge
      let S2 : Set GroundAtom :=
        { a | (f ≤ a.pred.id ∧ a ∈ Mf1) ∨ (a.pred.id < f ∧ a ∈ s_ext) }
      have hsub : Me1 ⊆ S2 := by
        change OrderHom.lfp (stratumStep R_ext str 0 O_dom { a | a ∈ s_ext }) ⊆ S2
        apply OrderHom.lfp_le
        rintro a (ha_s | ⟨r, hr, hstr, σ, hσO, hholds, rfl⟩)
        · have hlt := state_pred_id_lt (T := T) hsig_ext ha_s
          rw [hf_ext] at hlt
          exact Or.inr ⟨hlt, ha_s⟩
        · dsimp only [R_ext] at hr
          rw [mem_hornALCHOIQProg_iff, hf_ext] at hr
          rcases hr with hcore | ⟨p, hp_sig, pos, hpos, hrule⟩
          · have hcp := hornALCHOIQCoreRule_preds hcore
            refine Or.inl ⟨hcp.1, ?_⟩
            have hfix : stratumStep R str 0 O_dom { a | a ∈ s } Mf1 = Mf1 := OrderHom.map_lfp _
            rw [← hfix]
            refine Or.inr ⟨r, hcore_to_fast hcore, hstr, σ, hσO, fun l hl => ?_, rfl⟩
            have hh := hholds l hl
            dsimp only [Literal.holdsAt_def] at hh ⊢
            rcases hcp.2 l hl with hid | ⟨_, har, hpos⟩
            · cases hp : l.pos <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at hh ⊢
              · exact fun hs => hh (List.mem_append_left extra hs)
              · rcases hh with ⟨_, hmf⟩ | ⟨hlt, _⟩
                · exact hmf
                · dsimp only [Atom.ground_def] at hlt; exfalso; omega
            · simp only [hpos, ↓reduceIte] at hh ⊢
              rcases hh with ⟨_, hmf⟩ | ⟨_, hsex⟩
              · exact hmf
              · apply base_subset_evalStrata _ _ _ _ 1
                simp only [s_ext, extra, List.mem_append, List.mem_map, Finset.mem_toList] at hsex
                rcases hsex with hs | ⟨_, _, heq⟩
                · exact hs
                · have hpar := congrArg (fun a : GroundAtom => a.pred.arity) heq
                  dsimp only [Atom.ground_def] at hpar
                  omega
          · have hp_lt : p.id < f := by
              simp only [sig_ext, List.mem_cons] at hp_sig
              rcases hp_sig with rfl | hps
              · exact hlt_f_zero
              · exact hlt_f_of_mem_sig hps
            have hbody_in : posLit p (vBlock 0 p.arity) ∈ r.body := by
              rcases hrule with rfl | rfl <;> exact List.mem_cons_self
            have hsat := hholds _ hbody_in
            simp only [Literal.holdsAt_def, posLit_def, ↓reduceIte, Atom.ground_def] at hsat
            have ha_sex : ⟨p, (vBlock 0 p.arity).map (Term.eval σ)⟩ ∈ s_ext := by
              rcases hsat with ⟨hid, _⟩ | ⟨_, hs⟩
              · exfalso; dsimp only at hid; omega
              · exact hs
            have hpos_mem : Term.var pos ∈ vBlock 0 p.arity := by
              simp only [vBlock_def, List.mem_map, List.mem_range]
              exact ⟨pos, hpos, by simp⟩
            have hσpos_adom : σ pos ∈ s_ext.adom :=
              mem_adom_of_mem_state ha_sex (List.mem_map.mpr ⟨.var pos, hpos_mem, rfl⟩)
            have hxO : σ pos ∈ O_dom := hs_ext_adom _ hσpos_adom
            have hfix : stratumStep R str 0 O_dom { a | a ∈ s } Mf1 = Mf1 := OrderHom.map_lfp _
            have hseed_bwd : ∀ pr : PredSym, f ≤ pr.id → str pr = 0 →
                (⟨⟨pr, indVec (.var 0) T.concepts.length⟩, []⟩ : DatalogRule) ∈ R →
                r = ⟨⟨pr, indVec (.var pos) T.concepts.length⟩,
                  [posLit p (vBlock 0 p.arity)]⟩ →
                r.head.ground σ ∈ S2 := by
              rintro pr hpr_ge hpr_str hr'_mem rfl
              refine Or.inl ⟨hpr_ge, ?_⟩
              rw [← hfix]
              let r' : DatalogRule := ⟨⟨pr, indVec (.var 0) T.concepts.length⟩, []⟩
              have hr'_head : r'.head.ground (fun _ => σ pos) =
                  (⟨⟨pr, indVec (.var pos) T.concepts.length⟩,
                    [posLit p (vBlock 0 p.arity)]⟩ : DatalogRule).head.ground σ := by
                simp only [r', Atom.ground_def, indVec_def, List.map_append, List.map_cons,
                  List.map_nil, List.map_replicate, Term.eval_eq1, Term.eval_eq2]
              rw [← hr'_head]
              exact Or.inr ⟨r', hr'_mem, hpr_str, fun _ => σ pos, fun _ _ => hxO,
                fun _ hl => False.elim (List.not_mem_nil hl), rfl⟩
            rcases hrule with h1 | h2
            · exact hseed_bwd (pActive f T.concepts.length) (rewPred_id_ge _ _ _ _)
                (by simp [str, pActive_def, hornALCHOIQStratumFun_rewPred, catStratum_def])
                (by simp [R, hornALCHOIQProgFast, extraSeedRules_def, f]) h1
            · exact hseed_bwd (pNamed f T.concepts.length) (rewPred_id_ge _ _ _ _)
                (by simp [str, pNamed_def, hornALCHOIQStratumFun_rewPred, catStratum_def])
                (by simp [R, hornALCHOIQProgFast, extraSeedRules_def, f]) h2
      rcases hsub hge with ⟨_, hmf⟩ | ⟨hlt, _⟩
      · exact hmf
      · exfalso; omega
  have hk_equiv : ∀ k, 1 ≤ k → ∀ g : GroundAtom, f ≤ g.pred.id →
      (g ∈ R.evalStrata str O_dom { a | a ∈ s } k ↔
       g ∈ R_ext.evalStrata str O_dom { a | a ∈ s_ext } k) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · exact h0_equiv
      have ih' := ih hk1
      intro g hg_id
      let Mfk := R.evalStrata str O_dom { a | a ∈ s } k
      let Mek := R_ext.evalStrata str O_dom { a | a ∈ s_ext } k
      let Mfk1 := R.evalStrata str O_dom { a | a ∈ s } (k + 1)
      let Mek1 := R_ext.evalStrata str O_dom { a | a ∈ s_ext } (k + 1)
      constructor
      · intro hgf
        let A : Set GroundAtom := { a | (f ≤ a.pred.id ∧ a ∈ Mek1) ∨ (a.pred.id < f ∧ a ∈ Mfk) }
        have hsub : Mfk1 ⊆ A := by
          change OrderHom.lfp (stratumStep R str k O_dom Mfk) ⊆ A
          apply OrderHom.lfp_le
          rintro a (ha_prev | ⟨r, hr, hstr, σ, hσO, hholds, rfl⟩)
          · by_cases hid : f ≤ a.pred.id
            · exact Or.inl ⟨hid, evalStrata_mono_step _ _ _ _ k ((ih' a hid).mp ha_prev)⟩
            · exact Or.inr ⟨by omega, ha_prev⟩
          · have hcore : hornALCHOIQCoreRule T uq freeVars f r := by
              rcases hr_fast_core hr with hc | hex
              · exact hc
              · simp only [extraSeedRules_def, List.mem_cons, List.not_mem_nil, or_false] at hex
                rcases hex with rfl | rfl <;>
                  simp [str, pActive_def, pNamed_def, hornALCHOIQStratumFun_rewPred,
                    catStratum_def] at hstr <;>
                  omega
            have hcp := hornALCHOIQCoreRule_preds hcore
            refine Or.inl ⟨hcp.1, ?_⟩
            have hfix : stratumStep R_ext str k O_dom Mek Mek1 = Mek1 := OrderHom.map_lfp _
            rw [← hfix]
            refine Or.inr ⟨r, hcore_to_ext hcore, hstr, σ, hσO, fun l hl => ?_, rfl⟩
            have hh := hholds l hl
            dsimp only [Literal.holdsAt_def] at hh ⊢
            have hid : f ≤ l.atom.pred.id := by
              rcases hcp.2 l hl with h1 | ⟨h0, _⟩
              · exact h1
              · dsimp only [str] at hstr; exfalso; rw [h0] at hstr; omega
            cases hp : l.pos <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at hh ⊢
            · exact fun hme => hh ((ih' _ hid).mpr hme)
            · rcases hh with ⟨_, hme1⟩ | ⟨hlt, _⟩
              · exact hme1
              · dsimp only [Atom.ground_def] at hlt; exfalso; omega
        rcases hsub hgf with ⟨_, hme1⟩ | ⟨hlt, _⟩
        · exact hme1
        · exfalso; omega
      · intro hge
        let B : Set GroundAtom := { a | (f ≤ a.pred.id ∧ a ∈ Mfk1) ∨ (a.pred.id < f ∧ a ∈ Mek) }
        have hsub : Mek1 ⊆ B := by
          change OrderHom.lfp (stratumStep R_ext str k O_dom Mek) ⊆ B
          apply OrderHom.lfp_le
          rintro a (ha_prev | ⟨r, hr, hstr, σ, hσO, hholds, rfl⟩)
          · by_cases hid : f ≤ a.pred.id
            · exact Or.inl ⟨hid, evalStrata_mono_step _ _ _ _ k ((ih' a hid).mpr ha_prev)⟩
            · exact Or.inr ⟨by omega, ha_prev⟩
          · have hcore : hornALCHOIQCoreRule T uq freeVars f r := by
              dsimp only [R_ext] at hr; rw [mem_hornALCHOIQProg_iff, hf_ext] at hr
              rcases hr with hc | ⟨_, _, _, _, hrule⟩
              · exact hc
              · rcases hrule with rfl | rfl <;>
                  simp [str, pActive_def, pNamed_def, hornALCHOIQStratumFun_rewPred,
                    catStratum_def] at hstr <;>
                  omega
            have hcp := hornALCHOIQCoreRule_preds hcore
            refine Or.inl ⟨hcp.1, ?_⟩
            have hfix : stratumStep R str k O_dom Mfk Mfk1 = Mfk1 := OrderHom.map_lfp _
            rw [← hfix]
            refine Or.inr ⟨r, hcore_to_fast hcore, hstr, σ, hσO, fun l hl => ?_, rfl⟩
            have hh := hholds l hl
            dsimp only [Literal.holdsAt_def] at hh ⊢
            have hid : f ≤ l.atom.pred.id := by
              rcases hcp.2 l hl with h1 | ⟨h0, _⟩
              · exact h1
              · dsimp only [str] at hstr; exfalso; rw [h0] at hstr; omega
            cases hp : l.pos <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at hh ⊢
            · exact fun hmf => hh ((ih' _ hid).mp hmf)
            · rcases hh with ⟨_, hmf1⟩ | ⟨hlt, _⟩
              · exact hmf1
              · dsimp only [Atom.ground_def] at hlt; exfalso; omega
        rcases hsub hge with ⟨_, hmf1⟩ | ⟨hlt, _⟩
        · exact hmf1
        · exfalso; omega
  have h5 := hk_equiv 5 (by omega) ⟨pAns f freeVars.length, freeVars.map θ⟩ (rewPred_id_ge _ _ _ _)
  have hmod_fast : ⟨pAns f freeVars.length, freeVars.map θ⟩ ∈ R.herbrandModel strat s ↔
      ⟨pAns f freeVars.length, freeVars.map θ⟩ ∈
        R_ext.model strat_ext O_dom s_ext := by
    simpa [DatalogProgram.herbrandModel_def, DatalogProgram.model_def, strat, hornALCHOIQStratFast,
      strat_ext, hornALCHOIQStrat_numStrata, hstr_ext] using h5
  rw [hmod_fast]
  have hf_ext_ans : pAns f freeVars.length = pAns (rewFreshId T sig_ext) freeVars.length := by
    rw [hf_ext]
  rw [hf_ext_ans]
  have hO_sub_ext : s_ext.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts) ⊆ O_dom := by
    refine Finset.union_subset hs_ext_adom ?_
    exact Finset.Subset.trans Finset.subset_union_right hO_sub
  have hs_sub_ext_adom : ∀ x ∈ s.adom, x ∈ s_ext.adom := by
    intro x hx
    have : ∀ (s₁ s₂ : State), x ∈ s₁.adom → x ∈ (s₁ ++ s₂).adom := by
      intro s₁ s₂ h1
      induction s₁ with
      | nil => simp [State.adom_def] at h1
      | cons a tl ih =>
        simp only [State.adom_def, List.cons_append, List.foldr_cons, Finset.mem_union] at h1 ⊢
        rcases h1 with h | h
        · exact Or.inl h
        · exact Or.inr (ih h)
    exact this s extra hx
  have hθ_ext : ∀ v ∈ freeVars, θ v ∈ s_ext.adom :=
    fun v hv => hs_sub_ext_adom _ (hθ v hv)
  have hp4 := evalStrata_4_pAns_iff T hwf uq freeVars sig_ext s_ext hsig_ext hqSig hqFree
    O_dom θ hO_sub_ext hθ_ext
  have heO : (s_ext.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts)).Nonempty :=
    ⟨0, Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ (by decide)))⟩
  have hTO : T.nominals ⊆ s_ext.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts) :=
    fun x hx => Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  have hqO : uq.consts ⊆ s_ext.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts) :=
    fun x hx => Finset.mem_union_right _ (Finset.mem_union_right _ hx)
  have hθO : ∀ cq ∈ uq, ∀ v, Term.var v ∈ cq.terms → v ∉ cq.exVars →
      θ v ∈ s_ext.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts) :=
    fun cq hcq v hv hnex => Finset.mem_union_left _ (hθ_ext v (hqFree cq hcq v hv hnex))
  have hent := entailsUCQ_iff_ucqMatchCO T hwf s_ext
    (s_ext.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts)) θ uq heO
    Finset.subset_union_left hTO hqO hqSig hθO
  have happ : EntailsUCQ s_ext T.toTBox θ uq ↔ EntailsUCQ s T.toTBox θ uq := by
    apply entailsUCQ_append_fresh
    intro a ha
    simp only [extra, List.mem_map, Finset.mem_toList] at ha
    obtain ⟨x, _, rfl⟩ := ha
    exact ⟨arity3_not_mem_tbox_preds T, arity3_not_mem_ucq_preds uq⟩
  exact hp4.trans (hent.symm.trans happ)

/-- Fast bit-length-bounded Datalog¬ rewriting for Horn-$\mathcal{ALCHOIQ}$
(`thm:polynomial-compilation`). -/
@[expose]
noncomputable def hornALCHOIQRewritingFast (T : HornALCHOIQTBox) (hwf : T.WellFormed)
    (uq : UCQ) (freeVars : List ℕ) (sigList : List PredSym)
    (hqSig : uq.OverTBox T)
    (hqFree : ∀ cq ∈ uq, ∀ v, Term.var v ∈ cq.terms → v ∉ cq.exVars → v ∈ freeVars) :
    DatalogNegRewriting sigList.toFinset T.toTBox uq freeVars :=
  let T' := T.pruneForUCQs [uq]
  { prog := hornALCHOIQProgFast T' uq freeVars sigList
    strat := hornALCHOIQStratFast T' uq freeVars sigList
    ansPred := pAns (rewFreshId T' sigList) freeVars.length
    arity_eq := rfl
    correct := fun s θ hsig hθ => by
      have hc := evalStrata_pAns_fast_iff T' (T.pruneForUCQs_wellFormed hwf [uq])
        uq freeVars sigList s hsig (T.pruneForUCQs_overTBox List.mem_cons_self hqSig)
        hqFree θ hθ
      dsimp only [T'] at hc
      rw [T.pruneForUCQs_toTBox [uq]] at hc
      exact hc.symm }

theorem hornALCHOIQRewritingFast_prog (T : HornALCHOIQTBox) (hwf : T.WellFormed)
    (uq : UCQ) (freeVars : List ℕ) (sigList : List PredSym)
    (hqSig : uq.OverTBox T)
    (hqFree : ∀ cq ∈ uq, ∀ v, Term.var v ∈ cq.terms → v ∉ cq.exVars → v ∈ freeVars) :
    (hornALCHOIQRewritingFast T hwf uq freeVars sigList hqSig hqFree).prog =
      hornALCHOIQProgFast (T.pruneForUCQs [uq]) uq freeVars sigList := rfl

theorem hornALCHOIQRewritingFast_ansPred (T : HornALCHOIQTBox) (hwf : T.WellFormed)
    (uq : UCQ) (freeVars : List ℕ) (sigList : List PredSym)
    (hqSig : uq.OverTBox T)
    (hqFree : ∀ cq ∈ uq, ∀ v, Term.var v ∈ cq.terms → v ∉ cq.exVars → v ∈ freeVars) :
    (hornALCHOIQRewritingFast T hwf uq freeVars sigList hqSig hqFree).ansPred =
      pAns (rewFreshId (T.pruneForUCQs [uq]) sigList) freeVars.length := rfl

/-- Transport a `DatalogNegRewriting` across a definitional equality of TBoxes. -/
@[expose]
noncomputable def castRewTBox {sig : Finset PredSym} {T₁ T₂ : TBox} {q : UCQ}
    {fv : List ℕ} (h : T₁ = T₂) (rw : DatalogNegRewriting sig T₁ q fv) :
    DatalogNegRewriting sig T₂ q fv where
  prog := rw.prog
  strat := rw.strat
  ansPred := rw.ansPred
  arity_eq := rw.arity_eq
  correct := h ▸ rw.correct

theorem castRewTBox_prog {sig : Finset PredSym} {T₁ T₂ : TBox} {q : UCQ} {fv : List ℕ}
    (h : T₁ = T₂) (rw : DatalogNegRewriting sig T₁ q fv) :
    (castRewTBox h rw).prog = rw.prog := rfl

theorem castRewTBox_ansPred {sig : Finset PredSym} {T₁ T₂ : TBox} {q : UCQ} {fv : List ℕ}
    (h : T₁ = T₂) (rw : DatalogNegRewriting sig T₁ q fv) :
    (castRewTBox h rw).ansPred = rw.ansPred := rfl

/-- **Theorem 2** (`thm:polynomial-compilation`, `polynomial-compilation.tex:29-34`):
Every normal-form Horn-$\mathcal{ALCHOIQ}$ TBox `T` and UCQ `uq` over `T` admit a stratified
Datalog¬-rewriting of binary bit-encoding length polynomial in
`‖T‖ + ‖uq‖ + ‖freeVars‖ + ‖sigList‖` (`≤ 10 ^ 71 * S ^ 45`). -/
theorem hornALCHOIQ_ucq_poly_datalogNeg_rewritable :
    ∃ c d : ℕ, ∀ (T : HornALCHOIQTBox), T.WellFormed →
      ∀ (uq : UCQ) (freeVars : List ℕ) (sigList : List PredSym),
        uq.OverTBox T →
        (∀ cq ∈ uq, ∀ v, Term.var v ∈ cq.terms → v ∉ cq.exVars → v ∈ freeVars) →
        ∃ rw : DatalogNegRewriting sigList.toFinset T.toTBox uq freeVars,
          (encDatalogProgram rw.prog).length ≤
            c * ((encList encFOFormula T.toTBox).length + (encUCQ uq).length +
              (encList encNat freeVars).length + (encList encPredSym sigList).length + 1) ^ d :=
  ⟨10 ^ 71, 45, fun T hwf uq freeVars sigList hqSig hqFree =>
    ⟨hornALCHOIQRewritingFast T hwf uq freeVars sigList hqSig hqFree,
     hornALCHOIQProgFast_bitLength_poly T hwf uq freeVars sigList⟩⟩

/-- Combining **Theorem 1** and **Theorem 2**: every well-formed Horn-$\mathcal{ALCHOIQ}$ eKAB
domain `Δ` admits a polynomial-size `DomainRewriting Δ`. -/
@[expose]
noncomputable def hornALCHOIQEKABDomainRewriting (Δ : EKABDomain) (T : HornALCHOIQTBox)
    (hwf : T.WellFormed) (hT : Δ.tbox = T.toTBox)
    (hucq_sig : ∀ p ∈ Δ.allUCQs, p.1.OverTBox T)
    (hucq_free : ∀ p ∈ Δ.allUCQs, ∀ cq ∈ p.1, ∀ v,
      Term.var v ∈ cq.terms → v ∉ cq.exVars → v ∈ p.2) :
    DomainRewriting Δ where
  rwBot := castRewTBox hT.symm <| hornALCHOIQRewritingFast T hwf botUCQ [] Δ.rewPreds
    (fun cq hcq a ha => by
      simp only [botUCQ_def, List.mem_singleton] at hcq; subst hcq
      simp only [List.mem_singleton] at ha; subst ha; trivial)
    (fun cq hcq v hv hnex => by
      simp only [botUCQ_def, List.mem_singleton] at hcq; subst hcq
      simp only [CQ.terms_def, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_dedup,
        List.mem_singleton, Term.var.injEq] at hv
      exact absurd (by simp [hv]) hnex)
  rwUCQ := fun p hp => castRewTBox hT.symm <|
    hornALCHOIQRewritingFast T hwf p.1 p.2 Δ.rewPreds (hucq_sig p hp) (hucq_free p hp)

theorem hornALCHOIQ_ekab_domainRewriting_rwBot_prog (Δ : EKABDomain) (T : HornALCHOIQTBox)
    (hwf : T.WellFormed) (hT : Δ.tbox = T.toTBox)
    (hucq_sig : ∀ p ∈ Δ.allUCQs, p.1.OverTBox T)
    (hucq_free : ∀ p ∈ Δ.allUCQs, ∀ cq ∈ p.1, ∀ v,
      Term.var v ∈ cq.terms → v ∉ cq.exVars → v ∈ p.2) :
    (hornALCHOIQEKABDomainRewriting Δ T hwf hT hucq_sig hucq_free).rwBot.prog =
      hornALCHOIQProgFast (T.pruneForUCQs [botUCQ]) botUCQ [] Δ.rewPreds := rfl

theorem hornALCHOIQ_ekab_domainRewriting_rwBot_ansPred (Δ : EKABDomain) (T : HornALCHOIQTBox)
    (hwf : T.WellFormed) (hT : Δ.tbox = T.toTBox)
    (hucq_sig : ∀ p ∈ Δ.allUCQs, p.1.OverTBox T)
    (hucq_free : ∀ p ∈ Δ.allUCQs, ∀ cq ∈ p.1, ∀ v,
      Term.var v ∈ cq.terms → v ∉ cq.exVars → v ∈ p.2) :
    (hornALCHOIQEKABDomainRewriting Δ T hwf hT hucq_sig hucq_free).rwBot.ansPred =
      pAns (rewFreshId (T.pruneForUCQs [botUCQ]) Δ.rewPreds) 0 := rfl

theorem hornALCHOIQ_ekab_domainRewriting_rwUCQ_prog (Δ : EKABDomain) (T : HornALCHOIQTBox)
    (hwf : T.WellFormed) (hT : Δ.tbox = T.toTBox)
    (hucq_sig : ∀ p ∈ Δ.allUCQs, p.1.OverTBox T)
    (hucq_free : ∀ p ∈ Δ.allUCQs, ∀ cq ∈ p.1, ∀ v,
      Term.var v ∈ cq.terms → v ∉ cq.exVars → v ∈ p.2)
    (p : UCQ × List ℕ) (hp : p ∈ Δ.allUCQs) :
    ((hornALCHOIQEKABDomainRewriting Δ T hwf hT hucq_sig hucq_free).rwUCQ p hp).prog =
      hornALCHOIQProgFast (T.pruneForUCQs [p.1]) p.1 p.2 Δ.rewPreds := rfl

theorem hornALCHOIQ_ekab_domainRewriting_rwUCQ_ansPred (Δ : EKABDomain) (T : HornALCHOIQTBox)
    (hwf : T.WellFormed) (hT : Δ.tbox = T.toTBox)
    (hucq_sig : ∀ p ∈ Δ.allUCQs, p.1.OverTBox T)
    (hucq_free : ∀ p ∈ Δ.allUCQs, ∀ cq ∈ p.1, ∀ v,
      Term.var v ∈ cq.terms → v ∉ cq.exVars → v ∈ p.2)
    (p : UCQ × List ℕ) (hp : p ∈ Δ.allUCQs) :
    ((hornALCHOIQEKABDomainRewriting Δ T hwf hT hucq_sig hucq_free).rwUCQ p hp).ansPred =
      pAns (rewFreshId (T.pruneForUCQs [p.1]) Δ.rewPreds) p.2.length := rfl

/-- Every predicate occurring in `hornALCHOIQProgFast T uq freeVars sigList` either has
`id ≥ rewFreshId T sigList` or `arity ≤ 2`. -/
theorem hornALCHOIQProgFast_preds_sig_arity (T : HornALCHOIQTBox) (uq : UCQ)
    (freeVars : List ℕ) (sigList : List PredSym) {p : PredSym}
    (hp : p ∈ (hornALCHOIQProgFast T uq freeVars sigList).preds) :
    rewFreshId T sigList ≤ p.id ∨ p.arity ≤ 2 := by
  have hmem : ∃ r ∈ hornALCHOIQProgFast T uq freeVars sigList,
      p = r.head.pred ∨ ∃ l ∈ r.body, p = l.atom.pred := by
    rw [DatalogProgram.preds_def] at hp
    generalize hornALCHOIQProgFast T uq freeVars sigList = R at hp
    induction R with
    | nil => simp at hp
    | cons r tl ih =>
      simp only [List.foldr_cons, Finset.mem_union] at hp
      rcases hp with h1 | h2
      · rw [DatalogRule.preds_def, Finset.mem_insert] at h1
        rcases h1 with rfl | hb
        · exact ⟨r, List.mem_cons_self, Or.inl rfl⟩
        · refine ⟨r, List.mem_cons_self, Or.inr ?_⟩
          generalize r.body = bs at hb
          induction bs with
          | nil => simp at hb
          | cons l btl bih =>
            simp only [List.foldr_cons, Finset.mem_insert] at hb
            rcases hb with rfl | hbtl
            · exact ⟨l, List.mem_cons_self, rfl⟩
            · obtain ⟨l', hl', heq⟩ := bih hbtl; exact ⟨l', List.mem_cons_of_mem _ hl', heq⟩
      · obtain ⟨r', hr', hp'⟩ := ih h2; exact ⟨r', List.mem_cons_of_mem _ hr', hp'⟩
  obtain ⟨r, hr, hp_r⟩ := hmem
  have hf_max : rewFreshId T [⟨sigMaxId sigList, 0⟩] = rewFreshId T sigList :=
    rewFreshId_sigMax T sigList
  simp only [hornALCHOIQProgFast, List.mem_append] at hr
  rcases hr with hr | hr
  · rw [mem_hornALCHOIQProg_iff, hf_max] at hr
    rcases hr with hcore | ⟨p', hp', _, hpos, _⟩
    · have hcp := hornALCHOIQCoreRule_preds hcore
      rcases hp_r with rfl | ⟨l, hl, rfl⟩
      · exact Or.inl hcp.1
      · rcases hcp.2 l hl with hid | ⟨_, har | har, _⟩
        · exact Or.inl hid
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
    · simp only [List.mem_singleton] at hp'; subst hp'; simp at hpos
  · simp only [extraSeedRules_def, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hp_r with rfl | ⟨l, hl, rfl⟩
    · rcases hr with rfl | rfl <;> exact Or.inl (rewPred_id_ge _ _ _ _)
    · rcases hr with rfl | rfl <;> cases hl

theorem hornALCHOIQRewritingFast_numStrata (T : HornALCHOIQTBox) (hwf : T.WellFormed)
    (uq : UCQ) (freeVars : List ℕ) (sigList : List PredSym)
    (hqSig : uq.OverTBox T)
    (hqFree : ∀ cq ∈ uq, ∀ v, Term.var v ∈ cq.terms → v ∉ cq.exVars → v ∈ freeVars) :
    (hornALCHOIQRewritingFast T hwf uq freeVars sigList hqSig hqFree).strat.numStrata = 5 := rfl

theorem hornALCHOIQRewritingFast_ansPred_id (T : HornALCHOIQTBox) (hwf : T.WellFormed)
    (uq : UCQ) (freeVars : List ℕ) (sigList : List PredSym)
    (hqSig : uq.OverTBox T)
    (hqFree : ∀ cq ∈ uq, ∀ v, Term.var v ∈ cq.terms → v ∉ cq.exVars → v ∈ freeVars) :
    rewFreshId (T.pruneForUCQs [uq]) sigList ≤
      (hornALCHOIQRewritingFast T hwf uq freeVars sigList hqSig hqFree).ansPred.id :=
  rewPred_id_ge (rewFreshId (T.pruneForUCQs [uq]) sigList) _ _ _

end

end Papers.arxiv_2203_09361
