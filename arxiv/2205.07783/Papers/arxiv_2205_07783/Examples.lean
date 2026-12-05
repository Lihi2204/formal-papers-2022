module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Lifschitz, "Strong Equivalence of
   Logic Programs with Counting", arXiv:2205.07783, https://arxiv.org/abs/2205.07783. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07783.MainTheorems
public import Mathlib.Data.String.Basic
import Mathlib.Data.Finset.Card

/-!
# Worked Examples and Non-Vacuity Witnesses (`arXiv:2205.07783`, Sections 1 and 9)

This module formalizes the motivating strong-equivalence examples from Sections 1 and 9 of
Vladimir Lifschitz, "Strong Equivalence of Logic Programs with Counting" (`arXiv:2205.07783`),
over symbolic constants `String` with the standard `gringo` order `gringoOrder`:

* `(g1)`: `q :- #count{X : p(X)} >= Y, Y = 1.`
* `(g3)`: `q :- #count{X : p(X)} >= 1.`
* `(g3a)`: `q :- p(X).`
* `(g2)`: `q :- #count{X : p(X)} = Y, Y >= 1.`
* `(bad)`: `p(a).`, `p(b) :- q.`

## Main definitions

* `Papers.arxiv_2205_07783.ruleG1`, `ruleG3`, `ruleG3a`, `ruleG2`, `progBad`: abstract syntax
  representations of rules `(g1)`, `(g3)`, `(g3a)`, `(g2)` and context program `(bad)`.

## Main results

* `Papers.arxiv_2205_07783.equivHTA_g1_g3`, `equivHTA_g3_g3a`: direct derivations in
  `HTA + Defs` following Section 9 of `arXiv:2205.07783`.
* `Papers.arxiv_2205_07783.stronglyEquiv_g1_g3`, `stronglyEquiv_g3_g3a`,
  `stronglyEquiv_g1_g3a`: strong equivalence of `(g1)`, `(g3)`, and `(g3a)` deduced via Theorem 3.
* `Papers.arxiv_2205_07783.stableModel_g3a_bad`, `no_stableModel_g2_bad`,
  `not_stronglyEquiv_g2_g3a`, `not_stronglyEquiv_g2_g3`: proof that `(g2) ∪ (bad)` has no stable
  models while `(g3a) ∪ (bad)` has stable model `{p(a), p(b), q}`, separating `(g2)` from `(g3a)`
  and `(g3)`.
-/

public section

namespace Papers.arxiv_2205_07783

section WorkedExamples

/-- General variable `X` used in the worked examples of Sections 1 and 9. -/
@[expose] def exVarX : GenVar := 0

/-- General variable `Y` used in the worked examples of Sections 1 and 9. -/
@[expose] def exVarY : GenVar := 1

/-- The nullary head atom `q`. -/
@[expose] def atomQ : Atom String := ⟨"q", []⟩

/-- The unary atom `p(X)`. -/
@[expose] def atomPX : Atom String := ⟨"p", [.var exVarX]⟩

/-- The aggregate element `X : p(X)`. -/
@[expose] def elemPX : AggregateElement String where
  vars := [exVarX]
  body := [.lit (.pos atomPX)]
  nodup_vars := List.nodup_singleton exVarX
  vars_subset := fun x hx ↦ by
    rw [List.mem_singleton] at hx
    subst hx
    simp [atomPX]

/-- The aggregate atom `#count{X : p(X)} >= Y`. -/
@[expose] def aggGeY : AggregateAtom String where
  elem := elemPX
  op := .ge
  bound := .var exVarY
  intervalFree := trivial

/-- The aggregate atom `#count{X : p(X)} <= Y`. -/
@[expose] def aggLeY : AggregateAtom String where
  elem := elemPX
  op := .le
  bound := .var exVarY
  intervalFree := trivial

/-- The aggregate atom `#count{X : p(X)} >= 1`. -/
@[expose] def aggGe1 : AggregateAtom String where
  elem := elemPX
  op := .ge
  bound := .precomp (.num 1)
  intervalFree := trivial

/-- Rule `(g1)` of `arXiv:2205.07783` (Section 1): `q :- #count{X : p(X)} >= Y, Y = 1.` -/
@[expose] def ruleG1 : PureRule String where
  rule := {
    head := .basic atomQ
    body := [.agg aggGeY, .basic (.cmp ⟨.eq, .var exVarY, .precomp (.num 1)⟩)]
  }
  pure := Rule.isPure_iff.2 fun a ha x hx hglob ↦ by
    have ha' : a = aggGeY := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with h1 | h2
      · cases h1; rfl
      · cases h2
    subst ha'
    have hx' : x = exVarX := List.mem_singleton.1 hx
    subst hx'
    rw [mem_globalVars] at hglob
    simp [atomQ, aggGeY, exVarX, exVarY] at hglob

/-- Rule `(g3)` of `arXiv:2205.07783` (Section 1): `q :- #count{X : p(X)} >= 1.` -/
@[expose] def ruleG3 : PureRule String where
  rule := {
    head := .basic atomQ
    body := [.agg aggGe1]
  }
  pure := Rule.isPure_iff.2 fun _ _ _ _ hglob ↦ by
    rw [mem_globalVars] at hglob
    simp [atomQ, aggGe1] at hglob

/-- Rule `(g3a)` of `arXiv:2205.07783` (Section 1): `q :- p(X).` -/
@[expose] def ruleG3a : PureRule String where
  rule := {
    head := .basic atomQ
    body := [.basic (.lit (.pos atomPX))]
  }
  pure := Rule.isPure_iff.2 fun _ ha _ _ _ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    cases ha

/-- Rule `(g2)` of `arXiv:2205.07783` (Section 1):
`q :- #count{X : p(X)} = Y, Y >= 1.` (written via `>=` and `<=` per Section 4). -/
@[expose] def ruleG2 : PureRule String where
  rule := {
    head := .basic atomQ
    body := [.agg aggGeY, .agg aggLeY, .basic (.cmp ⟨.ge, .var exVarY, .precomp (.num 1)⟩)]
  }
  pure := Rule.isPure_iff.2 fun a ha x hx hglob ↦ by
    have hx' : x = exVarX := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with h1 | h2 | h3
      · cases h1; exact List.mem_singleton.1 hx
      · cases h2; exact List.mem_singleton.1 hx
      · cases h3
    subst hx'
    rw [mem_globalVars] at hglob
    simp [atomQ, aggGeY, aggLeY, exVarX, exVarY] at hglob

/-- Fact `p(a).` from context `(bad)` (Section 1 of `arXiv:2205.07783`). -/
@[expose] def rulePA : PureRule String where
  rule := { head := .basic ⟨"p", [.precomp (.sym "a")]⟩, body := [] }
  pure := Rule.isPure_iff.2 fun _ ha _ _ _ ↦ False.elim (List.not_mem_nil ha)

/-- Rule `p(b) :- q.` from context `(bad)` (Section 1 of `arXiv:2205.07783`). -/
@[expose] def rulePBOfQ : PureRule String where
  rule := { head := .basic ⟨"p", [.precomp (.sym "b")]⟩, body := [.basic (.lit (.pos atomQ))] }
  pure := Rule.isPure_iff.2 fun _ ha _ _ _ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    cases ha

/-- Context program `(bad)` of Section 1 of `arXiv:2205.07783`: `p(a).` and `p(b) :- q.` -/
@[expose] def progBad : MGCProgram String := [rulePA, rulePBOfQ]

/-- Precomputed atom `p(a)` used in the stable-model analysis of `(bad)`. -/
@[expose] def pcAtomPA : PrecomputedAtom String := ⟨"p", [.sym "a"]⟩
/-- Precomputed atom `p(b)` used in the stable-model analysis of `(bad)`. -/
@[expose] def pcAtomPB : PrecomputedAtom String := ⟨"p", [.sym "b"]⟩
/-- Precomputed atom `q` used in the stable-model analysis of `(bad)`. -/
@[expose] def pcAtomQ : PrecomputedAtom String := ⟨"q", []⟩

/-! ### `HTA + Defs` Derivations for `(g1)`, `(g3)`, and `(g3a)` (Section 9) -/

private theorem basicBodyListVars_elemPX : basicBodyListVars elemPX.body = {exVarX} := by
  simp [elemPX, atomPX]

private theorem globalVars_ruleG1 : ruleG1.rule.globalVars = {exVarY} := by
  ext x
  rw [mem_globalVars]
  simp [ruleG1, atomQ, aggGeY]

private theorem globalVars_ruleG3 : ruleG3.rule.globalVars = ∅ := by
  ext x
  rw [mem_globalVars]
  simp [ruleG3, atomQ, aggGe1]

private theorem globalVars_ruleG3a : ruleG3a.rule.globalVars = {exVarX} := by
  ext x
  rw [mem_globalVars]
  simp [ruleG3a, atomQ, atomPX]

private theorem globalVars_ruleG2 : ruleG2.rule.globalVars = {exVarY} := by
  ext x
  rw [mem_globalVars]
  simp [ruleG2, atomQ, aggGeY, aggLeY]

private theorem globalVars_rulePA : rulePA.rule.globalVars = ∅ := by
  ext x
  rw [mem_globalVars]
  simp [rulePA]

private theorem globalVars_rulePBOfQ : rulePBOfQ.rule.globalVars = ∅ := by
  ext x
  rw [mem_globalVars]
  simp [rulePBOfQ, atomQ]

private theorem aggPredIndex_g1_eq_g3 :
    aggPredIndexOf ruleG1 aggGeY (by simp [ruleG1]) =
      aggPredIndexOf ruleG3 aggGe1 (by simp [ruleG3]) := by
  have hvs1 : (aggPredIndexOf ruleG1 aggGeY (by simp [ruleG1])).vs = [] := by
    have hempty : basicBodyListVars elemPX.body ∩ ruleG1.rule.globalVars = ∅ := by
      rw [basicBodyListVars_elemPX, globalVars_ruleG1]
      ext x
      simp [exVarX, exVarY]
    change sortedVars (basicBodyListVars elemPX.body ∩ ruleG1.rule.globalVars) = []
    rw [hempty, sortedVars_empty]
  have hvs3 : (aggPredIndexOf ruleG3 aggGe1 (by simp [ruleG3])).vs = [] := by
    have hempty : basicBodyListVars elemPX.body ∩ ruleG3.rule.globalVars = ∅ := by
      rw [globalVars_ruleG3, Finset.inter_empty]
    change sortedVars (basicBodyListVars elemPX.body ∩ ruleG3.rule.globalVars) = []
    rw [hempty, sortedVars_empty]
  have hW1 : sortedVars ((basicBodyListVars elemPX.body \ ruleG1.rule.globalVars) \
      elemPX.vars.toFinset) = [] := by
    have hempty : (basicBodyListVars elemPX.body \ ruleG1.rule.globalVars) \
        elemPX.vars.toFinset = ∅ := by
      rw [basicBodyListVars_elemPX, globalVars_ruleG1]
      ext x
      simp [elemPX]
    rw [hempty, sortedVars_empty]
  have hW3 : sortedVars ((basicBodyListVars elemPX.body \ ruleG3.rule.globalVars) \
      elemPX.vars.toFinset) = [] := by
    have hempty : (basicBodyListVars elemPX.body \ ruleG3.rule.globalVars) \
        elemPX.vars.toFinset = ∅ := by
      rw [basicBodyListVars_elemPX, globalVars_ruleG3]
      ext x
      simp [elemPX]
    rw [hempty, sortedVars_empty]
  ext1
  · rfl
  · rw [hvs1, hvs3]
  · change Formula₀.existsGenList
        (sortedVars ((basicBodyListVars elemPX.body \ ruleG1.rule.globalVars) \
          elemPX.vars.toFinset)) (tauBList elemPX.body) =
      Formula₀.existsGenList
        (sortedVars ((basicBodyListVars elemPX.body \ ruleG3.rule.globalVars) \
          elemPX.vars.toFinset)) (tauBList elemPX.body)
    rw [hW1, hW3]

/-- Canonical `AggPredIndex` for `count{X : p(X)}` with no global variables (`V = []`, `W = []`). -/
private def idxPX : AggPredIndex String where
  xs := [exVarX]
  vs := []
  formula := tauBList elemPX.body
  nodup_xs := List.nodup_singleton exVarX
  nodup_vs := List.nodup_nil
  disjoint_xs_vs := fun _ _ h ↦ False.elim (List.not_mem_nil h)
  freeGenVars_subset := fun x hx ↦ by
    have hxL := freeGenVars_tauBList_subset elemPX.body hx
    rw [basicBodyListVars_elemPX, Finset.mem_singleton] at hxL
    exact Or.inl (hxL ▸ List.mem_singleton_self exVarX)
  freeIntVars_empty := freeIntVars_tauBList_eq_empty elemPX.body

private theorem aggPredIndex_g3_eq_idxPX :
    aggPredIndexOf ruleG3 aggGe1 (by simp [ruleG3]) = idxPX := by
  have hvs3 : (aggPredIndexOf ruleG3 aggGe1 (by simp [ruleG3])).vs = [] := by
    have hempty : basicBodyListVars elemPX.body ∩ ruleG3.rule.globalVars = ∅ := by
      rw [globalVars_ruleG3, Finset.inter_empty]
    change sortedVars (basicBodyListVars elemPX.body ∩ ruleG3.rule.globalVars) = []
    rw [hempty, sortedVars_empty]
  have hW3 : sortedVars ((basicBodyListVars elemPX.body \ ruleG3.rule.globalVars) \
      elemPX.vars.toFinset) = [] := by
    have hempty : (basicBodyListVars elemPX.body \ ruleG3.rule.globalVars) \
        elemPX.vars.toFinset = ∅ := by
      rw [basicBodyListVars_elemPX, globalVars_ruleG3]
      ext x
      simp [elemPX]
    rw [hempty, sortedVars_empty]
  ext1
  · rfl
  · exact hvs3
  · change Formula₀.existsGenList
        (sortedVars ((basicBodyListVars elemPX.body \ ruleG3.rule.globalVars) \
          elemPX.vars.toFinset)) (tauBList elemPX.body) = tauBList elemPX.body
    rw [hW3]
    rfl

private theorem sortedVars_ruleG1 : sortedVars ruleG1.rule.globalVars = [exVarY] := by
  rw [globalVars_ruleG1, sortedVars_singleton]

private theorem sortedVars_ruleG3 : sortedVars ruleG3.rule.globalVars = [] := by
  rw [globalVars_ruleG3, sortedVars_empty]

private theorem sortedVars_ruleG3a : sortedVars ruleG3a.rule.globalVars = [exVarX] := by
  rw [globalVars_ruleG3a, sortedVars_singleton]

private theorem tauStarRule_g3_eq :
    tauStarRule ruleG3 =
      .imp
        (.and
          (.and
            (.existsGen 1
              (.and (.cmp .eq (.var 1) (.precomp (.num 1)))
                (.atleast idxPX Fin.elim0 (.var 1))))
            .top)
          .top)
        (.pred "q" []) := by
  rw [tauStarRule_basic ruleG3 atomQ rfl]
  dsimp only
  rw [sortedVars_ruleG3]
  have hbody : tauStarBody ruleG3 =
      .and (.existsGen 1
        (.and (.cmp .eq (.var 1) (.precomp (.num 1)))
          (.atleast idxPX Fin.elim0 (.var 1)))) .top := by
    change Formula₁.and (tauStarAggAtom ruleG3 aggGe1 (by simp [ruleG3])) .top = _
    rw [tauStarAggAtom_ge ruleG3 aggGe1 (by simp [ruleG3]) rfl]
    dsimp only
    rw [aggPredIndex_g3_eq_idxPX]
    congr 1
    have hfun : (fun i : Fin idxPX.vs.length ↦ GenTerm.var (Sym := String) (idxPX.vs.get i)) =
        Fin.elim0 :=
      funext fun i ↦ Fin.elim0 i
    have hc1 : (aggGe1.bound.vars ∪ idxPX.vs.toFinset).sup id + 1 = 1 := by
      simp [aggGe1, idxPX]
    rw [hfun, hc1]
    rfl
  rw [hbody]
  rfl

private theorem tauStarRule_g1_eq :
    tauStarRule ruleG1 =
      .forallGen exVarY
        (.imp
          (.and
            (.and
              (.existsGen 2
                (.and (.cmp .eq (.var 2) (.var exVarY))
                  (.atleast idxPX Fin.elim0 (.var 2))))
              (.and
                (.existsGen 2 (.existsGen 3
                  (.and (.cmp .eq (.var 2) (.var exVarY))
                    (.and (.cmp .eq (.var 3) (.precomp (.num 1)))
                      (.cmp .eq (.var 2) (.var 3))))))
                .top))
            .top)
          (.pred "q" [])) := by
  rw [tauStarRule_basic ruleG1 atomQ rfl]
  dsimp only
  rw [sortedVars_ruleG1]
  have hbody : tauStarBody ruleG1 =
      .and
        (.existsGen 2
          (.and (.cmp .eq (.var 2) (.var exVarY))
            (.atleast idxPX Fin.elim0 (.var 2))))
        (.and
          (.existsGen 2 (.existsGen 3
            (.and (.cmp .eq (.var 2) (.var exVarY))
              (.and (.cmp .eq (.var 3) (.precomp (.num 1)))
                (.cmp .eq (.var 2) (.var 3))))))
          .top) := by
    change Formula₁.and (tauStarAggAtom ruleG1 aggGeY (by simp [ruleG1]))
      (.and (tauB (.cmp ⟨.eq, .var exVarY, .precomp (.num 1)⟩)).toFormula₁ .top) = _
    rw [tauStarAggAtom_ge ruleG1 aggGeY (by simp [ruleG1]) rfl]
    dsimp only
    rw [aggPredIndex_g1_eq_g3, aggPredIndex_g3_eq_idxPX]
    have hfun : (fun i : Fin idxPX.vs.length ↦ GenTerm.var (Sym := String) (idxPX.vs.get i)) =
        Fin.elim0 :=
      funext fun i ↦ Fin.elim0 i
    have hc : (aggGeY.bound.vars ∪ idxPX.vs.toFinset).sup id + 1 = 2 := by
      simp [aggGeY, idxPX, exVarY]
    have hcmp : (tauB (Sym := String) (.cmp ⟨.eq, .var exVarY, .precomp (.num 1)⟩)).toFormula₁ =
        .existsGen 2 (.existsGen 3
          (.and (.cmp .eq (.var 2) (.var exVarY))
            (.and (.cmp .eq (.var 3) (.precomp (.num 1)))
              (.cmp .eq (.var 2) (.var 3))))) := by
      have hsup : (Comparison.mk .eq (.var exVarY) (.precomp (.num 1)) : Comparison String).vars.sup
          id + 1 = 2 := by
        simp [exVarY]
      change Formula₁.existsGen _ (Formula₁.existsGen _ _) = _
      rw [hsup]
      rfl
    rw [hfun, hc, hcmp]
    rfl
  rw [hbody]
  rfl

private theorem tauStarRule_g3a_eq :
    tauStarRule ruleG3a =
      .forallGen exVarX
        (.imp
          (.and
            (.and
              (.existsGen 1
                (.and (.and (.cmp .eq (.var 1) (.var exVarX)) .top)
                  (.pred "p" [.var 1])))
              .top)
            .top)
          (.pred "q" [])) := by
  rw [tauStarRule_basic ruleG3a atomQ rfl]
  dsimp only
  rw [sortedVars_ruleG3a]
  have hbody : tauStarBody ruleG3a =
      .and
        (.existsGen 1
          (.and (.and (.cmp .eq (.var 1) (.var exVarX)) .top)
            (.pred "p" [.var 1])))
        .top := by
    have hsup : atomPX.vars.sup id + 1 = 1 := by
      simp [atomPX, exVarX]
    change Formula₁.and (tauB (.lit (.pos atomPX))).toFormula₁ .top = _
    change Formula₁.and
      (Formula₀.existsGenList (freshGenVars (atomPX.vars.sup id + 1) 1) _).toFormula₁ .top = _
    rw [hsup]
    rfl
  rw [hbody]
  rfl

/-- Helper: stripping trailing `∧ ⊤` in `HTA`. -/
private theorem equivHTA_and_top (ord : PrecomputedOrder String) (Ax : Set (Formula₁ String))
    (F : Formula₁ String) : EquivHTA ord Ax (.and F .top) F :=
  EquivHTA.of_imps (.andEL (.ax _)) (.andI (.ax _) (.topI _))

private theorem substGen_atleast_idxPX (x : GenVar) (s t : GenTerm String) :
    (Formula₁.atleast idxPX Fin.elim0 t).substGen x s =
      .atleast idxPX Fin.elim0 (t.substGen x s) := by
  change Formula₁.atleast idxPX
    (fun i ↦ GenTerm.substGen (Fin.elim0 i) x s) (t.substGen x s) = _
  congr 1
  exact funext fun i ↦ Fin.elim0 i

/-- Worked example (Section 9 of `arXiv:2205.07783`): `τ*([(g1)])` and `τ*([(g3)])` are
equivalent in `HTA + Defs` (in fact already in intuitionistic predicate logic with equality). -/
theorem equivHTA_g1_g3 :
    EquivHTA gringoOrder (Defs gringoOrder)
      (tauStarProgram [ruleG1]) (tauStarProgram [ruleG3]) := by
  simp only [tauStarProgram_cons, tauStarProgram_nil]
  refine EquivHTA.and_congr ?_ (.refl .top)
  rw [tauStarRule_g1_eq, tauStarRule_g3_eq]
  let A1 : Formula₁ String := .existsGen 1
    (.and (.cmp .eq (.var 1) (.precomp (.num 1))) (.atleast idxPX Fin.elim0 (.var 1)))
  let A2 : Formula₁ String := .existsGen 2
    (.and (.cmp .eq (.var 2) (.var exVarY)) (.atleast idxPX Fin.elim0 (.var 2)))
  let EqY1 : Formula₁ String := .existsGen 2 (.existsGen 3
    (.and (.cmp .eq (.var 2) (.var exVarY))
      (.and (.cmp .eq (.var 3) (.precomp (.num 1))) (.cmp .eq (.var 2) (.var 3)))))
  let G1 : Formula₁ String := .forallGen exVarY
    (.imp (.and (.and A2 (.and EqY1 .top)) .top) (.pred "q" []))
  let G3 : Formula₁ String := .imp (.and (.and A1 .top) .top) (.pred "q" [])
  refine EquivHTA.of_imps (.impI ?_) (.forallGenI (fun G hG ↦ ?_) (.impI ?_))
  · -- G1 ⊢ (A1 ∧ ⊤) ∧ ⊤ → q
    have hG1 : ProvableHTA gringoOrder (Defs gringoOrder) [.and (.and A1 .top) .top, G1] G1 :=
      ProvableHTA.mem (by simp)
    have hinst := ProvableHTA.forallGenE (.precomp (.num 1)) (by
      exact ⟨⟨⟨Or.inr (Or.inr ⟨Finset.notMem_empty _, trivial, trivial⟩),
        ⟨Or.inr (Or.inr ⟨Finset.notMem_empty _,
          Or.inr (Or.inr ⟨Finset.notMem_empty _, trivial, trivial, trivial⟩)⟩), trivial⟩⟩,
        trivial⟩, trivial⟩) hG1
    have hA1 : ProvableHTA gringoOrder (Defs gringoOrder) [.and (.and A1 .top) .top, G1] A1 :=
      .andEL (.andEL (ProvableHTA.mem (F := .and (.and A1 .top) .top) (by simp)))
    have hA2_1 : ProvableHTA gringoOrder (Defs gringoOrder) [.and (.and A1 .top) .top, G1]
        (.existsGen 2
          (.and (.cmp .eq (.var 2) (.precomp (.num 1))) (.atleast idxPX Fin.elim0 (.var 2)))) := by
      refine ProvableHTA.existsGenE' (x := 1) (fun H hH ↦ ?_) (by simp [idxPX]) hA1 ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
        rcases hH with rfl | rfl <;>
          simp [A1, A2, EqY1, G1, exVarY, idxPX]
      · refine ProvableHTA.existsGenI (x := 2) (.var 1) (by trivial) ?_
        have hsub :
            (Formula₁.and (.cmp .eq (.var 2) (.precomp (.num 1)))
              (.atleast idxPX Fin.elim0 (.var 2))).substGen 2 (.var 1) =
            .and (.cmp .eq (.var 1) (.precomp (.num 1))) (.atleast idxPX Fin.elim0 (.var 1)) := by
          change Formula₁.and
            (.cmp .eq ((GenTerm.var 2).substGen 2 (.var 1))
              ((GenTerm.precomp (.num 1)).substGen 2 (.var 1)))
            ((Formula₁.atleast idxPX Fin.elim0 (.var 2)).substGen 2 (.var 1)) = _
          rw [substGen_atleast_idxPX]
          simp
        rw [hsub]
        exact ProvableHTA.mem (by simp)
    have hEq11 : ProvableHTA gringoOrder (Defs gringoOrder) [.and (.and A1 .top) .top, G1]
        (.existsGen 2 (.existsGen 3
          (.and (.cmp .eq (.var 2) (.precomp (.num 1)))
            (.and (.cmp .eq (.var 3) (.precomp (.num 1))) (.cmp .eq (.var 2) (.var 3)))))) := by
      refine ProvableHTA.existsGenI (x := 2) (.precomp (.num 1))
        (Or.inr (Or.inr ⟨Finset.notMem_empty _, trivial, trivial, trivial⟩)) ?_
      have hsub2 :
          (Formula₁.existsGen (Sym := String) 3
            (.and (.cmp .eq (.var 2) (.precomp (.num 1)))
              (.and (.cmp .eq (.var 3) (.precomp (.num 1)))
                (.cmp .eq (.var 2) (.var 3))))).substGen 2 (.precomp (.num 1)) =
          .existsGen 3
            (.and (.cmp .eq (.precomp (.num 1)) (.precomp (.num 1)))
              (.and (.cmp .eq (.var 3) (.precomp (.num 1)))
                (.cmp .eq (.precomp (.num 1)) (.var 3)))) := by
        change (if (3 : GenVar) = 2 then _ else
          Formula₁.existsGen 3
            (.and (.cmp .eq ((GenTerm.var 2).substGen 2 (.precomp (.num 1)))
                ((GenTerm.precomp (.num 1)).substGen 2 (.precomp (.num 1))))
              (.and (.cmp .eq ((GenTerm.var 3).substGen 2 (.precomp (.num 1)))
                  ((GenTerm.precomp (.num 1)).substGen 2 (.precomp (.num 1))))
                (.cmp .eq ((GenTerm.var 2).substGen 2 (.precomp (.num 1)))
                  ((GenTerm.var 3).substGen 2 (.precomp (.num 1))))))) = _
        simp [GenTerm.substGen_var_ne (by decide : (3 : GenVar) ≠ 2)]
      rw [hsub2]
      refine ProvableHTA.existsGenI (x := 3) (.precomp (.num 1)) (by trivial) ?_
      have hsub3 :
          (Formula₁.and (Sym := String) (.cmp .eq (.precomp (.num 1)) (.precomp (.num 1)))
            (.and (.cmp .eq (.var 3) (.precomp (.num 1)))
              (.cmp .eq (.precomp (.num 1)) (.var 3)))).substGen 3 (.precomp (.num 1)) =
          .and (.cmp .eq (.precomp (.num 1)) (.precomp (.num 1)))
            (.and (.cmp .eq (.precomp (.num 1)) (.precomp (.num 1)))
              (.cmp .eq (.precomp (.num 1)) (.precomp (.num 1)))) := by
        change Formula₁.and
          (.cmp .eq ((GenTerm.precomp (.num 1)).substGen 3 (.precomp (.num 1)))
            ((GenTerm.precomp (.num 1)).substGen 3 (.precomp (.num 1))))
          (.and (.cmp .eq ((GenTerm.var 3).substGen 3 (.precomp (.num 1)))
              ((GenTerm.precomp (.num 1)).substGen 3 (.precomp (.num 1))))
            (.cmp .eq ((GenTerm.precomp (.num 1)).substGen 3 (.precomp (.num 1)))
              ((GenTerm.var 3).substGen 3 (.precomp (.num 1))))) = _
        simp
      rw [hsub3]
      have hrefl : ProvableHTA gringoOrder (Defs gringoOrder) [.and (.and A1 .top) .top, G1]
          (.cmp .eq (.precomp (.num 1)) (.precomp (.num 1))) :=
        (ProvableHTA.eqRefl _).weakenNil
      exact .andI hrefl (.andI hrefl hrefl)
    have hinstSub :
        (Formula₁.imp (.and (.and A2 (.and EqY1 .top)) .top) (.pred "q" [])).substGen
          exVarY (.precomp (.num 1)) =
        .imp
          (.and
            (.and
              (.existsGen 2
                (.and (.cmp .eq (.var 2) (.precomp (.num 1)))
                  (.atleast idxPX Fin.elim0 (.var 2))))
              (.and
                (.existsGen 2 (.existsGen 3
                  (.and (.cmp .eq (.var 2) (.precomp (.num 1)))
                    (.and (.cmp .eq (.var 3) (.precomp (.num 1)))
                      (.cmp .eq (.var 2) (.var 3))))))
                .top))
            .top)
          (.pred "q" []) := by
      change Formula₁.imp
        (.and
          (.and
            (if (2 : GenVar) = exVarY then _ else
              .existsGen 2
                (.and (.cmp .eq ((GenTerm.var 2).substGen exVarY (.precomp (.num 1)))
                    ((GenTerm.var exVarY).substGen exVarY (.precomp (.num 1))))
                  ((Formula₁.atleast idxPX Fin.elim0 (.var 2)).substGen
                    exVarY (.precomp (.num 1)))))
            (.and
              (if (2 : GenVar) = exVarY then _ else
                .existsGen 2
                  (if (3 : GenVar) = exVarY then _ else
                    .existsGen 3
                      (.and (.cmp .eq ((GenTerm.var 2).substGen exVarY (.precomp (.num 1)))
                          ((GenTerm.var exVarY).substGen exVarY (.precomp (.num 1))))
                        (.and (.cmp .eq ((GenTerm.var 3).substGen exVarY (.precomp (.num 1)))
                            ((GenTerm.precomp (.num 1)).substGen exVarY (.precomp (.num 1))))
                          (.cmp .eq ((GenTerm.var 2).substGen exVarY (.precomp (.num 1)))
                            ((GenTerm.var 3).substGen exVarY (.precomp (.num 1))))))))
              .top))
          .top)
        (.pred "q" []) = _
      rw [substGen_atleast_idxPX]
      simp [exVarY, GenTerm.substGen_var_ne (by decide : (2 : GenVar) ≠ 1),
        GenTerm.substGen_var_ne (by decide : (3 : GenVar) ≠ 1)]
    rw [hinstSub] at hinst
    exact ProvableHTA.mp hinst (.andI (.andI hA2_1 (.andI hEq11 (.topI _))) (.topI _))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
    subst hG
    simp [exVarY, idxPX]
  · -- G3, ((A2 ∧ (EqY1 ∧ ⊤)) ∧ ⊤) ⊢ q
    let Γ : List (Formula₁ String) := [.and (.and A2 (.and EqY1 .top)) .top, G3]
    have hprem : ProvableHTA gringoOrder (Defs gringoOrder) Γ
        (.and (.and A2 (.and EqY1 .top)) .top) :=
      ProvableHTA.mem (by simp [Γ])
    have hA2 : ProvableHTA gringoOrder (Defs gringoOrder) Γ A2 :=
      .andEL (.andEL hprem)
    have hEqY1 : ProvableHTA gringoOrder (Defs gringoOrder) Γ EqY1 :=
      .andEL (.andER (.andEL hprem))
    have hYeq1 : ProvableHTA gringoOrder (Defs gringoOrder) Γ
        (.cmp .eq (.var exVarY) (.precomp (.num 1))) := by
      refine ProvableHTA.existsGenE' (x := 2) (fun H hH ↦ ?_) (by simp [exVarY]) hEqY1 ?_
      · simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hH
        rcases hH with rfl | rfl <;>
          simp [A1, A2, EqY1, G3, exVarY, idxPX]
      · refine ProvableHTA.existsGenE' (x := 3) (fun H hH ↦ ?_) (by simp [exVarY])
            (ProvableHTA.mem (F := .existsGen 3
              (.and (.cmp .eq (.var 2) (.var exVarY))
                (.and (.cmp .eq (.var 3) (.precomp (.num 1))) (.cmp .eq (.var 2) (.var 3)))))
              (by simp)) ?_
        · simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hH
          rcases hH with rfl | rfl | rfl <;>
            simp [A1, A2, EqY1, G3, exVarY, idxPX]
        · let Γ' : List (Formula₁ String) :=
            (.and (.cmp .eq (.var 2) (.var exVarY))
              (.and (.cmp .eq (.var 3) (.precomp (.num 1))) (.cmp .eq (.var 2) (.var 3)))) ::
            (.existsGen 3 (.and (.cmp .eq (.var 2) (.var exVarY))
              (.and (.cmp .eq (.var 3) (.precomp (.num 1))) (.cmp .eq (.var 2) (.var 3))))) :: Γ
          have hconj : ProvableHTA gringoOrder (Defs gringoOrder) Γ'
              (.and (.cmp .eq (.var 2) (.var exVarY))
                (.and (.cmp .eq (.var 3) (.precomp (.num 1))) (.cmp .eq (.var 2) (.var 3)))) :=
            ProvableHTA.mem List.mem_cons_self
          have h2Y : ProvableHTA gringoOrder (Defs gringoOrder) Γ'
              (.cmp .eq (.var 2) (.var exVarY)) :=
            .andEL hconj
          have h31 : ProvableHTA gringoOrder (Defs gringoOrder) Γ'
              (.cmp .eq (.var 3) (.precomp (.num 1))) :=
            .andEL (.andER hconj)
          have h23 : ProvableHTA gringoOrder (Defs gringoOrder) Γ' (.cmp .eq (.var 2) (.var 3)) :=
            .andER (.andER hconj)
          exact ProvableHTA.eqTrans (ProvableHTA.eqSymm h2Y) (ProvableHTA.eqTrans h23 h31)
    have hA1 : ProvableHTA gringoOrder (Defs gringoOrder) Γ A1 := by
      refine ProvableHTA.existsGenE' (x := 2) (fun H hH ↦ ?_) (by simp [A1, idxPX]) hA2 ?_
      · simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hH
        rcases hH with rfl | rfl <;> simp [A1, A2, EqY1, G3, exVarY, idxPX]
      · let Γ' : List (Formula₁ String) :=
          (.and (.cmp .eq (.var 2) (.var exVarY)) (.atleast idxPX Fin.elim0 (.var 2))) :: Γ
        have hconj : ProvableHTA gringoOrder (Defs gringoOrder) Γ'
            (.and (.cmp .eq (.var 2) (.var exVarY)) (.atleast idxPX Fin.elim0 (.var 2))) :=
          ProvableHTA.mem List.mem_cons_self
        have h2Y : ProvableHTA gringoOrder (Defs gringoOrder) Γ'
            (.cmp .eq (.var 2) (.var exVarY)) :=
          .andEL hconj
        have hatl : ProvableHTA gringoOrder (Defs gringoOrder) Γ'
            (.atleast idxPX Fin.elim0 (.var 2)) :=
          .andER hconj
        have hYeq1' : ProvableHTA gringoOrder (Defs gringoOrder) Γ'
            (.cmp .eq (.var exVarY) (.precomp (.num 1))) :=
          hYeq1.weaken fun _ hx ↦ List.mem_cons_of_mem _ hx
        have h21 : ProvableHTA gringoOrder (Defs gringoOrder) Γ'
            (.cmp .eq (.var 2) (.precomp (.num 1))) :=
          ProvableHTA.eqTrans h2Y hYeq1'
        refine ProvableHTA.existsGenI (x := 1) (.var 2) (by trivial) ?_
        have hsub :
            (Formula₁.and (.cmp .eq (.var 1) (.precomp (.num 1)))
              (.atleast idxPX Fin.elim0 (.var 1))).substGen 1 (.var 2) =
            .and (.cmp .eq (.var 2) (.precomp (.num 1))) (.atleast idxPX Fin.elim0 (.var 2)) := by
          change Formula₁.and
            (.cmp .eq ((GenTerm.var 1).substGen 1 (.var 2))
              ((GenTerm.precomp (.num 1)).substGen 1 (.var 2)))
            ((Formula₁.atleast idxPX Fin.elim0 (.var 1)).substGen 1 (.var 2)) = _
          rw [substGen_atleast_idxPX]
          simp
        rw [hsub]
        exact .andI h21 hatl
    have hG3 : ProvableHTA gringoOrder (Defs gringoOrder) Γ G3 := ProvableHTA.mem (by simp [Γ])
    exact ProvableHTA.mp hG3 (.andI (.andI hA1 (.topI _)) (.topI _))

/-- Worked example (Section 9 of `arXiv:2205.07783`): `τ*([(g3)])` and `τ*([(g3a)])` are
equivalent in `HTA + Defs`, using the defining axiom
`Atleast^{X;}_{τ^B(p(X))}(1) ↔ ∃ X τ^B(p(X))` from `Defs`. -/
theorem equivHTA_g3_g3a :
    EquivHTA gringoOrder (Defs gringoOrder)
      (tauStarProgram [ruleG3]) (tauStarProgram [ruleG3a]) := by
  simp only [tauStarProgram_cons, tauStarProgram_nil]
  refine EquivHTA.and_congr ?_ (.refl .top)
  rw [tauStarRule_g3_eq, tauStarRule_g3a_eq]
  -- Extract the Defs axiom for `idxPX` at numeral `1`
  have hdef : ProvableHTA gringoOrder (Defs gringoOrder) []
      (.iff (.atleast idxPX Fin.elim0 (.precomp (.num 1)))
        (atleastPosFormula₀ idxPX 1).toFormula₁) := by
    have hax : ProvableHTA gringoOrder (Defs gringoOrder) []
        (defAtleastSentence gringoOrder idxPX (.num 1)) :=
      .extra ⟨idxPX, .num 1, Or.inl rfl⟩
    have heq : defAtleastSentence gringoOrder idxPX (.num 1) =
        .iff (.atleast idxPX Fin.elim0 (.precomp (.num 1)))
          (atleastPosFormula₀ idxPX 1).toFormula₁ := by
      have hfun : (fun i : Fin idxPX.vs.length ↦ GenTerm.var (Sym := String) (idxPX.vs.get i)) =
          Fin.elim0 :=
        funext fun i ↦ Fin.elim0 i
      change Formula₁.iff (.atleast idxPX _ (.precomp (.num 1))) _ = _
      rw [hfun]
      rfl
    rwa [heq] at hax
  -- Compute the concrete fresh variable `b = idxPX.freshBase`
  let b : GenVar := idxPX.freshBase
  have hb_gt : 1 < b := by
    have hmem : (1 : GenVar) ∈ idxPX.formula.allGenVars := by
      have hsup : atomPX.vars.sup id + 1 = 1 := by simp [atomPX, exVarX]
      change (1 : GenVar) ∈
        (Formula₀.existsGenList (freshGenVars (atomPX.vars.sup id + 1) 1) _).allGenVars ∪ ∅
      rw [hsup]
      change (1 : GenVar) ∈ insert (1 : GenVar) (_ : Finset GenVar) ∪ ∅
      exact Finset.mem_union_left _ (Finset.mem_insert_self 1 _)
    have hle : (1 : GenVar) ≤
        (idxPX.formula.allGenVars ∪ idxPX.xs.toFinset ∪ idxPX.vs.toFinset).sup id :=
      Finset.le_sup (f := id) (Finset.mem_union_left _ (Finset.mem_union_left _ hmem))
    exact Nat.lt_succ_of_le hle
  have hb0 : b ≠ 0 := Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one hb_gt)
  have hb1 : b ≠ 1 := Nat.ne_of_gt hb_gt
  -- Explicit formula for `tauB (p(X))` as a `Formula₁`
  let bodyPX : Formula₁ String :=
    .existsGen 1 (.and (.and (.cmp .eq (.var 1) (.var exVarX)) .top) (.pred "p" [.var 1]))
  have hdef_shape : (atleastPosFormula₀ idxPX 1).toFormula₁ =
      .existsGen b
        (.and
          (.and
            (.and
              (.existsGen 1 (.and (.and (.cmp .eq (.var 1) (.var b)) .top) (.pred "p" [.var 1])))
              .top)
            .top)
          .top) := by
    have hsup : atomPX.vars.sup id + 1 = 1 := by simp [atomPX, exVarX]
    have hne10 : (1 : GenVar) ≠ exVarX := by decide
    change Formula₁.existsGen (freshTupleVar b 1 0 0)
      (.and
        (.and
          ((Formula₀.and
            (Formula₀.existsGenList (freshGenVars (atomPX.vars.sup id + 1) 1) _) .top).substGenMap
            (substVarTupleMap [exVarX] (fun _ ↦ freshTupleVar b 1 0 0))).toFormula₁
          .top)
        .top) = _
    have hfv : freshTupleVar b 1 0 0 = b := by change (b : ℕ) + 0 * 1 + 0 = b; simp
    rw [hfv, hsup]
    let σb : GenVar → GenTerm String :=
      Function.update (Function.update GenTerm.var exVarX (.var b)) 1 (.var 1)
    change Formula₁.existsGen b
      (.and
        (.and
          (.and
            (.existsGen 1
              (.and (.and (.cmp .eq (σb 1) (σb exVarX)) .top) (.pred "p" [σb 1])))
            .top)
          .top)
        .top) = _
    simp [σb, Function.update_self, Function.update_of_ne hne10.symm]
  rw [hdef_shape] at hdef
  let A1 : Formula₁ String := .existsGen 1
    (.and (.cmp .eq (.var 1) (.precomp (.num 1))) (.atleast idxPX Fin.elim0 (.var 1)))
  let G3 : Formula₁ String := .imp (.and (.and A1 .top) .top) (.pred "q" [])
  let G3a : Formula₁ String :=
    .forallGen exVarX (.imp (.and (.and bodyPX .top) .top) (.pred "q" []))
  refine EquivHTA.of_imps (.forallGenI (fun G hG ↦ ?_) (.impI ?_)) (.impI ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
    subst hG
    simp [exVarX, idxPX]
  · -- G3, ((bodyPX ∧ ⊤) ∧ ⊤) ⊢ q
    let Γ : List (Formula₁ String) := [.and (.and bodyPX .top) .top, G3]
    have hbody : ProvableHTA gringoOrder (Defs gringoOrder) Γ bodyPX :=
      .andEL (.andEL (ProvableHTA.mem (F := .and (.and bodyPX .top) .top) (by simp [Γ])))
    have hexB : ProvableHTA gringoOrder (Defs gringoOrder) Γ
        (.existsGen b
          (.and
            (.and
              (.and
                (.existsGen 1 (.and (.and (.cmp .eq (.var 1) (.var b)) .top) (.pred "p" [.var 1])))
                .top)
              .top)
            .top)) := by
      refine ProvableHTA.existsGenI (x := b) (.var exVarX)
        ⟨⟨⟨Or.inr (Or.inr ⟨by simp [exVarX], ⟨⟨trivial, trivial⟩, trivial⟩⟩),
          trivial⟩, trivial⟩, trivial⟩ ?_
      · have hsub :
            (Formula₁.and
              (.and
                (.and
                  (.existsGen 1
                    (.and (.and (.cmp .eq (.var 1) (.var b)) .top) (.pred "p" [.var 1])))
                  .top)
                .top)
              .top).substGen b (.var exVarX) =
            .and (.and (.and bodyPX .top) .top) .top := by
          change Formula₁.and (.and (.and
            (if (1 : GenVar) = b then _ else
              .existsGen 1 (.and (.and
                (.cmp .eq ((GenTerm.var 1).substGen b (.var exVarX))
                  ((GenTerm.var b).substGen b (.var exVarX)))
                .top)
                (.pred "p" [(GenTerm.var 1).substGen b (.var exVarX)]))) .top) .top) .top = _
          simp [hb1.symm, GenTerm.substGen_var_ne hb1.symm, bodyPX]
        rw [hsub]
        exact .andI (.andI (.andI hbody (.topI _)) (.topI _)) (.topI _)
    have hatl1 : ProvableHTA gringoOrder (Defs gringoOrder) Γ
        (.atleast idxPX Fin.elim0 (.precomp (.num 1))) :=
      ProvableHTA.mp (ProvableHTA.andER hdef).weakenNil hexB
    have hA1 : ProvableHTA gringoOrder (Defs gringoOrder) Γ A1 := by
      refine ProvableHTA.existsGenI (x := 1) (.precomp (.num 1)) (by trivial) ?_
      have hsub1 :
          (Formula₁.and (.cmp .eq (.var 1) (.precomp (.num 1)))
            (.atleast idxPX Fin.elim0 (.var 1))).substGen 1 (.precomp (.num 1)) =
          .and (.cmp .eq (.precomp (.num 1)) (.precomp (.num 1)))
            (.atleast idxPX Fin.elim0 (.precomp (.num 1))) := by
        change Formula₁.and
          (.cmp .eq ((GenTerm.var 1).substGen 1 (.precomp (.num 1)))
            ((GenTerm.precomp (.num 1)).substGen 1 (.precomp (.num 1))))
          ((Formula₁.atleast idxPX Fin.elim0 (.var 1)).substGen 1 (.precomp (.num 1))) = _
        rw [substGen_atleast_idxPX]
        simp
      rw [hsub1]
      exact .andI (ProvableHTA.eqRefl _).weakenNil hatl1
    have hG3 : ProvableHTA gringoOrder (Defs gringoOrder) Γ G3 := ProvableHTA.mem (by simp [Γ])
    exact ProvableHTA.mp hG3 (.andI (.andI hA1 (.topI _)) (.topI _))
  · -- G3a, ((A1 ∧ ⊤) ∧ ⊤) ⊢ q
    let Γ : List (Formula₁ String) := [.and (.and A1 .top) .top, G3a]
    have hA1 : ProvableHTA gringoOrder (Defs gringoOrder) Γ A1 :=
      .andEL (.andEL (ProvableHTA.mem (F := .and (.and A1 .top) .top) (by simp [Γ])))
    have hatl1 : ProvableHTA gringoOrder (Defs gringoOrder) Γ
        (.atleast idxPX Fin.elim0 (.precomp (.num 1))) := by
      refine ProvableHTA.existsGenE' (x := 1) (fun H hH ↦ ?_) (by simp [idxPX]) hA1 ?_
      · simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hH
        rcases hH with rfl | rfl <;> simp [A1, G3a, bodyPX, exVarX, idxPX]
      · let Γ' : List (Formula₁ String) :=
          (.and (.cmp .eq (.var 1) (.precomp (.num 1))) (.atleast idxPX Fin.elim0 (.var 1))) :: Γ
        have hconj : ProvableHTA gringoOrder (Defs gringoOrder) Γ'
            (.and (.cmp .eq (.var 1) (.precomp (.num 1))) (.atleast idxPX Fin.elim0 (.var 1))) :=
          ProvableHTA.mem List.mem_cons_self
        have h11 : ProvableHTA gringoOrder (Defs gringoOrder) Γ'
            (.cmp .eq (.var 1) (.precomp (.num 1))) := .andEL hconj
        have hatl : ProvableHTA gringoOrder (Defs gringoOrder) Γ'
            (.atleast idxPX Fin.elim0 (.var 1)) := .andER hconj
        have hsub := ProvableHTA.eqSubstGen (ord := gringoOrder) (Ax := Defs gringoOrder)
          1 (.var 1) (.precomp (.num 1)) (.atleast idxPX Fin.elim0 (.var 1)) trivial trivial
        rw [substGen_atleast_idxPX, substGen_atleast_idxPX, GenTerm.substGen_var_self,
          GenTerm.substGen_var_self] at hsub
        exact ProvableHTA.mp (ProvableHTA.mp hsub.weakenNil h11) hatl
    have hexB : ProvableHTA gringoOrder (Defs gringoOrder) Γ
        (.existsGen b
          (.and
            (.and
              (.and
                (.existsGen 1 (.and (.and (.cmp .eq (.var 1) (.var b)) .top) (.pred "p" [.var 1])))
                .top)
              .top)
            .top)) :=
      ProvableHTA.mp (ProvableHTA.andEL hdef).weakenNil hatl1
    refine ProvableHTA.existsGenE' (x := b) (fun H hH ↦ ?_) (by simp) hexB ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
      rcases hH with rfl | rfl <;>
        simp [exVarX, idxPX]
    · let Γ' : List (Formula₁ String) :=
        (.and (.and (.and
          (.existsGen 1 (.and (.and (.cmp .eq (.var 1) (.var b)) .top) (.pred "p" [.var 1])))
          .top) .top) .top) :: Γ
      have hG3a : ProvableHTA gringoOrder (Defs gringoOrder) Γ' G3a :=
        ProvableHTA.mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hinst := ProvableHTA.forallGenE (.var b) (by
        exact ⟨⟨⟨Or.inr (Or.inr ⟨by simp [hb1.symm], ⟨⟨trivial, trivial⟩, trivial⟩⟩),
          trivial⟩, trivial⟩, trivial⟩) hG3a
      have hsub : (Formula₁.imp (.and (.and bodyPX .top) .top) (.pred "q" [])).substGen
          exVarX (.var b) =
          .imp
            (.and (.and
              (.existsGen 1 (.and (.and (.cmp .eq (.var 1) (.var b)) .top) (.pred "p" [.var 1])))
              .top) .top)
            (.pred "q" []) := by
        change Formula₁.imp (.and (.and
          (if (1 : GenVar) = exVarX then _ else
            .existsGen 1 (.and (.and
              (.cmp .eq ((GenTerm.var 1).substGen exVarX (.var b))
                ((GenTerm.var exVarX).substGen exVarX (.var b)))
              .top)
              (.pred "p" [(GenTerm.var 1).substGen exVarX (.var b)]))) .top) .top)
          (.pred "q" []) = _
        simp [exVarX, GenTerm.substGen_var_ne (by decide : (1 : GenVar) ≠ 0)]
      rw [hsub] at hinst
      have hpremB : ProvableHTA gringoOrder (Defs gringoOrder) Γ'
          (.and (.and (.and
            (.existsGen 1 (.and (.and (.cmp .eq (.var 1) (.var b)) .top) (.pred "p" [.var 1])))
            .top) .top) .top) :=
        ProvableHTA.mem List.mem_cons_self
      have hbodyB : ProvableHTA gringoOrder (Defs gringoOrder) Γ'
          (.existsGen 1 (.and (.and (.cmp .eq (.var 1) (.var b)) .top) (.pred "p" [.var 1]))) :=
        .andEL (.andEL (.andEL hpremB))
      exact ProvableHTA.mp hinst (.andI (.andI hbodyB (.topI _)) (.topI _))

/-- Strong equivalence of `(g1)` and `(g3)` deduced via Theorem 3 (Section 9). -/
theorem stronglyEquiv_g1_g3 :
    StronglyEquivProgram gringoOrder [ruleG1] [ruleG3] :=
  theorem_thm3 gringoOrder [ruleG1] [ruleG3] equivHTA_g1_g3

/-- Strong equivalence of `(g3)` and `(g3a)` deduced via Theorem 3 (Section 9). -/
theorem stronglyEquiv_g3_g3a :
    StronglyEquivProgram gringoOrder [ruleG3] [ruleG3a] :=
  theorem_thm3 gringoOrder [ruleG3] [ruleG3a] equivHTA_g3_g3a

/-- Strong equivalence of `(g1)` and `(g3a)` deduced via Theorem 3 (Section 9). -/
theorem stronglyEquiv_g1_g3a :
    StronglyEquivProgram gringoOrder [ruleG1] [ruleG3a] :=
  theorem_thm3 gringoOrder [ruleG1] [ruleG3a] (EquivHTA.trans equivHTA_g1_g3 equivHTA_g3_g3a)

/-! ### Counterexample Separating `(g2)` from `(g3a)` and `(g3)` via `(bad)` (Section 1) -/

private theorem htSat_rulePA {H T : Set (PrecomputedAtom String)} (hHT : H ⊆ T) :
    HTSat H T (tauRule gringoOrder rulePA) ↔ pcAtomPA ∈ H := by
  rw [tauRule_eq_conj, htSat_conj]
  constructor
  · intro h
    have h0 := h (fun _ ↦ .inf)
    have hsub : ∀ hdom, rulePA.rule.substGlobal
        (bindTuplePartial (sortedVars rulePA.rule.globalVars) (fun _ ↦ .inf))
        hdom rulePA.pure = ⟨.basic ⟨"p", [.precomp (.sym "a")]⟩, []⟩ := fun _ ↦ rfl
    rw [hsub, tauClosedRule_basic, htSat_imp, tauBodyList_nil, htSat_conj] at h0
    have hmem : TupleValues ([.precomp (.sym "a")] : List (Term String)) [.sym "a"] := by
      rw [tupleValues_cons]
      exact ⟨.sym "a", [], rfl, (Term.mem_values_precomp _ _).2 rfl, tupleValues_nil.2 rfl⟩
    have hsat := h0.1 (htSat_top H T) ⟨[.sym "a"], hmem⟩
    rwa [htSat_atom] at hsat
  · intro hpa v
    have hsub : ∀ hdom, rulePA.rule.substGlobal
        (bindTuplePartial (sortedVars rulePA.rule.globalVars) v)
        hdom rulePA.pure = ⟨.basic ⟨"p", [.precomp (.sym "a")]⟩, []⟩ := fun _ ↦ rfl
    rw [hsub, tauClosedRule_basic, htSat_imp, tauBodyList_nil, htSat_conj, classicalSat_conj]
    constructor
    · intro _ ⟨rs, hrs⟩
      rw [tupleValues_cons] at hrs
      obtain ⟨r, rs', rfl, hr, hrs'⟩ := hrs
      rw [Term.mem_values_precomp] at hr
      rw [tupleValues_nil] at hrs'
      subst hr hrs'
      exact (htSat_atom H T _).2 hpa
    · intro _ ⟨rs, hrs⟩
      rw [tupleValues_cons] at hrs
      obtain ⟨r, rs', rfl, hr, hrs'⟩ := hrs
      rw [Term.mem_values_precomp] at hr
      rw [tupleValues_nil] at hrs'
      subst hr hrs'
      exact (classicalSat_atom T _).2 (hHT hpa)

private theorem htSat_rulePBOfQ {H T : Set (PrecomputedAtom String)} :
    HTSat H T (tauRule gringoOrder rulePBOfQ) ↔
      (pcAtomQ ∈ H → pcAtomPB ∈ H) ∧ (pcAtomQ ∈ T → pcAtomPB ∈ T) := by
  have hmemB : TupleValues ([.precomp (.sym "b")] : List (Term String)) [.sym "b"] := by
    rw [tupleValues_cons]
    exact ⟨.sym "b", [], rfl, (Term.mem_values_precomp _ _).2 rfl, tupleValues_nil.2 rfl⟩
  have hmemQ : TupleValues ([] : List (Term String)) [] := tupleValues_nil.2 rfl
  rw [tauRule_eq_conj, htSat_conj]
  constructor
  · intro h
    have h0 := h (fun _ ↦ .inf)
    have hsub : ∀ hdom, rulePBOfQ.rule.substGlobal
        (bindTuplePartial (sortedVars rulePBOfQ.rule.globalVars) (fun _ ↦ .inf))
        hdom rulePBOfQ.pure =
        ⟨.basic ⟨"p", [.precomp (.sym "b")]⟩, [.basic (.lit (.pos atomQ))]⟩ := fun _ ↦ rfl
    rw [hsub, tauClosedRule_basic, tauBodyList_basic, tauBodyList_nil, tauBasicBodyItem_pos,
      htSat_imp, htSat_binAnd, htSat_disj, classicalSat_binAnd, classicalSat_disj,
      htSat_conj, classicalSat_conj] at h0
    exact ⟨fun hq ↦ (htSat_atom H T _).1 (h0.1 ⟨⟨⟨[], hmemQ⟩, (htSat_atom H T _).2 hq⟩,
        htSat_top H T⟩ ⟨[.sym "b"], hmemB⟩),
      fun hq ↦ (classicalSat_atom T _).1 (h0.2 ⟨⟨⟨[], hmemQ⟩, (classicalSat_atom T _).2 hq⟩,
        classicalSat_top T⟩ ⟨[.sym "b"], hmemB⟩)⟩
  · rintro ⟨hH, hT⟩ v
    have hsub : ∀ hdom, rulePBOfQ.rule.substGlobal
        (bindTuplePartial (sortedVars rulePBOfQ.rule.globalVars) v)
        hdom rulePBOfQ.pure =
        ⟨.basic ⟨"p", [.precomp (.sym "b")]⟩, [.basic (.lit (.pos atomQ))]⟩ := fun _ ↦ rfl
    rw [hsub, tauClosedRule_basic, tauBodyList_basic, tauBodyList_nil, tauBasicBodyItem_pos,
      htSat_imp, htSat_binAnd, htSat_disj, classicalSat_binAnd, classicalSat_disj,
      htSat_conj, classicalSat_conj]
    constructor
    · rintro ⟨⟨⟨rs, hrs⟩, hq⟩, _⟩ ⟨rsB, hrsB⟩
      simp only [atomQ, tupleValues_nil] at hrs; subst hrs
      rw [tupleValues_cons] at hrsB
      obtain ⟨r, rs', rfl, hr, hrs'⟩ := hrsB
      rw [Term.mem_values_precomp] at hr
      rw [tupleValues_nil] at hrs'
      subst hr hrs'
      exact (htSat_atom H T _).2 (hH ((htSat_atom H T _).1 hq))
    · rintro ⟨⟨⟨rs, hrs⟩, hq⟩, _⟩ ⟨rsB, hrsB⟩
      simp only [atomQ, tupleValues_nil] at hrs; subst hrs
      rw [tupleValues_cons] at hrsB
      obtain ⟨r, rs', rfl, hr, hrs'⟩ := hrsB
      rw [Term.mem_values_precomp] at hr
      rw [tupleValues_nil] at hrs'
      subst hr hrs'
      exact (classicalSat_atom T _).2 (hT ((classicalSat_atom T _).1 hq))

private theorem htSat_ruleG3a {H T : Set (PrecomputedAtom String)} :
    HTSat H T (tauRule gringoOrder ruleG3a) ↔
      ∀ r : PrecomputedTerm String,
        (⟨"p", [r]⟩ ∈ H → pcAtomQ ∈ H) ∧ (⟨"p", [r]⟩ ∈ T → pcAtomQ ∈ T) := by
  rw [tauRule_eq_conj, htSat_conj]
  have hV := sortedVars_ruleG3a
  have hmemQ : TupleValues ([] : List (Term String)) [] := tupleValues_nil.2 rfl
  have hstep : ∀ (v : Fin (sortedVars ruleG3a.rule.globalVars).length → PrecomputedTerm String)
      (hdom : ∀ x, bindTuplePartial (sortedVars ruleG3a.rule.globalVars) v x ≠ none →
        x ∈ ruleG3a.rule.globalVars),
      let r := v ⟨0, by rw [hV]; exact Nat.zero_lt_one⟩
      HTSat H T (tauClosedRule gringoOrder
        (ruleG3a.rule.substGlobal (bindTuplePartial (sortedVars ruleG3a.rule.globalVars) v)
          hdom ruleG3a.pure)) ↔
        (⟨"p", [r]⟩ ∈ H → pcAtomQ ∈ H) ∧ (⟨"p", [r]⟩ ∈ T → pcAtomQ ∈ T) := by
    intro v hdom
    dsimp only
    have hget : bindTuplePartial (sortedVars ruleG3a.rule.globalVars) v exVarX =
        some (v ⟨0, by rw [hV]; exact Nat.zero_lt_one⟩) := by
      have h0 := bindTuplePartial_get (nodup_sortedVars ruleG3a.rule.globalVars) v
        ⟨0, by rw [hV]; exact Nat.zero_lt_one⟩
      have hgx : (sortedVars ruleG3a.rule.globalVars).get ⟨0, by rw [hV]; exact Nat.zero_lt_one⟩ =
          exVarX := by
        simp only [List.get_eq_getElem]
        have heq : (sortedVars ruleG3a.rule.globalVars)[0]'(by rw [hV]; exact Nat.zero_lt_one) =
            ([exVarX] : List GenVar)[0]'(Nat.zero_lt_one) := by congr 1
        exact heq
      rwa [hgx] at h0
    have hsub : ruleG3a.rule.substGlobal (bindTuplePartial (sortedVars ruleG3a.rule.globalVars) v)
        hdom ruleG3a.pure =
        ⟨.basic atomQ,
          [.basic (.lit (.pos ⟨"p", [.precomp (v ⟨0, by rw [hV]; exact Nat.zero_lt_one⟩)]⟩))]⟩ := by
      refine Rule.ext rfl ?_
      rw [Rule.substGlobal_body]
      have hsubVar : Term.substPartial (bindTuplePartial (sortedVars ruleG3a.rule.globalVars) v)
          (.var exVarX) = .precomp (v ⟨0, by rw [hV]; exact Nat.zero_lt_one⟩) := by
        rw [Term.substPartial_eq_subst (σ := fun _ ↦ v ⟨0, by rw [hV]; exact Nat.zero_lt_one⟩)]
        · rfl
        · intro x hx
          rw [Term.vars_var, Finset.mem_singleton] at hx
          exact hx ▸ hget
      change [BodyItem.basic (.lit (.pos ⟨"p", [Term.substPartial _ (.var exVarX)]⟩))] = _
      rw [hsubVar]
    rw [hsub, tauClosedRule_basic, tauBodyList_basic, tauBodyList_nil, tauBasicBodyItem_pos,
      htSat_imp, htSat_binAnd, htSat_disj, classicalSat_binAnd, classicalSat_disj,
      htSat_conj, classicalSat_conj]
    let r := v ⟨0, by rw [hV]; exact Nat.zero_lt_one⟩
    have hmemR : TupleValues ([.precomp r] : List (Term String)) [r] := by
      rw [tupleValues_cons]
      exact ⟨r, [], rfl, (Term.mem_values_precomp _ _).2 rfl, tupleValues_nil.2 rfl⟩
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun hp ↦ (htSat_atom H T _).1 (h1 ⟨⟨⟨[r], hmemR⟩, (htSat_atom H T _).2 hp⟩,
          htSat_top H T⟩ ⟨[], hmemQ⟩),
        fun hp ↦ (classicalSat_atom T _).1 (h2 ⟨⟨⟨[r], hmemR⟩, (classicalSat_atom T _).2 hp⟩,
          classicalSat_top T⟩ ⟨[], hmemQ⟩)⟩
    · rintro ⟨h1, h2⟩
      constructor
      · rintro ⟨⟨⟨rs, hrs⟩, hp⟩, _⟩ ⟨rsQ, hrsQ⟩
        simp only [atomQ, tupleValues_nil] at hrsQ; subst hrsQ
        rw [tupleValues_cons] at hrs
        obtain ⟨r', rs', rfl, hr', hrs'⟩ := hrs
        rw [Term.mem_values_precomp] at hr'; rw [tupleValues_nil] at hrs'; subst hr' hrs'
        exact (htSat_atom H T _).2 (h1 ((htSat_atom H T _).1 hp))
      · rintro ⟨⟨⟨rs, hrs⟩, hp⟩, _⟩ ⟨rsQ, hrsQ⟩
        simp only [atomQ, tupleValues_nil] at hrsQ; subst hrsQ
        rw [tupleValues_cons] at hrs
        obtain ⟨r', rs', rfl, hr', hrs'⟩ := hrs
        rw [Term.mem_values_precomp] at hr'; rw [tupleValues_nil] at hrs'; subst hr' hrs'
        exact (classicalSat_atom T _).2 (h2 ((classicalSat_atom T _).1 hp))
  constructor
  · intro hall r
    exact (hstep (fun _ ↦ r) _).1 (hall (fun _ ↦ r))
  · intro hall v
    exact (hstep v _).2 (hall (v ⟨0, by rw [hV]; exact Nat.zero_lt_one⟩))

/-- Worked example (Section 1 of `arXiv:2205.07783`): `{p(a), p(b), q}` is a stable model of
`(g3a) ∪ (bad)`. -/
theorem stableModel_g3a_bad :
    StableModel ({pcAtomPA, pcAtomPB, pcAtomQ} : Set (PrecomputedAtom String))
      (tauProgram gringoOrder ([ruleG3a] ++ progBad)) := by
  let I : Set (PrecomputedAtom String) := {pcAtomPA, pcAtomPB, pcAtomQ}
  rw [stableModel_iff_equilibrium]
  have hprog : ∀ (H T : Set (PrecomputedAtom String)), H ⊆ T →
      (HTSat H T (tauProgram gringoOrder ([ruleG3a] ++ progBad)) ↔
        (∀ r, (⟨"p", [r]⟩ ∈ H → pcAtomQ ∈ H) ∧ (⟨"p", [r]⟩ ∈ T → pcAtomQ ∈ T)) ∧
          pcAtomPA ∈ H ∧
          ((pcAtomQ ∈ H → pcAtomPB ∈ H) ∧ (pcAtomQ ∈ T → pcAtomPB ∈ T))) := by
    intro H T hHT
    simp only [List.cons_append, List.nil_append, progBad, tauProgram_cons, tauProgram_nil,
      htSat_binAnd, htSat_top, and_true, htSat_ruleG3a, htSat_rulePA hHT, htSat_rulePBOfQ]
  constructor
  · rw [← htSat_self_iff_classicalSat, hprog I I Set.Subset.rfl]
    refine ⟨fun _ ↦ ⟨fun _ ↦ by simp [I], fun _ ↦ by simp [I]⟩, by simp [I],
      ⟨fun _ ↦ by simp [I], fun _ ↦ by simp [I]⟩⟩
  · intro H hHI hsat
    rw [hprog H I hHI.1] at hsat
    obtain ⟨hg3a, hpa, hpb, _⟩ := hsat
    have hq : pcAtomQ ∈ H := (hg3a (.sym "a")).1 hpa
    have hpbH : pcAtomPB ∈ H := hpb hq
    have hsub : I ⊆ H := by
      intro x hx
      simp only [I, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    exact hHI.2 hsub

private theorem sortedVars_ruleG2 : sortedVars ruleG2.rule.globalVars = [exVarY] := by
  rw [globalVars_ruleG2, sortedVars_singleton]

private theorem htSat_ruleG2 {H T : Set (PrecomputedAtom String)} (hHT : H ⊆ T) :
    HTSat H T (tauRule gringoOrder ruleG2) ↔
      ∀ r : PrecomputedTerm String,
        (((∃ Δ : Finset (Fin 1 → PrecomputedTerm String),
            gringoOrder.le r (.num Δ.card) ∧ ∀ u ∈ Δ, ⟨"p", [u 0]⟩ ∈ H) ∧
          (∀ Δ : Finset (Fin 1 → PrecomputedTerm String),
            gringoOrder.lt r (.num Δ.card) → ¬ ∀ u ∈ Δ, ⟨"p", [u 0]⟩ ∈ T) ∧
          gringoOrder.le (.num 1) r) → pcAtomQ ∈ H) ∧
        (((∃ Δ : Finset (Fin 1 → PrecomputedTerm String),
            gringoOrder.le r (.num Δ.card) ∧ ∀ u ∈ Δ, ⟨"p", [u 0]⟩ ∈ T) ∧
          (∀ Δ : Finset (Fin 1 → PrecomputedTerm String),
            gringoOrder.lt r (.num Δ.card) → ¬ ∀ u ∈ Δ, ⟨"p", [u 0]⟩ ∈ T) ∧
          gringoOrder.le (.num 1) r) → pcAtomQ ∈ T) := by
  have hV := sortedVars_ruleG2
  have hmemQ : TupleValues ([] : List (Term String)) [] := tupleValues_nil.2 rfl
  have helem : ∀ (H' T' : Set (PrecomputedAtom String)) (r : PrecomputedTerm String)
      (u : Fin 1 → PrecomputedTerm String),
      let aSub : AggregateAtom String :=
        aggGeY.substPartial (bindTuplePartial (sortedVars ruleG2.rule.globalVars) (fun _ ↦ r))
          fun x hx ↦ bindTuplePartial_of_not_mem _ (by
            rw [hV]; intro hm
            simp only [aggGeY, elemPX, List.mem_singleton, exVarX, exVarY] at hx hm
            rw [hx] at hm; exact absurd hm (by decide))
      let W := sortedVars (basicBodyListVars aSub.elem.body \ aSub.elem.vars.toFinset)
      HTSat H' T' (.disj fun w : Fin W.length → PrecomputedTerm String ↦
        tauBasicBodyList gringoOrder (aSub.elem.body.map (BasicBodyItem.subst
          (bindTuple aSub.elem.vars u (bindTuple W w (fun _ ↦ .inf)))))) ↔
        ⟨"p", [u 0]⟩ ∈ H' := by
    intro H' T' r u
    dsimp only
    have hkeep : ∀ x ∈ aggGeY.elem.vars,
        bindTuplePartial (sortedVars ruleG2.rule.globalVars) (fun _ ↦ r) x = none :=
      fun x hx ↦ bindTuplePartial_of_not_mem _ (by
        rw [hV]; intro hm
        simp only [aggGeY, elemPX, List.mem_singleton, exVarX, exVarY] at hx hm
        rw [hx] at hm; exact absurd hm (by decide))
    have hbodySub : (aggGeY.substPartial (bindTuplePartial (sortedVars ruleG2.rule.globalVars)
        (fun _ ↦ r)) hkeep).elem.body = [.lit (.pos atomPX)] := by
      have hnone : bindTuplePartial (sortedVars ruleG2.rule.globalVars) (fun _ ↦ r) exVarX = none :=
        bindTuplePartial_of_not_mem _ (by rw [hV]; simp [exVarX, exVarY])
      have hsubX : Term.substPartial
          (bindTuplePartial (sortedVars ruleG2.rule.globalVars) (fun _ ↦ r)) (.var exVarX) =
          .var exVarX :=
        Term.substPartial_var_none hnone
      change [BasicBodyItem.lit (.pos ⟨"p", [Term.substPartial _ (.var exVarX)]⟩)] = _
      rw [hsubX]
      rfl
    have hWempty : sortedVars (basicBodyListVars
        (aggGeY.substPartial (bindTuplePartial (sortedVars ruleG2.rule.globalVars) (fun _ ↦ r))
          hkeep).elem.body \ elemPX.vars.toFinset) = [] := by
      rw [hbodySub]
      have hempty : basicBodyListVars ([.lit (.pos atomPX)] : List (BasicBodyItem String)) \
          elemPX.vars.toFinset = ∅ := by
        ext x
        simp [elemPX, atomPX]
      rw [hempty, sortedVars_empty]
    simp only [hbodySub, List.map_cons, List.map_nil, tauBasicBodyList_cons, tauBasicBodyList_nil,
      basicBodyItem_subst_lit, literal_subst_pos, tauBasicBodyItem_pos, htSat_disj, htSat_binAnd,
      htSat_top, and_true, htSat_atom, atom_subst_pred]
    have hbind : ∀ f : GenVar → PrecomputedTerm String,
        bindTuple [exVarX] u f exVarX = u 0 := fun f ↦
      bindTuple_get (List.nodup_singleton exVarX) u f ⟨0, Nat.zero_lt_one⟩
    constructor
    · rintro ⟨w, ⟨rs, hrs⟩, hmem⟩
      let f := bindTuple (sortedVars (basicBodyListVars
        (aggGeY.substPartial (bindTuplePartial (sortedVars ruleG2.rule.globalVars) (fun _ ↦ r))
          hkeep).elem.body \ elemPX.vars.toFinset)) w (fun _ ↦ .inf)
      have hrs1 : TupleValues [.precomp (bindTuple [exVarX] u f exVarX)] rs := hrs
      rw [hbind, tupleValues_cons] at hrs1
      obtain ⟨r', rs', rfl, hr', hrs'⟩ := hrs1
      rw [Term.mem_values_precomp] at hr'; rw [tupleValues_nil] at hrs'; subst hr' hrs'
      exact hmem
    · intro hp
      refine ⟨fun _ ↦ .inf, ⟨[u 0], ?_⟩, hp⟩
      let f : GenVar → PrecomputedTerm String := bindTuple (sortedVars (basicBodyListVars
        (aggGeY.substPartial (bindTuplePartial (sortedVars ruleG2.rule.globalVars) (fun _ ↦ r))
          hkeep).elem.body \ elemPX.vars.toFinset)) (fun _ ↦ .inf) (fun _ ↦ .inf)
      change TupleValues [.precomp (bindTuple [exVarX] u f exVarX)] [u 0]
      rw [hbind, tupleValues_cons]
      exact ⟨u 0, [], rfl, (Term.mem_values_precomp _ _).2 rfl, tupleValues_nil.2 rfl⟩
  have hstep : ∀ (v : Fin (sortedVars ruleG2.rule.globalVars).length → PrecomputedTerm String)
      (hdom : ∀ x, bindTuplePartial (sortedVars ruleG2.rule.globalVars) v x ≠ none →
        x ∈ ruleG2.rule.globalVars),
      let r := v ⟨0, by rw [hV]; exact Nat.zero_lt_one⟩
      HTSat H T (tauClosedRule gringoOrder
        (ruleG2.rule.substGlobal (bindTuplePartial (sortedVars ruleG2.rule.globalVars) v)
          hdom ruleG2.pure)) ↔
        (((∃ Δ : Finset (Fin 1 → PrecomputedTerm String),
            gringoOrder.le r (.num Δ.card) ∧ ∀ u ∈ Δ, ⟨"p", [u 0]⟩ ∈ H) ∧
          (∀ Δ : Finset (Fin 1 → PrecomputedTerm String),
            gringoOrder.lt r (.num Δ.card) → ¬ ∀ u ∈ Δ, ⟨"p", [u 0]⟩ ∈ T) ∧
          gringoOrder.le (.num 1) r) → pcAtomQ ∈ H) ∧
        (((∃ Δ : Finset (Fin 1 → PrecomputedTerm String),
            gringoOrder.le r (.num Δ.card) ∧ ∀ u ∈ Δ, ⟨"p", [u 0]⟩ ∈ T) ∧
          (∀ Δ : Finset (Fin 1 → PrecomputedTerm String),
            gringoOrder.lt r (.num Δ.card) → ¬ ∀ u ∈ Δ, ⟨"p", [u 0]⟩ ∈ T) ∧
          gringoOrder.le (.num 1) r) → pcAtomQ ∈ T) := by
    intro v hdom
    dsimp only
    let r := v ⟨0, by rw [hV]; exact Nat.zero_lt_one⟩
    have hvEq : v = fun _ ↦ r := by
      funext i
      have hi : i = ⟨0, by rw [hV]; exact Nat.zero_lt_one⟩ := by
        apply Fin.ext
        have hlt : i.val < 1 := by simpa [hV] using i.isLt
        exact Nat.lt_one_iff.1 hlt
      rw [hi]
    have hgetY : bindTuplePartial (sortedVars ruleG2.rule.globalVars) v exVarY = some r := by
      have h0 := bindTuplePartial_get (nodup_sortedVars ruleG2.rule.globalVars) v
        ⟨0, by rw [hV]; exact Nat.zero_lt_one⟩
      have hgy : (sortedVars ruleG2.rule.globalVars).get ⟨0, by rw [hV]; exact Nat.zero_lt_one⟩ =
          exVarY := by
        simp only [List.get_eq_getElem]
        have heq : (sortedVars ruleG2.rule.globalVars)[0]'(by rw [hV]; exact Nat.zero_lt_one) =
            ([exVarY] : List GenVar)[0]'(Nat.zero_lt_one) := by congr 1
        exact heq
      rwa [hgy] at h0
    have hgetY' : bindTuplePartial (sortedVars ruleG2.rule.globalVars) (fun _ ↦ r) exVarY =
        some r := by
      simpa [hvEq] using hgetY
    have hsubY : Term.substPartial
        (bindTuplePartial (sortedVars ruleG2.rule.globalVars) (fun _ ↦ r)) (.var exVarY) =
        .precomp r := by
      rw [Term.substPartial_eq_subst (σ := fun _ ↦ r)]
      · rfl
      · intro x hx
        rw [Term.vars_var, Finset.mem_singleton] at hx
        exact hx ▸ hgetY'
    have hkeep : ∀ x ∈ elemPX.vars,
        bindTuplePartial (sortedVars ruleG2.rule.globalVars) (fun _ ↦ r) x = none :=
      fun x hx ↦ bindTuplePartial_of_not_mem _ (by
        rw [hV]; intro hm
        simp only [elemPX, List.mem_singleton, exVarX, exVarY] at hx hm
        rw [hx] at hm; exact absurd hm (by decide))
    have hsubEq : ruleG2.rule.substGlobal (bindTuplePartial (sortedVars ruleG2.rule.globalVars) v)
        hdom ruleG2.pure =
        ⟨.basic atomQ,
          [.agg (aggGeY.substPartial
              (bindTuplePartial (sortedVars ruleG2.rule.globalVars) (fun _ ↦ r)) hkeep),
           .agg (aggLeY.substPartial
              (bindTuplePartial (sortedVars ruleG2.rule.globalVars) (fun _ ↦ r)) hkeep),
           .basic (.cmp ⟨.ge, .precomp r, .precomp (.num 1)⟩)]⟩ := by
      refine Rule.ext rfl ?_
      rw [Rule.substGlobal_body]
      simp only [hvEq]
      change [_, _, BodyItem.basic (.cmp ⟨.ge, Term.substPartial _ (.var exVarY),
        .precomp (.num 1)⟩)] = _
      rw [hsubY]
    have hgeVal : (aggGeY.substPartial (bindTuplePartial (sortedVars ruleG2.rule.globalVars)
        (fun _ ↦ r)) hkeep).bound.singleValue? = some r := by
      change Term.singleValue? (Term.substPartial _ (.var exVarY)) = some r
      rw [hsubY]
      rfl
    have hleVal : (aggLeY.substPartial (bindTuplePartial (sortedVars ruleG2.rule.globalVars)
        (fun _ ↦ r)) hkeep).bound.singleValue? = some r := hgeVal
    rw [hsubEq, tauClosedRule_basic, tauBodyList_agg, tauBodyList_agg, tauBodyList_basic,
      tauBodyList_nil, htSat_imp, ← htSat_self_iff_classicalSat T]
    have hcmpIff : ∀ (H' T' : Set (PrecomputedAtom String)),
        HTSat H' T' (tauBasicBodyItem gringoOrder (.cmp ⟨.ge, .precomp r, .precomp (.num 1)⟩)) ↔
          gringoOrder.le (.num 1) r := by
      intro H' T'
      rw [tauBasicBodyItem_cmp]
      split_ifs with h
      · simp only [Term.mem_values_precomp, exists_eq_left, evalCmp_ge] at h
        exact ⟨fun _ ↦ h, fun _ ↦ htSat_top H' T'⟩
      · simp only [Term.mem_values_precomp, exists_eq_left, evalCmp_ge] at h
        exact ⟨fun hb ↦ False.elim (htSat_bot H' T' hb), fun hle ↦ False.elim (h hle)⟩
    have hgeIff : ∀ (H' T' : Set (PrecomputedAtom String)),
        HTSat H' T' (tauAggAtom gringoOrder (aggGeY.substPartial
          (bindTuplePartial (sortedVars ruleG2.rule.globalVars) (fun _ ↦ r)) hkeep)) ↔
        ∃ Δ : Finset (Fin 1 → PrecomputedTerm String),
          gringoOrder.le r (.num Δ.card) ∧ ∀ u ∈ Δ, ⟨"p", [u 0]⟩ ∈ H' := by
      intro H' T'
      rw [tauAggAtom_some_ge gringoOrder hgeVal rfl, htSat_disj]
      constructor
      · rintro ⟨⟨Δ, hle⟩, hΔ⟩
        rw [htSat_conj] at hΔ
        exact ⟨Δ, hle, fun u hu ↦ (helem H' T' r u).1 (hΔ ⟨u, hu⟩)⟩
      · rintro ⟨Δ, hle, hΔ⟩
        refine ⟨⟨Δ, hle⟩, (htSat_conj _ _ _).2 fun x ↦ (helem H' T' r x.1).2 (hΔ x.1 x.2)⟩
    have hleIff : ∀ (H' : Set (PrecomputedAtom String)), H' ⊆ T →
        (HTSat H' T (tauAggAtom gringoOrder (aggLeY.substPartial
          (bindTuplePartial (sortedVars ruleG2.rule.globalVars) (fun _ ↦ r)) hkeep)) ↔
        ∀ Δ : Finset (Fin 1 → PrecomputedTerm String),
          gringoOrder.lt r (.num Δ.card) → ¬ ∀ u ∈ Δ, ⟨"p", [u 0]⟩ ∈ T) := by
      intro H' hH'T
      rw [tauAggAtom_some_le gringoOrder hleVal rfl]
      simp only [htSat_conj, htSat_neg_iff hH'T, ← htSat_self_iff_classicalSat T]
      constructor
      · intro hall Δ hlt hΔ
        exact hall ⟨Δ, hlt⟩ fun x ↦ (helem T T r x.1).2 (hΔ x.1 x.2)
      · intro hall ⟨Δ, hlt⟩ hΔ
        exact hall Δ hlt fun u hu ↦ (helem T T r u).1 (hΔ ⟨u, hu⟩)
    have hheadIff : ∀ (H' T' : Set (PrecomputedAtom String)),
        HTSat H' T' (.conj fun x : {rs : List (PrecomputedTerm String) //
            TupleValues atomQ.args rs} ↦
          .atom ⟨atomQ.pred, x.1⟩) ↔ pcAtomQ ∈ H' := by
      intro H' T'
      simp only [htSat_conj, htSat_atom]
      constructor
      · intro h; exact h ⟨[], hmemQ⟩
      · intro h ⟨rs, hrs⟩; simp only [atomQ, tupleValues_nil] at hrs; subst hrs; exact h
    simp only [← htSat_self_iff_classicalSat T, htSat_binAnd, htSat_top, and_true, hcmpIff, hgeIff,
      hleIff H hHT, hleIff T Set.Subset.rfl, hheadIff]
    rfl
  rw [tauRule_eq_conj, htSat_conj]
  constructor
  · intro hall r
    exact (hstep (fun _ ↦ r) _).1 (hall (fun _ ↦ r))
  · intro hall v
    exact (hstep v _).2 (hall (v ⟨0, by rw [hV]; exact Nat.zero_lt_one⟩))

/-- Worked example (Section 1 of `arXiv:2205.07783`): `(g2) ∪ (bad)` has no stable models. -/
theorem no_stableModel_g2_bad :
    ∀ I : Set (PrecomputedAtom String),
      ¬ StableModel I (tauProgram gringoOrder ([ruleG2] ++ progBad)) := by
  intro I hstab
  rw [stableModel_iff_equilibrium] at hstab
  obtain ⟨hmodel, hmin⟩ := hstab
  rw [← htSat_self_iff_classicalSat] at hmodel
  have hprog : ∀ (H : Set (PrecomputedAtom String)), H ⊆ I →
      (HTSat H I (tauProgram gringoOrder ([ruleG2] ++ progBad)) ↔
        HTSat H I (tauRule gringoOrder ruleG2) ∧ pcAtomPA ∈ H ∧
          ((pcAtomQ ∈ H → pcAtomPB ∈ H) ∧ (pcAtomQ ∈ I → pcAtomPB ∈ I))) := by
    intro H hHI
    simp only [List.cons_append, List.nil_append, progBad, tauProgram_cons, tauProgram_nil,
      htSat_binAnd, htSat_top, and_true, htSat_rulePA hHI, htSat_rulePBOfQ]
  have hmodel' := (hprog I Set.Subset.rfl).1 hmodel
  obtain ⟨hg2I, hpaI, hpbI, _⟩ := hmodel'
  rw [htSat_ruleG2 Set.Subset.rfl] at hg2I
  by_cases hqI : pcAtomQ ∈ I
  · -- Case 1: q ∈ I, so p(b) ∈ I; then H = {p(a)} ⊂ I is an HT-model of (g2) ∪ (bad)
    have hpbI' : pcAtomPB ∈ I := hpbI hqI
    let H : Set (PrecomputedAtom String) := {pcAtomPA}
    have hHI : H ⊂ I := by
      refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
      · rw [Set.mem_singleton_iff] at hx; exact hx ▸ hpaI
      · have hqH : pcAtomQ ∈ H := hsub hqI
        rw [Set.mem_singleton_iff] at hqH
        have hpred : ("q" : String) = "p" := congrArg PrecomputedAtom.pred hqH
        exact absurd hpred (by decide)
    refine hmin H hHI ((hprog H hHI.1).2 ⟨?_, Set.mem_singleton _, fun hqH ↦ ?_, fun _ ↦ hpbI'⟩)
    · rw [htSat_ruleG2 hHI.1]
      intro r
      refine ⟨?_, fun _ ↦ hqI⟩
      rintro ⟨⟨Δ, hleR, hΔ⟩, hleT, h1leR⟩
      -- Every tuple u ∈ Δ satisfies p(u 0) ∈ {p(a)}, so Δ ⊆ {fun _ ↦ .sym "a"} and Δ.card ≤ 1
      have hsubΔ : Δ ⊆ {fun _ : Fin 1 ↦ PrecomputedTerm.sym "a"} := by
        intro u hu
        rw [Finset.mem_singleton]
        have hmem := hΔ u hu
        rw [Set.mem_singleton_iff] at hmem
        have hargs : [u 0] = [PrecomputedTerm.sym "a"] := congrArg PrecomputedAtom.args hmem
        funext i
        have hi : i = 0 := Fin.ext (by omega)
        rw [hi]
        exact List.cons.inj hargs |>.1
      have hcard1 : Δ.card ≤ 1 := by
        calc Δ.card ≤ ({fun _ : Fin 1 ↦ PrecomputedTerm.sym "a"} : Finset _).card :=
              Finset.card_le_card hsubΔ
          _ = 1 := Finset.card_singleton _
      have hr1 : r = .num 1 := by
        let _ := (gringoOrder (Sym := String)).toLinearOrder
        have hle1 : (gringoOrder (Sym := String)).le (.num Δ.card) (.num 1) :=
          ((gringoOrder (Sym := String)).num_le_num_iff _ _).2 (by omega)
        exact le_antisymm (le_trans hleR hle1) h1leR
      subst hr1
      -- Now use Δ₂ = {fun _ ↦ .sym "a", fun _ ↦ .sym "b"} of cardinality 2 > 1 in T = I
      let uA : Fin 1 → PrecomputedTerm String := fun _ ↦ .sym "a"
      let uB : Fin 1 → PrecomputedTerm String := fun _ ↦ .sym "b"
      have hneAB : uA ≠ uB := fun h ↦ by
        have h0 : PrecomputedTerm.sym "a" = PrecomputedTerm.sym "b" := congrFun h 0
        have hs : ("a" : String) = "b" := by injection h0
        exact absurd hs (by decide)
      let Δ₂ : Finset (Fin 1 → PrecomputedTerm String) := {uA, uB}
      have hcard2 : Δ₂.card = 2 := Finset.card_pair hneAB
      have hlt2 : (gringoOrder (Sym := String)).lt (.num 1) (.num Δ₂.card) := by
        rw [hcard2]
        exact ((gringoOrder (Sym := String)).num_lt_num_iff 1 2).2 (by omega)
      exfalso
      refine hleT Δ₂ hlt2 fun u hu ↦ ?_
      simp only [Δ₂, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hpaI
      · exact hpbI'
    · rw [Set.mem_singleton_iff] at hqH
      have hpred : ("q" : String) = "p" := congrArg PrecomputedAtom.pred hqH
      exact absurd hpred (by decide)
  · -- Case 2: q ∉ I; minimality forces I = {p(a)}, which makes body of (g2) true at Y = 1
    have hIeq : I = {pcAtomPA} := by
      by_contra hne
      let H : Set (PrecomputedAtom String) := {pcAtomPA}
      have hHsub : H ⊆ I := fun x hx ↦ (Set.mem_singleton_iff.1 hx) ▸ hpaI
      have hHI : H ⊂ I := ⟨hHsub, fun hsub ↦ hne (Set.Subset.antisymm hsub hHsub)⟩
      refine hmin H hHI ((hprog H hHsub).2 ⟨?_, Set.mem_singleton _, fun hqH ↦ ?_,
        fun hq ↦ False.elim (hqI hq)⟩)
      · rw [htSat_ruleG2 hHsub]
        intro r
        refine ⟨?_, fun hT ↦ False.elim (hqI ((hg2I r).2 hT))⟩
        rintro ⟨⟨Δ, hleR, hΔ⟩, hleT, h1leR⟩
        exact False.elim (hqI ((hg2I r).2 ⟨⟨Δ, hleR, fun u hu ↦ hHsub (hΔ u hu)⟩, hleT, h1leR⟩))
      · rw [Set.mem_singleton_iff] at hqH
        have hpred : ("q" : String) = "p" := congrArg PrecomputedAtom.pred hqH
        exact absurd hpred (by decide)
    have hq1 := (hg2I (.num 1)).2 ⟨⟨{fun _ ↦ .sym "a"},
      (gringoOrder.num_le_num_iff 1 1).2 (le_refl _), fun u hu ↦ by
        rw [Finset.mem_singleton] at hu; subst hu; exact hpaI⟩,
      fun Δ hlt hΔ ↦ by
        have hsubΔ : Δ ⊆ {fun _ : Fin 1 ↦ PrecomputedTerm.sym "a"} := by
          intro u hu
          rw [Finset.mem_singleton]
          have hmem := hΔ u hu
          rw [hIeq, Set.mem_singleton_iff] at hmem
          have hargs : [u 0] = [PrecomputedTerm.sym "a"] := congrArg PrecomputedAtom.args hmem
          funext i
          have hi : i = 0 := Fin.ext (by omega)
          rw [hi]
          exact List.cons.inj hargs |>.1
        have hcard1 : Δ.card ≤ 1 := by
          calc Δ.card ≤ ({fun _ : Fin 1 ↦ PrecomputedTerm.sym "a"} : Finset _).card :=
                Finset.card_le_card hsubΔ
            _ = 1 := Finset.card_singleton _
        have hgt1 : (1 : ℤ) < Δ.card := (gringoOrder.num_lt_num_iff 1 Δ.card).1 hlt
        omega,
      (gringoOrder.num_le_num_iff 1 1).2 (le_refl _)⟩
    exact hqI hq1

/-- Worked example (Section 1 of `arXiv:2205.07783`): `(g2)` is not strongly equivalent to
`(g3a)`. -/
theorem not_stronglyEquiv_g2_g3a :
    ¬ StronglyEquivProgram gringoOrder [ruleG2] [ruleG3a] := by
  intro hse
  have hsm := (stableModel_append_iff_of_stronglyEquiv gringoOrder hse progBad
    {pcAtomPA, pcAtomPB, pcAtomQ}).2 stableModel_g3a_bad
  exact no_stableModel_g2_bad {pcAtomPA, pcAtomPB, pcAtomQ} hsm

/-- Worked example (Section 1 of `arXiv:2205.07783`): `(g2)` is not strongly equivalent to
`(g3)`. -/
theorem not_stronglyEquiv_g2_g3 :
    ¬ StronglyEquivProgram gringoOrder [ruleG2] [ruleG3] := by
  intro hse
  have h1 := (theorem_thm2 gringoOrder [ruleG2] [ruleG3]).1 hse
  have h2 := (theorem_thm2 gringoOrder [ruleG3] [ruleG3a]).1 stronglyEquiv_g3_g3a
  exact not_stronglyEquiv_g2_g3a
    ((theorem_thm2 gringoOrder [ruleG2] [ruleG3a]).2 (EquivHTInf.trans h1 h2))

/-! ### Non-Vacuity Witnesses for Lemmas 1--5 and Theorems 1--3 -/

private example :
    ProvableHTInf (∅ : Set (InfFormula (PrecomputedAtom String))) []
      (gr₀ gringoOrder (valFormula (.binOp .add (.precomp (.num 2)) (.precomp (.num 3)))
        (.precomp (.num 5)))) :=
  (lemma_prop1_single gringoOrder (.binOp .add (.precomp (.num 2)) (.precomp (.num 3))) (.num 5)
    (by rw [Term.isGround_iff]; simp)).1
    ((Term.mem_values_add _ _ _).2 ⟨2, 3, (Term.mem_values_precomp _ _).2 rfl,
      (Term.mem_values_precomp _ _).2 rfl, rfl⟩)

private example :
    EquivHTInf (∅ : Set (InfFormula (PrecomputedAtom String)))
      (gr₀ gringoOrder (tauB (.lit (.pos ⟨"p", [.precomp (.sym "a")]⟩))))
      (tauBasicBodyItem gringoOrder (.lit (.pos ⟨"p", [.precomp (.sym "a")]⟩))) :=
  lemma_prop2 gringoOrder (.lit (.pos ⟨"p", [.precomp (.sym "a")]⟩)) (by
    rw [BasicBodyItem.isGround_iff]; simp)

private example :
    EquivHTInf (grDefs gringoOrder)
      (gr₁ gringoOrder (tauStarRule ruleG1))
      ((tauRule gringoOrder ruleG1).mapAtom ExtAtom.base) :=
  theorem_thm1 gringoOrder ruleG1

private example :
    EquivHTInf (grDefs gringoOrder)
      (gr₁ gringoOrder (tauStarProgram [ruleG1]))
      (gr₁ gringoOrder (tauStarProgram [ruleG3])) :=
  (theorem_thm2 gringoOrder [ruleG1] [ruleG3]).1 stronglyEquiv_g1_g3

private example :
    ProvableHTInf (grDefs gringoOrder) []
      (gr₁ gringoOrder (.iff (tauStarProgram [ruleG1]) (tauStarProgram [ruleG3]))) :=
  lemma_gr gringoOrder (EquivHTA.iff_provable.1 equivHTA_g1_g3)

end WorkedExamples

end Papers.arxiv_2205_07783

end
