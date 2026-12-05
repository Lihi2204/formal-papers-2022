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

public import Papers.arxiv_2205_07783.HTA

/-!
# Main Results of Lifschitz (`arXiv:2205.07783`)

This module proves Lemmas 1--4 and Theorems 1--3 of Vladimir Lifschitz, "Strong Equivalence of
Logic Programs with Counting" (`arXiv:2205.07783`, Sections 9 and 10), building on Lemma 5
(`lemma_gr`) from `Papers.arxiv_2205_07783.HTA` and the unconditional `HT∞` completeness and
strong-equivalence characterization from `Papers.arxiv_2205_07783.InfinitaryHT`.

## Main results

* `Papers.arxiv_2205_07783.lemma_prop1`: Lemma 1: for a ground term tuple `ts`
  and precomputed tuple `rs` of the same length, `gr(val_ts(rs))` is provable in `HT∞` if
  `rs ∈ [ts]` and refutable otherwise.
* `Papers.arxiv_2205_07783.lemma_prop2`: Lemma 2: for a ground literal or
  comparison `L`, `gr(τ^B(L))` is equivalent to `τ(L)` in `HT∞`.
* `Papers.arxiv_2205_07783.lemma_newlemma`: Lemma 3: equivalence of grounded
  `#count` aggregate atoms with their `σ₁`-translations in `HT∞ + gr(Defs)`.
* `Papers.arxiv_2205_07783.theorem_thm1`: Theorem 1: for every pure rule `R`,
  `gr(τ*(R))` is equivalent to `τ(R)` in `HT∞ + gr(Defs)`.
* `Papers.arxiv_2205_07783.lemma_conserv`: Lemma 4: conservativity of
  `HT∞ + gr(Defs)` over `HT∞` for infinitary formulas over precomputed atoms.
* `Papers.arxiv_2205_07783.theorem_thm2`: Theorem 2: `MGC` programs `P₁, P₂`
  are strongly equivalent iff `gr(τ*(P₁))` and `gr(τ*(P₂))` are equivalent in `HT∞ + gr(Defs)`.
* `Papers.arxiv_2205_07783.theorem_thm3`: Theorem 3: equivalence of `τ*(P₁)`
  and `τ*(P₂)` in `HTA + Defs` implies strong equivalence of `P₁` and `P₂`.
-/

public section

namespace Papers.arxiv_2205_07783

section Lemmas1And2

variable {Sym : Type}

/-- Lemma 1 (`\label{prop1}`, Section 10 of `arXiv:2205.07783`; Lifschitz et al. 2019,
Proposition 1): for any ground tuple of mini-`gringo` terms `ts` and any tuple of precomputed
terms `rs` of the same length, `gr(val_ts(rs))` is provable in `HT∞` if `rs ∈ [ts]` and refutable
in `HT∞` otherwise. -/
theorem lemma_prop1 [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (ts : List (Term Sym)) (rs : List (PrecomputedTerm Sym))
    (hground : ∀ t ∈ ts, t.IsGround) (hlen : ts.length = rs.length) :
    (TupleValues ts rs →
      ProvableHTInf (∅ : Set (InfFormula (PrecomputedAtom Sym))) []
        (gr₀ ord (valTupleFormula ts (rs.map GenTerm.precomp)))) ∧
    (¬ TupleValues ts rs →
      ProvableHTInf (∅ : Set (InfFormula (PrecomputedAtom Sym))) []
        (.neg (gr₀ ord (valTupleFormula ts (rs.map GenTerm.precomp))))) := by
  have hlen' : ts.length = (rs.map (GenTerm.precomp (Sym := Sym))).length := by
    rw [List.length_map]; exact hlen
  have hts : ts.map (Term.subst (fun _ ↦ .inf)) = ts := by
    calc
      ts.map (Term.subst (fun _ ↦ .inf)) = ts.map id :=
        List.map_congr_left fun t ht ↦ Term.subst_eq_self_of_isGround (hground t ht) _
      _ = ts := List.map_id ts
  have hrs_all : ∀ ls : List (PrecomputedTerm Sym),
      (ls.map (GenTerm.precomp (Sym := Sym))).map (GenTerm.eval (fun _ ↦ .inf) (fun _ ↦ 0)) =
        ls := by
    intro ls
    induction ls with
    | nil => rfl
    | cons r ls ih => simp only [List.map_cons, GenTerm.eval_precomp, ih]
  have hrs := hrs_all rs
  have hsat : ∀ H T : Set (PrecomputedAtom Sym),
      HTSat H T (gr₀ ord (valTupleFormula ts (rs.map GenTerm.precomp))) ↔ TupleValues ts rs := by
    intro H T
    change HTSat H T (grEnv₀ ord (fun _ ↦ .inf) (fun _ ↦ 0)
      (valTupleFormula ts (rs.map GenTerm.precomp))) ↔ TupleValues ts rs
    rw [htSat_grEnv₀_valTupleFormula ord H T _ _ hlen', hts, hrs]
  constructor
  · intro hval
    exact provableHTInf_complete _ fun H T _ ↦ (hsat H T).2 hval
  · intro hnot
    refine provableHTInf_complete _ fun H T hHT ↦ ?_
    rw [htSat_neg_iff hHT, ← htSat_self_iff_classicalSat, hsat T T]
    exact hnot

/-- Single-term specialization of Lemma 1: for a ground mini-`gringo` term `t`
and precomputed term `r`, `gr(val_t(r))` is provable in `HT∞` if `r ∈ [t]` and refutable
otherwise. -/
theorem lemma_prop1_single [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (t : Term Sym) (r : PrecomputedTerm Sym) (hground : t.IsGround) :
    (r ∈ t.values →
      ProvableHTInf (∅ : Set (InfFormula (PrecomputedAtom Sym))) []
        (gr₀ ord (valFormula t (.precomp r)))) ∧
    (r ∉ t.values →
      ProvableHTInf (∅ : Set (InfFormula (PrecomputedAtom Sym))) []
        (.neg (gr₀ ord (valFormula t (.precomp r))))) := by
  have hsat : ∀ H T : Set (PrecomputedAtom Sym),
      HTSat H T (gr₀ ord (valFormula t (.precomp r))) ↔ r ∈ t.values := by
    intro H T
    change HTSat H T (grEnv₀ ord (fun _ ↦ .inf) (fun _ ↦ 0) (valFormula t (.precomp r))) ↔ _
    rw [htSat_grEnv₀_valFormula, GenTerm.eval_precomp, Term.subst_eq_self_of_isGround hground]
  constructor
  · intro hr
    exact provableHTInf_complete _ fun H T _ ↦ (hsat H T).2 hr
  · intro hnr
    refine provableHTInf_complete _ fun H T hHT ↦ ?_
    rw [htSat_neg_iff hHT, ← htSat_self_iff_classicalSat, hsat T T]
    exact hnr

/-- Lemma 2 (`\label{prop2}`, Section 10 of `arXiv:2205.07783`; Lifschitz et al. 2019,
Proposition 2): for any ground literal or ground comparison `L`, `gr(τ^B(L))` is equivalent to
`τ(L)` in `HT∞`. -/
theorem lemma_prop2 [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (L : BasicBodyItem Sym) (hground : L.IsGround) :
    EquivHTInf (∅ : Set (InfFormula (PrecomputedAtom Sym)))
      (gr₀ ord (tauB L)) (tauBasicBodyItem ord L) := by
  rw [equivHTInf_iff_htSat]
  intro H T hHT
  change HTSat H T (grEnv₀ ord (fun _ ↦ .inf) (fun _ ↦ 0) (tauB L)) ↔ _
  rw [htSat_grEnv₀_tauB ord hHT, basicBodyItem_subst_eq_self_of_isGround hground]

end Lemmas1And2

/-! ### Lemma 3 and Theorem 1 -/

section Lemma3AndTheorem1

variable {Sym : Type}

/-- General ground-bound aggregate equivalence in `HT∞ + gr(Defs)` unifying Lemma 3 and the
aggregate-atom step in Theorem 1. -/
private theorem equivHTInf_aggAtom_general [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (vs ws : List GenVar) (hnodup_v : vs.Nodup) (hnodup_w : ws.Nodup)
    (a : AggregateAtom Sym)
    (hdisj_xv : ∀ x ∈ a.elem.vars, x ∉ vs)
    (hdisj_xw : ∀ x ∈ a.elem.vars, x ∉ ws)
    (hdisj_vw : ∀ x ∈ vs, x ∉ ws)
    (hL : ∀ y ∈ basicBodyListVars a.elem.body, y ∈ a.elem.vars ∨ y ∈ vs ∨ y ∈ ws)
    (tGround : Term Sym) (htg : tGround.IsGround) (htif : tGround.IsIntervalFree)
    (v : Fin vs.length → PrecomputedTerm Sym) (cVar : GenVar)
    (idx : AggPredIndex Sym)
    (hidx_xs : idx.xs = a.elem.vars)
    (hidx_vs : idx.vs = vs)
    (hidx_form : idx.formula = Formula₀.existsGenList ws (tauBList a.elem.body))
    (aSub : AggregateAtom Sym)
    (haSub_vars : aSub.elem.vars = a.elem.vars)
    (haSub_body : aSub.elem.body =
      a.elem.body.map (BasicBodyItem.substPartial (bindTuplePartial vs v)))
    (haSub_op : aSub.op = a.op)
    (haSub_bound : aSub.bound = tGround) :
    EquivHTInf (grDefs ord)
      (gr₁ ord (.existsGen cVar
        (.and (valFormula tGround (.var cVar)).toFormula₁
          (match a.op with
            | .ge => .atleast idx (fun i ↦ .precomp (v (i.cast (by rw [hidx_vs])))) (.var cVar)
            | .le => .atmost idx (fun i ↦ .precomp (v (i.cast (by rw [hidx_vs])))) (.var cVar)))))
      ((tauAggAtom ord aSub).mapAtom ExtAtom.base) := by
  have hidx_eq : idx = {
      xs := a.elem.vars
      vs := vs
      formula := Formula₀.existsGenList ws (tauBList a.elem.body)
      nodup_xs := a.elem.nodup_vars
      nodup_vs := hnodup_v
      disjoint_xs_vs := hdisj_xv
      freeGenVars_subset := fun x hx ↦ by
        rw [Formula₀.freeGenVars_existsGenList, Finset.mem_sdiff] at hx
        have hxL := freeGenVars_tauBList_subset a.elem.body hx.1
        rcases hL x hxL with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr h2
        · exact False.elim (hx.2 (List.mem_toFinset.2 h3))
      freeIntVars_empty := by
        rw [Formula₀.freeIntVars_existsGenList]
        exact freeIntVars_tauBList_eq_empty a.elem.body
    } := by
    cases idx
    dsimp only at hidx_xs hidx_vs hidx_form
    subst hidx_xs hidx_vs hidx_form
    rfl
  subst hidx_eq
  have haSub_eq : aSub = {
      elem := {
        vars := a.elem.vars
        body := a.elem.body.map (BasicBodyItem.substPartial (bindTuplePartial vs v))
        nodup_vars := a.elem.nodup_vars
        vars_subset := fun x hx ↦
          mem_basicBodyListVars_substPartial.2
            ⟨a.elem.vars_subset x hx, bindTuplePartial_of_not_mem v (hdisj_xv x hx)⟩
      }
      op := a.op
      bound := tGround
      intervalFree := htif
    } := by
    cases aSub with
    | mk elem op bound hif =>
      cases elem with
      | mk ev eb en esub =>
        dsimp only at haSub_vars haSub_body haSub_op haSub_bound
        subst haSub_vars haSub_body haSub_op haSub_bound
        rfl
  subst haSub_eq
  let idx0 : AggPredIndex Sym := {
    xs := a.elem.vars
    vs := vs
    formula := Formula₀.existsGenList ws (tauBList a.elem.body)
    nodup_xs := a.elem.nodup_vars
    nodup_vs := hnodup_v
    disjoint_xs_vs := hdisj_xv
    freeGenVars_subset := fun x hx ↦ by
      rw [Formula₀.freeGenVars_existsGenList, Finset.mem_sdiff] at hx
      have hxL := freeGenVars_tauBList_subset a.elem.body hx.1
      rcases hL x hxL with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr h2
      · exact False.elim (hx.2 (List.mem_toFinset.2 h3))
    freeIntVars_empty := by
      rw [Formula₀.freeIntVars_existsGenList]
      exact freeIntVars_tauBList_eq_empty a.elem.body
  }
  let aSub0 : AggregateAtom Sym := {
    elem := {
      vars := a.elem.vars
      body := a.elem.body.map (BasicBodyItem.substPartial (bindTuplePartial vs v))
      nodup_vars := a.elem.nodup_vars
      vars_subset := fun x hx ↦
        mem_basicBodyListVars_substPartial.2
          ⟨a.elem.vars_subset x hx, bindTuplePartial_of_not_mem v (hdisj_xv x hx)⟩
    }
    op := a.op
    bound := tGround
    intervalFree := htif
  }
  let W' : List GenVar := sortedVars (basicBodyListVars aSub0.elem.body \ a.elem.vars.toFinset)
  have hinner : ∀ (H T : Set (PrecomputedAtom Sym)), H ⊆ T →
      ∀ (u : Fin a.elem.vars.length → PrecomputedTerm Sym),
        HTSat H T (grEnv₀ ord (bindTuple a.elem.vars u (bindTuple vs v (fun _ ↦ .inf)))
          (fun _ ↦ 0) (Formula₀.existsGenList ws (tauBList a.elem.body))) ↔
        ∃ w' : Fin W'.length → PrecomputedTerm Sym,
          HTSat H T (tauBasicBodyList ord (aSub0.elem.body.map (BasicBodyItem.subst
            (bindTuple a.elem.vars u (bindTuple W' w' (fun _ ↦ .inf)))))) := by
    intro H T hHT u
    rw [htSat_grEnv₀_existsGenList ord H T _ _ hnodup_w]
    have hmapSub : ∀ (σ : GenVar → PrecomputedTerm Sym),
        aSub0.elem.body.map (BasicBodyItem.subst σ) =
          a.elem.body.map (BasicBodyItem.subst (bindTuple vs v σ)) := fun σ ↦ by
      change (a.elem.body.map (BasicBodyItem.substPartial (bindTuplePartial vs v))).map
        (BasicBodyItem.subst σ) = _
      rw [List.map_map]
      refine List.map_congr_left fun b _ ↦ ?_
      rw [Function.comp_apply, basicBodyItem_subst_substPartial]
      exact basicBodyItem_subst_congr fun x _ ↦ bindTuplePartial_getD v σ x
    constructor
    · rintro ⟨w, hw⟩
      rw [htSat_grEnv₀_tauBList ord hHT] at hw
      refine ⟨fun i ↦ bindTuple ws w (fun _ ↦ .inf) (W'.get i), ?_⟩
      rw [hmapSub]
      have heqList :
          a.elem.body.map (BasicBodyItem.subst
            (bindTuple vs v (bindTuple a.elem.vars u
              (bindTuple W' (fun i ↦ bindTuple ws w (fun _ ↦ .inf) (W'.get i)) (fun _ ↦ .inf))))) =
          a.elem.body.map (BasicBodyItem.subst
            (bindTuple ws w (bindTuple a.elem.vars u (bindTuple vs v (fun _ ↦ .inf))))) := by
        refine List.map_congr_left fun b hb ↦ basicBodyItem_subst_congr fun y hy ↦ ?_
        have hyL : y ∈ basicBodyListVars a.elem.body := mem_basicBodyListVars.2 ⟨b, hb, hy⟩
        rcases hL y hyL with hyX | hyV | hyW
        · have hnyV : y ∉ vs := hdisj_xv y hyX
          have hnyW : y ∉ ws := hdisj_xw y hyX
          obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hyX
          rw [bindTuple_of_not_mem _ _ hnyV, bindTuple_get a.elem.nodup_vars,
            bindTuple_of_not_mem _ _ hnyW, bindTuple_get a.elem.nodup_vars]
        · have hnyX : y ∉ a.elem.vars := fun hx ↦ hdisj_xv y hx hyV
          have hnyW : y ∉ ws := hdisj_vw y hyV
          obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hyV
          rw [bindTuple_get hnodup_v, bindTuple_of_not_mem _ _ hnyW,
            bindTuple_of_not_mem _ _ hnyX, bindTuple_get hnodup_v]
        · have hnyX : y ∉ a.elem.vars := fun hx ↦ hdisj_xw y hx hyW
          have hnyV : y ∉ vs := fun hv ↦ hdisj_vw y hv hyW
          have hyW' : y ∈ W' := by
            rw [mem_sortedVars, Finset.mem_sdiff, List.mem_toFinset]
            exact ⟨mem_basicBodyListVars_substPartial.2 ⟨hyL, bindTuplePartial_of_not_mem v hnyV⟩,
              hnyX⟩
          obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hyW'
          rw [bindTuple_of_not_mem _ _ hnyV, bindTuple_of_not_mem _ _ hnyX,
            bindTuple_get (nodup_sortedVars _)]
          obtain ⟨m, hm⟩ := List.mem_iff_get.1 hyW
          rw [← hm, bindTuple_get hnodup_w, bindTuple_get hnodup_w]
      rwa [heqList]
    · rintro ⟨w', hw'⟩
      rw [hmapSub] at hw'
      refine ⟨fun i ↦ bindTuple W' w' (fun _ ↦ .inf) (ws.get i), ?_⟩
      rw [htSat_grEnv₀_tauBList ord hHT]
      have heqList :
          a.elem.body.map (BasicBodyItem.subst
            (bindTuple ws (fun i ↦ bindTuple W' w' (fun _ ↦ .inf) (ws.get i))
              (bindTuple a.elem.vars u (bindTuple vs v (fun _ ↦ .inf))))) =
          a.elem.body.map (BasicBodyItem.subst
            (bindTuple vs v (bindTuple a.elem.vars u (bindTuple W' w' (fun _ ↦ .inf))))) := by
        refine List.map_congr_left fun b hb ↦ basicBodyItem_subst_congr fun y hy ↦ ?_
        have hyL : y ∈ basicBodyListVars a.elem.body := mem_basicBodyListVars.2 ⟨b, hb, hy⟩
        rcases hL y hyL with hyX | hyV | hyW
        · have hnyV : y ∉ vs := hdisj_xv y hyX
          have hnyW : y ∉ ws := hdisj_xw y hyX
          obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hyX
          rw [bindTuple_of_not_mem _ _ hnyW, bindTuple_get a.elem.nodup_vars,
            bindTuple_of_not_mem _ _ hnyV, bindTuple_get a.elem.nodup_vars]
        · have hnyX : y ∉ a.elem.vars := fun hx ↦ hdisj_xv y hx hyV
          have hnyW : y ∉ ws := hdisj_vw y hyV
          obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hyV
          rw [bindTuple_of_not_mem _ _ hnyW, bindTuple_of_not_mem _ _ hnyX,
            bindTuple_get hnodup_v, bindTuple_get hnodup_v]
        · have hnyX : y ∉ a.elem.vars := fun hx ↦ hdisj_xw y hx hyW
          have hnyV : y ∉ vs := fun hv ↦ hdisj_vw y hv hyW
          have hyW' : y ∈ W' := by
            rw [mem_sortedVars, Finset.mem_sdiff, List.mem_toFinset]
            exact ⟨mem_basicBodyListVars_substPartial.2 ⟨hyL, bindTuplePartial_of_not_mem v hnyV⟩,
              hnyX⟩
          obtain ⟨m, rfl⟩ := List.mem_iff_get.1 hyW
          rw [bindTuple_get hnodup_w, bindTuple_of_not_mem _ _ hnyV, bindTuple_of_not_mem _ _ hnyX]
      rwa [heqList]
  cases haop : a.op with
  | ge =>
    have hstep1 : EquivHTInf (grDefs ord)
        (gr₁ ord (.existsGen cVar
          (.and (valFormula tGround (.var cVar)).toFormula₁
            (.atleast idx0 (fun i ↦ .precomp (v i)) (.var cVar)))))
        ((InfFormula.disj fun c : PrecomputedTerm Sym ↦
          .binAnd (grEnv₀ ord (Function.update (fun _ ↦ .inf) cVar c) (fun _ ↦ 0)
              (valFormula tGround (.var cVar)))
            (grEnv₀ ord (bindTuple vs v (fun _ ↦ .inf)) (fun _ ↦ 0)
              (atleastFormula₀ ord idx0 c))).mapAtom ExtAtom.base) := by
      change EquivHTInf (grDefs ord)
        (grEnv₁ ord (fun _ ↦ .inf) (fun _ ↦ 0)
          (.existsGen cVar (.and (valFormula tGround (.var cVar)).toFormula₁
            (.atleast idx0 (fun i ↦ .precomp (v i)) (.var cVar))))) _
      simp only [grEnv₁_existsGen, grEnv₁_and, grEnv₁_atleast, grEnv₁_toFormula₁, GenTerm.eval_var,
        GenTerm.eval_precomp, Function.update_self, InfFormula.mapAtom_disj,
        InfFormula.mapAtom_binAnd]
      refine EquivHTInf.disj_congr fun c ↦ EquivHTInf.binAnd_congr (.refl _) ?_
      exact equivHTInf_grDefs_atleast ord idx0 v c
    refine EquivHTInf.trans hstep1 (EquivHTInf.mono_ax (Set.empty_subset _)
      (EquivHTInf.mapAtom ExtAtom.base ((equivHTInf_iff_htSat _ _).2 fun H T hHT ↦ ?_)))
    simp only [htSat_disj, htSat_binAnd, htSat_grEnv₀_valFormula, GenTerm.eval_var,
      Function.update_self, Term.subst_eq_self_of_isGround htg,
      htSat_grEnv₀_atleastFormula₀ ord hHT]
    cases hval : tGround.singleValue? with
    | none =>
      rw [tauAggAtom_none ord hval, (Term.singleValue?_eq_none_iff htif).1 hval]
      simp
    | some c₀ =>
      rw [tauAggAtom_some_ge ord hval rfl, (Term.singleValue?_eq_some_iff htif c₀).1 hval]
      simp only [Finset.mem_singleton, exists_eq_left, htSat_disj, htSat_conj]
      constructor
      · rintro ⟨Δ, hle, hΔ⟩
        exact ⟨⟨Δ, hle⟩, fun x ↦ (hinner H T hHT x.1).1 (hΔ x.1 x.2)⟩
      · rintro ⟨⟨Δ, hle⟩, hΔ⟩
        exact ⟨Δ, hle, fun u hu ↦ (hinner H T hHT u).2 (hΔ ⟨u, hu⟩)⟩
  | le =>
    have hstep1 : EquivHTInf (grDefs ord)
        (gr₁ ord (.existsGen cVar
          (.and (valFormula tGround (.var cVar)).toFormula₁
            (.atmost idx0 (fun i ↦ .precomp (v i)) (.var cVar)))))
        ((InfFormula.disj fun c : PrecomputedTerm Sym ↦
          .binAnd (grEnv₀ ord (Function.update (fun _ ↦ .inf) cVar c) (fun _ ↦ 0)
              (valFormula tGround (.var cVar)))
            (grEnv₀ ord (bindTuple vs v (fun _ ↦ .inf)) (fun _ ↦ 0)
              (atmostFormula₀ ord idx0 c))).mapAtom ExtAtom.base) := by
      change EquivHTInf (grDefs ord)
        (grEnv₁ ord (fun _ ↦ .inf) (fun _ ↦ 0)
          (.existsGen cVar (.and (valFormula tGround (.var cVar)).toFormula₁
            (.atmost idx0 (fun i ↦ .precomp (v i)) (.var cVar))))) _
      simp only [grEnv₁_existsGen, grEnv₁_and, grEnv₁_atmost, grEnv₁_toFormula₁, GenTerm.eval_var,
        GenTerm.eval_precomp, Function.update_self, InfFormula.mapAtom_disj,
        InfFormula.mapAtom_binAnd]
      refine EquivHTInf.disj_congr fun c ↦ EquivHTInf.binAnd_congr (.refl _) ?_
      exact equivHTInf_grDefs_atmost ord idx0 v c
    refine EquivHTInf.trans hstep1 (EquivHTInf.mono_ax (Set.empty_subset _)
      (EquivHTInf.mapAtom ExtAtom.base ((equivHTInf_iff_htSat _ _).2 fun H T hHT ↦ ?_)))
    simp only [htSat_disj, htSat_binAnd, htSat_grEnv₀_valFormula, GenTerm.eval_var,
      Function.update_self, Term.subst_eq_self_of_isGround htg,
      htSat_grEnv₀_atmostFormula₀ ord hHT]
    cases hval : tGround.singleValue? with
    | none =>
      rw [tauAggAtom_none ord hval, (Term.singleValue?_eq_none_iff htif).1 hval]
      simp
    | some c₀ =>
      rw [tauAggAtom_some_le ord hval rfl, (Term.singleValue?_eq_some_iff htif c₀).1 hval]
      simp only [Finset.mem_singleton, exists_eq_left, htSat_conj, htSat_neg_iff hHT,
        ← htSat_self_iff_classicalSat T, htSat_disj]
      constructor
      · intro hall ⟨Δ, hlt⟩ hΔ
        exact hall Δ hlt fun u hu ↦ (hinner T T Set.Subset.rfl u).2 (hΔ ⟨u, hu⟩)
      · intro hall Δ hlt hΔ
        exact hall ⟨Δ, hlt⟩ fun x ↦ (hinner T T Set.Subset.rfl x.1).1 (hΔ x.1 x.2)

/-- Lemma 3 (`\label{newlemma}`, Section 10 of `arXiv:2205.07783`): for disjoint duplicate-free
lists `X = a.elem.vars`, `V = vs`, `W = ws` covering all variables in `a.elem.body`, with
`a.bound.vars ⊆ V`, and any precomputed valuation `v` of `V`, the translation `τ(A^V_v)` is
equivalent in `HT∞ + gr(Defs)` to the grounded `σ₁`-translation with `Atleast` (for `≥`) or
`Atmost` (for `≤`). -/
theorem lemma_newlemma [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (vs ws : List GenVar) (hnodup_v : vs.Nodup) (hnodup_w : ws.Nodup)
    (a : AggregateAtom Sym)
    (hdisj_xv : ∀ x ∈ a.elem.vars, x ∉ vs)
    (hdisj_xw : ∀ x ∈ a.elem.vars, x ∉ ws)
    (hdisj_vw : ∀ x ∈ vs, x ∉ ws)
    (hL : ∀ y ∈ basicBodyListVars a.elem.body, y ∈ a.elem.vars ∨ y ∈ vs ∨ y ∈ ws)
    (ht : ∀ y ∈ a.bound.vars, y ∈ vs)
    (v : Fin vs.length → PrecomputedTerm Sym) (cVar : GenVar) :
    let idx : AggPredIndex Sym := {
      xs := a.elem.vars
      vs := vs
      formula := Formula₀.existsGenList ws (tauBList a.elem.body)
      nodup_xs := a.elem.nodup_vars
      nodup_vs := hnodup_v
      disjoint_xs_vs := hdisj_xv
      freeGenVars_subset := fun x hx ↦ by
        rw [Formula₀.freeGenVars_existsGenList, Finset.mem_sdiff] at hx
        have hxL := freeGenVars_tauBList_subset a.elem.body hx.1
        rcases hL x hxL with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr h2
        · exact False.elim (hx.2 (List.mem_toFinset.2 h3))
      freeIntVars_empty := by
        rw [Formula₀.freeIntVars_existsGenList]
        exact freeIntVars_tauBList_eq_empty a.elem.body
    }
    let aSub : AggregateAtom Sym :=
      a.substPartial (bindTuplePartial vs v)
        fun x hx ↦ bindTuplePartial_of_not_mem v (hdisj_xv x hx)
    EquivHTInf (grDefs ord)
      ((tauAggAtom ord aSub).mapAtom ExtAtom.base)
      (gr₁ ord (.existsGen cVar
        (.and (valFormula (a.bound.substPartial (bindTuplePartial vs v)) (.var cVar)).toFormula₁
          (match a.op with
            | .ge => .atleast idx (fun i ↦ .precomp (v i)) (.var cVar)
            | .le => .atmost idx (fun i ↦ .precomp (v i)) (.var cVar))))) := by
  have htg : (a.bound.substPartial (bindTuplePartial vs v)).IsGround := by
    rw [Term.isGround_iff]
    ext x
    simp only [Term.mem_vars_substPartial, Finset.notMem_empty, iff_false, not_and]
    intro hx hnone
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 (ht x hx)
    rw [bindTuplePartial_get hnodup_v] at hnone
    cases hnone
  have htif := Term.isIntervalFree_substPartial (bindTuplePartial vs v) a.intervalFree
  exact EquivHTInf.symm (equivHTInf_aggAtom_general ord vs ws hnodup_v hnodup_w a hdisj_xv hdisj_xw
    hdisj_vw hL (a.bound.substPartial (bindTuplePartial vs v)) htg htif v cVar _ rfl rfl rfl _
    rfl rfl rfl rfl)

/-- Theorem 1 (`\label{thm1}`, Section 9 of `arXiv:2205.07783`): for any pure rule `R`, `gr(τ*(R))`
is equivalent to `τ(R)` in `HT∞ + gr(Defs)`. -/
theorem theorem_thm1 [DecidableEq Sym] (ord : PrecomputedOrder Sym) (R : PureRule Sym) :
    EquivHTInf (grDefs ord) (gr₁ ord (tauStarRule R)) ((tauRule ord R).mapAtom ExtAtom.base) := by
  let V := sortedVars R.rule.globalVars
  have hnodupV : V.Nodup := nodup_sortedVars R.rule.globalVars
  have hdom : ∀ (v : Fin V.length → PrecomputedTerm Sym) (x : GenVar),
      bindTuplePartial V v x ≠ none → x ∈ R.rule.globalVars := fun v x hx ↦ by
    by_contra hnot
    exact hx (bindTuplePartial_of_not_mem v fun hmem ↦ hnot (mem_sortedVars.1 hmem))
  have hbody : ∀ (v : Fin V.length → PrecomputedTerm Sym),
      EquivHTInf (grDefs ord)
        (grEnv₁ ord (bindTuple V v (fun _ ↦ .inf)) (fun _ ↦ 0) (tauStarBody R))
        ((tauBodyList ord (R.rule.substGlobal (bindTuplePartial V v) (hdom v) R.pure).body).mapAtom
          ExtAtom.base) := by
    intro v
    let ρg := bindTuple V v (fun _ ↦ .inf)
    refine equivHTInf_grEnv₁_tauStarBody ord R ρg (fun _ ↦ 0) (bindTuplePartial V v) (hdom v)
      (fun b hb ↦ ?_) (fun a ha ↦ ?_)
    · rw [grEnv₁_toFormula₁]
      refine EquivHTInf.mono_ax (Set.empty_subset _) (EquivHTInf.mapAtom ExtAtom.base ?_)
      rw [equivHTInf_iff_htSat]
      intro H T hHT
      rw [htSat_grEnv₀_tauB ord hHT, basicBodyItem_substPartial_eq_subst (σ := ρg)]
      intro x hx
      have hxV : x ∈ V := mem_sortedVars.2 (basic_vars_subset_globalVars hb hx)
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hxV
      simp only [ρg, bindTuplePartial_get hnodupV, bindTuple_get hnodupV]
    · let idx := aggPredIndexOf R a ha
      let W :=
        sortedVars ((basicBodyListVars a.elem.body \ R.rule.globalVars) \ a.elem.vars.toFinset)
      let vRes : Fin idx.vs.length → PrecomputedTerm Sym := fun i ↦ ρg (idx.vs.get i)
      let cVar := (a.bound.vars ∪ idx.vs.toFinset).sup id + 1
      let tGround := a.bound.substPartial (bindTuplePartial V v)
      have htg : tGround.IsGround := by
        rw [Term.isGround_iff]
        ext x
        simp only [tGround, Term.mem_vars_substPartial, Finset.notMem_empty, iff_false, not_and]
        intro hx hnone
        have hxV : x ∈ V := mem_sortedVars.2 (agg_bound_vars_subset_globalVars ha hx)
        obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hxV
        rw [bindTuplePartial_get hnodupV] at hnone
        cases hnone
      have htif : tGround.IsIntervalFree :=
        Term.isIntervalFree_substPartial (bindTuplePartial V v) a.intervalFree
      have hteq : tGround = a.bound.subst ρg :=
        Term.substPartial_eq_subst fun x hx ↦ by
          have hxV : x ∈ V := mem_sortedVars.2 (agg_bound_vars_subset_globalVars ha hx)
          obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hxV
          simp only [ρg, bindTuplePartial_get hnodupV, bindTuple_get hnodupV]
      have hdisj_xw : ∀ x ∈ a.elem.vars, x ∉ W := fun x hx hm ↦ by
        rw [mem_sortedVars, Finset.mem_sdiff, List.mem_toFinset] at hm
        exact hm.2 hx
      have hdisj_vw : ∀ x ∈ idx.vs, x ∉ W := fun x hx hm ↦ by
        have hxg : x ∈ R.rule.globalVars := (Finset.mem_inter.1 (mem_sortedVars.1 hx)).2
        rw [mem_sortedVars, Finset.mem_sdiff, Finset.mem_sdiff] at hm
        exact hm.1.2 hxg
      have hL : ∀ y ∈ basicBodyListVars a.elem.body, y ∈ a.elem.vars ∨ y ∈ idx.vs ∨ y ∈ W := by
        intro y hy
        by_cases hyX : y ∈ a.elem.vars
        · exact Or.inl hyX
        · by_cases hyG : y ∈ R.rule.globalVars
          · exact Or.inr (Or.inl (mem_sortedVars.2 (Finset.mem_inter.2 ⟨hy, hyG⟩)))
          · refine Or.inr (Or.inr ?_)
            rw [mem_sortedVars, Finset.mem_sdiff, Finset.mem_sdiff, List.mem_toFinset]
            exact ⟨⟨hy, hyG⟩, hyX⟩
      have hbodyEq :
          a.elem.body.map (BasicBodyItem.substPartial (bindTuplePartial V v)) =
            a.elem.body.map (BasicBodyItem.substPartial (bindTuplePartial idx.vs vRes)) := by
        refine List.map_congr_left fun b hb ↦ ?_
        have htermEq : ∀ (t : Term Sym), t.vars ⊆ basicBodyListVars a.elem.body →
            t.substPartial (bindTuplePartial V v) =
              t.substPartial (bindTuplePartial idx.vs vRes) := by
          intro t ht
          induction t with
          | precomp _ => rfl
          | var x =>
            have hxL : x ∈ basicBodyListVars a.elem.body :=
              ht (by rw [Term.vars_var]; exact Finset.mem_singleton_self x)
            change (match bindTuplePartial V v x with
                | some r => Term.precomp r | none => Term.var x) =
              (match bindTuplePartial idx.vs vRes x with
                | some r => Term.precomp r | none => Term.var x)
            by_cases hxG : x ∈ R.rule.globalVars
            · have hxV : x ∈ V := mem_sortedVars.2 hxG
              have hxvs : x ∈ idx.vs := mem_sortedVars.2 (Finset.mem_inter.2 ⟨hxL, hxG⟩)
              obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hxvs
              obtain ⟨j, hj⟩ := List.mem_iff_get.1 hxV
              rw [bindTuplePartial_get idx.nodup_vs, ← hj, bindTuplePartial_get hnodupV]
              simp only [vRes, ρg, ← hj, bindTuple_get hnodupV]
            · have hxV : x ∉ V := fun hm ↦ hxG (mem_sortedVars.1 hm)
              have hxvs : x ∉ idx.vs := fun hm ↦ hxG (Finset.mem_inter.1 (mem_sortedVars.1 hm)).2
              rw [bindTuplePartial_of_not_mem v hxV, bindTuplePartial_of_not_mem vRes hxvs]
          | binOp op t₁ t₂ ih₁ ih₂ =>
            rw [Term.vars_binOp] at ht
            have h1 := ih₁ (Finset.Subset.trans Finset.subset_union_left ht)
            have h2 := ih₂ (Finset.Subset.trans Finset.subset_union_right ht)
            exact congrArg₂ (Term.binOp op) h1 h2
        have hatomEq : ∀ (at0 : Atom Sym), at0.vars ⊆ basicBodyListVars a.elem.body →
            at0.substPartial (bindTuplePartial V v) =
              at0.substPartial (bindTuplePartial idx.vs vRes) := fun at0 hat0 ↦
          Atom.ext rfl (List.map_congr_left fun t ht ↦
            htermEq t fun x hx ↦ hat0 (by rw [atom_vars_eq]; exact mem_termListVars.2 ⟨t, ht, hx⟩))
        cases b with
        | lit l =>
          cases l with
          | pos at0 =>
            exact congrArg (BasicBodyItem.lit ∘ Literal.pos)
              (hatomEq at0 fun x hx ↦ mem_basicBodyListVars.2
                ⟨_, hb, by rw [basicBodyItem_vars_lit, literal_vars_pos]; exact hx⟩)
          | neg at0 =>
            exact congrArg (BasicBodyItem.lit ∘ Literal.neg)
              (hatomEq at0 fun x hx ↦ mem_basicBodyListVars.2
                ⟨_, hb, by rw [basicBodyItem_vars_lit, literal_vars_neg]; exact hx⟩)
          | negNeg at0 =>
            exact congrArg (BasicBodyItem.lit ∘ Literal.negNeg)
              (hatomEq at0 fun x hx ↦ mem_basicBodyListVars.2
                ⟨_, hb, by rw [basicBodyItem_vars_lit, literal_vars_negNeg]; exact hx⟩)
        | cmp c =>
          refine congrArg BasicBodyItem.cmp (Comparison.ext rfl ?_ ?_)
          · exact htermEq c.lhs fun x hx ↦ mem_basicBodyListVars.2 ⟨_, hb, by
              rw [basicBodyItem_vars_cmp, comparison_vars_eq]; exact Finset.mem_union_left _ hx⟩
          · exact htermEq c.rhs fun x hx ↦ mem_basicBodyListVars.2 ⟨_, hb, by
              rw [basicBodyItem_vars_cmp, comparison_vars_eq]; exact Finset.mem_union_right _ hx⟩
      have hgen := equivHTInf_aggAtom_general ord idx.vs W idx.nodup_vs (nodup_sortedVars _) a
        idx.disjoint_xs_vs hdisj_xw hdisj_vw hL tGround htg htif vRes cVar idx rfl rfl rfl
        (a.substPartial (bindTuplePartial V v) fun x hx ↦ by
          by_contra hne
          exact R.pure.not_mem_globalVars ha hx (hdom v x hne))
        rfl hbodyEq rfl rfl
      have hcNotBound : cVar ∉ a.bound.vars := fun hm ↦
        Nat.not_succ_le_self _ (Finset.le_sup (f := id) (Finset.mem_union_left _ hm))
      have hcNotVs : cVar ∉ idx.vs := fun hm ↦
        Nat.not_succ_le_self _
          (Finset.le_sup (f := id) (Finset.mem_union_right _ (List.mem_toFinset.2 hm)))
      have hvalEq : ∀ c : PrecomputedTerm Sym,
          EquivHTInf (grDefs ord)
            (grEnv₁ ord (Function.update ρg cVar c) (fun _ ↦ 0)
              (valFormula a.bound (.var cVar)).toFormula₁)
            (grEnv₁ ord (Function.update (fun _ ↦ .inf) cVar c) (fun _ ↦ 0)
              (valFormula tGround (.var cVar)).toFormula₁) := by
        intro c
        rw [grEnv₁_toFormula₁, grEnv₁_toFormula₁]
        refine EquivHTInf.mono_ax (Set.empty_subset _) (EquivHTInf.mapAtom ExtAtom.base ?_)
        rw [equivHTInf_iff_htSat]
        intro H T _
        rw [htSat_grEnv₀_valFormula, htSat_grEnv₀_valFormula, GenTerm.eval_var, GenTerm.eval_var,
          Function.update_self, Function.update_self, Term.subst_eq_self_of_isGround htg, hteq]
        have hcongr : a.bound.subst (Function.update ρg cVar c) = a.bound.subst ρg :=
          Term.subst_congr fun x hx ↦
            Function.update_of_ne (fun (h : x = cVar) ↦ hcNotBound (h ▸ hx)) _ _
        rw [hcongr]
      have hvEq : ∀ (c : PrecomputedTerm Sym) (i : Fin idx.vs.length),
          Function.update ρg cVar c (idx.vs.get i) = vRes i := fun c i ↦
        Function.update_of_ne (fun (h : idx.vs.get i = cVar) ↦ hcNotVs (h ▸ List.get_mem _ i)) _ _
      cases haop : a.op with
      | ge =>
        rw [tauStarAggAtom_ge R a ha haop]
        refine EquivHTInf.trans ?_ (by simpa only [haop] using hgen)
        change EquivHTInf (grDefs ord)
          (grEnv₁ ord ρg (fun _ ↦ 0)
            (.existsGen cVar (.and (valFormula a.bound (.var cVar)).toFormula₁
              (.atleast idx (fun i ↦ .var (idx.vs.get i)) (.var cVar)))))
          (grEnv₁ ord (fun _ ↦ .inf) (fun _ ↦ 0)
            (.existsGen cVar (.and (valFormula tGround (.var cVar)).toFormula₁
              (.atleast idx (fun i ↦ .precomp (vRes i)) (.var cVar)))))
        simp only [grEnv₁_existsGen, grEnv₁_and, grEnv₁_atleast, GenTerm.eval_var,
          GenTerm.eval_precomp, Function.update_self]
        refine EquivHTInf.disj_congr fun c ↦ EquivHTInf.binAnd_congr (hvalEq c) ?_
        have hfun : (fun i ↦ Function.update ρg cVar c (idx.vs.get i)) = vRes :=
          funext (hvEq c)
        rw [hfun]
        exact .refl _
      | le =>
        rw [tauStarAggAtom_le R a ha haop]
        refine EquivHTInf.trans ?_ (by simpa only [haop] using hgen)
        change EquivHTInf (grDefs ord)
          (grEnv₁ ord ρg (fun _ ↦ 0)
            (.existsGen cVar (.and (valFormula a.bound (.var cVar)).toFormula₁
              (.atmost idx (fun i ↦ .var (idx.vs.get i)) (.var cVar)))))
          (grEnv₁ ord (fun _ ↦ .inf) (fun _ ↦ 0)
            (.existsGen cVar (.and (valFormula tGround (.var cVar)).toFormula₁
              (.atmost idx (fun i ↦ .precomp (vRes i)) (.var cVar)))))
        simp only [grEnv₁_existsGen, grEnv₁_and, grEnv₁_atmost, GenTerm.eval_var,
          GenTerm.eval_precomp, Function.update_self]
        refine EquivHTInf.disj_congr fun c ↦ EquivHTInf.binAnd_congr (hvalEq c) ?_
        have hfun : (fun i ↦ Function.update ρg cVar c (idx.vs.get i)) = vRes :=
          funext (hvEq c)
        rw [hfun]
        exact .refl _
  rw [tauRule_eq_conj, InfFormula.mapAtom_conj]
  cases hhd : R.rule.head with
  | constraint =>
    rw [tauStarRule_constraint R hhd]
    refine EquivHTInf.trans
      (equivHTInf_grEnv₁_forallGenList ord (grDefs ord) (fun _ ↦ .inf) (fun _ ↦ 0) hnodupV _) ?_
    refine EquivHTInf.conj_congr fun v ↦ ?_
    have hsubHd :=
      Rule.substGlobal_head_constraint (bindTuplePartial V v) R.rule (hdom v) R.pure hhd
    have hsubEq : R.rule.substGlobal (bindTuplePartial V v) (hdom v) R.pure =
        ⟨.constraint, (R.rule.substGlobal (bindTuplePartial V v) (hdom v) R.pure).body⟩ := by
      cases he : R.rule.substGlobal (bindTuplePartial V v) (hdom v) R.pure
      rw [he] at hsubHd
      cases hsubHd
      rfl
    rw [hsubEq, tauClosedRule_constraint, grEnv₁_neg, InfFormula.mapAtom_neg]
    exact EquivHTInf.neg_congr (hbody v)
  | basic a =>
    rw [tauStarRule_basic R a hhd]
    refine EquivHTInf.trans
      (equivHTInf_grEnv₁_forallGenList ord (grDefs ord) (fun _ ↦ .inf) (fun _ ↦ 0) hnodupV _) ?_
    refine EquivHTInf.conj_congr fun v ↦ ?_
    let ρg := bindTuple V v (fun _ ↦ .inf)
    let base := (R.rule.globalVars ∪ (tauStarBody R).freeGenVars).sup id + 1
    let zs := freshGenVars base a.args.length
    have hnodupZ : zs.Nodup := nodup_freshGenVars base a.args.length
    have hzNotBody : ∀ z ∈ zs, z ∉ (tauStarBody R).freeGenVars := fun z hz hm ↦
      Nat.not_succ_le_self _ (Nat.le_trans (mem_freshGenVars_iff.1 hz).1
        (Finset.le_sup (f := id) (Finset.mem_union_right _ hm)))
    have haSubG : a.vars ⊆ R.rule.globalVars := by
      have h := head_vars_subset_globalVars R.rule
      rw [hhd, ruleHead_vars_basic] at h
      exact h
    have hzNotA : ∀ z ∈ zs, z ∉ termListVars a.args := fun z hz hm ↦
      Nat.not_succ_le_self _ (Nat.le_trans (mem_freshGenVars_iff.1 hz).1
        (Finset.le_sup (f := id) (Finset.mem_union_left _ (haSubG (by rwa [atom_vars_eq])))))
    have hlen : a.args.length = (zs.map (GenTerm.var (Sym := Sym))).length := by
      simp [zs, length_freshGenVars]
    have hsubHd := Rule.substGlobal_head_basic (bindTuplePartial V v) R.rule (hdom v) R.pure hhd
    have hsubEq : R.rule.substGlobal (bindTuplePartial V v) (hdom v) R.pure =
        ⟨.basic (a.substPartial (bindTuplePartial V v)),
          (R.rule.substGlobal (bindTuplePartial V v) (hdom v) R.pure).body⟩ := by
      cases he : R.rule.substGlobal (bindTuplePartial V v) (hdom v) R.pure
      rw [he] at hsubHd
      cases hsubHd
      rfl
    have haSubst : a.substPartial (bindTuplePartial V v) = a.subst ρg :=
      atom_substPartial_eq_subst fun x hx ↦ by
        have hxV : x ∈ V := mem_sortedVars.2 (haSubG hx)
        obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hxV
        simp only [ρg, bindTuplePartial_get hnodupV, bindTuple_get hnodupV]
    rw [hsubEq, haSubst, tauClosedRule_basic]
    refine EquivHTInf.trans
      (equivHTInf_grEnv₁_forallGenList ord (grDefs ord) ρg (fun _ ↦ 0) hnodupZ _) ?_
    have hstep1 : EquivHTInf (grDefs ord)
        (.conj fun w : Fin zs.length → PrecomputedTerm Sym ↦
          grEnv₁ ord (bindTuple zs w ρg) (fun _ ↦ 0)
            (.imp (.and (tauStarBody R) (valTupleFormula a.args (zs.map GenTerm.var)).toFormula₁)
              (.pred a.pred (zs.map GenTerm.var))))
        ((InfFormula.conj fun w : Fin zs.length → PrecomputedTerm Sym ↦
          .imp (.binAnd (tauBodyList ord
                (R.rule.substGlobal (bindTuplePartial V v) (hdom v) R.pure).body)
              (grEnv₀ ord (bindTuple zs w ρg) (fun _ ↦ 0)
                (valTupleFormula a.args (zs.map GenTerm.var))))
            (.atom ⟨a.pred, List.ofFn w⟩)).mapAtom ExtAtom.base) := by
      simp only [InfFormula.mapAtom_conj, InfFormula.mapAtom_imp, InfFormula.mapAtom_binAnd,
        InfFormula.mapAtom_atom]
      refine EquivHTInf.conj_congr fun w ↦ ?_
      simp only [grEnv₁_imp, grEnv₁_and, grEnv₁_toFormula₁, grEnv₁_pred,
        eval_map_freshGenVars zs hnodupZ]
      have hcongrB : grEnv₁ ord (bindTuple zs w ρg) (fun _ ↦ 0) (tauStarBody R) =
          grEnv₁ ord ρg (fun _ ↦ 0) (tauStarBody R) :=
        grEnv₁_congr ord (fun x hx ↦ bindTuple_of_not_mem w ρg fun hz ↦ hzNotBody x hz hx)
          (fun _ _ ↦ rfl)
      rw [hcongrB]
      exact EquivHTInf.imp_congr (EquivHTInf.binAnd_congr (hbody v) (.refl _)) (.refl _)
    refine EquivHTInf.trans hstep1 (EquivHTInf.mono_ax (Set.empty_subset _)
      (EquivHTInf.mapAtom ExtAtom.base ((equivHTInf_iff_htSat _ _).2 fun H T _ ↦ ?_)))
    simp only [htSat_conj, htSat_imp, htSat_binAnd, htSat_atom, ← htSat_self_iff_classicalSat T,
      htSat_grEnv₀_valTupleFormula ord _ _ _ _ hlen, eval_map_freshGenVars zs hnodupZ,
      map_subst_bindTuple_of_disjoint hzNotA, atom_subst_pred]
    have hcurry : ∀ (A : Prop) (P : List (PrecomputedTerm Sym) → Prop),
        (∀ w : Fin zs.length → PrecomputedTerm Sym,
          A ∧ TupleValues (a.args.map (Term.subst ρg)) (List.ofFn w) → P (List.ofFn w)) ↔
        (A → ∀ r : {rs : List (PrecomputedTerm Sym) // TupleValues (a.subst ρg).args rs},
          P r.1) := by
      intro A P
      constructor
      · intro h hA ⟨rs, hrs⟩
        rw [atom_subst_args] at hrs
        have hlenRs : rs.length = zs.length := by
          rw [length_freshGenVars, ← tupleValues_length hrs, List.length_map]
        have hof : List.ofFn (fun i : Fin zs.length ↦ rs.get (i.cast hlenRs.symm)) = rs := by
          apply List.ext_getElem
          · simp [hlenRs]
          · intro idx h1 h2; simp
        have hw := h (fun i ↦ rs.get (i.cast hlenRs.symm)) ⟨hA, hof.symm ▸ hrs⟩
        rwa [hof] at hw
      · rintro h w ⟨hA, hw⟩
        exact h hA ⟨List.ofFn w, by rw [atom_subst_args]; exact hw⟩
    rw [forall_and]
    exact and_congr (hcurry _ fun rs ↦ ⟨a.pred, rs⟩ ∈ H) (hcurry _ fun rs ↦ ⟨a.pred, rs⟩ ∈ T)
  | choice a =>
    rw [tauStarRule_choice R a hhd]
    refine EquivHTInf.trans
      (equivHTInf_grEnv₁_forallGenList ord (grDefs ord) (fun _ ↦ .inf) (fun _ ↦ 0) hnodupV _) ?_
    refine EquivHTInf.conj_congr fun v ↦ ?_
    let ρg := bindTuple V v (fun _ ↦ .inf)
    let base := (R.rule.globalVars ∪ (tauStarBody R).freeGenVars).sup id + 1
    let zs := freshGenVars base a.args.length
    have hnodupZ : zs.Nodup := nodup_freshGenVars base a.args.length
    have hzNotBody : ∀ z ∈ zs, z ∉ (tauStarBody R).freeGenVars := fun z hz hm ↦
      Nat.not_succ_le_self _ (Nat.le_trans (mem_freshGenVars_iff.1 hz).1
        (Finset.le_sup (f := id) (Finset.mem_union_right _ hm)))
    have haSubG : a.vars ⊆ R.rule.globalVars := by
      have h := head_vars_subset_globalVars R.rule
      rw [hhd, ruleHead_vars_choice] at h
      exact h
    have hzNotA : ∀ z ∈ zs, z ∉ termListVars a.args := fun z hz hm ↦
      Nat.not_succ_le_self _ (Nat.le_trans (mem_freshGenVars_iff.1 hz).1
        (Finset.le_sup (f := id) (Finset.mem_union_left _ (haSubG (by rwa [atom_vars_eq])))))
    have hlen : a.args.length = (zs.map (GenTerm.var (Sym := Sym))).length := by
      simp [zs, length_freshGenVars]
    have hsubHd := Rule.substGlobal_head_choice (bindTuplePartial V v) R.rule (hdom v) R.pure hhd
    have hsubEq : R.rule.substGlobal (bindTuplePartial V v) (hdom v) R.pure =
        ⟨.choice (a.substPartial (bindTuplePartial V v)),
          (R.rule.substGlobal (bindTuplePartial V v) (hdom v) R.pure).body⟩ := by
      cases he : R.rule.substGlobal (bindTuplePartial V v) (hdom v) R.pure
      rw [he] at hsubHd
      cases hsubHd
      rfl
    have haSubst : a.substPartial (bindTuplePartial V v) = a.subst ρg :=
      atom_substPartial_eq_subst fun x hx ↦ by
        have hxV : x ∈ V := mem_sortedVars.2 (haSubG hx)
        obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hxV
        simp only [ρg, bindTuplePartial_get hnodupV, bindTuple_get hnodupV]
    rw [hsubEq, haSubst, tauClosedRule_choice]
    refine EquivHTInf.trans
      (equivHTInf_grEnv₁_forallGenList ord (grDefs ord) ρg (fun _ ↦ 0) hnodupZ _) ?_
    have hstep1 : EquivHTInf (grDefs ord)
        (.conj fun w : Fin zs.length → PrecomputedTerm Sym ↦
          grEnv₁ ord (bindTuple zs w ρg) (fun _ ↦ 0)
            (.imp (.and (tauStarBody R) (valTupleFormula a.args (zs.map GenTerm.var)).toFormula₁)
              (.or (.pred a.pred (zs.map GenTerm.var))
                (.neg (.pred a.pred (zs.map GenTerm.var))))))
        ((InfFormula.conj fun w : Fin zs.length → PrecomputedTerm Sym ↦
          .imp (.binAnd (tauBodyList ord
                (R.rule.substGlobal (bindTuplePartial V v) (hdom v) R.pure).body)
              (grEnv₀ ord (bindTuple zs w ρg) (fun _ ↦ 0)
                (valTupleFormula a.args (zs.map GenTerm.var))))
            (.binOr (.atom ⟨a.pred, List.ofFn w⟩) (.neg (.atom ⟨a.pred, List.ofFn w⟩)))).mapAtom
          ExtAtom.base) := by
      simp only [InfFormula.mapAtom_conj, InfFormula.mapAtom_imp, InfFormula.mapAtom_binAnd,
        InfFormula.mapAtom_binOr, InfFormula.mapAtom_neg, InfFormula.mapAtom_atom]
      refine EquivHTInf.conj_congr fun w ↦ ?_
      simp only [grEnv₁_imp, grEnv₁_and, grEnv₁_or, grEnv₁_neg, grEnv₁_toFormula₁, grEnv₁_pred,
        eval_map_freshGenVars zs hnodupZ]
      have hcongrB : grEnv₁ ord (bindTuple zs w ρg) (fun _ ↦ 0) (tauStarBody R) =
          grEnv₁ ord ρg (fun _ ↦ 0) (tauStarBody R) :=
        grEnv₁_congr ord (fun x hx ↦ bindTuple_of_not_mem w ρg fun hz ↦ hzNotBody x hz hx)
          (fun _ _ ↦ rfl)
      rw [hcongrB]
      exact EquivHTInf.imp_congr (EquivHTInf.binAnd_congr (hbody v) (.refl _)) (.refl _)
    refine EquivHTInf.trans hstep1 (EquivHTInf.mono_ax (Set.empty_subset _)
      (EquivHTInf.mapAtom ExtAtom.base ((equivHTInf_iff_htSat _ _).2 fun H T hHT ↦ ?_)))
    simp only [htSat_conj, htSat_imp, htSat_binAnd, htSat_binOr, htSat_atom, htSat_neg_iff hHT,
      ← htSat_self_iff_classicalSat T,
      htSat_grEnv₀_valTupleFormula ord _ _ _ _ hlen, eval_map_freshGenVars zs hnodupZ,
      map_subst_bindTuple_of_disjoint hzNotA, atom_subst_pred]
    have hcurry : ∀ (A : Prop) (P : List (PrecomputedTerm Sym) → Prop),
        (∀ w : Fin zs.length → PrecomputedTerm Sym,
          A ∧ TupleValues (a.args.map (Term.subst ρg)) (List.ofFn w) → P (List.ofFn w)) ↔
        (A → ∀ r : {rs : List (PrecomputedTerm Sym) // TupleValues (a.subst ρg).args rs},
          P r.1) := by
      intro A P
      constructor
      · intro h hA ⟨rs, hrs⟩
        rw [atom_subst_args] at hrs
        have hlenRs : rs.length = zs.length := by
          rw [length_freshGenVars, ← tupleValues_length hrs, List.length_map]
        have hof : List.ofFn (fun i : Fin zs.length ↦ rs.get (i.cast hlenRs.symm)) = rs := by
          apply List.ext_getElem
          · simp [hlenRs]
          · intro idx h1 h2; simp
        have hw := h (fun i ↦ rs.get (i.cast hlenRs.symm)) ⟨hA, hof.symm ▸ hrs⟩
        rwa [hof] at hw
      · rintro h w ⟨hA, hw⟩
        exact h hA ⟨List.ofFn w, by rw [atom_subst_args]; exact hw⟩
    rw [forall_and]
    exact and_congr
      (hcurry _ fun rs ↦ ⟨a.pred, rs⟩ ∈ H ∨ ⟨a.pred, rs⟩ ∉ T)
      (hcurry _ fun rs ↦ ⟨a.pred, rs⟩ ∈ T ∨ HTSat T T (.neg (.atom ⟨a.pred, rs⟩)))

/-- Program-level consequence of Theorem 1: for any `MGC` program `P`, `gr(τ*(P))` is equivalent to
`τ(P)` in `HT∞ + gr(Defs)`. -/
theorem equivHTInf_tauStarProgram [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (P : MGCProgram Sym) :
    EquivHTInf (grDefs ord) (gr₁ ord (tauStarProgram P))
      ((tauProgram ord P).mapAtom ExtAtom.base) := by
  induction P with
  | nil =>
    simp only [tauStarProgram_nil, gr₁_top, tauProgram_nil, InfFormula.mapAtom_top]
    exact .refl .top
  | cons R Rs ih =>
    simp only [tauStarProgram_cons, gr₁_and, tauProgram_cons, InfFormula.mapAtom_binAnd]
    exact EquivHTInf.binAnd_congr (theorem_thm1 ord R) ih

end Lemma3AndTheorem1

/-! ### Lemma 4, Theorem 2, and Theorem 3 -/

section MainTheorems2And3

variable {Sym : Type}

/-- Syntactic atom substitution eliminating `Atleast` and `Atmost` atoms in favor of their
defining grounded `σ₀`-formulas (Section 10 proof of Lemma 4). -/
private def elimExt [DecidableEq Sym] (ord : PrecomputedOrder Sym) :
    ExtAtom Sym → InfFormula (PrecomputedAtom Sym)
  | .base a => .atom a
  | .atleast idx v r =>
    grEnv₀ ord (bindTuple idx.vs v (fun _ ↦ .inf)) (fun _ ↦ 0) (atleastFormula₀ ord idx r)
  | .atmost idx v r =>
    grEnv₀ ord (bindTuple idx.vs v (fun _ ↦ .inf)) (fun _ ↦ 0) (atmostFormula₀ ord idx r)

/-- Lemma 4 (`\label{conserv}`, Section 10 of `arXiv:2205.07783`): conservativity of
`HT∞ + gr(Defs)` over `HT∞`. Every infinitary propositional formula over precomputed atoms that is
provable in `HT∞ + gr(Defs)` is already provable in `HT∞`. -/
theorem lemma_conserv [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (F : InfFormula (PrecomputedAtom Sym))
    (h : ProvableHTInf (grDefs ord) [] (F.mapAtom ExtAtom.base)) :
    ProvableHTInf (∅ : Set (InfFormula (PrecomputedAtom Sym))) [] F := by
  have hsub := ProvableHTInf.substAtom (Ax' := (∅ : Set (InfFormula (PrecomputedAtom Sym))))
    (elimExt ord) (fun A hA ↦ ?_) h
  · rw [InfFormula.substAtom_mapAtom] at hsub
    have hid : (fun a : PrecomputedAtom Sym ↦ elimExt ord (ExtAtom.base a)) = InfFormula.atom := rfl
    rw [hid, InfFormula.substAtom_id] at hsub
    simpa only [List.map_nil] using hsub
  · obtain ⟨G, ⟨idx, r, rfl | rfl⟩, rfl⟩ := hA
    · have heq := equivHTInf_grEnv₁_forallGenList ord (∅ : Set (InfFormula (ExtAtom Sym)))
        (fun _ ↦ .inf) (fun _ ↦ 0) idx.nodup_vs
        (.iff (.atleast idx (fun i ↦ .var (idx.vs.get i)) (.precomp r))
          (atleastFormula₀ ord idx r).toFormula₁)
      have hback := ProvableHTInf.substAtom (Ax' := (∅ : Set (InfFormula (PrecomputedAtom Sym))))
        (elimExt ord) (fun _ hmem ↦ False.elim hmem) heq.mpr
      simp only [List.map_nil, InfFormula.substAtom_imp, InfFormula.substAtom_conj] at hback
      refine ProvableHTInf.mp hback (.conjI fun v ↦ ?_)
      simp only [grEnv₁_iff, grEnv₁_atleast, grEnv₁_toFormula₁, GenTerm.eval_var,
        GenTerm.eval_precomp, bindTuple_get idx.nodup_vs, InfFormula.substAtom_iff,
        InfFormula.substAtom_atom, InfFormula.substAtom_mapAtom]
      have hid : (fun a : PrecomputedAtom Sym ↦ elimExt ord (ExtAtom.base a)) =
          InfFormula.atom := rfl
      rw [hid, InfFormula.substAtom_id]
      exact (EquivHTInf.refl _).to_provable
    · have heq := equivHTInf_grEnv₁_forallGenList ord (∅ : Set (InfFormula (ExtAtom Sym)))
        (fun _ ↦ .inf) (fun _ ↦ 0) idx.nodup_vs
        (.iff (.atmost idx (fun i ↦ .var (idx.vs.get i)) (.precomp r))
          (atmostFormula₀ ord idx r).toFormula₁)
      have hback := ProvableHTInf.substAtom (Ax' := (∅ : Set (InfFormula (PrecomputedAtom Sym))))
        (elimExt ord) (fun _ hmem ↦ False.elim hmem) heq.mpr
      simp only [List.map_nil, InfFormula.substAtom_imp, InfFormula.substAtom_conj] at hback
      refine ProvableHTInf.mp hback (.conjI fun v ↦ ?_)
      simp only [grEnv₁_iff, grEnv₁_atmost, grEnv₁_toFormula₁, GenTerm.eval_var,
        GenTerm.eval_precomp, bindTuple_get idx.nodup_vs, InfFormula.substAtom_iff,
        InfFormula.substAtom_atom, InfFormula.substAtom_mapAtom]
      have hid : (fun a : PrecomputedAtom Sym ↦ elimExt ord (ExtAtom.base a)) =
          InfFormula.atom := rfl
      rw [hid, InfFormula.substAtom_id]
      exact (EquivHTInf.refl _).to_provable

/-- Theorem 2 (`\label{thm2}`, Section 9 of `arXiv:2205.07783`): two `MGC` programs `P₁` and `P₂`
are strongly equivalent if and only if `gr(τ*(P₁))` and `gr(τ*(P₂))` are equivalent in
`HT∞ + gr(Defs)`. -/
theorem theorem_thm2 [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (P₁ P₂ : MGCProgram Sym) :
    StronglyEquivProgram ord P₁ P₂ ↔
      EquivHTInf (grDefs ord) (gr₁ ord (tauStarProgram P₁)) (gr₁ ord (tauStarProgram P₂)) := by
  have h1 := equivHTInf_tauStarProgram ord P₁
  have h2 := equivHTInf_tauStarProgram ord P₂
  rw [stronglyEquivProgram_iff, stronglyEquivFormula_iff_equivHTInf]
  constructor
  · intro h
    have hmap : EquivHTInf (grDefs ord)
        ((tauProgram ord P₁).mapAtom ExtAtom.base) ((tauProgram ord P₂).mapAtom ExtAtom.base) :=
      EquivHTInf.mono_ax (Set.empty_subset _) (EquivHTInf.mapAtom ExtAtom.base h)
    exact EquivHTInf.trans h1 (EquivHTInf.trans hmap (EquivHTInf.symm h2))
  · intro h
    have htau : EquivHTInf (grDefs ord)
        ((tauProgram ord P₁).mapAtom ExtAtom.base) ((tauProgram ord P₂).mapAtom ExtAtom.base) :=
      EquivHTInf.trans (EquivHTInf.symm h1) (EquivHTInf.trans h h2)
    have hprov : ProvableHTInf (grDefs ord) []
        (((tauProgram ord P₁).iff (tauProgram ord P₂)).mapAtom ExtAtom.base) := by
      rw [InfFormula.mapAtom_iff]
      exact htau.to_provable
    exact EquivHTInf.of_provable (lemma_conserv ord _ hprov)

/-- Theorem 3 (`\label{thm3}`, Section 9 of `arXiv:2205.07783`): for any `MGC` programs `P₁` and
`P₂`, if `τ*(P₁)` and `τ*(P₂)` are equivalent in `HTA + Defs`, then `P₁` and `P₂` are strongly
equivalent. -/
theorem theorem_thm3 [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (P₁ P₂ : MGCProgram Sym)
    (h : EquivHTA ord (Defs ord) (tauStarProgram P₁) (tauStarProgram P₂)) :
    StronglyEquivProgram ord P₁ P₂ :=
  (theorem_thm2 ord P₁ P₂).2 (equivHTA_imp_equivHTInf ord h)

end MainTheorems2And3

end Papers.arxiv_2205_07783

end
