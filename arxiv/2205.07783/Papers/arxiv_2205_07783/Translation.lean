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

public import Papers.arxiv_2205_07783.TargetLanguage
import Mathlib.Tactic.Linarith

/-!
# Value Formulas `val_t(u)` and Basic Body Translation `τ^B`

This module formalizes the value formulas `val_t(u)` (Lifschitz, Lühne, and Schaub 2019, Section 6)
and the basic body translation `τ^B` (Section 6 of Lifschitz, `arXiv:2205.07783`) into `σ₀`, along
with their variable-containment properties and HT-satisfaction characterizations under grounding.

## Main definitions

* `Papers.arxiv_2205_07783.valFormula`, `valTupleFormula`, `freshGenVars`: value formulas for
  mini-`gringo` terms and term tuples over `σ₀`.
* `Papers.arxiv_2205_07783.tauB`, `tauBList`: translation `τ^B` of literals, comparisons, and
  lists of basic body items into `σ₀`.

## Main results

* `Papers.arxiv_2205_07783.htSat_grEnv₀_valFormula`, `htSat_grEnv₀_valTupleFormula`:
  HT-satisfaction characterization of grounded `val_t(u)` and tuple value formulas.
* `Papers.arxiv_2205_07783.htSat_grEnv₀_tauB`, `htSat_grEnv₀_tauBList`:
  HT-satisfaction characterization of grounded `τ^B` for literals, comparisons, and conjunctions.
-/

public section

namespace Papers.arxiv_2205_07783

/-! ### Value Formulas `val_t(u)` and Body Translation `τ^B` (Section 6) -/

section ValAndTauB

variable {Sym : Type}

/-- Fresh integer variable strictly greater than all integer variables occurring in `u`. -/
@[expose] def GenTerm.freshIntVar (u : GenTerm Sym) : IntVar :=
  u.intVars.sup id + 1

/-- The `σ₀`-formula `val_t(u)` expressing that `u` is one of the values of mini-`gringo` term `t`
(Lifschitz, Lühne, and Schaub 2019, Section 6; Section 6 of `arXiv:2205.07783`). -/
@[expose] def valFormula : Term Sym → GenTerm Sym → Formula₀ Sym
  | .precomp r, u => .cmp .eq u (.precomp r)
  | .var x, u => .cmp .eq u (.var x)
  | .binOp .add t₁ t₂, u =>
    let i := u.freshIntVar
    let j := i + 1
    .existsInt i (.existsInt j
      (.and (valFormula t₁ (.ofInt (.var i)))
        (.and (valFormula t₂ (.ofInt (.var j)))
          (.cmp .eq u (.ofInt (.add (.var i) (.var j)))))))
  | .binOp .sub t₁ t₂, u =>
    let i := u.freshIntVar
    let j := i + 1
    .existsInt i (.existsInt j
      (.and (valFormula t₁ (.ofInt (.var i)))
        (.and (valFormula t₂ (.ofInt (.var j)))
          (.cmp .eq u (.ofInt (.sub (.var i) (.var j)))))))
  | .binOp .mul t₁ t₂, u =>
    let i := u.freshIntVar
    let j := i + 1
    .existsInt i (.existsInt j
      (.and (valFormula t₁ (.ofInt (.var i)))
        (.and (valFormula t₂ (.ofInt (.var j)))
          (.cmp .eq u (.ofInt (.mul (.var i) (.var j)))))))
  | .binOp .div t₁ t₂, u =>
    let i := u.freshIntVar
    let j := i + 1
    let q := i + 2
    let r := i + 3
    let remCond : Formula₀ Sym :=
      .or
        (.and (.cmp .gt (.ofInt (.var j)) (.ofInt (.num 0)))
          (.and (.cmp .le (.ofInt (.num 0)) (.ofInt (.var r)))
            (.cmp .lt (.ofInt (.var r)) (.ofInt (.var j)))))
        (.and (.cmp .lt (.ofInt (.var j)) (.ofInt (.num 0)))
          (.and (.cmp .lt (.ofInt (.var j)) (.ofInt (.var r)))
            (.cmp .le (.ofInt (.var r)) (.ofInt (.num 0)))))
    .existsInt i (.existsInt j (.existsInt q (.existsInt r
      (.and (valFormula t₁ (.ofInt (.var i)))
        (.and (valFormula t₂ (.ofInt (.var j)))
          (.and (.cmp .eq (.ofInt (.var i)) (.ofInt (.add (.mul (.var j) (.var q)) (.var r))))
            (.and remCond (.cmp .eq u (.ofInt (.var q))))))))))
  | .binOp .mod t₁ t₂, u =>
    let i := u.freshIntVar
    let j := i + 1
    let q := i + 2
    let r := i + 3
    let remCond : Formula₀ Sym :=
      .or
        (.and (.cmp .gt (.ofInt (.var j)) (.ofInt (.num 0)))
          (.and (.cmp .le (.ofInt (.num 0)) (.ofInt (.var r)))
            (.cmp .lt (.ofInt (.var r)) (.ofInt (.var j)))))
        (.and (.cmp .lt (.ofInt (.var j)) (.ofInt (.num 0)))
          (.and (.cmp .lt (.ofInt (.var j)) (.ofInt (.var r)))
            (.cmp .le (.ofInt (.var r)) (.ofInt (.num 0)))))
    .existsInt i (.existsInt j (.existsInt q (.existsInt r
      (.and (valFormula t₁ (.ofInt (.var i)))
        (.and (valFormula t₂ (.ofInt (.var j)))
          (.and (.cmp .eq (.ofInt (.var i)) (.ofInt (.add (.mul (.var j) (.var q)) (.var r))))
            (.and remCond (.cmp .eq u (.ofInt (.var r))))))))))
  | .binOp .interval t₁ t₂, u =>
    let i := u.freshIntVar
    let j := i + 1
    let k := i + 2
    .existsInt i (.existsInt j (.existsInt k
      (.and (valFormula t₁ (.ofInt (.var i)))
        (.and (valFormula t₂ (.ofInt (.var j)))
          (.and (.cmp .le (.ofInt (.var i)) (.ofInt (.var k)))
            (.and (.cmp .le (.ofInt (.var k)) (.ofInt (.var j)))
              (.cmp .eq u (.ofInt (.var k)))))))))

/-- Value formula `val_t(Z)` for tuples of mini-`gringo` terms and target general terms. -/
@[expose] def valTupleFormula : List (Term Sym) → List (GenTerm Sym) → Formula₀ Sym
  | [], _ => .top
  | _, [] => .top
  | t :: ts, u :: us => .and (valFormula t u) (valTupleFormula ts us)

theorem freeGenVars_valFormula_subset (t : Term Sym) (u : GenTerm Sym) :
    (valFormula t u).freeGenVars ⊆ t.vars ∪ u.genVars := by
  induction t generalizing u with
  | precomp r =>
    simp [valFormula]
  | var x =>
    intro y hy
    simp only [valFormula, Formula₀.freeGenVars_cmp, Term.vars_var, GenTerm.genVars_var,
      Finset.mem_union] at hy ⊢
    exact hy.symm
  | binOp op t₁ t₂ ih₁ ih₂ =>
    cases op with
    | add | sub | mul =>
      intro y hy
      simp only [valFormula, Formula₀.freeGenVars_existsInt, Formula₀.freeGenVars_and,
        Formula₀.freeGenVars_cmp, GenTerm.genVars_ofInt, Finset.union_empty,
        Finset.mem_union] at hy
      simp only [Term.vars_binOp, Finset.mem_union]
      rcases hy with hy1 | (hy2 | hyu)
      · have h1 := ih₁ _ hy1
        simp only [GenTerm.genVars_ofInt, Finset.union_empty] at h1
        exact Or.inl (Or.inl h1)
      · have h2 := ih₂ _ hy2
        simp only [GenTerm.genVars_ofInt, Finset.union_empty] at h2
        exact Or.inl (Or.inr h2)
      · exact Or.inr hyu
    | div | mod =>
      intro y hy
      simp only [valFormula, Formula₀.freeGenVars_existsInt, Formula₀.freeGenVars_and,
        Formula₀.freeGenVars_or, Formula₀.freeGenVars_cmp, GenTerm.genVars_ofInt,
        Finset.union_empty, Finset.empty_union, Finset.mem_union] at hy
      simp only [Term.vars_binOp, Finset.mem_union]
      rcases hy with hy1 | (hy2 | hyu)
      · have h1 := ih₁ _ hy1
        simp only [GenTerm.genVars_ofInt, Finset.union_empty] at h1
        exact Or.inl (Or.inl h1)
      · have h2 := ih₂ _ hy2
        simp only [GenTerm.genVars_ofInt, Finset.union_empty] at h2
        exact Or.inl (Or.inr h2)
      · exact Or.inr hyu
    | interval =>
      intro y hy
      simp only [valFormula, Formula₀.freeGenVars_existsInt, Formula₀.freeGenVars_and,
        Formula₀.freeGenVars_cmp, GenTerm.genVars_ofInt, Finset.union_empty,
        Finset.empty_union, Finset.mem_union] at hy
      simp only [Term.vars_binOp, Finset.mem_union]
      rcases hy with hy1 | (hy2 | hyu)
      · have h1 := ih₁ _ hy1
        simp only [GenTerm.genVars_ofInt, Finset.union_empty] at h1
        exact Or.inl (Or.inl h1)
      · have h2 := ih₂ _ hy2
        simp only [GenTerm.genVars_ofInt, Finset.union_empty] at h2
        exact Or.inl (Or.inr h2)
      · exact Or.inr hyu

theorem freeIntVars_valFormula_subset (t : Term Sym) (u : GenTerm Sym) :
    (valFormula t u).freeIntVars ⊆ u.intVars := by
  induction t generalizing u with
  | precomp r => simp [valFormula]
  | var x => simp [valFormula]
  | binOp op t₁ t₂ ih₁ ih₂ =>
    cases op with
    | add | sub | mul =>
      intro v hv
      simp only [valFormula, Formula₀.freeIntVars_existsInt, Formula₀.freeIntVars_and,
        Formula₀.freeIntVars_cmp, GenTerm.intVars_ofInt, Finset.mem_erase, Finset.mem_union] at hv
      obtain ⟨hne1, hne2, hbody⟩ := hv
      rcases hbody with h1 | (h2 | (hu | hterm))
      · exact False.elim (hne1 (Finset.mem_singleton.1 (ih₁ _ h1)))
      · exact False.elim (hne2 (Finset.mem_singleton.1 (ih₂ _ h2)))
      · exact hu
      · rcases Finset.mem_union.1 hterm with hvi | hvj
        · exact False.elim (hne1 (Finset.mem_singleton.1 hvi))
        · exact False.elim (hne2 (Finset.mem_singleton.1 hvj))
    | div | mod =>
      intro v hv
      simp only [valFormula, Formula₀.freeIntVars_existsInt, Formula₀.freeIntVars_and,
        Formula₀.freeIntVars_or, Formula₀.freeIntVars_cmp, GenTerm.intVars_ofInt,
        Finset.mem_erase, Finset.mem_union] at hv
      obtain ⟨hne1, hne2, hne3, hne4, hbody⟩ := hv
      rcases hbody with h1 | (h2 | ((hvi | hmul) | (hrem | (hu | hlast))))
      · exact False.elim (hne1 (Finset.mem_singleton.1 (ih₁ _ h1)))
      · exact False.elim (hne2 (Finset.mem_singleton.1 (ih₂ _ h2)))
      · exact False.elim (hne1 (Finset.mem_singleton.1 hvi))
      · rcases Finset.mem_union.1 hmul with hjq | hvr
        · rcases Finset.mem_union.1 hjq with hvj | hvq
          · exact False.elim (hne2 (Finset.mem_singleton.1 hvj))
          · exact False.elim (hne3 (Finset.mem_singleton.1 hvq))
        · exact False.elim (hne4 (Finset.mem_singleton.1 hvr))
      · rcases hrem with ((hvj | h0) | ((h0' | hvr) | (hvr' | hvj'))) |
            ((hvj | h0) | ((hvj' | hvr) | (hvr' | h0')))
        · exact False.elim (hne2 (Finset.mem_singleton.1 hvj))
        · exact False.elim (Finset.notMem_empty v h0)
        · exact False.elim (Finset.notMem_empty v h0')
        · exact False.elim (hne4 (Finset.mem_singleton.1 hvr))
        · exact False.elim (hne4 (Finset.mem_singleton.1 hvr'))
        · exact False.elim (hne2 (Finset.mem_singleton.1 hvj'))
        · exact False.elim (hne2 (Finset.mem_singleton.1 hvj))
        · exact False.elim (Finset.notMem_empty v h0)
        · exact False.elim (hne2 (Finset.mem_singleton.1 hvj'))
        · exact False.elim (hne4 (Finset.mem_singleton.1 hvr))
        · exact False.elim (hne4 (Finset.mem_singleton.1 hvr'))
        · exact False.elim (Finset.notMem_empty v h0')
      · exact hu
      · first
        | exact False.elim (hne3 (Finset.mem_singleton.1 hlast))
        | exact False.elim (hne4 (Finset.mem_singleton.1 hlast))
    | interval =>
      intro v hv
      simp only [valFormula, Formula₀.freeIntVars_existsInt, Formula₀.freeIntVars_and,
        Formula₀.freeIntVars_cmp, GenTerm.intVars_ofInt, Finset.mem_erase, Finset.mem_union] at hv
      obtain ⟨hne1, hne2, hne3, hbody⟩ := hv
      rcases hbody with h1 | (h2 | ((hvi | hvk) | ((hvk' | hvj) | (hu | hvk''))))
      · exact False.elim (hne1 (Finset.mem_singleton.1 (ih₁ _ h1)))
      · exact False.elim (hne2 (Finset.mem_singleton.1 (ih₂ _ h2)))
      · exact False.elim (hne1 (Finset.mem_singleton.1 hvi))
      · exact False.elim (hne3 (Finset.mem_singleton.1 hvk))
      · exact False.elim (hne3 (Finset.mem_singleton.1 hvk'))
      · exact False.elim (hne2 (Finset.mem_singleton.1 hvj))
      · exact hu
      · exact False.elim (hne3 (Finset.mem_singleton.1 hvk''))

/-- Generate `n` consecutive fresh general variables starting at `base`. -/
@[expose] def freshGenVars (base : ℕ) (n : ℕ) : List GenVar :=
  (List.range n).map (base + ·)

theorem length_freshGenVars (base n : ℕ) : (freshGenVars base n).length = n := by
  simp [freshGenVars]

theorem nodup_freshGenVars (base n : ℕ) : (freshGenVars base n).Nodup := by
  unfold freshGenVars
  exact List.nodup_range.map (fun _ _ h ↦ Nat.add_left_cancel h)

theorem mem_freshGenVars_iff {base n x : ℕ} :
    x ∈ freshGenVars base n ↔ base ≤ x ∧ x < base + n := by
  simp only [freshGenVars, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨Nat.le_add_right base k, Nat.add_lt_add_left hk base⟩
  · rintro ⟨hle, hlt⟩
    exact ⟨x - base, by omega, by omega⟩

/-- Translation `τ^B` on a literal or comparison into a `σ₀`-formula (Section 6). -/
@[expose] def tauB : BasicBodyItem Sym → Formula₀ Sym
  | .lit (.pos a) =>
    let base := a.vars.sup id + 1
    let zs := freshGenVars base a.args.length
    Formula₀.existsGenList zs
      (.and (valTupleFormula a.args (zs.map GenTerm.var)) (.pred a.pred (zs.map GenTerm.var)))
  | .lit (.neg a) =>
    let base := a.vars.sup id + 1
    let zs := freshGenVars base a.args.length
    Formula₀.existsGenList zs
      (.and (valTupleFormula a.args (zs.map GenTerm.var))
        (.neg (.pred a.pred (zs.map GenTerm.var))))
  | .lit (.negNeg a) =>
    let base := a.vars.sup id + 1
    let zs := freshGenVars base a.args.length
    Formula₀.existsGenList zs
      (.and (valTupleFormula a.args (zs.map GenTerm.var))
        (.neg (.neg (.pred a.pred (zs.map GenTerm.var)))))
  | .cmp c =>
    let base := c.vars.sup id + 1
    let z₁ := base
    let z₂ := base + 1
    .existsGen z₁ (.existsGen z₂
      (.and (valFormula c.lhs (.var z₁))
        (.and (valFormula c.rhs (.var z₂)) (.cmp c.op (.var z₁) (.var z₂)))))

/-- Translation `τ^B` on a conjunction (list) of literals and comparisons. -/
@[expose] def tauBList : List (BasicBodyItem Sym) → Formula₀ Sym
  | [] => .top
  | b :: bs => .and (tauB b) (tauBList bs)

theorem freeGenVars_valTupleFormula_subset (ts : List (Term Sym)) (zs : List GenVar) :
    (valTupleFormula ts (zs.map GenTerm.var)).freeGenVars ⊆ termListVars ts ∪ zs.toFinset := by
  induction ts generalizing zs with
  | nil => simp [valTupleFormula]
  | cons t ts ih =>
    cases zs with
    | nil => simp [valTupleFormula]
    | cons z zs' =>
      intro x hx
      simp only [List.map_cons, valTupleFormula, Formula₀.freeGenVars_and, Finset.mem_union] at hx
      simp only [termListVars_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      rcases hx with h1 | h2
      · have h1' := freeGenVars_valFormula_subset t (.var z) h1
        simp only [GenTerm.genVars_var, Finset.mem_union, Finset.mem_singleton] at h1'
        rcases h1' with ht | rfl
        · exact Or.inl (Or.inl ht)
        · exact Or.inr (Or.inl rfl)
      · have h2' := ih zs' h2
        simp only [Finset.mem_union] at h2'
        rcases h2' with hts | hzs
        · exact Or.inl (Or.inr hts)
        · exact Or.inr (Or.inr hzs)

theorem freeIntVars_valTupleFormula_eq_empty (ts : List (Term Sym)) (zs : List GenVar) :
    (valTupleFormula ts (zs.map GenTerm.var)).freeIntVars = ∅ := by
  induction ts generalizing zs with
  | nil => rfl
  | cons t ts ih =>
    cases zs with
    | nil => rfl
    | cons z zs' =>
      simp only [List.map_cons, valTupleFormula, Formula₀.freeIntVars_and, ih, Finset.union_empty]
      have hsub := freeIntVars_valFormula_subset t (.var z)
      simp only [GenTerm.intVars_var, Finset.subset_empty] at hsub
      exact hsub

theorem freeGenVars_foldr_var (zs : List GenVar) :
    (zs.map (GenTerm.var (Sym := Sym))).foldr (fun t acc ↦ t.genVars ∪ acc) ∅ = zs.toFinset := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [List.map_cons, List.foldr_cons, ih]
    simp only [GenTerm.genVars_var, List.toFinset_cons, Finset.singleton_union]

theorem freeIntVars_foldr_var (zs : List GenVar) :
    (zs.map (GenTerm.var (Sym := Sym))).foldr (fun t acc ↦ t.intVars ∪ acc) ∅ = ∅ := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [List.map_cons, List.foldr_cons, ih]
    simp only [GenTerm.intVars_var, Finset.empty_union]

theorem freeGenVars_tauB_subset (b : BasicBodyItem Sym) : (tauB b).freeGenVars ⊆ b.vars := by
  cases b with
  | lit l =>
    have hcore : ∀ (a : Atom Sym),
        let base := a.vars.sup id + 1
        let zs := freshGenVars base a.args.length
        ((valTupleFormula a.args (zs.map GenTerm.var)).freeGenVars ∪
          (zs.map (GenTerm.var (Sym := Sym))).foldr (fun t acc ↦ t.genVars ∪ acc) ∅) \
          zs.toFinset ⊆ a.vars := by
      intro a
      dsimp only
      rw [freeGenVars_foldr_var, atom_vars_eq]
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_union] at hx
      rcases hx.1 with hval | hzs
      · have hv := freeGenVars_valTupleFormula_subset a.args _ hval
        rw [Finset.mem_union] at hv
        exact hv.resolve_right hx.2
      · exact False.elim (hx.2 hzs)
    cases l with
    | pos a =>
      simpa only [tauB, Formula₀.freeGenVars_existsGenList, Formula₀.freeGenVars_and,
        Formula₀.freeGenVars_pred, basicBodyItem_vars_lit, literal_vars_pos] using hcore a
    | neg a =>
      simpa only [tauB, Formula₀.freeGenVars_existsGenList, Formula₀.freeGenVars_and,
        Formula₀.freeGenVars_neg, Formula₀.freeGenVars_pred, basicBodyItem_vars_lit,
        literal_vars_neg] using hcore a
    | negNeg a =>
      simpa only [tauB, Formula₀.freeGenVars_existsGenList, Formula₀.freeGenVars_and,
        Formula₀.freeGenVars_neg, Formula₀.freeGenVars_pred, basicBodyItem_vars_lit,
        literal_vars_negNeg] using hcore a
  | cmp c =>
    intro x hx
    simp only [tauB, Formula₀.freeGenVars_existsGen, Formula₀.freeGenVars_and,
      Formula₀.freeGenVars_cmp, GenTerm.genVars_var, Finset.mem_erase, Finset.mem_union,
      Finset.mem_singleton] at hx
    simp only [basicBodyItem_vars_cmp, comparison_vars_eq]
    obtain ⟨hne1, hne2, hbody⟩ := hx
    rcases hbody with h1 | (h2 | (hx1 | hx2))
    · have hv := freeGenVars_valFormula_subset c.lhs _ h1
      simp only [GenTerm.genVars_var, Finset.mem_union, Finset.mem_singleton] at hv
      exact Finset.mem_union_left _ (hv.resolve_right hne1)
    · have hv := freeGenVars_valFormula_subset c.rhs _ h2
      simp only [GenTerm.genVars_var, Finset.mem_union, Finset.mem_singleton] at hv
      exact Finset.mem_union_right _ (hv.resolve_right hne2)
    · exact False.elim (hne1 hx1)
    · exact False.elim (hne2 hx2)

theorem freeIntVars_tauB_eq_empty (b : BasicBodyItem Sym) : (tauB b).freeIntVars = ∅ := by
  cases b with
  | lit l =>
    cases l <;>
      simp [tauB, Formula₀.freeIntVars_existsGenList, freeIntVars_valTupleFormula_eq_empty,
        freeIntVars_foldr_var]
  | cmp c =>
    have h1 := freeIntVars_valFormula_subset c.lhs (.var (c.vars.sup id + 1))
    have h2 := freeIntVars_valFormula_subset c.rhs (.var (c.vars.sup id + 1 + 1))
    simp only [GenTerm.intVars_var, Finset.subset_empty] at h1 h2
    simp only [tauB, Formula₀.freeIntVars_existsGen, Formula₀.freeIntVars_and,
      Formula₀.freeIntVars_cmp, GenTerm.intVars_var, h1, h2, Finset.union_empty]

theorem freeGenVars_tauBList_subset (bs : List (BasicBodyItem Sym)) :
    (tauBList bs).freeGenVars ⊆ basicBodyListVars bs := by
  induction bs with
  | nil => simp [tauBList]
  | cons b bs ih =>
    simp only [tauBList, Formula₀.freeGenVars_and, basicBodyListVars_cons]
    exact Finset.union_subset_union (freeGenVars_tauB_subset b) ih

theorem freeIntVars_tauBList_eq_empty (bs : List (BasicBodyItem Sym)) :
    (tauBList bs).freeIntVars = ∅ := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp [tauBList, freeIntVars_tauB_eq_empty, ih]

end ValAndTauB


/-! ### Semantic Characterizations of `val`, `τ^B`, Counting Definitions, and `gr(Defs)` -/

section TranslationSemantics

variable {Sym : Type}

private theorem not_mem_intVars_of_freshIntVar_le {u : GenTerm Sym} {k : IntVar}
    (hk : u.freshIntVar ≤ k) : k ∉ u.intVars := by
  intro hm
  have hle : k ≤ u.intVars.sup id := Finset.le_sup (f := id) hm
  unfold GenTerm.freshIntVar at hk
  exact Nat.not_succ_le_self _ (Nat.le_trans hk hle)

private theorem eval_update_of_freshIntVar_le {ρg : GenVar → PrecomputedTerm Sym}
    {ρi : IntVar → ℤ} {u : GenTerm Sym} {k : IntVar} (hk : u.freshIntVar ≤ k) (n : ℤ) :
    u.eval ρg (Function.update ρi k n) = u.eval ρg ρi :=
  GenTerm.eval_congr (fun _ _ ↦ rfl) fun j hj ↦
    Function.update_of_ne (fun (heq : j = k) ↦ not_mem_intVars_of_freshIntVar_le hk (heq ▸ hj)) _ _

private theorem int_fdiv_fmod_spec (m n : ℤ) (hn : n ≠ 0) :
    m = n * Int.fdiv m n + Int.fmod m n ∧
      ((0 < n ∧ 0 ≤ Int.fmod m n ∧ Int.fmod m n < n) ∨
        (n < 0 ∧ n < Int.fmod m n ∧ Int.fmod m n ≤ 0)) := by
  cases m with
  | ofNat m =>
    cases n with
    | ofNat n =>
      cases n with
      | zero => exact False.elim (hn rfl)
      | succ n =>
        have hdmz : ((n + 1 : ℕ) : ℤ) * ((m / (n + 1) : ℕ) : ℤ) +
            ((m % (n + 1) : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast Nat.div_add_mod m (n + 1)
        have hltz : ((m % (n + 1) : ℕ) : ℤ) < ((n + 1 : ℕ) : ℤ) := by
          exact_mod_cast Nat.mod_lt m (Nat.succ_pos n)
        have hfdiv : (Int.ofNat m).fdiv (Int.ofNat (n + 1)) = ((m / (n + 1) : ℕ) : ℤ) := by
          cases m <;> simp [Int.fdiv]
        have hfmod : (Int.ofNat m).fmod (Int.ofNat (n + 1)) = ((m % (n + 1) : ℕ) : ℤ) := by
          cases m <;> simp [Int.fmod]
        rw [hfdiv, hfmod]
        have hpos : (0 : ℤ) < Int.ofNat (n + 1) := by
          change (0 : ℤ) < ((n + 1 : ℕ) : ℤ); omega
        exact ⟨hdmz.symm, Or.inl ⟨hpos, Int.natCast_nonneg _, hltz⟩⟩
    | negSucc n =>
      cases m with
      | zero =>
        have hfdiv : (Int.ofNat 0).fdiv (Int.negSucc n) = 0 := rfl
        have hfmod : (Int.ofNat 0).fmod (Int.negSucc n) = 0 := rfl
        rw [hfdiv, hfmod]
        refine ⟨by simp, Or.inr ⟨by omega, by omega, by omega⟩⟩
      | succ m =>
        have hdmz : ((n + 1 : ℕ) : ℤ) * ((m / (n + 1) : ℕ) : ℤ) +
            ((m % (n + 1) : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast Nat.div_add_mod m (n + 1)
        have hltz : ((m % (n + 1) : ℕ) : ℤ) < ((n + 1 : ℕ) : ℤ) := by
          exact_mod_cast Nat.mod_lt m (Nat.succ_pos n)
        change ((m + 1 : ℕ) : ℤ) =
            Int.negSucc n * Int.negSucc (m / (n + 1)) + Int.subNatNat (m % (n + 1)) n ∧
            ((0 < Int.negSucc n ∧ _) ∨
              (Int.negSucc n < 0 ∧ Int.negSucc n < Int.subNatNat (m % (n + 1)) n ∧
                Int.subNatNat (m % (n + 1)) n ≤ 0))
        rw [Int.subNatNat_eq_coe]
        have hneg1 : Int.negSucc n = -((n : ℤ) + 1) := rfl
        have hneg2 : Int.negSucc (m / (n + 1)) = -(((m / (n + 1) : ℕ) : ℤ) + 1) := rfl
        rw [hneg1, hneg2]
        refine ⟨by push_cast at hdmz ⊢; linarith, Or.inr ⟨by omega, by omega, by omega⟩⟩
  | negSucc m =>
    cases n with
    | ofNat n =>
      cases n with
      | zero => exact False.elim (hn rfl)
      | succ n =>
        have hdmz : ((n + 1 : ℕ) : ℤ) * ((m / (n + 1) : ℕ) : ℤ) +
            ((m % (n + 1) : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast Nat.div_add_mod m (n + 1)
        have hltz : ((m % (n + 1) : ℕ) : ℤ) < ((n + 1 : ℕ) : ℤ) := by
          exact_mod_cast Nat.mod_lt m (Nat.succ_pos n)
        change Int.negSucc m =
            ((n + 1 : ℕ) : ℤ) * Int.negSucc (m / (n + 1)) +
              Int.subNatNat (n + 1) (m % (n + 1) + 1) ∧
            ((0 < ((n + 1 : ℕ) : ℤ) ∧ 0 ≤ Int.subNatNat (n + 1) (m % (n + 1) + 1) ∧
              Int.subNatNat (n + 1) (m % (n + 1) + 1) < ((n + 1 : ℕ) : ℤ)) ∨ _)
        rw [Int.subNatNat_eq_coe]
        have hneg1 : Int.negSucc m = -((m : ℤ) + 1) := rfl
        have hneg2 : Int.negSucc (m / (n + 1)) = -(((m / (n + 1) : ℕ) : ℤ) + 1) := rfl
        rw [hneg1, hneg2]
        refine ⟨by push_cast at hdmz ⊢; linarith, Or.inl ⟨by omega, by omega, by omega⟩⟩
    | negSucc n =>
      have hdmz : ((n + 1 : ℕ) : ℤ) * (((m + 1) / (n + 1) : ℕ) : ℤ) +
          (((m + 1) % (n + 1) : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) := by
        exact_mod_cast Nat.div_add_mod (m + 1) (n + 1)
      have hltz : (((m + 1) % (n + 1) : ℕ) : ℤ) < ((n + 1 : ℕ) : ℤ) := by
        exact_mod_cast Nat.mod_lt (m + 1) (Nat.succ_pos n)
      change Int.negSucc m =
          Int.negSucc n * (((m + 1) / (n + 1) : ℕ) : ℤ) + (-(((m + 1) % (n + 1) : ℕ) : ℤ)) ∧
          ((0 < Int.negSucc n ∧ _) ∨
            (Int.negSucc n < 0 ∧ Int.negSucc n < -(((m + 1) % (n + 1) : ℕ) : ℤ) ∧
              -(((m + 1) % (n + 1) : ℕ) : ℤ) ≤ 0))
      have hneg1 : Int.negSucc m = -((m : ℤ) + 1) := rfl
      have hneg2 : Int.negSucc n = -((n : ℤ) + 1) := rfl
      rw [hneg1, hneg2]
      refine ⟨by push_cast at hdmz ⊢; linarith, Or.inr ⟨by omega, by omega, by omega⟩⟩

private theorem int_fdiv_fmod_unique {m n q r : ℤ} (heq : m = n * q + r)
    (hrem : (0 < n ∧ 0 ≤ r ∧ r < n) ∨ (n < 0 ∧ n < r ∧ r ≤ 0)) :
    n ≠ 0 ∧ q = Int.fdiv m n ∧ r = Int.fmod m n := by
  have hn : n ≠ 0 := by rcases hrem with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  obtain ⟨heq', hrem'⟩ := int_fdiv_fmod_spec m n hn
  have hdiff : n * (q - Int.fdiv m n) = Int.fmod m n - r := by linarith
  have hq : q = Int.fdiv m n := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : q - Int.fdiv m n ≤ -1 := by omega
      rcases hrem with ⟨hpos, hr0, hrn⟩ | ⟨hneg, hrn, hr0⟩
      · rcases hrem' with ⟨_, hr0', hrn'⟩ | ⟨hneg', _⟩
        · nlinarith
        · omega
      · rcases hrem' with ⟨hpos', _⟩ | ⟨_, hrn', hr0'⟩
        · omega
        · nlinarith
    · have hge : 1 ≤ q - Int.fdiv m n := by omega
      rcases hrem with ⟨hpos, hr0, hrn⟩ | ⟨hneg, hrn, hr0⟩
      · rcases hrem' with ⟨_, hr0', hrn'⟩ | ⟨hneg', _⟩
        · nlinarith
        · omega
      · rcases hrem' with ⟨hpos', _⟩ | ⟨_, hrn', hr0'⟩
        · omega
        · nlinarith
  refine ⟨hn, hq, ?_⟩
  subst hq
  linarith

/-- HT-satisfaction characterization of `gr(val_t(u))`: in every HT-interpretation,
`val_t(u)` holds under `ρg, ρi` iff the value of `u` belongs to `[t[ρg]]`. -/
theorem htSat_grEnv₀_valFormula [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (H T : Set (PrecomputedAtom Sym)) (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ)
    (t : Term Sym) (u : GenTerm Sym) :
    HTSat H T (grEnv₀ ord ρg ρi (valFormula t u)) ↔ u.eval ρg ρi ∈ (t.subst ρg).values := by
  induction t generalizing u ρi with
  | precomp r =>
    simp only [valFormula, htSat_grEnv₀_cmp, evalCmp_eq, GenTerm.eval_precomp, Term.subst_precomp,
      Term.mem_values_precomp]
  | var x =>
    simp only [valFormula, htSat_grEnv₀_cmp, evalCmp_eq, GenTerm.eval_var, Term.subst_var,
      Term.mem_values_precomp]
  | binOp op t₁ t₂ ih₁ ih₂ =>
    cases op with
    | add | sub | mul =>
      simp only [valFormula, grEnv₀_existsInt, grEnv₀_and, htSat_disj, htSat_binAnd,
        htSat_grEnv₀_cmp, evalCmp_eq, ih₁, ih₂, GenTerm.eval_ofInt, IntTerm.eval_var,
        IntTerm.eval_add, IntTerm.eval_sub, IntTerm.eval_mul, Term.subst_binOp]
      first | rw [Term.mem_values_add] | rw [Term.mem_values_sub] | rw [Term.mem_values_mul]
      refine exists_congr fun m ↦ exists_congr fun n ↦ ?_
      have hne : u.freshIntVar ≠ u.freshIntVar + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
      have hu1 : u.eval ρg (Function.update (Function.update ρi u.freshIntVar m)
          (u.freshIntVar + 1) n) = u.eval ρg ρi := by
        rw [eval_update_of_freshIntVar_le (Nat.le_succ _),
          eval_update_of_freshIntVar_le (le_refl _)]
      simp only [Function.update_self, Function.update_of_ne hne, hu1]
    | div | mod =>
      simp only [valFormula, grEnv₀_existsInt, grEnv₀_and, grEnv₀_or, htSat_disj, htSat_binAnd,
        htSat_binOr, htSat_grEnv₀_cmp, evalCmp_eq, evalCmp_lt, evalCmp_le, evalCmp_gt,
        ord.num_le_num_iff, ord.num_lt_num_iff, ih₁, ih₂, GenTerm.eval_ofInt, IntTerm.eval_var,
        IntTerm.eval_num, IntTerm.eval_add, IntTerm.eval_mul, Term.subst_binOp,
        PrecomputedTerm.num.injEq]
      first | rw [Term.mem_values_div] | rw [Term.mem_values_mod]
      have hu4 : ∀ m n q r,
          u.eval ρg (Function.update (Function.update (Function.update
            (Function.update ρi u.freshIntVar m) (u.freshIntVar + 1) n)
            (u.freshIntVar + 2) q) (u.freshIntVar + 3) r) = u.eval ρg ρi := fun m n q r ↦ by
        rw [eval_update_of_freshIntVar_le (Nat.le_add_right _ 3),
          eval_update_of_freshIntVar_le (Nat.le_add_right _ 2),
          eval_update_of_freshIntVar_le (Nat.le_add_right _ 1),
          eval_update_of_freshIntVar_le (le_refl _)]
      have hne01 : u.freshIntVar ≠ u.freshIntVar + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
      have hne02 : u.freshIntVar ≠ u.freshIntVar + 2 := Nat.ne_of_lt (by simp)
      have hne03 : u.freshIntVar ≠ u.freshIntVar + 3 := Nat.ne_of_lt (by simp)
      have hne12 : u.freshIntVar + 1 ≠ u.freshIntVar + 2 := Nat.ne_of_lt (Nat.lt_succ_self _)
      have hne13 : u.freshIntVar + 1 ≠ u.freshIntVar + 3 :=
        Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _))
      have hne23 : u.freshIntVar + 2 ≠ u.freshIntVar + 3 := Nat.ne_of_lt (Nat.lt_succ_self _)
      simp only [Function.update_self, Function.update_of_ne hne01, Function.update_of_ne hne02,
        Function.update_of_ne hne03, Function.update_of_ne hne12, Function.update_of_ne hne13,
        Function.update_of_ne hne23, hu4]
      constructor
      · rintro ⟨m, n, q, r, hm, hn, heq, hrem, hu⟩
        obtain ⟨hn0, hq, hr⟩ := int_fdiv_fmod_unique heq hrem
        first
        | exact ⟨m, n, hm, hn, hn0, hq ▸ hu⟩
        | exact ⟨m, n, hm, hn, hn0, hr ▸ hu⟩
      · rintro ⟨m, n, hm, hn, hn0, hu⟩
        obtain ⟨heq, hrem⟩ := int_fdiv_fmod_spec m n hn0
        exact ⟨m, n, Int.fdiv m n, Int.fmod m n, hm, hn, heq, hrem, hu⟩
    | interval =>
      simp only [valFormula, grEnv₀_existsInt, grEnv₀_and, htSat_disj, htSat_binAnd,
        htSat_grEnv₀_cmp, evalCmp_eq, evalCmp_le, ord.num_le_num_iff, ih₁, ih₂, GenTerm.eval_ofInt,
        IntTerm.eval_var, Term.subst_binOp]
      rw [Term.mem_values_interval]
      refine exists_congr fun m ↦ exists_congr fun n ↦ exists_congr fun k ↦ ?_
      have hne01 : u.freshIntVar ≠ u.freshIntVar + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
      have hne02 : u.freshIntVar ≠ u.freshIntVar + 2 := Nat.ne_of_lt (by simp)
      have hne12 : u.freshIntVar + 1 ≠ u.freshIntVar + 2 := Nat.ne_of_lt (Nat.lt_succ_self _)
      have hu3 : u.eval ρg (Function.update (Function.update
          (Function.update ρi u.freshIntVar m) (u.freshIntVar + 1) n)
          (u.freshIntVar + 2) k) = u.eval ρg ρi := by
        rw [eval_update_of_freshIntVar_le (Nat.le_add_right _ 2),
          eval_update_of_freshIntVar_le (Nat.le_add_right _ 1),
          eval_update_of_freshIntVar_le (le_refl _)]
      simp only [Function.update_self, Function.update_of_ne hne01, Function.update_of_ne hne02,
        Function.update_of_ne hne12, hu3]

theorem htSat_grEnv₀_valTupleFormula [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (H T : Set (PrecomputedAtom Sym)) (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ)
    {ts : List (Term Sym)} {us : List (GenTerm Sym)} (hlen : ts.length = us.length) :
    HTSat H T (grEnv₀ ord ρg ρi (valTupleFormula ts us)) ↔
      TupleValues (ts.map (Term.subst ρg)) (us.map (GenTerm.eval ρg ρi)) := by
  induction ts generalizing us with
  | nil =>
    cases us with
    | nil => simp [valTupleFormula]
    | cons _ _ => simp at hlen
  | cons t ts ih =>
    cases us with
    | nil => simp at hlen
    | cons u us =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [valTupleFormula, grEnv₀_and, htSat_binAnd, List.map_cons,
        htSat_grEnv₀_valFormula, ih hlen, tupleValues_cons]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨u.eval ρg ρi, us.map (GenTerm.eval ρg ρi), rfl, h1, h2⟩,
        fun ⟨_, _, heq, h1, h2⟩ ↦ by cases heq; exact ⟨h1, h2⟩⟩

theorem eval_map_freshGenVars (zs : List GenVar) (hnodup : zs.Nodup)
    (v : Fin zs.length → PrecomputedTerm Sym) (ρg : GenVar → PrecomputedTerm Sym)
    (ρi : IntVar → ℤ) :
    (zs.map (GenTerm.var (Sym := Sym))).map (GenTerm.eval (bindTuple zs v ρg) ρi) =
      List.ofFn v := by
  apply List.ext_getElem
  · simp
  · intro idx h1 h2
    simp only [List.getElem_map, GenTerm.eval_var, List.getElem_ofFn]
    have hget := bindTuple_get hnodup v ρg ⟨idx, by simpa using h1⟩
    simpa only [List.get_eq_getElem] using hget

theorem map_subst_bindTuple_of_disjoint {ts : List (Term Sym)} {zs : List GenVar}
    (hdisj : ∀ z ∈ zs, z ∉ termListVars ts)
    (v : Fin zs.length → PrecomputedTerm Sym) (ρg : GenVar → PrecomputedTerm Sym) :
    ts.map (Term.subst (bindTuple zs v ρg)) = ts.map (Term.subst ρg) := by
  refine List.map_congr_left fun t ht ↦ Term.subst_congr fun x hx ↦ ?_
  have hxnot : x ∉ zs := fun hz ↦ hdisj x hz (mem_termListVars.2 ⟨t, ht, hx⟩)
  exact bindTuple_of_not_mem v ρg hxnot

private theorem not_mem_freshGenVars_of_mem_atom {a : Atom Sym} {z : GenVar}
    (hz : z ∈ freshGenVars (a.vars.sup id + 1) a.args.length) : z ∉ termListVars a.args := by
  intro hm
  rw [← atom_vars_eq] at hm
  have hle : z ≤ a.vars.sup id := Finset.le_sup (f := id) hm
  have hge := (mem_freshGenVars_iff.1 hz).1
  exact Nat.not_succ_le_self _ (Nat.le_trans hge hle)

/-- HT-satisfaction characterization of `gr(τ^B(L))` for any literal or comparison `L`. -/
theorem htSat_grEnv₀_tauB [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    {H T : Set (PrecomputedAtom Sym)} (hHT : H ⊆ T)
    (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ) (b : BasicBodyItem Sym) :
    HTSat H T (grEnv₀ ord ρg ρi (tauB b)) ↔
      HTSat H T (tauBasicBodyItem ord (b.subst ρg)) := by
  have hlit : ∀ (a : Atom Sym) (P : PrecomputedAtom Sym → Prop),
      (∃ v : Fin (freshGenVars (a.vars.sup id + 1) a.args.length).length → PrecomputedTerm Sym,
        TupleValues (a.args.map (Term.subst ρg)) (List.ofFn v) ∧ P ⟨a.pred, List.ofFn v⟩) ↔
      ∃ r : {rs : List (PrecomputedTerm Sym) // TupleValues (a.args.map (Term.subst ρg)) rs},
        P ⟨a.pred, r.1⟩ := by
    intro a P
    constructor
    · rintro ⟨v, hv, hP⟩
      exact ⟨⟨List.ofFn v, hv⟩, hP⟩
    · rintro ⟨⟨rs, hrs⟩, hP⟩
      have hlen : rs.length = (freshGenVars (a.vars.sup id + 1) a.args.length).length := by
        rw [length_freshGenVars, ← tupleValues_length hrs, List.length_map]
      refine ⟨fun i ↦ rs.get (i.cast hlen.symm), ?_, ?_⟩
      · have hof : List.ofFn (fun i : Fin (freshGenVars (a.vars.sup id + 1) a.args.length).length ↦
            rs.get (i.cast hlen.symm)) = rs := by
          apply List.ext_getElem
          · simp [hlen]
          · intro idx h1 h2; simp
        rwa [hof]
      · have hof : List.ofFn (fun i : Fin (freshGenVars (a.vars.sup id + 1) a.args.length).length ↦
            rs.get (i.cast hlen.symm)) = rs := by
          apply List.ext_getElem
          · simp [hlen]
          · intro idx h1 h2; simp
        rwa [hof]
  cases b with
  | lit l =>
    cases l with
    | pos a =>
      have hlen : a.args.length = ((freshGenVars (a.vars.sup id + 1) a.args.length).map
          (GenTerm.var (Sym := Sym))).length := by simp [length_freshGenVars]
      simp only [tauB, basicBodyItem_subst_lit, literal_subst_pos, tauBasicBodyItem_pos,
        atom_subst_pred,
        htSat_grEnv₀_existsGenList _ _ _ _ _ (nodup_freshGenVars _ _), grEnv₀_and, grEnv₀_pred,
        htSat_binAnd, htSat_atom, htSat_disj, htSat_grEnv₀_valTupleFormula _ _ _ _ _ hlen,
        eval_map_freshGenVars _ (nodup_freshGenVars _ _),
        map_subst_bindTuple_of_disjoint (fun z hz ↦ not_mem_freshGenVars_of_mem_atom hz)]
      exact hlit a (· ∈ H)
    | neg a =>
      have hlen : a.args.length = ((freshGenVars (a.vars.sup id + 1) a.args.length).map
          (GenTerm.var (Sym := Sym))).length := by simp [length_freshGenVars]
      simp only [tauB, basicBodyItem_subst_lit, literal_subst_neg, tauBasicBodyItem_neg,
        atom_subst_pred,
        htSat_grEnv₀_existsGenList _ _ _ _ _ (nodup_freshGenVars _ _), grEnv₀_and, grEnv₀_neg,
        grEnv₀_pred, htSat_binAnd, htSat_neg_iff hHT, classicalSat_atom, htSat_disj,
        htSat_grEnv₀_valTupleFormula _ _ _ _ _ hlen,
        eval_map_freshGenVars _ (nodup_freshGenVars _ _),
        map_subst_bindTuple_of_disjoint (fun z hz ↦ not_mem_freshGenVars_of_mem_atom hz)]
      exact hlit a (· ∉ T)
    | negNeg a =>
      have hlen : a.args.length = ((freshGenVars (a.vars.sup id + 1) a.args.length).map
          (GenTerm.var (Sym := Sym))).length := by simp [length_freshGenVars]
      simp only [tauB, basicBodyItem_subst_lit, literal_subst_negNeg, tauBasicBodyItem_negNeg,
        atom_subst_pred,
        htSat_grEnv₀_existsGenList _ _ _ _ _ (nodup_freshGenVars _ _), grEnv₀_and, grEnv₀_neg,
        grEnv₀_pred, htSat_binAnd, htSat_neg_neg_iff hHT, classicalSat_atom, htSat_disj,
        htSat_grEnv₀_valTupleFormula _ _ _ _ _ hlen,
        eval_map_freshGenVars _ (nodup_freshGenVars _ _),
        map_subst_bindTuple_of_disjoint (fun z hz ↦ not_mem_freshGenVars_of_mem_atom hz)]
      exact hlit a (· ∈ T)
  | cmp c =>
    have hnot1 : c.vars.sup id + 1 ∉ c.vars := fun hm ↦
      Nat.not_succ_le_self _ (Finset.le_sup (f := id) hm)
    have hnot2 : c.vars.sup id + 1 + 1 ∉ c.vars := fun hm ↦
      Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_succ _) (Finset.le_sup (f := id) hm))
    have hne : c.vars.sup id + 1 ≠ c.vars.sup id + 1 + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
    simp only [tauB, basicBodyItem_subst_cmp, tauBasicBodyItem_cmp, comparison_subst_op,
      comparison_subst_lhs, comparison_subst_rhs, grEnv₀_existsGen,
      grEnv₀_and, htSat_disj, htSat_binAnd, htSat_grEnv₀_valFormula, htSat_grEnv₀_cmp,
      GenTerm.eval_var, Function.update_self, Function.update_of_ne hne]
    have hsub1 : ∀ r₁ r₂, c.lhs.subst (Function.update (Function.update ρg (c.vars.sup id + 1) r₁)
        (c.vars.sup id + 1 + 1) r₂) = c.lhs.subst ρg := fun r₁ r₂ ↦
      Term.subst_congr fun x hx ↦ by
        have hxc : x ∈ c.vars := by rw [comparison_vars_eq]; exact Finset.mem_union_left _ hx
        rw [Function.update_of_ne (fun (h : x = c.vars.sup id + 1 + 1) ↦ hnot2 (h ▸ hxc)),
          Function.update_of_ne (fun (h : x = c.vars.sup id + 1) ↦ hnot1 (h ▸ hxc))]
    have hsub2 : ∀ r₁ r₂, c.rhs.subst (Function.update (Function.update ρg (c.vars.sup id + 1) r₁)
        (c.vars.sup id + 1 + 1) r₂) = c.rhs.subst ρg := fun r₁ r₂ ↦
      Term.subst_congr fun x hx ↦ by
        have hxc : x ∈ c.vars := by rw [comparison_vars_eq]; exact Finset.mem_union_right _ hx
        rw [Function.update_of_ne (fun (h : x = c.vars.sup id + 1 + 1) ↦ hnot2 (h ▸ hxc)),
          Function.update_of_ne (fun (h : x = c.vars.sup id + 1) ↦ hnot1 (h ▸ hxc))]
    simp only [hsub1, hsub2]
    split_ifs with h
    · simp only [htSat_top, iff_true]
      obtain ⟨r₁, hr₁, r₂, hr₂, hev⟩ := h
      exact ⟨r₁, r₂, hr₁, hr₂, hev⟩
    · simp only [htSat_bot, iff_false]
      rintro ⟨r₁, r₂, hr₁, hr₂, hev⟩
      exact h ⟨r₁, hr₁, r₂, hr₂, hev⟩

theorem htSat_grEnv₀_tauBList [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    {H T : Set (PrecomputedAtom Sym)} (hHT : H ⊆ T)
    (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ) (bs : List (BasicBodyItem Sym)) :
    HTSat H T (grEnv₀ ord ρg ρi (tauBList bs)) ↔
      HTSat H T (tauBasicBodyList ord (bs.map (BasicBodyItem.subst ρg))) := by
  induction bs with
  | nil => simp [tauBList]
  | cons b bs ih =>
    simp only [tauBList, grEnv₀_and, htSat_binAnd, List.map_cons, tauBasicBodyList_cons,
      htSat_grEnv₀_tauB ord hHT ρg ρi b, ih]


end TranslationSemantics

end Papers.arxiv_2205_07783

end
