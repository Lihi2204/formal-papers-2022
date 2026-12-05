module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Angelo Gilio, Lluis Godo,
   Giuseppe Sanfilippo, "Compound conditionals as random quantities and Boolean algebras",
   arXiv:2204.14131, https://arxiv.org/abs/2204.14131. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14131.LexCondProb

/-!
# Boolean Properties and the Algebra `T(A)` of Compound Conditionals

This module formalizes Section 4 (`\label{secProperties}`) and Appendix A2 of
Tommaso Flaminio, Angelo Gilio, Lluis Godo, and Giuseppe Sanfilippo,
*"Compound conditionals as random quantities and Boolean algebras"* (`arXiv:2204.14131`):

1. **Equality criteria and subterm substitution (Lemma 4.1, Corollary 4.2, repaired Proposition
   4.3)**: characterization of `X_t = X_{t'}` by agreement on `w \models \mathbf{b}(t)` when
   `\mathbf{b}(t) = \mathbf{b}(t')`, reduct agreement, and uniform subterm replacement
   `replaceSubterm` (both across all `P` and under uniform `w`-reduct equality).
2. **Boolean identities for random quantities (Proposition 4.4 (1)–(9))**: idempotence,
   commutativity, associativity, contradiction, De Morgan, distributivity (repaired from the
   Appendix A2 typographical slip), inclusion-exclusion `X_{t \lor s} = X_t + X_s - X_{t \land s}`,
   complementation `X_{\neg t} = 1 - X_t`, and antecedent monotonicity for `a \le b`.
3. **The Boolean algebra `\mathcal{T}(\mathbf{A})` (Theorem 4.5, Remark 4.6, Proposition 4.7
   (i)–(vi))**: quotient `CondRandAlgebra A` modulo `t \equiv s`, its `BooleanAlgebra` structure
   and explicit order isomorphism `CondRandAlgebra A ≃o (AtomPerm A → Bool)`, lattice-order
   characterization `Remark 4.6`, and the conditional identities `(i)–(vi)`.

## Main declarations

- `Papers.«arxiv-2204.14131».randQty_eq_of_antecedentJoin_eq`,
  `Papers.«arxiv-2204.14131».randQty_eq_of_reduct_eq`
- `Papers.«arxiv-2204.14131».replaceSubterm`,
  `Papers.«arxiv-2204.14131».randQty_replaceSubterm_eq_of_forall`,
  `Papers.«arxiv-2204.14131».randQty_replaceSubterm_eq_of_reduct`
- `Papers.«arxiv-2204.14131».randQty_inf_self`,
  `Papers.«arxiv-2204.14131».randQty_inf_comm`,
  `Papers.«arxiv-2204.14131».randQty_inf_assoc`,
  `Papers.«arxiv-2204.14131».randQty_inf_compl_self`,
  `Papers.«arxiv-2204.14131».randQty_compl_inf`,
  `Papers.«arxiv-2204.14131».randQty_inf_sup_left`,
  `Papers.«arxiv-2204.14131».randQty_sup_eq_add_sub`,
  `Papers.«arxiv-2204.14131».randQty_compl_eq_one_sub`,
  `Papers.«arxiv-2204.14131».randQty_compl_compl`,
  `Papers.«arxiv-2204.14131».randQty_inf_sup_antecedent`
- `Papers.«arxiv-2204.14131».condTermSetoid`,
  `Papers.«arxiv-2204.14131».CondRandAlgebra`,
  `Papers.«arxiv-2204.14131».CondRandAlgebra.evalLexOrderIso`,
  `Papers.«arxiv-2204.14131».CondRandAlgebra.le_iff_inf_eq`,
  `Papers.«arxiv-2204.14131».CondRandAlgebra.mk_basicTerm_self`,
  `Papers.«arxiv-2204.14131».CondRandAlgebra.mk_inf_basicTerm_same_antecedent`,
  `Papers.«arxiv-2204.14131».CondRandAlgebra.compl_mk_basicTerm`,
  `Papers.«arxiv-2204.14131».CondRandAlgebra.mk_basicTerm_inf_antecedent`,
  `Papers.«arxiv-2204.14131».CondRandAlgebra.mk_inf_basicTerm_chain`,
  `Papers.«arxiv-2204.14131».CondRandAlgebra.mk_basicTerm_sup_le`

## Source correspondence

- `main.tex` (`arXiv:2204.14131`):
  - Section 4, Lemma 4.1 (`\label{equal}`, lines 870–874): `randQty_eq_of_antecedentJoin_eq`.
  - Section 4, Corollary 4.2 (lines 878–879): `randQty_eq_of_reduct_eq`.
  - Section 4, Proposition 4.3 (`\label{substi}`, line 905, repaired): `replaceSubterm`,
    `randQty_replaceSubterm_eq_of_forall`, `randQty_replaceSubterm_eq_of_reduct`.
  - Section 4, Proposition 4.4 (`\label{properties}`, lines 946–958) and Appendix A2
    (lines 1280–1387): `randQty_inf_self` through `randQty_inf_sup_antecedent`.
  - Section 4, Theorem 4.5 (`\label{main}`, lines 965–986): `condTermSetoid`,
    `CondRandAlgebra`, `CondRandAlgebra.instBooleanAlgebra`, `CondRandAlgebra.evalLexOrderIso`.
  - Section 4, Remark 4.6 (`\label{remOrder}`, lines 988–990): `CondRandAlgebra.le_iff_inf_eq`,
    `CondRandAlgebra.mk_le_mk_iff`.
  - Section 4, Proposition 4.7 (`\label{propXX}`, lines 992–1003):
    `CondRandAlgebra.mk_basicTerm_self` through `CondRandAlgebra.mk_basicTerm_sup_le`.
  - Formalization adjustments: Proposition 4.3 (`main.tex` line 905) fails under a single fixed `P`
    (`Errata.lean`) and is formalized via universal equivalence across all `P`
    (`randQty_replaceSubterm_eq_of_forall`) and syntactic `w`-reduct equality
    (`randQty_replaceSubterm_eq_of_reduct`); Appendix A2 Proposition 4.4(6) (`main.tex` line 1287)
    misprints `X_{t \lor (s \land r)}` for distributivity and is formalized in repaired form
    `randQty_inf_sup_left` matching Section 4 line 953.
-/

public section

namespace Papers.arxiv_2204_14131

/-! ### Equality criteria and repaired subterm substitution (Lem 4.1, Cor 4.2, Prop 4.3) -/

section EqualityAndSubst

variable {A : Type*} [BooleanAlgebra A]

/-- Equality criterion for compound conditional random quantities: if
`\mathbf{b}(t) = \mathbf{b}(t')` and `X_t(w) = X_{t'}(w)` for all `w \models \mathbf{b}(t)`,
then `X_t = X_{t'}`. -/
theorem randQty_eq_of_antecedentJoin_eq [Finite A] [Nontrivial A] (P : CondProb A)
    {t t' : CondTerm A} (hb : antecedentJoin t = antecedentJoin t')
    (h : ∀ w : Atom A, Models w (antecedentJoin t) → randQty P t w = randQty P t' w) :
    randQty P t = randQty P t' := by
  ext w
  by_cases hw : Models w (antecedentJoin t)
  · exact h w hw
  · have hw' : ¬ Models w (antecedentJoin t') := hb ▸ hw
    rw [randQty_of_not_models P hw, randQty_of_not_models P hw',
      ← condPrev_randQty_antecedentJoin P t, ← condPrev_randQty_antecedentJoin P t']
    have hnb : antecedentJoinNonBot t = antecedentJoinNonBot t' :=
      Subtype.ext (by rw [coe_antecedentJoinNonBot, coe_antecedentJoinNonBot, hb])
    rw [hnb]
    refine condPrev_congr_on_models P fun u hu ↦ h u ?_
    rwa [coe_antecedentJoinNonBot, ← hb] at hu

/-- Syntactic reduct criterion: if `\mathbf{b}(t) = \mathbf{b}(t')` and `t^w = t'^w` for all
`w \models \mathbf{b}(t)`, then `X_t = X_{t'}`. -/
theorem randQty_eq_of_reduct_eq [Finite A] [Nontrivial A] (P : CondProb A)
    {t t' : CondTerm A} (hb : antecedentJoin t = antecedentJoin t')
    (h : ∀ w : Atom A, Models w (antecedentJoin t) → reduct w t = reduct w t') :
    randQty P t = randQty P t' :=
  randQty_eq_of_antecedentJoin_eq P hb fun w hw ↦ by rw [randQty_def, randQty_def, h w hw]

/-- Uniformly replace every occurrence of subterm `s` by `s'` inside `t : CondTerm A`. -/
noncomputable def replaceSubterm (s s' : CondTerm A) (t : CondTerm A) : CondTerm A :=
  let _ := Classical.decEq (CondTerm A)
  if t = s then s'
  else
    match t with
    | .var c => .var c
    | .bot => .bot
    | .top => .top
    | .compl u => .compl (replaceSubterm s s' u)
    | .inf u v => .inf (replaceSubterm s s' u) (replaceSubterm s s' v)
    | .sup u v => .sup (replaceSubterm s s' u) (replaceSubterm s s' v)

private lemma replaceSubterm_def (s s' t : CondTerm A) :
    let _ := Classical.decEq (CondTerm A)
    replaceSubterm s s' t =
      if t = s then s'
      else match t with
        | .var c => .var c
        | .bot => .bot
        | .top => .top
        | .compl u => .compl (replaceSubterm s s' u)
        | .inf u v => .inf (replaceSubterm s s' u) (replaceSubterm s s' v)
        | .sup u v => .sup (replaceSubterm s s' u) (replaceSubterm s s' v) := by
  classical
  cases t <;> rfl

private theorem evalLex_replaceSubterm_of_forall [Finite A] {s s' : CondTerm A}
    (h : ∀ π : AtomPerm A, evalLex π s = evalLex π s') (t : CondTerm A) (π : AtomPerm A) :
    evalLex π (replaceSubterm s s' t) = evalLex π t := by
  classical
  induction t with
  | var c =>
    rw [replaceSubterm_def]
    split_ifs with hts
    · rw [hts, h π]
    · rfl
  | bot =>
    rw [replaceSubterm_def]
    split_ifs with hts
    · rw [hts, h π]
    · rfl
  | top =>
    rw [replaceSubterm_def]
    split_ifs with hts
    · rw [hts, h π]
    · rfl
  | compl u ih =>
    rw [replaceSubterm_def]
    split_ifs with hts
    · rw [hts, h π]
    · rw [evalLex_compl, evalLex_compl, ih]
  | inf u v ihu ihv =>
    rw [replaceSubterm_def]
    split_ifs with hts
    · rw [hts, h π]
    · rw [evalLex_inf, evalLex_inf, ihu, ihv]
  | sup u v ihu ihv =>
    rw [replaceSubterm_def]
    split_ifs with hts
    · rw [hts, h π]
    · rw [evalLex_sup, evalLex_sup, ihu, ihv]

/-- Congruence of semantic equivalence under complementation. -/
theorem randQty_compl_congr [Finite A] [Nontrivial A] {t t' : CondTerm A}
    (h : ∀ P : CondProb A, randQty P t = randQty P t') :
    ∀ P : CondProb A, randQty P (.compl t) = randQty P (.compl t') := by
  rw [equiv_iff_forall_evalLex] at h ⊢
  intro π
  rw [evalLex_compl, evalLex_compl, h π]

/-- Congruence of semantic equivalence under conjunction. -/
theorem randQty_inf_congr [Finite A] [Nontrivial A] {t t' s s' : CondTerm A}
    (ht : ∀ P : CondProb A, randQty P t = randQty P t')
    (hs : ∀ P : CondProb A, randQty P s = randQty P s') :
    ∀ P : CondProb A, randQty P (.inf t s) = randQty P (.inf t' s') := by
  rw [equiv_iff_forall_evalLex] at ht hs ⊢
  intro π
  rw [evalLex_inf, evalLex_inf, ht π, hs π]

/-- Congruence of semantic equivalence under disjunction. -/
theorem randQty_sup_congr [Finite A] [Nontrivial A] {t t' s s' : CondTerm A}
    (ht : ∀ P : CondProb A, randQty P t = randQty P t')
    (hs : ∀ P : CondProb A, randQty P s = randQty P s') :
    ∀ P : CondProb A, randQty P (.sup t s) = randQty P (.sup t' s') := by
  rw [equiv_iff_forall_evalLex] at ht hs ⊢
  intro π
  rw [evalLex_sup, evalLex_sup, ht π, hs π]

/-- Uniform subterm substitution: if `s` and `s'` yield the same random quantity under every
conditional probability `P` (equivalently `\forall \pi, evalLex\;\pi\;s = evalLex\;\pi\;s'`),
then uniformly replacing `s` by `s'` in any term `t` preserves `X_t` under every conditional
probability `P`. -/
theorem randQty_replaceSubterm_eq_of_forall [Finite A] [Nontrivial A] {s s' : CondTerm A}
    (h : ∀ P : CondProb A, randQty P s = randQty P s') (t : CondTerm A) :
    ∀ P : CondProb A, randQty P (replaceSubterm s s' t) = randQty P t := by
  rw [equiv_iff_forall_evalLex] at h ⊢
  intro π
  exact evalLex_replaceSubterm_of_forall (fun π' ↦ (h π')) t π

private theorem reduct_replaceSubterm_eq_of_reduct {s s' : CondTerm A} (w : Atom A)
    (h : reduct w s = reduct w s') (t : CondTerm A) :
    reduct w (replaceSubterm s s' t) = reduct w t := by
  classical
  induction t with
  | var c =>
    rw [replaceSubterm_def]
    split_ifs with hts
    · rw [hts, h]
    · rfl
  | bot =>
    rw [replaceSubterm_def]
    split_ifs with hts
    · rw [hts, h]
    · rfl
  | top =>
    rw [replaceSubterm_def]
    split_ifs with hts
    · rw [hts, h]
    · rfl
  | compl u ih =>
    rw [replaceSubterm_def]
    split_ifs with hts
    · rw [hts, h]
    · rw [reduct_compl, reduct_compl, ih]
  | inf u v ihu ihv =>
    rw [replaceSubterm_def]
    split_ifs with hts
    · rw [hts, h]
    · rw [reduct_inf, reduct_inf, ihu, ihv]
  | sup u v ihu ihv =>
    rw [replaceSubterm_def]
    split_ifs with hts
    · rw [hts, h]
    · rw [reduct_sup, reduct_sup, ihu, ihv]

/-- Syntactic `w`-reduct form of subterm substitution: if `s^w = s'^w` for every atom `w`, then
uniformly replacing `s` by `s'` in `t` preserves `X_t` under any fixed conditional probability `P`.
-/
theorem randQty_replaceSubterm_eq_of_reduct [Finite A] [Nontrivial A] (P : CondProb A)
    {s s' : CondTerm A} (h : ∀ w : Atom A, reduct w s = reduct w s') (t : CondTerm A) :
    randQty P (replaceSubterm s s' t) = randQty P t := by
  ext w
  rw [randQty_def, randQty_def, reduct_replaceSubterm_eq_of_reduct w (h w) t]

/-- Uniform subterm substitution from antecedent-join equality and agreement of reduct random
quantities on `w \models \mathbf{b}(s)` across all conditional probabilities `P`. -/
theorem randQty_replaceSubterm_eq_of_forall_reduct [Finite A] [Nontrivial A]
    {s s' : CondTerm A} (hb : antecedentJoin s = antecedentJoin s')
    (h : ∀ (P : CondProb A) (w : Atom A),
      Models w (antecedentJoin s) → randQty P (reduct w s) = randQty P (reduct w s'))
    (t : CondTerm A) :
    ∀ P : CondProb A, randQty P (replaceSubterm s s' t) = randQty P t :=
  randQty_replaceSubterm_eq_of_forall
    (fun P ↦ randQty_eq_of_antecedentJoin_eq P hb fun w hw ↦ by
      have h0 := congrFun (h P w hw) w
      rwa [randQty_def, randQty_def, reduct_idem, reduct_idem, ← randQty_def, ← randQty_def] at h0)
    t

end EqualityAndSubst

/-! ### Boolean identities for random quantities (Proposition 4.4 (1)–(9)) -/

section RandQtyProperties

variable {A : Type*} [BooleanAlgebra A]

private theorem evalLex_basicTerm_eq_true_iff [Finite A]
    (π : AtomPerm A) (a : A) (b : NonBot A) :
    evalLex π (basicTerm a b) = true ↔ Models (π (lexMinIdx π b)) a := by
  classical
  rw [evalLex_def, basicTerm_def, evalLexOn_var]
  obtain ⟨hm, hlt⟩ := models_lexMinIdx π b
  suffices hfb : firstModelsBool π.toAtomOrder (a, b) = decide (Models (π (lexMinIdx π b)) a) by
    rw [hfb, decide_eq_true_iff]
  have hgen : ∀ {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S m) (k : Fin m),
      Models (σ k).1 b.1 → (∀ j < k, ¬ Models (σ j).1 b.1) →
      firstModelsBool σ (a, b) = decide (Models (σ k).1 a) := by
    intro m
    induction m with
    | zero => intro _ _ k; exact Fin.elim0 k
    | succ m ih =>
      intro S σ k hk hmin
      cases k using Fin.cases with
      | zero => exact firstModelsBool_of_head_models σ hk
      | succ j =>
        have h0 : ¬ Models (σ 0).1 b.1 := hmin 0 (Fin.succ_pos j)
        rw [firstModelsBool_of_head_not_models σ h0]
        have hres := ih (tailOrder σ) j (by simpa [tailOrder_apply_val] using hk)
          fun r hr ↦ by simpa [tailOrder_apply_val] using hmin r.succ (Fin.succ_lt_succ_iff.mpr hr)
        simpa [tailOrder_apply_val] using hres
  have hres := hgen π.toAtomOrder (lexMinIdx π b) (by simpa using hm)
    (fun j hj ↦ by simpa using hlt j hj)
  simpa [AtomPerm.toAtomOrder_apply_val] using hres

private theorem evalLex_basicTerm_iff [Finite A]
    (π : AtomPerm A) (a : A) (b : NonBot A) :
    evalLex π (basicTerm a b) = true ↔ Models (π (lexMinIdx π b)) a :=
  evalLex_basicTerm_eq_true_iff π a b

/-- Helper exposed for later sections: lexicographic truth value of `(a \mid b)` agrees with
`Models (\pi (\mathrm{lexMinIdx}\;\pi\;b)) a`. -/
theorem evalLex_basicTerm_eq_true [Finite A]
    (π : AtomPerm A) (a : A) (b : NonBot A) :
    evalLex π (basicTerm a b) = true ↔ Models (π (lexMinIdx π b)) a :=
  evalLex_basicTerm_iff π a b

private theorem randQty_eq_of_forall_evalLex [Finite A] [Nontrivial A] (P : CondProb A)
    {t s : CondTerm A} (h : ∀ π : AtomPerm A, evalLex π t = evalLex π s) :
    randQty P t = randQty P s := by
  exact ((equiv_iff_forall_evalLex t s).mpr h) P

/-- Idempotence of conjunction for random quantities: `X_t = X_{t \land t}`. -/
theorem randQty_inf_self [Finite A] [Nontrivial A] (P : CondProb A) (t : CondTerm A) :
    randQty P t = randQty P (.inf t t) :=
  randQty_eq_of_forall_evalLex P fun π ↦ by simp

/-- Commutativity of conjunction for random quantities: `X_{t \land s} = X_{s \land t}`. -/
theorem randQty_inf_comm [Finite A] [Nontrivial A] (P : CondProb A) (t s : CondTerm A) :
    randQty P (.inf t s) = randQty P (.inf s t) :=
  randQty_eq_of_forall_evalLex P fun π ↦ by simp [Bool.and_comm]

/-- Associativity of conjunction for random quantities:
`X_{t \land (s \land r)} = X_{(t \land s) \land r}`. -/
theorem randQty_inf_assoc [Finite A] [Nontrivial A] (P : CondProb A) (t s r : CondTerm A) :
    randQty P (.inf t (.inf s r)) = randQty P (.inf (.inf t s) r) :=
  randQty_eq_of_forall_evalLex P fun π ↦ by simp [Bool.and_assoc]

/-- Contradiction law for random quantities: `X_{t \land \neg t} = 0`. -/
theorem randQty_inf_compl_self [Finite A] [Nontrivial A] (P : CondProb A) (t : CondTerm A) :
    randQty P (.inf t (.compl t)) = 0 := by
  ext w
  rw [randQty_eq_of_forall_evalLex P (t := .inf t (.compl t)) (s := .bot)
    (fun π ↦ by simp), randQty_bot]
  rfl

/-- De Morgan law for random quantities: `X_{\neg(t \land s)} = X_{\neg t \lor \neg s}`. -/
theorem randQty_compl_inf [Finite A] [Nontrivial A] (P : CondProb A) (t s : CondTerm A) :
    randQty P (.compl (.inf t s)) = randQty P (.sup (.compl t) (.compl s)) :=
  randQty_eq_of_forall_evalLex P fun π ↦ by simp [Bool.not_and]

/-- Distributivity of conjunction over disjunction for random quantities:
`X_{t \land (s \lor r)} = X_{(t \land s) \lor (t \land r)}`. -/
theorem randQty_inf_sup_left [Finite A] [Nontrivial A] (P : CondProb A) (t s r : CondTerm A) :
    randQty P (.inf t (.sup s r)) = randQty P (.sup (.inf t s) (.inf t r)) :=
  randQty_eq_of_forall_evalLex P fun π ↦ by simp [Bool.and_or_distrib_left]

private theorem sum_randQty_omegaTerm [Finite A] [Nontrivial A] (P : CondProb A) (w : Atom A) :
    let _ : Fintype (AtomPerm A) := Fintype.ofFinite (AtomPerm A)
    ∑ π : AtomPerm A, randQty P (omegaTerm π) w = 1 := by
  intro _
  let _ : Fintype (AtomPerm A) := Fintype.ofFinite (AtomPerm A)
  have h := randQty_eq_sum_omegaTerm P .top w
  simp only [randQty_top, evalLex_top, ↓reduceIte] at h
  exact h.symm

/-- Inclusion-exclusion identity for disjunctions: `X_{t \lor s} = X_t + X_s - X_{t \land s}`. -/
theorem randQty_sup_eq_add_sub [Finite A] [Nontrivial A] (P : CondProb A) (t s : CondTerm A) :
    randQty P (.sup t s) = fun w ↦ randQty P t w + randQty P s w - randQty P (.inf t s) w := by
  classical
  let _ : Fintype (AtomPerm A) := Fintype.ofFinite (AtomPerm A)
  ext w
  rw [randQty_eq_sum_omegaTerm P (.sup t s) w, randQty_eq_sum_omegaTerm P t w,
    randQty_eq_sum_omegaTerm P s w, randQty_eq_sum_omegaTerm P (.inf t s) w]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [evalLex_sup, evalLex_inf]
  cases evalLex π t <;> cases evalLex π s <;> simp

/-- Complementation identity for random quantities: `X_{\neg t} = 1 - X_t`. -/
theorem randQty_compl_eq_one_sub [Finite A] [Nontrivial A] (P : CondProb A) (t : CondTerm A) :
    randQty P (.compl t) = fun w ↦ 1 - randQty P t w := by
  classical
  let _ : Fintype (AtomPerm A) := Fintype.ofFinite (AtomPerm A)
  ext w
  rw [← sum_randQty_omegaTerm P w, randQty_eq_sum_omegaTerm P (.compl t) w,
    randQty_eq_sum_omegaTerm P t w]
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [evalLex_compl]
  cases evalLex π t <;> simp

/-- Involution of complementation for random quantities: `X_{\neg \neg t} = X_t`. -/
theorem randQty_compl_compl [Finite A] [Nontrivial A] (P : CondProb A) (t : CondTerm A) :
    randQty P (.compl (.compl t)) = randQty P t :=
  randQty_eq_of_forall_evalLex P fun π ↦ by simp

/-- Absorption of antecedent weakening: if `a \le b`, then
`X_{(a \mid b) \land (a \mid b \lor c)} = X_{(a \mid b \lor c)}`. -/
theorem randQty_inf_sup_antecedent [Finite A] [Nontrivial A] (P : CondProb A) {a : A}
    {b : NonBot A} (c : A)
    (hbc : b.1 ⊔ c ≠ ⊥ := fun h ↦ b.2 (le_bot_iff.mp (le_sup_left.trans h.le)))
    (hab : a ≤ b.1) :
    randQty P (.inf (basicTerm a b) (basicTerm a ⟨b.1 ⊔ c, hbc⟩)) =
      randQty P (basicTerm a ⟨b.1 ⊔ c, hbc⟩) := by
  refine randQty_eq_of_forall_evalLex P fun π ↦ ?_
  let bc : NonBot A := ⟨b.1 ⊔ c, hbc⟩
  rw [evalLex_inf]
  set x := evalLex π (basicTerm a b)
  set y := evalLex π (basicTerm a bc)
  cases hy : y with
  | false => simp
  | true =>
    have hm_bc : Models (π (lexMinIdx π bc)) a := (evalLex_basicTerm_eq_true π a bc).mp hy
    have hm_b : Models (π (lexMinIdx π bc)) b.1 := Models.mono hab hm_bc
    have hidx : lexMinIdx π b = lexMinIdx π bc := by
      rw [lexMinIdx_eq_iff]
      refine ⟨hm_b, fun j hj hjb ↦ ?_⟩
      exact (models_lexMinIdx π bc).2 j hj (Models.mono le_sup_left hjb)
    have hx : x = true := by
      change evalLex π (basicTerm a b) = true
      rw [evalLex_basicTerm_eq_true, hidx]
      exact hm_bc
    simp [hx]

end RandQtyProperties

/-! ### The Boolean algebra `T(A)` (Theorem 4.5, Remark 4.6, Proposition 4.7) -/

section AlgebraTA

/-- Semantic equivalence `t \equiv s` on `\mathbb{T}(A)` defined by equality of random quantities
`X_t = X_s` under every conditional probability `P : CondProb A`. -/
@[expose] def condTermSetoid (A : Type*) [BooleanAlgebra A] [Finite A] [Nontrivial A] :
    Setoid (CondTerm A) where
  r t s := ∀ P : CondProb A, randQty P t = randQty P s
  iseqv :=
    { refl := fun _ _ ↦ rfl
      symm := fun h P ↦ (h P).symm
      trans := fun h₁ h₂ P ↦ (h₁ P).trans (h₂ P) }

/-- Definitional unfolding of `condTermSetoid`. -/
lemma condTermSetoid_rel_iff {A : Type*} [BooleanAlgebra A] [Finite A] [Nontrivial A]
    {t s : CondTerm A} :
    (condTermSetoid A).r t s ↔ ∀ P : CondProb A, randQty P t = randQty P s := Iff.rfl

/-- The quotient Boolean algebra `\mathcal{T}(\mathbf{A}) = \mathbb{T}(A) / \mathord\equiv` of
compound conditionals represented as random quantities. -/
@[expose] def CondRandAlgebra (A : Type*) [BooleanAlgebra A] [Finite A] [Nontrivial A] : Type _ :=
  Quotient (condTermSetoid A)

namespace CondRandAlgebra

variable {A : Type*} [BooleanAlgebra A] [Finite A] [Nontrivial A]

/-- Canonical quotient projection `CondTerm A → CondRandAlgebra A`. -/
@[expose] def mk (t : CondTerm A) : CondRandAlgebra A := Quotient.mk (condTermSetoid A) t

lemma mk_def (t : CondTerm A) : mk t = Quotient.mk (condTermSetoid A) t := by rfl

theorem mk_surjective : Function.Surjective (mk (A := A)) := Quotient.mk_surjective

theorem ind {motive : CondRandAlgebra A → Prop} (h : ∀ t : CondTerm A, motive (mk t))
    (x : CondRandAlgebra A) : motive x :=
  Quotient.ind h x

theorem mk_eq_mk_iff {t s : CondTerm A} :
    mk t = mk s ↔ ∀ P : CondProb A, randQty P t = randQty P s :=
  Quotient.eq (r := condTermSetoid A)

theorem mk_eq_mk_iff_evalLex {t s : CondTerm A} :
    mk t = mk s ↔ ∀ π : AtomPerm A, evalLex π t = evalLex π s :=
  mk_eq_mk_iff.trans (equiv_iff_forall_evalLex t s)

/-- Lexicographic evaluation map `\mathcal{T}(\mathbf{A}) \to (\mathrm{AtomPerm}\;A \to Bool)`
used to verify the Boolean algebra axioms and construct `evalLexOrderIso`. -/
noncomputable def evalLexHomFun (x : CondRandAlgebra A) (π : AtomPerm A) : Bool :=
  Quotient.lift (fun t π' ↦ evalLex π' t)
    (fun t s h ↦ funext fun π' ↦ (equiv_iff_forall_evalLex t s).mp h π') x π

@[simp]
theorem evalLexHomFun_mk (t : CondTerm A) (π : AtomPerm A) :
    evalLexHomFun (mk t) π = evalLex π t := by
  rfl

theorem evalLexHomFun_injective : Function.Injective (evalLexHomFun (A := A)) := by
  intro x y h
  induction x using ind with | h t =>
  induction y using ind with | h s =>
  exact mk_eq_mk_iff_evalLex.mpr fun π ↦ congrFun h π

private lemma mk_bot_eq :
    mk (.bot : CondTerm A) = mk (basicTerm ⊥ ⟨⊤, top_ne_bot⟩) := by
  rw [mk_eq_mk_iff_evalLex]
  intro π
  rw [evalLex_bot]
  symm
  rw [Bool.eq_false_iff]
  intro h
  exact not_models_bot _ ((evalLex_basicTerm_eq_true π ⊥ ⟨⊤, top_ne_bot⟩).mp h)

private lemma mk_top_eq :
    mk (.top : CondTerm A) = mk (basicTerm ⊤ ⟨⊤, top_ne_bot⟩) := by
  rw [mk_eq_mk_iff_evalLex]
  intro π
  rw [evalLex_top]
  symm
  rw [evalLex_basicTerm_eq_true]
  exact models_top _

/-- The quotient `CondRandAlgebra A` (`\mathcal{T}(\mathbf{A})`) forms a Boolean algebra. -/
noncomputable instance instBooleanAlgebra : BooleanAlgebra (CondRandAlgebra A) where
  sup := Quotient.map₂ (sa := condTermSetoid A) (sb := condTermSetoid A) (sc := condTermSetoid A)
    .sup fun _ _ h₁ _ _ h₂ ↦ randQty_sup_congr h₁ h₂
  inf := Quotient.map₂ (sa := condTermSetoid A) (sb := condTermSetoid A) (sc := condTermSetoid A)
    .inf fun _ _ h₁ _ _ h₂ ↦ randQty_inf_congr h₁ h₂
  compl := Quotient.map (sa := condTermSetoid A) (sb := condTermSetoid A)
    .compl fun _ _ h ↦ randQty_compl_congr h
  sdiff := Quotient.map₂ (sa := condTermSetoid A) (sb := condTermSetoid A) (sc := condTermSetoid A)
    (fun t s ↦ .inf t (.compl s))
    fun _ _ h₁ _ _ h₂ ↦ randQty_inf_congr h₁ (randQty_compl_congr h₂)
  himp := Quotient.map₂ (sa := condTermSetoid A) (sb := condTermSetoid A) (sc := condTermSetoid A)
    (fun t s ↦ .sup s (.compl t))
    fun _ _ h₁ _ _ h₂ ↦ randQty_sup_congr h₂ (randQty_compl_congr h₁)
  top := mk (basicTerm ⊤ ⟨⊤, top_ne_bot⟩)
  bot := mk (basicTerm ⊥ ⟨⊤, top_ne_bot⟩)
  le := Quotient.lift₂ (s₁ := condTermSetoid A) (s₂ := condTermSetoid A)
    (fun t s ↦ ∀ π : AtomPerm A, evalLex π t ≤ evalLex π s)
    fun _ _ _ _ h₁ h₂ ↦ propext ⟨
      fun h π ↦ by
        rw [← (equiv_iff_forall_evalLex _ _).mp h₁ π, ← (equiv_iff_forall_evalLex _ _).mp h₂ π]
        exact h π,
      fun h π ↦ by
        rw [(equiv_iff_forall_evalLex _ _).mp h₁ π, (equiv_iff_forall_evalLex _ _).mp h₂ π]
        exact h π⟩
  le_refl x := by
    induction x using ind with | h t =>
    intro π; exact le_rfl
  le_trans x y z := by
    induction x using ind with | h t =>
    induction y using ind with | h s =>
    induction z using ind with | h r =>
    intro h₁ h₂ π
    exact (h₁ π).trans (h₂ π)
  le_antisymm x y := by
    induction x using ind with | h t =>
    induction y using ind with | h s =>
    intro h₁ h₂
    exact mk_eq_mk_iff_evalLex.mpr fun π ↦ le_antisymm (h₁ π) (h₂ π)
  le_sup_left x y := by
    induction x using ind with | h t =>
    induction y using ind with | h s =>
    intro π
    rw [evalLex_sup]; cases evalLex π t <;> cases evalLex π s <;> decide
  le_sup_right x y := by
    induction x using ind with | h t =>
    induction y using ind with | h s =>
    intro π
    rw [evalLex_sup]; cases evalLex π t <;> cases evalLex π s <;> decide
  sup_le x y z := by
    induction x using ind with | h t =>
    induction y using ind with | h s =>
    induction z using ind with | h r =>
    intro h₁ h₂ π
    rw [evalLex_sup]
    have h₁π : evalLex π t ≤ evalLex π r := h₁ π
    have h₂π : evalLex π s ≤ evalLex π r := h₂ π
    have hm : (evalLex π t || evalLex π s) = max (evalLex π t) (evalLex π s) := by
      cases evalLex π t <;> cases evalLex π s <;> rfl
    rw [hm]
    exact max_le h₁π h₂π
  inf_le_left x y := by
    induction x using ind with | h t =>
    induction y using ind with | h s =>
    intro π
    rw [evalLex_inf]; cases evalLex π t <;> cases evalLex π s <;> decide
  inf_le_right x y := by
    induction x using ind with | h t =>
    induction y using ind with | h s =>
    intro π
    rw [evalLex_inf]; cases evalLex π t <;> cases evalLex π s <;> decide
  le_inf x y z := by
    induction x using ind with | h t =>
    induction y using ind with | h s =>
    induction z using ind with | h r =>
    intro h₁ h₂ π
    rw [evalLex_inf]
    have h₁π : evalLex π t ≤ evalLex π s := h₁ π
    have h₂π : evalLex π t ≤ evalLex π r := h₂ π
    have hm : (evalLex π s && evalLex π r) = min (evalLex π s) (evalLex π r) := by
      cases evalLex π s <;> cases evalLex π r <;> rfl
    rw [hm]
    exact le_min h₁π h₂π
  le_sup_inf x y z := by
    induction x using ind with | h t =>
    induction y using ind with | h s =>
    induction z using ind with | h r =>
    intro π
    rw [evalLex_inf, evalLex_sup, evalLex_sup, evalLex_sup, evalLex_inf]
    cases evalLex π t <;> cases evalLex π s <;> cases evalLex π r <;> decide
  inf_compl_le_bot x := by
    induction x using ind with | h t =>
    intro π
    rw [evalLex_inf, evalLex_compl]
    simp
  top_le_sup_compl x := by
    induction x using ind with | h t =>
    intro π
    have h1 : evalLex π (basicTerm ⊤ ⟨⊤, top_ne_bot⟩) = true :=
      (evalLex_basicTerm_eq_true π ⊤ ⟨⊤, top_ne_bot⟩).mpr (models_top _)
    change evalLex π (basicTerm ⊤ ⟨⊤, top_ne_bot⟩) ≤ evalLex π (.sup t (.compl t))
    rw [h1, evalLex_sup, evalLex_compl]
    cases evalLex π t <;> decide
  le_top x := by
    induction x using ind with | h t =>
    intro π
    have h1 : evalLex π (basicTerm ⊤ ⟨⊤, top_ne_bot⟩) = true :=
      (evalLex_basicTerm_eq_true π ⊤ ⟨⊤, top_ne_bot⟩).mpr (models_top _)
    change evalLex π t ≤ evalLex π (basicTerm ⊤ ⟨⊤, top_ne_bot⟩)
    rw [h1]; exact le_top
  bot_le x := by
    induction x using ind with | h t =>
    intro π
    have h0 : evalLex π (basicTerm ⊥ ⟨⊤, top_ne_bot⟩) = false := by
      rw [Bool.eq_false_iff]
      intro h
      exact not_models_bot _ ((evalLex_basicTerm_eq_true π ⊥ ⟨⊤, top_ne_bot⟩).mp h)
    change evalLex π (basicTerm ⊥ ⟨⊤, top_ne_bot⟩) ≤ evalLex π t
    rw [h0]; exact bot_le
  sdiff_eq x y := by
    induction x using ind with | h t =>
    induction y using ind with | h s =>
    rfl
  himp_eq x y := by
    induction x using ind with | h t =>
    induction y using ind with | h s =>
    rfl

@[simp]
theorem mk_sup (t s : CondTerm A) : mk (.sup t s) = mk t ⊔ mk s := by rfl

@[simp]
theorem mk_inf (t s : CondTerm A) : mk (.inf t s) = mk t ⊓ mk s := by rfl

@[simp]
theorem mk_compl (t : CondTerm A) : mk (.compl t) = (mk t)ᶜ := by rfl

@[simp]
theorem mk_bot : mk (.bot : CondTerm A) = ⊥ := mk_bot_eq

@[simp]
theorem mk_top : mk (.top : CondTerm A) = ⊤ := mk_top_eq

theorem le_iff_forall_evalLex {x y : CondRandAlgebra A} :
    x ≤ y ↔ ∀ π : AtomPerm A, evalLexHomFun x π ≤ evalLexHomFun y π := by
  induction x using ind with | h t =>
  induction y using ind with | h s =>
  rfl

instance instNontrivial : Nontrivial (CondRandAlgebra A) := by
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
  let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
  let π₀ : AtomPerm A :=
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := Atom A)).symm).symm
  have h0 := congrFun (congrArg evalLexHomFun h) π₀
  rw [← mk_bot, ← mk_top, evalLexHomFun_mk, evalLexHomFun_mk, evalLex_bot, evalLex_top] at h0
  exact Bool.false_ne_true h0

/-- Bounded lattice homomorphism realizing `CondRandAlgebra A → (AtomPerm A → Bool)`. -/
noncomputable def evalLexHom : BoundedLatticeHom (CondRandAlgebra A) (AtomPerm A → Bool) where
  toFun := evalLexHomFun
  map_sup' x y := by
    induction x using ind with | h t =>
    induction y using ind with | h s =>
    ext π
    rw [← mk_sup]
    change evalLex π (.sup t s) = max (evalLexHomFun (mk t) π) (evalLexHomFun (mk s) π)
    rw [evalLexHomFun_mk, evalLexHomFun_mk, evalLex_sup]
    cases evalLex π t <;> cases evalLex π s <;> rfl
  map_inf' x y := by
    induction x using ind with | h t =>
    induction y using ind with | h s =>
    ext π
    rw [← mk_inf]
    change evalLex π (.inf t s) = min (evalLexHomFun (mk t) π) (evalLexHomFun (mk s) π)
    rw [evalLexHomFun_mk, evalLexHomFun_mk, evalLex_inf]
    cases evalLex π t <;> cases evalLex π s <;> rfl
  map_top' := by ext π; rw [← mk_top, evalLexHomFun_mk, evalLex_top]; rfl
  map_bot' := by ext π; rw [← mk_bot, evalLexHomFun_mk, evalLex_bot]; rfl

/-- Explicit order isomorphism `\mathcal{T}(\mathbf{A}) \simeq_o (\mathrm{AtomPerm}\;A \to Bool)`.
-/
noncomputable def evalLexOrderIso : CondRandAlgebra A ≃o (AtomPerm A → Bool) where
  toFun := evalLexHomFun
  invFun f := by
    classical
    let _ : Fintype (AtomPerm A) := Fintype.ofFinite (AtomPerm A)
    exact (Finset.univ.filter fun π : AtomPerm A ↦ f π = true).sup fun π ↦ mk (omegaTerm π)
  left_inv x := by
    classical
    let _ : Fintype (AtomPerm A) := Fintype.ofFinite (AtomPerm A)
    apply evalLexHomFun_injective
    change evalLexHom ((Finset.univ.filter fun π ↦ evalLexHomFun x π = true).sup
      fun π ↦ mk (omegaTerm π)) = evalLexHomFun x
    rw [map_finset_sup]
    ext π₀
    change (Finset.univ.filter fun π ↦ evalLexHomFun x π = true).sup
      (fun π π' ↦ evalLexHom (mk (omegaTerm π)) π') π₀ = evalLexHomFun x π₀
    rw [Finset.sup_apply]
    change (Finset.univ.filter fun π ↦ evalLexHomFun x π = true).sup
      (fun π ↦ evalLex π₀ (omegaTerm π)) = evalLexHomFun x π₀
    by_cases hx : evalLexHomFun x π₀ = true
    · rw [hx]
      refine le_antisymm le_top ?_
      exact ((evalLex_omegaTerm_iff π₀ π₀).mpr rfl).symm.trans_le
        (Finset.le_sup (f := fun π ↦ evalLex π₀ (omegaTerm π))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ π₀, hx⟩))
    · have hxf : evalLexHomFun x π₀ = false := Bool.eq_false_iff.mpr hx
      rw [hxf]
      change _ = (⊥ : Bool)
      rw [Finset.sup_eq_bot_iff]
      intro π hπ
      have hne : π₀ ≠ π := fun heq ↦ by
        rw [Finset.mem_filter] at hπ
        subst heq
        exact hx hπ.2
      change evalLex π₀ (omegaTerm π) = false
      rw [Bool.eq_false_iff, ne_eq, evalLex_omegaTerm_iff]
      exact hne
  right_inv f := by
    classical
    let _ : Fintype (AtomPerm A) := Fintype.ofFinite (AtomPerm A)
    change evalLexHom ((Finset.univ.filter fun π ↦ f π = true).sup
      fun π ↦ mk (omegaTerm π)) = f
    rw [map_finset_sup]
    ext π₀
    rw [Finset.sup_apply]
    change (Finset.univ.filter fun π ↦ f π = true).sup
      (fun π ↦ evalLex π₀ (omegaTerm π)) = f π₀
    by_cases hf : f π₀ = true
    · rw [hf]
      refine le_antisymm le_top ?_
      exact ((evalLex_omegaTerm_iff π₀ π₀).mpr rfl).symm.trans_le
        (Finset.le_sup (f := fun π ↦ evalLex π₀ (omegaTerm π))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ π₀, hf⟩))
    · have hff : f π₀ = false := Bool.eq_false_iff.mpr hf
      rw [hff]
      change _ = (⊥ : Bool)
      rw [Finset.sup_eq_bot_iff]
      intro π hπ
      have hne : π₀ ≠ π := fun heq ↦ by
        rw [Finset.mem_filter] at hπ
        subst heq
        exact hf hπ.2
      change evalLex π₀ (omegaTerm π) = false
      rw [Bool.eq_false_iff, ne_eq, evalLex_omegaTerm_iff]
      exact hne
  map_rel_iff' := le_iff_forall_evalLex.symm

@[simp]
theorem evalLexOrderIso_apply (x : CondRandAlgebra A) :
    evalLexOrderIso x = evalLexHomFun x := by rfl

instance instFinite : Finite (CondRandAlgebra A) :=
  Finite.of_equiv (AtomPerm A → Bool) evalLexOrderIso.symm.toEquiv

/-- Lattice order characterization in `\mathcal{T}(\mathbf{A})`: `[t] \le [s]` iff
`[t] \sqcap [s] = [t]` iff `X_{t \land s} = X_t` for all `P`. -/
theorem le_iff_inf_eq {x y : CondRandAlgebra A} : x ≤ y ↔ x ⊓ y = x :=
  inf_eq_left.symm

theorem mk_le_mk_iff {t s : CondTerm A} :
    mk t ≤ mk s ↔ ∀ P : CondProb A, randQty P (.inf t s) = randQty P t := by
  rw [le_iff_inf_eq, ← mk_inf, mk_eq_mk_iff]

/-- Self-conditioning identity `[(a \mid a)] = 1` in `\mathcal{T}(\mathbf{A})`. -/
@[simp]
theorem mk_basicTerm_self (a : NonBot A) : mk (basicTerm a.1 a) = ⊤ := by
  rw [← mk_top, mk_eq_mk_iff]
  intro P
  ext w
  rw [randQty_basicTerm, randQty_top]
  by_cases h : Models w a.1
  · simp [h]
  · simp [h, P.eval_self a]

/-- Same-antecedent conjunction identity `[(a \mid b) \land (c \mid b)] = [(a \land c \mid b)]`
in `\mathcal{T}(\mathbf{A})`. -/
theorem mk_inf_basicTerm_same_antecedent (a c : A) (b : NonBot A) :
    mk (.inf (basicTerm a b) (basicTerm c b)) = mk (basicTerm (a ⊓ c) b) :=
  mk_eq_mk_iff.mpr fun P ↦ randQty_inf_same_antecedent P a c b

/-- Complementation identity `[\neg(a \mid b)] = [(\bar{a} \mid b)]` in
`\mathcal{T}(\mathbf{A})`. -/
theorem compl_mk_basicTerm (a : A) (b : NonBot A) :
    (mk (basicTerm a b))ᶜ = mk (basicTerm aᶜ b) := by
  rw [← mk_compl, mk_eq_mk_iff]
  intro P
  exact (randQty_compl_basicTerm P a b).2

/-- Consequent-antecedent absorption `[(a \land b \mid b)] = [(a \mid b)]` in
`\mathcal{T}(\mathbf{A})`. -/
@[simp]
theorem mk_basicTerm_inf_antecedent (a : A) (b : NonBot A) :
    mk (basicTerm (a ⊓ b.1) b) = mk (basicTerm a b) := by
  rw [mk_eq_mk_iff]
  intro P
  ext w
  simp only [randQty_basicTerm, models_inf_iff, P.eval_inf_right]
  by_cases hwb : Models w b.1 <;> by_cases hwa : Models w a <;> simp [hwb, hwa]

/-- Restricted chaining in `\mathcal{T}(\mathbf{A})`: if `a \le b \le c`, then
`[(a \mid b) \land (b \mid c)] = [(a \mid c)]`. -/
theorem mk_inf_basicTerm_chain {a : A} {b c : NonBot A} (hab : a ≤ b.1) (hbc : b.1 ≤ c.1) :
    mk (.inf (basicTerm a b) (basicTerm b.1 c)) = mk (basicTerm a c) :=
  mk_eq_mk_iff.mpr fun P ↦ randQty_inf_chain P hab hbc

/-- Antecedent weakening order in `\mathcal{T}(\mathbf{A})`: if `a \le b`, then
`[(a \mid b \lor c)] \le [(a \mid b)]` for all `c`. -/
theorem mk_basicTerm_sup_le {a : A} {b : NonBot A} (c : A)
    (hbc : b.1 ⊔ c ≠ ⊥ := fun h ↦ b.2 (le_bot_iff.mp (le_sup_left.trans h.le)))
    (hab : a ≤ b.1) :
    mk (basicTerm a ⟨b.1 ⊔ c, hbc⟩) ≤ mk (basicTerm a b) := by
  rw [mk_le_mk_iff]
  intro P
  rw [randQty_inf_comm]
  exact randQty_inf_sup_antecedent P c hbc hab

end CondRandAlgebra

end AlgebraTA

end Papers.arxiv_2204_14131
