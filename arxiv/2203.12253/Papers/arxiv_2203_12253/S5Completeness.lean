module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "Inquisitive Logic as an Epistemic Logic of Knowing
How", arXiv:2203.12253 (https://arxiv.org/abs/2203.12253; DOI: 10.1016/j.apal.2022.103145).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2203_12253.ModalSystems

/-!
# $\mathbf{S5}$ Normal Form, Finite-Model Completeness, and Decidability
(`arXiv:2203.12253`, Section 4)

Meyer–van der Hoek (1995) $\mathbf{S5}$ conjunctive normal form (`S5Clause`, `toS5CNF`),
provable equivalence `φ ↔ cnfToModal (toS5CNF φ)` in `S5Proves`, finite `ULift (Fin n)`
countermodel completeness over all equivalence frames and `InfoModel`s, and computable
decidability (`instDecidablePredS5Proves`, `decidableS5Valid`).

## Main declarations

- `Papers.arxiv_2203_12253.S5Clause`, `Papers.arxiv_2203_12253.S5Clause.toModal`,
  `Papers.arxiv_2203_12253.S5Clause.orClause`, `Papers.arxiv_2203_12253.S5Clause.negClause`,
  `Papers.arxiv_2203_12253.S5Clause.boxClause`.
- `Papers.arxiv_2203_12253.cnfToModal`, `Papers.arxiv_2203_12253.orCNF`,
  `Papers.arxiv_2203_12253.negCNF`, `Papers.arxiv_2203_12253.toS5CNF`,
  `Papers.arxiv_2203_12253.s5Proves_biimp_toS5CNF`.
- `Papers.arxiv_2203_12253.s5Clause_validInAllInfoModels_iff`,
  `Papers.arxiv_2203_12253.s5Proves_s5Clause_iff_taut`,
  `Papers.arxiv_2203_12253.s5Proves_iff_forall_mem_toS5CNF`,
  `Papers.arxiv_2203_12253.s5Proves_iff_forall_validInInfoModel`,
  `Papers.arxiv_2203_12253.s5Proves_iff_forall_validOnEquivFrame`.
- `Papers.arxiv_2203_12253.S5Clause.isValidBool`, `Papers.arxiv_2203_12253.s5IsValidBool`,
  `Papers.arxiv_2203_12253.s5IsValidBool_eq_true_iff`,
  `Papers.arxiv_2203_12253.instDecidablePredS5Proves`,
  `Papers.arxiv_2203_12253.decidableS5Valid`.

## Source correspondence

Supports Section 4 (, Completeness, Decidability, L1434–1473) of
`main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_12253

universe u w

/-! ### $\mathbf{S5}$ Normal Form, Finite-Model Completeness, and Decidability -/

section S5NormalFormCompleteness

variable {P : Type u} {W : Type w}

/-- Disjunctive normal clause `α ∨ ◇β ∨ ⋁_{γ ∈ ks} □γ` in the $\mathbf{S5}$ normal form
(Meyer–van der Hoek 1995; cited at Section 4, L1438). -/
structure S5Clause (P : Type u) where
  /-- Classical propositional disjunct `α`. -/
  prop : IntFormula P
  /-- Diamond propositional argument `β` (`◇β`, corresponding to `K̂ β`). -/
  kHat : IntFormula P
  /-- List of box propositional arguments `γᵢ` (`□γᵢ`, corresponding to `K γᵢ`). -/
  ks : List (IntFormula P)
  deriving DecidableEq

namespace S5Clause

@[ext]
lemma ext {c₁ c₂ : S5Clause P} (hp : c₁.prop = c₂.prop) (hk : c₁.kHat = c₂.kHat)
    (hks : c₁.ks = c₂.ks) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [mk.injEq]; exact ⟨hp, hk, hks⟩

/-- Modal realization `α ∨ ◇β ∨ ⋁_{γ ∈ ks} □γ` of an `S5Clause P`. -/
def toModal (c : S5Clause P) : ModalFormula P :=
  (ofIntFormulaModal c.prop).or
    ((ofIntFormulaModal c.kHat).dia.or
      (ModalFormula.disjList (c.ks.map fun γ ↦ (ofIntFormulaModal γ).box)))

lemma toModal_def (c : S5Clause P) :
    c.toModal =
      (ofIntFormulaModal c.prop).or
        ((ofIntFormulaModal c.kHat).dia.or
          (ModalFormula.disjList (c.ks.map fun γ ↦ (ofIntFormulaModal γ).box))) := rfl

/-- Disjunction of two `S5Clause`s, merging their `kHat` disjuncts via `◇β₁ ∨ ◇β₂ ↔ ◇(β₁ ∨ β₂)`.
-/
def orClause (c₁ c₂ : S5Clause P) : S5Clause P where
  prop := c₁.prop.or c₂.prop
  kHat := c₁.kHat.or c₂.kHat
  ks := c₁.ks ++ c₂.ks

lemma orClause_def (c₁ c₂ : S5Clause P) :
    c₁.orClause c₂ = ⟨c₁.prop.or c₂.prop, c₁.kHat.or c₂.kHat, c₁.ks ++ c₂.ks⟩ := rfl

/-- Negation of a single `S5Clause` as a conjunction of clauses. -/
def negClause (c : S5Clause P) : List (S5Clause P) :=
  [⟨c.prop.neg, .bot, []⟩, ⟨.bot, .bot, [c.kHat.neg]⟩] ++
    c.ks.map fun γ ↦ ⟨.bot, γ.neg, []⟩

/-- Box reduction of a single `S5Clause`: `□ (α ∨ ◇β ∨ ⋁□γᵢ) ↔ ◇β ∨ □α ∨ ⋁□γᵢ`. -/
def boxClause (c : S5Clause P) : S5Clause P where
  prop := .bot
  kHat := c.kHat
  ks := c.prop :: c.ks

lemma boxClause_def (c : S5Clause P) :
    c.boxClause = ⟨.bot, c.kHat, c.prop :: c.ks⟩ := rfl

end S5Clause

/-- Conjunction of a list of `S5Clause P` as a `ModalFormula P`. -/
def cnfToModal (cs : List (S5Clause P)) : ModalFormula P :=
  ModalFormula.conjList (cs.map S5Clause.toModal)

lemma cnfToModal_def (cs : List (S5Clause P)) :
    cnfToModal cs = ModalFormula.conjList (cs.map S5Clause.toModal) := rfl

@[simp]
lemma cnfToModal_nil : cnfToModal ([] : List (S5Clause P)) = .top := rfl

@[simp]
lemma cnfToModal_cons (c : S5Clause P) (cs : List (S5Clause P)) :
    cnfToModal (c :: cs) = c.toModal.and (cnfToModal cs) := rfl

/-- Distributive disjunction of two `S5` CNFs. -/
def orCNF (cs₁ cs₂ : List (S5Clause P)) : List (S5Clause P) :=
  cs₁.flatMap fun c₁ ↦ cs₂.map fun c₂ ↦ c₁.orClause c₂

/-- Negation of an `S5` CNF via De Morgan distribution. -/
def negCNF : List (S5Clause P) → List (S5Clause P)
  | [] => [⟨.bot, .bot, []⟩]
  | c :: cs => orCNF c.negClause (negCNF cs)

/-- Reduction of any `ModalFormula P` to a list of `S5Clause P`. -/
def toS5CNF : ModalFormula P → List (S5Clause P)
  | .var p => [⟨.var p, .bot, []⟩]
  | .top => []
  | .bot => [⟨.bot, .bot, []⟩]
  | .and φ ψ => toS5CNF φ ++ toS5CNF ψ
  | .or φ ψ => orCNF (toS5CNF φ) (toS5CNF ψ)
  | .neg φ => negCNF (toS5CNF φ)
  | .box φ => (toS5CNF φ).map S5Clause.boxClause
  | .dia φ => negCNF ((negCNF (toS5CNF φ)).map S5Clause.boxClause)

private lemma disjList_append_biimp (l₁ l₂ : List (ModalFormula P)) :
    S5Proves (modalBiimp (ModalFormula.disjList (l₁ ++ l₂))
      ((ModalFormula.disjList l₁).or (ModalFormula.disjList l₂))) := by
  induction l₁ with
  | nil =>
    rw [List.nil_append, ModalFormula.disjList_nil]
    exact .taut fun v ↦ by
      simp only [modalPropEval_biimp, modalPropEval_or, modalPropEval_bot]
      cases modalPropEval v (.disjList l₂) <;> decide
  | cons a l ih =>
    rw [List.cons_append, ModalFormula.disjList_cons, ModalFormula.disjList_cons]
    exact S5Proves.biimp_trans (S5Proves.or_congr (S5Proves.biimp_refl a) ih) (.taut fun v ↦ by
      simp only [modalPropEval_biimp, modalPropEval_or]
      cases modalPropEval v a <;> cases modalPropEval v (.disjList l) <;>
        cases modalPropEval v (.disjList l₂) <;> decide)

private lemma s5Proves_orClause_biimp (c₁ c₂ : S5Clause P) :
    S5Proves (modalBiimp (c₁.orClause c₂).toModal (c₁.toModal.or c₂.toModal)) := by
  rw [S5Clause.orClause_def, S5Clause.toModal_def, S5Clause.toModal_def, S5Clause.toModal_def]
  have h1 : S5Proves (modalBiimp (ofIntFormulaModal (c₁.prop.or c₂.prop))
      ((ofIntFormulaModal c₁.prop).or (ofIntFormulaModal c₂.prop))) := by
    rw [ofIntFormulaModal_or]; exact S5Proves.biimp_refl _
  have h2 : S5Proves (modalBiimp (ofIntFormulaModal (c₁.kHat.or c₂.kHat)).dia
      ((ofIntFormulaModal c₁.kHat).dia.or (ofIntFormulaModal c₂.kHat).dia)) := by
    rw [ofIntFormulaModal_or]; exact S5Proves.dia_or_biimp _ _
  have h3 : S5Proves (modalBiimp
      (ModalFormula.disjList ((c₁.ks ++ c₂.ks).map fun γ ↦ (ofIntFormulaModal γ).box))
      ((ModalFormula.disjList (c₁.ks.map fun γ ↦ (ofIntFormulaModal γ).box)).or
        (ModalFormula.disjList (c₂.ks.map fun γ ↦ (ofIntFormulaModal γ).box)))) := by
    rw [List.map_append]; exact disjList_append_biimp _ _
  have hcomb := S5Proves.or_congr h1 (S5Proves.or_congr h2 h3)
  exact S5Proves.biimp_trans hcomb (.taut fun v ↦ by
    simp only [modalPropEval_biimp, modalPropEval_or]
    cases modalPropEval v (ofIntFormulaModal c₁.prop) <;>
      cases modalPropEval v (ofIntFormulaModal c₂.prop) <;>
      cases modalPropEval v (ofIntFormulaModal c₁.kHat).dia <;>
      cases modalPropEval v (ofIntFormulaModal c₂.kHat).dia <;>
      cases modalPropEval v
        (ModalFormula.disjList (c₁.ks.map fun γ ↦ (ofIntFormulaModal γ).box)) <;>
      cases modalPropEval v
        (ModalFormula.disjList (c₂.ks.map fun γ ↦ (ofIntFormulaModal γ).box)) <;>
      decide)

private lemma cnfToModal_map_orClause_biimp (c₁ : S5Clause P) (cs₂ : List (S5Clause P)) :
    S5Proves (modalBiimp (cnfToModal (cs₂.map fun c₂ ↦ c₁.orClause c₂))
      (c₁.toModal.or (cnfToModal cs₂))) := by
  induction cs₂ with
  | nil =>
    rw [List.map_nil, cnfToModal_nil]
    exact .taut fun v ↦ by
      simp only [modalPropEval_biimp, modalPropEval_top, modalPropEval_or]
      cases modalPropEval v c₁.toModal <;> decide
  | cons c₂ cs₂ ih =>
    rw [List.map_cons, cnfToModal_cons, cnfToModal_cons]
    have hhead := s5Proves_orClause_biimp c₁ c₂
    have hcomb := S5Proves.and_congr hhead ih
    exact S5Proves.biimp_trans hcomb (.taut fun v ↦ by
      simp only [modalPropEval_biimp, modalPropEval_and, modalPropEval_or]
      cases modalPropEval v c₁.toModal <;> cases modalPropEval v c₂.toModal <;>
        cases modalPropEval v (cnfToModal cs₂) <;> decide)

private lemma cnfToModal_orCNF_biimp (cs₁ cs₂ : List (S5Clause P)) :
    S5Proves (modalBiimp (cnfToModal (orCNF cs₁ cs₂))
      ((cnfToModal cs₁).or (cnfToModal cs₂))) := by
  induction cs₁ with
  | nil =>
    rw [orCNF, List.flatMap_nil, cnfToModal_nil]
    exact .taut fun v ↦ by
      simp only [modalPropEval_biimp, modalPropEval_top, modalPropEval_or]
      cases modalPropEval v (cnfToModal cs₂) <;> decide
  | cons c₁ cs₁ ih =>
    rw [orCNF, List.flatMap_cons, cnfToModal_def, List.map_append]
    have happ : S5Proves (modalBiimp
        (ModalFormula.conjList ((cs₂.map fun c₂ ↦ c₁.orClause c₂).map S5Clause.toModal ++
          (cs₁.flatMap fun c ↦ cs₂.map fun c₂ ↦ c.orClause c₂).map S5Clause.toModal))
        ((cnfToModal (cs₂.map fun c₂ ↦ c₁.orClause c₂)).and
          (cnfToModal (orCNF cs₁ cs₂)))) :=
      S5Proves.conjList_append_biimp
        ((cs₂.map fun c₂ ↦ c₁.orClause c₂).map S5Clause.toModal)
        ((cs₁.flatMap fun c ↦ cs₂.map fun c₂ ↦ c.orClause c₂).map S5Clause.toModal)
    have hhead := cnfToModal_map_orClause_biimp c₁ cs₂
    have hcomb := S5Proves.biimp_trans happ (S5Proves.and_congr hhead ih)
    rw [cnfToModal_cons]
    exact S5Proves.biimp_trans hcomb (.taut fun v ↦ by
      simp only [modalPropEval_biimp, modalPropEval_and, modalPropEval_or]
      cases modalPropEval v c₁.toModal <;> cases modalPropEval v (cnfToModal cs₁) <;>
        cases modalPropEval v (cnfToModal cs₂) <;> decide)

private lemma dia_bot_biimp_bot :
    S5Proves (modalBiimp ((ofIntFormulaModal (.bot : IntFormula P)).dia) .bot) := by
  have h1 := S5Proves.diaDef (ofIntFormulaModal (.bot : IntFormula P))
  have hbox : S5Proves (ofIntFormulaModal (.bot : IntFormula P)).neg.box :=
    .nec (.taut fun v ↦ by simp)
  exact S5Proves.biimp_trans h1 (.mp (.taut fun v ↦ by
    simp only [modalPropEval_imp, modalPropEval_biimp, modalPropEval_neg, modalPropEval_bot,
      modalPropEval_box]
    cases v (ofIntFormulaModal (.bot : IntFormula P)).neg.box <;> decide) hbox)

private lemma clause_bot_bot_biimp (α : IntFormula P) :
    S5Proves (modalBiimp (({ prop := α, kHat := .bot, ks := [] } : S5Clause P).toModal)
      (ofIntFormulaModal α)) := by
  rw [S5Clause.toModal_def, List.map_nil, ModalFormula.disjList_nil]
  have hd := S5Proves.or_congr (S5Proves.biimp_refl (ofIntFormulaModal α))
    (S5Proves.or_congr dia_bot_biimp_bot (S5Proves.biimp_refl (.bot : ModalFormula P)))
  exact S5Proves.biimp_trans hd (.taut fun v ↦ by
    simp only [modalPropEval_biimp, modalPropEval_or, modalPropEval_bot]
    cases modalPropEval v (ofIntFormulaModal α) <;> decide)

private lemma clause_kHat_only_biimp (β : IntFormula P) :
    S5Proves (modalBiimp (({ prop := .bot, kHat := β, ks := [] } : S5Clause P).toModal)
      (ofIntFormulaModal β).dia) := by
  rw [S5Clause.toModal_def, List.map_nil, ModalFormula.disjList_nil]
  exact .taut fun v ↦ by
    simp only [modalPropEval_biimp, modalPropEval_or, ofIntFormulaModal_bot, modalPropEval_bot]
    cases modalPropEval v (ofIntFormulaModal β).dia <;> decide

private lemma clause_k_only_biimp (γ : IntFormula P) :
    S5Proves (modalBiimp (({ prop := .bot, kHat := .bot, ks := [γ] } : S5Clause P).toModal)
      (ofIntFormulaModal γ).box) := by
  rw [S5Clause.toModal_def, List.map_singleton, ModalFormula.disjList_cons,
    ModalFormula.disjList_nil]
  have hd := S5Proves.or_congr (S5Proves.biimp_refl (ofIntFormulaModal (.bot : IntFormula P)))
    (S5Proves.or_congr dia_bot_biimp_bot
      (S5Proves.biimp_refl ((ofIntFormulaModal γ).box.or .bot)))
  exact S5Proves.biimp_trans hd (.taut fun v ↦ by
    simp only [modalPropEval_biimp, modalPropEval_or, ofIntFormulaModal_bot, modalPropEval_bot]
    cases modalPropEval v (ofIntFormulaModal γ).box <;> decide)

private lemma cnfToModal_negClause_biimp (c : S5Clause P) :
    S5Proves (modalBiimp (cnfToModal c.negClause) c.toModal.neg) := by
  rw [S5Clause.negClause, List.cons_append, List.cons_append, List.nil_append,
    cnfToModal_cons, cnfToModal_cons]
  have h1 := clause_bot_bot_biimp c.prop.neg
  have hkHat : S5Proves (modalBiimp (ofIntFormulaModal c.kHat.neg).box
      (ofIntFormulaModal c.kHat).dia.neg) := by
    have harg : S5Proves (modalBiimp (ofIntFormulaModal c.kHat.neg)
        (ofIntFormulaModal c.kHat).neg) := by
      rw [ofIntFormulaModal_neg]
      exact .taut fun v ↦ by
        simp only [modalPropEval_biimp, modalPropEval_imp, modalPropEval_neg, modalPropEval_bot]
        cases modalPropEval v (ofIntFormulaModal c.kHat) <;> decide
    have hneg : S5Proves (modalBiimp (ofIntFormulaModal c.kHat).neg.box
        (ofIntFormulaModal c.kHat).neg.box.neg.neg) := by
      refine .taut fun v ↦ ?_
      simp only [modalPropEval_biimp, modalPropEval_neg, modalPropEval_box]
      cases v (ofIntFormulaModal c.kHat).neg.box <;> decide
    exact S5Proves.biimp_trans (S5Proves.box_congr harg)
      (S5Proves.biimp_trans hneg (S5Proves.neg_congr (S5Proves.biimp_symm (.diaDef _))))
  have h2' := S5Proves.biimp_trans (clause_k_only_biimp c.kHat.neg) hkHat
  have h3 : S5Proves (modalBiimp (cnfToModal (c.ks.map fun γ ↦ ⟨.bot, γ.neg, []⟩))
      (ModalFormula.disjList (c.ks.map fun γ ↦ (ofIntFormulaModal γ).box)).neg) := by
    induction c.ks with
    | nil =>
      rw [List.map_nil, List.map_nil, cnfToModal_nil, ModalFormula.disjList_nil]
      exact .taut fun v ↦ by simp
    | cons γ gs ih =>
      rw [List.map_cons, List.map_cons, cnfToModal_cons, ModalFormula.disjList_cons]
      have hγ : S5Proves (modalBiimp (ofIntFormulaModal γ.neg).dia
          (ofIntFormulaModal γ).box.neg) := by
        have harg : S5Proves (modalBiimp (ofIntFormulaModal γ.neg).neg
            (ofIntFormulaModal γ)) := by
          rw [ofIntFormulaModal_neg]
          exact .taut fun v ↦ by
            simp only [modalPropEval_biimp, modalPropEval_neg, modalPropEval_imp,
              modalPropEval_bot]
            cases modalPropEval v (ofIntFormulaModal γ) <;> decide
        exact S5Proves.biimp_trans (.diaDef _)
          (S5Proves.neg_congr (S5Proves.box_congr harg))
      have hhead := S5Proves.biimp_trans (clause_kHat_only_biimp γ.neg) hγ
      exact S5Proves.biimp_trans (S5Proves.and_congr hhead ih) (.taut fun v ↦ by
        simp only [modalPropEval_biimp, modalPropEval_and, modalPropEval_neg, modalPropEval_or]
        cases modalPropEval v (ofIntFormulaModal γ).box <;>
          cases modalPropEval v
            (ModalFormula.disjList (gs.map fun δ ↦ (ofIntFormulaModal δ).box)) <;>
          decide)
  have hprop : S5Proves (modalBiimp (ofIntFormulaModal c.prop.neg)
      (ofIntFormulaModal c.prop).neg) := by
    rw [ofIntFormulaModal_neg]
    exact .taut fun v ↦ by
      simp only [modalPropEval_biimp, modalPropEval_imp, modalPropEval_neg, modalPropEval_bot]
      cases modalPropEval v (ofIntFormulaModal c.prop) <;> decide
  have h1' := S5Proves.biimp_trans h1 hprop
  have hcomb := S5Proves.and_congr h1' (S5Proves.and_congr h2' h3)
  rw [S5Clause.toModal_def c]
  exact S5Proves.biimp_trans hcomb (.taut fun v ↦ by
    simp only [modalPropEval_biimp, modalPropEval_and, modalPropEval_neg, modalPropEval_or]
    cases modalPropEval v (ofIntFormulaModal c.prop) <;>
      cases modalPropEval v (ofIntFormulaModal c.kHat).dia <;>
      cases modalPropEval v
        (ModalFormula.disjList (c.ks.map fun γ ↦ (ofIntFormulaModal γ).box)) <;>
      decide)

private lemma cnfToModal_negCNF_biimp (cs : List (S5Clause P)) :
    S5Proves (modalBiimp (cnfToModal (negCNF cs)) (cnfToModal cs).neg) := by
  induction cs with
  | nil =>
    rw [negCNF, cnfToModal_cons, cnfToModal_nil]
    exact S5Proves.biimp_trans
      (S5Proves.and_congr (clause_bot_bot_biimp .bot)
        (S5Proves.biimp_refl (.top : ModalFormula P)))
      (.taut fun v ↦ by simp)
  | cons c cs ih =>
    rw [negCNF, cnfToModal_cons]
    have hor := cnfToModal_orCNF_biimp c.negClause (negCNF cs)
    have hcomb := S5Proves.biimp_trans hor (S5Proves.or_congr (cnfToModal_negClause_biimp c) ih)
    exact S5Proves.biimp_trans hcomb (.taut fun v ↦ by
      simp only [modalPropEval_biimp, modalPropEval_or, modalPropEval_neg, modalPropEval_and]
      cases modalPropEval v c.toModal <;> cases modalPropEval v (cnfToModal cs) <;> decide)

private lemma s5Proves_boxClause_biimp (c : S5Clause P) :
    S5Proves (modalBiimp c.boxClause.toModal c.toModal.box) := by
  rw [S5Clause.boxClause_def, S5Clause.toModal_def, S5Clause.toModal_def, List.map_cons,
    ModalFormula.disjList_cons]
  have hsplit : S5Proves (modalBiimp
      ((ofIntFormulaModal c.prop).or ((ofIntFormulaModal c.kHat).dia.or
        (ModalFormula.disjList (c.ks.map fun γ ↦ (ofIntFormulaModal γ).box))))
      (((ofIntFormulaModal c.prop).or (ModalFormula.disjList
          (c.ks.map fun γ ↦ (ofIntFormulaModal γ).box))).or
        (ofIntFormulaModal c.kHat).dia)) := .taut fun v ↦ by
    simp only [modalPropEval_biimp, modalPropEval_or]
    cases modalPropEval v (ofIntFormulaModal c.prop) <;>
      cases modalPropEval v (ofIntFormulaModal c.kHat).dia <;>
      cases modalPropEval v
        (ModalFormula.disjList (c.ks.map fun γ ↦ (ofIntFormulaModal γ).box)) <;>
      decide
  have h2 := S5Proves.biimp_trans (S5Proves.box_congr hsplit)
    (S5Proves.box_or_dia_biimp
      ((ofIntFormulaModal c.prop).or (ModalFormula.disjList
        (c.ks.map fun γ ↦ (ofIntFormulaModal γ).box)))
      (ofIntFormulaModal c.kHat))
  have h3 := S5Proves.box_or_disjList_box_biimp (ofIntFormulaModal c.prop)
    (c.ks.map ofIntFormulaModal)
  have hmap : (c.ks.map ofIntFormulaModal).map ModalFormula.box =
      c.ks.map fun γ ↦ (ofIntFormulaModal γ).box := List.map_map
  rw [hmap] at h3
  have h4 := S5Proves.biimp_trans h2 (S5Proves.or_congr h3 (S5Proves.biimp_refl _))
  exact S5Proves.biimp_trans (.taut fun v ↦ by
    simp only [modalPropEval_biimp, modalPropEval_or, ofIntFormulaModal_bot, modalPropEval_bot]
    cases modalPropEval v (ofIntFormulaModal c.prop).box <;>
      cases modalPropEval v (ofIntFormulaModal c.kHat).dia <;>
      cases modalPropEval v
        (ModalFormula.disjList (c.ks.map fun γ ↦ (ofIntFormulaModal γ).box)) <;>
      decide) (S5Proves.biimp_symm h4)

private lemma cnfToModal_map_boxClause_biimp (cs : List (S5Clause P)) :
    S5Proves (modalBiimp (cnfToModal (cs.map S5Clause.boxClause)) (cnfToModal cs).box) := by
  have hmap : S5Proves (modalBiimp (cnfToModal (cs.map S5Clause.boxClause))
      (ModalFormula.conjList ((cs.map S5Clause.toModal).map ModalFormula.box))) := by
    induction cs with
    | nil =>
      simp only [List.map_nil, cnfToModal_nil, ModalFormula.conjList_nil]
      exact S5Proves.biimp_refl .top
    | cons c cs ih =>
      rw [List.map_cons, cnfToModal_cons, List.map_cons, List.map_cons, ModalFormula.conjList_cons]
      exact S5Proves.and_congr (s5Proves_boxClause_biimp c) ih
  exact S5Proves.biimp_trans hmap (S5Proves.biimp_symm (S5Proves.box_conjList_biimp _))

/-- Every `ModalFormula P` is provably equivalent in $\mathbf{S5}$ to its normal form
`cnfToModal (toS5CNF φ)`. -/
theorem s5Proves_biimp_toS5CNF (φ : ModalFormula P) :
    S5Proves (modalBiimp φ (cnfToModal (toS5CNF φ))) := by
  induction φ with
  | var p =>
    rw [toS5CNF, cnfToModal_cons, cnfToModal_nil]
    exact S5Proves.biimp_symm (S5Proves.biimp_trans
      (S5Proves.and_congr (clause_bot_bot_biimp (.var p)) (S5Proves.biimp_refl .top))
      (.taut fun v ↦ by
        simp only [modalPropEval_biimp, modalPropEval_and, ofIntFormulaModal_var,
          modalPropEval_top]
        cases modalPropEval v (.var p) <;> decide))
  | top => exact S5Proves.biimp_refl .top
  | bot =>
    rw [toS5CNF, cnfToModal_cons, cnfToModal_nil]
    exact S5Proves.biimp_symm (S5Proves.biimp_trans
      (S5Proves.and_congr (clause_bot_bot_biimp .bot) (S5Proves.biimp_refl .top))
      (.taut fun v ↦ by simp))
  | and φ ψ ih₁ ih₂ =>
    rw [toS5CNF, cnfToModal_def, List.map_append]
    exact S5Proves.biimp_trans (S5Proves.and_congr ih₁ ih₂)
      (S5Proves.biimp_symm (S5Proves.conjList_append_biimp
        ((toS5CNF φ).map S5Clause.toModal) ((toS5CNF ψ).map S5Clause.toModal)))
  | or φ ψ ih₁ ih₂ =>
    rw [toS5CNF]
    exact S5Proves.biimp_trans (S5Proves.or_congr ih₁ ih₂)
      (S5Proves.biimp_symm (cnfToModal_orCNF_biimp _ _))
  | neg φ ih =>
    rw [toS5CNF]
    exact S5Proves.biimp_trans (S5Proves.neg_congr ih)
      (S5Proves.biimp_symm (cnfToModal_negCNF_biimp _))
  | box φ ih =>
    rw [toS5CNF]
    exact S5Proves.biimp_trans (S5Proves.box_congr ih)
      (S5Proves.biimp_symm (cnfToModal_map_boxClause_biimp _))
  | dia φ ih =>
    rw [toS5CNF]
    have h1 := S5Proves.diaDef φ
    have h2 := S5Proves.neg_congr (S5Proves.box_congr (S5Proves.neg_congr ih))
    have h3 := S5Proves.neg_congr
      (S5Proves.box_congr (S5Proves.biimp_symm (cnfToModal_negCNF_biimp (toS5CNF φ))))
    have h4 := S5Proves.neg_congr
      (S5Proves.biimp_symm (cnfToModal_map_boxClause_biimp (negCNF (toS5CNF φ))))
    have h5 := S5Proves.biimp_symm
      (cnfToModal_negCNF_biimp ((negCNF (toS5CNF φ)).map S5Clause.boxClause))
    exact S5Proves.biimp_trans h1 (S5Proves.biimp_trans h2
      (S5Proves.biimp_trans h3 (S5Proves.biimp_trans h4 h5)))

private lemma s5Proves_of_intFormulaModal_taut {α : IntFormula P}
    (h : ∀ v : PropAssignment P, α.eval v = true) :
    S5Proves (ofIntFormulaModal α) :=
  .taut ((modalIsTaut_ofIntFormulaModal_iff α).mpr h)

private lemma s5Proves_s5Clause_of_taut (c : S5Clause P)
    (h : (∀ v : PropAssignment P, (c.prop.or c.kHat).eval v = true) ∨
      (∃ γ ∈ c.ks, ∀ v : PropAssignment P, (c.kHat.or γ).eval v = true)) :
    S5Proves c.toModal := by
  rw [S5Clause.toModal_def]
  have hbox_neg : S5Proves ((ofIntFormulaModal c.kHat).neg.box.imp
      (ofIntFormulaModal c.kHat).neg) :=
    .axT (ofIntFormulaModal c.kHat).neg
  have hneg_imp : S5Proves ((ofIntFormulaModal c.kHat).imp
      (ofIntFormulaModal c.kHat).neg.box.neg) :=
    .mp (.taut fun v ↦ by
      simp only [modalPropEval_imp, modalPropEval_neg, modalPropEval_box]
      cases modalPropEval v (ofIntFormulaModal c.kHat) <;>
        cases v (ofIntFormulaModal c.kHat).neg.box <;> decide) hbox_neg
  have hβdia : S5Proves ((ofIntFormulaModal c.kHat).imp (ofIntFormulaModal c.kHat).dia) :=
    S5Proves.imp_trans hneg_imp (S5Proves.biimp_mpr (.diaDef _))
  rcases h with htaut | ⟨γ, hγ, htaut⟩
  · have ht := s5Proves_of_intFormulaModal_taut htaut
    rw [ofIntFormulaModal_or] at ht
    exact .mp (.mp (.taut fun v ↦ by
      simp only [modalPropEval_imp, modalPropEval_or]
      cases modalPropEval v (ofIntFormulaModal c.prop) <;>
        cases modalPropEval v (ofIntFormulaModal c.kHat) <;>
        cases modalPropEval v (ofIntFormulaModal c.kHat).dia <;>
        cases modalPropEval v
          (ModalFormula.disjList (c.ks.map fun δ ↦ (ofIntFormulaModal δ).box)) <;>
        decide) ht) hβdia
  · have ht := s5Proves_of_intFormulaModal_taut htaut
    rw [ofIntFormulaModal_or] at ht
    have hor : S5Proves ((ofIntFormulaModal γ).or (ofIntFormulaModal c.kHat).dia) :=
      .mp (.mp (.taut fun v ↦ by
        simp only [modalPropEval_imp, modalPropEval_or]
        cases modalPropEval v (ofIntFormulaModal c.kHat) <;>
          cases modalPropEval v (ofIntFormulaModal γ) <;>
          cases modalPropEval v (ofIntFormulaModal c.kHat).dia <;> decide) ht) hβdia
    have hbox : S5Proves ((ofIntFormulaModal γ).box.or (ofIntFormulaModal c.kHat).dia) :=
      .mp (S5Proves.biimp_mp (S5Proves.box_or_dia_biimp _ _)) (.nec hor)
    have hmem : (ofIntFormulaModal γ).box ∈ c.ks.map fun δ ↦ (ofIntFormulaModal δ).box :=
      List.mem_map_of_mem hγ
    exact .mp (.mp (.taut fun v ↦ by
      simp only [modalPropEval_imp, modalPropEval_or]
      cases modalPropEval v (ofIntFormulaModal c.prop) <;>
        cases modalPropEval v (ofIntFormulaModal c.kHat).dia <;>
        cases modalPropEval v (ofIntFormulaModal γ).box <;>
        cases modalPropEval v
          (ModalFormula.disjList (c.ks.map fun δ ↦ (ofIntFormulaModal δ).box)) <;>
        decide)
      hbox) (S5Proves.imp_disjList_of_mem hmem)

/-- Single `S5Clause` completeness over all `InfoModel`s on any fixed world universe `Type w`:
`c.toModal` holds in every information model iff either `c.prop ∨ c.kHat` is a tautology or
`∃ γ ∈ c.ks, c.kHat ∨ γ` is a tautology. -/
theorem s5Clause_validInAllInfoModels_iff (c : S5Clause P) :
    (∀ (W : Type w) (M : InfoModel P W),
      c.toModal.ValidInModel (Set.univ : SetRel M.worlds M.worlds)
        (fun p ↦ {u : M.worlds | p ∈ M.val u.1})) ↔
      ((∀ v : PropAssignment P, (c.prop.or c.kHat).eval v = true) ∨
        (∃ γ ∈ c.ks, ∀ v : PropAssignment P, (c.kHat.or γ).eval v = true)) := by
  classical
  refine ⟨fun hvalid ↦ ?_, fun h W M ↦ (s5Proves_s5Clause_of_taut c h).validInInfoModel M⟩
  by_contra hnot
  rw [not_or] at hnot
  push Not at hnot
  obtain ⟨⟨v₀, hv₀⟩, hks⟩ := hnot
  have hex : ∀ i : Fin c.ks.length, ∃ v : PropAssignment P,
      (c.kHat.or c.ks[i]).eval v = false := fun i ↦ by
    have ⟨v, hv⟩ := hks c.ks[i] (List.getElem_mem _)
    exact ⟨v, Bool.eq_false_iff.mpr hv⟩
  let vs : Fin (c.ks.length + 1) → PropAssignment P :=
    Fin.cases v₀ fun i ↦ Classical.choose (hex i)
  let M : InfoModel P (ULift.{w} (Fin (c.ks.length + 1))) :=
    { worlds := Set.univ
      nonempty := ⟨.up 0, trivial⟩
      val := fun w ↦ {p | vs w.down p = true} }
  let V : P → Set M.worlds := fun p ↦ {u : M.worlds | p ∈ M.val u.1}
  have heval : ∀ (u : M.worlds) (α : IntFormula P),
      (ofIntFormulaModal α).Satisfies (Set.univ : SetRel M.worlds M.worlds) V u ↔
        α.eval (vs u.1.down) = true := fun u α ↦ by
    rw [satisfies_ofIntFormulaModal_iff_eval]
    have hcongr := IntFormula.eval_congr (φ := α)
      (v₁ := fun p ↦ @decide (u ∈ V p) (Classical.propDecidable _)) (v₂ := vs u.1.down)
      fun p _ ↦ Bool.eq_iff_iff.mpr (by rw [@decide_eq_true_eq]; rfl)
    exact Eq.to_iff (congrArg (· = true) hcongr)
  have hor_false : ∀ (v : PropAssignment P) (α β : IntFormula P),
      (α.or β).eval v = false → α.eval v = false ∧ β.eval v = false := by
    intro v α β h
    rw [IntFormula.eval_or] at h
    cases hα : α.eval v <;> cases hβ : β.eval v <;> simp_all
  have hsat := hvalid (ULift.{w} (Fin (c.ks.length + 1))) M ⟨.up 0, trivial⟩
  rw [S5Clause.toModal_def, ModalFormula.satisfies_or, ModalFormula.satisfies_or,
    ModalFormula.satisfies_disjList] at hsat
  rcases hsat with hprop | hdia | ⟨_, hmem, hbox⟩
  · rw [heval ⟨.up 0, trivial⟩ c.prop] at hprop
    have hv0'' := hor_false v₀ c.prop c.kHat (Bool.eq_false_iff.mpr hv₀)
    simp [vs, hv0''.1] at hprop
  · rw [ModalFormula.satisfies_dia] at hdia
    obtain ⟨u, _, hβ⟩ := hdia
    rw [heval u c.kHat] at hβ
    rcases Fin.eq_zero_or_eq_succ u.1.down with h0 | ⟨i, hi⟩
    · have hv0'' := hor_false v₀ c.prop c.kHat (Bool.eq_false_iff.mpr hv₀)
      simp [vs, h0, hv0''.2] at hβ
    · have hβi := hor_false _ c.kHat c.ks[i] (Classical.choose_spec (hex i))
      simp only [vs, hi, Fin.cases_succ] at hβ
      exact Bool.noConfusion (hβi.1.symm.trans hβ)
  · obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hγ
    let j : Fin c.ks.length := ⟨i, hi_lt⟩
    rw [ModalFormula.satisfies_box] at hbox
    have hγsat := hbox ⟨.up j.succ, trivial⟩ trivial
    rw [heval ⟨.up j.succ, trivial⟩ γ] at hγsat
    have hγi := hor_false _ c.kHat c.ks[j] (Classical.choose_spec (hex j))
    simp only [vs, Fin.cases_succ, ← hi_eq] at hγsat
    exact Bool.noConfusion (hγi.2.symm.trans hγsat)

/-- Syntactic $\mathbf{S5}$ provability of a clause `c.toModal` coincides with the propositional
tautology disjunction. -/
theorem s5Proves_s5Clause_iff_taut (c : S5Clause P) :
    S5Proves c.toModal ↔
      ((∀ v : PropAssignment P, (c.prop.or c.kHat).eval v = true) ∨
        (∃ γ ∈ c.ks, ∀ v : PropAssignment P, (c.kHat.or γ).eval v = true)) :=
  ⟨fun h ↦ (s5Clause_validInAllInfoModels_iff.{u, 0} c).mp fun _ M ↦ h.validInInfoModel M,
    s5Proves_s5Clause_of_taut c⟩

/-- $\mathbf{S5}$ provability of `φ` reduces to clausewise provability over `toS5CNF φ`. -/
theorem s5Proves_iff_forall_mem_toS5CNF (φ : ModalFormula P) :
    S5Proves φ ↔ ∀ c ∈ toS5CNF φ, S5Proves c.toModal := by
  have hcnf := s5Proves_biimp_toS5CNF φ
  have hiff : S5Proves φ ↔ S5Proves (cnfToModal (toS5CNF φ)) :=
    ⟨fun h ↦ .mp (S5Proves.biimp_mp hcnf) h, fun h ↦ .mp (S5Proves.biimp_mpr hcnf) h⟩
  rw [hiff, cnfToModal_def, S5Proves.conjList_iff]
  refine ⟨fun h c hc ↦ h c.toModal (List.mem_map_of_mem hc), fun h ψ hψ ↦ ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hψ
  exact h c hc

/-- Soundness and completeness of $\mathbf{S5}$ over all `InfoModel`s in any fixed universe
`Type w`. -/
theorem s5Proves_iff_forall_validInInfoModel (φ : ModalFormula P) :
    S5Proves φ ↔ ∀ (W : Type w) (M : InfoModel P W),
      φ.ValidInModel (Set.univ : SetRel M.worlds M.worlds)
        (fun p ↦ {u : M.worlds | p ∈ M.val u.1}) := by
  refine ⟨fun h _ M ↦ h.validInInfoModel M, fun hvalid ↦ ?_⟩
  rw [s5Proves_iff_forall_mem_toS5CNF]
  intro c hc
  refine (s5Proves_s5Clause_iff_taut c).mpr
    ((s5Clause_validInAllInfoModels_iff.{u, w} c).mp ?_)
  intro W M u
  have hcnf := (s5Proves_biimp_toS5CNF φ).validInInfoModel M u
  rw [satisfies_modalBiimp] at hcnf
  have hsat_cnf := hcnf.mp (hvalid W M u)
  rw [cnfToModal_def, ModalFormula.satisfies_conjList] at hsat_cnf
  exact hsat_cnf c.toModal (List.mem_map_of_mem hc)

/-- Soundness and completeness of $\mathbf{S5}$ over all equivalence frames `(W, R)` in any fixed
universe `Type w`. -/
theorem s5Proves_iff_forall_validOnEquivFrame (φ : ModalFormula P) :
    S5Proves φ ↔ ∀ (W : Type w) (R : SetRel W W) [R.IsRefl] [R.IsSymm] [R.IsTrans],
      φ.ValidOnFrame R := by
  refine ⟨fun h W R _ _ _ ↦ h.validOnEquivFrame R, fun hvalid ↦ ?_⟩
  refine (s5Proves_iff_forall_validInInfoModel.{u, w} φ).mpr fun W M ↦ ?_
  exact hvalid M.worlds (Set.univ : SetRel M.worlds M.worlds)
    (fun p ↦ {u : M.worlds | p ∈ M.val u.1})

/-- Computable $\mathbf{S5}$ validity checker for a single `S5Clause`. -/
def S5Clause.isValidBool [DecidableEq P] (c : S5Clause P) : Bool :=
  intIsTautBool (c.prop.or c.kHat) || c.ks.any fun γ ↦ intIsTautBool (c.kHat.or γ)

theorem S5Clause.isValidBool_eq_true_iff [DecidableEq P] (c : S5Clause P) :
    c.isValidBool = true ↔
      ((∀ v : PropAssignment P, (c.prop.or c.kHat).eval v = true) ∨
        (∃ γ ∈ c.ks, ∀ v : PropAssignment P, (c.kHat.or γ).eval v = true)) := by
  simp only [S5Clause.isValidBool, Bool.or_eq_true, List.any_eq_true, intIsTautBool_eq_true_iff]

/-- Computable $\mathbf{S5}$ validity checker for arbitrary `ModalFormula P`. -/
def s5IsValidBool [DecidableEq P] (φ : ModalFormula P) : Bool :=
  (toS5CNF φ).all S5Clause.isValidBool

/-- Soundness and completeness of the computable decision procedure `s5IsValidBool`. -/
theorem s5IsValidBool_eq_true_iff [DecidableEq P] (φ : ModalFormula P) :
    s5IsValidBool φ = true ↔ S5Proves φ := by
  rw [s5IsValidBool, List.all_eq_true, s5Proves_iff_forall_mem_toS5CNF]
  refine forall₂_congr fun c _ ↦ ?_
  rw [S5Clause.isValidBool_eq_true_iff, ← s5Proves_s5Clause_iff_taut c]

/-- Computable decidability of provability in $\mathbf{S5}$ (`S5Proves`). -/
instance instDecidablePredS5Proves [DecidableEq P] : DecidablePred (S5Proves (P := P)) :=
  fun φ ↦ decidable_of_iff (s5IsValidBool φ = true) (s5IsValidBool_eq_true_iff φ)

/-- Computable decidability of equivalence-frame validity for `ModalFormula P`. -/
@[instance_reducible]
def decidableS5Valid [DecidableEq P] (φ : ModalFormula P) :
    Decidable (∀ (W : Type w) (R : SetRel W W) [R.IsRefl] [R.IsSymm] [R.IsTrans],
      φ.ValidOnFrame R) :=
  decidable_of_iff (S5Proves φ) (s5Proves_iff_forall_validOnEquivFrame.{u, w} φ)

end S5NormalFormCompleteness

end Papers.arxiv_2203_12253
