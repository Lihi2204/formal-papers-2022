module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "Inquisitive Logic as an Epistemic Logic of Knowing
How", arXiv:2203.12253 (https://arxiv.org/abs/2203.12253; DOI: 10.1016/j.apal.2022.103145).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Logic.Modal.Correspondence
public import Papers.arxiv_2203_12253.InfoModels

/-!
# Normal Modal Systems $\mathbf{K}$ and $\mathbf{S5}$, Tautologies, and Soundness
(`arXiv:2203.12253`, Sections 4 & 6.1)

Propositional embedding `ofIntFormulaModal` into canonical `ModalFormula P`, computable classical
tautology checking (`intBoolEval`, `intIsTautBool`), Hilbert calculi `KProves` ($\mathbf{K}$) and
`S5Proves` ($\mathbf{S5}$), soundness over Kripke frames, equivalence frames, and `InfoModel`s, and
derived modal distribution / pull-out laws used for the $\mathbf{S5}$ normal form and Section 6.1
comparisons.

## Main declarations

- Propositional embedding & computable tautologies:
  `Papers.arxiv_2203_12253.modalBiimp`, `Papers.arxiv_2203_12253.ofIntFormulaModal`,
  `Papers.arxiv_2203_12253.modalPropEval`, `Papers.arxiv_2203_12253.ModalIsTaut`,
  `Papers.arxiv_2203_12253.intBoolEval`, `Papers.arxiv_2203_12253.intIsTautBool`,
  `Papers.arxiv_2203_12253.intIsTautBool_eq_true_iff`,
  `Papers.arxiv_2203_12253.decidableIntTaut`.
- Proof systems $\mathbf{K}$ and $\mathbf{S5}$ & soundness:
  `Papers.arxiv_2203_12253.KProves`, `Papers.arxiv_2203_12253.S5Proves`,
  `Papers.arxiv_2203_12253.KProves.toS5Proves`, `Papers.arxiv_2203_12253.KProves.validOnFrame`,
  `Papers.arxiv_2203_12253.KProves.imp_disjList_of_mem`,
  `Papers.arxiv_2203_12253.KProves.of_mem_disjList`,
  `Papers.arxiv_2203_12253.S5Proves.validOnEquivFrame`,
  `Papers.arxiv_2203_12253.S5Proves.validInInfoModel`.
- Derived $\mathbf{S5}$ equivalences:
  `Papers.arxiv_2203_12253.S5Proves.box_and_biimp`,
  `Papers.arxiv_2203_12253.S5Proves.box_conjList_biimp`,
  `Papers.arxiv_2203_12253.S5Proves.dia_or_biimp`,
  `Papers.arxiv_2203_12253.S5Proves.box_or_box_biimp`,
  `Papers.arxiv_2203_12253.S5Proves.box_or_dia_biimp`,
  `Papers.arxiv_2203_12253.S5Proves.box_or_disjList_box_biimp`.

## Source correspondence

Supports Section 4 (L1434–1473) and Section 6.1 (L1897–1902) of
`main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_12253

universe u w

/-! ### Modal Embedding, Tautologies, and Computable Propositional Checking -/

section ModalTautologies

variable {P : Type u} {W : Type w}

/-- Syntactic biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)` on `ModalFormula P`. -/
def modalBiimp (φ ψ : ModalFormula P) : ModalFormula P :=
  (φ.imp ψ).and (ψ.imp φ)

lemma modalBiimp_def (φ ψ : ModalFormula P) :
    modalBiimp φ ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

@[simp, grind =]
lemma satisfies_modalBiimp {R : SetRel W W} {V : P → Set W} {w : W} {φ ψ : ModalFormula P} :
    (modalBiimp φ ψ).Satisfies R V w ↔ (φ.Satisfies R V w ↔ ψ.Satisfies R V w) := by
  rw [modalBiimp_def, ModalFormula.satisfies_and, ModalFormula.satisfies_imp,
    ModalFormula.satisfies_imp]
  exact iff_iff_implies_and_implies.symm

/-- Canonical embedding of propositional `IntFormula P` into `ModalFormula P`. -/
def ofIntFormulaModal : IntFormula P → ModalFormula P
  | .var p => .var p
  | .bot => .bot
  | .and α β => (ofIntFormulaModal α).and (ofIntFormulaModal β)
  | .or α β => (ofIntFormulaModal α).or (ofIntFormulaModal β)
  | .imp α β => (ofIntFormulaModal α).imp (ofIntFormulaModal β)

lemma ofIntFormulaModal_def (α : IntFormula P) :
    ofIntFormulaModal α = match α with
      | .var p => .var p
      | .bot => .bot
      | .and β γ => (ofIntFormulaModal β).and (ofIntFormulaModal γ)
      | .or β γ => (ofIntFormulaModal β).or (ofIntFormulaModal γ)
      | .imp β γ => (ofIntFormulaModal β).imp (ofIntFormulaModal γ) := by
  cases α <;> rfl

@[simp, grind =]
lemma ofIntFormulaModal_var (p : P) : ofIntFormulaModal (.var p) = .var p := rfl

@[simp, grind =]
lemma ofIntFormulaModal_bot : ofIntFormulaModal (.bot : IntFormula P) = .bot := rfl

@[simp, grind =]
lemma ofIntFormulaModal_and (α β : IntFormula P) :
    ofIntFormulaModal (α.and β) = (ofIntFormulaModal α).and (ofIntFormulaModal β) := rfl

@[simp, grind =]
lemma ofIntFormulaModal_or (α β : IntFormula P) :
    ofIntFormulaModal (α.or β) = (ofIntFormulaModal α).or (ofIntFormulaModal β) := rfl

@[simp, grind =]
lemma ofIntFormulaModal_imp (α β : IntFormula P) :
    ofIntFormulaModal (α.imp β) = (ofIntFormulaModal α).imp (ofIntFormulaModal β) := rfl

@[simp, grind =]
lemma ofIntFormulaModal_top :
    ofIntFormulaModal (.top : IntFormula P) = ModalFormula.imp .bot .bot := rfl

@[simp, grind =]
lemma ofIntFormulaModal_neg (α : IntFormula P) :
    ofIntFormulaModal α.neg = (ofIntFormulaModal α).imp .bot := rfl

/-- Satisfaction of `ofIntFormulaModal α` coincides with classical Boolean evaluation. -/
@[simp, grind =]
theorem satisfies_ofIntFormulaModal_iff_eval (R : SetRel W W) (V : P → Set W) (w : W)
    (α : IntFormula P) :
    (ofIntFormulaModal α).Satisfies R V w ↔
      α.eval (fun p ↦ by classical exact decide (w ∈ V p)) = true := by
  classical
  induction α with
  | var p => simp
  | bot => simp
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp ψ χ ihψ ihχ =>
    rw [ofIntFormulaModal_imp, ModalFormula.satisfies_imp, ihψ, ihχ, IntFormula.eval_imp]
    cases ψ.eval (fun p ↦ decide (w ∈ V p)) <;>
      cases χ.eval (fun p ↦ decide (w ∈ V p)) <;> decide

/-- Boolean propositional evaluation of `ModalFormula P` treating `.var`, `.box`, `.dia` as
propositional atoms. -/
def modalPropEval (v : ModalFormula P → Bool) : ModalFormula P → Bool
  | .top => true
  | .bot => false
  | .and φ ψ => modalPropEval v φ && modalPropEval v ψ
  | .or φ ψ => modalPropEval v φ || modalPropEval v ψ
  | .neg φ => !(modalPropEval v φ)
  | φ => v φ

@[simp, grind =]
lemma modalPropEval_var (v : ModalFormula P → Bool) (p : P) :
    modalPropEval v (.var p) = v (.var p) := rfl

@[simp, grind =]
lemma modalPropEval_top (v : ModalFormula P → Bool) :
    modalPropEval v (.top : ModalFormula P) = true := rfl

@[simp, grind =]
lemma modalPropEval_bot (v : ModalFormula P → Bool) :
    modalPropEval v (.bot : ModalFormula P) = false := rfl

@[simp, grind =]
lemma modalPropEval_and (v : ModalFormula P → Bool) (φ ψ : ModalFormula P) :
    modalPropEval v (φ.and ψ) = (modalPropEval v φ && modalPropEval v ψ) := rfl

@[simp, grind =]
lemma modalPropEval_or (v : ModalFormula P → Bool) (φ ψ : ModalFormula P) :
    modalPropEval v (φ.or ψ) = (modalPropEval v φ || modalPropEval v ψ) := rfl

@[simp, grind =]
lemma modalPropEval_neg (v : ModalFormula P → Bool) (φ : ModalFormula P) :
    modalPropEval v φ.neg = !(modalPropEval v φ) := rfl

@[simp, grind =]
lemma modalPropEval_box (v : ModalFormula P → Bool) (φ : ModalFormula P) :
    modalPropEval v φ.box = v φ.box := rfl

@[simp, grind =]
lemma modalPropEval_dia (v : ModalFormula P → Bool) (φ : ModalFormula P) :
    modalPropEval v φ.dia = v φ.dia := rfl

@[simp, grind =]
lemma modalPropEval_imp (v : ModalFormula P → Bool) (φ ψ : ModalFormula P) :
    modalPropEval v (φ.imp ψ) = (!(modalPropEval v φ) || modalPropEval v ψ) := by
  rw [ModalFormula.imp_def, modalPropEval_or, modalPropEval_neg]

@[simp, grind =]
lemma modalPropEval_biimp (v : ModalFormula P → Bool) (φ ψ : ModalFormula P) :
    modalPropEval v (modalBiimp φ ψ) = (modalPropEval v φ == modalPropEval v ψ) := by
  rw [modalBiimp_def, modalPropEval_and, modalPropEval_imp, modalPropEval_imp]
  cases modalPropEval v φ <;> cases modalPropEval v ψ <;> decide

@[simp, grind =]
lemma modalPropEval_conjList (v : ModalFormula P → Bool) (l : List (ModalFormula P)) :
    modalPropEval v (ModalFormula.conjList l) = true ↔
      ∀ φ ∈ l, modalPropEval v φ = true := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

@[simp, grind =]
lemma modalPropEval_disjList (v : ModalFormula P → Bool) (l : List (ModalFormula P)) :
    modalPropEval v (ModalFormula.disjList l) = true ↔
      ∃ φ ∈ l, modalPropEval v φ = true := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

@[simp, grind =]
theorem modalPropEval_ofIntFormulaModal (v : ModalFormula P → Bool) (α : IntFormula P) :
    modalPropEval v (ofIntFormulaModal α) = α.eval (fun p ↦ v (.var p)) := by
  induction α with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp α β ih₁ ih₂ =>
    rw [ofIntFormulaModal_imp, modalPropEval_imp, IntFormula.eval_imp, ih₁, ih₂]
    cases α.eval (fun p ↦ v (.var p)) <;> cases β.eval (fun p ↦ v (.var p)) <;> decide

/-- A `ModalFormula P` is a classical propositional tautology (`ModalIsTaut`) if every Boolean
assignment to its atomic/modal subformulas evaluates it to `true`. -/
def ModalIsTaut (φ : ModalFormula P) : Prop :=
  ∀ v : ModalFormula P → Bool, modalPropEval v φ = true

lemma modalIsTaut_def (φ : ModalFormula P) :
    ModalIsTaut φ = ∀ v : ModalFormula P → Bool, modalPropEval v φ = true := rfl

@[simp, grind =]
lemma modalIsTaut_iff {φ : ModalFormula P} :
    ModalIsTaut φ ↔ ∀ v : ModalFormula P → Bool, modalPropEval v φ = true := Iff.rfl

/-- An embedded propositional formula `ofIntFormulaModal α` is a tautology iff `α` evaluates to
`true` under every `PropAssignment P`. -/
theorem modalIsTaut_ofIntFormulaModal_iff (α : IntFormula P) :
    ModalIsTaut (ofIntFormulaModal α) ↔ ∀ v : PropAssignment P, α.eval v = true := by
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · have hv := h (fun | .var p => v p | _ => false)
    rwa [modalPropEval_ofIntFormulaModal] at hv
  · rw [modalPropEval_ofIntFormulaModal]
    exact h fun p ↦ v (.var p)

/-- Propositional evaluation under `fun ψ ↦ decide (ψ.Satisfies R V w)` coincides with
`φ.Satisfies R V w`. -/
theorem modalPropEval_decide_satisfies_iff (R : SetRel W W) (V : P → Set W) (w : W)
    (φ : ModalFormula P) :
    modalPropEval (fun ψ ↦ by classical exact decide (ψ.Satisfies R V w)) φ = true ↔
      φ.Satisfies R V w := by
  classical
  induction φ with
  | var p => simp
  | top => simp
  | bot => simp
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih =>
    rw [modalPropEval_neg, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ih,
      ModalFormula.satisfies_neg]
  | box _ => simp
  | dia _ => simp

/-- Computable classical Boolean evaluation of `IntFormula P` under `v : PropAssignment P`. -/
def intBoolEval (v : PropAssignment P) : IntFormula P → Bool
  | .var p => v p
  | .bot => false
  | .and α β => intBoolEval v α && intBoolEval v β
  | .or α β => intBoolEval v α || intBoolEval v β
  | .imp α β => !(intBoolEval v α) || intBoolEval v β

@[simp, grind =]
theorem intBoolEval_eq_eval (v : PropAssignment P) (α : IntFormula P) :
    intBoolEval v α = α.eval v := by
  induction α with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ => simp [intBoolEval, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [intBoolEval, ih₁, ih₂]
  | imp α β ih₁ ih₂ =>
    rw [intBoolEval, IntFormula.eval_imp, ih₁, ih₂]
    cases α.eval v <;> cases β.eval v <;> decide

/-- Exhaustively check `intBoolEval w α = true` for all Boolean extensions `w` of `v` over `vs`. -/
def checkAllAssigns [DecidableEq P] (α : IntFormula P) (v : PropAssignment P) : List P → Bool
  | [] => intBoolEval v α
  | p :: ps =>
    checkAllAssigns α (fun q ↦ if q = p then true else v q) ps &&
      checkAllAssigns α (fun q ↦ if q = p then false else v q) ps

@[simp]
lemma checkAllAssigns_nil [DecidableEq P] (α : IntFormula P) (v : PropAssignment P) :
    checkAllAssigns α v [] = intBoolEval v α := rfl

@[simp]
lemma checkAllAssigns_cons [DecidableEq P] (α : IntFormula P) (v : PropAssignment P) (p : P)
    (ps : List P) :
    checkAllAssigns α v (p :: ps) =
      (checkAllAssigns α (fun q ↦ if q = p then true else v q) ps &&
        checkAllAssigns α (fun q ↦ if q = p then false else v q) ps) := rfl

private lemma checkAllAssigns_eq_true_iff [DecidableEq P] (α : IntFormula P)
    (v : PropAssignment P) (vs : List P) :
    checkAllAssigns α v vs = true ↔
      ∀ w : PropAssignment P, (∀ p, p ∉ vs → w p = v p) → α.eval w = true := by
  induction vs generalizing v with
  | nil =>
    simp only [checkAllAssigns_nil, intBoolEval_eq_eval, List.not_mem_nil, not_false_eq_true,
      forall_true_left]
    refine ⟨fun h w hw ↦ ?_, fun h ↦ h v fun _ ↦ rfl⟩
    have hfun : w = v := funext hw
    rwa [hfun]
  | cons p ps ih =>
    rw [checkAllAssigns_cons, Bool.and_eq_true, ih, ih]
    refine ⟨fun ⟨ht, hf⟩ w hw ↦ ?_, fun h ↦ ⟨fun w hw ↦ h w ?_, fun w hw ↦ h w ?_⟩⟩
    · by_cases hwp : w p = true
      · refine ht w fun q hq ↦ ?_
        by_cases hqp : q = p
        · simp [hqp, hwp]
        · simp [hqp, hw q (by simp [hqp, hq])]
      · have hwf : w p = false := Bool.eq_false_iff.mpr hwp
        refine hf w fun q hq ↦ ?_
        by_cases hqp : q = p
        · simp [hqp, hwf]
        · simp [hqp, hw q (by simp [hqp, hq])]
    · intro q hq
      have hqp : q ≠ p := fun he ↦ hq (he ▸ List.mem_cons_self)
      have hqps : q ∉ ps := fun hm ↦ hq (List.mem_cons_of_mem p hm)
      simpa [hqp] using hw q hqps
    · intro q hq
      have hqp : q ≠ p := fun he ↦ hq (he ▸ List.mem_cons_self)
      have hqps : q ∉ ps := fun hm ↦ hq (List.mem_cons_of_mem p hm)
      simpa [hqp] using hw q hqps

/-- Computable classical propositional tautology checker for `IntFormula P`. -/
def intIsTautBool [DecidableEq P] (α : IntFormula P) : Bool :=
  checkAllAssigns α (fun _ ↦ false) α.varList.dedup

lemma intIsTautBool_def [DecidableEq P] (α : IntFormula P) :
    intIsTautBool α = checkAllAssigns α (fun _ ↦ false) α.varList.dedup := rfl

/-- `intIsTautBool α = true` if and only if `α` evaluates to `true` on every assignment. -/
theorem intIsTautBool_eq_true_iff [DecidableEq P] (α : IntFormula P) :
    intIsTautBool α = true ↔ ∀ v : PropAssignment P, α.eval v = true := by
  rw [intIsTautBool_def, checkAllAssigns_eq_true_iff]
  refine ⟨fun h w ↦ ?_, fun h w _ ↦ h w⟩
  let w' : PropAssignment P := fun p ↦ if p ∈ α.varList then w p else false
  have hw' : α.eval w' = true := h w' fun p hp ↦ by
    have hnot : p ∉ α.varList := fun hmem ↦ hp (List.mem_dedup.mpr hmem)
    simp [w', hnot]
  have heq : α.eval w = α.eval w' := IntFormula.eval_congr fun p hp ↦ by
    have hmem : p ∈ α.varList := IntFormula.mem_varList_iff.mpr hp
    simp [w', hmem]
  rwa [heq]

/-- Decidability of classical propositional validity on `IntFormula P`. -/
def decidableIntTaut [DecidableEq P] (α : IntFormula P) :
    Decidable (∀ v : PropAssignment P, α.eval v = true) :=
  decidable_of_iff (intIsTautBool α = true) (intIsTautBool_eq_true_iff α)

end ModalTautologies

/-! ### Proof Systems $\mathbf{K}$ and $\mathbf{S5}$ and Soundness -/

section SystemsKS5

variable {P : Type u} {W : Type w}

/-- Hilbert proof system $\mathbf{K}$ (`KProves`) over `ModalFormula P`. -/
inductive KProves : ModalFormula P → Prop where
  /-- Propositional tautologies. -/
  | taut {φ : ModalFormula P} (h : ModalIsTaut φ) : KProves φ
  /-- Normal modal distribution axiom `□ (φ → ψ) → (□ φ → □ ψ)`. -/
  | dist (φ ψ : ModalFormula P) : KProves ((φ.imp ψ).box.imp (φ.box.imp ψ.box))
  /-- Dual definition `◇ φ ↔ ¬ □ ¬ φ`. -/
  | diaDef (φ : ModalFormula P) : KProves (modalBiimp φ.dia φ.neg.box.neg)
  /-- Modus ponens (`MP`). -/
  | mp {φ ψ : ModalFormula P} : KProves (φ.imp ψ) → KProves φ → KProves ψ
  /-- Necessitation (`NEC`). -/
  | nec {φ : ModalFormula P} : KProves φ → KProves φ.box

/-- Hilbert proof system $\mathbf{S5}$ (`S5Proves`) over `ModalFormula P`. -/
inductive S5Proves : ModalFormula P → Prop where
  /-- Propositional tautologies. -/
  | taut {φ : ModalFormula P} (h : ModalIsTaut φ) : S5Proves φ
  /-- Normal modal distribution axiom `□ (φ → ψ) → (□ φ → □ ψ)`. -/
  | dist (φ ψ : ModalFormula P) : S5Proves ((φ.imp ψ).box.imp (φ.box.imp ψ.box))
  /-- Dual definition `◇ φ ↔ ¬ □ ¬ φ`. -/
  | diaDef (φ : ModalFormula P) : S5Proves (modalBiimp φ.dia φ.neg.box.neg)
  /-- Veridicality (`T`): `□ φ → φ`. -/
  | axT (φ : ModalFormula P) : S5Proves (φ.box.imp φ)
  /-- Positive introspection (`4`): `□ φ → □ □ φ`. -/
  | ax4 (φ : ModalFormula P) : S5Proves (φ.box.imp φ.box.box)
  /-- Negative introspection (`5`): `¬ □ φ → □ ¬ □ φ`. -/
  | ax5 (φ : ModalFormula P) : S5Proves (φ.box.neg.imp φ.box.neg.box)
  /-- Modus ponens (`MP`). -/
  | mp {φ ψ : ModalFormula P} : S5Proves (φ.imp ψ) → S5Proves φ → S5Proves ψ
  /-- Necessitation (`NEC`). -/
  | nec {φ : ModalFormula P} : S5Proves φ → S5Proves φ.box

/-- Every theorem of $\mathbf{K}$ is a theorem of $\mathbf{S5}$. -/
theorem KProves.toS5Proves {φ : ModalFormula P} (h : KProves φ) : S5Proves φ := by
  induction h with
  | taut h => exact .taut h
  | dist φ ψ => exact .dist φ ψ
  | diaDef φ => exact .diaDef φ
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec _ ih => exact .nec ih

/-- Soundness of $\mathbf{K}$ over every Kripke frame `(W, R)`. -/
theorem KProves.validOnFrame {φ : ModalFormula P} (h : KProves φ) (R : SetRel W W) :
    φ.ValidOnFrame R := by
  induction h with
  | taut h =>
    intro V w
    exact (modalPropEval_decide_satisfies_iff R V w _).mp (h _)
  | dist φ ψ => exact ModalFormula.validOnFrame_box_imp_dist R φ ψ
  | diaDef φ =>
    intro V w
    rw [satisfies_modalBiimp]
    exact (ModalFormula.satisfies_neg_box_neg).symm
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | nec _ ih => exact ih.box

/-- Soundness of $\mathbf{S5}$ over every equivalence frame `(W, R)`. -/
theorem S5Proves.validOnEquivFrame {φ : ModalFormula P} (h : S5Proves φ) (R : SetRel W W)
    [R.IsRefl] [R.IsSymm] [R.IsTrans] : φ.ValidOnFrame R := by
  induction h with
  | taut h =>
    intro V w
    exact (modalPropEval_decide_satisfies_iff R V w _).mp (h _)
  | dist φ ψ => exact ModalFormula.validOnFrame_box_imp_dist R φ ψ
  | diaDef φ =>
    intro V w
    rw [satisfies_modalBiimp]
    exact (ModalFormula.satisfies_neg_box_neg).symm
  | axT φ => exact ModalFormula.validOnFrame_axiomT_of_isRefl R φ
  | ax4 φ => exact ModalFormula.validOnFrame_axiomFour_of_isTrans R φ
  | ax5 φ =>
    intro V w
    rw [ModalFormula.satisfies_imp, ModalFormula.satisfies_neg, ModalFormula.satisfies_box]
    intro hn v hwv
    change φ.box.neg.Satisfies R V v
    rw [ModalFormula.satisfies_neg, ModalFormula.satisfies_box]
    intro hall
    exact hn fun u hwu ↦ hall u (R.trans (R.symm hwv) hwu)
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | nec _ ih => exact ih.box

/-- Soundness of $\mathbf{S5}$ over every information model `M : InfoModel P W` (with total
epistemic accessibility `(Set.univ : SetRel M.worlds M.worlds)` on `M.worlds`). -/
theorem S5Proves.validInInfoModel {φ : ModalFormula P} (h : S5Proves φ) (M : InfoModel P W) :
    φ.ValidInModel (Set.univ : SetRel M.worlds M.worlds)
      (fun p ↦ {u : M.worlds | p ∈ M.val u.1}) :=
  h.validOnEquivFrame (Set.univ : SetRel M.worlds M.worlds) _

/-- Implication from a member `φ ∈ l` into `ModalFormula.disjList l` in `KProves`. -/
theorem KProves.imp_disjList_of_mem {φ : ModalFormula P} {l : List (ModalFormula P)}
    (hmem : φ ∈ l) : KProves (φ.imp (ModalFormula.disjList l)) := by
  induction l with
  | nil => cases hmem
  | cons a l ih =>
    rw [ModalFormula.disjList_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact .taut fun v ↦ by
        simp only [modalPropEval_imp, modalPropEval_or]
        cases modalPropEval v φ <;> cases modalPropEval v (.disjList l) <;> decide
    · exact .mp (.taut fun v ↦ by
        simp only [modalPropEval_imp, modalPropEval_or]
        cases modalPropEval v φ <;> cases modalPropEval v a <;>
          cases modalPropEval v (.disjList l) <;> decide) (ih hmem')

/-- Any member of `l` derives `ModalFormula.disjList l` in `KProves`. -/
theorem KProves.of_mem_disjList {φ : ModalFormula P} {l : List (ModalFormula P)}
    (hmem : φ ∈ l) (h : KProves φ) : KProves (ModalFormula.disjList l) :=
  .mp (KProves.imp_disjList_of_mem hmem) h

namespace S5Proves

theorem imp_disjList_of_mem {φ : ModalFormula P} {l : List (ModalFormula P)}
    (hmem : φ ∈ l) : S5Proves (φ.imp (ModalFormula.disjList l)) :=
  (KProves.imp_disjList_of_mem hmem).toS5Proves

theorem imp_refl (φ : ModalFormula P) : S5Proves (φ.imp φ) :=
  .taut fun v ↦ by
    simp only [modalPropEval_imp]
    cases modalPropEval v φ <;> decide

theorem imp_trans {φ ψ χ : ModalFormula P} (h₁ : S5Proves (φ.imp ψ))
    (h₂ : S5Proves (ψ.imp χ)) : S5Proves (φ.imp χ) :=
  .mp (.mp (.taut fun v ↦ by
    simp only [modalPropEval_imp]
    cases modalPropEval v φ <;> cases modalPropEval v ψ <;>
      cases modalPropEval v χ <;> decide) h₁) h₂

theorem and_intro {φ ψ : ModalFormula P} (h₁ : S5Proves φ) (h₂ : S5Proves ψ) :
    S5Proves (φ.and ψ) :=
  .mp (.mp (.taut fun v ↦ by
    simp only [modalPropEval_imp, modalPropEval_and]
    cases modalPropEval v φ <;> cases modalPropEval v ψ <;> decide) h₁) h₂

theorem and_left {φ ψ : ModalFormula P} (h : S5Proves (φ.and ψ)) : S5Proves φ :=
  .mp (.taut fun v ↦ by
    simp only [modalPropEval_imp, modalPropEval_and]
    cases modalPropEval v φ <;> cases modalPropEval v ψ <;> decide) h

theorem and_right {φ ψ : ModalFormula P} (h : S5Proves (φ.and ψ)) : S5Proves ψ :=
  .mp (.taut fun v ↦ by
    simp only [modalPropEval_imp, modalPropEval_and]
    cases modalPropEval v φ <;> cases modalPropEval v ψ <;> decide) h

theorem or_elim {φ ψ χ : ModalFormula P} (h₁ : S5Proves (φ.imp χ))
    (h₂ : S5Proves (ψ.imp χ)) : S5Proves ((φ.or ψ).imp χ) :=
  .mp (.mp (.taut fun v ↦ by
    simp only [modalPropEval_imp, modalPropEval_or]
    cases modalPropEval v φ <;> cases modalPropEval v ψ <;>
      cases modalPropEval v χ <;> decide) h₁) h₂

theorem biimp_intro {φ ψ : ModalFormula P} (h₁ : S5Proves (φ.imp ψ))
    (h₂ : S5Proves (ψ.imp φ)) : S5Proves (modalBiimp φ ψ) :=
  and_intro h₁ h₂

theorem biimp_mp {φ ψ : ModalFormula P} (h : S5Proves (modalBiimp φ ψ)) :
    S5Proves (φ.imp ψ) :=
  and_left h

theorem biimp_mpr {φ ψ : ModalFormula P} (h : S5Proves (modalBiimp φ ψ)) :
    S5Proves (ψ.imp φ) :=
  and_right h

theorem biimp_refl (φ : ModalFormula P) : S5Proves (modalBiimp φ φ) :=
  biimp_intro (imp_refl φ) (imp_refl φ)

theorem biimp_symm {φ ψ : ModalFormula P} (h : S5Proves (modalBiimp φ ψ)) :
    S5Proves (modalBiimp ψ φ) :=
  biimp_intro (biimp_mpr h) (biimp_mp h)

theorem biimp_trans {φ ψ χ : ModalFormula P} (h₁ : S5Proves (modalBiimp φ ψ))
    (h₂ : S5Proves (modalBiimp ψ χ)) : S5Proves (modalBiimp φ χ) :=
  biimp_intro (imp_trans (biimp_mp h₁) (biimp_mp h₂)) (imp_trans (biimp_mpr h₂) (biimp_mpr h₁))

theorem and_congr {φ₁ φ₂ ψ₁ ψ₂ : ModalFormula P} (h₁ : S5Proves (modalBiimp φ₁ φ₂))
    (h₂ : S5Proves (modalBiimp ψ₁ ψ₂)) : S5Proves (modalBiimp (φ₁.and ψ₁) (φ₂.and ψ₂)) :=
  .mp (.mp (.taut fun v ↦ by
    simp only [modalPropEval_imp, modalPropEval_biimp, modalPropEval_and]
    cases modalPropEval v φ₁ <;> cases modalPropEval v φ₂ <;>
      cases modalPropEval v ψ₁ <;> cases modalPropEval v ψ₂ <;> decide) h₁) h₂

theorem or_congr {φ₁ φ₂ ψ₁ ψ₂ : ModalFormula P} (h₁ : S5Proves (modalBiimp φ₁ φ₂))
    (h₂ : S5Proves (modalBiimp ψ₁ ψ₂)) : S5Proves (modalBiimp (φ₁.or ψ₁) (φ₂.or ψ₂)) :=
  .mp (.mp (.taut fun v ↦ by
    simp only [modalPropEval_imp, modalPropEval_biimp, modalPropEval_or]
    cases modalPropEval v φ₁ <;> cases modalPropEval v φ₂ <;>
      cases modalPropEval v ψ₁ <;> cases modalPropEval v ψ₂ <;> decide) h₁) h₂

theorem neg_congr {φ₁ φ₂ : ModalFormula P} (h : S5Proves (modalBiimp φ₁ φ₂)) :
    S5Proves (modalBiimp φ₁.neg φ₂.neg) :=
  .mp (.taut fun v ↦ by
    simp only [modalPropEval_imp, modalPropEval_biimp, modalPropEval_neg]
    cases modalPropEval v φ₁ <;> cases modalPropEval v φ₂ <;> decide) h

theorem box_mono {φ ψ : ModalFormula P} (h : S5Proves (φ.imp ψ)) :
    S5Proves (φ.box.imp ψ.box) :=
  .mp (.dist φ ψ) (.nec h)

theorem box_congr {φ ψ : ModalFormula P} (h : S5Proves (modalBiimp φ ψ)) :
    S5Proves (modalBiimp φ.box ψ.box) :=
  biimp_intro (box_mono (biimp_mp h)) (box_mono (biimp_mpr h))

theorem dia_congr {φ ψ : ModalFormula P} (h : S5Proves (modalBiimp φ ψ)) :
    S5Proves (modalBiimp φ.dia ψ.dia) :=
  biimp_trans (.diaDef φ)
    (biimp_trans (neg_congr (box_congr (neg_congr h))) (biimp_symm (.diaDef ψ)))

theorem box_and_biimp (φ ψ : ModalFormula P) :
    S5Proves (modalBiimp (φ.and ψ).box (φ.box.and ψ.box)) := by
  have hb1 : S5Proves ((φ.and ψ).box.imp φ.box) :=
    box_mono (.taut fun v ↦ by
      simp only [modalPropEval_imp, modalPropEval_and]
      cases modalPropEval v φ <;> cases modalPropEval v ψ <;> decide)
  have hb2 : S5Proves ((φ.and ψ).box.imp ψ.box) :=
    box_mono (.taut fun v ↦ by
      simp only [modalPropEval_imp, modalPropEval_and]
      cases modalPropEval v φ <;> cases modalPropEval v ψ <;> decide)
  have hf : S5Proves ((φ.and ψ).box.imp (φ.box.and ψ.box)) :=
    .mp (.mp (.taut fun v ↦ by
      simp only [modalPropEval_imp, modalPropEval_and, modalPropEval_box]
      cases v (φ.and ψ).box <;> cases v φ.box <;> cases v ψ.box <;> decide) hb1) hb2
  have hcur : S5Proves (φ.imp (ψ.imp (φ.and ψ))) := .taut fun v ↦ by
    simp only [modalPropEval_imp, modalPropEval_and]
    cases modalPropEval v φ <;> cases modalPropEval v ψ <;> decide
  have hb : S5Proves (φ.box.imp (ψ.box.imp (φ.and ψ).box)) :=
    imp_trans (box_mono hcur) (.dist ψ (φ.and ψ))
  have hr : S5Proves ((φ.box.and ψ.box).imp (φ.and ψ).box) :=
    .mp (.taut fun v ↦ by
      simp only [modalPropEval_imp, modalPropEval_and, modalPropEval_box]
      cases v φ.box <;> cases v ψ.box <;> cases v (φ.and ψ).box <;> decide) hb
  exact biimp_intro hf hr

theorem box_conjList_biimp (l : List (ModalFormula P)) :
    S5Proves (modalBiimp (ModalFormula.conjList l).box
      (ModalFormula.conjList (l.map ModalFormula.box))) := by
  induction l with
  | nil =>
    rw [ModalFormula.conjList_nil, List.map_nil, ModalFormula.conjList_nil]
    have hf : S5Proves ((ModalFormula.top : ModalFormula P).box.imp .top) :=
      .taut fun v ↦ by
        simp only [modalPropEval_imp, modalPropEval_top, modalPropEval_box]
        cases v (ModalFormula.top : ModalFormula P).box <;> decide
    have hbox : S5Proves (ModalFormula.top : ModalFormula P).box :=
      .nec (.taut fun v ↦ by simp)
    have hr : S5Proves ((ModalFormula.top : ModalFormula P).imp
        (ModalFormula.top : ModalFormula P).box) :=
      .mp (.taut (φ := (ModalFormula.top : ModalFormula P).box.imp
          ((ModalFormula.top : ModalFormula P).imp (ModalFormula.top : ModalFormula P).box))
        fun v ↦ by
          simp only [modalPropEval_imp, modalPropEval_top, modalPropEval_box]
          cases v (ModalFormula.top : ModalFormula P).box <;> decide) hbox
    exact biimp_intro hf hr
  | cons a l ih =>
    rw [ModalFormula.conjList_cons, List.map_cons, ModalFormula.conjList_cons]
    exact biimp_trans (box_and_biimp a (ModalFormula.conjList l))
      (and_congr (biimp_refl a.box) ih)

theorem conjList_append_biimp (l₁ l₂ : List (ModalFormula P)) :
    S5Proves (modalBiimp (ModalFormula.conjList (l₁ ++ l₂))
      ((ModalFormula.conjList l₁).and (ModalFormula.conjList l₂))) := by
  induction l₁ with
  | nil =>
    rw [List.nil_append, ModalFormula.conjList_nil]
    exact .taut fun v ↦ by
      simp only [modalPropEval_biimp, modalPropEval_and, modalPropEval_top]
      cases modalPropEval v (.conjList l₂) <;> decide
  | cons a l ih =>
    rw [List.cons_append, ModalFormula.conjList_cons, ModalFormula.conjList_cons]
    exact biimp_trans (and_congr (biimp_refl a) ih) (.taut fun v ↦ by
      simp only [modalPropEval_biimp, modalPropEval_and]
      cases modalPropEval v a <;> cases modalPropEval v (.conjList l) <;>
        cases modalPropEval v (.conjList l₂) <;> decide)

theorem conjList_iff {l : List (ModalFormula P)} :
    S5Proves (ModalFormula.conjList l) ↔ ∀ φ ∈ l, S5Proves φ := by
  induction l with
  | nil =>
    rw [ModalFormula.conjList_nil]
    exact ⟨fun _ _ h ↦ False.elim (List.not_mem_nil h), fun _ ↦ .taut fun v ↦ by simp⟩
  | cons a l ih =>
    rw [ModalFormula.conjList_cons]
    refine ⟨fun h φ hφ ↦ ?_, fun h ↦ ?_⟩
    · rcases List.mem_cons.mp hφ with rfl | hmem
      · exact and_left h
      · exact ih.mp (and_right h) φ hmem
    · exact and_intro (h a List.mem_cons_self)
        (ih.mpr fun φ hφ ↦ h φ (List.mem_cons_of_mem a hφ))

theorem dia_or_biimp (φ ψ : ModalFormula P) :
    S5Proves (modalBiimp (φ.or ψ).dia (φ.dia.or ψ.dia)) := by
  have hdem : S5Proves (modalBiimp (φ.or ψ).neg (φ.neg.and ψ.neg)) :=
    .taut fun v ↦ by
      simp only [modalPropEval_biimp, modalPropEval_neg, modalPropEval_or, modalPropEval_and]
      cases modalPropEval v φ <;> cases modalPropEval v ψ <;> decide
  have h1 := biimp_trans (.diaDef (φ.or ψ)) (neg_congr (box_congr hdem))
  have h2 := biimp_trans h1 (neg_congr (box_and_biimp φ.neg ψ.neg))
  have h3 : S5Proves (modalBiimp (φ.or ψ).dia (φ.neg.box.neg.or ψ.neg.box.neg)) :=
    biimp_trans h2 (.taut fun v ↦ by
      simp only [modalPropEval_biimp, modalPropEval_neg, modalPropEval_and, modalPropEval_or,
        modalPropEval_box]
      cases v φ.neg.box <;> cases v ψ.neg.box <;> decide)
  exact biimp_trans h3 (or_congr (biimp_symm (.diaDef φ)) (biimp_symm (.diaDef ψ)))

theorem box_or_box_biimp (φ ψ : ModalFormula P) :
    S5Proves (modalBiimp (φ.or ψ.box).box (φ.box.or ψ.box)) := by
  refine biimp_intro ?_ ?_
  · have h1 : S5Proves ((φ.or ψ.box).box.imp (ψ.box.neg.box.imp φ.box)) :=
      imp_trans
        (box_mono (.taut fun v ↦ by
          simp only [modalPropEval_imp, modalPropEval_or, modalPropEval_neg]
          cases modalPropEval v φ <;> cases modalPropEval v ψ.box <;> decide))
        (.dist ψ.box.neg φ)
    exact .mp (.mp (.taut fun v ↦ by
      simp only [modalPropEval_imp, modalPropEval_neg, modalPropEval_or, modalPropEval_box]
      cases v ψ.box <;> cases v ψ.box.neg.box <;>
        cases v (φ.or ψ.box).box <;> cases v φ.box <;> decide) (.ax5 ψ)) h1
  · exact or_elim
      (box_mono (.taut fun v ↦ by
        simp only [modalPropEval_imp, modalPropEval_or]
        cases modalPropEval v φ <;> cases modalPropEval v ψ.box <;> decide))
      (imp_trans (.ax4 ψ) (box_mono (.taut fun v ↦ by
        simp only [modalPropEval_imp, modalPropEval_or]
        cases modalPropEval v φ <;> cases modalPropEval v ψ.box <;> decide)))

theorem box_or_dia_biimp (φ ψ : ModalFormula P) :
    S5Proves (modalBiimp (φ.or ψ.dia).box (φ.box.or ψ.dia)) := by
  have hd : S5Proves (modalBiimp (φ.or ψ.dia) (φ.or ψ.neg.box.neg)) :=
    or_congr (biimp_refl φ) (.diaDef ψ)
  have h1 := box_congr hd
  have hneg5 : S5Proves (ψ.neg.box.neg.imp ψ.neg.box.neg.box) := .ax5 ψ.neg
  have hneg4 : S5Proves (ψ.neg.box.neg.neg.imp ψ.neg.box.neg.neg.box) :=
    imp_trans (.taut fun v ↦ by
      simp only [modalPropEval_imp, modalPropEval_neg, modalPropEval_box]
      cases v ψ.neg.box <;> decide)
      (imp_trans (.ax4 ψ.neg) (box_mono (.taut fun v ↦ by
        simp only [modalPropEval_imp, modalPropEval_neg, modalPropEval_box]
        cases v ψ.neg.box <;> decide)))
  have hbox_neg_box : S5Proves
      (modalBiimp (φ.or ψ.neg.box.neg).box (φ.box.or ψ.neg.box.neg)) := by
    refine biimp_intro ?_ ?_
    · have himp :
          S5Proves ((φ.or ψ.neg.box.neg).box.imp (ψ.neg.box.neg.neg.box.imp φ.box)) :=
        imp_trans
          (box_mono (.taut fun v ↦ by
            simp only [modalPropEval_imp, modalPropEval_or, modalPropEval_neg, modalPropEval_box]
            cases modalPropEval v φ <;> cases v ψ.neg.box <;> decide))
          (.dist ψ.neg.box.neg.neg φ)
      exact .mp (.mp (.taut fun v ↦ by
        simp only [modalPropEval_imp, modalPropEval_neg, modalPropEval_or, modalPropEval_box]
        cases v ψ.neg.box.neg.neg.box <;> cases v (φ.or ψ.neg.box.neg).box <;>
          cases v φ.box <;> cases v ψ.neg.box <;> decide) hneg4) himp
    · exact or_elim
        (box_mono (.taut fun v ↦ by
          simp only [modalPropEval_imp, modalPropEval_or, modalPropEval_neg, modalPropEval_box]
          cases modalPropEval v φ <;> cases v ψ.neg.box <;> decide))
        (imp_trans hneg5 (box_mono (.taut fun v ↦ by
          simp only [modalPropEval_imp, modalPropEval_or, modalPropEval_neg, modalPropEval_box]
          cases modalPropEval v φ <;> cases v ψ.neg.box <;> decide)))
  exact biimp_trans h1
    (biimp_trans hbox_neg_box (or_congr (biimp_refl φ.box) (biimp_symm (.diaDef ψ))))

theorem box_or_disjList_box_biimp (φ : ModalFormula P) (l : List (ModalFormula P)) :
    S5Proves (modalBiimp (φ.or (ModalFormula.disjList (l.map ModalFormula.box))).box
      (φ.box.or (ModalFormula.disjList (l.map ModalFormula.box)))) := by
  induction l with
  | nil =>
    rw [List.map_nil, ModalFormula.disjList_nil]
    have harg : S5Proves (modalBiimp (φ.or .bot) φ) := .taut fun v ↦ by
      simp only [modalPropEval_biimp, modalPropEval_or, modalPropEval_bot]
      cases modalPropEval v φ <;> decide
    exact biimp_trans (box_congr harg) (.taut fun v ↦ by
      simp only [modalPropEval_biimp, modalPropEval_or, modalPropEval_bot, modalPropEval_box]
      cases v φ.box <;> decide)
  | cons a l ih =>
    rw [List.map_cons, ModalFormula.disjList_cons]
    have hassoc : S5Proves (modalBiimp
        (φ.or (a.box.or (ModalFormula.disjList (l.map ModalFormula.box))))
        ((φ.or (ModalFormula.disjList (l.map ModalFormula.box))).or a.box)) :=
      .taut fun v ↦ by
        simp only [modalPropEval_biimp, modalPropEval_or, modalPropEval_box]
        cases modalPropEval v φ <;> cases v a.box <;>
          cases modalPropEval v (.disjList (l.map ModalFormula.box)) <;> decide
    have h1 := box_congr hassoc
    have h2 := biimp_trans h1 (box_or_box_biimp (φ.or (.disjList (l.map ModalFormula.box))) a)
    have h3 := biimp_trans h2 (or_congr ih (biimp_refl a.box))
    exact biimp_trans h3 (.taut fun v ↦ by
      simp only [modalPropEval_biimp, modalPropEval_or, modalPropEval_box]
      cases v φ.box <;> cases v a.box <;>
        cases modalPropEval v (.disjList (l.map ModalFormula.box)) <;> decide)

end S5Proves

end SystemsKS5

end Papers.arxiv_2203_12253
