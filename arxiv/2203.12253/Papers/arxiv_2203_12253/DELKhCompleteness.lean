module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "Inquisitive Logic as an Epistemic Logic of Knowing
How", arXiv:2203.12253 (https://arxiv.org/abs/2203.12253; DOI: 10.1016/j.apal.2022.103145).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2203_12253.ReductionAxioms
public import Papers.arxiv_2203_12253.S5Completeness
public import Papers.arxiv_2203_12253.FormulaResolutions

/-!
# Elimination of $\mathsf{Kh}$ and $\Box$, Expressivity, Completeness, and Decidability of
$\mathsf{SDELKh}$ (`arXiv:2203.12253`, Section 4)

Syntactic reduction of $\mathbf{DELKh}$ to the epistemic fragment $\mathbf{EL}$ via `elimKh` and
`elimBox`, translation between `ModalFormula P`
and epistemic `DELKhFormula P` (`modalToDELKh`, `DELKhFormula.toModal`), lifting of $\mathbf{S5}$
theorems into $\mathsf{SDELKh}$ (`S5Proves.toSDELKh`), expressive equivalence  and
its epistemic-state corollary (L1455), soundness and completeness of $\mathsf{SDELKh}$
(`sdelkhProves_iff_valid`), computable decidability (`sdelkhIsValidBool`,
`instDecidablePredSDELKhProves`, `decidableDELKhValid`), and syntactic provability of
$\mathsf{KhKP}$ (L1575).

## Main declarations

- `Papers.arxiv_2203_12253.modalToDELKh`,
  `Papers.arxiv_2203_12253.DELKhFormula.toModal`,
  `Papers.arxiv_2203_12253.S5Proves.toSDELKh`,
  `Papers.arxiv_2203_12253.sdelkh_toModal_toDELKh_biimp`.
- `Papers.arxiv_2203_12253.elimKhProp`, `Papers.arxiv_2203_12253.elimKh`,
  `Papers.arxiv_2203_12253.isKhFree_elimKh`, `Papers.arxiv_2203_12253.sdelkh_biimp_elimKh`,
  `Papers.arxiv_2203_12253.sdelkh_exists_isKhFree_biimp`.
- `Papers.arxiv_2203_12253.S5Clause.toDELKh`,
  `Papers.arxiv_2203_12253.S5Clause.reduceBoxDELKh`,
  `Papers.arxiv_2203_12253.cnfToDELKh`, `Papers.arxiv_2203_12253.boxReduceCNF`,
  `Papers.arxiv_2203_12253.elimBox`, `Papers.arxiv_2203_12253.isEpistemic_elimBox`,
  `Papers.arxiv_2203_12253.sdelkh_elimBox_biimp`,
  `Papers.arxiv_2203_12253.sdelkh_exists_isEpistemic_biimp`.
- `Papers.arxiv_2203_12253.toEL`, `Papers.arxiv_2203_12253.isEpistemic_toEL`,
  `Papers.arxiv_2203_12253.sdelkh_biimp_toEL`, `Papers.arxiv_2203_12253.toEL_satisfies_iff`,
  `Papers.arxiv_2203_12253.exists_isEpistemic_valid_biimp`,
  `Papers.arxiv_2203_12253.exists_isEpistemic_equiv_supports`.
- `Papers.arxiv_2203_12253.sdelkhProves_iff_valid`,
  `Papers.arxiv_2203_12253.sdelkhProves_iff_valid_univ`,
  `Papers.arxiv_2203_12253.sdelkhIsValidBool`,
  `Papers.arxiv_2203_12253.sdelkhIsValidBool_eq_true_iff`,
  `Papers.arxiv_2203_12253.instDecidablePredSDELKhProves`,
  `Papers.arxiv_2203_12253.decidableDELKhValid`,
  `Papers.arxiv_2203_12253.sdelkh_khKP`.

## Source correspondence

Corresponds to Section 4 ( through `\KhKP`, L1427–1576) of
`main.tex`:
- Eliminating $\mathsf{Kh}$ (, L1427–1432):
  `elimKh`, `sdelkh_biimp_elimKh`, `sdelkh_exists_isKhFree_biimp`.
- Eliminating $\Box$ (, L1434–1443):
  `elimBox`, `sdelkh_elimBox_biimp`, `sdelkh_exists_isEpistemic_biimp`.
- Expressivity (, L1446–1457):
  `exists_isEpistemic_valid_biimp`, `toEL_satisfies_iff`, `exists_isEpistemic_equiv_supports`.
- Completeness (L1463–1469): `sdelkhProves_iff_valid`, `sdelkhProves_iff_valid_univ`.
- Decidability (L1471–1473): `sdelkhIsValidBool`, `sdelkhIsValidBool_eq_true_iff`,
  `instDecidablePredSDELKhProves`, `decidableDELKhValid`.
- Syntactic provability of $\mathsf{KhKP}$ (L1575): `sdelkh_khKP`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_12253

universe u w

/-! ### Translation Between `ModalFormula` and Epistemic `DELKhFormula` -/

section ModalDELKhBridge

variable {P : Type u} {W : Type w}

/-- Canonical translation from `ModalFormula P` into the epistemic fragment of `DELKhFormula P`,
interpreting `□` as `K` and `◇` as `K̂`. -/
def modalToDELKh : ModalFormula P → DELKhFormula P
  | .var p => .var p
  | .top => .top
  | .bot => .bot
  | .and φ ψ => (modalToDELKh φ).and (modalToDELKh ψ)
  | .or φ ψ => (modalToDELKh φ).or (modalToDELKh ψ)
  | .neg φ => (modalToDELKh φ).neg
  | .box φ => .k (modalToDELKh φ)
  | .dia φ => (modalToDELKh φ).kHat

@[simp, grind =]
lemma modalToDELKh_var (p : P) : modalToDELKh (ModalFormula.var p) = .var p := rfl

@[simp, grind =]
lemma modalToDELKh_top : modalToDELKh (ModalFormula.top : ModalFormula P) = .top := rfl

@[simp, grind =]
lemma modalToDELKh_bot : modalToDELKh (ModalFormula.bot : ModalFormula P) = .bot := rfl

@[simp, grind =]
lemma modalToDELKh_and (φ ψ : ModalFormula P) :
    modalToDELKh (φ.and ψ) = (modalToDELKh φ).and (modalToDELKh ψ) := rfl

@[simp, grind =]
lemma modalToDELKh_or (φ ψ : ModalFormula P) :
    modalToDELKh (φ.or ψ) = (modalToDELKh φ).or (modalToDELKh ψ) := rfl

@[simp, grind =]
lemma modalToDELKh_neg (φ : ModalFormula P) :
    modalToDELKh φ.neg = (modalToDELKh φ).neg := rfl

@[simp, grind =]
lemma modalToDELKh_box (φ : ModalFormula P) :
    modalToDELKh φ.box = .k (modalToDELKh φ) := rfl

@[simp, grind =]
lemma modalToDELKh_dia (φ : ModalFormula P) :
    modalToDELKh φ.dia = (modalToDELKh φ).kHat := rfl

@[simp, grind =]
lemma modalToDELKh_imp (φ ψ : ModalFormula P) :
    modalToDELKh (φ.imp ψ) = (modalToDELKh φ).neg.or (modalToDELKh ψ) := by
  rw [ModalFormula.imp_def, modalToDELKh_or, modalToDELKh_neg]

@[simp, grind =]
lemma modalToDELKh_conjList (l : List (ModalFormula P)) :
    modalToDELKh (ModalFormula.conjList l) = DELKhFormula.listAnd (l.map modalToDELKh) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

@[simp, grind =]
lemma modalToDELKh_disjList (l : List (ModalFormula P)) :
    modalToDELKh (ModalFormula.disjList l) = DELKhFormula.listOr (l.map modalToDELKh) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- Every translated `ModalFormula P` lies in the epistemic fragment $\mathbf{EL}$. -/
@[simp]
theorem isEpistemic_modalToDELKh (φ : ModalFormula P) : (modalToDELKh φ).IsEpistemic := by
  induction φ with
  | var _ | bot => trivial
  | top => exact (DELKhFormula.isEpistemic_top).mpr trivial
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | neg _ ih => exact (DELKhFormula.isEpistemic_neg _).mpr ih
  | box _ ih => exact ih
  | dia _ ih => exact (DELKhFormula.isEpistemic_kHat _).mpr ih

private lemma modalPropEval_compose_modalToDELKh (v : DELKhFormula P → Bool)
    (φ : ModalFormula P) :
    modalPropEval (fun ψ ↦ DELKhFormula.propEval v (modalToDELKh ψ)) φ =
      DELKhFormula.propEval v (modalToDELKh φ) := by
  induction φ with
  | var _ | top | bot | box _ | dia _ => rfl
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih => simp [ih]

/-- Tautology preservation under `modalToDELKh`. -/
theorem isTaut_modalToDELKh {φ : ModalFormula P} (h : ModalIsTaut φ) :
    (modalToDELKh φ).IsTaut := by
  intro v
  rw [← modalPropEval_compose_modalToDELKh v φ]
  exact h (fun ψ ↦ DELKhFormula.propEval v (modalToDELKh ψ))

/-- Equivalence in `SDELKhProves` between `modalToDELKh (φ.imp ψ)` and
`(modalToDELKh φ).imp (modalToDELKh ψ)`. -/
theorem sdelkh_modalToDELKh_imp_biimp (φ ψ : ModalFormula P) :
    SDELKhProves ((modalToDELKh (φ.imp ψ)).biimp ((modalToDELKh φ).imp (modalToDELKh ψ))) := by
  rw [modalToDELKh_imp]
  exact .taut fun v ↦ by
    simp only [DELKhFormula.propEval_biimp, DELKhFormula.propEval_or, DELKhFormula.propEval_neg,
      DELKhFormula.propEval_imp]
    cases DELKhFormula.propEval v (modalToDELKh φ) <;>
      cases DELKhFormula.propEval v (modalToDELKh ψ) <;> decide

/-- Equivalence in `SDELKhProves` between `modalToDELKh (modalBiimp φ ψ)` and
`(modalToDELKh φ).biimp (modalToDELKh ψ)`. -/
theorem sdelkh_modalToDELKh_modalBiimp_biimp (φ ψ : ModalFormula P) :
    SDELKhProves
      ((modalToDELKh (modalBiimp φ ψ)).biimp ((modalToDELKh φ).biimp (modalToDELKh ψ))) := by
  rw [modalBiimp_def, modalToDELKh_and, DELKhFormula.biimp_def]
  exact SDELKhProves.and_congr (sdelkh_modalToDELKh_imp_biimp φ ψ)
    (sdelkh_modalToDELKh_imp_biimp ψ φ)

/-- Equivalence in `SDELKhProves` between `modalToDELKh (ofIntFormulaModal α)` and
`DELKhFormula.ofIntFormula α`. -/
theorem sdelkh_modalToDELKh_ofIntFormulaModal_biimp (α : IntFormula P) :
    SDELKhProves ((modalToDELKh (ofIntFormulaModal α)).biimp (.ofIntFormula α)) := by
  induction α with
  | var p => exact SDELKhProves.biimp_refl (.var p)
  | bot => exact SDELKhProves.biimp_refl .bot
  | and α β ih₁ ih₂ =>
    rw [ofIntFormulaModal_and, modalToDELKh_and, DELKhFormula.ofIntFormula_and]
    exact SDELKhProves.and_congr ih₁ ih₂
  | or α β ih₁ ih₂ =>
    rw [ofIntFormulaModal_or, modalToDELKh_or, DELKhFormula.ofIntFormula_or]
    exact SDELKhProves.or_congr ih₁ ih₂
  | imp α β ih₁ ih₂ =>
    rw [ofIntFormulaModal_imp, DELKhFormula.ofIntFormula_imp]
    exact SDELKhProves.biimp_trans (sdelkh_modalToDELKh_imp_biimp _ _)
      (SDELKhProves.imp_congr ih₁ ih₂)

/-- Every theorem of $\mathbf{S5}$ translates via `modalToDELKh` to a theorem of
$\mathsf{SDELKh}$. -/
theorem S5Proves.toSDELKh {φ : ModalFormula P} (h : S5Proves φ) :
    SDELKhProves (modalToDELKh φ) := by
  induction h with
  | taut h => exact .taut (isTaut_modalToDELKh h)
  | dist φ ψ =>
    have h₁ : SDELKhProves
        ((DELKhFormula.k (modalToDELKh (φ.imp ψ))).imp
          (.k ((modalToDELKh φ).imp (modalToDELKh ψ)))) :=
      SDELKhProves.k_mono (SDELKhProves.biimp_mp (sdelkh_modalToDELKh_imp_biimp φ ψ))
    have h₂ := SDELKhProves.imp_trans h₁ (.distK (modalToDELKh φ) (modalToDELKh ψ))
    have h₃ : SDELKhProves
        (((DELKhFormula.k (modalToDELKh φ)).imp (.k (modalToDELKh ψ))).imp
          (modalToDELKh (φ.box.imp ψ.box))) :=
      SDELKhProves.biimp_mpr (sdelkh_modalToDELKh_imp_biimp φ.box ψ.box)
    have h₄ : SDELKhProves
        ((modalToDELKh (φ.imp ψ).box).imp (modalToDELKh (φ.box.imp ψ.box))) :=
      SDELKhProves.imp_trans h₂ h₃
    exact .mp
      (SDELKhProves.biimp_mpr (sdelkh_modalToDELKh_imp_biimp (φ.imp ψ).box (φ.box.imp ψ.box)))
      h₄
  | diaDef φ =>
    rw [modalBiimp_def, modalToDELKh_and, modalToDELKh_imp, modalToDELKh_imp,
      modalToDELKh_dia, modalToDELKh_neg, modalToDELKh_box, modalToDELKh_neg,
      DELKhFormula.kHat_def]
    exact .taut fun v ↦ by
      simp only [DELKhFormula.propEval_and, DELKhFormula.propEval_or, DELKhFormula.propEval_neg]
      cases DELKhFormula.propEval v (DELKhFormula.k (modalToDELKh φ).neg) <;> decide
  | axT φ =>
    exact .mp (SDELKhProves.biimp_mpr (sdelkh_modalToDELKh_imp_biimp φ.box φ))
      (.tK (modalToDELKh φ))
  | ax4 φ =>
    exact .mp (SDELKhProves.biimp_mpr (sdelkh_modalToDELKh_imp_biimp φ.box φ.box.box))
      (.fourK (modalToDELKh φ))
  | ax5 φ =>
    exact .mp (SDELKhProves.biimp_mpr (sdelkh_modalToDELKh_imp_biimp φ.box.neg φ.box.neg.box))
      (.fiveK (modalToDELKh φ))
  | mp _ _ ih₁ ih₂ =>
    rw [modalToDELKh_imp] at ih₁
    exact .mp (.mp (.taut fun v ↦ by
      simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or, DELKhFormula.propEval_neg]
      cases DELKhFormula.propEval v _ <;> cases DELKhFormula.propEval v _ <;> decide) ih₁) ih₂
  | nec _ ih => exact .necK ih

/-- Canonical embedding of the epistemic fragment $\mathbf{EL}$ of `DELKhFormula P` into
`ModalFormula P` (`K` ↦ `□`, `var`/`bot`/`and`/`or`/`imp` preserved). -/
def DELKhFormula.toModal : DELKhFormula P → ModalFormula P
  | .var p => .var p
  | .bot => .bot
  | .and φ ψ => φ.toModal.and ψ.toModal
  | .or φ ψ => φ.toModal.or ψ.toModal
  | .imp φ ψ => φ.toModal.imp ψ.toModal
  | .k φ => φ.toModal.box
  | .kh _ => .bot
  | .box _ => .bot

@[simp, grind =]
lemma DELKhFormula.toModal_var (p : P) : (DELKhFormula.var p).toModal = .var p := rfl

@[simp, grind =]
lemma DELKhFormula.toModal_bot : (DELKhFormula.bot : DELKhFormula P).toModal = .bot := rfl

@[simp, grind =]
lemma DELKhFormula.toModal_and (φ ψ : DELKhFormula P) :
    (φ.and ψ).toModal = φ.toModal.and ψ.toModal := rfl

@[simp, grind =]
lemma DELKhFormula.toModal_or (φ ψ : DELKhFormula P) :
    (φ.or ψ).toModal = φ.toModal.or ψ.toModal := rfl

@[simp, grind =]
lemma DELKhFormula.toModal_imp (φ ψ : DELKhFormula P) :
    (φ.imp ψ).toModal = φ.toModal.imp ψ.toModal := rfl

@[simp, grind =]
lemma DELKhFormula.toModal_k (φ : DELKhFormula P) :
    (DELKhFormula.k φ).toModal = φ.toModal.box := rfl

/-- For every epistemic formula `φ`, `modalToDELKh φ.toModal` is provably equivalent to `φ` in
$\mathsf{SDELKh}$. -/
theorem sdelkh_toModal_toDELKh_biimp {φ : DELKhFormula P} (h : φ.IsEpistemic) :
    SDELKhProves ((modalToDELKh φ.toModal).biimp φ) := by
  induction φ with
  | var p => exact SDELKhProves.biimp_refl (.var p)
  | bot => exact SDELKhProves.biimp_refl .bot
  | and _ _ ih₁ ih₂ =>
    exact SDELKhProves.and_congr (ih₁ h.1) (ih₂ h.2)
  | or _ _ ih₁ ih₂ =>
    exact SDELKhProves.or_congr (ih₁ h.1) (ih₂ h.2)
  | imp φ ψ ih₁ ih₂ =>
    rw [DELKhFormula.toModal_imp]
    exact SDELKhProves.biimp_trans (sdelkh_modalToDELKh_imp_biimp φ.toModal ψ.toModal)
      (SDELKhProves.imp_congr (ih₁ h.1) (ih₂ h.2))
  | k _ ih => exact SDELKhProves.k_congr (ih h)
  | kh _ | box _ => exact h.elim

/-- Satisfaction equivalence between epistemic `φ : DELKhFormula P` on `M` and `φ.toModal` on the
induced total Kripke model over `M.worlds`. -/
theorem satisfies_toModal_iff (M : InfoModel P W) {w : W} (hw : w ∈ M.worlds)
    {φ : DELKhFormula P} (h : φ.IsEpistemic) :
    φ.toModal.Satisfies (Set.univ : SetRel M.worlds M.worlds)
        (fun p ↦ {u : M.worlds | p ∈ M.val u.1}) ⟨w, hw⟩ ↔
      φ.Satisfies M w := by
  induction φ generalizing w with
  | var p => simp
  | bot => simp
  | and _ _ ih₁ ih₂ => simp [ih₁ hw h.1, ih₂ hw h.2]
  | or _ _ ih₁ ih₂ => simp [ih₁ hw h.1, ih₂ hw h.2]
  | imp _ _ ih₁ ih₂ => simp [ih₁ hw h.1, ih₂ hw h.2]
  | k ψ ih =>
    rw [DELKhFormula.toModal_k, ModalFormula.satisfies_box, DELKhFormula.satisfies_k]
    exact ⟨fun hk v hv ↦ (ih hv h).mp (hk ⟨v, hv⟩ trivial),
      fun hk ⟨v, hv⟩ _ ↦ (ih hv h).mpr (hk v hv)⟩
  | kh _ | box _ => exact h.elim

end ModalDELKhBridge

/-! ### Eliminating $\mathsf{Kh}$ -/

section ElimKh

variable {P : Type u}

/-- Syntactic elimination of `Kh α` into `DELKhFormula P` using `KKhp`/`KhK`, `Kh⊥`, `Kh∧`,
`Kh∨`, and `Kh→`. -/
def elimKhProp : IntFormula P → DELKhFormula P
  | .var p => .k (.var p)
  | .bot => .bot
  | .and α β => (elimKhProp α).and (elimKhProp β)
  | .or α β => (elimKhProp α).or (elimKhProp β)
  | .imp α β => .k (.box ((elimKhProp α).imp (elimKhProp β)))

/-- Every `elimKhProp α` is `Kh`-free. -/
@[simp]
theorem isKhFree_elimKhProp (α : IntFormula P) : (elimKhProp α).IsKhFree := by
  induction α with
  | var _ | bot => trivial
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩

/-- `⊢ Kh α ↔ elimKhProp α` in $\mathsf{SDELKh}$. -/
theorem sdelkh_kh_biimp_elimKhProp (α : IntFormula P) :
    SDELKhProves ((DELKhFormula.kh α).biimp (elimKhProp α)) := by
  induction α with
  | var p => exact SDELKhProves.biimp_intro (.khK (.var p)) (.kKhp p)
  | bot => exact .khBot
  | and α β ih₁ ih₂ =>
    exact SDELKhProves.biimp_trans (.khAnd α β) (SDELKhProves.and_congr ih₁ ih₂)
  | or α β ih₁ ih₂ =>
    exact SDELKhProves.biimp_trans (.khOr α β) (SDELKhProves.or_congr ih₁ ih₂)
  | imp α β ih₁ ih₂ =>
    exact SDELKhProves.biimp_trans (.khImp α β)
      (SDELKhProves.k_congr (SDELKhProves.box_congr (SDELKhProves.imp_congr ih₁ ih₂)))

/-- Eliminates all `Kh` operators from any `DELKhFormula P`, yielding a `Kh`-free formula. -/
def elimKh : DELKhFormula P → DELKhFormula P
  | .var p => .var p
  | .bot => .bot
  | .and φ ψ => (elimKh φ).and (elimKh ψ)
  | .or φ ψ => (elimKh φ).or (elimKh ψ)
  | .imp φ ψ => (elimKh φ).imp (elimKh ψ)
  | .k φ => .k (elimKh φ)
  | .kh α => elimKhProp α
  | .box φ => .box (elimKh φ)

/-- `elimKh φ` is always `Kh`-free (`IsKhFree`). -/
@[simp]
theorem isKhFree_elimKh (φ : DELKhFormula P) : (elimKh φ).IsKhFree := by
  induction φ with
  | var _ | bot => trivial
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | k _ ih | box _ ih => exact ih
  | kh α => exact isKhFree_elimKhProp α

/-- Every `DELKhFormula P` is provably equivalent in $\mathsf{SDELKh}$ to `elimKh φ`. -/
theorem sdelkh_biimp_elimKh (φ : DELKhFormula P) :
    SDELKhProves (φ.biimp (elimKh φ)) := by
  induction φ with
  | var p => exact SDELKhProves.biimp_refl (.var p)
  | bot => exact SDELKhProves.biimp_refl .bot
  | and _ _ ih₁ ih₂ => exact SDELKhProves.and_congr ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact SDELKhProves.or_congr ih₁ ih₂
  | imp _ _ ih₁ ih₂ => exact SDELKhProves.imp_congr ih₁ ih₂
  | k _ ih => exact SDELKhProves.k_congr ih
  | kh α => exact sdelkh_kh_biimp_elimKhProp α
  | box _ ih => exact SDELKhProves.box_congr ih

/-- **Lemma**: Every `DELKhFormula P` is provably equivalent in
$\mathsf{SDELKh}$ to a `Kh`-free (`\LDEL`) formula. -/
theorem sdelkh_exists_isKhFree_biimp (φ : DELKhFormula P) :
    ∃ ψ : DELKhFormula P, ψ.IsKhFree ∧ SDELKhProves (φ.biimp ψ) :=
  ⟨elimKh φ, isKhFree_elimKh φ, sdelkh_biimp_elimKh φ⟩

end ElimKh

/-! ### Eliminating $\Box$ and Reduction to $\mathbf{EL}$ -/

section ElimBox

variable {P : Type u}

/-- Realization of an `S5Clause P` directly inside `DELKhFormula P`:
`α ∨ K̂ β ∨ ⋁_{γ ∈ ks} K γ`. -/
def S5Clause.toDELKh (c : S5Clause P) : DELKhFormula P :=
  (DELKhFormula.ofIntFormula c.prop).or
    ((DELKhFormula.ofIntFormula c.kHat).kHat.or
      (.listOr (c.ks.map fun γ ↦ .k (.ofIntFormula γ))))

lemma S5Clause.toDELKh_def (c : S5Clause P) :
    c.toDELKh =
      (DELKhFormula.ofIntFormula c.prop).or
        ((DELKhFormula.ofIntFormula c.kHat).kHat.or
          (.listOr (c.ks.map fun γ ↦ .k (.ofIntFormula γ)))) := rfl

/-- Dynamic-box reduction of an `S5Clause P` in `DELKhFormula P` via $\mathsf{BD}$ and
$\mathsf{BKD}$: `α ∨ β ∨ ⋁_{γ ∈ ks} K(β ∨ γ)`. -/
def S5Clause.reduceBoxDELKh (c : S5Clause P) : DELKhFormula P :=
  (DELKhFormula.ofIntFormula c.prop).or
    ((DELKhFormula.ofIntFormula c.kHat).or
      (.listOr (c.ks.map fun γ ↦ .k (.ofIntFormula (c.kHat.or γ)))))

lemma S5Clause.reduceBoxDELKh_def (c : S5Clause P) :
    c.reduceBoxDELKh =
      (DELKhFormula.ofIntFormula c.prop).or
        ((DELKhFormula.ofIntFormula c.kHat).or
          (.listOr (c.ks.map fun γ ↦ .k (.ofIntFormula (c.kHat.or γ))))) := rfl

/-- `S5Clause.reduceBoxDELKh c` always belongs to the epistemic fragment $\mathbf{EL}$. -/
@[simp]
theorem isEpistemic_reduceBoxDELKh (c : S5Clause P) : c.reduceBoxDELKh.IsEpistemic := by
  rw [S5Clause.reduceBoxDELKh_def, DELKhFormula.isEpistemic_or, DELKhFormula.isEpistemic_or,
    DELKhFormula.isEpistemic_listOr]
  refine ⟨DELKhFormula.isEpistemic_ofIntFormula _, DELKhFormula.isEpistemic_ofIntFormula _, ?_⟩
  intro _ hmem
  obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hmem
  exact DELKhFormula.isEpistemic_ofIntFormula _

/-- Translation of `c.toModal` matches `c.toDELKh` provably in $\mathsf{SDELKh}$. -/
theorem sdelkh_s5Clause_toModal_biimp (c : S5Clause P) :
    SDELKhProves ((modalToDELKh c.toModal).biimp c.toDELKh) := by
  rw [S5Clause.toModal_def, S5Clause.toDELKh_def, modalToDELKh_or,
    modalToDELKh_or, modalToDELKh_dia, modalToDELKh_disjList, List.map_map]
  refine SDELKhProves.or_congr (sdelkh_modalToDELKh_ofIntFormulaModal_biimp c.prop)
    (SDELKhProves.or_congr
      (SDELKhProves.kHat_congr (sdelkh_modalToDELKh_ofIntFormulaModal_biimp c.kHat))
      (SDELKhProves.listOr_congr c.ks fun γ _ ↦ ?_))
  exact SDELKhProves.k_congr (sdelkh_modalToDELKh_ofIntFormulaModal_biimp γ)

/-- Clausewise box-elimination schema in $\mathsf{SDELKh}$:
`⊢ □(α ∨ K̂ β ∨ ⋁ K γ) ↔ α ∨ β ∨ ⋁ K(β ∨ γ)`. -/
theorem sdelkh_box_s5Clause_toDELKh (c : S5Clause P) :
    SDELKhProves ((DELKhFormula.box c.toDELKh).biimp c.reduceBoxDELKh) := by
  rw [S5Clause.toDELKh_def, S5Clause.reduceBoxDELKh_def]
  have hbd := sdelkh_bd c.prop
    ((DELKhFormula.ofIntFormula c.kHat).kHat.or
      (.listOr (c.ks.map fun γ ↦ .k (.ofIntFormula γ))))
  have hbkd := sdelkh_bkd_list c.kHat c.ks
  exact SDELKhProves.biimp_trans hbd
    (SDELKhProves.or_congr (SDELKhProves.biimp_refl (.ofIntFormula c.prop)) hbkd)

/-- Conjunction of `S5Clause.toDELKh` over a CNF list. -/
def cnfToDELKh (cs : List (S5Clause P)) : DELKhFormula P :=
  DELKhFormula.listAnd (cs.map S5Clause.toDELKh)

/-- Conjunction of box-reduced clauses `S5Clause.reduceBoxDELKh` over a CNF list. -/
def boxReduceCNF (cs : List (S5Clause P)) : DELKhFormula P :=
  DELKhFormula.listAnd (cs.map S5Clause.reduceBoxDELKh)

/-- Every `boxReduceCNF cs` belongs to $\mathbf{EL}$. -/
@[simp]
theorem isEpistemic_boxReduceCNF (cs : List (S5Clause P)) :
    (boxReduceCNF cs).IsEpistemic := by
  rw [boxReduceCNF, DELKhFormula.isEpistemic_listAnd]
  intro _ hmem
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hmem
  exact isEpistemic_reduceBoxDELKh c

private lemma sdelkh_listAnd_congr {α : Type*} (l : List α) {f g : α → DELKhFormula P}
    (h : ∀ x ∈ l, SDELKhProves ((f x).biimp (g x))) :
    SDELKhProves ((DELKhFormula.listAnd (l.map f)).biimp (.listAnd (l.map g))) := by
  induction l with
  | nil =>
    rw [List.map_nil, DELKhFormula.listAnd_nil]
    exact SDELKhProves.biimp_refl .top
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, DELKhFormula.listAnd_cons, DELKhFormula.listAnd_cons]
    exact SDELKhProves.and_congr (h a List.mem_cons_self)
      (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))

private lemma sdelkh_box_listAnd_biimp (l : List (DELKhFormula P)) :
    SDELKhProves ((DELKhFormula.box (.listAnd l)).biimp (.listAnd (l.map .box))) := by
  induction l with
  | nil =>
    rw [DELKhFormula.listAnd_nil, List.map_nil, DELKhFormula.listAnd_nil,
      ← DELKhFormula.ofIntFormula_top]
    exact sdelkh_inv .top
  | cons a l ih =>
    rw [DELKhFormula.listAnd_cons, List.map_cons, DELKhFormula.listAnd_cons]
    exact SDELKhProves.biimp_trans (SDELKhProves.box_and_biimp a (.listAnd l))
      (SDELKhProves.and_congr (SDELKhProves.biimp_refl (.box a)) ih)

/-- CNF translation equivalence: `⊢ modalToDELKh (cnfToModal cs) ↔ cnfToDELKh cs`. -/
theorem sdelkh_cnfToModal_biimp_cnfToDELKh (cs : List (S5Clause P)) :
    SDELKhProves ((modalToDELKh (cnfToModal cs)).biimp (cnfToDELKh cs)) := by
  rw [cnfToModal_def, cnfToDELKh, modalToDELKh_conjList, List.map_map]
  exact sdelkh_listAnd_congr cs fun c _ ↦ sdelkh_s5Clause_toModal_biimp c

/-- CNF box-elimination equivalence: `⊢ □(cnfToDELKh cs) ↔ boxReduceCNF cs`. -/
theorem sdelkh_box_cnfToDELKh_biimp (cs : List (S5Clause P)) :
    SDELKhProves ((DELKhFormula.box (cnfToDELKh cs)).biimp (boxReduceCNF cs)) := by
  rw [cnfToDELKh, boxReduceCNF]
  have h1 := sdelkh_box_listAnd_biimp (cs.map S5Clause.toDELKh)
  rw [List.map_map] at h1
  exact SDELKhProves.biimp_trans h1
    (sdelkh_listAnd_congr cs fun c _ ↦ sdelkh_box_s5Clause_toDELKh c)

/-- Eliminates all dynamic `□` modalities from any `Kh`-free formula, yielding an epistemic
($\mathbf{EL}$) formula. -/
def elimBox : DELKhFormula P → DELKhFormula P
  | .var p => .var p
  | .bot => .bot
  | .and φ ψ => (elimBox φ).and (elimBox ψ)
  | .or φ ψ => (elimBox φ).or (elimBox ψ)
  | .imp φ ψ => (elimBox φ).imp (elimBox ψ)
  | .k φ => .k (elimBox φ)
  | .kh _ => .bot
  | .box φ => boxReduceCNF (toS5CNF (elimBox φ).toModal)

/-- `elimBox φ` is always in the epistemic fragment $\mathbf{EL}$. -/
@[simp]
theorem isEpistemic_elimBox (φ : DELKhFormula P) : (elimBox φ).IsEpistemic := by
  induction φ with
  | var _ | bot | kh _ => trivial
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | k _ ih => exact ih
  | box φ _ => exact isEpistemic_boxReduceCNF _

/-- Every `Kh`-free formula is provably equivalent in $\mathsf{SDELKh}$ to `elimBox φ`. -/
theorem sdelkh_elimBox_biimp {φ : DELKhFormula P} (h : φ.IsKhFree) :
    SDELKhProves (φ.biimp (elimBox φ)) := by
  induction φ with
  | var p => exact SDELKhProves.biimp_refl (.var p)
  | bot => exact SDELKhProves.biimp_refl .bot
  | and _ _ ih₁ ih₂ => exact SDELKhProves.and_congr (ih₁ h.1) (ih₂ h.2)
  | or _ _ ih₁ ih₂ => exact SDELKhProves.or_congr (ih₁ h.1) (ih₂ h.2)
  | imp _ _ ih₁ ih₂ => exact SDELKhProves.imp_congr (ih₁ h.1) (ih₂ h.2)
  | k _ ih => exact SDELKhProves.k_congr (ih h)
  | kh _ => exact h.elim
  | box φ ih =>
    change SDELKhProves
      ((DELKhFormula.box φ).biimp (boxReduceCNF (toS5CNF (elimBox φ).toModal)))
    have hφψ := ih h
    have hψ_el : (elimBox φ).IsEpistemic := isEpistemic_elimBox φ
    have h1 := SDELKhProves.biimp_symm (sdelkh_toModal_toDELKh_biimp hψ_el)
    have hs5 := (s5Proves_biimp_toS5CNF (elimBox φ).toModal).toSDELKh
    have h2 := SDELKhProves.mp (SDELKhProves.biimp_mp
      (sdelkh_modalToDELKh_modalBiimp_biimp (elimBox φ).toModal
        (cnfToModal (toS5CNF (elimBox φ).toModal))))
      hs5
    have h3 := sdelkh_cnfToModal_biimp_cnfToDELKh (toS5CNF (elimBox φ).toModal)
    have hinner := SDELKhProves.biimp_trans hφψ
      (SDELKhProves.biimp_trans h1 (SDELKhProves.biimp_trans h2 h3))
    exact SDELKhProves.biimp_trans (SDELKhProves.box_congr hinner)
      (sdelkh_box_cnfToDELKh_biimp (toS5CNF (elimBox φ).toModal))

/-- **Lemma**: Every `Kh`-free formula is provably equivalent in
$\mathsf{SDELKh}$ to an epistemic ($\mathbf{EL}$) formula. -/
theorem sdelkh_exists_isEpistemic_biimp {φ : DELKhFormula P} (h : φ.IsKhFree) :
    ∃ ψ : DELKhFormula P, ψ.IsEpistemic ∧ SDELKhProves (φ.biimp ψ) :=
  ⟨elimBox φ, isEpistemic_elimBox φ, sdelkh_elimBox_biimp h⟩

/-- Full two-stage syntactic reduction of any `DELKhFormula P` to the epistemic fragment
$\mathbf{EL}$. -/
def toEL (φ : DELKhFormula P) : DELKhFormula P :=
  elimBox (elimKh φ)

/-- `toEL φ` always belongs to the epistemic fragment $\mathbf{EL}$. -/
@[simp]
theorem isEpistemic_toEL (φ : DELKhFormula P) : (toEL φ).IsEpistemic :=
  isEpistemic_elimBox (elimKh φ)

/-- Every `DELKhFormula P` is provably equivalent in $\mathsf{SDELKh}$ to `toEL φ`. -/
theorem sdelkh_biimp_toEL (φ : DELKhFormula P) :
    SDELKhProves (φ.biimp (toEL φ)) :=
  SDELKhProves.biimp_trans (sdelkh_biimp_elimKh φ) (sdelkh_elimBox_biimp (isKhFree_elimKh φ))

end ElimBox

/-! ### Expressivity, Completeness, Decidability, and $\mathsf{KhKP}$ -/

section ExpressivityCompletenessDecidability

variable {P : Type u} {W : Type w}

/-- Semantic equivalence of `φ` and `toEL φ` in every information model over any universe. -/
theorem toEL_satisfies_iff (M : InfoModel P W) {w : W} (hw : w ∈ M.worlds) (φ : DELKhFormula P) :
    (toEL φ).Satisfies M w ↔ φ.Satisfies M w := by
  have hv := (sdelkh_biimp_toEL φ).valid_univ W M w hw
  rw [DELKhFormula.satisfies_biimp] at hv
  exact hv.symm

/-- **Theorem (, Expressivity)**: Every `DELKhFormula P` is semantically equivalent
to an epistemic ($\mathbf{EL}$) formula over all information models. -/
theorem exists_isEpistemic_valid_biimp (φ : DELKhFormula P) :
    ∃ ψ : DELKhFormula P, ψ.IsEpistemic ∧ (φ.biimp ψ).Valid :=
  ⟨toEL φ, isEpistemic_toEL φ, (sdelkh_biimp_toEL φ).valid⟩

/-- **Corollary (L1455)**: For every `α : IntFormula P`, there exists an epistemic formula
`φ ∈ EL` matching `M, M.worlds ⊩ α ↔ M, w ⊨ Kh α ↔ M, w ⊨ φ` across all pointed models. -/
theorem exists_isEpistemic_equiv_supports (α : IntFormula P) :
    ∃ φ : DELKhFormula P, φ.IsEpistemic ∧
      ∀ (W : Type w) (M : InfoModel P W) (w : W), w ∈ M.worlds →
        (M.Supports M.worlds α ↔ (DELKhFormula.kh α).Satisfies M w) ∧
          ((DELKhFormula.kh α).Satisfies M w ↔ φ.Satisfies M w) :=
  ⟨toEL (.kh α), isEpistemic_toEL (.kh α), fun _ M w hw ↦
    ⟨(satisfies_kh_iff_supports_worlds M w α).symm, (toEL_satisfies_iff M hw (.kh α)).symm⟩⟩

private lemma sdelkhProves_isEpistemic_iff_s5Proves {ψ : DELKhFormula P} (hψ : ψ.IsEpistemic) :
    SDELKhProves ψ ↔ S5Proves ψ.toModal := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (s5Proves_iff_forall_validInInfoModel.{u, u} ψ.toModal).mpr fun W M u ↦ ?_
    exact (satisfies_toModal_iff M u.2 hψ).mpr (h.valid_univ W M u.1 u.2)
  · exact .mp (SDELKhProves.biimp_mp (sdelkh_toModal_toDELKh_biimp hψ)) h.toSDELKh

/-- **Theorem (Completeness, L1463)**: $\mathsf{SDELKh}$ is sound and complete over the class of all
information models: `SDELKhProves φ ↔ φ.Valid`. -/
theorem sdelkhProves_iff_valid (φ : DELKhFormula P) :
    SDELKhProves φ ↔ φ.Valid := by
  have hel := sdelkh_biimp_toEL φ
  have hiff : SDELKhProves φ ↔ SDELKhProves (toEL φ) :=
    ⟨fun h ↦ .mp (SDELKhProves.biimp_mp hel) h, fun h ↦ .mp (SDELKhProves.biimp_mpr hel) h⟩
  refine ⟨SDELKhProves.valid, fun hvalid ↦ ?_⟩
  rw [hiff, sdelkhProves_isEpistemic_iff_s5Proves (isEpistemic_toEL φ)]
  refine (s5Proves_iff_forall_validInInfoModel.{u, u} (toEL φ).toModal).mpr fun W M u ↦ ?_
  rw [satisfies_toModal_iff M u.2 (isEpistemic_toEL φ), toEL_satisfies_iff M u.2]
  exact DELKhFormula.valid_iff.mp hvalid W M u.1 u.2

/-- Universe-polymorphic completeness of $\mathsf{SDELKh}$ over models on any fixed universe
`Type w`. -/
theorem sdelkhProves_iff_valid_univ (φ : DELKhFormula P) :
    SDELKhProves φ ↔
      ∀ (W : Type w) (M : InfoModel P W) (w : W), w ∈ M.worlds → φ.Satisfies M w := by
  have hel := sdelkh_biimp_toEL φ
  have hiff : SDELKhProves φ ↔ SDELKhProves (toEL φ) :=
    ⟨fun h ↦ .mp (SDELKhProves.biimp_mp hel) h, fun h ↦ .mp (SDELKhProves.biimp_mpr hel) h⟩
  refine ⟨fun h W M w hw ↦ h.valid_univ W M w hw, fun hvalid ↦ ?_⟩
  rw [hiff, sdelkhProves_isEpistemic_iff_s5Proves (isEpistemic_toEL φ)]
  refine (s5Proves_iff_forall_validInInfoModel.{u, w} (toEL φ).toModal).mpr fun W M u ↦ ?_
  rw [satisfies_toModal_iff M u.2 (isEpistemic_toEL φ), toEL_satisfies_iff M u.2]
  exact hvalid W M u.1 u.2

/-- Computable validity decision procedure for `DELKhFormula P` via `(toEL φ).toModal`. -/
def sdelkhIsValidBool [DecidableEq P] (φ : DELKhFormula P) : Bool :=
  s5IsValidBool (toEL φ).toModal

/-- Correctness of `sdelkhIsValidBool`: `sdelkhIsValidBool φ = true ↔ SDELKhProves φ`. -/
theorem sdelkhIsValidBool_eq_true_iff [DecidableEq P] (φ : DELKhFormula P) :
    sdelkhIsValidBool φ = true ↔ SDELKhProves φ := by
  have hel := sdelkh_biimp_toEL φ
  have hiff : SDELKhProves φ ↔ SDELKhProves (toEL φ) :=
    ⟨fun h ↦ .mp (SDELKhProves.biimp_mp hel) h, fun h ↦ .mp (SDELKhProves.biimp_mpr hel) h⟩
  rw [sdelkhIsValidBool, s5IsValidBool_eq_true_iff,
    ← sdelkhProves_isEpistemic_iff_s5Proves (isEpistemic_toEL φ), ← hiff]

/-- **Corollary (Decidability, L1471)**: Computable decidability of provability in
$\mathsf{SDELKh}$. -/
instance instDecidablePredSDELKhProves [DecidableEq P] :
    DecidablePred (SDELKhProves (P := P)) :=
  fun φ ↦ decidable_of_iff (sdelkhIsValidBool φ = true) (sdelkhIsValidBool_eq_true_iff φ)

/-- Computable decidability of semantic validity `φ.Valid` in $\mathbf{DELKh}$. -/
@[instance_reducible]
def decidableDELKhValid [DecidableEq P] (φ : DELKhFormula P) : Decidable φ.Valid :=
  decidable_of_iff (SDELKhProves φ) (sdelkhProves_iff_valid φ)

/-- Syntactic $\mathbf{S5}$ realization equivalence inside $\mathsf{SDELKh}$:
`⊢ Kh α ↔ ⋁_{ρ ∈ R(α)} K ρ`. -/
theorem sdelkh_kh_biimp_listOr_k_dnfResolutions (α : IntFormula P) :
    SDELKhProves ((DELKhFormula.kh α).biimp
      (.listOr (α.dnfResolutions.map fun ρ ↦ .k (.ofIntFormula ρ)))) :=
  (sdelkhProves_iff_valid _).mpr (valid_kh_biimp_listOr_k_dnfResolutions α)

/-- **Syntactic provability of $\mathsf{KhKP}$ (L1575)**:
`⊢ Kh ((¬α → β ∨ γ) → (¬α → β) ∨ (¬α → γ))` in $\mathsf{SDELKh}$. -/
theorem sdelkh_khKP (α β γ : IntFormula P) :
    SDELKhProves (.kh ((α.neg.imp (β.or γ)).imp ((α.neg.imp β).or (α.neg.imp γ)))) :=
  (sdelkhProves_iff_valid _).mpr (valid_kh_kp α β γ)

end ExpressivityCompletenessDecidability

end Papers.arxiv_2203_12253
