module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Akbar Tabatabai, Rosalie
   Iemhoff, Raheleh Jalali, "Uniform Lyndon Interpolation for Basic Non-normal Modal and
   Conditional Logics", arXiv:2208.05202, https://arxiv.org/abs/2208.05202. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2208_05202.Completeness

/-!
# Negative Results on Interpolation (Section 5)

Failure of `HasCIP`, `HasLIP`, `HasUIP`, `HasULIP`, `HasSeqUIP`, and `HasSeqULIP` for `EC` and
`ECN`, for `CEC` and `CECN`, and of
`HasULIP`/`HasSeqULIP` for `CKCEM` and `CKCEMID`, proved under
standard Lean axioms.

## Main declarations

- `EC`/`ECN`: `modalHilbertProves_EC_cip_counterexample`,
  `modalHilbertProves_ECN_cip_counterexample`, `not_exists_interpolant_modal_EC`,
  `not_exists_interpolant_modal_ECN`, `not_has{CIP,LIP,UIP,ULIP}_modal_{EC,ECN}`,
  `not_hasSeq{UIP,ULIP}_{GEC,GECN}`.
- `CEC`/`CECN`: `hasCIP_EC_of_hasCIP_CEC`, `hasCIP_ECN_of_hasCIP_CECN`,
  `not_has{CIP,LIP,UIP,ULIP}_cond_{CEC,CECN}`.
- `CKCEM`/`CKCEMID`: `negConditional_of_hasULIP`, `not_condHilbertProves_CKCEM_negCond`,
  `not_condHilbertProves_CKCEMID_negCond`, `not_hasULIP_cond_{CKCEM,CKCEMID}`,
  `not_hasSeqULIP_{GCKCEM,GCKCEMID}`.

## Source correspondence

From `arXiv:2208.05202`
`Uniform_Lyndon_Interpolation_for_Basic_Non-normal_Modal_and_Conditional_Logics.tex`, Section 5:
- Lines 1391–1469: `EC` and `ECN` fail CIP/LIP/UIP/ULIP.
- Lines 1473–1494: `CEC` and `CECN` fail CIP/LIP/UIP/ULIP.
- Lines 1496–1534: `CKCEM` and `CKCEMID` fail ULIP.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2208_05202

/-! ### Modal Soundness and CNF Decomposition for `EC` / `ECN` -/

section ModalCounterexample

private lemma modalHilbertProves_evalProp_all_true {α : Type u} {L : ModalLogic}
    (vA : α → Bool) {φ : Form α .modal} (h : ModalHilbertProves L φ) :
    φ.evalProp vA (fun _ ↦ true) = true := by
  obtain ⟨d⟩ := h
  induction d with
  | taut h => exact h vA (fun _ ↦ true)
  | mp _ _ ih₁ ih₂ =>
    simp only [Form.evalProp_imp, ih₂, Bool.not_true, Bool.false_or] at ih₁; exact ih₁
  | ruleE _ _ | axM _ _ _ | axC _ _ _ | axN _ => simp

private lemma sequentProves_evalProp_all_true {α : Type u} {G : SequentSystem .modal}
    (vA : α → Bool) {S : Sequent α .modal} (h : SequentProves G S)
    (hAnt : ∀ φ ∈ S.antecedent, φ.evalProp vA (fun _ ↦ true) = true) :
    ∃ ψ ∈ S.succedent, ψ.evalProp vA (fun _ ↦ true) = true := by
  have hS := modalHilbertProves_evalProp_all_true vA (sequentProves_sound_modal h)
  rw [Sequent.toForm_def, Form.evalProp_imp, Form.evalProp_conjList, Form.evalProp_disjList,
    Bool.or_eq_true, Bool.not_eq_true'] at hS
  have hAll : (S.antecedent.toList.all fun φ ↦ φ.evalProp vA (fun _ ↦ true)) = true :=
    List.all_eq_true.mpr fun φ hφ ↦ hAnt φ (Multiset.mem_toList.mp hφ)
  simpa [hAll, List.any_eq_true, Multiset.mem_toList] using hS

private lemma bot_not_provable_right {α : Type u} {G : SequentSystem .modal} :
    ¬ SequentProves (α := α) G ⟨0, {.bot}⟩ := fun h ↦ by
  obtain ⟨ψ, hψ, hψt⟩ := sequentProves_evalProp_all_true (fun _ ↦ false) h
    fun _ hx ↦ False.elim (Multiset.notMem_zero _ hx)
  rw [Multiset.mem_singleton.mp hψ] at hψt; simp at hψt

private inductive ModalLit (α : Type u) : Type u
  | atomPos (a : α) : ModalLit α | atomNeg (a : α) : ModalLit α
  | boxPos (φ : Form α .modal) : ModalLit α | boxNeg (φ : Form α .modal) : ModalLit α

private def ModalLit.toForm {α : Type u} : ModalLit α → Form α .modal
  | .atomPos a => .atom a | .atomNeg a => (Form.atom a).neg
  | .boxPos φ => φ.box | .boxNeg φ => φ.box.neg

private def clauseToForm {α : Type u} (c : List (ModalLit α)) : Form α .modal :=
  Form.disjList (c.map ModalLit.toForm)
private def cnfToForm {α : Type u} (C : List (List (ModalLit α))) : Form α .modal :=
  Form.conjList (C.map clauseToForm)
private def disjClauses {α : Type u} (C₁ C₂ : List (List (ModalLit α))) :
    List (List (ModalLit α)) :=
  C₁.flatMap fun c₁ ↦ C₂.map fun c₂ ↦ c₁ ++ c₂

private def cnfPair {α : Type u} :
    Form α .modal → List (List (ModalLit α)) × List (List (ModalLit α))
  | .atom a => ([[.atomPos a]], [[.atomNeg a]])
  | .bot => ([[]], [])
  | .and φ ψ => ((cnfPair φ).1 ++ (cnfPair ψ).1, disjClauses (cnfPair φ).2 (cnfPair ψ).2)
  | .or φ ψ => (disjClauses (cnfPair φ).1 (cnfPair ψ).1, (cnfPair φ).2 ++ (cnfPair ψ).2)
  | .imp φ ψ => (disjClauses (cnfPair φ).2 (cnfPair ψ).1, (cnfPair φ).1 ++ (cnfPair ψ).2)
  | .box φ => ([[.boxPos φ]], [[.boxNeg φ]])

@[simp] private lemma evalProp_clauseToForm_eq_true {α : Type u} (vA : α → Bool)
    (vN : Form α .modal → Bool) (c : List (ModalLit α)) :
    (clauseToForm c).evalProp vA vN = true ↔ ∃ l ∈ c, l.toForm.evalProp vA vN = true := by
  simp [clauseToForm]
private lemma evalProp_clauseToForm_append {α : Type u} (vA : α → Bool)
    (vN : Form α .modal → Bool) (c₁ c₂ : List (ModalLit α)) :
    (clauseToForm (c₁ ++ c₂)).evalProp vA vN =
      ((clauseToForm c₁).evalProp vA vN || (clauseToForm c₂).evalProp vA vN) := by
  simp [clauseToForm]
@[simp] private lemma evalProp_cnfToForm_eq_true {α : Type u} (vA : α → Bool)
    (vN : Form α .modal → Bool) (C : List (List (ModalLit α))) :
    (cnfToForm C).evalProp vA vN = true ↔ ∀ c ∈ C, (clauseToForm c).evalProp vA vN = true := by
  simp [cnfToForm]
private lemma evalProp_cnfToForm_append {α : Type u} (vA : α → Bool)
    (vN : Form α .modal → Bool) (C₁ C₂ : List (List (ModalLit α))) :
    (cnfToForm (C₁ ++ C₂)).evalProp vA vN =
      ((cnfToForm C₁).evalProp vA vN && (cnfToForm C₂).evalProp vA vN) := by
  simp [cnfToForm]

private lemma evalProp_cnfToForm_disjClauses {α : Type u} (vA : α → Bool)
    (vN : Form α .modal → Bool) (C₁ C₂ : List (List (ModalLit α))) :
    (cnfToForm (disjClauses C₁ C₂)).evalProp vA vN =
      ((cnfToForm C₁).evalProp vA vN || (cnfToForm C₂).evalProp vA vN) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, evalProp_cnfToForm_eq_true, disjClauses, List.mem_flatMap,
    List.mem_map]
  refine ⟨fun h ↦ Classical.or_iff_not_imp_left.mpr fun h₁ c₂ hc₂ ↦ ?_, ?_⟩
  · push Not at h₁; obtain ⟨c₁, hc₁, hc₁f⟩ := h₁
    have ht := h (c₁ ++ c₂) ⟨c₁, hc₁, c₂, hc₂, rfl⟩
    rw [evalProp_clauseToForm_append, Bool.or_eq_true] at ht; exact ht.resolve_left hc₁f
  · rintro (h₁ | h₂) c ⟨c₁, hc₁, c₂, hc₂, rfl⟩
    · rw [evalProp_clauseToForm_append, h₁ c₁ hc₁, Bool.true_or]
    · rw [evalProp_clauseToForm_append, h₂ c₂ hc₂, Bool.or_true]

private lemma evalProp_cnfPair {α : Type u} (vA : α → Bool) (vN : Form α .modal → Bool)
    (φ : Form α .modal) :
    (cnfToForm (cnfPair φ).1).evalProp vA vN = φ.evalProp vA vN ∧
      (cnfToForm (cnfPair φ).2).evalProp vA vN = !(φ.evalProp vA vN) := by
  induction φ using Form.modalRec with
  | atom _ | box _ => simp [cnfPair, cnfToForm, clauseToForm, ModalLit.toForm]
  | bot => simp [cnfPair, cnfToForm, clauseToForm]
  | and _ _ ih₁ ih₂ =>
    simp [cnfPair, evalProp_cnfToForm_append, evalProp_cnfToForm_disjClauses, ih₁.1, ih₁.2,
      ih₂.1, ih₂.2, Bool.not_and]
  | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp [cnfPair, evalProp_cnfToForm_append, evalProp_cnfToForm_disjClauses, ih₁.1, ih₁.2,
      ih₂.1, ih₂.2, Bool.not_or]

private lemma isTautology_imp_cnf {α : Type u} (φ : Form α .modal) :
    (φ.imp (cnfToForm (cnfPair φ).1)).IsTautology := fun vA vN ↦ by
  simp [(evalProp_cnfPair vA vN φ).1]
private lemma isTautology_cnf_imp {α : Type u} (φ : Form α .modal) :
    ((cnfToForm (cnfPair φ).1).imp φ).IsTautology := fun vA vN ↦ by
  simp [(evalProp_cnfPair vA vN φ).1]

private lemma vars_disjClauses {α : Type u} {C₁ C₂ : List (List (ModalLit α))} {S₁ S₂ : Set α}
    (h₁ : ∀ c ∈ C₁, ∀ l ∈ c, l.toForm.vars ⊆ S₁)
    (h₂ : ∀ c ∈ C₂, ∀ l ∈ c, l.toForm.vars ⊆ S₂) :
    ∀ c ∈ disjClauses C₁ C₂, ∀ l ∈ c, l.toForm.vars ⊆ S₁ ∪ S₂ := by
  rintro c hc l hl
  simp only [disjClauses, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := hc
  exact (List.mem_append.mp hl).elim
    (fun h ↦ (h₁ c₁ hc₁ l h).trans Set.subset_union_left)
    (fun h ↦ (h₂ c₂ hc₂ l h).trans Set.subset_union_right)

private lemma vars_appendClauses {α : Type u} {C₁ C₂ : List (List (ModalLit α))} {S₁ S₂ : Set α}
    (h₁ : ∀ c ∈ C₁, ∀ l ∈ c, l.toForm.vars ⊆ S₁)
    (h₂ : ∀ c ∈ C₂, ∀ l ∈ c, l.toForm.vars ⊆ S₂) :
    ∀ c ∈ C₁ ++ C₂, ∀ l ∈ c, l.toForm.vars ⊆ S₁ ∪ S₂ := fun c hc l hl ↦
  (List.mem_append.mp hc).elim (fun h ↦ (h₁ c h l hl).trans Set.subset_union_left)
    (fun h ↦ (h₂ c h l hl).trans Set.subset_union_right)

private lemma cnfPair_vars_subset {α : Type u} (φ : Form α .modal) :
    (∀ c ∈ (cnfPair φ).1, ∀ l ∈ c, l.toForm.vars ⊆ φ.vars) ∧
      (∀ c ∈ (cnfPair φ).2, ∀ l ∈ c, l.toForm.vars ⊆ φ.vars) := by
  induction φ using Form.modalRec with
  | atom _ | box _ =>
    simp only [cnfPair]; constructor <;> intro c hc l hl <;>
      (rcases List.mem_singleton.mp hc with rfl; rcases List.mem_singleton.mp hl with rfl;
        simp [ModalLit.toForm])
  | bot =>
    simp only [cnfPair]; constructor <;> intro c hc l hl
    · rcases List.mem_singleton.mp hc with rfl; exact False.elim (List.not_mem_nil hl)
    · exact False.elim (List.not_mem_nil hc)
  | and _ _ ih₁ ih₂ =>
    simp only [cnfPair, Form.vars_and]
    exact ⟨vars_appendClauses ih₁.1 ih₂.1, vars_disjClauses ih₁.2 ih₂.2⟩
  | or _ _ ih₁ ih₂ =>
    simp only [cnfPair, Form.vars_or]
    exact ⟨vars_disjClauses ih₁.1 ih₂.1, vars_appendClauses ih₁.2 ih₂.2⟩
  | imp _ _ ih₁ ih₂ =>
    simp only [cnfPair, Form.vars_imp]
    exact ⟨vars_disjClauses ih₁.2 ih₂.1, vars_appendClauses ih₁.1 ih₂.2⟩

private noncomputable def filterClause {α : Type u} (G : SequentSystem .modal)
    (c : List (ModalLit α)) : List (ModalLit α) := by
  classical exact c.filter fun l ↦ !(decide (SequentProves G ⟨{l.toForm}, 0⟩))
private lemma mem_filterClause {α : Type u} {G : SequentSystem .modal}
    {c : List (ModalLit α)} {l : ModalLit α} :
    l ∈ filterClause G c ↔ l ∈ c ∧ ¬ SequentProves G ⟨{l.toForm}, 0⟩ := by
  classical simp [filterClause]

private noncomputable def cleanCNF {α : Type u} (G : SequentSystem .modal)
    (C : List (List (ModalLit α))) : List (List (ModalLit α)) := by
  classical exact (C.map (filterClause G)).filter fun c ↦
    !(decide (SequentProves G ⟨0, {clauseToForm c}⟩))
private lemma mem_cleanCNF {α : Type u} {G : SequentSystem .modal}
    {C : List (List (ModalLit α))} {c' : List (ModalLit α)} :
    c' ∈ cleanCNF G C ↔
      (∃ c ∈ C, c' = filterClause G c) ∧ ¬ SequentProves G ⟨0, {clauseToForm c'}⟩ := by
  classical
  simp only [cleanCNF, List.mem_filter, List.mem_map, Bool.not_eq_true', decide_eq_false_iff_not]
  exact ⟨fun ⟨⟨c, hc, hce⟩, hn⟩ ↦ ⟨⟨c, hc, hce.symm⟩, hn⟩,
    fun ⟨⟨c, hc, hce⟩, hn⟩ ↦ ⟨⟨c, hc, hce.symm⟩, hn⟩⟩

private lemma clauseToForm_imp_filterClause {α : Type u} (G : SequentSystem .modal)
    (c : List (ModalLit α)) :
    SequentProves G ⟨{clauseToForm c}, {clauseToForm (filterClause G c)}⟩ := by
  classical
  refine SequentProves.disjList_left fun φ hφ ↦ ?_
  rw [List.mem_map] at hφ; obtain ⟨l, hl, rfl⟩ := hφ
  by_cases hprov : SequentProves G ⟨{l.toForm}, 0⟩
  · exact SequentProves.weaken_cons_right (clauseToForm (filterClause G c)) hprov
  · exact SequentProves.disjList_right_of_mem
      (List.mem_map_of_mem (mem_filterClause.mpr ⟨hl, hprov⟩)) (SequentProves.id_singleton _)

private lemma cleanCNF_imp_cnf {α : Type u} (G : SequentSystem .modal)
    (C : List (List (ModalLit α))) :
    SequentProves G ⟨{cnfToForm (cleanCNF G C)}, {cnfToForm C}⟩ := by
  classical
  refine SequentProves.conjList_right fun χ hχ ↦ ?_
  rw [List.mem_map] at hχ; obtain ⟨c, hc, rfl⟩ := hχ
  have hSub : SequentProves G ⟨{clauseToForm (filterClause G c)}, {clauseToForm c}⟩ := by
    refine SequentProves.disjList_left fun φ hφ ↦ ?_
    rw [List.mem_map] at hφ; obtain ⟨l, hl, rfl⟩ := hφ
    exact SequentProves.disjList_right_of_mem
      (List.mem_map_of_mem (mem_filterClause.mp hl).1) (SequentProves.id_singleton _)
  by_cases hprov : SequentProves G ⟨0, {clauseToForm (filterClause G c)}⟩
  · exact SequentProves.cut_single
      (SequentProves.weaken_cons_left (cnfToForm (cleanCNF G C)) hprov) hSub
  · have hmem : clauseToForm (filterClause G c) ∈ (cleanCNF G C).map clauseToForm :=
      List.mem_map_of_mem (mem_cleanCNF.mpr ⟨⟨c, hc, rfl⟩, hprov⟩)
    exact SequentProves.cut_singleton (SequentProves.inv_impR
      (sequentProves_of_isTautology (Form.IsTautology.conjList_mem_imp hmem))) hSub

private lemma cleanCNF_not_atom_pair {α : Type u} {G : SequentSystem .modal}
    {C : List (List (ModalLit α))} {c' : List (ModalLit α)} (hc' : c' ∈ cleanCNF G C)
    (a : α) : ¬ (ModalLit.atomPos a ∈ c' ∧ ModalLit.atomNeg a ∈ c') := by
  intro ⟨hpos, hneg⟩; apply (mem_cleanCNF.mp hc').2
  refine sequentProves_of_isTautology fun vA _ ↦ ?_; rw [evalProp_clauseToForm_eq_true]
  cases ha : vA a
  · exact ⟨.atomNeg a, hneg, by simp [ModalLit.toForm, ha]⟩
  · exact ⟨.atomPos a, hpos, by simp [ModalLit.toForm, ha]⟩

private def antAtoms {α : Type u} : List (ModalLit α) → List (Form α .modal)
  | [] => [] | .atomNeg a :: tl => .atom a :: antAtoms tl | _ :: tl => antAtoms tl
private def sucAtoms {α : Type u} : List (ModalLit α) → List (Form α .modal)
  | [] => [] | .atomPos a :: tl => .atom a :: sucAtoms tl | _ :: tl => sucAtoms tl
private def antBoxes {α : Type u} : List (ModalLit α) → List (Form α .modal)
  | [] => [] | .boxNeg φ :: tl => φ :: antBoxes tl | _ :: tl => antBoxes tl
private def sucBoxes {α : Type u} : List (ModalLit α) → List (Form α .modal)
  | [] => [] | .boxPos φ :: tl => φ :: sucBoxes tl | _ :: tl => sucBoxes tl

private lemma antAtoms_is_atom {α : Type u} {l : List (ModalLit α)} {χ : Form α .modal}
    (h : χ ∈ antAtoms l) : ∃ a, χ = .atom a := by
  induction l with | nil => simp [antAtoms] at h | cons x _ ih =>
    cases x <;> first | exact ih h | exact (List.mem_cons.mp h).elim (fun e ↦ ⟨_, e⟩) ih
private lemma sucAtoms_is_atom {α : Type u} {l : List (ModalLit α)} {χ : Form α .modal}
    (h : χ ∈ sucAtoms l) : ∃ a, χ = .atom a := by
  induction l with | nil => simp [sucAtoms] at h | cons x _ ih =>
    cases x <;> first | exact ih h | exact (List.mem_cons.mp h).elim (fun e ↦ ⟨_, e⟩) ih
private lemma atom_mem_antAtoms_iff {α : Type u} {l : List (ModalLit α)} {a : α} :
    Form.atom a ∈ antAtoms l ↔ ModalLit.atomNeg a ∈ l := by
  induction l with | nil => simp [antAtoms] | cons x _ ih => cases x <;> simp [antAtoms, ih]
private lemma atom_mem_sucAtoms_iff {α : Type u} {l : List (ModalLit α)} {a : α} :
    Form.atom a ∈ sucAtoms l ↔ ModalLit.atomPos a ∈ l := by
  induction l with | nil => simp [sucAtoms] | cons x _ ih => cases x <;> simp [sucAtoms, ih]
private lemma mem_antBoxes_iff {α : Type u} {l : List (ModalLit α)} {φ : Form α .modal} :
    φ ∈ antBoxes l ↔ ModalLit.boxNeg φ ∈ l := by
  induction l with | nil => simp [antBoxes] | cons x _ ih => cases x <;> simp [antBoxes, ih]
private lemma mem_sucBoxes_iff {α : Type u} {l : List (ModalLit α)} {φ : Form α .modal} :
    φ ∈ sucBoxes l ↔ ModalLit.boxPos φ ∈ l := by
  induction l with | nil => simp [sucBoxes] | cons x _ ih => cases x <;> simp [sucBoxes, ih]

private lemma unwrapClause {α : Type u} {G : SequentSystem .modal}
    (l : List (ModalLit α)) : ∀ (Γ Δ : Multiset (Form α .modal)),
    SequentProves G ⟨Γ, clauseToForm l ::ₘ Δ⟩ →
    SequentProves G
      ⟨Multiset.ofList (antAtoms l) + Multiset.ofList ((antBoxes l).map Form.box) + Γ,
       Multiset.ofList (sucAtoms l) + Multiset.ofList ((sucBoxes l).map Form.box) + Δ⟩ := by
  induction l with
  | nil =>
    intro Γ Δ h
    simpa [antAtoms, antBoxes, sucAtoms, sucBoxes, clauseToForm] using SequentProves.bot_elim h
  | cons x tl ih =>
    intro Γ Δ h
    have h1 : SequentProves G ⟨Γ, x.toForm ::ₘ clauseToForm tl ::ₘ Δ⟩ := by
      simpa [clauseToForm] using SequentProves.inv_orR h
    cases x with
    | atomPos a | boxPos a =>
      simpa only [antAtoms, sucAtoms, antBoxes, sucBoxes, List.map_cons, ← Multiset.cons_coe,
        Multiset.cons_add, Multiset.add_cons, add_assoc] using
        ih Γ (_ ::ₘ Δ) (Multiset.cons_swap _ _ Δ ▸ h1)
    | atomNeg a | boxNeg a =>
      have h2 := SequentProves.inv_impR (by simpa only [ModalLit.toForm, Form.neg_def] using h1)
      simpa only [antAtoms, sucAtoms, antBoxes, sucBoxes, List.map_cons, ← Multiset.cons_coe,
        Multiset.cons_add, Multiset.add_cons, add_assoc] using
        ih (_ ::ₘ Γ) Δ (SequentProves.bot_elim h2)

private lemma unwrapNegBoxList {α : Type u} {G : SequentSystem .modal} :
    ∀ (l : List (Form α .modal)) (Γ Δ : Multiset (Form α .modal)),
      SequentProves G ⟨Form.conjList (l.map fun d ↦ d.box.neg) ::ₘ Γ, Δ⟩ →
      SequentProves G ⟨Γ, Multiset.ofList (l.map Form.box) + Δ⟩
  | [], Γ, Δ, h => by
    rw [List.map_nil, Form.conjList_nil] at h
    simpa using SequentProves.cut_left_single (SequentProves.top_right 0 0) h
  | d :: tl, Γ, Δ, h => by
    rw [List.map_cons, Form.conjList_cons] at h
    have h1 := SequentProves.inv_andL h; rw [Form.neg_def] at h1
    have h3 := unwrapNegBoxList tl Γ (d.box ::ₘ Δ) (SequentProves.inv_impL_left h1)
    rw [List.map_cons, ← Multiset.cons_coe, Multiset.cons_add]; simpa [Multiset.add_cons] using h3

private lemma hasRuleEC_eq {G : SequentSystem .modal} (h : G.hasRuleEC = true) :
    G = .GEC ∨ G = .GECN := by
  cases G with
  | GEC => exact Or.inl rfl | GECN => exact Or.inr rfl
  | _ => exact False.elim (Bool.false_ne_true h)

private lemma list_box_sub_singleton_box_and_atoms {α : Type u}
    {P Γ₀ : Multiset (Form α .modal)} (hP : ∀ χ ∈ P, ∃ a, χ = Form.atom a)
    {φ : Form α .modal} {l : List (Form α .modal)} (hl : l ≠ [])
    (hEq : Γ₀ + Multiset.ofList (l.map Form.box) = φ.box ::ₘ P) : l = [φ] := by
  rcases l with _ | ⟨x, tl⟩
  · exact False.elim (hl rfl)
  · rcases Multiset.mem_cons.mp (hEq ▸ Multiset.mem_add.mpr (Or.inr
        (Multiset.mem_coe.mpr (List.mem_map_of_mem List.mem_cons_self)))) with hx_eq | hx_P
    · obtain rfl : x = φ := Form.box.inj hx_eq
      have hRest : Γ₀ + Multiset.ofList (tl.map Form.box) = P := (Multiset.cons_inj_right x.box).mp
        (by rw [← Multiset.add_cons]; simpa [Multiset.cons_coe] using hEq)
      rcases tl with _ | ⟨y, _⟩
      · rfl
      · obtain ⟨_, ha⟩ := hP y.box (hRest ▸ Multiset.mem_add.mpr (Or.inr
          (Multiset.mem_coe.mpr (List.mem_map_of_mem List.mem_cons_self)))); cases ha
    · obtain ⟨_, ha⟩ := hP x.box hx_P; cases ha

private lemma ec_deriv_to_hilbert_iff {α : Type u} {G : SequentSystem .modal}
    {φ ψ : Form α .modal} (h1 : SequentProves G ⟨{φ}, {ψ}⟩) :
    ModalHilbertProves G.toModalLogic (φ.imp ψ) :=
  (isLogic_modalHilbertSet G.toModalLogic).mp (sequentProves_sound_modal h1)
    ((isLogic_modalHilbertSet G.toModalLogic).iff_left
      ((isLogic_modalHilbertSet G.toModalLogic).taut
        (Sequent.isTautology_toForm_singleton_left_imp φ ψ)))

private lemma substOne_imp_of_varFree {α : Type u} {L : ModalLogic} {x : α}
    {φ ψ : Form α .modal} (hψ : ψ.VarFree x)
    (h1 : ModalHilbertProves L (φ.imp ψ)) (h2 : ModalHilbertProves L (ψ.imp φ))
    (ξ₁ ξ₂ : Form α .modal) :
    ModalHilbertProves L ((φ.substOne x ξ₁).imp (φ.substOne x ξ₂)) := by
  have hLog := isLogic_modalHilbertSet (α := α) L
  have hs1 := (mem_modalHilbertSet_iff L _).mp
    (hLog.substOne ((mem_modalHilbertSet_iff L _).mpr h1) x ξ₁)
  have hs2 := (mem_modalHilbertSet_iff L _).mp
    (hLog.substOne ((mem_modalHilbertSet_iff L _).mpr h2) x ξ₂)
  rw [Form.substOne_imp, Form.substOne_of_varFree hψ] at hs1 hs2
  exact hLog.imp_trans hs1 hs2

private lemma ec_box_equiv_absurd {α : Type u} {G : SequentSystem .modal} {x : α}
    {φ ψ : Form α .modal} (hψ : ψ.VarFree x) (vA : α → Bool)
    (h1 : SequentProves G ⟨{φ}, {ψ}⟩) (h2 : SequentProves G ⟨{ψ}, {φ}⟩)
    (ξ₁ ξ₂ : Form α .modal)
    (hFalse : ((φ.substOne x ξ₁).imp (φ.substOne x ξ₂)).evalProp vA (fun _ ↦ true) = false) :
    False := by
  have hev := modalHilbertProves_evalProp_all_true vA
    (substOne_imp_of_varFree hψ (ec_deriv_to_hilbert_iff h1) (ec_deriv_to_hilbert_iff h2) ξ₁ ξ₂)
  rw [hFalse] at hev; cases hev

private lemma sequentProves_atom_box_elim {α : Type u} {G : SequentSystem .modal}
    (hEC : G.hasRuleEC = true) {Γ Δ : Multiset (Form α .modal)}
    (hΓ : ∀ χ ∈ Γ, (∃ a, χ = .atom a) ∨ (∃ φ : Form α .modal, χ = φ.box))
    (hΔ : ∀ χ ∈ Δ, (∃ a, χ = .atom a) ∨ (∃ φ : Form α .modal, χ = φ.box))
    (h : SequentProves G ⟨Γ, Δ⟩) :
    (∃ a, Form.atom a ∈ Γ ∧ Form.atom a ∈ Δ) ∨
    (∃ ψ, ψ.box ∈ Δ ∧ G.hasRuleNW = true ∧ SequentProves G ⟨0, {ψ}⟩) ∨
    (∃ l ψ Γ₀, l ≠ [] ∧ Γ = Γ₀ + Multiset.ofList (l.map Form.box) ∧ ψ.box ∈ Δ ∧
      SequentProves G ⟨Multiset.ofList l, {ψ}⟩ ∧ ∀ φ ∈ l, SequentProves G ⟨{ψ}, {φ}⟩) := by
  obtain ⟨d⟩ := h; generalize hS : (⟨Γ, Δ⟩ : Sequent α .modal) = S at d
  cases d with
  | ax a _ _ =>
    obtain ⟨hA, hB⟩ := Sequent.mk.inj hS
    exact Or.inl ⟨a, hA ▸ Multiset.mem_cons_self _ _, hB ▸ Multiset.mem_cons_self _ _⟩
  | botL _ _ | andL _ _ _ _ _ | orL _ _ _ _ _ _ | impL _ _ _ _ _ _ =>
    obtain ⟨hA, _⟩ := Sequent.mk.inj hS
    rcases hΓ _ (hA ▸ Multiset.mem_cons_self _ _) with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | andR _ _ _ _ _ _ | orR _ _ _ _ _ | impR _ _ _ _ _ =>
    obtain ⟨_, hB⟩ := Sequent.mk.inj hS
    rcases hΔ _ (hB ▸ Multiset.mem_cons_self _ _) with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | weakL hR _ _ _ _ | weakR hR _ _ _ _ | ruleE hR _ _ _ _ | ruleM hR _ _ _
  | ruleN hR _ _ | ruleMC hR _ _ _ _ =>
    rcases hasRuleEC_eq hEC with rfl | rfl <;> exact False.elim (Bool.false_ne_true hR)
  | ruleNW hNW ψ _ _ d₁ =>
    obtain ⟨_, hB⟩ := Sequent.mk.inj hS
    exact Or.inr (Or.inl ⟨ψ, hB ▸ Multiset.mem_cons_self _ _, hNW, ⟨d₁⟩⟩)
  | ruleEC _ l hl ψ Γ₀ _ d₁ ds =>
    obtain ⟨hA, hB⟩ := Sequent.mk.inj hS
    exact Or.inr (Or.inr ⟨l, ψ, Γ₀, hl, hA, hB ▸ Multiset.mem_cons_self _ _,
      ⟨d₁⟩, fun φ hφ ↦ ⟨ds φ hφ⟩⟩)

private lemma antBoxes_nonempty_of_cleanCNF {α : Type u} {G : SequentSystem .modal}
    (hEC : G.hasRuleEC = true) {q r : α} (hqr : q ≠ r) {θ : Form α .modal}
    (hθ_vars : θ.vars ⊆ {q})
    (h1 : SequentProves G ⟨{((Form.atom q).neg.and (.atom r)).box}, {θ}⟩)
    {c' : List (ModalLit α)} (hc' : c' ∈ cleanCNF G (cnfPair θ).1) :
    antBoxes c' ≠ [] := by
  intro hEmpty
  obtain ⟨⟨c, hc, hce⟩, hNotProv⟩ := mem_cleanCNF.mp hc'
  have hphi_c' := SequentProves.cut_singleton (SequentProves.cut_singleton
    (SequentProves.cut_singleton h1 (SequentProves.inv_impR
      (sequentProves_of_isTautology (isTautology_imp_cnf θ))))
    (SequentProves.inv_impR (sequentProves_of_isTautology
      (Form.IsTautology.conjList_mem_imp (List.mem_map_of_mem hc)))))
    (hce ▸ clauseToForm_imp_filterClause G c)
  have hSeq := unwrapClause c' {((Form.atom q).neg.and (.atom r)).box} 0 hphi_c'
  rw [hEmpty] at hSeq; simp only [List.map_nil, Multiset.coe_nil, add_zero] at hSeq
  have hΓ : ∀ χ ∈ Multiset.ofList (antAtoms c') + {((Form.atom q).neg.and (.atom r)).box},
      (∃ a, χ = .atom a) ∨ (∃ φ : Form α .modal, χ = φ.box) := fun _ hχ ↦
    (Multiset.mem_add.mp hχ).elim (fun h ↦ Or.inl (antAtoms_is_atom (Multiset.mem_coe.mp h)))
      (fun h ↦ by rw [Multiset.mem_singleton] at h; exact Or.inr ⟨_, h⟩)
  have hΔ : ∀ χ ∈ Multiset.ofList (sucAtoms c') + Multiset.ofList ((sucBoxes c').map Form.box),
      (∃ a, χ = .atom a) ∨ (∃ φ : Form α .modal, χ = φ.box) := fun _ hχ ↦
    (Multiset.mem_add.mp hχ).elim (fun h ↦ Or.inl (sucAtoms_is_atom (Multiset.mem_coe.mp h)))
      (fun h ↦ by
        rw [Multiset.mem_coe, List.mem_map] at h; obtain ⟨φ, _, rfl⟩ := h; exact Or.inr ⟨φ, rfl⟩)
  rcases sequentProves_atom_box_elim hEC hΓ hΔ hSeq with
    ⟨a, ha, hs⟩ | ⟨ψ, hψ, hNW, hnw⟩ | ⟨l, ψ, _, hl, hAntEq, hψ, hp1, hp2⟩
  · rcases Multiset.mem_add.mp ha with ha₁ | ha₂
    · rcases Multiset.mem_add.mp hs with hs₁ | hs₂
      · exact cleanCNF_not_atom_pair hc' a ⟨atom_mem_sucAtoms_iff.mp (Multiset.mem_coe.mp hs₁),
          atom_mem_antAtoms_iff.mp (Multiset.mem_coe.mp ha₁)⟩
      · rw [Multiset.mem_coe, List.mem_map] at hs₂; obtain ⟨_, _, h⟩ := hs₂; cases h
    · rw [Multiset.mem_singleton] at ha₂; cases ha₂
  · rcases Multiset.mem_add.mp hψ with h₁ | h₂
    · obtain ⟨_, h⟩ := sucAtoms_is_atom (Multiset.mem_coe.mp h₁); cases h
    · rw [Multiset.mem_coe, List.mem_map] at h₂; obtain ⟨ψ', hψ', hbox⟩ := h₂
      cases Form.box.inj hbox
      exact hNotProv (SequentProves.disjList_right_of_mem
        (List.mem_map_of_mem (mem_sucBoxes_iff.mp hψ')) (SequentProves.ruleNW hNW 0 0 hnw))
  · rw [add_comm, Multiset.singleton_add] at hAntEq
    obtain rfl : l = [(Form.atom q).neg.and (.atom r)] :=
      list_box_sub_singleton_box_and_atoms (fun _ hx ↦ antAtoms_is_atom (Multiset.mem_coe.mp hx))
        hl hAntEq.symm
    have hψ_suc : ModalLit.boxPos ψ ∈ c' := by
      rcases Multiset.mem_add.mp hψ with h₁ | h₂
      · obtain ⟨_, h⟩ := sucAtoms_is_atom (Multiset.mem_coe.mp h₁); cases h
      · rw [Multiset.mem_coe, List.mem_map] at h₂
        obtain ⟨ψ', hψ', hbox⟩ := h₂; cases Form.box.inj hbox; exact mem_sucBoxes_iff.mp hψ'
    have hψ_free : ψ.VarFree r := fun hr ↦ by
      rw [hce] at hψ_suc
      exact hqr (Set.mem_singleton_iff.mp (hθ_vars ((cnfPair_vars_subset θ).1 c hc (.boxPos ψ)
        (mem_filterClause.mp hψ_suc).1 hr))).symm
    exact ec_box_equiv_absurd hψ_free (fun _ ↦ false) hp1 (hp2 _ List.mem_cons_self)
      (Form.atom q).neg .bot (by simp [hqr])

end ModalCounterexample

/-! ### Failure of CIP, LIP, UIP, and ULIP in `EC` and `ECN` -/

section ModalNegativeResults

private lemma ec_counterexample_sequent {α : Type u} {G : SequentSystem .modal}
    (hEC : G.hasRuleEC = true) (p q r : α) :
    SequentProves G ⟨0,
      {(((Form.atom q).neg.and (.atom r)).box).imp
        (((Form.atom p).and (.atom q)).box.imp (Form.bot : Form α .modal).box)}⟩ := by
  have h1 : SequentProves G ⟨((Form.atom p).and (.atom q)) ::ₘ
      ((Form.atom q).neg.and (.atom r)) ::ₘ 0, {(.bot : Form α .modal)}⟩ := by
    apply SequentProves.andL
    rw [Multiset.cons_swap (Form.atom q), Multiset.cons_swap (Form.atom p)]
    apply SequentProves.andL; rw [Form.neg_def]
    refine SequentProves.impL ?_ (SequentProves.botL _ _)
    rw [Multiset.cons_swap (Form.atom p), Multiset.cons_swap (Form.atom r)]
    exact SequentProves.ax q _ _
  have hbox := SequentProves.ruleEC hEC
    [(Form.atom p).and (.atom q), (Form.atom q).neg.and (.atom r)] (List.cons_ne_nil _ _) 0 0 h1
    fun χ _ ↦ SequentProves.botL 0 {χ}
  change SequentProves G ⟨((Form.atom p).and (.atom q)).box ::ₘ
    ((Form.atom q).neg.and (.atom r)).box ::ₘ 0, {(.bot : Form α .modal).box}⟩ at hbox
  exact SequentProves.impR (SequentProves.impR hbox)

/-- $\Box(\neg q \land r) \to (\Box(p \land q) \to \Box\bot)$ is provable in `EC`. -/
theorem modalHilbertProves_EC_cip_counterexample {α : Type u} (p q r : α) :
    ModalHilbertProves .EC ((((Form.atom q).neg.and (.atom r)).box).imp
      (((Form.atom p).and (.atom q)).box.imp (Form.bot : Form α .modal).box)) :=
  sequentProves_singleton_iff_modalHilbertProves.mp
    (ec_counterexample_sequent (G := .GEC) rfl p q r)

/-- $\Box(\neg q \land r) \to (\Box(p \land q) \to \Box\bot)$ is provable in `ECN`. -/
theorem modalHilbertProves_ECN_cip_counterexample {α : Type u} (p q r : α) :
    ModalHilbertProves .ECN ((((Form.atom q).neg.and (.atom r)).box).imp
      (((Form.atom p).and (.atom q)).box.imp (Form.bot : Form α .modal).box)) :=
  sequentProves_singleton_iff_modalHilbertProves.mp
    (ec_counterexample_sequent (G := .GECN) rfl p q r)

private lemma not_exists_interpolant_GEC_GECN {α : Type u} {G : SequentSystem .modal}
    (hEC : G.hasRuleEC = true) {p q r : α} (hpq : p ≠ q) (hqr : q ≠ r) :
    ¬ ∃ θ : Form α .modal, θ.vars ⊆ {q} ∧
      ModalHilbertProves G.toModalLogic ((((Form.atom q).neg.and (.atom r)).box).imp θ) ∧
      ModalHilbertProves G.toModalLogic
        (θ.imp (((Form.atom p).and (.atom q)).box.imp (Form.bot : Form α .modal).box)) := by
  classical
  rintro ⟨θ, hθ_vars, h1m, h2m⟩
  have h1 : SequentProves G ⟨{((Form.atom q).neg.and (.atom r)).box}, {θ}⟩ :=
    SequentProves.inv_impR (sequentProves_singleton_iff_modalHilbertProves.mpr h1m)
  have h2 : SequentProves G
      ⟨θ ::ₘ {((Form.atom p).and (.atom q)).box}, {(.bot : Form α .modal).box}⟩ := by
    have h2s := SequentProves.inv_impR (SequentProves.inv_impR
      (sequentProves_singleton_iff_modalHilbertProves.mpr h2m))
    rw [Multiset.cons_swap] at h2s; exact h2s
  let Ceff := cleanCNF G (cnfPair θ).1
  have hPick : ∀ c' ∈ Ceff, ∃ d : Form α .modal, ModalLit.boxNeg d ∈ c' := fun c' hc' ↦ by
    have hne := antBoxes_nonempty_of_cleanCNF hEC hqr hθ_vars h1 hc'
    cases hList : antBoxes c' with
    | nil => exact False.elim (hne hList)
    | cons d _ => exact ⟨d, mem_antBoxes_iff.mp (hList ▸ List.mem_cons_self)⟩
  let 𝒟 : List (Form α .modal) := Ceff.attach.map fun ⟨c', hc'⟩ ↦ (hPick c' hc').choose
  have h𝒟_imp_cnf : SequentProves G
      ⟨{Form.conjList (𝒟.map fun d ↦ d.box.neg)}, {cnfToForm Ceff}⟩ := by
    refine SequentProves.conjList_right fun χ hχ ↦ ?_
    rw [List.mem_map] at hχ; obtain ⟨c', hc', rfl⟩ := hχ
    exact SequentProves.cut_singleton (SequentProves.inv_impR (sequentProves_of_isTautology (G := G)
      (Form.IsTautology.conjList_mem_imp (List.mem_map_of_mem (List.mem_map.mpr
        ⟨⟨c', hc'⟩, List.mem_attach Ceff ⟨c', hc'⟩, rfl⟩)))))
      (SequentProves.disjList_right_of_mem (List.mem_map_of_mem (f := ModalLit.toForm)
        (hPick c' hc').choose_spec) (SequentProves.id_singleton _))
  have hCeff_θ : SequentProves G ⟨{cnfToForm Ceff}, {θ}⟩ := SequentProves.cut_singleton
    (cleanCNF_imp_cnf G (cnfPair θ).1)
    (SequentProves.inv_impR (sequentProves_of_isTautology (isTautology_cnf_imp θ)))
  have hBox_seq : SequentProves G ⟨{((Form.atom p).and (.atom q)).box},
      Multiset.ofList (𝒟.map Form.box) + {(.bot : Form α .modal).box}⟩ :=
    unwrapNegBoxList 𝒟 {((Form.atom p).and (.atom q)).box} {(.bot : Form α .modal).box}
      (by simpa only [Multiset.singleton_add, zero_add] using
        SequentProves.cut (SequentProves.cut_singleton h𝒟_imp_cnf hCeff_θ) h2)
  have hΓ : ∀ χ ∈ ({((Form.atom p).and (.atom q)).box} : Multiset (Form α .modal)),
      (∃ a, χ = .atom a) ∨ (∃ φ : Form α .modal, χ = φ.box) := fun _ hχ ↦
    Or.inr ⟨_, Multiset.mem_singleton.mp hχ⟩
  have hΔ : ∀ χ ∈ Multiset.ofList (𝒟.map Form.box) + {(.bot : Form α .modal).box},
      (∃ a, χ = .atom a) ∨ (∃ φ : Form α .modal, χ = φ.box) := fun _ hχ ↦
    (Multiset.mem_add.mp hχ).elim (fun h ↦ by
        rw [Multiset.mem_coe, List.mem_map] at h; obtain ⟨φ, _, rfl⟩ := h; exact Or.inr ⟨φ, rfl⟩)
      (fun h ↦ Or.inr ⟨_, Multiset.mem_singleton.mp h⟩)
  rcases sequentProves_atom_box_elim hEC hΓ hΔ hBox_seq with
    ⟨_, ha, _⟩ | ⟨ψ, hψ, hNW, hnw⟩ | ⟨l, ψ, _, hl, hAntEq, hψ, hp1, hp2⟩
  · rw [Multiset.mem_singleton] at ha; cases ha
  · rcases Multiset.mem_add.mp hψ with h₁ | h₂
    · rw [Multiset.mem_coe, List.mem_map] at h₁
      obtain ⟨ψ', hψ', hbox⟩ := h₁; cases Form.box.inj hbox
      rw [List.mem_map] at hψ'; obtain ⟨⟨c', hc'⟩, _, hpick⟩ := hψ'
      have hlit : ModalLit.boxNeg ψ ∈ c' := hpick ▸ (hPick c' hc').choose_spec
      obtain ⟨⟨_, _, rfl⟩, _⟩ := mem_cleanCNF.mp hc'
      exact (mem_filterClause.mp hlit).2
        (SequentProves.neg_left (SequentProves.ruleNW hNW 0 0 hnw))
    · rw [Multiset.mem_singleton] at h₂; obtain rfl : ψ = .bot := Form.box.inj h₂
      exact bot_not_provable_right hnw
  · obtain rfl : l = [(Form.atom p).and (.atom q)] := list_box_sub_singleton_box_and_atoms
      (fun _ hx ↦ False.elim (Multiset.notMem_zero _ hx)) hl hAntEq.symm
    rcases Multiset.mem_add.mp hψ with h₁ | h₂
    · rw [Multiset.mem_coe, List.mem_map] at h₁
      obtain ⟨ψ', hψ', hbox⟩ := h₁; cases Form.box.inj hbox
      rw [List.mem_map] at hψ'; obtain ⟨⟨c', hc'⟩, _, hpick⟩ := hψ'
      have hlit : ModalLit.boxNeg ψ ∈ c' := hpick ▸ (hPick c' hc').choose_spec
      obtain ⟨c, hc, hce⟩ := (mem_cleanCNF.mp hc').1
      have hψ_free : ψ.VarFree p := fun hp ↦ by
        rw [hce] at hlit
        exact hpq (Set.mem_singleton_iff.mp (hθ_vars ((cnfPair_vars_subset θ).1 c hc (.boxNeg ψ)
          (mem_filterClause.mp hlit).1 (by simpa [ModalLit.toForm] using hp))))
      exact ec_box_equiv_absurd hψ_free (fun _ ↦ true) hp1 (hp2 _ List.mem_cons_self)
        (Form.atom q) .bot (by simp [hpq.symm])
    · rw [Multiset.mem_singleton] at h₂; obtain rfl : ψ = .bot := Form.box.inj h₂
      have hev := modalHilbertProves_evalProp_all_true (fun _ ↦ true) (ec_deriv_to_hilbert_iff hp1)
      simp at hev

private lemma vars_inter_counterexample {α : Type u} {p q r : α} (hpr : p ≠ r) (hqr : q ≠ r) :
    (((Form.atom q).neg.and (.atom r)).box.vars ∩
      (((Form.atom p).and (.atom q)).box.imp (.bot : Form α .modal).box).vars) ⊆ {q} := by
  intro a ⟨ha₁, ha₂⟩
  simp only [Form.vars_box, Form.vars_and, Form.vars_neg, Form.vars_atom, Form.vars_imp,
    Form.vars_bot, Set.union_empty, Set.mem_union, Set.mem_singleton_iff] at ha₁ ha₂
  rcases ha₁ with rfl | rfl
  · exact Set.mem_singleton _
  · rcases ha₂ with rfl | rfl; exacts [False.elim (hpr rfl), False.elim (hqr rfl)]

private lemma not_hasCIP_GEC_GECN {α : Type u} {G : SequentSystem .modal}
    (hEC : G.hasRuleEC = true) (h3 : ∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    ¬ HasCIP (ModalHilbertSet G.toModalLogic : Set (Form α .modal)) := by
  obtain ⟨p, q, r, hpq, hpr, hqr⟩ := h3
  rw [hasCIP_iff]; intro hCIP
  have hEx : (((Form.atom q).neg.and (.atom r)).box).imp (((Form.atom p).and (.atom q)).box.imp
      (Form.bot : Form α .modal).box) ∈ ModalHilbertSet G.toModalLogic :=
    (mem_modalHilbertSet_iff _ _).mpr
      (sequentProves_singleton_iff_modalHilbertProves.mp (ec_counterexample_sequent hEC p q r))
  obtain ⟨θ, hsub, h1, h2⟩ := hCIP _ _ hEx; rw [mem_modalHilbertSet_iff] at h1 h2
  exact not_exists_interpolant_GEC_GECN hEC hpq hqr
    ⟨θ, Set.Subset.trans hsub (vars_inter_counterexample hpr hqr), h1, h2⟩

/-- No `EC` interpolant exists for $\Box(\neg q \land r) \to (\Box(p \land q) \to \Box\bot)$
when `p ≠ q` and `q ≠ r`. -/
theorem not_exists_interpolant_modal_EC {α : Type u} {p q r : α} (hpq : p ≠ q) (hqr : q ≠ r) :
    ¬ ∃ θ : Form α .modal, θ.vars ⊆ {q} ∧
      ModalHilbertProves .EC ((((Form.atom q).neg.and (.atom r)).box).imp θ) ∧
      ModalHilbertProves .EC
        (θ.imp (((Form.atom p).and (.atom q)).box.imp (Form.bot : Form α .modal).box)) :=
  not_exists_interpolant_GEC_GECN (G := .GEC) rfl hpq hqr

/-- No `ECN` interpolant exists for $\Box(\neg q \land r) \to (\Box(p \land q) \to \Box\bot)$
when `p ≠ q` and `q ≠ r`. -/
theorem not_exists_interpolant_modal_ECN {α : Type u} {p q r : α} (hpq : p ≠ q) (hqr : q ≠ r) :
    ¬ ∃ θ : Form α .modal, θ.vars ⊆ {q} ∧
      ModalHilbertProves .ECN ((((Form.atom q).neg.and (.atom r)).box).imp θ) ∧
      ModalHilbertProves .ECN
        (θ.imp (((Form.atom p).and (.atom q)).box.imp (Form.bot : Form α .modal).box)) :=
  not_exists_interpolant_GEC_GECN (G := .GECN) rfl hpq hqr

/-- Theorem : `EC` fails `HasCIP` when `α` has three distinct atoms. -/
theorem not_hasCIP_modal_EC {α : Type u} (h3 : ∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    ¬ HasCIP (ModalHilbertSet .EC : Set (Form α .modal)) :=
  not_hasCIP_GEC_GECN (G := .GEC) rfl h3
/-- Theorem : `ECN` fails `HasCIP` when `α` has three distinct atoms. -/
theorem not_hasCIP_modal_ECN {α : Type u} (h3 : ∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    ¬ HasCIP (ModalHilbertSet .ECN : Set (Form α .modal)) :=
  not_hasCIP_GEC_GECN (G := .GECN) rfl h3
/-- `EC` fails `HasLIP` when `α` has three distinct atoms. -/
theorem not_hasLIP_modal_EC {α : Type u} (h3 : ∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    ¬ HasLIP (ModalHilbertSet .EC : Set (Form α .modal)) := fun h ↦ not_hasCIP_modal_EC h3 h.hasCIP
/-- `ECN` fails `HasLIP` when `α` has three distinct atoms. -/
theorem not_hasLIP_modal_ECN {α : Type u} (h3 : ∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    ¬ HasLIP (ModalHilbertSet .ECN : Set (Form α .modal)) :=
  fun h ↦ not_hasCIP_modal_ECN h3 h.hasCIP
/-- Theorem : `EC` fails `HasUIP` when `α` has three distinct atoms. -/
theorem not_hasUIP_modal_EC {α : Type u} (h3 : ∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    ¬ HasUIP (ModalHilbertSet .EC : Set (Form α .modal)) :=
  fun h ↦ not_hasCIP_modal_EC h3 (h.hasCIP (isLogic_modalHilbertSet .EC))
/-- Theorem : `ECN` fails `HasUIP` when `α` has three distinct atoms. -/
theorem not_hasUIP_modal_ECN {α : Type u} (h3 : ∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    ¬ HasUIP (ModalHilbertSet .ECN : Set (Form α .modal)) :=
  fun h ↦ not_hasCIP_modal_ECN h3 (h.hasCIP (isLogic_modalHilbertSet .ECN))
/-- Theorem : `EC` fails `HasULIP` when `α` has three distinct atoms. -/
theorem not_hasULIP_modal_EC {α : Type u} (h3 : ∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    ¬ HasULIP (ModalHilbertSet .EC : Set (Form α .modal)) :=
  fun h ↦ not_hasUIP_modal_EC h3 (h.hasUIP (isLogic_modalHilbertSet .EC))
/-- Theorem : `ECN` fails `HasULIP` when `α` has three distinct atoms. -/
theorem not_hasULIP_modal_ECN {α : Type u} (h3 : ∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    ¬ HasULIP (ModalHilbertSet .ECN : Set (Form α .modal)) :=
  fun h ↦ not_hasUIP_modal_ECN h3 (h.hasUIP (isLogic_modalHilbertSet .ECN))
/-- `GEC` fails `HasSeqUIP` when `α` has three distinct atoms. -/
theorem not_hasSeqUIP_GEC {α : Type u} (h3 : ∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    ¬ HasSeqUIP (α := α) .GEC :=
  fun h ↦ not_hasUIP_modal_EC h3 ((hasSeqUIP_iff_hasUIP_modal .GEC).mp h)
/-- `GECN` fails `HasSeqUIP` when `α` has three distinct atoms. -/
theorem not_hasSeqUIP_GECN {α : Type u} (h3 : ∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    ¬ HasSeqUIP (α := α) .GECN :=
  fun h ↦ not_hasUIP_modal_ECN h3 ((hasSeqUIP_iff_hasUIP_modal .GECN).mp h)
/-- `GEC` fails `HasSeqULIP` when `α` has three distinct atoms. -/
theorem not_hasSeqULIP_GEC {α : Type u} (h3 : ∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    ¬ HasSeqULIP (α := α) .GEC :=
  fun h ↦ not_hasULIP_modal_EC h3 ((hasSeqULIP_iff_hasULIP_modal .GEC).mp h)
/-- `GECN` fails `HasSeqULIP` when `α` has three distinct atoms. -/
theorem not_hasSeqULIP_GECN {α : Type u} (h3 : ∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    ¬ HasSeqULIP (α := α) .GECN :=
  fun h ↦ not_hasULIP_modal_ECN h3 ((hasSeqULIP_iff_hasULIP_modal .GECN).mp h)

end ModalNegativeResults

/-! ### Failure of CIP, LIP, UIP, and ULIP in `CEC` and `CECN` -/

section ConditionalCECResults

private lemma hasCIP_modal_of_cond {α : Type u} {Lm : ModalLogic} {Lc : CondLogic}
    (hT : ∀ φ : Form α .modal, ModalHilbertProves Lm φ → CondHilbertProves Lc φ.transT)
    (hS : ∀ ψ : Form α .conditional, CondHilbertProves Lc ψ → ModalHilbertProves Lm ψ.transS)
    (hC : HasCIP (CondHilbertSet Lc : Set (Form α .conditional))) :
    HasCIP (ModalHilbertSet Lm : Set (Form α .modal)) := by
  rw [hasCIP_iff] at hC ⊢
  intro φ ψ hφψ; rw [mem_modalHilbertSet_iff] at hφψ
  have hφψT : φ.transT.imp ψ.transT ∈ (CondHilbertSet Lc : Set (Form α .conditional)) := by
    rw [mem_condHilbertSet_iff, ← Form.transT_imp]; exact hT _ hφψ
  obtain ⟨χ, hsub, h1, h2⟩ := hC φ.transT ψ.transT hφψT; rw [mem_condHilbertSet_iff] at h1 h2
  refine ⟨χ.transS, ?_, ?_, ?_⟩
  · intro a ha; simpa [Form.vars_transT] using hsub (Form.vars_transS_subset χ ha)
  · rw [mem_modalHilbertSet_iff]; simpa [Form.transS_imp, Form.transS_transT] using hS _ h1
  · rw [mem_modalHilbertSet_iff]; simpa [Form.transS_imp, Form.transS_transT] using hS _ h2

/-- `HasCIP` for `CEC` implies `HasCIP` for `EC`, via `Form.transT` and `Form.transS`. -/
theorem hasCIP_EC_of_hasCIP_CEC {α : Type u}
    (hCEC : HasCIP (CondHilbertSet .CEC : Set (Form α .conditional))) :
    HasCIP (ModalHilbertSet .EC : Set (Form α .modal)) :=
  hasCIP_modal_of_cond (fun _ ↦ modalHilbertProves_EC_imp_transT)
    (fun _ ↦ condHilbertProves_CEC_imp_transS) hCEC
/-- `HasCIP` for `CECN` implies `HasCIP` for `ECN`, via `Form.transT` and `Form.transS`. -/
theorem hasCIP_ECN_of_hasCIP_CECN {α : Type u}
    (hCECN : HasCIP (CondHilbertSet .CECN : Set (Form α .conditional))) :
    HasCIP (ModalHilbertSet .ECN : Set (Form α .modal)) :=
  hasCIP_modal_of_cond (fun _ ↦ modalHilbertProves_ECN_imp_transT)
    (fun _ ↦ condHilbertProves_CECN_imp_transS) hCECN

/-- Section 5 Theorem: `CEC` fails `HasCIP` when `α` has three distinct atoms. -/
theorem not_hasCIP_cond_CEC {α : Type u} (h3 : ∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    ¬ HasCIP (CondHilbertSet .CEC : Set (Form α .conditional)) :=
  fun h ↦ not_hasCIP_modal_EC h3 (hasCIP_EC_of_hasCIP_CEC h)
/-- Section 5 Theorem: `CECN` fails `HasCIP` when `α` has three distinct atoms. -/
theorem not_hasCIP_cond_CECN {α : Type u} (h3 : ∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    ¬ HasCIP (CondHilbertSet .CECN : Set (Form α .conditional)) :=
  fun h ↦ not_hasCIP_modal_ECN h3 (hasCIP_ECN_of_hasCIP_CECN h)
/-- `CEC` fails `HasLIP` when `α` has three distinct atoms. -/
theorem not_hasLIP_cond_CEC {α : Type u} (h3 : ∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    ¬ HasLIP (CondHilbertSet .CEC : Set (Form α .conditional)) :=
  fun h ↦ not_hasCIP_cond_CEC h3 h.hasCIP
/-- `CECN` fails `HasLIP` when `α` has three distinct atoms. -/
theorem not_hasLIP_cond_CECN {α : Type u} (h3 : ∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    ¬ HasLIP (CondHilbertSet .CECN : Set (Form α .conditional)) :=
  fun h ↦ not_hasCIP_cond_CECN h3 h.hasCIP
/-- Section 5 Theorem: `CEC` fails `HasUIP` when `α` has three distinct atoms. -/
theorem not_hasUIP_cond_CEC {α : Type u} (h3 : ∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    ¬ HasUIP (CondHilbertSet .CEC : Set (Form α .conditional)) :=
  fun h ↦ not_hasCIP_cond_CEC h3 (h.hasCIP (isLogic_condHilbertSet .CEC))
/-- Section 5 Theorem: `CECN` fails `HasUIP` when `α` has three distinct atoms. -/
theorem not_hasUIP_cond_CECN {α : Type u} (h3 : ∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    ¬ HasUIP (CondHilbertSet .CECN : Set (Form α .conditional)) :=
  fun h ↦ not_hasCIP_cond_CECN h3 (h.hasCIP (isLogic_condHilbertSet .CECN))
/-- Section 5 Theorem: `CEC` fails `HasULIP` when `α` has three distinct atoms. -/
theorem not_hasULIP_cond_CEC {α : Type u} (h3 : ∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    ¬ HasULIP (CondHilbertSet .CEC : Set (Form α .conditional)) :=
  fun h ↦ not_hasUIP_cond_CEC h3 (h.hasUIP (isLogic_condHilbertSet .CEC))
/-- Section 5 Theorem: `CECN` fails `HasULIP` when `α` has three distinct atoms. -/
theorem not_hasULIP_cond_CECN {α : Type u} (h3 : ∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    ¬ HasULIP (CondHilbertSet .CECN : Set (Form α .conditional)) :=
  fun h ↦ not_hasUIP_cond_CECN h3 (h.hasUIP (isLogic_condHilbertSet .CECN))

end ConditionalCECResults

/-! ### Collapse Property and Failure of ULIP for `CKCEM` and `CKCEMID` -/

section CKCEMNegativeResults

/-- Theorem : any logic $L \supseteq \mathsf{CKCEM}$ enjoying `HasULIP`
derives $(p \triangleright r) \lor (q \triangleright \neg r)$ whenever $q \ne r$ (in particular, for
any three distinct atoms $p, q, r$). -/
theorem negConditional_of_hasULIP {α : Type u} (L : Set (Form α .conditional)) (hL : IsLogic L)
    (hSub : (CondHilbertSet .CKCEM : Set (Form α .conditional)) ⊆ L) (hULIP : HasULIP L)
    (p q r : α) (hqr : q ≠ r) :
    ((Form.atom p).cond (.atom r)).or
      ((Form.atom q).cond (Form.atom r : Form α .conditional).neg) ∈ L := by
  have hCEM := hSub ((mem_condHilbertSet_iff .CKCEM _).mpr
    (CondHilbertProves.axCEM rfl (.atom q) (.atom r)))
  have hImp := hL.mp hCEM (hL.taut (Form.IsTautology.neg_imp_of_or _ _))
  rw [hasULIP_iff] at hULIP
  obtain ⟨φ, _, hNegFree, hSubVars, hφImp, hAdj, _, _, _, _⟩ :=
    hULIP ((Form.atom q).cond (Form.atom r : Form α .conditional).neg) q .neg
  have hVarFree : φ.VarFree q := Form.varFree_iff_polFree.mpr
    ⟨fun hmem ↦ by have := hSubVars .pos hmem; simp at this, hNegFree⟩
  have hPsiFree : (((Form.atom q).cond (.atom r)).neg).PolFree .neg q := by simp [hqr]
  have hpImp : (((Form.atom p).cond (.atom r)).neg).imp φ ∈ L := by
    have hs := hL.substOne (hAdj _ hPsiFree hImp) q (.atom p)
    simpa [Form.substOne_imp, Form.substOne_neg, Form.substOne_cond,
      Form.substOne_of_varFree hVarFree (.atom p), hqr.symm] using hs
  exact hL.mp (hL.imp_trans hpImp hφImp) (hL.taut (Form.IsTautology.or_of_neg_imp _ _))

private def evalImp {α : Type u} (vA : α → Bool) : Form α .conditional → Bool
  | .atom a => vA a | .bot => false
  | .and φ ψ => evalImp vA φ && evalImp vA ψ
  | .or φ ψ => evalImp vA φ || evalImp vA ψ
  | .imp φ ψ | .cond φ ψ => !(evalImp vA φ) || evalImp vA ψ

private lemma evalImp_eq_evalProp {α : Type u} (vA : α → Bool) (φ : Form α .conditional) :
    evalImp vA φ = φ.evalProp vA (fun χ ↦ match χ with
      | .cond A B => !(evalImp vA A) || evalImp vA B | _ => false) := by
  induction φ using Form.condRec with
  | atom _ | bot | cond _ _ _ _ => simp [evalImp]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [evalImp, ih₁, ih₂]

private lemma condHilbertDeriv_sound_imp {α : Type u} {L : CondLogic}
    (vA : α → Bool) {φ : Form α .conditional} (d : CondHilbertDeriv L φ) :
    evalImp vA φ = true := by
  induction d with
  | taut h => rw [evalImp_eq_evalProp]; exact h vA _
  | mp _ _ ih₁ ih₂ => simp only [evalImp, ih₂, Bool.not_true, Bool.false_or] at ih₁; exact ih₁
  | ruleCE _ _ ih₁ ih₂ =>
    simp only [evalImp, Form.iff_def] at ih₁ ih₂ ⊢; revert ih₁ ih₂
    cases evalImp vA _ <;> cases evalImp vA _ <;>
      cases evalImp vA _ <;> cases evalImp vA _ <;> decide
  | axCM _ _ _ _ | axCC _ _ _ _ =>
    simp only [evalImp]; cases evalImp vA _ <;> cases evalImp vA _ <;> cases evalImp vA _ <;> rfl
  | axCN _ _ => simp [evalImp, Form.top_def]
  | axCEM _ _ _ =>
    simp only [evalImp, Form.neg_def]; cases evalImp vA _ <;> cases evalImp vA _ <;> rfl
  | axID _ _ => simp only [evalImp]; cases evalImp vA _ <;> rfl

private lemma not_proves_of_evalImp {α : Type u} {G : SequentSystem .conditional}
    {Γ Δ : Multiset (Form α .conditional)} (vA : α → Bool)
    (hA : ∀ φ ∈ Γ, evalImp vA φ = true) (hS : ∀ ψ ∈ Δ, evalImp vA ψ = false) :
    ¬ SequentProves G ⟨Γ, Δ⟩ := fun h ↦ by
  have hEv : evalImp vA (⟨Γ, Δ⟩ : Sequent α .conditional).toForm = true :=
    (sequentProves_sound_cond h).elim fun d ↦ condHilbertDeriv_sound_imp vA d
  rw [Sequent.toForm_def, evalImp_eq_evalProp] at hEv
  simp only [Form.evalProp_imp, Form.evalProp_conjList, Form.evalProp_disjList,
    Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, Multiset.mem_toList] at hEv
  have hAll : (Γ.toList.all fun φ ↦ φ.evalProp vA (fun χ ↦ match χ with
      | .cond A B => !(evalImp vA A) || evalImp vA B | _ => false)) = true :=
    List.all_eq_true.mpr fun φ hφ ↦ by
      rw [← evalImp_eq_evalProp]; exact hA φ (Multiset.mem_toList.mp hφ)
  rcases hEv with hFalse | ⟨ψ, hψ, hψt⟩
  · rw [hAll] at hFalse; cases hFalse
  · rw [← evalImp_eq_evalProp, hS ψ hψ] at hψt; cases hψt

private lemma ckc_pair_mem_eq {α : Type u} {A B C D : Form α .conditional}
    {lJ : List (Form α .conditional × Form α .conditional)}
    (h : A.cond B ::ₘ Multiset.ofList (lJ.map fun p ↦ p.1.cond p.2) = {C.cond D}) :
    lJ = [] ∧ A = C ∧ B = D := by
  have hcard := congrArg Multiset.card h
  simp only [Multiset.card_cons, Multiset.coe_card, List.length_map,
    Multiset.card_singleton] at hcard
  have hlJ : lJ = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hlJ; exact ⟨rfl, Form.cond.inj (Multiset.mem_singleton.mp (h ▸ Multiset.mem_cons_self _ _))⟩

private lemma ckc_pair_mem_two {α : Type u} {A B C D E F : Form α .conditional}
    {lJ : List (Form α .conditional × Form α .conditional)}
    (h : A.cond B ::ₘ Multiset.ofList (lJ.map fun p ↦ p.1.cond p.2) = {C.cond D, E.cond F}) :
    ∃ u : Form α .conditional × Form α .conditional,
      lJ = [u] ∧ ((A = C ∧ u.1 = E) ∨ (A = E ∧ u.1 = C)) := by
  have hcard := congrArg Multiset.card h
  simp only [Multiset.card_cons, Multiset.coe_card, List.length_map, Multiset.card_pair] at hcard
  rcases lJ with _ | ⟨u, _ | ⟨_, _⟩⟩
  · simp at hcard
  · have h' : (A.cond B ::ₘ {u.1.cond u.2} : Multiset (Form α .conditional)) =
        C.cond D ::ₘ {E.cond F} := by simpa [Multiset.insert_eq_cons] using h
    rcases Multiset.mem_cons.mp (h' ▸ Multiset.mem_cons_self _ _) with h1 | hx
    · have h2 := Multiset.singleton_inj.mp ((Multiset.cons_inj_right (C.cond D)).mp (h1 ▸ h'))
      exact ⟨u, rfl, Or.inl ⟨(Form.cond.inj h1).1, (Form.cond.inj h2).1⟩⟩
    · have h1 := Multiset.mem_singleton.mp hx
      have h2' : (A.cond B ::ₘ {u.1.cond u.2} : Multiset (Form α .conditional)) =
          A.cond B ::ₘ {C.cond D} := by
        rw [h']; change C.cond D ::ₘ E.cond F ::ₘ 0 = A.cond B ::ₘ C.cond D ::ₘ 0
        rw [h1, Multiset.cons_swap]
      have h2 := Multiset.singleton_inj.mp ((Multiset.cons_inj_right (A.cond B)).mp h2')
      exact ⟨u, rfl, Or.inr ⟨(Form.cond.inj h1).1, (Form.cond.inj h2).1⟩⟩
  · simp at hcard

private lemma ckc_singleton_cond_elim {α : Type u} {G : SequentSystem .conditional}
    (hG : G = .GCKCEM ∨ G = .GCKCEMID) {A B : Form α .conditional}
    (h : SequentProves G ⟨0, {A.cond B}⟩) :
    (G = .GCKCEM ∧ SequentProves G ⟨0, {B}⟩) ∨
      (G = .GCKCEMID ∧ SequentProves G ⟨{A}, {B}⟩) := by
  obtain ⟨d⟩ := h; generalize hS_eq : (⟨0, {A.cond B}⟩ : Sequent α .conditional) = S at d
  cases d with
  | ax _ _ _ | botL _ _ | andL _ _ _ _ _ | orL _ _ _ _ _ _ | impL _ _ _ _ _ _ | weakL _ _ _ _ _ =>
    exact False.elim (Multiset.cons_ne_zero (Sequent.mk.inj hS_eq).1.symm)
  | andR _ _ _ _ _ _ | orR _ _ _ _ _ | impR _ _ _ _ _ =>
    have hm := Multiset.mem_singleton.mp ((Sequent.mk.inj hS_eq).2 ▸ Multiset.mem_cons_self _ _)
    cases hm
  | weakR _ _ Γ' Δ' d₁ =>
    obtain ⟨hAntEq, hSucEq⟩ := Sequent.mk.inj hS_eq; obtain rfl : Γ' = 0 := hAntEq.symm
    have hcard := congrArg Multiset.card hSucEq
    simp only [Multiset.card_cons, Multiset.card_singleton] at hcard
    obtain rfl : Δ' = 0 := Multiset.card_eq_zero.mp (by omega)
    exact False.elim (not_proves_of_evalImp (fun _ ↦ false) (by simp) (by simp) ⟨d₁⟩)
  | ruleCE hR _ _ _ _ _ _ _ _ | ruleCM hR _ _ _ _ _ _ _ | ruleCMC hR _ _ _ _ _ _ _
  | ruleCN hR _ _ _ | ruleCKID hR _ _ _ _ _ _ =>
    rcases hG with rfl | rfl <;> exact False.elim (Bool.false_ne_true hR)
  | ruleCKCEM hK lI _ _ _ _ _ _ _ d₅ =>
    obtain ⟨hAntEq, hSucEq⟩ := Sequent.mk.inj hS_eq
    rcases hG with rfl | rfl
    · obtain rfl : lI = [] :=
        List.eq_nil_of_length_eq_zero (by simpa using congrArg Multiset.card hAntEq.symm)
      obtain ⟨hlJ, rfl, rfl⟩ := ckc_pair_mem_eq hSucEq.symm; subst hlJ
      exact Or.inl ⟨rfl, by simpa using ⟨d₅⟩⟩
    · exact False.elim (Bool.false_ne_true hK)
  | ruleCKCEMID hK lI _ _ _ _ _ _ _ d₅ =>
    obtain ⟨hAntEq, hSucEq⟩ := Sequent.mk.inj hS_eq
    rcases hG with rfl | rfl
    · exact False.elim (Bool.false_ne_true hK)
    · obtain rfl : lI = [] :=
        List.eq_nil_of_length_eq_zero (by simpa using congrArg Multiset.card hAntEq.symm)
      obtain ⟨hlJ, rfl, rfl⟩ := ckc_pair_mem_eq hSucEq.symm; subst hlJ
      exact Or.inr ⟨rfl, by simpa using ⟨d₅⟩⟩

private lemma not_proves_cond_pr_or_qnr {α : Type u} {G : SequentSystem .conditional}
    (hG : G = .GCKCEM ∨ G = .GCKCEMID) {p q r : α} (hpq : p ≠ q) (hpr : p ≠ r) :
    ¬ SequentProves G ⟨0,
      {((Form.atom p).cond (.atom r)).or
        ((Form.atom q).cond (Form.atom r : Form α .conditional).neg)}⟩ := by
  classical
  let φp : Form α .conditional := (Form.atom p).cond (.atom r)
  let φq : Form α .conditional := (Form.atom q).cond (Form.atom r : Form α .conditional).neg
  intro h; have h1 : SequentProves G ⟨0, {φp, φq}⟩ := SequentProves.inv_orR h
  obtain ⟨d⟩ := h1; generalize hS_eq : (⟨0, {φp, φq}⟩ : Sequent α .conditional) = S at d
  cases d with
  | ax _ _ _ | botL _ _ | andL _ _ _ _ _ | orL _ _ _ _ _ _ | impL _ _ _ _ _ _ | weakL _ _ _ _ _ =>
    exact False.elim (Multiset.cons_ne_zero (Sequent.mk.inj hS_eq).1.symm)
  | andR _ _ _ _ _ _ | orR _ _ _ _ _ | impR _ _ _ _ _ =>
    have hm : _ ∈ ({φp, φq} : Multiset (Form α .conditional)) :=
      (Sequent.mk.inj hS_eq).2 ▸ Multiset.mem_cons_self _ _
    simp only [φp, φq, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
    rcases hm with hc | hc <;> cases hc
  | weakR _ _ Γ' Δ' d₁ =>
    obtain ⟨hAntEq, hSucEq⟩ := Sequent.mk.inj hS_eq; obtain rfl : Γ' = 0 := hAntEq.symm
    have hcard := congrArg Multiset.card hSucEq
    simp only [Multiset.card_cons, Multiset.card_pair] at hcard
    obtain ⟨ψ, rfl⟩ := Multiset.card_eq_one.mp (by omega : Δ'.card = 1)
    have hψ_mem : ψ ∈ ({φp, φq} : Multiset (Form α .conditional)) :=
      hSucEq ▸ Multiset.mem_cons_of_mem (Multiset.mem_singleton_self ψ)
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hψ_mem
    rcases hψ_mem with rfl | rfl
    · rcases ckc_singleton_cond_elim hG ⟨d₁⟩ with ⟨_, hb⟩ | ⟨_, hb⟩
      · exact not_proves_of_evalImp (fun _ ↦ false) (by simp) (by simp [evalImp]) hb
      · exact not_proves_of_evalImp (fun x ↦ decide (x = p))
          (by simp [evalImp]) (by simp [evalImp, hpr.symm]) hb
    · rcases ckc_singleton_cond_elim hG ⟨d₁⟩ with ⟨_, hb⟩ | ⟨_, hb⟩
      · exact not_proves_of_evalImp (fun _ ↦ true) (by simp)
          (by simp [evalImp, Form.neg_def]) hb
      · exact not_proves_of_evalImp (fun _ ↦ true)
          (by simp [evalImp]) (by simp [evalImp, Form.neg_def]) hb
  | ruleCE hR _ _ _ _ _ _ _ _ | ruleCM hR _ _ _ _ _ _ _ | ruleCMC hR _ _ _ _ _ _ _
  | ruleCN hR _ _ _ | ruleCKID hR _ _ _ _ _ _ =>
    rcases hG with rfl | rfl <;> exact False.elim (Bool.false_ne_true hR)
  | ruleCKCEM _ _ _ φ₀ _ _ _ ds₃ _ _ | ruleCKCEMID _ _ _ φ₀ _ _ _ ds₃ _ _ =>
    obtain ⟨u, rfl, hCase⟩ := ckc_pair_mem_two (Sequent.mk.inj hS_eq).2.symm
    have hu : SequentProves G ⟨{φ₀}, {u.1}⟩ := ⟨ds₃ u List.mem_cons_self⟩
    rcases hCase with ⟨rfl, hu1⟩ | ⟨rfl, hu1⟩ <;> rw [hu1] at hu
    · exact not_proves_of_evalImp (fun x ↦ decide (x = p))
        (by simp [evalImp]) (by simp [evalImp, hpq.symm]) hu
    · exact not_proves_of_evalImp (fun x ↦ decide (x = q))
        (by simp [evalImp]) (by simp [evalImp, hpq]) hu

/-- $(p \triangleright r) \lor (q \triangleright \neg r)$ is not provable in `CKCEM` when
$p \ne q$ and $p \ne r$. -/
theorem not_condHilbertProves_CKCEM_negCond {α : Type u} {p q r : α} (hpq : p ≠ q) (hpr : p ≠ r) :
    ¬ CondHilbertProves .CKCEM (((Form.atom p).cond (.atom r)).or
      ((Form.atom q).cond (Form.atom r : Form α .conditional).neg)) := fun h ↦
  not_proves_cond_pr_or_qnr (G := .GCKCEM) (Or.inl rfl) hpq hpr
    (sequentProves_singleton_iff_condHilbertProves.mpr h)

/-- $(p \triangleright r) \lor (q \triangleright \neg r)$ is not provable in `CKCEMID` when
$p \ne q$ and $p \ne r$. -/
theorem not_condHilbertProves_CKCEMID_negCond {α : Type u} {p q r : α}
    (hpq : p ≠ q) (hpr : p ≠ r) :
    ¬ CondHilbertProves .CKCEMID (((Form.atom p).cond (.atom r)).or
      ((Form.atom q).cond (Form.atom r : Form α .conditional).neg)) := fun h ↦
  not_proves_cond_pr_or_qnr (G := .GCKCEMID) (Or.inr rfl) hpq hpr
    (sequentProves_singleton_iff_condHilbertProves.mpr h)

/-- Section 5 Corollary: `CKCEM` fails `HasULIP` when `α` has three distinct atoms. -/
theorem not_hasULIP_cond_CKCEM {α : Type u} (h3 : ∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    ¬ HasULIP (CondHilbertSet .CKCEM : Set (Form α .conditional)) := fun hULIP ↦ by
  obtain ⟨p, q, r, hpq, hpr, hqr⟩ := h3
  have hmem := negConditional_of_hasULIP (CondHilbertSet .CKCEM)
    (isLogic_condHilbertSet .CKCEM) Set.Subset.rfl hULIP p q r hqr
  rw [mem_condHilbertSet_iff] at hmem; exact not_condHilbertProves_CKCEM_negCond hpq hpr hmem

/-- Section 5 Corollary: `CKCEMID` fails `HasULIP` when `α` has three distinct atoms. -/
theorem not_hasULIP_cond_CKCEMID {α : Type u} (h3 : ∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    ¬ HasULIP (CondHilbertSet .CKCEMID : Set (Form α .conditional)) := fun hULIP ↦ by
  obtain ⟨p, q, r, hpq, hpr, hqr⟩ := h3
  have hmem := negConditional_of_hasULIP (CondHilbertSet .CKCEMID)
    (isLogic_condHilbertSet .CKCEMID) CondHilbertProves.ckcem_subset_ckcemid hULIP p q r hqr
  rw [mem_condHilbertSet_iff] at hmem; exact not_condHilbertProves_CKCEMID_negCond hpq hpr hmem

/-- `GCKCEM` fails `HasSeqULIP` when `α` has three distinct atoms. -/
theorem not_hasSeqULIP_GCKCEM {α : Type u} (h3 : ∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    ¬ HasSeqULIP (α := α) .GCKCEM :=
  fun h ↦ not_hasULIP_cond_CKCEM h3 ((hasSeqULIP_iff_hasULIP_cond .GCKCEM).mp h)

/-- `GCKCEMID` fails `HasSeqULIP` when `α` has three distinct atoms. -/
theorem not_hasSeqULIP_GCKCEMID {α : Type u} (h3 : ∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    ¬ HasSeqULIP (α := α) .GCKCEMID :=
  fun h ↦ not_hasULIP_cond_CKCEMID h3 ((hasSeqULIP_iff_hasULIP_cond .GCKCEMID).mp h)

end CKCEMNegativeResults

end Papers.arxiv_2208_05202
