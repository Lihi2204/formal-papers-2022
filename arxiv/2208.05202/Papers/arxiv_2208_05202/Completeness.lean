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

public import Papers.arxiv_2208_05202.CutElimination
public import Papers.arxiv_2208_05202.GeneralULIP

/-!
# Tautology Completeness, Soundness, Completeness, and Sequent-Logic Correspondence

Propositional tautology completeness across all 17 sequent calculi, soundness and completeness of
all modal and conditional sequent calculi with respect to their Hilbert axiomatizations
(Sections 2.2 and 3, including the Section 3 Corollary), and equivalence between sequent-level
and logic-level ULIP/UIP (`Theorem \ref{SequentImpliesLogic}`), proved under standard Lean axioms.

## Main declarations

- Propositional tautology completeness: `sequentProves_of_isTautology`,
  `sequentProves_iff_singleton_toForm`.
- Modal soundness & completeness: `sequentProves_sound_modal`, `modalHilbertProves_complete`,
  `sequentProves_iff_modalHilbertProves`, `sequentProves_singleton_iff_modalHilbertProves`.
- Conditional soundness & completeness: `sequentProves_sound_cond`, `condHilbertProves_complete`,
  `sequentProves_iff_condHilbertProves`, `sequentProves_singleton_iff_condHilbertProves`.
- Sequent-vs-logic interpolation equivalence:
  `hasSeqULIP_iff_hasULIP`, `hasSeqUIP_iff_hasUIP`, `hasSeqULIP_iff_hasULIP_modal`,
  `hasSeqUIP_iff_hasUIP_modal`, `hasSeqULIP_iff_hasULIP_cond`, `hasSeqUIP_iff_hasUIP_cond`.

## Source correspondence

From `arXiv:2208.05202`
`Uniform_Lyndon_Interpolation_for_Basic_Non-normal_Modal_and_Conditional_Logics.tex`:
- Section 2.2 (lines 533–537): soundness and completeness of modal calculi `GE`, `GEN`, `GM`,
  `GMN`, `GMC`, `GK`, `GEC`, `GECN` and conditional calculi `GCKID`, `GCKCEM`, `GCKCEMID`.
- Section 3 (lines 873–878, Corollary): soundness and completeness of `GCE`, `GCM`, `GCEN`,
  `GCMN`, `GCMC`, and `GCK` via cut admissibility.
- Section 4 (lines 918–928, Theorem ): `G` has ULIP (resp. UIP) iff
  its logic `L` has ULIP (resp. UIP).

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2208_05202

/-! ### Classical Tautology Completeness and Formula Interpretation Equivalence -/

section PropositionalCompleteness

private def propWeight {α : Type u} {k : LogicKind} : Form α k → ℕ
  | .atom _ | .bot | .box _ | .cond _ _ => 0
  | .and φ ψ | .or φ ψ | .imp φ ψ => 1 + propWeight φ + propWeight ψ

private def seqPropWeight {α : Type u} {k : LogicKind} (S : Sequent α k) : ℕ :=
  (S.antecedent.map propWeight).sum + (S.succedent.map propWeight).sum

private def IsPropTautSequent {α : Type u} {k : LogicKind} (S : Sequent α k) : Prop :=
  ∀ (vA : α → Bool) (vN : Form α k → Bool),
    (∀ φ ∈ S.antecedent, φ.evalProp vA vN = true) →
      ∃ ψ ∈ S.succedent, ψ.evalProp vA vN = true

private lemma le_multiset_sum_nat {s : Multiset ℕ} {x : ℕ} (hx : x ∈ s) : x ≤ s.sum := by
  induction s using Multiset.induction with
  | empty => exact False.elim (Multiset.notMem_zero x hx)
  | cons a t ih =>
    rw [Multiset.sum_cons]
    rcases Multiset.mem_cons.mp hx with rfl | ht
    · exact Nat.le_add_right _ _
    · exact le_trans (ih ht) (Nat.le_add_left _ _)

private lemma multiset_sum_eq_zero_nat {s : Multiset ℕ} (h : ∀ x ∈ s, x = 0) : s.sum = 0 := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.sum_cons, h a (Multiset.mem_cons_self _ _), zero_add]
    exact ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)

private lemma isPropTautSequent_of_zero {α : Type u} {k : LogicKind} {G : SequentSystem k}
    {S : Sequent α k} (hw : seqPropWeight S = 0) (ht : IsPropTautSequent S) :
    SequentProves G S := by
  classical
  have hAnt : ∀ φ ∈ S.antecedent, propWeight φ = 0 := by
    intro φ hφ
    have hle := le_multiset_sum_nat (Multiset.mem_map_of_mem propWeight hφ)
    have h0 : (S.antecedent.map propWeight).sum = 0 := by
      have : (S.antecedent.map propWeight).sum + (S.succedent.map propWeight).sum = 0 := hw
      omega
    omega
  have hSuc : ∀ ψ ∈ S.succedent, propWeight ψ = 0 := by
    intro ψ hψ
    have hle := le_multiset_sum_nat (Multiset.mem_map_of_mem propWeight hψ)
    have h0 : (S.succedent.map propWeight).sum = 0 := by
      have : (S.antecedent.map propWeight).sum + (S.succedent.map propWeight).sum = 0 := hw
      omega
    omega
  by_cases hbot : (.bot : Form α k) ∈ S.antecedent
  · have h := SequentProves.botL (G := G) (S.antecedent.erase .bot) S.succedent
    rwa [show Sequent.mk (.bot ::ₘ S.antecedent.erase .bot) S.succedent = S by
      ext <;> simp [Multiset.cons_erase hbot]] at h
  by_cases hinter : ∃ φ ∈ S.antecedent, φ ∈ S.succedent
  · obtain ⟨φ, hφA, hφS⟩ := hinter
    have h := SequentProves.id_form (G := G) φ (S.antecedent.erase φ) (S.succedent.erase φ)
    rwa [show Sequent.mk (φ ::ₘ S.antecedent.erase φ) (φ ::ₘ S.succedent.erase φ) = S by
      ext <;> simp [Multiset.cons_erase hφA, Multiset.cons_erase hφS]] at h
  exfalso
  let vA : α → Bool := fun a ↦ decide ((.atom a : Form α k) ∈ S.antecedent)
  let vN : Form α k → Bool := fun χ ↦ decide (χ ∈ S.antecedent)
  have hAnte : ∀ φ ∈ S.antecedent, φ.evalProp vA vN = true := by
    intro φ hφ
    have hw0 := hAnt φ hφ
    cases φ with
    | atom a => simp [vA, hφ]
    | bot => exact False.elim (hbot hφ)
    | and _ _ | or _ _ | imp _ _ => simp [propWeight] at hw0
    | box _ | cond _ _ => simp [vN, hφ]
  obtain ⟨ψ, hψS, hψT⟩ := ht vA vN hAnte
  have hw0 := hSuc ψ hψS
  cases ψ with
  | atom a =>
    simp only [Form.evalProp_atom, decide_eq_true_eq, vA] at hψT
    exact hinter ⟨.atom a, hψT, hψS⟩
  | bot => simp at hψT
  | and _ _ | or _ _ | imp _ _ => simp [propWeight] at hw0
  | box _ | cond _ _ =>
    simp only [Form.evalProp_box, Form.evalProp_cond, decide_eq_true_eq, vN] at hψT
    exact hinter ⟨_, hψT, hψS⟩

private lemma sequentProves_of_isPropTautSequent {α : Type u} {k : LogicKind}
    {G : SequentSystem k} : ∀ (n : ℕ) (S : Sequent α k), seqPropWeight S ≤ n →
      IsPropTautSequent S → SequentProves G S := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hwn ht
    by_cases hw0 : seqPropWeight S = 0
    · exact isPropTautSequent_of_zero hw0 ht
    have hpos : (∃ φ ∈ S.antecedent, 0 < propWeight φ) ∨
        ∃ ψ ∈ S.succedent, 0 < propWeight ψ := by
      by_contra hnone
      push Not at hnone
      apply hw0
      have h1 : (S.antecedent.map propWeight).sum = 0 :=
        multiset_sum_eq_zero_nat fun w hw ↦ by
          obtain ⟨φ, hφ, rfl⟩ := Multiset.mem_map.mp hw
          exact Nat.eq_zero_of_le_zero (hnone.1 φ hφ)
      have h2 : (S.succedent.map propWeight).sum = 0 :=
        multiset_sum_eq_zero_nat fun w hw ↦ by
          obtain ⟨ψ, hψ, rfl⟩ := Multiset.mem_map.mp hw
          exact Nat.eq_zero_of_le_zero (hnone.2 ψ hψ)
      simp [seqPropWeight, h1, h2]
    rcases hpos with ⟨φ, hφ, hφw⟩ | ⟨ψ, hψ, hψw⟩
    · have hS_eq : S = ⟨φ ::ₘ S.antecedent.erase φ, S.succedent⟩ :=
        Sequent.ext (Multiset.cons_erase hφ).symm rfl
      have hsum_ant : (S.antecedent.map propWeight).sum =
          propWeight φ + ((S.antecedent.erase φ).map propWeight).sum := by
        conv_lhs => rw [← Multiset.cons_erase hφ, Multiset.map_cons, Multiset.sum_cons]
      have hS_ant : seqPropWeight S =
          propWeight φ + ((S.antecedent.erase φ).map propWeight).sum +
            (S.succedent.map propWeight).sum := by
        rw [seqPropWeight, hsum_ant]
      rw [hS_eq]
      cases φ with
      | atom _ | bot | box _ | cond _ _ => simp [propWeight] at hφw
      | and A B =>
        refine SequentProves.andL (ih _ ?_ _ le_rfl fun vA vN hAnt ↦ ?_)
        · simp only [seqPropWeight, Multiset.map_cons, Multiset.sum_cons]
          simp only [propWeight] at hS_ant
          omega
        · refine ht vA vN fun χ hχ ↦ ?_
          rw [← Multiset.cons_erase hφ, Multiset.mem_cons] at hχ
          rcases hχ with rfl | hχ'
          · simp [hAnt A (by simp), hAnt B (by simp)]
          · exact hAnt χ (by simp [hχ'])
      | or A B =>
        refine SequentProves.orL
          (ih _ ?_ _ le_rfl fun vA vN hAnt ↦ ht vA vN fun χ hχ ↦ ?_)
          (ih _ ?_ _ le_rfl fun vA vN hAnt ↦ ht vA vN fun χ hχ ↦ ?_)
        · simp only [seqPropWeight, Multiset.map_cons, Multiset.sum_cons]
          simp only [propWeight] at hS_ant
          omega
        · rw [← Multiset.cons_erase hφ, Multiset.mem_cons] at hχ
          rcases hχ with rfl | hχ'
          · simp [hAnt A (by simp)]
          · exact hAnt χ (by simp [hχ'])
        · simp only [seqPropWeight, Multiset.map_cons, Multiset.sum_cons]
          simp only [propWeight] at hS_ant
          omega
        · rw [← Multiset.cons_erase hφ, Multiset.mem_cons] at hχ
          rcases hχ with rfl | hχ'
          · simp [hAnt B (by simp)]
          · exact hAnt χ (by simp [hχ'])
      | imp A B =>
        refine SequentProves.impL
          (ih _ ?_ _ le_rfl fun vA vN hAnt ↦ ?_)
          (ih _ ?_ _ le_rfl fun vA vN hAnt ↦ ht vA vN fun χ hχ ↦ ?_)
        · simp only [seqPropWeight, Multiset.map_cons, Multiset.sum_cons]
          simp only [propWeight] at hS_ant
          omega
        · by_cases hA : A.evalProp vA vN = true
          · exact ⟨A, by simp, hA⟩
          · have hAnt' : ∀ χ ∈ S.antecedent, χ.evalProp vA vN = true := fun χ hχ ↦ by
              rw [← Multiset.cons_erase hφ, Multiset.mem_cons] at hχ
              rcases hχ with rfl | hχ'
              · simp [Bool.eq_false_iff.mpr hA]
              · exact hAnt χ hχ'
            obtain ⟨ξ, hξ, hξt⟩ := ht vA vN hAnt'
            exact ⟨ξ, Multiset.mem_cons_of_mem hξ, hξt⟩
        · simp only [seqPropWeight, Multiset.map_cons, Multiset.sum_cons]
          simp only [propWeight] at hS_ant
          omega
        · rw [← Multiset.cons_erase hφ, Multiset.mem_cons] at hχ
          rcases hχ with rfl | hχ'
          · simp [hAnt B (by simp)]
          · exact hAnt χ (by simp [hχ'])
    · have hS_eq : S = ⟨S.antecedent, ψ ::ₘ S.succedent.erase ψ⟩ :=
        Sequent.ext rfl (Multiset.cons_erase hψ).symm
      have hsum_suc : (S.succedent.map propWeight).sum =
          propWeight ψ + ((S.succedent.erase ψ).map propWeight).sum := by
        conv_lhs => rw [← Multiset.cons_erase hψ, Multiset.map_cons, Multiset.sum_cons]
      have hS_suc : seqPropWeight S =
          (S.antecedent.map propWeight).sum +
            (propWeight ψ + ((S.succedent.erase ψ).map propWeight).sum) := by
        rw [seqPropWeight, hsum_suc]
      rw [hS_eq]
      cases ψ with
      | atom _ | bot | box _ | cond _ _ => simp [propWeight] at hψw
      | and A B =>
        refine SequentProves.andR
          (ih _ ?_ _ le_rfl fun vA vN hAnt ↦ ?_)
          (ih _ ?_ _ le_rfl fun vA vN hAnt ↦ ?_)
        · simp only [seqPropWeight, Multiset.map_cons, Multiset.sum_cons]
          simp only [propWeight] at hS_suc
          omega
        · obtain ⟨ξ, hξ, hξt⟩ := ht vA vN hAnt
          rw [← Multiset.cons_erase hψ, Multiset.mem_cons] at hξ
          rcases hξ with rfl | hξ'
          · simp only [Form.evalProp_and, Bool.and_eq_true] at hξt
            exact ⟨A, by simp, hξt.1⟩
          · exact ⟨ξ, Multiset.mem_cons_of_mem hξ', hξt⟩
        · simp only [seqPropWeight, Multiset.map_cons, Multiset.sum_cons]
          simp only [propWeight] at hS_suc
          omega
        · obtain ⟨ξ, hξ, hξt⟩ := ht vA vN hAnt
          rw [← Multiset.cons_erase hψ, Multiset.mem_cons] at hξ
          rcases hξ with rfl | hξ'
          · simp only [Form.evalProp_and, Bool.and_eq_true] at hξt
            exact ⟨B, by simp, hξt.2⟩
          · exact ⟨ξ, Multiset.mem_cons_of_mem hξ', hξt⟩
      | or A B =>
        refine SequentProves.orR (ih _ ?_ _ le_rfl fun vA vN hAnt ↦ ?_)
        · simp only [seqPropWeight, Multiset.map_cons, Multiset.sum_cons]
          simp only [propWeight] at hS_suc
          omega
        · obtain ⟨ξ, hξ, hξt⟩ := ht vA vN hAnt
          rw [← Multiset.cons_erase hψ, Multiset.mem_cons] at hξ
          rcases hξ with rfl | hξ'
          · simp only [Form.evalProp_or, Bool.or_eq_true] at hξt
            rcases hξt with hA | hB
            · exact ⟨A, by simp, hA⟩
            · exact ⟨B, by simp, hB⟩
          · exact ⟨ξ, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hξ'), hξt⟩
      | imp A B =>
        refine SequentProves.impR (ih _ ?_ _ le_rfl fun vA vN hAnt ↦ ?_)
        · simp only [seqPropWeight, Multiset.map_cons, Multiset.sum_cons]
          simp only [propWeight] at hS_suc
          omega
        · have hAnt' : ∀ χ ∈ S.antecedent, χ.evalProp vA vN = true :=
            fun χ hχ ↦ hAnt χ (Multiset.mem_cons_of_mem hχ)
          obtain ⟨ξ, hξ, hξt⟩ := ht vA vN hAnt'
          rw [← Multiset.cons_erase hψ, Multiset.mem_cons] at hξ
          rcases hξ with rfl | hξ'
          · have hA : A.evalProp vA vN = true := hAnt A (by simp)
            simp only [Form.evalProp_imp, hA, Bool.not_true, Bool.false_or] at hξt
            exact ⟨B, by simp, hξt⟩
          · exact ⟨ξ, Multiset.mem_cons_of_mem hξ', hξt⟩

/-- Every classical propositional tautology is derivable in every sequent calculus `G`. -/
theorem sequentProves_of_isTautology {α : Type u} {k : LogicKind} {G : SequentSystem k}
    {φ : Form α k} (h : φ.IsTautology) : SequentProves G ⟨0, {φ}⟩ :=
  sequentProves_of_isPropTautSequent _ _ le_rfl fun vA vN _ ↦ ⟨φ, by simp, h vA vN⟩

private theorem evalProp_toForm_iff {α : Type u} {k : LogicKind} (vA : α → Bool)
    (vN : Form α k → Bool) (S : Sequent α k) :
    S.toForm.evalProp vA vN = true ↔
      ((∀ φ ∈ S.antecedent, φ.evalProp vA vN = true) →
        ∃ ψ ∈ S.succedent, ψ.evalProp vA vN = true) := by
  simp only [Sequent.toForm_def, Form.evalProp_imp, Bool.or_eq_true, Bool.not_eq_true',
    Form.evalProp_conjList, Form.evalProp_disjList, List.any_eq_true, Multiset.mem_toList]
  by_cases hAnt : ∀ φ ∈ S.antecedent, φ.evalProp vA vN = true
  · have hall : (S.antecedent.toList.all fun φ ↦ φ.evalProp vA vN) = true :=
      List.all_eq_true.mpr fun φ hφ ↦ hAnt φ (Multiset.mem_toList.mp hφ)
    rw [hall]
    exact ⟨fun h _ ↦ h.resolve_left (by simp), fun h ↦ Or.inr (h hAnt)⟩
  · have hfa : (S.antecedent.toList.all fun φ ↦ φ.evalProp vA vN) = false := by
      by_contra hc
      have ht := Bool.eq_true_of_not_eq_false hc
      rw [List.all_eq_true] at ht
      exact hAnt fun φ hφ ↦ ht φ (Multiset.mem_toList.mpr hφ)
    rw [hfa]
    exact ⟨fun _ h ↦ absurd h hAnt, fun _ ↦ Or.inl rfl⟩

/-- Sequent provability of `S` is equivalent to sequent provability of `⇒ S.toForm`. -/
theorem sequentProves_iff_singleton_toForm {α : Type u} {k : LogicKind} {G : SequentSystem k}
    {S : Sequent α k} : SequentProves G S ↔ SequentProves G ⟨0, {S.toForm}⟩ := by
  classical
  constructor
  · intro h
    refine SequentProves.impR ?_
    have h1 : SequentProves G ⟨Multiset.ofList S.antecedent.toList + 0,
        Multiset.ofList S.succedent.toList + 0⟩ := by
      simpa [Multiset.coe_toList] using h
    have h2 : SequentProves G ⟨Multiset.ofList S.antecedent.toList + 0,
        {Form.disjList S.succedent.toList}⟩ := by
      simpa using SequentProves.disjList_right h1
    have h3 := SequentProves.conjList_left h2
    simpa [Sequent.toForm_def] using h3
  · intro h
    have h1 : SequentProves G ⟨{Form.conjList S.antecedent.toList},
        {Form.disjList S.succedent.toList}⟩ := by
      simpa [Sequent.toForm_def] using SequentProves.inv_impR h
    have hAnt : SequentProves G ⟨S.antecedent, {Form.conjList S.antecedent.toList}⟩ :=
      SequentProves.conjList_right fun φ hφ ↦ by
        rw [Multiset.mem_toList] at hφ
        have hid := SequentProves.id_form (G := G) φ (S.antecedent.erase φ) 0
        rwa [Multiset.cons_erase hφ] at hid
    have hSuc : SequentProves G ⟨{Form.disjList S.succedent.toList}, S.succedent⟩ :=
      SequentProves.disjList_left fun ψ hψ ↦ by
        rw [Multiset.mem_toList] at hψ
        have hid := SequentProves.id_form (G := G) ψ 0 (S.succedent.erase ψ)
        rwa [Multiset.cons_erase hψ] at hid
    exact SequentProves.cut_single (SequentProves.cut_single hAnt h1) hSuc

end PropositionalCompleteness

/-! ### Shared Soundness and Completeness Helpers -/

section SharedHelpers

private lemma hilbert_g3w_taut {α : Type u} {k : LogicKind} {L : Set (Form α k)} (hL : IsLogic L)
    (P : List (Sequent α k)) (C : Sequent α k)
    (hPrem : ∀ T ∈ P, T.toForm ∈ L)
    (hValid : ∀ vA vN, (∀ T ∈ P, T.toForm.evalProp vA vN = true) → C.toForm.evalProp vA vN = true) :
    C.toForm ∈ L := by
  have hTaut : ((Form.conjList (P.map Sequent.toForm)).imp C.toForm).IsTautology := by
    intro vA vN
    simp only [Form.evalProp_imp, Form.evalProp_conjList, Bool.or_eq_true, Bool.not_eq_true']
    by_cases hP : ∀ T ∈ P, T.toForm.evalProp vA vN = true
    · exact Or.inr (hValid vA vN hP)
    · push Not at hP
      obtain ⟨T, hT, hTf⟩ := hP
      left
      by_contra hc
      have hTall := List.all_eq_true.mp (Bool.eq_true_of_not_eq_false hc)
      have hTt := hTall T.toForm (List.mem_map_of_mem hT)
      simp [hTt] at hTf
  exact hL.mp (hL.conjList_intro fun χ hχ ↦ by
    rw [List.mem_map] at hχ; obtain ⟨T, hT, rfl⟩ := hχ; exact hPrem T hT) (hL.taut hTaut)

private lemma toForm_singleton_imp_mem {α : Type u} {k : LogicKind} {L : Set (Form α k)}
    (hL : IsLogic L) {φ ψ : Form α k} (h : (Sequent.mk {φ} {ψ}).toForm ∈ L) : φ.imp ψ ∈ L :=
  hL.mp h (hL.iff_left (hL.taut (Sequent.isTautology_toForm_singleton_left_imp φ ψ)))

private lemma toForm_singleton_right_mem {α : Type u} {k : LogicKind} {L : Set (Form α k)}
    (hL : IsLogic L) {φ : Form α k} (h : (Sequent.mk 0 {φ}).toForm ∈ L) : φ ∈ L :=
  hL.mp h (hL.iff_left (hL.taut (Sequent.isTautology_toForm_singleton_right φ)))

private lemma of_imp_toForm_singleton_mem {α : Type u} {k : LogicKind} {L : Set (Form α k)}
    (hL : IsLogic L) {φ ψ : Form α k} (h : φ.imp ψ ∈ L) : (Sequent.mk {φ} {ψ}).toForm ∈ L :=
  hL.mp h (hL.iff_right (hL.taut (Sequent.isTautology_toForm_singleton_left_imp φ ψ)))

private lemma of_mem_toForm_singleton_right {α : Type u} {k : LogicKind} {L : Set (Form α k)}
    (hL : IsLogic L) {φ : Form α k} (h : φ ∈ L) : (Sequent.mk 0 {φ}).toForm ∈ L :=
  hL.mp h (hL.iff_right (hL.taut (Sequent.isTautology_toForm_singleton_right φ)))

private lemma mem_conjList_imp_disjList_iff_toForm {α : Type u} {k : LogicKind}
    {L : Set (Form α k)} (hL : IsLogic L) (lI lJ : List (Form α k)) :
    (Form.conjList lI).imp (Form.disjList lJ) ∈ L ↔
      (Sequent.mk (Multiset.ofList lI) (Multiset.ofList lJ)).toForm ∈ L := by
  have ht := Sequent.isTautology_toForm_iff_lists
    (S := Sequent.mk (Multiset.ofList lI) (Multiset.ofList lJ)) (l₁ := lI) (l₂ := lJ) rfl rfl
  exact ⟨fun h ↦ hL.mp h (hL.iff_left (hL.taut ht)),
    fun h ↦ hL.mp h (hL.iff_right (hL.taut ht))⟩

private lemma mem_conjList_imp_singleton_iff_toForm {α : Type u} {k : LogicKind}
    {L : Set (Form α k)} (hL : IsLogic L) (lI : List (Form α k)) (ψ : Form α k) :
    (Form.conjList lI).imp ψ ∈ L ↔
      (Sequent.mk (Multiset.ofList lI) {ψ}).toForm ∈ L := by
  have ht : (((Form.conjList lI).imp ψ).iff
      ((Form.conjList lI).imp (Form.disjList [ψ]))).IsTautology := fun vA vN ↦ by
    simp only [Form.evalProp_iff, Form.evalProp_imp, Form.evalProp_disjList, List.any_cons,
      List.any_nil, Bool.or_false]
    cases (Form.conjList lI).evalProp vA vN <;> cases ψ.evalProp vA vN <;> rfl
  have heq : (Sequent.mk (Multiset.ofList lI) (Multiset.ofList [ψ])).toForm =
      (Sequent.mk (Multiset.ofList lI) {ψ}).toForm := by simp
  rw [← heq, ← mem_conjList_imp_disjList_iff_toForm hL lI [ψ]]
  exact ⟨fun h ↦ hL.mp h (hL.iff_left (hL.taut ht)),
    fun h ↦ hL.mp h (hL.iff_right (hL.taut ht))⟩

private lemma sequent_eval_ax {α : Type u} {k : LogicKind} (vA : α → Bool) (vN : Form α k → Bool)
    (a : α) (Γ Δ : Multiset (Form α k)) :
    (Sequent.mk (.atom a ::ₘ Γ) (.atom a ::ₘ Δ)).toForm.evalProp vA vN = true := by
  rw [evalProp_toForm_iff]
  intro hAnt
  exact ⟨.atom a, by simp, hAnt (.atom a) (by simp)⟩

private lemma sequent_eval_botL {α : Type u} {k : LogicKind} (vA : α → Bool) (vN : Form α k → Bool)
    (Γ Δ : Multiset (Form α k)) :
    (Sequent.mk (.bot ::ₘ Γ) Δ).toForm.evalProp vA vN = true := by
  rw [evalProp_toForm_iff]
  intro hAnt
  have h := hAnt .bot (by simp)
  simp at h

private lemma sequent_eval_andL {α : Type u} {k : LogicKind} (vA : α → Bool) (vN : Form α k → Bool)
    {A B : Form α k} {Γ Δ : Multiset (Form α k)}
    (h : (Sequent.mk (A ::ₘ B ::ₘ Γ) Δ).toForm.evalProp vA vN = true) :
    (Sequent.mk (A.and B ::ₘ Γ) Δ).toForm.evalProp vA vN = true := by
  rw [evalProp_toForm_iff] at h ⊢
  intro hAnt
  have hAB := hAnt (A.and B) (by simp)
  simp only [Form.evalProp_and, Bool.and_eq_true] at hAB
  refine h fun χ hχ ↦ ?_
  simp only [Multiset.mem_cons] at hχ
  rcases hχ with rfl | rfl | hm
  · exact hAB.1
  · exact hAB.2
  · exact hAnt χ (Multiset.mem_cons_of_mem hm)

private lemma sequent_eval_andR {α : Type u} {k : LogicKind} (vA : α → Bool) (vN : Form α k → Bool)
    {A B : Form α k} {Γ Δ : Multiset (Form α k)}
    (h₁ : (Sequent.mk Γ (A ::ₘ Δ)).toForm.evalProp vA vN = true)
    (h₂ : (Sequent.mk Γ (B ::ₘ Δ)).toForm.evalProp vA vN = true) :
    (Sequent.mk Γ (A.and B ::ₘ Δ)).toForm.evalProp vA vN = true := by
  rw [evalProp_toForm_iff] at h₁ h₂ ⊢
  intro hAnt
  obtain ⟨ξ₁, hξ₁, hξ₁t⟩ := h₁ hAnt
  obtain ⟨ξ₂, hξ₂, hξ₂t⟩ := h₂ hAnt
  rcases Multiset.mem_cons.mp hξ₁ with hEq₁ | hξ₁'
  · rcases Multiset.mem_cons.mp hξ₂ with hEq₂ | hξ₂'
    · exact ⟨A.and B, by simp, by simp [hEq₁ ▸ hξ₁t, hEq₂ ▸ hξ₂t]⟩
    · exact ⟨ξ₂, Multiset.mem_cons_of_mem hξ₂', hξ₂t⟩
  · exact ⟨ξ₁, Multiset.mem_cons_of_mem hξ₁', hξ₁t⟩

private lemma sequent_eval_orL {α : Type u} {k : LogicKind} (vA : α → Bool) (vN : Form α k → Bool)
    {A B : Form α k} {Γ Δ : Multiset (Form α k)}
    (h₁ : (Sequent.mk (A ::ₘ Γ) Δ).toForm.evalProp vA vN = true)
    (h₂ : (Sequent.mk (B ::ₘ Γ) Δ).toForm.evalProp vA vN = true) :
    (Sequent.mk (A.or B ::ₘ Γ) Δ).toForm.evalProp vA vN = true := by
  rw [evalProp_toForm_iff] at h₁ h₂ ⊢
  intro hAnt
  have hAB := hAnt (A.or B) (by simp)
  simp only [Form.evalProp_or, Bool.or_eq_true] at hAB
  rcases hAB with hA | hB
  · refine h₁ fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim (· ▸ hA)
      fun hm ↦ hAnt χ (Multiset.mem_cons_of_mem hm)
  · refine h₂ fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim (· ▸ hB)
      fun hm ↦ hAnt χ (Multiset.mem_cons_of_mem hm)

private lemma sequent_eval_orR {α : Type u} {k : LogicKind} (vA : α → Bool) (vN : Form α k → Bool)
    {A B : Form α k} {Γ Δ : Multiset (Form α k)}
    (h : (Sequent.mk Γ (A ::ₘ B ::ₘ Δ)).toForm.evalProp vA vN = true) :
    (Sequent.mk Γ (A.or B ::ₘ Δ)).toForm.evalProp vA vN = true := by
  rw [evalProp_toForm_iff] at h ⊢
  intro hAnt
  obtain ⟨ξ, hξ, hξt⟩ := h hAnt
  simp only [Multiset.mem_cons] at hξ
  rcases hξ with hEq | hEq | hm
  · exact ⟨A.or B, by simp, by simp [hEq ▸ hξt]⟩
  · exact ⟨A.or B, by simp, by simp [hEq ▸ hξt]⟩
  · exact ⟨ξ, Multiset.mem_cons_of_mem hm, hξt⟩

private lemma sequent_eval_impL {α : Type u} {k : LogicKind} (vA : α → Bool) (vN : Form α k → Bool)
    {A B : Form α k} {Γ Δ : Multiset (Form α k)}
    (h₁ : (Sequent.mk Γ (A ::ₘ Δ)).toForm.evalProp vA vN = true)
    (h₂ : (Sequent.mk (B ::ₘ Γ) Δ).toForm.evalProp vA vN = true) :
    (Sequent.mk (A.imp B ::ₘ Γ) Δ).toForm.evalProp vA vN = true := by
  rw [evalProp_toForm_iff] at h₁ h₂ ⊢
  intro hAnt
  have hAB := hAnt (A.imp B) (by simp)
  have hAnt' : ∀ χ ∈ Γ, χ.evalProp vA vN = true := fun χ hχ ↦ hAnt χ (Multiset.mem_cons_of_mem hχ)
  obtain ⟨ξ, hξ, hξt⟩ := h₁ hAnt'
  rcases Multiset.mem_cons.mp hξ with rfl | hξ'
  · simp only [Form.evalProp_imp, hξt, Bool.not_true, Bool.false_or] at hAB
    refine h₂ fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim (· ▸ hAB) (fun hm ↦ hAnt' χ hm)
  · exact ⟨ξ, hξ', hξt⟩

private lemma sequent_eval_impR {α : Type u} {k : LogicKind} (vA : α → Bool) (vN : Form α k → Bool)
    {A B : Form α k} {Γ Δ : Multiset (Form α k)}
    (h : (Sequent.mk (A ::ₘ Γ) (B ::ₘ Δ)).toForm.evalProp vA vN = true) :
    (Sequent.mk Γ (A.imp B ::ₘ Δ)).toForm.evalProp vA vN = true := by
  rw [evalProp_toForm_iff] at h ⊢
  intro hAnt
  by_cases hA : A.evalProp vA vN = true
  · obtain ⟨ξ, hξ, hξt⟩ := h fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim (· ▸ hA) (hAnt χ)
    rcases Multiset.mem_cons.mp hξ with hEq | hξ'
    · exact ⟨A.imp B, by simp, by simp [hEq ▸ hξt]⟩
    · exact ⟨ξ, Multiset.mem_cons_of_mem hξ', hξt⟩
  · exact ⟨A.imp B, by simp, by simp [Bool.eq_false_iff.mpr hA]⟩

private lemma sequent_eval_weakL {α : Type u} {k : LogicKind} (vA : α → Bool) (vN : Form α k → Bool)
    {φ : Form α k} {Γ Δ : Multiset (Form α k)}
    (h : (Sequent.mk Γ Δ).toForm.evalProp vA vN = true) :
    (Sequent.mk (φ ::ₘ Γ) Δ).toForm.evalProp vA vN = true := by
  rw [evalProp_toForm_iff] at h ⊢
  exact fun hAnt ↦ h fun χ hχ ↦ hAnt χ (Multiset.mem_cons_of_mem hχ)

private lemma sequent_eval_weakR {α : Type u} {k : LogicKind} (vA : α → Bool) (vN : Form α k → Bool)
    {φ : Form α k} {Γ Δ : Multiset (Form α k)}
    (h : (Sequent.mk Γ Δ).toForm.evalProp vA vN = true) :
    (Sequent.mk Γ (φ ::ₘ Δ)).toForm.evalProp vA vN = true := by
  rw [evalProp_toForm_iff] at h ⊢
  intro hAnt
  obtain ⟨ξ, hξ, hξt⟩ := h hAnt
  exact ⟨ξ, Multiset.mem_cons_of_mem hξ, hξt⟩

private lemma sequent_iff_proves_sides {α : Type u} {k : LogicKind} {G : SequentSystem k}
    {φ ψ : Form α k} (h : SequentProves G ⟨0, {φ.iff ψ}⟩) :
    SequentProves G ⟨{φ}, {ψ}⟩ ∧ SequentProves G ⟨{ψ}, {φ}⟩ := by
  rw [Form.iff_def] at h
  exact ⟨SequentProves.inv_impR (SequentProves.inv_andR_left h),
    SequentProves.inv_impR (SequentProves.inv_andR_right h)⟩

private lemma multiset_ofList_pair {β : Type*} (a b : β) :
    Multiset.ofList [a, b] = a ::ₘ {b} := by
  rw [← Multiset.cons_coe, Multiset.coe_singleton]

end SharedHelpers

/-! ### Modal Soundness and Completeness -/

section ModalSoundnessCompleteness

private lemma modal_hasRuleM_imp {G : SequentSystem .modal} (h : G.hasRuleM = true) :
    G.toModalLogic.hasM = true := by cases G <;> revert h <;> decide
private lemma modal_hasRuleN_imp {G : SequentSystem .modal} (h : G.hasRuleN = true) :
    G.toModalLogic.hasN = true := by cases G <;> revert h <;> decide
private lemma modal_hasRuleMC_imp {G : SequentSystem .modal} (h : G.hasRuleMC = true) :
    G.toModalLogic.hasM = true ∧ G.toModalLogic.hasC = true := by
  cases G <;> revert h <;> decide
private lemma modal_hasRuleEC_imp {G : SequentSystem .modal} (h : G.hasRuleEC = true) :
    G.toModalLogic.hasC = true := by cases G <;> revert h <;> decide
private lemma modal_hasRuleNW_imp {G : SequentSystem .modal} (h : G.hasRuleNW = true) :
    G.toModalLogic.hasN = true := by cases G <;> revert h <;> decide

private lemma sequentDeriv_sound_modal_aux {α : Type u} {G : SequentSystem .modal} :
    ∀ (n : ℕ) {S : Sequent α .modal} (d : SequentDeriv G S), d.height ≤ n →
      ModalHilbertProves G.toModalLogic S.toForm := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S d hd
    have hLog := isLogic_modalHilbertSet (α := α) G.toModalLogic
    cases d with
    | ax a Γ Δ =>
      exact hilbert_g3w_taut hLog [] _ (fun _ h ↦ False.elim (List.not_mem_nil h))
        fun vA vN _ ↦ sequent_eval_ax vA vN a Γ Δ
    | botL Γ Δ =>
      exact hilbert_g3w_taut hLog [] _ (fun _ h ↦ False.elim (List.not_mem_nil h))
        fun vA vN _ ↦ sequent_eval_botL vA vN Γ Δ
    | andL φ ψ Γ Δ d₁ =>
      have h1 := ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl
      exact hilbert_g3w_taut hLog [⟨φ ::ₘ ψ ::ₘ Γ, Δ⟩] _
        (fun T hT ↦ by rcases List.mem_singleton.mp hT with rfl; exact h1)
        fun vA vN hP ↦ sequent_eval_andL vA vN (hP _ List.mem_cons_self)
    | andR φ ψ Γ Δ d₁ d₂ =>
      have hh : d₁.height < n ∧ d₂.height < n := by
        have : 1 + max d₁.height d₂.height ≤ n := hd; omega
      have h1 := ih d₁.height hh.1 d₁ le_rfl
      have h2 := ih d₂.height hh.2 d₂ le_rfl
      exact hilbert_g3w_taut hLog [⟨Γ, φ ::ₘ Δ⟩, ⟨Γ, ψ ::ₘ Δ⟩] _
        (fun T hT ↦ by
          rcases List.mem_cons.mp hT with rfl | hT'
          · exact h1
          · rcases List.mem_singleton.mp hT' with rfl; exact h2)
        fun vA vN hP ↦ sequent_eval_andR vA vN
          (hP _ List.mem_cons_self) (hP _ (List.mem_cons_of_mem _ List.mem_cons_self))
    | orL φ ψ Γ Δ d₁ d₂ =>
      have hh : d₁.height < n ∧ d₂.height < n := by
        have : 1 + max d₁.height d₂.height ≤ n := hd; omega
      have h1 := ih d₁.height hh.1 d₁ le_rfl
      have h2 := ih d₂.height hh.2 d₂ le_rfl
      exact hilbert_g3w_taut hLog [⟨φ ::ₘ Γ, Δ⟩, ⟨ψ ::ₘ Γ, Δ⟩] _
        (fun T hT ↦ by
          rcases List.mem_cons.mp hT with rfl | hT'
          · exact h1
          · rcases List.mem_singleton.mp hT' with rfl; exact h2)
        fun vA vN hP ↦ sequent_eval_orL vA vN
          (hP _ List.mem_cons_self) (hP _ (List.mem_cons_of_mem _ List.mem_cons_self))
    | orR φ ψ Γ Δ d₁ =>
      have h1 := ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl
      exact hilbert_g3w_taut hLog [⟨Γ, φ ::ₘ ψ ::ₘ Δ⟩] _
        (fun T hT ↦ by rcases List.mem_singleton.mp hT with rfl; exact h1)
        fun vA vN hP ↦ sequent_eval_orR vA vN (hP _ List.mem_cons_self)
    | impL φ ψ Γ Δ d₁ d₂ =>
      have hh : d₁.height < n ∧ d₂.height < n := by
        have : 1 + max d₁.height d₂.height ≤ n := hd; omega
      have h1 := ih d₁.height hh.1 d₁ le_rfl
      have h2 := ih d₂.height hh.2 d₂ le_rfl
      exact hilbert_g3w_taut hLog [⟨Γ, φ ::ₘ Δ⟩, ⟨ψ ::ₘ Γ, Δ⟩] _
        (fun T hT ↦ by
          rcases List.mem_cons.mp hT with rfl | hT'
          · exact h1
          · rcases List.mem_singleton.mp hT' with rfl; exact h2)
        fun vA vN hP ↦ sequent_eval_impL vA vN
          (hP _ List.mem_cons_self) (hP _ (List.mem_cons_of_mem _ List.mem_cons_self))
    | impR φ ψ Γ Δ d₁ =>
      have h1 := ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl
      exact hilbert_g3w_taut hLog [⟨φ ::ₘ Γ, ψ ::ₘ Δ⟩] _
        (fun T hT ↦ by rcases List.mem_singleton.mp hT with rfl; exact h1)
        fun vA vN hP ↦ sequent_eval_impR vA vN (hP _ List.mem_cons_self)
    | weakL _ φ Γ Δ d₁ =>
      have h1 := ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl
      exact hilbert_g3w_taut hLog [⟨Γ, Δ⟩] _
        (fun T hT ↦ by rcases List.mem_singleton.mp hT with rfl; exact h1)
        fun vA vN hP ↦ sequent_eval_weakL vA vN (hP _ List.mem_cons_self)
    | weakR _ φ Γ Δ d₁ =>
      have h1 := ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl
      exact hilbert_g3w_taut hLog [⟨Γ, Δ⟩] _
        (fun T hT ↦ by rcases List.mem_singleton.mp hT with rfl; exact h1)
        fun vA vN hP ↦ sequent_eval_weakR vA vN (hP _ List.mem_cons_self)
    | ruleE _ φ ψ d₁ d₂ =>
      have hh : d₁.height < n ∧ d₂.height < n := by
        have : 1 + max d₁.height d₂.height ≤ n := hd; omega
      have h₁ := toForm_singleton_imp_mem hLog (ih d₁.height hh.1 d₁ le_rfl)
      have h₂ := toForm_singleton_imp_mem hLog (ih d₂.height hh.2 d₂ le_rfl)
      exact of_imp_toForm_singleton_mem hLog
        (ModalHilbertProves.ruleE_imp (hLog.iff_intro h₁ h₂))
    | ruleM hM φ ψ d₁ =>
      have h₁ := toForm_singleton_imp_mem hLog
        (ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl)
      exact of_imp_toForm_singleton_mem hLog
        (ModalHilbertProves.ruleM_imp (modal_hasRuleM_imp hM) h₁)
    | ruleN hN ψ d₁ =>
      have h₁ := toForm_singleton_right_mem hLog
        (ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl)
      exact of_mem_toForm_singleton_right hLog
        (ModalHilbertProves.axN_of_proves (modal_hasRuleN_imp hN) h₁)
    | ruleMC hMC l hl ψ d₁ =>
      have ⟨hM, hC⟩ := modal_hasRuleMC_imp hMC
      have himp₁ := (mem_conjList_imp_singleton_iff_toForm hLog l ψ).mpr
        (ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl)
      exact (mem_conjList_imp_singleton_iff_toForm hLog (l.map Form.box) ψ.box).mp
        (ModalHilbertProves.ruleMC_conjList hM hC hl himp₁)
    | ruleEC hEC l hl ψ Γ₀ Δ₀ d₁ ds =>
      have hC := modal_hasRuleEC_imp hEC
      have hd_bound : 1 + max d₁.height
          (SequentDeriv.listMax l fun x hx ↦ (ds x hx).height) ≤ n := hd
      have himp₁ := (mem_conjList_imp_singleton_iff_toForm hLog l ψ).mpr
        (ih d₁.height (by omega) d₁ le_rfl)
      have himp₂ : ModalHilbertProves G.toModalLogic (ψ.imp (Form.conjList l)) :=
        hLog.imp_conjList fun φ hφ ↦
          have hle := SequentDeriv.le_listMax (f := fun x hx ↦ (ds x hx).height) hφ
          toForm_singleton_imp_mem hLog (ih (ds φ hφ).height (by omega) (ds φ hφ) le_rfl)
      have hbox : ModalHilbertProves G.toModalLogic
          ((Form.conjList (l.map Form.box)).imp ψ.box) :=
        hLog.imp_trans (ModalHilbertProves.conjList_box_imp hC hl)
          (ModalHilbertProves.ruleE_imp (hLog.iff_intro himp₁ himp₂))
      refine hLog.mp hbox (hLog.taut fun vA vN ↦ ?_)
      simp only [Form.evalProp_imp, Bool.or_eq_true, Bool.not_eq_true', evalProp_toForm_iff]
      by_cases hboxT : ((Form.conjList (l.map Form.box)).imp ψ.box).evalProp vA vN = true
      · right
        intro hAnt
        simp only [Form.evalProp_imp, Form.evalProp_conjList, Bool.or_eq_true,
          Bool.not_eq_true'] at hboxT
        rcases hboxT with hF | hψT
        · exfalso
          have hall : ((l.map Form.box).all fun φ ↦ φ.evalProp vA vN) = true :=
            List.all_eq_true.mpr fun φ hφ ↦
              hAnt φ (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hφ)))
          rw [hall] at hF
          cases hF
        · exact ⟨ψ.box, by simp, hψT⟩
      · left; exact Bool.eq_false_iff.mpr hboxT
    | ruleNW hNW ψ Γ₀ Δ₀ d₁ =>
      have hN := modal_hasRuleNW_imp hNW
      have hbx := ModalHilbertProves.axN_of_proves hN
        (toForm_singleton_right_mem hLog
          (ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl))
      refine hLog.mp hbx (hLog.taut fun vA vN ↦ ?_)
      simp only [Form.evalProp_imp, Bool.or_eq_true, Bool.not_eq_true', evalProp_toForm_iff]
      cases hψ : ψ.box.evalProp vA vN with
      | false => left; rfl
      | true => right; intro _; exact ⟨ψ.box, by simp, hψ⟩

/-- Soundness of modal sequent calculi: $G \vdash S$ implies $L_G \vdash S^{\mathrm{form}}$. -/
theorem sequentProves_sound_modal {α : Type u} {G : SequentSystem .modal}
    {S : Sequent α .modal} (h : SequentProves G S) :
    ModalHilbertProves G.toModalLogic S.toForm :=
  h.elim fun d ↦ sequentDeriv_sound_modal_aux d.height d le_rfl

private lemma modalHilbertDeriv_complete {α : Type u} {G : SequentSystem .modal}
    {φ : Form α .modal} (d : ModalHilbertDeriv G.toModalLogic φ) :
    SequentProves G ⟨0, {φ}⟩ := by
  induction d with
  | taut h => exact sequentProves_of_isTautology h
  | mp _ _ ih₁ ih₂ => exact SequentProves.cut_mp ih₁ ih₂
  | @ruleE ψ χ _ ih =>
    obtain ⟨h₁, h₂⟩ := sequent_iff_proves_sides ih
    have hlr : SequentProves G ⟨{ψ.box}, {χ.box}⟩ := by
      cases G with
      | GE | GEN => exact SequentProves.ruleE rfl h₁ h₂
      | GM | GMN => exact SequentProves.ruleM rfl h₁
      | GMC | GK => exact SequentProves.ruleMC rfl [ψ] (by simp) h₁
      | GEC | GECN =>
        simpa using SequentProves.ruleEC rfl [ψ] (by simp) 0 0 h₁ fun ξ hξ ↦ by
          rcases List.mem_singleton.mp hξ with rfl; exact h₂
    have hrl : SequentProves G ⟨{χ.box}, {ψ.box}⟩ := by
      cases G with
      | GE | GEN => exact SequentProves.ruleE rfl h₂ h₁
      | GM | GMN => exact SequentProves.ruleM rfl h₂
      | GMC | GK => exact SequentProves.ruleMC rfl [χ] (by simp) h₂
      | GEC | GECN =>
        simpa using SequentProves.ruleEC rfl [χ] (by simp) 0 0 h₂ fun ξ hξ ↦ by
          rcases List.mem_singleton.mp hξ with rfl; exact h₁
    rw [Form.iff_def]
    exact SequentProves.andR (SequentProves.impR hlr) (SequentProves.impR hrl)
  | axM hL ψ χ =>
    have hψ : SequentProves G ⟨{ψ.and χ}, {ψ}⟩ :=
      SequentProves.andL (SequentProves.id_form ψ {χ} 0)
    have hχ : SequentProves G ⟨{ψ.and χ}, {χ}⟩ :=
      SequentProves.andL (SequentProves.weaken_cons_left ψ (SequentProves.id_singleton χ))
    have hp₁ : SequentProves G ⟨{(ψ.and χ).box}, {ψ.box}⟩ := by
      cases G <;> simp at hL
      · exact SequentProves.ruleM rfl hψ
      · exact SequentProves.ruleM rfl hψ
      · exact SequentProves.ruleMC rfl [ψ.and χ] (by simp) hψ
      · exact SequentProves.ruleMC rfl [ψ.and χ] (by simp) hψ
    have hp₂ : SequentProves G ⟨{(ψ.and χ).box}, {χ.box}⟩ := by
      cases G <;> simp at hL
      · exact SequentProves.ruleM rfl hχ
      · exact SequentProves.ruleM rfl hχ
      · exact SequentProves.ruleMC rfl [ψ.and χ] (by simp) hχ
      · exact SequentProves.ruleMC rfl [ψ.and χ] (by simp) hχ
    exact SequentProves.impR (SequentProves.andR hp₁ hp₂)
  | axC hL ψ χ =>
    have hAnd : SequentProves G ⟨Multiset.ofList [ψ, χ], {(ψ.and χ)}⟩ := by
      have hid₁ : SequentProves G ⟨ψ ::ₘ {χ}, {ψ}⟩ := SequentProves.id_form ψ {χ} 0
      have hid₂ : SequentProves G ⟨ψ ::ₘ {χ}, {χ}⟩ :=
        SequentProves.weaken_cons_left ψ (SequentProves.id_singleton χ)
      rw [multiset_ofList_pair]
      exact SequentProves.andR hid₁ hid₂
    have hbox : SequentProves G ⟨{ψ.box, χ.box}, {(ψ.and χ).box}⟩ := by
      rw [Multiset.insert_eq_cons]
      cases G <;> simp at hL
      · simpa [multiset_ofList_pair] using SequentProves.ruleMC (G := .GMC) rfl [ψ, χ]
          (by simp) hAnd
      · simpa [multiset_ofList_pair] using SequentProves.ruleMC (G := .GK) rfl [ψ, χ]
          (by simp) hAnd
      · have hψ : SequentProves .GEC ⟨{ψ.and χ}, {ψ}⟩ :=
          SequentProves.andL (SequentProves.id_form ψ {χ} 0)
        have hχ : SequentProves .GEC ⟨{ψ.and χ}, {χ}⟩ :=
          SequentProves.andL (SequentProves.weaken_cons_left ψ (SequentProves.id_singleton χ))
        simpa [multiset_ofList_pair] using SequentProves.ruleEC (G := .GEC) rfl [ψ, χ]
          (by simp) 0 0 hAnd fun ξ hξ ↦ by
            rcases List.mem_cons.mp hξ with rfl | hξ'
            · exact hψ
            · rcases List.mem_singleton.mp hξ' with rfl; exact hχ
      · have hψ : SequentProves .GECN ⟨{ψ.and χ}, {ψ}⟩ :=
          SequentProves.andL (SequentProves.id_form ψ {χ} 0)
        have hχ : SequentProves .GECN ⟨{ψ.and χ}, {χ}⟩ :=
          SequentProves.andL (SequentProves.weaken_cons_left ψ (SequentProves.id_singleton χ))
        simpa [multiset_ofList_pair] using SequentProves.ruleEC (G := .GECN) rfl [ψ, χ]
          (by simp) 0 0 hAnd fun ξ hξ ↦ by
            rcases List.mem_cons.mp hξ with rfl | hξ'
            · exact hψ
            · rcases List.mem_singleton.mp hξ' with rfl; exact hχ
    exact SequentProves.impR (SequentProves.andL hbox)
  | axN hL =>
    have ht : SequentProves (α := α) G ⟨0, {Form.top}⟩ := SequentProves.top_right 0 0
    cases G <;> simp at hL
    · exact SequentProves.ruleN rfl ht
    · exact SequentProves.ruleN rfl ht
    · exact SequentProves.ruleN rfl ht
    · exact SequentProves.ruleNW rfl 0 0 ht

/-- Completeness of modal sequent calculi: $L_G \vdash \varphi$ implies
$G \vdash (\, \Rightarrow \varphi)$. -/
theorem modalHilbertProves_complete {α : Type u} {G : SequentSystem .modal}
    {φ : Form α .modal} (h : ModalHilbertProves G.toModalLogic φ) :
    SequentProves G ⟨0, {φ}⟩ :=
  h.elim fun d ↦ modalHilbertDeriv_complete d

/-- Equivalence of modal sequent provability and Hilbert provability for arbitrary sequents. -/
theorem sequentProves_iff_modalHilbertProves {α : Type u} {G : SequentSystem .modal}
    {S : Sequent α .modal} : SequentProves G S ↔ ModalHilbertProves G.toModalLogic S.toForm :=
  ⟨sequentProves_sound_modal,
    fun h ↦ sequentProves_iff_singleton_toForm.mpr (modalHilbertProves_complete h)⟩

/-- Equivalence of modal sequent provability `G ⊢ ⇒ φ` and Hilbert provability `L_G ⊢ φ`. -/
theorem sequentProves_singleton_iff_modalHilbertProves {α : Type u} {G : SequentSystem .modal}
    {φ : Form α .modal} : SequentProves G ⟨0, {φ}⟩ ↔ ModalHilbertProves G.toModalLogic φ := by
  have hLog := isLogic_modalHilbertSet (α := α) G.toModalLogic
  rw [sequentProves_iff_modalHilbertProves]
  exact ⟨fun h ↦ toForm_singleton_right_mem hLog h, fun h ↦ of_mem_toForm_singleton_right hLog h⟩

end ModalSoundnessCompleteness

/-! ### Conditional Soundness and Completeness -/

section CondSoundnessCompleteness

private lemma cond_hasRuleCM_imp {G : SequentSystem .conditional} (h : G.hasRuleCM = true) :
    G.toCondLogic.hasCM = true := by cases G <;> revert h <;> decide
private lemma cond_hasRuleCMC_imp {G : SequentSystem .conditional} (h : G.hasRuleCMC = true) :
    G.toCondLogic.hasCM = true ∧ G.toCondLogic.hasCC = true := by
  cases G <;> revert h <;> decide
private lemma cond_hasRuleCN_imp {G : SequentSystem .conditional} (h : G.hasRuleCN = true) :
    G.toCondLogic.hasCN = true := by cases G <;> revert h <;> decide
private lemma cond_hasRuleCKID_imp {G : SequentSystem .conditional} (h : G.hasRuleCKID = true) :
    G.toCondLogic.hasCM = true ∧ G.toCondLogic.hasCC = true ∧
      G.toCondLogic.hasCN = true ∧ G.toCondLogic.hasID = true := by
  cases G <;> revert h <;> decide
private lemma cond_hasRuleCKCEM_imp {G : SequentSystem .conditional} (h : G.hasRuleCKCEM = true) :
    G.toCondLogic.hasCM = true ∧ G.toCondLogic.hasCC = true ∧
      G.toCondLogic.hasCN = true ∧ G.toCondLogic.hasCEM = true := by
  cases G <;> revert h <;> decide
private lemma cond_hasRuleCKCEMID_imp {G : SequentSystem .conditional}
    (h : G.hasRuleCKCEMID = true) :
    G.toCondLogic.hasCM = true ∧ G.toCondLogic.hasCC = true ∧ G.toCondLogic.hasCN = true ∧
      G.toCondLogic.hasCEM = true ∧ G.toCondLogic.hasID = true := by
  cases G <;> revert h <;> decide

private lemma sequentDeriv_sound_cond_aux {α : Type u} {G : SequentSystem .conditional} :
    ∀ (n : ℕ) {S : Sequent α .conditional} (d : SequentDeriv G S), d.height ≤ n →
      CondHilbertProves G.toCondLogic S.toForm := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S d hd
    have hLog := isLogic_condHilbertSet (α := α) G.toCondLogic
    cases d with
    | ax a Γ Δ =>
      exact hilbert_g3w_taut hLog [] _ (fun _ h ↦ False.elim (List.not_mem_nil h))
        fun vA vN _ ↦ sequent_eval_ax vA vN a Γ Δ
    | botL Γ Δ =>
      exact hilbert_g3w_taut hLog [] _ (fun _ h ↦ False.elim (List.not_mem_nil h))
        fun vA vN _ ↦ sequent_eval_botL vA vN Γ Δ
    | andL φ ψ Γ Δ d₁ =>
      have h1 := ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl
      exact hilbert_g3w_taut hLog [⟨φ ::ₘ ψ ::ₘ Γ, Δ⟩] _
        (fun T hT ↦ by rcases List.mem_singleton.mp hT with rfl; exact h1)
        fun vA vN hP ↦ sequent_eval_andL vA vN (hP _ List.mem_cons_self)
    | andR φ ψ Γ Δ d₁ d₂ =>
      have hh : d₁.height < n ∧ d₂.height < n := by
        have : 1 + max d₁.height d₂.height ≤ n := hd; omega
      have h1 := ih d₁.height hh.1 d₁ le_rfl
      have h2 := ih d₂.height hh.2 d₂ le_rfl
      exact hilbert_g3w_taut hLog [⟨Γ, φ ::ₘ Δ⟩, ⟨Γ, ψ ::ₘ Δ⟩] _
        (fun T hT ↦ by
          rcases List.mem_cons.mp hT with rfl | hT'
          · exact h1
          · rcases List.mem_singleton.mp hT' with rfl; exact h2)
        fun vA vN hP ↦ sequent_eval_andR vA vN
          (hP _ List.mem_cons_self) (hP _ (List.mem_cons_of_mem _ List.mem_cons_self))
    | orL φ ψ Γ Δ d₁ d₂ =>
      have hh : d₁.height < n ∧ d₂.height < n := by
        have : 1 + max d₁.height d₂.height ≤ n := hd; omega
      have h1 := ih d₁.height hh.1 d₁ le_rfl
      have h2 := ih d₂.height hh.2 d₂ le_rfl
      exact hilbert_g3w_taut hLog [⟨φ ::ₘ Γ, Δ⟩, ⟨ψ ::ₘ Γ, Δ⟩] _
        (fun T hT ↦ by
          rcases List.mem_cons.mp hT with rfl | hT'
          · exact h1
          · rcases List.mem_singleton.mp hT' with rfl; exact h2)
        fun vA vN hP ↦ sequent_eval_orL vA vN
          (hP _ List.mem_cons_self) (hP _ (List.mem_cons_of_mem _ List.mem_cons_self))
    | orR φ ψ Γ Δ d₁ =>
      have h1 := ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl
      exact hilbert_g3w_taut hLog [⟨Γ, φ ::ₘ ψ ::ₘ Δ⟩] _
        (fun T hT ↦ by rcases List.mem_singleton.mp hT with rfl; exact h1)
        fun vA vN hP ↦ sequent_eval_orR vA vN (hP _ List.mem_cons_self)
    | impL φ ψ Γ Δ d₁ d₂ =>
      have hh : d₁.height < n ∧ d₂.height < n := by
        have : 1 + max d₁.height d₂.height ≤ n := hd; omega
      have h1 := ih d₁.height hh.1 d₁ le_rfl
      have h2 := ih d₂.height hh.2 d₂ le_rfl
      exact hilbert_g3w_taut hLog [⟨Γ, φ ::ₘ Δ⟩, ⟨ψ ::ₘ Γ, Δ⟩] _
        (fun T hT ↦ by
          rcases List.mem_cons.mp hT with rfl | hT'
          · exact h1
          · rcases List.mem_singleton.mp hT' with rfl; exact h2)
        fun vA vN hP ↦ sequent_eval_impL vA vN
          (hP _ List.mem_cons_self) (hP _ (List.mem_cons_of_mem _ List.mem_cons_self))
    | impR φ ψ Γ Δ d₁ =>
      have h1 := ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl
      exact hilbert_g3w_taut hLog [⟨φ ::ₘ Γ, ψ ::ₘ Δ⟩] _
        (fun T hT ↦ by rcases List.mem_singleton.mp hT with rfl; exact h1)
        fun vA vN hP ↦ sequent_eval_impR vA vN (hP _ List.mem_cons_self)
    | weakL _ φ Γ Δ d₁ =>
      have h1 := ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl
      exact hilbert_g3w_taut hLog [⟨Γ, Δ⟩] _
        (fun T hT ↦ by rcases List.mem_singleton.mp hT with rfl; exact h1)
        fun vA vN hP ↦ sequent_eval_weakL vA vN (hP _ List.mem_cons_self)
    | weakR _ φ Γ Δ d₁ =>
      have h1 := ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl
      exact hilbert_g3w_taut hLog [⟨Γ, Δ⟩] _
        (fun T hT ↦ by rcases List.mem_singleton.mp hT with rfl; exact h1)
        fun vA vN hP ↦ sequent_eval_weakR vA vN (hP _ List.mem_cons_self)
    | ruleCE _ φ₀ φ₁ ψ₀ ψ₁ d₁ d₂ d₃ d₄ =>
      have hh : d₁.height < n ∧ d₂.height < n ∧ d₃.height < n ∧ d₄.height < n := by
        have : 1 + max (max d₁.height d₂.height) (max d₃.height d₄.height) ≤ n := hd; omega
      have h₁ := toForm_singleton_imp_mem hLog (ih d₁.height hh.1 d₁ le_rfl)
      have h₂ := toForm_singleton_imp_mem hLog (ih d₂.height hh.2.1 d₂ le_rfl)
      have h₃ := toForm_singleton_imp_mem hLog (ih d₃.height hh.2.2.1 d₃ le_rfl)
      have h₄ := toForm_singleton_imp_mem hLog (ih d₄.height hh.2.2.2 d₄ le_rfl)
      exact of_imp_toForm_singleton_mem hLog
        (CondHilbertProves.ruleCE (hLog.iff_intro h₂ h₁) (hLog.iff_intro h₄ h₃))
    | ruleCM hCM φ₀ φ₁ ψ₀ ψ₁ d₁ d₂ d₃ =>
      have hh : d₁.height < n ∧ d₂.height < n ∧ d₃.height < n := by
        have : 1 + max (max d₁.height d₂.height) d₃.height ≤ n := hd; omega
      have h₁ := toForm_singleton_imp_mem hLog (ih d₁.height hh.1 d₁ le_rfl)
      have h₂ := toForm_singleton_imp_mem hLog (ih d₂.height hh.2.1 d₂ le_rfl)
      have h₃ := toForm_singleton_imp_mem hLog (ih d₃.height hh.2.2 d₃ le_rfl)
      exact of_imp_toForm_singleton_mem hLog
        (CondHilbertProves.ruleCM_imp (cond_hasRuleCM_imp hCM) (hLog.iff_intro h₁ h₂) h₃)
    | ruleCMC hCMC l hl φ₀ ψ₀ ds₁ ds₂ d₃ =>
      have ⟨hCM, hCC⟩ := cond_hasRuleCMC_imp hCMC
      have hd_bound : 1 + max (max (SequentDeriv.listMax l fun x hx ↦ (ds₁ x hx).height)
          (SequentDeriv.listMax l fun x hx ↦ (ds₂ x hx).height)) d₃.height ≤ n := hd
      have hφ : ∀ p ∈ l, CondHilbertProves G.toCondLogic (φ₀.iff p.1) := fun p hp ↦
        have hle₁ := SequentDeriv.le_listMax (f := fun x hx ↦ (ds₁ x hx).height) hp
        have hle₂ := SequentDeriv.le_listMax (f := fun x hx ↦ (ds₂ x hx).height) hp
        hLog.iff_intro
          (toForm_singleton_imp_mem hLog (ih (ds₁ p hp).height (by omega) (ds₁ p hp) le_rfl))
          (toForm_singleton_imp_mem hLog (ih (ds₂ p hp).height (by omega) (ds₂ p hp) le_rfl))
      have hψ := (mem_conjList_imp_singleton_iff_toForm hLog (l.map Prod.snd) ψ₀).mpr
        (ih d₃.height (by omega) d₃ le_rfl)
      have hcmc : (Form.conjList (l.map fun p ↦ p.1.cond p.2)).imp (φ₀.cond ψ₀) ∈
          CondHilbertSet G.toCondLogic :=
        CondHilbertProves.ruleCMC_conjList hCM hCC hl hφ hψ
      exact (mem_conjList_imp_singleton_iff_toForm hLog (l.map fun p ↦ p.1.cond p.2)
        (φ₀.cond ψ₀)).mp hcmc
    | ruleCN hCN φ₀ ψ₀ d₁ =>
      have hψ₀ := toForm_singleton_right_mem hLog
        (ih d₁.height (by have : 1 + d₁.height ≤ n := hd; omega) d₁ le_rfl)
      have htop : CondHilbertProves G.toCondLogic (Form.top.iff ψ₀) :=
        hLog.iff_intro (hLog.mp hψ₀ (hLog.taut fun vA vN ↦ by
          simp only [Form.evalProp_imp, Form.evalProp_top, Bool.not_true, Bool.false_or]
          cases ψ₀.evalProp vA vN <;> rfl)) (hLog.imp_top ψ₀)
      exact of_mem_toForm_singleton_right hLog
        ((CondHilbertProves.ruleCE (hLog.iff_intro (hLog.imp_refl φ₀) (hLog.imp_refl φ₀)) htop).mp
          (CondHilbertProves.axCN (cond_hasRuleCN_imp hCN) φ₀))
    | ruleCKID hK l φ₀ ψ₀ ds₁ ds₂ d₃ =>
      have ⟨hCM, hCC, hCN, hID⟩ := cond_hasRuleCKID_imp hK
      have hd_bound : 1 + max (max (SequentDeriv.listMax l fun x hx ↦ (ds₁ x hx).height)
          (SequentDeriv.listMax l fun x hx ↦ (ds₂ x hx).height)) d₃.height ≤ n := hd
      have hφ : ∀ p ∈ l, CondHilbertProves G.toCondLogic (φ₀.iff p.1) := fun p hp ↦
        have hle₁ := SequentDeriv.le_listMax (f := fun x hx ↦ (ds₁ x hx).height) hp
        have hle₂ := SequentDeriv.le_listMax (f := fun x hx ↦ (ds₂ x hx).height) hp
        hLog.iff_intro
          (toForm_singleton_imp_mem hLog (ih (ds₁ p hp).height (by omega) (ds₁ p hp) le_rfl))
          (toForm_singleton_imp_mem hLog (ih (ds₂ p hp).height (by omega) (ds₂ p hp) le_rfl))
      have hd₃ := ih d₃.height (by omega) d₃ le_rfl
      have hψ : CondHilbertProves G.toCondLogic
          ((φ₀.and (Form.conjList (l.map Prod.snd))).imp ψ₀) := by
        have h' := (mem_conjList_imp_singleton_iff_toForm hLog (φ₀ :: l.map Prod.snd) ψ₀).mpr
          (by simpa [Multiset.cons_coe] using hd₃)
        simpa [Form.conjList_cons] using h'
      have hckid : (Form.conjList (l.map fun p ↦ p.1.cond p.2)).imp (φ₀.cond ψ₀) ∈
          CondHilbertSet G.toCondLogic :=
        CondHilbertProves.ruleCKID_conjList hCM hCC hCN hID hφ hψ
      exact (mem_conjList_imp_singleton_iff_toForm hLog (l.map fun p ↦ p.1.cond p.2)
        (φ₀.cond ψ₀)).mp hckid
    | ruleCKCEM hK lI lJ φ₀ ψ₀ ds₁ ds₂ ds₃ ds₄ d₅ =>
      have ⟨hCM, hCC, hCN, hCEM⟩ := cond_hasRuleCKCEM_imp hK
      have hd_bound : 1 + max
          (max (max (SequentDeriv.listMax lI fun x hx ↦ (ds₁ x hx).height)
            (SequentDeriv.listMax lI fun x hx ↦ (ds₂ x hx).height))
            (max (SequentDeriv.listMax lJ fun x hx ↦ (ds₃ x hx).height)
              (SequentDeriv.listMax lJ fun x hx ↦ (ds₄ x hx).height)))
          d₅.height ≤ n := hd
      have hφ : ∀ p ∈ lI ++ lJ, CondHilbertProves G.toCondLogic (φ₀.iff p.1) := fun p hp ↦ by
        rcases List.mem_append.mp hp with h | h
        · have hle₁ := SequentDeriv.le_listMax (f := fun x hx ↦ (ds₁ x hx).height) h
          have hle₂ := SequentDeriv.le_listMax (f := fun x hx ↦ (ds₂ x hx).height) h
          exact hLog.iff_intro
            (toForm_singleton_imp_mem hLog (ih (ds₁ p h).height (by omega) (ds₁ p h) le_rfl))
            (toForm_singleton_imp_mem hLog (ih (ds₂ p h).height (by omega) (ds₂ p h) le_rfl))
        · have hle₃ := SequentDeriv.le_listMax (f := fun x hx ↦ (ds₃ x hx).height) h
          have hle₄ := SequentDeriv.le_listMax (f := fun x hx ↦ (ds₄ x hx).height) h
          exact hLog.iff_intro
            (toForm_singleton_imp_mem hLog (ih (ds₃ p h).height (by omega) (ds₃ p h) le_rfl))
            (toForm_singleton_imp_mem hLog (ih (ds₄ p h).height (by omega) (ds₄ p h) le_rfl))
      have hψ : CondHilbertProves G.toCondLogic
          ((Form.conjList (lI.map Prod.snd)).imp (ψ₀.or (Form.disjList (lJ.map Prod.snd)))) := by
        have hd₅ := ih d₅.height (by omega) d₅ le_rfl
        have h' := (mem_conjList_imp_disjList_iff_toForm hLog (lI.map Prod.snd)
          (ψ₀ :: lJ.map Prod.snd)).mpr (by simpa [Multiset.cons_coe] using hd₅)
        simpa [Form.disjList_cons] using h'
      have hck := CondHilbertProves.ruleCKCEM_list hCM hCC hCN hCEM hφ hψ
      have hmem : (Form.conjList (lI.map fun p ↦ p.1.cond p.2)).imp
          (Form.disjList (((φ₀, ψ₀) :: lJ).map fun p ↦ p.1.cond p.2)) ∈
          CondHilbertSet G.toCondLogic := by
        simpa [List.map_cons, Form.disjList_cons] using hck
      exact (mem_conjList_imp_disjList_iff_toForm hLog (lI.map fun p ↦ p.1.cond p.2)
        (((φ₀, ψ₀) :: lJ).map fun p ↦ p.1.cond p.2)).mp hmem
    | ruleCKCEMID hK lI lJ φ₀ ψ₀ ds₁ ds₂ ds₃ ds₄ d₅ =>
      have ⟨hCM, hCC, hCN, hCEM, hID⟩ := cond_hasRuleCKCEMID_imp hK
      have hd_bound : 1 + max
          (max (max (SequentDeriv.listMax lI fun x hx ↦ (ds₁ x hx).height)
            (SequentDeriv.listMax lI fun x hx ↦ (ds₂ x hx).height))
            (max (SequentDeriv.listMax lJ fun x hx ↦ (ds₃ x hx).height)
              (SequentDeriv.listMax lJ fun x hx ↦ (ds₄ x hx).height)))
          d₅.height ≤ n := hd
      have hφ : ∀ p ∈ lI ++ lJ, CondHilbertProves G.toCondLogic (φ₀.iff p.1) := fun p hp ↦ by
        rcases List.mem_append.mp hp with h | h
        · have hle₁ := SequentDeriv.le_listMax (f := fun x hx ↦ (ds₁ x hx).height) h
          have hle₂ := SequentDeriv.le_listMax (f := fun x hx ↦ (ds₂ x hx).height) h
          exact hLog.iff_intro
            (toForm_singleton_imp_mem hLog (ih (ds₁ p h).height (by omega) (ds₁ p h) le_rfl))
            (toForm_singleton_imp_mem hLog (ih (ds₂ p h).height (by omega) (ds₂ p h) le_rfl))
        · have hle₃ := SequentDeriv.le_listMax (f := fun x hx ↦ (ds₃ x hx).height) h
          have hle₄ := SequentDeriv.le_listMax (f := fun x hx ↦ (ds₄ x hx).height) h
          exact hLog.iff_intro
            (toForm_singleton_imp_mem hLog (ih (ds₃ p h).height (by omega) (ds₃ p h) le_rfl))
            (toForm_singleton_imp_mem hLog (ih (ds₄ p h).height (by omega) (ds₄ p h) le_rfl))
      have hψ : CondHilbertProves G.toCondLogic
          ((φ₀.and (Form.conjList (lI.map Prod.snd))).imp
            (ψ₀.or (Form.disjList (lJ.map Prod.snd)))) := by
        have hd₅ := ih d₅.height (by omega) d₅ le_rfl
        have h' := (mem_conjList_imp_disjList_iff_toForm hLog (φ₀ :: lI.map Prod.snd)
          (ψ₀ :: lJ.map Prod.snd)).mpr (by simpa [Multiset.cons_coe] using hd₅)
        simpa [Form.conjList_cons, Form.disjList_cons] using h'
      have hck := CondHilbertProves.ruleCKCEMID_list hCM hCC hCN hCEM hID hφ hψ
      have hmem : (Form.conjList (lI.map fun p ↦ p.1.cond p.2)).imp
          (Form.disjList (((φ₀, ψ₀) :: lJ).map fun p ↦ p.1.cond p.2)) ∈
          CondHilbertSet G.toCondLogic := by
        simpa [List.map_cons, Form.disjList_cons] using hck
      exact (mem_conjList_imp_disjList_iff_toForm hLog (lI.map fun p ↦ p.1.cond p.2)
        (((φ₀, ψ₀) :: lJ).map fun p ↦ p.1.cond p.2)).mp hmem

/-- Soundness of conditional sequent calculi (Sections 2.2 and 3 Corollary):
$G \vdash S$ implies $L_G \vdash S^{\mathrm{form}}$. -/
theorem sequentProves_sound_cond {α : Type u} {G : SequentSystem .conditional}
    {S : Sequent α .conditional} (h : SequentProves G S) :
    CondHilbertProves G.toCondLogic S.toForm :=
  h.elim fun d ↦ sequentDeriv_sound_cond_aux d.height d le_rfl

private lemma cond_proves_monotone {α : Type u} (G : SequentSystem .conditional)
    {φ₀ φ₁ ψ₀ ψ₁ : Form α .conditional}
    (h₁ : SequentProves G ⟨{φ₀}, {φ₁}⟩) (h₂ : SequentProves G ⟨{φ₁}, {φ₀}⟩)
    (h₃ : SequentProves G ⟨{ψ₁}, {ψ₀}⟩) (hCM : G.toCondLogic.hasCM = true) :
    SequentProves G ⟨{φ₁.cond ψ₁}, {φ₀.cond ψ₀}⟩ := by
  cases G <;> simp at hCM
  · exact SequentProves.ruleCM rfl h₁ h₂ h₃
  · exact SequentProves.ruleCM rfl h₁ h₂ h₃
  · simpa using SequentProves.ruleCMC (G := .GCMC) rfl [(φ₁, ψ₁)] (by simp)
      (fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact h₁)
      (fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact h₂) h₃
  · simpa using SequentProves.ruleCMC (G := .GCK) rfl [(φ₁, ψ₁)] (by simp)
      (fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact h₁)
      (fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact h₂) h₃
  · simpa using SequentProves.ruleCKID (G := .GCKID) rfl [(φ₁, ψ₁)]
      (fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact h₁)
      (fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact h₂)
      (SequentProves.weaken_cons_left φ₀ h₃)
  · simpa using SequentProves.ruleCKCEM (G := .GCKCEM) rfl [(φ₁, ψ₁)] []
      (fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact h₁)
      (fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact h₂)
      (fun _ hm ↦ False.elim (List.not_mem_nil hm))
      (fun _ hm ↦ False.elim (List.not_mem_nil hm)) h₃
  · simpa using SequentProves.ruleCKCEMID (G := .GCKCEMID) rfl [(φ₁, ψ₁)] []
      (fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact h₁)
      (fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact h₂)
      (fun _ hm ↦ False.elim (List.not_mem_nil hm))
      (fun _ hm ↦ False.elim (List.not_mem_nil hm))
      (SequentProves.weaken_cons_left φ₀ h₃)

private lemma condHilbertDeriv_complete {α : Type u} {G : SequentSystem .conditional}
    {φ : Form α .conditional} (d : CondHilbertDeriv G.toCondLogic φ) :
    SequentProves G ⟨0, {φ}⟩ := by
  induction d with
  | taut h => exact sequentProves_of_isTautology h
  | mp _ _ ih₁ ih₂ => exact SequentProves.cut_mp ih₁ ih₂
  | @ruleCE φ₀ φ₁ ψ₀ ψ₁ _ _ ih₁ ih₂ =>
    obtain ⟨hφ₁, hφ₂⟩ := sequent_iff_proves_sides ih₁
    obtain ⟨hψ₁, hψ₂⟩ := sequent_iff_proves_sides ih₂
    refine SequentProves.impR ?_
    cases G with
    | GCE | GCEN => exact SequentProves.ruleCE rfl hφ₂ hφ₁ hψ₂ hψ₁
    | GCM | GCMN => exact SequentProves.ruleCM rfl hφ₂ hφ₁ hψ₁
    | GCMC | GCK =>
      simpa using SequentProves.ruleCMC rfl [(φ₀, ψ₀)] (by simp)
        (fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact hφ₂)
        (fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact hφ₁) hψ₁
    | GCKID =>
      simpa using SequentProves.ruleCKID (G := .GCKID) rfl [(φ₀, ψ₀)]
        (fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact hφ₂)
        (fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact hφ₁)
        (SequentProves.weaken_cons_left φ₁ hψ₁)
    | GCKCEM =>
      simpa using SequentProves.ruleCKCEM (G := .GCKCEM) rfl [(φ₀, ψ₀)] []
        (fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact hφ₂)
        (fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact hφ₁)
        (fun _ hm ↦ False.elim (List.not_mem_nil hm))
        (fun _ hm ↦ False.elim (List.not_mem_nil hm)) hψ₁
    | GCKCEMID =>
      simpa using SequentProves.ruleCKCEMID (G := .GCKCEMID) rfl [(φ₀, ψ₀)] []
        (fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact hφ₂)
        (fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact hφ₁)
        (fun _ hm ↦ False.elim (List.not_mem_nil hm))
        (fun _ hm ↦ False.elim (List.not_mem_nil hm))
        (SequentProves.weaken_cons_left φ₁ hψ₁)
  | axCM hL ψ χ θ =>
    have hψ : SequentProves G ⟨{χ.and θ}, {χ}⟩ :=
      SequentProves.andL (SequentProves.id_form χ {θ} 0)
    have hθ : SequentProves G ⟨{χ.and θ}, {θ}⟩ :=
      SequentProves.andL (SequentProves.weaken_cons_left χ (SequentProves.id_singleton θ))
    have hid := SequentProves.id_singleton (G := G) ψ
    exact SequentProves.impR (SequentProves.andR
      (cond_proves_monotone G hid hid hψ hL) (cond_proves_monotone G hid hid hθ hL))
  | axCC hL ψ χ θ =>
    have hAnd : SequentProves G ⟨Multiset.ofList [χ, θ], {(χ.and θ)}⟩ := by
      have hid₁ : SequentProves G ⟨χ ::ₘ {θ}, {χ}⟩ := SequentProves.id_form χ {θ} 0
      have hid₂ : SequentProves G ⟨χ ::ₘ {θ}, {θ}⟩ :=
        SequentProves.weaken_cons_left χ (SequentProves.id_singleton θ)
      rw [multiset_ofList_pair]
      exact SequentProves.andR hid₁ hid₂
    have hid := SequentProves.id_singleton (G := G) ψ
    have hpair₁ : ∀ p ∈ [(ψ, χ), (ψ, θ)], SequentProves G ⟨{ψ}, {p.1}⟩ := fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact hid
    have hpair₂ : ∀ p ∈ [(ψ, χ), (ψ, θ)], SequentProves G ⟨{p.1}, {ψ}⟩ := fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact hid
    have hcond : SequentProves G ⟨{ψ.cond χ, ψ.cond θ}, {ψ.cond (χ.and θ)}⟩ := by
      rw [Multiset.insert_eq_cons]
      cases G <;> simp at hL
      · simpa [multiset_ofList_pair] using
          SequentProves.ruleCMC (G := .GCMC) rfl [(ψ, χ), (ψ, θ)] (by simp)
            (fun p hp ↦ hpair₁ p hp) (fun p hp ↦ hpair₂ p hp) hAnd
      · simpa [multiset_ofList_pair] using
          SequentProves.ruleCMC (G := .GCK) rfl [(ψ, χ), (ψ, θ)] (by simp)
            (fun p hp ↦ hpair₁ p hp) (fun p hp ↦ hpair₂ p hp) hAnd
      · simpa [multiset_ofList_pair] using
          SequentProves.ruleCKID (G := .GCKID) rfl [(ψ, χ), (ψ, θ)]
            (fun p hp ↦ hpair₁ p hp) (fun p hp ↦ hpair₂ p hp)
            (SequentProves.weaken_cons_left ψ hAnd)
      · simpa [multiset_ofList_pair] using
          SequentProves.ruleCKCEM (G := .GCKCEM) rfl [(ψ, χ), (ψ, θ)] []
            (fun p hp ↦ hpair₁ p hp) (fun p hp ↦ hpair₂ p hp)
            (fun _ hm ↦ False.elim (List.not_mem_nil hm))
            (fun _ hm ↦ False.elim (List.not_mem_nil hm)) hAnd
      · simpa [multiset_ofList_pair] using
          SequentProves.ruleCKCEMID (G := .GCKCEMID) rfl [(ψ, χ), (ψ, θ)] []
            (fun p hp ↦ hpair₁ p hp) (fun p hp ↦ hpair₂ p hp)
            (fun _ hm ↦ False.elim (List.not_mem_nil hm))
            (fun _ hm ↦ False.elim (List.not_mem_nil hm))
            (SequentProves.weaken_cons_left ψ hAnd)
    exact SequentProves.impR (SequentProves.andL hcond)
  | axCN hL ψ =>
    have ht : SequentProves (α := α) G ⟨0, {Form.top}⟩ := SequentProves.top_right 0 0
    cases G <;> simp at hL
    · exact SequentProves.ruleCN rfl ψ ht
    · exact SequentProves.ruleCN rfl ψ ht
    · exact SequentProves.ruleCN rfl ψ ht
    · simpa using SequentProves.ruleCKID (G := .GCKID) rfl []
        (fun _ hm ↦ False.elim (List.not_mem_nil hm))
        (fun _ hm ↦ False.elim (List.not_mem_nil hm)) (SequentProves.weaken_cons_left ψ ht)
    · simpa using SequentProves.ruleCKCEM (G := .GCKCEM) rfl [] []
        (fun _ hm ↦ False.elim (List.not_mem_nil hm))
        (fun _ hm ↦ False.elim (List.not_mem_nil hm))
        (fun _ hm ↦ False.elim (List.not_mem_nil hm))
        (fun _ hm ↦ False.elim (List.not_mem_nil hm)) ht
    · simpa using SequentProves.ruleCKCEMID (G := .GCKCEMID) rfl [] []
        (fun _ hm ↦ False.elim (List.not_mem_nil hm))
        (fun _ hm ↦ False.elim (List.not_mem_nil hm))
        (fun _ hm ↦ False.elim (List.not_mem_nil hm))
        (fun _ hm ↦ False.elim (List.not_mem_nil hm)) (SequentProves.weaken_cons_left ψ ht)
  | axCEM hL ψ χ =>
    have hlem : SequentProves G ⟨0, {χ, χ.neg}⟩ := by
      change SequentProves G ⟨0, χ ::ₘ χ.neg ::ₘ 0⟩
      rw [Multiset.cons_swap]
      exact SequentProves.neg_right (SequentProves.id_form χ 0 0)
    have hid := SequentProves.id_singleton (G := G) ψ
    refine SequentProves.orR ?_
    cases G <;> simp at hL
    · simpa using SequentProves.ruleCKCEM (G := .GCKCEM) rfl [] [(ψ, χ.neg)]
        (fun _ hm ↦ False.elim (List.not_mem_nil hm))
        (fun _ hm ↦ False.elim (List.not_mem_nil hm))
        (fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact hid)
        (fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact hid) hlem
    · simpa using SequentProves.ruleCKCEMID (G := .GCKCEMID) rfl [] [(ψ, χ.neg)]
        (fun _ hm ↦ False.elim (List.not_mem_nil hm))
        (fun _ hm ↦ False.elim (List.not_mem_nil hm))
        (fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact hid)
        (fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact hid)
        (SequentProves.weaken_cons_left ψ hlem)
  | axID hL ψ =>
    have hid := SequentProves.id_singleton (G := G) ψ
    cases G <;> simp at hL
    · simpa using SequentProves.ruleCKID (G := .GCKID) rfl []
        (fun _ hm ↦ False.elim (List.not_mem_nil hm))
        (fun _ hm ↦ False.elim (List.not_mem_nil hm)) hid
    · simpa using SequentProves.ruleCKCEMID (G := .GCKCEMID) rfl [] []
        (fun _ hm ↦ False.elim (List.not_mem_nil hm))
        (fun _ hm ↦ False.elim (List.not_mem_nil hm))
        (fun _ hm ↦ False.elim (List.not_mem_nil hm))
        (fun _ hm ↦ False.elim (List.not_mem_nil hm)) hid

/-- Completeness of conditional sequent calculi (Sections 2.2 and 3 Corollary):
$L_G \vdash \varphi$ implies $G \vdash (\, \Rightarrow \varphi)$. -/
theorem condHilbertProves_complete {α : Type u} {G : SequentSystem .conditional}
    {φ : Form α .conditional} (h : CondHilbertProves G.toCondLogic φ) :
    SequentProves G ⟨0, {φ}⟩ :=
  h.elim fun d ↦ condHilbertDeriv_complete d

/-- Equivalence of conditional sequent provability and Hilbert provability for arbitrary
sequents. -/
theorem sequentProves_iff_condHilbertProves {α : Type u} {G : SequentSystem .conditional}
    {S : Sequent α .conditional} : SequentProves G S ↔ CondHilbertProves G.toCondLogic S.toForm :=
  ⟨sequentProves_sound_cond,
    fun h ↦ sequentProves_iff_singleton_toForm.mpr (condHilbertProves_complete h)⟩

/-- Equivalence of conditional sequent provability `G ⊢ ⇒ φ` and Hilbert provability `L_G ⊢ φ`. -/
theorem sequentProves_singleton_iff_condHilbertProves {α : Type u} {G : SequentSystem .conditional}
    {φ : Form α .conditional} : SequentProves G ⟨0, {φ}⟩ ↔ CondHilbertProves G.toCondLogic φ := by
  have hLog := isLogic_condHilbertSet (α := α) G.toCondLogic
  rw [sequentProves_iff_condHilbertProves]
  exact ⟨fun h ↦ toForm_singleton_right_mem hLog h, fun h ↦ of_mem_toForm_singleton_right hLog h⟩

end CondSoundnessCompleteness

/-! ### Sequent Interpolation Implies Logic Interpolation (`Theorem \ref{SequentImpliesLogic}`) -/

section SequentLogicCorrespondence

private lemma sequentProves_iff_toForm_mem {α : Type u} {k : LogicKind} {G : SequentSystem k}
    {L : Set (Form α k)}
    (hEquiv : ∀ φ : Form α k, SequentProves G ⟨0, {φ}⟩ ↔ φ ∈ L)
    {S : Sequent α k} : SequentProves G S ↔ S.toForm ∈ L :=
  sequentProves_iff_singleton_toForm.trans (hEquiv S.toForm)

private lemma sequentProves_singleton_imp_iff_mem {α : Type u} {k : LogicKind}
    {G : SequentSystem k} {L : Set (Form α k)} (hLog : IsLogic L)
    (hEquiv : ∀ φ : Form α k, SequentProves G ⟨0, {φ}⟩ ↔ φ ∈ L)
    {φ ψ : Form α k} : SequentProves G ⟨{φ}, {ψ}⟩ ↔ φ.imp ψ ∈ L := by
  rw [sequentProves_iff_toForm_mem hEquiv]
  exact ⟨fun h ↦ toForm_singleton_imp_mem hLog h, fun h ↦ of_imp_toForm_singleton_mem hLog h⟩

private lemma polVars_singleton_right {α : Type u} {k : LogicKind} (d : Polarity) (φ : Form α k) :
    (Sequent.mk 0 {φ}).polVars d = φ.polVars d := by
  ext a; simp [Sequent.mem_polVars_iff]

private lemma polVars_singleton_left {α : Type u} {k : LogicKind} (d : Polarity) (φ : Form α k) :
    (Sequent.mk {φ} 0).polVars d = φ.polVars d.dual := by
  ext a; simp [Sequent.mem_polVars_iff]

private lemma vars_singleton_right {α : Type u} {k : LogicKind} (φ : Form α k) :
    (Sequent.mk 0 {φ}).vars = φ.vars := by
  rw [Sequent.vars_def, Sequent.posVars_def, Sequent.negVars_def, polVars_singleton_right,
    polVars_singleton_right, Form.vars_def, Form.posVars_def, Form.negVars_def]

private lemma vars_singleton_left {α : Type u} {k : LogicKind} (φ : Form α k) :
    (Sequent.mk {φ} 0).vars = φ.vars := by
  rw [Sequent.vars_def, Sequent.posVars_def, Sequent.negVars_def, polVars_singleton_left,
    polVars_singleton_left, Polarity.dual_pos, Polarity.dual_neg, Form.vars_def, Form.posVars_def,
    Form.negVars_def, Set.union_comm]

private lemma isTautology_comp_left_singleton_toForm {α : Type u} {k : LogicKind}
    (S : Sequent α k) (F : Form α k) :
    ((F.imp S.toForm).imp (S.comp ⟨{F}, 0⟩).toForm).IsTautology := by
  intro vA vN
  rw [Form.evalProp_imp, Bool.or_eq_true, Bool.not_eq_true']
  cases hImp : (F.imp S.toForm).evalProp vA vN with
  | false => left; rfl
  | true =>
    right
    rw [evalProp_toForm_iff]
    intro hAnt
    have hF : F.evalProp vA vN = true :=
      hAnt F (Sequent.comp_antecedent S ⟨{F}, 0⟩ ▸ Multiset.mem_add.mpr (Or.inr (by simp)))
    simp only [Form.evalProp_imp, hF, Bool.not_true, Bool.false_or, evalProp_toForm_iff] at hImp
    obtain ⟨ψ, hψ, hψt⟩ := hImp fun χ hχ ↦
      hAnt χ (Sequent.comp_antecedent S ⟨{F}, 0⟩ ▸ Multiset.mem_add.mpr (Or.inl hχ))
    exact ⟨ψ, Sequent.comp_succedent S ⟨{F}, 0⟩ ▸ Multiset.mem_add.mpr (Or.inl hψ), hψt⟩

private lemma isTautology_comp_toForm_to_neg_imp {α : Type u} {k : LogicKind}
    (S T : Sequent α k) :
    ((S.comp T).toForm.imp (T.toForm.neg.imp S.toForm)).IsTautology := by
  intro vA vN
  rw [Form.evalProp_imp, Bool.or_eq_true, Bool.not_eq_true']
  by_cases hST : (S.comp T).toForm.evalProp vA vN = true
  · right
    rw [Form.evalProp_imp, Form.evalProp_neg, Bool.or_eq_true, Bool.not_not]
    rw [evalProp_toForm_iff] at hST
    by_cases hT : T.toForm.evalProp vA vN = true
    · exact Or.inl hT
    · right
      rw [evalProp_toForm_iff]
      intro hS
      have hTAnt : ∀ φ ∈ T.antecedent, φ.evalProp vA vN = true := by
        by_contra hnot
        exact hT ((evalProp_toForm_iff vA vN T).mpr fun hA ↦ False.elim (hnot hA))
      obtain ⟨ψ, hψ, hψt⟩ := hST fun φ hφ ↦ by
        rw [Sequent.comp_antecedent, Multiset.mem_add] at hφ
        exact hφ.elim (hS φ) (hTAnt φ)
      rw [Sequent.comp_succedent, Multiset.mem_add] at hψ
      rcases hψ with hψS | hψT
      · exact ⟨ψ, hψS, hψt⟩
      · exact absurd ((evalProp_toForm_iff vA vN T).mpr fun _ ↦ ⟨ψ, hψT, hψt⟩) hT
  · left; exact Bool.eq_false_iff.mpr hST

private lemma isTautology_neg_imp_to_comp_right {α : Type u} {k : LogicKind}
    (T : Sequent α k) (F : Form α k) :
    ((T.toForm.neg.imp F).imp (T.comp ⟨0, {F}⟩).toForm).IsTautology := by
  intro vA vN
  rw [Form.evalProp_imp, Bool.or_eq_true, Bool.not_eq_true']
  by_cases hImp : (T.toForm.neg.imp F).evalProp vA vN = true
  · right
    rw [evalProp_toForm_iff]
    intro hAnt
    rw [Form.evalProp_imp, Form.evalProp_neg] at hImp
    by_cases hT : T.toForm.evalProp vA vN = true
    · rw [evalProp_toForm_iff] at hT
      obtain ⟨ψ, hψ, hψt⟩ := hT fun χ hχ ↦ hAnt χ (by simp [hχ])
      exact ⟨ψ, by simp [hψ], hψt⟩
    · have hTf : T.toForm.evalProp vA vN = false := Bool.eq_false_iff.mpr hT
      simp only [hTf, Bool.not_false, Bool.not_true, Bool.false_or] at hImp
      exact ⟨F, by simp, hImp⟩
  · left; exact Bool.eq_false_iff.mpr hImp

private lemma comp_singleton_zero_left {α : Type u} {k : LogicKind} (φ ψ : Form α k) :
    (Sequent.mk 0 {φ}).comp ⟨{ψ}, 0⟩ = ⟨{ψ}, {φ}⟩ := by
  ext <;> simp

private lemma comp_singleton_zero_right {α : Type u} {k : LogicKind} (φ ψ : Form α k) :
    (Sequent.mk {φ} 0).comp ⟨0, {ψ}⟩ = ⟨{φ}, {ψ}⟩ := by
  ext <;> simp

private lemma comp_singleton_swap_left {α : Type u} {k : LogicKind} (φ ψ : Form α k) :
    (Sequent.mk {φ} 0).comp ⟨{ψ}, 0⟩ = ⟨ψ ::ₘ {φ}, 0⟩ :=
  Sequent.ext (by rw [Sequent.comp_antecedent, add_comm, Multiset.singleton_add]) (by simp)

private lemma comp_singleton_swap_right {α : Type u} {k : LogicKind} (φ ψ : Form α k) :
    (Sequent.mk 0 {φ}).comp ⟨0, {ψ}⟩ = ⟨0, ψ ::ₘ {φ}⟩ :=
  Sequent.ext (by simp) (by rw [Sequent.comp_succedent, add_comm, Multiset.singleton_add])

/-- General sequent-logic ULIP equivalence (`Theorem \ref{SequentImpliesLogic}`): for any
sequent system `G` and logic `L` with `G ⊢ (⇒ φ) ↔ φ ∈ L`, `HasSeqULIP G ↔ HasULIP L`. -/
theorem hasSeqULIP_iff_hasULIP {α : Type u} {k : LogicKind} {G : SequentSystem k}
    {L : Set (Form α k)} (hLog : IsLogic L)
    (hEquiv : ∀ φ : Form α k, SequentProves G ⟨0, {φ}⟩ ↔ φ ∈ L) :
    HasSeqULIP (α := α) G ↔ HasULIP L := by
  constructor
  · intro hSeq φ p pol
    obtain ⟨u, huFree, huSub, huImp, huAdj⟩ := hSeq ⟨0, {φ}⟩ p pol
    obtain ⟨e₀, heFree, heSub, heImp, heAdj⟩ := hSeq ⟨{φ}, 0⟩ p pol.dual
    refine ⟨u, e₀.neg, huFree, fun d ↦ ?_, ?_, ?_, ?_, fun d ↦ ?_, ?_, ?_⟩
    · simpa [polVars_singleton_right] using huSub d
    · rw [comp_singleton_zero_left] at huImp
      exact (sequentProves_singleton_imp_iff_mem hLog hEquiv).mp huImp
    · intro ψ hψ hψφ
      have hT : (Sequent.mk {ψ} 0).PolFree pol.dual p := by
        simpa [Sequent.polFree_singleton_left, Polarity.dual_dual] using hψ
      have hComp : SequentProves G ((Sequent.mk 0 {φ}).comp ⟨{ψ}, 0⟩) := by
        rw [comp_singleton_zero_left]
        exact (sequentProves_singleton_imp_iff_mem hLog hEquiv).mpr hψφ
      have hadj := huAdj _ hT hComp
      rw [comp_singleton_zero_right] at hadj
      exact (sequentProves_singleton_imp_iff_mem hLog hEquiv).mp hadj
    · simpa [Form.polFree_neg_iff, Polarity.dual_dual] using heFree
    · simpa [Form.polVars_neg_form, polVars_singleton_left, Polarity.dual_dual] using heSub d.dual
    · rw [comp_singleton_swap_left] at heImp
      exact (sequentProves_singleton_imp_iff_mem hLog hEquiv).mp (SequentProves.neg_right heImp)
    · intro ψ hψ hφψ
      have hT : (Sequent.mk 0 {ψ}).PolFree pol.dual.dual p := by
        simpa [Sequent.polFree_singleton_right, Polarity.dual_dual] using hψ
      have hComp : SequentProves G ((Sequent.mk {φ} 0).comp ⟨0, {ψ}⟩) := by
        rw [comp_singleton_zero_right]
        exact (sequentProves_singleton_imp_iff_mem hLog hEquiv).mpr hφψ
      have h2 := heAdj _ hT hComp
      rw [comp_singleton_swap_right] at h2
      exact (sequentProves_singleton_imp_iff_mem hLog hEquiv).mp (SequentProves.neg_left h2)
  · intro hULIP S p pol
    obtain ⟨u, _, huFree, huSub, huImp, huAdj, _, _, _, _⟩ := hULIP S.toForm p pol
    refine ⟨u, huFree, fun d ↦ ?_, ?_, fun T hT hST ↦ ?_⟩
    · simpa [Sequent.polVars_toForm] using huSub d
    · rw [sequentProves_iff_toForm_mem hEquiv]
      exact hLog.mp huImp (hLog.taut (isTautology_comp_left_singleton_toForm S u))
    · have hNegImp : T.toForm.neg.imp S.toForm ∈ L :=
        hLog.mp ((sequentProves_iff_toForm_mem hEquiv).mp hST)
          (hLog.taut (isTautology_comp_toForm_to_neg_imp S T))
      have hNegFree : T.toForm.neg.PolFree pol p := by
        simpa [Form.polFree_neg_iff, Sequent.polFree_toForm_iff] using hT
      have hAdjMem : T.toForm.neg.imp u ∈ L := huAdj T.toForm.neg hNegFree hNegImp
      rw [sequentProves_iff_toForm_mem hEquiv]
      exact hLog.mp hAdjMem (hLog.taut (isTautology_neg_imp_to_comp_right T u))

/-- General sequent-logic UIP equivalence (`Theorem \ref{SequentImpliesLogic}`): for any
sequent system `G` and logic `L` with `G ⊢ (⇒ φ) ↔ φ ∈ L`, `HasSeqUIP G ↔ HasUIP L`. -/
theorem hasSeqUIP_iff_hasUIP {α : Type u} {k : LogicKind} {G : SequentSystem k}
    {L : Set (Form α k)} (hLog : IsLogic L)
    (hEquiv : ∀ φ : Form α k, SequentProves G ⟨0, {φ}⟩ ↔ φ ∈ L) :
    HasSeqUIP (α := α) G ↔ HasUIP L := by
  constructor
  · intro hSeq φ p
    obtain ⟨u, huFree, huSub, huImp, huAdj⟩ := hSeq ⟨0, {φ}⟩ p
    obtain ⟨e₀, heFree, heSub, heImp, heAdj⟩ := hSeq ⟨{φ}, 0⟩ p
    refine ⟨u, e₀.neg, huFree, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [vars_singleton_right] using huSub
    · rw [comp_singleton_zero_left] at huImp
      exact (sequentProves_singleton_imp_iff_mem hLog hEquiv).mp huImp
    · intro ψ hψ hψφ
      have hT : (Sequent.mk {ψ} 0).VarFree p := by
        simpa [Sequent.varFree_iff, Form.varFree_iff_not_mem] using hψ
      have hComp : SequentProves G ((Sequent.mk 0 {φ}).comp ⟨{ψ}, 0⟩) := by
        rw [comp_singleton_zero_left]
        exact (sequentProves_singleton_imp_iff_mem hLog hEquiv).mpr hψφ
      have hadj := huAdj _ hT hComp
      rw [comp_singleton_zero_right] at hadj
      exact (sequentProves_singleton_imp_iff_mem hLog hEquiv).mp hadj
    · simpa [Form.varFree_neg_iff] using heFree
    · simpa [Form.vars_neg, vars_singleton_left] using heSub
    · rw [comp_singleton_swap_left] at heImp
      exact (sequentProves_singleton_imp_iff_mem hLog hEquiv).mp (SequentProves.neg_right heImp)
    · intro ψ hψ hφψ
      have hT : (Sequent.mk 0 {ψ}).VarFree p := by
        simpa [Sequent.varFree_iff, Form.varFree_iff_not_mem] using hψ
      have hComp : SequentProves G ((Sequent.mk {φ} 0).comp ⟨0, {ψ}⟩) := by
        rw [comp_singleton_zero_right]
        exact (sequentProves_singleton_imp_iff_mem hLog hEquiv).mpr hφψ
      have h2 := heAdj _ hT hComp
      rw [comp_singleton_swap_right] at h2
      exact (sequentProves_singleton_imp_iff_mem hLog hEquiv).mp (SequentProves.neg_left h2)
  · intro hUIP S p
    obtain ⟨u, _, huFree, huSub, huImp, huAdj, _, _, _, _⟩ := hUIP S.toForm p
    refine ⟨u, huFree, ?_, ?_, fun T hT hST ↦ ?_⟩
    · simpa [Sequent.vars_toForm] using huSub
    · rw [sequentProves_iff_toForm_mem hEquiv]
      exact hLog.mp huImp (hLog.taut (isTautology_comp_left_singleton_toForm S u))
    · have hNegImp : T.toForm.neg.imp S.toForm ∈ L :=
        hLog.mp ((sequentProves_iff_toForm_mem hEquiv).mp hST)
          (hLog.taut (isTautology_comp_toForm_to_neg_imp S T))
      have hNegFree : T.toForm.neg.VarFree p := by
        simpa [Form.varFree_neg_iff, Sequent.varFree_toForm_iff] using hT
      have hAdjMem : T.toForm.neg.imp u ∈ L := huAdj T.toForm.neg hNegFree hNegImp
      rw [sequentProves_iff_toForm_mem hEquiv]
      exact hLog.mp hAdjMem (hLog.taut (isTautology_neg_imp_to_comp_right T u))

/-- Theorem `\ref{SequentImpliesLogic}` specialized to modal sequent calculi:
`HasSeqULIP G ↔ HasULIP (ModalHilbertSet G.toModalLogic)`. -/
theorem hasSeqULIP_iff_hasULIP_modal {α : Type u} (G : SequentSystem .modal) :
    HasSeqULIP (α := α) G ↔ HasULIP (ModalHilbertSet G.toModalLogic : Set (Form α .modal)) :=
  hasSeqULIP_iff_hasULIP (isLogic_modalHilbertSet G.toModalLogic)
    fun _ ↦ sequentProves_singleton_iff_modalHilbertProves

/-- Theorem `\ref{SequentImpliesLogic}` specialized to modal sequent calculi (UIP):
`HasSeqUIP G ↔ HasUIP (ModalHilbertSet G.toModalLogic)`. -/
theorem hasSeqUIP_iff_hasUIP_modal {α : Type u} (G : SequentSystem .modal) :
    HasSeqUIP (α := α) G ↔ HasUIP (ModalHilbertSet G.toModalLogic : Set (Form α .modal)) :=
  hasSeqUIP_iff_hasUIP (isLogic_modalHilbertSet G.toModalLogic)
    fun _ ↦ sequentProves_singleton_iff_modalHilbertProves

/-- Theorem `\ref{SequentImpliesLogic}` specialized to conditional sequent calculi:
`HasSeqULIP G ↔ HasULIP (CondHilbertSet G.toCondLogic)`. -/
theorem hasSeqULIP_iff_hasULIP_cond {α : Type u} (G : SequentSystem .conditional) :
    HasSeqULIP (α := α) G ↔ HasULIP (CondHilbertSet G.toCondLogic : Set (Form α .conditional)) :=
  hasSeqULIP_iff_hasULIP (isLogic_condHilbertSet G.toCondLogic)
    fun _ ↦ sequentProves_singleton_iff_condHilbertProves

/-- Theorem `\ref{SequentImpliesLogic}` specialized to conditional sequent calculi (UIP):
`HasSeqUIP G ↔ HasUIP (CondHilbertSet G.toCondLogic)`. -/
theorem hasSeqUIP_iff_hasUIP_cond {α : Type u} (G : SequentSystem .conditional) :
    HasSeqUIP (α := α) G ↔ HasUIP (CondHilbertSet G.toCondLogic : Set (Form α .conditional)) :=
  hasSeqUIP_iff_hasUIP (isLogic_condHilbertSet G.toCondLogic)
    fun _ ↦ sequentProves_singleton_iff_condHilbertProves

end SequentLogicCorrespondence

end Papers.arxiv_2208_05202
