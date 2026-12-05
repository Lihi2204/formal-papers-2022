module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Akbar Tabatabai, Rosalie
   Iemhoff, and Raheleh Jalali, "Uniform Lyndon interpolation for intuitionistic monotone modal
   logic", arXiv:2208.04607, https://arxiv.org/abs/2208.04607. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04607.AxiomULIP

/-!
# Inductive Verification of the Universal Uniform Lyndon Interpolant

Well-founded inductive step proofs of conditions $(forall1)$ and $(forall2)$ (`aiml22.tex`,
lines 844–993) for the universal uniform Lyndon interpolant `forallInterp` ($\forall^\circ p S$)
in $\mathbf{G4iM}$ over `P : Type u`.

## Main declarations

- `Papers.arxiv_2208_04607.forallInterp_step_one`: inductive step proof of $(forall1)$,
  showing `G4iMProves ⟨forallInterp c p S ::ₘ S.ant, S.succ⟩`.
- `Papers.arxiv_2208_04607.forallInterp_step_two`: inductive step proof of $(forall2)$,
  showing `G4iMProves ⟨existsInterp c.dual p S.ant ::ₘ C, {forallInterp c p S}⟩` whenever
  `p ∉ IntModalFormula.multisetSignedVars c C` and `G4iMProves ⟨S.ant + C, S.succ⟩`.
- `Papers.arxiv_2208_04607.forallInterp_step`: combined inductive step yielding
  `ForallInterpProp c p S`.

## Source correspondence

- `aiml22.tex` (Section 4, lines 844–861):
  `forallInterp_step_one` (condition $(forall1)$).
- `aiml22.tex` (Section 4, lines 862–993):
  `forallInterp_step_two` (condition $(forall2)$) and `forallInterp_step`.

## Formalization Notes

None (the atomic-implication case of $(forall1)$ and $(forall2)$ follows the `disjList`
definition of `forallAtPart` in `InterpolantDef.lean`, matching `aiml22.tex` lines 673 and 926).
-/

namespace Papers.arxiv_2208_04607

public section

universe u

section ForallInterpProof
variable {P : Type u}

/-! ### 1. Antecedent Descent, Multiset Splitting, and Interpolant Extraction Helpers -/

private lemma existsInterpProp_ant_of_eq {p : P} {w : Multiset (IntModalFormula P)}
    (ihEx : ∀ (c' : Polarity) (Γ' : Multiset (IntModalFormula P)),
      Multiset.IsDershowitzMannaLT Γ' w → ExistsInterpProp c' p Γ')
    (hExAt : ∀ (c' : Polarity), ExistsInterpProp c' p w)
    {S : ModalSequent P} (hSw : S.formMultiset = w) (c' : Polarity) :
    ExistsInterpProp c' p S.ant := by
  by_cases hsucc : S.succ = 0
  · have hant : S.ant = w := by
      rw [← hSw, ModalSequent.formMultiset_def, hsucc, add_zero]
    rw [hant]
    exact hExAt c'
  · have hlt : Multiset.IsDershowitzMannaLT S.ant w := by
      rw [← hSw, ModalSequent.formMultiset_def]
      refine IntModalFormula.isDershowitzMannaLT_of_le_of_ne le_self_add fun heq ↦ ?_
      have hcard := congrArg Multiset.card heq
      rw [Multiset.card_add] at hcard
      exact hsucc (Multiset.card_eq_zero.mp (by omega))
    exact ihEx c' S.ant hlt

private lemma existsInterpProp_one {c : Polarity} {p : P}
    {Γ : Multiset (IntModalFormula P)} (h : ExistsInterpProp c p Γ) :
    G4iMProves ⟨Γ, {existsInterp c p Γ}⟩ := by
  rw [existsInterpProp_def] at h
  exact h.1

private lemma existsInterpProp_two {c : Polarity} {p : P}
    {Γ : Multiset (IntModalFormula P)} (h : ExistsInterpProp c p Γ)
    {C D : Multiset (IntModalFormula P)} (hD : D.card ≤ 1)
    (hfree : p ∉ (⟨C, D⟩ : ModalSequent P).signedVars c)
    (hprov : G4iMProves ⟨Γ + C, D⟩) :
    G4iMProves ⟨existsInterp c p Γ ::ₘ C, D⟩ := by
  rw [existsInterpProp_def] at h
  exact h.2 C D hD hfree hprov

private lemma forallInterpProp_one {c : Polarity} {p : P} {S : ModalSequent P}
    (h : ForallInterpProp c p S) :
    G4iMProves ⟨forallInterp c p S ::ₘ S.ant, S.succ⟩ := by
  rw [forallInterpProp_def] at h
  exact h.1

private lemma forallInterpProp_two {c : Polarity} {p : P} {S : ModalSequent P}
    (h : ForallInterpProp c p S) {C : Multiset (IntModalFormula P)}
    (hfree : p ∉ IntModalFormula.multisetSignedVars c C)
    (hprov : G4iMProves ⟨S.ant + C, S.succ⟩) :
    G4iMProves ⟨existsInterp c.dual p S.ant ::ₘ C, {forallInterp c p S}⟩ := by
  rw [forallInterpProp_def] at h
  exact h.2 C hfree hprov

private lemma weightLT_ant_of_lt {w : Multiset (IntModalFormula P)} {T : ModalSequent P}
    (h : Multiset.IsDershowitzMannaLT T.formMultiset w) :
    Multiset.IsDershowitzMannaLT T.ant w := by
  rw [ModalSequent.formMultiset_def] at h
  exact IntModalFormula.isDershowitzMannaLT_of_le_of_lt le_self_add h

private lemma add_eq_cons_cases {α : Type*} {A C Γ : Multiset α} {χ : α}
    (h : A + C = χ ::ₘ Γ) :
    (∃ C' : Multiset α, C = χ ::ₘ C' ∧ Γ = A + C') ∨
      (∃ A' : Multiset α, A = χ ::ₘ A' ∧ Γ = A' + C) := by
  have hmem : χ ∈ A + C := h ▸ Multiset.mem_cons_self χ Γ
  rcases Multiset.mem_add.mp hmem with hA | hC
  · obtain ⟨A', rfl⟩ := Multiset.exists_cons_of_mem hA
    rw [Multiset.cons_add] at h
    exact Or.inr ⟨A', rfl, (Multiset.cons_inj_right χ).mp h.symm⟩
  · obtain ⟨C', rfl⟩ := Multiset.exists_cons_of_mem hC
    rw [Multiset.add_cons] at h
    exact Or.inl ⟨C', rfl, (Multiset.cons_inj_right χ).mp h.symm⟩

private lemma add_eq_cons₂_cases {α : Type*} {A C Γ : Multiset α} {a b : α}
    (h : A + C = a ::ₘ b ::ₘ Γ) :
    (∃ C' : Multiset α, C = a ::ₘ b ::ₘ C' ∧ Γ = A + C') ∨
      (∃ A' : Multiset α, A = a ::ₘ b ::ₘ A' ∧ Γ = A' + C) ∨
      (∃ A' C' : Multiset α, A = a ::ₘ A' ∧ C = b ::ₘ C' ∧ Γ = A' + C') ∨
      (∃ A' C' : Multiset α, A = b ::ₘ A' ∧ C = a ::ₘ C' ∧ Γ = A' + C') := by
  rcases add_eq_cons_cases h with ⟨C₁, rfl, h1⟩ | ⟨A₁, rfl, h1⟩
  · rcases add_eq_cons_cases h1.symm with ⟨C', rfl, h2⟩ | ⟨A', rfl, h2⟩
    · exact Or.inl ⟨C', rfl, h2⟩
    · exact Or.inr (Or.inr (Or.inr ⟨A', C₁, rfl, rfl, h2⟩))
  · rcases add_eq_cons_cases h1.symm with ⟨C', rfl, h2⟩ | ⟨A', rfl, h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨A₁, C', rfl, rfl, h2⟩))
    · exact Or.inr (Or.inl ⟨A', rfl, h2⟩)

private lemma add_eq_singleton_cases {α : Type*} {A C : Multiset α} {x : α}
    (h : A + C = ({x} : Multiset α)) :
    (A = {x} ∧ C = 0) ∨ (A = 0 ∧ C = {x}) := by
  have hcard := congrArg Multiset.card h
  rw [Multiset.card_add, Multiset.card_singleton] at hcard
  rcases Nat.eq_zero_or_pos A.card with hA0 | hApos
  · obtain rfl := Multiset.card_eq_zero.mp hA0
    rw [zero_add] at h
    exact Or.inr ⟨rfl, h⟩
  · have hC0 : C.card = 0 := by omega
    obtain rfl := Multiset.card_eq_zero.mp hC0
    rw [add_zero] at h
    exact Or.inl ⟨h, rfl⟩

private lemma cons_swap₂ {α : Type*} (a b c : α) (Γ : Multiset α) :
    a ::ₘ b ::ₘ c ::ₘ Γ = b ::ₘ c ::ₘ a ::ₘ Γ := by
  rw [Multiset.cons_swap a b]
  congr 1
  exact Multiset.cons_swap a c Γ

private lemma existsInterp_of_ax {c : Polarity} {p : P} {Γ₀ Γ Δ : Multiset (IntModalFormula P)}
    (hne : Γ₀ ≠ 0) (h : G4iMProves ⟨existsAx c p Γ₀ ::ₘ Γ, Δ⟩) :
    G4iMProves ⟨existsInterp c p Γ₀ ::ₘ Γ, Δ⟩ := by
  rw [existsInterp_ne_zero_parts hne]
  exact G4iMProves.and4_left₂ h

private lemma existsInterp_box_mem {c : Polarity} {p : P} {Γ₀ : Multiset (IntModalFormula P)}
    {φ : IntModalFormula P} (hφ : IntModalFormula.box φ ∈ Γ₀) :
    G4iMProves ⟨{existsInterp c p Γ₀}, {.box (existsInterp c p {φ})}⟩ := by
  have hne : Γ₀ ≠ 0 := by rintro rfl; simp at hφ
  rw [existsInterp_ne_zero_parts hne]
  refine G4iMProves.and4_left₄ ?_
  rw [existsModPart_def]
  refine G4iMProves.and3_left₁ ?_
  exact G4iMProves.conjListL_of_mem (List.mem_map_of_mem (mem_modalBoxList_iff.mpr hφ))

private lemma existsInterp_of_boxImp {c : Polarity} {p : P}
    {Γ₀ Γ Δ : Multiset (IntModalFormula P)} {ψ θ : IntModalFormula P}
    (himp : (IntModalFormula.box ψ).imp θ ∈ Γ₀)
    (h : G4iMProves
      ⟨(IntModalFormula.box (forallInterp c.dual p (seqOfFormula ψ))).imp
          (existsInterp c p (replaceFormula Γ₀ ((IntModalFormula.box ψ).imp θ) θ)) ::ₘ Γ,
        Δ⟩) :
    G4iMProves ⟨existsInterp c p Γ₀ ::ₘ Γ, Δ⟩ := by
  have hne : Γ₀ ≠ 0 := by rintro rfl; simp at himp
  rw [existsInterp_ne_zero_parts hne]
  refine G4iMProves.and4_left₄ ?_
  rw [existsModPart_def]
  refine G4iMProves.and3_left₂ ?_
  exact G4iMProves.conjListL_mem
    (List.mem_map.mpr ⟨(ψ, θ), mem_boxImpList_iff.mpr himp, rfl⟩) h

private lemma existsInterp_of_impBox {c : Polarity} {p : P}
    {Γ₀ Γ Δ : Multiset (IntModalFormula P)} {φ ψ θ : IntModalFormula P}
    (hmem : (φ, ψ, θ) ∈ impBoxTriples Γ₀)
    (h : G4iMProves ⟨existsInterp c p (replaceFormula Γ₀ ((IntModalFormula.box ψ).imp θ) θ) ::ₘ Γ,
      Δ⟩) :
    G4iMProves ⟨existsInterp c p Γ₀ ::ₘ Γ, Δ⟩ := by
  have himp := (mem_impBoxTriples_iff.mp hmem).2.1
  have hne : Γ₀ ≠ 0 := by rintro rfl; simp at himp
  rw [existsInterp_ne_zero_parts hne]
  refine G4iMProves.and4_left₄ ?_
  rw [existsModPart_def]
  refine G4iMProves.and3_left₃ ?_
  exact G4iMProves.conjListL_mem (List.mem_map.mpr ⟨(φ, ψ, θ), hmem, rfl⟩) h

private lemma forallInterp_of_rulePart {c : Polarity} {p : P} {S : ModalSequent P}
    (hnot : ¬ G4iMProves S) {Γ : Multiset (IntModalFormula P)}
    (h : G4iMProves ⟨Γ, {forallRulePart S (existsInterp c.dual p) (forallInterp c p)}⟩) :
    G4iMProves ⟨Γ, {forallInterp c p S}⟩ := by
  rw [forallInterp_of_not_proves_parts hnot]
  exact G4iMProves.or4_right₁ h

private lemma forallInterp_of_ax {c : Polarity} {p : P} {S : ModalSequent P}
    (hnot : ¬ G4iMProves S) {Γ : Multiset (IntModalFormula P)}
    (h : G4iMProves ⟨Γ, {forallAx c p S}⟩) :
    G4iMProves ⟨Γ, {forallInterp c p S}⟩ := by
  rw [forallInterp_of_not_proves_parts hnot]
  exact G4iMProves.or4_right₂ h

private lemma forallInterp_of_atPart {c : Polarity} {p : P} {S : ModalSequent P}
    (hnot : ¬ G4iMProves S) {Γ : Multiset (IntModalFormula P)}
    (h : G4iMProves ⟨Γ, {forallAtPart c p S (existsInterp c.dual p) (forallInterp c p)}⟩) :
    G4iMProves ⟨Γ, {forallInterp c p S}⟩ := by
  rw [forallInterp_of_not_proves_parts hnot]
  exact G4iMProves.or4_right₃ h

private lemma forallInterp_of_modPart {c : Polarity} {p : P} {S : ModalSequent P}
    (hnot : ¬ G4iMProves S) {Γ : Multiset (IntModalFormula P)}
    (h : G4iMProves ⟨Γ, {forallModPart S (forallInterp c p)}⟩) :
    G4iMProves ⟨Γ, {forallInterp c p S}⟩ := by
  rw [forallInterp_of_not_proves_parts hnot]
  exact G4iMProves.or4_right₄ h

/-! ### 2. Inductive Step for `(forall1)` (`aiml22.tex:844-861`) -/

private lemma forall1_rulePart {p : P} {w : Multiset (IntModalFormula P)}
    (ihEx : ∀ (c' : Polarity) (Γ' : Multiset (IntModalFormula P)),
      Multiset.IsDershowitzMannaLT Γ' w → ExistsInterpProp c' p Γ')
    (ihFa : ∀ (c' : Polarity) (T : ModalSequent P),
      Multiset.IsDershowitzMannaLT T.formMultiset w →
      T.IsSingleConclusion → ForallInterpProp c' p T)
    (c : Polarity) (S : ModalSequent P) (hSw : S.formMultiset = w) (hS : S.IsSingleConclusion) :
    G4iMProves ⟨forallRulePart S (existsInterp c.dual p) (forallInterp c p) ::ₘ S.ant,
      S.succ⟩ := by
  rw [forallRulePart_def]
  refine G4iMProves.disjListL (ModalSequent.isSingleConclusion_iff.mp hS) fun φ hφ ↦ ?_
  rcases List.mem_map.mp hφ with ⟨prems, hprems, rfl⟩
  let ctxList := prems.map fun T ↦ (existsInterp c.dual p T.ant).imp (forallInterp c p T)
  refine G4iMProves.conjListL_add ?_
  rw [add_comm]
  refine g4wRuleApps_free_context hprems (ctxList : Multiset (IntModalFormula P)) fun T hT ↦ ?_
  have hLT : Multiset.IsDershowitzMannaLT T.formMultiset w := by
    rw [← hSw]
    exact ModalSequent.weightLT_iff.mp (g4wRuleApps_weightLT hprems T hT)
  have hTSingle := g4wRuleApps_isSingleConclusion hprems hS T hT
  have hEx1 := existsInterpProp_one (ihEx c.dual T.ant (weightLT_ant_of_lt hLT))
  have hFa1 := forallInterpProp_one (ihFa c T hLT hTSingle)
  have himp := G4iMProves.impL_cut hEx1 hFa1
  have hmem : (existsInterp c.dual p T.ant).imp (forallInterp c p T) ∈
      (ctxList : Multiset (IntModalFormula P)) :=
    Multiset.mem_coe.mpr (List.mem_map_of_mem hT)
  obtain ⟨C', hC'⟩ := Multiset.exists_cons_of_mem hmem
  rw [hC', Multiset.add_cons]
  exact himp.weakL_mono (Multiset.cons_le_cons _ (Multiset.le_add_right T.ant C'))

private lemma forall1_atPart {p : P} {w : Multiset (IntModalFormula P)}
    (ihEx : ∀ (c' : Polarity) (Γ' : Multiset (IntModalFormula P)),
      Multiset.IsDershowitzMannaLT Γ' w → ExistsInterpProp c' p Γ')
    (ihFa : ∀ (c' : Polarity) (T : ModalSequent P),
      Multiset.IsDershowitzMannaLT T.formMultiset w →
      T.IsSingleConclusion → ForallInterpProp c' p T)
    (c : Polarity) (S : ModalSequent P) (hSw : S.formMultiset = w) (hS : S.IsSingleConclusion) :
    G4iMProves ⟨forallAtPart c p S (existsInterp c.dual p) (forallInterp c p) ::ₘ S.ant,
      S.succ⟩ := by
  rw [forallAtPart_def]
  refine G4iMProves.disjListL (ModalSequent.isSingleConclusion_iff.mp hS) fun φ hφ ↦ ?_
  rcases List.mem_map.mp hφ with ⟨⟨q, ψ⟩, hmem, rfl⟩
  dsimp only
  have himp : (IntModalFormula.var q).imp ψ ∈ S.ant := impAtomPairs_mem_imp hmem
  let S' := seqReplaceAnt S ((IntModalFormula.var q).imp ψ) ψ
  have hψ : ψ.weight < ((IntModalFormula.var q).imp ψ).weight := by simp; omega
  have hLT : Multiset.IsDershowitzMannaLT S'.formMultiset w := by
    rw [← hSw]
    exact ModalSequent.weightLT_iff.mp (seqReplaceAnt_weightLT himp hψ)
  have hS'Single : S'.IsSingleConclusion := seqReplaceAnt_isSingleConclusion hS
  have hEx1 := existsInterpProp_one (ihEx c.dual S'.ant (weightLT_ant_of_lt hLT))
  have hFa1 := forallInterpProp_one (ihFa c S' hLT hS'Single)
  have hcut := G4iMProves.impL_cut hEx1 hFa1
  obtain ⟨Γ, hΓ⟩ := Multiset.exists_cons_of_mem himp
  have hS'ant : S'.ant = ψ ::ₘ Γ := by
    rw [seqReplaceAnt_ant, hΓ, replaceFormula_cons_self]
  have hS'succ : S'.succ = S.succ := seqReplaceAnt_succ S ((IntModalFormula.var q).imp ψ) ψ
  let χ := (existsInterp c.dual p S'.ant).imp (forallInterp c p S')
  have h1 : G4iMProves ⟨.var q ::ₘ ψ ::ₘ (χ ::ₘ Γ), S.succ⟩ := by
    have hEqAnt : .var q ::ₘ ψ ::ₘ (χ ::ₘ Γ) = .var q ::ₘ χ ::ₘ S'.ant := by
      rw [hS'ant, Multiset.cons_swap ψ χ Γ]
    rw [hEqAnt, ← hS'succ]
    exact hcut.weakL (.var q)
  have h3 := G4iMProves.impAtomL_intro h1
  rw [Multiset.cons_swap ((IntModalFormula.var q).imp ψ) χ Γ, ← hΓ] at h3
  obtain ⟨d⟩ := g4iMProves_iff.mp h3
  exact g4iMProves_iff.mpr ⟨.andL d⟩

private lemma forall1_modPart {p : P} {w : Multiset (IntModalFormula P)}
    (ihFa : ∀ (c' : Polarity) (T : ModalSequent P),
      Multiset.IsDershowitzMannaLT T.formMultiset w →
      T.IsSingleConclusion → ForallInterpProp c' p T)
    (c : Polarity) (S : ModalSequent P) (hSw : S.formMultiset = w) (hS : S.IsSingleConclusion) :
    G4iMProves ⟨forallModPart S (forallInterp c p) ::ₘ S.ant, S.succ⟩ := by
  classical
  by_cases hbox : ∃ ψ : IntModalFormula P, S = ⟨0, {.box ψ}⟩
  · rcases hbox with ⟨ψ, rfl⟩
    rw [forallModPart_of_box]
    have hLT : Multiset.IsDershowitzMannaLT (seqOfFormula ψ).formMultiset w := by
      rw [← hSw]
      exact ModalSequent.weightLT_iff.mp (seqOfFormula_weightLT_box_succ ψ)
    have hFa1 :=
      forallInterpProp_one (ihFa c (seqOfFormula ψ) hLT (seqOfFormula_isSingleConclusion ψ))
    rw [seqOfFormula_ant, seqOfFormula_succ] at hFa1
    exact G4iMProves.modal_intro (by simpa using hFa1)
  · have hne : ∀ ψ : IntModalFormula P, S ≠ ⟨0, {.box ψ}⟩ := fun ψ h ↦ hbox ⟨ψ, h⟩
    rw [forallModPart_of_ne_box hne]
    refine G4iMProves.orL_elim
      (G4iMProves.disjListL (ModalSequent.isSingleConclusion_iff.mp hS) fun φ hφ ↦ ?_)
      (G4iMProves.disjListL (ModalSequent.isSingleConclusion_iff.mp hS) fun φ hφ ↦ ?_)
    · rcases List.mem_map.mp hφ with ⟨⟨ψ, θ⟩, hmem, rfl⟩
      dsimp only
      have himp : (IntModalFormula.box ψ).imp θ ∈ S.ant := mem_boxImpList_iff.mp hmem
      let S' := seqReplaceAnt S ((IntModalFormula.box ψ).imp θ) θ
      let Sψ := seqOfFormula ψ
      have hψ := IntModalFormula.weight_pos ψ
      have hLT' : Multiset.IsDershowitzMannaLT S'.formMultiset w := by
        rw [← hSw]
        exact ModalSequent.weightLT_iff.mp (seqReplaceAnt_weightLT himp (by simp; omega))
      have hLTψ : Multiset.IsDershowitzMannaLT Sψ.formMultiset w := by
        rw [← hSw]
        exact ModalSequent.weightLT_iff.mp (seqOfFormula_weightLT_seq himp)
      have hFaψ := forallInterpProp_one (ihFa c Sψ hLTψ (seqOfFormula_isSingleConclusion ψ))
      rw [seqOfFormula_ant, seqOfFormula_succ] at hFaψ
      have hFa' := forallInterpProp_one (ihFa c S' hLT' (seqReplaceAnt_isSingleConclusion hS))
      obtain ⟨Γ, hΓ⟩ := Multiset.exists_cons_of_mem himp
      have hS'ant : S'.ant = θ ::ₘ Γ := by
        rw [seqReplaceAnt_ant, hΓ, replaceFormula_cons_self]
      have hS'succ : S'.succ = S.succ := seqReplaceAnt_succ S ((IntModalFormula.box ψ).imp θ) θ
      rw [hS'ant, hS'succ, Multiset.cons_swap (forallInterp c p S') θ Γ] at hFa'
      have h2 := hFa'.weakL (.box (forallInterp c p Sψ))
      have h3 := G4iMProves.impModalL_intro (by simpa using hFaψ) h2
      rw [Multiset.cons_swap ((IntModalFormula.box ψ).imp θ) (forallInterp c p S') Γ, ← hΓ,
        Multiset.cons_swap (.box (forallInterp c p Sψ)) (forallInterp c p S') S.ant] at h3
      obtain ⟨d⟩ := g4iMProves_iff.mp h3
      exact g4iMProves_iff.mpr ⟨.andL d⟩
    · rcases List.mem_map.mp hφ with ⟨⟨φ, ψ, θ⟩, hmem, rfl⟩
      dsimp only
      obtain ⟨hφmem, himp, hprov⟩ := mem_impBoxTriples_iff.mp hmem
      let S' := seqReplaceAnt S ((IntModalFormula.box ψ).imp θ) θ
      have hψ := IntModalFormula.weight_pos ψ
      have hLT' : Multiset.IsDershowitzMannaLT S'.formMultiset w := by
        rw [← hSw]
        exact ModalSequent.weightLT_iff.mp (seqReplaceAnt_weightLT himp (by simp; omega))
      have hFa' := forallInterpProp_one (ihFa c S' hLT' (seqReplaceAnt_isSingleConclusion hS))
      obtain ⟨Γ, hΓ⟩ := Multiset.exists_cons_of_mem himp
      have hφΓ : IntModalFormula.box φ ∈ Γ := by
        rw [hΓ] at hφmem
        exact (Multiset.mem_cons.mp hφmem).resolve_left (by nofun)
      obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hφΓ
      have hS'ant : S'.ant = θ ::ₘ .box φ ::ₘ Γ' := by
        rw [seqReplaceAnt_ant, hΓ, replaceFormula_cons_self]
      have hS'succ : S'.succ = S.succ := seqReplaceAnt_succ S ((IntModalFormula.box ψ).imp θ) θ
      rw [hS'ant, hS'succ, cons_swap₂ (forallInterp c p S') θ (.box φ) Γ',
        Multiset.cons_swap θ (.box φ) (forallInterp c p S' ::ₘ Γ')] at hFa'
      have h3 := G4iMProves.impModalL_intro hprov hFa'
      rw [← cons_swap₂ (forallInterp c p S') (.box φ) ((IntModalFormula.box ψ).imp θ) Γ',
        Multiset.cons_swap (.box φ) ((IntModalFormula.box ψ).imp θ) Γ', ← hΓ] at h3
      exact h3

/-- Inductive step proof of $(forall1)$ (`aiml22.tex:844-861`). -/
theorem forallInterp_step_one {p : P} {w : Multiset (IntModalFormula P)}
    (ihEx : ∀ (c' : Polarity) (Γ' : Multiset (IntModalFormula P)),
      Multiset.IsDershowitzMannaLT Γ' w → ExistsInterpProp c' p Γ')
    (ihFa : ∀ (c' : Polarity) (T : ModalSequent P),
      Multiset.IsDershowitzMannaLT T.formMultiset w →
      T.IsSingleConclusion → ForallInterpProp c' p T) :
    ∀ (c : Polarity) (S : ModalSequent P),
      S.formMultiset = w → S.IsSingleConclusion →
      G4iMProves ⟨forallInterp c p S ::ₘ S.ant, S.succ⟩ := by
  classical
  intro c S hSw hS
  by_cases hprov : G4iMProves S
  · rw [forallInterp_of_proves hprov]
    exact hprov.weakL .top
  · rw [forallInterp_of_not_proves_parts hprov]
    exact G4iMProves.or4_left
      (forall1_rulePart ihEx ihFa c S hSw hS)
      (forallAx_forall1 c p S hS)
      (forall1_atPart ihEx ihFa c S hSw hS)
      (forall1_modPart ihFa c S hSw hS)

/-! ### 3. Inductive Step for `(forall2)` (`aiml22.tex:862-993`) -/

private lemma forall2_of_g4wRuleApps_provable {p : P} {w : Multiset (IntModalFormula P)}
    (ihFa : ∀ (c' : Polarity) (T : ModalSequent P),
      Multiset.IsDershowitzMannaLT T.formMultiset w →
      T.IsSingleConclusion → ForallInterpProp c' p T)
    (c : Polarity) {S : ModalSequent P} (hSw : S.formMultiset = w) (hS : S.IsSingleConclusion)
    (hnot : ¬ G4iMProves S) {C : Multiset (IntModalFormula P)}
    (hfree : p ∉ IntModalFormula.multisetSignedVars c C)
    {prems : List (ModalSequent P)} (hprems : prems ∈ g4wRuleApps S)
    (h : ∀ U ∈ prems, G4iMProves ⟨U.ant + C, U.succ⟩) :
    G4iMProves ⟨existsInterp c.dual p S.ant ::ₘ C, {forallInterp c p S}⟩ := by
  refine G4iMProves.weakL (existsInterp c.dual p S.ant) (forallInterp_of_rulePart hnot ?_)
  rw [forallRulePart_def]
  refine G4iMProves.disjListR_mem (List.mem_map_of_mem hprems)
    (G4iMProves.conjListR fun φ hφ ↦ ?_)
  rcases List.mem_map.mp hφ with ⟨U, hU, rfl⟩
  have hLT : Multiset.IsDershowitzMannaLT U.formMultiset w := by
    rw [← hSw]
    exact ModalSequent.weightLT_iff.mp (g4wRuleApps_weightLT hprems U hU)
  have hUSingle := g4wRuleApps_isSingleConclusion hprems hS U hU
  exact G4iMProves.impR_intro (forallInterpProp_two (ihFa c U hLT hUSingle) hfree (h U hU))

private lemma forall2_impAtomL {p : P} {w : Multiset (IntModalFormula P)}
    (ihFa : ∀ (c' : Polarity) (T : ModalSequent P),
      Multiset.IsDershowitzMannaLT T.formMultiset w →
      T.IsSingleConclusion → ForallInterpProp c' p T)
    {c : Polarity} {S : ModalSequent P} (hSw : S.formMultiset = w) (hS : S.IsSingleConclusion)
    (hnot : ¬ G4iMProves S) {C : Multiset (IntModalFormula P)}
    (hfree : p ∉ IntModalFormula.multisetSignedVars c C)
    {q : P} {Γ Δ : Multiset (IntModalFormula P)} {ψ : IntModalFormula P}
    (d' : G4iMDeriv ⟨.var q ::ₘ ψ ::ₘ Γ, Δ⟩)
    (ih : ∀ C', (⟨.var q ::ₘ ψ ::ₘ Γ, Δ⟩ : ModalSequent P) = ⟨S.ant + C', S.succ⟩ →
      p ∉ IntModalFormula.multisetSignedVars c C' →
      G4iMProves ⟨existsInterp c.dual p S.ant ::ₘ C', {forallInterp c p S}⟩)
    (hA : S.ant + C = .var q ::ₘ (IntModalFormula.var q).imp ψ ::ₘ Γ)
    (hD : S.succ = Δ) :
    G4iMProves ⟨existsInterp c.dual p S.ant ::ₘ C, {forallInterp c p S}⟩ := by
  rcases add_eq_cons₂_cases hA with
    ⟨C', rfl, rfl⟩ | ⟨A', hSant, rfl⟩ | ⟨A', C', hSant, rfl, rfl⟩ | ⟨A', C', hSant, rfl, rfl⟩
  · have hfree' : p ∉ IntModalFormula.multisetSignedVars c (.var q ::ₘ ψ ::ₘ C') := by
      simp only [IntModalFormula.multisetSignedVars_cons, IntModalFormula.signedVars_imp,
        Set.mem_union, not_or] at hfree ⊢
      exact ⟨hfree.1, hfree.2.1.2, hfree.2.2⟩
    have hIH := ih (.var q ::ₘ ψ ::ₘ C')
      (by rw [hD, Multiset.add_cons, Multiset.add_cons]) hfree'
    rw [cons_swap₂ (existsInterp c.dual p S.ant) (.var q) ψ C'] at hIH
    have hStep := G4iMProves.impAtomL_intro hIH
    rwa [← cons_swap₂ (existsInterp c.dual p S.ant) (.var q) ((IntModalFormula.var q).imp ψ) C']
      at hStep
  · have hq : IntModalFormula.var q ∈ S.ant := hSant ▸ Multiset.mem_cons_self _ _
    have himp : (IntModalFormula.var q).imp ψ ∈ S.ant :=
      hSant ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
    obtain ⟨prems, hprems, rfl⟩ := exists_g4wRuleApps_impAtomL hq himp
    refine forall2_of_g4wRuleApps_provable ihFa c hSw hS hnot hfree hprems fun U hU ↦ ?_
    rw [List.mem_singleton.mp hU]
    have hrep : replaceFormula S.ant ((IntModalFormula.var q).imp ψ) ψ = .var q ::ₘ ψ ::ₘ A' := by
      rw [hSant, Multiset.cons_swap, replaceFormula_cons_self, Multiset.cons_swap]
    rw [hrep, Multiset.cons_add, Multiset.cons_add, hD]
    exact g4iMProves_iff.mpr ⟨d'⟩
  · have hqFree : p ∉ (IntModalFormula.var q).signedVars c.dual := by
      simp only [IntModalFormula.multisetSignedVars_cons, IntModalFormula.signedVars_imp,
        Set.mem_union, not_or] at hfree
      exact hfree.1.1
    have hfree' : p ∉ IntModalFormula.multisetSignedVars c (ψ ::ₘ C') := by
      simp only [IntModalFormula.multisetSignedVars_cons, IntModalFormula.signedVars_imp,
        Set.mem_union, not_or] at hfree ⊢
      exact ⟨hfree.1.2, hfree.2⟩
    have hPrem := ih (ψ ::ₘ C') (by rw [hD, hSant, Multiset.cons_add, Multiset.add_cons]) hfree'
    rw [Multiset.cons_swap (existsInterp c.dual p S.ant) ψ C'] at hPrem
    have hax : (⟨S.ant + 0, {.var q}⟩ : ModalSequent P).IsG4iMAxiom := by
      rw [add_zero, hSant]
      exact ModalSequent.isG4iMAxiom_ax q A'
    have hAxFree : p ∉ (⟨0, {.var q}⟩ : ModalSequent P).signedVars c.dual := by
      simpa [ModalSequent.signedVars_def] using hqFree
    have hqAx := existsAx_exists2 c.dual p S.ant 0 {.var q} hAxFree hax
    have hne : S.ant ≠ 0 := by rw [hSant]; exact Multiset.cons_ne_zero
    have hqEx := (existsInterp_of_ax hne hqAx).weakL_add C'
    rw [Multiset.add_cons, add_zero] at hqEx
    have hcut := G4iMProves.impL_cut hqEx hPrem
    rwa [Multiset.cons_swap ((IntModalFormula.var q).imp ψ) (existsInterp c.dual p S.ant) C']
      at hcut
  · have hqFree : p ∉ (IntModalFormula.var q).signedVars c := by
      simp only [IntModalFormula.multisetSignedVars_cons, Set.mem_union, not_or] at hfree
      exact hfree.1
    have himp : (IntModalFormula.var q).imp ψ ∈ S.ant := hSant ▸ Multiset.mem_cons_self _ _
    let S' := seqReplaceAnt S ((IntModalFormula.var q).imp ψ) ψ
    have hψ : ψ.weight < ((IntModalFormula.var q).imp ψ).weight := by simp; omega
    have hLT : Multiset.IsDershowitzMannaLT S'.formMultiset w := by
      rw [← hSw]
      exact ModalSequent.weightLT_iff.mp (seqReplaceAnt_weightLT himp hψ)
    have hS'ant : S'.ant = ψ ::ₘ A' := by rw [seqReplaceAnt_ant, hSant, replaceFormula_cons_self]
    have hS'prov : G4iMProves ⟨S'.ant + (.var q ::ₘ C'), S'.succ⟩ := by
      rw [hS'ant, seqReplaceAnt_succ, Multiset.cons_add, Multiset.add_cons,
        Multiset.cons_swap ψ (.var q), hD]
      exact g4iMProves_iff.mpr ⟨d'⟩
    have hIH := forallInterpProp_two (ihFa c S' hLT (seqReplaceAnt_isSingleConclusion hS))
      hfree hS'prov
    have hmem : (q, ψ) ∈ impAtomPairs c p S.ant :=
      mem_impAtomPairs_iff.mpr ⟨himp, hqFree⟩
    refine G4iMProves.weakL (existsInterp c.dual p S.ant) (forallInterp_of_atPart hnot ?_)
    rw [forallAtPart_def]
    refine G4iMProves.disjListR_mem (List.mem_map.mpr ⟨(q, ψ), hmem, rfl⟩) ?_
    refine G4iMProves.andR_intro ?_ (G4iMProves.impR_intro hIH)
    exact G4iMProves.id_formula (.var q) C'

private lemma forall2_impImpL {p : P} {w : Multiset (IntModalFormula P)}
    (hExS : ∀ (c' : Polarity) (S : ModalSequent P),
      S.formMultiset = w → ExistsInterpProp c' p S.ant)
    (ihFa : ∀ (c' : Polarity) (T : ModalSequent P),
      Multiset.IsDershowitzMannaLT T.formMultiset w →
      T.IsSingleConclusion → ForallInterpProp c' p T)
    {c : Polarity} {S : ModalSequent P} (hSw : S.formMultiset = w) (hS : S.IsSingleConclusion)
    (hnot : ¬ G4iMProves S) {C : Multiset (IntModalFormula P)}
    (hfree : p ∉ IntModalFormula.multisetSignedVars c C)
    {Γ Δ : Multiset (IntModalFormula P)} {φ₁ φ₂ ψ : IntModalFormula P}
    (d₁ : G4iMDeriv ⟨φ₂.imp ψ ::ₘ Γ, {φ₁.imp φ₂}⟩) (d₂ : G4iMDeriv ⟨ψ ::ₘ Γ, Δ⟩)
    (ih₂ : ∀ C', (⟨ψ ::ₘ Γ, Δ⟩ : ModalSequent P) = ⟨S.ant + C', S.succ⟩ →
      p ∉ IntModalFormula.multisetSignedVars c C' →
      G4iMProves ⟨existsInterp c.dual p S.ant ::ₘ C', {forallInterp c p S}⟩)
    (hA : S.ant + C = (φ₁.imp φ₂).imp ψ ::ₘ Γ) (hD : S.succ = Δ) :
    G4iMProves ⟨existsInterp c.dual p S.ant ::ₘ C, {forallInterp c p S}⟩ := by
  rcases add_eq_cons_cases hA with ⟨C', rfl, rfl⟩ | ⟨A', hSant, rfl⟩
  · have hfree₂ : p ∉ IntModalFormula.multisetSignedVars c (ψ ::ₘ C') := by
      simp only [IntModalFormula.multisetSignedVars_cons, IntModalFormula.signedVars_imp,
        Set.mem_union, not_or] at hfree ⊢
      exact ⟨hfree.1.2, hfree.2⟩
    have hIH₂ := ih₂ (ψ ::ₘ C') (by rw [hD, Multiset.add_cons]) hfree₂
    have hfree₁ : p ∉ (⟨φ₂.imp ψ ::ₘ C', {φ₁.imp φ₂}⟩ : ModalSequent P).signedVars c.dual := by
      simp only [ModalSequent.signedVars_def, IntModalFormula.multisetSignedVars_cons,
        IntModalFormula.multisetSignedVars_singleton, IntModalFormula.signedVars_imp,
        Polarity.dual_dual, Set.mem_union] at hfree ⊢
      tauto
    have hprov₁ : G4iMProves ⟨S.ant + (φ₂.imp ψ ::ₘ C'), {φ₁.imp φ₂}⟩ := by
      rw [Multiset.add_cons]
      exact g4iMProves_iff.mpr ⟨d₁⟩
    have hIH₁ := existsInterpProp_two (hExS c.dual S hSw) (by simp) hfree₁ hprov₁
    rw [Multiset.cons_swap (existsInterp c.dual p S.ant) (φ₂.imp ψ) C'] at hIH₁
    rw [Multiset.cons_swap (existsInterp c.dual p S.ant) ψ C'] at hIH₂
    obtain ⟨e₁⟩ := g4iMProves_iff.mp hIH₁
    obtain ⟨e₂⟩ := g4iMProves_iff.mp hIH₂
    rw [Multiset.cons_swap (existsInterp c.dual p S.ant) ((φ₁.imp φ₂).imp ψ) C']
    exact g4iMProves_iff.mpr ⟨.impImpL e₁ e₂⟩
  · obtain ⟨prems, hprems, rfl⟩ := exists_g4wRuleApps_impImpL hSant
    refine forall2_of_g4wRuleApps_provable ihFa c hSw hS hnot hfree hprems fun U hU ↦ ?_
    rcases List.mem_cons.mp hU with rfl | hU'
    · rw [Multiset.cons_add]
      exact g4iMProves_iff.mpr ⟨d₁⟩
    · rw [List.mem_singleton.mp hU', Multiset.cons_add, hD]
      exact g4iMProves_iff.mpr ⟨d₂⟩

private lemma forall2_impModalL {p : P} {w : Multiset (IntModalFormula P)}
    (ihEx : ∀ (c' : Polarity) (Γ' : Multiset (IntModalFormula P)),
      Multiset.IsDershowitzMannaLT Γ' w → ExistsInterpProp c' p Γ')
    (ihFa : ∀ (c' : Polarity) (T : ModalSequent P),
      Multiset.IsDershowitzMannaLT T.formMultiset w →
      T.IsSingleConclusion → ForallInterpProp c' p T)
    {c : Polarity} {S : ModalSequent P} (hSw : S.formMultiset = w) (hS : S.IsSingleConclusion)
    (hnot : ¬ G4iMProves S) {C : Multiset (IntModalFormula P)}
    (hfree : p ∉ IntModalFormula.multisetSignedVars c C)
    {Γ Δ : Multiset (IntModalFormula P)} {φ ψ θ : IntModalFormula P}
    (d₁ : G4iMDeriv ⟨{φ}, {ψ}⟩) (d₂ : G4iMDeriv ⟨.box φ ::ₘ θ ::ₘ Γ, Δ⟩)
    (ih₂ : ∀ C', (⟨.box φ ::ₘ θ ::ₘ Γ, Δ⟩ : ModalSequent P) = ⟨S.ant + C', S.succ⟩ →
      p ∉ IntModalFormula.multisetSignedVars c C' →
      G4iMProves ⟨existsInterp c.dual p S.ant ::ₘ C', {forallInterp c p S}⟩)
    (hA : S.ant + C = .box φ ::ₘ (IntModalFormula.box ψ).imp θ ::ₘ Γ)
    (hD : S.succ = Δ) :
    G4iMProves ⟨existsInterp c.dual p S.ant ::ₘ C, {forallInterp c p S}⟩ := by
  classical
  rcases add_eq_cons₂_cases hA with
    ⟨C', rfl, rfl⟩ | ⟨A', hSant, rfl⟩ | ⟨A', C', hSant, rfl, rfl⟩ | ⟨A', C', hSant, rfl, rfl⟩
  · have hfree' : p ∉ IntModalFormula.multisetSignedVars c (.box φ ::ₘ θ ::ₘ C') := by
      simp only [IntModalFormula.multisetSignedVars_cons, IntModalFormula.signedVars_box,
        IntModalFormula.signedVars_imp, Set.mem_union, not_or] at hfree ⊢
      exact ⟨hfree.1, hfree.2.1.2, hfree.2.2⟩
    have hIH := ih₂ (.box φ ::ₘ θ ::ₘ C')
      (by rw [hD, Multiset.add_cons, Multiset.add_cons]) hfree'
    rw [cons_swap₂ (existsInterp c.dual p S.ant) (.box φ) θ C'] at hIH
    obtain ⟨e⟩ := g4iMProves_iff.mp hIH
    rw [cons_swap₂ (existsInterp c.dual p S.ant) (.box φ) ((IntModalFormula.box ψ).imp θ) C']
    exact g4iMProves_iff.mpr ⟨.impModalL d₁ e⟩
  · have hφ : IntModalFormula.box φ ∈ S.ant := hSant ▸ Multiset.mem_cons_self _ _
    have himp : (IntModalFormula.box ψ).imp θ ∈ S.ant :=
      hSant ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
    have hmem : (φ, ψ, θ) ∈ impBoxTriples S.ant :=
      mem_impBoxTriples_iff.mpr ⟨hφ, himp, g4iMProves_iff.mpr ⟨d₁⟩⟩
    let S' := seqReplaceAnt S ((IntModalFormula.box ψ).imp θ) θ
    have hψ := IntModalFormula.weight_pos ψ
    have hLT : Multiset.IsDershowitzMannaLT S'.formMultiset w := by
      rw [← hSw]
      exact ModalSequent.weightLT_iff.mp (seqReplaceAnt_weightLT himp (by simp; omega))
    have hS'ant : S'.ant = .box φ ::ₘ θ ::ₘ A' := by
      rw [seqReplaceAnt_ant, hSant, Multiset.cons_swap, replaceFormula_cons_self,
        Multiset.cons_swap]
    have hS'prov : G4iMProves ⟨S'.ant + C, S'.succ⟩ := by
      rw [hS'ant, seqReplaceAnt_succ, Multiset.cons_add, Multiset.cons_add, hD]
      exact g4iMProves_iff.mpr ⟨d₂⟩
    have hIH := forallInterpProp_two (ihFa c S' hLT (seqReplaceAnt_isSingleConclusion hS))
      hfree hS'prov
    dsimp only [S'] at hIH
    rw [seqReplaceAnt_ant] at hIH
    have hEx := existsInterp_of_impBox hmem hIH
    have hne : ∀ χ : IntModalFormula P, S ≠ ⟨0, {.box χ}⟩ := fun χ hEq ↦ by
      have h0 : S.ant = 0 := congrArg ModalSequent.ant hEq
      rw [h0] at hSant
      exact Multiset.cons_ne_zero hSant.symm
    refine forallInterp_of_modPart hnot ?_
    rw [forallModPart_of_ne_box hne]
    refine G4iMProves.orR₁_intro ?_
    exact G4iMProves.disjListR_mem (List.mem_map.mpr ⟨(φ, ψ, θ), hmem, rfl⟩) hEx
  · have hψFree : p ∉ ψ.signedVars c.dual := by
      simp only [IntModalFormula.multisetSignedVars_cons, IntModalFormula.signedVars_imp,
        IntModalFormula.signedVars_box, Set.mem_union, not_or] at hfree
      exact hfree.1.1
    have hfree' : p ∉ IntModalFormula.multisetSignedVars c (θ ::ₘ C') := by
      simp only [IntModalFormula.multisetSignedVars_cons, IntModalFormula.signedVars_imp,
        Set.mem_union, not_or] at hfree ⊢
      exact ⟨hfree.1.2, hfree.2⟩
    have hPrem := ih₂ (θ ::ₘ C') (by rw [hD, hSant, Multiset.cons_add, Multiset.add_cons]) hfree'
    have hφ : IntModalFormula.box φ ∈ S.ant := hSant ▸ Multiset.mem_cons_self _ _
    have hLTφ : Multiset.IsDershowitzMannaLT ({φ} : Multiset (IntModalFormula P)) w := by
      have h1 : Multiset.IsDershowitzMannaLT ({φ} : Multiset (IntModalFormula P)) S.ant :=
        weightLT_singleton_box hφ
      rw [← hSw]
      rcases eq_or_ne S.ant S.formMultiset with heq | hne
      · rwa [← heq]
      · exact h1.trans (IntModalFormula.isDershowitzMannaLT_of_le_of_ne
          (by rw [ModalSequent.formMultiset_def]; exact le_self_add) hne)
    have hfreeφ : p ∉ (⟨0, {ψ}⟩ : ModalSequent P).signedVars c.dual := by
      simpa [ModalSequent.signedVars_def] using hψFree
    have hExφ := existsInterpProp_two (ihEx c.dual {φ} hLTφ) (by simp) hfreeφ
      (by simpa using g4iMProves_iff.mpr ⟨d₁⟩)
    rw [Multiset.cons_swap (existsInterp c.dual p S.ant) θ C'] at hPrem
    have hPremW := hPrem.weakL (.box (existsInterp c.dual p {φ}))
    have hImpM := G4iMProves.impModalL_intro hExφ hPremW
    rw [Multiset.cons_swap ((IntModalFormula.box ψ).imp θ)
        (existsInterp c.dual p S.ant) C'] at hImpM
    have hBox := existsInterp_box_mem (c := c.dual) (p := p) hφ
    have hCut := G4iMProves.cut_add hBox hImpM
    rw [Multiset.singleton_add] at hCut
    exact hCut.contrL (existsInterp c.dual p S.ant)
  · have hφFree : p ∉ φ.signedVars c := by
      simp only [IntModalFormula.multisetSignedVars_cons, IntModalFormula.signedVars_box,
        Set.mem_union, not_or] at hfree
      exact hfree.1
    have himp : (IntModalFormula.box ψ).imp θ ∈ S.ant := hSant ▸ Multiset.mem_cons_self _ _
    let S' := seqReplaceAnt S ((IntModalFormula.box ψ).imp θ) θ
    let Sψ := seqOfFormula ψ
    have hψ := IntModalFormula.weight_pos ψ
    have hLT' : Multiset.IsDershowitzMannaLT S'.formMultiset w := by
      rw [← hSw]
      exact ModalSequent.weightLT_iff.mp (seqReplaceAnt_weightLT himp (by simp; omega))
    have hLTψ : Multiset.IsDershowitzMannaLT Sψ.formMultiset w := by
      rw [← hSw]
      exact ModalSequent.weightLT_iff.mp (seqOfFormula_weightLT_seq himp)
    have hfreeφ : p ∉ IntModalFormula.multisetSignedVars c {φ} := by
      simpa using hφFree
    have hSψprov : G4iMProves ⟨Sψ.ant + {φ}, Sψ.succ⟩ := by
      rw [seqOfFormula_ant, seqOfFormula_succ, zero_add]
      exact g4iMProves_iff.mpr ⟨d₁⟩
    have hFaψ := forallInterpProp_two (ihFa c Sψ hLTψ (seqOfFormula_isSingleConclusion ψ))
      hfreeφ hSψprov
    rw [seqOfFormula_ant, existsInterp_zero] at hFaψ
    have hBox : G4iMProves ⟨{.box φ}, {.box (forallInterp c p Sψ)}⟩ :=
      G4iMProves.modal_intro (G4iMProves.cut_topL hFaψ)
    have hBoxC : G4iMProves ⟨.box φ ::ₘ C', {.box (forallInterp c p Sψ)}⟩ := by
      have h1 := hBox.weakL_add C'
      rwa [add_comm C' {.box φ}, Multiset.singleton_add] at h1
    have hS'ant : S'.ant = θ ::ₘ A' := by rw [seqReplaceAnt_ant, hSant, replaceFormula_cons_self]
    have hS'prov : G4iMProves ⟨S'.ant + (.box φ ::ₘ C'), S'.succ⟩ := by
      rw [hS'ant, seqReplaceAnt_succ, Multiset.cons_add, Multiset.add_cons,
        Multiset.cons_swap θ (.box φ), hD]
      exact g4iMProves_iff.mpr ⟨d₂⟩
    have hFa' := forallInterpProp_two (ihFa c S' hLT' (seqReplaceAnt_isSingleConclusion hS))
      hfree hS'prov
    have hImp := G4iMProves.impL_cut hBoxC hFa'
    dsimp only [S', Sψ] at hImp
    have hImp' : G4iMProves
        ⟨(IntModalFormula.box (forallInterp c.dual.dual p (seqOfFormula ψ))).imp
            (existsInterp c.dual p
              (replaceFormula S.ant ((IntModalFormula.box ψ).imp θ) θ)) ::ₘ
          .box φ ::ₘ C', {forallInterp c p S'}⟩ := by
      simpa only [Polarity.dual_dual, seqReplaceAnt_ant] using hImp
    have hExLeft := existsInterp_of_boxImp himp hImp'
    have hBoxRight := hBoxC.weakL (existsInterp c.dual p S.ant)
    have hAnd := G4iMProves.andR_intro hExLeft hBoxRight
    have hne : ∀ χ : IntModalFormula P, S ≠ ⟨0, {.box χ}⟩ := fun χ hEq ↦ by
      have h0 : S.ant = 0 := congrArg ModalSequent.ant hEq
      rw [h0] at hSant
      exact Multiset.cons_ne_zero hSant.symm
    refine forallInterp_of_modPart hnot ?_
    rw [forallModPart_of_ne_box hne]
    refine G4iMProves.orR₀_intro ?_
    exact G4iMProves.disjListR_mem
      (List.mem_map.mpr ⟨(ψ, θ), mem_boxImpList_iff.mpr himp, rfl⟩) hAnd

private lemma forall2_deriv {p : P} {w : Multiset (IntModalFormula P)}
    (ihEx : ∀ (c' : Polarity) (Γ' : Multiset (IntModalFormula P)),
      Multiset.IsDershowitzMannaLT Γ' w → ExistsInterpProp c' p Γ')
    (hExS : ∀ (c' : Polarity) (S : ModalSequent P),
      S.formMultiset = w → ExistsInterpProp c' p S.ant)
    (ihFa : ∀ (c' : Polarity) (T : ModalSequent P),
      Multiset.IsDershowitzMannaLT T.formMultiset w →
      T.IsSingleConclusion → ForallInterpProp c' p T)
    {c : Polarity} {S : ModalSequent P} (hSw : S.formMultiset = w) (hS : S.IsSingleConclusion)
    (hnot : ¬ G4iMProves S) :
    ∀ {T : ModalSequent P}, G4iMDeriv T →
      ∀ C : Multiset (IntModalFormula P),
        T = ⟨S.ant + C, S.succ⟩ →
        p ∉ IntModalFormula.multisetSignedVars c C →
        G4iMProves ⟨existsInterp c.dual p S.ant ::ₘ C, {forallInterp c p S}⟩ := by
  intro T d
  induction d with
  | ax q Γ =>
    intro C hEq hfree
    have hax : (⟨S.ant + C, S.succ⟩ : ModalSequent P).IsG4iMAxiom :=
      hEq ▸ ModalSequent.isG4iMAxiom_ax q Γ
    exact (forallInterp_of_ax hnot (forallAx_forall2 c p S C hfree hax)).weakL
      (existsInterp c.dual p S.ant)
  | botL Γ Δ hΔ =>
    intro C hEq hfree
    have hax : (⟨S.ant + C, S.succ⟩ : ModalSequent P).IsG4iMAxiom :=
      hEq ▸ ModalSequent.isG4iMAxiom_botL Γ Δ hΔ
    exact (forallInterp_of_ax hnot (forallAx_forall2 c p S C hfree hax)).weakL
      (existsInterp c.dual p S.ant)
  | @andL Γ Δ φ ψ d' ih =>
    intro C hEq hfree
    have hA : S.ant + C = φ.and ψ ::ₘ Γ := (congrArg ModalSequent.ant hEq).symm
    have hD : S.succ = Δ := (congrArg ModalSequent.succ hEq).symm
    rcases add_eq_cons_cases hA with ⟨C', rfl, rfl⟩ | ⟨A', hSant, rfl⟩
    · have hfree' : p ∉ IntModalFormula.multisetSignedVars c (φ ::ₘ ψ ::ₘ C') := by
        simp only [IntModalFormula.multisetSignedVars_cons, IntModalFormula.signedVars_and,
          Set.mem_union, not_or] at hfree ⊢
        exact ⟨hfree.1.1, hfree.1.2, hfree.2⟩
      have hIH := ih (φ ::ₘ ψ ::ₘ C') (by rw [hD, Multiset.add_cons, Multiset.add_cons]) hfree'
      rw [cons_swap₂ (existsInterp c.dual p S.ant) φ ψ C'] at hIH
      obtain ⟨e⟩ := g4iMProves_iff.mp hIH
      rw [Multiset.cons_swap (existsInterp c.dual p S.ant) (φ.and ψ) C']
      exact g4iMProves_iff.mpr ⟨.andL e⟩
    · obtain ⟨prems, hprems, rfl⟩ := exists_g4wRuleApps_andL hSant
      refine forall2_of_g4wRuleApps_provable ihFa c hSw hS hnot hfree hprems fun U hU ↦ ?_
      rw [List.mem_singleton.mp hU, Multiset.cons_add, Multiset.cons_add, hD]
      exact g4iMProves_iff.mpr ⟨d'⟩
  | @andR Γ φ₁ φ₂ d₁ d₂ _ _ =>
    intro C hEq hfree
    have hA : S.ant + C = Γ := (congrArg ModalSequent.ant hEq).symm
    have hD : S.succ = {φ₁.and φ₂} := (congrArg ModalSequent.succ hEq).symm
    obtain ⟨prems, hprems, rfl⟩ := exists_g4wRuleApps_andR hD
    refine forall2_of_g4wRuleApps_provable ihFa c hSw hS hnot hfree hprems fun U hU ↦ ?_
    rcases List.mem_cons.mp hU with rfl | hU'
    · rw [hA]; exact g4iMProves_iff.mpr ⟨d₁⟩
    · rw [List.mem_singleton.mp hU', hA]; exact g4iMProves_iff.mpr ⟨d₂⟩
  | @orL Γ Δ φ ψ d₁ d₂ ih₁ ih₂ =>
    intro C hEq hfree
    have hA : S.ant + C = φ.or ψ ::ₘ Γ := (congrArg ModalSequent.ant hEq).symm
    have hD : S.succ = Δ := (congrArg ModalSequent.succ hEq).symm
    rcases add_eq_cons_cases hA with ⟨C', rfl, rfl⟩ | ⟨A', hSant, rfl⟩
    · have hfree₁ : p ∉ IntModalFormula.multisetSignedVars c (φ ::ₘ C') := by
        simp only [IntModalFormula.multisetSignedVars_cons, IntModalFormula.signedVars_or,
          Set.mem_union, not_or] at hfree ⊢
        exact ⟨hfree.1.1, hfree.2⟩
      have hfree₂ : p ∉ IntModalFormula.multisetSignedVars c (ψ ::ₘ C') := by
        simp only [IntModalFormula.multisetSignedVars_cons, IntModalFormula.signedVars_or,
          Set.mem_union, not_or] at hfree ⊢
        exact ⟨hfree.1.2, hfree.2⟩
      have hIH₁ := ih₁ (φ ::ₘ C') (by rw [hD, Multiset.add_cons]) hfree₁
      have hIH₂ := ih₂ (ψ ::ₘ C') (by rw [hD, Multiset.add_cons]) hfree₂
      rw [Multiset.cons_swap (existsInterp c.dual p S.ant) φ C'] at hIH₁
      rw [Multiset.cons_swap (existsInterp c.dual p S.ant) ψ C'] at hIH₂
      rw [Multiset.cons_swap (existsInterp c.dual p S.ant) (φ.or ψ) C']
      exact G4iMProves.orL_elim hIH₁ hIH₂
    · obtain ⟨prems, hprems, rfl⟩ := exists_g4wRuleApps_orL hSant
      refine forall2_of_g4wRuleApps_provable ihFa c hSw hS hnot hfree hprems fun U hU ↦ ?_
      rcases List.mem_cons.mp hU with rfl | hU'
      · rw [Multiset.cons_add, hD]; exact g4iMProves_iff.mpr ⟨d₁⟩
      · rw [List.mem_singleton.mp hU', Multiset.cons_add, hD]; exact g4iMProves_iff.mpr ⟨d₂⟩
  | @orR₀ Γ φ₁ φ₂ d' _ =>
    intro C hEq hfree
    have hA : S.ant + C = Γ := (congrArg ModalSequent.ant hEq).symm
    have hD : S.succ = {φ₁.or φ₂} := (congrArg ModalSequent.succ hEq).symm
    obtain ⟨prems, hprems, rfl⟩ := exists_g4wRuleApps_orR₀ hD
    refine forall2_of_g4wRuleApps_provable ihFa c hSw hS hnot hfree hprems fun U hU ↦ ?_
    rw [List.mem_singleton.mp hU, hA]
    exact g4iMProves_iff.mpr ⟨d'⟩
  | @orR₁ Γ φ₁ φ₂ d' _ =>
    intro C hEq hfree
    have hA : S.ant + C = Γ := (congrArg ModalSequent.ant hEq).symm
    have hD : S.succ = {φ₁.or φ₂} := (congrArg ModalSequent.succ hEq).symm
    obtain ⟨prems, hprems, rfl⟩ := exists_g4wRuleApps_orR₁ hD
    refine forall2_of_g4wRuleApps_provable ihFa c hSw hS hnot hfree hprems fun U hU ↦ ?_
    rw [List.mem_singleton.mp hU, hA]
    exact g4iMProves_iff.mpr ⟨d'⟩
  | @impAtomL q Γ Δ ψ d' ih =>
    intro C hEq hfree
    exact forall2_impAtomL ihFa hSw hS hnot hfree d' ih
      (congrArg ModalSequent.ant hEq).symm (congrArg ModalSequent.succ hEq).symm
  | @impAndL Γ Δ φ₁ φ₂ ψ d' ih =>
    intro C hEq hfree
    have hA : S.ant + C = (φ₁.and φ₂).imp ψ ::ₘ Γ := (congrArg ModalSequent.ant hEq).symm
    have hD : S.succ = Δ := (congrArg ModalSequent.succ hEq).symm
    rcases add_eq_cons_cases hA with ⟨C', rfl, rfl⟩ | ⟨A', hSant, rfl⟩
    · have hfree' : p ∉ IntModalFormula.multisetSignedVars c (φ₁.imp (φ₂.imp ψ) ::ₘ C') := by
        simp only [IntModalFormula.multisetSignedVars_cons, IntModalFormula.signedVars_imp,
          IntModalFormula.signedVars_and, Set.mem_union, Set.union_assoc, not_or] at hfree ⊢
        exact hfree
      have hIH := ih (φ₁.imp (φ₂.imp ψ) ::ₘ C') (by rw [hD, Multiset.add_cons]) hfree'
      rw [Multiset.cons_swap (existsInterp c.dual p S.ant) (φ₁.imp (φ₂.imp ψ)) C'] at hIH
      obtain ⟨e⟩ := g4iMProves_iff.mp hIH
      rw [Multiset.cons_swap (existsInterp c.dual p S.ant) ((φ₁.and φ₂).imp ψ) C']
      exact g4iMProves_iff.mpr ⟨.impAndL e⟩
    · obtain ⟨prems, hprems, rfl⟩ := exists_g4wRuleApps_impAndL hSant
      refine forall2_of_g4wRuleApps_provable ihFa c hSw hS hnot hfree hprems fun U hU ↦ ?_
      rw [List.mem_singleton.mp hU, Multiset.cons_add, hD]
      exact g4iMProves_iff.mpr ⟨d'⟩
  | @impOrL Γ Δ φ₁ φ₂ ψ d' ih =>
    intro C hEq hfree
    have hA : S.ant + C = (φ₁.or φ₂).imp ψ ::ₘ Γ := (congrArg ModalSequent.ant hEq).symm
    have hD : S.succ = Δ := (congrArg ModalSequent.succ hEq).symm
    rcases add_eq_cons_cases hA with ⟨C', rfl, rfl⟩ | ⟨A', hSant, rfl⟩
    · have hfree' : p ∉ IntModalFormula.multisetSignedVars c (φ₁.imp ψ ::ₘ φ₂.imp ψ ::ₘ C') := by
        simp only [IntModalFormula.multisetSignedVars_cons, IntModalFormula.signedVars_imp,
          IntModalFormula.signedVars_or, Set.mem_union, not_or] at hfree ⊢
        exact ⟨⟨hfree.1.1.1, hfree.1.2⟩, ⟨hfree.1.1.2, hfree.1.2⟩, hfree.2⟩
      have hIH := ih (φ₁.imp ψ ::ₘ φ₂.imp ψ ::ₘ C')
        (by rw [hD, Multiset.add_cons, Multiset.add_cons]) hfree'
      rw [cons_swap₂ (existsInterp c.dual p S.ant) (φ₁.imp ψ) (φ₂.imp ψ) C'] at hIH
      obtain ⟨e⟩ := g4iMProves_iff.mp hIH
      rw [Multiset.cons_swap (existsInterp c.dual p S.ant) ((φ₁.or φ₂).imp ψ) C']
      exact g4iMProves_iff.mpr ⟨.impOrL e⟩
    · obtain ⟨prems, hprems, rfl⟩ := exists_g4wRuleApps_impOrL hSant
      refine forall2_of_g4wRuleApps_provable ihFa c hSw hS hnot hfree hprems fun U hU ↦ ?_
      rw [List.mem_singleton.mp hU, Multiset.cons_add, Multiset.cons_add, hD]
      exact g4iMProves_iff.mpr ⟨d'⟩
  | @impR Γ φ₁ φ₂ d' _ =>
    intro C hEq hfree
    have hA : S.ant + C = Γ := (congrArg ModalSequent.ant hEq).symm
    have hD : S.succ = {φ₁.imp φ₂} := (congrArg ModalSequent.succ hEq).symm
    obtain ⟨prems, hprems, rfl⟩ := exists_g4wRuleApps_impR hD
    refine forall2_of_g4wRuleApps_provable ihFa c hSw hS hnot hfree hprems fun U hU ↦ ?_
    rw [List.mem_singleton.mp hU, Multiset.cons_add, hA]
    exact g4iMProves_iff.mpr ⟨d'⟩
  | @impImpL Γ Δ φ₁ φ₂ ψ d₁ d₂ _ ih₂ =>
    intro C hEq hfree
    exact forall2_impImpL hExS ihFa hSw hS hnot hfree d₁ d₂ ih₂
      (congrArg ModalSequent.ant hEq).symm (congrArg ModalSequent.succ hEq).symm
  | @weakL Γ Δ χ d' ih =>
    intro C hEq hfree
    have hA : S.ant + C = χ ::ₘ Γ := (congrArg ModalSequent.ant hEq).symm
    have hD : S.succ = Δ := (congrArg ModalSequent.succ hEq).symm
    rcases add_eq_cons_cases hA with ⟨C', rfl, rfl⟩ | ⟨A', hSant, rfl⟩
    · have hfree' : p ∉ IntModalFormula.multisetSignedVars c C' := fun hp ↦
        hfree (by simp [hp])
      have hIH := ih C' (by rw [hD]) hfree'
      rw [Multiset.cons_swap (existsInterp c.dual p S.ant) χ C']
      exact hIH.weakL χ
    · obtain ⟨prems, hprems, rfl⟩ := exists_g4wRuleApps_weakL hSant
      refine forall2_of_g4wRuleApps_provable ihFa c hSw hS hnot hfree hprems fun U hU ↦ ?_
      rw [List.mem_singleton.mp hU, hD]
      exact g4iMProves_iff.mpr ⟨d'⟩
  | @weakR Γ φ d' _ =>
    intro C hEq hfree
    have hA : S.ant + C = Γ := (congrArg ModalSequent.ant hEq).symm
    have hD : S.succ = {φ} := (congrArg ModalSequent.succ hEq).symm
    obtain ⟨prems, hprems, rfl⟩ := exists_g4wRuleApps_weakR hD
    refine forall2_of_g4wRuleApps_provable ihFa c hSw hS hnot hfree hprems fun U hU ↦ ?_
    rw [List.mem_singleton.mp hU, hA]
    exact g4iMProves_iff.mpr ⟨d'⟩
  | @modal φ ψ d' _ =>
    intro C hEq hfree
    have hA : S.ant + C = {.box φ} := (congrArg ModalSequent.ant hEq).symm
    have hD : S.succ = {.box ψ} := (congrArg ModalSequent.succ hEq).symm
    rcases add_eq_singleton_cases hA with ⟨hSant, rfl⟩ | ⟨hSant, rfl⟩
    · exfalso
      have hSeq : S = ⟨{.box φ}, {.box ψ}⟩ := ModalSequent.ext hSant hD
      exact hnot (by rw [hSeq]; exact g4iMProves_iff.mpr ⟨d'.modal⟩)
    · have hSeq : S = ⟨0, {.box ψ}⟩ := ModalSequent.ext hSant hD
      have hfree' : p ∉ IntModalFormula.multisetSignedVars c {φ} := by
        simpa using hfree
      have hLT : Multiset.IsDershowitzMannaLT (seqOfFormula ψ).formMultiset w := by
        rw [← hSw, hSeq]
        exact ModalSequent.weightLT_iff.mp (seqOfFormula_weightLT_box_succ ψ)
      have hprov : G4iMProves ⟨(seqOfFormula ψ).ant + {φ}, (seqOfFormula ψ).succ⟩ := by
        rw [seqOfFormula_ant, seqOfFormula_succ, zero_add]
        exact g4iMProves_iff.mpr ⟨d'⟩
      have hFaψ := forallInterpProp_two (ihFa c (seqOfFormula ψ) hLT
        (seqOfFormula_isSingleConclusion ψ)) hfree' hprov
      rw [seqOfFormula_ant, existsInterp_zero] at hFaψ
      have hMod : G4iMProves ⟨{.box φ}, {.box (forallInterp c p (seqOfFormula ψ))}⟩ :=
        G4iMProves.modal_intro (G4iMProves.cut_topL hFaψ)
      refine G4iMProves.weakL _ (forallInterp_of_modPart hnot ?_)
      rwa [hSeq, forallModPart_of_box]
  | @impModalL Γ Δ φ ψ θ d₁ d₂ _ ih₂ =>
    intro C hEq hfree
    exact forall2_impModalL ihEx ihFa hSw hS hnot hfree d₁ d₂ ih₂
      (congrArg ModalSequent.ant hEq).symm (congrArg ModalSequent.succ hEq).symm

/-- Inductive step proof of $(forall2)$ (`aiml22.tex:862-993`). -/
theorem forallInterp_step_two {p : P} {w : Multiset (IntModalFormula P)}
    (ihEx : ∀ (c' : Polarity) (Γ' : Multiset (IntModalFormula P)),
      Multiset.IsDershowitzMannaLT Γ' w → ExistsInterpProp c' p Γ')
    (hExAt : ∀ (c' : Polarity), ExistsInterpProp c' p w)
    (ihFa : ∀ (c' : Polarity) (T : ModalSequent P),
      Multiset.IsDershowitzMannaLT T.formMultiset w →
      T.IsSingleConclusion → ForallInterpProp c' p T) :
    ∀ (c : Polarity) (S : ModalSequent P),
      S.formMultiset = w → S.IsSingleConclusion →
      ∀ C : Multiset (IntModalFormula P),
        p ∉ IntModalFormula.multisetSignedVars c C →
        G4iMProves ⟨S.ant + C, S.succ⟩ →
        G4iMProves ⟨existsInterp c.dual p S.ant ::ₘ C, {forallInterp c p S}⟩ := by
  classical
  intro c S hSw hS C hfree hprov
  by_cases hSprov : G4iMProves S
  · rw [forallInterp_of_proves hSprov]
    exact G4iMProves.topR (existsInterp c.dual p S.ant ::ₘ C)
  · obtain ⟨d⟩ := g4iMProves_iff.mp hprov
    have hExS : ∀ (c' : Polarity) (S' : ModalSequent P),
        S'.formMultiset = w → ExistsInterpProp c' p S'.ant :=
      fun c' S' hS'w ↦ existsInterpProp_ant_of_eq ihEx hExAt hS'w c'
    exact forall2_deriv ihEx hExS ihFa hSw hS hSprov d C rfl hfree

/-! ### 4. Combined Inductive Step for `ForallInterpProp` -/

/-- Combined inductive step proving `ForallInterpProp c p S` (conditions $(forall1)$ and
$(forall2)$) at weight `w`. -/
theorem forallInterp_step {p : P} {w : Multiset (IntModalFormula P)}
    (ihEx : ∀ (c' : Polarity) (Γ' : Multiset (IntModalFormula P)),
      Multiset.IsDershowitzMannaLT Γ' w → ExistsInterpProp c' p Γ')
    (hExAt : ∀ (c' : Polarity), ExistsInterpProp c' p w)
    (ihFa : ∀ (c' : Polarity) (T : ModalSequent P),
      Multiset.IsDershowitzMannaLT T.formMultiset w →
      T.IsSingleConclusion → ForallInterpProp c' p T) :
    ∀ (c : Polarity) (S : ModalSequent P),
      S.formMultiset = w → S.IsSingleConclusion → ForallInterpProp c p S := by
  intro c S hSw hS
  rw [forallInterpProp_def]
  exact ⟨forallInterp_step_one ihEx ihFa c S hSw hS,
    forallInterp_step_two ihEx hExAt ihFa c S hSw hS⟩

end ForallInterpProof

end

end Papers.arxiv_2208_04607
