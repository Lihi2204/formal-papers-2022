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

public import Papers.arxiv_2208_04607.Calculi

/-!
# Backward Rule Schemas and Replacement Helpers for $\mathbf{G4w}$ and $\mathbf{G4iM}$

Multiset formula replacement, $(R_1)$–$(R_3)$ termination and signed-variable lemmas, index lists
($I^\circ_{\mathrm{at}}(\Gamma)$, $I_m(\Gamma)$, atomic/modal filters), and finite backward rule
enumeration schemas for $\mathbf{G4w}^- + (Lp\!\to)$ (`g4wLeftApps`) and full $\mathbf{G4w}$
(`g4wRuleApps`), used for the recursive construction and verification of uniform Lyndon
interpolants.

## Main declarations

- `Papers.arxiv_2208_04607.replaceFormula`, `seqReplaceAnt`, `seqOfFormula`: multiset
  replacement ($\Gamma_{\varphi,\psi}$), sequent antecedent replacement, and $S_\psi$.
- `Papers.arxiv_2208_04607.weightLT_replaceFormula`, `multisetSignedVars_replaceFormula`,
  `seqReplaceAnt_weightLT`, `seqReplaceAnt_signedVars_subset`, `seqOfFormula_weightLT_ant`,
  `seqOfFormula_weightLT_seq`, `seqOfFormula_signedVars_subset_ant`,
  `seqOfFormula_signedVars_subset_seq`: $(R_1)$ and $(R_2)$ remarks.
- `Papers.arxiv_2208_04607.impAtomPairs`, `impAtomPairs_free`, `impBoxTriples`,
  `posAtomList`, `modalBoxList`, `boxImpList`: index lists $I^\circ_{\mathrm{at}}(\Gamma)$ and
  $I_m(\Gamma)$, remark $(R_3)$, and formula filters.
- `Papers.arxiv_2208_04607.G4wLeftApp`, `g4wLeftApps`: left-rule schema for
  $\mathbf{G4w}^- + (Lp\!\to)$ with free-context, weight-descent, single-conclusion,
  signed-variable preservation, and completeness extraction lemmas.
- `Papers.arxiv_2208_04607.g4wRuleApps`: full $\mathbf{G4w}$ backward rule schema with
  free-context, weight-descent, single-conclusion, signed-variable preservation, and completeness
  extraction lemmas.

## Source correspondence

- `aiml22.tex` (`\label{figg4ip}`, lines 366–406):
  free-context property, contextual vs. non-contextual premises, local variable preservation,
  and weight descent of $\mathbf{G4w}$.
- `aiml22.tex` (Section 4, lines 644–695):
  `seqOfFormula` ($S_\psi$), `replaceFormula` ($\Sigma_{q,\psi}$ and $\Sigma_{\Box\psi,\theta}$),
  `impAtomPairs` ($I^\circ_{\mathrm{at}}$), `impBoxTriples` ($I_m$), remarks $(R_1)$–$(R_3)$, and
  backward-applicable rule enumerations for $\exists^\circ p \Sigma$ and $\forall^\circ p S$.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2208_04607

public section

universe u

section ReplacementAndIndices
variable {P : Type u}

/-! ### 1. Multiset Replacement, Sequent Helpers, and Remarks $(R_1)$–$(R_3)$ -/

/-- Replace one occurrence of `φ` in `Γ` by `ψ` (forming $\Sigma_{q,\psi}$ or
$\Sigma_{\Box\psi,\theta}$). -/
noncomputable def replaceFormula (Γ : Multiset (IntModalFormula P))
    (φ ψ : IntModalFormula P) : Multiset (IntModalFormula P) :=
  let _ : DecidableEq (IntModalFormula P) := Classical.decEq _
  ψ ::ₘ Γ.erase φ

lemma replaceFormula_def (Γ : Multiset (IntModalFormula P)) (φ ψ : IntModalFormula P) :
    replaceFormula Γ φ ψ =
      (let _ : DecidableEq (IntModalFormula P) := Classical.decEq _
      ψ ::ₘ Γ.erase φ) := by rfl

@[simp, grind =] theorem replaceFormula_cons_self (Γ : Multiset (IntModalFormula P))
    (φ ψ : IntModalFormula P) : replaceFormula (φ ::ₘ Γ) φ ψ = ψ ::ₘ Γ := by
  rw [replaceFormula_def]
  dsimp only
  rw [@Multiset.erase_cons_head _ (Classical.decEq _) φ Γ]

@[simp] theorem mem_replaceFormula_self (Γ : Multiset (IntModalFormula P))
    (φ ψ : IntModalFormula P) : ψ ∈ replaceFormula Γ φ ψ := by
  rw [replaceFormula_def]
  exact Multiset.mem_cons_self _ _

theorem mem_replaceFormula {Γ : Multiset (IntModalFormula P)} {φ ψ θ : IntModalFormula P}
    (h : θ ∈ replaceFormula Γ φ ψ) : θ = ψ ∨ θ ∈ Γ := by
  rw [replaceFormula_def] at h
  rcases Multiset.mem_cons.mp h with rfl | hmem
  · exact Or.inl rfl
  · exact Or.inr (@Multiset.mem_of_mem_erase _ (Classical.decEq _) _ _ _ hmem)

theorem replaceFormula_add_right {Γ C : Multiset (IntModalFormula P)}
    {φ ψ : IntModalFormula P} (hφ : φ ∈ Γ) :
    replaceFormula (Γ + C) φ ψ = replaceFormula Γ φ ψ + C := by
  obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hφ
  rw [Multiset.cons_add, replaceFormula_cons_self, replaceFormula_cons_self, Multiset.cons_add]

/-- Replace one occurrence of `φ` in `S.ant` by `ψ`, preserving `S.succ`. -/
noncomputable def seqReplaceAnt (S : ModalSequent P) (φ ψ : IntModalFormula P) :
    ModalSequent P :=
  ⟨replaceFormula S.ant φ ψ, S.succ⟩

lemma seqReplaceAnt_def (S : ModalSequent P) (φ ψ : IntModalFormula P) :
    seqReplaceAnt S φ ψ = ⟨replaceFormula S.ant φ ψ, S.succ⟩ := by rfl

@[simp, grind =] lemma seqReplaceAnt_ant (S : ModalSequent P) (φ ψ : IntModalFormula P) :
    (seqReplaceAnt S φ ψ).ant = replaceFormula S.ant φ ψ := by rfl

@[simp, grind =] lemma seqReplaceAnt_succ (S : ModalSequent P) (φ ψ : IntModalFormula P) :
    (seqReplaceAnt S φ ψ).succ = S.succ := by rfl

@[simp, grind =] lemma seqReplaceAnt_mk (Γ Δ : Multiset (IntModalFormula P))
    (φ ψ : IntModalFormula P) :
    seqReplaceAnt ⟨Γ, Δ⟩ φ ψ = ⟨replaceFormula Γ φ ψ, Δ⟩ := by rfl

/-- Sequent $S_\psi \coloneqq (\Rightarrow \psi)$ associated with a formula `ψ`. -/
def seqOfFormula (ψ : IntModalFormula P) : ModalSequent P := ⟨0, {ψ}⟩

lemma seqOfFormula_def (ψ : IntModalFormula P) : seqOfFormula ψ = ⟨0, {ψ}⟩ := by rfl

@[simp, grind =] lemma seqOfFormula_ant (ψ : IntModalFormula P) :
    (seqOfFormula ψ).ant = 0 := by rfl

@[simp, grind =] lemma seqOfFormula_succ (ψ : IntModalFormula P) :
    (seqOfFormula ψ).succ = {ψ} := by rfl

theorem seqOfFormula_isSingleConclusion (ψ : IntModalFormula P) :
    (seqOfFormula ψ).IsSingleConclusion := by
  simp [seqOfFormula_def]

@[simp, grind =] lemma seqOfFormula_signedVars (c : Polarity) (ψ : IntModalFormula P) :
    (seqOfFormula ψ).signedVars c = ψ.signedVars c := by
  simp [seqOfFormula_def, ModalSequent.signedVars_def]

@[simp, grind =] lemma seqOfFormula_formMultiset (ψ : IntModalFormula P) :
    (seqOfFormula ψ).formMultiset = {ψ} := by
  simp [seqOfFormula_def, ModalSequent.formMultiset_def]

/-- Remark $(R_1)$ (weight descent on multisets): replacing `φ ∈ Γ` by a strictly lighter `ψ`
decreases `Γ` in the Dershowitz–Manna order. -/
theorem weightLT_replaceFormula {Γ : Multiset (IntModalFormula P)} {φ ψ : IntModalFormula P}
    (hφ : φ ∈ Γ) (hlt : ψ.weight < φ.weight) :
    Multiset.IsDershowitzMannaLT (replaceFormula Γ φ ψ) Γ := by
  obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hφ
  rw [replaceFormula_cons_self]
  exact IntModalFormula.isDershowitzMannaLT_cons_of_lt Γ' hlt

/-- Remark $(R_1)$ (signed-variable inclusion on multisets): replacing `φ ∈ Γ` by `ψ` with
`ψ.signedVars d ⊆ φ.signedVars d` for all `d` preserves signed-variable inclusion. -/
theorem multisetSignedVars_replaceFormula {Γ : Multiset (IntModalFormula P)}
    {φ ψ : IntModalFormula P} (hφ : φ ∈ Γ)
    (hsub : ∀ d : Polarity, ψ.signedVars d ⊆ φ.signedVars d) (d : Polarity) :
    IntModalFormula.multisetSignedVars d (replaceFormula Γ φ ψ) ⊆
      IntModalFormula.multisetSignedVars d Γ := by
  obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hφ
  rw [replaceFormula_cons_self, IntModalFormula.multisetSignedVars_cons,
    IntModalFormula.multisetSignedVars_cons]
  exact Set.union_subset_union_left _ (hsub d)

/-- Remark $(R_1)$ (weight descent on sequents): `seqReplaceAnt S φ ψ ≺ S` when `φ ∈ S.ant`
and `ψ.weight < φ.weight`. -/
theorem seqReplaceAnt_weightLT {S : ModalSequent P} {φ ψ : IntModalFormula P}
    (hφ : φ ∈ S.ant) (hlt : ψ.weight < φ.weight) :
    ModalSequent.WeightLT (seqReplaceAnt S φ ψ) S := by
  rw [ModalSequent.weightLT_iff, ModalSequent.formMultiset_def, ModalSequent.formMultiset_def,
    seqReplaceAnt_ant, seqReplaceAnt_succ, add_comm (replaceFormula S.ant φ ψ) S.succ,
    add_comm S.ant S.succ]
  exact IntModalFormula.isDershowitzMannaLT_add_left S.succ (weightLT_replaceFormula hφ hlt)

/-- Remark $(R_1)$ (signed-variable inclusion on sequents). -/
theorem seqReplaceAnt_signedVars_subset {S : ModalSequent P} {φ ψ : IntModalFormula P}
    (hφ : φ ∈ S.ant) (hsub : ∀ d : Polarity, ψ.signedVars d ⊆ φ.signedVars d)
    (c : Polarity) :
    (seqReplaceAnt S φ ψ).signedVars c ⊆ S.signedVars c := by
  rw [ModalSequent.signedVars_def, ModalSequent.signedVars_def, seqReplaceAnt_ant,
    seqReplaceAnt_succ]
  exact Set.union_subset_union_left _ (multisetSignedVars_replaceFormula hφ hsub c.dual)

theorem seqReplaceAnt_isSingleConclusion {S : ModalSequent P} {φ ψ : IntModalFormula P}
    (hS : S.IsSingleConclusion) : (seqReplaceAnt S φ ψ).IsSingleConclusion := by
  simpa only [ModalSequent.isSingleConclusion_iff, seqReplaceAnt_succ] using hS

/-- General weight descent helper: `{ψ} ≺ Γ` whenever some `χ ∈ Γ` satisfies `ψ.weight <
χ.weight`. -/
theorem weightLT_singleton_of_mem_lt {Γ : Multiset (IntModalFormula P)}
    {ψ χ : IntModalFormula P} (hχ : χ ∈ Γ) (hlt : ψ.weight < χ.weight) :
    Multiset.IsDershowitzMannaLT {ψ} Γ := by
  obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hχ
  have hrep := IntModalFormula.isDershowitzMannaLT_of_replace (X := 0) (Y := {ψ})
    (Z := χ ::ₘ Γ') Multiset.cons_ne_zero (fun y hy ↦ by
      rw [Multiset.mem_singleton.mp hy]
      exact ⟨χ, Multiset.mem_cons_self _ _, hlt⟩)
  simpa only [Multiset.zero_add] using hrep

/-- Weight descent for modal subformulas: `{φ} ≺ Γ` whenever `.box φ ∈ Γ`. -/
theorem weightLT_singleton_box {Γ : Multiset (IntModalFormula P)} {φ : IntModalFormula P}
    (hmem : IntModalFormula.box φ ∈ Γ) : Multiset.IsDershowitzMannaLT {φ} Γ :=
  weightLT_singleton_of_mem_lt hmem (by simp)

/-- Signed-variable inclusion for modal subformulas: `V^d({φ}) ⊆ V^d(Γ)` when `.box φ ∈ Γ`. -/
theorem multisetSignedVars_singleton_box {Γ : Multiset (IntModalFormula P)}
    {φ : IntModalFormula P} (hmem : IntModalFormula.box φ ∈ Γ) (d : Polarity) :
    IntModalFormula.multisetSignedVars d {φ} ⊆ IntModalFormula.multisetSignedVars d Γ := by
  intro p hp
  rw [IntModalFormula.multisetSignedVars_singleton] at hp
  exact IntModalFormula.mem_multisetSignedVars.mpr
    ⟨IntModalFormula.box φ, hmem, by simpa using hp⟩

/-- Remark $(R_2)$ (weight descent on multisets): `S_ψ ≺ Γ` whenever `(.box ψ).imp θ ∈ Γ`. -/
theorem seqOfFormula_weightLT_ant {Γ : Multiset (IntModalFormula P)} {ψ θ : IntModalFormula P}
    (hmem : (IntModalFormula.box ψ).imp θ ∈ Γ) :
    Multiset.IsDershowitzMannaLT (seqOfFormula ψ).formMultiset Γ := by
  rw [seqOfFormula_formMultiset]
  have hθ := IntModalFormula.weight_pos θ
  exact weightLT_singleton_of_mem_lt hmem (by simp; omega)

/-- Remark $(R_2)$ (weight descent on sequents): `S_ψ ≺ S` whenever `(.box ψ).imp θ ∈ S.ant`. -/
theorem seqOfFormula_weightLT_seq {S : ModalSequent P} {ψ θ : IntModalFormula P}
    (hmem : (IntModalFormula.box ψ).imp θ ∈ S.ant) :
    ModalSequent.WeightLT (seqOfFormula ψ) S := by
  rw [ModalSequent.weightLT_iff, ModalSequent.formMultiset_def (S := S)]
  exact seqOfFormula_weightLT_ant (Multiset.mem_add.mpr (Or.inl hmem))

/-- Weight descent for `S_ψ` below `⟨0, {.box ψ}⟩` (used in `Apm`). -/
theorem seqOfFormula_weightLT_box_succ (ψ : IntModalFormula P) :
    ModalSequent.WeightLT (seqOfFormula ψ) ⟨0, {.box ψ}⟩ := by
  rw [ModalSequent.weightLT_iff, seqOfFormula_formMultiset, ModalSequent.formMultiset_mk,
    Multiset.zero_add]
  exact weightLT_singleton_box (Multiset.mem_singleton_self _)

/-- Remark $(R_2)$ (signed-variable inclusion on multisets, accounting for antecedent polarity
duality): `V^{d.dual}(S_ψ) ⊆ V^d(Γ)` when `(.box ψ).imp θ ∈ Γ`. -/
theorem seqOfFormula_signedVars_subset_ant {Γ : Multiset (IntModalFormula P)}
    {ψ θ : IntModalFormula P} (hmem : (IntModalFormula.box ψ).imp θ ∈ Γ) (d : Polarity) :
    (seqOfFormula ψ).signedVars d.dual ⊆ IntModalFormula.multisetSignedVars d Γ := by
  intro p hp
  rw [seqOfFormula_signedVars] at hp
  refine IntModalFormula.mem_multisetSignedVars.mpr ⟨(IntModalFormula.box ψ).imp θ, hmem, ?_⟩
  simp [hp]

/-- Remark $(R_2)$ (signed-variable inclusion on sequents): `V^d(S_ψ) ⊆ V^d(S)` when
`(.box ψ).imp θ ∈ S.ant`. -/
theorem seqOfFormula_signedVars_subset_seq {S : ModalSequent P} {ψ θ : IntModalFormula P}
    (hmem : (IntModalFormula.box ψ).imp θ ∈ S.ant) (d : Polarity) :
    (seqOfFormula ψ).signedVars d ⊆ S.signedVars d := by
  intro p hp
  rw [seqOfFormula_signedVars] at hp
  refine ModalSequent.mem_signedVars.mpr (Or.inl ⟨(IntModalFormula.box ψ).imp θ, hmem, ?_⟩)
  simp [hp]

/-- Signed-variable inclusion for `S_ψ` below `⟨0, {.box ψ}⟩` (used in `Apm`). -/
theorem seqOfFormula_signedVars_subset_box_succ (ψ : IntModalFormula P) (d : Polarity) :
    (seqOfFormula ψ).signedVars d ⊆ (⟨0, {.box ψ}⟩ : ModalSequent P).signedVars d := by
  intro p hp
  rw [seqOfFormula_signedVars] at hp
  exact ModalSequent.mem_signedVars.mpr
    (Or.inr ⟨.box ψ, Multiset.mem_singleton_self _, by simpa using hp⟩)

/-- Index list $I^\circ_{\mathrm{at}}(\Gamma)$ of pairs `(q, ψ)` such that `(.var q).imp ψ ∈ Γ`
and `q` is $p^\circ$-free (`p ∉ (var q).signedVars c`). -/
noncomputable def impAtomPairs (c : Polarity) (p : P)
    (Γ : Multiset (IntModalFormula P)) : List (P × IntModalFormula P) :=
  let _ : DecidableEq P := Classical.decEq P
  Γ.toList.filterMap fun χ ↦
    match χ with
    | .imp (.var q) ψ =>
      match c with
      | .pos => if p = q then none else some (q, ψ)
      | .neg => some (q, ψ)
    | _ => none

lemma impAtomPairs_def (c : Polarity) (p : P) (Γ : Multiset (IntModalFormula P)) :
    impAtomPairs c p Γ =
      (let _ : DecidableEq P := Classical.decEq P
      Γ.toList.filterMap fun χ ↦
        match χ with
        | .imp (.var q) ψ =>
          match c with
          | .pos => if p = q then none else some (q, ψ)
          | .neg => some (q, ψ)
        | _ => none) := by rfl

@[simp, grind =] theorem mem_impAtomPairs_iff {c : Polarity} {p q : P}
    {ψ : IntModalFormula P} {Γ : Multiset (IntModalFormula P)} :
    (q, ψ) ∈ impAtomPairs c p Γ ↔
      (IntModalFormula.var q).imp ψ ∈ Γ ∧ p ∉ (IntModalFormula.var q).signedVars c := by
  classical
  rw [impAtomPairs_def]
  dsimp only
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨χ, hχ, hmatch⟩
    have hχΓ : χ ∈ Γ := Multiset.mem_toList.mp hχ
    cases χ with
    | imp α β =>
      cases α with
      | var q' =>
        cases c with
        | pos =>
          dsimp only at hmatch
          split_ifs at hmatch with hpq
          injection hmatch with hpair
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          exact ⟨hχΓ, by simpa using hpq⟩
        | neg =>
          dsimp only at hmatch
          injection hmatch with hpair
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          exact ⟨hχΓ, by simp⟩
      | _ => simp at hmatch
    | _ => simp at hmatch
  · rintro ⟨hmem, hfree⟩
    refine ⟨(IntModalFormula.var q).imp ψ, Multiset.mem_toList.mpr hmem, ?_⟩
    cases c with
    | pos =>
      have hpq : p ≠ q := by simpa using hfree
      simp [hpq]
    | neg => rfl

/-- Remark $(R_3)$: if `(q, ψ) ∈ impAtomPairs c p Γ`, then `.var q` is $p^\circ$-free. -/
theorem impAtomPairs_free {c : Polarity} {p q : P} {ψ : IntModalFormula P}
    {Γ : Multiset (IntModalFormula P)} (h : (q, ψ) ∈ impAtomPairs c p Γ) :
    IntModalFormula.IsSignedFree c p (.var q) :=
  IntModalFormula.isSignedFree_iff.mpr (mem_impAtomPairs_iff.mp h).2

theorem impAtomPairs_mem_imp {c : Polarity} {p q : P} {ψ : IntModalFormula P}
    {Γ : Multiset (IntModalFormula P)} (h : (q, ψ) ∈ impAtomPairs c p Γ) :
    (IntModalFormula.var q).imp ψ ∈ Γ :=
  (mem_impAtomPairs_iff.mp h).1

/-- List of atomic propositions `q` such that `.var q ∈ Γ`. -/
noncomputable def posAtomList (Γ : Multiset (IntModalFormula P)) : List P :=
  Γ.toList.filterMap fun χ ↦
    match χ with
    | .var q => some q
    | _ => none

@[simp, grind =] theorem mem_posAtomList_iff {q : P} {Γ : Multiset (IntModalFormula P)} :
    q ∈ posAtomList Γ ↔ IntModalFormula.var q ∈ Γ := by
  rw [posAtomList, List.mem_filterMap]
  constructor
  · rintro ⟨χ, hχ, hmatch⟩
    have hχΓ : χ ∈ Γ := Multiset.mem_toList.mp hχ
    cases χ with
    | var q' =>
      dsimp only at hmatch
      injection hmatch with hq
      subst hq
      exact hχΓ
    | _ => simp at hmatch
  · intro hmem
    exact ⟨IntModalFormula.var q, Multiset.mem_toList.mpr hmem, rfl⟩

/-- List of modal bodies `φ` such that `.box φ ∈ Γ`. -/
noncomputable def modalBoxList (Γ : Multiset (IntModalFormula P)) :
    List (IntModalFormula P) :=
  Γ.toList.filterMap fun χ ↦
    match χ with
    | .box φ => some φ
    | _ => none

@[simp, grind =] theorem mem_modalBoxList_iff {φ : IntModalFormula P}
    {Γ : Multiset (IntModalFormula P)} :
    φ ∈ modalBoxList Γ ↔ IntModalFormula.box φ ∈ Γ := by
  rw [modalBoxList, List.mem_filterMap]
  constructor
  · rintro ⟨χ, hχ, hmatch⟩
    have hχΓ : χ ∈ Γ := Multiset.mem_toList.mp hχ
    cases χ with
    | box φ' =>
      dsimp only at hmatch
      injection hmatch with hφ
      subst hφ
      exact hχΓ
    | _ => simp at hmatch
  · intro hmem
    exact ⟨IntModalFormula.box φ, Multiset.mem_toList.mpr hmem, rfl⟩

/-- List of modal implication pairs `(ψ, θ)` such that `(.box ψ).imp θ ∈ Γ`. -/
noncomputable def boxImpList (Γ : Multiset (IntModalFormula P)) :
    List (IntModalFormula P × IntModalFormula P) :=
  Γ.toList.filterMap fun χ ↦
    match χ with
    | .imp (.box ψ) θ => some (ψ, θ)
    | _ => none

@[simp, grind =] theorem mem_boxImpList_iff {ψ θ : IntModalFormula P}
    {Γ : Multiset (IntModalFormula P)} :
    (ψ, θ) ∈ boxImpList Γ ↔ (IntModalFormula.box ψ).imp θ ∈ Γ := by
  rw [boxImpList, List.mem_filterMap]
  constructor
  · rintro ⟨χ, hχ, hmatch⟩
    have hχΓ : χ ∈ Γ := Multiset.mem_toList.mp hχ
    cases χ with
    | imp α β =>
      cases α with
      | box ψ' =>
        dsimp only at hmatch
        injection hmatch with hpair
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact hχΓ
      | _ => simp at hmatch
    | _ => simp at hmatch
  · intro hmem
    exact ⟨(IntModalFormula.box ψ).imp θ, Multiset.mem_toList.mpr hmem, rfl⟩

/-- Index list $I_m(\Gamma)$ of triples `(φ, ψ, θ)` with `.box φ ∈ Γ`, `(.box ψ).imp θ ∈ Γ`,
and `G4iMProves ⟨{φ}, {ψ}⟩`. -/
noncomputable def impBoxTriples (Γ : Multiset (IntModalFormula P)) :
    List (IntModalFormula P × IntModalFormula P × IntModalFormula P) :=
  let _ := Classical.propDecidable
  (modalBoxList Γ).flatMap fun φ ↦
    (boxImpList Γ).filterMap fun ⟨ψ, θ⟩ ↦
      if G4iMProves ⟨{φ}, {ψ}⟩ then some (φ, ψ, θ) else none

lemma impBoxTriples_def (Γ : Multiset (IntModalFormula P)) :
    impBoxTriples Γ =
      (let _ := Classical.propDecidable
      (modalBoxList Γ).flatMap fun φ ↦
        (boxImpList Γ).filterMap fun ⟨ψ, θ⟩ ↦
          if G4iMProves ⟨{φ}, {ψ}⟩ then some (φ, ψ, θ) else none) := by rfl

@[grind =] theorem mem_impBoxTriples_iff {Γ : Multiset (IntModalFormula P)}
    {φ ψ θ : IntModalFormula P} :
    (φ, ψ, θ) ∈ impBoxTriples Γ ↔
      IntModalFormula.box φ ∈ Γ ∧ (IntModalFormula.box ψ).imp θ ∈ Γ ∧ G4iMProves ⟨{φ}, {ψ}⟩ := by
  classical
  rw [impBoxTriples_def, List.mem_flatMap]
  constructor
  · rintro ⟨φ', hφ', hmem⟩
    rw [List.mem_filterMap] at hmem
    rcases hmem with ⟨⟨ψ', θ'⟩, hψθ, hif⟩
    dsimp only at hif
    split_ifs at hif with hprov
    injection hif with htrip
    have h1 : φ' = φ := congrArg Prod.fst htrip
    have h2 : ψ' = ψ := congrArg (fun x ↦ x.2.1) htrip
    have h3 : θ' = θ := congrArg (fun x ↦ x.2.2) htrip
    subst h1; subst h2; subst h3
    exact ⟨mem_modalBoxList_iff.mp hφ', mem_boxImpList_iff.mp hψθ, hprov⟩
  · rintro ⟨hφ, hψθ, hprov⟩
    refine ⟨φ, mem_modalBoxList_iff.mpr hφ, List.mem_filterMap.mpr ⟨(ψ, θ),
      mem_boxImpList_iff.mpr hψθ, ?_⟩⟩
    dsimp only
    rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hprov).elim)]

end ReplacementAndIndices

/-! ### 2. Left-Rule Schema for $\mathbf{G4w}^- + (Lp\!\to)$ (`G4wLeftApp`) -/

section LeftRules
variable {P : Type u}

/-- Backward application schema for a left rule in $\mathbf{G4w}^- + (Lp\!\to)$ on an
antecedent multiset `Γ`, split into non-contextual sequent premises and contextual antecedent
multisets. -/
@[ext] structure G4wLeftApp (P : Type u) : Type u where
  /-- Non-contextual sequent premises `{Γ_i, \bar{φ}_i ⇒ \bar{δ}_i}`. -/
  nonCtx : List (ModalSequent P)
  /-- Contextual antecedent premises `Γ_j` (standing for `Γ_j, C ⇒ D`). -/
  ctx : List (Multiset (IntModalFormula P))

private noncomputable def g4wLeftAppsAt (Γ : Multiset (IntModalFormula P))
    (χ : IntModalFormula P) : List (G4wLeftApp P) :=
  let _ : DecidableEq (IntModalFormula P) := Classical.decEq _
  let Γ' := Γ.erase χ
  let weakApp : G4wLeftApp P := ⟨[], [Γ']⟩
  match χ with
  | .and φ ψ => [⟨[], [φ ::ₘ ψ ::ₘ Γ']⟩, weakApp]
  | .or φ ψ => [⟨[], [φ ::ₘ Γ', ψ ::ₘ Γ']⟩, weakApp]
  | .imp (.and φ₁ φ₂) ψ => [⟨[], [φ₁.imp (φ₂.imp ψ) ::ₘ Γ']⟩, weakApp]
  | .imp (.or φ₁ φ₂) ψ => [⟨[], [φ₁.imp ψ ::ₘ φ₂.imp ψ ::ₘ Γ']⟩, weakApp]
  | .imp (.imp φ₁ φ₂) ψ => [⟨[⟨φ₂.imp ψ ::ₘ Γ', {φ₁.imp φ₂}⟩], [ψ ::ₘ Γ']⟩, weakApp]
  | .imp (.var q) ψ =>
    if (IntModalFormula.var q) ∈ Γ then
      [⟨[], [replaceFormula Γ ((IntModalFormula.var q).imp ψ) ψ]⟩, weakApp]
    else [weakApp]
  | .var _ | .bot | .imp .bot _ | .imp (.box _) _ | .box _ => [weakApp]

/-- All backward-applicable left rules of $\mathbf{G4w}^- + (Lp\!\to)$ on `Γ`. -/
noncomputable def g4wLeftApps (Γ : Multiset (IntModalFormula P)) : List (G4wLeftApp P) :=
  Γ.toList.flatMap (g4wLeftAppsAt Γ)

@[simp] theorem g4wLeftApps_zero :
    g4wLeftApps (0 : Multiset (IntModalFormula P)) = [] := by
  simp [g4wLeftApps]

private lemma g4wLeftAppsAt_free_context {Γ : Multiset (IntModalFormula P)}
    {χ : IntModalFormula P} {r : G4wLeftApp P} (hχ : χ ∈ Γ)
    (hr : r ∈ g4wLeftAppsAt Γ χ) (C D : Multiset (IntModalFormula P))
    (hnon : ∀ T ∈ r.nonCtx, G4iMProves ⟨T.ant + C, T.succ⟩)
    (hctx : ∀ Γ' ∈ r.ctx, G4iMProves ⟨Γ' + C, D⟩) :
    G4iMProves ⟨Γ + C, D⟩ := by
  classical
  obtain ⟨Γ₀, hΓ₀⟩ := Multiset.exists_cons_of_mem hχ
  have herase : @Multiset.erase _ (Classical.decEq _) Γ χ = Γ₀ := by
    rw [hΓ₀, @Multiset.erase_cons_head _ (Classical.decEq _) χ Γ₀]
  have hweak : ∀ (r' : G4wLeftApp P), r' = ⟨[], [Γ₀]⟩ →
      (∀ Γ' ∈ r'.ctx, G4iMProves ⟨Γ' + C, D⟩) → G4iMProves ⟨Γ + C, D⟩ := by
    rintro r' rfl hc
    obtain ⟨d⟩ := g4iMProves_iff.mp (hc Γ₀ (by simp))
    rw [hΓ₀, Multiset.cons_add]
    exact g4iMProves_iff.mpr ⟨G4iMDeriv.weakL χ d⟩
  cases χ with
  | var _ | bot | box _ =>
    simp only [g4wLeftAppsAt, herase, List.mem_singleton] at hr
    exact hweak r hr hctx
  | and φ ψ =>
    simp only [g4wLeftAppsAt, herase, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · obtain ⟨d⟩ := g4iMProves_iff.mp (hctx (φ ::ₘ ψ ::ₘ Γ₀) (by simp))
      rw [Multiset.cons_add, Multiset.cons_add] at d
      rw [hΓ₀, Multiset.cons_add]
      exact g4iMProves_iff.mpr ⟨G4iMDeriv.andL d⟩
    · exact hweak _ rfl hctx
  | or φ ψ =>
    simp only [g4wLeftAppsAt, herase, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · obtain ⟨d₁⟩ := g4iMProves_iff.mp (hctx (φ ::ₘ Γ₀) (by simp))
      obtain ⟨d₂⟩ := g4iMProves_iff.mp (hctx (ψ ::ₘ Γ₀) (by simp))
      rw [Multiset.cons_add] at d₁ d₂
      rw [hΓ₀, Multiset.cons_add]
      exact g4iMProves_iff.mpr ⟨G4iMDeriv.orL d₁ d₂⟩
    · exact hweak _ rfl hctx
  | imp α ψ =>
    cases α with
    | var q =>
      simp only [g4wLeftAppsAt, herase] at hr
      split_ifs at hr with hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · have hq₀ : IntModalFormula.var q ∈ Γ₀ := by
            have hne : IntModalFormula.var q ≠ (IntModalFormula.var q).imp ψ := nofun
            rw [hΓ₀] at hq
            exact (Multiset.mem_cons.mp hq).resolve_left hne
          obtain ⟨Γ₁, rfl⟩ := Multiset.exists_cons_of_mem hq₀
          have hrep : replaceFormula Γ ((IntModalFormula.var q).imp ψ) ψ =
              ψ ::ₘ IntModalFormula.var q ::ₘ Γ₁ := by
            rw [hΓ₀, replaceFormula_cons_self]
          obtain ⟨d⟩ := g4iMProves_iff.mp
            (hctx (replaceFormula Γ ((IntModalFormula.var q).imp ψ) ψ) (by simp))
          rw [hrep, Multiset.cons_add, Multiset.cons_add,
            Multiset.cons_swap ψ (IntModalFormula.var q)] at d
          rw [hΓ₀, Multiset.cons_add, Multiset.cons_add,
            Multiset.cons_swap ((IntModalFormula.var q).imp ψ) (IntModalFormula.var q)]
          exact g4iMProves_iff.mpr ⟨G4iMDeriv.impAtomL q d⟩
        · exact hweak _ rfl hctx
      · rw [List.mem_singleton] at hr
        exact hweak _ hr hctx
    | bot | box _ =>
      simp only [g4wLeftAppsAt, herase, List.mem_singleton] at hr
      exact hweak r hr hctx
    | and φ₁ φ₂ =>
      simp only [g4wLeftAppsAt, herase, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · obtain ⟨d⟩ := g4iMProves_iff.mp (hctx (φ₁.imp (φ₂.imp ψ) ::ₘ Γ₀) (by simp))
        rw [Multiset.cons_add] at d
        rw [hΓ₀, Multiset.cons_add]
        exact g4iMProves_iff.mpr ⟨G4iMDeriv.impAndL d⟩
      · exact hweak _ rfl hctx
    | or φ₁ φ₂ =>
      simp only [g4wLeftAppsAt, herase, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · obtain ⟨d⟩ := g4iMProves_iff.mp (hctx (φ₁.imp ψ ::ₘ φ₂.imp ψ ::ₘ Γ₀) (by simp))
        rw [Multiset.cons_add, Multiset.cons_add] at d
        rw [hΓ₀, Multiset.cons_add]
        exact g4iMProves_iff.mpr ⟨G4iMDeriv.impOrL d⟩
      · exact hweak _ rfl hctx
    | imp φ₁ φ₂ =>
      simp only [g4wLeftAppsAt, herase, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · obtain ⟨d₁⟩ := g4iMProves_iff.mp (hnon ⟨φ₂.imp ψ ::ₘ Γ₀, {φ₁.imp φ₂}⟩ (by simp))
        obtain ⟨d₂⟩ := g4iMProves_iff.mp (hctx (ψ ::ₘ Γ₀) (by simp))
        dsimp only at d₁
        rw [Multiset.cons_add] at d₁ d₂
        rw [hΓ₀, Multiset.cons_add]
        exact g4iMProves_iff.mpr ⟨G4iMDeriv.impImpL d₁ d₂⟩
      · exact hweak _ rfl hctx

/-- Free-context property for `g4wLeftApps Γ`: if every premise of `r ∈ g4wLeftApps Γ`
(extended by `C` and `D`) is `G4iM`-provable, then `⟨Γ + C, D⟩` is `G4iM`-provable (in particular
for any single-conclusion `D`). -/
theorem G4wLeftApp.free_context {Γ : Multiset (IntModalFormula P)} {r : G4wLeftApp P}
    (hr : r ∈ g4wLeftApps Γ) (C D : Multiset (IntModalFormula P))
    (hnon : ∀ T ∈ r.nonCtx, G4iMProves ⟨T.ant + C, T.succ⟩)
    (hctx : ∀ Γ' ∈ r.ctx, G4iMProves ⟨Γ' + C, D⟩) :
    G4iMProves ⟨Γ + C, D⟩ := by
  rw [g4wLeftApps, List.mem_flatMap] at hr
  rcases hr with ⟨χ, hχ, hrAt⟩
  exact g4wLeftAppsAt_free_context (Multiset.mem_toList.mp hχ) hrAt C D hnon hctx

private lemma g4wLeftAppsAt_props {Γ : Multiset (IntModalFormula P)} {χ : IntModalFormula P}
    {r : G4wLeftApp P} (hχ : χ ∈ Γ) (hr : r ∈ g4wLeftAppsAt Γ χ) :
    (∀ T ∈ r.nonCtx, Multiset.IsDershowitzMannaLT T.formMultiset Γ ∧
        Multiset.IsDershowitzMannaLT T.ant Γ ∧ T.IsSingleConclusion ∧
        (∀ c : Polarity, T.signedVars c ⊆ IntModalFormula.multisetSignedVars c.dual Γ) ∧
        (∀ c : Polarity,
          IntModalFormula.multisetSignedVars c T.ant ⊆
            IntModalFormula.multisetSignedVars c Γ)) ∧
    (∀ Γ' ∈ r.ctx, Multiset.IsDershowitzMannaLT Γ' Γ ∧
        (∀ c : Polarity,
          IntModalFormula.multisetSignedVars c Γ' ⊆ IntModalFormula.multisetSignedVars c Γ)) := by
  classical
  obtain ⟨Γ₀, hΓ₀⟩ := Multiset.exists_cons_of_mem hχ
  have herase : @Multiset.erase _ (Classical.decEq _) Γ χ = Γ₀ := by
    rw [hΓ₀, @Multiset.erase_cons_head _ (Classical.decEq _) χ Γ₀]
  have hweakProps : ∀ (r' : G4wLeftApp P), r' = ⟨[], [Γ₀]⟩ →
      (∀ T ∈ r'.nonCtx, Multiset.IsDershowitzMannaLT T.formMultiset Γ ∧
          Multiset.IsDershowitzMannaLT T.ant Γ ∧ T.IsSingleConclusion ∧
          (∀ c : Polarity, T.signedVars c ⊆ IntModalFormula.multisetSignedVars c.dual Γ) ∧
          (∀ c : Polarity,
            IntModalFormula.multisetSignedVars c T.ant ⊆
              IntModalFormula.multisetSignedVars c Γ)) ∧
      (∀ Γ' ∈ r'.ctx, Multiset.IsDershowitzMannaLT Γ' Γ ∧
          (∀ c : Polarity,
            IntModalFormula.multisetSignedVars c Γ' ⊆
              IntModalFormula.multisetSignedVars c Γ)) := by
    rintro r' rfl
    refine ⟨by simp, fun Γ' hmem ↦ ?_⟩
    rw [List.mem_singleton.mp hmem, hΓ₀]
    exact ⟨IntModalFormula.isDershowitzMannaLT_self_cons χ Γ₀,
      fun c ↦ IntModalFormula.multisetSignedVars_mono (Multiset.le_cons_self Γ₀ χ)⟩
  cases χ with
  | var _ | bot | box _ =>
    simp only [g4wLeftAppsAt, herase, List.mem_singleton] at hr
    exact hweakProps r hr
  | and φ ψ =>
    simp only [g4wLeftAppsAt, herase, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨by simp, fun Γ' hmem ↦ ?_⟩
      rw [List.mem_singleton.mp hmem, hΓ₀]
      have hφ := IntModalFormula.weight_pos φ
      have hψ := IntModalFormula.weight_pos ψ
      refine ⟨IntModalFormula.isDershowitzMannaLT_cons₂_of_lt Γ₀ (by simp; omega)
          (by simp; omega), fun c p hp ↦ ?_⟩
      simp only [IntModalFormula.multisetSignedVars_cons, IntModalFormula.signedVars_and,
        Set.mem_union] at hp ⊢
      tauto
    · exact hweakProps _ rfl
  | or φ ψ =>
    simp only [g4wLeftAppsAt, herase, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨by simp, fun Γ' hmem ↦ ?_⟩
      have hφ := IntModalFormula.weight_pos φ
      have hψ := IntModalFormula.weight_pos ψ
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · rw [hΓ₀]
        refine ⟨IntModalFormula.isDershowitzMannaLT_cons_of_lt Γ₀ (by simp; omega),
          fun c p hp ↦ ?_⟩
        simp only [IntModalFormula.multisetSignedVars_cons, IntModalFormula.signedVars_or,
          Set.mem_union] at hp ⊢
        tauto
      · rw [List.mem_singleton.mp hmem', hΓ₀]
        refine ⟨IntModalFormula.isDershowitzMannaLT_cons_of_lt Γ₀ (by simp; omega),
          fun c p hp ↦ ?_⟩
        simp only [IntModalFormula.multisetSignedVars_cons, IntModalFormula.signedVars_or,
          Set.mem_union] at hp ⊢
        tauto
    · exact hweakProps _ rfl
  | imp α ψ =>
    cases α with
    | var q =>
      simp only [g4wLeftAppsAt, herase] at hr
      split_ifs at hr with hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · refine ⟨by simp, fun Γ' hmem ↦ ?_⟩
          rw [List.mem_singleton.mp hmem]
          refine ⟨weightLT_replaceFormula hχ (by simp; omega),
            fun c ↦ multisetSignedVars_replaceFormula hχ (fun d ↦ by simp) c⟩
        · exact hweakProps _ rfl
      · rw [List.mem_singleton] at hr
        exact hweakProps _ hr
    | bot | box _ =>
      simp only [g4wLeftAppsAt, herase, List.mem_singleton] at hr
      exact hweakProps r hr
    | and φ₁ φ₂ =>
      simp only [g4wLeftAppsAt, herase, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · refine ⟨by simp, fun Γ' hmem ↦ ?_⟩
        rw [List.mem_singleton.mp hmem, hΓ₀]
        refine ⟨IntModalFormula.isDershowitzMannaLT_cons_of_lt Γ₀ (by simp; omega),
          fun c p hp ↦ ?_⟩
        simp only [IntModalFormula.multisetSignedVars_cons, IntModalFormula.signedVars_imp,
          IntModalFormula.signedVars_and, Set.mem_union] at hp ⊢
        tauto
      · exact hweakProps _ rfl
    | or φ₁ φ₂ =>
      simp only [g4wLeftAppsAt, herase, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · refine ⟨by simp, fun Γ' hmem ↦ ?_⟩
        rw [List.mem_singleton.mp hmem, hΓ₀]
        have hφ₁ := IntModalFormula.weight_pos φ₁
        have hφ₂ := IntModalFormula.weight_pos φ₂
        refine ⟨IntModalFormula.isDershowitzMannaLT_cons₂_of_lt Γ₀ (by simp; omega)
            (by simp; omega), fun c p hp ↦ ?_⟩
        simp only [IntModalFormula.multisetSignedVars_cons, IntModalFormula.signedVars_imp,
          IntModalFormula.signedVars_or, Set.mem_union] at hp ⊢
        tauto
      · exact hweakProps _ rfl
    | imp φ₁ φ₂ =>
      simp only [g4wLeftAppsAt, herase, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · have hφ₁ := IntModalFormula.weight_pos φ₁
        have hψ := IntModalFormula.weight_pos ψ
        refine ⟨fun T hT ↦ ?_, fun Γ' hmem ↦ ?_⟩
        · rw [List.mem_singleton.mp hT, hΓ₀]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · have hrep := IntModalFormula.isDershowitzMannaLT_of_replace (X := Γ₀)
              (Y := φ₂.imp ψ ::ₘ {φ₁.imp φ₂}) (Z := {(φ₁.imp φ₂).imp ψ}) (by simp)
              (fun y hy ↦ by
                rcases Multiset.mem_cons.mp hy with rfl | hy'
                · exact ⟨(φ₁.imp φ₂).imp ψ, by simp, by simp; omega⟩
                · rw [Multiset.mem_singleton.mp hy']
                  exact ⟨(φ₁.imp φ₂).imp ψ, by simp, by simp; omega⟩)
            have hL : (⟨φ₂.imp ψ ::ₘ Γ₀, {φ₁.imp φ₂}⟩ : ModalSequent P).formMultiset =
                Γ₀ + (φ₂.imp ψ ::ₘ {φ₁.imp φ₂}) := by
              rw [ModalSequent.formMultiset_mk, Multiset.cons_add, Multiset.add_cons]
            have hR : (φ₁.imp φ₂).imp ψ ::ₘ Γ₀ = Γ₀ + {(φ₁.imp φ₂).imp ψ} := by
              rw [add_comm, Multiset.singleton_add]
            rwa [hL, hR]
          · exact IntModalFormula.isDershowitzMannaLT_cons_of_lt Γ₀ (by simp; omega)
          · simp
          · intro c p hp
            simp only [ModalSequent.signedVars_def, IntModalFormula.multisetSignedVars_cons,
              IntModalFormula.multisetSignedVars_singleton, IntModalFormula.signedVars_imp,
              Polarity.dual_dual, Set.mem_union] at hp ⊢
            tauto
          · intro c p hp
            simp only [IntModalFormula.multisetSignedVars_cons, IntModalFormula.signedVars_imp,
              Set.mem_union] at hp ⊢
            tauto
        · rw [List.mem_singleton.mp hmem, hΓ₀]
          refine ⟨IntModalFormula.isDershowitzMannaLT_cons_of_lt Γ₀ (by simp; omega),
            fun c p hp ↦ ?_⟩
          simp only [IntModalFormula.multisetSignedVars_cons, IntModalFormula.signedVars_imp,
            Set.mem_union] at hp ⊢
          tauto
      · exact hweakProps _ rfl

theorem G4wLeftApp.weightLT_nonCtx {Γ : Multiset (IntModalFormula P)} {r : G4wLeftApp P}
    (hr : r ∈ g4wLeftApps Γ) :
    ∀ T ∈ r.nonCtx, Multiset.IsDershowitzMannaLT T.formMultiset Γ := by
  rw [g4wLeftApps, List.mem_flatMap] at hr
  rcases hr with ⟨χ, hχ, hrAt⟩
  intro T hT
  exact ((g4wLeftAppsAt_props (Multiset.mem_toList.mp hχ) hrAt).1 T hT).1

theorem G4wLeftApp.weightLT_nonCtx_ant {Γ : Multiset (IntModalFormula P)} {r : G4wLeftApp P}
    (hr : r ∈ g4wLeftApps Γ) :
    ∀ T ∈ r.nonCtx, Multiset.IsDershowitzMannaLT T.ant Γ := by
  rw [g4wLeftApps, List.mem_flatMap] at hr
  rcases hr with ⟨χ, hχ, hrAt⟩
  intro T hT
  exact ((g4wLeftAppsAt_props (Multiset.mem_toList.mp hχ) hrAt).1 T hT).2.1

theorem G4wLeftApp.weightLT_ctx {Γ : Multiset (IntModalFormula P)} {r : G4wLeftApp P}
    (hr : r ∈ g4wLeftApps Γ) :
    ∀ Γ' ∈ r.ctx, Multiset.IsDershowitzMannaLT Γ' Γ := by
  rw [g4wLeftApps, List.mem_flatMap] at hr
  rcases hr with ⟨χ, hχ, hrAt⟩
  intro Γ' hΓ'
  exact ((g4wLeftAppsAt_props (Multiset.mem_toList.mp hχ) hrAt).2 Γ' hΓ').1

theorem G4wLeftApp.nonCtx_isSingleConclusion {Γ : Multiset (IntModalFormula P)}
    {r : G4wLeftApp P} (hr : r ∈ g4wLeftApps Γ) :
    ∀ T ∈ r.nonCtx, T.IsSingleConclusion := by
  rw [g4wLeftApps, List.mem_flatMap] at hr
  rcases hr with ⟨χ, hχ, hrAt⟩
  intro T hT
  exact ((g4wLeftAppsAt_props (Multiset.mem_toList.mp hχ) hrAt).1 T hT).2.2.1

theorem G4wLeftApp.signedVars_nonCtx {Γ : Multiset (IntModalFormula P)} {r : G4wLeftApp P}
    (hr : r ∈ g4wLeftApps Γ) (c : Polarity) :
    ∀ T ∈ r.nonCtx, T.signedVars c ⊆ IntModalFormula.multisetSignedVars c.dual Γ := by
  rw [g4wLeftApps, List.mem_flatMap] at hr
  rcases hr with ⟨χ, hχ, hrAt⟩
  intro T hT
  exact ((g4wLeftAppsAt_props (Multiset.mem_toList.mp hχ) hrAt).1 T hT).2.2.2.1 c

theorem G4wLeftApp.signedVars_nonCtx_ant {Γ : Multiset (IntModalFormula P)} {r : G4wLeftApp P}
    (hr : r ∈ g4wLeftApps Γ) (c : Polarity) :
    ∀ T ∈ r.nonCtx,
      IntModalFormula.multisetSignedVars c T.ant ⊆ IntModalFormula.multisetSignedVars c Γ := by
  rw [g4wLeftApps, List.mem_flatMap] at hr
  rcases hr with ⟨χ, hχ, hrAt⟩
  intro T hT
  exact ((g4wLeftAppsAt_props (Multiset.mem_toList.mp hχ) hrAt).1 T hT).2.2.2.2 c

theorem G4wLeftApp.signedVars_ctx {Γ : Multiset (IntModalFormula P)} {r : G4wLeftApp P}
    (hr : r ∈ g4wLeftApps Γ) (c : Polarity) :
    ∀ Γ' ∈ r.ctx,
      IntModalFormula.multisetSignedVars c Γ' ⊆ IntModalFormula.multisetSignedVars c Γ := by
  rw [g4wLeftApps, List.mem_flatMap] at hr
  rcases hr with ⟨χ, hχ, hrAt⟩
  intro Γ' hΓ'
  exact ((g4wLeftAppsAt_props (Multiset.mem_toList.mp hχ) hrAt).2 Γ' hΓ').2 c

/-! #### Completeness Extraction Lemmas for `g4wLeftApps` -/

theorem mem_g4wLeftApps_andL (φ ψ : IntModalFormula P)
    (Γ' : Multiset (IntModalFormula P)) :
    (⟨[], [φ ::ₘ ψ ::ₘ Γ']⟩ : G4wLeftApp P) ∈ g4wLeftApps (φ.and ψ ::ₘ Γ') := by
  refine List.mem_flatMap.mpr ⟨φ.and ψ, Multiset.mem_toList.mpr (Multiset.mem_cons_self _ _), ?_⟩
  simp [g4wLeftAppsAt, @Multiset.erase_cons_head _ (Classical.decEq _)]

theorem mem_g4wLeftApps_orL (φ ψ : IntModalFormula P)
    (Γ' : Multiset (IntModalFormula P)) :
    (⟨[], [φ ::ₘ Γ', ψ ::ₘ Γ']⟩ : G4wLeftApp P) ∈ g4wLeftApps (φ.or ψ ::ₘ Γ') := by
  refine List.mem_flatMap.mpr ⟨φ.or ψ, Multiset.mem_toList.mpr (Multiset.mem_cons_self _ _), ?_⟩
  simp [g4wLeftAppsAt, @Multiset.erase_cons_head _ (Classical.decEq _)]

theorem mem_g4wLeftApps_impAndL (φ₁ φ₂ ψ : IntModalFormula P)
    (Γ' : Multiset (IntModalFormula P)) :
    (⟨[], [φ₁.imp (φ₂.imp ψ) ::ₘ Γ']⟩ : G4wLeftApp P) ∈
      g4wLeftApps ((φ₁.and φ₂).imp ψ ::ₘ Γ') := by
  refine List.mem_flatMap.mpr
    ⟨(φ₁.and φ₂).imp ψ, Multiset.mem_toList.mpr (Multiset.mem_cons_self _ _), ?_⟩
  simp [g4wLeftAppsAt, @Multiset.erase_cons_head _ (Classical.decEq _)]

theorem mem_g4wLeftApps_impOrL (φ₁ φ₂ ψ : IntModalFormula P)
    (Γ' : Multiset (IntModalFormula P)) :
    (⟨[], [φ₁.imp ψ ::ₘ φ₂.imp ψ ::ₘ Γ']⟩ : G4wLeftApp P) ∈
      g4wLeftApps ((φ₁.or φ₂).imp ψ ::ₘ Γ') := by
  refine List.mem_flatMap.mpr
    ⟨(φ₁.or φ₂).imp ψ, Multiset.mem_toList.mpr (Multiset.mem_cons_self _ _), ?_⟩
  simp [g4wLeftAppsAt, @Multiset.erase_cons_head _ (Classical.decEq _)]

theorem mem_g4wLeftApps_impImpL (φ₁ φ₂ ψ : IntModalFormula P)
    (Γ' : Multiset (IntModalFormula P)) :
    (⟨[⟨φ₂.imp ψ ::ₘ Γ', {φ₁.imp φ₂}⟩], [ψ ::ₘ Γ']⟩ : G4wLeftApp P) ∈
      g4wLeftApps ((φ₁.imp φ₂).imp ψ ::ₘ Γ') := by
  refine List.mem_flatMap.mpr
    ⟨(φ₁.imp φ₂).imp ψ, Multiset.mem_toList.mpr (Multiset.mem_cons_self _ _), ?_⟩
  simp [g4wLeftAppsAt, @Multiset.erase_cons_head _ (Classical.decEq _)]

theorem mem_g4wLeftApps_weakL (χ : IntModalFormula P)
    (Γ' : Multiset (IntModalFormula P)) :
    (⟨[], [Γ']⟩ : G4wLeftApp P) ∈ g4wLeftApps (χ ::ₘ Γ') := by
  refine List.mem_flatMap.mpr ⟨χ, Multiset.mem_toList.mpr (Multiset.mem_cons_self _ _), ?_⟩
  cases χ with
  | var _ | bot | and _ _ | or _ _ | box _ =>
    simp [g4wLeftAppsAt, @Multiset.erase_cons_head _ (Classical.decEq _)]
  | imp α _ =>
    cases α with
    | var _ =>
      simp only [g4wLeftAppsAt]
      split_ifs <;> simp [@Multiset.erase_cons_head _ (Classical.decEq _)]
    | bot | and _ _ | or _ _ | imp _ _ | box _ =>
      simp [g4wLeftAppsAt, @Multiset.erase_cons_head _ (Classical.decEq _)]

theorem mem_g4wLeftApps_impAtomL {Γ : Multiset (IntModalFormula P)} {q : P}
    {ψ : IntModalFormula P} (hq : IntModalFormula.var q ∈ Γ)
    (himp : (IntModalFormula.var q).imp ψ ∈ Γ) :
    (⟨[], [replaceFormula Γ ((IntModalFormula.var q).imp ψ) ψ]⟩ : G4wLeftApp P) ∈
      g4wLeftApps Γ := by
  classical
  refine List.mem_flatMap.mpr
    ⟨(IntModalFormula.var q).imp ψ, Multiset.mem_toList.mpr himp, ?_⟩
  simp only [g4wLeftAppsAt]
  split_ifs
  exact List.mem_cons_self

end LeftRules

/-! ### 3. Full $\mathbf{G4w}$ Backward Rule Schema (`g4wRuleApps`) -/

section FullRules
variable {P : Type u}

private noncomputable def rightRuleApps (S : ModalSequent P) : List (List (ModalSequent P)) :=
  match S.succ.toList with
  | [φ] =>
    let weakApp : List (ModalSequent P) := [⟨S.ant, 0⟩]
    match φ with
    | .and φ₁ φ₂ => [[⟨S.ant, {φ₁}⟩, ⟨S.ant, {φ₂}⟩], weakApp]
    | .or φ₁ φ₂ => [[⟨S.ant, {φ₁}⟩], [⟨S.ant, {φ₂}⟩], weakApp]
    | .imp φ₁ φ₂ => [[⟨φ₁ ::ₘ S.ant, {φ₂}⟩], weakApp]
    | _ => [weakApp]
  | _ => []

/-- All premise lists of $\mathbf{G4w}$ rules backward applicable to `S`. -/
noncomputable def g4wRuleApps (S : ModalSequent P) : List (List (ModalSequent P)) :=
  (g4wLeftApps S.ant).map (fun r ↦ r.nonCtx ++ r.ctx.map (fun Γ' ↦ ⟨Γ', S.succ⟩)) ++
    rightRuleApps S

private lemma succ_eq_singleton_of_toList_eq {S : ModalSequent P} {φ : IntModalFormula P}
    (h : S.succ.toList = [φ]) : S.succ = {φ} := by
  have hc := congrArg (fun l : List (IntModalFormula P) ↦ (l : Multiset (IntModalFormula P))) h
  simpa using hc

private lemma rightRuleApps_free_context {S : ModalSequent P}
    {prems : List (ModalSequent P)} (hprems : prems ∈ rightRuleApps S)
    (C : Multiset (IntModalFormula P)) (h : ∀ T ∈ prems, G4iMProves ⟨T.ant + C, T.succ⟩) :
    G4iMProves ⟨S.ant + C, S.succ⟩ := by
  simp only [rightRuleApps] at hprems
  split at hprems
  · rename_i φ hlist
    have hsucc : S.succ = {φ} := succ_eq_singleton_of_toList_eq hlist
    rw [hsucc]
    have hweak : ∀ p : List (ModalSequent P), p = [⟨S.ant, 0⟩] →
        (∀ T ∈ p, G4iMProves ⟨T.ant + C, T.succ⟩) → G4iMProves ⟨S.ant + C, {φ}⟩ := by
      rintro p rfl hp
      obtain ⟨d⟩ := g4iMProves_iff.mp (hp ⟨S.ant, 0⟩ (by simp))
      exact g4iMProves_iff.mpr ⟨G4iMDeriv.weakR φ d⟩
    cases φ with
    | var _ | bot | box _ =>
      simp only [List.mem_singleton] at hprems
      exact hweak prems hprems h
    | and φ₁ φ₂ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hprems
      rcases hprems with rfl | rfl
      · obtain ⟨d₁⟩ := g4iMProves_iff.mp (h ⟨S.ant, {φ₁}⟩ (by simp))
        obtain ⟨d₂⟩ := g4iMProves_iff.mp (h ⟨S.ant, {φ₂}⟩ (by simp))
        exact g4iMProves_iff.mpr ⟨G4iMDeriv.andR d₁ d₂⟩
      · exact hweak _ rfl h
    | or φ₁ φ₂ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hprems
      rcases hprems with rfl | rfl | rfl
      · obtain ⟨d⟩ := g4iMProves_iff.mp (h ⟨S.ant, {φ₁}⟩ (by simp))
        exact g4iMProves_iff.mpr ⟨G4iMDeriv.orR₀ φ₁ φ₂ d⟩
      · obtain ⟨d⟩ := g4iMProves_iff.mp (h ⟨S.ant, {φ₂}⟩ (by simp))
        exact g4iMProves_iff.mpr ⟨G4iMDeriv.orR₁ φ₁ φ₂ d⟩
      · exact hweak _ rfl h
    | imp φ₁ φ₂ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hprems
      rcases hprems with rfl | rfl
      · obtain ⟨d⟩ := g4iMProves_iff.mp (h ⟨φ₁ ::ₘ S.ant, {φ₂}⟩ (by simp))
        rw [Multiset.cons_add] at d
        exact g4iMProves_iff.mpr ⟨G4iMDeriv.impR d⟩
      · exact hweak _ rfl h
  · simp at hprems

/-- Free-context property for `g4wRuleApps S`. -/
theorem g4wRuleApps_free_context {S : ModalSequent P} {prems : List (ModalSequent P)}
    (hprems : prems ∈ g4wRuleApps S) (C : Multiset (IntModalFormula P))
    (h : ∀ T ∈ prems, G4iMProves ⟨T.ant + C, T.succ⟩) :
    G4iMProves ⟨S.ant + C, S.succ⟩ := by
  rw [g4wRuleApps, List.mem_append] at hprems
  rcases hprems with hleft | hright
  · rw [List.mem_map] at hleft
    rcases hleft with ⟨r, hr, rfl⟩
    rw [g4wLeftApps, List.mem_flatMap] at hr
    rcases hr with ⟨χ, hχ, hrAt⟩
    exact g4wLeftAppsAt_free_context (Multiset.mem_toList.mp hχ) hrAt C S.succ
      (fun T hT ↦ h T (List.mem_append_left _ hT))
      (fun Γ' hΓ' ↦ h ⟨Γ', S.succ⟩ (List.mem_append_right _ (List.mem_map_of_mem hΓ')))
  · exact rightRuleApps_free_context hright C h

private lemma rightRuleApps_props {S : ModalSequent P}
    {prems : List (ModalSequent P)} (hprems : prems ∈ rightRuleApps S) :
    ∀ T ∈ prems, ModalSequent.WeightLT T S ∧ T.IsSingleConclusion ∧
      (∀ c : Polarity, T.signedVars c ⊆ S.signedVars c) := by
  simp only [rightRuleApps] at hprems
  split at hprems
  · rename_i φ hlist
    have hsucc : S.succ = {φ} := succ_eq_singleton_of_toList_eq hlist
    have hweakProps : ∀ p : List (ModalSequent P), p = [⟨S.ant, 0⟩] →
        ∀ T ∈ p, ModalSequent.WeightLT T S ∧ T.IsSingleConclusion ∧
          (∀ c : Polarity, T.signedVars c ⊆ S.signedVars c) := by
      rintro p rfl T hT
      rw [List.mem_singleton.mp hT]
      refine ⟨?_, by simp, fun c p hp ↦ ?_⟩
      · rw [ModalSequent.weightLT_iff, ModalSequent.formMultiset_mk,
          ModalSequent.formMultiset_def, hsucc, add_zero, add_comm S.ant {φ},
          Multiset.singleton_add]
        exact IntModalFormula.isDershowitzMannaLT_self_cons φ S.ant
      · simp only [ModalSequent.signedVars_def, IntModalFormula.multisetSignedVars_zero,
          Set.union_empty] at hp ⊢
        exact Set.mem_union_left _ hp
    have hsub_succ : ∀ ψ : IntModalFormula P, ψ.weight < φ.weight →
        (∀ c : Polarity, ψ.signedVars c ⊆ φ.signedVars c) →
        ModalSequent.WeightLT ⟨S.ant, {ψ}⟩ S ∧
          (⟨S.ant, {ψ}⟩ : ModalSequent P).IsSingleConclusion ∧
          (∀ c : Polarity, (⟨S.ant, {ψ}⟩ : ModalSequent P).signedVars c ⊆ S.signedVars c) := by
      intro ψ hlt hvars
      refine ⟨?_, by simp, fun c p hp ↦ ?_⟩
      · rw [ModalSequent.weightLT_iff, ModalSequent.formMultiset_mk,
          ModalSequent.formMultiset_def, hsucc, add_comm S.ant {ψ}, add_comm S.ant {φ},
          Multiset.singleton_add, Multiset.singleton_add]
        exact IntModalFormula.isDershowitzMannaLT_cons_of_lt S.ant hlt
      · simp only [ModalSequent.signedVars_def, IntModalFormula.multisetSignedVars_singleton,
          hsucc, Set.mem_union] at hp ⊢
        rcases hp with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (hvars c h2)
    cases φ with
    | var _ | bot | box _ =>
      simp only [List.mem_singleton] at hprems
      exact hweakProps prems hprems
    | and φ₁ φ₂ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hprems
      rcases hprems with rfl | rfl
      · intro T hT
        have h1 := IntModalFormula.weight_pos φ₁
        have h2 := IntModalFormula.weight_pos φ₂
        rcases List.mem_cons.mp hT with rfl | hT'
        · exact hsub_succ φ₁ (by simp; omega) (fun c p hp ↦ by simp [hp])
        · rw [List.mem_singleton.mp hT']
          exact hsub_succ φ₂ (by simp; omega) (fun c p hp ↦ by simp [hp])
      · exact hweakProps _ rfl
    | or φ₁ φ₂ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hprems
      rcases hprems with rfl | rfl | rfl
      · intro T hT
        rw [List.mem_singleton.mp hT]
        have h2 := IntModalFormula.weight_pos φ₂
        exact hsub_succ φ₁ (by simp; omega) (fun c p hp ↦ by simp [hp])
      · intro T hT
        rw [List.mem_singleton.mp hT]
        have h1 := IntModalFormula.weight_pos φ₁
        exact hsub_succ φ₂ (by simp; omega) (fun c p hp ↦ by simp [hp])
      · exact hweakProps _ rfl
    | imp φ₁ φ₂ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hprems
      rcases hprems with rfl | rfl
      · intro T hT
        rw [List.mem_singleton.mp hT]
        have h1 := IntModalFormula.weight_pos φ₁
        have h2 := IntModalFormula.weight_pos φ₂
        refine ⟨?_, by simp, fun c p hp ↦ ?_⟩
        · rw [ModalSequent.weightLT_iff, ModalSequent.formMultiset_mk,
            ModalSequent.formMultiset_def, hsucc]
          have hlt := IntModalFormula.isDershowitzMannaLT_cons₂_of_lt S.ant (ψ₁ := φ₁) (ψ₂ := φ₂)
            (φ := φ₁.imp φ₂) (by simp; omega) (by simp; omega)
          rwa [add_comm (φ₁ ::ₘ S.ant) {φ₂}, Multiset.singleton_add, Multiset.cons_swap,
            add_comm S.ant {φ₁.imp φ₂}, Multiset.singleton_add]
        · simp only [ModalSequent.signedVars_def, IntModalFormula.multisetSignedVars_cons,
            IntModalFormula.multisetSignedVars_singleton, hsucc, IntModalFormula.signedVars_imp,
            Set.mem_union] at hp ⊢
          tauto
      · exact hweakProps _ rfl
  · simp at hprems

/-- Every premise in `prems ∈ g4wRuleApps S` is strictly below `S` in `ModalSequent.WeightLT`. -/
theorem g4wRuleApps_weightLT {S : ModalSequent P} {prems : List (ModalSequent P)}
    (hprems : prems ∈ g4wRuleApps S) :
    ∀ T ∈ prems, ModalSequent.WeightLT T S := by
  rw [g4wRuleApps, List.mem_append] at hprems
  rcases hprems with hleft | hright
  · rw [List.mem_map] at hleft
    rcases hleft with ⟨r, hr, rfl⟩
    intro T hT
    rcases List.mem_append.mp hT with hnon | hctx
    · have hlt : Multiset.IsDershowitzMannaLT T.formMultiset S.ant :=
        G4wLeftApp.weightLT_nonCtx hr T hnon
      rw [ModalSequent.weightLT_iff, ModalSequent.formMultiset_def (S := S)]
      rcases eq_or_ne S.ant (S.ant + S.succ) with heq | hne
      · rwa [← heq]
      · exact hlt.trans (IntModalFormula.isDershowitzMannaLT_of_le_of_ne le_self_add hne)
    · rw [List.mem_map] at hctx
      rcases hctx with ⟨Γ', hΓ', rfl⟩
      rw [ModalSequent.weightLT_iff, ModalSequent.formMultiset_mk, ModalSequent.formMultiset_def,
        add_comm Γ' S.succ, add_comm S.ant S.succ]
      exact IntModalFormula.isDershowitzMannaLT_add_left S.succ
        (G4wLeftApp.weightLT_ctx hr Γ' hΓ')
  · intro T hT
    exact (rightRuleApps_props hright T hT).1

/-- Single-conclusion preservation for `g4wRuleApps S`. -/
theorem g4wRuleApps_isSingleConclusion {S : ModalSequent P} {prems : List (ModalSequent P)}
    (hprems : prems ∈ g4wRuleApps S) (hS : S.IsSingleConclusion) :
    ∀ T ∈ prems, T.IsSingleConclusion := by
  rw [g4wRuleApps, List.mem_append] at hprems
  rcases hprems with hleft | hright
  · rw [List.mem_map] at hleft
    rcases hleft with ⟨r, hr, rfl⟩
    intro T hT
    rcases List.mem_append.mp hT with hnon | hctx
    · exact G4wLeftApp.nonCtx_isSingleConclusion hr T hnon
    · rw [List.mem_map] at hctx
      rcases hctx with ⟨Γ', _, rfl⟩
      simpa only [ModalSequent.isSingleConclusion_iff] using hS
  · intro T hT
    exact (rightRuleApps_props hright T hT).2.1

/-- Signed-variable preservation for `g4wRuleApps S`. -/
theorem g4wRuleApps_signedVars {S : ModalSequent P} {prems : List (ModalSequent P)}
    (hprems : prems ∈ g4wRuleApps S) :
    ∀ T ∈ prems, ∀ c : Polarity, T.signedVars c ⊆ S.signedVars c := by
  rw [g4wRuleApps, List.mem_append] at hprems
  rcases hprems with hleft | hright
  · rw [List.mem_map] at hleft
    rcases hleft with ⟨r, hr, rfl⟩
    intro T hT c
    rcases List.mem_append.mp hT with hnon | hctx
    · exact (G4wLeftApp.signedVars_nonCtx hr c T hnon).trans
        (by rw [ModalSequent.signedVars_def]; exact Set.subset_union_left)
    · rw [List.mem_map] at hctx
      rcases hctx with ⟨Γ', hΓ', rfl⟩
      rw [ModalSequent.signedVars_def, ModalSequent.signedVars_def]
      exact Set.union_subset_union_left _ (G4wLeftApp.signedVars_ctx hr c.dual Γ' hΓ')
  · intro T hT c
    exact (rightRuleApps_props hright T hT).2.2 c

/-! #### Completeness Extraction Lemmas for `g4wRuleApps` -/

private lemma mem_g4wRuleApps_of_left {S : ModalSequent P} {r : G4wLeftApp P}
    (hr : r ∈ g4wLeftApps S.ant) :
    r.nonCtx ++ r.ctx.map (fun Γ' ↦ ⟨Γ', S.succ⟩) ∈ g4wRuleApps S := by
  rw [g4wRuleApps]
  exact List.mem_append_left _ (List.mem_map_of_mem hr)

private lemma mem_g4wRuleApps_of_right {S : ModalSequent P}
    {prems : List (ModalSequent P)} (hr : prems ∈ rightRuleApps S) :
    prems ∈ g4wRuleApps S := by
  rw [g4wRuleApps]
  exact List.mem_append_right _ hr

theorem exists_g4wRuleApps_andL {S : ModalSequent P} {φ ψ : IntModalFormula P}
    {Γ' : Multiset (IntModalFormula P)} (h : S.ant = φ.and ψ ::ₘ Γ') :
    ∃ prems ∈ g4wRuleApps S, prems = [⟨φ ::ₘ ψ ::ₘ Γ', S.succ⟩] := by
  have hr := mem_g4wLeftApps_andL φ ψ Γ'
  rw [← h] at hr
  exact ⟨_, mem_g4wRuleApps_of_left hr, by simp⟩

theorem exists_g4wRuleApps_orL {S : ModalSequent P} {φ ψ : IntModalFormula P}
    {Γ' : Multiset (IntModalFormula P)} (h : S.ant = φ.or ψ ::ₘ Γ') :
    ∃ prems ∈ g4wRuleApps S, prems = [⟨φ ::ₘ Γ', S.succ⟩, ⟨ψ ::ₘ Γ', S.succ⟩] := by
  have hr := mem_g4wLeftApps_orL φ ψ Γ'
  rw [← h] at hr
  exact ⟨_, mem_g4wRuleApps_of_left hr, by simp⟩

theorem exists_g4wRuleApps_impAndL {S : ModalSequent P} {φ₁ φ₂ ψ : IntModalFormula P}
    {Γ' : Multiset (IntModalFormula P)} (h : S.ant = (φ₁.and φ₂).imp ψ ::ₘ Γ') :
    ∃ prems ∈ g4wRuleApps S, prems = [⟨φ₁.imp (φ₂.imp ψ) ::ₘ Γ', S.succ⟩] := by
  have hr := mem_g4wLeftApps_impAndL φ₁ φ₂ ψ Γ'
  rw [← h] at hr
  exact ⟨_, mem_g4wRuleApps_of_left hr, by simp⟩

theorem exists_g4wRuleApps_impOrL {S : ModalSequent P} {φ₁ φ₂ ψ : IntModalFormula P}
    {Γ' : Multiset (IntModalFormula P)} (h : S.ant = (φ₁.or φ₂).imp ψ ::ₘ Γ') :
    ∃ prems ∈ g4wRuleApps S, prems = [⟨φ₁.imp ψ ::ₘ φ₂.imp ψ ::ₘ Γ', S.succ⟩] := by
  have hr := mem_g4wLeftApps_impOrL φ₁ φ₂ ψ Γ'
  rw [← h] at hr
  exact ⟨_, mem_g4wRuleApps_of_left hr, by simp⟩

theorem exists_g4wRuleApps_impImpL {S : ModalSequent P} {φ₁ φ₂ ψ : IntModalFormula P}
    {Γ' : Multiset (IntModalFormula P)} (h : S.ant = (φ₁.imp φ₂).imp ψ ::ₘ Γ') :
    ∃ prems ∈ g4wRuleApps S,
      prems = [⟨φ₂.imp ψ ::ₘ Γ', {φ₁.imp φ₂}⟩, ⟨ψ ::ₘ Γ', S.succ⟩] := by
  have hr := mem_g4wLeftApps_impImpL φ₁ φ₂ ψ Γ'
  rw [← h] at hr
  exact ⟨_, mem_g4wRuleApps_of_left hr, by simp⟩

theorem exists_g4wRuleApps_weakL {S : ModalSequent P} {χ : IntModalFormula P}
    {Γ' : Multiset (IntModalFormula P)} (h : S.ant = χ ::ₘ Γ') :
    ∃ prems ∈ g4wRuleApps S, prems = [⟨Γ', S.succ⟩] := by
  have hr := mem_g4wLeftApps_weakL χ Γ'
  rw [← h] at hr
  exact ⟨_, mem_g4wRuleApps_of_left hr, by simp⟩

theorem exists_g4wRuleApps_impAtomL {S : ModalSequent P} {q : P} {ψ : IntModalFormula P}
    (hq : IntModalFormula.var q ∈ S.ant) (himp : (IntModalFormula.var q).imp ψ ∈ S.ant) :
    ∃ prems ∈ g4wRuleApps S,
      prems = [⟨replaceFormula S.ant ((IntModalFormula.var q).imp ψ) ψ, S.succ⟩] :=
  ⟨_, mem_g4wRuleApps_of_left (mem_g4wLeftApps_impAtomL hq himp), by simp⟩

theorem exists_g4wRuleApps_weakR {S : ModalSequent P} {φ : IntModalFormula P}
    (h : S.succ = {φ}) :
    ∃ prems ∈ g4wRuleApps S, prems = [⟨S.ant, 0⟩] := by
  refine ⟨[⟨S.ant, 0⟩], mem_g4wRuleApps_of_right ?_, rfl⟩
  have hlist : S.succ.toList = [φ] := by rw [h, Multiset.toList_singleton]
  simp only [rightRuleApps, hlist]
  cases φ <;> simp

theorem exists_g4wRuleApps_andR {S : ModalSequent P} {φ₁ φ₂ : IntModalFormula P}
    (h : S.succ = {φ₁.and φ₂}) :
    ∃ prems ∈ g4wRuleApps S, prems = [⟨S.ant, {φ₁}⟩, ⟨S.ant, {φ₂}⟩] := by
  refine ⟨[⟨S.ant, {φ₁}⟩, ⟨S.ant, {φ₂}⟩], mem_g4wRuleApps_of_right ?_, rfl⟩
  have hlist : S.succ.toList = [φ₁.and φ₂] := by rw [h, Multiset.toList_singleton]
  simp [rightRuleApps, hlist]

theorem exists_g4wRuleApps_orR₀ {S : ModalSequent P} {φ₁ φ₂ : IntModalFormula P}
    (h : S.succ = {φ₁.or φ₂}) :
    ∃ prems ∈ g4wRuleApps S, prems = [⟨S.ant, {φ₁}⟩] := by
  refine ⟨[⟨S.ant, {φ₁}⟩], mem_g4wRuleApps_of_right ?_, rfl⟩
  have hlist : S.succ.toList = [φ₁.or φ₂] := by rw [h, Multiset.toList_singleton]
  simp [rightRuleApps, hlist]

theorem exists_g4wRuleApps_orR₁ {S : ModalSequent P} {φ₁ φ₂ : IntModalFormula P}
    (h : S.succ = {φ₁.or φ₂}) :
    ∃ prems ∈ g4wRuleApps S, prems = [⟨S.ant, {φ₂}⟩] := by
  refine ⟨[⟨S.ant, {φ₂}⟩], mem_g4wRuleApps_of_right ?_, rfl⟩
  have hlist : S.succ.toList = [φ₁.or φ₂] := by rw [h, Multiset.toList_singleton]
  simp [rightRuleApps, hlist]

theorem exists_g4wRuleApps_impR {S : ModalSequent P} {φ₁ φ₂ : IntModalFormula P}
    (h : S.succ = {φ₁.imp φ₂}) :
    ∃ prems ∈ g4wRuleApps S, prems = [⟨φ₁ ::ₘ S.ant, {φ₂}⟩] := by
  refine ⟨[⟨φ₁ ::ₘ S.ant, {φ₂}⟩], mem_g4wRuleApps_of_right ?_, rfl⟩
  have hlist : S.succ.toList = [φ₁.imp φ₂] := by rw [h, Multiset.toList_singleton]
  simp [rightRuleApps, hlist]

end FullRules

end

end Papers.arxiv_2208_04607
