module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Harrison-Trainor, Miles Kretschmer,
   "INFINITARY LOGIC HAS NO EXPRESSIVE EFFICIENCY OVER FINITARY LOGIC", arXiv:2209.05615,
   https://arxiv.org/abs/2209.05615, DOI: https://doi.org/10.1017/jsl.2023.19. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.ModelTheory.Infinitary.QuantifierClass
public import TauCeti.ModelTheory.Infinitary.Satisfiability

import TauCeti.ModelTheory.Interpolation.ConstantElimination

/-!
# Two-Set Existential-Inseparability Henkin Chain

This module provides the constant-relabelling maps, existential-inseparability invariant
`NoExSep`, request enumeration, and stage-by-stage state transition used to prove the countable
relational core of Malitz's preservation theorem in
`Papers.arxiv_2209_05615.MalitzPreservation`.

## Main declarations

- `Papers.arxiv_2209_05615.constMap`, `Papers.arxiv_2209_05615.onBoundedFormulaInf_inst`:
  language map relabelling Henkin constants on `L[[ℕ]]` and instantiation naturality.
- `Papers.arxiv_2209_05615.NoExSep`: two-set existential-inseparability invariant over a finite
  constant set `C`.
- `Papers.arxiv_2209_05615.ChainState`, `Papers.arxiv_2209_05615.ValidState`,
  `Papers.arxiv_2209_05615.ChainRequest`, `Papers.arxiv_2209_05615.stepState`,
  `Papers.arxiv_2209_05615.chainSeq`: the `ℕ`-indexed two-set Henkin chain preserving
  `ValidState`.

## Source correspondence

Source file: `main6-relative-version.tex` (arXiv:2209.05615).

-  (Henkin chain infrastructure):
  `Papers.arxiv_2209_05615.MalitzChain`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2209_05615

open FirstOrder FirstOrder.Language BoundedFormulaInf

/-! ### Constant-relabelling language maps and atomic countability -/

/-- Relabel the Henkin constants of `L[[ℕ]]` along `f : ℕ → ℕ`. -/
def constMap (L : Language.{u, v}) (f : ℕ → ℕ) : L[[ℕ]] →ᴸ L[[ℕ]] where
  onFunction
    | _, .inl g => .inl g
    | 0, .inr c => .inr (f c)
    | _ + 1, .inr x => PEmpty.elim x
  onRelation _ R := R

/-- `constMap` sends `L.con c` to `L.con (f c)`. -/
@[simp]
theorem constMap_onFunction_con (L : Language.{u, v}) (f : ℕ → ℕ) (c : ℕ) :
    (constMap L f).onFunction (L.con c) = L.con (f c) := rfl

/-- `constMap` sends the term of `L.con c` to the term of `L.con (f c)`. -/
@[simp]
theorem constMap_onTerm_con (L : Language.{u, v}) (f : ℕ → ℕ) (c : ℕ) {β : Type*} :
    (constMap L f).onTerm ((L.con c).term : L[[ℕ]].Term β) = (L.con (f c)).term := by
  simp only [Constants.term, LHom.onTerm, Language.con, constMap]
  congr 1
  funext i
  exact i.elim0

/-- `constMap L f` fixes the canonical inclusion `L.lhomWithConstants ℕ`. -/
theorem constMap_comp_lhomWithConstants (L : Language.{u, v}) (f : ℕ → ℕ) :
    (constMap L f).comp (L.lhomWithConstants ℕ) = L.lhomWithConstants ℕ := by
  apply LHom.funext <;> funext n s <;> rfl

/-- `constMap L f` fixes sentences coming from `L`. -/
theorem constMap_onBoundedFormulaInf_onLhom (L : Language.{u, v}) (f : ℕ → ℕ)
    {α : Type*} {n : ℕ} (φ : L.BoundedFormulaω α n) :
    (constMap L f).onBoundedFormulaInf ((L.lhomWithConstants ℕ).onBoundedFormulaInf φ) =
      (L.lhomWithConstants ℕ).onBoundedFormulaInf φ := by
  rw [← LHom.comp_onBoundedFormulaInf, constMap_comp_lhomWithConstants]

/-- Any language homomorphism preserves `IsAtomic`. -/
theorem isAtomic_onBoundedFormulaInf {L L' : Language} (g : L →ᴸ L')
    {α : Type*} {n : ℕ} {φ : L.BoundedFormulaω α n} (hφ : φ.IsAtomic) :
    (g.onBoundedFormulaInf φ).IsAtomic := by
  cases hφ with
  | equal t₁ t₂ => simp [BoundedFormulaInf.IsAtomic.equal]
  | rel R ts => simp [BoundedFormulaInf.IsAtomic.rel]

/-- Language homomorphisms commute with single-variable instantiation `inst`. -/
theorem onBoundedFormulaInf_inst {L L' : Language} (g : L →ᴸ L')
    {α : Type*} (φ : L.BoundedFormulaω α 1) (t : L.Term (α ⊕ Fin 0)) :
    g.onBoundedFormulaInf (φ.inst t) = (g.onBoundedFormulaInf φ).inst (g.onTerm t) := by
  rw [inst_def, LHom.onBoundedFormulaInf_substBounds, inst_def]

private def termToFinSumNat {L : Language.{u, v}} [L.IsRelational] {n : ℕ} :
    L[[ℕ]].Term (Empty ⊕ Fin n) → Fin n ⊕ ℕ
  | .var (.inl e) => e.elim
  | .var (.inr j) => .inl j
  | @Term.func _ _ k g _ =>
    match k, g with
    | _, .inl f => isEmptyElim f
    | 0, .inr c => .inr c
    | _ + 1, .inr x => PEmpty.elim x

private theorem termToFinSumNat_injective {L : Language.{u, v}} [L.IsRelational] {n : ℕ} :
    Function.Injective (termToFinSumNat (L := L) (n := n)) := by
  intro t₁ t₂ h
  cases t₁ with
  | var x₁ =>
    rcases x₁ with e₁ | j₁
    · exact e₁.elim
    · cases t₂ with
      | var x₂ =>
        rcases x₂ with e₂ | j₂
        · exact e₂.elim
        · simp only [termToFinSumNat, Sum.inl.injEq] at h
          rw [h]
      | @func k₂ g₂ ts₂ =>
        rcases g₂ with g₂ | c₂
        · exact isEmptyElim g₂
        · cases k₂ with
          | zero => simp [termToFinSumNat] at h
          | succ => exact PEmpty.elim c₂
  | @func k₁ g₁ ts₁ =>
    rcases g₁ with g₁ | c₁
    · exact isEmptyElim g₁
    · cases k₁ with
      | succ => exact PEmpty.elim c₁
      | zero =>
        cases t₂ with
        | var x₂ =>
          rcases x₂ with e₂ | j₂
          · exact e₂.elim
          · simp [termToFinSumNat] at h
        | @func k₂ g₂ ts₂ =>
          rcases g₂ with g₂ | c₂
          · exact isEmptyElim g₂
          · cases k₂ with
            | succ => exact PEmpty.elim c₂
            | zero =>
              simp only [termToFinSumNat] at h
              cases h
              congr 1
              funext i
              exact i.elim0

private theorem countable_term_withConstants {L : Language.{u, v}} [L.IsRelational] (n : ℕ) :
    Countable (L[[ℕ]].Term (Empty ⊕ Fin n)) :=
  termToFinSumNat_injective.countable

private theorem countable_isAtomic_withConstants {L : Language.{u, v}} [L.IsRelational]
    [Countable (Σ k, L.Relations k)] (n : ℕ) :
    Countable {φ : L[[ℕ]].BoundedFormulaω Empty n // φ.IsAtomic} := by
  let : Countable (L[[ℕ]].Term (Empty ⊕ Fin n)) := countable_term_withConstants n
  have hrel : Countable (Σ k, L[[ℕ]].Relations k) := by
    refine Function.Injective.countable
      (f := fun s : Σ k, L[[ℕ]].Relations k =>
        (⟨s.1, match s.2 with | .inl r => r | .inr e => Empty.elim e⟩ : Σ k, L.Relations k)) ?_
    rintro ⟨k, r₁ | e₁⟩ ⟨k', r₂ | e₂⟩ h
    · simp only [Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      cases h
      rfl
    · exact Empty.elim e₂
    · exact Empty.elim e₁
    · exact Empty.elim e₁
  let f : {φ : L[[ℕ]].BoundedFormulaω Empty n // φ.IsAtomic} →
      (L[[ℕ]].Term (Empty ⊕ Fin n) × L[[ℕ]].Term (Empty ⊕ Fin n)) ⊕
        (Σ k, L[[ℕ]].Relations k × (Fin k → L[[ℕ]].Term (Empty ⊕ Fin n))) := fun ⟨φ, hφ⟩ =>
    match φ with
    | .equal t₁ t₂ => .inl (t₁, t₂)
    | .rel R ts => .inr ⟨_, R, ts⟩
    | .falsum => False.elim (by cases hφ)
    | .imp _ _ => False.elim (by cases hφ)
    | .all _ => False.elim (by cases hφ)
    | .iSup _ => False.elim (by cases hφ)
    | .iInf _ => False.elim (by cases hφ)
  have hf : Function.Injective f := by
    rintro ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ heq
    cases φ₁ with
    | equal t₁ t₂ =>
      cases φ₂ with
      | equal t₁' t₂' =>
        simp only [f, Sum.inl.injEq, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        rfl
      | rel _ _ => simp [f] at heq
      | _ => cases h₂
    | rel R₁ ts₁ =>
      cases φ₂ with
      | equal _ _ => simp [f] at heq
      | rel R₂ ts₂ =>
        simp only [f, Sum.inr.injEq, Sigma.mk.injEq] at heq
        obtain ⟨rfl, h⟩ := heq
        cases h
        rfl
      | _ => cases h₂
    | _ => cases h₁
  let : Countable (Σ k, L[[ℕ]].Relations k) := hrel
  have : Countable (Σ k, L[[ℕ]].Relations k × (Fin k → L[[ℕ]].Term (Empty ⊕ Fin n))) := by
    let e : (Σ k, L[[ℕ]].Relations k × (Fin k → L[[ℕ]].Term (Empty ⊕ Fin n))) ≃
        Σ s : Σ k, L[[ℕ]].Relations k, Fin s.1 → L[[ℕ]].Term (Empty ⊕ Fin n) :=
      { toFun := fun ⟨k, R, ts⟩ => ⟨⟨k, R⟩, ts⟩
        invFun := fun ⟨⟨k, R⟩, ts⟩ => ⟨k, R, ts⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    exact e.countable_iff.2 inferInstance
  exact hf.countable

/-! ### Two-set existential inseparability -/

/-- Set of Henkin constants occurring in any sentence of `T`. -/
def theorySupport {L : Language.{u, v}} (T : L[[ℕ]].Theoryω) : Set ℕ :=
  ⋃ χ ∈ T, χ.constantSupport

private theorem subset_theorySupport {L : Language.{u, v}} {T : L[[ℕ]].Theoryω}
    {χ : L[[ℕ]].Sentenceω} (hχ : χ ∈ T) : χ.constantSupport ⊆ theorySupport T :=
  Set.subset_biUnion_of_mem hχ

private theorem notMem_of_notMem_theorySupport {L : Language.{u, v}} {T : L[[ℕ]].Theoryω}
    {c : ℕ} (hc : c ∉ theorySupport T) : ∀ χ ∈ T, c ∉ χ.constantSupport :=
  fun _ hχ h => hc (subset_theorySupport hχ h)

/-- Existential inseparability invariant: no existential sentence with constant support inside `C`
is entailed by `Γ` while its negation is entailed by `Δ`. -/
def NoExSep {L : Language.{u, v}} (C : Finset ℕ) (Γ Δ : L[[ℕ]].Theoryω) : Prop :=
  ¬ ∃ θ : L[[ℕ]].Sentenceω, θ.IsExistential ∧ θ.constantSupport ⊆ (C : Set ℕ) ∧
    Γ.Entails θ ∧ Δ.Entails θ.not

private theorem noExSep_insert_fresh_const {L : Language.{u, v}} {C : Finset ℕ}
    {Γ Δ : L[[ℕ]].Theoryω} (h : NoExSep C Γ Δ) {c : ℕ} (hcΔ : c ∉ theorySupport Δ) :
    NoExSep (insert c C) Γ Δ := by
  rintro ⟨θ, hex, hsupp, hΓ, hΔ⟩
  obtain ⟨hΓ', hΔ'⟩ := Theoryω.entails_ex_abstractConst_separator
    (notMem_of_notMem_theorySupport hcΔ) hΓ hΔ
  refine h ⟨(abstractConst c θ).ex, by simpa using hex, ?_, hΓ', hΔ'⟩
  rw [constantSupport_ex, constantSupport_abstractConst]
  intro d ⟨hd, hdc⟩
  have hmem := hsupp hd
  rw [Finset.coe_insert, Set.mem_insert_iff] at hmem
  exact hmem.resolve_left hdc

private theorem noExSep_insert_left_of_entails {L : Language.{u, v}} {C : Finset ℕ}
    {Γ Δ : L[[ℕ]].Theoryω} (h : NoExSep C Γ Δ) {χ : L[[ℕ]].Sentenceω} (hent : Γ.Entails χ) :
    NoExSep C (insert χ Γ) Δ :=
  fun ⟨θ, hex, hsupp, hΓ, hΔ⟩ => h ⟨θ, hex, hsupp, hent.cut hΓ, hΔ⟩

private theorem noExSep_insert_right_of_entails {L : Language.{u, v}} {C : Finset ℕ}
    {Γ Δ : L[[ℕ]].Theoryω} (h : NoExSep C Γ Δ) {χ : L[[ℕ]].Sentenceω} (hent : Δ.Entails χ) :
    NoExSep C Γ (insert χ Δ) :=
  fun ⟨θ, hex, hsupp, hΓ, hΔ⟩ => h ⟨θ, hex, hsupp, hΓ, hent.cut hΔ⟩

/-- Left disjunction/negated-conjunction step preserves `NoExSep` on some branch. -/
theorem noExSep_exists_insert_left {L : Language.{u, v}} {C : Finset ℕ}
    {Γ Δ : L[[ℕ]].Theoryω} (h : NoExSep C Γ Δ) (ψs : ℕ → L[[ℕ]].Sentenceω)
    (hent : Γ.Entails (.iSup ψs)) : ∃ k, NoExSep C (insert (ψs k) Γ) Δ := by
  classical
  by_contra! hnone
  simp only [NoExSep, not_not] at hnone
  choose θs hex hsupp hΓ hΔ using hnone
  refine h ⟨.iSup θs, (universalSigned_iSup _ _).2 hex,
    by rw [constantSupport_iSup]; exact Set.iUnion_subset hsupp,
    Theoryω.entails_iff.2 fun M _ _ hM => ?_,
    Theoryω.entails_iff.2 fun M _ _ hM => ?_⟩
  · obtain ⟨k, hk⟩ := SentenceInf.realize_iSup.1 (Theoryω.entails_iff.1 hent M hM)
    exact SentenceInf.realize_iSup.2
      ⟨k, Theoryω.entails_iff.1 (hΓ k) M (Theoryω.model_insert_iff.2 ⟨hk, hM⟩)⟩
  · rw [SentenceInf.realize_not, SentenceInf.realize_iSup]
    exact fun ⟨k, hk⟩ => SentenceInf.realize_not.1 (Theoryω.entails_iff.1 (hΔ k) M hM) hk

/-- Right disjunction/negated-conjunction step preserves `NoExSep` on some branch. -/
theorem noExSep_exists_insert_right {L : Language.{u, v}} {C : Finset ℕ}
    {Γ Δ : L[[ℕ]].Theoryω} (h : NoExSep C Γ Δ) (ψs : ℕ → L[[ℕ]].Sentenceω)
    (hent : Δ.Entails (.iSup ψs)) : ∃ k, NoExSep C Γ (insert (ψs k) Δ) := by
  classical
  by_contra! hnone
  simp only [NoExSep, not_not] at hnone
  choose θs hex hsupp hΓ hΔ using hnone
  refine h ⟨.iInf θs, (universalSigned_iInf _ _).2 hex,
    by rw [constantSupport_iInf]; exact Set.iUnion_subset hsupp,
    Theoryω.entails_iff.2 fun M _ _ hM => SentenceInf.realize_iInf.2 fun k =>
      Theoryω.entails_iff.1 (hΓ k) M hM,
    Theoryω.entails_iff.2 fun M _ _ hM => ?_⟩
  obtain ⟨k, hk⟩ := SentenceInf.realize_iSup.1 (Theoryω.entails_iff.1 hent M hM)
  rw [SentenceInf.realize_not, SentenceInf.realize_iInf]
  exact fun hall => SentenceInf.realize_not.1
    (Theoryω.entails_iff.1 (hΔ k) M (Theoryω.model_insert_iff.2 ⟨hk, hM⟩)) (hall k)

private theorem noExSep_imp_left {L : Language.{u, v}} {C : Finset ℕ} {Γ Δ : L[[ℕ]].Theoryω}
    (h : NoExSep C Γ Δ) {φ ψ : L[[ℕ]].Sentenceω} (himp : φ.imp ψ ∈ Γ) :
    NoExSep C (insert φ.not Γ) Δ ∨ NoExSep C (insert ψ Γ) Δ := by
  by_contra! hboth
  simp only [NoExSep, not_not] at hboth
  obtain ⟨⟨θ₁, hex₁, hs₁, hΓ₁, hΔ₁⟩, ⟨θ₂, hex₂, hs₂, hΓ₂, hΔ₂⟩⟩ := hboth
  refine h ⟨θ₁ ⊔ θ₂, by simp [hex₁, hex₂], by simp [hs₁, hs₂],
    Theoryω.entails_iff.2 fun M _ _ hM => SentenceInf.realize_sup.2 ?_,
    Theoryω.entails_iff.2 fun M _ _ hM => ?_⟩
  · exact (hM.realize_of_imp_mem himp).imp
      (fun hn => Theoryω.entails_iff.1 hΓ₁ M (Theoryω.model_insert_iff.2 ⟨hn, hM⟩))
      (fun hψ => Theoryω.entails_iff.1 hΓ₂ M (Theoryω.model_insert_iff.2 ⟨hψ, hM⟩))
  · rw [SentenceInf.realize_not, SentenceInf.realize_sup, not_or]
    exact ⟨SentenceInf.realize_not.1 (Theoryω.entails_iff.1 hΔ₁ M hM),
      SentenceInf.realize_not.1 (Theoryω.entails_iff.1 hΔ₂ M hM)⟩

private theorem noExSep_imp_right {L : Language.{u, v}} {C : Finset ℕ} {Γ Δ : L[[ℕ]].Theoryω}
    (h : NoExSep C Γ Δ) {φ ψ : L[[ℕ]].Sentenceω} (himp : φ.imp ψ ∈ Δ) :
    NoExSep C Γ (insert φ.not Δ) ∨ NoExSep C Γ (insert ψ Δ) := by
  by_contra! hboth
  simp only [NoExSep, not_not] at hboth
  obtain ⟨⟨θ₁, hex₁, hs₁, hΓ₁, hΔ₁⟩, ⟨θ₂, hex₂, hs₂, hΓ₂, hΔ₂⟩⟩ := hboth
  refine h ⟨θ₁ ⊓ θ₂, by simp [hex₁, hex₂], by simp [hs₁, hs₂],
    Theoryω.entails_iff.2 fun M _ _ hM => SentenceInf.realize_inf.2
      ⟨Theoryω.entails_iff.1 hΓ₁ M hM, Theoryω.entails_iff.1 hΓ₂ M hM⟩,
    Theoryω.entails_iff.2 fun M _ _ hM => ?_⟩
  rw [SentenceInf.realize_not, SentenceInf.realize_inf]
  rintro ⟨h₁, h₂⟩
  rcases hM.realize_of_imp_mem himp with hn | hψ
  · exact SentenceInf.realize_not.1
      (Theoryω.entails_iff.1 hΔ₁ M (Theoryω.model_insert_iff.2 ⟨hn, hM⟩)) h₁
  · exact SentenceInf.realize_not.1
      (Theoryω.entails_iff.1 hΔ₂ M (Theoryω.model_insert_iff.2 ⟨hψ, hM⟩)) h₂

private theorem noExSep_not_all_left {L : Language.{u, v}} {C : Finset ℕ} {Γ Δ : L[[ℕ]].Theoryω}
    (h : NoExSep C Γ Δ) {φ : L[[ℕ]].BoundedFormulaω Empty 1} (hn : φ.all.not ∈ Γ)
    {c : ℕ} (hcΓ : c ∉ theorySupport Γ) (hcΔ : c ∉ theorySupport Δ) :
    NoExSep (insert c C) (insert (φ.inst (L.con c).term).not Γ) Δ := by
  classical
  have hcφ : c ∉ φ.constantSupport := fun hc => hcΓ (subset_theorySupport hn (by simpa using hc))
  rintro ⟨θ, hex, hs, hΓθ, hΔθ⟩
  obtain ⟨_, hΔ'⟩ := Theoryω.entails_ex_abstractConst_separator
    (notMem_of_notMem_theorySupport hcΔ) hΓθ hΔθ
  have hΓex : (insert (φ.inst (L.con c).term).not Γ).Entails (abstractConst c θ).ex := by
    refine Theoryω.entails_iff.2 fun M iM _ hM => ?_
    let S : L.Structure M := (L.lhomWithConstants ℕ).reduct M
    let e : ℕ → M := fun d => (L.con d : M)
    have hS : iM = @withConstantsStructure L M S ℕ (constantsOn.structure e) :=
      (withConstantsStructure_reduct_eq (L := L) (γ := ℕ) M).symm
    have hθ := (Theoryω.entails_iff.1 hΓθ) M hM
    simp only [SentenceInf.realize_def, FormulaInf.realize_def] at hθ
    rw [hS] at hθ ⊢
    simp only [SentenceInf.realize_def, FormulaInf.realize_def, realize_ex]
    refine ⟨e c, (realize_abstractConst e c θ Empty.elim default (e c)).2 ?_⟩
    rw [Function.update_eq_self]
    exact hθ
  refine h ⟨(abstractConst c θ).ex, by simpa using hex, ?_, ?_, hΔ'⟩
  · rw [constantSupport_ex, constantSupport_abstractConst]
    intro d ⟨hd, hdc⟩
    have hmem := hs hd
    rw [Finset.coe_insert, Set.mem_insert_iff] at hmem
    exact hmem.resolve_left hdc
  · refine Theoryω.Entails.of_insert_inst (φ := φ.not) (notMem_of_notMem_theorySupport hcΓ)
      (by simpa using hcφ) (by simp) (Theoryω.entails_of_mem hn).ex_not_of_not_all ?_
    rwa [inst_def, substBounds_not, ← inst_def]

private theorem noExSep_not_all_right {L : Language.{u, v}} {C : Finset ℕ} {Γ Δ : L[[ℕ]].Theoryω}
    (h : NoExSep C Γ Δ) {φ : L[[ℕ]].BoundedFormulaω Empty 1} (hn : φ.all.not ∈ Δ)
    {c : ℕ} (hcC : c ∉ C) (hcΔ : c ∉ theorySupport Δ) :
    NoExSep C Γ (insert (φ.inst (L.con c).term).not Δ) := by
  have hcφ : c ∉ φ.constantSupport := fun hc => hcΔ (subset_theorySupport hn (by simpa using hc))
  rintro ⟨θ, hex, hs, hΓθ, hΔθ⟩
  refine h ⟨θ, hex, hs, hΓθ, ?_⟩
  refine Theoryω.Entails.of_insert_inst (φ := φ.not) (notMem_of_notMem_theorySupport hcΔ)
    (by simpa using hcφ) (fun hc => hcC (Finset.mem_coe.1 (hs (by simpa using hc))))
    (Theoryω.entails_of_mem hn).ex_not_of_not_all ?_
  rwa [inst_def, substBounds_not, ← inst_def]

private theorem noExSep_decide_atom {L : Language.{u, v}} {C : Finset ℕ} {Γ Δ : L[[ℕ]].Theoryω}
    (h : NoExSep C Γ Δ) {α : L[[ℕ]].Sentenceω} (hα : α.IsAtomic)
    (hsupp : α.constantSupport ⊆ (C : Set ℕ)) :
    NoExSep C (insert α Γ) (insert α Δ) ∨ NoExSep C (insert α.not Γ) (insert α.not Δ) := by
  by_contra! hboth
  simp only [NoExSep, not_not] at hboth
  obtain ⟨⟨θ₁, hex₁, hs₁, hΓ₁, hΔ₁⟩, ⟨θ₂, hex₂, hs₂, hΓ₂, hΔ₂⟩⟩ := hboth
  refine h ⟨(α ⊓ θ₁) ⊔ (α.not ⊓ θ₂),
    by simp [hex₁, hex₂, hα.universalSigned],
    by simp [hsupp, hs₁, hs₂],
    Theoryω.entails_iff.2 fun M _ _ hM => ?_,
    Theoryω.entails_iff.2 fun M _ _ hM => ?_⟩
  · rw [SentenceInf.realize_sup, SentenceInf.realize_inf, SentenceInf.realize_inf]
    by_cases hαM : SentenceInf.Realize α M
    · exact .inl ⟨hαM, Theoryω.entails_iff.1 hΓ₁ M (Theoryω.model_insert_iff.2 ⟨hαM, hM⟩)⟩
    · have hn : SentenceInf.Realize α.not M := SentenceInf.realize_not.2 hαM
      exact .inr ⟨hn, Theoryω.entails_iff.1 hΓ₂ M (Theoryω.model_insert_iff.2 ⟨hn, hM⟩)⟩
  · rw [SentenceInf.realize_not, SentenceInf.realize_sup, SentenceInf.realize_inf,
      SentenceInf.realize_inf]
    rintro (⟨hαM, hθ₁⟩ | ⟨hn, hθ₂⟩)
    · exact SentenceInf.realize_not.1
        (Theoryω.entails_iff.1 hΔ₁ M (Theoryω.model_insert_iff.2 ⟨hαM, hM⟩)) hθ₁
    · exact SentenceInf.realize_not.1
        (Theoryω.entails_iff.1 hΔ₂ M (Theoryω.model_insert_iff.2 ⟨hn, hM⟩)) hθ₂

/-- A `NoExSep` pair has a consistent left theory. -/
theorem not_mem_of_noExSep_left {L : Language.{u, v}} {C : Finset ℕ}
    {Γ Δ : L[[ℕ]].Theoryω} (h : NoExSep C Γ Δ) :
    (⊥ : L[[ℕ]].Sentenceω) ∉ Γ ∧ ∀ φ ∈ Γ, φ.not ∉ Γ := by
  refine ⟨fun hbot => ?_, fun φ hφ hnφ => ?_⟩
  · refine h ⟨⊥, universalSigned_bot _, by simp, Theoryω.entails_of_mem hbot,
      Theoryω.entails_iff.2 fun _ _ _ _ => by simp [SentenceInf.realize_not]⟩
  · refine h ⟨⊥, universalSigned_bot _, by simp,
      Theoryω.entails_iff.2 fun M _ _ hM =>
        (SentenceInf.realize_not.1 (hM.realize_of_mem hnφ) (hM.realize_of_mem hφ)).elim,
      Theoryω.entails_iff.2 fun _ _ _ _ => by simp [SentenceInf.realize_not]⟩

/-- A `NoExSep` pair has a consistent right theory. -/
theorem not_mem_of_noExSep_right {L : Language.{u, v}} {C : Finset ℕ}
    {Γ Δ : L[[ℕ]].Theoryω} (h : NoExSep C Γ Δ) :
    (⊥ : L[[ℕ]].Sentenceω) ∉ Δ ∧ ∀ φ ∈ Δ, φ.not ∉ Δ := by
  refine ⟨fun hbot => ?_, fun φ hφ hnφ => ?_⟩
  · refine h ⟨⊤, universalSigned_top _, by simp,
      Theoryω.entails_iff.2 fun _ _ _ _ => by simp [SentenceInf.realize_def],
      Theoryω.entails_iff.2 fun M _ _ hM =>
        (SentenceInf.realize_bot.1 (hM.realize_of_mem hbot)).elim⟩
  · refine h ⟨⊤, universalSigned_top _, by simp,
      Theoryω.entails_iff.2 fun _ _ _ _ => by simp [SentenceInf.realize_def],
      Theoryω.entails_iff.2 fun M _ _ hM =>
        (SentenceInf.realize_not.1 (hM.realize_of_mem hnφ) (hM.realize_of_mem hφ)).elim⟩

/-! ### Henkin chain state, requests, and transitions -/

/-- State of the two-set Henkin chain. -/
structure ChainState (L : Language.{u, v}) where
  /-- Finite set of active constants for the left structure. -/
  consts : Finset ℕ
  /-- Left theory list. -/
  leftList : List L[[ℕ]].Sentenceω
  /-- Right theory list. -/
  rightList : List L[[ℕ]].Sentenceω

/-- The set of sentences in `s.leftList`. -/
def ChainState.leftSet {L : Language.{u, v}} (s : ChainState L) : L[[ℕ]].Theoryω :=
  {φ | φ ∈ s.leftList}

/-- Membership in `s.leftSet` reduces to membership in `s.leftList`. -/
@[simp]
theorem ChainState.mem_leftSet {L : Language.{u, v}} (s : ChainState L) (φ : L[[ℕ]].Sentenceω) :
    φ ∈ s.leftSet ↔ φ ∈ s.leftList := Iff.rfl

/-- Unfolding lemma for `ChainState.leftSet`. -/
theorem ChainState.leftSet_def {L : Language.{u, v}} (s : ChainState L) :
    s.leftSet = {φ | φ ∈ s.leftList} := rfl

/-- The set of sentences in `s.rightList`. -/
def ChainState.rightSet {L : Language.{u, v}} (s : ChainState L) : L[[ℕ]].Theoryω :=
  {φ | φ ∈ s.rightList}

/-- Membership in `s.rightSet` reduces to membership in `s.rightList`. -/
@[simp]
theorem ChainState.mem_rightSet {L : Language.{u, v}} (s : ChainState L) (φ : L[[ℕ]].Sentenceω) :
    φ ∈ s.rightSet ↔ φ ∈ s.rightList := Iff.rfl

/-- Unfolding lemma for `ChainState.rightSet`. -/
theorem ChainState.rightSet_def {L : Language.{u, v}} (s : ChainState L) :
    s.rightSet = {φ | φ ∈ s.rightList} := rfl

/-- Invariant maintained at every step of the two-set Henkin chain. -/
structure ValidState {L : Language.{u, v}} (s : ChainState L) : Prop where
  /-- Every sentence on the left uses only constants from `s.consts`. -/
  left_supp : ∀ φ ∈ s.leftList, φ.constantSupport ⊆ (s.consts : Set ℕ)
  /-- Every sentence on the right has finite constant support. -/
  right_supp_fin : ∀ φ ∈ s.rightList, φ.constantSupport.Finite
  /-- The pair is existentially inseparable over `s.consts`. -/
  no_sep : NoExSep s.consts s.leftSet s.rightSet

/-- A valid state always admits a fresh constant outside `s.consts` and `s.rightList`. -/
theorem ValidState.exists_fresh {L : Language.{u, v}} {s : ChainState L}
    (hs : ValidState s) : ∃ c : ℕ, c ∉ s.consts ∧ c ∉ theorySupport s.rightSet := by
  have hfin : ((s.consts : Set ℕ) ∪ theorySupport s.rightSet).Finite := by
    refine s.consts.finite_toSet.union ?_
    exact s.rightList.finite_toSet.biUnion fun φ hφ => hs.right_supp_fin φ hφ
  obtain ⟨c, hc⟩ := hfin.infinite_compl.nonempty
  exact ⟨c, fun h => hc (.inl h), fun h => hc (.inr h)⟩

/-- Requests processed along the two-set Henkin chain. -/
inductive ChainRequest (L : Language.{u, v}) : Type (max u v)
  | impLeft (i : ℕ)
  | notImpLeft (i : ℕ)
  | iInfLeft (i k : ℕ)
  | notIInfLeft (i : ℕ)
  | iSupLeft (i : ℕ)
  | notISupLeft (i k : ℕ)
  | allLeft (i c : ℕ)
  | notAllLeft (i : ℕ)
  | eqReflLeft (c : ℕ)
  | eqSubstLeft (i j : ℕ) (φ : {φ : L[[ℕ]].BoundedFormulaω Empty 1 // φ.IsAtomic})
  | impRight (i : ℕ)
  | notImpRight (i : ℕ)
  | iInfRight (i k : ℕ)
  | notIInfRight (i : ℕ)
  | iSupRight (i : ℕ)
  | notISupRight (i k : ℕ)
  | allRight (i c : ℕ)
  | notAllRight (i : ℕ)
  | eqReflRight (c : ℕ)
  | eqSubstRight (i j : ℕ) (φ : {φ : L[[ℕ]].BoundedFormulaω Empty 1 // φ.IsAtomic})
  | decideAtom (α : {α : L[[ℕ]].Sentenceω // α.IsAtomic})
  | addFresh

/-- Over a countable relational language, `ChainRequest L` is countable. -/
theorem countable_chainRequest {L : Language.{u, v}} [L.IsRelational]
    [Countable (Σ k, L.Relations k)] : Countable (ChainRequest L) := by
  have := countable_isAtomic_withConstants (L := L) 1
  have := countable_isAtomic_withConstants (L := L) 0
  let Atom1 := {φ : L[[ℕ]].BoundedFormulaω Empty 1 // φ.IsAtomic}
  let Atom0 := {α : L[[ℕ]].Sentenceω // α.IsAtomic}
  let Code := Fin 22 × ℕ × ℕ × Option (Atom1 ⊕ Atom0)
  let f : ChainRequest L → Code := fun r => match r with
    | .impLeft i => (0, i, 0, none)
    | .notImpLeft i => (1, i, 0, none)
    | .iInfLeft i k => (2, i, k, none)
    | .notIInfLeft i => (3, i, 0, none)
    | .iSupLeft i => (4, i, 0, none)
    | .notISupLeft i k => (5, i, k, none)
    | .allLeft i c => (6, i, c, none)
    | .notAllLeft i => (7, i, 0, none)
    | .eqReflLeft c => (8, c, 0, none)
    | .eqSubstLeft i j φ => (9, i, j, some (.inl φ))
    | .impRight i => (10, i, 0, none)
    | .notImpRight i => (11, i, 0, none)
    | .iInfRight i k => (12, i, k, none)
    | .notIInfRight i => (13, i, 0, none)
    | .iSupRight i => (14, i, 0, none)
    | .notISupRight i k => (15, i, k, none)
    | .allRight i c => (16, i, c, none)
    | .notAllRight i => (17, i, 0, none)
    | .eqReflRight c => (18, c, 0, none)
    | .eqSubstRight i j φ => (19, i, j, some (.inl φ))
    | .decideAtom α => (20, 0, 0, some (.inr α))
    | .addFresh => (21, 0, 0, none)
  let g : Code → Option (ChainRequest L) := fun c => match c.1, c.2.1, c.2.2.1, c.2.2.2 with
    | 0, i, _, _ => some (.impLeft i)
    | 1, i, _, _ => some (.notImpLeft i)
    | 2, i, k, _ => some (.iInfLeft i k)
    | 3, i, _, _ => some (.notIInfLeft i)
    | 4, i, _, _ => some (.iSupLeft i)
    | 5, i, k, _ => some (.notISupLeft i k)
    | 6, i, c, _ => some (.allLeft i c)
    | 7, i, _, _ => some (.notAllLeft i)
    | 8, c, _, _ => some (.eqReflLeft c)
    | 9, i, j, some (.inl φ) => some (.eqSubstLeft i j φ)
    | 10, i, _, _ => some (.impRight i)
    | 11, i, _, _ => some (.notImpRight i)
    | 12, i, k, _ => some (.iInfRight i k)
    | 13, i, _, _ => some (.notIInfRight i)
    | 14, i, _, _ => some (.iSupRight i)
    | 15, i, k, _ => some (.notISupRight i k)
    | 16, i, c, _ => some (.allRight i c)
    | 17, i, _, _ => some (.notAllRight i)
    | 18, c, _, _ => some (.eqReflRight c)
    | 19, i, j, some (.inl φ) => some (.eqSubstRight i j φ)
    | 20, _, _, some (.inr α) => some (.decideAtom α)
    | 21, _, _, _ => some .addFresh
    | _, _, _, _ => none
  have hg : ∀ r, g (f r) = some r := fun r => by cases r <;> rfl
  have hf : Function.Injective f := fun a b h => by
    have := congrArg g h
    rw [hg a, hg b] at this
    exact Option.some.inj this
  exact hf.countable

/-- Helper matching an equality atom and an instance of `φ` for `eq_subst`. -/
noncomputable def matchEqSubst {L : Language.{u, v}} (ψ₁ ψ₂ : L[[ℕ]].Sentenceω)
    (φ : L[[ℕ]].BoundedFormulaω Empty 1) : Option L[[ℕ]].Sentenceω := by
  classical
  exact match ψ₁ with
    | .equal t t' => if ψ₂ = φ.inst t then some (φ.inst t') else none
    | _ => none

/-- `matchEqSubst` succeeds on `equal t t'` and `φ.inst t`, returning `φ.inst t'`. -/
@[simp]
theorem matchEqSubst_equal_inst {L : Language.{u, v}}
    (t t' : L[[ℕ]].Term (Empty ⊕ Fin 0)) (φ : L[[ℕ]].BoundedFormulaω Empty 1) :
    matchEqSubst (equal t t') (φ.inst t) φ = some (φ.inst t') := by
  classical
  simp [matchEqSubst]

/-- Single transition step of the two-set Henkin chain. -/
noncomputable def stepState {L : Language.{u, v}} (s : ChainState L)
    (r : ChainRequest L) : ChainState L := by
  classical
  exact match r with
  | .impLeft i =>
    match s.leftList[i]? with
    | some (.imp φ ψ) =>
      if NoExSep s.consts (insert φ.not s.leftSet) s.rightSet then
        ⟨s.consts, s.leftList ++ [φ.not], s.rightList⟩
      else
        ⟨s.consts, s.leftList ++ [ψ], s.rightList⟩
    | _ => s
  | .notImpLeft i =>
    match s.leftList[i]? with
    | some (.imp (.imp φ ψ) .falsum) =>
      ⟨s.consts, s.leftList ++ [φ, ψ.not], s.rightList⟩
    | _ => s
  | .iInfLeft i k =>
    match s.leftList[i]? with
    | some (.iInf φs) => ⟨s.consts, s.leftList ++ [φs k], s.rightList⟩
    | _ => s
  | .notIInfLeft i =>
    match s.leftList[i]? with
    | some (.imp (.iInf φs) .falsum) =>
      if h : ∃ k, NoExSep s.consts (insert (φs k).not s.leftSet) s.rightSet then
        ⟨s.consts, s.leftList ++ [(φs h.choose).not], s.rightList⟩
      else s
    | _ => s
  | .iSupLeft i =>
    match s.leftList[i]? with
    | some (.iSup φs) =>
      if h : ∃ k, NoExSep s.consts (insert (φs k) s.leftSet) s.rightSet then
        ⟨s.consts, s.leftList ++ [φs h.choose], s.rightList⟩
      else s
    | _ => s
  | .notISupLeft i k =>
    match s.leftList[i]? with
    | some (.imp (.iSup φs) .falsum) => ⟨s.consts, s.leftList ++ [(φs k).not], s.rightList⟩
    | _ => s
  | .allLeft i c =>
    if c ∈ s.consts then
      match s.leftList[i]? with
      | some (.all φ) => ⟨s.consts, s.leftList ++ [φ.inst (L.con c).term], s.rightList⟩
      | _ => s
    else s
  | .notAllLeft i =>
    match s.leftList[i]? with
    | some (.imp (.all φ) .falsum) =>
      if h : ∃ c : ℕ, c ∉ s.consts ∧ c ∉ theorySupport s.rightSet then
        ⟨insert h.choose s.consts, s.leftList ++ [(φ.inst (L.con h.choose).term).not], s.rightList⟩
      else s
    | _ => s
  | .eqReflLeft c =>
    if c ∈ s.consts then
      ⟨s.consts, s.leftList ++ [equal (L.con c).term (L.con c).term], s.rightList⟩
    else s
  | .eqSubstLeft i j ⟨φ, _⟩ =>
    match s.leftList[i]?, s.leftList[j]? with
    | some ψ₁, some ψ₂ =>
      match matchEqSubst ψ₁ ψ₂ φ with
      | some χ => ⟨s.consts, s.leftList ++ [χ], s.rightList⟩
      | none => s
    | _, _ => s
  | .impRight i =>
    match s.rightList[i]? with
    | some (.imp φ ψ) =>
      if NoExSep s.consts s.leftSet (insert φ.not s.rightSet) then
        ⟨s.consts, s.leftList, s.rightList ++ [φ.not]⟩
      else
        ⟨s.consts, s.leftList, s.rightList ++ [ψ]⟩
    | _ => s
  | .notImpRight i =>
    match s.rightList[i]? with
    | some (.imp (.imp φ ψ) .falsum) =>
      ⟨s.consts, s.leftList, s.rightList ++ [φ, ψ.not]⟩
    | _ => s
  | .iInfRight i k =>
    match s.rightList[i]? with
    | some (.iInf φs) => ⟨s.consts, s.leftList, s.rightList ++ [φs k]⟩
    | _ => s
  | .notIInfRight i =>
    match s.rightList[i]? with
    | some (.imp (.iInf φs) .falsum) =>
      if h : ∃ k, NoExSep s.consts s.leftSet (insert (φs k).not s.rightSet) then
        ⟨s.consts, s.leftList, s.rightList ++ [(φs h.choose).not]⟩
      else s
    | _ => s
  | .iSupRight i =>
    match s.rightList[i]? with
    | some (.iSup φs) =>
      if h : ∃ k, NoExSep s.consts s.leftSet (insert (φs k) s.rightSet) then
        ⟨s.consts, s.leftList, s.rightList ++ [φs h.choose]⟩
      else s
    | _ => s
  | .notISupRight i k =>
    match s.rightList[i]? with
    | some (.imp (.iSup φs) .falsum) => ⟨s.consts, s.leftList, s.rightList ++ [(φs k).not]⟩
    | _ => s
  | .allRight i c =>
    match s.rightList[i]? with
    | some (.all φ) => ⟨s.consts, s.leftList, s.rightList ++ [φ.inst (L.con c).term]⟩
    | _ => s
  | .notAllRight i =>
    match s.rightList[i]? with
    | some (.imp (.all φ) .falsum) =>
      if h : ∃ c : ℕ, c ∉ s.consts ∧ c ∉ theorySupport s.rightSet then
        ⟨s.consts, s.leftList, s.rightList ++ [(φ.inst (L.con h.choose).term).not]⟩
      else s
    | _ => s
  | .eqReflRight c =>
    ⟨s.consts, s.leftList, s.rightList ++ [equal (L.con c).term (L.con c).term]⟩
  | .eqSubstRight i j ⟨φ, _⟩ =>
    match s.rightList[i]?, s.rightList[j]? with
    | some ψ₁, some ψ₂ =>
      match matchEqSubst ψ₁ ψ₂ φ with
      | some χ => ⟨s.consts, s.leftList, s.rightList ++ [χ]⟩
      | none => s
    | _, _ => s
  | .decideAtom ⟨α, _⟩ =>
    if α.constantSupport ⊆ (s.consts : Set ℕ) then
      if NoExSep s.consts (insert α s.leftSet) (insert α s.rightSet) then
        ⟨s.consts, s.leftList ++ [α], s.rightList ++ [α]⟩
      else
        ⟨s.consts, s.leftList ++ [α.not], s.rightList ++ [α.not]⟩
    else s
  | .addFresh =>
    if h : ∃ c : ℕ, c ∉ s.consts ∧ c ∉ theorySupport s.rightSet then
      ⟨insert h.choose s.consts, s.leftList, s.rightList⟩
    else s

/-- `stepState` on `.impLeft` when the existential-inseparability guard holds. -/
theorem stepState_impLeft_pos {L : Language.{u, v}} {s : ChainState L} {i : ℕ}
    {φ ψ : L[[ℕ]].Sentenceω} (hget : s.leftList[i]? = some (φ.imp ψ))
    (hsep : NoExSep s.consts (insert φ.not s.leftSet) s.rightSet) :
    stepState s (.impLeft i) = ⟨s.consts, s.leftList ++ [φ.not], s.rightList⟩ := by
  classical
  simp [stepState, hget, ite_eq_left hsep]

/-- `stepState` on `.impLeft` when the existential-inseparability guard fails. -/
theorem stepState_impLeft_neg {L : Language.{u, v}} {s : ChainState L} {i : ℕ}
    {φ ψ : L[[ℕ]].Sentenceω} (hget : s.leftList[i]? = some (φ.imp ψ))
    (hsep : ¬ NoExSep s.consts (insert φ.not s.leftSet) s.rightSet) :
    stepState s (.impLeft i) = ⟨s.consts, s.leftList ++ [ψ], s.rightList⟩ := by
  classical
  simp [stepState, hget, ite_eq_right hsep]

/-- `stepState` on `.notImpLeft`. -/
theorem stepState_notImpLeft {L : Language.{u, v}} {s : ChainState L} {i : ℕ}
    {φ ψ : L[[ℕ]].Sentenceω} (hget : s.leftList[i]? = some (.imp (.imp φ ψ) .falsum)) :
    stepState s (.notImpLeft i) = ⟨s.consts, s.leftList ++ [φ, ψ.not], s.rightList⟩ := by
  classical
  simp [stepState, hget]

/-- `stepState` on `.iInfLeft`. -/
theorem stepState_iInfLeft {L : Language.{u, v}} {s : ChainState L} {i k : ℕ}
    {φs : ℕ → L[[ℕ]].Sentenceω} (hget : s.leftList[i]? = some (.iInf φs)) :
    stepState s (.iInfLeft i k) = ⟨s.consts, s.leftList ++ [φs k], s.rightList⟩ := by
  classical
  simp [stepState, hget]

/-- `stepState` on `.notIInfLeft`. -/
theorem stepState_notIInfLeft {L : Language.{u, v}} {s : ChainState L} {i : ℕ}
    {φs : ℕ → L[[ℕ]].Sentenceω} (hget : s.leftList[i]? = some (.imp (.iInf φs) .falsum))
    (h : ∃ k, NoExSep s.consts (insert (φs k).not s.leftSet) s.rightSet) :
    stepState s (.notIInfLeft i) = ⟨s.consts, s.leftList ++ [(φs h.choose).not], s.rightList⟩ := by
  classical
  simp [stepState, hget, dite_eq_left h]

/-- `stepState` on `.iSupLeft`. -/
theorem stepState_iSupLeft {L : Language.{u, v}} {s : ChainState L} {i : ℕ}
    {φs : ℕ → L[[ℕ]].Sentenceω} (hget : s.leftList[i]? = some (.iSup φs))
    (h : ∃ k, NoExSep s.consts (insert (φs k) s.leftSet) s.rightSet) :
    stepState s (.iSupLeft i) = ⟨s.consts, s.leftList ++ [φs h.choose], s.rightList⟩ := by
  classical
  simp [stepState, hget, dite_eq_left h]

/-- `stepState` on `.notISupLeft`. -/
theorem stepState_notISupLeft {L : Language.{u, v}} {s : ChainState L} {i k : ℕ}
    {φs : ℕ → L[[ℕ]].Sentenceω} (hget : s.leftList[i]? = some (.imp (.iSup φs) .falsum)) :
    stepState s (.notISupLeft i k) = ⟨s.consts, s.leftList ++ [(φs k).not], s.rightList⟩ := by
  classical
  simp [stepState, hget]

/-- `stepState` on `.allLeft`. -/
theorem stepState_allLeft {L : Language.{u, v}} {s : ChainState L} {i c : ℕ}
    {φ : L[[ℕ]].BoundedFormulaω Empty 1} (hc : c ∈ s.consts)
    (hget : s.leftList[i]? = some (.all φ)) :
    stepState s (.allLeft i c) =
      ⟨s.consts, s.leftList ++ [φ.inst (L.con c).term], s.rightList⟩ := by
  classical
  simp [stepState, ite_eq_left hc, hget]

/-- `stepState` on `.notAllLeft`. -/
theorem stepState_notAllLeft {L : Language.{u, v}} {s : ChainState L} {i : ℕ}
    {φ : L[[ℕ]].BoundedFormulaω Empty 1} (hget : s.leftList[i]? = some (.imp (.all φ) .falsum))
    (h : ∃ c : ℕ, c ∉ s.consts ∧ c ∉ theorySupport s.rightSet) :
    stepState s (.notAllLeft i) =
      ⟨insert h.choose s.consts, s.leftList ++ [(φ.inst (L.con h.choose).term).not],
        s.rightList⟩ := by
  classical
  simp [stepState, hget, dite_eq_left h]

/-- `stepState` on `.eqReflLeft`. -/
theorem stepState_eqReflLeft {L : Language.{u, v}} {s : ChainState L} {c : ℕ}
    (hc : c ∈ s.consts) :
    stepState s (.eqReflLeft c) =
      ⟨s.consts, s.leftList ++ [equal (L.con c).term (L.con c).term], s.rightList⟩ := by
  classical
  simp [stepState, ite_eq_left hc]

/-- `stepState` on `.eqSubstLeft`. -/
theorem stepState_eqSubstLeft {L : Language.{u, v}} {s : ChainState L} {i j : ℕ}
    {φ : {φ : L[[ℕ]].BoundedFormulaω Empty 1 // φ.IsAtomic}}
    {t t' : L[[ℕ]].Term (Empty ⊕ Fin 0)}
    (h₁ : s.leftList[i]? = some (equal t t')) (h₂ : s.leftList[j]? = some (φ.1.inst t)) :
    stepState s (.eqSubstLeft i j φ) = ⟨s.consts, s.leftList ++ [φ.1.inst t'], s.rightList⟩ := by
  classical
  simp [stepState, h₁, h₂]

/-- `stepState` on `.impRight` when the existential-inseparability guard holds. -/
theorem stepState_impRight_pos {L : Language.{u, v}} {s : ChainState L} {i : ℕ}
    {φ ψ : L[[ℕ]].Sentenceω} (hget : s.rightList[i]? = some (φ.imp ψ))
    (hsep : NoExSep s.consts s.leftSet (insert φ.not s.rightSet)) :
    stepState s (.impRight i) = ⟨s.consts, s.leftList, s.rightList ++ [φ.not]⟩ := by
  classical
  simp [stepState, hget, ite_eq_left hsep]

/-- `stepState` on `.impRight` when the existential-inseparability guard fails. -/
theorem stepState_impRight_neg {L : Language.{u, v}} {s : ChainState L} {i : ℕ}
    {φ ψ : L[[ℕ]].Sentenceω} (hget : s.rightList[i]? = some (φ.imp ψ))
    (hsep : ¬ NoExSep s.consts s.leftSet (insert φ.not s.rightSet)) :
    stepState s (.impRight i) = ⟨s.consts, s.leftList, s.rightList ++ [ψ]⟩ := by
  classical
  simp [stepState, hget, ite_eq_right hsep]

/-- `stepState` on `.notImpRight`. -/
theorem stepState_notImpRight {L : Language.{u, v}} {s : ChainState L} {i : ℕ}
    {φ ψ : L[[ℕ]].Sentenceω} (hget : s.rightList[i]? = some (.imp (.imp φ ψ) .falsum)) :
    stepState s (.notImpRight i) = ⟨s.consts, s.leftList, s.rightList ++ [φ, ψ.not]⟩ := by
  classical
  simp [stepState, hget]

/-- `stepState` on `.iInfRight`. -/
theorem stepState_iInfRight {L : Language.{u, v}} {s : ChainState L} {i k : ℕ}
    {φs : ℕ → L[[ℕ]].Sentenceω} (hget : s.rightList[i]? = some (.iInf φs)) :
    stepState s (.iInfRight i k) = ⟨s.consts, s.leftList, s.rightList ++ [φs k]⟩ := by
  classical
  simp [stepState, hget]

/-- `stepState` on `.notIInfRight`. -/
theorem stepState_notIInfRight {L : Language.{u, v}} {s : ChainState L} {i : ℕ}
    {φs : ℕ → L[[ℕ]].Sentenceω} (hget : s.rightList[i]? = some (.imp (.iInf φs) .falsum))
    (h : ∃ k, NoExSep s.consts s.leftSet (insert (φs k).not s.rightSet)) :
    stepState s (.notIInfRight i) =
      ⟨s.consts, s.leftList, s.rightList ++ [(φs h.choose).not]⟩ := by
  classical
  simp [stepState, hget, dite_eq_left h]

/-- `stepState` on `.iSupRight`. -/
theorem stepState_iSupRight {L : Language.{u, v}} {s : ChainState L} {i : ℕ}
    {φs : ℕ → L[[ℕ]].Sentenceω} (hget : s.rightList[i]? = some (.iSup φs))
    (h : ∃ k, NoExSep s.consts s.leftSet (insert (φs k) s.rightSet)) :
    stepState s (.iSupRight i) = ⟨s.consts, s.leftList, s.rightList ++ [φs h.choose]⟩ := by
  classical
  simp [stepState, hget, dite_eq_left h]

/-- `stepState` on `.notISupRight`. -/
theorem stepState_notISupRight {L : Language.{u, v}} {s : ChainState L} {i k : ℕ}
    {φs : ℕ → L[[ℕ]].Sentenceω} (hget : s.rightList[i]? = some (.imp (.iSup φs) .falsum)) :
    stepState s (.notISupRight i k) = ⟨s.consts, s.leftList, s.rightList ++ [(φs k).not]⟩ := by
  classical
  simp [stepState, hget]

/-- `stepState` on `.allRight`. -/
theorem stepState_allRight {L : Language.{u, v}} {s : ChainState L} {i c : ℕ}
    {φ : L[[ℕ]].BoundedFormulaω Empty 1} (hget : s.rightList[i]? = some (.all φ)) :
    stepState s (.allRight i c) =
      ⟨s.consts, s.leftList, s.rightList ++ [φ.inst (L.con c).term]⟩ := by
  classical
  simp [stepState, hget]

/-- `stepState` on `.notAllRight`. -/
theorem stepState_notAllRight {L : Language.{u, v}} {s : ChainState L} {i : ℕ}
    {φ : L[[ℕ]].BoundedFormulaω Empty 1} (hget : s.rightList[i]? = some (.imp (.all φ) .falsum))
    (h : ∃ c : ℕ, c ∉ s.consts ∧ c ∉ theorySupport s.rightSet) :
    stepState s (.notAllRight i) =
      ⟨s.consts, s.leftList, s.rightList ++ [(φ.inst (L.con h.choose).term).not]⟩ := by
  classical
  simp [stepState, hget, dite_eq_left h]

/-- `stepState` on `.eqReflRight`. -/
theorem stepState_eqReflRight {L : Language.{u, v}} {s : ChainState L} {c : ℕ} :
    stepState s (.eqReflRight c) =
      ⟨s.consts, s.leftList, s.rightList ++ [equal (L.con c).term (L.con c).term]⟩ := by
  classical
  simp [stepState]

/-- `stepState` on `.eqSubstRight`. -/
theorem stepState_eqSubstRight {L : Language.{u, v}} {s : ChainState L} {i j : ℕ}
    {φ : {φ : L[[ℕ]].BoundedFormulaω Empty 1 // φ.IsAtomic}}
    {t t' : L[[ℕ]].Term (Empty ⊕ Fin 0)}
    (h₁ : s.rightList[i]? = some (equal t t')) (h₂ : s.rightList[j]? = some (φ.1.inst t)) :
    stepState s (.eqSubstRight i j φ) = ⟨s.consts, s.leftList, s.rightList ++ [φ.1.inst t']⟩ := by
  classical
  simp [stepState, h₁, h₂]

/-- `stepState` on `.decideAtom` when the atom is placed in both theories. -/
theorem stepState_decideAtom_pos {L : Language.{u, v}} {s : ChainState L}
    {α : {α : L[[ℕ]].Sentenceω // α.IsAtomic}} (hsupp : α.1.constantSupport ⊆ (s.consts : Set ℕ))
    (hsep : NoExSep s.consts (insert α.1 s.leftSet) (insert α.1 s.rightSet)) :
    stepState s (.decideAtom α) =
      ⟨s.consts, s.leftList ++ [α.1], s.rightList ++ [α.1]⟩ := by
  classical
  simp [stepState, ite_eq_left hsupp, ite_eq_left hsep]

/-- `stepState` on `.decideAtom` when the negated atom is placed in both theories. -/
theorem stepState_decideAtom_neg {L : Language.{u, v}} {s : ChainState L}
    {α : {α : L[[ℕ]].Sentenceω // α.IsAtomic}} (hsupp : α.1.constantSupport ⊆ (s.consts : Set ℕ))
    (hsep : ¬ NoExSep s.consts (insert α.1 s.leftSet) (insert α.1 s.rightSet)) :
    stepState s (.decideAtom α) =
      ⟨s.consts, s.leftList ++ [α.1.not], s.rightList ++ [α.1.not]⟩ := by
  classical
  simp [stepState, ite_eq_left hsupp, ite_eq_right hsep]

/-- `stepState` on `.addFresh`. -/
theorem stepState_addFresh {L : Language.{u, v}} {s : ChainState L}
    (h : ∃ c : ℕ, c ∉ s.consts ∧ c ∉ theorySupport s.rightSet) :
    stepState s .addFresh = ⟨insert h.choose s.consts, s.leftList, s.rightList⟩ := by
  classical
  simp [stepState, dite_eq_left h]

private theorem stepState_consts_subset {L : Language.{u, v}} (s : ChainState L)
    (r : ChainRequest L) : s.consts ⊆ (stepState s r).consts := by
  cases r <;> dsimp [stepState]
  all_goals
    repeat (first | split | exact Finset.Subset.rfl | exact Finset.subset_insert _ _)

private theorem stepState_leftList_prefix {L : Language.{u, v}} (s : ChainState L)
    (r : ChainRequest L) : s.leftList <+: (stepState s r).leftList := by
  cases r <;> dsimp [stepState]
  all_goals
    repeat (first | split | exact List.prefix_rfl | exact List.prefix_append _ _)

private theorem stepState_rightList_prefix {L : Language.{u, v}} (s : ChainState L)
    (r : ChainRequest L) : s.rightList <+: (stepState s r).rightList := by
  cases r <;> dsimp [stepState]
  all_goals
    repeat (first | split | exact List.prefix_rfl | exact List.prefix_append _ _)

private theorem set_append₁ {L : Language.{u, v}} (l : List L[[ℕ]].Sentenceω)
    (χ : L[[ℕ]].Sentenceω) :
    ({ψ | ψ ∈ l ++ [χ]} : L[[ℕ]].Theoryω) = insert χ {ψ | ψ ∈ l} := by
  ext ψ
  simp [or_comm]

private theorem set_append₂ {L : Language.{u, v}} (l : List L[[ℕ]].Sentenceω)
    (χ₁ χ₂ : L[[ℕ]].Sentenceω) :
    ({ψ | ψ ∈ l ++ [χ₁, χ₂]} : L[[ℕ]].Theoryω) = insert χ₂ (insert χ₁ {ψ | ψ ∈ l}) := by
  ext ψ
  simp [or_comm, or_left_comm, or_assoc]

private theorem validState_stepState_left {L : Language.{u, v}} {s : ChainState L}
    (hs : ValidState s) (r : ChainRequest L)
    (hl : match r with
      | .impLeft _ | .notImpLeft _ | .iInfLeft _ _ | .notIInfLeft _ | .iSupLeft _
      | .notISupLeft _ _ | .allLeft _ _ | .notAllLeft _ | .eqReflLeft _ | .eqSubstLeft _ _ _ => True
      | _ => False) :
    ValidState (stepState s r) := by
  classical
  cases r with
  | impLeft i =>
    dsimp [stepState]
    split
    · rename_i φ ψ heq
      have hmem : φ.imp ψ ∈ s.leftList := List.mem_of_getElem? heq
      have hsupp : φ.constantSupport ⊆ (s.consts : Set ℕ) ∧
          ψ.constantSupport ⊆ (s.consts : Set ℕ) := by
        simpa using hs.left_supp _ hmem
      split_ifs with h1
      · refine ⟨fun α hα => ?_, hs.right_supp_fin, ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hα
          rcases hα with hα | rfl
          · exact hs.left_supp _ hα
          · simpa using hsupp.1
        · change NoExSep s.consts {α | α ∈ s.leftList ++ [φ.not]} s.rightSet
          rwa [set_append₁]
      · have h2 : NoExSep s.consts (insert ψ s.leftSet) s.rightSet :=
          (noExSep_imp_left hs.no_sep hmem).resolve_left h1
        refine ⟨fun α hα => ?_, hs.right_supp_fin, ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hα
          rcases hα with hα | rfl
          · exact hs.left_supp _ hα
          · exact hsupp.2
        · change NoExSep s.consts {α | α ∈ s.leftList ++ [ψ]} s.rightSet
          rwa [set_append₁]
    · exact hs
  | notImpLeft i =>
    dsimp [stepState]
    split
    · rename_i φ ψ heq
      have hmem : (φ.imp ψ).not ∈ s.leftList := List.mem_of_getElem? heq
      have hsupp : φ.constantSupport ⊆ (s.consts : Set ℕ) ∧
          ψ.constantSupport ⊆ (s.consts : Set ℕ) := by
        simpa using hs.left_supp _ hmem
      refine ⟨fun α hα => ?_, hs.right_supp_fin, ?_⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hα
        rcases hα with hα | rfl | rfl
        · exact hs.left_supp _ hα
        · exact hsupp.1
        · simpa using hsupp.2
      · change NoExSep s.consts {α | α ∈ s.leftList ++ [φ, ψ.not]} s.rightSet
        rw [set_append₂]
        refine noExSep_insert_left_of_entails (noExSep_insert_left_of_entails hs.no_sep ?_) ?_
        · exact Theoryω.entails_iff.2 fun _ _ _ hM => (hM.realize_of_not_imp_mem hmem).1
        · exact Theoryω.entails_iff.2 fun _ _ _ hM =>
            (Theoryω.Model.realize_of_not_imp_mem (Theoryω.model_insert_iff.1 hM).2 hmem).2
    · exact hs
  | iInfLeft i k =>
    dsimp [stepState]
    split
    · rename_i φs heq
      have hmem : BoundedFormulaInf.iInf φs ∈ s.leftList := List.mem_of_getElem? heq
      refine ⟨fun α hα => ?_, hs.right_supp_fin, ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hα
        rcases hα with hα | rfl
        · exact hs.left_supp _ hα
        · exact (Set.subset_iUnion (fun j => (φs j).constantSupport) k).trans
            (by simpa using hs.left_supp _ hmem)
      · change NoExSep s.consts {α | α ∈ s.leftList ++ [φs k]} s.rightSet
        rw [set_append₁]
        exact noExSep_insert_left_of_entails hs.no_sep
          (Theoryω.entails_iff.2 fun _ _ _ hM =>
            SentenceInf.realize_iInf.1 (hM.realize_of_mem hmem) k)
    · exact hs
  | notIInfLeft i =>
    dsimp [stepState]
    split
    · rename_i φs heq
      have hmem : (BoundedFormulaInf.iInf φs).not ∈ s.leftList := List.mem_of_getElem? heq
      split_ifs with h
      · refine ⟨fun α hα => ?_, hs.right_supp_fin, ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hα
          rcases hα with hα | rfl
          · exact hs.left_supp _ hα
          · rw [constantSupport_not]
            exact (Set.subset_iUnion (fun j => (φs j).constantSupport) h.choose).trans
              (by simpa using hs.left_supp _ hmem)
        · change NoExSep s.consts {α | α ∈ s.leftList ++ [(φs h.choose).not]} s.rightSet
          rw [set_append₁]
          exact h.choose_spec
      · exact hs
    · exact hs
  | iSupLeft i =>
    dsimp [stepState]
    split
    · rename_i φs heq
      have hmem : BoundedFormulaInf.iSup φs ∈ s.leftList := List.mem_of_getElem? heq
      split_ifs with h
      · refine ⟨fun α hα => ?_, hs.right_supp_fin, ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hα
          rcases hα with hα | rfl
          · exact hs.left_supp _ hα
          · exact (Set.subset_iUnion (fun j => (φs j).constantSupport) h.choose).trans
              (by simpa using hs.left_supp _ hmem)
        · change NoExSep s.consts {α | α ∈ s.leftList ++ [φs h.choose]} s.rightSet
          rw [set_append₁]
          exact h.choose_spec
      · exact hs
    · exact hs
  | notISupLeft i k =>
    dsimp [stepState]
    split
    · rename_i φs heq
      have hmem : (BoundedFormulaInf.iSup φs).not ∈ s.leftList := List.mem_of_getElem? heq
      refine ⟨fun α hα => ?_, hs.right_supp_fin, ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hα
        rcases hα with hα | rfl
        · exact hs.left_supp _ hα
        · rw [constantSupport_not]
          exact (Set.subset_iUnion (fun j => (φs j).constantSupport) k).trans
            (by simpa using hs.left_supp _ hmem)
      · change NoExSep s.consts {α | α ∈ s.leftList ++ [(φs k).not]} s.rightSet
        rw [set_append₁]
        exact noExSep_insert_left_of_entails hs.no_sep
          (Theoryω.entails_iff.2 fun _ _ _ hM => hM.realize_of_not_iSup_mem hmem k)
    · exact hs
  | allLeft i c =>
    dsimp [stepState]
    split_ifs with hc
    · split
      · rename_i φ heq
        have hmem : φ.all ∈ s.leftList := List.mem_of_getElem? heq
        refine ⟨fun α hα => ?_, hs.right_supp_fin, ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hα
          rcases hα with hα | rfl
          · exact hs.left_supp _ hα
          · exact (constantSupport_inst_subset φ _).trans
              (Set.union_subset (by simpa using hs.left_supp _ hmem) (by simpa using hc))
        · change NoExSep s.consts {α | α ∈ s.leftList ++ [φ.inst (L.con c).term]} s.rightSet
          rw [set_append₁]
          exact noExSep_insert_left_of_entails hs.no_sep
            (Theoryω.entails_iff.2 fun _ _ _ hM =>
              SentenceInf.realize_inst_of_realize_all (hM.realize_of_mem hmem) _)
      · exact hs
    · exact hs
  | notAllLeft i =>
    dsimp [stepState]
    split
    · rename_i φ heq
      have hmem : φ.all.not ∈ s.leftList := List.mem_of_getElem? heq
      split_ifs with hf
      · obtain ⟨hcC, hcΔ⟩ := hf.choose_spec
        have hcΓ : hf.choose ∉ theorySupport s.leftSet := fun h =>
          hcC (Finset.mem_coe.1 ((Set.iUnion₂_subset hs.left_supp) h))
        refine ⟨fun α hα => ?_, hs.right_supp_fin, ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hα
          rcases hα with hα | rfl
          · exact (hs.left_supp _ hα).trans (Finset.coe_subset.2 (Finset.subset_insert _ _))
          · rw [constantSupport_not]
            exact (constantSupport_inst_subset φ _).trans
              (Set.union_subset
                ((by simpa using hs.left_supp _ hmem :
                  φ.constantSupport ⊆ (s.consts : Set ℕ)).trans
                    (Finset.coe_subset.2 (Finset.subset_insert _ _)))
                (by simp))
        · change NoExSep (insert hf.choose s.consts)
            {α | α ∈ s.leftList ++ [(φ.inst (L.con hf.choose).term).not]} s.rightSet
          rw [set_append₁]
          exact noExSep_not_all_left hs.no_sep hmem hcΓ hcΔ
      · exact hs
    · exact hs
  | eqReflLeft c =>
    dsimp [stepState]
    split_ifs with hc
    · refine ⟨fun α hα => ?_, hs.right_supp_fin, ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hα
        rcases hα with hα | rfl
        · exact hs.left_supp _ hα
        · simpa using hc
      · change NoExSep s.consts
          {α | α ∈ s.leftList ++ [equal (L.con c).term (L.con c).term]} s.rightSet
        rw [set_append₁]
        exact noExSep_insert_left_of_entails hs.no_sep
          (Theoryω.entails_iff.2 fun _ _ _ _ => SentenceInf.realize_equal_self _)
    · exact hs
  | eqSubstLeft i j φ =>
    dsimp [stepState]
    split
    · rename_i ψ₁ ψ₂ hi hj
      split
      · rename_i χ hm
        cases ψ₁ with
        | equal t t' =>
          simp only [matchEqSubst] at hm
          split_ifs at hm with heq
          · subst heq
            cases hm
            have hm₁ : equal t t' ∈ s.leftList := List.mem_of_getElem? hi
            have hm₂ : φ.1.inst t ∈ s.leftList := List.mem_of_getElem? hj
            have hs₁ : t.constantSupport ⊆ (s.consts : Set ℕ) ∧
                t'.constantSupport ⊆ (s.consts : Set ℕ) := by
              simpa using hs.left_supp _ hm₁
            have hs₂ := hs.left_supp _ hm₂
            refine ⟨fun α hα => ?_, hs.right_supp_fin, ?_⟩
            · simp only [List.mem_append, List.mem_singleton] at hα
              rcases hα with hα | rfl
              · exact hs.left_supp _ hα
              · exact (constantSupport_inst_subset φ.1 t').trans
                  (Set.union_subset ((constantSupport_subset_inst φ.1 t).trans hs₂) hs₁.2)
            · change NoExSep s.consts {α | α ∈ s.leftList ++ [φ.1.inst t']} s.rightSet
              rw [set_append₁]
              exact noExSep_insert_left_of_entails hs.no_sep
                (Theoryω.entails_iff.2 fun _ _ _ hM => SentenceInf.realize_inst_of_realize_equal
                  (hM.realize_of_mem hm₁) (hM.realize_of_mem hm₂))
        | _ => simp [matchEqSubst] at hm
      · exact hs
    · exact hs
  | _ => exact False.elim hl

private theorem validState_stepState_right {L : Language.{u, v}} {s : ChainState L}
    (hs : ValidState s) (r : ChainRequest L)
    (hr : match r with
      | .impRight _ | .notImpRight _ | .iInfRight _ _ | .notIInfRight _ | .iSupRight _
      | .notISupRight _ _ | .allRight _ _ | .notAllRight _ | .eqReflRight _
      | .eqSubstRight _ _ _ => True
      | _ => False) :
    ValidState (stepState s r) := by
  classical
  cases r with
  | impRight i =>
    dsimp [stepState]
    split
    · rename_i φ ψ heq
      have hmem : φ.imp ψ ∈ s.rightList := List.mem_of_getElem? heq
      have hfin : φ.constantSupport.Finite ∧ ψ.constantSupport.Finite := by
        simpa using hs.right_supp_fin _ hmem
      split_ifs with h1
      · refine ⟨hs.left_supp, fun α hα => ?_, ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hα
          rcases hα with hα | rfl
          · exact hs.right_supp_fin _ hα
          · simpa using hfin.1
        · change NoExSep s.consts s.leftSet {α | α ∈ s.rightList ++ [φ.not]}
          rwa [set_append₁]
      · have h2 : NoExSep s.consts s.leftSet (insert ψ s.rightSet) :=
          (noExSep_imp_right hs.no_sep hmem).resolve_left h1
        refine ⟨hs.left_supp, fun α hα => ?_, ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hα
          rcases hα with hα | rfl
          · exact hs.right_supp_fin _ hα
          · exact hfin.2
        · change NoExSep s.consts s.leftSet {α | α ∈ s.rightList ++ [ψ]}
          rwa [set_append₁]
    · exact hs
  | notImpRight i =>
    dsimp [stepState]
    split
    · rename_i φ ψ heq
      have hmem : (φ.imp ψ).not ∈ s.rightList := List.mem_of_getElem? heq
      have hfin : φ.constantSupport.Finite ∧ ψ.constantSupport.Finite := by
        simpa using hs.right_supp_fin _ hmem
      refine ⟨hs.left_supp, fun α hα => ?_, ?_⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hα
        rcases hα with hα | rfl | rfl
        · exact hs.right_supp_fin _ hα
        · exact hfin.1
        · simpa using hfin.2
      · change NoExSep s.consts s.leftSet {α | α ∈ s.rightList ++ [φ, ψ.not]}
        rw [set_append₂]
        refine noExSep_insert_right_of_entails
          (noExSep_insert_right_of_entails hs.no_sep ?_) ?_
        · exact Theoryω.entails_iff.2 fun _ _ _ hM => (hM.realize_of_not_imp_mem hmem).1
        · exact Theoryω.entails_iff.2 fun _ _ _ hM =>
            (Theoryω.Model.realize_of_not_imp_mem (Theoryω.model_insert_iff.1 hM).2 hmem).2
    · exact hs
  | iInfRight i k =>
    dsimp [stepState]
    split
    · rename_i φs heq
      have hmem : BoundedFormulaInf.iInf φs ∈ s.rightList := List.mem_of_getElem? heq
      refine ⟨hs.left_supp, fun α hα => ?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hα
        rcases hα with hα | rfl
        · exact hs.right_supp_fin _ hα
        · exact (hs.right_supp_fin _ hmem).subset (by
            rw [constantSupport_iInf]
            exact Set.subset_iUnion (fun j => (φs j).constantSupport) k)
      · change NoExSep s.consts s.leftSet {α | α ∈ s.rightList ++ [φs k]}
        rw [set_append₁]
        exact noExSep_insert_right_of_entails hs.no_sep
          (Theoryω.entails_iff.2 fun _ _ _ hM =>
            SentenceInf.realize_iInf.1 (hM.realize_of_mem hmem) k)
    · exact hs
  | notIInfRight i =>
    dsimp [stepState]
    split
    · rename_i φs heq
      have hmem : (BoundedFormulaInf.iInf φs).not ∈ s.rightList := List.mem_of_getElem? heq
      split_ifs with h
      · refine ⟨hs.left_supp, fun α hα => ?_, ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hα
          rcases hα with hα | rfl
          · exact hs.right_supp_fin _ hα
          · exact (hs.right_supp_fin _ hmem).subset (by
              simpa using Set.subset_iUnion (fun j => (φs j).constantSupport) h.choose)
        · change NoExSep s.consts s.leftSet {α | α ∈ s.rightList ++ [(φs h.choose).not]}
          rw [set_append₁]
          exact h.choose_spec
      · exact hs
    · exact hs
  | iSupRight i =>
    dsimp [stepState]
    split
    · rename_i φs heq
      have hmem : BoundedFormulaInf.iSup φs ∈ s.rightList := List.mem_of_getElem? heq
      split_ifs with h
      · refine ⟨hs.left_supp, fun α hα => ?_, ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hα
          rcases hα with hα | rfl
          · exact hs.right_supp_fin _ hα
          · exact (hs.right_supp_fin _ hmem).subset (by
              rw [constantSupport_iSup]
              exact Set.subset_iUnion (fun j => (φs j).constantSupport) h.choose)
        · change NoExSep s.consts s.leftSet {α | α ∈ s.rightList ++ [φs h.choose]}
          rw [set_append₁]
          exact h.choose_spec
      · exact hs
    · exact hs
  | notISupRight i k =>
    dsimp [stepState]
    split
    · rename_i φs heq
      have hmem : (BoundedFormulaInf.iSup φs).not ∈ s.rightList := List.mem_of_getElem? heq
      refine ⟨hs.left_supp, fun α hα => ?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hα
        rcases hα with hα | rfl
        · exact hs.right_supp_fin _ hα
        · exact (hs.right_supp_fin _ hmem).subset (by
            simpa using Set.subset_iUnion (fun j => (φs j).constantSupport) k)
      · change NoExSep s.consts s.leftSet {α | α ∈ s.rightList ++ [(φs k).not]}
        rw [set_append₁]
        exact noExSep_insert_right_of_entails hs.no_sep
          (Theoryω.entails_iff.2 fun _ _ _ hM => hM.realize_of_not_iSup_mem hmem k)
    · exact hs
  | allRight i c =>
    dsimp [stepState]
    split
    · rename_i φ heq
      have hmem : φ.all ∈ s.rightList := List.mem_of_getElem? heq
      refine ⟨hs.left_supp, fun α hα => ?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hα
        rcases hα with hα | rfl
        · exact hs.right_supp_fin _ hα
        · exact ((hs.right_supp_fin _ hmem).union (Set.finite_singleton c)).subset
            ((constantSupport_inst_subset φ _).trans
              (Set.union_subset_union (by simp) (by simp)))
      · change NoExSep s.consts s.leftSet {α | α ∈ s.rightList ++ [φ.inst (L.con c).term]}
        rw [set_append₁]
        exact noExSep_insert_right_of_entails hs.no_sep
          (Theoryω.entails_iff.2 fun _ _ _ hM =>
            SentenceInf.realize_inst_of_realize_all (hM.realize_of_mem hmem) _)
    · exact hs
  | notAllRight i =>
    dsimp [stepState]
    split
    · rename_i φ heq
      have hmem : φ.all.not ∈ s.rightList := List.mem_of_getElem? heq
      split_ifs with hf
      · obtain ⟨hcC, hcΔ⟩ := hf.choose_spec
        refine ⟨hs.left_supp, fun α hα => ?_, ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hα
          rcases hα with hα | rfl
          · exact hs.right_supp_fin _ hα
          · rw [constantSupport_not]
            exact ((hs.right_supp_fin _ hmem).union (Set.finite_singleton hf.choose)).subset
              ((constantSupport_inst_subset φ _).trans
                (Set.union_subset_union (by simp) (by simp)))
        · change NoExSep s.consts s.leftSet
            {α | α ∈ s.rightList ++ [(φ.inst (L.con hf.choose).term).not]}
          rw [set_append₁]
          exact noExSep_not_all_right hs.no_sep hmem hcC hcΔ
      · exact hs
    · exact hs
  | eqReflRight c =>
    dsimp [stepState]
    refine ⟨hs.left_supp, fun α hα => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hα
      rcases hα with hα | rfl
      · exact hs.right_supp_fin _ hα
      · simp
    · change NoExSep s.consts s.leftSet
        {α | α ∈ s.rightList ++ [equal (L.con c).term (L.con c).term]}
      rw [set_append₁]
      exact noExSep_insert_right_of_entails hs.no_sep
        (Theoryω.entails_iff.2 fun _ _ _ _ => SentenceInf.realize_equal_self _)
  | eqSubstRight i j φ =>
    dsimp [stepState]
    split
    · rename_i ψ₁ ψ₂ hi hj
      split
      · rename_i χ hm
        cases ψ₁ with
        | equal t t' =>
          simp only [matchEqSubst] at hm
          split_ifs at hm with heq
          · subst heq
            cases hm
            have hm₁ : equal t t' ∈ s.rightList := List.mem_of_getElem? hi
            have hm₂ : φ.1.inst t ∈ s.rightList := List.mem_of_getElem? hj
            have hs₂ := hs.right_supp_fin _ hm₂
            refine ⟨hs.left_supp, fun α hα => ?_, ?_⟩
            · simp only [List.mem_append, List.mem_singleton] at hα
              rcases hα with hα | rfl
              · exact hs.right_supp_fin _ hα
              · exact ((hs₂.subset (constantSupport_subset_inst φ.1 t)).union
                  t'.finite_constantSupport).subset (constantSupport_inst_subset φ.1 t')
            · change NoExSep s.consts s.leftSet {α | α ∈ s.rightList ++ [φ.1.inst t']}
              rw [set_append₁]
              exact noExSep_insert_right_of_entails hs.no_sep
                (Theoryω.entails_iff.2 fun _ _ _ hM => SentenceInf.realize_inst_of_realize_equal
                  (hM.realize_of_mem hm₁) (hM.realize_of_mem hm₂))
        | _ => simp [matchEqSubst] at hm
      · exact hs
    · exact hs
  | _ => exact False.elim hr

/-- `stepState` preserves `ValidState`. -/
theorem validState_stepState {L : Language.{u, v}} {s : ChainState L} (hs : ValidState s)
    (r : ChainRequest L) : ValidState (stepState s r) := by
  classical
  cases r with
  | impLeft _ | notImpLeft _ | iInfLeft _ _ | notIInfLeft _ | iSupLeft _
  | notISupLeft _ _ | allLeft _ _ | notAllLeft _ | eqReflLeft _ | eqSubstLeft _ _ _ =>
    exact validState_stepState_left hs _ trivial
  | impRight _ | notImpRight _ | iInfRight _ _ | notIInfRight _ | iSupRight _
  | notISupRight _ _ | allRight _ _ | notAllRight _ | eqReflRight _ | eqSubstRight _ _ _ =>
    exact validState_stepState_right hs _ trivial
  | decideAtom α =>
    dsimp [stepState]
    split_ifs with hsupp h1
    · have hfin : α.1.constantSupport.Finite := s.consts.finite_toSet.subset hsupp
      refine ⟨fun β hβ => ?_, fun β hβ => ?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hβ
        rcases hβ with hβ | rfl
        · exact hs.left_supp _ hβ
        · exact hsupp
      · simp only [List.mem_append, List.mem_singleton] at hβ
        rcases hβ with hβ | rfl
        · exact hs.right_supp_fin _ hβ
        · exact hfin
      · change NoExSep s.consts {β | β ∈ s.leftList ++ [α.1]} {β | β ∈ s.rightList ++ [α.1]}
        rwa [set_append₁, set_append₁]
    · have hfin : α.1.constantSupport.Finite := s.consts.finite_toSet.subset hsupp
      have h2 : NoExSep s.consts (insert α.1.not s.leftSet) (insert α.1.not s.rightSet) :=
        (noExSep_decide_atom hs.no_sep α.2 hsupp).resolve_left h1
      refine ⟨fun β hβ => ?_, fun β hβ => ?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hβ
        rcases hβ with hβ | rfl
        · exact hs.left_supp _ hβ
        · simpa using hsupp
      · simp only [List.mem_append, List.mem_singleton] at hβ
        rcases hβ with hβ | rfl
        · exact hs.right_supp_fin _ hβ
        · simpa using hfin
      · change NoExSep s.consts {β | β ∈ s.leftList ++ [α.1.not]}
          {β | β ∈ s.rightList ++ [α.1.not]}
        rwa [set_append₁, set_append₁]
    · exact hs
  | addFresh =>
    dsimp [stepState]
    have hf := hs.exists_fresh
    rw [dite_eq_left hf]
    refine ⟨fun β hβ => (hs.left_supp β hβ).trans
      (Finset.coe_subset.2 (Finset.subset_insert _ _)), hs.right_supp_fin, ?_⟩
    exact noExSep_insert_fresh_const hs.no_sep hf.choose_spec.2

/-- The `ℕ`-indexed two-set Henkin chain starting from `s₀` along schedule `q`. -/
noncomputable def chainSeq {L : Language.{u, v}} (s₀ : ChainState L)
    (q : ℕ → ChainRequest L) : ℕ → ChainState L
  | 0 => s₀
  | n + 1 => stepState (chainSeq s₀ q n) (q n.unpair.1)

/-- Initial stage of `chainSeq`. -/
@[simp]
theorem chainSeq_zero {L : Language.{u, v}} (s₀ : ChainState L) (q : ℕ → ChainRequest L) :
    chainSeq s₀ q 0 = s₀ := rfl

/-- Successor stage of `chainSeq`. -/
@[simp]
theorem chainSeq_succ {L : Language.{u, v}} (s₀ : ChainState L) (q : ℕ → ChainRequest L)
    (n : ℕ) : chainSeq s₀ q (n + 1) = stepState (chainSeq s₀ q n) (q n.unpair.1) := rfl

/-- Every stage of `chainSeq` satisfies `ValidState`. -/
theorem validState_chainSeq {L : Language.{u, v}} {s₀ : ChainState L}
    (hs₀ : ValidState s₀) (q : ℕ → ChainRequest L) (n : ℕ) :
    ValidState (chainSeq s₀ q n) := by
  induction n with
  | zero => exact hs₀
  | succ n ih => exact validState_stepState ih _

/-- `chainSeq` is monotone in constants and prefixes of both sentence lists. -/
theorem chainSeq_mono {L : Language.{u, v}} (s₀ : ChainState L) (q : ℕ → ChainRequest L)
    {m n : ℕ} (hmn : m ≤ n) :
    (chainSeq s₀ q m).consts ⊆ (chainSeq s₀ q n).consts ∧
    (chainSeq s₀ q m).leftList <+: (chainSeq s₀ q n).leftList ∧
    (chainSeq s₀ q m).rightList <+: (chainSeq s₀ q n).rightList := by
  induction n, hmn using Nat.le_induction with
  | base => exact ⟨Finset.Subset.rfl, List.prefix_rfl, List.prefix_rfl⟩
  | succ n _ ih =>
    exact ⟨ih.1.trans (stepState_consts_subset _ _),
      ih.2.1.trans (stepState_leftList_prefix _ _),
      ih.2.2.trans (stepState_rightList_prefix _ _)⟩

/-- Left list indices persist along `chainSeq`. -/
theorem getElem?_chainSeq_left {L : Language.{u, v}} {s₀ : ChainState L}
    {q : ℕ → ChainRequest L} {m n i : ℕ} (hmn : m ≤ n) {φ : L[[ℕ]].Sentenceω}
    (hi : (chainSeq s₀ q m).leftList[i]? = some φ) :
    (chainSeq s₀ q n).leftList[i]? = some φ := by
  obtain ⟨t, ht⟩ := (chainSeq_mono s₀ q hmn).2.1
  rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1, hi]

/-- Right list indices persist along `chainSeq`. -/
theorem getElem?_chainSeq_right {L : Language.{u, v}} {s₀ : ChainState L}
    {q : ℕ → ChainRequest L} {m n i : ℕ} (hmn : m ≤ n) {φ : L[[ℕ]].Sentenceω}
    (hi : (chainSeq s₀ q m).rightList[i]? = some φ) :
    (chainSeq s₀ q n).rightList[i]? = some φ := by
  obtain ⟨t, ht⟩ := (chainSeq_mono s₀ q hmn).2.2
  rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1, hi]

end Papers.arxiv_2209_05615
