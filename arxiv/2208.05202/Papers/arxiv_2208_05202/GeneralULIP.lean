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

public import Papers.arxiv_2208_05202.Sequent

/-!
# Sequent Interpolation, Axiom Interpolants, and the General Argument

Section 4 of Akbar Tabatabai, Iemhoff, and Jalali (arXiv:2208.05202):
- Rule-set classification on `SequentDeriv`: `isAxiomLast`, `isG3WRuleLast`, and
  `isModalOrCondLast`.
- Sequent uniform Lyndon and uniform interpolation:
  `IsSeqULIPFor`, `IsSeqUIPFor`, `IsSeqULIPRuleFor`, `IsSeqUIPRuleFor`, `HasSeqULIP`, `HasSeqUIP`.
- Modal uniform (Lyndon) interpolation: `LowerSeqULIP`, `LowerSeqUIP`,
  `HasMULIP`, `HasMUIP`.
- Axiom interpolants: `forallAx`, `forallAxUIP`, and proofs for all calculi.
- Backward `G3W` premise decomposition (`Sequent.g3wPremises`) with weight decrease and variable
  preservation, and the general induction theorem:
  `hasSeqULIP_of_hasMULIP` and `hasSeqUIP_of_hasMUIP`.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2208_05202

/-! ### Rule-Set Classification on `SequentDeriv` -/

namespace SequentDeriv

section Classification

variable {α : Type u} {k : LogicKind} {G : SequentSystem k}

/-- Whether the last inference of a derivation is an axiom (`ax` or `botL`). -/
def isAxiomLast {S : Sequent α k} : SequentDeriv G S → Bool
  | .ax _ _ _ | .botL _ _ => true
  | _ => false

/-- Whether the last inference of a derivation is a modal or conditional rule. -/
def isModalOrCondLast {S : Sequent α k} : SequentDeriv G S → Bool
  | .ruleE _ _ _ _ _ | .ruleM _ _ _ _ | .ruleN _ _ _ | .ruleMC _ _ _ _ _
  | .ruleEC _ _ _ _ _ _ _ _ | .ruleNW _ _ _ _ _ | .ruleCE _ _ _ _ _ _ _ _ _
  | .ruleCM _ _ _ _ _ _ _ _ | .ruleCMC _ _ _ _ _ _ _ _ | .ruleCN _ _ _ _
  | .ruleCKID _ _ _ _ _ _ _ | .ruleCKCEM _ _ _ _ _ _ _ _ _ _
  | .ruleCKCEMID _ _ _ _ _ _ _ _ _ _ => true
  | _ => false

/-- Whether the last inference of a derivation is a `G3W` propositional or weakening rule. -/
def isG3WRuleLast {S : Sequent α k} : SequentDeriv G S → Bool
  | .andL _ _ _ _ _ | .andR _ _ _ _ _ _ | .orL _ _ _ _ _ _ | .orR _ _ _ _ _
  | .impL _ _ _ _ _ _ | .impR _ _ _ _ _ | .weakL _ _ _ _ _ | .weakR _ _ _ _ _ => true
  | _ => false

lemma isAxiomLast_def {S : Sequent α k} (d : SequentDeriv G S) :
    d.isAxiomLast = match k, G, S, d with
      | _, _, _, .ax _ _ _ | _, _, _, .botL _ _ => true
      | _, _, _, _ => false := by cases d <;> rfl

lemma isModalOrCondLast_def {S : Sequent α k} (d : SequentDeriv G S) :
    d.isModalOrCondLast = (!d.isAxiomLast && !d.isG3WRuleLast) := by
  cases d <;> rfl

lemma isG3WRuleLast_def {S : Sequent α k} (d : SequentDeriv G S) :
    d.isG3WRuleLast = match k, G, S, d with
      | _, _, _, .andL _ _ _ _ _ | _, _, _, .andR _ _ _ _ _ _ | _, _, _, .orL _ _ _ _ _ _
      | _, _, _, .orR _ _ _ _ _ | _, _, _, .impL _ _ _ _ _ _ | _, _, _, .impR _ _ _ _ _
      | _, _, _, .weakL _ _ _ _ _ | _, _, _, .weakR _ _ _ _ _ => true
      | _, _, _, _ => false := by cases d <;> rfl

/-- Every sequent derivation ends with an axiom, a `G3W` rule, or a modal/conditional rule. -/
theorem classify {S : Sequent α k} (d : SequentDeriv G S) :
    d.isAxiomLast = true ∨ d.isG3WRuleLast = true ∨ d.isModalOrCondLast = true := by
  cases d <;> simp [isAxiomLast, isG3WRuleLast, isModalOrCondLast]

end Classification

end SequentDeriv

/-! ### Sequent ULIP, UIP, Rule-Interpolants, MULIP, and MUIP -/

section Definitions

variable {α : Type u} {k : LogicKind}

/-- `F` is a uniform $\forall_p^{\circ}$-interpolant of `S` in `G`. -/
def IsSeqULIPFor (G : SequentSystem k) (S : Sequent α k) (p : α) (pol : Polarity)
    (F : Form α k) : Prop :=
  F.PolFree pol p ∧ (∀ d : Polarity, F.polVars d ⊆ S.polVars d) ∧
    SequentProves G (S.comp ⟨{F}, 0⟩) ∧
    (∀ T : Sequent α k, T.PolFree pol.dual p →
      SequentProves G (S.comp T) → SequentProves G (T.comp ⟨0, {F}⟩))

lemma isSeqULIPFor_def (G : SequentSystem k) (S : Sequent α k) (p : α) (pol : Polarity)
    (F : Form α k) :
    IsSeqULIPFor G S p pol F =
      (F.PolFree pol p ∧ (∀ d : Polarity, F.polVars d ⊆ S.polVars d) ∧
        SequentProves G (S.comp ⟨{F}, 0⟩) ∧
        (∀ T : Sequent α k, T.PolFree pol.dual p →
          SequentProves G (S.comp T) → SequentProves G (T.comp ⟨0, {F}⟩))) := rfl

theorem isSeqULIPFor_iff {G : SequentSystem k} {S : Sequent α k} {p : α} {pol : Polarity}
    {F : Form α k} :
    IsSeqULIPFor G S p pol F ↔
      F.PolFree pol p ∧ (∀ d : Polarity, F.polVars d ⊆ S.polVars d) ∧
        SequentProves G (S.comp ⟨{F}, 0⟩) ∧
        (∀ T : Sequent α k, T.PolFree pol.dual p →
          SequentProves G (S.comp T) → SequentProves G (T.comp ⟨0, {F}⟩)) := Iff.rfl

/-- `F` is a uniform $\forall_p$-interpolant of `S` in `G`. -/
def IsSeqUIPFor (G : SequentSystem k) (S : Sequent α k) (p : α) (F : Form α k) : Prop :=
  F.VarFree p ∧ F.vars ⊆ S.vars ∧ SequentProves G (S.comp ⟨{F}, 0⟩) ∧
    (∀ T : Sequent α k, T.VarFree p →
      SequentProves G (S.comp T) → SequentProves G (T.comp ⟨0, {F}⟩))

lemma isSeqUIPFor_def (G : SequentSystem k) (S : Sequent α k) (p : α) (F : Form α k) :
    IsSeqUIPFor G S p F =
      (F.VarFree p ∧ F.vars ⊆ S.vars ∧ SequentProves G (S.comp ⟨{F}, 0⟩) ∧
        (∀ T : Sequent α k, T.VarFree p →
          SequentProves G (S.comp T) → SequentProves G (T.comp ⟨0, {F}⟩))) := rfl

theorem isSeqUIPFor_iff {G : SequentSystem k} {S : Sequent α k} {p : α} {F : Form α k} :
    IsSeqUIPFor G S p F ↔
      F.VarFree p ∧ F.vars ⊆ S.vars ∧ SequentProves G (S.comp ⟨{F}, 0⟩) ∧
        (∀ T : Sequent α k, T.VarFree p →
          SequentProves G (S.comp T) → SequentProves G (T.comp ⟨0, {F}⟩)) := Iff.rfl

/-- `F` is a uniform $\forall_p^{\circ}$-interpolant of `S` with respect to rule class `R`. -/
def IsSeqULIPRuleFor (G : SequentSystem k) (R : ∀ {S : Sequent α k}, SequentDeriv G S → Prop)
    (S : Sequent α k) (p : α) (pol : Polarity) (F : Form α k) : Prop :=
  F.PolFree pol p ∧ (∀ d : Polarity, F.polVars d ⊆ S.polVars d) ∧
    SequentProves G (S.comp ⟨{F}, 0⟩) ∧
    (∀ T : Sequent α k, T.PolFree pol.dual p →
      (∃ d : SequentDeriv G (S.comp T), R d) → SequentProves G (T.comp ⟨0, {F}⟩))

lemma isSeqULIPRuleFor_def (G : SequentSystem k)
    (R : ∀ {S : Sequent α k}, SequentDeriv G S → Prop)
    (S : Sequent α k) (p : α) (pol : Polarity) (F : Form α k) :
    IsSeqULIPRuleFor G R S p pol F =
      (F.PolFree pol p ∧ (∀ d : Polarity, F.polVars d ⊆ S.polVars d) ∧
        SequentProves G (S.comp ⟨{F}, 0⟩) ∧
        (∀ T : Sequent α k, T.PolFree pol.dual p →
          (∃ d : SequentDeriv G (S.comp T), R d) → SequentProves G (T.comp ⟨0, {F}⟩))) := rfl

theorem isSeqULIPRuleFor_iff {G : SequentSystem k}
    {R : ∀ {S : Sequent α k}, SequentDeriv G S → Prop}
    {S : Sequent α k} {p : α} {pol : Polarity} {F : Form α k} :
    IsSeqULIPRuleFor G R S p pol F ↔
      F.PolFree pol p ∧ (∀ d : Polarity, F.polVars d ⊆ S.polVars d) ∧
        SequentProves G (S.comp ⟨{F}, 0⟩) ∧
        (∀ T : Sequent α k, T.PolFree pol.dual p →
          (∃ d : SequentDeriv G (S.comp T), R d) → SequentProves G (T.comp ⟨0, {F}⟩)) := Iff.rfl

/-- `F` is a uniform $\forall_p$-interpolant of `S` with respect to rule class `R`. -/
def IsSeqUIPRuleFor (G : SequentSystem k) (R : ∀ {S : Sequent α k}, SequentDeriv G S → Prop)
    (S : Sequent α k) (p : α) (F : Form α k) : Prop :=
  F.VarFree p ∧ F.vars ⊆ S.vars ∧ SequentProves G (S.comp ⟨{F}, 0⟩) ∧
    (∀ T : Sequent α k, T.VarFree p →
      (∃ d : SequentDeriv G (S.comp T), R d) → SequentProves G (T.comp ⟨0, {F}⟩))

lemma isSeqUIPRuleFor_def (G : SequentSystem k)
    (R : ∀ {S : Sequent α k}, SequentDeriv G S → Prop)
    (S : Sequent α k) (p : α) (F : Form α k) :
    IsSeqUIPRuleFor G R S p F =
      (F.VarFree p ∧ F.vars ⊆ S.vars ∧ SequentProves G (S.comp ⟨{F}, 0⟩) ∧
        (∀ T : Sequent α k, T.VarFree p →
          (∃ d : SequentDeriv G (S.comp T), R d) → SequentProves G (T.comp ⟨0, {F}⟩))) := rfl

theorem isSeqUIPRuleFor_iff {G : SequentSystem k}
    {R : ∀ {S : Sequent α k}, SequentDeriv G S → Prop}
    {S : Sequent α k} {p : α} {F : Form α k} :
    IsSeqUIPRuleFor G R S p F ↔
      F.VarFree p ∧ F.vars ⊆ S.vars ∧ SequentProves G (S.comp ⟨{F}, 0⟩) ∧
        (∀ T : Sequent α k, T.VarFree p →
          (∃ d : SequentDeriv G (S.comp T), R d) → SequentProves G (T.comp ⟨0, {F}⟩)) := Iff.rfl

/-- Sequent calculus `G` has the uniform Lyndon interpolation property (ULIP). -/
def HasSeqULIP {α : Type u} {k : LogicKind} (G : SequentSystem k) : Prop :=
  ∀ (S : Sequent α k) (p : α) (pol : Polarity), ∃ F : Form α k, IsSeqULIPFor G S p pol F

lemma hasSeqULIP_def (G : SequentSystem k) :
    HasSeqULIP (α := α) G =
      (∀ (S : Sequent α k) (p : α) (pol : Polarity), ∃ F : Form α k, IsSeqULIPFor G S p pol F) :=
  rfl

theorem hasSeqULIP_iff {G : SequentSystem k} :
    HasSeqULIP (α := α) G ↔
      ∀ (S : Sequent α k) (p : α) (pol : Polarity), ∃ F : Form α k, IsSeqULIPFor G S p pol F :=
  Iff.rfl

/-- Sequent calculus `G` has the uniform interpolation property (UIP). -/
def HasSeqUIP {α : Type u} {k : LogicKind} (G : SequentSystem k) : Prop :=
  ∀ (S : Sequent α k) (p : α), ∃ F : Form α k, IsSeqUIPFor G S p F

lemma hasSeqUIP_def (G : SequentSystem k) :
    HasSeqUIP (α := α) G =
      (∀ (S : Sequent α k) (p : α), ∃ F : Form α k, IsSeqUIPFor G S p F) := rfl

theorem hasSeqUIP_iff {G : SequentSystem k} :
    HasSeqUIP (α := α) G ↔
      ∀ (S : Sequent α k) (p : α), ∃ F : Form α k, IsSeqUIPFor G S p F := Iff.rfl

/-- $\mathcal{U}_p^{\circ}(S)$: every sequent of strictly smaller weight has a uniform
$\forall_p^{\circ}$-interpolant in `G`. -/
def LowerSeqULIP (G : SequentSystem k) (S : Sequent α k) (p : α) (pol : Polarity) : Prop :=
  ∀ T : Sequent α k, T.weight < S.weight → ∃ F : Form α k, IsSeqULIPFor G T p pol F

lemma lowerSeqULIP_def (G : SequentSystem k) (S : Sequent α k) (p : α) (pol : Polarity) :
    LowerSeqULIP G S p pol =
      (∀ T : Sequent α k, T.weight < S.weight → ∃ F : Form α k, IsSeqULIPFor G T p pol F) := rfl

theorem lowerSeqULIP_iff {G : SequentSystem k} {S : Sequent α k} {p : α} {pol : Polarity} :
    LowerSeqULIP G S p pol ↔
      ∀ T : Sequent α k, T.weight < S.weight → ∃ F : Form α k, IsSeqULIPFor G T p pol F := Iff.rfl

/-- $\mathcal{U}_p(S)$: every sequent of strictly smaller weight has a uniform
$\forall_p$-interpolant in `G`. -/
def LowerSeqUIP (G : SequentSystem k) (S : Sequent α k) (p : α) : Prop :=
  ∀ T : Sequent α k, T.weight < S.weight → ∃ F : Form α k, IsSeqUIPFor G T p F

lemma lowerSeqUIP_def (G : SequentSystem k) (S : Sequent α k) (p : α) :
    LowerSeqUIP G S p =
      (∀ T : Sequent α k, T.weight < S.weight → ∃ F : Form α k, IsSeqUIPFor G T p F) := rfl

theorem lowerSeqUIP_iff {G : SequentSystem k} {S : Sequent α k} {p : α} :
    LowerSeqUIP G S p ↔
      ∀ T : Sequent α k, T.weight < S.weight → ∃ F : Form α k, IsSeqUIPFor G T p F := Iff.rfl

/-- Modal uniform Lyndon interpolation property (MULIP, ). -/
def HasMULIP {α : Type u} {k : LogicKind} (G : SequentSystem k) : Prop :=
  ∀ (S : Sequent α k) (p : α) (pol : Polarity), ∃ F : Form α k,
    LowerSeqULIP G S p pol →
      IsSeqULIPRuleFor G (fun d ↦ d.isModalOrCondLast = true) S p pol F

lemma hasMULIP_def (G : SequentSystem k) :
    HasMULIP (α := α) G =
      (∀ (S : Sequent α k) (p : α) (pol : Polarity), ∃ F : Form α k,
        LowerSeqULIP G S p pol →
          IsSeqULIPRuleFor G (fun d ↦ d.isModalOrCondLast = true) S p pol F) := rfl

theorem hasMULIP_iff {G : SequentSystem k} :
    HasMULIP (α := α) G ↔
      ∀ (S : Sequent α k) (p : α) (pol : Polarity), ∃ F : Form α k,
        LowerSeqULIP G S p pol →
          IsSeqULIPRuleFor G (fun d ↦ d.isModalOrCondLast = true) S p pol F := Iff.rfl

/-- Modal uniform interpolation property (MUIP, ). -/
def HasMUIP {α : Type u} {k : LogicKind} (G : SequentSystem k) : Prop :=
  ∀ (S : Sequent α k) (p : α), ∃ F : Form α k,
    LowerSeqUIP G S p →
      IsSeqUIPRuleFor G (fun d ↦ d.isModalOrCondLast = true) S p F

lemma hasMUIP_def (G : SequentSystem k) :
    HasMUIP (α := α) G =
      (∀ (S : Sequent α k) (p : α), ∃ F : Form α k,
        LowerSeqUIP G S p →
          IsSeqUIPRuleFor G (fun d ↦ d.isModalOrCondLast = true) S p F) := rfl

theorem hasMUIP_iff {G : SequentSystem k} :
    HasMUIP (α := α) G ↔
      ∀ (S : Sequent α k) (p : α), ∃ F : Form α k,
        LowerSeqUIP G S p →
          IsSeqUIPRuleFor G (fun d ↦ d.isModalOrCondLast = true) S p F := Iff.rfl

end Definitions

section Helpers

private lemma comp_singleton_left {α : Type u} {k : LogicKind} (S : Sequent α k) (F : Form α k) :
    S.comp ⟨{F}, 0⟩ = ⟨F ::ₘ S.antecedent, S.succedent⟩ :=
  Sequent.ext (by simp only [Sequent.comp_antecedent]; rw [add_comm, Multiset.singleton_add])
    (by simp)

private lemma comp_singleton_right {α : Type u} {k : LogicKind} (T : Sequent α k) (F : Form α k) :
    T.comp ⟨0, {F}⟩ = ⟨T.antecedent, F ::ₘ T.succedent⟩ :=
  Sequent.ext (by simp)
    (by simp only [Sequent.comp_succedent]; rw [add_comm, Multiset.singleton_add])

private lemma mem_add_of_cons_eq {β : Type*} {x : β} {Γ' A B : Multiset β}
    (h : x ::ₘ Γ' = A + B) : x ∈ A ∨ x ∈ B :=
  Multiset.mem_add.mp (h ▸ Multiset.mem_cons_self x Γ')

private lemma multiset_cons_eq_add_left {β : Type*} [DecidableEq β] {x : β}
    {Γ' A B : Multiset β} (h : x ::ₘ Γ' = A + B) (hx : x ∈ A) : Γ' = A.erase x + B := by
  rw [← Multiset.cons_erase hx, Multiset.cons_add] at h
  exact (Multiset.cons_inj_right x).mp h

private lemma multiset_cons_eq_add_right {β : Type*} [DecidableEq β] {x : β}
    {Γ' A B : Multiset β} (h : x ::ₘ Γ' = A + B) (hx : x ∈ B) : Γ' = A + B.erase x := by
  rw [← Multiset.cons_erase hx, Multiset.add_cons] at h
  exact (Multiset.cons_inj_right x).mp h

private lemma lt_one_add (a : ℕ) : a < 1 + a := by omega
private lemma lt_one_add_max_left (a b : ℕ) : a < 1 + max a b := by omega
private lemma lt_one_add_max_right (a b : ℕ) : b < 1 + max a b := by omega

end Helpers

/-! ### Axiom Interpolants (`Lemma \ref{Axiom}`) -/

section AxiomInterpolant

variable {α : Type u} {k : LogicKind}

/-- Uniform $\forall_p^{\circ}$-interpolant $\forall_{\mathcal{A}, p}^{\circ} S$ of `S` with
respect to the axiom rules. -/
noncomputable def forallAx (G : SequentSystem k) (S : Sequent α k) (p : α) (pol : Polarity) :
    Form α k := by
  classical
  exact if SequentProves G S then Form.top else
    Form.disjList
      (S.succedent.toList.filter (fun ψ ↦ decide (ψ.PolFree pol p)) ++
        (S.antecedent.toList.filter (fun φ ↦ decide (φ.PolFree pol.dual p))).map Form.neg)

lemma forallAx_def (G : SequentSystem k) (S : Sequent α k) (p : α) (pol : Polarity) :
    forallAx G S p pol = by
      classical
      exact if SequentProves G S then Form.top else
        Form.disjList
          (S.succedent.toList.filter (fun ψ ↦ decide (ψ.PolFree pol p)) ++
            (S.antecedent.toList.filter (fun φ ↦ decide (φ.PolFree pol.dual p))).map Form.neg) :=
  rfl

theorem forallAx_of_proves {G : SequentSystem k} {S : Sequent α k} (p : α) (pol : Polarity)
    (h : SequentProves G S) : forallAx G S p pol = Form.top := by
  classical
  rw [forallAx_def, ite_eq_left_iff]; exact fun hn ↦ absurd h hn

theorem forallAx_of_not_proves {G : SequentSystem k} {S : Sequent α k} (p : α) (pol : Polarity)
    (h : ¬ SequentProves G S) :
    forallAx G S p pol = by
      classical
      exact Form.disjList
        (S.succedent.toList.filter (fun ψ ↦ decide (ψ.PolFree pol p)) ++
          (S.antecedent.toList.filter (fun φ ↦ decide (φ.PolFree pol.dual p))).map Form.neg) := by
  classical
  rw [forallAx_def, ite_eq_right_iff]; exact fun hp ↦ absurd hp h

/-- Uniform $\forall_p$-interpolant $\forall_{\mathcal{A}, p} S$ of `S` with respect to the
axiom rules. -/
noncomputable def forallAxUIP (G : SequentSystem k) (S : Sequent α k) (p : α) : Form α k := by
  classical
  exact if SequentProves G S then Form.top else
    Form.disjList
      (S.succedent.toList.filter (fun ψ ↦ decide (ψ.VarFree p)) ++
        (S.antecedent.toList.filter (fun φ ↦ decide (φ.VarFree p))).map Form.neg)

lemma forallAxUIP_def (G : SequentSystem k) (S : Sequent α k) (p : α) :
    forallAxUIP G S p = by
      classical
      exact if SequentProves G S then Form.top else
        Form.disjList
          (S.succedent.toList.filter (fun ψ ↦ decide (ψ.VarFree p)) ++
            (S.antecedent.toList.filter (fun φ ↦ decide (φ.VarFree p))).map Form.neg) :=
  rfl

theorem forallAxUIP_of_proves {G : SequentSystem k} {S : Sequent α k} (p : α)
    (h : SequentProves G S) : forallAxUIP G S p = Form.top := by
  classical
  rw [forallAxUIP_def, ite_eq_left_iff]; exact fun hn ↦ absurd h hn

theorem forallAxUIP_of_not_proves {G : SequentSystem k} {S : Sequent α k} (p : α)
    (h : ¬ SequentProves G S) :
    forallAxUIP G S p = by
      classical
      exact Form.disjList
        (S.succedent.toList.filter (fun ψ ↦ decide (ψ.VarFree p)) ++
          (S.antecedent.toList.filter (fun φ ↦ decide (φ.VarFree p))).map Form.neg) := by
  classical
  rw [forallAxUIP_def, ite_eq_right_iff]; exact fun hp ↦ absurd hp h

private lemma forallAx_proves_left_aux {G : SequentSystem k} {S : Sequent α k}
    (P_suc P_ant : Form α k → Prop) :
    SequentProves G (S.comp ⟨{(by
      classical
      exact Form.disjList
        (S.succedent.toList.filter (fun ψ ↦ decide (P_suc ψ)) ++
          (S.antecedent.toList.filter (fun φ ↦ decide (P_ant φ))).map Form.neg))}, 0⟩) := by
  classical
  rw [comp_singleton_left]
  refine SequentProves.disjList_left ?_
  intro χ hχ
  rw [List.mem_append] at hχ
  rcases hχ with hχ | hχ
  · rw [List.mem_filter, Multiset.mem_toList] at hχ
    rw [← Multiset.cons_erase hχ.1]
    exact SequentProves.id_form χ S.antecedent (S.succedent.erase χ)
  · rw [List.mem_map] at hχ
    rcases hχ with ⟨φ, hφ, rfl⟩
    rw [List.mem_filter, Multiset.mem_toList] at hφ
    refine SequentProves.neg_left ?_
    have hid := SequentProves.id_form (G := G) φ (S.antecedent.erase φ) S.succedent
    rwa [Multiset.cons_erase hφ.1] at hid

private lemma forallAx_axiom_rule_aux {G : SequentSystem k} {S T : Sequent α k}
    (hnot : ¬ SequentProves G S) (P_suc P_ant : Form α k → Prop)
    (hT : (∀ φ ∈ T.antecedent, P_suc φ) ∧ (∀ ψ ∈ T.succedent, P_ant ψ))
    (hd : ∃ d : SequentDeriv G (S.comp T), d.isAxiomLast = true) :
    SequentProves G (T.comp ⟨0, {(by
      classical
      exact Form.disjList
        (S.succedent.toList.filter (fun ψ ↦ decide (P_suc ψ)) ++
          (S.antecedent.toList.filter (fun φ ↦ decide (P_ant φ))).map Form.neg))}⟩) := by
  classical
  rw [comp_singleton_right]
  obtain ⟨d, hdAx⟩ := hd
  generalize hSq : S.comp T = Sq at d
  have hAnt : Sq.antecedent = S.antecedent + T.antecedent := by
    rw [← hSq, Sequent.comp_antecedent]
  have hSuc : Sq.succedent = S.succedent + T.succedent := by
    rw [← hSq, Sequent.comp_succedent]
  cases d with
  | ax a Γ' Δ' =>
    have hA : Form.atom a ∈ S.antecedent ∨ Form.atom a ∈ T.antecedent := mem_add_of_cons_eq hAnt
    have hD : Form.atom a ∈ S.succedent ∨ Form.atom a ∈ T.succedent := mem_add_of_cons_eq hSuc
    rcases hA with hAS | hAT <;> rcases hD with hDS | hDT
    · exfalso; apply hnot
      have h := SequentProves.ax (G := G) a (S.antecedent.erase (.atom a))
        (S.succedent.erase (.atom a))
      rwa [Multiset.cons_erase hAS, Multiset.cons_erase hDS] at h
    · refine SequentProves.disjList_right_of_mem (φ := (Form.atom a).neg) ?_ ?_
      · exact List.mem_append_right _ (List.mem_map.mpr
          ⟨.atom a, List.mem_filter.mpr ⟨Multiset.mem_toList.mpr hAS,
            decide_eq_true (hT.2 (.atom a) hDT)⟩, rfl⟩)
      · refine SequentProves.neg_right ?_
        rw [← Multiset.cons_erase hDT]
        exact SequentProves.ax a T.antecedent (T.succedent.erase (.atom a))
    · refine SequentProves.disjList_right_of_mem (φ := Form.atom a) ?_ ?_
      · exact List.mem_append_left _ (List.mem_filter.mpr
          ⟨Multiset.mem_toList.mpr hDS, decide_eq_true (hT.1 (.atom a) hAT)⟩)
      · rw [← Multiset.cons_erase hAT]
        exact SequentProves.ax a (T.antecedent.erase (.atom a)) T.succedent
    · rw [← Multiset.cons_erase hAT, ← Multiset.cons_erase hDT, Multiset.cons_swap]
      exact SequentProves.ax a (T.antecedent.erase (.atom a))
        (Form.disjList _ ::ₘ T.succedent.erase (.atom a))
  | botL Γ' Δ' =>
    rcases mem_add_of_cons_eq hAnt with hBS | hBT
    · exfalso; apply hnot
      have h := SequentProves.botL (G := G) (S.antecedent.erase .bot) S.succedent
      rwa [Multiset.cons_erase hBS] at h
    · rw [← Multiset.cons_erase hBT]
      exact SequentProves.botL (T.antecedent.erase .bot) (Form.disjList _ ::ₘ T.succedent)
  | andL | andR | orL | orR | impL | impR | weakL | weakR | ruleE | ruleM | ruleN | ruleMC
  | ruleEC | ruleNW | ruleCE | ruleCM | ruleCMC | ruleCN | ruleCKID | ruleCKCEM | ruleCKCEMID =>
    simp [SequentDeriv.isAxiomLast] at hdAx

/-- `forallAx G S p pol` is a uniform $\forall_p^{\circ}$-interpolant of `S` with respect to
the axiom rules. -/
theorem forallAx_isSeqULIPRuleFor (G : SequentSystem k) (S : Sequent α k) (p : α)
    (pol : Polarity) :
    IsSeqULIPRuleFor G (fun d ↦ d.isAxiomLast = true) S p pol (forallAx G S p pol) := by
  classical
  by_cases hS : SequentProves G S
  · rw [forallAx_of_proves p pol hS]
    refine ⟨Form.polFree_top pol p, fun d a ha ↦ False.elim (by simp at ha),
      SequentProves.weaken hS ⟨{Form.top}, 0⟩, fun T _ _ ↦ ?_⟩
    rw [comp_singleton_right]
    exact SequentProves.top_right T.antecedent T.succedent
  · rw [forallAx_of_not_proves p pol hS]
    refine ⟨?_, ?_, forallAx_proves_left_aux _ _, fun T hT hd ↦ ?_⟩
    · rw [Form.polFree_disjList_iff]
      intro χ hχ
      rw [List.mem_append] at hχ
      rcases hχ with hχ | hχ
      · rw [List.mem_filter, decide_eq_true_eq] at hχ; exact hχ.2
      · rw [List.mem_map] at hχ
        rcases hχ with ⟨φ, hφ, rfl⟩
        rw [List.mem_filter, decide_eq_true_eq] at hφ
        simpa [Form.polFree_neg_iff] using hφ.2
    · intro d a ha
      rw [Form.polVars_disjList] at ha
      rcases ha with ⟨χ, hχ, haχ⟩
      rw [List.mem_append] at hχ
      rcases hχ with hχ | hχ
      · rw [List.mem_filter, Multiset.mem_toList] at hχ
        exact Sequent.mem_polVars_iff.mpr (Or.inr ⟨χ, hχ.1, haχ⟩)
      · rw [List.mem_map] at hχ
        rcases hχ with ⟨φ, hφ, rfl⟩
        rw [List.mem_filter, Multiset.mem_toList] at hφ
        rw [Form.polVars_neg_form] at haχ
        exact Sequent.mem_polVars_iff.mpr (Or.inl ⟨φ, hφ.1, haχ⟩)
    · rw [Sequent.polFree_iff, Polarity.dual_dual] at hT
      exact forallAx_axiom_rule_aux hS (fun ψ ↦ ψ.PolFree pol p) (fun φ ↦ φ.PolFree pol.dual p)
        hT hd

/-- `forallAxUIP G S p` is a uniform $\forall_p$-interpolant of `S` with respect to the axiom
rules. -/
theorem forallAxUIP_isSeqUIPRuleFor (G : SequentSystem k) (S : Sequent α k) (p : α) :
    IsSeqUIPRuleFor G (fun d ↦ d.isAxiomLast = true) S p (forallAxUIP G S p) := by
  classical
  by_cases hS : SequentProves G S
  · rw [forallAxUIP_of_proves p hS]
    refine ⟨Form.varFree_top p, fun a ha ↦ False.elim (by simp at ha),
      SequentProves.weaken hS ⟨{Form.top}, 0⟩, fun T _ _ ↦ ?_⟩
    rw [comp_singleton_right]
    exact SequentProves.top_right T.antecedent T.succedent
  · rw [forallAxUIP_of_not_proves p hS]
    refine ⟨?_, ?_, forallAx_proves_left_aux _ _, fun T hT hd ↦ ?_⟩
    · rw [Form.varFree_disjList_iff]
      intro χ hχ
      rw [List.mem_append] at hχ
      rcases hχ with hχ | hχ
      · rw [List.mem_filter, decide_eq_true_eq] at hχ; exact hχ.2
      · rw [List.mem_map] at hχ
        rcases hχ with ⟨φ, hφ, rfl⟩
        rw [List.mem_filter, decide_eq_true_eq] at hφ
        simpa [Form.varFree_neg_iff] using hφ.2
    · intro a ha
      rw [Form.vars_disjList] at ha
      rcases ha with ⟨χ, hχ, haχ⟩
      rw [List.mem_append] at hχ
      rcases hχ with hχ | hχ
      · rw [List.mem_filter, Multiset.mem_toList] at hχ
        rcases haχ with ha' | ha'
        · exact Or.inl (Sequent.mem_polVars_iff.mpr (Or.inr ⟨χ, hχ.1, ha'⟩))
        · exact Or.inr (Sequent.mem_polVars_iff.mpr (Or.inr ⟨χ, hχ.1, ha'⟩))
      · rw [List.mem_map] at hχ
        rcases hχ with ⟨φ, hφ, rfl⟩
        rw [List.mem_filter, Multiset.mem_toList] at hφ
        rw [Form.vars_neg] at haχ
        rcases haχ with ha' | ha'
        · exact Or.inr (Sequent.mem_polVars_iff.mpr (Or.inl ⟨φ, hφ.1, ha'⟩))
        · exact Or.inl (Sequent.mem_polVars_iff.mpr (Or.inl ⟨φ, hφ.1, ha'⟩))
    · rw [Sequent.varFree_iff] at hT
      exact forallAx_axiom_rule_aux hS (fun ψ ↦ ψ.VarFree p) (fun φ ↦ φ.VarFree p) hT hd

end AxiomInterpolant

/-! ### Backward `G3W` Rule Premise Lists -/

namespace Sequent

section G3WPremises

variable {α : Type u} {k : LogicKind}

/-- Premise sequent lists for backward `G3W` rules applied to an antecedent formula `φ` with
remaining antecedent `Γ` and succedent `Δ`. -/
def g3wLeftPremises (φ : Form α k) (Γ Δ : Multiset (Form α k)) : List (List (Sequent α k)) :=
  match φ with
  | .and ψ₁ ψ₂ => [[⟨Γ, Δ⟩], [⟨ψ₁ ::ₘ ψ₂ ::ₘ Γ, Δ⟩]]
  | .or ψ₁ ψ₂ => [[⟨Γ, Δ⟩], [⟨ψ₁ ::ₘ Γ, Δ⟩, ⟨ψ₂ ::ₘ Γ, Δ⟩]]
  | .imp ψ₁ ψ₂ => [[⟨Γ, Δ⟩], [⟨Γ, ψ₁ ::ₘ Δ⟩, ⟨ψ₂ ::ₘ Γ, Δ⟩]]
  | _ => [[⟨Γ, Δ⟩]]

lemma g3wLeftPremises_def (φ : Form α k) (Γ Δ : Multiset (Form α k)) :
    g3wLeftPremises φ Γ Δ =
      match φ with
      | .and ψ₁ ψ₂ => [[⟨Γ, Δ⟩], [⟨ψ₁ ::ₘ ψ₂ ::ₘ Γ, Δ⟩]]
      | .or ψ₁ ψ₂ => [[⟨Γ, Δ⟩], [⟨ψ₁ ::ₘ Γ, Δ⟩, ⟨ψ₂ ::ₘ Γ, Δ⟩]]
      | .imp ψ₁ ψ₂ => [[⟨Γ, Δ⟩], [⟨Γ, ψ₁ ::ₘ Δ⟩, ⟨ψ₂ ::ₘ Γ, Δ⟩]]
      | _ => [[⟨Γ, Δ⟩]] := rfl

/-- Premise sequent lists for backward `G3W` rules applied to a succedent formula `φ` with
antecedent `Γ` and remaining succedent `Δ`. -/
def g3wRightPremises (φ : Form α k) (Γ Δ : Multiset (Form α k)) : List (List (Sequent α k)) :=
  match φ with
  | .and ψ₁ ψ₂ => [[⟨Γ, Δ⟩], [⟨Γ, ψ₁ ::ₘ Δ⟩, ⟨Γ, ψ₂ ::ₘ Δ⟩]]
  | .or ψ₁ ψ₂ => [[⟨Γ, Δ⟩], [⟨Γ, ψ₁ ::ₘ ψ₂ ::ₘ Δ⟩]]
  | .imp ψ₁ ψ₂ => [[⟨Γ, Δ⟩], [⟨ψ₁ ::ₘ Γ, ψ₂ ::ₘ Δ⟩]]
  | _ => [[⟨Γ, Δ⟩]]

lemma g3wRightPremises_def (φ : Form α k) (Γ Δ : Multiset (Form α k)) :
    g3wRightPremises φ Γ Δ =
      match φ with
      | .and ψ₁ ψ₂ => [[⟨Γ, Δ⟩], [⟨Γ, ψ₁ ::ₘ Δ⟩, ⟨Γ, ψ₂ ::ₘ Δ⟩]]
      | .or ψ₁ ψ₂ => [[⟨Γ, Δ⟩], [⟨Γ, ψ₁ ::ₘ ψ₂ ::ₘ Δ⟩]]
      | .imp ψ₁ ψ₂ => [[⟨Γ, Δ⟩], [⟨ψ₁ ::ₘ Γ, ψ₂ ::ₘ Δ⟩]]
      | _ => [[⟨Γ, Δ⟩]] := rfl

/-- Explicit finite list of backward `G3W`-rule premise lists for `S`. -/
noncomputable def g3wPremises (S : Sequent α k) : List (List (Sequent α k)) := by
  classical
  exact (S.antecedent.toList.flatMap fun φ ↦
      g3wLeftPremises φ (S.antecedent.erase φ) S.succedent) ++
    (S.succedent.toList.flatMap fun φ ↦
      g3wRightPremises φ S.antecedent (S.succedent.erase φ))

lemma g3wPremises_def (S : Sequent α k) :
    S.g3wPremises = by
      classical
      exact (S.antecedent.toList.flatMap fun φ ↦
          g3wLeftPremises φ (S.antecedent.erase φ) S.succedent) ++
        (S.succedent.toList.flatMap fun φ ↦
          g3wRightPremises φ S.antecedent (S.succedent.erase φ)) := rfl

private lemma mem_g3wLeftPremises_base (φ : Form α k) (Γ Δ : Multiset (Form α k)) :
    [⟨Γ, Δ⟩] ∈ g3wLeftPremises φ Γ Δ := by cases φ <;> simp [g3wLeftPremises]

private lemma mem_g3wRightPremises_base (φ : Form α k) (Γ Δ : Multiset (Form α k)) :
    [⟨Γ, Δ⟩] ∈ g3wRightPremises φ Γ Δ := by cases φ <;> simp [g3wRightPremises]

theorem weakL_mem_g3wPremises {S : Sequent α k} {φ : Form α k} {Γ₀ : Multiset (Form α k)}
    (h : S.antecedent = φ ::ₘ Γ₀) : [⟨Γ₀, S.succedent⟩] ∈ S.g3wPremises := by
  classical
  rw [g3wPremises_def]
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨φ, by simp [h], ?_⟩)
  simp [h, mem_g3wLeftPremises_base]

theorem andL_mem_g3wPremises {S : Sequent α k} {ψ₁ ψ₂ : Form α k} {Γ₀ : Multiset (Form α k)}
    (h : S.antecedent = ψ₁.and ψ₂ ::ₘ Γ₀) :
    [⟨ψ₁ ::ₘ ψ₂ ::ₘ Γ₀, S.succedent⟩] ∈ S.g3wPremises := by
  classical
  rw [g3wPremises_def]
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨ψ₁.and ψ₂, by simp [h], ?_⟩)
  simp [h, g3wLeftPremises]

theorem orL_mem_g3wPremises {S : Sequent α k} {ψ₁ ψ₂ : Form α k} {Γ₀ : Multiset (Form α k)}
    (h : S.antecedent = ψ₁.or ψ₂ ::ₘ Γ₀) :
    [⟨ψ₁ ::ₘ Γ₀, S.succedent⟩, ⟨ψ₂ ::ₘ Γ₀, S.succedent⟩] ∈ S.g3wPremises := by
  classical
  rw [g3wPremises_def]
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨ψ₁.or ψ₂, by simp [h], ?_⟩)
  simp [h, g3wLeftPremises]

theorem impL_mem_g3wPremises {S : Sequent α k} {ψ₁ ψ₂ : Form α k} {Γ₀ : Multiset (Form α k)}
    (h : S.antecedent = ψ₁.imp ψ₂ ::ₘ Γ₀) :
    [⟨Γ₀, ψ₁ ::ₘ S.succedent⟩, ⟨ψ₂ ::ₘ Γ₀, S.succedent⟩] ∈ S.g3wPremises := by
  classical
  rw [g3wPremises_def]
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨ψ₁.imp ψ₂, by simp [h], ?_⟩)
  simp [h, g3wLeftPremises]

theorem weakR_mem_g3wPremises {S : Sequent α k} {φ : Form α k} {Δ₀ : Multiset (Form α k)}
    (h : S.succedent = φ ::ₘ Δ₀) : [⟨S.antecedent, Δ₀⟩] ∈ S.g3wPremises := by
  classical
  rw [g3wPremises_def]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨φ, by simp [h], ?_⟩)
  simp [h, mem_g3wRightPremises_base]

theorem andR_mem_g3wPremises {S : Sequent α k} {ψ₁ ψ₂ : Form α k} {Δ₀ : Multiset (Form α k)}
    (h : S.succedent = ψ₁.and ψ₂ ::ₘ Δ₀) :
    [⟨S.antecedent, ψ₁ ::ₘ Δ₀⟩, ⟨S.antecedent, ψ₂ ::ₘ Δ₀⟩] ∈ S.g3wPremises := by
  classical
  rw [g3wPremises_def]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨ψ₁.and ψ₂, by simp [h], ?_⟩)
  simp [h, g3wRightPremises]

theorem orR_mem_g3wPremises {S : Sequent α k} {ψ₁ ψ₂ : Form α k} {Δ₀ : Multiset (Form α k)}
    (h : S.succedent = ψ₁.or ψ₂ ::ₘ Δ₀) :
    [⟨S.antecedent, ψ₁ ::ₘ ψ₂ ::ₘ Δ₀⟩] ∈ S.g3wPremises := by
  classical
  rw [g3wPremises_def]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨ψ₁.or ψ₂, by simp [h], ?_⟩)
  simp [h, g3wRightPremises]

theorem impR_mem_g3wPremises {S : Sequent α k} {ψ₁ ψ₂ : Form α k} {Δ₀ : Multiset (Form α k)}
    (h : S.succedent = ψ₁.imp ψ₂ ::ₘ Δ₀) :
    [⟨ψ₁ ::ₘ S.antecedent, ψ₂ ::ₘ Δ₀⟩] ∈ S.g3wPremises := by
  classical
  rw [g3wPremises_def]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨ψ₁.imp ψ₂, by simp [h], ?_⟩)
  simp [h, g3wRightPremises]

private lemma g3wLeftPremises_weight_lt {φ : Form α k} {Γ Δ : Multiset (Form α k)}
    {ps : List (Sequent α k)} (hps : ps ∈ g3wLeftPremises φ Γ Δ) {T : Sequent α k} (hT : T ∈ ps) :
    T.weight < (Sequent.mk (φ ::ₘ Γ) Δ).weight := by
  have hbase : (Sequent.mk Γ Δ).weight < (Sequent.mk (φ ::ₘ Γ) Δ).weight := by
    have h1 : 1 ≤ φ.weight := Form.one_le_weight φ
    simp; omega
  cases φ with
  | and ψ₁ ψ₂ =>
    simp only [g3wLeftPremises, List.mem_cons, List.not_mem_nil, or_false] at hps
    rcases hps with rfl | rfl
    · simp only [List.mem_singleton] at hT; exact hT ▸ hbase
    · simp only [List.mem_singleton] at hT; subst hT; simp; omega
  | or ψ₁ ψ₂ =>
    simp only [g3wLeftPremises, List.mem_cons, List.not_mem_nil, or_false] at hps
    rcases hps with rfl | rfl
    · simp only [List.mem_singleton] at hT; exact hT ▸ hbase
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl <;> simp <;> omega
  | imp ψ₁ ψ₂ =>
    simp only [g3wLeftPremises, List.mem_cons, List.not_mem_nil, or_false] at hps
    rcases hps with rfl | rfl
    · simp only [List.mem_singleton] at hT; exact hT ▸ hbase
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl <;> simp <;> omega
  | atom _ | bot | box _ | cond _ _ =>
    simp only [g3wLeftPremises, List.mem_singleton] at hps
    subst hps; simp only [List.mem_singleton] at hT; exact hT ▸ hbase

private lemma g3wRightPremises_weight_lt {φ : Form α k} {Γ Δ : Multiset (Form α k)}
    {ps : List (Sequent α k)} (hps : ps ∈ g3wRightPremises φ Γ Δ) {T : Sequent α k} (hT : T ∈ ps) :
    T.weight < (Sequent.mk Γ (φ ::ₘ Δ)).weight := by
  have hbase : (Sequent.mk Γ Δ).weight < (Sequent.mk Γ (φ ::ₘ Δ)).weight := by
    have h1 : 1 ≤ φ.weight := Form.one_le_weight φ
    simp; omega
  cases φ with
  | and ψ₁ ψ₂ =>
    simp only [g3wRightPremises, List.mem_cons, List.not_mem_nil, or_false] at hps
    rcases hps with rfl | rfl
    · simp only [List.mem_singleton] at hT; exact hT ▸ hbase
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl <;> simp <;> omega
  | or ψ₁ ψ₂ =>
    simp only [g3wRightPremises, List.mem_cons, List.not_mem_nil, or_false] at hps
    rcases hps with rfl | rfl
    · simp only [List.mem_singleton] at hT; exact hT ▸ hbase
    · simp only [List.mem_singleton] at hT; subst hT; simp; omega
  | imp ψ₁ ψ₂ =>
    simp only [g3wRightPremises, List.mem_cons, List.not_mem_nil, or_false] at hps
    rcases hps with rfl | rfl
    · simp only [List.mem_singleton] at hT; exact hT ▸ hbase
    · simp only [List.mem_singleton] at hT; subst hT; simp; omega
  | atom _ | bot | box _ | cond _ _ =>
    simp only [g3wRightPremises, List.mem_singleton] at hps
    subst hps; simp only [List.mem_singleton] at hT; exact hT ▸ hbase

/-- Every backward `G3W` premise of `S` has strictly smaller weight than `S`. -/
theorem g3wPremises_weight_lt {S : Sequent α k} {ps : List (Sequent α k)}
    (hps : ps ∈ S.g3wPremises) {T : Sequent α k} (hT : T ∈ ps) : T.weight < S.weight := by
  classical
  rw [g3wPremises_def, List.mem_append] at hps
  rcases hps with hps | hps
  · rw [List.mem_flatMap] at hps
    rcases hps with ⟨φ, hφ, hps⟩
    rw [Multiset.mem_toList] at hφ
    have hlt := g3wLeftPremises_weight_lt hps hT
    rwa [Multiset.cons_erase hφ] at hlt
  · rw [List.mem_flatMap] at hps
    rcases hps with ⟨φ, hφ, hps⟩
    rw [Multiset.mem_toList] at hφ
    have hlt := g3wRightPremises_weight_lt hps hT
    rwa [Multiset.cons_erase hφ] at hlt

private lemma g3wLeftPremises_polVars_subset {φ : Form α k} {Γ Δ : Multiset (Form α k)}
    {ps : List (Sequent α k)} (hps : ps ∈ g3wLeftPremises φ Γ Δ) {T : Sequent α k} (hT : T ∈ ps)
    (d : Polarity) : T.polVars d ⊆ (Sequent.mk (φ ::ₘ Γ) Δ).polVars d := by
  intro a ha
  rw [mem_polVars_iff] at ha ⊢
  have drop_base : T = ⟨Γ, Δ⟩ →
      (∃ χ ∈ φ ::ₘ Γ, a ∈ χ.polVars d.dual) ∨ ∃ ψ ∈ Δ, a ∈ ψ.polVars d := by
    rintro rfl
    rcases ha with ⟨χ, hχ, ha⟩ | ⟨ψ, hψ, ha⟩
    · exact Or.inl ⟨χ, Multiset.mem_cons_of_mem hχ, ha⟩
    · exact Or.inr ⟨ψ, hψ, ha⟩
  cases φ with
  | and ψ₁ ψ₂ =>
    rcases (by simpa [g3wLeftPremises] using hps :
        ps = [⟨Γ, Δ⟩] ∨ ps = [⟨ψ₁ ::ₘ ψ₂ ::ₘ Γ, Δ⟩]) with rfl | rfl
    · exact drop_base (by simpa using hT)
    · have hTeq : T = ⟨ψ₁ ::ₘ ψ₂ ::ₘ Γ, Δ⟩ := by simpa using hT
      subst hTeq
      rcases ha with ⟨χ, hχ, ha⟩ | ⟨ψ, hψ, ha⟩
      · simp only [Multiset.mem_cons] at hχ
        rcases hχ with h | h | h
        · exact Or.inl ⟨ψ₁.and ψ₂, Multiset.mem_cons_self _ _, Or.inl (h ▸ ha)⟩
        · exact Or.inl ⟨ψ₁.and ψ₂, Multiset.mem_cons_self _ _, Or.inr (h ▸ ha)⟩
        · exact Or.inl ⟨χ, Multiset.mem_cons_of_mem h, ha⟩
      · exact Or.inr ⟨ψ, hψ, ha⟩
  | or ψ₁ ψ₂ =>
    rcases (by simpa [g3wLeftPremises] using hps :
        ps = [⟨Γ, Δ⟩] ∨ ps = [⟨ψ₁ ::ₘ Γ, Δ⟩, ⟨ψ₂ ::ₘ Γ, Δ⟩]) with rfl | rfl
    · exact drop_base (by simpa using hT)
    · rcases (by simpa using hT : T = ⟨ψ₁ ::ₘ Γ, Δ⟩ ∨ T = ⟨ψ₂ ::ₘ Γ, Δ⟩) with rfl | rfl
      · rcases ha with ⟨χ, hχ, ha⟩ | ⟨ψ, hψ, ha⟩
        · rcases Multiset.mem_cons.mp hχ with h | h
          · exact Or.inl ⟨ψ₁.or ψ₂, Multiset.mem_cons_self _ _, Or.inl (h ▸ ha)⟩
          · exact Or.inl ⟨χ, Multiset.mem_cons_of_mem h, ha⟩
        · exact Or.inr ⟨ψ, hψ, ha⟩
      · rcases ha with ⟨χ, hχ, ha⟩ | ⟨ψ, hψ, ha⟩
        · rcases Multiset.mem_cons.mp hχ with h | h
          · exact Or.inl ⟨ψ₁.or ψ₂, Multiset.mem_cons_self _ _, Or.inr (h ▸ ha)⟩
          · exact Or.inl ⟨χ, Multiset.mem_cons_of_mem h, ha⟩
        · exact Or.inr ⟨ψ, hψ, ha⟩
  | imp ψ₁ ψ₂ =>
    rcases (by simpa [g3wLeftPremises] using hps :
        ps = [⟨Γ, Δ⟩] ∨ ps = [⟨Γ, ψ₁ ::ₘ Δ⟩, ⟨ψ₂ ::ₘ Γ, Δ⟩]) with rfl | rfl
    · exact drop_base (by simpa using hT)
    · rcases (by simpa using hT : T = ⟨Γ, ψ₁ ::ₘ Δ⟩ ∨ T = ⟨ψ₂ ::ₘ Γ, Δ⟩) with rfl | rfl
      · rcases ha with ⟨χ, hχ, ha⟩ | ⟨ψ, hψ, ha⟩
        · exact Or.inl ⟨χ, Multiset.mem_cons_of_mem hχ, ha⟩
        · rcases Multiset.mem_cons.mp hψ with h | h
          · refine Or.inl ⟨ψ₁.imp ψ₂, Multiset.mem_cons_self _ _, ?_⟩
            rw [Form.polVars_imp, Polarity.dual_dual]; exact Or.inl (h ▸ ha)
          · exact Or.inr ⟨ψ, h, ha⟩
      · rcases ha with ⟨χ, hχ, ha⟩ | ⟨ψ, hψ, ha⟩
        · rcases Multiset.mem_cons.mp hχ with h | h
          · exact Or.inl ⟨ψ₁.imp ψ₂, Multiset.mem_cons_self _ _, Or.inr (h ▸ ha)⟩
          · exact Or.inl ⟨χ, Multiset.mem_cons_of_mem h, ha⟩
        · exact Or.inr ⟨ψ, hψ, ha⟩
  | atom _ | bot | box _ | cond _ _ =>
    have hps' : ps = [⟨Γ, Δ⟩] := by simpa [g3wLeftPremises] using hps
    subst hps'; exact drop_base (by simpa using hT)

private lemma g3wRightPremises_polVars_subset {φ : Form α k} {Γ Δ : Multiset (Form α k)}
    {ps : List (Sequent α k)} (hps : ps ∈ g3wRightPremises φ Γ Δ) {T : Sequent α k} (hT : T ∈ ps)
    (d : Polarity) : T.polVars d ⊆ (Sequent.mk Γ (φ ::ₘ Δ)).polVars d := by
  intro a ha
  rw [mem_polVars_iff] at ha ⊢
  have drop_base : T = ⟨Γ, Δ⟩ →
      (∃ χ ∈ Γ, a ∈ χ.polVars d.dual) ∨ ∃ ψ ∈ φ ::ₘ Δ, a ∈ ψ.polVars d := by
    rintro rfl
    rcases ha with ⟨χ, hχ, ha⟩ | ⟨ψ, hψ, ha⟩
    · exact Or.inl ⟨χ, hχ, ha⟩
    · exact Or.inr ⟨ψ, Multiset.mem_cons_of_mem hψ, ha⟩
  cases φ with
  | and ψ₁ ψ₂ =>
    rcases (by simpa [g3wRightPremises] using hps :
        ps = [⟨Γ, Δ⟩] ∨ ps = [⟨Γ, ψ₁ ::ₘ Δ⟩, ⟨Γ, ψ₂ ::ₘ Δ⟩]) with rfl | rfl
    · exact drop_base (by simpa using hT)
    · rcases (by simpa using hT : T = ⟨Γ, ψ₁ ::ₘ Δ⟩ ∨ T = ⟨Γ, ψ₂ ::ₘ Δ⟩) with rfl | rfl
      · rcases ha with ⟨χ, hχ, ha⟩ | ⟨ψ, hψ, ha⟩
        · exact Or.inl ⟨χ, hχ, ha⟩
        · rcases Multiset.mem_cons.mp hψ with h | h
          · exact Or.inr ⟨ψ₁.and ψ₂, Multiset.mem_cons_self _ _, Or.inl (h ▸ ha)⟩
          · exact Or.inr ⟨ψ, Multiset.mem_cons_of_mem h, ha⟩
      · rcases ha with ⟨χ, hχ, ha⟩ | ⟨ψ, hψ, ha⟩
        · exact Or.inl ⟨χ, hχ, ha⟩
        · rcases Multiset.mem_cons.mp hψ with h | h
          · exact Or.inr ⟨ψ₁.and ψ₂, Multiset.mem_cons_self _ _, Or.inr (h ▸ ha)⟩
          · exact Or.inr ⟨ψ, Multiset.mem_cons_of_mem h, ha⟩
  | or ψ₁ ψ₂ =>
    rcases (by simpa [g3wRightPremises] using hps :
        ps = [⟨Γ, Δ⟩] ∨ ps = [⟨Γ, ψ₁ ::ₘ ψ₂ ::ₘ Δ⟩]) with rfl | rfl
    · exact drop_base (by simpa using hT)
    · have hTeq : T = ⟨Γ, ψ₁ ::ₘ ψ₂ ::ₘ Δ⟩ := by simpa using hT
      subst hTeq
      rcases ha with ⟨χ, hχ, ha⟩ | ⟨ψ, hψ, ha⟩
      · exact Or.inl ⟨χ, hχ, ha⟩
      · simp only [Multiset.mem_cons] at hψ
        rcases hψ with h | h | h
        · exact Or.inr ⟨ψ₁.or ψ₂, Multiset.mem_cons_self _ _, Or.inl (h ▸ ha)⟩
        · exact Or.inr ⟨ψ₁.or ψ₂, Multiset.mem_cons_self _ _, Or.inr (h ▸ ha)⟩
        · exact Or.inr ⟨ψ, Multiset.mem_cons_of_mem h, ha⟩
  | imp ψ₁ ψ₂ =>
    rcases (by simpa [g3wRightPremises] using hps :
        ps = [⟨Γ, Δ⟩] ∨ ps = [⟨ψ₁ ::ₘ Γ, ψ₂ ::ₘ Δ⟩]) with rfl | rfl
    · exact drop_base (by simpa using hT)
    · have hTeq : T = ⟨ψ₁ ::ₘ Γ, ψ₂ ::ₘ Δ⟩ := by simpa using hT
      subst hTeq
      rcases ha with ⟨χ, hχ, ha⟩ | ⟨ψ, hψ, ha⟩
      · rcases Multiset.mem_cons.mp hχ with h | h
        · exact Or.inr ⟨ψ₁.imp ψ₂, Multiset.mem_cons_self _ _, Or.inl (h ▸ ha)⟩
        · exact Or.inl ⟨χ, h, ha⟩
      · rcases Multiset.mem_cons.mp hψ with h | h
        · exact Or.inr ⟨ψ₁.imp ψ₂, Multiset.mem_cons_self _ _, Or.inr (h ▸ ha)⟩
        · exact Or.inr ⟨ψ, Multiset.mem_cons_of_mem h, ha⟩
  | atom _ | bot | box _ | cond _ _ =>
    have hps' : ps = [⟨Γ, Δ⟩] := by simpa [g3wRightPremises] using hps
    subst hps'; exact drop_base (by simpa using hT)

/-- Every backward `G3W` premise of `S` preserves polarity-indexed variable sets
($V^{\dagger}(S_i) \subseteq V^{\dagger}(S)$). -/
theorem g3wPremises_polVars_subset {S : Sequent α k} {ps : List (Sequent α k)}
    (hps : ps ∈ S.g3wPremises) {T : Sequent α k} (hT : T ∈ ps) (d : Polarity) :
    T.polVars d ⊆ S.polVars d := by
  classical
  rw [g3wPremises_def, List.mem_append] at hps
  rcases hps with hps | hps
  · rw [List.mem_flatMap] at hps
    rcases hps with ⟨φ, hφ, hps⟩
    rw [Multiset.mem_toList] at hφ
    have hsub := g3wLeftPremises_polVars_subset hps hT d
    rwa [Multiset.cons_erase hφ] at hsub
  · rw [List.mem_flatMap] at hps
    rcases hps with ⟨φ, hφ, hps⟩
    rw [Multiset.mem_toList] at hφ
    have hsub := g3wRightPremises_polVars_subset hps hT d
    rwa [Multiset.cons_erase hφ] at hsub

/-- Every backward `G3W` premise of `S` preserves total variable sets ($V(S_i) \subseteq V(S)$). -/
theorem g3wPremises_vars_subset {S : Sequent α k} {ps : List (Sequent α k)}
    (hps : ps ∈ S.g3wPremises) {T : Sequent α k} (hT : T ∈ ps) : T.vars ⊆ S.vars := by
  rintro a (ha | ha)
  · exact Or.inl (g3wPremises_polVars_subset hps hT .pos ha)
  · exact Or.inr (g3wPremises_polVars_subset hps hT .neg ha)

private lemma proves_conjList_unary {G : SequentSystem k} {S S₁ : Sequent α k}
    {f : Sequent α k → Form α k} (h : SequentProves G ⟨f S₁ ::ₘ S.antecedent, S.succedent⟩) :
    SequentProves G (S.comp ⟨{Form.conjList ([S₁].map f)}, 0⟩) := by
  rw [comp_singleton_left]
  refine SequentProves.conjList_left ?_
  simpa using h

private lemma proves_conjList_binary {G : SequentSystem k} {S S₁ S₂ : Sequent α k}
    {f : Sequent α k → Form α k}
    (h : SequentProves G ⟨f S₁ ::ₘ f S₂ ::ₘ S.antecedent, S.succedent⟩) :
    SequentProves G (S.comp ⟨{Form.conjList ([S₁, S₂].map f)}, 0⟩) := by
  rw [comp_singleton_left]
  refine SequentProves.conjList_left ?_
  rwa [show Multiset.ofList ([S₁, S₂].map f) + S.antecedent = f S₁ ::ₘ f S₂ ::ₘ S.antecedent by
    simp only [List.map_cons, List.map_nil, ← Multiset.cons_coe, Multiset.coe_nil,
      Multiset.cons_add, Multiset.zero_add]]

private lemma g3wLeftPremises_proves_conjList {G : SequentSystem k} (hW : G.hasWeakening = true)
    {φ : Form α k} {Γ Δ : Multiset (Form α k)} {ps : List (Sequent α k)}
    (hps : ps ∈ g3wLeftPremises φ Γ Δ) (f : Sequent α k → Form α k)
    (hprem : ∀ T ∈ ps, SequentProves G (T.comp ⟨{f T}, 0⟩)) :
    SequentProves G ((Sequent.mk (φ ::ₘ Γ) Δ).comp ⟨{Form.conjList (ps.map f)}, 0⟩) := by
  have base_case : ps = [⟨Γ, Δ⟩] →
      SequentProves G ((Sequent.mk (φ ::ₘ Γ) Δ).comp ⟨{Form.conjList (ps.map f)}, 0⟩) := by
    rintro rfl
    refine proves_conjList_unary ?_
    have h1 := hprem ⟨Γ, Δ⟩ (by simp)
    rw [comp_singleton_left] at h1
    dsimp only at h1 ⊢
    rw [Multiset.cons_swap]
    exact SequentProves.weakL hW φ h1
  cases φ with
  | and ψ₁ ψ₂ =>
    simp only [g3wLeftPremises, List.mem_cons, List.not_mem_nil, or_false] at hps
    rcases hps with rfl | rfl
    · exact base_case rfl
    · refine proves_conjList_unary ?_
      have h1 := hprem ⟨ψ₁ ::ₘ ψ₂ ::ₘ Γ, Δ⟩ (by simp)
      rw [comp_singleton_left] at h1
      dsimp only at h1 ⊢
      rw [Multiset.cons_swap, Multiset.cons_swap (f _) ψ₂ Γ] at h1
      rw [Multiset.cons_swap]
      exact SequentProves.andL h1
  | or ψ₁ ψ₂ =>
    simp only [g3wLeftPremises, List.mem_cons, List.not_mem_nil, or_false] at hps
    rcases hps with rfl | rfl
    · exact base_case rfl
    · refine proves_conjList_binary ?_
      have h1 := hprem ⟨ψ₁ ::ₘ Γ, Δ⟩ (by simp)
      have h2 := hprem ⟨ψ₂ ::ₘ Γ, Δ⟩ (by simp)
      rw [comp_singleton_left] at h1 h2
      dsimp only at h1 h2 ⊢
      have h1' := SequentProves.weaken_cons_left (f ⟨ψ₂ ::ₘ Γ, Δ⟩) h1
      have h2' := SequentProves.weaken_cons_left (f ⟨ψ₁ ::ₘ Γ, Δ⟩) h2
      rw [Multiset.cons_swap (f _) (f _)] at h1'
      rw [Multiset.cons_swap (f _) ψ₁ Γ, Multiset.cons_swap (f _) ψ₁ (f _ ::ₘ Γ)] at h1'
      rw [Multiset.cons_swap (f _) ψ₂ Γ, Multiset.cons_swap (f _) ψ₂ (f _ ::ₘ Γ)] at h2'
      have hres := SequentProves.orL h1' h2'
      rwa [Multiset.cons_swap (f _) (ψ₁.or ψ₂), Multiset.cons_swap (f _) (ψ₁.or ψ₂)]
  | imp ψ₁ ψ₂ =>
    simp only [g3wLeftPremises, List.mem_cons, List.not_mem_nil, or_false] at hps
    rcases hps with rfl | rfl
    · exact base_case rfl
    · refine proves_conjList_binary ?_
      have h1 := hprem ⟨Γ, ψ₁ ::ₘ Δ⟩ (by simp)
      have h2 := hprem ⟨ψ₂ ::ₘ Γ, Δ⟩ (by simp)
      rw [comp_singleton_left] at h1 h2
      dsimp only at h1 h2 ⊢
      have h1' := SequentProves.weaken_cons_left (f ⟨ψ₂ ::ₘ Γ, Δ⟩) h1
      have h2' := SequentProves.weaken_cons_left (f ⟨Γ, ψ₁ ::ₘ Δ⟩) h2
      rw [Multiset.cons_swap] at h1'
      rw [Multiset.cons_swap (f _) ψ₂ Γ, Multiset.cons_swap (f _) ψ₂ (f _ ::ₘ Γ)] at h2'
      have hres := SequentProves.impL h1' h2'
      rwa [Multiset.cons_swap (f _) (ψ₁.imp ψ₂), Multiset.cons_swap (f _) (ψ₁.imp ψ₂)]
  | atom _ | bot | box _ | cond _ _ =>
    simp only [g3wLeftPremises, List.mem_singleton] at hps
    exact base_case hps

private lemma g3wRightPremises_proves_conjList {G : SequentSystem k} (hW : G.hasWeakening = true)
    {φ : Form α k} {Γ Δ : Multiset (Form α k)} {ps : List (Sequent α k)}
    (hps : ps ∈ g3wRightPremises φ Γ Δ) (f : Sequent α k → Form α k)
    (hprem : ∀ T ∈ ps, SequentProves G (T.comp ⟨{f T}, 0⟩)) :
    SequentProves G ((Sequent.mk Γ (φ ::ₘ Δ)).comp ⟨{Form.conjList (ps.map f)}, 0⟩) := by
  have base_case : ps = [⟨Γ, Δ⟩] →
      SequentProves G ((Sequent.mk Γ (φ ::ₘ Δ)).comp ⟨{Form.conjList (ps.map f)}, 0⟩) := by
    rintro rfl
    refine proves_conjList_unary ?_
    have h1 := hprem ⟨Γ, Δ⟩ (by simp)
    rw [comp_singleton_left] at h1
    dsimp only at h1 ⊢
    exact SequentProves.weakR hW φ h1
  cases φ with
  | and ψ₁ ψ₂ =>
    simp only [g3wRightPremises, List.mem_cons, List.not_mem_nil, or_false] at hps
    rcases hps with rfl | rfl
    · exact base_case rfl
    · refine proves_conjList_binary ?_
      have h1 := hprem ⟨Γ, ψ₁ ::ₘ Δ⟩ (by simp)
      have h2 := hprem ⟨Γ, ψ₂ ::ₘ Δ⟩ (by simp)
      rw [comp_singleton_left] at h1 h2
      dsimp only at h1 h2 ⊢
      have h1' := SequentProves.weaken_cons_left (f ⟨Γ, ψ₂ ::ₘ Δ⟩) h1
      have h2' := SequentProves.weaken_cons_left (f ⟨Γ, ψ₁ ::ₘ Δ⟩) h2
      rw [Multiset.cons_swap] at h1'
      exact SequentProves.andR h1' h2'
  | or ψ₁ ψ₂ =>
    simp only [g3wRightPremises, List.mem_cons, List.not_mem_nil, or_false] at hps
    rcases hps with rfl | rfl
    · exact base_case rfl
    · refine proves_conjList_unary ?_
      have h1 := hprem ⟨Γ, ψ₁ ::ₘ ψ₂ ::ₘ Δ⟩ (by simp)
      rw [comp_singleton_left] at h1
      dsimp only at h1 ⊢
      exact SequentProves.orR h1
  | imp ψ₁ ψ₂ =>
    simp only [g3wRightPremises, List.mem_cons, List.not_mem_nil, or_false] at hps
    rcases hps with rfl | rfl
    · exact base_case rfl
    · refine proves_conjList_unary ?_
      have h1 := hprem ⟨ψ₁ ::ₘ Γ, ψ₂ ::ₘ Δ⟩ (by simp)
      rw [comp_singleton_left] at h1
      dsimp only at h1 ⊢
      rw [Multiset.cons_swap] at h1
      exact SequentProves.impR h1
  | atom _ | bot | box _ | cond _ _ =>
    simp only [g3wRightPremises, List.mem_singleton] at hps
    exact base_case hps

/-- If every premise `T ∈ ps` of a backward `G3W` rule at `S` admits `T, f T ⇒`, then `S` admits
`S, ⋀_{T ∈ ps} f T ⇒`. -/
theorem g3wPremises_proves_conjList {G : SequentSystem k} (hW : G.hasWeakening = true)
    {S : Sequent α k} {ps : List (Sequent α k)} (hps : ps ∈ S.g3wPremises)
    (f : Sequent α k → Form α k)
    (hprem : ∀ T ∈ ps, SequentProves G (T.comp ⟨{f T}, 0⟩)) :
    SequentProves G (S.comp ⟨{Form.conjList (ps.map f)}, 0⟩) := by
  classical
  rw [g3wPremises_def, List.mem_append] at hps
  rcases hps with hps | hps
  · rw [List.mem_flatMap] at hps
    rcases hps with ⟨φ, hφ, hps⟩
    rw [Multiset.mem_toList] at hφ
    have hproves := g3wLeftPremises_proves_conjList hW hps f hprem
    rwa [Multiset.cons_erase hφ] at hproves
  · rw [List.mem_flatMap] at hps
    rcases hps with ⟨φ, hφ, hps⟩
    rw [Multiset.mem_toList] at hφ
    have hproves := g3wRightPremises_proves_conjList hW hps f hprem
    rwa [Multiset.cons_erase hφ] at hproves

end G3WPremises

end Sequent

/-! ### General Argument (`Theorem \ref{GeneralArgument}`) -/

section GeneralArgument

variable {α : Type u} {k : LogicKind}

private def SeqFree (P_ant P_suc : Form α k → Prop) (T : Sequent α k) : Prop :=
  (∀ φ ∈ T.antecedent, P_ant φ) ∧ (∀ ψ ∈ T.succedent, P_suc ψ)

private lemma seqFree_ant_cons {P_ant P_suc : Form α k → Prop} {U : Sequent α k}
    (hU : SeqFree P_ant P_suc U) {φ : Form α k} (h1 : P_ant φ) :
    SeqFree P_ant P_suc ⟨φ ::ₘ U.antecedent, U.succedent⟩ :=
  ⟨fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim (· ▸ h1) (hU.1 χ), hU.2⟩

private lemma seqFree_suc_cons {P_ant P_suc : Form α k → Prop} {U : Sequent α k}
    (hU : SeqFree P_ant P_suc U) {ψ : Form α k} (h1 : P_suc ψ) :
    SeqFree P_ant P_suc ⟨U.antecedent, ψ ::ₘ U.succedent⟩ :=
  ⟨hU.1, fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim (· ▸ h1) (hU.2 χ)⟩

private lemma seqFree_erase_ant {P_ant P_suc : Form α k → Prop} [DecidableEq (Form α k)]
    {U : Sequent α k} (hU : SeqFree P_ant P_suc U) (φ : Form α k) :
    SeqFree P_ant P_suc ⟨U.antecedent.erase φ, U.succedent⟩ :=
  ⟨fun χ hχ ↦ hU.1 χ (Multiset.mem_of_mem_erase hχ), hU.2⟩

private lemma seqFree_erase_suc {P_ant P_suc : Form α k → Prop} [DecidableEq (Form α k)]
    {U : Sequent α k} (hU : SeqFree P_ant P_suc U) (ψ : Form α k) :
    SeqFree P_ant P_suc ⟨U.antecedent, U.succedent.erase ψ⟩ :=
  ⟨hU.1, fun χ hχ ↦ hU.2 χ (Multiset.mem_of_mem_erase hχ)⟩

private lemma proves_disjList_of_conjList_prem {G : SequentSystem k} {U : Sequent α k}
    {ps : List (Sequent α k)} {L : List (Form α k)} {f : Sequent α k → Form α k}
    (hmem : Form.conjList (ps.map f) ∈ L)
    (hprem : ∀ S' ∈ ps, SequentProves G (U.comp ⟨0, {f S'}⟩)) :
    SequentProves G (U.comp ⟨0, {Form.disjList L}⟩) := by
  rw [comp_singleton_right]
  refine SequentProves.disjList_right_of_mem hmem (SequentProves.conjList_right ?_)
  intro χ hχ
  rw [List.mem_map] at hχ
  rcases hχ with ⟨S', hS', rfl⟩
  simpa [comp_singleton_right] using hprem S' hS'

private noncomputable def generalDisj (S : Sequent α k) (lowerF : Sequent α k → Form α k)
    (F_ax F_mod : Form α k) : Form α k :=
  Form.disjList ((S.g3wPremises.map fun ps ↦ Form.conjList (ps.map lowerF)) ++ [F_ax, F_mod])

private lemma generalDisj_eq (S : Sequent α k) (lowerF : Sequent α k → Form α k)
    (F_ax F_mod : Form α k) :
    generalDisj S lowerF F_ax F_mod =
      Form.disjList
        ((S.g3wPremises.map fun ps ↦ Form.conjList (ps.map lowerF)) ++ [F_ax, F_mod]) := rfl

private lemma general_step_i {G : SequentSystem k} (hW : G.hasWeakening = true)
    (S : Sequent α k) (lowerF : Sequent α k → Form α k) (F_ax F_mod : Form α k)
    (hLower_i : ∀ T : Sequent α k, T.weight < S.weight → SequentProves G (T.comp ⟨{lowerF T}, 0⟩))
    (hAx_i : SequentProves G (S.comp ⟨{F_ax}, 0⟩))
    (hMod_i : SequentProves G (S.comp ⟨{F_mod}, 0⟩)) :
    SequentProves G (S.comp ⟨{generalDisj S lowerF F_ax F_mod}, 0⟩) := by
  rw [comp_singleton_left, generalDisj_eq]
  refine SequentProves.disjList_left ?_
  intro χ hχ
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hχ
  rcases hχ with ⟨ps, hps, rfl⟩ | rfl | rfl
  · rw [← comp_singleton_left]
    exact Sequent.g3wPremises_proves_conjList hW hps lowerF
      fun T hT ↦ hLower_i T (Sequent.g3wPremises_weight_lt hps hT)
  · rwa [← comp_singleton_left]
  · rwa [← comp_singleton_left]

private lemma general_step_ii {G : SequentSystem k} (S : Sequent α k)
    (P_ant P_suc : Form α k → Prop)
    (hAndL : ∀ φ ψ, P_ant (φ.and ψ) → P_ant φ ∧ P_ant ψ)
    (hOrL : ∀ φ ψ, P_ant (φ.or ψ) → P_ant φ ∧ P_ant ψ)
    (hImpL : ∀ φ ψ, P_ant (φ.imp ψ) → P_suc φ ∧ P_ant ψ)
    (hAndR : ∀ φ ψ, P_suc (φ.and ψ) → P_suc φ ∧ P_suc ψ)
    (hOrR : ∀ φ ψ, P_suc (φ.or ψ) → P_suc φ ∧ P_suc ψ)
    (hImpR : ∀ φ ψ, P_suc (φ.imp ψ) → P_ant φ ∧ P_suc ψ)
    (lowerF : Sequent α k → Form α k) (F_ax F_mod : Form α k)
    (hLower_ii : ∀ T : Sequent α k, T.weight < S.weight → ∀ U : Sequent α k,
      SeqFree P_ant P_suc U → SequentProves G (T.comp U) →
      SequentProves G (U.comp ⟨0, {lowerF T}⟩))
    (hAx_ii : ∀ U : Sequent α k, SeqFree P_ant P_suc U →
      (∃ d : SequentDeriv G (S.comp U), d.isAxiomLast = true) →
      SequentProves G (U.comp ⟨0, {F_ax}⟩))
    (hMod_ii : ∀ U : Sequent α k, SeqFree P_ant P_suc U →
      (∃ d : SequentDeriv G (S.comp U), d.isModalOrCondLast = true) →
      SequentProves G (U.comp ⟨0, {F_mod}⟩)) :
    ∀ U : Sequent α k, SeqFree P_ant P_suc U → SequentProves G (S.comp U) →
      SequentProves G (U.comp ⟨0, {generalDisj S lowerF F_ax F_mod}⟩) := by
  classical
  let L : List (Form α k) :=
    (S.g3wPremises.map fun ps ↦ Form.conjList (ps.map lowerF)) ++ [F_ax, F_mod]
  let F : Form α k := Form.disjList L
  have hclaim : ∀ n : ℕ, ∀ (U : Sequent α k) (d : SequentDeriv G (S.comp U)),
      d.height ≤ n → SeqFree P_ant P_suc U → SequentProves G (U.comp ⟨0, {F}⟩) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U d hd hU
      have step₁ : ∀ {S₁ Sq₁ : Sequent α k}, [S₁] ∈ S.g3wPremises →
          SequentDeriv G Sq₁ → Sq₁ = S₁.comp U → SequentProves G (U.comp ⟨0, {F}⟩) :=
        fun {S₁ Sq₁} hps d₁ hEq ↦ proves_disjList_of_conjList_prem
          (List.mem_append_left _ (List.mem_map.mpr ⟨[S₁], hps, rfl⟩))
          (fun S' hS' ↦ by
            exact hLower_ii S' (Sequent.g3wPremises_weight_lt hps hS') U hU
              ⟨d₁.cast (by rw [List.mem_singleton.mp hS', hEq])⟩)
      have step₂ : ∀ {S₁ S₂ Sq₁ Sq₂ : Sequent α k}, [S₁, S₂] ∈ S.g3wPremises →
          SequentDeriv G Sq₁ → SequentDeriv G Sq₂ →
          Sq₁ = S₁.comp U → Sq₂ = S₂.comp U → SequentProves G (U.comp ⟨0, {F}⟩) :=
        fun {S₁ S₂ Sq₁ Sq₂} hps d₁ d₂ hEq₁ hEq₂ ↦ proves_disjList_of_conjList_prem
          (List.mem_append_left _ (List.mem_map.mpr ⟨[S₁, S₂], hps, rfl⟩))
          (fun S' hS' ↦ by
            rcases List.mem_cons.mp hS' with h1 | h2
            · exact hLower_ii S' (Sequent.g3wPremises_weight_lt hps hS') U hU
                ⟨d₁.cast (by rw [h1, hEq₁])⟩
            · exact hLower_ii S' (Sequent.g3wPremises_weight_lt hps hS') U hU
                ⟨d₂.cast (by rw [List.mem_singleton.mp h2, hEq₂])⟩)
      have ih_sub : ∀ {U' Sq' : Sequent α k} (d' : SequentDeriv G Sq'),
          d'.height < d.height → SeqFree P_ant P_suc U' → Sq' = S.comp U' →
          SequentProves G (U'.comp ⟨0, {F}⟩) := fun {U' Sq'} d' hlt hU' hEq ↦
        ih d'.height (lt_of_lt_of_le hlt hd) U' (d'.cast hEq)
          (by rw [SequentDeriv.height_cast]) hU'
      rcases d.classify with hdAx | hdG3W | hdMod
      · rw [comp_singleton_right]
        refine SequentProves.disjList_right_of_mem (φ := F_ax) (by simp [L]) ?_
        rw [← comp_singleton_right]
        exact hAx_ii U hU ⟨d, hdAx⟩
      · generalize hSq : S.comp U = Sq at d
        have hAnt : Sq.antecedent = S.antecedent + U.antecedent := by
          rw [← hSq, Sequent.comp_antecedent]
        have hSuc : Sq.succedent = S.succedent + U.succedent := by
          rw [← hSq, Sequent.comp_succedent]
        cases d with
        | andL ψ₁ ψ₂ Γ' Δ' d₁ =>
          rcases mem_add_of_cons_eq hAnt with hS | hU_mem
          · have hΓ' := multiset_cons_eq_add_left hAnt hS
            exact step₁ (Sequent.andL_mem_g3wPremises (Multiset.cons_erase hS).symm) d₁
              (Sequent.ext (by simp [hΓ', Multiset.cons_add]) hSuc)
          · have hΓ' := multiset_cons_eq_add_right hAnt hU_mem
            have ⟨hp1, hp2⟩ := hAndL ψ₁ ψ₂ (hU.1 _ hU_mem)
            have hres := ih_sub d₁ (lt_one_add _)
              (seqFree_ant_cons (seqFree_ant_cons (seqFree_erase_ant hU (ψ₁.and ψ₂)) hp2) hp1)
              (Sequent.ext (by simp [hΓ', Multiset.add_cons]) hSuc)
            rw [comp_singleton_right] at hres ⊢
            rw [← Multiset.cons_erase hU_mem]
            exact SequentProves.andL hres
        | andR ψ₁ ψ₂ Γ' Δ' d₁ d₂ =>
          rcases mem_add_of_cons_eq hSuc with hS | hU_mem
          · have hΔ' := multiset_cons_eq_add_left hSuc hS
            exact step₂ (Sequent.andR_mem_g3wPremises (Multiset.cons_erase hS).symm) d₁ d₂
              (Sequent.ext hAnt (by simp [hΔ', Multiset.cons_add]))
              (Sequent.ext hAnt (by simp [hΔ', Multiset.cons_add]))
          · have hΔ' := multiset_cons_eq_add_right hSuc hU_mem
            have ⟨hp1, hp2⟩ := hAndR ψ₁ ψ₂ (hU.2 _ hU_mem)
            have h1 := ih_sub d₁ (lt_one_add_max_left _ _)
              (seqFree_suc_cons (seqFree_erase_suc hU (ψ₁.and ψ₂)) hp1)
              (Sequent.ext hAnt (by simp [hΔ', Multiset.add_cons]))
            have h2 := ih_sub d₂ (lt_one_add_max_right _ _)
              (seqFree_suc_cons (seqFree_erase_suc hU (ψ₁.and ψ₂)) hp2)
              (Sequent.ext hAnt (by simp [hΔ', Multiset.add_cons]))
            rw [comp_singleton_right] at h1 h2 ⊢
            rw [Multiset.cons_swap] at h1 h2
            rw [← Multiset.cons_erase hU_mem, Multiset.cons_swap]
            exact SequentProves.andR h1 h2
        | orL ψ₁ ψ₂ Γ' Δ' d₁ d₂ =>
          rcases mem_add_of_cons_eq hAnt with hS | hU_mem
          · have hΓ' := multiset_cons_eq_add_left hAnt hS
            exact step₂ (Sequent.orL_mem_g3wPremises (Multiset.cons_erase hS).symm) d₁ d₂
              (Sequent.ext (by simp [hΓ', Multiset.cons_add]) hSuc)
              (Sequent.ext (by simp [hΓ', Multiset.cons_add]) hSuc)
          · have hΓ' := multiset_cons_eq_add_right hAnt hU_mem
            have ⟨hp1, hp2⟩ := hOrL ψ₁ ψ₂ (hU.1 _ hU_mem)
            have h1 := ih_sub d₁ (lt_one_add_max_left _ _)
              (seqFree_ant_cons (seqFree_erase_ant hU (ψ₁.or ψ₂)) hp1)
              (Sequent.ext (by simp [hΓ', Multiset.add_cons]) hSuc)
            have h2 := ih_sub d₂ (lt_one_add_max_right _ _)
              (seqFree_ant_cons (seqFree_erase_ant hU (ψ₁.or ψ₂)) hp2)
              (Sequent.ext (by simp [hΓ', Multiset.add_cons]) hSuc)
            rw [comp_singleton_right] at h1 h2 ⊢
            rw [← Multiset.cons_erase hU_mem]
            exact SequentProves.orL h1 h2
        | orR ψ₁ ψ₂ Γ' Δ' d₁ =>
          rcases mem_add_of_cons_eq hSuc with hS | hU_mem
          · have hΔ' := multiset_cons_eq_add_left hSuc hS
            exact step₁ (Sequent.orR_mem_g3wPremises (Multiset.cons_erase hS).symm) d₁
              (Sequent.ext hAnt (by simp [hΔ', Multiset.cons_add]))
          · have hΔ' := multiset_cons_eq_add_right hSuc hU_mem
            have ⟨hp1, hp2⟩ := hOrR ψ₁ ψ₂ (hU.2 _ hU_mem)
            have hres := ih_sub d₁ (lt_one_add _)
              (seqFree_suc_cons (seqFree_suc_cons (seqFree_erase_suc hU (ψ₁.or ψ₂)) hp2) hp1)
              (Sequent.ext hAnt (by simp [hΔ', Multiset.add_cons]))
            rw [comp_singleton_right] at hres ⊢
            dsimp only at hres
            rw [Multiset.cons_swap F ψ₁, Multiset.cons_swap F ψ₂] at hres
            rw [← Multiset.cons_erase hU_mem, Multiset.cons_swap]
            exact SequentProves.orR hres
        | impL ψ₁ ψ₂ Γ' Δ' d₁ d₂ =>
          rcases mem_add_of_cons_eq hAnt with hS | hU_mem
          · have hΓ' := multiset_cons_eq_add_left hAnt hS
            exact step₂ (Sequent.impL_mem_g3wPremises (Multiset.cons_erase hS).symm) d₁ d₂
              (Sequent.ext (by simp [hΓ'])
                (by dsimp only at hSuc; simp [hSuc, Multiset.cons_add]))
              (Sequent.ext (by simp [hΓ', Multiset.cons_add]) hSuc)
          · have hΓ' := multiset_cons_eq_add_right hAnt hU_mem
            have ⟨hp1, hp2⟩ := hImpL ψ₁ ψ₂ (hU.1 _ hU_mem)
            have h1 := ih_sub d₁ (lt_one_add_max_left _ _)
              (seqFree_suc_cons (seqFree_erase_ant hU (ψ₁.imp ψ₂)) hp1)
              (Sequent.ext (by simp [hΓ'])
                (by dsimp only at hSuc; simp [hSuc, Multiset.add_cons]))
            have h2 := ih_sub d₂ (lt_one_add_max_right _ _)
              (seqFree_ant_cons (seqFree_erase_ant hU (ψ₁.imp ψ₂)) hp2)
              (Sequent.ext (by simp [hΓ', Multiset.add_cons]) hSuc)
            rw [comp_singleton_right] at h1 h2 ⊢
            rw [Multiset.cons_swap] at h1
            rw [← Multiset.cons_erase hU_mem]
            exact SequentProves.impL h1 h2
        | impR ψ₁ ψ₂ Γ' Δ' d₁ =>
          rcases mem_add_of_cons_eq hSuc with hS | hU_mem
          · have hΔ' := multiset_cons_eq_add_left hSuc hS
            exact step₁ (Sequent.impR_mem_g3wPremises (Multiset.cons_erase hS).symm) d₁
              (Sequent.ext (by dsimp only at hAnt; simp [hAnt, Multiset.cons_add])
                (by simp [hΔ', Multiset.cons_add]))
          · have hΔ' := multiset_cons_eq_add_right hSuc hU_mem
            have ⟨hp1, hp2⟩ := hImpR ψ₁ ψ₂ (hU.2 _ hU_mem)
            have hres := ih_sub d₁ (lt_one_add _)
              (seqFree_ant_cons (seqFree_suc_cons (seqFree_erase_suc hU (ψ₁.imp ψ₂)) hp2) hp1)
              (Sequent.ext (by dsimp only at hAnt; simp [hAnt, Multiset.add_cons])
                (by simp [hΔ', Multiset.add_cons]))
            rw [comp_singleton_right] at hres ⊢
            rw [Multiset.cons_swap] at hres
            rw [← Multiset.cons_erase hU_mem, Multiset.cons_swap]
            exact SequentProves.impR hres
        | weakL hw φ Γ' Δ' d₁ =>
          rcases mem_add_of_cons_eq hAnt with hS | hU_mem
          · have hΓ' := multiset_cons_eq_add_left hAnt hS
            exact step₁ (Sequent.weakL_mem_g3wPremises (Multiset.cons_erase hS).symm) d₁
              (Sequent.ext (by simp [hΓ']) hSuc)
          · have hΓ' := multiset_cons_eq_add_right hAnt hU_mem
            have hres := ih_sub d₁ (lt_one_add _) (seqFree_erase_ant hU φ)
              (Sequent.ext (by simp [hΓ']) hSuc)
            rw [comp_singleton_right] at hres ⊢
            rw [← Multiset.cons_erase hU_mem]
            exact SequentProves.weakL hw φ hres
        | weakR hw φ Γ' Δ' d₁ =>
          rcases mem_add_of_cons_eq hSuc with hS | hU_mem
          · have hΔ' := multiset_cons_eq_add_left hSuc hS
            exact step₁ (Sequent.weakR_mem_g3wPremises (Multiset.cons_erase hS).symm) d₁
              (Sequent.ext hAnt (by simp [hΔ']))
          · have hΔ' := multiset_cons_eq_add_right hSuc hU_mem
            have hres := ih_sub d₁ (lt_one_add _) (seqFree_erase_suc hU φ)
              (Sequent.ext hAnt (by simp [hΔ']))
            rw [comp_singleton_right] at hres ⊢
            rw [← Multiset.cons_erase hU_mem, Multiset.cons_swap]
            exact SequentProves.weakR hw φ hres
        | ax | botL | ruleE | ruleM | ruleN | ruleMC | ruleEC | ruleNW | ruleCE | ruleCM
        | ruleCMC | ruleCN | ruleCKID | ruleCKCEM | ruleCKCEMID =>
          simp [SequentDeriv.isG3WRuleLast] at hdG3W
      · rw [comp_singleton_right]
        refine SequentProves.disjList_right_of_mem (φ := F_mod) (by simp [L]) ?_
        rw [← comp_singleton_right]
        exact hMod_ii U hU ⟨d, hdMod⟩
  intro U hU ⟨d⟩
  simpa [generalDisj_eq, L, F] using hclaim d.height U d le_rfl hU

/-- If a `G3W`-based sequent calculus `G` (`G.hasWeakening = true`) has MULIP, then it has
sequent ULIP. -/
theorem hasSeqULIP_of_hasMULIP {G : SequentSystem k} (hW : G.hasWeakening = true) :
    HasMULIP (α := α) G → HasSeqULIP (α := α) G := by
  classical
  intro hMULIP S p pol
  have hmain : ∀ n : ℕ, ∀ S' : Sequent α k, S'.weight = n →
      ∃ F : Form α k, IsSeqULIPFor G S' p pol F := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S' hS'w
      subst hS'w
      have hLower : LowerSeqULIP G S' p pol := fun T hT ↦ ih T.weight hT T rfl
      let lowerF : Sequent α k → Form α k := fun T ↦
        if h : T.weight < S'.weight then (hLower T h).choose else Form.top
      have hLower_spec : ∀ T (h : T.weight < S'.weight), IsSeqULIPFor G T p pol (lowerF T) :=
        fun T h ↦ by
          dsimp only [lowerF]
          split_ifs
          exact (hLower T h).choose_spec
      obtain ⟨F_mod, hMod_imp⟩ := hMULIP S' p pol
      have hMod := hMod_imp hLower
      have hAx := forallAx_isSeqULIPRuleFor G S' p pol
      by_cases hProv : SequentProves G S'
      · refine ⟨Form.top, Form.polFree_top pol p, fun d a ha ↦ False.elim (by simp at ha),
          SequentProves.weaken hProv ⟨{Form.top}, 0⟩, fun T _ _ ↦ ?_⟩
        rw [comp_singleton_right]
        exact SequentProves.top_right T.antecedent T.succedent
      · let F : Form α k := generalDisj S' lowerF (forallAx G S' p pol) F_mod
        refine ⟨F, ?_, ?_, ?_, ?_⟩
        · rw [show F = _ from generalDisj_eq _ _ _ _, Form.polFree_disjList_iff]
          intro χ hχ
          simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
            or_false] at hχ
          rcases hχ with ⟨ps, hps, rfl⟩ | rfl | rfl
          · rw [Form.polFree_conjList_iff]
            intro ξ hξ
            rw [List.mem_map] at hξ
            rcases hξ with ⟨T, hT, rfl⟩
            exact (hLower_spec T (Sequent.g3wPremises_weight_lt hps hT)).1
          · exact hAx.1
          · exact hMod.1
        · intro d a ha
          rw [show F = _ from generalDisj_eq _ _ _ _, Form.polVars_disjList] at ha
          rcases ha with ⟨χ, hχ, haχ⟩
          simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
            or_false] at hχ
          rcases hχ with ⟨ps, hps, rfl⟩ | rfl | rfl
          · rw [Form.polVars_conjList] at haχ
            rcases haχ with ⟨ξ, hξ, haξ⟩
            rw [List.mem_map] at hξ
            rcases hξ with ⟨T, hT, rfl⟩
            exact Sequent.g3wPremises_polVars_subset hps hT d
              ((hLower_spec T (Sequent.g3wPremises_weight_lt hps hT)).2.1 d haξ)
          · exact hAx.2.1 d haχ
          · exact hMod.2.1 d haχ
        · exact general_step_i hW S' lowerF (forallAx G S' p pol) F_mod
            (fun T hT ↦ (hLower_spec T hT).2.2.1) hAx.2.2.1 hMod.2.2.1
        · intro U hU hSU
          rw [Sequent.polFree_iff, Polarity.dual_dual] at hU
          exact general_step_ii S' (fun φ ↦ φ.PolFree pol p) (fun ψ ↦ ψ.PolFree pol.dual p)
            (fun φ ψ ↦ (Form.polFree_and_iff).mp) (fun φ ψ ↦ (Form.polFree_or_iff).mp)
            (fun φ ψ ↦ (Form.polFree_imp_iff).mp) (fun φ ψ ↦ (Form.polFree_and_iff).mp)
            (fun φ ψ ↦ (Form.polFree_or_iff).mp)
            (fun φ ψ h ↦ by simpa [Form.polFree_imp_iff, Polarity.dual_dual] using h)
            lowerF (forallAx G S' p pol) F_mod
            (fun T hT U' hU' ↦ (hLower_spec T hT).2.2.2 U' (by
              rwa [Sequent.polFree_iff, Polarity.dual_dual]))
            (fun U' hU' ↦ hAx.2.2.2 U' (by rwa [Sequent.polFree_iff, Polarity.dual_dual]))
            (fun U' hU' ↦ hMod.2.2.2 U' (by rwa [Sequent.polFree_iff, Polarity.dual_dual]))
            U hU hSU
  exact hmain S.weight S rfl

/-- If a `G3W`-based sequent calculus `G` (`G.hasWeakening = true`) has MUIP, then it has sequent
UIP. -/
theorem hasSeqUIP_of_hasMUIP {G : SequentSystem k} (hW : G.hasWeakening = true) :
    HasMUIP (α := α) G → HasSeqUIP (α := α) G := by
  classical
  intro hMUIP S p
  have hmain : ∀ n : ℕ, ∀ S' : Sequent α k, S'.weight = n →
      ∃ F : Form α k, IsSeqUIPFor G S' p F := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S' hS'w
      subst hS'w
      have hLower : LowerSeqUIP G S' p := fun T hT ↦ ih T.weight hT T rfl
      let lowerF : Sequent α k → Form α k := fun T ↦
        if h : T.weight < S'.weight then (hLower T h).choose else Form.top
      have hLower_spec : ∀ T (h : T.weight < S'.weight), IsSeqUIPFor G T p (lowerF T) :=
        fun T h ↦ by
          dsimp only [lowerF]
          split_ifs
          exact (hLower T h).choose_spec
      obtain ⟨F_mod, hMod_imp⟩ := hMUIP S' p
      have hMod := hMod_imp hLower
      have hAx := forallAxUIP_isSeqUIPRuleFor G S' p
      by_cases hProv : SequentProves G S'
      · refine ⟨Form.top, Form.varFree_top p, fun a ha ↦ False.elim (by simp at ha),
          SequentProves.weaken hProv ⟨{Form.top}, 0⟩, fun T _ _ ↦ ?_⟩
        rw [comp_singleton_right]
        exact SequentProves.top_right T.antecedent T.succedent
      · let F : Form α k := generalDisj S' lowerF (forallAxUIP G S' p) F_mod
        refine ⟨F, ?_, ?_, ?_, ?_⟩
        · rw [show F = _ from generalDisj_eq _ _ _ _, Form.varFree_disjList_iff]
          intro χ hχ
          simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
            or_false] at hχ
          rcases hχ with ⟨ps, hps, rfl⟩ | rfl | rfl
          · rw [Form.varFree_conjList_iff]
            intro ξ hξ
            rw [List.mem_map] at hξ
            rcases hξ with ⟨T, hT, rfl⟩
            exact (hLower_spec T (Sequent.g3wPremises_weight_lt hps hT)).1
          · exact hAx.1
          · exact hMod.1
        · intro a ha
          rw [show F = _ from generalDisj_eq _ _ _ _, Form.vars_disjList] at ha
          rcases ha with ⟨χ, hχ, haχ⟩
          simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
            or_false] at hχ
          rcases hχ with ⟨ps, hps, rfl⟩ | rfl | rfl
          · rw [Form.vars_conjList] at haχ
            rcases haχ with ⟨ξ, hξ, haξ⟩
            rw [List.mem_map] at hξ
            rcases hξ with ⟨T, hT, rfl⟩
            exact Sequent.g3wPremises_vars_subset hps hT
              ((hLower_spec T (Sequent.g3wPremises_weight_lt hps hT)).2.1 haξ)
          · exact hAx.2.1 haχ
          · exact hMod.2.1 haχ
        · exact general_step_i hW S' lowerF (forallAxUIP G S' p) F_mod
            (fun T hT ↦ (hLower_spec T hT).2.2.1) hAx.2.2.1 hMod.2.2.1
        · intro U hU hSU
          rw [Sequent.varFree_iff] at hU
          exact general_step_ii S' (fun φ ↦ φ.VarFree p) (fun ψ ↦ ψ.VarFree p)
            (fun φ ψ ↦ (Form.varFree_and_iff).mp) (fun φ ψ ↦ (Form.varFree_or_iff).mp)
            (fun φ ψ ↦ (Form.varFree_imp_iff).mp) (fun φ ψ ↦ (Form.varFree_and_iff).mp)
            (fun φ ψ ↦ (Form.varFree_or_iff).mp) (fun φ ψ ↦ (Form.varFree_imp_iff).mp)
            lowerF (forallAxUIP G S' p) F_mod
            (fun T hT U' hU' ↦ (hLower_spec T hT).2.2.2 U' (by rwa [Sequent.varFree_iff]))
            (fun U' hU' ↦ hAx.2.2.2 U' (by rwa [Sequent.varFree_iff]))
            (fun U' hU' ↦ hMod.2.2.2 U' (by rwa [Sequent.varFree_iff]))
            U hU hSU
  exact hmain S.weight S rfl

end GeneralArgument

end Papers.arxiv_2208_05202
