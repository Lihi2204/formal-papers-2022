module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguang Zhao,
   "Correspondence and Canonicity Theory of Quasi-Inequalities and \Pi_2-Statements
   in Modal Subordination Algebras", arXiv:2206.05509 (v1),
   https://arxiv.org/abs/2206.05509. Original paper copyright (c) 2022 Zhiguang Zhao,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2206_05509.AlbaRules

/-!
# Inductive Quasi-Inequalities and Syntactic Topological Correctness

Formalizes Section 5 inductive quasi-inequalities, Section 8 definite inductive trees, and
Section 9 syntactic topological correctness for modal subordination algebras under standard Lean
axioms (`Modal_Subord_Algebra.tex`, lines 559–674, 1440–1460,
1639–1736, 1888–1911). Sections cover: (1) order-types, dependence orders, and signed criticality;
(2) Table 1 node classes, branches, structural tree predicates, and branch-to-tree equivalences;
(3) receiving, solvable, inductive, and restricted inductive quasi-inequalities; (4) syntactically
closed/open formulas and topological correctness preservation; (5) proximity-preserving witness.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_05509.ModalSubord

universe u v

/-! ## Section 1: Order-Types, Dependence Orders, and Signed Criticality -/

section OrderTypesAndCriticality
variable {P : Type u} {N : Type v}

/-- Order-type assignment $\epsilon : P \to \{+, -\}$ (`.pos` for $1$, `.neg` for $\partial$). -/
abbrev OrderType (P : Type u) : Type u := P → Polarity
/-- Dual order-type $\epsilon^\partial$ flipping every variable's order-type. -/
def OrderType.dual (ε : OrderType P) : OrderType P := fun p ↦ (ε p).flip
lemma OrderType.dual_def (ε : OrderType P) : ε.dual = fun p ↦ (ε p).flip := rfl
@[simp, grind =] theorem OrderType.dual_apply (ε : OrderType P) (p : P) :
    ε.dual p = (ε p).flip := rfl
@[simp, grind =] theorem OrderType.dual_dual (ε : OrderType P) : ε.dual.dual = ε := by
  funext p; simp [OrderType.dual]

/-- Strict partial order (irreflexive and transitive $<_\Omega$) serving as a dependence order. -/
def IsDependenceOrder (Ω : P → P → Prop) : Prop :=
  (∀ p, ¬ Ω p p) ∧ (∀ p q r, Ω p q → Ω q r → Ω p r)
lemma isDependenceOrder_def (Ω : P → P → Prop) :
    IsDependenceOrder Ω = ((∀ p, ¬ Ω p p) ∧ (∀ p q r, Ω p q → Ω q r → Ω p r)) := rfl
theorem IsDependenceOrder.irrefl {Ω : P → P → Prop} (hΩ : IsDependenceOrder Ω) (p : P) :
    ¬ Ω p p := hΩ.1 p
theorem IsDependenceOrder.trans {Ω : P → P → Prop} (hΩ : IsDependenceOrder Ω) {p q r : P}
    (h₁ : Ω p q) (h₂ : Ω q r) : Ω p r := hΩ.2 p q r h₁ h₂
theorem IsDependenceOrder.asymm {Ω : P → P → Prop} (hΩ : IsDependenceOrder Ω) {p q : P}
    (h : Ω p q) : ¬ Ω q p := fun h' ↦ hΩ.1 p (hΩ.2 p q p h h')

/-- Every nonempty finite set of propositional variables contains a $<_\Omega$-minimal element. -/
theorem IsDependenceOrder.exists_minimal {Ω : P → P → Prop} (hΩ : IsDependenceOrder Ω)
    {S : Finset P} (hS : S.Nonempty) : ∃ p ∈ S, ∀ q ∈ S, ¬ Ω q p := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a s _ ih =>
    by_cases hs : s.Nonempty
    · rcases ih hs with ⟨p, hp, hmin⟩
      by_cases hap : Ω a p
      · exact ⟨a, Finset.mem_insert_self a s, fun q hq hqa ↦ (Finset.mem_insert.mp hq).elim
          (fun h ↦ hΩ.irrefl q (h ▸ hqa)) (fun hqs ↦ hmin q hqs (hΩ.trans hqa hap))⟩
      · exact ⟨p, Finset.mem_insert_of_mem hp, fun q hq hqp ↦ (Finset.mem_insert.mp hq).elim
          (fun h ↦ hap (h ▸ hqp)) (fun hqs ↦ hmin q hqs hqp)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
      exact ⟨a, by simp, fun q hq ↦ by simpa [Finset.mem_singleton.mp hq] using hΩ.irrefl a⟩

namespace Polarity
/-- Sign multiplication in $\{+, -\}$: `+` is identity and `-` is `Polarity.flip`. -/
def mul : Polarity → Polarity → Polarity | .pos, t => t | .neg, t => t.flip
lemma mul_def (s t : Polarity) : s.mul t = match s with | .pos => t | .neg => t.flip := by
  cases s <;> rfl
@[simp, grind =] theorem pos_mul (t : Polarity) : Polarity.pos.mul t = t := rfl
@[simp, grind =] theorem neg_mul (t : Polarity) : Polarity.neg.mul t = t.flip := rfl
@[simp, grind =] theorem mul_pos (s : Polarity) : s.mul .pos = s := by cases s <;> rfl
@[simp, grind =] theorem mul_neg (s : Polarity) : s.mul .neg = s.flip := by cases s <;> rfl
@[simp, grind =] theorem flip_mul (s t : Polarity) : s.flip.mul t = (s.mul t).flip := by
  cases s <;> cases t <;> rfl
@[simp, grind =] theorem mul_flip (s t : Polarity) : s.mul t.flip = (s.mul t).flip := by
  cases s <;> cases t <;> rfl
@[simp, grind =] theorem mul_self (s : Polarity) : s.mul s = .pos := by cases s <;> rfl
theorem mul_comm (s t : Polarity) : s.mul t = t.mul s := by cases s <;> cases t <;> rfl
theorem mul_assoc (s t r : Polarity) : (s.mul t).mul r = s.mul (t.mul r) := by
  cases s <;> cases t <;> cases r <;> rfl
theorem mul_eq_pos_iff (s t : Polarity) : s.mul t = .pos ↔ s = t := by
  cases s <;> cases t <;> decide
end Polarity

namespace HybridFormula
/-- `OccursInSigned s t p φ` holds when $p$ occurs with leaf sign `t` in `s φ`. -/
def OccursInSigned (s t : Polarity) (p : P) (φ : HybridFormula P N) : Prop :=
  φ.OccursWithPolarity (s.mul t) p
lemma occursInSigned_def (s t : Polarity) (p : P) (φ : HybridFormula P N) :
    φ.OccursInSigned s t p = φ.OccursWithPolarity (s.mul t) p := rfl

section OccursInSignedSimp
variable (s t : Polarity) (p : P) (φ ψ : HybridFormula P N)
@[simp, grind =] theorem occursInSigned_var (q : P) :
    (HybridFormula.var q : HybridFormula P N).OccursInSigned s t p ↔ s = t ∧ q = p := by
  simp [OccursInSigned, Polarity.mul_eq_pos_iff]
@[simp, grind =] theorem occursInSigned_nom (i : N) :
    (HybridFormula.nom i : HybridFormula P N).OccursInSigned s t p ↔ False := Iff.rfl
@[simp, grind =] theorem occursInSigned_bot :
    (HybridFormula.bot : HybridFormula P N).OccursInSigned s t p ↔ False := Iff.rfl
@[simp, grind =] theorem occursInSigned_top :
    (HybridFormula.top : HybridFormula P N).OccursInSigned s t p ↔ False := Iff.rfl
@[simp, grind =] theorem occursInSigned_neg :
    φ.neg.OccursInSigned s t p ↔ φ.OccursInSigned s.flip t p := by simp [OccursInSigned]
@[simp, grind =] theorem occursInSigned_and :
    (φ.and ψ).OccursInSigned s t p ↔ φ.OccursInSigned s t p ∨ ψ.OccursInSigned s t p := Iff.rfl
@[simp, grind =] theorem occursInSigned_or :
    (φ.or ψ).OccursInSigned s t p ↔ φ.OccursInSigned s t p ∨ ψ.OccursInSigned s t p := Iff.rfl
@[simp, grind =] theorem occursInSigned_imp :
    (φ.imp ψ).OccursInSigned s t p ↔ φ.OccursInSigned s.flip t p ∨ ψ.OccursInSigned s t p := by
  simp [OccursInSigned]
@[simp, grind =] theorem occursInSigned_box :
    φ.box.OccursInSigned s t p ↔ φ.OccursInSigned s t p := Iff.rfl
@[simp, grind =] theorem occursInSigned_dia :
    φ.dia.OccursInSigned s t p ↔ φ.OccursInSigned s t p := Iff.rfl
@[simp, grind =] theorem occursInSigned_dotDia :
    φ.dotDia.OccursInSigned s t p ↔ φ.OccursInSigned s t p := Iff.rfl
@[simp, grind =] theorem occursInSigned_dotBox :
    φ.dotBox.OccursInSigned s t p ↔ φ.OccursInSigned s t p := Iff.rfl
@[simp, grind =] theorem occursInSigned_blackBox :
    φ.blackBox.OccursInSigned s t p ↔ φ.OccursInSigned s t p := Iff.rfl
@[simp, grind =] theorem occursInSigned_blackDia :
    φ.blackDia.OccursInSigned s t p ↔ φ.OccursInSigned s t p := Iff.rfl
@[simp, grind =] theorem occursInSigned_blackDotBox :
    φ.blackDotBox.OccursInSigned s t p ↔ φ.OccursInSigned s t p := Iff.rfl
@[simp, grind =] theorem occursInSigned_blackDotDia :
    φ.blackDotDia.OccursInSigned s t p ↔ φ.OccursInSigned s t p := Iff.rfl
end OccursInSignedSimp

theorem occursInSigned_flip_left (s t : Polarity) (p : P) (φ : HybridFormula P N) :
    φ.OccursInSigned s.flip t p ↔ φ.OccursInSigned s t.flip p := by simp [OccursInSigned]
theorem mem_propVars_of_occursInSigned {s t : Polarity} {p : P} {φ : HybridFormula P N}
    (h : φ.OccursInSigned s t p) : p ∈ φ.propVars := mem_propVars_of_occursWithPolarity h

theorem mem_propVars_iff_exists_occursInSigned {s : Polarity} {p : P} {φ : HybridFormula P N} :
    p ∈ φ.propVars ↔ ∃ t : Polarity, φ.OccursInSigned s t p := by
  classical
  refine ⟨fun hp ↦ ?_, fun ⟨_, h⟩ ↦ mem_propVars_of_occursInSigned h⟩
  induction φ generalizing s with
  | var q => exact ⟨s, by simp [Finset.mem_singleton.mp hp]⟩
  | nom _ | bot | top => simp at hp
  | neg _ ih => exact (ih (s := s.flip) hp).imp fun _ ht ↦ by simpa using ht
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    exact (Finset.mem_union.mp hp).elim (fun h ↦ (ih₁ (s := s) h).imp fun _ ↦ Or.inl)
      (fun h ↦ (ih₂ (s := s) h).imp fun _ ↦ Or.inr)
  | imp _ _ ih₁ ih₂ =>
    exact (Finset.mem_union.mp hp).elim
      (fun h ↦ (ih₁ (s := s.flip) h).imp fun _ ht ↦ by simpa using Or.inl ht)
      (fun h ↦ (ih₂ (s := s) h).imp fun _ ht ↦ by simpa using Or.inr ht)
  | box _ ih | dia _ ih | dotDia _ ih | dotBox _ ih | blackBox _ ih | blackDia _ ih
  | blackDotBox _ ih | blackDotDia _ ih => exact ih hp

theorem not_occursInSigned_of_isPure {φ : HybridFormula P N} (hφ : φ.IsPure)
    (s t : Polarity) (p : P) : ¬ φ.OccursInSigned s t p := fun h ↦ by
  have hp := mem_propVars_of_occursInSigned h
  rw [isPure_iff_propVars_eq_empty.mp hφ] at hp; exact Finset.notMem_empty p hp
end HybridFormula

theorem occursInSigned_of_distribStep {allowBlack : Bool} {s r t : Polarity} {p : P}
    {φ φ' : HybridFormula P N} (h : DistribStep allowBlack s φ φ') :
    φ'.OccursInSigned r t p → φ.OccursInSigned r t p := occursWithPolarity_of_distribStep h

/-- `IsEpsCriticalOcc active ε s p φ` holds when $p \in \mathrm{active}$ has sign $\epsilon(p)$
in `s φ`. -/
def IsEpsCriticalOcc (active : Set P) (ε : OrderType P) (s : Polarity) (p : P)
    (φ : HybridFormula P N) : Prop := p ∈ active ∧ φ.OccursInSigned s (ε p) p
/-- `HasCriticalBranchOn active ε s φ` holds when `s φ` has an $\epsilon$-critical leaf in
`active`. -/
def HasCriticalBranchOn (active : Set P) (ε : OrderType P) (s : Polarity)
    (φ : HybridFormula P N) : Prop := ∃ p, IsEpsCriticalOcc active ε s p φ
/-- `IsEpsUniformOn active ε s φ` holds when every leaf $p \in \mathrm{active}$ in `s φ` has sign
$\epsilon(p)$. -/
def IsEpsUniformOn (active : Set P) (ε : OrderType P) (s : Polarity)
    (φ : HybridFormula P N) : Prop := ∀ p ∈ active, ∀ t, φ.OccursInSigned s t p → t = ε p

/-- `s φ` is $\epsilon^\partial$-uniform on `active` iff it has no $\epsilon$-critical branch. -/
theorem isEpsUniformOn_dual_iff_not_hasCriticalBranchOn {active : Set P} {ε : OrderType P}
    {s : Polarity} {φ : HybridFormula P N} :
    IsEpsUniformOn active ε.dual s φ ↔ ¬ HasCriticalBranchOn active ε s φ := by
  refine ⟨fun hunif ⟨p, hp, hocc⟩ ↦ ?_, fun hno p hp t hocc ↦ ?_⟩
  · have heq := hunif p hp (ε p) hocc; cases hε : ε p <;> simp [hε] at heq
  · cases ht : t <;> cases hε : ε p
    · exact absurd ⟨p, hp, by rwa [hε, ← ht]⟩ hno
    · simp [hε]
    · simp [hε]
    · exact absurd ⟨p, hp, by rwa [hε, ← ht]⟩ hno

theorem isEpsUniformOn_iff_not_hasCriticalBranchOn_dual {active : Set P} {ε : OrderType P}
    {s : Polarity} {φ : HybridFormula P N} :
    IsEpsUniformOn active ε s φ ↔ ¬ HasCriticalBranchOn active ε.dual s φ := by
  simpa using (isEpsUniformOn_dual_iff_not_hasCriticalBranchOn (active := active)
    (ε := ε.dual) (s := s) (φ := φ))
theorem isEpsUniformOn_of_isPure {active : Set P} {ε : OrderType P} {s : Polarity}
    {φ : HybridFormula P N} (hφ : φ.IsPure) : IsEpsUniformOn active ε s φ :=
  fun p _ t hocc ↦ absurd hocc (HybridFormula.not_occursInSigned_of_isPure hφ s t p)
theorem not_hasCriticalBranchOn_of_isPure {active : Set P} {ε : OrderType P} {s : Polarity}
    {φ : HybridFormula P N} (hφ : φ.IsPure) : ¬ HasCriticalBranchOn active ε s φ :=
  isEpsUniformOn_dual_iff_not_hasCriticalBranchOn.mp (isEpsUniformOn_of_isPure hφ)

/-- Existence of an $\epsilon$-critical branch over all variables (`Set.univ`). -/
abbrev HasCriticalBranch (ε : OrderType P) (s : Polarity) (φ : HybridFormula P N) : Prop :=
  HasCriticalBranchOn Set.univ ε s φ
/-- $\epsilon$-uniformity of `s φ` over all variables (`Set.univ`). -/
abbrev IsEpsUniform (ε : OrderType P) (s : Polarity) (φ : HybridFormula P N) : Prop :=
  IsEpsUniformOn Set.univ ε s φ

section HasCriticalBranchOnSimp
variable (A : Set P) (ε : OrderType P) (s : Polarity) (φ ψ : HybridFormula P N)
@[simp, grind =] theorem hasCriticalBranchOn_var (p : P) :
    HasCriticalBranchOn A ε s (.var p : HybridFormula P N) ↔ p ∈ A ∧ s = ε p := by
  simp [HasCriticalBranchOn, IsEpsCriticalOcc]
@[simp, grind =] theorem hasCriticalBranchOn_nom (i : N) :
    HasCriticalBranchOn A ε s (.nom i : HybridFormula P N) ↔ False := by
  simp [HasCriticalBranchOn, IsEpsCriticalOcc]
@[simp, grind =] theorem hasCriticalBranchOn_bot :
    HasCriticalBranchOn A ε s (.bot : HybridFormula P N) ↔ False := by
  simp [HasCriticalBranchOn, IsEpsCriticalOcc]
@[simp, grind =] theorem hasCriticalBranchOn_top :
    HasCriticalBranchOn A ε s (.top : HybridFormula P N) ↔ False := by
  simp [HasCriticalBranchOn, IsEpsCriticalOcc]
@[simp, grind =] theorem hasCriticalBranchOn_neg :
    HasCriticalBranchOn A ε s φ.neg ↔ HasCriticalBranchOn A ε s.flip φ := by
  simp [HasCriticalBranchOn, IsEpsCriticalOcc]
@[simp, grind =] theorem hasCriticalBranchOn_and : HasCriticalBranchOn A ε s (φ.and ψ) ↔
    HasCriticalBranchOn A ε s φ ∨ HasCriticalBranchOn A ε s ψ := by
  simp [HasCriticalBranchOn, IsEpsCriticalOcc, and_or_left, exists_or]
@[simp, grind =] theorem hasCriticalBranchOn_or : HasCriticalBranchOn A ε s (φ.or ψ) ↔
    HasCriticalBranchOn A ε s φ ∨ HasCriticalBranchOn A ε s ψ := by
  simp [HasCriticalBranchOn, IsEpsCriticalOcc, and_or_left, exists_or]
@[simp, grind =] theorem hasCriticalBranchOn_imp : HasCriticalBranchOn A ε s (φ.imp ψ) ↔
    HasCriticalBranchOn A ε s.flip φ ∨ HasCriticalBranchOn A ε s ψ := by
  simp [HasCriticalBranchOn, IsEpsCriticalOcc, and_or_left, exists_or]
@[simp, grind =] theorem hasCriticalBranchOn_dotDia :
    HasCriticalBranchOn A ε s φ.dotDia ↔ HasCriticalBranchOn A ε s φ := Iff.rfl
end HasCriticalBranchOnSimp

theorem isEpsUniformOn_of_distribStep {allowBlack : Bool} {active : Set P} {ε : OrderType P}
    {s r : Polarity} {φ φ' : HybridFormula P N} (h : DistribStep allowBlack s φ φ')
    (hunif : IsEpsUniformOn active ε r φ) : IsEpsUniformOn active ε r φ' :=
  fun p hp t hocc ↦ hunif p hp t (occursInSigned_of_distribStep h hocc)

namespace QuasiInequality
/-- `q.OccursInSigned t p` holds when $p$ has sign `t` in $-\phi_i, +\psi_i, +\alpha_j, -\beta_j$.
-/
def OccursInSigned (t : Polarity) (p : P) (q : QuasiInequality P N) : Prop :=
  (∃ i ∈ q.antecedents, i.lhs.OccursInSigned .neg t p ∨ i.rhs.OccursInSigned .pos t p) ∨
    (∃ c ∈ q.consequents, c.lhs.OccursInSigned .pos t p ∨ c.rhs.OccursInSigned .neg t p)
/-- A quasi-inequality is uniform in $p$ if all signed occurrences of $p$ share one sign. -/
def IsUniformIn (p : P) (q : QuasiInequality P N) : Prop :=
  ∃ t : Polarity, ∀ s : Polarity, q.OccursInSigned s p → s = t

theorem isUniformIn_iff_mono_or_anti {p : P} {q : QuasiInequality P N} :
    q.IsUniformIn p ↔ q.IsMonotoneEliminable p ∨ q.IsAntitoneEliminable p := by
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun h ↦ h.elim ?_ ?_⟩
  · cases t with
    | neg => exact Or.inl ⟨fun i hi ↦ ⟨fun h ↦ (by cases ht .pos (Or.inl ⟨i, hi, Or.inl h⟩)),
        fun h ↦ (by cases ht .pos (Or.inl ⟨i, hi, Or.inr h⟩))⟩,
      fun c hc ↦ ⟨fun h ↦ (by cases ht .pos (Or.inr ⟨c, hc, Or.inl h⟩)),
        fun h ↦ (by cases ht .pos (Or.inr ⟨c, hc, Or.inr h⟩))⟩⟩
    | pos => exact Or.inr ⟨fun i hi ↦ ⟨fun h ↦ (by cases ht .neg (Or.inl ⟨i, hi, Or.inl h⟩)),
        fun h ↦ (by cases ht .neg (Or.inl ⟨i, hi, Or.inr h⟩))⟩,
      fun c hc ↦ ⟨fun h ↦ (by cases ht .neg (Or.inr ⟨c, hc, Or.inl h⟩)),
        fun h ↦ (by cases ht .neg (Or.inr ⟨c, hc, Or.inr h⟩))⟩⟩
  · rintro ⟨ha, hc⟩; refine ⟨.neg, fun s hs ↦ ?_⟩; cases s with | neg => rfl | pos =>
      exact False.elim (hs.elim (fun ⟨i, hi, h⟩ ↦ h.elim (ha i hi).1 (ha i hi).2)
        (fun ⟨c, hcm, h⟩ ↦ h.elim (hc c hcm).1 (hc c hcm).2))
  · rintro ⟨ha, hc⟩; refine ⟨.pos, fun s hs ↦ ?_⟩; cases s with | pos => rfl | neg =>
      exact False.elim (hs.elim (fun ⟨i, hi, h⟩ ↦ h.elim (ha i hi).1 (ha i hi).2)
        (fun ⟨c, hcm, h⟩ ↦ h.elim (hc c hcm).1 (hc c hcm).2))

/-- `q` is $\epsilon$-uniform on `active` if every $p \in \mathrm{active}$ has sign $\epsilon(p)$.
-/
def IsEpsUniformOn (active : Set P) (ε : OrderType P) (q : QuasiInequality P N) : Prop :=
  ∀ p ∈ active, ∀ t : Polarity, q.OccursInSigned t p → t = ε p
/-- `q` is $\epsilon$-uniform across all propositional variables (`Set.univ`). -/
abbrev IsEpsUniform (ε : OrderType P) (q : QuasiInequality P N) : Prop :=
  q.IsEpsUniformOn Set.univ ε

theorem isEpsUniformOn_iff {active : Set P} {ε : OrderType P} {q : QuasiInequality P N} :
    q.IsEpsUniformOn active ε ↔
      (∀ i ∈ q.antecedents, ModalSubord.IsEpsUniformOn active ε .neg i.lhs ∧
          ModalSubord.IsEpsUniformOn active ε .pos i.rhs) ∧
      (∀ c ∈ q.consequents, ModalSubord.IsEpsUniformOn active ε .pos c.lhs ∧
          ModalSubord.IsEpsUniformOn active ε .neg c.rhs) :=
  ⟨fun h ↦ ⟨fun i hi ↦ ⟨fun p hp t ho ↦ h p hp t (Or.inl ⟨i, hi, Or.inl ho⟩),
      fun p hp t ho ↦ h p hp t (Or.inl ⟨i, hi, Or.inr ho⟩)⟩,
    fun c hc ↦ ⟨fun p hp t ho ↦ h p hp t (Or.inr ⟨c, hc, Or.inl ho⟩),
      fun p hp t ho ↦ h p hp t (Or.inr ⟨c, hc, Or.inr ho⟩)⟩⟩,
   fun ⟨ha, hc⟩ p hp t h ↦ h.elim
     (fun ⟨i, hi, ho⟩ ↦ ho.elim ((ha i hi).1 p hp t) ((ha i hi).2 p hp t))
     (fun ⟨c, hcm, ho⟩ ↦ ho.elim ((hc c hcm).1 p hp t) ((hc c hcm).2 p hp t))⟩
end QuasiInequality
end OrderTypesAndCriticality

/-! ## Section 2: Connective Classification, Branches, and Tree Predicates -/

section ClassificationAndTrees
variable {P : Type u} {N : Type v}

/-- Connective head symbols of internal nodes in signed generation trees of `HybridFormula`. -/
inductive FormulaHead : Type
  | neg | and | or | imp | box | dia | dotDia | dotBox
  | blackBox | blackDia | blackDotBox | blackDotDia
/-- $\Delta$-adjoint signed connective nodes ($+\lor$ and $-\land$). -/
def IsDeltaAdjoint : Polarity → FormulaHead → Prop
  | .pos, .or | .neg, .and => True | _, _ => False
/-- Syntactically left residual (SLR) signed connective nodes. -/
def IsSLR : Polarity → FormulaHead → Prop
  | .pos, .and | .pos, .neg | .pos, .dia | .pos, .blackDia | .pos, .dotDia | .pos, .blackDotDia
  | .neg, .or | .neg, .neg | .neg, .box | .neg, .blackBox | .neg, .dotBox | .neg, .blackDotBox
  | .neg, .imp => True | _, _ => False
/-- Syntactically right adjoint (SRA) signed connective nodes. -/
def IsSRA : Polarity → FormulaHead → Prop
  | .pos, .and | .pos, .neg | .pos, .box | .pos, .blackBox | .pos, .dotBox | .pos, .blackDotBox
  | .neg, .or | .neg, .neg | .neg, .dia | .neg, .blackDia | .neg, .dotDia | .neg, .blackDotDia =>
      True | _, _ => False
/-- Syntactically right residual (SRR) signed connective nodes ($+\lor$, $+\to$, $-\land$). -/
def IsSRR : Polarity → FormulaHead → Prop
  | .pos, .or | .pos, .imp | .neg, .and => True | _, _ => False
/-- Skeleton signed connective nodes ($\Delta$-adjoints and SLR nodes). -/
def IsSkeletonNode (s : Polarity) (h : FormulaHead) : Prop := IsDeltaAdjoint s h ∨ IsSLR s h
@[simp, grind =] theorem isSkeletonNode_iff {s : Polarity} {h : FormulaHead} :
    IsSkeletonNode s h ↔ IsDeltaAdjoint s h ∨ IsSLR s h := Iff.rfl
/-- PIA signed connective nodes (SRA and SRR nodes). -/
def IsPIANode (s : Polarity) (h : FormulaHead) : Prop := IsSRA s h ∨ IsSRR s h
@[simp, grind =] theorem isPIANode_iff {s : Polarity} {h : FormulaHead} :
    IsPIANode s h ↔ IsSRA s h ∨ IsSRR s h := Iff.rfl
theorem isSkeletonNode_or_isPIANode (s : Polarity) (h : FormulaHead) :
    IsSkeletonNode s h ∨ IsPIANode s h := by
  cases s <;> cases h <;> simp [IsDeltaAdjoint, IsSLR, IsSRA, IsSRR]

/-- Single step descending along a branch in a formula generation tree. -/
inductive BranchStep : Type | unary | left | right
/-- A root-to-leaf path (branch) in a signed generation tree. -/
abbrev Branch : Type := List BranchStep

/-- One-step descent from `(s, φ)` returning `(head, childSign, child)` if `st` is valid. -/
def BranchStep.step (st : BranchStep) (s : Polarity) :
    HybridFormula P N → Option (FormulaHead × Polarity × HybridFormula P N)
  | .neg φ => match st with | .unary => some (.neg, s.flip, φ) | _ => none
  | .and φ ψ => match st with
    | .left => some (.and, s, φ) | .right => some (.and, s, ψ) | _ => none
  | .or φ ψ => match st with
    | .left => some (.or, s, φ) | .right => some (.or, s, ψ) | _ => none
  | .imp φ ψ => match st with
    | .left => some (.imp, s.flip, φ) | .right => some (.imp, s, ψ) | _ => none
  | .box φ => match st with | .unary => some (.box, s, φ) | _ => none
  | .dia φ => match st with | .unary => some (.dia, s, φ) | _ => none
  | .dotDia φ => match st with | .unary => some (.dotDia, s, φ) | _ => none
  | .dotBox φ => match st with | .unary => some (.dotBox, s, φ) | _ => none
  | .blackBox φ => match st with | .unary => some (.blackBox, s, φ) | _ => none
  | .blackDia φ => match st with | .unary => some (.blackDia, s, φ) | _ => none
  | .blackDotBox φ => match st with | .unary => some (.blackDotBox, s, φ) | _ => none
  | .blackDotDia φ => match st with | .unary => some (.blackDotDia, s, φ) | _ => none
  | _ => none

/-- Signed sibling subtree of a binary branch step `st` from `(s, φ)`. -/
def BranchStep.sibling (st : BranchStep) (s : Polarity) :
    HybridFormula P N → Option (Polarity × HybridFormula P N)
  | .and φ ψ | .or φ ψ => match st with
    | .left => some (s, ψ) | .right => some (s, φ) | _ => none
  | .imp φ ψ => match st with | .left => some (s, ψ) | .right => some (s.flip, φ) | _ => none
  | _ => none

/-- `IsBranchOf b s φ` asserts that `b` is a valid root-to-leaf branch of `s φ`. -/
def IsBranchOf : Branch → Polarity → HybridFormula P N → Prop
  | [], _, .var _ | [], _, .nom _ | [], _, .bot | [], _, .top => True
  | st :: b, s, φ => match st.step s φ with
    | some (_, s', ψ) => IsBranchOf b s' ψ | none => False
  | [], _, _ => False

theorem exists_isBranchOf (s : Polarity) (φ : HybridFormula P N) : ∃ b, IsBranchOf b s φ := by
  induction φ generalizing s with
  | var _ | nom _ | bot | top => exact ⟨[], trivial⟩
  | neg _ ih => exact (ih s.flip).elim fun b hb ↦ ⟨.unary :: b, hb⟩
  | and _ _ ih₁ _ | or _ _ ih₁ _ => exact (ih₁ s).elim fun b hb ↦ ⟨.left :: b, hb⟩
  | imp _ _ ih₁ _ => exact (ih₁ s.flip).elim fun b hb ↦ ⟨.left :: b, hb⟩
  | box _ ih | dia _ ih | dotDia _ ih | dotBox _ ih | blackBox _ ih | blackDia _ ih
  | blackDotBox _ ih | blackDotDia _ ih => exact (ih s).elim fun b hb ↦ ⟨.unary :: b, hb⟩

/-- `IsLeafOccBranchOf b s t p φ` holds when `b` ends at leaf `var p` with sign `t` in `s φ`. -/
def IsLeafOccBranchOf : Branch → Polarity → Polarity → P → HybridFormula P N → Prop
  | [], s, t, p, .var q => s = t ∧ q = p
  | st :: b, s, t, p, φ => match st.step s φ with
    | some (_, s', ψ) => IsLeafOccBranchOf b s' t p ψ | none => False
  | [], _, _, _, _ => False

theorem IsLeafOccBranchOf.toIsBranchOf {b : Branch} {s t : Polarity} {p : P}
    {φ : HybridFormula P N} (h : IsLeafOccBranchOf b s t p φ) : IsBranchOf b s φ := by
  induction b generalizing s φ with
  | nil => cases φ <;> simp_all [IsLeafOccBranchOf, IsBranchOf]
  | cons st tl ih =>
    simp only [IsLeafOccBranchOf, IsBranchOf] at h ⊢
    cases hst : st.step s φ with
    | none => simp [hst] at h | some x => rw [hst] at h; exact ih h

theorem exists_isLeafOccBranchOf_iff {s t : Polarity} {p : P} {φ : HybridFormula P N} :
    (∃ b, IsLeafOccBranchOf b s t p φ) ↔ φ.OccursInSigned s t p := by
  induction φ generalizing s with
  | var q => exact ⟨fun ⟨b, hb⟩ ↦ by cases b <;> simp_all [IsLeafOccBranchOf, BranchStep.step],
      fun h ↦ ⟨[], by simpa [IsLeafOccBranchOf] using h⟩⟩
  | nom _ | bot | top =>
    exact ⟨fun ⟨b, hb⟩ ↦ by cases b <;> simp [IsLeafOccBranchOf, BranchStep.step] at hb,
      fun h ↦ by simp at h⟩
  | neg _ ih | box _ ih | dia _ ih | dotDia _ ih | dotBox _ ih | blackBox _ ih
  | blackDia _ ih | blackDotBox _ ih | blackDotDia _ ih =>
    simp only [HybridFormula.occursInSigned_neg, HybridFormula.occursInSigned_box,
      HybridFormula.occursInSigned_dia, HybridFormula.occursInSigned_dotDia,
      HybridFormula.occursInSigned_dotBox, HybridFormula.occursInSigned_blackBox,
      HybridFormula.occursInSigned_blackDia, HybridFormula.occursInSigned_blackDotBox,
      HybridFormula.occursInSigned_blackDotDia, ← ih]
    refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ⟨.unary :: b, hb⟩⟩
    cases b with
    | nil => cases hb
    | cons st tl => cases st with | unary => exact ⟨tl, hb⟩ | left | right => cases hb
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [HybridFormula.occursInSigned_and, HybridFormula.occursInSigned_or,
      HybridFormula.occursInSigned_imp, ← ih₁, ← ih₂]
    refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨b, hb⟩ ↦ ⟨.left :: b, hb⟩)
      (fun ⟨b, hb⟩ ↦ ⟨.right :: b, hb⟩)⟩
    cases b with
    | nil => cases hb
    | cons st tl => cases st with
      | unary => cases hb | left => exact Or.inl ⟨tl, hb⟩ | right => exact Or.inr ⟨tl, hb⟩

/-- `IsCriticalBranchOf active ε b s p φ` holds when `b` is an $\epsilon$-critical branch of
`s φ` ending at $p \in \mathrm{active}$. -/
def IsCriticalBranchOf (active : Set P) (ε : OrderType P) (b : Branch) (s : Polarity) (p : P)
    (φ : HybridFormula P N) : Prop := p ∈ active ∧ IsLeafOccBranchOf b s (ε p) p φ

theorem exists_isCriticalBranchOf_iff {active : Set P} {ε : OrderType P} {s : Polarity} {p : P}
    {φ : HybridFormula P N} :
    (∃ b, IsCriticalBranchOf active ε b s p φ) ↔ IsEpsCriticalOcc active ε s p φ := by
  simp [IsCriticalBranchOf, IsEpsCriticalOcc, ← exists_isLeafOccBranchOf_iff]

namespace Branch
/-- List of internal signed connective nodes from root to leaf along branch `b` in `s φ`. -/
def nodes : Branch → Polarity → HybridFormula P N → List (Polarity × FormulaHead)
  | [], _, _ => []
  | st :: b, s, φ => match st.step s φ with
    | some (h, s', ψ) => (s, h) :: nodes b s' ψ | none => []
/-- Every internal node along `b` in `s φ` is a Skeleton node. -/
def IsSkeleton (b : Branch) (s : Polarity) (φ : HybridFormula P N) : Prop :=
  ∀ n ∈ nodes b s φ, IsSkeletonNode n.1 n.2
/-- Every internal node along `b` in `s φ` is an SLR node. -/
def IsSLRSkeleton (b : Branch) (s : Polarity) (φ : HybridFormula P N) : Prop :=
  ∀ n ∈ nodes b s φ, IsSLR n.1 n.2
/-- Every internal node along `b` in `s φ` is a PIA node. -/
def IsPIA (b : Branch) (s : Polarity) (φ : HybridFormula P N) : Prop :=
  ∀ n ∈ nodes b s φ, IsPIANode n.1 n.2
/-- `b` is good if its internal nodes factor as a Skeleton prefix followed by a PIA suffix. -/
def IsGood (b : Branch) (s : Polarity) (φ : HybridFormula P N) : Prop :=
  ∃ P₂ P₁, nodes b s φ = P₂ ++ P₁ ∧
    (∀ n ∈ P₂, IsSkeletonNode n.1 n.2) ∧ (∀ n ∈ P₁, IsPIANode n.1 n.2)
/-- `b` is definite good if its internal nodes factor as an SLR prefix followed by a PIA suffix. -/
def IsDefiniteGood (b : Branch) (s : Polarity) (φ : HybridFormula P N) : Prop :=
  ∃ P₂ P₁, nodes b s φ = P₂ ++ P₁ ∧ (∀ n ∈ P₂, IsSLR n.1 n.2) ∧ (∀ n ∈ P₁, IsPIANode n.1 n.2)

/-- Branch-level PIA condition including SRR sibling uniformity and dependence-order side
conditions for an $\epsilon$-critical branch ending at $p$. -/
def IsPIAWithSRR (active : Set P) (Ω : P → P → Prop) (ε : OrderType P) :
    Branch → Polarity → P → HybridFormula P N → Prop
  | [], _, _, _ => True
  | st :: b, s, p, φ => match st.step s φ with
    | none => False
    | some (h, s', ψ) => IsPIANode s h ∧
        (IsSRR s h → match st.sibling s φ with
          | some (ss, sib) => ¬ HasCriticalBranchOn active ε ss sib ∧ ∀ q ∈ sib.propVars, Ω q p
          | none => True) ∧
        IsPIAWithSRR active Ω ε b s' p ψ

/-- Parameterized branch-level good-branch condition with SRR side conditions on the PIA suffix:
`allowDelta = true` allows $\Delta$-adjoints in the Skeleton prefix; `false` restricts to SLR. -/
def IsGoodWithSRROf (allowDelta : Bool) (active : Set P) (Ω : P → P → Prop) (ε : OrderType P) :
    Branch → Polarity → P → HybridFormula P N → Prop
  | [], _, _, _ => True
  | st :: tl, s, p, φ => IsPIAWithSRR active Ω ε (st :: tl) s p φ ∨
      match st.step s φ with
      | some (h, s', ψ) => (if allowDelta then IsSkeletonNode s h else IsSLR s h) ∧
          IsGoodWithSRROf allowDelta active Ω ε tl s' p ψ
      | none => False

/-- Branch-level good-branch condition with SRR side conditions on the PIA suffix. -/
abbrev IsGoodWithSRR (active : Set P) (Ω : P → P → Prop) (ε : OrderType P)
    (b : Branch) (s : Polarity) (p : P) (φ : HybridFormula P N) : Prop :=
  IsGoodWithSRROf true active Ω ε b s p φ
/-- Branch-level definite-good-branch condition with SRR side conditions on the PIA suffix. -/
abbrev IsDefiniteGoodWithSRR (active : Set P) (Ω : P → P → Prop) (ε : OrderType P)
    (b : Branch) (s : Polarity) (p : P) (φ : HybridFormula P N) : Prop :=
  IsGoodWithSRROf false active Ω ε b s p φ

section BranchLemmas
variable {active : Set P} {Ω : P → P → Prop} {ε : OrderType P}
  {b : Branch} {s : Polarity} {p : P} {φ : HybridFormula P N}

theorem IsPIAWithSRR.toIsPIA (h : b.IsPIAWithSRR active Ω ε s p φ) : b.IsPIA s φ := by
  induction b generalizing s φ with
  | nil => intro n hn; simp [nodes] at hn
  | cons st tl ih =>
    intro n hn; simp only [IsPIAWithSRR] at h; simp only [nodes] at hn
    cases hst : st.step s φ with
    | none => simp [hst] at h
    | some x =>
      rcases x with ⟨hd, s', ψ⟩; simp only [hst] at h hn
      exact (List.mem_cons.mp hn).elim (by rintro rfl; exact h.1) (ih h.2.2 n)

theorem IsPIAWithSRR.toIsGoodWithSRROf {allowDelta : Bool} (h : b.IsPIAWithSRR active Ω ε s p φ) :
    b.IsGoodWithSRROf allowDelta active Ω ε s p φ := by
  cases b with | nil => trivial | cons _ _ => exact Or.inl h

private lemma isGoodWithSRROf_toGoodAux {allowDelta : Bool}
    (h : b.IsGoodWithSRROf allowDelta active Ω ε s p φ) :
    ∃ P₂ P₁, nodes b s φ = P₂ ++ P₁ ∧
      (∀ n ∈ P₂, if allowDelta then IsSkeletonNode n.1 n.2 else IsSLR n.1 n.2) ∧
      (∀ n ∈ P₁, IsPIANode n.1 n.2) := by
  induction b generalizing s φ with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons st tl ih =>
    rcases h with hpia | hsk
    · exact ⟨[], nodes (st :: tl) s φ, rfl, by simp, hpia.toIsPIA⟩
    · cases hst : st.step s φ with
      | none => simp [hst] at hsk
      | some x =>
        rcases x with ⟨hd, s', ψ⟩; rw [hst] at hsk
        rcases ih hsk.2 with ⟨P₂, P₁, heq, hP₂, hP₁⟩
        exact ⟨(s, hd) :: P₂, P₁, by simp [nodes, hst, heq],
          fun n hn ↦ (List.mem_cons.mp hn).elim (by rintro rfl; exact hsk.1) (hP₂ n), hP₁⟩

theorem IsGoodWithSRR.toIsGood (h : b.IsGoodWithSRR active Ω ε s p φ) : b.IsGood s φ := by
  simpa [IsGood] using isGoodWithSRROf_toGoodAux h
theorem IsDefiniteGoodWithSRR.toIsDefiniteGood (h : b.IsDefiniteGoodWithSRR active Ω ε s p φ) :
    b.IsDefiniteGood s φ := by simpa [IsDefiniteGood] using isGoodWithSRROf_toGoodAux h
end BranchLemmas
end Branch

/-- `AllNodes Q s φ` holds when every internal signed connective node in `s φ` satisfies `Q`. -/
@[simp]
def AllNodes (Q : Polarity → FormulaHead → Prop) (s : Polarity) : HybridFormula P N → Prop
  | .var _ | .nom _ | .bot | .top => True
  | .neg φ => Q s .neg ∧ AllNodes Q s.flip φ
  | .and φ ψ => Q s .and ∧ AllNodes Q s φ ∧ AllNodes Q s ψ
  | .or φ ψ => Q s .or ∧ AllNodes Q s φ ∧ AllNodes Q s ψ
  | .imp φ ψ => Q s .imp ∧ AllNodes Q s.flip φ ∧ AllNodes Q s ψ
  | .box φ => Q s .box ∧ AllNodes Q s φ | .dia φ => Q s .dia ∧ AllNodes Q s φ
  | .dotDia φ => Q s .dotDia ∧ AllNodes Q s φ | .dotBox φ => Q s .dotBox ∧ AllNodes Q s φ
  | .blackBox φ => Q s .blackBox ∧ AllNodes Q s φ | .blackDia φ => Q s .blackDia ∧ AllNodes Q s φ
  | .blackDotBox φ => Q s .blackDotBox ∧ AllNodes Q s φ
  | .blackDotDia φ => Q s .blackDotDia ∧ AllNodes Q s φ

theorem AllNodes.mono {Q₁ Q₂ : Polarity → FormulaHead → Prop} (h : ∀ s k, Q₁ s k → Q₂ s k)
    {s : Polarity} {φ : HybridFormula P N} (hφ : AllNodes Q₁ s φ) : AllNodes Q₂ s φ := by
  induction φ generalizing s with
  | var _ | nom _ | bot | top => trivial
  | neg _ ih | box _ ih | dia _ ih | dotDia _ ih | dotBox _ ih | blackBox _ ih | blackDia _ ih
  | blackDotBox _ ih | blackDotDia _ ih => exact ⟨h _ _ hφ.1, ih hφ.2⟩
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    exact ⟨h _ _ hφ.1, ih₁ hφ.2.1, ih₂ hφ.2.2⟩

/-- Structural Skeleton-tree predicate: every internal node in `s φ` is a Skeleton node. -/
def IsSkeletonTree (s : Polarity) (φ : HybridFormula P N) : Prop := AllNodes IsSkeletonNode s φ
/-- Structural SLR-Skeleton-tree predicate: every internal node in `s φ` is SLR. -/
def IsSLRSkeletonTree (s : Polarity) (φ : HybridFormula P N) : Prop := AllNodes IsSLR s φ
theorem IsSLRSkeletonTree.toIsSkeletonTree {s : Polarity} {φ : HybridFormula P N}
    (h : IsSLRSkeletonTree s φ) : IsSkeletonTree s φ := AllNodes.mono (fun _ _ ↦ Or.inr) h

/-- Binary SRR side condition: at most one child has an $\epsilon$-critical branch in `active`,
the sibling is $\epsilon^\partial$-uniform, and its variables lie $<_\Omega$-below critical leaves.
-/
def IsSRRSideCond (active : Set P) (Ω : P → P → Prop) (ε : OrderType P)
    (s₁ : Polarity) (φ : HybridFormula P N) (s₂ : Polarity) (ψ : HybridFormula P N)
    (P₁ P₂ : Prop) : Prop :=
  (¬ HasCriticalBranchOn active ε s₂ ψ ∧ P₁ ∧
      ∀ p, IsEpsCriticalOcc active ε s₁ p φ → ∀ q ∈ ψ.propVars, Ω q p) ∨
    (¬ HasCriticalBranchOn active ε s₁ φ ∧ P₂ ∧
      ∀ p, IsEpsCriticalOcc active ε s₂ p ψ → ∀ q ∈ φ.propVars, Ω q p)

/-- Structural PIA-tree predicate: every $\epsilon$-critical branch of `s φ` in `active` consists
solely of PIA nodes satisfying SRR side conditions. -/
@[simp]
def IsPIATreeOn (active : Set P) (Ω : P → P → Prop) (ε : OrderType P)
    (s : Polarity) : HybridFormula P N → Prop
  | .var _ | .nom _ | .bot | .top => True
  | .neg φ => IsPIATreeOn active Ω ε s.flip φ
  | .and φ ψ => match s with
    | .pos => IsPIATreeOn active Ω ε .pos φ ∧ IsPIATreeOn active Ω ε .pos ψ
    | .neg => IsSRRSideCond active Ω ε .neg φ .neg ψ
        (IsPIATreeOn active Ω ε .neg φ) (IsPIATreeOn active Ω ε .neg ψ)
  | .or φ ψ => match s with
    | .pos => IsSRRSideCond active Ω ε .pos φ .pos ψ
        (IsPIATreeOn active Ω ε .pos φ) (IsPIATreeOn active Ω ε .pos ψ)
    | .neg => IsPIATreeOn active Ω ε .neg φ ∧ IsPIATreeOn active Ω ε .neg ψ
  | .imp φ ψ => match s with
    | .pos => IsSRRSideCond active Ω ε .neg φ .pos ψ
        (IsPIATreeOn active Ω ε .neg φ) (IsPIATreeOn active Ω ε .pos ψ)
    | .neg => ¬ HasCriticalBranchOn active ε .pos φ ∧ ¬ HasCriticalBranchOn active ε .neg ψ
  | .box φ | .dotBox φ | .blackBox φ | .blackDotBox φ => match s with
    | .pos => IsPIATreeOn active Ω ε .pos φ | .neg => ¬ HasCriticalBranchOn active ε .neg φ
  | .dia φ | .dotDia φ | .blackDia φ | .blackDotDia φ => match s with
    | .pos => ¬ HasCriticalBranchOn active ε .pos φ | .neg => IsPIATreeOn active Ω ε .neg φ

/-- Parameterized structural inductive tree predicate (`true` = inductive, `false` = definite). -/
@[simp]
def IsGoodTreeOn (allowDelta : Bool) (active : Set P) (Ω : P → P → Prop) (ε : OrderType P)
    (s : Polarity) : HybridFormula P N → Prop
  | .var _ | .nom _ | .bot | .top => True
  | .neg φ => IsGoodTreeOn allowDelta active Ω ε s.flip φ
  | .and φ ψ => match s with
    | .pos => IsGoodTreeOn allowDelta active Ω ε .pos φ ∧
        IsGoodTreeOn allowDelta active Ω ε .pos ψ
    | .neg => if allowDelta then
        IsGoodTreeOn allowDelta active Ω ε .neg φ ∧ IsGoodTreeOn allowDelta active Ω ε .neg ψ
      else IsPIATreeOn active Ω ε .neg (.and φ ψ)
  | .or φ ψ => match s with
    | .pos => if allowDelta then
        IsGoodTreeOn allowDelta active Ω ε .pos φ ∧ IsGoodTreeOn allowDelta active Ω ε .pos ψ
      else IsPIATreeOn active Ω ε .pos (.or φ ψ)
    | .neg => IsGoodTreeOn allowDelta active Ω ε .neg φ ∧
        IsGoodTreeOn allowDelta active Ω ε .neg ψ
  | .imp φ ψ => match s with
    | .pos => IsPIATreeOn active Ω ε .pos (.imp φ ψ)
    | .neg => IsGoodTreeOn allowDelta active Ω ε .pos φ ∧
        IsGoodTreeOn allowDelta active Ω ε .neg ψ
  | .box φ | .dotBox φ | .blackBox φ | .blackDotBox φ => match s with
    | .pos => IsPIATreeOn active Ω ε .pos φ | .neg => IsGoodTreeOn allowDelta active Ω ε .neg φ
  | .dia φ | .dotDia φ | .blackDia φ | .blackDotDia φ => match s with
    | .pos => IsGoodTreeOn allowDelta active Ω ε .pos φ | .neg => IsPIATreeOn active Ω ε .neg φ

/-- Structural $(\Omega, \epsilon)$-inductive tree predicate (Skeleton above PIA). -/
abbrev IsInductiveTreeOn (active : Set P) (Ω : P → P → Prop) (ε : OrderType P)
    (s : Polarity) (φ : HybridFormula P N) : Prop := IsGoodTreeOn true active Ω ε s φ
/-- Structural definite $(\Omega, \epsilon)$-inductive tree predicate (SLR Skeleton above PIA). -/
abbrev IsDefiniteInductiveTreeOn (active : Set P) (Ω : P → P → Prop) (ε : OrderType P)
    (s : Polarity) (φ : HybridFormula P N) : Prop := IsGoodTreeOn false active Ω ε s φ
/-- `IsPIATreeOn` specialized to `Set.univ`. -/
abbrev IsPIATree (Ω : P → P → Prop) (ε : OrderType P) (s : Polarity)
    (φ : HybridFormula P N) : Prop := IsPIATreeOn Set.univ Ω ε s φ
/-- `IsInductiveTreeOn` specialized to `Set.univ`. -/
abbrev IsInductiveTree (Ω : P → P → Prop) (ε : OrderType P) (s : Polarity)
    (φ : HybridFormula P N) : Prop := IsInductiveTreeOn Set.univ Ω ε s φ
/-- `IsDefiniteInductiveTreeOn` specialized to `Set.univ`. -/
abbrev IsDefiniteInductiveTree (Ω : P → P → Prop) (ε : OrderType P) (s : Polarity)
    (φ : HybridFormula P N) : Prop := IsDefiniteInductiveTreeOn Set.univ Ω ε s φ

section TreeRelations
variable {active : Set P} {Ω : P → P → Prop} {ε : OrderType P}
  {s : Polarity} {φ : HybridFormula P N}

private lemma srr_of_not_crit {s₁ s₂ : Polarity} {ψ χ : HybridFormula P N} {P₁ P₂ : Prop}
    (h₁ : ¬ HasCriticalBranchOn active ε s₁ ψ) (h₂ : ¬ HasCriticalBranchOn active ε s₂ χ)
    (hp : P₁) : IsSRRSideCond active Ω ε s₁ ψ s₂ χ P₁ P₂ :=
  Or.inl ⟨h₂, hp, fun p hc ↦ absurd ⟨p, hc⟩ h₁⟩

theorem isPIATreeOn_of_not_hasCriticalBranchOn (h : ¬ HasCriticalBranchOn active ε s φ) :
    IsPIATreeOn active Ω ε s φ := by
  induction φ generalizing s with
  | var _ | nom _ | bot | top => trivial
  | neg _ ih => exact ih (by simpa using h)
  | and _ _ ih₁ ih₂ =>
    simp only [hasCriticalBranchOn_and, not_or] at h
    cases s with | pos => exact ⟨ih₁ h.1, ih₂ h.2⟩ | neg => exact srr_of_not_crit h.1 h.2 (ih₁ h.1)
  | or _ _ ih₁ ih₂ =>
    simp only [hasCriticalBranchOn_or, not_or] at h
    cases s with | pos => exact srr_of_not_crit h.1 h.2 (ih₁ h.1) | neg => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | imp _ _ ih₁ ih₂ =>
    simp only [hasCriticalBranchOn_imp, not_or] at h
    cases s with | pos => exact srr_of_not_crit h.1 h.2 (ih₁ h.1) | neg => exact h
  | box _ ih | dotBox _ ih | blackBox _ ih | blackDotBox _ ih =>
    cases s with | pos => exact ih h | neg => exact h
  | dia _ ih | dotDia _ ih | blackDia _ ih | blackDotDia _ ih =>
    cases s with | pos => exact h | neg => exact ih h

theorem IsPIATreeOn.toDefiniteInductiveTreeOn (h : IsPIATreeOn active Ω ε s φ) :
    IsDefiniteInductiveTreeOn active Ω ε s φ := by
  induction φ generalizing s with
  | var _ | nom _ | bot | top => trivial
  | neg _ ih => exact ih h
  | and _ _ ih₁ ih₂ => cases s with | pos => exact ⟨ih₁ h.1, ih₂ h.2⟩ | neg => exact h
  | or _ _ ih₁ ih₂ => cases s with | pos => exact h | neg => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | imp _ _ ih₁ ih₂ =>
    cases s with
    | pos => exact h
    | neg => exact ⟨ih₁ (isPIATreeOn_of_not_hasCriticalBranchOn h.1),
        ih₂ (isPIATreeOn_of_not_hasCriticalBranchOn h.2)⟩
  | box _ ih | dotBox _ ih | blackBox _ ih | blackDotBox _ ih =>
    cases s with | pos => exact h | neg => exact ih (isPIATreeOn_of_not_hasCriticalBranchOn h)
  | dia _ ih | dotDia _ ih | blackDia _ ih | blackDotDia _ ih =>
    cases s with | pos => exact ih (isPIATreeOn_of_not_hasCriticalBranchOn h) | neg => exact h

private lemma srr_toInductive {s₁ s₂ : Polarity} {ψ χ : HybridFormula P N}
    (h : IsSRRSideCond active Ω ε s₁ ψ s₂ χ
      (IsPIATreeOn active Ω ε s₁ ψ) (IsPIATreeOn active Ω ε s₂ χ))
    (ih₁ : IsDefiniteInductiveTreeOn active Ω ε s₁ ψ → IsInductiveTreeOn active Ω ε s₁ ψ)
    (ih₂ : IsDefiniteInductiveTreeOn active Ω ε s₂ χ → IsInductiveTreeOn active Ω ε s₂ χ) :
    IsInductiveTreeOn active Ω ε s₁ ψ ∧ IsInductiveTreeOn active Ω ε s₂ χ :=
  h.elim (fun ⟨hnc, hp, _⟩ ↦ ⟨ih₁ hp.toDefiniteInductiveTreeOn,
      ih₂ (isPIATreeOn_of_not_hasCriticalBranchOn hnc).toDefiniteInductiveTreeOn⟩)
    (fun ⟨hnc, hp, _⟩ ↦ ⟨ih₁ (isPIATreeOn_of_not_hasCriticalBranchOn hnc).toDefiniteInductiveTreeOn,
      ih₂ hp.toDefiniteInductiveTreeOn⟩)

theorem IsDefiniteInductiveTreeOn.toInductiveTreeOn (h : IsDefiniteInductiveTreeOn active Ω ε s φ) :
    IsInductiveTreeOn active Ω ε s φ := by
  induction φ generalizing s with
  | var _ | nom _ | bot | top => trivial
  | neg _ ih => exact ih h
  | and _ _ ih₁ ih₂ =>
    cases s with | pos => exact ⟨ih₁ h.1, ih₂ h.2⟩ | neg => exact srr_toInductive h ih₁ ih₂
  | or _ _ ih₁ ih₂ =>
    cases s with | pos => exact srr_toInductive h ih₁ ih₂ | neg => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | imp _ _ ih₁ ih₂ => cases s with | pos => exact h | neg => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | box _ ih | dotBox _ ih | blackBox _ ih | blackDotBox _ ih =>
    cases s with | pos => exact h | neg => exact ih h
  | dia _ ih | dotDia _ ih | blackDia _ ih | blackDotDia _ ih =>
    cases s with | pos => exact ih h | neg => exact h

theorem IsPIATreeOn.toInductiveTreeOn (h : IsPIATreeOn active Ω ε s φ) :
    IsInductiveTreeOn active Ω ε s φ := h.toDefiniteInductiveTreeOn.toInductiveTreeOn

private lemma allNodes_toGoodTreeOn {allowDelta : Bool}
    (h : AllNodes (fun r k ↦ if allowDelta then IsSkeletonNode r k else IsSLR r k) s φ) :
    IsGoodTreeOn allowDelta active Ω ε s φ := by
  induction φ generalizing s with
  | var _ | nom _ | bot | top => trivial
  | neg _ ih => exact ih h.2
  | and _ _ ih₁ ih₂ =>
    cases s with
    | pos => exact ⟨ih₁ h.2.1, ih₂ h.2.2⟩
    | neg => cases allowDelta with | true => exact ⟨ih₁ h.2.1, ih₂ h.2.2⟩ | false => cases h.1
  | or _ _ ih₁ ih₂ =>
    cases s with
    | neg => exact ⟨ih₁ h.2.1, ih₂ h.2.2⟩
    | pos => cases allowDelta with | true => exact ⟨ih₁ h.2.1, ih₂ h.2.2⟩ | false => cases h.1
  | imp _ _ ih₁ ih₂ =>
    cases s with
    | neg => exact ⟨ih₁ h.2.1, ih₂ h.2.2⟩
    | pos => cases allowDelta <;> simp_all [IsDeltaAdjoint, IsSLR]
  | box _ ih | dotBox _ ih | blackBox _ ih | blackDotBox _ ih =>
    cases s with
    | neg => exact ih h.2
    | pos => cases allowDelta <;> simp_all [IsDeltaAdjoint, IsSLR]
  | dia _ ih | dotDia _ ih | blackDia _ ih | blackDotDia _ ih =>
    cases s with
    | pos => exact ih h.2
    | neg => cases allowDelta <;> simp_all [IsDeltaAdjoint, IsSLR]

theorem IsSkeletonTree.toInductiveTreeOn (h : IsSkeletonTree s φ)
    (active : Set P) (Ω : P → P → Prop) (ε : OrderType P) :
    IsInductiveTreeOn active Ω ε s φ := allNodes_toGoodTreeOn (allowDelta := true) h
theorem IsSLRSkeletonTree.toDefiniteInductiveTreeOn (h : IsSLRSkeletonTree s φ)
    (active : Set P) (Ω : P → P → Prop) (ε : OrderType P) :
    IsDefiniteInductiveTreeOn active Ω ε s φ := allNodes_toGoodTreeOn (allowDelta := false) h
end TreeRelations

theorem allNodes_iff_branches (Q : Polarity → FormulaHead → Prop)
    {s : Polarity} {φ : HybridFormula P N} :
    AllNodes Q s φ ↔ ∀ b, IsBranchOf b s φ → ∀ n ∈ Branch.nodes b s φ, Q n.1 n.2 := by
  induction φ generalizing s with
  | var _ | nom _ | bot | top =>
    exact ⟨fun _ b hb n hn ↦ by cases b <;> simp_all [IsBranchOf, Branch.nodes, BranchStep.step],
      fun _ ↦ trivial⟩
  | neg ψ ih | box ψ ih | dia ψ ih | dotDia ψ ih | dotBox ψ ih | blackBox ψ ih
  | blackDia ψ ih | blackDotBox ψ ih | blackDotDia ψ ih =>
    refine ⟨fun ⟨hq, h₁⟩ b hb n hn ↦ ?_, fun h ↦
      ⟨(exists_isBranchOf _ ψ).elim fun b hb ↦ h (.unary :: b) hb (_, _) (List.mem_cons_self ..),
        ih.mpr fun b hb n hn ↦ h (.unary :: b) hb n (List.mem_cons_of_mem _ hn)⟩⟩
    cases b with
    | nil => cases hb
    | cons st tl =>
      cases st with
      | left | right => cases hb
      | unary =>
        simp only [Branch.nodes, BranchStep.step, List.mem_cons] at hn
        exact hn.elim (by rintro rfl; exact hq) (ih.mp h₁ tl hb n)
  | and ψ χ ih₁ ih₂ | or ψ χ ih₁ ih₂ | imp ψ χ ih₁ ih₂ =>
    refine ⟨fun ⟨hq, h₁, h₂⟩ b hb n hn ↦ ?_, fun h ↦
      ⟨(exists_isBranchOf _ ψ).elim fun b hb ↦ h (.left :: b) hb (_, _) (List.mem_cons_self ..),
        ih₁.mpr fun b hb n hn ↦ h (.left :: b) hb n (List.mem_cons_of_mem _ hn),
        ih₂.mpr fun b hb n hn ↦ h (.right :: b) hb n (List.mem_cons_of_mem _ hn)⟩⟩
    cases b with
    | nil => cases hb
    | cons st tl =>
      cases st with
      | unary => cases hb
      | left =>
        simp only [Branch.nodes, BranchStep.step, List.mem_cons] at hn
        exact hn.elim (by rintro rfl; exact hq) (ih₁.mp h₁ tl hb n)
      | right =>
        simp only [Branch.nodes, BranchStep.step, List.mem_cons] at hn
        exact hn.elim (by rintro rfl; exact hq) (ih₂.mp h₂ tl hb n)

theorem isSkeletonTree_iff_branches {s : Polarity} {φ : HybridFormula P N} :
    IsSkeletonTree s φ ↔ ∀ b, IsBranchOf b s φ → b.IsSkeleton s φ :=
  allNodes_iff_branches IsSkeletonNode
theorem isSLRSkeletonTree_iff_branches {s : Polarity} {φ : HybridFormula P N} :
    IsSLRSkeletonTree s φ ↔ ∀ b, IsBranchOf b s φ → b.IsSLRSkeleton s φ :=
  allNodes_iff_branches IsSLR

section BranchEquivalences
variable {active : Set P} {Ω : P → P → Prop} {ε : OrderType P}

private lemma not_hasCriticalBranchOn_iff_forall {s : Polarity} {φ : HybridFormula P N} :
    ¬ HasCriticalBranchOn active ε s φ ↔ ∀ b p, IsCriticalBranchOf active ε b s p φ → False :=
  ⟨fun h b p hb ↦ h ⟨p, exists_isCriticalBranchOf_iff.mp ⟨b, hb⟩⟩,
   fun h ⟨p, hp⟩ ↦ (exists_isCriticalBranchOf_iff.mpr hp).elim fun b hb ↦ h b p hb⟩

private lemma forall_crit_unary {s s' : Polarity} {φ ψ : HybridFormula P N} {R : Branch → P → Prop}
    (hstep : ∀ b p, IsCriticalBranchOf active ε b s p φ ↔
      ∃ tl, b = .unary :: tl ∧ IsCriticalBranchOf active ε tl s' p ψ := by
      intro b p; cases b with
      | nil => simp [IsCriticalBranchOf, IsLeafOccBranchOf]
      | cons st _ => cases st <;> simp [IsCriticalBranchOf, IsLeafOccBranchOf, BranchStep.step]) :
    (∀ b p, IsCriticalBranchOf active ε b s p φ → R b p) ↔
      (∀ b p, IsCriticalBranchOf active ε b s' p ψ → R (.unary :: b) p) :=
  ⟨fun h b p hb ↦ h (.unary :: b) p ((hstep _ _).mpr ⟨b, rfl, hb⟩),
   fun h b p hb ↦ ((hstep b p).mp hb).elim fun tl ⟨he, htl⟩ ↦ he ▸ h tl p htl⟩

private lemma forall_crit_binary {s s₁ s₂ : Polarity} {φ ψ χ : HybridFormula P N}
    {R : Branch → P → Prop}
    (hstep : ∀ b p, IsCriticalBranchOf active ε b s p φ ↔
      (∃ tl, b = .left :: tl ∧ IsCriticalBranchOf active ε tl s₁ p ψ) ∨
      (∃ tl, b = .right :: tl ∧ IsCriticalBranchOf active ε tl s₂ p χ) := by
      intro b p; cases b with
      | nil => simp [IsCriticalBranchOf, IsLeafOccBranchOf]
      | cons st _ => cases st <;> simp [IsCriticalBranchOf, IsLeafOccBranchOf, BranchStep.step]) :
    (∀ b p, IsCriticalBranchOf active ε b s p φ → R b p) ↔
      (∀ b p, IsCriticalBranchOf active ε b s₁ p ψ → R (.left :: b) p) ∧
      (∀ b p, IsCriticalBranchOf active ε b s₂ p χ → R (.right :: b) p) :=
  ⟨fun h ↦ ⟨fun b p hb ↦ h (.left :: b) p ((hstep _ _).mpr (Or.inl ⟨b, rfl, hb⟩)),
     fun b p hb ↦ h (.right :: b) p ((hstep _ _).mpr (Or.inr ⟨b, rfl, hb⟩))⟩,
   fun ⟨h₁, h₂⟩ b p hb ↦ ((hstep b p).mp hb).elim
     (fun ⟨tl, he, ht⟩ ↦ he ▸ h₁ tl p ht) (fun ⟨tl, he, ht⟩ ↦ he ▸ h₂ tl p ht)⟩

private lemma isSRRSideCond_iff_branches {s₁ s₂ : Polarity} {φ ψ : HybridFormula P N}
    (ih₁ : IsPIATreeOn active Ω ε s₁ φ ↔
      ∀ b p, IsCriticalBranchOf active ε b s₁ p φ → b.IsPIAWithSRR active Ω ε s₁ p φ)
    (ih₂ : IsPIATreeOn active Ω ε s₂ ψ ↔
      ∀ b p, IsCriticalBranchOf active ε b s₂ p ψ → b.IsPIAWithSRR active Ω ε s₂ p ψ) :
    IsSRRSideCond active Ω ε s₁ φ s₂ ψ
        (IsPIATreeOn active Ω ε s₁ φ) (IsPIATreeOn active Ω ε s₂ ψ) ↔
      (∀ b p, IsCriticalBranchOf active ε b s₁ p φ → ¬ HasCriticalBranchOn active ε s₂ ψ ∧
          (∀ q ∈ ψ.propVars, Ω q p) ∧ b.IsPIAWithSRR active Ω ε s₁ p φ) ∧
      (∀ b p, IsCriticalBranchOf active ε b s₂ p ψ → ¬ HasCriticalBranchOn active ε s₁ φ ∧
          (∀ q ∈ φ.propVars, Ω q p) ∧ b.IsPIAWithSRR active Ω ε s₂ p ψ) := by
  refine ⟨fun h ↦ h.elim
      (fun ⟨hnc, hpia, hΩ⟩ ↦ ⟨fun b p hb ↦ ⟨hnc, hΩ p (exists_isCriticalBranchOf_iff.mp ⟨b, hb⟩),
          ih₁.mp hpia b p hb⟩,
        fun b p hb ↦ absurd ⟨p, exists_isCriticalBranchOf_iff.mp ⟨b, hb⟩⟩ hnc⟩)
      (fun ⟨hnc, hpia, hΩ⟩ ↦ ⟨fun b p hb ↦ absurd ⟨p, exists_isCriticalBranchOf_iff.mp ⟨b, hb⟩⟩ hnc,
        fun b p hb ↦ ⟨hnc, hΩ p (exists_isCriticalBranchOf_iff.mp ⟨b, hb⟩),
          ih₂.mp hpia b p hb⟩⟩),
    fun ⟨hL, hR⟩ ↦ ?_⟩
  by_cases hc₁ : HasCriticalBranchOn active ε s₁ φ
  · rcases hc₁ with ⟨p₀, hp₀⟩; rcases exists_isCriticalBranchOf_iff.mpr hp₀ with ⟨b₀, hb₀⟩
    exact Or.inl ⟨(hL b₀ p₀ hb₀).1, ih₁.mpr fun b p hb ↦ (hL b p hb).2.2,
      fun p hp ↦ (exists_isCriticalBranchOf_iff.mpr hp).elim fun b hb ↦ (hL b p hb).2.1⟩
  · exact Or.inr ⟨hc₁, ih₂.mpr fun b p hb ↦ (hR b p hb).2.2,
      fun p hp ↦ (exists_isCriticalBranchOf_iff.mpr hp).elim fun b hb ↦ (hR b p hb).2.1⟩

/-- Equivalence between structural `IsPIATreeOn` and the branch-based PIA-with-SRR condition. -/
theorem isPIATreeOn_iff_branches {s : Polarity} {φ : HybridFormula P N} :
    IsPIATreeOn active Ω ε s φ ↔
      ∀ b p, IsCriticalBranchOf active ε b s p φ → b.IsPIAWithSRR active Ω ε s p φ := by
  induction φ generalizing s with
  | var _ | nom _ | bot | top =>
    refine ⟨fun _ b p hb ↦ ?_, fun _ ↦ trivial⟩
    cases b with
    | nil => trivial
    | cons _ _ => simp [IsCriticalBranchOf, IsLeafOccBranchOf, BranchStep.step] at hb
  | neg ψ ih =>
    rw [forall_crit_unary (s' := s.flip) (ψ := ψ)]
    cases s <;> simpa [Branch.IsPIAWithSRR, BranchStep.step, IsSRA, IsSRR] using ih
  | and ψ χ ih₁ ih₂ =>
    rw [forall_crit_binary (s₁ := s) (s₂ := s) (ψ := ψ) (χ := χ)]
    cases s with
    | pos => simpa [Branch.IsPIAWithSRR, BranchStep.step, IsSRA, IsSRR] using and_congr ih₁ ih₂
    | neg =>
      simpa [Branch.IsPIAWithSRR, BranchStep.step, BranchStep.sibling, IsSRA, IsSRR, and_assoc]
        using isSRRSideCond_iff_branches ih₁ ih₂
  | or ψ χ ih₁ ih₂ =>
    rw [forall_crit_binary (s₁ := s) (s₂ := s) (ψ := ψ) (χ := χ)]
    cases s with
    | pos =>
      simpa [Branch.IsPIAWithSRR, BranchStep.step, BranchStep.sibling, IsSRA, IsSRR, and_assoc]
        using isSRRSideCond_iff_branches ih₁ ih₂
    | neg => simpa [Branch.IsPIAWithSRR, BranchStep.step, IsSRA, IsSRR] using and_congr ih₁ ih₂
  | imp ψ χ ih₁ ih₂ =>
    rw [forall_crit_binary (s₁ := s.flip) (s₂ := s) (ψ := ψ) (χ := χ)]
    cases s with
    | pos =>
      simpa [Branch.IsPIAWithSRR, BranchStep.step, BranchStep.sibling, IsSRA, IsSRR, and_assoc]
        using isSRRSideCond_iff_branches ih₁ ih₂
    | neg =>
      simp only [IsPIATreeOn, Branch.IsPIAWithSRR, BranchStep.step, isPIANode_iff, IsSRA, IsSRR,
        Polarity.flip_neg, or_self, false_and, not_hasCriticalBranchOn_iff_forall]
  | box ψ ih | dotBox ψ ih | blackBox ψ ih | blackDotBox ψ ih =>
    rw [forall_crit_unary (s' := s) (ψ := ψ)]
    cases s with
    | pos => simpa [Branch.IsPIAWithSRR, BranchStep.step, IsSRA, IsSRR] using ih
    | neg =>
      simpa [Branch.IsPIAWithSRR, BranchStep.step, IsSRA, IsSRR] using
        (not_hasCriticalBranchOn_iff_forall (active := active) (ε := ε) (s := .neg) (φ := ψ))
  | dia ψ ih | dotDia ψ ih | blackDia ψ ih | blackDotDia ψ ih =>
    rw [forall_crit_unary (s' := s) (ψ := ψ)]
    cases s with
    | pos =>
      simpa [Branch.IsPIAWithSRR, BranchStep.step, IsSRA, IsSRR] using
        (not_hasCriticalBranchOn_iff_forall (active := active) (ε := ε) (s := .pos) (φ := ψ))
    | neg => simpa [Branch.IsPIAWithSRR, BranchStep.step, IsSRA, IsSRR] using ih

private lemma isPIAWithSRR_tail {st : BranchStep} {tl : Branch} {s s' : Polarity}
    {hd : FormulaHead} {p : P} {φ ψ : HybridFormula P N}
    (hst : st.step s φ = some (hd, s', ψ))
    (h : Branch.IsPIAWithSRR active Ω ε (st :: tl) s p φ) :
    Branch.IsPIAWithSRR active Ω ε tl s' p ψ := by
  simp only [Branch.IsPIAWithSRR, hst] at h; exact h.2.2

private lemma isGood_step_iff {allowDelta : Bool} {st : BranchStep} {tl : Branch}
    {s s' : Polarity} {hd : FormulaHead} {p : P} {φ ψ : HybridFormula P N}
    (hst : st.step s φ = some (hd, s', ψ))
    (hsk : if allowDelta then IsSkeletonNode s hd else IsSLR s hd) :
    Branch.IsGoodWithSRROf allowDelta active Ω ε tl s' p ψ ↔
      Branch.IsGoodWithSRROf allowDelta active Ω ε (st :: tl) s p φ :=
  ⟨fun h ↦ Or.inr (by simp only [hst]; exact ⟨hsk, h⟩),
   fun h ↦ h.elim (fun hp ↦ (isPIAWithSRR_tail hst hp).toIsGoodWithSRROf)
     (fun hs ↦ by simp only [hst] at hs; exact hs.2)⟩

private lemma isGood_eq_pia {allowDelta : Bool} {s : Polarity} {φ : HybridFormula P N}
    (hp : IsGoodTreeOn allowDelta active Ω ε s φ ↔ IsPIATreeOn active Ω ε s φ)
    (hnonil : ∀ p, ¬ IsCriticalBranchOf active ε [] s p φ)
    (heq : ∀ st tl p, Branch.IsGoodWithSRROf allowDelta active Ω ε (st :: tl) s p φ ↔
      Branch.IsPIAWithSRR active Ω ε (st :: tl) s p φ) :
    IsGoodTreeOn allowDelta active Ω ε s φ ↔
      ∀ b p, IsCriticalBranchOf active ε b s p φ →
        b.IsGoodWithSRROf allowDelta active Ω ε s p φ := by
  rw [hp, isPIATreeOn_iff_branches]
  refine forall₂_congr fun b p ↦ imp_congr_right fun hb ↦ ?_
  cases b with | nil => exact absurd hb (hnonil p) | cons st tl => exact (heq st tl p).symm

private lemma isGoodTreeOn_iff_branches (allowDelta : Bool) {s : Polarity} {φ : HybridFormula P N} :
    IsGoodTreeOn allowDelta active Ω ε s φ ↔
      ∀ b p, IsCriticalBranchOf active ε b s p φ →
        b.IsGoodWithSRROf allowDelta active Ω ε s p φ := by
  induction φ generalizing s with
  | var _ | nom _ | bot | top =>
    refine ⟨fun _ b p hb ↦ ?_, fun _ ↦ trivial⟩
    cases b with
    | nil => trivial
    | cons _ _ => simp [IsCriticalBranchOf, IsLeafOccBranchOf, BranchStep.step] at hb
  | neg ψ ih =>
    rw [forall_crit_unary (s' := s.flip) (ψ := ψ), IsGoodTreeOn, ih]
    exact forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦
      isGood_step_iff rfl (by cases s <;> cases allowDelta <;> simp [IsDeltaAdjoint, IsSLR])
  | and ψ χ ih₁ ih₂ =>
    cases s with
    | pos =>
      rw [forall_crit_binary (s₁ := .pos) (s₂ := .pos) (ψ := ψ) (χ := χ), IsGoodTreeOn, ih₁, ih₂]
      refine and_congr ?_ ?_ <;> exact forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦
        isGood_step_iff rfl (by cases allowDelta <;> simp [IsDeltaAdjoint, IsSLR])
    | neg =>
      cases allowDelta with
      | false =>
        exact isGood_eq_pia Iff.rfl (fun _ h ↦ h.2)
          (fun st _ _ ↦ by cases st <;> simp [Branch.IsGoodWithSRROf, BranchStep.step, IsSLR])
      | true =>
        rw [forall_crit_binary (s₁ := .neg) (s₂ := .neg) (ψ := ψ) (χ := χ), IsGoodTreeOn]
        simp only [↓reduceIte, ih₁, ih₂]
        refine and_congr ?_ ?_ <;> exact forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦
          isGood_step_iff rfl (by simp [IsDeltaAdjoint, IsSLR])
  | or ψ χ ih₁ ih₂ =>
    cases s with
    | pos =>
      cases allowDelta with
      | false =>
        exact isGood_eq_pia Iff.rfl (fun _ h ↦ h.2)
          (fun st _ _ ↦ by cases st <;> simp [Branch.IsGoodWithSRROf, BranchStep.step, IsSLR])
      | true =>
        rw [forall_crit_binary (s₁ := .pos) (s₂ := .pos) (ψ := ψ) (χ := χ), IsGoodTreeOn]
        simp only [↓reduceIte, ih₁, ih₂]
        refine and_congr ?_ ?_ <;> exact forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦
          isGood_step_iff rfl (by simp [IsDeltaAdjoint, IsSLR])
    | neg =>
      rw [forall_crit_binary (s₁ := .neg) (s₂ := .neg) (ψ := ψ) (χ := χ), IsGoodTreeOn, ih₁, ih₂]
      refine and_congr ?_ ?_ <;> exact forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦
        isGood_step_iff rfl (by cases allowDelta <;> simp [IsDeltaAdjoint, IsSLR])
  | imp ψ χ ih₁ ih₂ =>
    cases s with
    | pos =>
      exact isGood_eq_pia Iff.rfl (fun _ h ↦ h.2) (fun st _ _ ↦ by
        cases st <;> cases allowDelta <;>
          simp [Branch.IsGoodWithSRROf, BranchStep.step, IsDeltaAdjoint, IsSLR])
    | neg =>
      rw [forall_crit_binary (s₁ := .pos) (s₂ := .neg) (ψ := ψ) (χ := χ), IsGoodTreeOn, ih₁, ih₂]
      refine and_congr ?_ ?_ <;> exact forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦
        isGood_step_iff rfl (by cases allowDelta <;> simp [IsDeltaAdjoint, IsSLR])
  | box ψ ih | dotBox ψ ih | blackBox ψ ih | blackDotBox ψ ih =>
    cases s with
    | pos =>
      exact isGood_eq_pia Iff.rfl (fun _ h ↦ h.2) (fun st _ _ ↦ by
        cases st <;> cases allowDelta <;>
          simp [Branch.IsGoodWithSRROf, BranchStep.step, IsDeltaAdjoint, IsSLR])
    | neg =>
      rw [forall_crit_unary (s' := .neg) (ψ := ψ), IsGoodTreeOn, ih]
      exact forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦
        isGood_step_iff rfl (by cases allowDelta <;> simp [IsDeltaAdjoint, IsSLR])
  | dia ψ ih | dotDia ψ ih | blackDia ψ ih | blackDotDia ψ ih =>
    cases s with
    | pos =>
      rw [forall_crit_unary (s' := .pos) (ψ := ψ), IsGoodTreeOn, ih]
      exact forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦
        isGood_step_iff rfl (by cases allowDelta <;> simp [IsDeltaAdjoint, IsSLR])
    | neg =>
      exact isGood_eq_pia Iff.rfl (fun _ h ↦ h.2) (fun st _ _ ↦ by
        cases st <;> cases allowDelta <;>
          simp [Branch.IsGoodWithSRROf, BranchStep.step, IsDeltaAdjoint, IsSLR])

theorem isInductiveTreeOn_iff_branches {s : Polarity} {φ : HybridFormula P N} :
    IsInductiveTreeOn active Ω ε s φ ↔
      ∀ b p, IsCriticalBranchOf active ε b s p φ → b.IsGoodWithSRR active Ω ε s p φ :=
  isGoodTreeOn_iff_branches true
theorem isDefiniteInductiveTreeOn_iff_branches {s : Polarity} {φ : HybridFormula P N} :
    IsDefiniteInductiveTreeOn active Ω ε s φ ↔
      ∀ b p, IsCriticalBranchOf active ε b s p φ → b.IsDefiniteGoodWithSRR active Ω ε s p φ :=
  isGoodTreeOn_iff_branches false
end BranchEquivalences
end ClassificationAndTrees

/-! ## Section 3: Receiving, Solvable, and Inductive Quasi-Inequalities -/

section ReceivingSolvableInductive
variable {P : Type u} {N : Type v} {active : Set P} {Ω : P → P → Prop} {ε : OrderType P}

namespace Inequality
/-- $\phi \triangleleft \psi$ is receiving on `active` if $-\phi, +\psi$ are
$\epsilon^\partial$-uniform. -/
def IsReceivingOn (active : Set P) (ε : OrderType P) (ineq : Inequality P N) : Prop :=
  IsEpsUniformOn active ε.dual .neg ineq.lhs ∧ IsEpsUniformOn active ε.dual .pos ineq.rhs
/-- $\phi \triangleleft \psi$ is left-solvable on `active`: $+\psi$ is $\epsilon^\partial$-uniform,
$-\phi$ has a critical branch and is PIA, and $\psi$'s variables lie $<_\Omega$-below $-\phi$'s
critical leaves. -/
def IsSolvableLeftOn (active : Set P) (Ω : P → P → Prop) (ε : OrderType P)
    (ineq : Inequality P N) : Prop :=
  IsEpsUniformOn active ε.dual .pos ineq.rhs ∧ HasCriticalBranchOn active ε .neg ineq.lhs ∧
    IsPIATreeOn active Ω ε .neg ineq.lhs ∧
    ∀ p, IsEpsCriticalOcc active ε .neg p ineq.lhs → ∀ q ∈ ineq.rhs.propVars, Ω q p
/-- $\phi \triangleleft \psi$ is right-solvable on `active` (symmetric to `IsSolvableLeftOn`). -/
def IsSolvableRightOn (active : Set P) (Ω : P → P → Prop) (ε : OrderType P)
    (ineq : Inequality P N) : Prop :=
  IsEpsUniformOn active ε.dual .neg ineq.lhs ∧ HasCriticalBranchOn active ε .pos ineq.rhs ∧
    IsPIATreeOn active Ω ε .pos ineq.rhs ∧
    ∀ p, IsEpsCriticalOcc active ε .pos p ineq.rhs → ∀ q ∈ ineq.lhs.propVars, Ω q p
/-- An inequality is solvable on `active` if it is left- or right-solvable. -/
def IsSolvableOn (active : Set P) (Ω : P → P → Prop) (ε : OrderType P)
    (ineq : Inequality P N) : Prop :=
  ineq.IsSolvableLeftOn active Ω ε ∨ ineq.IsSolvableRightOn active Ω ε
/-- `IsReceivingOn` specialized to `Set.univ`. -/
abbrev IsReceiving (ε : OrderType P) (ineq : Inequality P N) : Prop := ineq.IsReceivingOn Set.univ ε
/-- `IsSolvableLeftOn` specialized to `Set.univ`. -/
abbrev IsSolvableLeft (Ω : P → P → Prop) (ε : OrderType P) (ineq : Inequality P N) : Prop :=
  ineq.IsSolvableLeftOn Set.univ Ω ε
/-- `IsSolvableRightOn` specialized to `Set.univ`. -/
abbrev IsSolvableRight (Ω : P → P → Prop) (ε : OrderType P) (ineq : Inequality P N) : Prop :=
  ineq.IsSolvableRightOn Set.univ Ω ε
/-- `IsSolvableOn` specialized to `Set.univ`. -/
abbrev IsSolvable (Ω : P → P → Prop) (ε : OrderType P) (ineq : Inequality P N) : Prop :=
  ineq.IsSolvableOn Set.univ Ω ε

theorem isReceivingOn_rewriteSubord_iff {ineq : Inequality P N} :
    ineq.rewriteSubord.IsReceivingOn active ε ↔ ineq.IsReceivingOn active ε := by
  rcases ineq with ⟨θ, _ | _, η⟩ <;> simp [IsReceivingOn, IsEpsUniformOn]
theorem isSolvableLeftOn_rewriteSubord_iff {ineq : Inequality P N} :
    ineq.rewriteSubord.IsSolvableLeftOn active Ω ε ↔ ineq.IsSolvableLeftOn active Ω ε := by
  rcases ineq with ⟨θ, _ | _, η⟩ <;> simp [IsSolvableLeftOn, IsEpsCriticalOcc]
theorem isSolvableRightOn_rewriteSubord_iff {ineq : Inequality P N} :
    ineq.rewriteSubord.IsSolvableRightOn active Ω ε ↔ ineq.IsSolvableRightOn active Ω ε := by
  rcases ineq with ⟨θ, _ | _, η⟩ <;> simp [IsSolvableRightOn, IsEpsUniformOn]
theorem isSolvableOn_rewriteSubord_iff {ineq : Inequality P N} :
    ineq.rewriteSubord.IsSolvableOn active Ω ε ↔ ineq.IsSolvableOn active Ω ε := by
  simp only [IsSolvableOn, isSolvableLeftOn_rewriteSubord_iff, isSolvableRightOn_rewriteSubord_iff]
theorem isInductiveTreeOn_rewriteSubord_iff {ineq : Inequality P N} :
    (IsInductiveTreeOn active Ω ε .pos ineq.rewriteSubord.lhs ∧
        IsInductiveTreeOn active Ω ε .neg ineq.rewriteSubord.rhs) ↔
      (IsInductiveTreeOn active Ω ε .pos ineq.lhs ∧
        IsInductiveTreeOn active Ω ε .neg ineq.rhs) := by
  rcases ineq with ⟨θ, _ | _, η⟩ <;> simp
theorem isDefiniteInductiveTreeOn_rewriteSubord_iff {ineq : Inequality P N} :
    (IsDefiniteInductiveTreeOn active Ω ε .pos ineq.rewriteSubord.lhs ∧
        IsDefiniteInductiveTreeOn active Ω ε .neg ineq.rewriteSubord.rhs) ↔
      (IsDefiniteInductiveTreeOn active Ω ε .pos ineq.lhs ∧
        IsDefiniteInductiveTreeOn active Ω ε .neg ineq.rhs) := by
  rcases ineq with ⟨θ, _ | _, η⟩ <;> simp
end Inequality

namespace QuasiInequality
/-- A quasi-inequality is $(\Omega, \epsilon)$-inductive if $\Omega$ is a dependence order, every
antecedent is receiving or solvable, and $+\alpha, -\beta$ are inductive for every consequent. -/
def IsInductive (Ω : P → P → Prop) (ε : OrderType P) (q : QuasiInequality P N) : Prop :=
  IsDependenceOrder Ω ∧
    (∀ ineq ∈ q.antecedents, ineq.IsReceiving ε ∨ ineq.IsSolvable Ω ε) ∧
    (∀ cons ∈ q.consequents,
      IsInductiveTree Ω ε .pos cons.lhs ∧ IsInductiveTree Ω ε .neg cons.rhs)
/-- Existential $(\Omega, \epsilon)$-inductiveness of a quasi-inequality. -/
def IsInductiveAny (q : QuasiInequality P N) : Prop := ∃ Ω ε, q.IsInductive Ω ε

theorem isInductive_rewriteSubord_map {q : QuasiInequality P N} (h : q.IsInductive Ω ε) :
    QuasiInequality.IsInductive Ω ε
      ⟨q.antecedents.map Inequality.rewriteSubord,
        q.consequents.map Inequality.rewriteSubord⟩ := by
  rcases h with ⟨hΩ, ha, hc⟩
  refine ⟨hΩ, fun i hi ↦ ?_, fun c hcm ↦ ?_⟩
  · rcases List.mem_map.mp hi with ⟨o, ho, rfl⟩
    exact (ha o ho).imp Inequality.isReceivingOn_rewriteSubord_iff.mpr
      Inequality.isSolvableOn_rewriteSubord_iff.mpr
  · rcases List.mem_map.mp hcm with ⟨o, ho, rfl⟩
    exact Inequality.isInductiveTreeOn_rewriteSubord_iff.mpr (hc o ho)

/-- $(\Omega, \epsilon)$-restricted inductive quasi-inequality: inductive and free of nominals,
black connectives, and non-black dotted connectives. -/
def IsRestrictedInductive (Ω : P → P → Prop) (ε : OrderType P) (q : QuasiInequality P N) : Prop :=
  q.IsInductive Ω ε ∧ q.HasNoNominals ∧ q.HasNoBlack ∧ q.HasNoDotted
/-- Existential restricted inductiveness of a quasi-inequality. -/
def IsRestrictedInductiveAny (q : QuasiInequality P N) : Prop :=
  ∃ Ω ε, q.IsRestrictedInductive Ω ε
end QuasiInequality
end ReceivingSolvableInductive

/-! ## Section 4: Syntactically Closed/Open Formulas and Topological Correctness -/

section SyntacticTopologicalCorrectness
variable {P : Type u} {N : Type v}

namespace HybridFormula
/-- Signed syntactic topological classification (`.pos` = syntactically closed, `.neg` = open). -/
@[simp, grind =]
def IsSyntacticallySigned (s : Polarity) : HybridFormula P N → Prop
  | .var _ | .bot | .top => True
  | .nom _ => s = .pos
  | .neg φ => φ.IsSyntacticallySigned s.flip
  | .and φ ψ | .or φ ψ => φ.IsSyntacticallySigned s ∧ ψ.IsSyntacticallySigned s
  | .imp φ ψ => φ.IsSyntacticallySigned s.flip ∧ ψ.IsSyntacticallySigned s
  | .box φ | .dia φ => φ.IsSyntacticallySigned s
  | .dotDia φ | .blackDia φ | .blackDotDia φ => s = .pos ∧ φ.IsSyntacticallySigned .pos
  | .dotBox φ | .blackBox φ | .blackDotBox φ => s = .neg ∧ φ.IsSyntacticallySigned .neg

/-- A formula is syntactically closed (`IsSyntacticallySigned .pos`). -/
abbrev IsSyntacticallyClosed (φ : HybridFormula P N) : Prop := φ.IsSyntacticallySigned .pos
/-- A formula is syntactically open (`IsSyntacticallySigned .neg`). -/
abbrev IsSyntacticallyOpen (φ : HybridFormula P N) : Prop := φ.IsSyntacticallySigned .neg
end HybridFormula

theorem isSyntacticallySigned_of_noNom_noBlack_noDotted {φ : HybridFormula P N}
    (hnn : φ.HasNoNominals) (hnb : φ.HasNoBlack) (hnd : φ.HasNoDotted) (s : Polarity) :
    φ.IsSyntacticallySigned s := by
  induction φ generalizing s with
  | var _ | bot | top => trivial | nom _ => cases hnn | neg _ ih => exact ih hnn hnb hnd s.flip
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact ⟨ih₁ hnn.1 hnb.1 hnd.1 s, ih₂ hnn.2 hnb.2 hnd.2 s⟩
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁ hnn.1 hnb.1 hnd.1 s.flip, ih₂ hnn.2 hnb.2 hnd.2 s⟩
  | box _ ih | dia _ ih => exact ih hnn hnb hnd s | dotDia _ | dotBox _ => cases hnd
  | blackBox _ | blackDia _ | blackDotBox _ | blackDotDia _ => cases hnb

theorem isSyntacticallySigned_disjList {s : Polarity} {l : List (HybridFormula P N)}
    (h : ∀ θ ∈ l, θ.IsSyntacticallySigned s) : (HybridFormula.disjList l).IsSyntacticallySigned s :=
  match l with
  | [] => trivial | [θ] => by simpa using h θ (by simp)
  | θ₁ :: θ₂ :: tl =>
    ⟨h θ₁ (by simp), isSyntacticallySigned_disjList (fun θ hθ ↦ h θ (by simp [hθ]))⟩
theorem isSyntacticallyClosed_disjList {l : List (HybridFormula P N)}
    (h : ∀ θ ∈ l, θ.IsSyntacticallyClosed) : (HybridFormula.disjList l).IsSyntacticallyClosed :=
  isSyntacticallySigned_disjList h
theorem isSyntacticallySigned_conjList {s : Polarity} {l : List (HybridFormula P N)}
    (h : ∀ θ ∈ l, θ.IsSyntacticallySigned s) :
    (HybridFormula.conjList l).IsSyntacticallySigned s := by
  induction l with
  | nil => trivial
  | cons θ tl ih => exact ⟨h θ (by simp), ih (fun ψ hψ ↦ h ψ (List.mem_cons_of_mem _ hψ))⟩
theorem isSyntacticallyOpen_conjList {l : List (HybridFormula P N)}
    (h : ∀ θ ∈ l, θ.IsSyntacticallyOpen) : (HybridFormula.conjList l).IsSyntacticallyOpen :=
  isSyntacticallySigned_conjList h

private lemma isSyntacticallySigned_subst_aux {s : Polarity} {p : P} {φ η : HybridFormula P N}
    (hφ : φ.IsSyntacticallySigned s) :
    (φ.IsPositiveIn p → η.IsSyntacticallySigned s → (φ.subst p η).IsSyntacticallySigned s) ∧
      (φ.IsNegativeIn p → η.IsSyntacticallySigned s.flip →
        (φ.subst p η).IsSyntacticallySigned s) := by
  classical
  induction φ generalizing s with
  | var q => exact ⟨fun _ hη ↦ by by_cases hq : q = p <;> simp_all,
      fun hneg _ ↦ by simp [show q ≠ p from fun hq ↦ hneg (by simp [hq])]⟩
  | nom _ | bot | top => exact ⟨fun _ _ ↦ hφ, fun _ _ ↦ hφ⟩
  | neg _ ih =>
    have h := ih hφ
    exact ⟨fun hp hη ↦ h.2 hp (by simpa using hη), fun hn hη ↦ h.1 hn hη⟩
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    have ⟨h₁p, h₁n⟩ := ih₁ hφ.1; have ⟨h₂p, h₂n⟩ := ih₂ hφ.2
    exact ⟨fun hp hη ↦ by simp_all [HybridFormula.isPositiveIn_iff],
      fun hn hη ↦ by simp_all [HybridFormula.isNegativeIn_iff]⟩
  | box _ ih | dia _ ih => exact ih hφ
  | dotDia _ ih | blackDia _ ih | blackDotDia _ ih
  | dotBox _ ih | blackBox _ ih | blackDotBox _ ih =>
    rcases hφ with ⟨rfl, hψ⟩; have h := ih hψ
    exact ⟨fun hp hη ↦ ⟨rfl, h.1 hp hη⟩, fun hn hη ↦ ⟨rfl, h.2 hn hη⟩⟩

theorem isSyntacticallySigned_subst_of_pos {s : Polarity} {p : P} {φ η : HybridFormula P N}
    (hφ : φ.IsSyntacticallySigned s) (hp : φ.IsPositiveIn p) (hη : η.IsSyntacticallySigned s) :
    (φ.subst p η).IsSyntacticallySigned s := (isSyntacticallySigned_subst_aux hφ).1 hp hη
theorem isSyntacticallySigned_subst_of_neg {s : Polarity} {p : P} {φ η : HybridFormula P N}
    (hφ : φ.IsSyntacticallySigned s) (hp : φ.IsNegativeIn p)
    (hη : η.IsSyntacticallySigned s.flip) :
    (φ.subst p η).IsSyntacticallySigned s := (isSyntacticallySigned_subst_aux hφ).2 hp hη

theorem isSyntacticallySigned_of_distribStep {allowBlack : Bool} {s t : Polarity}
    {φ φ' : HybridFormula P N} (h : DistribStep allowBlack s φ φ')
    (hs : φ.IsSyntacticallySigned t) : φ'.IsSyntacticallySigned t := by
  induction h generalizing t with
  | posDiaOr _ _ | posAndOrLeft _ _ _ | posAndOrRight _ _ _ | posNegAnd _ _
  | negNegOr _ _ | negImpOrLeft _ _ _ | negBoxAnd _ _ | negOrAndLeft _ _ _
  | negOrAndRight _ _ _ | negImpAndRight _ _ _ => simp_all
  | posDotDiaOr _ _ | posBlackDiaOr _ _ _ | posBlackDotDiaOr _ _ _
  | negDotBoxAnd _ _ | negBlackBoxAnd _ _ _ | negBlackDotBoxAnd _ _ _ =>
    rcases hs with ⟨rfl, h₁, h₂⟩; exact ⟨⟨rfl, h₁⟩, ⟨rfl, h₂⟩⟩
  | congNeg _ ih | congBox _ ih | congDia _ ih => exact ih hs
  | congAndLeft _ _ ih | congOrLeft _ _ ih | congImpLeft _ _ ih => exact ⟨ih hs.1, hs.2⟩
  | congAndRight _ _ ih | congOrRight _ _ ih | congImpRight _ _ ih => exact ⟨hs.1, ih hs.2⟩
  | congDotDia _ ih | congDotBox _ ih | congBlackBox _ ih | congBlackDia _ ih
  | congBlackDotBox _ ih | congBlackDotDia _ ih => rcases hs with ⟨rfl, h₁⟩; exact ⟨rfl, ih h₁⟩

/-- $\theta \triangleleft \eta$ is topologically correct if $\theta$ is closed and $\eta$ is open.
-/
def Inequality.IsTopologicallyCorrect (ineq : Inequality P N) : Prop :=
  ineq.lhs.IsSyntacticallyClosed ∧ ineq.rhs.IsSyntacticallyOpen
/-- A system is topologically correct if every non-pure inequality in it is. -/
def System.IsTopologicallyCorrect (S : System P N) : Prop :=
  ∀ ineq ∈ S, ¬ ineq.IsPure → ineq.IsTopologicallyCorrect
/-- A Stage 2 trace is topologically correct if every pre-Ackermann system in it is. -/
def Stage2Trace.IsTopologicallyCorrect {allowBlack : Bool} {i₀ i₁ : N} {S₁ S₂ : System P N}
    (t : Stage2Trace allowBlack i₀ i₁ S₁ S₂) : Prop :=
  ∀ S ∈ t.ackermannSystems, System.IsTopologicallyCorrect S
/-- An $\mathsf{ALBA}$ execution is topologically correct if every pre-Ackermann system in it is.
-/
def AlbaExecution.IsTopologicallyCorrect {allowBlack : Bool} {q : QuasiInequality P N}
    {outQuasis : List (QuasiInequality P N)} (exec : AlbaExecution allowBlack q outQuasis) : Prop :=
  ∀ S ∈ exec.ackermannSystems, System.IsTopologicallyCorrect S

theorem Stage2Trace.isTopologicallyCorrect_trans {allowBlack : Bool} {i₀ i₁ : N}
    {S₁ S₂ S₃ : System P N} {t₁ : Stage2Trace allowBlack i₀ i₁ S₁ S₂}
    {t₂ : Stage2Trace allowBlack i₀ i₁ S₂ S₃}
    (h₁ : t₁.IsTopologicallyCorrect) (h₂ : t₂.IsTopologicallyCorrect) :
    (t₁.trans t₂).IsTopologicallyCorrect := fun S hS ↦ by
  simp only [Stage2Trace.ackermannSystems_trans, List.mem_append] at hS
  exact hS.elim (h₁ S) (h₂ S)

theorem isTopologicallyCorrect_of_ineqDistribStep {allowBlack : Bool}
    {ineq ineq' : Inequality P N} (h : IneqDistribStep allowBlack ineq ineq')
    (htc : ineq.IsTopologicallyCorrect) : ineq'.IsTopologicallyCorrect := by
  cases h with
  | lhs _ _ hs => exact ⟨isSyntacticallySigned_of_distribStep hs htc.1, htc.2⟩
  | rhs _ _ hs => exact ⟨htc.1, isSyntacticallySigned_of_distribStep hs htc.2⟩

theorem isTopologicallyCorrect_of_splitIneq {ineq ineq₁ ineq₂ : Inequality P N}
    (h : SplitIneq ineq ineq₁ ineq₂) (htc : ineq.IsTopologicallyCorrect) :
    ineq₁.IsTopologicallyCorrect ∧ ineq₂.IsTopologicallyCorrect := by
  cases h with
  | rightAnd _ _ _ _ => exact ⟨⟨htc.1, htc.2.1⟩, ⟨htc.1, htc.2.2⟩⟩
  | leftOr _ _ _ _ => exact ⟨⟨htc.1.1, htc.2⟩, ⟨htc.1.2, htc.2⟩⟩

theorem isTopologicallyCorrect_of_residuationRule {ineq ineq' : Inequality P N}
    (h : ResiduationRule ineq ineq') (htc : ineq.IsTopologicallyCorrect) :
    ineq'.IsTopologicallyCorrect := by
  cases h with
  | diaRes _ _ => exact ⟨htc.1, ⟨rfl, htc.2⟩⟩
  | negResLeft _ _ | negResRight _ _ | negResContrapos _ _ => exact ⟨htc.2, htc.1⟩
  | boxRes _ _ => exact ⟨⟨rfl, htc.1⟩, htc.2⟩
  | andRes1 _ _ _ => exact ⟨htc.1.1, ⟨htc.1.2, htc.2⟩⟩
  | orRes1 _ _ _ | impRes1 _ _ _ => exact ⟨⟨htc.1, htc.2.1⟩, htc.2.2⟩
  | andRes2 _ _ _ => exact ⟨htc.1.2, ⟨htc.1.1, htc.2⟩⟩
  | orRes2 _ _ _ => exact ⟨⟨htc.1, htc.2.2⟩, htc.2.1⟩
  | impRes2 _ _ _ => exact ⟨htc.2.1, ⟨htc.1, htc.2.2⟩⟩
  | dotDiaRes _ _ => exact ⟨htc.1.2, ⟨rfl, htc.2⟩⟩
  | dotBoxRes _ _ => exact ⟨⟨rfl, htc.1⟩, htc.2.2⟩

theorem Inequality.isTopologicallyCorrect_rewriteSubord_iff {ineq : Inequality P N} :
    ineq.rewriteSubord.IsTopologicallyCorrect ↔ ineq.IsTopologicallyCorrect := by
  rcases ineq with ⟨θ, _ | _, η⟩ <;> simp [IsTopologicallyCorrect]

theorem isTopologicallyCorrect_of_rightAckermannStep {p : P} {θs : List (HybridFormula P N)}
    {rest S S' : System P N} (h : RightAckermannStep p θs rest S S')
    (htc : System.IsTopologicallyCorrect S) : System.IsTopologicallyCorrect S' := by
  rcases h with ⟨hperm, _, hrest, rfl⟩
  have hdisj : (HybridFormula.disjList θs).IsSyntacticallyClosed :=
    isSyntacticallyClosed_disjList fun θ hθ ↦
      (htc _ (hperm.mem_iff.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨θ, hθ, rfl⟩)))
        (by simp)).1
  intro ineq hi hnp; rcases List.mem_map.mp hi with ⟨o, ho, rfl⟩
  have htc₀ := htc o (hperm.mem_iff.mpr (List.mem_append_right _ ho))
    (fun hp ↦ hnp (by rwa [Inequality.subst_of_isPure hp]))
  have ⟨_, hpos, hneg⟩ := hrest o ho
  exact ⟨isSyntacticallySigned_subst_of_pos htc₀.1 hpos hdisj,
    isSyntacticallySigned_subst_of_neg htc₀.2 hneg hdisj⟩

theorem isTopologicallyCorrect_of_leftAckermannStep {p : P} {θs : List (HybridFormula P N)}
    {rest S S' : System P N} (h : LeftAckermannStep p θs rest S S')
    (htc : System.IsTopologicallyCorrect S) : System.IsTopologicallyCorrect S' := by
  rcases h with ⟨hperm, _, hrest, rfl⟩
  have hconj : (HybridFormula.conjList θs).IsSyntacticallyOpen :=
    isSyntacticallyOpen_conjList fun θ hθ ↦
      (htc _ (hperm.mem_iff.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨θ, hθ, rfl⟩)))
        (by simp)).2
  intro ineq hi hnp; rcases List.mem_map.mp hi with ⟨o, ho, rfl⟩
  have htc₀ := htc o (hperm.mem_iff.mpr (List.mem_append_right _ ho))
    (fun hp ↦ hnp (by rwa [Inequality.subst_of_isPure hp]))
  have ⟨_, hneg, hpos⟩ := hrest o ho
  exact ⟨isSyntacticallySigned_subst_of_neg htc₀.1 hneg hconj,
    isSyntacticallySigned_subst_of_pos htc₀.2 hpos hconj⟩
end SyntacticTopologicalCorrectness

/-! ## Section 5: Non-Vacuity Witness — Proximity-Preserving Quasi-Inequality -/

section NonVacuity
variable {P : Type u} {N : Type v}

/-- The proximity-preserving quasi-inequality $a \prec b \Rightarrow \Diamond a \prec \Diamond b$.
-/
def proximityPreservingQuasi (a b : P) : QuasiInequality P N :=
  .single [.subordIneq (.var a) (.var b)] (.subordIneq (.dia (.var a)) (.dia (.var b)))

/-- Non-vacuity witness: for $a \ne b$, `proximityPreservingQuasi a b` is restricted inductive. -/
theorem isRestrictedInductive_proximityPreservingQuasi {a b : P} (hab : a ≠ b) :
    (proximityPreservingQuasi (N := N) a b).IsRestrictedInductive
      (fun x y ↦ x = a ∧ y = b) (fun _ ↦ .pos) := by
  refine ⟨⟨⟨fun _ ⟨h₁, h₂⟩ ↦ hab (h₁.symm.trans h₂),
    fun _ _ _ ⟨_, h₂⟩ ⟨h₃, _⟩ ↦ False.elim (hab (h₃.symm.trans h₂))⟩, ?_, ?_⟩,
    by simp [proximityPreservingQuasi], by simp [proximityPreservingQuasi],
    by simp [proximityPreservingQuasi]⟩
  · intro i hi; simp only [proximityPreservingQuasi, List.mem_singleton] at hi; subst hi
    refine Or.inr (Or.inr ⟨fun p _ t h ↦ ?_, ⟨b, trivial, by simp⟩, trivial,
      fun p ⟨_, hp⟩ q hq ↦ ?_⟩)
    · simp only [HybridFormula.occursInSigned_var] at h; simp [h.1]
    · simp only [HybridFormula.occursInSigned_var] at hp; exact ⟨by simpa using hq, hp.2.symm⟩
  · intro c hc; simp only [proximityPreservingQuasi, List.mem_singleton] at hc; subst hc
    exact ⟨trivial, trivial⟩

theorem isRestrictedInductiveAny_proximityPreservingQuasi {a b : P} (hab : a ≠ b) :
    (proximityPreservingQuasi (N := N) a b).IsRestrictedInductiveAny :=
  ⟨fun x y ↦ x = a ∧ y = b, fun _ ↦ .pos, isRestrictedInductive_proximityPreservingQuasi hab⟩
end NonVacuity

end Papers.arxiv_2206_05509.ModalSubord
