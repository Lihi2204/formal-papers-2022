module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masanobu Toyooka, Katsuhiko Sano, "Semantic
   Incompleteness of Hilbert System for a Combination of Classical and Intuitionistic
   Propositional Logic", arXiv:2207.07416, https://arxiv.org/abs/2207.07416. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07416.Defs

/-!
# Kripke Semantics and Hilbert Systems `(\mathbf{C+J})^-` and `\mathbf{C+J}`

This module formalizes Section 1 and Proposition `fact:ppq` of Masanobu Toyooka and Katsuhiko Sano,
*Semantic Incompleteness of Hilbert System for a Combination of Classical and Intuitionistic
Propositional Logic* (`arXiv:2207.07416`, `main.tex`).

## Main results

- `satisfiesHeredity_of_isPersistent`, `satisfiesHeredity_ofIntuitionistic`: every persistent
  formula (and in particular every `\mathcal{L}_J` formula) satisfies heredity (`main.tex:156`,
  `main.tex:179-180`).
- `not_satisfiesHeredity_negC_atom`: Proposition `prop:breher` (`main.tex:158-161`) — `\neg_c p`
  does not satisfy heredity.
- `not_kripkeValid_negC_impC_impI`, `not_kripkeValid_negC_impI_impI`,
  `not_kripkeValid_negC_heredity_formulas`: Proposition `prop:breher2` (`main.tex:165-168`) — both
  `\neg_c p \to_c (q \to_i \neg_c p)` and `\neg_c p \to_i (q \to_i \neg_c p)` are invalid.
- `provableCJWithoutMPI_mpi`, `provableCJ_iff_provableCJWithoutMPI`: Proposition (`main.tex:221`)
  — dropping `(MPI)` from `\mathbf{C+J}` yields a system in which `(MPI)` is derivable.
- `kripkeValid_mpc_imp`, `kripkeValid_ppq`: Proposition `fact:ppq` (`main.tex:242-245`) —
  `(p \land (p \to_c q)) \to_i q` is valid in Kripke semantics.
- `kripkeValid_of_provableCJ`, `kripkeValid_of_provableMinus`: Kripke soundness of `\mathbf{C+J}`
  and `(\mathbf{C+J})^-`.
- `provableCJ_mpc_imp`, `provableCJ_ppq`: derivability of `(p \land (p \to_c q)) \to_i q` in
  `\mathbf{C+J}` (`main.tex:507`).
-/

public section

namespace Papers.arxiv_2207_07416

universe u v

/-! ### Heredity and Countermodels (Propositions `prop:breher` and `prop:breher2`) -/

/-- Every persistent formula satisfies heredity across all Kripke models (`main.tex:156`,
`main.tex:174-180`). -/
theorem satisfiesHeredity_of_isPersistent {Atom : Type u} {A : Formula Atom}
    (hA : A.IsPersistent) : SatisfiesHeredity.{u, v} A := by
  rw [satisfiesHeredity_iff]
  intro W M w v hrel hsat
  induction hA generalizing w v with
  | falsum => exact False.elim ((M.not_satisfies_falsum w) hsat)
  | atom p =>
    rw [KripkeModel.satisfies_atom_iff] at hsat ⊢
    exact M.heredity p hsat hrel
  | impI B C =>
    rw [KripkeModel.satisfies_impI_iff] at hsat ⊢
    intro u hvu huB
    exact hsat u (M.rel_trans hrel hvu) huB
  | and _ _ ihB ihC =>
    rw [KripkeModel.satisfies_and_iff] at hsat ⊢
    exact ⟨ihB w v hrel hsat.1, ihC w v hrel hsat.2⟩
  | or _ _ ihB ihC =>
    rw [KripkeModel.satisfies_or_iff] at hsat ⊢
    exact hsat.elim (fun h ↦ Or.inl (ihB w v hrel h)) (fun h ↦ Or.inr (ihC w v hrel h))

/-- Every pure intuitionistic formula (`\mathcal{L}_J`) satisfies heredity (`main.tex:156`,
`main.tex:179-180`). -/
theorem satisfiesHeredity_ofIntuitionistic {Atom : Type u}
    (A : Cslib.Logic.PL.Proposition Atom) :
    SatisfiesHeredity.{u, v} (Formula.ofIntuitionistic A) :=
  satisfiesHeredity_of_isPersistent (Formula.isPersistent_ofIntuitionistic A)

/-- Two-world Kripke countermodel `W = \{\mathrm{false}, \mathrm{true}\}` (lifted to universe `v`)
with `false \le true` and every propositional variable true only at `true`. -/
private def twoWorldModel (Atom : Type u) : KripkeModel (ULift.{v} Bool) Atom where
  nonempty := ⟨ULift.up false⟩
  rel w w' := w.down = false ∨ w'.down = true
  rel_refl w := by
    cases h : w.down
    · exact Or.inl rfl
    · exact Or.inr rfl
  rel_trans w₁ w₂ w₃ h₁₂ h₂₃ := by
    rcases h₁₂ with h₁ | h₂
    · exact Or.inl h₁
    · rcases h₂₃ with h₂' | h₃
      · exact False.elim (Bool.false_ne_true (h₂'.symm.trans h₂))
      · exact Or.inr h₃
  val _ := {w | w.down = true}
  heredity _ w₁ w₂ hw₁ hrel := by
    rcases hrel with h₁ | h₂
    · exact False.elim (Bool.false_ne_true (h₁.symm.trans hw₁))
    · exact h₂

/-- Proposition `prop:breher` (`main.tex:158-161`): the formula `\neg_c p` does not satisfy
heredity. -/
theorem not_satisfiesHeredity_negC_atom {Atom : Type u} (p : Atom) :
    ¬ SatisfiesHeredity.{u, v} (Formula.negC (.atom p)) := by
  rw [satisfiesHeredity_iff]
  intro hher
  let M := twoWorldModel.{u, v} Atom
  have hrel : M.rel (ULift.up false) (ULift.up true) := Or.inl rfl
  have hsatF : M.Satisfies (ULift.up false) (Formula.negC (.atom p)) := by
    rw [KripkeModel.satisfies_negC_iff, KripkeModel.satisfies_atom_iff]
    intro hmem
    exact Bool.false_ne_true hmem
  have hsatT : M.Satisfies (ULift.up true) (Formula.negC (.atom p)) :=
    hher (ULift.{v} Bool) M (ULift.up false) (ULift.up true) hrel hsatF
  rw [KripkeModel.satisfies_negC_iff, KripkeModel.satisfies_atom_iff] at hsatT
  exact hsatT rfl

/-- First part of Proposition `prop:breher2` (`main.tex:165-168`):
`\neg_c p \to_c (q \to_i \neg_c p)` is invalid in Kripke semantics. -/
theorem not_kripkeValid_negC_impC_impI {Atom : Type u} (p q : Atom) :
    ¬ KripkeValid.{u, v}
      (.impC (Formula.negC (.atom p)) (.impI (.atom q) (Formula.negC (.atom p)))) := by
  rw [kripkeValid_iff]
  intro hval
  let M := twoWorldModel.{u, v} Atom
  have hsat := hval (ULift.{v} Bool) M (ULift.up false)
  rw [KripkeModel.satisfies_impC_iff, KripkeModel.satisfies_impI_iff] at hsat
  have hnegF : M.Satisfies (ULift.up false) (Formula.negC (.atom p)) := by
    rw [KripkeModel.satisfies_negC_iff, KripkeModel.satisfies_atom_iff]
    intro hmem
    exact Bool.false_ne_true hmem
  have hnegT : M.Satisfies (ULift.up true) (Formula.negC (.atom p)) :=
    hsat hnegF (ULift.up true) (Or.inl rfl) (by rw [KripkeModel.satisfies_atom_iff]; rfl)
  rw [KripkeModel.satisfies_negC_iff, KripkeModel.satisfies_atom_iff] at hnegT
  exact hnegT rfl

/-- Second part of Proposition `prop:breher2` (`main.tex:165-168`):
`\neg_c p \to_i (q \to_i \neg_c p)` is invalid in Kripke semantics. -/
theorem not_kripkeValid_negC_impI_impI {Atom : Type u} (p q : Atom) :
    ¬ KripkeValid.{u, v}
      (.impI (Formula.negC (.atom p)) (.impI (.atom q) (Formula.negC (.atom p)))) := by
  rw [kripkeValid_iff]
  intro hval
  let M := twoWorldModel.{u, v} Atom
  have hsat := hval (ULift.{v} Bool) M (ULift.up false)
  rw [KripkeModel.satisfies_impI_iff] at hsat
  have hnegF : M.Satisfies (ULift.up false) (Formula.negC (.atom p)) := by
    rw [KripkeModel.satisfies_negC_iff, KripkeModel.satisfies_atom_iff]
    intro hmem
    exact Bool.false_ne_true hmem
  have hinner := hsat (ULift.up false) (Or.inl rfl) hnegF
  rw [KripkeModel.satisfies_impI_iff] at hinner
  have hnegT : M.Satisfies (ULift.up true) (Formula.negC (.atom p)) :=
    hinner (ULift.up true) (Or.inl rfl) (by rw [KripkeModel.satisfies_atom_iff]; rfl)
  rw [KripkeModel.satisfies_negC_iff, KripkeModel.satisfies_atom_iff] at hnegT
  exact hnegT rfl

/-- Proposition `prop:breher2` (`main.tex:165-168`): both `\neg_c p \to_c (q \to_i \neg_c p)` and
`\neg_c p \to_i (q \to_i \neg_c p)` are invalid in Kripke semantics. -/
theorem not_kripkeValid_negC_heredity_formulas {Atom : Type u} (p q : Atom) :
    ¬ KripkeValid.{u, v}
      (.impC (Formula.negC (.atom p)) (.impI (.atom q) (Formula.negC (.atom p)))) ∧
    ¬ KripkeValid.{u, v}
      (.impI (Formula.negC (.atom p)) (.impI (.atom q) (Formula.negC (.atom p)))) :=
  ⟨not_kripkeValid_negC_impC_impI p q, not_kripkeValid_negC_impI_impI p q⟩

/-! ### Derivability of `(MPI)` in `\mathbf{C+J}` Without `(MPI)` (`main.tex:221-232`) -/

/-- Proposition (`main.tex:221-229`): if `(MPI)` is dropped from `\mathbf{C+J}`, then `(MPI)` is
derivable in the resulting system using `(CMP)` and `(MPC)`. -/
theorem provableCJWithoutMPI_mpi {Atom : Type u} {A B : Formula Atom}
    (hA : ProvableCJWithoutMPI A) (hAB : ProvableCJWithoutMPI (.impI A B)) :
    ProvableCJWithoutMPI B :=
  .mpc hA (.mpc hAB (.ax (.cmp A B)))

/-- Equivalence of `\mathbf{C+J}` with the system obtained by replacing `(MPI)` with `(MPC)`
(`main.tex:232`). -/
theorem provableCJ_iff_provableCJWithoutMPI {Atom : Type u} {A : Formula Atom} :
    ProvableCJ A ↔ ProvableCJWithoutMPI A := by
  constructor
  · intro h
    induction h with
    | ax hax => exact .ax hax
    | mpi _ _ ihA ihAB => exact provableCJWithoutMPI_mpi ihA ihAB
    | rcn B _ ihA => exact .rcn B ihA
    | mpc _ _ ihA ihAB => exact .mpc ihA ihAB
  · intro h
    induction h with
    | ax hax => exact .ax hax
    | rcn B _ ihA => exact .rcn B ihA
    | mpc _ _ ihA ihAB => exact .mpc ihA ihAB

/-- Every theorem of `(\mathbf{C+J})^-` is a theorem of `\mathbf{C+J}`. -/
theorem provableCJ_of_provableMinus {Atom : Type u} {A : Formula Atom}
    (h : ProvableMinus A) : ProvableCJ A := by
  induction h with
  | ax hax => exact .ax hax
  | mpi _ _ ihA ihAB => exact .mpi ihA ihAB
  | rcn B _ ihA => exact .rcn B ihA

/-! ### Kripke Validity of `(p \land (p \to_c q)) \to_i q` and Soundness (`fact:ppq`) -/

/-- General form of Proposition `fact:ppq` (`main.tex:242-245`): for any formulas `A, B`, the
formula `(A \land (A \to_c B)) \to_i B` is valid in Kripke semantics. -/
theorem kripkeValid_mpc_imp {Atom : Type u} (A B : Formula Atom) :
    KripkeValid.{u, v} (.impI (.and A (.impC A B)) B) := by
  rw [kripkeValid_iff]
  intro W M w
  rw [KripkeModel.satisfies_impI_iff]
  intro v _ hv
  rw [KripkeModel.satisfies_and_iff, KripkeModel.satisfies_impC_iff] at hv
  exact hv.2 hv.1

/-- Proposition `fact:ppq` (`main.tex:242-245`): the formula `(p \land (p \to_c q)) \to_i q` is
valid in the Kripke semantics of Definitions `def:model1` and `def:model2`. -/
theorem kripkeValid_ppq {Atom : Type u} (p q : Atom) :
    KripkeValid.{u, v} (.impI (.and (.atom p) (.impC (.atom p) (.atom q))) (.atom q)) :=
  kripkeValid_mpc_imp (.atom p) (.atom q)

/-- Classical evaluation at a fixed world `w` of a Kripke model agrees with `Prop`-valued
evaluation of `Cslib.Logic.PL.Proposition`. -/
private theorem satisfies_subst_ofClassical_iff {W : Type v} {Atom β : Type u}
    (M : KripkeModel W Atom) (w : W) (σ : β → Formula Atom)
    (A' : Cslib.Logic.PL.Proposition β) :
    M.Satisfies w ((Formula.ofClassical A').subst σ) ↔
      A'.eval (fun p ↦ M.Satisfies w (σ p)) := by
  induction A' with
  | atom p =>
    simp only [Formula.ofClassical_atom, Formula.subst_atom,
      Cslib.Logic.PL.Proposition.eval_atom_prop]
  | falsum =>
    simp only [Formula.ofClassical_falsum, Formula.subst_falsum,
      Cslib.Logic.PL.Proposition.eval_falsum_prop]
    exact ⟨M.not_satisfies_falsum w, False.elim⟩
  | and A B ihA ihB =>
    simp only [Formula.ofClassical_and, Formula.subst_and,
      Cslib.Logic.PL.Proposition.eval_and_prop]
    rw [KripkeModel.satisfies_and_iff, ihA, ihB]
  | or A B ihA ihB =>
    simp only [Formula.ofClassical_or, Formula.subst_or,
      Cslib.Logic.PL.Proposition.eval_or_prop]
    rw [KripkeModel.satisfies_or_iff, ihA, ihB]
  | imp A B ihA ihB =>
    simp only [Formula.ofClassical_imp, Formula.subst_impC,
      Cslib.Logic.PL.Proposition.eval_imp_prop]
    rw [KripkeModel.satisfies_impC_iff, ihA, ihB]

/-- Every axiom of `(\mathbf{C+J})^-` and `\mathbf{C+J}` is valid in Kripke semantics. -/
theorem kripkeValid_of_hilbertAxiom {Atom : Type u} {A : Formula Atom}
    (h : HilbertAxiom A) : KripkeValid.{u, v} A := by
  rw [kripkeValid_iff]
  intro W M w
  cases h with
  | cl A' σ htaut =>
    rw [satisfies_subst_ofClassical_iff]
    exact isClassicalTautology_iff_forall_prop.mp htaut (fun p ↦ M.Satisfies w (σ p))
  | ck A B C =>
    rw [KripkeModel.satisfies_impC_iff, KripkeModel.satisfies_impC_iff,
      KripkeModel.satisfies_impI_iff, KripkeModel.satisfies_impI_iff,
      KripkeModel.satisfies_impI_iff]
    intro h₁ h₂ v hrel hvA
    have hBC := h₁ v hrel hvA
    rw [KripkeModel.satisfies_impC_iff] at hBC
    exact hBC (h₂ v hrel hvA)
  | id A =>
    rw [KripkeModel.satisfies_impI_iff]
    intro _ _ hA
    exact hA
  | cmp A B =>
    rw [KripkeModel.satisfies_impC_iff, KripkeModel.satisfies_impI_iff,
      KripkeModel.satisfies_impC_iff]
    intro hAB hA
    exact hAB w (M.rel_refl w) hA
  | per B hA =>
    rw [KripkeModel.satisfies_impC_iff, KripkeModel.satisfies_impI_iff]
    intro hwA v hrel _
    exact satisfiesHeredity_iff.mp (satisfiesHeredity_of_isPersistent hA) W M w v hrel hwA

/-- Soundness of `\mathbf{C+J}` with respect to Kripke semantics. -/
theorem kripkeValid_of_provableCJ {Atom : Type u} {A : Formula Atom}
    (h : ProvableCJ A) : KripkeValid.{u, v} A := by
  induction h with
  | ax hax => exact kripkeValid_of_hilbertAxiom hax
  | mpi _ _ ihA ihAB =>
    rw [kripkeValid_iff] at ihA ihAB ⊢
    intro W M w
    have hAB := ihAB W M w
    rw [KripkeModel.satisfies_impI_iff] at hAB
    exact hAB w (M.rel_refl w) (ihA W M w)
  | rcn B _ ihA =>
    rw [kripkeValid_iff] at ihA ⊢
    intro W M w
    rw [KripkeModel.satisfies_impI_iff]
    intro v _ _
    exact ihA W M v
  | mpc _ _ ihA ihAB =>
    rw [kripkeValid_iff] at ihA ihAB ⊢
    intro W M w
    have hAB := ihAB W M w
    rw [KripkeModel.satisfies_impC_iff] at hAB
    exact hAB (ihA W M w)

/-- Soundness of `(\mathbf{C+J})^-` with respect to Kripke semantics. -/
theorem kripkeValid_of_provableMinus {Atom : Type u} {A : Formula Atom}
    (h : ProvableMinus A) : KripkeValid.{u, v} A :=
  kripkeValid_of_provableCJ (provableCJ_of_provableMinus h)

/-! ### Derivability of `(p \land (p \to_c q)) \to_i q` in `\mathbf{C+J}` (`main.tex:507`) -/

/-- When `(MPC)` is present (in `\mathbf{C+J}`), `(A \land (A \to_c B)) \to_i B` is derivable
(`main.tex:507`). -/
theorem provableCJ_mpc_imp {Atom : Type u} (A B : Formula Atom) :
    ProvableCJ (.impI (.and A (.impC A B)) B) := by
  let p0 : ULift.{u} Bool := ULift.up false
  let p1 : ULift.{u} Bool := ULift.up true
  let taut : Cslib.Logic.PL.Proposition (ULift.{u} Bool) :=
    .imp (.and (.atom p0) (.imp (.atom p0) (.atom p1))) (.atom p1)
  have htaut : IsClassicalTautology taut := by
    rw [isClassicalTautology_iff]
    intro w
    simp only [taut, Cslib.Logic.PL.Proposition.eval_imp_bool,
      Cslib.Logic.PL.Proposition.eval_and_bool, Cslib.Logic.PL.Proposition.eval_atom_bool]
    cases w p0 <;> cases w p1 <;> rfl
  let σ : ULift.{u} Bool → Formula Atom := fun b ↦ if b.down then B else A
  have hcl : ProvableCJ (.impC (.and A (.impC A B)) B) := by
    have h := ProvableCJ.ax (HilbertAxiom.cl taut σ htaut)
    simpa only [taut, σ, p0, p1, Formula.ofClassical_imp, Formula.ofClassical_and,
      Formula.ofClassical_atom, Formula.subst_impC, Formula.subst_and, Formula.subst_atom,
      Bool.false_eq_true, ↓reduceIte] using h
  let X : Formula Atom := .and A (.impC A B)
  have hrcn : ProvableCJ (.impI X (.impC X B)) := .rcn X hcl
  have hck : ProvableCJ (.impC (.impI X X) (.impI X B)) :=
    .mpc hrcn (.ax (.ck X X B))
  exact .mpc (.ax (.id X)) hck

/-- Concluding remark (`main.tex:507`): in `\mathbf{C+J}`, the formula
`(p \land (p \to_c q)) \to_i q` is derivable. -/
theorem provableCJ_ppq {Atom : Type u} (p q : Atom) :
    ProvableCJ (.impI (.and (.atom p) (.impC (.atom p) (.atom q))) (.atom q)) :=
  provableCJ_mpc_imp (.atom p) (.atom q)

end Papers.arxiv_2207_07416
