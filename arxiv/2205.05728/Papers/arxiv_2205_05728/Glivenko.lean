module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Tarau, "Abductive Reasoning in
   Intuitionistic Propositional Logic via Theorem Synthesis", arXiv:2205.05728,
   https://arxiv.org/abs/2205.05728. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05728.G4ip

/-!
# Glivenko's Theorem, Classical Completeness, and Truth-Table Row Tautologies

This module formalizes Section 1 (`main.tex:491-505`) and Section 2.3 (`main.tex:662-667`) of
Paul Tarau, *"Abductive Reasoning in Intuitionistic Propositional Logic via Theorem Synthesis"*
(`arXiv:2205.05728`):

- **Glivenko's Theorem** (`glivenko_ctx`, `glivenko`, `main.tex:663`): a propositional formula `A`
  is classically provable (`CPL`) iff `¬¬A` is intuitionistically provable (`IPL`).
- **Classical Soundness and Completeness** (`derivableIn_cpl_iff_isClassicalTautology`): `A` is
  derivable in `CPL` iff `A` is a classical Boolean tautology, proved via Glivenko's theorem and
  leaf worlds of finite-tree Kripke countermodels.
- **Truth-Table Row Tautologies** (`rowConjunction`, `classical_truth_table_row_imp`,
  `main.tex:491`): every satisfying truth-table row `C` of `F` yields a classical theorem
  `C → F`.
-/

public section

universe u

namespace Papers.arxiv_2205_05728

open Cslib.Logic Cslib.Logic.InferenceSystem Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction
open Cslib.Logic.PL.NaturalDeduction.Derivation

/-! ### Double-Negation Combinators in `IPL` -/

private theorem deriv_dne_intro {Atom : Type u} [DecidableEq Atom] {Γ : Ctx Atom}
    {A : Proposition Atom} (h : DerivableIn (ND (IPL Atom)) (Γ ⊢ A)) :
    DerivableIn (ND (IPL Atom)) (Γ ⊢ Proposition.neg (Proposition.neg A)) :=
  deriv_imp_intro (deriv_mp_mem (A := A) (B := .falsum) (Finset.mem_insert_self _ _)
    (derivableIn_weaken_ctx h (Finset.subset_insert _ _)))

private theorem deriv_dn_map {Atom : Type u} [DecidableEq Atom] {Γ : Ctx Atom}
    {A B : Proposition Atom}
    (hAB : DerivableIn (ND (IPL Atom)) (Γ ⊢ .imp A B))
    (hA : DerivableIn (ND (IPL Atom)) (Γ ⊢ Proposition.neg (Proposition.neg A))) :
    DerivableIn (ND (IPL Atom)) (Γ ⊢ Proposition.neg (Proposition.neg B)) := by
  apply deriv_imp_intro
  apply deriv_imp_elim (derivableIn_weaken_ctx hA (Finset.subset_insert _ _))
  apply deriv_imp_intro
  apply deriv_mp_mem (A := B) (B := .falsum)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  exact deriv_imp_elim
    (derivableIn_weaken_ctx hAB (by intro x hx; simp [hx]))
    (deriv_ass (by simp))

private theorem deriv_dn_dne {Atom : Type u} [DecidableEq Atom] (Γ : Ctx Atom)
    (A : Proposition Atom) :
    DerivableIn (ND (IPL Atom))
      (Γ ⊢ Proposition.neg (Proposition.neg (.imp (Proposition.neg (Proposition.neg A)) A))) := by
  apply deriv_imp_intro
  have hnegA : DerivableIn (ND (IPL Atom))
      (insert (Proposition.neg (.imp (Proposition.neg (Proposition.neg A)) A)) Γ ⊢
        Proposition.neg A) := by
    apply deriv_imp_intro
    apply deriv_mp_mem (A := .imp (Proposition.neg (Proposition.neg A)) A) (B := .falsum)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    exact deriv_imp_intro (deriv_ass (by simp))
  apply deriv_mp_mem (A := .imp (Proposition.neg (Proposition.neg A)) A) (B := .falsum)
    (Finset.mem_insert_self _ _)
  apply deriv_imp_intro
  exact deriv_efq A (deriv_mp_mem (A := Proposition.neg A) (B := .falsum)
    (Finset.mem_insert_self _ _)
    (derivableIn_weaken_ctx hnegA (Finset.subset_insert _ _)))

private theorem deriv_dn_and {Atom : Type u} [DecidableEq Atom] {Γ : Ctx Atom}
    {A B : Proposition Atom}
    (hA : DerivableIn (ND (IPL Atom)) (Γ ⊢ Proposition.neg (Proposition.neg A)))
    (hB : DerivableIn (ND (IPL Atom)) (Γ ⊢ Proposition.neg (Proposition.neg B))) :
    DerivableIn (ND (IPL Atom)) (Γ ⊢ Proposition.neg (Proposition.neg (.and A B))) := by
  apply deriv_imp_intro
  apply deriv_imp_elim (derivableIn_weaken_ctx hA (Finset.subset_insert _ _))
  apply deriv_imp_intro
  apply deriv_imp_elim (derivableIn_weaken_ctx hB (by intro x hx; simp [hx]))
  apply deriv_imp_intro
  apply deriv_mp_mem (A := .and A B) (B := .falsum)
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  exact deriv_and_intro (deriv_ass (by simp)) (deriv_ass (by simp))

private theorem deriv_dn_imp {Atom : Type u} [DecidableEq Atom] {Γ : Ctx Atom}
    {A B : Proposition Atom}
    (h : DerivableIn (ND (IPL Atom)) (insert A Γ ⊢ Proposition.neg (Proposition.neg B))) :
    DerivableIn (ND (IPL Atom)) (Γ ⊢ Proposition.neg (Proposition.neg (.imp A B))) := by
  apply deriv_imp_intro
  have hnegB : DerivableIn (ND (IPL Atom))
      (insert (Proposition.neg (.imp A B)) Γ ⊢ Proposition.neg B) := by
    apply deriv_imp_intro
    apply deriv_mp_mem (A := .imp A B) (B := .falsum)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    exact deriv_imp_intro (deriv_ass (by simp))
  apply deriv_mp_mem (A := .imp A B) (B := .falsum) (Finset.mem_insert_self _ _)
  apply deriv_imp_intro
  apply deriv_efq B
  have hnnB : DerivableIn (ND (IPL Atom))
      (insert A (insert (Proposition.neg (.imp A B)) Γ) ⊢
        Proposition.neg (Proposition.neg B)) :=
    derivableIn_weaken_ctx h (by intro x hx; simp only [Finset.mem_insert] at hx ⊢; tauto)
  exact deriv_imp_elim hnnB (derivableIn_weaken_ctx hnegB (Finset.subset_insert _ _))

private theorem deriv_dn_mp {Atom : Type u} [DecidableEq Atom] {Γ : Ctx Atom}
    {A B : Proposition Atom}
    (hAB : DerivableIn (ND (IPL Atom)) (Γ ⊢ Proposition.neg (Proposition.neg (.imp A B))))
    (hA : DerivableIn (ND (IPL Atom)) (Γ ⊢ Proposition.neg (Proposition.neg A))) :
    DerivableIn (ND (IPL Atom)) (Γ ⊢ Proposition.neg (Proposition.neg B)) := by
  apply deriv_imp_intro
  apply deriv_imp_elim (derivableIn_weaken_ctx hAB (Finset.subset_insert _ _))
  apply deriv_imp_intro
  apply deriv_imp_elim (derivableIn_weaken_ctx hA (by intro x hx; simp [hx]))
  apply deriv_imp_intro
  apply deriv_mp_mem (A := B) (B := .falsum)
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  exact deriv_mp_mem (A := A) (B := B) (by simp) (deriv_ass (by simp))

private theorem deriv_dn_idem {Atom : Type u} [DecidableEq Atom] {Γ : Ctx Atom}
    {A : Proposition Atom}
    (h : DerivableIn (ND (IPL Atom))
      (Γ ⊢ Proposition.neg (Proposition.neg (Proposition.neg (Proposition.neg A))))) :
    DerivableIn (ND (IPL Atom)) (Γ ⊢ Proposition.neg (Proposition.neg A)) := by
  apply deriv_imp_intro
  apply deriv_imp_elim (derivableIn_weaken_ctx h (Finset.subset_insert _ _))
  apply deriv_imp_intro
  exact deriv_mp_mem (A := Proposition.neg A) (B := .falsum)
    (Finset.mem_insert_self _ _) (deriv_ass (by simp))

/-! ### Glivenko's Theorem and Classical Completeness -/

/-- Context-level Glivenko translation (`main.tex:663`): every classical derivation of `Γ ⊢ A`
yields an intuitionistic derivation of `Γ ⊢ ¬¬A`. -/
theorem glivenko_ctx {Atom : Type u} [DecidableEq Atom] {Γ : Ctx Atom} {A : Proposition Atom}
    (h : DerivableIn (ND (CPL Atom)) (Γ ⊢ A)) :
    DerivableIn (ND (IPL Atom)) (Γ ⊢ Proposition.neg (Proposition.neg A)) := by
  obtain ⟨D⟩ := h
  change Derivation (CPL Atom) Γ A at D
  induction D with
  | ax hax =>
    rcases hax with ⟨B, rfl⟩
    exact deriv_dn_dne _ B
  | ass hass => exact deriv_dne_intro (deriv_ass hass)
  | efq A _ ih =>
    have hbot : DerivableIn (ND (IPL Atom)) (_ ⊢ .falsum) :=
      deriv_imp_elim ih (deriv_imp_intro (deriv_ass (by simp [Bot.bot])))
    exact deriv_efq _ hbot
  | andI _ _ ih₁ ih₂ => exact deriv_dn_and ih₁ ih₂
  | @andE₁ _ A B _ ih =>
    exact deriv_dn_map
      (deriv_imp_intro (deriv_and_elim₁ (A := A) (B := B) (deriv_ass (by simp [HasAnd.and])))) ih
  | @andE₂ _ A B _ ih =>
    exact deriv_dn_map
      (deriv_imp_intro (deriv_and_elim₂ (A := A) (B := B) (deriv_ass (by simp [HasAnd.and])))) ih
  | orI₁ _ ih =>
    exact deriv_dn_map (deriv_imp_intro (deriv_or_intro₁ (deriv_ass (by simp)))) ih
  | orI₂ _ ih =>
    exact deriv_dn_map (deriv_imp_intro (deriv_or_intro₂ (deriv_ass (by simp)))) ih
  | @orE _ A B C _ _ _ ih ih₁ ih₂ =>
    have hor : DerivableIn (ND (IPL Atom))
        (_ ⊢ .imp (.or A B) (Proposition.neg (Proposition.neg C))) :=
      deriv_imp_intro (deriv_or_elim (A := A) (B := B) (deriv_ass (by simp))
        (derivableIn_weaken_ctx ih₁ (by intro x hx; simp only [Finset.mem_insert] at hx ⊢; tauto))
        (derivableIn_weaken_ctx ih₂ (by intro x hx; simp only [Finset.mem_insert] at hx ⊢; tauto)))
    exact deriv_dn_idem (deriv_dn_map hor ih)
  | impI _ _ ih => exact deriv_dn_imp ih
  | impE _ _ ih₁ ih₂ => exact deriv_dn_mp ih₁ ih₂

/-- **Glivenko's Theorem** (`main.tex:663`): a propositional formula `A` is classically provable
(`CPL`) if and only if `¬¬A` is intuitionistically provable (`IPL`). -/
theorem glivenko {Atom : Type u} [DecidableEq Atom] (A : Proposition Atom) :
    DerivableIn (ND₁ (CPL Atom)) A ↔
      DerivableIn (ND₁ (IPL Atom)) (Proposition.neg (Proposition.neg A)) := by
  rw [derivableIn_nd₁_iff_derivableIn_nd_empty, derivableIn_nd₁_iff_derivableIn_nd_empty]
  constructor
  · exact glivenko_ctx
  · intro h
    have hC : DerivableIn (ND (CPL Atom)) (∅ ⊢ Proposition.neg (Proposition.neg A)) :=
      derivableIn_weaken_ax h (Set.empty_subset _)
    exact deriv_imp_elim ⟨ax (dne_mem_cpl A)⟩ hC

/-- Soundness and completeness of classical propositional logic (`CPL`) with respect to Boolean
truth-table semantics (`main.tex:491, 663`). -/
theorem derivableIn_cpl_iff_isClassicalTautology {Atom : Type u} [DecidableEq Atom]
    (A : Proposition Atom) :
    DerivableIn (ND₁ (CPL Atom)) A ↔ IsClassicalTautology A := by
  constructor
  · exact bool_sound
  · intro htaut
    rw [isClassicalTautology_iff] at htaut
    rw [glivenko, derivableIn_nd₁_iff_derivableIn_nd_empty, ← g4ipSet_iff_derivableIn_ipl]
    rcases g4ipSet_or_countermodel ∅ (Proposition.neg (Proposition.neg A)) with hg | ⟨M, _, hM⟩
    · exact hg
    · exfalso
      have hex : ∃ w, M.model.le M.root w ∧ M.model.Forces w (Proposition.neg A) := by
        by_contra hno
        push Not at hno
        exact hM fun w hle hneg ↦ hno w hle hneg
      obtain ⟨w, _, hw⟩ := hex
      obtain ⟨u, hwu, hleaf⟩ := M.hasLeaf w
      have huNeg : M.model.Forces u (Proposition.neg A) := M.model.forces_mono hwu hw
      have huNotA : ¬M.model.Forces u A := fun hA ↦ huNeg u (M.model.le_refl u) hA
      classical
      let v : Atom → Bool := fun p ↦ decide (M.model.val u p)
      have hv : ∀ p, v p = true ↔ M.model.val u p := fun p ↦ by simp [v]
      have htrue := htaut v
      exact huNotA ((forces_at_leaf_iff_evalBool M.model u hleaf v hv A).mpr htrue)

/-! ### Section 1 Truth-Table Row Tautologies -/

/-- Conjunction of literals representing a truth-table row `v` over a finite list of atoms `As`
(`main.tex:491-504`). -/
@[expose] def rowConjunction {Atom : Type u} (v : Atom → Bool) :
    List Atom → Proposition Atom
  | [] => .verum
  | p :: ps => .and (if v p then .atom p else .neg (.atom p)) (rowConjunction v ps)

private theorem evalBool_rowConjunction_eq_true {Atom : Type u} (v w : Atom → Bool)
    (As : List Atom) :
    evalBool w (rowConjunction v As) = true ↔ ∀ p ∈ As, w p = v p := by
  induction As with
  | nil =>
    change evalBool w .verum = true ↔ ∀ p ∈ [], w p = v p
    rw [evalBool_verum]
    simp
  | cons p ps ih =>
    simp only [rowConjunction, evalBool_and, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨hp, hps⟩
      refine ⟨?_, hps⟩
      cases hv : v p <;> simpa [hv] using hp
    · rintro ⟨hp, hps⟩
      refine ⟨?_, hps⟩
      cases hv : v p <;> simp [hv, hp]

/-- Section 1 truth-table row observation (`main.tex:491`): if a Boolean row `v` satisfies a
formula `F` and `As` covers all atoms of `F`, then `rowConjunction v As → F` is a classical
tautology (and hence a theorem of `CPL`). -/
theorem classical_truth_table_row_imp {Atom : Type u} [DecidableEq Atom]
    (F : Proposition Atom) (As : List Atom) (hcov : ∀ p ∈ propAtoms F, p ∈ As)
    (v : Atom → Bool) (hsat : evalBool v F = true) :
    DerivableIn (ND₁ (CPL Atom)) (Proposition.imp (rowConjunction v As) F) := by
  rw [derivableIn_cpl_iff_isClassicalTautology, isClassicalTautology_iff]
  intro w
  simp only [evalBool_imp, Bool.or_eq_true, Bool.not_eq_true']
  by_cases hrow : evalBool w (rowConjunction v As) = true
  · right
    have hag := (evalBool_rowConjunction_eq_true v w As).mp hrow
    rw [evalBool_congr (fun p hp ↦ hag p (hcov p hp))]
    exact hsat
  · left
    exact Bool.eq_false_iff.mpr hrow

end Papers.arxiv_2205_05728
