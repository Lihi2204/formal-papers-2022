module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kees van Berkel, Tim S. Lyon, Matteo
   Pascucci, "A logical analysis of instrumentality judgments: means-end relations in the
   context of experience and expectations", arXiv:2209.02287 (v2),
   https://arxiv.org/abs/2209.02287.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2209_02287.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range

/-!
# Deduction Toolkit, $\mathcal{L}_{\mathsf{TLAE}}$-Closure, Single Negation, and Atomic Sets

Develops the Hilbert and normal-modal deduction API for $\mathcal{L}_{\mathsf{TLAE}}$ (deduction
theorem, finite conjunctions/disjunctions, and modal distribution laws), subformulae, single
negation ${\sim}$, the $\mathsf{TLAE}$-closure and negation closure with finiteness, atomic sets
and canonical finite conjunctions $\widehat{X}$, atomic set properties and partition of unity, and
the literal non-recursive closure counterexample from `arXiv:2209.02287v2` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2209_02287.derivable_insert_iff`,
  `Papers.arxiv_2209_02287.provable_histDia_iff`: classical deduction theorem and dual
  historical-past unfolding equivalence.
- `Papers.arxiv_2209_02287.simNeg`, `Papers.arxiv_2209_02287.tlaeClosure`,
  `Papers.arxiv_2209_02287.negClosure`, `Papers.arxiv_2209_02287.tlaeClosure_finite`,
  `Papers.arxiv_2209_02287.negClosure_finite`: recursive $\mathsf{TLAE}$-closure and negation
  closure with finiteness over finite action and agent types.
- `Papers.arxiv_2209_02287.IsConsistentSet`, `Papers.arxiv_2209_02287.IsMaxConsistentSet`,
  `Papers.arxiv_2209_02287.IsAtomicSet`, `Papers.arxiv_2209_02287.AtomicSet`,
  `Papers.arxiv_2209_02287.atomicConj`: consistency, atomic sets, and canonical conjunctions.
- `Papers.arxiv_2209_02287.atomicSet_mem_xor_simNeg`,
  `Papers.arxiv_2209_02287.atomicSet_mem_of_derivable`,
  `Papers.arxiv_2209_02287.atomicSet_or_mem_iff`,
  `Papers.arxiv_2209_02287.atomicSet_histDia_mem_iff`,
  `Papers.arxiv_2209_02287.exists_atomicSet_of_consistent`: structural properties and finite
  Lindenbaum extension for atomic sets.
- `Papers.arxiv_2209_02287.literalTlaeClosure`, `Papers.arxiv_2209_02287.literalNegClosure`,
  `Papers.arxiv_2209_02287.histDia_histBox_bot_mem_and_pastDia_not_mem_literalNegClosure_empty`:
  counterexample to the literal non-recursive wording of closure.

## Source correspondence

- `Resubmission2022.tex` (`arXiv:2209.02287v2`), Section 4 (, single
  negation ${\sim}$ at lines 1053–1061, ,
  , and the Lindenbaum extension lemma at lines 1095–1101).

## Formalization Notes

- In  (lines 1036–1046), the subformula bullet (line 1036) and
  historical-past unfolding bullet *"if $\mathsf{P}\phi \in \Sigma$, then
  $\blacklozenge\mathsf{P}\phi, \blacklozenge\phi \in Cl(\Sigma)$"* (line 1038) must close
  recursively over $Cl(\Sigma)$ / $\neg Cl(\Sigma)$ rather than inspecting only elements of
  $\Sigma$, as required by (iv) (lines 1079, 1088) for
  $\mathsf{P}\mathsf{H}\bot \in Cl(\emptyset)$ (line 1046); proved in
  `histDia_histBox_bot_mem_and_pastDia_not_mem_literalNegClosure_empty` and
  `exists_literalAtomicSet_refuting_histDia_unfolding`, and documented in
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2209_02287

universe u v

/-! ## Propositional and Hilbert Deduction Toolkit -/

section HilbertDeduction

variable {Act : Type u} {Agent : Type v}

/-- Proves any classical propositional tautology via `A0`. -/
theorem provable_taut {φ : Formula Act Agent}
    (h : ∀ b : Formula Act Agent → Bool,
      (∀ ψ, b (.neg ψ) = !b ψ) → (∀ ψ χ, b (.imp ψ χ) = (!b ψ || b χ)) → b φ = true) :
    Provable φ :=
  .ax (.a0 ((Formula.isPropTautology_iff φ).2 h))

theorem provable_id (φ : Formula Act Agent) : Provable (.imp φ φ) :=
  provable_taut fun b _ hi ↦ by simp only [hi]; cases b φ <;> rfl
theorem provable_top : Provable (Formula.top : Formula Act Agent) :=
  provable_taut fun b _ hi ↦ by simp only [Formula.top_def, hi]; cases b (.var 0) <;> rfl
theorem provable_neg_bot : Provable (.neg (Formula.bot : Formula Act Agent)) :=
  provable_taut fun b hn hi ↦ by simp only [Formula.bot_def, hn, hi]; cases b (.var 0) <;> rfl
theorem provable_bot_imp (φ : Formula Act Agent) : Provable (.imp .bot φ) :=
  provable_taut fun b hn hi ↦ by
    simp only [Formula.bot_def, hn, hi]; cases b (.var 0) <;> cases b φ <;> rfl
theorem provable_imp_const (φ ψ : Formula Act Agent) : Provable (.imp φ (.imp ψ φ)) :=
  provable_taut fun b _ hi ↦ by simp only [hi]; cases b φ <;> cases b ψ <;> rfl
theorem provable_imp_distrib (φ ψ χ : Formula Act Agent) :
    Provable (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ))) :=
  provable_taut fun b _ hi ↦ by simp only [hi]; cases b φ <;> cases b ψ <;> cases b χ <;> rfl
theorem provable_imp_trans {φ ψ χ : Formula Act Agent}
    (h1 : Provable (.imp φ ψ)) (h2 : Provable (.imp ψ χ)) : Provable (.imp φ χ) :=
  .mp h2 (.mp h1 (provable_taut fun b _ hi ↦ by
    simp only [hi]; cases b φ <;> cases b ψ <;> cases b χ <;> rfl))
theorem provable_imp_swap {φ ψ χ : Formula Act Agent}
    (h : Provable (.imp φ (.imp ψ χ))) : Provable (.imp ψ (.imp φ χ)) :=
  .mp h (provable_taut fun b _ hi ↦ by
    simp only [hi]; cases b φ <;> cases b ψ <;> cases b χ <;> rfl)
theorem provable_and_left (φ ψ : Formula Act Agent) : Provable (.imp (.and φ ψ) φ) :=
  provable_taut fun b hn hi ↦ by
    simp only [Formula.and_def, hn, hi]; cases b φ <;> cases b ψ <;> rfl
theorem provable_and_right (φ ψ : Formula Act Agent) : Provable (.imp (.and φ ψ) ψ) :=
  provable_taut fun b hn hi ↦ by
    simp only [Formula.and_def, hn, hi]; cases b φ <;> cases b ψ <;> rfl
theorem provable_and_intro {χ φ ψ : Formula Act Agent}
    (h1 : Provable (.imp χ φ)) (h2 : Provable (.imp χ ψ)) : Provable (.imp χ (.and φ ψ)) :=
  .mp h2 (.mp h1 (provable_taut fun b hn hi ↦ by
    simp only [Formula.and_def, hn, hi]; cases b χ <;> cases b φ <;> cases b ψ <;> rfl))
theorem provable_imp_and_iff (χ φ ψ : Formula Act Agent) :
    Provable (.imp χ (.and φ ψ)) ↔ Provable (.imp χ φ) ∧ Provable (.imp χ ψ) :=
  ⟨fun h ↦ ⟨provable_imp_trans h (provable_and_left φ ψ),
      provable_imp_trans h (provable_and_right φ ψ)⟩, fun ⟨h1, h2⟩ ↦ provable_and_intro h1 h2⟩
theorem provable_and_imp_iff (φ ψ χ : Formula Act Agent) :
    Provable (.imp (.and φ ψ) χ) ↔ Provable (.imp φ (.imp ψ χ)) :=
  ⟨fun h ↦ .mp h (provable_taut fun b hn hi ↦ by
      simp only [Formula.and_def, hn, hi]; cases b φ <;> cases b ψ <;> cases b χ <;> rfl),
   fun h ↦ .mp h (provable_taut fun b hn hi ↦ by
      simp only [Formula.and_def, hn, hi]; cases b φ <;> cases b ψ <;> cases b χ <;> rfl)⟩
theorem provable_or_inl (φ ψ : Formula Act Agent) : Provable (.imp φ (.or φ ψ)) :=
  provable_taut fun b hn hi ↦ by
    simp only [Formula.or_def, hn, hi]; cases b φ <;> cases b ψ <;> rfl
theorem provable_or_inr (φ ψ : Formula Act Agent) : Provable (.imp ψ (.or φ ψ)) :=
  provable_taut fun b hn hi ↦ by
    simp only [Formula.or_def, hn, hi]; cases b φ <;> cases b ψ <;> rfl
theorem provable_or_elim {φ ψ χ : Formula Act Agent}
    (h1 : Provable (.imp φ χ)) (h2 : Provable (.imp ψ χ)) : Provable (.imp (.or φ ψ) χ) :=
  .mp h2 (.mp h1 (provable_taut fun b hn hi ↦ by
    simp only [Formula.or_def, hn, hi]; cases b φ <;> cases b ψ <;> cases b χ <;> rfl))
theorem provable_iff_intro {φ ψ : Formula Act Agent}
    (h1 : Provable (.imp φ ψ)) (h2 : Provable (.imp ψ φ)) : Provable (.iff φ ψ) := by
  rw [Formula.iff_def]
  exact .mp h2 (.mp h1 (provable_taut fun b hn hi ↦ by
    simp only [Formula.and_def, hn, hi]; cases b φ <;> cases b ψ <;> rfl))
theorem provable_iff_mp {φ ψ : Formula Act Agent} (h : Provable (.iff φ ψ)) :
    Provable (.imp φ ψ) := by rw [Formula.iff_def] at h; exact .mp h (provable_and_left _ _)
theorem provable_iff_mpr {φ ψ : Formula Act Agent} (h : Provable (.iff φ ψ)) :
    Provable (.imp ψ φ) := by rw [Formula.iff_def] at h; exact .mp h (provable_and_right _ _)
theorem provable_iff_symm {φ ψ : Formula Act Agent} (h : Provable (.iff φ ψ)) :
    Provable (.iff ψ φ) := provable_iff_intro (provable_iff_mpr h) (provable_iff_mp h)
theorem provable_iff_trans {φ ψ χ : Formula Act Agent}
    (h1 : Provable (.iff φ ψ)) (h2 : Provable (.iff ψ χ)) : Provable (.iff φ χ) :=
  provable_iff_intro (provable_imp_trans (provable_iff_mp h1) (provable_iff_mp h2))
    (provable_imp_trans (provable_iff_mpr h2) (provable_iff_mpr h1))
theorem provable_dne (φ : Formula Act Agent) : Provable (.imp (.neg (.neg φ)) φ) :=
  provable_taut fun b hn hi ↦ by simp only [hn, hi]; cases b φ <;> rfl
theorem provable_dni (φ : Formula Act Agent) : Provable (.imp φ (.neg (.neg φ))) :=
  provable_taut fun b hn hi ↦ by simp only [hn, hi]; cases b φ <;> rfl
theorem provable_contrapos {φ ψ : Formula Act Agent} (h : Provable (.imp φ ψ)) :
    Provable (.imp (.neg ψ) (.neg φ)) :=
  .mp h (provable_taut fun b hn hi ↦ by simp only [hn, hi]; cases b φ <;> cases b ψ <;> rfl)
theorem provable_of_neg_imp_bot {φ : Formula Act Agent}
    (h : Provable (.imp (.neg φ) .bot)) : Provable φ :=
  .mp h (provable_taut fun b hn hi ↦ by
    simp only [Formula.bot_def, hn, hi]; cases b φ <;> cases b (.var 0) <;> rfl)
theorem provable_and_neg_imp_bot (φ : Formula Act Agent) :
    Provable (.imp (.and φ (.neg φ)) .bot) :=
  provable_taut fun b hn hi ↦ by
    simp only [Formula.and_def, Formula.bot_def, hn, hi]; cases b φ <;> cases b (.var 0) <;> rfl

theorem provable_iff_neg_congr {φ ψ : Formula Act Agent} (h : Provable (.iff φ ψ)) :
    Provable (.iff (.neg φ) (.neg ψ)) :=
  provable_iff_intro (provable_contrapos (provable_iff_mpr h))
    (provable_contrapos (provable_iff_mp h))

theorem provable_conjList_imp_mem {l : List (Formula Act Agent)} {φ : Formula Act Agent}
    (h : φ ∈ l) : Provable (.imp (.conjList l) φ) := by
  induction l with
  | nil => simp at h
  | cons ψ l ih =>
    rw [Formula.conjList_cons]
    exact (List.mem_cons.1 h).elim (fun hφ ↦ hφ ▸ provable_and_left ψ (.conjList l))
      fun hm ↦ provable_imp_trans (provable_and_right ψ (.conjList l)) (ih hm)

theorem provable_imp_conjList_iff (χ : Formula Act Agent) (l : List (Formula Act Agent)) :
    Provable (.imp χ (.conjList l)) ↔ ∀ φ ∈ l, Provable (.imp χ φ) := by
  induction l with
  | nil => simp [Provable.mp provable_top (provable_imp_const .top χ)]
  | cons ψ l ih => simp [provable_imp_and_iff, ih]

theorem provable_conjList_subset {l₁ l₂ : List (Formula Act Agent)}
    (h : ∀ φ ∈ l₂, φ ∈ l₁) : Provable (.imp (.conjList l₁) (.conjList l₂)) :=
  (provable_imp_conjList_iff _ _).2 fun φ hφ ↦ provable_conjList_imp_mem (h φ hφ)

theorem provable_mem_imp_disjList {l : List (Formula Act Agent)} {φ : Formula Act Agent}
    (h : φ ∈ l) : Provable (.imp φ (.disjList l)) := by
  induction l with
  | nil => simp at h
  | cons ψ l ih =>
    rw [Formula.disjList_cons]
    exact (List.mem_cons.1 h).elim (fun hφ ↦ hφ ▸ provable_or_inl ψ (.disjList l))
      fun hm ↦ provable_imp_trans (ih hm) (provable_or_inr ψ (.disjList l))

theorem provable_disjList_imp_iff (l : List (Formula Act Agent)) (χ : Formula Act Agent) :
    Provable (.imp (.disjList l) χ) ↔ ∀ φ ∈ l, Provable (.imp φ χ) := by
  induction l with
  | nil => simp [provable_bot_imp χ]
  | cons ψ l ih =>
    simp only [Formula.disjList_cons, List.mem_cons, forall_eq_or_imp, ← ih]
    exact ⟨fun h ↦ ⟨provable_imp_trans (provable_or_inl _ _) h,
        provable_imp_trans (provable_or_inr _ _) h⟩, fun ⟨h1, h2⟩ ↦ provable_or_elim h1 h2⟩

theorem Derivable.mem {Γ : Set (Formula Act Agent)} {φ : Formula Act Agent} (h : φ ∈ Γ) :
    Derivable Γ φ := by
  rw [derivable_iff]; exact ⟨[φ], by simp [h], by simpa using provable_and_left φ .top⟩

theorem Derivable.of_provable {Γ : Set (Formula Act Agent)} {ψ : Formula Act Agent}
    (h : Provable ψ) : Derivable Γ ψ := by
  rw [derivable_iff]; exact ⟨[], by simp, by simpa using .mp h (provable_imp_const ψ .top)⟩

theorem Derivable.mono {Γ Δ : Set (Formula Act Agent)} {ψ : Formula Act Agent}
    (hsub : Γ ⊆ Δ) (h : Derivable Γ ψ) : Derivable Δ ψ := by
  rw [derivable_iff] at h ⊢; rcases h with ⟨l, hl, hp⟩
  exact ⟨l, fun φ hφ ↦ hsub (hl φ hφ), hp⟩

theorem Derivable.mp {Γ : Set (Formula Act Agent)} {φ ψ : Formula Act Agent}
    (hφ : Derivable Γ φ) (himp : Derivable Γ (.imp φ ψ)) : Derivable Γ ψ := by
  rw [derivable_iff] at hφ himp ⊢
  rcases hφ with ⟨l₁, hl₁, hp₁⟩; rcases himp with ⟨l₂, hl₂, hp₂⟩
  refine ⟨l₁ ++ l₂, fun θ hθ ↦ (List.mem_append.1 hθ).elim (hl₁ θ) (hl₂ θ), ?_⟩
  have hsub₁ : Provable (.imp (.conjList (l₁ ++ l₂)) (.conjList l₁)) :=
    provable_conjList_subset fun θ hθ ↦ List.mem_append_left l₂ hθ
  have hsub₂ : Provable (.imp (.conjList (l₁ ++ l₂)) (.conjList l₂)) :=
    provable_conjList_subset fun θ hθ ↦ List.mem_append_right l₁ hθ
  exact .mp (provable_imp_trans hsub₁ hp₁)
    (.mp (provable_imp_trans hsub₂ hp₂) (provable_imp_distrib _ φ ψ))

/-- Classical deduction theorem for $\mathcal{L}_{\mathsf{TLAE}}$ derivability. -/
theorem derivable_insert_iff {Γ : Set (Formula Act Agent)} {φ ψ : Formula Act Agent} :
    Derivable (insert φ Γ) ψ ↔ Derivable Γ (.imp φ ψ) := by
  classical
  rw [derivable_iff, derivable_iff]
  refine ⟨fun ⟨l, hl, hp⟩ ↦ ?_, fun ⟨l, hl, hp⟩ ↦ ?_⟩
  · let l' := l.filter fun θ ↦ decide (θ ≠ φ)
    refine ⟨l', fun θ hθ ↦ ?_, ?_⟩
    · rcases List.mem_filter.1 hθ with ⟨hmem, hne⟩
      exact (Set.mem_insert_iff.1 (hl θ hmem)).elim (fun h ↦ by subst h; simp at hne) id
    · have hle : Provable (.imp (.and φ (.conjList l')) (.conjList l)) :=
        (provable_imp_conjList_iff _ _).2 fun θ hθ ↦
          if hθφ : θ = φ then hθφ ▸ provable_and_left _ _
          else provable_imp_trans (provable_and_right φ (.conjList l'))
            (provable_conjList_imp_mem (List.mem_filter.2 ⟨hθ, decide_eq_true hθφ⟩))
      exact provable_imp_swap ((provable_and_imp_iff φ (.conjList l') ψ).1
        (provable_imp_trans hle hp))
  · refine ⟨φ :: l, fun θ hθ ↦ (List.mem_cons.1 hθ).elim (fun h ↦ h ▸ Set.mem_insert φ Γ)
      fun hm ↦ Set.mem_insert_of_mem φ (hl θ hm), ?_⟩
    rw [Formula.conjList_cons, provable_and_imp_iff]; exact provable_imp_swap hp

theorem derivable_singleton_iff {φ ψ : Formula Act Agent} :
    Derivable ({φ} : Set (Formula Act Agent)) ψ ↔ Provable (.imp φ ψ) := by
  have hs : ({φ} : Set (Formula Act Agent)) = insert φ ∅ := by ext; simp
  rw [hs, derivable_insert_iff, derivable_empty_iff]

theorem Derivable.by_contra {Γ : Set (Formula Act Agent)} {φ : Formula Act Agent}
    (h : Derivable (insert (.neg φ) Γ) .bot) : Derivable Γ φ :=
  Derivable.mp (derivable_insert_iff.1 h) (Derivable.of_provable (provable_taut fun b hn hi ↦ by
    simp only [Formula.bot_def, hn, hi]; cases b φ <;> cases b (.var 0) <;> rfl))

end HilbertDeduction

/-! ## Normal-Modal Rules and Temporal-Action Consequences -/

section ModalDeduction

variable {Act : Type u} {Agent : Type v}

private theorem normal_box_and_dia_imp {boxOp diaOp : Formula Act Agent → Formula Act Agent}
    (hdia : ∀ θ, diaOp θ = .neg (boxOp (.neg θ)))
    (hnec : ∀ {θ}, Provable θ → Provable (boxOp θ))
    (hk : ∀ θ₁ θ₂, Provable (.imp (boxOp (.imp θ₁ θ₂)) (.imp (boxOp θ₁) (boxOp θ₂))))
    (φ ψ : Formula Act Agent) : Provable (.imp (.and (boxOp φ) (diaOp ψ)) (diaOp (.and φ ψ))) := by
  rw [hdia, hdia]
  have ht : Provable (.imp φ (.imp (.neg (.and φ ψ)) (.neg ψ))) := provable_taut fun b hn hi ↦ by
    simp only [Formula.and_def, hn, hi]; cases b φ <;> cases b ψ <;> rfl
  have hbox := provable_imp_trans (.mp (hnec ht) (hk _ _)) (hk _ _)
  refine (provable_and_imp_iff _ _ _).2 (.mp hbox (provable_taut fun b hn hi ↦ ?_))
  simp only [hn, hi]
  cases b (boxOp φ) <;> cases b (boxOp (.neg (.and φ ψ))) <;> cases b (boxOp (.neg ψ)) <;> rfl

private theorem normal_dia_bot_imp_bot {boxOp diaOp : Formula Act Agent → Formula Act Agent}
    (hdia : ∀ θ, diaOp θ = .neg (boxOp (.neg θ)))
    (hnec : ∀ {θ}, Provable θ → Provable (boxOp θ)) : Provable (.imp (diaOp .bot) .bot) := by
  rw [hdia]
  exact .mp (hnec provable_neg_bot) (provable_taut fun b hn hi ↦ by
    simp only [Formula.bot_def, hn, hi]
    cases b (boxOp (.neg (.neg (.imp (.var 0) (.var 0))))) <;> cases b (.var 0) <;> rfl)

private theorem normal_dia_disjList_iff {boxOp diaOp : Formula Act Agent → Formula Act Agent}
    (hdia : ∀ θ, diaOp θ = .neg (boxOp (.neg θ)))
    (hnec : ∀ {θ}, Provable θ → Provable (boxOp θ))
    (hk : ∀ θ₁ θ₂, Provable (.imp (boxOp (.imp θ₁ θ₂)) (.imp (boxOp θ₁) (boxOp θ₂))))
    (l : List (Formula Act Agent)) :
    Provable (.iff (diaOp (.disjList l)) (.disjList (l.map diaOp))) := by
  have hor_imp : ∀ φ ψ, Provable (.imp (diaOp (.or φ ψ)) (.or (diaOp φ) (diaOp ψ))) := by
    intro φ ψ; rw [hdia, hdia, hdia]
    have h1 : Provable (.imp (.neg (.or (.neg (boxOp (.neg φ))) (.neg (boxOp (.neg ψ)))))
        (.and (boxOp (.neg φ)) (boxOp (.neg ψ)))) := provable_taut fun b hn hi ↦ by
      simp only [Formula.or_def, Formula.and_def, hn, hi]
      cases b (boxOp (.neg φ)) <;> cases b (boxOp (.neg ψ)) <;> rfl
    have h2 : Provable (.imp (.neg φ) (.imp (.neg ψ) (.neg (.or φ ψ)))) :=
      provable_taut fun b hn hi ↦ by
        simp only [Formula.or_def, hn, hi]; cases b φ <;> cases b ψ <;> rfl
    have h3 : Provable (.imp (.and (boxOp (.neg φ)) (boxOp (.neg ψ))) (boxOp (.neg (.or φ ψ)))) :=
      (provable_and_imp_iff _ _ _).2
        (provable_imp_trans (.mp (hnec h2) (hk _ _)) (hk _ _))
    exact provable_imp_trans (provable_contrapos (provable_imp_trans h1 h3)) (provable_dne _)
  have himp : Provable (.imp (diaOp (.disjList l)) (.disjList (l.map diaOp))) := by
    induction l with
    | nil => simpa using normal_dia_bot_imp_bot hdia hnec
    | cons φ l ih =>
      simp only [Formula.disjList_cons, List.map_cons]
      exact provable_imp_trans (hor_imp φ (.disjList l))
        (provable_or_elim (provable_or_inl _ _) (provable_imp_trans ih (provable_or_inr _ _)))
  refine provable_iff_intro himp ((provable_disjList_imp_iff _ _).2 fun ψ hψ ↦ ?_)
  rcases List.mem_map.1 hψ with ⟨φ, hφ, rfl⟩
  rw [hdia, hdia]
  exact provable_contrapos (.mp (hnec (provable_contrapos (provable_mem_imp_disjList hφ))) (hk _ _))

theorem provable_box_imp {φ ψ : Formula Act Agent} (h : Provable (.imp φ ψ)) :
    Provable (.imp (.box φ) (.box ψ)) := .mp (.necBox h) (.ax (.a1 φ ψ))
theorem provable_actBox_imp {φ ψ : Formula Act Agent} (h : Provable (.imp φ ψ)) :
    Provable (.imp (.actBox φ) (.actBox ψ)) := .mp (.necActBox h) (.ax (.a2 φ ψ))
theorem provable_pastBox_imp {φ ψ : Formula Act Agent} (h : Provable (.imp φ ψ)) :
    Provable (.imp (.pastBox φ) (.pastBox ψ)) := .mp (.necPastBox h) (.ax (.a8 φ ψ))
theorem provable_histBox_imp {φ ψ : Formula Act Agent} (h : Provable (.imp φ ψ)) :
    Provable (.imp (.histBox φ) (.histBox ψ)) := .mp (.necHist h) (.ax (.a7 φ ψ))

theorem provable_imp_dia {φ ψ : Formula Act Agent} (h : Provable (.imp φ ψ)) :
    Provable (.imp (.dia φ) (.dia ψ)) := by
  rw [Formula.dia_def, Formula.dia_def]
  exact provable_contrapos (provable_box_imp (provable_contrapos h))

theorem provable_imp_actDia {φ ψ : Formula Act Agent} (h : Provable (.imp φ ψ)) :
    Provable (.imp (.actDia φ) (.actDia ψ)) := by
  rw [Formula.actDia_def, Formula.actDia_def]
  exact provable_contrapos (provable_actBox_imp (provable_contrapos h))

theorem provable_imp_pastDia {φ ψ : Formula Act Agent} (h : Provable (.imp φ ψ)) :
    Provable (.imp (.pastDia φ) (.pastDia ψ)) := by
  rw [Formula.pastDia_def, Formula.pastDia_def]
  exact provable_contrapos (provable_pastBox_imp (provable_contrapos h))

theorem provable_imp_histDia {φ ψ : Formula Act Agent} (h : Provable (.imp φ ψ)) :
    Provable (.imp (.histDia φ) (.histDia ψ)) := by
  rw [Formula.histDia_def, Formula.histDia_def]
  exact provable_contrapos (provable_histBox_imp (provable_contrapos h))

theorem provable_pastBoxIter_imp (k : ℕ) {φ ψ : Formula Act Agent} (h : Provable (.imp φ ψ)) :
    Provable (.imp (.pastBoxIter k φ) (.pastBoxIter k ψ)) := by
  induction k with
  | zero => simpa using h
  | succ k ih => simp only [Formula.pastBoxIter_succ]; exact provable_pastBox_imp ih

theorem provable_pastDiaIter_imp (k : ℕ) {φ ψ : Formula Act Agent} (h : Provable (.imp φ ψ)) :
    Provable (.imp (.pastDiaIter k φ) (.pastDiaIter k ψ)) := by
  induction k with
  | zero => simpa using h
  | succ k ih => simp only [Formula.pastDiaIter_succ]; exact provable_imp_pastDia ih

theorem provable_box_and_dia_imp_dia_and (φ ψ : Formula Act Agent) :
    Provable (.imp (.and (.box φ) (.dia ψ)) (.dia (.and φ ψ))) :=
  normal_box_and_dia_imp Formula.dia_def .necBox (fun a b ↦ .ax (.a1 a b)) φ ψ

theorem provable_actBox_and_actDia_imp_actDia_and (φ ψ : Formula Act Agent) :
    Provable (.imp (.and (.actBox φ) (.actDia ψ)) (.actDia (.and φ ψ))) :=
  normal_box_and_dia_imp Formula.actDia_def .necActBox (fun a b ↦ .ax (.a2 a b)) φ ψ

theorem provable_pastBox_and_pastDia_imp_pastDia_and (φ ψ : Formula Act Agent) :
    Provable (.imp (.and (.pastBox φ) (.pastDia ψ)) (.pastDia (.and φ ψ))) :=
  normal_box_and_dia_imp Formula.pastDia_def .necPastBox (fun a b ↦ .ax (.a8 a b)) φ ψ

theorem provable_actDia_and_actDia_imp_actDia_and (φ ψ : Formula Act Agent) :
    Provable (.imp (.and (.actDia φ) (.actDia ψ)) (.actDia (.and φ ψ))) :=
  provable_imp_trans (provable_and_intro (provable_imp_trans (provable_and_left _ _) (.ax (.a3 φ)))
    (provable_and_right _ _)) (provable_actBox_and_actDia_imp_actDia_and φ ψ)

theorem provable_pastDia_and_pastDia_imp_pastDia_and (φ ψ : Formula Act Agent) :
    Provable (.imp (.and (.pastDia φ) (.pastDia ψ)) (.pastDia (.and φ ψ))) :=
  provable_imp_trans (provable_and_intro
    (provable_imp_trans (provable_and_left _ _) (.ax (.a12 φ)))
    (provable_and_right _ _)) (provable_pastBox_and_pastDia_imp_pastDia_and φ ψ)

theorem provable_dia_bot_imp_bot : Provable (.imp (.dia (.bot : Formula Act Agent)) .bot) :=
  normal_dia_bot_imp_bot Formula.dia_def .necBox
theorem provable_actDia_bot_imp_bot : Provable (.imp (.actDia (.bot : Formula Act Agent)) .bot) :=
  normal_dia_bot_imp_bot Formula.actDia_def .necActBox
theorem provable_pastDia_bot_imp_bot : Provable (.imp (.pastDia (.bot : Formula Act Agent)) .bot) :=
  normal_dia_bot_imp_bot Formula.pastDia_def .necPastBox

theorem provable_dia_disjList_iff (l : List (Formula Act Agent)) :
    Provable (.iff (.dia (.disjList l)) (.disjList (l.map .dia))) :=
  normal_dia_disjList_iff Formula.dia_def .necBox (fun a b ↦ .ax (.a1 a b)) l
theorem provable_dia_disjList (l : List (Formula Act Agent)) :
    Provable (.imp (.dia (.disjList l)) (.disjList (l.map .dia))) :=
  provable_iff_mp (provable_dia_disjList_iff l)

theorem provable_actDia_disjList_iff (l : List (Formula Act Agent)) :
    Provable (.iff (.actDia (.disjList l)) (.disjList (l.map .actDia))) :=
  normal_dia_disjList_iff Formula.actDia_def .necActBox (fun a b ↦ .ax (.a2 a b)) l
theorem provable_actDia_disjList (l : List (Formula Act Agent)) :
    Provable (.imp (.actDia (.disjList l)) (.disjList (l.map .actDia))) :=
  provable_iff_mp (provable_actDia_disjList_iff l)

theorem provable_pastDia_disjList_iff (l : List (Formula Act Agent)) :
    Provable (.iff (.pastDia (.disjList l)) (.disjList (l.map .pastDia))) :=
  normal_dia_disjList_iff Formula.pastDia_def .necPastBox (fun a b ↦ .ax (.a8 a b)) l
theorem provable_pastDia_disjList (l : List (Formula Act Agent)) :
    Provable (.imp (.pastDia (.disjList l)) (.disjList (l.map .pastDia))) :=
  provable_iff_mp (provable_pastDia_disjList_iff l)

/-- Dual fixed-point equivalence $\vdash \mathsf{P} \phi \leftrightarrow
(\blacklozenge \mathsf{P} \phi \lor \blacklozenge \phi)$ derived from `A9`. -/
theorem provable_histDia_iff (φ : Formula Act Agent) :
    Provable (.iff (.histDia φ) (.or (.pastDia (.histDia φ)) (.pastDia φ))) := by
  have h0 : Provable (.iff (.histDia φ) (.neg (.histBox (.neg φ)))) := by
    rw [Formula.histDia_def]; exact provable_iff_intro (provable_id _) (provable_id _)
  have ha9 := provable_iff_neg_congr (.ax (.a9 (.neg φ)))
  have hin : Provable (.iff (.neg (.pastBox (.histBox (.neg φ)))) (.pastDia (.histDia φ))) := by
    rw [Formula.pastDia_def, Formula.histDia_def]
    exact provable_iff_neg_congr (provable_iff_intro (provable_pastBox_imp (provable_dni _))
      (provable_pastBox_imp (provable_dne _)))
  have hdm : Provable (.iff (.neg (.and (.pastBox (.neg φ)) (.pastBox (.histBox (.neg φ)))))
      (.or (.pastDia (.histDia φ)) (.pastDia φ))) := by
    rw [Formula.pastDia_def (φ := φ)]
    refine .mp hin (provable_taut fun b hn hi ↦ ?_)
    simp only [Formula.iff_def, Formula.and_def, Formula.or_def, hn, hi]
    cases b (.pastBox (.neg φ)) <;> cases b (.pastBox (.histBox (.neg φ))) <;>
      cases b (.pastDia (.histDia φ)) <;> rfl
  exact provable_iff_trans h0 (provable_iff_trans ha9 hdm)

/-- Past-linearity and `A9` consequence
$\vdash \neg \mathsf{H} \phi \to \blacksquare(\neg \phi \lor \neg \mathsf{H} \phi)$. -/
theorem provable_neg_histBox_imp (φ : Formula Act Agent) :
    Provable (.imp (.neg (.histBox φ)) (.pastBox (.or (.neg φ) (.neg (.histBox φ))))) := by
  have ha9 : Provable (.imp (.neg (.histBox φ))
      (.or (.neg (.pastBox φ)) (.neg (.pastBox (.histBox φ))))) :=
    provable_imp_trans (provable_contrapos (provable_iff_mpr (.ax (.a9 φ))))
      (provable_taut fun b hn hi ↦ by
        simp only [Formula.and_def, Formula.or_def, hn, hi]
        cases b (.pastBox φ) <;> cases b (.pastBox (.histBox φ)) <;> rfl)
  have hstep : ∀ θ : Formula Act Agent, Provable (.imp (.neg (.pastBox θ)) (.pastBox (.neg θ))) :=
    fun θ ↦ provable_imp_trans (by
      rw [Formula.pastDia_def]
      exact provable_contrapos (provable_pastBox_imp (provable_dne θ))) (.ax (.a12 (.neg θ)))
  exact provable_imp_trans ha9 (provable_or_elim
    (provable_imp_trans (hstep φ) (provable_pastBox_imp (provable_or_inl _ _)))
    (provable_imp_trans (hstep (.histBox φ)) (provable_pastBox_imp (provable_or_inr _ _))))

theorem provable_histBox_bot_imp_pastBox (ψ : Formula Act Agent) :
    Provable (.imp (.histBox .bot) (.pastBox ψ)) :=
  provable_imp_trans
    (provable_imp_trans (provable_iff_mp (.ax (.a9 .bot))) (provable_and_left _ _))
    (provable_pastBox_imp (provable_bot_imp ψ))

theorem provable_histBox_bot_imp_histBox (ψ : Formula Act Agent) :
    Provable (.imp (.histBox .bot) (.histBox ψ)) := provable_histBox_imp (provable_bot_imp ψ)

end ModalDeduction

/-! ## Subformulae, Single Negation, $\mathsf{TLAE}$-Closure, and Negation Closure -/

section Closure

variable {Act : Type u} {Agent : Type v}

/-- Syntactic subformula list of an $\mathcal{L}_{\mathsf{TLAE}}$-formula. -/
def Formula.subformulas : Formula Act Agent → List (Formula Act Agent)
  | .var k => [.var k]
  | .expWitness α => [.expWitness α]
  | .actWitness α δ => [.actWitness α δ]
  | .neg φ => .neg φ :: φ.subformulas
  | .imp φ ψ => .imp φ ψ :: (φ.subformulas ++ ψ.subformulas)
  | .box φ => .box φ :: φ.subformulas
  | .actBox φ => .actBox φ :: φ.subformulas
  | .pastBox φ => .pastBox φ :: φ.subformulas
  | .histBox φ => .histBox φ :: φ.subformulas

@[simp] theorem Formula.subformulas_var (k : ℕ) :
    (Formula.var k : Formula Act Agent).subformulas = [.var k] := by simp [Formula.subformulas]
@[simp] theorem Formula.subformulas_expWitness (α : Agent) :
    (Formula.expWitness α : Formula Act Agent).subformulas = [.expWitness α] := by
  simp [Formula.subformulas]
@[simp] theorem Formula.subformulas_actWitness (α : Agent) (δ : Act) :
    (Formula.actWitness α δ).subformulas = [.actWitness α δ] := by simp [Formula.subformulas]
@[simp] theorem Formula.subformulas_neg (φ : Formula Act Agent) :
    (Formula.neg φ).subformulas = .neg φ :: φ.subformulas := by simp [Formula.subformulas]
@[simp] theorem Formula.subformulas_imp (φ ψ : Formula Act Agent) :
    (Formula.imp φ ψ).subformulas = .imp φ ψ :: (φ.subformulas ++ ψ.subformulas) := by
  simp [Formula.subformulas]
@[simp] theorem Formula.subformulas_box (φ : Formula Act Agent) :
    (Formula.box φ).subformulas = .box φ :: φ.subformulas := by simp [Formula.subformulas]
@[simp] theorem Formula.subformulas_actBox (φ : Formula Act Agent) :
    (Formula.actBox φ).subformulas = .actBox φ :: φ.subformulas := by simp [Formula.subformulas]
@[simp] theorem Formula.subformulas_pastBox (φ : Formula Act Agent) :
    (Formula.pastBox φ).subformulas = .pastBox φ :: φ.subformulas := by simp [Formula.subformulas]
@[simp] theorem Formula.subformulas_histBox (φ : Formula Act Agent) :
    (Formula.histBox φ).subformulas = .histBox φ :: φ.subformulas := by simp [Formula.subformulas]

theorem Formula.self_mem_subformulas (φ : Formula Act Agent) : φ ∈ φ.subformulas := by
  cases φ <;> simp

theorem Formula.subformulas_trans {φ ψ χ : Formula Act Agent}
    (h1 : φ ∈ ψ.subformulas) (h2 : ψ ∈ χ.subformulas) : φ ∈ χ.subformulas := by
  induction χ with
  | var _ | expWitness _ | actWitness _ _ =>
    simp only [subformulas_var, subformulas_expWitness, subformulas_actWitness,
      List.mem_singleton] at h2
    exact h2 ▸ h1
  | neg θ ih | box θ ih | actBox θ ih | pastBox θ ih | histBox θ ih =>
    simp only [subformulas_neg, subformulas_box, subformulas_actBox, subformulas_pastBox,
      subformulas_histBox, List.mem_cons] at h2
    exact h2.elim (fun h ↦ h ▸ h1) fun hm ↦ List.mem_cons_of_mem _ (ih hm)
  | imp θ₁ θ₂ ih₁ ih₂ =>
    simp only [subformulas_imp, List.mem_cons, List.mem_append] at h2
    exact h2.elim (fun h ↦ h ▸ h1) fun hm ↦ List.mem_cons_of_mem _
      (hm.elim (fun h ↦ List.mem_append_left _ (ih₁ h)) fun h ↦ List.mem_append_right _ (ih₂ h))

theorem Formula.mem_subformulas_neg (φ : Formula Act Agent) :
    φ ∈ (Formula.neg φ).subformulas := by simp [φ.self_mem_subformulas]
theorem Formula.mem_subformulas_imp_left (φ ψ : Formula Act Agent) :
    φ ∈ (Formula.imp φ ψ).subformulas := by simp [φ.self_mem_subformulas]
theorem Formula.mem_subformulas_imp_right (φ ψ : Formula Act Agent) :
    ψ ∈ (Formula.imp φ ψ).subformulas := by simp [ψ.self_mem_subformulas]
theorem Formula.mem_subformulas_box (φ : Formula Act Agent) :
    φ ∈ (Formula.box φ).subformulas := by simp [φ.self_mem_subformulas]
theorem Formula.mem_subformulas_actBox (φ : Formula Act Agent) :
    φ ∈ (Formula.actBox φ).subformulas := by simp [φ.self_mem_subformulas]
theorem Formula.mem_subformulas_pastBox (φ : Formula Act Agent) :
    φ ∈ (Formula.pastBox φ).subformulas := by simp [φ.self_mem_subformulas]
theorem Formula.mem_subformulas_histBox (φ : Formula Act Agent) :
    φ ∈ (Formula.histBox φ).subformulas := by simp [φ.self_mem_subformulas]

/-- Single-negation operator ${\sim} \phi$ stripping a top-level negation or prefixing $\neg$. -/
def simNeg (φ : Formula Act Agent) : Formula Act Agent :=
  match φ with | .neg ψ => ψ | _ => .neg φ

theorem simNeg_def (φ : Formula Act Agent) :
    simNeg φ = match φ with | .neg ψ => ψ | _ => .neg φ := by rfl

@[simp] theorem simNeg_neg (φ : Formula Act Agent) : simNeg (.neg φ) = φ := by simp [simNeg]

theorem simNeg_of_not_neg {φ : Formula Act Agent} (h : ∀ ψ, φ ≠ .neg ψ) : simNeg φ = .neg φ := by
  cases φ with | neg ψ => exact False.elim (h ψ rfl) | _ => simp [simNeg]

theorem provable_iff_simNeg_neg (φ : Formula Act Agent) : Provable (.iff (simNeg φ) (.neg φ)) := by
  cases φ with
  | neg ψ => simp only [simNeg_neg]; exact provable_iff_intro (provable_dni ψ) (provable_dne ψ)
  | _ => simp only [simNeg_def]; exact provable_iff_intro (provable_id _) (provable_id _)

theorem provable_or_simNeg (φ : Formula Act Agent) : Provable (.or φ (simNeg φ)) :=
  .mp (provable_iff_mpr (provable_iff_simNeg_neg φ)) (provable_taut fun b hn hi ↦ by
    simp only [Formula.or_def, hn, hi]; cases b φ <;> cases b (simNeg φ) <;> rfl)

theorem provable_and_simNeg_imp_bot (φ : Formula Act Agent) :
    Provable (.imp (.and φ (simNeg φ)) .bot) :=
  .mp (provable_iff_mp (provable_iff_simNeg_neg φ)) (provable_taut fun b hn hi ↦ by
    simp only [Formula.and_def, Formula.bot_def, hn, hi]
    cases b φ <;> cases b (simNeg φ) <;> cases b (.var 0) <;> rfl)

theorem provable_neg_box_iff_dia_simNeg (φ : Formula Act Agent) :
    Provable (.iff (.neg (.box φ)) (.dia (simNeg φ))) := by
  rw [Formula.dia_def]
  have hs := provable_iff_neg_congr (provable_iff_symm (provable_iff_simNeg_neg φ))
  exact provable_iff_neg_congr (provable_iff_intro
    (provable_box_imp (provable_imp_trans (provable_dni φ) (provable_iff_mp hs)))
    (provable_box_imp (provable_imp_trans (provable_iff_mpr hs) (provable_dne φ))))

theorem provable_neg_actBox_iff_actDia_simNeg (φ : Formula Act Agent) :
    Provable (.iff (.neg (.actBox φ)) (.actDia (simNeg φ))) := by
  rw [Formula.actDia_def]
  have hs := provable_iff_neg_congr (provable_iff_symm (provable_iff_simNeg_neg φ))
  exact provable_iff_neg_congr (provable_iff_intro
    (provable_actBox_imp (provable_imp_trans (provable_dni φ) (provable_iff_mp hs)))
    (provable_actBox_imp (provable_imp_trans (provable_iff_mpr hs) (provable_dne φ))))

theorem provable_neg_pastBox_iff_pastDia_simNeg (φ : Formula Act Agent) :
    Provable (.iff (.neg (.pastBox φ)) (.pastDia (simNeg φ))) := by
  rw [Formula.pastDia_def]
  have hs := provable_iff_neg_congr (provable_iff_symm (provable_iff_simNeg_neg φ))
  exact provable_iff_neg_congr (provable_iff_intro
    (provable_pastBox_imp (provable_imp_trans (provable_dni φ) (provable_iff_mp hs)))
    (provable_pastBox_imp (provable_imp_trans (provable_iff_mpr hs) (provable_dne φ))))

/-- Predicate characterizing subformula-closed sets closed under historical-past one-step
unfolding and containing $\mathsf{H}\bot$ and $\mathsf{P}\mathsf{H}\bot$. -/
def IsClosureSet (S : Set (Formula Act Agent)) : Prop :=
  (∀ ψ ∈ S, ∀ φ ∈ ψ.subformulas, φ ∈ S) ∧ Formula.histBox .bot ∈ S ∧
    Formula.histDia (.histBox .bot) ∈ S ∧
    (∀ φ, Formula.histBox φ ∈ S → Formula.pastBox φ ∈ S ∧ Formula.pastBox (.histBox φ) ∈ S) ∧
    (∀ φ, Formula.histDia φ ∈ S ∪ (simNeg '' S) →
      Formula.pastDia φ ∈ S ∧ Formula.pastDia (.histDia φ) ∈ S)

theorem isClosureSet_def (S : Set (Formula Act Agent)) :
    IsClosureSet S = ((∀ ψ ∈ S, ∀ φ ∈ ψ.subformulas, φ ∈ S) ∧ Formula.histBox .bot ∈ S ∧
      Formula.histDia (.histBox .bot) ∈ S ∧
      (∀ φ, Formula.histBox φ ∈ S → Formula.pastBox φ ∈ S ∧ Formula.pastBox (.histBox φ) ∈ S) ∧
      (∀ φ, Formula.histDia φ ∈ S ∪ (simNeg '' S) →
        Formula.pastDia φ ∈ S ∧ Formula.pastDia (.histDia φ) ∈ S)) := by rfl

@[simp] theorem isClosureSet_iff (S : Set (Formula Act Agent)) :
    IsClosureSet S ↔ (∀ ψ ∈ S, ∀ φ ∈ ψ.subformulas, φ ∈ S) ∧ Formula.histBox .bot ∈ S ∧
      Formula.histDia (.histBox .bot) ∈ S ∧
      (∀ φ, Formula.histBox φ ∈ S → Formula.pastBox φ ∈ S ∧ Formula.pastBox (.histBox φ) ∈ S) ∧
      (∀ φ, Formula.histDia φ ∈ S ∪ (simNeg '' S) →
        Formula.pastDia φ ∈ S ∧ Formula.pastDia (.histDia φ) ∈ S) := by simp [IsClosureSet]

/-- Inductive generation of the $\mathsf{TLAE}$-closure $Cl(\Phi)$. -/
inductive InTlaeClosure (Φ : Set (Formula Act Agent)) : Formula Act Agent → Prop
  | mem {φ} : φ ∈ Φ → InTlaeClosure Φ φ
  | subformula {ψ φ} : InTlaeClosure Φ ψ → φ ∈ ψ.subformulas → InTlaeClosure Φ φ
  | actWitness (α : Agent) (δ : Act) : InTlaeClosure Φ (.actWitness α δ)
  | expWitness (α : Agent) : InTlaeClosure Φ (.expWitness α)
  | histBox_bot : InTlaeClosure Φ (.histBox .bot)
  | histDia_histBox_bot : InTlaeClosure Φ (.histDia (.histBox .bot))
  | dia_neg_expWitness {α : Agent} :
      .dia (.expWitness α) ∈ Φ → InTlaeClosure Φ (.dia (.neg (.expWitness α)))
  | dia_conjList_translateAct {l : List (Agent × ActionType Act)} :
      l ≠ [] → (l.map Prod.fst).Nodup → (∀ p ∈ l, .dia (translateAct p.1 p.2) ∈ Φ) →
      InTlaeClosure Φ (.dia (.conjList (l.map fun p ↦ translateAct p.1 p.2)))
  | pastBox_of_histBox {φ} : InTlaeClosure Φ (.histBox φ) → InTlaeClosure Φ (.pastBox φ)
  | pastBox_histBox_of_histBox {φ} :
      InTlaeClosure Φ (.histBox φ) → InTlaeClosure Φ (.pastBox (.histBox φ))
  | pastDia_of_histBox_neg {φ} : InTlaeClosure Φ (.histBox (.neg φ)) → InTlaeClosure Φ (.pastDia φ)
  | pastDia_histDia_of_histBox_neg {φ} :
      InTlaeClosure Φ (.histBox (.neg φ)) → InTlaeClosure Φ (.pastDia (.histDia φ))

/-- The $\mathsf{TLAE}$-closure $Cl(\Phi)$ of a set of formulae $\Phi$. -/
def tlaeClosure (Φ : Set (Formula Act Agent)) : Set (Formula Act Agent) := {φ | InTlaeClosure Φ φ}

theorem tlaeClosure_def (Φ : Set (Formula Act Agent)) :
    tlaeClosure Φ = {φ | InTlaeClosure Φ φ} := by rfl
@[simp] theorem mem_tlaeClosure_iff (Φ : Set (Formula Act Agent)) (φ : Formula Act Agent) :
    φ ∈ tlaeClosure Φ ↔ InTlaeClosure Φ φ := by simp [tlaeClosure]

theorem subset_tlaeClosure {Φ : Set (Formula Act Agent)} : Φ ⊆ tlaeClosure Φ :=
  fun _ h ↦ (mem_tlaeClosure_iff Φ _).2 (.mem h)

theorem tlaeClosure_mono {Φ₁ Φ₂ : Set (Formula Act Agent)} (h : Φ₁ ⊆ Φ₂) :
    tlaeClosure Φ₁ ⊆ tlaeClosure Φ₂ := by
  intro φ hφ; rw [mem_tlaeClosure_iff] at hφ ⊢
  induction hφ with
  | mem hm => exact .mem (h hm)
  | subformula _ hsub ih => exact .subformula ih hsub
  | actWitness α δ => exact .actWitness α δ
  | expWitness α => exact .expWitness α
  | histBox_bot => exact .histBox_bot
  | histDia_histBox_bot => exact .histDia_histBox_bot
  | dia_neg_expWitness hm => exact .dia_neg_expWitness (h hm)
  | dia_conjList_translateAct hne hnd hall =>
    exact .dia_conjList_translateAct hne hnd fun p hp ↦ h (hall p hp)
  | pastBox_of_histBox _ ih => exact .pastBox_of_histBox ih
  | pastBox_histBox_of_histBox _ ih => exact .pastBox_histBox_of_histBox ih
  | pastDia_of_histBox_neg _ ih => exact .pastDia_of_histBox_neg ih
  | pastDia_histDia_of_histBox_neg _ ih => exact .pastDia_histDia_of_histBox_neg ih

theorem subformulas_mem_tlaeClosure {Φ : Set (Formula Act Agent)} {ψ φ : Formula Act Agent}
    (hψ : ψ ∈ tlaeClosure Φ) (hφ : φ ∈ ψ.subformulas) : φ ∈ tlaeClosure Φ :=
  (mem_tlaeClosure_iff Φ φ).2 (.subformula ((mem_tlaeClosure_iff Φ ψ).1 hψ) hφ)

theorem isClosureSet_tlaeClosure (Φ : Set (Formula Act Agent)) :
    IsClosureSet (tlaeClosure Φ) := by
  rw [isClosureSet_iff]
  refine ⟨fun ψ hψ φ hφ ↦ subformulas_mem_tlaeClosure hψ hφ,
    (mem_tlaeClosure_iff Φ _).2 .histBox_bot, (mem_tlaeClosure_iff Φ _).2 .histDia_histBox_bot,
    fun φ hφ ↦ ⟨(mem_tlaeClosure_iff Φ _).2 (.pastBox_of_histBox ((mem_tlaeClosure_iff Φ _).1 hφ)),
      (mem_tlaeClosure_iff Φ _).2 (.pastBox_histBox_of_histBox ((mem_tlaeClosure_iff Φ _).1 hφ))⟩,
    fun φ hφ ↦ ?_⟩
  have hhn : InTlaeClosure Φ (.histBox (.neg φ)) := by
    rcases hφ with h1 | ⟨ψ, hψ, heq⟩
    · rw [mem_tlaeClosure_iff, Formula.histDia_def] at h1
      exact .subformula h1 (Formula.mem_subformulas_neg _)
    · rw [mem_tlaeClosure_iff] at hψ
      cases ψ with
      | neg χ =>
        simp only [simNeg_neg] at heq; rw [heq, Formula.histDia_def] at hψ
        exact .subformula (.subformula hψ (Formula.mem_subformulas_neg _))
          (Formula.mem_subformulas_neg _)
      | histBox θ =>
        simp only [simNeg_def, Formula.histDia_def, Formula.neg.injEq, Formula.histBox.injEq] at heq
        rwa [← heq]
      | _ => simp [simNeg_def, Formula.histDia_def] at heq
  exact ⟨(mem_tlaeClosure_iff Φ _).2 (.pastDia_of_histBox_neg hhn),
    (mem_tlaeClosure_iff Φ _).2 (.pastDia_histDia_of_histBox_neg hhn)⟩

/-- Inductive generation of the smallest extension of $S$ closed under single negation ${\sim}$. -/
inductive InNegClosure (S : Set (Formula Act Agent)) : Formula Act Agent → Prop
  | base {φ} : φ ∈ S → InNegClosure S φ
  | simNeg {φ} : InNegClosure S φ → InNegClosure S (simNeg φ)

/-- The negation closure $\neg Cl(\Phi)$: smallest extension of $Cl(\Phi)$ closed under ${\sim}$. -/
def negClosure (Φ : Set (Formula Act Agent)) : Set (Formula Act Agent) :=
  {φ | InNegClosure (tlaeClosure Φ) φ}

theorem negClosure_def (Φ : Set (Formula Act Agent)) :
    negClosure Φ = {φ | InNegClosure (tlaeClosure Φ) φ} := by rfl
@[simp] theorem mem_negClosure_iff (Φ : Set (Formula Act Agent)) (φ : Formula Act Agent) :
    φ ∈ negClosure Φ ↔ InNegClosure (tlaeClosure Φ) φ := by simp [negClosure]

theorem tlaeClosure_subset_negClosure {Φ : Set (Formula Act Agent)} :
    tlaeClosure Φ ⊆ negClosure Φ := fun _ h ↦ (mem_negClosure_iff Φ _).2 (.base h)
theorem subset_negClosure {Φ : Set (Formula Act Agent)} : Φ ⊆ negClosure Φ :=
  fun _ h ↦ tlaeClosure_subset_negClosure (subset_tlaeClosure h)
theorem simNeg_mem_negClosure {Φ : Set (Formula Act Agent)} {φ : Formula Act Agent}
    (h : φ ∈ negClosure Φ) : simNeg φ ∈ negClosure Φ :=
  (mem_negClosure_iff Φ _).2 (.simNeg ((mem_negClosure_iff Φ φ).1 h))

theorem negClosure_mono {Φ₁ Φ₂ : Set (Formula Act Agent)} (h : Φ₁ ⊆ Φ₂) :
    negClosure Φ₁ ⊆ negClosure Φ₂ := by
  intro φ hφ; rw [mem_negClosure_iff] at hφ ⊢
  induction hφ with
  | base hb => exact .base (tlaeClosure_mono h hb)
  | simNeg _ ih => exact .simNeg ih

/-- Closing $Cl(\Phi)$ under ${\sim}$ stabilizes in one step:
$\neg Cl(\Phi) = Cl(\Phi) \cup ({\sim} '' Cl(\Phi))$. -/
theorem negClosure_eq_union_simNeg (Φ : Set (Formula Act Agent)) :
    negClosure Φ = tlaeClosure Φ ∪ (simNeg '' tlaeClosure Φ) := by
  ext φ; rw [mem_negClosure_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim .base fun ⟨ψ, hψ, heq⟩ ↦ heq ▸ .simNeg (.base hψ)⟩
  induction h with
  | base hb => exact Or.inl hb
  | simNeg _ ih =>
    rcases ih with hb | ⟨ψ, hψ, rfl⟩
    · exact Or.inr ⟨_, hb, rfl⟩
    · cases ψ with
      | neg χ =>
        simp only [simNeg_neg]
        exact Or.inr ⟨χ, subformulas_mem_tlaeClosure hψ (Formula.mem_subformulas_neg χ), rfl⟩
      | _ => simp only [simNeg_def]; exact Or.inl hψ

theorem subformulas_mem_negClosure {Φ : Set (Formula Act Agent)} {ψ φ : Formula Act Agent}
    (hψ : ψ ∈ negClosure Φ) (hφ : φ ∈ ψ.subformulas) : φ ∈ negClosure Φ := by
  rw [negClosure_eq_union_simNeg] at hψ ⊢
  rcases hψ with hb | ⟨χ, hχ, rfl⟩
  · exact Or.inl (subformulas_mem_tlaeClosure hb hφ)
  · cases χ with
    | neg θ =>
      simp only [simNeg_neg] at hφ
      exact Or.inl (subformulas_mem_tlaeClosure
        (subformulas_mem_tlaeClosure hχ (Formula.mem_subformulas_neg θ)) hφ)
    | _ =>
      simp only [simNeg_def, Formula.subformulas_neg, List.mem_cons] at hφ
      exact hφ.elim (fun h ↦ Or.inr ⟨_, hχ, by rw [h]; simp [simNeg_def]⟩)
        fun hm ↦ Or.inl (subformulas_mem_tlaeClosure hχ hm)

theorem mem_tlaeClosure_of_mem_negClosure_of_not_neg {Φ : Set (Formula Act Agent)}
    {φ : Formula Act Agent} (hφ : φ ∈ negClosure Φ) (hn : ∀ ψ, φ ≠ .neg ψ) :
    φ ∈ tlaeClosure Φ := by
  rw [negClosure_eq_union_simNeg] at hφ
  rcases hφ with hb | ⟨ψ, hψ, heq⟩
  · exact hb
  · cases ψ with
    | neg χ =>
      simp only [simNeg_neg] at heq; rw [← heq]
      exact subformulas_mem_tlaeClosure hψ (Formula.mem_subformulas_neg χ)
    | _ => simp only [simNeg_def] at heq; exact False.elim (hn _ heq.symm)

theorem actWitness_mem_negClosure (Φ : Set (Formula Act Agent)) (α : Agent) (δ : Act) :
    Formula.actWitness α δ ∈ negClosure Φ :=
  tlaeClosure_subset_negClosure ((mem_tlaeClosure_iff Φ _).2 (.actWitness α δ))
theorem expWitness_mem_negClosure (Φ : Set (Formula Act Agent)) (α : Agent) :
    Formula.expWitness α ∈ negClosure Φ :=
  tlaeClosure_subset_negClosure ((mem_tlaeClosure_iff Φ _).2 (.expWitness α))
theorem histBox_bot_mem_negClosure (Φ : Set (Formula Act Agent)) :
    Formula.histBox .bot ∈ negClosure Φ :=
  tlaeClosure_subset_negClosure ((mem_tlaeClosure_iff Φ _).2 .histBox_bot)
theorem histDia_histBox_bot_mem_negClosure (Φ : Set (Formula Act Agent)) :
    Formula.histDia (.histBox .bot) ∈ negClosure Φ :=
  tlaeClosure_subset_negClosure ((mem_tlaeClosure_iff Φ _).2 .histDia_histBox_bot)

theorem pastBox_mem_negClosure_of_histBox {Φ : Set (Formula Act Agent)} {φ : Formula Act Agent}
    (h : Formula.histBox φ ∈ negClosure Φ) :
    Formula.pastBox φ ∈ negClosure Φ ∧ Formula.pastBox (.histBox φ) ∈ negClosure Φ := by
  have ht := (mem_tlaeClosure_iff Φ _).1 (mem_tlaeClosure_of_mem_negClosure_of_not_neg h (by simp))
  exact ⟨tlaeClosure_subset_negClosure ((mem_tlaeClosure_iff Φ _).2 (.pastBox_of_histBox ht)),
    tlaeClosure_subset_negClosure ((mem_tlaeClosure_iff Φ _).2 (.pastBox_histBox_of_histBox ht))⟩

theorem pastDia_mem_negClosure_of_histDia {Φ : Set (Formula Act Agent)} {φ : Formula Act Agent}
    (h : Formula.histDia φ ∈ negClosure Φ) :
    Formula.pastDia φ ∈ negClosure Φ ∧ Formula.pastDia (.histDia φ) ∈ negClosure Φ := by
  rw [negClosure_eq_union_simNeg] at h
  have hd := ((isClosureSet_iff _).1 (isClosureSet_tlaeClosure Φ)).2.2.2.2 φ h
  exact ⟨tlaeClosure_subset_negClosure hd.1, tlaeClosure_subset_negClosure hd.2⟩

private theorem translateAct_injective :
    Function.Injective (fun p : Agent × ActionType Act ↦ translateAct p.1 p.2) := by
  rintro ⟨α₁, Δ₁⟩ ⟨α₂, Δ₂⟩ heq
  have hmain : ∀ {β₁ β₂ : Agent} {Γ₁ Γ₂ : ActionType Act},
      translateAct β₁ Γ₁ = translateAct β₂ Γ₂ → β₁ = β₂ ∧ Γ₁ = Γ₂ := by
    intro β₁ β₂ Γ₁; induction Γ₁ with
    | atom δ₁ =>
      rintro (_ | _ | _) h <;>
        simp only [translateAct_atom, translateAct_compl, translateAct_union, Formula.or_def,
          Formula.actWitness.injEq, reduceCtorEq] at h
      exact ⟨h.1, congrArg ActionType.atom h.2⟩
    | compl A₁ ih =>
      rintro (_ | _ | _) h <;>
        simp only [translateAct_atom, translateAct_compl, translateAct_union, Formula.or_def,
          Formula.neg.injEq, reduceCtorEq] at h
      exact ⟨(ih h).1, congrArg ActionType.compl (ih h).2⟩
    | union A₁ B₁ ihA ihB =>
      rintro (_ | _ | _) h <;>
        simp only [translateAct_atom, translateAct_compl, translateAct_union, Formula.or_def,
          Formula.imp.injEq, Formula.neg.injEq, reduceCtorEq] at h
      exact ⟨(ihA h.1).1, congrArg₂ ActionType.union (ihA h.1).2 (ihB h.2).2⟩
  obtain ⟨rfl, rfl⟩ := hmain heq; rfl

private def listsOfMaxLen {β : Type*} (s : List β) : ℕ → List (List β)
  | 0 => [[]]
  | n + 1 => [] :: (listsOfMaxLen s n).flatMap fun L ↦ s.map fun x ↦ x :: L

private theorem mem_listsOfMaxLen {β : Type*} {s : List β} :
    ∀ {n : ℕ} {l : List β}, l.length ≤ n → (∀ x ∈ l, x ∈ s) → l ∈ listsOfMaxLen s n
  | 0, l, hlen, _ => by cases l with | nil => simp [listsOfMaxLen] | cons _ _ => simp at hlen
  | n + 1, [], _, _ => by simp [listsOfMaxLen]
  | n + 1, x :: l, hlen, hall => by
    simp only [listsOfMaxLen, List.mem_cons, List.mem_flatMap, List.mem_map]
    exact Or.inr ⟨l, mem_listsOfMaxLen (Nat.le_of_succ_le_succ hlen)
      (fun y hy ↦ hall y (List.mem_cons_of_mem x hy)), x, hall x List.mem_cons_self, rfl⟩

/-- Finiteness of $Cl(\Phi)$ for finite $\Phi$ over finite action and agent types. -/
theorem tlaeClosure_finite [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) : (tlaeClosure Φ).Finite := by
  classical
  let fDia : Agent × ActionType Act → Formula Act Agent := fun p ↦ .dia (translateAct p.1 p.2)
  have hfDia : Function.Injective fDia := fun p q hpq ↦ by
    simp only [fDia, Formula.dia_def, Formula.neg.injEq, Formula.box.injEq] at hpq
    exact translateAct_injective hpq
  have hPfin : (fDia ⁻¹' Φ).Finite := hΦ.preimage hfDia.injOn
  let validLists := listsOfMaxLen hPfin.toFinset.toList hPfin.toFinset.card
  let seeds : Set (Formula Act Agent) :=
    Φ ∪ (⋃ α : Agent, Set.range (Formula.actWitness α))
      ∪ Set.range (Formula.expWitness (Act := Act))
      ∪ {Formula.histBox .bot, Formula.histDia (.histBox .bot)}
      ∪ Set.range (fun α : Agent ↦ Formula.dia (.neg (.expWitness α)))
      ∪ ((fun l : List (Agent × ActionType Act) ↦
          Formula.dia (.conjList (l.map fun p ↦ translateAct p.1 p.2))) '' {l | l ∈ validLists})
  have hseeds : seeds.Finite :=
    (((((hΦ.union (Set.finite_iUnion fun _ ↦ Set.finite_range _)).union
      (Set.finite_range _)).union ((Set.finite_singleton _).insert _)).union
      (Set.finite_range _)).union ((List.finite_toSet validLists).image _))
  let B : Set (Formula Act Agent) := ⋃ ψ ∈ seeds, {φ | φ ∈ ψ.subformulas}
  have hB : B.Finite := hseeds.biUnion fun ψ _ ↦ List.finite_toSet ψ.subformulas
  have hB_sub : ∀ {ψ φ}, ψ ∈ B → φ ∈ ψ.subformulas → φ ∈ B := fun hψ hφ ↦
    let ⟨_, hχ, hψχ⟩ := Set.mem_iUnion₂.1 hψ
    Set.mem_biUnion hχ (Formula.subformulas_trans hφ hψχ)
  let histSeeds : Formula Act Agent → List (Formula Act Agent)
    | .histBox (.neg θ) => [.pastBox (.neg θ), .pastBox (.histBox (.neg θ)),
        .pastDia θ, .pastDia (.histDia θ)]
    | .histBox θ => [.pastBox θ, .pastBox (.histBox θ)]
    | ψ => [ψ]
  let U : Set (Formula Act Agent) := ⋃ ψ ∈ B, ⋃ ξ ∈ {ξ | ξ ∈ histSeeds ψ}, {φ | φ ∈ ξ.subformulas}
  have hU : U.Finite := hB.biUnion fun ψ _ ↦
    (List.finite_toSet (histSeeds ψ)).biUnion fun ξ _ ↦ List.finite_toSet ξ.subformulas
  have hB_U : B ⊆ U := fun ψ hψ ↦ Set.mem_biUnion hψ (by
    cases ψ with
    | histBox ξ =>
      cases ξ with
      | neg θ => exact Set.mem_biUnion (by simp [histSeeds]) (Formula.mem_subformulas_pastBox _)
      | _ => exact Set.mem_biUnion (by simp [histSeeds]) (Formula.mem_subformulas_pastBox _)
    | _ => exact Set.mem_biUnion (by simp [histSeeds]) (Formula.self_mem_subformulas _))
  have hU_sub : ∀ {ψ φ}, ψ ∈ U → φ ∈ ψ.subformulas → φ ∈ U := fun hψ hφ ↦ by
    rcases Set.mem_iUnion₂.1 hψ with ⟨χ, hχ, h2⟩
    rcases Set.mem_iUnion₂.1 h2 with ⟨ξ, hξ, hψξ⟩
    exact Set.mem_biUnion hχ (Set.mem_biUnion hξ (Formula.subformulas_trans hφ hψξ))
  have hU_hist : ∀ {ζ}, Formula.histBox ζ ∈ U → Formula.histBox ζ ∈ B := by
    intro ζ hζ; rcases Set.mem_iUnion₂.1 hζ with ⟨χ, hχB, h2⟩
    rcases Set.mem_iUnion₂.1 h2 with ⟨ξ, hξ, hmem⟩
    change ξ ∈ histSeeds χ at hξ
    change Formula.histBox ζ ∈ ξ.subformulas at hmem
    cases χ with
    | histBox η =>
      cases η with
      | neg θ =>
        simp only [histSeeds, List.mem_cons, List.not_mem_nil, or_false] at hξ
        rcases hξ with rfl | rfl | rfl | rfl
        · simp only [Formula.subformulas_pastBox, List.mem_cons, reduceCtorEq, false_or] at hmem
          exact hB_sub hχB (List.mem_cons_of_mem _ hmem)
        · simp only [Formula.subformulas_pastBox, Formula.subformulas_histBox, List.mem_cons,
            reduceCtorEq, false_or] at hmem
          exact hmem.elim (fun h ↦ h ▸ hχB) fun hm ↦ hB_sub hχB (List.mem_cons_of_mem _ hm)
        · rw [Formula.pastDia_def] at hmem
          simp only [Formula.subformulas_neg, Formula.subformulas_pastBox, List.mem_cons,
            reduceCtorEq, false_or] at hmem
          exact hB_sub hχB (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
        · rw [Formula.pastDia_def, Formula.histDia_def] at hmem
          simp only [Formula.subformulas_neg, Formula.subformulas_pastBox,
            Formula.subformulas_histBox, List.mem_cons, reduceCtorEq, false_or] at hmem
          exact hmem.elim (fun h ↦ h ▸ hχB) fun hm ↦
            hB_sub hχB (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
      | _ =>
        simp only [histSeeds, List.mem_cons, List.not_mem_nil, or_false] at hξ
        rcases hξ with rfl | rfl
        · rw [Formula.subformulas_pastBox] at hmem
          simp only [List.mem_cons, reduceCtorEq, false_or] at hmem
          exact hB_sub hχB (Formula.subformulas_histBox _ ▸ List.mem_cons_of_mem _ hmem)
        · rw [Formula.subformulas_pastBox, Formula.subformulas_histBox] at hmem
          simp only [List.mem_cons, reduceCtorEq, false_or] at hmem
          exact hmem.elim (fun h ↦ h ▸ hχB) fun hm ↦
            hB_sub hχB (Formula.subformulas_histBox _ ▸ List.mem_cons_of_mem _ hm)
    | _ =>
      simp only [histSeeds, List.mem_singleton] at hξ
      subst hξ; exact hB_sub hχB hmem
  have seed_U : ∀ {ψ}, ψ ∈ seeds → ψ ∈ U := fun h ↦
    hB_U (Set.mem_biUnion h (Formula.self_mem_subformulas _))
  refine hU.subset fun φ hφ ↦ ?_
  rw [mem_tlaeClosure_iff] at hφ
  induction hφ with
  | mem hm => exact seed_U (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hm)))))
  | subformula _ hsub ih => exact hU_sub ih hsub
  | actWitness α δ =>
    exact seed_U (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨α, δ, rfl⟩))))))
  | expWitness α => exact seed_U (Or.inl (Or.inl (Or.inl (Or.inr ⟨α, rfl⟩))))
  | histBox_bot => exact seed_U (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
  | histDia_histBox_bot => exact seed_U (Or.inl (Or.inl (Or.inr (Or.inr rfl))))
  | dia_neg_expWitness _ => exact seed_U (Or.inl (Or.inr ⟨_, rfl⟩))
  | @dia_conjList_translateAct l _ hnd hall =>
    have hlen : l.length ≤ hPfin.toFinset.card := by
      rw [← List.toFinset_card_of_nodup (hnd.of_map Prod.fst)]
      exact Finset.card_le_card fun p hp ↦ hPfin.mem_toFinset.2 (hall p (List.mem_toFinset.1 hp))
    have hlmem : l ∈ validLists :=
      mem_listsOfMaxLen hlen fun p hp ↦ Finset.mem_toList.2 (hPfin.mem_toFinset.2 (hall p hp))
    exact seed_U (Or.inr ⟨l, hlmem, rfl⟩)
  | @pastBox_of_histBox ξ _ ih =>
    refine Set.mem_biUnion (hU_hist ih) ?_
    cases ξ <;> exact Set.mem_biUnion (by simp [histSeeds]) (Formula.self_mem_subformulas _)
  | @pastBox_histBox_of_histBox ξ _ ih =>
    refine Set.mem_biUnion (hU_hist ih) ?_
    cases ξ <;> exact Set.mem_biUnion (by simp [histSeeds]) (Formula.self_mem_subformulas _)
  | pastDia_of_histBox_neg _ ih =>
    exact Set.mem_biUnion (hU_hist ih)
      (Set.mem_biUnion (by simp [histSeeds]) (Formula.self_mem_subformulas _))
  | pastDia_histDia_of_histBox_neg _ ih =>
    exact Set.mem_biUnion (hU_hist ih)
      (Set.mem_biUnion (by simp [histSeeds]) (Formula.self_mem_subformulas _))

/-- Finiteness of $\neg Cl(\Phi)$ for finite $\Phi$ over finite action and agent types. -/
theorem negClosure_finite [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) : (negClosure Φ).Finite := by
  rw [negClosure_eq_union_simNeg]
  exact (tlaeClosure_finite hΦ).union ((tlaeClosure_finite hΦ).image simNeg)

end Closure

/-! ## Consistency, Atomic Sets, Canonical Conjunctions, and Partition of Unity -/

section AtomicSets

variable {Act : Type u} {Agent : Type v}

/-- A set of formulae $X$ is $\mathsf{TLAE}$-consistent iff $X \not\vdash \bot$. -/
def IsConsistentSet (X : Set (Formula Act Agent)) : Prop := ¬ Derivable X .bot

theorem isConsistentSet_def (X : Set (Formula Act Agent)) :
    IsConsistentSet X = ¬ Derivable X .bot := by rfl
@[simp] theorem isConsistentSet_iff (X : Set (Formula Act Agent)) :
    IsConsistentSet X ↔ ¬ Derivable X .bot := by simp [IsConsistentSet]

theorem isConsistentSet_singleton_iff (φ : Formula Act Agent) :
    IsConsistentSet ({φ} : Set (Formula Act Agent)) ↔ ¬ Provable (.imp φ .bot) := by
  rw [isConsistentSet_iff, derivable_singleton_iff]

theorem isConsistentSet_empty : IsConsistentSet (∅ : Set (Formula Act Agent)) := by
  rw [isConsistentSet_iff, derivable_empty_iff]; exact consistent_logic

/-- A set of formulae $X$ is maximally $\mathsf{TLAE}$-consistent iff it is consistent and every
strict single-formula extension derives $\bot$. -/
def IsMaxConsistentSet (X : Set (Formula Act Agent)) : Prop :=
  IsConsistentSet X ∧ ∀ φ, φ ∉ X → Derivable (insert φ X) .bot

theorem isMaxConsistentSet_def (X : Set (Formula Act Agent)) :
    IsMaxConsistentSet X = (IsConsistentSet X ∧ ∀ φ, φ ∉ X → Derivable (insert φ X) .bot) := by rfl
@[simp] theorem isMaxConsistentSet_iff (X : Set (Formula Act Agent)) :
    IsMaxConsistentSet X ↔ IsConsistentSet X ∧ ∀ φ, φ ∉ X → Derivable (insert φ X) .bot := by
  simp [IsMaxConsistentSet]

/-- A set $X$ is an atomic set over $\Phi$ iff $X \subseteq \neg Cl(\Phi)$ is consistent and
maximal among consistent subsets of $\neg Cl(\Phi)$. -/
def IsAtomicSet (Φ X : Set (Formula Act Agent)) : Prop :=
  X ⊆ negClosure Φ ∧ IsConsistentSet X ∧
    ∀ φ ∈ negClosure Φ, φ ∉ X → Derivable (insert φ X) .bot

theorem isAtomicSet_def (Φ X : Set (Formula Act Agent)) :
    IsAtomicSet Φ X = (X ⊆ negClosure Φ ∧ IsConsistentSet X ∧
      ∀ φ ∈ negClosure Φ, φ ∉ X → Derivable (insert φ X) .bot) := by rfl
@[simp] theorem isAtomicSet_iff (Φ X : Set (Formula Act Agent)) :
    IsAtomicSet Φ X ↔ X ⊆ negClosure Φ ∧ IsConsistentSet X ∧
      ∀ φ ∈ negClosure Φ, φ ∉ X → Derivable (insert φ X) .bot := by simp [IsAtomicSet]

/-- Type $At(\Phi)$ of atomic sets over $\Phi$. -/
abbrev AtomicSet (Φ : Set (Formula Act Agent)) : Type (max u v) :=
  {X : Set (Formula Act Agent) // IsAtomicSet Φ X}

private theorem derivable_or_bot {Γ : Set (Formula Act Agent)} {φ ψ : Formula Act Agent}
    (h1 : Derivable Γ (.imp φ .bot)) (h2 : Derivable Γ (.imp ψ .bot)) :
    Derivable Γ (.imp (.or φ ψ) .bot) :=
  Derivable.mp h2 (Derivable.mp h1 (.of_provable (provable_taut fun b hn hi ↦ by
    simp only [Formula.or_def, Formula.bot_def, hn, hi]
    cases b φ <;> cases b ψ <;> cases b (.var 0) <;> rfl)))

/-- Deductive closure of an atomic set within $\neg Cl(\Phi)$. -/
theorem atomicSet_mem_of_derivable {Φ : Set (Formula Act Agent)} (X : AtomicSet Φ) :
    ∀ φ ∈ negClosure Φ, Derivable X.1 φ → φ ∈ X.1 := by
  intro φ hφ hd; by_contra hnot
  have hX := (isAtomicSet_iff Φ X.1).1 X.2
  exact ((isConsistentSet_iff X.1).1 hX.2.1)
    (Derivable.mp hd (derivable_insert_iff.1 (hX.2.2 φ hφ hnot)))

/-- Every formula in $\neg Cl(\Phi)$ belongs to $X$ XOR its single negation ${\sim}\phi$ belongs
to $X$. -/
theorem atomicSet_mem_xor_simNeg {Φ : Set (Formula Act Agent)} (X : AtomicSet Φ) :
    ∀ φ ∈ negClosure Φ, (φ ∈ X.1 ∨ simNeg φ ∈ X.1) ∧ ¬ (φ ∈ X.1 ∧ simNeg φ ∈ X.1) := by
  intro φ hφ
  have hX := (isAtomicSet_iff Φ X.1).1 X.2
  have hcons := (isConsistentSet_iff X.1).1 hX.2.1
  refine ⟨?_, fun ⟨hm1, hm2⟩ ↦ hcons (Derivable.mp
    (Derivable.mp (.mem hm2) (Derivable.mp (.mem hm1)
      (.of_provable ((provable_and_imp_iff φ (simNeg φ) _).1 (provable_id _)))))
    (.of_provable (provable_and_simNeg_imp_bot φ)))⟩
  by_contra hneither; push Not at hneither
  exact hcons (Derivable.mp (.of_provable (provable_or_simNeg φ))
    (derivable_or_bot (derivable_insert_iff.1 (hX.2.2 φ hφ hneither.1))
      (derivable_insert_iff.1 (hX.2.2 (simNeg φ) (simNeg_mem_negClosure hφ) hneither.2))))

/-- Disjunction property for atomic sets over $\Phi$. -/
theorem atomicSet_or_mem_iff {Φ : Set (Formula Act Agent)} (X : AtomicSet Φ) :
    ∀ {φ ψ : Formula Act Agent},
      Formula.or φ ψ ∈ negClosure Φ → (Formula.or φ ψ ∈ X.1 ↔ φ ∈ X.1 ∨ ψ ∈ X.1) := by
  intro φ ψ hor
  have hX := (isAtomicSet_iff Φ X.1).1 X.2
  have hφ : φ ∈ negClosure Φ := subformulas_mem_negClosure hor (by
    rw [Formula.or_def]
    exact Formula.subformulas_trans (Formula.mem_subformulas_neg φ)
      (Formula.mem_subformulas_imp_left _ _))
  have hψ : ψ ∈ negClosure Φ := subformulas_mem_negClosure hor (by
    rw [Formula.or_def]; exact Formula.mem_subformulas_imp_right _ _)
  refine ⟨fun hm ↦ ?_, fun h ↦ h.elim
    (fun hmφ ↦ atomicSet_mem_of_derivable X _ hor
      (Derivable.mp (.mem hmφ) (.of_provable (provable_or_inl φ ψ))))
    fun hmψ ↦ atomicSet_mem_of_derivable X _ hor
      (Derivable.mp (.mem hmψ) (.of_provable (provable_or_inr φ ψ)))⟩
  by_contra hneither; push Not at hneither
  exact ((isConsistentSet_iff X.1).1 hX.2.1) (Derivable.mp (.mem hm)
    (derivable_or_bot (derivable_insert_iff.1 (hX.2.2 φ hφ hneither.1))
      (derivable_insert_iff.1 (hX.2.2 ψ hψ hneither.2))))

theorem atomicSet_neg_mem_iff {Φ : Set (Formula Act Agent)} (X : AtomicSet Φ)
    {φ : Formula Act Agent} (hneg : Formula.neg φ ∈ negClosure Φ) :
    Formula.neg φ ∈ X.1 ↔ φ ∉ X.1 := by
  have hxor := atomicSet_mem_xor_simNeg X (.neg φ) hneg
  simp only [simNeg_neg] at hxor
  exact ⟨fun hn hφ ↦ hxor.2 ⟨hn, hφ⟩, fun hnφ ↦ hxor.1.resolve_right hnφ⟩

theorem atomicSet_imp_mem_iff {Φ : Set (Formula Act Agent)} (X : AtomicSet Φ)
    {φ ψ : Formula Act Agent} (himp : Formula.imp φ ψ ∈ negClosure Φ) :
    Formula.imp φ ψ ∈ X.1 ↔ (φ ∈ X.1 → ψ ∈ X.1) := by
  have hX := (isAtomicSet_iff Φ X.1).1 X.2
  have hφ := subformulas_mem_negClosure himp (Formula.mem_subformulas_imp_left _ _)
  have hψ := subformulas_mem_negClosure himp (Formula.mem_subformulas_imp_right _ _)
  refine ⟨fun hm hmφ ↦ atomicSet_mem_of_derivable X ψ hψ (Derivable.mp (.mem hmφ) (.mem hm)),
    fun hf ↦ ?_⟩
  by_cases hmφ : φ ∈ X.1
  · exact atomicSet_mem_of_derivable X _ himp
      (Derivable.mp (.mem (hf hmφ)) (.of_provable (provable_imp_const ψ φ)))
  · exact atomicSet_mem_of_derivable X _ himp (Derivable.mp
      (derivable_insert_iff.1 (hX.2.2 φ hφ hmφ)) (.of_provable (provable_taut fun b hn hi ↦ by
        simp only [Formula.bot_def, hn, hi]; cases b φ <;> cases b ψ <;> cases b (.var 0) <;> rfl)))

/-- Historical-past diamond unfolding property for atomic sets over $\Phi$. -/
theorem atomicSet_histDia_mem_iff {Φ : Set (Formula Act Agent)} (X : AtomicSet Φ) :
    ∀ {φ : Formula Act Agent}, Formula.histDia φ ∈ negClosure Φ →
      (Formula.histDia φ ∈ X.1 ↔ Formula.pastDia φ ∈ X.1 ∨ Formula.pastDia (.histDia φ) ∈ X.1) := by
  intro φ hh
  have hX := (isAtomicSet_iff Φ X.1).1 X.2
  obtain ⟨hd1, hd2⟩ := pastDia_mem_negClosure_of_histDia hh
  refine ⟨fun hm ↦ ?_, fun h ↦ h.elim
    (fun hm1 ↦ atomicSet_mem_of_derivable X _ hh (Derivable.mp
      (Derivable.mp (.mem hm1) (.of_provable (provable_or_inr _ _)))
      (.of_provable (provable_iff_mpr (provable_histDia_iff φ)))))
    fun hm2 ↦ atomicSet_mem_of_derivable X _ hh (Derivable.mp
      (Derivable.mp (.mem hm2) (.of_provable (provable_or_inl _ _)))
      (.of_provable (provable_iff_mpr (provable_histDia_iff φ))))⟩
  by_contra hneither; push Not at hneither
  have hor := Derivable.mp (.mem hm) (.of_provable (provable_iff_mp (provable_histDia_iff φ)))
  exact ((isConsistentSet_iff X.1).1 hX.2.1) (Derivable.mp hor
    (derivable_or_bot (derivable_insert_iff.1 (hX.2.2 _ hd2 hneither.2))
      (derivable_insert_iff.1 (hX.2.2 _ hd1 hneither.1))))

theorem atomicSet_histBox_mem_iff {Φ : Set (Formula Act Agent)} (X : AtomicSet Φ)
    {φ : Formula Act Agent} (hh : Formula.histBox φ ∈ negClosure Φ) :
    Formula.histBox φ ∈ X.1 ↔ Formula.pastBox φ ∈ X.1 ∧ Formula.pastBox (.histBox φ) ∈ X.1 := by
  obtain ⟨hb1, hb2⟩ := pastBox_mem_negClosure_of_histBox hh
  refine ⟨fun hm ↦ ?_, fun ⟨hm1, hm2⟩ ↦ ?_⟩
  · have hand := Derivable.mp (.mem hm) (.of_provable (provable_iff_mp (.ax (.a9 φ))))
    exact ⟨atomicSet_mem_of_derivable X _ hb1
        (Derivable.mp hand (.of_provable (provable_and_left _ _))),
      atomicSet_mem_of_derivable X _ hb2
        (Derivable.mp hand (.of_provable (provable_and_right _ _)))⟩
  · have hand := Derivable.mp (.mem hm2) (Derivable.mp (.mem hm1)
      (.of_provable ((provable_and_imp_iff (.pastBox φ) (.pastBox (.histBox φ)) _).1
        (provable_id _))))
    exact atomicSet_mem_of_derivable X _ hh
      (Derivable.mp hand (.of_provable (provable_iff_mpr (.ax (.a9 φ)))))

private noncomputable def extendConsistentList :
    List (Formula Act Agent) → Set (Formula Act Agent) → Set (Formula Act Agent)
  | [], S => S
  | φ :: l, S =>
      have := Classical.propDecidable (IsConsistentSet (insert φ S))
      extendConsistentList l (if IsConsistentSet (insert φ S) then insert φ S else S)

private theorem subset_extendConsistentList (l : List (Formula Act Agent))
    (S : Set (Formula Act Agent)) : S ⊆ extendConsistentList l S := by
  induction l generalizing S with
  | nil => exact Set.Subset.refl S
  | cons φ l ih =>
    simp only [extendConsistentList]; split_ifs
    · exact Set.Subset.trans (Set.subset_insert φ S) (ih _)
    · exact ih S

private theorem extendConsistentList_props {U : Set (Formula Act Agent)}
    (l : List (Formula Act Agent)) (hl : ∀ φ ∈ l, φ ∈ U)
    {S : Set (Formula Act Agent)} (hS : S ⊆ U) (hcS : IsConsistentSet S) :
    extendConsistentList l S ⊆ U ∧ IsConsistentSet (extendConsistentList l S) ∧
      ∀ ψ ∈ l, ψ ∉ extendConsistentList l S →
        Derivable (insert ψ (extendConsistentList l S)) .bot := by
  induction l generalizing S with
  | nil => exact ⟨hS, hcS, by simp⟩
  | cons φ l ih =>
    simp only [extendConsistentList]
    have hl' : ∀ ψ ∈ l, ψ ∈ U := fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem φ hψ)
    split_ifs with hc
    · obtain ⟨h1, h2, h3⟩ := ih hl' (Set.insert_subset (hl φ List.mem_cons_self) hS) hc
      refine ⟨h1, h2, fun ψ hψ hnot ↦
        (List.mem_cons.1 hψ).elim (fun h ↦ ?_) (fun hm ↦ h3 ψ hm hnot)⟩
      subst h
      exact False.elim (hnot (subset_extendConsistentList l (insert ψ S) (Set.mem_insert ψ S)))
    · obtain ⟨h1, h2, h3⟩ := ih hl' hS hcS
      refine ⟨h1, h2, fun ψ hψ hnot ↦
        (List.mem_cons.1 hψ).elim (fun h ↦ ?_) (fun hm ↦ h3 ψ hm hnot)⟩
      subst h; rw [isConsistentSet_iff, not_not] at hc
      exact Derivable.mono (Set.insert_subset_insert (subset_extendConsistentList l S)) hc

/-- Finite Lindenbaum extension: every consistent subset $S_0 \subseteq \neg Cl(\Phi)$ extends to
an atomic set over $\Phi$. -/
theorem exists_atomicSet_superset [Finite Act] [Finite Agent]
    {Φ S₀ : Set (Formula Act Agent)} (hΦ : Φ.Finite)
    (hsub : S₀ ⊆ negClosure Φ) (hcons : IsConsistentSet S₀) :
    ∃ X : AtomicSet Φ, S₀ ⊆ X.1 := by
  classical
  let hN := negClosure_finite hΦ
  let l := hN.toFinset.toList
  obtain ⟨h1, h2, h3⟩ := extendConsistentList_props l
    (fun φ hφ ↦ hN.mem_toFinset.1 (Finset.mem_toList.1 hφ)) hsub hcons
  exact ⟨⟨extendConsistentList l S₀, (isAtomicSet_iff Φ _).2
    ⟨h1, h2, fun φ hφ ↦ h3 φ (Finset.mem_toList.2 (hN.mem_toFinset.2 hφ))⟩⟩,
    subset_extendConsistentList l S₀⟩

/-- Every consistent formula in $\neg Cl(\Phi)$ belongs to at least one atomic set over
$\Phi$. -/
theorem exists_atomicSet_of_consistent [Finite Act] [Finite Agent]
    {Φ : Set (Formula Act Agent)} {φ : Formula Act Agent} (hΦ : Φ.Finite)
    (hφ : φ ∈ negClosure Φ) (hcons : IsConsistentSet {φ}) :
    ∃ X : AtomicSet Φ, φ ∈ X.1 := by
  obtain ⟨X, hsub⟩ := exists_atomicSet_superset hΦ (Set.singleton_subset_iff.2 hφ) hcons
  exact ⟨X, hsub (Set.mem_singleton φ)⟩

/-- Finiteness of the set of atomic sets $At(\Phi)$ for finite $\Phi$. -/
theorem atomicSet_finite [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) : Finite (AtomicSet Φ) := by
  classical
  let hN := negClosure_finite hΦ
  let toPow : AtomicSet Φ → {s : Finset (Formula Act Agent) // s ∈ hN.toFinset.powerset} :=
    fun X ↦ ⟨(hN.subset ((isAtomicSet_iff Φ X.1).1 X.2).1).toFinset,
      Finset.mem_powerset.2 fun φ hφ ↦ by
        rw [Set.Finite.mem_toFinset] at hφ ⊢; exact ((isAtomicSet_iff Φ X.1).1 X.2).1 hφ⟩
  refine Finite.of_injective toPow fun X Y hXY ↦ Subtype.ext (Set.ext fun φ ↦ ?_)
  have hs := Finset.ext_iff.1 (Subtype.ext_iff.1 hXY) φ
  dsimp only [toPow] at hs; simpa only [Set.Finite.mem_toFinset] using hs

/-- Canonical finite conjunction $\widehat{X}$ of all formulae in $X \in At(\Phi)$. -/
noncomputable def atomicConj [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (X : AtomicSet Φ) : Formula Act Agent :=
  Formula.conjList ((negClosure_finite hΦ).subset ((isAtomicSet_iff Φ X.1).1 X.2).1).toFinset.toList

theorem atomicConj_def [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (X : AtomicSet Φ) :
    atomicConj hΦ X = Formula.conjList
      ((negClosure_finite hΦ).subset ((isAtomicSet_iff Φ X.1).1 X.2).1).toFinset.toList := by rfl

theorem provable_atomicConj_imp_mem [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (X : AtomicSet Φ) {φ : Formula Act Agent} (hφ : φ ∈ X.1) :
    Provable (.imp (atomicConj hΦ X) φ) := by
  rw [atomicConj_def]
  exact provable_conjList_imp_mem (Finset.mem_toList.2
    (((negClosure_finite hΦ).subset ((isAtomicSet_iff Φ X.1).1 X.2).1).mem_toFinset.2 hφ))

theorem provable_imp_atomicConj_iff [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (X : AtomicSet Φ) (χ : Formula Act Agent) :
    Provable (.imp χ (atomicConj hΦ X)) ↔ ∀ φ ∈ X.1, Provable (.imp χ φ) := by
  let hX := (negClosure_finite hΦ).subset ((isAtomicSet_iff Φ X.1).1 X.2).1
  rw [atomicConj_def, provable_imp_conjList_iff]
  exact ⟨fun h φ hφ ↦ h φ (Finset.mem_toList.2 (hX.mem_toFinset.2 hφ)),
    fun h φ hφ ↦ h φ (hX.mem_toFinset.1 (Finset.mem_toList.1 hφ))⟩

theorem derivable_iff_provable_atomicConj_imp [Finite Act] [Finite Agent]
    {Φ : Set (Formula Act Agent)} (hΦ : Φ.Finite) (X : AtomicSet Φ) (ψ : Formula Act Agent) :
    Derivable X.1 ψ ↔ Provable (.imp (atomicConj hΦ X) ψ) := by
  let hX := (negClosure_finite hΦ).subset ((isAtomicSet_iff Φ X.1).1 X.2).1
  rw [derivable_iff]
  refine ⟨fun ⟨l, hl, hp⟩ ↦ provable_imp_trans
      ((provable_imp_conjList_iff _ _).2 fun φ hφ ↦ provable_atomicConj_imp_mem hΦ X (hl φ hφ)) hp,
    fun hp ↦ ⟨hX.toFinset.toList, fun φ hφ ↦ hX.mem_toFinset.1 (Finset.mem_toList.1 hφ), hp⟩⟩

theorem consistent_atomicConj [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (X : AtomicSet Φ) : ¬ Provable (.imp (atomicConj hΦ X) .bot) := by
  rw [← derivable_iff_provable_atomicConj_imp, ← isConsistentSet_iff]
  exact ((isAtomicSet_iff Φ X.1).1 X.2).2.1

theorem atomicSet_eq_iff_consistent_and [Finite Act] [Finite Agent]
    {Φ : Set (Formula Act Agent)} (hΦ : Φ.Finite) (Y Z : AtomicSet Φ) :
    IsConsistentSet ({Formula.and (atomicConj hΦ Y) (atomicConj hΦ Z)} :
      Set (Formula Act Agent)) ↔ Y = Z := by
  rw [isConsistentSet_singleton_iff]
  refine ⟨fun hcons ↦ ?_, fun hYZ ↦ ?_⟩
  · by_contra hne
    have hincons : ∀ {A B : AtomicSet Φ}, ¬ A.1 ⊆ B.1 →
        Provable (.imp (.and (atomicConj hΦ A) (atomicConj hΦ B)) .bot) := fun {A B} hnsub ↦ by
      obtain ⟨φ, hφA, hφB⟩ := Set.not_subset.1 hnsub
      have hsimB := (atomicSet_mem_xor_simNeg B φ
        (((isAtomicSet_iff Φ A.1).1 A.2).1 hφA)).1.resolve_left hφB
      exact provable_imp_trans (provable_and_intro
          (provable_imp_trans (provable_and_left _ _) (provable_atomicConj_imp_mem hΦ A hφA))
          (provable_imp_trans (provable_and_right _ _) (provable_atomicConj_imp_mem hΦ B hsimB)))
        (provable_and_simNeg_imp_bot φ)
    by_cases hYZ : Y.1 ⊆ Z.1
    · have hZY : ¬ Z.1 ⊆ Y.1 := fun hZY ↦ hne (Subtype.ext (Set.Subset.antisymm hYZ hZY))
      exact hcons (provable_imp_trans
        (provable_and_intro (provable_and_right _ _) (provable_and_left _ _)) (hincons hZY))
    · exact hcons (hincons hYZ)
  · subst hYZ; intro hbot
    exact consistent_atomicConj hΦ Y
      (provable_imp_trans (provable_and_intro (provable_id _) (provable_id _)) hbot)

/-- Canonical duplicate-free list enumerating all atomic sets in $At(\Phi)$. -/
noncomputable def allAtomicSets [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) : List (AtomicSet Φ) :=
  (@Fintype.ofFinite _ (atomicSet_finite hΦ)).elems.toList

theorem mem_allAtomicSets [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (X : AtomicSet Φ) : X ∈ allAtomicSets hΦ :=
  Finset.mem_toList.2 ((@Fintype.ofFinite _ (atomicSet_finite hΦ)).complete X)

theorem nodup_allAtomicSets [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) : (allAtomicSets hΦ).Nodup :=
  (@Fintype.ofFinite _ (atomicSet_finite hΦ)).elems.nodup_toList

/-- Syntactic partition of unity: $\bigvee_{X \in At(\Phi)} \widehat{X}$ is provable. -/
theorem provable_disjList_atomicConj [Finite Act] [Finite Agent]
    {Φ : Set (Formula Act Agent)} (hΦ : Φ.Finite) {l : List (AtomicSet Φ)}
    (hl : ∀ X : AtomicSet Φ, X ∈ l) : Provable (.disjList (l.map (atomicConj hΦ))) := by
  classical
  let hN := negClosure_finite hΦ
  let goal := Formula.disjList (l.map (atomicConj hΦ))
  have haux : ∀ (u acc : List (Formula Act Agent)),
      (∀ θ ∈ u, θ ∈ negClosure Φ) → (∀ θ ∈ acc, θ ∈ negClosure Φ) →
      (∀ ψ ∈ negClosure Φ, ψ ∈ u ∨ ψ ∈ acc ∨ simNeg ψ ∈ acc) →
      Provable (.imp (.conjList acc) goal) := by
    intro u; induction u with
    | nil =>
      intro acc _ hacc hcov
      by_cases hcons : IsConsistentSet {θ | θ ∈ acc}
      · obtain ⟨X, hsubX⟩ := exists_atomicSet_superset hΦ (fun θ hθ ↦ hacc θ hθ) hcons
        have hXacc : ∀ ψ ∈ X.1, ψ ∈ acc := fun ψ hψX ↦ by
          have hψN := ((isAtomicSet_iff Φ X.1).1 X.2).1 hψX
          rcases hcov ψ hψN with hnil | h1 | h2
          · simp at hnil
          · exact h1
          · exact False.elim ((atomicSet_mem_xor_simNeg X ψ hψN).2 ⟨hψX, hsubX h2⟩)
        exact provable_imp_trans
          ((provable_imp_atomicConj_iff hΦ X _).2 fun ψ hψ ↦ provable_conjList_imp_mem (hXacc ψ hψ))
          (provable_mem_imp_disjList (List.mem_map_of_mem (f := atomicConj hΦ) (hl X)))
      · rw [isConsistentSet_iff, not_not, derivable_iff] at hcons
        rcases hcons with ⟨l', hl', hp'⟩
        exact provable_imp_trans (provable_conjList_subset hl')
          (provable_imp_trans hp' (provable_bot_imp goal))
    | cons φ u ih =>
      intro acc hu hacc hcov
      have hφN := hu φ List.mem_cons_self
      have hu' : ∀ θ ∈ u, θ ∈ negClosure Φ := fun θ hθ ↦ hu θ (List.mem_cons_of_mem φ hθ)
      have hb1 := ih (φ :: acc) hu'
        (fun θ hθ ↦ (List.mem_cons.1 hθ).elim (fun h ↦ h ▸ hφN) (hacc θ))
        fun ψ hψ ↦ (hcov ψ hψ).elim
          (fun hm ↦ (List.mem_cons.1 hm).elim
            (fun h ↦ Or.inr (Or.inl (h ▸ List.mem_cons_self))) Or.inl)
          fun hr ↦ hr.elim (fun h1 ↦ Or.inr (Or.inl (List.mem_cons_of_mem φ h1)))
            fun h2 ↦ Or.inr (Or.inr (List.mem_cons_of_mem φ h2))
      have hb2 := ih (simNeg φ :: acc) hu'
        (fun θ hθ ↦ (List.mem_cons.1 hθ).elim
          (fun h ↦ h ▸ simNeg_mem_negClosure hφN) (hacc θ))
        fun ψ hψ ↦ (hcov ψ hψ).elim
          (fun hm ↦ (List.mem_cons.1 hm).elim
            (fun h ↦ Or.inr (Or.inr (h ▸ List.mem_cons_self))) Or.inl)
          fun hr ↦ hr.elim (fun h1 ↦ Or.inr (Or.inl (List.mem_cons_of_mem _ h1)))
            fun h2 ↦ Or.inr (Or.inr (List.mem_cons_of_mem _ h2))
      rw [Formula.conjList_cons, provable_and_imp_iff] at hb1 hb2
      exact .mp (provable_or_simNeg φ) (provable_or_elim hb1 hb2)
  have htop := haux hN.toFinset.toList []
    (fun θ hθ ↦ hN.mem_toFinset.1 (Finset.mem_toList.1 hθ)) (by simp)
    (fun ψ hψ ↦ Or.inl (Finset.mem_toList.2 (hN.mem_toFinset.2 hψ)))
  rw [Formula.conjList_nil] at htop; exact .mp provable_top htop

/-- Every formula $\psi \in \neg Cl(\Phi)$ is provably equivalent to the disjunction of
$\widehat{X}$ over all $X \in At(\Phi)$ containing $\psi$. -/
theorem provable_iff_disjList_atomicConj [Finite Act] [Finite Agent]
    {Φ : Set (Formula Act Agent)} (hΦ : Φ.Finite) {ψ : Formula Act Agent}
    (hψ : ψ ∈ negClosure Φ) {l : List (AtomicSet Φ)} (hl : ∀ X : AtomicSet Φ, X ∈ l) :
    Provable (.iff ψ (.disjList
      ((l.filter fun X ↦ @decide (ψ ∈ X.1) (Classical.propDecidable _)).map
        (atomicConj hΦ)))) := by
  let p : AtomicSet Φ → Bool := fun X ↦ @decide (ψ ∈ X.1) (Classical.propDecidable _)
  let rhs := Formula.disjList ((l.filter p).map (atomicConj hΦ))
  refine provable_iff_intro ?_ ?_
  · refine .mp (provable_disjList_atomicConj hΦ hl)
      ((provable_disjList_imp_iff _ _).2 fun θ hθ ↦ ?_)
    rcases List.mem_map.1 hθ with ⟨X, hXl, rfl⟩
    by_cases hψX : ψ ∈ X.1
    · have hfilt : X ∈ l.filter p :=
        List.mem_filter.2 ⟨hXl, @decide_eq_true (ψ ∈ X.1) (Classical.propDecidable _) hψX⟩
      exact provable_imp_trans
        (provable_mem_imp_disjList (List.mem_map_of_mem (f := atomicConj hΦ) hfilt))
        (provable_imp_const rhs ψ)
    · have hsimX := (atomicSet_mem_xor_simNeg X ψ hψ).1.resolve_left hψX
      exact (provable_and_imp_iff _ _ _).1 (provable_imp_trans
        (provable_and_intro (provable_and_right _ _)
          (provable_imp_trans (provable_and_left _ _) (provable_atomicConj_imp_mem hΦ X hsimX)))
        (provable_imp_trans (provable_and_simNeg_imp_bot ψ) (provable_bot_imp rhs)))
  · rw [provable_disjList_imp_iff]
    intro θ hθ; rcases List.mem_map.1 hθ with ⟨X, hXf, rfl⟩
    exact provable_atomicConj_imp_mem hΦ X
      (@of_decide_eq_true (ψ ∈ X.1) (Classical.propDecidable _) (List.mem_filter.1 hXf).2)

end AtomicSets

/-! ## Non-Recursive Literal Closure Counterexample -/

section LiteralClosureCounterexample

variable {Act : Type u} {Agent : Type v}

/-- Literal non-recursive formulation of the six $\mathsf{TLAE}$-closure conditions on $\Phi$. -/
inductive InLiteralTlaeClosure (Φ : Set (Formula Act Agent)) : Formula Act Agent → Prop
  | mem_or_subformula {φ} : (φ ∈ Φ ∨ ∃ ψ ∈ Φ, φ ∈ ψ.subformulas) → InLiteralTlaeClosure Φ φ
  | pastDia_histDia {φ} : .histDia φ ∈ Φ → InLiteralTlaeClosure Φ (.pastDia (.histDia φ))
  | pastDia_inner {φ} : .histDia φ ∈ Φ → InLiteralTlaeClosure Φ (.pastDia φ)
  | actWitness (α : Agent) (δ : Act) : InLiteralTlaeClosure Φ (.actWitness α δ)
  | expWitness (α : Agent) : InLiteralTlaeClosure Φ (.expWitness α)
  | dia_conjList {l : List (Agent × ActionType Act)} :
      l ≠ [] → (l.map Prod.fst).Nodup → (∀ p ∈ l, .dia (translateAct p.1 p.2) ∈ Φ) →
      InLiteralTlaeClosure Φ (.dia (.conjList (l.map fun p ↦ translateAct p.1 p.2)))
  | dia_neg_expWitness {α : Agent} :
      .dia (.expWitness α) ∈ Φ → InLiteralTlaeClosure Φ (.dia (.neg (.expWitness α)))
  | histBox_bot : InLiteralTlaeClosure Φ (.histBox .bot)
  | histDia_histBox_bot : InLiteralTlaeClosure Φ (.histDia (.histBox .bot))

/-- The literal non-recursive $\mathsf{TLAE}$-closure generated by the six conditions over
$\Phi$. -/
def literalTlaeClosure (Φ : Set (Formula Act Agent)) : Set (Formula Act Agent) :=
  {φ | InLiteralTlaeClosure Φ φ}

theorem literalTlaeClosure_def (Φ : Set (Formula Act Agent)) :
    literalTlaeClosure Φ = {φ | InLiteralTlaeClosure Φ φ} := by rfl
@[simp] theorem mem_literalTlaeClosure_iff (Φ : Set (Formula Act Agent)) (φ : Formula Act Agent) :
    φ ∈ literalTlaeClosure Φ ↔ InLiteralTlaeClosure Φ φ := by simp [literalTlaeClosure]

/-- Smallest extension of `literalTlaeClosure` closed under single negation ${\sim}$. -/
def literalNegClosure (Φ : Set (Formula Act Agent)) : Set (Formula Act Agent) :=
  {φ | InNegClosure (literalTlaeClosure Φ) φ}

theorem literalNegClosure_def (Φ : Set (Formula Act Agent)) :
    literalNegClosure Φ = {φ | InNegClosure (literalTlaeClosure Φ) φ} := by rfl
@[simp] theorem mem_literalNegClosure_iff (Φ : Set (Formula Act Agent)) (φ : Formula Act Agent) :
    φ ∈ literalNegClosure Φ ↔ InNegClosure (literalTlaeClosure Φ) φ := by simp [literalNegClosure]

private def hasPastBox : Formula Act Agent → Bool
  | .pastBox _ => true
  | .neg φ | .box φ | .actBox φ | .histBox φ => hasPastBox φ
  | .imp φ ψ => hasPastBox φ || hasPastBox ψ
  | _ => false

private theorem hasPastBox_simNeg (φ : Formula Act Agent) :
    hasPastBox (simNeg φ) = hasPastBox φ := by cases φ <;> simp [simNeg, hasPastBox]

private theorem hasPastBox_eq_false_of_mem_literalNegClosure_empty
    {φ : Formula Unit Unit} (h : φ ∈ literalNegClosure (∅ : Set (Formula Unit Unit))) :
    hasPastBox φ = false := by
  rw [mem_literalNegClosure_iff] at h
  induction h with
  | base hb =>
    rw [mem_literalTlaeClosure_iff] at hb
    cases hb with
    | mem_or_subformula hm => simp at hm
    | pastDia_histDia hm | pastDia_inner hm | dia_neg_expWitness hm => simp at hm
    | actWitness _ _ | expWitness _ => rfl
    | @dia_conjList l hne _ hall => exact False.elim (hall (l.head hne) (List.head_mem hne))
    | histBox_bot => simp [Formula.bot_def, hasPastBox]
    | histDia_histBox_bot => simp [Formula.histDia_def, Formula.bot_def, hasPastBox]
  | simNeg _ ih => rwa [hasPastBox_simNeg]

/-- On $\Phi = \emptyset$, $\mathsf{P}\mathsf{H}\bot$ belongs to the literal negation closure
while neither $\blacklozenge\mathsf{H}\bot$ nor $\blacklozenge\mathsf{P}\mathsf{H}\bot$ belongs
to `literalNegClosure ∅`. -/
theorem histDia_histBox_bot_mem_and_pastDia_not_mem_literalNegClosure_empty :
    Formula.histDia (.histBox .bot) ∈ literalNegClosure (∅ : Set (Formula Unit Unit)) ∧
      Formula.pastDia (.histBox .bot) ∉ literalNegClosure (∅ : Set (Formula Unit Unit)) ∧
      Formula.pastDia (.histDia (.histBox .bot)) ∉
        literalNegClosure (∅ : Set (Formula Unit Unit)) := by
  refine ⟨(mem_literalNegClosure_iff _ _).2 (.base
      ((mem_literalTlaeClosure_iff _ _).2 .histDia_histBox_bot)), fun hm ↦ ?_, fun hm ↦ ?_⟩
  · have hf := hasPastBox_eq_false_of_mem_literalNegClosure_empty hm
    rw [Formula.pastDia_def] at hf; simp [hasPastBox] at hf
  · have hf := hasPastBox_eq_false_of_mem_literalNegClosure_empty hm
    rw [Formula.pastDia_def] at hf; simp [hasPastBox] at hf

/-- There exists a maximal $\mathsf{TLAE}$-consistent subset $X \subseteq
\mathrm{literalNegClosure}(\emptyset)$ containing $\mathsf{P}\mathsf{H}\bot$ while containing
neither $\blacklozenge\mathsf{H}\bot$ nor $\blacklozenge\mathsf{P}\mathsf{H}\bot$. -/
theorem exists_literalAtomicSet_refuting_histDia_unfolding :
    ∃ X : Set (Formula Unit Unit),
      X ⊆ literalNegClosure ∅ ∧ IsConsistentSet X ∧
      (∀ φ ∈ literalNegClosure (∅ : Set (Formula Unit Unit)), φ ∉ X → Derivable (insert φ X) .bot) ∧
      Formula.histDia (.histBox .bot) ∈ X ∧
      Formula.pastDia (.histBox .bot) ∉ X ∧
      Formula.pastDia (.histDia (.histBox .bot)) ∉ X := by
  have hlit := histDia_histBox_bot_mem_and_pastDia_not_mem_literalNegClosure_empty
  refine ⟨{φ ∈ literalNegClosure ∅ | (natChainModel Unit Unit).Satisfies 1 φ}, fun _ h ↦ h.1,
    ?_, ?_, ⟨hlit.1, ?_⟩, fun h ↦ hlit.2.1 h.1, fun h ↦ hlit.2.2 h.1⟩
  · rw [isConsistentSet_iff, derivable_iff]; rintro ⟨l, hl, hp⟩
    have hs := hp.satisfies (natChainModel_isTLAEModel Unit Unit) 1
    simp only [QuasiModel.satisfies_imp, QuasiModel.satisfies_conjList,
      QuasiModel.satisfies_bot] at hs
    exact hs fun θ hθ ↦ (hl θ hθ).2
  · intro φ hφ hnot
    have hsim_sat : (natChainModel Unit Unit).Satisfies 1 (simNeg φ) :=
      ((QuasiModel.satisfies_iff _ _ _ _).1
        ((provable_iff_simNeg_neg φ).satisfies (natChainModel_isTLAEModel Unit Unit) 1)).2
        ((QuasiModel.satisfies_neg _ 1 φ).2 fun hs ↦ hnot ⟨hφ, hs⟩)
    have hsim_mem : simNeg φ ∈ literalNegClosure (∅ : Set (Formula Unit Unit)) :=
      (mem_literalNegClosure_iff _ _).2 (.simNeg ((mem_literalNegClosure_iff _ _).1 hφ))
    exact Derivable.mp (Derivable.mp (.mem (Set.mem_insert_of_mem φ ⟨hsim_mem, hsim_sat⟩))
      (Derivable.mp (.mem (Set.mem_insert φ _))
        (.of_provable ((provable_and_imp_iff φ (simNeg φ) _).1 (provable_id _)))))
      (.of_provable (provable_and_simNeg_imp_bot φ))
  · simp only [QuasiModel.satisfies_histDia, QuasiModel.satisfies_histBox,
      QuasiModel.satisfies_bot, natChainModel_toQuasiFrame, natChainFrame_relHist]
    refine ⟨0, Relation.TransGen.single rfl, fun z hz ↦ ?_⟩
    induction hz with | single h => omega | tail _ _ => omega

end LiteralClosureCounterexample

end Papers.arxiv_2209_02287
