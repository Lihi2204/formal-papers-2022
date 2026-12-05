module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Angelo Gilio, Lluis Godo,
   Giuseppe Sanfilippo, "Compound conditionals as random quantities and Boolean algebras",
   arXiv:2204.14131, https://arxiv.org/abs/2204.14131. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14131.PermExpansion

/-!
# Lexicographic Conditional Probabilities and Semantic Equivalence

This module constructs the lexicographic conditional probability `lexCondProb π₀` realizing any
atom permutation `π₀ : AtomPerm A` as a `{0, 1}`-valued conditional probability concentrating on
the first atom satisfying each conditioning event, yielding the exact semantic-lexicographic
equivalence characterization `equiv_iff_forall_evalLex`:
`(\forall P : CondProb A, X_t = X_s) \iff`
`(\forall \pi : AtomPerm A, evalLex \pi t = evalLex \pi s)`.

## Main declarations

- `Papers.«arxiv-2204.14131».lexCondProb`
- `Papers.«arxiv-2204.14131».condPrevTerm_lexCondProb`
- `Papers.«arxiv-2204.14131».randQty_lexCondProb_head`
- `Papers.«arxiv-2204.14131».equiv_iff_forall_evalLex`

## Source correspondence

- `main.tex` (`arXiv:2204.14131`):
  - Exact permutation-evaluation bridge supporting Section 4 (`\label{secProperties}`) and
    Section 6 (`\label{secComparison}`).
-/

public section

namespace Papers.arxiv_2204_14131

section LexCondProb

variable {A : Type*} [BooleanAlgebra A]

private noncomputable def diracProbMeasure (w : Atom A) : BooleanAlgebra.ProbMeasure A :=
  let _ := Classical.propDecidable
  BooleanAlgebra.ProbMeasure.ofDisjoint
    (fun a : A ↦ if Models w a then 1 else 0)
    (by simp)
    (fun a ↦ by split_ifs <;> norm_num)
    (fun {a₁ a₂} hd ↦ by
      by_cases h1 : Models w a₁ <;> by_cases h2 : Models w a₂
      · exfalso
        exact w.2.ne_bot (le_bot_iff.mp ((le_inf (models_iff.mp h1) (models_iff.mp h2)).trans
          hd.eq_bot.le))
      · have hs : Models w (a₁ ⊔ a₂) := models_sup_iff.mpr (Or.inl h1)
        simp [h1, h2, hs]
      · have hs : Models w (a₁ ⊔ a₂) := models_sup_iff.mpr (Or.inr h2)
        simp [h1, h2, hs]
      · have hs : ¬ Models w (a₁ ⊔ a₂) := by simp [models_sup_iff, h1, h2]
        simp [h1, h2, hs])

/-- The lexicographic conditional probability `lexCondProb π₀ : CondProb A` concentrated on the
first atom of `π₀` satisfying each conditioning event `b`. -/
noncomputable def lexCondProb [Finite A] (π₀ : AtomPerm A) : CondProb A where
  condMeasure b := diracProbMeasure (π₀ (lexMinIdx π₀ b))
  condMeasure_self b := by
    simp [diracProbMeasure, (models_lexMinIdx π₀ b).1]
  mul_rule a b c hbc := by
    classical
    change (if Models (π₀ (lexMinIdx π₀ c)) (a ⊓ b.1) then (1 : ℝ) else 0) =
      (if Models (π₀ (lexMinIdx π₀ ⟨b.1 ⊓ c.1, hbc⟩)) a then 1 else 0) *
        (if Models (π₀ (lexMinIdx π₀ c)) b.1 then 1 else 0)
    have hmc := models_lexMinIdx π₀ c
    by_cases hmb : Models (π₀ (lexMinIdx π₀ c)) b.1
    · have hmin_bc : lexMinIdx π₀ ⟨b.1 ⊓ c.1, hbc⟩ = lexMinIdx π₀ c := by
        rw [lexMinIdx_eq_iff]
        refine ⟨models_inf_iff.mpr ⟨hmb, hmc.1⟩, fun j hj hjm ↦ ?_⟩
        exact hmc.2 j hj (models_inf_iff.mp hjm).2
      rw [hmin_bc]
      by_cases hma : Models (π₀ (lexMinIdx π₀ c)) a <;> simp [hma, hmb]
    · have hnab : ¬ Models (π₀ (lexMinIdx π₀ c)) (a ⊓ b.1) := fun h ↦
        hmb (models_inf_iff.mp h).2
      simp [hmb, hnab]

private theorem eval_lexCondProb [Finite A] (π₀ : AtomPerm A) (a : A) (b : NonBot A) :
    let _ := Classical.propDecidable
    (lexCondProb π₀).eval a b = if Models (π₀ (lexMinIdx π₀ b)) a then 1 else 0 := by
  classical
  rw [lexCondProb, CondProb.eval_def]
  simp only [diracProbMeasure, BooleanAlgebra.ProbMeasure.ofDisjoint_apply]

private theorem permWeight_lexCondProb_self [Finite A] (π₀ : AtomPerm A) :
    permWeight (lexCondProb π₀) π₀.toAtomOrder = 1 := by
  classical
  rw [permWeight_def]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hmin : lexMinIdx π₀ (remEvent π₀.toAtomOrder i) = i := by
    rw [lexMinIdx_eq_iff]
    refine ⟨?_, fun j hj hm ↦ ?_⟩
    · rw [models_remEvent_iff]
      exact ⟨i, le_rfl, (AtomPerm.toAtomOrder_apply_val π₀ i).symm⟩
    · rw [models_remEvent_iff] at hm
      obtain ⟨r, hir, hr⟩ := hm
      rw [AtomPerm.toAtomOrder_apply_val] at hr
      have hji : j = r := π₀.injective hr
      subst hji
      exact absurd (hj.trans_le hir) (lt_irrefl j)
  rw [eval_lexCondProb, AtomPerm.toAtomOrder_apply_val, hmin]
  simp [models_iff]

private theorem permWeight_lexCondProb_ne [Finite A] {π₀ π : AtomPerm A} (hne : π ≠ π₀) :
    permWeight (lexCondProb π₀) π.toAtomOrder = 0 := by
  classical
  let _ : Fintype (AtomPerm A) := Fintype.ofFinite (AtomPerm A)
  let S := BooleanAlgebra.atomsBelow (⊤ : A)
  have hS : S.card = Nat.card (Atom A) := by
    let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
    have htop : S = Finset.univ := by ext w; simp [S]
    rw [htop, Finset.card_univ, Nat.card_eq_fintype_card]
  let _ : Fintype (AtomOrder S (Nat.card (Atom A))) :=
    Fintype.ofFinite (AtomOrder S (Nat.card (Atom A)))
  have hsum : ∑ p : AtomPerm A, permWeight (lexCondProb π₀) p.toAtomOrder = 1 := by
    have hcongr : ∑ p : AtomPerm A, permWeight (lexCondProb π₀) p.toAtomOrder =
        ∑ p : AtomPerm A, permWeight (lexCondProb π₀) (atomPermEquivAtomOrder p) :=
      Finset.sum_congr rfl fun p _ ↦ by rw [atomPermEquivAtomOrder_apply]
    rw [hcongr, Fintype.sum_equiv atomPermEquivAtomOrder _
      (fun σ ↦ permWeight (lexCondProb π₀) σ) (fun _ ↦ rfl)]
    convert sum_permWeight (lexCondProb π₀) hS
  have hsum_split : permWeight (lexCondProb π₀) π₀.toAtomOrder +
      ∑ p ∈ Finset.univ.erase π₀, permWeight (lexCondProb π₀) p.toAtomOrder = 1 := by
    rw [← hsum]
    exact Finset.add_sum_erase Finset.univ
      (fun p : AtomPerm A ↦ permWeight (lexCondProb π₀) p.toAtomOrder) (Finset.mem_univ π₀)
  rw [permWeight_lexCondProb_self π₀] at hsum_split
  have hzero : ∑ p ∈ Finset.univ.erase π₀, permWeight (lexCondProb π₀) p.toAtomOrder = 0 := by
    linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg
    (fun p _ ↦ permWeight_nonneg _ _)).mp hzero π (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ π⟩)

theorem condPrevTerm_lexCondProb [Finite A] [Nontrivial A] (π₀ : AtomPerm A) (t : CondTerm A) :
    condPrevTerm (lexCondProb π₀) t = if evalLex π₀ t = true then 1 else 0 := by
  classical
  let _ : Fintype (AtomPerm A) := Fintype.ofFinite (AtomPerm A)
  rw [condPrevTerm_eq_sum_atomPerm]
  rw [Finset.sum_eq_single π₀]
  · simp [permWeight_lexCondProb_self π₀]
  · intro π _ hne
    simp [permWeight_lexCondProb_ne hne]
  · intro hnot; exact absurd (Finset.mem_univ π₀) hnot

theorem randQty_lexCondProb_head [Finite A] [Nontrivial A] (π₀ : AtomPerm A) (t : CondTerm A) :
    randQty (lexCondProb π₀) t (firstAtom π₀) = if evalLex π₀ t = true then 1 else 0 := by
  classical
  let _ : Fintype (AtomPerm A) := Fintype.ofFinite (AtomPerm A)
  rw [randQty_eq_sum_omegaTerm]
  have hval : ∀ π : AtomPerm A,
      randQty (lexCondProb π₀) (omegaTerm π) (firstAtom π₀) =
        if π = π₀ then 1 else 0 := fun π ↦ by
    by_cases hpi : π = π₀
    · subst hpi
      have hperm := permWeight_eq_mul_randQty (lexCondProb π) π
      have hmin : lexMinIdx π ⟨⊤, top_ne_bot⟩ = ⟨0, natCard_atom_pos A⟩ := by
        rw [lexMinIdx_eq_iff]
        exact ⟨models_iff.mpr le_top, fun j hj ↦ absurd (hj : j.1 < 0) (Nat.not_lt_zero _)⟩
      have heval : (lexCondProb π).eval (firstAtom π).1 ⟨⊤, top_ne_bot⟩ = 1 := by
        rw [eval_lexCondProb, hmin, firstAtom_def]
        simp [models_iff]
      rw [permWeight_lexCondProb_self π, heval, one_mul] at hperm
      simp [hperm.symm]
    · by_cases hhead : firstAtom π = firstAtom π₀
      · have hperm := permWeight_eq_mul_randQty (lexCondProb π₀) π
        have hmin : lexMinIdx π₀ ⟨⊤, top_ne_bot⟩ = ⟨0, natCard_atom_pos A⟩ := by
          rw [lexMinIdx_eq_iff]
          exact ⟨models_iff.mpr le_top, fun j hj ↦ absurd (hj : j.1 < 0) (Nat.not_lt_zero _)⟩
        have heval : (lexCondProb π₀).eval (firstAtom π).1 ⟨⊤, top_ne_bot⟩ = 1 := by
          rw [eval_lexCondProb, hmin, hhead, firstAtom_def]
          simp [models_iff]
        rw [permWeight_lexCondProb_ne hpi, heval, one_mul] at hperm
        simp [hpi, ← hhead, hperm.symm]
      · simp [hpi, randQty_omegaTerm_ne (lexCondProb π₀) π (Ne.symm hhead)]
  simp_rw [hval]
  rw [Finset.sum_eq_single π₀]
  · simp
  · intro π _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ π₀) hnot

/-- Exact semantic-lexicographic equivalence characterization: two compound conditional terms `t`
and `s` define the same random quantity under every conditional probability `P` if and only if they
have the same lexicographic truth value under every atom permutation `π`. -/
theorem equiv_iff_forall_evalLex [Finite A] [Nontrivial A] (t s : CondTerm A) :
    (∀ P : CondProb A, randQty P t = randQty P s) ↔
      ∀ π : AtomPerm A, evalLex π t = evalLex π s := by
  classical
  constructor
  · intro h π
    have hP := congrArg (fun f ↦ f (firstAtom π)) (h (lexCondProb π))
    rw [randQty_lexCondProb_head π t, randQty_lexCondProb_head π s] at hP
    by_cases ht : evalLex π t = true <;> by_cases hs : evalLex π s = true
    · exact ht.trans hs.symm
    · simp only [ht, hs, ↓reduceIte] at hP
      exfalso; norm_num at hP
    · simp only [ht, hs, ↓reduceIte] at hP
      exfalso; norm_num at hP
    · exact (Bool.eq_false_iff.mpr ht).trans (Bool.eq_false_iff.mpr hs).symm
  · intro h P
    ext w
    rw [randQty_eq_sum_omegaTerm P t w, randQty_eq_sum_omegaTerm P s w]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [h π]

end LexCondProb

end Papers.arxiv_2204_14131
