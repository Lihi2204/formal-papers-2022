module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oleg Grigoriev and Dmitry Zaitsev, "Cyclic Negations and Four-valuedness", arXiv:2204.06733 (v1)
(https://arxiv.org/abs/2204.06733; EPTCS 358, 2022, pp. 216-226, DOI: 10.4204/EPTCS.358.16).
Original paper copyright (c) 2022 Oleg Grigoriev and Dmitry Zaitsev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2204_06733.ClassicalEmbedding

/-!
# Soundness and Completeness of $\mathbf{CNL}_4^2$ and $\mathbf{CNLL}_4^2$

This module formalizes the soundness and completeness metatheory of both $\mathbf{CNL}_4^2$ and
$\mathbf{CNLL}_4^2$ from Section 4 of Oleg Grigoriev and Dmitry Zaitsev, *Cyclic Negations and
Four-valuedness* (`arXiv:2204.06733v1`, EPTCS 358, 2022, pp. 216–226), together with the
full syntactic classical-logic embedding:

1. **Soundness (`paper36.tex` Section 4.1)**:
   - `Papers.arxiv_2204_06733.Formula.localSoundness_axioms`,
     `Papers.arxiv_2204_06733.Formula.SemConseq.conj_right`,
     `Papers.arxiv_2204_06733.Formula.SemConseq.disj_left`,
     `Papers.arxiv_2204_06733.Formula.SemConseq.contrapos2`:
     local validity of all axiomatic schemata (a1)–(a10), (b1)–(b2), (c1)–(c8) and rules (r1)–(r4)
     for both $\mathbf{CNL}_4^2$ and $\mathbf{CNLL}_4^2$.
   - `Papers.arxiv_2204_06733.Formula.soundness`: if $A \vdash_L B$, then $A \vDash_L B$ for
     both $L \in \{\mathbf{CNL}_4^2, \mathbf{CNLL}_4^2\}$.
2. **Prime theories and Extension Lemma (`paper36.tex` Section 4.2)**:
   - `Papers.arxiv_2204_06733.Formula.IsTheory`,
     `Papers.arxiv_2204_06733.Formula.IsPrimeTheory`, and
     `Papers.arxiv_2204_06733.Formula.IsCNormalTheory`.
   - `Papers.arxiv_2204_06733.Formula.exists_cNormal_prime_theory`: for arbitrary variable type
     $V$ and $L \in \{\mathbf{CNL}_4^2, \mathbf{CNLL}_4^2\}$, if $A \nvdash_L B$, there exists a
     $c$-normal prime $L$-theory containing $A$ and omitting $B$ (proved via Zorn's lemma).
3. **Canonical valuations, completeness, syntactic embedding, and separation (`paper36.tex`
   Section 4.3)**:
   - `Papers.arxiv_2204_06733.Formula.canonicalVal`,
     `Papers.arxiv_2204_06733.Formula.canonicalVal_unique`, and
     `Papers.arxiv_2204_06733.Formula.eval_canonicalVal_iff` (with specializations
     `evalCNL_canonicalVal_iff` and `evalCNLL_canonicalVal_iff`), proving uniqueness and the
     Canonical Valuation Lemma for both $\mathbf{CNL}_4^2$ and $\mathbf{CNLL}_4^2$.
   - `Papers.arxiv_2204_06733.Formula.completeness` and
     `Papers.arxiv_2204_06733.Formula.provable_iff_semConseq`: soundness and completeness for
     both logics.
   - `Papers.arxiv_2204_06733.ClassicalFormula.provable_iff_provable_translate`: syntactic
     embedding $A \vdash_C B \iff \Phi(A) \vdash_L \Phi(B)$ completing Corollary 3.6.
   - Mutual syntactic separation witnesses (`exists_cnlProvable_not_cnllProvable`,
     `exists_cnllProvable_not_cnlProvable`) and a counterexample witness
     `exists_not_provable_cnl_semConseq_cnll` for the subscript slip in the completeness proof.

## Main declarations

- `Papers.arxiv_2204_06733.Formula.localSoundness_axioms`,
  `Papers.arxiv_2204_06733.Formula.soundness`: local and global soundness of $\mathbf{CNL}_4^2$
  and $\mathbf{CNLL}_4^2$.
- `Papers.arxiv_2204_06733.Formula.IsTheory`,
  `Papers.arxiv_2204_06733.Formula.IsPrimeTheory`,
  `Papers.arxiv_2204_06733.Formula.IsCNormalTheory`,
  `Papers.arxiv_2204_06733.Formula.exists_cNormal_prime_theory`: $L$-theories, primeness,
  $c$-normality, and the Extension Lemma over arbitrary variable types.
- `Papers.arxiv_2204_06733.Formula.canonicalVal`,
  `Papers.arxiv_2204_06733.Formula.canonicalVal_unique`,
  `Papers.arxiv_2204_06733.Formula.eval_canonicalVal_iff`,
  `Papers.arxiv_2204_06733.Formula.evalCNL_canonicalVal_iff`,
  `Papers.arxiv_2204_06733.Formula.evalCNLL_canonicalVal_iff`: canonical valuation, uniqueness,
  and Canonical Valuation Lemma for $\mathbf{CNL}_4^2$ and $\mathbf{CNLL}_4^2$.
- `Papers.arxiv_2204_06733.Formula.completeness`,
  `Papers.arxiv_2204_06733.Formula.provable_iff_semConseq`,
  `Papers.arxiv_2204_06733.ClassicalFormula.provable_iff_provable_translate`: completeness
  theorems and syntactic classical embedding.
- `Papers.arxiv_2204_06733.Formula.exists_cnlProvable_not_cnllProvable`,
  `Papers.arxiv_2204_06733.Formula.exists_cnllProvable_not_cnlProvable`,
  `Papers.arxiv_2204_06733.Formula.exists_not_provable_cnl_semConseq_cnll`: syntactic separation
  and proof-subscript witness.

## Source correspondence

From `paper36.tex`:

- Section 4.1 (Lemma  and Theorem Soundness for $\mathbf{CNL}_4^2$, plus
  $\mathbf{CNLL}_4^2$): `Papers.arxiv_2204_06733.Formula.localSoundness_axioms`,
  `Papers.arxiv_2204_06733.Formula.SemConseq.conj_right`,
  `Papers.arxiv_2204_06733.Formula.SemConseq.disj_left`,
  `Papers.arxiv_2204_06733.Formula.SemConseq.contrapos2`,
  `Papers.arxiv_2204_06733.Formula.soundness`
- Section 4.2 (Definition of theory/prime/$c$-normal theory and Lemma ):
  `Papers.arxiv_2204_06733.Formula.IsTheory`,
  `Papers.arxiv_2204_06733.Formula.IsPrimeTheory`,
  `Papers.arxiv_2204_06733.Formula.IsCNormalTheory`,
  `Papers.arxiv_2204_06733.Formula.exists_cNormal_prime_theory`
- Section 4.3 (Definition , Lemma , Theorem ,
  plus $\mathbf{CNLL}_4^2$ completeness and syntactic Corollary 3.6):
  `Papers.arxiv_2204_06733.Formula.canonicalVal`,
  `Papers.arxiv_2204_06733.Formula.canonicalVal_unique`,
  `Papers.arxiv_2204_06733.Formula.eval_canonicalVal_iff`,
  `Papers.arxiv_2204_06733.Formula.evalCNL_canonicalVal_iff`,
  `Papers.arxiv_2204_06733.Formula.evalCNLL_canonicalVal_iff`,
  `Papers.arxiv_2204_06733.Formula.completeness`,
  `Papers.arxiv_2204_06733.Formula.provable_iff_semConseq`,
  `Papers.arxiv_2204_06733.ClassicalFormula.provable_iff_provable_translate`

## Formalization Notes

In the proof of Theorem  (`paper36.tex`, line 476), the concluding step for a
$\mathbf{CNL}_4^2$-unprovable sequent writes $A \not\vDash_{\mathbf{CNLL}_4^2} B$ instead of
$A \not\vDash_{\mathbf{CNL}_4^2} B$; as `exists_not_provable_cnl_semConseq_cnll` shows,
${\sim}(p_0 \vee p_1) \nvdash_{\mathbf{CNL}_4^2} {\sim}p_0 \vee p_1$ yet
${\sim}(p_0 \vee p_1) \vDash_{\mathbf{CNLL}_4^2} {\sim}p_0 \vee p_1$. Using the intended
$\mathbf{CNL}_4^2$-countermodel (`completeness`), Completeness holds as stated.
-/

@[expose] public section

namespace Papers.arxiv_2204_06733

namespace Formula

section Soundness

/-- Every common axiom schema (a1)–(a10) is semantically valid in both $\mathbf{CNL}_4^2$ and
$\mathbf{CNLL}_4^2$. -/
theorem localSoundness_common {V : Type*} (L : CyclicLogic) {A B : Formula V}
    (h : CommonAxiom V A B) : SemConseq L A B := by
  intro v hv
  cases h with
  | a1 A B =>
      rw [eval_conj_isDesignated_iff] at hv
      exact hv.1
  | a2 A B =>
      rw [eval_conj_isDesignated_iff] at hv
      exact hv.2
  | a3 A B =>
      rw [eval_disj_isDesignated_iff]
      exact Or.inr hv
  | a4 A B =>
      rw [eval_disj_isDesignated_iff]
      exact Or.inl hv
  | a5 A =>
      rwa [eval_iterNeg, FourVal.cyclicNeg_four]
  | a6 A =>
      rw [eval_iterNeg, FourVal.cyclicNeg_four] at hv
      exact hv
  | a7 A B =>
      cases L with
      | cnl =>
          rw [eval_cnl, evalCNL_conj_isDesignated_iff, evalCNL_neg_isDesignated_iff,
            evalCNL_neg_isDesignated_iff] at hv
          rw [eval_cnl, evalCNL_neg_isDesignated_iff, evalCNL_conj_isAntiDesignated_iff]
          exact not_or.mpr hv
      | cnll =>
          rw [eval_cnll, evalCNLL_conj_isDesignated_iff, evalCNLL_neg_isDesignated_iff,
            evalCNLL_neg_isDesignated_iff] at hv
          rw [eval_cnll, evalCNLL_neg_isDesignated_iff, evalCNLL_conj_isAntiDesignated_iff]
          cases hA : evalCNLL v A <;> cases hB : evalCNLL v B <;> simp_all
  | a8 A B =>
      cases L with
      | cnl =>
          rw [eval_cnl, evalCNL_neg_isDesignated_iff, evalCNL_disj_isAntiDesignated_iff] at hv
          rw [eval_cnl, evalCNL_disj_isDesignated_iff, evalCNL_neg_isDesignated_iff,
            evalCNL_neg_isDesignated_iff]
          exact not_and_or.mp hv
      | cnll =>
          rw [eval_cnll, evalCNLL_neg_isDesignated_iff, evalCNLL_disj_isAntiDesignated_iff] at hv
          rw [eval_cnll, evalCNLL_disj_isDesignated_iff, evalCNLL_neg_isDesignated_iff,
            evalCNLL_neg_isDesignated_iff]
          cases hA : evalCNLL v A <;> cases hB : evalCNLL v B <;> simp_all
  | a9 A B =>
      rw [eval_conj_isDesignated_iff, eval_iterNeg, FourVal.isDesignated_cyclicNeg_two_iff] at hv
      exact False.elim (hv.2 hv.1)
  | a10 A B C =>
      rw [eval_conj_isDesignated_iff, eval_disj_isDesignated_iff] at hv
      rw [eval_disj_isDesignated_iff, eval_conj_isDesignated_iff, eval_conj_isDesignated_iff]
      rcases hv with ⟨hA, hB | hC⟩
      · exact Or.inl ⟨hA, hB⟩
      · exact Or.inr ⟨hA, hC⟩

/-- Every additional $\mathbf{CNL}_4^2$ schema (b1)–(b2) is $\mathbf{CNL}_4^2$-valid. -/
theorem localSoundness_cnl {V : Type*} {A B : Formula V} (h : CNLAxiom V A B) :
    SemConseq .cnl A B := by
  intro v hv
  cases h with
  | b1 A B =>
      rw [eval_cnl, evalCNL_neg_isDesignated_iff, evalCNL_conj_isAntiDesignated_iff, not_or] at hv
      rw [eval_cnl, evalCNL_conj_isDesignated_iff, evalCNL_neg_isDesignated_iff,
        evalCNL_neg_isDesignated_iff]
      exact hv
  | b2 A B =>
      rw [eval_cnl, evalCNL_disj_isDesignated_iff, evalCNL_neg_isDesignated_iff,
        evalCNL_neg_isDesignated_iff] at hv
      rw [eval_cnl, evalCNL_neg_isDesignated_iff, evalCNL_disj_isAntiDesignated_iff]
      exact fun ⟨hA, hB⟩ ↦ hv.elim (fun hna ↦ hna hA) (fun hnb ↦ hnb hB)

/-- Every additional $\mathbf{CNLL}_4^2$ schema (c1)–(c8) is $\mathbf{CNLL}_4^2$-valid. -/
theorem localSoundness_cnll {V : Type*} {A B : Formula V} (h : CNLLAxiom V A B) :
    SemConseq .cnll A B := by
  intro v hv
  cases h with
  | c1 A B =>
      rw [eval_cnll, evalCNLL_conj_isDesignated_iff, evalCNLL_neg_isDesignated_iff,
        evalCNLL_neg_isDesignated_iff] at hv
      rw [eval_cnll, evalCNLL_neg_isDesignated_iff, evalCNLL_disj_isAntiDesignated_iff]
      cases hA : evalCNLL v A <;> cases hB : evalCNLL v B <;> simp_all
  | c2 A B =>
      rw [eval_cnll, evalCNLL_neg_isDesignated_iff, evalCNLL_conj_isAntiDesignated_iff] at hv
      rw [eval_cnll, evalCNLL_disj_isDesignated_iff, evalCNLL_neg_isDesignated_iff,
        evalCNLL_neg_isDesignated_iff]
      cases hA : evalCNLL v A <;> cases hB : evalCNLL v B <;> simp_all
  | c3 A B =>
      rw [eval_cnll, evalCNLL_conj_isDesignated_iff, evalCNLL_neg_isDesignated_iff,
        evalCNLL_iterNeg, FourVal.isDesignated_cyclicNeg_two_iff] at hv
      rw [eval_cnll, evalCNLL_neg_isDesignated_iff, evalCNLL_conj_isAntiDesignated_iff]
      cases hA : evalCNLL v A <;> cases hB : evalCNLL v B <;> simp_all
  | c4 A B =>
      rw [eval_cnll, evalCNLL_conj_isDesignated_iff, evalCNLL_neg_isDesignated_iff] at hv
      rw [eval_cnll, evalCNLL_neg_isDesignated_iff, evalCNLL_disj_isAntiDesignated_iff]
      cases hA : evalCNLL v A <;> cases hB : evalCNLL v B <;> simp_all
  | c5 A B =>
      rw [eval_cnll, evalCNLL_neg_isDesignated_iff, evalCNLL_disj_isAntiDesignated_iff] at hv
      rw [eval_cnll, evalCNLL_disj_isDesignated_iff, evalCNLL_neg_isDesignated_iff]
      cases hA : evalCNLL v A <;> cases hB : evalCNLL v B <;> simp_all
  | c6 A B =>
      rw [eval_cnll, evalCNLL_neg_isDesignated_iff, evalCNLL_disj_isAntiDesignated_iff] at hv ⊢
      cases hA : evalCNLL v A <;> cases hB : evalCNLL v B <;> simp_all
  | c7 A B =>
      rw [eval_cnll, evalCNLL_neg_isDesignated_iff, evalCNLL_conj_isAntiDesignated_iff] at hv ⊢
      cases hA : evalCNLL v A <;> cases hB : evalCNLL v B <;> simp_all
  | c8 A B =>
      rw [eval_cnll, evalCNLL_conj_isDesignated_iff, evalCNLL_neg_isDesignated_iff,
        evalCNLL_neg_isDesignated_iff, evalCNLL_disj_isAntiDesignated_iff,
        evalCNLL_conj_isAntiDesignated_iff] at hv
      rw [eval_cnll, evalCNLL_conj_isDesignated_iff, evalCNLL_neg_isDesignated_iff,
        evalCNLL_neg_isDesignated_iff]
      cases hA : evalCNLL v A <;> cases hB : evalCNLL v B <;> simp_all

/-- Local soundness for all axiomatic schemata of `L : CyclicLogic`. -/
theorem localSoundness_axioms {V : Type*} {L : CyclicLogic} {A B : Formula V}
    (h : LogicAxiom V L A B) : SemConseq L A B := by
  cases h with
  | common h => exact localSoundness_common _ h
  | cnl h => exact localSoundness_cnl h
  | cnll h => exact localSoundness_cnll h

/-- Local soundness of rule (r2): semantic consequence is closed under conjunction introduction. -/
theorem SemConseq.conj_right {V : Type*} {L : CyclicLogic} {A B C : Formula V}
    (h₁ : SemConseq L A B) (h₂ : SemConseq L A C) : SemConseq L A (.conj B C) := by
  intro v hA
  rw [eval_conj_isDesignated_iff]
  exact ⟨h₁ v hA, h₂ v hA⟩

/-- Local soundness of rule (r3): semantic consequence is closed under disjunction elimination. -/
theorem SemConseq.disj_left {V : Type*} {L : CyclicLogic} {A B C : Formula V}
    (h₁ : SemConseq L A C) (h₂ : SemConseq L B C) : SemConseq L (.disj A B) C := by
  intro v hAB
  rw [eval_disj_isDesignated_iff] at hAB
  exact hAB.elim (h₁ v) (h₂ v)

/-- Local soundness of rule (r4): semantic consequence is closed under double-negation
contraposition. -/
theorem SemConseq.contrapos2 {V : Type*} {L : CyclicLogic} {A B : Formula V}
    (h : SemConseq L A B) : SemConseq L (B.iterNeg 2) (A.iterNeg 2) := by
  intro v hvB
  rw [eval_iterNeg, FourVal.isDesignated_cyclicNeg_two_iff] at hvB ⊢
  intro hvA
  exact hvB (h v hvA)

/-- Soundness theorem for both $\mathbf{CNL}_4^2$ and $\mathbf{CNLL}_4^2$:
if $A \vdash_L B$, then $A \vDash_L B$. -/
theorem soundness {V : Type*} {L : CyclicLogic} {A B : Formula V}
    (h : Provable L A B) : SemConseq L A B := by
  rcases h with ⟨d⟩
  induction d with
  | ax hax => exact localSoundness_axioms hax
  | r1 _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | r2 _ _ ih₁ ih₂ => exact ih₁.conj_right ih₂
  | r3 _ _ ih₁ ih₂ => exact ih₁.disj_left ih₂
  | r4 _ ih => exact ih.contrapos2

/-- List-proof soundness: any sequential $L$-proof for $(A, B)$ guarantees $A \vDash_L B$. -/
theorem soundness_of_isProofListFor {V : Type*} {L : CyclicLogic}
    {xs : List (Formula V × Formula V)} {A B : Formula V} (h : IsProofListFor L xs A B) :
    SemConseq L A B :=
  soundness ((provable_iff_exists_isProofListFor L A B).mpr ⟨xs, h⟩)

end Soundness

section ExtensionLemma

/-- An $L$-theory is a set of formulas closed under conjunction and $L$-provability. -/
def IsTheory {V : Type*} (L : CyclicLogic) (α : Set (Formula V)) : Prop :=
  (∀ {A B}, A ∈ α → B ∈ α → Formula.conj A B ∈ α) ∧
    (∀ {A B}, A ∈ α → Provable L A B → B ∈ α)

lemma isTheory_def {V : Type*} (L : CyclicLogic) (α : Set (Formula V)) :
    IsTheory L α ↔
      (∀ {A B}, A ∈ α → B ∈ α → Formula.conj A B ∈ α) ∧
        (∀ {A B}, A ∈ α → Provable L A B → B ∈ α) := Iff.rfl

lemma IsTheory.conj {V : Type*} {L : CyclicLogic} {α : Set (Formula V)} (h : IsTheory L α)
    {A B : Formula V} (hA : A ∈ α) (hB : B ∈ α) : Formula.conj A B ∈ α :=
  h.1 hA hB

lemma IsTheory.provable {V : Type*} {L : CyclicLogic} {α : Set (Formula V)} (h : IsTheory L α)
    {A B : Formula V} (hA : A ∈ α) (hAB : Provable L A B) : B ∈ α :=
  h.2 hA hAB

lemma IsTheory.mem_of_isFinConj {V : Type*} {L : CyclicLogic} {α : Set (Formula V)}
    (h : IsTheory L α) {E : Formula V} (hE : IsFinConj α E) : E ∈ α := by
  induction hE with
  | mem hm => exact hm
  | conj _ _ ih₁ ih₂ => exact h.conj ih₁ ih₂

lemma IsTheory.mem_of_setProvable {V : Type*} {L : CyclicLogic} {α : Set (Formula V)}
    (h : IsTheory L α) {B : Formula V} (hB : SetProvable L α B) : B ∈ α := by
  rcases hB with ⟨E, hE, hEB⟩
  exact h.provable (h.mem_of_isFinConj hE) hEB

/-- A prime $L$-theory is an $L$-theory satisfying the disjunction property:
$A \vee B \in \alpha \implies A \in \alpha$ or $B \in \alpha$. -/
def IsPrimeTheory {V : Type*} (L : CyclicLogic) (α : Set (Formula V)) : Prop :=
  IsTheory L α ∧ ∀ {A B}, Formula.disj A B ∈ α → A ∈ α ∨ B ∈ α

lemma isPrimeTheory_def {V : Type*} (L : CyclicLogic) (α : Set (Formula V)) :
    IsPrimeTheory L α ↔
      IsTheory L α ∧ ∀ {A B}, Formula.disj A B ∈ α → A ∈ α ∨ B ∈ α := Iff.rfl

lemma IsPrimeTheory.disj {V : Type*} {L : CyclicLogic} {α : Set (Formula V)}
    (h : IsPrimeTheory L α) {A B : Formula V} (hAB : Formula.disj A B ∈ α) :
    A ∈ α ∨ B ∈ α :=
  h.2 hAB

/-- A $c$-normal $L$-theory is an $L$-theory satisfying $A \in \alpha \iff {\sim}^2 A \notin \alpha$
for every formula $A$. -/
def IsCNormalTheory {V : Type*} (L : CyclicLogic) (α : Set (Formula V)) : Prop :=
  IsTheory L α ∧ ∀ A : Formula V, A ∈ α ↔ A.iterNeg 2 ∉ α

lemma isCNormalTheory_def {V : Type*} (L : CyclicLogic) (α : Set (Formula V)) :
    IsCNormalTheory L α ↔
      IsTheory L α ∧ ∀ A : Formula V, A ∈ α ↔ A.iterNeg 2 ∉ α := Iff.rfl

lemma IsCNormalTheory.cnormal {V : Type*} {L : CyclicLogic} {α : Set (Formula V)}
    (h : IsCNormalTheory L α) (A : Formula V) : A ∈ α ↔ A.iterNeg 2 ∉ α :=
  h.2 A

lemma IsCNormalTheory.iterNeg2_mem_iff_notMem {V : Type*} {L : CyclicLogic} {α : Set (Formula V)}
    (h : IsCNormalTheory L α) (A : Formula V) : A.iterNeg 2 ∈ α ↔ A ∉ α :=
  iff_not_comm.mp (h.cnormal A)

lemma IsCNormalTheory.iterNeg3_mem_iff_neg_notMem {V : Type*} {L : CyclicLogic}
    {α : Set (Formula V)} (h : IsCNormalTheory L α) (A : Formula V) :
    A.iterNeg 3 ∈ α ↔ Formula.neg A ∉ α := by
  have heq : A.iterNeg 3 = (Formula.neg A).iterNeg 2 := rfl
  rw [heq]
  exact h.iterNeg2_mem_iff_notMem (.neg A)

lemma IsCNormalTheory.iterNeg4_mem_iff {V : Type*} {L : CyclicLogic} {α : Set (Formula V)}
    (h : IsCNormalTheory L α) (A : Formula V) : A.iterNeg 4 ∈ α ↔ A ∈ α :=
  ⟨fun h4 ↦ h.1.provable h4 (.a6 L A), fun hA ↦ h.1.provable hA (.a5 L A)⟩

/-- Extension Lemma (for both $\mathbf{CNL}_4^2$ and $\mathbf{CNLL}_4^2$ and arbitrary variable
types $V$): if $A \nvdash_L B$, there exists a $c$-normal prime $L$-theory $\alpha$ containing $A$
and omitting $B$. -/
theorem exists_cNormal_prime_theory {V : Type*} (L : CyclicLogic) {A B : Formula V}
    (hn : ¬Provable L A B) :
    ∃ α : Set (Formula V), IsPrimeTheory L α ∧ IsCNormalTheory L α ∧ A ∈ α ∧ B ∉ α := by
  let S : Set (Set (Formula V)) := { α | IsTheory L α ∧ A ∈ α ∧ B ∉ α }
  let α₀ : Set (Formula V) := { C | Provable L A C }
  have hα₀ : α₀ ∈ S := by
    refine ⟨⟨fun hX hY ↦ .r2 hX hY, fun hX hXY ↦ .r1 hX hXY⟩, .refl L A, hn⟩
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hch ⟨α₁, hα₁c⟩
    refine ⟨⋃₀ c, ⟨⟨?_, ?_⟩, ?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rintro X Y ⟨α, hαc, hXα⟩ ⟨β, hβc, hYβ⟩
      rcases hch.total hαc hβc with hsub | hsub
      · exact ⟨β, hβc, (hcS hβc).1.conj (hsub hXα) hYβ⟩
      · exact ⟨α, hαc, (hcS hαc).1.conj hXα (hsub hYβ)⟩
    · rintro X Y ⟨α, hαc, hXα⟩ hXY
      exact ⟨α, hαc, (hcS hαc).1.provable hXα hXY⟩
    · exact ⟨α₁, hα₁c, (hcS hα₁c).2.1⟩
    · rintro ⟨α, hαc, hBα⟩
      exact (hcS hαc).2.2 hBα
  obtain ⟨α, -, hαmax⟩ := zorn_subset_nonempty S hchain α₀ hα₀
  have hαS := hαmax.prop
  have hnot_mem_imp : ∀ {C}, C ∉ α → SetProvable L (insert C α) B := by
    intro C hC
    let β : Set (Formula V) := { X | SetProvable L (insert C α) X }
    have hβ_theory : IsTheory L β :=
      ⟨fun hX hY ↦ SetProvable.conj hX hY, fun hX hXY ↦ SetProvable.provable hX hXY⟩
    have hαβ : α ⊆ β := fun X hX ↦ SetProvable.mem L (Or.inr hX)
    have hCβ : C ∈ β := SetProvable.mem L (Or.inl rfl)
    by_contra hBβ
    have hβS : β ∈ S := ⟨hβ_theory, hαβ hαS.2.1, hBβ⟩
    exact hC (hαmax.eq_of_le hβS hαβ ▸ hCβ)
  have hprime : IsPrimeTheory L α := by
    refine ⟨hαS.1, fun {C D} hdisj ↦ ?_⟩
    by_contra hnone
    rw [not_or] at hnone
    exact hαS.2.2 (hαS.1.mem_of_setProvable
      (SetProvable.disj_elim hdisj (hnot_mem_imp hnone.1) (hnot_mem_imp hnone.2)))
  have hcnormal : IsCNormalTheory L α := by
    refine ⟨hαS.1, fun C ↦ ⟨fun hC hNC ↦ ?_, fun hNC ↦ ?_⟩⟩
    · exact hαS.2.2 (hαS.1.provable (hαS.1.conj hC hNC) (.a9 L C B))
    · have hlem : Formula.disj C (C.iterNeg 2) ∈ α :=
        hαS.1.provable hαS.2.1 (provable_tertium L C A)
      exact (hprime.disj hlem).resolve_right hNC
  exact ⟨α, hprime, hcnormal, hαS.2.1, hαS.2.2⟩

end ExtensionLemma

section CanonicalValuationAndCompleteness

/-- Canonical valuation $v^c : V \to \mathscr{U}$ determined by a set of formulas $\alpha$:
$v^c(p) \in \mathcal{D} \iff p \in \alpha$ and
$v^c(p) \in \mathcal{A} \iff {\sim}^3 p \in \alpha$. -/
noncomputable def canonicalVal {V : Type*} (α : Set (Formula V)) (p : V) : FourVal := by
  classical
  exact if Formula.var p ∈ α then
    (if (Formula.var p).iterNeg 3 ∈ α then .tu else .t)
  else
    (if (Formula.var p).iterNeg 3 ∈ α then .f else .fu)

/-- Canonical valuation membership in $\mathcal{D}$ at atomic variables. -/
@[simp, grind =] theorem isDesignated_canonicalVal_iff {V : Type*} (α : Set (Formula V))
    (p : V) : (canonicalVal α p).IsDesignated ↔ Formula.var p ∈ α := by
  classical
  dsimp [canonicalVal]
  split_ifs <;> simp_all

/-- Canonical valuation membership in $\mathcal{A}$ at atomic variables. -/
@[simp, grind =] theorem isAntiDesignated_canonicalVal_iff {V : Type*} (α : Set (Formula V))
    (p : V) : (canonicalVal α p).IsAntiDesignated ↔ (Formula.var p).iterNeg 3 ∈ α := by
  classical
  dsimp [canonicalVal]
  split_ifs <;> simp_all

/-- Uniqueness of the canonical valuation `Formula.canonicalVal α`: any valuation
`v : V → FourVal` satisfying $v(p) \in \mathcal{D} \iff p \in \alpha$ and
$v(p) \in \mathcal{A} \iff {\sim}^3 p \in \alpha$ for all $p \in V$ equals
`Formula.canonicalVal α`. -/
theorem canonicalVal_unique {V : Type*} (α : Set (Formula V)) (v : V → FourVal)
    (hD : ∀ p : V, (v p).IsDesignated ↔ Formula.var p ∈ α)
    (hA : ∀ p : V, (v p).IsAntiDesignated ↔ (Formula.var p).iterNeg 3 ∈ α) :
    v = canonicalVal α := by
  ext p
  have hd : (v p).IsDesignated ↔ (canonicalVal α p).IsDesignated :=
    (hD p).trans (isDesignated_canonicalVal_iff α p).symm
  have ha : (v p).IsAntiDesignated ↔ (canonicalVal α p).IsAntiDesignated :=
    (hA p).trans (isAntiDesignated_canonicalVal_iff α p).symm
  cases h1 : v p <;> cases h2 : canonicalVal α p <;> simp_all

private lemma cnll_conj_antides_aux {V : Type*} {α : Set (Formula V)}
    (hprime : IsPrimeTheory .cnll α)
    {X Y : Formula V} (hneg : Formula.neg (.conj X Y) ∈ α) (hX : Formula.neg X ∈ α) :
    (Formula.neg X ∈ α ∧ Formula.neg Y ∈ α) ∨ (X ∉ α ∧ Formula.neg X ∈ α) := by
  by_cases hXmem : X ∈ α
  · have hdisj : Formula.neg (.disj X Y) ∈ α :=
      hprime.1.provable (hprime.1.conj hXmem hX) (.c4 X Y)
    have hY : Formula.neg Y ∈ α :=
      hprime.1.provable (hprime.1.provable (hprime.1.conj hdisj hneg) (.c8 X Y)) (.a2 .cnll _ _)
    exact Or.inl ⟨hX, hY⟩
  · exact Or.inr ⟨hXmem, hX⟩

private lemma cnll_conj_antides_iff {V : Type*} {α : Set (Formula V)}
    (hprime : IsPrimeTheory .cnll α) (hcnormal : IsCNormalTheory .cnll α) (B C : Formula V) :
    ((Formula.neg B ∉ α ∨ Formula.neg C ∉ α) ∧ (B ∈ α ∨ Formula.neg B ∉ α) ∧
        (C ∈ α ∨ Formula.neg C ∉ α)) ↔
      Formula.neg (.conj B C) ∉ α := by
  suffices hiff : Formula.neg (.conj B C) ∈ α ↔
      (Formula.neg B ∈ α ∧ Formula.neg C ∈ α) ∨ (B ∉ α ∧ Formula.neg B ∈ α) ∨
        (C ∉ α ∧ Formula.neg C ∈ α) by
    tauto
  constructor
  · intro hneg
    rcases hprime.disj (hprime.1.provable hneg (.c2 B C)) with hB | hC
    · rcases cnll_conj_antides_aux hprime hneg hB with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨h₁, h₂⟩
      · exact Or.inr (Or.inl ⟨h₁, h₂⟩)
    · have hneg' : Formula.neg (.conj C B) ∈ α := hprime.1.provable hneg (.c7 B C)
      rcases cnll_conj_antides_aux hprime hneg' hC with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨h₂, h₁⟩
      · exact Or.inr (Or.inr ⟨h₁, h₂⟩)
  · rintro (⟨hB, hC⟩ | ⟨hBn, hB⟩ | ⟨hCn, hC⟩)
    · exact hprime.1.provable (hprime.1.conj hB hC) (.a7 .cnll B C)
    · exact hprime.1.provable
        (hprime.1.conj hB ((hcnormal.iterNeg2_mem_iff_notMem B).mpr hBn)) (.c3 B C)
    · exact hprime.1.provable
        (hprime.1.provable
          (hprime.1.conj hC ((hcnormal.iterNeg2_mem_iff_notMem C).mpr hCn)) (.c3 C B))
        (.c7 C B)

private lemma cnll_disj_antides_aux {V : Type*} {α : Set (Formula V)}
    (hprime : IsPrimeTheory .cnll α) (hcnormal : IsCNormalTheory .cnll α)
    {X Y : Formula V} (hneg : Formula.neg (.disj X Y) ∈ α) (hX : Formula.neg X ∈ α) :
    (Formula.neg X ∈ α ∧ Formula.neg Y ∈ α) ∨ (X ∈ α ∧ Formula.neg X ∈ α) := by
  by_cases hXmem : X ∈ α
  · exact Or.inr ⟨hXmem, hX⟩
  · have hX2 : X.iterNeg 2 ∈ α := (hcnormal.iterNeg2_mem_iff_notMem X).mpr hXmem
    have hconj : Formula.neg (.conj X Y) ∈ α :=
      hprime.1.provable (hprime.1.conj hX hX2) (.c3 X Y)
    have hY : Formula.neg Y ∈ α :=
      hprime.1.provable (hprime.1.provable (hprime.1.conj hneg hconj) (.c8 X Y)) (.a2 .cnll _ _)
    exact Or.inl ⟨hX, hY⟩

private lemma cnll_disj_antides_iff {V : Type*} {α : Set (Formula V)}
    (hprime : IsPrimeTheory .cnll α) (hcnormal : IsCNormalTheory .cnll α) (B C : Formula V) :
    ((Formula.neg B ∉ α ∨ Formula.neg C ∉ α) ∧ (B ∉ α ∨ Formula.neg B ∉ α) ∧
        (C ∉ α ∨ Formula.neg C ∉ α)) ↔
      Formula.neg (.disj B C) ∉ α := by
  suffices hiff : Formula.neg (.disj B C) ∈ α ↔
      (Formula.neg B ∈ α ∧ Formula.neg C ∈ α) ∨ (B ∈ α ∧ Formula.neg B ∈ α) ∨
        (C ∈ α ∧ Formula.neg C ∈ α) by
    tauto
  constructor
  · intro hneg
    rcases hprime.disj (hprime.1.provable hneg (.a8 .cnll B C)) with hB | hC
    · rcases cnll_disj_antides_aux hprime hcnormal hneg hB with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨h₁, h₂⟩
      · exact Or.inr (Or.inl ⟨h₁, h₂⟩)
    · have hneg' : Formula.neg (.disj C B) ∈ α := hprime.1.provable hneg (.c6 B C)
      rcases cnll_disj_antides_aux hprime hcnormal hneg' hC with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨h₂, h₁⟩
      · exact Or.inr (Or.inr ⟨h₁, h₂⟩)
  · rintro (⟨hB, hC⟩ | ⟨hBm, hB⟩ | ⟨hCm, hC⟩)
    · exact hprime.1.provable (hprime.1.conj hB hC) (.c1 B C)
    · exact hprime.1.provable (hprime.1.conj hBm hB) (.c4 B C)
    · exact hprime.1.provable (hprime.1.provable (hprime.1.conj hCm hC) (.c4 C B)) (.c6 C B)

/-- Canonical Valuation Lemma for both $\mathbf{CNL}_4^2$ and $\mathbf{CNLL}_4^2$:
for any $c$-normal prime $L$-theory $\alpha$ and formula $A$,
$v^c(A) \in \mathcal{D} \iff A \in \alpha$ and
$v^c(A) \in \mathcal{A} \iff {\sim}^3 A \in \alpha$. -/
theorem eval_canonicalVal_iff {V : Type*} (L : CyclicLogic) {α : Set (Formula V)}
    (hprime : IsPrimeTheory L α) (hcnormal : IsCNormalTheory L α) (A : Formula V) :
    ((eval L (canonicalVal α) A).IsDesignated ↔ A ∈ α) ∧
      ((eval L (canonicalVal α) A).IsAntiDesignated ↔ A.iterNeg 3 ∈ α) := by
  induction A with
  | var p =>
      simp
  | neg B ihB =>
      constructor
      · rw [eval_neg, FourVal.isDesignated_cyclicNeg_iff, ihB.2,
          hcnormal.iterNeg3_mem_iff_neg_notMem, not_not]
      · rw [eval_neg, FourVal.isAntiDesignated_cyclicNeg_iff, ihB.1]
        have h4 : B.iterNeg 4 = (Formula.neg B).iterNeg 3 := rfl
        rw [← h4]
        exact (hcnormal.iterNeg4_mem_iff B).symm
  | conj B C ihB ihC =>
      constructor
      · rw [eval_conj_isDesignated_iff, ihB.1, ihC.1]
        exact ⟨fun ⟨hB, hC⟩ ↦ hprime.1.conj hB hC,
          fun hBC ↦ ⟨hprime.1.provable hBC (.a1 L B C), hprime.1.provable hBC (.a2 L B C)⟩⟩
      · cases L with
        | cnl =>
            simp only [eval_cnl] at ihB ihC
            rw [eval_cnl, evalCNL_conj_isAntiDesignated_iff, ihB.2, ihC.2,
              hcnormal.iterNeg3_mem_iff_neg_notMem, hcnormal.iterNeg3_mem_iff_neg_notMem,
              hcnormal.iterNeg3_mem_iff_neg_notMem, ← not_and_or, not_iff_not]
            exact ⟨fun ⟨hB, hC⟩ ↦ hprime.1.provable (hprime.1.conj hB hC) (.a7 .cnl B C),
              fun hBC ↦
                ⟨hprime.1.provable (hprime.1.provable hBC (.b1 B C)) (.a1 .cnl _ _),
                 hprime.1.provable (hprime.1.provable hBC (.b1 B C)) (.a2 .cnl _ _)⟩⟩
        | cnll =>
            simp only [eval_cnll] at ihB ihC
            rw [eval_cnll, evalCNLL_conj_isAntiDesignated_iff, ihB.1, ihB.2, ihC.1, ihC.2,
              hcnormal.iterNeg3_mem_iff_neg_notMem, hcnormal.iterNeg3_mem_iff_neg_notMem,
              hcnormal.iterNeg3_mem_iff_neg_notMem]
            exact cnll_conj_antides_iff hprime hcnormal B C
  | disj B C ihB ihC =>
      constructor
      · rw [eval_disj_isDesignated_iff, ihB.1, ihC.1]
        exact ⟨fun hBC ↦ hBC.elim (fun hB ↦ hprime.1.provable hB (.a4 L B C))
            (fun hC ↦ hprime.1.provable hC (.a3 L B C)), hprime.disj⟩
      · cases L with
        | cnl =>
            simp only [eval_cnl] at ihB ihC
            rw [eval_cnl, evalCNL_disj_isAntiDesignated_iff, ihB.2, ihC.2,
              hcnormal.iterNeg3_mem_iff_neg_notMem, hcnormal.iterNeg3_mem_iff_neg_notMem,
              hcnormal.iterNeg3_mem_iff_neg_notMem, ← not_or, not_iff_not]
            exact ⟨fun hBC ↦ hBC.elim
                (fun hB ↦ hprime.1.provable (hprime.1.provable hB (.a4 .cnl _ _)) (.b2 B C))
                (fun hC ↦ hprime.1.provable (hprime.1.provable hC (.a3 .cnl _ _)) (.b2 B C)),
              fun hBC ↦ hprime.disj (hprime.1.provable hBC (.a8 .cnl B C))⟩
        | cnll =>
            simp only [eval_cnll] at ihB ihC
            rw [eval_cnll, evalCNLL_disj_isAntiDesignated_iff, ihB.1, ihB.2, ihC.1, ihC.2,
              hcnormal.iterNeg3_mem_iff_neg_notMem, hcnormal.iterNeg3_mem_iff_neg_notMem,
              hcnormal.iterNeg3_mem_iff_neg_notMem]
            exact cnll_disj_antides_iff hprime hcnormal B C

/-- Canonical Valuation Lemma specialized to $\mathbf{CNL}_4^2$. -/
theorem evalCNL_canonicalVal_iff {V : Type*} {α : Set (Formula V)}
    (hprime : IsPrimeTheory .cnl α) (hcnormal : IsCNormalTheory .cnl α) (A : Formula V) :
    ((evalCNL (canonicalVal α) A).IsDesignated ↔ A ∈ α) ∧
      ((evalCNL (canonicalVal α) A).IsAntiDesignated ↔ A.iterNeg 3 ∈ α) := by
  simpa only [eval_cnl] using eval_canonicalVal_iff .cnl hprime hcnormal A

/-- Canonical Valuation Lemma specialized to $\mathbf{CNLL}_4^2$. -/
theorem evalCNLL_canonicalVal_iff {V : Type*} {α : Set (Formula V)}
    (hprime : IsPrimeTheory .cnll α) (hcnormal : IsCNormalTheory .cnll α) (A : Formula V) :
    ((evalCNLL (canonicalVal α) A).IsDesignated ↔ A ∈ α) ∧
      ((evalCNLL (canonicalVal α) A).IsAntiDesignated ↔ A.iterNeg 3 ∈ α) := by
  simpa only [eval_cnll] using eval_canonicalVal_iff .cnll hprime hcnormal A

/-- Completeness theorem for both $\mathbf{CNL}_4^2$ and $\mathbf{CNLL}_4^2$:
if $A \vDash_L B$, then $A \vdash_L B$. -/
theorem completeness {V : Type*} {L : CyclicLogic} {A B : Formula V}
    (h : SemConseq L A B) : Provable L A B := by
  by_contra hn
  obtain ⟨α, hprime, hcnormal, hA, hB⟩ := exists_cNormal_prime_theory L hn
  have hevalA : (eval L (canonicalVal α) A).IsDesignated :=
    (eval_canonicalVal_iff L hprime hcnormal A).1.mpr hA
  have hevalB : (eval L (canonicalVal α) B).IsDesignated := h (canonicalVal α) hevalA
  exact hB ((eval_canonicalVal_iff L hprime hcnormal B).1.mp hevalB)

/-- Soundness and completeness equivalence for both $\mathbf{CNL}_4^2$ and $\mathbf{CNLL}_4^2$:
$A \vdash_L B \iff A \vDash_L B$. -/
theorem provable_iff_semConseq {V : Type*} (L : CyclicLogic) (A B : Formula V) :
    Provable L A B ↔ SemConseq L A B :=
  ⟨soundness, completeness⟩

/-- Syntactic separation witness:
${\sim}(p_0 \wedge p_1) \vdash_{\mathbf{CNL}_4^2} {\sim}p_0 \wedge {\sim}p_1$ is provable in
$\mathbf{CNL}_4^2$ and unprovable in $\mathbf{CNLL}_4^2$. -/
theorem exists_cnlProvable_not_cnllProvable :
    ∃ A B : Formula (Fin 2), Provable .cnl A B ∧ ¬Provable .cnll A B := by
  obtain ⟨A, B, hcnl, hnot⟩ := exists_cnlSemConseq_not_cnllSemConseq
  exact ⟨A, B, completeness hcnl, fun hp ↦ hnot (soundness hp)⟩

/-- Syntactic separation witness:
${\sim}(p_0 \vee p_1) \vdash_{\mathbf{CNLL}_4^2} {\sim}p_0 \vee p_1$ is provable in
$\mathbf{CNLL}_4^2$ and unprovable in $\mathbf{CNL}_4^2$. -/
theorem exists_cnllProvable_not_cnlProvable :
    ∃ A B : Formula (Fin 2), Provable .cnll A B ∧ ¬Provable .cnl A B := by
  obtain ⟨A, B, hcnll, hnot⟩ := exists_cnllSemConseq_not_cnlSemConseq
  exact ⟨A, B, completeness hcnll, fun hp ↦ hnot (soundness hp)⟩

/-- Counterexample witness for the subscript slip in the completeness proof
(`paper36.tex`, line 476): ${\sim}(p_0 \vee p_1) \nvdash_{\mathbf{CNL}_4^2} {\sim}p_0 \vee p_1$, yet
${\sim}(p_0 \vee p_1) \vDash_{\mathbf{CNLL}_4^2} {\sim}p_0 \vee p_1$. -/
theorem exists_not_provable_cnl_semConseq_cnll :
    ∃ A B : Formula (Fin 2), ¬Provable .cnl A B ∧ SemConseq .cnll A B := by
  obtain ⟨A, B, hcnll, hnot⟩ := exists_cnllSemConseq_not_cnlSemConseq
  exact ⟨A, B, fun hp ↦ hnot (soundness hp), hcnll⟩

/-- Concrete non-vacuity witness showing that a $c$-normal prime $L$-theory exists for both
$\mathbf{CNL}_4^2$ and $\mathbf{CNLL}_4^2$. -/
theorem exists_cNormal_prime_theory_witness (L : CyclicLogic) :
    ∃ α : Set (Formula (Fin 2)), IsPrimeTheory L α ∧ IsCNormalTheory L α := by
  have hn : ¬Provable L (.var (0 : Fin 2)) (.var 1) := by
    intro hp
    have hsem : SemConseq L (.var (0 : Fin 2)) (.var 1) := soundness hp
    have hbad : (eval L (fun i : Fin 2 ↦ if i = 0 then .t else .f) (.var 1)).IsDesignated :=
      hsem (fun i ↦ if i = 0 then .t else .f) (by cases L <;> decide)
    cases L <;> revert hbad <;> decide
  obtain ⟨α, hprime, hcnormal, -, -⟩ := exists_cNormal_prime_theory L hn
  exact ⟨α, hprime, hcnormal⟩

end CanonicalValuationAndCompleteness

end Formula

namespace ClassicalFormula

/-- Full syntactic embedding theorem for $\Phi$:
$A \vdash_C B \iff \Phi(A) \vdash_L \Phi(B)$ for both
$L \in \{\mathbf{CNL}_4^2, \mathbf{CNLL}_4^2\}$. -/
theorem provable_iff_provable_translate {V : Type*} (L : CyclicLogic)
    (A B : ClassicalFormula V) :
    ClassicalFormula.Provable A B ↔ Formula.Provable L A.translate B.translate := by
  rw [ClassicalFormula.provable_iff_semConseq, Formula.provable_iff_semConseq]
  cases L with
  | cnl => exact classical_semConseq_iff_cnl A B
  | cnll => exact classical_semConseq_iff_cnll A B

end ClassicalFormula

end Papers.arxiv_2204_06733
