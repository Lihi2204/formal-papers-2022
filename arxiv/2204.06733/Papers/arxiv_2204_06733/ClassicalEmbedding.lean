module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oleg Grigoriev and Dmitry Zaitsev, "Cyclic Negations and Four-valuedness", arXiv:2204.06733 (v1)
(https://arxiv.org/abs/2204.06733; EPTCS 358, 2022, pp. 216-226, DOI: 10.4204/EPTCS.358.16).
Original paper copyright (c) 2022 Oleg Grigoriev and Dmitry Zaitsev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2204_06733.ProofSystem

/-!
# Prime Filters of $4\mathcal{Q}$ and Embedding of Classical Logic

This module formalizes the prime-filter structure of the four-element Boolean diamond $4\mathcal{Q}$
and the translation $\Phi$ embedding classical propositional logic into both $\mathbf{CNL}_4^2$
and $\mathbf{CNLL}_4^2$, following Sections 2.1 and 3 of Oleg Grigoriev and Dmitry Zaitsev,
*Cyclic Negations and Four-valuedness* (`arXiv:2204.06733v1`, EPTCS 358, 2022, pp. 216–226):

1. **Prime filters of $4\mathcal{Q}$**:
   - `Papers.arxiv_2204_06733.FourQ.designatedPFilter` ($\{\mathbf{T}, \mathbf{TU}\}$) and
     `Papers.arxiv_2204_06733.FourQ.nonAntiDesignatedPFilter` ($\{\mathbf{T}, \mathbf{FU}\}$),
     together with `Papers.arxiv_2204_06733.FourQ.isPrime_pfilter_iff`, classifying the
     exactly two prime filters of $4\mathcal{Q}$.
2. **Classical propositional language $\mathcal{LC}$, semantics, and binary calculus $C$**:
   - `Papers.arxiv_2204_06733.ClassicalFormula`, `ClassicalFormula.evalAlg`,
     `ClassicalFormula.evalFourQ`, `ClassicalFormula.evalBool`, `ClassicalFormula.SemConseq`,
     `ClassicalFormula.SemConseqBool`, and `ClassicalFormula.SemConseqAlg`.
   - `Papers.arxiv_2204_06733.ClassicalDeriv` / `ClassicalFormula.Provable` (contraposition
     presentation $C$) and `Papers.arxiv_2204_06733.ClassicalDeMorganDeriv` /
     `ClassicalFormula.DeMorganProvable` (De Morgan presentation), their mutual equivalence
     (`provable_iff_deMorganProvable`), and Boolean soundness and completeness
     (`provable_iff_semConseq`, `provable_iff_semConseqBool`).
3. **Translation $\Phi$, rotations $v^+, v^-$, semantic embedding, and counterexample witnesses**:
   - `ClassicalFormula.translate` ($\Phi$), `ClassicalFormula.translate_injective`, and forward
     syntactic preservation `ClassicalFormula.Provable.translate`.
   - `FourVal.rotCW` ($v^+$) and `FourVal.rotCCW` ($v^-$), `evalFourQ_eq_evalCNL_translate`,
     and rotation identities for $\mathcal{M}^{\mathbf{CNL}_4^2}$ and $4\mathcal{Q}$.
   - Exact semantic embedding equivalence (`classical_semConseq_iff_cnl`,
     `classical_semConseq_iff_cnll`, `classical_semConseq_iff_cnl_and_cnll`) via the repaired
     designated-value invariant `evalCNLL_translate_isDesignated_iff`, together with concrete
     counterexamples (`exists_not_evalFourQ_eq_evalCNLL_translate`,
     `exists_not_rotCCW_evalCNLL_translate`) to the intermediate $\mathbf{CNLL}_4^2$ value-equality
     and $v_3^-$ rotation claims in the source proof (see `README.md` for details).

## Main declarations

- `Papers.arxiv_2204_06733.FourQ.designatedPFilter`,
  `Papers.arxiv_2204_06733.FourQ.nonAntiDesignatedPFilter`,
  `Papers.arxiv_2204_06733.FourQ.designatedPFilter_isPrime`,
  `Papers.arxiv_2204_06733.FourQ.isPrime_pfilter_iff`: prime filters of $4\mathcal{Q}$.
- `Papers.arxiv_2204_06733.ClassicalFormula`,
  `Papers.arxiv_2204_06733.ClassicalFormula.evalAlg`,
  `Papers.arxiv_2204_06733.ClassicalFormula.evalFourQ`,
  `Papers.arxiv_2204_06733.ClassicalFormula.evalBool`,
  `Papers.arxiv_2204_06733.ClassicalFormula.SemConseq`,
  `Papers.arxiv_2204_06733.ClassicalFormula.SemConseqBool`,
  `Papers.arxiv_2204_06733.ClassicalFormula.SemConseqAlg`:
  classical syntax and Boolean algebra semantics.
- `Papers.arxiv_2204_06733.ClassicalDeriv`,
  `Papers.arxiv_2204_06733.ClassicalFormula.Provable`,
  `Papers.arxiv_2204_06733.ClassicalDeMorganDeriv`,
  `Papers.arxiv_2204_06733.ClassicalFormula.DeMorganProvable`,
  `Papers.arxiv_2204_06733.ClassicalFormula.provable_iff_deMorganProvable`,
  `Papers.arxiv_2204_06733.ClassicalFormula.provable_iff_semConseq`:
  classical binary consequence calculi and completeness.
- `Papers.arxiv_2204_06733.ClassicalFormula.translate`,
  `Papers.arxiv_2204_06733.ClassicalFormula.translate_injective`,
  `Papers.arxiv_2204_06733.ClassicalFormula.Provable.translate`,
  `Papers.arxiv_2204_06733.FourVal.rotCW`, `Papers.arxiv_2204_06733.FourVal.rotCCW`,
  `Papers.arxiv_2204_06733.classical_semConseq_iff_cnl`,
  `Papers.arxiv_2204_06733.classical_semConseq_iff_cnll`,
  `Papers.arxiv_2204_06733.classical_semConseq_iff_cnl_and_cnll`:
  translation $\Phi$, rotations, and semantic embedding theorem.
- `Papers.arxiv_2204_06733.exists_not_evalFourQ_eq_evalCNLL_translate`,
  `Papers.arxiv_2204_06733.exists_not_rotCCW_evalCNLL_translate`,
  `Papers.arxiv_2204_06733.evalCNLL_translate_isDesignated_iff`:
  counterexamples and repaired invariant for the proof of the classical embedding lemma.

## Source correspondence

From `paper36.tex`:

- Section 2.1 (line 94, the two prime filters of $4\mathcal{Q}$):
  `Papers.arxiv_2204_06733.FourQ.designatedPFilter`,
  `Papers.arxiv_2204_06733.FourQ.nonAntiDesignatedPFilter`,
  `Papers.arxiv_2204_06733.FourQ.designatedPFilter_isPrime`,
  `Papers.arxiv_2204_06733.FourQ.nonAntiDesignatedPFilter_isPrime`,
  `Papers.arxiv_2204_06733.FourQ.isPrime_pfilter_iff`
- Section 3 (line 262, binary consequence system $C$ and De Morgan variant):
  `Papers.arxiv_2204_06733.ClassicalAxiom`,
  `Papers.arxiv_2204_06733.ClassicalDeriv`,
  `Papers.arxiv_2204_06733.ClassicalFormula.Provable`,
  `Papers.arxiv_2204_06733.ClassicalDeMorganAxiom`,
  `Papers.arxiv_2204_06733.ClassicalDeMorganDeriv`,
  `Papers.arxiv_2204_06733.ClassicalFormula.DeMorganProvable`,
  `Papers.arxiv_2204_06733.ClassicalFormula.provable_iff_deMorganProvable`,
  `Papers.arxiv_2204_06733.ClassicalFormula.provable_iff_semConseq`
- Section 3 (lines 264–333, translation $\Phi$, Lemma 3.5, and Corollary 3.6):
  `Papers.arxiv_2204_06733.ClassicalFormula.translate`,
  `Papers.arxiv_2204_06733.ClassicalFormula.translate_injective`,
  `Papers.arxiv_2204_06733.FourVal.rotCW`, `Papers.arxiv_2204_06733.FourVal.rotCCW`,
  `Papers.arxiv_2204_06733.evalFourQ_eq_evalCNL_translate`,
  `Papers.arxiv_2204_06733.classical_semConseq_iff_cnl`,
  `Papers.arxiv_2204_06733.classical_semConseq_iff_cnll`,
  `Papers.arxiv_2204_06733.classical_semConseq_iff_cnl_and_cnll`
-/

@[expose] public section

namespace Papers.arxiv_2204_06733

section PrimeFiltersFourQ

namespace FourQ

/-- The principal filter generated by $\mathbf{TU}$ in $4\mathcal{Q}$, consisting of the
designated elements $\{\mathbf{T}, \mathbf{TU}\}$. -/
def designatedPFilter : Order.PFilter FourQ :=
  Order.PFilter.principal ⟨.tu⟩

lemma designatedPFilter_def :
    designatedPFilter = Order.PFilter.principal (⟨.tu⟩ : FourQ) := rfl

/-- Membership in `FourQ.designatedPFilter` is equivalent to `FourVal.IsDesignated`. -/
@[simp, grind =] theorem mem_designatedPFilter_iff (x : FourQ) :
    x ∈ designatedPFilter ↔ x.val.IsDesignated := by
  rcases x with ⟨v⟩
  rw [designatedPFilter_def, Order.PFilter.mem_principal, FourQ.le_iff]
  cases v <;> decide

/-- The principal filter generated by $\mathbf{FU}$ in $4\mathcal{Q}$, consisting of the
non-anti-designated elements $\{\mathbf{T}, \mathbf{FU}\}$. -/
def nonAntiDesignatedPFilter : Order.PFilter FourQ :=
  Order.PFilter.principal ⟨.fu⟩

lemma nonAntiDesignatedPFilter_def :
    nonAntiDesignatedPFilter = Order.PFilter.principal (⟨.fu⟩ : FourQ) := rfl

/-- Membership in `FourQ.nonAntiDesignatedPFilter` is equivalent to `¬FourVal.IsAntiDesignated`. -/
@[simp, grind =] theorem mem_nonAntiDesignatedPFilter_iff (x : FourQ) :
    x ∈ nonAntiDesignatedPFilter ↔ ¬x.val.IsAntiDesignated := by
  rcases x with ⟨v⟩
  rw [nonAntiDesignatedPFilter_def, Order.PFilter.mem_principal, FourQ.le_iff]
  cases v <;> decide

/-- `FourQ.designatedPFilter` is a prime filter of $4\mathcal{Q}$. -/
theorem designatedPFilter_isPrime : designatedPFilter.IsPrime := by
  rw [Order.PFilter.isPrime_iff]
  refine ⟨fun x y hxy hx ↦ ?_, ⟨⟨.f⟩, by simp⟩, fun x hx y hy ↦ ⟨x ⊔ y, ?_, le_sup_left,
    le_sup_right⟩⟩
  · exact fun hy ↦ hx (designatedPFilter.mem_of_le hxy hy)
  · rcases x with ⟨a⟩; rcases y with ⟨b⟩
    cases a <;> cases b <;> simp_all

/-- `FourQ.nonAntiDesignatedPFilter` is a prime filter of $4\mathcal{Q}$. -/
theorem nonAntiDesignatedPFilter_isPrime : nonAntiDesignatedPFilter.IsPrime := by
  rw [Order.PFilter.isPrime_iff]
  refine ⟨fun x y hxy hx ↦ ?_, ⟨⟨.f⟩, by simp⟩, fun x hx y hy ↦ ⟨x ⊔ y, ?_, le_sup_left,
    le_sup_right⟩⟩
  · exact fun hy ↦ hx (nonAntiDesignatedPFilter.mem_of_le hxy hy)
  · rcases x with ⟨a⟩; rcases y with ⟨b⟩
    cases a <;> cases b <;> simp_all

/-- `FourQ.designatedPFilter` is a proper filter of $4\mathcal{Q}$. -/
theorem designatedPFilter_isProper : designatedPFilter.IsProper :=
  designatedPFilter_isPrime.isProper

/-- `FourQ.nonAntiDesignatedPFilter` is a proper filter of $4\mathcal{Q}$. -/
theorem nonAntiDesignatedPFilter_isProper : nonAntiDesignatedPFilter.IsProper :=
  nonAntiDesignatedPFilter_isPrime.isProper

/-- The two prime filters of $4\mathcal{Q}$ are distinct ($\mathbf{TU}$ lies in
`designatedPFilter` but not in `nonAntiDesignatedPFilter`). -/
theorem designatedPFilter_ne_nonAntiDesignatedPFilter :
    designatedPFilter ≠ nonAntiDesignatedPFilter := by
  intro h
  have hmem : (⟨.tu⟩ : FourQ) ∈ nonAntiDesignatedPFilter := by
    rw [← h]; simp
  simp at hmem

/-- Complete classification of prime filters of $4\mathcal{Q}$: a filter $F$ of `FourQ` is prime
if and only if $F$ is either `FourQ.designatedPFilter` ($\{\mathbf{T}, \mathbf{TU}\}$) or
`FourQ.nonAntiDesignatedPFilter` ($\{\mathbf{T}, \mathbf{FU}\}$). -/
theorem isPrime_pfilter_iff (F : Order.PFilter FourQ) :
    F.IsPrime ↔ F = designatedPFilter ∨ F = nonAntiDesignatedPFilter := by
  constructor
  · intro hF
    have htop : (⟨.t⟩ : FourQ) ∈ F := Order.PFilter.top_mem
    have hbot : (⟨.f⟩ : FourQ) ∉ F := by
      intro hf
      obtain ⟨x, hx⟩ := hF.compl_ideal.Nonempty
      exact hx (F.mem_of_le (bot_le : (⟨.f⟩ : FourQ) ≤ x) hf)
    have hcases : (⟨.tu⟩ : FourQ) ∈ F ∨ (⟨.fu⟩ : FourQ) ∈ F := by
      by_contra hnone
      rw [not_or] at hnone
      obtain ⟨z, hz, htu, hfu⟩ := hF.compl_ideal.Directed ⟨.tu⟩ hnone.1 ⟨.fu⟩ hnone.2
      have hsup : (⟨.tu⟩ : FourQ) ⊔ ⟨.fu⟩ = ⟨.t⟩ := by decide
      have hle : (⟨.t⟩ : FourQ) ≤ z := hsup ▸ sup_le htu hfu
      exact hz (F.mem_of_le hle htop)
    rcases hcases with htu | hfu
    · have hfu : (⟨.fu⟩ : FourQ) ∉ F := by
        intro hfu'
        have hinf : (⟨.tu⟩ : FourQ) ⊓ ⟨.fu⟩ = ⟨.f⟩ := by decide
        exact hbot (hinf ▸ F.inf_mem htu hfu')
      left
      ext x
      rcases x with ⟨v⟩
      cases v <;> simp [htop, htu, hfu, hbot]
    · have htu : (⟨.tu⟩ : FourQ) ∉ F := by
        intro htu'
        have hinf : (⟨.tu⟩ : FourQ) ⊓ ⟨.fu⟩ = ⟨.f⟩ := by decide
        exact hbot (hinf ▸ F.inf_mem htu' hfu)
      right
      ext x
      rcases x with ⟨v⟩
      cases v <;> simp [htop, htu, hfu, hbot]
  · rintro (rfl | rfl)
    · exact designatedPFilter_isPrime
    · exact nonAntiDesignatedPFilter_isPrime

end FourQ

end PrimeFiltersFourQ

section ClassicalLanguage

/-- Classical propositional formulas $\mathcal{LC}$ over the signature $\{\wedge, \vee, \neg\}$
with variable type $V$. -/
inductive ClassicalFormula (V : Type*) : Type _
  /-- Propositional variable $p \in V$. -/
  | var (p : V) : ClassicalFormula V
  /-- Classical conjunction $A \wedge B$. -/
  | conj (A B : ClassicalFormula V) : ClassicalFormula V
  /-- Classical disjunction $A \vee B$. -/
  | disj (A B : ClassicalFormula V) : ClassicalFormula V
  /-- Classical negation $\neg A$. -/
  | neg (A : ClassicalFormula V) : ClassicalFormula V
  deriving DecidableEq

namespace ClassicalFormula

/-- Functorial variable renaming on `ClassicalFormula`. -/
def map {V W : Type*} (f : V → W) : ClassicalFormula V → ClassicalFormula W
  | .var p => .var (f p)
  | .conj A B => .conj (map f A) (map f B)
  | .disj A B => .disj (map f A) (map f B)
  | .neg A => .neg (map f A)

@[simp, grind =] lemma map_var {V W : Type*} (f : V → W) (p : V) :
    map f (.var p) = .var (f p) := rfl
@[simp, grind =] lemma map_conj {V W : Type*} (f : V → W) (A B : ClassicalFormula V) :
    map f (.conj A B) = .conj (map f A) (map f B) := rfl
@[simp, grind =] lemma map_disj {V W : Type*} (f : V → W) (A B : ClassicalFormula V) :
    map f (.disj A B) = .disj (map f A) (map f B) := rfl
@[simp, grind =] lemma map_neg {V W : Type*} (f : V → W) (A : ClassicalFormula V) :
    map f (.neg A) = .neg (map f A) := rfl

/-- Uniform substitution on `ClassicalFormula`. -/
def bind {V W : Type*} (σ : V → ClassicalFormula W) : ClassicalFormula V → ClassicalFormula W
  | .var p => σ p
  | .conj A B => .conj (bind σ A) (bind σ B)
  | .disj A B => .disj (bind σ A) (bind σ B)
  | .neg A => .neg (bind σ A)

@[simp, grind =] lemma bind_var {V W : Type*} (σ : V → ClassicalFormula W) (p : V) :
    bind σ (.var p) = σ p := rfl
@[simp, grind =] lemma bind_conj {V W : Type*} (σ : V → ClassicalFormula W)
    (A B : ClassicalFormula V) : bind σ (.conj A B) = .conj (bind σ A) (bind σ B) := rfl
@[simp, grind =] lemma bind_disj {V W : Type*} (σ : V → ClassicalFormula W)
    (A B : ClassicalFormula V) : bind σ (.disj A B) = .disj (bind σ A) (bind σ B) := rfl
@[simp, grind =] lemma bind_neg {V W : Type*} (σ : V → ClassicalFormula W)
    (A : ClassicalFormula V) : bind σ (.neg A) = .neg (bind σ A) := rfl

/-- Variable renaming coincides with atomic substitution. -/
theorem map_eq_bind {V W : Type*} (f : V → W) (A : ClassicalFormula V) :
    map f A = bind (fun p ↦ .var (f p)) A := by induction A <;> simp_all

/-- Homomorphic evaluation of a classical formula in an arbitrary Boolean algebra `B`. -/
def evalAlg {V B : Type*} [BooleanAlgebra B] (v : V → B) : ClassicalFormula V → B
  | .var p => v p
  | .conj A B => evalAlg v A ⊓ evalAlg v B
  | .disj A B => evalAlg v A ⊔ evalAlg v B
  | .neg A => (evalAlg v A)ᶜ

@[simp, grind =] lemma evalAlg_var {V B : Type*} [BooleanAlgebra B] (v : V → B) (p : V) :
    evalAlg v (.var p) = v p := rfl
@[simp, grind =] lemma evalAlg_conj {V B : Type*} [BooleanAlgebra B] (v : V → B)
    (A C : ClassicalFormula V) : evalAlg v (.conj A C) = evalAlg v A ⊓ evalAlg v C := rfl
@[simp, grind =] lemma evalAlg_disj {V B : Type*} [BooleanAlgebra B] (v : V → B)
    (A C : ClassicalFormula V) : evalAlg v (.disj A C) = evalAlg v A ⊔ evalAlg v C := rfl
@[simp, grind =] lemma evalAlg_neg {V B : Type*} [BooleanAlgebra B] (v : V → B)
    (A : ClassicalFormula V) : evalAlg v (.neg A) = (evalAlg v A)ᶜ := rfl
@[simp, grind =] theorem evalAlg_bind {V W B : Type*} [BooleanAlgebra B] (v : W → B)
    (σ : V → ClassicalFormula W) (A : ClassicalFormula V) :
    evalAlg v (bind σ A) = evalAlg (fun p ↦ evalAlg v (σ p)) A := by
  induction A <;> simp_all

/-- Evaluation of a classical formula in the four-valued Boolean algebra $4\mathcal{Q}$
(`FourQ`), returning its underlying `FourVal`. -/
def evalFourQ {V : Type*} (v : V → FourVal) (A : ClassicalFormula V) : FourVal :=
  (evalAlg (fun p ↦ (⟨v p⟩ : FourQ)) A).val

lemma evalFourQ_def {V : Type*} (v : V → FourVal) (A : ClassicalFormula V) :
    evalFourQ v A = (evalAlg (fun p ↦ (⟨v p⟩ : FourQ)) A).val := rfl

@[simp, grind =] lemma evalFourQ_var {V : Type*} (v : V → FourVal) (p : V) :
    evalFourQ v (.var p) = v p := rfl
@[simp, grind =] lemma evalFourQ_conj {V : Type*} (v : V → FourVal) (A B : ClassicalFormula V) :
    evalFourQ v (.conj A B) = (evalFourQ v A).qInf (evalFourQ v B) := by
  simp [evalFourQ_def]
@[simp, grind =] lemma evalFourQ_disj {V : Type*} (v : V → FourVal) (A B : ClassicalFormula V) :
    evalFourQ v (.disj A B) = (evalFourQ v A).qSup (evalFourQ v B) := by
  simp [evalFourQ_def]
@[simp, grind =] lemma evalFourQ_neg {V : Type*} (v : V → FourVal) (A : ClassicalFormula V) :
    evalFourQ v (.neg A) = (evalFourQ v A).qCompl := by
  simp [evalFourQ_def]

/-- Two-valued Boolean evaluation of a classical formula. -/
def evalBool {V : Type*} (v : V → Bool) (A : ClassicalFormula V) : Bool :=
  evalAlg v A

lemma evalBool_def {V : Type*} (v : V → Bool) (A : ClassicalFormula V) :
    evalBool v A = evalAlg v A := rfl

@[simp, grind =] lemma evalBool_var {V : Type*} (v : V → Bool) (p : V) :
    evalBool v (.var p) = v p := rfl
@[simp, grind =] lemma evalBool_conj {V : Type*} (v : V → Bool) (A B : ClassicalFormula V) :
    evalBool v (.conj A B) = (evalBool v A && evalBool v B) := by
  simp [evalBool_def]
@[simp, grind =] lemma evalBool_disj {V : Type*} (v : V → Bool) (A B : ClassicalFormula V) :
    evalBool v (.disj A B) = (evalBool v A || evalBool v B) := by
  simp [evalBool_def]
@[simp, grind =] lemma evalBool_neg {V : Type*} (v : V → Bool) (A : ClassicalFormula V) :
    evalBool v (.neg A) = !(evalBool v A) := by
  simp [evalBool_def]

/-- Classical semantic consequence $A \vDash_C B$ with respect to the four-valued Boolean algebra
$4\mathcal{Q}$ (`FourQ`): for every valuation $v : V \to \mathscr{U}$, $v_1(A) = \mathbf{T}$
implies $v_1(B) = \mathbf{T}$. -/
def SemConseq {V : Type*} (A B : ClassicalFormula V) : Prop :=
  ∀ v : V → FourVal, evalFourQ v A = .t → evalFourQ v B = .t

lemma semConseq_def {V : Type*} (A B : ClassicalFormula V) :
    SemConseq A B ↔ ∀ v : V → FourVal, evalFourQ v A = .t → evalFourQ v B = .t := Iff.rfl

/-- Two-valued Boolean semantic consequence for `ClassicalFormula`. -/
def SemConseqBool {V : Type*} (A B : ClassicalFormula V) : Prop :=
  ∀ v : V → Bool, evalBool v A = true → evalBool v B = true

lemma semConseqBool_def {V : Type*} (A B : ClassicalFormula V) :
    SemConseqBool A B ↔ ∀ v : V → Bool, evalBool v A = true → evalBool v B = true := Iff.rfl

/-- Boolean-algebraic semantic consequence across all nontrivial Boolean algebras:
$v(A) = \top \Rightarrow v(B) = \top$ for every valuation $v : V \to B$. -/
def SemConseqAlg {V : Type*} (A B : ClassicalFormula V) : Prop :=
  ∀ (BAlg : Type) [BooleanAlgebra BAlg] [Nontrivial BAlg] (v : V → BAlg),
    evalAlg v A = ⊤ → evalAlg v B = ⊤

lemma semConseqAlg_def {V : Type*} (A B : ClassicalFormula V) :
    SemConseqAlg A B ↔
      ∀ (BAlg : Type) [BooleanAlgebra BAlg] [Nontrivial BAlg] (v : V → BAlg),
        evalAlg v A = ⊤ → evalAlg v B = ⊤ := Iff.rfl

private lemma evalFourQ_designated_proj {V : Type*} (v : V → FourVal) (A : ClassicalFormula V) :
    decide (evalFourQ v A).IsDesignated =
      evalBool (fun p ↦ decide (v p).IsDesignated) A := by
  induction A with
  | var p => rfl
  | conj A B ihA ihB =>
      simp [← ihA, ← ihB]
  | disj A B ihA ihB =>
      simp [← ihA, ← ihB]
  | neg A ihA =>
      simp only [evalFourQ_neg, evalBool_neg, ← ihA]
      cases evalFourQ v A <;> decide

private lemma evalFourQ_nonAntiDesignated_proj {V : Type*} (v : V → FourVal)
    (A : ClassicalFormula V) :
    decide (¬(evalFourQ v A).IsAntiDesignated) =
      evalBool (fun p ↦ decide (¬(v p).IsAntiDesignated)) A := by
  induction A with
  | var p => rfl
  | conj A B ihA ihB =>
      simp only [evalFourQ_conj, FourVal.isAntiDesignated_qInf_iff, not_or, evalBool_conj,
        ← ihA, ← ihB]
      by_cases hA : (evalFourQ v A).IsAntiDesignated <;>
        by_cases hB : (evalFourQ v B).IsAntiDesignated <;> simp [hA, hB]
  | disj A B ihA ihB =>
      simp only [evalFourQ_disj, FourVal.isAntiDesignated_qSup_iff, not_and_or, evalBool_disj,
        ← ihA, ← ihB]
      by_cases hA : (evalFourQ v A).IsAntiDesignated <;>
        by_cases hB : (evalFourQ v B).IsAntiDesignated <;> simp [hA, hB]
  | neg A ihA =>
      simp only [evalFourQ_neg, evalBool_neg, ← ihA]
      cases evalFourQ v A <;> decide

/-- Four-valued $4\mathcal{Q}$ classical consequence coincides with two-valued Boolean
consequence. -/
theorem semConseq_iff_semConseqBool {V : Type*} (A B : ClassicalFormula V) :
    SemConseq A B ↔ SemConseqBool A B := by
  constructor
  · intro h v hv
    let v4 : V → FourVal := fun p ↦ if v p then .t else .f
    have hproj : ∀ C : ClassicalFormula V,
        evalFourQ v4 C = if evalBool v C then .t else .f := by
      intro C
      induction C with
      | var p => rfl
      | conj X Y ihX ihY =>
          simp only [evalFourQ_conj, evalBool_conj, ihX, ihY]
          cases evalBool v X <;> cases evalBool v Y <;> decide
      | disj X Y ihX ihY =>
          simp only [evalFourQ_disj, evalBool_disj, ihX, ihY]
          cases evalBool v X <;> cases evalBool v Y <;> decide
      | neg X ihX =>
          simp only [evalFourQ_neg, evalBool_neg, ihX]
          cases evalBool v X <;> decide
    have hA : evalFourQ v4 A = .t := by rw [hproj, hv]; rfl
    have hB := h v4 hA
    rw [hproj] at hB
    cases hb : evalBool v B
    · rw [hb] at hB; cases hB
    · rfl
  · intro h v hv
    rw [FourVal.eq_t_iff] at hv ⊢
    have h₁ : evalBool (fun p ↦ decide (v p).IsDesignated) A = true := by
      rw [← evalFourQ_designated_proj, decide_eq_true_iff]; exact hv.1
    have h₂ : evalBool (fun p ↦ decide (¬(v p).IsAntiDesignated)) A = true := by
      rw [← evalFourQ_nonAntiDesignated_proj, decide_eq_true_iff]; exact hv.2
    have hB₁ := h _ h₁
    have hB₂ := h _ h₂
    rw [← evalFourQ_designated_proj, decide_eq_true_iff] at hB₁
    rw [← evalFourQ_nonAntiDesignated_proj, decide_eq_true_iff] at hB₂
    exact ⟨hB₁, hB₂⟩

end ClassicalFormula

end ClassicalLanguage

section ClassicalCalculus

/-- Axiomatic sequent schemata of the classical binary consequence system $C$. -/
inductive ClassicalAxiom (V : Type*) : ClassicalFormula V → ClassicalFormula V → Type _
  /-- Conjunction left elimination: $A \wedge B \vdash A$. -/
  | a1 (A B : ClassicalFormula V) : ClassicalAxiom V (.conj A B) A
  /-- Conjunction right elimination: $A \wedge B \vdash B$. -/
  | a2 (A B : ClassicalFormula V) : ClassicalAxiom V (.conj A B) B
  /-- Disjunction right introduction: $B \vdash A \vee B$. -/
  | a3 (A B : ClassicalFormula V) : ClassicalAxiom V B (.disj A B)
  /-- Disjunction left introduction: $A \vdash A \vee B$. -/
  | a4 (A B : ClassicalFormula V) : ClassicalAxiom V A (.disj A B)
  /-- Double negation introduction: $A \vdash \neg\neg A$. -/
  | dni (A : ClassicalFormula V) : ClassicalAxiom V A (.neg (.neg A))
  /-- Double negation elimination: $\neg\neg A \vdash A$. -/
  | dne (A : ClassicalFormula V) : ClassicalAxiom V (.neg (.neg A)) A
  /-- Explosion: $A \wedge \neg A \vdash B$. -/
  | ecq (A B : ClassicalFormula V) : ClassicalAxiom V (.conj A (.neg A)) B
  /-- Distributivity: $A \wedge (B \vee C) \vdash (A \wedge B) \vee (A \wedge C)$. -/
  | a10 (A B C : ClassicalFormula V) :
      ClassicalAxiom V (.conj A (.disj B C)) (.disj (.conj A B) (.conj A C))

/-- Derivation trees in the classical binary consequence system $C$ (contraposition form). -/
inductive ClassicalDeriv {V : Type*} : ClassicalFormula V → ClassicalFormula V → Type _
  /-- Classical axiom instance. -/
  | ax {A B : ClassicalFormula V} : ClassicalAxiom V A B → ClassicalDeriv A B
  /-- Cut: $A \vdash B, B \vdash C / A \vdash C$. -/
  | r1 {A B C : ClassicalFormula V} :
      ClassicalDeriv A B → ClassicalDeriv B C → ClassicalDeriv A C
  /-- Conjunction introduction: $A \vdash B, A \vdash C / A \vdash B \wedge C$. -/
  | r2 {A B C : ClassicalFormula V} :
      ClassicalDeriv A B → ClassicalDeriv A C → ClassicalDeriv A (.conj B C)
  /-- Disjunction elimination: $A \vdash C, B \vdash C / A \vee B \vdash C$. -/
  | r3 {A B C : ClassicalFormula V} :
      ClassicalDeriv A C → ClassicalDeriv B C → ClassicalDeriv (.disj A B) C
  /-- Contraposition: $A \vdash B / \neg B \vdash \neg A$. -/
  | r4 {A B : ClassicalFormula V} : ClassicalDeriv A B → ClassicalDeriv (.neg B) (.neg A)

/-- Axiomatic sequent schemata of the alternative De Morgan classical system $C_{\mathrm{DM}}$
(replacing contraposition with De Morgan laws and $A \vdash B \vee \neg B$). -/
inductive ClassicalDeMorganAxiom (V : Type*) :
    ClassicalFormula V → ClassicalFormula V → Type _
  /-- Conjunction left elimination: $A \wedge B \vdash A$. -/
  | a1 (A B : ClassicalFormula V) : ClassicalDeMorganAxiom V (.conj A B) A
  /-- Conjunction right elimination: $A \wedge B \vdash B$. -/
  | a2 (A B : ClassicalFormula V) : ClassicalDeMorganAxiom V (.conj A B) B
  /-- Disjunction right introduction: $B \vdash A \vee B$. -/
  | a3 (A B : ClassicalFormula V) : ClassicalDeMorganAxiom V B (.disj A B)
  /-- Disjunction left introduction: $A \vdash A \vee B$. -/
  | a4 (A B : ClassicalFormula V) : ClassicalDeMorganAxiom V A (.disj A B)
  /-- Double negation introduction: $A \vdash \neg\neg A$. -/
  | dni (A : ClassicalFormula V) : ClassicalDeMorganAxiom V A (.neg (.neg A))
  /-- Double negation elimination: $\neg\neg A \vdash A$. -/
  | dne (A : ClassicalFormula V) : ClassicalDeMorganAxiom V (.neg (.neg A)) A
  /-- Explosion: $A \wedge \neg A \vdash B$. -/
  | ecq (A B : ClassicalFormula V) : ClassicalDeMorganAxiom V (.conj A (.neg A)) B
  /-- Excluded middle: $A \vdash B \vee \neg B$. -/
  | lem (A B : ClassicalFormula V) : ClassicalDeMorganAxiom V A (.disj B (.neg B))
  /-- Distributivity: $A \wedge (B \vee C) \vdash (A \wedge B) \vee (A \wedge C)$. -/
  | a10 (A B C : ClassicalFormula V) :
      ClassicalDeMorganAxiom V (.conj A (.disj B C)) (.disj (.conj A B) (.conj A C))
  /-- De Morgan (conjunction forward): $\neg(A \wedge B) \vdash \neg A \vee \neg B$. -/
  | dmConjL (A B : ClassicalFormula V) :
      ClassicalDeMorganAxiom V (.neg (.conj A B)) (.disj (.neg A) (.neg B))
  /-- De Morgan (conjunction converse): $\neg A \vee \neg B \vdash \neg(A \wedge B)$. -/
  | dmConjR (A B : ClassicalFormula V) :
      ClassicalDeMorganAxiom V (.disj (.neg A) (.neg B)) (.neg (.conj A B))
  /-- De Morgan (disjunction forward): $\neg(A \vee B) \vdash \neg A \wedge \neg B$. -/
  | dmDisjL (A B : ClassicalFormula V) :
      ClassicalDeMorganAxiom V (.neg (.disj A B)) (.conj (.neg A) (.neg B))
  /-- De Morgan (disjunction converse): $\neg A \wedge \neg B \vdash \neg(A \vee B)$. -/
  | dmDisjR (A B : ClassicalFormula V) :
      ClassicalDeMorganAxiom V (.conj (.neg A) (.neg B)) (.neg (.disj A B))

/-- Derivation trees in the De Morgan classical system $C_{\mathrm{DM}}$. -/
inductive ClassicalDeMorganDeriv {V : Type*} :
    ClassicalFormula V → ClassicalFormula V → Type _
  /-- Axiom of $C_{\mathrm{DM}}$. -/
  | ax {A B : ClassicalFormula V} : ClassicalDeMorganAxiom V A B → ClassicalDeMorganDeriv A B
  /-- Cut: $A \vdash B, B \vdash C / A \vdash C$. -/
  | r1 {A B C : ClassicalFormula V} :
      ClassicalDeMorganDeriv A B → ClassicalDeMorganDeriv B C → ClassicalDeMorganDeriv A C
  /-- Conjunction introduction: $A \vdash B, A \vdash C / A \vdash B \wedge C$. -/
  | r2 {A B C : ClassicalFormula V} :
      ClassicalDeMorganDeriv A B → ClassicalDeMorganDeriv A C → ClassicalDeMorganDeriv A (.conj B C)
  /-- Disjunction elimination: $A \vdash C, B \vdash C / A \vee B \vdash C$. -/
  | r3 {A B C : ClassicalFormula V} :
      ClassicalDeMorganDeriv A C → ClassicalDeMorganDeriv B C → ClassicalDeMorganDeriv (.disj A B) C

namespace ClassicalFormula

/-- Provability $A \vdash_C B$ in the classical binary consequence system $C$. -/
def Provable {V : Type*} (A B : ClassicalFormula V) : Prop :=
  Nonempty (ClassicalDeriv A B)

lemma provable_def {V : Type*} (A B : ClassicalFormula V) :
    Provable A B ↔ Nonempty (ClassicalDeriv A B) := Iff.rfl

/-- Provability in the alternative De Morgan formulation $C_{\mathrm{DM}}$. -/
def DeMorganProvable {V : Type*} (A B : ClassicalFormula V) : Prop :=
  Nonempty (ClassicalDeMorganDeriv A B)

lemma deMorganProvable_def {V : Type*} (A B : ClassicalFormula V) :
    DeMorganProvable A B ↔ Nonempty (ClassicalDeMorganDeriv A B) := Iff.rfl

private lemma provable_refl {V : Type*} (A : ClassicalFormula V) : Provable A A :=
  ⟨.r1 (.ax (.dni A)) (.ax (.dne A))⟩

private lemma provable_r1 {V : Type*} {A B C : ClassicalFormula V}
    (h₁ : Provable A B) (h₂ : Provable B C) : Provable A C := by
  rcases h₁ with ⟨d₁⟩; rcases h₂ with ⟨d₂⟩; exact ⟨.r1 d₁ d₂⟩

private lemma provable_r2 {V : Type*} {A B C : ClassicalFormula V}
    (h₁ : Provable A B) (h₂ : Provable A C) : Provable A (.conj B C) := by
  rcases h₁ with ⟨d₁⟩; rcases h₂ with ⟨d₂⟩; exact ⟨.r2 d₁ d₂⟩

private lemma provable_r3 {V : Type*} {A B C : ClassicalFormula V}
    (h₁ : Provable A C) (h₂ : Provable B C) : Provable (.disj A B) C := by
  rcases h₁ with ⟨d₁⟩; rcases h₂ with ⟨d₂⟩; exact ⟨.r3 d₁ d₂⟩

private lemma provable_r4 {V : Type*} {A B : ClassicalFormula V}
    (h : Provable A B) : Provable (.neg B) (.neg A) := by
  rcases h with ⟨d⟩; exact ⟨.r4 d⟩

private lemma provable_conj_mono {V : Type*} {A A' B B' : ClassicalFormula V}
    (hA : Provable A A') (hB : Provable B B') : Provable (.conj A B) (.conj A' B') :=
  provable_r2 (provable_r1 ⟨.ax (.a1 A B)⟩ hA) (provable_r1 ⟨.ax (.a2 A B)⟩ hB)

private def deriv_lem {V : Type*} (A B : ClassicalFormula V) :
    ClassicalDeriv A (.disj B (.neg B)) :=
  let hB : ClassicalDeriv (.neg (.disj B (.neg B))) B :=
    .r1 (.r4 (.ax (.a3 B (.neg B)))) (.ax (.dne B))
  let hNB : ClassicalDeriv (.neg (.disj B (.neg B))) (.neg B) :=
    .r4 (.ax (.a4 B (.neg B)))
  let hbot : ClassicalDeriv (.neg (.disj B (.neg B))) (.neg A) :=
    .r1 (.r2 hB hNB) (.ax (.ecq B (.neg A)))
  .r1 (.ax (.dni A)) (.r1 (.r4 hbot) (.ax (.dne (.disj B (.neg B)))))

private lemma provable_lem {V : Type*} (A B : ClassicalFormula V) :
    Provable A (.disj B (.neg B)) :=
  ⟨deriv_lem A B⟩

private def deMorganDeriv_of_deriv {V : Type*} {A B : ClassicalFormula V} :
    ClassicalDeriv A B → ClassicalDeMorganDeriv A B
  | .ax (.a1 A B) => .ax (.a1 A B)
  | .ax (.a2 A B) => .ax (.a2 A B)
  | .ax (.a3 A B) => .ax (.a3 A B)
  | .ax (.a4 A B) => .ax (.a4 A B)
  | .ax (.dni A) => .ax (.dni A)
  | .ax (.dne A) => .ax (.dne A)
  | .ax (.ecq A B) => .ax (.ecq A B)
  | .ax (.a10 A B C) => .ax (.a10 A B C)
  | .r1 d₁ d₂ => .r1 (deMorganDeriv_of_deriv d₁) (deMorganDeriv_of_deriv d₂)
  | .r2 d₁ d₂ => .r2 (deMorganDeriv_of_deriv d₁) (deMorganDeriv_of_deriv d₂)
  | .r3 d₁ d₂ => .r3 (deMorganDeriv_of_deriv d₁) (deMorganDeriv_of_deriv d₂)
  | @ClassicalDeriv.r4 _ A B d =>
      let ih := deMorganDeriv_of_deriv d
      let hlem : ClassicalDeMorganDeriv (.neg B) (.conj (.neg B) (.disj A (.neg A))) :=
        .r2 (.r1 (.ax (.dni (.neg B))) (.ax (.dne (.neg B)))) (.ax (.lem (.neg B) A))
      let hleft : ClassicalDeMorganDeriv (.conj (.neg B) A) (.neg A) :=
        .r1 (.r2 (.r1 (.ax (.a2 (.neg B) A)) ih) (.ax (.a1 (.neg B) A))) (.ax (.ecq B (.neg A)))
      let hright : ClassicalDeMorganDeriv (.conj (.neg B) (.neg A)) (.neg A) :=
        .ax (.a2 (.neg B) (.neg A))
      .r1 hlem (.r1 (.ax (.a10 (.neg B) A (.neg A))) (.r3 hleft hright))

private def deriv_of_deMorganDeriv {V : Type*} {A B : ClassicalFormula V} :
    ClassicalDeMorganDeriv A B → ClassicalDeriv A B
  | .ax (.a1 A B) => .ax (.a1 A B)
  | .ax (.a2 A B) => .ax (.a2 A B)
  | .ax (.a3 A B) => .ax (.a3 A B)
  | .ax (.a4 A B) => .ax (.a4 A B)
  | .ax (.dni A) => .ax (.dni A)
  | .ax (.dne A) => .ax (.dne A)
  | .ax (.ecq A B) => .ax (.ecq A B)
  | .ax (.lem A B) => deriv_lem A B
  | .ax (.a10 A B C) => .ax (.a10 A B C)
  | .ax (.dmConjL A B) =>
      let hA : ClassicalDeriv (.neg (.disj (.neg A) (.neg B))) A :=
        .r1 (.r4 (.ax (.a4 (.neg A) (.neg B)))) (.ax (.dne A))
      let hB : ClassicalDeriv (.neg (.disj (.neg A) (.neg B))) B :=
        .r1 (.r4 (.ax (.a3 (.neg A) (.neg B)))) (.ax (.dne B))
      .r1 (.r4 (.r2 hA hB)) (.ax (.dne (.disj (.neg A) (.neg B))))
  | .ax (.dmConjR A B) => .r3 (.r4 (.ax (.a1 A B))) (.r4 (.ax (.a2 A B)))
  | .ax (.dmDisjL A B) => .r2 (.r4 (.ax (.a4 A B))) (.r4 (.ax (.a3 A B)))
  | .ax (.dmDisjR A B) =>
      let hA : ClassicalDeriv A (.neg (.conj (.neg A) (.neg B))) :=
        .r1 (.ax (.dni A)) (.r4 (.ax (.a1 (.neg A) (.neg B))))
      let hB : ClassicalDeriv B (.neg (.conj (.neg A) (.neg B))) :=
        .r1 (.ax (.dni B)) (.r4 (.ax (.a2 (.neg A) (.neg B))))
      .r1 (.ax (.dni (.conj (.neg A) (.neg B)))) (.r4 (.r3 hA hB))
  | .r1 d₁ d₂ => .r1 (deriv_of_deMorganDeriv d₁) (deriv_of_deMorganDeriv d₂)
  | .r2 d₁ d₂ => .r2 (deriv_of_deMorganDeriv d₁) (deriv_of_deMorganDeriv d₂)
  | .r3 d₁ d₂ => .r3 (deriv_of_deMorganDeriv d₁) (deriv_of_deMorganDeriv d₂)

/-- Equivalence between the contraposition formulation $C$ and the De Morgan formulation
$C_{\mathrm{DM}}$ of the classical binary consequence system. -/
theorem provable_iff_deMorganProvable {V : Type*} (A B : ClassicalFormula V) :
    Provable A B ↔ DeMorganProvable A B :=
  ⟨fun ⟨d⟩ ↦ ⟨deMorganDeriv_of_deriv d⟩, fun ⟨d⟩ ↦ ⟨deriv_of_deMorganDeriv d⟩⟩

private lemma evalAlg_le_of_deriv {V BAlg : Type*} [BooleanAlgebra BAlg] (v : V → BAlg)
    {A B : ClassicalFormula V} (d : ClassicalDeriv A B) : evalAlg v A ≤ evalAlg v B := by
  induction d with
  | ax h =>
      cases h with
      | a1 => exact inf_le_left
      | a2 => exact inf_le_right
      | a3 => exact le_sup_right
      | a4 => exact le_sup_left
      | dni => exact (compl_compl _).ge
      | dne => exact (compl_compl _).le
      | ecq => simp
      | a10 => exact (inf_sup_left _ _ _).le
  | r1 _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | r2 _ _ ih₁ ih₂ => exact le_inf ih₁ ih₂
  | r3 _ _ ih₁ ih₂ => exact sup_le ih₁ ih₂
  | r4 _ ih => exact compl_le_compl ih

/-- Soundness of the classical binary consequence system $C$ across arbitrary Boolean algebras. -/
theorem Provable.semConseqAlg {V : Type*} {A B : ClassicalFormula V} (h : Provable A B) :
    SemConseqAlg A B := by
  intro BAlg _ _ v hA
  rcases h with ⟨d⟩
  exact top_unique <| (hA ▸ le_top).trans (evalAlg_le_of_deriv v d)

/-- Soundness of $C$ with respect to two-valued Boolean consequence. -/
theorem Provable.semConseqBool {V : Type*} {A B : ClassicalFormula V} (h : Provable A B) :
    SemConseqBool A B := by
  intro v hA
  rw [evalBool_def] at hA ⊢
  change evalAlg v A = ⊤ at hA
  change evalAlg v B = ⊤
  rcases h with ⟨d⟩
  exact top_unique <| (hA ▸ le_top).trans (evalAlg_le_of_deriv v d)

/-- Soundness of $C$ with respect to four-valued $4\mathcal{Q}$ consequence. -/
theorem Provable.semConseq {V : Type*} {A B : ClassicalFormula V} (h : Provable A B) :
    SemConseq A B :=
  (semConseq_iff_semConseqBool A B).mpr h.semConseqBool

private inductive IsCFinConj {V : Type*} (Γ : Set (ClassicalFormula V)) :
    ClassicalFormula V → Prop
  | mem {A : ClassicalFormula V} : A ∈ Γ → IsCFinConj Γ A
  | conj {A B : ClassicalFormula V} :
      IsCFinConj Γ A → IsCFinConj Γ B → IsCFinConj Γ (.conj A B)

private def cSetProvable {V : Type*} (Γ : Set (ClassicalFormula V))
    (B : ClassicalFormula V) : Prop :=
  ∃ E : ClassicalFormula V, IsCFinConj Γ E ∧ Provable E B

private lemma cFinConj_insert {V : Type*} {Γ : Set (ClassicalFormula V)}
    (hne : Γ.Nonempty) (C : ClassicalFormula V) {X : ClassicalFormula V}
    (hX : IsCFinConj (insert C Γ) X) :
    ∃ E : ClassicalFormula V, IsCFinConj Γ E ∧ Provable (.conj E C) X := by
  induction hX with
  | @mem X hX =>
      rcases Set.mem_insert_iff.mp hX with rfl | hXΓ
      · rcases hne with ⟨A₀, hA₀⟩
        exact ⟨A₀, .mem hA₀, ⟨.ax (.a2 A₀ X)⟩⟩
      · exact ⟨X, .mem hXΓ, ⟨.ax (.a1 X C)⟩⟩
  | conj _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨E₁, hE₁, hd₁⟩
      rcases ih₂ with ⟨E₂, hE₂, hd₂⟩
      refine ⟨.conj E₁ E₂, .conj hE₁ hE₂, provable_r2 ?_ ?_⟩
      · exact provable_r1 (provable_conj_mono ⟨.ax (.a1 E₁ E₂)⟩ (provable_refl C)) hd₁
      · exact provable_r1 (provable_conj_mono ⟨.ax (.a2 E₁ E₂)⟩ (provable_refl C)) hd₂

private lemma cSetProvable_disj_elim {V : Type*} {Γ : Set (ClassicalFormula V)}
    {C D B : ClassicalFormula V} (hdisj : .disj C D ∈ Γ)
    (hC : cSetProvable (insert C Γ) B) (hD : cSetProvable (insert D Γ) B) :
    cSetProvable Γ B := by
  have hne : Γ.Nonempty := ⟨.disj C D, hdisj⟩
  rcases hC with ⟨X₁, hX₁, hX₁B⟩
  rcases cFinConj_insert hne C hX₁ with ⟨E₁, hE₁, hd₁⟩
  rcases hD with ⟨X₂, hX₂, hX₂B⟩
  rcases cFinConj_insert hne D hX₂ with ⟨E₂, hE₂, hd₂⟩
  refine ⟨.conj (.conj E₁ E₂) (.disj C D), .conj (.conj hE₁ hE₂) (.mem hdisj), ?_⟩
  have hc : Provable (.conj (.conj E₁ E₂) C) B :=
    provable_r1 (provable_r1 (provable_conj_mono ⟨.ax (.a1 E₁ E₂)⟩ (provable_refl C)) hd₁) hX₁B
  have hd : Provable (.conj (.conj E₁ E₂) D) B :=
    provable_r1 (provable_r1 (provable_conj_mono ⟨.ax (.a2 E₁ E₂)⟩ (provable_refl D)) hd₂) hX₂B
  exact provable_r1 ⟨.ax (.a10 (.conj E₁ E₂) C D)⟩ (provable_r3 hc hd)

/-- Completeness of the classical binary consequence system $C$ with respect to two-valued
Boolean consequence. -/
theorem completeness_of_semConseqBool {V : Type*} {A B : ClassicalFormula V}
    (h : SemConseqBool A B) : Provable A B := by
  by_contra hn
  let IsCTheory : Set (ClassicalFormula V) → Prop := fun α ↦
    (∀ {X Y}, X ∈ α → Y ∈ α → .conj X Y ∈ α) ∧ (∀ {X Y}, X ∈ α → Provable X Y → Y ∈ α)
  let S : Set (Set (ClassicalFormula V)) := { α | IsCTheory α ∧ A ∈ α ∧ B ∉ α }
  let α₀ : Set (ClassicalFormula V) := { C | Provable A C }
  have hα₀ : α₀ ∈ S := by
    refine ⟨⟨fun hX hY ↦ provable_r2 hX hY, fun hX hXY ↦ provable_r1 hX hXY⟩,
      provable_refl A, hn⟩
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hch ⟨α₁, hα₁c⟩
    refine ⟨⋃₀ c, ⟨⟨?_, ?_⟩, ?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rintro X Y ⟨α, hαc, hXα⟩ ⟨β, hβc, hYβ⟩
      rcases hch.total hαc hβc with hsub | hsub
      · exact ⟨β, hβc, (hcS hβc).1.1 (hsub hXα) hYβ⟩
      · exact ⟨α, hαc, (hcS hαc).1.1 hXα (hsub hYβ)⟩
    · rintro X Y ⟨α, hαc, hXα⟩ hXY
      exact ⟨α, hαc, (hcS hαc).1.2 hXα hXY⟩
    · exact ⟨α₁, hα₁c, (hcS hα₁c).2.1⟩
    · rintro ⟨α, hαc, hBα⟩
      exact (hcS hαc).2.2 hBα
  obtain ⟨α, -, hαmax⟩ := zorn_subset_nonempty S hchain α₀ hα₀
  have hαS := hαmax.prop
  have hfinConj_mem : ∀ {E}, IsCFinConj α E → E ∈ α := by
    intro E hE
    induction hE with
    | mem hm => exact hm
    | conj _ _ ih₁ ih₂ => exact hαS.1.1 ih₁ ih₂
  have hset_closed : ∀ {X}, cSetProvable α X → X ∈ α := by
    rintro X ⟨E, hE, hEX⟩
    exact hαS.1.2 (hfinConj_mem hE) hEX
  have hnot_mem_imp : ∀ {C}, C ∉ α → cSetProvable (insert C α) B := by
    intro C hC
    let β : Set (ClassicalFormula V) := { X | cSetProvable (insert C α) X }
    have hβ_theory : IsCTheory β := by
      refine ⟨?_, ?_⟩
      · rintro X Y ⟨E₁, hE₁, h₁⟩ ⟨E₂, hE₂, h₂⟩
        exact ⟨.conj E₁ E₂, .conj hE₁ hE₂, provable_conj_mono h₁ h₂⟩
      · rintro X Y ⟨E, hE, hEX⟩ hXY
        exact ⟨E, hE, provable_r1 hEX hXY⟩
    have hαβ : α ⊆ β := fun X hX ↦ ⟨X, .mem (Or.inr hX), provable_refl X⟩
    have hCβ : C ∈ β := ⟨C, .mem (Or.inl rfl), provable_refl C⟩
    by_contra hBβ
    have hβS : β ∈ S := ⟨hβ_theory, hαβ hαS.2.1, hBβ⟩
    exact hC (hαmax.eq_of_le hβS hαβ ▸ hCβ)
  have hprime : ∀ {C D}, .disj C D ∈ α → C ∈ α ∨ D ∈ α := by
    intro C D hdisj
    by_contra hnone
    rw [not_or] at hnone
    exact hαS.2.2 (hset_closed (cSetProvable_disj_elim hdisj (hnot_mem_imp hnone.1)
      (hnot_mem_imp hnone.2)))
  have hcnormal : ∀ C, C ∈ α ↔ .neg C ∉ α := by
    intro C
    constructor
    · intro hC hNC
      exact hαS.2.2 (hαS.1.2 (hαS.1.1 hC hNC) ⟨.ax (.ecq C B)⟩)
    · intro hNC
      have hlem : .disj C (.neg C) ∈ α := hαS.1.2 hαS.2.1 (provable_lem A C)
      exact (hprime hlem).resolve_right hNC
  let v : V → Bool := by classical exact fun p ↦ decide (.var p ∈ α)
  have heval : ∀ C, evalBool v C = true ↔ C ∈ α := by
    intro C
    induction C with
    | var p => simp [v]
    | conj X Y ihX ihY =>
        simp only [evalBool_conj, Bool.and_eq_true, ihX, ihY]
        exact ⟨fun ⟨hX, hY⟩ ↦ hαS.1.1 hX hY,
          fun hXY ↦ ⟨hαS.1.2 hXY ⟨.ax (.a1 X Y)⟩, hαS.1.2 hXY ⟨.ax (.a2 X Y)⟩⟩⟩
    | disj X Y ihX ihY =>
        simp only [evalBool_disj, Bool.or_eq_true, ihX, ihY]
        exact ⟨fun hXY ↦ hXY.elim (fun hX ↦ hαS.1.2 hX ⟨.ax (.a4 X Y)⟩)
            (fun hY ↦ hαS.1.2 hY ⟨.ax (.a3 X Y)⟩), hprime⟩
    | neg X ihX =>
        simp only [evalBool_neg, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ihX]
        exact (iff_not_comm.mp (hcnormal X)).symm
  have hA : evalBool v A = true := (heval A).mpr hαS.2.1
  have hB : evalBool v B = true := h v hA
  exact hαS.2.2 ((heval B).mp hB)

/-- Soundness and completeness of $C$ with respect to two-valued Boolean consequence. -/
theorem provable_iff_semConseqBool {V : Type*} (A B : ClassicalFormula V) :
    Provable A B ↔ SemConseqBool A B :=
  ⟨Provable.semConseqBool, completeness_of_semConseqBool⟩

/-- Soundness and completeness of $C$ with respect to four-valued $4\mathcal{Q}$ consequence. -/
theorem provable_iff_semConseq {V : Type*} (A B : ClassicalFormula V) :
    Provable A B ↔ SemConseq A B :=
  (provable_iff_semConseqBool A B).trans (semConseq_iff_semConseqBool A B).symm

/-- Equivalence of four-valued $4\mathcal{Q}$ consequence and arbitrary nontrivial Boolean
algebra consequence. -/
theorem semConseq_iff_semConseqAlg {V : Type*} (A B : ClassicalFormula V) :
    SemConseq A B ↔ SemConseqAlg A B := by
  constructor
  · intro h
    exact ((provable_iff_semConseq A B).mpr h).semConseqAlg
  · intro h v hv
    have h4Q : evalAlg (fun p ↦ (⟨v p⟩ : FourQ)) A = ⊤ := FourQ.ext hv
    exact congrArg FourQ.val (h FourQ (fun p ↦ ⟨v p⟩) h4Q)

end ClassicalFormula

end ClassicalCalculus

section TranslationAndEmbedding

namespace ClassicalFormula

/-- Syntactic translation $\Phi : \mathcal{LC} \to \mathcal{L}$ preserving variables,
conjunction, and disjunction while translating classical negation $\neg A$ as double cyclic
negation ${\sim}{\sim}\Phi(A)$. -/
def translate {V : Type*} : ClassicalFormula V → Formula V
  | .var p => .var p
  | .conj A B => .conj (translate A) (translate B)
  | .disj A B => .disj (translate A) (translate B)
  | .neg A => (translate A).iterNeg 2

@[simp, grind =] lemma translate_var {V : Type*} (p : V) :
    translate (.var p) = Formula.var p := rfl
@[simp, grind =] lemma translate_conj {V : Type*} (A B : ClassicalFormula V) :
    translate (.conj A B) = .conj (translate A) (translate B) := rfl
@[simp, grind =] lemma translate_disj {V : Type*} (A B : ClassicalFormula V) :
    translate (.disj A B) = .disj (translate A) (translate B) := rfl
@[simp, grind =] lemma translate_neg {V : Type*} (A : ClassicalFormula V) :
    translate (.neg A) = (translate A).iterNeg 2 := rfl

/-- The syntactic translation $\Phi : \mathcal{LC} \to \mathcal{L}$ is injective. -/
theorem translate_injective {V : Type*} :
    Function.Injective (translate : ClassicalFormula V → Formula V) := by
  intro A
  induction A with
  | var p =>
      intro B h
      cases B with
      | var q => simp_all
      | conj _ _ => simp at h
      | disj _ _ => simp at h
      | neg C => rw [translate_var, translate_neg, Formula.iterNeg_two] at h; cases h
  | conj A₁ A₂ ih₁ ih₂ =>
      intro B h
      cases B with
      | var _ => simp at h
      | conj B₁ B₂ =>
          simp only [translate_conj, Formula.conj.injEq] at h
          rw [ih₁ h.1, ih₂ h.2]
      | disj _ _ => simp at h
      | neg C => rw [translate_conj, translate_neg, Formula.iterNeg_two] at h; cases h
  | disj A₁ A₂ ih₁ ih₂ =>
      intro B h
      cases B with
      | var _ => simp at h
      | conj _ _ => simp at h
      | disj B₁ B₂ =>
          simp only [translate_disj, Formula.disj.injEq] at h
          rw [ih₁ h.1, ih₂ h.2]
      | neg C => rw [translate_disj, translate_neg, Formula.iterNeg_two] at h; cases h
  | neg A ih =>
      intro B h
      cases B with
      | var _ => rw [translate_neg, translate_var, Formula.iterNeg_two] at h; cases h
      | conj _ _ => rw [translate_neg, translate_conj, Formula.iterNeg_two] at h; cases h
      | disj _ _ => rw [translate_neg, translate_disj, Formula.iterNeg_two] at h; cases h
      | neg C =>
          rw [translate_neg, translate_neg, Formula.iterNeg_two, Formula.iterNeg_two] at h
          injection h with h'
          injection h' with h''
          rw [ih h'']

/-- Forward syntactic preservation along $\Phi$: every $C$-provable sequent $A \vdash_C B$
translates to an $L$-provable sequent $\Phi(A) \vdash_L \Phi(B)$ for both
$L \in \{\mathbf{CNL}_4^2, \mathbf{CNLL}_4^2\}$. -/
theorem Provable.translate {V : Type*} (L : CyclicLogic) {A B : ClassicalFormula V}
    (h : Provable A B) : Formula.Provable L A.translate B.translate := by
  rcases h with ⟨d⟩
  induction d with
  | ax hax =>
      cases hax with
      | a1 => exact .a1 L _ _
      | a2 => exact .a2 L _ _
      | a3 => exact .a3 L _ _
      | a4 => exact .a4 L _ _
      | dni =>
          rw [translate_neg, translate_neg, ← Formula.iterNeg_add 2 2]
          exact .a5 L _
      | dne =>
          rw [translate_neg, translate_neg, ← Formula.iterNeg_add 2 2]
          exact .a6 L _
      | ecq => exact .a9 L _ _
      | a10 => exact .a10 L _ _ _
  | r1 _ _ ih₁ ih₂ => exact .r1 ih₁ ih₂
  | r2 _ _ ih₁ ih₂ => exact .r2 ih₁ ih₂
  | r3 _ _ ih₁ ih₂ => exact .r3 ih₁ ih₂
  | r4 _ ih => exact .r4 ih

end ClassicalFormula

namespace FourVal

/-- Partial clockwise rotation $v^+$ on `FourVal`:
$\mathbf{T}, \mathbf{TU} \mapsto \mathbf{T}$ and $\mathbf{F}, \mathbf{FU} \mapsto \mathbf{F}$. -/
def rotCW : FourVal → FourVal
  | .t => .t | .tu => .t | .f => .f | .fu => .f

/-- Partial counter-clockwise rotation $v^-$ on `FourVal`:
$\mathbf{T}, \mathbf{FU} \mapsto \mathbf{T}$ and $\mathbf{TU}, \mathbf{F} \mapsto \mathbf{F}$. -/
def rotCCW : FourVal → FourVal
  | .t => .t | .tu => .f | .f => .f | .fu => .t

@[simp, grind =] lemma rotCW_t : rotCW .t = .t := rfl
@[simp, grind =] lemma rotCW_tu : rotCW .tu = .t := rfl
@[simp, grind =] lemma rotCW_f : rotCW .f = .f := rfl
@[simp, grind =] lemma rotCW_fu : rotCW .fu = .f := rfl

@[simp, grind =] lemma rotCCW_t : rotCCW .t = .t := rfl
@[simp, grind =] lemma rotCCW_tu : rotCCW .tu = .f := rfl
@[simp, grind =] lemma rotCCW_f : rotCCW .f = .f := rfl
@[simp, grind =] lemma rotCCW_fu : rotCCW .fu = .t := rfl

lemma rotCW_qInf (x y : FourVal) : (x.qInf y).rotCW = x.rotCW.qInf y.rotCW := by
  cases x <;> cases y <;> rfl

lemma rotCW_qSup (x y : FourVal) : (x.qSup y).rotCW = x.rotCW.qSup y.rotCW := by
  cases x <;> cases y <;> rfl

lemma rotCW_qCompl (x : FourVal) : x.qCompl.rotCW = x.rotCW.qCompl := by
  cases x <;> rfl

lemma rotCW_lqInf (x y : FourVal) : (x.lqInf y).rotCW = x.rotCW.lqInf y.rotCW := by
  cases x <;> cases y <;> rfl

lemma rotCW_lqSup (x y : FourVal) : (x.lqSup y).rotCW = x.rotCW.lqSup y.rotCW := by
  cases x <;> cases y <;> rfl

lemma rotCCW_qInf (x y : FourVal) : (x.qInf y).rotCCW = x.rotCCW.qInf y.rotCCW := by
  cases x <;> cases y <;> rfl

lemma rotCCW_qSup (x y : FourVal) : (x.qSup y).rotCCW = x.rotCCW.qSup y.rotCCW := by
  cases x <;> cases y <;> rfl

lemma rotCCW_qCompl (x : FourVal) : x.qCompl.rotCCW = x.rotCCW.qCompl := by
  cases x <;> rfl

end FourVal

/-- Exact equality between $4\mathcal{Q}$-classical evaluation $v_1(A)$ and $\mathbf{CNL}_4^2$
evaluation $v_2(\Phi(A))$ for all valuations $v$ and formulas $A \in \mathcal{LC}$. -/
theorem evalFourQ_eq_evalCNL_translate {V : Type*} (v : V → FourVal) (A : ClassicalFormula V) :
    ClassicalFormula.evalFourQ v A = Formula.evalCNL v A.translate := by
  induction A with
  | var p => rfl
  | conj A B ihA ihB => simp [ihA, ihB]
  | disj A B ihA ihB => simp [ihA, ihB]
  | neg A ihA =>
      rw [ClassicalFormula.evalFourQ_neg, ClassicalFormula.translate_neg, Formula.evalCNL_iterNeg,
        ihA, FourVal.cyclicNeg_two_eq_qCompl]

/-- Clockwise rotation $v^+$ commutes with classical evaluation in $4\mathcal{Q}$. -/
theorem evalFourQ_rotCW {V : Type*} (v : V → FourVal) (A : ClassicalFormula V) :
    ClassicalFormula.evalFourQ (FourVal.rotCW ∘ v) A =
      (ClassicalFormula.evalFourQ v A).rotCW := by
  induction A with
  | var p => rfl
  | conj A B ihA ihB => simp [ihA, ihB, FourVal.rotCW_qInf]
  | disj A B ihA ihB => simp [ihA, ihB, FourVal.rotCW_qSup]
  | neg A ihA => simp [ihA, FourVal.rotCW_qCompl]

/-- Clockwise rotation $v^+$ commutes with $\mathbf{CNL}_4^2$ evaluation along $\Phi$. -/
theorem evalCNL_translate_rotCW {V : Type*} (v : V → FourVal) (A : ClassicalFormula V) :
    Formula.evalCNL (FourVal.rotCW ∘ v) A.translate = (Formula.evalCNL v A.translate).rotCW := by
  rw [← evalFourQ_eq_evalCNL_translate, ← evalFourQ_eq_evalCNL_translate]
  exact evalFourQ_rotCW v A

/-- Counter-clockwise rotation $v^-$ commutes with classical evaluation in $4\mathcal{Q}$. -/
theorem evalFourQ_rotCCW {V : Type*} (v : V → FourVal) (A : ClassicalFormula V) :
    ClassicalFormula.evalFourQ (FourVal.rotCCW ∘ v) A =
      (ClassicalFormula.evalFourQ v A).rotCCW := by
  induction A with
  | var p => rfl
  | conj A B ihA ihB => simp [ihA, ihB, FourVal.rotCCW_qInf]
  | disj A B ihA ihB => simp [ihA, ihB, FourVal.rotCCW_qSup]
  | neg A ihA => simp [ihA, FourVal.rotCCW_qCompl]

/-- Counter-clockwise rotation $v^-$ commutes with $\mathbf{CNL}_4^2$ evaluation along $\Phi$. -/
theorem evalCNL_translate_rotCCW {V : Type*} (v : V → FourVal) (A : ClassicalFormula V) :
    Formula.evalCNL (FourVal.rotCCW ∘ v) A.translate =
      (Formula.evalCNL v A.translate).rotCCW := by
  rw [← evalFourQ_eq_evalCNL_translate, ← evalFourQ_eq_evalCNL_translate]
  exact evalFourQ_rotCCW v A

/-- Clockwise rotation $v^+$ commutes with $\mathbf{CNLL}_4^2$ evaluation along $\Phi$
(confirming the $v_3^+$ column of table `($\star$)` in the proof of Lemma 3.5). -/
theorem evalCNLL_translate_rotCW {V : Type*} (v : V → FourVal) (A : ClassicalFormula V) :
    Formula.evalCNLL (FourVal.rotCW ∘ v) A.translate =
      (Formula.evalCNLL v A.translate).rotCW := by
  induction A with
  | var p => rfl
  | conj A B ihA ihB => simp [ihA, ihB, FourVal.rotCW_lqInf]
  | disj A B ihA ihB => simp [ihA, ihB, FourVal.rotCW_lqSup]
  | neg A ihA =>
      rw [ClassicalFormula.translate_neg, Formula.evalCNLL_iterNeg,
        Formula.evalCNLL_iterNeg, ihA, FourVal.cyclicNeg_two_eq_qCompl,
        FourVal.cyclicNeg_two_eq_qCompl, FourVal.rotCW_qCompl]

/-- Counterexample showing that $v_1(A) = v_3(\Phi(A))$ fails for $\mathbf{CNLL}_4^2$:
for $A = p_0 \wedge p_1$ and $v(p_0) = \mathbf{TU}, v(p_1) = \mathbf{FU}$,
$v_1(A) = \mathbf{F} \neq \mathbf{FU} = v_3(\Phi(A))$. -/
theorem exists_not_evalFourQ_eq_evalCNLL_translate :
    ∃ (A : ClassicalFormula (Fin 2)) (v : Fin 2 → FourVal),
      ClassicalFormula.evalFourQ v A ≠ Formula.evalCNLL v A.translate := by
  refine ⟨.conj (.var 0) (.var 1), fun i ↦ if i = 0 then .tu else .fu, ?_⟩
  decide

/-- Counterexample showing that the $v_3^-$ column of table `($\star$)` fails for
$\mathbf{CNLL}_4^2$: for $A = p_0 \wedge p_1$ and $v(p_0) = \mathbf{TU}, v(p_1) = \mathbf{FU}$,
$v_3(\Phi(A)) = \mathbf{FU}$ (so the table predicts $v_3^-(\Phi(A)) = \mathbf{T}$), whereas
$v_3^-(\Phi(A)) = \mathbf{F}$. -/
theorem exists_not_rotCCW_evalCNLL_translate :
    ∃ (A : ClassicalFormula (Fin 2)) (v : Fin 2 → FourVal),
      Formula.evalCNLL (FourVal.rotCCW ∘ v) A.translate ≠
        (Formula.evalCNLL v A.translate).rotCCW := by
  refine ⟨.conj (.var 0) (.var 1), fun i ↦ if i = 0 then .tu else .fu, ?_⟩
  decide

/-- Repaired designated-value invariant linking $\mathbf{CNLL}_4^2$ and $4\mathcal{Q}$ classical
evaluations under $\Phi$: for every valuation $v$ and $A \in \mathcal{LC}$,
$v_3(\Phi(A)) \in \mathcal{D} \iff v_1(A) \in \mathcal{D}$. -/
theorem evalCNLL_translate_isDesignated_iff {V : Type*} (v : V → FourVal)
    (A : ClassicalFormula V) :
    (Formula.evalCNLL v A.translate).IsDesignated ↔
      (ClassicalFormula.evalFourQ v A).IsDesignated := by
  induction A with
  | var p => rfl
  | conj A B ihA ihB =>
      simp only [ClassicalFormula.translate_conj, Formula.evalCNLL_conj_isDesignated_iff,
        ClassicalFormula.evalFourQ_conj, FourVal.isDesignated_qInf_iff, ihA, ihB]
  | disj A B ihA ihB =>
      simp only [ClassicalFormula.translate_disj, Formula.evalCNLL_disj_isDesignated_iff,
        ClassicalFormula.evalFourQ_disj, FourVal.isDesignated_qSup_iff, ihA, ihB]
  | neg A ihA =>
      simp only [ClassicalFormula.translate_neg, Formula.evalCNLL_iterNeg,
        FourVal.isDesignated_cyclicNeg_two_iff, ClassicalFormula.evalFourQ_neg,
        ← FourVal.cyclicNeg_two_eq_qCompl, ihA]

/-- Equivalence of designated-value satisfaction between $\mathbf{CNL}_4^2$ and $\mathbf{CNLL}_4^2$
on the image of $\Phi$. -/
theorem evalCNLL_translate_isDesignated_iff_cnl {V : Type*} (v : V → FourVal)
    (A : ClassicalFormula V) :
    (Formula.evalCNLL v A.translate).IsDesignated ↔
      (Formula.evalCNL v A.translate).IsDesignated := by
  rw [evalCNLL_translate_isDesignated_iff, evalFourQ_eq_evalCNL_translate]

/-- Semantic embedding lemma (first equivalence):
$A \vDash_C B \iff \Phi(A) \vDash_{\mathbf{CNL}_4^2} \Phi(B)$. -/
theorem classical_semConseq_iff_cnl {V : Type*} (A B : ClassicalFormula V) :
    ClassicalFormula.SemConseq A B ↔ Formula.SemConseq .cnl A.translate B.translate := by
  rw [Formula.semConseq_cnl_iff]
  constructor
  · intro h v hvA
    rw [← evalFourQ_eq_evalCNL_translate] at hvA ⊢
    by_contra hvB
    have hcwA : ClassicalFormula.evalFourQ (FourVal.rotCW ∘ v) A = .t := by
      rw [evalFourQ_rotCW]
      cases hvalA : ClassicalFormula.evalFourQ v A <;> simp_all
    have hcwB : ClassicalFormula.evalFourQ (FourVal.rotCW ∘ v) B = .t := h _ hcwA
    rw [evalFourQ_rotCW] at hcwB
    cases hvalB : ClassicalFormula.evalFourQ v B <;> simp_all
  · intro h v hvA
    by_contra hvB
    have hcnlA : (Formula.evalCNL v A.translate).IsDesignated := by
      rw [← evalFourQ_eq_evalCNL_translate, hvA]; simp
    by_cases hdesB : (ClassicalFormula.evalFourQ v B).IsDesignated
    · have hccwA : (Formula.evalCNL (FourVal.rotCCW ∘ v) A.translate).IsDesignated := by
        rw [evalCNL_translate_rotCCW, ← evalFourQ_eq_evalCNL_translate, hvA]; simp
      have hccwB := h _ hccwA
      rw [evalCNL_translate_rotCCW, ← evalFourQ_eq_evalCNL_translate] at hccwB
      cases hvalB : ClassicalFormula.evalFourQ v B <;> simp_all
    · exact hdesB (by rw [evalFourQ_eq_evalCNL_translate]; exact h v hcnlA)

/-- Semantic embedding lemma (second equivalence):
$A \vDash_C B \iff \Phi(A) \vDash_{\mathbf{CNLL}_4^2} \Phi(B)$. -/
theorem classical_semConseq_iff_cnll {V : Type*} (A B : ClassicalFormula V) :
    ClassicalFormula.SemConseq A B ↔ Formula.SemConseq .cnll A.translate B.translate := by
  have hsem : Formula.SemConseq .cnl A.translate B.translate ↔
      Formula.SemConseq .cnll A.translate B.translate := by
    simp only [Formula.semConseq_cnl_iff, Formula.semConseq_cnll_iff,
      evalCNLL_translate_isDesignated_iff_cnl]
  exact (classical_semConseq_iff_cnl A B).trans hsem

/-- Combined semantic embedding lemma and corollary:
$A \vDash_C B \iff \Phi(A) \vDash_{\mathbf{CNL}_4^2} \Phi(B)$ and
$\Phi(A) \vDash_{\mathbf{CNL}_4^2} \Phi(B) \iff \Phi(A) \vDash_{\mathbf{CNLL}_4^2} \Phi(B)$. -/
theorem classical_semConseq_iff_cnl_and_cnll {V : Type*} (A B : ClassicalFormula V) :
    (ClassicalFormula.SemConseq A B ↔ Formula.SemConseq .cnl A.translate B.translate) ∧
      (Formula.SemConseq .cnl A.translate B.translate ↔
        Formula.SemConseq .cnll A.translate B.translate) :=
  ⟨classical_semConseq_iff_cnl A B,
    (classical_semConseq_iff_cnl A B).symm.trans (classical_semConseq_iff_cnll A B)⟩

/-- Non-vacuity witness for classical provability and its $\Phi$-translation:
$p_0 \wedge p_1 \vdash_C p_0$. -/
theorem exists_classical_provable :
    ∃ A B : ClassicalFormula (Fin 2), ClassicalFormula.Provable A B :=
  ⟨.conj (.var 0) (.var 1), .var 0, ⟨.ax (.a1 (.var 0) (.var 1))⟩⟩

/-- Non-tautology witness for classical semantic consequence: $p_0 \not\vDash_C p_1$. -/
theorem exists_not_classical_semConseq :
    ∃ A B : ClassicalFormula (Fin 2), ¬ClassicalFormula.SemConseq A B := by
  refine ⟨.var 0, .var 1, fun h ↦ ?_⟩
  have h1 := h (fun i ↦ if i = 0 then .t else .f) rfl
  cases h1

end TranslationAndEmbedding

end Papers.arxiv_2204_06733
