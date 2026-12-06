module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, Pietro Vigiani, "Relevant
   Reasoners in a Classical World", arXiv:2206.03109 (v1), https://arxiv.org/abs/2206.03109.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03109.RelevantSoundness
public import Papers.arxiv_2206_03109.WorldFrames
public import Papers.arxiv_2206_03109.PlusPreservation

/-!
# Hilbert Calculi, Soundness, and Relevant Reasoning for Classical Epistemic Logics `CL`

Hilbert-style axiom systems `HilbertCL C` for classical epistemic extensions `CL` of bimodal
relevant logics `L`, Kalmár truth-table completeness of the classical propositional fragment,
substitution `W`-models, soundness of `HilbertCL C` over `W`-frames satisfying the C-variants of
`C`, embedding of `⊢_L` into `⊢_CL □_L` and `⊢_CL`, closure under the relevant reasoning
meta-rule `(RR)`, and concrete `W`-models establishing universal consistency, sharpness of
`(Nec)`-freeness, and avoidance of logical omniscience (`(CR)` and `(Nec)`).

## Main declarations

- `Papers.arxiv_2206_03109.IsAxiomCPC`, `Papers.arxiv_2206_03109.HilbertCL`: classical
  propositional axioms and Hilbert derivability `⊢_CL φ` with `□_L`-lifted `L`-rules and the
  Bridge Rule `(BR)`.
- `Papers.arxiv_2206_03109.evalClassical`, `Papers.arxiv_2206_03109.IsClassicalTautology`,
  `Papers.arxiv_2206_03109.hilbertCL_of_isClassicalTautology`,
  `Papers.arxiv_2206_03109.hilbertCL_imp_imp_iff_and_imp`: truth-table evaluation, Kalmár
  completeness of the `CPC` fragment inside `HilbertCL C`, and classical exportation/importation.
- `Papers.arxiv_2206_03109.WModel.substModel`, `Papers.arxiv_2206_03109.ValidCL`,
  `Papers.arxiv_2206_03109.hilbertCL_sound`, `Papers.arxiv_2206_03109.validCL_of_hilbertCL`:
  valuation pullbacks on `W`-models, semantic validity over `W`-frames, and soundness of `CL`.
- `Papers.arxiv_2206_03109.not_validCL_boxL_boxDPaperAxiom`,
  `Papers.arxiv_2206_03109.not_hilbertCL_var`: `W`-model counterexample for `□_L(□¬p → ¬□p)`
  under `(□D)` alone and universal consistency of `HilbertCL C`.
- `Papers.arxiv_2206_03109.hilbertCL_boxL_of_hilbertL`,
  `Papers.arxiv_2206_03109.hilbertCL_of_hilbertL_no_nec`,
  `Papers.arxiv_2206_03109.hilbertCL_relevant_reasoning`: `□_L`-embedding of `HilbertL`,
  direct theorem inclusion without `(Nec)`, and the relevant reasoning meta-rule `(RR)`.
- `Papers.arxiv_2206_03109.hilbertCL_imp_weakening_and_not_hilbertL_rmC`,
  `Papers.arxiv_2206_03109.hilbertCL_imp_weakening_and_not_hilbertL`,
  `Papers.arxiv_2206_03109.hilbertL_and_not_hilbertCL_of_condNec`,
  `Papers.arxiv_2206_03109.not_hilbertCL_cr_rmC`,
  `Papers.arxiv_2206_03109.not_hilbertCL_nec_rmC`,
  `Papers.arxiv_2206_03109.not_hilbertCL_nec`: non-converse, `(Nec)` sharpness, and
  non-omniscience witnesses in `CL`.

## Source correspondence

Corresponds to Section 3 (`main.tex:267, 287`), Footnote 4 (`main.tex:414`), and Section 5
(`main.tex:399–456`) of `arXiv:2206.03109v1`:
- Section 3, Footnote 2 (`main.tex:267`): `hilbertCL_imp_imp_iff_and_imp`.
- Definition 5.1 (`main.tex:399–407`): `IsAxiomCPC`, `HilbertCL`.
- Lemma 5.2 (`main.tex:410–421`): `hilbertCL_sound`, `validCL_of_hilbertCL`.
- Footnote 4 (`main.tex:414`): `not_validCL_boxL_boxDPaperAxiom`.
- Lemma 5.3 (`main.tex:423–428`, forward direction):
  `hilbertCL_boxL_of_hilbertL`, `hilbertCL_imp_of_hilbertL_imp`.
- Proposition 5.4(1) & non-converse (`main.tex:434–445`): `hilbertCL_of_hilbertL_no_nec`,
  `hilbertCL_imp_weakening_and_not_hilbertL_rmC`, `hilbertL_and_not_hilbertCL_of_condNec`.
- Proposition 5.5 (`main.tex:447–456`, `(RR)`): `hilbertCL_relevant_reasoning`.
- Section 3 (`main.tex:287`): `not_hilbertCL_cr_rmC`, `not_hilbertCL_nec_rmC`,
  `not_hilbertCL_nec`.
-/

public section

namespace Papers.arxiv_2206_03109

universe u

/-! ### Classical Propositional Axioms and Hilbert Calculus `⊢_CL` -/

section HilbertCLSystem

variable {Pr : Type u} [Infinite Pr]

/-- Standard ten-axiom presentation of classical propositional logic `CPC` over `pVar0`, `pVar1`,
and `pVar2`. -/
def IsAxiomCPC (φ : Formula Pr) : Prop :=
  let p : Formula Pr := .var pVar0
  let q : Formula Pr := .var pVar1
  let r : Formula Pr := .var pVar2
  φ = .imp p (.imp q p) ∨ φ = .imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)) ∨
  φ = .imp (.and p q) p ∨ φ = .imp (.and p q) q ∨ φ = .imp p (.imp q (.and p q)) ∨
  φ = .imp p (.or p q) ∨ φ = .imp q (.or p q) ∨
  φ = .imp (.imp p r) (.imp (.imp q r) (.imp (.or p q) r)) ∨
  φ = .imp (.imp p q) (.imp (.imp p (.neg q)) (.neg p)) ∨ φ = .imp (.neg (.neg p)) p

/-- Definitional unfolding of `IsAxiomCPC`. -/
lemma isAxiomCPC_def (φ : Formula Pr) :
    IsAxiomCPC φ =
      (let p : Formula Pr := .var pVar0
       let q : Formula Pr := .var pVar1
       let r : Formula Pr := .var pVar2
       φ = .imp p (.imp q p) ∨ φ = .imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)) ∨
       φ = .imp (.and p q) p ∨ φ = .imp (.and p q) q ∨ φ = .imp p (.imp q (.and p q)) ∨
       φ = .imp p (.or p q) ∨ φ = .imp q (.or p q) ∨
       φ = .imp (.imp p r) (.imp (.imp q r) (.imp (.or p q) r)) ∨
       φ = .imp (.imp p q) (.imp (.imp p (.neg q)) (.neg p)) ∨
       φ = .imp (.neg (.neg p)) p) := by rfl

/-- Characterization of `IsAxiomCPC`. -/
@[simp, grind =] lemma isAxiomCPC_iff (φ : Formula Pr) :
    IsAxiomCPC φ ↔
      (let p : Formula Pr := .var pVar0
       let q : Formula Pr := .var pVar1
       let r : Formula Pr := .var pVar2
       φ = .imp p (.imp q p) ∨ φ = .imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)) ∨
       φ = .imp (.and p q) p ∨ φ = .imp (.and p q) q ∨ φ = .imp p (.imp q (.and p q)) ∨
       φ = .imp p (.or p q) ∨ φ = .imp q (.or p q) ∨
       φ = .imp (.imp p r) (.imp (.imp q r) (.imp (.or p q) r)) ∨
       φ = .imp (.imp p q) (.imp (.imp p (.neg q)) (.neg p)) ∨
       φ = .imp (.neg (.neg p)) p) := by rfl

/-- Hilbert-style proof system `HilbertCL C` (`⊢_CL φ`) combining `CPC`, `□_L`-prefixed axioms
and rules of `HilbertL C`, uniform substitution, modus ponens, and the Bridge Rule `(BR)`. -/
inductive HilbertCL (C : Set Condition) : Formula Pr → Prop
  /-- Axiom of classical propositional logic `CPC`. -/
  | cpc {φ : Formula Pr} : IsAxiomCPC φ → HilbertCL C φ
  /-- `□_L`-prefixed base axiom of `BM.C`. -/
  | boxLBase {φ : Formula Pr} : IsBaseAxiomL φ → HilbertCL C (.boxL φ)
  /-- `□_L`-prefixed modular condition axiom for `c ∈ C`. -/
  | boxLCond {c : Condition} {φ : Formula Pr} :
      c ∈ C → condAxiom c = some φ → HilbertCL C (.boxL φ)
  /-- Uniform substitution rule `(US)`. -/
  | us {φ : Formula Pr} (σ : Pr → Formula Pr) : HilbertCL C φ → HilbertCL C (φ.subst σ)
  /-- Modus ponens `(MP)`. -/
  | mp {φ ψ : Formula Pr} : HilbertCL C (.imp φ ψ) → HilbertCL C φ → HilbertCL C ψ
  /-- `□_L`-lifted modus ponens. -/
  | boxLMp {φ ψ : Formula Pr} :
      HilbertCL C (.boxL (.imp φ ψ)) → HilbertCL C (.boxL φ) → HilbertCL C (.boxL ψ)
  /-- `□_L`-lifted adjunction. -/
  | boxLAdj {φ ψ : Formula Pr} :
      HilbertCL C (.boxL φ) → HilbertCL C (.boxL ψ) → HilbertCL C (.boxL (.and φ ψ))
  /-- `□_L`-lifted affixing. -/
  | boxLAff {φ' φ ψ ψ' : Formula Pr} :
      HilbertCL C (.boxL (.imp φ' φ)) → HilbertCL C (.boxL (.imp ψ ψ')) →
        HilbertCL C (.boxL (.imp (.imp φ ψ) (.imp φ' ψ')))
  /-- `□_L`-lifted contraposition. -/
  | boxLCon {φ ψ : Formula Pr} :
      HilbertCL C (.boxL (.imp φ ψ)) → HilbertCL C (.boxL (.imp (.neg ψ) (.neg φ)))
  /-- `□_L`-lifted monotonicity of `□_L`. -/
  | boxLBoxLMon {φ ψ : Formula Pr} :
      HilbertCL C (.boxL (.imp φ ψ)) → HilbertCL C (.boxL (.imp (.boxL φ) (.boxL ψ)))
  /-- `□_L`-lifted monotonicity of `□`. -/
  | boxLBoxMon {φ ψ : Formula Pr} :
      HilbertCL C (.boxL (.imp φ ψ)) → HilbertCL C (.boxL (.imp (.box φ) (.box ψ)))
  /-- `□_L`-lifted rule `(ER)` when `.condER ∈ C`. -/
  | boxLEr {φ ψ : Formula Pr} :
      .condER ∈ C → HilbertCL C (.boxL φ) → HilbertCL C (.boxL (.imp (.imp φ ψ) ψ))
  /-- `□_L`-lifted necessitation rule `(Nec)` when `.condNec ∈ C`. -/
  | boxLNec {φ : Formula Pr} :
      .condNec ∈ C → HilbertCL C (.boxL φ) → HilbertCL C (.boxL (.box φ))
  /-- Bridge Rule `(BR)`: from `⊢_CL □_L(φ → ψ)` infer `⊢_CL φ → ψ`. -/
  | bridge {φ ψ : Formula Pr} : HilbertCL C (.boxL (.imp φ ψ)) → HilbertCL C (.imp φ ψ)

end HilbertCLSystem

/-! ### Truth-Table Tautologies, Kalmár Completeness, and `CPC` Combinators -/

section ClassicalValuation

/-- Truth-functional evaluation of boolean connectives, treating variables and modal subformulas
`□ψ`, `□_L ψ` as boolean atoms supplied by `v : Formula Pr → Bool`. -/
def evalClassical {Pr : Type*} (v : Formula Pr → Bool) : Formula Pr → Bool
  | .var p => v (.var p)
  | .and φ ψ => evalClassical v φ && evalClassical v ψ
  | .or φ ψ => evalClassical v φ || evalClassical v ψ
  | .imp φ ψ => (!evalClassical v φ) || evalClassical v ψ
  | .neg φ => !evalClassical v φ
  | .box φ => v (.box φ)
  | .boxL φ => v (.boxL φ)

/-- Evaluation of `evalClassical` on propositional variables. -/
@[simp, grind =] lemma evalClassical_var {Pr : Type*} (v : Formula Pr → Bool) (p : Pr) :
    evalClassical v (.var p) = v (.var p) := by rfl

/-- Evaluation of `evalClassical` on conjunctions. -/
@[simp, grind =] lemma evalClassical_and {Pr : Type*} (v : Formula Pr → Bool) (φ ψ : Formula Pr) :
    evalClassical v (.and φ ψ) = (evalClassical v φ && evalClassical v ψ) := by rfl

/-- Evaluation of `evalClassical` on disjunctions. -/
@[simp, grind =] lemma evalClassical_or {Pr : Type*} (v : Formula Pr → Bool) (φ ψ : Formula Pr) :
    evalClassical v (.or φ ψ) = (evalClassical v φ || evalClassical v ψ) := by rfl

/-- Evaluation of `evalClassical` on implications. -/
@[simp, grind =] lemma evalClassical_imp {Pr : Type*} (v : Formula Pr → Bool) (φ ψ : Formula Pr) :
    evalClassical v (.imp φ ψ) = ((!evalClassical v φ) || evalClassical v ψ) := by rfl

/-- Evaluation of `evalClassical` on negations. -/
@[simp, grind =] lemma evalClassical_neg {Pr : Type*} (v : Formula Pr → Bool) (φ : Formula Pr) :
    evalClassical v (.neg φ) = !evalClassical v φ := by rfl

/-- Evaluation of `evalClassical` on `box` formulas. -/
@[simp, grind =] lemma evalClassical_box {Pr : Type*} (v : Formula Pr → Bool) (φ : Formula Pr) :
    evalClassical v (.box φ) = v (.box φ) := by rfl

/-- Evaluation of `evalClassical` on `boxL` formulas. -/
@[simp, grind =] lemma evalClassical_boxL {Pr : Type*} (v : Formula Pr → Bool) (φ : Formula Pr) :
    evalClassical v (.boxL φ) = v (.boxL φ) := by rfl

/-- A formula is a classical truth-table tautology if it evaluates to `true` under every boolean
assignment to atomic and modal subformulas. -/
def IsClassicalTautology {Pr : Type*} (φ : Formula Pr) : Prop :=
  ∀ v : Formula Pr → Bool, evalClassical v φ = true

/-- Definitional unfolding of `IsClassicalTautology`. -/
lemma isClassicalTautology_def {Pr : Type*} (φ : Formula Pr) :
    IsClassicalTautology φ = (∀ v : Formula Pr → Bool, evalClassical v φ = true) := by rfl

/-- Characterization of `IsClassicalTautology`. -/
@[simp, grind =] lemma isClassicalTautology_iff {Pr : Type*} (φ : Formula Pr) :
    IsClassicalTautology φ ↔ ∀ v : Formula Pr → Bool, evalClassical v φ = true := by rfl

end ClassicalValuation

section KalmarCompleteness

variable {Pr : Type u} [Infinite Pr]

private noncomputable def cp0 : Formula Pr := .var pVar0
private noncomputable def cp1 : Formula Pr := .var pVar1
private noncomputable def cp2 : Formula Pr := .var pVar2

private lemma cpc_subst3 {C : Set Condition} (φ ψ χ ax : Formula Pr) (hax : IsAxiomCPC ax) :
    HilbertCL C (ax.subst (subst3 φ ψ χ)) :=
  HilbertCL.us (subst3 φ ψ χ) (HilbertCL.cpc hax)

private lemma cpc_k {C : Set Condition} (φ ψ : Formula Pr) : HilbertCL C (.imp φ (.imp ψ φ)) := by
  simpa [cp0, cp1] using cpc_subst3 (C := C) φ ψ ψ (.imp cp0 (.imp cp1 cp0)) (by simp [cp0, cp1])

private lemma cpc_s {C : Set Condition} (φ ψ χ : Formula Pr) :
    HilbertCL C (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ))) := by
  simpa [cp0, cp1, cp2] using cpc_subst3 (C := C) φ ψ χ
    (.imp (.imp cp0 (.imp cp1 cp2)) (.imp (.imp cp0 cp1) (.imp cp0 cp2)))
    (by simp [cp0, cp1, cp2])

private lemma cpc_and_left {C : Set Condition} (φ ψ : Formula Pr) :
    HilbertCL C (.imp (.and φ ψ) φ) := by
  simpa [cp0, cp1] using cpc_subst3 (C := C) φ ψ ψ (.imp (.and cp0 cp1) cp0) (by simp [cp0, cp1])

private lemma cpc_and_right {C : Set Condition} (φ ψ : Formula Pr) :
    HilbertCL C (.imp (.and φ ψ) ψ) := by
  simpa [cp0, cp1] using cpc_subst3 (C := C) φ ψ ψ (.imp (.and cp0 cp1) cp1) (by simp [cp0, cp1])

private lemma cpc_and_intro {C : Set Condition} (φ ψ : Formula Pr) :
    HilbertCL C (.imp φ (.imp ψ (.and φ ψ))) := by
  simpa [cp0, cp1] using cpc_subst3 (C := C) φ ψ ψ (.imp cp0 (.imp cp1 (.and cp0 cp1)))
    (by simp [cp0, cp1])

private lemma cpc_or_left {C : Set Condition} (φ ψ : Formula Pr) :
    HilbertCL C (.imp φ (.or φ ψ)) := by
  simpa [cp0, cp1] using cpc_subst3 (C := C) φ ψ ψ (.imp cp0 (.or cp0 cp1)) (by simp [cp0, cp1])

private lemma cpc_or_right {C : Set Condition} (φ ψ : Formula Pr) :
    HilbertCL C (.imp ψ (.or φ ψ)) := by
  simpa [cp0, cp1] using cpc_subst3 (C := C) φ ψ ψ (.imp cp1 (.or cp0 cp1)) (by simp [cp0, cp1])

private lemma cpc_or_elim {C : Set Condition} (φ ψ χ : Formula Pr) :
    HilbertCL C (.imp (.imp φ χ) (.imp (.imp ψ χ) (.imp (.or φ ψ) χ))) := by
  simpa [cp0, cp1, cp2] using cpc_subst3 (C := C) φ ψ χ
    (.imp (.imp cp0 cp2) (.imp (.imp cp1 cp2) (.imp (.or cp0 cp1) cp2))) (by simp [cp0, cp1, cp2])

private lemma cpc_neg_intro {C : Set Condition} (φ ψ : Formula Pr) :
    HilbertCL C (.imp (.imp φ ψ) (.imp (.imp φ (.neg ψ)) (.neg φ))) := by
  simpa [cp0, cp1] using cpc_subst3 (C := C) φ ψ ψ
    (.imp (.imp cp0 cp1) (.imp (.imp cp0 (.neg cp1)) (.neg cp0))) (by simp [cp0, cp1])

private lemma cpc_dne {C : Set Condition} (φ : Formula Pr) :
    HilbertCL C (.imp (.neg (.neg φ)) φ) := by
  simpa [cp0] using cpc_subst3 (C := C) φ φ φ (.imp (.neg (.neg cp0)) cp0) (by simp [cp0])

/-- Reflexivity of implication `⊢_CL φ → φ`. -/
theorem hilbertCL_imp_refl (C : Set Condition) (φ : Formula Pr) : HilbertCL C (.imp φ φ) :=
  HilbertCL.mp (HilbertCL.mp (cpc_s φ (.imp φ φ) φ) (cpc_k φ (.imp φ φ))) (cpc_k φ φ)

private inductive CtxProve (C : Set Condition) (Γ : List (Formula Pr)) : Formula Pr → Prop
  | ax {φ : Formula Pr} : HilbertCL C φ → CtxProve C Γ φ
  | hyp {φ : Formula Pr} : φ ∈ Γ → CtxProve C Γ φ
  | mp {φ ψ : Formula Pr} : CtxProve C Γ (.imp φ ψ) → CtxProve C Γ φ → CtxProve C Γ ψ

private lemma ctxProve_mono {C : Set Condition} {Γ Δ : List (Formula Pr)} {φ : Formula Pr}
    (hsub : ∀ χ ∈ Γ, χ ∈ Δ) (h : CtxProve C Γ φ) : CtxProve C Δ φ := by
  induction h with
  | ax hφ => exact CtxProve.ax hφ
  | hyp hmem => exact CtxProve.hyp (hsub _ hmem)
  | mp _ _ ih1 ih2 => exact CtxProve.mp ih1 ih2

private lemma ctxProve_deduction {C : Set Condition} {Γ : List (Formula Pr)} {α ψ : Formula Pr}
    (h : CtxProve C (α :: Γ) ψ) : CtxProve C Γ (.imp α ψ) := by
  induction h with
  | ax hφ => exact CtxProve.mp (CtxProve.ax (cpc_k _ α)) (CtxProve.ax hφ)
  | hyp hmem =>
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact CtxProve.ax (hilbertCL_imp_refl C _)
    · exact CtxProve.mp (CtxProve.ax (cpc_k _ α)) (CtxProve.hyp hmem')
  | mp _ _ ih1 ih2 => exact CtxProve.mp (CtxProve.mp (CtxProve.ax (cpc_s α _ _)) ih1) ih2

private lemma hilbertCL_of_ctxProve_nil {C : Set Condition} {φ : Formula Pr}
    (h : CtxProve C [] φ) : HilbertCL C φ := by
  induction h with
  | ax hφ => exact hφ
  | hyp hmem => nomatch hmem
  | mp _ _ ih1 ih2 => exact HilbertCL.mp ih1 ih2

private lemma ctxProve_contrapos {C : Set Condition} {Γ : List (Formula Pr)} {α β : Formula Pr}
    (h1 : CtxProve C Γ (.imp α β)) (h2 : CtxProve C Γ (.neg β)) : CtxProve C Γ (.neg α) :=
  CtxProve.mp (CtxProve.mp (CtxProve.ax (cpc_neg_intro α β)) h1)
    (CtxProve.mp (CtxProve.ax (cpc_k (.neg β) α)) h2)

private lemma ctxProve_exfalso {C : Set Condition} {Γ : List (Formula Pr)} {α β : Formula Pr}
    (h1 : CtxProve C Γ α) (h2 : CtxProve C Γ (.neg α)) : CtxProve C Γ β :=
  CtxProve.mp (CtxProve.ax (cpc_dne β))
    (CtxProve.mp (CtxProve.mp (CtxProve.ax (cpc_neg_intro (.neg β) α))
      (ctxProve_deduction (ctxProve_mono (fun _ hx => List.mem_cons_of_mem _ hx) h1)))
      (ctxProve_deduction (ctxProve_mono (fun _ hx => List.mem_cons_of_mem _ hx) h2)))

private lemma ctxProve_dni {C : Set Condition} {Γ : List (Formula Pr)} {α : Formula Pr}
    (h : CtxProve C Γ α) : CtxProve C Γ (.neg (.neg α)) :=
  CtxProve.mp (CtxProve.mp (CtxProve.ax (cpc_neg_intro (.neg α) α))
    (CtxProve.mp (CtxProve.ax (cpc_k α (.neg α))) h))
    (CtxProve.ax (hilbertCL_imp_refl C (.neg α)))

private lemma ctxProve_cases {C : Set Condition} {Γ : List (Formula Pr)} {α ψ : Formula Pr}
    (hpos : CtxProve C (α :: Γ) ψ) (hneg : CtxProve C (.neg α :: Γ) ψ) : CtxProve C Γ ψ := by
  have hp : CtxProve C (.neg ψ :: Γ) (.imp α ψ) :=
    ctxProve_mono (fun _ hx => List.mem_cons_of_mem _ hx) (ctxProve_deduction hpos)
  have hn : CtxProve C (.neg ψ :: Γ) (.imp (.neg α) ψ) :=
    ctxProve_mono (fun _ hx => List.mem_cons_of_mem _ hx) (ctxProve_deduction hneg)
  have hψ : CtxProve C (.neg ψ :: Γ) ψ :=
    CtxProve.mp hn (ctxProve_contrapos hp (CtxProve.hyp List.mem_cons_self))
  exact CtxProve.mp (CtxProve.ax (cpc_dne ψ))
    (CtxProve.mp (CtxProve.mp (CtxProve.ax (cpc_neg_intro (.neg ψ) ψ)) (ctxProve_deduction hψ))
      (CtxProve.ax (hilbertCL_imp_refl C (.neg ψ))))

private def boolAtoms : Formula Pr → List (Formula Pr)
  | .var p => [.var p]
  | .and α β | .or α β | .imp α β => boolAtoms α ++ boolAtoms β
  | .neg α => boolAtoms α
  | .box α => [.box α]
  | .boxL α => [.boxL α]

private def litOf (v : Formula Pr → Bool) (a : Formula Pr) : Formula Pr :=
  if v a then a else .neg a

private lemma ctxProve_of_evalClassical {C : Set Condition} (φ : Formula Pr)
    (v : Formula Pr → Bool) {Γ : List (Formula Pr)}
    (hlit : ∀ a ∈ boolAtoms φ, litOf v a ∈ Γ) :
    (evalClassical v φ = true → CtxProve C Γ φ) ∧
    (evalClassical v φ = false → CtxProve C Γ (.neg φ)) := by
  induction φ with
  | var p =>
    have hm := hlit (.var p) List.mem_cons_self
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      (simp only [evalClassical_var] at h
       simp only [litOf, h, ↓reduceIte, Bool.false_eq_true] at hm
       exact CtxProve.hyp hm)
  | box α =>
    have hm := hlit (.box α) List.mem_cons_self
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      (simp only [evalClassical_box] at h
       simp only [litOf, h, ↓reduceIte, Bool.false_eq_true] at hm
       exact CtxProve.hyp hm)
  | boxL α =>
    have hm := hlit (.boxL α) List.mem_cons_self
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      (simp only [evalClassical_boxL] at h
       simp only [litOf, h, ↓reduceIte, Bool.false_eq_true] at hm
       exact CtxProve.hyp hm)
  | neg α ih =>
    obtain ⟨ihT, ihF⟩ := ih hlit
    exact ⟨fun h => ihF (by simpa using h), fun h => ctxProve_dni (ihT (by simpa using h))⟩
  | and α β ihα ihβ =>
    obtain ⟨ihαT, ihαF⟩ := ihα (fun a ha => hlit a (List.mem_append_left _ ha))
    obtain ⟨ihβT, ihβF⟩ := ihβ (fun a ha => hlit a (List.mem_append_right _ ha))
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [evalClassical_and, Bool.and_eq_true] at h
      exact CtxProve.mp (CtxProve.mp (CtxProve.ax (cpc_and_intro α β)) (ihαT h.1)) (ihβT h.2)
    · simp only [evalClassical_and, Bool.and_eq_false_imp] at h
      by_cases hα : evalClassical v α = true
      · exact ctxProve_contrapos (CtxProve.ax (cpc_and_right α β)) (ihβF (h hα))
      · rw [Bool.not_eq_true] at hα
        exact ctxProve_contrapos (CtxProve.ax (cpc_and_left α β)) (ihαF hα)
  | or α β ihα ihβ =>
    obtain ⟨ihαT, ihαF⟩ := ihα (fun a ha => hlit a (List.mem_append_left _ ha))
    obtain ⟨ihβT, ihβF⟩ := ihβ (fun a ha => hlit a (List.mem_append_right _ ha))
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [evalClassical_or, Bool.or_eq_true] at h
      exact h.elim (fun hα => CtxProve.mp (CtxProve.ax (cpc_or_left α β)) (ihαT hα))
        (fun hβ => CtxProve.mp (CtxProve.ax (cpc_or_right α β)) (ihβT hβ))
    · simp only [evalClassical_or, Bool.or_eq_false_iff] at h
      have hαβ : CtxProve C Γ (.imp α β) :=
        ctxProve_deduction (ctxProve_exfalso (CtxProve.hyp List.mem_cons_self)
          (ctxProve_mono (fun _ hx => List.mem_cons_of_mem _ hx) (ihαF h.1)))
      have horβ : CtxProve C Γ (.imp (.or α β) β) :=
        CtxProve.mp (CtxProve.mp (CtxProve.ax (cpc_or_elim α β β)) hαβ)
          (CtxProve.ax (hilbertCL_imp_refl C β))
      exact ctxProve_contrapos horβ (ihβF h.2)
  | imp α β ihα ihβ =>
    obtain ⟨ihαT, ihαF⟩ := ihα (fun a ha => hlit a (List.mem_append_left _ ha))
    obtain ⟨ihβT, ihβF⟩ := ihβ (fun a ha => hlit a (List.mem_append_right _ ha))
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [evalClassical_imp, Bool.or_eq_true, Bool.not_eq_true'] at h
      rcases h with hα | hβ
      · exact ctxProve_deduction (ctxProve_exfalso (CtxProve.hyp List.mem_cons_self)
          (ctxProve_mono (fun _ hx => List.mem_cons_of_mem _ hx) (ihαF hα)))
      · exact CtxProve.mp (CtxProve.ax (cpc_k β α)) (ihβT hβ)
    · simp only [evalClassical_imp, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
      have himpβ : CtxProve C Γ (.imp (.imp α β) β) :=
        ctxProve_deduction (CtxProve.mp (CtxProve.hyp List.mem_cons_self)
          (ctxProve_mono (fun _ hx => List.mem_cons_of_mem _ hx) (ihαT h.1)))
      exact ctxProve_contrapos himpβ (ihβF h.2)

private lemma ctxProve_of_tautology_aux {C : Set Condition} {φ : Formula Pr}
    (htaut : IsClassicalTautology φ) :
    ∀ (L Γ : List (Formula Pr)),
      (∀ a ∈ boolAtoms φ, a ∈ L ∨ a ∈ Γ ∨ .neg a ∈ Γ) → CtxProve C Γ φ
  | [], Γ, hcov => by
    classical
    by_cases hcon : ∃ x, x ∈ Γ ∧ .neg x ∈ Γ
    · obtain ⟨x, hx, hnx⟩ := hcon
      exact ctxProve_exfalso (CtxProve.hyp hx) (CtxProve.hyp hnx)
    · let v : Formula Pr → Bool := fun x => decide (x ∈ Γ)
      refine (ctxProve_of_evalClassical φ v ?_).1 (htaut v)
      intro a ha
      rcases hcov a ha with hnil | haΓ | hnaΓ
      · nomatch hnil
      · simp [litOf, v, haΓ]
      · have hna : a ∉ Γ := fun haΓ => hcon ⟨a, haΓ, hnaΓ⟩
        simp [litOf, v, hna, hnaΓ]
  | b :: L, Γ, hcov => by
    refine ctxProve_cases (ctxProve_of_tautology_aux htaut L (b :: Γ) ?_)
      (ctxProve_of_tautology_aux htaut L (.neg b :: Γ) ?_) <;>
    · intro a ha
      rcases hcov a ha with hbL | haΓ | hnaΓ
      · rcases List.mem_cons.mp hbL with rfl | haL
        · first | exact Or.inr (Or.inl List.mem_cons_self)
                | exact Or.inr (Or.inr List.mem_cons_self)
        · exact Or.inl haL
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ haΓ))
      · exact Or.inr (Or.inr (List.mem_cons_of_mem _ hnaΓ))

/-- Kalmár completeness of the classical propositional fragment: every truth-table tautology is
derivable in `HilbertCL C`. -/
theorem hilbertCL_of_isClassicalTautology (C : Set Condition) {φ : Formula Pr}
    (h : IsClassicalTautology φ) : HilbertCL C φ :=
  hilbertCL_of_ctxProve_nil (ctxProve_of_tautology_aux h (boolAtoms φ) [] (fun _ ha => Or.inl ha))

/-- Transitivity of implication in `HilbertCL C`. -/
theorem hilbertCL_imp_trans {C : Set Condition} {φ ψ χ : Formula Pr}
    (h1 : HilbertCL C (.imp φ ψ)) (h2 : HilbertCL C (.imp ψ χ)) : HilbertCL C (.imp φ χ) := by
  have htaut : IsClassicalTautology (.imp (.imp φ ψ) (.imp (.imp ψ χ) (.imp φ χ))) := fun v => by
    simp only [evalClassical_imp]
    cases evalClassical v φ <;> cases evalClassical v ψ <;> cases evalClassical v χ <;> rfl
  exact HilbertCL.mp (HilbertCL.mp (hilbertCL_of_isClassicalTautology C htaut) h1) h2

/-- Classical exportation/importation equivalence `⊢_CL (φ → (ψ → χ)) ↔ ((φ ∧ ψ) → χ)`
(Footnote 2). -/
theorem hilbertCL_imp_imp_iff_and_imp (C : Set Condition) (φ ψ χ : Formula Pr) :
    HilbertCL C ((Formula.imp φ (.imp ψ χ)).iff (.imp (.and φ ψ) χ)) := by
  refine hilbertCL_of_isClassicalTautology C fun v => ?_
  simp only [Formula.iff_def, evalClassical_and, evalClassical_imp]
  cases evalClassical v φ <;> cases evalClassical v ψ <;> cases evalClassical v χ <;> rfl

/-- Conjunction introduction rule in `HilbertCL C`: from `⊢_CL φ` and `⊢_CL ψ` infer
`⊢_CL φ ∧ ψ`. -/
theorem hilbertCL_and_intro {C : Set Condition} {φ ψ : Formula Pr}
    (h1 : HilbertCL C φ) (h2 : HilbertCL C ψ) : HilbertCL C (.and φ ψ) :=
  HilbertCL.mp (HilbertCL.mp (cpc_and_intro φ ψ) h1) h2

/-- Left projection of conjunction `⊢_CL (φ ∧ ψ) → φ`. -/
theorem hilbertCL_and_left (C : Set Condition) (φ ψ : Formula Pr) :
    HilbertCL C (.imp (.and φ ψ) φ) :=
  cpc_and_left φ ψ

/-- Right projection of conjunction `⊢_CL (φ ∧ ψ) → ψ`. -/
theorem hilbertCL_and_right (C : Set Condition) (φ ψ : Formula Pr) :
    HilbertCL C (.imp (.and φ ψ) ψ) :=
  cpc_and_right φ ψ

/-- Right conjunction introduction under an implication in `HilbertCL C`. -/
theorem hilbertCL_imp_and {C : Set Condition} {φ ψ χ : Formula Pr}
    (h1 : HilbertCL C (.imp φ ψ)) (h2 : HilbertCL C (.imp φ χ)) :
    HilbertCL C (.imp φ (.and ψ χ)) := by
  have htaut : IsClassicalTautology (.imp (.imp φ ψ) (.imp (.imp φ χ) (.imp φ (.and ψ χ)))) :=
    fun v => by
      simp only [evalClassical_imp, evalClassical_and]
      cases evalClassical v φ <;> cases evalClassical v ψ <;> cases evalClassical v χ <;> rfl
  exact HilbertCL.mp (HilbertCL.mp (hilbertCL_of_isClassicalTautology C htaut) h1) h2

/-- Left injection into disjunction `⊢_CL φ → (φ ∨ ψ)`. -/
theorem hilbertCL_or_left (C : Set Condition) (φ ψ : Formula Pr) :
    HilbertCL C (.imp φ (.or φ ψ)) :=
  cpc_or_left φ ψ

/-- Right injection into disjunction `⊢_CL ψ → (φ ∨ ψ)`. -/
theorem hilbertCL_or_right (C : Set Condition) (φ ψ : Formula Pr) :
    HilbertCL C (.imp ψ (.or φ ψ)) :=
  cpc_or_right φ ψ

/-- Disjunction elimination on the left of an implication in `HilbertCL C`. -/
theorem hilbertCL_or_imp {C : Set Condition} {φ ψ χ : Formula Pr}
    (h1 : HilbertCL C (.imp φ χ)) (h2 : HilbertCL C (.imp ψ χ)) :
    HilbertCL C (.imp (.or φ ψ) χ) :=
  HilbertCL.mp (HilbertCL.mp (cpc_or_elim φ ψ χ) h1) h2

/-- Law of excluded middle `⊢_CL φ ∨ ¬φ`. -/
theorem hilbertCL_excluded_middle (C : Set Condition) (φ : Formula Pr) :
    HilbertCL C (.or φ (.neg φ)) :=
  hilbertCL_of_isClassicalTautology C fun v => by
    simp only [evalClassical_or, evalClassical_neg]; cases evalClassical v φ <;> rfl

/-- Double-negation elimination `⊢_CL ¬¬φ → φ`. -/
theorem hilbertCL_dne (C : Set Condition) (φ : Formula Pr) :
    HilbertCL C (.imp (.neg (.neg φ)) φ) :=
  cpc_dne φ

/-- Double-negation introduction `⊢_CL φ → ¬¬φ`. -/
theorem hilbertCL_dni (C : Set Condition) (φ : Formula Pr) :
    HilbertCL C (.imp φ (.neg (.neg φ))) :=
  hilbertCL_of_isClassicalTautology C fun v => by
    simp only [evalClassical_imp, evalClassical_neg]; cases evalClassical v φ <;> rfl

/-- Every member of `φ :: l` is implied by `Formula.conjList1 φ l` in `HilbertCL C`. -/
theorem hilbertCL_conjList1_imp_mem {C : Set Condition} {φ : Formula Pr}
    {l : List (Formula Pr)} {ψ : Formula Pr} (hmem : ψ ∈ φ :: l) :
    HilbertCL C (.imp (Formula.conjList1 φ l) ψ) := by
  induction l generalizing φ with
  | nil => rw [List.mem_singleton] at hmem; subst hmem; exact hilbertCL_imp_refl C _
  | cons χ t ih =>
    rw [Formula.conjList1_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact hilbertCL_and_left C _ (Formula.conjList1 χ t)
    · exact hilbertCL_imp_trans (hilbertCL_and_right C φ (Formula.conjList1 χ t)) (ih hmem')

/-- If `γ` implies every member of `φ :: l` in `HilbertCL C`, then `γ` implies their
conjunction. -/
theorem hilbertCL_imp_conjList1 {C : Set Condition} {γ φ : Formula Pr}
    {l : List (Formula Pr)} (h : ∀ ψ ∈ φ :: l, HilbertCL C (.imp γ ψ)) :
    HilbertCL C (.imp γ (Formula.conjList1 φ l)) := by
  induction l generalizing φ with
  | nil => exact h φ List.mem_cons_self
  | cons χ t ih =>
    rw [Formula.conjList1_cons]
    exact hilbertCL_imp_and (h φ List.mem_cons_self)
      (ih fun ψ hψ => h ψ (List.mem_cons_of_mem φ hψ))

/-- Every member of `φ :: l` implies `Formula.disjList1 φ l` in `HilbertCL C`. -/
theorem hilbertCL_mem_imp_disjList1 {C : Set Condition} {φ : Formula Pr}
    {l : List (Formula Pr)} {ψ : Formula Pr} (hmem : ψ ∈ φ :: l) :
    HilbertCL C (.imp ψ (Formula.disjList1 φ l)) := by
  induction l generalizing φ with
  | nil => rw [List.mem_singleton] at hmem; subst hmem; exact hilbertCL_imp_refl C _
  | cons χ t ih =>
    rw [Formula.disjList1_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact hilbertCL_or_left C _ (Formula.disjList1 χ t)
    · exact hilbertCL_imp_trans (ih hmem') (hilbertCL_or_right C φ (Formula.disjList1 χ t))

/-- If every member of `φ :: l` implies `γ` in `HilbertCL C`, so does `Formula.disjList1 φ l`. -/
theorem hilbertCL_disjList1_imp {C : Set Condition} {φ : Formula Pr}
    {l : List (Formula Pr)} {γ : Formula Pr} (h : ∀ ψ ∈ φ :: l, HilbertCL C (.imp ψ γ)) :
    HilbertCL C (.imp (Formula.disjList1 φ l) γ) := by
  induction l generalizing φ with
  | nil => exact h φ List.mem_cons_self
  | cons χ t ih =>
    rw [Formula.disjList1_cons]
    exact hilbertCL_or_imp (h φ List.mem_cons_self)
      (ih fun ψ hψ => h ψ (List.mem_cons_of_mem φ hψ))

/-- If every member of `φ :: l` is provable in `HilbertCL C`, so is `Formula.conjList1 φ l`. -/
theorem hilbertCL_conjList1_of_forall {C : Set Condition} {φ : Formula Pr}
    {l : List (Formula Pr)} (h : ∀ ψ ∈ φ :: l, HilbertCL C ψ) :
    HilbertCL C (Formula.conjList1 φ l) := by
  induction l generalizing φ with
  | nil => exact h φ List.mem_cons_self
  | cons χ t ih =>
    rw [Formula.conjList1_cons]
    exact hilbertCL_and_intro (h φ List.mem_cons_self)
      (ih fun ψ hψ => h ψ (List.mem_cons_of_mem φ hψ))

end KalmarCompleteness

/-! ### Substitution `W`-Models, `ValidCL`, and Soundness of `HilbertCL` -/

section SubstAndValidCL

variable {Pr : Type u}

/-- `W`-model induced by pulling back a valuation along a uniform substitution
`σ : Pr → Formula Pr`. -/
def WModel.substModel {S : Type*} [PartialOrder S] [BoundedOrder S] (M : WModel S Pr)
    (σ : Pr → Formula Pr) : WModel S Pr where
  frame := M.frame
  val p := M.toModel.interp (σ p)
  val_upper p := M.toModel.isUpperSet_interp (σ p)
  val_bot p := by
    have h := boundedModel_not_satisfies_bot M.toBoundedModel (σ p)
    rwa [M.toBoundedModel_toModel, Model.satisfies_def] at h
  val_top p := by
    have h := boundedModel_satisfies_top M.toBoundedModel (σ p)
    rwa [M.toBoundedModel_toModel, Model.satisfies_def] at h

/-- Definitional unfolding of `WModel.substModel`. -/
lemma WModel.substModel_def {S : Type*} [PartialOrder S] [BoundedOrder S] (M : WModel S Pr)
    (σ : Pr → Formula Pr) :
    M.substModel σ =
      { frame := M.frame
        val := fun p => M.toModel.interp (σ p)
        val_upper := fun p => M.toModel.isUpperSet_interp (σ p)
        val_bot := fun p => by
          have h := boundedModel_not_satisfies_bot M.toBoundedModel (σ p)
          rwa [M.toBoundedModel_toModel, Model.satisfies_def] at h
        val_top := fun p => by
          have h := boundedModel_satisfies_top M.toBoundedModel (σ p)
          rwa [M.toBoundedModel_toModel, Model.satisfies_def] at h } := by rfl

/-- Frame projection of `WModel.substModel`. -/
@[simp, grind =] lemma WModel.substModel_frame {S : Type*} [PartialOrder S] [BoundedOrder S]
    (M : WModel S Pr) (σ : Pr → Formula Pr) : (M.substModel σ).frame = M.frame := by rfl

/-- Valuation projection of `WModel.substModel`. -/
@[simp, grind =] lemma WModel.substModel_val {S : Type*} [PartialOrder S] [BoundedOrder S]
    (M : WModel S Pr) (σ : Pr → Formula Pr) (p : Pr) :
    (M.substModel σ).val p = M.toModel.interp (σ p) := by rfl

/-- Underlying `Model` projection of `WModel.substModel`. -/
@[simp, grind =] lemma WModel.substModel_toModel {S : Type*} [PartialOrder S] [BoundedOrder S]
    (M : WModel S Pr) (σ : Pr → Formula Pr) :
    (M.substModel σ).toModel = M.toModel.substModel σ := by
  ext <;> simp

/-- Induced `LModel` projection of `WModel.substModel`. -/
@[simp, grind =] lemma WModel.substModel_toLModel {S : Type*} [PartialOrder S] [BoundedOrder S]
    (M : WModel S Pr) (σ : Pr → Formula Pr) :
    (M.substModel σ).toLModel = M.toLModel.substModel σ := by
  ext <;> simp

/-- Semantic substitution lemma for validity in `W`-models: `M[σ] ⊨ φ ↔ M ⊨ φ[σ]`. -/
theorem WModel.valid_substModel {S : Type*} [PartialOrder S] [BoundedOrder S] (M : WModel S Pr)
    (σ : Pr → Formula Pr) (φ : Formula Pr) :
    (M.substModel σ).Valid φ ↔ M.Valid (φ.subst σ) := by
  simp [WModel.valid_iff]

/-- Semantic validity `φ ∈ CL` of a formula across all `W`-models over `Type u` whose underlying
`W`-frame satisfies the C-variants of all conditions in `C`. -/
def ValidCL {Pr : Type u} (C : Set Condition) (φ : Formula Pr) : Prop :=
  ∀ {S : Type u} [PartialOrder S] [BoundedOrder S] (F : WFrame S),
    F.SatisfiesConds C → ∀ (M : WModel S Pr), M.frame = F → M.Valid φ

/-- Definitional unfolding of `ValidCL`. -/
lemma validCL_def (C : Set Condition) (φ : Formula Pr) :
    ValidCL C φ =
      (∀ {S : Type u} [PartialOrder S] [BoundedOrder S] (F : WFrame S),
        F.SatisfiesConds C → ∀ (M : WModel S Pr), M.frame = F → M.Valid φ) := by rfl

/-- Characterization of `ValidCL`. -/
@[simp, grind =] lemma validCL_iff (C : Set Condition) (φ : Formula Pr) :
    ValidCL C φ ↔
      ∀ {S : Type u} [PartialOrder S] [BoundedOrder S] (F : WFrame S),
        F.SatisfiesConds C → ∀ (M : WModel S Pr), M.frame = F → M.Valid φ := by rfl

end SubstAndValidCL

section SoundnessAndConsistency

variable {Pr : Type u} [Infinite Pr]

private lemma isAxiomCPC_isClassicalTautology {φ : Formula Pr} (hax : IsAxiomCPC φ) :
    IsClassicalTautology φ := by
  intro v
  rw [isAxiomCPC_iff] at hax
  rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [evalClassical_imp, evalClassical_and, evalClassical_or, evalClassical_neg,
      evalClassical_var] <;>
    cases v (.var pVar0) <;> cases v (.var pVar1) <;> cases v (.var pVar2) <;> rfl

omit [Infinite Pr] in
private lemma wModel_satisfies_world_iff_evalClassical {S : Type*} [PartialOrder S]
    [BoundedOrder S] (M : WModel S Pr) {w : S} (hw : w ∈ M.frame.W) (φ : Formula Pr) :
    M.toModel.Satisfies w φ ↔
      evalClassical (fun ψ => @decide (M.toModel.Satisfies w ψ) (Classical.propDecidable _))
        φ = true := by
  classical
  induction φ with
  | var p => simp
  | box ψ => simp
  | boxL ψ => simp
  | and α β ihα ihβ => simp [ihα, ihβ]
  | or α β ihα ihβ => simp [ihα, ihβ]
  | neg α ihα => rw [M.satisfies_world_neg_iff hw, ihα]; simp
  | imp α β ihα ihβ => rw [M.satisfies_world_imp_iff hw, ihα, ihβ]; simp

private lemma hilbertCL_sound_aux {C : Set Condition} {S : Type*} [PartialOrder S]
    [BoundedOrder S] {F : WFrame S} (hFC : F.SatisfiesConds C) :
    ∀ {φ : Formula Pr}, HilbertCL C φ → ∀ {M : WModel S Pr}, M.frame = F → M.Valid φ := by
  intro φ h
  have hLF : F.toLFrame.SatisfiesConds C := (F.satisfiesConds_iff_toLFrame C).mp hFC
  induction h with
  | cpc hax =>
    intro M _; rw [WModel.valid_iff]; intro w hw
    exact (wModel_satisfies_world_iff_evalClassical M hw _).mpr
      (isAxiomCPC_isClassicalTautology hax _)
  | boxLBase hax =>
    intro M _; rw [wModel_valid_boxL_iff_toLModel_valid]; exact isBaseAxiomL_sound hax M.toLModel
  | boxLCond hc hax =>
    intro M hMF; rw [wModel_valid_boxL_iff_toLModel_valid]
    exact condAxiom_sound hax F.toLFrame (hLF _ hc) M.toLModel (by simp [hMF])
  | us σ _ ih => intro M hMF; exact (M.valid_substModel σ _).mp (ih (by simp [hMF]))
  | mp _ _ ih1 ih2 =>
    intro M hMF; rw [WModel.valid_iff]; intro w hw
    exact ((M.satisfies_world_imp_iff hw _ _).mp ((M.valid_iff _).mp (ih1 hMF) w hw)).resolve_left
      (not_not.mpr ((M.valid_iff _).mp (ih2 hMF) w hw))
  | boxLMp _ _ ih1 ih2 =>
    intro M hMF; rw [wModel_valid_boxL_iff_toLModel_valid]
    exact Set.Subset.trans ((wModel_valid_boxL_iff_toLModel_valid M _).mp (ih2 hMF))
      ((wModel_valid_boxL_imp_iff M _ _).mp (ih1 hMF))
  | boxLAdj _ _ ih1 ih2 =>
    intro M hMF; rw [wModel_valid_boxL_iff_toLModel_valid]
    exact Set.subset_inter ((wModel_valid_boxL_iff_toLModel_valid M _).mp (ih1 hMF))
      ((wModel_valid_boxL_iff_toLModel_valid M _).mp (ih2 hMF))
  | boxLAff _ _ ih1 ih2 =>
    intro M hMF
    have h1 := (wModel_valid_boxL_imp_iff M _ _).mp (ih1 hMF)
    have h2 := (wModel_valid_boxL_imp_iff M _ _).mp (ih2 hMF)
    rw [wModel_valid_boxL_imp_iff]; intro s hs
    simp only [Model.interp_imp, Frame.mem_impSet_iff] at hs ⊢
    exact fun t u hrtu ht => h2 (hs t u hrtu (h1 ht))
  | boxLCon _ ih =>
    intro M hMF; have h1 := (wModel_valid_boxL_imp_iff M _ _).mp (ih hMF)
    rw [wModel_valid_boxL_imp_iff]; exact fun s hs hφ => hs (h1 hφ)
  | boxLBoxLMon _ ih =>
    intro M hMF; have h1 := (wModel_valid_boxL_imp_iff M _ _).mp (ih hMF)
    rw [wModel_valid_boxL_imp_iff]; exact fun s hs t hq => h1 (hs t hq)
  | boxLBoxMon _ ih =>
    intro M hMF; have h1 := (wModel_valid_boxL_imp_iff M _ _).mp (ih hMF)
    rw [wModel_valid_boxL_imp_iff]; exact fun s hs t hq => h1 (hs t hq)
  | boxLEr hc _ ih =>
    intro M hMF
    have h1 := (wModel_valid_boxL_iff_toLModel_valid M _).mp (ih hMF)
    have her : M.frame.toLFrame.SatisfiesCond .condER := hMF ▸ hLF .condER hc
    rw [wModel_valid_boxL_imp_iff]; intro s hs
    obtain ⟨x, hx, hrxs⟩ := her s
    exact (M.toModel.satisfies_imp s _ _).mp hs x s hrxs (h1 hx)
  | boxLNec hc _ ih =>
    intro M hMF
    have h1 := (wModel_valid_boxL_iff_toLModel_valid M _).mp (ih hMF)
    have hnec : M.frame.toLFrame.SatisfiesCond .condNec := hMF ▸ hLF .condNec hc
    rw [wModel_valid_boxL_iff_toLModel_valid, LModel.valid_iff]
    exact fun x hx s hqx => h1 (hnec hx hqx)
  | @bridge ψ χ _ ih =>
    intro M hMF; rw [WModel.valid_iff]; intro w hw
    have hsub := (wModel_valid_boxL_imp_iff M ψ χ).mp (ih hMF)
    rw [M.satisfies_world_imp_iff hw]
    by_cases hψ : M.toModel.Satisfies w ψ
    · exact Or.inr (hsub hψ)
    · exact Or.inl hψ

/-- Soundness of `HilbertCL`: every formula derivable in `HilbertCL C` is valid in every
`W`-model whose underlying `W`-frame satisfies the C-variants of `C`. -/
theorem hilbertCL_sound {C : Set Condition} {φ : Formula Pr} (h : HilbertCL C φ) :
    ∀ {S : Type*} [PartialOrder S] [BoundedOrder S] (F : WFrame S),
      F.SatisfiesConds C → ∀ (M : WModel S Pr), M.frame = F → M.Valid φ :=
  fun F hFC M hMF => hilbertCL_sound_aux (F := F) (M := M) hFC h hMF

/-- Soundness of `HilbertCL` stated in terms of `ValidCL`: `Th(CL) ⊆ CL`. -/
theorem validCL_of_hilbertCL {C : Set Condition} {φ : Formula Pr} (h : HilbertCL C φ) :
    ValidCL C φ :=
  fun F hFC M hMF => hilbertCL_sound h F hFC M hMF

private structure LiftL (S : Type) : Type u where
  val : S
  pad : PUnit.{u + 1} := ⟨⟩

private instance {S : Type} [PartialOrder S] : PartialOrder (LiftL.{u} S) where
  le a b := a.val ≤ b.val
  le_refl a := le_refl a.val
  le_trans _ _ _ := le_trans
  le_antisymm a b h1 h2 := by
    cases a; cases b; cases le_antisymm h1 h2; rfl

omit [Infinite Pr] in
private def liftLModel {S : Type} [PartialOrder S] (M : LModel S Pr) :
    LModel (LiftL.{u} S) Pr where
  frame :=
    { RSet := { p | M.frame.R p.1.val p.2.1.val p.2.2.val }
      star := fun a => ⟨M.frame.star a.val, ⟨⟩⟩
      QSet := { p | M.frame.Q p.1.val p.2.val }
      QLSet := { p | M.frame.QL p.1.val p.2.val }
      R_anti_left := fun h hr => M.frame.R_anti_left h hr
      R_anti_mid := fun h hr => M.frame.R_anti_mid h hr
      R_mono_right := fun h hr => M.frame.R_mono_right h hr
      star_anti := fun _ _ h => M.frame.star_anti h
      Q_anti_left := fun h hq => M.frame.Q_anti_left h hq
      Q_mono_right := fun h hq => M.frame.Q_mono_right h hq
      QL_anti_left := fun h hq => M.frame.QL_anti_left h hq
      QL_mono_right := fun h hq => M.frame.QL_mono_right h hq
      L := { a | a.val ∈ M.frame.L }
      L_upper := fun _ _ h ha => M.frame.L_upper h ha
      L_refl_witness := fun a =>
        let ⟨x, hx, hrx⟩ := M.frame.L_refl_witness a.val; ⟨⟨x, ⟨⟩⟩, hx, hrx⟩
      L_order := fun ha hr => M.frame.L_order ha hr }
  val p := { a | a.val ∈ M.val p }
  val_upper p _ _ h ha := M.val_upper p h ha

omit [Infinite Pr] in
private lemma liftLModel_satisfies {S : Type} [PartialOrder S] (M : LModel S Pr)
    (a : LiftL.{u} S) (φ : Formula Pr) :
    (liftLModel.{u} M).toModel.Satisfies a φ ↔ M.toModel.Satisfies a.val φ := by
  induction φ generalizing a with
  | var p => rfl
  | and α β ihα ihβ => exact and_congr (ihα a) (ihβ a)
  | or α β ihα ihβ => exact or_congr (ihα a) (ihβ a)
  | neg α ihα => exact not_congr (ihα ⟨M.frame.star a.val, ⟨⟩⟩)
  | imp α β ihα ihβ =>
    rw [Model.satisfies_imp, Model.satisfies_imp]
    exact ⟨fun h t v hr ht =>
        (ihβ ⟨v, ⟨⟩⟩).mp (h ⟨t, ⟨⟩⟩ ⟨v, ⟨⟩⟩ hr ((ihα ⟨t, ⟨⟩⟩).mpr ht)),
      fun h b c hr hb => (ihβ c).mpr (h b.val c.val hr ((ihα b).mp hb))⟩
  | box α ihα =>
    rw [Model.satisfies_box, Model.satisfies_box]
    exact ⟨fun h t hq => (ihα ⟨t, ⟨⟩⟩).mp (h ⟨t, ⟨⟩⟩ hq),
      fun h b hq => (ihα b).mpr (h b.val hq)⟩
  | boxL α ihα =>
    rw [Model.satisfies_boxL, Model.satisfies_boxL]
    exact ⟨fun h t hq => (ihα ⟨t, ⟨⟩⟩).mp (h ⟨t, ⟨⟩⟩ hq),
      fun h b hq => (ihα b).mpr (h b.val hq)⟩

/-- `□_L (□¬p → ¬□p)` (`boxDPaperAxiom`) is not valid across all `W`-models satisfying the
C-variant of `Condition.condBoxD` alone when double negation is not assumed. -/
theorem not_validCL_boxL_boxDPaperAxiom :
    ¬ ValidCL (Pr := Pr) {.condBoxD} (.boxL boxDPaperAxiom) := by
  obtain ⟨S, _, F, M, hC, rfl, hnot⟩ := not_valid_boxDPaperAxiom (Pr := Pr)
  let M' : LModel (LiftL.{u} S) Pr := liftLModel.{u} M
  have hD : M'.frame.SatisfiesCond .condBoxD := fun a =>
    let ⟨x, h1, h2⟩ := hC .condBoxD (Set.mem_singleton _) a.val; ⟨⟨x, ⟨⟩⟩, h1, h2⟩
  have hnot' : ¬ M'.Valid boxDPaperAxiom := fun hv =>
    hnot fun s hs => (liftLModel_satisfies.{u} M ⟨s, ⟨⟩⟩ _).mp (hv hs)
  intro hval
  exact plusWModel_not_valid_boxL M' hnot'
    (hval (plusWModel M').frame
      (fun c hc => hc.symm ▸ plusWFrame_satisfiesCond M'.frame .condBoxD hD)
      (plusWModel M') rfl)

/-- Universal consistency of `HilbertCL C`: no propositional variable is derivable in
`HilbertCL C` for any set `C` of modular frame conditions. -/
theorem not_hilbertCL_var (C : Set Condition) (p : Pr) : ¬ HilbertCL C (.var p) := by
  let F : LFrame Unit :=
    { RSet := Set.univ
      star := id
      QSet := Set.univ
      QLSet := Set.univ
      R_anti_left := fun _ h => h
      R_anti_mid := fun _ h => h
      R_mono_right := fun _ h => h
      star_anti := fun _ _ h => h
      Q_anti_left := fun _ h => h
      Q_mono_right := fun _ h => h
      QL_anti_left := fun _ h => h
      QL_mono_right := fun _ h => h
      L := Set.univ
      L_upper := fun _ _ _ h => h
      L_refl_witness := fun _ => ⟨(), trivial, trivial⟩
      L_order := fun _ _ => le_rfl }
  have hF : F.SatisfiesConds C := by
    intro c _
    rw [LFrame.satisfiesCond_def, Frame.satisfiesCondWith_def]
    cases c <;> first
      | exact fun _ => rfl
      | exact fun _ => trivial
      | exact fun _ _ => trivial
      | exact fun _ => Or.inl trivial
      | exact fun _ => ⟨(), trivial, trivial⟩
      | exact fun _ _ => ⟨(), trivial, trivial⟩
      | exact fun _ _ => ⟨(), (), trivial, trivial, trivial⟩
  let M : LModel Unit Pr := ⟨F, fun _ => ∅, fun _ _ _ _ h => h⟩
  intro hprov
  have hval := hilbertCL_sound hprov (plusWModel M).frame
    (fun c hc => plusWFrame_satisfiesCond F c (hF c hc)) (plusWModel M) rfl
  have hw : (plusWModel M).toModel.Satisfies .world (.var p) :=
    ((plusWModel M).valid_iff _).mp hval .world rfl
  rw [Model.satisfies_var, (plusWModel M).toModel_val, plusWModel_val] at hw
  exact PlusState.not_world_mem_plusVal M p hw

end SoundnessAndConsistency

/-! ### `□_L`-Embedding of `HilbertL`, Relevant Reasoning `(RR)`, and Non-Omniscience in `CL` -/

section EmbeddingAndRelevantReasoning

variable {Pr : Type u} [Infinite Pr]

/-- Every theorem `⊢_L φ` of `HilbertL C` embeds as `⊢_CL □_L φ` in `HilbertCL C`. -/
theorem hilbertCL_boxL_of_hilbertL {C : Set Condition} {φ : Formula Pr}
    (h : HilbertL C φ) : HilbertCL C (.boxL φ) := by
  induction h with
  | base hax => exact HilbertCL.boxLBase hax
  | cond hc hax => exact HilbertCL.boxLCond hc hax
  | us σ _ ih => exact HilbertCL.us σ ih
  | mp _ _ ih1 ih2 => exact HilbertCL.boxLMp ih1 ih2
  | adj _ _ ih1 ih2 => exact HilbertCL.boxLAdj ih1 ih2
  | aff _ _ ih1 ih2 => exact HilbertCL.boxLAff ih1 ih2
  | con _ ih => exact HilbertCL.boxLCon ih
  | boxLMon _ ih => exact HilbertCL.boxLBoxLMon ih
  | boxMon _ ih => exact HilbertCL.boxLBoxMon ih
  | er hc _ ih => exact HilbertCL.boxLEr hc ih
  | nec hc _ ih => exact HilbertCL.boxLNec hc ih

/-- Every implicational theorem `⊢_L φ → ψ` of `HilbertL C` is directly derivable in
`HilbertCL C`. -/
theorem hilbertCL_imp_of_hilbertL_imp {C : Set Condition} {φ ψ : Formula Pr}
    (h : HilbertL C (.imp φ ψ)) : HilbertCL C (.imp φ ψ) :=
  HilbertCL.bridge (hilbertCL_boxL_of_hilbertL h)

/-- Whenever `(Nec)` is not included in `C`, every theorem of `HilbertL C` is derivable in
`HilbertCL C`. -/
theorem hilbertCL_of_hilbertL_no_nec {C : Set Condition} (hNec : .condNec ∉ C)
    {φ : Formula Pr} (h : HilbertL C φ) : HilbertCL C φ := by
  induction h with
  | base hax =>
    have hL : HilbertL C _ := HilbertL.base hax
    rw [isBaseAxiomL_iff] at hax
    rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hilbertCL_imp_of_hilbertL_imp hL
  | @cond c ψ hc hax =>
    have hL : HilbertL C ψ := HilbertL.cond hc hax
    rw [condAxiom_def] at hax
    cases c with
    | condDN =>
      injection hax with hψ; subst hψ
      exact hilbertCL_and_intro (hilbertCL_dni C _) (hilbertCL_dne C _)
    | condX =>
      injection hax with hψ; subst hψ
      exact hilbertCL_excluded_middle C (.var pVar0)
    | condER => cases hax
    | condNec => cases hax
    | _ => injection hax with hψ; subst hψ; exact hilbertCL_imp_of_hilbertL_imp hL
  | us σ _ ih => exact HilbertCL.us σ ih
  | mp _ _ ih1 ih2 => exact HilbertCL.mp ih1 ih2
  | adj _ _ ih1 ih2 => exact hilbertCL_and_intro ih1 ih2
  | aff h1 h2 _ _ => exact hilbertCL_imp_of_hilbertL_imp (HilbertL.aff h1 h2)
  | con h1 _ => exact hilbertCL_imp_of_hilbertL_imp (HilbertL.con h1)
  | boxLMon h1 _ => exact hilbertCL_imp_of_hilbertL_imp (HilbertL.boxLMon h1)
  | boxMon h1 _ => exact hilbertCL_imp_of_hilbertL_imp (HilbertL.boxMon h1)
  | er hc h1 _ => exact hilbertCL_imp_of_hilbertL_imp (HilbertL.er hc h1)
  | nec hc _ _ => exact False.elim (hNec hc)

/-- Strictness of the inclusion `Th(L) ⊆ Th(CL)` on `RM.C`: positive weakening `p → (q → p)` is
provable in `HilbertCL Condition.rmC` but not in `HilbertL Condition.rmC`. -/
theorem hilbertCL_imp_weakening_and_not_hilbertL_rmC :
    HilbertCL Condition.rmC (.imp (.var (pVar0 : Pr)) (.imp (.var pVar1) (.var pVar0))) ∧
      ¬ HilbertL Condition.rmC (.imp (.var (pVar0 : Pr)) (.imp (.var pVar1) (.var pVar0))) :=
  ⟨HilbertCL.cpc (by simp), not_hilbertL_imp_weakening_rmC⟩

/-- Failure of the converse of Proposition 5.4(1) for every modular condition set
`C : Set Condition`: positive weakening `p → (q → p)` is provable in `HilbertCL C` but not in
`HilbertL C`. -/
theorem hilbertCL_imp_weakening_and_not_hilbertL (C : Set Condition) :
    HilbertCL C (.imp (.var (pVar0 : Pr)) (.imp (.var pVar1) (.var pVar0))) ∧
      ¬ HilbertL C (.imp (.var (pVar0 : Pr)) (.imp (.var pVar1) (.var pVar0))) :=
  ⟨HilbertCL.cpc (by simp), not_hilbertL_imp_weakening C⟩

private inductive NecDiamond : Type
  | bot | l | a | wd | top
  deriving DecidableEq

private def necDiamondLeB : NecDiamond → NecDiamond → Bool
  | .bot, _ | _, .top => true
  | x, y => x == y

private instance : PartialOrder NecDiamond where
  le x y := necDiamondLeB x y = true
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

private instance : DecidableRel (· ≤ · : NecDiamond → NecDiamond → Prop) :=
  fun x y => inferInstanceAs (Decidable (necDiamondLeB x y = true))

private instance : BoundedOrder NecDiamond where
  top := .top
  bot := .bot
  le_top x := by cases x <;> rfl
  bot_le x := by cases x <;> rfl

private def necDiamondStar : NecDiamond → NecDiamond
  | .bot => .top
  | .top => .bot
  | x => x

private def necDiamondRB : NecDiamond → NecDiamond → NecDiamond → Bool
  | .bot, _, _ | _, .bot, _ | _, _, .top => true
  | .l, s, t => necDiamondLeB s t
  | .a, .l, .a | .wd, .wd, .wd => true
  | _, _, _ => false

private def necDiamondQB : NecDiamond → NecDiamond → Bool
  | .bot, _ | _, .top | .wd, .a => true
  | _, _ => false

private def necDiamondQLB : NecDiamond → NecDiamond → Bool
  | .bot, _ | _, .top | .wd, .l => true
  | _, _ => false

private def necDiamondWFrame : WFrame NecDiamond where
  RSet := { p | necDiamondRB p.1 p.2.1 p.2.2 = true }
  star := necDiamondStar
  QSet := { p | necDiamondQB p.1 p.2 = true }
  QLSet := { p | necDiamondQLB p.1 p.2 = true }
  R_anti_left {s s' t u} := by cases s <;> cases s' <;> cases t <;> cases u <;> decide
  R_anti_mid {s t t' u} := by cases s <;> cases t <;> cases t' <;> cases u <;> decide
  R_mono_right {s t u u'} := by cases s <;> cases t <;> cases u <;> cases u' <;> decide
  star_anti x y := by cases x <;> cases y <;> decide
  Q_anti_left {s s' t} := by cases s <;> cases s' <;> cases t <;> decide
  Q_mono_right {s t t'} := by cases s <;> cases t <;> cases t' <;> decide
  QL_anti_left {s s' t} := by cases s <;> cases s' <;> cases t <;> decide
  QL_mono_right {s t t'} := by cases s <;> cases t <;> cases t' <;> decide
  star_top := rfl
  star_bot := rfl
  Q_bot_bot := rfl
  QL_bot_bot := rfl
  Q_top_eq {s} := by cases s <;> decide
  QL_top_eq {s} := by cases s <;> decide
  R_bot_top_bot := rfl
  R_top_eq {s t} := by cases s <;> cases t <;> decide
  W := {.wd}
  W_worlds w hw := by
    obtain rfl : w = .wd := hw
    exact ⟨rfl, rfl,
      fun {s t} => by dsimp only [Frame.R_def, Set.mem_ofPred_eq]; cases s <;> cases t <;> decide,
      fun {s t} => by
        dsimp only [Frame.R_def, Frame.QL_def, Set.mem_ofPred_eq]
        cases s <;> cases t <;> decide⟩
  QL_world_order {w u s t} hw := by
    obtain rfl : w = .wd := hw
    dsimp only [Frame.R_def, Set.mem_ofPred_eq]
    cases u <;> cases s <;> cases t <;> decide
  QL_world_refl s := ⟨.wd, rfl, .l, rfl, by cases s <;> decide⟩

/-- Sharpness of `(Nec)`-freeness in `hilbertCL_of_hilbertL_no_nec`: when `C = {.condNec}`,
`□(p → p)` is derivable in `HilbertL C` but not in `HilbertCL C`. -/
theorem hilbertL_and_not_hilbertCL_of_condNec :
    HilbertL {.condNec} (.box (.imp (.var (pVar0 : Pr)) (.var pVar0))) ∧
      ¬ HilbertCL {.condNec} (.box (.imp (.var (pVar0 : Pr)) (.var pVar0))) := by
  refine ⟨HilbertL.nec (Set.mem_singleton _) (hilbertL_imp_refl _ _), ?_⟩
  let M : WModel NecDiamond Pr :=
    { frame := necDiamondWFrame
      val := fun _ => { s | s = .l ∨ s = .top }
      val_upper := fun _ s t => by
        change s ≤ t → (s = .l ∨ s = .top) → (t = .l ∨ t = .top)
        cases s <;> cases t <;> decide
      val_bot := fun _ h => by rcases h with h | h <;> cases h
      val_top := fun _ => Or.inr rfl }
  have hC : necDiamondWFrame.SatisfiesConds {.condNec} := by
    intro c hc; obtain rfl : c = .condNec := hc
    rintro x s ⟨w, hw, hwx⟩ hq
    obtain rfl : w = .wd := by simpa [necDiamondWFrame] using hw
    refine ⟨.wd, by simp [necDiamondWFrame], ?_⟩
    simp only [necDiamondWFrame, Frame.Q_def, Frame.QL_def, Set.mem_ofPred_eq] at hwx hq ⊢
    revert hwx hq; cases x <;> cases s <;> decide
  intro hprov
  have hval := hilbertCL_sound hprov necDiamondWFrame hC M rfl
  have hw : M.toModel.Satisfies .wd (.box (.imp (.var pVar0) (.var pVar0))) :=
    (M.valid_iff _).mp hval .wd (by simp [M, necDiamondWFrame])
  have ha : M.toModel.Satisfies .a (.imp (.var pVar0) (.var pVar0)) :=
    (M.toModel.satisfies_box .wd _).mp hw .a
      (by simp [M, necDiamondWFrame, necDiamondQB, Frame.Q_def])
  have hfalse : M.toModel.Satisfies .a (.var pVar0) :=
    (M.toModel.satisfies_imp .a _ _).mp ha .l .a
      (by simp [M, necDiamondWFrame, necDiamondRB, Frame.R_def]) (Or.inl rfl)
  rcases hfalse with h | h <;> cases h

/-- Closure of every `HilbertCL C` under the relevant reasoning meta-rule `(RR)`: from
`⊢_L (φ₁ ∧ … ∧ φₙ) → ψ`, infer `⊢_CL (□φ₁ ∧ … ∧ □φₙ) → □ψ`. -/
theorem hilbertCL_relevant_reasoning {C : Set Condition} {φ : Formula Pr}
    {l : List (Formula Pr)} {ψ : Formula Pr}
    (h : HilbertL C (.imp (Formula.conjList1 φ l) ψ)) :
    HilbertCL C (.imp (Formula.conjList1 (.box φ) (l.map .box)) (.box ψ)) :=
  hilbertCL_imp_of_hilbertL_imp (hilbertL_conjunctive_regularity h)

private def worldRedirectQ {S : Type*} [PartialOrder S] (F : Frame S) (s₀ : S) :
    PlusState S → PlusState S → Prop
  | .zero, _ | _, .one => True
  | .world, .of t => F.Q s₀ t
  | .of s, .of t => F.Q s t
  | _, _ => False

private def worldRedirectWFrame {S : Type*} [PartialOrder S] (F : LFrame S) (s₀ : S) :
    WFrame (PlusState S) :=
  { plusWFrame F with
    QSet := { p | worldRedirectQ F.toFrame s₀ p.1 p.2 }
    Q_anti_left := fun {a a' b} ha hq => by
      cases a <;> cases a' <;> cases b <;>
        simp only [LE.le, PlusState.le_def, worldRedirectQ, Set.mem_ofPred_eq] at ha hq ⊢
      · exact F.Q_anti_left ha hq
      · exact hq
    Q_mono_right := fun {a b b'} hb hq => by
      cases a <;> cases b <;> cases b' <;>
        simp only [LE.le, PlusState.le_def, worldRedirectQ, Set.mem_ofPred_eq] at hb hq ⊢
      · exact F.Q_mono_right hb hq
      · exact F.Q_mono_right hb hq
    Q_bot_bot := trivial
    Q_top_eq := fun {b} hb => by cases b <;> first | exact False.elim hb | rfl }

omit [Infinite Pr] in
private def worldRedirectWModel {S : Type*} [PartialOrder S] (M : LModel S Pr) (s₀ : S) :
    WModel (PlusState S) Pr where
  frame := worldRedirectWFrame M.frame s₀
  val := PlusState.plusVal M
  val_upper := PlusState.isUpperSet_plusVal M
  val_bot := PlusState.not_zero_mem_plusVal M
  val_top := PlusState.one_mem_plusVal M

omit [Infinite Pr] in
private lemma worldRedirectWModel_satisfies_of {S : Type*} [PartialOrder S]
    (M : LModel S Pr) (s₀ s : S) (φ : Formula Pr) :
    (worldRedirectWModel M s₀).toModel.Satisfies (.of s) φ ↔ M.toModel.Satisfies s φ := by
  induction φ generalizing s with
  | var p => exact PlusState.of_mem_plusVal M p s
  | and α β ihα ihβ => exact and_congr (ihα s) (ihβ s)
  | or α β ihα ihβ => exact or_congr (ihα s) (ihβ s)
  | neg α ihα => exact not_congr (ihα (M.frame.star s))
  | imp α β ihα ihβ =>
    rw [Model.satisfies_imp, Model.satisfies_imp]
    refine ⟨fun h t u hr ht => (ihβ u).mp (h (.of t) (.of u) hr ((ihα t).mpr ht)),
      fun h a b hr ha => ?_⟩
    obtain rfl | rfl | ⟨t, u, rfl, rfl, hstu⟩ := PlusState.of_plusR_cases hr
    · exact False.elim
        (boundedModel_not_satisfies_bot (worldRedirectWModel M s₀).toBoundedModel α ha)
    · exact boundedModel_satisfies_top (worldRedirectWModel M s₀).toBoundedModel β
    · exact (ihβ u).mpr (h t u hstu ((ihα t).mp ha))
  | box α ihα =>
    rw [Model.satisfies_box, Model.satisfies_box]
    refine ⟨fun h t hq => (ihα t).mp (h (.of t) hq), fun h b hq => ?_⟩
    cases b with
    | one => exact boundedModel_satisfies_top (worldRedirectWModel M s₀).toBoundedModel α
    | of t => exact (ihα t).mpr (h t hq)
    | zero | world => exact False.elim hq
  | boxL α ihα =>
    rw [Model.satisfies_boxL, Model.satisfies_boxL]
    refine ⟨fun h t hq => (ihα t).mp (h (.of t) hq), fun h b hq => ?_⟩
    cases b with
    | one => exact boundedModel_satisfies_top (worldRedirectWModel M s₀).toBoundedModel α
    | of t => exact (ihα t).mpr (h t hq)
    | zero | world => exact False.elim hq

omit [Infinite Pr] in
private lemma worldRedirectWModel_satisfies_world_box {S : Type*} [PartialOrder S]
    (M : LModel S Pr) (s₀ : S) (φ : Formula Pr) :
    (worldRedirectWModel M s₀).toModel.Satisfies .world (.box φ) ↔
      M.toModel.Satisfies s₀ (.box φ) := by
  rw [Model.satisfies_box, Model.satisfies_box]
  refine ⟨fun h t hq => (worldRedirectWModel_satisfies_of M s₀ t φ).mp (h (.of t) hq),
    fun h b hq => ?_⟩
  cases b with
  | one => exact boundedModel_satisfies_top (worldRedirectWModel M s₀).toBoundedModel φ
  | of t => exact (worldRedirectWModel_satisfies_of M s₀ t φ).mpr (h t hq)
  | zero | world => exact False.elim hq

private lemma worldRedirectWFrame_satisfies_rmC {S : Type*} [PartialOrder S] (F : LFrame S)
    (s₀ : S) (hF : F.SatisfiesConds Condition.rmC) :
    (worldRedirectWFrame F s₀).SatisfiesConds Condition.rmC := by
  intro c hc
  have hplus := plusWFrame_satisfiesCond F c (hF c hc)
  rw [WFrame.satisfiesCond_def, Frame.satisfiesCondWith_def] at hplus ⊢
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hplus

/-- Failure of conjunctive regularity `(CR)` in `CL`: `(p ∧ ¬p) → q` is provable in
`HilbertCL Condition.rmC`, whereas `(□p ∧ □¬p) → □q` is not. -/
theorem not_hilbertCL_cr_rmC :
    HilbertCL Condition.rmC
      (.imp (.and (.var (pVar0 : Pr)) (.neg (.var pVar0))) (.var pVar1)) ∧
    ¬ HilbertCL Condition.rmC
      (.imp (.and (.box (.var (pVar0 : Pr))) (.box (.neg (.var pVar0))))
        (.box (.var pVar1))) := by
  refine ⟨hilbertCL_of_isClassicalTautology Condition.rmC fun v => by
      simp only [evalClassical_imp, evalClassical_and, evalClassical_neg, evalClassical_var]
      cases v (.var pVar0) <;> cases v (.var pVar1) <;> rfl, ?_⟩
  obtain ⟨S, _, F, M, hC, rfl, hnot⟩ := not_valid_contradiction_explosion (Pr := Pr)
  rw [LModel.valid_imp_iff, Set.not_subset] at hnot
  obtain ⟨s₀, hs₀, hns₀⟩ := hnot
  intro hprov
  let M' := worldRedirectWModel M s₀
  have hval := hilbertCL_sound hprov M'.frame (worldRedirectWFrame_satisfies_rmC M.frame s₀ hC)
    M' rfl
  have hw := (M'.satisfies_world_imp_iff (w := .world) rfl _ _).mp
    ((M'.valid_iff _).mp hval .world rfl)
  have hboxp : M'.toModel.Satisfies .world (.box (.var pVar0)) :=
    (worldRedirectWModel_satisfies_world_box M s₀ _).mpr fun t hq =>
      ((M.toModel.satisfies_box s₀ _).mp hs₀ t hq).1
  have hboxnp : M'.toModel.Satisfies .world (.box (.neg (.var pVar0))) :=
    (worldRedirectWModel_satisfies_world_box M s₀ _).mpr fun t hq =>
      ((M.toModel.satisfies_box s₀ _).mp hs₀ t hq).2
  have hboxq : M'.toModel.Satisfies .world (.box (.var pVar1)) :=
    hw.resolve_left (not_not.mpr ⟨hboxp, hboxnp⟩)
  exact hns₀ ((worldRedirectWModel_satisfies_world_box M s₀ _).mp hboxq)

private def rm3Fusion (a b : Fin 3) : Fin 3 :=
  ⟨if a.1 + b.1 ≤ 2 then min a.1 b.1 else max a.1 b.1, by split_ifs <;> omega⟩

private def rm3Star (a : Fin 3) : Fin 3 := ⟨2 - a.1, by omega⟩

private lemma rm3_comm : ∀ a b : Fin 3, rm3Fusion a b = rm3Fusion b a := by decide
private lemma rm3_idem : ∀ a : Fin 3, rm3Fusion a a = a := by decide
private lemma rm3_assoc :
    ∀ a b c : Fin 3, rm3Fusion (rm3Fusion a b) c = rm3Fusion a (rm3Fusion b c) := by decide
private lemma rm3_mono_left :
    ∀ {a a' : Fin 3}, a' ≤ a → ∀ b : Fin 3, rm3Fusion a' b ≤ rm3Fusion a b := by decide

private def rm3LFrame : LFrame (Fin 3) where
  RSet := { p | rm3Fusion p.1 p.2.1 ≤ p.2.2 }
  star := rm3Star
  QSet := Set.univ
  QLSet := { p | 1 ≤ p.2.1 }
  R_anti_left hs hr := le_trans (rm3_mono_left hs _) hr
  R_anti_mid {s t t' u} ht hr := by
    change rm3Fusion s t' ≤ u
    change rm3Fusion s t ≤ u at hr
    rw [rm3_comm s t']; rw [rm3_comm s t] at hr; exact le_trans (rm3_mono_left ht s) hr
  R_mono_right hu hr := le_trans hr hu
  star_anti a b hab := by have h : a.1 ≤ b.1 := hab; change 2 - b.1 ≤ 2 - a.1; omega
  Q_anti_left _ h := h
  Q_mono_right _ h := h
  QL_anti_left _ h := h
  QL_mono_right {s t t'} ht h := show 1 ≤ t'.1 from le_trans h (ht : t.1 ≤ t'.1)
  L := { s | 1 ≤ s.1 }
  L_upper a b hst hs := show 1 ≤ b.1 from le_trans hs (hst : a.1 ≤ b.1)
  L_refl_witness s := ⟨⟨1, by decide⟩, by simp, (by decide : ∀ s : Fin 3, rm3Fusion 1 s ≤ s) s⟩
  L_order {s t u} hs hr :=
    (by decide : ∀ {s t u : Fin 3}, 1 ≤ s.1 → rm3Fusion s t ≤ u → t ≤ u) hs hr

private lemma rm3LFrame_satisfies_rmC : rm3LFrame.SatisfiesConds Condition.rmC := by
  intro c hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [LFrame.satisfiesCond_def, Frame.satisfiesCondWith_def, rm3LFrame, Frame.R_def,
      Set.mem_ofPred_eq]
  · exact (by decide : ∀ s : Fin 3, rm3Star (rm3Star s) = s)
  · exact fun hr =>
      (by decide : ∀ {s t u : Fin 3}, rm3Fusion s t ≤ u → rm3Fusion s (rm3Star u) ≤ rm3Star t) hr
  · intro s t u v x hr1 hr2
    refine ⟨rm3Fusion t u, ?_, le_rfl⟩; rw [← rm3_assoc]; exact le_trans (rm3_mono_left hr1 u) hr2
  · intro s t u v x hr1 hr2
    refine ⟨rm3Fusion s u, ?_, le_rfl⟩
    rw [← rm3_assoc, rm3_comm t s, rm3_assoc, ← rm3_assoc]
    exact le_trans (rm3_mono_left hr1 u) hr2
  · intro s t u hr
    refine ⟨rm3Fusion s t, ?_, le_rfl⟩; rw [← rm3_assoc, rm3_idem]; exact hr
  · exact fun {s} hs => (by decide : ∀ {s : Fin 3}, 1 ≤ s.1 → rm3Star s ≤ s) hs
  · exact (by decide : ∀ s : Fin 3, rm3Fusion s (rm3Star s) ≤ s)
  · intro s t u hr
    refine ⟨rm3Fusion s t, le_rfl, ?_⟩; rw [rm3_assoc, rm3_idem]; exact hr
  · intro s t u v x hr1 hr2
    refine ⟨rm3Fusion s u, le_rfl, ?_⟩
    rw [rm3_assoc, rm3_comm u t, ← rm3_assoc]; exact le_trans (rm3_mono_left hr1 u) hr2
  · exact fun hr => (by decide : ∀ {s t u : Fin 3}, rm3Fusion s t ≤ u → s ≤ u ∨ t ≤ u) hr

/-- Failure of necessitation `(Nec)` in `CL`: `p ∨ ¬p` is provable in `HilbertCL Condition.rmC`,
whereas `□(p ∨ ¬p)` is not. -/
theorem not_hilbertCL_nec_rmC :
    HilbertCL Condition.rmC (.or (.var (pVar0 : Pr)) (.neg (.var pVar0))) ∧
      ¬ HilbertCL Condition.rmC (.box (.or (.var (pVar0 : Pr)) (.neg (.var pVar0)))) := by
  refine ⟨hilbertCL_excluded_middle Condition.rmC _, ?_⟩
  let M : LModel (Fin 3) Pr :=
    { frame := rm3LFrame
      val := fun _ => { s | 2 ≤ s.1 }
      val_upper := fun _ a b hab ha => show 2 ≤ b.1 from le_trans ha (hab : a.1 ≤ b.1) }
  let M' := worldRedirectWModel M ⟨1, by decide⟩
  intro hprov
  have hval := hilbertCL_sound hprov M'.frame
    (worldRedirectWFrame_satisfies_rmC rm3LFrame ⟨1, by decide⟩ rm3LFrame_satisfies_rmC) M' rfl
  have hbox : M.toModel.Satisfies ⟨1, by decide⟩ (.box (.or (.var pVar0) (.neg (.var pVar0)))) :=
    (worldRedirectWModel_satisfies_world_box M ⟨1, by decide⟩ _).mp
      ((M'.valid_iff _).mp hval .world rfl)
  have h0 : M.toModel.Satisfies ⟨0, by decide⟩ (.or (.var pVar0) (.neg (.var pVar0))) :=
    (M.toModel.satisfies_box _ _).mp hbox ⟨0, by decide⟩ (by simp [M, rm3LFrame, Frame.Q_def])
  rcases h0 with hp | hnp
  · simp [M] at hp
  · simp [M, rm3LFrame, rm3Star] at hnp

private def necAllQ : PlusState (Fin 3) → PlusState (Fin 3) → Prop
  | .zero, _ => True
  | _, .one => True
  | .one, _ => False
  | _, .zero => False
  | _, _ => True

private def necAllWFrame : WFrame (PlusState (Fin 3)) :=
  { plusWFrame rm3LFrame with
    QSet := { p | necAllQ p.1 p.2 }
    Q_anti_left := by
      intro a a' b haa' h
      cases a <;> cases a' <;> cases b <;>
        simp only [LE.le, PlusState.le_def, necAllQ, Set.mem_ofPred_eq] at haa' h ⊢
    Q_mono_right := by
      intro a b b' hbb' h
      cases a <;> cases b <;> cases b' <;>
        simp only [LE.le, PlusState.le_def, necAllQ, Set.mem_ofPred_eq] at hbb' h ⊢
    Q_bot_bot := trivial
    Q_top_eq := by
      intro a ha
      cases a <;> first | exact False.elim ha | rfl }

private lemma necAllQ_one_right (a : PlusState (Fin 3)) : necAllQ a .one := by
  cases a <;> trivial

private lemma necAllWFrame_satisfies_of_rmC (c : Condition) (hc : c ∈ Condition.rmC) :
    necAllWFrame.SatisfiesCond c := by
  have hplus := plusWFrame_satisfiesCond rm3LFrame c (rm3LFrame_satisfies_rmC c hc)
  rw [WFrame.satisfiesCond_def, Frame.satisfiesCondWith_def] at hplus ⊢
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hplus

private lemma necAllWFrame_toFrame_R (a b c : PlusState (Fin 3)) :
    necAllWFrame.toFrame.R a b c = PlusState.plusR rm3LFrame.toFrame a b c := rfl

private lemma necAllWFrame_toFrame_Q (a b : PlusState (Fin 3)) :
    necAllWFrame.toFrame.Q a b = necAllQ a b := rfl

private lemma necAllWFrame_satisfiesConds :
    necAllWFrame.SatisfiesConds { c | c ≠ .condNec } := by
  intro c hnec
  cases c with
  | condDN => exact necAllWFrame_satisfies_of_rmC .condDN Condition.condDN_mem_rmC
  | condCp => exact necAllWFrame_satisfies_of_rmC .condCp Condition.condCp_mem_rmC
  | condWB => exact necAllWFrame_satisfies_of_rmC .condWB Condition.condWB_mem_rmC
  | condX => exact necAllWFrame_satisfies_of_rmC .condX Condition.condX_mem_rmC
  | condRd => exact necAllWFrame_satisfies_of_rmC .condRd Condition.condRd_mem_rmC
  | condB => exact necAllWFrame_satisfies_of_rmC .condB Condition.condB_mem_rmC
  | condCB => exact necAllWFrame_satisfies_of_rmC .condCB Condition.condCB_mem_rmC
  | condW => exact necAllWFrame_satisfies_of_rmC .condW Condition.condW_mem_rmC
  | condC => exact necAllWFrame_satisfies_of_rmC .condC Condition.condC_mem_rmC
  | condM => exact necAllWFrame_satisfies_of_rmC .condM Condition.condM_mem_rmC
  | condER =>
    have her := plusWFrame_satisfiesCond rm3LFrame .condER
      (rm3LFrame.satisfiesCond_condER_of_condC (rm3LFrame_satisfies_rmC .condC
        Condition.condC_mem_rmC))
    rw [WFrame.satisfiesCond_def, Frame.satisfiesCondWith_def] at her ⊢
    exact her
  | condNec => exact (hnec rfl).elim
  | condBoxT =>
    rw [WFrame.satisfiesCond_def, Frame.satisfiesCondWith_def]
    intro a
    cases a <;> trivial
  | condBoxD =>
    rw [WFrame.satisfiesCond_def, Frame.satisfiesCondWith_def]
    intro a
    cases a with
    | zero => exact ⟨.one, trivial, trivial⟩
    | one => exact ⟨.zero, trivial, trivial⟩
    | world => exact ⟨.world, trivial, trivial⟩
    | of s => exact ⟨.of s, trivial, trivial⟩
  | condBox4 =>
    rw [WFrame.satisfiesCond_def, Frame.satisfiesCondWith_def]
    intro a b c h1 h2
    cases a <;> cases b <;> cases c <;>
      simp only [necAllWFrame_toFrame_Q, necAllQ] at h1 h2 ⊢
  | condBox5 =>
    rw [WFrame.satisfiesCond_def, Frame.satisfiesCondWith_def]
    intro a b c h1 h2
    cases a <;> cases b <;> cases c <;>
      simp only [necAllWFrame, plusWFrame_star, PlusState.plusStar_def, necAllQ, Frame.Q_def,
        Set.mem_ofPred_eq] at h1 h2 ⊢
  | condBoxK =>
    rw [WFrame.satisfiesCond_def, Frame.satisfiesCondWith_def]
    intro a b c x h1 h2
    simp only [necAllWFrame_toFrame_R, necAllWFrame_toFrame_Q] at h1 h2 ⊢
    cases c with
    | one =>
      exact ⟨.one, .one, necAllQ_one_right b, necAllQ_one_right a,
        PlusState.plusR_one_right _ _ _⟩
    | zero =>
      have hx : x = .zero := by
        cases x <;> first | exact False.elim h2 | rfl
      subst hx
      rcases PlusState.plusR_zero_cases h1 with rfl | rfl
      · exact ⟨.one, .zero, necAllQ_one_right b, trivial, PlusState.plusR_zero_left _ _ _⟩
      · exact ⟨.zero, .one, trivial, necAllQ_one_right a,
          PlusState.plusR_zero_mid rm3LFrame.toFrame _ _⟩
    | world =>
      cases a with
      | zero =>
        exact ⟨.one, .zero, necAllQ_one_right b, trivial, PlusState.plusR_zero_left _ _ _⟩
      | one =>
        cases b with
        | zero =>
          exact ⟨.zero, .one, trivial, necAllQ_one_right .one,
            PlusState.plusR_zero_mid rm3LFrame.toFrame _ _⟩
        | _ =>
          have hx : x = .one := by
            cases x <;> first | exact False.elim h1 | rfl
          subst hx
          exact False.elim h2
      | world | of s =>
        cases b with
        | zero =>
          exact ⟨.zero, .one, trivial, necAllQ_one_right _,
            PlusState.plusR_zero_mid rm3LFrame.toFrame _ _⟩
        | one =>
          have hx : x = .one := by
            cases x <;> first | exact False.elim h1 | rfl
          subst hx
          exact False.elim h2
        | world | of t => exact ⟨.world, .world, trivial, trivial, PlusState.plusR_world _⟩
    | of u =>
      cases a with
      | zero =>
        exact ⟨.one, .zero, necAllQ_one_right b, trivial, PlusState.plusR_zero_left _ _ _⟩
      | one =>
        cases b with
        | zero =>
          exact ⟨.zero, .one, trivial, necAllQ_one_right .one,
            PlusState.plusR_zero_mid rm3LFrame.toFrame _ _⟩
        | _ =>
          have hx : x = .one := by
            cases x <;> first | exact False.elim h1 | rfl
          subst hx
          exact False.elim h2
      | world | of s =>
        cases b with
        | zero =>
          exact ⟨.zero, .one, trivial, necAllQ_one_right _,
            PlusState.plusR_zero_mid rm3LFrame.toFrame _ _⟩
        | one =>
          have hx : x = .one := by
            cases x <;> first | exact False.elim h1 | rfl
          subst hx
          exact False.elim h2
        | world | of t =>
          refine ⟨.of ⟨0, by decide⟩, .of ⟨0, by decide⟩, trivial, trivial, ?_⟩
          change rm3Fusion ⟨0, by decide⟩ ⟨0, by decide⟩ ≤ u
          exact (by decide : ∀ u : Fin 3, rm3Fusion ⟨0, by decide⟩ ⟨0, by decide⟩ ≤ u) u

/-- Failure of necessitation `(Nec)` in `CL` for every modular condition set `C` not containing
`Condition.condNec`: `p ∨ ¬p` is provable in `HilbertCL C`, whereas `□(p ∨ ¬p)` is not. -/
theorem not_hilbertCL_nec {C : Set Condition} (hNec : .condNec ∉ C) :
    HilbertCL C (.or (.var (pVar0 : Pr)) (.neg (.var pVar0))) ∧
      ¬ HilbertCL C (.box (.or (.var (pVar0 : Pr)) (.neg (.var pVar0)))) := by
  refine ⟨hilbertCL_excluded_middle C _, ?_⟩
  let M₀ : LModel (Fin 3) Pr :=
    { frame := rm3LFrame
      val := fun _ => { s | 2 ≤ s.1 }
      val_upper := fun _ a b hab ha => show 2 ≤ b.1 from le_trans ha (hab : a.1 ≤ b.1) }
  let M : WModel (PlusState (Fin 3)) Pr :=
    { frame := necAllWFrame
      val := PlusState.plusVal M₀
      val_upper := PlusState.isUpperSet_plusVal M₀
      val_bot := PlusState.not_zero_mem_plusVal M₀
      val_top := PlusState.one_mem_plusVal M₀ }
  intro hprov
  have hC : necAllWFrame.SatisfiesConds C :=
    fun c hc => necAllWFrame_satisfiesConds c (fun h => hNec (h ▸ hc))
  have hval := hilbertCL_sound hprov necAllWFrame hC M rfl
  have hbox : M.toModel.Satisfies .world (.box (.or (.var pVar0) (.neg (.var pVar0)))) :=
    (M.valid_iff _).mp hval .world rfl
  have h0 : M.toModel.Satisfies (.of ⟨0, by decide⟩) (.or (.var pVar0) (.neg (.var pVar0))) :=
    (M.toModel.satisfies_box _ _).mp hbox (.of ⟨0, by decide⟩) trivial
  rcases h0 with hp | hnp
  · simp [M, M₀] at hp
  · simp [M, M₀, necAllWFrame, rm3LFrame, rm3Star] at hnp

end EmbeddingAndRelevantReasoning

end Papers.arxiv_2206_03109
