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

public import Papers.arxiv_2206_03109.SyntaxSemantics
public import Mathlib.Data.Fintype.EquivFin

/-!
# Hilbert Calculi and Derived List Calculus for Bimodal Relevant Logics

Hilbert-style axiom systems `HilbertL C` for modular extensions `L` of `BM.C`, together with
derived axiom schemas, inference combinators, non-empty list-connective calculi, and closure
under the conjunctive regularity meta-rule `(CR)`.

## Main declarations

- `Papers.arxiv_2206_03109.pVar0`, `Papers.arxiv_2206_03109.pVar1`,
  `Papers.arxiv_2206_03109.pVar2`: canonical distinct variables from `[Infinite Pr]`.
- `Papers.arxiv_2206_03109.IsBaseAxiomL`, `Papers.arxiv_2206_03109.condAxiom`,
  `Papers.arxiv_2206_03109.boxDPaperAxiom`, `Papers.arxiv_2206_03109.HilbertL`:
  base axioms `(a1)`–`(a12)`, modular condition axioms, and Hilbert derivability `⊢_L φ`.
- `Papers.arxiv_2206_03109.subst3`: three-variable substitution map on `Pr`.
- `Papers.arxiv_2206_03109.hilbertL_conjunctive_regularity`: closure of every `HilbertL C`
  under the conjunctive regularity meta-rule `(CR)`.

## Source correspondence

Corresponds to Section 2 (`main.tex:180–236`) and Section 3 (`main.tex:257–260`) of
`arXiv:2206.03109v1`:
- Definition 2.7 (`main.tex:180–202`): `IsBaseAxiomL`, `condAxiom`, `HilbertL`.
- Figure 1 (`main.tex:208–236`) & Footnote 4 (`main.tex:414`): `condAxiom`, `boxDPaperAxiom`.
- Section 3 (`main.tex:257–260`, `(CR)`): `hilbertL_box_and_left`,
  `hilbertL_conjunctive_regularity`.
-/

public section

namespace Papers.arxiv_2206_03109

universe u

/-! ### Canonical Propositional Variables, Axioms, and Hilbert Calculus `⊢_L` -/

section HilbertSystem

variable {Pr : Type u} [Infinite Pr]

/-- Canonical propositional variable `p₀ ∈ Pr` via `Infinite.natEmbedding Pr`. -/
@[expose] noncomputable def pVar0 : Pr :=
  Infinite.natEmbedding Pr 0

/-- Definitional unfolding of `pVar0`. -/
lemma pVar0_def : (pVar0 : Pr) = Infinite.natEmbedding Pr 0 := rfl

/-- Canonical propositional variable `p₁ ∈ Pr` via `Infinite.natEmbedding Pr`. -/
@[expose] noncomputable def pVar1 : Pr :=
  Infinite.natEmbedding Pr 1

/-- Definitional unfolding of `pVar1`. -/
lemma pVar1_def : (pVar1 : Pr) = Infinite.natEmbedding Pr 1 := rfl

/-- Canonical propositional variable `p₂ ∈ Pr` via `Infinite.natEmbedding Pr`. -/
@[expose] noncomputable def pVar2 : Pr :=
  Infinite.natEmbedding Pr 2

/-- Definitional unfolding of `pVar2`. -/
lemma pVar2_def : (pVar2 : Pr) = Infinite.natEmbedding Pr 2 := rfl

/-- Pairwise inequality `pVar0 ≠ pVar1`. -/
@[simp] lemma pVar0_ne_pVar1 : (pVar0 : Pr) ≠ pVar1 :=
  (Infinite.natEmbedding Pr).injective.ne (by decide)

/-- Pairwise inequality `pVar1 ≠ pVar0`. -/
@[simp] lemma pVar1_ne_pVar0 : (pVar1 : Pr) ≠ pVar0 :=
  pVar0_ne_pVar1.symm

/-- Pairwise inequality `pVar0 ≠ pVar2`. -/
@[simp] lemma pVar0_ne_pVar2 : (pVar0 : Pr) ≠ pVar2 :=
  (Infinite.natEmbedding Pr).injective.ne (by decide)

/-- Pairwise inequality `pVar2 ≠ pVar0`. -/
@[simp] lemma pVar2_ne_pVar0 : (pVar2 : Pr) ≠ pVar0 :=
  pVar0_ne_pVar2.symm

/-- Pairwise inequality `pVar1 ≠ pVar2`. -/
@[simp] lemma pVar1_ne_pVar2 : (pVar1 : Pr) ≠ pVar2 :=
  (Infinite.natEmbedding Pr).injective.ne (by decide)

/-- Pairwise inequality `pVar2 ≠ pVar1`. -/
@[simp] lemma pVar2_ne_pVar1 : (pVar2 : Pr) ≠ pVar1 :=
  pVar1_ne_pVar2.symm

/-- Base axioms `(a1)`–`(a12)` of the minimal conjunctively regular bimodal relevant logic
`BM.C`. -/
@[expose] def IsBaseAxiomL (φ : Formula Pr) : Prop :=
  let p : Formula Pr := .var pVar0
  let q : Formula Pr := .var pVar1
  let r : Formula Pr := .var pVar2
  φ = .imp p p ∨ φ = .imp (.neg (.and p q)) (.or (.neg p) (.neg q)) ∨
  φ = .imp (.and (.neg p) (.neg q)) (.neg (.or p q)) ∨ φ = .imp (.and p q) p ∨
  φ = .imp (.and p q) q ∨ φ = .imp p (.or p q) ∨ φ = .imp q (.or p q) ∨
  φ = .imp (.and (.imp p q) (.imp p r)) (.imp p (.and q r)) ∨
  φ = .imp (.and (.imp p r) (.imp q r)) (.imp (.or p q) r) ∨
  φ = .imp (.and p (.or q r)) (.or (.and p q) (.and p r)) ∨
  φ = .imp (.and (.box p) (.box q)) (.box (.and p q)) ∨
  φ = .imp (.and (.boxL p) (.boxL q)) (.boxL (.and p q))

/-- Definitional unfolding of `IsBaseAxiomL`. -/
lemma isBaseAxiomL_def (φ : Formula Pr) :
    IsBaseAxiomL φ =
      (let p : Formula Pr := .var pVar0
       let q : Formula Pr := .var pVar1
       let r : Formula Pr := .var pVar2
       φ = .imp p p ∨ φ = .imp (.neg (.and p q)) (.or (.neg p) (.neg q)) ∨
       φ = .imp (.and (.neg p) (.neg q)) (.neg (.or p q)) ∨ φ = .imp (.and p q) p ∨
       φ = .imp (.and p q) q ∨ φ = .imp p (.or p q) ∨ φ = .imp q (.or p q) ∨
       φ = .imp (.and (.imp p q) (.imp p r)) (.imp p (.and q r)) ∨
       φ = .imp (.and (.imp p r) (.imp q r)) (.imp (.or p q) r) ∨
       φ = .imp (.and p (.or q r)) (.or (.and p q) (.and p r)) ∨
       φ = .imp (.and (.box p) (.box q)) (.box (.and p q)) ∨
       φ = .imp (.and (.boxL p) (.boxL q)) (.boxL (.and p q))) := rfl

/-- Characterization of `IsBaseAxiomL`. -/
@[simp, grind =] lemma isBaseAxiomL_iff (φ : Formula Pr) :
    IsBaseAxiomL φ ↔
      (let p : Formula Pr := .var pVar0
       let q : Formula Pr := .var pVar1
       let r : Formula Pr := .var pVar2
       φ = .imp p p ∨ φ = .imp (.neg (.and p q)) (.or (.neg p) (.neg q)) ∨
       φ = .imp (.and (.neg p) (.neg q)) (.neg (.or p q)) ∨ φ = .imp (.and p q) p ∨
       φ = .imp (.and p q) q ∨ φ = .imp p (.or p q) ∨ φ = .imp q (.or p q) ∨
       φ = .imp (.and (.imp p q) (.imp p r)) (.imp p (.and q r)) ∨
       φ = .imp (.and (.imp p r) (.imp q r)) (.imp (.or p q) r) ∨
       φ = .imp (.and p (.or q r)) (.or (.and p q) (.and p r)) ∨
       φ = .imp (.and (.box p) (.box q)) (.box (.and p q)) ∨
       φ = .imp (.and (.boxL p) (.boxL q)) (.boxL (.and p q))) := Iff.rfl

/-- Axiom corresponding to a modular frame condition `c` (using `□p → ¬□¬p` for `condBoxD`,
and `none` for rule-only conditions `condER` and `condNec`). -/
@[expose] noncomputable def condAxiom (c : Condition) : Option (Formula Pr) :=
  let p : Formula Pr := .var pVar0
  let q : Formula Pr := .var pVar1
  let r : Formula Pr := .var pVar2
  match c with
  | .condDN => some (p.iff (.neg (.neg p)))
  | .condCp => some (.imp (.imp p q) (.imp (.neg q) (.neg p)))
  | .condWB => some (.imp (.and (.imp p q) (.imp q r)) (.imp p r))
  | .condX => some (.or p (.neg p))
  | .condRd => some (.imp (.imp p (.neg p)) (.neg p))
  | .condB => some (.imp (.imp p q) (.imp (.imp r p) (.imp r q)))
  | .condCB => some (.imp (.imp p q) (.imp (.imp q r) (.imp p r)))
  | .condW => some (.imp (.imp p (.imp p q)) (.imp p q))
  | .condC => some (.imp (.imp p (.imp q r)) (.imp q (.imp p r)))
  | .condM => some (.imp p (.imp p p))
  | .condER => none
  | .condNec => none
  | .condBoxK => some (.imp (.box (.imp p q)) (.imp (.box p) (.box q)))
  | .condBoxT => some (.imp (.box p) p)
  | .condBoxD => some (.imp (.box p) (.neg (.box (.neg p))))
  | .condBox4 => some (.imp (.box p) (.box (.box p)))
  | .condBox5 => some (.imp (.neg (.box p)) (.box (.neg (.box p))))

/-- Definitional unfolding of `condAxiom`. -/
lemma condAxiom_def (c : Condition) :
    condAxiom (Pr := Pr) c =
      (let p : Formula Pr := .var pVar0
       let q : Formula Pr := .var pVar1
       let r : Formula Pr := .var pVar2
       match c with
       | .condDN => some (p.iff (.neg (.neg p)))
       | .condCp => some (.imp (.imp p q) (.imp (.neg q) (.neg p)))
       | .condWB => some (.imp (.and (.imp p q) (.imp q r)) (.imp p r))
       | .condX => some (.or p (.neg p))
       | .condRd => some (.imp (.imp p (.neg p)) (.neg p))
       | .condB => some (.imp (.imp p q) (.imp (.imp r p) (.imp r q)))
       | .condCB => some (.imp (.imp p q) (.imp (.imp q r) (.imp p r)))
       | .condW => some (.imp (.imp p (.imp p q)) (.imp p q))
       | .condC => some (.imp (.imp p (.imp q r)) (.imp q (.imp p r)))
       | .condM => some (.imp p (.imp p p))
       | .condER => none
       | .condNec => none
       | .condBoxK => some (.imp (.box (.imp p q)) (.imp (.box p) (.box q)))
       | .condBoxT => some (.imp (.box p) p)
       | .condBoxD => some (.imp (.box p) (.neg (.box (.neg p))))
       | .condBox4 => some (.imp (.box p) (.box (.box p)))
       | .condBox5 => some (.imp (.neg (.box p)) (.box (.neg (.box p))))) := by
  cases c <;> rfl

/-- Evaluation of `condAxiom` on `.condDN`. -/
@[simp, grind =] lemma condAxiom_condDN : condAxiom (Pr := Pr) .condDN =
    some ((.var pVar0 : Formula Pr).iff (.neg (.neg (.var pVar0)))) := rfl

/-- Evaluation of `condAxiom` on `.condCp`. -/
@[simp, grind =] lemma condAxiom_condCp : condAxiom (Pr := Pr) .condCp =
    some (.imp (.imp (.var pVar0) (.var pVar1)) (.imp (.neg (.var pVar1)) (.neg (.var pVar0)))) :=
  rfl

/-- Evaluation of `condAxiom` on `.condWB`. -/
@[simp, grind =] lemma condAxiom_condWB : condAxiom (Pr := Pr) .condWB =
    some (.imp (.and (.imp (.var pVar0) (.var pVar1)) (.imp (.var pVar1) (.var pVar2)))
      (.imp (.var pVar0) (.var pVar2))) := rfl

/-- Evaluation of `condAxiom` on `.condX`. -/
@[simp, grind =] lemma condAxiom_condX :
    condAxiom (Pr := Pr) .condX = some (.or (.var pVar0) (.neg (.var pVar0))) := rfl

/-- Evaluation of `condAxiom` on `.condRd`. -/
@[simp, grind =] lemma condAxiom_condRd : condAxiom (Pr := Pr) .condRd =
    some (.imp (.imp (.var pVar0) (.neg (.var pVar0))) (.neg (.var pVar0))) := rfl

/-- Evaluation of `condAxiom` on `.condB`. -/
@[simp, grind =] lemma condAxiom_condB : condAxiom (Pr := Pr) .condB =
    some (.imp (.imp (.var pVar0) (.var pVar1))
      (.imp (.imp (.var pVar2) (.var pVar0)) (.imp (.var pVar2) (.var pVar1)))) := rfl

/-- Evaluation of `condAxiom` on `.condCB`. -/
@[simp, grind =] lemma condAxiom_condCB : condAxiom (Pr := Pr) .condCB =
    some (.imp (.imp (.var pVar0) (.var pVar1))
      (.imp (.imp (.var pVar1) (.var pVar2)) (.imp (.var pVar0) (.var pVar2)))) := rfl

/-- Evaluation of `condAxiom` on `.condW`. -/
@[simp, grind =] lemma condAxiom_condW : condAxiom (Pr := Pr) .condW =
    some (.imp (.imp (.var pVar0) (.imp (.var pVar0) (.var pVar1)))
      (.imp (.var pVar0) (.var pVar1))) := rfl

/-- Evaluation of `condAxiom` on `.condC`. -/
@[simp, grind =] lemma condAxiom_condC : condAxiom (Pr := Pr) .condC =
    some (.imp (.imp (.var pVar0) (.imp (.var pVar1) (.var pVar2)))
      (.imp (.var pVar1) (.imp (.var pVar0) (.var pVar2)))) := rfl

/-- Evaluation of `condAxiom` on `.condM`. -/
@[simp, grind =] lemma condAxiom_condM : condAxiom (Pr := Pr) .condM =
    some (.imp (.var pVar0) (.imp (.var pVar0) (.var pVar0))) := rfl

/-- Evaluation of `condAxiom` on `.condER`. -/
@[simp, grind =] lemma condAxiom_condER : condAxiom (Pr := Pr) .condER = none := rfl

/-- Evaluation of `condAxiom` on `.condNec`. -/
@[simp, grind =] lemma condAxiom_condNec : condAxiom (Pr := Pr) .condNec = none := rfl

/-- Evaluation of `condAxiom` on `.condBoxK`. -/
@[simp, grind =] lemma condAxiom_condBoxK : condAxiom (Pr := Pr) .condBoxK =
    some (.imp (.box (.imp (.var pVar0) (.var pVar1)))
      (.imp (.box (.var pVar0)) (.box (.var pVar1)))) := rfl

/-- Evaluation of `condAxiom` on `.condBoxT`. -/
@[simp, grind =] lemma condAxiom_condBoxT :
    condAxiom (Pr := Pr) .condBoxT = some (.imp (.box (.var pVar0)) (.var pVar0)) := rfl

/-- Evaluation of `condAxiom` on `.condBoxD`. -/
@[simp, grind =] lemma condAxiom_condBoxD : condAxiom (Pr := Pr) .condBoxD =
    some (.imp (.box (.var pVar0)) (.neg (.box (.neg (.var pVar0))))) := rfl

/-- Evaluation of `condAxiom` on `.condBox4`. -/
@[simp, grind =] lemma condAxiom_condBox4 : condAxiom (Pr := Pr) .condBox4 =
    some (.imp (.box (.var pVar0)) (.box (.box (.var pVar0)))) := rfl

/-- Evaluation of `condAxiom` on `.condBox5`. -/
@[simp, grind =] lemma condAxiom_condBox5 : condAxiom (Pr := Pr) .condBox5 =
    some (.imp (.neg (.box (.var pVar0))) (.box (.neg (.box (.var pVar0))))) := rfl

/-- Alternative `(□D)` formula `□¬p → ¬□p` requiring `s ≤ s**` in addition to `condBoxD` for
soundness over `L`-frames. -/
@[expose] noncomputable def boxDPaperAxiom : Formula Pr :=
  .imp (.box (.neg (.var pVar0))) (.neg (.box (.var pVar0)))

/-- Definitional unfolding of `boxDPaperAxiom`. -/
lemma boxDPaperAxiom_def :
    (boxDPaperAxiom : Formula Pr) =
      .imp (.box (.neg (.var pVar0))) (.neg (.box (.var pVar0))) := rfl

/-- Hilbert-style proof system `HilbertL C` (`⊢_L φ`) for the modular bimodal relevant logic
determined by `C : Set Condition`. -/
inductive HilbertL (C : Set Condition) : Formula Pr → Prop
  /-- Base axiom of `BM.C`. -/
  | base {φ : Formula Pr} : IsBaseAxiomL φ → HilbertL C φ
  /-- Axiom corresponding to a selected frame condition `c ∈ C`. -/
  | cond {c : Condition} {φ : Formula Pr} :
      c ∈ C → condAxiom c = some φ → HilbertL C φ
  /-- Uniform substitution rule `(US)`. -/
  | us {φ : Formula Pr} (σ : Pr → Formula Pr) :
      HilbertL C φ → HilbertL C (φ.subst σ)
  /-- Modus ponens `(MP)`. -/
  | mp {φ ψ : Formula Pr} :
      HilbertL C (.imp φ ψ) → HilbertL C φ → HilbertL C ψ
  /-- Adjunction `(Adj)`. -/
  | adj {φ ψ : Formula Pr} :
      HilbertL C φ → HilbertL C ψ → HilbertL C (.and φ ψ)
  /-- Affixing `(Aff)`. -/
  | aff {φ' φ ψ ψ' : Formula Pr} :
      HilbertL C (.imp φ' φ) → HilbertL C (.imp ψ ψ') →
        HilbertL C (.imp (.imp φ ψ) (.imp φ' ψ'))
  /-- Contraposition `(Con)`. -/
  | con {φ ψ : Formula Pr} :
      HilbertL C (.imp φ ψ) → HilbertL C (.imp (.neg ψ) (.neg φ))
  /-- Monotonicity of `□_L` `(□_L-Mon)`. -/
  | boxLMon {φ ψ : Formula Pr} :
      HilbertL C (.imp φ ψ) → HilbertL C (.imp (.boxL φ) (.boxL ψ))
  /-- Monotonicity of `□` `(□-Mon)`. -/
  | boxMon {φ ψ : Formula Pr} :
      HilbertL C (.imp φ ψ) → HilbertL C (.imp (.box φ) (.box ψ))
  /-- Optional rule `(ER)` when `.condER ∈ C`. -/
  | er {φ ψ : Formula Pr} :
      .condER ∈ C → HilbertL C φ → HilbertL C (.imp (.imp φ ψ) ψ)
  /-- Optional necessitation rule `(Nec)` when `.condNec ∈ C`. -/
  | nec {φ : Formula Pr} :
      .condNec ∈ C → HilbertL C φ → HilbertL C (.box φ)

end HilbertSystem

/-! ### Derived Axiom Schemas, Rule Combinators, and List Calculus -/

section DerivedCalculus

variable {Pr : Type u} [Infinite Pr]

/-- Three-variable substitution mapping `pVar0 ↦ φ`, `pVar1 ↦ ψ`, and all other variables
(including `pVar2`) to `χ`. -/
@[expose] noncomputable def subst3 (φ ψ χ : Formula Pr) : Pr → Formula Pr :=
  fun v => @ite _ (v = pVar0) (Classical.propDecidable _) φ
    (@ite _ (v = pVar1) (Classical.propDecidable _) ψ χ)

/-- Evaluation of `subst3` on `pVar0`. -/
@[simp] lemma subst3_pVar0 (φ ψ χ : Formula Pr) : subst3 φ ψ χ pVar0 = φ := by
  classical
  simp [subst3]

/-- Evaluation of `subst3` on `pVar1`. -/
@[simp] lemma subst3_pVar1 (φ ψ χ : Formula Pr) : subst3 φ ψ χ pVar1 = ψ := by
  classical
  simp [subst3]

/-- Evaluation of `subst3` on `pVar2`. -/
@[simp] lemma subst3_pVar2 (φ ψ χ : Formula Pr) : subst3 φ ψ χ pVar2 = χ := by
  classical
  simp [subst3]

private noncomputable def p0 : Formula Pr := .var pVar0
private noncomputable def p1 : Formula Pr := .var pVar1
private noncomputable def p2 : Formula Pr := .var pVar2

private lemma hilbertL_b3 {C : Set Condition} (φ ψ χ ax : Formula Pr)
    (hax : IsBaseAxiomL ax) : HilbertL C (ax.subst (subst3 φ ψ χ)) :=
  HilbertL.us (subst3 φ ψ χ) (HilbertL.base hax)

/-- Schema `(a1)`: `⊢_L φ → φ`. -/
theorem hilbertL_imp_refl (C : Set Condition) (φ : Formula Pr) : HilbertL C (.imp φ φ) := by
  simpa [p0] using hilbertL_b3 (C := C) φ φ φ (.imp p0 p0) (by simp [p0])

/-- Schema `(a2)`: `⊢_L ¬(φ ∧ ψ) → (¬φ ∨ ¬ψ)`. -/
theorem hilbertL_neg_and_imp (C : Set Condition) (φ ψ : Formula Pr) :
    HilbertL C (.imp (.neg (.and φ ψ)) (.or (.neg φ) (.neg ψ))) := by
  simpa [p0, p1] using hilbertL_b3 (C := C) φ ψ ψ
    (.imp (.neg (.and p0 p1)) (.or (.neg p0) (.neg p1))) (by simp [p0, p1])

/-- Schema `(a3)`: `⊢_L (¬φ ∧ ¬ψ) → ¬(φ ∨ ψ)`. -/
theorem hilbertL_and_neg_imp (C : Set Condition) (φ ψ : Formula Pr) :
    HilbertL C (.imp (.and (.neg φ) (.neg ψ)) (.neg (.or φ ψ))) := by
  simpa [p0, p1] using hilbertL_b3 (C := C) φ ψ ψ
    (.imp (.and (.neg p0) (.neg p1)) (.neg (.or p0 p1))) (by simp [p0, p1])

/-- Schema `(a4)`: `⊢_L (φ ∧ ψ) → φ`. -/
theorem hilbertL_and_left (C : Set Condition) (φ ψ : Formula Pr) :
    HilbertL C (.imp (.and φ ψ) φ) := by
  simpa [p0, p1] using hilbertL_b3 (C := C) φ ψ ψ (.imp (.and p0 p1) p0) (by simp [p0, p1])

/-- Schema `(a5)`: `⊢_L (φ ∧ ψ) → ψ`. -/
theorem hilbertL_and_right (C : Set Condition) (φ ψ : Formula Pr) :
    HilbertL C (.imp (.and φ ψ) ψ) := by
  simpa [p0, p1] using hilbertL_b3 (C := C) φ ψ ψ (.imp (.and p0 p1) p1) (by simp [p0, p1])

/-- Schema `(a6)`: `⊢_L φ → (φ ∨ ψ)`. -/
theorem hilbertL_or_left (C : Set Condition) (φ ψ : Formula Pr) :
    HilbertL C (.imp φ (.or φ ψ)) := by
  simpa [p0, p1] using hilbertL_b3 (C := C) φ ψ ψ (.imp p0 (.or p0 p1)) (by simp [p0, p1])

/-- Schema `(a7)`: `⊢_L ψ → (φ ∨ ψ)`. -/
theorem hilbertL_or_right (C : Set Condition) (φ ψ : Formula Pr) :
    HilbertL C (.imp ψ (.or φ ψ)) := by
  simpa [p0, p1] using hilbertL_b3 (C := C) φ ψ ψ (.imp p1 (.or p0 p1)) (by simp [p0, p1])

/-- Schema `(a8)`: `⊢_L ((φ → ψ) ∧ (φ → χ)) → (φ → (ψ ∧ χ))`. -/
theorem hilbertL_imp_and_distrib (C : Set Condition) (φ ψ χ : Formula Pr) :
    HilbertL C (.imp (.and (.imp φ ψ) (.imp φ χ)) (.imp φ (.and ψ χ))) := by
  simpa [p0, p1, p2] using hilbertL_b3 (C := C) φ ψ χ
    (.imp (.and (.imp p0 p1) (.imp p0 p2)) (.imp p0 (.and p1 p2))) (by simp [p0, p1, p2])

/-- Schema `(a9)`: `⊢_L ((φ → χ) ∧ (ψ → χ)) → ((φ ∨ ψ) → χ)`. -/
theorem hilbertL_or_imp_distrib (C : Set Condition) (φ ψ χ : Formula Pr) :
    HilbertL C (.imp (.and (.imp φ χ) (.imp ψ χ)) (.imp (.or φ ψ) χ)) := by
  simpa [p0, p1, p2] using hilbertL_b3 (C := C) φ ψ χ
    (.imp (.and (.imp p0 p2) (.imp p1 p2)) (.imp (.or p0 p1) p2)) (by simp [p0, p1, p2])

/-- Schema `(a10)`: `⊢_L (φ ∧ (ψ ∨ χ)) → ((φ ∧ ψ) ∨ (φ ∧ χ))`. -/
theorem hilbertL_and_distrib_or (C : Set Condition) (φ ψ χ : Formula Pr) :
    HilbertL C (.imp (.and φ (.or ψ χ)) (.or (.and φ ψ) (.and φ χ))) := by
  simpa [p0, p1, p2] using hilbertL_b3 (C := C) φ ψ χ
    (.imp (.and p0 (.or p1 p2)) (.or (.and p0 p1) (.and p0 p2))) (by simp [p0, p1, p2])

/-- Schema `(a11)`: `⊢_L (□φ ∧ □ψ) → □(φ ∧ ψ)`. -/
theorem hilbertL_box_and_imp (C : Set Condition) (φ ψ : Formula Pr) :
    HilbertL C (.imp (.and (.box φ) (.box ψ)) (.box (.and φ ψ))) := by
  simpa [p0, p1] using hilbertL_b3 (C := C) φ ψ ψ
    (.imp (.and (.box p0) (.box p1)) (.box (.and p0 p1))) (by simp [p0, p1])

/-- Schema `(a12)`: `⊢_L (□_L φ ∧ □_L ψ) → □_L(φ ∧ ψ)`. -/
theorem hilbertL_boxL_and_imp (C : Set Condition) (φ ψ : Formula Pr) :
    HilbertL C (.imp (.and (.boxL φ) (.boxL ψ)) (.boxL (.and φ ψ))) := by
  simpa [p0, p1] using hilbertL_b3 (C := C) φ ψ ψ
    (.imp (.and (.boxL p0) (.boxL p1)) (.boxL (.and p0 p1))) (by simp [p0, p1])

/-- Epistemic conjunction projection `⊢_L □(φ ∧ ψ) → □φ`. -/
theorem hilbertL_box_and_left (C : Set Condition) (φ ψ : Formula Pr) :
    HilbertL C (.imp (.box (.and φ ψ)) (.box φ)) :=
  HilbertL.boxMon (hilbertL_and_left C φ ψ)

/-- Derived transitivity rule: from `⊢_L φ → ψ` and `⊢_L ψ → χ`, infer `⊢_L φ → χ`. -/
theorem hilbertL_imp_trans {C : Set Condition} {φ ψ χ : Formula Pr}
    (h1 : HilbertL C (.imp φ ψ)) (h2 : HilbertL C (.imp ψ χ)) :
    HilbertL C (.imp φ χ) :=
  HilbertL.mp (HilbertL.aff h1 h2) (hilbertL_imp_refl C ψ)

/-- Derived conjunction introduction on the right of an implication. -/
theorem hilbertL_imp_and {C : Set Condition} {φ ψ χ : Formula Pr}
    (h1 : HilbertL C (.imp φ ψ)) (h2 : HilbertL C (.imp φ χ)) :
    HilbertL C (.imp φ (.and ψ χ)) :=
  HilbertL.mp (hilbertL_imp_and_distrib C φ ψ χ) (HilbertL.adj h1 h2)

/-- Derived disjunction elimination on the left of an implication. -/
theorem hilbertL_or_imp {C : Set Condition} {φ ψ χ : Formula Pr}
    (h1 : HilbertL C (.imp φ χ)) (h2 : HilbertL C (.imp ψ χ)) :
    HilbertL C (.imp (.or φ ψ) χ) :=
  HilbertL.mp (hilbertL_or_imp_distrib C φ ψ χ) (HilbertL.adj h1 h2)

/-- Commutativity of conjunction under relevant implication: `⊢_L (φ ∧ ψ) → (ψ ∧ φ)`. -/
theorem hilbertL_and_comm_imp (C : Set Condition) (φ ψ : Formula Pr) :
    HilbertL C (.imp (.and φ ψ) (.and ψ φ)) :=
  hilbertL_imp_and (hilbertL_and_right C φ ψ) (hilbertL_and_left C φ ψ)

/-- Commutativity of disjunction under relevant implication: `⊢_L (φ ∨ ψ) → (ψ ∨ φ)`. -/
theorem hilbertL_or_comm_imp (C : Set Condition) (φ ψ : Formula Pr) :
    HilbertL C (.imp (.or φ ψ) (.or ψ φ)) :=
  hilbertL_or_imp (hilbertL_or_right C ψ φ) (hilbertL_or_left C ψ φ)

/-- Right-hand distributivity of conjunction over disjunction:
`⊢_L ((φ ∨ ψ) ∧ χ) → ((φ ∧ χ) ∨ (ψ ∧ χ))`. -/
theorem hilbertL_or_distrib_and_right (C : Set Condition) (φ ψ χ : Formula Pr) :
    HilbertL C (.imp (.and (.or φ ψ) χ) (.or (.and φ χ) (.and ψ χ))) := by
  refine hilbertL_imp_trans (hilbertL_and_comm_imp C (.or φ ψ) χ) ?_
  refine hilbertL_imp_trans (hilbertL_and_distrib_or C χ φ ψ) ?_
  exact hilbertL_or_imp
    (hilbertL_imp_trans (hilbertL_and_comm_imp C χ φ) (hilbertL_or_left C (.and φ χ) (.and ψ χ)))
    (hilbertL_imp_trans (hilbertL_and_comm_imp C χ ψ) (hilbertL_or_right C (.and φ χ) (.and ψ χ)))

/-- De Morgan implication `⊢_L (¬φ ∨ ¬ψ) → ¬(φ ∧ ψ)`. -/
theorem hilbertL_or_neg_imp_neg_and (C : Set Condition) (φ ψ : Formula Pr) :
    HilbertL C (.imp (.or (.neg φ) (.neg ψ)) (.neg (.and φ ψ))) :=
  hilbertL_or_imp
    (HilbertL.con (hilbertL_and_left C φ ψ))
    (HilbertL.con (hilbertL_and_right C φ ψ))

/-- Modal disjunction distribution for `□`: `⊢_L (□φ ∨ □ψ) → □(φ ∨ ψ)`. -/
theorem hilbertL_box_or (C : Set Condition) (φ ψ : Formula Pr) :
    HilbertL C (.imp (.or (.box φ) (.box ψ)) (.box (.or φ ψ))) :=
  hilbertL_or_imp
    (HilbertL.boxMon (hilbertL_or_left C φ ψ))
    (HilbertL.boxMon (hilbertL_or_right C φ ψ))

/-- Modal disjunction distribution for `□_L`: `⊢_L (□_L φ ∨ □_L ψ) → □_L(φ ∨ ψ)`. -/
theorem hilbertL_boxL_or (C : Set Condition) (φ ψ : Formula Pr) :
    HilbertL C (.imp (.or (.boxL φ) (.boxL ψ)) (.boxL (.or φ ψ))) :=
  hilbertL_or_imp
    (HilbertL.boxLMon (hilbertL_or_left C φ ψ))
    (HilbertL.boxLMon (hilbertL_or_right C φ ψ))

/-- Every member of a non-empty list is implied by its conjunction `Formula.conjList1`. -/
theorem hilbertL_conjList1_imp_mem {C : Set Condition} {φ : Formula Pr}
    {l : List (Formula Pr)} {ψ : Formula Pr} (hmem : ψ ∈ φ :: l) :
    HilbertL C (.imp (Formula.conjList1 φ l) ψ) := by
  induction l generalizing φ with
  | nil => rw [List.mem_singleton] at hmem; subst hmem; exact hilbertL_imp_refl C _
  | cons χ t ih =>
    rw [Formula.conjList1_cons]
    rcases List.mem_cons.mp hmem with h | hmem'
    · subst h; exact hilbertL_and_left C _ (Formula.conjList1 χ t)
    · exact hilbertL_imp_trans (hilbertL_and_right C φ (Formula.conjList1 χ t)) (ih hmem')

/-- If `γ` implies every member of `φ :: l`, then `γ` implies `Formula.conjList1 φ l`. -/
theorem hilbertL_imp_conjList1 {C : Set Condition} {γ φ : Formula Pr}
    {l : List (Formula Pr)} (h : ∀ ψ ∈ φ :: l, HilbertL C (.imp γ ψ)) :
    HilbertL C (.imp γ (Formula.conjList1 φ l)) := by
  induction l generalizing φ with
  | nil => exact h φ List.mem_cons_self
  | cons χ t ih =>
    rw [Formula.conjList1_cons]
    exact hilbertL_imp_and (h φ List.mem_cons_self)
      (ih fun ψ hψ => h ψ (List.mem_cons_of_mem φ hψ))

/-- Every member of `φ :: l` implies its disjunction `Formula.disjList1 φ l`. -/
theorem hilbertL_mem_imp_disjList1 {C : Set Condition} {φ : Formula Pr}
    {l : List (Formula Pr)} {ψ : Formula Pr} (hmem : ψ ∈ φ :: l) :
    HilbertL C (.imp ψ (Formula.disjList1 φ l)) := by
  induction l generalizing φ with
  | nil => rw [List.mem_singleton] at hmem; subst hmem; exact hilbertL_imp_refl C _
  | cons χ t ih =>
    rw [Formula.disjList1_cons]
    rcases List.mem_cons.mp hmem with h | hmem'
    · subst h; exact hilbertL_or_left C _ (Formula.disjList1 χ t)
    · exact hilbertL_imp_trans (ih hmem') (hilbertL_or_right C φ (Formula.disjList1 χ t))

/-- If every member of `φ :: l` implies `γ`, then `Formula.disjList1 φ l` implies `γ`. -/
theorem hilbertL_disjList1_imp {C : Set Condition} {φ : Formula Pr}
    {l : List (Formula Pr)} {γ : Formula Pr} (h : ∀ ψ ∈ φ :: l, HilbertL C (.imp ψ γ)) :
    HilbertL C (.imp (Formula.disjList1 φ l) γ) := by
  induction l generalizing φ with
  | nil => exact h φ List.mem_cons_self
  | cons χ t ih =>
    rw [Formula.disjList1_cons]
    exact hilbertL_or_imp (h φ List.mem_cons_self)
      (ih fun ψ hψ => h ψ (List.mem_cons_of_mem φ hψ))

/-- If every member of `φ :: l` is provable in `HilbertL C`, so is `Formula.conjList1 φ l`. -/
theorem hilbertL_conjList1_of_forall {C : Set Condition} {φ : Formula Pr}
    {l : List (Formula Pr)} (h : ∀ ψ ∈ φ :: l, HilbertL C ψ) :
    HilbertL C (Formula.conjList1 φ l) := by
  induction l generalizing φ with
  | nil => exact h φ List.mem_cons_self
  | cons χ t ih =>
    rw [Formula.conjList1_cons]
    exact HilbertL.adj (h φ List.mem_cons_self) (ih fun ψ hψ => h ψ (List.mem_cons_of_mem φ hψ))

/-- Splitting a concatenated `conjList1` into a conjunction of two `conjList1`s. -/
theorem hilbertL_conjList1_append_imp (C : Set Condition) (φ : Formula Pr)
    (l₁ : List (Formula Pr)) (ψ : Formula Pr) (l₂ : List (Formula Pr)) :
    HilbertL C (.imp (Formula.conjList1 φ (l₁ ++ ψ :: l₂))
      (.and (Formula.conjList1 φ l₁) (Formula.conjList1 ψ l₂))) :=
  hilbertL_imp_and
    (hilbertL_imp_conjList1 fun _ h => hilbertL_conjList1_imp_mem (List.mem_append_left _ h))
    (hilbertL_imp_conjList1 fun _ h =>
      hilbertL_conjList1_imp_mem (List.mem_append_right (φ :: l₁) h))

/-- Joining a disjunction of two `disjList1`s into a concatenated `disjList1`. -/
theorem hilbertL_or_disjList1_imp_append (C : Set Condition) (φ : Formula Pr)
    (l₁ : List (Formula Pr)) (ψ : Formula Pr) (l₂ : List (Formula Pr)) :
    HilbertL C (.imp (.or (Formula.disjList1 φ l₁) (Formula.disjList1 ψ l₂))
      (Formula.disjList1 φ (l₁ ++ ψ :: l₂))) :=
  hilbertL_or_imp
    (hilbertL_disjList1_imp fun _ h => hilbertL_mem_imp_disjList1 (List.mem_append_left _ h))
    (hilbertL_disjList1_imp fun _ h =>
      hilbertL_mem_imp_disjList1 (List.mem_append_right (φ :: l₁) h))

/-- Combining a disjunction of implications `(αᵢ → βᵢ)` into an implication from `⋀ αᵢ` to
`⋁ βᵢ`. -/
theorem hilbertL_disjList1_imp_imp (C : Set Condition) (α₁ β₁ : Formula Pr)
    (l : List (Formula Pr × Formula Pr)) :
    HilbertL C (.imp
      (Formula.disjList1 (.imp α₁ β₁) (l.map fun p => .imp p.1 p.2))
      (.imp (Formula.conjList1 α₁ (l.map Prod.fst))
        (Formula.disjList1 β₁ (l.map Prod.snd)))) := by
  refine hilbertL_disjList1_imp fun γ hγ => ?_
  rcases List.mem_cons.mp hγ with rfl | hmap
  · exact HilbertL.aff (hilbertL_conjList1_imp_mem List.mem_cons_self)
      (hilbertL_mem_imp_disjList1 List.mem_cons_self)
  · obtain ⟨⟨α, β⟩, hp, rfl⟩ := List.mem_map.mp hmap
    exact HilbertL.aff
      (hilbertL_conjList1_imp_mem (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(α, β), hp, rfl⟩)))
      (hilbertL_mem_imp_disjList1 (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(α, β), hp, rfl⟩)))

private lemma hilbertL_conjList1_map_imp {C : Set Condition} (f : Formula Pr → Formula Pr)
    (hf : ∀ a b, HilbertL C (.imp (.and (f a) (f b)) (f (.and a b))))
    (φ : Formula Pr) (l : List (Formula Pr)) :
    HilbertL C (.imp (Formula.conjList1 (f φ) (l.map f)) (f (Formula.conjList1 φ l))) := by
  induction l generalizing φ with
  | nil => exact hilbertL_imp_refl C (f φ)
  | cons ψ t ih =>
    rw [List.map_cons, Formula.conjList1_cons, Formula.conjList1_cons]
    refine hilbertL_imp_trans ?_ (hf φ (Formula.conjList1 ψ t))
    exact hilbertL_imp_and (hilbertL_and_left C (f φ) _)
      (hilbertL_imp_trans (hilbertL_and_right C (f φ) _) (ih ψ))

/-- Iterated conjunctive regularity for `□`: `⊢_L ⋀ (□φᵢ) → □(⋀ φᵢ)`. -/
theorem hilbertL_conjList1_box_imp (C : Set Condition) (φ : Formula Pr)
    (l : List (Formula Pr)) :
    HilbertL C (.imp (Formula.conjList1 (.box φ) (l.map .box))
      (.box (Formula.conjList1 φ l))) :=
  hilbertL_conjList1_map_imp .box (hilbertL_box_and_imp C) φ l

/-- Conjunctive regularity meta-rule `(CR)`: from `⊢_L (φ₁ ∧ … ∧ φₙ) → ψ`, infer
`⊢_L (□φ₁ ∧ … ∧ □φₙ) → □ψ`. -/
theorem hilbertL_conjunctive_regularity {C : Set Condition} {φ : Formula Pr}
    {l : List (Formula Pr)} {ψ : Formula Pr}
    (h : HilbertL C (.imp (Formula.conjList1 φ l) ψ)) :
    HilbertL C (.imp (Formula.conjList1 (.box φ) (l.map .box)) (.box ψ)) :=
  hilbertL_imp_trans (hilbertL_conjList1_box_imp C φ l) (HilbertL.boxMon h)

/-- Iterated conjunctive regularity for `□_L`: `⊢_L ⋀ (□_L φᵢ) → □_L(⋀ φᵢ)`. -/
theorem hilbertL_conjList1_boxL_imp (C : Set Condition) (φ : Formula Pr)
    (l : List (Formula Pr)) :
    HilbertL C (.imp (Formula.conjList1 (.boxL φ) (l.map .boxL))
      (.boxL (Formula.conjList1 φ l))) :=
  hilbertL_conjList1_map_imp .boxL (hilbertL_boxL_and_imp C) φ l

private lemma hilbertL_disjList1_map_imp {C : Set Condition} (f : Formula Pr → Formula Pr)
    (hf : ∀ a b, HilbertL C (.imp a b) → HilbertL C (.imp (f a) (f b)))
    (φ : Formula Pr) (l : List (Formula Pr)) :
    HilbertL C (.imp (Formula.disjList1 (f φ) (l.map f)) (f (Formula.disjList1 φ l))) := by
  refine hilbertL_disjList1_imp fun γ hγ => ?_
  rcases List.mem_cons.mp hγ with rfl | hmap
  · exact hf _ _ (hilbertL_mem_imp_disjList1 List.mem_cons_self)
  · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hmap
    exact hf _ _ (hilbertL_mem_imp_disjList1 (List.mem_cons_of_mem φ hψ))

/-- Iterated modal disjunction distribution for `□`: `⊢_L ⋁ (□φᵢ) → □(⋁ φᵢ)`. -/
theorem hilbertL_disjList1_box_imp (C : Set Condition) (φ : Formula Pr)
    (l : List (Formula Pr)) :
    HilbertL C (.imp (Formula.disjList1 (.box φ) (l.map .box))
      (.box (Formula.disjList1 φ l))) :=
  hilbertL_disjList1_map_imp .box (fun _ _ h => HilbertL.boxMon h) φ l

/-- Iterated modal disjunction distribution for `□_L`: `⊢_L ⋁ (□_L φᵢ) → □_L(⋁ φᵢ)`. -/
theorem hilbertL_disjList1_boxL_imp (C : Set Condition) (φ : Formula Pr)
    (l : List (Formula Pr)) :
    HilbertL C (.imp (Formula.disjList1 (.boxL φ) (l.map .boxL))
      (.boxL (Formula.disjList1 φ l))) :=
  hilbertL_disjList1_map_imp .boxL (fun _ _ h => HilbertL.boxLMon h) φ l

/-- Iterated De Morgan implication: `⊢_L ⋁ (¬φᵢ) → ¬(⋀ φᵢ)`. -/
theorem hilbertL_disjList1_neg_imp (C : Set Condition) (φ : Formula Pr)
    (l : List (Formula Pr)) :
    HilbertL C (.imp (Formula.disjList1 (.neg φ) (l.map .neg))
      (.neg (Formula.conjList1 φ l))) := by
  refine hilbertL_disjList1_imp fun γ hγ => ?_
  rcases List.mem_cons.mp hγ with rfl | hmap
  · exact HilbertL.con (hilbertL_conjList1_imp_mem List.mem_cons_self)
  · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hmap
    exact HilbertL.con (hilbertL_conjList1_imp_mem (List.mem_cons_of_mem φ hψ))

/-- Iterated De Morgan implication `(a2)`: `⊢_L ¬(⋀ φᵢ) → ⋁ (¬φᵢ)`. -/
theorem hilbertL_neg_conjList1_imp (C : Set Condition) (φ : Formula Pr)
    (l : List (Formula Pr)) :
    HilbertL C (.imp (.neg (Formula.conjList1 φ l))
      (Formula.disjList1 (.neg φ) (l.map .neg))) := by
  induction l generalizing φ with
  | nil => exact hilbertL_imp_refl C (.neg φ)
  | cons ψ t ih =>
    rw [List.map_cons, Formula.conjList1_cons, Formula.disjList1_cons]
    refine hilbertL_imp_trans (hilbertL_neg_and_imp C φ (Formula.conjList1 ψ t)) ?_
    exact hilbertL_or_imp
      (hilbertL_or_left C (.neg φ) (Formula.disjList1 (.neg ψ) (t.map .neg)))
      (hilbertL_imp_trans (ih ψ)
        (hilbertL_or_right C (.neg φ) (Formula.disjList1 (.neg ψ) (t.map .neg))))

end DerivedCalculus

end Papers.arxiv_2206_03109
