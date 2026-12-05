module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Almiñana, G. Pelaitay, W. Zuluaga, "On
   Heyting algebras with negative tense operators", arXiv:2212.14756,
   https://arxiv.org/abs/2212.14756. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14756.CongruencesAndFilters
public import PaperLib.ModelTheory.UniversalAlgebra.Variety
public import PaperLib.Logic.MatrixLogic.Calculi

/-!
# Blok–Pigozzi Algebraization of IGN

Formalization of the Hilbert calculus, Lindenbaum–Tarski algebra, and Blok–Pigozzi
algebraization portion of Subsection 3.2 of *On Heyting algebras with negative tense operators*
(`arXiv:2212.14756v1`, lines 511–556; the local deduction-detachment theorems of lines 558–596 are
formalized in `Papers.«arxiv-2212.14756».LocalDeduction`).

## Main declarations

- `Fmla`, `fmlaBot`, `fmlaTop`, `fmlaSup`, `fmlaInf`, `fmlaImp`, `fmlaG`, `fmlaH`, `fmlaF`,
  `fmlaP`, `fmlaNeg`, `fmlaBiimp`, `fmlaHasimotoN`, `fmlaIterN`, `fmlaIterNMeet`, `fmlaFinInf`:
  syntactic formula constructors over `tenseHeytingLang.Term`.
- `TenseHeytingAxiom`, `tenseHeytingFinEquations`, `tenseHeytingVariety`,
  `isEquationalVariety_tenseHeytingVariety`, `mem_tenseHeytingVariety_iff`,
  `freeAlgebraTenseHeytingAlgebra`, `tenseHeytingStructure_freeAlgebra_eq`,
  `instFreeAlgebraTenseHeytingVariety`: finite equational axiomatization of `HGN` and canonical
  `TenseHeytingAlgebra` structure on relativized free algebras.
- `ignCalculus`, `ignCalculus_isFinitary`, `instIsSetFmlaLogicIGN`, `ignUnidirectionalCalculus`,
  `not_provable_unidirectional_le_f_p`: Hilbert-style calculus for `IGN` with bidirectional
  Galois rules and a 2-element `Bool` matrix refuting unidirectional algebraizability.
- `IsIGNTheory`, `ignTheoryOf`, `omegaCongruence`, `lindenbaumTenseHeytingAlgebra`,
  `EquationalConsequence`, `IsBlokPigozziAlgebraizable`, `tauTransformer`, `rhoTransformer`,
  `ign_algebraizable`: Lindenbaum–Tarski tense H-algebra and Blok–Pigozzi algebraizability of
  `IGN` with respect to `tenseHeytingVariety`.

## Source correspondence (`25_10_19.tex`, Subsection 3.2, lines 511–556)

- Hilbert-style calculus of `IGN` (`25_10_19.tex:516-535`): `ignCalculus`,
  `ignCalculus_isFinitary`, `instIsSetFmlaLogicIGN`.
- Blok–Pigozzi algebraizability (`25_10_19.tex:537-543`): `EquationalConsequence`,
  `tauTransformer`, `rhoTransformer`, `IsBlokPigozziAlgebraizable`.
- Leibniz congruence and Lemma `\label{algebra LT}` (`25_10_19.tex:544-552`): `IsIGNTheory`,
  `ignTheoryOf`, `omegaCongruence`, `mem_iff_omegaCongruence_top`,
  `lindenbaumTenseHeytingAlgebra`, `omegaCongruence_quotMk_le_iff`, `omegaCongruence_quotMk_top`.
- Theorem `\label{algebraizacion}` (`25_10_19.tex:554-556`): `ign_algebraizable`.
-/

public section

namespace Papers.arxiv_2212_14756

open FirstOrder FirstOrder.Language TenseHeytingAlgebra CategoryTheory
open scoped Papers.arxiv_2212_14756

universe u

/-! ### Formula syntax over `tenseHeytingLang` -/

/-- Formulas of `IGN` over a countable set `ℕ` of propositional variables. -/
abbrev Fmla : Type := tenseHeytingLang.Term ℕ

section TermSyntax
variable {α β : Type*}

/-- Syntactic bottom constant `⊥` in `tenseHeytingLang.Term α`. -/
def fmlaBot : tenseHeytingLang.Term α :=
  Term.func (L := tenseHeytingLang) (l := 0) (THNullary.bot : tenseHeytingLang.Functions 0) ![]
/-- Syntactic top constant `⊤` in `tenseHeytingLang.Term α`. -/
def fmlaTop : tenseHeytingLang.Term α :=
  Term.func (L := tenseHeytingLang) (l := 0) (THNullary.top : tenseHeytingLang.Functions 0) ![]
/-- Syntactic disjunction `φ ∨ ψ` in `tenseHeytingLang.Term α`. -/
def fmlaSup (φ ψ : tenseHeytingLang.Term α) : tenseHeytingLang.Term α :=
  Term.func (L := tenseHeytingLang) (l := 2) (THBin.sup : tenseHeytingLang.Functions 2) ![φ, ψ]
/-- Syntactic conjunction `φ ∧ ψ` in `tenseHeytingLang.Term α`. -/
def fmlaInf (φ ψ : tenseHeytingLang.Term α) : tenseHeytingLang.Term α :=
  Term.func (L := tenseHeytingLang) (l := 2) (THBin.inf : tenseHeytingLang.Functions 2) ![φ, ψ]
/-- Syntactic implication `φ → ψ` in `tenseHeytingLang.Term α`. -/
def fmlaImp (φ ψ : tenseHeytingLang.Term α) : tenseHeytingLang.Term α :=
  Term.func (L := tenseHeytingLang) (l := 2) (THBin.himp : tenseHeytingLang.Functions 2) ![φ, ψ]
/-- Syntactic negative tense operator `g φ` in `tenseHeytingLang.Term α`. -/
def fmlaG (φ : tenseHeytingLang.Term α) : tenseHeytingLang.Term α :=
  Term.func (L := tenseHeytingLang) (l := 1) (THUnary.tenseG : tenseHeytingLang.Functions 1) ![φ]
/-- Syntactic negative tense operator `h φ` in `tenseHeytingLang.Term α`. -/
def fmlaH (φ : tenseHeytingLang.Term α) : tenseHeytingLang.Term α :=
  Term.func (L := tenseHeytingLang) (l := 1) (THUnary.tenseH : tenseHeytingLang.Functions 1) ![φ]
/-- Syntactic negative tense operator `f φ` in `tenseHeytingLang.Term α`. -/
def fmlaF (φ : tenseHeytingLang.Term α) : tenseHeytingLang.Term α :=
  Term.func (L := tenseHeytingLang) (l := 1) (THUnary.tenseF : tenseHeytingLang.Functions 1) ![φ]
/-- Syntactic negative tense operator `p φ` in `tenseHeytingLang.Term α`. -/
def fmlaP (φ : tenseHeytingLang.Term α) : tenseHeytingLang.Term α :=
  Term.func (L := tenseHeytingLang) (l := 1) (THUnary.tenseP : tenseHeytingLang.Functions 1) ![φ]
/-- Syntactic intuitionistic negation `¬φ := φ → ⊥`. -/
def fmlaNeg (φ : tenseHeytingLang.Term α) : tenseHeytingLang.Term α := fmlaImp φ fmlaBot
/-- Syntactic bi-implication `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def fmlaBiimp (φ ψ : tenseHeytingLang.Term α) : tenseHeytingLang.Term α :=
  fmlaInf (fmlaImp φ ψ) (fmlaImp ψ φ)
/-- Syntactic Hasimoto operator `[N](φ) := ¬g(φ) ∧ ¬h(φ)`. -/
def fmlaHasimotoN (φ : tenseHeytingLang.Term α) : tenseHeytingLang.Term α :=
  fmlaInf (fmlaNeg (fmlaG φ)) (fmlaNeg (fmlaH φ))
/-- Syntactic iterated Hasimoto operator `[N]^n(φ)`. -/
def fmlaIterN : ℕ → tenseHeytingLang.Term α → tenseHeytingLang.Term α
  | 0, φ => φ | n + 1, φ => fmlaHasimotoN (fmlaIterN n φ)
/-- Syntactic cumulative meet Hasimoto operator `[N]^{(k)}(φ)`. -/
def fmlaIterNMeet : ℕ → tenseHeytingLang.Term α → tenseHeytingLang.Term α
  | 0, φ => φ | k + 1, φ => fmlaInf (fmlaIterNMeet k φ) (fmlaIterN (k + 1) φ)
/-- Syntactic finite conjunction of a list of formulas, with empty conjunction `fmlaTop`. -/
def fmlaFinInf : List (tenseHeytingLang.Term α) → tenseHeytingLang.Term α
  | [] => fmlaTop | φ :: l => fmlaInf φ (fmlaFinInf l)

private lemma fin1_eq {γ : Type*} (x : Fin 1 → γ) : ![x 0] = x := by funext i; fin_cases i; rfl
private lemma fin2_eq {γ : Type*} (x : Fin 2 → γ) : ![x 0, x 1] = x := by
  funext i; fin_cases i <;> rfl

theorem fmlaBot_def : (fmlaBot : tenseHeytingLang.Term α) = Term.func (L := tenseHeytingLang)
    (l := 0) (THNullary.bot : tenseHeytingLang.Functions 0) ![] := by unfold fmlaBot; rfl
theorem fmlaTop_def : (fmlaTop : tenseHeytingLang.Term α) = Term.func (L := tenseHeytingLang)
    (l := 0) (THNullary.top : tenseHeytingLang.Functions 0) ![] := by unfold fmlaTop; rfl
theorem fmlaSup_def (φ ψ : tenseHeytingLang.Term α) : fmlaSup φ ψ =
    Term.func (L := tenseHeytingLang) (l := 2) THBin.sup ![φ, ψ] := by unfold fmlaSup; rfl
theorem fmlaInf_def (φ ψ : tenseHeytingLang.Term α) : fmlaInf φ ψ =
    Term.func (L := tenseHeytingLang) (l := 2) THBin.inf ![φ, ψ] := by unfold fmlaInf; rfl
theorem fmlaImp_def (φ ψ : tenseHeytingLang.Term α) : fmlaImp φ ψ =
    Term.func (L := tenseHeytingLang) (l := 2) THBin.himp ![φ, ψ] := by unfold fmlaImp; rfl
theorem fmlaG_def (φ : tenseHeytingLang.Term α) : fmlaG φ =
    Term.func (L := tenseHeytingLang) (l := 1) THUnary.tenseG ![φ] := by unfold fmlaG; rfl
theorem fmlaH_def (φ : tenseHeytingLang.Term α) : fmlaH φ =
    Term.func (L := tenseHeytingLang) (l := 1) THUnary.tenseH ![φ] := by unfold fmlaH; rfl
theorem fmlaF_def (φ : tenseHeytingLang.Term α) : fmlaF φ =
    Term.func (L := tenseHeytingLang) (l := 1) THUnary.tenseF ![φ] := by unfold fmlaF; rfl
theorem fmlaP_def (φ : tenseHeytingLang.Term α) : fmlaP φ =
    Term.func (L := tenseHeytingLang) (l := 1) THUnary.tenseP ![φ] := by unfold fmlaP; rfl
theorem fmlaNeg_def (φ : tenseHeytingLang.Term α) : fmlaNeg φ = fmlaImp φ fmlaBot := by
  unfold fmlaNeg; rfl
theorem fmlaBiimp_def (φ ψ : tenseHeytingLang.Term α) :
    fmlaBiimp φ ψ = fmlaInf (fmlaImp φ ψ) (fmlaImp ψ φ) := by unfold fmlaBiimp; rfl
theorem fmlaHasimotoN_def (φ : tenseHeytingLang.Term α) :
    fmlaHasimotoN φ = fmlaInf (fmlaNeg (fmlaG φ)) (fmlaNeg (fmlaH φ)) := by
  unfold fmlaHasimotoN; rfl
@[simp, grind =] theorem fmlaIterN_zero (φ : tenseHeytingLang.Term α) : fmlaIterN 0 φ = φ := by
  unfold fmlaIterN; rfl
@[simp, grind =] theorem fmlaIterN_succ (n : ℕ) (φ : tenseHeytingLang.Term α) :
    fmlaIterN (n + 1) φ = fmlaHasimotoN (fmlaIterN n φ) := by rw [fmlaIterN]
@[simp, grind =] theorem fmlaIterNMeet_zero (φ : tenseHeytingLang.Term α) :
    fmlaIterNMeet 0 φ = φ := by unfold fmlaIterNMeet; rfl
@[simp, grind =] theorem fmlaIterNMeet_succ (k : ℕ) (φ : tenseHeytingLang.Term α) :
    fmlaIterNMeet (k + 1) φ = fmlaInf (fmlaIterNMeet k φ) (fmlaIterN (k + 1) φ) := by
  rw [fmlaIterNMeet]
@[simp, grind =] theorem fmlaFinInf_nil :
    (fmlaFinInf [] : tenseHeytingLang.Term α) = fmlaTop := by unfold fmlaFinInf; rfl
@[simp, grind =] theorem fmlaFinInf_cons (φ : tenseHeytingLang.Term α)
    (l : List (tenseHeytingLang.Term α)) :
    fmlaFinInf (φ :: l) = fmlaInf φ (fmlaFinInf l) := by rw [fmlaFinInf]

private lemma subst_func1 (u : THUnary) (φ : tenseHeytingLang.Term α)
    (σ : α → tenseHeytingLang.Term β) :
    (Term.func (L := tenseHeytingLang) (l := 1) u ![φ]).subst σ =
      Term.func (L := tenseHeytingLang) (l := 1) u ![φ.subst σ] := by
  simp only [Term.subst]; congr 1; exact (fin1_eq _).symm
private lemma subst_func2 (b : THBin) (φ ψ : tenseHeytingLang.Term α)
    (σ : α → tenseHeytingLang.Term β) :
    (Term.func (L := tenseHeytingLang) (l := 2) b ![φ, ψ]).subst σ =
      Term.func (L := tenseHeytingLang) (l := 2) b ![φ.subst σ, ψ.subst σ] := by
  simp only [Term.subst]; congr 1; exact (fin2_eq _).symm

@[simp, grind =] theorem subst_fmlaBot (σ : α → tenseHeytingLang.Term β) :
    (fmlaBot : tenseHeytingLang.Term α).subst σ = fmlaBot := by
  simp [fmlaBot_def, Term.subst, Matrix.empty_eq]
@[simp, grind =] theorem subst_fmlaTop (σ : α → tenseHeytingLang.Term β) :
    (fmlaTop : tenseHeytingLang.Term α).subst σ = fmlaTop := by
  simp [fmlaTop_def, Term.subst, Matrix.empty_eq]
@[simp, grind =] theorem subst_fmlaSup (φ ψ : tenseHeytingLang.Term α)
    (σ : α → tenseHeytingLang.Term β) : (fmlaSup φ ψ).subst σ =
      fmlaSup (φ.subst σ) (ψ.subst σ) := by simpa [fmlaSup_def] using subst_func2 .sup φ ψ σ
@[simp, grind =] theorem subst_fmlaInf (φ ψ : tenseHeytingLang.Term α)
    (σ : α → tenseHeytingLang.Term β) : (fmlaInf φ ψ).subst σ =
      fmlaInf (φ.subst σ) (ψ.subst σ) := by simpa [fmlaInf_def] using subst_func2 .inf φ ψ σ
@[simp, grind =] theorem subst_fmlaImp (φ ψ : tenseHeytingLang.Term α)
    (σ : α → tenseHeytingLang.Term β) : (fmlaImp φ ψ).subst σ =
      fmlaImp (φ.subst σ) (ψ.subst σ) := by simpa [fmlaImp_def] using subst_func2 .himp φ ψ σ
@[simp, grind =] theorem subst_fmlaG (φ : tenseHeytingLang.Term α)
    (σ : α → tenseHeytingLang.Term β) :
    (fmlaG φ).subst σ = fmlaG (φ.subst σ) := by simpa [fmlaG_def] using subst_func1 .tenseG φ σ
@[simp, grind =] theorem subst_fmlaH (φ : tenseHeytingLang.Term α)
    (σ : α → tenseHeytingLang.Term β) :
    (fmlaH φ).subst σ = fmlaH (φ.subst σ) := by simpa [fmlaH_def] using subst_func1 .tenseH φ σ
@[simp, grind =] theorem subst_fmlaF (φ : tenseHeytingLang.Term α)
    (σ : α → tenseHeytingLang.Term β) :
    (fmlaF φ).subst σ = fmlaF (φ.subst σ) := by simpa [fmlaF_def] using subst_func1 .tenseF φ σ
@[simp, grind =] theorem subst_fmlaP (φ : tenseHeytingLang.Term α)
    (σ : α → tenseHeytingLang.Term β) :
    (fmlaP φ).subst σ = fmlaP (φ.subst σ) := by simpa [fmlaP_def] using subst_func1 .tenseP φ σ
@[simp, grind =] theorem subst_fmlaNeg (φ : tenseHeytingLang.Term α)
    (σ : α → tenseHeytingLang.Term β) :
    (fmlaNeg φ).subst σ = fmlaNeg (φ.subst σ) := by simp [fmlaNeg_def]
@[simp, grind =] theorem subst_fmlaBiimp (φ ψ : tenseHeytingLang.Term α)
    (σ : α → tenseHeytingLang.Term β) :
    (fmlaBiimp φ ψ).subst σ = fmlaBiimp (φ.subst σ) (ψ.subst σ) := by simp [fmlaBiimp_def]
@[simp, grind =] theorem subst_fmlaHasimotoN (φ : tenseHeytingLang.Term α)
    (σ : α → tenseHeytingLang.Term β) :
    (fmlaHasimotoN φ).subst σ = fmlaHasimotoN (φ.subst σ) := by simp [fmlaHasimotoN_def]
@[simp, grind =] theorem subst_fmlaIterN (n : ℕ) (φ : tenseHeytingLang.Term α)
    (σ : α → tenseHeytingLang.Term β) : (fmlaIterN n φ).subst σ =
      fmlaIterN n (φ.subst σ) := by induction n with | zero => simp | succ n ih => simp [ih]
@[simp, grind =] theorem subst_fmlaIterNMeet (k : ℕ) (φ : tenseHeytingLang.Term α)
    (σ : α → tenseHeytingLang.Term β) : (fmlaIterNMeet k φ).subst σ =
      fmlaIterNMeet k (φ.subst σ) := by induction k with | zero => simp | succ k ih => simp [ih]
@[simp, grind =] theorem subst_fmlaFinInf (l : List (tenseHeytingLang.Term α))
    (σ : α → tenseHeytingLang.Term β) :
    (fmlaFinInf l).subst σ = fmlaFinInf (l.map fun φ ↦ φ.subst σ) := by
  induction l with | nil => simp | cons φ l ih => simp [ih]

section RealizeSimp
variable {A : Type*} [TenseHeytingAlgebra A]
@[simp, grind =] theorem realize_fmlaBot (v : α → A) :
    (fmlaBot : tenseHeytingLang.Term α).realize v = ⊥ := by
  rw [fmlaBot_def, Term.realize.eq_def]; exact tenseHeytingStructure_bot _
@[simp, grind =] theorem realize_fmlaTop (v : α → A) :
    (fmlaTop : tenseHeytingLang.Term α).realize v = ⊤ := by
  rw [fmlaTop_def, Term.realize.eq_def]; exact tenseHeytingStructure_top _
@[simp, grind =] theorem realize_fmlaSup (φ ψ : tenseHeytingLang.Term α) (v : α → A) :
    (fmlaSup φ ψ).realize v = φ.realize v ⊔ ψ.realize v := by
  rw [fmlaSup_def, Term.realize.eq_def]; exact tenseHeytingStructure_sup _
@[simp, grind =] theorem realize_fmlaInf (φ ψ : tenseHeytingLang.Term α) (v : α → A) :
    (fmlaInf φ ψ).realize v = φ.realize v ⊓ ψ.realize v := by
  rw [fmlaInf_def, Term.realize.eq_def]; exact tenseHeytingStructure_inf _
@[simp, grind =] theorem realize_fmlaImp (φ ψ : tenseHeytingLang.Term α) (v : α → A) :
    (fmlaImp φ ψ).realize v = φ.realize v ⇨ ψ.realize v := by
  rw [fmlaImp_def, Term.realize.eq_def]; exact tenseHeytingStructure_himp _
@[simp, grind =] theorem realize_fmlaG (φ : tenseHeytingLang.Term α) (v : α → A) :
    (fmlaG φ).realize v = tenseG (φ.realize v) := by
  rw [fmlaG_def, Term.realize.eq_def]; exact tenseHeytingStructure_tenseG _
@[simp, grind =] theorem realize_fmlaH (φ : tenseHeytingLang.Term α) (v : α → A) :
    (fmlaH φ).realize v = tenseH (φ.realize v) := by
  rw [fmlaH_def, Term.realize.eq_def]; exact tenseHeytingStructure_tenseH _
@[simp, grind =] theorem realize_fmlaF (φ : tenseHeytingLang.Term α) (v : α → A) :
    (fmlaF φ).realize v = tenseF (φ.realize v) := by
  rw [fmlaF_def, Term.realize.eq_def]; exact tenseHeytingStructure_tenseF _
@[simp, grind =] theorem realize_fmlaP (φ : tenseHeytingLang.Term α) (v : α → A) :
    (fmlaP φ).realize v = tenseP (φ.realize v) := by
  rw [fmlaP_def, Term.realize.eq_def]; exact tenseHeytingStructure_tenseP _
@[simp, grind =] theorem realize_fmlaNeg (φ : tenseHeytingLang.Term α) (v : α → A) :
    (fmlaNeg φ).realize v = (φ.realize v)ᶜ := by simp [fmlaNeg_def]
@[simp, grind =] theorem realize_fmlaBiimp (φ ψ : tenseHeytingLang.Term α) (v : α → A) :
    (fmlaBiimp φ ψ).realize v = (φ.realize v ⇨ ψ.realize v) ⊓ (ψ.realize v ⇨ φ.realize v) := by
  simp [fmlaBiimp_def]
@[simp, grind =] theorem realize_fmlaHasimotoN (φ : tenseHeytingLang.Term α) (v : α → A) :
    (fmlaHasimotoN φ).realize v = hasimotoN (φ.realize v) := by simp [fmlaHasimotoN_def]
@[simp, grind =] theorem realize_fmlaIterN (n : ℕ) (φ : tenseHeytingLang.Term α) (v : α → A) :
    (fmlaIterN n φ).realize v = iterN n (φ.realize v) := by
  induction n with | zero => simp | succ n ih => simp [ih]
@[simp, grind =] theorem realize_fmlaIterNMeet (k : ℕ) (φ : tenseHeytingLang.Term α) (v : α → A) :
    (fmlaIterNMeet k φ).realize v = iterNMeet k (φ.realize v) := by
  induction k with | zero => simp | succ k ih => simp [ih]
@[simp, grind =] theorem realize_fmlaFinInf (l : List (tenseHeytingLang.Term α)) (v : α → A) :
    (fmlaFinInf l).realize v = (l.map (fun φ ↦ φ.realize v)).foldr (· ⊓ ·) ⊤ := by
  induction l with | nil => simp | cons φ l ih => simp [ih]
end RealizeSimp
end TermSyntax

/-! ### Equational variety `tenseHeytingVariety` ($\mathcal{HGN}$) -/

/-- Enumeration of the finite equational axioms defining negative tense Heyting algebras over
`tenseHeytingLang` (Heyting algebra equational axioms together with `(T1)`–`(T8)`). -/
inductive TenseHeytingAxiom : Type
  | supComm | supAssoc | infComm | infAssoc | supInfSelf | infSupSelf | infBot | supTop
  | himpSelf | infHimp | infHimpRight | himpInf
  | t1a | t1b | t2a | t2b | t3a | t3b | t4a | t4b | t5a | t5b | t6a | t6b | t7a | t7b | t8a | t8b
  deriving DecidableEq

private def tenseHeytingAxiomEquivFin : TenseHeytingAxiom ≃ Fin 28 where
  toFun
    | .supComm => 0 | .supAssoc => 1 | .infComm => 2 | .infAssoc => 3 | .supInfSelf => 4
    | .infSupSelf => 5 | .infBot => 6 | .supTop => 7 | .himpSelf => 8 | .infHimp => 9
    | .infHimpRight => 10 | .himpInf => 11 | .t1a => 12 | .t1b => 13 | .t2a => 14 | .t2b => 15
    | .t3a => 16 | .t3b => 17 | .t4a => 18 | .t4b => 19 | .t5a => 20 | .t5b => 21
    | .t6a => 22 | .t6b => 23 | .t7a => 24 | .t7b => 25 | .t8a => 26 | .t8b => 27
  invFun i := match i.1 with
    | 0 => .supComm | 1 => .supAssoc | 2 => .infComm | 3 => .infAssoc | 4 => .supInfSelf
    | 5 => .infSupSelf | 6 => .infBot | 7 => .supTop | 8 => .himpSelf | 9 => .infHimp
    | 10 => .infHimpRight | 11 => .himpInf | 12 => .t1a | 13 => .t1b | 14 => .t2a | 15 => .t2b
    | 16 => .t3a | 17 => .t3b | 18 => .t4a | 19 => .t4b | 20 => .t5a | 21 => .t5b
    | 22 => .t6a | 23 => .t6b | 24 => .t7a | 25 => .t7b | 26 => .t8a | _ => .t8b
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFiniteTenseHeytingAxiom : Finite TenseHeytingAxiom :=
  Finite.of_equiv _ tenseHeytingAxiomEquivFin.symm

/-- Finitary `tenseHeytingLang` equation associated to each `TenseHeytingAxiom`. -/
def TenseHeytingAxiom.toFinEquation : TenseHeytingAxiom → tenseHeytingLang.FinEquation
  | .supComm => ⟨2, fmlaSup (.var 0) (.var 1), fmlaSup (.var 1) (.var 0)⟩
  | .supAssoc => ⟨3, fmlaSup (fmlaSup (.var 0) (.var 1)) (.var 2),
      fmlaSup (.var 0) (fmlaSup (.var 1) (.var 2))⟩
  | .infComm => ⟨2, fmlaInf (.var 0) (.var 1), fmlaInf (.var 1) (.var 0)⟩
  | .infAssoc => ⟨3, fmlaInf (fmlaInf (.var 0) (.var 1)) (.var 2),
      fmlaInf (.var 0) (fmlaInf (.var 1) (.var 2))⟩
  | .supInfSelf => ⟨2, fmlaSup (.var 0) (fmlaInf (.var 0) (.var 1)), .var 0⟩
  | .infSupSelf => ⟨2, fmlaInf (.var 0) (fmlaSup (.var 0) (.var 1)), .var 0⟩
  | .infBot => ⟨1, fmlaInf (.var 0) fmlaBot, fmlaBot⟩
  | .supTop => ⟨1, fmlaSup (.var 0) fmlaTop, fmlaTop⟩
  | .himpSelf => ⟨1, fmlaImp (.var 0) (.var 0), fmlaTop⟩
  | .infHimp => ⟨2, fmlaInf (.var 0) (fmlaImp (.var 0) (.var 1)), fmlaInf (.var 0) (.var 1)⟩
  | .infHimpRight => ⟨2, fmlaInf (.var 1) (fmlaImp (.var 0) (.var 1)), .var 1⟩
  | .himpInf => ⟨3, fmlaImp (.var 0) (fmlaInf (.var 1) (.var 2)),
      fmlaInf (fmlaImp (.var 0) (.var 1)) (fmlaImp (.var 0) (.var 2))⟩
  | .t1a => ⟨0, fmlaG fmlaTop, fmlaBot⟩ | .t1b => ⟨0, fmlaH fmlaTop, fmlaBot⟩
  | .t2a => ⟨0, fmlaF fmlaBot, fmlaTop⟩ | .t2b => ⟨0, fmlaP fmlaBot, fmlaTop⟩
  | .t3a => ⟨2, fmlaG (fmlaInf (.var 0) (.var 1)), fmlaSup (fmlaG (.var 0)) (fmlaG (.var 1))⟩
  | .t3b => ⟨2, fmlaH (fmlaInf (.var 0) (.var 1)), fmlaSup (fmlaH (.var 0)) (fmlaH (.var 1))⟩
  | .t4a => ⟨2, fmlaF (fmlaSup (.var 0) (.var 1)), fmlaInf (fmlaF (.var 0)) (fmlaF (.var 1))⟩
  | .t4b => ⟨2, fmlaP (fmlaSup (.var 0) (.var 1)), fmlaInf (fmlaP (.var 0)) (fmlaP (.var 1))⟩
  | .t5a => ⟨1, fmlaInf (fmlaG (fmlaH (.var 0))) (.var 0), fmlaG (fmlaH (.var 0))⟩
  | .t5b => ⟨1, fmlaInf (fmlaH (fmlaG (.var 0))) (.var 0), fmlaH (fmlaG (.var 0))⟩
  | .t6a => ⟨1, fmlaInf (.var 0) (fmlaP (fmlaF (.var 0))), .var 0⟩
  | .t6b => ⟨1, fmlaInf (.var 0) (fmlaF (fmlaP (.var 0))), .var 0⟩
  | .t7a => ⟨2, fmlaInf (fmlaInf (fmlaG (.var 0)) (fmlaF (.var 1)))
      (fmlaG (fmlaSup (.var 0) (.var 1))), fmlaInf (fmlaG (.var 0)) (fmlaF (.var 1))⟩
  | .t7b => ⟨2, fmlaInf (fmlaInf (fmlaH (.var 0)) (fmlaP (.var 1)))
      (fmlaH (fmlaSup (.var 0) (.var 1))), fmlaInf (fmlaH (.var 0)) (fmlaP (.var 1))⟩
  | .t8a => ⟨2, fmlaInf (fmlaF (fmlaInf (.var 0) (.var 1)))
      (fmlaSup (fmlaF (.var 0)) (fmlaG (.var 1))), fmlaF (fmlaInf (.var 0) (.var 1))⟩
  | .t8b => ⟨2, fmlaInf (fmlaP (fmlaInf (.var 0) (.var 1)))
      (fmlaSup (fmlaP (.var 0)) (fmlaH (.var 1))), fmlaP (fmlaInf (.var 0) (.var 1))⟩

/-- Finite set of equational axioms cutting out negative tense Heyting algebras. -/
def tenseHeytingFinEquations : Set tenseHeytingLang.FinEquation :=
  Set.range TenseHeytingAxiom.toFinEquation
theorem tenseHeytingFinEquations_def :
    tenseHeytingFinEquations = Set.range TenseHeytingAxiom.toFinEquation := by
  unfold tenseHeytingFinEquations; rfl
theorem tenseHeytingFinEquations_finite : tenseHeytingFinEquations.Finite := by
  rw [tenseHeytingFinEquations_def]; exact Set.finite_range _

/-- The equational variety `HGN` of negative tense Heyting algebras in universe `u`. -/
def tenseHeytingVariety : Set (Bundled.{u} tenseHeytingLang.Structure) :=
  modelsFinEquations tenseHeytingFinEquations
theorem tenseHeytingVariety_def :
    tenseHeytingVariety.{u} = modelsFinEquations tenseHeytingFinEquations := by
  unfold tenseHeytingVariety; rfl
/-- `tenseHeytingVariety` is an equational variety over `tenseHeytingLang`. -/
theorem isEquationalVariety_tenseHeytingVariety :
    IsEquationalVariety tenseHeytingVariety.{u} := by
  rw [tenseHeytingVariety_def]; exact isEquationalVariety_modelsFinEquations _

section VarietyEquivalence

private lemma satisfies_tenseHeytingAxiom (A : Type u) [TenseHeytingAlgebra A]
    (ax : TenseHeytingAxiom) :
    SatisfiesEquation A (ax.toFinEquation).2.1 (ax.toFinEquation).2.2 := by
  cases ax <;> rw [TenseHeytingAxiom.toFinEquation, satisfiesEquation_iff] <;> intro v
  case t7a => simp [tenseG_inf_tenseF_le_tenseG_sup]
  case t7b => simp [tenseH_inf_tenseP_le_tenseH_sup]
  case t8a => simp [tenseF_inf_le_tenseF_sup_tenseG]
  case t8b => simp [tenseP_inf_le_tenseP_sup_tenseH]
  all_goals simp [sup_comm, sup_assoc, inf_comm, inf_assoc, inf_himp_self, himp_inf_distrib,
    tenseG_inf, tenseH_inf, tenseF_sup, tenseP_sup, tenseG_tenseH_le, tenseH_tenseG_le,
    le_tenseP_tenseF, le_tenseF_tenseP]

private lemma realize_func0 {B : Type u} [tenseHeytingLang.Structure B] (c : THNullary)
    {n} (v : Fin n → B) : (Term.func (L := tenseHeytingLang) (l := 0)
      (c : tenseHeytingLang.Functions 0) ![]).realize v =
      Structure.funMap (L := tenseHeytingLang) (n := 0) c ![] := by
  rw [Term.realize.eq_def]; dsimp only; congr 1; exact Matrix.empty_eq _
private lemma realize_func1 {B : Type u} [tenseHeytingLang.Structure B] (u : THUnary)
    {n} (φ : tenseHeytingLang.Term (Fin n)) (v : Fin n → B) :
    (Term.func (L := tenseHeytingLang) (l := 1) (u : tenseHeytingLang.Functions 1) ![φ]).realize
        v = Structure.funMap (L := tenseHeytingLang) (n := 1) u ![φ.realize v] := by
  rw [Term.realize.eq_def]; dsimp only; congr 1; exact (fin1_eq _).symm
private lemma realize_func2 {B : Type u} [tenseHeytingLang.Structure B] (b : THBin)
    {n} (φ ψ : tenseHeytingLang.Term (Fin n)) (v : Fin n → B) :
    (Term.func (L := tenseHeytingLang) (l := 2) (b : tenseHeytingLang.Functions 2)
        ![φ, ψ]).realize v =
      Structure.funMap (L := tenseHeytingLang) (n := 2) b ![φ.realize v, ψ.realize v] := by
  rw [Term.realize.eq_def]; dsimp only; congr 1; exact (fin2_eq _).symm

@[instance_reducible]
private def tenseHeytingAlgebraOfSatisfiesAxioms (B : Type u) [tenseHeytingLang.Structure B]
    (h : ∀ ax : TenseHeytingAxiom,
      SatisfiesEquation B (ax.toFinEquation).2.1 (ax.toFinEquation).2.2) :
    TenseHeytingAlgebra B :=
  let botB : B := Structure.funMap (L := tenseHeytingLang) (n := 0) THNullary.bot ![]
  let topB : B := Structure.funMap (L := tenseHeytingLang) (n := 0) THNullary.top ![]
  let supB (x y : B) : B := Structure.funMap (L := tenseHeytingLang) (n := 2) THBin.sup ![x, y]
  let infB (x y : B) : B := Structure.funMap (L := tenseHeytingLang) (n := 2) THBin.inf ![x, y]
  let himpB (x y : B) : B := Structure.funMap (L := tenseHeytingLang) (n := 2) THBin.himp ![x, y]
  let gB (x : B) : B := Structure.funMap (L := tenseHeytingLang) (n := 1) THUnary.tenseG ![x]
  let hB (x : B) : B := Structure.funMap (L := tenseHeytingLang) (n := 1) THUnary.tenseH ![x]
  let fB (x : B) : B := Structure.funMap (L := tenseHeytingLang) (n := 1) THUnary.tenseF ![x]
  let pB (x : B) : B := Structure.funMap (L := tenseHeytingLang) (n := 1) THUnary.tenseP ![x]
  have eqAx (ax : TenseHeytingAxiom) {P : Prop} (v : Fin ax.toFinEquation.1 → B)
      (hP : (ax.toFinEquation.2.1.realize v = ax.toFinEquation.2.2.realize v) = P := by
        simp [TenseHeytingAxiom.toFinEquation, fmlaBot_def, fmlaTop_def, fmlaSup_def,
          fmlaInf_def, fmlaImp_def, fmlaG_def, fmlaH_def, fmlaF_def, fmlaP_def, realize_func0,
          realize_func1, realize_func2]; rfl) : P :=
    hP ▸ satisfiesEquation_iff.mp (h ax) v
  have sup_comm' (x y : B) : supB x y = supB y x := eqAx .supComm ![x, y]
  have sup_assoc' (x y z : B) : supB (supB x y) z = supB x (supB y z) := eqAx .supAssoc ![x, y, z]
  have inf_comm' (x y : B) : infB x y = infB y x := eqAx .infComm ![x, y]
  have inf_assoc' (x y z : B) : infB (infB x y) z = infB x (infB y z) := eqAx .infAssoc ![x, y, z]
  have sup_inf_self' (x y : B) : supB x (infB x y) = x := eqAx .supInfSelf ![x, y]
  have inf_sup_self' (x y : B) : infB x (supB x y) = x := eqAx .infSupSelf ![x, y]
  have inf_bot' (x : B) : infB x botB = botB := eqAx .infBot ![x]
  have sup_top' (x : B) : supB x topB = topB := eqAx .supTop ![x]
  have himp_self' (x : B) : himpB x x = topB := eqAx .himpSelf ![x]
  have inf_himp' (x y : B) : infB x (himpB x y) = infB x y := eqAx .infHimp ![x, y]
  have inf_himp_right' (x y : B) : infB y (himpB x y) = y := eqAx .infHimpRight ![x, y]
  have himp_inf' (x y z : B) : himpB x (infB y z) = infB (himpB x y) (himpB x z) :=
    eqAx .himpInf ![x, y, z]
  have inf_idem' (x : B) : infB x x = x :=
    (congrArg (infB x) (sup_inf_self' x x)).symm.trans (inf_sup_self' x _)
  have inf_top' (x : B) : infB x topB = x := by rw [← sup_top' x, inf_sup_self']
  have le_himp_iff' (a b c : B) : infB a (himpB b c) = a ↔ infB (infB a b) c = infB a b := by
    refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
    · calc infB (infB a b) c
          = infB (infB a (infB b (himpB b c))) c := by
              rw [inf_comm' a b]; nth_rw 1 [← ha]
              rw [← inf_assoc' b a _, inf_comm' b a, inf_assoc' a b _]
        _ = infB a (infB b c) := by rw [inf_himp', inf_assoc', inf_assoc' b c c, inf_idem']
        _ = infB a b := by
              rw [← inf_himp' b c, ← inf_assoc', inf_comm' a b, inf_assoc', ha, inf_comm']
    · have h₂ : infB (himpB b a) (himpB b c) = himpB b a := by
        rw [← inf_top' (himpB b a), ← himp_self' b, ← himp_inf', ← himp_inf',
          congrArg (himpB b) ha, himp_inf', himp_self', inf_top']
      rw [← inf_himp_right' b a]; nth_rw 1 [inf_assoc', h₂]
  have t1a' : gB topB = botB := eqAx .t1a ![]
  have t1b' : hB topB = botB := eqAx .t1b ![]
  have t2a' : fB botB = topB := eqAx .t2a ![]
  have t2b' : pB botB = topB := eqAx .t2b ![]
  have t3a' (x y : B) : gB (infB x y) = supB (gB x) (gB y) := eqAx .t3a ![x, y]
  have t3b' (x y : B) : hB (infB x y) = supB (hB x) (hB y) := eqAx .t3b ![x, y]
  have t4a' (x y : B) : fB (supB x y) = infB (fB x) (fB y) := eqAx .t4a ![x, y]
  have t4b' (x y : B) : pB (supB x y) = infB (pB x) (pB y) := eqAx .t4b ![x, y]
  have t5a' (x : B) : infB (gB (hB x)) x = gB (hB x) := eqAx .t5a ![x]
  have t5b' (x : B) : infB (hB (gB x)) x = hB (gB x) := eqAx .t5b ![x]
  have t6a' (x : B) : infB x (pB (fB x)) = x := eqAx .t6a ![x]
  have t6b' (x : B) : infB x (fB (pB x)) = x := eqAx .t6b ![x]
  have t7a' (x y : B) : infB (infB (gB x) (fB y)) (gB (supB x y)) = infB (gB x) (fB y) :=
    eqAx .t7a ![x, y]
  have t7b' (x y : B) : infB (infB (hB x) (pB y)) (hB (supB x y)) = infB (hB x) (pB y) :=
    eqAx .t7b ![x, y]
  have t8a' (x y : B) : infB (fB (infB x y)) (supB (fB x) (gB y)) = fB (infB x y) :=
    eqAx .t8a ![x, y]
  have t8b' (x y : B) : infB (pB (infB x y)) (supB (pB x) (hB y)) = pB (infB x y) :=
    eqAx .t8b ![x, y]
  let hey : HeytingAlgebra B :=
    { le := fun x y ↦ infB x y = x, le_refl := inf_idem',
      le_trans := fun x y z hxy hyz ↦ by rw [← hxy, inf_assoc', hyz],
      le_antisymm := fun x y hxy hyx ↦ by rw [← hxy, inf_comm', hyx], inf := infB,
      inf_le_left := fun x y ↦ by rw [inf_comm' x y, inf_assoc', inf_idem', inf_comm'],
      inf_le_right := fun x y ↦ by rw [inf_assoc', inf_idem'],
      le_inf := fun x y z hxy hxz ↦ by rw [← inf_assoc', hxy, hxz], sup := supB,
      le_sup_left := inf_sup_self', le_sup_right := fun x y ↦ by rw [sup_comm', inf_sup_self'],
      sup_le := fun x y z hxz hyz ↦ by
        have hx : supB x z = z := by rw [← hxz, sup_comm', inf_comm', sup_inf_self']
        have hy : supB y z = z := by rw [← hyz, sup_comm', inf_comm', sup_inf_self']
        nth_rw 1 [← hx, ← hy, ← sup_assoc']; exact inf_sup_self' _ _,
      top := topB, le_top := inf_top', bot := botB, bot_le := fun x ↦ by rw [inf_comm', inf_bot'],
      himp := himpB, le_himp_iff := le_himp_iff', compl := fun x ↦ himpB x botB,
      himp_bot := fun _ ↦ rfl }
  { toHeytingAlgebra := hey, tenseG := gB, tenseH := hB, tenseF := fB, tenseP := pB,
    tenseG_top := t1a', tenseH_top := t1b', tenseF_bot := t2a', tenseP_bot := t2b',
    tenseG_inf := t3a', tenseH_inf := t3b', tenseF_sup := t4a', tenseP_sup := t4b',
    tenseG_tenseH_le := t5a', tenseH_tenseG_le := t5b',
    le_tenseP_tenseF := t6a', le_tenseF_tenseP := t6b',
    tenseG_inf_tenseF_le_tenseG_sup := t7a', tenseH_inf_tenseP_le_tenseH_sup := t7b',
    tenseF_inf_le_tenseF_sup_tenseG := t8a', tenseP_inf_le_tenseP_sup_tenseH := t8b' }

private lemma tenseHeytingStructure_ofSatisfiesAxioms_eq (B : Type u)
    [str : tenseHeytingLang.Structure B]
    (h : ∀ ax : TenseHeytingAxiom,
      SatisfiesEquation B (ax.toFinEquation).2.1 (ax.toFinEquation).2.2) :
    @tenseHeytingStructure B (tenseHeytingAlgebraOfSatisfiesAxioms B h) = str := by
  let inst : TenseHeytingAlgebra B := tenseHeytingAlgebraOfSatisfiesAxioms B h
  apply Language.Structure.ext
  · funext n sym args; match n, sym with
    | 0, THNullary.bot =>
      exact (@tenseHeytingStructure_bot B inst args).trans
        (congrArg _ (Matrix.empty_eq args).symm)
    | 0, THNullary.top =>
      exact (@tenseHeytingStructure_top B inst args).trans
        (congrArg _ (Matrix.empty_eq args).symm)
    | 1, THUnary.tenseG =>
      exact (@tenseHeytingStructure_tenseG B inst args).trans (congrArg _ (fin1_eq args))
    | 1, THUnary.tenseH =>
      exact (@tenseHeytingStructure_tenseH B inst args).trans (congrArg _ (fin1_eq args))
    | 1, THUnary.tenseF =>
      exact (@tenseHeytingStructure_tenseF B inst args).trans (congrArg _ (fin1_eq args))
    | 1, THUnary.tenseP =>
      exact (@tenseHeytingStructure_tenseP B inst args).trans (congrArg _ (fin1_eq args))
    | 2, THBin.sup =>
      exact (@tenseHeytingStructure_sup B inst args).trans (congrArg _ (fin2_eq args))
    | 2, THBin.inf =>
      exact (@tenseHeytingStructure_inf B inst args).trans (congrArg _ (fin2_eq args))
    | 2, THBin.himp =>
      exact (@tenseHeytingStructure_himp B inst args).trans (congrArg _ (fin2_eq args))
    | _ + 3, sym => exact PEmpty.elim sym
  · funext _ r; exact PEmpty.elim r

/-- A bundled `tenseHeytingLang`-structure belongs to `tenseHeytingVariety` if and only if its
carrier admits a `TenseHeytingAlgebra` instance inducing its `tenseHeytingLang.Structure`. -/
theorem mem_tenseHeytingVariety_iff {B : Bundled.{u} tenseHeytingLang.Structure} :
    B ∈ tenseHeytingVariety.{u} ↔
      ∃ inst : TenseHeytingAlgebra B, @tenseHeytingStructure B inst = B.str := by
  rcases B with ⟨A, str⟩
  change Bundled.mk A str ∈ tenseHeytingVariety.{u} ↔
    ∃ inst : TenseHeytingAlgebra A, @tenseHeytingStructure A inst = str
  refine ⟨fun hB ↦ ?_, fun ⟨inst, hstr⟩ ↦ ?_⟩
  · rw [tenseHeytingVariety_def, mem_modelsFinEquations_iff, tenseHeytingFinEquations_def] at hB
    have hax : ∀ ax : TenseHeytingAxiom,
        @SatisfiesEquation tenseHeytingLang A str _ (ax.toFinEquation).2.1
          (ax.toFinEquation).2.2 := fun ax ↦ hB ax.toFinEquation ⟨ax, rfl⟩
    exact ⟨@tenseHeytingAlgebraOfSatisfiesAxioms A str hax,
      @tenseHeytingStructure_ofSatisfiesAxioms_eq A str hax⟩
  · subst hstr
    rw [tenseHeytingVariety_def, mem_modelsFinEquations_iff, tenseHeytingFinEquations_def]
    rintro _ ⟨ax, rfl⟩; exact @satisfies_tenseHeytingAxiom A inst ax

/-- Every `TenseHeytingAlgebra` packaged with `tenseHeytingStructure` belongs to
`tenseHeytingVariety`. -/
theorem bundled_mem_tenseHeytingVariety (A : Type u) [TenseHeytingAlgebra A] :
    (⟨A, tenseHeytingStructure A⟩ : Bundled.{u} tenseHeytingLang.Structure) ∈
      tenseHeytingVariety.{u} :=
  mem_tenseHeytingVariety_iff.mpr ⟨inferInstance, rfl⟩

/-- Canonical `TenseHeytingAlgebra` structure on `FreeAlgebra V X` for any class
`V ⊆ tenseHeytingVariety`, compatible with `FreeAlgebra.instStructureFreeAlgebra`. -/
@[instance_reducible]
def freeAlgebraTenseHeytingAlgebra {V : Set (Bundled.{u} tenseHeytingLang.Structure)}
    (hV : V ⊆ tenseHeytingVariety.{u}) (X : Type*) :
    TenseHeytingAlgebra (FreeAlgebra V X) :=
  tenseHeytingAlgebraOfSatisfiesAxioms (FreeAlgebra V X) fun ax ↦
    FreeAlgebra.satisfiesEquation_of_equationalCongruence X <| by
      rw [equationalCongruence_rel]; intro A hA
      have hAV := hV hA
      rw [tenseHeytingVariety_def, mem_modelsFinEquations_iff,
        tenseHeytingFinEquations_def] at hAV
      exact hAV ax.toFinEquation ⟨ax, rfl⟩

/-- The `tenseHeytingStructure` induced by `freeAlgebraTenseHeytingAlgebra` coincides with
`FreeAlgebra.instStructureFreeAlgebra`. -/
theorem tenseHeytingStructure_freeAlgebra_eq {V : Set (Bundled.{u} tenseHeytingLang.Structure)}
    (hV : V ⊆ tenseHeytingVariety.{u}) (X : Type*) :
    @tenseHeytingStructure (FreeAlgebra V X) (freeAlgebraTenseHeytingAlgebra hV X) =
      FreeAlgebra.instStructureFreeAlgebra V X :=
  tenseHeytingStructure_ofSatisfiesAxioms_eq (FreeAlgebra V X) _

/-- Canonical `TenseHeytingAlgebra` instance on `FreeAlgebra tenseHeytingVariety X`. -/
scoped instance instFreeAlgebraTenseHeytingVariety (X : Type*) :
    TenseHeytingAlgebra (FreeAlgebra tenseHeytingVariety.{u} X) :=
  freeAlgebraTenseHeytingAlgebra Set.Subset.rfl X

end VarietyEquivalence

/-! ### Hilbert-style calculus `ignCalculus` ($\mathbf{IGN}$) and unidirectional erratum -/

/-- Enumeration of the Hilbert axiom and rule schemas of `IGN` over `tenseHeytingLang.Term ℕ`. -/
inductive IGNSchema : Type
  | axK | axS | axInfLeft | axInfRight | axInfIntro
  | axSupLeft | axSupRight | axSupElim | axExFalso | axTop
  | axTense2 | axTense3 | axTense4 | axTense5
  | ruleMP | ruleRN1 | ruleRN1Conv | ruleRN2 | ruleRN2Conv
  deriving DecidableEq

/-- `MatrixLogic.SetFmlaRule` associated to each `IGNSchema`. -/
def IGNSchema.toRule : IGNSchema → MatrixLogic.SetFmlaRule tenseHeytingLang ℕ
  | .axK => ⟨∅, fmlaImp (Term.var 0) (fmlaImp (Term.var 1) (Term.var 0))⟩
  | .axS => ⟨∅, fmlaImp (fmlaImp (Term.var 0) (fmlaImp (Term.var 1) (Term.var 2)))
      (fmlaImp (fmlaImp (Term.var 0) (Term.var 1)) (fmlaImp (Term.var 0) (Term.var 2)))⟩
  | .axInfLeft => ⟨∅, fmlaImp (fmlaInf (Term.var 0) (Term.var 1)) (Term.var 0)⟩
  | .axInfRight => ⟨∅, fmlaImp (fmlaInf (Term.var 0) (Term.var 1)) (Term.var 1)⟩
  | .axInfIntro => ⟨∅, fmlaImp (Term.var 0)
      (fmlaImp (Term.var 1) (fmlaInf (Term.var 0) (Term.var 1)))⟩
  | .axSupLeft => ⟨∅, fmlaImp (Term.var 0) (fmlaSup (Term.var 0) (Term.var 1))⟩
  | .axSupRight => ⟨∅, fmlaImp (Term.var 1) (fmlaSup (Term.var 0) (Term.var 1))⟩
  | .axSupElim => ⟨∅, fmlaImp (fmlaImp (Term.var 0) (Term.var 2))
      (fmlaImp (fmlaImp (Term.var 1) (Term.var 2))
        (fmlaImp (fmlaSup (Term.var 0) (Term.var 1)) (Term.var 2)))⟩
  | .axExFalso => ⟨∅, fmlaImp fmlaBot (Term.var 0)⟩
  | .axTop => ⟨∅, fmlaTop⟩
  | .axTense2 => ⟨∅, fmlaImp (fmlaInf (fmlaG (Term.var 0)) (fmlaF (Term.var 1)))
      (fmlaG (fmlaSup (Term.var 0) (Term.var 1)))⟩
  | .axTense3 => ⟨∅, fmlaImp (fmlaF (fmlaInf (Term.var 0) (Term.var 1)))
      (fmlaSup (fmlaF (Term.var 0)) (fmlaG (Term.var 1)))⟩
  | .axTense4 => ⟨∅, fmlaImp (fmlaInf (fmlaH (Term.var 0)) (fmlaP (Term.var 1)))
      (fmlaH (fmlaSup (Term.var 0) (Term.var 1)))⟩
  | .axTense5 => ⟨∅, fmlaImp (fmlaP (fmlaInf (Term.var 0) (Term.var 1)))
      (fmlaSup (fmlaP (Term.var 0)) (fmlaH (Term.var 1)))⟩
  | .ruleMP => ⟨{fmlaImp (Term.var 0) (Term.var 1), Term.var 0}, Term.var 1⟩
  | .ruleRN1 => ⟨{fmlaImp (Term.var 0) (fmlaF (Term.var 1))},
      fmlaImp (Term.var 1) (fmlaP (Term.var 0))⟩
  | .ruleRN1Conv => ⟨{fmlaImp (Term.var 1) (fmlaP (Term.var 0))},
      fmlaImp (Term.var 0) (fmlaF (Term.var 1))⟩
  | .ruleRN2 => ⟨{fmlaImp (fmlaG (Term.var 0)) (Term.var 1)},
      fmlaImp (fmlaH (Term.var 1)) (Term.var 0)⟩
  | .ruleRN2Conv => ⟨{fmlaImp (fmlaH (Term.var 1)) (Term.var 0)},
      fmlaImp (fmlaG (Term.var 0)) (Term.var 1)⟩

/-- Hilbert-style calculus for Intuitionistic Propositional Logic with Galois Negations (`IGN`),
equipped with bidirectional Galois rules `(RN1)`/`(RN1')` and `(RN2)`/`(RN2')`. -/
def ignCalculus : MatrixLogic.SetFmlaCalculus tenseHeytingLang ℕ where
  schemas := Set.range IGNSchema.toRule

theorem ignCalculus_def : ignCalculus = ⟨Set.range IGNSchema.toRule⟩ := by
  unfold ignCalculus; rfl

/-- Every rule schema of `ignCalculus` has finitely many premises. -/
theorem ignCalculus_isFinitary : ignCalculus.IsFinitary := by
  rw [MatrixLogic.SetFmlaCalculus.isFinitary_iff, ignCalculus_def]
  rintro _ ⟨s, rfl⟩; cases s <;> unfold IGNSchema.toRule <;> simp

/-- `SetFmlaProvable ignCalculus` is a Tarskian finitary substitution-invariant logic. -/
scoped instance instIsSetFmlaLogicIGN :
    MatrixLogic.IsSetFmlaLogic (MatrixLogic.SetFmlaProvable ignCalculus) :=
  ignCalculus.isSetFmlaLogic ignCalculus_isFinitary

/-- Algebraic matrix on a negative tense Heyting algebra `A` with designated filter `{⊤}`. -/
def tenseHeytingMatrix (A : Type*) [TenseHeytingAlgebra A] :
    MatrixLogic.LogicalMatrix tenseHeytingLang A where
  designated := {⊤}

theorem tenseHeytingMatrix_designated (A : Type*) [TenseHeytingAlgebra A] :
    (tenseHeytingMatrix A).designated = {⊤} := by unfold tenseHeytingMatrix; rfl

/-- `ignCalculus` is sound for `tenseHeytingMatrix A` on every negative tense Heyting algebra
`A`. -/
theorem ignCalculus_soundForMatrix (A : Type*) [TenseHeytingAlgebra A] :
    ignCalculus.SoundForMatrix (tenseHeytingMatrix A) := by
  rw [MatrixLogic.SetFmlaCalculus.soundForMatrix_iff, ignCalculus_def]
  rintro _ ⟨s, rfl⟩; rw [MatrixLogic.LogicalMatrix.setFmlaRel_iff]; intro v hv
  simp only [tenseHeytingMatrix_designated, Set.mem_singleton_iff] at hv ⊢
  cases s <;> simp only [IGNSchema.toRule] at hv ⊢
  case axS =>
    simp only [realize_fmlaImp, Term.realize_var, himp_eq_top_iff]
    refine le_himp_iff.mpr (le_himp_iff.mpr ?_)
    calc ((v 0 ⇨ v 1 ⇨ v 2) ⊓ (v 0 ⇨ v 1)) ⊓ v 0
        = (v 0 ⊓ (v 0 ⇨ v 1 ⇨ v 2)) ⊓ (v 0 ⊓ (v 0 ⇨ v 1)) := by ac_rfl
      _ ≤ (v 1 ⇨ v 2) ⊓ v 1 := inf_le_inf inf_himp_le inf_himp_le
      _ ≤ v 2 := (inf_comm _ _).trans_le inf_himp_le
  case axInfIntro => simp [himp_eq_top_iff, le_himp_iff]
  case axSupElim =>
    simp only [realize_fmlaImp, realize_fmlaSup, Term.realize_var, himp_eq_top_iff]
    refine le_himp_iff.mpr (le_himp_iff.mpr ?_); rw [inf_sup_left]
    exact sup_le (((inf_le_inf_right _ inf_le_left).trans_eq (inf_comm _ _)).trans inf_himp_le)
      (((inf_le_inf_right _ inf_le_right).trans_eq (inf_comm _ _)).trans inf_himp_le)
  case ruleMP =>
    have h₁ : v 0 ⇨ v 1 = ⊤ := by simpa using hv _ (Or.inl rfl)
    have h₂ : v 0 = ⊤ := by simpa using hv _ (Or.inr rfl)
    rw [h₂, top_himp] at h₁; simpa using h₁
  case ruleRN1 =>
    simpa [himp_eq_top_iff] using le_tenseP_iff_le_tenseF.mpr
      (by simpa [himp_eq_top_iff] using hv _ (Set.mem_singleton _))
  case ruleRN1Conv =>
    simpa [himp_eq_top_iff] using le_tenseP_iff_le_tenseF.mp
      (by simpa [himp_eq_top_iff] using hv _ (Set.mem_singleton _))
  case ruleRN2 =>
    simpa [himp_eq_top_iff] using tenseG_le_iff_tenseH_le.mp
      (by simpa [himp_eq_top_iff] using hv _ (Set.mem_singleton _))
  case ruleRN2Conv =>
    simpa [himp_eq_top_iff] using tenseG_le_iff_tenseH_le.mpr
      (by simpa [himp_eq_top_iff] using hv _ (Set.mem_singleton _))
  all_goals simp [himp_eq_top_iff, tenseG_inf_tenseF_le_tenseG_sup,
    tenseF_inf_le_tenseF_sup_tenseG, tenseH_inf_tenseP_le_tenseH_sup,
    tenseP_inf_le_tenseP_sup_tenseH]

/-- Algebraic soundness of `ignCalculus`: in every `TenseHeytingAlgebra`, if every hypothesis in
`Γ` evaluates to `⊤` under `v`, then any `IGN`-derivable formula `φ` evaluates to `⊤`. -/
theorem ignCalculus_sound_tenseHeytingAlgebra {A : Type*} [TenseHeytingAlgebra A]
    {Γ : Set Fmla} {φ : Fmla} (hprov : MatrixLogic.SetFmlaProvable ignCalculus Γ φ)
    (v : ℕ → A) (hv : ∀ γ ∈ Γ, γ.realize v = ⊤) : φ.realize v = ⊤ := by
  have hrel := ignCalculus.sound (ignCalculus_soundForMatrix A) hprov
  rw [MatrixLogic.LogicalMatrix.setFmlaRel_iff] at hrel
  simpa [tenseHeytingMatrix_designated] using hrel v fun γ hγ ↦ by
    simpa [tenseHeytingMatrix_designated] using hv γ hγ

/-- Unidirectional variant of `ignCalculus` retaining only the printed one-way rules
`φ → f ψ ⊳ ψ → p φ` and `g φ → ψ ⊳ h ψ → φ` (omitting their converses). -/
def ignUnidirectionalCalculus : MatrixLogic.SetFmlaCalculus tenseHeytingLang ℕ where
  schemas := (ignCalculus.erase IGNSchema.ruleRN1Conv.toRule |>.erase
    IGNSchema.ruleRN2Conv.toRule).schemas

theorem ignUnidirectionalCalculus_def : ignUnidirectionalCalculus.schemas =
    (ignCalculus.erase IGNSchema.ruleRN1Conv.toRule |>.erase
      IGNSchema.ruleRN2Conv.toRule).schemas := by unfold ignUnidirectionalCalculus; rfl

/-- A set of formulas `Γ` is an `IGN`-theory if it is deductively closed under `ignCalculus`. -/
def IsIGNTheory (Γ : Set Fmla) : Prop :=
  ∀ φ : Fmla, MatrixLogic.SetFmlaProvable ignCalculus Γ φ → φ ∈ Γ

theorem isIGNTheory_def (Γ : Set Fmla) :
    IsIGNTheory Γ = ∀ φ : Fmla, MatrixLogic.SetFmlaProvable ignCalculus Γ φ → φ ∈ Γ := by
  unfold IsIGNTheory; rfl
@[simp, grind =] theorem isIGNTheory_iff (Γ : Set Fmla) :
    IsIGNTheory Γ ↔ ∀ φ : Fmla, MatrixLogic.SetFmlaProvable ignCalculus Γ φ → φ ∈ Γ := by
  unfold IsIGNTheory; rfl

/-- Deductive closure of `Γ` under `ignCalculus`. -/
def ignTheoryOf (Γ : Set Fmla) : Set Fmla :=
  {φ : Fmla | MatrixLogic.SetFmlaProvable ignCalculus Γ φ}

theorem ignTheoryOf_def (Γ : Set Fmla) :
    ignTheoryOf Γ = {φ : Fmla | MatrixLogic.SetFmlaProvable ignCalculus Γ φ} := by
  unfold ignTheoryOf; rfl
@[simp, grind =] theorem mem_ignTheoryOf_iff {Γ : Set Fmla} {φ : Fmla} :
    φ ∈ ignTheoryOf Γ ↔ MatrixLogic.SetFmlaProvable ignCalculus Γ φ := by
  unfold ignTheoryOf; rfl

/-- `ignTheoryOf Γ` is an `IGN`-theory. -/
theorem isIGNTheory_ignTheoryOf (Γ : Set Fmla) : IsIGNTheory (ignTheoryOf Γ) := by
  rw [isIGNTheory_iff]; intro φ hφ; rw [mem_ignTheoryOf_iff]
  exact MatrixLogic.SetFmlaDeriv.cut hφ fun _ h ↦ mem_ignTheoryOf_iff.mp h

section IGNTheoryRules
variable {Γ : Set Fmla}
private lemma rule_mem (hΓ : IsIGNTheory Γ) (s : IGNSchema) (σ : ℕ → Fmla)
    (hpre : ∀ γ ∈ s.toRule.premises, γ.subst σ ∈ Γ) : s.toRule.conclusion.subst σ ∈ Γ :=
  isIGNTheory_iff _ |>.mp hΓ _ <| MatrixLogic.setFmlaProvable_iff _ _ _ |>.mpr <|
    MatrixLogic.SetFmlaDeriv.rule σ (by rw [ignCalculus_def]; exact ⟨s, rfl⟩) fun γ hγ ↦
      MatrixLogic.SetFmlaDeriv.hyp (hpre γ hγ)
private def s3 (φ ψ χ : Fmla) : ℕ → Fmla | 0 => φ | 1 => ψ | _ + 2 => χ
private lemma ax_m (hΓ : IsIGNTheory Γ) (s : IGNSchema) (hs : s.toRule.premises = ∅)
    (σ : ℕ → Fmla) : s.toRule.conclusion.subst σ ∈ Γ := rule_mem hΓ s σ (by simp [hs])
private lemma axK_m (hΓ : IsIGNTheory Γ) (φ ψ : Fmla) : fmlaImp φ (fmlaImp ψ φ) ∈ Γ := by
  simpa [IGNSchema.toRule, s3] using ax_m hΓ .axK rfl (s3 φ ψ fmlaTop)
private lemma axS_m (hΓ : IsIGNTheory Γ) (φ ψ χ : Fmla) :
    fmlaImp (fmlaImp φ (fmlaImp ψ χ)) (fmlaImp (fmlaImp φ ψ) (fmlaImp φ χ)) ∈ Γ := by
  simpa [IGNSchema.toRule, s3] using ax_m hΓ .axS rfl (s3 φ ψ χ)
private lemma axInfL_m (hΓ : IsIGNTheory Γ) (φ ψ : Fmla) : fmlaImp (fmlaInf φ ψ) φ ∈ Γ := by
  simpa [IGNSchema.toRule, s3] using ax_m hΓ .axInfLeft rfl (s3 φ ψ fmlaTop)
private lemma axInfR_m (hΓ : IsIGNTheory Γ) (φ ψ : Fmla) : fmlaImp (fmlaInf φ ψ) ψ ∈ Γ := by
  simpa [IGNSchema.toRule, s3] using ax_m hΓ .axInfRight rfl (s3 φ ψ fmlaTop)
private lemma axInfI_m (hΓ : IsIGNTheory Γ) (φ ψ : Fmla) :
    fmlaImp φ (fmlaImp ψ (fmlaInf φ ψ)) ∈ Γ := by
  simpa [IGNSchema.toRule, s3] using ax_m hΓ .axInfIntro rfl (s3 φ ψ fmlaTop)
private lemma axSupL_m (hΓ : IsIGNTheory Γ) (φ ψ : Fmla) : fmlaImp φ (fmlaSup φ ψ) ∈ Γ := by
  simpa [IGNSchema.toRule, s3] using ax_m hΓ .axSupLeft rfl (s3 φ ψ fmlaTop)
private lemma axSupR_m (hΓ : IsIGNTheory Γ) (φ ψ : Fmla) : fmlaImp ψ (fmlaSup φ ψ) ∈ Γ := by
  simpa [IGNSchema.toRule, s3] using ax_m hΓ .axSupRight rfl (s3 φ ψ fmlaTop)
private lemma axSupE_m (hΓ : IsIGNTheory Γ) (φ ψ χ : Fmla) :
    fmlaImp (fmlaImp φ χ) (fmlaImp (fmlaImp ψ χ) (fmlaImp (fmlaSup φ ψ) χ)) ∈ Γ := by
  simpa [IGNSchema.toRule, s3] using ax_m hΓ .axSupElim rfl (s3 φ ψ χ)
private lemma axEF_m (hΓ : IsIGNTheory Γ) (φ : Fmla) : fmlaImp fmlaBot φ ∈ Γ := by
  simpa [IGNSchema.toRule, s3] using ax_m hΓ .axExFalso rfl (s3 φ fmlaTop fmlaTop)
private lemma axTop_m (hΓ : IsIGNTheory Γ) : fmlaTop ∈ Γ := by
  simpa [IGNSchema.toRule] using ax_m hΓ .axTop rfl (s3 fmlaTop fmlaTop fmlaTop)
private lemma axT2_m (hΓ : IsIGNTheory Γ) (φ ψ : Fmla) :
    fmlaImp (fmlaInf (fmlaG φ) (fmlaF ψ)) (fmlaG (fmlaSup φ ψ)) ∈ Γ := by
  simpa [IGNSchema.toRule, s3] using ax_m hΓ .axTense2 rfl (s3 φ ψ fmlaTop)
private lemma axT3_m (hΓ : IsIGNTheory Γ) (φ ψ : Fmla) :
    fmlaImp (fmlaF (fmlaInf φ ψ)) (fmlaSup (fmlaF φ) (fmlaG ψ)) ∈ Γ := by
  simpa [IGNSchema.toRule, s3] using ax_m hΓ .axTense3 rfl (s3 φ ψ fmlaTop)
private lemma axT4_m (hΓ : IsIGNTheory Γ) (φ ψ : Fmla) :
    fmlaImp (fmlaInf (fmlaH φ) (fmlaP ψ)) (fmlaH (fmlaSup φ ψ)) ∈ Γ := by
  simpa [IGNSchema.toRule, s3] using ax_m hΓ .axTense4 rfl (s3 φ ψ fmlaTop)
private lemma axT5_m (hΓ : IsIGNTheory Γ) (φ ψ : Fmla) :
    fmlaImp (fmlaP (fmlaInf φ ψ)) (fmlaSup (fmlaP φ) (fmlaH ψ)) ∈ Γ := by
  simpa [IGNSchema.toRule, s3] using ax_m hΓ .axTense5 rfl (s3 φ ψ fmlaTop)
private lemma mp_m (hΓ : IsIGNTheory Γ) {φ ψ : Fmla} (himp : fmlaImp φ ψ ∈ Γ) (hφ : φ ∈ Γ) :
    ψ ∈ Γ := by
  simpa [IGNSchema.toRule, s3] using rule_mem hΓ .ruleMP (s3 φ ψ fmlaTop) fun γ hγ ↦ by
    rcases (by simpa [IGNSchema.toRule] using hγ : γ = _ ∨ γ = _) with rfl | rfl <;>
      [simpa [s3] using himp; simpa [s3] using hφ]
private lemma sR_m (hΓ : IsIGNTheory Γ) (s : IGNSchema) (σ : ℕ → Fmla) {p : Fmla}
    (hp : s.toRule.premises = {p}) (h : p.subst σ ∈ Γ) : s.toRule.conclusion.subst σ ∈ Γ :=
  rule_mem hΓ s σ fun γ hγ ↦ by
    obtain rfl : γ = p := by rw [hp, Set.mem_singleton_iff] at hγ; exact hγ
    exact h
private lemma rn1_m (hΓ : IsIGNTheory Γ) {φ ψ : Fmla} (h : fmlaImp φ (fmlaF ψ) ∈ Γ) :
    fmlaImp ψ (fmlaP φ) ∈ Γ := by
  simpa [IGNSchema.toRule, s3] using sR_m hΓ .ruleRN1 (s3 φ ψ fmlaTop) rfl (by simpa [s3])
private lemma rn1c_m (hΓ : IsIGNTheory Γ) {φ ψ : Fmla} (h : fmlaImp ψ (fmlaP φ) ∈ Γ) :
    fmlaImp φ (fmlaF ψ) ∈ Γ := by
  simpa [IGNSchema.toRule, s3] using sR_m hΓ .ruleRN1Conv (s3 φ ψ fmlaTop) rfl (by simpa [s3])
private lemma rn2_m (hΓ : IsIGNTheory Γ) {φ ψ : Fmla} (h : fmlaImp (fmlaG φ) ψ ∈ Γ) :
    fmlaImp (fmlaH ψ) φ ∈ Γ := by
  simpa [IGNSchema.toRule, s3] using sR_m hΓ .ruleRN2 (s3 φ ψ fmlaTop) rfl (by simpa [s3])
private lemma rn2c_m (hΓ : IsIGNTheory Γ) {φ ψ : Fmla} (h : fmlaImp (fmlaH ψ) φ ∈ Γ) :
    fmlaImp (fmlaG φ) ψ ∈ Γ := by
  simpa [IGNSchema.toRule, s3] using sR_m hΓ .ruleRN2Conv (s3 φ ψ fmlaTop) rfl (by simpa [s3])
private lemma imp_refl_m (hΓ : IsIGNTheory Γ) (φ : Fmla) : fmlaImp φ φ ∈ Γ :=
  mp_m hΓ (mp_m hΓ (axS_m hΓ φ (fmlaImp φ φ) φ) (axK_m hΓ φ (fmlaImp φ φ))) (axK_m hΓ φ φ)
private lemma imp_trans_m (hΓ : IsIGNTheory Γ) {φ ψ χ : Fmla}
    (h₁ : fmlaImp φ ψ ∈ Γ) (h₂ : fmlaImp ψ χ ∈ Γ) : fmlaImp φ χ ∈ Γ :=
  mp_m hΓ (mp_m hΓ (axS_m hΓ φ ψ χ) (mp_m hΓ (axK_m hΓ (fmlaImp ψ χ) φ) h₂)) h₁
private lemma imp_inf_m (hΓ : IsIGNTheory Γ) {φ ψ χ : Fmla}
    (h₁ : fmlaImp φ ψ ∈ Γ) (h₂ : fmlaImp φ χ ∈ Γ) : fmlaImp φ (fmlaInf ψ χ) ∈ Γ :=
  mp_m hΓ (mp_m hΓ (axS_m hΓ φ χ (fmlaInf ψ χ)) (imp_trans_m hΓ h₁ (axInfI_m hΓ ψ χ))) h₂
private lemma sup_imp_m (hΓ : IsIGNTheory Γ) {φ ψ χ : Fmla}
    (h₁ : fmlaImp φ χ ∈ Γ) (h₂ : fmlaImp ψ χ ∈ Γ) : fmlaImp (fmlaSup φ ψ) χ ∈ Γ :=
  mp_m hΓ (mp_m hΓ (axSupE_m hΓ φ ψ χ) h₁) h₂
private lemma le_himp_m (hΓ : IsIGNTheory Γ) {φ ψ χ : Fmla}
    (h : fmlaImp (fmlaInf φ ψ) χ ∈ Γ) : fmlaImp φ (fmlaImp ψ χ) ∈ Γ :=
  mp_m hΓ (mp_m hΓ (axS_m hΓ φ (fmlaImp ψ (fmlaInf φ ψ)) (fmlaImp ψ χ))
    (mp_m hΓ (axK_m hΓ _ φ) (mp_m hΓ (axS_m hΓ ψ (fmlaInf φ ψ) χ) (mp_m hΓ (axK_m hΓ _ ψ) h))))
    (axInfI_m hΓ φ ψ)
private lemma himp_le_m (hΓ : IsIGNTheory Γ) {φ ψ χ : Fmla}
    (h : fmlaImp φ (fmlaImp ψ χ) ∈ Γ) : fmlaImp (fmlaInf φ ψ) χ ∈ Γ :=
  mp_m hΓ (mp_m hΓ (axS_m hΓ (fmlaInf φ ψ) ψ χ) (imp_trans_m hΓ (axInfL_m hΓ φ ψ) h))
    (axInfR_m hΓ φ ψ)
end IGNTheoryRules

section UnidirectionalCounterexample
private inductive UnidirBool : Type | ff | tt deriving DecidableEq
private instance instNonemptyUnidirBool : Nonempty UnidirBool := ⟨.tt⟩
private def UnidirBool.or : UnidirBool → UnidirBool → UnidirBool | .ff, y => y | .tt, _ => .tt
private def UnidirBool.and : UnidirBool → UnidirBool → UnidirBool | .tt, y => y | .ff, _ => .ff
private def UnidirBool.imp : UnidirBool → UnidirBool → UnidirBool | .ff, _ => .tt | .tt, y => y
private instance instStructureUnidirBool : tenseHeytingLang.Structure UnidirBool where
  funMap {n} sym args := match n, sym with
    | 0, THNullary.bot => .ff | 0, THNullary.top => .tt
    | 1, THUnary.tenseG => .tt | 1, THUnary.tenseH => .ff
    | 1, THUnary.tenseF => .ff | 1, THUnary.tenseP => .tt
    | 2, THBin.sup => (args 0).or (args 1) | 2, THBin.inf => (args 0).and (args 1)
    | 2, THBin.himp => (args 0).imp (args 1) | _ + 3, sym => PEmpty.elim sym
  RelMap {_} r _ := PEmpty.elim r
private def unidirBoolMatrix : MatrixLogic.LogicalMatrix tenseHeytingLang UnidirBool := ⟨{.tt}⟩
private lemma ub_r0 {α} (c : THNullary) (v : α → UnidirBool) :
    (Term.func (L := tenseHeytingLang) (l := 0) (c : tenseHeytingLang.Functions 0) ![]).realize
      v = match c with | .bot => .ff | .top => .tt := by
  rw [Term.realize.eq_def]; cases c <;> rfl
private lemma ub_r1 {α} (u : THUnary) (φ : tenseHeytingLang.Term α) (v : α → UnidirBool) :
    (Term.func (L := tenseHeytingLang) (l := 1) (u : tenseHeytingLang.Functions 1) ![φ]).realize
      v = match u with | .tenseG | .tenseP => .tt | .tenseH | .tenseF => .ff := by
  rw [Term.realize.eq_def]; cases u <;> rfl
private lemma ub_r2 {α} (b : THBin) (φ ψ : tenseHeytingLang.Term α) (v : α → UnidirBool) :
    (Term.func (L := tenseHeytingLang) (l := 2) (b : tenseHeytingLang.Functions 2)
      ![φ, ψ]).realize v = match b with
        | .sup => (φ.realize v).or (ψ.realize v) | .inf => (φ.realize v).and (ψ.realize v)
        | .himp => (φ.realize v).imp (ψ.realize v) := by
  rw [Term.realize.eq_def]; cases b <;> rfl
private lemma ignUnidirectionalCalculus_soundForMatrix :
    ignUnidirectionalCalculus.SoundForMatrix unidirBoolMatrix := by
  rw [MatrixLogic.SetFmlaCalculus.soundForMatrix_iff, ignUnidirectionalCalculus_def,
    MatrixLogic.SetFmlaCalculus.schemas_erase, MatrixLogic.SetFmlaCalculus.schemas_erase,
    ignCalculus_def]
  rintro r ⟨⟨⟨s, rfl⟩, hnot1⟩, hnot2⟩
  rw [MatrixLogic.LogicalMatrix.setFmlaRel_iff]; intro v hv
  simp only [unidirBoolMatrix, Set.mem_singleton_iff] at hv hnot1 hnot2 ⊢
  cases s
  case axTop => simp [IGNSchema.toRule, fmlaTop_def, ub_r0]
  case ruleMP =>
    have h₁ : (v 0).imp (v 1) = .tt := by
      simpa [IGNSchema.toRule, fmlaImp_def, ub_r2] using hv _ (Or.inl rfl)
    have h₂ : v 0 = .tt := by simpa [IGNSchema.toRule] using hv _ (Or.inr rfl)
    rw [h₂] at h₁; simpa [IGNSchema.toRule, UnidirBool.imp] using h₁
  case ruleRN1Conv => exact (hnot1 rfl).elim
  case ruleRN2Conv => exact (hnot2 rfl).elim
  all_goals
    simp only [IGNSchema.toRule, fmlaImp_def, fmlaInf_def, fmlaSup_def, fmlaBot_def, fmlaG_def,
      fmlaH_def, fmlaF_def, fmlaP_def, ub_r0, ub_r1, ub_r2, Term.realize_var]
    cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl

/-- In `ignCalculus` (with bidirectional Galois rules), `x₀ → f(p(x₀))` is derivable from `∅`,
whereas in `ignUnidirectionalCalculus` (with only one-way rules) it is unprovable. -/
theorem not_provable_unidirectional_le_f_p :
    MatrixLogic.SetFmlaProvable ignCalculus ∅
      (fmlaImp (Term.var 0) (fmlaF (fmlaP (Term.var 0)))) ∧
    ¬ MatrixLogic.SetFmlaProvable ignUnidirectionalCalculus ∅
      (fmlaImp (Term.var 0) (fmlaF (fmlaP (Term.var 0)))) := by
  refine ⟨(mem_ignTheoryOf_iff).mp <|
    rn1c_m (isIGNTheory_ignTheoryOf ∅) (imp_refl_m (isIGNTheory_ignTheoryOf ∅) _), fun hprov ↦ ?_⟩
  have hrel := ignUnidirectionalCalculus.sound ignUnidirectionalCalculus_soundForMatrix hprov
  rw [MatrixLogic.LogicalMatrix.setFmlaRel_iff] at hrel
  have heval := hrel (fun _ ↦ .tt) (by simp)
  simp [unidirBoolMatrix, fmlaImp_def, fmlaF_def, ub_r2, ub_r1, UnidirBool.imp] at heval
end UnidirectionalCounterexample

/-! ### Lindenbaum–Tarski algebra and Blok–Pigozzi algebraization of $\mathbf{IGN}$ -/

section LindenbaumTarski
variable {Γ : Set Fmla}
private lemma g_anti_m (hΓ : IsIGNTheory Γ) {φ ψ : Fmla} (h : fmlaImp φ ψ ∈ Γ) :
    fmlaImp (fmlaG ψ) (fmlaG φ) ∈ Γ :=
  rn2c_m hΓ (imp_trans_m hΓ (rn2_m hΓ (imp_refl_m hΓ (fmlaG φ))) h)
private lemma h_anti_m (hΓ : IsIGNTheory Γ) {φ ψ : Fmla} (h : fmlaImp φ ψ ∈ Γ) :
    fmlaImp (fmlaH ψ) (fmlaH φ) ∈ Γ :=
  rn2_m hΓ (imp_trans_m hΓ (rn2c_m hΓ (imp_refl_m hΓ (fmlaH φ))) h)
private lemma f_anti_m (hΓ : IsIGNTheory Γ) {φ ψ : Fmla} (h : fmlaImp φ ψ ∈ Γ) :
    fmlaImp (fmlaF ψ) (fmlaF φ) ∈ Γ :=
  rn1c_m hΓ (imp_trans_m hΓ h (rn1_m hΓ (imp_refl_m hΓ (fmlaF ψ))))
private lemma p_anti_m (hΓ : IsIGNTheory Γ) {φ ψ : Fmla} (h : fmlaImp φ ψ ∈ Γ) :
    fmlaImp (fmlaP ψ) (fmlaP φ) ∈ Γ :=
  rn1_m hΓ (imp_trans_m hΓ h (rn1c_m hΓ (imp_refl_m hΓ (fmlaP ψ))))
private lemma sup_mono_m (hΓ : IsIGNTheory Γ) {φ₁ φ₂ ψ₁ ψ₂ : Fmla}
    (h₁ : fmlaImp φ₁ φ₂ ∈ Γ) (h₂ : fmlaImp ψ₁ ψ₂ ∈ Γ) :
    fmlaImp (fmlaSup φ₁ ψ₁) (fmlaSup φ₂ ψ₂) ∈ Γ :=
  sup_imp_m hΓ (imp_trans_m hΓ h₁ (axSupL_m hΓ φ₂ ψ₂)) (imp_trans_m hΓ h₂ (axSupR_m hΓ φ₂ ψ₂))
private lemma inf_mono_m (hΓ : IsIGNTheory Γ) {φ₁ φ₂ ψ₁ ψ₂ : Fmla}
    (h₁ : fmlaImp φ₁ φ₂ ∈ Γ) (h₂ : fmlaImp ψ₁ ψ₂ ∈ Γ) :
    fmlaImp (fmlaInf φ₁ ψ₁) (fmlaInf φ₂ ψ₂) ∈ Γ :=
  imp_inf_m hΓ (imp_trans_m hΓ (axInfL_m hΓ φ₁ ψ₁) h₁) (imp_trans_m hΓ (axInfR_m hΓ φ₁ ψ₁) h₂)
private lemma imp_mono_m (hΓ : IsIGNTheory Γ) {φ₁ φ₂ ψ₁ ψ₂ : Fmla}
    (h₁ : fmlaImp φ₂ φ₁ ∈ Γ) (h₂ : fmlaImp ψ₁ ψ₂ ∈ Γ) :
    fmlaImp (fmlaImp φ₁ ψ₁) (fmlaImp φ₂ ψ₂) ∈ Γ :=
  le_himp_m hΓ <| imp_trans_m hΓ (imp_trans_m hΓ (inf_mono_m hΓ (imp_refl_m hΓ _) h₁)
    (himp_le_m hΓ (imp_refl_m hΓ (fmlaImp φ₁ ψ₁)))) h₂

/-- Leibniz congruence `Ω(Γ)` on `Fmla` associated to an `IGN`-theory `Γ`, relating `φ` and `ψ`
iff both `φ → ψ ∈ Γ` and `ψ → φ ∈ Γ`. -/
def omegaCongruence (Γ : Set Fmla) (hΓ : IsIGNTheory Γ) : tenseHeytingLang.Congruence Fmla where
  toSetoid :=
    { r := fun φ ψ ↦ fmlaImp φ ψ ∈ Γ ∧ fmlaImp ψ φ ∈ Γ
      iseqv := ⟨fun φ ↦ ⟨imp_refl_m hΓ φ, imp_refl_m hΓ φ⟩, fun h ↦ ⟨h.2, h.1⟩,
        fun h₁ h₂ ↦ ⟨imp_trans_m hΓ h₁.1 h₂.1, imp_trans_m hΓ h₂.2 h₁.2⟩⟩ }
  fun_equiv' {n} sym {x y} hxy := by
    change fmlaImp (Term.func sym x) (Term.func sym y) ∈ Γ ∧
      fmlaImp (Term.func sym y) (Term.func sym x) ∈ Γ
    match n, sym with
    | 0, _ =>
      obtain rfl : x = y := (Matrix.empty_eq x).trans (Matrix.empty_eq y).symm
      exact ⟨imp_refl_m hΓ _, imp_refl_m hΓ _⟩
    | 1, sym =>
      rw [← fin1_eq x, ← fin1_eq y]
      cases sym
      · exact ⟨g_anti_m hΓ (hxy 0).2, g_anti_m hΓ (hxy 0).1⟩
      · exact ⟨h_anti_m hΓ (hxy 0).2, h_anti_m hΓ (hxy 0).1⟩
      · exact ⟨f_anti_m hΓ (hxy 0).2, f_anti_m hΓ (hxy 0).1⟩
      · exact ⟨p_anti_m hΓ (hxy 0).2, p_anti_m hΓ (hxy 0).1⟩
    | 2, sym =>
      rw [← fin2_eq x, ← fin2_eq y]
      cases sym
      · exact ⟨sup_mono_m hΓ (hxy 0).1 (hxy 1).1, sup_mono_m hΓ (hxy 0).2 (hxy 1).2⟩
      · exact ⟨inf_mono_m hΓ (hxy 0).1 (hxy 1).1, inf_mono_m hΓ (hxy 0).2 (hxy 1).2⟩
      · exact ⟨imp_mono_m hΓ (hxy 0).2 (hxy 1).1, imp_mono_m hΓ (hxy 0).1 (hxy 1).2⟩
    | _ + 3, sym => exact PEmpty.elim sym

@[simp, grind =] theorem omegaCongruence_rel (Γ : Set Fmla) (hΓ : IsIGNTheory Γ) (φ ψ : Fmla) :
    omegaCongruence Γ hΓ φ ψ ↔ fmlaImp φ ψ ∈ Γ ∧ fmlaImp ψ φ ∈ Γ := by
  unfold omegaCongruence; rfl

/-- Compatibility of `omegaCongruence Γ hΓ` with `Γ`: `φ ∈ Γ ↔ (φ, ⊤) ∈ Ω(Γ)`. -/
theorem mem_iff_omegaCongruence_top {Γ : Set Fmla} (hΓ : IsIGNTheory Γ) (φ : Fmla) :
    φ ∈ Γ ↔ omegaCongruence Γ hΓ φ fmlaTop := by
  rw [omegaCongruence_rel]
  exact ⟨fun hφ ↦ ⟨mp_m hΓ (axK_m hΓ fmlaTop φ) (axTop_m hΓ), mp_m hΓ (axK_m hΓ φ fmlaTop) hφ⟩,
    fun ⟨_, h⟩ ↦ mp_m hΓ h (axTop_m hΓ)⟩

private lemma satisfies_axiom_omegaQuotient (Γ : Set Fmla) (hΓ : IsIGNTheory Γ)
    (ax : TenseHeytingAxiom) :
    SatisfiesEquation (omegaCongruence Γ hΓ).Quotient
      (ax.toFinEquation).2.1 (ax.toFinEquation).2.2 := by
  let c := omegaCongruence Γ hΓ
  have top_m (φ : Fmla) : fmlaImp φ fmlaTop ∈ Γ := mp_m hΓ (axK_m hΓ fmlaTop φ) (axTop_m hΓ)
  have refl_m := imp_refl_m hΓ; have infL := axInfL_m hΓ; have infR := axInfR_m hΓ
  have supL := axSupL_m hΓ; have supR := axSupR_m hΓ
  have hsub {n} (t₁ t₂ : tenseHeytingLang.Term (Fin n))
      (ht : ∀ σ : Fin n → Fmla, omegaCongruence Γ hΓ (t₁.subst σ) (t₂.subst σ)) :
      SatisfiesEquation c.Quotient t₁ t₂ := by
    rw [satisfiesEquation_iff]; intro v; choose σ hσ using fun i ↦ c.quotMk_surjective (v i)
    have hv : v = c.quotMk ∘ σ := funext fun i ↦ (hσ i).symm
    rw [hv, c.realize_term_quotMk, c.realize_term_quotMk, Term.realize_term_eq_subst,
      Term.realize_term_eq_subst, c.quotMk_eq_iff]; exact ht σ
  cases ax <;> rw [TenseHeytingAxiom.toFinEquation] <;> refine hsub _ _ (fun σ ↦ ?_) <;>
    rw [omegaCongruence_rel]
  case t1a => simpa using ⟨rn2c_m hΓ (top_m _), axEF_m hΓ _⟩
  case t1b => simpa using ⟨rn2_m hΓ (top_m _), axEF_m hΓ _⟩
  case t2a => simpa using ⟨top_m _, rn1c_m hΓ (axEF_m hΓ _)⟩
  case t2b => simpa using ⟨top_m _, rn1_m hΓ (axEF_m hΓ _)⟩
  all_goals simp only [subst_fmlaSup, subst_fmlaInf, subst_fmlaImp, subst_fmlaBot, subst_fmlaTop,
    subst_fmlaG, subst_fmlaH, subst_fmlaF, subst_fmlaP]
  · exact ⟨sup_imp_m hΓ (supR _ _) (supL _ _), sup_imp_m hΓ (supR _ _) (supL _ _)⟩
  · exact ⟨sup_imp_m hΓ (sup_imp_m hΓ (supL _ _) (imp_trans_m hΓ (supL _ _) (supR _ _)))
        (imp_trans_m hΓ (supR _ _) (supR _ _)),
      sup_imp_m hΓ (imp_trans_m hΓ (supL _ _) (supL _ _))
        (sup_imp_m hΓ (imp_trans_m hΓ (supR _ _) (supL _ _)) (supR _ _))⟩
  · exact ⟨imp_inf_m hΓ (infR _ _) (infL _ _), imp_inf_m hΓ (infR _ _) (infL _ _)⟩
  · exact ⟨imp_inf_m hΓ (imp_trans_m hΓ (infL _ _) (infL _ _))
        (imp_inf_m hΓ (imp_trans_m hΓ (infL _ _) (infR _ _)) (infR _ _)),
      imp_inf_m hΓ (imp_inf_m hΓ (infL _ _) (imp_trans_m hΓ (infR _ _) (infL _ _)))
        (imp_trans_m hΓ (infR _ _) (infR _ _))⟩
  · exact ⟨sup_imp_m hΓ (refl_m _) (infL _ _), supL _ _⟩
  · exact ⟨infL _ _, imp_inf_m hΓ (refl_m _) (supL _ _)⟩
  · exact ⟨imp_trans_m hΓ (infR _ _) (refl_m _), axEF_m hΓ _⟩
  · exact ⟨top_m _, supR _ _⟩
  · exact ⟨top_m _, mp_m hΓ (axK_m hΓ _ _) (refl_m _)⟩
  · exact ⟨imp_inf_m hΓ (infL _ _)
        (imp_trans_m hΓ (imp_inf_m hΓ (infR _ _) (infL _ _)) (himp_le_m hΓ (refl_m _))),
      imp_inf_m hΓ (infL _ _) (imp_trans_m hΓ (infR _ _) (axK_m hΓ _ _))⟩
  · exact ⟨infL _ _, imp_inf_m hΓ (refl_m _) (axK_m hΓ _ _)⟩
  · exact ⟨imp_inf_m hΓ (le_himp_m hΓ (imp_trans_m hΓ (himp_le_m hΓ (refl_m _)) (infL _ _)))
        (le_himp_m hΓ (imp_trans_m hΓ (himp_le_m hΓ (refl_m _)) (infR _ _))),
      le_himp_m hΓ (imp_inf_m hΓ
        (imp_trans_m hΓ (inf_mono_m hΓ (infL _ _) (refl_m _)) (himp_le_m hΓ (refl_m _)))
        (imp_trans_m hΓ (inf_mono_m hΓ (infR _ _) (refl_m _)) (himp_le_m hΓ (refl_m _))))⟩
  · exact ⟨rn2c_m hΓ (imp_inf_m hΓ (rn2_m hΓ (supL _ _)) (rn2_m hΓ (supR _ _))),
       sup_imp_m hΓ (g_anti_m hΓ (infL _ _)) (g_anti_m hΓ (infR _ _))⟩
  · exact ⟨rn2_m hΓ (imp_inf_m hΓ (rn2c_m hΓ (supL _ _)) (rn2c_m hΓ (supR _ _))),
      sup_imp_m hΓ (h_anti_m hΓ (infL _ _)) (h_anti_m hΓ (infR _ _))⟩
  · exact ⟨imp_inf_m hΓ (f_anti_m hΓ (supL _ _)) (f_anti_m hΓ (supR _ _)),
      rn1c_m hΓ (sup_imp_m hΓ (rn1_m hΓ (infL _ _)) (rn1_m hΓ (infR _ _)))⟩
  · exact ⟨imp_inf_m hΓ (p_anti_m hΓ (supL _ _)) (p_anti_m hΓ (supR _ _)),
      rn1_m hΓ (sup_imp_m hΓ (rn1c_m hΓ (infL _ _)) (rn1c_m hΓ (infR _ _)))⟩
  · exact ⟨infL _ _, imp_inf_m hΓ (refl_m _) (rn2c_m hΓ (refl_m _))⟩
  · exact ⟨infL _ _, imp_inf_m hΓ (refl_m _) (rn2_m hΓ (refl_m _))⟩
  · exact ⟨infL _ _, imp_inf_m hΓ (refl_m _) (rn1_m hΓ (refl_m _))⟩
  · exact ⟨infL _ _, imp_inf_m hΓ (refl_m _) (rn1c_m hΓ (refl_m _))⟩
  · exact ⟨infL _ _, imp_inf_m hΓ (refl_m _) (axT2_m hΓ _ _)⟩
  · exact ⟨infL _ _, imp_inf_m hΓ (refl_m _) (axT4_m hΓ _ _)⟩
  · exact ⟨infL _ _, imp_inf_m hΓ (refl_m _) (axT3_m hΓ _ _)⟩
  · exact ⟨infL _ _, imp_inf_m hΓ (refl_m _) (axT5_m hΓ _ _)⟩

/-- Lindenbaum–Tarski negative tense Heyting algebra `Fm_L / Ω(Γ)` associated to an `IGN`-theory
`Γ`. -/
@[instance_reducible]
def lindenbaumTenseHeytingAlgebra (Γ : Set Fmla) (hΓ : IsIGNTheory Γ) :
    TenseHeytingAlgebra (omegaCongruence Γ hΓ).Quotient :=
  tenseHeytingAlgebraOfSatisfiesAxioms (omegaCongruence Γ hΓ).Quotient
    (satisfies_axiom_omegaQuotient Γ hΓ)

/-- The `tenseHeytingStructure` induced by `lindenbaumTenseHeytingAlgebra Γ hΓ` agrees with the
quotient `tenseHeytingLang.Structure` on `(omegaCongruence Γ hΓ).Quotient`. -/
theorem tenseHeytingStructure_lindenbaum_eq (Γ : Set Fmla) (hΓ : IsIGNTheory Γ) :
    @tenseHeytingStructure (omegaCongruence Γ hΓ).Quotient
      (lindenbaumTenseHeytingAlgebra Γ hΓ) = (omegaCongruence Γ hΓ).instStructureQuotient :=
  tenseHeytingStructure_ofSatisfiesAxioms_eq (omegaCongruence Γ hΓ).Quotient
    (satisfies_axiom_omegaQuotient Γ hΓ)

/-- In `lindenbaumTenseHeytingAlgebra Γ hΓ`, `[⊤]_Γ` is the top element. -/
theorem omegaCongruence_quotMk_top (Γ : Set Fmla) (hΓ : IsIGNTheory Γ) :
    @Top.top (omegaCongruence Γ hΓ).Quotient (lindenbaumTenseHeytingAlgebra Γ hΓ).toTop =
      (omegaCongruence Γ hΓ).quotMk fmlaTop := by
  let c := omegaCongruence Γ hΓ
  let inst := lindenbaumTenseHeytingAlgebra Γ hΓ
  have h₁ : @Top.top c.Quotient inst.toTop =
      @Term.realize _ c.Quotient (@tenseHeytingStructure _ inst) ℕ (c.quotMk ∘ Term.var)
        fmlaTop := (@realize_fmlaTop ℕ c.Quotient inst (c.quotMk ∘ Term.var)).symm
  rw [h₁, tenseHeytingStructure_lindenbaum_eq Γ hΓ, c.realize_term_quotMk, Term.realize_var_id]

/-- In `lindenbaumTenseHeytingAlgebra Γ hΓ`, `[φ]_Γ ≤ [ψ]_Γ` iff `φ → ψ ∈ Γ`. -/
theorem omegaCongruence_quotMk_le_iff (Γ : Set Fmla) (hΓ : IsIGNTheory Γ) (φ ψ : Fmla) :
    @LE.le (omegaCongruence Γ hΓ).Quotient (lindenbaumTenseHeytingAlgebra Γ hΓ).toLE
      ((omegaCongruence Γ hΓ).quotMk φ) ((omegaCongruence Γ hΓ).quotMk ψ) ↔
      fmlaImp φ ψ ∈ Γ := by
  let c := omegaCongruence Γ hΓ
  let inst : TenseHeytingAlgebra c.Quotient := lindenbaumTenseHeytingAlgebra Γ hΓ
  change (c.quotMk φ ≤ c.quotMk ψ) ↔ fmlaImp φ ψ ∈ Γ
  rw [← himp_eq_top_iff, omegaCongruence_quotMk_top Γ hΓ]
  have himp_eq : c.quotMk φ ⇨ c.quotMk ψ = c.quotMk (fmlaImp φ ψ) := by
    have h₁ : c.quotMk φ ⇨ c.quotMk ψ =
        @Term.realize _ c.Quotient (@tenseHeytingStructure _ inst) (Fin 2)
          (c.quotMk ∘ ![φ, ψ]) (fmlaImp (Term.var 0) (Term.var 1)) := by simp
    rw [h₁, tenseHeytingStructure_lindenbaum_eq Γ hΓ, c.realize_term_quotMk,
      Term.realize_term_eq_subst]; simp
  rw [himp_eq, c.quotMk_eq_iff, ← mem_iff_omegaCongruence_top hΓ]
end LindenbaumTarski

section BlokPigozzi
@[instance_reducible]
private def uliftTenseHeytingAlgebra (A : Type*) [TenseHeytingAlgebra A] :
    TenseHeytingAlgebra (ULift.{u} A) :=
  { Equiv.ulift.heytingAlgebra with
    tenseG := fun x ↦ ⟨tenseG x.down⟩, tenseH := fun x ↦ ⟨tenseH x.down⟩,
    tenseF := fun x ↦ ⟨tenseF x.down⟩, tenseP := fun x ↦ ⟨tenseP x.down⟩,
    tenseG_top := ULift.ext_iff.mpr tenseG_top, tenseH_top := ULift.ext_iff.mpr tenseH_top,
    tenseF_bot := ULift.ext_iff.mpr tenseF_bot, tenseP_bot := ULift.ext_iff.mpr tenseP_bot,
    tenseG_inf := fun _ _ ↦ ULift.ext_iff.mpr (tenseG_inf _ _),
    tenseH_inf := fun _ _ ↦ ULift.ext_iff.mpr (tenseH_inf _ _),
    tenseF_sup := fun _ _ ↦ ULift.ext_iff.mpr (tenseF_sup _ _),
    tenseP_sup := fun _ _ ↦ ULift.ext_iff.mpr (tenseP_sup _ _),
    tenseG_tenseH_le := fun _ ↦ tenseG_tenseH_le _,
    tenseH_tenseG_le := fun _ ↦ tenseH_tenseG_le _,
    le_tenseP_tenseF := fun _ ↦ le_tenseP_tenseF _,
    le_tenseF_tenseP := fun _ ↦ le_tenseF_tenseP _,
    tenseG_inf_tenseF_le_tenseG_sup := fun _ _ ↦ tenseG_inf_tenseF_le_tenseG_sup _ _,
    tenseH_inf_tenseP_le_tenseH_sup := fun _ _ ↦ tenseH_inf_tenseP_le_tenseH_sup _ _,
    tenseF_inf_le_tenseF_sup_tenseG := fun _ _ ↦ tenseF_inf_le_tenseF_sup_tenseG _ _,
    tenseP_inf_le_tenseP_sup_tenseH := fun _ _ ↦ tenseP_inf_le_tenseP_sup_tenseH _ _ }

private def uliftDownHom (A : Type*) [TenseHeytingAlgebra A] :
    let _ : TenseHeytingAlgebra (ULift.{u} A) := uliftTenseHeytingAlgebra A
    TenseHeytingHom (ULift.{u} A) A :=
  let _ : TenseHeytingAlgebra (ULift.{u} A) := uliftTenseHeytingAlgebra A
  { toFun := ULift.down, map_sup' := fun _ _ ↦ rfl, map_inf' := fun _ _ ↦ rfl,
    map_bot' := rfl, map_himp' := fun _ _ ↦ rfl, map_tenseG' := fun _ ↦ rfl,
    map_tenseH' := fun _ ↦ rfl, map_tenseF' := fun _ ↦ rfl, map_tenseP' := fun _ ↦ rfl }

private lemma ulift_realize_down {A : Type*} [TenseHeytingAlgebra A] {α : Type*}
    (t : tenseHeytingLang.Term α) (v : α → ULift.{u} A) :
    (@Term.realize _ (ULift.{u} A)
      (@tenseHeytingStructure _ (uliftTenseHeytingAlgebra A)) _ v t).down =
      t.realize (fun a ↦ (v a).down) := by
  let _ : TenseHeytingAlgebra (ULift.{u} A) := uliftTenseHeytingAlgebra A
  have h := (HomClass.realize_term (uliftDownHom.{u} A).toLangHom (t := t) (v := v)).symm
  have hfun : (⇑(uliftDownHom.{u} A).toLangHom ∘ v) = fun a ↦ (v a).down :=
    funext fun a ↦ TenseHeytingHom.toLangHom_apply _ _
  rw [TenseHeytingHom.toLangHom_apply, hfun] at h; exact h

/-- Equational consequence `Θ ⊨_K φ ≈ ψ` over a class `K` of `tenseHeytingLang`-structures and
arbitrary variable type `X`. -/
def EquationalConsequenceOn {X : Type*} (K : Set (Bundled.{u} tenseHeytingLang.Structure))
    (Θ : Set (tenseHeytingLang.Term X × tenseHeytingLang.Term X))
    (e : tenseHeytingLang.Term X × tenseHeytingLang.Term X) : Prop :=
  ∀ A ∈ K, ∀ v : X → A, (∀ d ∈ Θ, d.1.realize v = d.2.realize v) → e.1.realize v = e.2.realize v

theorem equationalConsequenceOn_def {X : Type*} (K : Set (Bundled.{u} tenseHeytingLang.Structure))
    (Θ : Set (tenseHeytingLang.Term X × tenseHeytingLang.Term X))
    (e : tenseHeytingLang.Term X × tenseHeytingLang.Term X) :
    EquationalConsequenceOn K Θ e = (∀ A ∈ K, ∀ v : X → A,
      (∀ d ∈ Θ, d.1.realize v = d.2.realize v) → e.1.realize v = e.2.realize v) := by
  unfold EquationalConsequenceOn; rfl
@[simp, grind =] theorem equationalConsequenceOn_iff {X : Type*}
    {K : Set (Bundled.{u} tenseHeytingLang.Structure)}
    {Θ : Set (tenseHeytingLang.Term X × tenseHeytingLang.Term X)}
    {e : tenseHeytingLang.Term X × tenseHeytingLang.Term X} :
    EquationalConsequenceOn K Θ e ↔ ∀ A ∈ K, ∀ v : X → A,
      (∀ d ∈ Θ, d.1.realize v = d.2.realize v) → e.1.realize v = e.2.realize v := by
  unfold EquationalConsequenceOn; rfl

/-- Equational consequence `Θ ⊨_K φ ≈ ψ` for `IGN` formulas (`X = ℕ`). -/
abbrev EquationalConsequence (K : Set (Bundled.{u} tenseHeytingLang.Structure))
    (Θ : Set (Fmla × Fmla)) (e : Fmla × Fmla) : Prop := EquationalConsequenceOn K Θ e

/-- Structural formula-to-equations transformer `τ(φ) = {(φ, ⊤)}`. -/
def tauTransformer (φ : Fmla) : Set (Fmla × Fmla) := {(φ, fmlaTop)}
theorem tauTransformer_def (φ : Fmla) : tauTransformer φ = {(φ, fmlaTop)} := by
  unfold tauTransformer; rfl
@[simp, grind =] theorem mem_tauTransformer_iff {φ : Fmla} {e : Fmla × Fmla} :
    e ∈ tauTransformer φ ↔ e = (φ, fmlaTop) := by unfold tauTransformer; rfl

/-- Structural equation-to-formulas transformer `ρ(φ, ψ) = {φ → ψ, ψ → φ}`. -/
def rhoTransformer (e : Fmla × Fmla) : Set Fmla := {fmlaImp e.1 e.2, fmlaImp e.2 e.1}
theorem rhoTransformer_def (e : Fmla × Fmla) :
    rhoTransformer e = {fmlaImp e.1 e.2, fmlaImp e.2 e.1} := by unfold rhoTransformer; rfl
@[simp, grind =] theorem mem_rhoTransformer_iff {e : Fmla × Fmla} {χ : Fmla} :
    χ ∈ rhoTransformer e ↔ χ = fmlaImp e.1 e.2 ∨ χ = fmlaImp e.2 e.1 := by
  unfold rhoTransformer; rfl

/-- Substitution-invariance of a transformer `τ : Fmla → Set (Fmla × Fmla)`. -/
def IsStructuralFmlaToEq (τ : Fmla → Set (Fmla × Fmla)) : Prop := ∀ (σ : ℕ → Fmla) (φ : Fmla),
  τ (φ.subst σ) = (fun e : Fmla × Fmla ↦ (e.1.subst σ, e.2.subst σ)) '' τ φ
/-- Substitution-invariance of a transformer `ρ : Fmla × Fmla → Set Fmla`. -/
def IsStructuralEqToFmla (ρ : Fmla × Fmla → Set Fmla) : Prop :=
  ∀ (σ : ℕ → Fmla) (e : Fmla × Fmla),
    ρ (e.1.subst σ, e.2.subst σ) = (fun ψ : Fmla ↦ ψ.subst σ) '' ρ e

/-- Blok–Pigozzi algebraizability of a logic `R` with respect to an algebraic semantics `K` and
structural transformers `τ` and `ρ`. -/
def IsBlokPigozziAlgebraizable (R : MatrixLogic.SetFmlaRelation tenseHeytingLang ℕ)
    (K : Set (Bundled.{u} tenseHeytingLang.Structure))
    (τ : Fmla → Set (Fmla × Fmla)) (ρ : Fmla × Fmla → Set Fmla) : Prop :=
  IsStructuralFmlaToEq τ ∧ IsStructuralEqToFmla ρ ∧
    (∀ (Γ : Set Fmla) (φ : Fmla), R Γ φ ↔ ∀ d ∈ τ φ, EquationalConsequence K (⋃ γ ∈ Γ, τ γ) d) ∧
    (∀ e : Fmla × Fmla, (∀ d ∈ ⋃ ψ ∈ ρ e, τ ψ, EquationalConsequence K {e} d) ∧
      EquationalConsequence K (⋃ ψ ∈ ρ e, τ ψ) e)

theorem isBlokPigozziAlgebraizable_def (R : MatrixLogic.SetFmlaRelation tenseHeytingLang ℕ)
    (K : Set (Bundled.{u} tenseHeytingLang.Structure))
    (τ : Fmla → Set (Fmla × Fmla)) (ρ : Fmla × Fmla → Set Fmla) :
    IsBlokPigozziAlgebraizable R K τ ρ = (IsStructuralFmlaToEq τ ∧ IsStructuralEqToFmla ρ ∧
      (∀ (Γ : Set Fmla) (φ : Fmla),
        R Γ φ ↔ ∀ d ∈ τ φ, EquationalConsequence K (⋃ γ ∈ Γ, τ γ) d) ∧
      (∀ e : Fmla × Fmla, (∀ d ∈ ⋃ ψ ∈ ρ e, τ ψ, EquationalConsequence K {e} d) ∧
        EquationalConsequence K (⋃ ψ ∈ ρ e, τ ψ) e)) := by
  unfold IsBlokPigozziAlgebraizable; rfl

theorem tauTransformer_isStructural : IsStructuralFmlaToEq tauTransformer := fun _ _ ↦ by
  simp [tauTransformer_def]
theorem rhoTransformer_isStructural : IsStructuralEqToFmla rhoTransformer := fun _ _ ↦ by
  ext; simp [rhoTransformer_def]

/-- Consequence translation between `ignCalculus` and `EquationalConsequence` over
`tenseHeytingVariety.{u}`. -/
theorem ign_provable_iff_equationalConsequence (Γ : Set Fmla) (φ : Fmla) :
    MatrixLogic.SetFmlaProvable ignCalculus Γ φ ↔
      EquationalConsequence tenseHeytingVariety.{u} (⋃ γ ∈ Γ, tauTransformer γ) (φ, fmlaTop) := by
  refine ⟨fun hprov A hA v hv ↦ ?_, fun heq ↦ ?_⟩
  · rcases mem_tenseHeytingVariety_iff.mp hA with ⟨inst, hstr⟩
    rcases A with ⟨B, str⟩; dsimp only at inst hstr hv ⊢; subst hstr
    have htop : ∀ γ ∈ Γ, @Term.realize _ B (@tenseHeytingStructure B inst) ℕ v γ =
        @Top.top B inst.toTop := fun γ hγ ↦
      (hv (γ, fmlaTop) (Set.mem_biUnion hγ (mem_tauTransformer_iff.mpr rfl))).trans
        (@realize_fmlaTop ℕ B inst v)
    exact (@ignCalculus_sound_tenseHeytingAlgebra B inst Γ φ hprov v htop).trans
      (@realize_fmlaTop ℕ B inst v).symm
  · let T := ignTheoryOf Γ
    have hT : IsIGNTheory T := isIGNTheory_ignTheoryOf Γ
    let c := omegaCongruence T hT
    let instLT : TenseHeytingAlgebra c.Quotient := lindenbaumTenseHeytingAlgebra T hT
    let _ : TenseHeytingAlgebra (ULift.{u} c.Quotient) := @uliftTenseHeytingAlgebra _ instLT
    let A : Bundled.{u} tenseHeytingLang.Structure :=
      ⟨ULift.{u} c.Quotient, tenseHeytingStructure (ULift.{u} c.Quotient)⟩
    have hA : A ∈ tenseHeytingVariety.{u} :=
      bundled_mem_tenseHeytingVariety (ULift.{u} c.Quotient)
    let v : ℕ → ULift.{u} c.Quotient := fun n ↦ ⟨c.quotMk (Term.var n)⟩
    have hreal : ∀ ψ : Fmla, (ψ.realize v).down = c.quotMk ψ := fun ψ ↦ by
      rw [@ulift_realize_down c.Quotient instLT ℕ ψ v]
      exact (congrArg (fun s ↦ @Term.realize tenseHeytingLang c.Quotient s ℕ
        (c.quotMk ∘ Term.var) ψ) (tenseHeytingStructure_lindenbaum_eq T hT)).trans
        (by rw [c.realize_term_quotMk, Term.realize_var_id])
    have hv : ∀ d ∈ ⋃ γ ∈ Γ, tauTransformer γ,
        @Term.realize _ A A.str ℕ v d.1 = @Term.realize _ A A.str ℕ v d.2 := by
      intro d hd; simp only [Set.mem_iUnion, mem_tauTransformer_iff] at hd
      rcases hd with ⟨γ, hγ, rfl⟩
      exact ULift.ext_iff.mpr <| (hreal γ).trans <|
        (c.quotMk_eq_iff.mpr ((mem_iff_omegaCongruence_top hT γ).mp
          (mem_ignTheoryOf_iff.mp (MatrixLogic.SetFmlaDeriv.refl ignCalculus hγ)))).trans
          (hreal fmlaTop).symm
    have hφ := congrArg ULift.down (heq A hA v hv)
    change (φ.realize v).down = ((fmlaTop : Fmla).realize v).down at hφ
    rwa [hreal, hreal, c.quotMk_eq_iff, ← mem_iff_omegaCongruence_top hT, mem_ignTheoryOf_iff]
      at hφ

/-- The logic `IGN` is Blok–Pigozzi algebraizable with equivalent algebraic semantics
`tenseHeytingVariety` and structural transformers `tauTransformer` and `rhoTransformer`. -/
theorem ign_algebraizable :
    IsBlokPigozziAlgebraizable (MatrixLogic.SetFmlaProvable ignCalculus)
      tenseHeytingVariety.{u} tauTransformer rhoTransformer := by
  rw [isBlokPigozziAlgebraizable_def]
  refine ⟨tauTransformer_isStructural, rhoTransformer_isStructural,
    fun Γ φ ↦ by simp only [mem_tauTransformer_iff, forall_eq]; exact
      ign_provable_iff_equationalConsequence Γ φ, ?_⟩
  rintro ⟨φ, ψ⟩; refine ⟨?_, ?_⟩
  · intro d hd A hA v hv
    rcases mem_tenseHeytingVariety_iff.mp hA with ⟨inst, hstr⟩
    rcases A with ⟨B, str⟩; dsimp only at inst hstr hv ⊢; subst hstr
    let _ : TenseHeytingAlgebra B := inst
    have hφψ : φ.realize v = ψ.realize v := hv (φ, ψ) rfl
    simp only [Set.mem_iUnion, mem_rhoTransformer_iff, mem_tauTransformer_iff] at hd
    rcases hd with ⟨χ, rfl | rfl, rfl⟩ <;> simp [hφψ]
  · intro A hA v hv
    rcases mem_tenseHeytingVariety_iff.mp hA with ⟨inst, hstr⟩
    rcases A with ⟨B, str⟩; dsimp only at inst hstr hv ⊢; subst hstr
    let _ : TenseHeytingAlgebra B := inst
    have h₁ : (fmlaImp φ ψ).realize v = (fmlaTop : Fmla).realize v :=
      hv _ (Set.mem_biUnion (Or.inl rfl) (mem_tauTransformer_iff.mpr rfl))
    have h₂ : (fmlaImp ψ φ).realize v = (fmlaTop : Fmla).realize v :=
      hv _ (Set.mem_biUnion (Or.inr rfl) (mem_tauTransformer_iff.mpr rfl))
    simp only [realize_fmlaImp, realize_fmlaTop, himp_eq_top_iff] at h₁ h₂
    exact le_antisymm h₁ h₂
end BlokPigozzi

end Papers.arxiv_2212_14756
