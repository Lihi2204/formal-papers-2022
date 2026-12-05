module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauri Hella, Miikka Vilander, "Defining
   long words succinctly in FO and MSO", arXiv:2202.10180 (v1),
   https://arxiv.org/abs/2202.10180. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.BackAndForth.QuantifierRank
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Lattice.Nat
public import «Papers».arxiv_2202_10180.Words

/-!
# Formulas, Fragments, Tower Functions, and Definability Numbers in FO and MSO

This module formalizes Definitions 1–6 and Proposition 1 (`\label{DNvsLS}`) from Section 2 of
Lauri Hella and Miikka Vilander, *Defining long words succinctly in FO and MSO*
(`arXiv:2202.10180v1`):

- First-order (`FOFormula`) and monadic second-order (`MSOFormula`) syntax and semantics over
  $\tau_\Sigma = \{<, P_l, P_r\}$, formula size (`size`), quantifier rank (`qr`), size-$n$
  fragments (`FOFragment`, `MSOFragment`), quantifier-rank-$k$ fragments (`FORankFragment`,
  `MSORankFragment`), and the canonical bridge `FOFormula.toBoundedFormula` into
  `FirstOrder.Language.BoundedFormula`.
- Word equivalence (`WordEquivFO`, `WordEquivMSO`), type counts (`numTypesFO`, `numTypesMSO`),
  definability (`DefSetFO`, `DefSetMSO`), the exponential tower (`ntower`, `tower`) and iterated
  logarithm (`logStar`), model-length extrema (`minModelLenFO`, `maxModelLenFO`, `minModelLenMSO`,
  `maxModelLenMSO`), definability, Löwenheim–Skolem, and Hanf numbers (`defNumFO`, `lsNumFO`,
  `hanfNumFO`, `defNumMSO`, `lsNumMSO`, `hanfNumMSO`), and Proposition 1 (`defNum*_le_*`).

## Main declarations

- `Papers.«arxiv-2202.10180».FOFormula`, `Papers.«arxiv-2202.10180».MSOFormula`
- `Papers.«arxiv-2202.10180».FOFragment`, `Papers.«arxiv-2202.10180».MSOFragment`,
  `Papers.«arxiv-2202.10180».FORankFragment`, `Papers.«arxiv-2202.10180».MSORankFragment`
- `Papers.«arxiv-2202.10180».WordEquivFO`, `Papers.«arxiv-2202.10180».WordEquivMSO`,
  `Papers.«arxiv-2202.10180».numTypesFO`, `Papers.«arxiv-2202.10180».numTypesMSO`
- `Papers.«arxiv-2202.10180».ntower`, `Papers.«arxiv-2202.10180».tower`,
  `Papers.«arxiv-2202.10180».logStar`
- `Papers.«arxiv-2202.10180».defNumFO`, `Papers.«arxiv-2202.10180».lsNumFO`,
  `Papers.«arxiv-2202.10180».hanfNumFO`, `Papers.«arxiv-2202.10180».defNumMSO`,
  `Papers.«arxiv-2202.10180».lsNumMSO`, `Papers.«arxiv-2202.10180».hanfNumMSO`
- `Papers.«arxiv-2202.10180».defNumFO_le_lsNumFO`,
  `Papers.«arxiv-2202.10180».defNumFO_le_hanfNumFO`,
  `Papers.«arxiv-2202.10180».defNumMSO_le_lsNumMSO`,
  `Papers.«arxiv-2202.10180».defNumMSO_le_hanfNumMSO`

## Source correspondence

- `singlewords.tex` (`arXiv:2202.10180v1`):
  - Section 2 (`\label{LS-Hanf}`): Definitions 1–6 and Proposition 1 (`\label{DNvsLS}`).
-/

@[expose] public section

namespace Papers.arxiv_2202_10180

/-! ### Syntax and Semantics of FO and MSO over $\Sigma$-Words -/

/-- First-order formulas over $\tau_\Sigma = \{<, P_l, P_r\}$ with `s` free element variables
indexed by `Fin s`. -/
inductive FOFormula : ℕ → Type
  /-- Atomic equality $x_i = x_j$. -/
  | eq {s : ℕ} (i j : Fin s) : FOFormula s
  /-- Atomic strict linear order $x_i < x_j$. -/
  | lt {s : ℕ} (i j : Fin s) : FOFormula s
  /-- Atomic unary predicate $P_l(x_i)$. -/
  | predL {s : ℕ} (i : Fin s) : FOFormula s
  /-- Atomic unary predicate $P_r(x_i)$. -/
  | predR {s : ℕ} (i : Fin s) : FOFormula s
  /-- Logical truth $\top$. -/
  | top {s : ℕ} : FOFormula s
  /-- Logical falsehood $\bot$. -/
  | bot {s : ℕ} : FOFormula s
  /-- Negation $\neg \varphi$. -/
  | not {s : ℕ} (φ : FOFormula s) : FOFormula s
  /-- Conjunction $\varphi \land \psi$. -/
  | and {s : ℕ} (φ ψ : FOFormula s) : FOFormula s
  /-- Disjunction $\varphi \lor \psi$. -/
  | or {s : ℕ} (φ ψ : FOFormula s) : FOFormula s
  /-- Implication $\varphi \to \psi$. -/
  | imp {s : ℕ} (φ ψ : FOFormula s) : FOFormula s
  /-- First-order existential quantification $\exists x\, \varphi$. -/
  | ex {s : ℕ} (φ : FOFormula (s + 1)) : FOFormula s
  /-- First-order universal quantification $\forall x\, \varphi$. -/
  | all {s : ℕ} (φ : FOFormula (s + 1)) : FOFormula s
  deriving DecidableEq

/-- Monadic second-order formulas over $\tau_\Sigma = \{<, P_l, P_r\}$ with `r` free set
variables (`Fin r`) and `s` free first-order variables (`Fin s`). -/
inductive MSOFormula : ℕ → ℕ → Type
  /-- Atomic equality $x_i = x_j$. -/
  | eq {r s : ℕ} (i j : Fin s) : MSOFormula r s
  /-- Atomic strict linear order $x_i < x_j$. -/
  | lt {r s : ℕ} (i j : Fin s) : MSOFormula r s
  /-- Atomic unary predicate $P_l(x_i)$. -/
  | predL {r s : ℕ} (i : Fin s) : MSOFormula r s
  /-- Atomic unary predicate $P_r(x_i)$. -/
  | predR {r s : ℕ} (i : Fin s) : MSOFormula r s
  /-- Monadic membership atom $X_j(x_i)$. -/
  | mem {r s : ℕ} (X : Fin r) (i : Fin s) : MSOFormula r s
  /-- Logical truth $\top$. -/
  | top {r s : ℕ} : MSOFormula r s
  /-- Logical falsehood $\bot$. -/
  | bot {r s : ℕ} : MSOFormula r s
  /-- Negation $\neg \varphi$. -/
  | not {r s : ℕ} (φ : MSOFormula r s) : MSOFormula r s
  /-- Conjunction $\varphi \land \psi$. -/
  | and {r s : ℕ} (φ ψ : MSOFormula r s) : MSOFormula r s
  /-- Disjunction $\varphi \lor \psi$. -/
  | or {r s : ℕ} (φ ψ : MSOFormula r s) : MSOFormula r s
  /-- Implication $\varphi \to \psi$. -/
  | imp {r s : ℕ} (φ ψ : MSOFormula r s) : MSOFormula r s
  /-- First-order existential quantification $\exists x\, \varphi$. -/
  | exFO {r s : ℕ} (φ : MSOFormula r (s + 1)) : MSOFormula r s
  /-- First-order universal quantification $\forall x\, \varphi$. -/
  | allFO {r s : ℕ} (φ : MSOFormula r (s + 1)) : MSOFormula r s
  /-- Second-order monadic existential quantification $\exists U\, \varphi$. -/
  | exSO {r s : ℕ} (φ : MSOFormula (r + 1) s) : MSOFormula r s
  /-- Second-order monadic universal quantification $\forall U\, \varphi$. -/
  | allSO {r s : ℕ} (φ : MSOFormula (r + 1) s) : MSOFormula r s
  deriving DecidableEq

namespace FOFormula

/-- Syntactic size $\mathrm{sz}(\varphi)$ of a first-order formula (Definition 1). -/
def size : ∀ {s : ℕ}, FOFormula s → ℕ
  | _, .eq _ _ => 1
  | _, .lt _ _ => 1
  | _, .predL _ => 1
  | _, .predR _ => 1
  | _, .top => 1
  | _, .bot => 1
  | _, .not φ => size φ + 1
  | _, .and φ ψ => size φ + size ψ + 1
  | _, .or φ ψ => size φ + size ψ + 1
  | _, .imp φ ψ => size φ + size ψ + 1
  | _, .ex φ => size φ + 1
  | _, .all φ => size φ + 1

/-- Every FO formula has size at least `1`. -/
theorem one_le_size : ∀ {s : ℕ} (φ : FOFormula s), 1 ≤ φ.size
  | _, .eq _ _ | _, .lt _ _ | _, .predL _ | _, .predR _ | _, .top | _, .bot => le_rfl
  | _, .not _ | _, .and _ _ | _, .or _ _ | _, .imp _ _ | _, .ex _ | _, .all _ =>
    Nat.le_add_left 1 _

/-- Quantifier rank $\mathrm{qr}(\varphi)$ of a first-order formula (Definition 2). -/
def qr : ∀ {s : ℕ}, FOFormula s → ℕ
  | _, .eq _ _ => 0
  | _, .lt _ _ => 0
  | _, .predL _ => 0
  | _, .predR _ => 0
  | _, .top => 0
  | _, .bot => 0
  | _, .not φ => qr φ
  | _, .and φ ψ => max (qr φ) (qr ψ)
  | _, .or φ ψ => max (qr φ) (qr ψ)
  | _, .imp φ ψ => max (qr φ) (qr ψ)
  | _, .ex φ => qr φ + 1
  | _, .all φ => qr φ + 1

/-- Satisfaction of an open FO formula in a word $w$ under tuple assignment `xs`. -/
def Eval (w : Word) : ∀ {s : ℕ}, (Fin s → Fin w.len) → FOFormula s → Prop
  | _, xs, .eq i j => xs i = xs j
  | _, xs, .lt i j => xs i < xs j
  | _, xs, .predL i => w.charAt (xs i) = .l
  | _, xs, .predR i => w.charAt (xs i) = .r
  | _, _, .top => True
  | _, _, .bot => False
  | _, xs, .not φ => ¬ φ.Eval w xs
  | _, xs, .and φ ψ => φ.Eval w xs ∧ ψ.Eval w xs
  | _, xs, .or φ ψ => φ.Eval w xs ∨ ψ.Eval w xs
  | _, xs, .imp φ ψ => φ.Eval w xs → ψ.Eval w xs
  | _, xs, .ex φ => ∃ x : Fin w.len, φ.Eval w (Fin.snoc xs x)
  | _, xs, .all φ => ∀ x : Fin w.len, φ.Eval w (Fin.snoc xs x)

/-- Satisfaction $w \models \varphi$ of an FO sentence $\varphi \in \mathrm{FO}_0$. -/
def Sat (w : Word) (φ : FOFormula 0) : Prop := φ.Eval w Fin.elim0

/-- Canonical embedding of first-order formulas into MSO formulas with `0` free set variables. -/
def toMSO : ∀ {s : ℕ}, FOFormula s → MSOFormula 0 s
  | _, .eq i j => .eq i j
  | _, .lt i j => .lt i j
  | _, .predL i => .predL i
  | _, .predR i => .predR i
  | _, .top => .top
  | _, .bot => .bot
  | _, .not φ => .not φ.toMSO
  | _, .and φ ψ => .and φ.toMSO ψ.toMSO
  | _, .or φ ψ => .or φ.toMSO ψ.toMSO
  | _, .imp φ ψ => .imp φ.toMSO ψ.toMSO
  | _, .ex φ => .exFO φ.toMSO
  | _, .all φ => .allFO φ.toMSO

/-- Translation of `FOFormula s` into Mathlib's `wordLanguage.BoundedFormula Empty s`. -/
def toBoundedFormula : ∀ {s : ℕ}, FOFormula s → wordLanguage.BoundedFormula Empty s
  | _, .eq i j => (FirstOrder.Language.Term.var (Sum.inr i)).bdEqual
      (FirstOrder.Language.Term.var (Sum.inr j))
  | _, .lt i j => FirstOrder.Language.Relations.boundedFormula₂ (L := wordLanguage) ()
      (FirstOrder.Language.Term.var (Sum.inr i)) (FirstOrder.Language.Term.var (Sum.inr j))
  | _, .predL i => FirstOrder.Language.Relations.boundedFormula₁ (L := wordLanguage) Letter.l
      (FirstOrder.Language.Term.var (Sum.inr i))
  | _, .predR i => FirstOrder.Language.Relations.boundedFormula₁ (L := wordLanguage) Letter.r
      (FirstOrder.Language.Term.var (Sum.inr i))
  | _, .top => ⊤
  | _, .bot => ⊥
  | _, .not φ => φ.toBoundedFormula.not
  | _, .and φ ψ => φ.toBoundedFormula ⊓ ψ.toBoundedFormula
  | _, .or φ ψ => φ.toBoundedFormula ⊔ ψ.toBoundedFormula
  | _, .imp φ ψ => φ.toBoundedFormula.imp ψ.toBoundedFormula
  | _, .ex φ => φ.toBoundedFormula.ex
  | _, .all φ => φ.toBoundedFormula.all

/-- `toBoundedFormula` preserves finitary quantifier rank exactly. -/
@[simp, grind =] theorem quantifierRank_toBoundedFormula :
    ∀ {s : ℕ} (φ : FOFormula s), φ.toBoundedFormula.quantifierRank = φ.qr
  | _, .eq _ _ => rfl
  | _, .lt _ _ => rfl
  | _, .predL _ => rfl
  | _, .predR _ => rfl
  | _, .top => rfl
  | _, .bot => rfl
  | _, .not φ => by
    rw [toBoundedFormula, qr, FirstOrder.Language.BoundedFormula.quantifierRank_not,
      quantifierRank_toBoundedFormula φ]
  | _, .and φ ψ => by
    rw [toBoundedFormula, qr, FirstOrder.Language.BoundedFormula.quantifierRank_inf,
      quantifierRank_toBoundedFormula φ, quantifierRank_toBoundedFormula ψ]
  | _, .or φ ψ => by
    rw [toBoundedFormula, qr, FirstOrder.Language.BoundedFormula.quantifierRank_sup,
      quantifierRank_toBoundedFormula φ, quantifierRank_toBoundedFormula ψ]
  | _, .imp φ ψ => by
    rw [toBoundedFormula, qr, FirstOrder.Language.BoundedFormula.quantifierRank_imp,
      quantifierRank_toBoundedFormula φ, quantifierRank_toBoundedFormula ψ]
  | _, .ex φ => by
    rw [toBoundedFormula, qr, FirstOrder.Language.BoundedFormula.quantifierRank_ex,
      quantifierRank_toBoundedFormula φ]
  | _, .all φ => by
    rw [toBoundedFormula, qr, FirstOrder.Language.BoundedFormula.quantifierRank_all,
      quantifierRank_toBoundedFormula φ]

/-- `toBoundedFormula` agrees with `FOFormula.Eval` in `w.toStructure`. -/
theorem realize_toBoundedFormula (w : Word) :
    ∀ {s : ℕ} (φ : FOFormula s) (xs : Fin s → Fin w.len),
      @FirstOrder.Language.BoundedFormula.Realize wordLanguage (Fin w.len) w.toStructure Empty s
        φ.toBoundedFormula Empty.elim xs ↔ φ.Eval w xs
  | _, .eq _ _, _ => by
    let inst := w.toStructure
    rw [toBoundedFormula, Eval,
      @FirstOrder.Language.BoundedFormula.realize_bdEqual wordLanguage (Fin w.len) inst]
    rfl
  | _, .lt _ _, _ => Iff.rfl
  | _, .predL _, _ => Iff.rfl
  | _, .predR _, _ => Iff.rfl
  | _, .top, _ => by
    let inst := w.toStructure
    rw [toBoundedFormula, Eval,
      @FirstOrder.Language.BoundedFormula.realize_top wordLanguage (Fin w.len) inst]
  | _, .bot, _ => by
    let inst := w.toStructure
    rw [toBoundedFormula, Eval,
      @FirstOrder.Language.BoundedFormula.realize_bot wordLanguage (Fin w.len) inst]
  | _, .not φ, xs => by
    let inst := w.toStructure
    rw [toBoundedFormula, Eval,
      @FirstOrder.Language.BoundedFormula.realize_not wordLanguage (Fin w.len) inst,
      realize_toBoundedFormula w φ xs]
  | _, .and φ ψ, xs => by
    let inst := w.toStructure
    rw [toBoundedFormula, Eval,
      @FirstOrder.Language.BoundedFormula.realize_inf wordLanguage (Fin w.len) inst,
      realize_toBoundedFormula w φ xs, realize_toBoundedFormula w ψ xs]
  | _, .or φ ψ, xs => by
    let inst := w.toStructure
    rw [toBoundedFormula, Eval,
      @FirstOrder.Language.BoundedFormula.realize_sup wordLanguage (Fin w.len) inst,
      realize_toBoundedFormula w φ xs, realize_toBoundedFormula w ψ xs]
  | _, .imp φ ψ, xs => by
    let inst := w.toStructure
    rw [toBoundedFormula, Eval,
      @FirstOrder.Language.BoundedFormula.realize_imp wordLanguage (Fin w.len) inst,
      realize_toBoundedFormula w φ xs, realize_toBoundedFormula w ψ xs]
  | _, .ex φ, xs => by
    let inst := w.toStructure
    rw [toBoundedFormula, Eval,
      @FirstOrder.Language.BoundedFormula.realize_ex wordLanguage (Fin w.len) inst]
    exact exists_congr fun x ↦ realize_toBoundedFormula w φ (Fin.snoc xs x)
  | _, .all φ, xs => by
    let inst := w.toStructure
    rw [toBoundedFormula, Eval,
      @FirstOrder.Language.BoundedFormula.realize_all wordLanguage (Fin w.len) inst]
    exact forall_congr' fun x ↦ realize_toBoundedFormula w φ (Fin.snoc xs x)

end FOFormula

namespace MSOFormula

/-- Syntactic size $\mathrm{sz}(\varphi)$ of a monadic second-order formula (Definition 1). -/
def size : ∀ {r s : ℕ}, MSOFormula r s → ℕ
  | _, _, .eq _ _ => 1
  | _, _, .lt _ _ => 1
  | _, _, .predL _ => 1
  | _, _, .predR _ => 1
  | _, _, .mem _ _ => 1
  | _, _, .top => 1
  | _, _, .bot => 1
  | _, _, .not φ => size φ + 1
  | _, _, .and φ ψ => size φ + size ψ + 1
  | _, _, .or φ ψ => size φ + size ψ + 1
  | _, _, .imp φ ψ => size φ + size ψ + 1
  | _, _, .exFO φ => size φ + 1
  | _, _, .allFO φ => size φ + 1
  | _, _, .exSO φ => size φ + 1
  | _, _, .allSO φ => size φ + 1

/-- Every MSO formula has size at least `1`. -/
theorem one_le_size : ∀ {r s : ℕ} (φ : MSOFormula r s), 1 ≤ φ.size
  | _, _, .eq _ _ | _, _, .lt _ _ | _, _, .predL _ | _, _, .predR _
  | _, _, .mem _ _ | _, _, .top | _, _, .bot => le_rfl
  | _, _, .not _ | _, _, .and _ _ | _, _, .or _ _ | _, _, .imp _ _
  | _, _, .exFO _ | _, _, .allFO _ | _, _, .exSO _ | _, _, .allSO _ =>
    Nat.le_add_left 1 _

/-- Quantifier rank $\mathrm{qr}(\varphi)$ of a monadic second-order formula (Definition 2). -/
def qr : ∀ {r s : ℕ}, MSOFormula r s → ℕ
  | _, _, .eq _ _ => 0
  | _, _, .lt _ _ => 0
  | _, _, .predL _ => 0
  | _, _, .predR _ => 0
  | _, _, .mem _ _ => 0
  | _, _, .top => 0
  | _, _, .bot => 0
  | _, _, .not φ => qr φ
  | _, _, .and φ ψ => max (qr φ) (qr ψ)
  | _, _, .or φ ψ => max (qr φ) (qr ψ)
  | _, _, .imp φ ψ => max (qr φ) (qr ψ)
  | _, _, .exFO φ => qr φ + 1
  | _, _, .allFO φ => qr φ + 1
  | _, _, .exSO φ => qr φ + 1
  | _, _, .allSO φ => qr φ + 1

/-- Satisfaction of an open MSO formula in a word $w$ under set assignment `Xs` and point
assignment `xs`. -/
def Eval (w : Word) :
    ∀ {r s : ℕ}, (Fin r → Set (Fin w.len)) → (Fin s → Fin w.len) → MSOFormula r s → Prop
  | _, _, _, xs, .eq i j => xs i = xs j
  | _, _, _, xs, .lt i j => xs i < xs j
  | _, _, _, xs, .predL i => w.charAt (xs i) = .l
  | _, _, _, xs, .predR i => w.charAt (xs i) = .r
  | _, _, Xs, xs, .mem X i => xs i ∈ Xs X
  | _, _, _, _, .top => True
  | _, _, _, _, .bot => False
  | _, _, Xs, xs, .not φ => ¬ φ.Eval w Xs xs
  | _, _, Xs, xs, .and φ ψ => φ.Eval w Xs xs ∧ ψ.Eval w Xs xs
  | _, _, Xs, xs, .or φ ψ => φ.Eval w Xs xs ∨ ψ.Eval w Xs xs
  | _, _, Xs, xs, .imp φ ψ => φ.Eval w Xs xs → ψ.Eval w Xs xs
  | _, _, Xs, xs, .exFO φ => ∃ x : Fin w.len, φ.Eval w Xs (Fin.snoc xs x)
  | _, _, Xs, xs, .allFO φ => ∀ x : Fin w.len, φ.Eval w Xs (Fin.snoc xs x)
  | _, _, Xs, xs, .exSO φ => ∃ X : Set (Fin w.len), φ.Eval w (Fin.snoc Xs X) xs
  | _, _, Xs, xs, .allSO φ => ∀ X : Set (Fin w.len), φ.Eval w (Fin.snoc Xs X) xs

/-- Satisfaction $w \models \varphi$ of an MSO sentence $\varphi \in \mathrm{MSO}_{0,0}$. -/
def Sat (w : Word) (φ : MSOFormula 0 0) : Prop := φ.Eval w Fin.elim0 Fin.elim0

end MSOFormula

/-- Embedding into MSO preserves syntactic size. -/
@[simp, grind =] theorem FOFormula.size_toMSO :
    ∀ {s : ℕ} (φ : FOFormula s), φ.toMSO.size = φ.size
  | _, .eq _ _ | _, .lt _ _ | _, .predL _ | _, .predR _ | _, .top | _, .bot => rfl
  | _, .not φ | _, .ex φ | _, .all φ => by simp [toMSO, size, MSOFormula.size, size_toMSO φ]
  | _, .and φ ψ | _, .or φ ψ | _, .imp φ ψ => by
    simp [toMSO, size, MSOFormula.size, size_toMSO φ, size_toMSO ψ]

/-- Embedding into MSO preserves quantifier rank. -/
@[simp, grind =] theorem FOFormula.qr_toMSO :
    ∀ {s : ℕ} (φ : FOFormula s), φ.toMSO.qr = φ.qr
  | _, .eq _ _ | _, .lt _ _ | _, .predL _ | _, .predR _ | _, .top | _, .bot => rfl
  | _, .not φ => qr_toMSO φ
  | _, .ex φ | _, .all φ => by simp [toMSO, qr, MSOFormula.qr, qr_toMSO φ]
  | _, .and φ ψ | _, .or φ ψ | _, .imp φ ψ => by
    simp [toMSO, qr, MSOFormula.qr, qr_toMSO φ, qr_toMSO ψ]

/-- Embedding `FOFormula` into `MSOFormula 0` preserves evaluation on all words. -/
@[simp] theorem FOFormula.eval_toMSO (w : Word) :
    ∀ {s : ℕ} (φ : FOFormula s) (xs : Fin s → Fin w.len),
      φ.toMSO.Eval w Fin.elim0 xs ↔ φ.Eval w xs
  | _, .eq _ _, _ | _, .lt _ _, _ | _, .predL _, _ | _, .predR _, _
  | _, .top, _ | _, .bot, _ => Iff.rfl
  | _, .not φ, xs => not_congr (FOFormula.eval_toMSO w φ xs)
  | _, .and φ ψ, xs => and_congr (FOFormula.eval_toMSO w φ xs) (FOFormula.eval_toMSO w ψ xs)
  | _, .or φ ψ, xs => or_congr (FOFormula.eval_toMSO w φ xs) (FOFormula.eval_toMSO w ψ xs)
  | _, .imp φ ψ, xs => imp_congr (FOFormula.eval_toMSO w φ xs) (FOFormula.eval_toMSO w ψ xs)
  | _, .ex φ, xs => exists_congr fun x ↦ FOFormula.eval_toMSO w φ (Fin.snoc xs x)
  | _, .all φ, xs => forall_congr' fun x ↦ FOFormula.eval_toMSO w φ (Fin.snoc xs x)

/-- Embedding `FOFormula` into `MSOFormula` preserves sentence satisfaction on all words. -/
@[simp] theorem FOFormula.sat_toMSO (w : Word) (φ : FOFormula 0) :
    φ.toMSO.Sat w ↔ φ.Sat w :=
  FOFormula.eval_toMSO w φ Fin.elim0

/-! ### Size-$n$ and Quantifier-Rank-$k$ Fragments -/

/-- The size-$n$ fragment $\mathrm{FO}[n]$ of first-order sentences of size at most $n$. -/
def FOFragment (n : ℕ) : Set (FOFormula 0) := {φ | φ.size ≤ n}

/-- The size-$n$ fragment $\mathrm{MSO}[n]$ of MSO sentences of size at most $n$. -/
def MSOFragment (n : ℕ) : Set (MSOFormula 0 0) := {φ | φ.size ≤ n}

/-- The quantifier-rank-$k$ fragment $\mathrm{FO}_k$ of FO sentences of quantifier rank $\le k$.
-/
def FORankFragment (k : ℕ) : Set (FOFormula 0) := {φ | φ.qr ≤ k}

/-- The quantifier-rank-$k$ fragment $\mathrm{MSO}_k$ of MSO sentences of quantifier rank $\le k$.
-/
def MSORankFragment (k : ℕ) : Set (MSOFormula 0 0) := {φ | φ.qr ≤ k}

/-! ### Type Equivalence, Definability, Tower, and Iterated Logarithm -/

/-- Indistinguishability $v \equiv_L w$ on $\Sigma^+$ with respect to an FO fragment $L$. -/
def WordEquivFO (L : Set (FOFormula 0)) (v w : Word) : Prop :=
  ∀ φ ∈ L, (φ.Sat v ↔ φ.Sat w)

/-- Indistinguishability $v \equiv_L w$ on $\Sigma^+$ with respect to an MSO fragment $L$. -/
def WordEquivMSO (L : Set (MSOFormula 0 0)) (v w : Word) : Prop :=
  ∀ φ ∈ L, (φ.Sat v ↔ φ.Sat w)

/-- Setoid of $L$-equivalence on $\Sigma^+$ for an FO fragment $L$. -/
def wordEquivFOSetoid (L : Set (FOFormula 0)) : Setoid Word where
  r := WordEquivFO L
  iseqv := ⟨fun _ _ _ ↦ Iff.rfl, fun h φ hφ ↦ (h φ hφ).symm,
    fun h₁ h₂ φ hφ ↦ (h₁ φ hφ).trans (h₂ φ hφ)⟩

/-- Setoid of $L$-equivalence on $\Sigma^+$ for an MSO fragment $L$. -/
def wordEquivMSOSetoid (L : Set (MSOFormula 0 0)) : Setoid Word where
  r := WordEquivMSO L
  iseqv := ⟨fun _ _ _ ↦ Iff.rfl, fun h φ hφ ↦ (h φ hφ).symm,
    fun h₁ h₂ φ hφ ↦ (h₁ φ hφ).trans (h₂ φ hφ)⟩

/-- Number of $L$-types $N_L = |\Sigma^+ / {\equiv_L}|$ for an FO fragment $L$ (totalized to `0`
if infinite). -/
noncomputable def numTypesFO (L : Set (FOFormula 0)) : ℕ :=
  Nat.card (Quotient (wordEquivFOSetoid L))

/-- Number of $L$-types $N_L = |\Sigma^+ / {\equiv_L}|$ for an MSO fragment $L$ (totalized to `0`
if infinite). -/
noncomputable def numTypesMSO (L : Set (MSOFormula 0 0)) : ℕ :=
  Nat.card (Quotient (wordEquivMSOSetoid L))

/-- Sentence $\varphi \in \mathrm{FO}_0$ defines word $w \in \Sigma^+$. -/
def DefinesWordFO (φ : FOFormula 0) (w : Word) : Prop :=
  φ.Sat w ∧ ∀ v : Word, φ.Sat v → v = w

/-- Sentence $\varphi \in \mathrm{MSO}_{0,0}$ defines word $w \in \Sigma^+$. -/
def DefinesWordMSO (φ : MSOFormula 0 0) (w : Word) : Prop :=
  φ.Sat w ∧ ∀ v : Word, φ.Sat v → v = w

/-- Set $\mathrm{Def}(L)$ of words in $\Sigma^+$ definable by a sentence in
$L \subseteq \mathrm{FO}_0$. -/
def DefSetFO (L : Set (FOFormula 0)) : Set Word :=
  {w | ∃ φ ∈ L, DefinesWordFO φ w}

/-- Set $\mathrm{Def}(L)$ of words in $\Sigma^+$ definable by a sentence in
$L \subseteq \mathrm{MSO}_{0,0}$. -/
def DefSetMSO (L : Set (MSOFormula 0 0)) : Set Word :=
  {w | ∃ φ ∈ L, DefinesWordMSO φ w}

/-- Exponential tower $\mathrm{tower} : \mathbb{N} \to \mathbb{N}$ defined by
$\mathrm{tower}(0) = 1$ and $\mathrm{tower}(n + 1) = 2^{\mathrm{tower}(n)}$ (Definition 5). -/
def ntower : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 ^ ntower n

@[simp, grind =] theorem ntower_zero : ntower 0 = 1 := rfl

@[simp, grind =] theorem ntower_succ (n : ℕ) : ntower (n + 1) = 2 ^ ntower n := rfl

/-- `ntower n` is strictly positive for every $n \in \mathbb{N}$. -/
theorem ntower_pos : ∀ n : ℕ, 0 < ntower n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.pow_pos (by decide)

/-- `ntower` is strictly monotone on $\mathbb{N}$. -/
theorem ntower_strictMono : StrictMono ntower := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [ntower_succ]
  exact Nat.lt_two_pow_self

/-- `ntower` is monotone on $\mathbb{N}$. -/
theorem ntower_mono : Monotone ntower := ntower_strictMono.monotone

/-- Every natural number $n$ is strictly bounded by $\mathrm{tower}(n)$. -/
theorem lt_ntower : ∀ n : ℕ, n < ntower n
  | 0 => Nat.zero_lt_one
  | n + 1 => by
    calc
      n + 1 ≤ ntower n := lt_ntower n
      _ < 2 ^ ntower n := Nat.lt_two_pow_self
      _ = ntower (n + 1) := rfl

/-- Real-argument exponential tower $\mathrm{twr}(x) = \mathrm{tower}(\lceil x \rceil)$
(Definition 5). -/
noncomputable def tower (x : ℝ) : ℕ :=
  ntower ⌈x⌉₊

/-- Evaluating `tower` at a natural number $n$ recovers `ntower n`. -/
@[simp, grind =] theorem tower_natCast (n : ℕ) : tower (n : ℝ) = ntower n := by
  rw [tower, Nat.ceil_natCast]

/-- `tower` is monotone on $\mathbb{R}$. -/
theorem tower_mono {x y : ℝ} (h : x ≤ y) : tower x ≤ tower y :=
  ntower_mono (Nat.ceil_mono h)

/-- Adding a natural number $k$ inside `tower` shifts the ceiling argument by $k$ for $x \ge 0$. -/
theorem tower_add_natCast {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    tower (x + k) = ntower (⌈x⌉₊ + k) := by
  unfold tower
  congr 1
  exact Nat.ceil_add_natCast hx k

/-- For every real $x$, there exists $m \in \mathbb{N}$ with $x \le \mathrm{tower}(m)$. -/
theorem exists_ntower_ge (x : ℝ) : ∃ m : ℕ, x ≤ (ntower m : ℝ) := by
  refine ⟨⌈x⌉₊, ?_⟩
  exact (Nat.ceil_le.mp le_rfl).trans (Nat.cast_le.mpr (lt_ntower ⌈x⌉₊).le)

/-- Iterated logarithm $\log^*(x) = \min \{ m \in \mathbb{N} \mid \mathrm{tower}(m) \ge x \}$
(Definition 5). -/
noncomputable def logStar (x : ℝ) : ℕ :=
  Nat.find (exists_ntower_ge x)

/-- By definition, $x \le \mathrm{tower}(\log^*(x))$. -/
theorem le_ntower_logStar (x : ℝ) : x ≤ (ntower (logStar x) : ℝ) :=
  Nat.find_spec (exists_ntower_ge x)

/-- `logStar` is monotone on $\mathbb{R}$. -/
theorem logStar_mono {x y : ℝ} (h : x ≤ y) : logStar x ≤ logStar y :=
  Nat.find_min' (exists_ntower_ge x) (h.trans (le_ntower_logStar y))

/-- For any natural number $n$, $n \le \mathrm{tower}(\log^*(n))$. -/
theorem nat_le_ntower_logStar (n : ℕ) : n ≤ ntower (logStar (n : ℝ)) :=
  Nat.cast_le.mp (le_ntower_logStar (n : ℝ))

/-! ### Definability, Löwenheim–Skolem, and Hanf Numbers -/

/-- Minimal model length $\mu(\varphi)$ of $\varphi \in \mathrm{FO}_0$, stipulated to be `0` when
$\varphi$ is unsatisfiable (Section 2.1). -/
noncomputable def minModelLenFO (φ : FOFormula 0) : ℕ :=
  sInf {n : ℕ | ∃ w : Word, w.len = n ∧ φ.Sat w}

/-- Maximal model length $\nu(\varphi)$ of $\varphi \in \mathrm{FO}_0$, stipulated to be `0` when
$\varphi$ is unsatisfiable or has arbitrarily long models (`sSup` on `ℕ` defaults to `0` on
unbounded sets). -/
noncomputable def maxModelLenFO (φ : FOFormula 0) : ℕ :=
  sSup {n : ℕ | ∃ w : Word, w.len = n ∧ φ.Sat w}

/-- Definability number $\mathrm{DN}(L) = \max \{|w| \mid w \in \mathrm{Def}(L)\}$ for
$L \subseteq \mathrm{FO}_0$ (Definition 6(a)). -/
noncomputable def defNumFO (L : Set (FOFormula 0)) : ℕ :=
  sSup {n : ℕ | ∃ w ∈ DefSetFO L, w.len = n}

/-- Löwenheim–Skolem number $\mathrm{LS}(L) = \max \{\mu(\varphi) \mid \varphi \in L\}$ for
$L \subseteq \mathrm{FO}_0$ (Definition 6(b)). -/
noncomputable def lsNumFO (L : Set (FOFormula 0)) : ℕ :=
  sSup (minModelLenFO '' L)

/-- Hanf number $\mathrm{H}(L) = \max \{\nu(\varphi) \mid \varphi \in L\}$ for
$L \subseteq \mathrm{FO}_0$ (Definition 6(c)). -/
noncomputable def hanfNumFO (L : Set (FOFormula 0)) : ℕ :=
  sSup (maxModelLenFO '' L)

/-- Minimal model length $\mu(\varphi)$ of $\varphi \in \mathrm{MSO}_{0,0}$ (Section 2.1). -/
noncomputable def minModelLenMSO (φ : MSOFormula 0 0) : ℕ :=
  sInf {n : ℕ | ∃ w : Word, w.len = n ∧ φ.Sat w}

/-- Maximal model length $\nu(\varphi)$ of $\varphi \in \mathrm{MSO}_{0,0}$ (Section 2.1). -/
noncomputable def maxModelLenMSO (φ : MSOFormula 0 0) : ℕ :=
  sSup {n : ℕ | ∃ w : Word, w.len = n ∧ φ.Sat w}

/-- Definability number $\mathrm{DN}(L)$ for $L \subseteq \mathrm{MSO}_{0,0}$
(Definition 6(a)). -/
noncomputable def defNumMSO (L : Set (MSOFormula 0 0)) : ℕ :=
  sSup {n : ℕ | ∃ w ∈ DefSetMSO L, w.len = n}

/-- Löwenheim–Skolem number $\mathrm{LS}(L)$ for $L \subseteq \mathrm{MSO}_{0,0}$
(Definition 6(b)). -/
noncomputable def lsNumMSO (L : Set (MSOFormula 0 0)) : ℕ :=
  sSup (minModelLenMSO '' L)

/-- Hanf number $\mathrm{H}(L)$ for $L \subseteq \mathrm{MSO}_{0,0}$ (Definition 6(c)). -/
noncomputable def hanfNumMSO (L : Set (MSOFormula 0 0)) : ℕ :=
  sSup (maxModelLenMSO '' L)

/-- If $\varphi \in \mathrm{FO}_0$ defines $w$, then $\mu(\varphi) = |w|$ and
$\nu(\varphi) = |w|$. -/
theorem minModelLenFO_eq_and_maxModelLenFO_eq_of_defines {φ : FOFormula 0} {w : Word}
    (hdef : DefinesWordFO φ w) :
    minModelLenFO φ = w.len ∧ maxModelLenFO φ = w.len := by
  have hset : {n : ℕ | ∃ v : Word, v.len = n ∧ φ.Sat v} = {w.len} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨v, hlen, hsat⟩ ↦ hlen ▸ congrArg Word.len (hdef.2 v hsat),
      fun hn ↦ ⟨w, hn.symm, hdef.1⟩⟩
  exact ⟨by rw [minModelLenFO, hset, csInf_singleton],
    by rw [maxModelLenFO, hset, csSup_singleton]⟩

/-- If $\varphi \in \mathrm{MSO}_{0,0}$ defines $w$, then $\mu(\varphi) = |w|$ and
$\nu(\varphi) = |w|$. -/
theorem minModelLenMSO_eq_and_maxModelLenMSO_eq_of_defines {φ : MSOFormula 0 0} {w : Word}
    (hdef : DefinesWordMSO φ w) :
    minModelLenMSO φ = w.len ∧ maxModelLenMSO φ = w.len := by
  have hset : {n : ℕ | ∃ v : Word, v.len = n ∧ φ.Sat v} = {w.len} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨v, hlen, hsat⟩ ↦ hlen ▸ congrArg Word.len (hdef.2 v hsat),
      fun hn ↦ ⟨w, hn.symm, hdef.1⟩⟩
  exact ⟨by rw [minModelLenMSO, hset, csInf_singleton],
    by rw [maxModelLenMSO, hset, csSup_singleton]⟩

/-- **Proposition 1 (`DNvsLS`, FO part)**: for any FO fragment $L$ whose image under
`minModelLenFO` is bounded above (in particular, every finite or bounded-rank/bounded-size
fragment), $\mathrm{DN}(L) \le \mathrm{LS}(L)$. -/
theorem defNumFO_le_lsNumFO {L : Set (FOFormula 0)}
    (hbdd : BddAbove (minModelLenFO '' L)) :
    defNumFO L ≤ lsNumFO L := by
  refine csSup_le' ?_
  rintro n ⟨w, ⟨φ, hφ, hdef⟩, rfl⟩
  rw [← (minModelLenFO_eq_and_maxModelLenFO_eq_of_defines hdef).1]
  exact le_csSup hbdd ⟨φ, hφ, rfl⟩

/-- **Proposition 1 (`DNvsLS`, FO Hanf part)**: for any FO fragment $L$ whose image under
`maxModelLenFO` is bounded above, $\mathrm{DN}(L) \le \mathrm{H}(L)$. -/
theorem defNumFO_le_hanfNumFO {L : Set (FOFormula 0)}
    (hbdd : BddAbove (maxModelLenFO '' L)) :
    defNumFO L ≤ hanfNumFO L := by
  refine csSup_le' ?_
  rintro n ⟨w, ⟨φ, hφ, hdef⟩, rfl⟩
  rw [← (minModelLenFO_eq_and_maxModelLenFO_eq_of_defines hdef).2]
  exact le_csSup hbdd ⟨φ, hφ, rfl⟩

/-- **Proposition 1 (`DNvsLS`, MSO part)**: for any MSO fragment $L$ whose image under
`minModelLenMSO` is bounded above, $\mathrm{DN}(L) \le \mathrm{LS}(L)$. -/
theorem defNumMSO_le_lsNumMSO {L : Set (MSOFormula 0 0)}
    (hbdd : BddAbove (minModelLenMSO '' L)) :
    defNumMSO L ≤ lsNumMSO L := by
  refine csSup_le' ?_
  rintro n ⟨w, ⟨φ, hφ, hdef⟩, rfl⟩
  rw [← (minModelLenMSO_eq_and_maxModelLenMSO_eq_of_defines hdef).1]
  exact le_csSup hbdd ⟨φ, hφ, rfl⟩

/-- **Proposition 1 (`DNvsLS`, MSO Hanf part)**: for any MSO fragment $L$ whose image under
`maxModelLenMSO` is bounded above, $\mathrm{DN}(L) \le \mathrm{H}(L)$. -/
theorem defNumMSO_le_hanfNumMSO {L : Set (MSOFormula 0 0)}
    (hbdd : BddAbove (maxModelLenMSO '' L)) :
    defNumMSO L ≤ hanfNumMSO L := by
  refine csSup_le' ?_
  rintro n ⟨w, ⟨φ, hφ, hdef⟩, rfl⟩
  rw [← (minModelLenMSO_eq_and_maxModelLenMSO_eq_of_defines hdef).2]
  exact le_csSup hbdd ⟨φ, hφ, rfl⟩

end Papers.arxiv_2202_10180
