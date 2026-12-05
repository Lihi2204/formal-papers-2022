module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stepan L. Kuznetsov, "Relational Models for
   the Lambek Calculus with Intersection and Constants", arXiv:2210.00654,
   https://arxiv.org/abs/2210.00654v1, DOI: https://doi.org/10.46298/lmcs-19(4:32)2023. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00654.Calculi

/-!
# The Exponential Modality and Strong Conservativity

Formalizes under standard Lean axioms the first part of Section 6 (`Rmod_unit_jour.tex` lines
893–934) of Stepan L. Kuznetsov, *Relational Models for the Lambek Calculus with Intersection and
Constants*, `arXiv:2210.00654v1` (LMCS 19(4:32), 2023): the exponential extension
$!\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$, its weakening-free relevant variant from Remark
6.3, and cut elimination for pure $!\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$. (Lemma 6.2,
Remark 6.3, and Theorem 6.1 are formalized in `StrongConservativity.lean`.)

## Main declarations

- `BangFormula`, `BangFormula.size`: formulas with the exponential modality $!A$ and complexity.
- `Formula.toBangFormula`, `ProdFreeFormula.toBangFormula`, `ProdConstFreeFormula.toBangFormula`:
  canonical embeddings into `BangFormula α`.
- `BangLEwuzDeriv`, `BangLEwuzCutFree`, `RelBangLEwuzDeriv`, `RelBangLEwuzCutFree`: derivability
  and cut-free derivability in $!\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ and its
  weakening-free relevant variant.
- `BangLEwuzCutFree.bangR_inv`, `BangLEwuzCutFree.cut`, `BangLEwuzDeriv.toCutFree`,
  `bangLEwuzDeriv_empty_iff_cutFree`: invertibility of $!R$, cut admissibility, and cut
  elimination for pure $!\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$.

## Source correspondence

- Section 6 (`Rmod_unit_jour.tex` lines 893–934): $!\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$
  rules, relevant weakening-free subsystem (`RelBangLEwuzDeriv`), and cut elimination.

## Formalization Notes

None in this module; Remark 6.3 (`Rmod_unit_jour.tex` lines 963–965) is analyzed in
`StrongConservativity.lean`.
-/

public section

namespace Papers.arxiv_2210_00654

universe u

/-! ### Exponential Formula Language and Embeddings -/

/-- Formulas of $!\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$, extending `Formula α` with the
exponential modality `!A`. -/
inductive BangFormula (α : Type u) : Type u where
  /-- Variable. -/ | var (a : α) : BangFormula α
  /-- Zero $\mathbf{0}$. -/ | zero : BangFormula α
  /-- Unit $\mathbf{1}$. -/ | one : BangFormula α
  /-- Product $A \cdot B$. -/ | mul (A B : BangFormula α) : BangFormula α
  /-- Left division $A \backslash B$. -/ | ldiv (A B : BangFormula α) : BangFormula α
  /-- Right division $B / A$. -/ | rdiv (B A : BangFormula α) : BangFormula α
  /-- Intersection $A \wedge B$. -/ | inter (A B : BangFormula α) : BangFormula α
  /-- Exponential modality $!A$. -/ | bang (A : BangFormula α) : BangFormula α
  deriving DecidableEq

namespace BangFormula

/-- Syntactic complexity of a formula in $!\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$. -/
def size {α : Type u} : BangFormula α → ℕ
  | .var _ | .zero | .one => 1
  | .bang A => A.size + 1
  | .mul A B | .ldiv A B | .rdiv A B | .inter A B => A.size + B.size + 1

/-- Definitional unfolding lemma for `BangFormula.size`. -/
theorem size_def {α : Type u} (F : BangFormula α) :
    F.size = match F with
      | .var _ | .zero | .one => 1
      | .bang A => A.size + 1
      | .mul A B | .ldiv A B | .rdiv A B | .inter A B => A.size + B.size + 1 := by
  cases F <;> rfl

@[simp] theorem size_var {α : Type u} (a : α) : (BangFormula.var a).size = 1 := by rw [size_def]
@[simp] theorem size_zero {α : Type u} : (BangFormula.zero : BangFormula α).size = 1 := by
  rw [size_def]
@[simp] theorem size_one {α : Type u} : (BangFormula.one : BangFormula α).size = 1 := by
  rw [size_def]
@[simp] theorem size_bang {α : Type u} (A : BangFormula α) :
    (BangFormula.bang A).size = A.size + 1 := by rw [size_def]
@[simp] theorem size_mul {α : Type u} (A B : BangFormula α) :
    (BangFormula.mul A B).size = A.size + B.size + 1 := by rw [size_def]
@[simp] theorem size_ldiv {α : Type u} (A B : BangFormula α) :
    (BangFormula.ldiv A B).size = A.size + B.size + 1 := by rw [size_def]
@[simp] theorem size_rdiv {α : Type u} (B A : BangFormula α) :
    (BangFormula.rdiv B A).size = B.size + A.size + 1 := by rw [size_def]
@[simp] theorem size_inter {α : Type u} (A B : BangFormula α) :
    (BangFormula.inter A B).size = A.size + B.size + 1 := by rw [size_def]

/-- Every exponential formula has strictly positive syntactic complexity. -/
theorem size_pos {α : Type u} (F : BangFormula α) : 0 < F.size := by
  cases F <;> simp

end BangFormula

/-- Canonical embedding of `Formula α` into `BangFormula α`. -/
def Formula.toBangFormula {α : Type u} : Formula α → BangFormula α
  | .var a => .var a
  | .zero => .zero
  | .one => .one
  | .mul A B => .mul A.toBangFormula B.toBangFormula
  | .ldiv A B => .ldiv A.toBangFormula B.toBangFormula
  | .rdiv B A => .rdiv B.toBangFormula A.toBangFormula
  | .inter A B => .inter A.toBangFormula B.toBangFormula

/-- Definitional unfolding lemma for `Formula.toBangFormula`. -/
theorem Formula.toBangFormula_def {α : Type u} (F : Formula α) :
    F.toBangFormula = match F with
      | .var a => .var a
      | .zero => .zero
      | .one => .one
      | .mul A B => .mul A.toBangFormula B.toBangFormula
      | .ldiv A B => .ldiv A.toBangFormula B.toBangFormula
      | .rdiv B A => .rdiv B.toBangFormula A.toBangFormula
      | .inter A B => .inter A.toBangFormula B.toBangFormula := by
  cases F <;> rfl

@[simp] theorem Formula.toBangFormula_var {α : Type u} (a : α) :
    (Formula.var a).toBangFormula = .var a := by rw [toBangFormula_def]
@[simp] theorem Formula.toBangFormula_zero {α : Type u} :
    (Formula.zero : Formula α).toBangFormula = .zero := by rw [toBangFormula_def]
@[simp] theorem Formula.toBangFormula_one {α : Type u} :
    (Formula.one : Formula α).toBangFormula = .one := by rw [toBangFormula_def]
@[simp] theorem Formula.toBangFormula_mul {α : Type u} (A B : Formula α) :
    (Formula.mul A B).toBangFormula = .mul A.toBangFormula B.toBangFormula := by
  rw [toBangFormula_def]
@[simp] theorem Formula.toBangFormula_ldiv {α : Type u} (A B : Formula α) :
    (Formula.ldiv A B).toBangFormula = .ldiv A.toBangFormula B.toBangFormula := by
  rw [toBangFormula_def]
@[simp] theorem Formula.toBangFormula_rdiv {α : Type u} (B A : Formula α) :
    (Formula.rdiv B A).toBangFormula = .rdiv B.toBangFormula A.toBangFormula := by
  rw [toBangFormula_def]
@[simp] theorem Formula.toBangFormula_inter {α : Type u} (A B : Formula α) :
    (Formula.inter A B).toBangFormula = .inter A.toBangFormula B.toBangFormula := by
  rw [toBangFormula_def]

/-- The embedding `Formula.toBangFormula` is injective. -/
theorem Formula.toBangFormula_injective {α : Type u} :
    Function.Injective (toBangFormula : Formula α → BangFormula α) := by
  intro A B h
  induction A generalizing B with
  | var a =>
    cases B <;> simp only [toBangFormula_var, toBangFormula_zero, toBangFormula_one,
      toBangFormula_mul, toBangFormula_ldiv, toBangFormula_rdiv, toBangFormula_inter,
      BangFormula.var.injEq, reduceCtorEq] at h
    subst h; rfl
  | zero =>
    cases B <;> simp only [toBangFormula_var, toBangFormula_zero, toBangFormula_one,
      toBangFormula_mul, toBangFormula_ldiv, toBangFormula_rdiv, toBangFormula_inter,
      reduceCtorEq] at h; rfl
  | one =>
    cases B <;> simp only [toBangFormula_var, toBangFormula_zero, toBangFormula_one,
      toBangFormula_mul, toBangFormula_ldiv, toBangFormula_rdiv, toBangFormula_inter,
      reduceCtorEq] at h; rfl
  | mul _ _ i₁ i₂ =>
    cases B <;> simp only [toBangFormula_var, toBangFormula_zero, toBangFormula_one,
      toBangFormula_mul, toBangFormula_ldiv, toBangFormula_rdiv, toBangFormula_inter,
      BangFormula.mul.injEq, reduceCtorEq] at h
    exact congrArg₂ mul (i₁ h.1) (i₂ h.2)
  | ldiv _ _ i₁ i₂ =>
    cases B <;> simp only [toBangFormula_var, toBangFormula_zero, toBangFormula_one,
      toBangFormula_mul, toBangFormula_ldiv, toBangFormula_rdiv, toBangFormula_inter,
      BangFormula.ldiv.injEq, reduceCtorEq] at h
    exact congrArg₂ ldiv (i₁ h.1) (i₂ h.2)
  | rdiv _ _ i₁ i₂ =>
    cases B <;> simp only [toBangFormula_var, toBangFormula_zero, toBangFormula_one,
      toBangFormula_mul, toBangFormula_ldiv, toBangFormula_rdiv, toBangFormula_inter,
      BangFormula.rdiv.injEq, reduceCtorEq] at h
    exact congrArg₂ rdiv (i₁ h.1) (i₂ h.2)
  | inter _ _ i₁ i₂ =>
    cases B <;> simp only [toBangFormula_var, toBangFormula_zero, toBangFormula_one,
      toBangFormula_mul, toBangFormula_ldiv, toBangFormula_rdiv, toBangFormula_inter,
      BangFormula.inter.injEq, reduceCtorEq] at h
    exact congrArg₂ inter (i₁ h.1) (i₂ h.2)

@[simp] theorem Formula.toBangFormula_inj {α : Type u} {A B : Formula α} :
    A.toBangFormula = B.toBangFormula ↔ A = B := toBangFormula_injective.eq_iff

/-- Canonical embedding of `ProdFreeFormula α` into `BangFormula α`. -/
def ProdFreeFormula.toBangFormula {α : Type u} : ProdFreeFormula α → BangFormula α
  | .var a => .var a
  | .zero => .zero
  | .one => .one
  | .ldiv A B => .ldiv A.toBangFormula B.toBangFormula
  | .rdiv B A => .rdiv B.toBangFormula A.toBangFormula
  | .inter A B => .inter A.toBangFormula B.toBangFormula

/-- Definitional unfolding lemma for `ProdFreeFormula.toBangFormula`. -/
theorem ProdFreeFormula.toBangFormula_def {α : Type u} (F : ProdFreeFormula α) :
    F.toBangFormula = match F with
      | .var a => .var a
      | .zero => .zero
      | .one => .one
      | .ldiv A B => .ldiv A.toBangFormula B.toBangFormula
      | .rdiv B A => .rdiv B.toBangFormula A.toBangFormula
      | .inter A B => .inter A.toBangFormula B.toBangFormula := by
  cases F <;> rfl

@[simp] theorem ProdFreeFormula.toBangFormula_var {α : Type u} (a : α) :
    (ProdFreeFormula.var a).toBangFormula = .var a := by rw [toBangFormula_def]
@[simp] theorem ProdFreeFormula.toBangFormula_zero {α : Type u} :
    (ProdFreeFormula.zero : ProdFreeFormula α).toBangFormula = .zero := by rw [toBangFormula_def]
@[simp] theorem ProdFreeFormula.toBangFormula_one {α : Type u} :
    (ProdFreeFormula.one : ProdFreeFormula α).toBangFormula = .one := by rw [toBangFormula_def]
@[simp] theorem ProdFreeFormula.toBangFormula_ldiv {α : Type u} (A B : ProdFreeFormula α) :
    (ProdFreeFormula.ldiv A B).toBangFormula = .ldiv A.toBangFormula B.toBangFormula := by
  rw [toBangFormula_def]
@[simp] theorem ProdFreeFormula.toBangFormula_rdiv {α : Type u} (B A : ProdFreeFormula α) :
    (ProdFreeFormula.rdiv B A).toBangFormula = .rdiv B.toBangFormula A.toBangFormula := by
  rw [toBangFormula_def]
@[simp] theorem ProdFreeFormula.toBangFormula_inter {α : Type u} (A B : ProdFreeFormula α) :
    (ProdFreeFormula.inter A B).toBangFormula = .inter A.toBangFormula B.toBangFormula := by
  rw [toBangFormula_def]

@[simp, grind =] theorem ProdFreeFormula.toFormula_toBangFormula {α : Type u}
    (A : ProdFreeFormula α) : A.toFormula.toBangFormula = A.toBangFormula := by
  induction A <;> simp_all

/-- The embedding `ProdFreeFormula.toBangFormula` is injective. -/
theorem ProdFreeFormula.toBangFormula_injective {α : Type u} :
    Function.Injective (toBangFormula : ProdFreeFormula α → BangFormula α) := by
  intro A B h
  apply toFormula_injective
  apply Formula.toBangFormula_injective
  simpa using h

@[simp] theorem ProdFreeFormula.toBangFormula_inj {α : Type u} {A B : ProdFreeFormula α} :
    A.toBangFormula = B.toBangFormula ↔ A = B := toBangFormula_injective.eq_iff

/-- Canonical embedding of `ProdConstFreeFormula α` into `BangFormula α`. -/
def ProdConstFreeFormula.toBangFormula {α : Type u} : ProdConstFreeFormula α → BangFormula α
  | .var a => .var a
  | .ldiv A B => .ldiv A.toBangFormula B.toBangFormula
  | .rdiv B A => .rdiv B.toBangFormula A.toBangFormula
  | .inter A B => .inter A.toBangFormula B.toBangFormula

/-- Definitional unfolding lemma for `ProdConstFreeFormula.toBangFormula`. -/
theorem ProdConstFreeFormula.toBangFormula_def {α : Type u} (F : ProdConstFreeFormula α) :
    F.toBangFormula = match F with
      | .var a => .var a
      | .ldiv A B => .ldiv A.toBangFormula B.toBangFormula
      | .rdiv B A => .rdiv B.toBangFormula A.toBangFormula
      | .inter A B => .inter A.toBangFormula B.toBangFormula := by
  cases F <;> rfl

@[simp] theorem ProdConstFreeFormula.toBangFormula_var {α : Type u} (a : α) :
    (ProdConstFreeFormula.var a).toBangFormula = .var a := by rw [toBangFormula_def]
@[simp] theorem ProdConstFreeFormula.toBangFormula_ldiv {α : Type u}
    (A B : ProdConstFreeFormula α) :
    (ProdConstFreeFormula.ldiv A B).toBangFormula = .ldiv A.toBangFormula B.toBangFormula := by
  rw [toBangFormula_def]
@[simp] theorem ProdConstFreeFormula.toBangFormula_rdiv {α : Type u}
    (B A : ProdConstFreeFormula α) :
    (ProdConstFreeFormula.rdiv B A).toBangFormula = .rdiv B.toBangFormula A.toBangFormula := by
  rw [toBangFormula_def]
@[simp] theorem ProdConstFreeFormula.toBangFormula_inter {α : Type u}
    (A B : ProdConstFreeFormula α) :
    (ProdConstFreeFormula.inter A B).toBangFormula = .inter A.toBangFormula B.toBangFormula := by
  rw [toBangFormula_def]

@[simp, grind =] theorem ProdConstFreeFormula.toProdFreeFormula_toBangFormula {α : Type u}
    (A : ProdConstFreeFormula α) : A.toProdFreeFormula.toBangFormula = A.toBangFormula := by
  induction A <;> simp_all

@[simp, grind =] theorem ProdConstFreeFormula.toFormula_toBangFormula {α : Type u}
    (A : ProdConstFreeFormula α) : A.toFormula.toBangFormula = A.toBangFormula := by
  induction A <;> simp_all

/-- The embedding `ProdConstFreeFormula.toBangFormula` is injective. -/
theorem ProdConstFreeFormula.toBangFormula_injective {α : Type u} :
    Function.Injective (toBangFormula : ProdConstFreeFormula α → BangFormula α) := by
  intro A B h
  apply toFormula_injective
  apply Formula.toBangFormula_injective
  simpa using h

@[simp] theorem ProdConstFreeFormula.toBangFormula_inj {α : Type u}
    {A B : ProdConstFreeFormula α} :
    A.toBangFormula = B.toBangFormula ↔ A = B := toBangFormula_injective.eq_iff

/-! ### The Exponential Calculus $!\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ -/

/-- Gentzen sequent derivability $\mathcal{H} \vdash_{!\mathbf{L}^\Lambda\wedge\mathbf{0}
\mathbf{1}} \Phi \to B$. -/
inductive BangLEwuzDeriv {α : Type u} (H : Set (Sequent (BangFormula α))) :
    List (BangFormula α) → BangFormula α → Prop where
  | hyp {s : Sequent (BangFormula α)} (hs : s ∈ H) : BangLEwuzDeriv H s.antecedent s.succedent
  | axId (A : BangFormula α) : BangLEwuzDeriv H [A] A
  | cut {Γ Φ Δ : List (BangFormula α)} {A C : BangFormula α} :
      BangLEwuzDeriv H Φ A → BangLEwuzDeriv H (Γ ++ A :: Δ) C →
      BangLEwuzDeriv H (Γ ++ Φ ++ Δ) C
  | ldivL {Γ Φ Δ : List (BangFormula α)} {A B C : BangFormula α} :
      BangLEwuzDeriv H Φ A → BangLEwuzDeriv H (Γ ++ B :: Δ) C →
      BangLEwuzDeriv H (Γ ++ Φ ++ BangFormula.ldiv A B :: Δ) C
  | ldivR {Φ : List (BangFormula α)} {A B : BangFormula α} :
      BangLEwuzDeriv H (A :: Φ) B → BangLEwuzDeriv H Φ (BangFormula.ldiv A B)
  | mulL {Γ Δ : List (BangFormula α)} {A B C : BangFormula α} :
      BangLEwuzDeriv H (Γ ++ A :: B :: Δ) C →
      BangLEwuzDeriv H (Γ ++ BangFormula.mul A B :: Δ) C
  | rdivL {Γ Φ Δ : List (BangFormula α)} {A B C : BangFormula α} :
      BangLEwuzDeriv H Φ A → BangLEwuzDeriv H (Γ ++ B :: Δ) C →
      BangLEwuzDeriv H (Γ ++ BangFormula.rdiv B A :: Φ ++ Δ) C
  | rdivR {Φ : List (BangFormula α)} {A B : BangFormula α} :
      BangLEwuzDeriv H (Φ ++ [A]) B → BangLEwuzDeriv H Φ (BangFormula.rdiv B A)
  | mulR {Φ Δ : List (BangFormula α)} {A B : BangFormula α} :
      BangLEwuzDeriv H Φ A → BangLEwuzDeriv H Δ B →
      BangLEwuzDeriv H (Φ ++ Δ) (BangFormula.mul A B)
  | interL1 {Γ Δ : List (BangFormula α)} {A B C : BangFormula α} :
      BangLEwuzDeriv H (Γ ++ A :: Δ) C →
      BangLEwuzDeriv H (Γ ++ BangFormula.inter A B :: Δ) C
  | interL2 {Γ Δ : List (BangFormula α)} {A B C : BangFormula α} :
      BangLEwuzDeriv H (Γ ++ B :: Δ) C →
      BangLEwuzDeriv H (Γ ++ BangFormula.inter A B :: Δ) C
  | interR {Φ : List (BangFormula α)} {A B : BangFormula α} :
      BangLEwuzDeriv H Φ A → BangLEwuzDeriv H Φ B →
      BangLEwuzDeriv H Φ (BangFormula.inter A B)
  | zeroL {Γ Δ : List (BangFormula α)} {C : BangFormula α} :
      BangLEwuzDeriv H (Γ ++ BangFormula.zero :: Δ) C
  | oneL {Γ Δ : List (BangFormula α)} {C : BangFormula α} :
      BangLEwuzDeriv H (Γ ++ Δ) C → BangLEwuzDeriv H (Γ ++ BangFormula.one :: Δ) C
  | oneR : BangLEwuzDeriv H [] BangFormula.one
  | bangL {Γ Δ : List (BangFormula α)} {A C : BangFormula α} :
      BangLEwuzDeriv H (Γ ++ A :: Δ) C →
      BangLEwuzDeriv H (Γ ++ BangFormula.bang A :: Δ) C
  | bangR {S : List (BangFormula α)} {A : BangFormula α} :
      BangLEwuzDeriv H (S.map .bang) A → BangLEwuzDeriv H (S.map .bang) (.bang A)
  | bangW {Γ Δ : List (BangFormula α)} {A C : BangFormula α} :
      BangLEwuzDeriv H (Γ ++ Δ) C →
      BangLEwuzDeriv H (Γ ++ BangFormula.bang A :: Δ) C
  | bangP1 {Γ Φ Δ : List (BangFormula α)} {A C : BangFormula α} :
      BangLEwuzDeriv H (Γ ++ Φ ++ BangFormula.bang A :: Δ) C →
      BangLEwuzDeriv H (Γ ++ BangFormula.bang A :: Φ ++ Δ) C
  | bangP2 {Γ Φ Δ : List (BangFormula α)} {A C : BangFormula α} :
      BangLEwuzDeriv H (Γ ++ BangFormula.bang A :: Φ ++ Δ) C →
      BangLEwuzDeriv H (Γ ++ Φ ++ BangFormula.bang A :: Δ) C
  | bangC {Γ Δ : List (BangFormula α)} {A C : BangFormula α} :
      BangLEwuzDeriv H (Γ ++ BangFormula.bang A :: BangFormula.bang A :: Δ) C →
      BangLEwuzDeriv H (Γ ++ BangFormula.bang A :: Δ) C

/-- Cut-free pure derivability in $!\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$. -/
inductive BangLEwuzCutFree {α : Type u} :
    List (BangFormula α) → BangFormula α → Prop where
  | axId (A : BangFormula α) : BangLEwuzCutFree [A] A
  | ldivL {Γ Φ Δ : List (BangFormula α)} {A B C : BangFormula α} :
      BangLEwuzCutFree Φ A → BangLEwuzCutFree (Γ ++ B :: Δ) C →
      BangLEwuzCutFree (Γ ++ Φ ++ BangFormula.ldiv A B :: Δ) C
  | ldivR {Φ : List (BangFormula α)} {A B : BangFormula α} :
      BangLEwuzCutFree (A :: Φ) B → BangLEwuzCutFree Φ (BangFormula.ldiv A B)
  | mulL {Γ Δ : List (BangFormula α)} {A B C : BangFormula α} :
      BangLEwuzCutFree (Γ ++ A :: B :: Δ) C →
      BangLEwuzCutFree (Γ ++ BangFormula.mul A B :: Δ) C
  | rdivL {Γ Φ Δ : List (BangFormula α)} {A B C : BangFormula α} :
      BangLEwuzCutFree Φ A → BangLEwuzCutFree (Γ ++ B :: Δ) C →
      BangLEwuzCutFree (Γ ++ BangFormula.rdiv B A :: Φ ++ Δ) C
  | rdivR {Φ : List (BangFormula α)} {A B : BangFormula α} :
      BangLEwuzCutFree (Φ ++ [A]) B → BangLEwuzCutFree Φ (BangFormula.rdiv B A)
  | mulR {Φ Δ : List (BangFormula α)} {A B : BangFormula α} :
      BangLEwuzCutFree Φ A → BangLEwuzCutFree Δ B →
      BangLEwuzCutFree (Φ ++ Δ) (BangFormula.mul A B)
  | interL1 {Γ Δ : List (BangFormula α)} {A B C : BangFormula α} :
      BangLEwuzCutFree (Γ ++ A :: Δ) C →
      BangLEwuzCutFree (Γ ++ BangFormula.inter A B :: Δ) C
  | interL2 {Γ Δ : List (BangFormula α)} {A B C : BangFormula α} :
      BangLEwuzCutFree (Γ ++ B :: Δ) C →
      BangLEwuzCutFree (Γ ++ BangFormula.inter A B :: Δ) C
  | interR {Φ : List (BangFormula α)} {A B : BangFormula α} :
      BangLEwuzCutFree Φ A → BangLEwuzCutFree Φ B →
      BangLEwuzCutFree Φ (BangFormula.inter A B)
  | zeroL {Γ Δ : List (BangFormula α)} {C : BangFormula α} :
      BangLEwuzCutFree (Γ ++ BangFormula.zero :: Δ) C
  | oneL {Γ Δ : List (BangFormula α)} {C : BangFormula α} :
      BangLEwuzCutFree (Γ ++ Δ) C → BangLEwuzCutFree (Γ ++ BangFormula.one :: Δ) C
  | oneR : BangLEwuzCutFree [] BangFormula.one
  | bangL {Γ Δ : List (BangFormula α)} {A C : BangFormula α} :
      BangLEwuzCutFree (Γ ++ A :: Δ) C →
      BangLEwuzCutFree (Γ ++ BangFormula.bang A :: Δ) C
  | bangR {S : List (BangFormula α)} {A : BangFormula α} :
      BangLEwuzCutFree (S.map .bang) A → BangLEwuzCutFree (S.map .bang) (.bang A)
  | bangW {Γ Δ : List (BangFormula α)} {A C : BangFormula α} :
      BangLEwuzCutFree (Γ ++ Δ) C →
      BangLEwuzCutFree (Γ ++ BangFormula.bang A :: Δ) C
  | bangP1 {Γ Φ Δ : List (BangFormula α)} {A C : BangFormula α} :
      BangLEwuzCutFree (Γ ++ Φ ++ BangFormula.bang A :: Δ) C →
      BangLEwuzCutFree (Γ ++ BangFormula.bang A :: Φ ++ Δ) C
  | bangP2 {Γ Φ Δ : List (BangFormula α)} {A C : BangFormula α} :
      BangLEwuzCutFree (Γ ++ BangFormula.bang A :: Φ ++ Δ) C →
      BangLEwuzCutFree (Γ ++ Φ ++ BangFormula.bang A :: Δ) C
  | bangC {Γ Δ : List (BangFormula α)} {A C : BangFormula α} :
      BangLEwuzCutFree (Γ ++ BangFormula.bang A :: BangFormula.bang A :: Δ) C →
      BangLEwuzCutFree (Γ ++ BangFormula.bang A :: Δ) C

/-- Relevant exponential calculus (without $!W$), from Remark 6.3. -/
inductive RelBangLEwuzDeriv {α : Type u} (H : Set (Sequent (BangFormula α))) :
    List (BangFormula α) → BangFormula α → Prop where
  | hyp {s : Sequent (BangFormula α)} (hs : s ∈ H) :
      RelBangLEwuzDeriv H s.antecedent s.succedent
  | axId (A : BangFormula α) : RelBangLEwuzDeriv H [A] A
  | cut {Γ Φ Δ : List (BangFormula α)} {A C : BangFormula α} :
      RelBangLEwuzDeriv H Φ A → RelBangLEwuzDeriv H (Γ ++ A :: Δ) C →
      RelBangLEwuzDeriv H (Γ ++ Φ ++ Δ) C
  | ldivL {Γ Φ Δ : List (BangFormula α)} {A B C : BangFormula α} :
      RelBangLEwuzDeriv H Φ A → RelBangLEwuzDeriv H (Γ ++ B :: Δ) C →
      RelBangLEwuzDeriv H (Γ ++ Φ ++ BangFormula.ldiv A B :: Δ) C
  | ldivR {Φ : List (BangFormula α)} {A B : BangFormula α} :
      RelBangLEwuzDeriv H (A :: Φ) B → RelBangLEwuzDeriv H Φ (BangFormula.ldiv A B)
  | mulL {Γ Δ : List (BangFormula α)} {A B C : BangFormula α} :
      RelBangLEwuzDeriv H (Γ ++ A :: B :: Δ) C →
      RelBangLEwuzDeriv H (Γ ++ BangFormula.mul A B :: Δ) C
  | rdivL {Γ Φ Δ : List (BangFormula α)} {A B C : BangFormula α} :
      RelBangLEwuzDeriv H Φ A → RelBangLEwuzDeriv H (Γ ++ B :: Δ) C →
      RelBangLEwuzDeriv H (Γ ++ BangFormula.rdiv B A :: Φ ++ Δ) C
  | rdivR {Φ : List (BangFormula α)} {A B : BangFormula α} :
      RelBangLEwuzDeriv H (Φ ++ [A]) B → RelBangLEwuzDeriv H Φ (BangFormula.rdiv B A)
  | mulR {Φ Δ : List (BangFormula α)} {A B : BangFormula α} :
      RelBangLEwuzDeriv H Φ A → RelBangLEwuzDeriv H Δ B →
      RelBangLEwuzDeriv H (Φ ++ Δ) (BangFormula.mul A B)
  | interL1 {Γ Δ : List (BangFormula α)} {A B C : BangFormula α} :
      RelBangLEwuzDeriv H (Γ ++ A :: Δ) C →
      RelBangLEwuzDeriv H (Γ ++ BangFormula.inter A B :: Δ) C
  | interL2 {Γ Δ : List (BangFormula α)} {A B C : BangFormula α} :
      RelBangLEwuzDeriv H (Γ ++ B :: Δ) C →
      RelBangLEwuzDeriv H (Γ ++ BangFormula.inter A B :: Δ) C
  | interR {Φ : List (BangFormula α)} {A B : BangFormula α} :
      RelBangLEwuzDeriv H Φ A → RelBangLEwuzDeriv H Φ B →
      RelBangLEwuzDeriv H Φ (BangFormula.inter A B)
  | zeroL {Γ Δ : List (BangFormula α)} {C : BangFormula α} :
      RelBangLEwuzDeriv H (Γ ++ BangFormula.zero :: Δ) C
  | oneL {Γ Δ : List (BangFormula α)} {C : BangFormula α} :
      RelBangLEwuzDeriv H (Γ ++ Δ) C → RelBangLEwuzDeriv H (Γ ++ BangFormula.one :: Δ) C
  | oneR : RelBangLEwuzDeriv H [] BangFormula.one
  | bangL {Γ Δ : List (BangFormula α)} {A C : BangFormula α} :
      RelBangLEwuzDeriv H (Γ ++ A :: Δ) C →
      RelBangLEwuzDeriv H (Γ ++ BangFormula.bang A :: Δ) C
  | bangR {S : List (BangFormula α)} {A : BangFormula α} :
      RelBangLEwuzDeriv H (S.map .bang) A → RelBangLEwuzDeriv H (S.map .bang) (.bang A)
  | bangP1 {Γ Φ Δ : List (BangFormula α)} {A C : BangFormula α} :
      RelBangLEwuzDeriv H (Γ ++ Φ ++ BangFormula.bang A :: Δ) C →
      RelBangLEwuzDeriv H (Γ ++ BangFormula.bang A :: Φ ++ Δ) C
  | bangP2 {Γ Φ Δ : List (BangFormula α)} {A C : BangFormula α} :
      RelBangLEwuzDeriv H (Γ ++ BangFormula.bang A :: Φ ++ Δ) C →
      RelBangLEwuzDeriv H (Γ ++ Φ ++ BangFormula.bang A :: Δ) C
  | bangC {Γ Δ : List (BangFormula α)} {A C : BangFormula α} :
      RelBangLEwuzDeriv H (Γ ++ BangFormula.bang A :: BangFormula.bang A :: Δ) C →
      RelBangLEwuzDeriv H (Γ ++ BangFormula.bang A :: Δ) C

/-- Cut-free pure derivability in the relevant exponential calculus (without $!W$). -/
inductive RelBangLEwuzCutFree {α : Type u} :
    List (BangFormula α) → BangFormula α → Prop where
  | axId (A : BangFormula α) : RelBangLEwuzCutFree [A] A
  | ldivL {Γ Φ Δ : List (BangFormula α)} {A B C : BangFormula α} :
      RelBangLEwuzCutFree Φ A → RelBangLEwuzCutFree (Γ ++ B :: Δ) C →
      RelBangLEwuzCutFree (Γ ++ Φ ++ BangFormula.ldiv A B :: Δ) C
  | ldivR {Φ : List (BangFormula α)} {A B : BangFormula α} :
      RelBangLEwuzCutFree (A :: Φ) B → RelBangLEwuzCutFree Φ (BangFormula.ldiv A B)
  | mulL {Γ Δ : List (BangFormula α)} {A B C : BangFormula α} :
      RelBangLEwuzCutFree (Γ ++ A :: B :: Δ) C →
      RelBangLEwuzCutFree (Γ ++ BangFormula.mul A B :: Δ) C
  | rdivL {Γ Φ Δ : List (BangFormula α)} {A B C : BangFormula α} :
      RelBangLEwuzCutFree Φ A → RelBangLEwuzCutFree (Γ ++ B :: Δ) C →
      RelBangLEwuzCutFree (Γ ++ BangFormula.rdiv B A :: Φ ++ Δ) C
  | rdivR {Φ : List (BangFormula α)} {A B : BangFormula α} :
      RelBangLEwuzCutFree (Φ ++ [A]) B → RelBangLEwuzCutFree Φ (BangFormula.rdiv B A)
  | mulR {Φ Δ : List (BangFormula α)} {A B : BangFormula α} :
      RelBangLEwuzCutFree Φ A → RelBangLEwuzCutFree Δ B →
      RelBangLEwuzCutFree (Φ ++ Δ) (BangFormula.mul A B)
  | interL1 {Γ Δ : List (BangFormula α)} {A B C : BangFormula α} :
      RelBangLEwuzCutFree (Γ ++ A :: Δ) C →
      RelBangLEwuzCutFree (Γ ++ BangFormula.inter A B :: Δ) C
  | interL2 {Γ Δ : List (BangFormula α)} {A B C : BangFormula α} :
      RelBangLEwuzCutFree (Γ ++ B :: Δ) C →
      RelBangLEwuzCutFree (Γ ++ BangFormula.inter A B :: Δ) C
  | interR {Φ : List (BangFormula α)} {A B : BangFormula α} :
      RelBangLEwuzCutFree Φ A → RelBangLEwuzCutFree Φ B →
      RelBangLEwuzCutFree Φ (BangFormula.inter A B)
  | zeroL {Γ Δ : List (BangFormula α)} {C : BangFormula α} :
      RelBangLEwuzCutFree (Γ ++ BangFormula.zero :: Δ) C
  | oneL {Γ Δ : List (BangFormula α)} {C : BangFormula α} :
      RelBangLEwuzCutFree (Γ ++ Δ) C → RelBangLEwuzCutFree (Γ ++ BangFormula.one :: Δ) C
  | oneR : RelBangLEwuzCutFree [] BangFormula.one
  | bangL {Γ Δ : List (BangFormula α)} {A C : BangFormula α} :
      RelBangLEwuzCutFree (Γ ++ A :: Δ) C →
      RelBangLEwuzCutFree (Γ ++ BangFormula.bang A :: Δ) C
  | bangR {S : List (BangFormula α)} {A : BangFormula α} :
      RelBangLEwuzCutFree (S.map .bang) A → RelBangLEwuzCutFree (S.map .bang) (.bang A)
  | bangP1 {Γ Φ Δ : List (BangFormula α)} {A C : BangFormula α} :
      RelBangLEwuzCutFree (Γ ++ Φ ++ BangFormula.bang A :: Δ) C →
      RelBangLEwuzCutFree (Γ ++ BangFormula.bang A :: Φ ++ Δ) C
  | bangP2 {Γ Φ Δ : List (BangFormula α)} {A C : BangFormula α} :
      RelBangLEwuzCutFree (Γ ++ BangFormula.bang A :: Φ ++ Δ) C →
      RelBangLEwuzCutFree (Γ ++ Φ ++ BangFormula.bang A :: Δ) C
  | bangC {Γ Δ : List (BangFormula α)} {A C : BangFormula α} :
      RelBangLEwuzCutFree (Γ ++ BangFormula.bang A :: BangFormula.bang A :: Δ) C →
      RelBangLEwuzCutFree (Γ ++ BangFormula.bang A :: Δ) C

/-- Cut-free derivations in $!\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ embed into
`BangLEwuzDeriv H`. -/
theorem BangLEwuzCutFree.toBangLEwuzDeriv {α : Type u} {H : Set (Sequent (BangFormula α))}
    {Φ : List (BangFormula α)} {B : BangFormula α} (hd : BangLEwuzCutFree Φ B) :
    BangLEwuzDeriv H Φ B := by
  induction hd with
  | axId A => exact .axId A
  | ldivL _ _ i₁ i₂ => exact .ldivL i₁ i₂ | ldivR _ ih => exact .ldivR ih
  | mulL _ ih => exact .mulL ih | rdivL _ _ i₁ i₂ => exact .rdivL i₁ i₂
  | rdivR _ ih => exact .rdivR ih | mulR _ _ i₁ i₂ => exact .mulR i₁ i₂
  | interL1 _ ih => exact .interL1 ih | interL2 _ ih => exact .interL2 ih
  | interR _ _ i₁ i₂ => exact .interR i₁ i₂ | zeroL => exact .zeroL
  | oneL _ ih => exact .oneL ih | oneR => exact .oneR
  | bangL _ ih => exact .bangL ih | bangR _ ih => exact .bangR ih
  | bangW _ ih => exact .bangW ih | bangP1 _ ih => exact .bangP1 ih
  | bangP2 _ ih => exact .bangP2 ih | bangC _ ih => exact .bangC ih

/-- Cut-free derivations in `RelBangLEwuzCutFree` embed into `BangLEwuzCutFree`. -/
theorem RelBangLEwuzCutFree.toBangLEwuzCutFree {α : Type u}
    {Φ : List (BangFormula α)} {B : BangFormula α} (hd : RelBangLEwuzCutFree Φ B) :
    BangLEwuzCutFree Φ B := by
  induction hd with
  | axId A => exact .axId A
  | ldivL _ _ i₁ i₂ => exact .ldivL i₁ i₂ | ldivR _ ih => exact .ldivR ih
  | mulL _ ih => exact .mulL ih | rdivL _ _ i₁ i₂ => exact .rdivL i₁ i₂
  | rdivR _ ih => exact .rdivR ih | mulR _ _ i₁ i₂ => exact .mulR i₁ i₂
  | interL1 _ ih => exact .interL1 ih | interL2 _ ih => exact .interL2 ih
  | interR _ _ i₁ i₂ => exact .interR i₁ i₂ | zeroL => exact .zeroL
  | oneL _ ih => exact .oneL ih | oneR => exact .oneR
  | bangL _ ih => exact .bangL ih | bangR _ ih => exact .bangR ih
  | bangP1 _ ih => exact .bangP1 ih | bangP2 _ ih => exact .bangP2 ih
  | bangC _ ih => exact .bangC ih

/-- Cut-free derivations in `RelBangLEwuzCutFree` embed into `RelBangLEwuzDeriv H`. -/
theorem RelBangLEwuzCutFree.toRelBangLEwuzDeriv {α : Type u} {H : Set (Sequent (BangFormula α))}
    {Φ : List (BangFormula α)} {B : BangFormula α} (hd : RelBangLEwuzCutFree Φ B) :
    RelBangLEwuzDeriv H Φ B := by
  induction hd with
  | axId A => exact .axId A
  | ldivL _ _ i₁ i₂ => exact .ldivL i₁ i₂ | ldivR _ ih => exact .ldivR ih
  | mulL _ ih => exact .mulL ih | rdivL _ _ i₁ i₂ => exact .rdivL i₁ i₂
  | rdivR _ ih => exact .rdivR ih | mulR _ _ i₁ i₂ => exact .mulR i₁ i₂
  | interL1 _ ih => exact .interL1 ih | interL2 _ ih => exact .interL2 ih
  | interR _ _ i₁ i₂ => exact .interR i₁ i₂ | zeroL => exact .zeroL
  | oneL _ ih => exact .oneL ih | oneR => exact .oneR
  | bangL _ ih => exact .bangL ih | bangR _ ih => exact .bangR ih
  | bangP1 _ ih => exact .bangP1 ih | bangP2 _ ih => exact .bangP2 ih
  | bangC _ ih => exact .bangC ih

/-- Relevant exponential derivations embed into $!\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$. -/
theorem RelBangLEwuzDeriv.toBangLEwuzDeriv {α : Type u} {H : Set (Sequent (BangFormula α))}
    {Φ : List (BangFormula α)} {B : BangFormula α} (hd : RelBangLEwuzDeriv H Φ B) :
    BangLEwuzDeriv H Φ B := by
  induction hd with
  | hyp hs => exact .hyp hs | axId A => exact .axId A
  | cut _ _ i₁ i₂ => exact .cut i₁ i₂ | ldivL _ _ i₁ i₂ => exact .ldivL i₁ i₂
  | ldivR _ ih => exact .ldivR ih | mulL _ ih => exact .mulL ih
  | rdivL _ _ i₁ i₂ => exact .rdivL i₁ i₂ | rdivR _ ih => exact .rdivR ih
  | mulR _ _ i₁ i₂ => exact .mulR i₁ i₂ | interL1 _ ih => exact .interL1 ih
  | interL2 _ ih => exact .interL2 ih | interR _ _ i₁ i₂ => exact .interR i₁ i₂
  | zeroL => exact .zeroL | oneL _ ih => exact .oneL ih | oneR => exact .oneR
  | bangL _ ih => exact .bangL ih | bangR _ ih => exact .bangR ih
  | bangP1 _ ih => exact .bangP1 ih | bangP2 _ ih => exact .bangP2 ih
  | bangC _ ih => exact .bangC ih

/-! ### Private List Splitting Helpers -/

private theorem append_cons_eq_append_cons {α : Type*}
    {Γ₁ Δ₁ Γ₂ Δ₂ : List α} {a b : α} (h : Γ₁ ++ a :: Δ₁ = Γ₂ ++ b :: Δ₂) :
    (∃ M, Γ₂ = Γ₁ ++ a :: M ∧ Δ₁ = M ++ b :: Δ₂) ∨
    (Γ₁ = Γ₂ ∧ a = b ∧ Δ₁ = Δ₂) ∨
    (∃ M, Γ₁ = Γ₂ ++ b :: M ∧ Δ₂ = M ++ a :: Δ₁) := by
  induction Γ₁ generalizing Γ₂ with
  | nil =>
    cases Γ₂ with
    | nil => simp only [List.nil_append, List.cons.injEq] at h; exact Or.inr (Or.inl ⟨rfl, h⟩)
    | cons x Γ₂' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact Or.inl ⟨Γ₂', by simp [h.1], h.2⟩
  | cons x Γ₁' ih =>
    cases Γ₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact Or.inr (Or.inr ⟨Γ₁', by simp [h.1], h.2.symm⟩)
    | cons y Γ₂' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases ih h.2 with ⟨M, rfl, hΔ⟩ | ⟨rfl, hab, hΔ⟩ | ⟨M, rfl, hΔ⟩
      · exact Or.inl ⟨M, by simp [h.1], hΔ⟩
      · exact Or.inr (Or.inl ⟨by simp [h.1], hab, hΔ⟩)
      · exact Or.inr (Or.inr ⟨M, by simp [h.1], hΔ⟩)

private theorem append_eq_append_cons {α : Type*}
    {Φ Δ Γ Δ' : List α} {a : α} (h : Φ ++ Δ = Γ ++ a :: Δ') :
    (∃ M, Γ = Φ ++ M ∧ Δ = M ++ a :: Δ') ∨
    (∃ M, Φ = Γ ++ a :: M ∧ Δ' = M ++ Δ) := by
  induction Φ generalizing Γ with
  | nil => exact Or.inl ⟨Γ, rfl, by simpa using h⟩
  | cons x Φ' ih =>
    cases Γ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact Or.inr ⟨Φ', by simp [h.1], h.2.symm⟩
    | cons y Γ' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases ih h.2 with ⟨M, rfl, hΔ⟩ | ⟨M, rfl, hΔ⟩
      · exact Or.inl ⟨M, by simp [h.1], hΔ⟩
      · exact Or.inr ⟨M, by simp [h.1], hΔ⟩

private theorem mem_map_bang_iff {α : Type u} {A : BangFormula α} {S : List (BangFormula α)}
    (h : A ∈ S.map .bang) : ∃ B, A = .bang B := by
  obtain ⟨B, _, rfl⟩ := List.mem_map.mp h
  exact ⟨B, rfl⟩

/-! ### Cut Elimination for $!\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ -/

private lemma bangR_inv_aux {α : Type u} {Ψ : List (BangFormula α)} {F A : BangFormula α}
    (hd : BangLEwuzCutFree Ψ F) (hF : F = .bang A) : BangLEwuzCutFree Ψ A := by
  induction hd with
  | axId X => subst hF; exact .bangL (Γ := []) (Δ := []) (.axId A)
  | ldivL d₁ _ _ ihb => exact .ldivL d₁ (ihb hF)
  | ldivR _ _ => cases hF
  | mulL _ ih => exact .mulL (ih hF)
  | rdivL d₁ _ _ ihb => exact .rdivL d₁ (ihb hF)
  | rdivR _ _ => cases hF
  | mulR _ _ _ _ => cases hF
  | interL1 _ ih => exact .interL1 (ih hF)
  | interL2 _ ih => exact .interL2 (ih hF)
  | interR _ _ _ _ => cases hF
  | zeroL => exact .zeroL
  | oneL _ ih => exact .oneL (ih hF)
  | oneR => cases hF
  | bangL _ ih => exact .bangL (ih hF)
  | bangR d _ => cases hF; exact d
  | bangW _ ih => exact .bangW (ih hF)
  | bangP1 _ ih => exact .bangP1 (ih hF)
  | bangP2 _ ih => exact .bangP2 (ih hF)
  | bangC _ ih => exact .bangC (ih hF)

/-- Invertibility of $!R$ in cut-free $!\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$. -/
theorem BangLEwuzCutFree.bangR_inv {α : Type u} {Ψ : List (BangFormula α)} {A : BangFormula α}
    (hd : BangLEwuzCutFree Ψ (.bang A)) : BangLEwuzCutFree Ψ A :=
  bangR_inv_aux hd rfl

private lemma bangW_block {α : Type u} {Γ Δ : List (BangFormula α)} (S : List (BangFormula α))
    {C : BangFormula α} (hd : BangLEwuzCutFree (Γ ++ Δ) C) :
    BangLEwuzCutFree (Γ ++ S.map .bang ++ Δ) C := by
  induction S generalizing Γ with
  | nil => simpa using hd
  | cons X S ih =>
    simpa [List.append_assoc] using
      BangLEwuzCutFree.bangW (Γ := Γ) (Δ := S.map .bang ++ Δ) (A := X)
        (by simpa [List.append_assoc] using ih hd)

private lemma bangP1_block {α : Type u} {Γ Φ Δ : List (BangFormula α)} (S : List (BangFormula α))
    {C : BangFormula α} (hd : BangLEwuzCutFree (Γ ++ Φ ++ S.map .bang ++ Δ) C) :
    BangLEwuzCutFree (Γ ++ S.map .bang ++ Φ ++ Δ) C := by
  induction S generalizing Γ with
  | nil => simpa using hd
  | cons X S ih =>
    have h1 : BangLEwuzCutFree ((Γ ++ [.bang X]) ++ Φ ++ S.map .bang ++ Δ) C := by
      simpa [List.append_assoc] using
        BangLEwuzCutFree.bangP1 (Γ := Γ) (Φ := Φ) (Δ := S.map .bang ++ Δ) (A := X)
          (by simpa [List.append_assoc] using hd)
    simpa [List.append_assoc] using ih h1

private lemma bangP2_block {α : Type u} {Γ Φ Δ : List (BangFormula α)} (S : List (BangFormula α))
    {C : BangFormula α} (hd : BangLEwuzCutFree (Γ ++ S.map .bang ++ Φ ++ Δ) C) :
    BangLEwuzCutFree (Γ ++ Φ ++ S.map .bang ++ Δ) C := by
  induction S generalizing Γ Δ with
  | nil => simpa using hd
  | cons X S ih =>
    have h1 : BangLEwuzCutFree ((Γ ++ [.bang X]) ++ S.map .bang ++ Φ ++ Δ) C := by
      simpa [List.append_assoc] using hd
    have h2 : BangLEwuzCutFree ((Γ ++ [.bang X]) ++ Φ ++ S.map .bang ++ Δ) C := ih h1
    simpa [List.append_assoc] using
      BangLEwuzCutFree.bangP2 (Γ := Γ) (Φ := Φ) (Δ := S.map .bang ++ Δ) (A := X)
        (by simpa [List.append_assoc] using h2)

private lemma bangC_block {α : Type u} {Γ Δ : List (BangFormula α)} (S : List (BangFormula α))
    {C : BangFormula α} (hd : BangLEwuzCutFree (Γ ++ S.map .bang ++ S.map .bang ++ Δ) C) :
    BangLEwuzCutFree (Γ ++ S.map .bang ++ Δ) C := by
  induction S generalizing Γ with
  | nil => simpa using hd
  | cons X S ih =>
    have hd' : BangLEwuzCutFree
        ((Γ ++ [.bang X]) ++ S.map .bang ++ .bang X :: (S.map .bang ++ Δ)) C := by
      simpa [List.append_assoc] using hd
    have h1 : BangLEwuzCutFree
        (Γ ++ .bang X :: .bang X :: (S.map .bang ++ S.map .bang ++ Δ)) C := by
      have h1a := BangLEwuzCutFree.bangP1 (Γ := Γ ++ [.bang X]) (Φ := S.map .bang)
        (Δ := S.map .bang ++ Δ) (A := X) (by simpa [List.append_assoc] using hd')
      simpa [List.append_assoc] using h1a
    have h2 : BangLEwuzCutFree ((Γ ++ [.bang X]) ++ S.map .bang ++ S.map .bang ++ Δ) C := by
      have h2a := BangLEwuzCutFree.bangC (Γ := Γ)
        (Δ := S.map .bang ++ S.map .bang ++ Δ) (A := X) h1
      simpa [List.append_assoc] using h2a
    simpa [List.append_assoc] using ih h2

private inductive BangMask {α : Type u} (S : List (BangFormula α)) (A : BangFormula α) :
    List (BangFormula α) → List (BangFormula α) → Prop where
  | nil : BangMask S A [] []
  | cons_keep {x : BangFormula α} {Ψ Ψ' : List (BangFormula α)} :
      BangMask S A Ψ Ψ' → BangMask S A (x :: Ψ) (x :: Ψ')
  | cons_repl {Ψ Ψ' : List (BangFormula α)} :
      BangMask S A Ψ Ψ' → BangMask S A (.bang A :: Ψ) (S.map .bang ++ Ψ')

private lemma BangMask.refl {α : Type u} (S : List (BangFormula α)) (A : BangFormula α)
    (Ψ : List (BangFormula α)) : BangMask S A Ψ Ψ := by
  induction Ψ with
  | nil => exact .nil
  | cons x Ψ ih => exact .cons_keep ih

private lemma BangMask.append {α : Type u} {S : List (BangFormula α)} {A : BangFormula α}
    {Ψ₁ Ψ₁' Ψ₂ Ψ₂' : List (BangFormula α)}
    (h₁ : BangMask S A Ψ₁ Ψ₁') (h₂ : BangMask S A Ψ₂ Ψ₂') :
    BangMask S A (Ψ₁ ++ Ψ₂) (Ψ₁' ++ Ψ₂') := by
  induction h₁ with
  | nil => simpa using h₂
  | cons_keep _ ih => exact .cons_keep ih
  | cons_repl _ ih => simpa [List.append_assoc] using .cons_repl ih

private lemma BangMask.split_append {α : Type u} {S : List (BangFormula α)} {A : BangFormula α}
    {Ψ₁ Ψ₂ Ψ' : List (BangFormula α)} (h : BangMask S A (Ψ₁ ++ Ψ₂) Ψ') :
    ∃ Ψ₁' Ψ₂', Ψ' = Ψ₁' ++ Ψ₂' ∧ BangMask S A Ψ₁ Ψ₁' ∧ BangMask S A Ψ₂ Ψ₂' := by
  induction Ψ₁ generalizing Ψ' with
  | nil => exact ⟨[], Ψ', rfl, .nil, by simpa using h⟩
  | cons x Ψ₁ ih =>
    simp only [List.cons_append] at h
    cases h with
    | cons_keep h' =>
      obtain ⟨Ψ₁', Ψ₂', rfl, h₁, h₂⟩ := ih h'
      exact ⟨x :: Ψ₁', Ψ₂', rfl, .cons_keep h₁, h₂⟩
    | cons_repl h' =>
      obtain ⟨Ψ₁', Ψ₂', rfl, h₁, h₂⟩ := ih h'
      exact ⟨S.map .bang ++ Ψ₁', Ψ₂', by simp [List.append_assoc], .cons_repl h₁, h₂⟩

private lemma BangMask.split_cons_ne {α : Type u} {S : List (BangFormula α)} {A x : BangFormula α}
    (hx : x ≠ .bang A) {Ψ Ψ' : List (BangFormula α)} (h : BangMask S A (x :: Ψ) Ψ') :
    ∃ Ψ₀, Ψ' = x :: Ψ₀ ∧ BangMask S A Ψ Ψ₀ := by
  cases h with
  | cons_keep h' => exact ⟨_, rfl, h'⟩
  | cons_repl => exact False.elim (hx rfl)

private lemma BangMask.split_cons_bang {α : Type u} {S : List (BangFormula α)}
    {A X : BangFormula α} {Ψ Ψ' : List (BangFormula α)} (h : BangMask S A (.bang X :: Ψ) Ψ') :
    (∃ Ψ₀, Ψ' = .bang X :: Ψ₀ ∧ BangMask S A Ψ Ψ₀) ∨
    (X = A ∧ ∃ Ψ₀, Ψ' = S.map .bang ++ Ψ₀ ∧ BangMask S A Ψ Ψ₀) := by
  cases h with
  | cons_keep h' => exact Or.inl ⟨_, rfl, h'⟩
  | cons_repl h' => exact Or.inr ⟨rfl, _, rfl, h'⟩

private lemma BangMask.map_bang {α : Type u} {S : List (BangFormula α)} {A : BangFormula α}
    {S₀ : List (BangFormula α)} {Ψ' : List (BangFormula α)}
    (h : BangMask S A (S₀.map .bang) Ψ') : ∃ S₁ : List (BangFormula α), Ψ' = S₁.map .bang := by
  induction S₀ generalizing Ψ' with
  | nil =>
    cases h
    exact ⟨[], rfl⟩
  | cons x S₀ ih =>
    simp only [List.map_cons] at h
    rcases BangMask.split_cons_bang h with ⟨Ψ₀, rfl, h'⟩ | ⟨rfl, Ψ₀, rfl, h'⟩
    · obtain ⟨S₁, rfl⟩ := ih h'
      exact ⟨x :: S₁, rfl⟩
    · obtain ⟨S₁, rfl⟩ := ih h'
      exact ⟨S ++ S₁, by simp [List.map_append]⟩

private lemma cutBang {α : Type u} {S : List (BangFormula α)} {A : BangFormula α}
    (ihA : ∀ {Γ Φ Δ : List (BangFormula α)} {C : BangFormula α},
      BangLEwuzCutFree Φ A → BangLEwuzCutFree (Γ ++ A :: Δ) C → BangLEwuzCutFree (Γ ++ Φ ++ Δ) C)
    (d₁ : BangLEwuzCutFree (S.map .bang) (.bang A))
    {Ψ : List (BangFormula α)} {C : BangFormula α} (d₂ : BangLEwuzCutFree Ψ C) :
    ∀ {Ψ' : List (BangFormula α)}, BangMask S A Ψ Ψ' → BangLEwuzCutFree Ψ' C := by
  induction d₂ with
  | axId X =>
    intro Ψ' h
    cases h with
    | cons_keep h' => cases h'; exact .axId X
    | cons_repl h' => cases h'; simpa using d₁
  | @ldivL Γ Φ Δ X Y C d₂a _ iha ihb =>
    intro Ψ' h
    obtain ⟨ΓΦ', Δ_rest, rfl, hΓΦ, hΔr⟩ := BangMask.split_append h
    obtain ⟨Γ', Φ', rfl, hΓ, hΦ⟩ := BangMask.split_append hΓΦ
    obtain ⟨Δ', rfl, hΔ⟩ := BangMask.split_cons_ne (by simp) hΔr
    simpa [List.append_assoc] using
      BangLEwuzCutFree.ldivL (iha hΦ) (ihb (.append hΓ (.cons_keep hΔ)))
  | ldivR _ ih =>
    intro Ψ' h
    exact .ldivR (ih (.cons_keep h))
  | @mulL Γ Δ X Y C _ ih =>
    intro Ψ' h
    obtain ⟨Γ', rest, rfl, hΓ, hr⟩ := BangMask.split_append h
    obtain ⟨Δ', rfl, hΔ⟩ := BangMask.split_cons_ne (by simp) hr
    exact .mulL (ih (.append hΓ (.cons_keep (.cons_keep hΔ))))
  | @rdivL Γ Φ Δ X Y C d₂a _ iha ihb =>
    intro Ψ' h
    simp only [List.append_assoc, List.cons_append] at h
    obtain ⟨Γ', rest, rfl, hΓ, hr⟩ := BangMask.split_append h
    obtain ⟨ΦΔ', rfl, hΦΔ⟩ := BangMask.split_cons_ne (by simp) hr
    obtain ⟨Φ', Δ', rfl, hΦ, hΔ⟩ := BangMask.split_append hΦΔ
    simpa [List.append_assoc] using
      BangLEwuzCutFree.rdivL (iha hΦ) (ihb (.append hΓ (.cons_keep hΔ)))
  | rdivR _ ih =>
    intro Ψ' h
    exact .rdivR (ih (.append h (.cons_keep .nil)))
  | mulR _ _ iha ihb =>
    intro Ψ' h
    obtain ⟨Φ', Δ', rfl, hΦ, hΔ⟩ := BangMask.split_append h
    exact .mulR (iha hΦ) (ihb hΔ)
  | @interL1 Γ Δ X Y C _ ih =>
    intro Ψ' h
    obtain ⟨Γ', rest, rfl, hΓ, hr⟩ := BangMask.split_append h
    obtain ⟨Δ', rfl, hΔ⟩ := BangMask.split_cons_ne (by simp) hr
    exact .interL1 (ih (.append hΓ (.cons_keep hΔ)))
  | @interL2 Γ Δ X Y C _ ih =>
    intro Ψ' h
    obtain ⟨Γ', rest, rfl, hΓ, hr⟩ := BangMask.split_append h
    obtain ⟨Δ', rfl, hΔ⟩ := BangMask.split_cons_ne (by simp) hr
    exact .interL2 (ih (.append hΓ (.cons_keep hΔ)))
  | interR _ _ iha ihb =>
    intro Ψ' h
    exact .interR (iha h) (ihb h)
  | @zeroL Γ Δ C =>
    intro Ψ' h
    obtain ⟨Γ', rest, rfl, _, hr⟩ := BangMask.split_append h
    obtain ⟨Δ', rfl, _⟩ := BangMask.split_cons_ne (by simp) hr
    exact .zeroL
  | @oneL Γ Δ C _ ih =>
    intro Ψ' h
    obtain ⟨Γ', rest, rfl, hΓ, hr⟩ := BangMask.split_append h
    obtain ⟨Δ', rfl, hΔ⟩ := BangMask.split_cons_ne (by simp) hr
    exact .oneL (ih (.append hΓ hΔ))
  | oneR =>
    intro Ψ' h
    cases h
    exact .oneR
  | @bangL Γ Δ X C _ ih =>
    intro Ψ' h
    obtain ⟨Γ', rest, rfl, hΓ, hr⟩ := BangMask.split_append h
    rcases BangMask.split_cons_bang hr with ⟨Δ', rfl, hΔ⟩ | ⟨rfl, Δ', rfl, hΔ⟩
    · exact .bangL (ih (.append hΓ (.cons_keep hΔ)))
    · simpa [List.append_assoc] using
        ihA d₁.bangR_inv (ih (.append hΓ (.cons_keep hΔ)))
  | @bangR S₀ B _ ih =>
    intro Ψ' h
    obtain ⟨S₁, rfl⟩ := BangMask.map_bang h
    exact .bangR (ih h)
  | @bangW Γ Δ X C _ ih =>
    intro Ψ' h
    obtain ⟨Γ', rest, rfl, hΓ, hr⟩ := BangMask.split_append h
    rcases BangMask.split_cons_bang hr with ⟨Δ', rfl, hΔ⟩ | ⟨rfl, Δ', rfl, hΔ⟩
    · exact .bangW (ih (.append hΓ hΔ))
    · simpa [List.append_assoc] using bangW_block S (ih (.append hΓ hΔ))
  | @bangP1 Γ Φ Δ X C _ ih =>
    intro Ψ' h
    simp only [List.append_assoc, List.cons_append] at h
    obtain ⟨Γ', rest, rfl, hΓ, hr⟩ := BangMask.split_append h
    rcases BangMask.split_cons_bang hr with ⟨ΦΔ', rfl, hΦΔ⟩ | ⟨rfl, ΦΔ', rfl, hΦΔ⟩
    · obtain ⟨Φ', Δ', rfl, hΦ, hΔ⟩ := BangMask.split_append hΦΔ
      have hPrem := ih (.append (.append hΓ hΦ) (.cons_keep hΔ))
      simpa [List.append_assoc] using BangLEwuzCutFree.bangP1 hPrem
    · obtain ⟨Φ', Δ', rfl, hΦ, hΔ⟩ := BangMask.split_append hΦΔ
      have hPrem : BangLEwuzCutFree (Γ' ++ Φ' ++ S.map .bang ++ Δ') C := by
        simpa [List.append_assoc] using ih (.append (.append hΓ hΦ) (.cons_repl hΔ))
      simpa [List.append_assoc] using bangP1_block S hPrem
  | @bangP2 Γ Φ Δ X C _ ih =>
    intro Ψ' h
    obtain ⟨ΓΦ', rest, rfl, hΓΦ, hr⟩ := BangMask.split_append h
    obtain ⟨Γ', Φ', rfl, hΓ, hΦ⟩ := BangMask.split_append hΓΦ
    rcases BangMask.split_cons_bang hr with ⟨Δ', rfl, hΔ⟩ | ⟨rfl, Δ', rfl, hΔ⟩
    · have hPrem := ih (.append (.append hΓ (.cons_keep hΦ)) hΔ)
      simpa [List.append_assoc] using BangLEwuzCutFree.bangP2 hPrem
    · have hPrem : BangLEwuzCutFree (Γ' ++ S.map .bang ++ Φ' ++ Δ') C := by
        simpa [List.append_assoc] using ih (.append (.append hΓ (.cons_repl hΦ)) hΔ)
      simpa [List.append_assoc] using bangP2_block S hPrem
  | @bangC Γ Δ X C _ ih =>
    intro Ψ' h
    obtain ⟨Γ', rest, rfl, hΓ, hr⟩ := BangMask.split_append h
    rcases BangMask.split_cons_bang hr with ⟨Δ', rfl, hΔ⟩ | ⟨rfl, Δ', rfl, hΔ⟩
    · exact .bangC (ih (.append hΓ (.cons_keep (.cons_keep hΔ))))
    · have hPrem : BangLEwuzCutFree (Γ' ++ S.map .bang ++ S.map .bang ++ Δ') C := by
        simpa [List.append_assoc] using ih (.append hΓ (.cons_repl (.cons_repl hΔ)))
      simpa [List.append_assoc] using bangC_block S hPrem

private lemma cut_right {α : Type u} {A : BangFormula α}
    (ihSize : ∀ {A' : BangFormula α}, A'.size < A.size →
      ∀ {Γ Φ Δ : List (BangFormula α)} {C : BangFormula α},
        BangLEwuzCutFree Φ A' → BangLEwuzCutFree (Γ ++ A' :: Δ) C →
          BangLEwuzCutFree (Γ ++ Φ ++ Δ) C)
    {Φ : List (BangFormula α)} (d₁ : BangLEwuzCutFree Φ A)
    (hRight :
      (A = .one ∧ Φ = []) ∨
      (∃ X Y Φ₁ Φ₂, A = .mul X Y ∧ Φ = Φ₁ ++ Φ₂ ∧
        BangLEwuzCutFree Φ₁ X ∧ BangLEwuzCutFree Φ₂ Y) ∨
      (∃ X Y, A = .ldiv X Y ∧ BangLEwuzCutFree (X :: Φ) Y) ∨
      (∃ Y X, A = .rdiv Y X ∧ BangLEwuzCutFree (Φ ++ [X]) Y) ∨
      (∃ X Y, A = .inter X Y ∧ BangLEwuzCutFree Φ X ∧ BangLEwuzCutFree Φ Y))
    {Ψ : List (BangFormula α)} {C : BangFormula α} (d₂ : BangLEwuzCutFree Ψ C) :
    ∀ {Γ Δ : List (BangFormula α)}, Ψ = Γ ++ A :: Δ → BangLEwuzCutFree (Γ ++ Φ ++ Δ) C := by
  have hNotBang : ∀ X, A ≠ .bang X := by
    intro X hX
    rcases hRight with ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ |
      ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> simp [hX] at h
  induction d₂ with
  | axId _ =>
    intro Γ Δ hΨ
    cases Γ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hΨ
      rcases hΨ with ⟨rfl, rfl⟩; simpa using d₁
    | cons _ _ => simp at hΨ
  | @ldivL Γ₂ Φ₂ Δ₂ X Y C d₂a d₂b iha ihb =>
    intro Γ Δ hΨ
    rcases append_cons_eq_append_cons hΨ with
      ⟨M, rfl, rfl⟩ | ⟨hΓ, hEq, rfl⟩ | ⟨M, hLeft, rfl⟩
    · have h' := ihb (Γ := Γ₂ ++ Y :: M) (Δ := Δ) (by simp [List.append_assoc])
      simpa [List.append_assoc] using
        BangLEwuzCutFree.ldivL d₂a (by simpa [List.append_assoc] using h')
    · subst hEq
      rcases hRight with ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨X', Y', h, d₁'⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
      have hMid : BangLEwuzCutFree (Φ₂ ++ Φ) Y := by
        simpa using ihSize (by simp; omega) d₂a (Γ := []) (Δ := Φ) (by simpa using d₁')
      simpa [← hΓ, List.append_assoc] using ihSize (by simp; omega) hMid d₂b
    · rcases append_eq_append_cons hLeft with ⟨M', rfl, rfl⟩ | ⟨M', rfl, rfl⟩
      · simpa [List.append_assoc] using
          BangLEwuzCutFree.ldivL (Γ := Γ₂) (Δ := Δ₂) (iha (Γ := M') (Δ := M) rfl) d₂b
      · have h' := ihb (Γ := Γ) (Δ := M' ++ Y :: Δ₂) (by simp [List.append_assoc])
        simpa [List.append_assoc] using BangLEwuzCutFree.ldivL (Γ := Γ ++ Φ ++ M') (Δ := Δ₂) d₂a
          (by simpa [List.append_assoc] using h')
  | ldivR _ ih =>
    intro Γ Δ hΨ; exact .ldivR (ih (Γ := _ :: Γ) (Δ := Δ) (by simp [hΨ]))
  | @mulL Γ₂ Δ₂ X Y C d₂' ih =>
    intro Γ Δ hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨rfl, hEq, rfl⟩ | ⟨M, rfl, rfl⟩
    · have h' := ih (Γ := Γ₂ ++ X :: Y :: M) (Δ := Δ) (by simp [List.append_assoc])
      simpa [List.append_assoc] using BangLEwuzCutFree.mulL (Γ := Γ₂) (Δ := M ++ Φ ++ Δ)
        (by simpa [List.append_assoc] using h')
    · subst hEq
      rcases hRight with ⟨h, _⟩ | ⟨X', Y', Φ₁, Φ₂, h, rfl, d₁a, d₁b⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
      have h1 : BangLEwuzCutFree ((Γ₂ ++ [X]) ++ Φ₂ ++ Δ₂) C :=
        ihSize (by simp; omega) d₁b (by simpa [List.append_assoc] using d₂')
      simpa [List.append_assoc] using
        ihSize (by simp; omega) d₁a (by simpa [List.append_assoc] using h1)
    · have h' := ih (Γ := Γ) (Δ := M ++ X :: Y :: Δ₂) (by simp [List.append_assoc])
      simpa [List.append_assoc] using BangLEwuzCutFree.mulL (Γ := Γ ++ Φ ++ M) (Δ := Δ₂)
        (by simpa [List.append_assoc] using h')
  | @rdivL Γ₂ Φ₂ Δ₂ X Y C d₂a d₂b iha ihb =>
    intro Γ Δ hΨ
    rw [List.append_assoc] at hΨ
    rcases append_cons_eq_append_cons hΨ with
      ⟨M, rfl, hRightEq⟩ | ⟨rfl, hEq, rfl⟩ | ⟨M, rfl, rfl⟩
    · rcases append_eq_append_cons hRightEq with ⟨M', rfl, rfl⟩ | ⟨M', rfl, rfl⟩
      · have h' := ihb (Γ := Γ₂ ++ Y :: M') (Δ := Δ) (by simp [List.append_assoc])
        simpa [List.append_assoc] using BangLEwuzCutFree.rdivL (Γ := Γ₂) (Δ := M' ++ Φ ++ Δ) d₂a
          (by simpa [List.append_assoc] using h')
      · simpa [List.append_assoc] using
          BangLEwuzCutFree.rdivL (Γ := Γ₂) (Δ := Δ₂) (iha (Γ := M) (Δ := M') rfl) d₂b
    · subst hEq
      rcases hRight with ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨Y', X', h, d₁'⟩ | ⟨_, _, h, _⟩ <;> cases h
      have hMid : BangLEwuzCutFree (Φ ++ Φ₂) Y := by
        simpa [List.append_assoc] using
          ihSize (by simp; omega) d₂a (Γ := Φ) (Δ := []) (by simpa using d₁')
      simpa [List.append_assoc] using ihSize (by simp; omega) hMid d₂b
    · have h' := ihb (Γ := Γ) (Δ := M ++ Y :: Δ₂) (by simp [List.append_assoc])
      simpa [List.append_assoc] using BangLEwuzCutFree.rdivL (Γ := Γ ++ Φ ++ M) (Δ := Δ₂) d₂a
        (by simpa [List.append_assoc] using h')
  | @rdivR _ X _ _ ih =>
    intro Γ Δ hΨ
    have h' := ih (Γ := Γ) (Δ := Δ ++ [X]) (by simp [hΨ, List.append_assoc])
    exact BangLEwuzCutFree.rdivR (by simpa [List.append_assoc] using h')
  | @mulR Φ₂ Δ₂ X Y d₂a d₂b iha ihb =>
    intro Γ Δ hΨ
    rcases append_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨M, rfl, rfl⟩
    · simpa [List.append_assoc] using BangLEwuzCutFree.mulR d₂a (ihb (Γ := M) (Δ := Δ) rfl)
    · simpa [List.append_assoc] using BangLEwuzCutFree.mulR (iha (Γ := Γ) (Δ := M) rfl) d₂b
  | @interL1 Γ₂ Δ₂ X Y C d₂' ih =>
    intro Γ Δ hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨rfl, hEq, rfl⟩ | ⟨M, rfl, rfl⟩
    · have h' := ih (Γ := Γ₂ ++ X :: M) (Δ := Δ) (by simp [List.append_assoc])
      simpa [List.append_assoc] using BangLEwuzCutFree.interL1 (Γ := Γ₂) (Δ := M ++ Φ ++ Δ)
        (by simpa [List.append_assoc] using h')
    · subst hEq
      rcases hRight with ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨X', Y', h, d₁a, _⟩ <;> cases h
      exact ihSize (by simp; omega) d₁a d₂'
    · have h' := ih (Γ := Γ) (Δ := M ++ X :: Δ₂) (by simp [List.append_assoc])
      simpa [List.append_assoc] using BangLEwuzCutFree.interL1 (Γ := Γ ++ Φ ++ M) (Δ := Δ₂)
        (by simpa [List.append_assoc] using h')
  | @interL2 Γ₂ Δ₂ X Y C d₂' ih =>
    intro Γ Δ hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨rfl, hEq, rfl⟩ | ⟨M, rfl, rfl⟩
    · have h' := ih (Γ := Γ₂ ++ Y :: M) (Δ := Δ) (by simp [List.append_assoc])
      simpa [List.append_assoc] using BangLEwuzCutFree.interL2 (Γ := Γ₂) (Δ := M ++ Φ ++ Δ)
        (by simpa [List.append_assoc] using h')
    · subst hEq
      rcases hRight with ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨X', Y', h, _, d₁b⟩ <;> cases h
      exact ihSize (by simp; omega) d₁b d₂'
    · have h' := ih (Γ := Γ) (Δ := M ++ Y :: Δ₂) (by simp [List.append_assoc])
      simpa [List.append_assoc] using BangLEwuzCutFree.interL2 (Γ := Γ ++ Φ ++ M) (Δ := Δ₂)
        (by simpa [List.append_assoc] using h')
  | interR _ _ iha ihb => intro Γ Δ hΨ; exact .interR (iha hΨ) (ihb hΨ)
  | @zeroL Γ₂ Δ₂ C =>
    intro Γ Δ hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨_, hEq, _⟩ | ⟨M, rfl, rfl⟩
    · simpa [List.append_assoc] using BangLEwuzCutFree.zeroL (Γ := Γ₂) (Δ := M ++ Φ ++ Δ)
    · subst hEq
      rcases hRight with ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
    · simpa [List.append_assoc] using BangLEwuzCutFree.zeroL (Γ := Γ ++ Φ ++ M) (Δ := Δ₂)
  | @oneL Γ₂ Δ₂ C d₂' ih =>
    intro Γ Δ hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨rfl, hEq, rfl⟩ | ⟨M, rfl, rfl⟩
    · have h' := ih (Γ := Γ₂ ++ M) (Δ := Δ) (by simp [List.append_assoc])
      simpa [List.append_assoc] using BangLEwuzCutFree.oneL (Γ := Γ₂) (Δ := M ++ Φ ++ Δ)
        (by simpa [List.append_assoc] using h')
    · subst hEq
      rcases hRight with ⟨_, rfl⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> try cases h
      simpa using d₂'
    · have h' := ih (Γ := Γ) (Δ := M ++ Δ₂) (by simp [List.append_assoc])
      simpa [List.append_assoc] using BangLEwuzCutFree.oneL (Γ := Γ ++ Φ ++ M) (Δ := Δ₂)
        (by simpa [List.append_assoc] using h')
  | oneR => intro Γ Δ hΨ; cases Γ <;> cases hΨ
  | @bangL Γ₂ Δ₂ X C _ ih =>
    intro Γ Δ hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨_, hEq, _⟩ | ⟨M, rfl, rfl⟩
    · have h' := ih (Γ := Γ₂ ++ X :: M) (Δ := Δ) (by simp [List.append_assoc])
      simpa [List.append_assoc] using BangLEwuzCutFree.bangL (Γ := Γ₂) (Δ := M ++ Φ ++ Δ)
        (by simpa [List.append_assoc] using h')
    · exact False.elim (hNotBang X hEq.symm)
    · have h' := ih (Γ := Γ) (Δ := M ++ X :: Δ₂) (by simp [List.append_assoc])
      simpa [List.append_assoc] using BangLEwuzCutFree.bangL (Γ := Γ ++ Φ ++ M) (Δ := Δ₂)
        (by simpa [List.append_assoc] using h')
  | @bangR S₂ _ _ _ =>
    intro Γ Δ hΨ
    have hm : A ∈ S₂.map .bang := by rw [hΨ]; simp
    obtain ⟨X, hX⟩ := mem_map_bang_iff hm
    exact False.elim (hNotBang X hX)
  | @bangW Γ₂ Δ₂ X C _ ih =>
    intro Γ Δ hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨_, hEq, _⟩ | ⟨M, rfl, rfl⟩
    · have h' := ih (Γ := Γ₂ ++ M) (Δ := Δ) (by simp [List.append_assoc])
      simpa [List.append_assoc] using BangLEwuzCutFree.bangW (Γ := Γ₂) (Δ := M ++ Φ ++ Δ)
        (by simpa [List.append_assoc] using h')
    · exact False.elim (hNotBang X hEq.symm)
    · have h' := ih (Γ := Γ) (Δ := M ++ Δ₂) (by simp [List.append_assoc])
      simpa [List.append_assoc] using BangLEwuzCutFree.bangW (Γ := Γ ++ Φ ++ M) (Δ := Δ₂)
        (by simpa [List.append_assoc] using h')
  | @bangP1 Γ₂ Φ₂ Δ₂ X C _ ih =>
    intro Γ Δ hΨ
    simp only [List.append_assoc, List.cons_append] at hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, hRightEq⟩ | ⟨_, hEq, _⟩ | ⟨M, rfl, rfl⟩
    · rcases append_eq_append_cons hRightEq with ⟨K, rfl, rfl⟩ | ⟨K, rfl, rfl⟩
      · have h' := ih (Γ := Γ₂ ++ Φ₂ ++ .bang X :: K) (Δ := Δ) (by simp [List.append_assoc])
        simpa [List.append_assoc] using BangLEwuzCutFree.bangP1 (Γ := Γ₂) (Φ := Φ₂)
          (Δ := K ++ Φ ++ Δ) (by simpa [List.append_assoc] using h')
      · have h' := ih (Γ := Γ₂ ++ M) (Δ := K ++ .bang X :: Δ₂) (by simp [List.append_assoc])
        simpa [List.append_assoc] using BangLEwuzCutFree.bangP1 (Γ := Γ₂)
          (Φ := M ++ Φ ++ K) (Δ := Δ₂) (by simpa [List.append_assoc] using h')
    · exact False.elim (hNotBang X hEq.symm)
    · have h' := ih (Γ := Γ) (Δ := M ++ Φ₂ ++ .bang X :: Δ₂) (by simp [List.append_assoc])
      simpa [List.append_assoc] using BangLEwuzCutFree.bangP1 (Γ := Γ ++ Φ ++ M) (Φ := Φ₂)
        (Δ := Δ₂) (by simpa [List.append_assoc] using h')
  | @bangP2 Γ₂ Φ₂ Δ₂ X C _ ih =>
    intro Γ Δ hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, hL, rfl⟩ | ⟨_, hEq, _⟩ | ⟨M, hLeft, rfl⟩
    · have h' := ih (Γ := Γ₂ ++ .bang X :: Φ₂ ++ M) (Δ := Δ) (by simp [List.append_assoc])
      simpa [hL, List.append_assoc] using BangLEwuzCutFree.bangP2 (Γ := Γ₂) (Φ := Φ₂)
        (Δ := M ++ Φ ++ Δ) (by simpa [List.append_assoc] using h')
    · exact False.elim (hNotBang X hEq.symm)
    · rcases append_eq_append_cons hLeft with ⟨K, rfl, rfl⟩ | ⟨K, rfl, rfl⟩
      · have h' := ih (Γ := Γ₂ ++ .bang X :: K) (Δ := M ++ Δ₂) (by simp [List.append_assoc])
        simpa [List.append_assoc] using BangLEwuzCutFree.bangP2 (Γ := Γ₂)
          (Φ := K ++ Φ ++ M) (Δ := Δ₂) (by simpa [List.append_assoc] using h')
      · have h' := ih (Γ := Γ) (Δ := K ++ .bang X :: Φ₂ ++ Δ₂) (by simp [List.append_assoc])
        simpa [List.append_assoc] using BangLEwuzCutFree.bangP2 (Γ := Γ ++ Φ ++ K) (Φ := Φ₂)
          (Δ := Δ₂) (by simpa [List.append_assoc] using h')
  | @bangC Γ₂ Δ₂ X C _ ih =>
    intro Γ Δ hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨_, hEq, _⟩ | ⟨M, rfl, rfl⟩
    · have h' := ih (Γ := Γ₂ ++ .bang X :: .bang X :: M) (Δ := Δ) (by simp [List.append_assoc])
      simpa [List.append_assoc] using BangLEwuzCutFree.bangC (Γ := Γ₂) (Δ := M ++ Φ ++ Δ)
        (by simpa [List.append_assoc] using h')
    · exact False.elim (hNotBang X hEq.symm)
    · have h' := ih (Γ := Γ) (Δ := M ++ .bang X :: .bang X :: Δ₂) (by simp [List.append_assoc])
      simpa [List.append_assoc] using BangLEwuzCutFree.bangC (Γ := Γ ++ Φ ++ M) (Δ := Δ₂)
        (by simpa [List.append_assoc] using h')

private lemma cut_aux {α : Type u} (n : ℕ) :
    ∀ {A : BangFormula α}, A.size ≤ n →
      ∀ {Γ Φ Δ : List (BangFormula α)} {C : BangFormula α},
        BangLEwuzCutFree Φ A → BangLEwuzCutFree (Γ ++ A :: Δ) C →
          BangLEwuzCutFree (Γ ++ Φ ++ Δ) C := by
  induction n with
  | zero => intro A hA; exact False.elim (Nat.not_lt_zero _ (lt_of_lt_of_le A.size_pos hA))
  | succ n ih =>
    intro A hA Γ Φ Δ C d₁ d₂
    have ihLt : ∀ {B : BangFormula α}, B.size ≤ n + 1 → ∀ {A' : BangFormula α}, A'.size < B.size →
        ∀ {Γ' Φ' Δ' : List (BangFormula α)} {C' : BangFormula α},
          BangLEwuzCutFree Φ' A' → BangLEwuzCutFree (Γ' ++ A' :: Δ') C' →
            BangLEwuzCutFree (Γ' ++ Φ' ++ Δ') C' :=
      fun {_} hle {_} hlt => ih (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hle))
    induction d₁ generalizing Γ Δ C with
    | axId _ => simpa using d₂
    | @ldivL Γ₁ Φ₁ Δ₁ _ _ _ d₁a _ _ ihb =>
      simpa [List.append_assoc] using
        BangLEwuzCutFree.ldivL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ) d₁a
          (by simpa [List.append_assoc] using ihb hA d₂)
    | @ldivR Φ₁ X Y d₁' _ =>
      exact cut_right (ihLt hA) (.ldivR d₁')
        (Or.inr (Or.inr (Or.inl ⟨X, Y, rfl, d₁'⟩))) d₂ rfl
    | @mulL Γ₁ Δ₁ _ _ _ _ ih₁ =>
      simpa [List.append_assoc] using
        BangLEwuzCutFree.mulL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
          (by simpa [List.append_assoc] using ih₁ hA d₂)
    | @rdivL Γ₁ Φ₁ Δ₁ _ _ _ d₁a _ _ ihb =>
      simpa [List.append_assoc] using
        BangLEwuzCutFree.rdivL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ) d₁a
          (by simpa [List.append_assoc] using ihb hA d₂)
    | @rdivR Φ₁ X Y d₁' _ =>
      exact cut_right (ihLt hA) (.rdivR d₁')
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨Y, X, rfl, d₁'⟩)))) d₂ rfl
    | @mulR Φ₁ Φ₂ X Y d₁a d₁b _ _ =>
      exact cut_right (ihLt hA) (.mulR d₁a d₁b)
        (Or.inr (Or.inl ⟨X, Y, Φ₁, Φ₂, rfl, rfl, d₁a, d₁b⟩)) d₂ rfl
    | @interL1 Γ₁ Δ₁ _ _ _ _ ih₁ =>
      simpa [List.append_assoc] using
        BangLEwuzCutFree.interL1 (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
          (by simpa [List.append_assoc] using ih₁ hA d₂)
    | @interL2 Γ₁ Δ₁ _ _ _ _ ih₁ =>
      simpa [List.append_assoc] using
        BangLEwuzCutFree.interL2 (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
          (by simpa [List.append_assoc] using ih₁ hA d₂)
    | @interR Φ₁ X Y d₁a d₁b _ _ =>
      exact cut_right (ihLt hA) (.interR d₁a d₁b)
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨X, Y, rfl, d₁a, d₁b⟩)))) d₂ rfl
    | @zeroL Γ₁ Δ₁ _ =>
      simpa [List.append_assoc] using BangLEwuzCutFree.zeroL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
    | @oneL Γ₁ Δ₁ _ _ ih₁ =>
      simpa [List.append_assoc] using
        BangLEwuzCutFree.oneL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
          (by simpa [List.append_assoc] using ih₁ hA d₂)
    | oneR =>
      exact cut_right (ihLt hA) .oneR (Or.inl ⟨rfl, rfl⟩) d₂ rfl
    | @bangL Γ₁ Δ₁ _ _ _ ih₁ =>
      simpa [List.append_assoc] using
        BangLEwuzCutFree.bangL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
          (by simpa [List.append_assoc] using ih₁ hA d₂)
    | @bangR S X d₁' _ =>
      have hMask : BangMask S X (Γ ++ .bang X :: Δ) (Γ ++ S.map .bang ++ Δ) := by
        simpa [List.append_assoc] using
          BangMask.append (BangMask.refl S X Γ) (.cons_repl (BangMask.refl S X Δ))
      exact cutBang (ihLt hA (by simp)) (.bangR d₁') d₂ hMask
    | @bangW Γ₁ Δ₁ _ _ _ ih₁ =>
      simpa [List.append_assoc] using
        BangLEwuzCutFree.bangW (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
          (by simpa [List.append_assoc] using ih₁ hA d₂)
    | @bangP1 Γ₁ Φ₁ Δ₁ _ _ _ ih₁ =>
      simpa [List.append_assoc] using
        BangLEwuzCutFree.bangP1 (Γ := Γ ++ Γ₁) (Φ := Φ₁) (Δ := Δ₁ ++ Δ)
          (by simpa [List.append_assoc] using ih₁ hA d₂)
    | @bangP2 Γ₁ Φ₁ Δ₁ _ _ _ ih₁ =>
      simpa [List.append_assoc] using
        BangLEwuzCutFree.bangP2 (Γ := Γ ++ Γ₁) (Φ := Φ₁) (Δ := Δ₁ ++ Δ)
          (by simpa [List.append_assoc] using ih₁ hA d₂)
    | @bangC Γ₁ Δ₁ _ _ _ ih₁ =>
      simpa [List.append_assoc] using
        BangLEwuzCutFree.bangC (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
          (by simpa [List.append_assoc] using ih₁ hA d₂)

/-- Cut admissibility in cut-free $!\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$. -/
theorem BangLEwuzCutFree.cut {α : Type u} {Γ Φ Δ : List (BangFormula α)} {A C : BangFormula α}
    (d₁ : BangLEwuzCutFree Φ A) (d₂ : BangLEwuzCutFree (Γ ++ A :: Δ) C) :
    BangLEwuzCutFree (Γ ++ Φ ++ Δ) C :=
  cut_aux A.size (le_refl _) d₁ d₂

/-- Cut elimination for pure derivability in $!\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$. -/
theorem BangLEwuzDeriv.toCutFree {α : Type u} {Φ : List (BangFormula α)} {B : BangFormula α}
    (hd : BangLEwuzDeriv ∅ Φ B) : BangLEwuzCutFree Φ B := by
  induction hd with
  | hyp hs => exact False.elim hs
  | axId A => exact .axId A
  | cut _ _ i₁ i₂ => exact BangLEwuzCutFree.cut i₁ i₂
  | ldivL _ _ i₁ i₂ => exact .ldivL i₁ i₂ | ldivR _ ih => exact .ldivR ih
  | mulL _ ih => exact .mulL ih | rdivL _ _ i₁ i₂ => exact .rdivL i₁ i₂
  | rdivR _ ih => exact .rdivR ih | mulR _ _ i₁ i₂ => exact .mulR i₁ i₂
  | interL1 _ ih => exact .interL1 ih | interL2 _ ih => exact .interL2 ih
  | interR _ _ i₁ i₂ => exact .interR i₁ i₂ | zeroL => exact .zeroL
  | oneL _ ih => exact .oneL ih | oneR => exact .oneR
  | bangL _ ih => exact .bangL ih | bangR _ ih => exact .bangR ih
  | bangW _ ih => exact .bangW ih | bangP1 _ ih => exact .bangP1 ih
  | bangP2 _ ih => exact .bangP2 ih | bangC _ ih => exact .bangC ih

/-- Pure derivability in $!\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ coincides with
cut-free derivability. -/
theorem bangLEwuzDeriv_empty_iff_cutFree {α : Type u}
    {Φ : List (BangFormula α)} {B : BangFormula α} :
    BangLEwuzDeriv ∅ Φ B ↔ BangLEwuzCutFree Φ B :=
  ⟨BangLEwuzDeriv.toCutFree, BangLEwuzCutFree.toBangLEwuzDeriv⟩

end Papers.arxiv_2210_00654
