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

public import Papers.arxiv_2210_00654.GraphConstruction

/-!
# Iterative Division Syntax, Cut Elimination, and Graph System

Formalizes under standard Lean axioms the syntax, infinitary Gentzen sequent calculi, cut
elimination, product-splitting, pure conservativity, and `GraphSystem` for iterative divisions
($A^* \backslash B$, $B / A^*$) from Section 5 of Stepan L. Kuznetsov, *Relational Models for the
Lambek Calculus with Intersection and Constants*, `arXiv:2210.00654v1` (LMCS 19(4:32), 2023).

## Main declarations

- `ItDFormula`, `ConstFreeItDFormula`, `Formula.toItDFormula`, `ConstFreeItDFormula.toItDFormula`:
  formula languages with iterative divisions and canonical embeddings.
- `ItDFormula.size`, `ItDFormula.iterMul`, `ItDFormula.curryLeft`: complexity, $A^n$, currying.
- `LEwuzItDDeriv`, `LEwuzItDCutFree`, `LEwItDDeriv`: infinitary calculi
  $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$ and
  $\mathbf{L}^\Lambda\wedge\mathrm{ItD}$.
- `LEwuzItDCutFree.cut`, `LEwuzItDDeriv.toCutFree`, `lewuzItDDeriv_empty_mul_nil_iff`,
  `lewuzItDDeriv_one_mul_iff`: cut elimination and empty/unit product splitting.
- `LEwItDDeriv.empty_iff_lewuzItDDeriv_empty`, `itDGraphSystem`: pure conservativity and
  `GraphSystem` instance.

## Source correspondence & errata

- Section 5 (`Rmod_unit_jour.tex` lines 802–835, 849, 856). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2210_00654

universe u

/-! ### Iterative Division Syntax and Embeddings -/

/-- Formulas of $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$ over `α`;
`iterLdiv A B` denotes $A^* \backslash B$ and `iterRdiv B A` denotes $B / A^*$. -/
inductive ItDFormula (α : Type u) : Type u where
  | var (a : α) : ItDFormula α | zero : ItDFormula α | one : ItDFormula α
  | mul (A B : ItDFormula α) : ItDFormula α | ldiv (A B : ItDFormula α) : ItDFormula α
  | rdiv (B A : ItDFormula α) : ItDFormula α | inter (A B : ItDFormula α) : ItDFormula α
  | iterLdiv (A B : ItDFormula α) : ItDFormula α | iterRdiv (B A : ItDFormula α) : ItDFormula α
  deriving DecidableEq

namespace ItDFormula

/-- Syntactic complexity of an `ItDFormula`. -/
def size {α : Type u} : ItDFormula α → ℕ
  | .var _ | .zero | .one => 1
  | .mul A B | .ldiv A B | .rdiv A B | .inter A B | .iterLdiv A B | .iterRdiv A B =>
    A.size + B.size + 1

/-- Definitional specification of `ItDFormula.size`. -/
theorem size_def {α : Type u} (F : ItDFormula α) : F.size = match F with
    | .var _ | .zero | .one => 1
    | .mul A B | .ldiv A B | .rdiv A B | .inter A B | .iterLdiv A B | .iterRdiv A B =>
      A.size + B.size + 1 := by cases F <;> rfl

@[simp] private lemma size_mul {α : Type u} (A B : ItDFormula α) :
    (mul A B).size = A.size + B.size + 1 := by rw [size_def]
@[simp] private lemma size_ldiv {α : Type u} (A B : ItDFormula α) :
    (ldiv A B).size = A.size + B.size + 1 := by rw [size_def]
@[simp] private lemma size_rdiv {α : Type u} (B A : ItDFormula α) :
    (rdiv B A).size = B.size + A.size + 1 := by rw [size_def]
@[simp] private lemma size_inter {α : Type u} (A B : ItDFormula α) :
    (inter A B).size = A.size + B.size + 1 := by rw [size_def]
@[simp] private lemma size_iterLdiv {α : Type u} (A B : ItDFormula α) :
    (iterLdiv A B).size = A.size + B.size + 1 := by rw [size_def]
@[simp] private lemma size_iterRdiv {α : Type u} (B A : ItDFormula α) :
    (iterRdiv B A).size = B.size + A.size + 1 := by rw [size_def]

/-- Every `ItDFormula` has strictly positive complexity. -/
theorem size_pos {α : Type u} (F : ItDFormula α) : 0 < F.size := by
  cases F <;> rw [size_def] <;> simp

/-- Right-associated $n$-fold product $A^n$: $A^0 = \mathbf{1}$ and $A^{n+1} = A \cdot A^n$. -/
def iterMul {α : Type u} (A : ItDFormula α) : ℕ → ItDFormula α
  | 0 => .one | n + 1 => .mul A (iterMul A n)

/-- Definitional specification of `ItDFormula.iterMul`. -/
theorem iterMul_def {α : Type u} (A : ItDFormula α) (n : ℕ) :
    A.iterMul n = match n with | 0 => .one | m + 1 => .mul A (A.iterMul m) := by cases n <;> rfl
/-- Base case $A^0 = \mathbf{1}$. -/
@[simp, grind =] lemma iterMul_zero {α : Type u} (A : ItDFormula α) :
    A.iterMul 0 = .one := by rw [iterMul_def]
/-- Inductive step $A^{n+1} = A \cdot A^n$. -/
@[simp, grind =] lemma iterMul_succ {α : Type u} (A : ItDFormula α) (n : ℕ) :
    A.iterMul (n + 1) = .mul A (A.iterMul n) := by rw [iterMul_def]

/-- Iterated left-division currying $A_n \backslash (\cdots (A_1 \backslash B) \cdots)$. -/
def curryLeft {α : Type u} : List (ItDFormula α) → ItDFormula α → ItDFormula α
  | [], B => B | A :: Φ, B => curryLeft Φ (.ldiv A B)

/-- Definitional specification of `ItDFormula.curryLeft`. -/
theorem curryLeft_def {α : Type u} (Φ : List (ItDFormula α)) (B : ItDFormula α) :
    curryLeft Φ B = match Φ with | [] => B | A :: Ψ => curryLeft Ψ (.ldiv A B) := by
  cases Φ <;> rfl
/-- Base case of `ItDFormula.curryLeft`. -/
@[simp, grind =] lemma curryLeft_nil {α : Type u} (B : ItDFormula α) :
    curryLeft [] B = B := by rw [curryLeft_def]
/-- Cons step of `ItDFormula.curryLeft`. -/
@[simp, grind =] lemma curryLeft_cons {α : Type u} (A : ItDFormula α) (Φ : List (ItDFormula α))
    (B : ItDFormula α) : curryLeft (A :: Φ) B = curryLeft Φ (.ldiv A B) := by rw [curryLeft_def]

end ItDFormula

/-- Canonical embedding of `Formula α` into `ItDFormula α`. -/
def Formula.toItDFormula {α : Type u} : Formula α → ItDFormula α
  | .var a => .var a | .zero => .zero | .one => .one
  | .mul A B => .mul A.toItDFormula B.toItDFormula
  | .ldiv A B => .ldiv A.toItDFormula B.toItDFormula
  | .rdiv B A => .rdiv B.toItDFormula A.toItDFormula
  | .inter A B => .inter A.toItDFormula B.toItDFormula

namespace Formula

/-- Definitional specification of `Formula.toItDFormula`. -/
theorem toItDFormula_def {α : Type u} (F : Formula α) : F.toItDFormula = match F with
    | .var a => .var a | .zero => .zero | .one => .one
    | .mul A B => .mul A.toItDFormula B.toItDFormula
    | .ldiv A B => .ldiv A.toItDFormula B.toItDFormula
    | .rdiv B A => .rdiv B.toItDFormula A.toItDFormula
    | .inter A B => .inter A.toItDFormula B.toItDFormula := by cases F <;> rfl
/-- `Formula.toItDFormula` on a variable. -/
@[simp, grind =] lemma toItDFormula_var {α : Type u} (a : α) :
    (var a).toItDFormula = .var a := by rw [toItDFormula_def]
/-- `Formula.toItDFormula` on $\mathbf{0}$. -/
@[simp, grind =] lemma toItDFormula_zero {α : Type u} :
    (zero : Formula α).toItDFormula = .zero := by rw [toItDFormula_def]
/-- `Formula.toItDFormula` on $\mathbf{1}$. -/
@[simp, grind =] lemma toItDFormula_one {α : Type u} :
    (one : Formula α).toItDFormula = .one := by rw [toItDFormula_def]
/-- `Formula.toItDFormula` on $A \cdot B$. -/
@[simp, grind =] lemma toItDFormula_mul {α : Type u} (A B : Formula α) :
    (mul A B).toItDFormula = .mul A.toItDFormula B.toItDFormula := by rw [toItDFormula_def]
/-- `Formula.toItDFormula` on $A \backslash B$. -/
@[simp, grind =] lemma toItDFormula_ldiv {α : Type u} (A B : Formula α) :
    (ldiv A B).toItDFormula = .ldiv A.toItDFormula B.toItDFormula := by rw [toItDFormula_def]
/-- `Formula.toItDFormula` on $B / A$. -/
@[simp, grind =] lemma toItDFormula_rdiv {α : Type u} (B A : Formula α) :
    (rdiv B A).toItDFormula = .rdiv B.toItDFormula A.toItDFormula := by rw [toItDFormula_def]
/-- `Formula.toItDFormula` on $A \wedge B$. -/
@[simp, grind =] lemma toItDFormula_inter {α : Type u} (A B : Formula α) :
    (inter A B).toItDFormula = .inter A.toItDFormula B.toItDFormula := by rw [toItDFormula_def]

/-- `Formula.toItDFormula` is injective. -/
theorem toItDFormula_injective {α : Type u} :
    Function.Injective (toItDFormula : Formula α → ItDFormula α) := by
  intro A B h; induction A generalizing B with
  | var _ | zero | one => cases B <;> dsimp only [toItDFormula] at h <;> cases h; rfl
  | mul _ _ i₁ i₂ => cases B <;> dsimp only [toItDFormula] at h <;>
      first | cases h | (injection h with h₁ h₂; exact congrArg₂ mul (i₁ h₁) (i₂ h₂))
  | ldiv _ _ i₁ i₂ => cases B <;> dsimp only [toItDFormula] at h <;>
      first | cases h | (injection h with h₁ h₂; exact congrArg₂ ldiv (i₁ h₁) (i₂ h₂))
  | rdiv _ _ i₁ i₂ => cases B <;> dsimp only [toItDFormula] at h <;>
      first | cases h | (injection h with h₁ h₂; exact congrArg₂ rdiv (i₁ h₁) (i₂ h₂))
  | inter _ _ i₁ i₂ => cases B <;> dsimp only [toItDFormula] at h <;>
      first | cases h | (injection h with h₁ h₂; exact congrArg₂ inter (i₁ h₁) (i₂ h₂))

/-- Equality characterization for `Formula.toItDFormula`. -/
@[simp] lemma toItDFormula_inj {α : Type u} {A B : Formula α} :
    A.toItDFormula = B.toItDFormula ↔ A = B := toItDFormula_injective.eq_iff

end Formula

/-- Constant-free formulas with iterative divisions (language of
$\mathbf{L}^\Lambda\wedge\mathrm{ItD}$). -/
inductive ConstFreeItDFormula (α : Type u) : Type u where
  | var (a : α) : ConstFreeItDFormula α | mul (A B : ConstFreeItDFormula α) : ConstFreeItDFormula α
  | ldiv (A B : ConstFreeItDFormula α) : ConstFreeItDFormula α
  | rdiv (B A : ConstFreeItDFormula α) : ConstFreeItDFormula α
  | inter (A B : ConstFreeItDFormula α) : ConstFreeItDFormula α
  | iterLdiv (A B : ConstFreeItDFormula α) : ConstFreeItDFormula α
  | iterRdiv (B A : ConstFreeItDFormula α) : ConstFreeItDFormula α
  deriving DecidableEq

namespace ConstFreeItDFormula

/-- Canonical embedding of `ConstFreeItDFormula α` into `ItDFormula α`. -/
def toItDFormula {α : Type u} : ConstFreeItDFormula α → ItDFormula α
  | .var a => .var a | .mul A B => .mul A.toItDFormula B.toItDFormula
  | .ldiv A B => .ldiv A.toItDFormula B.toItDFormula
  | .rdiv B A => .rdiv B.toItDFormula A.toItDFormula
  | .inter A B => .inter A.toItDFormula B.toItDFormula
  | .iterLdiv A B => .iterLdiv A.toItDFormula B.toItDFormula
  | .iterRdiv B A => .iterRdiv B.toItDFormula A.toItDFormula

/-- Definitional specification of `ConstFreeItDFormula.toItDFormula`. -/
theorem toItDFormula_def {α : Type u} (F : ConstFreeItDFormula α) :
    F.toItDFormula = match F with
      | .var a => .var a | .mul A B => .mul A.toItDFormula B.toItDFormula
      | .ldiv A B => .ldiv A.toItDFormula B.toItDFormula
      | .rdiv B A => .rdiv B.toItDFormula A.toItDFormula
      | .inter A B => .inter A.toItDFormula B.toItDFormula
      | .iterLdiv A B => .iterLdiv A.toItDFormula B.toItDFormula
      | .iterRdiv B A => .iterRdiv B.toItDFormula A.toItDFormula := by cases F <;> rfl
/-- `ConstFreeItDFormula.toItDFormula` on a variable. -/
@[simp, grind =] lemma toItDFormula_var {α : Type u} (a : α) :
    (var a).toItDFormula = .var a := by rw [toItDFormula_def]
/-- `ConstFreeItDFormula.toItDFormula` on $A \cdot B$. -/
@[simp, grind =] lemma toItDFormula_mul {α : Type u} (A B : ConstFreeItDFormula α) :
    (mul A B).toItDFormula = .mul A.toItDFormula B.toItDFormula := by rw [toItDFormula_def]
/-- `ConstFreeItDFormula.toItDFormula` on $A \backslash B$. -/
@[simp, grind =] lemma toItDFormula_ldiv {α : Type u} (A B : ConstFreeItDFormula α) :
    (ldiv A B).toItDFormula = .ldiv A.toItDFormula B.toItDFormula := by rw [toItDFormula_def]
/-- `ConstFreeItDFormula.toItDFormula` on $B / A$. -/
@[simp, grind =] lemma toItDFormula_rdiv {α : Type u} (B A : ConstFreeItDFormula α) :
    (rdiv B A).toItDFormula = .rdiv B.toItDFormula A.toItDFormula := by rw [toItDFormula_def]
/-- `ConstFreeItDFormula.toItDFormula` on $A \wedge B$. -/
@[simp, grind =] lemma toItDFormula_inter {α : Type u} (A B : ConstFreeItDFormula α) :
    (inter A B).toItDFormula = .inter A.toItDFormula B.toItDFormula := by rw [toItDFormula_def]
/-- `ConstFreeItDFormula.toItDFormula` on $A^* \backslash B$. -/
@[simp, grind =] lemma toItDFormula_iterLdiv {α : Type u} (A B : ConstFreeItDFormula α) :
    (iterLdiv A B).toItDFormula = .iterLdiv A.toItDFormula B.toItDFormula := by
  rw [toItDFormula_def]
/-- `ConstFreeItDFormula.toItDFormula` on $B / A^*$. -/
@[simp, grind =] lemma toItDFormula_iterRdiv {α : Type u} (B A : ConstFreeItDFormula α) :
    (iterRdiv B A).toItDFormula = .iterRdiv B.toItDFormula A.toItDFormula := by
  rw [toItDFormula_def]

/-- `ConstFreeItDFormula.toItDFormula` is injective. -/
theorem toItDFormula_injective {α : Type u} :
    Function.Injective (toItDFormula : ConstFreeItDFormula α → ItDFormula α) := by
  intro A B h; induction A generalizing B with
  | var _ => cases B <;> dsimp only [toItDFormula] at h <;> cases h; rfl
  | mul _ _ i₁ i₂ => cases B <;> dsimp only [toItDFormula] at h <;>
      first | cases h | (injection h with h₁ h₂; exact congrArg₂ mul (i₁ h₁) (i₂ h₂))
  | ldiv _ _ i₁ i₂ => cases B <;> dsimp only [toItDFormula] at h <;>
      first | cases h | (injection h with h₁ h₂; exact congrArg₂ ldiv (i₁ h₁) (i₂ h₂))
  | rdiv _ _ i₁ i₂ => cases B <;> dsimp only [toItDFormula] at h <;>
      first | cases h | (injection h with h₁ h₂; exact congrArg₂ rdiv (i₁ h₁) (i₂ h₂))
  | inter _ _ i₁ i₂ => cases B <;> dsimp only [toItDFormula] at h <;>
      first | cases h | (injection h with h₁ h₂; exact congrArg₂ inter (i₁ h₁) (i₂ h₂))
  | iterLdiv _ _ i₁ i₂ => cases B <;> dsimp only [toItDFormula] at h <;>
      first | cases h | (injection h with h₁ h₂; exact congrArg₂ iterLdiv (i₁ h₁) (i₂ h₂))
  | iterRdiv _ _ i₁ i₂ => cases B <;> dsimp only [toItDFormula] at h <;>
      first | cases h | (injection h with h₁ h₂; exact congrArg₂ iterRdiv (i₁ h₁) (i₂ h₂))

/-- Equality characterization for `ConstFreeItDFormula.toItDFormula`. -/
@[simp] lemma toItDFormula_inj {α : Type u} {A B : ConstFreeItDFormula α} :
    A.toItDFormula = B.toItDFormula ↔ A = B := toItDFormula_injective.eq_iff

end ConstFreeItDFormula

/-! ### Infinitary Gentzen Calculi $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$
and $\mathbf{L}^\Lambda\wedge\mathrm{ItD}$ -/

/-- Infinitary Gentzen sequent derivability
$\mathcal{H} \vdash_{\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}} \Phi \to B$. -/
inductive LEwuzItDDeriv {α : Type u} (H : Set (Sequent (ItDFormula α))) :
    List (ItDFormula α) → ItDFormula α → Prop where
  | hyp {s} (hs : s ∈ H) : LEwuzItDDeriv H s.antecedent s.succedent
  | axId (A) : LEwuzItDDeriv H [A] A
  | cut {Γ Φ Δ A C} : LEwuzItDDeriv H Φ A → LEwuzItDDeriv H (Γ ++ A :: Δ) C →
      LEwuzItDDeriv H (Γ ++ Φ ++ Δ) C
  | ldivL {Γ Φ Δ A B C} : LEwuzItDDeriv H Φ A → LEwuzItDDeriv H (Γ ++ B :: Δ) C →
      LEwuzItDDeriv H (Γ ++ Φ ++ ItDFormula.ldiv A B :: Δ) C
  | ldivR {Φ A B} : LEwuzItDDeriv H (A :: Φ) B → LEwuzItDDeriv H Φ (ItDFormula.ldiv A B)
  | mulL {Γ Δ A B C} : LEwuzItDDeriv H (Γ ++ A :: B :: Δ) C →
      LEwuzItDDeriv H (Γ ++ ItDFormula.mul A B :: Δ) C
  | rdivL {Γ Φ Δ A B C} : LEwuzItDDeriv H Φ A → LEwuzItDDeriv H (Γ ++ B :: Δ) C →
      LEwuzItDDeriv H (Γ ++ ItDFormula.rdiv B A :: Φ ++ Δ) C
  | rdivR {Φ A B} : LEwuzItDDeriv H (Φ ++ [A]) B → LEwuzItDDeriv H Φ (ItDFormula.rdiv B A)
  | mulR {Φ Δ A B} : LEwuzItDDeriv H Φ A → LEwuzItDDeriv H Δ B →
      LEwuzItDDeriv H (Φ ++ Δ) (ItDFormula.mul A B)
  | interL1 {Γ Δ A B C} : LEwuzItDDeriv H (Γ ++ A :: Δ) C →
      LEwuzItDDeriv H (Γ ++ ItDFormula.inter A B :: Δ) C
  | interL2 {Γ Δ A B C} : LEwuzItDDeriv H (Γ ++ B :: Δ) C →
      LEwuzItDDeriv H (Γ ++ ItDFormula.inter A B :: Δ) C
  | interR {Φ A B} : LEwuzItDDeriv H Φ A → LEwuzItDDeriv H Φ B →
      LEwuzItDDeriv H Φ (ItDFormula.inter A B)
  | zeroL {Γ Δ C} : LEwuzItDDeriv H (Γ ++ ItDFormula.zero :: Δ) C
  | oneL {Γ Δ C} : LEwuzItDDeriv H (Γ ++ Δ) C → LEwuzItDDeriv H (Γ ++ ItDFormula.one :: Δ) C
  | oneR : LEwuzItDDeriv H [] ItDFormula.one
  | iterLdivL {Γ Δ A B C} (Φs : List (List (ItDFormula α))) :
      (∀ i : Fin Φs.length, LEwuzItDDeriv H Φs[i] A) → LEwuzItDDeriv H (Γ ++ B :: Δ) C →
      LEwuzItDDeriv H (Γ ++ Φs.flatten ++ ItDFormula.iterLdiv A B :: Δ) C
  | iterLdivR {Φ A B} : (∀ n : ℕ, LEwuzItDDeriv H (List.replicate n A ++ Φ) B) →
      LEwuzItDDeriv H Φ (ItDFormula.iterLdiv A B)
  | iterRdivL {Γ Δ A B C} (Φs : List (List (ItDFormula α))) :
      (∀ i : Fin Φs.length, LEwuzItDDeriv H Φs[i] A) → LEwuzItDDeriv H (Γ ++ B :: Δ) C →
      LEwuzItDDeriv H (Γ ++ ItDFormula.iterRdiv B A :: Φs.flatten ++ Δ) C
  | iterRdivR {Φ A B} : (∀ n : ℕ, LEwuzItDDeriv H (Φ ++ List.replicate n A) B) →
      LEwuzItDDeriv H Φ (ItDFormula.iterRdiv B A)

/-- Pure cut-free derivability in $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$. -/
inductive LEwuzItDCutFree {α : Type u} : List (ItDFormula α) → ItDFormula α → Prop where
  | axId (A) : LEwuzItDCutFree [A] A
  | ldivL {Γ Φ Δ A B C} : LEwuzItDCutFree Φ A → LEwuzItDCutFree (Γ ++ B :: Δ) C →
      LEwuzItDCutFree (Γ ++ Φ ++ ItDFormula.ldiv A B :: Δ) C
  | ldivR {Φ A B} : LEwuzItDCutFree (A :: Φ) B → LEwuzItDCutFree Φ (ItDFormula.ldiv A B)
  | mulL {Γ Δ A B C} : LEwuzItDCutFree (Γ ++ A :: B :: Δ) C →
      LEwuzItDCutFree (Γ ++ ItDFormula.mul A B :: Δ) C
  | rdivL {Γ Φ Δ A B C} : LEwuzItDCutFree Φ A → LEwuzItDCutFree (Γ ++ B :: Δ) C →
      LEwuzItDCutFree (Γ ++ ItDFormula.rdiv B A :: Φ ++ Δ) C
  | rdivR {Φ A B} : LEwuzItDCutFree (Φ ++ [A]) B → LEwuzItDCutFree Φ (ItDFormula.rdiv B A)
  | mulR {Φ Δ A B} : LEwuzItDCutFree Φ A → LEwuzItDCutFree Δ B →
      LEwuzItDCutFree (Φ ++ Δ) (ItDFormula.mul A B)
  | interL1 {Γ Δ A B C} : LEwuzItDCutFree (Γ ++ A :: Δ) C →
      LEwuzItDCutFree (Γ ++ ItDFormula.inter A B :: Δ) C
  | interL2 {Γ Δ A B C} : LEwuzItDCutFree (Γ ++ B :: Δ) C →
      LEwuzItDCutFree (Γ ++ ItDFormula.inter A B :: Δ) C
  | interR {Φ A B} : LEwuzItDCutFree Φ A → LEwuzItDCutFree Φ B →
      LEwuzItDCutFree Φ (ItDFormula.inter A B)
  | zeroL {Γ Δ C} : LEwuzItDCutFree (Γ ++ ItDFormula.zero :: Δ) C
  | oneL {Γ Δ C} : LEwuzItDCutFree (Γ ++ Δ) C → LEwuzItDCutFree (Γ ++ ItDFormula.one :: Δ) C
  | oneR : LEwuzItDCutFree [] ItDFormula.one
  | iterLdivL {Γ Δ A B C} (Φs : List (List (ItDFormula α))) :
      (∀ i : Fin Φs.length, LEwuzItDCutFree Φs[i] A) → LEwuzItDCutFree (Γ ++ B :: Δ) C →
      LEwuzItDCutFree (Γ ++ Φs.flatten ++ ItDFormula.iterLdiv A B :: Δ) C
  | iterLdivR {Φ A B} : (∀ n : ℕ, LEwuzItDCutFree (List.replicate n A ++ Φ) B) →
      LEwuzItDCutFree Φ (ItDFormula.iterLdiv A B)
  | iterRdivL {Γ Δ A B C} (Φs : List (List (ItDFormula α))) :
      (∀ i : Fin Φs.length, LEwuzItDCutFree Φs[i] A) → LEwuzItDCutFree (Γ ++ B :: Δ) C →
      LEwuzItDCutFree (Γ ++ ItDFormula.iterRdiv B A :: Φs.flatten ++ Δ) C
  | iterRdivR {Φ A B} : (∀ n : ℕ, LEwuzItDCutFree (Φ ++ List.replicate n A) B) →
      LEwuzItDCutFree Φ (ItDFormula.iterRdiv B A)

/-- Infinitary Gentzen sequent derivability in the constant-free fragment
$\mathbf{L}^\Lambda\wedge\mathrm{ItD}$. -/
inductive LEwItDDeriv {α : Type u} (H : Set (Sequent (ConstFreeItDFormula α))) :
    List (ConstFreeItDFormula α) → ConstFreeItDFormula α → Prop where
  | hyp {s} (hs : s ∈ H) : LEwItDDeriv H s.antecedent s.succedent
  | axId (A) : LEwItDDeriv H [A] A
  | cut {Γ Φ Δ A C} : LEwItDDeriv H Φ A → LEwItDDeriv H (Γ ++ A :: Δ) C →
      LEwItDDeriv H (Γ ++ Φ ++ Δ) C
  | ldivL {Γ Φ Δ A B C} : LEwItDDeriv H Φ A → LEwItDDeriv H (Γ ++ B :: Δ) C →
      LEwItDDeriv H (Γ ++ Φ ++ ConstFreeItDFormula.ldiv A B :: Δ) C
  | ldivR {Φ A B} : LEwItDDeriv H (A :: Φ) B → LEwItDDeriv H Φ (ConstFreeItDFormula.ldiv A B)
  | mulL {Γ Δ A B C} : LEwItDDeriv H (Γ ++ A :: B :: Δ) C →
      LEwItDDeriv H (Γ ++ ConstFreeItDFormula.mul A B :: Δ) C
  | rdivL {Γ Φ Δ A B C} : LEwItDDeriv H Φ A → LEwItDDeriv H (Γ ++ B :: Δ) C →
      LEwItDDeriv H (Γ ++ ConstFreeItDFormula.rdiv B A :: Φ ++ Δ) C
  | rdivR {Φ A B} : LEwItDDeriv H (Φ ++ [A]) B → LEwItDDeriv H Φ (ConstFreeItDFormula.rdiv B A)
  | mulR {Φ Δ A B} : LEwItDDeriv H Φ A → LEwItDDeriv H Δ B →
      LEwItDDeriv H (Φ ++ Δ) (ConstFreeItDFormula.mul A B)
  | interL1 {Γ Δ A B C} : LEwItDDeriv H (Γ ++ A :: Δ) C →
      LEwItDDeriv H (Γ ++ ConstFreeItDFormula.inter A B :: Δ) C
  | interL2 {Γ Δ A B C} : LEwItDDeriv H (Γ ++ B :: Δ) C →
      LEwItDDeriv H (Γ ++ ConstFreeItDFormula.inter A B :: Δ) C
  | interR {Φ A B} : LEwItDDeriv H Φ A → LEwItDDeriv H Φ B →
      LEwItDDeriv H Φ (ConstFreeItDFormula.inter A B)
  | iterLdivL {Γ Δ A B C} (Φs : List (List (ConstFreeItDFormula α))) :
      (∀ i : Fin Φs.length, LEwItDDeriv H Φs[i] A) → LEwItDDeriv H (Γ ++ B :: Δ) C →
      LEwItDDeriv H (Γ ++ Φs.flatten ++ ConstFreeItDFormula.iterLdiv A B :: Δ) C
  | iterLdivR {Φ A B} : (∀ n : ℕ, LEwItDDeriv H (List.replicate n A ++ Φ) B) →
      LEwItDDeriv H Φ (ConstFreeItDFormula.iterLdiv A B)
  | iterRdivL {Γ Δ A B C} (Φs : List (List (ConstFreeItDFormula α))) :
      (∀ i : Fin Φs.length, LEwItDDeriv H Φs[i] A) → LEwItDDeriv H (Γ ++ B :: Δ) C →
      LEwItDDeriv H (Γ ++ ConstFreeItDFormula.iterRdiv B A :: Φs.flatten ++ Δ) C
  | iterRdivR {Φ A B} : (∀ n : ℕ, LEwItDDeriv H (Φ ++ List.replicate n A) B) →
      LEwItDDeriv H Φ (ConstFreeItDFormula.iterRdiv B A)

/-! ### Embeddings and Derived Rules -/

/-- Pure cut-free derivations embed into `LEwuzItDDeriv H`. -/
theorem LEwuzItDCutFree.toLEwuzItDDeriv {α : Type u} {H : Set (Sequent (ItDFormula α))}
    {Φ : List (ItDFormula α)} {B : ItDFormula α} (hd : LEwuzItDCutFree Φ B) :
    LEwuzItDDeriv H Φ B := by
  induction hd with
  | axId A => exact .axId A | ldivL _ _ i₁ i₂ => exact .ldivL i₁ i₂
  | ldivR _ ih => exact .ldivR ih | mulL _ ih => exact .mulL ih
  | rdivL _ _ i₁ i₂ => exact .rdivL i₁ i₂ | rdivR _ ih => exact .rdivR ih
  | mulR _ _ i₁ i₂ => exact .mulR i₁ i₂ | interL1 _ ih => exact .interL1 ih
  | interL2 _ ih => exact .interL2 ih | interR _ _ i₁ i₂ => exact .interR i₁ i₂
  | zeroL => exact .zeroL | oneL _ ih => exact .oneL ih | oneR => exact .oneR
  | iterLdivL Φs _ _ i₁ i₂ => exact .iterLdivL Φs i₁ i₂ | iterLdivR _ ih => exact .iterLdivR ih
  | iterRdivL Φs _ _ i₁ i₂ => exact .iterRdivL Φs i₁ i₂ | iterRdivR _ ih => exact .iterRdivR ih

/-- Forward embedding from `LEwItDDeriv` into `LEwuzItDDeriv`. -/
theorem LEwItDDeriv.toLEwuzItDDeriv {α : Type u} {H : Set (Sequent (ConstFreeItDFormula α))}
    {Φ : List (ConstFreeItDFormula α)} {B : ConstFreeItDFormula α} (hd : LEwItDDeriv H Φ B) :
    LEwuzItDDeriv (Sequent.map ConstFreeItDFormula.toItDFormula '' H)
      (Φ.map ConstFreeItDFormula.toItDFormula) B.toItDFormula := by
  induction hd with
  | hyp hs => exact .hyp (Set.mem_image_of_mem _ hs)
  | axId A => exact .axId A.toItDFormula
  | iterLdivL Φs _ _ i₁ i₂ =>
    let Φs' := Φs.map (List.map ConstFreeItDFormula.toItDFormula)
    simp only [List.map_append, List.map_cons, ConstFreeItDFormula.toItDFormula_iterLdiv] at i₂ ⊢
    rw [show Φs.flatten.map ConstFreeItDFormula.toItDFormula = Φs'.flatten by
      simp [Φs', List.map_flatten]]
    exact .iterLdivL Φs' (fun i => by simpa [Φs'] using i₁ ⟨i.val, by simpa [Φs'] using i.isLt⟩)
      i₂
  | iterLdivR _ ih =>
    simpa using LEwuzItDDeriv.iterLdivR fun n => by
      simpa [List.map_append, List.map_replicate] using ih n
  | iterRdivL Φs _ _ i₁ i₂ =>
    let Φs' := Φs.map (List.map ConstFreeItDFormula.toItDFormula)
    simp only [List.map_append, List.map_cons, ConstFreeItDFormula.toItDFormula_iterRdiv] at i₂ ⊢
    rw [show Φs.flatten.map ConstFreeItDFormula.toItDFormula = Φs'.flatten by
      simp [Φs', List.map_flatten]]
    exact .iterRdivL Φs' (fun i => by simpa [Φs'] using i₁ ⟨i.val, by simpa [Φs'] using i.isLt⟩)
      i₂
  | iterRdivR _ ih =>
    simpa using LEwuzItDDeriv.iterRdivR fun n => by
      simpa [List.map_append, List.map_replicate] using ih n
  | _ =>
    simp only [List.map_append, List.map_cons, ConstFreeItDFormula.toItDFormula_mul,
      ConstFreeItDFormula.toItDFormula_ldiv, ConstFreeItDFormula.toItDFormula_rdiv,
      ConstFreeItDFormula.toItDFormula_inter] at *
    first | exact .cut ‹_› ‹_› | exact .ldivL ‹_› ‹_› | exact .ldivR ‹_› | exact .mulL ‹_› |
      exact .rdivL ‹_› ‹_› | exact .rdivR ‹_› | exact .mulR ‹_› ‹_› | exact .interL1 ‹_› |
      exact .interL2 ‹_› | exact .interR ‹_› ‹_›

namespace LEwuzItDDeriv

/-- Head cut rule $\Phi \to A$, $A :: \Delta \to C \vdash \Phi ++ \Delta \to C$. -/
theorem cutHead {α : Type u} {H : Set (Sequent (ItDFormula α))} {Φ Δ : List (ItDFormula α)}
    {A C : ItDFormula α} (h₁ : LEwuzItDDeriv H Φ A) (h₂ : LEwuzItDDeriv H (A :: Δ) C) :
    LEwuzItDDeriv H (Φ ++ Δ) C := .cut (Γ := []) h₁ h₂
/-- Evaluation sequent $A, A \backslash B \to B$. -/
theorem ldiv_eval_seq {α : Type u} {H : Set (Sequent (ItDFormula α))} (A B : ItDFormula α) :
    LEwuzItDDeriv H [A, .ldiv A B] B := .ldivL (Γ := []) (Φ := [A]) (Δ := []) (.axId A) (.axId B)
/-- Evaluation sequent $B / A, A \to B$. -/
theorem rdiv_eval_seq {α : Type u} {H : Set (Sequent (ItDFormula α))} (B A : ItDFormula α) :
    LEwuzItDDeriv H [.rdiv B A, A] B := .rdivL (Γ := []) (Φ := [A]) (Δ := []) (.axId A) (.axId B)
/-- Currying equivalence $\Phi \to B$ iff $\Lambda \to \mathrm{curryLeft}(\Phi, B)$. -/
theorem curryLeft_iff {α : Type u} {H : Set (Sequent (ItDFormula α))}
    (Φ : List (ItDFormula α)) (B : ItDFormula α) :
    LEwuzItDDeriv H Φ B ↔ LEwuzItDDeriv H [] (ItDFormula.curryLeft Φ B) := by
  induction Φ generalizing B with
  | nil => rfl
  | cons A Φ ih =>
    rw [ItDFormula.curryLeft_cons, ← ih]
    exact ⟨.ldivR, fun h => by
      simpa using cut (Γ := [A]) (Φ := Φ) (Δ := []) h (ldiv_eval_seq A B)⟩
/-- Left unit elimination $\mathbf{1} \cdot A \to A$. -/
theorem one_mul_to {α : Type u} {H : Set (Sequent (ItDFormula α))} (A : ItDFormula α) :
    LEwuzItDDeriv H [.mul .one A] A := .mulL (Γ := []) (Δ := []) (.oneL (Γ := []) (.axId A))
/-- Left unit introduction $A \to \mathbf{1} \cdot A$. -/
theorem to_one_mul {α : Type u} {H : Set (Sequent (ItDFormula α))} (A : ItDFormula α) :
    LEwuzItDDeriv H [A] (.mul .one A) := .mulR (Φ := []) (Δ := [A]) .oneR (.axId A)
/-- Right unit elimination $A \cdot \mathbf{1} \to A$. -/
theorem mul_one_to {α : Type u} {H : Set (Sequent (ItDFormula α))} (A : ItDFormula α) :
    LEwuzItDDeriv H [.mul A .one] A :=
  .mulL (Γ := []) (Δ := []) (.oneL (Γ := [A]) (Δ := []) (.axId A))
/-- Right unit introduction $A \to A \cdot \mathbf{1}$. -/
theorem to_mul_one {α : Type u} {H : Set (Sequent (ItDFormula α))} (A : ItDFormula α) :
    LEwuzItDDeriv H [A] (.mul A .one) := .mulR (Φ := [A]) (Δ := []) (.axId A) .oneR
/-- Right associativity $(A \cdot B) \cdot C \to A \cdot (B \cdot C)$. -/
theorem mul_assoc_to {α : Type u} {H : Set (Sequent (ItDFormula α))} (A B C : ItDFormula α) :
    LEwuzItDDeriv H [.mul (.mul A B) C] (.mul A (.mul B C)) :=
  .mulL (Γ := []) (Δ := []) (.mulL (Γ := []) (Δ := [C])
    (.mulR (Φ := [A]) (Δ := [B, C]) (.axId A) (.mulR (Φ := [B]) (Δ := [C]) (.axId B) (.axId C))))
/-- Left associativity $A \cdot (B \cdot C) \to (A \cdot B) \cdot C$. -/
theorem mul_assoc_from {α : Type u} {H : Set (Sequent (ItDFormula α))} (A B C : ItDFormula α) :
    LEwuzItDDeriv H [.mul A (.mul B C)] (.mul (.mul A B) C) :=
  .mulL (Γ := []) (Δ := []) (.mulL (Γ := [A]) (Δ := [])
    (.mulR (Φ := [A, B]) (Δ := [C]) (.mulR (Φ := [A]) (Δ := [B]) (.axId A) (.axId B)) (.axId C)))
/-- Monotonicity of $\cdot$ under single-formula provability. -/
theorem mul_mono {α : Type u} {H : Set (Sequent (ItDFormula α))} {A A' B B' : ItDFormula α}
    (hA : LEwuzItDDeriv H [A] A') (hB : LEwuzItDDeriv H [B] B') :
    LEwuzItDDeriv H [.mul A B] (.mul A' B') :=
  .mulL (Γ := []) (Δ := []) (.mulR (Φ := [A]) (Δ := [B]) hA hB)
/-- Left projection $A \wedge B \to A$. -/
theorem inter_elim_left {α : Type u} {H : Set (Sequent (ItDFormula α))} (A B : ItDFormula α) :
    LEwuzItDDeriv H [.inter A B] A := .interL1 (Γ := []) (Δ := []) (.axId A)
/-- Right projection $A \wedge B \to B$. -/
theorem inter_elim_right {α : Type u} {H : Set (Sequent (ItDFormula α))} (A B : ItDFormula α) :
    LEwuzItDDeriv H [.inter A B] B := .interL2 (Γ := []) (Δ := []) (.axId B)
/-- Ex falso $\mathbf{0} \to A$. -/
theorem zero_to {α : Type u} {H : Set (Sequent (ItDFormula α))} (A : ItDFormula α) :
    LEwuzItDDeriv H [.zero] A := .zeroL (Γ := []) (Δ := [])
/-- Derives $n$ copies of `A` to $A^n$. -/
theorem replicate_to_iterMul {α : Type u} {H : Set (Sequent (ItDFormula α))} (A : ItDFormula α)
    (n : ℕ) : LEwuzItDDeriv H (List.replicate n A) (A.iterMul n) := by
  induction n with | zero => exact .oneR | succ n ih => exact .mulR (.axId A) ih
/-- Equivalence in antecedents between `List.replicate n A` and $A^n$ (`A.iterMul n`). -/
theorem iterMul_antecedent_iff {α : Type u} {H : Set (Sequent (ItDFormula α))}
    (Γ Δ : List (ItDFormula α)) (A C : ItDFormula α) (n : ℕ) :
    LEwuzItDDeriv H (Γ ++ List.replicate n A ++ Δ) C ↔
      LEwuzItDDeriv H (Γ ++ A.iterMul n :: Δ) C := by
  constructor
  · intro h; induction n generalizing Γ with
    | zero => exact .oneL (by simpa using h)
    | succ n ih =>
      have h' : LEwuzItDDeriv H ((Γ ++ [A]) ++ List.replicate n A ++ Δ) C := by
        simpa [List.replicate_succ, List.append_assoc] using h
      exact .mulL (by simpa [List.append_assoc] using ih (Γ ++ [A]) h')
  · intro h; exact .cut (replicate_to_iterMul A n) h
/-- Reassociation $A^{n+1} \to A^n \cdot A$. -/
theorem iterMul_succ_to_mul_iterMul {α : Type u} {H : Set (Sequent (ItDFormula α))}
    (A : ItDFormula α) (n : ℕ) :
    LEwuzItDDeriv H [A.iterMul (n + 1)] (.mul (A.iterMul n) A) := by
  have hrep : LEwuzItDDeriv H (List.replicate (n + 1) A) (.mul (A.iterMul n) A) := by
    rw [List.replicate_succ']; exact .mulR (replicate_to_iterMul A n) (.axId A)
  exact (iterMul_antecedent_iff [] [] A (.mul (A.iterMul n) A) (n + 1)).mp (by simpa using hrep)

end LEwuzItDDeriv

/-! ### Private List-Splitting and Multi-Cut Helpers -/

private theorem append_cons_eq_append_cons {α : Type*}
    {Γ₁ Δ₁ Γ₂ Δ₂ : List α} {a b : α} (h : Γ₁ ++ a :: Δ₁ = Γ₂ ++ b :: Δ₂) :
    (∃ M, Γ₂ = Γ₁ ++ a :: M ∧ Δ₁ = M ++ b :: Δ₂) ∨
    (Γ₁ = Γ₂ ∧ a = b ∧ Δ₁ = Δ₂) ∨
    (∃ M, Γ₁ = Γ₂ ++ b :: M ∧ Δ₂ = M ++ a :: Δ₁) := by
  rcases List.append_eq_append_iff.mp h with ⟨M, rfl, hΔ⟩ | ⟨M, rfl, hΔ⟩
  · cases M with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hΔ; exact Or.inr (Or.inl ⟨by simp, hΔ⟩)
    | cons _ _ =>
      simp only [List.cons_append, List.cons.injEq] at hΔ; exact Or.inl ⟨_, by simp [hΔ.1], hΔ.2⟩
  · cases M with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hΔ
      exact Or.inr (Or.inl ⟨by simp, hΔ.1.symm, hΔ.2.symm⟩)
    | cons _ _ =>
      simp only [List.cons_append, List.cons.injEq] at hΔ
      exact Or.inr (Or.inr ⟨_, by simp [hΔ.1], hΔ.2⟩)

private theorem append_eq_append_cons {α : Type*} {Φ Δ Γ Δ' : List α} {a : α}
    (h : Φ ++ Δ = Γ ++ a :: Δ') :
    (∃ M, Γ = Φ ++ M ∧ Δ = M ++ a :: Δ') ∨ (∃ M, Φ = Γ ++ a :: M ∧ Δ' = M ++ Δ) := by
  rcases List.append_eq_append_iff.mp h with ⟨M, rfl, hΔ⟩ | ⟨M, rfl, hΔ⟩
  · exact Or.inl ⟨M, rfl, hΔ⟩
  · cases M with
    | nil => exact Or.inl ⟨[], by simp, by simpa using hΔ.symm⟩
    | cons _ _ =>
      simp only [List.cons_append, List.cons.injEq] at hΔ; exact Or.inr ⟨_, by simp [hΔ.1], hΔ.2⟩

private theorem exists_flatten_split {β : Type*} {Φs : List (List β)} {L₀ R₀ : List β} {a : β}
    (h : Φs.flatten = L₀ ++ a :: R₀) :
    ∃ (Φs₁ : List (List β)) (P : List β) (Φs₂ : List (List β)) (L R : List β),
      Φs = Φs₁ ++ P :: Φs₂ ∧ P = L ++ a :: R ∧ L₀ = Φs₁.flatten ++ L ∧ R₀ = R ++ Φs₂.flatten := by
  induction Φs generalizing L₀ with
  | nil => simp at h
  | cons P₀ Φs' ih =>
    rw [List.flatten_cons] at h
    rcases append_eq_append_cons h with ⟨M, rfl, hRest⟩ | ⟨M, hP₀, hRest⟩
    · obtain ⟨Φs₁, P, Φs₂, L, R, rfl, hP, rfl, rfl⟩ := ih hRest
      exact ⟨P₀ :: Φs₁, P, Φs₂, L, R, rfl, hP, by simp [List.append_assoc], rfl⟩
    · exact ⟨[], P₀, Φs', L₀, M, rfl, hP₀, rfl, hRest⟩

private lemma forall_fin_iff_forall_mem {β : Type*} {Q : List β → Prop} (L : List (List β)) :
    (∀ i : Fin L.length, Q L[i]) ↔ ∀ x ∈ L, Q x :=
  ⟨fun h _ hx => let ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx; he ▸ h ⟨i, hi⟩,
   fun h i => h L[i] (List.getElem_mem i.isLt)⟩

private theorem exists_append_cons_of_map_eq {α β : Type*} (f : α → β)
    {Φ : List α} {Γ Δ : List β} {a : β} (h : Γ ++ a :: Δ = Φ.map f) :
    ∃ Φ₁ : List α, ∃ x : α, ∃ Φ₂ : List α,
      Φ = Φ₁ ++ x :: Φ₂ ∧ Γ = Φ₁.map f ∧ a = f x ∧ Δ = Φ₂.map f := by
  obtain ⟨Φ₁, Ψ, rfl, hΓ, hΨ⟩ := List.map_eq_append_iff.mp h.symm
  cases Ψ with | nil => simp at hΨ | cons x Φ₂ =>
    simp only [List.map_cons, List.cons.injEq] at hΨ
    exact ⟨Φ₁, x, Φ₂, rfl, hΓ.symm, hΨ.1.symm, hΨ.2.symm⟩

private theorem exists_flatten_map_eq {α β : Type*} (f : α → β)
    {Φs : List (List β)} {Φ : List α} (h : Φs.flatten = Φ.map f) :
    ∃ Φs' : List (List α), Φs'.flatten = Φ ∧ Φs = Φs'.map (List.map f) := by
  induction Φs generalizing Φ with
  | nil => cases Φ <;> simp_all
  | cons P₀ Φs' ih =>
    rw [List.flatten_cons] at h
    obtain ⟨Φ₁, Φ₂, rfl, hP₀, hRest⟩ := List.map_eq_append_iff.mp h.symm
    obtain ⟨Φs'', hflat, hmap⟩ := ih hRest.symm
    exact ⟨Φ₁ :: Φs'', by simp [hflat], by simp [hP₀, hmap]⟩

private lemma multi_cut_iter {α : Type u} {X Y : ItDFormula α}
    (ihX : ∀ {Γ Φ Δ : List (ItDFormula α)} {C : ItDFormula α},
      LEwuzItDCutFree Φ X → LEwuzItDCutFree (Γ ++ X :: Δ) C → LEwuzItDCutFree (Γ ++ Φ ++ Δ) C)
    (Φs : List (List (ItDFormula α))) (hΦs : ∀ Q ∈ Φs, LEwuzItDCutFree Q X) :
    ∀ {Ψ₁ Ψ₂ : List (ItDFormula α)},
      LEwuzItDCutFree (Ψ₁ ++ List.replicate Φs.length X ++ Ψ₂) Y →
      LEwuzItDCutFree (Ψ₁ ++ Φs.flatten ++ Ψ₂) Y := by
  induction Φs with
  | nil => intro Ψ₁ Ψ₂ hBase; simpa using hBase
  | cons P Φs' ih =>
    intro Ψ₁ Ψ₂ hBase
    have hBase' : LEwuzItDCutFree (Ψ₁ ++ X :: (List.replicate Φs'.length X ++ Ψ₂)) Y := by
      simpa [List.length_cons, List.replicate_succ, List.append_assoc] using hBase
    have hStep : LEwuzItDCutFree ((Ψ₁ ++ P) ++ List.replicate Φs'.length X ++ Ψ₂) Y := by
      simpa [List.append_assoc] using ihX (hΦs P List.mem_cons_self) hBase'
    simpa [List.flatten_cons, List.append_assoc] using
      ih (fun Q hQ => hΦs Q (List.mem_cons_of_mem P hQ)) hStep

private lemma cut_iter_premises {α : Type u} {A X : ItDFormula α} {Φ M' M : List (ItDFormula α)}
    (Φs : List (List (ItDFormula α))) (h₁ : ∀ i : Fin Φs.length, LEwuzItDCutFree Φs[i] X)
    (ih₁ : ∀ (i : Fin Φs.length) {Γ Δ : List (ItDFormula α)},
      Φs[i] = Γ ++ A :: Δ → LEwuzItDCutFree (Γ ++ Φ ++ Δ) X)
    (hSplit : Φs.flatten = M' ++ A :: M) :
    ∃ Φs' : List (List (ItDFormula α)),
      Φs'.flatten = M' ++ Φ ++ M ∧ ∀ i : Fin Φs'.length, LEwuzItDCutFree Φs'[i] X := by
  obtain ⟨Φs₁, P, Φs₂, L, R, hEq, hP, hM', hM⟩ := exists_flatten_split hSplit
  refine ⟨Φs₁ ++ (L ++ Φ ++ R) :: Φs₂, by simp [hM', hM, List.append_assoc], ?_⟩
  refine (forall_fin_iff_forall_mem (Q := fun Q => LEwuzItDCutFree Q X) _).mpr fun Q hQ => ?_
  simp only [List.mem_append, List.mem_cons] at hQ
  rcases hQ with hQ | rfl | hQ
  · exact (forall_fin_iff_forall_mem (Q := fun Q => LEwuzItDCutFree Q X) Φs).mp h₁ Q
      (hEq ▸ by simp [hQ])
  · exact ih₁ ⟨Φs₁.length, by rw [hEq]; simp⟩ (by rw [← hP]; simp [hEq])
  · exact (forall_fin_iff_forall_mem (Q := fun Q => LEwuzItDCutFree Q X) Φs).mp h₁ Q
      (hEq ▸ by simp [hQ])

/-! ### Cut Admissibility and Cut Elimination -/

private inductive RightCase {α : Type u} (Φ : List (ItDFormula α)) : ItDFormula α → Prop where
  | one : Φ = [] → RightCase Φ .one
  | mul {X Y} (Φ₁ Φ₂) : Φ = Φ₁ ++ Φ₂ → LEwuzItDCutFree Φ₁ X → LEwuzItDCutFree Φ₂ Y →
      RightCase Φ (.mul X Y)
  | ldiv {X Y} : LEwuzItDCutFree (X :: Φ) Y → RightCase Φ (.ldiv X Y)
  | rdiv {Y X} : LEwuzItDCutFree (Φ ++ [X]) Y → RightCase Φ (.rdiv Y X)
  | inter {X Y} : LEwuzItDCutFree Φ X → LEwuzItDCutFree Φ Y → RightCase Φ (.inter X Y)
  | iterLdiv {X Y} : (∀ n : ℕ, LEwuzItDCutFree (List.replicate n X ++ Φ) Y) →
      RightCase Φ (.iterLdiv X Y)
  | iterRdiv {Y X} : (∀ n : ℕ, LEwuzItDCutFree (Φ ++ List.replicate n X) Y) →
      RightCase Φ (.iterRdiv Y X)

private lemma cut_left_nonprinc {α : Type u} {Φ ins₁ : List (ItDFormula α)}
    {x A C : ItDFormula α} {Γ₂ Δ₂ Γ Δ : List (ItDFormula α)}
    (ih : ∀ {Γ' Δ' : List (ItDFormula α)},
      Γ₂ ++ ins₁ ++ Δ₂ = Γ' ++ A :: Δ' → LEwuzItDCutFree (Γ' ++ Φ ++ Δ') C)
    (hrule : ∀ {Γ' Δ' : List (ItDFormula α)},
      LEwuzItDCutFree (Γ' ++ ins₁ ++ Δ') C → LEwuzItDCutFree (Γ' ++ x :: Δ') C)
    (hPrinc : x = A → LEwuzItDCutFree (Γ₂ ++ Φ ++ Δ₂) C)
    (hΨ : Γ₂ ++ x :: Δ₂ = Γ ++ A :: Δ) : LEwuzItDCutFree (Γ ++ Φ ++ Δ) C := by
  rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨rfl, hEq, rfl⟩ | ⟨M, rfl, rfl⟩
  · have h' := ih (Γ' := Γ₂ ++ ins₁ ++ M) (Δ' := Δ) (by simp [List.append_assoc])
    simpa [List.append_assoc] using hrule (Γ' := Γ₂) (Δ' := M ++ Φ ++ Δ)
      (by simpa [List.append_assoc] using h')
  · exact hPrinc hEq
  · have h' := ih (Γ' := Γ) (Δ' := M ++ ins₁ ++ Δ₂) (by simp [List.append_assoc])
    simpa [List.append_assoc] using hrule (Γ' := Γ ++ Φ ++ M) (Δ' := Δ₂)
      (by simpa [List.append_assoc] using h')

open LEwuzItDCutFree in
private lemma cut_right {α : Type u} {A : ItDFormula α}
    (ihSize : ∀ {A' : ItDFormula α}, A'.size < A.size →
      ∀ {Γ Φ Δ : List (ItDFormula α)} {C : ItDFormula α},
        LEwuzItDCutFree Φ A' → LEwuzItDCutFree (Γ ++ A' :: Δ) C → LEwuzItDCutFree (Γ ++ Φ ++ Δ) C)
    {Φ : List (ItDFormula α)} (d₁ : LEwuzItDCutFree Φ A) (hRight : RightCase Φ A)
    {Ψ : List (ItDFormula α)} {C : ItDFormula α} (d₂ : LEwuzItDCutFree Ψ C) :
    ∀ {Γ Δ : List (ItDFormula α)}, Ψ = Γ ++ A :: Δ → LEwuzItDCutFree (Γ ++ Φ ++ Δ) C := by
  induction d₂ with
  | axId _ => intro Γ Δ hΨ; cases Γ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hΨ; rcases hΨ with ⟨rfl, rfl⟩
      simpa using d₁
    | cons _ _ => simp at hΨ
  | @ldivL Γ₂ Φ₂ Δ₂ X Y C d₂a d₂b iha ihb =>
    intro Γ Δ hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨hΓ, hEq, rfl⟩ | ⟨M, hLeft, rfl⟩
    · have h' := ihb (Γ := Γ₂ ++ Y :: M) (Δ := Δ) (by simp [List.append_assoc])
      simpa [List.append_assoc] using ldivL d₂a (by simpa [List.append_assoc] using h')
    · subst hEq; rcases hRight with _ | _ | ⟨d₁'⟩
      have hMid : LEwuzItDCutFree (Φ₂ ++ Φ) Y := by
        simpa using ihSize (by simp; omega) d₂a (Γ := []) (Δ := Φ) (by simpa using d₁')
      simpa [← hΓ, List.append_assoc] using ihSize (by simp; omega) hMid d₂b
    · rcases append_eq_append_cons hLeft with ⟨M', rfl, rfl⟩ | ⟨M', rfl, rfl⟩
      · simpa [List.append_assoc] using
          ldivL (Γ := Γ₂) (Δ := Δ₂) (iha (Γ := M') (Δ := M) rfl) d₂b
      · have h' := ihb (Γ := Γ) (Δ := M' ++ Y :: Δ₂) (by simp [List.append_assoc])
        simpa [List.append_assoc] using
          ldivL (Γ := Γ ++ Φ ++ M') (Δ := Δ₂) d₂a (by simpa [List.append_assoc] using h')
  | ldivR _ ih => intro Γ Δ hΨ; exact .ldivR (ih (Γ := _ :: Γ) (Δ := Δ) (by simp [hΨ]))
  | @mulL Γ₂ Δ₂ X Y C d₂' ih =>
    intro Γ Δ hΨ
    refine cut_left_nonprinc (ins₁ := [X, Y])
      (fun h => ih (by simpa [List.append_assoc] using h))
      (fun h => mulL (by simpa [List.append_assoc] using h)) (fun hEq => ?_) hΨ
    subst hEq; rcases hRight with _ | ⟨_, Φ₂, rfl, d₁a, d₁b⟩
    have h1 := ihSize (by simp; omega) d₁b (Γ := Γ₂ ++ [X]) (Δ := Δ₂)
      (by simpa [List.append_assoc] using d₂')
    simpa [List.append_assoc] using ihSize (by simp; omega) d₁a (Γ := Γ₂) (Δ := Φ₂ ++ Δ₂)
      (by simpa [List.append_assoc] using h1)
  | @rdivL Γ₂ Φ₂ Δ₂ X Y C d₂a d₂b iha ihb =>
    intro Γ Δ hΨ; rw [List.append_assoc] at hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, hRightEq⟩ | ⟨rfl, hEq, rfl⟩ | ⟨M, rfl, rfl⟩
    · rcases append_eq_append_cons hRightEq with ⟨M', rfl, rfl⟩ | ⟨M', rfl, rfl⟩
      · have h' := ihb (Γ := Γ₂ ++ Y :: M') (Δ := Δ) (by simp [List.append_assoc])
        simpa [List.append_assoc] using
          rdivL (Γ := Γ₂) (Δ := M' ++ Φ ++ Δ) d₂a (by simpa [List.append_assoc] using h')
      · simpa [List.append_assoc] using
          rdivL (Γ := Γ₂) (Δ := Δ₂) (iha (Γ := M) (Δ := M') rfl) d₂b
    · subst hEq; rcases hRight with _ | _ | _ | ⟨d₁'⟩
      have hMid : LEwuzItDCutFree (Φ ++ Φ₂) Y := by
        simpa [List.append_assoc] using ihSize (by simp; omega) d₂a (Γ := Φ) (Δ := [])
          (by simpa using d₁')
      simpa [List.append_assoc] using ihSize (by simp; omega) hMid d₂b
    · have h' := ihb (Γ := Γ) (Δ := M ++ Y :: Δ₂) (by simp [List.append_assoc])
      simpa [List.append_assoc] using
        rdivL (Γ := Γ ++ Φ ++ M) (Δ := Δ₂) d₂a (by simpa [List.append_assoc] using h')
  | @rdivR _ X _ _ ih =>
    intro Γ Δ hΨ; have h' := ih (Γ := Γ) (Δ := Δ ++ [X]) (by simp [hΨ, List.append_assoc])
    exact .rdivR (by simpa [List.append_assoc] using h')
  | @mulR Φ₂ Δ₂ X Y d₂a d₂b iha ihb =>
    intro Γ Δ hΨ; rcases append_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨M, rfl, rfl⟩
    · simpa [List.append_assoc] using mulR d₂a (ihb (Γ := M) (Δ := Δ) rfl)
    · simpa [List.append_assoc] using mulR (iha (Γ := Γ) (Δ := M) rfl) d₂b
  | @interL1 Γ₂ Δ₂ X Y C d₂' ih =>
    intro Γ Δ hΨ
    refine cut_left_nonprinc (ins₁ := [X])
      (fun h => ih (by simpa [List.append_assoc] using h))
      (fun h => interL1 (by simpa [List.append_assoc] using h)) (fun hEq => ?_) hΨ
    subst hEq; rcases hRight with _ | _ | _ | _ | ⟨d₁a, _⟩
    exact ihSize (by simp; omega) d₁a d₂'
  | @interL2 Γ₂ Δ₂ X Y C d₂' ih =>
    intro Γ Δ hΨ
    refine cut_left_nonprinc (ins₁ := [Y])
      (fun h => ih (by simpa [List.append_assoc] using h))
      (fun h => interL2 (by simpa [List.append_assoc] using h)) (fun hEq => ?_) hΨ
    subst hEq; rcases hRight with _ | _ | _ | _ | ⟨_, d₁b⟩
    exact ihSize (by simp; omega) d₁b d₂'
  | interR _ _ iha ihb => intro Γ Δ hΨ; exact .interR (iha hΨ) (ihb hΨ)
  | @zeroL Γ₂ Δ₂ C =>
    intro Γ Δ hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨_, hEq, _⟩ | ⟨M, rfl, rfl⟩
    · simpa [List.append_assoc] using zeroL (Γ := Γ₂) (Δ := M ++ Φ ++ Δ) (C := C)
    · subst hEq; cases hRight
    · simpa [List.append_assoc] using zeroL (Γ := Γ ++ Φ ++ M) (Δ := Δ₂) (C := C)
  | @oneL Γ₂ Δ₂ C d₂' ih =>
    intro Γ Δ hΨ
    refine cut_left_nonprinc (ins₁ := [])
      (fun h => ih (by simpa using h)) (fun h => oneL (by simpa using h)) (fun hEq => ?_) hΨ
    subst hEq; rcases hRight with ⟨hΦ⟩; subst hΦ; simpa using d₂'
  | oneR => intro Γ Δ hΨ; cases Γ <;> cases hΨ
  | @iterLdivL Γ₂ Δ₂ X Y C Φs h₁ h₂ ih₁ ih₂ =>
    intro Γ Δ hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨hΓ, hEq, rfl⟩ | ⟨M, hLeft, rfl⟩
    · have h' := ih₂ (Γ := Γ₂ ++ Y :: M) (Δ := Δ) (by simp [List.append_assoc])
      simpa [List.append_assoc] using iterLdivL Φs h₁ (by simpa [List.append_assoc] using h')
    · subst hEq; rcases hRight with _ | _ | _ | _ | _ | ⟨d₁'⟩
      have hMid : LEwuzItDCutFree (Φs.flatten ++ Φ) Y := by
        simpa using multi_cut_iter (ihSize (by simp; omega)) Φs
          ((forall_fin_iff_forall_mem (Q := fun Q => LEwuzItDCutFree Q X) Φs).mp h₁)
          (Ψ₁ := []) (Ψ₂ := Φ) (by simpa using d₁' Φs.length)
      simpa [← hΓ, List.append_assoc] using ihSize (by simp; omega) hMid h₂
    · rcases append_eq_append_cons hLeft with ⟨M', rfl, hSplit⟩ | ⟨M', rfl, rfl⟩
      · obtain ⟨Φs', hFlat, hAll'⟩ := cut_iter_premises Φs h₁ ih₁ hSplit
        have hEqAnt : Γ₂ ++ Φs'.flatten ++ ItDFormula.iterLdiv X Y :: Δ₂ =
            (Γ₂ ++ M') ++ Φ ++ (M ++ ItDFormula.iterLdiv X Y :: Δ₂) := by
          rw [hFlat]; simp [List.append_assoc]
        exact hEqAnt ▸ iterLdivL Φs' hAll' h₂
      · have h' := ih₂ (Γ := Γ) (Δ := M' ++ Y :: Δ₂) (by simp [List.append_assoc])
        simpa [List.append_assoc] using
          iterLdivL (Γ := Γ ++ Φ ++ M') (Δ := Δ₂) Φs h₁ (by simpa [List.append_assoc] using h')
  | @iterLdivR _ X _ _ ih =>
    intro Γ Δ hΨ; exact .iterLdivR fun n => by
      simpa [List.append_assoc] using
        ih n (Γ := List.replicate n X ++ Γ) (Δ := Δ) (by simp [hΨ, List.append_assoc])
  | @iterRdivL Γ₂ Δ₂ X Y C Φs h₁ h₂ ih₁ ih₂ =>
    intro Γ Δ hΨ; rw [List.append_assoc] at hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, hRightEq⟩ | ⟨rfl, hEq, rfl⟩ | ⟨M, rfl, rfl⟩
    · rcases append_eq_append_cons hRightEq with ⟨M', rfl, rfl⟩ | ⟨M', hSplit, rfl⟩
      · have h' := ih₂ (Γ := Γ₂ ++ Y :: M') (Δ := Δ) (by simp [List.append_assoc])
        simpa [List.append_assoc] using
          iterRdivL (Γ := Γ₂) (Δ := M' ++ Φ ++ Δ) Φs h₁ (by simpa [List.append_assoc] using h')
      · obtain ⟨Φs', hFlat, hAll'⟩ := cut_iter_premises Φs h₁ ih₁ hSplit
        have hEqAnt : Γ₂ ++ ItDFormula.iterRdiv Y X :: Φs'.flatten ++ Δ₂ =
            (Γ₂ ++ ItDFormula.iterRdiv Y X :: M) ++ Φ ++ (M' ++ Δ₂) := by
          rw [List.append_assoc, hFlat]; simp [List.append_assoc]
        exact hEqAnt ▸ iterRdivL Φs' hAll' h₂
    · subst hEq; rcases hRight with _ | _ | _ | _ | _ | _ | ⟨d₁'⟩
      have hMid : LEwuzItDCutFree (Φ ++ Φs.flatten) Y := by
        simpa using multi_cut_iter (ihSize (by simp; omega)) Φs
          ((forall_fin_iff_forall_mem (Q := fun Q => LEwuzItDCutFree Q X) Φs).mp h₁)
          (Ψ₁ := Φ) (Ψ₂ := []) (by simpa using d₁' Φs.length)
      simpa [List.append_assoc] using ihSize (by simp; omega) hMid h₂
    · have h' := ih₂ (Γ := Γ) (Δ := M ++ Y :: Δ₂) (by simp [List.append_assoc])
      simpa [List.append_assoc] using
        iterRdivL (Γ := Γ ++ Φ ++ M) (Δ := Δ₂) Φs h₁ (by simpa [List.append_assoc] using h')
  | @iterRdivR _ X _ _ ih =>
    intro Γ Δ hΨ; exact .iterRdivR fun n => by
      simpa [List.append_assoc] using
        ih n (Γ := Γ) (Δ := Δ ++ List.replicate n X) (by simp [hΨ, List.append_assoc])

open LEwuzItDCutFree in
private lemma cut_aux {α : Type u} (n : ℕ) : ∀ {A : ItDFormula α}, A.size ≤ n →
    ∀ {Γ Φ Δ : List (ItDFormula α)} {C : ItDFormula α}, LEwuzItDCutFree Φ A →
      LEwuzItDCutFree (Γ ++ A :: Δ) C → LEwuzItDCutFree (Γ ++ Φ ++ Δ) C := by
  induction n with
  | zero => intro A hA; exact False.elim (Nat.not_lt_zero _ (lt_of_lt_of_le A.size_pos hA))
  | succ n ih =>
    intro A hA Γ Φ Δ C d₁ d₂
    have ihLt : ∀ {B : ItDFormula α}, B.size ≤ n + 1 → ∀ {A' : ItDFormula α}, A'.size < B.size →
        ∀ {Γ' Φ' Δ' : List (ItDFormula α)} {C' : ItDFormula α}, LEwuzItDCutFree Φ' A' →
          LEwuzItDCutFree (Γ' ++ A' :: Δ') C' → LEwuzItDCutFree (Γ' ++ Φ' ++ Δ') C' :=
      fun {_} hle {_} hlt => ih (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hle))
    induction d₁ generalizing Γ Δ C with
    | axId _ => simpa using d₂
    | @ldivL Γ₁ _ Δ₁ _ _ _ d₁a _ _ ihb =>
      simpa [List.append_assoc] using ldivL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ) d₁a
        (by simpa [List.append_assoc] using ihb hA d₂)
    | ldivR d₁' => exact cut_right (ihLt hA) (.ldivR d₁') (.ldiv d₁') d₂ rfl
    | @mulL Γ₁ Δ₁ _ _ _ _ ih₁ =>
      simpa [List.append_assoc] using mulL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
        (by simpa [List.append_assoc] using ih₁ hA d₂)
    | @rdivL Γ₁ _ Δ₁ _ _ _ d₁a _ _ ihb =>
      simpa [List.append_assoc] using rdivL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ) d₁a
        (by simpa [List.append_assoc] using ihb hA d₂)
    | rdivR d₁' => exact cut_right (ihLt hA) (.rdivR d₁') (.rdiv d₁') d₂ rfl
    | mulR d₁a d₁b =>
      exact cut_right (ihLt hA) (.mulR d₁a d₁b) (.mul _ _ rfl d₁a d₁b) d₂ rfl
    | @interL1 Γ₁ Δ₁ _ _ _ _ ih₁ =>
      simpa [List.append_assoc] using interL1 (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
        (by simpa [List.append_assoc] using ih₁ hA d₂)
    | @interL2 Γ₁ Δ₁ _ _ _ _ ih₁ =>
      simpa [List.append_assoc] using interL2 (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
        (by simpa [List.append_assoc] using ih₁ hA d₂)
    | interR d₁a d₁b => exact cut_right (ihLt hA) (.interR d₁a d₁b) (.inter d₁a d₁b) d₂ rfl
    | @zeroL Γ₁ Δ₁ _ => simpa [List.append_assoc] using zeroL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
    | @oneL Γ₁ Δ₁ _ _ ih₁ =>
      simpa [List.append_assoc] using oneL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
        (by simpa [List.append_assoc] using ih₁ hA d₂)
    | oneR => exact cut_right (ihLt hA) .oneR (.one rfl) d₂ rfl
    | @iterLdivL Γ₁ Δ₁ _ _ _ Φs d₁a _ _ ihb =>
      simpa [List.append_assoc] using iterLdivL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ) Φs d₁a
        (by simpa [List.append_assoc] using ihb hA d₂)
    | iterLdivR d₁' => exact cut_right (ihLt hA) (.iterLdivR d₁') (.iterLdiv d₁') d₂ rfl
    | @iterRdivL Γ₁ Δ₁ _ _ _ Φs d₁a _ _ ihb =>
      simpa [List.append_assoc] using iterRdivL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ) Φs d₁a
        (by simpa [List.append_assoc] using ihb hA d₂)
    | iterRdivR d₁' => exact cut_right (ihLt hA) (.iterRdivR d₁') (.iterRdiv d₁') d₂ rfl

/-- Cut admissibility in cut-free $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$. -/
theorem LEwuzItDCutFree.cut {α : Type u} {Γ Φ Δ : List (ItDFormula α)} {A C : ItDFormula α}
    (d₁ : LEwuzItDCutFree Φ A) (d₂ : LEwuzItDCutFree (Γ ++ A :: Δ) C) :
    LEwuzItDCutFree (Γ ++ Φ ++ Δ) C := cut_aux A.size (le_refl _) d₁ d₂

/-- Cut elimination for pure derivability in
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$. -/
theorem LEwuzItDDeriv.toCutFree {α : Type u} {Φ : List (ItDFormula α)} {B : ItDFormula α}
    (hd : LEwuzItDDeriv ∅ Φ B) : LEwuzItDCutFree Φ B := by
  induction hd with
  | hyp hs => exact False.elim hs | axId A => exact .axId A
  | cut _ _ i₁ i₂ => exact LEwuzItDCutFree.cut i₁ i₂
  | ldivL _ _ i₁ i₂ => exact .ldivL i₁ i₂ | ldivR _ ih => exact .ldivR ih
  | mulL _ ih => exact .mulL ih | rdivL _ _ i₁ i₂ => exact .rdivL i₁ i₂
  | rdivR _ ih => exact .rdivR ih | mulR _ _ i₁ i₂ => exact .mulR i₁ i₂
  | interL1 _ ih => exact .interL1 ih | interL2 _ ih => exact .interL2 ih
  | interR _ _ i₁ i₂ => exact .interR i₁ i₂ | zeroL => exact .zeroL
  | oneL _ ih => exact .oneL ih | oneR => exact .oneR
  | iterLdivL Φs _ _ i₁ i₂ => exact .iterLdivL Φs i₁ i₂ | iterLdivR _ ih => exact .iterLdivR ih
  | iterRdivL Φs _ _ i₁ i₂ => exact .iterRdivL Φs i₁ i₂ | iterRdivR _ ih => exact .iterRdivR ih

/-- Pure derivability in $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$ coincides
with cut-free derivability. -/
theorem lewuzItDDeriv_empty_iff_cutFree {α : Type u} {Φ : List (ItDFormula α)}
    {B : ItDFormula α} : LEwuzItDDeriv ∅ Φ B ↔ LEwuzItDCutFree Φ B :=
  ⟨LEwuzItDDeriv.toCutFree, LEwuzItDCutFree.toLEwuzItDDeriv⟩

private lemma invert_mulR_nil_aux {α : Type u} {Φ : List (ItDFormula α)} {F B C : ItDFormula α}
    (hd : LEwuzItDCutFree Φ F) (hΦ : Φ = []) (hF : F = .mul B C) :
    LEwuzItDCutFree [] B ∧ LEwuzItDCutFree [] C := by
  cases hd with
  | mulR d₁ d₂ =>
    simp only [List.append_eq_nil_iff] at hΦ; rcases hΦ with ⟨rfl, rfl⟩
    rcases ItDFormula.mul.inj hF with ⟨rfl, rfl⟩; exact ⟨d₁, d₂⟩
  | axId _ => cases hΦ
  | ldivR _ | rdivR _ | interR _ _ | oneR | iterLdivR _ | iterRdivR _ => cases hF
  | ldivL _ _ | mulL _ | rdivL _ _ | interL1 _ | interL2 _ | zeroL | oneL _
  | iterLdivL _ _ _ | iterRdivL _ _ _ => simp at hΦ

/-- Invertibility of $\cdot R$ under an empty antecedent in cut-free
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$ derivations. -/
theorem LEwuzItDCutFree.invert_mulR_nil {α : Type u} {B C : ItDFormula α}
    (hd : LEwuzItDCutFree [] (.mul B C)) : LEwuzItDCutFree [] B ∧ LEwuzItDCutFree [] C :=
  invert_mulR_nil_aux hd rfl rfl

/-- Pure derivability of a product under the empty antecedent splits into its factors. -/
theorem lewuzItDDeriv_empty_mul_nil_iff {α : Type u} {B C : ItDFormula α} :
    LEwuzItDDeriv ∅ [] (.mul B C) ↔ LEwuzItDDeriv ∅ [] B ∧ LEwuzItDDeriv ∅ [] C := by
  refine ⟨fun h => ?_, fun ⟨hB, hC⟩ => .mulR (Φ := []) (Δ := []) hB hC⟩
  have ⟨dB, dC⟩ := h.toCutFree.invert_mulR_nil
  exact ⟨dB.toLEwuzItDDeriv, dC.toLEwuzItDDeriv⟩

/-- Pure derivability of a product under the singleton unit antecedent splits into its factors. -/
theorem lewuzItDDeriv_one_mul_iff {α : Type u} {B C : ItDFormula α} :
    LEwuzItDDeriv ∅ [.one] (.mul B C) ↔ LEwuzItDDeriv ∅ [.one] B ∧ LEwuzItDDeriv ∅ [.one] C := by
  constructor
  · intro h
    have hNil : LEwuzItDDeriv ∅ [] (.mul B C) := by
      simpa using LEwuzItDDeriv.cut (Γ := []) (Φ := []) (Δ := []) .oneR h
    have ⟨hB, hC⟩ := lewuzItDDeriv_empty_mul_nil_iff.mp hNil
    exact ⟨.oneL (Γ := []) (Δ := []) hB, .oneL (Γ := []) (Δ := []) hC⟩
  · rintro ⟨hB, hC⟩
    have hC' : LEwuzItDDeriv ∅ [] C := by
      simpa using LEwuzItDDeriv.cut (Γ := []) (Φ := []) (Δ := []) .oneR hC
    simpa using LEwuzItDDeriv.mulR (Φ := [.one]) (Δ := []) hB hC'

/-! ### Pure Conservativity of $\mathbf{L}^\Lambda\wedge\mathrm{ItD}$ -/

open ConstFreeItDFormula in
private lemma cutFree_to_lewItD {α : Type u} {Ψ : List (ItDFormula α)} {E : ItDFormula α}
    (hd : LEwuzItDCutFree Ψ E) : ∀ {Φ : List (ConstFreeItDFormula α)} {B : ConstFreeItDFormula α},
      Ψ = Φ.map toItDFormula → E = B.toItDFormula → LEwItDDeriv ∅ Φ B := by
  induction hd with
  | axId _ =>
    intro Φ B hΨ hE; rcases Φ with _ | ⟨X, _ | _⟩ <;> simp at hΨ
    obtain rfl := toItDFormula_injective (hΨ.symm.trans hE); exact .axId X
  | ldivL _ _ iha ihb =>
    intro Φ B hΨ hE; obtain ⟨Φ₁₂, P, Φ₃, rfl, h₁₂, hP, h₃⟩ := exists_append_cons_of_map_eq _ hΨ
    obtain ⟨ΦΓ, Φ₀, rfl, hΓ, h₀⟩ := List.map_eq_append_iff.mp h₁₂.symm
    cases P <;> simp only [toItDFormula] at hP <;> cases hP
    simpa [List.append_assoc] using
      LEwItDDeriv.ldivL (iha h₀.symm rfl) (ihb (by simp [hΓ, h₃]) hE)
  | ldivR _ ih =>
    intro Φ B hΨ hE; cases B <;> simp only [toItDFormula] at hE <;> cases hE
    exact .ldivR (ih (by simp [hΨ]) rfl)
  | mulL _ ih =>
    intro Φ B hΨ hE; obtain ⟨Φ₁, P, Φ₂, rfl, h₁, hP, h₂⟩ := exists_append_cons_of_map_eq _ hΨ
    cases P <;> simp only [toItDFormula] at hP <;> cases hP
    exact .mulL (ih (by simp [h₁, h₂]) hE)
  | rdivL _ _ iha ihb =>
    intro Φ B hΨ hE; rw [List.append_assoc] at hΨ
    obtain ⟨ΦΓ, P, Φ₂₃, rfl, hΓ, hP, h₂₃⟩ := exists_append_cons_of_map_eq _ hΨ
    obtain ⟨Φ₀, Φ₃, rfl, h₀, h₃⟩ := List.map_eq_append_iff.mp h₂₃.symm
    cases P <;> simp only [toItDFormula] at hP <;> cases hP
    simpa [List.append_assoc] using
      LEwItDDeriv.rdivL (iha h₀.symm rfl) (ihb (by simp [hΓ, h₃]) hE)
  | rdivR _ ih =>
    intro Φ B hΨ hE; cases B <;> simp only [toItDFormula] at hE <;> cases hE
    exact .rdivR (ih (by simp [hΨ]) rfl)
  | mulR _ _ iha ihb =>
    intro Φ B hΨ hE; cases B <;> simp only [toItDFormula] at hE <;> cases hE
    obtain ⟨Φ₁, Φ₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.mp hΨ.symm
    exact .mulR (iha h₁.symm rfl) (ihb h₂.symm rfl)
  | interL1 _ ih =>
    intro Φ B hΨ hE; obtain ⟨Φ₁, P, Φ₂, rfl, h₁, hP, h₂⟩ := exists_append_cons_of_map_eq _ hΨ
    cases P <;> simp only [toItDFormula] at hP <;> cases hP
    exact .interL1 (ih (by simp [h₁, h₂]) hE)
  | interL2 _ ih =>
    intro Φ B hΨ hE; obtain ⟨Φ₁, P, Φ₂, rfl, h₁, hP, h₂⟩ := exists_append_cons_of_map_eq _ hΨ
    cases P <;> simp only [toItDFormula] at hP <;> cases hP
    exact .interL2 (ih (by simp [h₁, h₂]) hE)
  | interR _ _ iha ihb =>
    intro Φ B hΨ hE; cases B <;> simp only [toItDFormula] at hE <;> cases hE
    exact .interR (iha hΨ rfl) (ihb hΨ rfl)
  | zeroL | oneL _ =>
    intro Φ _ hΨ _; obtain ⟨_, P, _, _, _, hP, _⟩ := exists_append_cons_of_map_eq _ hΨ
    cases P <;> simp only [toItDFormula] at hP <;> cases hP
  | oneR =>
    intro Φ B hΨ hE; cases Φ with
    | nil => cases B <;> simp only [toItDFormula] at hE <;> cases hE
    | cons _ _ => simp at hΨ
  | @iterLdivL _ _ _ _ _ Φs _ _ iha ihb =>
    intro Φ B hΨ hE; obtain ⟨Φ₁₂, P, Φ₃, rfl, h₁₂, hP, h₃⟩ := exists_append_cons_of_map_eq _ hΨ
    obtain ⟨ΦΓ, Φ_flat, rfl, hΓ, h_flat⟩ := List.map_eq_append_iff.mp h₁₂.symm
    obtain ⟨Φs', rfl, hΦs⟩ := exists_flatten_map_eq _ h_flat.symm
    cases P <;> simp only [toItDFormula] at hP <;> cases hP
    simpa [List.append_assoc] using LEwItDDeriv.iterLdivL Φs'
      (fun i => iha ⟨i.val, by simp [hΦs]⟩ (by simp [hΦs]) rfl) (ihb (by simp [hΓ, h₃]) hE)
  | iterLdivR _ ih =>
    intro Φ B hΨ hE; cases B <;> simp only [toItDFormula] at hE <;> cases hE
    exact .iterLdivR fun n => ih n (by simp [hΨ, List.map_replicate]) rfl
  | @iterRdivL _ _ _ _ _ Φs _ _ iha ihb =>
    intro Φ B hΨ hE; rw [List.append_assoc] at hΨ
    obtain ⟨ΦΓ, P, Φ₂₃, rfl, hΓ, hP, h₂₃⟩ := exists_append_cons_of_map_eq _ hΨ
    obtain ⟨Φ_flat, Φ₃, rfl, h_flat, h₃⟩ := List.map_eq_append_iff.mp h₂₃.symm
    obtain ⟨Φs', rfl, hΦs⟩ := exists_flatten_map_eq _ h_flat.symm
    cases P <;> simp only [toItDFormula] at hP <;> cases hP
    simpa [List.append_assoc] using LEwItDDeriv.iterRdivL Φs'
      (fun i => iha ⟨i.val, by simp [hΦs]⟩ (by simp [hΦs]) rfl) (ihb (by simp [hΓ, h₃]) hE)
  | iterRdivR _ ih =>
    intro Φ B hΨ hE; cases B <;> simp only [toItDFormula] at hE <;> cases hE
    exact .iterRdivR fun n => ih n (by simp [hΨ, List.map_replicate]) rfl

/-- Pure conservativity of $\mathbf{L}^\Lambda\wedge\mathrm{ItD}$ inside
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$. -/
theorem LEwItDDeriv.empty_iff_lewuzItDDeriv_empty {α : Type u}
    {Φ : List (ConstFreeItDFormula α)} {B : ConstFreeItDFormula α} :
    LEwItDDeriv ∅ Φ B ↔
      LEwuzItDDeriv ∅ (Φ.map ConstFreeItDFormula.toItDFormula) B.toItDFormula :=
  ⟨fun hd => by simpa using hd.toLEwuzItDDeriv, fun hd => cutFree_to_lewItD hd.toCutFree rfl rfl⟩

/-! ### Canonical `GraphSystem` for Pure `LEwuzItDDeriv` -/

/-- Canonical `GraphSystem` for pure `LEwuzItDDeriv` on `ItDFormula α`. -/
def itDGraphSystem (α : Type u) : GraphSystem (ItDFormula α) where
  one := .one; mul := .mul; provRel := { p | LEwuzItDDeriv ∅ [p.1] p.2 }
  prov_refl := LEwuzItDDeriv.axId
  prov_trans h₁ h₂ := by simpa using LEwuzItDDeriv.cutHead h₁ h₂
  prov_mul_assoc_to := LEwuzItDDeriv.mul_assoc_to
  prov_mul_assoc_from := LEwuzItDDeriv.mul_assoc_from
  prov_mul_mono := LEwuzItDDeriv.mul_mono
  prov_one_mul_to := LEwuzItDDeriv.one_mul_to; prov_mul_one_to := LEwuzItDDeriv.mul_one_to
  prov_to_one_mul := LEwuzItDDeriv.to_one_mul; prov_to_mul_one := LEwuzItDDeriv.to_mul_one

/-- Unapplied definitional specification of `itDGraphSystem`. -/
theorem itDGraphSystem_def (α : Type u) : itDGraphSystem α =
    { one := .one, mul := .mul, provRel := { p | LEwuzItDDeriv ∅ [p.1] p.2 },
      prov_refl := LEwuzItDDeriv.axId,
      prov_trans := fun h₁ h₂ => by simpa using LEwuzItDDeriv.cutHead h₁ h₂,
      prov_mul_assoc_to := LEwuzItDDeriv.mul_assoc_to,
      prov_mul_assoc_from := LEwuzItDDeriv.mul_assoc_from,
      prov_mul_mono := LEwuzItDDeriv.mul_mono,
      prov_one_mul_to := LEwuzItDDeriv.one_mul_to, prov_mul_one_to := LEwuzItDDeriv.mul_one_to,
      prov_to_one_mul := LEwuzItDDeriv.to_one_mul,
      prov_to_mul_one := LEwuzItDDeriv.to_mul_one } := by rw [itDGraphSystem]
/-- Unit constant of `itDGraphSystem`. -/
@[simp, grind =] lemma itDGraphSystem_one (α : Type u) :
    (itDGraphSystem α).one = .one := by rw [itDGraphSystem]
/-- Product operation of `itDGraphSystem`. -/
@[simp, grind =] lemma itDGraphSystem_mul (α : Type u) :
    (itDGraphSystem α).mul = .mul := by rw [itDGraphSystem]
/-- Provability relation of `itDGraphSystem`. -/
@[simp, grind =] lemma itDGraphSystem_prov (α : Type u) (A B : ItDFormula α) :
    (itDGraphSystem α).prov A B ↔ LEwuzItDDeriv ∅ [A] B := by
  rw [GraphSystem.prov_iff, itDGraphSystem]
  rfl

end Papers.arxiv_2210_00654
