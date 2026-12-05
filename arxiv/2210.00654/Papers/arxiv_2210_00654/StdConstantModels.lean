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

public import Papers.arxiv_2210_00654.CutElimination
public import Papers.arxiv_2210_00654.Semantics

/-!
# Standard Constant Square R-Models and Counterexamples to Weak Completeness

Formalizes under standard Lean axioms the first half of Section 2 of Stepan L. Kuznetsov,
*Relational Models for the Lambek Calculus with Intersection and Constants*, `arXiv:2210.00654v1`
(LMCS 19(4:32), 2023): standard relational interpretations of the constants $\mathbf{0}$
($v(\mathbf{0}) = \varnothing$) and $\mathbf{1}$ ($v(\mathbf{1}) = \delta$), together with the
standard-constant counterexamples to weak completeness (Proposition 2.1, Buszkowski 2006, and
Andréka–Mikulás 2011).

## Main declarations

- `evalAntecedentSquare_nil`, `evalAntecedentSquare_singleton`, `evalAntecedentSquare_cons`:
  unfolding lemmas for `evalAntecedentSquare` over general formula types.
- `FullFormulaSquareModel`, `StdConstSquareRModel`, `IsStdZero`, `IsStdOne`: square relational
  models for `Formula α` and standard constant interpretations.
- `prop2_1Sequent`, `prop2_1Sequent_satisfied`, `not_lewuzDeriv_prop2_1Sequent`, `prop_2_1`:
  Proposition 2.1 counterexample separating standard $\mathbf{0}$ from
  $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$.
- `buszkowskiSequent`, `buszkowskiSequent_satisfied`, `not_lewuzDeriv_buszkowski`,
  `buszkowski_counterexample`: Buszkowski 2006 counterexample for standard $\mathbf{1}$.
- `andrekaMikulasSequent`, `andrekaMikulasContractionSequent`,
  `andrekaMikulasSequent_satisfied`, `andrekaMikulasContractionSequent_satisfied`: Andréka–Mikulás
  2011 standard-$\mathbf{1}$ validity (non-derivability is proved in `NonstandardConstants`).

## Source correspondence

- Section 2 (`Rmod_unit_jour.tex` lines 312–390): failure of weak completeness under standard
  interpretations of $\mathbf{0}$ (Proposition 2.1) and $\mathbf{1}$ (Buszkowski 2006 and
  Andréka–Mikulás 2011).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_00654

universe u v w

/-! ### Public `evalAntecedentSquare` Unfolding Helpers -/

/-- Unfolding lemma for `evalAntecedentSquare` on the empty list. -/
lemma evalAntecedentSquare_nil {F : Type u} {W : Type w} (f : F → SetRel W W) :
    evalAntecedentSquare f [] = SetRel.id := by
  by_cases hW : Nonempty W
  · let M : SquareRModel (SetRel W W) W := SquareRModel.ofAtomVal id
    have hVar : ∀ R : SetRel W W, M.val (.var R) = R := SquareRModel.ofAtomVal_val_var id
    have hSub : ∀ R : SetRel W W, evalAntecedentSquare M.val [] ⊆ R ↔ SetRel.id ⊆ R := fun R => by
      simpa only [SquareRModel.satisfiesSequent_iff, hVar] using M.satisfiesSequent_empty (.var R)
    have hEq : evalAntecedentSquare M.val [] = SetRel.id :=
      Set.Subset.antisymm ((hSub SetRel.id).mpr Set.Subset.rfl)
        ((hSub (evalAntecedentSquare M.val [])).mp Set.Subset.rfl)
    have hM : evalAntecedentSquare M.val [] =
        evalAntecedentSquare (id : SetRel W W → SetRel W W) [] := by
      simpa only [List.map_nil, show M.val ∘ ConstFreeFormula.var = id from funext hVar] using
        evalAntecedentSquare_map M.val ConstFreeFormula.var ([] : List (SetRel W W))
    exact (evalAntecedentSquare_map id f ([] : List F)).symm.trans (hM.symm.trans hEq)
  · ext ⟨x, _⟩; exact False.elim (hW ⟨x⟩)

/-- Unfolding lemma for `evalAntecedentSquare` on a singleton list. -/
lemma evalAntecedentSquare_singleton {F : Type u} {W : Type w}
    (f : F → SetRel W W) (A : F) : evalAntecedentSquare f [A] = f A := by
  by_cases hW : Nonempty W
  · let M : SquareRModel (SetRel W W) W := SquareRModel.ofAtomVal id
    have hVar : ∀ R : SetRel W W, M.val (.var R) = R := SquareRModel.ofAtomVal_val_var id
    have hSub : ∀ S : SetRel W W, evalAntecedentSquare M.val [.var (f A)] ⊆ S ↔ f A ⊆ S := by
      intro S
      have h1 := M.satisfiesSequent_curryLeft_iff [.var (f A)] (.var S)
      have h2 := M.satisfiesSequent_empty (.ldiv (.var (f A)) (.var S))
      simp only [SquareRModel.satisfiesSequent_iff, ConstFreeFormula.curryLeft_cons,
        ConstFreeFormula.curryLeft_nil, M.val_ldiv, hVar] at h1 h2
      rw [h1, h2, ← comp_subset_iff_subset_sqLdiv, SetRel.comp_id]
    have hEq : evalAntecedentSquare M.val [.var (f A)] = f A :=
      Set.Subset.antisymm ((hSub (f A)).mpr Set.Subset.rfl)
        ((hSub (evalAntecedentSquare M.val [.var (f A)])).mp Set.Subset.rfl)
    have hM : evalAntecedentSquare M.val [.var (f A)] =
        evalAntecedentSquare (id : SetRel W W → SetRel W W) [f A] := by
      simpa only [List.map_cons, List.map_nil,
        show M.val ∘ ConstFreeFormula.var = id from funext hVar] using
        evalAntecedentSquare_map M.val ConstFreeFormula.var [f A]
    have hF : evalAntecedentSquare f [A] = evalAntecedentSquare id [f A] := by
      simpa only [List.map_cons, List.map_nil, Function.id_comp] using
        (evalAntecedentSquare_map id f [A]).symm
    exact hF.trans (hM.symm.trans hEq)
  · ext ⟨x, _⟩; exact False.elim (hW ⟨x⟩)

/-- Unfolding lemma for `evalAntecedentSquare` on `A :: Φ`. -/
lemma evalAntecedentSquare_cons {F : Type u} {W : Type w}
    (f : F → SetRel W W) (A : F) (Φ : List F) :
    evalAntecedentSquare f (A :: Φ) = SetRel.comp (f A) (evalAntecedentSquare f Φ) := by
  simpa only [List.singleton_append, evalAntecedentSquare_singleton] using
    evalAntecedentSquare_append f [A] Φ

/-! ### Standard Square Models for Full `Formula α` -/

/-- Square relational model $\mathcal{M} = (W, W \times W, v)$ interpreting all formulas of
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ (`Formula α`), with no fixed constraint on
$v(\mathbf{0})$ or $v(\mathbf{1})$. -/
structure FullFormulaSquareModel (α : Type u) (W : Type w) : Type (max u w) where
  /-- Non-emptiness of `W`. -/
  nonempty : Nonempty W
  /-- Formula valuation $v : \mathrm{Fm} \to \mathcal{P}(W \times W)$. -/
  val : Formula α → SetRel W W
  val_mul : ∀ A B : Formula α, val (.mul A B) = SetRel.comp (val A) (val B)
  val_ldiv : ∀ A B : Formula α, val (.ldiv A B) = sqLdiv (val A) (val B)
  val_rdiv : ∀ B A : Formula α, val (.rdiv B A) = sqRdiv (val B) (val A)
  val_inter : ∀ A B : Formula α, val (.inter A B) = val A ∩ val B

namespace FullFormulaSquareModel

attribute [scoped simp, scoped grind =] val_mul val_ldiv val_rdiv val_inter

@[ext] lemma ext {α : Type u} {W : Type w} {M₁ M₂ : FullFormulaSquareModel α W}
    (hval : M₁.val = M₂.val) : M₁ = M₂ := by cases M₁; cases M₂; cases hval; rfl

lemma ext_atom {α : Type u} {W : Type w} {M₁ M₂ : FullFormulaSquareModel α W}
    (hzero : M₁.val .zero = M₂.val .zero) (hone : M₁.val .one = M₂.val .one)
    (hvar : ∀ a : α, M₁.val (.var a) = M₂.val (.var a)) : M₁ = M₂ := by
  refine ext (funext fun A => ?_)
  induction A <;> simp [*]

/-- Reduct of a `FullFormulaSquareModel` to a constant-free `SquareRModel`. -/
def toSquareRModel {α : Type u} {W : Type w} (M : FullFormulaSquareModel α W) :
    SquareRModel α W where
  nonempty := M.nonempty
  val A := M.val A.toFormula
  val_mul A B := by simp [M.val_mul]
  val_ldiv A B := by simp [M.val_ldiv]
  val_rdiv B A := by simp [M.val_rdiv]
  val_inter A B := by simp [M.val_inter]

@[simp, grind =] lemma toSquareRModel_val {α : Type u} {W : Type w}
    (M : FullFormulaSquareModel α W) (A : ConstFreeFormula α) :
    M.toSquareRModel.val A = M.val A.toFormula := by rw [toSquareRModel]

/-- Truth of a sequent $\Phi \to B$ in a `FullFormulaSquareModel α W`. -/
def SatisfiesSequent {α : Type u} {W : Type w} (M : FullFormulaSquareModel α W)
    (s : Sequent (Formula α)) : Prop :=
  evalAntecedentSquare M.val s.antecedent ⊆ M.val s.succedent

lemma satisfiesSequent_def {α : Type u} {W : Type w} (M : FullFormulaSquareModel α W)
    (s : Sequent (Formula α)) :
    M.SatisfiesSequent s ↔ evalAntecedentSquare M.val s.antecedent ⊆ M.val s.succedent := Iff.rfl

@[simp, grind =] lemma satisfiesSequent_iff {α : Type u} {W : Type w}
    (M : FullFormulaSquareModel α W) (s : Sequent (Formula α)) :
    M.SatisfiesSequent s ↔ evalAntecedentSquare M.val s.antecedent ⊆ M.val s.succedent := Iff.rfl

lemma satisfiesSequent_empty {α : Type u} {W : Type w} (M : FullFormulaSquareModel α W)
    (B : Formula α) : M.SatisfiesSequent ⟨[], B⟩ ↔ SetRel.id ⊆ M.val B := by
  rw [satisfiesSequent_iff, evalAntecedentSquare_nil]

theorem satisfiesSequent_curryLeft_iff {α : Type u} {W : Type w}
    (M : FullFormulaSquareModel α W) (Φ : List (Formula α)) (B : Formula α) :
    M.SatisfiesSequent ⟨Φ, B⟩ ↔ M.SatisfiesSequent ⟨[], Sequent.curryLeft Φ B⟩ := by
  induction Φ generalizing B with
  | nil => rfl
  | cons A Φ ih =>
    rw [Sequent.curryLeft_cons, ← ih]
    simp only [satisfiesSequent_iff, evalAntecedentSquare_cons, M.val_ldiv,
      comp_subset_iff_subset_sqLdiv]

/-- Standard interpretation of $\mathbf{0}$: $v(\mathbf{0}) = \varnothing$. -/
def IsStdZero {α : Type u} {W : Type w} (M : FullFormulaSquareModel α W) : Prop :=
  M.val .zero = ∅

lemma isStdZero_def {α : Type u} {W : Type w} (M : FullFormulaSquareModel α W) :
    M.IsStdZero ↔ M.val .zero = ∅ := Iff.rfl

@[simp, grind =] lemma isStdZero_iff {α : Type u} {W : Type w}
    (M : FullFormulaSquareModel α W) : M.IsStdZero ↔ M.val .zero = ∅ := Iff.rfl

/-- Standard interpretation of $\mathbf{1}$: $v(\mathbf{1}) = \delta$. -/
def IsStdOne {α : Type u} {W : Type w} (M : FullFormulaSquareModel α W) : Prop :=
  M.val .one = SetRel.id

lemma isStdOne_def {α : Type u} {W : Type w} (M : FullFormulaSquareModel α W) :
    M.IsStdOne ↔ M.val .one = SetRel.id := Iff.rfl

@[simp, grind =] lemma isStdOne_iff {α : Type u} {W : Type w}
    (M : FullFormulaSquareModel α W) : M.IsStdOne ↔ M.val .one = SetRel.id := Iff.rfl

end FullFormulaSquareModel

/-- Square relational model with the standard interpretations $v(\mathbf{0}) = \varnothing$ and
$v(\mathbf{1}) = \delta$. -/
structure StdConstSquareRModel (α : Type u) (W : Type w) : Type (max u w)
    extends FullFormulaSquareModel α W where
  /-- Standard interpretation $v(\mathbf{0}) = \varnothing$. -/
  val_zero : val .zero = ∅
  /-- Standard interpretation $v(\mathbf{1}) = \delta$. -/
  val_one : val .one = SetRel.id

namespace StdConstSquareRModel

attribute [scoped simp, scoped grind =] val_zero val_one

@[ext] lemma ext {α : Type u} {W : Type w} {M₁ M₂ : StdConstSquareRModel α W}
    (hval : M₁.val = M₂.val) : M₁ = M₂ := by
  cases M₁; cases M₂; simp only [] at hval
  have hBase := FullFormulaSquareModel.ext hval; cases hBase; rfl

lemma ext_var {α : Type u} {W : Type w} {M₁ M₂ : StdConstSquareRModel α W}
    (hvar : ∀ a : α, M₁.val (.var a) = M₂.val (.var a)) : M₁ = M₂ := by
  cases M₁ with | mk b₁ hz₁ ho₁ => cases M₂ with | mk b₂ hz₂ ho₂ =>
    have hBase := FullFormulaSquareModel.ext_atom (hz₁.trans hz₂.symm) (ho₁.trans ho₂.symm) hvar
    cases hBase; rfl

lemma isStdZero {α : Type u} {W : Type w} (M : StdConstSquareRModel α W) :
    M.toFullFormulaSquareModel.IsStdZero := M.val_zero

lemma isStdOne {α : Type u} {W : Type w} (M : StdConstSquareRModel α W) :
    M.toFullFormulaSquareModel.IsStdOne := M.val_one

/-- Recursive evaluation of `Formula α` under standard constant interpretations. -/
def evalStdAtom {α : Type u} {W : Type w} (v₀ : α → SetRel W W) : Formula α → SetRel W W
  | .var a => v₀ a | .zero => ∅ | .one => SetRel.id
  | .mul A B => SetRel.comp (evalStdAtom v₀ A) (evalStdAtom v₀ B)
  | .ldiv A B => sqLdiv (evalStdAtom v₀ A) (evalStdAtom v₀ B)
  | .rdiv B A => sqRdiv (evalStdAtom v₀ B) (evalStdAtom v₀ A)
  | .inter A B => evalStdAtom v₀ A ∩ evalStdAtom v₀ B

@[simp, grind =] lemma evalStdAtom_var {α : Type u} {W : Type w} (v₀ : α → SetRel W W) (a : α) :
    evalStdAtom v₀ (.var a) = v₀ a := by rw [evalStdAtom]
@[simp, grind =] lemma evalStdAtom_zero {α : Type u} {W : Type w} (v₀ : α → SetRel W W) :
    evalStdAtom v₀ .zero = ∅ := by rw [evalStdAtom]
@[simp, grind =] lemma evalStdAtom_one {α : Type u} {W : Type w} (v₀ : α → SetRel W W) :
    evalStdAtom v₀ .one = SetRel.id := by rw [evalStdAtom]
@[simp, grind =] lemma evalStdAtom_mul {α : Type u} {W : Type w} (v₀ : α → SetRel W W)
    (A B : Formula α) :
    evalStdAtom v₀ (.mul A B) = SetRel.comp (evalStdAtom v₀ A) (evalStdAtom v₀ B) := by
  rw [evalStdAtom]
@[simp, grind =] lemma evalStdAtom_ldiv {α : Type u} {W : Type w} (v₀ : α → SetRel W W)
    (A B : Formula α) :
    evalStdAtom v₀ (.ldiv A B) = sqLdiv (evalStdAtom v₀ A) (evalStdAtom v₀ B) := by
  rw [evalStdAtom]
@[simp, grind =] lemma evalStdAtom_rdiv {α : Type u} {W : Type w} (v₀ : α → SetRel W W)
    (B A : Formula α) :
    evalStdAtom v₀ (.rdiv B A) = sqRdiv (evalStdAtom v₀ B) (evalStdAtom v₀ A) := by
  rw [evalStdAtom]
@[simp, grind =] lemma evalStdAtom_inter {α : Type u} {W : Type w} (v₀ : α → SetRel W W)
    (A B : Formula α) :
    evalStdAtom v₀ (.inter A B) = evalStdAtom v₀ A ∩ evalStdAtom v₀ B := by
  rw [evalStdAtom]

/-- Standard-constant square R-model freely generated by an atomic valuation `v₀`. -/
def ofAtomVal {α : Type u} {W : Type w} [Nonempty W] (v₀ : α → SetRel W W) :
    StdConstSquareRModel α W where
  nonempty := inferInstance
  val := evalStdAtom v₀
  val_mul _ _ := by simp
  val_ldiv _ _ := by simp
  val_rdiv _ _ := by simp
  val_inter _ _ := by simp
  val_zero := by simp
  val_one := by simp

@[simp, grind =] lemma ofAtomVal_val_var {α : Type u} {W : Type w} [Nonempty W]
    (v₀ : α → SetRel W W) (a : α) : (ofAtomVal v₀).val (.var a) = v₀ a := by rw [ofAtomVal]; simp

end StdConstSquareRModel

/-! ### Private Cut-Free Proof Search Helpers -/

private lemma eq_singleton_of_append_cons_append {α : Type*} {Γ Φ Δ : List α} {x y : α}
    (h : [y] = Γ ++ x :: Φ ++ Δ) : Γ = [] ∧ x = y ∧ Φ = [] ∧ Δ = [] := by
  cases Γ with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    rcases h with ⟨rfl, hΦΔ⟩
    cases Φ with
    | nil => exact ⟨rfl, rfl, rfl, hΦΔ.symm⟩
    | cons _ _ => simp at hΦΔ
  | cons _ _ => simp at h

private lemma eq_pair_of_append_cons_append {α : Type*} {Γ Φ Δ : List α} {x y z : α}
    (h : [y, z] = Γ ++ x :: Φ ++ Δ) :
    (Γ = [] ∧ x = y ∧ Φ = [] ∧ Δ = [z]) ∨ (Γ = [] ∧ x = y ∧ Φ = [z] ∧ Δ = []) ∨
    (Γ = [y] ∧ x = z ∧ Φ = [] ∧ Δ = []) := by
  cases Γ with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    rcases h with ⟨rfl, hΦΔ⟩
    rcases Φ with _ | ⟨f, _ | ⟨_, _⟩⟩
    · exact Or.inl ⟨rfl, rfl, rfl, by simpa using hΦΔ.symm⟩
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hΦΔ
      exact Or.inr (Or.inl ⟨rfl, rfl, congrArg (· :: []) hΦΔ.1.symm, hΦΔ.2.symm⟩)
    · simp at hΦΔ
  | cons g rest =>
    simp only [List.cons_append, List.cons.injEq] at h
    rcases eq_singleton_of_append_cons_append h.2 with ⟨rfl, rfl, rfl, rfl⟩
    exact Or.inr (Or.inr ⟨congrArg (· :: []) h.1.symm, rfl, rfl, rfl⟩)

private lemma eq_singleton_of_append {α : Type*} {Φ₁ Φ₂ : List α} {y : α}
    (h : [y] = Φ₁ ++ Φ₂) : (Φ₁ = [] ∧ Φ₂ = [y]) ∨ (Φ₁ = [y] ∧ Φ₂ = []) := by
  rcases Φ₁ with _ | ⟨a, _ | ⟨_, _⟩⟩
  · exact Or.inl ⟨rfl, by simpa using h.symm⟩
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    exact Or.inr ⟨congrArg (· :: []) h.1.symm, h.2.symm⟩
  · simp at h

private lemma rdivOrVar_elim {α : Type u} {Ψ : List (Formula α)} {C : Formula α}
    (hΨ : ∀ X ∈ Ψ, (∃ B A, X = .rdiv B A) ∨ (∃ a, X = .var a)) (hc : LEwuzCutFree Ψ C) :
    (Ψ = [C]) ∨
    (∃ Γ Φ Δ B A, Ψ = Γ ++ Formula.rdiv B A :: Φ ++ Δ ∧
      LEwuzCutFree Φ A ∧ LEwuzCutFree (Γ ++ B :: Δ) C) ∨
    (∃ A B, C = .ldiv A B) ∨ (∃ B A, C = .rdiv B A ∧ LEwuzCutFree (Ψ ++ [A]) B) ∨
    (∃ A B, C = .mul A B ∧ ∃ Φ₁ Φ₂, Ψ = Φ₁ ++ Φ₂ ∧
      LEwuzCutFree Φ₁ A ∧ LEwuzCutFree Φ₂ B) ∨
    (∃ A B, C = .inter A B) ∨ (Ψ = [] ∧ C = .one) := by
  cases hc with
  | axId _ => exact Or.inl rfl
  | @ldivL _ _ _ A B _ _ _ =>
    rcases hΨ (.ldiv A B) (by simp) with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  | ldivR _ => exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
  | @mulL _ _ A B _ _ => rcases hΨ (.mul A B) (by simp) with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  | rdivL h1 h2 => exact Or.inr (Or.inl ⟨_, _, _, _, _, rfl, h1, h2⟩)
  | rdivR h => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, h⟩)))
  | mulR h1 h2 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, _, _, rfl, h1, h2⟩))))
  | @interL1 _ _ A B _ _ =>
    rcases hΨ (.inter A B) (by simp) with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  | @interL2 _ _ A B _ _ =>
    rcases hΨ (.inter A B) (by simp) with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  | interR _ _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))))
  | zeroL => rcases hΨ .zero (by simp) with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  | oneL _ => rcases hΨ .one (by simp) with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  | oneR => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))

private lemma rdivOrVar_zero {α : Type u} {Ψ : List (Formula α)}
    (hΨ : ∀ X ∈ Ψ, (∃ B A, X = .rdiv B A) ∨ (∃ a, X = .var a)) (hc : LEwuzCutFree Ψ .zero) :
    ∃ Γ Φ Δ B A, Ψ = Γ ++ Formula.rdiv B A :: Φ ++ Δ ∧
      LEwuzCutFree Φ A ∧ LEwuzCutFree (Γ ++ B :: Δ) .zero := by
  rcases rdivOrVar_elim hΨ hc with hEq | hR | ⟨_, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
    ⟨_, _, h⟩ | ⟨_, h⟩
  · rcases hΨ .zero (hEq ▸ by simp) with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  · exact hR
  all_goals cases h

private lemma rdivOrVar_rdiv {α : Type u} {Ψ : List (Formula α)} {B₀ A₀ : Formula α}
    (hΨ : ∀ X ∈ Ψ, (∃ B A, X = .rdiv B A) ∨ (∃ a, X = .var a))
    (hc : LEwuzCutFree Ψ (.rdiv B₀ A₀)) :
    (Ψ = [.rdiv B₀ A₀]) ∨ (∃ Γ Φ Δ B A, Ψ = Γ ++ Formula.rdiv B A :: Φ ++ Δ ∧
      LEwuzCutFree Φ A ∧ LEwuzCutFree (Γ ++ B :: Δ) (.rdiv B₀ A₀)) ∨
    LEwuzCutFree (Ψ ++ [A₀]) B₀ := by
  rcases rdivOrVar_elim hΨ hc with hEq | hR | ⟨_, _, h⟩ | ⟨_, _, h, h1⟩ | ⟨_, _, h, _⟩ |
    ⟨_, _, h⟩ | ⟨_, h⟩
  · exact Or.inl hEq
  · exact Or.inr (Or.inl hR)
  · cases h
  · cases h; exact Or.inr (Or.inr h1)
  all_goals cases h

private lemma rdivOrVar_var {α : Type u} {Ψ : List (Formula α)} {a₀ : α}
    (hΨ : ∀ X ∈ Ψ, (∃ B A, X = .rdiv B A) ∨ (∃ a, X = .var a))
    (hc : LEwuzCutFree Ψ (.var a₀)) :
    (Ψ = [.var a₀]) ∨ (∃ Γ Φ Δ B A, Ψ = Γ ++ Formula.rdiv B A :: Φ ++ Δ ∧
      LEwuzCutFree Φ A ∧ LEwuzCutFree (Γ ++ B :: Δ) (.var a₀)) := by
  rcases rdivOrVar_elim hΨ hc with hEq | hR | ⟨_, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
    ⟨_, _, h⟩ | ⟨_, h⟩
  · exact Or.inl hEq
  · exact Or.inr hR
  all_goals cases h

private lemma rdivOrVar_one {α : Type u} {Ψ : List (Formula α)}
    (hΨ : ∀ X ∈ Ψ, (∃ B A, X = .rdiv B A) ∨ (∃ a, X = .var a)) (hc : LEwuzCutFree Ψ .one) :
    (Ψ = []) ∨ (∃ Γ Φ Δ B A, Ψ = Γ ++ Formula.rdiv B A :: Φ ++ Δ ∧
      LEwuzCutFree Φ A ∧ LEwuzCutFree (Γ ++ B :: Δ) .one) := by
  rcases rdivOrVar_elim hΨ hc with hEq | hR | ⟨_, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
    ⟨_, _, h⟩ | ⟨hNil, _⟩
  · rcases hΨ .one (hEq ▸ by simp) with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  · exact Or.inr hR
  · cases h
  · cases h
  · cases h
  · cases h
  · exact Or.inl hNil

private lemma rdivOrVar_mul {α : Type u} {Ψ : List (Formula α)} {B₀ A₀ : Formula α}
    (hΨ : ∀ X ∈ Ψ, (∃ B A, X = .rdiv B A) ∨ (∃ a, X = .var a))
    (hc : LEwuzCutFree Ψ (.mul B₀ A₀)) :
    (∃ Γ Φ Δ B A, Ψ = Γ ++ Formula.rdiv B A :: Φ ++ Δ ∧
      LEwuzCutFree Φ A ∧ LEwuzCutFree (Γ ++ B :: Δ) (.mul B₀ A₀)) ∨
    (∃ Φ₁ Φ₂, Ψ = Φ₁ ++ Φ₂ ∧ LEwuzCutFree Φ₁ B₀ ∧ LEwuzCutFree Φ₂ A₀) := by
  rcases rdivOrVar_elim hΨ hc with hEq | hR | ⟨_, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, hM⟩ |
    ⟨_, _, h⟩ | ⟨_, h⟩
  · rcases hΨ (.mul B₀ A₀) (hEq ▸ by simp) with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  · exact Or.inl hR
  · cases h
  · cases h
  · cases h; exact Or.inr hM
  all_goals cases h

private lemma mem_nil_rdivOrVar {α : Type u} :
    ∀ X ∈ ([] : List (Formula α)), (∃ B A, X = .rdiv B A) ∨ (∃ a, X = .var a) :=
  fun _ h => absurd h List.not_mem_nil

private lemma mem_rdiv_rdivOrVar {α : Type u} (B A : Formula α) :
    ∀ X ∈ [Formula.rdiv B A], (∃ B' A', X = .rdiv B' A') ∨ (∃ a, X = .var a) := fun _ h =>
  Or.inl ⟨B, A, List.mem_singleton.mp h⟩

private lemma mem_rdiv_var_rdivOrVar {α : Type u} (B A : Formula α) (a : α) :
    ∀ X ∈ [Formula.rdiv B A, .var a], (∃ B' A', X = .rdiv B' A') ∨ (∃ a', X = .var a') := by
  intro X hX; rcases List.mem_cons.mp hX with rfl | hX
  · exact Or.inl ⟨B, A, rfl⟩
  · exact Or.inr ⟨a, List.mem_singleton.mp hX⟩

/-! ### Counterexamples to Weak Completeness under Standard Constants -/

/-- Counterexample sequent for $\mathbf{0}$:
$\mathbf{0} / (\mathbf{0} / p), \mathbf{0} / (\mathbf{0} / q) \to
(\mathbf{0} / (\mathbf{0} / q)) \cdot (\mathbf{0} / (\mathbf{0} / p))$. -/
def prop2_1Sequent {α : Type u} (p q : α) : Sequent (Formula α) :=
  ⟨[.rdiv .zero (.rdiv .zero (.var p)), .rdiv .zero (.rdiv .zero (.var q))],
    .mul (.rdiv .zero (.rdiv .zero (.var q))) (.rdiv .zero (.rdiv .zero (.var p)))⟩

lemma prop2_1Sequent_def {α : Type u} (p q : α) : prop2_1Sequent p q =
    ⟨[.rdiv .zero (.rdiv .zero (.var p)), .rdiv .zero (.rdiv .zero (.var q))],
      .mul (.rdiv .zero (.rdiv .zero (.var q))) (.rdiv .zero (.rdiv .zero (.var p)))⟩ := by
  rw [prop2_1Sequent]

private lemma sqRdiv_empty_sqRdiv_empty {W : Type w} (R : SetRel W W) :
    sqRdiv ∅ (sqRdiv ∅ R) = ∅ ∨ sqRdiv ∅ (sqRdiv ∅ R) = Set.univ := by
  by_cases h : ∀ z : W, ∃ w : W, (z, w) ∈ R
  · right; ext ⟨x, y⟩
    rw [sqRdiv_def, relRdiv_def]
    simp only [Set.mem_univ, true_and, sqRdiv_def, relRdiv_def,
      Set.mem_empty_iff_false, imp_false, iff_true]
    intro z hnot; obtain ⟨w, hw⟩ := h z; exact hnot w hw
  · left; ext ⟨x, y⟩
    rw [sqRdiv_def, relRdiv_def]
    simp only [Set.mem_univ, true_and, sqRdiv_def, relRdiv_def,
      Set.mem_empty_iff_false, imp_false, iff_false]
    exact fun hz => h fun z => by by_contra hnone; exact hz z fun w hw => hnone ⟨w, hw⟩

/-- Semantic validity of the $\mathbf{0}$-counterexample in every `FullFormulaSquareModel` with
standard $\mathbf{0}$. -/
theorem prop2_1Sequent_satisfied {α : Type u} {W : Type w} (M : FullFormulaSquareModel α W)
    (hZero : M.IsStdZero) (p q : α) : M.SatisfiesSequent (prop2_1Sequent p q) := by
  rw [FullFormulaSquareModel.satisfiesSequent_iff, prop2_1Sequent_def,
    FullFormulaSquareModel.isStdZero_iff] at *
  simp only [evalAntecedentSquare_cons, evalAntecedentSquare_nil, SetRel.comp_id,
    M.val_mul, M.val_rdiv, hZero]
  rcases sqRdiv_empty_sqRdiv_empty (M.val (.var p)) with hP | hP <;>
    rcases sqRdiv_empty_sqRdiv_empty (M.val (.var q)) with hQ | hQ <;>
    rw [hP, hQ] <;> simp

private lemma not_cutFree_nil_var {α : Type u} (a : α) : ¬ LEwuzCutFree [] (.var a) := by
  intro hc
  rcases rdivOrVar_var mem_nil_rdivOrVar hc with hEq | ⟨_, _, _, _, _, hΨ, _⟩
  · cases hEq
  · simp at hΨ

private lemma not_cutFree_vars_zero {α : Type u} {Φ : List (Formula α)}
    (hΦ : ∀ A ∈ Φ, ∃ a : α, A = .var a) : ¬ LEwuzCutFree Φ .zero := by
  intro hc
  rcases rdivOrVar_zero (fun X hX => Or.inr (hΦ X hX)) hc with ⟨_, _, _, B, A, hΨ, _⟩
  rcases hΦ (.rdiv B A) (hΨ ▸ by simp) with ⟨a, ha⟩; cases ha

private lemma not_cutFree_nil_rdiv_zero_var {α : Type u} (a : α) :
    ¬ LEwuzCutFree [] (.rdiv .zero (.var a)) := by
  intro hc
  rcases rdivOrVar_rdiv mem_nil_rdivOrVar hc with hEq | ⟨_, _, _, _, _, hΨ, _⟩ | hR
  · cases hEq
  · simp at hΨ
  · exact not_cutFree_vars_zero (fun A hA => ⟨a, List.mem_singleton.mp hA⟩) hR

private lemma not_cutFree_nil_rdiv_zero_rdiv {α : Type u} (a : α) :
    ¬ LEwuzCutFree [] (.rdiv .zero (.rdiv .zero (.var a))) := by
  intro hc
  rcases rdivOrVar_rdiv mem_nil_rdivOrVar hc with hEq | ⟨_, _, _, _, _, hΨ, _⟩ | hR
  · cases hEq
  · simp at hΨ
  · rcases rdivOrVar_zero (mem_rdiv_rdivOrVar _ _) hR with ⟨_, _, _, _, _, hΨ, h1, _⟩
    rcases eq_singleton_of_append_cons_append hΨ with ⟨rfl, hEq, rfl, rfl⟩
    cases hEq; exact not_cutFree_nil_var a h1

private lemma not_cutFree_rdiv_zero_var_pair {α : Type u} {p q : α} (hpq : p ≠ q) :
    ¬ LEwuzCutFree [.rdiv .zero (.var q)] (.rdiv .zero (.var p)) := by
  intro hc
  rcases rdivOrVar_rdiv (mem_rdiv_rdivOrVar _ _) hc with hEq | ⟨_, _, _, _, _, hΨ, h1, _⟩ | hR
  · simp only [List.cons.injEq, and_true] at hEq
    exact hpq (Formula.var.inj (Formula.rdiv.inj hEq).2).symm
  · rcases eq_singleton_of_append_cons_append hΨ with ⟨rfl, hEq, rfl, rfl⟩
    cases hEq; exact not_cutFree_nil_var q h1
  · rcases rdivOrVar_zero (mem_rdiv_var_rdivOrVar _ _ _) hR with ⟨_, _, _, _, _, hΨ, h1, _⟩
    rcases eq_pair_of_append_cons_append hΨ with
      ⟨rfl, hEq, rfl, _⟩ | ⟨rfl, hEq, rfl, rfl⟩ | ⟨rfl, hEq, _, _⟩
    · cases hEq; exact not_cutFree_nil_var q h1
    · cases hEq
      rcases rdivOrVar_var (fun _ hX => Or.inr ⟨p, List.mem_singleton.mp hX⟩) h1 with
        hEq' | ⟨_, _, _, _, _, hΨ', _⟩
      · exact hpq (Formula.var.inj (List.cons.inj hEq').1)
      · rcases eq_singleton_of_append_cons_append hΨ' with ⟨_, hBad, _⟩; cases hBad
    · cases hEq

private lemma not_cutFree_doubleRdiv_rdiv {α : Type u} (p q : α) :
    ¬ LEwuzCutFree [.rdiv .zero (.rdiv .zero (.var q))] (.rdiv .zero (.var p)) := by
  intro hc
  rcases rdivOrVar_rdiv (mem_rdiv_rdivOrVar _ _) hc with hEq | ⟨_, _, _, _, _, hΨ, h1, _⟩ | hR
  · simp at hEq
  · rcases eq_singleton_of_append_cons_append hΨ with ⟨rfl, hEq, rfl, rfl⟩
    cases hEq; exact not_cutFree_nil_rdiv_zero_var q h1
  · rcases rdivOrVar_zero (mem_rdiv_var_rdivOrVar _ _ _) hR with ⟨_, _, _, _, _, hΨ, h1, _⟩
    rcases eq_pair_of_append_cons_append hΨ with
      ⟨rfl, hEq, rfl, _⟩ | ⟨rfl, hEq, rfl, rfl⟩ | ⟨rfl, hEq, _, _⟩
    · cases hEq; exact not_cutFree_nil_rdiv_zero_var q h1
    · cases hEq
      rcases rdivOrVar_rdiv (fun _ hX => Or.inr ⟨p, List.mem_singleton.mp hX⟩) h1 with
        hEq' | ⟨_, _, _, _, _, hΨ', _⟩ | hR'
      · cases hEq'
      · rcases eq_singleton_of_append_cons_append hΨ' with ⟨_, hBad, _⟩; cases hBad
      · exact not_cutFree_vars_zero (fun A hA => by
          rcases List.mem_cons.mp hA with rfl | hA
          · exact ⟨p, rfl⟩
          · exact ⟨q, List.mem_singleton.mp hA⟩) hR'
    · cases hEq

private lemma not_cutFree_doubleRdiv_doubleRdiv {α : Type u} {p q : α} (hpq : p ≠ q) :
    ¬ LEwuzCutFree [.rdiv .zero (.rdiv .zero (.var p))]
      (.rdiv .zero (.rdiv .zero (.var q))) := by
  intro hc
  rcases rdivOrVar_rdiv (mem_rdiv_rdivOrVar _ _) hc with hEq | ⟨_, _, _, _, _, hΨ, h1, _⟩ | hR
  · simp only [List.cons.injEq, and_true] at hEq
    exact hpq (Formula.var.inj (Formula.rdiv.inj (Formula.rdiv.inj hEq).2).2)
  · rcases eq_singleton_of_append_cons_append hΨ with ⟨rfl, hEq, rfl, rfl⟩
    cases hEq; exact not_cutFree_nil_rdiv_zero_var p h1
  · have hMem : ∀ X ∈ [Formula.rdiv .zero (.rdiv .zero (.var p)), .rdiv .zero (.var q)],
        (∃ B A, X = .rdiv B A) ∨ (∃ a, X = .var a) := fun X hX =>
      Or.inl (by rcases List.mem_cons.mp hX with rfl | hX
                 · exact ⟨_, _, rfl⟩
                 · exact ⟨_, _, List.mem_singleton.mp hX⟩)
    rcases rdivOrVar_zero hMem hR with ⟨_, _, _, _, _, hΨ, h1, _⟩
    rcases eq_pair_of_append_cons_append hΨ with
      ⟨rfl, hEq, rfl, _⟩ | ⟨rfl, hEq, rfl, rfl⟩ | ⟨rfl, hEq, rfl, rfl⟩
    · cases hEq; exact not_cutFree_nil_rdiv_zero_var p h1
    · cases hEq; exact not_cutFree_rdiv_zero_var_pair hpq h1
    · cases hEq; exact not_cutFree_nil_var q h1

/-- Non-derivability of the $\mathbf{0}$-counterexample in $\mathbf{L}^\Lambda\wedge\mathbf{0}
\mathbf{1}$ for distinct variables `p ≠ q`. -/
theorem not_lewuzDeriv_prop2_1Sequent {α : Type u} {p q : α} (hpq : p ≠ q) :
    ¬ LEwuzDeriv ∅ (prop2_1Sequent p q).antecedent (prop2_1Sequent p q).succedent := by
  intro hd
  have hcf := hd.toCutFree
  rw [prop2_1Sequent_def] at hcf
  have hMem : ∀ X ∈ [Formula.rdiv .zero (.rdiv .zero (.var p)),
      .rdiv .zero (.rdiv .zero (.var q))], (∃ B A, X = .rdiv B A) ∨ (∃ a, X = .var a) := by
    intro X hX; rcases List.mem_cons.mp hX with rfl | hX
    · exact Or.inl ⟨_, _, rfl⟩
    · exact Or.inl ⟨_, _, List.mem_singleton.mp hX⟩
  rcases rdivOrVar_mul hMem hcf with ⟨_, _, _, _, _, hΨ, h1, _⟩ | ⟨Φ₁, Φ₂, hΨ, h1, h2⟩
  · rcases eq_pair_of_append_cons_append hΨ with
      ⟨rfl, hEq, rfl, _⟩ | ⟨rfl, hEq, rfl, rfl⟩ | ⟨rfl, hEq, rfl, rfl⟩
    · cases hEq; exact not_cutFree_nil_rdiv_zero_var p h1
    · cases hEq; exact not_cutFree_doubleRdiv_rdiv p q h1
    · cases hEq; exact not_cutFree_nil_rdiv_zero_var q h1
  · rcases Φ₁ with _ | ⟨x, _ | ⟨_, _⟩⟩
    · exact not_cutFree_nil_rdiv_zero_rdiv q h1
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hΨ
      rcases hΨ with ⟨rfl, rfl⟩; exact not_cutFree_doubleRdiv_doubleRdiv hpq h1
    · simp only [List.cons_append, List.cons.injEq] at hΨ
      have hΦ₂ : Φ₂ = [] := (List.append_eq_nil_iff.mp hΨ.2.2.symm).2
      rw [hΦ₂] at h2; exact not_cutFree_nil_rdiv_zero_rdiv p h2

/-- Proposition 2.1: for `p ≠ q`, `prop2_1Sequent p q` holds in every `FullFormulaSquareModel`
with `IsStdZero M`, yet is not derivable in $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$. -/
theorem prop_2_1 {α : Type u} {p q : α} (hpq : p ≠ q) :
    (∀ (W : Type w) (M : FullFormulaSquareModel α W), M.IsStdZero →
      M.SatisfiesSequent (prop2_1Sequent p q)) ∧
    ¬ LEwuzDeriv ∅ (prop2_1Sequent p q).antecedent (prop2_1Sequent p q).succedent :=
  ⟨fun _ M hZ => prop2_1Sequent_satisfied M hZ p q, not_lewuzDeriv_prop2_1Sequent hpq⟩

/-- Buszkowski 2006 counterexample sequent:
$\mathbf{1}/(p/p) \to (\mathbf{1}/(p/p)) \cdot (\mathbf{1}/(p/p))$. -/
def buszkowskiSequent {α : Type u} (p : α) : Sequent (Formula α) :=
  ⟨[.rdiv .one (.rdiv (.var p) (.var p))],
    .mul (.rdiv .one (.rdiv (.var p) (.var p))) (.rdiv .one (.rdiv (.var p) (.var p)))⟩

lemma buszkowskiSequent_def {α : Type u} (p : α) : buszkowskiSequent p =
    ⟨[.rdiv .one (.rdiv (.var p) (.var p))],
      .mul (.rdiv .one (.rdiv (.var p) (.var p))) (.rdiv .one (.rdiv (.var p) (.var p)))⟩ := by
  rw [buszkowskiSequent]

/-- Semantic validity of the Buszkowski sequent in every `FullFormulaSquareModel` with
standard $\mathbf{1}$. -/
theorem buszkowskiSequent_satisfied {α : Type u} {W : Type w} (M : FullFormulaSquareModel α W)
    (hOne : M.IsStdOne) (p : α) : M.SatisfiesSequent (buszkowskiSequent p) := by
  rw [FullFormulaSquareModel.satisfiesSequent_iff, buszkowskiSequent_def,
    FullFormulaSquareModel.isStdOne_iff] at *
  rintro ⟨x, y⟩ hxy
  simp only [evalAntecedentSquare_cons, evalAntecedentSquare_nil, SetRel.comp_id,
    M.val_rdiv, hOne] at hxy
  have hid : (x, y) ∈ SetRel.id := hxy.2 y (id_subset_sqRdiv_self (M.val (.var p)) rfl)
  cases hid; simp only [M.val_mul, M.val_rdiv, hOne]; exact ⟨x, hxy, hxy⟩

private lemma not_cutFree_nil_rdiv_one_rdiv {α : Type u} (p : α) :
    ¬ LEwuzCutFree [] (.rdiv .one (.rdiv (.var p) (.var p))) := by
  intro hc
  rcases rdivOrVar_rdiv mem_nil_rdivOrVar hc with hEq | ⟨_, _, _, _, _, hΨ, _⟩ | hR
  · cases hEq
  · simp at hΨ
  · rcases rdivOrVar_one (mem_rdiv_rdivOrVar _ _) hR with hNil | ⟨_, _, _, _, _, hΨ, h1, _⟩
    · cases hNil
    · rcases eq_singleton_of_append_cons_append hΨ with ⟨rfl, hEq, rfl, rfl⟩
      cases hEq; exact not_cutFree_nil_var p h1

/-- Non-derivability of the Buszkowski sequent in
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$. -/
theorem not_lewuzDeriv_buszkowski {α : Type u} (p : α) :
    ¬ LEwuzDeriv ∅ (buszkowskiSequent p).antecedent (buszkowskiSequent p).succedent := by
  intro hd
  have hcf := hd.toCutFree
  rw [buszkowskiSequent_def] at hcf
  rcases rdivOrVar_mul (mem_rdiv_rdivOrVar _ _) hcf with
    ⟨_, _, _, _, _, hΨ, _, h2⟩ | ⟨Φ₁, Φ₂, hΨ, h1, h2⟩
  · rcases eq_singleton_of_append_cons_append hΨ with ⟨rfl, hEq, rfl, rfl⟩
    cases hEq
    exact not_cutFree_nil_rdiv_one_rdiv p
      (LEwuzCutFree.invert_oneL (Γ := []) (Δ := []) h2).invert_mulR_nil.1
  · rcases eq_singleton_of_append hΨ with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact not_cutFree_nil_rdiv_one_rdiv p h1
    · exact not_cutFree_nil_rdiv_one_rdiv p h2

/-- Buszkowski 2006 counterexample to weak completeness under standard $\mathbf{1}$. -/
theorem buszkowski_counterexample {α : Type u} (p : α) :
    (∀ (W : Type w) (M : FullFormulaSquareModel α W), M.IsStdOne →
      M.SatisfiesSequent (buszkowskiSequent p)) ∧
    ¬ LEwuzDeriv ∅ (buszkowskiSequent p).antecedent (buszkowskiSequent p).succedent :=
  ⟨fun _ M hOne => buszkowskiSequent_satisfied M hOne p, not_lewuzDeriv_buszkowski p⟩

/-- Andréka–Mikulás 2011 counterexample sequent:
$\mathbf{1} \wedge p \wedge q \to (\mathbf{1} \wedge p) \cdot (\mathbf{1} \wedge q)$. -/
def andrekaMikulasSequent {α : Type u} (p q : α) : Sequent (Formula α) :=
  ⟨[.inter .one (.inter (.var p) (.var q))],
    .mul (.inter .one (.var p)) (.inter .one (.var q))⟩

lemma andrekaMikulasSequent_def {α : Type u} (p q : α) : andrekaMikulasSequent p q =
    ⟨[.inter .one (.inter (.var p) (.var q))],
      .mul (.inter .one (.var p)) (.inter .one (.var q))⟩ := by
  rw [andrekaMikulasSequent]

/-- Contraction instance of the Andréka–Mikulás sequent:
$\mathbf{1} \wedge p \to (\mathbf{1} \wedge p) \cdot (\mathbf{1} \wedge p)$. -/
def andrekaMikulasContractionSequent {α : Type u} (p : α) : Sequent (Formula α) :=
  ⟨[.inter .one (.var p)], .mul (.inter .one (.var p)) (.inter .one (.var p))⟩

lemma andrekaMikulasContractionSequent_def {α : Type u} (p : α) :
    andrekaMikulasContractionSequent p =
      ⟨[.inter .one (.var p)], .mul (.inter .one (.var p)) (.inter .one (.var p))⟩ := by
  rw [andrekaMikulasContractionSequent]

/-- Semantic validity of the Andréka–Mikulás sequent in every `FullFormulaSquareModel` with
standard $\mathbf{1}$. -/
theorem andrekaMikulasSequent_satisfied {α : Type u} {W : Type w} (M : FullFormulaSquareModel α W)
    (hOne : M.IsStdOne) (p q : α) : M.SatisfiesSequent (andrekaMikulasSequent p q) := by
  rw [FullFormulaSquareModel.satisfiesSequent_iff, andrekaMikulasSequent_def,
    FullFormulaSquareModel.isStdOne_iff] at *
  rintro ⟨x, y⟩ hxy
  simp only [evalAntecedentSquare_cons, evalAntecedentSquare_nil, SetRel.comp_id,
    M.val_inter, hOne, Set.mem_inter_iff, SetRel.mem_id] at hxy
  rcases hxy with ⟨rfl, hp, hq⟩; simp only [M.val_mul, M.val_inter, hOne]
  exact ⟨x, ⟨rfl, hp⟩, ⟨rfl, hq⟩⟩

/-- Semantic validity of the Andréka–Mikulás contraction sequent in every `FullFormulaSquareModel`
with standard $\mathbf{1}$. -/
theorem andrekaMikulasContractionSequent_satisfied {α : Type u} {W : Type w}
    (M : FullFormulaSquareModel α W) (hOne : M.IsStdOne) (p : α) :
    M.SatisfiesSequent (andrekaMikulasContractionSequent p) := by
  rw [FullFormulaSquareModel.satisfiesSequent_iff, andrekaMikulasContractionSequent_def,
    FullFormulaSquareModel.isStdOne_iff] at *
  rintro ⟨x, y⟩ hxy
  simp only [evalAntecedentSquare_cons, evalAntecedentSquare_nil, SetRel.comp_id,
    M.val_inter, hOne, Set.mem_inter_iff, SetRel.mem_id] at hxy
  rcases hxy with ⟨rfl, hp⟩; simp only [M.val_mul, M.val_inter, hOne]
  exact ⟨x, ⟨rfl, hp⟩, ⟨rfl, hp⟩⟩

end Papers.arxiv_2210_00654
