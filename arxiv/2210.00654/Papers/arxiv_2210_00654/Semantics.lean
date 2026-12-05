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

public import Mathlib.Basic.Rel
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2210_00654.Calculi

/-!
# Relational Semantics and Strong Soundness for Elementary Fragments

Formalizes under standard Lean axioms the relational semantics (Definitions 1.1–1.7) and strong
soundness proofs from Section 1 of Stepan L. Kuznetsov, *Relational Models for the Lambek Calculus
with Intersection and Constants*, `arXiv:2210.00654v1` (LMCS 19(4:32), 2023), together with the
non-conservativity witness $(p \backslash p) \backslash q \to q$ separating $\mathbf{L}^\Lambda$
from $\mathbf{L}$ and $\mathbf{L}\wedge$.

## Main declarations

- `relLdiv`, `relRdiv`, `sqLdiv`, `sqRdiv`: relativized and square relational division operations
  on `SetRel W W` (`rdiv` takes numerator first and denominator second).
- `RModel`, `SquareRModel`: relativized relational models $\mathcal{M} = (W, U, v)$ and square
  relational models ($U = W \times W$).
- `evalListNonempty`, `evalAntecedentSquare`, `RModel.SatisfiesSequent`,
  `SquareRModel.SatisfiesSequent`: antecedent composition and sequent truth.
- `SemanticallyEntails`, `IsStronglySound`, `IsStronglyComplete`, `IsWeaklySound`,
  `IsWeaklyComplete`, `llw_isStronglySound`, `ll_isStronglySound`, `lew_isStronglySound`,
  `le_isStronglySound`, `ledw_isStronglySound`: soundness/completeness predicates and strong
  soundness of $\mathbf{L}\wedge$, $\mathbf{L}$, $\mathbf{L}^\Lambda\wedge$, $\mathbf{L}^\Lambda$,
  and $\mathbf{L}^\Lambda_{\backslash,/}\wedge$.
- `leDeriv_ldiv_self_ldiv`, `not_llwDeriv_ldiv_self_ldiv`, `not_llDeriv_ldiv_self_ldiv`:
  non-conservativity of $\mathbf{L}^\Lambda$ over $\mathbf{L}$ and $\mathbf{L}\wedge$.

## Source correspondence

- Section 1 (`Rmod_unit_jour.tex` lines 239–295): non-conservativity of $\mathbf{L}^\Lambda$ over
  $\mathbf{L}$, Definitions 1.1–1.7, and strong soundness.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_00654

universe u v w

/-! ### Relational Semantics on `SetRel W W` -/

/-- Relativized left division $R \backslash_U S$. -/
@[expose, simp] def relLdiv {W : Type w} (U R S : SetRel W W) : SetRel W W :=
  {p ∈ U | ∀ x : W, (x, p.1) ∈ R → (x, p.2) ∈ S}

/-- Relativized right division $S /_U R$ (numerator `S` first, denominator `R` second). -/
@[expose, simp] def relRdiv {W : Type w} (U S R : SetRel W W) : SetRel W W :=
  {p ∈ U | ∀ z : W, (p.2, z) ∈ R → (p.1, z) ∈ S}

/-- Square left division $R \backslash S = R \backslash_{W \times W} S$. -/
@[expose, simp] def sqLdiv {W : Type w} (R S : SetRel W W) : SetRel W W := relLdiv Set.univ R S

/-- Square right division $S / R = S /_{W \times W} R$. -/
@[expose, simp] def sqRdiv {W : Type w} (S R : SetRel W W) : SetRel W W := relRdiv Set.univ S R

lemma relLdiv_def {W : Type w} (U R S : SetRel W W) :
    relLdiv U R S = {p ∈ U | ∀ x : W, (x, p.1) ∈ R → (x, p.2) ∈ S} := rfl
lemma relRdiv_def {W : Type w} (U S R : SetRel W W) :
    relRdiv U S R = {p ∈ U | ∀ z : W, (p.2, z) ∈ R → (p.1, z) ∈ S} := rfl
lemma sqLdiv_def {W : Type w} (R S : SetRel W W) : sqLdiv R S = relLdiv Set.univ R S := rfl
lemma sqRdiv_def {W : Type w} (S R : SetRel W W) : sqRdiv S R = relRdiv Set.univ S R := rfl
lemma relLdiv_subset {W : Type w} (U R S : SetRel W W) : relLdiv U R S ⊆ U := fun _ h => h.1
lemma relRdiv_subset {W : Type w} (U S R : SetRel W W) : relRdiv U S R ⊆ U := fun _ h => h.1

lemma comp_relLdiv_subset {W : Type w} (U R S : SetRel W W) :
    SetRel.comp R (relLdiv U R S) ⊆ S := by rintro ⟨x, z⟩ ⟨y, hxy, _, hyz⟩; exact hyz x hxy
lemma relRdiv_comp_subset {W : Type w} (U S R : SetRel W W) :
    SetRel.comp (relRdiv U S R) R ⊆ S := by rintro ⟨x, z⟩ ⟨y, ⟨_, hxy⟩, hyz⟩; exact hxy z hyz

/-- Relativized left residuation adjunction for $T \subseteq U$. -/
theorem comp_subset_iff_subset_relLdiv {W : Type w} {U R S T : SetRel W W} (hT : T ⊆ U) :
    SetRel.comp R T ⊆ S ↔ T ⊆ relLdiv U R S :=
  ⟨fun h ⟨_, _⟩ hyz => ⟨hT hyz, fun _ hxy => h ⟨_, hxy, hyz⟩⟩,
   fun h ⟨_, _⟩ ⟨_, hxy, hyz⟩ => (h hyz).2 _ hxy⟩

/-- Relativized right residuation adjunction for $T \subseteq U$. -/
theorem comp_subset_iff_subset_relRdiv {W : Type w} {U S R T : SetRel W W} (hT : T ⊆ U) :
    SetRel.comp T R ⊆ S ↔ T ⊆ relRdiv U S R :=
  ⟨fun h ⟨_, _⟩ hxy => ⟨hT hxy, fun _ hyz => h ⟨_, hxy, hyz⟩⟩,
   fun h ⟨_, _⟩ ⟨_, hxy, hyz⟩ => (h hxy).2 _ hyz⟩

lemma comp_sqLdiv_subset {W : Type w} (R S : SetRel W W) :
    SetRel.comp R (sqLdiv R S) ⊆ S := comp_relLdiv_subset Set.univ R S
lemma sqRdiv_comp_subset {W : Type w} (S R : SetRel W W) :
    SetRel.comp (sqRdiv S R) R ⊆ S := relRdiv_comp_subset Set.univ S R
theorem comp_subset_iff_subset_sqLdiv {W : Type w} {R S T : SetRel W W} :
    SetRel.comp R T ⊆ S ↔ T ⊆ sqLdiv R S := comp_subset_iff_subset_relLdiv (Set.subset_univ T)
theorem comp_subset_iff_subset_sqRdiv {W : Type w} {S R T : SetRel W W} :
    SetRel.comp T R ⊆ S ↔ T ⊆ sqRdiv S R := comp_subset_iff_subset_relRdiv (Set.subset_univ T)
lemma id_subset_sqLdiv_self {W : Type w} (R : SetRel W W) : SetRel.id ⊆ sqLdiv R R := by
  rw [← comp_subset_iff_subset_sqLdiv, SetRel.comp_id]
lemma id_subset_sqRdiv_self {W : Type w} (R : SetRel W W) : SetRel.id ⊆ sqRdiv R R := by
  rw [← comp_subset_iff_subset_sqRdiv, SetRel.id_comp]

/-! ### Relativized and Square Relational Models -/

/-- A relativized relational model $\mathcal{M} = (W, U, v)$ with non-empty `W`, transitive
`univRel` ($U$), and homomorphic valuation `val` into subrelations of `U`. -/
structure RModel (α : Type u) (W : Type w) : Type (max u w) where
  /-- Non-emptiness of `W`. -/ nonempty : Nonempty W
  /-- Transitive universal relation $U$. -/ univRel : SetRel W W
  /-- Transitivity of `univRel`. -/ isTrans_univRel : univRel.IsTrans
  /-- Formula valuation $v$. -/ val : ConstFreeFormula α → SetRel W W
  /-- $v(A) \subseteq U$. -/ val_subset : ∀ A : ConstFreeFormula α, val A ⊆ univRel
  val_mul : ∀ A B : ConstFreeFormula α, val (.mul A B) = SetRel.comp (val A) (val B)
  val_ldiv : ∀ A B : ConstFreeFormula α, val (.ldiv A B) = relLdiv univRel (val A) (val B)
  val_rdiv : ∀ B A : ConstFreeFormula α, val (.rdiv B A) = relRdiv univRel (val B) (val A)
  val_inter : ∀ A B : ConstFreeFormula α, val (.inter A B) = val A ∩ val B

namespace RModel

attribute [scoped simp, scoped grind =] val_mul val_ldiv val_rdiv val_inter

@[ext] lemma ext {α : Type u} {W : Type w} {M₁ M₂ : RModel α W}
    (hU : M₁.univRel = M₂.univRel) (hval : M₁.val = M₂.val) : M₁ = M₂ := by
  cases M₁; cases M₂; cases hU; cases hval; rfl

lemma ext_var {α : Type u} {W : Type w} {M₁ M₂ : RModel α W}
    (hU : M₁.univRel = M₂.univRel) (hvar : ∀ a : α, M₁.val (.var a) = M₂.val (.var a)) :
    M₁ = M₂ := by
  refine ext hU (funext fun A => ?_)
  induction A with
  | var a => exact hvar a | mul _ _ iA iB => simp [iA, iB]
  | ldiv _ _ iA iB => simp [hU, iA, iB] | rdiv _ _ iB iA => simp [hU, iB, iA]
  | inter _ _ iA iB => simp [iA, iB]

/-- Recursive evaluation of constant-free formulas from an atomic valuation. -/
@[simp] def evalAtom {α : Type u} {W : Type w} (U : SetRel W W) (v₀ : α → SetRel W W) :
    ConstFreeFormula α → SetRel W W
  | .var a => v₀ a | .mul A B => SetRel.comp (evalAtom U v₀ A) (evalAtom U v₀ B)
  | .ldiv A B => relLdiv U (evalAtom U v₀ A) (evalAtom U v₀ B)
  | .rdiv B A => relRdiv U (evalAtom U v₀ B) (evalAtom U v₀ A)
  | .inter A B => evalAtom U v₀ A ∩ evalAtom U v₀ B

lemma evalAtom_subset {α : Type u} {W : Type w} {U : SetRel W W} (hTrans : U.IsTrans)
    {v₀ : α → SetRel W W} (hv₀ : ∀ a, v₀ a ⊆ U) : ∀ A : ConstFreeFormula α, evalAtom U v₀ A ⊆ U
  | .var a => hv₀ a
  | .mul A B => (SetRel.comp_subset_comp (evalAtom_subset hTrans hv₀ A)
      (evalAtom_subset hTrans hv₀ B)).trans (@SetRel.comp_subset_self _ _ hTrans)
  | .ldiv _ _ => relLdiv_subset _ _ _ | .rdiv _ _ => relRdiv_subset _ _ _
  | .inter A _ => Set.inter_subset_left.trans (evalAtom_subset hTrans hv₀ A)

/-- Relativized R-model generated by an atomic valuation `v₀` into subrelations of `U`. -/
def ofAtomVal {α : Type u} {W : Type w} [Nonempty W] (U : SetRel W W) (hTrans : U.IsTrans)
    (v₀ : α → SetRel W W) (hv₀ : ∀ a : α, v₀ a ⊆ U) : RModel α W where
  nonempty := inferInstance; univRel := U; isTrans_univRel := hTrans; val := evalAtom U v₀
  val_subset := evalAtom_subset hTrans hv₀
  val_mul _ _ := rfl; val_ldiv _ _ := rfl; val_rdiv _ _ := rfl; val_inter _ _ := rfl

@[simp, grind =] lemma ofAtomVal_univRel {α : Type u} {W : Type w} [Nonempty W]
    (U : SetRel W W) (hTrans : U.IsTrans) (v₀ : α → SetRel W W) (hv₀ : ∀ a : α, v₀ a ⊆ U) :
    (ofAtomVal U hTrans v₀ hv₀).univRel = U := by rw [ofAtomVal]
@[simp, grind =] lemma ofAtomVal_val_var {α : Type u} {W : Type w} [Nonempty W]
    (U : SetRel W W) (hTrans : U.IsTrans) (v₀ : α → SetRel W W) (hv₀ : ∀ a : α, v₀ a ⊆ U)
    (a : α) : (ofAtomVal U hTrans v₀ hv₀).val (.var a) = v₀ a := by rw [ofAtomVal]; rfl

theorem exists_of_lambekVal {α : Type u} {W : Type w} [Nonempty W]
    (U : SetRel W W) (hTrans : U.IsTrans) (v : LambekFormula α → SetRel W W) (hv : ∀ A, v A ⊆ U)
    (hmul : ∀ A B, v (.mul A B) = SetRel.comp (v A) (v B))
    (hldiv : ∀ A B, v (.ldiv A B) = relLdiv U (v A) (v B))
    (hrdiv : ∀ B A, v (.rdiv B A) = relRdiv U (v B) (v A)) :
    ∃ M : RModel α W, M.univRel = U ∧
      ∀ A : LambekFormula α, M.val A.toConstFreeFormula = v A := by
  refine ⟨ofAtomVal U hTrans (fun a => v (.var a)) (fun a => hv (.var a)),
    ofAtomVal_univRel .., ?_⟩
  intro A; induction A with
  | var a => simp
  | mul _ _ i₁ i₂ => simp [hmul, i₁, i₂]
  | ldiv _ _ i₁ i₂ => simp [hldiv, i₁, i₂]
  | rdiv _ _ i₁ i₂ => simp [hrdiv, i₁, i₂]

/-- Predicate characterizing square R-models ($U = W \times W$). -/
@[expose] def IsSquare {α : Type u} {W : Type w} (M : RModel α W) : Prop := M.univRel = Set.univ
lemma isSquare_def {α : Type u} {W : Type w} (M : RModel α W) :
    M.IsSquare ↔ M.univRel = Set.univ := Iff.rfl
@[simp, grind =] lemma isSquare_iff {α : Type u} {W : Type w} (M : RModel α W) :
    M.IsSquare ↔ M.univRel = Set.univ := Iff.rfl

end RModel

/-- A square relational model $\mathcal{M} = (W, W \times W, v)$. -/
structure SquareRModel (α : Type u) (W : Type w) : Type (max u w) where
  /-- Non-emptiness of `W`. -/ nonempty : Nonempty W
  /-- Formula valuation $v$. -/ val : ConstFreeFormula α → SetRel W W
  val_mul : ∀ A B : ConstFreeFormula α, val (.mul A B) = SetRel.comp (val A) (val B)
  val_ldiv : ∀ A B : ConstFreeFormula α, val (.ldiv A B) = sqLdiv (val A) (val B)
  val_rdiv : ∀ B A : ConstFreeFormula α, val (.rdiv B A) = sqRdiv (val B) (val A)
  val_inter : ∀ A B : ConstFreeFormula α, val (.inter A B) = val A ∩ val B

namespace SquareRModel

attribute [scoped simp, scoped grind =] val_mul val_ldiv val_rdiv val_inter

@[ext] lemma ext {α : Type u} {W : Type w} {M₁ M₂ : SquareRModel α W}
    (hval : M₁.val = M₂.val) : M₁ = M₂ := by cases M₁; cases M₂; cases hval; rfl
lemma ext_var {α : Type u} {W : Type w} {M₁ M₂ : SquareRModel α W}
    (hvar : ∀ a : α, M₁.val (.var a) = M₂.val (.var a)) : M₁ = M₂ := by
  refine ext (funext fun A => ?_); induction A <;> simp [*]

/-- Views a `SquareRModel` as an `RModel` with `univRel = Set.univ`. -/
def toRModel {α : Type u} {W : Type w} (M : SquareRModel α W) : RModel α W where
  nonempty := M.nonempty; univRel := Set.univ; isTrans_univRel := SetRel.isTrans_univ
  val := M.val; val_subset _ := Set.subset_univ _
  val_mul := M.val_mul; val_ldiv := M.val_ldiv; val_rdiv := M.val_rdiv; val_inter := M.val_inter

@[simp, grind =] lemma toRModel_univRel {α : Type u} {W : Type w} (M : SquareRModel α W) :
    M.toRModel.univRel = Set.univ := by rw [toRModel]
@[simp, grind =] lemma toRModel_val {α : Type u} {W : Type w} (M : SquareRModel α W) :
    M.toRModel.val = M.val := by rw [toRModel]
lemma isSquare_toRModel {α : Type u} {W : Type w} (M : SquareRModel α W) :
    M.toRModel.IsSquare := by simp

/-- Packages a square `RModel` (`M.IsSquare`) as a `SquareRModel`. -/
def ofIsSquare {α : Type u} {W : Type w} (M : RModel α W) (hSq : M.IsSquare) :
    SquareRModel α W where
  nonempty := M.nonempty; val := M.val; val_mul := M.val_mul
  val_ldiv A B := by rw [M.val_ldiv, hSq, sqLdiv]
  val_rdiv B A := by rw [M.val_rdiv, hSq, sqRdiv]
  val_inter := M.val_inter

@[simp, grind =] lemma ofIsSquare_val {α : Type u} {W : Type w} (M : RModel α W)
    (hSq : M.IsSquare) : (ofIsSquare M hSq).val = M.val := by rw [ofIsSquare]

/-- Square R-model freely generated by an atomic valuation `v₀`. -/
def ofAtomVal {α : Type u} {W : Type w} [Nonempty W] (v₀ : α → SetRel W W) :
    SquareRModel α W where
  nonempty := inferInstance; val := RModel.evalAtom Set.univ v₀
  val_mul _ _ := rfl; val_ldiv _ _ := rfl; val_rdiv _ _ := rfl; val_inter _ _ := rfl

@[simp, grind =] lemma ofAtomVal_val_var {α : Type u} {W : Type w} [Nonempty W]
    (v₀ : α → SetRel W W) (a : α) : (ofAtomVal v₀).val (.var a) = v₀ a := by rw [ofAtomVal]; rfl

theorem exists_of_lambekVal {α : Type u} {W : Type w} [Nonempty W]
    (v : LambekFormula α → SetRel W W) (hmul : ∀ A B, v (.mul A B) = SetRel.comp (v A) (v B))
    (hldiv : ∀ A B, v (.ldiv A B) = sqLdiv (v A) (v B))
    (hrdiv : ∀ B A, v (.rdiv B A) = sqRdiv (v B) (v A)) :
    ∃ M : SquareRModel α W, ∀ A : LambekFormula α, M.val A.toConstFreeFormula = v A := by
  refine ⟨ofAtomVal (fun a => v (.var a)), ?_⟩
  intro A; induction A with
  | var a => simp
  | mul _ _ i₁ i₂ => simp [hmul, i₁, i₂]
  | ldiv _ _ i₁ i₂ => simp [hldiv, i₁, i₂]
  | rdiv _ _ i₁ i₂ => simp [hrdiv, i₁, i₂]

theorem exists_of_prodConstFreeVal {α : Type u} {W : Type w} [Nonempty W]
    (v : ProdConstFreeFormula α → SetRel W W)
    (hldiv : ∀ A B, v (.ldiv A B) = sqLdiv (v A) (v B))
    (hrdiv : ∀ B A, v (.rdiv B A) = sqRdiv (v B) (v A))
    (hinter : ∀ A B, v (.inter A B) = v A ∩ v B) :
    ∃ M : SquareRModel α W, ∀ A : ProdConstFreeFormula α, M.val A.toConstFreeFormula = v A := by
  refine ⟨ofAtomVal (fun a => v (.var a)), ?_⟩
  intro A; induction A with
  | var a => simp
  | ldiv _ _ i₁ i₂ => simp [hldiv, i₁, i₂]
  | rdiv _ _ i₁ i₂ => simp [hrdiv, i₁, i₂]
  | inter _ _ i₁ i₂ => simp [hinter, i₁, i₂]

end SquareRModel

/-! ### Antecedent Evaluation and Sequent Truth -/

/-- Relational composition of a non-empty list of formulas without `SetRel.id`. -/
@[simp] def evalListNonempty {F : Type u} {W : Type w} (f : F → SetRel W W) :
    (Φ : List F) → Φ ≠ [] → SetRel W W
  | [A], _ => f A
  | A :: B :: Φ, _ => SetRel.comp (f A) (evalListNonempty f (B :: Φ) (List.cons_ne_nil B Φ))

/-- Monoid-homomorphic list evaluation in `SetRel W W` (`[] ↦ SetRel.id`). -/
@[simp] def evalAntecedentSquare {F : Type u} {W : Type w} (f : F → SetRel W W) :
    List F → SetRel W W
  | [] => SetRel.id | A :: Φ => SetRel.comp (f A) (evalAntecedentSquare f Φ)

@[simp, grind =] lemma evalAntecedentSquare_append {F : Type u} {W : Type w}
    (f : F → SetRel W W) (Φ₁ Φ₂ : List F) : evalAntecedentSquare f (Φ₁ ++ Φ₂) =
      SetRel.comp (evalAntecedentSquare f Φ₁) (evalAntecedentSquare f Φ₂) := by
  induction Φ₁ with | nil => simp | cons A Φ₁ ih => simp [ih, SetRel.comp_assoc]
@[simp, grind =] lemma evalAntecedentSquare_map {F₁ : Type u} {F₂ : Type v} {W : Type w}
    (f : F₂ → SetRel W W) (g : F₁ → F₂) (Φ : List F₁) :
    evalAntecedentSquare f (Φ.map g) = evalAntecedentSquare (f ∘ g) Φ := by
  induction Φ with | nil => rfl | cons A Φ ih => simp [ih]

@[simp, grind =] theorem evalListNonempty_eq_evalAntecedentSquare {F : Type u} {W : Type w}
    (f : F → SetRel W W) : ∀ (Φ : List F) (hne : Φ ≠ []),
      evalListNonempty f Φ hne = evalAntecedentSquare f Φ
  | [], hne => absurd rfl hne | [A], _ => by simp
  | A :: B :: Φ, _ => by
      simp [evalListNonempty_eq_evalAntecedentSquare f (B :: Φ) (List.cons_ne_nil B Φ)]

theorem evalListNonempty_subset {F : Type u} {W : Type w} {U : SetRel W W} (hTrans : U.IsTrans)
    {f : F → SetRel W W} (hf : ∀ x, f x ⊆ U) :
    ∀ (Φ : List F) (hne : Φ ≠ []), evalListNonempty f Φ hne ⊆ U
  | [], hne => absurd rfl hne | [A], _ => hf A
  | A :: B :: Φ, _ => (SetRel.comp_subset_comp (hf A)
      (evalListNonempty_subset hTrans hf (B :: Φ) (List.cons_ne_nil B Φ))).trans
      (@SetRel.comp_subset_self _ _ hTrans)

/-- Truth of a non-empty-antecedent sequent in an `RModel α W`. -/
@[expose] def RModel.SatisfiesSequent {α : Type u} {W : Type w} (M : RModel α W)
    (s : Sequent (ConstFreeFormula α)) (hne : s.antecedent ≠ []) : Prop :=
  evalListNonempty M.val s.antecedent hne ⊆ M.val s.succedent
lemma RModel.satisfiesSequent_def {α : Type u} {W : Type w} (M : RModel α W)
    (s : Sequent (ConstFreeFormula α)) (hne : s.antecedent ≠ []) :
    M.SatisfiesSequent s hne ↔ evalListNonempty M.val s.antecedent hne ⊆ M.val s.succedent :=
  Iff.rfl
@[simp, grind =] lemma RModel.satisfiesSequent_iff_evalAntecedentSquare {α : Type u} {W : Type w}
    (M : RModel α W) (s : Sequent (ConstFreeFormula α)) (hne : s.antecedent ≠ []) :
    M.SatisfiesSequent s hne ↔ evalAntecedentSquare M.val s.antecedent ⊆ M.val s.succedent := by
  simp [RModel.SatisfiesSequent]

/-- Truth of a non-empty-antecedent Lambek sequent in an `RModel α W`. -/
@[expose] def RModel.SatisfiesLambekSequent {α : Type u} {W : Type w} (M : RModel α W)
    (s : Sequent (LambekFormula α)) (hne : s.antecedent ≠ []) : Prop :=
  M.SatisfiesSequent (s.map LambekFormula.toConstFreeFormula) (by simpa using hne)
@[simp, grind =] lemma RModel.satisfiesLambekSequent_iff {α : Type u} {W : Type w}
    (M : RModel α W) (s : Sequent (LambekFormula α)) (hne : s.antecedent ≠ []) :
    M.SatisfiesLambekSequent s hne ↔
      evalAntecedentSquare (M.val ∘ LambekFormula.toConstFreeFormula) s.antecedent ⊆
        M.val s.succedent.toConstFreeFormula := by simp [RModel.SatisfiesLambekSequent]

/-- Truth of a sequent in a `SquareRModel α W`. -/
@[expose] def SquareRModel.SatisfiesSequent {α : Type u} {W : Type w} (M : SquareRModel α W)
    (s : Sequent (ConstFreeFormula α)) : Prop :=
  evalAntecedentSquare M.val s.antecedent ⊆ M.val s.succedent
lemma SquareRModel.satisfiesSequent_def {α : Type u} {W : Type w} (M : SquareRModel α W)
    (s : Sequent (ConstFreeFormula α)) :
    M.SatisfiesSequent s ↔ evalAntecedentSquare M.val s.antecedent ⊆ M.val s.succedent := Iff.rfl
@[simp, grind =] lemma SquareRModel.satisfiesSequent_iff {α : Type u} {W : Type w}
    (M : SquareRModel α W) (s : Sequent (ConstFreeFormula α)) :
    M.SatisfiesSequent s ↔ evalAntecedentSquare M.val s.antecedent ⊆ M.val s.succedent := Iff.rfl
lemma SquareRModel.satisfiesSequent_empty {α : Type u} {W : Type w}
    (M : SquareRModel α W) (B : ConstFreeFormula α) :
    M.SatisfiesSequent ⟨[], B⟩ ↔ SetRel.id ⊆ M.val B := Iff.rfl
lemma SquareRModel.satisfiesSequent_nonempty {α : Type u} {W : Type w} (M : SquareRModel α W)
    (s : Sequent (ConstFreeFormula α)) (hne : s.antecedent ≠ []) :
    M.SatisfiesSequent s ↔ M.toRModel.SatisfiesSequent s hne := by
  simp [SquareRModel.SatisfiesSequent]

theorem SquareRModel.satisfiesSequent_curryLeft_iff {α : Type u} {W : Type w}
    (M : SquareRModel α W) (Φ : List (ConstFreeFormula α)) (B : ConstFreeFormula α) :
    M.SatisfiesSequent ⟨Φ, B⟩ ↔ M.SatisfiesSequent ⟨[], ConstFreeFormula.curryLeft Φ B⟩ := by
  induction Φ generalizing B with
  | nil => rfl
  | cons A Φ ih =>
    rw [ConstFreeFormula.curryLeft_cons, ← ih]; simp [comp_subset_iff_subset_sqLdiv]

/-- Truth of a pure Lambek sequent in a `SquareRModel α W`. -/
@[expose] def SquareRModel.SatisfiesLambekSequent {α : Type u} {W : Type w} (M : SquareRModel α W)
    (s : Sequent (LambekFormula α)) : Prop :=
  M.SatisfiesSequent (s.map LambekFormula.toConstFreeFormula)
@[simp, grind =] lemma SquareRModel.satisfiesLambekSequent_iff {α : Type u} {W : Type w}
    (M : SquareRModel α W) (s : Sequent (LambekFormula α)) :
    M.SatisfiesLambekSequent s ↔
      evalAntecedentSquare (M.val ∘ LambekFormula.toConstFreeFormula) s.antecedent ⊆
        M.val s.succedent.toConstFreeFormula := by simp [SquareRModel.SatisfiesLambekSequent]

/-- Truth of a product- and constant-free sequent in a `SquareRModel α W`. -/
@[expose] def SquareRModel.SatisfiesProdConstFreeSequent {α : Type u} {W : Type w}
    (M : SquareRModel α W) (s : Sequent (ProdConstFreeFormula α)) : Prop :=
  M.SatisfiesSequent (s.map ProdConstFreeFormula.toConstFreeFormula)
@[simp, grind =] lemma SquareRModel.satisfiesProdConstFreeSequent_iff {α : Type u} {W : Type w}
    (M : SquareRModel α W) (s : Sequent (ProdConstFreeFormula α)) :
    M.SatisfiesProdConstFreeSequent s ↔
      evalAntecedentSquare (M.val ∘ ProdConstFreeFormula.toConstFreeFormula) s.antecedent ⊆
        M.val s.succedent.toConstFreeFormula := by
  simp [SquareRModel.SatisfiesProdConstFreeSequent]

/-! ### Semantic Entailment and Strong / Weak Soundness and Completeness -/

/-- Semantic entailment $\mathcal{H} \vDash_{\mathcal{K}} s$ on model class `K`. -/
@[expose] def SemanticallyEntails {Mod : Type v} {S : Type w}
    (K : Set Mod) (sat : Mod → S → Prop) (H : Set S) (s : S) : Prop :=
  ∀ M ∈ K, (∀ h ∈ H, sat M h) → sat M s
lemma semanticallyEntails_def {Mod : Type v} {S : Type w}
    (K : Set Mod) (sat : Mod → S → Prop) (H : Set S) (s : S) :
    SemanticallyEntails K sat H s ↔ ∀ M ∈ K, (∀ h ∈ H, sat M h) → sat M s := Iff.rfl
@[simp, grind =] lemma semanticallyEntails_iff {Mod : Type v} {S : Type w}
    (K : Set Mod) (sat : Mod → S → Prop) (H : Set S) (s : S) :
    SemanticallyEntails K sat H s ↔ ∀ M ∈ K, (∀ h ∈ H, sat M h) → sat M s := Iff.rfl

/-- Strong soundness of `deriv` w.r.t. `(K, sat)`. -/
@[expose] def IsStronglySound {Mod : Type v} {S : Type w}
    (K : Set Mod) (sat : Mod → S → Prop) (deriv : Set S → S → Prop) : Prop :=
  ∀ (H : Set S) (s : S), deriv H s → SemanticallyEntails K sat H s
lemma isStronglySound_def {Mod : Type v} {S : Type w}
    (K : Set Mod) (sat : Mod → S → Prop) (deriv : Set S → S → Prop) :
    IsStronglySound K sat deriv ↔
      ∀ (H : Set S) (s : S), deriv H s → SemanticallyEntails K sat H s := Iff.rfl
@[simp, grind =] lemma isStronglySound_iff {Mod : Type v} {S : Type w}
    (K : Set Mod) (sat : Mod → S → Prop) (deriv : Set S → S → Prop) :
    IsStronglySound K sat deriv ↔
      ∀ (H : Set S) (s : S), deriv H s → ∀ M ∈ K, (∀ h ∈ H, sat M h) → sat M s := Iff.rfl

/-- Strong completeness of `deriv` w.r.t. `(K, sat)`. -/
@[expose] def IsStronglyComplete {Mod : Type v} {S : Type w}
    (K : Set Mod) (sat : Mod → S → Prop) (deriv : Set S → S → Prop) : Prop :=
  ∀ (H : Set S) (s : S), SemanticallyEntails K sat H s → deriv H s
lemma isStronglyComplete_def {Mod : Type v} {S : Type w}
    (K : Set Mod) (sat : Mod → S → Prop) (deriv : Set S → S → Prop) :
    IsStronglyComplete K sat deriv ↔
      ∀ (H : Set S) (s : S), SemanticallyEntails K sat H s → deriv H s := Iff.rfl
@[simp, grind =] lemma isStronglyComplete_iff {Mod : Type v} {S : Type w}
    (K : Set Mod) (sat : Mod → S → Prop) (deriv : Set S → S → Prop) :
    IsStronglyComplete K sat deriv ↔
      ∀ (H : Set S) (s : S), (∀ M ∈ K, (∀ h ∈ H, sat M h) → sat M s) → deriv H s := Iff.rfl

/-- Weak soundness of `deriv` w.r.t. `(K, sat)`. -/
@[expose] def IsWeaklySound {Mod : Type v} {S : Type w}
    (K : Set Mod) (sat : Mod → S → Prop) (deriv : Set S → S → Prop) : Prop :=
  ∀ s : S, deriv ∅ s → SemanticallyEntails K sat ∅ s
lemma isWeaklySound_def {Mod : Type v} {S : Type w}
    (K : Set Mod) (sat : Mod → S → Prop) (deriv : Set S → S → Prop) :
    IsWeaklySound K sat deriv ↔ ∀ s : S, deriv ∅ s → SemanticallyEntails K sat ∅ s := Iff.rfl
@[simp, grind =] lemma isWeaklySound_iff {Mod : Type v} {S : Type w}
    (K : Set Mod) (sat : Mod → S → Prop) (deriv : Set S → S → Prop) :
    IsWeaklySound K sat deriv ↔ ∀ s : S, deriv ∅ s → ∀ M ∈ K, sat M s := by
  simp [IsWeaklySound]

/-- Weak completeness of `deriv` w.r.t. `(K, sat)`. -/
@[expose] def IsWeaklyComplete {Mod : Type v} {S : Type w}
    (K : Set Mod) (sat : Mod → S → Prop) (deriv : Set S → S → Prop) : Prop :=
  ∀ s : S, SemanticallyEntails K sat ∅ s → deriv ∅ s
lemma isWeaklyComplete_def {Mod : Type v} {S : Type w}
    (K : Set Mod) (sat : Mod → S → Prop) (deriv : Set S → S → Prop) :
    IsWeaklyComplete K sat deriv ↔ ∀ s : S, SemanticallyEntails K sat ∅ s → deriv ∅ s := Iff.rfl
@[simp, grind =] lemma isWeaklyComplete_iff {Mod : Type v} {S : Type w}
    (K : Set Mod) (sat : Mod → S → Prop) (deriv : Set S → S → Prop) :
    IsWeaklyComplete K sat deriv ↔ ∀ s : S, (∀ M ∈ K, sat M s) → deriv ∅ s := by
  simp [IsWeaklyComplete]

theorem IsStronglySound.isWeaklySound {Mod : Type v} {S : Type w}
    {K : Set Mod} {sat : Mod → S → Prop} {deriv : Set S → S → Prop}
    (h : IsStronglySound K sat deriv) : IsWeaklySound K sat deriv := fun s hd => h ∅ s hd
theorem IsStronglyComplete.isWeaklyComplete {Mod : Type v} {S : Type w}
    {K : Set Mod} {sat : Mod → S → Prop} {deriv : Set S → S → Prop}
    (h : IsStronglyComplete K sat deriv) : IsWeaklyComplete K sat deriv := fun s hv => h ∅ s hv

/-- Semantic entailment for $\mathbf{L}\wedge$ over all relativized R-models. -/
@[expose] def LLwSemanticallyEntails {α : Type u}
    (H : Set (NonemptySequent (ConstFreeFormula α)))
    (s : NonemptySequent (ConstFreeFormula α)) : Prop :=
  SemanticallyEntails (Mod := Σ W : Type u, RModel α W) Set.univ
    (fun M t => M.2.SatisfiesSequent t.1 t.2) H s
@[simp, grind =] lemma llwSemanticallyEntails_iff {α : Type u}
    (H : Set (NonemptySequent (ConstFreeFormula α))) (s : NonemptySequent (ConstFreeFormula α)) :
    LLwSemanticallyEntails H s ↔ ∀ (W : Type u) (M : RModel α W),
      (∀ h ∈ H, M.SatisfiesSequent h.1 h.2) → M.SatisfiesSequent s.1 s.2 := by
  simp [LLwSemanticallyEntails, Sigma.forall]

/-- Strong soundness of $\mathbf{L}\wedge$ w.r.t. all relativized R-models. -/
@[expose] def LLwIsStronglySound (α : Type u) : Prop :=
  IsStronglySound (Mod := Σ W : Type u, RModel α W) Set.univ
    (fun M (t : NonemptySequent (ConstFreeFormula α)) => M.2.SatisfiesSequent t.1 t.2)
    (fun H s => LLwDeriv (Subtype.val '' H) s.1.antecedent s.1.succedent)
/-- Strong completeness of $\mathbf{L}\wedge$ w.r.t. all relativized R-models. -/
@[expose] def LLwIsStronglyComplete (α : Type u) : Prop :=
  IsStronglyComplete (Mod := Σ W : Type u, RModel α W) Set.univ
    (fun M (t : NonemptySequent (ConstFreeFormula α)) => M.2.SatisfiesSequent t.1 t.2)
    (fun H s => LLwDeriv (Subtype.val '' H) s.1.antecedent s.1.succedent)

theorem llwIsStronglyComplete_iff (α : Type u) :
    LLwIsStronglyComplete α ↔
      ∀ (H : Set (Sequent (ConstFreeFormula α))) (hH : ∀ h ∈ H, h.antecedent ≠ [])
        (s : Sequent (ConstFreeFormula α)) (hs : s.antecedent ≠ []),
        (∀ (W : Type u) (M : RModel α W),
          (∀ h : H, M.SatisfiesSequent h.1 (hH h.1 h.2)) → M.SatisfiesSequent s hs) →
        LLwDeriv H s.antecedent s.succedent := by
  rw [LLwIsStronglyComplete, isStronglyComplete_iff]; constructor
  · intro h H hH s hs hsem
    let H₀ : Set (NonemptySequent (ConstFreeFormula α)) := { t | t.1 ∈ H }
    have hEq : Subtype.val '' H₀ = H := by
      ext t; simp only [Set.mem_image, H₀, Set.mem_ofPred_eq]
      exact ⟨by rintro ⟨⟨t', _⟩, ht', rfl⟩; exact ht', fun ht => ⟨⟨t, hH t ht⟩, ht, rfl⟩⟩
    rw [← hEq]; exact h H₀ ⟨s, hs⟩ fun ⟨W, M⟩ _ hM => hsem W M fun ⟨t, ht⟩ => hM ⟨t, hH t ht⟩ ht
  · intro h H₀ s hsem; refine h (Subtype.val '' H₀) ?_ s.1 s.2 ?_
    · rintro _ ⟨t, _, rfl⟩; exact t.2
    · intro W M hM; exact hsem ⟨W, M⟩ (Set.mem_univ _) fun t ht => hM ⟨t.1, ⟨t, ht, rfl⟩⟩

/-- Semantic entailment for $\mathbf{L}$ over all relativized R-models. -/
@[expose] def LLSemanticallyEntails {α : Type u} (H : Set (NonemptySequent (LambekFormula α)))
    (s : NonemptySequent (LambekFormula α)) : Prop :=
  SemanticallyEntails (Mod := Σ W : Type u, RModel α W) Set.univ
    (fun M t => M.2.SatisfiesLambekSequent t.1 t.2) H s
/-- Strong soundness of $\mathbf{L}$ w.r.t. all relativized R-models. -/
@[expose] def LLIsStronglySound (α : Type u) : Prop :=
  IsStronglySound (Mod := Σ W : Type u, RModel α W) Set.univ
    (fun M (t : NonemptySequent (LambekFormula α)) => M.2.SatisfiesLambekSequent t.1 t.2)
    (fun H s => LLDeriv (Subtype.val '' H) s.1.antecedent s.1.succedent)
/-- Strong completeness of $\mathbf{L}$ w.r.t. all relativized R-models. -/
@[expose] def LLIsStronglyComplete (α : Type u) : Prop :=
  IsStronglyComplete (Mod := Σ W : Type u, RModel α W) Set.univ
    (fun M (t : NonemptySequent (LambekFormula α)) => M.2.SatisfiesLambekSequent t.1 t.2)
    (fun H s => LLDeriv (Subtype.val '' H) s.1.antecedent s.1.succedent)

/-- Semantic entailment for $\mathbf{L}^\Lambda\wedge$ over all square R-models. -/
@[expose] def SquareSemanticallyEntails {α : Type u}
    (H : Set (Sequent (ConstFreeFormula α))) (s : Sequent (ConstFreeFormula α)) : Prop :=
  SemanticallyEntails (Mod := Σ W : Type u, SquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesSequent t) H s
@[simp, grind =] lemma squareSemanticallyEntails_iff {α : Type u}
    (H : Set (Sequent (ConstFreeFormula α))) (s : Sequent (ConstFreeFormula α)) :
    SquareSemanticallyEntails H s ↔ ∀ (W : Type u) (M : SquareRModel α W),
      (∀ h ∈ H, M.SatisfiesSequent h) → M.SatisfiesSequent s := by
  simp [SquareSemanticallyEntails, Sigma.forall]

/-- Strong soundness of $\mathbf{L}^\Lambda\wedge$ w.r.t. square R-models. -/
@[expose] def LEwIsStronglySound (α : Type u) : Prop :=
  IsStronglySound (Mod := Σ W : Type u, SquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesSequent t) (fun H s => LEwDeriv H s.antecedent s.succedent)
/-- Strong completeness of $\mathbf{L}^\Lambda\wedge$ w.r.t. square R-models. -/
@[expose] def LEwIsStronglyComplete (α : Type u) : Prop :=
  IsStronglyComplete (Mod := Σ W : Type u, SquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesSequent t) (fun H s => LEwDeriv H s.antecedent s.succedent)
/-- Weak soundness of $\mathbf{L}^\Lambda\wedge$ w.r.t. square R-models. -/
@[expose] def LEwIsWeaklySound (α : Type u) : Prop :=
  IsWeaklySound (Mod := Σ W : Type u, SquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesSequent t) (fun H s => LEwDeriv H s.antecedent s.succedent)
/-- Weak completeness of $\mathbf{L}^\Lambda\wedge$ w.r.t. square R-models. -/
@[expose] def LEwIsWeaklyComplete (α : Type u) : Prop :=
  IsWeaklyComplete (Mod := Σ W : Type u, SquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesSequent t) (fun H s => LEwDeriv H s.antecedent s.succedent)

/-- Semantic entailment for $\mathbf{L}^\Lambda$ over all square R-models. -/
@[expose] def LESemanticallyEntails {α : Type u}
    (H : Set (Sequent (LambekFormula α))) (s : Sequent (LambekFormula α)) : Prop :=
  SemanticallyEntails (Mod := Σ W : Type u, SquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesLambekSequent t) H s
@[simp, grind =] lemma leSemanticallyEntails_iff {α : Type u}
    (H : Set (Sequent (LambekFormula α))) (s : Sequent (LambekFormula α)) :
    LESemanticallyEntails H s ↔ ∀ (W : Type u) (M : SquareRModel α W),
      (∀ h ∈ H, M.SatisfiesLambekSequent h) → M.SatisfiesLambekSequent s := by
  simp [LESemanticallyEntails, Sigma.forall]
/-- Strong soundness of $\mathbf{L}^\Lambda$ w.r.t. square R-models. -/
@[expose] def LEIsStronglySound (α : Type u) : Prop :=
  IsStronglySound (Mod := Σ W : Type u, SquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesLambekSequent t) (fun H s => LEDeriv H s.antecedent s.succedent)
/-- Strong completeness of $\mathbf{L}^\Lambda$ w.r.t. square R-models. -/
@[expose] def LEIsStronglyComplete (α : Type u) : Prop :=
  IsStronglyComplete (Mod := Σ W : Type u, SquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesLambekSequent t) (fun H s => LEDeriv H s.antecedent s.succedent)

/-- Semantic entailment for $\mathbf{L}^\Lambda_{\backslash,/}\wedge$ over square R-models. -/
@[expose] def LEDwSemanticallyEntails {α : Type u}
    (H : Set (Sequent (ProdConstFreeFormula α))) (s : Sequent (ProdConstFreeFormula α)) : Prop :=
  SemanticallyEntails (Mod := Σ W : Type u, SquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesProdConstFreeSequent t) H s
@[simp, grind =] lemma ledwSemanticallyEntails_iff {α : Type u}
    (H : Set (Sequent (ProdConstFreeFormula α))) (s : Sequent (ProdConstFreeFormula α)) :
    LEDwSemanticallyEntails H s ↔ ∀ (W : Type u) (M : SquareRModel α W),
      (∀ h ∈ H, M.SatisfiesProdConstFreeSequent h) → M.SatisfiesProdConstFreeSequent s := by
  simp [LEDwSemanticallyEntails, Sigma.forall]
/-- Strong soundness of $\mathbf{L}^\Lambda_{\backslash,/}\wedge$ w.r.t. square R-models. -/
@[expose] def LEDwIsStronglySound (α : Type u) : Prop :=
  IsStronglySound (Mod := Σ W : Type u, SquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesProdConstFreeSequent t)
    (fun H s => LEDwDeriv H s.antecedent s.succedent)
/-- Strong completeness of $\mathbf{L}^\Lambda_{\backslash,/}\wedge$ w.r.t. square R-models. -/
@[expose] def LEDwIsStronglyComplete (α : Type u) : Prop :=
  IsStronglyComplete (Mod := Σ W : Type u, SquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesProdConstFreeSequent t)
    (fun H s => LEDwDeriv H s.antecedent s.succedent)

/-! ### Strong Soundness Proofs and Non-Conservativity of $\mathbf{L}^\Lambda$ over $\mathbf{L}$ -/

open RModel in
/-- Universe-polymorphic strong soundness of `LLwDeriv` for any relativized R-model `M`. -/
theorem LLwDeriv.sound {α : Type u} {W : Type w} (M : RModel α W)
    {H : Set (Sequent (ConstFreeFormula α))} (hH : ∀ s ∈ H, s.antecedent ≠ [])
    (hSat : ∀ s : H, M.SatisfiesSequent s.1 (hH s.1 s.2))
    {Φ : List (ConstFreeFormula α)} {B : ConstFreeFormula α} (hd : LLwDeriv H Φ B) :
    M.SatisfiesSequent ⟨Φ, B⟩ (hd.antecedent_ne_nil hH) := by
  rw [RModel.satisfiesSequent_iff_evalAntecedentSquare]
  induction hd with
  | @hyp s hs => exact (M.satisfiesSequent_iff_evalAntecedentSquare s (hH s hs)).mp (hSat ⟨s, hs⟩)
  | axId A => simp
  | cut _ _ ih₁ ih₂ =>
    simp only [evalAntecedentSquare, evalAntecedentSquare_append] at ih₂ ⊢; rw [SetRel.comp_assoc]
    exact (SetRel.comp_subset_comp_right (SetRel.comp_subset_comp_left ih₁)).trans ih₂
  | @ldivL Γ Φ Δ A B C _ _ ih₁ ih₂ =>
    simp only [evalAntecedentSquare, evalAntecedentSquare_append, RModel.val_ldiv] at ih₂ ⊢
    rw [SetRel.comp_assoc]
    exact (SetRel.comp_subset_comp_right <| by
      rw [← SetRel.comp_assoc]
      exact SetRel.comp_subset_comp_left ((SetRel.comp_subset_comp_left ih₁).trans
        (comp_relLdiv_subset M.univRel (M.val A) (M.val B)))).trans ih₂
  | @ldivR Φ A B hne _ ih =>
    simp only [evalAntecedentSquare] at ih; rw [RModel.val_ldiv]
    rw [← evalListNonempty_eq_evalAntecedentSquare M.val Φ hne] at ih ⊢
    exact (comp_subset_iff_subset_relLdiv
      (evalListNonempty_subset M.isTrans_univRel M.val_subset Φ hne)).mp ih
  | mulL _ ih => simpa [SetRel.comp_assoc] using ih
  | @rdivL Γ Φ Δ A B C _ _ ih₁ ih₂ =>
    simp only [evalAntecedentSquare, evalAntecedentSquare_append, RModel.val_rdiv] at ih₂ ⊢
    rw [SetRel.comp_assoc, SetRel.comp_assoc]
    exact (SetRel.comp_subset_comp_right <| by
      rw [← SetRel.comp_assoc]
      exact SetRel.comp_subset_comp_left ((SetRel.comp_subset_comp_right ih₁).trans
        (relRdiv_comp_subset M.univRel (M.val B) (M.val A)))).trans ih₂
  | @rdivR Φ A B hne _ ih =>
    simp only [evalAntecedentSquare, evalAntecedentSquare_append, SetRel.comp_id] at ih
    rw [RModel.val_rdiv]; rw [← evalListNonempty_eq_evalAntecedentSquare M.val Φ hne] at ih ⊢
    exact (comp_subset_iff_subset_relRdiv
      (evalListNonempty_subset M.isTrans_univRel M.val_subset Φ hne)).mp ih
  | mulR _ _ ih₁ ih₂ => simpa using SetRel.comp_subset_comp ih₁ ih₂
  | interL1 _ ih =>
    simp only [evalAntecedentSquare, evalAntecedentSquare_append, RModel.val_inter] at ih ⊢
    exact (SetRel.comp_subset_comp_right (SetRel.comp_subset_comp_left Set.inter_subset_left)).trans
      ih
  | interL2 _ ih =>
    simp only [evalAntecedentSquare, evalAntecedentSquare_append, RModel.val_inter] at ih ⊢
    exact (SetRel.comp_subset_comp_right
      (SetRel.comp_subset_comp_left Set.inter_subset_right)).trans ih
  | interR _ _ ih₁ ih₂ => simpa using Set.subset_inter ih₁ ih₂

/-- Universe-polymorphic strong soundness of `LLDeriv` for any relativized R-model `M`. -/
theorem LLDeriv.sound {α : Type u} {W : Type w} (M : RModel α W)
    {H : Set (Sequent (LambekFormula α))} (hH : ∀ s ∈ H, s.antecedent ≠ [])
    (hSat : ∀ s : H, M.SatisfiesLambekSequent s.1 (hH s.1 s.2))
    {Φ : List (LambekFormula α)} {B : LambekFormula α} (hd : LLDeriv H Φ B) :
    M.SatisfiesLambekSequent ⟨Φ, B⟩ (hd.antecedent_ne_nil hH) := by
  have hH' : ∀ s ∈ Sequent.map LambekFormula.toConstFreeFormula '' H, s.antecedent ≠ [] := by
    rintro _ ⟨s, hs, rfl⟩; simpa using hH s hs
  exact hd.toLLwDeriv.sound M hH' (fun ⟨_, ⟨s, hs, rfl⟩⟩ => hSat ⟨s, hs⟩)

open SquareRModel in
/-- Universe-polymorphic strong soundness of `LEwDeriv` for any square R-model `M`. -/
theorem LEwDeriv.sound {α : Type u} {W : Type w} (M : SquareRModel α W)
    {H : Set (Sequent (ConstFreeFormula α))} (hSat : ∀ s ∈ H, M.SatisfiesSequent s)
    {Φ : List (ConstFreeFormula α)} {B : ConstFreeFormula α} (hd : LEwDeriv H Φ B) :
    M.SatisfiesSequent ⟨Φ, B⟩ := by
  rw [SquareRModel.satisfiesSequent_iff]
  induction hd with
  | hyp hs => exact hSat _ hs
  | axId A => simp
  | cut _ _ ih₁ ih₂ =>
    simp only [evalAntecedentSquare, evalAntecedentSquare_append] at ih₂ ⊢; rw [SetRel.comp_assoc]
    exact (SetRel.comp_subset_comp_right (SetRel.comp_subset_comp_left ih₁)).trans ih₂
  | @ldivL Γ Φ Δ A B C _ _ ih₁ ih₂ =>
    simp only [evalAntecedentSquare, evalAntecedentSquare_append, SquareRModel.val_ldiv] at ih₂ ⊢
    rw [SetRel.comp_assoc]
    exact (SetRel.comp_subset_comp_right <| by
      rw [← SetRel.comp_assoc]
      exact SetRel.comp_subset_comp_left
        ((SetRel.comp_subset_comp_left ih₁).trans (comp_sqLdiv_subset (M.val A) (M.val B)))).trans
      ih₂
  | ldivR _ ih =>
    simp only [evalAntecedentSquare] at ih; rw [SquareRModel.val_ldiv]
    exact comp_subset_iff_subset_sqLdiv.mp ih
  | mulL _ ih => simpa [SetRel.comp_assoc] using ih
  | @rdivL Γ Φ Δ A B C _ _ ih₁ ih₂ =>
    simp only [evalAntecedentSquare, evalAntecedentSquare_append, SquareRModel.val_rdiv] at ih₂ ⊢
    rw [SetRel.comp_assoc, SetRel.comp_assoc]
    exact (SetRel.comp_subset_comp_right <| by
      rw [← SetRel.comp_assoc]
      exact SetRel.comp_subset_comp_left
        ((SetRel.comp_subset_comp_right ih₁).trans (sqRdiv_comp_subset (M.val B) (M.val A)))).trans
      ih₂
  | rdivR _ ih =>
    simp only [evalAntecedentSquare, evalAntecedentSquare_append, SetRel.comp_id] at ih
    rw [SquareRModel.val_rdiv]; exact comp_subset_iff_subset_sqRdiv.mp ih
  | mulR _ _ ih₁ ih₂ => simpa using SetRel.comp_subset_comp ih₁ ih₂
  | interL1 _ ih =>
    simp only [evalAntecedentSquare, evalAntecedentSquare_append, SquareRModel.val_inter] at ih ⊢
    exact (SetRel.comp_subset_comp_right (SetRel.comp_subset_comp_left Set.inter_subset_left)).trans
      ih
  | interL2 _ ih =>
    simp only [evalAntecedentSquare, evalAntecedentSquare_append, SquareRModel.val_inter] at ih ⊢
    exact (SetRel.comp_subset_comp_right
      (SetRel.comp_subset_comp_left Set.inter_subset_right)).trans ih
  | interR _ _ ih₁ ih₂ => simpa using Set.subset_inter ih₁ ih₂

/-- Universe-polymorphic strong soundness of `LEDeriv` for any square R-model `M`. -/
theorem LEDeriv.sound {α : Type u} {W : Type w} (M : SquareRModel α W)
    {H : Set (Sequent (LambekFormula α))} (hSat : ∀ s ∈ H, M.SatisfiesLambekSequent s)
    {Φ : List (LambekFormula α)} {B : LambekFormula α} (hd : LEDeriv H Φ B) :
    M.SatisfiesLambekSequent ⟨Φ, B⟩ := by
  refine hd.toLEwDeriv.sound M ?_; rintro _ ⟨s, hs, rfl⟩; exact hSat s hs

/-- Universe-polymorphic strong soundness of `LEDwDeriv` for any square R-model `M`. -/
theorem LEDwDeriv.sound {α : Type u} {W : Type w} (M : SquareRModel α W)
    {H : Set (Sequent (ProdConstFreeFormula α))}
    (hSat : ∀ s ∈ H, M.SatisfiesProdConstFreeSequent s)
    {Φ : List (ProdConstFreeFormula α)} {B : ProdConstFreeFormula α} (hd : LEDwDeriv H Φ B) :
    M.SatisfiesProdConstFreeSequent ⟨Φ, B⟩ := by
  refine hd.toLEwDeriv.sound M ?_; rintro _ ⟨s, hs, rfl⟩; exact hSat s hs

theorem llw_isStronglySound (α : Type u) : LLwIsStronglySound α := by
  intro H s hd ⟨W, M⟩ _ hSat
  have hH : ∀ t ∈ Subtype.val '' H, t.antecedent ≠ [] := by rintro _ ⟨t, _, rfl⟩; exact t.2
  exact hd.sound M hH (fun ⟨_, ⟨t, ht, rfl⟩⟩ => hSat t ht)

theorem ll_isStronglySound (α : Type u) : LLIsStronglySound α := by
  intro H s hd ⟨W, M⟩ _ hSat
  have hH : ∀ t ∈ Subtype.val '' H, t.antecedent ≠ [] := by rintro _ ⟨t, _, rfl⟩; exact t.2
  exact hd.sound M hH (fun ⟨_, ⟨t, ht, rfl⟩⟩ => hSat t ht)

theorem lew_isStronglySound (α : Type u) : LEwIsStronglySound α :=
  fun _ _ hd ⟨_, M⟩ _ hSat => hd.sound M hSat
theorem le_isStronglySound (α : Type u) : LEIsStronglySound α :=
  fun _ _ hd ⟨_, M⟩ _ hSat => hd.sound M hSat
theorem ledw_isStronglySound (α : Type u) : LEDwIsStronglySound α :=
  fun _ _ hd ⟨_, M⟩ _ hSat => hd.sound M hSat

/-- The sequent $(p \backslash p) \backslash q \to q$ is derivable in $\mathbf{L}^\Lambda$. -/
theorem leDeriv_ldiv_self_ldiv {α : Type u} (p q : α) :
    LEDeriv ∅ [.ldiv (.ldiv (.var p) (.var p)) (.var q)] (.var q) :=
  .ldivL (Γ := []) (Φ := []) (Δ := []) (.ldivR (.axId (.var p))) (.axId (.var q))

/-- The sequent $(p \backslash p) \backslash q \to q$ is derivable in $\mathbf{L}^\Lambda\wedge$. -/
theorem lewDeriv_ldiv_self_ldiv {α : Type u} (p q : α) :
    LEwDeriv ∅ [.ldiv (.ldiv (.var p) (.var p)) (.var q)] (.var q) := by
  simpa using (leDeriv_ldiv_self_ldiv p q).toLEwDeriv

private def strictBoolRModel (α : Type u) : RModel α Bool :=
  RModel.ofAtomVal {(false, true)} (SetRel.isTrans_singleton (false, true))
    (fun _ => ∅) (fun _ => Set.empty_subset _)

open RModel in
/-- $(p \backslash p) \backslash q \to q$ is not derivable in $\mathbf{L}\wedge$. -/
theorem not_llwDeriv_ldiv_self_ldiv {α : Type u} (p q : α) :
    ¬ LLwDeriv ∅ [.ldiv (.ldiv (.var p) (.var p)) (.var q)] (.var q) := by
  intro hd
  have hSat := hd.sound (strictBoolRModel α) (by simp) (by simp)
  rw [RModel.satisfiesSequent_def] at hSat
  have hmem : (false, true) ∈
      (strictBoolRModel α).val (.ldiv (.ldiv (.var p) (.var p)) (.var q)) := by
    simp [strictBoolRModel]
  have hq : (false, true) ∈ (strictBoolRModel α).val (.var q) := hSat hmem
  simp [strictBoolRModel] at hq

/-- $(p \backslash p) \backslash q \to q$ is not derivable in $\mathbf{L}$. -/
theorem not_llDeriv_ldiv_self_ldiv {α : Type u} (p q : α) :
    ¬ LLDeriv ∅ [.ldiv (.ldiv (.var p) (.var p)) (.var q)] (.var q) := fun hd =>
  not_llwDeriv_ldiv_self_ldiv p q (by simpa using hd.toLLwDeriv)

end Papers.arxiv_2210_00654
