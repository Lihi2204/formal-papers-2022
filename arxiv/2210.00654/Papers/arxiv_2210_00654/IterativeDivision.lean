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

public import Mathlib.Logic.Relation
public import Papers.arxiv_2210_00654.IterativeDivisionCutElim
public import Papers.arxiv_2210_00654.WeakCompleteness
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Relational Models and Weak Completeness for Iterative Divisions

Formalizes under standard Lean axioms the relational semantics, strong soundness, universal
model construction, non-vacuity witness, weak completeness theorem (Theorem 5.1), and
constant-free reduct completeness for iterative divisions ($A^* \backslash B$, $B / A^*$) from
Section 5 of Stepan L. Kuznetsov, *Relational Models for the Lambek Calculus with Intersection
and Constants*, `arXiv:2210.00654v1` (LMCS 19(4:32), 2023).

## Main declarations

- `relStar`: reflexive-transitive closure $R^*$ of `R : SetRel W W` via Mathlib's
  `Relation.ReflTransGen`.
- `ItDNonstdSquareRModel`, `ItDSquareRModel`: non-standard and constant-free standard square
  R-models with iterative divisions, together with canonical reducts `toNonstdSquareRModel` and
  `toItDSquareRModel`.
- `LEwuzItDDeriv.sound`, `lewuzItD_isStronglySound`, `LEwItDDeriv.sound`,
  `lewItD_isStronglySound`: universe-polymorphic strong soundness for
  $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$ and
  $\mathbf{L}^\Lambda\wedge\mathrm{ItD}$.
- `exists_itDNonstdSquareRModel_nontrivial`: concrete non-vacuity witness over $\mathbb{Q}$ with
  $U_{\mathcal{A}} \neq \delta$, $Z_{\mathcal{A}} \neq \varnothing$, and
  $Z_{\mathcal{A}} \neq U_{\mathcal{A}}$.
- `itDUnivVal`, `itDUnivFamily`, `itDUnivModel`, `itDUnivModel_satisfies_iff`,
  `lewuzItD_isWeaklyComplete`, `lewItD_isWeaklyComplete`: universal model and weak completeness
  theorems (Theorem 5.1 and its constant-free reduct).

## Source correspondence

- Section 5 (`Rmod_unit_jour.tex` lines 838–879): semantics of iterative divisions, $\delta$ vs.
  $U_{\mathcal{A}}$ compatibility in denominators, strong soundness, Theorem 5.1, and constant-free
  reduct.

## Formalization Notes

- Given the repaired finite-set-relativized graph `FiniteRelGraph` (`GraphConstruction`), the
  iterative-division homomorphism proofs and Theorem 5.1 go through cleanly.
-/

public section

namespace Papers.arxiv_2210_00654

universe u v w

/-! ### Reflexive-Transitive Closure `relStar` on `SetRel W W` -/

/-- Reflexive-transitive closure $R^*$ of a binary relation `R : SetRel W W`, defined via
Mathlib's `Relation.ReflTransGen`. -/
def relStar {W : Type w} (R : SetRel W W) : SetRel W W :=
  { p | Relation.ReflTransGen (fun x y => (x, y) ∈ R) p.1 p.2 }

/-- Definitional specification of `relStar`. -/
theorem relStar_def {W : Type w} (R : SetRel W W) :
    relStar R = { p : W × W | Relation.ReflTransGen (fun x y => (x, y) ∈ R) p.1 p.2 } := by
  rw [relStar]

/-- Membership characterization for `relStar`. -/
@[simp, grind =] lemma mem_relStar {W : Type w} (R : SetRel W W) (x y : W) :
    (x, y) ∈ relStar R ↔ Relation.ReflTransGen (fun a b => (a, b) ∈ R) x y := by
  rw [relStar]; rfl

/-- The identity relation `SetRel.id` is contained in `relStar R`. -/
lemma id_subset_relStar {W : Type w} (R : SetRel W W) : SetRel.id ⊆ relStar R := by
  rintro ⟨x, y⟩ hxy
  rw [SetRel.mem_id] at hxy; subst hxy
  exact (mem_relStar R x x).mpr .refl

/-- Any relation `R` is contained in `relStar R`. -/
lemma subset_relStar {W : Type w} (R : SetRel W W) : R ⊆ relStar R := fun ⟨x, y⟩ hxy =>
  (mem_relStar R x y).mpr (Relation.ReflTransGen.single hxy)

/-- Transitivity of `relStar R`. -/
lemma relStar_trans {W : Type w} {R : SetRel W W} {x y z : W}
    (hxy : (x, y) ∈ relStar R) (hyz : (y, z) ∈ relStar R) : (x, z) ∈ relStar R := by
  rw [mem_relStar] at hxy hyz ⊢
  exact hxy.trans hyz

/-- Left composition absorption: $R \circ R^* \subseteq R^*$. -/
lemma comp_relStar_subset {W : Type w} (R : SetRel W W) :
    SetRel.comp R (relStar R) ⊆ relStar R := by
  rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
  rw [mem_relStar] at hyz ⊢
  exact .head hxy hyz

/-- Right composition absorption: $R^* \circ R \subseteq R^*$. -/
lemma relStar_comp_subset {W : Type w} (R : SetRel W W) :
    SetRel.comp (relStar R) R ⊆ relStar R := by
  rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
  rw [mem_relStar] at hxy ⊢
  exact .tail hxy hyz

/-- Idempotence under composition: $R^* \circ R^* = R^*$. -/
lemma relStar_comp_relStar {W : Type w} (R : SetRel W W) :
    SetRel.comp (relStar R) (relStar R) = relStar R := by
  ext ⟨x, z⟩
  simp only [SetRel.mem_comp]
  exact ⟨fun ⟨_, h1, h2⟩ => relStar_trans h1 h2,
    fun h => ⟨z, h, id_subset_relStar R (SetRel.mem_id.mpr rfl)⟩⟩

/-- Finite $n$-fold product evaluation $v(A)^n$ is contained in $v(A)^*$. -/
theorem evalAntecedentSquare_replicate_subset_relStar {F : Type u} {W : Type w}
    (v : F → SetRel W W) (A : F) (n : ℕ) :
    evalAntecedentSquare v (List.replicate n A) ⊆ relStar (v A) := by
  induction n with
  | zero =>
    rw [List.replicate_zero, evalAntecedentSquare_nil]
    exact id_subset_relStar (v A)
  | succ n ih =>
    rw [List.replicate_succ, evalAntecedentSquare_cons]
    exact (SetRel.comp_subset_comp_right ih).trans (comp_relStar_subset (v A))

/-- Characterization of $v(A)^*$ as $\bigcup_{n \ge 0} v(A)^n$. -/
theorem mem_relStar_iff_exists_replicate {F : Type u} {W : Type w}
    (v : F → SetRel W W) (A : F) (x y : W) :
    (x, y) ∈ relStar (v A) ↔ ∃ n : ℕ, (x, y) ∈ evalAntecedentSquare v (List.replicate n A) := by
  constructor
  · intro h
    rw [mem_relStar] at h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      refine ⟨0, ?_⟩
      rw [List.replicate_zero, evalAntecedentSquare_nil, SetRel.mem_id]
    | head hxy _ ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n + 1, ?_⟩
      rw [List.replicate_succ, evalAntecedentSquare_cons, SetRel.mem_comp]
      exact ⟨_, hxy, hn⟩
  · rintro ⟨n, hn⟩
    exact evalAntecedentSquare_replicate_subset_relStar v A n hn

/-- Flattening a list of antecedents individually contained in $v(A)$ stays within $v(A)^*$. -/
theorem evalAntecedentSquare_flatten_subset_relStar {F : Type u} {W : Type w}
    (v : F → SetRel W W) {A : F} (Φs : List (List F))
    (h : ∀ i : Fin Φs.length, evalAntecedentSquare v Φs[i] ⊆ v A) :
    evalAntecedentSquare v Φs.flatten ⊆ relStar (v A) := by
  induction Φs with
  | nil =>
    rw [List.flatten_nil, evalAntecedentSquare_nil]
    exact id_subset_relStar (v A)
  | cons P Φs ih =>
    rw [List.flatten_cons, evalAntecedentSquare_append]
    have hP : evalAntecedentSquare v P ⊆ v A := h ⟨0, by simp⟩
    have hTail : evalAntecedentSquare v Φs.flatten ⊆ relStar (v A) :=
      ih fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    exact (SetRel.comp_subset_comp hP hTail).trans (comp_relStar_subset (v A))

/-- Denominator compatibility (`Rmod_unit_jour.tex` line 846): for $R \in \mathcal{A}$, both
$\delta$ and the non-standard unit $U_{\mathcal{A}}$ act identically as right or left
denominators. -/
theorem sqDiv_id_eq_sqDiv_familyUnit {W : Type w} {F : Set (SetRel W W)} {UA R : SetRel W W}
    (hF : IsRelClosed F) (hU : IsFamilyUnit F UA) (hR : R ∈ F) :
    sqRdiv R SetRel.id = R ∧ sqRdiv R UA = R ∧ sqLdiv SetRel.id R = R ∧ sqLdiv UA R = R := by
  have hRId : sqRdiv R SetRel.id = R := by
    ext ⟨x, y⟩
    rw [sqRdiv_def, relRdiv_def]
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, SetRel.mem_id]
    exact ⟨fun h => h y rfl, fun h z hz => hz ▸ h⟩
  have hLId : sqLdiv SetRel.id R = R := by
    ext ⟨y, z⟩
    rw [sqLdiv_def, relLdiv_def]
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, SetRel.mem_id]
    exact ⟨fun h => h y rfl, fun h x hx => hx.symm ▸ h⟩
  exact ⟨hRId, sqRdiv_familyUnit hF hU hR, hLId, sqLdiv_familyUnit hF hU hR⟩

/-! ### Non-Standard and Standard Square R-Models for Iterative Divisions -/

/-- A non-standard square R-model $\mathcal{M}^{\mathcal{A}} = (W, \mathcal{A}, U_{\mathcal{A}},
Z_{\mathcal{A}}, v)$ extended to the iterative-division language `ItDFormula α`. -/
structure ItDNonstdSquareRModel (α : Type u) (W : Type w) : Type (max u w) where
  /-- Non-emptiness of `W`. -/
  nonempty : Nonempty W
  /-- Closed family $\mathcal{A} \subseteq \mathcal{P}(W \times W)$. -/
  family : Set (SetRel W W)
  relClosed : IsRelClosed family
  /-- Distinguished $\mathcal{A}$-unit $U_{\mathcal{A}} \in \mathcal{A}$. -/
  unitRel : SetRel W W
  unitRel_isUnit : IsFamilyUnit family unitRel
  /-- Distinguished $\mathcal{A}$-zero $Z_{\mathcal{A}} \in \mathcal{A}$. -/
  zeroRel : SetRel W W
  zeroRel_isZero : IsFamilyZero family zeroRel
  /-- Formula valuation $v : \mathrm{ItDFm} \to \mathcal{A}$. -/
  val : ItDFormula α → SetRel W W
  val_mem : ∀ A : ItDFormula α, val A ∈ family
  val_mul : ∀ A B : ItDFormula α, val (.mul A B) = SetRel.comp (val A) (val B)
  val_ldiv : ∀ A B : ItDFormula α, val (.ldiv A B) = sqLdiv (val A) (val B)
  val_rdiv : ∀ B A : ItDFormula α, val (.rdiv B A) = sqRdiv (val B) (val A)
  val_inter : ∀ A B : ItDFormula α, val (.inter A B) = val A ∩ val B
  val_one : val .one = unitRel
  val_zero : val .zero = zeroRel
  val_iterLdiv : ∀ A B : ItDFormula α,
    val (.iterLdiv A B) = sqLdiv (relStar (val A)) (val B)
  val_iterRdiv : ∀ B A : ItDFormula α,
    val (.iterRdiv B A) = sqRdiv (val B) (relStar (val A))

/-- Constant-free standard square R-model with iterative divisions (language
`ConstFreeItDFormula α`). -/
structure ItDSquareRModel (α : Type u) (W : Type w) : Type (max u w) where
  /-- Non-emptiness of `W`. -/
  nonempty : Nonempty W
  /-- Valuation $v : \mathrm{ConstFreeItDFm} \to \mathcal{P}(W \times W)$. -/
  val : ConstFreeItDFormula α → SetRel W W
  val_mul : ∀ A B : ConstFreeItDFormula α, val (.mul A B) = SetRel.comp (val A) (val B)
  val_ldiv : ∀ A B : ConstFreeItDFormula α, val (.ldiv A B) = sqLdiv (val A) (val B)
  val_rdiv : ∀ B A : ConstFreeItDFormula α, val (.rdiv B A) = sqRdiv (val B) (val A)
  val_inter : ∀ A B : ConstFreeItDFormula α, val (.inter A B) = val A ∩ val B
  val_iterLdiv : ∀ A B : ConstFreeItDFormula α,
    val (.iterLdiv A B) = sqLdiv (relStar (val A)) (val B)
  val_iterRdiv : ∀ B A : ConstFreeItDFormula α,
    val (.iterRdiv B A) = sqRdiv (val B) (relStar (val A))

namespace ItDSquareRModel

attribute [scoped simp, scoped grind =] val_mul val_ldiv val_rdiv val_inter
  val_iterLdiv val_iterRdiv

@[ext] lemma ext {α : Type u} {W : Type w} {M₁ M₂ : ItDSquareRModel α W}
    (hval : M₁.val = M₂.val) : M₁ = M₂ := by
  cases M₁; cases M₂; cases hval; rfl

/-- Truth of a constant-free iterative-division sequent in an `ItDSquareRModel α W`. -/
def SatisfiesSequent {α : Type u} {W : Type w} (M : ItDSquareRModel α W)
    (s : Sequent (ConstFreeItDFormula α)) : Prop :=
  evalAntecedentSquare M.val s.antecedent ⊆ M.val s.succedent

lemma satisfiesSequent_def {α : Type u} {W : Type w} (M : ItDSquareRModel α W)
    (s : Sequent (ConstFreeItDFormula α)) :
    M.SatisfiesSequent s ↔ evalAntecedentSquare M.val s.antecedent ⊆ M.val s.succedent := Iff.rfl

@[simp, grind =] lemma satisfiesSequent_iff {α : Type u} {W : Type w} (M : ItDSquareRModel α W)
    (s : Sequent (ConstFreeItDFormula α)) :
    M.SatisfiesSequent s ↔ evalAntecedentSquare M.val s.antecedent ⊆ M.val s.succedent := Iff.rfl

lemma satisfiesSequent_empty {α : Type u} {W : Type w} (M : ItDSquareRModel α W)
    (B : ConstFreeItDFormula α) : M.SatisfiesSequent ⟨[], B⟩ ↔ SetRel.id ⊆ M.val B := by
  rw [satisfiesSequent_iff, evalAntecedentSquare_nil]

end ItDSquareRModel

namespace ItDNonstdSquareRModel

attribute [scoped simp, scoped grind =] val_mul val_ldiv val_rdiv val_inter val_one val_zero
  val_iterLdiv val_iterRdiv

@[ext] lemma ext {α : Type u} {W : Type w} {M₁ M₂ : ItDNonstdSquareRModel α W}
    (hF : M₁.family = M₂.family) (hval : M₁.val = M₂.val) : M₁ = M₂ := by
  have hU : M₁.unitRel = M₂.unitRel := by rw [← M₁.val_one, ← M₂.val_one, hval]
  have hZ : M₁.zeroRel = M₂.zeroRel := by rw [← M₁.val_zero, ← M₂.val_zero, hval]
  cases M₁; cases M₂; simp only [] at hF hU hZ hval; subst hF hU hZ hval; rfl

/-- Recursive evaluation of `ItDFormula α` from `UA`, `ZA`, and an atomic valuation `v₀`. -/
def evalItDAtom {α : Type u} {W : Type w} (UA ZA : SetRel W W) (v₀ : α → SetRel W W) :
    ItDFormula α → SetRel W W
  | .var a => v₀ a | .zero => ZA | .one => UA
  | .mul A B => SetRel.comp (evalItDAtom UA ZA v₀ A) (evalItDAtom UA ZA v₀ B)
  | .ldiv A B => sqLdiv (evalItDAtom UA ZA v₀ A) (evalItDAtom UA ZA v₀ B)
  | .rdiv B A => sqRdiv (evalItDAtom UA ZA v₀ B) (evalItDAtom UA ZA v₀ A)
  | .inter A B => evalItDAtom UA ZA v₀ A ∩ evalItDAtom UA ZA v₀ B
  | .iterLdiv A B => sqLdiv (relStar (evalItDAtom UA ZA v₀ A)) (evalItDAtom UA ZA v₀ B)
  | .iterRdiv B A => sqRdiv (evalItDAtom UA ZA v₀ B) (relStar (evalItDAtom UA ZA v₀ A))

@[simp, grind =] lemma evalItDAtom_var {α : Type u} {W : Type w} (UA ZA : SetRel W W)
    (v₀ : α → SetRel W W) (a : α) : evalItDAtom UA ZA v₀ (.var a) = v₀ a := by rw [evalItDAtom]
@[simp, grind =] lemma evalItDAtom_zero {α : Type u} {W : Type w} (UA ZA : SetRel W W)
    (v₀ : α → SetRel W W) : evalItDAtom UA ZA v₀ .zero = ZA := by rw [evalItDAtom]
@[simp, grind =] lemma evalItDAtom_one {α : Type u} {W : Type w} (UA ZA : SetRel W W)
    (v₀ : α → SetRel W W) : evalItDAtom UA ZA v₀ .one = UA := by rw [evalItDAtom]
@[simp, grind =] lemma evalItDAtom_mul {α : Type u} {W : Type w} (UA ZA : SetRel W W)
    (v₀ : α → SetRel W W) (A B : ItDFormula α) : evalItDAtom UA ZA v₀ (.mul A B) =
      SetRel.comp (evalItDAtom UA ZA v₀ A) (evalItDAtom UA ZA v₀ B) := by rw [evalItDAtom]
@[simp, grind =] lemma evalItDAtom_ldiv {α : Type u} {W : Type w} (UA ZA : SetRel W W)
    (v₀ : α → SetRel W W) (A B : ItDFormula α) : evalItDAtom UA ZA v₀ (.ldiv A B) =
      sqLdiv (evalItDAtom UA ZA v₀ A) (evalItDAtom UA ZA v₀ B) := by rw [evalItDAtom]
@[simp, grind =] lemma evalItDAtom_rdiv {α : Type u} {W : Type w} (UA ZA : SetRel W W)
    (v₀ : α → SetRel W W) (B A : ItDFormula α) : evalItDAtom UA ZA v₀ (.rdiv B A) =
      sqRdiv (evalItDAtom UA ZA v₀ B) (evalItDAtom UA ZA v₀ A) := by rw [evalItDAtom]
@[simp, grind =] lemma evalItDAtom_inter {α : Type u} {W : Type w} (UA ZA : SetRel W W)
    (v₀ : α → SetRel W W) (A B : ItDFormula α) : evalItDAtom UA ZA v₀ (.inter A B) =
      evalItDAtom UA ZA v₀ A ∩ evalItDAtom UA ZA v₀ B := by rw [evalItDAtom]
@[simp, grind =] lemma evalItDAtom_iterLdiv {α : Type u} {W : Type w} (UA ZA : SetRel W W)
    (v₀ : α → SetRel W W) (A B : ItDFormula α) : evalItDAtom UA ZA v₀ (.iterLdiv A B) =
      sqLdiv (relStar (evalItDAtom UA ZA v₀ A)) (evalItDAtom UA ZA v₀ B) := by rw [evalItDAtom]
@[simp, grind =] lemma evalItDAtom_iterRdiv {α : Type u} {W : Type w} (UA ZA : SetRel W W)
    (v₀ : α → SetRel W W) (B A : ItDFormula α) : evalItDAtom UA ZA v₀ (.iterRdiv B A) =
      sqRdiv (evalItDAtom UA ZA v₀ B) (relStar (evalItDAtom UA ZA v₀ A)) := by rw [evalItDAtom]

lemma evalItDAtom_mem {α : Type u} {W : Type w} {F : Set (SetRel W W)} (hF : IsRelClosed F)
    (hIter : ∀ ⦃R S : SetRel W W⦄, R ∈ F → S ∈ F →
      sqLdiv (relStar R) S ∈ F ∧ sqRdiv S (relStar R) ∈ F)
    {UA ZA : SetRel W W} (hU : UA ∈ F) (hZ : ZA ∈ F) {v₀ : α → SetRel W W} (hv₀ : ∀ a, v₀ a ∈ F) :
    ∀ A : ItDFormula α, evalItDAtom UA ZA v₀ A ∈ F
  | .var a => hv₀ a | .zero => hZ | .one => hU
  | .mul A B => hF.comp_mem (evalItDAtom_mem hF hIter hU hZ hv₀ A)
      (evalItDAtom_mem hF hIter hU hZ hv₀ B)
  | .ldiv A B => hF.sqLdiv_mem (evalItDAtom_mem hF hIter hU hZ hv₀ A)
      (evalItDAtom_mem hF hIter hU hZ hv₀ B)
  | .rdiv B A => hF.sqRdiv_mem (evalItDAtom_mem hF hIter hU hZ hv₀ B)
      (evalItDAtom_mem hF hIter hU hZ hv₀ A)
  | .inter A B => hF.inter_mem (evalItDAtom_mem hF hIter hU hZ hv₀ A)
      (evalItDAtom_mem hF hIter hU hZ hv₀ B)
  | .iterLdiv A B => (hIter (evalItDAtom_mem hF hIter hU hZ hv₀ A)
      (evalItDAtom_mem hF hIter hU hZ hv₀ B)).1
  | .iterRdiv B A => (hIter (evalItDAtom_mem hF hIter hU hZ hv₀ A)
      (evalItDAtom_mem hF hIter hU hZ hv₀ B)).2

/-- Constructs an `ItDNonstdSquareRModel` from an atomic valuation into a closed family closed
under iterative divisions. -/
def ofAtomVal {α : Type u} {W : Type w} [Nonempty W]
    (F : Set (SetRel W W)) (hF : IsRelClosed F)
    (hIter : ∀ ⦃R S : SetRel W W⦄, R ∈ F → S ∈ F →
      sqLdiv (relStar R) S ∈ F ∧ sqRdiv S (relStar R) ∈ F)
    (UA : SetRel W W) (hU : IsFamilyUnit F UA) (ZA : SetRel W W) (hZ : IsFamilyZero F ZA)
    (v₀ : α → SetRel W W) (hv₀ : ∀ a : α, v₀ a ∈ F) : ItDNonstdSquareRModel α W where
  nonempty := inferInstance; family := F; relClosed := hF
  unitRel := UA; unitRel_isUnit := hU; zeroRel := ZA; zeroRel_isZero := hZ
  val := evalItDAtom UA ZA v₀
  val_mem := evalItDAtom_mem hF hIter hU.mem hZ.mem hv₀
  val_mul _ _ := by simp
  val_ldiv _ _ := by simp
  val_rdiv _ _ := by simp
  val_inter _ _ := by simp
  val_one := by simp
  val_zero := by simp
  val_iterLdiv _ _ := by simp
  val_iterRdiv _ _ := by simp

@[simp, grind =] lemma ofAtomVal_unitRel {α : Type u} {W : Type w} [Nonempty W]
    (F : Set (SetRel W W)) (hF : IsRelClosed F)
    (hIter : ∀ ⦃R S : SetRel W W⦄, R ∈ F → S ∈ F →
      sqLdiv (relStar R) S ∈ F ∧ sqRdiv S (relStar R) ∈ F)
    (UA : SetRel W W) (hU : IsFamilyUnit F UA) (ZA : SetRel W W) (hZ : IsFamilyZero F ZA)
    (v₀ : α → SetRel W W) (hv₀ : ∀ a, v₀ a ∈ F) :
    (ofAtomVal F hF hIter UA hU ZA hZ v₀ hv₀).unitRel = UA := by rw [ofAtomVal]

@[simp, grind =] lemma ofAtomVal_zeroRel {α : Type u} {W : Type w} [Nonempty W]
    (F : Set (SetRel W W)) (hF : IsRelClosed F)
    (hIter : ∀ ⦃R S : SetRel W W⦄, R ∈ F → S ∈ F →
      sqLdiv (relStar R) S ∈ F ∧ sqRdiv S (relStar R) ∈ F)
    (UA : SetRel W W) (hU : IsFamilyUnit F UA) (ZA : SetRel W W) (hZ : IsFamilyZero F ZA)
    (v₀ : α → SetRel W W) (hv₀ : ∀ a, v₀ a ∈ F) :
    (ofAtomVal F hF hIter UA hU ZA hZ v₀ hv₀).zeroRel = ZA := by rw [ofAtomVal]

/-- Reduct of an `ItDNonstdSquareRModel` to `NonstdSquareRModel` on `Formula α`. -/
def toNonstdSquareRModel {α : Type u} {W : Type w} (M : ItDNonstdSquareRModel α W) :
    NonstdSquareRModel α W where
  nonempty := M.nonempty; family := M.family; relClosed := M.relClosed
  unitRel := M.unitRel; unitRel_isUnit := M.unitRel_isUnit
  zeroRel := M.zeroRel; zeroRel_isZero := M.zeroRel_isZero
  val A := M.val A.toItDFormula
  val_mem A := M.val_mem A.toItDFormula
  val_mul A B := by simp [M.val_mul]
  val_ldiv A B := by simp [M.val_ldiv]
  val_rdiv B A := by simp [M.val_rdiv]
  val_inter A B := by simp [M.val_inter]
  val_one := by simp [M.val_one]
  val_zero := by simp [M.val_zero]

@[simp, grind =] lemma toNonstdSquareRModel_val {α : Type u} {W : Type w}
    (M : ItDNonstdSquareRModel α W) (A : Formula α) :
    M.toNonstdSquareRModel.val A = M.val A.toItDFormula := by rw [toNonstdSquareRModel]

/-- Reduct of an `ItDNonstdSquareRModel` to a constant-free standard `ItDSquareRModel`
(`Rmod_unit_jour.tex` line 849). -/
def toItDSquareRModel {α : Type u} {W : Type w} (M : ItDNonstdSquareRModel α W) :
    ItDSquareRModel α W where
  nonempty := M.nonempty
  val A := M.val A.toItDFormula
  val_mul A B := by simp [M.val_mul]
  val_ldiv A B := by simp [M.val_ldiv]
  val_rdiv B A := by simp [M.val_rdiv]
  val_inter A B := by simp [M.val_inter]
  val_iterLdiv A B := by simp [M.val_iterLdiv]
  val_iterRdiv B A := by simp [M.val_iterRdiv]

@[simp, grind =] lemma toItDSquareRModel_val {α : Type u} {W : Type w}
    (M : ItDNonstdSquareRModel α W) (A : ConstFreeItDFormula α) :
    M.toItDSquareRModel.val A = M.val A.toItDFormula := by rw [toItDSquareRModel]

/-- Truth of an `ItDFormula` sequent in an `ItDNonstdSquareRModel α W`. -/
def SatisfiesSequent {α : Type u} {W : Type w} (M : ItDNonstdSquareRModel α W)
    (s : Sequent (ItDFormula α)) : Prop :=
  evalAntecedentSquare M.val s.antecedent ⊆ M.val s.succedent

lemma satisfiesSequent_def {α : Type u} {W : Type w} (M : ItDNonstdSquareRModel α W)
    (s : Sequent (ItDFormula α)) :
    M.SatisfiesSequent s ↔ evalAntecedentSquare M.val s.antecedent ⊆ M.val s.succedent := Iff.rfl

@[simp, grind =] lemma satisfiesSequent_iff {α : Type u} {W : Type w}
    (M : ItDNonstdSquareRModel α W) (s : Sequent (ItDFormula α)) :
    M.SatisfiesSequent s ↔ evalAntecedentSquare M.val s.antecedent ⊆ M.val s.succedent := Iff.rfl

lemma satisfiesSequent_empty {α : Type u} {W : Type w} (M : ItDNonstdSquareRModel α W)
    (B : ItDFormula α) : M.SatisfiesSequent ⟨[], B⟩ ↔ SetRel.id ⊆ M.val B := by
  rw [satisfiesSequent_iff, evalAntecedentSquare_nil]

lemma satisfiesSequent_toItDSquareRModel_iff {α : Type u} {W : Type w}
    (M : ItDNonstdSquareRModel α W) (s : Sequent (ConstFreeItDFormula α)) :
    M.toItDSquareRModel.SatisfiesSequent s ↔
      M.SatisfiesSequent (s.map ConstFreeItDFormula.toItDFormula) := by
  simp only [ItDSquareRModel.satisfiesSequent_iff, satisfiesSequent_iff, Sequent.map_antecedent,
    Sequent.map_succedent, evalAntecedentSquare_map]
  have hFun : M.toItDSquareRModel.val = M.val ∘ ConstFreeItDFormula.toItDFormula :=
    funext fun A => M.toItDSquareRModel_val A
  rw [hFun]; rfl

lemma satisfiesSequent_toNonstdSquareRModel_iff {α : Type u} {W : Type w}
    (M : ItDNonstdSquareRModel α W) (s : Sequent (Formula α)) :
    M.toNonstdSquareRModel.SatisfiesSequent s ↔
      M.SatisfiesSequent (s.map Formula.toItDFormula) := by
  simp only [NonstdSquareRModel.satisfiesSequent_iff, satisfiesSequent_iff, Sequent.map_antecedent,
    Sequent.map_succedent, evalAntecedentSquare_map]
  have hFun : M.toNonstdSquareRModel.val = M.val ∘ Formula.toItDFormula :=
    funext fun A => M.toNonstdSquareRModel_val A
  rw [hFun]; rfl

theorem satisfiesSequent_curryLeft_iff {α : Type u} {W : Type w}
    (M : ItDNonstdSquareRModel α W) (Φ : List (ItDFormula α)) (B : ItDFormula α) :
    M.SatisfiesSequent ⟨Φ, B⟩ ↔ M.SatisfiesSequent ⟨[], ItDFormula.curryLeft Φ B⟩ := by
  induction Φ generalizing B with
  | nil => rw [ItDFormula.curryLeft_nil]
  | cons A Φ ih =>
    rw [ItDFormula.curryLeft_cons, ← ih]
    simp only [satisfiesSequent_iff, evalAntecedentSquare_cons, M.val_ldiv,
      comp_subset_iff_subset_sqLdiv]

lemma evalAntecedentSquare_mem {α : Type u} {W : Type w} (M : ItDNonstdSquareRModel α W) :
    ∀ {Φ : List (ItDFormula α)}, Φ ≠ [] → evalAntecedentSquare M.val Φ ∈ M.family
  | [], hne => absurd rfl hne
  | [A], _ => by rw [evalAntecedentSquare_singleton]; exact M.val_mem A
  | A :: B :: Φ, _ => by
    rw [evalAntecedentSquare_cons]
    exact M.relClosed.comp_mem (M.val_mem A) (evalAntecedentSquare_mem M (List.cons_ne_nil B Φ))

lemma evalAntecedentSquare_append_zero {α : Type u} {W : Type w} (M : ItDNonstdSquareRModel α W)
    (Γ Δ : List (ItDFormula α)) : evalAntecedentSquare M.val (Γ ++ .zero :: Δ) = M.zeroRel := by
  rw [evalAntecedentSquare_append, evalAntecedentSquare_cons, M.val_zero]
  have hRight : SetRel.comp M.zeroRel (evalAntecedentSquare M.val Δ) = M.zeroRel := by
    by_cases hΔ : Δ = []
    · subst hΔ; rw [evalAntecedentSquare_nil, SetRel.comp_id]
    · exact familyZero_comp_eq M.relClosed M.zeroRel_isZero (M.evalAntecedentSquare_mem hΔ)
  rw [hRight]
  by_cases hΓ : Γ = []
  · subst hΓ; rw [evalAntecedentSquare_nil, SetRel.id_comp]
  · exact comp_familyZero_eq M.relClosed M.zeroRel_isZero (M.evalAntecedentSquare_mem hΓ)

lemma evalAntecedentSquare_append_one_of_ne {α : Type u} {W : Type w}
    (M : ItDNonstdSquareRModel α W) {Γ Δ : List (ItDFormula α)} (hne : Γ ≠ [] ∨ Δ ≠ []) :
    evalAntecedentSquare M.val (Γ ++ .one :: Δ) = evalAntecedentSquare M.val (Γ ++ Δ) := by
  rw [evalAntecedentSquare_append, evalAntecedentSquare_append, evalAntecedentSquare_cons,
    M.val_one]
  rcases hne with hΓ | hΔ
  · by_cases hΔ : Δ = []
    · subst hΔ; rw [evalAntecedentSquare_nil, SetRel.comp_id, SetRel.comp_id,
        M.unitRel_isUnit.comp_right (M.evalAntecedentSquare_mem hΓ)]
    · rw [M.unitRel_isUnit.comp_left (M.evalAntecedentSquare_mem hΔ)]
  · rw [M.unitRel_isUnit.comp_left (M.evalAntecedentSquare_mem hΔ)]

end ItDNonstdSquareRModel

/-! ### Strong Soundness of $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$ and
$\mathbf{L}^\Lambda\wedge\mathrm{ItD}$ -/

/-- Semantic entailment for `ItDFormula` over all `ItDNonstdSquareRModel`. -/
def ItDNonstdSemanticallyEntails {α : Type u} (H : Set (Sequent (ItDFormula α)))
    (s : Sequent (ItDFormula α)) : Prop :=
  SemanticallyEntails (Mod := Σ W : Type u, ItDNonstdSquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesSequent t) H s

@[simp, grind =] lemma itDNonstdSemanticallyEntails_iff {α : Type u}
    (H : Set (Sequent (ItDFormula α))) (s : Sequent (ItDFormula α)) :
    ItDNonstdSemanticallyEntails H s ↔ ∀ (W : Type u) (M : ItDNonstdSquareRModel α W),
      (∀ h ∈ H, M.SatisfiesSequent h) → M.SatisfiesSequent s := by
  rw [ItDNonstdSemanticallyEntails, semanticallyEntails_iff, Sigma.forall]; simp

/-- Strong soundness predicate for $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$. -/
def NonstdLEwuzItDIsStronglySound (α : Type u) : Prop :=
  IsStronglySound (Mod := Σ W : Type u, ItDNonstdSquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesSequent t) (fun H s => LEwuzItDDeriv H s.antecedent s.succedent)

/-- Weak soundness predicate for $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$. -/
def NonstdLEwuzItDIsWeaklySound (α : Type u) : Prop :=
  IsWeaklySound (Mod := Σ W : Type u, ItDNonstdSquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesSequent t) (fun H s => LEwuzItDDeriv H s.antecedent s.succedent)

/-- Strong completeness predicate for
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$. -/
def NonstdLEwuzItDIsStronglyComplete (α : Type u) : Prop :=
  IsStronglyComplete (Mod := Σ W : Type u, ItDNonstdSquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesSequent t) (fun H s => LEwuzItDDeriv H s.antecedent s.succedent)

@[simp, grind =] lemma nonstdLEwuzItDIsStronglyComplete_iff (α : Type u) :
    NonstdLEwuzItDIsStronglyComplete α ↔
      ∀ (H : Set (Sequent (ItDFormula α))) (s : Sequent (ItDFormula α)),
        ItDNonstdSemanticallyEntails H s → LEwuzItDDeriv H s.antecedent s.succedent := Iff.rfl

/-- Weak completeness predicate for $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$. -/
def NonstdLEwuzItDIsWeaklyComplete (α : Type u) : Prop :=
  IsWeaklyComplete (Mod := Σ W : Type u, ItDNonstdSquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesSequent t) (fun H s => LEwuzItDDeriv H s.antecedent s.succedent)

@[simp, grind =] lemma nonstdLEwuzItDIsWeaklyComplete_iff (α : Type u) :
    NonstdLEwuzItDIsWeaklyComplete α ↔ ∀ (s : Sequent (ItDFormula α)),
      (∀ (W : Type u) (M : ItDNonstdSquareRModel α W), M.SatisfiesSequent s) →
      LEwuzItDDeriv ∅ s.antecedent s.succedent := by
  simp only [NonstdLEwuzItDIsWeaklyComplete, isWeaklyComplete_iff, Set.mem_univ,
    forall_true_left, Sigma.forall]

/-- Semantic entailment for `ConstFreeItDFormula` over all `ItDSquareRModel`. -/
def ItDSquareSemanticallyEntails {α : Type u} (H : Set (Sequent (ConstFreeItDFormula α)))
    (s : Sequent (ConstFreeItDFormula α)) : Prop :=
  SemanticallyEntails (Mod := Σ W : Type u, ItDSquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesSequent t) H s

@[simp, grind =] lemma itDSquareSemanticallyEntails_iff {α : Type u}
    (H : Set (Sequent (ConstFreeItDFormula α))) (s : Sequent (ConstFreeItDFormula α)) :
    ItDSquareSemanticallyEntails H s ↔ ∀ (W : Type u) (M : ItDSquareRModel α W),
      (∀ h ∈ H, M.SatisfiesSequent h) → M.SatisfiesSequent s := by
  rw [ItDSquareSemanticallyEntails, semanticallyEntails_iff, Sigma.forall]; simp

/-- Strong soundness predicate for $\mathbf{L}^\Lambda\wedge\mathrm{ItD}$. -/
def LEwItDIsStronglySound (α : Type u) : Prop :=
  IsStronglySound (Mod := Σ W : Type u, ItDSquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesSequent t) (fun H s => LEwItDDeriv H s.antecedent s.succedent)

/-- Weak soundness predicate for $\mathbf{L}^\Lambda\wedge\mathrm{ItD}$. -/
def LEwItDIsWeaklySound (α : Type u) : Prop :=
  IsWeaklySound (Mod := Σ W : Type u, ItDSquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesSequent t) (fun H s => LEwItDDeriv H s.antecedent s.succedent)

/-- Strong completeness predicate for $\mathbf{L}^\Lambda\wedge\mathrm{ItD}$. -/
def LEwItDIsStronglyComplete (α : Type u) : Prop :=
  IsStronglyComplete (Mod := Σ W : Type u, ItDSquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesSequent t) (fun H s => LEwItDDeriv H s.antecedent s.succedent)

@[simp, grind =] lemma lewItDIsStronglyComplete_iff (α : Type u) :
    LEwItDIsStronglyComplete α ↔
      ∀ (H : Set (Sequent (ConstFreeItDFormula α))) (s : Sequent (ConstFreeItDFormula α)),
        ItDSquareSemanticallyEntails H s → LEwItDDeriv H s.antecedent s.succedent := Iff.rfl

/-- Weak completeness predicate for $\mathbf{L}^\Lambda\wedge\mathrm{ItD}$. -/
def LEwItDIsWeaklyComplete (α : Type u) : Prop :=
  IsWeaklyComplete (Mod := Σ W : Type u, ItDSquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesSequent t) (fun H s => LEwItDDeriv H s.antecedent s.succedent)

@[simp, grind =] lemma lewItDIsWeaklyComplete_iff (α : Type u) :
    LEwItDIsWeaklyComplete α ↔ ∀ (s : Sequent (ConstFreeItDFormula α)),
      (∀ (W : Type u) (M : ItDSquareRModel α W), M.SatisfiesSequent s) →
      LEwItDDeriv ∅ s.antecedent s.succedent := by
  simp only [LEwItDIsWeaklyComplete, isWeaklyComplete_iff, Set.mem_univ, forall_true_left,
    Sigma.forall]

/-- Universe-polymorphic strong soundness of `LEwuzItDDeriv` in any `ItDNonstdSquareRModel`. -/
theorem LEwuzItDDeriv.sound {α : Type u} {W : Type w} (M : ItDNonstdSquareRModel α W)
    {H : Set (Sequent (ItDFormula α))} (hSat : ∀ s ∈ H, M.SatisfiesSequent s)
    {Φ : List (ItDFormula α)} {B : ItDFormula α} (hd : LEwuzItDDeriv H Φ B) :
    M.SatisfiesSequent ⟨Φ, B⟩ := by
  rw [ItDNonstdSquareRModel.satisfiesSequent_iff]
  induction hd with
  | hyp hs => exact hSat _ hs
  | axId A => simp [evalAntecedentSquare_singleton]
  | cut _ _ ih₁ ih₂ =>
    simp only [evalAntecedentSquare_append, evalAntecedentSquare_cons] at ih₂ ⊢
    rw [SetRel.comp_assoc]
    exact (SetRel.comp_subset_comp_right (SetRel.comp_subset_comp_left ih₁)).trans ih₂
  | @ldivL Γ Φ Δ A B C _ _ ih₁ ih₂ =>
    simp only [evalAntecedentSquare_append, evalAntecedentSquare_cons, M.val_ldiv] at ih₂ ⊢
    rw [SetRel.comp_assoc]
    exact (SetRel.comp_subset_comp_right <| by
      rw [← SetRel.comp_assoc]
      exact SetRel.comp_subset_comp_left
        ((SetRel.comp_subset_comp_left ih₁).trans (comp_sqLdiv_subset (M.val A) (M.val B)))).trans
      ih₂
  | ldivR _ ih =>
    simp only [evalAntecedentSquare_cons] at ih; rw [M.val_ldiv]
    exact comp_subset_iff_subset_sqLdiv.mp ih
  | mulL _ ih =>
    simpa only [evalAntecedentSquare_append, evalAntecedentSquare_cons, M.val_mul,
      SetRel.comp_assoc] using ih
  | @rdivL Γ Φ Δ A B C _ _ ih₁ ih₂ =>
    simp only [evalAntecedentSquare_append, evalAntecedentSquare_cons, M.val_rdiv] at ih₂ ⊢
    rw [SetRel.comp_assoc, SetRel.comp_assoc]
    exact (SetRel.comp_subset_comp_right <| by
      rw [← SetRel.comp_assoc]
      exact SetRel.comp_subset_comp_left
        ((SetRel.comp_subset_comp_right ih₁).trans (sqRdiv_comp_subset (M.val B) (M.val A)))).trans
      ih₂
  | rdivR _ ih =>
    simp only [evalAntecedentSquare_append, evalAntecedentSquare_singleton] at ih
    rw [M.val_rdiv]; exact comp_subset_iff_subset_sqRdiv.mp ih
  | mulR _ _ ih₁ ih₂ =>
    simpa only [evalAntecedentSquare_append, M.val_mul] using SetRel.comp_subset_comp ih₁ ih₂
  | interL1 _ ih =>
    simp only [evalAntecedentSquare_append, evalAntecedentSquare_cons, M.val_inter] at ih ⊢
    exact (SetRel.comp_subset_comp_right (SetRel.comp_subset_comp_left Set.inter_subset_left)).trans
      ih
  | interL2 _ ih =>
    simp only [evalAntecedentSquare_append, evalAntecedentSquare_cons, M.val_inter] at ih ⊢
    exact (SetRel.comp_subset_comp_right
      (SetRel.comp_subset_comp_left Set.inter_subset_right)).trans ih
  | interR _ _ ih₁ ih₂ => simpa only [M.val_inter] using Set.subset_inter ih₁ ih₂
  | @zeroL Γ Δ C =>
    rw [M.evalAntecedentSquare_append_zero Γ Δ]
    exact M.zeroRel_isZero.subset_mem (M.val_mem C)
  | @oneL Γ Δ C _ ih =>
    by_cases hne : Γ ≠ [] ∨ Δ ≠ []
    · rw [M.evalAntecedentSquare_append_one_of_ne hne]; exact ih
    · push Not at hne; rcases hne with ⟨rfl, rfl⟩
      simp only [List.nil_append, evalAntecedentSquare_cons, evalAntecedentSquare_nil,
        M.val_one, SetRel.comp_id] at ih ⊢
      exact (familyUnit_subset_iff_id_subset M.relClosed M.unitRel_isUnit (M.val_mem C)).mpr ih
  | oneR =>
    simp only [evalAntecedentSquare_nil, M.val_one]
    exact id_subset_familyUnit M.relClosed M.unitRel_isUnit
  | @iterLdivL Γ Δ A B C Φs _ _ ih₁ ih₂ =>
    simp only [evalAntecedentSquare_append, evalAntecedentSquare_cons, M.val_iterLdiv] at ih₂ ⊢
    have hFlat : evalAntecedentSquare M.val Φs.flatten ⊆ relStar (M.val A) :=
      evalAntecedentSquare_flatten_subset_relStar M.val Φs ih₁
    rw [SetRel.comp_assoc]
    exact (SetRel.comp_subset_comp_right <| by
      rw [← SetRel.comp_assoc]
      exact SetRel.comp_subset_comp_left
        ((SetRel.comp_subset_comp_left hFlat).trans
          (comp_sqLdiv_subset (relStar (M.val A)) (M.val B)))).trans ih₂
  | @iterLdivR Φ A B _ ih =>
    rw [M.val_iterLdiv, ← comp_subset_iff_subset_sqLdiv]
    rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
    obtain ⟨n, hn⟩ := (mem_relStar_iff_exists_replicate M.val A x y).mp hxy
    have hComp : (x, z) ∈ evalAntecedentSquare M.val (List.replicate n A ++ Φ) := by
      rw [evalAntecedentSquare_append, SetRel.mem_comp]; exact ⟨y, hn, hyz⟩
    exact ih n hComp
  | @iterRdivL Γ Δ A B C Φs _ _ ih₁ ih₂ =>
    simp only [evalAntecedentSquare_append, evalAntecedentSquare_cons, M.val_iterRdiv] at ih₂ ⊢
    have hFlat : evalAntecedentSquare M.val Φs.flatten ⊆ relStar (M.val A) :=
      evalAntecedentSquare_flatten_subset_relStar M.val Φs ih₁
    rw [SetRel.comp_assoc, SetRel.comp_assoc]
    exact (SetRel.comp_subset_comp_right <| by
      rw [← SetRel.comp_assoc]
      exact SetRel.comp_subset_comp_left
        ((SetRel.comp_subset_comp_right hFlat).trans
          (sqRdiv_comp_subset (M.val B) (relStar (M.val A))))).trans ih₂
  | @iterRdivR Φ A B _ ih =>
    rw [M.val_iterRdiv, ← comp_subset_iff_subset_sqRdiv]
    rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
    obtain ⟨n, hn⟩ := (mem_relStar_iff_exists_replicate M.val A y z).mp hyz
    have hComp : (x, z) ∈ evalAntecedentSquare M.val (Φ ++ List.replicate n A) := by
      rw [evalAntecedentSquare_append, SetRel.mem_comp]; exact ⟨y, hxy, hn⟩
    exact ih n hComp

/-- Strong soundness of $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$. -/
theorem lewuzItD_isStronglySound (α : Type u) : NonstdLEwuzItDIsStronglySound α := by
  intro H s hd
  rw [semanticallyEntails_iff]
  simp only [Set.mem_univ, forall_true_left, Sigma.forall]
  intro W M hSat
  exact hd.sound M hSat

/-- Weak soundness of $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$. -/
theorem lewuzItD_isWeaklySound (α : Type u) : NonstdLEwuzItDIsWeaklySound α :=
  (lewuzItD_isStronglySound α).isWeaklySound

/-- Universe-polymorphic strong soundness of `LEwItDDeriv` in any `ItDSquareRModel`. -/
theorem LEwItDDeriv.sound {α : Type u} {W : Type w} (M : ItDSquareRModel α W)
    {H : Set (Sequent (ConstFreeItDFormula α))} (hSat : ∀ s ∈ H, M.SatisfiesSequent s)
    {Φ : List (ConstFreeItDFormula α)} {B : ConstFreeItDFormula α} (hd : LEwItDDeriv H Φ B) :
    M.SatisfiesSequent ⟨Φ, B⟩ := by
  rw [ItDSquareRModel.satisfiesSequent_iff]
  induction hd with
  | hyp hs => exact hSat _ hs
  | axId A => simp [evalAntecedentSquare_singleton]
  | cut _ _ ih₁ ih₂ =>
    simp only [evalAntecedentSquare_append, evalAntecedentSquare_cons] at ih₂ ⊢
    rw [SetRel.comp_assoc]
    exact (SetRel.comp_subset_comp_right (SetRel.comp_subset_comp_left ih₁)).trans ih₂
  | @ldivL Γ Φ Δ A B C _ _ ih₁ ih₂ =>
    simp only [evalAntecedentSquare_append, evalAntecedentSquare_cons, M.val_ldiv] at ih₂ ⊢
    rw [SetRel.comp_assoc]
    exact (SetRel.comp_subset_comp_right <| by
      rw [← SetRel.comp_assoc]
      exact SetRel.comp_subset_comp_left
        ((SetRel.comp_subset_comp_left ih₁).trans (comp_sqLdiv_subset (M.val A) (M.val B)))).trans
      ih₂
  | ldivR _ ih =>
    simp only [evalAntecedentSquare_cons] at ih; rw [M.val_ldiv]
    exact comp_subset_iff_subset_sqLdiv.mp ih
  | mulL _ ih =>
    simpa only [evalAntecedentSquare_append, evalAntecedentSquare_cons, M.val_mul,
      SetRel.comp_assoc] using ih
  | @rdivL Γ Φ Δ A B C _ _ ih₁ ih₂ =>
    simp only [evalAntecedentSquare_append, evalAntecedentSquare_cons, M.val_rdiv] at ih₂ ⊢
    rw [SetRel.comp_assoc, SetRel.comp_assoc]
    exact (SetRel.comp_subset_comp_right <| by
      rw [← SetRel.comp_assoc]
      exact SetRel.comp_subset_comp_left
        ((SetRel.comp_subset_comp_right ih₁).trans (sqRdiv_comp_subset (M.val B) (M.val A)))).trans
      ih₂
  | rdivR _ ih =>
    simp only [evalAntecedentSquare_append, evalAntecedentSquare_singleton] at ih
    rw [M.val_rdiv]; exact comp_subset_iff_subset_sqRdiv.mp ih
  | mulR _ _ ih₁ ih₂ =>
    simpa only [evalAntecedentSquare_append, M.val_mul] using SetRel.comp_subset_comp ih₁ ih₂
  | interL1 _ ih =>
    simp only [evalAntecedentSquare_append, evalAntecedentSquare_cons, M.val_inter] at ih ⊢
    exact (SetRel.comp_subset_comp_right (SetRel.comp_subset_comp_left Set.inter_subset_left)).trans
      ih
  | interL2 _ ih =>
    simp only [evalAntecedentSquare_append, evalAntecedentSquare_cons, M.val_inter] at ih ⊢
    exact (SetRel.comp_subset_comp_right
      (SetRel.comp_subset_comp_left Set.inter_subset_right)).trans ih
  | interR _ _ ih₁ ih₂ => simpa only [M.val_inter] using Set.subset_inter ih₁ ih₂
  | @iterLdivL Γ Δ A B C Φs _ _ ih₁ ih₂ =>
    simp only [evalAntecedentSquare_append, evalAntecedentSquare_cons, M.val_iterLdiv] at ih₂ ⊢
    have hFlat : evalAntecedentSquare M.val Φs.flatten ⊆ relStar (M.val A) :=
      evalAntecedentSquare_flatten_subset_relStar M.val Φs ih₁
    rw [SetRel.comp_assoc]
    exact (SetRel.comp_subset_comp_right <| by
      rw [← SetRel.comp_assoc]
      exact SetRel.comp_subset_comp_left
        ((SetRel.comp_subset_comp_left hFlat).trans
          (comp_sqLdiv_subset (relStar (M.val A)) (M.val B)))).trans ih₂
  | @iterLdivR Φ A B _ ih =>
    rw [M.val_iterLdiv, ← comp_subset_iff_subset_sqLdiv]
    rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
    obtain ⟨n, hn⟩ := (mem_relStar_iff_exists_replicate M.val A x y).mp hxy
    have hComp : (x, z) ∈ evalAntecedentSquare M.val (List.replicate n A ++ Φ) := by
      rw [evalAntecedentSquare_append, SetRel.mem_comp]; exact ⟨y, hn, hyz⟩
    exact ih n hComp
  | @iterRdivL Γ Δ A B C Φs _ _ ih₁ ih₂ =>
    simp only [evalAntecedentSquare_append, evalAntecedentSquare_cons, M.val_iterRdiv] at ih₂ ⊢
    have hFlat : evalAntecedentSquare M.val Φs.flatten ⊆ relStar (M.val A) :=
      evalAntecedentSquare_flatten_subset_relStar M.val Φs ih₁
    rw [SetRel.comp_assoc, SetRel.comp_assoc]
    exact (SetRel.comp_subset_comp_right <| by
      rw [← SetRel.comp_assoc]
      exact SetRel.comp_subset_comp_left
        ((SetRel.comp_subset_comp_right hFlat).trans
          (sqRdiv_comp_subset (M.val B) (relStar (M.val A))))).trans ih₂
  | @iterRdivR Φ A B _ ih =>
    rw [M.val_iterRdiv, ← comp_subset_iff_subset_sqRdiv]
    rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
    obtain ⟨n, hn⟩ := (mem_relStar_iff_exists_replicate M.val A y z).mp hyz
    have hComp : (x, z) ∈ evalAntecedentSquare M.val (Φ ++ List.replicate n A) := by
      rw [evalAntecedentSquare_append, SetRel.mem_comp]; exact ⟨y, hxy, hn⟩
    exact ih n hComp

/-- Strong soundness of $\mathbf{L}^\Lambda\wedge\mathrm{ItD}$ w.r.t. standard square
R-models (`Rmod_unit_jour.tex` line 849). -/
theorem lewItD_isStronglySound (α : Type u) : LEwItDIsStronglySound α := by
  intro H s hd
  rw [semanticallyEntails_iff]
  simp only [Set.mem_univ, forall_true_left, Sigma.forall]
  intro W M hSat
  exact hd.sound M hSat

/-- Weak soundness of $\mathbf{L}^\Lambda\wedge\mathrm{ItD}$ w.r.t. standard square
R-models (`Rmod_unit_jour.tex` line 849). -/
theorem lewItD_isWeaklySound (α : Type u) : LEwItDIsWeaklySound α :=
  (lewItD_isStronglySound α).isWeaklySound

/-! ### Non-Vacuity Witness over $\mathbb{Q}$ -/

private def qLt : SetRel ℚ ℚ := { p | p.1 < p.2 }
private def qLe : SetRel ℚ ℚ := { p | p.1 ≤ p.2 }
private def qFam : Set (SetRel ℚ ℚ) := {qLt, qLe}

private lemma mem_qLt (x y : ℚ) : (x, y) ∈ qLt ↔ x < y := by rw [qLt]; rfl
private lemma mem_qLe (x y : ℚ) : (x, y) ∈ qLe ↔ x ≤ y := by rw [qLe]; rfl
private lemma qBetween {x z : ℚ} (h : x < z) : ∃ y : ℚ, x < y ∧ y < z :=
  ⟨(x + z) / 2, by linarith, by linarith⟩

private lemma qLt_comp_qLe : SetRel.comp qLt qLe = qLt := by
  ext ⟨x, z⟩; simp only [SetRel.mem_comp, mem_qLt, mem_qLe]
  exact ⟨fun ⟨_, h1, h2⟩ => lt_of_lt_of_le h1 h2, fun h => ⟨z, h, le_rfl⟩⟩

private lemma qLe_comp_qLt : SetRel.comp qLe qLt = qLt := by
  ext ⟨x, z⟩; simp only [SetRel.mem_comp, mem_qLt, mem_qLe]
  exact ⟨fun ⟨_, h1, h2⟩ => lt_of_le_of_lt h1 h2, fun h => ⟨x, le_rfl, h⟩⟩

private lemma qLe_comp_qLe : SetRel.comp qLe qLe = qLe := by
  ext ⟨x, z⟩; simp only [SetRel.mem_comp, mem_qLe]
  exact ⟨fun ⟨_, h1, h2⟩ => le_trans h1 h2, fun h => ⟨x, le_rfl, h⟩⟩

private lemma isRelClosed_qFam : IsRelClosed qFam := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro R S hR hS <;>
    rcases hR with rfl | rfl <;> rcases hS with rfl | rfl
  · have hEq : SetRel.comp qLt qLt = qLt := by
      ext ⟨x, z⟩; simp only [SetRel.mem_comp, mem_qLt]
      exact ⟨fun ⟨_, h1, h2⟩ => lt_trans h1 h2, fun h => qBetween h⟩
    rw [hEq]; exact Or.inl rfl
  · rw [qLt_comp_qLe]; exact Or.inl rfl
  · rw [qLe_comp_qLt]; exact Or.inl rfl
  · rw [qLe_comp_qLe]; exact Or.inr rfl
  · have hEq : sqLdiv qLt qLt = qLe := Set.Subset.antisymm
      (fun ⟨y, z⟩ h => le_of_not_gt fun hzy => lt_irrefl z (h.2 z ((mem_qLt z y).mpr hzy)))
      (comp_subset_iff_subset_sqLdiv.mp qLt_comp_qLe.subset)
    rw [hEq]; exact Or.inr rfl
  · have hEq : sqLdiv qLt qLe = qLe := Set.Subset.antisymm
      (fun ⟨y, z⟩ h => le_of_not_gt fun hzy => let ⟨x, hzx, hxy⟩ := qBetween hzy
        not_le_of_gt hzx (h.2 x ((mem_qLt x y).mpr hxy)))
      (comp_subset_iff_subset_sqLdiv.mp (qLt_comp_qLe.subset.trans
        (fun _ h => (mem_qLe _ _).mpr (le_of_lt ((mem_qLt _ _).mp h)))))
    rw [hEq]; exact Or.inr rfl
  · have hEq : sqLdiv qLe qLt = qLt := Set.Subset.antisymm
      (fun ⟨y, z⟩ h => h.2 y ((mem_qLe y y).mpr le_rfl))
      (comp_subset_iff_subset_sqLdiv.mp qLe_comp_qLt.subset)
    rw [hEq]; exact Or.inl rfl
  · have hEq : sqLdiv qLe qLe = qLe := Set.Subset.antisymm
      (fun ⟨y, z⟩ h => h.2 y ((mem_qLe y y).mpr le_rfl))
      (comp_subset_iff_subset_sqLdiv.mp qLe_comp_qLe.subset)
    rw [hEq]; exact Or.inr rfl
  · have hEq : sqRdiv qLt qLt = qLe := Set.Subset.antisymm
      (fun ⟨x, y⟩ h => le_of_not_gt fun hyx => lt_irrefl x (h.2 x ((mem_qLt y x).mpr hyx)))
      (comp_subset_iff_subset_sqRdiv.mp qLe_comp_qLt.subset)
    rw [hEq]; exact Or.inr rfl
  · have hEq : sqRdiv qLt qLe = qLt := Set.Subset.antisymm
      (fun ⟨x, y⟩ h => h.2 y ((mem_qLe y y).mpr le_rfl))
      (comp_subset_iff_subset_sqRdiv.mp qLt_comp_qLe.subset)
    rw [hEq]; exact Or.inl rfl
  · have hEq : sqRdiv qLe qLt = qLe := Set.Subset.antisymm
      (fun ⟨x, y⟩ h => le_of_not_gt fun hyx => let ⟨z, hyz, hzx⟩ := qBetween hyx
        not_le_of_gt hzx (h.2 z ((mem_qLt y z).mpr hyz)))
      (comp_subset_iff_subset_sqRdiv.mp (qLe_comp_qLt.subset.trans
        (fun _ h => (mem_qLe _ _).mpr (le_of_lt ((mem_qLt _ _).mp h)))))
    rw [hEq]; exact Or.inr rfl
  · have hEq : sqRdiv qLe qLe = qLe := Set.Subset.antisymm
      (fun ⟨x, y⟩ h => h.2 y ((mem_qLe y y).mpr le_rfl))
      (comp_subset_iff_subset_sqRdiv.mp qLe_comp_qLe.subset)
    rw [hEq]; exact Or.inr rfl
  · rw [Set.inter_self]; exact Or.inl rfl
  · rw [Set.inter_eq_left.mpr fun _ h => (mem_qLe _ _).mpr (le_of_lt h)]; exact Or.inl rfl
  · rw [Set.inter_eq_right.mpr fun _ h => (mem_qLe _ _).mpr (le_of_lt h)]; exact Or.inl rfl
  · rw [Set.inter_self]; exact Or.inr rfl

private lemma relStar_qLt : relStar qLt = qLe := by
  ext ⟨x, y⟩; rw [mem_relStar, mem_qLe]; constructor
  · intro h; induction h with
    | refl => exact le_rfl
    | tail _ hbc ih => exact ih.trans (le_of_lt hbc)
  · intro h; rcases lt_or_eq_of_le h with hlt | rfl
    · exact .single hlt
    · exact .refl

private lemma relStar_qLe : relStar qLe = qLe := by
  ext ⟨x, y⟩; rw [mem_relStar, mem_qLe]; constructor
  · intro h; induction h with
    | refl => exact le_rfl
    | tail _ hbc ih => exact ih.trans hbc
  · intro h; exact .single h

private lemma qFam_iter_closed ⦃R S : SetRel ℚ ℚ⦄ (hR : R ∈ qFam) (hS : S ∈ qFam) :
    sqLdiv (relStar R) S ∈ qFam ∧ sqRdiv S (relStar R) ∈ qFam := by
  have hStar : relStar R = qLe := by
    rcases hR with rfl | rfl
    · exact relStar_qLt
    · exact relStar_qLe
  rw [hStar]
  exact ⟨isRelClosed_qFam.sqLdiv_mem (Or.inr rfl) hS, isRelClosed_qFam.sqRdiv_mem hS (Or.inr rfl)⟩

/-- Non-vacuity witness for `ItDNonstdSquareRModel`: on $W = \mathbb{Q}$ with $\mathcal{A} =
\{(<), (\le)\}$, $U_{\mathcal{A}} = (\le) \neq \delta$, $Z_{\mathcal{A}} = (<) \neq \varnothing$,
and $Z_{\mathcal{A}} \neq U_{\mathcal{A}}$. -/
theorem exists_itDNonstdSquareRModel_nontrivial (α : Type u) :
    ∃ (W : Type) (M : ItDNonstdSquareRModel α W),
      M.unitRel ≠ SetRel.id ∧ M.zeroRel ≠ ∅ ∧ M.zeroRel ≠ M.unitRel := by
  have hU : IsFamilyUnit qFam qLe := ⟨Or.inr rfl,
    fun {_} h => by
      rcases h with rfl | rfl
      · exact qLe_comp_qLt
      · exact qLe_comp_qLe,
    fun {_} h => by
      rcases h with rfl | rfl
      · exact qLt_comp_qLe
      · exact qLe_comp_qLe⟩
  have hZ : IsFamilyZero qFam qLt := ⟨Or.inl rfl, fun {_} h => by
    rcases h with rfl | rfl
    · exact Set.Subset.rfl
    · exact fun ⟨x, y⟩ h => (mem_qLe x y).mpr (le_of_lt ((mem_qLt x y).mp h))⟩
  have hv₀ : ∀ _ : α, qLt ∈ qFam := fun _ => Or.inl rfl
  refine ⟨ℚ, ItDNonstdSquareRModel.ofAtomVal qFam isRelClosed_qFam qFam_iter_closed
    qLe hU qLt hZ (fun _ => qLt) hv₀, ?_, ?_, ?_⟩
  · intro hEq; rw [ItDNonstdSquareRModel.ofAtomVal_unitRel] at hEq
    have h01 : ((0 : ℚ), (1 : ℚ)) ∈ qLe := (mem_qLe 0 1).mpr (by norm_num)
    rw [hEq, SetRel.mem_id] at h01; exact absurd h01 (by norm_num)
  · intro hEq; rw [ItDNonstdSquareRModel.ofAtomVal_zeroRel] at hEq
    have h01 : ((0 : ℚ), (1 : ℚ)) ∈ qLt := (mem_qLt 0 1).mpr (by norm_num)
    rw [hEq] at h01; exact h01
  · intro hEq
    rw [ItDNonstdSquareRModel.ofAtomVal_zeroRel, ItDNonstdSquareRModel.ofAtomVal_unitRel] at hEq
    have h00 : ((0 : ℚ), (0 : ℚ)) ∈ qLe := (mem_qLe 0 0).mpr (by norm_num)
    rw [← hEq, mem_qLt] at h00; exact lt_irrefl (0 : ℚ) h00

/-! ### Universal Model and Weak Completeness (Theorem 5.1) -/

/-- Universal valuation
$v(A) = \{(x, y) \in E \mid
\vdash_{\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}} \ell(x, y) \to A\}$
on a labelled graph `G` over `itDGraphSystem α`. -/
def itDUnivVal {α : Type u} (G : FiniteRelGraph (itDGraphSystem α))
    (A : ItDFormula α) : SetRel G.V G.V :=
  { p | p ∈ G.E ∧ LEwuzItDDeriv ∅ [G.ℓ p.1 p.2] A }

theorem itDUnivVal_def {α : Type u} (G : FiniteRelGraph (itDGraphSystem α))
    (A : ItDFormula α) :
    itDUnivVal G A = { p : G.V × G.V | p ∈ G.E ∧ LEwuzItDDeriv ∅ [G.ℓ p.1 p.2] A } := by
  rw [itDUnivVal]

@[simp, grind =] theorem mem_itDUnivVal {α : Type u} (G : FiniteRelGraph (itDGraphSystem α))
    (A : ItDFormula α) (x y : G.V) :
    (x, y) ∈ itDUnivVal G A ↔ (x, y) ∈ G.E ∧ LEwuzItDDeriv ∅ [G.ℓ x y] A := by
  rw [itDUnivVal]; rfl

/-- Closed relation family $\mathcal{A} = \{v(A) \mid A \in \mathrm{ItDFm}\}$ generated by
`itDUnivVal G`. -/
def itDUnivFamily {α : Type u} (G : FiniteRelGraph (itDGraphSystem α)) : Set (SetRel G.V G.V) :=
  Set.range (itDUnivVal G)

theorem itDUnivFamily_def {α : Type u} (G : FiniteRelGraph (itDGraphSystem α)) :
    itDUnivFamily G = Set.range (itDUnivVal G) := by
  rw [itDUnivFamily]

@[simp, grind =] theorem mem_itDUnivFamily {α : Type u} (G : FiniteRelGraph (itDGraphSystem α))
    (R : SetRel G.V G.V) : R ∈ itDUnivFamily G ↔ ∃ A : ItDFormula α, itDUnivVal G A = R := by
  rw [itDUnivFamily]; rfl

private lemma itD_graph_cdot1 {α : Type u} (G : FiniteRelGraph (itDGraphSystem α))
    {x y z : G.V} (hxy : (x, y) ∈ G.E) (hyz : (y, z) ∈ G.E) :
    LEwuzItDDeriv ∅ [G.ℓ x z] (.mul (G.ℓ x y) (G.ℓ y z)) := by
  simpa only [itDGraphSystem_prov, itDGraphSystem_mul] using G.cdot1 x y z hxy hyz

/-- Product homomorphism law for `itDUnivVal`. -/
theorem itDUnivVal_mul {α : Type u} (G : FiniteRelGraph (itDGraphSystem α))
    (hC2 : G.HasCdot2) (B C : ItDFormula α) :
    itDUnivVal G (.mul B C) = SetRel.comp (itDUnivVal G B) (itDUnivVal G C) := by
  ext ⟨x, z⟩
  rw [mem_itDUnivVal, SetRel.mem_comp]
  constructor
  · rintro ⟨hxz, hderiv⟩
    rw [FiniteRelGraph.hasCdot2_iff] at hC2
    have hprov : (itDGraphSystem α).prov (G.ℓ x z) ((itDGraphSystem α).mul B C) := by
      simpa only [itDGraphSystem_prov, itDGraphSystem_mul] using hderiv
    obtain ⟨y, hxy, hyz, hB, hC⟩ := hC2 x z B C hxz hprov
    rw [itDGraphSystem_prov] at hB hC
    exact ⟨y, (mem_itDUnivVal G B x y).mpr ⟨hxy, hB⟩, (mem_itDUnivVal G C y z).mpr ⟨hyz, hC⟩⟩
  · rintro ⟨y, hxyB, hyzC⟩
    rw [mem_itDUnivVal] at hxyB hyzC
    rcases hxyB with ⟨hxy, hB⟩; rcases hyzC with ⟨hyz, hC⟩
    refine ⟨@SetRel.trans _ G.E x y z G.trans hxy hyz, ?_⟩
    exact LEwuzItDDeriv.cutHead (itD_graph_cdot1 G hxy hyz)
      (.mulL (Γ := []) (Δ := []) (.mulR (Φ := [G.ℓ x y]) (Δ := [G.ℓ y z]) hB hC))

/-- Left-division homomorphism law for `itDUnivVal`. -/
theorem itDUnivVal_ldiv {α : Type u} (G : FiniteRelGraph (itDGraphSystem α))
    (A B : ItDFormula α) :
    itDUnivVal G (.ldiv A B) = sqLdiv (itDUnivVal G A) (itDUnivVal G B) := by
  ext ⟨y, z⟩
  rw [mem_itDUnivVal, sqLdiv_def, relLdiv_def]
  simp only [Set.mem_univ, true_and]
  constructor
  · rintro ⟨hyz, hderiv⟩ x hxA
    rw [mem_itDUnivVal] at hxA ⊢
    rcases hxA with ⟨hxy, hA⟩
    refine ⟨@SetRel.trans _ G.E x y z G.trans hxy hyz, ?_⟩
    have hev : LEwuzItDDeriv ∅ [G.ℓ x y, G.ℓ y z] B :=
      LEwuzItDDeriv.cut (Γ := [G.ℓ x y]) (Δ := []) hderiv
        (LEwuzItDDeriv.cut (Γ := []) (Δ := [.ldiv A B]) hA (LEwuzItDDeriv.ldiv_eval_seq A B))
    exact LEwuzItDDeriv.cutHead (itD_graph_cdot1 G hxy hyz) (.mulL (Γ := []) (Δ := []) hev)
  · intro hsq
    obtain ⟨x, hxy, hℓxy, hxz_iff, hℓxz⟩ := G.aprev_singleton y z A
    rw [itDGraphSystem_mul, itDGraphSystem_one] at hℓxy
    have hxA : (x, y) ∈ itDUnivVal G A :=
      (mem_itDUnivVal G A x y).mpr ⟨hxy, hℓxy ▸ LEwuzItDDeriv.mul_one_to A⟩
    have hxB := (mem_itDUnivVal G B x z).mp (hsq x hxA)
    have hyz : (y, z) ∈ G.E := hxz_iff.mp hxB.1
    refine ⟨hyz, ?_⟩
    have hℓxz' : G.ℓ x z = .mul A (G.ℓ y z) := by
      simpa only [itDGraphSystem_mul] using hℓxz hyz
    have hB : LEwuzItDDeriv ∅ [.mul A (G.ℓ y z)] B := hℓxz' ▸ hxB.2
    exact .ldivR (LEwuzItDDeriv.cutHead
      (.mulR (Φ := [A]) (Δ := [G.ℓ y z]) (.axId A) (.axId (G.ℓ y z))) hB)

/-- Right-division homomorphism law for `itDUnivVal`. -/
theorem itDUnivVal_rdiv {α : Type u} (G : FiniteRelGraph (itDGraphSystem α))
    (B A : ItDFormula α) :
    itDUnivVal G (.rdiv B A) = sqRdiv (itDUnivVal G B) (itDUnivVal G A) := by
  ext ⟨x, y⟩
  rw [mem_itDUnivVal, sqRdiv_def, relRdiv_def]
  simp only [Set.mem_univ, true_and]
  constructor
  · rintro ⟨hxy, hderiv⟩ z hzA
    rw [mem_itDUnivVal] at hzA ⊢
    rcases hzA with ⟨hyz, hA⟩
    refine ⟨@SetRel.trans _ G.E x y z G.trans hxy hyz, ?_⟩
    have hev : LEwuzItDDeriv ∅ [G.ℓ x y, G.ℓ y z] B :=
      LEwuzItDDeriv.cut (Γ := []) (Δ := [G.ℓ y z]) hderiv
        (LEwuzItDDeriv.cut (Γ := [.rdiv B A]) (Δ := []) hA (LEwuzItDDeriv.rdiv_eval_seq B A))
    exact LEwuzItDDeriv.cutHead (itD_graph_cdot1 G hxy hyz) (.mulL (Γ := []) (Δ := []) hev)
  · intro hsq
    obtain ⟨z, hyz, hℓyz, hxz_iff, hℓxz⟩ := G.asucc_singleton x y A
    rw [itDGraphSystem_mul, itDGraphSystem_one] at hℓyz
    have hzA : (y, z) ∈ itDUnivVal G A :=
      (mem_itDUnivVal G A y z).mpr ⟨hyz, hℓyz ▸ LEwuzItDDeriv.one_mul_to A⟩
    have hxB := (mem_itDUnivVal G B x z).mp (hsq z hzA)
    have hxy : (x, y) ∈ G.E := hxz_iff.mp hxB.1
    refine ⟨hxy, ?_⟩
    have hℓxz' : G.ℓ x z = .mul (G.ℓ x y) A := by
      simpa only [itDGraphSystem_mul] using hℓxz hxy
    have hB : LEwuzItDDeriv ∅ [.mul (G.ℓ x y) A] B := hℓxz' ▸ hxB.2
    exact .rdivR (LEwuzItDDeriv.cutHead (Δ := [])
      (.mulR (Φ := [G.ℓ x y]) (Δ := [A]) (.axId (G.ℓ x y)) (.axId A)) hB)

/-- Intersection homomorphism law for `itDUnivVal`. -/
theorem itDUnivVal_inter {α : Type u} (G : FiniteRelGraph (itDGraphSystem α))
    (A B : ItDFormula α) :
    itDUnivVal G (.inter A B) = itDUnivVal G A ∩ itDUnivVal G B := by
  ext ⟨x, y⟩
  simp only [mem_itDUnivVal, Set.mem_inter_iff]
  exact ⟨fun ⟨hxy, h⟩ =>
    ⟨⟨hxy, LEwuzItDDeriv.cutHead h (LEwuzItDDeriv.inter_elim_left A B)⟩,
     ⟨hxy, LEwuzItDDeriv.cutHead h (LEwuzItDDeriv.inter_elim_right A B)⟩⟩,
    fun ⟨⟨hxy, hA⟩, ⟨_, hB⟩⟩ => ⟨hxy, .interR hA hB⟩⟩

private lemma itDUnivVal_iterMul_of_replicate {α : Type u} (G : FiniteRelGraph (itDGraphSystem α))
    (A : ItDFormula α) : ∀ {n : ℕ} {x y : G.V},
      (x, y) ∈ evalAntecedentSquare (itDUnivVal G) (List.replicate n A) →
      (x, y) ∈ G.E ∧ LEwuzItDDeriv ∅ [G.ℓ x y] (A.iterMul n)
  | 0, x, y, h => by
    rw [List.replicate_zero, evalAntecedentSquare_nil, SetRel.mem_id] at h
    subst h
    refine ⟨@SetRel.refl _ G.E G.refl x, ?_⟩
    have hloop : G.ℓ x x = .one := by simpa only [itDGraphSystem_one] using G.loop_one x
    rw [hloop, ItDFormula.iterMul_zero]
    exact .axId .one
  | n + 1, x, y, h => by
    rw [List.replicate_succ, evalAntecedentSquare_cons, SetRel.mem_comp] at h
    rcases h with ⟨w, hxw, hwy⟩
    rw [mem_itDUnivVal] at hxw
    obtain ⟨hwyE, hwyD⟩ := itDUnivVal_iterMul_of_replicate G A hwy
    refine ⟨@SetRel.trans _ G.E x w y G.trans hxw.1 hwyE, ?_⟩
    rw [ItDFormula.iterMul_succ]
    exact LEwuzItDDeriv.cutHead (itD_graph_cdot1 G hxw.1 hwyE)
      (LEwuzItDDeriv.mul_mono hxw.2 hwyD)

private lemma graph_aprev_path {α : Type u} (G : FiniteRelGraph (itDGraphSystem α))
    (y z : G.V) (hyz : (y, z) ∈ G.E) (A : ItDFormula α) : ∀ n : ℕ,
      ∃ x : G.V, (x, y) ∈ relStar (itDUnivVal G A) ∧ (x, z) ∈ G.E ∧
        LEwuzItDDeriv ∅ (List.replicate n A ++ [G.ℓ y z]) (G.ℓ x z)
  | 0 => ⟨y, id_subset_relStar _ (SetRel.mem_id.mpr rfl), hyz, .axId (G.ℓ y z)⟩
  | n + 1 => by
    obtain ⟨x, hxy, hxz, hderiv⟩ := graph_aprev_path G y z hyz A n
    obtain ⟨x', hx'x, hℓx'x, hxz_iff, hℓx'z⟩ := G.aprev_singleton x z A
    rw [itDGraphSystem_mul, itDGraphSystem_one] at hℓx'x
    have hx'A : (x', x) ∈ itDUnivVal G A :=
      (mem_itDUnivVal G A x' x).mpr ⟨hx'x, hℓx'x ▸ LEwuzItDDeriv.mul_one_to A⟩
    have hx'y : (x', y) ∈ relStar (itDUnivVal G A) :=
      comp_relStar_subset (itDUnivVal G A) ⟨x, hx'A, hxy⟩
    have hx'z : (x', z) ∈ G.E := hxz_iff.mpr hxz
    have hℓx'z' : G.ℓ x' z = .mul A (G.ℓ x z) := by
      simpa only [itDGraphSystem_mul] using hℓx'z hxz
    refine ⟨x', hx'y, hx'z, ?_⟩
    rw [hℓx'z', List.replicate_succ, List.cons_append]
    exact .mulR (Φ := [A]) (Δ := List.replicate n A ++ [G.ℓ y z]) (.axId A) hderiv

private lemma graph_asucc_path {α : Type u} (G : FiniteRelGraph (itDGraphSystem α))
    (x y : G.V) (hxy : (x, y) ∈ G.E) (A : ItDFormula α) : ∀ n : ℕ,
      ∃ z : G.V, (y, z) ∈ relStar (itDUnivVal G A) ∧ (x, z) ∈ G.E ∧
        LEwuzItDDeriv ∅ ([G.ℓ x y] ++ List.replicate n A) (G.ℓ x z)
  | 0 => ⟨y, id_subset_relStar _ (SetRel.mem_id.mpr rfl), hxy, .axId (G.ℓ x y)⟩
  | n + 1 => by
    obtain ⟨z, hyz, hxz, hderiv⟩ := graph_asucc_path G x y hxy A n
    obtain ⟨z', hzz', hℓzz', hxz_iff, hℓxz'⟩ := G.asucc_singleton x z A
    rw [itDGraphSystem_mul, itDGraphSystem_one] at hℓzz'
    have hzA : (z, z') ∈ itDUnivVal G A :=
      (mem_itDUnivVal G A z z').mpr ⟨hzz', hℓzz' ▸ LEwuzItDDeriv.one_mul_to A⟩
    have hyz' : (y, z') ∈ relStar (itDUnivVal G A) :=
      relStar_comp_subset (itDUnivVal G A) ⟨z, hyz, hzA⟩
    have hxz' : (x, z') ∈ G.E := hxz_iff.mpr hxz
    have hℓxz'' : G.ℓ x z' = .mul (G.ℓ x z) A := by
      simpa only [itDGraphSystem_mul] using hℓxz' hxz
    refine ⟨z', hyz', hxz', ?_⟩
    rw [hℓxz'', List.replicate_succ', ← List.append_assoc]
    exact .mulR (Φ := [G.ℓ x y] ++ List.replicate n A) (Δ := [A]) hderiv (.axId A)

private lemma flatten_replicate_singleton {β : Type*} (n : ℕ) (A : β) :
    (List.replicate n [A]).flatten = List.replicate n A := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- Iterative left-division homomorphism law (`Rmod_unit_jour.tex` lines 858–878):
$v(A^* \backslash B) = (v(A))^* \backslash v(B)$. -/
theorem itDUnivVal_iterLdiv {α : Type u} (G : FiniteRelGraph (itDGraphSystem α))
    (A B : ItDFormula α) :
    itDUnivVal G (.iterLdiv A B) = sqLdiv (relStar (itDUnivVal G A)) (itDUnivVal G B) := by
  ext ⟨y, z⟩
  rw [mem_itDUnivVal, sqLdiv_def, relLdiv_def]
  simp only [Set.mem_univ, true_and]
  constructor
  · rintro ⟨hyz, hderiv⟩ x hxA
    rw [mem_relStar_iff_exists_replicate] at hxA
    obtain ⟨n, hn⟩ := hxA
    obtain ⟨hxy, hxyMul⟩ := itDUnivVal_iterMul_of_replicate G A hn
    rw [mem_itDUnivVal]
    refine ⟨@SetRel.trans _ G.E x y z G.trans hxy hyz, ?_⟩
    have hRepIter : LEwuzItDDeriv ∅ (List.replicate n A ++ [.iterLdiv A B]) B := by
      simpa [flatten_replicate_singleton] using
        LEwuzItDDeriv.iterLdivL (H := ∅) (Γ := []) (Δ := [])
          (List.replicate n [A])
          (fun i => by simp only [Fin.getElem_fin, List.getElem_replicate]; exact .axId A)
          (.axId B)
    have hMulIter : LEwuzItDDeriv ∅ [A.iterMul n, .iterLdiv A B] B :=
      (LEwuzItDDeriv.iterMul_antecedent_iff [] [.iterLdiv A B] A B n).mp
        (by simpa using hRepIter)
    have hev : LEwuzItDDeriv ∅ [G.ℓ x y, G.ℓ y z] B :=
      LEwuzItDDeriv.cut (Γ := [G.ℓ x y]) (Δ := []) hderiv
        (LEwuzItDDeriv.cut (Γ := []) (Δ := [.iterLdiv A B]) hxyMul hMulIter)
    exact LEwuzItDDeriv.cutHead (itD_graph_cdot1 G hxy hyz) (.mulL (Γ := []) (Δ := []) hev)
  · intro hsq
    have hyB := (mem_itDUnivVal G B y z).mp
      (hsq y (id_subset_relStar (itDUnivVal G A) (SetRel.mem_id.mpr rfl)))
    refine ⟨hyB.1, .iterLdivR fun n => ?_⟩
    obtain ⟨x, hxy, _, hℓxz⟩ := graph_aprev_path G y z hyB.1 A n
    have hxB := (mem_itDUnivVal G B x z).mp (hsq x hxy)
    simpa using LEwuzItDDeriv.cut (Γ := []) (Δ := []) hℓxz hxB.2

/-- Symmetric iterative right-division homomorphism law (`Rmod_unit_jour.tex` line 858):
$v(B / A^*) = v(B) / (v(A))^*$. -/
theorem itDUnivVal_iterRdiv {α : Type u} (G : FiniteRelGraph (itDGraphSystem α))
    (B A : ItDFormula α) :
    itDUnivVal G (.iterRdiv B A) = sqRdiv (itDUnivVal G B) (relStar (itDUnivVal G A)) := by
  ext ⟨x, y⟩
  rw [mem_itDUnivVal, sqRdiv_def, relRdiv_def]
  simp only [Set.mem_univ, true_and]
  constructor
  · rintro ⟨hxy, hderiv⟩ z hzA
    rw [mem_relStar_iff_exists_replicate] at hzA
    obtain ⟨n, hn⟩ := hzA
    obtain ⟨hyz, hyzMul⟩ := itDUnivVal_iterMul_of_replicate G A hn
    rw [mem_itDUnivVal]
    refine ⟨@SetRel.trans _ G.E x y z G.trans hxy hyz, ?_⟩
    have hRepIter : LEwuzItDDeriv ∅ (.iterRdiv B A :: List.replicate n A) B := by
      simpa [flatten_replicate_singleton] using
        LEwuzItDDeriv.iterRdivL (H := ∅) (Γ := []) (Δ := [])
          (List.replicate n [A])
          (fun i => by simp only [Fin.getElem_fin, List.getElem_replicate]; exact .axId A)
          (.axId B)
    have hMulIter : LEwuzItDDeriv ∅ [.iterRdiv B A, A.iterMul n] B :=
      (LEwuzItDDeriv.iterMul_antecedent_iff [.iterRdiv B A] [] A B n).mp
        (by simpa using hRepIter)
    have hev : LEwuzItDDeriv ∅ [G.ℓ x y, G.ℓ y z] B :=
      LEwuzItDDeriv.cut (Γ := []) (Δ := [G.ℓ y z]) hderiv
        (LEwuzItDDeriv.cut (Γ := [.iterRdiv B A]) (Δ := []) hyzMul hMulIter)
    exact LEwuzItDDeriv.cutHead (itD_graph_cdot1 G hxy hyz) (.mulL (Γ := []) (Δ := []) hev)
  · intro hsq
    have hxB := (mem_itDUnivVal G B x y).mp
      (hsq y (id_subset_relStar (itDUnivVal G A) (SetRel.mem_id.mpr rfl)))
    refine ⟨hxB.1, .iterRdivR fun n => ?_⟩
    obtain ⟨z, hyz, _, hℓxz⟩ := graph_asucc_path G x y hxB.1 A n
    have hxzB := (mem_itDUnivVal G B x z).mp (hsq z hyz)
    simpa using LEwuzItDDeriv.cut (Γ := []) (Δ := []) hℓxz hxzB.2

private lemma itDUnivVal_one_mul {α : Type u} (G : FiniteRelGraph (itDGraphSystem α))
    (A : ItDFormula α) : itDUnivVal G (.mul .one A) = itDUnivVal G A := by
  ext ⟨x, y⟩; simp only [mem_itDUnivVal]
  exact ⟨fun ⟨hxy, h⟩ => ⟨hxy, LEwuzItDDeriv.cutHead h (LEwuzItDDeriv.one_mul_to A)⟩,
    fun ⟨hxy, h⟩ => ⟨hxy, LEwuzItDDeriv.cutHead h (LEwuzItDDeriv.to_one_mul A)⟩⟩

private lemma itDUnivVal_mul_one {α : Type u} (G : FiniteRelGraph (itDGraphSystem α))
    (A : ItDFormula α) : itDUnivVal G (.mul A .one) = itDUnivVal G A := by
  ext ⟨x, y⟩; simp only [mem_itDUnivVal]
  exact ⟨fun ⟨hxy, h⟩ => ⟨hxy, LEwuzItDDeriv.cutHead h (LEwuzItDDeriv.mul_one_to A)⟩,
    fun ⟨hxy, h⟩ => ⟨hxy, LEwuzItDDeriv.cutHead h (LEwuzItDDeriv.to_mul_one A)⟩⟩

/-- Closure of `itDUnivFamily G` under $\circ$, $\backslash$, $/$, and $\cap$. -/
theorem itDUnivFamily_isRelClosed {α : Type u} (G : FiniteRelGraph (itDGraphSystem α))
    (hC2 : G.HasCdot2) : IsRelClosed (itDUnivFamily G) := by
  rw [isRelClosed_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    exact (mem_itDUnivFamily G _).mpr ⟨.mul A B, itDUnivVal_mul G hC2 A B⟩
  · rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    exact (mem_itDUnivFamily G _).mpr ⟨.ldiv A B, itDUnivVal_ldiv G A B⟩
  · rintro _ _ ⟨B, rfl⟩ ⟨A, rfl⟩
    exact (mem_itDUnivFamily G _).mpr ⟨.rdiv B A, itDUnivVal_rdiv G B A⟩
  · rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    exact (mem_itDUnivFamily G _).mpr ⟨.inter A B, itDUnivVal_inter G A B⟩

/-- `itDUnivVal G .one` is the $\mathcal{A}$-unit of `itDUnivFamily G`. -/
theorem itDUnivUnit_isUnit {α : Type u} (G : FiniteRelGraph (itDGraphSystem α))
    (hC2 : G.HasCdot2) : IsFamilyUnit (itDUnivFamily G) (itDUnivVal G .one) := by
  rw [isFamilyUnit_iff]
  refine ⟨(mem_itDUnivFamily G _).mpr ⟨.one, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨A, rfl⟩; rw [← itDUnivVal_mul G hC2 .one A, itDUnivVal_one_mul G A]
  · rintro _ ⟨A, rfl⟩; rw [← itDUnivVal_mul G hC2 A .one, itDUnivVal_mul_one G A]

/-- `itDUnivVal G .zero` is the $\mathcal{A}$-zero of `itDUnivFamily G`. -/
theorem itDUnivZero_isZero {α : Type u} (G : FiniteRelGraph (itDGraphSystem α)) :
    IsFamilyZero (itDUnivFamily G) (itDUnivVal G .zero) := by
  rw [isFamilyZero_iff]
  refine ⟨(mem_itDUnivFamily G _).mpr ⟨.zero, rfl⟩, ?_⟩
  rintro _ ⟨A, rfl⟩ ⟨x, y⟩ hxy
  rw [mem_itDUnivVal] at hxy ⊢
  exact ⟨hxy.1, LEwuzItDDeriv.cutHead hxy.2 (LEwuzItDDeriv.zero_to A)⟩

/-- Universal non-standard square R-model $\mathcal{M}_0^{\mathcal{A}}$ for iterative divisions
constructed from `G` with `hC2 : G.HasCdot2`. -/
def itDUnivModel {α : Type u} (G : FiniteRelGraph (itDGraphSystem α))
    (hC2 : G.HasCdot2) : ItDNonstdSquareRModel α G.V where
  nonempty := G.nonempty; family := itDUnivFamily G
  relClosed := itDUnivFamily_isRelClosed G hC2
  unitRel := itDUnivVal G .one; unitRel_isUnit := itDUnivUnit_isUnit G hC2
  zeroRel := itDUnivVal G .zero; zeroRel_isZero := itDUnivZero_isZero G
  val := itDUnivVal G; val_mem A := (mem_itDUnivFamily G _).mpr ⟨A, rfl⟩
  val_mul := itDUnivVal_mul G hC2; val_ldiv := itDUnivVal_ldiv G
  val_rdiv := itDUnivVal_rdiv G; val_inter := itDUnivVal_inter G
  val_one := rfl; val_zero := rfl
  val_iterLdiv := itDUnivVal_iterLdiv G; val_iterRdiv := itDUnivVal_iterRdiv G

@[simp, grind =] theorem itDUnivModel_val {α : Type u}
    (G : FiniteRelGraph (itDGraphSystem α)) (hC2 : G.HasCdot2) :
    (itDUnivModel G hC2).val = itDUnivVal G := by rw [itDUnivModel]

/-- Universal property of `itDUnivModel G hC2` for pure derivability in
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$. -/
theorem itDUnivModel_satisfies_iff {α : Type u} (G : FiniteRelGraph (itDGraphSystem α))
    (hC2 : G.HasCdot2) (s : Sequent (ItDFormula α)) :
    (itDUnivModel G hC2).SatisfiesSequent s ↔ LEwuzItDDeriv ∅ s.antecedent s.succedent := by
  rcases s with ⟨Φ, B⟩
  constructor
  · intro hSat
    rw [ItDNonstdSquareRModel.satisfiesSequent_curryLeft_iff,
      ItDNonstdSquareRModel.satisfiesSequent_empty, itDUnivModel_val] at hSat
    obtain ⟨x⟩ := G.nonempty
    have hx := (mem_itDUnivVal G _ x x).mp (hSat rfl)
    have hloop : G.ℓ x x = .one := by simpa only [itDGraphSystem_one] using G.loop_one x
    rw [hloop] at hx
    exact (LEwuzItDDeriv.curryLeft_iff Φ B).mpr (LEwuzItDDeriv.cutHead .oneR hx.2)
  · intro hd
    exact hd.sound (itDUnivModel G hC2) (by simp)

/-- Existence of a labelled graph `G` with `HasCdot2` for `itDGraphSystem α`, yielding a universal
iterative-division model for every variable alphabet `α`. -/
theorem exists_itDUnivModel (α : Type u) :
    ∃ (G : FiniteRelGraph (itDGraphSystem α)) (hC2 : G.HasCdot2),
      ∀ s : Sequent (ItDFormula α),
        (itDUnivModel G hC2).SatisfiesSequent s ↔ LEwuzItDDeriv ∅ s.antecedent s.succedent := by
  obtain ⟨G, hC2⟩ := exists_finiteRelGraph_withCdot2 (itDGraphSystem α) fun B C h => by
    rw [itDGraphSystem_prov, itDGraphSystem_one, itDGraphSystem_mul] at h
    simpa only [itDGraphSystem_prov, itDGraphSystem_one] using lewuzItDDeriv_one_mul_iff.mp h
  exact ⟨G, hC2, itDUnivModel_satisfies_iff G hC2⟩

/-- Theorem 5.1 (`Rmod_unit_jour.tex` lines 851–853), completeness direction: any sequent in
the iterative-division language true in all non-standard square R-models is pure-derivable in
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$. -/
theorem lewuzItDDeriv_of_forall_itDNonstdSquareRModel {α : Type u} {s : Sequent (ItDFormula α)}
    (hSat : ∀ (W : Type u) (M : ItDNonstdSquareRModel α W), M.SatisfiesSequent s) :
    LEwuzItDDeriv ∅ s.antecedent s.succedent := by
  obtain ⟨G, hC2, hUniv⟩ := exists_itDUnivModel α
  exact (hUniv s).mp (hSat G.V (itDUnivModel G hC2))

/-- Soundness and weak completeness equivalence for
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$. -/
theorem lewuzItDDeriv_iff_forall_itDNonstdSquareRModel {α : Type u} (s : Sequent (ItDFormula α)) :
    LEwuzItDDeriv ∅ s.antecedent s.succedent ↔
      ∀ (W : Type u) (M : ItDNonstdSquareRModel α W), M.SatisfiesSequent s :=
  ⟨fun hd _ M => hd.sound M (by simp), lewuzItDDeriv_of_forall_itDNonstdSquareRModel⟩

/-- Theorem 5.1 (`Rmod_unit_jour.tex` lines 851–853):
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$ is weakly complete w.r.t.
non-standard square R-models. -/
theorem lewuzItD_isWeaklyComplete (α : Type u) : NonstdLEwuzItDIsWeaklyComplete α :=
  (nonstdLEwuzItDIsWeaklyComplete_iff α).mpr fun _ hSat =>
    lewuzItDDeriv_of_forall_itDNonstdSquareRModel hSat

/-- Constant-free reduct universal property (`Rmod_unit_jour.tex` line 849). -/
theorem itDUnivModel_toItDSquareRModel_satisfies_iff {α : Type u}
    (G : FiniteRelGraph (itDGraphSystem α)) (hC2 : G.HasCdot2)
    (s : Sequent (ConstFreeItDFormula α)) :
    (itDUnivModel G hC2).toItDSquareRModel.SatisfiesSequent s ↔
      LEwItDDeriv ∅ s.antecedent s.succedent := by
  rw [ItDNonstdSquareRModel.satisfiesSequent_toItDSquareRModel_iff,
    itDUnivModel_satisfies_iff G hC2, Sequent.map_antecedent, Sequent.map_succedent,
    ← LEwItDDeriv.empty_iff_lewuzItDDeriv_empty]

/-- Constant-free weak completeness (`Rmod_unit_jour.tex` line 849): any constant-free sequent
with iterative divisions true in all standard square R-models is pure-derivable in
$\mathbf{L}^\Lambda\wedge\mathrm{ItD}$. -/
theorem lewItDDeriv_of_forall_itDSquareRModel {α : Type u}
    {s : Sequent (ConstFreeItDFormula α)}
    (hSat : ∀ (W : Type u) (M : ItDSquareRModel α W), M.SatisfiesSequent s) :
    LEwItDDeriv ∅ s.antecedent s.succedent := by
  obtain ⟨G, hC2, _⟩ := exists_itDUnivModel α
  exact (itDUnivModel_toItDSquareRModel_satisfies_iff G hC2 s).mp
    (hSat G.V (itDUnivModel G hC2).toItDSquareRModel)

/-- Soundness and weak completeness equivalence for $\mathbf{L}^\Lambda\wedge\mathrm{ItD}$ w.r.t.
standard square R-models. -/
theorem lewItDDeriv_iff_forall_itDSquareRModel {α : Type u}
    (s : Sequent (ConstFreeItDFormula α)) :
    LEwItDDeriv ∅ s.antecedent s.succedent ↔
      ∀ (W : Type u) (M : ItDSquareRModel α W), M.SatisfiesSequent s :=
  ⟨fun hd _ M => hd.sound M (by simp), lewItDDeriv_of_forall_itDSquareRModel⟩

/-- Weak completeness of $\mathbf{L}^\Lambda\wedge\mathrm{ItD}$ w.r.t. standard square R-models
(`Rmod_unit_jour.tex` line 849). -/
theorem lewItD_isWeaklyComplete (α : Type u) : LEwItDIsWeaklyComplete α :=
  (lewItDIsWeaklyComplete_iff α).mpr fun _ hSat => lewItDDeriv_of_forall_itDSquareRModel hSat

end Papers.arxiv_2210_00654
