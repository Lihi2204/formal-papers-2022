module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saugata Basu, Negin Karisani, Laxmi Parida,
   "Sequents, barcodes, and homology", arXiv:2208.01450, https://arxiv.org/abs/2208.01450.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01450.Sequents
public import Papers.arxiv_2208_01450.PersistentHomology

import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone

/-!
# Simplicial Reduced Suspension, Disjoint-Basepoint Suspension, and the Simplicial Circle

This module formalizes under standard Lean axioms the subdivided simplicial interval, the based
reduced suspension $\Sigma(X, x_0)$ as a categorical pushout in `SSet`, the disjoint-basepoint
suspension functor `suspPlus` ($Y \mapsto \Sigma(Y \sqcup \{*\}, \{*\})$), the equator
nullhomotopy, and the simplicial circle `suspCircle` with nontrivial rational $H_1$ and vanishing
$H_{k + 2}$, providing the suspension foundations for Section 3 of `arXiv:2208.01450v1`
(`main.tex` lines 1102–1135).

## Main declarations

* `Papers.«arxiv-2208.01450».BaryInterval`, `Papers.«arxiv-2208.01450».baryIntervalSSet`,
  `Papers.«arxiv-2208.01450».baryBoundarySubcomplex`: the subdivided simplicial interval
  ($\mathrm{mid} < \mathrm{left}, \mathrm{right}$), its nerve, and its two-point boundary
  subcomplex $\{\mathrm{left}, \mathrm{right}\}$.
* `Papers.«arxiv-2208.01450».reducedSuspensionSSet`,
  `Papers.«arxiv-2208.01450».isPushout_reducedSuspensionSSet`: the based reduced suspension
  $\Sigma(X, x_0)$ and its categorical pushout universal property in `SSet`.
* `Papers.«arxiv-2208.01450».suspPlus`,
  `Papers.«arxiv-2208.01450».suspPlusIsoReducedSuspensionCoprod`,
  `Papers.«arxiv-2208.01450».suspPlusEquator`, `Papers.«arxiv-2208.01450».suspPlusApex`,
  `Papers.«arxiv-2208.01450».suspPlusZeroEquiv`,
  `Papers.«arxiv-2208.01450».suspPlusEquatorHomotopy`,
  `Papers.«arxiv-2208.01450».homologyMap_suspPlusEquator_succ_eq_zero`:
  the functor $Y \mapsto \Sigma(Y \sqcup \{*\}, \{*\})$, its isomorphism with the reduced
  suspension of $Y \amalg \Delta[0]$, its $0$-simplex identification, and the nullhomotopy of the
  equator inclusion.
* `Papers.«arxiv-2208.01450».suspCircle`, `Papers.«arxiv-2208.01450».suspCircleFundClass`,
  `Papers.«arxiv-2208.01450».nontrivial_suspCircle_homology_one`,
  `Papers.«arxiv-2208.01450».subsingleton_suspCircle_homology_add_two`:
  the simplicial circle $\Sigma(\Delta[0]_+)$, its fundamental class in $H_1(S^1; \mathbb{Q})$,
  nontriviality of $H_1(S^1; \mathbb{Q})$, and vanishing of $H_{k + 2}(S^1; R)$.

## Source correspondence

* Section 3 (`main.tex` lines 1115–1135): `BaryInterval`, `baryIntervalSSet`,
  `baryBoundarySubcomplex`, `reducedSuspensionSSet`, `isPushout_reducedSuspensionSSet`,
  `suspPlus`, `suspPlusIsoReducedSuspensionCoprod`, `suspPlusEquator`, `suspPlusApex`,
  `suspCircle`.
* Section 3 (`main.tex` lines 1179–1184): `suspPlusEquatorHomotopy`,
  `homologyMap_suspPlusEquator_succ_eq_zero`, `nontrivial_suspCircle_homology_one`.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory ConcreteCategory
open scoped Simplicial

namespace Papers.arxiv_2208_01450

/-! ### 1. Subdivided simplicial interval, reduced suspension, and `suspPlus` -/

/-- The 3-element poset modeling the barycentrically subdivided interval
$\{0\} \leftarrow \{1/2\} \rightarrow \{1\}$, with minimum `mid` and incomparable endpoints
`left` and `right`. -/
inductive BaryInterval : Type
  | mid : BaryInterval
  | left : BaryInterval
  | right : BaryInterval
  deriving DecidableEq, Repr

namespace BaryInterval

/-- Equivalence between `BaryInterval` and `Fin 3`. -/
def equivFin3 : BaryInterval ≃ Fin 3 where
  toFun
    | .mid => 0
    | .left => 1
    | .right => 2
  invFun
    | 0 => .mid
    | 1 => .left
    | 2 => .right
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintype : Fintype BaryInterval :=
  Fintype.ofEquiv (Fin 3) equivFin3.symm

/-- Partial order on `BaryInterval` with `mid < left`, `mid < right`, and `left`, `right`
incomparable. -/
instance instPartialOrder : PartialOrder BaryInterval where
  le a b := a = .mid ∨ a = b
  le_refl _ := Or.inr rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | rfl
    · exact Or.inl rfl
    · exact hbc
  le_antisymm a b hab hbc := by
    rcases hab with rfl | rfl
    · rcases hbc with rfl | rfl <;> rfl
    · rfl

theorem le_iff (a b : BaryInterval) : a ≤ b ↔ a = .mid ∨ a = b :=
  Iff.rfl

@[simp]
theorem mid_le (b : BaryInterval) : BaryInterval.mid ≤ b :=
  Or.inl rfl

@[simp]
theorem mid_lt_left : BaryInterval.mid < BaryInterval.left :=
  lt_of_le_of_ne (mid_le _) (by decide)

@[simp]
theorem mid_lt_right : BaryInterval.mid < BaryInterval.right :=
  lt_of_le_of_ne (mid_le _) (by decide)

@[simp]
theorem not_left_le_mid : ¬ BaryInterval.left ≤ BaryInterval.mid := by
  rw [le_iff]; decide

@[simp]
theorem not_right_le_mid : ¬ BaryInterval.right ≤ BaryInterval.mid := by
  rw [le_iff]; decide

@[simp]
theorem not_left_le_right : ¬ BaryInterval.left ≤ BaryInterval.right := by
  rw [le_iff]; decide

@[simp]
theorem not_right_le_left : ¬ BaryInterval.right ≤ BaryInterval.left := by
  rw [le_iff]; decide

theorem le_of_left_le {b : BaryInterval} (h : BaryInterval.left ≤ b) : b = .left := by
  rcases h with h | rfl
  · cases h
  · rfl

theorem le_of_right_le {b : BaryInterval} (h : BaryInterval.right ≤ b) : b = .right := by
  rcases h with h | rfl
  · cases h
  · rfl

instance instDecidableLE : DecidableRel ((· ≤ ·) : BaryInterval → BaryInterval → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (a = .mid ∨ a = b))

end BaryInterval

/-- The simplicial set nerve of `BaryInterval`, modeling the subdivided unit interval $[0, 1]$. -/
abbrev baryIntervalSSet : SSet.{0} :=
  CategoryTheory.nerve BaryInterval

/-- Predicate on `n`-simplices of `baryIntervalSSet` asserting that all vertices lie in the
boundary $\{\mathrm{left}, \mathrm{right}\}$ (equivalently, no vertex equals `mid`, so by
monotonicity the simplex is constant `left` or constant `right`). -/
def IsBaryBoundary {n : ℕ} (σ : baryIntervalSSet _⦋n⦌) : Prop :=
  ∀ i : Fin (n + 1), σ.obj i ≠ BaryInterval.mid

theorem isBaryBoundary_def {n : ℕ} (σ : baryIntervalSSet _⦋n⦌) :
    IsBaryBoundary σ ↔ ∀ i : Fin (n + 1), σ.obj i ≠ BaryInterval.mid :=
  Iff.rfl

instance instDecidableIsBaryBoundary {n : ℕ} (σ : baryIntervalSSet _⦋n⦌) :
    Decidable (IsBaryBoundary σ) :=
  inferInstanceAs (Decidable (∀ i : Fin (n + 1), σ.obj i ≠ BaryInterval.mid))

/-- Because `mid` is the minimum of `BaryInterval`, a monotone chain avoids `mid` everywhere iff
its `0`-th vertex avoids `mid`. -/
@[simp, grind =]
theorem isBaryBoundary_iff_obj_zero {n : ℕ} (σ : baryIntervalSSet _⦋n⦌) :
    IsBaryBoundary σ ↔ σ.obj 0 ≠ BaryInterval.mid := by
  refine ⟨fun h ↦ h 0, fun h0 i hi ↦ h0 ?_⟩
  have hle : σ.obj 0 ≤ σ.obj i := σ.monotone (Fin.zero_le i)
  rw [hi] at hle
  rcases BaryInterval.le_iff _ _ |>.mp hle with h | h <;> exact h

theorem isBaryBoundary_map {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (σ : baryIntervalSSet.obj m) (hσ : IsBaryBoundary (n := m.unop.len) σ) :
    IsBaryBoundary (n := n.unop.len) (baryIntervalSSet.map f σ) :=
  fun i ↦ hσ ((SimplexCategory.toCat.map f.unop).toFunctor.obj i)

/-- The two-point boundary subcomplex $\{\mathrm{left}, \mathrm{right}\} \subseteq
\mathrm{nerve}(\mathrm{BaryInterval})$. -/
def baryBoundarySubcomplex : baryIntervalSSet.Subcomplex where
  obj n := {σ | IsBaryBoundary (n := n.unop.len) σ}
  map f _ hσ := isBaryBoundary_map f _ hσ

@[simp]
theorem mem_baryBoundarySubcomplex_iff {n : ℕ} (σ : baryIntervalSSet _⦋n⦌) :
    σ ∈ baryBoundarySubcomplex.obj (op ⦋n⦌) ↔ IsBaryBoundary σ :=
  Iff.rfl

/-- Constant `n`-simplex of `baryIntervalSSet` at a vertex `b : BaryInterval`. -/
def baryConstSimplex (n : ℕ) (b : BaryInterval) : baryIntervalSSet _⦋n⦌ :=
  (Monotone.functor (f := fun _ : Fin (n + 1) ↦ b) fun _ _ _ ↦ le_rfl)

@[simp]
theorem baryConstSimplex_obj (n : ℕ) (b : BaryInterval) (i : Fin (n + 1)) :
    (baryConstSimplex n b).obj i = b := by
  rfl

@[simp]
theorem baryIntervalSSet_map_const {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (b : BaryInterval) :
    baryIntervalSSet.map f.op (baryConstSimplex n b) = baryConstSimplex m b := by
  ext i
  rfl

theorem isBaryBoundary_baryConstSimplex_mid (n : ℕ) :
    ¬ IsBaryBoundary (baryConstSimplex n .mid) := by
  simp [isBaryBoundary_iff_obj_zero]

theorem isBaryBoundary_baryConstSimplex_left (n : ℕ) :
    IsBaryBoundary (baryConstSimplex n .left) := by
  simp [isBaryBoundary_iff_obj_zero]

theorem isBaryBoundary_baryConstSimplex_right (n : ℕ) :
    IsBaryBoundary (baryConstSimplex n .right) := by
  simp [isBaryBoundary_iff_obj_zero]

/-- Any boundary simplex of `baryIntervalSSet` is constant `left` or constant `right`. -/
theorem eq_baryConstSimplex_of_isBaryBoundary {n : ℕ} {σ : baryIntervalSSet _⦋n⦌}
    (hσ : IsBaryBoundary σ) :
    σ = baryConstSimplex n .left ∨ σ = baryConstSimplex n .right := by
  have h0 : σ.obj 0 ≠ .mid := (isBaryBoundary_iff_obj_zero σ).mp hσ
  cases h : σ.obj 0 with
  | mid => exact absurd h h0
  | left =>
    left
    ext i
    have hle : BaryInterval.left ≤ σ.obj i := h ▸ σ.monotone (Fin.zero_le i)
    exact BaryInterval.le_of_left_le hle
  | right =>
    right
    ext i
    have hle : BaryInterval.right ≤ σ.obj i := h ▸ σ.monotone (Fin.zero_le i)
    exact BaryInterval.le_of_right_le hle

/-! #### Based reduced suspension $\Sigma(X, x_0)$ -/

/-- Degenerate `n`-simplex of `X` above a base vertex `x₀ : X _⦋0⦌`. -/
def baseDegenerate {X : SSet.{0}} (x₀ : X _⦋0⦌) (n : ℕ) : X _⦋n⦌ :=
  X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x₀

@[simp]
theorem baseDegenerate_zero {X : SSet.{0}} (x₀ : X _⦋0⦌) :
    baseDegenerate x₀ 0 = x₀ := by
  change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x₀ = x₀
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌), op_id, X.map_id]
  rfl

theorem baseDegenerate_map {X : SSet.{0}} (x₀ : X _⦋0⦌) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    X.map f.op (baseDegenerate x₀ n) = baseDegenerate x₀ m := by
  dsimp [baseDegenerate]
  rw [← Functor.map_comp_apply, ← op_comp]
  rfl

/-- Predicate identifying the collapsed subcomplex
$X \times \{\mathrm{left}, \mathrm{right}\} \cup \{x_0\} \times [0, 1]$ in degree `n`. -/
def IsReducedSuspCollapsed {X : SSet.{0}} (x₀ : X _⦋0⦌) {n : ℕ}
    (p : X _⦋n⦌ × baryIntervalSSet _⦋n⦌) : Prop :=
  IsBaryBoundary p.2 ∨ p.1 = baseDegenerate x₀ n

private lemma isReducedSuspCollapsed_map {X : SSet.{0}} (x₀ : X _⦋0⦌) {m n : ℕ}
    (f : ⦋m⦌ ⟶ ⦋n⦌) {p : X _⦋n⦌ × baryIntervalSSet _⦋n⦌}
    (hp : IsReducedSuspCollapsed x₀ p) :
    IsReducedSuspCollapsed x₀ (X.map f.op p.1, baryIntervalSSet.map f.op p.2) := by
  rcases hp with hb | hx
  · exact Or.inl (isBaryBoundary_map f.op p.2 hb)
  · exact Or.inr (by rw [hx, baseDegenerate_map])

/-- Setoid on `(X ⊗ baryIntervalSSet) _⦋n⦌` identifying all simplices in
$X \times \{\mathrm{left}, \mathrm{right}\} \cup \{x_0\} \times [0, 1]$ to a single point. -/
def reducedSuspSetoid (X : SSet.{0}) (x₀ : X _⦋0⦌) (n : ℕ) :
    Setoid (X _⦋n⦌ × baryIntervalSSet _⦋n⦌) where
  r p q := p = q ∨ (IsReducedSuspCollapsed x₀ p ∧ IsReducedSuspCollapsed x₀ q)
  iseqv := {
    refl _ := Or.inl rfl
    symm h := h.elim (fun e ↦ Or.inl e.symm) (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
    trans h1 h2 := by
      rcases h1 with rfl | ⟨hp, hq⟩
      · exact h2
      · rcases h2 with rfl | ⟨_, hr⟩
        · exact Or.inr ⟨hp, hq⟩
        · exact Or.inr ⟨hp, hr⟩
  }

/-- The based reduced suspension $\Sigma(X, x_0) = (X \times [0, 1]) /
(X \times \{0, 1\} \cup \{x_0\} \times [0, 1])$ of a pointed simplicial set $(X, x_0)$. -/
def reducedSuspensionSSet (X : SSet.{0}) (x₀ : X _⦋0⦌) : SSet.{0} where
  obj n := Quotient (reducedSuspSetoid X x₀ n.unop.len)
  map f := ↾Quotient.map
    (fun p ↦ (X.map f p.1, baryIntervalSSet.map f p.2))
    (fun p q h ↦ by
      rcases h with rfl | ⟨hp, hq⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨isReducedSuspCollapsed_map x₀ f.unop hp,
          isReducedSuspCollapsed_map x₀ f.unop hq⟩)
  map_id n := by
    ext x
    refine Quotient.inductionOn x fun ⟨a, b⟩ ↦ ?_
    change Quotient.mk _ (X.map (𝟙 n) a, baryIntervalSSet.map (𝟙 n) b) = Quotient.mk _ (a, b)
    simp
  map_comp f g := by
    ext x
    refine Quotient.inductionOn x fun ⟨a, b⟩ ↦ ?_
    change Quotient.mk _ (X.map (f ≫ g) a, baryIntervalSSet.map (f ≫ g) b) =
      Quotient.mk _ (X.map g (X.map f a), baryIntervalSSet.map g (baryIntervalSSet.map f b))
    simp

/-- The collapsed subcomplex $X \times \{\mathrm{left}, \mathrm{right}\} \cup
\{x_0\} \times [0, 1] \subseteq X \otimes \mathrm{nerve}(\mathrm{BaryInterval})$. -/
def reducedSuspensionCollapsedSubcomplex (X : SSet.{0}) (x₀ : X _⦋0⦌) :
    (X ⊗ baryIntervalSSet).Subcomplex where
  obj n := {p | IsReducedSuspCollapsed x₀ (n := n.unop.len) p}
  map f _ hp := isReducedSuspCollapsed_map x₀ f.unop hp

/-- Quotient projection $X \otimes \mathrm{nerve}(\mathrm{BaryInterval}) \to \Sigma(X, x_0)$. -/
def toReducedSuspensionSSet (X : SSet.{0}) (x₀ : X _⦋0⦌) :
    X ⊗ baryIntervalSSet ⟶ reducedSuspensionSSet X x₀ where
  app n := ↾Quotient.mk (reducedSuspSetoid X x₀ n.unop.len)
  naturality _ _ _ := rfl

/-- Basepoint inclusion $\Delta[0] \to \Sigma(X, x_0)$ sending the unique point to the collapsed
locus. -/
def reducedSuspensionApex (X : SSet.{0}) (x₀ : X _⦋0⦌) :
    (Δ[0] : SSet.{0}) ⟶ reducedSuspensionSSet X x₀ where
  app n := ↾fun _ ↦ Quotient.mk (reducedSuspSetoid X x₀ n.unop.len)
    (baseDegenerate x₀ n.unop.len, baryConstSimplex n.unop.len .left)
  naturality m k f := by
    ext _
    dsimp [reducedSuspensionSSet]
    apply Quotient.sound
    exact Or.inr ⟨Or.inl (isBaryBoundary_map f _ (isBaryBoundary_baryConstSimplex_left _)),
      Or.inl (isBaryBoundary_baryConstSimplex_left _)⟩

private lemma delta0_obj_eq {n : SimplexCategoryᵒᵖ} (u v : (Δ[0] : SSet.{0}).obj n) : u = v :=
  SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

/-- `reducedSuspensionSSet X x₀` is the categorical pushout in `SSet.{0}` collapsing
`reducedSuspensionCollapsedSubcomplex X x₀` to `Δ[0]`. -/
theorem isPushout_reducedSuspensionSSet (X : SSet.{0}) (x₀ : X _⦋0⦌) :
    IsPushout
      (reducedSuspensionCollapsedSubcomplex X x₀).ι
      (SSet.stdSimplex.isTerminalObj₀.from _)
      (toReducedSuspensionSSet X x₀)
      (reducedSuspensionApex X x₀) := by
  let sub : SSet.{0} := reducedSuspensionCollapsedSubcomplex X x₀
  let ptFrom : sub ⟶ (Δ[0] : SSet.{0}) := SSet.stdSimplex.isTerminalObj₀.from sub
  have hw : (reducedSuspensionCollapsedSubcomplex X x₀).ι ≫ toReducedSuspensionSSet X x₀ =
      ptFrom ≫ reducedSuspensionApex X x₀ := by
    ext n ⟨p, hp⟩
    exact Quotient.sound (Or.inr ⟨hp, Or.inl (isBaryBoundary_baryConstSimplex_left _)⟩)
  refine { w := hw, isColimit' := ⟨PushoutCocone.IsColimit.mk hw ?_ ?_ ?_ ?_⟩ }
  · intro s
    refine
      { app n := ↾Quotient.lift (fun p ↦ s.inl.app n p) (fun p q h ↦ by
          rcases h with rfl | ⟨hp, hq⟩
          · rfl
          · let p' : sub.obj n := ⟨p, hp⟩
            let q' : sub.obj n := ⟨q, hq⟩
            have h1 := ConcreteCategory.congr_hom (congr_app s.condition n) p'
            have h2 := ConcreteCategory.congr_hom (congr_app s.condition n) q'
            dsimp at h1 h2
            have hsub : ptFrom.app n p' = ptFrom.app n q' := delta0_obj_eq _ _
            exact h1.trans ((congrArg (s.inr.app n) hsub).trans h2.symm))
        naturality m k f := by
          ext x
          refine Quotient.inductionOn x fun p ↦ ?_
          exact ConcreteCategory.congr_hom (s.inl.naturality f) p }
  · intro s
    ext n p
    rfl
  · intro s
    ext n u
    let p₀ : sub.obj n := ⟨(baseDegenerate x₀ n.unop.len, baryConstSimplex n.unop.len .left),
      Or.inl (isBaryBoundary_baryConstSimplex_left _)⟩
    have hu : u = ptFrom.app n p₀ := delta0_obj_eq _ _
    have hcond := ConcreteCategory.congr_hom (congr_app s.condition n) p₀
    dsimp [reducedSuspensionApex] at hcond ⊢
    rw [hu]
    exact hcond
  · intro s m hm1 _
    ext n x
    refine Quotient.inductionOn x fun p ↦ ?_
    exact ConcreteCategory.congr_hom (congr_app hm1 n) p

/-! #### The functor `suspPlus : Y ↦ Σ(Y ⊔ {*}, {*})` -/

/-- Setoid on `Option (Y _⦋n⦌) × baryIntervalSSet _⦋n⦌` identifying `none` (the disjoint basepoint)
and all boundary simplices `Y × {left, right}` to a single apex simplex `none` (represented by
`(none, baryConstSimplex n .left)`). Equivalently, on `Option (Y _⦋n⦌) × baryIntervalSSet _⦋n⦌`,
a pair `(u, σ)` is collapsed iff `u = none ∨ IsBaryBoundary σ`. -/
def IsSuspPlusCollapsed {α : Type} {n : ℕ} (p : Option α × baryIntervalSSet _⦋n⦌) : Prop :=
  p.1 = none ∨ IsBaryBoundary p.2

instance instDecidableIsSuspPlusCollapsed {α : Type} {n : ℕ}
    (p : Option α × baryIntervalSSet _⦋n⦌) : Decidable (IsSuspPlusCollapsed p) :=
  inferInstanceAs (Decidable (p.1 = none ∨ IsBaryBoundary p.2))

/-- Setoid defining the `n`-simplices of `suspPlus.obj Y`. Note that `suspPlus.obj ⊥` has a unique
`0`-simplex `[apex]`, matching line 1130 $\Sigma(\emptyset \sqcup \{s_0\}, \{s_0\}) = \{s_0\}$! -/
def suspPlusSetoid (α : Type) (n : ℕ) : Setoid (Option α × baryIntervalSSet _⦋n⦌) where
  r p q := p = q ∨ (IsSuspPlusCollapsed p ∧ IsSuspPlusCollapsed q)
  iseqv := {
    refl _ := Or.inl rfl
    symm h := h.elim (fun e ↦ Or.inl e.symm) (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
    trans h1 h2 := by
      rcases h1 with rfl | ⟨hp, hq⟩
      · exact h2
      · rcases h2 with rfl | ⟨_, hr⟩
        · exact Or.inr ⟨hp, hq⟩
        · exact Or.inr ⟨hp, hr⟩
  }

/-- Type of `n`-simplices of `suspPlus.obj Y`. -/
abbrev SuspPlusSimplex (α : Type) (n : ℕ) : Type :=
  Quotient (suspPlusSetoid α n)

private lemma isSuspPlusCollapsed_map {α β : Type} (g : α → β) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    {p : Option α × baryIntervalSSet _⦋n⦌} (hp : IsSuspPlusCollapsed p) :
    IsSuspPlusCollapsed (Option.map g p.1, baryIntervalSSet.map f.op p.2) := by
  rcases hp with hnone | hb
  · exact Or.inl (by simp [hnone])
  · exact Or.inr (isBaryBoundary_map f.op p.2 hb)

/-- The suspension-with-disjoint-basepoint functor `suspPlus : SSet.{0} ⥤ SSet.{0}`, sending
$Y \mapsto \Sigma(Y \sqcup \{*\}, \{*\})$. -/
def suspPlus : SSet.{0} ⥤ SSet.{0} where
  obj Y := {
    obj n := SuspPlusSimplex (Y.obj n) n.unop.len
    map f := ↾Quotient.map
      (fun p ↦ (Option.map (Y.map f) p.1, baryIntervalSSet.map f p.2))
      (fun p q h ↦ by
        rcases h with rfl | ⟨hp, hq⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨isSuspPlusCollapsed_map (Y.map f) f.unop hp,
            isSuspPlusCollapsed_map (Y.map f) f.unop hq⟩)
    map_id n := by
      ext x
      refine Quotient.inductionOn x fun ⟨u, σ⟩ ↦ ?_
      cases u <;>
        change Quotient.mk _ _ = Quotient.mk _ _ <;>
        simp
    map_comp f g := by
      ext x
      refine Quotient.inductionOn x fun ⟨u, σ⟩ ↦ ?_
      cases u <;>
        change Quotient.mk _ _ = Quotient.mk _ _ <;>
        simp
  }
  map {Y Y'} φ := {
    app n := ↾Quotient.map
      (fun p ↦ (Option.map (φ.app n) p.1, p.2))
      (fun p q h ↦ by
        rcases h with rfl | ⟨hp, hq⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨?_, ?_⟩
          · rcases hp with h1 | h2
            · exact Or.inl (by simp [h1])
            · exact Or.inr h2
          · rcases hq with h1 | h2
            · exact Or.inl (by simp [h1])
            · exact Or.inr h2)
    naturality m k f := by
      ext x
      refine Quotient.inductionOn x fun ⟨u, σ⟩ ↦ ?_
      cases u with
      | none => rfl
      | some y =>
        change Quotient.mk _ (some (φ.app k (Y.map f y)), _) =
          Quotient.mk _ (some (Y'.map f (φ.app m y)), _)
        have hnat := ConcreteCategory.congr_hom (φ.naturality f) y
        dsimp at hnat
        rw [hnat]
  }
  map_id _ := by
    ext n x
    refine Quotient.inductionOn x fun ⟨u, σ⟩ ↦ ?_
    cases u <;> rfl
  map_comp _ _ := by
    ext n x
    refine Quotient.inductionOn x fun ⟨u, σ⟩ ↦ ?_
    cases u <;> rfl

/-- Constructor for interior/general simplices `(some y, σ)` in `(suspPlus.obj Y) _⦋n⦌`. -/
def suspPlusMk (Y : SSet.{0}) {n : ℕ} (y : Y _⦋n⦌) (σ : baryIntervalSSet _⦋n⦌) :
    (suspPlus.obj Y) _⦋n⦌ :=
  Quotient.mk (suspPlusSetoid (Y _⦋n⦌) n) (some y, σ)

/-- The collapsed apex `n`-simplex of `suspPlus.obj Y`. -/
def suspPlusApexSimplex (Y : SSet.{0}) (n : ℕ) : (suspPlus.obj Y) _⦋n⦌ :=
  Quotient.mk (suspPlusSetoid (Y _⦋n⦌) n) (none, baryConstSimplex n .left)

/-- The collapsed apex `0`-simplex of `suspPlus.obj Y`. -/
abbrev suspPlusApex0 (Y : SSet.{0}) : (suspPlus.obj Y) _⦋0⦌ :=
  suspPlusApexSimplex Y 0

@[simp]
theorem suspPlus_map_mk {Y Z : SSet.{0}} (f : Y ⟶ Z) {n : ℕ} (y : Y _⦋n⦌)
    (σ : baryIntervalSSet _⦋n⦌) :
    (suspPlus.map f).app (op ⦋n⦌) (suspPlusMk Y y σ) =
      suspPlusMk Z (f.app (op ⦋n⦌) y) σ := by
  rfl

@[simp]
theorem suspPlus_map_apexSimplex {Y Z : SSet.{0}} (f : Y ⟶ Z) (n : ℕ) :
    (suspPlus.map f).app (op ⦋n⦌) (suspPlusApexSimplex Y n) = suspPlusApexSimplex Z n := by
  rfl

@[simp]
theorem suspPlus_ssetMap_mk (Y : SSet.{0}) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (y : Y _⦋n⦌) (σ : baryIntervalSSet _⦋n⦌) :
    (suspPlus.obj Y).map f.op (suspPlusMk Y y σ) =
      suspPlusMk Y (Y.map f.op y) (baryIntervalSSet.map f.op σ) := by
  rfl

@[simp]
theorem suspPlus_ssetMap_apexSimplex (Y : SSet.{0}) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (suspPlus.obj Y).map f.op (suspPlusApexSimplex Y n) = suspPlusApexSimplex Y m := by
  change Quotient.mk _ (none, baryIntervalSSet.map f.op (baryConstSimplex n .left)) =
    Quotient.mk _ (none, baryConstSimplex m .left)
  rw [baryIntervalSSet_map_const]

theorem suspPlusMk_eq_apexSimplex_of_isBaryBoundary (Y : SSet.{0}) {n : ℕ}
    (y : Y _⦋n⦌) {σ : baryIntervalSSet _⦋n⦌} (hσ : IsBaryBoundary σ) :
    suspPlusMk Y y σ = suspPlusApexSimplex Y n :=
  Quotient.sound (Or.inr ⟨Or.inr hσ, Or.inl rfl⟩)

theorem suspPlusMk_inj_of_not_isBaryBoundary {Y : SSet.{0}} {n : ℕ}
    {y₁ y₂ : Y _⦋n⦌} {σ₁ σ₂ : baryIntervalSSet _⦋n⦌}
    (h₁ : ¬ IsBaryBoundary σ₁) (heq : suspPlusMk Y y₁ σ₁ = suspPlusMk Y y₂ σ₂) :
    y₁ = y₂ ∧ σ₁ = σ₂ := by
  have hr := Quotient.exact heq
  rcases hr with h | ⟨hc₁, _⟩
  · injection h with hy hσ
    injection hy with hy'
    exact ⟨hy', hσ⟩
  · rcases hc₁ with hnone | hb
    · cases hnone
    · exact absurd hb h₁

theorem suspPlusMk_ne_apexSimplex_of_not_isBaryBoundary {Y : SSet.{0}} {n : ℕ}
    (y : Y _⦋n⦌) {σ : baryIntervalSSet _⦋n⦌} (hσ : ¬ IsBaryBoundary σ) :
    suspPlusMk Y y σ ≠ suspPlusApexSimplex Y n := by
  intro heq
  rcases Quotient.exact heq with h | ⟨hc, _⟩
  · cases h
  · rcases hc with hnone | hb
    · cases hnone
    · exact hσ hb

/-- Every `n`-simplex of `suspPlus.obj Y` is either `suspPlusApexSimplex Y n` or `suspPlusMk Y y σ`
with `¬ IsBaryBoundary σ`. -/
theorem suspPlus_simplex_cases (Y : SSet.{0}) {n : ℕ} (x : (suspPlus.obj Y) _⦋n⦌) :
    x = suspPlusApexSimplex Y n ∨
      ∃ (y : Y _⦋n⦌) (σ : baryIntervalSSet _⦋n⦌), ¬ IsBaryBoundary σ ∧ x = suspPlusMk Y y σ := by
  refine Quotient.inductionOn x fun ⟨u, σ⟩ ↦ ?_
  cases u with
  | none =>
    exact Or.inl (Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))
  | some y =>
    by_cases hσ : IsBaryBoundary σ
    · exact Or.inl (suspPlusMk_eq_apexSimplex_of_isBaryBoundary Y y hσ)
    · exact Or.inr ⟨y, σ, hσ, rfl⟩

/-- Equator natural transformation `𝟭 SSet.{0} ⟶ suspPlus` sending `y` to `[(y, const mid)]`. -/
def suspPlusEquator : 𝟭 SSet.{0} ⟶ suspPlus where
  app Y := {
    app n := ↾fun y ↦ suspPlusMk Y y (baryConstSimplex n.unop.len .mid)
    naturality m k f := by
      ext y
      obtain ⟨m⟩ := m
      obtain ⟨k⟩ := k
      induction m using SimplexCategory.rec with | _ m =>
      induction k using SimplexCategory.rec with | _ k =>
      change suspPlusMk Y (Y.map f y) (baryConstSimplex k .mid) =
        suspPlusMk Y (Y.map f y) (baryIntervalSSet.map f.unop.op (baryConstSimplex m .mid))
      rw [baryIntervalSSet_map_const]
  }
  naturality _ _ _ := rfl

theorem suspPlusEquator_app_apply (Y : SSet.{0}) {n : ℕ} (y : Y _⦋n⦌) :
    (suspPlusEquator.app Y).app (op ⦋n⦌) y = suspPlusMk Y y (baryConstSimplex n .mid) := by
  rfl

/-- Apex morphism `Δ[0] ⟶ suspPlus.obj Y` sending the unique point to the collapsed boundary. -/
def suspPlusApex (Y : SSet.{0}) : (Δ[0] : SSet.{0}) ⟶ suspPlus.obj Y where
  app n := ↾fun _ ↦ suspPlusApexSimplex Y n.unop.len
  naturality m k f := by
    ext _
    exact (suspPlus_ssetMap_apexSimplex Y f.unop).symm

@[simp]
theorem suspPlusApex_app_apply (Y : SSet.{0}) {n : ℕ} (u : (Δ[0] : SSet.{0}) _⦋n⦌) :
    (suspPlusApex Y).app (op ⦋n⦌) u = suspPlusApexSimplex Y n := by
  rfl

@[simp, reassoc]
theorem suspPlusApex_naturality {Y Z : SSet.{0}} (f : Y ⟶ Z) :
    suspPlusApex Y ≫ suspPlus.map f = suspPlusApex Z := by
  ext n u
  rfl

theorem suspPlusApex_comp_eq_const (Y : SSet.{0}) {X : SSet.{0}} (g : X ⟶ Δ[0]) :
    g ≫ suspPlusApex Y = SSet.const (suspPlusApex0 Y) := by
  ext n x
  change suspPlusApexSimplex Y n.unop.len =
    (suspPlus.obj Y).map (SimplexCategory.const n.unop ⦋0⦌ 0).op (suspPlusApex0 Y)
  exact (suspPlus_ssetMap_apexSimplex Y (SimplexCategory.const n.unop ⦋0⦌ 0)).symm

/-! #### Explicit isomorphism `suspPlus.obj Y ≅ reducedSuspensionSSet (Y ⊞ Δ[0]) inr` -/

/-- Disjoint-basepoint simplicial set $Y_+ = Y \sqcup \Delta[0]$ implemented levelwise as
`Option (Y _⦋n⦌)` so that `none` is the basepoint from $\Delta[0]$ and `some` is `inl`. -/
@[expose]
def withBasepointSSet (Y : SSet.{0}) : SSet.{0} where
  obj n := Option (Y.obj n)
  map f := ↾Option.map (Y.map f)
  map_id n := by
    ext x
    cases x <;> simp
  map_comp f g := by
    ext x
    cases x <;> simp

/-- Left coproduct injection $Y \to Y_+$. -/
def withBasepointInl (Y : SSet.{0}) : Y ⟶ withBasepointSSet Y where
  app _ := ↾some
  naturality _ _ _ := rfl

/-- Right coproduct injection $\Delta[0] \to Y_+$. -/
def withBasepointInr (Y : SSet.{0}) : (Δ[0] : SSet.{0}) ⟶ withBasepointSSet Y where
  app _ := ↾fun _ ↦ none
  naturality _ _ _ := rfl

/-- `withBasepointSSet Y` is a binary coproduct $Y \amalg \Delta[0]$ in `SSet.{0}`. -/
noncomputable def withBasepointCoprodIso (Y : SSet.{0}) :
    withBasepointSSet Y ≅ Y ⨿ (Δ[0] : SSet.{0}) where
  hom :=
    { app n := ↾fun
        | some y => (coprod.inl : Y ⟶ Y ⨿ (Δ[0] : SSet.{0})).app n y
        | none =>
          (coprod.inr : (Δ[0] : SSet.{0}) ⟶ Y ⨿ (Δ[0] : SSet.{0})).app n
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0))
      naturality m k φ := by
        ext u
        cases u with
        | some y =>
          exact ConcreteCategory.congr_hom
            ((coprod.inl : Y ⟶ Y ⨿ (Δ[0] : SSet.{0})).naturality φ) y
        | none =>
          have hnat := ConcreteCategory.congr_hom
            ((coprod.inr : (Δ[0] : SSet.{0}) ⟶ Y ⨿ (Δ[0] : SSet.{0})).naturality φ)
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0))
          dsimp at hnat ⊢
          have hsub : (Δ[0] : SSet.{0}).map φ
              (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0)) =
              SSet.stdSimplex.objEquiv.symm (SimplexCategory.const k.unop ⦋0⦌ 0) :=
            delta0_obj_eq _ _
          rw [hsub] at hnat
          exact hnat }
  inv := coprod.desc (withBasepointInl Y) (withBasepointInr Y)
  hom_inv_id := by
    ext n u
    cases u with
    | some y =>
      have h := ConcreteCategory.congr_hom
        (congr_app (coprod.inl_desc (withBasepointInl Y) (withBasepointInr Y)) n) y
      exact h
    | none =>
      have h := ConcreteCategory.congr_hom
        (congr_app (coprod.inr_desc (withBasepointInl Y) (withBasepointInr Y)) n)
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0))
      exact h
  inv_hom_id := by
    apply coprod.hom_ext
    · ext n y
      have h := ConcreteCategory.congr_hom
        (congr_app (coprod.inl_desc (withBasepointInl Y) (withBasepointInr Y)) n) y
      dsimp at h ⊢
      rw [h]
      rfl
    · ext n u
      have h := ConcreteCategory.congr_hom
        (congr_app (coprod.inr_desc (withBasepointInl Y) (withBasepointInr Y)) n) u
      dsimp at h ⊢
      rw [h]
      exact congrArg
        ((coprod.inr : (Δ[0] : SSet.{0}) ⟶ Y ⨿ (Δ[0] : SSet.{0})).app n)
        (delta0_obj_eq _ u)

/-- Explicit isomorphism identifying `suspPlus.obj Y` with the based reduced suspension
`reducedSuspensionSSet (withBasepointSSet Y) none` of $Y \sqcup \{*\}$. -/
def suspPlusIsoReducedSuspensionWithBasepoint (Y : SSet.{0}) :
    suspPlus.obj Y ≅ reducedSuspensionSSet (withBasepointSSet Y) none where
  hom := {
    app n := ↾Quotient.map id fun p q h ↦ by
      rcases h with rfl | ⟨hp, hq⟩
      · exact Or.inl rfl
      · have conv : ∀ {r : Option (Y.obj n) × baryIntervalSSet _⦋n.unop.len⦌},
            IsSuspPlusCollapsed r →
              IsReducedSuspCollapsed (X := withBasepointSSet Y) none r := by
          intro r hr
          rcases hr with h1 | h2
          · exact Or.inr h1
          · exact Or.inl h2
        exact Or.inr ⟨conv hp, conv hq⟩
    naturality m k f := by
      ext x
      exact Quotient.inductionOn x fun _ ↦ rfl
  }
  inv := {
    app n := ↾Quotient.map id fun p q h ↦ by
      rcases h with rfl | ⟨hp, hq⟩
      · exact Or.inl rfl
      · have conv : ∀ {r : Option (Y.obj n) × baryIntervalSSet _⦋n.unop.len⦌},
            IsReducedSuspCollapsed (X := withBasepointSSet Y) none r →
              IsSuspPlusCollapsed r := by
          intro r hr
          rcases hr with h1 | h2
          · exact Or.inr h1
          · exact Or.inl h2
        exact Or.inr ⟨conv hp, conv hq⟩
    naturality m k f := by
      ext x
      exact Quotient.inductionOn x fun _ ↦ rfl
  }
  hom_inv_id := by
    ext n x
    exact Quotient.inductionOn x fun _ ↦ rfl
  inv_hom_id := by
    ext n x
    exact Quotient.inductionOn x fun _ ↦ rfl

/-- Functoriality of `reducedSuspensionSSet` along pointed isomorphisms gives the isomorphism
`suspPlus.obj Y ≅ reducedSuspensionSSet (Y ⨿ Δ[0]) (coprod.inr.app _ pt)`. -/
noncomputable def reducedSuspensionCongrIso {X X' : SSet.{0}} (e : X ≅ X')
    (x₀ : X _⦋0⦌) (x₀' : X' _⦋0⦌) (hx : e.hom.app (op ⦋0⦌) x₀ = x₀') :
    reducedSuspensionSSet X x₀ ≅ reducedSuspensionSSet X' x₀' where
  hom := {
    app n := ↾Quotient.map (fun p ↦ (e.hom.app n p.1, p.2)) fun p q h ↦ by
      rcases h with rfl | ⟨hp, hq⟩
      · exact Or.inl rfl
      · obtain ⟨n⟩ := n
        induction n using SimplexCategory.rec with | _ n =>
        have conv : ∀ {r : X _⦋n⦌ × baryIntervalSSet _⦋n⦌},
            IsReducedSuspCollapsed x₀ r →
              IsReducedSuspCollapsed x₀' (e.hom.app (op ⦋n⦌) r.1, r.2) := by
          intro r hr
          rcases hr with h1 | h2
          · exact Or.inl h1
          · right
            dsimp
            rw [h2, baseDegenerate, baseDegenerate, ← hx]
            have hnat := ConcreteCategory.congr_hom
              (e.hom.naturality (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op) x₀
            dsimp at hnat
            exact hnat
        exact Or.inr ⟨conv hp, conv hq⟩
    naturality m k f := by
      ext x
      refine Quotient.inductionOn x fun ⟨a, b⟩ ↦ ?_
      dsimp [reducedSuspensionSSet]
      have hnat := ConcreteCategory.congr_hom (e.hom.naturality f) a
      dsimp at hnat
      rw [hnat]
  }
  inv := {
    app n := ↾Quotient.map (fun p ↦ (e.inv.app n p.1, p.2)) fun p q h ↦ by
      rcases h with rfl | ⟨hp, hq⟩
      · exact Or.inl rfl
      · obtain ⟨n⟩ := n
        induction n using SimplexCategory.rec with | _ n =>
        have hx' : e.inv.app (op ⦋0⦌) x₀' = x₀ := by
          rw [← hx]
          exact ConcreteCategory.congr_hom (congr_app e.hom_inv_id (op ⦋0⦌)) x₀
        have conv : ∀ {r : X' _⦋n⦌ × baryIntervalSSet _⦋n⦌},
            IsReducedSuspCollapsed x₀' r →
              IsReducedSuspCollapsed x₀ (e.inv.app (op ⦋n⦌) r.1, r.2) := by
          intro r hr
          rcases hr with h1 | h2
          · exact Or.inl h1
          · right
            dsimp
            rw [h2, baseDegenerate, baseDegenerate, ← hx']
            have hnat := ConcreteCategory.congr_hom
              (e.inv.naturality (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op) x₀'
            dsimp at hnat
            exact hnat
        exact Or.inr ⟨conv hp, conv hq⟩
    naturality m k f := by
      ext x
      refine Quotient.inductionOn x fun ⟨a, b⟩ ↦ ?_
      dsimp [reducedSuspensionSSet]
      have hnat := ConcreteCategory.congr_hom (e.inv.naturality f) a
      dsimp at hnat
      rw [hnat]
  }
  hom_inv_id := by
    ext n x
    refine Quotient.inductionOn x fun ⟨a, b⟩ ↦ ?_
    dsimp [reducedSuspensionSSet]
    have hid := ConcreteCategory.congr_hom (congr_app e.hom_inv_id n) a
    dsimp at hid
    rw [hid]
  inv_hom_id := by
    ext n x
    refine Quotient.inductionOn x fun ⟨a, b⟩ ↦ ?_
    dsimp [reducedSuspensionSSet]
    have hid := ConcreteCategory.congr_hom (congr_app e.inv_hom_id n) a
    dsimp at hid
    rw [hid]

/-- Explicit isomorphism `suspPlus.obj Y ≅ reducedSuspensionSSet (Y ⨿ Δ[0]) ...` matching
$\Sigma(Y \sqcup \{s\}, \{s\})$. -/
noncomputable def suspPlusIsoReducedSuspensionCoprod (Y : SSet.{0}) :
    suspPlus.obj Y ≅
      reducedSuspensionSSet (Y ⨿ (Δ[0] : SSet.{0}))
        ((coprod.inr : (Δ[0] : SSet.{0}) ⟶ Y ⨿ Δ[0]).app (op ⦋0⦌)
          (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
  refine suspPlusIsoReducedSuspensionWithBasepoint Y ≪≫
    reducedSuspensionCongrIso (withBasepointCoprodIso Y) none _ ?_
  dsimp [withBasepointCoprodIso]
  exact congrArg ((coprod.inr : (Δ[0] : SSet.{0}) ⟶ Y ⨿ (Δ[0] : SSet.{0})).app (op ⦋0⦌))
    (delta0_obj_eq _ _)

/-! #### Finiteness and `0`-simplex equivalence for `suspPlus` -/

instance instFiniteBaryIntervalSSetObj (n : ℕ) : Finite (baryIntervalSSet _⦋n⦌) :=
  Finite.of_injective (fun σ : baryIntervalSSet _⦋n⦌ ↦ σ.obj)
    fun _ _ h ↦ CategoryTheory.nerve.ext_of_isThin h

/-- Levelwise finiteness of `suspPlus.obj Y` whenever `Y _⦋n⦌` is finite. -/
instance instFiniteSuspPlusObj (Y : SSet.{0}) (n : ℕ) [Finite (Y _⦋n⦌)] :
    Finite ((suspPlus.obj Y) _⦋n⦌) :=
  Finite.of_surjective (Quotient.mk (suspPlusSetoid (Y _⦋n⦌) n)) Quotient.mk_surjective

/-- Canonical bijection `(suspPlus.obj Y) _⦋0⦌ ≃ Y _⦋0⦌ ⊕ Unit` sending the equator `[(y, mid)]`
to `Sum.inl y` and the collapsed apex to `Sum.inr ()`. -/
def suspPlusZeroEquiv (Y : SSet.{0}) : (suspPlus.obj Y) _⦋0⦌ ≃ Y _⦋0⦌ ⊕ Unit where
  toFun := Quotient.lift
    (fun p ↦ match p.1 with
      | none => Sum.inr ()
      | some y => if p.2.obj 0 = .mid then Sum.inl y else Sum.inr ())
    (fun p q h ↦ by
      rcases h with rfl | ⟨hp, hq⟩
      · rfl
      · have evalCollapsed : ∀ {r : Option (Y _⦋0⦌) × baryIntervalSSet _⦋0⦌},
            IsSuspPlusCollapsed r →
              (match r.1 with
                | none => Sum.inr ()
                | some y => if r.2.obj 0 = .mid then Sum.inl y else Sum.inr ()) = Sum.inr () := by
          intro ⟨u, σ⟩ hr
          cases u with
          | none => rfl
          | some y =>
            rcases hr with hnone | hb
            · cases hnone
            · have h0 := (isBaryBoundary_iff_obj_zero σ).mp hb
              simp [h0]
        rw [evalCollapsed hp, evalCollapsed hq])
  invFun
    | .inl y => suspPlusMk Y y (baryConstSimplex 0 .mid)
    | .inr () => suspPlusApex0 Y
  left_inv x := by
    refine Quotient.inductionOn x fun ⟨u, σ⟩ ↦ ?_
    cases u with
    | none =>
      exact Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)
    | some y =>
      dsimp
      split_ifs with h0
      · have hσ : σ = baryConstSimplex 0 .mid := by
          ext i
          fin_cases i
          exact h0
        rw [hσ]
        rfl
      · have hb : IsBaryBoundary σ := (isBaryBoundary_iff_obj_zero σ).mpr h0
        exact (suspPlusMk_eq_apexSimplex_of_isBaryBoundary Y y hb).symm
  right_inv s := by
    cases s with
    | inl y => rfl
    | inr u => cases u; rfl

theorem suspPlusZeroEquiv_equator (Y : SSet.{0}) (y : Y _⦋0⦌) :
    suspPlusZeroEquiv Y ((suspPlusEquator.app Y).app (op ⦋0⦌) y) = Sum.inl y := by
  rfl

@[simp]
theorem suspPlusZeroEquiv_apex (Y : SSet.{0}) :
    suspPlusZeroEquiv Y (suspPlusApex0 Y) = Sum.inr () := by
  rfl

/-! #### Equator nullhomotopy (`suspPlusEquatorHomotopy`) -/

private def baryHalfIntervalMap : Fin 2 →o BaryInterval where
  toFun
    | 0 => .mid
    | 1 => .right
  monotone' a b hab := by
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · exact BaryInterval.mid_le _
    · exact absurd hab (by decide)
    · exact le_rfl

private def deltaOneToBaryInterval : (Δ[1] : SSet.{0}) ⟶ baryIntervalSSet where
  app _ := ↾fun α ↦
    (baryHalfIntervalMap.monotone.comp (SSet.stdSimplex.objEquiv α).toOrderHom.monotone).functor
  naturality _ _ _ := by
    ext _ _
    rfl

private def prodToSuspPlus (Y : SSet.{0}) : Y ⊗ baryIntervalSSet ⟶ suspPlus.obj Y where
  app _ := ↾fun p ↦ suspPlusMk Y p.1 p.2
  naturality _ _ _ := rfl

/-- Explicit simplicial homotopy between the equator inclusion `suspPlusEquator.app Y` and the
constant map at the apex `suspPlusApex0 Y`, induced by `0 ↦ mid`, `1 ↦ right` in
`BaryInterval`. -/
noncomputable def suspPlusEquatorHomotopy (Y : SSet.{0}) :
    SSet.Homotopy (suspPlusEquator.app Y) (SSet.const (suspPlusApex0 Y)) where
  h := (Y ◁ deltaOneToBaryInterval) ≫ prodToSuspPlus Y
  h₀ := by
    ext n y
    obtain ⟨n⟩ := n
    induction n using SimplexCategory.rec with | _ n =>
    let y' : Y _⦋n⦌ := y
    let σ₀ : baryIntervalSSet _⦋n⦌ :=
      (baryHalfIntervalMap.monotone.comp
        (SSet.stdSimplex.objEquiv
          (((@SSet.ι₀ Y).app (op ⦋n⦌) y').2)).toOrderHom.monotone).functor
    have hσ₀ : σ₀ = baryConstSimplex n .mid := by
      ext i
      have hi : ((@SSet.ι₀ Y).app (op ⦋n⦌) y').2 i = 0 := SSet.ι₀_app_snd_apply y' i
      change baryHalfIntervalMap (((@SSet.ι₀ Y).app (op ⦋n⦌) y').2 i) = BaryInterval.mid
      rw [hi]
      rfl
    change suspPlusMk Y y' σ₀ = suspPlusMk Y y' (baryConstSimplex n .mid)
    rw [hσ₀]
  h₁ := by
    ext n y
    obtain ⟨n⟩ := n
    induction n using SimplexCategory.rec with | _ n =>
    let y' : Y _⦋n⦌ := y
    let σ₁ : baryIntervalSSet _⦋n⦌ :=
      (baryHalfIntervalMap.monotone.comp
        (SSet.stdSimplex.objEquiv
          (((@SSet.ι₁ Y).app (op ⦋n⦌) y').2)).toOrderHom.monotone).functor
    have hb : IsBaryBoundary σ₁ := by
      rw [isBaryBoundary_iff_obj_zero]
      have h0 : ((@SSet.ι₁ Y).app (op ⦋n⦌) y').2 0 = 1 := SSet.ι₁_app_snd_apply y' 0
      change baryHalfIntervalMap (((@SSet.ι₁ Y).app (op ⦋n⦌) y').2 0) ≠ BaryInterval.mid
      rw [h0]
      decide
    change suspPlusMk Y y' σ₁ =
      (suspPlus.obj Y).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (suspPlusApex0 Y)
    rw [suspPlusMk_eq_apexSimplex_of_isBaryBoundary Y y' hb]
    exact (suspPlus_ssetMap_apexSimplex Y (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).symm
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- In every positive degree `k + 1`, the equator inclusion `suspPlusEquator.app Y` induces the
zero map on simplicial homology over any coefficient ring `R`. -/
theorem homologyMap_suspPlusEquator_succ_eq_zero (Y : SSet.{0}) {k₀ : Type} [Ring k₀]
    (k : ℕ) :
    SSet.homologyMap (suspPlusEquator.app Y) (ModuleCat.of k₀ k₀) (k + 1) = 0 := by
  let R : ModuleCat.{0} k₀ := ModuleCat.of k₀ k₀
  have hhom := (suspPlusEquatorHomotopy Y).congr_homologyMap R (k + 1)
  rw [hhom]
  have hfac : SSet.const (suspPlusApex0 Y) =
      (SSet.stdSimplex.isTerminalObj₀.from Y) ≫ suspPlusApex Y := by
    symm
    exact suspPlusApex_comp_eq_const Y _
  rw [hfac, SSet.homologyMap_comp]
  have hz : IsZero (SSet.homology (Δ[0] : SSet.{0}) R (k + 1)) :=
    SSet.isZero_homology_of_hasDimensionLT (Δ[0] : SSet.{0}) R (k + 1) 1 (Nat.succ_pos k)
  rw [hz.eq_of_tgt (SSet.homologyMap (SSet.stdSimplex.isTerminalObj₀.from Y) R (k + 1)) 0,
    Limits.zero_comp]

/-! #### Simplicial circle `suspCircle := suspPlus.obj Δ[0]` and its homology -/

/-- The simplicial circle $\Sigma(\Delta[0]_+) = \mathrm{suspPlus}(\Delta[0])$. -/
abbrev suspCircle : SSet.{0} :=
  suspPlus.obj (Δ[0] : SSet.{0})

/-- Unique `n`-simplex of `Δ[0]`. -/
def ptSimplex (n : ℕ) : (Δ[0] : SSet.{0}) _⦋n⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)

/-- The `[mid, left]` `1`-simplex of `baryIntervalSSet`. -/
def baryEdgeLeft : baryIntervalSSet _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE BaryInterval.mid_lt_left.le)

/-- The `[mid, right]` `1`-simplex of `baryIntervalSSet`. -/
def baryEdgeRight : baryIntervalSSet _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE BaryInterval.mid_lt_right.le)

/-- Left meridian `1`-simplex of `suspCircle`. -/
def suspCircleEdgeLeft : suspCircle _⦋1⦌ :=
  suspPlusMk (Δ[0] : SSet.{0}) (ptSimplex 1) baryEdgeLeft

/-- Right meridian `1`-simplex of `suspCircle`. -/
def suspCircleEdgeRight : suspCircle _⦋1⦌ :=
  suspPlusMk (Δ[0] : SSet.{0}) (ptSimplex 1) baryEdgeRight

theorem not_isBaryBoundary_baryEdgeLeft : ¬ IsBaryBoundary baryEdgeLeft := by
  rw [isBaryBoundary_iff_obj_zero]
  dsimp [baryEdgeLeft]
  simp

theorem not_isBaryBoundary_baryEdgeRight : ¬ IsBaryBoundary baryEdgeRight := by
  rw [isBaryBoundary_iff_obj_zero]
  dsimp [baryEdgeRight]
  simp

theorem suspCircleEdgeLeft_ne_right : suspCircleEdgeLeft ≠ suspCircleEdgeRight := by
  intro h
  have h2 := (suspPlusMk_inj_of_not_isBaryBoundary not_isBaryBoundary_baryEdgeLeft h).2
  have hobj := congrArg (fun s ↦ s.obj 1) h2
  change BaryInterval.left = BaryInterval.right at hobj
  cases hobj

private lemma suspCircle_δ₀_edgeLeft :
    suspCircle.δ (0 : Fin 2) suspCircleEdgeLeft = suspPlusApex0 (Δ[0] : SSet.{0}) := by
  change suspPlusMk (Δ[0] : SSet.{0}) _
      ((CategoryTheory.nerve BaryInterval).δ (0 : Fin 2) baryEdgeLeft) = _
  apply suspPlusMk_eq_apexSimplex_of_isBaryBoundary
  rw [isBaryBoundary_iff_obj_zero]
  have h0 : ((CategoryTheory.nerve BaryInterval).δ (0 : Fin 2) baryEdgeLeft).obj 0 =
      baryEdgeLeft.obj 1 :=
    CategoryTheory.nerve.δ_obj (0 : Fin 2) baryEdgeLeft 0
  rw [h0]
  change BaryInterval.left ≠ BaryInterval.mid
  decide

private lemma suspCircle_δ₀_edgeRight :
    suspCircle.δ (0 : Fin 2) suspCircleEdgeRight = suspPlusApex0 (Δ[0] : SSet.{0}) := by
  change suspPlusMk (Δ[0] : SSet.{0}) _
      ((CategoryTheory.nerve BaryInterval).δ (0 : Fin 2) baryEdgeRight) = _
  apply suspPlusMk_eq_apexSimplex_of_isBaryBoundary
  rw [isBaryBoundary_iff_obj_zero]
  have h0 : ((CategoryTheory.nerve BaryInterval).δ (0 : Fin 2) baryEdgeRight).obj 0 =
      baryEdgeRight.obj 1 :=
    CategoryTheory.nerve.δ_obj (0 : Fin 2) baryEdgeRight 0
  rw [h0]
  change BaryInterval.right ≠ BaryInterval.mid
  decide

private lemma suspCircle_δ₁_edgeLeft :
    suspCircle.δ (1 : Fin 2) suspCircleEdgeLeft =
      suspPlusMk (Δ[0] : SSet.{0}) (ptSimplex 0) (baryConstSimplex 0 .mid) := by
  change suspPlusMk (Δ[0] : SSet.{0}) ((Δ[0] : SSet.{0}).map (SimplexCategory.δ 1).op (ptSimplex 1))
      ((CategoryTheory.nerve BaryInterval).δ (1 : Fin 2) baryEdgeLeft) = _
  have hpt : (Δ[0] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op (ptSimplex 1) =
      ptSimplex 0 :=
    delta0_obj_eq _ _
  have hb : (CategoryTheory.nerve BaryInterval).δ (1 : Fin 2) baryEdgeLeft =
      baryConstSimplex 0 .mid := by
    ext i
    fin_cases i
    exact CategoryTheory.nerve.δ_obj (1 : Fin 2) baryEdgeLeft 0
  rw [hpt, hb]

private lemma suspCircle_δ₁_edgeRight :
    suspCircle.δ (1 : Fin 2) suspCircleEdgeRight =
      suspPlusMk (Δ[0] : SSet.{0}) (ptSimplex 0) (baryConstSimplex 0 .mid) := by
  change suspPlusMk (Δ[0] : SSet.{0}) ((Δ[0] : SSet.{0}).map (SimplexCategory.δ 1).op (ptSimplex 1))
      ((CategoryTheory.nerve BaryInterval).δ (1 : Fin 2) baryEdgeRight) = _
  have hpt : (Δ[0] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op (ptSimplex 1) =
      ptSimplex 0 :=
    delta0_obj_eq _ _
  have hb : (CategoryTheory.nerve BaryInterval).δ (1 : Fin 2) baryEdgeRight =
      baryConstSimplex 0 .mid := by
    ext i
    fin_cases i
    exact CategoryTheory.nerve.δ_obj (1 : Fin 2) baryEdgeRight 0
  rw [hpt, hb]

/-- Every strict chain in `BaryInterval` has length at most `2` (at most `2` elements), so
`baryIntervalSSet` has dimension `< 2` (i.e. `HasDimensionLE 1`). -/
instance instHasDimensionLTBaryIntervalSSet : baryIntervalSSet.HasDimensionLT 2 where
  degenerate_eq_top n hn := by
    obtain _ | _ | m := n
    · omega
    · omega
    · ext σ
      simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
      rw [SSet.mem_degenerate_iff_notMem_nonDegenerate,
        PartialOrder.mem_nerve_nonDegenerate_iff_strictMono]
      intro hstrict
      let i0 : Fin (m + 3) := ⟨0, by omega⟩
      let i1 : Fin (m + 3) := ⟨1, by omega⟩
      let i2 : Fin (m + 3) := ⟨2, by omega⟩
      have h01 : σ.obj i0 < σ.obj i1 := hstrict (Fin.mk_lt_mk.mpr (by omega))
      have h12 : σ.obj i1 < σ.obj i2 := hstrict (Fin.mk_lt_mk.mpr (by omega))
      have h0 : σ.obj i0 = .mid := by
        rcases h01.le with h | h
        · exact h
        · exact absurd h h01.ne
      cases h1 : σ.obj i1 with
      | mid => exact h01.ne (h0.trans h1.symm)
      | left =>
        have := BaryInterval.le_of_left_le (h1 ▸ h12.le)
        exact h12.ne (h1.trans this.symm)
      | right =>
        have := BaryInterval.le_of_right_le (h1 ▸ h12.le)
        exact h12.ne (h1.trans this.symm)

/-- `suspCircle` has simplicial dimension `< 2` (all simplices in degree `n ≥ 2` are degenerate). -/
instance instHasDimensionLTSuspCircle : suspCircle.HasDimensionLT 2 where
  degenerate_eq_top n hn := by
    obtain _ | _ | m := n
    · omega
    · omega
    · ext x
      simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
      rcases suspPlus_simplex_cases (Δ[0] : SSet.{0}) x with rfl | ⟨y, σ, _, rfl⟩
      · have hσ : suspCircle.σ (0 : Fin (m + 2))
            (suspPlusApexSimplex (Δ[0] : SSet.{0}) (m + 1)) =
            suspPlusApexSimplex (Δ[0] : SSet.{0}) (m + 2) :=
          suspPlus_ssetMap_apexSimplex (Δ[0] : SSet.{0}) (SimplexCategory.σ 0)
        rw [← hσ]
        exact suspCircle.σ_mem_degenerate 0 _
      · have hdeg : σ ∈ baryIntervalSSet.degenerate (m + 2) := by
          rw [baryIntervalSSet.degenerate_eq_univ_of_hasDimensionLT 2 (m + 2) (by omega)]
          exact Set.mem_univ _
        rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hdeg
        rcases hdeg with ⟨i, τ, rfl⟩
        have hy : y = (Δ[0] : SSet.{0}).σ i (ptSimplex (m + 1)) := delta0_obj_eq _ _
        rw [hy]
        exact suspCircle.σ_mem_degenerate i (suspPlusMk (Δ[0] : SSet.{0}) (ptSimplex (m + 1)) τ)

/-- Consequently, `SSet.homology suspCircle R (k + 2)` is zero (`Subsingleton`) for all `k : ℕ`. -/
theorem subsingleton_suspCircle_homology_add_two {k₀ : Type} [Ring k₀] (k : ℕ) :
    Subsingleton ↥(SSet.homology suspCircle (ModuleCat.of k₀ k₀) (k + 2)) := by
  let R : ModuleCat.{0} k₀ := ModuleCat.of k₀ k₀
  have hz : IsZero (SSet.homology suspCircle R (k + 2)) :=
    SSet.isZero_homology_of_hasDimensionLT suspCircle R (k + 2) 2 (by omega)
  refine ⟨fun a b ↦ ?_⟩
  have hid : (𝟙 (SSet.homology suspCircle R (k + 2)) :
      SSet.homology suspCircle R (k + 2) ⟶ SSet.homology suspCircle R (k + 2)) = 0 :=
    hz.eq_of_src _ _
  calc a = ModuleCat.Hom.hom (𝟙 (SSet.homology suspCircle R (k + 2))) a := rfl
    _ = ModuleCat.Hom.hom (0 : SSet.homology suspCircle R (k + 2) ⟶ _) a := by rw [hid]
    _ = ModuleCat.Hom.hom (0 : SSet.homology suspCircle R (k + 2) ⟶ _) b := rfl
    _ = ModuleCat.Hom.hom (𝟙 (SSet.homology suspCircle R (k + 2))) b := by rw [hid]
    _ = b := rfl

/-- `suspCircle` is connected (`π₀` is subsingleton and nonempty). -/
instance instIsConnectedSuspCircle : suspCircle.IsConnected where
  nonempty := ⟨suspPlusApex0 (Δ[0] : SSet.{0})⟩
  allEq := SSet.π₀.rec fun x ↦ SSet.π₀.rec fun y ↦ by
    have key : ∀ z : suspCircle _⦋0⦌,
        SSet.π₀.mk z = SSet.π₀.mk (suspPlusApex0 (Δ[0] : SSet.{0})) := by
      intro z
      rcases suspPlus_simplex_cases (Δ[0] : SSet.{0}) z with rfl | ⟨u, σ, hσ, rfl⟩
      · rfl
      · have h0 : σ.obj 0 = .mid := by
          by_contra hne
          exact hσ ((isBaryBoundary_iff_obj_zero σ).mpr hne)
        have hσeq : σ = baryConstSimplex 0 .mid := by
          ext i; fin_cases i; exact h0
        have hueq : u = ptSimplex 0 := delta0_obj_eq _ _
        rw [hueq, hσeq]
        let e : suspCircle.Edge
            (suspPlusMk (Δ[0] : SSet.{0}) (ptSimplex 0) (baryConstSimplex 0 .mid))
            (suspPlusApex0 (Δ[0] : SSet.{0})) :=
          SSet.Edge.mk suspCircleEdgeLeft suspCircle_δ₁_edgeLeft suspCircle_δ₀_edgeLeft
        exact SSet.π₀.sound e
    exact (key x).trans (key y).symm

/-- Fundamental `1`-chain morphism `ℚ ⟶ C_1(suspCircle; ℚ)` sending `1` to
`e_left - e_right`. -/
noncomputable def suspCircleFundChainHom :
    ModuleCat.of ℚ ℚ ⟶ (suspCircle.chainComplex (ModuleCat.of ℚ ℚ)).X 1 :=
  suspCircle.ιChainComplex (R := ModuleCat.of ℚ ℚ) suspCircleEdgeLeft -
    suspCircle.ιChainComplex (R := ModuleCat.of ℚ ℚ) suspCircleEdgeRight

/-- Explicit fundamental `1`-chain `e_left - e_right` in `C_1(suspCircle; ℚ)`. -/
noncomputable def suspCircleFundChain :
    (suspCircle.chainComplex (ModuleCat.of ℚ ℚ)).X 1 :=
  ModuleCat.Hom.hom suspCircleFundChainHom (1 : ℚ)

theorem suspCircleFundChainHom_d :
    suspCircleFundChainHom ≫ (suspCircle.chainComplex (ModuleCat.of ℚ ℚ)).d 1 0 = 0 := by
  dsimp [suspCircleFundChainHom]
  rw [Preadditive.sub_comp, suspCircle.ιChainComplex_d, suspCircle.ιChainComplex_d,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    suspCircle_δ₀_edgeLeft, suspCircle_δ₁_edgeLeft,
    suspCircle_δ₀_edgeRight, suspCircle_δ₁_edgeRight, sub_self]

/-- The fundamental `1`-cycle morphism `ℚ ⟶ Z_1(suspCircle; ℚ)`. -/
noncomputable def suspCircleFundCycleHom :
    ModuleCat.of ℚ ℚ ⟶ (suspCircle.chainComplex (ModuleCat.of ℚ ℚ)).cycles 1 :=
  (suspCircle.chainComplex (ModuleCat.of ℚ ℚ)).liftCycles
    suspCircleFundChainHom 0 (by simp) suspCircleFundChainHom_d

/-- The fundamental homology class `[e_left - e_right] ∈ H_1(suspCircle; ℚ)`. -/
noncomputable def suspCircleFundClass :
    ↥(SSet.homology suspCircle (ModuleCat.of ℚ ℚ) 1) :=
  ModuleCat.Hom.hom
    (suspCircleFundCycleHom ≫
      (suspCircle.chainComplex (ModuleCat.of ℚ ℚ)).homologyπ 1)
    (1 : ℚ)

private noncomputable def coeffLeftFunctional :
    (suspCircle.chainComplex (ModuleCat.of ℚ ℚ)).X 1 ⟶ ModuleCat.of ℚ ℚ :=
  Cofan.IsColimit.desc (suspCircle.isColimitChainComplexXCofan (ModuleCat.of ℚ ℚ) 1) fun s ↦ by
    classical
    exact if s = suspCircleEdgeLeft then 𝟙 (ModuleCat.of ℚ ℚ) else 0

private lemma ι_coeffLeftFunctional (s : suspCircle _⦋1⦌) :
    suspCircle.ιChainComplex (R := ModuleCat.of ℚ ℚ) s ≫ coeffLeftFunctional =
      (by classical exact if s = suspCircleEdgeLeft then 𝟙 (ModuleCat.of ℚ ℚ) else 0) :=
  Cofan.IsColimit.fac (suspCircle.isColimitChainComplexXCofan (ModuleCat.of ℚ ℚ) 1) _ s

private lemma σ_zero_ne_suspCircleEdgeLeft (z : suspCircle _⦋0⦌) :
    suspCircle.σ (0 : Fin 1) z ≠ suspCircleEdgeLeft := by
  intro heq
  rcases suspPlus_simplex_cases (Δ[0] : SSet.{0}) z with rfl | ⟨u, σ, _, rfl⟩
  · have hapex : suspCircle.σ (0 : Fin 1) (suspPlusApex0 (Δ[0] : SSet.{0})) =
        suspPlusApexSimplex (Δ[0] : SSet.{0}) 1 :=
      suspPlus_ssetMap_apexSimplex (Δ[0] : SSet.{0}) (SimplexCategory.σ 0)
    rw [hapex] at heq
    exact suspPlusMk_ne_apexSimplex_of_not_isBaryBoundary _ not_isBaryBoundary_baryEdgeLeft
      heq.symm
  · have hinj := (suspPlusMk_inj_of_not_isBaryBoundary not_isBaryBoundary_baryEdgeLeft
      heq.symm).2
    have h00 := congrArg (fun s ↦ s.obj 0) hinj
    have h11 := congrArg (fun s ↦ s.obj 1) hinj
    have hs0 : ((CategoryTheory.nerve BaryInterval).σ (0 : Fin 1) σ).obj 0 = σ.obj 0 :=
      CategoryTheory.nerve.σ_obj (0 : Fin 1) σ 0
    have hs1 : ((CategoryTheory.nerve BaryInterval).σ (0 : Fin 1) σ).obj 1 = σ.obj 0 :=
      CategoryTheory.nerve.σ_obj (0 : Fin 1) σ 1
    change BaryInterval.mid = ((CategoryTheory.nerve BaryInterval).σ (0 : Fin 1) σ).obj 0 at h00
    change BaryInterval.left = ((CategoryTheory.nerve BaryInterval).σ (0 : Fin 1) σ).obj 1 at h11
    rw [hs0] at h00
    rw [hs1] at h11
    exact absurd (h00.trans h11.symm) (by decide)

private lemma d_two_one_coeffLeftFunctional :
    (suspCircle.chainComplex (ModuleCat.of ℚ ℚ)).d 2 1 ≫ coeffLeftFunctional = 0 := by
  classical
  apply SSet.chainComplex_hom_ext
  intro τ
  rw [Limits.comp_zero]
  have hd : τ ∈ suspCircle.degenerate 2 := by
    rw [suspCircle.degenerate_eq_univ_of_hasDimensionLT 2 2 le_rfl]
    exact Set.mem_univ _
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hd
  rcases hd with ⟨i, e, rfl⟩
  rw [suspCircle.ιChainComplex_d_assoc, Preadditive.sum_comp, Fin.sum_univ_three]
  fin_cases i
  · have h0 : suspCircle.δ (0 : Fin 3) (suspCircle.σ (0 : Fin 2) e) = e :=
      suspCircle.δ_comp_σ_self_apply (0 : Fin 2) e
    have h1 : suspCircle.δ (1 : Fin 3) (suspCircle.σ (0 : Fin 2) e) = e :=
      suspCircle.δ_comp_σ_succ_apply (0 : Fin 2) e
    have h2 : suspCircle.δ (2 : Fin 3) (suspCircle.σ (0 : Fin 2) e) =
        suspCircle.σ (0 : Fin 1) (suspCircle.δ (1 : Fin 2) e) :=
      suspCircle.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) e
    have h2ne := σ_zero_ne_suspCircleEdgeLeft (suspCircle.δ (1 : Fin 2) e)
    simp [h0, h1, h2, ι_coeffLeftFunctional, h2ne]
  · have h0 : suspCircle.δ (0 : Fin 3) (suspCircle.σ (1 : Fin 2) e) =
        suspCircle.σ (0 : Fin 1) (suspCircle.δ (0 : Fin 2) e) :=
      suspCircle.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide) e
    have h1 : suspCircle.δ (1 : Fin 3) (suspCircle.σ (1 : Fin 2) e) = e :=
      suspCircle.δ_comp_σ_self_apply (1 : Fin 2) e
    have h2 : suspCircle.δ (2 : Fin 3) (suspCircle.σ (1 : Fin 2) e) = e :=
      suspCircle.δ_comp_σ_succ_apply (1 : Fin 2) e
    have h0ne := σ_zero_ne_suspCircleEdgeLeft (suspCircle.δ (0 : Fin 2) e)
    simp [h0, h1, h2, ι_coeffLeftFunctional, h0ne]

/-- Linear functional `H_1(suspCircle; ℚ) ⟶ ℚ` reading the `[mid, left]` coefficient, sending
`suspCircleFundClass` to `1`. -/
noncomputable def suspCircleHomologyOneFunctional :
    SSet.homology suspCircle (ModuleCat.of ℚ ℚ) 1 ⟶ ModuleCat.of ℚ ℚ :=
  (suspCircle.chainComplex (ModuleCat.of ℚ ℚ)).homologyι 1 ≫
    (suspCircle.chainComplex (ModuleCat.of ℚ ℚ)).descOpcycles coeffLeftFunctional 2 (by simp)
      d_two_one_coeffLeftFunctional

theorem suspCircleHomologyOneFunctional_fundClass :
    ModuleCat.Hom.hom suspCircleHomologyOneFunctional suspCircleFundClass = 1 := by
  let R : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  let K := suspCircle.chainComplex R
  have hcomm : suspCircleFundCycleHom ≫ K.homologyπ 1 ≫ suspCircleHomologyOneFunctional =
      𝟙 R := by
    dsimp [suspCircleHomologyOneFunctional]
    rw [HomologicalComplex.homology_π_ι_assoc (K := K) 1,
      HomologicalComplex.p_descOpcycles]
    dsimp [suspCircleFundCycleHom]
    rw [HomologicalComplex.liftCycles_i_assoc]
    dsimp [suspCircleFundChainHom]
    rw [Preadditive.sub_comp, ι_coeffLeftFunctional, ι_coeffLeftFunctional]
    simp [suspCircleEdgeLeft_ne_right.symm]
    rfl
  have happ := congrArg (fun f ↦ ModuleCat.Hom.hom f (1 : ℚ)) hcomm
  dsimp [R, K] at happ
  simpa [suspCircleFundClass] using happ

/-- `suspCircleFundClass` is a nonzero element of `H_1(suspCircle; ℚ)`. -/
theorem suspCircleFundClass_ne_zero : suspCircleFundClass ≠ 0 := by
  intro h0
  have h1 := suspCircleHomologyOneFunctional_fundClass
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- Rational first homology `H_1(suspCircle; ℚ)` of the simplicial circle is nontrivial. -/
theorem nontrivial_suspCircle_homology_one :
    Nontrivial ↥(SSet.homology suspCircle (ModuleCat.of ℚ ℚ) 1) :=
  ⟨suspCircleFundClass, 0, suspCircleFundClass_ne_zero⟩

end Papers.arxiv_2208_01450
