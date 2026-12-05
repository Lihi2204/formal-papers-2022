module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudra Narayan Padhan, Ibrahem Yakzan Hasan,
   Sushree Sangeeta Pradhan, "On the dimension of non-abelian tensor square of Lie
   superalgebras", arXiv:2209.09514 (v1), https://arxiv.org/abs/2209.09514v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_09514.Basic
public import Papers.arxiv_2209_09514.QuadraticFunctor

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Actions, Crossed Modules, and Universal Non-Abelian Tensor Products of Lie Superalgebras

This module formalizes Lie superalgebra actions, semidirect products `M ⋊ P`, crossed modules,
compatible mutual actions, Lie superpairings, and the universal non-abelian tensor product `M ⊗ N`
from Section 3 of Padhan, Hasan, and Pradhan, *On the dimension of non-abelian tensor square of Lie
superalgebras* (`arXiv:2209.09514v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_09514.Action`, `Papers.arxiv_2209_09514.adjointAction`,
  `Papers.arxiv_2209_09514.trivialAction`, `Papers.arxiv_2209_09514.idealAction`: Lie
  superalgebra actions and canonical adjoint, trivial, and graded-ideal actions.
- `Papers.arxiv_2209_09514.SemidirectProduct`, `Papers.arxiv_2209_09514.semidirectGrading`,
  `Papers.arxiv_2209_09514.instLieSuperalgebraSemidirectProduct`,
  `Papers.arxiv_2209_09514.CrossedModule`, `Papers.arxiv_2209_09514.AreCompatibleActions`:
  semidirect products `M ⋊ P`, crossed modules, and compatible mutual actions.
- `Papers.arxiv_2209_09514.IsLieSuperpairing`, `Papers.arxiv_2209_09514.NonabelianTensor`,
  `Papers.arxiv_2209_09514.nonabelianTensorGrading`, `Papers.arxiv_2209_09514.tmul`,
  `Papers.arxiv_2209_09514.nonabelianTensorLift`, `Papers.arxiv_2209_09514.nonabelianTensorMap`,
  `Papers.arxiv_2209_09514.nonabelianTensorEquiv`: Lie superpairings, universal non-abelian
  tensor product `M ⊗ N`, universal lift, and functoriality.

## Source correspondence

- Section 3 (`Non-abelian tensor products`, lines 195–239 and line 291) of
  `main.tex` (`arXiv:2209.09514v1`):
  - Lines 196–210, 291: actions, semidirect products `M ⋊ P`, and crossed modules (`Action`,
    `SemidirectProduct`, `CrossedModule`, `CrossedModule.id`).
  - Lines 212–239: Lie superpairings, universal non-abelian tensor product `M ⊗ N`, and compatible
    actions (`IsLieSuperpairing`, `NonabelianTensor`, `AreCompatibleActions`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_09514

open scoped TensorProduct

private lemma map_units_smul_local {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) :
    f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_mem_local {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) (u : ℤˣ) {x : M} (hx : x ∈ S) : u • x ∈ S := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> [simpa; simpa using S.neg_mem hx]

private lemma coe_units_smul_sub {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {S : Submodule R L} (u : ℤˣ) (z : ↥S) : ((u • z : ↥S) : L) = u • (z : L) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma zmod2_ne_add_one_local (i : ZMod 2) : i ≠ i + 1 := by
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;> decide

/-! ### 1. Lie Superalgebra Actions, Semidirect Products, Crossed Modules, and Compatibility -/

section Actions
variable {R P M : Type*} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]

/-- An action `(p, m) ↦ ᵖm` of a Lie superalgebra `(P, 𝒫')` on a Lie superalgebra `(M, ℳ)` is an
even `R`-bilinear map `P →ₗ[R] M →ₗ[R] M` acting by Lie superderivations on `(M, ℳ)` and mapping
the superbracket on `P` to the supercommutator of actions. -/
@[ext] structure Action (𝒫' : ZMod 2 → Submodule R P) (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition 𝒫'] [DirectSum.Decomposition ℳ]
    [LieSuperalgebra R 𝒫'] [LieSuperalgebra R ℳ] where
  /-- Underlying `R`-bilinear action map `P →ₗ[R] M →ₗ[R] M`. -/
  act : P →ₗ[R] M →ₗ[R] M
  /-- Even degree: `ᵖm ∈ ℳ (i + j)` whenever `p ∈ 𝒫' i` and `m ∈ ℳ j`. -/
  act_mem : ∀ ⦃i j : ZMod 2⦄ ⦃p : P⦄ ⦃m : M⦄, p ∈ 𝒫' i → m ∈ ℳ j → act p m ∈ ℳ (i + j)
  /-- Action of a bracket `[p, p']` equals the supercommutator of actions. -/
  map_bracket_left : ∀ ⦃i j : ZMod 2⦄ ⦃p p' : P⦄ (m : M), p ∈ 𝒫' i → p' ∈ 𝒫' j →
    act (LieSuperalgebra.bracket 𝒫' p p') m =
      act p (act p' m) - Superalgebra.koszulSign i j • act p' (act p m)
  /-- Graded Leibniz derivation rule in the right argument. -/
  leibniz_right : ∀ ⦃i j : ZMod 2⦄ ⦃p : P⦄ ⦃m : M⦄ (m' : M), p ∈ 𝒫' i → m ∈ ℳ j →
    act p (LieSuperalgebra.bracket ℳ m m') =
      LieSuperalgebra.bracket ℳ (act p m) m' +
        Superalgebra.koszulSign i j • LieSuperalgebra.bracket ℳ m (act p m')

section ActionAPI
variable {𝒫' : ZMod 2 → Submodule R P} {ℳ : ZMod 2 → Submodule R M}
variable [DirectSum.Decomposition 𝒫'] [DirectSum.Decomposition ℳ]
variable [LieSuperalgebra R 𝒫'] [LieSuperalgebra R ℳ]

/-- Coercion of `Action 𝒫' ℳ` to functions `P → M →ₗ[R] M`. -/
instance instFunLikeAction : FunLike (Action 𝒫' ℳ) P (M →ₗ[R] M) :=
  { coe := fun a ↦ a.act, coe_injective := fun _ _ h ↦ Action.ext (LinearMap.ext (congrFun h)) }

/-- `R`-linear map class instance for `Action 𝒫' ℳ`. -/
instance instLinearMapClassAction : LinearMapClass (Action 𝒫' ℳ) R P (M →ₗ[R] M) where
  map_add a := a.act.map_add; map_smulₛₗ a := a.act.map_smul

@[simp, grind =] theorem Action.act_apply (a : Action 𝒫' ℳ) (p : P) (m : M) :
    a.act p m = a p m := rfl

/-- Even degree rule for `Action` coerced to a function: `a p m ∈ ℳ (i + j)`. -/
theorem Action.act_mem_coe (a : Action 𝒫' ℳ) {i j : ZMod 2} {p : P} {m : M}
    (hp : p ∈ 𝒫' i) (hm : m ∈ ℳ j) : a p m ∈ ℳ (i + j) := a.act_mem hp hm

/-- For `p ∈ 𝒫' i`, `a p` is a Lie superderivation of `(M, ℳ)` of parity `i`. -/
theorem Action.isLieSuperderivation (a : Action 𝒫' ℳ) {i : ZMod 2} {p : P} (hp : p ∈ 𝒫' i) :
    LieSuperalgebra.IsLieSuperderivation ℳ i (a p) :=
  ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun j _ hm ↦ by
      rw [add_comm j i]; exact a.act_mem hp hm, fun _ _ hm m' ↦ a.leibniz_right m' hp hm⟩

end ActionAPI

/-- The canonical adjoint action `(x, y) ↦ [x, y]` of a Lie superalgebra `(M, ℳ)` on itself. -/
def adjointAction (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]
    [LieSuperalgebra R ℳ] : Action ℳ ℳ where
  act := LieSuperalgebra.bracket ℳ
  act_mem {_ _ _ _} hp hm := LieSuperalgebra.bracket_mem_grading hp hm
  map_bracket_left {_ _ _ _} m hp hp' := LieSuperalgebra.bracket_bracket_left ℳ m hp hp'
  leibniz_right {_ _ _ _} m' hp hm := LieSuperalgebra.bracket_jacobi m' hp hm

@[simp, grind =] theorem adjointAction_apply (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition ℳ] [LieSuperalgebra R ℳ] (x y : M) :
    adjointAction ℳ x y = LieSuperalgebra.bracket ℳ x y := rfl

/-- The trivial (zero) action `(p, m) ↦ 0` of `(P, 𝒫')` on `(M, ℳ)`. -/
def trivialAction (𝒫' : ZMod 2 → Submodule R P) (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition 𝒫'] [DirectSum.Decomposition ℳ]
    [LieSuperalgebra R 𝒫'] [LieSuperalgebra R ℳ] : Action 𝒫' ℳ :=
  { act := 0, act_mem := fun {_ _ _ _} _ _ ↦ zero_mem _,
    map_bracket_left := fun {_ _ _ _} _ _ _ ↦ by simp,
    leibniz_right := fun {_ _ _ _} _ _ _ ↦ by simp }

@[simp, grind =] theorem trivialAction_apply (𝒫' : ZMod 2 → Submodule R P)
    (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition 𝒫'] [DirectSum.Decomposition ℳ]
    [LieSuperalgebra R 𝒫'] [LieSuperalgebra R ℳ] (p : P) (m : M) :
    trivialAction 𝒫' ℳ p m = 0 := rfl

end Actions

section IdealAction

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- Canonical `DirectSum.Decomposition` instance on a graded ideal `I` via `subGrading ℒ I`. -/
@[instance_reducible] def idealDecomposition {I : Submodule R L} (hI : IsGradedIdeal ℒ I) :
    DirectSum.Decomposition (Superalgebra.subGrading ℒ I) :=
  Superalgebra.decompositionSubGrading ℒ hI.1

/-- Canonical `LieSuperalgebra R` structure on a graded ideal `I` via `subGrading ℒ I`. -/
@[instance_reducible] def idealLieSuperalgebra {I : Submodule R L} (hI : IsGradedIdeal ℒ I) :
    let _ := idealDecomposition ℒ hI
    LieSuperalgebra R (Superalgebra.subGrading ℒ I) :=
  let _ := idealDecomposition ℒ hI
  LieSuperalgebra.subalgebra ℒ hI.1 fun x hx y _ ↦ hI.2 x hx y

theorem coe_idealLieSuperalgebra_bracket {I : Submodule R L}
    (hI : IsGradedIdeal ℒ I) (x y : ↥I) :
    let _ := idealDecomposition ℒ hI; let _ := idealLieSuperalgebra ℒ hI
    (((idealLieSuperalgebra ℒ hI).bracket x y : ↥I) : L) = LieSuperalgebra.bracket ℒ x.1 y.1 := rfl

/-- Canonical action `(x, y) ↦ [x, y]` of a graded ideal `I` on a graded ideal `J` inside
`(L, ℒ)`. -/
def idealAction {I J : Submodule R L} (hI : IsGradedIdeal ℒ I) (hJ : IsGradedIdeal ℒ J) :
    let _ := idealDecomposition ℒ hI; let _ := idealDecomposition ℒ hJ
    let _ := idealLieSuperalgebra ℒ hI; let _ := idealLieSuperalgebra ℒ hJ
    Action (Superalgebra.subGrading ℒ I) (Superalgebra.subGrading ℒ J) :=
  let _ := idealDecomposition ℒ hI; let _ := idealDecomposition ℒ hJ
  let _ := idealLieSuperalgebra ℒ hI; let _ := idealLieSuperalgebra ℒ hJ
  { act := LinearMap.mk₂ R
      (fun x y ↦ ⟨LieSuperalgebra.bracket ℒ x.1 y.1,
        IsGradedIdeal.bracket_mem_right ℒ hJ x.1 y.2⟩)
      (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
      (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
    act_mem := fun {_ _ _ _} hx hy ↦ LieSuperalgebra.bracket_mem_grading (ℒ := ℒ) hx hy
    map_bracket_left := fun {i j x x'} y hx hx' ↦ Subtype.ext <| by
      change LieSuperalgebra.bracket ℒ (LieSuperalgebra.bracket ℒ x.1 x'.1) y.1 =
        LieSuperalgebra.bracket ℒ x.1 (LieSuperalgebra.bracket ℒ x'.1 y.1) -
          ((Superalgebra.koszulSign i j • (⟨LieSuperalgebra.bracket ℒ x'.1
            (LieSuperalgebra.bracket ℒ x.1 y.1), _⟩ : ↥J) : ↥J) : L)
      rw [coe_units_smul_sub]; exact LieSuperalgebra.bracket_bracket_left ℒ y.1 hx hx'
    leibniz_right := fun {i j x y} y' hx hy ↦ Subtype.ext <| by
      change LieSuperalgebra.bracket ℒ x.1 (LieSuperalgebra.bracket ℒ y.1 y'.1) =
        LieSuperalgebra.bracket ℒ (LieSuperalgebra.bracket ℒ x.1 y.1) y'.1 +
          ((Superalgebra.koszulSign i j • (⟨LieSuperalgebra.bracket ℒ y.1
            (LieSuperalgebra.bracket ℒ x.1 y'.1), _⟩ : ↥J) : ↥J) : L)
      rw [coe_units_smul_sub]; exact LieSuperalgebra.bracket_jacobi y'.1 hx hy }

@[simp] theorem coe_idealAction_apply {I J : Submodule R L}
    (hI : IsGradedIdeal ℒ I) (hJ : IsGradedIdeal ℒ J) (x : ↥I) (y : ↥J) :
    let _ := idealDecomposition ℒ hI; let _ := idealDecomposition ℒ hJ
    let _ := idealLieSuperalgebra ℒ hI; let _ := idealLieSuperalgebra ℒ hJ
    ((idealAction ℒ hI hJ x y : ↥J) : L) = LieSuperalgebra.bracket ℒ x.1 y.1 := rfl

end IdealAction

section SemidirectAndCrossed

private lemma units_smul_comm_smul {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    (u : ℤˣ) (r : R) (x : M) : u • (r • x) = r • (u • x) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

variable {R P M : Type*} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
variable {𝒫' : ZMod 2 → Submodule R P} {ℳ : ZMod 2 → Submodule R M}
variable [DirectSum.Decomposition 𝒫'] [DirectSum.Decomposition ℳ]
variable [LieSuperalgebra R 𝒫'] [LieSuperalgebra R ℳ]

/-- Carrier `M × P` of the semidirect product `M ⋊ P` associated to `act : Action 𝒫' ℳ`. -/
abbrev SemidirectProduct (_act : Action 𝒫' ℳ) : Type _ := M × P

/-- Canonical `ZMod 2`-grading `(ℳ i).prod (𝒫' i)` on `SemidirectProduct act`. -/
def semidirectGrading (act : Action 𝒫' ℳ) (i : ZMod 2) : Submodule R (SemidirectProduct act) :=
  prodSuperGrading ℳ 𝒫' i
theorem semidirectGrading_def (act : Action 𝒫' ℳ) (i : ZMod 2) :
    semidirectGrading act i = prodSuperGrading ℳ 𝒫' i := rfl
@[simp, grind =] theorem mem_semidirectGrading_iff {act : Action 𝒫' ℳ} {i : ZMod 2}
    {x : SemidirectProduct act} :
    x ∈ semidirectGrading act i ↔ x.1 ∈ ℳ i ∧ x.2 ∈ 𝒫' i := Submodule.mem_prod

/-- Computable internal `ZMod 2`-decomposition on `SemidirectProduct act`. -/
instance instDecompositionSemidirectGrading (act : Action 𝒫' ℳ) :
    DirectSum.Decomposition (semidirectGrading act) := instDecompositionProdSuperGrading ℳ 𝒫'

/-- Koszul-twisted action sum used in the semidirect-product superbracket. -/
def semidirectTwist (act : Action 𝒫' ℳ) : P →ₗ[R] M →ₗ[R] M :=
  LinearMap.mk₂ R
    (fun p' m ↦
      Superalgebra.koszulSign 0 0 • act (Superalgebra.proj 𝒫' 0 p') (Superalgebra.proj ℳ 0 m) +
      Superalgebra.koszulSign 0 1 • act (Superalgebra.proj 𝒫' 1 p') (Superalgebra.proj ℳ 0 m) +
      Superalgebra.koszulSign 1 0 • act (Superalgebra.proj 𝒫' 0 p') (Superalgebra.proj ℳ 1 m) +
      Superalgebra.koszulSign 1 1 • act (Superalgebra.proj 𝒫' 1 p') (Superalgebra.proj ℳ 1 m))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, smul_add]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add, units_smul_comm_smul])
    (fun _ _ _ ↦ by simp only [map_add, smul_add]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, smul_add, units_smul_comm_smul])

private lemma semidirectTwist_of_mem (act : Action 𝒫' ℳ) {i j : ZMod 2} {m : M} {p' : P}
    (hm : m ∈ ℳ i) (hp' : p' ∈ 𝒫' j) :
    semidirectTwist act p' m = Superalgebra.koszulSign i j • act p' m := by
  have hm' : Superalgebra.proj ℳ (i + 1) m = 0 :=
    Superalgebra.proj_of_mem_ne ℳ hm (zmod2_ne_add_one_local i)
  have hp'' : Superalgebra.proj 𝒫' (j + 1) p' = 0 :=
    Superalgebra.proj_of_mem_ne 𝒫' hp' (zmod2_ne_add_one_local j)
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [semidirectTwist, LinearMap.mk₂_apply]
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl <;>
    simp_all [Superalgebra.proj_of_mem_same ℳ hm, Superalgebra.proj_of_mem_same 𝒫' hp']

/-- Underlying `R`-bilinear superbracket on `SemidirectProduct act`. -/
def semidirectBracket (act : Action 𝒫' ℳ) :
    SemidirectProduct act →ₗ[R] SemidirectProduct act →ₗ[R] SemidirectProduct act :=
  LinearMap.mk₂ R
    (fun x y ↦ (LieSuperalgebra.bracket ℳ x.1 y.1 + act x.2 y.1 - semidirectTwist act y.2 x.1,
        LieSuperalgebra.bracket 𝒫' x.2 y.2))
    (fun _ _ _ ↦ Prod.ext (by simp; abel) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp [smul_sub, smul_add]) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp; abel) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp [smul_sub, smul_add]) (by simp))

private lemma semidirectBracket_of_mem_aux (act : Action 𝒫' ℳ) {i j : ZMod 2}
    {x y : SemidirectProduct act} (hx : x ∈ semidirectGrading act i)
    (hy : y ∈ semidirectGrading act j) :
    semidirectBracket act x y =
      (LieSuperalgebra.bracket ℳ x.1 y.1 + act x.2 y.1 - Superalgebra.koszulSign i j • act y.2 x.1,
       LieSuperalgebra.bracket 𝒫' x.2 y.2) := by
  rw [semidirectBracket, LinearMap.mk₂_apply, semidirectTwist_of_mem act hx.1 hy.2]

private lemma Action.map_bracket_left_coe (act : Action 𝒫' ℳ) {i j : ZMod 2} {p p' : P} (m : M)
    (hp : p ∈ 𝒫' i) (hp' : p' ∈ 𝒫' j) :
    act (LieSuperalgebra.bracket 𝒫' p p') m =
      act p (act p' m) - Superalgebra.koszulSign i j • act p' (act p m) :=
  act.map_bracket_left m hp hp'

private lemma Action.leibniz_right_coe (act : Action 𝒫' ℳ) {i j : ZMod 2} {p : P} {m : M}
    (m' : M) (hp : p ∈ 𝒫' i) (hm : m ∈ ℳ j) :
    act p (LieSuperalgebra.bracket ℳ m m') =
      LieSuperalgebra.bracket ℳ (act p m) m' +
        Superalgebra.koszulSign i j • LieSuperalgebra.bracket ℳ m (act p m') :=
  act.leibniz_right m' hp hm

private lemma semidirectBracket_mem_grading (act : Action 𝒫' ℳ) {i j : ZMod 2}
    {x y : SemidirectProduct act} (hx : x ∈ semidirectGrading act i)
    (hy : y ∈ semidirectGrading act j) :
    semidirectBracket act x y ∈ semidirectGrading act (i + j) := by
  rw [semidirectBracket_of_mem_aux act hx hy, mem_semidirectGrading_iff]
  exact ⟨sub_mem (add_mem (LieSuperalgebra.bracket_mem_grading hx.1 hy.1)
    (act.act_mem hx.2 hy.1))
      (add_comm i j ▸ units_smul_mem_local _ _ (act.act_mem hy.2 hx.1)),
    LieSuperalgebra.bracket_mem_grading hx.2 hy.2⟩

/-- Canonical `LieSuperalgebra` structure on the semidirect product `M ⋊ P`. -/
instance instLieSuperalgebraSemidirectProduct (act : Action 𝒫' ℳ) :
    LieSuperalgebra R (semidirectGrading act) where
  bracket := semidirectBracket act
  bracket_mem_grading {i j x y} hx hy := by exact semidirectBracket_mem_grading act hx hy
  bracket_skew {i j x y} hx hy := by
    rw [semidirectBracket_of_mem_aux act hx hy, semidirectBracket_of_mem_aux act hy hx]
    refine Prod.ext ?_ (LieSuperalgebra.bracket_skew hx.2 hy.2)
    change LieSuperalgebra.bracket ℳ x.1 y.1 + act x.2 y.1 -
        Superalgebra.koszulSign i j • act y.2 x.1 =
      -(Superalgebra.koszulSign i j • (LieSuperalgebra.bracket ℳ y.1 x.1 + act y.2 x.1 -
          Superalgebra.koszulSign j i • act x.2 y.1))
    rw [LieSuperalgebra.bracket_skew hx.1 hy.1, smul_sub, smul_add, smul_smul,
      Superalgebra.koszulSign_comm j i, Superalgebra.koszulSign_mul_self, one_smul]; abel
  bracket_jacobi {i j x y} z hx hy := by
    have hhom : ∀ {k : ZMod 2} {w : SemidirectProduct act}, w ∈ semidirectGrading act k →
        semidirectBracket act x (semidirectBracket act y w) =
          semidirectBracket act (semidirectBracket act x y) w +
            Superalgebra.koszulSign i j • semidirectBracket act y (semidirectBracket act x w) := by
      intro k w hw
      rw [semidirectBracket_of_mem_aux act hx (semidirectBracket_mem_grading act hy hw),
        semidirectBracket_of_mem_aux act hy hw,
        semidirectBracket_of_mem_aux act (semidirectBracket_mem_grading act hx hy) hw,
        semidirectBracket_of_mem_aux act hx hy,
        semidirectBracket_of_mem_aux act hy (semidirectBracket_mem_grading act hx hw),
        semidirectBracket_of_mem_aux act hx hw]
      refine Prod.ext ?_ (LieSuperalgebra.bracket_jacobi w.2 hx.2 hy.2)
      have hbr_smul : (Superalgebra.koszulSign i j • LieSuperalgebra.bracket ℳ (act y.2 x.1)) w.1 =
          Superalgebra.koszulSign i j • LieSuperalgebra.bracket ℳ (act y.2 x.1) w.1 := by
        rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with h | h <;> simp [h]
      simp only [Prod.fst_add, Prod.smul_fst, map_sub, map_add, LinearMap.sub_apply,
        LinearMap.add_apply, map_units_smul_local, hbr_smul]
      have hwx : act w.2 x.1 ∈ ℳ (k + i) := act.act_mem hw.2 hx.1
      rw [LieSuperalgebra.bracket_jacobi w.1 hx.1 hy.1, Action.leibniz_right_coe act w.1 hx.2 hy.1,
        Action.leibniz_right_coe act w.1 hy.2 hx.1, Action.leibniz_right_coe act y.1 hw.2 hx.1,
        LieSuperalgebra.bracket_skew hwx hy.1, Action.map_bracket_left_coe act w.1 hx.2 hy.2,
        Action.map_bracket_left_coe act y.1 hx.2 hw.2,
        Action.map_bracket_left_coe act x.1 hy.2 hw.2]
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
        rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl <;>
        rcases Superalgebra.eq_zero_or_eq_one k with rfl | rfl <;>
        { simp only [Superalgebra.koszulSign_smul_eq_ite, add_zero, zero_add,
            show (1 : ZMod 2) + 1 = 0 by decide, zero_ne_one, and_self,
            and_false, false_and, ↓reduceIte]; abel }
    rw [← Superalgebra.proj_zero_add_proj_one (semidirectGrading act) z]
    simp only [map_add, smul_add]
    rw [hhom (Superalgebra.proj_mem _ 0 z), hhom (Superalgebra.proj_mem _ 1 z)]; abel

/-- Explicit bracket formula on `SemidirectProduct act`. -/
theorem semidirect_bracket_apply (act : Action 𝒫' ℳ) (x y : SemidirectProduct act) :
    LieSuperalgebra.bracket (semidirectGrading act) x y =
      (LieSuperalgebra.bracket ℳ x.1 y.1 + act x.2 y.1 -
        (Superalgebra.koszulSign 0 0 •
            act (Superalgebra.proj 𝒫' 0 y.2) (Superalgebra.proj ℳ 0 x.1) +
          Superalgebra.koszulSign 0 1 •
            act (Superalgebra.proj 𝒫' 1 y.2) (Superalgebra.proj ℳ 0 x.1) +
          Superalgebra.koszulSign 1 0 •
            act (Superalgebra.proj 𝒫' 0 y.2) (Superalgebra.proj ℳ 1 x.1) +
          Superalgebra.koszulSign 1 1 •
            act (Superalgebra.proj 𝒫' 1 y.2) (Superalgebra.proj ℳ 1 x.1)),
       LieSuperalgebra.bracket 𝒫' x.2 y.2) := rfl

/-- Homogeneous bracket formula `[(m, p), (m', p')] = ([m, m'] + ᵖm' - (-1)^{|m||p'|} ᵖ'm, [p, p'])`
on `SemidirectProduct act`. -/
theorem semidirect_bracket_of_mem (act : Action 𝒫' ℳ) {i j : ZMod 2}
    {m m' : M} {p p' : P} (hmp : (m, p) ∈ semidirectGrading act i)
    (hmp' : (m', p') ∈ semidirectGrading act j) :
    LieSuperalgebra.bracket (semidirectGrading act) (m, p) (m', p') =
      (LieSuperalgebra.bracket ℳ m m' + act p m' - Superalgebra.koszulSign i j • act p' m,
       LieSuperalgebra.bracket 𝒫' p p') := semidirectBracket_of_mem_aux act hmp hmp'

end SemidirectAndCrossed

section CrossedModule
variable {R P M : Type*} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]

/-- A crossed module of Lie superalgebras consists of a Lie superalgebra homomorphism
`bdry : Hom ℳ 𝒫'` together with an action `act : Action 𝒫' ℳ` satisfying equivariance
`∂(ᵖm) = [p, ∂m]` and the Peiffer identity `^(∂m) m' = [m, m']`. -/
@[ext] structure CrossedModule (ℳ : ZMod 2 → Submodule R M) (𝒫' : ZMod 2 → Submodule R P)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒫']
    [LieSuperalgebra R ℳ] [LieSuperalgebra R 𝒫'] where
  /-- Boundary Lie superalgebra homomorphism `∂ : M → P`. -/
  bdry : Hom ℳ 𝒫'
  /-- Action of `P` on `M`. -/
  act : Action 𝒫' ℳ
  /-- Equivariance of the boundary map: `∂(ᵖm) = [p, ∂m]`. -/
  bdry_act : ∀ (p : P) (m : M), bdry (act p m) = LieSuperalgebra.bracket 𝒫' p (bdry m)
  /-- Peiffer identity: `^(∂m) m' = [m, m']`. -/
  act_bdry : ∀ (m m' : M), act (bdry m) m' = LieSuperalgebra.bracket ℳ m m'

/-- Identity crossed module `id : M → M` with the adjoint action. -/
def CrossedModule.id (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]
    [LieSuperalgebra R ℳ] : CrossedModule ℳ ℳ :=
  { bdry := Hom.id ℳ, act := adjointAction ℳ, bdry_act := fun _ _ ↦ rfl,
    act_bdry := fun _ _ ↦ rfl }

/-- Inclusion crossed module `I ↪ L` of a graded ideal `I` of `(L, ℒ)`. -/
def CrossedModule.ofIdeal {L : Type*} [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {I : Submodule R L} (hI : IsGradedIdeal ℒ I) :
    let _ := idealDecomposition ℒ hI; let _ := idealLieSuperalgebra ℒ hI
    CrossedModule (Superalgebra.subGrading ℒ I) ℒ :=
  let _ := idealDecomposition ℒ hI; let _ := idealLieSuperalgebra ℒ hI
  let htop : IsGradedIdeal ℒ (⊤ : Submodule R L) := ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩
  let _ := idealDecomposition ℒ htop; let _ := idealLieSuperalgebra ℒ htop
  let eTop : Equiv ℒ (Superalgebra.subGrading ℒ (⊤ : Submodule R L)) :=
    ⟨Submodule.topEquiv.symm, TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
      rw [add_zero]; exact Superalgebra.mem_subGrading_iff.mpr hx, fun _ _ ↦ rfl⟩
  let actIdeal := idealAction ℒ htop hI
  { bdry := ⟨I.subtype, TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
      rw [add_zero]; exact Superalgebra.mem_subGrading_iff.mp hx, fun _ _ ↦ rfl⟩,
    act :=
      { act := LinearMap.compl₂ (actIdeal.act.comp eTop.toHom.toLinearMap) LinearMap.id,
        act_mem := fun {_ _ _ _} hp hm ↦ actIdeal.act_mem (eTop.toHom.map_mem hp) hm,
        map_bracket_left := fun {i j p p'} m hp hp' ↦ by
          simpa using actIdeal.map_bracket_left m (eTop.toHom.map_mem hp) (eTop.toHom.map_mem hp'),
        leibniz_right := fun {i j p m} m' hp hm ↦ by
          simpa using actIdeal.leibniz_right m' (eTop.toHom.map_mem hp) hm },
    bdry_act := fun _ _ ↦ rfl, act_bdry := fun _ _ ↦ rfl }

end CrossedModule

section CompatibleActions
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
variable [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
variable [LieSuperalgebra R ℳ] [LieSuperalgebra R 𝒩]

/-- Mutual actions `actMN : Action ℳ 𝒩` and `actNM : Action 𝒩 ℳ` are compatible if
`^(ⁿm) n' = -(-1)^{|m||n|} [ᵐn, n']` and `^(ᵐn) m' = -(-1)^{|m||n|} [ⁿm, m']` for all homogeneous
`m ∈ ℳ i`, `n ∈ 𝒩 j` and arbitrary `m' : M`, `n' : N`. -/
def AreCompatibleActions (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ) : Prop :=
  (∀ ⦃i j : ZMod 2⦄ ⦃m : M⦄ ⦃n : N⦄ (n' : N), m ∈ ℳ i → n ∈ 𝒩 j →
    actMN (actNM n m) n' =
      -(Superalgebra.koszulSign i j • LieSuperalgebra.bracket 𝒩 (actMN m n) n')) ∧
  (∀ ⦃i j : ZMod 2⦄ ⦃m : M⦄ ⦃n : N⦄ (m' : M), m ∈ ℳ i → n ∈ 𝒩 j →
    actNM (actMN m n) m' =
      -(Superalgebra.koszulSign i j • LieSuperalgebra.bracket ℳ (actNM n m) m'))

theorem areCompatibleActions_def (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ) :
    AreCompatibleActions actMN actNM =
      ((∀ ⦃i j : ZMod 2⦄ ⦃m : M⦄ ⦃n : N⦄ (n' : N), m ∈ ℳ i → n ∈ 𝒩 j →
          actMN (actNM n m) n' =
            -(Superalgebra.koszulSign i j • LieSuperalgebra.bracket 𝒩 (actMN m n) n')) ∧
        (∀ ⦃i j : ZMod 2⦄ ⦃m : M⦄ ⦃n : N⦄ (m' : M), m ∈ ℳ i → n ∈ 𝒩 j →
          actNM (actMN m n) m' =
            -(Superalgebra.koszulSign i j • LieSuperalgebra.bracket ℳ (actNM n m) m'))) := rfl

@[simp, grind =] theorem areCompatibleActions_iff {actMN : Action ℳ 𝒩} {actNM : Action 𝒩 ℳ} :
    AreCompatibleActions actMN actNM ↔
      (∀ (i j : ZMod 2) (m : M) (n n' : N), m ∈ ℳ i → n ∈ 𝒩 j →
        actMN (actNM n m) n' =
          -(Superalgebra.koszulSign i j • LieSuperalgebra.bracket 𝒩 (actMN m n) n')) ∧
      (∀ (i j : ZMod 2) (m : M) (n : N) (m' : M), m ∈ ℳ i → n ∈ 𝒩 j →
        actNM (actMN m n) m' =
          -(Superalgebra.koszulSign i j • LieSuperalgebra.bracket ℳ (actNM n m) m')) :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨fun _ _ _ _ n' hm hn ↦ h1 n' hm hn, fun _ _ _ _ m' hm hn ↦ h2 m' hm hn⟩,
   fun ⟨h1, h2⟩ ↦
     ⟨fun _ _ _ _ n' hm hn ↦ h1 _ _ _ _ n' hm hn, fun _ _ _ _ m' hm hn ↦ h2 _ _ _ _ m' hm hn⟩⟩

/-- Symmetry of `AreCompatibleActions`. -/
theorem AreCompatibleActions.symm {actMN : Action ℳ 𝒩} {actNM : Action 𝒩 ℳ}
    (h : AreCompatibleActions actMN actNM) : AreCompatibleActions actNM actMN :=
  ⟨fun {j i n m} m' hn hm ↦ by rw [Superalgebra.koszulSign_comm j i]; exact h.2 m' hm hn,
   fun {j i n m} n' hn hm ↦ by rw [Superalgebra.koszulSign_comm j i]; exact h.1 n' hm hn⟩

end CompatibleActions

section CompatibleActionExamples
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The adjoint action of any Lie superalgebra `(M, ℳ)` on itself is compatible with itself. -/
theorem areCompatibleActions_adjoint (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]
    [LieSuperalgebra R ℳ] : AreCompatibleActions (adjointAction ℳ) (adjointAction ℳ) :=
  ⟨fun {i j m n} n' hm hn ↦ by
      simp only [adjointAction_apply]
      rw [LieSuperalgebra.bracket_skew hn hm, map_neg, LinearMap.neg_apply,
        Superalgebra.koszulSign_comm j i]
      rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with h | h <;> simp [h],
   fun {i j m n} m' hm hn ↦ by
      simp only [adjointAction_apply]
      rw [LieSuperalgebra.bracket_skew hm hn, map_neg, LinearMap.neg_apply]
      rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with h | h <;> simp [h]⟩

/-- Mutual trivial actions between any two Lie superalgebras are compatible. -/
theorem areCompatibleActions_trivial (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    [LieSuperalgebra R ℳ] [LieSuperalgebra R 𝒩] :
    AreCompatibleActions (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ) :=
  ⟨fun {_ _ _ _} _ _ _ ↦ by simp, fun {_ _ _ _} _ _ _ ↦ by simp⟩

/-- For any two graded ideals `I, J` of `(L, ℒ)`, the bracket-induced mutual actions are
compatible. -/
theorem areCompatibleActions_ideal {L : Type*} [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {I J : Submodule R L} (hI : IsGradedIdeal ℒ I) (hJ : IsGradedIdeal ℒ J) :
    let _ := idealDecomposition ℒ hI; let _ := idealDecomposition ℒ hJ
    let _ := idealLieSuperalgebra ℒ hI; let _ := idealLieSuperalgebra ℒ hJ
    AreCompatibleActions (idealAction ℒ hI hJ) (idealAction ℒ hJ hI) := by
  let _ := idealDecomposition ℒ hI; let _ := idealDecomposition ℒ hJ
  let _ := idealLieSuperalgebra ℒ hI; let _ := idealLieSuperalgebra ℒ hJ
  have hm_mem : ∀ {i : ZMod 2} {m : ↥I}, m ∈ Superalgebra.subGrading ℒ I i → (m : L) ∈ ℒ i :=
    fun hm ↦ Superalgebra.mem_subGrading_iff.mp hm
  have hn_mem : ∀ {j : ZMod 2} {n : ↥J}, n ∈ Superalgebra.subGrading ℒ J j → (n : L) ∈ ℒ j :=
    fun hn ↦ Superalgebra.mem_subGrading_iff.mp hn
  refine ⟨fun {i j m n} n' hm hn ↦ Subtype.ext ?_, fun {i j m n} m' hm hn ↦ Subtype.ext ?_⟩
  · change ((idealAction ℒ hI hJ (idealAction ℒ hJ hI n m) n' : ↥J) : L) =
      -((Superalgebra.koszulSign i j •
        (idealLieSuperalgebra ℒ hJ).bracket (idealAction ℒ hI hJ m n) n' : ↥J) : L)
    rw [coe_idealAction_apply, coe_idealAction_apply, coe_units_smul_sub,
      coe_idealLieSuperalgebra_bracket, coe_idealAction_apply,
      LieSuperalgebra.bracket_skew (hn_mem hn) (hm_mem hm), map_neg, LinearMap.neg_apply,
      Superalgebra.koszulSign_comm j i]
    rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with h | h <;> simp [h]
  · change ((idealAction ℒ hJ hI (idealAction ℒ hI hJ m n) m' : ↥I) : L) =
      -((Superalgebra.koszulSign i j •
        (idealLieSuperalgebra ℒ hI).bracket (idealAction ℒ hJ hI n m) m' : ↥I) : L)
    rw [coe_idealAction_apply, coe_idealAction_apply, coe_units_smul_sub,
      coe_idealLieSuperalgebra_bracket, coe_idealAction_apply,
      LieSuperalgebra.bracket_skew (hm_mem hm) (hn_mem hn), map_neg, LinearMap.neg_apply]
    rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with h | h <;> simp [h]

end CompatibleActionExamples

/-! ### 2. Lie Superpairings and the Universal Non-Abelian Tensor Product `M ⊗ N` -/

section LieSuperpairing
variable {R M N T : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup T] [Module R T]
variable {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
variable [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
variable [LieSuperalgebra R ℳ] [LieSuperalgebra R 𝒩]

/-- An `R`-bilinear map `f : M →ₗ[R] N →ₗ[R] T` into a Lie superalgebra `(T, 𝒯)` is a Lie
superpairing for mutual actions `actMN : Action ℳ 𝒩` and `actNM : Action 𝒩 ℳ` if it is even of
degree `0` and satisfies the three defining non-abelian tensor pairing identities. -/
def IsLieSuperpairing (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ)
    (𝒯 : ZMod 2 → Submodule R T) [DirectSum.Decomposition 𝒯] [LieSuperalgebra R 𝒯]
    (f : M →ₗ[R] N →ₗ[R] T) : Prop :=
  (∀ ⦃i j : ZMod 2⦄ ⦃m : M⦄ ⦃n : N⦄, m ∈ ℳ i → n ∈ 𝒩 j → f m n ∈ 𝒯 (i + j)) ∧
  (∀ ⦃i i' : ZMod 2⦄ ⦃m m' : M⦄ (n : N), m ∈ ℳ i → m' ∈ ℳ i' →
    f (LieSuperalgebra.bracket ℳ m m') n =
      f m (actMN m' n) - Superalgebra.koszulSign i i' • f m' (actMN m n)) ∧
  (∀ ⦃i j j' : ZMod 2⦄ ⦃m : M⦄ ⦃n n' : N⦄, m ∈ ℳ i → n ∈ 𝒩 j → n' ∈ 𝒩 j' →
    f m (LieSuperalgebra.bracket 𝒩 n n') =
      Superalgebra.koszulSign j' (i + j) • f (actNM n' m) n -
        Superalgebra.koszulSign i j • f (actNM n m) n') ∧
  (∀ ⦃i j : ZMod 2⦄ ⦃m : M⦄ ⦃n : N⦄ (m' : M) (n' : N), m ∈ ℳ i → n ∈ 𝒩 j →
    f (actNM n m) (actMN m' n') =
      -(Superalgebra.koszulSign i j • LieSuperalgebra.bracket 𝒯 (f m n) (f m' n')))

theorem isLieSuperpairing_def (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ)
    (𝒯 : ZMod 2 → Submodule R T) [DirectSum.Decomposition 𝒯] [LieSuperalgebra R 𝒯]
    (f : M →ₗ[R] N →ₗ[R] T) :
    IsLieSuperpairing actMN actNM 𝒯 f =
      ((∀ ⦃i j : ZMod 2⦄ ⦃m : M⦄ ⦃n : N⦄, m ∈ ℳ i → n ∈ 𝒩 j → f m n ∈ 𝒯 (i + j)) ∧
        (∀ ⦃i i' : ZMod 2⦄ ⦃m m' : M⦄ (n : N), m ∈ ℳ i → m' ∈ ℳ i' →
          f (LieSuperalgebra.bracket ℳ m m') n =
            f m (actMN m' n) - Superalgebra.koszulSign i i' • f m' (actMN m n)) ∧
        (∀ ⦃i j j' : ZMod 2⦄ ⦃m : M⦄ ⦃n n' : N⦄, m ∈ ℳ i → n ∈ 𝒩 j → n' ∈ 𝒩 j' →
          f m (LieSuperalgebra.bracket 𝒩 n n') =
            Superalgebra.koszulSign j' (i + j) • f (actNM n' m) n -
              Superalgebra.koszulSign i j • f (actNM n m) n') ∧
        (∀ ⦃i j : ZMod 2⦄ ⦃m : M⦄ ⦃n : N⦄ (m' : M) (n' : N), m ∈ ℳ i → n ∈ 𝒩 j →
          f (actNM n m) (actMN m' n') =
            -(Superalgebra.koszulSign i j • LieSuperalgebra.bracket 𝒯 (f m n) (f m' n')))) := rfl

@[simp, grind =] theorem isLieSuperpairing_iff {actMN : Action ℳ 𝒩} {actNM : Action 𝒩 ℳ}
    {𝒯 : ZMod 2 → Submodule R T} [DirectSum.Decomposition 𝒯] [LieSuperalgebra R 𝒯]
    {f : M →ₗ[R] N →ₗ[R] T} :
    IsLieSuperpairing actMN actNM 𝒯 f ↔
      (∀ (i j : ZMod 2) (m : M) (n : N), m ∈ ℳ i → n ∈ 𝒩 j → f m n ∈ 𝒯 (i + j)) ∧
      (∀ (i i' : ZMod 2) (m m' : M) (n : N), m ∈ ℳ i → m' ∈ ℳ i' →
        f (LieSuperalgebra.bracket ℳ m m') n =
          f m (actMN m' n) - Superalgebra.koszulSign i i' • f m' (actMN m n)) ∧
      (∀ (i j j' : ZMod 2) (m : M) (n n' : N), m ∈ ℳ i → n ∈ 𝒩 j → n' ∈ 𝒩 j' →
        f m (LieSuperalgebra.bracket 𝒩 n n') =
          Superalgebra.koszulSign j' (i + j) • f (actNM n' m) n -
            Superalgebra.koszulSign i j • f (actNM n m) n') ∧
      (∀ (i j : ZMod 2) (m : M) (n : N) (m' : M) (n' : N), m ∈ ℳ i → n ∈ 𝒩 j →
        f (actNM n m) (actMN m' n') =
          -(Superalgebra.koszulSign i j • LieSuperalgebra.bracket 𝒯 (f m n) (f m' n'))) :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦
    ⟨fun _ _ _ _ hm hn ↦ h1 hm hn, fun _ _ _ _ n hm hm' ↦ h2 n hm hm',
     fun _ _ _ _ _ _ hm hn hn' ↦ h3 hm hn hn', fun _ _ _ _ m' n' hm hn ↦ h4 m' n' hm hn⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦
    ⟨fun _ _ _ _ hm hn ↦ h1 _ _ _ _ hm hn, fun _ _ _ _ n hm hm' ↦ h2 _ _ _ _ n hm hm',
     fun _ _ _ _ _ _ hm hn hn' ↦ h3 _ _ _ _ _ _ hm hn hn',
     fun _ _ _ _ m' n' hm hn ↦ h4 _ _ _ _ m' n' hm hn⟩⟩

end LieSuperpairing

section NonabelianTensorConstruction
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Formal non-associative bracket trees on homogeneous pairs `(m, n) ∈ ℳ i × 𝒩 j`. -/
inductive TensorTree (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N) : Type _ where
  /-- Leaf generator `m ⊗ n` with `m ∈ ℳ i` and `n ∈ 𝒩 j`. -/
  | leaf (i j : ZMod 2) (m : ↥(ℳ i)) (n : ↥(𝒩 j)) : TensorTree ℳ 𝒩
  /-- Formal bracket node `[x, y]`. -/
  | node (x y : TensorTree ℳ 𝒩) : TensorTree ℳ 𝒩

/-- Parity in `ZMod 2` of a formal bracket tree. -/
def TensorTree.parity {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N} :
    TensorTree ℳ 𝒩 → ZMod 2
  | .leaf i j _ _ => i + j
  | .node x y => x.parity + y.parity
@[simp] theorem TensorTree.parity_leaf {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
    (i j : ZMod 2) (m : ↥(ℳ i)) (n : ↥(𝒩 j)) : (TensorTree.leaf i j m n).parity = i + j := rfl
@[simp] theorem TensorTree.parity_node {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
    (x y : TensorTree ℳ 𝒩) : (TensorTree.node x y).parity = x.parity + y.parity := rfl

/-- Formal `R`-bilinear bracket on `TensorTree ℳ 𝒩 →₀ R`. -/
noncomputable def freeTreeBracket (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N) :
    (TensorTree ℳ 𝒩 →₀ R) →ₗ[R] (TensorTree ℳ 𝒩 →₀ R) →ₗ[R] (TensorTree ℳ 𝒩 →₀ R) :=
  Finsupp.lsum R fun t₁ ↦
    LinearMap.toSpanSingleton R _ (Finsupp.lsum R fun t₂ ↦ Finsupp.lsingle (TensorTree.node t₁ t₂))

@[simp] theorem freeTreeBracket_single {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
    (t₁ t₂ : TensorTree ℳ 𝒩) (r₁ r₂ : R) :
    freeTreeBracket ℳ 𝒩 (Finsupp.single t₁ r₁) (Finsupp.single t₂ r₂) =
      Finsupp.single (.node t₁ t₂) (r₁ * r₂) := by simp [freeTreeBracket, mul_comm r₁ r₂]

/-- Homogeneous parity-`d` projector on `TensorTree ℳ 𝒩 →₀ R`. -/
noncomputable def freeTreeProj (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
    (d : ZMod 2) : (TensorTree ℳ 𝒩 →₀ R) →ₗ[R] (TensorTree ℳ 𝒩 →₀ R) :=
  Finsupp.lsum R fun t ↦ if t.parity = d then Finsupp.lsingle t else 0

@[simp] theorem freeTreeProj_single {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
    (d : ZMod 2) (t : TensorTree ℳ 𝒩) (r : R) :
    freeTreeProj ℳ 𝒩 d (Finsupp.single t r) = if t.parity = d then Finsupp.single t r else 0 := by
  simp only [freeTreeProj, Finsupp.lsum_single]; split_ifs <;> simp

private lemma freeTreeProj_add_eq_id (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N) :
    freeTreeProj ℳ 𝒩 0 + freeTreeProj ℳ 𝒩 1 = LinearMap.id :=
  Finsupp.lhom_ext' fun t ↦ LinearMap.ext_ring <| by
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply,
      LinearMap.id_apply, freeTreeProj_single]
    rcases Superalgebra.eq_zero_or_eq_one t.parity with h | h <;> simp [h]

private lemma freeTreeProj_comp_same (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
    (d : ZMod 2) : (freeTreeProj ℳ 𝒩 d).comp (freeTreeProj ℳ 𝒩 d) = freeTreeProj ℳ 𝒩 d :=
  Finsupp.lhom_ext' fun t ↦ LinearMap.ext_ring <| by
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, freeTreeProj_single]
    split_ifs with h <;> simp [h]

private lemma freeTreeProj_comp_ne (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
    {d₁ d₂ : ZMod 2} (hne : d₁ ≠ d₂) :
    (freeTreeProj ℳ 𝒩 d₁).comp (freeTreeProj ℳ 𝒩 d₂) = 0 :=
  Finsupp.lhom_ext' fun t ↦ LinearMap.ext_ring <| by
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
      freeTreeProj_single]
    split_ifs with h₂
    · rw [freeTreeProj_single]; split_ifs with h₁; exacts [absurd (h₁.symm.trans h₂) hne, rfl]
    · simp

/-- Canonical `ZMod 2`-grading on `TensorTree ℳ 𝒩 →₀ R`. -/
noncomputable def freeTreeGrading (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
    (d : ZMod 2) : Submodule R (TensorTree ℳ 𝒩 →₀ R) := LinearMap.range (freeTreeProj ℳ 𝒩 d)

/-- Internal `DirectSum.Decomposition` on `freeTreeGrading ℳ 𝒩`. -/
noncomputable instance instDecompositionFreeTreeGrading (ℳ : ZMod 2 → Submodule R M)
    (𝒩 : ZMod 2 → Submodule R N) : DirectSum.Decomposition (freeTreeGrading ℳ 𝒩) :=
  let p (d : ZMod 2) : (TensorTree ℳ 𝒩 →₀ R) →ₗ[R] ↥(freeTreeGrading ℳ 𝒩 d) :=
    (freeTreeProj ℳ 𝒩 d).codRestrict (freeTreeGrading ℳ 𝒩 d) fun x ↦ ⟨x, rfl⟩
  DirectSum.Decomposition.ofLinearMap (freeTreeGrading ℳ 𝒩)
    ((DirectSum.lof R (ZMod 2) (fun d ↦ ↥(freeTreeGrading ℳ 𝒩 d)) 0).comp (p 0) +
      (DirectSum.lof R (ZMod 2) (fun d ↦ ↥(freeTreeGrading ℳ 𝒩 d)) 1).comp (p 1))
    (LinearMap.ext fun x ↦ by
      simp only [p, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      exact DFunLike.congr_fun (freeTreeProj_add_eq_id ℳ 𝒩) x)
    (DirectSum.linearMap_ext R fun d ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      obtain ⟨w, hw⟩ := y.2
      have hsame : p d (y : TensorTree ℳ 𝒩 →₀ R) = y := Subtype.ext <| by
        change freeTreeProj ℳ 𝒩 d y = y; rw [← hw]
        exact DFunLike.congr_fun (freeTreeProj_comp_same ℳ 𝒩 d) w
      rcases Superalgebra.eq_zero_or_eq_one d with rfl | rfl
      · have hne : p 1 (y : TensorTree ℳ 𝒩 →₀ R) = 0 := Subtype.ext <| by
          change freeTreeProj ℳ 𝒩 1 y = 0; rw [← hw]
          exact DFunLike.congr_fun (freeTreeProj_comp_ne ℳ 𝒩 (by decide : (1 : ZMod 2) ≠ 0)) w
        rw [hsame, hne, map_zero, add_zero]
      · have hne : p 0 (y : TensorTree ℳ 𝒩 →₀ R) = 0 := Subtype.ext <| by
          change freeTreeProj ℳ 𝒩 0 y = 0; rw [← hw]
          exact DFunLike.congr_fun (freeTreeProj_comp_ne ℳ 𝒩 (by decide : (0 : ZMod 2) ≠ 1)) w
        rw [hne, hsame, map_zero, zero_add])

private lemma single_mem_freeTreeGrading {ℳ : ZMod 2 → Submodule R M}
    {𝒩 : ZMod 2 → Submodule R N} (t : TensorTree ℳ 𝒩) (r : R) {d : ZMod 2} (hd : t.parity = d) :
    Finsupp.single t r ∈ freeTreeGrading ℳ 𝒩 d := ⟨Finsupp.single t r, by simp [hd]⟩

private lemma proj_freeTreeGrading_eq (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
    (d : ZMod 2) : Superalgebra.proj (freeTreeGrading ℳ 𝒩) d = freeTreeProj ℳ 𝒩 d := by
  refine Finsupp.lhom_ext' fun t ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, freeTreeProj_single]
  split_ifs with hd
  · exact Superalgebra.proj_of_mem_same _ (single_mem_freeTreeGrading t 1 hd)
  · exact Superalgebra.proj_of_mem_ne _ (single_mem_freeTreeGrading t 1 rfl) hd

private lemma mem_freeTreeGrading_iff_proj {ℳ : ZMod 2 → Submodule R M}
    {𝒩 : ZMod 2 → Submodule R N} {d : ZMod 2} {x : TensorTree ℳ 𝒩 →₀ R} :
    x ∈ freeTreeGrading ℳ 𝒩 d ↔ freeTreeProj ℳ 𝒩 d x = x := by
  rw [Superalgebra.mem_iff_proj_eq_self, proj_freeTreeGrading_eq]

private lemma freeTree_induction_of_mem {ℳ : ZMod 2 → Submodule R M}
    {𝒩 : ZMod 2 → Submodule R N} {d : ZMod 2} {P : (TensorTree ℳ 𝒩 →₀ R) → Prop}
    (h0 : P 0) (hadd : ∀ u v, P u → P v → P (u + v))
    (hsingle : ∀ (t : TensorTree ℳ 𝒩) (r : R), t.parity = d → P (Finsupp.single t r))
    {x : TensorTree ℳ 𝒩 →₀ R} (hx : x ∈ freeTreeGrading ℳ 𝒩 d) : P x := by
  have hproj : ∀ z : TensorTree ℳ 𝒩 →₀ R, P (freeTreeProj ℳ 𝒩 d z) := fun z ↦ by
    induction z using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact h0
    | add u v hu hv => rw [map_add]; exact hadd _ _ hu hv
    | single t r => rw [freeTreeProj_single]; split_ifs with ht; exacts [hsingle t r ht, h0]
  simpa only [mem_freeTreeGrading_iff_proj.mp hx] using hproj x

private lemma freeTreeBracket_mem_grading {ℳ : ZMod 2 → Submodule R M}
    {𝒩 : ZMod 2 → Submodule R N} {d₁ d₂ : ZMod 2} {x y : TensorTree ℳ 𝒩 →₀ R}
    (hx : x ∈ freeTreeGrading ℳ 𝒩 d₁) (hy : y ∈ freeTreeGrading ℳ 𝒩 d₂) :
    freeTreeBracket ℳ 𝒩 x y ∈ freeTreeGrading ℳ 𝒩 (d₁ + d₂) := by
  refine freeTree_induction_of_mem
    (P := fun u ↦ freeTreeBracket ℳ 𝒩 u y ∈ freeTreeGrading ℳ 𝒩 (d₁ + d₂))
    (by rw [map_zero, LinearMap.zero_apply]; exact zero_mem _)
    (fun u₁ u₂ hu₁ hu₂ ↦ by rw [map_add, LinearMap.add_apply]; exact add_mem hu₁ hu₂)
    (fun t₁ r₁ ht₁ ↦ ?_) hx
  refine freeTree_induction_of_mem
    (P := fun v ↦ freeTreeBracket ℳ 𝒩 (Finsupp.single t₁ r₁) v ∈ freeTreeGrading ℳ 𝒩 (d₁ + d₂))
    (by rw [map_zero]; exact zero_mem _)
    (fun v₁ v₂ hv₁ hv₂ ↦ by rw [map_add]; exact add_mem hv₁ hv₂)
    (fun t₂ r₂ ht₂ ↦ ?_) hy
  rw [freeTreeBracket_single]; exact single_mem_freeTreeGrading _ _ (by simp [ht₁, ht₂])

/-- Recursive evaluation of a `TensorTree` under an `R`-bilinear map into `(T, 𝒯)`. -/
def evalTensorTree {T : Type*} [AddCommGroup T] [Module R T]
    {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
    (𝒯 : ZMod 2 → Submodule R T) [DirectSum.Decomposition 𝒯] [LieSuperalgebra R 𝒯]
    (f : M →ₗ[R] N →ₗ[R] T) : TensorTree ℳ 𝒩 → T
  | .leaf _ _ m n => f m.1 n.1
  | .node t₁ t₂ => LieSuperalgebra.bracket 𝒯 (evalTensorTree 𝒯 f t₁) (evalTensorTree 𝒯 f t₂)
@[simp] theorem evalTensorTree_leaf {T : Type*} [AddCommGroup T] [Module R T]
    {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
    (𝒯 : ZMod 2 → Submodule R T) [DirectSum.Decomposition 𝒯] [LieSuperalgebra R 𝒯]
    (f : M →ₗ[R] N →ₗ[R] T) (i j : ZMod 2) (m : ↥(ℳ i)) (n : ↥(𝒩 j)) :
    evalTensorTree 𝒯 f (.leaf i j m n) = f m.1 n.1 := rfl
@[simp] theorem evalTensorTree_node {T : Type*} [AddCommGroup T] [Module R T]
    {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
    (𝒯 : ZMod 2 → Submodule R T) [DirectSum.Decomposition 𝒯] [LieSuperalgebra R 𝒯]
    (f : M →ₗ[R] N →ₗ[R] T) (t₁ t₂ : TensorTree ℳ 𝒩) :
    evalTensorTree 𝒯 f (.node t₁ t₂) =
      LieSuperalgebra.bracket 𝒯 (evalTensorTree 𝒯 f t₁) (evalTensorTree 𝒯 f t₂) := rfl

variable {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
variable [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
variable [LieSuperalgebra R ℳ] [LieSuperalgebra R 𝒩]

/-- Inductively bracket-closed homogeneous relation generators for `NonabelianTensor`. -/
inductive TensorTreeRelGen (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ) :
    (TensorTree ℳ 𝒩 →₀ R) → Prop where
  | leaf_add_left (i j : ZMod 2) (m m' : ↥(ℳ i)) (n : ↥(𝒩 j)) :
      TensorTreeRelGen actMN actNM
        (Finsupp.single (.leaf i j (m + m') n) 1 -
          Finsupp.single (.leaf i j m n) 1 - Finsupp.single (.leaf i j m' n) 1)
  | leaf_smul_left (i j : ZMod 2) (r : R) (m : ↥(ℳ i)) (n : ↥(𝒩 j)) :
      TensorTreeRelGen actMN actNM
        (Finsupp.single (.leaf i j (r • m) n) 1 - r • Finsupp.single (.leaf i j m n) 1)
  | leaf_add_right (i j : ZMod 2) (m : ↥(ℳ i)) (n n' : ↥(𝒩 j)) :
      TensorTreeRelGen actMN actNM
        (Finsupp.single (.leaf i j m (n + n')) 1 -
          Finsupp.single (.leaf i j m n) 1 - Finsupp.single (.leaf i j m n') 1)
  | leaf_smul_right (i j : ZMod 2) (r : R) (m : ↥(ℳ i)) (n : ↥(𝒩 j)) :
      TensorTreeRelGen actMN actNM
        (Finsupp.single (.leaf i j m (r • n)) 1 - r • Finsupp.single (.leaf i j m n) 1)
  | rel_bracket_left (i i' j : ZMod 2) (m : ↥(ℳ i)) (m' : ↥(ℳ i')) (n : ↥(𝒩 j)) :
      TensorTreeRelGen actMN actNM
        (Finsupp.single (.leaf (i + i') j
            ⟨LieSuperalgebra.bracket ℳ m.1 m'.1,
              LieSuperalgebra.bracket_mem_grading m.2 m'.2⟩ n) 1 -
          Finsupp.single (.leaf i (i' + j) m ⟨actMN m'.1 n.1, actMN.act_mem_coe m'.2 n.2⟩) 1 +
          Superalgebra.koszulSign i i' •
            Finsupp.single (.leaf i' (i + j) m' ⟨actMN m.1 n.1, actMN.act_mem_coe m.2 n.2⟩) 1)
  | rel_bracket_right (i j j' : ZMod 2) (m : ↥(ℳ i)) (n : ↥(𝒩 j)) (n' : ↥(𝒩 j')) :
      TensorTreeRelGen actMN actNM
        (Finsupp.single (.leaf i (j + j') m
            ⟨LieSuperalgebra.bracket 𝒩 n.1 n'.1, LieSuperalgebra.bracket_mem_grading n.2 n'.2⟩) 1 -
          Superalgebra.koszulSign j' (i + j) •
            Finsupp.single (.leaf (j' + i) j ⟨actNM n'.1 m.1, actNM.act_mem_coe n'.2 m.2⟩ n) 1 +
          Superalgebra.koszulSign i j •
            Finsupp.single (.leaf (j + i) j' ⟨actNM n.1 m.1, actNM.act_mem_coe n.2 m.2⟩ n') 1)
  | rel_comm (i j i' j' : ZMod 2) (m : ↥(ℳ i)) (n : ↥(𝒩 j)) (m' : ↥(ℳ i')) (n' : ↥(𝒩 j')) :
      TensorTreeRelGen actMN actNM
        (Finsupp.single (.node (.leaf i j m n) (.leaf i' j' m' n')) 1 +
          Superalgebra.koszulSign i j •
            Finsupp.single (.leaf (j + i) (i' + j')
              ⟨actNM n.1 m.1, actNM.act_mem_coe n.2 m.2⟩
              ⟨actMN m'.1 n'.1, actMN.act_mem_coe m'.2 n'.2⟩) 1)
  | rel_skew (t₁ t₂ : TensorTree ℳ 𝒩) :
      TensorTreeRelGen actMN actNM
        (Finsupp.single (.node t₁ t₂) 1 +
          Superalgebra.koszulSign t₁.parity t₂.parity • Finsupp.single (.node t₂ t₁) 1)
  | rel_jacobi (t₁ t₂ t₃ : TensorTree ℳ 𝒩) :
      TensorTreeRelGen actMN actNM
        (Finsupp.single (.node t₁ (.node t₂ t₃)) 1 -
          Finsupp.single (.node (.node t₁ t₂) t₃) 1 -
          Superalgebra.koszulSign t₁.parity t₂.parity •
            Finsupp.single (.node t₂ (.node t₁ t₃)) 1)
  | node_left {g : TensorTree ℳ 𝒩 →₀ R} (t : TensorTree ℳ 𝒩) :
      TensorTreeRelGen actMN actNM g →
        TensorTreeRelGen actMN actNM (freeTreeBracket ℳ 𝒩 g (Finsupp.single t 1))
  | node_right (t : TensorTree ℳ 𝒩) {g : TensorTree ℳ 𝒩 →₀ R} :
      TensorTreeRelGen actMN actNM g →
        TensorTreeRelGen actMN actNM (freeTreeBracket ℳ 𝒩 (Finsupp.single t 1) g)

private lemma tensorTreeRelGen_homogeneous {actMN : Action ℳ 𝒩} {actNM : Action 𝒩 ℳ}
    {g : TensorTree ℳ 𝒩 →₀ R} (hg : TensorTreeRelGen actMN actNM g) :
    ∃ d : ZMod 2, g ∈ freeTreeGrading ℳ 𝒩 d := by
  induction hg with
  | leaf_add_left i j _ _ _ => exact ⟨i + j, sub_mem (sub_mem (single_mem_freeTreeGrading _ 1 rfl)
      (single_mem_freeTreeGrading _ 1 rfl)) (single_mem_freeTreeGrading _ 1 rfl)⟩
  | leaf_smul_left i j r _ _ => exact ⟨i + j, sub_mem (single_mem_freeTreeGrading _ 1 rfl)
      (Submodule.smul_mem _ r (single_mem_freeTreeGrading _ 1 rfl))⟩
  | leaf_add_right i j _ _ _ => exact ⟨i + j, sub_mem (sub_mem (single_mem_freeTreeGrading _ 1 rfl)
      (single_mem_freeTreeGrading _ 1 rfl)) (single_mem_freeTreeGrading _ 1 rfl)⟩
  | leaf_smul_right i j r _ _ => exact ⟨i + j, sub_mem (single_mem_freeTreeGrading _ 1 rfl)
      (Submodule.smul_mem _ r (single_mem_freeTreeGrading _ 1 rfl))⟩
  | rel_bracket_left i i' j _ _ _ => exact ⟨i + i' + j, add_mem (sub_mem
      (single_mem_freeTreeGrading _ 1 rfl) (single_mem_freeTreeGrading _ 1 (by simp; abel)))
      (units_smul_mem_local _ _ (single_mem_freeTreeGrading _ 1 (by simp; abel)))⟩
  | rel_bracket_right i j j' _ _ _ => exact ⟨i + (j + j'), add_mem (sub_mem
      (single_mem_freeTreeGrading _ 1 rfl)
      (units_smul_mem_local _ _ (single_mem_freeTreeGrading _ 1 (by simp; abel))))
      (units_smul_mem_local _ _ (single_mem_freeTreeGrading _ 1 (by simp; abel)))⟩
  | rel_comm i j i' j' _ _ _ _ => exact ⟨(i + j) + (i' + j'), add_mem
      (single_mem_freeTreeGrading _ 1 rfl)
      (units_smul_mem_local _ _ (single_mem_freeTreeGrading _ 1 (by simp; abel)))⟩
  | rel_skew t₁ t₂ => exact ⟨t₁.parity + t₂.parity, add_mem (single_mem_freeTreeGrading _ 1 rfl)
      (units_smul_mem_local _ _ (single_mem_freeTreeGrading _ 1 (by simp; abel)))⟩
  | rel_jacobi t₁ t₂ t₃ => exact ⟨t₁.parity + (t₂.parity + t₃.parity),
      sub_mem (sub_mem (single_mem_freeTreeGrading _ 1 rfl)
        (single_mem_freeTreeGrading _ 1 (by simp; abel)))
        (units_smul_mem_local _ _ (single_mem_freeTreeGrading _ 1 (by simp; abel)))⟩
  | node_left t _ ih =>
    rcases ih with ⟨d, hd⟩
    exact ⟨d + t.parity, freeTreeBracket_mem_grading hd (single_mem_freeTreeGrading t 1 rfl)⟩
  | node_right t _ ih =>
    rcases ih with ⟨d, hd⟩
    exact ⟨t.parity + d, freeTreeBracket_mem_grading (single_mem_freeTreeGrading t 1 rfl) hd⟩

/-- Graded ideal submodule in `TensorTree ℳ 𝒩 →₀ R` cutting out `NonabelianTensor actMN actNM`. -/
noncomputable def nonabelianTensorRelSubmodule (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ) :
    Submodule R (TensorTree ℳ 𝒩 →₀ R) := Submodule.span R {g | TensorTreeRelGen actMN actNM g}

/-- `nonabelianTensorRelSubmodule actMN actNM` is a graded submodule of `freeTreeGrading ℳ 𝒩`. -/
theorem isGradedSubmodule_nonabelianTensorRelSubmodule (actMN : Action ℳ 𝒩)
    (actNM : Action 𝒩 ℳ) :
    Superalgebra.IsGradedSubmodule (freeTreeGrading ℳ 𝒩)
      (nonabelianTensorRelSubmodule actMN actNM) := by
  intro k
  change nonabelianTensorRelSubmodule actMN actNM ≤
    (nonabelianTensorRelSubmodule actMN actNM).comap (Superalgebra.proj (freeTreeGrading ℳ 𝒩) k)
  rw [nonabelianTensorRelSubmodule, Submodule.span_le]
  intro g hg; rcases tensorTreeRelGen_homogeneous hg with ⟨d, hd⟩
  change Superalgebra.proj (freeTreeGrading ℳ 𝒩) k g ∈ nonabelianTensorRelSubmodule actMN actNM
  by_cases hdk : d = k
  · subst hdk; rw [Superalgebra.proj_of_mem_same _ hd]; exact Submodule.subset_span hg
  · rw [Superalgebra.proj_of_mem_ne _ hd hdk]; exact zero_mem _

private lemma freeTreeBracket_mem_rel_left (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ)
    {x : TensorTree ℳ 𝒩 →₀ R} (hx : x ∈ nonabelianTensorRelSubmodule actMN actNM)
    (y : TensorTree ℳ 𝒩 →₀ R) :
    freeTreeBracket ℳ 𝒩 x y ∈ nonabelianTensorRelSubmodule actMN actNM := by
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | single t r =>
    rw [show Finsupp.single t r = r • Finsupp.single t (1 : R) by simp, map_smul]
    exact Submodule.smul_mem _ r ((Submodule.span_le.mpr fun _ hg ↦
      Submodule.subset_span (TensorTreeRelGen.node_left t hg) :
      nonabelianTensorRelSubmodule actMN actNM ≤
        (nonabelianTensorRelSubmodule actMN actNM).comap
          ((freeTreeBracket ℳ 𝒩).flip (Finsupp.single t 1))) hx)

private lemma freeTreeBracket_mem_rel_right (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ)
    (x : TensorTree ℳ 𝒩 →₀ R) {y : TensorTree ℳ 𝒩 →₀ R}
    (hy : y ∈ nonabelianTensorRelSubmodule actMN actNM) :
    freeTreeBracket ℳ 𝒩 x y ∈ nonabelianTensorRelSubmodule actMN actNM := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add _ _ hu hv => rw [map_add, LinearMap.add_apply]; exact add_mem hu hv
  | single t r =>
    rw [show Finsupp.single t r = r • Finsupp.single t (1 : R) by simp, map_smul,
      LinearMap.smul_apply]
    exact Submodule.smul_mem _ r ((Submodule.span_le.mpr fun _ hg ↦
      Submodule.subset_span (TensorTreeRelGen.node_right t hg) :
      nonabelianTensorRelSubmodule actMN actNM ≤
        (nonabelianTensorRelSubmodule actMN actNM).comap
          (freeTreeBracket ℳ 𝒩 (Finsupp.single t 1))) hy)

/-- Universal non-abelian tensor product `M ⊗ N` of Lie superalgebras `(M, ℳ)` and `(N, 𝒩)`
equipped with mutual actions `actMN : Action ℳ 𝒩` and `actNM : Action 𝒩 ℳ`. -/
abbrev NonabelianTensor (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ) : Type _ :=
  (TensorTree ℳ 𝒩 →₀ R) ⧸ nonabelianTensorRelSubmodule actMN actNM

/-- Canonical `ZMod 2`-grading on `NonabelianTensor actMN actNM`. -/
noncomputable def nonabelianTensorGrading (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ) :
    ZMod 2 → Submodule R (NonabelianTensor actMN actNM) :=
  quotGrading (freeTreeGrading ℳ 𝒩) (nonabelianTensorRelSubmodule actMN actNM)

/-- Internal `DirectSum.Decomposition` on `nonabelianTensorGrading actMN actNM`. -/
noncomputable instance instDecompositionNonabelianTensorGrading (actMN : Action ℳ 𝒩)
    (actNM : Action 𝒩 ℳ) : DirectSum.Decomposition (nonabelianTensorGrading actMN actNM) :=
  decompositionQuotGrading (freeTreeGrading ℳ 𝒩)
    (isGradedSubmodule_nonabelianTensorRelSubmodule actMN actNM)

/-- Induced `R`-bilinear superbracket on `NonabelianTensor actMN actNM`. -/
noncomputable def nonabelianTensorBracket (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ) :
    NonabelianTensor actMN actNM →ₗ[R]
      NonabelianTensor actMN actNM →ₗ[R] NonabelianTensor actMN actNM :=
  let I := nonabelianTensorRelSubmodule actMN actNM
  let brRight (x : TensorTree ℳ 𝒩 →₀ R) :
      NonabelianTensor actMN actNM →ₗ[R] NonabelianTensor actMN actNM :=
    I.liftQ (I.mkQ.comp (freeTreeBracket ℳ 𝒩 x)) fun y hy ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact freeTreeBracket_mem_rel_right actMN actNM x hy
  I.liftQ
    { toFun := brRight
      map_add' := fun x₁ x₂ ↦ LinearMap.ext <| Quotient.ind fun y ↦ by
        change I.mkQ (freeTreeBracket ℳ 𝒩 (x₁ + x₂) y) =
          I.mkQ (freeTreeBracket ℳ 𝒩 x₁ y) + I.mkQ (freeTreeBracket ℳ 𝒩 x₂ y)
        rw [map_add, LinearMap.add_apply, map_add]
      map_smul' := fun r x ↦ LinearMap.ext <| Quotient.ind fun y ↦ by
        change I.mkQ (freeTreeBracket ℳ 𝒩 (r • x) y) = r • I.mkQ (freeTreeBracket ℳ 𝒩 x y)
        rw [map_smul, LinearMap.smul_apply, map_smul] }
    fun x hx ↦ LinearMap.mem_ker.mpr <| LinearMap.ext <| Quotient.ind fun y ↦ by
      change I.mkQ (freeTreeBracket ℳ 𝒩 x y) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact freeTreeBracket_mem_rel_left actMN actNM hx y

theorem nonabelianTensorBracket_mkQ (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ)
    (x y : TensorTree ℳ 𝒩 →₀ R) :
    nonabelianTensorBracket actMN actNM
        ((nonabelianTensorRelSubmodule actMN actNM).mkQ x)
        ((nonabelianTensorRelSubmodule actMN actNM).mkQ y) =
      (nonabelianTensorRelSubmodule actMN actNM).mkQ (freeTreeBracket ℳ 𝒩 x y) := rfl

private lemma mkQ_rel_eq_zero {actMN : Action ℳ 𝒩} {actNM : Action 𝒩 ℳ}
    {g : TensorTree ℳ 𝒩 →₀ R} (hg : TensorTreeRelGen actMN actNM g) :
    (nonabelianTensorRelSubmodule actMN actNM).mkQ g = 0 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact Submodule.subset_span hg

/-- Canonical `LieSuperalgebra` structure on `NonabelianTensor actMN actNM`. -/
noncomputable instance instLieSuperalgebraNonabelianTensor (actMN : Action ℳ 𝒩)
    (actNM : Action 𝒩 ℳ) : LieSuperalgebra R (nonabelianTensorGrading actMN actNM) where
  bracket := nonabelianTensorBracket actMN actNM
  bracket_mem_grading := by
    rintro i j _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact mkQ_mem_quotGrading _ (freeTreeBracket_mem_grading hx hy)
  bracket_skew := by
    rintro i j _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    let I := nonabelianTensorRelSubmodule actMN actNM
    rw [nonabelianTensorBracket_mkQ, nonabelianTensorBracket_mkQ]
    refine freeTree_induction_of_mem
      (P := fun u ↦ I.mkQ (freeTreeBracket ℳ 𝒩 u y) =
        -(Superalgebra.koszulSign i j • I.mkQ (freeTreeBracket ℳ 𝒩 y u)))
      (by simp only [map_zero, LinearMap.zero_apply, smul_zero, neg_zero])
      (fun u₁ u₂ hu₁ hu₂ ↦ by
        simp only [map_add, LinearMap.add_apply, smul_add, neg_add_rev] at hu₁ hu₂ ⊢
        rw [hu₁, hu₂]; abel)
      (fun t₁ r₁ ht₁ ↦ ?_) hx
    refine freeTree_induction_of_mem
      (P := fun v ↦ I.mkQ (freeTreeBracket ℳ 𝒩 (Finsupp.single t₁ r₁) v) =
        -(Superalgebra.koszulSign i j • I.mkQ (freeTreeBracket ℳ 𝒩 v (Finsupp.single t₁ r₁))))
      (by simp only [map_zero, LinearMap.zero_apply, smul_zero, neg_zero])
      (fun v₁ v₂ hv₁ hv₂ ↦ by
        simp only [map_add, LinearMap.add_apply, smul_add, neg_add_rev] at hv₁ hv₂ ⊢
        rw [hv₁, hv₂]; abel)
      (fun t₂ r₂ ht₂ ↦ ?_) hy
    rw [freeTreeBracket_single, freeTreeBracket_single,
      show Finsupp.single (TensorTree.node t₁ t₂) (r₁ * r₂) =
        (r₁ * r₂) • Finsupp.single (TensorTree.node t₁ t₂) (1 : R) by simp,
      show Finsupp.single (TensorTree.node t₂ t₁) (r₂ * r₁) =
        (r₁ * r₂) • Finsupp.single (TensorTree.node t₂ t₁) (1 : R) by simp [mul_comm r₁ r₂],
      map_smul, map_smul]
    have hrel := mkQ_rel_eq_zero (actMN := actMN) (actNM := actNM) (.rel_skew t₁ t₂)
    rw [ht₁, ht₂, map_add, map_units_smul_local, add_eq_zero_iff_eq_neg] at hrel
    change (r₁ * r₂) • I.mkQ (Finsupp.single (TensorTree.node t₁ t₂) 1) =
      -(Superalgebra.koszulSign i j • (r₁ * r₂) • I.mkQ (Finsupp.single (TensorTree.node t₂ t₁) 1))
    rw [hrel, smul_neg]
    rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with h | h <;> simp [h]
  bracket_jacobi := by
    rintro i j _ _ q ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    refine Submodule.Quotient.induction_on _ q fun z ↦ ?_
    let I := nonabelianTensorRelSubmodule actMN actNM
    simp only [← Submodule.mkQ_apply, nonabelianTensorBracket_mkQ]
    refine freeTree_induction_of_mem
      (P := fun u ↦ I.mkQ (freeTreeBracket ℳ 𝒩 u (freeTreeBracket ℳ 𝒩 y z)) =
        I.mkQ (freeTreeBracket ℳ 𝒩 (freeTreeBracket ℳ 𝒩 u y) z) +
          Superalgebra.koszulSign i j • I.mkQ (freeTreeBracket ℳ 𝒩 y (freeTreeBracket ℳ 𝒩 u z)))
      (by simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero])
      (fun u₁ u₂ hu₁ hu₂ ↦ by
        simp only [map_add, LinearMap.add_apply, smul_add] at hu₁ hu₂ ⊢; rw [hu₁, hu₂]; abel)
      (fun t₁ r₁ ht₁ ↦ ?_) hx
    refine freeTree_induction_of_mem
      (P := fun v ↦
        I.mkQ (freeTreeBracket ℳ 𝒩 (Finsupp.single t₁ r₁) (freeTreeBracket ℳ 𝒩 v z)) =
          I.mkQ (freeTreeBracket ℳ 𝒩 (freeTreeBracket ℳ 𝒩 (Finsupp.single t₁ r₁) v) z) +
            Superalgebra.koszulSign i j •
              I.mkQ (freeTreeBracket ℳ 𝒩 v (freeTreeBracket ℳ 𝒩 (Finsupp.single t₁ r₁) z)))
      (by simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero])
      (fun v₁ v₂ hv₁ hv₂ ↦ by
        simp only [map_add, LinearMap.add_apply, smul_add] at hv₁ hv₂ ⊢; rw [hv₁, hv₂]; abel)
      (fun t₂ r₂ ht₂ ↦ ?_) hy
    induction z using Finsupp.induction_linear with
    | zero => simp only [map_zero, smul_zero, add_zero]
    | add _ _ hw₁ hw₂ => simp only [map_add, smul_add] at hw₁ hw₂ ⊢; rw [hw₁, hw₂]; abel
    | single t₃ r₃ =>
      simp only [freeTreeBracket_single]
      have hscale₁ : Finsupp.single (TensorTree.node t₁ (.node t₂ t₃)) (r₁ * (r₂ * r₃)) =
          (r₁ * r₂ * r₃) • Finsupp.single (.node t₁ (.node t₂ t₃)) (1 : R) := by simp [mul_assoc]
      have hscale₂ : Finsupp.single (TensorTree.node (.node t₁ t₂) t₃) (r₁ * r₂ * r₃) =
          (r₁ * r₂ * r₃) • Finsupp.single (.node (.node t₁ t₂) t₃) (1 : R) := by simp
      have hscale₃ : Finsupp.single (TensorTree.node t₂ (.node t₁ t₃)) (r₂ * (r₁ * r₃)) =
          (r₁ * r₂ * r₃) • Finsupp.single (.node t₂ (.node t₁ t₃)) (1 : R) := by
        simp [mul_left_comm r₂ r₁ r₃, mul_assoc]
      rw [hscale₁, hscale₂, hscale₃, map_smul, map_smul, map_smul]
      have hrel := mkQ_rel_eq_zero (actMN := actMN) (actNM := actNM) (.rel_jacobi t₁ t₂ t₃)
      rw [ht₁, ht₂, map_sub, map_sub, map_units_smul_local, sub_eq_zero, sub_eq_iff_eq_add] at hrel
      change (r₁ * r₂ * r₃) • I.mkQ (Finsupp.single (.node t₁ (.node t₂ t₃)) 1) = _
      rw [hrel, smul_add]
      rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with h | h <;>
        simp [h, mul_assoc, add_comm]

/-- Homogeneous `(i, j)`-component of the canonical generator map `tmul`. -/
noncomputable def tmulPiece (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ)
    (i j : ZMod 2) : ↥(ℳ i) →ₗ[R] ↥(𝒩 j) →ₗ[R] NonabelianTensor actMN actNM :=
  LinearMap.mk₂ R
    (fun m n ↦ (nonabelianTensorRelSubmodule actMN actNM).mkQ (Finsupp.single (.leaf i j m n) 1))
    (fun m₁ m₂ n ↦ by
      have h := mkQ_rel_eq_zero (actMN := actMN) (actNM := actNM) (.leaf_add_left i j m₁ m₂ n)
      rw [map_sub, map_sub] at h; exact eq_of_sub_eq_zero (by convert h using 1; abel))
    (fun r m n ↦ by
      have h := mkQ_rel_eq_zero (actMN := actMN) (actNM := actNM) (.leaf_smul_left i j r m n)
      rw [map_sub, map_smul, sub_eq_zero] at h; exact h)
    (fun m n₁ n₂ ↦ by
      have h := mkQ_rel_eq_zero (actMN := actMN) (actNM := actNM) (.leaf_add_right i j m n₁ n₂)
      rw [map_sub, map_sub] at h; exact eq_of_sub_eq_zero (by convert h using 1; abel))
    (fun r m n ↦ by
      have h := mkQ_rel_eq_zero (actMN := actMN) (actNM := actNM) (.leaf_smul_right i j r m n)
      rw [map_sub, map_smul, sub_eq_zero] at h; exact h)

private lemma tmulPiece_zero_left (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ)
    (i j : ZMod 2) (n : ↥(𝒩 j)) : tmulPiece actMN actNM i j 0 n = 0 :=
  DFunLike.congr_fun (tmulPiece actMN actNM i j).map_zero n
@[simp] private lemma tmulPiece_zero_right (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ)
    (i j : ZMod 2) (m : ↥(ℳ i)) : tmulPiece actMN actNM i j m 0 = 0 :=
  (tmulPiece actMN actNM i j m).map_zero

/-- Canonical `R`-bilinear generator map `(m, n) ↦ m ⊗ n` into `NonabelianTensor actMN actNM`. -/
noncomputable def tmul (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ) :
    M →ₗ[R] N →ₗ[R] NonabelianTensor actMN actNM :=
  LinearMap.compl₂ ((tmulPiece actMN actNM 0 0).comp (projCodRestrict ℳ 0)) (projCodRestrict 𝒩 0) +
  LinearMap.compl₂ ((tmulPiece actMN actNM 0 1).comp (projCodRestrict ℳ 0)) (projCodRestrict 𝒩 1) +
  LinearMap.compl₂ ((tmulPiece actMN actNM 1 0).comp (projCodRestrict ℳ 1)) (projCodRestrict 𝒩 0) +
  LinearMap.compl₂ ((tmulPiece actMN actNM 1 1).comp (projCodRestrict ℳ 1)) (projCodRestrict 𝒩 1)

private lemma tmul_eq_mkQ_leaf (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ)
    {i j : ZMod 2} {m : M} {n : N} (hm : m ∈ ℳ i) (hn : n ∈ 𝒩 j) :
    tmul actMN actNM m n =
      (nonabelianTensorRelSubmodule actMN actNM).mkQ
        (Finsupp.single (.leaf i j ⟨m, hm⟩ ⟨n, hn⟩) 1) := by
  have hm_ne : projCodRestrict ℳ (i + 1) m = 0 :=
    Subtype.ext (Superalgebra.proj_of_mem_ne ℳ hm (zmod2_ne_add_one_local i))
  have hn_ne : projCodRestrict 𝒩 (j + 1) n = 0 :=
    Subtype.ext (Superalgebra.proj_of_mem_ne 𝒩 hn (zmod2_ne_add_one_local j))
  have hm_eq : projCodRestrict ℳ i m = ⟨m, hm⟩ := Subtype.ext (Superalgebra.proj_of_mem_same ℳ hm)
  have hn_eq : projCodRestrict 𝒩 j n = ⟨n, hn⟩ := Subtype.ext (Superalgebra.proj_of_mem_same 𝒩 hn)
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hzero (a b : ZMod 2) (x : ↥(ℳ a)) :
      (nonabelianTensorRelSubmodule actMN actNM).mkQ (Finsupp.single (.leaf a b x 0) 1) = 0 :=
    tmulPiece_zero_right actMN actNM a b x
  have hzeroL (a b : ZMod 2) (y : ↥(𝒩 b)) :
      (nonabelianTensorRelSubmodule actMN actNM).mkQ (Finsupp.single (.leaf a b 0 y) 1) = 0 :=
    tmulPiece_zero_left actMN actNM a b y
  simp only [tmul, LinearMap.add_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
    tmulPiece, LinearMap.mk₂_apply]
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
  · rw [hm_eq, hn_eq, show projCodRestrict ℳ 1 m = 0 from hm_ne,
      show projCodRestrict 𝒩 1 n = 0 from hn_ne]; simp [hzero, hzeroL]
  · rw [hm_eq, hn_eq, show projCodRestrict ℳ 1 m = 0 from hm_ne,
      show projCodRestrict 𝒩 0 n = 0 from h11 ▸ hn_ne]; simp [hzero, hzeroL]
  · rw [hm_eq, hn_eq, show projCodRestrict ℳ 0 m = 0 from h11 ▸ hm_ne,
      show projCodRestrict 𝒩 1 n = 0 from hn_ne]; simp [hzero, hzeroL]
  · rw [hm_eq, hn_eq, show projCodRestrict ℳ 0 m = 0 from h11 ▸ hm_ne,
      show projCodRestrict 𝒩 0 n = 0 from h11 ▸ hn_ne]; simp [hzero, hzeroL]

/-- Homogeneous parity rule `tmul m n ∈ (M ⊗ N)_{i + j}` for `m ∈ ℳ i` and `n ∈ 𝒩 j`. -/
theorem tmul_mem_grading (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ)
    {i j : ZMod 2} {m : M} {n : N} (hm : m ∈ ℳ i) (hn : n ∈ 𝒩 j) :
    tmul actMN actNM m n ∈ nonabelianTensorGrading actMN actNM (i + j) := by
  rw [tmul_eq_mkQ_leaf actMN actNM hm hn]
  exact mkQ_mem_quotGrading _ (single_mem_freeTreeGrading _ 1 rfl)

/-- Defining bracket relation `[m ⊗ n, m' ⊗ n'] = -(-1)^{|m||n|} (ⁿm ⊗ ᵐ'n')` on `NonabelianTensor`
for homogeneous `m ∈ ℳ i`, `n ∈ 𝒩 j` and arbitrary `m' : M`, `n' : N`. -/
theorem bracket_tmul_of_mem (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ)
    {i j : ZMod 2} {m : M} {n : N} (m' : M) (n' : N) (hm : m ∈ ℳ i) (hn : n ∈ 𝒩 j) :
    LieSuperalgebra.bracket (nonabelianTensorGrading actMN actNM)
        (tmul actMN actNM m n) (tmul actMN actNM m' n') =
      -(Superalgebra.koszulSign i j • tmul actMN actNM (actNM n m) (actMN m' n')) := by
  have hhom : ∀ {i' j' : ZMod 2} {a : M} {b : N}, a ∈ ℳ i' → b ∈ 𝒩 j' →
      LieSuperalgebra.bracket (nonabelianTensorGrading actMN actNM)
          (tmul actMN actNM m n) (tmul actMN actNM a b) =
        -(Superalgebra.koszulSign i j • tmul actMN actNM (actNM n m) (actMN a b)) := by
    intro i' j' a b ha hb
    rw [tmul_eq_mkQ_leaf actMN actNM hm hn, tmul_eq_mkQ_leaf actMN actNM ha hb,
      tmul_eq_mkQ_leaf actMN actNM (actNM.act_mem_coe hn hm) (actMN.act_mem_coe ha hb)]
    let I := nonabelianTensorRelSubmodule actMN actNM
    have hbr : LieSuperalgebra.bracket (nonabelianTensorGrading actMN actNM)
        (I.mkQ (Finsupp.single (.leaf i j ⟨m, hm⟩ ⟨n, hn⟩) 1))
        (I.mkQ (Finsupp.single (.leaf i' j' ⟨a, ha⟩ ⟨b, hb⟩) 1)) =
      I.mkQ (Finsupp.single (.node (.leaf i j ⟨m, hm⟩ ⟨n, hn⟩)
          (.leaf i' j' ⟨a, ha⟩ ⟨b, hb⟩)) 1) := by
      change nonabelianTensorBracket actMN actNM _ _ = _
      rw [nonabelianTensorBracket_mkQ, freeTreeBracket_single, mul_one]
    rw [hbr]
    have hrel := mkQ_rel_eq_zero (actMN := actMN) (actNM := actNM)
      (.rel_comm i j i' j' ⟨m, hm⟩ ⟨n, hn⟩ ⟨a, ha⟩ ⟨b, hb⟩)
    rw [map_add, map_units_smul_local, add_eq_zero_iff_eq_neg] at hrel; exact hrel
  rw [← Superalgebra.proj_zero_add_proj_one ℳ m', ← Superalgebra.proj_zero_add_proj_one 𝒩 n']
  simp only [map_add, LinearMap.add_apply, smul_add, neg_add_rev]
  rw [hhom (Superalgebra.proj_mem ℳ 0 m') (Superalgebra.proj_mem 𝒩 0 n'),
    hhom (Superalgebra.proj_mem ℳ 0 m') (Superalgebra.proj_mem 𝒩 1 n'),
    hhom (Superalgebra.proj_mem ℳ 1 m') (Superalgebra.proj_mem 𝒩 0 n'),
    hhom (Superalgebra.proj_mem ℳ 1 m') (Superalgebra.proj_mem 𝒩 1 n')]; abel

/-- Left bracket relation `[m, m'] ⊗ n = m ⊗ ᵐ'n - (-1)^{|m||m'|} m' ⊗ ᵐn` in
`NonabelianTensor actMN actNM`. -/
theorem tmul_bracket_left_of_mem (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ)
    {i i' : ZMod 2} {m m' : M} (n : N) (hm : m ∈ ℳ i) (hm' : m' ∈ ℳ i') :
    tmul actMN actNM (LieSuperalgebra.bracket ℳ m m') n =
      tmul actMN actNM m (actMN m' n) -
        Superalgebra.koszulSign i i' • tmul actMN actNM m' (actMN m n) := by
  have hhom : ∀ {j : ZMod 2} {b : N}, b ∈ 𝒩 j →
      tmul actMN actNM (LieSuperalgebra.bracket ℳ m m') b =
        tmul actMN actNM m (actMN m' b) -
          Superalgebra.koszulSign i i' • tmul actMN actNM m' (actMN m b) := by
    intro j b hb
    rw [tmul_eq_mkQ_leaf actMN actNM (LieSuperalgebra.bracket_mem_grading hm hm') hb,
      tmul_eq_mkQ_leaf actMN actNM hm (actMN.act_mem_coe hm' hb),
      tmul_eq_mkQ_leaf actMN actNM hm' (actMN.act_mem_coe hm hb)]
    have hrel := mkQ_rel_eq_zero (actMN := actMN) (actNM := actNM)
      (.rel_bracket_left i i' j ⟨m, hm⟩ ⟨m', hm'⟩ ⟨b, hb⟩)
    rw [map_add, map_sub, map_units_smul_local] at hrel
    exact eq_of_sub_eq_zero (by convert hrel using 1; abel)
  rw [← Superalgebra.proj_zero_add_proj_one 𝒩 n]; simp only [map_add, smul_add]
  rw [hhom (Superalgebra.proj_mem 𝒩 0 n), hhom (Superalgebra.proj_mem 𝒩 1 n)]; abel

/-- Right bracket relation `m ⊗ [n, n'] = (-1)^{|n'|(|m|+|n|)} ⁿ'm ⊗ n - (-1)^{|m||n|} ⁿm ⊗ n'` in
`NonabelianTensor actMN actNM`. -/
theorem tmul_bracket_right_of_mem (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ)
    {i j j' : ZMod 2} {m : M} {n n' : N} (hm : m ∈ ℳ i) (hn : n ∈ 𝒩 j) (hn' : n' ∈ 𝒩 j') :
    tmul actMN actNM m (LieSuperalgebra.bracket 𝒩 n n') =
      Superalgebra.koszulSign j' (i + j) • tmul actMN actNM (actNM n' m) n -
        Superalgebra.koszulSign i j • tmul actMN actNM (actNM n m) n' := by
  rw [tmul_eq_mkQ_leaf actMN actNM hm (LieSuperalgebra.bracket_mem_grading hn hn'),
    tmul_eq_mkQ_leaf actMN actNM (actNM.act_mem_coe hn' hm) hn,
    tmul_eq_mkQ_leaf actMN actNM (actNM.act_mem_coe hn hm) hn']
  have hrel := mkQ_rel_eq_zero (actMN := actMN) (actNM := actNM)
    (.rel_bracket_right i j j' ⟨m, hm⟩ ⟨n, hn⟩ ⟨n', hn'⟩)
  rw [map_add, map_sub, map_units_smul_local, map_units_smul_local] at hrel
  exact eq_of_sub_eq_zero (by convert hrel using 1; abel)

/-- The canonical map `tmul actMN actNM` is the universal Lie superpairing. -/
theorem isLieSuperpairing_tmul (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ) :
    IsLieSuperpairing actMN actNM (nonabelianTensorGrading actMN actNM) (tmul actMN actNM) :=
  ⟨fun {_ _ _ _} hm hn ↦ tmul_mem_grading actMN actNM hm hn,
   fun {_ _ _ _} n hm hm' ↦ tmul_bracket_left_of_mem actMN actNM n hm hm',
   fun {_ _ _ _ _ _} hm hn hn' ↦ tmul_bracket_right_of_mem actMN actNM hm hn hn',
   fun {i j m n} m' n' hm hn ↦ by
     rw [bracket_tmul_of_mem actMN actNM m' n' hm hn, smul_neg, smul_smul,
       Superalgebra.koszulSign_mul_self, one_smul, neg_neg]⟩

/-- The `R`-submodule of `NonabelianTensor actMN actNM` spanned by all pure generators `tmul m n`
is the entire module `⊤`. -/
theorem nonabelianTensor_span_tmul (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ) :
    Submodule.span R {z | ∃ (m : M) (n : N), tmul actMN actNM m n = z} = ⊤ := by
  let S := Submodule.span R {z | ∃ (m : M) (n : N), tmul actMN actNM m n = z}
  have htmul_mem : ∀ (m : M) (n : N), tmul actMN actNM m n ∈ S :=
    fun m n ↦ Submodule.subset_span ⟨m, n, rfl⟩
  have hbr_closed : ∀ u ∈ S, ∀ v ∈ S,
      LieSuperalgebra.bracket (nonabelianTensorGrading actMN actNM) u v ∈ S := by
    intro u hu
    have hle₁ : S ≤ S.comap (LieSuperalgebra.bracket (nonabelianTensorGrading actMN actNM) u) := by
      rw [Submodule.span_le]; rintro _ ⟨m', n', rfl⟩
      have hle₂ : S ≤ S.comap ((LieSuperalgebra.bracket
          (nonabelianTensorGrading actMN actNM)).flip (tmul actMN actNM m' n')) := by
        rw [Submodule.span_le]; rintro _ ⟨m, n, rfl⟩
        change LieSuperalgebra.bracket (nonabelianTensorGrading actMN actNM)
          (tmul actMN actNM m n) (tmul actMN actNM m' n') ∈ S
        rw [← Superalgebra.proj_zero_add_proj_one ℳ m, ← Superalgebra.proj_zero_add_proj_one 𝒩 n]
        simp only [map_add, LinearMap.add_apply]
        refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_) <;>
        · rw [bracket_tmul_of_mem actMN actNM m' n' (Superalgebra.proj_mem ℳ _ m)
            (Superalgebra.proj_mem 𝒩 _ n)]
          exact neg_mem (units_smul_mem_local S _ (htmul_mem _ _))
      exact hle₂ hu
    exact fun v hv ↦ hle₁ hv
  rw [eq_top_iff]; intro q _; refine Submodule.Quotient.induction_on _ q fun x ↦ ?_
  change (nonabelianTensorRelSubmodule actMN actNM).mkQ x ∈ S
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem S
  | add _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | single t r =>
    rw [show Finsupp.single t r = r • Finsupp.single t (1 : R) by simp, map_smul]
    refine Submodule.smul_mem S r ?_
    induction t with
    | leaf _ _ m n => rw [← tmul_eq_mkQ_leaf actMN actNM m.2 n.2]; exact htmul_mem m.1 n.1
    | node t₁ t₂ ih₁ ih₂ =>
      have hnode : (nonabelianTensorRelSubmodule actMN actNM).mkQ
          (Finsupp.single (TensorTree.node t₁ t₂) (1 : R)) =
          LieSuperalgebra.bracket (nonabelianTensorGrading actMN actNM)
            ((nonabelianTensorRelSubmodule actMN actNM).mkQ (Finsupp.single t₁ 1))
            ((nonabelianTensorRelSubmodule actMN actNM).mkQ (Finsupp.single t₂ 1)) := by
        change _ = nonabelianTensorBracket actMN actNM _ _
        rw [nonabelianTensorBracket_mkQ, freeTreeBracket_single, mul_one]
      rw [hnode]; exact hbr_closed _ ih₁ _ ih₂

/-- Two `R`-linear maps out of `NonabelianTensor actMN actNM` coincide if they agree on all
generators `tmul m n`. -/
theorem nonabelianTensor_linearMap_ext {P : Type*} [AddCommGroup P] [Module R P]
    {actMN : Action ℳ 𝒩} {actNM : Action 𝒩 ℳ}
    {g₁ g₂ : NonabelianTensor actMN actNM →ₗ[R] P}
    (h : ∀ (m : M) (n : N), g₁ (tmul actMN actNM m n) = g₂ (tmul actMN actNM m n)) :
    g₁ = g₂ := by
  have htop : Submodule.span R {z | ∃ (m : M) (n : N), tmul actMN actNM m n = z} ≤
      LinearMap.eqLocus g₁ g₂ := by
    rw [Submodule.span_le]; rintro _ ⟨m, n, rfl⟩; exact LinearMap.mem_eqLocus.mpr (h m n)
  rw [nonabelianTensor_span_tmul, top_le_iff] at htop
  exact LinearMap.ext fun z ↦ LinearMap.mem_eqLocus.mp (htop ▸ Submodule.mem_top)

/-- Two Lie superalgebra homomorphisms out of `NonabelianTensor actMN actNM` coincide if they agree
on all generators `tmul m n`. -/
theorem nonabelianTensor_hom_ext {T : Type*} [AddCommGroup T] [Module R T]
    {𝒯 : ZMod 2 → Submodule R T} [DirectSum.Decomposition 𝒯] [LieSuperalgebra R 𝒯]
    {actMN : Action ℳ 𝒩} {actNM : Action 𝒩 ℳ}
    {g₁ g₂ : Hom (nonabelianTensorGrading actMN actNM) 𝒯}
    (h : ∀ (m : M) (n : N), g₁ (tmul actMN actNM m n) = g₂ (tmul actMN actNM m n)) :
    g₁ = g₂ := Hom.ext (nonabelianTensor_linearMap_ext h)

private lemma evalTensorTree_mem {T : Type*} [AddCommGroup T] [Module R T]
    {𝒯 : ZMod 2 → Submodule R T} [DirectSum.Decomposition 𝒯] [LieSuperalgebra R 𝒯]
    {actMN : Action ℳ 𝒩} {actNM : Action 𝒩 ℳ} {f : M →ₗ[R] N →ₗ[R] T}
    (hf : IsLieSuperpairing actMN actNM 𝒯 f) (t : TensorTree ℳ 𝒩) :
    evalTensorTree 𝒯 f t ∈ 𝒯 t.parity := by
  induction t with
  | leaf _ _ m n => exact hf.1 m.2 n.2
  | node _ _ ih₁ ih₂ => exact LieSuperalgebra.bracket_mem_grading ih₁ ih₂

/-- Universal Lie superalgebra homomorphism `(M ⊗ N) → T` lifting any Lie superpairing
`f : M →ₗ[R] N →ₗ[R] T`. -/
noncomputable def nonabelianTensorLift {T : Type*} [AddCommGroup T] [Module R T]
    {𝒯 : ZMod 2 → Submodule R T} [DirectSum.Decomposition 𝒯] [LieSuperalgebra R 𝒯]
    {actMN : Action ℳ 𝒩} {actNM : Action 𝒩 ℳ} {f : M →ₗ[R] N →ₗ[R] T}
    (hf : IsLieSuperpairing actMN actNM 𝒯 f) : Hom (nonabelianTensorGrading actMN actNM) 𝒯 :=
  let pre : (TensorTree ℳ 𝒩 →₀ R) →ₗ[R] T :=
    Finsupp.lsum R fun t ↦ LinearMap.toSpanSingleton R T (evalTensorTree 𝒯 f t)
  have hpre_br : ∀ x y : TensorTree ℳ 𝒩 →₀ R,
      pre (freeTreeBracket ℳ 𝒩 x y) = LieSuperalgebra.bracket 𝒯 (pre x) (pre y) := fun x y ↦ by
    induction x using Finsupp.induction_linear with
    | zero => simp | add _ _ hu₁ hu₂ => simp [hu₁, hu₂]
    | single t₁ r₁ =>
      induction y using Finsupp.induction_linear with
      | zero => simp | add _ _ hv₁ hv₂ => simp [hv₁, hv₂]
      | single t₂ r₂ =>
        simp [pre, LinearMap.toSpanSingleton_apply, map_smul, smul_smul, mul_comm r₁ r₂]
  have hker : nonabelianTensorRelSubmodule actMN actNM ≤ LinearMap.ker pre := by
    rw [nonabelianTensorRelSubmodule, Submodule.span_le]
    intro g hg; rw [SetLike.mem_coe, LinearMap.mem_ker]
    induction hg with
    | leaf_add_left _ _ _ _ _ =>
      simp only [pre, map_sub, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul,
        evalTensorTree_leaf, Submodule.coe_add, map_add, LinearMap.add_apply]; abel
    | leaf_smul_left _ _ _ _ _ =>
      simp only [pre, map_sub, map_smul, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
        one_smul, evalTensorTree_leaf, SetLike.val_smul, LinearMap.smul_apply, sub_self]
    | leaf_add_right _ _ _ _ _ =>
      simp only [pre, map_sub, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul,
        evalTensorTree_leaf, Submodule.coe_add, map_add]; abel
    | leaf_smul_right _ _ _ _ _ =>
      simp only [pre, map_sub, map_smul, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
        one_smul, evalTensorTree_leaf, SetLike.val_smul, sub_self]
    | rel_bracket_left _ _ _ m m' n =>
      simp only [pre, map_add, map_sub, map_units_smul_local, Finsupp.lsum_single,
        LinearMap.toSpanSingleton_apply, one_smul, evalTensorTree_leaf]
      rw [hf.2.1 n.1 m.2 m'.2]; abel
    | rel_bracket_right _ _ _ m n n' =>
      simp only [pre, map_add, map_sub, map_units_smul_local, Finsupp.lsum_single,
        LinearMap.toSpanSingleton_apply, one_smul, evalTensorTree_leaf]
      rw [hf.2.2.1 m.2 n.2 n'.2]; abel
    | rel_comm _ _ _ _ m n m' n' =>
      simp only [pre, map_add, map_units_smul_local, Finsupp.lsum_single,
        LinearMap.toSpanSingleton_apply, one_smul, evalTensorTree_node, evalTensorTree_leaf]
      rw [hf.2.2.2 m'.1 n'.1 m.2 n.2, smul_neg, smul_smul,
        Superalgebra.koszulSign_mul_self, one_smul, add_neg_cancel]
    | rel_skew t₁ t₂ =>
      simp only [pre, map_add, map_units_smul_local, Finsupp.lsum_single,
        LinearMap.toSpanSingleton_apply, one_smul, evalTensorTree_node]
      rw [LieSuperalgebra.bracket_skew (evalTensorTree_mem hf t₁) (evalTensorTree_mem hf t₂),
        neg_add_cancel]
    | rel_jacobi t₁ t₂ t₃ =>
      simp only [pre, map_sub, map_units_smul_local, Finsupp.lsum_single,
        LinearMap.toSpanSingleton_apply, one_smul, evalTensorTree_node]
      rw [LieSuperalgebra.bracket_jacobi (evalTensorTree 𝒯 f t₃)
        (evalTensorTree_mem hf t₁) (evalTensorTree_mem hf t₂)]; abel
    | node_left _ _ ih => rw [hpre_br, ih, map_zero, LinearMap.zero_apply]
    | node_right _ _ ih => rw [hpre_br, ih, map_zero]
  let liftLin := (nonabelianTensorRelSubmodule actMN actNM).liftQ pre hker
  ⟨liftLin,
    (by
      refine TauCeti.LinearMap.isHomogeneous_def.mpr fun d _ hz ↦ ?_
      rcases hz with ⟨x, hx, rfl⟩
      rw [add_zero, Submodule.mkQ_apply, Submodule.liftQ_apply]
      refine freeTree_induction_of_mem (P := fun u ↦ pre u ∈ 𝒯 d)
        (by rw [map_zero]; exact zero_mem _) (fun _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
        (fun t r ht ↦ ?_) hx
      simp only [pre, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
      exact Submodule.smul_mem _ r (ht ▸ evalTensorTree_mem hf t)),
    Quotient.ind fun x ↦ Quotient.ind fun y ↦ by
      change liftLin (nonabelianTensorBracket actMN actNM
          ((nonabelianTensorRelSubmodule actMN actNM).mkQ x)
          ((nonabelianTensorRelSubmodule actMN actNM).mkQ y)) =
        LieSuperalgebra.bracket 𝒯 (liftLin ((nonabelianTensorRelSubmodule actMN actNM).mkQ x))
          (liftLin ((nonabelianTensorRelSubmodule actMN actNM).mkQ y))
      rw [nonabelianTensorBracket_mkQ, Submodule.mkQ_apply, Submodule.liftQ_apply]
      change pre (freeTreeBracket ℳ 𝒩 x y) = _; rw [hpre_br]; rfl⟩

/-- `nonabelianTensorLift hf` evaluates to `f m n` on every generator `tmul m n`. -/
@[simp, grind =] theorem nonabelianTensorLift_tmul {T : Type*} [AddCommGroup T] [Module R T]
    {𝒯 : ZMod 2 → Submodule R T} [DirectSum.Decomposition 𝒯] [LieSuperalgebra R 𝒯]
    {actMN : Action ℳ 𝒩} {actNM : Action 𝒩 ℳ} {f : M →ₗ[R] N →ₗ[R] T}
    (hf : IsLieSuperpairing actMN actNM 𝒯 f) (m : M) (n : N) :
    nonabelianTensorLift hf (tmul actMN actNM m n) = f m n := by
  have hhom : ∀ {i j : ZMod 2} {a : M} {b : N}, a ∈ ℳ i → b ∈ 𝒩 j →
      nonabelianTensorLift hf (tmul actMN actNM a b) = f a b := fun ha hb ↦ by
    rw [tmul_eq_mkQ_leaf actMN actNM ha hb]
    change (nonabelianTensorRelSubmodule actMN actNM).liftQ _ _
      ((nonabelianTensorRelSubmodule actMN actNM).mkQ _) = f _ _
    simp [Submodule.mkQ_apply]
  rw [← Superalgebra.proj_zero_add_proj_one ℳ m, ← Superalgebra.proj_zero_add_proj_one 𝒩 n]
  simp only [map_add, LinearMap.add_apply]
  rw [hhom (Superalgebra.proj_mem ℳ 0 m) (Superalgebra.proj_mem 𝒩 0 n),
    hhom (Superalgebra.proj_mem ℳ 0 m) (Superalgebra.proj_mem 𝒩 1 n),
    hhom (Superalgebra.proj_mem ℳ 1 m) (Superalgebra.proj_mem 𝒩 0 n),
    hhom (Superalgebra.proj_mem ℳ 1 m) (Superalgebra.proj_mem 𝒩 1 n)]

/-- Uniqueness of `nonabelianTensorLift hf`. -/
theorem nonabelianTensorLift_unique {T : Type*} [AddCommGroup T] [Module R T]
    {𝒯 : ZMod 2 → Submodule R T} [DirectSum.Decomposition 𝒯] [LieSuperalgebra R 𝒯]
    {actMN : Action ℳ 𝒩} {actNM : Action 𝒩 ℳ} {f : M →ₗ[R] N →ₗ[R] T}
    (hf : IsLieSuperpairing actMN actNM 𝒯 f)
    (g : Hom (nonabelianTensorGrading actMN actNM) 𝒯)
    (hg : ∀ (m : M) (n : N), g (tmul actMN actNM m n) = f m n) :
    g = nonabelianTensorLift hf :=
  nonabelianTensor_hom_ext fun m n ↦ (hg m n).trans (nonabelianTensorLift_tmul hf m n).symm

end NonabelianTensorConstruction

section NonabelianTensorFunctoriality
variable {R M N M' N' : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
variable {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
  {ℳ' : ZMod 2 → Submodule R M'} {𝒩' : ZMod 2 → Submodule R N'}
variable [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
  [DirectSum.Decomposition ℳ'] [DirectSum.Decomposition 𝒩']
variable [LieSuperalgebra R ℳ] [LieSuperalgebra R 𝒩]
  [LieSuperalgebra R ℳ'] [LieSuperalgebra R 𝒩']

/-- Functorial homomorphism `(M ⊗ N) → (M' ⊗ N')` induced by action-equivariant Lie superalgebra
homomorphisms `φ : Hom ℳ ℳ'` and `ψ : Hom 𝒩 𝒩'`. -/
noncomputable def nonabelianTensorMap {actMN : Action ℳ 𝒩} {actNM : Action 𝒩 ℳ}
    {actMN' : Action ℳ' 𝒩'} {actNM' : Action 𝒩' ℳ'}
    (φ : Hom ℳ ℳ') (ψ : Hom 𝒩 𝒩')
    (hMN : ∀ (m : M) (n : N), ψ (actMN m n) = actMN' (φ m) (ψ n))
    (hNM : ∀ (n : N) (m : M), φ (actNM n m) = actNM' (ψ n) (φ m)) :
    Hom (nonabelianTensorGrading actMN actNM) (nonabelianTensorGrading actMN' actNM') :=
  nonabelianTensorLift
    (f := LinearMap.compl₂ ((tmul actMN' actNM').comp φ.toLinearMap) ψ.toLinearMap)
    ⟨fun {_ _ _ _} hm hn ↦ tmul_mem_grading actMN' actNM' (φ.map_mem hm) (ψ.map_mem hn),
     fun {_ _ _ _} n hm hm' ↦ by
       simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, Hom.toLinearMap_apply,
         φ.map_bracket, hMN]
       exact tmul_bracket_left_of_mem actMN' actNM' (ψ n) (φ.map_mem hm) (φ.map_mem hm'),
     fun {_ _ _ _ _ _} hm hn hn' ↦ by
       simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, Hom.toLinearMap_apply,
         ψ.map_bracket, hNM]
       exact tmul_bracket_right_of_mem actMN' actNM' (φ.map_mem hm) (ψ.map_mem hn) (ψ.map_mem hn'),
     fun {_ _ _ _} m' n' hm hn ↦ by
       simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, Hom.toLinearMap_apply, hNM, hMN]
       exact (isLieSuperpairing_tmul actMN' actNM').2.2.2 (φ m') (ψ n')
         (φ.map_mem hm) (ψ.map_mem hn)⟩

@[simp, grind =] theorem nonabelianTensorMap_tmul {actMN : Action ℳ 𝒩} {actNM : Action 𝒩 ℳ}
    {actMN' : Action ℳ' 𝒩'} {actNM' : Action 𝒩' ℳ'}
    (φ : Hom ℳ ℳ') (ψ : Hom 𝒩 𝒩')
    (hMN : ∀ (m : M) (n : N), ψ (actMN m n) = actMN' (φ m) (ψ n))
    (hNM : ∀ (n : N) (m : M), φ (actNM n m) = actNM' (ψ n) (φ m)) (m : M) (n : N) :
    nonabelianTensorMap φ ψ hMN hNM (tmul actMN actNM m n) = tmul actMN' actNM' (φ m) (ψ n) :=
  nonabelianTensorLift_tmul _ m n

/-- Surjective action-equivariant homomorphisms induce a surjective map on non-abelian tensor
products. -/
theorem nonabelianTensorMap_surjective {actMN : Action ℳ 𝒩} {actNM : Action 𝒩 ℳ}
    {actMN' : Action ℳ' 𝒩'} {actNM' : Action 𝒩' ℳ'}
    {φ : Hom ℳ ℳ'} {ψ : Hom 𝒩 𝒩'}
    (hMN : ∀ (m : M) (n : N), ψ (actMN m n) = actMN' (φ m) (ψ n))
    (hNM : ∀ (n : N) (m : M), φ (actNM n m) = actNM' (ψ n) (φ m))
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) :
    Function.Surjective (nonabelianTensorMap φ ψ hMN hNM) := by
  change Function.Surjective (nonabelianTensorMap φ ψ hMN hNM).toLinearMap
  rw [← LinearMap.range_eq_top, eq_top_iff, ← nonabelianTensor_span_tmul actMN' actNM',
    Submodule.span_le]
  rintro _ ⟨m', n', rfl⟩
  rcases hφ m' with ⟨m, rfl⟩; rcases hψ n' with ⟨n, rfl⟩
  exact ⟨tmul actMN actNM m n, nonabelianTensorMap_tmul φ ψ hMN hNM m n⟩

/-- Functorial isomorphism `(M ⊗ N) ≃ (M' ⊗ N')` induced by action-equivariant Lie superalgebra
isomorphisms `eM : Equiv ℳ ℳ'` and `eN : Equiv 𝒩 𝒩'`. -/
noncomputable def nonabelianTensorEquiv {actMN : Action ℳ 𝒩} {actNM : Action 𝒩 ℳ}
    {actMN' : Action ℳ' 𝒩'} {actNM' : Action 𝒩' ℳ'}
    (eM : Equiv ℳ ℳ') (eN : Equiv 𝒩 𝒩')
    (hMN : ∀ (m : M) (n : N), eN (actMN m n) = actMN' (eM m) (eN n))
    (hNM : ∀ (n : N) (m : M), eM (actNM n m) = actNM' (eN n) (eM m)) :
    Equiv (nonabelianTensorGrading actMN actNM) (nonabelianTensorGrading actMN' actNM') :=
  have hMN_hom : ∀ (m : M) (n : N), eN.toHom (actMN m n) = actMN' (eM.toHom m) (eN.toHom n) := hMN
  have hNM_hom : ∀ (n : N) (m : M), eM.toHom (actNM n m) = actNM' (eN.toHom n) (eM.toHom m) := hNM
  have hMN_symm : ∀ (m' : M') (n' : N'),
      eN.symm.toHom (actMN' m' n') = actMN (eM.symm.toHom m') (eN.symm.toHom n') :=
    fun m' n' ↦ EquivLike.injective eN <| by
      change eN (eN.symm (actMN' m' n')) = eN (actMN (eM.symm m') (eN.symm n'))
      rw [eN.apply_symm_apply, hMN, eM.apply_symm_apply, eN.apply_symm_apply]
  have hNM_symm : ∀ (n' : N') (m' : M'),
      eM.symm.toHom (actNM' n' m') = actNM (eN.symm.toHom n') (eM.symm.toHom m') :=
    fun n' m' ↦ EquivLike.injective eM <| by
      change eM (eM.symm (actNM' n' m')) = eM (actNM (eN.symm n') (eM.symm m'))
      rw [eM.apply_symm_apply, hNM, eN.apply_symm_apply, eM.apply_symm_apply]
  let fwd := nonabelianTensorMap eM.toHom eN.toHom hMN_hom hNM_hom
  let bwd := nonabelianTensorMap eM.symm.toHom eN.symm.toHom hMN_symm hNM_symm
  ⟨LinearEquiv.ofLinearMap fwd.toLinearMap bwd.toLinearMap
    (nonabelianTensor_linearMap_ext fun m' n' ↦ by
      change fwd (bwd (tmul actMN' actNM' m' n')) = tmul actMN' actNM' m' n'
      dsimp [fwd, bwd]
      rw [nonabelianTensorMap_tmul eM.symm.toHom eN.symm.toHom hMN_symm hNM_symm,
        nonabelianTensorMap_tmul eM.toHom eN.toHom hMN_hom hNM_hom]
      change tmul actMN' actNM' (eM (eM.symm m')) (eN (eN.symm n')) = _
      rw [eM.apply_symm_apply, eN.apply_symm_apply])
    (nonabelianTensor_linearMap_ext fun m n ↦ by
      change bwd (fwd (tmul actMN actNM m n)) = tmul actMN actNM m n
      dsimp [fwd, bwd]
      rw [nonabelianTensorMap_tmul eM.toHom eN.toHom hMN_hom hNM_hom,
        nonabelianTensorMap_tmul eM.symm.toHom eN.symm.toHom hMN_symm hNM_symm]
      change tmul actMN actNM (eM.symm (eM m)) (eN.symm (eN n)) = _
      rw [eM.symm_apply_apply, eN.symm_apply_apply]),
   fwd.isHomogeneous_zero, fwd.map_bracket⟩

@[simp, grind =] theorem nonabelianTensorEquiv_tmul {actMN : Action ℳ 𝒩} {actNM : Action 𝒩 ℳ}
    {actMN' : Action ℳ' 𝒩'} {actNM' : Action 𝒩' ℳ'}
    (eM : Equiv ℳ ℳ') (eN : Equiv 𝒩 𝒩')
    (hMN : ∀ (m : M) (n : N), eN (actMN m n) = actMN' (eM m) (eN n))
    (hNM : ∀ (n : N) (m : M), eM (actNM n m) = actNM' (eN n) (eM m)) (m : M) (n : N) :
    nonabelianTensorEquiv eM eN hMN hNM (tmul actMN actNM m n) =
      tmul actMN' actNM' (eM m) (eN n) := nonabelianTensorMap_tmul eM.toHom eN.toHom hMN hNM m n

end NonabelianTensorFunctoriality
end Papers.arxiv_2209_09514
