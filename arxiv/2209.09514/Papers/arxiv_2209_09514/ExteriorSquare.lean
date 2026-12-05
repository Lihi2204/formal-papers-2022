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

public import Papers.arxiv_2209_09514.NonabelianTensor
public import Papers.arxiv_2209_09514.QuadraticFunctorBasis

import Mathlib.Tactic.Abel

/-!
# Non-Abelian Exterior Squares, Schur Multipliers, and Ideal Exterior Products

This module formalizes the square submodule `M □ M`, the commutator map `κ : M ⊗ M → M`, the
non-abelian exterior square `M ∧ M`, the Schur multiplier `ℳ(M)` and its graded dimension
decomposition, the ideal square submodule `I □ J`, the ideal exterior product `I ∧ J`, and quotient
quadratic-pair lift helpers for Whitehead's universal quadratic superfunctor `Γ`, from Padhan,
Hasan, and Pradhan, *On the dimension of non-abelian tensor square of Lie superalgebras*
(`arXiv:2209.09514v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_09514.squareSubmodule`, `Papers.arxiv_2209_09514.commutatorTensorHom`,
  `Papers.arxiv_2209_09514.isGradedIdeal_squareSubmodule`,
  `Papers.arxiv_2209_09514.ExteriorSquare`, `Papers.arxiv_2209_09514.mkExteriorHom`,
  `Papers.arxiv_2209_09514.wedge`, `Papers.arxiv_2209_09514.commutatorExteriorHom`,
  `Papers.arxiv_2209_09514.SchurMultiplier`,
  `Papers.arxiv_2209_09514.finrank_nonabelianTensor_eq_square_add_multiplier_add_derived`.
- `Papers.arxiv_2209_09514.idealSquareSubmodule`, `Papers.arxiv_2209_09514.IdealExterior`,
  `Papers.arxiv_2209_09514.mkIdealExteriorHom`.
- `Papers.arxiv_2209_09514.quotSymRaw`, `Papers.arxiv_2209_09514.quotSymBilin`,
  `Papers.arxiv_2209_09514.quotDiagZero`,
  `Papers.arxiv_2209_09514.isSuperQuadraticPair_quot`,
  `Papers.arxiv_2209_09514.quotPsiLift`.

## Source correspondence

- `main.tex` (`arXiv:2209.09514v1`): Section 3 (Lemma 3.4
  `\label{lem4b}`, Definition 3.5, Proposition 3.7 `\label{eq31}`, and the ideal quotient
  construction preceding Corollary 3.13 `\label{cor313}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_09514

open scoped TensorProduct

private lemma units_smul_mem_ext {R A : Type*} [Ring R] [AddCommGroup A] [Module R A]
    (S : Submodule R A) (u : ℤˣ) {x : A} (hx : x ∈ S) : u • x ∈ S := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> [simpa; simpa using S.neg_mem hx]
private lemma map_units_smul_ext {R A B F : Type*} [Semiring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [FunLike F A B] [LinearMapClass F R A B]
    (f : F) (u : ℤˣ) (x : A) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma units_smul_linearMap_apply_ext {R A B : Type*} [Semiring R] [AddCommMonoid A]
    [Module R A] [AddCommGroup B] [Module R B] (u : ℤˣ) (f : A →ₗ[R] B) (x : A) :
    (u • f) x = u • f x := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma coe_units_smul_ext {R A : Type*} [Ring R] [AddCommGroup A] [Module R A]
    {S : Submodule R A} (u : ℤˣ) (x : ↥S) : ((u • x : ↥S) : A) = u • (x : A) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma eq_zero_of_two_smul_eq_zero_ext {R A : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup A] [Module R A] {x : A} (hx : (2 : R) • x = 0) : x = 0 := by
  rw [← one_smul R x, ← invOf_mul_self (2 : R), mul_smul, hx, smul_zero]

private lemma isGradedSubmodule_span_of_hom_ext {R A : Type*} [Ring R] [AddCommGroup A]
    [Module R A] (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] (G : Set A)
    (hG : ∀ g ∈ G, ∃ d : ZMod 2, g ∈ 𝒜 d) :
    Superalgebra.IsGradedSubmodule 𝒜 (Submodule.span R G) := fun k ↦ by
  change Submodule.span R G ≤ (Submodule.span R G).comap (Superalgebra.proj 𝒜 k)
  rw [Submodule.span_le]; intro g hg; obtain ⟨d, hd⟩ := hG g hg
  change Superalgebra.proj 𝒜 k g ∈ Submodule.span R G
  by_cases hdk : d = k
  · subst hdk; rw [Superalgebra.proj_of_mem_same 𝒜 hd]; exact Submodule.subset_span hg
  · rw [Superalgebra.proj_of_mem_ne 𝒜 hd hdk]; exact zero_mem _

private lemma bracket_eq_tmul_of_hom {R P Q : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] {𝒫' : ZMod 2 → Submodule R P} {𝒬 : ZMod 2 → Submodule R Q}
    [DirectSum.Decomposition 𝒫'] [DirectSum.Decomposition 𝒬]
    [LieSuperalgebra R 𝒫'] [LieSuperalgebra R 𝒬]
    (actPQ : Action 𝒫' 𝒬) (actQP : Action 𝒬 𝒫')
    (κP : NonabelianTensor actPQ actQP →ₗ[R] P) (κQ : NonabelianTensor actPQ actQP →ₗ[R] Q)
    (hP : ∀ {i j : ZMod 2} {p : P} {q : Q}, p ∈ 𝒫' i → q ∈ 𝒬 j →
      actQP q p = -(Superalgebra.koszulSign i j • κP (tmul actPQ actQP p q)))
    (hQ : ∀ (p : P) (q : Q), actPQ p q = κQ (tmul actPQ actQP p q))
    (u v : NonabelianTensor actPQ actQP) :
    LieSuperalgebra.bracket (nonabelianTensorGrading actPQ actQP) u v =
      tmul actPQ actQP (κP u) (κQ v) := by
  let L := LieSuperalgebra.bracket (nonabelianTensorGrading actPQ actQP)
  let Rhs := LinearMap.compl₂ ((tmul actPQ actQP).comp κP) κQ
  change L u v = Rhs u v; suffices hEq : L = Rhs by rw [hEq]
  refine nonabelianTensor_linearMap_ext fun p q ↦ nonabelianTensor_linearMap_ext fun p' q' ↦ ?_
  have hhom : ∀ {i j : ZMod 2} {a : P} {b : Q}, a ∈ 𝒫' i → b ∈ 𝒬 j →
      L (tmul actPQ actQP a b) (tmul actPQ actQP p' q') =
        Rhs (tmul actPQ actQP a b) (tmul actPQ actQP p' q') := fun {i j a b} ha hb ↦ by
    change LieSuperalgebra.bracket _ (tmul _ _ a b) (tmul _ _ p' q') =
      tmul _ _ (κP (tmul _ _ a b)) (κQ (tmul _ _ p' q'))
    rw [bracket_tmul_of_mem actPQ actQP p' q' ha hb, hP ha hb, hQ p' q', map_neg,
      LinearMap.neg_apply, map_units_smul_ext (tmul actPQ actQP)]
    rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with h | h <;> simp [h]
  rw [← Superalgebra.proj_zero_add_proj_one 𝒫' p, ← Superalgebra.proj_zero_add_proj_one 𝒬 q]
  simp only [map_add, LinearMap.add_apply]
  rw [hhom (Superalgebra.proj_mem 𝒫' 0 p) (Superalgebra.proj_mem 𝒬 0 q),
    hhom (Superalgebra.proj_mem 𝒫' 0 p) (Superalgebra.proj_mem 𝒬 1 q),
    hhom (Superalgebra.proj_mem 𝒫' 1 p) (Superalgebra.proj_mem 𝒬 0 q),
    hhom (Superalgebra.proj_mem 𝒫' 1 p) (Superalgebra.proj_mem 𝒬 1 q)]

/-! ### 1. Square Submodule, Commutator Map, Exterior Square, and Schur Multiplier -/

section SquareAndExterior
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [LieSuperalgebra R ℳ]

/-- Generating set of `squareSubmodule ℳ` inside `M ⊗ M`, consisting of all Koszul-symmetrized
homogeneous pure tensors `m ⊗ m' + (-1)^{|m||m'|} m' ⊗ m` and even diagonal tensors `m₀ ⊗ m₀`. -/
noncomputable def squareGenSet : Set (NonabelianTensor (adjointAction ℳ) (adjointAction ℳ)) :=
  {z | ∃ (i j : ZMod 2) (m m' : M), m ∈ ℳ i ∧ m' ∈ ℳ j ∧
      z = tmul (adjointAction ℳ) (adjointAction ℳ) m m' +
        Superalgebra.koszulSign i j • tmul (adjointAction ℳ) (adjointAction ℳ) m' m} ∪
  {z | ∃ m₀ : M, m₀ ∈ ℳ 0 ∧ z = tmul (adjointAction ℳ) (adjointAction ℳ) m₀ m₀}

/-- The square submodule `M □ M` inside `M ⊗ M` generated by `m ⊗ m' + (-1)^{|m||m'|} m' ⊗ m`
for homogeneous `m, m'` and `m₀ ⊗ m₀` for even `m₀ ∈ ℳ 0`. -/
noncomputable def squareSubmodule :
    Submodule R (NonabelianTensor (adjointAction ℳ) (adjointAction ℳ)) :=
  Submodule.span R (squareGenSet ℳ)
theorem squareSubmodule_def : squareSubmodule ℳ = Submodule.span R
    ({z | ∃ (i j : ZMod 2) (m m' : M), m ∈ ℳ i ∧ m' ∈ ℳ j ∧
        z = tmul (adjointAction ℳ) (adjointAction ℳ) m m' +
          Superalgebra.koszulSign i j • tmul (adjointAction ℳ) (adjointAction ℳ) m' m} ∪
      {z | ∃ m₀ : M, m₀ ∈ ℳ 0 ∧ z = tmul (adjointAction ℳ) (adjointAction ℳ) m₀ m₀}) := by rfl
@[simp, grind =] theorem squareSubmodule_le_iff
    {T : Submodule R (NonabelianTensor (adjointAction ℳ) (adjointAction ℳ))} :
    squareSubmodule ℳ ≤ T ↔
      (∀ (i j : ZMod 2) (m m' : M), m ∈ ℳ i → m' ∈ ℳ j →
        tmul (adjointAction ℳ) (adjointAction ℳ) m m' +
          Superalgebra.koszulSign i j • tmul (adjointAction ℳ) (adjointAction ℳ) m' m ∈ T) ∧
      (∀ m₀ : M, m₀ ∈ ℳ 0 → tmul (adjointAction ℳ) (adjointAction ℳ) m₀ m₀ ∈ T) := by
  rw [squareSubmodule, squareGenSet, Submodule.span_le]
  refine ⟨fun h ↦ ⟨fun i j m m' hm hm' ↦ h (Or.inl ⟨i, j, m, m', hm, hm', rfl⟩),
      fun m₀ hm₀ ↦ h (Or.inr ⟨m₀, hm₀, rfl⟩)⟩, ?_⟩
  rintro ⟨h1, h2⟩ _ (⟨i, j, m, m', hm, hm', rfl⟩ | ⟨m₀, hm₀, rfl⟩)
  · exact h1 i j m m' hm hm'
  · exact h2 m₀ hm₀

/-- Every Koszul-symmetrized homogeneous pure tensor lies in `squareSubmodule ℳ`. -/
theorem tmul_add_swap_mem_squareSubmodule {i j : ZMod 2} {m m' : M}
    (hm : m ∈ ℳ i) (hm' : m' ∈ ℳ j) :
    tmul (adjointAction ℳ) (adjointAction ℳ) m m' +
      Superalgebra.koszulSign i j • tmul (adjointAction ℳ) (adjointAction ℳ) m' m ∈
      squareSubmodule ℳ := Submodule.subset_span (Or.inl ⟨i, j, m, m', hm, hm', rfl⟩)
/-- Every even diagonal tensor `m₀ ⊗ m₀` (`m₀ ∈ ℳ 0`) lies in `squareSubmodule ℳ`. -/
theorem tmul_self_mem_squareSubmodule {m₀ : M} (hm₀ : m₀ ∈ ℳ 0) :
    tmul (adjointAction ℳ) (adjointAction ℳ) m₀ m₀ ∈ squareSubmodule ℳ :=
  Submodule.subset_span (Or.inr ⟨m₀, hm₀, rfl⟩)

/-- `squareSubmodule ℳ` is a graded submodule of `M ⊗ M`. -/
theorem isGradedSubmodule_squareSubmodule :
    Superalgebra.IsGradedSubmodule
      (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ)) (squareSubmodule ℳ) := by
  refine isGradedSubmodule_span_of_hom_ext _ (squareGenSet ℳ) ?_
  rintro z (⟨i, j, m, m', hm, hm', rfl⟩ | ⟨m₀, hm₀, rfl⟩)
  · refine ⟨i + j, add_mem (tmul_mem_grading _ _ hm hm') ?_⟩
    rw [add_comm i j]; exact units_smul_mem_ext _ _ (tmul_mem_grading _ _ hm' hm)
  · exact ⟨0, by simpa using tmul_mem_grading (adjointAction ℳ) (adjointAction ℳ) hm₀ hm₀⟩

/-- Internal `DirectSum.Decomposition` on `squareSubmodule ℳ`. -/
noncomputable instance instDecompositionSquareSubmodule :
    DirectSum.Decomposition
      (Superalgebra.subGrading (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ))
        (squareSubmodule ℳ)) :=
  Superalgebra.decompositionSubGrading _ (isGradedSubmodule_squareSubmodule ℳ)

/-- The Lie superbracket `LieSuperalgebra.bracket ℳ` is a Lie superpairing for the adjoint action
of `(M, ℳ)` on itself. -/
theorem isLieSuperpairing_bracket :
    IsLieSuperpairing (adjointAction ℳ) (adjointAction ℳ) ℳ (LieSuperalgebra.bracket ℳ) := by
  refine ⟨fun {_ _ _ _} hm hn ↦ LieSuperalgebra.bracket_mem_grading hm hn,
    fun {_ _ _ _} n hm hm' ↦ LieSuperalgebra.bracket_bracket_left ℳ n hm hm',
    fun {i j j' m n n'} hm hn hn' ↦ ?_, fun {i j m n} m' n' hm hn ↦ ?_⟩
  · have hjac := LieSuperalgebra.bracket_jacobi n' hm hn
    have h1 : LieSuperalgebra.bracket ℳ (LieSuperalgebra.bracket ℳ m n) n' =
        -(Superalgebra.koszulSign i j •
          LieSuperalgebra.bracket ℳ (LieSuperalgebra.bracket ℳ n m) n') := by
      rw [LieSuperalgebra.bracket_skew hm hn, map_neg, LinearMap.neg_apply,
        map_units_smul_ext (LieSuperalgebra.bracket ℳ)]
      rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with h | h <;> simp [h]
    have h2 : Superalgebra.koszulSign i j •
          LieSuperalgebra.bracket ℳ n (LieSuperalgebra.bracket ℳ m n') =
        Superalgebra.koszulSign j' (i + j) •
          LieSuperalgebra.bracket ℳ (LieSuperalgebra.bracket ℳ n' m) n := by
      have hmn' := LieSuperalgebra.bracket_mem_grading hm hn'
      rw [LieSuperalgebra.bracket_skew hn hmn', LieSuperalgebra.bracket_skew hm hn',
        map_neg, LinearMap.neg_apply, map_units_smul_ext (LieSuperalgebra.bracket ℳ),
        units_smul_linearMap_apply_ext, smul_neg, smul_neg, smul_neg, neg_neg, smul_smul, smul_smul]
      congr 1
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
        rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl <;>
        rcases Superalgebra.eq_zero_or_eq_one j' with rfl | rfl <;> decide
    rw [hjac, h1, h2]
    change -(Superalgebra.koszulSign i j •
        LieSuperalgebra.bracket ℳ (LieSuperalgebra.bracket ℳ n m) n') +
      Superalgebra.koszulSign j' (i + j) •
        LieSuperalgebra.bracket ℳ (LieSuperalgebra.bracket ℳ n' m) n =
      Superalgebra.koszulSign j' (i + j) •
        LieSuperalgebra.bracket ℳ (LieSuperalgebra.bracket ℳ n' m) n -
      Superalgebra.koszulSign i j •
        LieSuperalgebra.bracket ℳ (LieSuperalgebra.bracket ℳ n m) n'
    abel
  · simp only [adjointAction_apply]
    rw [LieSuperalgebra.bracket_skew hn hm, map_neg, LinearMap.neg_apply,
      Superalgebra.koszulSign_comm j i]
    rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with h | h <;> simp [h]

/-- Canonical commutator homomorphism `κ : M ⊗ M → M` sending `m ⊗ m' ↦ [m, m']`. -/
noncomputable def commutatorTensorHom :
    Hom (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ)) ℳ :=
  nonabelianTensorLift (isLieSuperpairing_bracket ℳ)
theorem commutatorTensorHom_def :
    commutatorTensorHom ℳ = nonabelianTensorLift (isLieSuperpairing_bracket ℳ) := by rfl
@[simp, grind =] theorem commutatorTensorHom_tmul (m m' : M) :
    commutatorTensorHom ℳ (tmul (adjointAction ℳ) (adjointAction ℳ) m m') =
      LieSuperalgebra.bracket ℳ m m' :=
  nonabelianTensorLift_tmul (isLieSuperpairing_bracket ℳ) m m'

/-- The range of `commutatorTensorHom ℳ` is the derived submodule `[M, M]`. -/
theorem range_commutatorTensorHom :
    (commutatorTensorHom ℳ).range = LieSuperalgebra.derivedSubmodule ℳ := by
  refine le_antisymm ?_ ((LieSuperalgebra.derivedSubmodule_le_iff ℳ).mpr fun m m' ↦
    ⟨tmul (adjointAction ℳ) (adjointAction ℳ) m m', commutatorTensorHom_tmul ℳ m m'⟩)
  change LinearMap.range (commutatorTensorHom ℳ).toLinearMap ≤ _
  rw [LinearMap.range_le_iff_comap, eq_top_iff,
    ← nonabelianTensor_span_tmul (adjointAction ℳ) (adjointAction ℳ), Submodule.span_le]
  rintro _ ⟨m, m', rfl⟩
  change commutatorTensorHom ℳ (tmul (adjointAction ℳ) (adjointAction ℳ) m m') ∈
    LieSuperalgebra.derivedSubmodule ℳ
  rw [commutatorTensorHom_tmul]; exact LieSuperalgebra.bracket_mem_derivedSubmodule ℳ m m'

/-- In `M ⊗ M`, the bracket `[x, y]` equals `κ(x) ⊗ κ(y)` for all `x, y : M ⊗ M`. -/
theorem bracket_nonabelianTensor_eq_tmul_commutator
    (x y : NonabelianTensor (adjointAction ℳ) (adjointAction ℳ)) :
    LieSuperalgebra.bracket (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ)) x y =
      tmul (adjointAction ℳ) (adjointAction ℳ)
        (commutatorTensorHom ℳ x) (commutatorTensorHom ℳ y) :=
  bracket_eq_tmul_of_hom (adjointAction ℳ) (adjointAction ℳ)
    (commutatorTensorHom ℳ).toLinearMap (commutatorTensorHom ℳ).toLinearMap
    (fun {i j _ _} ha hb ↦ by
      rw [Hom.toLinearMap_apply, commutatorTensorHom_tmul, adjointAction_apply,
        LieSuperalgebra.bracket_skew hb ha, Superalgebra.koszulSign_comm j i])
    (fun _ _ ↦ by rw [Hom.toLinearMap_apply, commutatorTensorHom_tmul, adjointAction_apply]) x y

/-- Every element in `ker (commutatorTensorHom ℳ)` is central in `M ⊗ M`. -/
theorem ker_commutatorTensorHom_le_center :
    (commutatorTensorHom ℳ).ker ≤
      LieSuperalgebra.centerSubmodule
        (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ)) := fun x hx ↦
  (LieSuperalgebra.mem_centerSubmodule_iff _).mpr fun y ↦ by
    rw [bracket_nonabelianTensor_eq_tmul_commutator, Hom.mem_ker.mp hx, map_zero,
      LinearMap.zero_apply]

/-- When `2` is invertible in `R`, `M □ M` lies in `ker (commutatorTensorHom ℳ)`. -/
theorem squareSubmodule_le_ker_commutatorTensorHom [Invertible (2 : R)] :
    squareSubmodule ℳ ≤ (commutatorTensorHom ℳ).ker := by
  rw [squareSubmodule_le_iff]
  refine ⟨fun i j m m' hm hm' ↦ ?_, fun m₀ hm₀ ↦ ?_⟩
  · rw [Hom.mem_ker, map_add, map_units_smul_ext (commutatorTensorHom ℳ),
      commutatorTensorHom_tmul, commutatorTensorHom_tmul,
      LieSuperalgebra.bracket_swap ℳ hm hm', add_neg_cancel]
  · rw [Hom.mem_ker, commutatorTensorHom_tmul]
    exact LieSuperalgebra.bracket_self_eq_zero_of_mem_zero ℳ hm₀

/-- When `2` is invertible in `R`, `M □ M` is contained in the center of `M ⊗ M`. -/
theorem squareSubmodule_le_center [Invertible (2 : R)] :
    squareSubmodule ℳ ≤
      LieSuperalgebra.centerSubmodule
        (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ)) :=
  (squareSubmodule_le_ker_commutatorTensorHom ℳ).trans (ker_commutatorTensorHom_le_center ℳ)
/-- When `2` is invertible in `R`, `M □ M` is a graded ideal of `M ⊗ M` (and is central). -/
theorem isGradedIdeal_squareSubmodule [Invertible (2 : R)] :
    IsGradedIdeal (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ))
      (squareSubmodule ℳ) :=
  ⟨isGradedSubmodule_squareSubmodule ℳ, fun x hx y ↦ by
    rw [(LieSuperalgebra.mem_centerSubmodule_iff _).mp (squareSubmodule_le_center ℳ hx) y]
    exact zero_mem _⟩

/-- The non-abelian exterior square `M ∧ M := (M ⊗ M) ⧸ (M □ M)` of a Lie superalgebra `(M, ℳ)`. -/
abbrev ExteriorSquare : Type _ :=
  NonabelianTensor (adjointAction ℳ) (adjointAction ℳ) ⧸ squareSubmodule ℳ
/-- Induced `ZMod 2`-grading on `ExteriorSquare ℳ`. -/
@[expose] noncomputable def exteriorSquareGrading : ZMod 2 → Submodule R (ExteriorSquare ℳ) :=
  quotGrading (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ)) (squareSubmodule ℳ)
theorem exteriorSquareGrading_def : exteriorSquareGrading ℳ =
    quotGrading (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ))
      (squareSubmodule ℳ) := rfl
/-- Internal `DirectSum.Decomposition` on `ExteriorSquare ℳ`. -/
noncomputable instance instDecompositionExteriorSquareGrading :
    DirectSum.Decomposition (exteriorSquareGrading ℳ) :=
  decompositionQuotGrading (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ))
    (isGradedSubmodule_squareSubmodule ℳ)
/-- Quotient Lie superalgebra structure on `ExteriorSquare ℳ` when `2` is invertible in `R`. -/
noncomputable instance instLieSuperalgebraExteriorSquare [Invertible (2 : R)] :
    LieSuperalgebra R (exteriorSquareGrading ℳ) :=
  quotLieSuperalgebra (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ))
    (isGradedIdeal_squareSubmodule ℳ)

/-- Canonical surjective Lie superalgebra homomorphism `π : M ⊗ M → M ∧ M`. -/
noncomputable def mkExteriorHom [Invertible (2 : R)] :
    Hom (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ)) (exteriorSquareGrading ℳ) :=
  mkQHom (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ))
    (isGradedIdeal_squareSubmodule ℳ)
theorem mkExteriorHom_def [Invertible (2 : R)] : mkExteriorHom ℳ =
    mkQHom (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ))
      (isGradedIdeal_squareSubmodule ℳ) := by rfl
@[simp, grind =] theorem mkExteriorHom_apply [Invertible (2 : R)]
    (x : NonabelianTensor (adjointAction ℳ) (adjointAction ℳ)) :
    mkExteriorHom ℳ x = (squareSubmodule ℳ).mkQ x := by rfl
theorem mkExteriorHom_surjective [Invertible (2 : R)] :
    Function.Surjective (mkExteriorHom ℳ) := mkQHom_surjective _ (isGradedIdeal_squareSubmodule ℳ)
@[simp, grind =] theorem ker_mkExteriorHom [Invertible (2 : R)] :
    (mkExteriorHom ℳ).ker = squareSubmodule ℳ := Submodule.ker_mkQ (squareSubmodule ℳ)

/-- Canonical wedge pairing `(m, m') ↦ m ∧ m' = π(m ⊗ m')` into `ExteriorSquare ℳ`. -/
noncomputable def wedge [Invertible (2 : R)] : M →ₗ[R] M →ₗ[R] ExteriorSquare ℳ :=
  LinearMap.mk₂ R
    (fun m m' ↦ mkExteriorHom ℳ (tmul (adjointAction ℳ) (adjointAction ℳ) m m'))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
@[simp, grind =] theorem wedge_apply [Invertible (2 : R)] (m m' : M) :
    wedge ℳ m m' = mkExteriorHom ℳ (tmul (adjointAction ℳ) (adjointAction ℳ) m m') := by rfl
/-- Koszul skew-symmetry `m ∧ m' = -(-1)^{|m||m'|} (m' ∧ m)` in `M ∧ M`. -/
theorem wedge_skew_of_mem [Invertible (2 : R)] {i j : ZMod 2} {m m' : M}
    (hm : m ∈ ℳ i) (hm' : m' ∈ ℳ j) :
    wedge ℳ m m' = -(Superalgebra.koszulSign i j • wedge ℳ m' m) := by
  have h0 : mkExteriorHom ℳ
      (tmul (adjointAction ℳ) (adjointAction ℳ) m m' +
        Superalgebra.koszulSign i j • tmul (adjointAction ℳ) (adjointAction ℳ) m' m) = 0 := by
    rw [mkExteriorHom_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact tmul_add_swap_mem_squareSubmodule ℳ hm hm'
  rw [map_add, map_units_smul_ext (mkExteriorHom ℳ)] at h0
  exact eq_neg_of_add_eq_zero_left h0
/-- Vanishing `m₀ ∧ m₀ = 0` on even elements `m₀ ∈ ℳ 0`. -/
@[grind =] theorem wedge_self_of_mem_zero [Invertible (2 : R)] {m₀ : M} (hm₀ : m₀ ∈ ℳ 0) :
    wedge ℳ m₀ m₀ = 0 := by
  rw [wedge_apply, mkExteriorHom_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact tmul_self_mem_squareSubmodule ℳ hm₀

/-- Commutator homomorphism `κ' : M ∧ M → M` induced by `commutatorTensorHom ℳ` when `2` is
invertible. -/
noncomputable def commutatorExteriorHom [Invertible (2 : R)] : Hom (exteriorSquareGrading ℳ) ℳ :=
  liftQHom (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ))
    (isGradedIdeal_squareSubmodule ℳ) (commutatorTensorHom ℳ)
    (squareSubmodule_le_ker_commutatorTensorHom ℳ)
theorem commutatorExteriorHom_def [Invertible (2 : R)] : commutatorExteriorHom ℳ =
    liftQHom (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ))
      (isGradedIdeal_squareSubmodule ℳ) (commutatorTensorHom ℳ)
      (squareSubmodule_le_ker_commutatorTensorHom ℳ) := by rfl
@[grind =] theorem commutatorExteriorHom_mkExterior [Invertible (2 : R)]
    (x : NonabelianTensor (adjointAction ℳ) (adjointAction ℳ)) :
    commutatorExteriorHom ℳ (mkExteriorHom ℳ x) = commutatorTensorHom ℳ x :=
  liftQHom_mkQHom _ (isGradedIdeal_squareSubmodule ℳ) (commutatorTensorHom ℳ) _ x
@[grind =] theorem commutatorExteriorHom_wedge [Invertible (2 : R)] (m m' : M) :
    commutatorExteriorHom ℳ (wedge ℳ m m') = LieSuperalgebra.bracket ℳ m m' := by
  rw [wedge_apply, commutatorExteriorHom_mkExterior, commutatorTensorHom_tmul]
/-- The range of `commutatorExteriorHom ℳ` equals the derived submodule `[M, M]`. -/
theorem range_commutatorExteriorHom [Invertible (2 : R)] :
    (commutatorExteriorHom ℳ).range = LieSuperalgebra.derivedSubmodule ℳ := by
  rw [← range_commutatorTensorHom ℳ]; ext y; simp only [Hom.mem_range]
  exact ⟨fun ⟨q, hq⟩ ↦ let ⟨x, hx⟩ := mkExteriorHom_surjective ℳ q
      ⟨x, (commutatorExteriorHom_mkExterior ℳ x).symm.trans (hx ▸ hq)⟩,
    fun ⟨x, hx⟩ ↦ ⟨mkExteriorHom ℳ x, (commutatorExteriorHom_mkExterior ℳ x).trans hx⟩⟩

/-- The Schur multiplier `ℳ(M) := ker (κ' : M ∧ M → M)` of a Lie superalgebra `(M, ℳ)` when `2`
is invertible in `R`. -/
abbrev SchurMultiplier [Invertible (2 : R)] : Type _ := ↥(commutatorExteriorHom ℳ).ker
/-- Induced `ZMod 2`-grading on `SchurMultiplier ℳ`. -/
@[expose] noncomputable def schurMultiplierGrading [Invertible (2 : R)] :
    ZMod 2 → Submodule R (SchurMultiplier ℳ) :=
  Superalgebra.subGrading (exteriorSquareGrading ℳ) (commutatorExteriorHom ℳ).ker
theorem schurMultiplierGrading_def [Invertible (2 : R)] : schurMultiplierGrading ℳ =
    Superalgebra.subGrading (exteriorSquareGrading ℳ) (commutatorExteriorHom ℳ).ker := rfl
/-- Internal `DirectSum.Decomposition` on `SchurMultiplier ℳ`. -/
noncomputable instance instDecompositionSchurMultiplierGrading [Invertible (2 : R)] :
    DirectSum.Decomposition (schurMultiplierGrading ℳ) :=
  Superalgebra.decompositionSubGrading (exteriorSquareGrading ℳ)
    ((commutatorExteriorHom ℳ).isGradedIdeal_ker).1

/-- The Schur multiplier `ker (commutatorExteriorHom ℳ)` is contained in the center of `M ∧ M`. -/
theorem ker_commutatorExteriorHom_le_center [Invertible (2 : R)] :
    (commutatorExteriorHom ℳ).ker ≤ LieSuperalgebra.centerSubmodule (exteriorSquareGrading ℳ) := by
  intro q hq; rw [LieSuperalgebra.mem_centerSubmodule_iff]; intro q'
  obtain ⟨x, rfl⟩ := mkExteriorHom_surjective ℳ q
  obtain ⟨y, rfl⟩ := mkExteriorHom_surjective ℳ q'
  have hx : commutatorTensorHom ℳ x = 0 := by
    rw [← commutatorExteriorHom_mkExterior ℳ x]; exact Hom.mem_ker.mp hq
  rw [← (mkExteriorHom ℳ).map_bracket, bracket_nonabelianTensor_eq_tmul_commutator, hx,
    map_zero, LinearMap.zero_apply, map_zero]
/-- `SchurMultiplier ℳ` inherits a central abelian Lie superalgebra structure from `M ∧ M`. -/
noncomputable instance instLieSuperalgebraSchurMultiplier [Invertible (2 : R)] :
    LieSuperalgebra R (schurMultiplierGrading ℳ) :=
  LieSuperalgebra.subalgebra (exteriorSquareGrading ℳ)
    ((commutatorExteriorHom ℳ).isGradedIdeal_ker).1
    fun x hx y _ ↦ ((commutatorExteriorHom ℳ).isGradedIdeal_ker).2 x hx y
/-- The Schur multiplier `ℳ(M)` is an abelian Lie superalgebra. -/
theorem isAbelian_schurMultiplier [Invertible (2 : R)] :
    IsAbelian (schurMultiplierGrading ℳ) := fun x y ↦ Subtype.ext <|
  (LieSuperalgebra.mem_centerSubmodule_iff _).mp (ker_commutatorExteriorHom_le_center ℳ x.2) y.1

end SquareAndExterior

section TensorFinrank
variable {F M N : Type*} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]

/-- Any non-abelian tensor product of finite-dimensional Lie superalgebras over a field is
finite-dimensional. -/
theorem finiteDimensional_nonabelianTensor
    {ℳ : ZMod 2 → Submodule F M} {𝒩 : ZMod 2 → Submodule F N}
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    [LieSuperalgebra F ℳ] [LieSuperalgebra F 𝒩] [FiniteDimensional F M] [FiniteDimensional F N]
    (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ) :
    FiniteDimensional F (NonabelianTensor actMN actNM) := by
  let f := TensorProduct.lift (tmul actMN actNM)
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← nonabelianTensor_span_tmul actMN actNM,
      Submodule.span_le]
    rintro _ ⟨m, n, rfl⟩; exact ⟨m ⊗ₜ[F] n, TensorProduct.lift.tmul m n⟩
  have _ : FiniteDimensional F (TensorProduct F M N) :=
    Module.Finite.of_basis ((Module.finBasis F M).tensorProduct (Module.finBasis F N))
  exact Module.Finite.of_surjective f hsurj

/-- Graded rank-nullity decomposition of `M ⊗ M` into `M □ M`, `ℳ(M)`, and `[M, M]` in each
parity `i : ZMod 2`. -/
theorem finrank_nonabelianTensor_eq_square_add_multiplier_add_derived
    (ℳ : ZMod 2 → Submodule F M) [DirectSum.Decomposition ℳ] [LieSuperalgebra F ℳ]
    [FiniteDimensional F M] (h2 : (2 : F) ≠ 0) (i : ZMod 2) :
    let _ := invertibleOfNonzero h2
    Module.finrank F ↥(nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ) i) =
      Module.finrank F ↥(Superalgebra.subGrading
          (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ)) (squareSubmodule ℳ) i) +
        Module.finrank F ↥(schurMultiplierGrading ℳ i) +
        Module.finrank F ↥(Superalgebra.subGrading ℳ (LieSuperalgebra.derivedSubmodule ℳ) i) := by
  let _ := invertibleOfNonzero h2
  have _ : FiniteDimensional F (NonabelianTensor (adjointAction ℳ) (adjointAction ℳ)) :=
    finiteDimensional_nonabelianTensor (adjointAction ℳ) (adjointAction ℳ)
  have _ : FiniteDimensional F (ExteriorSquare ℳ) :=
    Module.Finite.of_surjective (mkExteriorHom ℳ).toLinearMap (mkExteriorHom_surjective ℳ)
  have h1 := finrank_subGrading_add_finrank_quotGrading
    (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ))
    (isGradedSubmodule_squareSubmodule ℳ) i
  let κD := (commutatorExteriorHom ℳ).toLinearMap.codRestrict (LieSuperalgebra.derivedSubmodule ℳ)
    fun q ↦ range_commutatorExteriorHom ℳ ▸ ⟨q, rfl⟩
  let κi := (κD.comp (exteriorSquareGrading ℳ i).subtype).codRestrict
    (Superalgebra.subGrading ℳ (LieSuperalgebra.derivedSubmodule ℳ) i) fun x ↦
      Superalgebra.mem_subGrading_iff.mpr ((commutatorExteriorHom ℳ).map_mem x.2)
  have hκi_surj : Function.Surjective κi := by
    rintro ⟨⟨y, hyD⟩, hyi⟩
    obtain ⟨q, hqy⟩ := Hom.mem_range.mp ((range_commutatorExteriorHom ℳ).symm ▸ hyD)
    refine ⟨⟨Superalgebra.proj (exteriorSquareGrading ℳ) i q,
      Superalgebra.proj_mem _ i q⟩, Subtype.ext (Subtype.ext ?_)⟩
    change commutatorExteriorHom ℳ (Superalgebra.proj (exteriorSquareGrading ℳ) i q) = y
    rw [← (commutatorExteriorHom ℳ).proj_apply, hqy,
      Superalgebra.proj_of_mem_same ℳ (Superalgebra.mem_subGrading_iff.mp hyi)]
  have hker_eq : LinearMap.ker κi ≃ₗ[F] ↥(schurMultiplierGrading ℳ i) :=
    { toFun := fun x ↦ ⟨⟨x.1.1, Hom.mem_ker.mpr <| by
        have hx2 : κi x.1 = 0 := LinearMap.mem_ker.mp x.2
        exact congrArg
          (fun z : ↥(Superalgebra.subGrading ℳ (LieSuperalgebra.derivedSubmodule ℳ) i) ↦
            (z.1 : M)) hx2⟩, x.1.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨⟨y.1.1, y.2⟩, LinearMap.mem_ker.mpr <| Subtype.ext <| Subtype.ext <|
        Hom.mem_ker.mp y.1.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have h2_rn := LinearMap.finrank_range_add_finrank_ker κi
  rw [LinearMap.range_eq_top.mpr hκi_surj, finrank_top, hker_eq.finrank_eq] at h2_rn
  have h1' : Module.finrank F ↥(nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ) i) =
      Module.finrank F ↥(Superalgebra.subGrading
        (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ)) (squareSubmodule ℳ) i) +
      Module.finrank F ↥(exteriorSquareGrading ℳ i) := h1.symm
  rw [h1', ← h2_rn]; omega

end TensorFinrank

/-! ### 2. Ideal Square Submodule `I □ J` and Ideal Exterior Product `I ∧ J` -/

section IdealExterior
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [LieSuperalgebra R ℳ]

/-- Generating set of `idealSquareSubmodule ℳ hI hJ` (`I □ J`) inside `I ⊗ J`. -/
noncomputable def idealSquareGenSet {I J : Submodule R M}
    (hI : IsGradedIdeal ℳ I) (hJ : IsGradedIdeal ℳ J) :
    let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
    let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
    Set (NonabelianTensor (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)) :=
  let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
  let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
  {z | ∃ (i j : ZMod 2) (x y : M) (hx : x ∈ I ⊓ J) (hy : y ∈ I ⊓ J), x ∈ ℳ i ∧ y ∈ ℳ j ∧
      z = tmul (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)
          ⟨x, (Submodule.mem_inf.mp hx).1⟩ ⟨y, (Submodule.mem_inf.mp hy).2⟩ +
        Superalgebra.koszulSign i j • tmul (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)
          ⟨y, (Submodule.mem_inf.mp hy).1⟩ ⟨x, (Submodule.mem_inf.mp hx).2⟩} ∪
  {z | ∃ (x₀ : M) (hx₀ : x₀ ∈ I ⊓ J), x₀ ∈ ℳ 0 ∧
      z = tmul (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)
          ⟨x₀, (Submodule.mem_inf.mp hx₀).1⟩ ⟨x₀, (Submodule.mem_inf.mp hx₀).2⟩}
/-- The ideal square submodule `I □ J` inside `I ⊗ J` for two graded ideals `I, J` of `(M, ℳ)`. -/
noncomputable def idealSquareSubmodule {I J : Submodule R M}
    (hI : IsGradedIdeal ℳ I) (hJ : IsGradedIdeal ℳ J) :
    let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
    let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
    Submodule R (NonabelianTensor (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)) :=
  let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
  let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
  Submodule.span R (idealSquareGenSet ℳ hI hJ)

/-- Characterization of `idealSquareSubmodule ℳ hI hJ ≤ T`. -/
theorem idealSquareSubmodule_le_iff {I J : Submodule R M}
    (hI : IsGradedIdeal ℳ I) (hJ : IsGradedIdeal ℳ J) :
    let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
    let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
    ∀ {T : Submodule R (NonabelianTensor (idealAction ℳ hI hJ) (idealAction ℳ hJ hI))},
    idealSquareSubmodule ℳ hI hJ ≤ T ↔
      (∀ (i j : ZMod 2) (x y : M) (hx : x ∈ I ⊓ J) (hy : y ∈ I ⊓ J), x ∈ ℳ i → y ∈ ℳ j →
        tmul (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)
            ⟨x, (Submodule.mem_inf.mp hx).1⟩ ⟨y, (Submodule.mem_inf.mp hy).2⟩ +
          Superalgebra.koszulSign i j • tmul (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)
            ⟨y, (Submodule.mem_inf.mp hy).1⟩ ⟨x, (Submodule.mem_inf.mp hx).2⟩ ∈ T) ∧
      (∀ (x₀ : M) (hx₀ : x₀ ∈ I ⊓ J), x₀ ∈ ℳ 0 →
        tmul (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)
            ⟨x₀, (Submodule.mem_inf.mp hx₀).1⟩ ⟨x₀, (Submodule.mem_inf.mp hx₀).2⟩ ∈ T) := by
  let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
  let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
  intro _ _ _ _ T
  rw [idealSquareSubmodule, idealSquareGenSet, Submodule.span_le]
  refine ⟨fun h ↦ ⟨fun i j x y hx hy hxi hyj ↦ h (Or.inl ⟨i, j, x, y, hx, hy, hxi, hyj, rfl⟩),
      fun x₀ hx₀ hx₀0 ↦ h (Or.inr ⟨x₀, hx₀, hx₀0, rfl⟩)⟩, ?_⟩
  rintro ⟨h1, h2⟩ _ (⟨i, j, x, y, hx, hy, hxi, hyj, rfl⟩ | ⟨x₀, hx₀, hx₀0, rfl⟩)
  · exact h1 i j x y hx hy hxi hyj
  · exact h2 x₀ hx₀ hx₀0

/-- Every Koszul-symmetrized homogeneous pure tensor in `I ⊓ J` lies in `I □ J`. -/
theorem tmul_add_swap_mem_idealSquareSubmodule {I J : Submodule R M}
    (hI : IsGradedIdeal ℳ I) (hJ : IsGradedIdeal ℳ J)
    {i j : ZMod 2} {x y : M} (hx : x ∈ I ⊓ J) (hy : y ∈ I ⊓ J) (hxi : x ∈ ℳ i) (hyj : y ∈ ℳ j) :
    let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
    let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
    tmul (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)
        ⟨x, (Submodule.mem_inf.mp hx).1⟩ ⟨y, (Submodule.mem_inf.mp hy).2⟩ +
      Superalgebra.koszulSign i j • tmul (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)
        ⟨y, (Submodule.mem_inf.mp hy).1⟩ ⟨x, (Submodule.mem_inf.mp hx).2⟩ ∈
      idealSquareSubmodule ℳ hI hJ := by
  let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
  let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
  exact Submodule.subset_span (Or.inl ⟨i, j, x, y, hx, hy, hxi, hyj, rfl⟩)

/-- Every even diagonal tensor `x₀ ⊗ x₀` (`x₀ ∈ I ⊓ J`, `x₀ ∈ ℳ 0`) lies in `I □ J`. -/
theorem tmul_self_mem_idealSquareSubmodule {I J : Submodule R M}
    (hI : IsGradedIdeal ℳ I) (hJ : IsGradedIdeal ℳ J)
    {x₀ : M} (hx₀ : x₀ ∈ I ⊓ J) (hx₀0 : x₀ ∈ ℳ 0) :
    let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
    let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
    tmul (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)
        ⟨x₀, (Submodule.mem_inf.mp hx₀).1⟩ ⟨x₀, (Submodule.mem_inf.mp hx₀).2⟩ ∈
      idealSquareSubmodule ℳ hI hJ := by
  let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
  let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
  exact Submodule.subset_span (Or.inr ⟨x₀, hx₀, hx₀0, rfl⟩)

/-- `idealSquareSubmodule ℳ hI hJ` is a graded submodule of `I ⊗ J`. -/
theorem isGradedSubmodule_idealSquareSubmodule {I J : Submodule R M}
    (hI : IsGradedIdeal ℳ I) (hJ : IsGradedIdeal ℳ J) :
    let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
    let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
    Superalgebra.IsGradedSubmodule
      (nonabelianTensorGrading (idealAction ℳ hI hJ) (idealAction ℳ hJ hI))
      (idealSquareSubmodule ℳ hI hJ) := by
  let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
  let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
  refine isGradedSubmodule_span_of_hom_ext _ (idealSquareGenSet ℳ hI hJ) ?_
  rintro z (⟨i, j, x, y, hx, hy, hxi, hyj, rfl⟩ | ⟨x₀, hx₀, hx₀0, rfl⟩)
  · refine ⟨i + j, add_mem (tmul_mem_grading _ _ (Superalgebra.mem_subGrading_iff.mpr hxi)
      (Superalgebra.mem_subGrading_iff.mpr hyj)) ?_⟩
    rw [add_comm i j]; exact units_smul_mem_ext _ _ (tmul_mem_grading _ _
      (Superalgebra.mem_subGrading_iff.mpr hyj) (Superalgebra.mem_subGrading_iff.mpr hxi))
  · refine ⟨0, ?_⟩
    have hm := tmul_mem_grading (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)
      (m := (⟨x₀, (Submodule.mem_inf.mp hx₀).1⟩ : ↥I))
      (n := (⟨x₀, (Submodule.mem_inf.mp hx₀).2⟩ : ↥J))
      (Superalgebra.mem_subGrading_iff.mpr hx₀0) (Superalgebra.mem_subGrading_iff.mpr hx₀0)
    rwa [add_zero] at hm

/-- Commutator pairing `(x, y) ↦ [x, y]` from `I × J` to `M` is a Lie superpairing. -/
theorem isLieSuperpairing_idealBracket {I J : Submodule R M}
    (hI : IsGradedIdeal ℳ I) (hJ : IsGradedIdeal ℳ J) :
    let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
    let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
    IsLieSuperpairing (idealAction ℳ hI hJ) (idealAction ℳ hJ hI) ℳ
      (LinearMap.compl₂ ((LieSuperalgebra.bracket ℳ).comp I.subtype) J.subtype) := by
  let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
  let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
  have hP := isLieSuperpairing_bracket ℳ
  refine ⟨fun {_ _ _ _} hx hy ↦ hP.1 (Superalgebra.mem_subGrading_iff.mp hx)
      (Superalgebra.mem_subGrading_iff.mp hy),
    fun {_ _ _ _} y hx hx' ↦ by
      simpa [coe_idealLieSuperalgebra_bracket, coe_idealAction_apply] using
        hP.2.1 y.1 (Superalgebra.mem_subGrading_iff.mp hx) (Superalgebra.mem_subGrading_iff.mp hx'),
    fun {_ _ _ _ _ _} hx hy hy' ↦ by
      simpa [coe_idealLieSuperalgebra_bracket, coe_idealAction_apply] using
        hP.2.2.1 (Superalgebra.mem_subGrading_iff.mp hx) (Superalgebra.mem_subGrading_iff.mp hy)
          (Superalgebra.mem_subGrading_iff.mp hy'),
    fun {_ _ _ _} x' y' hx hy ↦ by
      simpa [coe_idealAction_apply] using
        hP.2.2.2 x'.1 y'.1 (Superalgebra.mem_subGrading_iff.mp hx)
          (Superalgebra.mem_subGrading_iff.mp hy)⟩

/-- Commutator homomorphism `κ_{I,J} : I ⊗ J → M` sending `x ⊗ y ↦ [x, y]`. -/
noncomputable def commutatorIdealTensorHom {I J : Submodule R M}
    (hI : IsGradedIdeal ℳ I) (hJ : IsGradedIdeal ℳ J) :
    let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
    let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
    Hom (nonabelianTensorGrading (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)) ℳ :=
  let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
  let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
  nonabelianTensorLift (isLieSuperpairing_idealBracket ℳ hI hJ)
theorem commutatorIdealTensorHom_tmul {I J : Submodule R M}
    (hI : IsGradedIdeal ℳ I) (hJ : IsGradedIdeal ℳ J) (x : ↥I) (y : ↥J) :
    let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
    let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
    commutatorIdealTensorHom ℳ hI hJ (tmul (idealAction ℳ hI hJ) (idealAction ℳ hJ hI) x y) =
      LieSuperalgebra.bracket ℳ x.1 y.1 := by
  let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
  let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
  exact nonabelianTensorLift_tmul (isLieSuperpairing_idealBracket ℳ hI hJ) x y

private lemma ker_commutatorIdealTensorHom_le_center {I J : Submodule R M}
    (hI : IsGradedIdeal ℳ I) (hJ : IsGradedIdeal ℳ J) :
    let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
    let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
    (commutatorIdealTensorHom ℳ hI hJ).ker ≤
      LieSuperalgebra.centerSubmodule
        (nonabelianTensorGrading (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)) := by
  let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
  let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
  have hle_I : ∀ u, commutatorIdealTensorHom ℳ hI hJ u ∈ I := fun u ↦ by
    have hle : LinearMap.range (commutatorIdealTensorHom ℳ hI hJ).toLinearMap ≤ I := by
      rw [LinearMap.range_le_iff_comap, eq_top_iff,
        ← nonabelianTensor_span_tmul (idealAction ℳ hI hJ) (idealAction ℳ hJ hI), Submodule.span_le]
      rintro _ ⟨x, y, rfl⟩; change commutatorIdealTensorHom ℳ hI hJ _ ∈ I
      rw [commutatorIdealTensorHom_tmul]; exact hI.2 x.1 x.2 y.1
    exact hle ⟨u, rfl⟩
  have hle_J : ∀ v, commutatorIdealTensorHom ℳ hI hJ v ∈ J := fun v ↦ by
    have hle : LinearMap.range (commutatorIdealTensorHom ℳ hI hJ).toLinearMap ≤ J := by
      rw [LinearMap.range_le_iff_comap, eq_top_iff,
        ← nonabelianTensor_span_tmul (idealAction ℳ hI hJ) (idealAction ℳ hJ hI), Submodule.span_le]
      rintro _ ⟨x, y, rfl⟩; change commutatorIdealTensorHom ℳ hI hJ _ ∈ J
      rw [commutatorIdealTensorHom_tmul]; exact hJ.bracket_mem_right ℳ x.1 y.2
    exact hle ⟨v, rfl⟩
  let κI := (commutatorIdealTensorHom ℳ hI hJ).toLinearMap.codRestrict I hle_I
  let κJ := (commutatorIdealTensorHom ℳ hI hJ).toLinearMap.codRestrict J hle_J
  change (commutatorIdealTensorHom ℳ hI hJ).ker ≤ _
  intro u hu; rw [LieSuperalgebra.mem_centerSubmodule_iff]; intro v
  rw [bracket_eq_tmul_of_hom (idealAction ℳ hI hJ) (idealAction ℳ hJ hI) κI κJ
    (fun {i j _ _} ha hb ↦ Subtype.ext <| by
      rw [Submodule.coe_neg, coe_units_smul_ext, coe_idealAction_apply, LinearMap.codRestrict_apply,
        Hom.toLinearMap_apply, commutatorIdealTensorHom_tmul,
        LieSuperalgebra.bracket_skew (Superalgebra.mem_subGrading_iff.mp hb)
          (Superalgebra.mem_subGrading_iff.mp ha), Superalgebra.koszulSign_comm j i])
    (fun _ _ ↦ Subtype.ext <| by
      rw [coe_idealAction_apply, LinearMap.codRestrict_apply, Hom.toLinearMap_apply,
        commutatorIdealTensorHom_tmul]),
    show κI u = 0 from Subtype.ext (Hom.mem_ker.mp hu), map_zero, LinearMap.zero_apply]

/-- When `2` is invertible in `R`, `I □ J` is a central graded ideal of `I ⊗ J`. -/
theorem idealSquareSubmodule_le_center [Invertible (2 : R)] {I J : Submodule R M}
    (hI : IsGradedIdeal ℳ I) (hJ : IsGradedIdeal ℳ J) :
    let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
    let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
    idealSquareSubmodule ℳ hI hJ ≤
      LieSuperalgebra.centerSubmodule
        (nonabelianTensorGrading (idealAction ℳ hI hJ) (idealAction ℳ hJ hI)) := by
  let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
  let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
  refine le_trans ?_ (ker_commutatorIdealTensorHom_le_center ℳ hI hJ)
  rw [idealSquareSubmodule, idealSquareGenSet, Submodule.span_le]
  rintro _ (⟨i, j, x, y, hx, hy, hxi, hyj, rfl⟩ | ⟨x₀, hx₀, hx₀0, rfl⟩)
  · change commutatorIdealTensorHom ℳ hI hJ _ = 0
    rw [map_add, map_units_smul_ext (commutatorIdealTensorHom ℳ hI hJ),
      commutatorIdealTensorHom_tmul, commutatorIdealTensorHom_tmul,
      LieSuperalgebra.bracket_swap ℳ hxi hyj, add_neg_cancel]
  · change commutatorIdealTensorHom ℳ hI hJ _ = 0
    rw [commutatorIdealTensorHom_tmul]
    exact LieSuperalgebra.bracket_self_eq_zero_of_mem_zero ℳ hx₀0

/-- When `2` is invertible in `R`, `I □ J` is a graded ideal of `I ⊗ J`. -/
theorem isGradedIdeal_idealSquareSubmodule [Invertible (2 : R)] {I J : Submodule R M}
    (hI : IsGradedIdeal ℳ I) (hJ : IsGradedIdeal ℳ J) :
    let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
    let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
    IsGradedIdeal (nonabelianTensorGrading (idealAction ℳ hI hJ) (idealAction ℳ hJ hI))
      (idealSquareSubmodule ℳ hI hJ) := by
  let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
  let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
  exact ⟨isGradedSubmodule_idealSquareSubmodule ℳ hI hJ, fun x hx y ↦ by
    rw [(LieSuperalgebra.mem_centerSubmodule_iff _).mp
      (idealSquareSubmodule_le_center ℳ hI hJ hx) y]; exact zero_mem _⟩

/-- The ideal exterior product `I ∧ J := (I ⊗ J) ⧸ (I □ J)` of two graded ideals `I, J` of
`(M, ℳ)`. -/
noncomputable abbrev IdealExterior {I J : Submodule R M}
    (hI : IsGradedIdeal ℳ I) (hJ : IsGradedIdeal ℳ J) : Type _ :=
  let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
  let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
  NonabelianTensor (idealAction ℳ hI hJ) (idealAction ℳ hJ hI) ⧸ idealSquareSubmodule ℳ hI hJ
/-- Induced `ZMod 2`-grading on `IdealExterior ℳ hI hJ`. -/
@[expose] noncomputable def idealExteriorGrading {I J : Submodule R M}
    (hI : IsGradedIdeal ℳ I) (hJ : IsGradedIdeal ℳ J) :
    ZMod 2 → Submodule R (IdealExterior ℳ hI hJ) :=
  let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
  let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
  quotGrading (nonabelianTensorGrading (idealAction ℳ hI hJ) (idealAction ℳ hJ hI))
    (idealSquareSubmodule ℳ hI hJ)
/-- Internal `DirectSum.Decomposition` on `idealExteriorGrading ℳ hI hJ`. -/
@[instance_reducible] noncomputable def decompositionIdealExteriorGrading {I J : Submodule R M}
    (hI : IsGradedIdeal ℳ I) (hJ : IsGradedIdeal ℳ J) :
    DirectSum.Decomposition (idealExteriorGrading ℳ hI hJ) :=
  let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
  let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
  decompositionQuotGrading (nonabelianTensorGrading (idealAction ℳ hI hJ) (idealAction ℳ hJ hI))
    (isGradedSubmodule_idealSquareSubmodule ℳ hI hJ)
/-- Quotient Lie superalgebra structure on `IdealExterior ℳ hI hJ` when `2` is invertible. -/
@[instance_reducible] noncomputable def lieSuperalgebraIdealExterior [Invertible (2 : R)]
    {I J : Submodule R M} (hI : IsGradedIdeal ℳ I) (hJ : IsGradedIdeal ℳ J) :
    let _ := decompositionIdealExteriorGrading ℳ hI hJ
    LieSuperalgebra R (idealExteriorGrading ℳ hI hJ) :=
  let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
  let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
  quotLieSuperalgebra (nonabelianTensorGrading (idealAction ℳ hI hJ) (idealAction ℳ hJ hI))
    (isGradedIdeal_idealSquareSubmodule ℳ hI hJ)

/-- Canonical surjective Lie superalgebra homomorphism `I ⊗ J → I ∧ J`. -/
noncomputable def mkIdealExteriorHom [Invertible (2 : R)] {I J : Submodule R M}
    (hI : IsGradedIdeal ℳ I) (hJ : IsGradedIdeal ℳ J) :
    let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
    let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
    let _ := decompositionIdealExteriorGrading ℳ hI hJ
    let _ := lieSuperalgebraIdealExterior ℳ hI hJ
    Hom (nonabelianTensorGrading (idealAction ℳ hI hJ) (idealAction ℳ hJ hI))
      (idealExteriorGrading ℳ hI hJ) :=
  let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
  let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
  mkQHom (nonabelianTensorGrading (idealAction ℳ hI hJ) (idealAction ℳ hJ hI))
    (isGradedIdeal_idealSquareSubmodule ℳ hI hJ)
theorem mkIdealExteriorHom_surjective [Invertible (2 : R)] {I J : Submodule R M}
    (hI : IsGradedIdeal ℳ I) (hJ : IsGradedIdeal ℳ J) :
    Function.Surjective (mkIdealExteriorHom ℳ hI hJ) := by
  let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
  let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
  exact mkQHom_surjective _ (isGradedIdeal_idealSquareSubmodule ℳ hI hJ)
theorem ker_mkIdealExteriorHom [Invertible (2 : R)] {I J : Submodule R M}
    (hI : IsGradedIdeal ℳ I) (hJ : IsGradedIdeal ℳ J) :
    let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
    let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
    let _ := decompositionIdealExteriorGrading ℳ hI hJ
    let _ := lieSuperalgebraIdealExterior ℳ hI hJ
    (mkIdealExteriorHom ℳ hI hJ).ker = idealSquareSubmodule ℳ hI hJ := by
  let _ := idealDecomposition ℳ hI; let _ := idealDecomposition ℳ hJ
  let _ := idealLieSuperalgebra ℳ hI; let _ := idealLieSuperalgebra ℳ hJ
  exact Submodule.ker_mkQ (idealSquareSubmodule ℳ hI hJ)

end IdealExterior

/-! ### 3. Quotient Quadratic-Pair Lift Helpers for `Γ` -/

section QuotPsiHelper
variable {R U P : Type*} [CommRing R] [AddCommGroup U] [Module R U] [AddCommGroup P] [Module R P]
variable (𝒰 : ZMod 2 → Submodule R U) [DirectSum.Decomposition 𝒰]
variable (𝒫' : ZMod 2 → Submodule R P) {K : Submodule R U}

/-- Koszul-symmetrized bilinear form `t(x, y) + (-1)^{|x||y|} t(y, x)` on `(U, 𝒰)` before passing
to the quotient `U ⧸ K`. -/
noncomputable def quotSymRaw (t : U →ₗ[R] U →ₗ[R] P) : U →ₗ[R] U →ₗ[R] P :=
  LinearMap.mk₂ R
    (fun x y ↦ t x y + t y (Superalgebra.proj 𝒰 0 x) +
      t (Superalgebra.parityInvolution 𝒰 y) (Superalgebra.proj 𝒰 1 x))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add])
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add])
/-- Evaluation of `quotSymRaw 𝒰 t` on homogeneous elements `x ∈ 𝒰 i`, `y ∈ 𝒰 j`. -/
lemma quotSymRaw_of_mem (t : U →ₗ[R] U →ₗ[R] P) {i j : ZMod 2} {x y : U}
    (hx : x ∈ 𝒰 i) (hy : y ∈ 𝒰 j) :
    quotSymRaw 𝒰 t x y = t x y + Superalgebra.koszulSign i j • t y x := by
  change t x y + t y (Superalgebra.proj 𝒰 0 x) +
      t (Superalgebra.parityInvolution 𝒰 y) (Superalgebra.proj 𝒰 1 x) = _
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
  · rw [Superalgebra.proj_of_mem_same 𝒰 hx, Superalgebra.proj_of_mem_ne 𝒰 hx (by decide),
      map_zero, add_zero, Superalgebra.koszulSign_zero_left, one_smul]
  · rw [Superalgebra.proj_of_mem_ne 𝒰 hx (by decide), Superalgebra.proj_of_mem_same 𝒰 hx,
      map_zero, add_zero, ← Superalgebra.parityTwist_one,
      Superalgebra.parityTwist_apply_of_mem 𝒰 1 hy, Superalgebra.koszulSign_comm j 1,
      map_units_smul_ext t, units_smul_linearMap_apply_ext]

/-- Descended Koszul-symmetrized bilinear form `(U ⧸ K) × (U ⧸ K) → P` on the graded quotient
`U ⧸ K`. -/
noncomputable def quotSymBilin (hK : Superalgebra.IsGradedSubmodule 𝒰 K)
    {t : U →ₗ[R] U →ₗ[R] P}
    (ht_ker : ∀ ⦃i j : ZMod 2⦄ ⦃w x : U⦄,
      w ∈ K → w ∈ 𝒰 i → x ∈ 𝒰 j → t w x + Superalgebra.koszulSign i j • t x w = 0) :
    (U ⧸ K) →ₗ[R] (U ⧸ K) →ₗ[R] P := by
  have hL : ∀ w ∈ K, ∀ y : U, quotSymRaw 𝒰 t w y = 0 := fun w hw y ↦ by
    rw [← Superalgebra.proj_zero_add_proj_one 𝒰 w, ← Superalgebra.proj_zero_add_proj_one 𝒰 y]
    simp only [map_add, LinearMap.add_apply]
    rw [quotSymRaw_of_mem 𝒰 t (Superalgebra.proj_mem 𝒰 0 w) (Superalgebra.proj_mem 𝒰 0 y),
      quotSymRaw_of_mem 𝒰 t (Superalgebra.proj_mem 𝒰 0 w) (Superalgebra.proj_mem 𝒰 1 y),
      quotSymRaw_of_mem 𝒰 t (Superalgebra.proj_mem 𝒰 1 w) (Superalgebra.proj_mem 𝒰 0 y),
      quotSymRaw_of_mem 𝒰 t (Superalgebra.proj_mem 𝒰 1 w) (Superalgebra.proj_mem 𝒰 1 y),
      ht_ker (hK 0 w hw) (Superalgebra.proj_mem 𝒰 0 w) (Superalgebra.proj_mem 𝒰 0 y),
      ht_ker (hK 0 w hw) (Superalgebra.proj_mem 𝒰 0 w) (Superalgebra.proj_mem 𝒰 1 y),
      ht_ker (hK 1 w hw) (Superalgebra.proj_mem 𝒰 1 w) (Superalgebra.proj_mem 𝒰 0 y),
      ht_ker (hK 1 w hw) (Superalgebra.proj_mem 𝒰 1 w) (Superalgebra.proj_mem 𝒰 1 y)]; simp
  have hR : ∀ (x : U), ∀ w ∈ K, quotSymRaw 𝒰 t x w = 0 := fun x w hw ↦ by
    have hc : ∀ {i j} {a b : U}, a ∈ 𝒰 i → b ∈ 𝒰 j → b ∈ K → quotSymRaw 𝒰 t a b = 0 :=
      fun {i j a b} ha hb hbK ↦ by
        rw [quotSymRaw_of_mem 𝒰 t ha hb]
        have h0 := congrArg (Superalgebra.koszulSign i j • ·) (ht_ker hbK hb ha)
        rwa [smul_add, smul_zero, smul_smul, Superalgebra.koszulSign_comm j i,
          Superalgebra.koszulSign_mul_self, one_smul, add_comm] at h0
    rw [← Superalgebra.proj_zero_add_proj_one 𝒰 x, ← Superalgebra.proj_zero_add_proj_one 𝒰 w]
    simp only [map_add, LinearMap.add_apply]
    rw [hc (Superalgebra.proj_mem 𝒰 0 x) (Superalgebra.proj_mem 𝒰 0 w) (hK 0 w hw),
      hc (Superalgebra.proj_mem 𝒰 0 x) (Superalgebra.proj_mem 𝒰 1 w) (hK 1 w hw),
      hc (Superalgebra.proj_mem 𝒰 1 x) (Superalgebra.proj_mem 𝒰 0 w) (hK 0 w hw),
      hc (Superalgebra.proj_mem 𝒰 1 x) (Superalgebra.proj_mem 𝒰 1 w) (hK 1 w hw)]; simp
  let step1 : U →ₗ[R] (U ⧸ K) →ₗ[R] P :=
    { toFun := fun x ↦ K.liftQ (quotSymRaw 𝒰 t x) fun w hw ↦ hR x w hw
      map_add' := fun x₁ x₂ ↦ Submodule.linearMap_qext K <| LinearMap.ext fun y ↦ by
        change quotSymRaw 𝒰 t (x₁ + x₂) y = quotSymRaw 𝒰 t x₁ y + quotSymRaw 𝒰 t x₂ y; simp
      map_smul' := fun r x ↦ Submodule.linearMap_qext K <| LinearMap.ext fun y ↦ by
        change quotSymRaw 𝒰 t (r • x) y = r • quotSymRaw 𝒰 t x y; simp }
  exact K.liftQ step1 fun w hw ↦ LinearMap.ext fun q ↦
    Submodule.Quotient.induction_on K q fun y ↦ hL w hw y
/-- Evaluation of `quotSymBilin` on quotient cosets `K.mkQ x` and `K.mkQ y`. -/
lemma quotSymBilin_mkQ (hK : Superalgebra.IsGradedSubmodule 𝒰 K) {t : U →ₗ[R] U →ₗ[R] P}
    (ht_ker : ∀ ⦃i j : ZMod 2⦄ ⦃w x : U⦄,
      w ∈ K → w ∈ 𝒰 i → x ∈ 𝒰 j → t w x + Superalgebra.koszulSign i j • t x w = 0) (x y : U) :
    quotSymBilin 𝒰 hK ht_ker (K.mkQ x) (K.mkQ y) = quotSymRaw 𝒰 t x y := by
  dsimp only [quotSymBilin]; rfl

/-- Descended even quadratic map `(U ⧸ K)_0 → P` sending `x₀ + K ↦ t(x₀, x₀)` when `2` is
invertible. -/
noncomputable def quotDiagZero [Invertible (2 : R)]
    (hK : Superalgebra.IsGradedSubmodule 𝒰 K) {t : U →ₗ[R] U →ₗ[R] P}
    (ht_ker : ∀ ⦃i j : ZMod 2⦄ ⦃w x : U⦄,
      w ∈ K → w ∈ 𝒰 i → x ∈ 𝒰 j → t w x + Superalgebra.koszulSign i j • t x w = 0)
    (q₀ : ↥(quotGrading 𝒰 K 0)) : P :=
  let K₀ : Submodule R ↥(𝒰 0) := K.comap (𝒰 0).subtype
  Quotient.liftOn' (quotGradingPieceEquiv 𝒰 hK 0 q₀) (fun u₀ : ↥(𝒰 0) ↦ t u₀.1 u₀.1)
    fun a b hab ↦ by
    let w : ↥(𝒰 0) := a - b
    have hwK : w.1 ∈ K := (Submodule.quotientRel_def K₀).mp hab
    have hww : t w.1 w.1 = 0 := eq_zero_of_two_smul_eq_zero_ext (R := R) <| by
      rw [two_smul]; simpa using ht_ker hwK w.2 w.2
    have hwb : t w.1 b.1 + t b.1 w.1 = 0 := by simpa using ht_ker hwK w.2 b.2
    rw [show a.1 = b.1 + w.1 by simp [w], map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, hww, add_zero, add_assoc, hwb, add_zero]
/-- Evaluation of `quotDiagZero` on an even coset `K.mkQ x₀` (`x₀ ∈ 𝒰 0`). -/
lemma quotDiagZero_mkQ [Invertible (2 : R)] (hK : Superalgebra.IsGradedSubmodule 𝒰 K)
    {t : U →ₗ[R] U →ₗ[R] P}
    (ht_ker : ∀ ⦃i j : ZMod 2⦄ ⦃w x : U⦄,
      w ∈ K → w ∈ 𝒰 i → x ∈ 𝒰 j → t w x + Superalgebra.koszulSign i j • t x w = 0)
    {x₀ : U} (hx₀ : x₀ ∈ 𝒰 0) :
    quotDiagZero 𝒰 hK ht_ker ⟨K.mkQ x₀, mkQ_mem_quotGrading K hx₀⟩ = t x₀ x₀ := by
  have heq : (quotGradingPieceEquiv 𝒰 hK 0).symm ((K.comap (𝒰 0).subtype).mkQ ⟨x₀, hx₀⟩) =
      ⟨K.mkQ x₀, mkQ_mem_quotGrading K hx₀⟩ := rfl
  dsimp only [quotDiagZero]; rw [← heq, LinearEquiv.apply_symm_apply]; rfl

/-- `(quotDiagZero, quotSymBilin)` forms a superquadratic pair on `quotGrading 𝒰 K` into `𝒫'`. -/
lemma isSuperQuadraticPair_quot [Invertible (2 : R)]
    (hK : Superalgebra.IsGradedSubmodule 𝒰 K) {t : U →ₗ[R] U →ₗ[R] P}
    (ht_mem : ∀ ⦃i j : ZMod 2⦄ ⦃x y : U⦄, x ∈ 𝒰 i → y ∈ 𝒰 j → t x y ∈ 𝒫' (i + j))
    (ht_ker : ∀ ⦃i j : ZMod 2⦄ ⦃w x : U⦄,
      w ∈ K → w ∈ 𝒰 i → x ∈ 𝒰 j → t w x + Superalgebra.koszulSign i j • t x w = 0) :
    IsSuperQuadraticPair (quotGrading 𝒰 K) 𝒫'
      (quotDiagZero 𝒰 hK ht_ker) (quotSymBilin 𝒰 hK ht_ker) := by
  refine ⟨fun q₀ ↦ ?_, fun {i j q q'} hq hq' ↦ ?_, fun r q₀ ↦ ?_, fun q₀ q'₀ ↦ ?_,
    fun {i j q q'} hq hq' ↦ ?_, fun q₁ hq₁ ↦ ?_⟩
  · obtain ⟨x₀, hx₀, hq₀⟩ := q₀.2
    rw [show q₀ = ⟨K.mkQ x₀, mkQ_mem_quotGrading K hx₀⟩ from Subtype.ext hq₀.symm,
      quotDiagZero_mkQ 𝒰 hK ht_ker hx₀]; simpa using ht_mem hx₀ hx₀
  · obtain ⟨x, hx, rfl⟩ := hq; obtain ⟨y, hy, rfl⟩ := hq'
    rw [quotSymBilin_mkQ, quotSymRaw_of_mem 𝒰 t hx hy]
    exact add_mem (ht_mem hx hy) (by rw [add_comm i j]; exact units_smul_mem_ext _ _ (ht_mem hy hx))
  · obtain ⟨x₀, hx₀, hq₀⟩ := q₀.2
    rw [show r • q₀ = ⟨K.mkQ (r • x₀), mkQ_mem_quotGrading K ((𝒰 0).smul_mem r hx₀)⟩ from
        Subtype.ext (by simp [← hq₀]),
      show q₀ = ⟨K.mkQ x₀, mkQ_mem_quotGrading K hx₀⟩ from Subtype.ext hq₀.symm,
      quotDiagZero_mkQ 𝒰 hK ht_ker ((𝒰 0).smul_mem r hx₀), quotDiagZero_mkQ 𝒰 hK ht_ker hx₀]
    simp only [map_smul, LinearMap.smul_apply, smul_smul, sq]
  · obtain ⟨x₀, hx₀, hq₀⟩ := q₀.2; obtain ⟨y₀, hy₀, hq'₀⟩ := q'₀.2
    rw [show q₀ + q'₀ = ⟨K.mkQ (x₀ + y₀), mkQ_mem_quotGrading K (add_mem hx₀ hy₀)⟩ from
        Subtype.ext (by simp [← hq₀, ← hq'₀]),
      show q₀ = ⟨K.mkQ x₀, mkQ_mem_quotGrading K hx₀⟩ from Subtype.ext hq₀.symm,
      show q'₀ = ⟨K.mkQ y₀, mkQ_mem_quotGrading K hy₀⟩ from Subtype.ext hq'₀.symm,
      quotDiagZero_mkQ 𝒰 hK ht_ker (add_mem hx₀ hy₀), quotDiagZero_mkQ 𝒰 hK ht_ker hx₀,
      quotDiagZero_mkQ 𝒰 hK ht_ker hy₀, quotSymBilin_mkQ, quotSymRaw_of_mem 𝒰 t hx₀ hy₀,
      Superalgebra.koszulSign_zero_left, one_smul]
    simp only [map_add, LinearMap.add_apply]; abel
  · obtain ⟨x, hx, rfl⟩ := hq; obtain ⟨y, hy, rfl⟩ := hq'
    rw [quotSymBilin_mkQ, quotSymBilin_mkQ, quotSymRaw_of_mem 𝒰 t hx hy,
      quotSymRaw_of_mem 𝒰 t hy hx, smul_add, smul_smul, Superalgebra.koszulSign_comm i j,
      Superalgebra.koszulSign_mul_self, one_smul, add_comm]
  · obtain ⟨x₁, hx₁, rfl⟩ := hq₁
    rw [quotSymBilin_mkQ, quotSymRaw_of_mem 𝒰 t hx₁ hx₁, Superalgebra.koszulSign_one_one,
      Units.neg_smul, one_smul, add_neg_cancel]

/-- Transport of `isSuperQuadraticPair_quot` along a grading equality `𝒬 = quotGrading 𝒰 K`. -/
lemma isSuperQuadraticPair_quot_eq [Invertible (2 : R)]
    {𝒬 : ZMod 2 → Submodule R (U ⧸ K)} (h𝒬 : 𝒬 = quotGrading 𝒰 K)
    (hK : Superalgebra.IsGradedSubmodule 𝒰 K) {t : U →ₗ[R] U →ₗ[R] P}
    (ht_mem : ∀ ⦃i j : ZMod 2⦄ ⦃x y : U⦄, x ∈ 𝒰 i → y ∈ 𝒰 j → t x y ∈ 𝒫' (i + j))
    (ht_ker : ∀ ⦃i j : ZMod 2⦄ ⦃w x : U⦄,
      w ∈ K → w ∈ 𝒰 i → x ∈ 𝒰 j → t w x + Superalgebra.koszulSign i j • t x w = 0) :
    IsSuperQuadraticPair 𝒬 𝒫'
      (fun q₀ ↦ quotDiagZero 𝒰 hK ht_ker ⟨q₀.1, h𝒬 ▸ q₀.2⟩) (quotSymBilin 𝒰 hK ht_ker) := by
  subst h𝒬; exact isSuperQuadraticPair_quot 𝒰 𝒫' hK ht_mem ht_ker

/-- Universal `Gamma` lift induced by a superquadratic pair on a graded quotient `U ⧸ K`. -/
noncomputable def quotPsiLift [Invertible (2 : R)]
    (hK : Superalgebra.IsGradedSubmodule 𝒰 K) {t : U →ₗ[R] U →ₗ[R] P}
    (ht_mem : ∀ ⦃i j : ZMod 2⦄ ⦃x y : U⦄, x ∈ 𝒰 i → y ∈ 𝒰 j → t x y ∈ 𝒫' (i + j))
    (ht_ker : ∀ ⦃i j : ZMod 2⦄ ⦃w x : U⦄,
      w ∈ K → w ∈ 𝒰 i → x ∈ 𝒰 j → t w x + Superalgebra.koszulSign i j • t x w = 0) :
    let _ := decompositionQuotGrading 𝒰 hK
    Gamma (quotGrading 𝒰 K) →ₗ[R] P :=
  let _ := decompositionQuotGrading 𝒰 hK
  gammaLift (isSuperQuadraticPair_quot 𝒰 𝒫' hK ht_mem ht_ker)

/-- Evaluation of `quotPsiLift` on `gammaZero`. -/
theorem quotPsiLift_gammaZero [Invertible (2 : R)]
    (hK : Superalgebra.IsGradedSubmodule 𝒰 K) {t : U →ₗ[R] U →ₗ[R] P}
    (ht_mem : ∀ ⦃i j : ZMod 2⦄ ⦃x y : U⦄, x ∈ 𝒰 i → y ∈ 𝒰 j → t x y ∈ 𝒫' (i + j))
    (ht_ker : ∀ ⦃i j : ZMod 2⦄ ⦃w x : U⦄,
      w ∈ K → w ∈ 𝒰 i → x ∈ 𝒰 j → t w x + Superalgebra.koszulSign i j • t x w = 0)
    (q₀ : ↥(quotGrading 𝒰 K 0)) :
    let _ := decompositionQuotGrading 𝒰 hK
    quotPsiLift 𝒰 𝒫' hK ht_mem ht_ker (gammaZero (quotGrading 𝒰 K) q₀) =
      quotDiagZero 𝒰 hK ht_ker q₀ := by
  let _ := decompositionQuotGrading 𝒰 hK
  exact gammaLift_gammaZero (isSuperQuadraticPair_quot 𝒰 𝒫' hK ht_mem ht_ker) q₀

/-- Evaluation of `quotPsiLift` on `bGamma`. -/
theorem quotPsiLift_bGamma [Invertible (2 : R)]
    (hK : Superalgebra.IsGradedSubmodule 𝒰 K) {t : U →ₗ[R] U →ₗ[R] P}
    (ht_mem : ∀ ⦃i j : ZMod 2⦄ ⦃x y : U⦄, x ∈ 𝒰 i → y ∈ 𝒰 j → t x y ∈ 𝒫' (i + j))
    (ht_ker : ∀ ⦃i j : ZMod 2⦄ ⦃w x : U⦄,
      w ∈ K → w ∈ 𝒰 i → x ∈ 𝒰 j → t w x + Superalgebra.koszulSign i j • t x w = 0)
    (q q' : U ⧸ K) :
    let _ := decompositionQuotGrading 𝒰 hK
    quotPsiLift 𝒰 𝒫' hK ht_mem ht_ker (bGamma (quotGrading 𝒰 K) q q') =
      quotSymBilin 𝒰 hK ht_ker q q' := by
  let _ := decompositionQuotGrading 𝒰 hK
  exact gammaLift_bGamma (isSuperQuadraticPair_quot 𝒰 𝒫' hK ht_mem ht_ker) q q'

end QuotPsiHelper

end Papers.arxiv_2209_09514
