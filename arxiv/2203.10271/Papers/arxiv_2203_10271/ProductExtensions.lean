module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V Gorbatsevich, "On maximal
   extensions of nilpotent Lie algebras", arXiv:2203.10271, https://arxiv.org/abs/2203.10271.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2203_10271.Defs
public import Papers.arxiv_2203_10271.FavreN7
public import TauCeti.Algebra.Lie.Nilradical
public import TauCeti.Algebra.Lie.SemiDirect.Basic

import Mathlib.Algebra.Lie.IdealOperations
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Lie.Solvable
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Papers.arxiv_2203_10271.MalcevSplitting
import Papers.arxiv_2203_10271.Structure
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Derivation.BaseChange
import TauCeti.Algebra.Lie.Derivation.JordanChevalley
import TauCeti.Algebra.Lie.LowerCentralSeries
import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.Algebra.Lie.Solvable.Derived
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.End.Prod

/-!
# Šnobl's Conjecture and General Product Extensions $N_0 \times \mathfrak{n}_7$

This module formalizes the statement of L. Šnobl's conjecture on uniqueness of dimension-maximal
solvable extensions of nilpotent Lie algebras, the existence of nonzero semisimple derivations on
non-characteristically-nilpotent nilpotent Lie algebras, and the general family of solvable
extensions `(N₀ × FavreN7 K) ⋊ K` together with their splitness and Malcev-type splitting
dimensions, following Section 3 of V. V. Gorbatsevich, *On maximal extensions of nilpotent Lie
algebras* (`arXiv:2203.10271`).

## Main definitions

* `Papers.arxiv_2203_10271.SnoblConjectureStatement`: Šnobl's conjecture asserting uniqueness up
  to isomorphism of dimension-maximal solvable extensions of finite-dimensional nilpotent Lie
  algebras over algebraically closed fields of characteristic zero.
* `Papers.arxiv_2203_10271.ExtProd`: the semidirect extension
  `(N₀ × FavreN7 K) ⋊⁅(prodDeriv D₀ D₇).lineHom⁆ K`.
* `Papers.arxiv_2203_10271.ExtProdM2` and `Papers.arxiv_2203_10271.extProdToM2`: the
  `(dim N₀ + 9)`-dimensional Malcev-type splitting of
  `ExtProd K N₀ D₀ (favreOuterNonCentralDeriv K)`.
* `Papers.arxiv_2203_10271.IsSemisimpleDerivSubalgebra` and
  `Papers.arxiv_2203_10271.semisimpleDerivRank`: abelian subalgebras of semisimple derivations of
  a Lie algebra `N` and their maximal dimension.

## Main results

* `Papers.arxiv_2203_10271.exists_nonzero_semisimple_derivation`: every finite-dimensional
  Lie algebra over a field of characteristic zero that is not characteristically nilpotent admits a
  nonzero derivation acting semisimply.
* `Papers.arxiv_2203_10271.isSolvableExtension_extProd`,
  `Papers.arxiv_2203_10271.isSplitLieAlgebra_extProd_zero`,
  `Papers.arxiv_2203_10271.not_isSplitLieAlgebra_extProd_outer`,
  `Papers.arxiv_2203_10271.isMalcevSplitting_extProd_outer`, and
  `Papers.arxiv_2203_10271.isMalcevTypeSplitting_extProd_outer`: structural properties,
  splitness vs non-splitness, and Malcev-type splitting dimensions (`dim N₀ + 8` vs `dim N₀ + 9`)
  for product extensions.
* `Papers.arxiv_2203_10271.one_le_semisimpleDerivRank_of_not_isCharacteristicallyNilpotent` and
  `Papers.arxiv_2203_10271.finrank_le_add_semisimpleDerivRank_of_isSolvableExtension`: general
  upper bound `dim R' ≤ dim N + semisimpleDerivRank K N` for solvable extensions over an
  algebraically closed field of characteristic zero.

## Source correspondence

* Section 3 of Gorbatsevich (`arXiv:2203.10271`): Šnobl's conjecture and product extensions
  $N_0 \oplus N_7$ for non-characteristically-nilpotent $N_0$.

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_2203_10271

open LieAlgebra LieModule Module
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

local instance (priority := 100) instIsLieAbelianCommRing {R : Type*} [CommRing R] :
    IsLieAbelian R :=
  ⟨fun x y ↦ by rw [Ring.lie_def, mul_comm, sub_self]⟩

universe u v

/-! ### 1. Statement of Šnobl's conjecture -/

/-- Šnobl's conjecture on the uniqueness up to isomorphism of dimension-maximal solvable
extensions of finite-dimensional nilpotent Lie algebras over algebraically closed fields of
characteristic zero. -/
def SnoblConjectureStatement : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (N : Type u) [LieRing N] [LieAlgebra K N] [FiniteDimensional K N] [LieRing.IsNilpotent N]
    (R₁ : Type u) [LieRing R₁] [LieAlgebra K R₁] (R₂ : Type u) [LieRing R₂] [LieAlgebra K R₂],
    IsDimensionMaximalSolvableExtension K N R₁ → IsDimensionMaximalSolvableExtension K N R₂ →
    Nonempty (R₁ ≃ₗ⁅K⁆ R₂)

/-- Definitional unfolding of `SnoblConjectureStatement`. -/
theorem snoblConjectureStatement_def :
    SnoblConjectureStatement.{u} ↔
      ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
        (N : Type u) [LieRing N] [LieAlgebra K N] [FiniteDimensional K N] [LieRing.IsNilpotent N]
        (R₁ : Type u) [LieRing R₁] [LieAlgebra K R₁] (R₂ : Type u) [LieRing R₂] [LieAlgebra K R₂],
        IsDimensionMaximalSolvableExtension K N R₁ → IsDimensionMaximalSolvableExtension K N R₂ →
        Nonempty (R₁ ≃ₗ⁅K⁆ R₂) := Iff.rfl

/-- Characterization of `SnoblConjectureStatement`. -/
@[simp, grind =]
theorem snoblConjectureStatement_iff :
    SnoblConjectureStatement.{u} ↔
      ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
        (N : Type u) [LieRing N] [LieAlgebra K N] [FiniteDimensional K N] [LieRing.IsNilpotent N]
        (R₁ : Type u) [LieRing R₁] [LieAlgebra K R₁] (R₂ : Type u) [LieRing R₂] [LieAlgebra K R₂],
        IsDimensionMaximalSolvableExtension K N R₁ → IsDimensionMaximalSolvableExtension K N R₂ →
        Nonempty (R₁ ≃ₗ⁅K⁆ R₂) := Iff.rfl

/-! ### 2. Product nilpotency, derivation building blocks, and Jordan–Chevalley -/

/-- The direct product of two nilpotent Lie rings is nilpotent. -/
theorem lieRing_isNilpotent_prod {A B : Type*}
    [LieRing A] [LieRing.IsNilpotent A] [LieRing B] [LieRing.IsNilpotent B] :
    LieRing.IsNilpotent (A × B) := by
  classical
  obtain ⟨m₁, hm₁⟩ := LieModule.IsNilpotent.nilpotent ℤ A A
  obtain ⟨m₂, hm₂⟩ := LieModule.IsNilpotent.nilpotent ℤ B B
  have hlcs_le : ∀ (j : ℕ) (p : A × B),
      p ∈ LieModule.lowerCentralSeries ℤ (A × B) (A × B) j →
      p.1 ∈ LieModule.lowerCentralSeries ℤ A A j ∧
        p.2 ∈ LieModule.lowerCentralSeries ℤ B B j := fun j ↦ by
    induction j with
    | zero => intro _ _; exact ⟨trivial, trivial⟩
    | succ j ih =>
      intro p hp
      rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
        LieSubmodule.lieIdeal_oper_eq_linear_span'] at hp
      refine Submodule.span_induction
        (p := fun q _ ↦ q.1 ∈ LieModule.lowerCentralSeries ℤ A A (j + 1) ∧
          q.2 ∈ LieModule.lowerCentralSeries ℤ B B (j + 1))
        ?_ ⟨zero_mem _, zero_mem _⟩
        (fun a b _ _ ha hb ↦ ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩)
        (fun r a _ ha ↦ ⟨Submodule.smul_mem _ r ha.1, Submodule.smul_mem _ r ha.2⟩) hp
      rintro _ ⟨x, -, y, hy, rfl⟩
      obtain ⟨hy1, hy2⟩ := ih y hy
      change ⁅x.1, y.1⁆ ∈ LieModule.lowerCentralSeries ℤ A A (j + 1) ∧
        ⁅x.2, y.2⁆ ∈ LieModule.lowerCentralSeries ℤ B B (j + 1)
      rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_succ]
      exact ⟨LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x.1) hy1,
        LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x.2) hy2⟩
  have hlcs_antitone_A : ∀ {m n : ℕ}, m ≤ n →
      LieModule.lowerCentralSeries ℤ A A n ≤ LieModule.lowerCentralSeries ℤ A A m := by
    intro m n hmn; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      exact (LieModule.lowerCentralSeries_succ ℤ A A (m + d) ▸
        LieSubmodule.lie_le_right _ _).trans (ih (Nat.le_add_right m d))
  have hlcs_antitone_B : ∀ {m n : ℕ}, m ≤ n →
      LieModule.lowerCentralSeries ℤ B B n ≤ LieModule.lowerCentralSeries ℤ B B m := by
    intro m n hmn; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      exact (LieModule.lowerCentralSeries_succ ℤ B B (m + d) ▸
        LieSubmodule.lie_le_right _ _).trans (ih (Nat.le_add_right m d))
  refine ⟨⟨max m₁ m₂, eq_bot_iff.mpr fun p hp ↦ ?_⟩⟩
  obtain ⟨hp1, hp2⟩ := hlcs_le (max m₁ m₂) p hp
  have h1 : p.1 ∈ (⊥ : LieSubmodule ℤ A A) := hm₁ ▸ hlcs_antitone_A (le_max_left m₁ m₂) hp1
  have h2 : p.2 ∈ (⊥ : LieSubmodule ℤ B B) := hm₂ ▸ hlcs_antitone_B (le_max_right m₁ m₂) hp2
  rw [LieSubmodule.mem_bot] at h1 h2 ⊢
  exact Prod.ext h1 h2

/-- The identity linear map as a Lie derivation on an abelian Lie algebra. -/
def idDeriv (K M : Type*) [CommRing K] [LieRing M] [LieAlgebra K M]
    [IsLieAbelian M] : LieDerivation K M M where
  toLinearMap := LinearMap.id
  leibniz' x y := by
    change (⁅x, y⁆ : M) = ⁅x, y⁆ - ⁅y, x⁆
    rw [trivial_lie_zero M M x y, trivial_lie_zero M M y x, sub_zero]

@[simp, grind =] theorem idDeriv_apply (K M : Type*) [CommRing K] [LieRing M] [LieAlgebra K M]
    [IsLieAbelian M] (x : M) : idDeriv K M x = x := by simp [idDeriv]

/-- Over any field `K`, `idDeriv K K` acts semisimply on `K`. -/
theorem idDeriv_baseField_isSemisimple (K : Type*) [Field K] :
    Module.End.IsSemisimple ((idDeriv K K : LieDerivation K K K) : Module.End K K) :=
  TauCeti.isSemisimple_of_iSup_eigenspace_eq_top (eq_top_iff.mpr fun x _ ↦
    Submodule.mem_iSup_of_mem (1 : K) (Module.End.mem_eigenspace_iff.mpr (one_smul K x).symm))

/-- Over any field `K`, `idDeriv K K` is nonzero. -/
theorem idDeriv_baseField_ne_zero (K : Type*) [Field K] :
    (idDeriv K K : LieDerivation K K K) ≠ 0 := fun h ↦ one_ne_zero (DFunLike.congr_fun h (1 : K))

/-- Product of derivations on a direct product of Lie algebras. -/
def prodDeriv {K A B : Type*} [CommRing K]
    [LieRing A] [LieAlgebra K A] [LieRing B] [LieAlgebra K B]
    (D₁ : LieDerivation K A A) (D₂ : LieDerivation K B B) :
    LieDerivation K (A × B) (A × B) where
  toLinearMap := D₁.toLinearMap.prodMap D₂.toLinearMap
  leibniz' p q := Prod.ext (D₁.leibniz' p.1 q.1) (D₂.leibniz' p.2 q.2)

@[simp, grind =] theorem prodDeriv_apply {K A B : Type*} [CommRing K]
    [LieRing A] [LieAlgebra K A] [LieRing B] [LieAlgebra K B]
    (D₁ : LieDerivation K A A) (D₂ : LieDerivation K B B) (p : A × B) :
    prodDeriv D₁ D₂ p = (D₁ p.1, D₂ p.2) := by simp [prodDeriv]

private theorem eq_zero_of_isNilpotent_of_isSemisimple {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {f : Module.End K V}
    (hnil : IsNilpotent f) (hss : f.IsSemisimple) : f = 0 := by
  classical
  obtain ⟨n, hn⟩ := hnil
  have hker_inv : LinearMap.ker f ∈ f.invtSubmodule := by
    rw [Module.End.mem_invtSubmodule]; intro x hx
    rw [Submodule.mem_comap, LinearMap.mem_ker]; rw [LinearMap.mem_ker] at hx; rw [hx, map_zero]
  obtain ⟨W, hWinv, hWcompl⟩ := Module.End.isSemisimple_iff.mp hss (LinearMap.ker f) hker_inv
  have hWbot : W = ⊥ := by
    by_contra hne
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hpow_mem : ∀ m : ℕ, (f ^ m) w ∈ W := fun m ↦ by
      induction m with
      | zero => exact hwW
      | succ m ih => rw [pow_succ', mul_apply_eq_comp]; exact hWinv ih
    have hex : ∃ m : ℕ, (f ^ m) w = 0 := ⟨n, by simp [hn]⟩
    let m₀ := Nat.find hex
    have hm₀ : (f ^ m₀) w = 0 := Nat.find_spec hex
    cases hm₀_eq : m₀ with
    | zero => rw [hm₀_eq, pow_zero, one_apply_eq_self] at hm₀; exact hw0 hm₀
    | succ k =>
      have hk_ne : (f ^ k) w ≠ 0 := Nat.find_min hex (show k < m₀ by omega)
      have hk_ker : (f ^ k) w ∈ LinearMap.ker f := by
        rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ', ← hm₀_eq]; exact hm₀
      exact hk_ne ((Submodule.mem_bot _).mp (hWcompl.disjoint.le_bot ⟨hk_ker, hpow_mem k⟩))
  have hker_top : LinearMap.ker f = ⊤ := by
    have h := hWcompl.codisjoint.eq_top; rwa [hWbot, sup_bot_eq] at h
  exact LinearMap.ker_eq_top.mp hker_top

private theorem isSemisimple_conj_end {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) {f : Module.End K V} (hf : f.IsSemisimple) : (e.conj f).IsSemisimple := by
  have hpow : ∀ (n : ℕ) (w : W), ((e.conj f) ^ n) w = e ((f ^ n) (e.symm w)) := fun n ↦ by
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro w; rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
      change e (f (e.symm (e ((f ^ n) (e.symm w))))) = e (f ((f ^ n) (e.symm w)))
      rw [e.symm_apply_apply]
  have haeval : ∀ p : Polynomial K,
      Polynomial.aeval (e.conj f) p = e.conj (Polynomial.aeval f p) := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n c =>
      ext w; simp only [Polynomial.aeval_monomial, LinearEquiv.conj_apply]
      change ((algebraMap K (Module.End K W) c) * ((e.conj f) ^ n)) w =
        e (((algebraMap K (Module.End K V) c) * (f ^ n)) (e.symm w))
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hpow n w, Module.algebraMap_end_apply,
        Module.algebraMap_end_apply, map_smul]
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hf.minpoly_squarefree ?_
  rw [haeval, minpoly.aeval, map_zero]

private theorem isNilpotent_ad_derivation_of_isNilpotent {K N : Type*} [CommRing K]
    [LieRing N] [LieAlgebra K N] {D : LieDerivation K N N}
    (hnil : IsNilpotent (D : Module.End K N)) :
    IsNilpotent (LieAlgebra.ad K (LieDerivation K N N) D) := by
  let f : Module.End K N := (D : Module.End K N)
  obtain ⟨k, hk⟩ := hnil
  let Lf : Module.End K (Module.End K N) := LinearMap.mulLeft K f
  let Rf : Module.End K (Module.End K N) := LinearMap.mulRight K f
  have hLf_nil : IsNilpotent Lf := ⟨k, LinearMap.ext fun g ↦ by
    have hpow : ∀ (m : ℕ) (h : Module.End K N), (Lf ^ m) h = f ^ m * h := fun m ↦ by
      induction m with
      | zero => intro _; simp
      | succ m ih => intro h; rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_assoc]; rfl
    rw [hpow, hk, zero_mul, LinearMap.zero_apply]⟩
  have hRf_nil : IsNilpotent Rf := ⟨k, LinearMap.ext fun g ↦ by
    have hpow : ∀ (m : ℕ) (h : Module.End K N), (Rf ^ m) h = h * f ^ m := fun m ↦ by
      induction m with
      | zero => intro _; simp
      | succ m ih => intro h; rw [pow_succ', mul_apply_eq_comp, ih, pow_succ, ← mul_assoc]; rfl
    rw [hpow, hk, mul_zero, LinearMap.zero_apply]⟩
  have hcomm : Commute Lf Rf := LinearMap.ext fun g ↦ by
    change f * (g * f) = (f * g) * f; rw [mul_assoc]
  obtain ⟨m, hm⟩ := hcomm.isNilpotent_sub hLf_nil hRf_nil
  refine ⟨m, LinearMap.ext fun E ↦ LieDerivation.ext fun x ↦ ?_⟩
  have hiter : ∀ (j : ℕ) (F : LieDerivation K N N),
      ((((LieAlgebra.ad K (LieDerivation K N N) D) ^ j) F : LieDerivation K N N) :
        Module.End K N) = ((Lf - Rf) ^ j) (F : Module.End K N) := fun j ↦ by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro F; rw [pow_succ', mul_apply_eq_comp]
      change (Lf - Rf) ((((LieAlgebra.ad K (LieDerivation K N N) D) ^ j) F :
        LieDerivation K N N) : Module.End K N) = _
      rw [ih F, ← mul_apply_eq_comp, ← pow_succ']
  have h0 : (((LieAlgebra.ad K (LieDerivation K N N) D) ^ m) E : Module.End K N) = 0 := by
    rw [hiter m E, hm, LinearMap.zero_apply]
  exact LinearMap.congr_fun h0 x

private theorem baseChange_isSemisimple {K A V : Type*} [Field K] [CharZero K]
    [Field A] [Algebra K A] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {s : Module.End K V} (hs : s.IsSemisimple) :
    Module.End.IsSemisimple (s.baseChange A) := by
  have hsep : (minpoly K s).Separable :=
    PerfectField.separable_iff_squarefree.mpr hs.minpoly_squarefree
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    ((hsep.map (f := algebraMap K A)).squarefree) ?_
  refine LinearMap.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul a y =>
    have haeval : ∀ p : Polynomial K,
        Polynomial.aeval (s.baseChange A) (p.map (algebraMap K A)) (a ⊗ₜ[K] y) =
          a ⊗ₜ[K] (Polynomial.aeval s p y) := fun p ↦ by
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [Polynomial.map_add, map_add, LinearMap.add_apply, hp, hq, map_add,
          LinearMap.add_apply, TensorProduct.tmul_add]
      | monomial m c =>
        have hpow : ∀ (r : ℕ) (u : V), ((s.baseChange A) ^ r) (a ⊗ₜ[K] u) =
            a ⊗ₜ[K] ((s ^ r) u) := fun r ↦ by
          induction r with
          | zero => intro _; simp
          | succ r ihr =>
            intro u; rw [pow_succ', mul_apply_eq_comp, ihr, pow_succ', mul_apply_eq_comp,
              LinearMap.baseChange_tmul]
        simp only [Polynomial.map_monomial, Polynomial.aeval_monomial]
        rw [mul_apply_eq_comp, mul_apply_eq_comp, hpow, Module.algebraMap_end_apply,
          Module.algebraMap_end_apply, TensorProduct.tmul_smul, algebraMap_smul]
    rw [haeval, minpoly.aeval, LinearMap.zero_apply, TensorProduct.tmul_zero, LinearMap.zero_apply]
  | add z₁ z₂ ih₁ ih₂ => simp only [map_add, LinearMap.zero_apply, ih₁, ih₂, add_zero]

private theorem commute_of_mem_adjoin {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    {x a b : B} (ha : a ∈ Algebra.adjoin R {x}) (hb : b ∈ Algebra.adjoin R {x}) :
    Commute a b := by
  refine Algebra.adjoin_induction (p := fun u _ ↦ Commute u b)
    (fun u hu ↦ by
      rw [Set.mem_singleton_iff.mp hu]
      exact Algebra.commute_of_mem_adjoin_self hb)
    (fun r ↦ Algebra.commute_algebraMap_left r b)
    (fun u v _ _ hu hv ↦ hu.add_left hv)
    (fun u v _ _ hu hv ↦ hu.mul_left hv) ha

private theorem exists_isNilpotent_isSemisimple_deriv_of_algClosed {K A N : Type*}
    [Field K] [CharZero K] [Field A] [Algebra K A] [IsAlgClosed A]
    [LieRing N] [LieAlgebra K N] [FiniteDimensional K N] (D : LieDerivation K N N) :
    ∃ N_D S_D : LieDerivation K N N, IsNilpotent (N_D : Module.End K N) ∧
      Module.End.IsSemisimple (S_D : Module.End K N) ∧ D = N_D + S_D := by
  obtain ⟨n, hn_mem, s, hs_mem, hn_nil, hs_ss, hDns⟩ :=
    Module.End.exists_isNilpotent_isSemisimple (f := (D : Module.End K N))
  obtain ⟨N_A, S_A, hNA_mem, hSA_mem, hNA_nil, hSA_ss, hDSA⟩ :=
    LieDerivation.exists_isNilpotent_isSemisimple (D.baseChange A)
  have hcomm_A : Commute (n.baseChange A) (s.baseChange A) := by
    have hc : Commute n s := commute_of_mem_adjoin hn_mem hs_mem
    change (n.baseChange A) * (s.baseChange A) = (s.baseChange A) * (n.baseChange A)
    rw [← LinearMap.baseChange_mul, ← LinearMap.baseChange_mul, hc.eq]
  have hcomm_NA_SA : Commute (N_A : Module.End A (A ⊗[K] N))
      (S_A : Module.End A (A ⊗[K] N)) :=
    commute_of_mem_adjoin hNA_mem hSA_mem
  have hsum_eq : n.baseChange A + s.baseChange A =
      (N_A : Module.End A (A ⊗[K] N)) + (S_A : Module.End A (A ⊗[K] N)) := by
    rw [← LinearMap.baseChange_add, ← hDns, ← LieDerivation.baseChange_toLinearMap, hDSA,
      LieDerivation.coe_add_linearMap]
  have hs_eq_SA : s.baseChange A = (S_A : Module.End A (A ⊗[K] N)) :=
    (Module.End.isNilpotent_isSemisimple_unique (hn_nil.map (Module.End.baseChangeHom K A N))
      (baseChange_isSemisimple hs_ss) hNA_nil hSA_ss hcomm_A hcomm_NA_SA hsum_eq).2
  have hs_leib : ∀ x y : N, s ⁅x, y⁆ = ⁅x, s y⁆ - ⁅y, s x⁆ := fun x y ↦ by
    let lhsMap : N →ₗ[K] N :=
      { toFun := fun u ↦ s ⁅u, y⁆, map_add' := fun _ _ ↦ by rw [add_lie, map_add],
        map_smul' := fun _ _ ↦ by rw [smul_lie, map_smul, RingHom.id_apply] }
    let rhsMap : N →ₗ[K] N :=
      { toFun := fun u ↦ ⁅u, s y⁆ - ⁅y, s u⁆,
        map_add' := fun _ _ ↦ by rw [add_lie, map_add, lie_add]; abel,
        map_smul' := fun _ _ ↦ by rw [smul_lie, map_smul, lie_smul, RingHom.id_apply, smul_sub] }
    suffices hmap : lhsMap = rhsMap from LinearMap.congr_fun hmap x
    apply LinearMap.baseChangeHom_injective K N A
    refine LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul a u =>
      have hleib := congrArg (fun w : A ⊗[K] N ↦ a • w)
        (S_A.leibniz' ((1 : A) ⊗ₜ[K] u) ((1 : A) ⊗ₜ[K] y))
      simp only [← hs_eq_SA, LinearMap.baseChangeHom_apply, LinearMap.baseChange_tmul,
        LieAlgebra.ExtendScalars.bracket_tmul, smul_sub, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one] at hleib ⊢
      rw [← TensorProduct.tmul_sub] at hleib
      exact hleib
    | add z₁ z₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  let S_D : LieDerivation K N N := ⟨s, hs_leib⟩
  have hND_eq : ((D - S_D : LieDerivation K N N) : Module.End K N) = n := by
    rw [LieDerivation.coe_sub_linearMap]; change (D : Module.End K N) - s = n
    rw [hDns, add_sub_cancel_right]
  refine ⟨D - S_D, S_D, hND_eq ▸ hn_nil, hs_ss, (sub_add_cancel D S_D).symm⟩

private theorem exists_isNilpotent_isSemisimple_deriv_charZero {K N : Type*}
    [Field K] [CharZero K] [LieRing N] [LieAlgebra K N] [FiniteDimensional K N]
    (D : LieDerivation K N N) :
    ∃ N_D S_D : LieDerivation K N N, IsNilpotent (N_D : Module.End K N) ∧
      Module.End.IsSemisimple (S_D : Module.End K N) ∧ D = N_D + S_D :=
  exists_isNilpotent_isSemisimple_deriv_of_algClosed (A := AlgebraicClosure K) D

/-- Over a field of characteristic zero, every finite-dimensional Lie algebra that is not
characteristically nilpotent admits a nonzero derivation acting semisimply. -/
theorem exists_nonzero_semisimple_derivation {K N : Type*}
    [Field K] [CharZero K] [LieRing N] [LieAlgebra K N] [FiniteDimensional K N]
    (hNotCharNil : ¬ IsCharacteristicallyNilpotent K N) :
    ∃ D₀ : LieDerivation K N N, Module.End.IsSemisimple (D₀ : Module.End K N) ∧ D₀ ≠ 0 := by
  by_contra! hall; apply hNotCharNil
  rw [isCharacteristicallyNilpotent_iff, LieAlgebra.isNilpotent_iff_forall (R := K)]
  intro D
  obtain ⟨N_D, S_D, hnil, hss, rfl⟩ := exists_isNilpotent_isSemisimple_deriv_charZero D
  rw [hall S_D hss, add_zero]; exact isNilpotent_ad_derivation_of_isNilpotent hnil

private theorem eq_zero_of_isNilpotent_ad_add_smul_derivation {K N₀ : Type*} [Field K]
    [LieRing N₀] [LieAlgebra K N₀] [LieRing.IsNilpotent N₀] {D₀ : LieDerivation K N₀ N₀}
    (hD₀_ss : Module.End.IsSemisimple (D₀ : Module.End K N₀)) (hD₀_ne : D₀ ≠ 0)
    (x₀ : N₀) (t : K)
    (hnil : IsNilpotent ((LieAlgebra.ad K N₀ x₀ : Module.End K N₀) +
      t • (D₀ : Module.End K N₀))) : t = 0 := by
  by_contra ht0
  let f : Module.End K N₀ := (LieAlgebra.ad K N₀ x₀ : Module.End K N₀) +
    t • (D₀ : Module.End K N₀)
  obtain ⟨k, hk⟩ := hnil
  have hD₀_lcs : ∀ (r : ℕ) (w : N₀),
      w ∈ LieModule.lowerCentralSeries K N₀ N₀ r →
      D₀ w ∈ LieModule.lowerCentralSeries K N₀ N₀ r := fun r ↦ by
    induction r with
    | zero => intro _ _; simp
    | succ r ih =>
      intro w hw
      rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
        LieSubmodule.lieIdeal_oper_eq_linear_span'] at hw
      refine Submodule.span_induction
        (p := fun z _ ↦ D₀ z ∈ LieModule.lowerCentralSeries K N₀ N₀ (r + 1))
        ?_ (by rw [map_zero]; exact zero_mem _)
        (fun a b _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
        (fun c a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hw
      rintro _ ⟨a, -, b, hb, rfl⟩
      rw [D₀.apply_lie_eq_add, LieModule.lowerCentralSeries_succ]
      exact add_mem (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (ih b hb))
        (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hb)
  have hdown : ∀ (d r : ℕ),
      (∀ w ∈ LieModule.lowerCentralSeries K N₀ N₀ (d - r), D₀ w = 0) →
      ∀ w ∈ LieModule.lowerCentralSeries K N₀ N₀ (d - (r + 1)), D₀ w = 0 := by
    intro d r hvanish
    let Lr := LieModule.lowerCentralSeries K N₀ N₀ (d - (r + 1))
    let Lnext := LieModule.lowerCentralSeries K N₀ N₀ (d - r)
    have hLnext_le : Lnext ≤ Lr := by
      obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show d - (r + 1) ≤ d - r by omega)
      dsimp [Lnext, Lr]; rw [hs]; clear hs
      induction s with
      | zero => exact le_rfl
      | succ s ihs =>
        have hstep : LieModule.lowerCentralSeries K N₀ N₀ (d - (r + 1) + (s + 1)) ≤
            LieModule.lowerCentralSeries K N₀ N₀ (d - (r + 1) + s) := by
          rw [← Nat.add_assoc, LieModule.lowerCentralSeries_succ]
          exact LieSubmodule.lie_le_right _ _
        exact hstep.trans ihs
    have hbr_mem : ∀ w ∈ Lr, ⁅x₀, w⁆ ∈ Lnext := fun w hw ↦ by
      have h1 : ⁅x₀, w⁆ ∈ LieModule.lowerCentralSeries K N₀ N₀ (d - (r + 1) + 1) := by
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x₀) hw
      rcases Nat.eq_zero_or_pos (d - r) with hdr | hdr
      · dsimp [Lnext]; rw [hdr, LieModule.lowerCentralSeries_zero]; trivial
      · have heq : d - (r + 1) + 1 = d - r := by omega
        dsimp [Lnext]; rwa [heq] at h1
    let d₀End : Module.End K N₀ := (D₀ : Module.End K N₀)
    have hD_inv : Lr.toSubmodule ∈ d₀End.invtSubmodule := by
      rw [Module.End.mem_invtSubmodule]; exact fun w hw ↦ hD₀_lcs (d - (r + 1)) w hw
    have hDm_all : ∀ (j : ℕ) (w : N₀), w ∈ Lr → (d₀End ^ j) w ∈ Lr := fun j ↦ by
      induction j with
      | zero => intro _ hw; exact hw
      | succ s ihs => intro w hw; rw [pow_succ', mul_apply_eq_comp]; exact hD₀_lcs _ _ (ihs w hw)
    have hiter : ∀ (m : ℕ) (w : N₀), w ∈ Lr →
        (f ^ m) w - t ^ m • ((d₀End ^ m) w) ∈ Lnext := fun m ↦ by
      induction m with
      | zero => intro _ _; simp
      | succ m ih =>
        intro w hw
        obtain ⟨u, hu, heq⟩ : ∃ u ∈ Lnext, (f ^ m) w = t ^ m • ((d₀End ^ m) w) + u :=
          ⟨(f ^ m) w - t ^ m • ((d₀End ^ m) w), ih w hw, by abel⟩
        rw [pow_succ', mul_apply_eq_comp, heq, map_add]
        have hf1 : f (t ^ m • ((d₀End ^ m) w)) =
            t ^ m • ⁅x₀, (d₀End ^ m) w⁆ + t ^ (m + 1) • ((d₀End ^ (m + 1)) w) := by
          change ⁅x₀, t ^ m • ((d₀End ^ m) w)⁆ + t • D₀ (t ^ m • ((d₀End ^ m) w)) = _
          rw [lie_smul, map_smul, smul_smul, ← pow_succ']
          congr 2; rw [pow_succ', mul_apply_eq_comp]; rfl
        have hf2 : f u = ⁅x₀, u⁆ := by
          change ⁅x₀, u⁆ + t • D₀ u = ⁅x₀, u⁆; rw [hvanish u hu, smul_zero, add_zero]
        rw [hf1, hf2]
        have hdiff : t ^ m • ⁅x₀, (d₀End ^ m) w⁆ + t ^ (m + 1) • ((d₀End ^ (m + 1)) w) +
            ⁅x₀, u⁆ - t ^ (m + 1) • ((d₀End ^ (m + 1)) w) =
            t ^ m • ⁅x₀, (d₀End ^ m) w⁆ + ⁅x₀, u⁆ := by abel
        rw [hdiff]
        exact Lnext.add_mem (Lnext.smul_mem _ (hbr_mem _ (hDm_all m w hw)))
          (hbr_mem u (hLnext_le hu))
    let gLr : Module.End K Lr := d₀End.restrict ((Module.End.mem_invtSubmodule _).mp hD_inv)
    have hgLr_nil : IsNilpotent gLr := by
      refine ⟨k + 1, LinearMap.ext fun ⟨w, hw⟩ ↦ Subtype.ext ?_⟩
      have hmem := hiter k w hw
      rw [hk, LinearMap.zero_apply, zero_sub, neg_mem_iff] at hmem
      have hpow_mem : (d₀End ^ k) w ∈ Lnext := by
        have hsmul := Lnext.smul_mem (t ^ k)⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ (pow_ne_zero k ht0), one_smul] at hsmul
      have hpow_eq : ((gLr ^ (k + 1)) ⟨w, hw⟩ : N₀) = D₀ ((d₀End ^ k) w) := by
        have h1 : ∀ (j : ℕ) (z : Lr), ((gLr ^ j) z : N₀) = (d₀End ^ j) (z : N₀) := fun j ↦ by
          induction j with
          | zero => intro _; rfl
          | succ j ihj =>
            intro z; rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
            change D₀ ((gLr ^ j) z : N₀) = D₀ ((d₀End ^ j) (z : N₀)); rw [ihj]
        rw [h1, pow_succ', mul_apply_eq_comp]; rfl
      rw [hpow_eq, hvanish _ hpow_mem]; rfl
    exact fun w hw ↦ congrArg Subtype.val
      (LinearMap.congr_fun (eq_zero_of_isNilpotent_of_isSemisimple hgLr_nil (hD₀_ss.restrict _))
        ⟨w, hw⟩)
  obtain ⟨d, hd⟩ := LieModule.IsNilpotent.nilpotent K N₀ N₀
  have hall_vanish : ∀ r : ℕ, ∀ w ∈ LieModule.lowerCentralSeries K N₀ N₀ (d - r), D₀ w = 0 :=
    fun r ↦ by
    induction r with
    | zero =>
      intro w hw; rw [Nat.sub_zero, hd, LieSubmodule.mem_bot] at hw; subst hw; exact map_zero D₀
    | succ r ih => exact hdown d r ih
  apply hD₀_ne; refine LieDerivation.ext fun w ↦ hall_vanish d w ?_
  rw [Nat.sub_self, LieModule.lowerCentralSeries_zero]; trivial

/-! ### 3. General product extensions `(N₀ × FavreN7 K) ⋊ K` -/

/-- Semidirect extension `(N₀ × FavreN7 K) ⋊⁅(prodDeriv D₀ D₇).lineHom⁆ K`. -/
abbrev ExtProd (K N₀ : Type*) [CommRing K] [LieRing N₀] [LieAlgebra K N₀]
    (D₀ : LieDerivation K N₀ N₀) (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K)) :=
  (N₀ × FavreN7 K) ⋊⁅(prodDeriv D₀ D₇).lineHom⁆ K

/-- Dimension of `ExtProd K N₀ D₀ D₇`. -/
theorem finrank_extProd {K N₀ : Type*} [Field K] [LieRing N₀] [LieAlgebra K N₀]
    [FiniteDimensional K N₀]
    (D₀ : LieDerivation K N₀ N₀) (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K)) :
    Module.finrank K (ExtProd K N₀ D₀ D₇) = Module.finrank K N₀ + 8 := by
  rw [(LieAlgebra.SemiDirectSum.toProdl _).finrank_eq, Module.finrank_prod,
    Module.finrank_prod, finrank_favreN7 K, Module.finrank_self K]

private theorem isSemisimple_bot (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    LieAlgebra.IsSemisimple K (⊥ : LieSubalgebra K L) := by
  let _ : Subsingleton (⊥ : LieSubalgebra K L) := LieSubalgebra.subsingleton_bot
  exact ⟨Subsingleton.elim _ _, fun I hI ↦ False.elim (hI.1 (Subsingleton.elim I ⊥)),
    fun I hI ↦ False.elim (hI.1 (Subsingleton.elim I ⊥))⟩

private theorem isSemisimple_zero_end (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    Module.End.IsSemisimple (0 : Module.End K V) :=
  TauCeti.isSemisimple_of_iSup_eigenspace_eq_top
    (eq_top_iff.mpr fun _ _ ↦ Submodule.mem_iSup_of_mem 0 (by simp))

private theorem isSemisimple_smul_end {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {f : Module.End K V} (hf : f.IsSemisimple) (c : K) : (c • f).IsSemisimple := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul]; exact isSemisimple_zero_end K V
  · rw [Module.End.isSemisimple_iff] at hf ⊢
    intro W hW
    have hWf : W ∈ f.invtSubmodule := by
      rw [Module.End.mem_invtSubmodule] at hW ⊢
      intro x hx; simpa [smul_smul, inv_mul_cancel₀ hc] using W.smul_mem c⁻¹ (hW hx)
    obtain ⟨U, hUf, hUcompl⟩ := hf W hWf
    refine ⟨U, ?_, hUcompl⟩
    rw [Module.End.mem_invtSubmodule] at hUf ⊢
    exact fun x hx ↦ U.smul_mem c (hUf hx)

private def extProdKerEquiv {K N₀ : Type*} [CommRing K] [LieRing N₀] [LieAlgebra K N₀]
    (D₀ : LieDerivation K N₀ N₀) (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K)) :
    (LieAlgebra.SemiDirectSum.projr (prodDeriv D₀ D₇).lineHom).ker ≃ₗ⁅K⁆ (N₀ × FavreN7 K) :=
  let ψ := (prodDeriv D₀ D₇).lineHom
  { toFun := fun z ↦ z.1.left
    invFun := fun x ↦ ⟨LieAlgebra.SemiDirectSum.inl ψ x, rfl⟩
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    map_lie' := fun {z₁ z₂} ↦ by
      have hr₁ : z₁.1.right = 0 := z₁.2; have hr₂ : z₂.1.right = 0 := z₂.2
      change ⁅z₁.1.left, z₂.1.left⁆ + ψ z₁.1.right z₂.1.left - ψ z₂.1.right z₁.1.left = _
      simp [hr₁, hr₂]
    left_inv := fun ⟨⟨l, r⟩, hr⟩ ↦ by have hr0 : r = 0 := hr; subst hr0; rfl
    right_inv := fun _ ↦ rfl }

private theorem isSolvable_extProd {K N₀ : Type*} [Field K] [LieRing N₀] [LieAlgebra K N₀]
    [LieRing.IsNilpotent N₀]
    (D₀ : LieDerivation K N₀ N₀) (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K)) :
    LieAlgebra.IsSolvable (ExtProd K N₀ D₀ D₇) := by
  have _ : LieRing.IsNilpotent (N₀ × FavreN7 K) := lieRing_isNilpotent_prod
  have hker : LieAlgebra.IsSolvable
      (LieAlgebra.SemiDirectSum.projr (prodDeriv D₀ D₇).lineHom).ker :=
    (LieAlgebra.solvable_iff_equiv_solvable (extProdKerEquiv D₀ D₇)).mpr inferInstance
  exact LieAlgebra.isSolvable_of_isSolvable_ker hker (LieAlgebra.ofAbelianIsSolvable K)

private theorem nilradical_extProd {K N₀ : Type*} [Field K] [LieRing N₀]
    [LieAlgebra K N₀] [LieRing.IsNilpotent N₀] {D₀ : LieDerivation K N₀ N₀}
    (hD₀_ss : Module.End.IsSemisimple (D₀ : Module.End K N₀)) (hD₀_ne : D₀ ≠ 0)
    (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K)) :
    TauCeti.LieAlgebra.nilradical K (ExtProd K N₀ D₀ D₇) =
      (LieAlgebra.SemiDirectSum.projr (prodDeriv D₀ D₇).lineHom).ker := by
  have _ : LieRing.IsNilpotent (N₀ × FavreN7 K) := lieRing_isNilpotent_prod
  let ψ := (prodDeriv D₀ D₇).lineHom
  let I : LieIdeal K (ExtProd K N₀ D₀ D₇) := (LieAlgebra.SemiDirectSum.projr ψ).ker
  refine le_antisymm ?_ ?_
  · intro z hz
    obtain ⟨k, hk⟩ := TauCeti.LieAlgebra.isNilpotent_ad_of_mem_nilradical hz
    let f₀ : Module.End K N₀ :=
      (LieAlgebra.ad K N₀ z.left.1 : Module.End K N₀) + z.right • (D₀ : Module.End K N₀)
    have hf₀_pow : ∀ (m : ℕ) (w : N₀),
        (((LieAlgebra.ad K (ExtProd K N₀ D₀ D₇) z :
          Module.End K (ExtProd K N₀ D₀ D₇)) ^ m) (LieAlgebra.SemiDirectSum.inl ψ (w, 0))) =
          LieAlgebra.SemiDirectSum.inl ψ ((f₀ ^ m) w, 0) := fun m ↦ by
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro w; rw [pow_succ', mul_apply_eq_comp, ih w, LieAlgebra.ad_apply]
        refine LieAlgebra.SemiDirectSum.ext (Prod.ext ?_ ?_) ?_
        · rw [pow_succ', mul_apply_eq_comp]
          change (⁅z.left, ((f₀ ^ m) w, (0 : FavreN7 K))⁆ +
            ψ z.right ((f₀ ^ m) w, (0 : FavreN7 K)) - ψ 0 z.left).1 = f₀ ((f₀ ^ m) w)
          simp [ψ, prodDeriv_apply, f₀]
        · change (⁅z.left, ((f₀ ^ m) w, (0 : FavreN7 K))⁆ +
            ψ z.right ((f₀ ^ m) w, (0 : FavreN7 K)) - ψ 0 z.left).2 = 0
          simp [ψ, prodDeriv_apply]
        · change ⁅z.right, (0 : K)⁆ = 0; rw [lie_zero]
    have hf₀_nil : IsNilpotent f₀ := ⟨k, LinearMap.ext fun w ↦ by
      have h0 := congrArg (fun p : ExtProd K N₀ D₀ D₇ ↦ p.left.1)
        (LinearMap.congr_fun hk (LieAlgebra.SemiDirectSum.inl ψ (w, 0)))
      rw [hf₀_pow k w, LinearMap.zero_apply] at h0; exact h0⟩
    change z.right = 0
    exact eq_zero_of_isNilpotent_ad_add_smul_derivation hD₀_ss hD₀_ne z.left.1 z.right hf₀_nil
  · exact LieIdeal.le_nilradical K (ExtProd K N₀ D₀ D₇) I
      (extProdKerEquiv D₀ D₇).injective.lieAlgebra_isNilpotent

/-- Whenever `D₀` is a nonzero semisimple derivation of `N₀`, `ExtProd K N₀ D₀ D₇` is a solvable
extension of `N₀ × FavreN7 K`. -/
theorem isSolvableExtension_extProd {K N₀ : Type*} [Field K] [LieRing N₀]
    [LieAlgebra K N₀] [FiniteDimensional K N₀] [LieRing.IsNilpotent N₀]
    {D₀ : LieDerivation K N₀ N₀}
    (hD₀_ss : Module.End.IsSemisimple (D₀ : Module.End K N₀)) (hD₀_ne : D₀ ≠ 0)
    (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K)) :
    IsSolvableExtension K (N₀ × FavreN7 K) (ExtProd K N₀ D₀ D₇) := by
  refine ⟨⟨inferInstance, ⟨?_⟩⟩, isSolvable_extProd D₀ D₇⟩
  rw [nilradical_extProd hD₀_ss hD₀_ne D₇]; exact extProdKerEquiv D₀ D₇

/-- With zero derivation on `FavreN7 K`, `ExtProd K N₀ D₀ 0` is a split Lie algebra. -/
theorem isSplitLieAlgebra_extProd_zero {K N₀ : Type*} [Field K] [LieRing N₀]
    [LieAlgebra K N₀] [FiniteDimensional K N₀] [LieRing.IsNilpotent N₀]
    {D₀ : LieDerivation K N₀ N₀}
    (hD₀_ss : Module.End.IsSemisimple (D₀ : Module.End K N₀)) (hD₀_ne : D₀ ≠ 0) :
    IsSplitLieAlgebra K (ExtProd K N₀ D₀ 0) := by
  let ψ := (prodDeriv D₀ (0 : LieDerivation K (FavreN7 K) (FavreN7 K))).lineHom
  let T : LieSubalgebra K (ExtProd K N₀ D₀ 0) := (LieAlgebra.SemiDirectSum.inr ψ).range
  have hT_ab : IsLieAbelian T :=
    (lie_abelian_iff_equiv_lie_abelian
      (LieEquiv.ofInjective (LieAlgebra.SemiDirectSum.inr ψ)
        (fun _ _ h ↦ congrArg LieAlgebra.SemiDirectSum.right h))).mp inferInstance
  refine ⟨inferInstance, ⊥, T, isSemisimple_bot K _, hT_ab, ?_, ?_, ?_⟩
  · rw [LieSubalgebra.bot_toSubmodule, bot_sup_eq, nilradical_extProd hD₀_ss hD₀_ne 0, sup_comm]
    exact (LieAlgebra.SemiDirectSum.isCompl_ker_projr_range_inr (ψ := ψ)).codisjoint.eq_top
  · intro _ _ s hs; rw [LieSubalgebra.mem_bot] at hs; subst hs; exact lie_zero _
  · rintro _ ⟨c, rfl⟩
    let eProd := LieAlgebra.SemiDirectSum.toProdl ψ
    have had_eq : LieAlgebra.ad K (ExtProd K N₀ D₀ 0) (LieAlgebra.SemiDirectSum.inr ψ c) =
        eProd.symm.conj
          (((c • (D₀ : Module.End K N₀)).prodMap (0 : Module.End K (FavreN7 K))).prodMap
            (0 : Module.End K K)) := by
      refine LinearMap.ext fun ⟨⟨x, y⟩, r⟩ ↦ ?_
      simp only [LinearEquiv.conj_apply]
      refine LieAlgebra.SemiDirectSum.ext (Prod.ext ?_ ?_) ?_
      · change (⁅(0 : N₀ × FavreN7 K), (x, y)⁆ + ψ c (x, y) - ψ r 0).1 = c • D₀ x
        simp [ψ, prodDeriv_apply]
      · change (⁅(0 : N₀ × FavreN7 K), (x, y)⁆ + ψ c (x, y) - ψ r 0).2 = 0
        simp [ψ, prodDeriv_apply]
      · change ⁅c, r⁆ = 0; exact trivial_lie_zero K K c r
    refine ⟨had_eq ▸ isSemisimple_conj_end eProd.symm
      (((isSemisimple_smul_end hD₀_ss c).prodMap (isSemisimple_zero_end K _)).prodMap
        (isSemisimple_zero_end K K)), fun hne had0 ↦ hne ?_⟩
    have hc0 : c = 0 := by
      by_contra hc; apply hD₀_ne; refine LieDerivation.ext fun x ↦ ?_
      rw [LieDerivation.coe_zero, Pi.zero_apply]
      have h0 := congrArg (fun p : ExtProd K N₀ D₀ 0 ↦ p.left.1)
        (LinearMap.congr_fun had0 (LieAlgebra.SemiDirectSum.inl ψ (x, 0)))
      change (⁅(0 : N₀ × FavreN7 K), (x, (0 : FavreN7 K))⁆ +
        ψ c (x, (0 : FavreN7 K)) - ψ 0 0).1 = 0 at h0
      simp only [ψ, zero_lie, map_zero, sub_zero, zero_add, LieDerivation.lineHom_apply,
        LieDerivation.smul_apply, prodDeriv_apply, Prod.smul_fst, smul_eq_zero,
        or_iff_right hc] at h0
      exact h0
    subst hc0; exact map_zero _

/-- With the outer derivation `favreOuterNonCentralDeriv K`, `ExtProd` is not split. -/
theorem not_isSplitLieAlgebra_extProd_outer {K N₀ : Type*} [Field K] [CharZero K]
    [LieRing N₀] [LieAlgebra K N₀] [LieRing.IsNilpotent N₀]
    {D₀ : LieDerivation K N₀ N₀}
    (hD₀_ss : Module.End.IsSemisimple (D₀ : Module.End K N₀)) (hD₀_ne : D₀ ≠ 0) :
    ¬ IsSplitLieAlgebra K (ExtProd K N₀ D₀ (favreOuterNonCentralDeriv K)) := by
  intro hSplit
  let L := ExtProd K N₀ D₀ (favreOuterNonCentralDeriv K)
  let ψ := (prodDeriv D₀ (favreOuterNonCentralDeriv K)).lineHom
  rcases hSplit with ⟨_, S, T, hS_ss, hT_ab, hsup, _, had⟩
  have hS_bot : S = ⊥ := by
    have _ : LieAlgebra.IsSolvable L := isSolvable_extProd D₀ (favreOuterNonCentralDeriv K)
    have hS_sol : LieAlgebra.IsSolvable S :=
      (show Function.Injective S.incl from Subtype.val_injective).lieAlgebra_isSolvable
    have htop_sol : LieAlgebra.IsSolvable (⊤ : LieIdeal K S) :=
      (LieAlgebra.solvable_iff_equiv_solvable (LieIdeal.topEquiv (R := K) (L := S))).mpr hS_sol
    have hrad_top : LieAlgebra.radical K S = ⊤ :=
      eq_top_iff.mpr fun s _ ↦
        (le_sSup htop_sol : (⊤ : LieIdeal K S) ≤ LieAlgebra.radical K S) (LieSubmodule.mem_top s)
    have hrad_bot : LieAlgebra.radical K S = ⊥ := by
      have _ : LieAlgebra.IsSemisimple K S := hS_ss
      exact LieAlgebra.HasTrivialRadical.radical_eq_bot
    rw [eq_bot_iff]; intro s hs
    have hs_mem : (⟨s, hs⟩ : S) ∈ (⊥ : LieIdeal K S) := by rw [← hrad_bot, hrad_top]; trivial
    exact congrArg Subtype.val ((LieSubmodule.mem_bot _).mp hs_mem)
  rw [hS_bot, LieSubalgebra.bot_toSubmodule, bot_sup_eq] at hsup
  have hT_ne : T.toSubmodule ≠ ⊥ := by
    intro hT_bot
    rw [hT_bot, bot_sup_eq, nilradical_extProd hD₀_ss hD₀_ne (favreOuterNonCentralDeriv K)] at hsup
    have h1_mem : LieAlgebra.SemiDirectSum.inr ψ (1 : K) ∈
        (LieAlgebra.SemiDirectSum.projr ψ).ker.toSubmodule := hsup ▸ Submodule.mem_top
    exact one_ne_zero (h1_mem : (1 : K) = 0)
  obtain ⟨t, htT, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT_ne
  have hdisj := disjoint_toric_nilradical_of_isSplit (L := L) had
  have ht_not_nil : t ∉ TauCeti.LieAlgebra.nilradical K L := fun htn ↦
    ht0 ((Submodule.mem_bot _).mp (hdisj.le_bot ⟨htT, htn⟩))
  rw [nilradical_extProd hD₀_ss hD₀_ne (favreOuterNonCentralDeriv K)] at ht_not_nil
  have hc_ne : t.right ≠ 0 := ht_not_nil
  let W₇ : Submodule K L :=
    { carrier := { p : L | p.left.1 = 0 ∧ p.right = 0 }, zero_mem' := ⟨rfl, rfl⟩,
      add_mem' := fun {a b} ha hb ↦
        ⟨by change (a.left + b.left).1 = 0; rw [Prod.fst_add, ha.1, hb.1, add_zero],
         by change a.right + b.right = 0; rw [ha.2, hb.2, add_zero]⟩,
      smul_mem' := fun r {a} ha ↦
        ⟨by change (r • a.left).1 = 0; rw [Prod.smul_fst, ha.1, smul_zero],
         by change r * a.right = 0; rw [ha.2, mul_zero]⟩ }
  have hW₇_inv : W₇ ∈ (LieAlgebra.ad K L t).invtSubmodule := by
    rw [Module.End.mem_invtSubmodule]; intro p hp; rw [Submodule.mem_comap]
    refine ⟨?_, ?_⟩
    · change (⁅t.left, p.left⁆ + ψ t.right p.left - ψ p.right t.left).1 = 0
      simp [ψ, prodDeriv_apply, hp.1, hp.2]
    · change ⁅t.right, p.right⁆ = 0; rw [hp.2, lie_zero]
  let eW₇ : FavreN7 K ≃ₗ[K] W₇ :=
    { toFun := fun y ↦ ⟨LieAlgebra.SemiDirectSum.inl ψ (0, y), ⟨rfl, rfl⟩⟩,
      invFun := fun p ↦ p.1.left.2,
      map_add' := fun _ _ ↦ Subtype.ext
        (LieAlgebra.SemiDirectSum.ext (Prod.ext (add_zero 0).symm rfl) (add_zero 0).symm),
      map_smul' := fun c _ ↦ Subtype.ext
        (LieAlgebra.SemiDirectSum.ext (Prod.ext (smul_zero c).symm rfl) (smul_zero c).symm),
      left_inv := fun _ ↦ rfl,
      right_inv := fun ⟨⟨⟨x₀, y⟩, r⟩, hx₀, hr⟩ ↦ by
        obtain rfl : x₀ = 0 := hx₀; obtain rfl : r = 0 := hr; rfl }
  let D₇ : LieDerivation K (FavreN7 K) (FavreN7 K) :=
    LieDerivation.ad K (FavreN7 K) t.left.2 + t.right • favreOuterNonCentralDeriv K
  have hD₇_conj : (D₇ : Module.End K (FavreN7 K)) =
      eW₇.symm.conj ((LieAlgebra.ad K L t).restrict
        ((Module.End.mem_invtSubmodule _).mp hW₇_inv)) := by
    refine LinearMap.ext fun y ↦ ?_
    simp only [LinearEquiv.conj_apply, LinearEquiv.symm_symm, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearMap.restrict_apply]
    change (LieDerivation.ad K (FavreN7 K) t.left.2 + t.right • favreOuterNonCentralDeriv K) y =
      (⁅t, LieAlgebra.SemiDirectSum.inl ψ (0, y)⁆).left.2
    simp only [ψ, prodDeriv_apply, LieAlgebra.SemiDirectSum.lie_eq_mk,
      LieAlgebra.SemiDirectSum.inl_eq_mk, LieDerivation.add_apply, LieDerivation.smul_apply,
      LieDerivation.lineHom_apply, LieAlgebra.Prod.bracket_apply, Prod.snd_add,
      Prod.smul_snd, map_zero, LieDerivation.zero_apply, sub_zero]
    simp
  have hD₇_ss : Module.End.IsSemisimple (D₇ : Module.End K (FavreN7 K)) :=
    hD₇_conj ▸ isSemisimple_conj_end eW₇.symm ((had t htT).1.restrict _)
  have hD₇_nil : IsNilpotent (D₇ : Module.End K (FavreN7 K)) :=
    forall_isNilpotent_derivation_of_isCharacteristicallyNilpotent
      (by rw [isCharacteristicallyNilpotent_iff]; infer_instance)
      (by rw [finrank_favreN7]; omega) D₇
  have hD₇_zero : D₇ = 0 := LieDerivation.ext fun y ↦
    LinearMap.congr_fun (eq_zero_of_isNilpotent_of_isSemisimple hD₇_nil hD₇_ss) y
  have hout_in : favreOuterNonCentralDeriv K ∈ LieDerivation.innerIdeal K (FavreN7 K) := by
    have h1 : t.right • favreOuterNonCentralDeriv K =
        -LieDerivation.ad K (FavreN7 K) t.left.2 := eq_neg_of_add_eq_zero_right hD₇_zero
    have heq : favreOuterNonCentralDeriv K =
        LieDerivation.ad K (FavreN7 K) (-t.right⁻¹ • t.left.2) := by
      calc favreOuterNonCentralDeriv K
          = (t.right⁻¹ * t.right) • favreOuterNonCentralDeriv K := by
            rw [inv_mul_cancel₀ hc_ne, one_smul]
        _ = t.right⁻¹ • (t.right • favreOuterNonCentralDeriv K) := mul_smul _ _ _
        _ = t.right⁻¹ • (-LieDerivation.ad K (FavreN7 K) t.left.2) := by rw [h1]
        _ = LieDerivation.ad K (FavreN7 K) (-t.right⁻¹ • t.left.2) := by
            rw [smul_neg, ← neg_smul, map_smul]
    rw [heq]; exact LieDerivation.ad_mem_innerIdeal _
  exact favreOuterNonCentralDeriv_notMem_innerIdeal K hout_in

/-- Semisimple derivation splitting off the `D₀` component on `ExtProd K N₀ D₀ ...`. -/
def extProdM2Deriv {K N₀ : Type*} [CommRing K] [LieRing N₀] [LieAlgebra K N₀]
    (D₀ : LieDerivation K N₀ N₀) :
    LieDerivation K (ExtProd K N₀ D₀ (favreOuterNonCentralDeriv K))
      (ExtProd K N₀ D₀ (favreOuterNonCentralDeriv K)) where
  toLinearMap :=
    { toFun := fun z ↦ ⟨(D₀ z.left.1, 0), 0⟩,
      map_add' := fun z₁ z₂ ↦ LieAlgebra.SemiDirectSum.ext
        (Prod.ext (map_add D₀ _ _) (add_zero 0).symm) (add_zero 0).symm,
      map_smul' := fun c z ↦ LieAlgebra.SemiDirectSum.ext
        (Prod.ext (map_smul D₀ _ _) (smul_zero c).symm) (smul_zero c).symm }
  leibniz' z₁ z₂ := by
    refine LieAlgebra.SemiDirectSum.ext (Prod.ext ?_ ?_) ?_
    · dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      simp only [LieAlgebra.SemiDirectSum.lie_eq_mk, LieAlgebra.SemiDirectSum.sub_eq_mk,
        LieDerivation.lineHom_apply, LieDerivation.smul_apply, prodDeriv_apply,
        LieAlgebra.Prod.bracket_apply, Prod.fst_sub, Prod.fst_add, Prod.smul_fst,
        map_sub, map_add, map_smul, LieDerivation.zero_apply, Prod.fst_zero, zero_smul,
        D₀.apply_lie_eq_sub]
      abel
    · dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      simp [LieAlgebra.SemiDirectSum.lie_eq_mk, LieAlgebra.SemiDirectSum.sub_eq_mk,
        prodDeriv_apply]
    · dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      simp [LieAlgebra.SemiDirectSum.lie_eq_mk, LieAlgebra.SemiDirectSum.sub_eq_mk,
        trivial_lie_zero K K]

@[simp, grind =] theorem extProdM2Deriv_apply {K N₀ : Type*} [CommRing K]
    [LieRing N₀] [LieAlgebra K N₀] (D₀ : LieDerivation K N₀ N₀)
    (z : ExtProd K N₀ D₀ (favreOuterNonCentralDeriv K)) :
    extProdM2Deriv D₀ z = ⟨(D₀ z.left.1, 0), 0⟩ := by simp [extProdM2Deriv]

/-- The `(dim N₀ + 9)`-dimensional Malcev-type splitting of
`ExtProd K N₀ D₀ (favreOuterNonCentralDeriv K)`. -/
abbrev ExtProdM2 (K N₀ : Type*) [CommRing K] [LieRing N₀] [LieAlgebra K N₀]
    (D₀ : LieDerivation K N₀ N₀) :=
  (ExtProd K N₀ D₀ (favreOuterNonCentralDeriv K)) ⋊⁅(extProdM2Deriv D₀).lineHom⁆ K

/-- Canonical embedding into `ExtProdM2 K N₀ D₀`. -/
def extProdToM2 {K N₀ : Type*} [CommRing K] [LieRing N₀] [LieAlgebra K N₀]
    (D₀ : LieDerivation K N₀ N₀) :
    ExtProd K N₀ D₀ (favreOuterNonCentralDeriv K) →ₗ⁅K⁆ ExtProdM2 K N₀ D₀ :=
  LieAlgebra.SemiDirectSum.inl (extProdM2Deriv D₀).lineHom

@[simp, grind =] theorem extProdToM2_apply {K N₀ : Type*} [CommRing K]
    [LieRing N₀] [LieAlgebra K N₀] (D₀ : LieDerivation K N₀ N₀)
    (z : ExtProd K N₀ D₀ (favreOuterNonCentralDeriv K)) :
    extProdToM2 D₀ z = LieAlgebra.SemiDirectSum.inl (extProdM2Deriv D₀).lineHom z := by
  simp [extProdToM2]

/-- Dimension of `ExtProdM2 K N₀ D₀`. -/
theorem finrank_extProdM2 {K N₀ : Type*} [Field K] [LieRing N₀] [LieAlgebra K N₀]
    [FiniteDimensional K N₀] (D₀ : LieDerivation K N₀ N₀) :
    Module.finrank K (ExtProdM2 K N₀ D₀) = Module.finrank K N₀ + 9 := by
  rw [(LieAlgebra.SemiDirectSum.toProdl _).finrank_eq, Module.finrank_prod,
    finrank_extProd, Module.finrank_self K]

private def extProdM2NilIdeal {K N₀ : Type*} [CommRing K] [LieRing N₀] [LieAlgebra K N₀]
    (D₀ : LieDerivation K N₀ N₀) : LieIdeal K (ExtProdM2 K N₀ D₀) where
  carrier := { w : ExtProdM2 K N₀ D₀ | w.left.right + w.right = 0 }
  zero_mem' := add_zero 0
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    calc (a.left.right + b.left.right) + (a.right + b.right) =
        (a.left.right + a.right) + (b.left.right + b.right) := by abel
      _ = 0 := by rw [ha, hb, add_zero]
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change c * a.left.right + c * a.right = 0; rw [← mul_add, ha, mul_zero]
  lie_mem {x m} _ := by
    change (⁅x, m⁆ : ExtProdM2 K N₀ D₀).left.right + ⁅x, m⁆.right = 0
    simp [LieAlgebra.SemiDirectSum.lie_eq_mk, extProdM2Deriv_apply, trivial_lie_zero]

private theorem mem_extProdM2NilIdeal_iff {K N₀ : Type*} [CommRing K] [LieRing N₀]
    [LieAlgebra K N₀] {D₀ : LieDerivation K N₀ N₀} (w : ExtProdM2 K N₀ D₀) :
    w ∈ extProdM2NilIdeal D₀ ↔ w.left.right + w.right = 0 := Iff.rfl

private theorem nilradical_extProdM2 {K N₀ : Type*} [Field K] [CharZero K]
    [LieRing N₀] [LieAlgebra K N₀] [FiniteDimensional K N₀] [LieRing.IsNilpotent N₀]
    {D₀ : LieDerivation K N₀ N₀}
    (hD₀_ss : Module.End.IsSemisimple (D₀ : Module.End K N₀)) (hD₀_ne : D₀ ≠ 0) :
    TauCeti.LieAlgebra.nilradical K (ExtProdM2 K N₀ D₀) = extProdM2NilIdeal D₀ := by
  let U := extProdM2NilIdeal D₀
  let ψM := (extProdM2Deriv D₀).lineHom
  let ψR := (prodDeriv D₀ (favreOuterNonCentralDeriv K)).lineHom
  refine le_antisymm ?_ ?_
  · intro w hw
    obtain ⟨k, hk⟩ := TauCeti.LieAlgebra.isNilpotent_ad_of_mem_nilradical hw
    let f₀ : Module.End K N₀ :=
      (LieAlgebra.ad K N₀ w.left.left.1 : Module.End K N₀) +
        (w.left.right + w.right) • (D₀ : Module.End K N₀)
    have hf₀_pow : ∀ (m : ℕ) (u : N₀),
        (((LieAlgebra.ad K (ExtProdM2 K N₀ D₀) w :
          Module.End K (ExtProdM2 K N₀ D₀)) ^ m)
          (LieAlgebra.SemiDirectSum.inl ψM (LieAlgebra.SemiDirectSum.inl ψR (u, 0)))) =
          LieAlgebra.SemiDirectSum.inl ψM
            (LieAlgebra.SemiDirectSum.inl ψR ((f₀ ^ m) u, 0)) := fun m ↦ by
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro u; rw [pow_succ', mul_apply_eq_comp, ih u, LieAlgebra.ad_apply]
        refine LieAlgebra.SemiDirectSum.ext
          (LieAlgebra.SemiDirectSum.ext (Prod.ext ?_ ?_) ?_) ?_
        · rw [pow_succ', mul_apply_eq_comp]
          change (⁅w.left, LieAlgebra.SemiDirectSum.inl ψR ((f₀ ^ m) u, (0 : FavreN7 K))⁆ +
            ψM w.right (LieAlgebra.SemiDirectSum.inl ψR ((f₀ ^ m) u, (0 : FavreN7 K))) -
            ψM (0 : K) w.left).left.1 = f₀ ((f₀ ^ m) u)
          simp only [ψM, LieAlgebra.SemiDirectSum.lie_eq_mk, LieAlgebra.SemiDirectSum.add_eq_mk,
            LieAlgebra.SemiDirectSum.inl_eq_mk, map_zero, LieDerivation.coe_zero, Pi.zero_apply,
            sub_zero, LieDerivation.lineHom_apply, LieDerivation.smul_apply, prodDeriv_apply,
            extProdM2Deriv_apply, LieAlgebra.Prod.bracket_apply, Prod.fst_add, Prod.smul_fst,
            f₀, LinearMap.add_apply, LieAlgebra.ad_apply, LinearMap.smul_apply, add_smul]
          abel
        · change (⁅w.left, LieAlgebra.SemiDirectSum.inl ψR ((f₀ ^ m) u, (0 : FavreN7 K))⁆ +
            ψM w.right (LieAlgebra.SemiDirectSum.inl ψR ((f₀ ^ m) u, (0 : FavreN7 K))) -
            ψM (0 : K) w.left).left.2 = 0
          simp [ψM, prodDeriv_apply, extProdM2Deriv_apply]
        · change (⁅w.left, LieAlgebra.SemiDirectSum.inl ψR ((f₀ ^ m) u, (0 : FavreN7 K))⁆ +
            ψM w.right (LieAlgebra.SemiDirectSum.inl ψR ((f₀ ^ m) u, (0 : FavreN7 K))) -
            ψM (0 : K) w.left).right = 0
          simp [ψM, extProdM2Deriv_apply]
        · change ⁅w.right, (0 : K)⁆ = 0; rw [lie_zero]
    have hf₀_nil : IsNilpotent f₀ := ⟨k, LinearMap.ext fun u ↦ by
      have h0 := congrArg (fun p : ExtProdM2 K N₀ D₀ ↦ p.left.left.1)
        (LinearMap.congr_fun hk
          (LieAlgebra.SemiDirectSum.inl ψM (LieAlgebra.SemiDirectSum.inl ψR (u, 0))))
      rw [hf₀_pow k u, LinearMap.zero_apply] at h0; exact h0⟩
    exact (mem_extProdM2NilIdeal_iff w).mpr
      (eq_zero_of_isNilpotent_ad_add_smul_derivation hD₀_ss hD₀_ne
        w.left.left.1 (w.left.right + w.right) hf₀_nil)
  · refine LieIdeal.le_nilradical K (ExtProdM2 K N₀ D₀) U ?_
    rw [LieAlgebra.isNilpotent_iff_forall (R := K)]; rintro ⟨w, hwU⟩
    have hw_sum : w.left.right + w.right = 0 := (mem_extProdM2NilIdeal_iff w).mp hwU
    let D₇ : LieDerivation K (FavreN7 K) (FavreN7 K) :=
      LieDerivation.ad K (FavreN7 K) w.left.left.2 + w.left.right • favreOuterNonCentralDeriv K
    have hD₇_nil : IsNilpotent (D₇ : Module.End K (FavreN7 K)) :=
      forall_isNilpotent_derivation_of_isCharacteristicallyNilpotent
        (by rw [isCharacteristicallyNilpotent_iff]; infer_instance)
        (by rw [finrank_favreN7]; omega) D₇
    obtain ⟨k₁, hk₁⟩ := (LieAlgebra.isNilpotent_iff_forall (R := K)).mp
      (inferInstance : LieRing.IsNilpotent N₀) w.left.left.1
    obtain ⟨k₂, hk₂⟩ := hD₇_nil
    refine ⟨max k₁ k₂ + 1, LinearMap.ext fun vSub ↦ ?_⟩
    obtain ⟨v, hvU⟩ := vSub
    have hbr_U : ∀ v₀ : ExtProdM2 K N₀ D₀, v₀.left.right = 0 → v₀.right = 0 →
        ⁅w, v₀⁆ = ⟨⟨(⁅w.left.left.1, v₀.left.left.1⁆, D₇ v₀.left.left.2), 0⟩, 0⟩ :=
      fun v₀ hv₀l hv₀r ↦ by
      refine LieAlgebra.SemiDirectSum.ext
        (LieAlgebra.SemiDirectSum.ext (Prod.ext ?_ ?_) ?_) ?_
      · change (⁅w.left, v₀.left⁆ + ψM w.right v₀.left - ψM v₀.right w.left).left.1 =
          ⁅w.left.left.1, v₀.left.left.1⁆
        simp only [ψM, LieAlgebra.SemiDirectSum.lie_eq_mk, LieAlgebra.SemiDirectSum.add_eq_mk,
          LieDerivation.lineHom_apply, LieDerivation.smul_apply, prodDeriv_apply,
          extProdM2Deriv_apply, LieAlgebra.Prod.bracket_apply, hv₀l, hv₀r,
          LieDerivation.zero_apply, zero_smul, sub_zero]
        calc (⁅w.left.left.1, v₀.left.left.1⁆ + w.left.right • D₀ v₀.left.left.1) +
              w.right • D₀ v₀.left.left.1
            = ⁅w.left.left.1, v₀.left.left.1⁆ +
                (w.left.right + w.right) • D₀ v₀.left.left.1 := by rw [add_smul]; abel
          _ = ⁅w.left.left.1, v₀.left.left.1⁆ := by rw [hw_sum, zero_smul, add_zero]
      · simp only [LieAlgebra.SemiDirectSum.lie_eq_mk, LieAlgebra.SemiDirectSum.add_eq_mk,
          LieAlgebra.SemiDirectSum.sub_eq_mk, LieDerivation.lineHom_apply, LieDerivation.smul_apply,
          prodDeriv_apply, extProdM2Deriv_apply, LieAlgebra.SemiDirectSum.smul_eq_mk,
          LieAlgebra.Prod.bracket_apply, Prod.snd_add, Prod.snd_sub, Prod.smul_snd,
          hv₀l, zero_smul, LieDerivation.zero_apply, smul_zero, sub_zero,
          D₇, LieDerivation.add_apply]
        simp
      · change (⁅w.left, v₀.left⁆ + ψM w.right v₀.left - ψM v₀.right w.left).right = 0
        simp [ψM, extProdM2Deriv_apply, trivial_lie_zero]
      · change ⁅w.right, v₀.right⁆ = 0; exact trivial_lie_zero K K w.right v₀.right
    have hmem0 : ∀ (x : N₀) (y : FavreN7 K), (⟨⟨(x, y), 0⟩, 0⟩ : ExtProdM2 K N₀ D₀) ∈ U :=
      fun _ _ ↦ (mem_extProdM2NilIdeal_iff _).mpr (add_zero 0)
    have hiter : ∀ (m : ℕ) (x : N₀) (y : FavreN7 K),
        (((LieAlgebra.ad K U ⟨w, hwU⟩ : Module.End K U) ^ m)
          ⟨⟨⟨(x, y), 0⟩, 0⟩, hmem0 x y⟩ : ExtProdM2 K N₀ D₀) =
          ⟨⟨((((LieAlgebra.ad K N₀ w.left.left.1 : Module.End K N₀) ^ m) x),
            (((D₇ : Module.End K (FavreN7 K)) ^ m) y)), 0⟩, 0⟩ := fun m ↦ by
      induction m with
      | zero => intro _ _; rfl
      | succ m ihm =>
        intro x y
        rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
        have hstep : (((LieAlgebra.ad K U ⟨w, hwU⟩ : Module.End K U) ^ m)
            ⟨⟨⟨(x, y), 0⟩, 0⟩, hmem0 x y⟩ : U) =
            ⟨⟨⟨(((LieAlgebra.ad K N₀ w.left.left.1 : Module.End K N₀) ^ m) x,
              ((D₇ : Module.End K (FavreN7 K)) ^ m) y), 0⟩, 0⟩, hmem0 _ _⟩ :=
          Subtype.ext (ihm x y)
        change ((⁅(⟨w, hwU⟩ : U), (((LieAlgebra.ad K U ⟨w, hwU⟩ : Module.End K U) ^ m)
            ⟨⟨⟨(x, y), 0⟩, 0⟩, hmem0 x y⟩)⁆ : U) : ExtProdM2 K N₀ D₀) = _
        rw [hstep]
        change ⁅w, (⟨⟨(((LieAlgebra.ad K N₀ w.left.left.1 : Module.End K N₀) ^ m) x,
          ((D₇ : Module.End K (FavreN7 K)) ^ m) y), 0⟩, 0⟩ : ExtProdM2 K N₀ D₀)⁆ = _
        rw [hbr_U _ rfl rfl, pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]; rfl
    apply Subtype.ext
    rw [pow_succ, mul_apply_eq_comp, LieAlgebra.ad_apply]
    let y₁ : FavreN7 K :=
      D₇ v.left.left.2 - v.left.right • favreOuterNonCentralDeriv K w.left.left.2
    have hstep1' : ⁅(⟨w, hwU⟩ : U), ⟨v, hvU⟩⁆ =
        (⟨⟨⟨(⁅w.left.left.1, v.left.left.1⁆, y₁), 0⟩, 0⟩, hmem0 _ _⟩ : U) := by
      apply Subtype.ext
      have hv_sum : v.left.right + v.right = 0 := (mem_extProdM2NilIdeal_iff v).mp hvU
      refine LieAlgebra.SemiDirectSum.ext
        (LieAlgebra.SemiDirectSum.ext (Prod.ext ?_ ?_) ?_) ?_
      · change (⁅w.left, v.left⁆ + ψM w.right v.left - ψM v.right w.left).left.1 =
          ⁅w.left.left.1, v.left.left.1⁆
        simp only [ψM, LieAlgebra.SemiDirectSum.lie_eq_mk, LieAlgebra.SemiDirectSum.add_eq_mk,
          LieDerivation.lineHom_apply, LieDerivation.smul_apply, prodDeriv_apply,
          extProdM2Deriv_apply, LieAlgebra.Prod.bracket_apply]
        calc (⁅w.left.left.1, v.left.left.1⁆ + w.left.right • D₀ v.left.left.1 -
              v.left.right • D₀ w.left.left.1) + w.right • D₀ v.left.left.1 -
              v.right • D₀ w.left.left.1
            = ⁅w.left.left.1, v.left.left.1⁆ + (w.left.right + w.right) • D₀ v.left.left.1 -
                (v.left.right + v.right) • D₀ w.left.left.1 := by rw [add_smul, add_smul]; abel
          _ = ⁅w.left.left.1, v.left.left.1⁆ := by
            rw [hw_sum, hv_sum, zero_smul, zero_smul, add_zero, sub_zero]
      · change (⁅w, v⁆ : ExtProdM2 K N₀ D₀).left.left.2 = y₁
        simp only [LieAlgebra.SemiDirectSum.lie_eq_mk, LieAlgebra.SemiDirectSum.add_eq_mk,
          LieAlgebra.SemiDirectSum.sub_eq_mk, LieDerivation.lineHom_apply, LieDerivation.smul_apply,
          prodDeriv_apply, extProdM2Deriv_apply, LieAlgebra.SemiDirectSum.smul_eq_mk,
          LieAlgebra.Prod.bracket_apply, Prod.snd_add, Prod.snd_sub, Prod.smul_snd,
          smul_zero, sub_zero, add_zero, y₁, D₇, LieDerivation.add_apply]
        simp
      · change (⁅w.left, v.left⁆ + ψM w.right v.left - ψM v.right w.left).right = 0
        simp [ψM, extProdM2Deriv_apply, trivial_lie_zero]
      · change ⁅w.right, v.right⁆ = 0; exact trivial_lie_zero K K w.right v.right
    rw [hstep1', hiter]
    have h0_1 : (((LieAlgebra.ad K N₀ w.left.left.1 : Module.End K N₀) ^ max k₁ k₂)
        ⁅w.left.left.1, v.left.left.1⁆) = 0 := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left k₁ k₂)
      rw [hd, add_comm, pow_add, mul_apply_eq_comp, hk₁, LinearMap.zero_apply, map_zero]
    have h0_2 : (((D₇ : Module.End K (FavreN7 K)) ^ max k₁ k₂) y₁) = 0 := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_right k₁ k₂)
      rw [hd, add_comm, pow_add, mul_apply_eq_comp, hk₂, LinearMap.zero_apply, map_zero]
    rw [h0_1, h0_2]; rfl

/-- `extProdToM2 D₀` is a Malcev splitting of `ExtProd K N₀ D₀ (favreOuterNonCentralDeriv K)`. -/
theorem isMalcevSplitting_extProd_outer {K N₀ : Type*} [Field K] [CharZero K]
    [LieRing N₀] [LieAlgebra K N₀] [FiniteDimensional K N₀] [LieRing.IsNilpotent N₀]
    {D₀ : LieDerivation K N₀ N₀}
    (hD₀_ss : Module.End.IsSemisimple (D₀ : Module.End K N₀)) (hD₀_ne : D₀ ≠ 0) :
    IsMalcevSplitting K (ExtProd K N₀ D₀ (favreOuterNonCentralDeriv K))
      (ExtProdM2 K N₀ D₀) (extProdToM2 D₀) := by
  let ψM := (extProdM2Deriv D₀).lineHom
  let I : LieIdeal K (ExtProdM2 K N₀ D₀) := (LieAlgebra.SemiDirectSum.projr ψM).ker
  let T : LieSubalgebra K (ExtProdM2 K N₀ D₀) := (LieAlgebra.SemiDirectSum.inr ψM).range
  have hI_range : I.toLieSubalgebra = (extProdToM2 D₀).range := by
    ext ⟨l, r⟩
    exact ⟨fun hr ↦ by have hr0 : r = 0 := hr; subst hr0; exact ⟨l, rfl⟩,
      by rintro ⟨x, hx⟩
         have hr0 : r = 0 := (congrArg LieAlgebra.SemiDirectSum.right hx).symm; subst hr0; rfl⟩
  have hsup : (extProdToM2 D₀).range.toSubmodule ⊔
      (TauCeti.LieAlgebra.nilradical K (ExtProdM2 K N₀ D₀)).toSubmodule = ⊤ := by
    rw [nilradical_extProdM2 hD₀_ss hD₀_ne]
    refine le_antisymm le_top fun ⟨l, r⟩ _ ↦ ?_
    have hdecomp : (⟨l, r⟩ : ExtProdM2 K N₀ D₀) =
        extProdToM2 D₀ ⟨l.left, l.right + r⟩ + ⟨⟨0, -r⟩, r⟩ := by
      simp only [extProdToM2, LieAlgebra.SemiDirectSum.add_eq_mk,
        LieAlgebra.SemiDirectSum.inl_eq_mk]
      exact LieAlgebra.SemiDirectSum.ext
        (LieAlgebra.SemiDirectSum.ext (add_zero l.left).symm
          (by change l.right = (l.right + r) + (-r); abel))
        (zero_add r).symm
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨⟨l.left, l.right + r⟩, rfl⟩)
      (Submodule.mem_sup_right ((mem_extProdM2NilIdeal_iff _).mpr (neg_add_cancel r)))
  have hT_ab : IsLieAbelian T :=
    (lie_abelian_iff_equiv_lie_abelian
      (LieEquiv.ofInjective (LieAlgebra.SemiDirectSum.inr ψM)
        (fun _ _ h ↦ congrArg LieAlgebra.SemiDirectSum.right h))).mp inferInstance
  have hadT : ∀ t ∈ T,
      Module.End.IsSemisimple (LieAlgebra.ad K (ExtProdM2 K N₀ D₀) t) ∧
        (t ≠ 0 → LieAlgebra.ad K (ExtProdM2 K N₀ D₀) t ≠ 0) := by
    rintro _ ⟨c, rfl⟩
    let eProd : ExtProdM2 K N₀ D₀ ≃ₗ[K] ((N₀ × FavreN7 K) × K) × K :=
      (LieAlgebra.SemiDirectSum.toProdl ψM).trans
        ((LieAlgebra.SemiDirectSum.toProdl
          (prodDeriv D₀ (favreOuterNonCentralDeriv K)).lineHom).prodCongr
            (LinearEquiv.refl K K))
    have had_eq : LieAlgebra.ad K (ExtProdM2 K N₀ D₀) (LieAlgebra.SemiDirectSum.inr ψM c) =
        eProd.symm.conj
          ((((c • (D₀ : Module.End K N₀)).prodMap (0 : Module.End K (FavreN7 K))).prodMap
            (0 : Module.End K K)).prodMap (0 : Module.End K K)) := by
      refine LinearMap.ext fun ⟨⟨⟨x, y⟩, r⟩, s⟩ ↦ ?_
      simp only [eProd, LinearEquiv.conj_apply]
      refine LieAlgebra.SemiDirectSum.ext
        (LieAlgebra.SemiDirectSum.ext (Prod.ext ?_ ?_) ?_) ?_
      · change (⁅(0 : ExtProd K N₀ D₀ _), ⟨(x, y), r⟩⁆ + ψM c ⟨(x, y), r⟩ - ψM s 0).left.1 =
          c • D₀ x
        simp [ψM, extProdM2Deriv_apply]
      · change (⁅(0 : ExtProd K N₀ D₀ _), ⟨(x, y), r⟩⁆ + ψM c ⟨(x, y), r⟩ - ψM s 0).left.2 = 0
        simp [ψM, extProdM2Deriv_apply]
      · change (⁅(0 : ExtProd K N₀ D₀ _), ⟨(x, y), r⟩⁆ + ψM c ⟨(x, y), r⟩ - ψM s 0).right = 0
        simp [ψM, extProdM2Deriv_apply]
      · exact trivial_lie_zero K K c s
    have hss_c : Module.End.IsSemisimple (LieAlgebra.ad K (ExtProdM2 K N₀ D₀)
        (LieAlgebra.SemiDirectSum.inr ψM c)) :=
      had_eq ▸ isSemisimple_conj_end eProd.symm
        ((((isSemisimple_smul_end hD₀_ss c).prodMap
          (isSemisimple_zero_end K (FavreN7 K))).prodMap
            (isSemisimple_zero_end K K)).prodMap (isSemisimple_zero_end K K))
    refine ⟨hss_c, fun hne had0 ↦ hne ?_⟩
    have hc0 : c = 0 := by
      by_contra hc; apply hD₀_ne; refine LieDerivation.ext fun x ↦ ?_
      rw [LieDerivation.coe_zero, Pi.zero_apply]
      let ψR := (prodDeriv D₀ (favreOuterNonCentralDeriv K)).lineHom
      have h0 := congrArg (fun p : ExtProdM2 K N₀ D₀ ↦ p.left.left.1)
        (LinearMap.congr_fun had0
          (LieAlgebra.SemiDirectSum.inl ψM (LieAlgebra.SemiDirectSum.inl ψR (x, 0))))
      change (⁅(0 : ExtProd K N₀ D₀ _), LieAlgebra.SemiDirectSum.inl ψR (x, 0)⁆ +
        ψM c (LieAlgebra.SemiDirectSum.inl ψR (x, 0)) - ψM (0 : K) 0).left.1 = 0 at h0
      simp only [ψM, zero_lie, map_zero, sub_zero, zero_add, LieDerivation.lineHom_apply,
        LieDerivation.smul_apply, extProdM2Deriv_apply, LieAlgebra.SemiDirectSum.smul_eq_mk,
        LieAlgebra.SemiDirectSum.inl_eq_mk, Prod.smul_fst, smul_eq_zero, or_iff_right hc] at h0
      exact h0
    subst hc0; exact map_zero _
  have hsup_split : (⊥ : LieSubalgebra K (ExtProdM2 K N₀ D₀)).toSubmodule ⊔ T.toSubmodule ⊔
      (TauCeti.LieAlgebra.nilradical K (ExtProdM2 K N₀ D₀)).toSubmodule = ⊤ := by
    rw [LieSubalgebra.bot_toSubmodule, bot_sup_eq, nilradical_extProdM2 hD₀_ss hD₀_ne]
    refine le_antisymm le_top fun ⟨l, r⟩ _ ↦ ?_
    have hdecomp : (⟨l, r⟩ : ExtProdM2 K N₀ D₀) =
        LieAlgebra.SemiDirectSum.inr ψM (l.right + r) + ⟨l, -l.right⟩ :=
      LieAlgebra.SemiDirectSum.ext (zero_add l).symm
        (by change r = (l.right + r) + (-l.right); abel)
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨l.right + r, rfl⟩)
      (Submodule.mem_sup_right ((mem_extProdM2NilIdeal_iff _).mpr (add_neg_cancel l.right)))
  have hcomm_split : ∀ t ∈ T, ∀ s ∈ (⊥ : LieSubalgebra K (ExtProdM2 K N₀ D₀)), ⁅t, s⁆ = 0 := by
    intro _ _ s hs; rw [LieSubalgebra.mem_bot] at hs; subst hs; exact lie_zero _
  exact ⟨fun _ _ h ↦ congrArg LieAlgebra.SemiDirectSum.left h, inferInstance, ⟨I, hI_range⟩,
    hsup, ⊥, T, isSemisimple_bot K _, hT_ab, hsup_split, hcomm_split, hadT,
    hI_range ▸ LieAlgebra.SemiDirectSum.isCompl_ker_projr_range_inr (ψ := ψM)⟩

/-- `extProdToM2 D₀` is a Malcev-type splitting of
`ExtProd K N₀ D₀ (favreOuterNonCentralDeriv K)`. -/
theorem isMalcevTypeSplitting_extProd_outer {K N₀ : Type*} [Field K] [CharZero K]
    [LieRing N₀] [LieAlgebra K N₀] [FiniteDimensional K N₀] [LieRing.IsNilpotent N₀]
    {D₀ : LieDerivation K N₀ N₀}
    (hD₀_ss : Module.End.IsSemisimple (D₀ : Module.End K N₀)) (hD₀_ne : D₀ ≠ 0) :
    IsMalcevTypeSplitting K (ExtProd K N₀ D₀ (favreOuterNonCentralDeriv K))
      (ExtProdM2 K N₀ D₀) (extProdToM2 D₀) :=
  isMalcevTypeSplitting_of_isMalcevSplitting_of_finrank_eq_succ
    (not_isSplitLieAlgebra_extProd_outer hD₀_ss hD₀_ne)
    (isMalcevSplitting_extProd_outer hD₀_ss hD₀_ne)
    (by rw [finrank_extProdM2, finrank_extProd])

/-! ### 4. Semisimple derivation rank and solvable-extension dimension bound -/

/-- A Lie subalgebra `T` of `LieDerivation K N N` is a *semisimple derivation subalgebra* if it
is abelian and every `D ∈ T` acts semisimply as an endomorphism of `N`. -/
def IsSemisimpleDerivSubalgebra (K N : Type*) [Field K] [LieRing N] [LieAlgebra K N]
    (T : LieSubalgebra K (LieDerivation K N N)) : Prop :=
  IsLieAbelian T ∧ ∀ D ∈ T, Module.End.IsSemisimple (D : Module.End K N)

/-- Characterization of `IsSemisimpleDerivSubalgebra`. -/
theorem isSemisimpleDerivSubalgebra_iff {K N : Type*} [Field K] [LieRing N] [LieAlgebra K N]
    {T : LieSubalgebra K (LieDerivation K N N)} :
    IsSemisimpleDerivSubalgebra K N T ↔
      IsLieAbelian T ∧ ∀ D ∈ T, Module.End.IsSemisimple (D : Module.End K N) :=
  Iff.rfl

/-- The maximal dimension of an abelian subalgebra of `LieDerivation K N N` consisting of
semisimple derivations of `N`. -/
noncomputable def semisimpleDerivRank (K N : Type*) [Field K]
    [LieRing N] [LieAlgebra K N] : ℕ :=
  sSup { d : ℕ | ∃ T : LieSubalgebra K (LieDerivation K N N),
    IsSemisimpleDerivSubalgebra K N T ∧ Module.finrank K T = d }

/-- Definitional unfolding of `semisimpleDerivRank`. -/
theorem semisimpleDerivRank_def (K N : Type*) [Field K]
    [LieRing N] [LieAlgebra K N] :
    semisimpleDerivRank K N =
      sSup { d : ℕ | ∃ T : LieSubalgebra K (LieDerivation K N N),
        IsSemisimpleDerivSubalgebra K N T ∧ Module.finrank K T = d } := by
  rfl

private theorem finiteDimensional_lieDerivation_pe {K N : Type*} [Field K]
    [LieRing N] [LieAlgebra K N] [FiniteDimensional K N] :
    FiniteDimensional K (LieDerivation K N N) :=
  FiniteDimensional.of_injective
    { toFun := fun D : LieDerivation K N N ↦ (D : Module.End K N)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ LieDerivation.ext fun x ↦ LinearMap.congr_fun h x)

private theorem nonempty_semisimpleDerivRank (K N : Type*) [Field K]
    [LieRing N] [LieAlgebra K N] :
    { d : ℕ | ∃ T : LieSubalgebra K (LieDerivation K N N),
      IsSemisimpleDerivSubalgebra K N T ∧ Module.finrank K T = d }.Nonempty := by
  refine ⟨0, ⊥, ⟨⟨fun x y ↦ ?_⟩, fun D hD ↦ ?_⟩, ?_⟩
  · let _ : Subsingleton (⊥ : LieSubalgebra K (LieDerivation K N N)) :=
      LieSubalgebra.subsingleton_bot
    exact Subsingleton.elim _ _
  · rw [LieSubalgebra.mem_bot] at hD; subst hD; exact isSemisimple_zero_end K N
  · let _ : Subsingleton (⊥ : LieSubalgebra K (LieDerivation K N N)) :=
      LieSubalgebra.subsingleton_bot
    exact Module.finrank_zero_of_subsingleton

private theorem bddAbove_semisimpleDerivRank (K N : Type*) [Field K]
    [LieRing N] [LieAlgebra K N] [FiniteDimensional K N] :
    BddAbove { d : ℕ | ∃ T : LieSubalgebra K (LieDerivation K N N),
      IsSemisimpleDerivSubalgebra K N T ∧ Module.finrank K T = d } := by
  let _ : FiniteDimensional K (LieDerivation K N N) := finiteDimensional_lieDerivation_pe
  exact ⟨Module.finrank K (LieDerivation K N N), by
    rintro d ⟨T, _, rfl⟩; exact Submodule.finrank_le T.toSubmodule⟩

/-- Every finite-dimensional Lie algebra admits a semisimple derivation subalgebra of dimension
equal to `semisimpleDerivRank K N`. -/
theorem exists_isSemisimpleDerivSubalgebra_finrank_eq (K N : Type*) [Field K]
    [LieRing N] [LieAlgebra K N] [FiniteDimensional K N] :
    ∃ T : LieSubalgebra K (LieDerivation K N N),
      IsSemisimpleDerivSubalgebra K N T ∧ Module.finrank K T = semisimpleDerivRank K N :=
  Nat.sSup_mem (nonempty_semisimpleDerivRank K N) (bddAbove_semisimpleDerivRank K N)

/-- Every semisimple derivation subalgebra has dimension at most `semisimpleDerivRank K N`. -/
theorem finrank_le_semisimpleDerivRank {K N : Type*} [Field K]
    [LieRing N] [LieAlgebra K N] [FiniteDimensional K N]
    {T : LieSubalgebra K (LieDerivation K N N)} (hT : IsSemisimpleDerivSubalgebra K N T) :
    Module.finrank K T ≤ semisimpleDerivRank K N :=
  le_csSup (bddAbove_semisimpleDerivRank K N) ⟨T, hT, rfl⟩

/-- If `N` is not characteristically nilpotent over a field of characteristic zero, then
`1 ≤ semisimpleDerivRank K N`. -/
theorem one_le_semisimpleDerivRank_of_not_isCharacteristicallyNilpotent {K N : Type*}
    [Field K] [CharZero K] [LieRing N] [LieAlgebra K N] [FiniteDimensional K N]
    (hNot : ¬ IsCharacteristicallyNilpotent K N) :
    1 ≤ semisimpleDerivRank K N := by
  obtain ⟨D₀, hD₀_ss, hD₀_ne⟩ := exists_nonzero_semisimple_derivation hNot
  let T : LieSubalgebra K (LieDerivation K N N) :=
    { carrier := { D | ∃ c : K, D = c • D₀ }
      zero_mem' := ⟨0, (zero_smul K D₀).symm⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, (add_smul a b D₀).symm⟩
      smul_mem' := by rintro r _ ⟨a, rfl⟩; exact ⟨r * a, smul_smul r a D₀⟩
      lie_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨0, by rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero, zero_smul]⟩ }
  have hT_ab : IsLieAbelian T :=
    ⟨by rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; ext1; rw [LieSubalgebra.coe_bracket]; simp⟩
  have hT_ss : ∀ D ∈ T, Module.End.IsSemisimple (D : Module.End K N) := by
    rintro _ ⟨c, rfl⟩; exact isSemisimple_smul_end hD₀_ss c
  have hT_dim : 1 ≤ Module.finrank K T := by
    have hnt : Nontrivial T := ⟨⟨D₀, ⟨1, (one_smul K D₀).symm⟩⟩, 0, fun h ↦
      hD₀_ne (congrArg Subtype.val h)⟩
    let _ : FiniteDimensional K (LieDerivation K N N) := finiteDimensional_lieDerivation_pe
    exact Module.finrank_pos
  exact hT_dim.trans (finrank_le_semisimpleDerivRank ⟨hT_ab, hT_ss⟩)

/-- `semisimpleDerivRank` is invariant under Lie algebra equivalence. -/
theorem semisimpleDerivRank_congr {K N N' : Type*} [Field K]
    [LieRing N] [LieAlgebra K N] [LieRing N'] [LieAlgebra K N']
    [FiniteDimensional K N] (e : N ≃ₗ⁅K⁆ N') :
    semisimpleDerivRank K N = semisimpleDerivRank K N' := by
  have _ : FiniteDimensional K N' := Module.Finite.equiv e.toLinearEquiv
  have hconj : ∀ D : LieDerivation K N N,
      (lieDerivationCongr e D : Module.End K N') = e.toLinearEquiv.conj (D : Module.End K N) :=
    fun D ↦ LinearMap.ext fun _ ↦ rfl
  have hconj_symm : ∀ D' : LieDerivation K N' N',
      ((lieDerivationCongr e).symm D' : Module.End K N) =
        e.symm.toLinearEquiv.conj (D' : Module.End K N') := fun D' ↦ LinearMap.ext fun _ ↦ rfl
  rw [semisimpleDerivRank, semisimpleDerivRank]
  congr 1; ext d; constructor
  · rintro ⟨T, hT, rfl⟩
    refine ⟨T.map (lieDerivationCongr e).toLieHom, ⟨?_, ?_⟩, ?_⟩
    · exact (lie_abelian_iff_equiv_lie_abelian ((lieDerivationCongr e).lieSubalgebraMap T)).mp hT.1
    · rintro _ ⟨D, hD, rfl⟩
      change Module.End.IsSemisimple ((lieDerivationCongr e D : LieDerivation K N' N') :
        Module.End K N')
      rw [hconj]; exact isSemisimple_conj_end e.toLinearEquiv (hT.2 D hD)
    · exact ((lieDerivationCongr e).lieSubalgebraMap T).toLinearEquiv.finrank_eq.symm
  · rintro ⟨T', hT', rfl⟩
    refine ⟨T'.map (lieDerivationCongr e).symm.toLieHom, ⟨?_, ?_⟩, ?_⟩
    · exact (lie_abelian_iff_equiv_lie_abelian
        ((lieDerivationCongr e).symm.lieSubalgebraMap T')).mp hT'.1
    · rintro _ ⟨D', hD', rfl⟩
      change Module.End.IsSemisimple (((lieDerivationCongr e).symm D' : LieDerivation K N N) :
        Module.End K N)
      rw [hconj_symm]; exact isSemisimple_conj_end e.symm.toLinearEquiv (hT'.2 D' hD')
    · exact ((lieDerivationCongr e).symm.lieSubalgebraMap T').toLinearEquiv.finrank_eq.symm

/-- If `ad n + D` is nilpotent for a semisimple derivation `D` of a nilpotent Lie algebra `N₀`,
then `D = 0`. -/
theorem eq_zero_of_isNilpotent_ad_add_derivation {K N₀ : Type*} [Field K]
    [LieRing N₀] [LieAlgebra K N₀] [LieRing.IsNilpotent N₀] (D₀ : LieDerivation K N₀ N₀)
    (hD₀_ss : Module.End.IsSemisimple (D₀ : Module.End K N₀))
    (x₀ : N₀) (hnil : IsNilpotent ((LieAlgebra.ad K N₀ x₀ : Module.End K N₀) +
      (D₀ : Module.End K N₀))) : D₀ = 0 := by
  by_contra hne
  exact one_ne_zero (eq_zero_of_isNilpotent_ad_add_smul_derivation hD₀_ss hne x₀ 1
    (by simpa using hnil))

/-- Over an algebraically closed field of characteristic zero, every solvable extension `R'` of a
finite-dimensional nilpotent Lie algebra `N` satisfies
`finrank K R' ≤ finrank K N + semisimpleDerivRank K N`. -/
theorem finrank_le_add_semisimpleDerivRank_of_isSolvableExtension
    {K N R' : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing N] [LieAlgebra K N]
    [LieRing R'] [LieAlgebra K R'] (hExt : IsSolvableExtension K N R') :
    Module.finrank K R' ≤ Module.finrank K N + semisimpleDerivRank K N := by
  obtain ⟨⟨hfinR', ⟨φ⟩⟩, hsolR'⟩ := hExt
  let _ : FiniteDimensional K R' := hfinR'
  let _ : LieAlgebra.IsSolvable R' := hsolR'
  let N' := TauCeti.LieAlgebra.nilradical K R'
  rw [← φ.toLinearEquiv.finrank_eq, ← semisimpleDerivRank_congr φ]
  obtain ⟨S, H, hSss, hHnil, _, _, hsup⟩ := exists_nilpotent_centralizer_compl (K := K) (L := R')
  have hS_bot : S = ⊥ := by
    have hS_sol : LieAlgebra.IsSolvable S :=
      (show Function.Injective S.incl from Subtype.val_injective).lieAlgebra_isSolvable
    have htop_sol : LieAlgebra.IsSolvable (⊤ : LieIdeal K S) :=
      (LieAlgebra.solvable_iff_equiv_solvable (LieIdeal.topEquiv (R := K) (L := S))).mpr hS_sol
    have hrad_top : LieAlgebra.radical K S = ⊤ := eq_top_iff.mpr fun s _ ↦
      (le_sSup htop_sol : (⊤ : LieIdeal K S) ≤ LieAlgebra.radical K S) (LieSubmodule.mem_top s)
    have hrad_bot : LieAlgebra.radical K S = ⊥ := by
      have _ : LieAlgebra.IsSemisimple K S := hSss
      exact LieAlgebra.HasTrivialRadical.radical_eq_bot
    rw [eq_bot_iff]; intro s hs
    have hs_mem : (⟨s, hs⟩ : S) ∈ (⊥ : LieIdeal K S) := by rw [← hrad_bot, hrad_top]; trivial
    exact congrArg Subtype.val ((LieSubmodule.mem_bot _).mp hs_mem)
  rw [hS_bot, LieSubalgebra.bot_toSubmodule, bot_sup_eq] at hsup
  have _ : LieRing.IsNilpotent H := hHnil
  obtain ⟨δ, hδ_adj, hδ_ss, hδ_nil, hδ_comm⟩ := exists_semisimpleAdMap (K := K) (L := R') H
  have hδ_pres : ∀ (h : H) (n : R'), n ∈ N' → δ h n ∈ N' := fun h n hn ↦
    Algebra.adjoin_induction
      (p := fun g _ ↦ ∀ u ∈ N'.toSubmodule, g u ∈ N'.toSubmodule)
      (fun g hg u hu ↦ by
        rw [Set.mem_singleton_iff] at hg; subst hg; exact N'.lie_mem hu)
      (fun t u hu ↦ N'.toSubmodule.smul_mem _ hu)
      (fun _ _ _ _ ha hb u hu ↦ N'.toSubmodule.add_mem (ha u hu) (hb u hu))
      (fun _ _ _ _ ha hb u hu ↦ ha _ (hb u hu)) (hδ_adj h) n hn
  let δN : H →ₗ⁅K⁆ LieDerivation K N' N' :=
    { toFun := fun h ↦
        { toLinearMap :=
            { toFun := fun n ↦ ⟨δ h n.1, hδ_pres h n.1 n.2⟩
              map_add' := fun a b ↦ Subtype.ext (map_add (δ h) a.1 b.1)
              map_smul' := fun c a ↦ Subtype.ext (map_smul (δ h) c a.1) }
          leibniz' := fun a b ↦ Subtype.ext ((δ h).leibniz' a.1 b.1) }
      map_add' := fun h₁ h₂ ↦ LieDerivation.ext fun n ↦ Subtype.ext (by
        change δ (h₁ + h₂) n.1 = δ h₁ n.1 + δ h₂ n.1; rw [map_add]; rfl)
      map_smul' := fun c h ↦ LieDerivation.ext fun n ↦ Subtype.ext (by
        change δ (c • h) n.1 = c • δ h n.1; rw [map_smul]; rfl)
      map_lie' := fun {h₁ h₂} ↦ LieDerivation.ext fun n ↦ Subtype.ext (by
        rw [LieDerivation.commutator_apply]
        change δ ⁅h₁, h₂⁆ n.1 = δ h₁ (δ h₂ n.1) - δ h₂ (δ h₁ n.1)
        rw [δ.map_lie]; rfl) }
  have hT_ss : IsSemisimpleDerivSubalgebra K N' δN.range := by
    refine ⟨⟨?_⟩, ?_⟩
    · rintro ⟨_, h₁, rfl⟩ ⟨_, h₂, rfl⟩
      ext1
      change ⁅δN h₁, δN h₂⁆ = 0
      rw [← δN.map_lie]
      exact LieDerivation.ext fun n ↦ Subtype.ext (by
        change δ ⁅h₁, h₂⁆ n.1 = 0; rw [δ.map_lie]
        exact DFunLike.congr_fun (hδ_comm h₁ h₂) n.1)
    · rintro _ ⟨h, rfl⟩
      have hinv : ∀ n ∈ N'.toSubmodule, (δ h : Module.End K R') n ∈ N'.toSubmodule :=
        fun n hn ↦ hδ_pres h n hn
      change Module.End.IsSemisimple ((δ h : Module.End K R').restrict hinv)
      exact (hδ_ss h).restrict _
  have hT_le : Module.finrank K δN.range ≤ semisimpleDerivRank K N' :=
    finrank_le_semisimpleDerivRank hT_ss
  have hker_le : LinearMap.ker δN.toLinearMap ≤ N'.toSubmodule.comap H.toSubmodule.subtype := by
    intro h hh; rw [LinearMap.mem_ker] at hh; rw [Submodule.mem_comap]
    change (h : R') ∈ N'
    rw [mem_nilradical_iff_mem_radical_and_isNilpotent_ad]
    have htop_sol : LieAlgebra.IsSolvable (⊤ : LieIdeal K R') :=
      (LieAlgebra.solvable_iff_equiv_solvable (LieIdeal.topEquiv (R := K) (L := R'))).mpr hsolR'
    refine ⟨(le_sSup htop_sol : (⊤ : LieIdeal K R') ≤ LieAlgebra.radical K R')
      (LieSubmodule.mem_top _), ?_⟩
    obtain ⟨k, hk⟩ := hδ_nil h
    have hpow_N : ∀ (m : ℕ) (n : R'), n ∈ N' →
        (((LieAlgebra.ad K R' (h : R') : Module.End K R') ^ m) n) =
          ((((LieAlgebra.ad K R' (h : R') : Module.End K R') -
            (δ h : Module.End K R')) ^ m) n) := fun m ↦ by
      induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro n hn
        have hm_mem : (((LieAlgebra.ad K R' (h : R') : Module.End K R') ^ m) n) ∈ N' := by
          clear ih hk
          induction m with
          | zero => exact hn
          | succ m ihm =>
            rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]; exact N'.lie_mem ihm
        have hδm0 : δ h (((LieAlgebra.ad K R' (h : R') : Module.End K R') ^ m) n) = 0 :=
          congrArg Subtype.val (DFunLike.congr_fun hh ⟨_, hm_mem⟩)
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih n hn]
        change ⁅(h : R'), _⁆ = ⁅(h : R'), _⁆ - δ h _
        rw [hδm0, sub_zero]
    refine ⟨k + 1, LinearMap.ext fun y ↦ ?_⟩
    have hbr : ⁅(h : R'), y⁆ ∈ N' := TauCeti.derivedSeries_le_nilradical_of_isSolvable
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (h : R')) (LieSubmodule.mem_top y))
    rw [pow_succ, mul_apply_eq_comp, LieAlgebra.ad_apply, hpow_N k _ hbr, hk,
      LinearMap.zero_apply, LinearMap.zero_apply]
  have h1 := LinearMap.finrank_range_add_finrank_ker δN.toLinearMap
  have h2 := Submodule.finrank_mono hker_le
  have hcomap : Module.finrank K (N'.toSubmodule.comap H.toSubmodule.subtype) =
      Module.finrank K (H.toSubmodule ⊓ N'.toSubmodule : Submodule K R') := by
    have heq : (N'.toSubmodule.comap H.toSubmodule.subtype).map H.toSubmodule.subtype =
        H.toSubmodule ⊓ N'.toSubmodule := by
      ext x; simp
    rw [← heq]
    exact ((N'.toSubmodule.comap H.toSubmodule.subtype).equivMapOfInjective
      H.toSubmodule.subtype Subtype.val_injective).finrank_eq
  have h2' : Module.finrank K (LinearMap.ker δN.toLinearMap) ≤
      Module.finrank K (H.toSubmodule ⊓ N'.toSubmodule : Submodule K R') := h2.trans_eq hcomap
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq H.toSubmodule N'.toSubmodule
  rw [hsup, finrank_top] at h3
  have hH_eq : Module.finrank K H.toSubmodule = Module.finrank K H := rfl
  have hN_eq : Module.finrank K N'.toSubmodule = Module.finrank K N' := rfl
  have hrange_eq : Module.finrank K δN.toLinearMap.range = Module.finrank K δN.range := rfl
  rw [hrange_eq] at h1
  rw [hH_eq, hN_eq] at h3
  change Module.finrank K R' ≤ Module.finrank K N' + semisimpleDerivRank K N'
  omega

end Papers.arxiv_2203_10271

end
