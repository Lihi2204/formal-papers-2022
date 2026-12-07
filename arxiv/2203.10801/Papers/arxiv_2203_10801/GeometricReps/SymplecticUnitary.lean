module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Gevorgyan, "Towards the standard
   Majorana representations of 3-transposition groups", arXiv:2203.10801,
   https://arxiv.org/abs/2203.10801. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10801.Symplectic
public import Papers.arxiv_2203_10801.Unitary
public import Papers.arxiv_2203_10801.OrthogonalCharTwo.Bounds
public import TauCeti.FieldTheory.Finite.Four

import PaperLib.FieldTheory.Finite.QuadraticInvolution
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part I): Symplectic and Unitary Geometrical Representations

This module formalizes the general faithfulness criterion and Subsections 5.1–5.2
(`main.tex`, lines 266–272) of `arXiv:2203.10801`:

1. **General faithfulness criterion (`injective_of_perm_five_le_swap_ne`, `main.tex:268`)**:
   for `5 ≤ n`, any group homomorphism `ψ : Equiv.Perm (Fin n) →* G` taking distinct values on
   `(0 1)` and `(0 2)` is injective because `alternatingGroup (Fin n)` is the unique minimal
   nontrivial normal subgroup of `Equiv.Perm (Fin n)`.
2. **Subsection 5.1 — Symplectic spaces over $\mathbb{F}_2$ (`main.tex:269–270`)**:
   for even `n = 2 * m + 2` (`m ≥ 2`), the ambient space `W = Fin (2 * m + 2) → ZMod 2` with
   `(w_i, w_j) = 1` (`i ≠ j`), orthogonal hyperplane `W' = permEvenSubspace (2 * m + 2)`, quotient
   `GeomSympQuotSpace m = W' ⧸ ⟨w_1 + ... + w_n⟩` (`dim = n - 2 = 2 * m`), induced nondegenerate
   alternating form `geomSympQuotForm m`, coordinate-permutation action sending swaps `(i j)` to
   symplectic transvections `t(w_i + w_j)`, and faithful swap-preserving embedding
   `geomSympEmbed : Equiv.Perm (Fin (2 * m + 2)) →* (symplecticFormF2 m).isometryGroup`.
3. **Subsection 5.2 — Unitary spaces over $\mathbb{F}_4$ (`main.tex:271–272`)**:
   for even `n = 2 * m + 2` (`m ≥ 2`), the ambient Hermitian space `W = Fin (2 * m + 2) → F_4`
   with orthonormal basis, hyperplane `W' = geomUnitaryHyperplane (2 * m + 2)`, quotient
   `GeomUnitaryQuotSpace m = W' ⧸ ⟨w_1 + ... + w_n⟩`, explicit DFT-3 sesquilinear isometry to
   `LinearMap.stdHermitianFormF4 (2 * m)`, and faithful swap-preserving embeddings
   `geomUnitaryEmbed` and `geomSpecialUnitaryEmbed` into $U_{2m}(2)$ and $SU_{2m}(2)$.

## Main declarations

- `Papers.arxiv_2203_10801.injective_of_perm_five_le_swap_ne`
- `Papers.arxiv_2203_10801.permCoordEquiv`, `Papers.arxiv_2203_10801.quotLinearEquivOfProj`
- `Papers.arxiv_2203_10801.GeomSympQuotSpace`, `Papers.arxiv_2203_10801.geomSympQuotForm`
- `Papers.arxiv_2203_10801.geomSympQuotHom`, `Papers.arxiv_2203_10801.geomSympQuotHom_swap`
- `Papers.arxiv_2203_10801.geomSympEmbed`, `Papers.arxiv_2203_10801.geomSympEmbed_injective`
- `Papers.arxiv_2203_10801.GeomUnitaryQuotSpace`, `Papers.arxiv_2203_10801.geomUnitaryQuotForm`
- `Papers.arxiv_2203_10801.geomUnitaryQuotHom`,
  `Papers.arxiv_2203_10801.geomUnitaryQuotHom_swap`
- `Papers.arxiv_2203_10801.geomUnitaryEmbed`,
  `Papers.arxiv_2203_10801.geomUnitaryEmbed_injective`
- `Papers.arxiv_2203_10801.geomSpecialUnitaryEmbed`,
  `Papers.arxiv_2203_10801.geomSpecialUnitaryEmbed_injective`

## Source correspondence

- `main.tex`:
  - Section 5 faithfulness remark (line 268): `injective_of_perm_five_le_swap_ne`.
  - Subsection 5.1 (lines 269–270): `GeomSympQuotSpace`, `geomSympQuotForm`, `geomSympQuotHom`,
    `geomSympQuotHom_swap`, `geomSympEmbed`, `geomSympEmbed_injective`, `geomSympEmbed_isSwap_mem`.
  - Subsection 5.2 (lines 271–272): `GeomUnitaryQuotSpace`, `geomUnitaryQuotForm`,
    `geomUnitaryQuotHom`, `geomUnitaryQuotHom_swap`, `geomUnitaryEmbed`,
    `geomUnitaryEmbed_injective`, `geomSpecialUnitaryEmbed`,
    `geomSpecialUnitaryEmbed_injective`.

## Formalization Notes

- `main.tex:272` embeds $S_n$ ($n = 2m + 2$) into $U_{n-2}(2)$. Because every swap maps to a
  singular unitary transvection of determinant $1$, the representation automatically factors through
  $SU_{n-2}(2)$ (`geomSpecialUnitaryEmbed`).
-/

public section

open QuadraticMap TauCeti.QuadraticMap

namespace Papers.arxiv_2203_10801

section GeneralHelpers

/-- **Section 5 faithfulness criterion** (`main.tex`, line 268):
for `5 ≤ n`, any homomorphism `ψ : Equiv.Perm (Fin n) →* G` taking distinct values on `(0 1)` and
`(0 2)` has trivial kernel and is therefore injective. -/
theorem injective_of_perm_five_le_swap_ne {G : Type*} [Group G] {n : ℕ} (hn : 5 ≤ n)
    (ψ : Equiv.Perm (Fin n) →* G)
    (hsw : ψ (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) ≠
      ψ (Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩)) :
    Function.Injective ψ := by
  rw [← MonoidHom.ker_eq_bot_iff]
  by_contra hker
  obtain ⟨σ, hσ, hσ1⟩ := (Subgroup.bot_or_exists_ne_one ψ.ker).resolve_left hker
  have hnt : Nontrivial ψ.ker := ⟨⟨⟨σ, hσ⟩, 1, by simpa [Subtype.ext_iff] using hσ1⟩⟩
  have hle : alternatingGroup (Fin n) ≤ ψ.ker :=
    Equiv.Perm.alternatingGroup_le_of_normal (by simp; omega) hnt
  let s₀₁ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  let s₀₂ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩
  have heven : s₀₁ * s₀₂ ∈ alternatingGroup (Fin n) :=
    Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
      (Equiv.Perm.swap_isSwap_iff.mpr (Fin.ne_of_val_ne (by dsimp only; omega)))
      (Equiv.Perm.swap_isSwap_iff.mpr (Fin.ne_of_val_ne (by dsimp only; omega)))
  have hmul1 : ψ (s₀₁ * s₀₂) = 1 := MonoidHom.mem_ker.mp (hle heven)
  have hs₀₁_sq : s₀₁ * s₀₁ = 1 := Equiv.swap_mul_self _ _
  have heq : ψ s₀₁ = ψ s₀₂ := by
    calc ψ s₀₁ = ψ s₀₁ * (ψ s₀₁ * ψ s₀₂) := by rw [← map_mul, hmul1, mul_one]
      _ = ψ (s₀₁ * s₀₁) * ψ s₀₂ := by rw [← mul_assoc, ← map_mul]
      _ = ψ s₀₂ := by rw [hs₀₁_sq, map_one, one_mul]
  exact hsw heq

/-- Covariant coordinate-permutation linear equivalence `ψ(τ)(w_i) = w_{τ(i)}` on `Fin N → R`,
defined by `(permCoordEquiv R N τ x) i = x (τ⁻¹ i)`. -/
@[expose] def permCoordEquiv (R : Type*) [Semiring R] (N : ℕ) (τ : Equiv.Perm (Fin N)) :
    (Fin N → R) ≃ₗ[R] (Fin N → R) where
  toFun x i := x (τ⁻¹ i)
  invFun x i := x (τ i)
  left_inv x := funext fun i ↦ by simp
  right_inv x := funext fun i ↦ by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem permCoordEquiv_apply {R : Type*} [Semiring R] {N : ℕ}
    (τ : Equiv.Perm (Fin N)) (x : Fin N → R) (i : Fin N) :
    permCoordEquiv R N τ x i = x (τ⁻¹ i) := rfl

@[simp] theorem permCoordEquiv_one (R : Type*) [Semiring R] (N : ℕ) :
    permCoordEquiv R N 1 = LinearEquiv.refl R (Fin N → R) := by
  ext x i; simp

theorem permCoordEquiv_mul (R : Type*) [Semiring R] (N : ℕ)
    (τ₁ τ₂ : Equiv.Perm (Fin N)) :
    permCoordEquiv R N (τ₁ * τ₂) =
      permCoordEquiv R N τ₁ * permCoordEquiv R N τ₂ := by
  ext x i; simp

theorem permCoordEquiv_single (R : Type*) [Semiring R] {N : ℕ}
    (τ : Equiv.Perm (Fin N)) (j : Fin N) (c : R) :
    permCoordEquiv R N τ (Pi.single j c) = Pi.single (τ j) c := by
  ext i; simp only [permCoordEquiv_apply, Pi.single_apply]
  by_cases hi : i = τ j
  · subst hi; simp
  · have hne : τ⁻¹ i ≠ j := fun h ↦ hi (by rw [← h]; simp)
    rw [ite_eq_right hne, ite_eq_right hi]

theorem sum_pi_single_apply {R : Type*} [AddCommMonoid R] {N : ℕ} (i : Fin N) (c : R) :
    ∑ k : Fin N, (Pi.single i c : Fin N → R) k = c := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [hki]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

theorem exists_ne_pair_fin {N : ℕ} (hN : 3 ≤ N) (i j : Fin N) :
    ∃ k : Fin N, k ≠ i ∧ k ≠ j := by
  by_cases h0 : (⟨0, by omega⟩ : Fin N) ≠ i ∧ (⟨0, by omega⟩ : Fin N) ≠ j
  · exact ⟨⟨0, by omega⟩, h0⟩
  · by_cases h1 : (⟨1, by omega⟩ : Fin N) ≠ i ∧ (⟨1, by omega⟩ : Fin N) ≠ j
    · exact ⟨⟨1, by omega⟩, h1⟩
    · refine ⟨⟨2, by omega⟩, ?_⟩
      rw [not_and_or, not_not, not_not] at h0 h1
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
        simp only [ne_eq, Fin.ext_iff] at h0 h1 ⊢ <;> omega

theorem sum_permCoordEquiv {R : Type*} [CommSemiring R] {N : ℕ}
    (τ : Equiv.Perm (Fin N)) (x : Fin N → R) :
    ∑ i : Fin N, permCoordEquiv R N τ x i = ∑ i : Fin N, x i :=
  Equiv.sum_comp τ⁻¹ x

/-- Reusable quotient-to-section linear equivalence `(W' ⧸ L) ≃ₗ[R] U` constructed from a linear
projection `p : W' →ₗ[R] U` vanishing on `L` and a section `s : U →ₗ[R] W'` satisfying
`p (s u) = u` and `s (p x) - x ∈ L`. -/
@[expose] def quotLinearEquivOfProj {R W' U : Type*} [Ring R] [AddCommGroup W'] [Module R W']
    [AddCommGroup U] [Module R U] (L : Submodule R W') (p : W' →ₗ[R] U)
    (s : U →ₗ[R] W') (hpL : L ≤ LinearMap.ker p) (hps : ∀ u, p (s u) = u)
    (hsp : ∀ x : W', s (p x) - x ∈ L) : (W' ⧸ L) ≃ₗ[R] U where
  toLinearMap := Submodule.liftQ L p hpL
  invFun u := Submodule.Quotient.mk (s u)
  left_inv q := Submodule.Quotient.induction_on L q fun x ↦
    (Submodule.Quotient.eq L).mpr (hsp x)
  right_inv u := hps u

@[simp] theorem quotLinearEquivOfProj_mk {R W' U : Type*} [Ring R] [AddCommGroup W'] [Module R W']
    [AddCommGroup U] [Module R U] (L : Submodule R W') (p : W' →ₗ[R] U)
    (s : U →ₗ[R] W') (hpL : L ≤ LinearMap.ker p) (hps : ∀ u, p (s u) = u)
    (hsp : ∀ x : W', s (p x) - x ∈ L) (x : W') :
    quotLinearEquivOfProj L p s hpL hps hsp (Submodule.Quotient.mk x) = p x := rfl

@[simp] theorem quotLinearEquivOfProj_symm {R W' U : Type*} [Ring R] [AddCommGroup W'] [Module R W']
    [AddCommGroup U] [Module R U] (L : Submodule R W') (p : W' →ₗ[R] U)
    (s : U →ₗ[R] W') (hpL : L ≤ LinearMap.ker p) (hps : ∀ u, p (s u) = u)
    (hsp : ∀ x : W', s (p x) - x ∈ L) (u : U) :
    (quotLinearEquivOfProj L p s hpL hps hsp).symm u = Submodule.Quotient.mk (s u) := rfl

end GeneralHelpers

section SymplecticF2

private lemma fact_prime_two_geom : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
attribute [local instance] fact_prime_two_geom

/-- The all-ones vector `w_1 + ... + w_N` in `Fin N → ZMod 2`. -/
@[expose] def onesVecF2 (N : ℕ) : Fin N → ZMod 2 := fun _ ↦ 1

@[simp, grind =] theorem onesVecF2_apply (N : ℕ) (i : Fin N) : onesVecF2 N i = 1 := rfl

/-- Ambient alternating bilinear form on `W = Fin (2 * m + 2) → ZMod 2` (`main.tex:270`) satisfying
`(w_i, w_j) = 1` for `i ≠ j` and `(w_i, w_i) = 0`. -/
def geomSympAmbientForm (m : ℕ) :
    LinearMap.BilinForm (ZMod 2) (Fin (2 * m + 2) → ZMod 2) :=
  (permSymmetricForm (2 * m + 2)).polarBilin

theorem geomSympAmbientForm_apply (m : ℕ) (x y : Fin (2 * m + 2) → ZMod 2) :
    geomSympAmbientForm m x y =
      (∑ i : Fin (2 * m + 2), x i) * (∑ j : Fin (2 * m + 2), y j) +
        ∑ i : Fin (2 * m + 2), x i * y i :=
  polarBilin_permSymmetricForm x y

theorem geomSympAmbientForm_basis_ne (m : ℕ) {i j : Fin (2 * m + 2)} (hij : i ≠ j) :
    geomSympAmbientForm m (Pi.single i 1) (Pi.single j 1) = 1 := by
  rw [geomSympAmbientForm_apply, sum_pi_single_apply, sum_pi_single_apply, one_mul,
    Finset.sum_eq_zero]
  · exact add_zero 1
  · intro k _; by_cases hki : k = i
    · subst hki; simp [hij]
    · simp [hki]

theorem geomSympAmbientForm_ones_right (m : ℕ) (x : Fin (2 * m + 2) → ZMod 2) :
    geomSympAmbientForm m x (onesVecF2 (2 * m + 2)) = ∑ i : Fin (2 * m + 2), x i := by
  rw [geomSympAmbientForm_apply]
  have hsum1 : (∑ _ : Fin (2 * m + 2), (1 : ZMod 2)) = 0 := by
    simp [Nat.cast_add, Nat.cast_mul, show (2 : ZMod 2) = 0 from rfl]
  simp [onesVecF2_apply, hsum1]

/-- In `main.tex:270`, `{x ∈ W | (x, w_1 + ... + w_n) = 0}` coincides with
`permEvenSubspace (2 * m + 2)`. -/
theorem mem_permEvenSubspace_iff_geomSympAmbientForm_ones (m : ℕ)
    (x : Fin (2 * m + 2) → ZMod 2) :
    geomSympAmbientForm m x (onesVecF2 (2 * m + 2)) = 0 ↔ x ∈ permEvenSubspace (2 * m + 2) := by
  rw [geomSympAmbientForm_ones_right, mem_permEvenSubspace_iff]

/-- The radical generator `w_1 + ... + w_{2m+2}` inside `permEvenSubspace (2 * m + 2)`. -/
@[expose] def onesEvenF2 (m : ℕ) : permEvenSubspace (2 * m + 2) :=
  ⟨onesVecF2 (2 * m + 2), by
    rw [mem_permEvenSubspace_iff]
    simp [onesVecF2_apply, Nat.cast_add, Nat.cast_mul, show (2 : ZMod 2) = 0 from rfl]⟩

/-- The quotient symplectic space `V = W' ⧸ ⟨w_1 + ... + w_{2m+2}⟩` (`main.tex:270`) of dimension
`2 * m = n - 2`. -/
abbrev GeomSympQuotSpace (m : ℕ) : Type :=
  permEvenSubspace (2 * m + 2) ⧸ Submodule.span (ZMod 2) {onesEvenF2 m}

/-- Linear projection `permEvenSubspace (2 * m + 2) →ₗ[ZMod 2] permEvenSubspace (2 * m + 1)`
sending `x` to its unique coset representative modulo `onesEvenF2 m` with last coordinate `0`. -/
@[expose] def geomSympProj (m : ℕ) :
    permEvenSubspace (2 * m + 2) →ₗ[ZMod 2] permEvenSubspace (2 * m + 1) where
  toFun x := ⟨fun i ↦ x.1 i.castSucc + x.1 (Fin.last (2 * m + 1)), by
    rw [mem_permEvenSubspace_iff, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    have hx := (mem_permEvenSubspace_iff x.1).mp x.2
    rw [Fin.sum_univ_castSucc] at hx
    have hcast : ((2 * m + 1 : ℕ) • x.1 (Fin.last (2 * m + 1))) = x.1 (Fin.last (2 * m + 1)) := by
      rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl,
        zero_mul, zero_add, Nat.cast_one, one_mul]
    rwa [hcast]⟩
  map_add' x y := Subtype.ext (funext fun i ↦ by dsimp only [Submodule.coe_add, Pi.add_apply]; ring)
  map_smul' c x := Subtype.ext (funext fun i ↦ by
    dsimp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)

/-- Linear section `permEvenSubspace (2 * m + 1) →ₗ[ZMod 2] permEvenSubspace (2 * m + 2)` padding
with `0` in the last coordinate. -/
@[expose] def geomSympSect (m : ℕ) :
    permEvenSubspace (2 * m + 1) →ₗ[ZMod 2] permEvenSubspace (2 * m + 2) where
  toFun u := ⟨Fin.snoc u.1 0, by
    rw [mem_permEvenSubspace_iff, Fin.sum_univ_castSucc]
    simp [(mem_permEvenSubspace_iff u.1).mp u.2]⟩
  map_add' u v := Subtype.ext (funext fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc])
  map_smul' c u := Subtype.ext (funext fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc])

lemma geomSympProj_ker_le (m : ℕ) :
    Submodule.span (ZMod 2) {onesEvenF2 m} ≤ LinearMap.ker (geomSympProj m) := by
  rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
  ext i; exact CharTwo.add_self_eq_zero 1

lemma geomSympProj_sect (m : ℕ) (u : permEvenSubspace (2 * m + 1)) :
    geomSympProj m (geomSympSect m u) = u := by
  ext i; dsimp [geomSympProj, geomSympSect]
  rw [Fin.snoc_last, Fin.snoc_castSucc, add_zero]

lemma geomSympSect_proj_sub_mem (m : ℕ) (x : permEvenSubspace (2 * m + 2)) :
    geomSympSect m (geomSympProj m x) - x ∈ Submodule.span (ZMod 2) {onesEvenF2 m} := by
  rw [Submodule.mem_span_singleton]
  refine ⟨x.1 (Fin.last (2 * m + 1)), Subtype.ext (funext fun i ↦ ?_)⟩
  simp only [Submodule.coe_smul, Submodule.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    onesEvenF2, onesVecF2, mul_one, geomSympSect, geomSympProj, LinearMap.coe_mk, AddHom.coe_mk]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last, zero_sub, CharTwo.neg_eq]
  · rw [Fin.snoc_castSucc, sub_eq_add_neg, CharTwo.neg_eq]
    calc x.1 (Fin.last (2 * m + 1))
        = (x.1 j.castSucc + x.1 j.castSucc) + x.1 (Fin.last (2 * m + 1)) := by
            rw [CharTwo.add_self_eq_zero, zero_add]
      _ = x.1 j.castSucc + x.1 (Fin.last (2 * m + 1)) + x.1 j.castSucc := by ring

/-- Canonical linear equivalence `GeomSympQuotSpace m ≃ₗ[ZMod 2] permEvenSubspace (2 * m + 1)`. -/
@[expose] def geomSympQuotModelEquiv (m : ℕ) :
    GeomSympQuotSpace m ≃ₗ[ZMod 2] permEvenSubspace (2 * m + 1) :=
  quotLinearEquivOfProj _ (geomSympProj m) (geomSympSect m)
    (geomSympProj_ker_le m) (geomSympProj_sect m) (geomSympSect_proj_sub_mem m)

theorem polarBilin_geomSympProj_eq (m : ℕ) (x y : permEvenSubspace (2 * m + 2)) :
    (permEvenForm (2 * m + 1)).polarBilin (geomSympProj m x) (geomSympProj m y) =
      geomSympAmbientForm m x.1 y.1 := by
  rw [polarBilin_permEvenForm, geomSympAmbientForm_apply,
    (mem_permEvenSubspace_iff x.1).mp x.2, zero_mul, zero_add]
  have hx : ∑ i : Fin (2 * m + 1), x.1 i.castSucc = x.1 (Fin.last (2 * m + 1)) := by
    have h := (mem_permEvenSubspace_iff x.1).mp x.2
    rw [Fin.sum_univ_castSucc] at h
    have h1 := congrArg (· + x.1 (Fin.last (2 * m + 1))) h
    rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at h1
  have hy : ∑ i : Fin (2 * m + 1), y.1 i.castSucc = y.1 (Fin.last (2 * m + 1)) := by
    have h := (mem_permEvenSubspace_iff y.1).mp y.2
    rw [Fin.sum_univ_castSucc] at h
    have h1 := congrArg (· + y.1 (Fin.last (2 * m + 1))) h
    rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at h1
  dsimp only [geomSympProj, LinearMap.coe_mk, AddHom.coe_mk]
  have hexp : ∀ i : Fin (2 * m + 1),
      (x.1 i.castSucc + x.1 (Fin.last (2 * m + 1))) *
        (y.1 i.castSucc + y.1 (Fin.last (2 * m + 1))) =
      x.1 i.castSucc * y.1 i.castSucc + x.1 i.castSucc * y.1 (Fin.last (2 * m + 1)) +
        x.1 (Fin.last (2 * m + 1)) * y.1 i.castSucc +
        x.1 (Fin.last (2 * m + 1)) * y.1 (Fin.last (2 * m + 1)) := fun _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hx, hy, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul,
    show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul, zero_add, Nat.cast_one, one_mul]
  symm
  rw [Fin.sum_univ_castSucc]
  set a := x.1 (Fin.last (2 * m + 1)) * y.1 (Fin.last (2 * m + 1))
  symm
  rw [add_assoc (∑ i : Fin (2 * m + 1), x.1 i.castSucc * y.1 i.castSucc) a a,
    CharTwo.add_self_eq_zero, add_zero]

/-- Induced nondegenerate alternating bilinear form on `GeomSympQuotSpace m` (`main.tex:270`). -/
@[expose] def geomSympQuotForm (m : ℕ) : LinearMap.BilinForm (ZMod 2) (GeomSympQuotSpace m) :=
  ((permEvenForm (2 * m + 1)).polarBilin).compl₁₂
    (geomSympQuotModelEquiv m).toLinearMap (geomSympQuotModelEquiv m).toLinearMap

@[simp] theorem geomSympQuotForm_mk (m : ℕ) (x y : permEvenSubspace (2 * m + 2)) :
    geomSympQuotForm m (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      geomSympAmbientForm m x.1 y.1 :=
  polarBilin_geomSympProj_eq m x y

theorem isAlt_geomSympQuotForm (m : ℕ) : (geomSympQuotForm m).IsAlt := fun q ↦ by
  change (permEvenForm (2 * m + 1)).polarBilin
    (geomSympQuotModelEquiv m q) (geomSympQuotModelEquiv m q) = 0
  rw [polarBilin_permEvenForm]
  have hsq : ∀ a : ZMod 2, a * a = a := fun a ↦ by rcases zmod2_cases a with rfl | rfl <;> rfl
  simp_rw [hsq]
  exact (mem_permEvenSubspace_iff _).mp (geomSympQuotModelEquiv m q).2

theorem nondegenerate_geomSympQuotForm (m : ℕ) : (geomSympQuotForm m).Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (isAlt_geomSympQuotForm m).isRefl).mpr fun q hq ↦ (geomSympQuotModelEquiv m).injective ?_
  rw [map_zero]
  refine (polarBilin_permEvenForm_nondegenerate m).1 _ fun v ↦ ?_
  exact hq ((geomSympQuotModelEquiv m).symm v) ▸ by simp [geomSympQuotForm]

/-- Pair-sum vector `w_i + w_j` inside `permEvenSubspace N` for `i ≠ j`. -/
@[expose] def pairEvenVecF2 {N : ℕ} (i j : Fin N) (hij : i ≠ j) : permEvenSubspace N :=
  ⟨Pi.single i 1 + Pi.single j 1, by
    rw [mem_permEvenSubspace_iff, Pi.add_def, Finset.sum_add_distrib,
      sum_pi_single_apply, sum_pi_single_apply]
    have _ := hij; exact CharTwo.add_self_eq_zero 1⟩

/-- Permutation action of `τ ∈ Equiv.Perm (Fin (2 * m + 2))` on `GeomSympQuotSpace m`. -/
@[expose] def geomSympQuotEquiv (m : ℕ) (τ : Equiv.Perm (Fin (2 * m + 2))) :
    GeomSympQuotSpace m ≃ₗ[ZMod 2] GeomSympQuotSpace m :=
  let L := Submodule.span (ZMod 2) {onesEvenF2 m}
  let f : permEvenSubspace (2 * m + 2) →ₗ[ZMod 2] permEvenSubspace (2 * m + 2) :=
    { toFun := fun x ↦ ⟨permCoordEquiv (ZMod 2) (2 * m + 2) τ x.1, by
        rw [mem_permEvenSubspace_iff, sum_permCoordEquiv]
        exact (mem_permEvenSubspace_iff x.1).mp x.2⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  let fInv : permEvenSubspace (2 * m + 2) →ₗ[ZMod 2] permEvenSubspace (2 * m + 2) :=
    { toFun := fun x ↦ ⟨permCoordEquiv (ZMod 2) (2 * m + 2) τ⁻¹ x.1, by
        rw [mem_permEvenSubspace_iff, sum_permCoordEquiv]
        exact (mem_permEvenSubspace_iff x.1).mp x.2⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  have hfL : Submodule.map f L ≤ L := by
    rw [Submodule.map_span_le]; rintro _ rfl
    have hfix : f (onesEvenF2 m) = onesEvenF2 m := Subtype.ext rfl
    rw [hfix]; exact Submodule.subset_span (Set.mem_singleton _)
  have hfInvL : Submodule.map fInv L ≤ L := by
    rw [Submodule.map_span_le]; rintro _ rfl
    have hfix : fInv (onesEvenF2 m) = onesEvenF2 m := Subtype.ext rfl
    rw [hfix]; exact Submodule.subset_span (Set.mem_singleton _)
  { toLinearMap := Submodule.mapQ L L f (Submodule.map_le_iff_le_comap.mp hfL)
    invFun := Submodule.mapQ L L fInv (Submodule.map_le_iff_le_comap.mp hfInvL)
    left_inv := fun q ↦ Submodule.Quotient.induction_on L q fun x ↦
      congrArg Submodule.Quotient.mk (Subtype.ext (funext fun i ↦ by
        dsimp only [f, fInv, LinearMap.coe_mk, AddHom.coe_mk]; simp))
    right_inv := fun q ↦ Submodule.Quotient.induction_on L q fun x ↦
      congrArg Submodule.Quotient.mk (Subtype.ext (funext fun i ↦ by
        dsimp only [f, fInv, LinearMap.coe_mk, AddHom.coe_mk]; simp)) }

/-- Homomorphism `ψ : Equiv.Perm (Fin (2 * m + 2)) →* (geomSympQuotForm m).isometryGroup`
(`main.tex:270`). -/
@[expose] def geomSympQuotHom (m : ℕ) :
    Equiv.Perm (Fin (2 * m + 2)) →* (geomSympQuotForm m).isometryGroup where
  toFun τ := ⟨geomSympQuotEquiv m τ, LinearMap.BilinForm.mem_isometryGroup_iff.mpr fun q₁ q₂ ↦
    Submodule.Quotient.induction_on _ q₁ fun x ↦
      Submodule.Quotient.induction_on _ q₂ fun y ↦ by
        let fx : permEvenSubspace (2 * m + 2) :=
          ⟨permCoordEquiv (ZMod 2) (2 * m + 2) τ x.1, by
            rw [mem_permEvenSubspace_iff, sum_permCoordEquiv]
            exact (mem_permEvenSubspace_iff x.1).mp x.2⟩
        let fy : permEvenSubspace (2 * m + 2) :=
          ⟨permCoordEquiv (ZMod 2) (2 * m + 2) τ y.1, by
            rw [mem_permEvenSubspace_iff, sum_permCoordEquiv]
            exact (mem_permEvenSubspace_iff y.1).mp y.2⟩
        change geomSympQuotForm m (Submodule.Quotient.mk fx) (Submodule.Quotient.mk fy) =
          geomSympQuotForm m (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)
        rw [geomSympQuotForm_mk, geomSympQuotForm_mk, geomSympAmbientForm_apply,
          geomSympAmbientForm_apply]
        dsimp only [fx, fy]
        rw [sum_permCoordEquiv, sum_permCoordEquiv]
        congr 1
        exact Equiv.sum_comp τ⁻¹ (fun i ↦ x.1 i * y.1 i)⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun q ↦
    Submodule.Quotient.induction_on _ q fun x ↦
      congrArg Submodule.Quotient.mk (Subtype.ext (funext fun i ↦ by
        dsimp only [geomSympQuotEquiv, LinearEquiv.coe_mk, Submodule.mapQ_apply,
          LinearMap.coe_mk, AddHom.coe_mk, permCoordEquiv_apply]; simp)))
  map_mul' τ₁ τ₂ := Subtype.ext (LinearEquiv.ext fun q ↦
    Submodule.Quotient.induction_on _ q fun x ↦
      congrArg Submodule.Quotient.mk (Subtype.ext (funext fun i ↦ by
        dsimp only [geomSympQuotEquiv, LinearEquiv.coe_mk, Submodule.mapQ_apply,
          LinearMap.coe_mk, AddHom.coe_mk, permCoordEquiv_apply]; simp)))

/-- **Swap-to-transvection identity (`main.tex:270`)**: on `GeomSympQuotSpace m`, every coordinate
transposition `(i j)` equals the symplectic transvection `t([w_i + w_j])`. -/
theorem geomSympQuotHom_swap (m : ℕ) {i j : Fin (2 * m + 2)} (hij : i ≠ j) :
    geomSympQuotHom m (Equiv.swap i j) =
      symplecticTransvectionElem (isAlt_geomSympQuotForm m)
        (Submodule.Quotient.mk (pairEvenVecF2 i j hij)) := by
  refine Subtype.ext (LinearEquiv.ext fun q ↦
    Submodule.Quotient.induction_on _ q fun x ↦ ?_)
  rw [coe_symplecticTransvectionElem, LinearMap.BilinForm.symplecticTransvection_apply, one_mul]
  simp only [geomSympQuotHom, MonoidHom.coe_mk, OneHom.coe_mk, geomSympQuotEquiv,
    LinearEquiv.coe_mk, Submodule.mapQ_apply]
  rw [geomSympQuotForm_mk, geomSympAmbientForm_apply,
    (mem_permEvenSubspace_iff (pairEvenVecF2 i j hij).1).mp (pairEvenVecF2 i j hij).2,
    zero_mul, zero_add]
  have hpair : ∑ k : Fin (2 * m + 2), (pairEvenVecF2 i j hij).1 k * x.1 k = x.1 i + x.1 j := by
    dsimp only [pairEvenVecF2, Pi.add_apply]
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1 <;> [rw [Finset.sum_eq_single i]; rw [Finset.sum_eq_single j]] <;>
      simp (config := { contextual := true })
  rw [hpair, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun k ↦ ?_))
  simp only [LinearMap.coe_mk, AddHom.coe_mk, permCoordEquiv_apply, Equiv.swap_inv,
    Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    pairEvenVecF2]
  by_cases hki : k = i
  · subst k; simp only [Equiv.swap_apply_left, Pi.single_apply, ↓reduceIte, ite_eq_right hij]
    rw [add_zero, mul_one, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · by_cases hkj : k = j
    · subst k
      simp only [Equiv.swap_apply_right, Pi.single_apply, ite_eq_right hij.symm, ↓reduceIte]
      rw [zero_add, mul_one, add_comm (x.1 i) (x.1 j), ← add_assoc,
        CharTwo.add_self_eq_zero, zero_add]
    · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]

private lemma pairEvenVecF2_mk_ne_zero {m : ℕ} (hm : 1 ≤ m) {i j : Fin (2 * m + 2)} (hij : i ≠ j) :
    (Submodule.Quotient.mk (pairEvenVecF2 i j hij) : GeomSympQuotSpace m) ≠ 0 := by
  intro h0
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h0
  obtain ⟨c, hc⟩ := h0
  rcases zmod2_cases c with rfl | rfl
  · have hi := congrFun (congrArg Subtype.val hc) i
    simp [pairEvenVecF2, hij] at hi
  · obtain ⟨k, hki, hkj⟩ := exists_ne_pair_fin (by omega) i j
    have hk := congrFun (congrArg Subtype.val hc) k
    simp [pairEvenVecF2, onesEvenF2, hki, hkj] at hk

private lemma polarBilin_stdMinusZMod2_eq_symplecticFormF2 (k : ℕ)
    (x y : Fin (2 * k + 2) → ZMod 2) :
    (QuadraticForm.stdMinusZMod2 k).polarBilin x y = symplecticFormF2 (k + 1) x y := by
  have hplus : ∀ m (u v : Fin (2 * m) → ZMod 2),
      (QuadraticForm.stdPlusZMod2 m).polarBilin u v = symplecticFormF2 m u v := by
    intro m u v
    rw [polarBilin_apply_apply, QuadraticMap.polar, QuadraticForm.stdPlusZMod2_apply,
      QuadraticForm.stdPlusZMod2_apply, QuadraticForm.stdPlusZMod2_apply, symplecticFormF2_apply,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    let emb : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
      { toFun := fun s ↦ match s with
          | Sum.inl r => ⟨2 * r.1, by omega⟩
          | Sum.inr r => ⟨2 * r.1 + 1, by omega⟩
        invFun := fun i ↦ if i.1 % 2 = 0 then Sum.inl ⟨i.1 / 2, by omega⟩
          else Sum.inr ⟨i.1 / 2, by omega⟩
        left_inv := fun s ↦ by
          rcases s with r | r <;> dsimp <;> split_ifs with h
          · congr 1; ext; dsimp; omega
          · omega
          · omega
          · congr 1; ext; dsimp; omega
        right_inv := fun i ↦ by dsimp; split_ifs <;> (ext; dsimp; omega) }
    rw [← emb.sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hp0 : symplecticPartner (⟨2 * r.1, by omega⟩ : Fin (2 * m)) = ⟨2 * r.1 + 1, by omega⟩ := by
      ext; simp [symplecticPartner_val]
    have hp1 : symplecticPartner (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * r.1, by omega⟩ := by
      ext; simp [symplecticPartner_val]
    simp only [emb, Equiv.coe_fn_mk, hp0, hp1, Pi.add_apply]; ring
  rw [polarBilin_apply_apply, QuadraticMap.polar, QuadraticForm.stdMinusZMod2_apply,
    QuadraticForm.stdMinusZMod2_apply, QuadraticForm.stdMinusZMod2_apply]
  have h1 := hplus (k + 1) x y
  rw [polarBilin_apply_apply, QuadraticMap.polar, QuadraticForm.stdPlusZMod2_apply,
    QuadraticForm.stdPlusZMod2_apply, QuadraticForm.stdPlusZMod2_apply] at h1
  rw [← h1]
  have hsum : ∀ z : Fin (2 * (k + 1)) → ZMod 2,
      (∑ i : Fin (k + 1), z ⟨2 * i.1, by omega⟩ * z ⟨2 * i.1 + 1, by omega⟩) =
        z 0 * z 1 + ∑ i : Fin k, z ⟨2 * i.1 + 2, by omega⟩ * z ⟨2 * i.1 + 3, by omega⟩ :=
    fun z ↦ Fin.sum_univ_succ _
  rw [hsum (x + y), hsum x, hsum y]
  simp only [Pi.add_apply]
  have hsq : ∀ a : ZMod 2, a ^ 2 = a := fun a ↦ by rcases zmod2_cases a with rfl | rfl <;> rfl
  simp only [hsq]
  have hcancel (a₀ a₁ b₀ b₁ s₁ s₂ s₃ : ZMod 2) :
      (a₀ + b₀ + (a₀ + b₀) * (a₁ + b₁) + (a₁ + b₁) + s₁) -
        (a₀ + a₀ * a₁ + a₁ + s₂) - (b₀ + b₀ * b₁ + b₁ + s₃) =
      ((a₀ + b₀) * (a₁ + b₁) + s₁) - (a₀ * a₁ + s₂) - (b₀ * b₁ + s₃) := by ring
  exact hcancel (x 0) (x 1) (y 0) (y 1) _ _ _

/-- Symplectic linear equivalence `GeomSympQuotSpace m ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2)` carrying
`geomSympQuotForm m` to `symplecticFormF2 m`. -/
noncomputable def geomSympStdEquiv (m : ℕ) (hm : 1 ≤ m) :
    GeomSympQuotSpace m ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2) :=
  if hmod : m % 4 = 0 ∨ m % 4 = 3 then
    (geomSympQuotModelEquiv m).trans
      (Classical.choice
        (show (permEvenForm (2 * m + 1)).Equivalent (QuadraticForm.stdPlusZMod2 m) by
          simpa [hmod] using equivalent_permEvenForm_odd m hm)).toLinearEquiv
  else
    ((geomSympQuotModelEquiv m).trans
      (Classical.choice
        (show (permEvenForm (2 * m + 1)).Equivalent (QuadraticForm.stdMinusZMod2 (m - 1)) by
          simpa [hmod] using equivalent_permEvenForm_odd m hm)).toLinearEquiv).trans
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr (by omega : 2 * m = 2 * (m - 1) + 2)))

theorem geomSympStdEquiv_preserves_form (m : ℕ) (hm : 1 ≤ m)
    (q₁ q₂ : GeomSympQuotSpace m) :
    symplecticFormF2 m (geomSympStdEquiv m hm q₁) (geomSympStdEquiv m hm q₂) =
      geomSympQuotForm m q₁ q₂ := by
  dsimp only [geomSympStdEquiv]
  split_ifs with hmod
  · set e : (permEvenForm (2 * m + 1)).IsometryEquiv (QuadraticForm.stdPlusZMod2 m) :=
      Classical.choice
        (show (permEvenForm (2 * m + 1)).Equivalent (QuadraticForm.stdPlusZMod2 m) by
          simpa [hmod] using equivalent_permEvenForm_odd m hm)
    have hpol : (QuadraticForm.stdPlusZMod2 m).polarBilin (e (geomSympQuotModelEquiv m q₁))
        (e (geomSympQuotModelEquiv m q₂)) = geomSympQuotForm m q₁ q₂ := by
      change _ = (permEvenForm (2 * m + 1)).polarBilin
        (geomSympQuotModelEquiv m q₁) (geomSympQuotModelEquiv m q₂)
      rw [polarBilin_apply_apply, polarBilin_apply_apply, QuadraticMap.polar, QuadraticMap.polar,
        ← map_add e, e.map_app, e.map_app, e.map_app]
    rw [← hpol, polarBilin_apply_apply, QuadraticMap.polar, QuadraticForm.stdPlusZMod2_apply,
      QuadraticForm.stdPlusZMod2_apply, QuadraticForm.stdPlusZMod2_apply, symplecticFormF2_apply]
    dsimp only [LinearEquiv.trans_apply]
    change (∑ x : Fin (2 * m), e (geomSympQuotModelEquiv m q₁) x *
        e (geomSympQuotModelEquiv m q₂) (symplecticPartner x)) = _
    set u := e (geomSympQuotModelEquiv m q₁)
    set v := e (geomSympQuotModelEquiv m q₂)
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    let emb : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
      { toFun := fun s ↦ match s with
          | Sum.inl r => ⟨2 * r.1, by omega⟩
          | Sum.inr r => ⟨2 * r.1 + 1, by omega⟩
        invFun := fun i ↦ if i.1 % 2 = 0 then Sum.inl ⟨i.1 / 2, by omega⟩
          else Sum.inr ⟨i.1 / 2, by omega⟩
        left_inv := fun s ↦ by
          rcases s with r | r <;> dsimp <;> split_ifs with h
          · congr 1; ext; dsimp; omega
          · omega
          · omega
          · congr 1; ext; dsimp; omega
        right_inv := fun i ↦ by dsimp; split_ifs <;> (ext; dsimp; omega) }
    rw [← emb.sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hp0 : symplecticPartner (⟨2 * r.1, by omega⟩ : Fin (2 * m)) = ⟨2 * r.1 + 1, by omega⟩ := by
      ext; simp [symplecticPartner_val]
    have hp1 : symplecticPartner (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * r.1, by omega⟩ := by
      ext; simp [symplecticPartner_val]
    simp only [emb, Equiv.coe_fn_mk, hp0, hp1, Pi.add_apply]; ring
  · set e : (permEvenForm (2 * m + 1)).IsometryEquiv (QuadraticForm.stdMinusZMod2 (m - 1)) :=
      Classical.choice
        (show (permEvenForm (2 * m + 1)).Equivalent (QuadraticForm.stdMinusZMod2 (m - 1)) by
          simpa [hmod] using equivalent_permEvenForm_odd m hm)
    have hpol : (QuadraticForm.stdMinusZMod2 (m - 1)).polarBilin (e (geomSympQuotModelEquiv m q₁))
        (e (geomSympQuotModelEquiv m q₂)) = geomSympQuotForm m q₁ q₂ := by
      change _ = (permEvenForm (2 * m + 1)).polarBilin
        (geomSympQuotModelEquiv m q₁) (geomSympQuotModelEquiv m q₂)
      rw [polarBilin_apply_apply, polarBilin_apply_apply, QuadraticMap.polar, QuadraticMap.polar,
        ← map_add e, e.map_app, e.map_app, e.map_app]
    rw [polarBilin_stdMinusZMod2_eq_symplecticFormF2] at hpol
    rw [← hpol, symplecticFormF2_apply, symplecticFormF2_apply]
    let fc := finCongr (by omega : 2 * m = 2 * (m - 1) + 2)
    let fc2 := finCongr (by omega : 2 * m = 2 * (m - 1 + 1))
    rw [← fc2.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpart : fc (symplecticPartner i) = symplecticPartner (fc2 i) := by
      ext; simp [fc, fc2, symplecticPartner_val]
    dsimp only [LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply]
    change e (geomSympQuotModelEquiv m q₁) (fc i) *
      e (geomSympQuotModelEquiv m q₂) (fc (symplecticPartner i)) = _
    rw [congrArg (e (geomSympQuotModelEquiv m q₁)) (show fc i = fc2 i from Fin.ext rfl),
      congrArg (e (geomSympQuotModelEquiv m q₂)) hpart]

/-- **Subsection 5.1 symplectic representation (`main.tex:269–270`)**:
homomorphism `Equiv.Perm (Fin (2 * m + 2)) →* (symplecticFormF2 m).isometryGroup` obtained by
conjugating `geomSympQuotHom m` by the symplectic isometry `geomSympStdEquiv m`. -/
noncomputable def geomSympEmbed (m : ℕ) (hm : 1 ≤ m) :
    Equiv.Perm (Fin (2 * m + 2)) →* (symplecticFormF2 m).isometryGroup where
  toFun τ :=
    let E := geomSympStdEquiv m hm
    ⟨(E.symm.trans (geomSympQuotHom m τ).1).trans E,
      LinearMap.BilinForm.mem_isometryGroup_iff.mpr fun x y ↦ by
        simp only [LinearEquiv.trans_apply]
        rw [geomSympStdEquiv_preserves_form,
          (LinearMap.BilinForm.mem_isometryGroup_iff.mp (geomSympQuotHom m τ).2),
          ← geomSympStdEquiv_preserves_form m hm (E.symm x) (E.symm y),
          E.apply_symm_apply, E.apply_symm_apply]⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun x ↦ by simp [map_one])
  map_mul' τ₁ τ₂ := Subtype.ext (LinearEquiv.ext fun x ↦ by simp [map_mul])

/-- Every swap in `Equiv.Perm (Fin (2 * m + 2))` maps into `symplecticTransvectionSet` under
`geomSympEmbed m hm` (`main.tex:270`). -/
theorem geomSympEmbed_isSwap_mem {m : ℕ} (hm : 1 ≤ m) {τ : Equiv.Perm (Fin (2 * m + 2))}
    (hτ : τ.IsSwap) :
    geomSympEmbed m hm τ ∈ symplecticTransvectionSet (isAlt_symplecticFormF2 m) := by
  rcases hτ with ⟨i, j, hij, rfl⟩
  let E := geomSympStdEquiv m hm
  let q₀ : GeomSympQuotSpace m := Submodule.Quotient.mk (pairEvenVecF2 i j hij)
  have hq₀ : E q₀ ≠ 0 := fun h0 ↦
    pairEvenVecF2_mk_ne_zero hm hij (E.injective (h0.trans (map_zero E).symm))
  refine ⟨E q₀, hq₀, LinearEquiv.ext fun x ↦ ?_⟩
  change E (((geomSympQuotHom m (Equiv.swap i j)).1) (E.symm x)) =
    (isAlt_symplecticFormF2 m).symplecticTransvection (E q₀) 1 x
  rw [geomSympQuotHom_swap m hij, coe_symplecticTransvectionElem,
    LinearMap.BilinForm.symplecticTransvection_apply,
    LinearMap.BilinForm.symplecticTransvection_apply, one_mul, one_mul, map_add, map_smul,
    E.apply_symm_apply, ← geomSympStdEquiv_preserves_form m hm q₀ (E.symm x), E.apply_symm_apply]

/-- **Faithfulness of the Section 5.1 symplectic representation (`main.tex:268, 270`)**:
for every `2 ≤ m` (`2 * m + 2 ≥ 6`), `geomSympEmbed m` is injective. -/
theorem geomSympEmbed_injective {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective (geomSympEmbed m (by omega)) := by
  refine injective_of_perm_five_le_swap_ne (by omega) _ fun heq ↦ ?_
  let i₀ : Fin (2 * m + 2) := ⟨0, by omega⟩
  let i₁ : Fin (2 * m + 2) := ⟨1, by omega⟩
  let i₂ : Fin (2 * m + 2) := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by dsimp only [i₀, i₁]; omega)
  have h02 : i₀ ≠ i₂ := Fin.ne_of_val_ne (by dsimp only [i₀, i₂]; omega)
  have hquot : geomSympQuotHom m (Equiv.swap i₀ i₁) = geomSympQuotHom m (Equiv.swap i₀ i₂) := by
    refine Subtype.ext (LinearEquiv.ext fun q ↦ (geomSympStdEquiv m (by omega)).injective ?_)
    have h := DFunLike.congr_fun (congrArg Subtype.val heq) (geomSympStdEquiv m (by omega) q)
    dsimp only [geomSympEmbed, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.trans_apply] at h
    rwa [LinearEquiv.symm_apply_apply] at h
  rw [geomSympQuotHom_swap m h01, geomSympQuotHom_swap m h02] at hquot
  have hv_eq := (symplecticTransvection_eq_iff (isAlt_geomSympQuotForm m)
    (nondegenerate_geomSympQuotForm m) _ _).mp (congrArg Subtype.val hquot)
  rw [Submodule.Quotient.eq, Submodule.mem_span_singleton] at hv_eq
  obtain ⟨c, hc⟩ := hv_eq
  rcases zmod2_cases c with rfl | rfl
  · have h1 := congrFun (congrArg Subtype.val hc) i₁
    have h10 : i₁ ≠ i₀ := h01.symm
    have h12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by dsimp only [i₁, i₂]; omega)
    simp [pairEvenVecF2, h10, h12] at h1
  · let i₃ : Fin (2 * m + 2) := ⟨3, by omega⟩
    have h3 := congrFun (congrArg Subtype.val hc) i₃
    have h30 : i₃ ≠ i₀ := Fin.ne_of_val_ne (by dsimp only [i₃, i₀]; omega)
    have h31 : i₃ ≠ i₁ := Fin.ne_of_val_ne (by dsimp only [i₃, i₁]; omega)
    have h32 : i₃ ≠ i₂ := Fin.ne_of_val_ne (by dsimp only [i₃, i₂]; omega)
    simp [pairEvenVecF2, onesEvenF2, h30, h31, h32] at h3

end SymplecticF2

section UnitaryF4

/-- Shorthand for the four-element field `GaloisField 2 2`. -/
abbrev F4G := GaloisField 2 2

/-- Involutory Frobenius automorphism `x ↦ x ^ 2` of `GaloisField 2 2`. -/
noncomputable abbrev σF4G : F4G →+* F4G := iterateFrobeniusEquiv F4G 2 1

private lemma f4g_card : Nat.card F4G = 4 := GaloisField.card 2 2 two_ne_zero

private lemma f4g_two_zero : (2 : F4G) = 0 :=
  TauCeti.two_eq_zero_of_natCard_eq_four f4g_card

private lemma f4g_add_self (a : F4G) : a + a = 0 := by
  rw [← two_mul, f4g_two_zero, zero_mul]

private lemma f4g_neg_eq (a : F4G) : -a = a :=
  neg_eq_iff_add_eq_zero.mpr (f4g_add_self a)

private lemma f4g_frob_sq (a : F4G) : σF4G a = a ^ 2 := by
  simp [σF4G, iterateFrobeniusEquiv, frobenius_def, _root_.sq]

/-- Chosen primitive third root of unity `ω ∈ GaloisField 2 2` satisfying `ω ^ 2 + ω + 1 = 0`. -/
noncomputable def omegaF4 : F4G :=
  Classical.choose
    (TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four
      (GaloisField.card 2 2 two_ne_zero))

private lemma omegaF4_rel : omegaF4 ^ 2 + omegaF4 + 1 = 0 :=
  Classical.choose_spec
    (TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four
      (GaloisField.card 2 2 two_ne_zero))

private lemma omegaF4_cube : omegaF4 ^ 3 = 1 := by
  linear_combination (omegaF4 - 1) * omegaF4_rel

private lemma omegaF4_four : omegaF4 ^ 4 = omegaF4 := by
  calc omegaF4 ^ 4 = omegaF4 ^ 3 * omegaF4 := by ring
    _ = omegaF4 := by rw [omegaF4_cube, one_mul]

/-- Zero-sum hyperplane `W' = {x : Fin N → GaloisField 2 2 | ∑ i, x i = 0}` (`main.tex:272`). -/
@[expose]
def geomUnitaryHyperplane (N : ℕ) : Submodule (GaloisField 2 2) (Fin N → GaloisField 2 2) where
  carrier := {x | ∑ i : Fin N, x i = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change ∑ i : Fin N, (a i + b i) = 0
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  smul_mem' c {a} ha := by
    change ∑ i : Fin N, c * a i = 0
    rw [← Finset.mul_sum, ha, mul_zero]

@[simp, grind =] theorem mem_geomUnitaryHyperplane_iff {N : ℕ} (x : Fin N → GaloisField 2 2) :
    x ∈ geomUnitaryHyperplane N ↔ ∑ i : Fin N, x i = 0 := Iff.rfl

/-- In `main.tex:272`, `{x ∈ W | (x, w_1 + ... + w_{2m+2}) = 0}` equals
`geomUnitaryHyperplane (2 * m + 2)`. -/
theorem stdHermitianFormF4_ones_eq_zero_iff (m : ℕ) (x : Fin (2 * m + 2) → GaloisField 2 2) :
    LinearMap.stdHermitianFormF4 (2 * m + 2) x (fun _ ↦ 1) = 0 ↔
      x ∈ geomUnitaryHyperplane (2 * m + 2) := by
  rw [LinearMap.stdHermitianFormF4_apply, mem_geomUnitaryHyperplane_iff]
  simp only [mul_one]
  change (∑ i : Fin (2 * m + 2), σF4G (x i)) = 0 ↔ _
  rw [← map_sum σF4G, f4g_frob_sq]
  exact pow_eq_zero_iff (by decide)

/-- The radical generator `w_1 + ... + w_{2m+2}` inside `geomUnitaryHyperplane (2 * m + 2)`. -/
noncomputable def onesSubF4 (m : ℕ) : geomUnitaryHyperplane (2 * m + 2) :=
  ⟨fun _ ↦ 1, by
    rw [mem_geomUnitaryHyperplane_iff, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, f4g_two_zero,
      zero_mul, zero_add]⟩

/-- Quotient unitary space `V = W' ⧸ ⟨w_1 + ... + w_{2m+2}⟩` (`main.tex:272`) of dimension
`2 * m = n - 2` over `GaloisField 2 2`. -/
abbrev GeomUnitaryQuotSpace (m : ℕ) : Type :=
  geomUnitaryHyperplane (2 * m + 2) ⧸ Submodule.span (GaloisField 2 2) {onesSubF4 m}

private lemma sum_fin_two_mul_succ_add_two {R : Type*} [AddCommMonoid R] (m : ℕ)
    (f : Fin (2 * (m + 1) + 2) → R) :
    ∑ k : Fin (2 * (m + 1) + 2), f k =
      (∑ j : Fin (2 * m + 1), f ⟨j.1, by omega⟩) +
        f ⟨2 * m + 1, by omega⟩ + f ⟨2 * m + 2, by omega⟩ + f ⟨2 * m + 3, by omega⟩ := by
  have heq : 2 * (m + 1) + 2 = (2 * m + 1) + 1 + 1 + 1 := by omega
  let e := finCongr heq
  rw [← e.symm.sum_comp, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rfl

/-- Linear reduction from `geomUnitaryHyperplane (2 * (m + 1) + 2)` to
`geomUnitaryHyperplane (2 * m + 2)` summing the last three coordinates into `2 * m + 1`. -/
noncomputable def unitaryReduce (m : ℕ) :
    geomUnitaryHyperplane (2 * (m + 1) + 2) →ₗ[GaloisField 2 2]
      geomUnitaryHyperplane (2 * m + 2) where
  toFun x :=
    ⟨fun i ↦
      if hi : i.1 < 2 * m + 1 then x.1 ⟨i.1, by omega⟩
      else x.1 ⟨2 * m + 1, by omega⟩ + x.1 ⟨2 * m + 2, by omega⟩ + x.1 ⟨2 * m + 3, by omega⟩, by
      rw [mem_geomUnitaryHyperplane_iff, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
      have hx := (mem_geomUnitaryHyperplane_iff x.1).mp x.2
      rw [sum_fin_two_mul_succ_add_two m x.1] at hx
      have hcast : (∑ i : Fin (2 * m + 1), x.1 ⟨i.1, by omega⟩) =
          ∑ j : Fin (2 * m + 1), x.1 ⟨j.1, by omega⟩ := rfl
      linear_combination hx⟩
  map_add' x y := Subtype.ext (funext fun i ↦ by
    dsimp only [Submodule.coe_add, Pi.add_apply]; split_ifs <;> ring)
  map_smul' r x := Subtype.ext (funext fun i ↦ by
    dsimp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring)

/-- Recursive DFT-3 linear projection `geomUnitaryHyperplane (2 * m + 2) →ₗ (Fin (2 * m) → F_4)`
sending `onesSubF4 m` to `0` and preserving the standard Hermitian form. -/
noncomputable def geomUnitaryProj :
    (m : ℕ) → geomUnitaryHyperplane (2 * m + 2) →ₗ[GaloisField 2 2] (Fin (2 * m) → GaloisField 2 2)
  | 0 => 0
  | m + 1 =>
    { toFun := fun x j ↦
        if hj : j.1 < 2 * m then geomUnitaryProj m (unitaryReduce m x) ⟨j.1, hj⟩
        else if j.1 = 2 * m then
          x.1 ⟨2 * m + 1, by omega⟩ + omegaF4 ^ 2 * x.1 ⟨2 * m + 2, by omega⟩ +
            omegaF4 * x.1 ⟨2 * m + 3, by omega⟩
        else
          x.1 ⟨2 * m + 1, by omega⟩ + omegaF4 * x.1 ⟨2 * m + 2, by omega⟩ +
            omegaF4 ^ 2 * x.1 ⟨2 * m + 3, by omega⟩
      map_add' := fun x y ↦ funext fun j ↦ by
        dsimp only [Pi.add_apply, Submodule.coe_add]
        by_cases hj : j.1 < 2 * m
        · simp only [hj, ↓reduceDIte, map_add, Pi.add_apply]
        · simp only [hj, ↓reduceDIte]; split_ifs <;> ring
      map_smul' := fun r x ↦ funext fun j ↦ by
        dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_smul]
        by_cases hj : j.1 < 2 * m
        · simp only [hj, ↓reduceDIte, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
        · simp only [hj, ↓reduceDIte]; split_ifs <;> ring }

/-- Underlying recursive map of the DFT-3 linear section `geomUnitarySect`. -/
noncomputable def geomUnitarySectFun :
    (m : ℕ) → (Fin (2 * m) → GaloisField 2 2) → geomUnitaryHyperplane (2 * m + 2)
  | 0, _ => 0
  | m + 1, u =>
    let z := geomUnitarySectFun m (fun i ↦ u ⟨i.1, by omega⟩)
    let s := z.1 ⟨2 * m + 1, by omega⟩
    let c₁ := u ⟨2 * m, by omega⟩
    let c₂ := u ⟨2 * m + 1, by omega⟩
    ⟨fun k ↦
      if hk : k.1 < 2 * m + 1 then z.1 ⟨k.1, by omega⟩
      else if k.1 = 2 * m + 1 then s + c₁ + c₂
      else if k.1 = 2 * m + 2 then s + omegaF4 * c₁ + omegaF4 ^ 2 * c₂
      else s + omegaF4 ^ 2 * c₁ + omegaF4 * c₂, by
      rw [mem_geomUnitaryHyperplane_iff, sum_fin_two_mul_succ_add_two m]
      have hz := (mem_geomUnitaryHyperplane_iff z.1).mp z.2
      rw [Fin.sum_univ_castSucc] at hz
      dsimp only
      simp only [Fin.is_lt, ↓reduceDIte, show ¬ (2 * m + 1 < 2 * m + 1) by omega,
        show ¬ (2 * m + 2 < 2 * m + 1) by omega, show ¬ (2 * m + 3 < 2 * m + 1) by omega,
        show ¬ (2 * m + 2 = 2 * m + 1) by omega, show ¬ (2 * m + 3 = 2 * m + 1) by omega,
        show ¬ (2 * m + 3 = 2 * m + 2) by omega, ↓reduceIte]
      have hsum_3 : (s + c₁ + c₂) + (s + omegaF4 * c₁ + omegaF4 ^ 2 * c₂) +
          (s + omegaF4 ^ 2 * c₁ + omegaF4 * c₂) = s := by
        linear_combination s * f4g_two_zero + (c₁ + c₂) * omegaF4_rel
      have hcast_eq : (∑ i : Fin (2 * m + 1), z.1 ⟨i.1, by omega⟩) =
          ∑ i : Fin (2 * m + 1), z.1 i.castSucc := rfl
      rw [hcast_eq]
      have hs_eq : z.1 (Fin.last (2 * m + 1)) = s := rfl
      rw [hs_eq] at hz
      calc (∑ i : Fin (2 * m + 1), z.1 i.castSucc) + (s + c₁ + c₂) +
              (s + omegaF4 * c₁ + omegaF4 ^ 2 * c₂) +
              (s + omegaF4 ^ 2 * c₁ + omegaF4 * c₂)
          = (∑ i : Fin (2 * m + 1), z.1 i.castSucc) +
              ((s + c₁ + c₂) + (s + omegaF4 * c₁ + omegaF4 ^ 2 * c₂) +
                (s + omegaF4 ^ 2 * c₁ + omegaF4 * c₂)) := by ring
        _ = (∑ i : Fin (2 * m + 1), z.1 i.castSucc) + s := by rw [hsum_3]
        _ = 0 := hz⟩

lemma geomUnitarySectFun_add :
    ∀ (m : ℕ) (u v : Fin (2 * m) → GaloisField 2 2),
      geomUnitarySectFun m (u + v) = geomUnitarySectFun m u + geomUnitarySectFun m v
  | 0, _, _ => Subtype.ext (funext fun i ↦ by simp [geomUnitarySectFun])
  | m + 1, u, v => Subtype.ext (funext fun k ↦ by
      simp only [geomUnitarySectFun, Submodule.coe_add, Pi.add_apply]
      have hsub : (fun i : Fin (2 * m) ↦ u ⟨i.1, by omega⟩ + v ⟨i.1, by omega⟩) =
          (fun i ↦ u ⟨i.1, by omega⟩) + (fun i ↦ v ⟨i.1, by omega⟩) := rfl
      rw [hsub, geomUnitarySectFun_add m]
      simp only [Submodule.coe_add, Pi.add_apply]
      split_ifs <;> ring)

lemma geomUnitarySectFun_smul :
    ∀ (m : ℕ) (r : GaloisField 2 2) (u : Fin (2 * m) → GaloisField 2 2),
      geomUnitarySectFun m (r • u) = r • geomUnitarySectFun m u
  | 0, _, _ => Subtype.ext (funext fun i ↦ by simp [geomUnitarySectFun])
  | m + 1, r, u => Subtype.ext (funext fun k ↦ by
      simp only [geomUnitarySectFun, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hsub : (fun i : Fin (2 * m) ↦ r * u ⟨i.1, by omega⟩) =
          r • (fun i ↦ u ⟨i.1, by omega⟩) := rfl
      rw [hsub, geomUnitarySectFun_smul m]
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring)

/-- Recursive DFT-3 linear section `(Fin (2 * m) → F_4) →ₗ geomUnitaryHyperplane (2 * m + 2)`. -/
@[expose] noncomputable def geomUnitarySect (m : ℕ) :
    (Fin (2 * m) → GaloisField 2 2) →ₗ[GaloisField 2 2] geomUnitaryHyperplane (2 * m + 2) where
  toFun := geomUnitarySectFun m
  map_add' := geomUnitarySectFun_add m
  map_smul' r u := by dsimp only [RingHom.id_apply]; exact geomUnitarySectFun_smul m r u

@[simp] theorem coe_geomUnitarySect (m : ℕ) (u : Fin (2 * m) → GaloisField 2 2) :
    geomUnitarySect m u = geomUnitarySectFun m u := rfl

private lemma geomUnitaryProj_ones (m : ℕ) : geomUnitaryProj m (onesSubF4 m) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hred : unitaryReduce m (onesSubF4 (m + 1)) = onesSubF4 m := by
      ext i; dsimp only [unitaryReduce, LinearMap.coe_mk, AddHom.coe_mk, onesSubF4]
      split_ifs
      · rfl
      · linear_combination f4g_two_zero
    ext j; dsimp only [geomUnitaryProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    by_cases hj : j.1 < 2 * m
    · simp only [hj, ↓reduceDIte, hred, ih, Pi.zero_apply]
    · simp only [hj, ↓reduceDIte, onesSubF4]
      split_ifs <;> linear_combination omegaF4_rel

lemma geomUnitaryProj_ker_le (m : ℕ) :
    Submodule.span F4G {onesSubF4 m} ≤ LinearMap.ker (geomUnitaryProj m) := by
  rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
  exact geomUnitaryProj_ones m

lemma geomUnitaryProj_sect (m : ℕ) (u : Fin (2 * m) → F4G) :
    geomUnitaryProj m (geomUnitarySect m u) = u := by
  induction m with
  | zero => ext j; exact Fin.elim0 j
  | succ m ih =>
    let z := geomUnitarySectFun m (fun i ↦ u ⟨i.1, by omega⟩)
    let s := z.1 ⟨2 * m + 1, by omega⟩
    let c₁ := u ⟨2 * m, by omega⟩
    let c₂ := u ⟨2 * m + 1, by omega⟩
    have hred : unitaryReduce m (geomUnitarySect (m + 1) u) = z := by
      ext i
      simp only [coe_geomUnitarySect, unitaryReduce, geomUnitarySectFun, LinearMap.coe_mk,
        AddHom.coe_mk]
      by_cases hi : i.1 < 2 * m + 1
      · simp only [hi, ↓reduceDIte]; rfl
      · have hi2 := i.2
        have hi_eq : i = ⟨2 * m + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hi_eq]
        simp only [lt_self_iff_false, ↓reduceDIte, show ¬ (2 * m + 2 < 2 * m + 1) by omega,
          show ¬ (2 * m + 3 < 2 * m + 1) by omega, show ¬ (2 * m + 2 = 2 * m + 1) by omega,
          show ¬ (2 * m + 3 = 2 * m + 1) by omega, show ¬ (2 * m + 3 = 2 * m + 2) by omega,
          ↓reduceIte]
        linear_combination s * f4g_two_zero + (c₁ + c₂) * omegaF4_rel
    ext j; dsimp only [geomUnitaryProj, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hj : j.1 < 2 * m
    · simp only [hj, ↓reduceDIte, hred]
      exact congrFun (ih (fun i ↦ u ⟨i.1, by omega⟩)) ⟨j.1, hj⟩
    · simp only [hj, ↓reduceDIte]
      have ha : (geomUnitarySect (m + 1) u).1 ⟨2 * m + 1, by omega⟩ = s + c₁ + c₂ := by
        simp only [coe_geomUnitarySect, geomUnitarySectFun, lt_self_iff_false, ↓reduceDIte,
          ↓reduceIte]
        rfl
      have hb : (geomUnitarySect (m + 1) u).1 ⟨2 * m + 2, by omega⟩ =
          s + omegaF4 * c₁ + omegaF4 ^ 2 * c₂ := by
        simp only [coe_geomUnitarySect, geomUnitarySectFun,
          show ¬ (2 * m + 2 < 2 * m + 1) by omega, show ¬ (2 * m + 2 = 2 * m + 1) by omega,
          ↓reduceDIte, ↓reduceIte]
        rfl
      have hc : (geomUnitarySect (m + 1) u).1 ⟨2 * m + 3, by omega⟩ =
          s + omegaF4 ^ 2 * c₁ + omegaF4 * c₂ := by
        simp only [coe_geomUnitarySect, geomUnitarySectFun,
          show ¬ (2 * m + 3 < 2 * m + 1) by omega, show ¬ (2 * m + 3 = 2 * m + 1) by omega,
          show ¬ (2 * m + 3 = 2 * m + 2) by omega, ↓reduceDIte, ↓reduceIte]
        rfl
      rw [ha, hb, hc]
      by_cases hj0 : j.1 = 2 * m
      · rw [ite_eq_left hj0, show u j = c₁ from congrArg u (Fin.ext hj0)]
        linear_combination (s + c₂) * omegaF4_rel + c₁ * omegaF4 ^ 3 * f4g_two_zero +
          c₂ * omegaF4 * omegaF4_cube
      · have hj2 := j.2
        have hj1 : j = ⟨2 * m + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [ite_eq_right hj0, show u j = c₂ from congrArg u hj1]
        linear_combination (s + c₁) * omegaF4_rel + c₁ * omegaF4 * omegaF4_cube +
          c₂ * omegaF4 ^ 3 * f4g_two_zero

lemma geomUnitarySect_proj_sub_mem (m : ℕ) (x : geomUnitaryHyperplane (2 * m + 2)) :
    geomUnitarySect m (geomUnitaryProj m x) - x ∈ Submodule.span F4G {onesSubF4 m} := by
  rw [Submodule.mem_span_singleton]
  induction m with
  | zero =>
    have hx := (mem_geomUnitaryHyperplane_iff x.1).mp x.2
    rw [Fin.sum_univ_two] at hx
    refine ⟨x.1 0, Subtype.ext (funext fun i ↦ ?_)⟩
    simp only [coe_geomUnitarySect, geomUnitarySectFun,
      zero_sub, Submodule.coe_neg, Submodule.coe_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      onesSubF4, mul_one]
    fin_cases i
    · exact (f4g_neg_eq (x.1 0)).symm
    · have h1 : (⟨1, by decide⟩ : Fin (2 * 0 + 2)) = 1 := rfl
      dsimp only; rw [h1]; linear_combination hx
  | succ m ih =>
    obtain ⟨r, hr⟩ := ih (unitaryReduce m x)
    refine ⟨r, Subtype.ext (funext fun k ↦ ?_)⟩
    have hinit : (fun i : Fin (2 * m) ↦ (geomUnitaryProj (m + 1) x) ⟨i.1, by omega⟩) =
        geomUnitaryProj m (unitaryReduce m x) := by
      ext i; dsimp only [geomUnitaryProj, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [i.2, ↓reduceDIte]
    let z := geomUnitarySectFun m (geomUnitaryProj m (unitaryReduce m x))
    have hz_val : ∀ i : Fin (2 * m + 2), z.1 i = (unitaryReduce m x).1 i + r := fun i ↦ by
      have h := congrFun (congrArg Subtype.val hr) i
      simp only [coe_geomUnitarySect, Submodule.coe_smul,
        Submodule.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, onesSubF4, mul_one] at h
      linear_combination -h
    simp only [Submodule.coe_smul, Submodule.coe_sub, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, onesSubF4, mul_one, coe_geomUnitarySect, geomUnitarySectFun]
    rw [hinit]
    by_cases hk : k.1 < 2 * m + 1
    · simp only [hk, ↓reduceDIte]
      have hk_red := hz_val ⟨k.1, by omega⟩
      dsimp only [unitaryReduce, LinearMap.coe_mk, AddHom.coe_mk] at hk_red
      simp only [hk, ↓reduceDIte] at hk_red
      have hkx : x.1 ⟨k.1, by omega⟩ = x.1 k := rfl
      rw [hk_red, hkx]; ring
    · simp only [hk, ↓reduceDIte]
      have hs_red := hz_val ⟨2 * m + 1, by omega⟩
      dsimp only [unitaryReduce, LinearMap.coe_mk, AddHom.coe_mk] at hs_red
      simp only [lt_self_iff_false, ↓reduceDIte] at hs_red
      have hc₁ : geomUnitaryProj (m + 1) x ⟨2 * m, by omega⟩ =
          x.1 ⟨2 * m + 1, by omega⟩ + omegaF4 ^ 2 * x.1 ⟨2 * m + 2, by omega⟩ +
            omegaF4 * x.1 ⟨2 * m + 3, by omega⟩ := by
        dsimp only [geomUnitaryProj, LinearMap.coe_mk, AddHom.coe_mk]
        simp
      have hc₂ : geomUnitaryProj (m + 1) x ⟨2 * m + 1, by omega⟩ =
          x.1 ⟨2 * m + 1, by omega⟩ + omegaF4 * x.1 ⟨2 * m + 2, by omega⟩ +
            omegaF4 ^ 2 * x.1 ⟨2 * m + 3, by omega⟩ := by
        dsimp only [geomUnitaryProj, LinearMap.coe_mk, AddHom.coe_mk]
        simp [show ¬ (2 * m + 1 < 2 * m) by omega]
      rw [hs_red, hc₁, hc₂]
      set a := x.1 ⟨2 * m + 1, by omega⟩
      set b := x.1 ⟨2 * m + 2, by omega⟩
      set c := x.1 ⟨2 * m + 3, by omega⟩
      by_cases hk1 : k.1 = 2 * m + 1
      · have hk_eq : k = ⟨2 * m + 1, by omega⟩ := Fin.ext hk1
        rw [ite_eq_left hk1, show x.1 k = a from congrArg x.1 hk_eq]
        linear_combination -a * f4g_two_zero - (b + c) * omegaF4_rel
      · rw [ite_eq_right hk1]
        by_cases hk2 : k.1 = 2 * m + 2
        · have hk_eq : k = ⟨2 * m + 2, by omega⟩ := Fin.ext hk2
          rw [ite_eq_left hk2, show x.1 k = b from congrArg x.1 hk_eq]
          linear_combination -(a + c) * omegaF4_rel - c * omegaF4 * omegaF4_cube -
            b * omegaF4 ^ 3 * f4g_two_zero
        · have hk_lt := k.2
          have hk_eq : k = ⟨2 * m + 3, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [ite_eq_right hk2, show x.1 k = c from congrArg x.1 hk_eq]
          linear_combination -(a + b) * omegaF4_rel - b * omegaF4 * omegaF4_cube -
            c * omegaF4 ^ 3 * f4g_two_zero

/-- Explicit DFT-3 linear equivalence `GeomUnitaryQuotSpace m ≃ₗ[F_4] (Fin (2 * m) → F_4)`. -/
noncomputable def geomUnitaryQuotEquiv (m : ℕ) :
    GeomUnitaryQuotSpace m ≃ₗ[GaloisField 2 2] (Fin (2 * m) → GaloisField 2 2) :=
  quotLinearEquivOfProj _ (geomUnitaryProj m) (geomUnitarySect m)
    (geomUnitaryProj_ker_le m) (geomUnitaryProj_sect m) (geomUnitarySect_proj_sub_mem m)

theorem geomUnitaryProj_hermitian (m : ℕ) (x y : geomUnitaryHyperplane (2 * m + 2)) :
    LinearMap.stdHermitianFormF4 (2 * m) (geomUnitaryProj m x) (geomUnitaryProj m y) =
      LinearMap.stdHermitianFormF4 (2 * m + 2) x.1 y.1 := by
  induction m with
  | zero =>
    rw [LinearMap.stdHermitianFormF4_apply, LinearMap.stdHermitianFormF4_apply,
      Fin.sum_univ_zero, Fin.sum_univ_two]
    have hx := (mem_geomUnitaryHyperplane_iff x.1).mp x.2
    have hy := (mem_geomUnitaryHyperplane_iff y.1).mp y.2
    rw [Fin.sum_univ_two] at hx hy
    have hx1 : x.1 1 = x.1 0 := by linear_combination hx - x.1 0 * f4g_two_zero
    have hy1 : y.1 1 = y.1 0 := by linear_combination hy - y.1 0 * f4g_two_zero
    rw [hx1, hy1]
    exact (f4g_add_self _).symm
  | succ m ih =>
    have hsplit_lhs : LinearMap.stdHermitianFormF4 (2 * (m + 1))
        (geomUnitaryProj (m + 1) x) (geomUnitaryProj (m + 1) y) =
        LinearMap.stdHermitianFormF4 (2 * m) (geomUnitaryProj m (unitaryReduce m x))
          (geomUnitaryProj m (unitaryReduce m y)) +
        σF4G (geomUnitaryProj (m + 1) x ⟨2 * m, by omega⟩) *
          (geomUnitaryProj (m + 1) y ⟨2 * m, by omega⟩) +
        σF4G (geomUnitaryProj (m + 1) x ⟨2 * m + 1, by omega⟩) *
          (geomUnitaryProj (m + 1) y ⟨2 * m + 1, by omega⟩) := by
      rw [LinearMap.stdHermitianFormF4_apply, LinearMap.stdHermitianFormF4_apply]
      change (∑ i : Fin (2 * m + 2),
          (iterateFrobeniusEquiv (GaloisField 2 2) 2 1) (geomUnitaryProj (m + 1) x i) *
            geomUnitaryProj (m + 1) y i) = _
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hinit : (∑ i : Fin (2 * m),
          (iterateFrobeniusEquiv (GaloisField 2 2) 2 1)
            (geomUnitaryProj (m + 1) x i.castSucc.castSucc) *
            geomUnitaryProj (m + 1) y i.castSucc.castSucc) =
          ∑ i : Fin (2 * m),
            (iterateFrobeniusEquiv (GaloisField 2 2) 2 1)
              (geomUnitaryProj m (unitaryReduce m x) i) *
              geomUnitaryProj m (unitaryReduce m y) i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [geomUnitaryProj, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_castSucc]
        simp only [i.2, ↓reduceDIte]
      rw [hinit]; rfl
    rw [hsplit_lhs, ih (unitaryReduce m x) (unitaryReduce m y)]
    rw [LinearMap.stdHermitianFormF4_apply, LinearMap.stdHermitianFormF4_apply,
      Fin.sum_univ_castSucc, sum_fin_two_mul_succ_add_two m]
    have hpref : (∑ i : Fin (2 * m + 1),
        (iterateFrobeniusEquiv (GaloisField 2 2) 2 1) ((unitaryReduce m x).1 i.castSucc) *
          (unitaryReduce m y).1 i.castSucc) =
        ∑ j : Fin (2 * m + 1),
          (iterateFrobeniusEquiv (GaloisField 2 2) 2 1) (x.1 ⟨j.1, by omega⟩) *
            y.1 ⟨j.1, by omega⟩ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [unitaryReduce, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_castSucc]
      simp only [i.2, ↓reduceDIte]
    rw [hpref]
    have hr_x : (unitaryReduce m x).1 (Fin.last (2 * m + 1)) =
        x.1 ⟨2 * m + 1, by omega⟩ + x.1 ⟨2 * m + 2, by omega⟩ + x.1 ⟨2 * m + 3, by omega⟩ := by
      dsimp only [unitaryReduce, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_last]
      simp only [lt_self_iff_false, ↓reduceDIte]
    have hr_y : (unitaryReduce m y).1 (Fin.last (2 * m + 1)) =
        y.1 ⟨2 * m + 1, by omega⟩ + y.1 ⟨2 * m + 2, by omega⟩ + y.1 ⟨2 * m + 3, by omega⟩ := by
      dsimp only [unitaryReduce, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_last]
      simp only [lt_self_iff_false, ↓reduceDIte]
    have hc1_x : geomUnitaryProj (m + 1) x ⟨2 * m, by omega⟩ =
        x.1 ⟨2 * m + 1, by omega⟩ + omegaF4 ^ 2 * x.1 ⟨2 * m + 2, by omega⟩ +
          omegaF4 * x.1 ⟨2 * m + 3, by omega⟩ := by
      dsimp only [geomUnitaryProj, LinearMap.coe_mk, AddHom.coe_mk]
      simp
    have hc1_y : geomUnitaryProj (m + 1) y ⟨2 * m, by omega⟩ =
        y.1 ⟨2 * m + 1, by omega⟩ + omegaF4 ^ 2 * y.1 ⟨2 * m + 2, by omega⟩ +
          omegaF4 * y.1 ⟨2 * m + 3, by omega⟩ := by
      dsimp only [geomUnitaryProj, LinearMap.coe_mk, AddHom.coe_mk]
      simp
    have hc2_x : geomUnitaryProj (m + 1) x ⟨2 * m + 1, by omega⟩ =
        x.1 ⟨2 * m + 1, by omega⟩ + omegaF4 * x.1 ⟨2 * m + 2, by omega⟩ +
          omegaF4 ^ 2 * x.1 ⟨2 * m + 3, by omega⟩ := by
      dsimp only [geomUnitaryProj, LinearMap.coe_mk, AddHom.coe_mk]
      simp [show ¬ (2 * m + 1 < 2 * m) by omega]
    have hc2_y : geomUnitaryProj (m + 1) y ⟨2 * m + 1, by omega⟩ =
        y.1 ⟨2 * m + 1, by omega⟩ + omegaF4 * y.1 ⟨2 * m + 2, by omega⟩ +
          omegaF4 ^ 2 * y.1 ⟨2 * m + 3, by omega⟩ := by
      dsimp only [geomUnitaryProj, LinearMap.coe_mk, AddHom.coe_mk]
      simp [show ¬ (2 * m + 1 < 2 * m) by omega]
    rw [hr_x, hr_y, hc1_x, hc1_y, hc2_x, hc2_y]
    change (∑ j : Fin (2 * m + 1), σF4G (x.1 ⟨j.1, by omega⟩) * y.1 ⟨j.1, by omega⟩) +
        σF4G (x.1 ⟨2 * m + 1, by omega⟩ + x.1 ⟨2 * m + 2, by omega⟩ + x.1 ⟨2 * m + 3, by omega⟩) *
          (y.1 ⟨2 * m + 1, by omega⟩ + y.1 ⟨2 * m + 2, by omega⟩ + y.1 ⟨2 * m + 3, by omega⟩) +
        σF4G (x.1 ⟨2 * m + 1, by omega⟩ + omegaF4 ^ 2 * x.1 ⟨2 * m + 2, by omega⟩ +
          omegaF4 * x.1 ⟨2 * m + 3, by omega⟩) *
          (y.1 ⟨2 * m + 1, by omega⟩ + omegaF4 ^ 2 * y.1 ⟨2 * m + 2, by omega⟩ +
            omegaF4 * y.1 ⟨2 * m + 3, by omega⟩) +
        σF4G (x.1 ⟨2 * m + 1, by omega⟩ + omegaF4 * x.1 ⟨2 * m + 2, by omega⟩ +
          omegaF4 ^ 2 * x.1 ⟨2 * m + 3, by omega⟩) *
          (y.1 ⟨2 * m + 1, by omega⟩ + omegaF4 * y.1 ⟨2 * m + 2, by omega⟩ +
            omegaF4 ^ 2 * y.1 ⟨2 * m + 3, by omega⟩) =
      (∑ j : Fin (2 * m + 1), σF4G (x.1 ⟨j.1, by omega⟩) * y.1 ⟨j.1, by omega⟩) +
        σF4G (x.1 ⟨2 * m + 1, by omega⟩) * y.1 ⟨2 * m + 1, by omega⟩ +
        σF4G (x.1 ⟨2 * m + 2, by omega⟩) * y.1 ⟨2 * m + 2, by omega⟩ +
        σF4G (x.1 ⟨2 * m + 3, by omega⟩) * y.1 ⟨2 * m + 3, by omega⟩
    simp only [map_add, map_mul, map_pow, f4g_frob_sq]
    set ax := x.1 ⟨2 * m + 1, by omega⟩; set bx := x.1 ⟨2 * m + 2, by omega⟩
    set cx := x.1 ⟨2 * m + 3, by omega⟩
    set ay := y.1 ⟨2 * m + 1, by omega⟩; set by_ := y.1 ⟨2 * m + 2, by omega⟩
    set cy := y.1 ⟨2 * m + 3, by omega⟩
    linear_combination
      (ax ^ 2 * (by_ + cy) + bx ^ 2 * (ay + cy) + cx ^ 2 * (ay + by_)) * omegaF4_rel +
      ((bx ^ 2 + cx ^ 2) * ay * omegaF4 + (bx ^ 2 * cy + cx ^ 2 * by_) * (omegaF4 ^ 2 + omegaF4) +
        (bx ^ 2 * by_ + cx ^ 2 * cy) * omegaF4 ^ 3) * omegaF4_cube +
      (ax ^ 2 * ay + (bx ^ 2 * by_ + cx ^ 2 * cy) * omegaF4 ^ 3) * f4g_two_zero

/-- Induced Hermitian sesquilinear form on `GeomUnitaryQuotSpace m` (`main.tex:272`). -/
noncomputable def geomUnitaryQuotForm (m : ℕ) :
    GeomUnitaryQuotSpace m →ₛₗ[(iterateFrobeniusEquiv (GaloisField 2 2) 2 1 :
        GaloisField 2 2 →+* GaloisField 2 2)]
      GeomUnitaryQuotSpace m →ₗ[GaloisField 2 2] GaloisField 2 2 where
  toFun q₁ :=
    ((LinearMap.stdHermitianFormF4 (2 * m)) (geomUnitaryQuotEquiv m q₁)).comp
      (geomUnitaryQuotEquiv m).toLinearMap
  map_add' q₁ q₂ := by ext q; simp [map_add]
  map_smul' c q₁ := by ext q; simp [map_smul]

@[simp] theorem geomUnitaryQuotForm_mk (m : ℕ) (x y : geomUnitaryHyperplane (2 * m + 2)) :
    geomUnitaryQuotForm m (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      LinearMap.stdHermitianFormF4 (2 * m + 2) x.1 y.1 :=
  geomUnitaryProj_hermitian m x y

/-- Pair-sum vector `w_i + w_j` in `geomUnitaryHyperplane N` for `i ≠ j`. -/
noncomputable def pairUnitaryVec {N : ℕ} (i j : Fin N) (hij : i ≠ j) : geomUnitaryHyperplane N :=
  ⟨Pi.single i 1 + Pi.single j 1, by
    rw [mem_geomUnitaryHyperplane_iff, Pi.add_def, Finset.sum_add_distrib,
      sum_pi_single_apply, sum_pi_single_apply]
    have _ := hij; exact f4g_add_self 1⟩

/-- Permutation action of `τ ∈ Equiv.Perm (Fin (2 * m + 2))` on `GeomUnitaryQuotSpace m`. -/
noncomputable def geomUnitaryQuotAction (m : ℕ) (τ : Equiv.Perm (Fin (2 * m + 2))) :
    GeomUnitaryQuotSpace m ≃ₗ[GaloisField 2 2] GeomUnitaryQuotSpace m :=
  let L := Submodule.span F4G {onesSubF4 m}
  let f : geomUnitaryHyperplane (2 * m + 2) →ₗ[F4G] geomUnitaryHyperplane (2 * m + 2) :=
    { toFun := fun x ↦ ⟨permCoordEquiv F4G (2 * m + 2) τ x.1, by
        rw [mem_geomUnitaryHyperplane_iff, sum_permCoordEquiv]
        exact (mem_geomUnitaryHyperplane_iff x.1).mp x.2⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  let fInv : geomUnitaryHyperplane (2 * m + 2) →ₗ[F4G] geomUnitaryHyperplane (2 * m + 2) :=
    { toFun := fun x ↦ ⟨permCoordEquiv F4G (2 * m + 2) τ⁻¹ x.1, by
        rw [mem_geomUnitaryHyperplane_iff, sum_permCoordEquiv]
        exact (mem_geomUnitaryHyperplane_iff x.1).mp x.2⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  have hfL : Submodule.map f L ≤ L := by
    rw [Submodule.map_span_le]; rintro _ rfl
    have hfix : f (onesSubF4 m) = onesSubF4 m := Subtype.ext rfl
    rw [hfix]; exact Submodule.subset_span (Set.mem_singleton _)
  have hfInvL : Submodule.map fInv L ≤ L := by
    rw [Submodule.map_span_le]; rintro _ rfl
    have hfix : fInv (onesSubF4 m) = onesSubF4 m := Subtype.ext rfl
    rw [hfix]; exact Submodule.subset_span (Set.mem_singleton _)
  { toLinearMap := Submodule.mapQ L L f (Submodule.map_le_iff_le_comap.mp hfL)
    invFun := Submodule.mapQ L L fInv (Submodule.map_le_iff_le_comap.mp hfInvL)
    left_inv := fun q ↦ Submodule.Quotient.induction_on L q fun x ↦
      congrArg Submodule.Quotient.mk (Subtype.ext (funext fun i ↦ by
        dsimp only [f, fInv, LinearMap.coe_mk, AddHom.coe_mk, permCoordEquiv_apply]; simp))
    right_inv := fun q ↦ Submodule.Quotient.induction_on L q fun x ↦
      congrArg Submodule.Quotient.mk (Subtype.ext (funext fun i ↦ by
        dsimp only [f, fInv, LinearMap.coe_mk, AddHom.coe_mk, permCoordEquiv_apply]; simp)) }

/-- Homomorphism `Equiv.Perm (Fin (2 * m + 2)) →* (geomUnitaryQuotForm m).sesqIsometryGroup`
(`main.tex:272`). -/
noncomputable def geomUnitaryQuotHom (m : ℕ) :
    Equiv.Perm (Fin (2 * m + 2)) →* (geomUnitaryQuotForm m).sesqIsometryGroup where
  toFun τ := ⟨geomUnitaryQuotAction m τ, by
    rw [LinearMap.mem_sesqIsometryGroup_iff, LinearMap.isSesqIsometry_iff]
    intro q₁ q₂
    refine Submodule.Quotient.induction_on _ q₁ fun x ↦
      Submodule.Quotient.induction_on _ q₂ fun y ↦ ?_
    let fx : geomUnitaryHyperplane (2 * m + 2) :=
      ⟨permCoordEquiv F4G (2 * m + 2) τ x.1, by
        rw [mem_geomUnitaryHyperplane_iff, sum_permCoordEquiv]
        exact (mem_geomUnitaryHyperplane_iff x.1).mp x.2⟩
    let fy : geomUnitaryHyperplane (2 * m + 2) :=
      ⟨permCoordEquiv F4G (2 * m + 2) τ y.1, by
        rw [mem_geomUnitaryHyperplane_iff, sum_permCoordEquiv]
        exact (mem_geomUnitaryHyperplane_iff y.1).mp y.2⟩
    change geomUnitaryQuotForm m (Submodule.Quotient.mk fx) (Submodule.Quotient.mk fy) =
      geomUnitaryQuotForm m (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)
    rw [geomUnitaryQuotForm_mk, geomUnitaryQuotForm_mk, LinearMap.stdHermitianFormF4_apply,
      LinearMap.stdHermitianFormF4_apply]
    dsimp only [fx, fy]
    exact Equiv.sum_comp τ⁻¹
      (fun i ↦ (iterateFrobeniusEquiv (GaloisField 2 2) 2 1) (x.1 i) * y.1 i)⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun q ↦
    Submodule.Quotient.induction_on _ q fun x ↦
      congrArg Submodule.Quotient.mk (Subtype.ext (funext fun i ↦ by
        dsimp only [geomUnitaryQuotAction, LinearEquiv.coe_mk, Submodule.mapQ_apply,
          LinearMap.coe_mk, AddHom.coe_mk, permCoordEquiv_apply]; simp)))
  map_mul' τ₁ τ₂ := Subtype.ext (LinearEquiv.ext fun q ↦
    Submodule.Quotient.induction_on _ q fun x ↦
      congrArg Submodule.Quotient.mk (Subtype.ext (funext fun i ↦ by
        dsimp only [geomUnitaryQuotAction, LinearEquiv.coe_mk, Submodule.mapQ_apply,
          LinearMap.coe_mk, AddHom.coe_mk, permCoordEquiv_apply]; simp)))

lemma pairUnitaryVec_singular {m : ℕ} {i j : Fin (2 * m + 2)} (hij : i ≠ j) :
    geomUnitaryQuotForm m (Submodule.Quotient.mk (pairUnitaryVec i j hij))
      (Submodule.Quotient.mk (pairUnitaryVec i j hij)) = 0 := by
  rw [geomUnitaryQuotForm_mk, LinearMap.stdHermitianFormF4_apply]
  dsimp only [pairUnitaryVec, Pi.add_apply]
  have hterm : ∀ k : Fin (2 * m + 2),
      (iterateFrobeniusEquiv (GaloisField 2 2) 2 1)
        ((Pi.single i 1 : Fin (2 * m + 2) → F4G) k +
          (Pi.single j 1 : Fin (2 * m + 2) → F4G) k) *
        ((Pi.single i 1 : Fin (2 * m + 2) → F4G) k +
          (Pi.single j 1 : Fin (2 * m + 2) → F4G) k) =
      if k = i then 1 else if k = j then 1 else 0 := fun k ↦ by
    by_cases hki : k = i
    · subst k; simp only [Pi.single_apply, ↓reduceIte, ite_eq_right hij, add_zero, map_one, mul_one]
    · by_cases hkj : k = j
      · subst k
        simp only [Pi.single_apply, ite_eq_right hij.symm, ↓reduceIte, zero_add, map_one, mul_one]
      · simp [hki, hkj]
  simp_rw [hterm]
  have hsplit : ∀ k : Fin (2 * m + 2),
      (if k = i then (1 : F4G) else if k = j then 1 else 0) =
      (if k = i then 1 else 0) + (if k = j then 1 else 0) := fun k ↦ by
    by_cases hki : k = i
    · subst k; simp [hij]
    · simp [hki]
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp [f4g_add_self]

/-- **Swap-to-transvection identity (`main.tex:272`)**: on `GeomUnitaryQuotSpace m`, every
coordinate transposition `(i j)` acts as the singular unitary transvection along `[w_i + w_j]`. -/
theorem geomUnitaryQuotHom_swap (m : ℕ) {i j : Fin (2 * m + 2)} (hij : i ≠ j) :
    (geomUnitaryQuotHom m (Equiv.swap i j)).1 =
      LinearMap.unitaryTransvection (geomUnitaryQuotForm m)
        (Submodule.Quotient.mk (pairUnitaryVec i j hij)) (1 : GaloisField 2 2)
        (pairUnitaryVec_singular hij) := by
  refine LinearEquiv.ext fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦ ?_
  rw [LinearMap.unitaryTransvection_apply, one_mul]
  simp only [geomUnitaryQuotHom, MonoidHom.coe_mk, OneHom.coe_mk, geomUnitaryQuotAction,
    LinearEquiv.coe_mk, Submodule.mapQ_apply]
  rw [geomUnitaryQuotForm_mk, LinearMap.stdHermitianFormF4_apply]
  have hpair : (∑ k : Fin (2 * m + 2),
      (iterateFrobeniusEquiv (GaloisField 2 2) 2 1) ((pairUnitaryVec i j hij).1 k) * x.1 k) =
      x.1 i + x.1 j := by
    dsimp only [pairUnitaryVec, Pi.add_apply]
    simp_rw [map_add, add_mul, Finset.sum_add_distrib]
    congr 1 <;> [rw [Finset.sum_eq_single i]; rw [Finset.sum_eq_single j]] <;>
      simp (config := { contextual := true })
  rw [hpair, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun k ↦ ?_))
  simp only [LinearMap.coe_mk, AddHom.coe_mk, permCoordEquiv_apply, Equiv.swap_inv,
    Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    pairUnitaryVec]
  by_cases hki : k = i
  · subst k; simp only [Equiv.swap_apply_left, Pi.single_apply, ↓reduceIte, ite_eq_right hij]
    rw [add_zero, mul_one]; linear_combination -x.1 i * f4g_two_zero
  · by_cases hkj : k = j
    · subst k
      simp only [Equiv.swap_apply_right, Pi.single_apply, ite_eq_right hij.symm, ↓reduceIte]
      rw [zero_add, mul_one]; linear_combination -x.1 j * f4g_two_zero
    · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]

/-- **Subsection 5.2 unitary representation (`main.tex:271–272`)**:
homomorphism into `(LinearMap.stdHermitianFormF4 (2 * m)).sesqIsometryGroup`
obtained by transporting `geomUnitaryQuotHom m` across `geomUnitaryQuotEquiv m`. -/
noncomputable def geomUnitaryEmbed (m : ℕ) :
    Equiv.Perm (Fin (2 * m + 2)) →*
      (LinearMap.stdHermitianFormF4 (2 * m)).sesqIsometryGroup where
  toFun τ :=
    let E := geomUnitaryQuotEquiv m
    ⟨(E.symm.trans (geomUnitaryQuotHom m τ).1).trans E, by
      rw [LinearMap.mem_sesqIsometryGroup_iff, LinearMap.isSesqIsometry_iff]
      intro u v
      simp only [LinearEquiv.trans_apply]
      have hmem := (LinearMap.isSesqIsometry_iff.mp
        (LinearMap.mem_sesqIsometryGroup_iff.mp (geomUnitaryQuotHom m τ).2)) (E.symm u) (E.symm v)
      simpa [E, geomUnitaryQuotForm, E.apply_symm_apply] using hmem⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun x ↦ by simp [map_one])
  map_mul' τ₁ τ₂ := Subtype.ext (LinearEquiv.ext fun x ↦ by simp [map_mul])

/-- Every swap in `Equiv.Perm (Fin (2 * m + 2))` (`1 ≤ m`) maps into
`unitaryTransvectionSet (2 * m)` under `geomUnitaryEmbed m` (`main.tex:272`). -/
theorem geomUnitaryEmbed_isSwap_mem {m : ℕ} (hm : 1 ≤ m) {τ : Equiv.Perm (Fin (2 * m + 2))}
    (hτ : τ.IsSwap) :
    geomUnitaryEmbed m τ ∈ unitaryTransvectionSet (2 * m) := by
  rcases hτ with ⟨i, j, hij, rfl⟩
  let E := geomUnitaryQuotEquiv m
  let q₀ : GeomUnitaryQuotSpace m := Submodule.Quotient.mk (pairUnitaryVec i j hij)
  have hsing : LinearMap.stdHermitianFormF4 (2 * m) (E q₀) (E q₀) = 0 :=
    pairUnitaryVec_singular hij
  have hne0 : E q₀ ≠ 0 := fun h0 ↦ by
    have hq0 : q₀ = 0 := E.injective (h0.trans (map_zero E).symm)
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at hq0
    obtain ⟨c, hc⟩ := hq0
    obtain ⟨k, hki, hkj⟩ := exists_ne_pair_fin (by omega) i j
    have hci := congrFun (congrArg Subtype.val hc) i
    have hck := congrFun (congrArg Subtype.val hc) k
    simp [pairUnitaryVec, onesSubF4, hij] at hci
    simp [pairUnitaryVec, onesSubF4, hki, hkj, hci] at hck
  rw [mem_unitaryTransvectionSet_iff]
  refine ⟨E q₀, hsing, hne0, LinearEquiv.ext fun u ↦ ?_⟩
  dsimp only [geomUnitaryEmbed, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.trans_apply]
  change E (((geomUnitaryQuotHom m (Equiv.swap i j)).1) (E.symm u)) =
    LinearMap.unitaryTransvection (LinearMap.stdHermitianFormF4 (2 * m)) (E q₀)
      (1 : GaloisField 2 2) hsing u
  rw [geomUnitaryQuotHom_swap m hij, LinearMap.unitaryTransvection_apply,
    LinearMap.unitaryTransvection_apply, one_mul, one_mul, map_add, map_smul,
    E.apply_symm_apply]
  congr 2
  simp [geomUnitaryQuotForm, E, q₀]

/-- **Faithfulness of the Section 5.2 unitary representation (`main.tex:268, 272`)**:
for every `2 ≤ m` (`2 * m + 2 ≥ 6`), `geomUnitaryEmbed m` is injective. -/
theorem geomUnitaryEmbed_injective {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective (geomUnitaryEmbed m) := by
  refine injective_of_perm_five_le_swap_ne (by omega) _ fun heq ↦ ?_
  let i₀ : Fin (2 * m + 2) := ⟨0, by omega⟩
  let i₁ : Fin (2 * m + 2) := ⟨1, by omega⟩
  let i₂ : Fin (2 * m + 2) := ⟨2, by omega⟩
  let i₃ : Fin (2 * m + 2) := ⟨3, by omega⟩
  have h03 : i₀ ≠ i₃ := Fin.ne_of_val_ne (by dsimp only [i₀, i₃]; omega)
  let q_test : GeomUnitaryQuotSpace m := Submodule.Quotient.mk (pairUnitaryVec i₀ i₃ h03)
  have hquot : (geomUnitaryQuotHom m (Equiv.swap i₀ i₁)).1 q_test =
      (geomUnitaryQuotHom m (Equiv.swap i₀ i₂)).1 q_test := by
    apply (geomUnitaryQuotEquiv m).injective
    have h := DFunLike.congr_fun (congrArg Subtype.val heq) (geomUnitaryQuotEquiv m q_test)
    dsimp only [geomUnitaryEmbed, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.trans_apply] at h
    rwa [LinearEquiv.symm_apply_apply] at h
  simp only [q_test, geomUnitaryQuotHom, MonoidHom.coe_mk, OneHom.coe_mk, geomUnitaryQuotAction,
    LinearEquiv.coe_mk, Submodule.mapQ_apply] at hquot
  rw [Submodule.Quotient.eq, Submodule.mem_span_singleton] at hquot
  obtain ⟨c, hc⟩ := hquot
  have hc0 := congrFun (congrArg Subtype.val hc) i₀
  have hc1 := congrFun (congrArg Subtype.val hc) i₁
  have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by dsimp only [i₀, i₁]; omega)
  have h02 : i₀ ≠ i₂ := Fin.ne_of_val_ne (by dsimp only [i₀, i₂]; omega)
  have h12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by dsimp only [i₁, i₂]; omega)
  have h13 : i₁ ≠ i₃ := Fin.ne_of_val_ne (by dsimp only [i₁, i₃]; omega)
  have h23 : i₂ ≠ i₃ := Fin.ne_of_val_ne (by dsimp only [i₂, i₃]; omega)
  simp only [LinearMap.coe_mk, AddHom.coe_mk, permCoordEquiv_apply, Equiv.swap_inv,
    Submodule.coe_smul, Submodule.coe_sub, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
    smul_eq_mul, onesSubF4, mul_one, pairUnitaryVec] at hc0 hc1
  rw [Equiv.swap_apply_left, Equiv.swap_apply_left] at hc0
  rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01.symm h12] at hc1
  simp only [Pi.single_apply, h01.symm, h13, h02.symm, h23, h03, ↓reduceIte,
    add_zero, sub_zero] at hc0 hc1
  rw [hc0] at hc1
  simp at hc1

/-- Lifting of `geomUnitaryEmbed m` (`1 ≤ m`) into the special unitary group
`SU_{2m}(2) = (LinearMap.stdHermitianFormF4 (2 * m)).specialSesqIsometryGroup`. -/
noncomputable def geomSpecialUnitaryEmbed (m : ℕ) (hm : 1 ≤ m) :
    Equiv.Perm (Fin (2 * m + 2)) →*
      (LinearMap.stdHermitianFormF4 (2 * m)).specialSesqIsometryGroup where
  toFun τ := ⟨(geomUnitaryEmbed m τ).1, by
    induction τ using Equiv.Perm.swap_induction_on with
    | one => rw [map_one]; exact one_mem _
    | swap_mul σ a b hab ih =>
      rw [map_mul]
      obtain ⟨v, hv, _, hxeq⟩ := (mem_unitaryTransvectionSet_iff _).mp
        (geomUnitaryEmbed_isSwap_mem hm ⟨a, b, hab, rfl⟩)
      exact mul_mem (hxeq ▸
        LinearMap.unitaryTransvection_stdHermitianFormF4_mem_specialSesqIsometryGroup hv) ih⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun x ↦ by simp [map_one])
  map_mul' τ₁ τ₂ := Subtype.ext (LinearEquiv.ext fun x ↦ by simp [map_mul])

theorem geomSpecialUnitaryEmbed_isSwap_mem {m : ℕ} (hm : 1 ≤ m)
    {τ : Equiv.Perm (Fin (2 * m + 2))} (hτ : τ.IsSwap) :
    geomSpecialUnitaryEmbed m hm τ ∈ specialUnitaryTransvectionSet (2 * m) := by
  obtain ⟨v, hv, hv0, hxeq⟩ := (mem_unitaryTransvectionSet_iff _).mp
    (geomUnitaryEmbed_isSwap_mem hm hτ)
  exact (mem_specialUnitaryTransvectionSet_iff _).mpr ⟨v, hv, hv0, hxeq⟩

theorem geomSpecialUnitaryEmbed_injective {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective (geomSpecialUnitaryEmbed m (by omega)) := fun a b h ↦ by
  have h1 := congrArg Subtype.val h
  exact geomUnitaryEmbed_injective hm (Subtype.ext h1)

end UnitaryF4

end Papers.arxiv_2203_10801
