module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kentaro Mikami, Tadayoshi Mizutani, Hajime
   Sato, "Application of superalgebra homology groups to distinguish Engel-like structures",
   arXiv:2212.14495, https://arxiv.org/abs/2212.14495. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Ring

/-!
# `ℤ`-Graded Lie Superalgebras and Weighted Super Chevalley–Eilenberg Homology

This module builds a functorial framework for finite-dimensional `ℤ`-graded Lie superalgebras
over a field `K` and their weighted super Chevalley–Eilenberg chain complexes
(`engel-like-w3.tex`, Abstract and Sections 2–4).

Main definitions and results:
- Graded parity signs `superSign`, `shiftParity`, `chainSwapSign`, and their Koszul identities.
- `ZGradedLieSuper`, `ZGradedLieSuperHom`, and `ZGradedLieSuperEquiv`.
- Canonical super-monomial basis `SuperWord`, chain space `ChainSpace`, graded-symmetric evaluation
  `wordEval`, and functorial chain maps `mapChain` / `chainEquiv`.
- Boundary operator `boundary` with `boundary_comp_boundary` (`∂² = 0`) and naturality
  `mapChain_comp_boundary`.
- Homology invariants `spaceDim`, `kerDim`, `betti`, their isomorphism invariance
  (`kerDim_eq_of_equiv`, `betti_eq_of_equiv`), rank-nullity relation (`betti_eq_sub_kerDim`),
  and the alternating-sum Euler characteristic formula (`euler_eq_alternating_spaceDim`).

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_14495

section ParitySigns

/-- Koszul sign `(-1)^{|a||b|}` for the `ℤ`-graded Lie superbracket. -/
@[expose] def superSign (a b : ℤ) : ℤ :=
  if a % 2 ≠ 0 ∧ b % 2 ≠ 0 then -1 else 1

/-- Shifted parity `(|a| + 1) mod 2` governing graded symmetry in the super-CE chain complex:
even-grade elements have shifted parity `1` (exterior/antisymmetric), while odd-grade elements
have shifted parity `0` (symmetric). -/
@[expose] def shiftParity (a : ℤ) : ℕ :=
  (a + 1).natAbs % 2

/-- Graded-symmetry swap sign `(-1)^{\bar{a}\bar{b}}` on the shifted chain space. -/
@[expose] def chainSwapSign (a b : ℤ) : ℤ :=
  if shiftParity a = 1 ∧ shiftParity b = 1 then -1 else 1

theorem superSign_symm (a b : ℤ) : superSign a b = superSign b a := by
  unfold superSign
  split_ifs <;> simp_all

theorem superSign_mul_self (a b : ℤ) : superSign a b * superSign a b = 1 := by
  unfold superSign
  split_ifs <;> norm_num

theorem superSign_add_right (a b c : ℤ) :
    superSign a (b + c) = superSign a b * superSign a c := by
  unfold superSign
  split_ifs <;> omega

theorem superSign_add_left (a b c : ℤ) :
    superSign (a + b) c = superSign a c * superSign b c := by
  rw [superSign_symm, superSign_add_right, superSign_symm c a, superSign_symm c b]

theorem shiftParity_lt_two (a : ℤ) : shiftParity a < 2 :=
  Nat.mod_lt _ (by decide)

theorem shiftParity_eq_zero_iff (a : ℤ) : shiftParity a = 0 ↔ a % 2 ≠ 0 := by
  unfold shiftParity
  omega

theorem shiftParity_eq_one_iff (a : ℤ) : shiftParity a = 1 ↔ a % 2 = 0 := by
  unfold shiftParity
  omega

theorem shiftParity_add_natAbs_mod_two (a : ℤ) : shiftParity a + a.natAbs % 2 = 1 := by
  unfold shiftParity
  omega

theorem shiftParity_add_mod_two (a b : ℤ) :
    shiftParity (a + b) = (shiftParity a + shiftParity b + 1) % 2 := by
  unfold shiftParity
  omega

theorem chainSwapSign_symm (a b : ℤ) : chainSwapSign a b = chainSwapSign b a := by
  unfold chainSwapSign
  split_ifs <;> simp_all

theorem chainSwapSign_eq_neg_one_pow (a b : ℤ) :
    chainSwapSign a b = (-1 : ℤ) ^ (shiftParity a * shiftParity b) := by
  unfold chainSwapSign shiftParity
  have ha : (a + 1).natAbs % 2 = 0 ∨ (a + 1).natAbs % 2 = 1 := by omega
  have hb : (b + 1).natAbs % 2 = 0 ∨ (b + 1).natAbs % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]

/-- Fundamental Koszul identity linking `chainSwapSign` and `superSign`. -/
theorem chainSwapSign_mul_neg_superSign (a b : ℤ) :
    chainSwapSign a b * (-superSign a b) =
      ((-1 : ℤ) ^ (a.natAbs % 2)) * ((-1 : ℤ) ^ (b.natAbs % 2)) := by
  unfold chainSwapSign superSign shiftParity
  have ha : a.natAbs % 2 = 0 ∨ a.natAbs % 2 = 1 := by omega
  have hb : b.natAbs % 2 = 0 ∨ b.natAbs % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have h1 : a % 2 = 0 := by omega
    have h2 : b % 2 = 0 := by omega
    have h3 : (a + 1).natAbs % 2 = 1 := by omega
    have h4 : (b + 1).natAbs % 2 = 1 := by omega
    simp [ha, hb, h1, h2, h3, h4]
  · have h1 : a % 2 = 0 := by omega
    have h2 : b % 2 ≠ 0 := by omega
    have h3 : (a + 1).natAbs % 2 = 1 := by omega
    have h4 : (b + 1).natAbs % 2 = 0 := by omega
    simp [ha, hb, h1, h2, h3, h4]
  · have h1 : a % 2 ≠ 0 := by omega
    have h2 : b % 2 = 0 := by omega
    have h3 : (a + 1).natAbs % 2 = 0 := by omega
    have h4 : (b + 1).natAbs % 2 = 1 := by omega
    simp [ha, hb, h1, h2, h3, h4]
  · have h1 : a % 2 ≠ 0 := by omega
    have h2 : b % 2 ≠ 0 := by omega
    have h3 : (a + 1).natAbs % 2 = 0 := by omega
    have h4 : (b + 1).natAbs % 2 = 0 := by omega
    simp [ha, hb, h1, h2, h3, h4]

private theorem neg_one_pow_eq_of_mod_two {R : Type*} [Ring R] {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : R) ^ a = (-1 : R) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h]
  simp [pow_add, pow_mul]

private theorem zsmul_neg_one_pow_eq_of_mod_two {M : Type*} [AddCommGroup M] {a b : ℕ}
    (h : a % 2 = b % 2) (x : M) :
    ((-1 : ℤ) ^ a) • x = ((-1 : ℤ) ^ b) • x := by
  rw [neg_one_pow_eq_of_mod_two h]

end ParitySigns

section ZGradedLieSuper

/-- A finite-dimensional `ℤ`-graded Lie superalgebra over a field `K`, presented in a homogeneous
basis of size `n` with integer degrees `deg` and structure constants `sc`. -/
structure ZGradedLieSuper (K : Type*) [Field K] (n : ℕ) where
  /-- Integer degree (primary weight) of each basis element. -/
  deg : Fin n → ℤ
  /-- Structure constants: `[e_i, e_j] = ∑ k, sc i j k • e_k`. -/
  sc : Fin n → Fin n → Fin n → K
  /-- Grade preservation: `sc i j k ≠ 0 → deg k = deg i + deg j`. -/
  sc_grade : ∀ i j k, sc i j k ≠ 0 → deg k = deg i + deg j
  /-- Graded skew-symmetry: `[e_j, e_i] = -(-1)^{|i||j|} [e_i, e_j]`. -/
  sc_skew : ∀ i j k, sc j i k = -(superSign (deg i) (deg j) : K) * sc i j k
  /-- Graded Jacobi identity on basis triples `(i, j, l)`. -/
  sc_jacobi : ∀ i j l r,
    (∑ p, sc i j p * sc p l r) +
    (superSign (deg i) (deg j + deg l) : K) * (∑ p, sc j l p * sc p i r) +
    (superSign (deg l) (deg i + deg j) : K) * (∑ p, sc l i p * sc p j r) = 0

variable {K : Type*} [Field K] {n n₁ n₂ n₃ : ℕ}

/-- In characteristic `≠ 2`, the self-bracket of an even-grade basis element vanishes. -/
theorem ZGradedLieSuper.sc_self_eq_zero_of_even (S : ZGradedLieSuper K n) (h2 : (2 : K) ≠ 0)
    {i : Fin n} (heven : S.deg i % 2 = 0) (k : Fin n) : S.sc i i k = 0 := by
  have hskew := S.sc_skew i i k
  have hsign : superSign (S.deg i) (S.deg i) = 1 := by
    unfold superSign
    simp [heven]
  rw [hsign, Int.cast_one] at hskew
  have hmul : (2 : K) * S.sc i i k = 0 := by
    have : S.sc i i k + S.sc i i k = 0 := by
      calc S.sc i i k + S.sc i i k = S.sc i i k + (-(1 : K) * S.sc i i k) := by
              conv_rhs => rw [← hskew]
        _ = 0 := by ring
    simpa [two_mul] using this
  exact (mul_eq_zero.mp hmul).resolve_left h2

/-- A degree-preserving homomorphism between `ℤ`-graded Lie superalgebras, represented by its
matrix `mat i j` (`Φ(e_i) = ∑ j, mat i j • e'_j`). -/
structure ZGradedLieSuperHom (S₁ : ZGradedLieSuper K n₁) (S₂ : ZGradedLieSuper K n₂) where
  /-- Matrix coefficients of the homogeneous linear map. -/
  mat : Fin n₁ → Fin n₂ → K
  /-- Grade preservation: nonzero entries connect equal degrees. -/
  map_deg : ∀ i j, mat i j ≠ 0 → S₂.deg j = S₁.deg i
  /-- Bracket preservation: `Φ([e_i, e_j]) = [Φ(e_i), Φ(e_j)]`. -/
  map_bracket : ∀ i j l,
    ∑ k, S₁.sc i j k * mat k l = ∑ a, ∑ b, mat i a * mat j b * S₂.sc a b l

/-- The identity homomorphism on a `ℤ`-graded Lie superalgebra. -/
def ZGradedLieSuperHom.id (S : ZGradedLieSuper K n) : ZGradedLieSuperHom S S where
  mat i j := if i = j then 1 else 0
  map_deg i j h := by
    split_ifs at h with hij
    · rw [hij]
    · exact (h rfl).elim
  map_bracket i j l := by
    simp

@[simp] theorem ZGradedLieSuperHom.id_mat (S : ZGradedLieSuper K n) (i j : Fin n) :
    (ZGradedLieSuperHom.id S).mat i j = if i = j then 1 else 0 := by
  unfold ZGradedLieSuperHom.id; rfl

/-- Composition of `ℤ`-graded Lie superalgebra homomorphisms. -/
def ZGradedLieSuperHom.comp {S₁ : ZGradedLieSuper K n₁} {S₂ : ZGradedLieSuper K n₂}
    {S₃ : ZGradedLieSuper K n₃}
    (Ψ : ZGradedLieSuperHom S₂ S₃) (Φ : ZGradedLieSuperHom S₁ S₂) :
    ZGradedLieSuperHom S₁ S₃ where
  mat i k := ∑ j, Φ.mat i j * Ψ.mat j k
  map_deg i k h := by
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : Φ.mat i j ≠ 0 := left_ne_zero_of_mul hj
    have h2 : Ψ.mat j k ≠ 0 := right_ne_zero_of_mul hj
    exact (Ψ.map_deg j k h2).trans (Φ.map_deg i j h1)
  map_bracket i j r := by
    calc ∑ k, S₁.sc i j k * ∑ t, Φ.mat k t * Ψ.mat t r
        = ∑ t, (∑ k, S₁.sc i j k * Φ.mat k t) * Ψ.mat t r := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
      _ = ∑ t, (∑ a, ∑ b, Φ.mat i a * Φ.mat j b * S₂.sc a b t) * Ψ.mat t r := by
            simp_rw [Φ.map_bracket]
      _ = ∑ a, ∑ b, Φ.mat i a * Φ.mat j b * ∑ t, S₂.sc a b t * Ψ.mat t r := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            exact Finset.sum_comm
      _ = ∑ a, ∑ b, Φ.mat i a * Φ.mat j b * ∑ p, ∑ q, Ψ.mat a p * Ψ.mat b q * S₃.sc p q r := by
            simp_rw [Ψ.map_bracket]
      _ = ∑ a, ∑ b, ∑ p, ∑ q,
            (Φ.mat i a * Ψ.mat a p) * (Φ.mat j b * Ψ.mat b q) * S₃.sc p q r := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      _ = ∑ p, ∑ q, ∑ a, ∑ b,
            (Φ.mat i a * Ψ.mat a p) * (Φ.mat j b * Ψ.mat b q) * S₃.sc p q r := by
            have h1 : ∀ a : Fin n₂,
                (∑ b, ∑ p, ∑ q, (Φ.mat i a * Ψ.mat a p) * (Φ.mat j b * Ψ.mat b q) * S₃.sc p q r) =
                ∑ p, ∑ q, ∑ b, (Φ.mat i a * Ψ.mat a p) * (Φ.mat j b * Ψ.mat b q) * S₃.sc p q r := by
              intro a
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ p, ∑ q, (∑ a, Φ.mat i a * Ψ.mat a p) * (∑ b, Φ.mat j b * Ψ.mat b q) * S₃.sc p q r := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]

@[simp] theorem ZGradedLieSuperHom.comp_mat {S₁ : ZGradedLieSuper K n₁}
    {S₂ : ZGradedLieSuper K n₂} {S₃ : ZGradedLieSuper K n₃}
    (Ψ : ZGradedLieSuperHom S₂ S₃) (Φ : ZGradedLieSuperHom S₁ S₂) (i : Fin n₁) (k : Fin n₃) :
    (Ψ.comp Φ).mat i k = ∑ j, Φ.mat i j * Ψ.mat j k := by
  unfold ZGradedLieSuperHom.comp; rfl

/-- An isomorphism of `ℤ`-graded Lie superalgebras. -/
structure ZGradedLieSuperEquiv (S₁ : ZGradedLieSuper K n₁) (S₂ : ZGradedLieSuper K n₂) where
  /-- Forward homomorphism. -/
  toHom : ZGradedLieSuperHom S₁ S₂
  /-- Inverse homomorphism. -/
  invHom : ZGradedLieSuperHom S₂ S₁
  /-- Left inverse identity `invHom ∘ toHom = id`. -/
  left_inv : ∀ i k, (invHom.comp toHom).mat i k = (ZGradedLieSuperHom.id S₁).mat i k
  /-- Right inverse identity `toHom ∘ invHom = id`. -/
  right_inv : ∀ i k, (toHom.comp invHom).mat i k = (ZGradedLieSuperHom.id S₂).mat i k

/-- The inverse of a `ℤ`-graded Lie superalgebra isomorphism. -/
def ZGradedLieSuperEquiv.symm {S₁ : ZGradedLieSuper K n₁} {S₂ : ZGradedLieSuper K n₂}
    (e : ZGradedLieSuperEquiv S₁ S₂) : ZGradedLieSuperEquiv S₂ S₁ where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

end ZGradedLieSuper

section SuperWords

variable {K : Type*} [Field K] {n : ℕ}

/-- A tuple `u : Fin m → Fin n` is a valid canonical super-monomial if it is weakly increasing and
never repeats an even-grade (`shiftParity = 1`) basis element. -/
@[expose] def IsValidWord (deg : Fin n → ℤ) {m : ℕ} (u : Fin m → Fin n) : Prop :=
  (∀ a b : Fin m, a < b → u a ≤ u b) ∧
  (∀ a b : Fin m, a < b → u a = u b → shiftParity (deg (u a)) = 0)

instance (deg : Fin n → ℤ) {m : ℕ} (u : Fin m → Fin n) : Decidable (IsValidWord deg u) := by
  unfold IsValidWord
  infer_instance

theorem IsValidWord.monotone {deg : Fin n → ℤ} {m : ℕ} {u : Fin m → Fin n}
    (hu : IsValidWord deg u) : Monotone u := by
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact hu.1 a b hlt

/-- The canonical basis of super-monomials of length `m` and total weight `w`. -/
abbrev SuperWord (deg : Fin n → ℤ) (m : ℕ) (w : ℤ) :=
  { u : Fin m → Fin n // IsValidWord deg u ∧ ∑ r, deg (u r) = w }

/-- The weight-`w`, degree-`m` super Chevalley–Eilenberg chain space `C_m^{[w]}(S)`. -/
abbrev ChainSpace (S : ZGradedLieSuper K n) (m : ℕ) (w : ℤ) :=
  SuperWord S.deg m w → K

/-- Dimension of the chain space `C_m^{[w]}(S)`. -/
noncomputable def spaceDim (S : ZGradedLieSuper K n) (m : ℕ) (w : ℤ) : ℕ :=
  Module.finrank K (ChainSpace S m w)

theorem spaceDim_def (S : ZGradedLieSuper K n) (m : ℕ) (w : ℤ) :
    spaceDim S m w = Module.finrank K (ChainSpace S m w) := by
  unfold spaceDim; rfl

theorem spaceDim_eq_card (S : ZGradedLieSuper K n) (m : ℕ) (w : ℤ) :
    spaceDim S m w = Fintype.card (SuperWord S.deg m w) := by
  simp [spaceDim]

/-- A tuple contains a repeated even-grade (`shiftParity = 1`) basis element. -/
@[expose] def HasEvenRepeat (deg : Fin n → ℤ) {m : ℕ} (u : Fin m → Fin n) : Prop :=
  ∃ a b : Fin m, a < b ∧ u a = u b ∧ shiftParity (deg (u a)) = 1

instance (deg : Fin n → ℤ) {m : ℕ} (u : Fin m → Fin n) : Decidable (HasEvenRepeat deg u) := by
  unfold HasEvenRepeat
  infer_instance

theorem hasEvenRepeat_iff (deg : Fin n → ℤ) {m : ℕ} (u : Fin m → Fin n) :
    HasEvenRepeat deg u ↔ ∃ a b : Fin m, a < b ∧ u a = u b ∧ shiftParity (deg (u a)) = 1 :=
  Iff.rfl

private theorem hasEvenRepeat_comp_perm {deg : Fin n → ℤ} {m : ℕ} {u : Fin m → Fin n}
    (σ : Equiv.Perm (Fin m)) : HasEvenRepeat deg (u ∘ σ) ↔ HasEvenRepeat deg u := by
  constructor
  · rintro ⟨a, b, hab, heq, hpar⟩
    change u (σ a) = u (σ b) at heq
    change shiftParity (deg (u (σ a))) = 1 at hpar
    have hne : σ a ≠ σ b := σ.injective.ne hab.ne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨σ a, σ b, hlt, heq, hpar⟩
    · exact ⟨σ b, σ a, hlt, heq.symm, by rw [← heq]; exact hpar⟩
  · rintro ⟨a, b, hab, heq, hpar⟩
    have hne : σ.symm a ≠ σ.symm b := σ.symm.injective.ne hab.ne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨σ.symm a, σ.symm b, hlt, by simpa using heq, by simpa using hpar⟩
    · exact ⟨σ.symm b, σ.symm a, hlt, by simpa using heq.symm, by
        simp only [Function.comp_apply, Equiv.apply_symm_apply]; rw [← heq]; exact hpar⟩

private theorem isValidWord_sort {deg : Fin n → ℤ} {m : ℕ} {u : Fin m → Fin n}
    (hno : ¬ HasEvenRepeat deg u) : IsValidWord deg (u ∘ Tuple.sort u) := by
  refine ⟨fun a b hab => Tuple.monotone_sort u (le_of_lt hab), fun a b hab heq => ?_⟩
  by_contra hne
  have h1 : shiftParity (deg ((u ∘ Tuple.sort u) a)) = 1 := by
    have := shiftParity_lt_two (deg ((u ∘ Tuple.sort u) a))
    omega
  exact hno ((hasEvenRepeat_comp_perm (Tuple.sort u)).mp ⟨a, b, hab, heq, h1⟩)

private theorem monotone_eq_of_comp_perm {α : Type*} [LinearOrder α] {m : ℕ}
    {f g : Fin m → α} (hf : Monotone f) (hg : Monotone g)
    (σ : Equiv.Perm (Fin m)) (h : g = f ∘ σ) : g = f := by
  funext i
  have hcard : ∀ x : α,
      (Finset.univ.filter fun j : Fin m => g j ≤ x).card =
      (Finset.univ.filter fun j : Fin m => f j ≤ x).card := by
    intro x
    refine Finset.card_bij (fun j _ => σ j) (fun j hj => ?_) (fun _ _ _ _ h' => σ.injective h')
      (fun j hj => ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa [h] using hj
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa [h] using hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hsub1 : (Finset.univ.filter fun j : Fin m => j ≤ i) ⊆
        (Finset.univ.filter fun j : Fin m => g j ≤ g i) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hg hj
    have hsub2 : (Finset.univ.filter fun j : Fin m => f j ≤ g i) ⊆
        (Finset.univ.filter fun j : Fin m => j < i) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (le_trans (hf hge) hj) hlt
    have hc1 := Finset.card_le_card hsub1
    have hc2 := Finset.card_le_card hsub2
    rw [hcard (g i)] at hc1
    have hlt_card : (Finset.univ.filter fun j : Fin m => j < i).card <
        (Finset.univ.filter fun j : Fin m => j ≤ i).card := by
      refine Finset.card_lt_card ⟨fun j hj => ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact le_of_lt hj
      · intro hsub
        have hi : i ∈ Finset.univ.filter (fun j : Fin m => j ≤ i) := by simp
        have := hsub hi
        simp at this
    omega
  · have hsub1 : (Finset.univ.filter fun j : Fin m => j ≤ i) ⊆
        (Finset.univ.filter fun j : Fin m => f j ≤ f i) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hf hj
    have hsub2 : (Finset.univ.filter fun j : Fin m => g j ≤ f i) ⊆
        (Finset.univ.filter fun j : Fin m => j < i) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (le_trans (hg hge) hj) hlt
    have hc1 := Finset.card_le_card hsub1
    have hc2 := Finset.card_le_card hsub2
    rw [← hcard (f i)] at hc1
    have hlt_card : (Finset.univ.filter fun j : Fin m => j < i).card <
        (Finset.univ.filter fun j : Fin m => j ≤ i).card := by
      refine Finset.card_lt_card ⟨fun j hj => ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact le_of_lt hj
      · intro hsub
        have hi : i ∈ Finset.univ.filter (fun j : Fin m => j ≤ i) := by simp
        have := hsub hi
        simp at this
    omega

/-- Mod-2 inversion weight of a tuple `u` with respect to shifted parities. -/
def invParity (deg : Fin n → ℤ) {m : ℕ} (u : Fin m → Fin n) : ℕ :=
  ∑ a : Fin m, ∑ b : Fin m,
    if a < b ∧ u b < u a then shiftParity (deg (u a)) * shiftParity (deg (u b)) else 0

/-- Mod-2 shifted-parity Koszul exponent of permuting a tuple `u` by `σ`. -/
def permParity (deg : Fin n → ℤ) {m : ℕ} (u : Fin m → Fin n) (σ : Equiv.Perm (Fin m)) : ℕ :=
  ∑ a : Fin m, ∑ b : Fin m,
    if a < b ∧ σ b < σ a then shiftParity (deg (u (σ a))) * shiftParity (deg (u (σ b))) else 0

/-- Closed-form Koszul sorting sign `(-1)^{invParity deg u}` of a tuple `u`. -/
def wordSign (deg : Fin n → ℤ) {m : ℕ} (u : Fin m → Fin n) : ℤ :=
  (-1 : ℤ) ^ invParity deg u

theorem wordSign_def (deg : Fin n → ℤ) {m : ℕ} (u : Fin m → Fin n) :
    wordSign deg u = (-1 : ℤ) ^ invParity deg u := by
  unfold wordSign; rfl

private theorem invParity_eq_permParity {deg : Fin n → ℤ} {m : ℕ} {v u : Fin m → Fin n}
    (hv : Monotone v) (τ : Equiv.Perm (Fin m)) (hu : u = v ∘ τ)
    (hno : ¬ HasEvenRepeat deg u) :
    invParity deg u = permParity deg v τ := by
  unfold invParity permParity
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  subst hu
  by_cases hab : a < b
  · simp only [hab, true_and, Function.comp_apply]
    rcases lt_trichotomy (v (τ b)) (v (τ a)) with hlt | heq | hgt
    · have hτ : τ b < τ a := by
        by_contra hle; push Not at hle
        exact not_lt_of_ge (hv hle) hlt
      simp [hlt, hτ]
    · have hpar : shiftParity (deg (v (τ a))) = 0 := by
        by_contra hne
        have h1 : shiftParity (deg (v (τ a))) = 1 := by
          have := shiftParity_lt_two (deg (v (τ a))); omega
        exact hno ⟨a, b, hab, heq.symm, h1⟩
      simp [hpar]
    · have hτ : ¬ τ b < τ a := by
        intro hlt'
        exact not_lt_of_ge (hv (le_of_lt hlt')) hgt
      have hnv : ¬ v (τ b) < v (τ a) := not_lt_of_gt hgt
      simp [hnv, hτ]
  · simp [hab]

theorem permParity_one (deg : Fin n → ℤ) {m : ℕ} (u : Fin m → Fin n) :
    permParity deg u 1 = 0 := by
  unfold permParity
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  simp only [Equiv.Perm.one_apply]
  exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ => (lt_asymm h1 h2).elim

theorem permParity_mul (deg : Fin n → ℤ) {m : ℕ} (v : Fin m → Fin n)
    (π σ : Equiv.Perm (Fin m)) :
    permParity deg v (π * σ) % 2 =
      (permParity deg (v ∘ π) σ + permParity deg v π) % 2 := by
  let f : Fin m → Fin m → ℕ := fun a b =>
    shiftParity (deg (v (π (σ a)))) * shiftParity (deg (v (π (σ b))))
  have hf_symm : ∀ a b, f a b = f b a := fun a b => mul_comm _ _
  have hS3 : permParity deg v π =
      ∑ a : Fin m, ∑ b : Fin m,
        ((if a < b ∧ σ a < σ b ∧ π (σ b) < π (σ a) then f a b else 0) +
         (if a < b ∧ σ b < σ a ∧ π (σ a) < π (σ b) then f a b else 0)) := by
    unfold permParity
    rw [← Equiv.sum_comp σ]
    have hinner_comp : ∀ a : Fin m,
        (∑ b : Fin m, if σ a < b ∧ π b < π (σ a) then
            shiftParity (deg (v (π (σ a)))) * shiftParity (deg (v (π b))) else 0) =
        ∑ b : Fin m, if σ a < σ b ∧ π (σ b) < π (σ a) then
            shiftParity (deg (v (π (σ a)))) * shiftParity (deg (v (π (σ b)))) else 0 :=
      fun a => (Equiv.sum_comp σ _).symm
    simp_rw [hinner_comp]
    have hsplit : ∀ a b : Fin m,
        (if σ a < σ b ∧ π (σ b) < π (σ a) then
            shiftParity (deg (v (π (σ a)))) * shiftParity (deg (v (π (σ b)))) else 0) =
        (if a < b ∧ σ a < σ b ∧ π (σ b) < π (σ a) then f a b else 0) +
        (if b < a ∧ σ a < σ b ∧ π (σ b) < π (σ a) then f a b else 0) := by
      intro a b
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · simp [hlt, not_lt_of_gt hlt, f]
      · simp
      · simp [hgt, not_lt_of_gt hgt, f]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hf_symm b a]
  have hsum : permParity deg (v ∘ π) σ + permParity deg v π =
      permParity deg v (π * σ) +
      2 * ∑ a : Fin m, ∑ b : Fin m,
        if a < b ∧ σ b < σ a ∧ π (σ a) < π (σ b) then f a b else 0 := by
    rw [hS3]
    unfold permParity
    simp_rw [Equiv.Perm.mul_apply, Function.comp_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a < b
    · have hne1 : σ a ≠ σ b := σ.injective.ne hab.ne
      have hne2 : π (σ a) ≠ π (σ b) := π.injective.ne hne1
      rcases lt_or_gt_of_ne hne1 with h1 | h1 <;> rcases lt_or_gt_of_ne hne2 with h2 | h2
      · simp [hab, h1, h2, not_lt_of_gt h1, not_lt_of_gt h2, f]
      · simp [hab, h1, h2, not_lt_of_gt h1, not_lt_of_gt h2, f]
      · simp only [hab, h1, h2, not_lt_of_gt h1, not_lt_of_gt h2, and_true, and_false,
          ite_true, ite_false, f]
        ring
      · simp [hab, h1, h2, not_lt_of_gt h1, not_lt_of_gt h2, f]
    · simp [hab]
  omega

private theorem permParity_swap {deg : Fin n → ℤ} {m : ℕ} (u : Fin m → Fin n)
    {a b : Fin m} (hab : a < b) :
    permParity deg u (Equiv.swap a b) =
      shiftParity (deg (u a)) * shiftParity (deg (u b)) +
      (shiftParity (deg (u a)) + shiftParity (deg (u b))) *
        ∑ c : Fin m, if a < c ∧ c < b then shiftParity (deg (u c)) else 0 := by
  let τ := Equiv.swap a b
  have hinner : ∀ p q : Fin m,
      (if p < q ∧ τ q < τ p then shiftParity (deg (u (τ p))) * shiftParity (deg (u (τ q)))
        else 0) =
      (if p = a ∧ q = b then shiftParity (deg (u a)) * shiftParity (deg (u b)) else 0) +
      (if p = a ∧ a < q ∧ q < b then shiftParity (deg (u b)) * shiftParity (deg (u q)) else 0) +
      (if q = b ∧ a < p ∧ p < b then shiftParity (deg (u p)) * shiftParity (deg (u a)) else 0) := by
    intro p q
    by_cases hpa : p = a
    · subst p
      by_cases hqb : q = b
      · subst q
        simp [τ, hab, mul_comm]
      · by_cases hqa : q = a
        · subst q; simp [τ, hab.ne]
        · have hτq : τ q = q := Equiv.swap_apply_of_ne_of_ne hqa hqb
          by_cases hlt1 : a < q
          · by_cases hlt2 : q < b
            · simp [τ, hτq, hlt1, hlt2, hqb]
            · simp [τ, hτq, hlt1, hlt2, hqb]
          · simp [τ, hτq, hlt1, hqb]
    · by_cases hpb : p = b
      · subst p
        by_cases hqa : q = a
        · subst q; simp [τ, not_lt_of_gt hab, hpa]
        · by_cases hqb : q = b
          · subst q; simp [τ, hpa]
          · have hτq : τ q = q := Equiv.swap_apply_of_ne_of_ne hqa hqb
            have hnot : ¬ (b < q ∧ q < a) := fun ⟨h1, h2⟩ => not_lt_of_gt hab (lt_trans h1 h2)
            simp [τ, hτq, hnot, hpa, hqb]
      · have hτp : τ p = p := Equiv.swap_apply_of_ne_of_ne hpa hpb
        by_cases hqb : q = b
        · subst q
          by_cases hlt1 : a < p
          · by_cases hlt2 : p < b
            · simp [τ, hτp, hlt1, hlt2, hpa]
            · simp [τ, hτp, hlt1, hlt2, hpa]
          · simp [τ, hτp, hlt1, hpa]
        · by_cases hqa : q = a
          · subst q
            have hτa : τ a = b := Equiv.swap_apply_left a b
            have hnot : ¬ (p < a ∧ b < p) := fun ⟨h1, h2⟩ => not_lt_of_gt hab (lt_trans h2 h1)
            rw [hτp, hτa]
            simp [hnot, hpa, hab.ne]
          · have hτq : τ q = q := Equiv.swap_apply_of_ne_of_ne hqa hqb
            have hnot : ¬ (p < q ∧ q < p) := fun ⟨h1, h2⟩ => lt_asymm h1 h2
            simp [τ, hτp, hτq, hnot, hpa, hqb]
  unfold permParity
  change (∑ p : Fin m, ∑ q : Fin m,
      if p < q ∧ τ q < τ p then shiftParity (deg (u (τ p))) * shiftParity (deg (u (τ q)))
        else 0) = _
  simp_rw [hinner, Finset.sum_add_distrib]
  have h1 : (∑ p : Fin m, ∑ q : Fin m,
      if p = a ∧ q = b then shiftParity (deg (u a)) * shiftParity (deg (u b)) else 0) =
      shiftParity (deg (u a)) * shiftParity (deg (u b)) := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro q _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro p _ hne
      exact Finset.sum_eq_zero fun q _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ a) h
  have h2 : (∑ p : Fin m, ∑ q : Fin m,
      if p = a ∧ a < q ∧ q < b then shiftParity (deg (u b)) * shiftParity (deg (u q)) else 0) =
      shiftParity (deg (u b)) *
        ∑ c : Fin m, if a < c ∧ c < b then shiftParity (deg (u c)) else 0 := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [mul_ite]
    · intro p _ hne
      exact Finset.sum_eq_zero fun q _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ a) h
  have h3 : (∑ p : Fin m, ∑ q : Fin m,
      if q = b ∧ a < p ∧ p < b then shiftParity (deg (u p)) * shiftParity (deg (u a)) else 0) =
      shiftParity (deg (u a)) *
        ∑ c : Fin m, if a < c ∧ c < b then shiftParity (deg (u c)) else 0 := by
    rw [Finset.sum_comm, Finset.sum_eq_single b]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [mul_ite, mul_comm]
    · intro q _ hne
      exact Finset.sum_eq_zero fun p _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [h1, h2, h3]
  ring

private theorem permParity_adjSwap {deg : Fin n → ℤ} {m : ℕ} (u : Fin m → Fin n)
    (r : Fin m) (h : r.1 + 1 < m) :
    permParity deg u (Equiv.swap r ⟨r.1 + 1, h⟩) =
      shiftParity (deg (u r)) * shiftParity (deg (u ⟨r.1 + 1, h⟩)) := by
  rw [permParity_swap u (Fin.lt_def.mpr (by dsimp; omega))]
  have hzero : (∑ c : Fin m,
      if r < c ∧ c < ⟨r.1 + 1, h⟩ then shiftParity (deg (u c)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [ite_eq_right_iff]
    intro ⟨h1, h2⟩
    have h1' := Fin.lt_def.mp h1
    have h2' := Fin.lt_def.mp h2
    dsimp at h2'
    omega
  simp [hzero]

/-- Evaluate an arbitrary weight-`w` tuple `u : Fin m → Fin n` in the chain space `ChainSpace S m w`
by sorting with Koszul sign `wordSign` (or sending repeated even-grade tuples to `0`). -/
def wordEval (S : ZGradedLieSuper K n) {m : ℕ} {w : ℤ} (u : Fin m → Fin n)
    (hw : ∑ r, S.deg (u r) = w) : ChainSpace S m w :=
  if hno : HasEvenRepeat S.deg u then 0
  else
    let hsum : ∑ r, S.deg ((u ∘ Tuple.sort u) r) = w := by
      simpa [Function.comp_apply] using
        (Equiv.sum_comp (Tuple.sort u) (fun r => S.deg (u r))).trans hw
    let v : SuperWord S.deg m w := ⟨u ∘ Tuple.sort u, isValidWord_sort hno, hsum⟩
    wordSign S.deg u • Pi.single v 1

theorem wordEval_eq_zero_of_hasEvenRepeat (S : ZGradedLieSuper K n) {m : ℕ} {w : ℤ}
    {u : Fin m → Fin n} (hw : ∑ r, S.deg (u r) = w) (h : HasEvenRepeat S.deg u) :
    wordEval S u hw = 0 := by
  simp [wordEval, h]

theorem wordEval_superWord (S : ZGradedLieSuper K n) {m : ℕ} {w : ℤ}
    (u : SuperWord S.deg m w) :
    wordEval S u.1 u.2.2 = Pi.single u 1 := by
  have hno : ¬ HasEvenRepeat S.deg u.1 := by
    rintro ⟨a, b, hab, heq, hpar⟩
    have h0 := u.2.1.2 a b hab heq
    omega
  have hsort : u.1 ∘ Tuple.sort u.1 = u.1 :=
    monotone_eq_of_comp_perm u.2.1.monotone (Tuple.monotone_sort u.1) (Tuple.sort u.1) rfl
  have hinv : invParity S.deg u.1 = 0 := by
    unfold invParity
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right_iff]
    intro ⟨hab, hlt⟩
    exact absurd hlt (not_lt_of_ge (u.2.1.monotone (le_of_lt hab)))
  unfold wordEval
  simp only [hno, ↓reduceDIte]
  have hsum : ∑ r, S.deg ((u.1 ∘ Tuple.sort u.1) r) = w := by
    simpa [Function.comp_apply] using
      (Equiv.sum_comp (Tuple.sort u.1) (fun r => S.deg (u.1 r))).trans u.2.2
  have hv : (⟨u.1 ∘ Tuple.sort u.1, isValidWord_sort hno, hsum⟩ : SuperWord S.deg m w) = u :=
    Subtype.ext hsort
  rw [hv]
  simp [wordSign, hinv]

/-- Graded symmetry of `wordEval` under every permutation `σ : Equiv.Perm (Fin m)`. -/
theorem wordEval_comp_perm (S : ZGradedLieSuper K n) {m : ℕ} {w : ℤ}
    (u : Fin m → Fin n) (σ : Equiv.Perm (Fin m)) (hw : ∑ r, S.deg (u r) = w) :
    wordEval S (u ∘ σ) ((Equiv.sum_comp σ (fun r => S.deg (u r))).trans hw) =
      ((-1 : ℤ) ^ permParity S.deg u σ) • wordEval S u hw := by
  by_cases hno : HasEvenRepeat S.deg u
  · have hno' : HasEvenRepeat S.deg (u ∘ σ) := (hasEvenRepeat_comp_perm σ).mpr hno
    simp [wordEval, hno, hno']
  · have hno' : ¬ HasEvenRepeat S.deg (u ∘ σ) := mt (hasEvenRepeat_comp_perm σ).mp hno
    set v := u ∘ Tuple.sort u
    have hv_mono : Monotone v := Tuple.monotone_sort u
    have hsort : (u ∘ σ) ∘ Tuple.sort (u ∘ σ) = v := by
      refine monotone_eq_of_comp_perm hv_mono (Tuple.monotone_sort (u ∘ σ))
        ((Tuple.sort u).symm * σ * Tuple.sort (u ∘ σ)) ?_
      funext r
      simp [v]
    have hu_eq : u = v ∘ (Tuple.sort u).symm := by
      funext r; simp [v]
    have huσ_eq : u ∘ σ = v ∘ ((Tuple.sort u).symm * σ) := by
      funext r; simp [v]
    have hinv1 : invParity S.deg u = permParity S.deg v (Tuple.sort u).symm :=
      invParity_eq_permParity hv_mono (Tuple.sort u).symm hu_eq hno
    have hinv2 : invParity S.deg (u ∘ σ) = permParity S.deg v ((Tuple.sort u).symm * σ) :=
      invParity_eq_permParity hv_mono ((Tuple.sort u).symm * σ) huσ_eq hno'
    have hmod : invParity S.deg (u ∘ σ) % 2 =
        (permParity S.deg u σ + invParity S.deg u) % 2 := by
      rw [hinv2, permParity_mul, ← hu_eq, hinv1]
    unfold wordEval
    simp only [hno', hno, ↓reduceDIte]
    have hsum1 : ∑ r, S.deg (((u ∘ σ) ∘ Tuple.sort (u ∘ σ)) r) = w := by
      simpa [Function.comp_apply] using
        (Equiv.sum_comp (Tuple.sort (u ∘ σ)) (fun r => S.deg ((u ∘ σ) r))).trans
          ((Equiv.sum_comp σ (fun r => S.deg (u r))).trans hw)
    have hsum2 : ∑ r, S.deg (v r) = w := by
      simpa [Function.comp_apply, v] using
        (Equiv.sum_comp (Tuple.sort u) (fun r => S.deg (u r))).trans hw
    have hsub :
        (⟨(u ∘ σ) ∘ Tuple.sort (u ∘ σ), isValidWord_sort hno', hsum1⟩ : SuperWord S.deg m w) =
          ⟨v, isValidWord_sort hno, hsum2⟩ := Subtype.ext hsort
    rw [hsub, smul_smul, wordSign, wordSign, ← pow_add]
    exact zsmul_neg_one_pow_eq_of_mod_two hmod _

theorem wordEval_comp_adjSwap (S : ZGradedLieSuper K n) {m : ℕ} {w : ℤ}
    (u : Fin m → Fin n) (r : Fin m) (h : r.1 + 1 < m) (hw : ∑ t, S.deg (u t) = w) :
    wordEval S (u ∘ Equiv.swap r ⟨r.1 + 1, h⟩)
        ((Equiv.sum_comp (Equiv.swap r ⟨r.1 + 1, h⟩) (fun t => S.deg (u t))).trans hw) =
      chainSwapSign (S.deg (u r)) (S.deg (u ⟨r.1 + 1, h⟩)) • wordEval S u hw := by
  rw [wordEval_comp_perm, permParity_adjSwap, chainSwapSign_eq_neg_one_pow]

/-- Induction principle for permutations of `Fin N` via adjacent transpositions. -/
theorem perm_adjSwap_induction {N : ℕ} {P : Equiv.Perm (Fin N) → Prop}
    (hone : P 1)
    (hadj : ∀ (σ : Equiv.Perm (Fin N)) (r : Fin N) (h : r.1 + 1 < N),
      P σ → P (σ * Equiv.swap r ⟨r.1 + 1, h⟩)) :
    ∀ σ : Equiv.Perm (Fin N), P σ := by
  let invCount : Equiv.Perm (Fin N) → ℕ := fun σ =>
    ∑ a : Fin N, ∑ b : Fin N, if a < b ∧ σ b < σ a then 1 else 0
  have hstrong : ∀ k : ℕ, ∀ σ : Equiv.Perm (Fin N), invCount σ = k → P σ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro σ hσ
      by_cases hk : k = 0
      · subst hk
        have hmono : Monotone σ := by
          intro a b hab
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · by_contra hgt
            push Not at hgt
            have hpos : 0 < invCount σ := by
              refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨a, Finset.mem_univ _, ?_⟩
              refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨b, Finset.mem_univ _, ?_⟩
              simp [hlt, hgt]
            omega
        have h1 : σ = 1 := by
          apply Equiv.ext
          intro i
          exact congrFun (monotone_eq_of_comp_perm monotone_id hmono σ rfl) i
        simpa [h1] using hone
      · have hex : ∃ r : Fin N, ∃ h : r.1 + 1 < N, σ ⟨r.1 + 1, h⟩ < σ r := by
          by_contra hall
          push Not at hall
          have hmono : Monotone σ := by
            intro a b hab
            have hstep : ∀ d : ℕ, ∀ ha : a.1 + d < N, σ a ≤ σ ⟨a.1 + d, ha⟩ := by
              intro d
              induction d with
              | zero => intro _; exact le_rfl
              | succ d ihd =>
                intro ha
                have ha' : a.1 + d < N := by omega
                exact le_trans (ihd ha') (hall ⟨a.1 + d, ha'⟩ ha)
            have hb : a.1 + (b.1 - a.1) < N := by omega
            have heq : (⟨a.1 + (b.1 - a.1), hb⟩ : Fin N) = b := Fin.ext (by dsimp; omega)
            simpa [heq] using hstep (b.1 - a.1) hb
          have h0 : invCount σ = 0 := by
            refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
            rw [ite_eq_right_iff]
            intro ⟨h1, h2⟩
            exact absurd h2 (not_lt_of_ge (hmono (le_of_lt h1)))
          omega
        rcases hex with ⟨r, hr, hdesc⟩
        let r' : Fin N := ⟨r.1 + 1, hr⟩
        let τ := Equiv.swap r r'
        let σ' := σ * τ
        have hlt_inv : invCount σ' + 1 = invCount σ := by
          have hreindex : invCount σ' =
              ∑ a : Fin N, ∑ b : Fin N,
                if τ a < τ b ∧ σ b < σ a then 1 else 0 := by
            change ∑ a : Fin N, ∑ b : Fin N, (if a < b ∧ σ (τ b) < σ (τ a) then 1 else 0) = _
            rw [← Equiv.sum_comp τ]
            have hinner : ∀ a : Fin N,
                (∑ b : Fin N, if τ a < b ∧ σ (τ b) < σ (τ (τ a)) then 1 else 0) =
                ∑ b : Fin N, if τ a < τ b ∧ σ b < σ a then 1 else 0 := by
              intro a
              rw [← Equiv.sum_comp τ]
              simp only [τ, Equiv.swap_apply_self]
            simp_rw [hinner]
          rw [hreindex]
          have hrr' : r < r' := Fin.lt_def.mpr (by dsimp [r']; omega)
          have hdesc' : σ r' < σ r := hdesc
          have hdiff : ∀ a b : Fin N,
              (if a < b ∧ σ b < σ a then 1 else 0) =
              (if τ a < τ b ∧ σ b < σ a then 1 else 0) +
              (if a = r ∧ b = r' then 1 else 0) := by
            intro a b
            by_cases hpair : a = r ∧ b = r'
            · rw [hpair.1, hpair.2]
              have hτr : τ r = r' := Equiv.swap_apply_left r r'
              have hτr' : τ r' = r := Equiv.swap_apply_right r r'
              rw [hτr, hτr']
              simp [hrr', not_lt_of_gt hrr', hdesc']
            · by_cases hrev : a = r' ∧ b = r
              · rw [hrev.1, hrev.2]
                have hτr : τ r = r' := Equiv.swap_apply_left r r'
                have hτr' : τ r' = r := Equiv.swap_apply_right r r'
                rw [hτr, hτr']
                have hne_pair : ¬(r' = r ∧ r = r') := fun h => hrr'.ne' h.1
                simp [not_lt_of_gt hrr', not_lt_of_gt hdesc', hne_pair]
              · have hiff : (a < b) ↔ (τ a < τ b) := by
                  by_cases h1 : a = r
                  · subst a
                    have h4 : b ≠ r' := fun h => hpair ⟨rfl, h⟩
                    by_cases h3 : b = r
                    · subst b; simp [τ]
                    · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h3 h4]
                      have h3' : b.1 ≠ r.1 := fun h => h3 (Fin.ext h)
                      have h4' : b.1 ≠ r.1 + 1 := fun h => h4 (Fin.ext h)
                      simp only [Fin.lt_def, r']; omega
                  · by_cases h2 : a = r'
                    · subst a
                      have h3 : b ≠ r := fun h => hrev ⟨rfl, h⟩
                      by_cases h4 : b = r'
                      · subst b; simp [τ]
                      · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h3 h4]
                        have h3' : b.1 ≠ r.1 := fun h => h3 (Fin.ext h)
                        have h4' : b.1 ≠ r.1 + 1 := fun h => h4 (Fin.ext h)
                        simp only [Fin.lt_def, r']; omega
                    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
                      by_cases h3 : b = r
                      · subst b
                        rw [Equiv.swap_apply_left]
                        have h1' : a.1 ≠ r.1 := fun h => h1 (Fin.ext h)
                        have h2' : a.1 ≠ r.1 + 1 := fun h => h2 (Fin.ext h)
                        simp only [Fin.lt_def, r']; omega
                      · by_cases h4 : b = r'
                        · subst b
                          rw [Equiv.swap_apply_right]
                          have h1' : a.1 ≠ r.1 := fun h => h1 (Fin.ext h)
                          have h2' : a.1 ≠ r.1 + 1 := fun h => h2 (Fin.ext h)
                          simp only [Fin.lt_def, r']; omega
                        · rw [Equiv.swap_apply_of_ne_of_ne h3 h4]
                simp [hpair, hiff]
          change (∑ a, ∑ b, if τ a < τ b ∧ σ b < σ a then 1 else 0) + 1 =
            ∑ a, ∑ b, if a < b ∧ σ b < σ a then 1 else 0
          simp_rw [hdiff, Finset.sum_add_distrib]
          have hcard1 : (∑ a : Fin N, ∑ b : Fin N, if a = r ∧ b = r' then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single r]
            · rw [Finset.sum_eq_single r']
              · simp
              · intro b _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ r') h
            · intro a _ hne
              exact Finset.sum_eq_zero fun b _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ r) h
          omega
        have hPσ' : P σ' := ih (invCount σ') (by omega) σ' rfl
        have heqσ : σ' * Equiv.swap r ⟨r.1 + 1, hr⟩ = σ := by
          apply Equiv.ext; intro x
          simp [σ', τ, r']
        simpa [heqσ] using hadj σ' r hr hPσ'
  intro σ
  exact hstrong (invCount σ) σ rfl

end SuperWords

section ChainMaps

variable {K : Type*} [Field K] {n₁ n₂ n₃ : ℕ}

private theorem sum_deg_eq_of_prod_ne_zero {S₁ : ZGradedLieSuper K n₁} {S₂ : ZGradedLieSuper K n₂}
    {f : Fin n₁ → Fin n₂ → K} (hf : ∀ i j, f i j ≠ 0 → S₂.deg j = S₁.deg i)
    {m : ℕ} {w : ℤ} {u : Fin m → Fin n₁} {v : Fin m → Fin n₂}
    (hw : ∑ r, S₁.deg (u r) = w) (hprod : ∏ r, f (u r) (v r) ≠ 0) :
    ∑ r, S₂.deg (v r) = w := by
  rw [← hw]
  refine Finset.sum_congr rfl fun r _ => hf (u r) (v r) ?_
  intro h0
  exact hprod (Finset.prod_eq_zero (Finset.mem_univ r) h0)

/-- Action of a grade-preserving matrix `f` on a weight-`w` tuple `u`. -/
def mapTuple {S₂ : ZGradedLieSuper K n₂}
    (f : Fin n₁ → Fin n₂ → K) {m : ℕ} {w : ℤ}
    (u : Fin m → Fin n₁) : ChainSpace S₂ m w :=
  ∑ v : Fin m → Fin n₂,
    if hv : ∑ r, S₂.deg (v r) = w then
      (∏ r, f (u r) (v r)) • wordEval S₂ v hv
    else 0

/-- Definitional unfolding of `mapTuple`. -/
theorem mapTuple_def {S₂ : ZGradedLieSuper K n₂}
    (f : Fin n₁ → Fin n₂ → K) {m : ℕ} {w : ℤ}
    (u : Fin m → Fin n₁) :
    mapTuple (S₂ := S₂) (w := w) f u =
      ∑ v : Fin m → Fin n₂,
        if hv : ∑ r, S₂.deg (v r) = w then
          (∏ r, f (u r) (v r)) • wordEval S₂ v hv
        else 0 := by
  unfold mapTuple; rfl

private theorem mapTuple_comp_perm {S₁ : ZGradedLieSuper K n₁} {S₂ : ZGradedLieSuper K n₂}
    {f : Fin n₁ → Fin n₂ → K} (hf : ∀ i j, f i j ≠ 0 → S₂.deg j = S₁.deg i)
    {m : ℕ} {w : ℤ} (u : Fin m → Fin n₁) (σ : Equiv.Perm (Fin m)) :
    mapTuple (S₂ := S₂) (w := w) f (u ∘ σ) =
      ((-1 : ℤ) ^ permParity S₁.deg u σ) • mapTuple (S₂ := S₂) (w := w) f u := by
  unfold mapTuple
  rw [Finset.smul_sum]
  let e : (Fin m → Fin n₂) ≃ (Fin m → Fin n₂) := Equiv.arrowCongr σ.symm (Equiv.refl _)
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hev : e v = v ∘ σ := by funext r; simp [e]
  have hsum_deg : ∑ r, S₂.deg ((v ∘ σ) r) = ∑ r, S₂.deg (v r) :=
    Equiv.sum_comp σ (fun r => S₂.deg (v r))
  change (if hv' : ∑ r, S₂.deg ((v ∘ σ) r) = w then
      (∏ r, f ((u ∘ σ) r) ((v ∘ σ) r)) • wordEval S₂ (v ∘ σ) hv' else 0) = _
  by_cases hv : ∑ r, S₂.deg (v r) = w
  · have hv' : ∑ r, S₂.deg ((v ∘ σ) r) = w := hsum_deg.trans hv
    simp only [hv', hv, ↓reduceDIte]
    have hprod : (∏ r, f ((u ∘ σ) r) ((v ∘ σ) r)) = ∏ r, f (u r) (v r) :=
      Equiv.prod_comp σ (fun r => f (u r) (v r))
    rw [hprod]
    by_cases h0 : (∏ r, f (u r) (v r)) = 0
    · simp [h0]
    · have hdeg : ∀ r, S₂.deg (v r) = S₁.deg (u r) := fun r =>
        hf (u r) (v r) (fun h => h0 (Finset.prod_eq_zero (Finset.mem_univ r) h))
      have hpar : permParity S₂.deg v σ = permParity S₁.deg u σ := by
        unfold permParity
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp_rw [hdeg]
      rw [wordEval_comp_perm S₂ v σ hv, hpar, smul_comm]
  · have hv' : ¬ ∑ r, S₂.deg ((v ∘ σ) r) = w := by rw [hsum_deg]; exact hv
    simp only [hv', hv, ↓reduceDIte, smul_zero]

private theorem mapTuple_eq_zero_of_hasEvenRepeat {S₁ : ZGradedLieSuper K n₁}
    {S₂ : ZGradedLieSuper K n₂} (h2 : (2 : K) ≠ 0)
    {f : Fin n₁ → Fin n₂ → K} (hf : ∀ i j, f i j ≠ 0 → S₂.deg j = S₁.deg i)
    {m : ℕ} {w : ℤ} {u : Fin m → Fin n₁} (hrep : HasEvenRepeat S₁.deg u) :
    mapTuple (S₂ := S₂) (w := w) f u = 0 := by
  rcases hrep with ⟨a, b, hab, heq, hpar⟩
  have hcomp : u ∘ Equiv.swap a b = u := by
    funext r
    by_cases h1 : r = a
    · subst h1; simp [heq]
    · by_cases h2' : r = b
      · subst h2'; simp [heq]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2']
  have hperm := mapTuple_comp_perm (S₁ := S₁) (S₂ := S₂) (w := w) hf u (Equiv.swap a b)
  rw [hcomp] at hperm
  have hodd : permParity S₁.deg u (Equiv.swap a b) % 2 = 1 % 2 := by
    rw [permParity_swap u hab, ← heq, hpar]
    omega
  rw [zsmul_neg_one_pow_eq_of_mod_two hodd] at hperm
  have hneg : mapTuple (S₂ := S₂) (w := w) f u =
      -mapTuple (S₂ := S₂) (w := w) f u := by simpa using hperm
  ext x
  have hx : (2 : K) * mapTuple (S₂ := S₂) (w := w) f u x = 0 := by
    have h0 : mapTuple (S₂ := S₂) (w := w) f u x =
        -mapTuple (S₂ := S₂) (w := w) f u x := congrFun hneg x
    calc (2 : K) * mapTuple (S₂ := S₂) (w := w) f u x
        = mapTuple (S₂ := S₂) (w := w) f u x +
            mapTuple (S₂ := S₂) (w := w) f u x := two_mul _
      _ = mapTuple (S₂ := S₂) (w := w) f u x +
            -mapTuple (S₂ := S₂) (w := w) f u x := by conv_rhs => rw [← h0]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp hx).resolve_left h2

/-- Induced `K`-linear chain map `C_m^{[w]}(S₁) →ₗ[K] C_m^{[w]}(S₂)` of a homomorphism `Φ`. -/
def mapChain {S₁ : ZGradedLieSuper K n₁} {S₂ : ZGradedLieSuper K n₂}
    (Φ : ZGradedLieSuperHom S₁ S₂) (m : ℕ) (w : ℤ) :
    ChainSpace S₁ m w →ₗ[K] ChainSpace S₂ m w where
  toFun c := ∑ u : SuperWord S₁.deg m w, c u • mapTuple (S₂ := S₂) (w := w) Φ.mat u.1
  map_add' c₁ c₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [Finset.smul_sum, smul_smul]

theorem mapChain_apply_single {S₁ : ZGradedLieSuper K n₁} {S₂ : ZGradedLieSuper K n₂}
    (Φ : ZGradedLieSuperHom S₁ S₂) (m : ℕ) (w : ℤ) (u : SuperWord S₁.deg m w) :
    mapChain Φ m w (Pi.single u 1) = mapTuple (S₂ := S₂) (w := w) Φ.mat u.1 := by
  simp [mapChain, Pi.single_apply]

theorem mapChain_wordEval {S₁ : ZGradedLieSuper K n₁} {S₂ : ZGradedLieSuper K n₂}
    (h2 : (2 : K) ≠ 0) (Φ : ZGradedLieSuperHom S₁ S₂) {m : ℕ} {w : ℤ}
    (u : Fin m → Fin n₁) (hw : ∑ r, S₁.deg (u r) = w) :
    mapChain Φ m w (wordEval S₁ u hw) = mapTuple (S₂ := S₂) (w := w) Φ.mat u := by
  by_cases hno : HasEvenRepeat S₁.deg u
  · rw [wordEval_eq_zero_of_hasEvenRepeat S₁ hw hno, map_zero,
      mapTuple_eq_zero_of_hasEvenRepeat h2 Φ.map_deg hno]
  · unfold wordEval
    simp only [hno, ↓reduceDIte, map_zsmul, mapChain_apply_single]
    set v := u ∘ Tuple.sort u
    have hu : u = v ∘ (Tuple.sort u).symm := by funext r; simp [v]
    have hinv : invParity S₁.deg u = permParity S₁.deg v (Tuple.sort u).symm :=
      invParity_eq_permParity (Tuple.monotone_sort u) (Tuple.sort u).symm hu hno
    conv_rhs => rw [hu]
    rw [mapTuple_comp_perm (S₁ := S₁) Φ.map_deg v (Tuple.sort u).symm, wordSign, hinv]

theorem mapChain_id (S : ZGradedLieSuper K n₁) (m : ℕ) (w : ℤ) :
    mapChain (ZGradedLieSuperHom.id S) m w = LinearMap.id := by
  apply LinearMap.ext; intro c; funext y
  change (∑ u : SuperWord S.deg m w,
      c u • mapTuple (S₂ := S) (w := w) (ZGradedLieSuperHom.id S).mat u.1) y = c y
  have hterm : ∀ u : SuperWord S.deg m w,
      mapTuple (S₂ := S) (w := w) (ZGradedLieSuperHom.id S).mat u.1 = Pi.single u 1 := by
    intro u
    unfold mapTuple
    rw [Finset.sum_eq_single u.1]
    · simp only [u.2.2, ↓reduceDIte]
      simp [wordEval_superWord]
    · intro v _ hvu
      by_cases hv : ∑ r, S.deg (v r) = w
      · simp only [hv, ↓reduceDIte]
        have hex : ∃ r, u.1 r ≠ v r := by
          by_contra hall; push Not at hall; exact hvu (funext hall).symm
        rcases hex with ⟨r, hr⟩
        have hprod : ∏ t, (ZGradedLieSuperHom.id S).mat (u.1 t) (v t) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
        rw [hprod, zero_smul]
      · simp only [hv, ↓reduceDIte]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hterm]
  simp [Pi.single_apply]

theorem mapChain_comp {S₁ : ZGradedLieSuper K n₁} {S₂ : ZGradedLieSuper K n₂}
    {S₃ : ZGradedLieSuper K n₃} (h2 : (2 : K) ≠ 0)
    (Ψ : ZGradedLieSuperHom S₂ S₃) (Φ : ZGradedLieSuperHom S₁ S₂) (m : ℕ) (w : ℤ) :
    mapChain (Ψ.comp Φ) m w = mapChain Ψ m w ∘ₗ mapChain Φ m w := by
  apply LinearMap.ext; intro c; funext y
  have hbasis : ∀ u : SuperWord S₁.deg m w,
      mapChain (Ψ.comp Φ) m w (Pi.single u 1) =
        mapChain Ψ m w (mapChain Φ m w (Pi.single u 1)) := by
    intro u
    rw [mapChain_apply_single, mapChain_apply_single]
    unfold mapTuple
    rw [map_sum]
    have hinner : ∀ v : Fin m → Fin n₂,
        mapChain Ψ m w (if hv : ∑ r, S₂.deg (v r) = w then
            (∏ r, Φ.mat (u.1 r) (v r)) • wordEval S₂ v hv else 0) =
        ∑ t : Fin m → Fin n₃, if ht : ∑ r, S₃.deg (t r) = w then
            (∏ r, Φ.mat (u.1 r) (v r) * Ψ.mat (v r) (t r)) • wordEval S₃ t ht else 0 := by
      intro v
      by_cases hv : ∑ r, S₂.deg (v r) = w
      · simp only [hv, ↓reduceDIte, map_smul, mapChain_wordEval h2 Ψ v hv]
        unfold mapTuple
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs
        · rw [smul_smul, ← Finset.prod_mul_distrib]
        · rw [smul_zero]
      · simp only [hv, ↓reduceDIte, map_zero]
        symm
        refine Finset.sum_eq_zero fun t _ => ?_
        split_ifs with ht
        · have h0 : ∏ r, Φ.mat (u.1 r) (v r) = 0 := by
            by_contra hne
            exact hv (sum_deg_eq_of_prod_ne_zero Φ.map_deg u.2.2 hne)
          rw [Finset.prod_mul_distrib, h0, zero_mul, zero_smul]
        · rfl
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : ∑ r, S₃.deg (t r) = w
    · simp only [ht, ↓reduceDIte, ← Finset.sum_smul]
      congr 1
      simp only [ZGradedLieSuperHom.comp_mat]
      exact Fintype.prod_sum (fun r j => Φ.mat (u.1 r) j * Ψ.mat j (t r))
    · simp [ht]
  have hlin : mapChain (Ψ.comp Φ) m w c = mapChain Ψ m w (mapChain Φ m w c) := by
    have hc : c = ∑ u : SuperWord S₁.deg m w, c u • Pi.single u (1 : K) := by
      ext x; simp [Pi.single_apply]
    conv_lhs => rw [hc]
    conv_rhs => rw [hc]
    simp_rw [map_sum, map_smul, hbasis]
  exact congrFun hlin y

/-- The `K`-linear equivalence of chain spaces induced by a `ℤ`-graded Lie superalgebra
isomorphism. -/
def chainEquiv {S₁ : ZGradedLieSuper K n₁} {S₂ : ZGradedLieSuper K n₂} (h2 : (2 : K) ≠ 0)
    (e : ZGradedLieSuperEquiv S₁ S₂) (m : ℕ) (w : ℤ) :
    ChainSpace S₁ m w ≃ₗ[K] ChainSpace S₂ m w :=
  LinearEquiv.ofLinearMap (mapChain e.toHom m w) (mapChain e.invHom m w)
    (by
      rw [← mapChain_comp h2]
      have h : mapChain (e.toHom.comp e.invHom) m w = mapChain (ZGradedLieSuperHom.id S₂) m w := by
        apply LinearMap.ext; intro c
        change ∑ u : SuperWord S₂.deg m w,
            c u • mapTuple (S₂ := S₂) (w := w) (e.toHom.comp e.invHom).mat u.1 =
          ∑ u : SuperWord S₂.deg m w,
            c u • mapTuple (S₂ := S₂) (w := w) (ZGradedLieSuperHom.id S₂).mat u.1
        refine Finset.sum_congr rfl fun u _ => ?_
        congr 1
        unfold mapTuple
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs
        · congr 1
          refine Finset.prod_congr rfl fun r _ => e.right_inv (u.1 r) (v r)
        · rfl
      rw [h, mapChain_id])
    (by
      rw [← mapChain_comp h2]
      have h : mapChain (e.invHom.comp e.toHom) m w = mapChain (ZGradedLieSuperHom.id S₁) m w := by
        apply LinearMap.ext; intro c
        change ∑ u : SuperWord S₁.deg m w,
            c u • mapTuple (S₂ := S₁) (w := w) (e.invHom.comp e.toHom).mat u.1 =
          ∑ u : SuperWord S₁.deg m w,
            c u • mapTuple (S₂ := S₁) (w := w) (ZGradedLieSuperHom.id S₁).mat u.1
        refine Finset.sum_congr rfl fun u _ => ?_
        congr 1
        unfold mapTuple
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs
        · congr 1
          refine Finset.prod_congr rfl fun r _ => e.left_inv (u.1 r) (v r)
        · rfl
      rw [h, mapChain_id])

@[simp] theorem chainEquiv_apply {S₁ : ZGradedLieSuper K n₁} {S₂ : ZGradedLieSuper K n₂}
    (h2 : (2 : K) ≠ 0) (e : ZGradedLieSuperEquiv S₁ S₂) (m : ℕ) (w : ℤ) (c : ChainSpace S₁ m w) :
    chainEquiv h2 e m w c = mapChain e.toHom m w c := by
  unfold chainEquiv; rfl

@[simp] theorem chainEquiv_symm_apply {S₁ : ZGradedLieSuper K n₁} {S₂ : ZGradedLieSuper K n₂}
    (h2 : (2 : K) ≠ 0) (e : ZGradedLieSuperEquiv S₁ S₂) (m : ℕ) (w : ℤ) (c : ChainSpace S₂ m w) :
    (chainEquiv h2 e m w).symm c = mapChain e.invHom m w c := by
  unfold chainEquiv; rfl

end ChainMaps

end Papers.arxiv_2212_14495

