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

public import Papers.arxiv_2203_10801.GeometricReps.SymplecticUnitary
public import Papers.arxiv_2203_10801.OrthogonalCharThree.Bounds

import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Section 5.3 (Part I): Hadamard Reduction and Orthogonal $\mathbb{F}_3$ Models ($n \not\equiv 0$)

This module formalizes the projective faithfulness criterion, the $4 \times 4$ Hadamard zero-sum
reduction over $\mathbb{F}_3$, and the `n ≡ 1 [MOD 3]` and `n ≡ 2 [MOD 3]` geometrical
representations of Subsection 5.3 (`main.tex`, lines 273–286, 300):

1. **Central quotient swap-distinction (`quotient_center_swap_ne_of_swap_ne`)**: any homomorphism
   from `Equiv.Perm (Fin n)` (`3 ≤ n`) distinguishing `(0 1)` and `(0 2)` continues to distinguish
   them modulo `Subgroup.center`.
2. **$4 \times 4$ Hadamard reduction (`hadamard4`, `hadamardStepZeroSumEquiv`)**: splits four
   coordinates off `zeroSumSubspaceF3 (m + 4)` while preserving `orthFormPlusF3`, yielding explicit
   isometries `isometryEquiv_zeroSumPlusF3_mod1` (`dim = 3 * t`, type `+`) and
   `isometryEquiv_zeroSumPlusF3_mod2` (`dim = 3 * t + 1`, type `-`).
3. **`n ≡ 1 [MOD 3]` (`n = 3 * t + 1 ≥ 7`, `main.tex:274–286, 300`)**: quotient space
   `GeomOrthF3Mod1Quot t = W' ⧸ ⟨w_1 + ... + w_{n+1}⟩` (`dim = n - 1`), quadratic form
   `geomOrthF3Mod1QuotForm`, and faithful embeddings `geomOrthF3Mod1PlusEmbed` and
   `geomProjOrthF3Mod1PlusEmbed` into $O_{n-1}^{+,+}(3)$ and $PO_{n-1}^{+,+}(3)$.
4. **`n ≡ 2 [MOD 3]` (`n = 3 * t + 2 ≥ 5`)**: zero-sum hyperplane embedding into
   $O_{n-1}^{-,+}(3)$ (`geomOrthF3Mod2MinusEmbed`) and $PO_{n-1}^{-,+}(3)$
   (`geomProjOrthF3Mod2MinusEmbed`).

## Main declarations

- `Papers.arxiv_2203_10801.quotient_center_swap_ne_of_swap_ne`
- `Papers.arxiv_2203_10801.hadamard4`, `Papers.arxiv_2203_10801.zeroSumSubspaceF3`,
  `Papers.arxiv_2203_10801.hadamardStepZeroSumEquiv`
- `Papers.arxiv_2203_10801.isometryEquiv_zeroSumPlusF3_mod1`,
  `Papers.arxiv_2203_10801.isometryEquiv_zeroSumPlusF3_mod2`
- `Papers.arxiv_2203_10801.GeomOrthF3Mod1Quot`,
  `Papers.arxiv_2203_10801.geomOrthF3Mod1PlusEmbed`,
  `Papers.arxiv_2203_10801.geomProjOrthF3Mod1PlusEmbed`
- `Papers.arxiv_2203_10801.geomOrthF3Mod2MinusEmbed`,
  `Papers.arxiv_2203_10801.geomProjOrthF3Mod2MinusEmbed`

## Source correspondence

- `main.tex`, Subsection 5.3 (lines 273–286, 300).
-/

public section

open QuadraticMap TauCeti.QuadraticMap

namespace Papers.arxiv_2203_10801

section OrthogonalF3Mod12

private lemma zmod3_zero : (3 : ZMod 3) = 0 := rfl

/-- If `f : Equiv.Perm (Fin n) →* H` (`3 ≤ n`) distinguishes `(0 1)` and `(0 2)`, then its
composition with the central quotient `H →* H ⧸ Subgroup.center H` still distinguishes `(0 1)`
and `(0 2)`. -/
theorem quotient_center_swap_ne_of_swap_ne {H : Type*} [Group H] {n : ℕ} (hn : 3 ≤ n)
    (f : Equiv.Perm (Fin n) →* H)
    (hsw : f (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) ≠
      f (Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩)) :
    (QuotientGroup.mk' (Subgroup.center H)).comp f (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) ≠
      (QuotientGroup.mk' (Subgroup.center H)).comp f (Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩) := by
  intro heq
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  let s₀₁ := Equiv.swap i₀ i₁
  let s₀₂ := Equiv.swap i₀ i₂
  let s₁₂ := Equiv.swap i₁ i₂
  have hi01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by dsimp only [i₀, i₁]; omega)
  have hi02 : i₀ ≠ i₂ := Fin.ne_of_val_ne (by dsimp only [i₀, i₂]; omega)
  have hi12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by dsimp only [i₁, i₂]; omega)
  have hmem : (f s₀₁)⁻¹ * f s₀₂ ∈ Subgroup.center H := QuotientGroup.eq.mp heq
  have hs01_inv : (f s₀₁)⁻¹ = f s₀₁ := inv_eq_of_mul_eq_one_right (by
    rw [← map_mul, Equiv.swap_mul_self, map_one])
  rw [hs01_inv, ← map_mul] at hmem
  have hconj_perm : s₁₂ * (s₀₁ * s₀₂) * s₁₂⁻¹ = (s₀₁ * s₀₂)⁻¹ := by
    ext1 k
    simp only [s₀₁, s₀₂, s₁₂, Equiv.Perm.mul_apply, Equiv.swap_inv, mul_inv_rev]
    by_cases hk0 : k = i₀
    · subst hk0
      rw [Equiv.swap_apply_of_ne_of_ne hi01 hi02, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hi02.symm hi12.symm, Equiv.swap_apply_right,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hi01.symm hi12]
    · by_cases hk1 : k = i₁
      · subst hk1
        rw [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_left,
          Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_left]
      · by_cases hk2 : k = i₂
        · subst hk2
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hi01.symm hi12,
            Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hi01 hi02,
            Equiv.swap_apply_of_ne_of_ne hi02.symm hi12.symm, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2, Equiv.swap_apply_of_ne_of_ne hk0 hk2,
            Equiv.swap_apply_of_ne_of_ne hk0 hk1, Equiv.swap_apply_of_ne_of_ne hk1 hk2,
            Equiv.swap_apply_of_ne_of_ne hk0 hk2]
  have hx_inv : f (s₀₁ * s₀₂) = (f (s₀₁ * s₀₂))⁻¹ := by
    have hc := Subgroup.mem_center_iff.mp hmem (f s₁₂)
    have h1 := congrArg (· * (f s₁₂)⁻¹) hc
    simp only [mul_assoc, mul_inv_cancel, mul_one] at h1
    rw [← map_inv, ← map_mul, ← map_mul, ← mul_assoc, hconj_perm, map_inv] at h1
    exact h1.symm
  have hcube_perm : (s₀₁ * s₀₂) ^ 3 = 1 := by
    ext1 k
    simp only [pow_succ, pow_zero, one_mul, s₀₁, s₀₂, Equiv.Perm.mul_apply,
      Equiv.Perm.one_apply]
    by_cases hk0 : k = i₀
    · subst hk0
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hi02.symm hi12.symm,
        Equiv.swap_apply_right, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hi01.symm hi12, Equiv.swap_apply_right]
    · by_cases hk1 : k = i₁
      · subst hk1
        rw [Equiv.swap_apply_of_ne_of_ne hi01.symm hi12, Equiv.swap_apply_right,
          Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hi02.symm hi12.symm,
          Equiv.swap_apply_right, Equiv.swap_apply_left]
      · by_cases hk2 : k = i₂
        · subst hk2
          rw [Equiv.swap_apply_right, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hi01.symm hi12, Equiv.swap_apply_right,
            Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hi02.symm hi12.symm]
        · rw [Equiv.swap_apply_of_ne_of_ne hk0 hk2, Equiv.swap_apply_of_ne_of_ne hk0 hk1,
            Equiv.swap_apply_of_ne_of_ne hk0 hk2, Equiv.swap_apply_of_ne_of_ne hk0 hk1,
            Equiv.swap_apply_of_ne_of_ne hk0 hk2, Equiv.swap_apply_of_ne_of_ne hk0 hk1]
  have hx_sq : f (s₀₁ * s₀₂) * f (s₀₁ * s₀₂) = 1 := by
    nth_rw 2 [hx_inv]; exact mul_inv_cancel _
  have hx_one : f (s₀₁ * s₀₂) = 1 := by
    have h3 : f ((s₀₁ * s₀₂) ^ 3) = 1 := by rw [hcube_perm, map_one]
    rw [map_pow, pow_succ, _root_.sq, hx_sq, one_mul] at h3
    exact h3
  apply hsw
  calc f s₀₁ = f s₀₁ * f (s₀₁ * s₀₂) := by rw [hx_one, mul_one]
    _ = f (s₀₁ * s₀₁) * f s₀₂ := by rw [map_mul, ← mul_assoc, ← map_mul]
    _ = f s₀₂ := by rw [Equiv.swap_mul_self, map_one, one_mul]

/-- Lift a permutation homomorphism `Equiv.Perm (Fin n) →* orthogonalGroup Q` whose swap images are
norm-`1` reflections into `orthReflectionGroupF3 Q 1`, then transport along `e : Q.IsometryEquiv Q'`
into `orthReflectionGroupF3 Q' 1`. -/
@[expose]
noncomputable def liftAndTransportOrthF3 {V V' : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    [AddCommGroup V'] [Module (ZMod 3) V'] {Q : QuadraticForm (ZMod 3) V}
    {Q' : QuadraticForm (ZMod 3) V'} (e : Q.IsometryEquiv Q') {n : ℕ}
    (f : Equiv.Perm (Fin n) →* TauCeti.QuadraticMap.orthogonalGroup Q)
    (hswap : ∀ {i j : Fin n}, i ≠ j →
      ∃ (v : V) (hv : Q v = 1), f (Equiv.swap i j) = orthReflectionF3 Q (π := 1) v hv) :
    Equiv.Perm (Fin n) →* orthReflectionGroupF3 Q' 1 :=
  let fRefl : Equiv.Perm (Fin n) →* orthReflectionGroupF3 Q 1 :=
    { toFun := fun τ ↦ ⟨f τ, by
        induction τ using Equiv.Perm.swap_induction_on with
        | one => rw [map_one]; exact one_mem _
        | swap_mul σ a b hab ih =>
          rw [map_mul]
          obtain ⟨v, hv, hfeq⟩ := hswap hab
          exact mul_mem (hfeq ▸ (orthReflectionGenF3 Q (π := 1) v hv).2) ih⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun a b ↦ Subtype.ext (map_mul f a b) }
  (transpositionMulEquiv_orthReflectionGroupF3_of_isometryEquiv e 1).toMulEquiv.toMonoidHom.comp
    fRefl

theorem liftAndTransportOrthF3_isSwap_mem {V V' : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    [AddCommGroup V'] [Module (ZMod 3) V'] {Q : QuadraticForm (ZMod 3) V}
    {Q' : QuadraticForm (ZMod 3) V'} {e : Q.IsometryEquiv Q'} {n : ℕ}
    {f : Equiv.Perm (Fin n) →* TauCeti.QuadraticMap.orthogonalGroup Q}
    (hswap : ∀ {i j : Fin n}, i ≠ j →
      ∃ (v : V) (hv : Q v = 1), f (Equiv.swap i j) = orthReflectionF3 Q (π := 1) v hv)
    {τ : Equiv.Perm (Fin n)} (hτ : τ.IsSwap) :
    liftAndTransportOrthF3 e f hswap τ ∈ orthReflectionGenSetF3 Q' 1 := by
  rcases hτ with ⟨i, j, hij, rfl⟩
  obtain ⟨v, hv, hfeq⟩ := hswap hij
  refine (transpositionMulEquiv_orthReflectionGroupF3_of_isometryEquiv e 1).apply_mem_iff.mpr ?_
  have hmem := orthReflectionGenF3_mem Q (π := 1) v hv
  convert hmem using 1
  exact Subtype.ext hfeq

theorem liftAndTransportOrthF3_swap_ne {V V' : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    [AddCommGroup V'] [Module (ZMod 3) V'] {Q : QuadraticForm (ZMod 3) V}
    {Q' : QuadraticForm (ZMod 3) V'} {e : Q.IsometryEquiv Q'} {n : ℕ} (hn : 3 ≤ n)
    {f : Equiv.Perm (Fin n) →* TauCeti.QuadraticMap.orthogonalGroup Q}
    (hswap : ∀ {i j : Fin n}, i ≠ j →
      ∃ (v : V) (hv : Q v = 1), f (Equiv.swap i j) = orthReflectionF3 Q (π := 1) v hv)
    (hne : f (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) ≠
      f (Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩)) :
    liftAndTransportOrthF3 e f hswap (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) ≠
      liftAndTransportOrthF3 e f hswap (Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩) := by
  intro heq
  have h1 := (transpositionMulEquiv_orthReflectionGroupF3_of_isometryEquiv e 1).injective heq
  exact hne (congrArg Subtype.val h1)

/-- Four-tuple constructor on `Fin 4 → R` defined by value comparisons (avoiding `Matrix` cons). -/
def vec4F3 (a b c d : ZMod 3) : Fin 4 → ZMod 3 :=
  fun i ↦ if i.1 = 0 then a else if i.1 = 1 then b else if i.1 = 2 then c else d

@[simp] private lemma vec4F3_zero (a b c d : ZMod 3) : vec4F3 a b c d 0 = a := by simp [vec4F3]
@[simp] private lemma vec4F3_one (a b c d : ZMod 3) : vec4F3 a b c d 1 = b := by simp [vec4F3]
@[simp] private lemma vec4F3_two (a b c d : ZMod 3) : vec4F3 a b c d 2 = c := by simp [vec4F3]
@[simp] private lemma vec4F3_three (a b c d : ZMod 3) : vec4F3 a b c d 3 = d := by simp [vec4F3]

/-- Three-tuple constructor on `Fin 3 → ZMod 3` defined by value comparisons. -/
def vec3F3 (a b c : ZMod 3) : Fin 3 → ZMod 3 :=
  fun i ↦ if i.1 = 0 then a else if i.1 = 1 then b else c

/-- Involutory $4 \times 4$ Hadamard linear map on `Fin 4 → ZMod 3` preserving `orthFormPlusF3 4`
and summing coordinates into index `0` (`4 ≡ 1 [MOD 3]`). -/
def hadamard4 : (Fin 4 → ZMod 3) →ₗ[ZMod 3] (Fin 4 → ZMod 3) where
  toFun z i :=
    if i.1 = 0 then z 0 + z 1 + z 2 + z 3
    else if i.1 = 1 then z 0 + z 1 - z 2 - z 3
    else if i.1 = 2 then z 0 - z 1 + z 2 - z 3
    else z 0 - z 1 - z 2 + z 3
  map_add' x y := funext fun i ↦ by dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := funext fun i ↦ by
    dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

lemma hadamard4_involutive (z : Fin 4 → ZMod 3) : hadamard4 (hadamard4 z) = z := by
  ext i
  fin_cases i
  · simp [hadamard4]; linear_combination z 0 * zmod3_zero
  · simp [hadamard4]; linear_combination z 1 * zmod3_zero
  · simp [hadamard4]; linear_combination z 2 * zmod3_zero
  · simp [hadamard4]; linear_combination z 3 * zmod3_zero

lemma orthFormPlusF3_hadamard4 (z : Fin 4 → ZMod 3) :
    orthFormPlusF3 4 (hadamard4 z) = orthFormPlusF3 4 z := by
  rw [orthFormPlusF3_apply, orthFormPlusF3_apply, Fin.sum_univ_four, Fin.sum_univ_four]
  congr 1
  simp [hadamard4]
  linear_combination (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) * zmod3_zero

lemma sum_hadamard4 (z : Fin 4 → ZMod 3) : ∑ i : Fin 4, hadamard4 z i = z 0 := by
  rw [Fin.sum_univ_four]
  simp [hadamard4]
  linear_combination z 0 * zmod3_zero

/-- Zero-sum hyperplane `{x : Fin N → ZMod 3 | ∑ i, x i = 0}`. -/
@[expose] def zeroSumSubspaceF3 (N : ℕ) : Submodule (ZMod 3) (Fin N → ZMod 3) where
  carrier := {x | ∑ i : Fin N, x i = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change ∑ i : Fin N, (a i + b i) = 0
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  smul_mem' c {a} ha := by
    change ∑ i : Fin N, c * a i = 0
    rw [← Finset.mul_sum, ha, mul_zero]

@[simp, grind =] theorem mem_zeroSumSubspaceF3_iff {N : ℕ} (x : Fin N → ZMod 3) :
    x ∈ zeroSumSubspaceF3 N ↔ ∑ i : Fin N, x i = 0 := Iff.rfl

private lemma sum_fin_add_four {R : Type*} [AddCommMonoid R] (m : ℕ) (f : Fin (m + 4) → R) :
    ∑ k : Fin (m + 4), f k =
      (∑ i : Fin m, f ⟨i.1, by omega⟩) +
        f ⟨m, by omega⟩ + f ⟨m + 1, by omega⟩ + f ⟨m + 2, by omega⟩ + f ⟨m + 3, by omega⟩ := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rfl

/-- One Hadamard step `zeroSumSubspaceF3 (m + 4)` to `zeroSumSubspaceF3 (m + 1) × (Fin 3 → ZMod 3)`
preserving `orthFormPlusF3`. -/
@[expose] def hadamardStepZeroSumEquiv (m : ℕ) :
    zeroSumSubspaceF3 (m + 4) ≃ₗ[ZMod 3] (zeroSumSubspaceF3 (m + 1) × (Fin 3 → ZMod 3)) where
  toFun x :=
    let h := hadamard4 (vec4F3 (x.1 ⟨m, by omega⟩) (x.1 ⟨m + 1, by omega⟩)
      (x.1 ⟨m + 2, by omega⟩) (x.1 ⟨m + 3, by omega⟩))
    (⟨fun i ↦ if hi : i.1 < m then x.1 ⟨i.1, by omega⟩ else h 0, by
      rw [mem_zeroSumSubspaceF3_iff, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
      have hx := (mem_zeroSumSubspaceF3_iff x.1).mp x.2
      rw [sum_fin_add_four m x.1] at hx
      simp only [h, hadamard4, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_zero, ↓reduceIte,
        vec4F3_zero, vec4F3_one, vec4F3_two, vec4F3_three]
      linear_combination hx⟩,
     vec3F3 (h 1) (h 2) (h 3))
  invFun p :=
    let h := hadamard4 (vec4F3 (p.1.1 ⟨m, by omega⟩) (p.2 0) (p.2 1) (p.2 2))
    ⟨fun k ↦
      if hk : k.1 < m then p.1.1 ⟨k.1, by omega⟩
      else if k.1 = m then h 0
      else if k.1 = m + 1 then h 1
      else if k.1 = m + 2 then h 2
      else h 3, by
      rw [mem_zeroSumSubspaceF3_iff, sum_fin_add_four m]
      have hp := (mem_zeroSumSubspaceF3_iff p.1.1).mp p.1.2
      rw [Fin.sum_univ_castSucc] at hp
      dsimp only
      simp only [Fin.is_lt, ↓reduceDIte, lt_self_iff_false,
        show ¬ (m + 1 < m) by omega, show ¬ (m + 2 < m) by omega, show ¬ (m + 3 < m) by omega,
        show ¬ (m + 1 = m) by omega, show ¬ (m + 2 = m) by omega, show ¬ (m + 3 = m) by omega,
        show ¬ (m + 2 = m + 1) by omega, show ¬ (m + 3 = m + 1) by omega,
        show ¬ (m + 3 = m + 2) by omega, ↓reduceIte]
      have hsum := sum_hadamard4 (vec4F3 (p.1.1 ⟨m, by omega⟩) (p.2 0) (p.2 1) (p.2 2))
      rw [Fin.sum_univ_four, vec4F3_zero] at hsum
      have hp_last : p.1.1 (Fin.last m) = p.1.1 ⟨m, by omega⟩ := rfl
      rw [hp_last] at hp
      have hcast : (∑ i : Fin m, p.1.1 ⟨i.1, by omega⟩) = ∑ i : Fin m, p.1.1 i.castSucc := rfl
      rw [hcast]
      set z := vec4F3 (p.1.1 ⟨m, by omega⟩) (p.2 0) (p.2 1) (p.2 2)
      calc (∑ i : Fin m, p.1.1 i.castSucc) + hadamard4 z 0 + hadamard4 z 1 +
              hadamard4 z 2 + hadamard4 z 3
          = (∑ i : Fin m, p.1.1 i.castSucc) +
              (hadamard4 z 0 + hadamard4 z 1 + hadamard4 z 2 + hadamard4 z 3) := by ring
        _ = (∑ i : Fin m, p.1.1 i.castSucc) + p.1.1 ⟨m, by omega⟩ := by rw [hsum]
        _ = 0 := hp⟩
  left_inv x := Subtype.ext (funext fun k ↦ by
    dsimp only
    set z := vec4F3 (x.1 ⟨m, by omega⟩) (x.1 ⟨m + 1, by omega⟩)
      (x.1 ⟨m + 2, by omega⟩) (x.1 ⟨m + 3, by omega⟩)
    simp only [lt_self_iff_false, ↓reduceDIte]
    have hvec : vec4F3 (hadamard4 z 0)
        (vec3F3 (hadamard4 z 1) (hadamard4 z 2) (hadamard4 z 3) 0)
        (vec3F3 (hadamard4 z 1) (hadamard4 z 2) (hadamard4 z 3) 1)
        (vec3F3 (hadamard4 z 1) (hadamard4 z 2) (hadamard4 z 3) 2) = hadamard4 z := by
      ext j; fin_cases j <;> simp [vec4F3, vec3F3]
    rw [hvec, hadamard4_involutive]
    by_cases hk : k.1 < m
    · simp [hk]
    · simp only [hk, ↓reduceDIte]
      by_cases hk0 : k.1 = m
      · rw [ite_eq_left hk0]; dsimp only [z]; rw [vec4F3_zero]
        exact congrArg x.1 (Fin.ext hk0.symm)
      · rw [ite_eq_right hk0]
        by_cases hk1 : k.1 = m + 1
        · rw [ite_eq_left hk1]; dsimp only [z]; rw [vec4F3_one]
          exact congrArg x.1 (Fin.ext hk1.symm)
        · rw [ite_eq_right hk1]
          by_cases hk2 : k.1 = m + 2
          · rw [ite_eq_left hk2]; dsimp only [z]; rw [vec4F3_two]
            exact congrArg x.1 (Fin.ext hk2.symm)
          · have hk_lt := k.2
            rw [ite_eq_right hk2]; dsimp only [z]; rw [vec4F3_three]
            exact congrArg x.1 (Fin.ext (by dsimp only; omega)))
  right_inv p := by
    dsimp only
    set z := vec4F3 (p.1.1 ⟨m, by omega⟩) (p.2 0) (p.2 1) (p.2 2)
    simp only [lt_self_iff_false,
      show ¬ (m + 1 < m) by omega, show ¬ (m + 2 < m) by omega, show ¬ (m + 3 < m) by omega,
      ↓reduceDIte,
      show ¬ (m + 1 = m) by omega, show ¬ (m + 2 = m) by omega, show ¬ (m + 3 = m) by omega,
      show ¬ (m + 2 = m + 1) by omega, show ¬ (m + 3 = m + 1) by omega,
      show ¬ (m + 3 = m + 2) by omega, ↓reduceIte]
    have hvec : vec4F3 (hadamard4 z 0) (hadamard4 z 1) (hadamard4 z 2) (hadamard4 z 3) =
        hadamard4 z := by
      ext j; fin_cases j <;> simp [vec4F3]
    have hinv : hadamard4 (hadamard4 z) = z := hadamard4_involutive z
    apply Prod.ext
    · ext i; dsimp only
      rw [hvec, hinv]
      by_cases hi : i.1 < m
      · simp [hi]
      · simp only [hi, ↓reduceDIte]
        have hi2 := i.2
        have hi_eq : (⟨m, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp only; omega)
        dsimp only [z]; rw [vec4F3_zero]
        exact congrArg p.1.1 hi_eq
    · ext j; dsimp only
      rw [hvec, hinv]
      fin_cases j <;> simp [z, vec3F3]
  map_add' x y := by
    apply Prod.ext
    · ext i; simp only [Submodule.coe_add, Pi.add_apply, Prod.fst_add]
      split_ifs
      · rfl
      · simp [hadamard4]; ring
    · ext j; simp only [Prod.snd_add, Pi.add_apply, Submodule.coe_add]
      fin_cases j <;> (simp [vec3F3, hadamard4]; ring)
  map_smul' c x := by
    apply Prod.ext
    · ext i; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Prod.smul_fst]
      split_ifs
      · rfl
      · simp [hadamard4]; ring
    · ext j; simp only [Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul,
        RingHom.id_apply]
      fin_cases j <;> (simp [vec3F3, hadamard4]; ring)

lemma hadamardStepZeroSumEquiv_quad (m : ℕ) (x : zeroSumSubspaceF3 (m + 4)) :
    orthFormPlusF3 (m + 1) (hadamardStepZeroSumEquiv m x).1.1 +
      orthFormPlusF3 3 (hadamardStepZeroSumEquiv m x).2 =
      orthFormPlusF3 (m + 4) x.1 := by
  let z4 : Fin 4 → ZMod 3 := vec4F3 (x.1 ⟨m, by omega⟩) (x.1 ⟨m + 1, by omega⟩)
    (x.1 ⟨m + 2, by omega⟩) (x.1 ⟨m + 3, by omega⟩)
  have h4 := orthFormPlusF3_hadamard4 z4
  rw [orthFormPlusF3_apply, orthFormPlusF3_apply, Fin.sum_univ_four, Fin.sum_univ_four] at h4
  rw [orthFormPlusF3_apply, orthFormPlusF3_apply, orthFormPlusF3_apply,
    Fin.sum_univ_castSucc, Fin.sum_univ_three, sum_fin_add_four m]
  have hpref : (∑ i : Fin m, ((hadamardStepZeroSumEquiv m x).1.1 i.castSucc) ^ 2) =
      ∑ i : Fin m, (x.1 ⟨i.1, by omega⟩) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [hadamardStepZeroSumEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.val_castSucc]
    simp [i.2]
  have hlast : (hadamardStepZeroSumEquiv m x).1.1 (Fin.last m) = hadamard4 z4 0 := by
    dsimp only [hadamardStepZeroSumEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.val_last]
    rw [dite_eq_right (fun h ↦ absurd h (lt_irrefl m))]
  rw [hpref, hlast]
  have hrhs0 : (hadamardStepZeroSumEquiv m x).2 0 = hadamard4 z4 1 := by
    simp [hadamardStepZeroSumEquiv, vec3F3, z4]
  have hrhs1 : (hadamardStepZeroSumEquiv m x).2 1 = hadamard4 z4 2 := by
    simp [hadamardStepZeroSumEquiv, vec3F3, z4]
  have hrhs2 : (hadamardStepZeroSumEquiv m x).2 2 = hadamard4 z4 3 := by
    simp [hadamardStepZeroSumEquiv, vec3F3, z4]
  rw [hrhs0, hrhs1, hrhs2]
  dsimp only [z4] at h4
  rw [vec4F3_zero, vec4F3_one, vec4F3_two, vec4F3_three] at h4
  linear_combination h4

theorem hadamardStepZeroSumEquiv_ones (m : ℕ)
    (h1 : (fun _ : Fin (m + 4) ↦ (1 : ZMod 3)) ∈ zeroSumSubspaceF3 (m + 4))
    (h2 : (fun _ : Fin (m + 1) ↦ (1 : ZMod 3)) ∈ zeroSumSubspaceF3 (m + 1)) :
    hadamardStepZeroSumEquiv m ⟨fun _ ↦ 1, h1⟩ = (⟨fun _ ↦ 1, h2⟩, 0) := by
  apply Prod.ext
  · ext i; simp only [hadamardStepZeroSumEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk]
    split_ifs
    · rfl
    · simp [hadamard4]
      linear_combination zmod3_zero
  · ext l; fin_cases l <;> simp [hadamardStepZeroSumEquiv, vec3F3, hadamard4]

/-- Underlying recursive linear equivalence for `isometryEquiv_zeroSumPlusF3_mod1`. -/
def zeroSumMod1LinearEquiv :
    (t : ℕ) → zeroSumSubspaceF3 (3 * t + 1) ≃ₗ[ZMod 3] (Fin (3 * t) → ZMod 3)
  | 0 =>
    { toFun := fun _ ↦ Fin.elim0
      invFun := fun _ ↦ 0
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by
        have h := (mem_zeroSumSubspaceF3_iff x.1).mp x.2
        rw [Fin.sum_univ_one] at h
        have hi : i = 0 := Fin.ext (by dsimp only [Fin.val_zero]; omega)
        change 0 = x.1 i
        rw [hi]; exact h.symm)
      right_inv := fun u ↦ funext fun i ↦ Fin.elim0 i
      map_add' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i
      map_smul' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i }
  | t + 1 =>
    let glue : ((Fin (3 * t) → ZMod 3) × (Fin 3 → ZMod 3)) ≃ₗ[ZMod 3]
        (Fin (3 * (t + 1)) → ZMod 3) :=
      { toFun := fun p j ↦
          if hj : j.1 < 3 * t then p.1 ⟨j.1, hj⟩ else p.2 ⟨j.1 - 3 * t, by omega⟩
        invFun := fun u ↦ (fun i ↦ u ⟨i.1, by omega⟩, fun l ↦ u ⟨3 * t + l.1, by omega⟩)
        left_inv := fun p ↦ Prod.ext
          (funext fun i ↦ by simp [i.2])
          (funext fun l ↦ by
            dsimp only
            simp only [show ¬ (3 * t + l.1 < 3 * t) by omega, ↓reduceDIte]
            exact congrArg p.2 (Fin.ext (by dsimp only; omega)))
        right_inv := fun u ↦ funext fun j ↦ by
          dsimp only; by_cases hj : j.1 < 3 * t
          · simp [hj]
          · simp only [hj, ↓reduceDIte]; exact congrArg u (Fin.ext (by dsimp only; omega))
        map_add' := fun _ _ ↦ funext fun j ↦ by dsimp only [Pi.add_apply]; split_ifs <;> rfl
        map_smul' := fun _ _ ↦ funext fun j ↦ by
          dsimp only [RingHom.id_apply, Pi.smul_apply]; split_ifs <;> rfl }
    ((hadamardStepZeroSumEquiv (3 * t)).trans
      ((zeroSumMod1LinearEquiv t).prodCongr (LinearEquiv.refl _ _))).trans glue

lemma zeroSumMod1LinearEquiv_quad (t : ℕ) (x : zeroSumSubspaceF3 (3 * t + 1)) :
    orthFormPlusF3 (3 * t) (zeroSumMod1LinearEquiv t x) = orthFormPlusF3 (3 * t + 1) x.1 := by
  induction t with
  | zero =>
    have hx0 : x.1 0 = 0 := by
      have h := (mem_zeroSumSubspaceF3_iff x.1).mp x.2
      rwa [Fin.sum_univ_one] at h
    rw [orthFormPlusF3_apply, orthFormPlusF3_apply, Fin.sum_univ_zero, Fin.sum_univ_one,
      hx0, _root_.sq, mul_zero]
  | succ t ih =>
    let step := hadamardStepZeroSumEquiv (3 * t)
    have hglue : ∀ (a : Fin (3 * t) → ZMod 3) (b : Fin 3 → ZMod 3),
        orthFormPlusF3 (3 * (t + 1))
          (fun j : Fin (3 * (t + 1)) ↦
            if hj : j.1 < 3 * t then a ⟨j.1, hj⟩ else b ⟨j.1 - 3 * t, by omega⟩) =
          orthFormPlusF3 (3 * t) a + orthFormPlusF3 3 b := fun a b ↦ by
      rw [orthFormPlusF3_apply, orthFormPlusF3_apply, orthFormPlusF3_apply]
      change -(∑ j : Fin (3 * t + 3), _) = _
      rw [Fin.sum_univ_add]
      have h1 : (∑ i : Fin (3 * t),
          (if hj : (Fin.castAdd 3 i).1 < 3 * t then a ⟨(Fin.castAdd 3 i).1, hj⟩
            else b ⟨(Fin.castAdd 3 i).1 - 3 * t, by omega⟩) ^ 2) =
          ∑ i : Fin (3 * t), a i ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
      have h2 : (∑ l : Fin 3,
          (if hj : (Fin.natAdd (3 * t) l).1 < 3 * t then a ⟨(Fin.natAdd (3 * t) l).1, hj⟩
            else b ⟨(Fin.natAdd (3 * t) l).1 - 3 * t, by omega⟩) ^ 2) =
          ∑ l : Fin 3, b l ^ 2 :=
        Finset.sum_congr rfl fun l _ ↦ by
          simp only [Fin.val_natAdd, show ¬ (3 * t + l.1 < 3 * t) by omega, ↓reduceDIte]
          congr 2; ext; dsimp only; omega
      rw [h1, h2, neg_add]
    dsimp only [zeroSumMod1LinearEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      Prod.map_apply, LinearEquiv.refl_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hglue, ih (step x).1]
    exact hadamardStepZeroSumEquiv_quad (3 * t) x

/-- Explicit Hadamard isometry between `(orthFormPlusF3 (3 * t + 1)).restrict
(zeroSumSubspaceF3 (3 * t + 1))` and `orthFormPlusF3 (3 * t)`. -/
noncomputable def isometryEquiv_zeroSumPlusF3_mod1 (t : ℕ) :
    ((orthFormPlusF3 (3 * t + 1)).restrict (zeroSumSubspaceF3 (3 * t + 1))).IsometryEquiv
      (orthFormPlusF3 (3 * t)) where
  toLinearEquiv := zeroSumMod1LinearEquiv t
  map_app' := zeroSumMod1LinearEquiv_quad t

/-- Underlying recursive linear equivalence for `isometryEquiv_zeroSumPlusF3_mod2`. -/
def zeroSumMod2LinearEquiv :
    (t : ℕ) → zeroSumSubspaceF3 (3 * t + 2) ≃ₗ[ZMod 3] (Fin (3 * t + 1) → ZMod 3)
  | 0 =>
    { toFun := fun x _ ↦ x.1 0
      invFun := fun u ↦ ⟨fun i ↦ if i.1 = 0 then u 0 else -u 0, by
        rw [mem_zeroSumSubspaceF3_iff, Fin.sum_univ_two]; simp⟩
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by
        have hx := (mem_zeroSumSubspaceF3_iff x.1).mp x.2
        rw [Fin.sum_univ_two] at hx
        fin_cases i
        · rfl
        · change -x.1 0 = x.1 1
          exact (eq_neg_of_add_eq_zero_right hx).symm)
      right_inv := fun u ↦ funext fun i ↦ by
        have hi : i = 0 := Fin.ext (by dsimp only [Fin.val_zero]; omega)
        rw [hi]; rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  | t + 1 =>
    let glue : ((Fin (3 * t + 1) → ZMod 3) × (Fin 3 → ZMod 3)) ≃ₗ[ZMod 3]
        (Fin (3 * (t + 1) + 1) → ZMod 3) :=
      { toFun := fun p j ↦
          if hj : j.1 < 3 then p.2 ⟨j.1, hj⟩ else p.1 ⟨j.1 - 3, by omega⟩
        invFun := fun u ↦ (fun i ↦ u ⟨i.1 + 3, by omega⟩, fun l ↦ u ⟨l.1, by omega⟩)
        left_inv := fun p ↦ Prod.ext
          (funext fun i ↦ by
            dsimp only; simp only [show ¬ (i.1 + 3 < 3) by omega, ↓reduceDIte]
            exact congrArg p.1 (Fin.ext (by dsimp only; omega)))
          (funext fun l ↦ by simp [l.2])
        right_inv := fun u ↦ funext fun j ↦ by
          dsimp only; by_cases hj : j.1 < 3
          · simp [hj]
          · simp only [hj, ↓reduceDIte]; exact congrArg u (Fin.ext (by dsimp only; omega))
        map_add' := fun _ _ ↦ funext fun j ↦ by dsimp only [Pi.add_apply]; split_ifs <;> rfl
        map_smul' := fun _ _ ↦ funext fun j ↦ by
          dsimp only [RingHom.id_apply, Pi.smul_apply]; split_ifs <;> rfl }
    ((hadamardStepZeroSumEquiv (3 * t + 1)).trans
      ((zeroSumMod2LinearEquiv t).prodCongr (LinearEquiv.refl _ _))).trans glue

lemma zeroSumMod2LinearEquiv_quad (t : ℕ) (x : zeroSumSubspaceF3 (3 * t + 2)) :
    orthFormMinusF3 (3 * t + 1) (zeroSumMod2LinearEquiv t x) = orthFormPlusF3 (3 * t + 2) x.1 := by
  induction t with
  | zero =>
    have hx := (mem_zeroSumSubspaceF3_iff x.1).mp x.2
    rw [Fin.sum_univ_two] at hx
    have hx1 : x.1 1 = -x.1 0 := eq_neg_of_add_eq_zero_right hx
    rw [orthFormMinusF3_apply, orthFormPlusF3_apply, Fin.sum_univ_one, Fin.sum_univ_two, hx1]
    have hneg1 : (-1 : ZMod 3) = 2 := by decide
    simp only [zeroSumMod2LinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.val_zero, zero_add, ↓reduceIte, hneg1]
    ring
  | succ t ih =>
    let step := hadamardStepZeroSumEquiv (3 * t + 1)
    let fc := finCongr (by omega : 3 + (3 * t + 1) = 3 * (t + 1) + 1)
    have hglue : ∀ (a : Fin (3 * t + 1) → ZMod 3) (b : Fin 3 → ZMod 3),
        orthFormMinusF3 (3 * (t + 1) + 1)
          (fun j : Fin (3 * (t + 1) + 1) ↦
            if hj : j.1 < 3 then b ⟨j.1, hj⟩ else a ⟨j.1 - 3, by omega⟩) =
          orthFormMinusF3 (3 * t + 1) a + orthFormPlusF3 3 b := fun a b ↦ by
      rw [orthFormMinusF3_apply, orthFormMinusF3_apply, orthFormPlusF3_apply,
        ← fc.sum_comp, Fin.sum_univ_add]
      have h1 : (∑ l : Fin 3,
          (if (fc (Fin.castAdd (3 * t + 1) l)).1 + 1 = 3 * (t + 1) + 1 then (-1 : ZMod 3) else 1) *
            (if hj : (fc (Fin.castAdd (3 * t + 1) l)).1 < 3 then
                b ⟨(fc (Fin.castAdd (3 * t + 1) l)).1, hj⟩
              else a ⟨(fc (Fin.castAdd (3 * t + 1) l)).1 - 3, by omega⟩) ^ 2) =
          ∑ l : Fin 3, b l ^ 2 :=
        Finset.sum_congr rfl fun l _ ↦ by
          simp only [fc, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
          rw [ite_eq_right (by omega), dite_eq_left l.2, one_mul]
      have h2 : (∑ i : Fin (3 * t + 1),
          (if (fc (Fin.natAdd 3 i)).1 + 1 = 3 * (t + 1) + 1 then (-1 : ZMod 3) else 1) *
            (if hj : (fc (Fin.natAdd 3 i)).1 < 3 then b ⟨(fc (Fin.natAdd 3 i)).1, hj⟩
              else a ⟨(fc (Fin.natAdd 3 i)).1 - 3, by omega⟩) ^ 2) =
          ∑ i : Fin (3 * t + 1),
            (if i.1 + 1 = 3 * t + 1 then (-1 : ZMod 3) else 1) * a i ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp only [fc, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
          rw [dite_eq_right (fun h ↦ absurd h (by omega))]
          have hidx : (⟨3 + i.1 - 3, by omega⟩ : Fin (3 * t + 1)) = i :=
            Fin.ext (by dsimp only; omega)
          rw [hidx]; split_ifs <;> first | rfl | omega
      rw [h1, h2, add_comm, neg_add]
    dsimp only [zeroSumMod2LinearEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      Prod.map_apply, LinearEquiv.refl_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hglue, ih (step x).1]
    exact hadamardStepZeroSumEquiv_quad (3 * t + 1) x

/-- Explicit Hadamard isometry between `(orthFormPlusF3 (3 * t + 2)).restrict
(zeroSumSubspaceF3 (3 * t + 2))` and `orthFormMinusF3 (3 * t + 1)`. -/
noncomputable def isometryEquiv_zeroSumPlusF3_mod2 (t : ℕ) :
    ((orthFormPlusF3 (3 * t + 2)).restrict (zeroSumSubspaceF3 (3 * t + 2))).IsometryEquiv
      (orthFormMinusF3 (3 * t + 1)) where
  toLinearEquiv := zeroSumMod2LinearEquiv t
  map_app' := zeroSumMod2LinearEquiv_quad t

/-- Difference vector `w_i - w_j` inside `zeroSumSubspaceF3 N` (`Q = 1` under `orthFormPlusF3 N`
when `i ≠ j`). -/
@[expose] def diffZeroSumF3 {N : ℕ} (i j : Fin N) : zeroSumSubspaceF3 N :=
  ⟨Pi.single i 1 - Pi.single j 1, by
    rw [mem_zeroSumSubspaceF3_iff, Pi.sub_def, Finset.sum_sub_distrib,
      sum_pi_single_apply, sum_pi_single_apply, sub_self]⟩

@[simp, grind =] theorem diffZeroSumF3_apply {N : ℕ} (i j : Fin N) (k : Fin N) :
    (diffZeroSumF3 i j).1 k =
      (Pi.single i 1 : Fin N → ZMod 3) k - (Pi.single j 1 : Fin N → ZMod 3) k := rfl

lemma orthFormPlusF3_diffZeroSumF3 {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    ((orthFormPlusF3 N).restrict (zeroSumSubspaceF3 N)) (diffZeroSumF3 i j) = 1 := by
  change orthFormPlusF3 N (diffZeroSumF3 i j).1 = 1
  rw [orthFormPlusF3_apply]
  have hterm : ∀ k : Fin N, ((diffZeroSumF3 i j).1 k) ^ 2 =
      (if k = i then (1 : ZMod 3) else 0) + (if k = j then 1 else 0) := fun k ↦ by
    rw [diffZeroSumF3_apply]
    simp only [Pi.single_apply]
    by_cases hki : k = i
    · subst k; rw [ite_eq_left rfl, ite_eq_right hij]; decide
    · by_cases hkj : k = j
      · subst k; rw [ite_eq_right hij.symm, ite_eq_left rfl]; decide
      · rw [ite_eq_right hki, ite_eq_right hkj]; decide
  simp_rw [hterm, Finset.sum_add_distrib]
  have hi_sum : (∑ k : Fin N, if k = i then (1 : ZMod 3) else 0) = 1 := by simp
  have hj_sum : (∑ k : Fin N, if k = j then (1 : ZMod 3) else 0) = 1 := by simp
  rw [hi_sum, hj_sum]; decide

/-- Coordinate-permutation representation of `Equiv.Perm (Fin N)` on `zeroSumSubspaceF3 N`
preserving `(orthFormPlusF3 N).restrict (zeroSumSubspaceF3 N)`. -/
@[expose] def zeroSumPlusF3PermHom (N : ℕ) :
    Equiv.Perm (Fin N) →*
      TauCeti.QuadraticMap.orthogonalGroup
        ((orthFormPlusF3 N).restrict (zeroSumSubspaceF3 N)) where
  toFun τ :=
    ⟨{ toFun := fun x ↦ ⟨permCoordEquiv (ZMod 3) N τ x.1, by
          rw [mem_zeroSumSubspaceF3_iff, sum_permCoordEquiv]
          exact (mem_zeroSumSubspaceF3_iff x.1).mp x.2⟩
       invFun := fun x ↦ ⟨permCoordEquiv (ZMod 3) N τ⁻¹ x.1, by
          rw [mem_zeroSumSubspaceF3_iff, sum_permCoordEquiv]
          exact (mem_zeroSumSubspaceF3_iff x.1).mp x.2⟩
       left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by simp)
       right_inv := fun x ↦ Subtype.ext (funext fun i ↦ by simp)
       map_add' := fun _ _ ↦ Subtype.ext rfl
       map_smul' := fun _ _ ↦ Subtype.ext rfl },
     TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr fun x ↦ by
       change orthFormPlusF3 N (permCoordEquiv (ZMod 3) N τ x.1) = orthFormPlusF3 N x.1
       rw [orthFormPlusF3_apply, orthFormPlusF3_apply]
       congr 1; exact Equiv.sum_comp τ⁻¹ (fun i ↦ x.1 i ^ 2)⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun x ↦ Subtype.ext (funext fun i ↦ by simp))
  map_mul' _ _ := Subtype.ext (LinearEquiv.ext fun x ↦ Subtype.ext (funext fun i ↦ by simp))

@[simp, grind =] theorem zeroSumPlusF3PermHom_apply {N : ℕ} (τ : Equiv.Perm (Fin N))
    (x : zeroSumSubspaceF3 N) (i : Fin N) :
    ((zeroSumPlusF3PermHom N τ).1 x).1 i = x.1 (τ⁻¹ i) := rfl

lemma zeroSumPlusF3PermHom_swap (N : ℕ) {i j : Fin N} (hij : i ≠ j) :
    zeroSumPlusF3PermHom N (Equiv.swap i j) =
      orthReflectionF3 ((orthFormPlusF3 N).restrict (zeroSumSubspaceF3 N)) (π := 1)
        (diffZeroSumF3 i j) (orthFormPlusF3_diffZeroSumF3 hij) := by
  refine Subtype.ext (LinearEquiv.ext fun x ↦ Subtype.ext (funext fun k ↦ ?_))
  have hval := congrArg (fun y : zeroSumSubspaceF3 N ↦ y.1 k)
    (orthReflectionF3_apply ((orthFormPlusF3 N).restrict (zeroSumSubspaceF3 N)) (π := 1)
      (diffZeroSumF3 i j) (orthFormPlusF3_diffZeroSumF3 hij) x)
  rw [hval]
  have hpol : ((orthFormPlusF3 N).restrict (zeroSumSubspaceF3 N)).polarBilin
      (diffZeroSumF3 i j) x = x.1 i - x.1 j := by
    change (orthFormPlusF3 N).polarBilin (diffZeroSumF3 i j).1 x.1 = _
    rw [orthFormPlusF3_polarBilin_apply]
    simp_rw [diffZeroSumF3_apply, sub_mul, Finset.sum_sub_distrib]
    congr 1 <;> [rw [Finset.sum_eq_single i]; rw [Finset.sum_eq_single j]] <;>
      simp (config := { contextual := true })
  rw [hpol]
  simp only [zeroSumPlusF3PermHom_apply, Equiv.swap_inv, Units.val_one, one_mul,
    Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    diffZeroSumF3_apply]
  by_cases hki : k = i
  · subst k; simp [hij]
  · by_cases hkj : k = j
    · subst k
      simp only [Equiv.swap_apply_right, Pi.single_apply, ite_eq_right hij.symm, ↓reduceIte]
      ring
    · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]

/-- Hyperplane `W' = ker ((orthFormMinusF3 (3 * t + 2)).polarBilin · 1)`
(`main.tex:274`, `n = 3 * t + 1 ≡ 1 [MOD 3]`). -/
def geomOrthF3Mod1Subspace (t : ℕ) : Submodule (ZMod 3) (Fin (3 * t + 2) → ZMod 3) :=
  LinearMap.ker ((orthFormMinusF3 (3 * t + 2)).polarBilin.flip (fun _ ↦ 1))

/-- Radical generator `v = w_1 + ... + w_{3t+2}` inside `geomOrthF3Mod1Subspace t`. -/
def onesMod1SubF3 (t : ℕ) : geomOrthF3Mod1Subspace t :=
  ⟨fun _ ↦ 1, by
    change (orthFormMinusF3 (3 * t + 2)).polarBilin (fun _ ↦ 1) (fun _ ↦ 1) = 0
    rw [orthFormMinusF3_polarBilin_apply, Fin.sum_univ_castSucc]
    have hpref : (∑ i : Fin (3 * t + 1),
        (if i.castSucc.1 + 1 = 3 * t + 2 then (-1 : ZMod 3) else 1) * 1 * 1) =
        ∑ _ : Fin (3 * t + 1), (1 : ZMod 3) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [ite_eq_right (by dsimp only [Fin.val_castSucc]; omega), mul_one, mul_one]
    rw [hpref, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    simp [Fin.val_last, Nat.cast_add, Nat.cast_mul, zmod3_zero]⟩

/-- Quotient orthogonal space `V = W' ⧸ ⟨w_1 + ... + w_{3t+2}⟩` (`main.tex:274`,
`n = 3 * t + 1`). -/
abbrev GeomOrthF3Mod1Quot (t : ℕ) : Type :=
  geomOrthF3Mod1Subspace t ⧸ Submodule.span (ZMod 3) {onesMod1SubF3 t}

/-- Coset representative projection `geomOrthF3Mod1Subspace t →ₗ zeroSumSubspaceF3 (3 * t + 1)`. -/
def geomOrthF3Mod1Proj (t : ℕ) :
    geomOrthF3Mod1Subspace t →ₗ[ZMod 3] zeroSumSubspaceF3 (3 * t + 1) where
  toFun x := ⟨fun i ↦ x.1 i.castSucc - x.1 (Fin.last (3 * t + 1)), by
    rw [mem_zeroSumSubspaceF3_iff, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hx : (orthFormMinusF3 (3 * t + 2)).polarBilin x.1 (fun _ ↦ 1) = 0 := x.2
    rw [orthFormMinusF3_polarBilin_apply, Fin.sum_univ_castSucc] at hx
    have hpref : (∑ i : Fin (3 * t + 1),
        (if i.castSucc.1 + 1 = 3 * t + 2 then (-1 : ZMod 3) else 1) * x.1 i.castSucc * 1) =
        ∑ i : Fin (3 * t + 1), x.1 i.castSucc :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [ite_eq_right (by dsimp only [Fin.val_castSucc]; omega), one_mul, mul_one]
    rw [hpref] at hx
    simp only [Fin.val_last, ↓reduceIte, neg_mul, one_mul, mul_one] at hx
    have hcast : ((3 * t + 1 : ℕ) : ZMod 3) = 1 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, zmod3_zero, zero_mul, zero_add, Nat.cast_one]
    rw [hcast, one_mul]; linear_combination hx⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ by simp only [Submodule.coe_add, Pi.add_apply]; ring)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)

/-- Zero-padding section `zeroSumSubspaceF3 (3 * t + 1) →ₗ geomOrthF3Mod1Subspace t`. -/
def geomOrthF3Mod1Sect (t : ℕ) :
    zeroSumSubspaceF3 (3 * t + 1) →ₗ[ZMod 3] geomOrthF3Mod1Subspace t where
  toFun u :=
    let su : Fin (3 * t + 2) → ZMod 3 := @Fin.snoc (3 * t + 1) (fun _ ↦ ZMod 3) u.1 0
    ⟨su, by
      change (orthFormMinusF3 (3 * t + 2)).polarBilin su (fun _ ↦ 1) = 0
      rw [orthFormMinusF3_polarBilin_apply, Fin.sum_univ_castSucc]
      have hpref : (∑ i : Fin (3 * t + 1),
          (if i.castSucc.1 + 1 = 3 * t + 2 then (-1 : ZMod 3) else 1) * su i.castSucc * 1) =
          ∑ i : Fin (3 * t + 1), u.1 i :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [ite_eq_right (by dsimp only [Fin.val_castSucc]; omega), one_mul, mul_one]
          dsimp only [su]; rw [Fin.snoc_castSucc (α := fun _ ↦ ZMod 3)]
      have hlast : su (Fin.last (3 * t + 1)) = 0 := by
        dsimp only [su]; rw [Fin.snoc_last (α := fun _ ↦ ZMod 3)]
      rw [hpref, (mem_zeroSumSubspaceF3_iff u.1).mp u.2, hlast]; simp⟩
  map_add' u v := Subtype.ext (funext fun i ↦ by
    simp only [Submodule.coe_add, Pi.add_apply]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
      simp [Fin.snoc_last (α := fun _ ↦ ZMod 3), Fin.snoc_castSucc (α := fun _ ↦ ZMod 3)])
  map_smul' c u := Subtype.ext (funext fun i ↦ by
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
      simp [Fin.snoc_last (α := fun _ ↦ ZMod 3), Fin.snoc_castSucc (α := fun _ ↦ ZMod 3)])

/-- Canonical linear equivalence `GeomOrthF3Mod1Quot t ≃ₗ[ZMod 3] zeroSumSubspaceF3 (3 * t + 1)`. -/
def geomOrthF3Mod1ModelEquiv (t : ℕ) :
    GeomOrthF3Mod1Quot t ≃ₗ[ZMod 3] zeroSumSubspaceF3 (3 * t + 1) :=
  quotLinearEquivOfProj _ (geomOrthF3Mod1Proj t) (geomOrthF3Mod1Sect t)
    (by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      ext i; exact sub_self 1)
    (fun u ↦ Subtype.ext (funext fun i ↦ by
      dsimp only [geomOrthF3Mod1Proj, geomOrthF3Mod1Sect, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Fin.snoc_last (α := fun _ ↦ ZMod 3), Fin.snoc_castSucc (α := fun _ ↦ ZMod 3), sub_zero]))
    (fun x ↦ by
      rw [Submodule.mem_span_singleton]
      refine ⟨-x.1 (Fin.last (3 * t + 1)), Subtype.ext (funext fun i ↦ ?_)⟩
      simp only [Submodule.coe_smul, Submodule.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        onesMod1SubF3, mul_one, geomOrthF3Mod1Sect, geomOrthF3Mod1Proj, LinearMap.coe_mk,
        AddHom.coe_mk]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last (α := fun _ ↦ ZMod 3), zero_sub]
      · rw [Fin.snoc_castSucc (α := fun _ ↦ ZMod 3)]; ring)

/-- Induced quadratic form on `GeomOrthF3Mod1Quot t` (`main.tex:274`). -/
noncomputable def geomOrthF3Mod1QuotForm (t : ℕ) : QuadraticForm (ZMod 3) (GeomOrthF3Mod1Quot t) :=
  ((orthFormPlusF3 (3 * t + 1)).restrict (zeroSumSubspaceF3 (3 * t + 1))).comp
    (geomOrthF3Mod1ModelEquiv t).toLinearMap

@[simp] theorem geomOrthF3Mod1QuotForm_mk (t : ℕ) (x : geomOrthF3Mod1Subspace t) :
    geomOrthF3Mod1QuotForm t (Submodule.Quotient.mk x) = orthFormMinusF3 (3 * t + 2) x.1 := by
  change orthFormPlusF3 (3 * t + 1) (geomOrthF3Mod1Proj t x).1 = _
  rw [orthFormPlusF3_apply]
  conv_rhs => rw [orthFormMinusF3_apply, Fin.sum_univ_castSucc]
  have hx : (orthFormMinusF3 (3 * t + 2)).polarBilin x.1 (fun _ ↦ 1) = 0 := x.2
  rw [orthFormMinusF3_polarBilin_apply, Fin.sum_univ_castSucc] at hx
  have hpref_pol : (∑ i : Fin (3 * t + 1),
      (if i.castSucc.1 + 1 = 3 * t + 2 then (-1 : ZMod 3) else 1) * x.1 i.castSucc * 1) =
      ∑ i : Fin (3 * t + 1), x.1 i.castSucc :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [ite_eq_right (by dsimp only [Fin.val_castSucc]; omega), one_mul, mul_one]
  rw [hpref_pol] at hx
  simp only [Fin.val_last, ↓reduceIte, neg_mul, one_mul, mul_one] at hx
  have hsum_eq : ∑ i : Fin (3 * t + 1), x.1 i.castSucc = x.1 (Fin.last (3 * t + 1)) := by
    linear_combination hx
  have hpref_sq : (∑ i : Fin (3 * t + 1),
      (if i.castSucc.1 + 1 = 3 * t + 2 then (-1 : ZMod 3) else 1) * x.1 i.castSucc ^ 2) =
      ∑ i : Fin (3 * t + 1), x.1 i.castSucc ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [ite_eq_right (by dsimp only [Fin.val_castSucc]; omega), one_mul]
  rw [hpref_sq]; simp only [Fin.val_last, ↓reduceIte, neg_mul, one_mul]
  dsimp only [geomOrthF3Mod1Proj, LinearMap.coe_mk, AddHom.coe_mk]
  set s := x.1 (Fin.last (3 * t + 1))
  have hexp : ∀ i : Fin (3 * t + 1),
      (x.1 i.castSucc - s) ^ 2 = x.1 i.castSucc ^ 2 - (2 * s) * x.1 i.castSucc + s ^ 2 :=
    fun _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, zmod3_zero, zero_mul, zero_add, Nat.cast_one,
    one_mul]
  ring

/-- Explicit isometry `(geomOrthF3Mod1QuotForm t).IsometryEquiv (orthFormPlusF3 (3 * t))`
(`main.tex:275–286`). -/
noncomputable def isometryEquiv_geomOrthF3Mod1Quot (t : ℕ) :
    (geomOrthF3Mod1QuotForm t).IsometryEquiv (orthFormPlusF3 (3 * t)) :=
  ({ toLinearEquiv := geomOrthF3Mod1ModelEquiv t
     map_app' := fun _ ↦ rfl } :
    (geomOrthF3Mod1QuotForm t).IsometryEquiv
      ((orthFormPlusF3 (3 * t + 1)).restrict (zeroSumSubspaceF3 (3 * t + 1)))).trans
    (isometryEquiv_zeroSumPlusF3_mod1 t)

/-- **Subsection 5.3 (`n ≡ 1 [MOD 3]`, `t ≥ 2`, `n = 3 * t + 1 ≥ 7`, `main.tex:274–286, 300`)**:
faithful reflection-preserving embedding of `Equiv.Perm (Fin (3 * t + 1))` into
`orthReflectionGroupF3 (orthFormPlusF3 (3 * t)) 1`. -/
noncomputable def geomOrthF3Mod1PlusEmbed (t : ℕ) :
    Equiv.Perm (Fin (3 * t + 1)) →* orthReflectionGroupF3 (orthFormPlusF3 (3 * t)) 1 :=
  liftAndTransportOrthF3 (isometryEquiv_zeroSumPlusF3_mod1 t) (zeroSumPlusF3PermHom (3 * t + 1))
    (fun hij ↦ ⟨_, _, zeroSumPlusF3PermHom_swap (3 * t + 1) hij⟩)

theorem geomOrthF3Mod1PlusEmbed_isSwap_mem (t : ℕ) {τ : Equiv.Perm (Fin (3 * t + 1))}
    (hτ : τ.IsSwap) :
    geomOrthF3Mod1PlusEmbed t τ ∈ orthReflectionGenSetF3 (orthFormPlusF3 (3 * t)) 1 := by
  dsimp only [geomOrthF3Mod1PlusEmbed]
  exact liftAndTransportOrthF3_isSwap_mem
    (fun hij ↦ ⟨_, _, zeroSumPlusF3PermHom_swap (3 * t + 1) hij⟩) hτ

/-- Projectivized Section 5.3 embedding `Equiv.Perm (Fin (3 * t + 1)) →* PO_{3t}^{+,+}(3)`
(`main.tex:300`). -/
noncomputable def geomProjOrthF3Mod1PlusEmbed (t : ℕ) :
    Equiv.Perm (Fin (3 * t + 1)) →* projOrthGroupF3 (orthFormPlusF3 (3 * t)) 1 :=
  (QuotientGroup.mk' _).comp (geomOrthF3Mod1PlusEmbed t)

theorem geomProjOrthF3Mod1PlusEmbed_isSwap_mem (t : ℕ) {τ : Equiv.Perm (Fin (3 * t + 1))}
    (hτ : τ.IsSwap) :
    geomProjOrthF3Mod1PlusEmbed t τ ∈ projOrthReflectionSetF3 (orthFormPlusF3 (3 * t)) 1 := by
  rw [projOrthReflectionSetF3_def]
  exact ⟨geomOrthF3Mod1PlusEmbed t τ, geomOrthF3Mod1PlusEmbed_isSwap_mem t hτ, rfl⟩

theorem geomProjOrthF3Mod1PlusEmbed_injective {t : ℕ} (ht : 2 ≤ t) :
    Function.Injective (geomProjOrthF3Mod1PlusEmbed t) := by
  refine injective_of_perm_five_le_swap_ne (by omega) _ ?_
  refine quotient_center_swap_ne_of_swap_ne (by omega) _ ?_
  dsimp only [geomOrthF3Mod1PlusEmbed]
  refine liftAndTransportOrthF3_swap_ne (by omega)
    (fun hij ↦ ⟨_, _, zeroSumPlusF3PermHom_swap (3 * t + 1) hij⟩) fun heq ↦ ?_
  let i₀ : Fin (3 * t + 1) := ⟨0, by omega⟩
  let i₁ : Fin (3 * t + 1) := ⟨1, by omega⟩
  let i₂ : Fin (3 * t + 1) := ⟨2, by omega⟩
  let i₃ : Fin (3 * t + 1) := ⟨3, by omega⟩
  have h03 : i₀ ≠ i₃ := Fin.ne_of_val_ne (by dsimp only [i₀, i₃]; omega)
  have h10 : i₁ ≠ i₀ := Fin.ne_of_val_ne (by dsimp only [i₁, i₀]; omega)
  have h12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by dsimp only [i₁, i₂]; omega)
  have h13 : i₁ ≠ i₃ := Fin.ne_of_val_ne (by dsimp only [i₁, i₃]; omega)
  have happ := congrArg (fun g : TauCeti.QuadraticMap.orthogonalGroup _ ↦
    (g.1 (diffZeroSumF3 i₀ i₃)).1 i₁) heq
  simp only [zeroSumPlusF3PermHom_apply, Equiv.swap_inv, diffZeroSumF3_apply] at happ
  rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h10 h12] at happ
  simp only [Pi.single_apply, h10, h13, ↓reduceIte, sub_zero] at happ
  exact one_ne_zero happ

theorem geomOrthF3Mod1PlusEmbed_injective {t : ℕ} (ht : 2 ≤ t) :
    Function.Injective (geomOrthF3Mod1PlusEmbed t) :=
  Function.Injective.of_comp (f := QuotientGroup.mk' _) (geomProjOrthF3Mod1PlusEmbed_injective ht)

/-- **Subsection 5.3 (`n ≡ 2 [MOD 3]`, `n = 3 * t + 2 ≥ 5`)**:
homomorphism into `orthReflectionGroupF3 (orthFormMinusF3 (3 * t + 1)) 1`. -/
noncomputable def geomOrthF3Mod2MinusEmbed (t : ℕ) :
    Equiv.Perm (Fin (3 * t + 2)) →* orthReflectionGroupF3 (orthFormMinusF3 (3 * t + 1)) 1 :=
  liftAndTransportOrthF3 (isometryEquiv_zeroSumPlusF3_mod2 t) (zeroSumPlusF3PermHom (3 * t + 2))
    (fun hij ↦ ⟨_, _, zeroSumPlusF3PermHom_swap (3 * t + 2) hij⟩)

/-- Projectivized embedding `Equiv.Perm (Fin (3 * t + 2)) →* PO_{3t+1}^{-,+}(3)`. -/
noncomputable def geomProjOrthF3Mod2MinusEmbed (t : ℕ) :
    Equiv.Perm (Fin (3 * t + 2)) →* projOrthGroupF3 (orthFormMinusF3 (3 * t + 1)) 1 :=
  (QuotientGroup.mk' _).comp (geomOrthF3Mod2MinusEmbed t)

theorem geomProjOrthF3Mod2MinusEmbed_isSwap_mem (t : ℕ) {τ : Equiv.Perm (Fin (3 * t + 2))}
    (hτ : τ.IsSwap) :
    geomProjOrthF3Mod2MinusEmbed t τ ∈ projOrthReflectionSetF3 (orthFormMinusF3 (3 * t + 1)) 1 := by
  rw [projOrthReflectionSetF3_def]
  refine ⟨geomOrthF3Mod2MinusEmbed t τ, ?_, rfl⟩
  dsimp only [geomOrthF3Mod2MinusEmbed]
  exact liftAndTransportOrthF3_isSwap_mem
    (fun hij ↦ ⟨_, _, zeroSumPlusF3PermHom_swap (3 * t + 2) hij⟩) hτ

theorem geomProjOrthF3Mod2MinusEmbed_injective {t : ℕ} (ht : 1 ≤ t) :
    Function.Injective (geomProjOrthF3Mod2MinusEmbed t) := by
  refine injective_of_perm_five_le_swap_ne (by omega) _ ?_
  refine quotient_center_swap_ne_of_swap_ne (by omega) _ ?_
  dsimp only [geomOrthF3Mod2MinusEmbed]
  refine liftAndTransportOrthF3_swap_ne (by omega)
    (fun hij ↦ ⟨_, _, zeroSumPlusF3PermHom_swap (3 * t + 2) hij⟩) fun heq ↦ ?_
  let i₀ : Fin (3 * t + 2) := ⟨0, by omega⟩
  let i₁ : Fin (3 * t + 2) := ⟨1, by omega⟩
  let i₂ : Fin (3 * t + 2) := ⟨2, by omega⟩
  let i₃ : Fin (3 * t + 2) := ⟨3, by omega⟩
  have h03 : i₀ ≠ i₃ := Fin.ne_of_val_ne (by dsimp only [i₀, i₃]; omega)
  have h10 : i₁ ≠ i₀ := Fin.ne_of_val_ne (by dsimp only [i₁, i₀]; omega)
  have h12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by dsimp only [i₁, i₂]; omega)
  have h13 : i₁ ≠ i₃ := Fin.ne_of_val_ne (by dsimp only [i₁, i₃]; omega)
  have happ := congrArg (fun g : TauCeti.QuadraticMap.orthogonalGroup _ ↦
    (g.1 (diffZeroSumF3 i₀ i₃)).1 i₁) heq
  simp only [zeroSumPlusF3PermHom_apply, Equiv.swap_inv, diffZeroSumF3_apply] at happ
  rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h10 h12] at happ
  simp only [Pi.single_apply, h10, h13, ↓reduceIte, sub_zero] at happ
  exact one_ne_zero happ

theorem geomOrthF3Mod2MinusEmbed_injective {t : ℕ} (ht : 1 ≤ t) :
    Function.Injective (geomOrthF3Mod2MinusEmbed t) :=
  Function.Injective.of_comp (f := QuotientGroup.mk' _) (geomProjOrthF3Mod2MinusEmbed_injective ht)

end OrthogonalF3Mod12

end Papers.arxiv_2203_10801
