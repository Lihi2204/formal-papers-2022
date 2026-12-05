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

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2209_09514.HeisenbergTensor
public import Papers.arxiv_2209_09514.NilpotentDerivedOne
public import Papers.arxiv_2209_09514.NonabelianTensorProps
public import Papers.arxiv_2209_09514.OddHeisenbergTensor
public import Papers.arxiv_2209_09514.SquareSubmodule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Schur Multiplier Superdimensions and Main Dimension Bound for Nilpotent Lie Superalgebras

This module formalizes the Schur multiplier superdimension formulas for Heisenberg Lie
superalgebras (Theorems 2.1 and 2.2) and the sharp upper bound with equality characterization on
the dimension of the non-abelian tensor square of finite-dimensional non-abelian nilpotent Lie
superalgebras (Main Theorem 4.6) from Padhan, Hasan, and Pradhan, *On the dimension of non-abelian
tensor square of Lie superalgebras* (`arXiv:2209.09514v1`), under standard Lean axioms, together
with intended-domain non-vacuity and sharpness witnesses.

## Main declarations

- `Papers.arxiv_2209_09514.hasSuperdim_schurMultiplier_evenHeisenberg_of_two_le`,
  `Papers.arxiv_2209_09514.hasSuperdim_schurMultiplier_evenHeisenbergOneZero`,
  `Papers.arxiv_2209_09514.hasSuperdim_schurMultiplier_evenHeisenbergZeroOne`:
  superdimension `(2 * m ^ 2 - m + n * (n + 1) / 2 - 1 | 2 * m * n)` for `2 ≤ m + n`, `(2 | 0)` for
  `H(1, 0)`, and `(0 | 0)` for `H(0, 1)` when `(3 : F) ≠ 0` (Theorem 2.1).
- `Papers.arxiv_2209_09514.hasSuperdim_schurMultiplier_oddHeisenberg_of_two_le`,
  `Papers.arxiv_2209_09514.hasSuperdim_schurMultiplier_oddHeisenbergOne`:
  superdimension `(m ^ 2 | m ^ 2 - 1)` for `2 ≤ m` and `(1 | 1)` for `H_1` (Theorem 2.2).
- `Papers.arxiv_2209_09514.finrank_nonabelianTensorSquare_le_of_isNilpotent`:
  for any `(k | l)`-dimensional non-abelian nilpotent Lie superalgebra `(L, ℒ)` over a field `F`
  with `(2 : F) ≠ 0` and `(3 : F) ≠ 0` whose derived subalgebra `[L, L]` has superdimension
  `(r | s)`, `dim (L ⊗ L) ≤ (k + l - (r + s)) * (k + l - 1) + 2` (Main Theorem 4.6, bound).
- `Papers.arxiv_2209_09514.finrank_nonabelianTensorSquare_eq_iff_of_derived_even_one`:
  when `r = 1` and `s = 0`, equality holds if and only if `3 ≤ k` and
  `L ≃ H(1, 0) × A(k - 3 | l)` (Main Theorem 4.6, equality characterization).
- `Papers.arxiv_2209_09514.mainTheorem_equality_witness_evenOneZero_prod_abelian`,
  `Papers.arxiv_2209_09514.mainTheorem_strict_ineq_witness_oddOne_prod_abelian`,
  `Papers.arxiv_2209_09514.mainTheorem_char_three_witness`:
  intended-domain non-vacuity and characteristic-`3` sharpness witnesses.

## Source correspondence

- Section 2: Theorem 2.1 (`\label{th3.4}`, lines 158–172) and Theorem 2.2 (`\label{th3.6}`,
  lines 180–191) of `main.tex` (`arXiv:2209.09514v1`).
- Section 4: Main Theorem 4.6 (lines 607–662) of `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_09514

/-! ### Internal Arithmetic and Transport Helpers -/

section InternalHelpers

private noncomputable def nonabelianTensorSquareEquivOfEquiv
    {R L M : Type*} [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    {ℒ : ZMod 2 → Submodule R L} {ℳ : ZMod 2 → Submodule R M}
    [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℳ]
    [LieSuperalgebra R ℒ] [LieSuperalgebra R ℳ] (e : Equiv ℒ ℳ) :
    Equiv (nonabelianTensorGrading (adjointAction ℒ) (adjointAction ℒ))
      (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ)) :=
  nonabelianTensorEquiv e e e.map_bracket e.map_bracket

private lemma finrank_nonabelianTensorSquare_of_equiv
    {F L M : Type*} [Field F] [AddCommGroup L] [Module F L] [AddCommGroup M] [Module F M]
    {ℒ : ZMod 2 → Submodule F L} {ℳ : ZMod 2 → Submodule F M}
    [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℳ]
    [LieSuperalgebra F ℒ] [LieSuperalgebra F ℳ] (e : Equiv ℒ ℳ) :
    Module.finrank F (NonabelianTensor (adjointAction ℒ) (adjointAction ℒ)) =
      Module.finrank F (NonabelianTensor (adjointAction ℳ) (adjointAction ℳ)) :=
  (nonabelianTensorSquareEquivOfEquiv e).toLinearEquiv.finrank_eq

private lemma two_mul_half_pred (m : ℕ) :
    (2 * m) * (2 * m - 1) / 2 = 2 * m ^ 2 - m := by
  rcases m with _ | m
  · simp
  · have h : (2 * (m + 1)) * (2 * (m + 1) - 1) =
        2 * (2 * (m + 1) ^ 2 - (m + 1)) := by
      zify [show 1 ≤ 2 * (m + 1) by omega, show m + 1 ≤ 2 * (m + 1) ^ 2 by nlinarith]; ring
    rw [h, Nat.mul_div_right _ (by omega)]

private lemma tri_pred_add_tri_succ (n : ℕ) :
    n * (n - 1) / 2 + n * (n + 1) / 2 = n ^ 2 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rcases k with _ | k
    · simp
    · have h1 : (k + 1 + (k + 1)) * (k + 1 + (k + 1) - 1) =
          2 * ((k + 1) * (2 * k + 1)) := by
        zify [show 1 ≤ k + 1 + (k + 1) by omega]; ring
      have h2 : (k + 1 + (k + 1)) * (k + 1 + (k + 1) + 1) =
          2 * ((k + 1) * (2 * k + 3)) := by ring
      rw [h1, h2, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]; ring
  · have h1 : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by
      zify [show 1 ≤ 2 * k + 1 by omega]; ring
    have h2 : (2 * k + 1) * (2 * k + 1 + 1) = 2 * ((2 * k + 1) * (k + 1)) := by ring
    rw [h1, h2, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]; ring

private lemma self_mul_pred_half_add_self (m : ℕ) :
    m + m * (m - 1) / 2 + m * (m - 1) / 2 = m ^ 2 := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rcases k with _ | k
    · simp
    · have h1 : (k + 1 + (k + 1)) * (k + 1 + (k + 1) - 1) =
          2 * ((k + 1) * (2 * k + 1)) := by
        zify [show 1 ≤ k + 1 + (k + 1) by omega]; ring
      rw [h1, Nat.mul_div_right _ (by omega)]; ring
  · have h1 : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by
      zify [show 1 ≤ 2 * k + 1 by omega]; ring
    rw [h1, Nat.mul_div_right _ (by omega)]; ring

private lemma one_le_evenHeisenberg_schur_even_aux {m n : ℕ} (hmn : 2 ≤ m + n) :
    1 ≤ 2 * m ^ 2 - m + n * (n + 1) / 2 := by
  rcases m with _ | m
  · have hn2 : 2 ≤ n := by omega
    have htri : 3 ≤ n * (n + 1) / 2 :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    omega
  · have hm1 : 1 ≤ 2 * (m + 1) ^ 2 - (m + 1) := by
      zify [show m + 1 ≤ 2 * (m + 1) ^ 2 by nlinarith]; nlinarith
    omega

private lemma evenHeisenberg_schur_even_arith {m n : ℕ} (hmn : 2 ≤ m + n) :
    4 * m ^ 2 + n ^ 2 =
      (2 * m + (2 * m) * (2 * m - 1) / 2 + n * (n - 1) / 2) +
        (2 * m ^ 2 - m + n * (n + 1) / 2 - 1) + 1 := by
  have h1 := one_le_evenHeisenberg_schur_even_aux hmn
  have h2m := two_mul_half_pred m
  have htri := tri_pred_add_tri_succ n
  have hm : m ≤ 2 * m ^ 2 := by nlinarith
  omega

private lemma hasSuperdim_schurMultiplier_of_hasSuperdim
    {F L : Type*} [Field F] [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (h2 : (2 : F) ≠ 0) {t₀ t₁ p q d₀ d₁ m₀ m₁ : ℕ}
    (hTen : HasSuperdim F (nonabelianTensorGrading (adjointAction ℒ) (adjointAction ℒ)) t₀ t₁)
    (hab : HasSuperdim F (abelianizationGrading ℒ) p q)
    (hDer :
      let _ := Superalgebra.decompositionSubGrading ℒ
        (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℒ)
      HasSuperdim F (Superalgebra.subGrading ℒ (LieSuperalgebra.derivedSubmodule ℒ)) d₀ d₁)
    (h0 : t₀ = (p + p * (p - 1) / 2 + q * (q - 1) / 2) + m₀ + d₀)
    (h1 : t₁ = p * q + m₁ + d₁) :
    let _ := invertibleOfNonzero h2
    HasSuperdim F (schurMultiplierGrading ℒ) m₀ m₁ := by
  let _ := invertibleOfNonzero h2
  have hSq := hasSuperdim_squareSubmodule ℒ h2 hab
  have heq0 := finrank_nonabelianTensor_eq_square_add_multiplier_add_derived ℒ h2 0
  have heq1 := finrank_nonabelianTensor_eq_square_add_multiplier_add_derived ℒ h2 1
  rw [hTen.1, hSq.1, hDer.1] at heq0
  rw [hTen.2, hSq.2, hDer.2] at heq1
  exact ⟨by omega, by omega⟩

private lemma hasSuperdim_derived_evenHeisenberg (F : Type*) [Field F] {m n : ℕ}
    (hmn : 1 ≤ m + n) :
    let _ := Superalgebra.decompositionSubGrading (evenHeisenbergGrading F m n)
      (LieSuperalgebra.isGradedSubmodule_derivedSubmodule (evenHeisenbergGrading F m n))
    HasSuperdim F (Superalgebra.subGrading (evenHeisenbergGrading F m n)
      (LieSuperalgebra.derivedSubmodule (evenHeisenbergGrading F m n))) 1 0 := by
  intro _
  let _ := decompositionQuotGrading (evenHeisenbergGrading F m n)
    (LieSuperalgebra.isGradedSubmodule_derivedSubmodule (evenHeisenbergGrading F m n))
  have hab : HasSuperdim F (abelianizationGrading (evenHeisenbergGrading F m n)) (2 * m) n :=
    (abelianizationDiagEvenEquiv F hmn fun _ ↦ one_ne_zero).hasSuperdim_iff.mpr
      (hasSuperdim_abelianModel F (2 * m) n)
  have hDer := hasSuperdim_finrank F
    (Superalgebra.subGrading (evenHeisenbergGrading F m n)
      (LieSuperalgebra.derivedSubmodule (evenHeisenbergGrading F m n)))
  have hrn := (hasSuperdim_evenHeisenberg F m n).rank_nullity
    (LieSuperalgebra.isGradedSubmodule_derivedSubmodule (evenHeisenbergGrading F m n)) hDer hab
  exact ⟨by omega, by omega⟩

private lemma hasSuperdim_derived_oddHeisenberg (F : Type*) [Field F] {m : ℕ} (hm : 1 ≤ m) :
    let _ := Superalgebra.decompositionSubGrading (oddHeisenbergGrading F m)
      (LieSuperalgebra.isGradedSubmodule_derivedSubmodule (oddHeisenbergGrading F m))
    HasSuperdim F (Superalgebra.subGrading (oddHeisenbergGrading F m)
      (LieSuperalgebra.derivedSubmodule (oddHeisenbergGrading F m))) 0 1 := by
  intro _
  let _ := decompositionQuotGrading (oddHeisenbergGrading F m)
    (LieSuperalgebra.isGradedSubmodule_derivedSubmodule (oddHeisenbergGrading F m))
  have hab : HasSuperdim F (abelianizationGrading (oddHeisenbergGrading F m)) m m :=
    (abelianizationOddEquiv F hm).hasSuperdim_iff.mpr (hasSuperdim_abelianModel F m m)
  have hDer := hasSuperdim_finrank F
    (Superalgebra.subGrading (oddHeisenbergGrading F m)
      (LieSuperalgebra.derivedSubmodule (oddHeisenbergGrading F m)))
  have hrn := (hasSuperdim_oddHeisenberg F m).rank_nullity
    (LieSuperalgebra.isGradedSubmodule_derivedSubmodule (oddHeisenbergGrading F m)) hDer hab
  exact ⟨by omega, by omega⟩

end InternalHelpers

/-! ### 1. Schur Multiplier Superdimension Formulas (Theorems 2.1 and 2.2) -/

section SchurMultiplierSuperdimensions

/-- **Theorem 2.1 (`m + n ≥ 2`)**: Over any field `F` of characteristic different from `2`, the
Schur multiplier `ℳ(H(m, n))` has superdimension `(2 * m ^ 2 - m + n * (n + 1) / 2 - 1 | 2 * m * n)`
whenever `2 ≤ m + n`. -/
theorem hasSuperdim_schurMultiplier_evenHeisenberg_of_two_le (F : Type*) [Field F]
    (h2 : (2 : F) ≠ 0) {m n : ℕ} (hmn : 2 ≤ m + n) :
    let _ := invertibleOfNonzero h2
    HasSuperdim F (schurMultiplierGrading (evenHeisenbergGrading F m n))
      (2 * m ^ 2 - m + n * (n + 1) / 2 - 1) (2 * m * n) := by
  have hmn1 : 1 ≤ m + n := by omega
  have hab : HasSuperdim F (abelianizationGrading (evenHeisenbergGrading F m n)) (2 * m) n :=
    (abelianizationDiagEvenEquiv F hmn1 fun _ ↦ one_ne_zero).hasSuperdim_iff.mpr
      (hasSuperdim_abelianModel F (2 * m) n)
  exact hasSuperdim_schurMultiplier_of_hasSuperdim (evenHeisenbergGrading F m n) h2
    (hasSuperdim_evenHeisenbergTensorSquare_of_two_le F hmn) hab
    (hasSuperdim_derived_evenHeisenberg F hmn1) (evenHeisenberg_schur_even_arith hmn) (by ring)

/-- **Theorem 2.1 (`m = 1, n = 0`)**: Over any field `F` of characteristic different from `2`, the
Schur multiplier `ℳ(H(1, 0))` has superdimension `(2 | 0)`. -/
theorem hasSuperdim_schurMultiplier_evenHeisenbergOneZero (F : Type*) [Field F]
    (h2 : (2 : F) ≠ 0) :
    let _ := invertibleOfNonzero h2
    HasSuperdim F (schurMultiplierGrading (evenHeisenbergGrading F 1 0)) 2 0 := by
  have hab : HasSuperdim F (abelianizationGrading (evenHeisenbergGrading F 1 0)) 2 0 :=
    (abelianizationDiagEvenEquiv F (by omega : 1 ≤ 1 + 0) fun _ ↦ one_ne_zero).hasSuperdim_iff.mpr
      (hasSuperdim_abelianModel F 2 0)
  exact hasSuperdim_schurMultiplier_of_hasSuperdim (evenHeisenbergGrading F 1 0) h2
    (hasSuperdim_evenHeisenbergOneZeroTensorSquare F) hab
    (hasSuperdim_derived_evenHeisenberg F (by omega : 1 ≤ 1 + 0)) (by decide) (by decide)

/-- **Theorem 2.1 (`m = 0, n = 1`)**: Over any field `F` of characteristic different from `2` and
`3`, the Schur multiplier `ℳ(H(0, 1))` has superdimension `(0 | 0)`. -/
theorem hasSuperdim_schurMultiplier_evenHeisenbergZeroOne (F : Type*) [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    let _ := invertibleOfNonzero h2
    HasSuperdim F (schurMultiplierGrading (evenHeisenbergGrading F 0 1)) 0 0 := by
  have hab : HasSuperdim F (abelianizationGrading (evenHeisenbergGrading F 0 1)) 0 1 :=
    (abelianizationDiagEvenEquiv F (by omega : 1 ≤ 0 + 1) fun _ ↦ one_ne_zero).hasSuperdim_iff.mpr
      (hasSuperdim_abelianModel F 0 1)
  exact hasSuperdim_schurMultiplier_of_hasSuperdim (evenHeisenbergGrading F 0 1) h2
    (hasSuperdim_evenHeisenbergZeroOneTensorSquare h3) hab
    (hasSuperdim_derived_evenHeisenberg F (by omega : 1 ≤ 0 + 1)) (by decide) (by decide)

/-- **Theorem 2.2 (`m ≥ 2`)**: Over any field `F` of characteristic different from `2`, the Schur
multiplier `ℳ(H_m)` of the odd-center Heisenberg Lie superalgebra `H_m` has superdimension
`(m ^ 2 | m ^ 2 - 1)` whenever `2 ≤ m`. -/
theorem hasSuperdim_schurMultiplier_oddHeisenberg_of_two_le (F : Type*) [Field F]
    (h2 : (2 : F) ≠ 0) {m : ℕ} (hm : 2 ≤ m) :
    let _ := invertibleOfNonzero h2
    HasSuperdim F (schurMultiplierGrading (oddHeisenbergGrading F m)) (m ^ 2) (m ^ 2 - 1) := by
  have hm1 : 1 ≤ m := by omega
  have hab : HasSuperdim F (abelianizationGrading (oddHeisenbergGrading F m)) m m :=
    (abelianizationOddEquiv F hm1).hasSuperdim_iff.mpr (hasSuperdim_abelianModel F m m)
  have hm2 := self_mul_pred_half_add_self m
  have h1m2 : 1 ≤ m ^ 2 := by nlinarith
  refine hasSuperdim_schurMultiplier_of_hasSuperdim (oddHeisenbergGrading F m) h2
    (hasSuperdim_oddHeisenbergTensorSquare_of_two_le F hm) hab
    (hasSuperdim_derived_oddHeisenberg F hm1) ?_ ?_
  · omega
  · zify [h1m2]; ring

/-- **Theorem 2.2 (`m = 1`)**: Over any field `F` of characteristic different from `2`, the Schur
multiplier `ℳ(H_1)` has superdimension `(1 | 1)`. -/
theorem hasSuperdim_schurMultiplier_oddHeisenbergOne (F : Type*) [Field F]
    (h2 : (2 : F) ≠ 0) :
    let _ := invertibleOfNonzero h2
    HasSuperdim F (schurMultiplierGrading (oddHeisenbergGrading F 1)) 1 1 := by
  have hab : HasSuperdim F (abelianizationGrading (oddHeisenbergGrading F 1)) 1 1 :=
    (abelianizationOddEquiv F (by omega : 1 ≤ 1)).hasSuperdim_iff.mpr
      (hasSuperdim_abelianModel F 1 1)
  exact hasSuperdim_schurMultiplier_of_hasSuperdim (oddHeisenbergGrading F 1) h2
    (hasSuperdim_oddHeisenbergOneTensorSquare h2) hab
    (hasSuperdim_derived_oddHeisenberg F (by omega : 1 ≤ 1)) (by decide) (by decide)

end SchurMultiplierSuperdimensions

/-! ### 2. Main Theorem 4.6: Dimension Bound and Equality Characterization -/

section MainTheorem46

private lemma finrank_tensorSquare_diagEven_prod_abelian
    {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) {m n a b : ℕ} (hmn : 1 ≤ m + n)
    (c : Fin n → Fˣ) :
    let ℋ := diagEvenHeisenbergGrading F m n (fun j ↦ (c j : F))
    let 𝒜 := abelianModelGrading F a b
    Module.finrank F (NonabelianTensor (adjointAction (prodSuperGrading ℋ 𝒜))
      (adjointAction (prodSuperGrading ℋ 𝒜))) =
    if m = 1 ∧ n = 0 then (a + b + 2) ^ 2 + 2 else (2 * m + n + a + b) ^ 2 := by
  intro ℋ 𝒜
  have hc : ∀ j : Fin n, (c j : F) ≠ 0 := fun j ↦ (c j).ne_zero
  have habH : Module.finrank F (Group.Abelianization ℋ) = 2 * m + n :=
    ((abelianizationDiagEvenEquiv F hmn hc).toLinearEquiv.finrank_eq).trans
      (hasSuperdim_abelianModel F (2 * m) n).finrank_eq
  have hfinA : Module.finrank F (AbelianModel F a b) = a + b :=
    (hasSuperdim_abelianModel F a b).finrank_eq
  rw [finrank_prodNonabelianTensorSquare_of_isAbelian_right ℋ 𝒜 (isAbelian_abelianModel F a b),
    habH, hfinA]
  by_cases hm1 : m = 1 ∧ n = 0
  · rcases hm1 with ⟨rfl, rfl⟩
    have hHH : Module.finrank F (NonabelianTensor (adjointAction ℋ) (adjointAction ℋ)) = 6 :=
      (hasSuperdim_diagEvenOneZeroTensorSquare F (fun j ↦ (c j : F))).finrank_eq
    simp only [and_self, ↓reduceIte]
    rw [hHH]; ring
  · simp only [hm1, ↓reduceIte]
    by_cases hm0 : m = 0 ∧ n = 1
    · rcases hm0 with ⟨rfl, rfl⟩
      have hHH : Module.finrank F (NonabelianTensor (adjointAction ℋ) (adjointAction ℋ)) = 1 :=
        (hasSuperdim_diagEvenZeroOneTensorSquare h3 hc).finrank_eq
      rw [hHH]; ring
    · have hmn2 : 2 ≤ m + n := by omega
      have hHH : Module.finrank F (NonabelianTensor (adjointAction ℋ) (adjointAction ℋ)) =
          (2 * m + n) ^ 2 := finrank_diagEvenTensorSquare_of_two_le F hmn2 hc
      rw [hHH]; ring

private lemma finrank_tensorSquare_odd_prod_abelian
    {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {m a b : ℕ} (hm : 1 ≤ m) :
    let ℋ := oddHeisenbergGrading F m
    let 𝒜 := abelianModelGrading F a b
    Module.finrank F (NonabelianTensor (adjointAction (prodSuperGrading ℋ 𝒜))
      (adjointAction (prodSuperGrading ℋ 𝒜))) =
    if m = 1 then (a + b + 2) ^ 2 + 1 else (2 * m + a + b) ^ 2 := by
  intro ℋ 𝒜
  have habH : Module.finrank F (Group.Abelianization ℋ) = 2 * m := by
    rw [(abelianizationOddEquiv F hm).toLinearEquiv.finrank_eq,
      (hasSuperdim_abelianModel F m m).finrank_eq]
    ring
  have hfinA : Module.finrank F (AbelianModel F a b) = a + b :=
    (hasSuperdim_abelianModel F a b).finrank_eq
  rw [finrank_prodNonabelianTensorSquare_of_isAbelian_right ℋ 𝒜 (isAbelian_abelianModel F a b),
    habH, hfinA]
  by_cases hm1 : m = 1
  · subst hm1
    simp only [↓reduceIte]
    rw [finrank_oddHeisenbergOneTensorSquare h2]; ring
  · simp only [hm1, ↓reduceIte]
    rw [finrank_oddHeisenbergTensorSquare_of_two_le F (by omega : 2 ≤ m)]; ring

private lemma finrank_derivedSubmodule_quot_add_one
    {F L : Type*} [Field F] [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    {N : Submodule F L} (hN : IsGradedIdeal ℒ N)
    (hND : N ≤ LieSuperalgebra.derivedSubmodule ℒ) (hN1 : Module.finrank F ↥N = 1) :
    let _ := decompositionQuotGrading ℒ hN.1
    let _ := quotLieSuperalgebra ℒ hN
    Module.finrank F ↥(LieSuperalgebra.derivedSubmodule (quotGrading ℒ N)) + 1 =
      Module.finrank F ↥(LieSuperalgebra.derivedSubmodule ℒ) := by
  have hq := derivedSubmodule_quot ℒ hN
  dsimp only at hq ⊢
  rw [hq]
  let D := LieSuperalgebra.derivedSubmodule ℒ
  let f : ↥D →ₗ[F] L ⧸ N := N.mkQ.comp D.subtype
  have hrange : LinearMap.range f = D.map N.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hker : LinearMap.ker f = N.comap D.subtype := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker, (Submodule.comapSubtypeEquivOfLe hND).finrank_eq, hN1] at hrn
  exact hrn

/-- **Main Theorem 4.6 (Upper bound)**: Let `F` be a field with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`,
and let `(L, ℒ)` be a finite-dimensional non-abelian nilpotent Lie superalgebra over `F` of
superdimension `(k | l)` whose derived subalgebra `[L, L]` has superdimension `(r | s)`. Then
`dim (L ⊗ L) ≤ (k + l - (r + s)) * (k + l - 1) + 2`. -/
theorem finrank_nonabelianTensorSquare_le_of_isNilpotent
    {F L : Type*} [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (hNil : IsNilpotent ℒ) (hNonAb : ¬ IsAbelian ℒ)
    {k l r s : ℕ} (hDim : HasSuperdim F ℒ k l)
    (hDer :
      let _ := Superalgebra.decompositionSubGrading ℒ
        (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℒ)
      HasSuperdim F (Superalgebra.subGrading ℒ (LieSuperalgebra.derivedSubmodule ℒ)) r s) :
    Module.finrank F (NonabelianTensor (adjointAction ℒ) (adjointAction ℒ)) ≤
      (k + l - (r + s)) * (k + l - 1) + 2 := by
  let _ : NeZero (2 : F) := ⟨h2⟩
  let _ := Superalgebra.decompositionSubGrading ℒ
    (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℒ)
  have hDerFin : Module.finrank F ↥(LieSuperalgebra.derivedSubmodule ℒ) = r + s :=
    hDer.finrank_eq
  have hrs1 : 1 ≤ r + s := by
    rw [← hDerFin]; exact one_le_finrank_derivedSubmodule_of_not_isAbelian ℒ hNonAb
  suffices hInd : ∀ d : ℕ, 1 ≤ d →
      ∀ {M : Type _} [AddCommGroup M] [Module F M] [FiniteDimensional F M]
        (ℳ : ZMod 2 → Submodule F M) [DirectSum.Decomposition ℳ] [LieSuperalgebra F ℳ],
        IsNilpotent ℳ → ¬ IsAbelian ℳ →
        ∀ {k' l' r' s' : ℕ}, HasSuperdim F ℳ k' l' →
          (let _ := Superalgebra.decompositionSubGrading ℳ
            (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℳ)
           HasSuperdim F (Superalgebra.subGrading ℳ (LieSuperalgebra.derivedSubmodule ℳ)) r' s') →
          r' + s' = d →
          Module.finrank F (NonabelianTensor (adjointAction ℳ) (adjointAction ℳ)) ≤
            (k' + l' - (r' + s')) * (k' + l' - 1) + 2 from
    hInd (r + s) hrs1 ℒ hNil hNonAb hDim hDer rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd1 M _ _ _ ℳ _ _ hNilM hNonAbM k' l' r' s' hDimM hDerM hdrs
    let _ := Superalgebra.decompositionSubGrading ℳ
      (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℳ)
    by_cases hd_eq1 : d = 1
    · have hrs_eq1 : r' + s' = 1 := hdrs.trans hd_eq1
      have hcases : (r' = 1 ∧ s' = 0) ∨ (r' = 0 ∧ s' = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨m, n, a, b, hmn, c, ⟨e⟩⟩ := nilpotent_derived_even_one_decomp ℳ hNilM hDerM
        have hsd := e.hasSuperdim_iff.mp hDimM
        have hsdProd := (hasSuperdim_diagEvenHeisenberg F m n (fun j ↦ (c j : F))).prod
          (hasSuperdim_abelianModel F a b)
        have hk : k' = 2 * m + 1 + a := hsd.1.symm.trans hsdProd.1
        have hl : l' = n + b := hsd.2.symm.trans hsdProd.2
        rw [finrank_nonabelianTensorSquare_of_equiv e,
          finrank_tensorSquare_diagEven_prod_abelian h3 hmn c]
        split_ifs with hm1
        · rcases hm1 with ⟨rfl, rfl⟩
          have hkl1 : k' + l' - 1 = a + b + 2 := by omega
          rw [hkl1]; ring_nf; omega
        · have hkl1 : k' + l' - 1 = 2 * m + n + a + b := by omega
          rw [hkl1]; ring_nf; omega
      · obtain ⟨m, a, b, hm, ⟨e⟩⟩ := nilpotent_derived_odd_one_decomp ℳ hNilM hDerM
        have hsd := e.hasSuperdim_iff.mp hDimM
        have hsdProd := (hasSuperdim_oddHeisenberg F m).prod (hasSuperdim_abelianModel F a b)
        have hk : k' = m + a := hsd.1.symm.trans hsdProd.1
        have hl : l' = m + 1 + b := hsd.2.symm.trans hsdProd.2
        rw [finrank_nonabelianTensorSquare_of_equiv e,
          finrank_tensorSquare_odd_prod_abelian h2 hm]
        split_ifs with hm1
        · subst hm1
          have hkl1 : k' + l' - 1 = a + b + 2 := by omega
          rw [hkl1]; ring_nf; omega
        · have hkl1 : k' + l' - 1 = 2 * m + a + b := by omega
          rw [hkl1]; ring_nf; omega
    · have hd2 : 2 ≤ d := by omega
      obtain ⟨N, hN, hN_sub, hN1, hN_sd⟩ :=
        exists_one_dim_central_derived_ideal ℳ hNilM hNonAbM
      let _ := Superalgebra.decompositionSubGrading ℳ hN.1
      let _ := decompositionQuotGrading ℳ hN.1
      let _ := quotLieSuperalgebra ℳ hN
      let 𝒬 := quotGrading ℳ N
      have hNilQ : IsNilpotent 𝒬 := hNilM.quot hN
      have hDerQ_add := finrank_derivedSubmodule_quot_add_one ℳ hN
        (hN_sub.trans inf_le_left) hN1
      change Module.finrank F ↥(LieSuperalgebra.derivedSubmodule 𝒬) + 1 =
        Module.finrank F ↥(LieSuperalgebra.derivedSubmodule ℳ) at hDerQ_add
      have hDerQ_fin : Module.finrank F ↥(LieSuperalgebra.derivedSubmodule 𝒬) = d - 1 := by
        have hDerM_fin : Module.finrank F ↥(LieSuperalgebra.derivedSubmodule ℳ) = d :=
          hDerM.finrank_eq.trans hdrs
        omega
      have hNonAbQ : ¬ IsAbelian 𝒬 := fun hAbQ ↦ by
        rw [(isAbelian_iff_derivedSubmodule_eq_bot 𝒬).mp hAbQ, finrank_bot] at hDerQ_fin
        omega
      let _ := Superalgebra.decompositionSubGrading 𝒬
        (LieSuperalgebra.isGradedSubmodule_derivedSubmodule 𝒬)
      have hDerQ_sd := hasSuperdim_finrank F
        (Superalgebra.subGrading 𝒬 (LieSuperalgebra.derivedSubmodule 𝒬))
      have hDerQ_sum :
          Module.finrank F ↥(Superalgebra.subGrading 𝒬 (LieSuperalgebra.derivedSubmodule 𝒬) 0) +
          Module.finrank F ↥(Superalgebra.subGrading 𝒬 (LieSuperalgebra.derivedSubmodule 𝒬) 1) =
            d - 1 :=
        hDerQ_sd.finrank_eq.symm.trans hDerQ_fin
      have hDimQ_exists : ∃ kQ lQ : ℕ, HasSuperdim F 𝒬 kQ lQ ∧ kQ + lQ = k' + l' - 1 := by
        rcases hN_sd with hN10 | hN01
        · obtain ⟨hq, hk1, _⟩ := hDimM.quot hN.1 hN10
          exact ⟨k' - 1, l', hq, by omega⟩
        · obtain ⟨hq, _, hl1⟩ := hDimM.quot hN.1 hN01
          exact ⟨k', l' - 1, hq, by omega⟩
      obtain ⟨kQ, lQ, hDimQ, hklQ⟩ := hDimQ_exists
      have hQ_lt : d - 1 < kQ + lQ := by
        rw [← hDerQ_fin, ← hDimQ.finrank_eq]
        exact finrank_derivedSubmodule_lt_of_isNilpotent 𝒬 hNilQ hNonAbQ
      have hIH := ih (d - 1) (by omega) (by omega) 𝒬 hNilQ hNonAbQ hDimQ hDerQ_sd hDerQ_sum
      have hStep := finrank_nonabelianTensor_le_quot_add ℳ hN hN_sub
      change Module.finrank F (NonabelianTensor (adjointAction ℳ) (adjointAction ℳ)) ≤
        Module.finrank F (NonabelianTensor (adjointAction 𝒬) (adjointAction 𝒬)) +
          Module.finrank F (Group.Abelianization ℳ) * Module.finrank F ↥N at hStep
      have hDerM_fin' : Module.finrank F ↥(LieSuperalgebra.derivedSubmodule ℳ) = r' + s' :=
        hDerM.finrank_eq
      have hM_lt : r' + s' < k' + l' := by
        have hlt := finrank_derivedSubmodule_lt_of_isNilpotent ℳ hNilM hNonAbM
        rwa [hDimM.finrank_eq, hDerM_fin'] at hlt
      have hAbM : Module.finrank F (Group.Abelianization ℳ) = k' + l' - (r' + s') := by
        have hrn := Submodule.finrank_quotient_add_finrank (LieSuperalgebra.derivedSubmodule ℳ)
        change Module.finrank F (Group.Abelianization ℳ) +
          Module.finrank F ↥(LieSuperalgebra.derivedSubmodule ℳ) = Module.finrank F M at hrn
        rw [hDimM.finrank_eq, hDerM_fin'] at hrn
        omega
      have hQ_bound :
          Module.finrank F (NonabelianTensor (adjointAction 𝒬) (adjointAction 𝒬)) ≤
            (k' + l' - (r' + s')) * (k' + l' - 2) + 2 := by
        have h1 : kQ + lQ -
            (Module.finrank F ↥(Superalgebra.subGrading 𝒬 (LieSuperalgebra.derivedSubmodule 𝒬) 0) +
             Module.finrank F ↥(Superalgebra.subGrading 𝒬 (LieSuperalgebra.derivedSubmodule 𝒬) 1)) =
            k' + l' - (r' + s') := by omega
        have h2' : kQ + lQ - 1 = k' + l' - 2 := by omega
        rw [h1, h2'] at hIH
        exact hIH
      have hkl_ge2 : 2 ≤ k' + l' := by omega
      have h_alg :
          ((k' + l' - (r' + s')) * (k' + l' - 2) + 2) + (k' + l' - (r' + s')) * 1 =
            (k' + l' - (r' + s')) * (k' + l' - 1) + 2 := by
        zify [show r' + s' ≤ k' + l' by omega, show 2 ≤ k' + l' by omega,
          show 1 ≤ k' + l' by omega]
        ring
      rw [hAbM, hN1] at hStep
      linarith [hStep, hQ_bound, h_alg]

/-- **Main Theorem 4.6 (Equality characterization for `dim [L, L] = (1 | 0)`)**: Let `F` be a
field with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, and let `(L, ℒ)` be a finite-dimensional non-abelian
nilpotent Lie superalgebra over `F` of superdimension `(k | l)` whose derived subalgebra `[L, L]`
has superdimension `(1 | 0)`. Then `dim (L ⊗ L) = (k + l - 1) * (k + l - 1) + 2` if and only if
`3 ≤ k` and `L ≃ H(1, 0) × A(k - 3 | l)`. -/
theorem finrank_nonabelianTensorSquare_eq_iff_of_derived_even_one
    {F L : Type*} [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (hNil : IsNilpotent ℒ)
    {k l : ℕ} (hDim : HasSuperdim F ℒ k l)
    (hDer :
      let _ := Superalgebra.decompositionSubGrading ℒ
        (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℒ)
      HasSuperdim F (Superalgebra.subGrading ℒ (LieSuperalgebra.derivedSubmodule ℒ)) 1 0) :
    Module.finrank F (NonabelianTensor (adjointAction ℒ) (adjointAction ℒ)) =
      (k + l - 1) * (k + l - 1) + 2 ↔
    3 ≤ k ∧ Nonempty (Equiv ℒ
      (prodSuperGrading (evenHeisenbergGrading F 1 0) (abelianModelGrading F (k - 3) l))) := by
  let _ : NeZero (2 : F) := ⟨h2⟩
  constructor
  · intro heq
    obtain ⟨m, n, a, b, hmn, c, ⟨e⟩⟩ := nilpotent_derived_even_one_decomp ℒ hNil hDer
    have hsd := e.hasSuperdim_iff.mp hDim
    have hsdProd := (hasSuperdim_diagEvenHeisenberg F m n (fun j ↦ (c j : F))).prod
      (hasSuperdim_abelianModel F a b)
    have hk : k = 2 * m + 1 + a := hsd.1.symm.trans hsdProd.1
    have hl : l = n + b := hsd.2.symm.trans hsdProd.2
    have hfin := (finrank_nonabelianTensorSquare_of_equiv e).trans
      (finrank_tensorSquare_diagEven_prod_abelian h3 hmn c)
    by_cases hm1 : m = 1 ∧ n = 0
    · rcases hm1 with ⟨rfl, rfl⟩
      have ha : a = k - 3 := by omega
      have hb : b = l := by omega
      have hc1 : (fun j : Fin 0 ↦ (c j : F)) = (fun _ : Fin 0 ↦ (1 : F)) :=
        funext fun j ↦ Fin.elim0 j
      have he : Equiv ℒ
          (prodSuperGrading (diagEvenHeisenbergGrading F 1 0 (fun _ : Fin 0 ↦ (1 : F)))
            (abelianModelGrading F (k - 3) l)) := by
        rw [ha, hb, hc1] at e
        exact e
      exact ⟨by omega, ⟨he⟩⟩
    · simp only [hm1, ↓reduceIte] at hfin
      have hkl1 : k + l - 1 = 2 * m + n + a + b := by omega
      rw [hfin, hkl1] at heq
      nlinarith
  · rintro ⟨hk3, ⟨e⟩⟩
    have hfin := (finrank_nonabelianTensorSquare_of_equiv e).trans
      (finrank_tensorSquare_diagEven_prod_abelian h3 (by omega : 1 ≤ 1 + 0)
        (fun _ : Fin 0 ↦ (1 : Fˣ)))
    simp only [and_self, ↓reduceIte] at hfin
    have hkl : k - 3 + l + 2 = k + l - 1 := by omega
    rw [hfin, hkl]; ring

end MainTheorem46

/-! ### 3. Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section NonVacuityAndSharpness

private lemma hasSuperdim_derived_prod_of_isAbelian_right
    {F H A : Type*} [Field F] [AddCommGroup H] [Module F H] [AddCommGroup A] [Module F A]
    (ℋ : ZMod 2 → Submodule F H) (𝒜 : ZMod 2 → Submodule F A)
    [DirectSum.Decomposition ℋ] [DirectSum.Decomposition 𝒜]
    [LieSuperalgebra F ℋ] [LieSuperalgebra F 𝒜]
    (hAb : IsAbelian 𝒜) {r s : ℕ}
    (hDerH :
      let _ := Superalgebra.decompositionSubGrading ℋ
        (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℋ)
      HasSuperdim F (Superalgebra.subGrading ℋ (LieSuperalgebra.derivedSubmodule ℋ)) r s) :
    let _ := Superalgebra.decompositionSubGrading (prodSuperGrading ℋ 𝒜)
      (LieSuperalgebra.isGradedSubmodule_derivedSubmodule (prodSuperGrading ℋ 𝒜))
    HasSuperdim F (Superalgebra.subGrading (prodSuperGrading ℋ 𝒜)
      (LieSuperalgebra.derivedSubmodule (prodSuperGrading ℋ 𝒜))) r s := by
  intro _
  let _ := Superalgebra.decompositionSubGrading ℋ
    (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℋ)
  let ℒ := prodSuperGrading ℋ 𝒜
  have hD_eq : LieSuperalgebra.derivedSubmodule ℒ =
      (LieSuperalgebra.derivedSubmodule ℋ).prod ⊥ := by
    rw [derivedSubmodule_prod ℋ 𝒜, (isAbelian_iff_derivedSubmodule_eq_bot 𝒜).mp hAb]
  have hpiece : ∀ i : ZMod 2,
      Module.finrank F ↥(Superalgebra.subGrading ℒ (LieSuperalgebra.derivedSubmodule ℒ) i) =
        Module.finrank F ↥(Superalgebra.subGrading ℋ (LieSuperalgebra.derivedSubmodule ℋ) i) := by
    intro i
    let ei : ↥(Superalgebra.subGrading ℒ (LieSuperalgebra.derivedSubmodule ℒ) i) ≃ₗ[F]
        ↥(Superalgebra.subGrading ℋ (LieSuperalgebra.derivedSubmodule ℋ) i) :=
      { toFun := fun x ↦ ⟨⟨x.1.1.1, by
            have hx : x.1.1 ∈ (LieSuperalgebra.derivedSubmodule ℋ).prod (⊥ : Submodule F A) :=
              hD_eq ▸ x.1.2
            exact hx.1⟩, x.2.1⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun y ↦ ⟨⟨(y.1.1, 0), hD_eq ▸ ⟨y.1.2, Submodule.zero_mem _⟩⟩,
          ⟨y.2, zero_mem _⟩⟩
        left_inv := fun x ↦ Subtype.ext <| Subtype.ext <| Prod.ext rfl <| by
          have hx : x.1.1 ∈ (LieSuperalgebra.derivedSubmodule ℋ).prod (⊥ : Submodule F A) :=
            hD_eq ▸ x.1.2
          exact ((Submodule.mem_bot F).mp hx.2).symm
        right_inv := fun _ ↦ rfl }
    exact ei.finrank_eq
  exact ⟨(hpiece 0).trans hDerH.1, (hpiece 1).trans hDerH.2⟩

/-- **Non-vacuity and equality witness**: Over `ℚ`, `H(1, 0) × A(2 | 1)` is a `(5 | 1)`-dimensional
non-abelian nilpotent Lie superalgebra with `dim [L, L] = (1 | 0)` achieving the Main Theorem 4.6
equality `dim (L ⊗ L) = 27 = (5 + 1 - (1 + 0)) * (5 + 1 - 1) + 2`. -/
theorem mainTheorem_equality_witness_evenOneZero_prod_abelian :
    let ℒ := prodSuperGrading (evenHeisenbergGrading ℚ 1 0) (abelianModelGrading ℚ 2 1)
    let _ := Superalgebra.decompositionSubGrading ℒ
      (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℒ)
    IsNilpotent ℒ ∧ ¬ IsAbelian ℒ ∧ HasSuperdim ℚ ℒ 5 1 ∧
      HasSuperdim ℚ (Superalgebra.subGrading ℒ (LieSuperalgebra.derivedSubmodule ℒ)) 1 0 ∧
      Module.finrank ℚ (NonabelianTensor (adjointAction ℒ) (adjointAction ℒ)) = 27 ∧
      27 = (5 + 1 - (1 + 0)) * (5 + 1 - 1) + 2 := by
  let ℋ := evenHeisenbergGrading ℚ 1 0
  let 𝒜 := abelianModelGrading ℚ 2 1
  let ℒ := prodSuperGrading ℋ 𝒜
  let _ := Superalgebra.decompositionSubGrading ℒ
    (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℒ)
  have hHeis := (isEvenHeisenberg_evenHeisenberg (F := ℚ) (by omega : 1 ≤ 1 + 0)).1
  have hNil : IsNilpotent ℒ := hHeis.isNilpotent.prod
    (isNilpotent_of_isAbelian (isAbelian_abelianModel ℚ 2 1))
  have hNonAb : ¬ IsAbelian ℒ := fun hAb ↦ hHeis.not_isAbelian fun x y ↦
    congrArg Prod.fst (hAb (x, 0) (y, 0))
  have hDim : HasSuperdim ℚ ℒ 5 1 :=
    (hasSuperdim_evenHeisenberg ℚ 1 0).prod (hasSuperdim_abelianModel ℚ 2 1)
  have hDer : HasSuperdim ℚ (Superalgebra.subGrading ℒ (LieSuperalgebra.derivedSubmodule ℒ)) 1 0 :=
    hasSuperdim_derived_prod_of_isAbelian_right ℋ 𝒜 (isAbelian_abelianModel ℚ 2 1)
      (hasSuperdim_derived_evenHeisenberg ℚ (by omega : 1 ≤ 1 + 0))
  have hFin := (finrank_nonabelianTensorSquare_eq_iff_of_derived_even_one
    (by norm_num : (2 : ℚ) ≠ 0) (by norm_num : (3 : ℚ) ≠ 0) ℒ hNil hDim hDer).mpr
    ⟨by omega, ⟨Equiv.refl ℒ⟩⟩
  exact ⟨hNil, hNonAb, hDim, hDer, hFin, by norm_num⟩

/-- **Strict-inequality witness**: Over `ℚ`, `H_1 × A(1 | 1)` is a `(2 | 3)`-dimensional
non-abelian nilpotent Lie superalgebra with `dim [L, L] = (0 | 1)` satisfying
`dim (L ⊗ L) = 17 < 18 = (2 + 3 - (0 + 1)) * (2 + 3 - 1) + 2`. -/
theorem mainTheorem_strict_ineq_witness_oddOne_prod_abelian :
    let ℒ := prodSuperGrading (oddHeisenbergGrading ℚ 1) (abelianModelGrading ℚ 1 1)
    let _ := Superalgebra.decompositionSubGrading ℒ
      (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℒ)
    IsNilpotent ℒ ∧ ¬ IsAbelian ℒ ∧ HasSuperdim ℚ ℒ 2 3 ∧
      HasSuperdim ℚ (Superalgebra.subGrading ℒ (LieSuperalgebra.derivedSubmodule ℒ)) 0 1 ∧
      Module.finrank ℚ (NonabelianTensor (adjointAction ℒ) (adjointAction ℒ)) = 17 ∧
      17 < (2 + 3 - (0 + 1)) * (2 + 3 - 1) + 2 := by
  let ℋ := oddHeisenbergGrading ℚ 1
  let 𝒜 := abelianModelGrading ℚ 1 1
  let ℒ := prodSuperGrading ℋ 𝒜
  let _ := Superalgebra.decompositionSubGrading ℒ
    (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℒ)
  have hHeis := (isOddHeisenberg_oddHeisenberg (F := ℚ) (by omega : 1 ≤ 1)).1
  have hNil : IsNilpotent ℒ := hHeis.isNilpotent.prod
    (isNilpotent_of_isAbelian (isAbelian_abelianModel ℚ 1 1))
  have hNonAb : ¬ IsAbelian ℒ := fun hAb ↦ hHeis.not_isAbelian fun x y ↦
    congrArg Prod.fst (hAb (x, 0) (y, 0))
  have hDim : HasSuperdim ℚ ℒ 2 3 :=
    (hasSuperdim_oddHeisenberg ℚ 1).prod (hasSuperdim_abelianModel ℚ 1 1)
  have hDer : HasSuperdim ℚ (Superalgebra.subGrading ℒ (LieSuperalgebra.derivedSubmodule ℒ)) 0 1 :=
    hasSuperdim_derived_prod_of_isAbelian_right ℋ 𝒜 (isAbelian_abelianModel ℚ 1 1)
      (hasSuperdim_derived_oddHeisenberg ℚ (by omega : 1 ≤ 1))
  have hFin := finrank_tensorSquare_odd_prod_abelian (F := ℚ) (by norm_num : (2 : ℚ) ≠ 0)
    (m := 1) (a := 1) (b := 1) (by omega)
  simp only [↓reduceIte] at hFin
  exact ⟨hNil, hNonAb, hDim, hDer, by simpa using hFin, by norm_num⟩

/-- **Characteristic-`3` sharpness witness**: Over `ZMod 3`, `H(0, 1)` is a `(1 | 1)`-dimensional
non-abelian nilpotent Lie superalgebra with `dim [H(0, 1), H(0, 1)] = (1 | 0)` whose non-abelian
tensor square jumps in dimension from `1` (the `(k + l - 1) ^ 2` value when `(3 : F) ≠ 0`) to
`2 < 3 = (1 + 1 - (1 + 0)) * (1 + 1 - 1) + 2`, showing `(3 : F) ≠ 0` is sharp in the case
analysis for `finrank_nonabelianTensorSquare_eq_iff_of_derived_even_one`. -/
theorem mainTheorem_char_three_witness :
    let ℒ := evenHeisenbergGrading (ZMod 3) 0 1
    let _ := Superalgebra.decompositionSubGrading ℒ
      (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℒ)
    IsNilpotent ℒ ∧ ¬ IsAbelian ℒ ∧ HasSuperdim (ZMod 3) ℒ 1 1 ∧
      HasSuperdim (ZMod 3) (Superalgebra.subGrading ℒ (LieSuperalgebra.derivedSubmodule ℒ)) 1 0 ∧
      Module.finrank (ZMod 3) (NonabelianTensor (adjointAction ℒ) (adjointAction ℒ)) = 2 ∧
      2 < (1 + 1 - (1 + 0)) * (1 + 1 - 1) + 2 := by
  let ℒ := evenHeisenbergGrading (ZMod 3) 0 1
  let _ := Superalgebra.decompositionSubGrading ℒ
    (LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℒ)
  have hHeis := (isEvenHeisenberg_evenHeisenberg (F := ZMod 3) (by omega : 1 ≤ 0 + 1)).1
  have hDim : HasSuperdim (ZMod 3) ℒ 1 1 := hasSuperdim_evenHeisenberg (ZMod 3) 0 1
  exact ⟨hHeis.isNilpotent, hHeis.not_isAbelian, hDim,
    hasSuperdim_derived_evenHeisenberg (ZMod 3) (by omega : 1 ≤ 0 + 1),
    evenHeisenbergZeroOneTensorSquare_zmod3.1, by decide⟩

end NonVacuityAndSharpness

end Papers.arxiv_2209_09514
