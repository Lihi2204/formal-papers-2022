module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Dale, Alicia Herrero, Juan Antonio
   Morales-Lladosa, "Essential Fierz identities for a fermionic field", arXiv:2206.00639 (v1),
   https://arxiv.org/abs/2206.00639, DOI: https://doi.org/10.1088/1402-4896/ace1b3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2206_00639.ObserverDecomposition

import PaperLib.LinearAlgebra.ExteriorAlgebra.HodgeStar.Algebra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Regular and Singular Two-Form Eigenstructure and 3+1 Formulation

This module formalizes the algebraic classification (regular vs. singular), eigenvalue invariants
`α` and `β`, canonical principal-null-direction decompositions, 3+1 relative eigenvector
equations, and parity transformation laws for spacetime 2-forms on 4D Minkowski space from
Dale–Herrero–Morales-Lladosa (`arXiv:2206.00639v1`), using standard Lean axioms.

## Main declarations

- `IsRegularTwoForm`, `IsSingularTwoForm`, `isRegularTwoForm_ne_zero`,
  `eigenModAlpha`, `eigenModBeta`, `eigenAlpha`, `eigenBeta`, `eigenAlpha_sq_sub_eigenBeta_sq`,
  `neg_two_mul_eigenAlpha_mul_eigenBeta`, `eigenAlpha_sq_add_eigenBeta_sq`,
  `abs_eq_eigenMod_of_invariantA_invariantB`.
- `interiorProd_hodgeStarTwo_wedgeOne_left`, `interiorProd_hodgeStarTwo_wedgeOne_right`,
  `magneticPart_wedgeOne`, `hodgeStarTwo_regular_form`, `regular_form_interiorProd_left`,
  `regular_form_interiorProd_right`, `regular_form_hodgeStar_interiorProd_left`,
  `regular_form_hodgeStar_interiorProd_right`, `regular_form_invariantA`,
  `regular_form_invariantB`.
- `interiorProd_eq_smul_iff_threeOne`, `interiorProd_hodgeStarTwo_eq_smul_iff_threeOne`,
  `interiorProd_eq_zero_iff_threeOne`, `interiorProd_hodgeStarTwo_eq_zero_iff_threeOne`,
  `interiorProd_neg_smul_iff_threeOne`, `interiorProd_smul_iff_threeOne`,
  `interiorProd_hodgeStarTwo_smul_iff_threeOne`,
  `interiorProd_hodgeStarTwo_neg_smul_iff_threeOne`.
- `null_eigenvecs_of_regular_rels`, `canonical_form_of_eigen_rels`,
  `exists_eigen_of_isRegularTwoForm`, `isRegularTwoForm_iff_eigen`,
  `null_of_singular_kernel`, `isSingularTwoForm_iff_kernel`,
  `isSingularTwoForm_iff_exists_wedge`, `exists_wedge_of_isSingularTwoForm_ne_zero`,
  `singular_wedge_spacelike`, `singular_wedge_add_smul`,
  `null_pair_eq_orthonormal_add_sub`, `regular_form_swap_parity`.

## Source correspondence

- `main.tex`:
  - Section 2(vi)–(vii): `\label{alpha}`, `\label{AB-bis}` (repaired sign
    `B = -2 α β`), `\label{Ssingular2}`.
  - Section 3: `\label{eleeneu}`, `\label{eleS-dual}`
    (repaired `-β` sign), `\label{eneS-dual}` (repaired `-β` sign),
    `\label{adapta-l-n}`–`\label{Canvi-Omega}`.

## Formalization Notes

See `README.md#formalization-notes` for repaired orientation-dependent signs in
`\label{AB-bis}`, and `\label{eneS-dual}` under `(-,+,+,+)` and
`η_{0123} = -1`.
-/

public section

namespace Papers.arxiv_2206_00639

open LinearMap (BilinForm)
open exteriorPower

/-! ## Bilinear Helper Identities -/

private lemma minkowskiBilin_add_left (x y z : MinkowskiVec) :
    minkowskiBilin (x + y) z = minkowskiBilin x z + minkowskiBilin y z := by
  rw [map_add, LinearMap.add_apply]

private lemma minkowskiBilin_add_right (x y z : MinkowskiVec) :
    minkowskiBilin x (y + z) = minkowskiBilin x y + minkowskiBilin x z := by
  rw [map_add]

private lemma minkowskiBilin_sub_left (x y z : MinkowskiVec) :
    minkowskiBilin (x - y) z = minkowskiBilin x z - minkowskiBilin y z := by
  rw [map_sub, LinearMap.sub_apply]

private lemma minkowskiBilin_sub_right (x y z : MinkowskiVec) :
    minkowskiBilin x (y - z) = minkowskiBilin x y - minkowskiBilin x z := by
  rw [map_sub]

private lemma minkowskiBilin_smul_left (a : ℝ) (x y : MinkowskiVec) :
    minkowskiBilin (a • x) y = a * minkowskiBilin x y := by
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

private lemma minkowskiBilin_smul_right (a : ℝ) (x y : MinkowskiVec) :
    minkowskiBilin x (a • y) = a * minkowskiBilin x y := by
  rw [map_smul, smul_eq_mul]

private lemma observerCross_add_left (u x y z : MinkowskiVec) :
    observerCross u (x + y) z = observerCross u x z + observerCross u y z := by
  rw [map_add, LinearMap.add_apply]

private lemma observerCross_sub_left (u x y z : MinkowskiVec) :
    observerCross u (x - y) z = observerCross u x z - observerCross u y z := by
  rw [map_sub, LinearMap.sub_apply]

private lemma observerCross_smul_left (u : MinkowskiVec) (a : ℝ) (x y : MinkowskiVec) :
    observerCross u (a • x) y = a • observerCross u x y := by
  rw [map_smul, LinearMap.smul_apply]

private lemma observerCross_add_right (u x y z : MinkowskiVec) :
    observerCross u x (y + z) = observerCross u x y + observerCross u x z := by
  rw [map_add]

private lemma observerCross_smul_right (u x : MinkowskiVec) (a : ℝ) (y : MinkowskiVec) :
    observerCross u x (a • y) = a • observerCross u x y := by
  rw [map_smul]

private lemma electricPart_sub (u : MinkowskiVec) (S T : ⋀[ℝ]^2 MinkowskiVec) :
    electricPart u (S - T) = electricPart u S - electricPart u T := by
  simp only [electricPart_def, map_sub]; abel

private lemma magneticPart_sub (u : MinkowskiVec) (S T : ⋀[ℝ]^2 MinkowskiVec) :
    magneticPart u (S - T) = magneticPart u S - magneticPart u T := by
  simp only [magneticPart_def, map_sub]; abel

private lemma one_div_sqrt_mul_self {x : ℝ} (hx : 0 ≤ x) :
    (1 / √x) * (1 / √x) = x⁻¹ := by
  rw [one_div, ← mul_inv, Real.mul_self_sqrt hx]

/-! ## Regular and Singular Two-Forms and Eigenvalues -/

/-- A 2-form `S` is **regular** if `invariantA S ^ 2 + invariantB S ^ 2 > 0`. -/
def IsRegularTwoForm (S : ⋀[ℝ]^2 MinkowskiVec) : Prop :=
  0 < invariantA S ^ 2 + invariantB S ^ 2

theorem isRegularTwoForm_def (S : ⋀[ℝ]^2 MinkowskiVec) :
    IsRegularTwoForm S ↔ 0 < invariantA S ^ 2 + invariantB S ^ 2 := by rfl

theorem isRegularTwoForm_iff_ne_zero (S : ⋀[ℝ]^2 MinkowskiVec) :
    IsRegularTwoForm S ↔ invariantA S ≠ 0 ∨ invariantB S ≠ 0 := by
  rw [isRegularTwoForm_def]
  constructor
  · intro h
    by_contra h0
    push Not at h0
    rw [h0.1, h0.2] at h
    norm_num at h
  · intro h
    rcases h with hA | hB
    · linarith [sq_pos_of_ne_zero hA, sq_nonneg (invariantB S)]
    · linarith [sq_nonneg (invariantA S), sq_pos_of_ne_zero hB]

/-- A 2-form `S` is **singular** if both quadratic invariants vanish (`A = 0` and `B = 0`). -/
def IsSingularTwoForm (S : ⋀[ℝ]^2 MinkowskiVec) : Prop :=
  invariantA S = 0 ∧ invariantB S = 0

theorem isSingularTwoForm_def (S : ⋀[ℝ]^2 MinkowskiVec) :
    IsSingularTwoForm S ↔ invariantA S = 0 ∧ invariantB S = 0 := by rfl

theorem isSingularTwoForm_iff_not_regular (S : ⋀[ℝ]^2 MinkowskiVec) :
    IsSingularTwoForm S ↔ ¬ IsRegularTwoForm S := by
  rw [isSingularTwoForm_def, isRegularTwoForm_iff_ne_zero]
  push Not
  rfl

theorem isRegularTwoForm_ne_zero {S : ⋀[ℝ]^2 MinkowskiVec} (hS : IsRegularTwoForm S) :
    S ≠ 0 := by
  rintro rfl
  have hA : invariantA (0 : ⋀[ℝ]^2 MinkowskiVec) = 0 := by simp [invariantA_eq]
  have hB : invariantB (0 : ⋀[ℝ]^2 MinkowskiVec) = 0 := by simp [invariantB_eq]
  rw [isRegularTwoForm_def, hA, hB] at hS
  norm_num at hS

/-- Canonical non-negative magnitude `|α| = √((√(A^2 + B^2) + A) / 2)`. -/
noncomputable def eigenModAlpha (S : ⋀[ℝ]^2 MinkowskiVec) : ℝ :=
  √((√(invariantA S ^ 2 + invariantB S ^ 2) + invariantA S) / 2)

theorem eigenModAlpha_def (S : ⋀[ℝ]^2 MinkowskiVec) :
    eigenModAlpha S = √((√(invariantA S ^ 2 + invariantB S ^ 2) + invariantA S) / 2) := by rfl

theorem eigenModAlpha_nonneg (S : ⋀[ℝ]^2 MinkowskiVec) : 0 ≤ eigenModAlpha S :=
  Real.sqrt_nonneg _

/-- Canonical non-negative magnitude `|β| = √((√(A^2 + B^2) - A) / 2)`. -/
noncomputable def eigenModBeta (S : ⋀[ℝ]^2 MinkowskiVec) : ℝ :=
  √((√(invariantA S ^ 2 + invariantB S ^ 2) - invariantA S) / 2)

theorem eigenModBeta_def (S : ⋀[ℝ]^2 MinkowskiVec) :
    eigenModBeta S = √((√(invariantA S ^ 2 + invariantB S ^ 2) - invariantA S) / 2) := by rfl

theorem eigenModBeta_nonneg (S : ⋀[ℝ]^2 MinkowskiVec) : 0 ≤ eigenModBeta S :=
  Real.sqrt_nonneg _

/-- Canonical signed eigenvalue parameter `α ≥ 0` satisfying `α^2 - β^2 = A` and
`-2 α β = B`. -/
noncomputable def eigenAlpha (S : ⋀[ℝ]^2 MinkowskiVec) : ℝ :=
  eigenModAlpha S

theorem eigenAlpha_def (S : ⋀[ℝ]^2 MinkowskiVec) :
    eigenAlpha S = eigenModAlpha S := by rfl

/-- Canonical signed eigenvalue parameter `β` satisfying `α^2 - β^2 = A` and `-2 α β = B`. -/
noncomputable def eigenBeta (S : ⋀[ℝ]^2 MinkowskiVec) : ℝ :=
  (if invariantB S ≤ 0 then 1 else -1) * eigenModBeta S

theorem eigenBeta_def (S : ⋀[ℝ]^2 MinkowskiVec) :
    eigenBeta S = (if invariantB S ≤ 0 then 1 else -1) * eigenModBeta S := by rfl

private lemma abs_invariantA_le_norm (S : ⋀[ℝ]^2 MinkowskiVec) :
    |invariantA S| ≤ √(invariantA S ^ 2 + invariantB S ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (invariantB S)))

private lemma eigenModAlpha_sq (S : ⋀[ℝ]^2 MinkowskiVec) :
    eigenModAlpha S ^ 2 = (√(invariantA S ^ 2 + invariantB S ^ 2) + invariantA S) / 2 := by
  rw [eigenModAlpha_def]
  apply Real.sq_sqrt
  have hle := abs_invariantA_le_norm S
  linarith [neg_abs_le (invariantA S)]

private lemma eigenModBeta_sq (S : ⋀[ℝ]^2 MinkowskiVec) :
    eigenModBeta S ^ 2 = (√(invariantA S ^ 2 + invariantB S ^ 2) - invariantA S) / 2 := by
  rw [eigenModBeta_def]
  apply Real.sq_sqrt
  have hle := abs_invariantA_le_norm S
  linarith [le_abs_self (invariantA S)]

theorem eigenAlpha_sq_sub_eigenBeta_sq (S : ⋀[ℝ]^2 MinkowskiVec) :
    eigenAlpha S ^ 2 - eigenBeta S ^ 2 = invariantA S := by
  rw [eigenAlpha_def, eigenBeta_def]
  have hβ : ((if invariantB S ≤ 0 then (1 : ℝ) else -1) * eigenModBeta S) ^ 2 =
      eigenModBeta S ^ 2 := by
    split_ifs <;> ring
  rw [hβ, eigenModAlpha_sq, eigenModBeta_sq]
  ring

theorem eigenAlpha_sq_add_eigenBeta_sq (S : ⋀[ℝ]^2 MinkowskiVec) :
    eigenAlpha S ^ 2 + eigenBeta S ^ 2 = √(invariantA S ^ 2 + invariantB S ^ 2) := by
  rw [eigenAlpha_def, eigenBeta_def]
  have hβ : ((if invariantB S ≤ 0 then (1 : ℝ) else -1) * eigenModBeta S) ^ 2 =
      eigenModBeta S ^ 2 := by
    split_ifs <;> ring
  rw [hβ, eigenModAlpha_sq, eigenModBeta_sq]
  ring

theorem neg_two_mul_eigenAlpha_mul_eigenBeta (S : ⋀[ℝ]^2 MinkowskiVec) :
    -2 * eigenAlpha S * eigenBeta S = invariantB S := by
  have hsq : (2 * eigenModAlpha S * eigenModBeta S) ^ 2 = |invariantB S| ^ 2 := by
    have hrad : √(invariantA S ^ 2 + invariantB S ^ 2) ^ 2 =
        invariantA S ^ 2 + invariantB S ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    calc (2 * eigenModAlpha S * eigenModBeta S) ^ 2
        = 4 * eigenModAlpha S ^ 2 * eigenModBeta S ^ 2 := by ring
      _ = 4 * ((√(invariantA S ^ 2 + invariantB S ^ 2) + invariantA S) / 2) *
            ((√(invariantA S ^ 2 + invariantB S ^ 2) - invariantA S) / 2) := by
          rw [eigenModAlpha_sq, eigenModBeta_sq]
      _ = √(invariantA S ^ 2 + invariantB S ^ 2) ^ 2 - invariantA S ^ 2 := by ring
      _ = invariantB S ^ 2 := by rw [hrad]; ring
      _ = |invariantB S| ^ 2 := (sq_abs (invariantB S)).symm
  have hnonneg : 0 ≤ 2 * eigenModAlpha S * eigenModBeta S :=
    mul_nonneg (mul_nonneg (by norm_num) (eigenModAlpha_nonneg S)) (eigenModBeta_nonneg S)
  have hprod : 2 * eigenModAlpha S * eigenModBeta S = |invariantB S| := by
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq hnonneg, Real.sqrt_sq (abs_nonneg _)] at h1
  rw [eigenAlpha_def, eigenBeta_def]
  by_cases hB : invariantB S ≤ 0
  · simp only [hB, ↓reduceIte, one_mul]
    calc -2 * eigenModAlpha S * eigenModBeta S
        = -(2 * eigenModAlpha S * eigenModBeta S) := by ring
      _ = -|invariantB S| := by rw [hprod]
      _ = invariantB S := by rw [abs_of_nonpos hB, neg_neg]
  · simp only [hB, ↓reduceIte, neg_one_mul]
    calc -2 * eigenModAlpha S * -eigenModBeta S
        = 2 * eigenModAlpha S * eigenModBeta S := by ring
      _ = |invariantB S| := hprod
      _ = invariantB S := abs_of_pos (lt_of_not_ge hB)

theorem abs_eq_eigenMod_of_invariantA_invariantB {S : ⋀[ℝ]^2 MinkowskiVec} {α β : ℝ}
    (hA : α ^ 2 - β ^ 2 = invariantA S) (hB : -2 * α * β = invariantB S) :
    |α| = eigenModAlpha S ∧ |β| = eigenModBeta S := by
  have hsumsq : (α ^ 2 + β ^ 2) ^ 2 = invariantA S ^ 2 + invariantB S ^ 2 := by
    rw [← hA, ← hB]; ring
  have hsum : α ^ 2 + β ^ 2 = √(invariantA S ^ 2 + invariantB S ^ 2) := by
    have h1 := congrArg Real.sqrt hsumsq
    rwa [Real.sqrt_sq (add_nonneg (sq_nonneg α) (sq_nonneg β))] at h1
  have hαsq : α ^ 2 = eigenModAlpha S ^ 2 := by rw [eigenModAlpha_sq]; linarith
  have hβsq : β ^ 2 = eigenModBeta S ^ 2 := by rw [eigenModBeta_sq]; linarith
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq_eq_abs, hαsq, Real.sqrt_sq (eigenModAlpha_nonneg S)]
  · rw [← Real.sqrt_sq_eq_abs, hβsq, Real.sqrt_sq (eigenModBeta_nonneg S)]

/-! ## Basis-Free Interior Product, Hodge Star, and Regular Form Identities -/

private lemma minkowskiBilin_wedgeOne_hodgeStarTwo_wedgeOne_left (a b c : MinkowskiVec) :
    minkowskiBilin.exteriorPower 2 (wedgeOne a c) (hodgeStarTwo (wedgeOne a b)) = 0 := by
  have hsym := (isSymm_minkowskiBilin.exteriorPower 2).eq (wedgeOne a c)
    (hodgeStarTwo (wedgeOne a b))
  simp only [RingHom.id_apply] at hsym
  have hs : exteriorPower.hodgeStar minkowskiBilin bijective_minkowskiBilin minkowskiVol
      (by rw [finrank_minkowskiVec]) = hodgeStarTwo := by rw [hodgeStarTwo_def]
  rw [hsym, ← hs, exteriorPower_hodgeStar_apply]
  have hz : (wedgeOne a b : ExteriorAlgebra ℝ MinkowskiVec) *
      (wedgeOne a c : ExteriorAlgebra ℝ MinkowskiVec) =
      ((0 : ⋀[ℝ]^(Module.finrank ℝ MinkowskiVec) MinkowskiVec) :
        ExteriorAlgebra ℝ MinkowskiVec) := by
    have hw := exteriorPower.wedge_ιMulti (R := ℝ) (M := MinkowskiVec) ![a, b] ![a, c]
    have hval := congrArg Subtype.val hw
    simp only [exteriorPower.coe_wedge, exteriorPower.ιMulti_apply_coe] at hval
    have happ : Fin.append ![a, b] ![a, c] = ![a, b, a, c] := by
      funext i; fin_cases i <;> rfl
    rw [happ] at hval
    rw [wedgeOne_apply, wedgeOne_apply, exteriorPower.ιMulti_apply_coe,
      exteriorPower.ιMulti_apply_coe, hval, ZeroMemClass.coe_zero]
    exact AlternatingMap.map_eq_zero_of_eq _ ![a, b, a, c] (i := 0) (j := 2) rfl (by decide)
  rw [wedgePairing_apply_eq_of_coe_mul_eq minkowskiVol (by rw [finrank_minkowskiVec]) _ _ 0 hz,
    map_zero]

theorem interiorProd_hodgeStarTwo_wedgeOne_left (a b : MinkowskiVec) :
    interiorProd a (hodgeStarTwo (wedgeOne a b)) = 0 := by
  apply bijective_minkowskiBilin.1
  refine LinearMap.ext fun w ↦ ?_
  rw [map_zero, LinearMap.zero_apply, minkowskiBilin_comm, minkowskiBilin_interiorProd]
  exact minkowskiBilin_wedgeOne_hodgeStarTwo_wedgeOne_left a b w

theorem interiorProd_hodgeStarTwo_wedgeOne_right (a b : MinkowskiVec) :
    interiorProd b (hodgeStarTwo (wedgeOne a b)) = 0 := by
  rw [← neg_neg (wedgeOne a b), ← wedgeOne_swap a b, map_neg, map_neg,
    interiorProd_hodgeStarTwo_wedgeOne_left, neg_zero]

theorem magneticPart_wedgeOne (u x y : MinkowskiVec) :
    magneticPart u (wedgeOne x y) = observerCross u x y := by
  apply bijective_minkowskiBilin.1
  refine LinearMap.ext fun w ↦ ?_
  rw [magneticPart_def, map_neg, LinearMap.neg_apply, minkowskiBilin_comm,
    minkowskiBilin_interiorProd]
  have hsym := (isSymm_minkowskiBilin.exteriorPower 2).eq (wedgeOne u w)
    (hodgeStarTwo (wedgeOne x y))
  simp only [RingHom.id_apply] at hsym
  have hs : exteriorPower.hodgeStar minkowskiBilin bijective_minkowskiBilin minkowskiVol
      (by rw [finrank_minkowskiVec]) = hodgeStarTwo := by rw [hodgeStarTwo_def]
  rw [hsym, ← hs, exteriorPower_hodgeStar_apply]
  let z : ⋀[ℝ]^(Module.finrank ℝ MinkowskiVec) MinkowskiVec :=
    LinearEquiv.ofEq (⋀[ℝ]^4 MinkowskiVec) (⋀[ℝ]^(Module.finrank ℝ MinkowskiVec) MinkowskiVec)
      (congrArg (⋀[ℝ]^· MinkowskiVec) finrank_minkowskiVec.symm)
      (exteriorPower.ιMulti ℝ 4 ![x, y, u, w])
  have hz : (wedgeOne x y : ExteriorAlgebra ℝ MinkowskiVec) *
      (wedgeOne u w : ExteriorAlgebra ℝ MinkowskiVec) = (z : ExteriorAlgebra ℝ MinkowskiVec) := by
    have hw := exteriorPower.wedge_ιMulti (R := ℝ) (M := MinkowskiVec) ![x, y] ![u, w]
    have hval := congrArg Subtype.val hw
    simp only [exteriorPower.coe_wedge, exteriorPower.ιMulti_apply_coe] at hval
    have happ : Fin.append ![x, y] ![u, w] = ![x, y, u, w] := by
      funext i; fin_cases i <;> rfl
    rw [happ] at hval
    rw [wedgeOne_apply, wedgeOne_apply, exteriorPower.ιMulti_apply_coe,
      exteriorPower.ιMulti_apply_coe, hval]
    simp only [z, exteriorPower.ofEq_ιMulti finrank_minkowskiVec.symm,
      exteriorPower.ιMulti_apply_coe, TauCeti.ExteriorAlgebra.ιMulti_comp_cast]
  rw [wedgePairing_apply_eq_of_coe_mul_eq minkowskiVol (by rw [finrank_minkowskiVec]) _ _ z hz,
    minkowskiVol_ofEq_ιMulti, neg_neg, minkowskiBilin_observerCross_eq_vol]
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 0 3
  have hperm : (![x, y, u, w] : Fin 4 → MinkowskiVec) = ![w, u, x, y] ∘ σ := by
    funext i; fin_cases i <;> rfl
  rw [hperm, minkowskiBasis.det.map_perm, Units.smul_def, Equiv.Perm.sign_mul,
    Equiv.Perm.sign_mul]
  simp [Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3),
    Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2),
    Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 3)]

theorem hodgeStarTwo_regular_form (α β : ℝ) (l n : MinkowskiVec) :
    hodgeStarTwo (α • wedgeOne n l + β • hodgeStarTwo (wedgeOne n l)) =
      β • wedgeOne l n - α • hodgeStarTwo (wedgeOne l n) := by
  rw [map_add, map_smul, map_smul, hodgeStarTwo_hodgeStarTwo, wedgeOne_swap l n, map_neg,
    smul_neg, neg_neg]
  module

theorem regular_form_interiorProd_left {l n : MinkowskiVec} (hl : minkowskiBilin l l = 0)
    (hln : minkowskiBilin l n = -1) (α β : ℝ) :
    interiorProd l (α • wedgeOne n l + β • hodgeStarTwo (wedgeOne n l)) = (-α) • l := by
  rw [map_add, map_smul, map_smul, interiorProd_wedgeOne,
    interiorProd_hodgeStarTwo_wedgeOne_right, hl, hln, smul_zero, add_zero]
  module

theorem regular_form_interiorProd_right {l n : MinkowskiVec} (hn : minkowskiBilin n n = 0)
    (hln : minkowskiBilin l n = -1) (α β : ℝ) :
    interiorProd n (α • wedgeOne n l + β • hodgeStarTwo (wedgeOne n l)) = α • n := by
  rw [map_add, map_smul, map_smul, interiorProd_wedgeOne,
    interiorProd_hodgeStarTwo_wedgeOne_left, hn, minkowskiBilin_comm n l, hln,
    smul_zero, add_zero]
  module

theorem regular_form_hodgeStar_interiorProd_left {l n : MinkowskiVec}
    (hl : minkowskiBilin l l = 0) (hln : minkowskiBilin l n = -1) (α β : ℝ) :
    interiorProd l (hodgeStarTwo (α • wedgeOne n l + β • hodgeStarTwo (wedgeOne n l))) =
      β • l := by
  rw [hodgeStarTwo_regular_form, map_sub, map_smul, map_smul, interiorProd_wedgeOne,
    interiorProd_hodgeStarTwo_wedgeOne_left, hl, hln, smul_zero, sub_zero]
  module

theorem regular_form_hodgeStar_interiorProd_right {l n : MinkowskiVec}
    (hn : minkowskiBilin n n = 0) (hln : minkowskiBilin l n = -1) (α β : ℝ) :
    interiorProd n (hodgeStarTwo (α • wedgeOne n l + β • hodgeStarTwo (wedgeOne n l))) =
      (-β) • n := by
  rw [hodgeStarTwo_regular_form, map_sub, map_smul, map_smul, interiorProd_wedgeOne,
    interiorProd_hodgeStarTwo_wedgeOne_right, hn, minkowskiBilin_comm n l, hln,
    smul_zero, sub_zero]
  module

private lemma minkowskiBilin_exteriorPower_wedgeOne_null {l n : MinkowskiVec}
    (hl : minkowskiBilin l l = 0) (hn : minkowskiBilin n n = 0) (hln : minkowskiBilin l n = -1) :
    minkowskiBilin.exteriorPower 2 (wedgeOne n l) (wedgeOne n l) = -1 := by
  rw [wedgeOne_apply, LinearMap.BilinForm.exteriorPower_ιMulti_ιMulti, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hn, hl,
    minkowskiBilin_comm n l, hln]
  ring

theorem regular_form_invariantA {l n : MinkowskiVec} (hl : minkowskiBilin l l = 0)
    (hn : minkowskiBilin n n = 0) (hln : minkowskiBilin l n = -1) (α β : ℝ) :
    invariantA (α • wedgeOne n l + β • hodgeStarTwo (wedgeOne n l)) = α ^ 2 - β ^ 2 := by
  have h11 := minkowskiBilin_exteriorPower_wedgeOne_null hl hn hln
  have h12 := minkowskiBilin_wedgeOne_hodgeStarTwo_wedgeOne_left n l l
  have h21 : minkowskiBilin.exteriorPower 2 (hodgeStarTwo (wedgeOne n l)) (wedgeOne n l) = 0 := by
    have hsym := (isSymm_minkowskiBilin.exteriorPower 2).eq (hodgeStarTwo (wedgeOne n l))
      (wedgeOne n l)
    simpa [RingHom.id_apply, h12] using hsym
  have h22 : minkowskiBilin.exteriorPower 2 (hodgeStarTwo (wedgeOne n l))
      (hodgeStarTwo (wedgeOne n l)) = 1 := by
    rw [minkowskiBilin_exteriorPower_hodgeStarTwo, h11, neg_neg]
  rw [invariantA_eq]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    h11, h12, h21, h22]
  ring

theorem regular_form_invariantB {l n : MinkowskiVec} (hl : minkowskiBilin l l = 0)
    (hn : minkowskiBilin n n = 0) (hln : minkowskiBilin l n = -1) (α β : ℝ) :
    invariantB (α • wedgeOne n l + β • hodgeStarTwo (wedgeOne n l)) = -2 * α * β := by
  have h11 := minkowskiBilin_exteriorPower_wedgeOne_null hl hn hln
  have h12 := minkowskiBilin_wedgeOne_hodgeStarTwo_wedgeOne_left n l l
  have h21 : minkowskiBilin.exteriorPower 2 (hodgeStarTwo (wedgeOne n l)) (wedgeOne n l) = 0 := by
    have hsym := (isSymm_minkowskiBilin.exteriorPower 2).eq (hodgeStarTwo (wedgeOne n l))
      (wedgeOne n l)
    simpa [RingHom.id_apply, h12] using hsym
  have h22 : minkowskiBilin.exteriorPower 2 (hodgeStarTwo (wedgeOne n l))
      (hodgeStarTwo (wedgeOne n l)) = 1 := by
    rw [minkowskiBilin_exteriorPower_hodgeStarTwo, h11, neg_neg]
  have hdual : hodgeStarTwo (α • wedgeOne n l + β • hodgeStarTwo (wedgeOne n l)) =
      (-β) • wedgeOne n l + α • hodgeStarTwo (wedgeOne n l) := by
    rw [hodgeStarTwo_regular_form, wedgeOne_swap l n, map_neg]
    module
  rw [invariantB_eq, hdual]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    h11, h12, h21, h22]
  ring

/-! ## Section 3: 3+1 Relative Eigenvector Equations -/

private lemma observerTime_add_smul {u v : MinkowskiVec} (hu : IsTimelikeUnit u)
    (huv : minkowskiBilin u v = 0) (a : ℝ) :
    observerTime u (a • u + v) = a := by
  rw [observerTime_def, minkowskiBilin_add_left, minkowskiBilin_smul_left,
    (isTimelikeUnit_def u).mp hu, minkowskiBilin_comm v u, huv]
  ring

private lemma observerSpace_add_smul {u v : MinkowskiVec} (hu : IsTimelikeUnit u)
    (huv : minkowskiBilin u v = 0) (a : ℝ) :
    observerSpace u (a • u + v) = v := by
  rw [observerSpace_def, observerTime_add_smul hu huv a]
  abel

private lemma threeOne_split_eq_iff {u v₁ v₂ : MinkowskiVec} (hu : IsTimelikeUnit u)
    (hv₁ : minkowskiBilin u v₁ = 0) (hv₂ : minkowskiBilin u v₂ = 0) (a₁ a₂ : ℝ) :
    a₁ • u + v₁ = a₂ • u + v₂ ↔ a₁ = a₂ ∧ v₁ = v₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hv⟩ ↦ by rw [ha, hv]⟩
  have ht : observerTime u (a₁ • u + v₁) = observerTime u (a₂ • u + v₂) := congrArg _ h
  rw [observerTime_add_smul hu hv₁, observerTime_add_smul hu hv₂] at ht
  have hs : observerSpace u (a₁ • u + v₁) = observerSpace u (a₂ • u + v₂) := congrArg _ h
  rw [observerSpace_add_smul hu hv₁, observerSpace_add_smul hu hv₂] at hs
  exact ⟨ht, hs⟩

theorem interiorProd_eq_smul_iff_threeOne {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (S : ⋀[ℝ]^2 MinkowskiVec) (x : MinkowskiVec) (c : ℝ) :
    interiorProd x S = c • x ↔
      (-c) * observerTime u x = minkowskiBilin (observerSpace u x) (electricPart u S) ∧
        (-c) • observerSpace u x =
          observerTime u x • electricPart u S +
            observerCross u (observerSpace u x) (magneticPart u S) := by
  have hlhs : interiorProd x S =
      (-minkowskiBilin (observerSpace u x) (electricPart u S)) • u +
        (-(observerTime u x • electricPart u S) -
          observerCross u (observerSpace u x) (magneticPart u S)) := by
    rw [interiorProd_threeOne hu S x]; module
  have hrhs : c • x = (c * observerTime u x) • u + c • observerSpace u x := by
    nth_rw 1 [eq_observerTime_smul_add_observerSpace u x]; module
  have h1 : minkowskiBilin u
      (-(observerTime u x • electricPart u S) -
        observerCross u (observerSpace u x) (magneticPart u S)) = 0 := by
    rw [minkowskiBilin_sub_right, map_neg, minkowskiBilin_smul_right, minkowskiBilin_electricPart,
      minkowskiBilin_observerCross_observer]
    ring
  have h2 : minkowskiBilin u (c • observerSpace u x) = 0 := by
    rw [minkowskiBilin_smul_right, minkowskiBilin_observerSpace hu, mul_zero]
  rw [hlhs, hrhs, threeOne_split_eq_iff hu h1 h2]
  constructor
  · rintro ⟨ht, hs⟩
    refine ⟨by linarith, ?_⟩
    calc (-c) • observerSpace u x = -(c • observerSpace u x) := by module
      _ = -(-(observerTime u x • electricPart u S) -
            observerCross u (observerSpace u x) (magneticPart u S)) := by rw [← hs]
      _ = observerTime u x • electricPart u S +
            observerCross u (observerSpace u x) (magneticPart u S) := by module
  · rintro ⟨ht, hs⟩
    refine ⟨by linarith, ?_⟩
    calc -(observerTime u x • electricPart u S) -
          observerCross u (observerSpace u x) (magneticPart u S)
        = -(observerTime u x • electricPart u S +
            observerCross u (observerSpace u x) (magneticPart u S)) := by module
      _ = -((-c) • observerSpace u x) := by rw [← hs]
      _ = c • observerSpace u x := by module

theorem interiorProd_hodgeStarTwo_eq_smul_iff_threeOne {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (S : ⋀[ℝ]^2 MinkowskiVec) (x : MinkowskiVec) (c : ℝ) :
    interiorProd x (hodgeStarTwo S) = c • x ↔
      (-c) * observerTime u x = minkowskiBilin (observerSpace u x) (magneticPart u S) ∧
        (-c) • observerSpace u x =
          observerTime u x • magneticPart u S -
            observerCross u (observerSpace u x) (electricPart u S) := by
  have h := interiorProd_eq_smul_iff_threeOne hu (hodgeStarTwo S) x c
  rwa [electricPart_hodgeStarTwo, magneticPart_hodgeStarTwo, map_neg, ← sub_eq_add_neg] at h

theorem interiorProd_eq_zero_iff_threeOne {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (S : ⋀[ℝ]^2 MinkowskiVec) (x : MinkowskiVec) :
    interiorProd x S = 0 ↔
      minkowskiBilin (observerSpace u x) (electricPart u S) = 0 ∧
        observerTime u x • electricPart u S +
          observerCross u (observerSpace u x) (magneticPart u S) = 0 := by
  have h := interiorProd_eq_smul_iff_threeOne hu S x 0
  rw [zero_smul, neg_zero, zero_mul, zero_smul] at h
  exact h.trans (and_congr eq_comm eq_comm)

theorem interiorProd_hodgeStarTwo_eq_zero_iff_threeOne {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (S : ⋀[ℝ]^2 MinkowskiVec) (x : MinkowskiVec) :
    interiorProd x (hodgeStarTwo S) = 0 ↔
      minkowskiBilin (observerSpace u x) (magneticPart u S) = 0 ∧
        observerTime u x • magneticPart u S -
          observerCross u (observerSpace u x) (electricPart u S) = 0 := by
  have h := interiorProd_hodgeStarTwo_eq_smul_iff_threeOne hu S x 0
  rw [zero_smul, neg_zero, zero_mul, zero_smul] at h
  exact h.trans (and_congr eq_comm eq_comm)

theorem interiorProd_neg_smul_iff_threeOne {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (S : ⋀[ℝ]^2 MinkowskiVec) (l : MinkowskiVec) (α : ℝ) :
    interiorProd l S = (-α) • l ↔
      α * observerTime u l = minkowskiBilin (observerSpace u l) (electricPart u S) ∧
        α • observerSpace u l =
          observerTime u l • electricPart u S +
            observerCross u (observerSpace u l) (magneticPart u S) := by
  simpa using interiorProd_eq_smul_iff_threeOne hu S l (-α)

theorem interiorProd_smul_iff_threeOne {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (S : ⋀[ℝ]^2 MinkowskiVec) (n : MinkowskiVec) (α : ℝ) :
    interiorProd n S = α • n ↔
      α * observerTime u n = -minkowskiBilin (observerSpace u n) (electricPart u S) ∧
        α • observerSpace u n =
          -(observerTime u n • electricPart u S) -
            observerCross u (observerSpace u n) (magneticPart u S) := by
  rw [interiorProd_eq_smul_iff_threeOne hu S n α]
  constructor <;> rintro ⟨ht, hs⟩ <;> refine ⟨by linarith, ?_⟩
  · calc α • observerSpace u n = -((-α) • observerSpace u n) := by module
      _ = -(observerTime u n • electricPart u S +
            observerCross u (observerSpace u n) (magneticPart u S)) := by rw [hs]
      _ = -(observerTime u n • electricPart u S) -
            observerCross u (observerSpace u n) (magneticPart u S) := by module
  · calc (-α) • observerSpace u n = -(α • observerSpace u n) := by module
      _ = -(-(observerTime u n • electricPart u S) -
            observerCross u (observerSpace u n) (magneticPart u S)) := by rw [hs]
      _ = observerTime u n • electricPart u S +
            observerCross u (observerSpace u n) (magneticPart u S) := by module

theorem interiorProd_hodgeStarTwo_smul_iff_threeOne {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (S : ⋀[ℝ]^2 MinkowskiVec) (l : MinkowskiVec) (β : ℝ) :
    interiorProd l (hodgeStarTwo S) = β • l ↔
      (-β) * observerTime u l = minkowskiBilin (observerSpace u l) (magneticPart u S) ∧
        (-β) • observerSpace u l =
          observerTime u l • magneticPart u S -
            observerCross u (observerSpace u l) (electricPart u S) :=
  interiorProd_hodgeStarTwo_eq_smul_iff_threeOne hu S l β

theorem interiorProd_hodgeStarTwo_neg_smul_iff_threeOne {u : MinkowskiVec} (hu : IsTimelikeUnit u)
    (S : ⋀[ℝ]^2 MinkowskiVec) (n : MinkowskiVec) (β : ℝ) :
    interiorProd n (hodgeStarTwo S) = (-β) • n ↔
      (-β) * observerTime u n = -minkowskiBilin (observerSpace u n) (magneticPart u S) ∧
        (-β) • observerSpace u n =
          -(observerTime u n • magneticPart u S) +
            observerCross u (observerSpace u n) (electricPart u S) := by
  rw [interiorProd_hodgeStarTwo_eq_smul_iff_threeOne hu S n (-β)]
  constructor <;> rintro ⟨ht, hs⟩ <;> refine ⟨by linarith, ?_⟩
  · calc (-β) • observerSpace u n = -((- -β) • observerSpace u n) := by module
      _ = -(observerTime u n • magneticPart u S -
            observerCross u (observerSpace u n) (electricPart u S)) := by rw [hs]
      _ = -(observerTime u n • magneticPart u S) +
            observerCross u (observerSpace u n) (electricPart u S) := by module
  · calc - -β • observerSpace u n = -((-β) • observerSpace u n) := by module
      _ = -(-(observerTime u n • magneticPart u S) +
            observerCross u (observerSpace u n) (electricPart u S)) := by rw [hs]
      _ = observerTime u n • magneticPart u S -
            observerCross u (observerSpace u n) (electricPart u S) := by module

/-! ## Regular and Singular Eigenstructure Characterization Theorems -/

private lemma lorentzForm_eq_neg_minkowskiBilin (x y : MinkowskiVec) :
    LinearMap.BilinForm.lorentzForm ℝ 3 x y = -minkowskiBilin x y := by
  rw [minkowskiBilin_def, LinearMap.neg_apply, LinearMap.neg_apply, neg_neg]

private lemma exists_smul_eq_of_minkowskiBilin_isotropic {u v : MinkowskiVec}
    (huu : minkowskiBilin u u = 0) (hvv : minkowskiBilin v v = 0)
    (huv : minkowskiBilin u v = 0) (hu : u ≠ 0) :
    ∃ c : ℝ, v = c • u :=
  (LinearMap.BilinForm.hasHodgeIndexAt_lorentzForm ℝ 3).exists_smul_eq_of_isotropic
    (LinearMap.BilinForm.isSymm_lorentzForm ℝ 3)
    (by rw [lorentzForm_eq_neg_minkowskiBilin, huu, neg_zero])
    (by rw [lorentzForm_eq_neg_minkowskiBilin, hvv, neg_zero])
    (by rw [lorentzForm_eq_neg_minkowskiBilin, huv, neg_zero]) hu

private lemma minkowskiBilin_nonneg_of_orth_timelikeUnit {u v : MinkowskiVec}
    (hu : IsTimelikeUnit u) (huv : minkowskiBilin u v = 0) :
    0 ≤ minkowskiBilin v v := by
  have hHu : (LinearMap.BilinForm.lorentzForm ℝ 3).HasHodgeIndexAt u :=
    (LinearMap.BilinForm.hasHodgeIndexAt_lorentzForm ℝ 3).of_self_pos
      (LinearMap.BilinForm.isSymm_lorentzForm ℝ 3)
      (by rw [lorentzForm_eq_neg_minkowskiBilin, (isTimelikeUnit_def u).mp hu]; norm_num)
  have hmem : v ∈ (LinearMap.BilinForm.lorentzForm ℝ 3).primitiveSubmodule u :=
    LinearMap.BilinForm.mem_primitiveSubmodule_iff.mpr
      (by rw [lorentzForm_eq_neg_minkowskiBilin, huv, neg_zero])
  have hle := hHu.nonpos_of_mem hmem
  rw [lorentzForm_eq_neg_minkowskiBilin] at hle
  linarith

private lemma eq_zero_of_orth_timelikeUnit_of_norm_eq_zero {u v : MinkowskiVec}
    (hu : IsTimelikeUnit u) (huv : minkowskiBilin u v = 0) (hvv : minkowskiBilin v v = 0) :
    v = 0 := by
  have hHu : (LinearMap.BilinForm.lorentzForm ℝ 3).HasHodgeIndexAt u :=
    (LinearMap.BilinForm.hasHodgeIndexAt_lorentzForm ℝ 3).of_self_pos
      (LinearMap.BilinForm.isSymm_lorentzForm ℝ 3)
      (by rw [lorentzForm_eq_neg_minkowskiBilin, (isTimelikeUnit_def u).mp hu]; norm_num)
  have hmem : v ∈ (LinearMap.BilinForm.lorentzForm ℝ 3).primitiveSubmodule u :=
    LinearMap.BilinForm.mem_primitiveSubmodule_iff.mpr
      (by rw [lorentzForm_eq_neg_minkowskiBilin, huv, neg_zero])
  exact hHu.eq_zero_of_mem_of_norm_eq_zero hmem
    (by rw [lorentzForm_eq_neg_minkowskiBilin, hvv, neg_zero])

theorem null_eigenvecs_of_regular_rels {S : ⋀[ℝ]^2 MinkowskiVec} {l n : MinkowskiVec} {α β : ℝ}
    (hl : l ≠ 0) (hn : n ≠ 0) (hab : α ^ 2 + β ^ 2 ≠ 0)
    (hlS : interiorProd l S = (-α) • l) (hnS : interiorProd n S = α • n)
    (hlstar : interiorProd l (hodgeStarTwo S) = β • l)
    (hnstar : interiorProd n (hodgeStarTwo S) = (-β) • n) :
    minkowskiBilin l l = 0 ∧ minkowskiBilin n n = 0 ∧ minkowskiBilin l n ≠ 0 := by
  have hαβ : α ≠ 0 ∨ β ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hab (by simp [h0.1, h0.2])
  have hll : minkowskiBilin l l = 0 := by
    have h1 : (-α) * minkowskiBilin l l = 0 := by
      have h := minkowskiBilin_interiorProd_self l S
      rwa [hlS, minkowskiBilin_smul_right] at h
    have h2 : β * minkowskiBilin l l = 0 := by
      have h := minkowskiBilin_interiorProd_self l (hodgeStarTwo S)
      rwa [hlstar, minkowskiBilin_smul_right] at h
    rcases hαβ with hα | hβ
    · exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr hα)
    · exact (mul_eq_zero.mp h2).resolve_left hβ
  have hnn : minkowskiBilin n n = 0 := by
    have h1 : α * minkowskiBilin n n = 0 := by
      have h := minkowskiBilin_interiorProd_self n S
      rwa [hnS, minkowskiBilin_smul_right] at h
    have h2 : (-β) * minkowskiBilin n n = 0 := by
      have h := minkowskiBilin_interiorProd_self n (hodgeStarTwo S)
      rwa [hnstar, minkowskiBilin_smul_right] at h
    rcases hαβ with hα | hβ
    · exact (mul_eq_zero.mp h1).resolve_left hα
    · exact (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr hβ)
  refine ⟨hll, hnn, fun hln ↦ ?_⟩
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_minkowskiBilin_isotropic hll hnn hln hl
  have hc : c ≠ 0 := by
    rintro rfl
    exact hn (zero_smul ℝ l)
  have hS_eq : (2 * c * α) • l = 0 := by
    have hs1 : interiorProd (c • l) S = (c * (-α)) • l := by
      rw [map_smul, LinearMap.smul_apply, hlS, smul_smul]
    rw [hnS, smul_smul] at hs1
    calc (2 * c * α) • l = (α * c) • l - (c * (-α)) • l := by module
      _ = 0 := by rw [hs1, sub_self]
  have hstar_eq : (2 * c * β) • l = 0 := by
    have hs2 : interiorProd (c • l) (hodgeStarTwo S) = (c * β) • l := by
      rw [map_smul, LinearMap.smul_apply, hlstar, smul_smul]
    rw [hnstar, smul_smul] at hs2
    calc (2 * c * β) • l = (c * β) • l - ((-β) * c) • l := by module
      _ = 0 := by rw [hs2, sub_self]
  have hα0 : α = 0 := by
    have h0 := (smul_eq_zero.mp hS_eq).resolve_right hl
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num) hc)
  have hβ0 : β = 0 := by
    have h0 := (smul_eq_zero.mp hstar_eq).resolve_right hl
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num) hc)
  exact hab (by simp [hα0, hβ0])

private lemma isTimelikeUnit_sqrt_two_inv_add {l n : MinkowskiVec}
    (hl : minkowskiBilin l l = 0) (hn : minkowskiBilin n n = 0) (hln : minkowskiBilin l n = -1) :
    IsTimelikeUnit ((1 / √2 : ℝ) • (l + n)) := by
  rw [isTimelikeUnit_def, minkowskiBilin_smul_left, minkowskiBilin_smul_right,
    minkowskiBilin_add_left, minkowskiBilin_add_right, minkowskiBilin_add_right, hl, hn,
    minkowskiBilin_comm n l, hln]
  calc (1 / √2 : ℝ) * ((1 / √2 : ℝ) * (0 + -1 + (-1 + 0)))
      = ((1 / √2 : ℝ) * (1 / √2 : ℝ)) * (-2) := by ring
    _ = ((2 : ℝ)⁻¹) * (-2) := by rw [one_div_sqrt_mul_self (by norm_num)]
    _ = -1 := by norm_num

theorem canonical_form_of_eigen_rels {S : ⋀[ℝ]^2 MinkowskiVec} {l n : MinkowskiVec} {α β : ℝ}
    (hll : minkowskiBilin l l = 0) (hnn : minkowskiBilin n n = 0) (hln : minkowskiBilin l n = -1)
    (hlS : interiorProd l S = (-α) • l) (hnS : interiorProd n S = α • n)
    (hlstar : interiorProd l (hodgeStarTwo S) = β • l)
    (hnstar : interiorProd n (hodgeStarTwo S) = (-β) • n) :
    S = α • wedgeOne n l + β • hodgeStarTwo (wedgeOne n l) := by
  let S₀ : ⋀[ℝ]^2 MinkowskiVec := α • wedgeOne n l + β • hodgeStarTwo (wedgeOne n l)
  let T : ⋀[ℝ]^2 MinkowskiVec := S - S₀
  have hlT : interiorProd l T = 0 := by
    rw [map_sub, hlS, regular_form_interiorProd_left hll hln α β, sub_self]
  have hnT : interiorProd n T = 0 := by
    rw [map_sub, hnS, regular_form_interiorProd_right hnn hln α β, sub_self]
  have hlTstar : interiorProd l (hodgeStarTwo T) = 0 := by
    rw [map_sub, map_sub, hlstar, regular_form_hodgeStar_interiorProd_left hll hln α β, sub_self]
  have hnTstar : interiorProd n (hodgeStarTwo T) = 0 := by
    rw [map_sub, map_sub, hnstar, regular_form_hodgeStar_interiorProd_right hnn hln α β, sub_self]
  let u : MinkowskiVec := (1 / √2 : ℝ) • (l + n)
  have hu : IsTimelikeUnit u := isTimelikeUnit_sqrt_two_inv_add hll hnn hln
  have heT : electricPart u T = 0 := by
    rw [electricPart_def]
    simp only [u, map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply, hlT, hnT,
      add_zero, smul_zero, neg_zero]
  have hhT : magneticPart u T = 0 := by
    rw [magneticPart_def]
    simp only [u, map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply, hlTstar, hnTstar,
      add_zero, smul_zero, neg_zero]
  have hT0 : T = 0 := by
    rw [twoForm_eq_wedge_sub_hodgeStar_wedge hu T, heT, hhT, map_zero, map_zero, sub_zero]
  exact sub_eq_zero.mp hT0

theorem exists_eigen_of_isRegularTwoForm {S : ⋀[ℝ]^2 MinkowskiVec} (hS : IsRegularTwoForm S) :
    ∃ l n : MinkowskiVec,
      l ≠ 0 ∧ n ≠ 0 ∧
      minkowskiBilin l l = 0 ∧ minkowskiBilin n n = 0 ∧ minkowskiBilin l n = -1 ∧
      S = eigenAlpha S • wedgeOne n l + eigenBeta S • hodgeStarTwo (wedgeOne n l) ∧
      interiorProd l S = (-eigenAlpha S) • l ∧
      interiorProd n S = eigenAlpha S • n ∧
      interiorProd l (hodgeStarTwo S) = eigenBeta S • l ∧
      interiorProd n (hodgeStarTwo S) = (-eigenBeta S) • n := by
  let u := minkowskiBasis 0
  have hu : IsTimelikeUnit u := isTimelikeUnit_basis_zero
  let e := electricPart u S
  let h := magneticPart u S
  have hue : minkowskiBilin u e = 0 := minkowskiBilin_electricPart S
  have huh : minkowskiBilin u h = 0 := minkowskiBilin_magneticPart S
  let α := eigenAlpha S
  let β := eigenBeta S
  have hA : α ^ 2 - β ^ 2 = invariantA S := eigenAlpha_sq_sub_eigenBeta_sq S
  have hB : -2 * α * β = invariantB S := neg_two_mul_eigenAlpha_mul_eigenBeta S
  have hA31 : invariantA S = minkowskiBilin e e - minkowskiBilin h h :=
    invariantA_eq_electric_sub_magnetic hu S
  have hB31 : invariantB S = 2 * minkowskiBilin e h :=
    invariantB_eq_two_dot_electric_magnetic hu S
  have hee_hh : minkowskiBilin e e - minkowskiBilin h h = α ^ 2 - β ^ 2 := by linarith
  have heh : minkowskiBilin e h = -(α * β) := by linarith
  let c : ℝ := α ^ 2 + β ^ 2
  have hc_pos : 0 < c := by
    change 0 < eigenAlpha S ^ 2 + eigenBeta S ^ 2
    rw [eigenAlpha_sq_add_eigenBeta_sq]
    exact Real.sqrt_pos.mpr hS
  let p : MinkowskiVec := α • e - β • h
  let q : MinkowskiVec := α • h + β • e
  have hup : minkowskiBilin u p = 0 := by
    rw [minkowskiBilin_sub_right, minkowskiBilin_smul_right, minkowskiBilin_smul_right, hue, huh]
    ring
  have huq : minkowskiBilin u q = 0 := by
    rw [minkowskiBilin_add_right, minkowskiBilin_smul_right, minkowskiBilin_smul_right, hue, huh]
    ring
  have hpp : minkowskiBilin p p = c * (α ^ 2 + minkowskiBilin h h) := by
    have hee : minkowskiBilin e e = α ^ 2 - β ^ 2 + minkowskiBilin h h := by linarith
    simp only [p, minkowskiBilin_sub_left, minkowskiBilin_sub_right, minkowskiBilin_smul_left,
      minkowskiBilin_smul_right, minkowskiBilin_comm h e, hee, heh]
    dsimp only [c]; ring
  have hpp' : minkowskiBilin p p = c * (β ^ 2 + minkowskiBilin e e) := by
    rw [hpp, show α ^ 2 + minkowskiBilin h h = β ^ 2 + minkowskiBilin e e by linarith]
  have hqq : minkowskiBilin q q = c * (minkowskiBilin h h - β ^ 2) := by
    have hee : minkowskiBilin e e = α ^ 2 - β ^ 2 + minkowskiBilin h h := by linarith
    simp only [q, minkowskiBilin_add_left, minkowskiBilin_add_right, minkowskiBilin_smul_left,
      minkowskiBilin_smul_right, minkowskiBilin_comm h e, hee, heh]
    dsimp only [c]; ring
  have hpq : minkowskiBilin p q = 0 := by
    simp only [p, q, minkowskiBilin_sub_left, minkowskiBilin_add_right, minkowskiBilin_smul_left,
      minkowskiBilin_smul_right, minkowskiBilin_comm h e, heh]
    linear_combination α * β * hee_hh
  have hpp_sub_qq : minkowskiBilin p p - minkowskiBilin q q = c ^ 2 := by
    rw [hpp, hqq]; dsimp only [c]; ring
  have hee_nn : 0 ≤ minkowskiBilin e e := minkowskiBilin_nonneg_of_orth_timelikeUnit hu hue
  have hhh_nn : 0 ≤ minkowskiBilin h h := minkowskiBilin_nonneg_of_orth_timelikeUnit hu huh
  have hpp_pos : 0 < minkowskiBilin p p := by
    have h2 : 2 * minkowskiBilin p p = c ^ 2 + c * (minkowskiBilin h h + minkowskiBilin e e) := by
      dsimp only [c] at *; linarith [hpp, hpp']
    have hnn : 0 ≤ c * (minkowskiBilin h h + minkowskiBilin e e) :=
      mul_nonneg hc_pos.le (add_nonneg hhh_nn hee_nn)
    linarith [sq_pos_of_pos hc_pos]
  let w : MinkowskiVec := observerCross u p q
  have huw : minkowskiBilin u w = 0 := minkowskiBilin_observerCross_observer u p q
  have hpw : minkowskiBilin p w = 0 := minkowskiBilin_observerCross_left u p q
  have hsp_p : observerSpace u p = p := by
    simpa [zero_smul, zero_add] using observerSpace_add_smul hu hup 0
  have hsp_q : observerSpace u q = q := by
    simpa [zero_smul, zero_add] using observerSpace_add_smul hu huq 0
  have hsp_e : observerSpace u e = e := by
    simpa [zero_smul, zero_add] using observerSpace_add_smul hu hue 0
  have hsp_h : observerSpace u h = h := by
    simpa [zero_smul, zero_add] using observerSpace_add_smul hu huh 0
  have hww : minkowskiBilin w w = minkowskiBilin p p * minkowskiBilin q q := by
    rw [observerCross_dot_observerCross hu p q p q, hsp_p, hsp_q, hpq]
    ring
  let r : ℝ := minkowskiBilin p p
  let lRaw : MinkowskiVec := r • u + (c • p + w)
  let nRaw : MinkowskiVec := r • u + ((-c) • p + w)
  have hul_sp : minkowskiBilin u (c • p + w) = 0 := by
    rw [minkowskiBilin_add_right, minkowskiBilin_smul_right, hup, huw]; ring
  have hun_sp : minkowskiBilin u ((-c) • p + w) = 0 := by
    rw [minkowskiBilin_add_right, minkowskiBilin_smul_right, hup, huw]; ring
  have ht_l : observerTime u lRaw = r := observerTime_add_smul hu hul_sp r
  have hs_l : observerSpace u lRaw = c • p + w := observerSpace_add_smul hu hul_sp r
  have ht_n : observerTime u nRaw = r := observerTime_add_smul hu hun_sp r
  have hs_n : observerSpace u nRaw = (-c) • p + w := observerSpace_add_smul hu hun_sp r
  have hqq_sub : r - minkowskiBilin q q = c ^ 2 := hpp_sub_qq
  have hl_null : minkowskiBilin lRaw lRaw = 0 := by
    have hcalc : minkowskiBilin lRaw lRaw =
        -(r ^ 2) + c ^ 2 * r + r * minkowskiBilin q q := by
      simp only [lRaw, minkowskiBilin_add_left, minkowskiBilin_add_right,
        minkowskiBilin_smul_left, minkowskiBilin_smul_right, (isTimelikeUnit_def u).mp hu,
        minkowskiBilin_comm _ u, hup, huw, minkowskiBilin_comm w p, hpw, hww]
      rw [show minkowskiBilin p p = r from rfl]; ring
    rw [hcalc]
    calc -(r ^ 2) + c ^ 2 * r + r * minkowskiBilin q q
        = r * (c ^ 2 - (r - minkowskiBilin q q)) := by ring
      _ = 0 := by rw [hqq_sub, sub_self, mul_zero]
  have hn_null : minkowskiBilin nRaw nRaw = 0 := by
    have hcalc : minkowskiBilin nRaw nRaw =
        -(r ^ 2) + c ^ 2 * r + r * minkowskiBilin q q := by
      simp only [nRaw, minkowskiBilin_add_left, minkowskiBilin_add_right,
        minkowskiBilin_smul_left, minkowskiBilin_smul_right, (isTimelikeUnit_def u).mp hu,
        minkowskiBilin_comm _ u, hup, huw, minkowskiBilin_comm w p, hpw, hww]
      rw [show minkowskiBilin p p = r from rfl]; ring
    rw [hcalc]
    calc -(r ^ 2) + c ^ 2 * r + r * minkowskiBilin q q
        = r * (c ^ 2 - (r - minkowskiBilin q q)) := by ring
      _ = 0 := by rw [hqq_sub, sub_self, mul_zero]
  have hln_raw : minkowskiBilin lRaw nRaw = -(2 * r * c ^ 2) := by
    have hcalc : minkowskiBilin lRaw nRaw =
        -(r ^ 2) - c ^ 2 * r + r * minkowskiBilin q q := by
      simp only [lRaw, nRaw, minkowskiBilin_add_left, minkowskiBilin_add_right,
        minkowskiBilin_smul_left, minkowskiBilin_smul_right, (isTimelikeUnit_def u).mp hu,
        minkowskiBilin_comm _ u, hup, huw, minkowskiBilin_comm w p, hpw, hww]
      rw [show minkowskiBilin p p = r from rfl]; ring
    rw [hcalc]
    calc -(r ^ 2) - c ^ 2 * r + r * minkowskiBilin q q
        = r * (-(r - minkowskiBilin q q) - c ^ 2) := by ring
      _ = -(2 * r * c ^ 2) := by rw [hqq_sub]; ring
  have hln_raw_ne : minkowskiBilin lRaw nRaw ≠ 0 := by
    rw [hln_raw]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hpp_pos.ne')
      (sq_pos_of_pos hc_pos).ne')
  have hl_ne : lRaw ≠ 0 := by
    intro h0
    have := congrArg (observerTime u) h0
    rw [ht_l] at this
    simp only [observerTime_def, map_zero, LinearMap.zero_apply, neg_zero] at this
    exact hpp_pos.ne' this
  have hn_ne : nRaw ≠ 0 := by
    intro h0
    have := congrArg (observerTime u) h0
    rw [ht_n] at this
    simp only [observerTime_def, map_zero, LinearMap.zero_apply, neg_zero] at this
    exact hpp_pos.ne' this
  have hw_eq : w = c • observerCross u e h := by
    dsimp only [w, p, q]
    simp only [observerCross_sub_left, observerCross_add_right, observerCross_smul_left,
      observerCross_smul_right, observerCross_self, smul_zero, sub_zero, zero_sub,
      observerCross_anticomm u h e]
    dsimp only [c]
    module
  have hwe_dot : minkowskiBilin w e = 0 := by
    rw [hw_eq, minkowskiBilin_smul_left, minkowskiBilin_comm, minkowskiBilin_observerCross_left,
      mul_zero]
  have hwh_dot : minkowskiBilin w h = 0 := by
    rw [hw_eq, minkowskiBilin_smul_left, minkowskiBilin_comm, minkowskiBilin_observerCross_right,
      mul_zero]
  have hpe_dot : minkowskiBilin p e = α * (β ^ 2 + minkowskiBilin e e) := by
    simp only [p, minkowskiBilin_sub_left, minkowskiBilin_smul_left, minkowskiBilin_comm h e, heh]
    ring
  have hph_dot : minkowskiBilin p h = -β * (α ^ 2 + minkowskiBilin h h) := by
    simp only [p, minkowskiBilin_sub_left, minkowskiBilin_smul_left, heh]
    ring
  have hcross_pe : observerCross u p e = β • observerCross u e h := by
    simp only [p, observerCross_sub_left, observerCross_smul_left, observerCross_self, smul_zero,
      zero_sub, observerCross_anticomm u h e]
    module
  have hcross_ph : observerCross u p h = α • observerCross u e h := by
    simp only [p, observerCross_sub_left, observerCross_smul_left, observerCross_self, smul_zero,
      sub_zero]
  have hcross_we : observerCross u w e =
      c • (minkowskiBilin e e • h - minkowskiBilin h e • e) := by
    rw [hw_eq, observerCross_smul_left, observerCross_cross_left hu, hsp_e, hsp_h]
  have hcross_wh : observerCross u w h =
      c • (minkowskiBilin e h • h - minkowskiBilin h h • e) := by
    rw [hw_eq, observerCross_smul_left, observerCross_cross_left hu, hsp_e, hsp_h]
  have hlS : interiorProd lRaw S = (-α) • lRaw := by
    rw [interiorProd_neg_smul_iff_threeOne hu S lRaw α, ht_l, hs_l]
    refine ⟨?_, ?_⟩
    · change α * r = minkowskiBilin (c • p + w) e
      rw [minkowskiBilin_add_left, minkowskiBilin_smul_left, hpe_dot, hwe_dot, add_zero]
      dsimp only [r]; rw [hpp']; ring
    · change α • (c • p + w) = r • e + observerCross u (c • p + w) h
      rw [observerCross_add_left, observerCross_smul_left, hcross_ph, hcross_wh]
      have hcoef : r - c * minkowskiBilin h h = c * α ^ 2 := by
        dsimp only [r]; rw [hpp]; dsimp only [c]; ring
      calc α • (c • p + w)
          = (c * α) • p + α • (c • observerCross u e h) := by rw [hw_eq]; module
        _ = (c * α ^ 2) • e + (c * (-α * β)) • h + (c * α) • observerCross u e h := by
            simp only [p]; module
        _ = (r - c * minkowskiBilin h h) • e + (c * minkowskiBilin e h) • h +
              (c * α) • observerCross u e h := by rw [hcoef, heh, neg_mul]
        _ = r • e + (c • (α • observerCross u e h) +
              c • (minkowskiBilin e h • h - minkowskiBilin h h • e)) := by module
  have hnS : interiorProd nRaw S = α • nRaw := by
    rw [interiorProd_smul_iff_threeOne hu S nRaw α, ht_n, hs_n]
    refine ⟨?_, ?_⟩
    · change α * r = -minkowskiBilin ((-c) • p + w) e
      rw [minkowskiBilin_add_left, minkowskiBilin_smul_left, hpe_dot, hwe_dot, add_zero]
      dsimp only [r]; rw [hpp']; ring
    · change α • ((-c) • p + w) = -(r • e) - observerCross u ((-c) • p + w) h
      rw [observerCross_add_left, observerCross_smul_left, hcross_ph, hcross_wh]
      have hcoef : -r + c * minkowskiBilin h h = -(c * α ^ 2) := by
        dsimp only [r]; rw [hpp]; dsimp only [c]; ring
      calc α • ((-c) • p + w)
          = -(c * α) • p + α • (c • observerCross u e h) := by rw [hw_eq]; module
        _ = -(c * α ^ 2) • e + (c * α * β) • h + (c * α) • observerCross u e h := by
            simp only [p]; module
        _ = (-r + c * minkowskiBilin h h) • e - (c * minkowskiBilin e h) • h +
              (c * α) • observerCross u e h := by rw [hcoef, heh]; module
        _ = -(r • e) - ((-c) • (α • observerCross u e h) +
              c • (minkowskiBilin e h • h - minkowskiBilin h h • e)) := by module
  have hlstar : interiorProd lRaw (hodgeStarTwo S) = β • lRaw := by
    rw [interiorProd_hodgeStarTwo_smul_iff_threeOne hu S lRaw β, ht_l, hs_l]
    refine ⟨?_, ?_⟩
    · change (-β) * r = minkowskiBilin (c • p + w) h
      rw [minkowskiBilin_add_left, minkowskiBilin_smul_left, hph_dot, hwh_dot, add_zero]
      dsimp only [r]; rw [hpp]; ring
    · change (-β) • (c • p + w) = r • h - observerCross u (c • p + w) e
      rw [observerCross_add_left, observerCross_smul_left, hcross_pe, hcross_we]
      have hcoef : r - c * minkowskiBilin e e = c * β ^ 2 := by
        dsimp only [r]; rw [hpp']; dsimp only [c]; ring
      calc (-β) • (c • p + w)
          = -(c * β) • p - β • (c • observerCross u e h) := by rw [hw_eq]; module
        _ = (c * (-α * β)) • e + (c * β ^ 2) • h - (c * β) • observerCross u e h := by
            simp only [p]; module
        _ = (c * minkowskiBilin h e) • e + (r - c * minkowskiBilin e e) • h -
              (c * β) • observerCross u e h := by rw [minkowskiBilin_comm h e, heh, hcoef]; module
        _ = r • h - (c • (β • observerCross u e h) +
              c • (minkowskiBilin e e • h - minkowskiBilin h e • e)) := by module
  have hnstar : interiorProd nRaw (hodgeStarTwo S) = (-β) • nRaw := by
    rw [interiorProd_hodgeStarTwo_neg_smul_iff_threeOne hu S nRaw β, ht_n, hs_n]
    refine ⟨?_, ?_⟩
    · change (-β) * r = -minkowskiBilin ((-c) • p + w) h
      rw [minkowskiBilin_add_left, minkowskiBilin_smul_left, hph_dot, hwh_dot, add_zero]
      dsimp only [r]; rw [hpp]; ring
    · change (-β) • ((-c) • p + w) = -(r • h) + observerCross u ((-c) • p + w) e
      rw [observerCross_add_left, observerCross_smul_left, hcross_pe, hcross_we]
      have hcoef : -r + c * minkowskiBilin e e = -(c * β ^ 2) := by
        dsimp only [r]; rw [hpp']; dsimp only [c]; ring
      calc (-β) • ((-c) • p + w)
          = (c * β) • p - β • (c • observerCross u e h) := by rw [hw_eq]; module
        _ = (c * α * β) • e - (c * β ^ 2) • h - (c * β) • observerCross u e h := by
            simp only [p]; module
        _ = -(c * minkowskiBilin h e) • e + (-r + c * minkowskiBilin e e) • h -
              (c * β) • observerCross u e h := by rw [minkowskiBilin_comm h e, heh, hcoef]; module
        _ = -(r • h) + ((-c) • (β • observerCross u e h) +
              c • (minkowskiBilin e e • h - minkowskiBilin h e • e)) := by module
  let k : ℝ := -(minkowskiBilin lRaw nRaw)⁻¹
  have hk_ne : k ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hln_raw_ne)
  let n : MinkowskiVec := k • nRaw
  have hn_ne' : n ≠ 0 := smul_ne_zero hk_ne hn_ne
  have hn_null' : minkowskiBilin n n = 0 := by
    rw [minkowskiBilin_smul_left, minkowskiBilin_smul_right, hn_null, mul_zero, mul_zero]
  have hln' : minkowskiBilin lRaw n = -1 := by
    dsimp only [n, k]
    rw [minkowskiBilin_smul_right, neg_mul, inv_mul_cancel₀ hln_raw_ne]
  have hnS' : interiorProd n S = α • n := by
    dsimp only [n]
    rw [map_smul, LinearMap.smul_apply, hnS, smul_comm]
  have hnstar' : interiorProd n (hodgeStarTwo S) = (-β) • n := by
    dsimp only [n]
    rw [map_smul, LinearMap.smul_apply, hnstar, smul_comm]
  have hcanon := canonical_form_of_eigen_rels hl_null hn_null' hln' hlS hnS' hlstar hnstar'
  exact ⟨lRaw, n, hl_ne, hn_ne', hl_null, hn_null', hln', hcanon, hlS, hnS', hlstar, hnstar'⟩

theorem isRegularTwoForm_iff_eigen (S : ⋀[ℝ]^2 MinkowskiVec) :
    IsRegularTwoForm S ↔
      ∃ (l n : MinkowskiVec) (α β : ℝ),
        l ≠ 0 ∧ n ≠ 0 ∧ α ^ 2 + β ^ 2 ≠ 0 ∧
        interiorProd l S = (-α) • l ∧
        interiorProd n S = α • n ∧
        interiorProd l (hodgeStarTwo S) = β • l ∧
        interiorProd n (hodgeStarTwo S) = (-β) • n := by
  constructor
  · intro hS
    obtain ⟨l, n, hl, hn, _, _, _, _, hlS, hnS, hlstar, hnstar⟩ :=
      exists_eigen_of_isRegularTwoForm hS
    have hab : eigenAlpha S ^ 2 + eigenBeta S ^ 2 ≠ 0 := by
      rw [eigenAlpha_sq_add_eigenBeta_sq]
      exact (Real.sqrt_pos.mpr hS).ne'
    exact ⟨l, n, eigenAlpha S, eigenBeta S, hl, hn, hab, hlS, hnS, hlstar, hnstar⟩
  · rintro ⟨l, n, α, β, hl, hn, hab, hlS, hnS, hlstar, hnstar⟩
    obtain ⟨hll, hnn, hln⟩ :=
      null_eigenvecs_of_regular_rels hl hn hab hlS hnS hlstar hnstar
    let k : ℝ := -(minkowskiBilin l n)⁻¹
    let n' : MinkowskiVec := k • n
    have hn'_null : minkowskiBilin n' n' = 0 := by
      rw [minkowskiBilin_smul_left, minkowskiBilin_smul_right, hnn, mul_zero, mul_zero]
    have hln' : minkowskiBilin l n' = -1 := by
      dsimp only [n', k]
      rw [minkowskiBilin_smul_right, neg_mul, inv_mul_cancel₀ hln]
    have hn'S : interiorProd n' S = α • n' := by
      dsimp only [n']
      rw [map_smul, LinearMap.smul_apply, hnS, smul_comm]
    have hn'star : interiorProd n' (hodgeStarTwo S) = (-β) • n' := by
      dsimp only [n']
      rw [map_smul, LinearMap.smul_apply, hnstar, smul_comm]
    have hS_canon :=
      canonical_form_of_eigen_rels hll hn'_null hln' hlS hn'S hlstar hn'star
    have hA : invariantA S = α ^ 2 - β ^ 2 := by
      rw [hS_canon, regular_form_invariantA hll hn'_null hln' α β]
    have hB : invariantB S = -2 * α * β := by
      rw [hS_canon, regular_form_invariantB hll hn'_null hln' α β]
    rw [isRegularTwoForm_def, hA, hB]
    have hid : (α ^ 2 - β ^ 2) ^ 2 + (-2 * α * β) ^ 2 = (α ^ 2 + β ^ 2) ^ 2 := by ring
    rw [hid]
    exact sq_pos_of_ne_zero hab

theorem null_of_singular_kernel {S : ⋀[ℝ]^2 MinkowskiVec} (hSne : S ≠ 0) {l : MinkowskiVec}
    (h1 : interiorProd l S = 0) (h2 : interiorProd l (hodgeStarTwo S) = 0) :
    minkowskiBilin l l = 0 := by
  rcases lt_trichotomy (minkowskiBilin l l) 0 with hlt | heq | hgt
  · have hneg : 0 < -minkowskiBilin l l := neg_pos.mpr hlt
    let s : ℝ := 1 / √(-minkowskiBilin l l)
    let u : MinkowskiVec := s • l
    have hu : IsTimelikeUnit u := by
      rw [isTimelikeUnit_def, minkowskiBilin_smul_left, minkowskiBilin_smul_right]
      rw [← mul_assoc, show s * s = (-minkowskiBilin l l)⁻¹ from one_div_sqrt_mul_self hneg.le,
        inv_mul_eq_iff_eq_mul₀ hneg.ne']
      ring
    have he0 : electricPart u S = 0 := by
      rw [electricPart_def]
      simp [u, h1]
    have hh0 : magneticPart u S = 0 := by
      rw [magneticPart_def]
      simp [u, h2]
    exfalso
    exact hSne (by rw [twoForm_eq_wedge_sub_hodgeStar_wedge hu S, he0, hh0, map_zero, map_zero,
      sub_zero])
  · exact heq
  · let u₀ := minkowskiBasis 0
    have hu₀ : IsTimelikeUnit u₀ := isTimelikeUnit_basis_zero
    let w : MinkowskiVec := minkowskiBilin l l • u₀ - minkowskiBilin u₀ l • l
    have hwl : minkowskiBilin w l = 0 := by
      rw [minkowskiBilin_sub_left, minkowskiBilin_smul_left, minkowskiBilin_smul_left,
        minkowskiBilin_comm u₀ l]
      ring
    have hww_neg : minkowskiBilin w w < 0 := by
      have hww_eq : minkowskiBilin w w =
          -(minkowskiBilin l l * (minkowskiBilin l l + minkowskiBilin u₀ l ^ 2)) := by
        simp only [w, minkowskiBilin_sub_left, minkowskiBilin_sub_right, minkowskiBilin_smul_left,
          minkowskiBilin_smul_right, (isTimelikeUnit_def u₀).mp hu₀, minkowskiBilin_comm l u₀]
        ring
      rw [hww_eq]
      have hpos : 0 < minkowskiBilin l l + minkowskiBilin u₀ l ^ 2 := by
        linarith [sq_nonneg (minkowskiBilin u₀ l)]
      exact neg_lt_zero.mpr (mul_pos hgt hpos)
    let s : ℝ := 1 / √(-minkowskiBilin w w)
    let u : MinkowskiVec := s • w
    have hneg : 0 < -minkowskiBilin w w := neg_pos.mpr hww_neg
    have hu : IsTimelikeUnit u := by
      rw [isTimelikeUnit_def, minkowskiBilin_smul_left, minkowskiBilin_smul_right]
      rw [← mul_assoc, show s * s = (-minkowskiBilin w w)⁻¹ from one_div_sqrt_mul_self hneg.le,
        inv_mul_eq_iff_eq_mul₀ hneg.ne']
      ring
    have hul : minkowskiBilin u l = 0 := by
      rw [minkowskiBilin_smul_left, hwl, mul_zero]
    have htl : observerTime u l = 0 := by
      rw [observerTime_def, minkowskiBilin_comm, hul, neg_zero]
    have hsl : observerSpace u l = l := by
      rw [observerSpace_def, htl, zero_smul, sub_zero]
    have h1' := (interiorProd_eq_zero_iff_threeOne hu S l).mp h1
    have h2' := (interiorProd_hodgeStarTwo_eq_zero_iff_threeOne hu S l).mp h2
    rw [htl, hsl, zero_smul, zero_add] at h1'
    rw [htl, hsl, zero_smul, zero_sub, neg_eq_zero] at h2'
    have he_eq : electricPart u S = 0 := by
      have hcc := observerCross_cross_right hu l l (electricPart u S)
      have hsp_e : observerSpace u (electricPart u S) = electricPart u S := by
        simpa [zero_smul, zero_add] using
          observerSpace_add_smul hu (minkowskiBilin_electricPart S) 0
      rw [hsl, hsp_e, h2'.2, map_zero, h1'.1, zero_smul, zero_sub, eq_comm, neg_eq_zero] at hcc
      exact (smul_eq_zero.mp hcc).resolve_left hgt.ne'
    have hh_eq : magneticPart u S = 0 := by
      have hcc := observerCross_cross_right hu l l (magneticPart u S)
      have hsp_h : observerSpace u (magneticPart u S) = magneticPart u S := by
        simpa [zero_smul, zero_add] using
          observerSpace_add_smul hu (minkowskiBilin_magneticPart S) 0
      rw [hsl, hsp_h, h1'.2, map_zero, h2'.1, zero_smul, zero_sub, eq_comm, neg_eq_zero] at hcc
      exact (smul_eq_zero.mp hcc).resolve_left hgt.ne'
    exfalso
    exact hSne (by rw [twoForm_eq_wedge_sub_hodgeStar_wedge hu S, he_eq, hh_eq, map_zero,
      map_zero, sub_zero])

private lemma isSingularTwoForm_of_kernel {S : ⋀[ℝ]^2 MinkowskiVec} {l : MinkowskiVec}
    (hl_ne : l ≠ 0) (hll : minkowskiBilin l l = 0)
    (hlS : interiorProd l S = 0) (hlstar : interiorProd l (hodgeStarTwo S) = 0) :
    IsSingularTwoForm S := by
  let u := minkowskiBasis 0
  have hu : IsTimelikeUnit u := isTimelikeUnit_basis_zero
  let e := electricPart u S
  let h := magneticPart u S
  have hsp_h : observerSpace u h = h := by
    simpa [zero_smul, zero_add] using observerSpace_add_smul hu (minkowskiBilin_magneticPart S) 0
  have hl1_ne : l.1 ≠ 0 := by
    intro hl0
    have hsum : ∑ i : Fin 3, l.2 i ^ 2 = 0 := by
      rw [minkowskiBilin_apply, hl0] at hll
      simpa [sq] using hll
    have hl2 : ∀ i : Fin 3, l.2 i = 0 := fun i ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i
        (Finset.mem_univ i))
    exact hl_ne (Prod.ext hl0 (funext hl2))
  have htl : observerTime u l = l.1 := observerTime_basis_zero l
  have h1 := (interiorProd_eq_zero_iff_threeOne hu S l).mp hlS
  have h2 := (interiorProd_hodgeStarTwo_eq_zero_iff_threeOne hu S l).mp hlstar
  have he_eq : e = (-(l.1)⁻¹) • observerCross u (observerSpace u l) h := by
    have h0 : l.1 • e = -observerCross u (observerSpace u l) h := by
      rw [htl] at h1
      exact eq_neg_of_add_eq_zero_left h1.2
    calc e = (l.1)⁻¹ • (l.1 • e) := by rw [smul_smul, inv_mul_cancel₀ hl1_ne, one_smul]
      _ = (-(l.1)⁻¹) • observerCross u (observerSpace u l) h := by rw [h0]; module
  have heh : minkowskiBilin e h = 0 := by
    rw [he_eq, minkowskiBilin_smul_left, minkowskiBilin_comm,
      minkowskiBilin_observerCross_right, mul_zero]
  have hsp_sp : observerSpace u (observerSpace u l) = observerSpace u l := by
    simpa [zero_smul, zero_add] using
      observerSpace_add_smul hu (minkowskiBilin_observerSpace hu l) 0
  have hee_hh : minkowskiBilin e e = minkowskiBilin h h := by
    have hll_sp : minkowskiBilin (observerSpace u l) (observerSpace u l) = l.1 ^ 2 := by
      have hdec := eq_observerTime_smul_add_observerSpace u l
      rw [htl] at hdec
      have hmink : minkowskiBilin l l =
          -(l.1 ^ 2) + minkowskiBilin (observerSpace u l) (observerSpace u l) := by
        conv_lhs => rw [hdec]
        simp only [minkowskiBilin_add_left, minkowskiBilin_add_right, minkowskiBilin_smul_left,
          minkowskiBilin_smul_right, (isTimelikeUnit_def u).mp hu,
          minkowskiBilin_observerSpace hu, minkowskiBilin_comm (observerSpace u l) u]
        ring
      linarith
    rw [he_eq, minkowskiBilin_smul_left, minkowskiBilin_smul_right,
      observerCross_dot_observerCross hu _ h _ h, hsp_sp, hsp_h, minkowskiBilin_comm h _, h2.1,
      hll_sp]
    field_simp [hl1_ne]
    ring
  rw [isSingularTwoForm_def, invariantA_eq_electric_sub_magnetic hu S,
    invariantB_eq_two_dot_electric_magnetic hu S, hee_hh, heh]
  constructor <;> ring

theorem isSingularTwoForm_iff_exists_wedge (S : ⋀[ℝ]^2 MinkowskiVec) :
    IsSingularTwoForm S ↔
      ∃ l p : MinkowskiVec,
        l ≠ 0 ∧ minkowskiBilin l l = 0 ∧ minkowskiBilin l p = 0 ∧ S = wedgeOne l p := by
  let u := minkowskiBasis 0
  have hu : IsTimelikeUnit u := isTimelikeUnit_basis_zero
  let e := electricPart u S
  let h := magneticPart u S
  have hue : minkowskiBilin u e = 0 := minkowskiBilin_electricPart S
  have huh : minkowskiBilin u h = 0 := minkowskiBilin_magneticPart S
  have hsp_e : observerSpace u e = e := by
    simpa [zero_smul, zero_add] using observerSpace_add_smul hu hue 0
  have hsp_h : observerSpace u h = h := by
    simpa [zero_smul, zero_add] using observerSpace_add_smul hu huh 0
  constructor
  · intro hS
    by_cases hS0 : S = 0
    · refine ⟨((1 : ℝ), ![1, 0, 0]), 0, fun h0 ↦ by simpa using congrArg Prod.fst h0, ?_, ?_, ?_⟩
      · simp [Fin.sum_univ_three]
      · simp
      · simp [hS0]
    · rw [isSingularTwoForm_def, invariantA_eq_electric_sub_magnetic hu S,
        invariantB_eq_two_dot_electric_magnetic hu S] at hS
      have hee_hh : minkowskiBilin e e = minkowskiBilin h h := by linarith [hS.1]
      have heh : minkowskiBilin e h = 0 := by linarith [hS.2]
      have he0 : e ≠ 0 := by
        intro hez
        have hh_norm0 : minkowskiBilin h h = 0 := by
          simp [← hee_hh, hez]
        have hh0 : h = 0 := eq_zero_of_orth_timelikeUnit_of_norm_eq_zero hu huh hh_norm0
        exact hS0 (by rw [twoForm_eq_wedge_sub_hodgeStar_wedge hu S,
          show electricPart u S = 0 from hez, show magneticPart u S = 0 from hh0,
          map_zero, map_zero, sub_zero])
      have hee_pos : 0 < minkowskiBilin e e :=
        lt_of_le_of_ne (minkowskiBilin_nonneg_of_orth_timelikeUnit hu hue)
          (fun h0 ↦ he0 (eq_zero_of_orth_timelikeUnit_of_norm_eq_zero hu hue h0.symm))
      let r : ℝ := minkowskiBilin e e
      let w : MinkowskiVec := observerCross u e h
      have huw : minkowskiBilin u w = 0 := minkowskiBilin_observerCross_observer u e h
      let l : MinkowskiVec := r • u + w
      let p : MinkowskiVec := r⁻¹ • e
      have htl : observerTime u l = r := observerTime_add_smul hu huw r
      have hl_ne : l ≠ 0 := by
        intro h0
        have := congrArg (observerTime u) h0
        rw [htl] at this
        simp only [observerTime_def, map_zero, LinearMap.zero_apply, neg_zero] at this
        exact hee_pos.ne' this
      have hll : minkowskiBilin l l = 0 := by
        have hww : minkowskiBilin w w = r ^ 2 := by
          rw [observerCross_dot_observerCross hu e h e h, hsp_e, hsp_h, heh, ← hee_hh]
          ring
        simp only [l, minkowskiBilin_add_left, minkowskiBilin_add_right, minkowskiBilin_smul_left,
          minkowskiBilin_smul_right, (isTimelikeUnit_def u).mp hu, huw, minkowskiBilin_comm w u,
          hww]
        ring
      have hlp : minkowskiBilin l p = 0 := by
        rw [minkowskiBilin_smul_right, minkowskiBilin_add_left, minkowskiBilin_smul_left, hue,
          mul_zero, zero_add, minkowskiBilin_comm w e, minkowskiBilin_observerCross_left,
          mul_zero]
      have hT0 : S - wedgeOne l p = 0 := by
        have he_lp : electricPart u (wedgeOne l p) = e := by
          rw [electricPart_def, interiorProd_wedgeOne]
          have hul : minkowskiBilin u l = -r := by
            simp only [l, minkowskiBilin_add_right, minkowskiBilin_smul_right,
              (isTimelikeUnit_def u).mp hu, huw]
            ring
          have hup : minkowskiBilin u p = 0 := by
            rw [minkowskiBilin_smul_right, hue, mul_zero]
          rw [hul, hup, zero_smul, sub_zero, neg_smul, neg_neg, smul_smul,
            mul_inv_cancel₀ hee_pos.ne', one_smul]
        have hh_lp : magneticPart u (wedgeOne l p) = h := by
          rw [magneticPart_wedgeOne]
          have hcross_u : observerCross u u e = 0 := by
            rw [observerCross_def]
            have h0 : exteriorPower.ιMulti ℝ 3 ![u, u, e] = 0 :=
              AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := 1) rfl (by decide)
            rw [h0, map_zero, map_zero, neg_zero]
          dsimp only [l, p]
          rw [observerCross_smul_right, observerCross_add_left, observerCross_smul_left, hcross_u,
            smul_zero, zero_add, observerCross_cross_left hu, hsp_e, hsp_h,
            minkowskiBilin_comm h e, heh, zero_smul, sub_zero,
            show minkowskiBilin e e = r from rfl, smul_smul, inv_mul_cancel₀ hee_pos.ne',
            one_smul]
        rw [twoForm_eq_wedge_sub_hodgeStar_wedge hu (S - wedgeOne l p), electricPart_sub,
          magneticPart_sub, he_lp, hh_lp, sub_self, sub_self, map_zero, map_zero, sub_zero]
      exact ⟨l, p, hl_ne, hll, hlp, sub_eq_zero.mp hT0⟩
  · rintro ⟨l, p, hl_ne, hll, hlp, rfl⟩
    refine isSingularTwoForm_of_kernel hl_ne hll ?_ (interiorProd_hodgeStarTwo_wedgeOne_left l p)
    simp only [interiorProd_wedgeOne, hll, hlp, zero_smul, sub_self]

theorem isSingularTwoForm_iff_kernel (S : ⋀[ℝ]^2 MinkowskiVec) :
    IsSingularTwoForm S ↔
      ∃ l : MinkowskiVec,
        l ≠ 0 ∧ minkowskiBilin l l = 0 ∧
        interiorProd l S = 0 ∧ interiorProd l (hodgeStarTwo S) = 0 := by
  constructor
  · intro hS
    obtain ⟨l, p, hl_ne, hll, hlp, rfl⟩ := (isSingularTwoForm_iff_exists_wedge S).mp hS
    refine ⟨l, hl_ne, hll, ?_, interiorProd_hodgeStarTwo_wedgeOne_left l p⟩
    simp only [interiorProd_wedgeOne, hll, hlp, zero_smul, sub_self]
  · rintro ⟨l, hl_ne, hll, hlS, hlstar⟩
    exact isSingularTwoForm_of_kernel hl_ne hll hlS hlstar

theorem singular_wedge_spacelike {l p : MinkowskiVec} (hlp : wedgeOne l p ≠ 0)
    (hll : minkowskiBilin l l = 0) (hdot : minkowskiBilin l p = 0) :
    l ≠ 0 ∧ 0 < minkowskiBilin p p := by
  have hl_ne : l ≠ 0 := by
    rintro rfl
    exact hlp (by simp)
  refine ⟨hl_ne, ?_⟩
  by_contra hle
  push Not at hle
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hHp : (LinearMap.BilinForm.lorentzForm ℝ 3).HasHodgeIndexAt p :=
      (LinearMap.BilinForm.hasHodgeIndexAt_lorentzForm ℝ 3).of_self_pos
        (LinearMap.BilinForm.isSymm_lorentzForm ℝ 3)
        (by rw [lorentzForm_eq_neg_minkowskiBilin]; linarith)
    have hmem : l ∈ (LinearMap.BilinForm.lorentzForm ℝ 3).primitiveSubmodule p :=
      LinearMap.BilinForm.mem_primitiveSubmodule_iff.mpr
        (by rw [lorentzForm_eq_neg_minkowskiBilin, minkowskiBilin_comm p l, hdot, neg_zero])
    exact hl_ne (hHp.eq_zero_of_mem_of_norm_eq_zero hmem
      (by rw [lorentzForm_eq_neg_minkowskiBilin, hll, neg_zero]))
  · obtain ⟨c, rfl⟩ := exists_smul_eq_of_minkowskiBilin_isotropic hll heq hdot hl_ne
    exact hlp (by rw [map_smul, wedgeOne_self, smul_zero])

theorem singular_wedge_add_smul {l p : MinkowskiVec} (hll : minkowskiBilin l l = 0)
    (hdot : minkowskiBilin l p = 0) (μ : ℝ) :
    wedgeOne l (p + μ • l) = wedgeOne l p ∧
      minkowskiBilin l (p + μ • l) = 0 ∧
      minkowskiBilin (p + μ • l) (p + μ • l) = minkowskiBilin p p := by
  refine ⟨?_, ?_, ?_⟩
  · rw [map_add, map_smul, wedgeOne_self, smul_zero, add_zero]
  · rw [minkowskiBilin_add_right, minkowskiBilin_smul_right, hdot, hll, mul_zero, add_zero]
  · simp only [minkowskiBilin_add_left, minkowskiBilin_add_right, minkowskiBilin_smul_left,
      minkowskiBilin_smul_right, hdot, minkowskiBilin_comm p l, hll]
    ring

theorem exists_wedge_of_isSingularTwoForm_ne_zero {S : ⋀[ℝ]^2 MinkowskiVec}
    (hS : IsSingularTwoForm S) (hSne : S ≠ 0) :
    ∃ l p : MinkowskiVec,
      l ≠ 0 ∧ minkowskiBilin l l = 0 ∧ minkowskiBilin l p = 0 ∧
      0 < minkowskiBilin p p ∧ S = wedgeOne l p := by
  obtain ⟨l, p, hl, hll, hlp, rfl⟩ := (isSingularTwoForm_iff_exists_wedge S).mp hS
  obtain ⟨_, hpp⟩ := singular_wedge_spacelike hSne hll hlp
  exact ⟨l, p, hl, hll, hlp, hpp, rfl⟩

/-! ## Adapted Orthonormal Pair and Parity Transformation -/

theorem null_pair_eq_orthonormal_add_sub {l n : MinkowskiVec}
    (hl : minkowskiBilin l l = 0) (hn : minkowskiBilin n n = 0) (hln : minkowskiBilin l n = -1) :
    let e₀ := (1 / √2 : ℝ) • (l + n)
    let e₁ := (1 / √2 : ℝ) • (l - n)
    minkowskiBilin e₀ e₀ = -1 ∧ minkowskiBilin e₁ e₁ = 1 ∧ minkowskiBilin e₀ e₁ = 0 ∧
      l = (1 / √2 : ℝ) • (e₀ + e₁) ∧ n = (1 / √2 : ℝ) • (e₀ - e₁) := by
  dsimp only
  have hsq : (1 / √2 : ℝ) * (1 / √2 : ℝ) = 1 / 2 := by
    rw [one_div_sqrt_mul_self (by norm_num)]; norm_num
  refine ⟨(isTimelikeUnit_def _).mp (isTimelikeUnit_sqrt_two_inv_add hl hn hln), ?_, ?_, ?_, ?_⟩
  · simp only [minkowskiBilin_smul_left, minkowskiBilin_smul_right, minkowskiBilin_sub_left,
      minkowskiBilin_sub_right, hl, hn, minkowskiBilin_comm n l, hln]
    have hmul : (1 / √2 : ℝ) * ((1 / √2 : ℝ) * (0 - -1) - (1 / √2 : ℝ) * (-1 - 0)) =
        ((1 / √2 : ℝ) * (1 / √2 : ℝ)) * 2 := by ring
    rw [hmul, hsq]; norm_num
  · simp only [minkowskiBilin_smul_left, minkowskiBilin_smul_right, minkowskiBilin_add_left,
      minkowskiBilin_sub_right, hl, hn, minkowskiBilin_comm n l, hln]
    ring
  · rw [← smul_add, smul_smul, hsq, show (l + n + (l - n)) = (2 : ℝ) • l by module, smul_smul]
    norm_num
  · rw [← smul_sub, smul_smul, hsq, show (l + n - (l - n)) = (2 : ℝ) • n by module, smul_smul]
    norm_num

theorem regular_form_swap_parity (α β : ℝ) (l n : MinkowskiVec) :
    α • wedgeOne n l + β • hodgeStarTwo (wedgeOne n l) =
      (-α) • wedgeOne l n + β • (-hodgeStarTwo (wedgeOne l n)) := by
  rw [wedgeOne_swap l n, map_neg]
  module

end Papers.arxiv_2206_00639
