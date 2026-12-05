module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Fixed-Point Classification of Linear Fractional Transformations (`arXiv:2207.05274`, Section 2)

This module develops the fixed-point classification (Definition 2.10) and normal forms for linear
fractional transformations `Matrix.GeneralLinearGroup (Fin 2) ℂ` acting on `OnePoint ℂ`
($\widehat{\mathbb{C}} = \mathbb{C} \cup \{\infty\}$) via `OnePoint.instGLAction` for Zhen Rong,
*Hypercyclic and mixing composition operators on $H^p$* (`arXiv:2207.05274`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* helper lemmas for `GL (Fin 2) ℂ` entries (`det_fin_two_ne_zero`) and iterated actions
  (`pow_smul_onePoint`);
* `IsParabolicLFT M` (single fixed point in `OnePoint ℂ`, equivalent to
  `Matrix.GeneralLinearGroup.IsParabolic M`), `HasLFTMultiplier M lam` (normalizing two distinct
  fixed points `(z₀, z₁)` to `(0, ∞)` with multiplier `lam ≠ 0`), `IsEllipticLFT M`
  (`‖lam‖ = 1`), `IsHyperbolicLFT M` (`lam > 0`), and `IsLoxodromicLFT M` (all remaining
  two-fixed-point cases);
* invariance of multipliers under swapping `(z₀, z₁)` (`hasLFTMultiplier_inv`), uniqueness up to
  inversion (`hasLFTMultiplier_eq_or_inv`), congruence with respect to the `GL (Fin 2) ℂ` action,
  parabolic normal form (`parabolic_normal_form`), fixed-point trichotomy
  (`eq_id_or_isParabolicLFT_or_two_fixedPts`), exhaustive classification
  (`lft_classification_exhaustive`), pairwise disjointness of the four classes, and explicit
  non-vacuity witnesses (`isParabolicLFT_shear`, `isEllipticLFT_rotI`,
  `isHyperbolicLFT_scaleTwo`, `isLoxodromicLFT_scaleTwoI`).

## Source correspondence

In `main.tex`:
* Lines 536–539: fixed-point trichotomy and multipliers (`HasLFTMultiplier`,
  `hasLFTMultiplier_inv`, `eq_id_or_isParabolicLFT_or_two_fixedPts`).
* Definition 2.10 (lines 540–546): `IsParabolicLFT`, `IsEllipticLFT`, `IsHyperbolicLFT`,
  `IsLoxodromicLFT`, `lft_classification_exhaustive`, and pairwise disjointness.
-/

public section

open Complex
open scoped Matrix

namespace Papers.arxiv_2207_05274

section Helpers

/-- Nonzero determinant condition for the `2 × 2` matrix entries of `M : GL (Fin 2) ℂ`. -/
lemma det_fin_two_ne_zero (M : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (M : Matrix (Fin 2) (Fin 2) ℂ) 1 1 -
      (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (M : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0 := by
  simpa [Matrix.det_fin_two] using M.det_ne_zero

/-- The action of `M ^ n` on `OnePoint ℂ` coincides with `n`-fold iteration of `(M • ·)`. -/
lemma pow_smul_onePoint (M : Matrix.GeneralLinearGroup (Fin 2) ℂ) (n : ℕ) (x : OnePoint ℂ) :
    (M ^ n) • x = (fun y : OnePoint ℂ ↦ M • y)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, Function.iterate_succ_apply', ih]

private lemma exists_smul_eq_infty (x₀ : OnePoint ℂ) :
    ∃ S : Matrix.GeneralLinearGroup (Fin 2) ℂ, S • x₀ = OnePoint.infty := by
  cases x₀ with
  | infty => exact ⟨1, by simp⟩
  | coe w =>
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, -w] (by simp), ?_⟩
      simp [OnePoint.smul_some_eq_ite]

private noncomputable def swapZeroInftyGL2 : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp)

private lemma swapZeroInftyGL2_smul_zero :
    swapZeroInftyGL2 • ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty := by
  simp [swapZeroInftyGL2, OnePoint.smul_some_eq_ite]

private lemma swapZeroInftyGL2_smul_infty :
    swapZeroInftyGL2 • (OnePoint.infty : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  simp [swapZeroInftyGL2, OnePoint.smul_infty_eq_ite]

private lemma swapZeroInftyGL2_smul_coe {z : ℂ} (hz : z ≠ 0) :
    swapZeroInftyGL2 • (z : OnePoint ℂ) = ((z⁻¹ : ℂ) : OnePoint ℂ) := by
  simp [swapZeroInftyGL2, OnePoint.smul_some_eq_ite, hz, one_div]

private lemma swapZeroInftyGL2_inv_smul_coe {z : ℂ} (hz : z ≠ 0) :
    swapZeroInftyGL2⁻¹ • (z : OnePoint ℂ) = ((z⁻¹ : ℂ) : OnePoint ℂ) := by
  apply MulAction.injective swapZeroInftyGL2; dsimp only
  rw [smul_inv_smul, swapZeroInftyGL2_smul_coe (inv_ne_zero hz), inv_inv]

private lemma swapZeroInftyGL2_inv_smul_zero :
    swapZeroInftyGL2⁻¹ • ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty := by
  apply MulAction.injective swapZeroInftyGL2; dsimp only
  rw [smul_inv_smul, swapZeroInftyGL2_smul_infty]

end Helpers

section Classification

/-- Predicate expressing that `M : GL (Fin 2) ℂ` acts as the identity map on `OnePoint ℂ`. -/
def IsIdMobius (M : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Prop :=
  (fun x : OnePoint ℂ ↦ M • x) = id

/-- Definitional unfolding lemma for `IsIdMobius`. -/
theorem isIdMobius_def (M : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    IsIdMobius M ↔ (fun x : OnePoint ℂ ↦ M • x) = id := Iff.rfl

/-- Explicit entry characterization of `IsIdMobius M`. -/
theorem isIdMobius_iff (M : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    IsIdMobius M ↔
      (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 ∧
      (M : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 ∧
      (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (M : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by
  have hdet := det_fin_two_ne_zero M
  constructor
  · intro hid
    have hc0 : (M : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 :=
      OnePoint.smul_infty_eq_self_iff.mp (congrFun hid OnePoint.infty)
    have hd0 : (M : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 :=
      fun hd' ↦ hdet (by simp [hc0, hd'])
    have h0 := congrFun hid ((0 : ℂ) : OnePoint ℂ)
    simp only [OnePoint.smul_some_eq_ite, hc0, mul_zero, zero_add, hd0, ↓reduceIte, id_eq,
      OnePoint.coe_eq_coe, div_eq_zero_iff, or_false] at h0
    have h1 := congrFun hid ((1 : ℂ) : OnePoint ℂ)
    simp only [OnePoint.smul_some_eq_ite, hc0, zero_add, hd0, ↓reduceIte, id_eq,
      OnePoint.coe_eq_coe, h0, add_zero, mul_one, div_eq_one_iff_eq hd0] at h1
    exact ⟨h0, hc0, h1⟩
  · rintro ⟨hb0, hc0, had⟩
    ext x
    have hd0 : (M : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 :=
      fun hd' ↦ hdet (by simp [hc0, hd'])
    cases x with
    | infty => exact OnePoint.smul_infty_eq_self_iff.mpr hc0
    | coe z =>
        simp only [OnePoint.smul_some_eq_ite, hc0, zero_mul, zero_add, hd0, ↓reduceIte,
          hb0, add_zero, had, id_eq, OnePoint.coe_eq_coe]
        field_simp [hd0]

/-- `IsIdMobius M` holds if and only if `M` lies in the center of `GL (Fin 2) ℂ`. -/
theorem isIdMobius_iff_mem_center (M : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    IsIdMobius M ↔ M ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ) := by
  constructor
  · intro hid
    exact TauCeti.mem_center_of_smul_zero_one_infty_eq_self
      (congrFun hid ((0 : ℂ) : OnePoint ℂ))
      (congrFun hid ((1 : ℂ) : OnePoint ℂ))
      (congrFun hid OnePoint.infty)
  · intro hmem
    rw [← TauCeti.ker_toPermHom_onePoint_eq_center] at hmem
    ext x
    exact Equiv.Perm.ext_iff.mp hmem x

/-- `lam : ℂ` is a multiplier of `M` if there exist distinct fixed points `z₀ ≠ z₁` of `M` and
`S : GL (Fin 2) ℂ` sending `z₀ ↦ 0` and `z₁ ↦ OnePoint.infty` such that `S * M * S⁻¹` acts as
`z ↦ lam * z` on `ℂ` (lines 538–539 of `arXiv:2207.05274`). -/
def HasLFTMultiplier (M : Matrix.GeneralLinearGroup (Fin 2) ℂ) (lam : ℂ) : Prop :=
  ∃ (z₀ z₁ : OnePoint ℂ) (S : Matrix.GeneralLinearGroup (Fin 2) ℂ),
    z₀ ≠ z₁ ∧ M • z₀ = z₀ ∧ M • z₁ = z₁ ∧
    S • z₀ = ((0 : ℂ) : OnePoint ℂ) ∧ S • z₁ = OnePoint.infty ∧
    ∀ z : ℂ, (S * M * S⁻¹) • (z : OnePoint ℂ) = ↑(lam * z)

/-- Definitional unfolding lemma for `HasLFTMultiplier`. -/
theorem hasLFTMultiplier_def (M : Matrix.GeneralLinearGroup (Fin 2) ℂ) (lam : ℂ) :
    HasLFTMultiplier M lam ↔
      ∃ (z₀ z₁ : OnePoint ℂ) (S : Matrix.GeneralLinearGroup (Fin 2) ℂ),
        z₀ ≠ z₁ ∧ M • z₀ = z₀ ∧ M • z₁ = z₁ ∧
        S • z₀ = ((0 : ℂ) : OnePoint ℂ) ∧ S • z₁ = OnePoint.infty ∧
        ∀ z : ℂ, (S * M * S⁻¹) • (z : OnePoint ℂ) = ↑(lam * z) := Iff.rfl

/-- Every multiplier `lam` of `M : GL (Fin 2) ℂ` is nonzero. -/
lemma hasLFTMultiplier_ne_zero {M : Matrix.GeneralLinearGroup (Fin 2) ℂ} {lam : ℂ}
    (h : HasLFTMultiplier M lam) : lam ≠ 0 := by
  rcases h with ⟨_, _, S, _, _, _, _, _, hconj⟩
  intro hlam
  have h0 := hconj 0
  have h1 := hconj 1
  rw [hlam, zero_mul] at h0 h1
  have heq : ((1 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) :=
    MulAction.injective (S * M * S⁻¹) (h1.trans h0.symm)
  exact one_ne_zero (OnePoint.coe_eq_coe.mp heq)

private lemma hasLFTMultiplier_swap_witness
    {M : Matrix.GeneralLinearGroup (Fin 2) ℂ} {lam : ℂ}
    {z₀ z₁ : OnePoint ℂ} {S : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    (hlam : lam ≠ 0) (hz₁ : M • z₁ = z₁)
    (hSz₀ : S • z₀ = ((0 : ℂ) : OnePoint ℂ)) (hSz₁ : S • z₁ = OnePoint.infty)
    (hconj : ∀ z : ℂ, (S * M * S⁻¹) • (z : OnePoint ℂ) = ↑(lam * z)) :
    (swapZeroInftyGL2 * S) • z₁ = ((0 : ℂ) : OnePoint ℂ) ∧
    (swapZeroInftyGL2 * S) • z₀ = OnePoint.infty ∧
    ∀ z : ℂ,
      ((swapZeroInftyGL2 * S) * M * (swapZeroInftyGL2 * S)⁻¹) • (z : OnePoint ℂ) =
        ↑(lam⁻¹ * z) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_smul, hSz₁, swapZeroInftyGL2_smul_infty]
  · rw [mul_smul, hSz₀, swapZeroInftyGL2_smul_zero]
  · intro z
    have hassoc : swapZeroInftyGL2 * S * M * (swapZeroInftyGL2 * S)⁻¹ =
        swapZeroInftyGL2 * (S * M * S⁻¹) * swapZeroInftyGL2⁻¹ := by
      rw [mul_inv_rev]; group
    rw [hassoc, mul_smul, mul_smul]
    by_cases hz0 : z = 0
    · subst hz0
      have h2 : (S * M * S⁻¹) • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
        rw [← hSz₁, mul_smul, mul_smul, inv_smul_smul, hz₁]
      rw [swapZeroInftyGL2_inv_smul_zero, h2, swapZeroInftyGL2_smul_infty, mul_zero]
    · rw [swapZeroInftyGL2_inv_smul_coe hz0, hconj z⁻¹,
        swapZeroInftyGL2_smul_coe (mul_ne_zero hlam (inv_ne_zero hz0)),
        OnePoint.coe_eq_coe, mul_inv, inv_inv]

/-- Swapping the two fixed points `(z₀, z₁)` inverts the multiplier `λ ↦ λ⁻¹`
(line 539 of `arXiv:2207.05274`). -/
theorem hasLFTMultiplier_inv {M : Matrix.GeneralLinearGroup (Fin 2) ℂ} {lam : ℂ}
    (h : HasLFTMultiplier M lam) : HasLFTMultiplier M lam⁻¹ := by
  have hlam : lam ≠ 0 := hasLFTMultiplier_ne_zero h
  rcases h with ⟨z₀, z₁, S, hne, hz₀, hz₁, hSz₀, hSz₁, hconj⟩
  obtain ⟨h1, h2, h3⟩ := hasLFTMultiplier_swap_witness hlam hz₁ hSz₀ hSz₁ hconj
  exact ⟨z₁, z₀, swapZeroInftyGL2 * S, hne.symm, hz₁, hz₀, h1, h2, h3⟩

/-- **Definition 2.10(a)** of `arXiv:2207.05274`: a non-identity linear fractional transformation
is *parabolic* if it has a single fixed point in `OnePoint ℂ`. -/
def IsParabolicLFT (M : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Prop :=
  ¬ IsIdMobius M ∧ ∃! z₀ : OnePoint ℂ, M • z₀ = z₀

/-- Definitional unfolding lemma for `IsParabolicLFT`. -/
theorem isParabolicLFT_def (M : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    IsParabolicLFT M ↔ ¬ IsIdMobius M ∧ ∃! z₀ : OnePoint ℂ, M • z₀ = z₀ := Iff.rfl

/-- **Definition 2.10(b)** (elliptic case) of `arXiv:2207.05274`: a non-identity linear
fractional transformation with two distinct fixed points and multiplier `λ` satisfying
`‖λ‖ = 1`. -/
def IsEllipticLFT (M : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Prop :=
  ¬ IsIdMobius M ∧ ∃ lam : ℂ, HasLFTMultiplier M lam ∧ ‖lam‖ = 1

/-- Definitional unfolding lemma for `IsEllipticLFT`. -/
theorem isEllipticLFT_def (M : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    IsEllipticLFT M ↔ ¬ IsIdMobius M ∧ ∃ lam : ℂ, HasLFTMultiplier M lam ∧ ‖lam‖ = 1 := Iff.rfl

/-- **Definition 2.10(b)** (hyperbolic case) of `arXiv:2207.05274`: a non-identity linear
fractional transformation with two distinct fixed points and real positive multiplier `λ > 0`. -/
def IsHyperbolicLFT (M : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Prop :=
  ¬ IsIdMobius M ∧ ∃ lam : ℂ, HasLFTMultiplier M lam ∧ 0 < lam.re ∧ lam.im = 0

/-- Definitional unfolding lemma for `IsHyperbolicLFT`. -/
theorem isHyperbolicLFT_def (M : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    IsHyperbolicLFT M ↔
      ¬ IsIdMobius M ∧ ∃ lam : ℂ, HasLFTMultiplier M lam ∧ 0 < lam.re ∧ lam.im = 0 :=
  Iff.rfl

/-- **Definition 2.10(b)** (loxodromic case) of `arXiv:2207.05274`: a non-identity linear
fractional transformation with two distinct fixed points that is neither elliptic nor hyperbolic. -/
def IsLoxodromicLFT (M : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Prop :=
  ¬ IsIdMobius M ∧
    (∃ z₀ z₁ : OnePoint ℂ, z₀ ≠ z₁ ∧ M • z₀ = z₀ ∧ M • z₁ = z₁) ∧
    ¬ IsEllipticLFT M ∧ ¬ IsHyperbolicLFT M

/-- Definitional unfolding lemma for `IsLoxodromicLFT`. -/
theorem isLoxodromicLFT_def (M : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    IsLoxodromicLFT M ↔
      ¬ IsIdMobius M ∧
        (∃ z₀ z₁ : OnePoint ℂ, z₀ ≠ z₁ ∧ M • z₀ = z₀ ∧ M • z₁ = z₁) ∧
        ¬ IsEllipticLFT M ∧ ¬ IsHyperbolicLFT M :=
  Iff.rfl

/-- `IsIdMobius M` depends only on the action `(· • ·)` on `OnePoint ℂ`. -/
theorem isIdMobius_congr {M₁ M₂ : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    (h : ∀ x : OnePoint ℂ, M₁ • x = M₂ • x) : IsIdMobius M₁ ↔ IsIdMobius M₂ := by
  have hfun : (fun x : OnePoint ℂ ↦ M₁ • x) = (fun x : OnePoint ℂ ↦ M₂ • x) := funext h
  simp only [IsIdMobius, hfun]

/-- `HasLFTMultiplier M lam` depends only on the action `(· • ·)` on `OnePoint ℂ`. -/
theorem hasLFTMultiplier_congr {M₁ M₂ : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    (h : ∀ x : OnePoint ℂ, M₁ • x = M₂ • x) {lam : ℂ} :
    HasLFTMultiplier M₁ lam ↔ HasLFTMultiplier M₂ lam := by
  have hconj_eq : ∀ S : Matrix.GeneralLinearGroup (Fin 2) ℂ, ∀ x : OnePoint ℂ,
      (S * M₁ * S⁻¹) • x = (S * M₂ * S⁻¹) • x := fun S x ↦ by
    simp only [mul_smul, h (S⁻¹ • x)]
  constructor
  · rintro ⟨z₀, z₁, S, hne, hz₀, hz₁, hSz₀, hSz₁, hconj⟩
    exact ⟨z₀, z₁, S, hne, h z₀ ▸ hz₀, h z₁ ▸ hz₁, hSz₀, hSz₁,
      fun z ↦ by rw [← hconj_eq S z, hconj z]⟩
  · rintro ⟨z₀, z₁, S, hne, hz₀, hz₁, hSz₀, hSz₁, hconj⟩
    exact ⟨z₀, z₁, S, hne, (h z₀).symm ▸ hz₀, (h z₁).symm ▸ hz₁, hSz₀, hSz₁,
      fun z ↦ by rw [hconj_eq S z, hconj z]⟩

/-- `IsParabolicLFT M` depends only on the action `(· • ·)` on `OnePoint ℂ`. -/
theorem isParabolicLFT_congr {M₁ M₂ : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    (h : ∀ x : OnePoint ℂ, M₁ • x = M₂ • x) : IsParabolicLFT M₁ ↔ IsParabolicLFT M₂ := by
  simp only [IsParabolicLFT, isIdMobius_congr h, h]

/-- `IsEllipticLFT M` depends only on the action `(· • ·)` on `OnePoint ℂ`. -/
theorem isEllipticLFT_congr {M₁ M₂ : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    (h : ∀ x : OnePoint ℂ, M₁ • x = M₂ • x) : IsEllipticLFT M₁ ↔ IsEllipticLFT M₂ := by
  simp only [IsEllipticLFT, isIdMobius_congr h, hasLFTMultiplier_congr h]

/-- `IsHyperbolicLFT M` depends only on the action `(· • ·)` on `OnePoint ℂ`. -/
theorem isHyperbolicLFT_congr {M₁ M₂ : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    (h : ∀ x : OnePoint ℂ, M₁ • x = M₂ • x) : IsHyperbolicLFT M₁ ↔ IsHyperbolicLFT M₂ := by
  simp only [IsHyperbolicLFT, isIdMobius_congr h, hasLFTMultiplier_congr h]

/-- `IsLoxodromicLFT M` depends only on the action `(· • ·)` on `OnePoint ℂ`. -/
theorem isLoxodromicLFT_congr {M₁ M₂ : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    (h : ∀ x : OnePoint ℂ, M₁ • x = M₂ • x) : IsLoxodromicLFT M₁ ↔ IsLoxodromicLFT M₂ := by
  simp only [IsLoxodromicLFT, isIdMobius_congr h, isEllipticLFT_congr h,
    isHyperbolicLFT_congr h, h]

/-- Every matrix in `GL (Fin 2) ℂ` has at least one fixed point in `OnePoint ℂ`. -/
theorem exists_fixedPt_smul_onePoint (M : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    ∃ z₀ : OnePoint ℂ, M • z₀ = z₀ := by
  by_cases hc : (M : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
  · exact ⟨OnePoint.infty, OnePoint.smul_infty_eq_self_iff.mpr hc⟩
  · let p : Polynomial ℂ :=
      Polynomial.C ((M : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * Polynomial.X ^ 2 +
        Polynomial.C ((M : Matrix (Fin 2) (Fin 2) ℂ) 1 1 -
          (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0) * Polynomial.X -
        Polynomial.C ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
    have hdeg : p.natDegree = 2 := by dsimp only [p]; compute_degree!
    have hnot_const : p.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)),
        hdeg]
      decide
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p hnot_const
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at hz
    have hquad : (M : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * z ^ 2 +
        ((M : Matrix (Fin 2) (Fin 2) ℂ) 1 1 - (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0) * z -
        (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := hz
    have hdet := det_fin_two_ne_zero M
    have hden : (M : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * z +
        (M : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := by
      intro hden
      have hnum : (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * z +
          (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
        linear_combination -hquad + z * hden
      by_cases hz0 : z = 0
      · simp only [hz0, mul_zero, zero_add] at hnum hden
        exact hdet (by simp [hnum, hden])
      · apply hdet
        apply mul_right_cancel₀ hz0
        linear_combination (M : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * hnum -
          (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * hden
    refine ⟨(z : OnePoint ℂ), ?_⟩
    simp only [OnePoint.smul_some_eq_ite, hden, ↓reduceIte, OnePoint.coe_eq_coe]
    rw [div_eq_iff hden]
    linear_combination -hquad

/-- Upper-triangular normal form for any `M' : GL (Fin 2) ℂ` fixing `OnePoint.infty`. -/
lemma upper_triangular_normal_form {M' : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    (hinf : M' • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty) :
    ∃ (α β : ℂ), α ≠ 0 ∧ ∀ z : ℂ, M' • (z : OnePoint ℂ) = ↑(α * z + β) := by
  have hdet := det_fin_two_ne_zero M'
  have hc : (M' : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 :=
    OnePoint.smul_infty_eq_self_iff.mp hinf
  have hd : (M' : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := fun hd ↦ hdet (by simp [hc, hd])
  have ha : (M' : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0 := fun ha ↦ hdet (by simp [ha, hc])
  refine ⟨(M' : Matrix (Fin 2) (Fin 2) ℂ) 0 0 / (M' : Matrix (Fin 2) (Fin 2) ℂ) 1 1,
    (M' : Matrix (Fin 2) (Fin 2) ℂ) 0 1 / (M' : Matrix (Fin 2) (Fin 2) ℂ) 1 1,
    div_ne_zero ha hd, fun z ↦ ?_⟩
  simp only [OnePoint.smul_some_eq_ite, hc, zero_mul, zero_add, hd, ↓reduceIte,
    OnePoint.coe_eq_coe]
  ring

/-- Parabolic normal form: if `IsParabolicLFT M` with unique fixed point `z₀`, there exist `S`
mapping `z₀ ↦ OnePoint.infty` and `β ≠ 0` such that `S * M * S⁻¹` acts as `z ↦ z + β` on `ℂ`. -/
theorem parabolic_normal_form {M : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    (hpar : IsParabolicLFT M) :
    ∃ (z₀ : OnePoint ℂ) (S : Matrix.GeneralLinearGroup (Fin 2) ℂ) (β : ℂ),
      M • z₀ = z₀ ∧ (∀ w, M • w = w → w = z₀) ∧ S • z₀ = OnePoint.infty ∧ β ≠ 0 ∧
      ∀ z : ℂ, (S * M * S⁻¹) • (z : OnePoint ℂ) = ↑(z + β) := by
  rcases hpar with ⟨hnid, z₀, hz₀, huniq⟩
  obtain ⟨S, hSz₀⟩ := exists_smul_eq_infty z₀
  have hinf : (S * M * S⁻¹) • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
    rw [← hSz₀, mul_smul, mul_smul, inv_smul_smul, hz₀]
  obtain ⟨α, β, _, hform⟩ := upper_triangular_normal_form hinf
  have hα : α = 1 := by
    by_contra hα1
    have h1a : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα1)
    let w : ℂ := β / (1 - α)
    have hw_fix' : (S * M * S⁻¹) • (w : OnePoint ℂ) = (w : OnePoint ℂ) := by
      rw [hform w, OnePoint.coe_eq_coe]; dsimp only [w]; field_simp [h1a]; ring
    let u : OnePoint ℂ := S⁻¹ • (w : OnePoint ℂ)
    have hu_fix : M • u = u := by
      apply MulAction.injective S; dsimp only
      have hconj : (S * M * S⁻¹) • (S • u) = S • (M • u) := by
        simp only [mul_smul, inv_smul_smul]
      have hSu : S • u = (w : OnePoint ℂ) := smul_inv_smul S (w : OnePoint ℂ)
      rw [hSu, hw_fix'] at hconj
      exact hconj.symm.trans hSu.symm
    have hSu : S • u = (w : OnePoint ℂ) := smul_inv_smul S (w : OnePoint ℂ)
    rw [huniq u hu_fix, hSz₀] at hSu
    exact OnePoint.coe_ne_infty w hSu.symm
  have hβ : β ≠ 0 := by
    intro hβ0; apply hnid; ext x; apply MulAction.injective S; dsimp only
    have hx : (S * M * S⁻¹) • (S • x) = S • (M • x) := by
      simp only [mul_smul, inv_smul_smul]
    have hfix' : (S * M * S⁻¹) • (S • x) = S • x := by
      cases hSx : S • x with
      | infty => exact hinf
      | coe z => rw [hform z, hα, hβ0, one_mul, add_zero]
    rw [hfix'] at hx; exact hx.symm
  refine ⟨z₀, S, β, hz₀, huniq, hSz₀, hβ, fun z ↦ ?_⟩
  rw [hform z, hα, one_mul]

private lemma isParabolic_of_shift_action {G : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    {β : ℂ} (hβ0 : β ≠ 0) (hinf : G • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty)
    (hform : ∀ z : ℂ, G • (z : OnePoint ℂ) = ↑(z + β)) :
    Matrix.GeneralLinearGroup.IsParabolic G := by
  have hc : (G : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 :=
    OnePoint.smul_infty_eq_self_iff.mp hinf
  have hdet := det_fin_two_ne_zero G
  have hd : (G : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := fun hd ↦ hdet (by simp [hc, hd])
  have h0 := hform 0
  have h1 := hform 1
  simp only [OnePoint.smul_some_eq_ite, hc, mul_zero, zero_add, hd, ↓reduceIte,
    OnePoint.coe_eq_coe, mul_one] at h0 h1
  have hb : (G : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ 0 := by
    intro hb0; rw [hb0, zero_div] at h0; exact hβ0 h0.symm
  have had : (G : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (G : Matrix (Fin 2) (Fin 2) ℂ) 1 1 :=
    (div_eq_one_iff_eq hd).mp (by linear_combination h1 - h0)
  exact (Matrix.GeneralLinearGroup.isParabolic_iff_of_upperTriangular hc).mpr ⟨had, hb⟩

/-- `IsParabolicLFT M` coincides with Mathlib's `Matrix.GeneralLinearGroup.IsParabolic M`. -/
theorem isParabolicLFT_iff_matrix_isParabolic (M : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    IsParabolicLFT M ↔ Matrix.GeneralLinearGroup.IsParabolic M := by
  constructor
  · intro hpar
    obtain ⟨z₀, S, β, hz₀, _, hSz₀, hβ0, hform⟩ := parabolic_normal_form hpar
    have hinf : (S * M * S⁻¹) • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
      rw [← hSz₀, mul_smul, mul_smul, inv_smul_smul, hz₀]
    rw [← Matrix.GeneralLinearGroup.isParabolic_conj_iff S M]
    exact isParabolic_of_shift_action hβ0 hinf hform
  · intro hpar
    refine ⟨?_, M.parabolicFixedPoint, hpar.smul_eq_self_iff.mpr rfl,
      fun w hw ↦ hpar.smul_eq_self_iff.mp hw⟩
    intro hid
    have h0 := hpar.smul_eq_self_iff.mp (congrFun hid ((0 : ℂ) : OnePoint ℂ))
    have hinf := hpar.smul_eq_self_iff.mp (congrFun hid OnePoint.infty)
    exact OnePoint.coe_ne_infty 0 (h0.trans hinf.symm)

/-- Fixed-point trichotomy for linear fractional transformations on `OnePoint ℂ`
(line 536 of `arXiv:2207.05274`): `M` is either the identity, parabolic, or has two distinct
fixed points with a multiplier. -/
theorem eq_id_or_isParabolicLFT_or_two_fixedPts (M : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    IsIdMobius M ∨ IsParabolicLFT M ∨ ∃ lam : ℂ, HasLFTMultiplier M lam := by
  by_cases hid : IsIdMobius M
  · exact Or.inl hid
  · obtain ⟨z₁, hz₁⟩ := exists_fixedPt_smul_onePoint M
    obtain ⟨S₁, hS₁z₁⟩ := exists_smul_eq_infty z₁
    have hinf : (S₁ * M * S₁⁻¹) • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
      rw [← hS₁z₁, mul_smul, mul_smul, inv_smul_smul, hz₁]
    obtain ⟨α, β, _, hform⟩ := upper_triangular_normal_form hinf
    by_cases hα1 : α = 1
    · have hβ : β ≠ 0 := by
        intro hβ0; apply hid; ext x; apply MulAction.injective S₁; dsimp only
        have hx : (S₁ * M * S₁⁻¹) • (S₁ • x) = S₁ • (M • x) := by
          simp only [mul_smul, inv_smul_smul]
        have hfix' : (S₁ * M * S₁⁻¹) • (S₁ • x) = S₁ • x := by
          cases hSx : S₁ • x with
          | infty => exact hinf
          | coe z => rw [hform z, hα1, hβ0, one_mul, add_zero]
        rw [hfix'] at hx; exact hx.symm
      refine Or.inr (Or.inl ⟨hid, z₁, hz₁, fun w hw ↦ ?_⟩)
      by_contra hwz₁
      have hSw_ne : S₁ • w ≠ OnePoint.infty :=
        fun hSw_inf ↦ hwz₁ (MulAction.injective S₁ (hSw_inf.trans hS₁z₁.symm))
      obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.mp hSw_ne
      have hconj : (S₁ * M * S₁⁻¹) • (S₁ • w) = S₁ • (M • w) := by
        simp only [mul_smul, inv_smul_smul]
      rw [hw, ← hu, hform u, hα1, one_mul, OnePoint.coe_eq_coe] at hconj
      exact hβ (by linear_combination hconj)
    · refine Or.inr (Or.inr ⟨α, ?_⟩)
      have h1a : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα1)
      let w : ℂ := β / (1 - α)
      let T : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
        Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, -w; 0, 1] (by simp)
      let S : Matrix.GeneralLinearGroup (Fin 2) ℂ := T * S₁
      let z₀ : OnePoint ℂ := S⁻¹ • ((0 : ℂ) : OnePoint ℂ)
      have hSz₀ : S • z₀ = ((0 : ℂ) : OnePoint ℂ) := smul_inv_smul S ((0 : ℂ) : OnePoint ℂ)
      have hSz₁ : S • z₁ = OnePoint.infty := by
        rw [mul_smul, hS₁z₁]; simp [T, OnePoint.smul_infty_eq_ite]
      have hne : z₀ ≠ z₁ := by
        intro heq; rw [heq, hSz₁] at hSz₀; exact OnePoint.infty_ne_coe (x := 0) hSz₀
      have hconj_T : ∀ z : ℂ, (S * M * S⁻¹) • (z : OnePoint ℂ) = ↑(α * z) := by
        intro z
        have hassoc : S * M * S⁻¹ = T * (S₁ * M * S₁⁻¹) * T⁻¹ := by
          dsimp only [S]; rw [mul_inv_rev]; group
        have hT_coe : (T : Matrix (Fin 2) (Fin 2) ℂ) = !![1, -w; 0, 1] := rfl
        have hT_smul : ∀ u : ℂ, T • (u : OnePoint ℂ) = ↑(u - w) := fun u ↦ by
          simp [OnePoint.smul_some_eq_ite, hT_coe, sub_eq_add_neg]
        have hTinv : T⁻¹ • (z : OnePoint ℂ) = ↑(z + w) := by
          apply MulAction.injective T; dsimp only
          rw [smul_inv_smul, hT_smul, add_sub_cancel_right]
        rw [hassoc, mul_smul, mul_smul, hTinv, hform (z + w), hT_smul, OnePoint.coe_eq_coe]
        dsimp only [w]; field_simp [h1a]; ring
      have hz₀ : M • z₀ = z₀ := by
        apply MulAction.injective S; dsimp only
        have hc : (S * M * S⁻¹) • (S • z₀) = S • (M • z₀) := by
          simp only [mul_smul, inv_smul_smul]
        rw [hSz₀, hconj_T 0, mul_zero] at hc
        exact hc.symm.trans hSz₀.symm
      exact ⟨z₀, z₁, S, hne, hz₀, hz₁, hSz₀, hSz₁, hconj_T⟩

private lemma hasLFTMultiplier_eq_of_same_fixedPts
    {M : Matrix.GeneralLinearGroup (Fin 2) ℂ} {lam₁ lam₂ : ℂ}
    {z₀ z₁ : OnePoint ℂ} {S₁ S₂ : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    (hS₁z₀ : S₁ • z₀ = ((0 : ℂ) : OnePoint ℂ)) (hS₁z₁ : S₁ • z₁ = OnePoint.infty)
    (hconj₁ : ∀ z : ℂ, (S₁ * M * S₁⁻¹) • (z : OnePoint ℂ) = ↑(lam₁ * z))
    (hS₂z₀ : S₂ • z₀ = ((0 : ℂ) : OnePoint ℂ)) (hS₂z₁ : S₂ • z₁ = OnePoint.infty)
    (hconj₂ : ∀ z : ℂ, (S₂ * M * S₂⁻¹) • (z : OnePoint ℂ) = ↑(lam₂ * z)) :
    lam₂ = lam₁ := by
  let T : Matrix.GeneralLinearGroup (Fin 2) ℂ := S₂ * S₁⁻¹
  have hTinf : T • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
    have h1 : S₁⁻¹ • (OnePoint.infty : OnePoint ℂ) = z₁ := by rw [← hS₁z₁, inv_smul_smul]
    rw [mul_smul, h1, hS₂z₁]
  obtain ⟨α, β, hα, hTform⟩ := upper_triangular_normal_form hTinf
  have hT0 : T • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    have h0 : S₁⁻¹ • ((0 : ℂ) : OnePoint ℂ) = z₀ := by rw [← hS₁z₀, inv_smul_smul]
    rw [mul_smul, h0, hS₂z₀]
  have hβ : β = 0 := by rw [hTform 0, mul_zero, zero_add, OnePoint.coe_eq_coe] at hT0; exact hT0
  have hTmul : ∀ z : ℂ, T • (z : OnePoint ℂ) = ↑(α * z) := fun z ↦ by rw [hTform z, hβ, add_zero]
  have hTinv_α : T⁻¹ • (α : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
    have h1 := hTmul 1; rw [mul_one] at h1; rw [← h1, inv_smul_smul]
  have hassoc : S₂ * M * S₂⁻¹ = T * (S₁ * M * S₁⁻¹) * T⁻¹ := by
    dsimp only [T]; rw [mul_inv_rev]; group
  have heval : (S₂ * M * S₂⁻¹) • (α : OnePoint ℂ) = ↑(α * (lam₁ * 1)) := by
    rw [hassoc, mul_smul, mul_smul, hTinv_α, hconj₁ 1, hTmul (lam₁ * 1)]
  rw [hconj₂ α, OnePoint.coe_eq_coe] at heval
  exact mul_right_cancel₀ hα (by linear_combination heval)

private lemma isIdMobius_of_hasLFTMultiplier_one {M : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    (h : HasLFTMultiplier M 1) : IsIdMobius M := by
  rcases h with ⟨_, z₁, S, _, _, hz₁, _, hSz₁, hconj⟩
  have hSinf : (S * M * S⁻¹) • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
    rw [← hSz₁, mul_smul, mul_smul, inv_smul_smul, hz₁]
  have hconj_id : ∀ x : OnePoint ℂ, (S * M * S⁻¹) • x = x := fun x ↦ by
    cases x with
    | infty => exact hSinf
    | coe z => rw [hconj z, one_mul]
  ext x; apply MulAction.injective S; dsimp only
  have h' := hconj_id (S • x)
  rwa [mul_smul, mul_smul, inv_smul_smul] at h'

/-- Any two multipliers `lam₁, lam₂` of the same `M : GL (Fin 2) ℂ` are equal or mutually
inverse. -/
theorem hasLFTMultiplier_eq_or_inv {M : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    {lam₁ lam₂ : ℂ} (h₁ : HasLFTMultiplier M lam₁) (h₂ : HasLFTMultiplier M lam₂) :
    lam₂ = lam₁ ∨ lam₂ = lam₁⁻¹ := by
  by_cases hlam1 : lam₁ = 1
  · subst hlam1; left
    have hMid : IsIdMobius M := isIdMobius_of_hasLFTMultiplier_one h₁
    rcases h₂ with ⟨_, _, S₂, _, _, _, _, _, hconj₂⟩
    have h1 := hconj₂ 1
    have hS₂id : (S₂ * M * S₂⁻¹) • ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
      rw [mul_smul, mul_smul, congrFun hMid (S₂⁻¹ • ((1 : ℂ) : OnePoint ℂ)), id_eq,
        smul_inv_smul]
    rw [hS₂id, mul_one, OnePoint.coe_eq_coe] at h1; exact h1.symm
  · have hlam₂ : lam₂ ≠ 0 := hasLFTMultiplier_ne_zero h₂
    rcases h₁ with ⟨z₀, z₁, S₁, _, hz₀, hz₁, hS₁z₀, hS₁z₁, hconj₁⟩
    rcases h₂ with ⟨w₀, w₁, S₂, hwne, hw₀, hw₁, hS₂w₀, hS₂w₁, hconj₂⟩
    have hfix_mem : ∀ w : OnePoint ℂ, M • w = w → w = z₀ ∨ w = z₁ := by
      intro w hw
      by_cases hwz₁ : w = z₁
      · exact Or.inr hwz₁
      · left
        have hSw_ne : S₁ • w ≠ OnePoint.infty :=
          fun hSw_inf ↦ hwz₁ (MulAction.injective S₁ (hSw_inf.trans hS₁z₁.symm))
        obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.mp hSw_ne
        have hconj : (S₁ * M * S₁⁻¹) • (S₁ • w) = S₁ • (M • w) := by
          simp only [mul_smul, inv_smul_smul]
        rw [hw, ← hu, hconj₁ u, OnePoint.coe_eq_coe] at hconj
        have hu0 : u = 0 := by
          have hsub : (lam₁ - 1) * u = 0 := by rw [sub_mul, one_mul, hconj, sub_self]
          exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hlam1)
        rw [hu0] at hu
        exact MulAction.injective S₁ (hu.symm.trans hS₁z₀.symm)
    rcases hfix_mem w₀ hw₀ with rfl | rfl <;> rcases hfix_mem w₁ hw₁ with rfl | rfl
    · exact absurd rfl hwne
    · exact Or.inl (hasLFTMultiplier_eq_of_same_fixedPts
        hS₁z₀ hS₁z₁ hconj₁ hS₂w₀ hS₂w₁ hconj₂)
    · obtain ⟨hS₂'w₁, hS₂'w₀, hconj₂'⟩ :=
        hasLFTMultiplier_swap_witness hlam₂ hw₁ hS₂w₀ hS₂w₁ hconj₂
      have hinv_eq : lam₂⁻¹ = lam₁ :=
        hasLFTMultiplier_eq_of_same_fixedPts hS₁z₀ hS₁z₁ hconj₁ hS₂'w₁ hS₂'w₀ hconj₂'
      exact Or.inr (by rw [← hinv_eq, inv_inv])
    · exact absurd rfl hwne

/-- Exhaustive classification of non-identity linear fractional transformations on `OnePoint ℂ`
(Definition 2.10 of `arXiv:2207.05274`): every non-identity `M : GL (Fin 2) ℂ` is parabolic,
elliptic, hyperbolic, or loxodromic. -/
theorem lft_classification_exhaustive {M : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    (hnid : ¬ IsIdMobius M) :
    IsParabolicLFT M ∨ IsEllipticLFT M ∨ IsHyperbolicLFT M ∨ IsLoxodromicLFT M := by
  rcases eq_id_or_isParabolicLFT_or_two_fixedPts M with hid | hpar | ⟨lam, hlam⟩
  · exact absurd hid hnid
  · exact Or.inl hpar
  · by_cases hnorm1 : ‖lam‖ = 1
    · exact Or.inr (Or.inl ⟨hnid, lam, hlam, hnorm1⟩)
    · by_cases hpos : 0 < lam.re ∧ lam.im = 0
      · exact Or.inr (Or.inr (Or.inl ⟨hnid, lam, hlam, hpos⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨hnid, ?_, ?_, ?_⟩))
        · rcases hlam with ⟨z₀, z₁, _, hne, hz₀, hz₁, _⟩
          exact ⟨z₀, z₁, hne, hz₀, hz₁⟩
        · rintro ⟨_, lam', hlam', hnorm1'⟩
          rcases hasLFTMultiplier_eq_or_inv hlam hlam' with rfl | rfl
          · exact hnorm1 hnorm1'
          · apply hnorm1; rw [norm_inv] at hnorm1'
            have hnorm_ne : ‖lam‖ ≠ 0 := norm_ne_zero_iff.mpr (hasLFTMultiplier_ne_zero hlam)
            calc ‖lam‖ = ‖lam‖ * 1 := (mul_one _).symm
              _ = ‖lam‖ * ‖lam‖⁻¹ := by rw [hnorm1']
              _ = 1 := mul_inv_cancel₀ hnorm_ne
        · rintro ⟨_, lam', hlam', hre', him'⟩
          rcases hasLFTMultiplier_eq_or_inv hlam hlam' with rfl | rfl
          · exact hpos ⟨hre', him'⟩
          · apply hpos
            have hnorm_sq : 0 < Complex.normSq lam :=
              Complex.normSq_pos.mpr (hasLFTMultiplier_ne_zero hlam)
            rw [Complex.inv_re] at hre'
            rw [Complex.inv_im] at him'
            have him0 : lam.im = 0 := by
              have hneg : -lam.im / Complex.normSq lam = 0 := him'
              rw [div_eq_zero_iff] at hneg
              rcases hneg with hneg | hsq0
              · exact neg_eq_zero.mp hneg
              · exact absurd hsq0 hnorm_sq.ne'
            exact ⟨(div_pos_iff_of_pos_right hnorm_sq).mp hre', him0⟩

private lemma not_hasLFTMultiplier_of_isParabolicLFT {M : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    (hpar : IsParabolicLFT M) {lam : ℂ} (hmult : HasLFTMultiplier M lam) : False := by
  rcases hpar with ⟨_, z₀, _, huniq⟩
  rcases hmult with ⟨w₀, w₁, _, hne, hw₀, hw₁, _⟩
  exact hne ((huniq w₀ hw₀).trans (huniq w₁ hw₁).symm)

/-- A parabolic linear fractional transformation is not elliptic. -/
theorem not_isEllipticLFT_of_isParabolicLFT {M : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    (hpar : IsParabolicLFT M) : ¬ IsEllipticLFT M :=
  fun ⟨_, _, hmult, _⟩ ↦ not_hasLFTMultiplier_of_isParabolicLFT hpar hmult

/-- A parabolic linear fractional transformation is not hyperbolic. -/
theorem not_isHyperbolicLFT_of_isParabolicLFT {M : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    (hpar : IsParabolicLFT M) : ¬ IsHyperbolicLFT M :=
  fun ⟨_, _, hmult, _⟩ ↦ not_hasLFTMultiplier_of_isParabolicLFT hpar hmult

/-- An elliptic linear fractional transformation is not hyperbolic. -/
theorem not_isHyperbolicLFT_of_isEllipticLFT {M : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    (hell : IsEllipticLFT M) : ¬ IsHyperbolicLFT M := by
  rintro ⟨_, lam₂, hmult₂, hre, him⟩
  rcases hell with ⟨hnid, lam₁, hmult₁, hnorm1⟩
  have hnorm2 : ‖lam₂‖ = 1 := by
    rcases hasLFTMultiplier_eq_or_inv hmult₁ hmult₂ with rfl | rfl
    · exact hnorm1
    · rw [norm_inv, hnorm1, inv_one]
  have hlam2_coe : lam₂ = (lam₂.re : ℂ) := Complex.ext rfl him
  have hre_eq : lam₂.re = 1 := by
    calc lam₂.re = |lam₂.re| := (abs_of_pos hre).symm
      _ = ‖(lam₂.re : ℂ)‖ := (Complex.norm_real lam₂.re).symm
      _ = ‖lam₂‖ := by rw [← hlam2_coe]
      _ = 1 := hnorm2
  have hlam2_one : lam₂ = 1 := Complex.ext hre_eq him
  exact hnid (isIdMobius_of_hasLFTMultiplier_one (hlam2_one ▸ hmult₂))

/-- A parabolic linear fractional transformation is not loxodromic. -/
theorem not_isLoxodromicLFT_of_isParabolicLFT {M : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    (hpar : IsParabolicLFT M) : ¬ IsLoxodromicLFT M := by
  rcases hpar with ⟨_, z₀, _, huniq⟩
  exact fun ⟨_, ⟨w₀, w₁, hne, hw₀, hw₁⟩, _⟩ ↦ hne ((huniq w₀ hw₀).trans (huniq w₁ hw₁).symm)

/-- An elliptic linear fractional transformation is not loxodromic. -/
theorem not_isLoxodromicLFT_of_isEllipticLFT {M : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    (hell : IsEllipticLFT M) : ¬ IsLoxodromicLFT M :=
  fun ⟨_, _, hnell, _⟩ ↦ hnell hell

/-- A hyperbolic linear fractional transformation is not loxodromic. -/
theorem not_isLoxodromicLFT_of_isHyperbolicLFT {M : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    (hhyp : IsHyperbolicLFT M) : ¬ IsLoxodromicLFT M :=
  fun ⟨_, _, _, hnhyp⟩ ↦ hnhyp hhyp

end Classification

section Witnesses

private lemma diag_not_isIdMobius {lam : ℂ} (hlam : lam ≠ 1)
    (hdet : (!![lam, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0) :
    ¬ IsIdMobius (Matrix.GeneralLinearGroup.mkOfDetNeZero !![lam, 0; 0, 1] hdet) := by
  intro hid
  have h00 := ((isIdMobius_iff _).mp hid).2.2
  have hcoe : (Matrix.GeneralLinearGroup.mkOfDetNeZero !![lam, 0; 0, 1] hdet :
      Matrix (Fin 2) (Fin 2) ℂ) = !![lam, 0; 0, 1] := rfl
  rw [hcoe] at h00
  exact hlam (by simpa using h00)

private lemma diag_hasLFTMultiplier {lam : ℂ}
    (hdet : (!![lam, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0) :
    HasLFTMultiplier (Matrix.GeneralLinearGroup.mkOfDetNeZero !![lam, 0; 0, 1] hdet) lam := by
  refine ⟨((0 : ℂ) : OnePoint ℂ), OnePoint.infty, 1, OnePoint.coe_ne_infty 0,
    ?_, ?_, by simp, by simp, fun z ↦ ?_⟩
  · simp [OnePoint.smul_some_eq_ite]
  · simp [OnePoint.smul_infty_eq_ite]
  · simp [OnePoint.smul_some_eq_ite]

/-- Non-vacuity witness: the unit shear `[[1, 1], [0, 1]]` is parabolic. -/
theorem isParabolicLFT_shear :
    IsParabolicLFT (Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by norm_num)) := by
  rw [isParabolicLFT_iff_matrix_isParabolic]
  exact (Matrix.GeneralLinearGroup.isParabolic_iff_of_upperTriangular (by simp)).mpr ⟨by simp,
    by simp⟩

/-- Non-vacuity witness: rotation `[[I, 0], [0, 1]]` is elliptic. -/
theorem isEllipticLFT_rotI :
    IsEllipticLFT (Matrix.GeneralLinearGroup.mkOfDetNeZero !![Complex.I, 0; 0, 1] (by simp)) :=
  ⟨diag_not_isIdMobius (fun h ↦ by have := congrArg Complex.im h; norm_num at this) _,
    Complex.I, diag_hasLFTMultiplier _, Complex.norm_I⟩

/-- Non-vacuity witness: real dilation `[[2, 0], [0, 1]]` is hyperbolic. -/
theorem isHyperbolicLFT_scaleTwo :
    IsHyperbolicLFT
      (Matrix.GeneralLinearGroup.mkOfDetNeZero !![(2 : ℂ), 0; 0, 1] (by norm_num)) :=
  ⟨diag_not_isIdMobius (by norm_num) _, 2, diag_hasLFTMultiplier _, by norm_num, by norm_num⟩

/-- Non-vacuity witness: complex spiral dilation `[[2 * I, 0], [0, 1]]` is loxodromic. -/
theorem isLoxodromicLFT_scaleTwoI :
    IsLoxodromicLFT
      (Matrix.GeneralLinearGroup.mkOfDetNeZero !![(2 * Complex.I : ℂ), 0; 0, 1] (by simp)) := by
  have hne : (2 * Complex.I : ℂ) ≠ 1 := fun h ↦ by have := congrArg Complex.im h; norm_num at this
  have hmult := diag_hasLFTMultiplier (by simp :
    (!![(2 * Complex.I : ℂ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0)
  rcases hmult with ⟨z₀, z₁, S, hne01, hz₀, hz₁, hSz₀, hSz₁, hconj⟩
  have hmult' : HasLFTMultiplier _ (2 * Complex.I) :=
    ⟨z₀, z₁, S, hne01, hz₀, hz₁, hSz₀, hSz₁, hconj⟩
  refine ⟨diag_not_isIdMobius hne _, ⟨z₀, z₁, hne01, hz₀, hz₁⟩, ?_, ?_⟩
  · rintro ⟨_, lam', hlam', hnorm⟩
    rcases hasLFTMultiplier_eq_or_inv hmult' hlam' with rfl | rfl <;>
      norm_num [Complex.norm_I] at hnorm
  · rintro ⟨_, lam', hlam', _, him⟩
    rcases hasLFTMultiplier_eq_or_inv hmult' hlam' with rfl | rfl
    · norm_num at him
    · simp [Complex.inv_im] at him

end Witnesses

end Papers.arxiv_2207_05274
