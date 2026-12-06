module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Chuaqui, Rodrigo Hernández,
   "Families of Homomorphic Mappings in the Polydisk", arXiv:2208.06934,
   https://arxiv.org/abs/2208.06934. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2208_06934.Preliminaries
public import Papers.arxiv_2208_06934.SchwarzianIntegrability
public import Papers.arxiv_2208_06934.SchwarzianNorm

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Möbius Normalization, Family Order, and Normalized PDE Solutions

This module formalizes the family order `λ_α`, the Möbius normalization maps `T_a`, the
normalized family `𝓕_{α,0}`, Lemma 3.1, and the associated normalized PDE solution `u` from
Section 3 of Martin Chuaqui and Rodrigo Hernández, *Families of Homomorphic Mappings in the
Polydisk* (`arXiv:2208.06934`), proved in Lean under standard Lean axioms.

## Main declarations

* `familyOrder`, `familyOrder_nonneg`, `familyOrder_mono`,
  `euclidNorm_cGrad_complexJacobian_le_familyOrder`: order `λ_α = sup_{f ∈ 𝓕_α} |∇J_f(0)|`.
* `moebiusNormMap`, `moebiusNormMatrix`, `det_moebiusNormMatrix`,
  `moebiusTransform_moebiusNormMatrix`, `isLocallyBiholomorphicOn_moebiusNormMap`,
  `schwarzianCoeff_moebiusNormMap_eq_zero`, `pow_mul_complexJacobian_moebiusNormMap`,
  `complexJacobian_moebiusNormMap`, `cGrad_complexJacobian_moebiusNormMap_zero`: the projective
  normalization maps `T_a`, their Jacobian determinant `(1 + ∑ a_i w_i)^{-(n+1)}`, and vanishing
  Oda Schwarzian.
* `normCoeff`, `normalizedMap`, `normalizedPolydiskFamily`, `lemma_moebius_normalization`,
  `exists_moebiusTransform_normalization`: normalization parameter `a = (n + 1)⁻¹ ∇J_f(0)`,
  normalized family `𝓕_{α,0}`, and Lemma 3.1.
* `eq_of_isSolution_eq_zero_cGrad_eq_zero`, `normalizedPDESol`, `normalizedPDESol_spec`,
  `exists_normalizedPDESol`: uniqueness of normalized solutions of `SchwarzianPDE`, and the
  normalized solution `u(z) = (1 + ∑ a_i f_i(z)) u_0(z)` of `(schwarzianSystem f)` together with
  its inversion and Jacobian identities.

## Source correspondence

* Section 3 (lines 448–465): order `λ_α`, normalized family `𝓕_{α,0}`, Lemma 3.1, and the
  associated PDE solution `u` with `u(0) = 1`, `∇u(0) = 0`.

## Formalization Notes

None in the subset formalized in this module.
-/

public section

noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Matrix

namespace Papers.arxiv_2208_06934

/-! ### Private calculus and linear-algebra helpers -/

private def cProj {n : ℕ} (i : Fin n) : (Fin n → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i

private lemma cPartial_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {g : ι → (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hg : ∀ a ∈ s, DifferentiableAt ℂ (g a) z) (i : Fin n) :
    cPartial i (fun w ↦ ∑ a ∈ s, g a w) z = ∑ a ∈ s, cPartial i (g a) z := by
  have hsum : HasFDerivAt (fun w ↦ ∑ a ∈ s, g a w) (∑ a ∈ s, fderiv ℂ (g a) z) z :=
    HasFDerivAt.fun_sum fun a ha ↦ (hg a ha).hasFDerivAt
  simp only [cPartial_def, hsum.fderiv, sum_apply]

private lemma cPartial_div {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) (hg0 : g z ≠ 0) (i : Fin n) :
    cPartial i (fun w ↦ f w / g w) z =
      (cPartial i f z * g z - f z * cPartial i g z) / g z ^ 2 := by
  have hinv : HasFDerivAt (fun w ↦ (g w)⁻¹) (-(g z ^ 2)⁻¹ • fderiv ℂ g z) z := by
    refine ((hasFDerivAt_inv hg0).comp z hg.hasFDerivAt).congr_fderiv ?_
    ext v; simp [smul_eq_mul, mul_comm]
  have hmul : HasFDerivAt (fun w ↦ f w / g w)
      (f z • (-(g z ^ 2)⁻¹ • fderiv ℂ g z) + (g z)⁻¹ • fderiv ℂ f z) z := by
    simpa only [div_eq_mul_inv] using hf.hasFDerivAt.fun_mul hinv
  rw [cPartial_def, hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ← cPartial_def]
  field_simp [hg0]; ring

private lemma det_shearingLower_eq_one {n : ℕ} (c : Fin n → ℂ) :
    (Matrix.of (Fin.cases (Fin.cases (1 : ℂ) (fun _ ↦ 0))
      (fun j ↦ Fin.cases (c j) (fun k ↦ if j = k then 1 else 0)))).det = 1 := by
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of (Fin.cases (Fin.cases 1 (fun _ ↦ 0))
    (fun j ↦ Fin.cases (c j) (fun k ↦ if j = k then 1 else 0)))
  have htri : L.IsLowerTriangular := fun r s hrs ↦ by
    cases r using Fin.cases with
    | zero => cases s using Fin.cases with
      | zero => exact absurd hrs (lt_irrefl _)
      | succ k => rfl
    | succ j => cases s using Fin.cases with
      | zero => exact absurd (Fin.succ_pos j) hrs.not_gt
      | succ k => simp [L, show j ≠ k from fun heq ↦ by subst heq; exact lt_irrefl _ hrs]
  rw [Matrix.det_of_isLowerTriangular L htri]
  exact Finset.prod_eq_one fun r _ ↦ by
    cases r using Fin.cases with | zero => rfl | succ j => simp [L]

private lemma isLocallyBiholomorphicOn_mono {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {Ω₁ Ω₂ : Set (Fin n → ℂ)} (hsub : Ω₁ ⊆ Ω₂)
    (hf : IsLocallyBiholomorphicOn f Ω₂) : IsLocallyBiholomorphicOn f Ω₁ := by
  rw [isLocallyBiholomorphicOn_iff] at hf ⊢
  exact ⟨hf.1.mono hsub, fun z hz ↦ hf.2 z (hsub hz)⟩

/-! ### Order of `polydiskFamily n α` -/

/-- The order `λ_α = sup_{f ∈ 𝓕_α} |∇J_f(0)|` of the normalized family `polydiskFamily n α`. -/
@[nolint defsWithUnderscore]
def familyOrder (n : ℕ) (α : ℝ) : ℝ :=
  sSup {euclidNorm (cGrad (complexJacobian f) 0) | f ∈ polydiskFamily n α}

/-- Definitional unfolding of `familyOrder`. -/
lemma familyOrder_def (n : ℕ) (α : ℝ) :
    familyOrder n α =
      sSup {euclidNorm (cGrad (complexJacobian f) 0) | f ∈ polydiskFamily n α} := by rfl

/-- Nonnegativity of `familyOrder n α`. -/
lemma familyOrder_nonneg (n : ℕ) (α : ℝ) : 0 ≤ familyOrder n α := by
  rw [familyOrder_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨_, _, rfl⟩
  exact euclidNorm_nonneg _

/-- For negative `α`, `familyOrder n α = 0`. -/
lemma familyOrder_eq_zero_of_neg {n : ℕ} {α : ℝ} (hα : α < 0) : familyOrder n α = 0 := by
  simp [familyOrder_def, polydiskFamily_eq_empty_of_neg hα]

/-- Monotonicity of `familyOrder n α` in `α`, guarded by boundedness on the larger family. -/
lemma familyOrder_mono {n : ℕ} {α β : ℝ} (hαβ : α ≤ β)
    (hbdd : BddAbove {euclidNorm (cGrad (complexJacobian f) 0) | f ∈ polydiskFamily n β}) :
    familyOrder n α ≤ familyOrder n β := by
  by_cases hα : 0 ≤ α
  · rw [familyOrder_def, familyOrder_def]
    refine csSup_le_csSup hbdd ?_ ?_
    · exact ⟨_, id, id_mem_polydiskFamily hα, rfl⟩
    · rintro x ⟨f, hf, rfl⟩
      exact ⟨f, polydiskFamily_mono hαβ hf, rfl⟩
  · rw [familyOrder_eq_zero_of_neg (not_le.mp hα)]
    exact familyOrder_nonneg n β

/-- Pointwise bound `|∇J_f(0)| ≤ λ_α` for every `f ∈ polydiskFamily n α`, guarded by
boundedness of the supremum set. -/
lemma euclidNorm_cGrad_complexJacobian_le_familyOrder {n : ℕ} {α : ℝ}
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : f ∈ polydiskFamily n α)
    (hbdd : BddAbove {euclidNorm (cGrad (complexJacobian g) 0) | g ∈ polydiskFamily n α}) :
    euclidNorm (cGrad (complexJacobian f) 0) ≤ familyOrder n α :=
  le_csSup hbdd ⟨f, hf, rfl⟩

/-- Characterization of `BddAbove` and `familyOrder n α ≤ C` via a uniform bound over
`polydiskFamily n α`. -/
theorem familyOrder_le_iff {n : ℕ} (α C : ℝ) :
    (BddAbove {euclidNorm (cGrad (complexJacobian f) 0) | f ∈ polydiskFamily n α} ∧
        familyOrder n α ≤ C) ↔
      (0 ≤ C ∧ ∀ f ∈ polydiskFamily n α, euclidNorm (cGrad (complexJacobian f) 0) ≤ C) := by
  refine ⟨fun ⟨hbdd, hle⟩ ↦ ?_, fun ⟨hC, hbound⟩ ↦ ?_⟩
  · refine ⟨(familyOrder_nonneg n α).trans hle, fun f hf ↦ ?_⟩
    exact (euclidNorm_cGrad_complexJacobian_le_familyOrder hf hbdd).trans hle
  · refine ⟨⟨C, ?_⟩, ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact hbound f hf
    · rw [familyOrder_def]
      refine Real.sSup_le ?_ hC
      rintro _ ⟨f, hf, rfl⟩
      exact hbound f hf

/-! ### Möbius Normalization Maps `T_a` and Normalized Family `𝓕_{α,0}` -/

/-- The Möbius normalization map `T_a(w)_m = w_m / (1 + ∑ i, a_i w_i)`. -/
@[nolint defsWithUnderscore]
def moebiusNormMap {n : ℕ} (a w : Fin n → ℂ) : Fin n → ℂ :=
  fun m ↦ w m / (1 + ∑ i : Fin n, a i * w i)

/-- Definitional unfolding of `moebiusNormMap`. -/
lemma moebiusNormMap_def {n : ℕ} (a w : Fin n → ℂ) :
    moebiusNormMap a w = fun m ↦ w m / (1 + ∑ i : Fin n, a i * w i) := by rfl

/-- Coordinate evaluation of `moebiusNormMap`. -/
@[simp, grind =] lemma moebiusNormMap_apply {n : ℕ} (a w : Fin n → ℂ) (m : Fin n) :
    moebiusNormMap a w m = w m / (1 + ∑ i : Fin n, a i * w i) := by rfl

/-- `moebiusNormMap a` maps `0` to `0`. -/
@[simp, grind =] lemma moebiusNormMap_zero {n : ℕ} (a : Fin n → ℂ) :
    moebiusNormMap a 0 = 0 := by
  ext m; simp

/-- `moebiusNormMap 0` is the identity map. -/
@[simp, grind =] lemma moebiusNormMap_zero_left {n : ℕ} (w : Fin n → ℂ) :
    moebiusNormMap 0 w = w := by
  ext m; simp

/-- Group composition law `T_b (T_a(w)) = T_{a + b}(w)` whenever `1 + ∑ i, a_i w_i ≠ 0`. -/
lemma moebiusNormMap_add {n : ℕ} {a b w : Fin n → ℂ}
    (hw : 1 + ∑ i : Fin n, a i * w i ≠ 0) :
    moebiusNormMap b (moebiusNormMap a w) = moebiusNormMap (a + b) w := by
  let D : ℂ := 1 + ∑ i : Fin n, a i * w i
  have hden : 1 + ∑ i : Fin n, b i * moebiusNormMap a w i =
      (1 + ∑ i : Fin n, (a + b) i * w i) / D := by
    have hsum : ∑ i : Fin n, b i * moebiusNormMap a w i =
        (∑ i : Fin n, b i * w i) / D := by
      simp only [moebiusNormMap_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change b i * (w i / D) = b i * w i / D
      ring
    rw [hsum]
    have hadd : ∑ i : Fin n, (a + b) i * w i =
        (∑ i : Fin n, a i * w i) + ∑ i : Fin n, b i * w i := by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hadd]
    dsimp only [D]
    field_simp [hw]
    ring
  ext m
  rw [moebiusNormMap_apply, moebiusNormMap_apply, moebiusNormMap_apply, hden]
  change (w m / D) / ((1 + ∑ i : Fin n, (a + b) i * w i) / D) = _
  exact div_div_div_cancel_right₀ hw _ _

/-- Left inversion identity `T_{-a}(T_a(w)) = w` when `1 + ∑ i, a_i w_i ≠ 0`. -/
lemma moebiusNormMap_neg_comp {n : ℕ} {a w : Fin n → ℂ}
    (hw : 1 + ∑ i : Fin n, a i * w i ≠ 0) :
    moebiusNormMap (-a) (moebiusNormMap a w) = w := by
  rw [moebiusNormMap_add hw, add_neg_cancel, moebiusNormMap_zero_left]

/-- Right inversion identity `T_a(T_{-a}(w)) = w` when `1 - ∑ i, a_i w_i ≠ 0`. -/
lemma moebiusNormMap_comp_neg {n : ℕ} {a w : Fin n → ℂ}
    (hw : 1 - ∑ i : Fin n, a i * w i ≠ 0) :
    moebiusNormMap a (moebiusNormMap (-a) w) = w := by
  have hw' : 1 + ∑ i : Fin n, (-a) i * w i ≠ 0 := by
    simpa [sub_eq_add_neg, Finset.sum_neg_distrib] using hw
  simpa using moebiusNormMap_neg_comp hw'

/-- Reciprocal denominator identity `(1 - ∑ i, a_i T_a(w)_i) * (1 + ∑ i, a_i w_i) = 1`. -/
lemma one_sub_sum_mul_moebiusNormMap_mul {n : ℕ} {a w : Fin n → ℂ}
    (hw : 1 + ∑ i : Fin n, a i * w i ≠ 0) :
    (1 - ∑ i : Fin n, a i * moebiusNormMap a w i) * (1 + ∑ i : Fin n, a i * w i) = 1 := by
  have hsum : ∑ i : Fin n, a i * moebiusNormMap a w i =
      (∑ i : Fin n, a i * w i) / (1 + ∑ i : Fin n, a i * w i) := by
    simp only [moebiusNormMap_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  field_simp [hw]
  ring

/-- Explicit reciprocal identity `1 - ∑ i, a_i T_a(w)_i = (1 + ∑ i, a_i w_i)⁻¹`. -/
lemma one_sub_sum_mul_moebiusNormMap_eq_inv {n : ℕ} {a w : Fin n → ℂ}
    (hw : 1 + ∑ i : Fin n, a i * w i ≠ 0) :
    1 - ∑ i : Fin n, a i * moebiusNormMap a w i = (1 + ∑ i : Fin n, a i * w i)⁻¹ :=
  eq_inv_of_mul_eq_one_left (one_sub_sum_mul_moebiusNormMap_mul hw)

/-- The `(n + 1) × (n + 1)` projective matrix representing `moebiusNormMap a`. -/
@[nolint defsWithUnderscore]
def moebiusNormMatrix {n : ℕ} (a : Fin n → ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of (Fin.cases (Fin.cases 1 a) (fun i ↦ Fin.cases 0 (fun j ↦ if i = j then 1 else 0)))

/-- Definitional unfolding of `moebiusNormMatrix`. -/
lemma moebiusNormMatrix_def {n : ℕ} (a : Fin n → ℂ) :
    moebiusNormMatrix a =
      Matrix.of (Fin.cases (Fin.cases 1 a)
        (fun i ↦ Fin.cases 0 (fun j ↦ if i = j then 1 else 0))) := by rfl

@[simp, grind =] lemma moebiusNormMatrix_apply_zero_zero {n : ℕ} (a : Fin n → ℂ) :
    moebiusNormMatrix a 0 0 = 1 := by rfl

@[simp, grind =] lemma moebiusNormMatrix_apply_zero_succ {n : ℕ} (a : Fin n → ℂ) (j : Fin n) :
    moebiusNormMatrix a 0 j.succ = a j := by rfl

@[simp, grind =] lemma moebiusNormMatrix_apply_succ_zero {n : ℕ} (a : Fin n → ℂ) (i : Fin n) :
    moebiusNormMatrix a i.succ 0 = 0 := by rfl

@[simp, grind =] lemma moebiusNormMatrix_apply_succ_succ {n : ℕ} (a : Fin n → ℂ)
    (i j : Fin n) : moebiusNormMatrix a i.succ j.succ = if i = j then 1 else 0 := by rfl

/-- The matrix `moebiusNormMatrix a` is upper triangular with `1`s on the diagonal, hence
has determinant `1`. -/
lemma det_moebiusNormMatrix {n : ℕ} (a : Fin n → ℂ) : (moebiusNormMatrix a).det = 1 := by
  have htri : (moebiusNormMatrix a).IsUpperTriangular := fun r s hrs ↦ by
    cases r using Fin.cases with
    | zero => cases s using Fin.cases with
      | zero => exact absurd hrs (lt_irrefl _)
      | succ j => exact absurd (Fin.succ_pos j) hrs.not_gt
    | succ i => cases s using Fin.cases with
      | zero => rfl
      | succ j =>
          have hij : i ≠ j := fun heq ↦ by subst heq; exact lt_irrefl _ hrs
          simp [hij]
  rw [Matrix.det_of_isUpperTriangular htri]
  exact Finset.prod_eq_one fun r _ ↦ by
    cases r using Fin.cases with | zero => rfl | succ i => simp

/-- `moebiusNormMatrix a` has unit determinant. -/
lemma isUnit_det_moebiusNormMatrix {n : ℕ} (a : Fin n → ℂ) : IsUnit (moebiusNormMatrix a).det := by
  rw [det_moebiusNormMatrix]; exact isUnit_one

@[simp] lemma moebiusLinearForm_moebiusNormMatrix_zero {n : ℕ} (a w : Fin n → ℂ) :
    moebiusLinearForm (moebiusNormMatrix a) 0 w = 1 + ∑ i : Fin n, a i * w i := by
  simp [moebiusLinearForm_def]

@[simp] lemma moebiusLinearForm_moebiusNormMatrix_succ {n : ℕ} (a w : Fin n → ℂ) (m : Fin n) :
    moebiusLinearForm (moebiusNormMatrix a) m.succ w = w m := by
  simp [moebiusLinearForm_def]

/-- Identification of `moebiusNormMap a` with `moebiusTransform (moebiusNormMatrix a)`. -/
lemma moebiusTransform_moebiusNormMatrix {n : ℕ} (a : Fin n → ℂ) :
    moebiusTransform (moebiusNormMatrix a) = moebiusNormMap a := by
  ext w m
  simp [moebiusTransform_apply, moebiusNormMap_apply]

/-- The domain `{w | 1 + ∑ i, a_i w_i ≠ 0}` of `moebiusNormMap a` is open. -/
lemma isOpen_moebiusNormMap_domain {n : ℕ} (a : Fin n → ℂ) :
    IsOpen {w : Fin n → ℂ | 1 + ∑ i : Fin n, a i * w i ≠ 0} := by
  have hdiff : Differentiable ℂ (fun w : Fin n → ℂ ↦ 1 + ∑ i : Fin n, a i * w i) :=
    (differentiable_const 1).add
      (Differentiable.fun_sum fun i _ ↦ (differentiable_const (a i)).mul (differentiable_apply i))
  exact hdiff.continuous.isOpen_preimage _ isClosed_singleton.isOpen_compl

/-- Every Möbius normalization map `moebiusNormMap a` is locally biholomorphic on
`{w | 1 + ∑ i, a_i w_i ≠ 0}`. -/
theorem isLocallyBiholomorphicOn_moebiusNormMap {n : ℕ} (a : Fin n → ℂ) :
    IsLocallyBiholomorphicOn (moebiusNormMap a)
      {w : Fin n → ℂ | 1 + ∑ i : Fin n, a i * w i ≠ 0} := by
  have hM := (schwarzianCoeff_moebiusTransform_eq_zero (isUnit_det_moebiusNormMatrix a)).1
  simpa [moebiusTransform_moebiusNormMatrix] using hM

/-- Oda's Schwarzian coefficients of `moebiusNormMap a` vanish identically on
`{w | 1 + ∑ i, a_i w_i ≠ 0}`. -/
theorem schwarzianCoeff_moebiusNormMap_eq_zero {n : ℕ} (a : Fin n → ℂ) :
    ∀ w ∈ {w : Fin n → ℂ | 1 + ∑ i : Fin n, a i * w i ≠ 0}, ∀ k i j,
      schwarzianCoeff (moebiusNormMap a) k i j w = 0 := by
  have hM := (schwarzianCoeff_moebiusTransform_eq_zero (isUnit_det_moebiusNormMatrix a)).2
  simpa [moebiusTransform_moebiusNormMatrix] using hM

/-- Explicit Jacobian matrix entries of `moebiusNormMap a` on `{w | 1 + ∑ i, a_i w_i ≠ 0}`. -/
lemma jacMatrix_moebiusNormMap_apply {n : ℕ} (a : Fin n → ℂ) {w : Fin n → ℂ}
    (hw : 1 + ∑ i : Fin n, a i * w i ≠ 0) (l j : Fin n) :
    jacMatrix (moebiusNormMap a) w l j =
      ((if l = j then (1 : ℂ) else 0) * (1 + ∑ i : Fin n, a i * w i) - w l * a j) /
        (1 + ∑ i : Fin n, a i * w i) ^ 2 := by
  let D : (Fin n → ℂ) → ℂ := fun x ↦ 1 + ∑ i : Fin n, a i * x i
  have hD_diff : Differentiable ℂ D :=
    (differentiable_const 1).add
      (Differentiable.fun_sum fun i _ ↦ (differentiable_const (a i)).mul (differentiable_apply i))
  have hD_part : cPartial j D w = a j := by
    have hs : HasFDerivAt (fun x : Fin n → ℂ ↦ ∑ i : Fin n, a i * x i)
        (∑ i : Fin n, a i • cProj i) w :=
      HasFDerivAt.fun_sum fun i _ ↦ (cProj i).hasFDerivAt.const_mul (a i)
    rw [cPartial_def]
    change fderiv ℂ (fun x ↦ 1 + ∑ i : Fin n, a i * x i) w (Pi.single j 1) = a j
    rw [(hs.const_add 1).fderiv, sum_apply]
    simp [cProj, Pi.single_apply, smul_eq_mul]
  have hnum_part : cPartial j (fun x : Fin n → ℂ ↦ x l) w = if l = j then 1 else 0 := by
    have hl : HasFDerivAt (fun x : Fin n → ℂ ↦ x l) (cProj l) w := (cProj l).hasFDerivAt
    rw [cPartial_def, hl.fderiv]
    simp [cProj, Pi.single_apply]
  rw [jacMatrix_apply]
  change cPartial j (fun x ↦ x l / D x) w = _
  rw [cPartial_div ((differentiable_apply l) w) (hD_diff w) hw j, hnum_part, hD_part]

/-- The Jacobian matrix of `moebiusNormMap a` at `0` is the identity matrix `1`. -/
@[simp] lemma jacMatrix_moebiusNormMap_zero {n : ℕ} (a : Fin n → ℂ) :
    jacMatrix (moebiusNormMap a) 0 = 1 := by
  ext l j
  rw [jacMatrix_moebiusNormMap_apply a (by simp)]
  simp [Matrix.one_apply]

/-- Determinant identity `(1 + ∑ i, a_i w_i)^(n + 1) * J_{T_a}(w) = 1` on
`{w | 1 + ∑ i, a_i w_i ≠ 0}`. -/
theorem pow_mul_complexJacobian_moebiusNormMap {n : ℕ} (a : Fin n → ℂ) {w : Fin n → ℂ}
    (hw : 1 + ∑ i : Fin n, a i * w i ≠ 0) :
    (1 + ∑ i : Fin n, a i * w i) ^ (n + 1) * complexJacobian (moebiusNormMap a) w = 1 := by
  let D : ℂ := 1 + ∑ i : Fin n, a i * w i
  let E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of (Fin.cases (Fin.cases 1 w)
    (fun i ↦ Fin.cases 0 (fun j ↦ if i = j then 1 else 0)))
  have hE_tri : E.IsUpperTriangular := fun r s hrs ↦ by
    cases r using Fin.cases with
    | zero => cases s using Fin.cases with
      | zero => exact absurd hrs (lt_irrefl _)
      | succ j => exact absurd (Fin.succ_pos j) hrs.not_gt
    | succ i => cases s using Fin.cases with
      | zero => rfl
      | succ j =>
          have hij : i ≠ j := fun heq ↦ by subst heq; exact lt_irrefl _ hrs
          simp [E, hij]
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hE_tri]
    exact Finset.prod_eq_one fun r _ ↦ by
      cases r using Fin.cases with | zero => rfl | succ i => simp [E]
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := E * (moebiusNormMatrix a)ᵀ
  have hU_det : U.det = 1 := by
    rw [Matrix.det_mul, hE_det, one_mul, Matrix.det_transpose, det_moebiusNormMatrix]
  have hU00 : U 0 0 = D := by
    simp [U, E, D, Matrix.mul_apply, Fin.sum_univ_succ, mul_comm]
  have hU0s : ∀ m : Fin n, U 0 m.succ = w m := fun m ↦ by
    simp [U, E, Matrix.mul_apply, Fin.sum_univ_succ]
  have hUs0 : ∀ j : Fin n, U j.succ 0 = a j := fun j ↦ by
    simp [U, E, Matrix.mul_apply, Fin.sum_univ_succ]
  have hUss : ∀ j m : Fin n, U j.succ m.succ = if j = m then 1 else 0 := fun j m ↦ by
    simp only [U, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply,
      moebiusNormMatrix_apply_succ_zero, mul_zero, zero_add, moebiusNormMatrix_apply_succ_succ]
    change ∑ k : Fin n, (if j = k then (1 : ℂ) else 0) * (if m = k then 1 else 0) = _
    by_cases hjm : j = m <;> simp [hjm]
  let c : Fin n → ℂ := fun j ↦ -(a j / D)
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of (Fin.cases (Fin.cases 1 (fun _ ↦ 0))
      (fun j ↦ Fin.cases (c j) (fun k ↦ if j = k then 1 else 0)))
  have hD : D ≠ 0 := hw
  have hLU_00 : (L * U) 0 0 = D := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [L, hU00]
  have hLU_col0 : ∀ j : Fin n, (L * U) j.succ 0 = 0 := fun j ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have hsum : ∑ k : Fin n, L j.succ k.succ * U k.succ 0 = a j := by
      simp [L, hUs0, ite_mul]
    change L j.succ 0 * U 0 0 + ∑ k : Fin n, L j.succ k.succ * U k.succ 0 = 0
    rw [hsum, hU00]
    change -(a j / D) * D + a j = 0
    field_simp [hD]
    ring
  have hLU_sub : ∀ j m : Fin n,
      (L * U) j.succ m.succ = D * jacMatrix (moebiusNormMap a) w m j := fun j m ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have hsum : ∑ k : Fin n, L j.succ k.succ * U k.succ m.succ = if j = m then 1 else 0 := by
      simp only [L, Matrix.of_apply, Fin.cases_succ, hUss, ite_mul, one_mul, zero_mul]
      simp [eq_comm]
    change L j.succ 0 * U 0 m.succ + ∑ k : Fin n, L j.succ k.succ * U k.succ m.succ = _
    rw [hsum, hU0s, jacMatrix_moebiusNormMap_apply a hw m j]
    change -(a j / D) * w m + (if j = m then 1 else 0) =
      D * (((if m = j then (1 : ℂ) else 0) * D - w m * a j) / D ^ 2)
    by_cases hjm : j = m
    · subst hjm; simp only [↓reduceIte, one_mul]; field_simp [hD]; ring
    · have hmj : m ≠ j := Ne.symm hjm
      simp only [hjm, hmj, ↓reduceIte, zero_mul, zero_sub, add_zero]
      field_simp [hD]
  have hLU_det : (L * U).det = D ^ (n + 1) * complexJacobian (moebiusNormMap a) w := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have htail : ∑ j : Fin n, (-1 : ℂ) ^ ((j.succ : ℕ)) * (L * U) j.succ 0 *
        ((L * U).submatrix j.succ.succAbove Fin.succ).det = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hLU_col0 j, mul_zero, zero_mul]
    have hsub : (L * U).submatrix Fin.succ Fin.succ = D • (jacMatrix (moebiusNormMap a) w)ᵀ := by
      ext j m
      simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply]
      exact hLU_sub j m
    rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hLU_00, hsub,
      Matrix.det_smul, Fintype.card_fin, Matrix.det_transpose, complexJacobian_def, ← mul_assoc,
      ← pow_succ']
  rw [← hLU_det, Matrix.det_mul, det_shearingLower_eq_one c, hU_det, mul_one]

/-- Explicit Jacobian determinant `J_{T_a}(w) = ((1 + ∑ i, a_i w_i)^(n + 1))⁻¹` on
`{w | 1 + ∑ i, a_i w_i ≠ 0}`. -/
theorem complexJacobian_moebiusNormMap {n : ℕ} (a : Fin n → ℂ) {w : Fin n → ℂ}
    (hw : 1 + ∑ i : Fin n, a i * w i ≠ 0) :
    complexJacobian (moebiusNormMap a) w = ((1 + ∑ i : Fin n, a i * w i) ^ (n + 1))⁻¹ :=
  eq_inv_of_mul_eq_one_right (pow_mul_complexJacobian_moebiusNormMap a hw)

/-- Integer-power form `J_{T_a}(w) = (1 + ∑ i, a_i w_i)^(-(n + 1))` on
`{w | 1 + ∑ i, a_i w_i ≠ 0}`. -/
lemma complexJacobian_moebiusNormMap_zpow {n : ℕ} (a : Fin n → ℂ) {w : Fin n → ℂ}
    (hw : 1 + ∑ i : Fin n, a i * w i ≠ 0) :
    complexJacobian (moebiusNormMap a) w = (1 + ∑ i : Fin n, a i * w i) ^ (-(n + 1 : ℤ)) := by
  rw [complexJacobian_moebiusNormMap a hw, zpow_neg, ← Nat.cast_succ, zpow_natCast]

/-- Value of the Jacobian determinant of `moebiusNormMap a` at `0`. -/
@[simp] lemma complexJacobian_moebiusNormMap_zero {n : ℕ} (a : Fin n → ℂ) :
    complexJacobian (moebiusNormMap a) 0 = 1 := by
  rw [complexJacobian_def, jacMatrix_moebiusNormMap_zero, Matrix.det_one]

/-- Gradient of `J_{T_a}` at the origin: `∇J_{T_a}(0) = -(n + 1) a`. -/
theorem cGrad_complexJacobian_moebiusNormMap_zero {n : ℕ} (a : Fin n → ℂ) :
    cGrad (complexJacobian (moebiusNormMap a)) 0 = -((n : ℂ) + 1) • a := by
  let Ωa : Set (Fin n → ℂ) := {w : Fin n → ℂ | 1 + ∑ i : Fin n, a i * w i ≠ 0}
  have hΩa : IsOpen Ωa := isOpen_moebiusNormMap_domain a
  have h0Ωa : (0 : Fin n → ℂ) ∈ Ωa := by simp [Ωa]
  have hev : complexJacobian (moebiusNormMap a) =ᶠ[𝓝 (0 : Fin n → ℂ)]
      fun w ↦ ((1 + ∑ i : Fin n, a i * w i) ^ (n + 1))⁻¹ := by
    filter_upwards [hΩa.mem_nhds h0Ωa] with w hw
    exact complexJacobian_moebiusNormMap a hw
  let Llin : (Fin n → ℂ) →L[ℂ] ℂ := ∑ i : Fin n, a i • cProj i
  have hD : HasFDerivAt (fun w : Fin n → ℂ ↦ 1 + ∑ i : Fin n, a i * w i) Llin 0 := by
    have hs : HasFDerivAt (fun w : Fin n → ℂ ↦ ∑ i : Fin n, a i * w i) Llin 0 :=
      HasFDerivAt.fun_sum fun i _ ↦ (cProj i).hasFDerivAt.const_mul (a i)
    exact hs.const_add 1
  have hpow : HasFDerivAt (fun w : Fin n → ℂ ↦ (1 + ∑ i : Fin n, a i * w i) ^ (n + 1))
      (((n + 1 : ℕ) : ℂ) • Llin) 0 := by
    have h := hD.pow (n + 1)
    simpa [nsmul_eq_mul] using h
  have hpow0 : (1 + ∑ i : Fin n, a i * (0 : Fin n → ℂ) i) ^ (n + 1) ≠ 0 := by simp
  have hinv : HasFDerivAt (fun w : Fin n → ℂ ↦ ((1 + ∑ i : Fin n, a i * w i) ^ (n + 1))⁻¹)
      (-((n + 1 : ℕ) : ℂ) • Llin) 0 := by
    have hcomp := (hasFDerivAt_inv hpow0).comp 0 hpow
    refine hcomp.congr_fderiv ?_
    ext v
    simp [Llin, smul_eq_mul]
    ring
  ext k
  rw [cGrad_apply, cPartial_def, hev.fderiv_eq, hinv.fderiv]
  simp only [smul_apply, smul_eq_mul, Llin, sum_apply,
    cProj, ContinuousLinearMap.proj_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply]
  push_cast
  ring

/-- The Möbius normalization parameter `a = (1 / (n + 1)) ∇J_f(0)`. -/
@[nolint defsWithUnderscore]
def normCoeff {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) : Fin n → ℂ :=
  (1 / ((n : ℂ) + 1)) • cGrad (complexJacobian f) 0

/-- Definitional unfolding of `normCoeff`. -/
lemma normCoeff_def {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) :
    normCoeff f = (1 / ((n : ℂ) + 1)) • cGrad (complexJacobian f) 0 := by rfl

/-- Coordinate evaluation of `normCoeff`. -/
@[simp] lemma normCoeff_apply {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) (i : Fin n) :
    normCoeff f i = ((n : ℂ) + 1)⁻¹ * cPartial i (complexJacobian f) 0 := by
  simp [normCoeff]

/-- Euclidean norm of `normCoeff f` in terms of `|∇J_f(0)|`. -/
lemma euclidNorm_normCoeff {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) :
    euclidNorm (normCoeff f) = (1 / ((n : ℝ) + 1)) * euclidNorm (cGrad (complexJacobian f) 0) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [normCoeff_def, euclidNorm_smul]
  have hnorm : ‖(1 : ℂ) / ((n : ℂ) + 1)‖ = 1 / ((n : ℝ) + 1) := by
    have hc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [norm_div, norm_one, hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn1]
  rw [hnorm]

/-- Order bound `|a| ≤ λ_α / (n + 1)` for `f ∈ polydiskFamily n α`. -/
lemma euclidNorm_normCoeff_le {n : ℕ} {α : ℝ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    (hf : f ∈ polydiskFamily n α)
    (hbdd : BddAbove {euclidNorm (cGrad (complexJacobian g) 0) | g ∈ polydiskFamily n α}) :
    euclidNorm (normCoeff f) ≤ familyOrder n α / ((n : ℝ) + 1) := by
  rw [euclidNorm_normCoeff, one_div, div_eq_mul_inv, mul_comm (familyOrder n α)]
  exact mul_le_mul_of_nonneg_left (euclidNorm_cGrad_complexJacobian_le_familyOrder hf hbdd)
    (by positivity)

/-- The Möbius-normalized map `g = T_a ∘ f` with `a = normCoeff f`. -/
@[nolint defsWithUnderscore]
def normalizedMap {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) : (Fin n → ℂ) → (Fin n → ℂ) :=
  moebiusNormMap (normCoeff f) ∘ f

/-- Definitional unfolding of `normalizedMap`. -/
lemma normalizedMap_def {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) :
    normalizedMap f = moebiusNormMap (normCoeff f) ∘ f := by rfl

/-- Pointwise evaluation of `normalizedMap`. -/
@[simp, grind =] lemma normalizedMap_apply {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (z : Fin n → ℂ) : normalizedMap f z = moebiusNormMap (normCoeff f) (f z) := by rfl

/-- The normalization coefficient of `id` vanishes. -/
@[simp] lemma normCoeff_id (n : ℕ) : normCoeff (id : (Fin n → ℂ) → (Fin n → ℂ)) = 0 := by
  ext i
  have hJ : complexJacobian (id : (Fin n → ℂ) → (Fin n → ℂ)) = fun _ ↦ 1 := by
    ext w; rw [complexJacobian_def, jacMatrix_id, Matrix.det_one]
  simp [normCoeff_apply, hJ, cPartial_def]

/-- The Möbius normalization of `id` is `id`. -/
@[simp] lemma normalizedMap_id (n : ℕ) :
    normalizedMap (id : (Fin n → ℂ) → (Fin n → ℂ)) = id := by
  rw [normalizedMap_def, normCoeff_id]
  ext z m; simp

/-- The normalized family `𝓕_{α,0} = {T_a ∘ f | f ∈ 𝓕_α}`. -/
@[nolint defsWithUnderscore]
def normalizedPolydiskFamily (n : ℕ) (α : ℝ) : Set ((Fin n → ℂ) → (Fin n → ℂ)) :=
  normalizedMap '' polydiskFamily n α

/-- Definitional unfolding of `normalizedPolydiskFamily`. -/
lemma normalizedPolydiskFamily_def (n : ℕ) (α : ℝ) :
    normalizedPolydiskFamily n α = normalizedMap '' polydiskFamily n α := by rfl

/-- Membership characterization for `normalizedPolydiskFamily`. -/
lemma mem_normalizedPolydiskFamily_iff {n : ℕ} {α : ℝ} {g : (Fin n → ℂ) → (Fin n → ℂ)} :
    g ∈ normalizedPolydiskFamily n α ↔ ∃ f ∈ polydiskFamily n α, normalizedMap f = g := by rfl

/-- The identity map belongs to `normalizedPolydiskFamily n α` whenever `0 ≤ α`. -/
lemma id_mem_normalizedPolydiskFamily {n : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    (id : (Fin n → ℂ) → (Fin n → ℂ)) ∈ normalizedPolydiskFamily n α :=
  ⟨id, id_mem_polydiskFamily hα, normalizedMap_id n⟩

/-- Monotonicity of `normalizedPolydiskFamily` in `α`. -/
lemma normalizedPolydiskFamily_mono {n : ℕ} {α β : ℝ} (hαβ : α ≤ β) :
    normalizedPolydiskFamily n α ⊆ normalizedPolydiskFamily n β :=
  Set.image_mono (polydiskFamily_mono hαβ)

/-- For negative `α`, `normalizedPolydiskFamily n α` is empty. -/
lemma normalizedPolydiskFamily_eq_empty_of_neg {n : ℕ} {α : ℝ} (hα : α < 0) :
    normalizedPolydiskFamily n α = ∅ := by
  simp [normalizedPolydiskFamily_def, polydiskFamily_eq_empty_of_neg hα]

/-! ### Lemma 3.1: Möbius Normalization -/

/-- The non-singular open locus `{z ∈ Ω | 1 + ∑ i, normCoeff f i * f z i ≠ 0}` for
`normalizedMap f`. -/
lemma isOpen_normalizedMap_domain {n : ℕ} {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : DifferentiableOn ℂ f Ω) :
    IsOpen {z ∈ Ω | 1 + ∑ i : Fin n, normCoeff f i * f z i ≠ 0} := by
  have hdiff_den : DifferentiableOn ℂ (fun z ↦ 1 + ∑ i : Fin n, normCoeff f i * f z i) Ω :=
    (differentiableOn_const 1).add (DifferentiableOn.fun_sum fun i _ ↦
      (differentiableOn_const (normCoeff f i)).mul
        ((cProj i).differentiable.comp_differentiableOn hf))
  exact hdiff_den.continuousOn.isOpen_inter_preimage hΩ isClosed_singleton.isOpen_compl

/-- The normalized map `normalizedMap f` is locally biholomorphic on
`{z ∈ Ω | 1 + ∑ i, normCoeff f i * f z i ≠ 0}`. -/
theorem isLocallyBiholomorphicOn_normalizedMap {n : ℕ} {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : IsLocallyBiholomorphicOn f Ω) :
    IsLocallyBiholomorphicOn (normalizedMap f)
      {z ∈ Ω | 1 + ∑ i : Fin n, normCoeff f i * f z i ≠ 0} :=
  isLocallyBiholomorphicOn_comp (isOpen_normalizedMap_domain hΩ hf.1)
    (isOpen_moebiusNormMap_domain (normCoeff f))
    (isLocallyBiholomorphicOn_moebiusNormMap (normCoeff f))
    (isLocallyBiholomorphicOn_mono (fun _ hz ↦ hz.1) hf) (fun _ hz ↦ hz.2)

/-- `normalizedMap f` fixes `0` whenever `f 0 = 0`. -/
lemma normalizedMap_zero {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf0 : f 0 = 0) :
    normalizedMap f 0 = 0 := by
  simp [hf0]

/-- `jacMatrix (normalizedMap f) 0 = 1` whenever `f` is holomorphic near `0` with `f 0 = 0` and
`jacMatrix f 0 = 1`. -/
lemma jacMatrix_normalizedMap_zero {n : ℕ} {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω)
    (h0 : (0 : Fin n → ℂ) ∈ Ω) {f : (Fin n → ℂ) → (Fin n → ℂ)}
    (hf : DifferentiableOn ℂ f Ω) (hf0 : f 0 = 0) (hjac0 : jacMatrix f 0 = 1) :
    jacMatrix (normalizedMap f) 0 = 1 := by
  have hf_at0 : DifferentiableAt ℂ f 0 := hf.differentiableAt (hΩ.mem_nhds h0)
  have hT_at0 : DifferentiableAt ℂ (moebiusNormMap (normCoeff f)) (f 0) :=
    (isLocallyBiholomorphicOn_moebiusNormMap (normCoeff f)).1.differentiableAt
      ((isOpen_moebiusNormMap_domain (normCoeff f)).mem_nhds (by simp [hf0]))
  rw [normalizedMap_def, jacMatrix_comp hT_at0 hf_at0, hf0, jacMatrix_moebiusNormMap_zero,
    hjac0, mul_one]

/-- `fderiv ℂ (normalizedMap f) 0 = id` whenever `f` is holomorphic near `0` with `f 0 = 0` and
`jacMatrix f 0 = 1`. -/
lemma fderiv_normalizedMap_zero {n : ℕ} {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω)
    (h0 : (0 : Fin n → ℂ) ∈ Ω) {f : (Fin n → ℂ) → (Fin n → ℂ)}
    (hf : DifferentiableOn ℂ f Ω) (hf0 : f 0 = 0) (hjac0 : jacMatrix f 0 = 1) :
    fderiv ℂ (normalizedMap f) 0 = ContinuousLinearMap.id ℂ (Fin n → ℂ) := by
  have hf_at0 : DifferentiableAt ℂ f 0 := hf.differentiableAt (hΩ.mem_nhds h0)
  have hT_at0 : DifferentiableAt ℂ (moebiusNormMap (normCoeff f)) (f 0) :=
    (isLocallyBiholomorphicOn_moebiusNormMap (normCoeff f)).1.differentiableAt
      ((isOpen_moebiusNormMap_domain (normCoeff f)).mem_nhds (by simp [hf0]))
  exact (fderiv_eq_id_iff_jacMatrix_eq_one (hT_at0.comp 0 hf_at0)).mpr
    (jacMatrix_normalizedMap_zero hΩ h0 hf hf0 hjac0)

/-- Vanishing Jacobian gradient `∇J_g(0) = 0` for `g = normalizedMap f`. -/
theorem cGrad_complexJacobian_normalizedMap_zero {n : ℕ} {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω)
    (h0 : (0 : Fin n → ℂ) ∈ Ω) {f : (Fin n → ℂ) → (Fin n → ℂ)}
    (hf : DifferentiableOn ℂ f Ω) (hf0 : f 0 = 0) (hjac0 : jacMatrix f 0 = 1) :
    cGrad (complexJacobian (normalizedMap f)) 0 = 0 := by
  let a := normCoeff f
  let Ω₀ : Set (Fin n → ℂ) := {z ∈ Ω | 1 + ∑ i : Fin n, a i * f z i ≠ 0}
  let Ωa : Set (Fin n → ℂ) := {w : Fin n → ℂ | 1 + ∑ i : Fin n, a i * w i ≠ 0}
  have hΩ₀_open : IsOpen Ω₀ := isOpen_normalizedMap_domain hΩ hf
  have hΩa_open : IsOpen Ωa := isOpen_moebiusNormMap_domain a
  have h0_mem : (0 : Fin n → ℂ) ∈ Ω₀ := ⟨h0, by simp [hf0]⟩
  have hT_diff : DifferentiableOn ℂ (moebiusNormMap a) Ωa :=
    (isLocallyBiholomorphicOn_moebiusNormMap a).1
  have hf_at0 : DifferentiableAt ℂ f 0 := hf.differentiableAt (hΩ.mem_nhds h0)
  have hev : complexJacobian (normalizedMap f) =ᶠ[𝓝 (0 : Fin n → ℂ)]
      fun z ↦ complexJacobian (moebiusNormMap a) (f z) * complexJacobian f z := by
    filter_upwards [hΩ₀_open.mem_nhds h0_mem] with z hz
    exact complexJacobian_comp
      (hT_diff.differentiableAt (hΩa_open.mem_nhds hz.2))
      (hf.differentiableAt (hΩ.mem_nhds hz.1))
  have hJT_diff : DifferentiableAt ℂ (complexJacobian (moebiusNormMap a)) (f 0) :=
    (differentiableOn_complexJacobian hΩa_open hT_diff).differentiableAt
      (hΩa_open.mem_nhds (by simp [Ωa, hf0]))
  have hJf_diff : DifferentiableAt ℂ (complexJacobian f) 0 :=
    (differentiableOn_complexJacobian hΩ hf).differentiableAt (hΩ.mem_nhds h0)
  have hJf0 : complexJacobian f 0 = 1 := by rw [complexJacobian_def, hjac0, Matrix.det_one]
  have hJT0 : complexJacobian (moebiusNormMap a) (f 0) = 1 := by
    rw [hf0, complexJacobian_moebiusNormMap_zero]
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  ext m
  rw [cGrad_apply, cPartial_def, hev.fderiv_eq, ← cPartial_def,
    show (fun z ↦ complexJacobian (moebiusNormMap a) (f z) * complexJacobian f z) =
      fun w ↦ (complexJacobian (moebiusNormMap a) ∘ f) w * complexJacobian f w from rfl,
    cPartial_mul (hJT_diff.comp 0 hf_at0) hJf_diff m, hJf0, Function.comp_apply, hJT0,
    mul_one, one_mul]
  have hcomp_m : cPartial m (complexJacobian (moebiusNormMap a) ∘ f) 0 =
      ∑ l : Fin n, cPartial m (fun w ↦ f w l) 0 *
        cPartial l (complexJacobian (moebiusNormMap a)) (f 0) := by
    simpa only [smul_eq_mul] using cPartial_comp hJT_diff hf_at0 m
  have hcomp_val : cPartial m (complexJacobian (moebiusNormMap a) ∘ f) 0 =
      -((n : ℂ) + 1) * a m := by
    rw [hcomp_m, hf0]
    calc ∑ l : Fin n, cPartial m (fun w ↦ f w l) 0 *
            cPartial l (complexJacobian (moebiusNormMap a)) 0
        = ∑ l : Fin n, jacMatrix f 0 l m * (-((n : ℂ) + 1) * a l) := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [← jacMatrix_apply, ← cGrad_apply, cGrad_complexJacobian_moebiusNormMap_zero]
            simp
      _ = ∑ l : Fin n, (if l = m then (1 : ℂ) else 0) * (-((n : ℂ) + 1) * a l) := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [hjac0, Matrix.one_apply]
      _ = -((n : ℂ) + 1) * a m := by simp
  change cPartial m (complexJacobian (moebiusNormMap a) ∘ f) 0 +
      cPartial m (complexJacobian f) 0 = 0
  rw [hcomp_val]
  have ha_m : a m = ((n : ℂ) + 1)⁻¹ * cPartial m (complexJacobian f) 0 := normCoeff_apply f m
  rw [ha_m]
  field_simp [hn1]
  ring

/-- Invariance of Oda's Schwarzian coefficients under Möbius normalization on
`{z ∈ Ω | 1 + ∑ i, normCoeff f i * f z i ≠ 0}`. -/
theorem schwarzianCoeff_normalizedMap {n : ℕ} {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : IsLocallyBiholomorphicOn f Ω)
    {z : Fin n → ℂ} (hz : z ∈ Ω) (hden : 1 + ∑ i : Fin n, normCoeff f i * f z i ≠ 0)
    (k i j : Fin n) :
    schwarzianCoeff (normalizedMap f) k i j z = schwarzianCoeff f k i j z := by
  let a := normCoeff f
  rw [normalizedMap_def, schwarzianCoeff_comp (isOpen_normalizedMap_domain hΩ hf.1)
    (isOpen_moebiusNormMap_domain a) (isLocallyBiholomorphicOn_moebiusNormMap a)
    (isLocallyBiholomorphicOn_mono (fun _ hw ↦ hw.1) hf) (fun _ hw ↦ hw.2) ⟨hz, hden⟩ k i j]
  have hzero : ∀ r l m, schwarzianCoeff (moebiusNormMap a) r l m (f z) = 0 := fun r l m ↦
    schwarzianCoeff_moebiusNormMap_eq_zero a (f z) hden r l m
  simp [hzero]

/-- Membership of `normalizedMap f` in `normalizedPolydiskFamily n α` when
`f ∈ polydiskFamily n α`. -/
lemma normalizedMap_mem_normalizedPolydiskFamily {n : ℕ} {α : ℝ}
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : f ∈ polydiskFamily n α) :
    normalizedMap f ∈ normalizedPolydiskFamily n α := ⟨f, hf, rfl⟩

/-- Möbius normalization on `polydisk n`: for any locally biholomorphic map
`f : polydisk n → ℂ^n` with `f(0) = 0` and `Df(0) = I`, the normalized map
`g = normalizedMap f = moebiusNormMap (normCoeff f) ∘ f` is locally biholomorphic on the open
neighborhood `Ω₀ = {z ∈ polydisk n | 1 + ∑ a_i f_i(z) ≠ 0}` of `0`, satisfies `g(0) = 0`,
`Dg(0) = I`, `∇J_g(0) = 0`, and preserves `S^k_{ij} g = S^k_{ij} f` on `Ω₀`. -/
theorem lemma_moebius_normalization {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    (hf : IsLocallyBiholomorphicOn f (polydisk n)) (hf0 : f 0 = 0) (hjac0 : jacMatrix f 0 = 1) :
    let a := normCoeff f
    let g := normalizedMap f
    let Ω₀ : Set (Fin n → ℂ) := {z ∈ polydisk n | 1 + ∑ i, a i * f z i ≠ 0}
    (0 : Fin n → ℂ) ∈ Ω₀ ∧
      IsOpen Ω₀ ∧
      IsLocallyBiholomorphicOn g Ω₀ ∧
      g 0 = 0 ∧
      jacMatrix g 0 = 1 ∧
      fderiv ℂ g 0 = ContinuousLinearMap.id ℂ (Fin n → ℂ) ∧
      cGrad (complexJacobian g) 0 = 0 ∧
      ∀ z ∈ Ω₀, ∀ k i j, schwarzianCoeff g k i j z = schwarzianCoeff f k i j z :=
  ⟨⟨zero_mem_polydisk n, by simp [hf0]⟩,
    isOpen_normalizedMap_domain (isOpen_polydisk n) hf.1,
    isLocallyBiholomorphicOn_normalizedMap (isOpen_polydisk n) hf,
    normalizedMap_zero hf0,
    jacMatrix_normalizedMap_zero (isOpen_polydisk n) (zero_mem_polydisk n) hf.1 hf0 hjac0,
    fderiv_normalizedMap_zero (isOpen_polydisk n) (zero_mem_polydisk n) hf.1 hf0 hjac0,
    cGrad_complexJacobian_normalizedMap_zero (isOpen_polydisk n) (zero_mem_polydisk n)
      hf.1 hf0 hjac0,
    fun _ hz k i j ↦ schwarzianCoeff_normalizedMap (isOpen_polydisk n) hf hz.1 hz.2 k i j⟩

/-- Existential projective Möbius-transformation normalization: there exists an invertible
projective matrix `A` such that `g = moebiusTransform A ∘ f` is locally biholomorphic on the open
neighborhood `Ω₀ = {z ∈ polydisk n | moebiusLinearForm A 0 (f z) ≠ 0}` of `0` and satisfies
`g(0) = 0`, `Dg(0) = I`, `∇J_g(0) = 0`, and `S^k_{ij} g = S^k_{ij} f` on `Ω₀`. -/
theorem exists_moebiusTransform_normalization {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    (hf : IsLocallyBiholomorphicOn f (polydisk n)) (hf0 : f 0 = 0) (hjac0 : jacMatrix f 0 = 1) :
    ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, IsUnit A.det ∧
      let g := moebiusTransform A ∘ f
      let Ω₀ : Set (Fin n → ℂ) := {z ∈ polydisk n | moebiusLinearForm A 0 (f z) ≠ 0}
      (0 : Fin n → ℂ) ∈ Ω₀ ∧
        IsOpen Ω₀ ∧
        IsLocallyBiholomorphicOn g Ω₀ ∧
        g 0 = 0 ∧
        jacMatrix g 0 = 1 ∧
        fderiv ℂ g 0 = ContinuousLinearMap.id ℂ (Fin n → ℂ) ∧
        cGrad (complexJacobian g) 0 = 0 ∧
        ∀ z ∈ Ω₀, ∀ k i j, schwarzianCoeff g k i j z = schwarzianCoeff f k i j z := by
  refine ⟨moebiusNormMatrix (normCoeff f), isUnit_det_moebiusNormMatrix _, ?_⟩
  simpa only [moebiusTransform_moebiusNormMatrix, moebiusLinearForm_moebiusNormMatrix_zero,
    normalizedMap_def] using lemma_moebius_normalization hf hf0 hjac0

/-! ### Normalized PDE Solution `u` and Uniqueness -/

/-- Uniqueness of normalized solutions of any holomorphic `SchwarzianPDE` system on an open
preconnected set containing `0`: two solutions agreeing in value and gradient at `0` agree on
the entire domain. -/
theorem eq_of_isSolution_eq_zero_cGrad_eq_zero {n : ℕ} {S : SchwarzianPDE n}
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hS : S.HolomorphicOn Ω) (h0 : (0 : Fin n → ℂ) ∈ Ω)
    {u₁ u₂ : (Fin n → ℂ) → ℂ} (hu₁ : S.IsSolution Ω u₁) (hu₂ : S.IsSolution Ω u₂)
    (hval : u₁ 0 = u₂ 0) (hgrad : cGrad u₁ 0 = cGrad u₂ 0) :
    EqOn u₁ u₂ Ω := by
  let w : (Fin n → ℂ) → ℂ := fun z ↦ u₁ z + (-1 : ℂ) * u₂ z
  have hw_sol : S.IsSolution Ω w :=
    SchwarzianPDE.isSolution_add hΩ hu₁ (SchwarzianPDE.isSolution_smul hΩ (-1) hu₂)
  have hw_val : w 0 = 0 := by simp [w, hval]
  have hw_grad : cGrad w 0 = 0 := by
    ext i
    have h1 := hu₁.1.differentiableAt (hΩ.mem_nhds h0)
    have h2 := (hu₂.1.differentiableAt (hΩ.mem_nhds h0)).const_mul (-1 : ℂ)
    rw [cGrad_apply]
    change cPartial i (fun z ↦ u₁ z + (-1 : ℂ) * u₂ z) 0 = 0
    rw [cPartial_add h1 h2 i, cPartial_const_mul]
    have hgi := congrFun hgrad i
    simp only [cGrad_apply] at hgi
    rw [hgi]; ring
  have hw_zero := SchwarzianPDE.eq_zero_of_eq_zero_of_cGrad_eq_zero hΩ hconn hw_sol h0 hw_val
    hw_grad hS
  intro z hz
  have := hw_zero z hz
  dsimp only [w] at this
  linear_combination this

/-- The normalized PDE solution `u(z) = (1 + ∑ i, normCoeff f i * f z i) * u₀ z` associated to
`f` and a global `(n + 1)`-st root `u₀` of `J_f⁻¹`. -/
@[nolint defsWithUnderscore]
def normalizedPDESol {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) (u₀ : (Fin n → ℂ) → ℂ)
    (z : Fin n → ℂ) : ℂ :=
  (1 + ∑ i : Fin n, normCoeff f i * f z i) * u₀ z

/-- Definitional unfolding of `normalizedPDESol`. -/
lemma normalizedPDESol_def {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) (u₀ : (Fin n → ℂ) → ℂ)
    (z : Fin n → ℂ) :
    normalizedPDESol f u₀ z = (1 + ∑ i : Fin n, normCoeff f i * f z i) * u₀ z := by rfl

/-- Pointwise evaluation of `normalizedPDESol`. -/
@[simp, grind =] lemma normalizedPDESol_apply {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (u₀ : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    normalizedPDESol f u₀ z = (1 + ∑ i : Fin n, normCoeff f i * f z i) * u₀ z := by rfl

/-- `normalizedPDESol f u₀` solves `(schwarzianSystem f)` on `polydisk n`. -/
theorem isSolution_normalizedPDESol {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {u₀ : (Fin n → ℂ) → ℂ} (hf : IsLocallyBiholomorphicOn f (polydisk n))
    (hu₀ : DifferentiableOn ℂ u₀ (polydisk n))
    (hpow : ∀ z ∈ polydisk n, u₀ z ^ (n + 1) * complexJacobian f z = 1) :
    (schwarzianSystem f).IsSolution (polydisk n) (normalizedPDESol f u₀) := by
  have h0_sol := isSolution_schwarzianSystem_of_pow_mul (isOpen_polydisk n) hf.1 hu₀
    one_ne_zero hpow
  have hm_sol : ∀ i : Fin n,
      (schwarzianSystem f).IsSolution (polydisk n) (fun z ↦ f z i * u₀ z) := fun i ↦
    isSolution_mul_schwarzianSystem (isOpen_polydisk n) hf hu₀ one_ne_zero hpow i
  have hsum_sol := SchwarzianPDE.isSolution_sum (isOpen_polydisk n) (normCoeff f) hm_sol
  have hadd_sol := SchwarzianPDE.isSolution_add (isOpen_polydisk n) h0_sol hsum_sol
  have heq : (fun z ↦ u₀ z + ∑ i : Fin n, normCoeff f i * (f z i * u₀ z)) =
      normalizedPDESol f u₀ := by
    ext z
    rw [normalizedPDESol_apply, add_mul, one_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rwa [← heq]

/-- `normalizedPDESol f u₀` satisfies the normalization `u(0) = 1`. -/
lemma normalizedPDESol_zero {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {u₀ : (Fin n → ℂ) → ℂ} (hf0 : f 0 = 0) (hu₀0 : u₀ 0 = 1) :
    normalizedPDESol f u₀ 0 = 1 := by
  simp [normalizedPDESol_apply, hf0, hu₀0]

/-- `normalizedPDESol f u₀` satisfies the gradient normalization `∇u(0) = 0`. -/
lemma cGrad_normalizedPDESol_zero {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {u₀ : (Fin n → ℂ) → ℂ} (hf : IsLocallyBiholomorphicOn f (polydisk n))
    (hf0 : f 0 = 0) (hjac0 : jacMatrix f 0 = 1) (hu₀ : DifferentiableOn ℂ u₀ (polydisk n))
    (hu₀0 : u₀ 0 = 1) (hpow : ∀ z ∈ polydisk n, u₀ z ^ (n + 1) * complexJacobian f z = 1) :
    cGrad (normalizedPDESol f u₀) 0 = 0 := by
  have hΩ := isOpen_polydisk n
  have h0 := zero_mem_polydisk n
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hJdiff := differentiableOn_complexJacobian hΩ hf.1
  have hJ0 : complexJacobian f 0 = 1 := by rw [complexJacobian_def, hjac0, Matrix.det_one]
  have hdu0 : ∀ k : Fin n, cPartial k u₀ 0 = -normCoeff f k := fun k ↦ by
    have heq : (fun x ↦ u₀ x ^ (n + 1) * complexJacobian f x) =ᶠ[𝓝 (0 : Fin n → ℂ)]
        fun _ ↦ (1 : ℂ) := by
      filter_upwards [hΩ.mem_nhds h0] with z hz
      exact hpow z hz
    have hup : HasFDerivAt (fun x ↦ u₀ x ^ (n + 1))
        ((((n + 1 : ℕ) : ℂ) * u₀ 0 ^ n) • fderiv ℂ u₀ 0) 0 := by
      simpa [nsmul_eq_mul] using (hu₀.differentiableAt (hΩ.mem_nhds h0)).hasFDerivAt.pow (n + 1)
    have hJp := (hJdiff.differentiableAt (hΩ.mem_nhds h0)).hasFDerivAt
    have hzero : fderiv ℂ (fun x ↦ u₀ x ^ (n + 1) * complexJacobian f x) 0 = 0 := by
      rw [heq.fderiv_eq, fderiv_const_apply]
    have hlin := congrArg (fun L : (Fin n → ℂ) →L[ℂ] ℂ ↦ L (Pi.single k 1))
      (hzero.symm.trans (hup.mul hJp).fderiv)
    simp only [zero_apply, add_apply, smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one, hu₀0,
      one_pow, mul_one, hJ0] at hlin
    rw [← cPartial_def k u₀ 0, ← cPartial_def k (complexJacobian f) 0] at hlin
    rw [normCoeff_apply]
    field_simp [hn1]
    linear_combination -hlin
  have hf_at : DifferentiableAt ℂ f 0 := hf.1.differentiableAt (hΩ.mem_nhds h0)
  have hL_at : DifferentiableAt ℂ (fun z ↦ 1 + ∑ i : Fin n, normCoeff f i * f z i) 0 := by
    refine (differentiableAt_const 1).add (DifferentiableAt.fun_sum fun i _ ↦ ?_)
    exact (differentiableAt_const _).mul ((cProj i).differentiableAt.comp 0 hf_at)
  have hu_at : DifferentiableAt ℂ u₀ 0 := hu₀.differentiableAt (hΩ.mem_nhds h0)
  ext k
  rw [cGrad_apply]
  change cPartial k (fun z ↦ (1 + ∑ i : Fin n, normCoeff f i * f z i) * u₀ z) 0 = 0
  rw [cPartial_mul hL_at hu_at k, hu₀0, mul_one]
  have hf0_sum : (1 + ∑ i : Fin n, normCoeff f i * f 0 i) = 1 := by simp [hf0]
  have hL_part : cPartial k (fun z ↦ 1 + ∑ i : Fin n, normCoeff f i * f z i) 0 =
      normCoeff f k := by
    have hs : HasFDerivAt (fun z ↦ 1 + ∑ i : Fin n, normCoeff f i * f z i)
        (∑ i : Fin n, normCoeff f i • ((cProj i).comp (fderiv ℂ f 0))) 0 := by
      have hsum : HasFDerivAt (fun z ↦ ∑ i : Fin n, normCoeff f i * f z i)
          (∑ i : Fin n, normCoeff f i • ((cProj i).comp (fderiv ℂ f 0))) 0 :=
        HasFDerivAt.fun_sum fun i _ ↦
          ((cProj i).hasFDerivAt.comp 0 hf_at.hasFDerivAt).const_mul (normCoeff f i)
      exact hsum.const_add 1
    rw [cPartial_def, hs.fderiv, sum_apply]
    calc ∑ i : Fin n, (normCoeff f i • (cProj i).comp (fderiv ℂ f 0)) (Pi.single k 1)
        = ∑ i : Fin n, normCoeff f i * jacMatrix f 0 i k := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
              jacMatrix_apply, cPartial_apply_coord hf_at i k]; rfl
      _ = ∑ i : Fin n, normCoeff f i * (if i = k then (1 : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hjac0, Matrix.one_apply]
      _ = normCoeff f k := by simp
  rw [hf0_sum, hL_part, hdu0 k]
  ring

/-- Vanishing equivalence for `normalizedPDESol`: `u(z) = 0 ↔ 1 + ∑ a_i f_i(z) = 0`. -/
lemma normalizedPDESol_eq_zero_iff {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {u₀ : (Fin n → ℂ) → ℂ} (hpow : ∀ z ∈ polydisk n, u₀ z ^ (n + 1) * complexJacobian f z = 1)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) :
    normalizedPDESol f u₀ z = 0 ↔ 1 + ∑ i : Fin n, normCoeff f i * f z i = 0 := by
  have hu₀_ne : u₀ z ≠ 0 := by
    intro h0; have := hpow z hz; simp [h0] at this
  rw [normalizedPDESol_apply, mul_eq_zero, or_iff_left hu₀_ne]

/-- Jacobian identity `u(z)^(n + 1) * J_g(z) = 1` away from the zero locus of `u`. -/
theorem pow_mul_complexJacobian_normalizedMap {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {u₀ : (Fin n → ℂ) → ℂ} (hf : IsLocallyBiholomorphicOn f (polydisk n))
    (hpow : ∀ z ∈ polydisk n, u₀ z ^ (n + 1) * complexJacobian f z = 1)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) (huz : normalizedPDESol f u₀ z ≠ 0) :
    normalizedPDESol f u₀ z ^ (n + 1) * complexJacobian (normalizedMap f) z = 1 := by
  have hden : 1 + ∑ i : Fin n, normCoeff f i * f z i ≠ 0 :=
    (normalizedPDESol_eq_zero_iff hpow hz).not.mp huz
  have hf_at : DifferentiableAt ℂ f z := hf.1.differentiableAt ((isOpen_polydisk n).mem_nhds hz)
  have hT_at : DifferentiableAt ℂ (moebiusNormMap (normCoeff f)) (f z) :=
    (isLocallyBiholomorphicOn_moebiusNormMap (normCoeff f)).1.differentiableAt
      ((isOpen_moebiusNormMap_domain (normCoeff f)).mem_nhds hden)
  have hJ_comp : complexJacobian (normalizedMap f) z =
      complexJacobian (moebiusNormMap (normCoeff f)) (f z) * complexJacobian f z := by
    rw [normalizedMap_def, complexJacobian_comp hT_at hf_at]
  rw [normalizedPDESol_apply, mul_pow, hJ_comp]
  calc ((1 + ∑ i : Fin n, normCoeff f i * f z i) ^ (n + 1) * u₀ z ^ (n + 1)) *
          (complexJacobian (moebiusNormMap (normCoeff f)) (f z) * complexJacobian f z)
      = ((1 + ∑ i : Fin n, normCoeff f i * f z i) ^ (n + 1) *
            complexJacobian (moebiusNormMap (normCoeff f)) (f z)) *
          (u₀ z ^ (n + 1) * complexJacobian f z) := by ring
    _ = 1 * 1 := by
        rw [pow_mul_complexJacobian_moebiusNormMap (normCoeff f) hden, hpow z hz]
    _ = 1 := one_mul 1

/-- Inversion formula `f(z) = T_{-a}(g(z))` away from the zero locus of `u`. -/
lemma eq_moebiusNormMap_neg_normalizedMap {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {u₀ : (Fin n → ℂ) → ℂ} (hpow : ∀ z ∈ polydisk n, u₀ z ^ (n + 1) * complexJacobian f z = 1)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) (huz : normalizedPDESol f u₀ z ≠ 0) :
    f z = moebiusNormMap (-normCoeff f) (normalizedMap f z) := by
  have hden : 1 + ∑ i : Fin n, normCoeff f i * f z i ≠ 0 :=
    (normalizedPDESol_eq_zero_iff hpow hz).not.mp huz
  rw [normalizedMap_apply, moebiusNormMap_neg_comp hden]

/-- Explicit reciprocal identity `(1 - ∑ a_i g_i(z)) * (1 + ∑ a_i f_i(z)) = 1` when `u(z) ≠ 0`. -/
lemma one_sub_sum_mul_normalizedMap_mul {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {u₀ : (Fin n → ℂ) → ℂ} (hpow : ∀ z ∈ polydisk n, u₀ z ^ (n + 1) * complexJacobian f z = 1)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) (huz : normalizedPDESol f u₀ z ≠ 0) :
    (1 - ∑ i : Fin n, normCoeff f i * normalizedMap f z i) *
      (1 + ∑ i : Fin n, normCoeff f i * f z i) = 1 :=
  one_sub_sum_mul_moebiusNormMap_mul ((normalizedPDESol_eq_zero_iff hpow hz).not.mp huz)

/-- Exact quotient identity `1 - ∑ a_i g_i(z) = u₀(z) / u(z)` when `u(z) ≠ 0`. -/
lemma one_sub_sum_mul_normalizedMap_eq_div {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {u₀ : (Fin n → ℂ) → ℂ} (hpow : ∀ z ∈ polydisk n, u₀ z ^ (n + 1) * complexJacobian f z = 1)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) (huz : normalizedPDESol f u₀ z ≠ 0) :
    1 - ∑ i : Fin n, normCoeff f i * normalizedMap f z i = u₀ z / normalizedPDESol f u₀ z := by
  have hden : 1 + ∑ i : Fin n, normCoeff f i * f z i ≠ 0 :=
    (normalizedPDESol_eq_zero_iff hpow hz).not.mp huz
  have hu₀_ne : u₀ z ≠ 0 := by
    intro h0; have := hpow z hz; simp [h0] at this
  rw [normalizedMap_apply, one_sub_sum_mul_moebiusNormMap_eq_inv hden, normalizedPDESol_apply]
  field_simp [hden, hu₀_ne]

/-- Norm identity `‖1 - ∑ a_i g_i(z)‖ = ‖u₀(z) / u(z)‖` when `u(z) ≠ 0`. -/
lemma norm_one_sub_sum_mul_normalizedMap {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {u₀ : (Fin n → ℂ) → ℂ} (hpow : ∀ z ∈ polydisk n, u₀ z ^ (n + 1) * complexJacobian f z = 1)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) (huz : normalizedPDESol f u₀ z ≠ 0) :
    ‖1 - ∑ i : Fin n, normCoeff f i * normalizedMap f z i‖ =
      ‖u₀ z / normalizedPDESol f u₀ z‖ := by
  rw [one_sub_sum_mul_normalizedMap_eq_div hpow hz huz]

/-- Invariance of `S^0_{ij}` under Möbius normalization away from the zero locus of `u`. -/
theorem schwarzianZeroCoeff_normalizedMap {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {u₀ : (Fin n → ℂ) → ℂ} (hf : IsLocallyBiholomorphicOn f (polydisk n))
    (hu₀ : DifferentiableOn ℂ u₀ (polydisk n))
    (hpow : ∀ z ∈ polydisk n, u₀ z ^ (n + 1) * complexJacobian f z = 1)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) (huz : normalizedPDESol f u₀ z ≠ 0) (i j : Fin n) :
    schwarzianZeroCoeff (normalizedMap f) i j z = schwarzianZeroCoeff f i j z := by
  let Ω₀ : Set (Fin n → ℂ) := {w ∈ polydisk n | 1 + ∑ l : Fin n, normCoeff f l * f w l ≠ 0}
  have hΩ₀_open : IsOpen Ω₀ := isOpen_normalizedMap_domain (isOpen_polydisk n) hf.1
  have hg_bih := isLocallyBiholomorphicOn_normalizedMap (isOpen_polydisk n) hf
  have hsol := isSolution_normalizedPDESol hf hu₀ hpow
  have hden : 1 + ∑ l : Fin n, normCoeff f l * f z l ≠ 0 :=
    (normalizedPDESol_eq_zero_iff hpow hz).not.mp huz
  have hpow_g : ∀ w ∈ Ω₀,
      normalizedPDESol f u₀ w ^ (n + 1) * complexJacobian (normalizedMap f) w = 1 :=
    fun w hw ↦ pow_mul_complexJacobian_normalizedMap hf hpow hw.1
      ((normalizedPDESol_eq_zero_iff hpow hw.1).not.mpr hw.2)
  rw [schwarzianZeroCoeff_eq_of_pow_mul hΩ₀_open hg_bih.1
    (hsol.1.mono fun _ hw ↦ hw.1) one_ne_zero hpow_g ⟨hz, hden⟩ i j]
  have hS : ∀ k, schwarzianCoeff (normalizedMap f) k i j z = schwarzianCoeff f k i j z :=
    fun k ↦ schwarzianCoeff_normalizedMap (isOpen_polydisk n) hf hz hden k i j
  simp_rw [hS]
  have hpde := hsol.2 z hz i j
  simp only [schwarzianSystem_P, schwarzianSystem_P0] at hpde
  have hsum_comm : ∑ k, cPartial k (normalizedPDESol f u₀) z * schwarzianCoeff f k i j z =
      ∑ k, schwarzianCoeff f k i j z * cPartial k (normalizedPDESol f u₀) z :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hsum_comm, hpde]
  field_simp [huz]
  ring

/-- Full specification of the associated normalized PDE solution `u = normalizedPDESol f u₀`
solving `(schwarzianSystem f)` with `u(0) = 1` and `∇u(0) = 0`. -/
theorem normalizedPDESol_spec {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {u₀ : (Fin n → ℂ) → ℂ} (hf : IsLocallyBiholomorphicOn f (polydisk n))
    (hf0 : f 0 = 0) (hjac0 : jacMatrix f 0 = 1) (hu₀ : DifferentiableOn ℂ u₀ (polydisk n))
    (hu₀0 : u₀ 0 = 1) (hpow : ∀ z ∈ polydisk n, u₀ z ^ (n + 1) * complexJacobian f z = 1) :
    let u := normalizedPDESol f u₀
    (schwarzianSystem f).IsSolution (polydisk n) u ∧
      u 0 = 1 ∧
      cGrad u 0 = 0 ∧
      (∀ z ∈ polydisk n, (u z = 0 ↔ 1 + ∑ i, normCoeff f i * f z i = 0)) ∧
      (∀ z ∈ polydisk n, u z ≠ 0 → u z ^ (n + 1) * complexJacobian (normalizedMap f) z = 1) ∧
      (∀ z ∈ polydisk n, u z ≠ 0 → f z = moebiusNormMap (-normCoeff f) (normalizedMap f z)) ∧
      (∀ z ∈ polydisk n, u z ≠ 0 →
        (1 - ∑ i, normCoeff f i * normalizedMap f z i) *
          (1 + ∑ i, normCoeff f i * f z i) = 1) ∧
      (∀ z ∈ polydisk n, u z ≠ 0 →
        ‖1 - ∑ i, normCoeff f i * normalizedMap f z i‖ = ‖u₀ z / u z‖) :=
  ⟨isSolution_normalizedPDESol hf hu₀ hpow,
    normalizedPDESol_zero hf0 hu₀0,
    cGrad_normalizedPDESol_zero hf hf0 hjac0 hu₀ hu₀0 hpow,
    fun _ hz ↦ normalizedPDESol_eq_zero_iff hpow hz,
    fun _ hz huz ↦ pow_mul_complexJacobian_normalizedMap hf hpow hz huz,
    fun _ hz huz ↦ eq_moebiusNormMap_neg_normalizedMap hpow hz huz,
    fun _ hz huz ↦ one_sub_sum_mul_normalizedMap_mul hpow hz huz,
    fun _ hz huz ↦ norm_one_sub_sum_mul_normalizedMap hpow hz huz⟩

/-- Unconditional existence (and uniqueness) of the `(n + 1)`-st root `u₀` and associated
normalized PDE solution `u = normalizedPDESol f u₀` on `polydisk n` for any locally biholomorphic
map `f` with `f(0) = 0` and `Df(0) = I`. -/
theorem exists_normalizedPDESol {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    (hf : IsLocallyBiholomorphicOn f (polydisk n)) (hf0 : f 0 = 0) (hjac0 : jacMatrix f 0 = 1) :
    ∃ u₀ u : (Fin n → ℂ) → ℂ,
      DifferentiableOn ℂ u₀ (polydisk n) ∧
      u₀ 0 = 1 ∧
      (∀ z ∈ polydisk n, u₀ z ^ (n + 1) * complexJacobian f z = 1) ∧
      u = normalizedPDESol f u₀ ∧
      (schwarzianSystem f).IsSolution (polydisk n) u ∧
      u 0 = 1 ∧
      cGrad u 0 = 0 ∧
      (∀ z ∈ polydisk n, (u z = 0 ↔ 1 + ∑ i, normCoeff f i * f z i = 0)) ∧
      (∀ z ∈ polydisk n, u z ≠ 0 → u z ^ (n + 1) * complexJacobian (normalizedMap f) z = 1) ∧
      (∀ z ∈ polydisk n, u z ≠ 0 → f z = moebiusNormMap (-normCoeff f) (normalizedMap f z)) ∧
      (∀ z ∈ polydisk n, u z ≠ 0 →
        ‖1 - ∑ i, normCoeff f i * normalizedMap f z i‖ = ‖u₀ z / u z‖) ∧
      (∀ v : (Fin n → ℂ) → ℂ,
        (schwarzianSystem f).IsSolution (polydisk n) v → v 0 = 1 → cGrad v 0 = 0 →
          EqOn v u (polydisk n)) := by
  obtain ⟨u₀, hu₀_diff, hu₀_0, hpow_J0, _⟩ :=
    exists_differentiableOn_pow_mul_eq_jacobian_zero
      (isOpen_polydisk n) (convex_polydisk n) (zero_mem_polydisk n) hf
  have hJ0 : complexJacobian f 0 = 1 := by rw [complexJacobian_def, hjac0, Matrix.det_one]
  have hpow : ∀ z ∈ polydisk n, u₀ z ^ (n + 1) * complexJacobian f z = 1 := fun z hz ↦ by
    simpa [hJ0] using hpow_J0 z hz
  have hspec := normalizedPDESol_spec hf hf0 hjac0 hu₀_diff hu₀_0 hpow
  refine ⟨u₀, normalizedPDESol f u₀, hu₀_diff, hu₀_0, hpow, rfl,
    hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
    hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2, fun v hv hv0 hvgrad ↦ ?_⟩
  exact eq_of_isSolution_eq_zero_cGrad_eq_zero (isOpen_polydisk n)
    (convex_polydisk n).isPreconnected (holomorphicOn_schwarzianSystem (isOpen_polydisk n) hf)
    (zero_mem_polydisk n) hv hspec.1 (by rw [hv0, hspec.2.1]) (by rw [hvgrad, hspec.2.2.1])

end Papers.arxiv_2208_06934
