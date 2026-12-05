module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Huhtanen, Olavi Nevanlinna,
   "Gradients of Quotients and Eigenvalue Problems", arXiv:2211.06051,
   https://arxiv.org/abs/2211.06051, DOI: https://doi.org/10.1007/s10543-025-01064-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Shared Definitions for `arXiv:2211.06051`

Core definitions and API for Marko Huhtanen and Olavi Nevanlinna,
*"Gradients of Quotients and Eigenvalue Problems"* (`arXiv:2211.06051`,
BIT Numerical Mathematics, 2025):

* The complex inner product `cInner u v = inner ℂ v u` (linear in the first argument,
  conjugate-linear in the second) on `EuclideanSpace ℂ (Fin n)`.
* The conjugate co-gradient `conjCoGrad f z` of a real-valued function on
  `EuclideanSpace ℂ (Fin n)`, built directly from `TauCeti.conjWirtingerDeriv`.
* Nonsingular and Hermitian linear matrix pencils, Rayleigh quotients, and optimal quotients.
* Homogeneous nonlinear eigenvalue problems, gradient eigenvalue problems, $p$-Laplacian
  operators, Cauchy–Schwarz quotients, and nonlinear optimal quotients.
-/

namespace Papers.arxiv_2211_06051

open Complex Matrix
open scoped ComplexConjugate InnerProductSpace Topology

public section

variable {n : ℕ}

/-! ### Complex inner product and matrix action on `EuclideanSpace ℂ (Fin n)` -/

/-- Apply an `n × n` complex matrix to a vector in `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def matMul (M : Matrix (Fin n) (Fin n) ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) :=
  Matrix.toEuclideanLin M z

lemma matMul_def (M : Matrix (Fin n) (Fin n) ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    matMul M z = Matrix.toEuclideanLin M z := by
  rfl

@[simp]
lemma matMul_apply (M : Matrix (Fin n) (Fin n) ℂ) (z : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    matMul M z i = (M *ᵥ WithLp.ofLp z) i := by
  rfl

@[simp]
lemma ofLp_matMul (M : Matrix (Fin n) (Fin n) ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    WithLp.ofLp (matMul M z) = M *ᵥ WithLp.ofLp z := by
  rfl

@[simp]
lemma matMul_zero (M : Matrix (Fin n) (Fin n) ℂ) : matMul M 0 = 0 := by
  simp [matMul_def]

@[simp]
lemma zero_matMul (z : EuclideanSpace ℂ (Fin n)) :
    matMul (0 : Matrix (Fin n) (Fin n) ℂ) z = 0 := by
  ext i
  simp

@[simp]
lemma one_matMul (z : EuclideanSpace ℂ (Fin n)) :
    matMul (1 : Matrix (Fin n) (Fin n) ℂ) z = z := by
  ext i
  simp

@[simp]
lemma matMul_add (M : Matrix (Fin n) (Fin n) ℂ) (x y : EuclideanSpace ℂ (Fin n)) :
    matMul M (x + y) = matMul M x + matMul M y := by
  simp [matMul_def]

@[simp]
lemma add_matMul (M N : Matrix (Fin n) (Fin n) ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    matMul (M + N) z = matMul M z + matMul N z := by
  ext i
  simp [Matrix.add_mulVec]

@[simp]
lemma sub_matMul (M N : Matrix (Fin n) (Fin n) ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    matMul (M - N) z = matMul M z - matMul N z := by
  ext i
  simp [Matrix.sub_mulVec]

@[simp]
lemma matMul_smul (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    matMul M (c • z) = c • matMul M z := by
  simp [matMul_def]

@[simp]
lemma smul_matMul (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    matMul (c • M) z = c • matMul M z := by
  ext i
  simp [Matrix.smul_mulVec]

@[simp]
lemma matMul_mul (M N : Matrix (Fin n) (Fin n) ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    matMul (M * N) z = matMul M (matMul N z) := by
  ext i
  simp [Matrix.mulVec_mulVec]

/-- Entrywise complex conjugation `z ↦ z̄` on `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def starVec (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i ↦ conj (z i)

@[simp]
lemma starVec_apply (z : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    starVec z i = conj (z i) := by
  rfl

@[simp]
lemma norm_starVec (z : EuclideanSpace ℂ (Fin n)) : ‖starVec z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [starVec_apply]

/-- Complex inner product `(u, v) = vᴴ u` on `EuclideanSpace ℂ (Fin n)` (linear in the first
argument, conjugate-linear in the second), matching the paper's convention. -/
noncomputable def cInner (u v : EuclideanSpace ℂ (Fin n)) : ℂ :=
  inner ℂ v u

lemma cInner_def (u v : EuclideanSpace ℂ (Fin n)) :
    cInner u v = inner ℂ v u := by
  rfl

lemma cInner_eq_sum (u v : EuclideanSpace ℂ (Fin n)) :
    cInner u v = ∑ i : Fin n, u i * conj (v i) := by
  rw [cInner_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

lemma cInner_eq_star_dotProduct (u v : EuclideanSpace ℂ (Fin n)) :
    cInner u v = star (WithLp.ofLp v) ⬝ᵥ WithLp.ofLp u := by
  rw [cInner_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

@[simp]
lemma cInner_self (u : EuclideanSpace ℂ (Fin n)) :
    cInner u u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  rw [cInner_def, inner_self_eq_norm_sq_to_K]
  simp

@[simp]
lemma cInner_conj (u v : EuclideanSpace ℂ (Fin n)) :
    conj (cInner u v) = cInner v u := by
  rw [cInner_def, cInner_def, inner_conj_symm]

@[simp]
lemma cInner_add_left (u₁ u₂ v : EuclideanSpace ℂ (Fin n)) :
    cInner (u₁ + u₂) v = cInner u₁ v + cInner u₂ v := by
  simp [cInner_def, inner_add_right]

@[simp]
lemma cInner_add_right (u v₁ v₂ : EuclideanSpace ℂ (Fin n)) :
    cInner u (v₁ + v₂) = cInner u v₁ + cInner u v₂ := by
  simp [cInner_def, inner_add_left]

@[simp]
lemma cInner_sub_left (u₁ u₂ v : EuclideanSpace ℂ (Fin n)) :
    cInner (u₁ - u₂) v = cInner u₁ v - cInner u₂ v := by
  simp [cInner_def, inner_sub_right]

@[simp]
lemma cInner_sub_right (u v₁ v₂ : EuclideanSpace ℂ (Fin n)) :
    cInner u (v₁ - v₂) = cInner u v₁ - cInner u v₂ := by
  simp [cInner_def, inner_sub_left]

@[simp]
lemma cInner_smul_left (c : ℂ) (u v : EuclideanSpace ℂ (Fin n)) :
    cInner (c • u) v = c * cInner u v := by
  simp [cInner_def, inner_smul_right]

@[simp]
lemma cInner_smul_right (c : ℂ) (u v : EuclideanSpace ℂ (Fin n)) :
    cInner u (c • v) = conj c * cInner u v := by
  simp [cInner_def, inner_smul_left]

@[simp]
lemma cInner_zero_left (v : EuclideanSpace ℂ (Fin n)) :
    cInner (0 : EuclideanSpace ℂ (Fin n)) v = 0 := by
  simp [cInner_def]

@[simp]
lemma cInner_zero_right (u : EuclideanSpace ℂ (Fin n)) :
    cInner u (0 : EuclideanSpace ℂ (Fin n)) = 0 := by
  simp [cInner_def]

@[simp]
lemma cInner_single_right (u : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    cInner u (EuclideanSpace.single j (1 : ℂ)) = u j := by
  simp [cInner_def, EuclideanSpace.inner_single_left]

@[simp]
lemma cInner_single_left (v : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    cInner (EuclideanSpace.single j (1 : ℂ)) v = conj (v j) := by
  simp [cInner_def, EuclideanSpace.inner_single_right]

lemma cInner_matMul_left (M : Matrix (Fin n) (Fin n) ℂ) (u v : EuclideanSpace ℂ (Fin n)) :
    cInner (matMul M u) v = cInner u (matMul Mᴴ v) := by
  rw [cInner_eq_star_dotProduct, cInner_eq_star_dotProduct, ofLp_matMul, ofLp_matMul]
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]

lemma cInner_matMul_right (M : Matrix (Fin n) (Fin n) ℂ) (u v : EuclideanSpace ℂ (Fin n)) :
    cInner u (matMul M v) = cInner (matMul Mᴴ u) v := by
  rw [cInner_matMul_left, Matrix.conjTranspose_conjTranspose]

lemma norm_cInner_le (u v : EuclideanSpace ℂ (Fin n)) :
    ‖cInner u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [cInner_def, mul_comm]
  exact norm_inner_le_norm v u

lemma norm_cInner_eq_iff (u v : EuclideanSpace ℂ (Fin n)) (hv : v ≠ 0) :
    ‖cInner u v‖ = ‖u‖ * ‖v‖ ↔ ∃ c : ℂ, u = c • v := by
  constructor
  · intro h
    set c : ℂ := cInner u v / ((‖v‖ ^ 2 : ℝ) : ℂ)
    have hv2 : (‖v‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    have hv2c : ((‖v‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv2
    have hnorm : ‖u - c • v‖ ^ 2 = 0 := by
      have h1 : ((‖u - c • v‖ ^ 2 : ℝ) : ℂ) = cInner (u - c • v) (u - c • v) :=
        (cInner_self (u - c • v)).symm
      have h2 : cInner (u - c • v) (u - c • v) =
          ((‖u‖ ^ 2 - ‖cInner u v‖ ^ 2 / ‖v‖ ^ 2 : ℝ) : ℂ) := by
        rw [cInner_sub_left, cInner_sub_right, cInner_sub_right,
          cInner_smul_left, cInner_smul_right, cInner_smul_left, cInner_smul_right,
          cInner_self, cInner_self]
        have hmul : cInner u v * cInner v u = ((‖cInner u v‖ : ℂ) ^ 2) := by
          rw [← cInner_conj u v, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        have hconj_c : conj c = cInner v u / ((‖v‖ : ℂ) ^ 2) := by
          simp [c, map_div₀, cInner_conj]
        have hv0 : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
        rw [hconj_c]
        simp only [c, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow]
        field_simp [hv0]
        linear_combination -hmul
      have hre := congrArg Complex.re (h1.trans h2)
      simp only [Complex.ofReal_re] at hre
      rw [hre, h, mul_pow]
      field_simp [hv2]
      ring
    have huv : u - c • v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    exact ⟨c, sub_eq_zero.mp huv⟩
  · rintro ⟨c, rfl⟩
    simp [cInner_smul_left, cInner_self, norm_smul]
    ring

/-! ### Conjugate co-gradient via `TauCeti.conjWirtingerDeriv` -/

/-- The conjugate co-gradient `∂f / ∂z̄` of a real-valued function `f : ℂⁿ → ℝ`, defined
coordinatewise from `TauCeti.conjWirtingerDeriv`. -/
noncomputable def conjCoGrad (f : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n ↦
    TauCeti.conjWirtingerDeriv (fun y ↦ (f y : ℂ)) z (EuclideanSpace.single j (1 : ℂ))

lemma conjCoGrad_def (f : EuclideanSpace ℂ (Fin n) → ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    conjCoGrad f z = WithLp.toLp 2 fun j : Fin n ↦
      TauCeti.conjWirtingerDeriv (fun y ↦ (f y : ℂ)) z (EuclideanSpace.single j (1 : ℂ)) := by
  rfl

@[simp]
lemma conjCoGrad_apply (f : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    conjCoGrad f z j =
      TauCeti.conjWirtingerDeriv (fun y ↦ (f y : ℂ)) z (EuclideanSpace.single j (1 : ℂ)) := by
  rfl

lemma conjWirtingerDeriv_ofReal_eq_cInner (f : EuclideanSpace ℂ (Fin n) → ℝ)
    (z h : EuclideanSpace ℂ (Fin n)) :
    TauCeti.conjWirtingerDeriv (fun y ↦ (f y : ℂ)) z h = cInner (conjCoGrad f z) h := by
  have hsum : h = ∑ j : Fin n, h j • EuclideanSpace.single j (1 : ℂ) := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [hsum]
  rw [map_sum]
  rw [cInner_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smulₛₗ]
  simp [conjCoGrad_apply, mul_comm]

/-- Fundamental real-derivative identity: `Df(z)(h) = 2 Re (∂f/∂z̄ (z), h)`. -/
theorem fderiv_eq_two_mul_re_cInner_conjCoGrad {f : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hf : DifferentiableAt ℝ f z)
    (h : EuclideanSpace ℂ (Fin n)) :
    fderiv ℝ f z h = 2 * (cInner (conjCoGrad f z) h).re := by
  have hcomp : fderiv ℝ (fun y ↦ (f y : ℂ)) z h = (fderiv ℝ f z h : ℂ) := by
    have h1 : HasFDerivAt (fun y ↦ (f y : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ f z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt
    rw [h1.fderiv]
    rfl
  have hsplit := TauCeti.wirtingerDeriv_add_conjWirtingerDeriv
    (g := fun y ↦ (f y : ℂ)) (x := z) h
  have hconj := TauCeti.conjWirtingerDeriv_ofReal_comp_apply f z h
  have hw : TauCeti.wirtingerDeriv (fun y ↦ (f y : ℂ)) z h =
      conj (TauCeti.conjWirtingerDeriv (fun y ↦ (f y : ℂ)) z h) := by
    rw [hconj, starRingEnd_self_apply]
  rw [hw, hcomp] at hsplit
  have hre := congrArg Complex.re hsplit
  simp only [Complex.ofReal_re, Complex.add_re, Complex.conj_re] at hre
  rw [conjWirtingerDeriv_ofReal_eq_cInner] at hre
  linarith

/-- Characterizing `conjCoGrad f z`: any vector `v` satisfying `Df(z)(h) = 2 Re (v, h)` for all
`h` equals `conjCoGrad f z`. -/
theorem conjCoGrad_eq_of_fderiv {f : EuclideanSpace ℂ (Fin n) → ℝ}
    {z v : EuclideanSpace ℂ (Fin n)} (hf : DifferentiableAt ℝ f z)
    (hv : ∀ h : EuclideanSpace ℂ (Fin n), fderiv ℝ f z h = 2 * (cInner v h).re) :
    conjCoGrad f z = v := by
  ext j
  apply Complex.ext
  · have h1 := fderiv_eq_two_mul_re_cInner_conjCoGrad hf (EuclideanSpace.single j (1 : ℂ))
    have h2 := hv (EuclideanSpace.single j (1 : ℂ))
    simp only [cInner_single_right] at h1 h2
    linarith
  · have h1 := fderiv_eq_two_mul_re_cInner_conjCoGrad hf
      (Complex.I • EuclideanSpace.single j (1 : ℂ))
    have h2 := hv (Complex.I • EuclideanSpace.single j (1 : ℂ))
    simp only [cInner_smul_right, cInner_single_right, conj_I, neg_mul, Complex.neg_re,
      Complex.I_mul_re] at h1 h2
    linarith

/-- Critical points of a real-valued differentiable function on `ℂⁿ` are characterized by
vanishing of the conjugate co-gradient. -/
theorem conjCoGrad_eq_zero_iff_fderiv_eq_zero {f : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hf : DifferentiableAt ℝ f z) :
    conjCoGrad f z = 0 ↔ fderiv ℝ f z = 0 := by
  constructor
  · intro h0
    ext h
    rw [fderiv_eq_two_mul_re_cInner_conjCoGrad hf h, h0]
    simp
  · intro h0
    apply conjCoGrad_eq_of_fderiv hf
    intro h
    simp [h0]

lemma conjCoGrad_add {f g : EuclideanSpace ℂ (Fin n) → ℝ} {z : EuclideanSpace ℂ (Fin n)}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    conjCoGrad (fun y ↦ f y + g y) z = conjCoGrad f z + conjCoGrad g z := by
  have hfg : HasFDerivAt (fun y ↦ f y + g y) (fderiv ℝ f z + fderiv ℝ g z) z :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  apply conjCoGrad_eq_of_fderiv hfg.differentiableAt
  intro h
  rw [hfg.fderiv, FunLike.coe_add, Pi.add_apply,
    fderiv_eq_two_mul_re_cInner_conjCoGrad hf, fderiv_eq_two_mul_re_cInner_conjCoGrad hg]
  simp only [cInner_add_left, Complex.add_re]
  ring

lemma conjCoGrad_sub {f g : EuclideanSpace ℂ (Fin n) → ℝ} {z : EuclideanSpace ℂ (Fin n)}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    conjCoGrad (fun y ↦ f y - g y) z = conjCoGrad f z - conjCoGrad g z := by
  have hfg : HasFDerivAt (fun y ↦ f y - g y) (fderiv ℝ f z - fderiv ℝ g z) z :=
    hf.hasFDerivAt.sub hg.hasFDerivAt
  apply conjCoGrad_eq_of_fderiv hfg.differentiableAt
  intro h
  rw [hfg.fderiv, FunLike.coe_sub, Pi.sub_apply,
    fderiv_eq_two_mul_re_cInner_conjCoGrad hf, fderiv_eq_two_mul_re_cInner_conjCoGrad hg]
  simp only [cInner_sub_left, Complex.sub_re]
  ring

lemma conjCoGrad_const_mul {f : EuclideanSpace ℂ (Fin n) → ℝ} {z : EuclideanSpace ℂ (Fin n)}
    (c : ℝ) (hf : DifferentiableAt ℝ f z) :
    conjCoGrad (fun y ↦ c * f y) z = (c : ℂ) • conjCoGrad f z := by
  have hcf : HasFDerivAt (fun y ↦ c * f y) (c • fderiv ℝ f z) z :=
    hf.hasFDerivAt.const_mul c
  apply conjCoGrad_eq_of_fderiv hcf.differentiableAt
  intro h
  rw [hcf.fderiv, smul_apply, smul_eq_mul, fderiv_eq_two_mul_re_cInner_conjCoGrad hf]
  simp only [cInner_smul_left, Complex.re_ofReal_mul]
  ring

lemma conjCoGrad_mul {f g : EuclideanSpace ℂ (Fin n) → ℝ} {z : EuclideanSpace ℂ (Fin n)}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    conjCoGrad (fun y ↦ f y * g y) z =
      (f z : ℂ) • conjCoGrad g z + (g z : ℂ) • conjCoGrad f z := by
  have hfg : HasFDerivAt (fun y ↦ f y * g y)
      (f z • fderiv ℝ g z + g z • fderiv ℝ f z) z :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  apply conjCoGrad_eq_of_fderiv hfg.differentiableAt
  intro h
  rw [hfg.fderiv, FunLike.coe_add, Pi.add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul,
    fderiv_eq_two_mul_re_cInner_conjCoGrad hf, fderiv_eq_two_mul_re_cInner_conjCoGrad hg]
  simp only [cInner_add_left, cInner_smul_left, Complex.add_re, Complex.re_ofReal_mul]
  ring

/-- Quotient rule for the conjugate co-gradient, yielding equations (3) and (4) of the paper. -/
theorem conjCoGrad_div {f g : EuclideanSpace ℂ (Fin n) → ℝ} {z : EuclideanSpace ℂ (Fin n)}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hgz : g z ≠ 0) :
    conjCoGrad (fun y ↦ f y / g y) z =
      ((g z : ℂ)⁻¹) • (conjCoGrad f z - ((f z / g z : ℝ) : ℂ) • conjCoGrad g z) := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) ((-(g z ^ 2)⁻¹) • fderiv ℝ g z) z := by
    have h1 : HasFDerivAt ((fun t : ℝ ↦ t⁻¹) ∘ g) ((-(g z ^ 2)⁻¹) • fderiv ℝ g z) z :=
      (hasDerivAt_inv hgz).comp_hasFDerivAt z hg.hasFDerivAt
    exact h1
  have hdiv : HasFDerivAt (fun y ↦ f y / g y)
      ((g z)⁻¹ • (fderiv ℝ f z - (f z / g z) • fderiv ℝ g z)) z := by
    have hmul := hf.hasFDerivAt.mul hinv
    convert hmul using 1
    · ext y
      exact div_eq_mul_inv (f y) (g y)
    · ext v
      simp only [FunLike.coe_add, Pi.add_apply, smul_apply,
        FunLike.coe_sub, Pi.sub_apply, smul_eq_mul]
      field_simp [hgz]
      ring
  apply conjCoGrad_eq_of_fderiv hdiv.differentiableAt
  intro h
  rw [hdiv.fderiv, smul_apply, FunLike.coe_sub, Pi.sub_apply, smul_apply,
    smul_eq_mul, smul_eq_mul,
    fderiv_eq_two_mul_re_cInner_conjCoGrad hf, fderiv_eq_two_mul_re_cInner_conjCoGrad hg]
  simp only [cInner_smul_left, cInner_sub_left, Complex.sub_re, Complex.re_ofReal_mul,
    ← Complex.ofReal_inv]
  ring

/-- Helper: Fréchet derivative of a sesquilinear form `y ↦ Re (A y, B y)`. -/
lemma hasFDerivAt_re_cInner_matMul (A B : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    HasFDerivAt (fun y ↦ (cInner (matMul A y) (matMul B y)).re)
      (Complex.reCLM.comp
        (((innerSL ℂ (matMul B z)).comp
            (Matrix.toEuclideanLin A).toContinuousLinearMap).restrictScalars ℝ +
          ((innerSL ℂ (matMul A z)).comp
            (Matrix.toEuclideanLin B).toContinuousLinearMap).restrictScalars ℝ)) z := by
  let L : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ :=
    Complex.reCLM.comp
      (((innerSL ℂ (matMul B z)).comp
          (Matrix.toEuclideanLin A).toContinuousLinearMap).restrictScalars ℝ +
        ((innerSL ℂ (matMul A z)).comp
          (Matrix.toEuclideanLin B).toContinuousLinearMap).restrictScalars ℝ)
  have hL : ∀ h : EuclideanSpace ℂ (Fin n),
      L h = (cInner (matMul A h) (matMul B z)).re + (cInner (matMul A z) (matMul B h)).re := by
    intro h
    simp only [L, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, FunLike.coe_add,
      Pi.add_apply, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply,
      LinearMap.coe_toContinuousLinearMap', Complex.add_re]
    change (cInner (matMul A h) (matMul B z)).re + (cInner (matMul B h) (matMul A z)).re = _
    rw [← cInner_conj (matMul A z) (matMul B h), Complex.conj_re]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : (fun h ↦ (cInner (matMul A (z + h)) (matMul B (z + h))).re -
      (cInner (matMul A z) (matMul B z)).re - L h) =
      fun h ↦ (cInner (matMul A h) (matMul B h)).re := by
    ext h
    rw [hL h]
    simp only [matMul_add, cInner_add_left, cInner_add_right, Complex.add_re]
    ring
  rw [hrem]
  set CA := ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖
  set CB := ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖
  have hbound : (fun h : EuclideanSpace ℂ (Fin n) ↦ (cInner (matMul A h) (matMul B h)).re)
      =O[𝓝 0] (fun h : EuclideanSpace ℂ (Fin n) ↦ ‖h‖ ^ 2) := by
    refine Asymptotics.IsBigO.of_bound (CA * CB) (Filter.Eventually.of_forall fun h ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖)]
    calc |(cInner (matMul A h) (matMul B h)).re|
        ≤ ‖cInner (matMul A h) (matMul B h)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖matMul A h‖ * ‖matMul B h‖ := norm_cInner_le _ _
      _ ≤ (CA * ‖h‖) * (CB * ‖h‖) := by
          gcongr
          · exact (Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm h
          · exact (Matrix.toEuclideanLin B).toContinuousLinearMap.le_opNorm h
      _ = CA * CB * ‖h‖ ^ 2 := by ring
  have hsq : (fun h : EuclideanSpace ℂ (Fin n) ↦ ‖h‖ ^ 2)
      =o[𝓝 (0 : EuclideanSpace ℂ (Fin n))] (fun h ↦ h) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    refine Metric.eventually_nhds_iff.mpr ⟨c, hc, fun h hh ↦ ?_⟩
    rw [dist_zero_right] at hh
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖), sq]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  exact hbound.trans_isLittleO hsq

/-- Differentiability of `z ↦ Re (H z, z)` for any matrix `H`. -/
theorem differentiable_hermitian_quadForm (H : Matrix (Fin n) (Fin n) ℂ) :
    Differentiable ℝ (fun y : EuclideanSpace ℂ (Fin n) ↦ (cInner (matMul H y) y).re) := by
  intro z
  have h := (hasFDerivAt_re_cInner_matMul H 1 z).differentiableAt
  simpa using h

/-- Conjugate co-gradient of a real-valued Hermitian quadratic form `z ↦ Re (H z, z)` is `H z`. -/
theorem conjCoGrad_hermitian_quadForm {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (z : EuclideanSpace ℂ (Fin n)) :
    conjCoGrad (fun y ↦ (cInner (matMul H y) y).re) z = matMul H z := by
  have hd := hasFDerivAt_re_cInner_matMul H 1 z
  simp only [one_matMul] at hd
  apply conjCoGrad_eq_of_fderiv hd.differentiableAt
  intro h
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, FunLike.coe_add,
    Pi.add_apply, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply,
    LinearMap.coe_toContinuousLinearMap', Complex.add_re]
  change (cInner (matMul H h) z).re + (cInner (matMul (1 : Matrix (Fin n) (Fin n) ℂ) h)
      (matMul H z)).re = 2 * (cInner (matMul H z) h).re
  rw [one_matMul, ← cInner_conj (matMul H z) h, Complex.conj_re]
  have hsym : (cInner (matMul H h) z).re = (cInner (matMul H z) h).re := by
    rw [cInner_matMul_left, hH.eq, ← cInner_conj (matMul H z) h, Complex.conj_re]
  linarith

/-- Conjugate co-gradient of `z ↦ ‖M z‖²` is `Mᴴ M z`. -/
theorem conjCoGrad_norm_sq_matMul (M : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    conjCoGrad (fun y ↦ ‖matMul M y‖ ^ 2) z = matMul (Mᴴ * M) z := by
  have hfun : (fun y ↦ ‖matMul M y‖ ^ 2) =
      (fun y ↦ (cInner (matMul (Mᴴ * M) y) y).re) := by
    ext y
    rw [matMul_mul, cInner_matMul_left, Matrix.conjTranspose_conjTranspose, cInner_self,
      Complex.ofReal_re]
  rw [hfun]
  exact conjCoGrad_hermitian_quadForm (Matrix.isHermitian_conjTranspose_mul_self M) z

/-- Conjugate co-gradient of `z ↦ ‖z‖²` is `z`. -/
theorem conjCoGrad_norm_sq (z : EuclideanSpace ℂ (Fin n)) :
    conjCoGrad (fun y ↦ ‖y‖ ^ 2) z = z := by
  have h := conjCoGrad_norm_sq_matMul (1 : Matrix (Fin n) (Fin n) ℂ) z
  simpa using h

/-- Conjugate co-gradient of `z ↦ Re (b, z)` is `(1/2) b`. -/
theorem conjCoGrad_re_cInner (b z : EuclideanSpace ℂ (Fin n)) :
    conjCoGrad (fun y ↦ (cInner b y).re) z = (2 : ℂ)⁻¹ • b := by
  let L : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((innerSL ℂ b).restrictScalars ℝ)
  have hfun : (fun y ↦ (cInner b y).re) = fun y ↦ L y := by
    ext y
    simp only [L, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply]
    rw [← cInner_def, ← cInner_conj, Complex.conj_re]
  rw [hfun]
  have hd : HasFDerivAt (fun y ↦ L y) L z := L.hasFDerivAt
  apply conjCoGrad_eq_of_fderiv hd.differentiableAt
  intro h
  rw [hd.fderiv]
  simp only [L, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, cInner_smul_left]
  have h2 : ((2 : ℂ)⁻¹ * cInner b h).re = (2 : ℝ)⁻¹ * (cInner b h).re := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  rw [h2, cInner_def, ← inner_conj_symm b h, Complex.conj_re]
  ring

/-! ### Linear matrix pencils, Rayleigh quotients, and optimal quotients (Section 2) -/

/-- Standing nonsingularity condition (Section 1, footnote 1): there exists a nonsingular complex
linear combination `α M + β N`. -/
def IsNonsingularPencil (M N : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ α β : ℂ, IsUnit (α • M + β • N)

lemma isNonsingularPencil_iff (M N : Matrix (Fin n) (Fin n) ℂ) :
    IsNonsingularPencil M N ↔ ∃ α β : ℂ, IsUnit (α • M + β • N) := by
  rfl

/-- Definition 2.1 (`folded.tex:236`): the eigenvalue problem `M z = λ N z` is Hermitian if `Nᴴ M`
is a Hermitian matrix. -/
def IsHermitianPencil (M N : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (Nᴴ * M).IsHermitian

lemma isHermitianPencil_iff (M N : Matrix (Fin n) (Fin n) ℂ) :
    IsHermitianPencil M N ↔ (Nᴴ * M).IsHermitian := by
  rfl

/-- Finite spectrum `σ(M, N)` of the generalized linear eigenvalue problem `M z = λ N z`. -/
def pencilSpectrum (M N : Matrix (Fin n) (Fin n) ℂ) : Set ℂ :=
  {lam : ℂ | ∃ z : EuclideanSpace ℂ (Fin n), z ≠ 0 ∧ matMul M z = lam • matMul N z}

@[simp]
lemma mem_pencilSpectrum_iff {M N : Matrix (Fin n) (Fin n) ℂ} {lam : ℂ} :
    lam ∈ pencilSpectrum M N ↔
      ∃ z : EuclideanSpace ℂ (Fin n), z ≠ 0 ∧ matMul M z = lam • matMul N z := by
  rfl

/-- Rayleigh quotient `rq_{M,N}(z) = (Mz, Nz) / ‖Nz‖²`, equation (2) (`\eqref{rakyr}`). -/
noncomputable def rayleighQuotient (M N : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  cInner (matMul M z) (matMul N z) / ((‖matMul N z‖ ^ 2 : ℝ) : ℂ)

lemma rayleighQuotient_def (M N : Matrix (Fin n) (Fin n) ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    rayleighQuotient M N z =
      cInner (matMul M z) (matMul N z) / ((‖matMul N z‖ ^ 2 : ℝ) : ℂ) := by
  rfl

/-- Optimal quotient `oq_{M,N}(z) = ((Mz, Nz) / |(Mz, Nz)|) * (‖Mz‖ / ‖Nz‖)`,
equation (3) (`\eqref{bis1ar}`). -/
noncomputable def optimalQuotient (M N : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  (cInner (matMul M z) (matMul N z) / (‖cInner (matMul M z) (matMul N z)‖ : ℂ)) *
    ((‖matMul M z‖ / ‖matMul N z‖ : ℝ) : ℂ)

lemma optimalQuotient_def (M N : Matrix (Fin n) (Fin n) ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    optimalQuotient M N z =
      (cInner (matMul M z) (matMul N z) / (‖cInner (matMul M z) (matMul N z)‖ : ℂ)) *
        ((‖matMul M z‖ / ‖matMul N z‖ : ℝ) : ℂ) := by
  rfl

/-- Squared optimal quotient `oq_{M,N}(z)² = ‖Mz‖² / ‖Nz‖²`, equation (5) (`\eqref{ste}`). -/
noncomputable def optimalQuotientSq (M N : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  ‖matMul M z‖ ^ 2 / ‖matMul N z‖ ^ 2

lemma optimalQuotientSq_def (M N : Matrix (Fin n) (Fin n) ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    optimalQuotientSq M N z = ‖matMul M z‖ ^ 2 / ‖matMul N z‖ ^ 2 := by
  rfl

/-! ### Homogeneous and gradient nonlinear eigenvalue problems (Section 3) -/

/-- `z` is an eigenvector of `A(z) = λ B(z)` corresponding to finite eigenvalue `λ`. -/
def IsEigenvector (A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (lam : ℂ) (z : EuclideanSpace ℂ (Fin n)) : Prop :=
  z ≠ 0 ∧ A z = lam • B z

@[simp]
lemma isEigenvector_iff {A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {lam : ℂ} {z : EuclideanSpace ℂ (Fin n)} :
    IsEigenvector A B lam z ↔ z ≠ 0 ∧ A z = lam • B z := by
  rfl

/-- Finite spectrum of `A(z) = λ B(z)`. -/
def finiteSpectrum (A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) : Set ℂ :=
  {lam : ℂ | ∃ z, IsEigenvector A B lam z}

@[simp]
lemma mem_finiteSpectrum_iff {A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {lam : ℂ} :
    lam ∈ finiteSpectrum A B ↔ ∃ z, z ≠ 0 ∧ A z = lam • B z := by
  rfl

/-- Unit-sphere finite spectrum of `A(z) = λ B(z)`. -/
def unitSphereSpectrum (A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) : Set ℂ :=
  {lam : ℂ | ∃ z : EuclideanSpace ℂ (Fin n), ‖z‖ = 1 ∧ A z = lam • B z}

@[simp]
lemma mem_unitSphereSpectrum_iff {A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {lam : ℂ} :
    lam ∈ unitSphereSpectrum A B ↔
      ∃ z : EuclideanSpace ℂ (Fin n), ‖z‖ = 1 ∧ A z = lam • B z := by
  rfl

/-- Extended spectrum of `A(z) = λ B(z)` in the Riemann sphere `OnePoint ℂ = ℂ ∪ {∞}`,
where `∞` is an eigenvalue iff there exists `z ≠ 0` with `B z = 0` and `A z ≠ 0`. -/
def extendedSpectrum (A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    Set (OnePoint ℂ) :=
  {x | match x with
    | OnePoint.some lam => lam ∈ finiteSpectrum A B
    | OnePoint.infty => ∃ z : EuclideanSpace ℂ (Fin n), z ≠ 0 ∧ B z = 0 ∧ A z ≠ 0}

@[simp]
lemma mem_extendedSpectrum_some_iff
    {A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} {lam : ℂ} :
    (lam : OnePoint ℂ) ∈ extendedSpectrum A B ↔ lam ∈ finiteSpectrum A B := by
  rfl

@[simp]
lemma mem_extendedSpectrum_infty_iff
    {A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} :
    (OnePoint.infty : OnePoint ℂ) ∈ extendedSpectrum A B ↔
      ∃ z : EuclideanSpace ℂ (Fin n), z ≠ 0 ∧ B z = 0 ∧ A z ≠ 0 := by
  rfl

lemma coe_preimage_extendedSpectrum
    (A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    ((↑) : ℂ → OnePoint ℂ) ⁻¹' extendedSpectrum A B = finiteSpectrum A B := by
  rfl

/-- Unit-sphere extended spectrum of `A(z) = λ B(z)` in `OnePoint ℂ`. -/
def unitSphereExtendedSpectrum (A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    Set (OnePoint ℂ) :=
  {x | match x with
    | OnePoint.some lam => lam ∈ unitSphereSpectrum A B
    | OnePoint.infty => ∃ z : EuclideanSpace ℂ (Fin n), ‖z‖ = 1 ∧ B z = 0 ∧ A z ≠ 0}

@[simp]
lemma mem_unitSphereExtendedSpectrum_some_iff
    {A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} {lam : ℂ} :
    (lam : OnePoint ℂ) ∈ unitSphereExtendedSpectrum A B ↔ lam ∈ unitSphereSpectrum A B := by
  rfl

@[simp]
lemma mem_unitSphereExtendedSpectrum_infty_iff
    {A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} :
    (OnePoint.infty : OnePoint ℂ) ∈ unitSphereExtendedSpectrum A B ↔
      ∃ z : EuclideanSpace ℂ (Fin n), ‖z‖ = 1 ∧ B z = 0 ∧ A z ≠ 0 := by
  rfl

lemma coe_preimage_unitSphereExtendedSpectrum
    (A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    ((↑) : ℂ → OnePoint ℂ) ⁻¹' unitSphereExtendedSpectrum A B = unitSphereSpectrum A B := by
  rfl

/-- Definition 3.1 (`folded.tex:520`): positive real homogeneity of degrees
`k, l ≥ 0`: `A(α z) = rᵏ A(e^{iθ} z)` and `B(α z) = rˡ B(e^{iθ} z)` for `α = r e^{iθ} ≠ 0`
(equivalently `A(r z) = rᵏ A(z)` and `B(r z) = rˡ B(z)` for all `r > 0`). -/
def IsHomogeneous (A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (k l : ℝ) : Prop :=
  0 ≤ k ∧ 0 ≤ l ∧
    (∀ (r : ℝ), 0 < r → ∀ z : EuclideanSpace ℂ (Fin n),
      A ((r : ℂ) • z) = ((r ^ k : ℝ) : ℂ) • A z ∧
      B ((r : ℂ) • z) = ((r ^ l : ℝ) : ℂ) • B z)

lemma isHomogeneous_iff {A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {k l : ℝ} :
    IsHomogeneous A B k l ↔
      0 ≤ k ∧ 0 ≤ l ∧
        (∀ (r : ℝ), 0 < r → ∀ z : EuclideanSpace ℂ (Fin n),
          A ((r : ℂ) • z) = ((r ^ k : ℝ) : ℂ) • A z ∧
          B ((r : ℂ) • z) = ((r ^ l : ℝ) : ℂ) • B z) := by
  rfl

lemma isHomogeneous_iff_polar {A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {k l : ℝ} :
    IsHomogeneous A B k l ↔
      0 ≤ k ∧ 0 ≤ l ∧
        ∀ (r : ℝ) (θ : ℝ) (z : EuclideanSpace ℂ (Fin n)), 0 < r →
          A (((r : ℂ) * Complex.exp (Complex.I * θ)) • z) =
            ((r ^ k : ℝ) : ℂ) • A ((Complex.exp (Complex.I * θ)) • z) ∧
          B (((r : ℂ) * Complex.exp (Complex.I * θ)) • z) =
            ((r ^ l : ℝ) : ℂ) • B ((Complex.exp (Complex.I * θ)) • z) := by
  constructor
  · rintro ⟨hk, hl, h⟩
    refine ⟨hk, hl, fun r θ z hr ↦ ?_⟩
    rw [mul_smul]
    exact h r hr _
  · rintro ⟨hk, hl, h⟩
    refine ⟨hk, hl, fun r hr z ↦ ?_⟩
    have h0 := h r 0 z hr
    simpa using h0

/-- A gradient eigenvalue problem (`\eqref{nabla}`, `folded.tex:219-228`): `A = ∂f/∂z̄` and
`B = ∂g/∂z̄` for real-valued differentiable functions `f, g : ℂⁿ → ℝ` with `f(0) = g(0) = 0`. -/
def IsGradientEigenvalueProblem
    (A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (f g : EuclideanSpace ℂ (Fin n) → ℝ) : Prop :=
  Differentiable ℝ f ∧ Differentiable ℝ g ∧ f 0 = 0 ∧ g 0 = 0 ∧
    (∀ z, A z = conjCoGrad f z) ∧ (∀ z, B z = conjCoGrad g z)

lemma isGradientEigenvalueProblem_iff
    {A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {f g : EuclideanSpace ℂ (Fin n) → ℝ} :
    IsGradientEigenvalueProblem A B f g ↔
      Differentiable ℝ f ∧ Differentiable ℝ g ∧ f 0 = 0 ∧ g 0 = 0 ∧
        (∀ z, A z = conjCoGrad f z) ∧ (∀ z, B z = conjCoGrad g z) := by
  rfl

/-! ### Hadamard product and matrix `p`-Laplacian operators (Section 3) -/

/-- Entrywise Hadamard product `u ∘ v` on `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def hadamard (u v : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i ↦ u i * v i

@[simp]
lemma hadamard_apply (u v : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    hadamard u v i = u i * v i := by
  rfl

/-- Entrywise `|u|^{p-2} ∘ v` vector on `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def pPowerVec (p : ℝ) (u v : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i ↦ ((‖u i‖ ^ (p - 2) : ℝ) : ℂ) * v i

@[simp]
lemma pPowerVec_apply (p : ℝ) (u v : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    pPowerVec p u v i = ((‖u i‖ ^ (p - 2) : ℝ) : ℂ) * v i := by
  rfl

/-- Sum of `p`-th powers of entrywise moduli, `‖z‖_p^p = ∑ᵢ |zᵢ|^p`. -/
noncomputable def pNormPow (p : ℝ) (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  ∑ i : Fin n, ‖z i‖ ^ p

lemma pNormPow_def (p : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    pNormPow p z = ∑ i : Fin n, ‖z i‖ ^ p := by
  rfl

/-- Matrix `p`-Laplacian operator `A(z) = Mᴴ (|Mz|^{p-2} ∘ Mz)`, equation (10) (`\eqref{fors}`). -/
noncomputable def pLaplacianA (p : ℝ) (M : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  matMul Mᴴ (pPowerVec p (matMul M z) (matMul M z))

lemma pLaplacianA_def (p : ℝ) (M : Matrix (Fin n) (Fin n) ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    pLaplacianA p M z = matMul Mᴴ (pPowerVec p (matMul M z) (matMul M z)) := by
  rfl

/-- Matrix `p`-Laplacian RHS operator `B(z) = |z|^{p-2} ∘ z`. -/
noncomputable def pLaplacianB (p : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) :=
  pPowerVec p z z

lemma pLaplacianB_def (p : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    pLaplacianB p z = pPowerVec p z z := by
  rfl

/-- Generalized matrix `p`-Laplacian operator `M₁ (|M₂ z|^{p-2} ∘ M₃ z)`,
equation (11) (`\eqref{nors}`). -/
noncomputable def genPLaplacianA (p : ℝ) (M₁ M₂ M₃ : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  matMul M₁ (pPowerVec p (matMul M₂ z) (matMul M₃ z))

lemma genPLaplacianA_def (p : ℝ) (M₁ M₂ M₃ : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    genPLaplacianA p M₁ M₂ M₃ z =
      matMul M₁ (pPowerVec p (matMul M₂ z) (matMul M₃ z)) := by
  rfl

/-! ### Cauchy–Schwarz and nonlinear optimal quotients (Section 4) -/

/-- Definition 4.1 (`folded.tex:1052`): Cauchy–Schwarz quotient
`|(A(z), B(z))|² / (‖A(z)‖² ‖B(z)‖²)`. -/
noncomputable def cauchySchwarzQuotient
    (A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  ‖cInner (A z) (B z)‖ ^ 2 / (‖A z‖ ^ 2 * ‖B z‖ ^ 2)

lemma cauchySchwarzQuotient_def
    (A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) :
    cauchySchwarzQuotient A B z = ‖cInner (A z) (B z)‖ ^ 2 / (‖A z‖ ^ 2 * ‖B z‖ ^ 2) := by
  rfl

/-- Nonlinear optimal quotient
`oq_{A,B}(z) = ((A(z), B(z)) / |(A(z), B(z))|) (‖A(z)‖ / ‖B(z)‖)`,
equation (27) (`\eqref{bbis1ar}`). -/
noncomputable def nonlinearOptimalQuotient
    (A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  (cInner (A z) (B z) / (‖cInner (A z) (B z)‖ : ℂ)) * ((‖A z‖ / ‖B z‖ : ℝ) : ℂ)

lemma nonlinearOptimalQuotient_def
    (A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) :
    nonlinearOptimalQuotient A B z =
      (cInner (A z) (B z) / (‖cInner (A z) (B z)‖ : ℂ)) * ((‖A z‖ / ‖B z‖ : ℝ) : ℂ) := by
  rfl

end

end Papers.arxiv_2211_06051
