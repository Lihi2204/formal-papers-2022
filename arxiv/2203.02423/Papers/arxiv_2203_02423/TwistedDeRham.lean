module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Gross, Tyler L. Kelly, Ran J. Tessler,
   "Mirror Symmetry for open r-spin invariants", arXiv:2203.02423,
   https://arxiv.org/abs/2203.02423. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Quotient.Defs

import PaperLib.LinearAlgebra.Alternating.Basis
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Twisted de Rham Complex and Hypercohomology for Fermat Polynomials

This module formalizes the B-model state space for Fermat Landau–Ginzburg models
`(ℂ^n, W = ∑ i, x_i^{r_i})` from Section 2 of Gross–Kelly–Tessler (`arXiv:2203.02423v1`), under
standard Lean axioms:

1. The Fermat potential `fermatPotential`, algebraic exterior derivative `extDeriv`, wedge product
   action `dWwedge`, and twisted differential `twistedDiff = d + ℏ⁻¹ dW ∧ -`, together with the
   chain complex identity `twistedDiff ∘ₗ twistedDiff = 0`.
2. The top-form volume isomorphism `topFormEquiv` and the top twisted de Rham hypercohomology
   quotient `TwistedDeRhamTop = Ω^n_{ℂ^n} / δ(Ω^{n-1}_{ℂ^n})`.
3. Explicit coboundary formulas for `(n - 1)`-forms `x^a dx_1 ∧ ... ∧ \widehat{dx_i} ∧ ... ∧ dx_n`
   and the twisted de Rham integration-by-parts relations (`twistedDeRham_ibp_vanish` and
   `twistedDeRham_ibp_reduce`).
4. The Milnor box `fermatBox = {a | ∀ i, a i + 1 < r i}`, the explicit polynomial reduction map
   `fermatReduce`, the monomial basis `hypercohForFermatBasis`, and the dimension formula
   `finrank_twistedDeRhamTop : Module.finrank ℂ (TwistedDeRhamTop n r ℏ) = ∏ i, (r i - 1)`.
-/

public section

namespace Papers.arxiv_2203_02423

open Finset MvPolynomial

/-! ### 1. Fermat Potential and the Twisted de Rham Complex -/

/-- The Fermat Landau–Ginzburg potential `W(x) = ∑ i, x_i ^ (r i)` in `ℂ[x_0, ..., x_{n-1}]`. -/
@[expose] noncomputable def fermatPotential (n : ℕ) (r : Fin n → ℕ) : MvPolynomial (Fin n) ℂ :=
  ∑ i : Fin n, (X i) ^ (r i)

/-- Partial derivative of the Fermat potential with respect to the `i`-th coordinate. -/
@[simp]
theorem pderiv_fermatPotential (n : ℕ) (r : Fin n → ℕ) (i : Fin n) :
    pderiv i (fermatPotential n r) = C (r i : ℂ) * (X i) ^ (r i - 1) := by
  classical
  simp only [fermatPotential, map_sum, pderiv_pow, pderiv_X]
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_eq_same]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji]
    simp
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Directional partial derivative operator sending a vector `u : Fin n → ℂ` and an algebraic
`p`-form `ω` to `∑ i, u i • (∂_i ∘ ω)`. -/
noncomputable def dirDeriv (n p : ℕ) :
    ((Fin n → ℂ) [⋀^Fin p]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) →ₗ[ℂ]
      (Fin n → ℂ) →ₗ[ℂ] ((Fin n → ℂ) [⋀^Fin p]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) where
  toFun ω :=
    { toFun := fun u => ∑ i : Fin n, u i • (pderiv i).toLinearMap.compAlternatingMap ω
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  map_add' ω₁ ω₂ := by
    ext u w
    simp [Finset.sum_add_distrib]
  map_smul' c ω := by
    ext u w
    simp

/-- Algebraic exterior differentiation `d : Ω^p_{ℂ^n} →ₗ[ℂ] Ω^{p+1}_{ℂ^n}` on polynomial
differential forms. -/
noncomputable def extDeriv (n p : ℕ) :
    ((Fin n → ℂ) [⋀^Fin p]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) →ₗ[ℂ]
      ((Fin n → ℂ) [⋀^Fin (p + 1)]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) :=
  AlternatingMap.alternatizeUncurryFinLM ∘ₗ dirDeriv n p

/-- Pointwise evaluation formula for `extDeriv`. -/
theorem extDeriv_apply (n p : ℕ)
    (ω : (Fin n → ℂ) [⋀^Fin p]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) (v : Fin (p + 1) → Fin n → ℂ) :
    extDeriv n p ω v =
      ∑ j : Fin (p + 1), (-1 : ℂ) ^ (j : ℕ) •
        ∑ i : Fin n, v j i • pderiv i (ω (Fin.removeNth j v)) := by
  rw [extDeriv, LinearMap.coe_comp, Function.comp_apply,
    AlternatingMap.alternatizeUncurryFinLM_apply, AlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [dirDeriv, smul_eq_C_mul]

/-- Directional multiplication operator sending `u : Fin n → ℂ` and `ω` to
`∑ i, u i • ((∂_i W * ·) ∘ ω)`. -/
noncomputable def dirWedge (n : ℕ) (r : Fin n → ℕ) (p : ℕ) :
    ((Fin n → ℂ) [⋀^Fin p]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) →ₗ[ℂ]
      (Fin n → ℂ) →ₗ[ℂ] ((Fin n → ℂ) [⋀^Fin p]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) where
  toFun ω :=
    { toFun := fun u =>
        ∑ i : Fin n,
          u i • (LinearMap.mulLeft ℂ (pderiv i (fermatPotential n r))).compAlternatingMap ω
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  map_add' ω₁ ω₂ := by
    ext u w
    simp [Finset.sum_add_distrib]
  map_smul' c ω := by
    ext u w
    simp

/-- Exterior multiplication `dW ∧ - : Ω^p_{ℂ^n} →ₗ[ℂ] Ω^{p+1}_{ℂ^n}` by the differential of the
Fermat potential `W = fermatPotential n r`. -/
noncomputable def dWwedge (n : ℕ) (r : Fin n → ℕ) (p : ℕ) :
    ((Fin n → ℂ) [⋀^Fin p]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) →ₗ[ℂ]
      ((Fin n → ℂ) [⋀^Fin (p + 1)]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) :=
  AlternatingMap.alternatizeUncurryFinLM ∘ₗ dirWedge n r p

/-- Pointwise evaluation formula for `dWwedge`. -/
theorem dWwedge_apply (n : ℕ) (r : Fin n → ℕ) (p : ℕ)
    (ω : (Fin n → ℂ) [⋀^Fin p]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) (v : Fin (p + 1) → Fin n → ℂ) :
    dWwedge n r p ω v =
      ∑ j : Fin (p + 1), (-1 : ℂ) ^ (j : ℕ) •
        ∑ i : Fin n, v j i • (pderiv i (fermatPotential n r) * ω (Fin.removeNth j v)) := by
  rw [dWwedge, LinearMap.coe_comp, Function.comp_apply,
    AlternatingMap.alternatizeUncurryFinLM_apply, AlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [dirWedge, smul_eq_C_mul, mul_assoc]

/-- The twisted de Rham differential `δ = d + ℏ⁻¹ dW ∧ -` in degree `p`. -/
noncomputable def twistedDiff (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (p : ℕ) :
    ((Fin n → ℂ) [⋀^Fin p]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) →ₗ[ℂ]
      ((Fin n → ℂ) [⋀^Fin (p + 1)]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) :=
  extDeriv n p + ℏ⁻¹ • dWwedge n r p

/-- Pointwise evaluation formula for `twistedDiff`. -/
theorem twistedDiff_apply (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (p : ℕ)
    (ω : (Fin n → ℂ) [⋀^Fin p]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) (v : Fin (p + 1) → Fin n → ℂ) :
    twistedDiff n r ℏ p ω v =
      ∑ j : Fin (p + 1), (-1 : ℂ) ^ (j : ℕ) •
        ∑ i : Fin n, v j i •
          (pderiv i (ω (Fin.removeNth j v)) +
            ℏ⁻¹ • (pderiv i (fermatPotential n r) * ω (Fin.removeNth j v))) := by
  rw [twistedDiff, LinearMap.add_apply, LinearMap.smul_apply, add_apply, smul_apply,
    extDeriv_apply, dWwedge_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← Finset.sum_add_distrib, Finset.smul_sum, smul_add, smul_comm (ℏ⁻¹)]

private noncomputable def twistedPartial (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (i : Fin n) :
    MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ :=
  (pderiv i).toLinearMap + ℏ⁻¹ • LinearMap.mulLeft ℂ (pderiv i (fermatPotential n r))

private lemma twistedPartial_comm (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (i j : Fin n)
    (f : MvPolynomial (Fin n) ℂ) :
    twistedPartial n r ℏ i (twistedPartial n r ℏ j f) =
      twistedPartial n r ℏ j (twistedPartial n r ℏ i f) := by
  simp only [twistedPartial, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply,
    map_add, map_smul]
  change pderiv i (pderiv j f) + ℏ⁻¹ • (pderiv i (fermatPotential n r) * pderiv j f) +
      ℏ⁻¹ • (pderiv i (pderiv j (fermatPotential n r) * f) +
        ℏ⁻¹ • (pderiv i (fermatPotential n r) * (pderiv j (fermatPotential n r) * f))) =
    pderiv j (pderiv i f) + ℏ⁻¹ • (pderiv j (fermatPotential n r) * pderiv i f) +
      ℏ⁻¹ • (pderiv j (pderiv i (fermatPotential n r) * f) +
        ℏ⁻¹ • (pderiv j (fermatPotential n r) * (pderiv i (fermatPotential n r) * f)))
  rw [pderiv_mul, pderiv_mul, pderiv_comm i j f, pderiv_comm i j (fermatPotential n r)]
  simp only [smul_eq_C_mul]
  ring

private noncomputable def dirTwisted (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (p : ℕ)
    (ω : (Fin n → ℂ) [⋀^Fin p]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) :
    (Fin n → ℂ) →ₗ[ℂ] ((Fin n → ℂ) [⋀^Fin p]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) where
  toFun u := ∑ i : Fin n, u i • (twistedPartial n r ℏ i).compAlternatingMap ω
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

private lemma dirTwisted_apply (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (p : ℕ)
    (ω : (Fin n → ℂ) [⋀^Fin p]→ₗ[ℂ] MvPolynomial (Fin n) ℂ)
    (u : Fin n → ℂ) (w : Fin p → Fin n → ℂ) :
    dirTwisted n r ℏ p ω u w = ∑ i : Fin n, u i • twistedPartial n r ℏ i (ω w) := by
  simp [dirTwisted, sum_apply, smul_apply]

private lemma dirTwisted_add_form (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (p : ℕ)
    (ω₁ ω₂ : (Fin n → ℂ) [⋀^Fin p]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) (u : Fin n → ℂ) :
    dirTwisted n r ℏ p (ω₁ + ω₂) u = dirTwisted n r ℏ p ω₁ u + dirTwisted n r ℏ p ω₂ u := by
  apply AlternatingMap.ext
  intro w
  simp [dirTwisted_apply, map_add, smul_add, Finset.sum_add_distrib]

private lemma dirTwisted_smul_form (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (p : ℕ) (c : ℂ)
    (ω : (Fin n → ℂ) [⋀^Fin p]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) (u : Fin n → ℂ) :
    dirTwisted n r ℏ p (c • ω) u = c • dirTwisted n r ℏ p ω u := by
  apply AlternatingMap.ext
  intro w
  simp [dirTwisted_apply, map_smul, Finset.smul_sum, smul_comm c]

private lemma twistedDiff_eq_alternatize (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (p : ℕ)
    (ω : (Fin n → ℂ) [⋀^Fin p]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) :
    twistedDiff n r ℏ p ω = AlternatingMap.alternatizeUncurryFin (dirTwisted n r ℏ p ω) := by
  apply AlternatingMap.ext
  intro v
  rw [twistedDiff_apply, AlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℂ, Int.cast_pow, Int.cast_neg, Int.cast_one]
  congr 1
  rw [dirTwisted_apply]
  simp [twistedPartial, mul_assoc]

private lemma dirTwisted_comm (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (p : ℕ)
    (ω : (Fin n → ℂ) [⋀^Fin p]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) (u₁ u₂ : Fin n → ℂ) :
    dirTwisted n r ℏ p (dirTwisted n r ℏ p ω u₂) u₁ =
      dirTwisted n r ℏ p (dirTwisted n r ℏ p ω u₁) u₂ := by
  apply AlternatingMap.ext
  intro w
  simp only [dirTwisted_apply, map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [twistedPartial_comm, smul_comm (u₁ j)]

private noncomputable def dirTwistedBilinear (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (p : ℕ)
    (ω : (Fin n → ℂ) [⋀^Fin p]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] ((Fin n → ℂ) [⋀^Fin p]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) where
  toFun u₁ :=
    { toFun := fun u₂ => dirTwisted n r ℏ p (dirTwisted n r ℏ p ω u₂) u₁
      map_add' := fun u₂ v₂ => by rw [map_add, dirTwisted_add_form]
      map_smul' := fun c u₂ => by
        simp only [RingHom.id_apply]
        rw [map_smul, dirTwisted_smul_form] }
  map_add' u₁ v₁ := by
    apply LinearMap.ext
    intro u₂
    apply AlternatingMap.ext
    intro w
    simp [map_add]
  map_smul' c u₁ := by
    apply LinearMap.ext
    intro u₂
    apply AlternatingMap.ext
    intro w
    simp [map_smul]

private lemma dirTwisted_alternatize_eq (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (p : ℕ)
    (ω : (Fin n → ℂ) [⋀^Fin p]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) :
    dirTwisted n r ℏ (p + 1) (AlternatingMap.alternatizeUncurryFin (dirTwisted n r ℏ p ω)) =
      AlternatingMap.alternatizeUncurryFinLM ∘ₗ dirTwistedBilinear n r ℏ p ω := by
  apply LinearMap.ext
  intro u₁
  apply AlternatingMap.ext
  intro v
  rw [LinearMap.coe_comp, Function.comp_apply, AlternatingMap.alternatizeUncurryFinLM_apply,
    dirTwisted_apply, AlternatingMap.alternatizeUncurryFin_apply]
  simp only [AlternatingMap.alternatizeUncurryFin_apply, map_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_zsmul, smul_comm _ ((-1 : ℤ) ^ (j : ℕ)), ← Finset.smul_sum]
  congr 1
  symm
  exact dirTwisted_apply n r ℏ p (dirTwisted n r ℏ p ω (v j)) u₁ (Fin.removeNth j v)

/-- The twisted de Rham differential squares to zero: `δ_{p+1} ∘ δ_p = 0`. -/
theorem twistedDiff_comp_twistedDiff (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (p : ℕ) :
    twistedDiff n r ℏ (p + 1) ∘ₗ twistedDiff n r ℏ p = 0 := by
  apply LinearMap.ext
  intro ω
  apply AlternatingMap.ext
  intro v
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply, zero_apply]
  rw [twistedDiff_eq_alternatize, twistedDiff_eq_alternatize, dirTwisted_alternatize_eq]
  have hsymm : ∀ x y, dirTwistedBilinear n r ℏ p ω x y = dirTwistedBilinear n r ℏ p ω y x :=
    fun x y => dirTwisted_comm n r ℏ p ω x y
  rw [AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric hsymm]
  rfl

/-! ### 2. Volume Form Isomorphism and Top Twisted de Rham Cohomology -/

/-- The canonical isomorphism `Ω^n_{ℂ^n} ≃ₗ[ℂ] ℂ[x_0, ..., x_{n-1}]` identifying a top polynomial
form `ω` with its coefficient `ω(e_0, ..., e_{n-1})` against `dx_0 ∧ ... ∧ dx_{n-1}`. -/
noncomputable def topFormEquiv (n : ℕ) :
    ((Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) ≃ₗ[ℂ] MvPolynomial (Fin n) ℂ where
  toFun ω := ω (fun j => Pi.single j 1)
  invFun f := (Matrix.detRowAlternating : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ).smulRight f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ω := by
    let b := Pi.basisFun ℂ (Fin n)
    let s₀ : Set.powersetCard (Fin n) n := ⟨Finset.univ, by simp⟩
    have hsum := b.eq_sum_alternatingElem_smulRight ω
    rw [Finset.sum_eq_single s₀] at hsum
    · have helem : b.alternatingElem n s₀ = Matrix.detRowAlternating := by
        rw [b.alternatingElem_fin_top, Pi.basisFun_det]
      have htup : b.alternatingTuple s₀ = fun j => Pi.single j 1 := by
        rw [b.alternatingTuple_fin_top]
        ext j
        simp [b]
      rw [helem, htup] at hsum
      exact hsum.symm
    · intro s _ hs
      exfalso
      apply hs
      ext i
      have huniv : s.1 = Finset.univ := Finset.eq_univ_of_card s.1 (by simp)
      simp only [s₀, Finset.mem_univ, iff_true]
      exact huniv ▸ Finset.mem_univ i
    · intro hs
      exact absurd (Finset.mem_univ s₀) hs
  right_inv f := by
    change Matrix.detRowAlternating (fun j => Pi.single j (1 : ℂ)) • f = f
    have h1 : Matrix.of (fun j i : Fin n => (Pi.single j (1 : ℂ) : Fin n → ℂ) i) =
        (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext j i
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    change Matrix.det (Matrix.of (fun j i : Fin n => (Pi.single j (1 : ℂ) : Fin n → ℂ) i)) • f = f
    rw [h1, Matrix.det_one]
    simp

/-- Pointwise evaluation of `topFormEquiv`. -/
@[simp]
theorem topFormEquiv_apply (n : ℕ)
    (ω : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) :
    topFormEquiv n ω = ω (fun j => Pi.single j 1) := by
  rw [topFormEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]

/-- Inverse of `topFormEquiv` sending `f` to `f · dx_0 ∧ ... ∧ dx_{n-1}`. -/
@[simp]
theorem topFormEquiv_symm_apply (n : ℕ) (f : MvPolynomial (Fin n) ℂ)
    (v : Fin n → Fin n → ℂ) :
    (topFormEquiv n).symm f v = Matrix.detRowAlternating v • f := by
  rw [topFormEquiv, LinearEquiv.coe_symm_mk]
  rfl

/-- Reindexing linear map identifying `(Fin n → ℂ) [⋀^Fin (n - 1 + 1)]→ₗ[ℂ] MvPolynomial (Fin n) ℂ`
with top forms when `1 ≤ n`. -/
@[expose] noncomputable def domCongrTopLM (n : ℕ) (h : 1 ≤ n) :
    ((Fin n → ℂ) [⋀^Fin (n - 1 + 1)]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) →ₗ[ℂ]
      ((Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) where
  toFun := AlternatingMap.domDomCongr (finCongr (Nat.sub_add_cancel h))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Top twisted de Rham coboundary submodule `δ(Ω^{n-1}_{ℂ^n}) ⊆ Ω^n_{ℂ^n}` (for `1 ≤ n`). -/
@[expose] noncomputable def twistedCoboundaryTop (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) :
    Submodule ℂ ((Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) :=
  if h : 1 ≤ n then
    Submodule.map (domCongrTopLM n h) (LinearMap.range (twistedDiff n r ℏ (n - 1)))
  else ⊥

private lemma twistedCoboundaryTop_succ (m : ℕ) (r : Fin (m + 1) → ℕ) (ℏ : ℂ) :
    twistedCoboundaryTop (m + 1) r ℏ = LinearMap.range (twistedDiff (m + 1) r ℏ m) := by
  have h : 1 ≤ m + 1 := Nat.le_add_left 1 m
  simp only [twistedCoboundaryTop, h, ↓reduceDIte]
  ext ω
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨η, hη, rfl⟩
    exact hη
  · intro hω
    exact ⟨ω, hω, rfl⟩

/-- Top twisted de Rham cohomology `Ω^n_{ℂ^n} / δ(Ω^{n-1}_{ℂ^n})`. -/
abbrev TwistedDeRhamTop (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) : Type :=
  ((Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] MvPolynomial (Fin n) ℂ) ⧸ twistedCoboundaryTop n r ℏ

/-! ### 3. Coboundary Formulas and Integration by Parts -/

/-- The elementary `(m)`-form `dx_0 ∧ ... ∧ \widehat{dx_i} ∧ ... ∧ dx_m` on `ℂ^{m+1}` omitting the
`i`-th coordinate differential. -/
noncomputable def hatBasisForm (m : ℕ) (i : Fin (m + 1)) :
    (Fin (m + 1) → ℂ) [⋀^Fin m]→ₗ[ℂ] ℂ :=
  (Matrix.detRowAlternating : (Fin m → ℂ) [⋀^Fin m]→ₗ[ℂ] ℂ).compLinearMap
    (LinearMap.pi fun b : Fin m => LinearMap.proj (i.succAbove b))

private lemma hatBasisForm_removeNth_single (m : ℕ) (i j : Fin (m + 1)) :
    hatBasisForm m i (j.removeNth ((fun k => Pi.single k 1) : Fin (m + 1) → Fin (m + 1) → ℂ)) =
      if j = i then 1 else 0 := by
  classical
  change Matrix.det (Matrix.of fun a b : Fin m =>
    (Pi.single (j.succAbove a) (1 : ℂ) : Fin (m + 1) → ℂ) (i.succAbove b)) =
    if j = i then 1 else 0
  split_ifs with hji
  · subst hji
    have hm : Matrix.of (fun a b : Fin m =>
        (Pi.single (j.succAbove a) (1 : ℂ) : Fin (m + 1) → ℂ) (j.succAbove b)) =
        (1 : Matrix (Fin m) (Fin m) ℂ) := by
      ext a b
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [hm, Matrix.det_one]
  · obtain ⟨b₀, hb₀⟩ := Fin.exists_succAbove_eq hji
    apply Matrix.det_eq_zero_of_column_eq_zero b₀
    intro a
    have hne : i.succAbove b₀ ≠ j.succAbove a := by
      rw [hb₀]
      exact (Fin.succAbove_ne j a).symm
    exact Pi.single_eq_of_ne hne 1

/-- Master coboundary formula for `twistedDiff` applied to
`f · dx_0 ∧ ... ∧ \widehat{dx_i} ∧ ... ∧ dx_m`. -/
theorem topFormEquiv_twistedDiff_hatBasisForm (m : ℕ) (r : Fin (m + 1) → ℕ) (ℏ : ℂ)
    (i : Fin (m + 1)) (f : MvPolynomial (Fin (m + 1)) ℂ) :
    topFormEquiv (m + 1) (twistedDiff (m + 1) r ℏ m ((hatBasisForm m i).smulRight f)) =
      (-1 : ℂ) ^ (i : ℕ) •
        (pderiv i f + ℏ⁻¹ • (C (r i : ℂ) * (X i) ^ (r i - 1) * f)) := by
  classical
  rw [topFormEquiv_apply, twistedDiff_apply]
  rw [Finset.sum_eq_single i]
  · simp only [AlternatingMap.smulRight_apply, hatBasisForm_removeNth_single, ↓reduceIte,
      one_smul, pderiv_fermatPotential]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [Pi.single_eq_same]
    · intro k _ hki
      rw [Pi.single_eq_of_ne hki]
      simp
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · intro j _ hji
    simp [hatBasisForm_removeNth_single, hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Coboundary formula when the `i`-th exponent vanishes (`a i = 0`): `δ` sends `x^a dx_{\hat{i}}`
to `(-1)^i ℏ⁻¹ r_i x^{a + (r_i - 1)e_i} Ω`. -/
theorem topFormEquiv_twistedDiff_hatBasisForm_of_apply_eq_zero (m : ℕ) (r : Fin (m + 1) → ℕ)
    (ℏ : ℂ) (i : Fin (m + 1)) {a : Fin (m + 1) →₀ ℕ} (hai : a i = 0) :
    topFormEquiv (m + 1)
      (twistedDiff (m + 1) r ℏ m ((hatBasisForm m i).smulRight (monomial a 1))) =
      ((-1 : ℂ) ^ (i : ℕ) * (ℏ⁻¹ * (r i : ℂ))) •
        monomial (a + Finsupp.single i (r i - 1)) 1 := by
  rw [topFormEquiv_twistedDiff_hatBasisForm]
  have hp : pderiv i (monomial a (1 : ℂ)) = 0 := by
    rw [pderiv_monomial, hai]
    simp
  have hm : C (r i : ℂ) * (X i) ^ (r i - 1) * monomial a 1 =
      (r i : ℂ) • monomial (a + Finsupp.single i (r i - 1)) 1 := by
    rw [X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial, add_comm a]
    simp [smul_monomial]
  rw [hp, zero_add, hm, smul_smul, smul_smul, mul_assoc]

/-- Coboundary formula for a general monomial `x^a dx_{\hat{i}}`: `δ` sends `x^a dx_{\hat{i}}` to
`(-1)^i a_i x^{a - e_i} Ω + (-1)^i ℏ⁻¹ r_i x^{a + (r_i - 1)e_i} Ω`. -/
theorem topFormEquiv_twistedDiff_hatBasisForm_of_pos (m : ℕ) (r : Fin (m + 1) → ℕ)
    (ℏ : ℂ) (i : Fin (m + 1)) {a : Fin (m + 1) →₀ ℕ} :
    topFormEquiv (m + 1)
      (twistedDiff (m + 1) r ℏ m ((hatBasisForm m i).smulRight (monomial a 1))) =
      ((-1 : ℂ) ^ (i : ℕ) * (a i : ℂ)) • monomial (a - Finsupp.single i 1) 1 +
        ((-1 : ℂ) ^ (i : ℕ) * (ℏ⁻¹ * (r i : ℂ))) •
          monomial (a + Finsupp.single i (r i - 1)) 1 := by
  rw [topFormEquiv_twistedDiff_hatBasisForm]
  have hp : pderiv i (monomial a (1 : ℂ)) =
      (a i : ℂ) • monomial (a - Finsupp.single i 1) 1 := by
    rw [pderiv_monomial, one_mul, smul_monomial, smul_eq_mul, mul_one]
  have hm : C (r i : ℂ) * (X i) ^ (r i - 1) * monomial a 1 =
      (r i : ℂ) • monomial (a + Finsupp.single i (r i - 1)) 1 := by
    rw [X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial, add_comm a]
    simp [smul_monomial]
  rw [hp, hm, smul_add, smul_smul, smul_smul, smul_smul, mul_assoc]

/-- First twisted de Rham integration-by-parts relation: any top monomial form whose `i`-th
exponent equals `r i - 1` vanishes in `TwistedDeRhamTop n r ℏ`. -/
theorem twistedDeRham_ibp_vanish (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (hn : 1 ≤ n)
    (hℏ : ℏ ≠ 0) (i : Fin n) (hr : 1 ≤ r i) {a : Fin n →₀ ℕ} (hai : a i = r i - 1) :
    Submodule.Quotient.mk ((topFormEquiv n).symm (monomial a 1)) =
      (0 : TwistedDeRhamTop n r ℏ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  simp only [Nat.succ_eq_add_one] at *
  rw [Submodule.Quotient.mk_eq_zero, twistedCoboundaryTop_succ]
  let a₀ : Fin (m + 1) →₀ ℕ := a - Finsupp.single i (r i - 1)
  have ha₀ : a₀ i = 0 := by simp [a₀, hai]
  have ha : a = a₀ + Finsupp.single i (r i - 1) := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp [a₀, hai]
    · simp [a₀, Finsupp.single_eq_of_ne hji]
  let c : ℂ := (-1 : ℂ) ^ (i : ℕ) * (ℏ⁻¹ * (r i : ℂ))
  have hc : c ≠ 0 := by
    have hr0 : (r i : ℂ) ≠ 0 := by exact_mod_cast (by omega : r i ≠ 0)
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero (inv_ne_zero hℏ) hr0)
  have hcob := topFormEquiv_twistedDiff_hatBasisForm_of_apply_eq_zero m r ℏ i ha₀
  rw [← ha] at hcob
  refine ⟨c⁻¹ • (hatBasisForm m i).smulRight (monomial a₀ 1), ?_⟩
  apply (topFormEquiv (m + 1)).injective
  simp only [map_smul, hcob, LinearEquiv.apply_symm_apply, smul_smul]
  have h1 : c⁻¹ * ((-1 : ℂ) ^ (i : ℕ) * (ℏ⁻¹ * (r i : ℂ))) = 1 := inv_mul_cancel₀ hc
  rw [h1, one_smul]

/-- Second twisted de Rham integration-by-parts relation: multiplying a top monomial form `x^a Ω`
by `x_i^{r_i}` multiplies its class in `TwistedDeRhamTop n r ℏ` by `-ℏ * ((a_i + 1) / r_i)`. -/
theorem twistedDeRham_ibp_reduce (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (hn : 1 ≤ n)
    (hℏ : ℏ ≠ 0) (i : Fin n) (hr : 1 ≤ r i) (a : Fin n →₀ ℕ) :
    Submodule.Quotient.mk ((topFormEquiv n).symm (monomial (a + Finsupp.single i (r i)) 1)) =
      (-ℏ * ((a i + 1 : ℂ) / (r i : ℂ))) •
        (Submodule.Quotient.mk ((topFormEquiv n).symm (monomial a 1)) :
          TwistedDeRhamTop n r ℏ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  simp only [Nat.succ_eq_add_one] at *
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, twistedCoboundaryTop_succ]
  let b : Fin (m + 1) →₀ ℕ := a + Finsupp.single i 1
  have hb_sub : b - Finsupp.single i 1 = a := add_tsub_cancel_right a (Finsupp.single i 1)
  have hb_add : b + Finsupp.single i (r i - 1) = a + Finsupp.single i (r i) := by
    rw [add_assoc, ← Finsupp.single_add, Nat.add_sub_of_le hr]
  have hcob := topFormEquiv_twistedDiff_hatBasisForm_of_pos m r ℏ i (a := b)
  rw [hb_sub, hb_add] at hcob
  have hbi : (b i : ℂ) = a i + 1 := by simp [b]
  rw [hbi] at hcob
  let c : ℂ := (-1 : ℂ) ^ (i : ℕ) * (ℏ⁻¹ * (r i : ℂ))
  have hc : c ≠ 0 := by
    have hr0 : (r i : ℂ) ≠ 0 := by exact_mod_cast (by omega : r i ≠ 0)
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero (inv_ne_zero hℏ) hr0)
  refine ⟨c⁻¹ • (hatBasisForm m i).smulRight (monomial b 1), ?_⟩
  apply (topFormEquiv (m + 1)).injective
  simp only [map_smul, hcob, map_sub, LinearEquiv.apply_symm_apply]
  have hr0 : (r i : ℂ) ≠ 0 := by exact_mod_cast (by omega : r i ≠ 0)
  have hsign : (-1 : ℂ) ^ (i : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hcoeff1 : c⁻¹ * ((-1 : ℂ) ^ (i : ℕ) * (a i + 1 : ℂ)) =
      -(-ℏ * ((a i + 1 : ℂ) / (r i : ℂ))) := by
    dsimp [c]
    field_simp [hsign, hℏ, hr0]
  rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, hcoeff1, neg_smul]
  abel

/-! ### 4. Milnor Box, Explicit Reduction Map, and Hypercohomology Basis -/

/-- The Milnor box `{a : Fin n →₀ ℕ | ∀ i, a i + 1 < r i}` indexing the monomial basis
`{x^a Ω | 0 ≤ a_i ≤ r_i - 2}` of `TwistedDeRhamTop n r ℏ`. -/
@[expose] def fermatBox (n : ℕ) (r : Fin n → ℕ) : Set (Fin n →₀ ℕ) :=
  {a | ∀ i, a i + 1 < r i}

/-- Single-variable exponent reduction mapping `k ↦ (k, 1)` for `k + 1 < r_i`, `r_i - 1 ↦ (0, 0)`,
and `m + r_i` recursively via `-ℏ * ((m + 1) / r_i)`. -/
noncomputable def reduceCoord (r_i : ℕ) (ℏ : ℂ) : ℕ → ℕ × ℂ
  | k =>
    if k + 1 < r_i then (k, 1)
    else if k + 1 = r_i then (0, 0)
    else if hr : 1 ≤ r_i ∧ r_i ≤ k then
      have : k - r_i < k := Nat.sub_lt (by omega) hr.1
      let p := reduceCoord r_i ℏ (k - r_i)
      (p.1, (-ℏ * ((k - r_i + 1 : ℂ) / (r_i : ℂ))) * p.2)
    else (k, 1)
termination_by k => k

private lemma reduceCoord_of_lt {r_i : ℕ} {ℏ : ℂ} {k : ℕ} (hk : k + 1 < r_i) :
    reduceCoord r_i ℏ k = (k, 1) := by
  rw [reduceCoord, ite_eq_left_iff.mpr (fun h => absurd hk h)]

private lemma reduceCoord_sub_one {r_i : ℕ} (ℏ : ℂ) (hr : 1 ≤ r_i) :
    reduceCoord r_i ℏ (r_i - 1) = (0, 0) := by
  have h1 : ¬ (r_i - 1 + 1 < r_i) := by omega
  have h2 : r_i - 1 + 1 = r_i := by omega
  rw [reduceCoord, ite_eq_right_iff.mpr (fun h => absurd h h1),
    ite_eq_left_iff.mpr (fun h => absurd h2 h)]

private lemma reduceCoord_add {r_i : ℕ} (ℏ : ℂ) (hr : 1 ≤ r_i) (m : ℕ) :
    reduceCoord r_i ℏ (m + r_i) =
      ((reduceCoord r_i ℏ m).1, (-ℏ * ((m + 1 : ℂ) / (r_i : ℂ))) * (reduceCoord r_i ℏ m).2) := by
  have h1 : ¬ (m + r_i + 1 < r_i) := by omega
  have h2 : ¬ (m + r_i + 1 = r_i) := by omega
  have h3 : 1 ≤ r_i ∧ r_i ≤ m + r_i := ⟨hr, Nat.le_add_left r_i m⟩
  rw [reduceCoord, ite_eq_right_iff.mpr (fun h => absurd h h1),
    ite_eq_right_iff.mpr (fun h => absurd h h2),
    dite_eq_left_iff.mpr (fun h => absurd h3 h)]
  simp

/-- Monomial reduction map sending `x^a` to the product over coordinates of `reduceCoord`. -/
noncomputable def fermatReduceMonomial (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ)
    (a : Fin n →₀ ℕ) : MvPolynomial (Fin n) ℂ :=
  monomial (Finsupp.equivFunOnFinite.symm fun i => (reduceCoord (r i) ℏ (a i)).1)
    (∏ i : Fin n, (reduceCoord (r i) ℏ (a i)).2)

private lemma coeff_monomial_eq_single {n : ℕ} (a : Fin n →₀ ℕ) (c : ℂ) :
    (monomial a c).coeff = Finsupp.single a c := by
  ext b
  simp [coeff_monomial, Finsupp.single_apply]

/-- Linear reduction operator `ℂ[x_0, ..., x_{n-1}] →ₗ[ℂ] ℂ[x_0, ..., x_{n-1}]` projecting onto
the span of the Milnor box monomials along the twisted de Rham relations. -/
noncomputable def fermatReduce (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) :
    MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ where
  toFun f := f.coeff.sum fun a c => c • fermatReduceMonomial n r ℏ a
  map_add' f g := by
    have h : (f + g).coeff = f.coeff + g.coeff := by ext a; simp
    rw [h]
    exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
  map_smul' c f := by
    simp only [RingHom.id_apply, Finsupp.sum]
    have hsupp : (c • f).coeff.support ⊆ f.coeff.support := by
      intro a ha
      rw [Finsupp.mem_support_iff] at ha ⊢
      intro hfa
      apply ha
      simp [hfa]
    rw [Finset.smul_sum, ← Finset.sum_subset hsupp]
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp [mul_smul]
    · intro a _ ha
      rw [Finsupp.notMem_support_iff, coeff_smul, smul_eq_mul] at ha
      rw [smul_smul, ha, zero_smul]

@[simp]
theorem fermatReduce_monomial (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (a : Fin n →₀ ℕ) (c : ℂ) :
    fermatReduce n r ℏ (monomial a c) = c • fermatReduceMonomial n r ℏ a := by
  have hdef : fermatReduce n r ℏ (monomial a c) =
      (monomial a c).coeff.sum (fun b d => d • fermatReduceMonomial n r ℏ b) := rfl
  rw [hdef, coeff_monomial_eq_single]
  exact Finsupp.sum_single_index (zero_smul _ _)

/-- `fermatReduce` restricts to the identity on monomials in `fermatBox n r`. -/
theorem fermatReduce_monomial_of_mem_fermatBox (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ)
    {a : Fin n →₀ ℕ} (ha : a ∈ fermatBox n r) :
    fermatReduce n r ℏ (monomial a 1) = monomial a 1 := by
  rw [fermatReduce_monomial, one_smul]
  unfold fermatReduceMonomial
  have h1 : (Finsupp.equivFunOnFinite.symm fun i => (reduceCoord (r i) ℏ (a i)).1) = a := by
    ext i
    simp [reduceCoord_of_lt (ha i)]
  have h2 : (∏ i : Fin n, (reduceCoord (r i) ℏ (a i)).2) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    simp [reduceCoord_of_lt (ha i)]
  rw [h1, h2]

private lemma eq_sum_monomial_coeff {n : ℕ} (f : MvPolynomial (Fin n) ℂ) :
    f = ∑ a ∈ f.support, monomial a (f.coeff a) := by
  ext a
  change coeffAddMonoidHom a f = coeffAddMonoidHom a (∑ b ∈ f.support, monomial b (f.coeff b))
  rw [map_sum (coeffAddMonoidHom a)]
  simp [coeff_monomial, eq_comm]

private lemma fermatReduce_kills_coboundary_monomial (m : ℕ) (r : Fin (m + 1) → ℕ) (ℏ : ℂ)
    (hℏ : ℏ ≠ 0) (hr : ∀ i, 1 ≤ r i) (i : Fin (m + 1)) (a : Fin (m + 1) →₀ ℕ) :
    fermatReduce (m + 1) r ℏ
      (topFormEquiv (m + 1)
        (twistedDiff (m + 1) r ℏ m ((hatBasisForm m i).smulRight (monomial a 1)))) = 0 := by
  by_cases hai : a i = 0
  · rw [topFormEquiv_twistedDiff_hatBasisForm_of_apply_eq_zero m r ℏ i hai, map_smul,
      fermatReduce_monomial, one_smul]
    suffices h : fermatReduceMonomial (m + 1) r ℏ (a + Finsupp.single i (r i - 1)) = 0 by
      rw [h, smul_zero]
    unfold fermatReduceMonomial
    have hprod : (∏ j : Fin (m + 1),
        (reduceCoord (r j) ℏ ((a + Finsupp.single i (r i - 1)) j)).2) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hai, reduceCoord_sub_one ℏ (hr i)]
    rw [hprod, monomial_zero]
  · rw [topFormEquiv_twistedDiff_hatBasisForm_of_pos m r ℏ i, map_add, map_smul, map_smul,
      fermatReduce_monomial, fermatReduce_monomial, one_smul, one_smul]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hai
    have hsub_i : ((a - Finsupp.single i 1 : Fin (m + 1) →₀ ℕ) i) = k := by
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, hk]
      omega
    have hadd_i : ((a + Finsupp.single i (r i - 1) : Fin (m + 1) →₀ ℕ) i) = k + r i := by
      have hri := hr i
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, hk]
      omega
    have hrel : fermatReduceMonomial (m + 1) r ℏ (a + Finsupp.single i (r i - 1)) =
        (-ℏ * ((a i : ℂ) / (r i : ℂ))) •
          fermatReduceMonomial (m + 1) r ℏ (a - Finsupp.single i 1) := by
      unfold fermatReduceMonomial
      rw [smul_monomial]
      refine congrArg₂ (fun s c => monomial s c) ?_ ?_
      · apply Finsupp.ext
        intro j
        change (reduceCoord (r j) ℏ ((a + Finsupp.single i (r i - 1)) j)).1 =
          (reduceCoord (r j) ℏ ((a - Finsupp.single i 1 : Fin (m + 1) →₀ ℕ) j)).1
        by_cases hji : j = i
        · rw [hji, hadd_i, hsub_i, reduceCoord_add ℏ (hr i) k]
        · have hj1 : (a + Finsupp.single i (r i - 1)) j = a j := by
            simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, add_zero]
          have hj2 : ((a - Finsupp.single i 1 : Fin (m + 1) →₀ ℕ) j) = a j := by
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji, tsub_zero]
          rw [hj1, hj2]
      · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hadd_i, hsub_i,
          reduceCoord_add ℏ (hr i) k]
        have haki : (a i : ℂ) = k + 1 := by simp [hk]
        rw [haki, smul_eq_mul, mul_assoc]
        refine congrArg
          (fun x => (-ℏ * (((k : ℂ) + 1) / (r i : ℂ))) * ((reduceCoord (r i) ℏ k).2 * x))
          (Finset.prod_congr rfl fun j hj => ?_)
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [Finsupp.single_eq_of_ne hji]
    rw [hrel, smul_smul, ← add_smul]
    have hr0 : (r i : ℂ) ≠ 0 := by exact_mod_cast (by have := hr i; omega : r i ≠ 0)
    have haki : (a i : ℂ) = k + 1 := by simp [hk]
    rw [haki]
    have hzero : (-1 : ℂ) ^ (i : ℕ) * ((k : ℂ) + 1) +
        (-1 : ℂ) ^ (i : ℕ) * (ℏ⁻¹ * (r i : ℂ)) * (-ℏ * (((k : ℂ) + 1) / (r i : ℂ))) = 0 := by
      field_simp [hℏ, hr0]
      ring
    rw [hzero, zero_smul]

private lemma exists_hatBasisForm_eq_alternatingElem (m : ℕ)
    (s : Set.powersetCard (Fin (m + 1)) m) :
    ∃ i : Fin (m + 1), (Pi.basisFun ℂ (Fin (m + 1))).alternatingElem m s = hatBasisForm m i := by
  have hcard : (Finset.univ \ s.1).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, s.2]
    omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  refine ⟨i, ?_⟩
  have hs_eq : s.1 = Finset.univ.erase i := by
    ext x
    have hx : x ∈ Finset.univ \ s.1 ↔ x = i := by rw [hi, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase] at hx ⊢
    tauto
  have h1 : (s.1.orderEmbOfFin s.2 : Fin m → Fin (m + 1)) =
      (Finset.univ.erase i).orderEmbOfFin (by simp) :=
    Finset.orderEmbOfFin_unique (by simp)
      (fun k => hs_eq ▸ s.1.orderEmbOfFin_mem s.2 k)
      (s.1.orderEmbOfFin s.2).strictMono
  have h2 : i.succAbove = ((Finset.univ.erase i).orderEmbOfFin (by simp) : Fin m → Fin (m + 1)) :=
    Finset.orderEmbOfFin_unique (by simp)
      (fun k => Finset.mem_erase.mpr ⟨Fin.succAbove_ne i k, Finset.mem_univ _⟩)
      (Fin.strictMono_succAbove i)
  have hemb : (Set.powersetCard.ofFinEmbEquiv.symm s : Fin m → Fin (m + 1)) = i.succAbove := by
    change (s.1.orderEmbOfFin s.2 : Fin m → Fin (m + 1)) = i.succAbove
    rw [h1, ← h2]
  ext w
  rw [Module.Basis.alternatingElem_apply]
  change (Matrix.of fun a b : Fin m =>
    (Pi.basisFun ℂ (Fin (m + 1))).coord (Set.powersetCard.ofFinEmbEquiv.symm s b) (w a)).det =
    (Matrix.of fun a b : Fin m => w a (i.succAbove b)).det
  simp [hemb]

/-- `fermatReduce` vanishes on the image of `twistedCoboundaryTop n r ℏ` under `topFormEquiv n`. -/
theorem fermatReduce_comp_topFormEquiv_mem_range_eq_zero (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ)
    (hn : 1 ≤ n) (hℏ : ℏ ≠ 0) (hr : ∀ i, 1 ≤ r i)
    {ω : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] MvPolynomial (Fin n) ℂ}
    (hω : ω ∈ twistedCoboundaryTop n r ℏ) :
    fermatReduce n r ℏ (topFormEquiv n ω) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  simp only [Nat.succ_eq_add_one] at *
  rw [twistedCoboundaryTop_succ] at hω
  obtain ⟨η, rfl⟩ := hω
  let b := Pi.basisFun ℂ (Fin (m + 1))
  have hη := b.eq_sum_alternatingElem_smulRight η
  rw [hη, map_sum, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro s _
  obtain ⟨i, hi⟩ := exists_hatBasisForm_eq_alternatingElem m s
  rw [hi]
  let f : MvPolynomial (Fin (m + 1)) ℂ := η (b.alternatingTuple s)
  have hsmul : (hatBasisForm m i).smulRight f =
      ∑ a ∈ f.support, f.coeff a • (hatBasisForm m i).smulRight (monomial a 1) := by
    apply AlternatingMap.ext
    intro w
    conv_lhs => rw [AlternatingMap.smulRight_apply, eq_sum_monomial_coeff f]
    simp only [AlternatingMap.smulRight_apply, sum_apply, smul_apply, Finset.smul_sum,
      smul_monomial, smul_eq_mul, one_mul, mul_comm]
  change fermatReduce (m + 1) r ℏ
    (topFormEquiv (m + 1) (twistedDiff (m + 1) r ℏ m ((hatBasisForm m i).smulRight f))) = 0
  rw [hsmul, map_sum, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro a _
  rw [map_smul, map_smul, map_smul,
    fermatReduce_kills_coboundary_monomial m r ℏ hℏ hr i a, smul_zero]

lemma span_fermatBox_eq_top (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ)
    (hn : 1 ≤ n) (hℏ : ℏ ≠ 0) (hr : ∀ i, 1 ≤ r i) :
    Submodule.span ℂ
      (Set.range fun b : fermatBox n r =>
        (Submodule.Quotient.mk ((topFormEquiv n).symm (monomial b.1 1)) :
          TwistedDeRhamTop n r ℏ)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨ω, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hω : ω = (topFormEquiv n).symm (topFormEquiv n ω) :=
    ((topFormEquiv n).symm_apply_apply ω).symm
  rw [hω]
  generalize topFormEquiv n ω = f
  rw [eq_sum_monomial_coeff f, map_sum, ← Submodule.mkQ_apply, map_sum]
  apply Submodule.sum_mem
  intro a _
  rw [Submodule.mkQ_apply, ← mul_one (f.coeff a), ← smul_eq_mul, ← smul_monomial, map_smul,
    Submodule.Quotient.mk_smul]
  refine Submodule.smul_mem _ _ ?_
  suffices hmono : ∀ (d : ℕ) (a : Fin n →₀ ℕ), (∑ i : Fin n, a i) = d →
      (Submodule.Quotient.mk ((topFormEquiv n).symm (monomial a 1)) :
        TwistedDeRhamTop n r ℏ) ∈
        Submodule.span ℂ (Set.range fun b : fermatBox n r =>
          Submodule.Quotient.mk ((topFormEquiv n).symm (monomial b.1 1))) from
    hmono (∑ i : Fin n, a i) a rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro a hd
    by_cases hbox : a ∈ fermatBox n r
    · exact Submodule.subset_span ⟨⟨a, hbox⟩, rfl⟩
    · simp only [fermatBox, Set.mem_ofPred_eq, not_forall] at hbox
      obtain ⟨i, hi⟩ := hbox
      have hri := hr i
      by_cases heq : a i = r i - 1
      · rw [twistedDeRham_ibp_vanish n r ℏ hn hℏ i hri heq]
        exact Submodule.zero_mem _
      · have hge : r i ≤ a i := by omega
        let a' : Fin n →₀ ℕ := a - Finsupp.single i (r i)
        have ha : a = a' + Finsupp.single i (r i) := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [a', hge]
          · simp [a', Finsupp.single_eq_of_ne hji]
        have hsum_lt : (∑ j : Fin n, a' j) < d := by
          rw [← hd, ha]
          simp [Finset.sum_add_distrib]
          omega
        rw [ha, twistedDeRham_ibp_reduce n r ℏ hn hℏ i hri a']
        exact Submodule.smul_mem _ _ (ih _ hsum_lt a' rfl)

lemma linearIndependent_fermatBox (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ)
    (hn : 1 ≤ n) (hℏ : ℏ ≠ 0) (hr : ∀ i, 1 ≤ r i) :
    LinearIndependent ℂ fun b : fermatBox n r =>
      (Submodule.Quotient.mk ((topFormEquiv n).symm (monomial b.1 1)) :
        TwistedDeRhamTop n r ℏ) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum b₀ hb₀
  have hsum' : (twistedCoboundaryTop n r ℏ).mkQ
      (∑ b ∈ s, c b • (topFormEquiv n).symm (monomial b.1 1)) = 0 := by
    rw [map_sum]
    simpa [Submodule.mkQ_apply] using hsum
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hsum'
  have hred := fermatReduce_comp_topFormEquiv_mem_range_eq_zero n r ℏ hn hℏ hr hsum'
  rw [map_sum, map_sum] at hred
  have hfix :
      ∑ b ∈ s, fermatReduce n r ℏ (topFormEquiv n (c b • (topFormEquiv n).symm (monomial b.1 1))) =
      ∑ b ∈ s, c b • monomial b.1 1 := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, LinearEquiv.apply_symm_apply, map_smul,
      fermatReduce_monomial_of_mem_fermatBox n r ℏ b.2]
  rw [hfix] at hred
  have hcoeff := congrArg (coeffAddMonoidHom b₀.1) hred
  rw [map_sum, map_zero] at hcoeff
  rw [Finset.sum_eq_single b₀] at hcoeff
  · simpa [coeffAddMonoidHom] using hcoeff
  · intro b _ hb
    have hne : b.1 ≠ b₀.1 := fun h => hb (Subtype.ext h)
    simp [coeffAddMonoidHom, coeff_monomial, hne]
  · intro hb
    exact absurd hb₀ hb

private noncomputable def fermatBoxEquivPi (n : ℕ) (r : Fin n → ℕ) (hr : ∀ i, 1 ≤ r i) :
    fermatBox n r ≃ ∀ i : Fin n, Fin (r i - 1) where
  toFun b i := ⟨b.1 i, by have := b.2 i; have := hr i; omega⟩
  invFun f :=
    ⟨Finsupp.equivFunOnFinite.symm fun i => (f i).1, fun i => by
      have := (f i).2; have := hr i
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      omega⟩
  left_inv b := by
    ext i
    simp
  right_inv f := by
    ext i
    simp

/-- For `1 ≤ n`, `ℏ ≠ 0`, and `1 ≤ r i`, the monomial forms
`M = {∏ i, x_i^{a_i} Ω | 0 ≤ a_i ≤ r_i - 2}` form a `ℂ`-basis of `TwistedDeRhamTop n r ℏ`. -/
noncomputable def hypercohForFermatBasis (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ)
    (hn : 1 ≤ n) (hℏ : ℏ ≠ 0) (hr : ∀ i, 1 ≤ r i) :
    Module.Basis (fermatBox n r) ℂ (TwistedDeRhamTop n r ℏ) :=
  Module.Basis.mk
    (linearIndependent_fermatBox n r ℏ hn hℏ hr)
    (span_fermatBox_eq_top n r ℏ hn hℏ hr).ge

/-- For `1 ≤ n`, `ℏ ≠ 0`, and `1 ≤ r i`, the top twisted de Rham hypercohomology group
`TwistedDeRhamTop n r ℏ` has complex dimension `∏ i, (r i - 1)`. -/
theorem finrank_twistedDeRhamTop (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ)
    (hn : 1 ≤ n) (hℏ : ℏ ≠ 0) (hr : ∀ i, 1 ≤ r i) :
    Module.finrank ℂ (TwistedDeRhamTop n r ℏ) = ∏ i : Fin n, (r i - 1) := by
  let _ : Fintype (fermatBox n r) := Fintype.ofEquiv _ (fermatBoxEquivPi n r hr).symm
  rw [Module.finrank_eq_card_basis (hypercohForFermatBasis n r ℏ hn hℏ hr),
    Fintype.card_congr (fermatBoxEquivPi n r hr), Fintype.card_pi]
  simp

end Papers.arxiv_2203_02423
